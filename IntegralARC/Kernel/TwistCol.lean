module

public import IntegralARC.Kernel.SemifreeLift
public import IntegralARC.Kernel.MatrixRep
public import StacksFrontier.Algebra.DifferentialGraded.Module.PropertyPGeneral
public import StacksFrontier.Algebra.DifferentialGraded.Module.RegularModuleHom

/-! # Finite semifree modules with a matrix differential

Let `A` be a DG algebra. Generators `g_i` of degree `deg i` at closed degree-zero idempotents
`f i`, with `d g_i = ∑ j g_j δ j i`, span the right DG module of columns `x` with
`f i * x i = x i`, where `x` stands for `∑ i g_i x i` and

    (d x) j = ∑ i δ j i * x i + (-1)^(deg j) d (x j).

The square-zero condition is the Maurer–Cartan equation
`∑ i δ j i * δ i l + (-1)^(deg j) d (δ j l) = 0` (`Data.mc`). This is `TwistCol.module`, with its
`Semifree.Basis` (`TwistCol.basis`).
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel.TwistCol

open MulOpposite

variable {k : Type} [CommRing k] (A : DifferentialGradedAlgebra.{0, 0} k) (ι : Type)
  [Fintype ι]

/-- The data of a finite semifree module with a matrix differential. -/
structure Data where
  deg : ι → ℤ
  f : ι → A.A
  f_mem : ∀ i, f i ∈ A.grading 0
  f_idem : ∀ i, f i * f i = f i
  f_d : ∀ i, A.d (f i) = 0
  δ : ι → ι → A.A
  δ_mem : ∀ j i, δ j i ∈ A.grading (deg i - deg j + 1)
  δ_left : ∀ j i, f j * δ j i = δ j i
  δ_right : ∀ j i, δ j i * f i = δ j i
  mc : ∀ j l, ∑ i, δ j i * δ i l + ((deg j).negOnePow : ℤ) • A.d (δ j l) = 0

variable {A ι} (T : Data A ι)

/-- The columns cut by the idempotents. -/
def sub : Submodule k (ι → A.A) where
  carrier := {x | ∀ i, T.f i * x i = x i}
  add_mem' {x y} hx hy i := by simp only [Pi.add_apply, mul_add, hx i, hy i]
  zero_mem' i := mul_zero _
  smul_mem' c x hx i := by simp only [Pi.smul_apply, mul_smul_comm, hx i]

/-- The columns of degree `n`: the entry at `i` has degree `n - deg i`. -/
def gr (n : ℤ) : Submodule k (sub T) where
  carrier := {x | ∀ i, (x : ι → A.A) i ∈ A.grading (n - T.deg i)}
  add_mem' hx hy i := Submodule.add_mem _ (hx i) (hy i)
  zero_mem' _ := Submodule.zero_mem _
  smul_mem' c _ hx i := Submodule.smul_mem _ c (hx i)

omit [Fintype ι] in
theorem eq_zero_of_sum {s : Finset ℤ} {z : ℤ → A.A} (hz : ∀ n ∈ s, z n ∈ A.grading n)
    (h : ∑ n ∈ s, z n = 0) : ∀ n ∈ s, z n = 0 :=
  (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
    (DirectSum.Decomposition.isInternal A.grading).submodule_iSupIndep s z hz h

theorem iSupIndep_gr : iSupIndep (gr T) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s z hz hsum n hn
  apply Subtype.ext; funext i
  have hsum' : ∑ m ∈ s, ((z m : sub T) : ι → A.A) i = 0 := by
    have := congrArg (fun w : sub T ↦ (w : ι → A.A) i) hsum
    simpa [Finset.sum_apply] using this
  have := eq_zero_of_sum (A := A) (s := s.image (· - T.deg i))
    (z := fun q ↦ ((z (q + T.deg i) : sub T) : ι → A.A) i) (fun q hq ↦ by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hq
      simpa using hz m hm i) (by
      rw [Finset.sum_image (fun a _ b _ h ↦ by simpa using h)]
      simpa using hsum') (n - T.deg i) (Finset.mem_image_of_mem _ hn)
  simpa using this

/-- The right module structure: entrywise right multiplication. -/
@[instance_reducible]
def actModule : Module A.Aᵐᵒᵖ (sub T) where
  smul a x := ⟨fun i ↦ (x : ι → A.A) i * a.unop, fun i ↦ by rw [← mul_assoc, x.2 i]⟩
  one_smul x := Subtype.ext (funext fun i ↦ mul_one _)
  mul_smul a b x := Subtype.ext (funext fun i ↦ by
    change (x : ι → A.A) i * (a * b).unop = (x : ι → A.A) i * b.unop * a.unop
    rw [unop_mul, mul_assoc])
  smul_zero a := Subtype.ext (funext fun i ↦ zero_mul _)
  smul_add a x y := Subtype.ext (funext fun i ↦ add_mul _ _ _)
  add_smul a b x := Subtype.ext (funext fun i ↦ by
    change (x : ι → A.A) i * (a + b).unop = (x : ι → A.A) i * a.unop + (x : ι → A.A) i * b.unop
    rw [unop_add, mul_add])
  zero_smul x := Subtype.ext (funext fun i ↦ by
    change (x : ι → A.A) i * (0 : A.Aᵐᵒᵖ).unop = 0
    rw [unop_zero, mul_zero])

theorem act_isScalarTower :
    letI := actModule T
    IsScalarTower k A.Aᵐᵒᵖ (sub T) := by
  let _ := actModule T
  refine ⟨fun c a x ↦ Subtype.ext (funext fun i ↦ ?_)⟩
  change (x : ι → A.A) i * (c • a).unop = c • ((x : ι → A.A) i * a.unop)
  rw [unop_smul, mul_smul_comm]

/-- The sign `(-1)^(deg j)`. -/
abbrev sgn (j : ι) : ℤ := ((T.deg j).negOnePow : ℤ)

/-- The entries of the differential. -/
def dFun (x : ι → A.A) (j : ι) : A.A := ∑ i, T.δ j i * x i + sgn T j • A.d (x j)

theorem dFun_mem (x : sub T) (j : ι) : T.f j * dFun T x j = dFun T x j := by
  simp only [dFun, mul_add, Finset.mul_sum, ← mul_assoc, T.δ_left, mul_smul_comm]
  congr 2
  have := DGA.leibniz_left A (T.f_mem j) ((x : ι → A.A) j)
  rw [T.f_d, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_smul, x.2 j] at this
  exact this.symm

/-- The differential. -/
def dLin : sub T →ₗ[k] sub T where
  toFun x := ⟨dFun T x, dFun_mem T x⟩
  map_add' x y := Subtype.ext (funext fun j ↦ by
    simp only [dFun, Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, map_add,
      smul_add]
    abel)
  map_smul' c x := Subtype.ext (funext fun j ↦ by
    simp only [dFun, Submodule.coe_smul, Pi.smul_apply, mul_smul_comm, ← Finset.smul_sum,
      map_smul, smul_comm (sgn T j) c, RingHom.id_apply, smul_add])

theorem dLin_apply (x : sub T) (j : ι) :
    ((dLin T x : sub T) : ι → A.A) j = ∑ i, T.δ j i * (x : ι → A.A) i +
      sgn T j • A.d ((x : ι → A.A) j) := rfl

theorem dLin_dLin (x : sub T) : dLin T (dLin T x) = 0 := by
  apply Subtype.ext; funext j
  rw [dLin_apply]
  simp only [dLin_apply, mul_add, Finset.mul_sum, mul_smul_comm, map_add, map_sum, smul_add,
    Finset.smul_sum, map_zsmul]
  have hd : ∀ l, A.d (T.δ j l * (x : ι → A.A) l) = A.d (T.δ j l) * (x : ι → A.A) l +
      ((T.deg l - T.deg j + 1).negOnePow : ℤ) • (T.δ j l * A.d ((x : ι → A.A) l)) :=
    fun l ↦ DGA.leibniz_left A (T.δ_mem j l) _
  simp only [hd, smul_add, Finset.sum_add_distrib, show A.d (A.d ((x : ι → A.A) j)) = 0 from
    LinearMap.congr_fun A.d_comp_d _, smul_zero, add_zero]
  have hs : ∀ l, sgn T j • ((T.deg l - T.deg j + 1).negOnePow : ℤ) •
      (T.δ j l * A.d ((x : ι → A.A) l)) = -(sgn T l • (T.δ j l * A.d ((x : ι → A.A) l))) := by
    intro l
    rw [smul_smul, ← neg_smul]
    congr 1
    rw [sgn, sgn, ← Units.val_mul, ← Int.negOnePow_add, show T.deg j + (T.deg l - T.deg j + 1) =
      T.deg l + 1 by ring, Int.negOnePow_succ, Units.val_neg]
  simp only [hs, Finset.sum_neg_distrib]
  have hmc : ∀ l, ∑ i, T.δ j i * (T.δ i l * (x : ι → A.A) l) +
      sgn T j • (A.d (T.δ j l) * (x : ι → A.A) l) = 0 := by
    intro l
    rw [← smul_mul_assoc]
    simp only [← mul_assoc, ← Finset.sum_mul, ← add_mul, T.mc j l, zero_mul]
  rw [Finset.sum_comm]
  have := Finset.sum_eq_zero (s := Finset.univ) fun l (_ : l ∈ Finset.univ) ↦ hmc l
  rw [Finset.sum_add_distrib] at this
  simp only [Pi.zero_apply, ZeroMemClass.coe_zero]
  rw [← sub_eq_zero]
  rw [show ∀ a b c d : A.A, a + b + (c + -d) - 0 = (a + c) + (b - d) from fun a b c d ↦ by abel,
    this, zero_add, sub_eq_zero]

theorem dLin_mem (n : ℤ) (x : sub T) (hx : x ∈ gr T n) : dLin T x ∈ gr T (n + 1) := fun j ↦ by
  rw [dLin_apply]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ ↦ ?_)
    (Submodule.smul_of_tower_mem _ _ ?_)
  · have := SetLike.mul_mem_graded (T.δ_mem j i) (hx i)
    convert this using 2; ring
  · have := A.d_mem _ _ (hx j)
    convert this using 2; ring

theorem act_apply (a : A.A) (x : sub T) (i : ι) :
    letI := actModule T
    ((op a • x : sub T) : ι → A.A) i = (x : ι → A.A) i * a := rfl

section Dec

variable [DecidableEq ι]

/-- The column with one entry `f i * r`. -/
def single (i : ι) (r : A.A) : sub T :=
  ⟨Pi.single i (T.f i * r), fun j ↦ by
    by_cases h : j = i
    · subst h; simp only [Pi.single_eq_same, ← mul_assoc, T.f_idem]
    · simp only [Pi.single_eq_of_ne h, mul_zero]⟩

theorem single_mem (i : ι) {m : ℤ} {r : A.A} (hr : r ∈ A.grading m) :
    single T i r ∈ gr T (m + T.deg i) := fun j ↦ by
  by_cases h : j = i
  · subst h
    change (Pi.single j (T.f j * r) : ι → A.A) j ∈ _
    rw [Pi.single_eq_same, add_sub_cancel_right]
    simpa using SetLike.mul_mem_graded (T.f_mem j) hr
  · change (Pi.single i (T.f i * r) : ι → A.A) j ∈ _
    rw [Pi.single_eq_of_ne h]
    exact Submodule.zero_mem _

theorem iSup_gr : ⨆ n, gr T n = ⊤ := by
  classical
  rw [eq_top_iff]
  rintro x -
  have hx : x = ∑ i, ∑ m ∈ (DFinsupp.support (DirectSum.decompose A.grading
      ((x : ι → A.A) i))), single T i (DirectSum.decompose A.grading ((x : ι → A.A) i) m) := by
    apply Subtype.ext; funext j
    simp only [Submodule.coe_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · simp only [single, Pi.single_eq_same, ← Finset.mul_sum]
      rw [DirectSum.sum_support_decompose A.grading]
      exact (x.2 j).symm
    · intro b _ hb
      exact Finset.sum_eq_zero fun m _ ↦ by simp [single, Pi.single_eq_of_ne' hb]
    · simp
  rw [hx]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun m _ ↦
    Submodule.mem_iSup_of_mem (m + T.deg i) (single_mem T i (SetLike.coe_mem _))

theorem isInternal_gr : DirectSum.IsInternal (gr T) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨iSupIndep_gr T, iSup_gr T⟩

/-- **The finite semifree module with a matrix differential.** -/
def module : DifferentialGradedModule.{0, 0, 0} A :=
  letI := actModule T
  haveI := act_isScalarTower T
  letI := (isInternal_gr T).chooseDecomposition
  { M := sub T
    grading := gr T
    smul_mem := fun n m x a hx ha i ↦ by
      change (x : ι → A.A) i * a ∈ _
      have := SetLike.mul_mem_graded (hx i) ha
      convert this using 2; ring
    d := dLin T
    d_comp_d := LinearMap.ext fun x ↦ dLin_dLin T x
    d_mem := dLin_mem T
    leibniz := fun n m x a hx ha ↦ by
      apply Subtype.ext; funext j
      change dFun T (fun i ↦ (x : ι → A.A) i * a) j =
        dFun T x j * a + (n.negOnePow : ℤ) • ((x : ι → A.A) j * A.d a)
      simp only [dFun, ← mul_assoc, add_mul, Finset.sum_mul, smul_mul_assoc]
      rw [A.leibniz _ m _ a (hx j) ha, smul_add, add_assoc]
      congr 2
      rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add, add_sub_cancel] }

/-- The entries of an element. -/
def ent (x : (module T).M) : ι → A.A := (show sub T from x).1

theorem ent_ext {x y : (module T).M} (h : ent T x = ent T y) : x = y :=
  Subtype.ext (p := fun x : ι → A.A ↦ x ∈ sub T) h

theorem f_ent (x : (module T).M) (i : ι) : T.f i * ent T x i = ent T x i :=
  (show sub T from x).2 i

theorem ent_add (x y : (module T).M) : ent T (x + y) = ent T x + ent T y := rfl

theorem ent_sum {α : Type*} (s : Finset α) (g : α → (module T).M) :
    ent T (∑ a ∈ s, g a) = ∑ a ∈ s, ent T (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ent_add, ih]

theorem ent_smul (a : A.A) (x : (module T).M) (i : ι) :
    ent T (op a • x) i = ent T x i * a := rfl

theorem ent_zsmul (c : ℤ) (x : (module T).M) : ent T (c • x) = c • ent T x :=
  map_zsmul (⟨⟨ent T, rfl⟩, ent_add T⟩ : (module T).M →+ (ι → A.A)) c x

theorem ent_d (x : (module T).M) (j : ι) :
    ent T ((module T).d x) j = ∑ i, T.δ j i * ent T x i + sgn T j • A.d (ent T x j) := rfl

theorem mem_grading_iff {n : ℤ} {x : (module T).M} :
    x ∈ (module T).grading n ↔ ∀ i, ent T x i ∈ A.grading (n - T.deg i) := Iff.rfl

/-- The generator at `i`. -/
def gen (i : ι) : (module T).M := single T i (T.f i)

theorem ent_gen (i : ι) : ent T (gen T i) = Pi.single i (T.f i) := by
  change (Pi.single i (T.f i * T.f i) : ι → A.A) = _
  rw [T.f_idem]

/-- The coordinate at `i`. -/
def coord (i : ι) : (module T).M →ₗ[k] A.A where
  toFun x := ent T x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The basis of a finite semifree module with a matrix differential.** -/
def basis : Semifree.Basis (module T) where
  ι := ι
  deg := T.deg
  f := T.f
  f_mem := T.f_mem
  gen := gen T
  gen_mem i := by
    have := single_mem T i (T.f_mem i)
    rwa [zero_add] at this
  gen_f i := by
    apply ent_ext; funext j
    rw [ent_smul, ent_gen]
    by_cases h : j = i
    · subst h; simp [T.f_idem]
    · simp [Pi.single_eq_of_ne h]
  coord := coord T
  coord_smul _ _ _ := rfl
  coord_gen i j := by
    change ent T (gen T j) i = _
    rw [ent_gen]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  f_coord i x := f_ent T x i
  expand x := by
    apply ent_ext; funext j
    rw [ent_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · change ent T (gen T j) j * ent T x j = _
      rw [ent_gen, Pi.single_eq_same, f_ent]
    · intro b _ hb
      change ent T (gen T b) j * _ = 0
      rw [ent_gen, Pi.single_eq_of_ne hb.symm, zero_mul]
    · simp
  coord_mem i n x hx := hx i

end Dec

/-! ### Maps given by matrices, and their cones -/

section Maps

variable {ι' : Type} [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] (T' : Data A ι')

/-- A degree-zero chain map `∑ i g_i x i ↦ ∑ j g'_j (∑ i φ j i * x i)`. -/
structure MapData where
  φ : ι' → ι → A.A
  mem : ∀ j i, φ j i ∈ A.grading (T.deg i - T'.deg j)
  left : ∀ j i, T'.f j * φ j i = φ j i
  right : ∀ j i, φ j i * T.f i = φ j i
  chain : ∀ j l, ∑ i, T'.δ j i * φ i l + sgn T' j • A.d (φ j l) = ∑ i, φ j i * T.δ i l

variable {T T'} (F : MapData T T')

/-- The underlying linear map. -/
def mapLin : (module T).M →ₗ[k] (module T').M where
  toFun x := (⟨fun j ↦ ∑ i, F.φ j i * ent T x i, fun j ↦ by
    simp only [Finset.mul_sum, ← mul_assoc, F.left]⟩ : sub T')
  map_add' x y := ent_ext T' (funext fun j ↦ by
    change ∑ i, F.φ j i * (ent T x i + ent T y i) = _
    simp only [mul_add, Finset.sum_add_distrib]; rfl)
  map_smul' c x := ent_ext T' (funext fun j ↦ by
    change ∑ i, F.φ j i * (c • ent T x i) = _
    simp only [mul_smul_comm, ← Finset.smul_sum]; rfl)

theorem ent_mapLin (x : (module T).M) (j : ι') :
    ent T' (mapLin F x) j = ∑ i, F.φ j i * ent T x i := rfl

/-- **The chain map of a matrix.** -/
def map : module T ⟶ module T' where
  toFun := mapLin F
  map_smul x a := ent_ext T' (funext fun j ↦ by
    rw [ent_smul, ent_mapLin, ent_mapLin, Finset.sum_mul]
    simp only [ent_smul, mul_assoc])
  map_grading n x hx j := by
    change ent T' (mapLin F x) j ∈ _
    rw [ent_mapLin]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have := SetLike.mul_mem_graded (F.mem j i) (hx i)
    convert this using 2 <;> first | ring | rfl
  map_d := LinearMap.ext fun x ↦ ent_ext T' (funext fun j ↦ by
    simp only [LinearMap.comp_apply]
    rw [ent_mapLin, ent_d]
    simp only [ent_d, ent_mapLin, mul_add, Finset.mul_sum, map_sum, mul_smul_comm,
      Finset.smul_sum]
    have hd : ∀ i, A.d (F.φ j i * ent T x i) = A.d (F.φ j i) * ent T x i +
        ((T.deg i - T'.deg j).negOnePow : ℤ) • (F.φ j i * A.d (ent T x i)) :=
      fun i ↦ DGA.leibniz_left A (F.mem j i) _
    simp only [hd, smul_add, Finset.sum_add_distrib]
    have hs : ∀ i, sgn T' j • ((T.deg i - T'.deg j).negOnePow : ℤ) •
        (F.φ j i * A.d (ent T x i)) = F.φ j i * (sgn T i • A.d (ent T x i)) := by
      intro i
      rw [smul_smul, mul_smul_comm, sgn, sgn, ← Units.val_mul, ← Int.negOnePow_add,
        add_sub_cancel]
    simp only [hs]
    have hc := fun l ↦ congrArg (· * ent T x l) (F.chain j l)
    simp only [add_mul, Finset.sum_mul, smul_mul_assoc, mul_assoc] at hc
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    simp only [← hc, Finset.sum_add_distrib]
    simp only [mul_smul_comm]
    rw [Finset.sum_comm]
    abel)

theorem ent_map (x : (module T).M) (j : ι') :
    ent T' ((map F).toFun x) j = ∑ i, F.φ j i * ent T x i := rfl

/-- The cone data: generators of `T'`, and those of `T` one degree lower. -/
def cone : Data A (ι' ⊕ ι) where
  deg := Sum.elim T'.deg fun i ↦ T.deg i - 1
  f := Sum.elim T'.f T.f
  f_mem s := by cases s <;> simp [T'.f_mem, T.f_mem]
  f_idem s := by cases s <;> simp [T'.f_idem, T.f_idem]
  f_d s := by cases s <;> simp [T'.f_d, T.f_d]
  δ
    | .inl j, .inl l => T'.δ j l
    | .inl j, .inr i => F.φ j i
    | .inr _, .inl _ => 0
    | .inr i, .inr l => -T.δ i l
  δ_mem s t := by
    rcases s with j | i <;> rcases t with l | l
    · exact T'.δ_mem j l
    · have := F.mem j l; simp only [Sum.elim_inl, Sum.elim_inr]; convert this using 2; ring
    · exact Submodule.zero_mem _
    · have := Submodule.neg_mem _ (T.δ_mem i l)
      simp only [Sum.elim_inr]; convert this using 2; ring
  δ_left s t := by
    rcases s with j | i <;> rcases t with l | l
    · exact T'.δ_left j l
    · exact F.left j l
    · exact mul_zero _
    · simp [T.δ_left]
  δ_right s t := by
    rcases s with j | i <;> rcases t with l | l
    · exact T'.δ_right j l
    · exact F.right j l
    · exact zero_mul _
    · simp [T.δ_right]
  mc s t := by
    rcases s with j | i <;> rcases t with l | l
    · simp only [Fintype.sum_sum_type, Sum.elim_inl, mul_zero, Finset.sum_const_zero, add_zero]
      exact T'.mc j l
    · simp only [Fintype.sum_sum_type, Sum.elim_inl, mul_neg, Finset.sum_neg_distrib]
      rw [add_comm (∑ i, T'.δ j i * F.φ i l), add_assoc, F.chain j l, neg_add_cancel]
    · simp
    · simp only [Fintype.sum_sum_type, Sum.elim_inr, neg_mul_neg, map_neg, smul_neg, zero_mul,
        Finset.sum_const_zero, zero_add]
      rw [show T.deg i - 1 = T.deg i + -1 by ring, Int.negOnePow_add, Int.negOnePow_neg,
        Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one, mul_neg_one, neg_smul,
        neg_neg]
      exact T.mc i l

/-- An element of the cone from its two parts. -/
def pairE (y : (module T').M) (x : (module T).M) : (module (cone F)).M :=
  (⟨fun s ↦ Sum.elim (ent T' y) (ent T x) s, fun s ↦ by
    rcases s with j | i
    · exact f_ent T' y j
    · exact f_ent T x i⟩ : sub (cone F))

/-- The part in `T'`. -/
def fstE (w : (module (cone F)).M) : (module T').M :=
  (⟨fun j ↦ ent (cone F) w (.inl j), fun j ↦ f_ent (cone F) w (.inl j)⟩ : sub T')

/-- The part in `T`. -/
def sndE (w : (module (cone F)).M) : (module T).M :=
  (⟨fun i ↦ ent (cone F) w (.inr i), fun i ↦ f_ent (cone F) w (.inr i)⟩ : sub T)

theorem fstE_pairE (y : (module T').M) (x : (module T).M) : fstE F (pairE F y x) = y := rfl
theorem sndE_pairE (y : (module T').M) (x : (module T).M) : sndE F (pairE F y x) = x := rfl

theorem fstE_d (w : (module (cone F)).M) :
    fstE F ((module (cone F)).d w) = (module T').d (fstE F w) + mapLin F (sndE F w) := by
  apply ent_ext; funext j
  change ent (cone F) ((module (cone F)).d w) (.inl j) = _
  rw [ent_d, ent_add, Pi.add_apply, ent_d, ent_mapLin, Fintype.sum_sum_type]
  change _ + ((T'.deg j).negOnePow : ℤ) • _ = _
  rw [add_right_comm]
  rfl

theorem sndE_d (w : (module (cone F)).M) :
    sndE F ((module (cone F)).d w) = -(module T).d (sndE F w) := by
  apply ent_ext; funext i
  change ent (cone F) ((module (cone F)).d w) (.inr i) = _
  rw [ent_d, ← neg_one_zsmul, ent_zsmul, Pi.smul_apply, ent_d, Fintype.sum_sum_type]
  change ∑ l, (0 : A.A) * _ + ∑ l, -T.δ i l * _ + ((T.deg i - 1).negOnePow : ℤ) • _ = _
  rw [show T.deg i - 1 = T.deg i + -1 by ring, Int.negOnePow_add, Int.negOnePow_neg,
    Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one, mul_neg_one]
  simp only [zero_mul, Finset.sum_const_zero, zero_add, neg_mul, Finset.sum_neg_distrib, neg_smul,
    smul_add, one_smul]
  rfl

theorem mem_cone_iff {m : ℤ} {w : (module (cone F)).M} :
    w ∈ (module (cone F)).grading m ↔
      fstE F w ∈ (module T').grading m ∧ sndE F w ∈ (module T).grading (m + 1) := by
  constructor
  · intro h
    refine ⟨fun j ↦ h (.inl j), fun i ↦ ?_⟩
    have := h (.inr i)
    change _ ∈ A.grading (m - (T.deg i - 1)) at this
    convert this using 2 <;> first | ring | rfl
  · rintro ⟨h1, h2⟩ (j | i)
    · exact h1 j
    · have := h2 i
      change _ ∈ A.grading (m - (T.deg i - 1))
      convert this using 2 <;> first | ring | rfl

theorem eq_zero_of_parts {w : (module (cone F)).M} (h1 : fstE F w = 0) (h2 : sndE F w = 0) :
    w = 0 := by
  apply ent_ext; funext s
  rcases s with j | i
  · exact congrArg (fun z ↦ ent T' z j) h1
  · exact congrArg (fun z ↦ ent T z i) h2

/-- **A matrix chain map with acyclic cone is a quasi-isomorphism.** -/
theorem isQuasiIsomorphism_map (hC : (module (cone F)).toCochainComplex.Acyclic) :
    DifferentialGradedModule.General.IsQuasiIsomorphism (map F) := by
  intro n
  refine ⟨fun y hy hdy ↦ ?_, fun x hx hdx ⟨z, hz, hdz⟩ ↦ ?_⟩
  · have hw : pairE F y 0 ∈ (module (cone F)).grading (n - 1 + 1) := by
      rw [mem_cone_iff, sub_add_cancel]
      exact ⟨hy, Submodule.zero_mem _⟩
    have hdw : (module (cone F)).d (pairE F y 0) = 0 := eq_zero_of_parts F
      (by rw [fstE_d, fstE_pairE, sndE_pairE, hdy, map_zero, add_zero])
      (by rw [sndE_d, sndE_pairE, map_zero, neg_zero])
    obtain ⟨u, hu, hdu⟩ := DifferentialGradedModule.exists_d_eq_of_acyclic hC (n - 1) _ hw hdw
    have hu' := (mem_cone_iff F).mp hu
    rw [sub_add_cancel] at hu'
    refine ⟨sndE F u, hu'.2, ?_, fstE F u, hu'.1, ?_⟩
    · have := congrArg (sndE F) hdu
      rw [sndE_d, sndE_pairE, neg_eq_zero] at this
      exact this
    · have := congrArg (fstE F) hdu
      rw [fstE_d, fstE_pairE] at this
      rw [← this]
      exact (add_sub_cancel_right _ _).symm
  · have hw : pairE F (-z) x ∈ (module (cone F)).grading (n - 2 + 1) := by
      rw [mem_cone_iff, show n - 2 + 1 + 1 = n by ring, show n - 2 + 1 = n - 1 by ring]
      exact ⟨Submodule.neg_mem _ hz, hx⟩
    have hdw : (module (cone F)).d (pairE F (-z) x) = 0 := eq_zero_of_parts F
      (by rw [fstE_d, fstE_pairE, sndE_pairE, map_neg, hdz]; exact neg_add_cancel _)
      (by rw [sndE_d, sndE_pairE, hdx, neg_zero])
    obtain ⟨u, hu, hdu⟩ := DifferentialGradedModule.exists_d_eq_of_acyclic hC (n - 2) _ hw hdw
    have hu' := (mem_cone_iff F).mp hu
    refine ⟨-sndE F u, ?_, ?_⟩
    · have := Submodule.neg_mem _ hu'.2
      convert this using 2; ring
    · have := congrArg (sndE F) hdu
      rw [sndE_d, sndE_pairE] at this
      rw [map_neg, this]

end Maps

end IntegralARC.Kernel.TwistCol
