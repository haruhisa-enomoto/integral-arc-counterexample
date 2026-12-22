module

public import IntegralARC.Endomorphism.WedgePresentation
public import IntegralARC.Endomorphism.ExtVanishing
public import IntegralARC.Endomorphism.ExtMaps

/-! # Ext of the wedge pushout

The presentation K → U ⊞ V → C gives a single restriction map in each
degree. Under the three adjunctions this is the difference of the two
arm maps. It is onto in degree zero and an isomorphism in positive
degrees. This gives End(C) ≅ R and vanishing of all positive self-Ext.
The same presentation with the regular target proves infinite grade.
-/

namespace IntegralARC.Endomorphism.Wedge

open TensorProduct CategoryTheory CategoryTheory.Abelian MulOpposite
open IntegralARC.Endomorphism IntegralARC.Endomorphism.WedgeAlg
open IntegralARC.Endomorphism.TriAlg3 (TriMod3)

universe u

/-! ## Identifying the two restrictions by adjunction -/

noncomputable section AbstractWedgeExt

open ExtMaps

/-- The pushout presentation, the three corner adjunctions and the
comparison isomorphisms identifying the two restrictions with the arms. -/
private structure WedgeExtSetup
    {𝒞A 𝒞W 𝒞₁ 𝒞₂ 𝒞₀ 𝒞Ξ : Type (u + 1)}
    [Category.{u} 𝒞A] [Category.{u} 𝒞W] [Category.{u} 𝒞₁]
    [Category.{u} 𝒞₂] [Category.{u} 𝒞₀] [Category.{u} 𝒞Ξ]
    [Abelian 𝒞A] [Abelian 𝒞W] [Abelian 𝒞₁] [Abelian 𝒞₂] [Abelian 𝒞₀] [Abelian 𝒞Ξ]
    [HasExt.{u} 𝒞A] [HasExt.{u} 𝒞W] [HasExt.{u} 𝒞₁]
    [HasExt.{u} 𝒞₂] [HasExt.{u} 𝒞₀] [HasExt.{u} 𝒞Ξ]
    (R₁ : 𝒞A ⥤ 𝒞₁) [R₁.Additive] [Limits.PreservesFiniteLimits R₁] [Limits.PreservesFiniteColimits R₁]
    (R₂ : 𝒞A ⥤ 𝒞₂) [R₂.Additive] [Limits.PreservesFiniteLimits R₂] [Limits.PreservesFiniteColimits R₂]
    (H₁ : 𝒞A ⥤ 𝒞W) [H₁.Additive] [Limits.PreservesFiniteLimits H₁] [Limits.PreservesFiniteColimits H₁]
    (H₂ : 𝒞A ⥤ 𝒞W) [H₂.Additive] [Limits.PreservesFiniteLimits H₂] [Limits.PreservesFiniteColimits H₂]
    (BM : 𝒞W ⥤ 𝒞₀) [BM.Additive] [Limits.PreservesFiniteLimits BM] [Limits.PreservesFiniteColimits BM]
    (BI : 𝒞W ⥤ 𝒞₀) [BI.Additive] [Limits.PreservesFiniteLimits BI] [Limits.PreservesFiniteColimits BI]
    (F₁ : 𝒞₁ ⥤ 𝒞₀) [F₁.Additive] [Limits.PreservesFiniteLimits F₁] [Limits.PreservesFiniteColimits F₁]
    (F₂ : 𝒞₂ ⥤ 𝒞₀) [F₂.Additive] [Limits.PreservesFiniteLimits F₂] [Limits.PreservesFiniteColimits F₂]
    (I₁ : 𝒞₁ ⥤ 𝒞Ξ) [I₁.Additive] [Limits.PreservesFiniteLimits I₁] [Limits.PreservesFiniteColimits I₁]
    (I₂ : 𝒞₂ ⥤ 𝒞Ξ) [I₂.Additive] [Limits.PreservesFiniteLimits I₂] [Limits.PreservesFiniteColimits I₂]
    (Z₀ : 𝒞₀ ⥤ 𝒞Ξ) [Z₀.Additive] [Limits.PreservesFiniteLimits Z₀] [Limits.PreservesFiniteColimits Z₀]
    (E₁ : 𝒞Ξ ⥤ 𝒞₁) [E₁.Additive] [Limits.PreservesFiniteLimits E₁] [Limits.PreservesFiniteColimits E₁]
    (E₂ : 𝒞Ξ ⥤ 𝒞₂) [E₂.Additive] [Limits.PreservesFiniteLimits E₂] [Limits.PreservesFiniteColimits E₂]
    (E₀ : 𝒞Ξ ⥤ 𝒞₀) [E₀.Additive] [Limits.PreservesFiniteLimits E₀] [Limits.PreservesFiniteColimits E₀]
    where
  adj₁ : I₁ ⊣ E₁
  adj₂ : I₂ ⊣ E₂
  adj₀ : Z₀ ⊣ E₀
  M : 𝒞A
  C : 𝒞Ξ
  eF₁ : R₁ ⋙ F₁ ≅ H₁ ⋙ BM
  eF₂ : R₂ ⋙ F₂ ≅ H₂ ⋙ BI
  eE₀I₁ : I₁ ⋙ E₀ ≅ F₁
  eE₀I₂ : I₂ ⋙ E₀ ≅ F₂
  eH₂P : H₂.obj M ≅ H₁.obj M
  eE₁C : E₁.obj C ≅ R₁.obj M
  eE₂C : E₂.obj C ≅ R₂.obj M
  eE₀C : E₀.obj C ≅ F₂.obj (R₂.obj M)
  jNat : BM ⟶ BI
  f₁ : Z₀.obj (F₁.obj (R₁.obj M)) ⟶ I₁.obj (R₁.obj M)
  fC : I₂.obj (R₂.obj M) ⟶ C
  τ₁ : Z₀.obj (F₁.obj (R₁.obj M)) ⟶ I₂.obj (R₂.obj M)
  τ₂ : I₁.obj (R₁.obj M) ⟶ C
  sq : CommSq f₁ τ₁ τ₂ fC
  presentation : sq.shortComplex.ShortExact
  hτ₂_E₁ : adj₁.homEquiv (R₁.obj M) C τ₂ ≫ eE₁C.hom = 𝟙 (R₁.obj M)
  hfC_E₂ : adj₂.homEquiv (R₂.obj M) C fC ≫ eE₂C.hom = 𝟙 (R₂.obj M)
  hf₁_E₀ : adj₀.homEquiv (F₁.obj (R₁.obj M)) (I₁.obj (R₁.obj M)) f₁ = eE₀I₁.inv.app (R₁.obj M)
  hτ₂_E₀ : E₀.map τ₂ =
    eE₀I₁.hom.app (R₁.obj M) ≫
      (eF₁.hom.app M ≫ jNat.app (H₁.obj M) ≫ BI.map eH₂P.inv ≫ eF₂.inv.app M) ≫ eE₀C.inv
  hτ₁_E₀ : adj₀.homEquiv (F₁.obj (R₁.obj M)) (I₂.obj (R₂.obj M)) τ₁ =
    (eF₁.hom.app M ≫ jNat.app (H₁.obj M) ≫ BI.map eH₂P.inv ≫ eF₂.inv.app M) ≫ eE₀I₂.inv.app (R₂.obj M)
  hfC_E₀ : E₀.map fC = eE₀I₂.hom.app (R₂.obj M) ≫ eE₀C.inv
  box₁ : ∀ n : ℕ, Ext (R₁.obj M) (R₁.obj M) n ≃+ Ext M M n
  hbox₁ : ∀ (n : ℕ) (α : Ext M M n), box₁ n (α.mapExactFunctor R₁) = α
  box₂ : ∀ n : ℕ, Ext (R₂.obj M) (R₂.obj M) n ≃+ Ext M M n
  hbox₂ : ∀ (n : ℕ) (α : Ext M M n), box₂ n (α.mapExactFunctor R₂) = α
  box₀ : ∀ n : ℕ, Ext (BM.obj (H₁.obj M)) (BI.obj (H₁.obj M)) n ≃+ Ext (H₁.obj M) (H₁.obj M) n
  hbox₀_comp : ∀ (n : ℕ) (γ : Ext (H₁.obj M) (H₁.obj M) n),
    box₀ n ((γ.mapExactFunctor BM).comp (Ext.mk₀ (jNat.app (H₁.obj M))) (add_zero n)) = γ
  hbox₀_pre : ∀ (n : ℕ) (γ : Ext (H₁.obj M) (H₁.obj M) n),
    box₀ n ((Ext.mk₀ (jNat.app (H₁.obj M))).comp (γ.mapExactFunctor BI) (zero_add n)) = γ
  eval₁ : ∀ n : ℕ, Ext (H₁.obj M) (H₁.obj M) n →+ Ext M M n
  eval₂ : ∀ n : ℕ, Ext (H₁.obj M) (H₁.obj M) n →+ Ext M M n
  heval₁_arm₁ : ∀ (n : ℕ) (α : Ext M M n), eval₁ n (α.mapExactFunctor H₁) = α
  heval₂_arm₁_succ : ∀ (m : ℕ) (α : Ext M M (m + 1)), eval₂ (m + 1) (α.mapExactFunctor H₁) = 0
  heval₁_arm₂_succ : ∀ (m : ℕ) (α : Ext M M (m + 1)),
    eval₁ (m + 1) (((Ext.mk₀ eH₂P.inv).comp (α.mapExactFunctor H₂) (zero_add (m + 1))).comp
      (Ext.mk₀ eH₂P.hom) (add_zero (m + 1))) = 0
  heval₂_arm₂ : ∀ (n : ℕ) (α : Ext M M n),
    eval₂ n (((Ext.mk₀ eH₂P.inv).comp (α.mapExactFunctor H₂) (zero_add n)).comp
      (Ext.mk₀ eH₂P.hom) (add_zero n)) = α
  harm₁_zero_bij : Function.Bijective (fun α : Ext M M 0 ↦ α.mapExactFunctor H₁)
  hwedge_succ_bij : ∀ m : ℕ,
    Function.Bijective (fun γ : Ext (H₁.obj M) (H₁.obj M) (m + 1) ↦ (eval₁ (m + 1) γ, eval₂ (m + 1) γ))

namespace WedgeExtSetup

variable {𝒞A 𝒞W 𝒞₁ 𝒞₂ 𝒞₀ 𝒞Ξ : Type (u + 1)}
  [Category.{u} 𝒞A] [Category.{u} 𝒞W] [Category.{u} 𝒞₁]
  [Category.{u} 𝒞₂] [Category.{u} 𝒞₀] [Category.{u} 𝒞Ξ]
  [Abelian 𝒞A] [Abelian 𝒞W] [Abelian 𝒞₁] [Abelian 𝒞₂] [Abelian 𝒞₀] [Abelian 𝒞Ξ]
  [HasExt.{u} 𝒞A] [HasExt.{u} 𝒞W] [HasExt.{u} 𝒞₁]
  [HasExt.{u} 𝒞₂] [HasExt.{u} 𝒞₀] [HasExt.{u} 𝒞Ξ]
  {R₁ : 𝒞A ⥤ 𝒞₁} [R₁.Additive] [Limits.PreservesFiniteLimits R₁] [Limits.PreservesFiniteColimits R₁]
  {R₂ : 𝒞A ⥤ 𝒞₂} [R₂.Additive] [Limits.PreservesFiniteLimits R₂] [Limits.PreservesFiniteColimits R₂]
  {H₁ : 𝒞A ⥤ 𝒞W} [H₁.Additive] [Limits.PreservesFiniteLimits H₁] [Limits.PreservesFiniteColimits H₁]
  {H₂ : 𝒞A ⥤ 𝒞W} [H₂.Additive] [Limits.PreservesFiniteLimits H₂] [Limits.PreservesFiniteColimits H₂]
  {BM : 𝒞W ⥤ 𝒞₀} [BM.Additive] [Limits.PreservesFiniteLimits BM] [Limits.PreservesFiniteColimits BM]
  {BI : 𝒞W ⥤ 𝒞₀} [BI.Additive] [Limits.PreservesFiniteLimits BI] [Limits.PreservesFiniteColimits BI]
  {F₁ : 𝒞₁ ⥤ 𝒞₀} [F₁.Additive] [Limits.PreservesFiniteLimits F₁] [Limits.PreservesFiniteColimits F₁]
  {F₂ : 𝒞₂ ⥤ 𝒞₀} [F₂.Additive] [Limits.PreservesFiniteLimits F₂] [Limits.PreservesFiniteColimits F₂]
  {I₁ : 𝒞₁ ⥤ 𝒞Ξ} [I₁.Additive] [Limits.PreservesFiniteLimits I₁] [Limits.PreservesFiniteColimits I₁]
  {I₂ : 𝒞₂ ⥤ 𝒞Ξ} [I₂.Additive] [Limits.PreservesFiniteLimits I₂] [Limits.PreservesFiniteColimits I₂]
  {Z₀ : 𝒞₀ ⥤ 𝒞Ξ} [Z₀.Additive] [Limits.PreservesFiniteLimits Z₀] [Limits.PreservesFiniteColimits Z₀]
  {E₁ : 𝒞Ξ ⥤ 𝒞₁} [E₁.Additive] [Limits.PreservesFiniteLimits E₁] [Limits.PreservesFiniteColimits E₁]
  {E₂ : 𝒞Ξ ⥤ 𝒞₂} [E₂.Additive] [Limits.PreservesFiniteLimits E₂] [Limits.PreservesFiniteColimits E₂]
  {E₀ : 𝒞Ξ ⥤ 𝒞₀} [E₀.Additive] [Limits.PreservesFiniteLimits E₀] [Limits.PreservesFiniteColimits E₀]
  (S : WedgeExtSetup R₁ R₂ H₁ H₂ BM BI F₁ F₂ I₁ I₂ Z₀ E₁ E₂ E₀)

private def phi : F₁.obj (R₁.obj S.M) ⟶ F₂.obj (R₂.obj S.M) :=
  S.eF₁.hom.app S.M ≫ S.jNat.app (H₁.obj S.M) ≫ BI.map S.eH₂P.inv ≫ S.eF₂.inv.app S.M

private abbrev arm₁ (n : ℕ) (α : Ext S.M S.M n) : Ext (H₁.obj S.M) (H₁.obj S.M) n :=
  α.mapExactFunctor H₁

private abbrev arm₂ (n : ℕ) (α : Ext S.M S.M n) : Ext (H₁.obj S.M) (H₁.obj S.M) n :=
  ((Ext.mk₀ S.eH₂P.inv).comp (α.mapExactFunctor H₂) (zero_add n)).comp
    (Ext.mk₀ S.eH₂P.hom) (add_zero n)

private def extI₁Equiv (n : ℕ) : Ext (I₁.obj (R₁.obj S.M)) S.C n ≃+ Ext S.M S.M n :=
  let e1 := S.adj₁.extEquiv (X := R₁.obj S.M) (Y := S.C) (n := n)
  let e2 := ExtMaps.iso (Iso.refl (R₁.obj S.M)) S.eE₁C n
  e1.trans (e2.trans (S.box₁ n))

private def extI₂Equiv (n : ℕ) : Ext (I₂.obj (R₂.obj S.M)) S.C n ≃+ Ext S.M S.M n :=
  let e1 := S.adj₂.extEquiv (X := R₂.obj S.M) (Y := S.C) (n := n)
  let e2 := ExtMaps.iso (Iso.refl (R₂.obj S.M)) S.eE₂C n
  e1.trans (e2.trans (S.box₂ n))

private def isoR : E₀.obj S.C ≅ BI.obj (H₁.obj S.M) :=
  S.eE₀C ≪≫ S.eF₂.app S.M ≪≫ BI.mapIso S.eH₂P

private def extZ₀Equiv (n : ℕ) :
    Ext (Z₀.obj (F₁.obj (R₁.obj S.M))) S.C n ≃+ Ext (H₁.obj S.M) (H₁.obj S.M) n :=
  S.adj₀.extEquiv.trans ((ExtMaps.iso (S.eF₁.app S.M) S.isoR n).trans (S.box₀ n))

private lemma extI₁Equiv_symm_eq (n : ℕ) (α : Ext S.M S.M n) :
    (S.extI₁Equiv n).symm α =
      ((α.mapExactFunctor R₁).mapExactFunctor I₁).comp (Ext.mk₀ S.τ₂) (add_zero n) := by
  apply (S.extI₁Equiv n).injective
  rw [AddEquiv.apply_symm_apply]
  symm
  simp only [extI₁Equiv, AddEquiv.trans_apply, iso_refl_left]
  rw [S.adj₁.extEquiv_naturality_left, S.adj₁.extEquiv_mk₀,
    Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, S.hτ₂_E₁, Ext.comp_mk₀_id, S.hbox₁]

private lemma extI₂Equiv_symm_eq (n : ℕ) (α : Ext S.M S.M n) :
    (S.extI₂Equiv n).symm α =
      ((α.mapExactFunctor R₂).mapExactFunctor I₂).comp (Ext.mk₀ S.fC) (add_zero n) := by
  apply (S.extI₂Equiv n).injective
  rw [AddEquiv.apply_symm_apply]
  symm
  simp only [extI₂Equiv, AddEquiv.trans_apply, iso_refl_left]
  rw [S.adj₂.extEquiv_naturality_left, S.adj₂.extEquiv_mk₀,
    Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, S.hfC_E₂, Ext.comp_mk₀_id, S.hbox₂]

private lemma extZ₀Equiv_comp_f₁ (n : ℕ) (α : Ext S.M S.M n) :
    S.extZ₀Equiv n ((Ext.mk₀ S.f₁).comp ((S.extI₁Equiv n).symm α) (zero_add n)) = S.arm₁ n α := by
  rw [S.extI₁Equiv_symm_eq n α]
  let α₁ := α.mapExactFunctor R₁
  have h1 :
      S.adj₀.extEquiv
        ((Ext.mk₀ S.f₁).comp ((α₁.mapExactFunctor I₁).comp (Ext.mk₀ S.τ₂) (add_zero n)) (zero_add n)) =
      (α₁.mapExactFunctor F₁).comp (Ext.mk₀ (S.phi ≫ S.eE₀C.inv)) (add_zero n) := by
    rw [S.adj₀.extEquiv_naturality_right, S.adj₀.extEquiv_mk₀,
      Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
    have h := ExtMaps.naturality S.eE₀I₁.hom α₁
      (S.adj₀.homEquiv _ _ S.f₁) (E₀.map S.τ₂) (𝟙 _) (S.phi ≫ S.eE₀C.inv)
      (by rw [S.hf₁_E₀, Iso.inv_hom_id_app]) S.hτ₂_E₀
    rw [Ext.comp_mapExactFunctor, transport_left_id] at h
    exact h
  have hphiR : (S.phi ≫ S.eE₀C.inv) ≫ S.isoR.hom = S.eF₁.hom.app S.M ≫ S.jNat.app (H₁.obj S.M) := by
    dsimp [phi, isoR]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id_app_assoc,
      ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.comp_id]
  change S.box₀ n (transport (S.eF₁.inv.app S.M) S.isoR.hom
    (S.adj₀.extEquiv ((Ext.mk₀ S.f₁).comp
      ((α₁.mapExactFunctor I₁).comp (Ext.mk₀ S.τ₂) (add_zero n)) (zero_add n)))) = _
  rw [h1, transport_post, ← Ext.comp_mapExactFunctor α R₁ F₁,
    ExtMaps.naturality S.eF₁.hom α _ _ (𝟙 _) _ (Iso.inv_hom_id_app S.eF₁ S.M) hphiR,
    Ext.comp_mapExactFunctor, transport_left_id]
  exact S.hbox₀_comp n (S.arm₁ n α)

private lemma extZ₀Equiv_comp_τ₁ (n : ℕ) (α : Ext S.M S.M n) :
    S.extZ₀Equiv n ((Ext.mk₀ S.τ₁).comp ((S.extI₂Equiv n).symm α) (zero_add n)) = S.arm₂ n α := by
  rw [S.extI₂Equiv_symm_eq n α]
  let α₂ := α.mapExactFunctor R₂
  have h1 :
      S.adj₀.extEquiv
        ((Ext.mk₀ S.τ₁).comp ((α₂.mapExactFunctor I₂).comp (Ext.mk₀ S.fC) (add_zero n)) (zero_add n)) =
      transport S.phi S.eE₀C.inv (α₂.mapExactFunctor F₂) := by
    rw [S.adj₀.extEquiv_naturality_right, S.adj₀.extEquiv_mk₀,
      Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
    have h := ExtMaps.naturality S.eE₀I₂.hom α₂
      (S.adj₀.homEquiv _ _ S.τ₁) (E₀.map S.fC) S.phi S.eE₀C.inv
      (by rw [S.hτ₁_E₀, Category.assoc, Iso.inv_hom_id_app]; exact Category.comp_id S.phi) S.hfC_E₀
    rw [Ext.comp_mapExactFunctor] at h
    exact h
  have hL : S.eF₁.inv.app S.M ≫ S.phi =
      S.jNat.app (H₁.obj S.M) ≫ BI.map S.eH₂P.inv ≫ S.eF₂.inv.app S.M := by
    dsimp [phi]
    rw [← Category.assoc (S.eF₁.inv.app S.M), Iso.inv_hom_id_app, Category.id_comp]
  have hR : S.eE₀C.inv ≫ S.isoR.hom = S.eF₂.hom.app S.M ≫ BI.map S.eH₂P.hom := by
    dsimp [isoR]
    rw [← Category.assoc S.eE₀C.inv S.eE₀C.hom, Iso.inv_hom_id, Category.id_comp]
  change S.box₀ n (transport (S.eF₁.inv.app S.M) S.isoR.hom
    (S.adj₀.extEquiv ((Ext.mk₀ S.τ₁).comp
      ((α₂.mapExactFunctor I₂).comp (Ext.mk₀ S.fC) (add_zero n)) (zero_add n)))) = _
  rw [h1, transport_transport, ← Ext.comp_mapExactFunctor α R₂ F₂,
    ExtMaps.naturality S.eF₂.hom α _ _ (S.jNat.app _ ≫ BI.map S.eH₂P.inv) _
      (by rw [hL, Category.assoc, Category.assoc, Iso.inv_hom_id_app]
          exact congrArg (S.jNat.app _ ≫ ·) (Category.comp_id _)) hR,
    Ext.comp_mapExactFunctor]
  refine Eq.trans ?_ (S.hbox₀_pre n (S.arm₂ n α))
  rw [arm₂, ← transport_eq, map_transport]
  simp only [transport, Ext.mk₀_comp_mk₀_assoc]

open PushoutExt

/-- After adjunction, restriction to the common vertex is the first arm. -/
private lemma restrict₁ {n : ℕ} (a : Ext (I₁.obj (R₁.obj S.M)) S.C n) :
    S.extZ₀Equiv n (res S.f₁ a) = S.arm₁ n (S.extI₁Equiv n a) := by
  simpa only [AddEquiv.symm_apply_apply] using S.extZ₀Equiv_comp_f₁ n (S.extI₁Equiv n a)

/-- The other restriction is the second arm. -/
private lemma restrict₂ {n : ℕ} (b : Ext (I₂.obj (R₂.obj S.M)) S.C n) :
    S.extZ₀Equiv n (res S.τ₁ b) = S.arm₂ n (S.extI₂Equiv n b) := by
  simpa only [AddEquiv.symm_apply_apply] using S.extZ₀Equiv_comp_τ₁ n (S.extI₂Equiv n b)

/-- In degree zero either arm covers the overlap. In positive degrees the
two arms give its two coordinates, so their difference is onto in all degrees. -/
private lemma difference_surjective {n : ℕ}
    (z : Ext (Z₀.obj (F₁.obj (R₁.obj S.M))) S.C n) :
    ∃ (a : Ext (I₁.obj (R₁.obj S.M)) S.C n) (b : Ext (I₂.obj (R₂.obj S.M)) S.C n),
      res S.f₁ a - res S.τ₁ b = z := by
  cases n with
  | zero =>
    obtain ⟨a, ha⟩ := S.harm₁_zero_bij.surjective (S.extZ₀Equiv 0 z)
    refine ⟨(S.extI₁Equiv 0).symm a, 0, (S.extZ₀Equiv 0).injective ?_⟩
    rw [show res S.τ₁ (W := S.C) (n := 0) 0 = 0 by simp [res], sub_zero,
      S.restrict₁, AddEquiv.apply_symm_apply]
    exact ha
  | succ m =>
    let w := S.extZ₀Equiv (m+1) z
    refine ⟨(S.extI₁Equiv _).symm (S.eval₁ _ w),
      (S.extI₂Equiv _).symm (-S.eval₂ _ w), (S.extZ₀Equiv _).injective ?_⟩
    rw [map_sub, S.restrict₁, S.restrict₂, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    apply (S.hwedge_succ_bij m).injective
    simp only [arm₁, arm₂, map_sub, S.heval₁_arm₁, S.heval₁_arm₂_succ, S.heval₂_arm₁_succ,
      S.heval₂_arm₂, sub_zero, zero_sub, neg_neg]
    rfl

/-- A compatible pair has zero components in positive degrees. -/
private lemma compatible_zero (n : ℕ) (a : Ext (I₁.obj (R₁.obj S.M)) S.C (n+1))
    (b : Ext (I₂.obj (R₂.obj S.M)) S.C (n+1)) (h : res S.f₁ a = res S.τ₁ b) :
    a = 0 ∧ b = 0 := by
  have he := congrArg (S.extZ₀Equiv _) h
  rw [S.restrict₁, S.restrict₂] at he
  constructor
  · apply (S.extI₁Equiv _).injective
    simpa only [arm₁, arm₂, S.heval₁_arm₁, S.heval₁_arm₂_succ, map_zero] using
      congrArg (S.eval₁ _) he
  · apply (S.extI₂Equiv _).injective
    simpa only [arm₁, arm₂, S.heval₂_arm₁_succ, S.heval₂_arm₂, map_zero] using
      congrArg (S.eval₂ _) he.symm

private theorem ext_C_succ_zero (n : ℕ) : Subsingleton (Ext S.C S.C (n + 1)) :=
  PushoutExt.ext_succ S.presentation S.difference_surjective (S.compatible_zero n)

private lemma end_C_injective :
    Function.Injective (fun f : S.C ⟶ S.C ↦ S.extI₂Equiv 0 (Ext.mk₀ (S.fC ≫ f))) := by
  apply (S.extI₂Equiv 0).injective.comp
  apply (Ext.mk₀_bijective _ _).injective.comp
  apply PushoutExt.hom_injective S.presentation
  intro a b h
  have he := congrArg (S.extZ₀Equiv 0) h
  rw [S.restrict₁, S.restrict₁] at he
  exact (S.extI₁Equiv 0).injective (S.harm₁_zero_bij.injective he)

private lemma end_C_eval_of_comm (fM : S.M ⟶ S.M) (fC_end : S.C ⟶ S.C)
    (hcomm : (I₂.map (R₂.map fM)) ≫ S.fC = S.fC ≫ fC_end) :
    S.extI₂Equiv 0 (Ext.mk₀ (S.fC ≫ fC_end)) = Ext.mk₀ fM := by
  have hsymm := S.extI₂Equiv_symm_eq 0 (Ext.mk₀ fM)
  rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, hcomm] at hsymm
  rw [← hsymm, AddEquiv.apply_symm_apply]

end WedgeExtSetup

end AbstractWedgeExt

@[expose] public noncomputable section

/-! ## Application to `AlgΞ R A ε` and `ModC R A ε` -/

section Core

variable (R : Type u) [CommRing R]
variable (A : Type u) [Ring A] [Algebra R A]
variable (ε : A →ₐ[R] R)

section NaturalIsos

variable [Module.Free R A] [Module.Finite R A]

/-- Scalar multiplication endomorphism `r • 𝟙 C` on `ModC R A ε`. -/
def smulIdC (r : R) :
    ModuleCat.of (AlgΞ R A ε) (ModC R A ε) ⟶ ModuleCat.of (AlgΞ R A ε) (ModC R A ε) :=
  ModuleCat.ofHom
    { toFun := fun c ↦ r • c
      map_add' := fun c₁ c₂ ↦ smul_add r c₁ c₂
      map_smul' := fun ξ c ↦ by
        change r • (ξ • c) = ξ • (r • c)
        rw [smul_comm] }

set_option maxHeartbeats 2000000 in
/-- Instantiation of `WedgeExtSetup` for `AlgΞ R A ε` and `ModC R A ε`. -/
private def wedgeExtSetup :
    WedgeExtSetup
      (BoxMod.rightFunctor R A (AlgJ₁ R A ε) (ModL₁ R A ε))
      (BoxMod.rightFunctor R A (AlgJ₂ R A) (ModL₂ R A))
      (armFunctor₁ R A ε)
      (armFunctor₂ R A ε)
      (BoxMod.rightFunctor R (WedgeAlg R A) A (AugModR R A ε))
      (BoxMod.rightFunctor R (WedgeAlg R A) A (CoindRegular R A))
      (functorF₁ R A ε)
      (functorF₂ R A ε)
      (indI₁ R A ε)
      (indI₂ R A ε)
      (TriAlg3.extZero₀ (R := R) (S₁ := AlgA₁ R A ε) (S₂ := AlgA₂ R A) (S₀ := AlgA₀ R A)
        (U₁ := BimodU₁ R A ε) (U₂ := BimodU₂ R A ε))
      (TriAlg3.eval₁ (R := R) (S₁ := AlgA₁ R A ε) (S₂ := AlgA₂ R A) (S₀ := AlgA₀ R A)
        (U₁ := BimodU₁ R A ε) (U₂ := BimodU₂ R A ε))
      (TriAlg3.eval₂ (R := R) (S₁ := AlgA₁ R A ε) (S₂ := AlgA₂ R A) (S₀ := AlgA₀ R A)
        (U₁ := BimodU₁ R A ε) (U₂ := BimodU₂ R A ε))
      (TriAlg3.eval₀ (R := R) (S₁ := AlgA₁ R A ε) (S₂ := AlgA₂ R A) (S₀ := AlgA₀ R A)
        (U₁ := BimodU₁ R A ε) (U₂ := BimodU₂ R A ε)) where
  adj₁ := adjIndI₁ R A ε
  adj₂ := adjIndI₂ R A ε
  adj₀ := TriAlg3.adjExtZero₀ (R := R) (S₁ := AlgA₁ R A ε) (S₂ := AlgA₂ R A) (S₀ := AlgA₀ R A)
    (U₁ := BimodU₁ R A ε) (U₂ := BimodU₂ R A ε)
  M := ModuleCat.of A (AugModR R A ε)
  C := ModuleCat.of (AlgΞ R A ε) (ModC R A ε)
  eF₁ := natIsoF₁ R A ε
  eF₂ := natIsoF₂ R A ε
  eE₀I₁ := eval₀IndI₁NatIso R A ε
  eE₀I₂ := eval₀IndI₂NatIso R A ε
  eH₂P := arm2ToP R A ε
  eE₁C := eval₁CIso R A ε
  eE₂C := eval₂CIso R A ε
  eE₀C := eval₀CIso R A ε
  jNat := BoxMod.rightNatTrans (augToCoind R A ε)
  f₁ := fromOverlap₁ R A ε
  fC := toPushout₂ R A ε
  τ₁ := fromOverlap₂ R A ε
  τ₂ := toPushout₁ R A ε
  sq := wedgeSquare R A ε
  presentation := presentation_shortExact R A ε
  hτ₂_E₁ := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro _; rfl
  hfC_E₂ := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro _; rfl
  hf₁_E₀ := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro _; apply Subtype.ext; rfl
  hτ₂_E₀ := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; apply Subtype.ext
    apply TriMod3.ext
    · have h1 : (0 : AlgA₁ R A ε) • indI₁X₁ R A ε x.1 = indI₁X₁ R A ε x.1 :=
        congrArg (indI₁X₁ R A ε) x.2
      exact h1.symm.trans (zero_smul _ _)
    · rfl
    · rfl
  hτ₁_E₀ := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro _; apply Subtype.ext; rfl
  hfC_E₀ := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; apply Subtype.ext
    apply TriMod3.ext
    · rfl
    · have h2 : (0 : AlgA₂ R A) • indI₂X₂ R A ε x.1 = indI₂X₂ R A ε x.1 :=
        congrArg (indI₂X₂ R A ε) x.2
      exact h2.symm.trans (zero_smul _ _)
    · rfl
  box₁ := fun n ↦ extBoxCoindEquiv R A (AlgJ₁ R A ε) TriAlg2.e₂ TriAlg2.e₂_mul_e₂
    (ModuleCat.of A (AugModR R A ε)) (ModuleCat.of A (AugModR R A ε))
    (ModL₁ R A ε) AuxMod.eval₂Equiv n
  hbox₁ := fun _ α ↦ extBoxCoindEquiv_mapExactFunctor_self R A (AlgJ₁ R A ε) TriAlg2.e₂ TriAlg2.e₂_mul_e₂
    (ModuleCat.of A (AugModR R A ε)) (ModuleCat.of A (AugModR R A ε))
    AuxMod.eval₂Equiv (fun _ ↦ rfl) α
  box₂ := fun n ↦ extBoxCoindEquiv R A (AlgJ₂ R A) TriAlg2.e₂ TriAlg2.e₂_mul_e₂
    (ModuleCat.of A (AugModR R A ε)) (ModuleCat.of A (AugModR R A ε))
    (ModL₂ R A) AuxMod.eval₂Equiv n
  hbox₂ := fun _ α ↦ extBoxCoindEquiv_mapExactFunctor_self R A (AlgJ₂ R A) TriAlg2.e₂ TriAlg2.e₂_mul_e₂
    (ModuleCat.of A (AugModR R A ε)) (ModuleCat.of A (AugModR R A ε))
    AuxMod.eval₂Equiv (fun _ ↦ rfl) α
  box₀ := fun n ↦ extBoxCoindEquiv R (WedgeAlg R A) A (1 : A) (one_mul 1)
    (ModuleCat.of (WedgeAlg R A) (WedgeP R A ε)) (ModuleCat.of (WedgeAlg R A) (WedgeP R A ε))
    (AugModR R A ε) (augIdemOneEquiv R A ε) n
  hbox₀_comp := fun _ γ ↦ extBoxCoindEquiv_comp_rightNatTrans R (WedgeAlg R A) A (1 : A) (one_mul 1)
    (ModuleCat.of (WedgeAlg R A) (WedgeP R A ε)) (ModuleCat.of (WedgeAlg R A) (WedgeP R A ε))
    (AugModR R A ε) (augIdemOneEquiv R A ε) (augToCoind R A ε) (augToCoind_eval_one R A ε) γ
  hbox₀_pre := fun _ γ ↦ extBoxCoindEquiv_rightNatTrans_comp R (WedgeAlg R A) A (1 : A) (one_mul 1)
    (ModuleCat.of (WedgeAlg R A) (WedgeP R A ε)) (ModuleCat.of (WedgeAlg R A) (WedgeP R A ε))
    (AugModR R A ε) (augIdemOneEquiv R A ε) (augToCoind R A ε) (augToCoind_eval_one R A ε) γ
  eval₁ := eval₁Ext R A ε
  eval₂ := eval₂Ext R A ε
  heval₁_arm₁ := eval₁Ext_arm₁Ext R A ε
  heval₂_arm₁_succ := eval₂Ext_arm₁Ext_succ R A ε
  heval₁_arm₂_succ := eval₁Ext_arm₂Ext_succ R A ε
  heval₂_arm₂ := eval₂Ext_arm₂Ext R A ε
  harm₁_zero_bij := arm₁Ext_zero_bijective R A ε
  hwedge_succ_bij := wedge_ext_succ_bijective R A ε

set_option maxHeartbeats 400000 in
/-- Commutativity of scalar multiplication `smulIdC R A ε r` with `toPushout₂ R A ε`. -/
private lemma indI₂_smulIdC_comm (r : R) :
    ((indI₂ R A ε).map
        ((BoxMod.rightFunctor R A (AlgJ₂ R A) (ModL₂ R A)).map ((AugModR.endEquiv R A ε).symm r))) ≫
      toPushout₂ R A ε =
      toPushout₂ R A ε ≫ smulIdC R A ε r := by
  let fM : ModuleCat.of A (AugModR R A ε) ⟶ ModuleCat.of A (AugModR R A ε) :=
    (AugModR.endEquiv R A ε).symm r
  have hbox_r : ∀ z : ModZ₂ R A ε,
      ((BoxMod.rightFunctor R A (AlgJ₂ R A) (ModL₂ R A)).map fM).hom z = r • z := by
    let g₁ : ModZ₂ R A ε →+ ModZ₂ R A ε :=
      ((BoxMod.rightFunctor R A (AlgJ₂ R A) (ModL₂ R A)).map fM).hom.toAddMonoidHom
    let g₂ : ModZ₂ R A ε →+ ModZ₂ R A ε := (LinearMap.lsmul R (ModZ₂ R A ε) r).toAddMonoidHom
    have heq : g₁ = g₂ := boxRight_ext_hom R A (AlgJ₂ R A) (ModuleCat.of A (AugModR R A ε))
      (ModL₂ R A) g₁ g₂ fun m l ↦ by
      have hfm : fM.hom m = (algebraMap R A r) • m := by
        apply AugModR.ext
        change r * m.val = ε (algebraMap R A r) * m.val
        rw [AlgHom.commutes]; rfl
      change boxRightTmul R A (AlgJ₂ R A) (ModuleCat.of A (AugModR R A ε)) (ModL₂ R A) (fM.hom m) l =
        (algebraMap R (AlgA₂ R A) r) • boxRightTmul R A (AlgJ₂ R A) (ModuleCat.of A (AugModR R A ε)) (ModL₂ R A) m l
      rw [hfm, boxRightTmul_smul_left]
    exact fun z ↦ DFunLike.congr_fun heq z
  have hcorner_r : ∀ u : CornerMod R A (CoindRegular R A) (ModZ₂ R A ε),
      (r • u).val = r • u.val := fun u ↦ by
    change (((algebraMap R A r) ⊗ₜ[R] (TriAlg2.e₁ : AlgJ₂ R A)) • u.val) = r • u.val
    have ha : (algebraMap R A r : A) ⊗ₜ[R] (TriAlg2.e₁ : AlgJ₂ R A) =
        r • ((1 : A) ⊗ₜ[R] (TriAlg2.e₁ : AlgJ₂ R A)) := by
      rw [TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
    rw [ha, smul_assoc, u.idem]
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  apply TriMod3.ext
  · exact (smul_zero r).symm
  · exact hbox_r (indI₂X₂ R A ε x)
  · apply F2Obj.ext; apply ArmObj.ext
    · exact CornerMod.ext ((hbox_r (indI₂X₀ R A ε x).val.x₁.val).trans (hcorner_r (indI₂X₀ R A ε x).val.x₁).symm)
    · exact CornerMod.ext ((hbox_r (indI₂X₀ R A ε x).val.x₂.val).trans (hcorner_r (indI₂X₀ R A ε x).val.x₂).symm)
    · exact CornerMod.ext ((hbox_r (indI₂X₀ R A ε x).val.x₀.val).trans (hcorner_r (indI₂X₀ R A ε x).val.x₀).symm)

set_option maxHeartbeats 800000 in
/-- **Theorem 5.3 (part 1, bijectivity)**: `r ↦ smulIdC R A ε r` is bijective onto `End_Ξ(C)`. -/
theorem smulIdC_bijective : Function.Bijective (smulIdC R A ε) := by
  let S := wedgeExtSetup R A ε
  let mk₀E := Equiv.ofBijective _ (Ext.mk₀_bijective (ModuleCat.of A (AugModR R A ε))
    (ModuleCat.of A (AugModR R A ε)))
  let toR : (ModuleCat.of (AlgΞ R A ε) (ModC R A ε) ⟶ ModuleCat.of (AlgΞ R A ε) (ModC R A ε)) → R :=
    fun f ↦ AugModR.endEquiv R A ε (mk₀E.symm (S.extI₂Equiv 0 (Ext.mk₀ (S.fC ≫ f))))
  have hright : ∀ r : R, toR (smulIdC R A ε r) = r := fun r ↦ by
    dsimp only [toR]
    have hval := S.end_C_eval_of_comm ((AugModR.endEquiv R A ε).symm r) (smulIdC R A ε r)
      (indI₂_smulIdC_comm R A ε r)
    have hmk : mk₀E.symm (Ext.mk₀ ((AugModR.endEquiv R A ε).symm r)) = (AugModR.endEquiv R A ε).symm r :=
      mk₀E.symm_apply_apply _
    exact (congrArg (AugModR.endEquiv R A ε) ((congrArg mk₀E.symm hval).trans hmk)).trans
      ((AugModR.endEquiv R A ε).apply_symm_apply r)
  have hinj : Function.Injective toR := fun f₁ f₂ hfeq ↦
    S.end_C_injective (mk₀E.symm.injective ((AugModR.endEquiv R A ε).injective hfeq))
  exact ⟨fun r₁ r₂ hr ↦ by rw [← hright r₁, ← hright r₂, hr],
    fun f ↦ ⟨toR f, hinj (hright (toR f))⟩⟩

/-- **Theorem 5.3 (part 1)**: `End_Ξ(C) ≃ R` with inverse `r ↦ smulIdC R A ε r`. -/
def endCEquivR :
    (ModuleCat.of (AlgΞ R A ε) (ModC R A ε) ⟶ ModuleCat.of (AlgΞ R A ε) (ModC R A ε)) ≃ R :=
  (Equiv.ofBijective (smulIdC R A ε) (smulIdC_bijective R A ε)).symm

/-- **Theorem 5.3 (part 2)**: `Ext^{n+1}_Ξ(C, C) = 0` for all `n : ℕ`. -/
theorem ext_C_succ_zero (n : ℕ) :
    Subsingleton (Ext (ModuleCat.of (AlgΞ R A ε) (ModC R A ε))
      (ModuleCat.of (AlgΞ R A ε) (ModC R A ε)) (n + 1)) :=
  (wedgeExtSetup R A ε).ext_C_succ_zero n

/-! ## Infinite grade of `ModC R A ε` over `AlgΞ R A ε` (Theorem 5.3 part 3) -/

/-- Helper: if `Ext^n` vanishes on the three corner pieces `Z₁, Z₂, F₁(Z₁)` into `eval_i W`,
then `Ext^n_Ξ(C, W) = 0` for all `n`. -/
lemma ext_C_zero_of_corners (W : ModuleCat.{u} (AlgΞ R A ε))
    (h₁ : ∀ n, Subsingleton (Ext (modZ₁Cat R A ε)
      ((TriAlg3.eval₁ (R := R) (S₁ := AlgA₁ R A ε) (S₂ := AlgA₂ R A) (S₀ := AlgA₀ R A)
        (U₁ := BimodU₁ R A ε) (U₂ := BimodU₂ R A ε)).obj W) n))
    (h₂ : ∀ n, Subsingleton (Ext (modZ₂Cat R A ε)
      ((TriAlg3.eval₂ (R := R) (S₁ := AlgA₁ R A ε) (S₂ := AlgA₂ R A) (S₀ := AlgA₀ R A)
        (U₁ := BimodU₁ R A ε) (U₂ := BimodU₂ R A ε)).obj W) n))
    (h₀ : ∀ n, Subsingleton (Ext ((functorF₁ R A ε).obj (modZ₁Cat R A ε))
      ((TriAlg3.eval₀ (R := R) (S₁ := AlgA₁ R A ε) (S₂ := AlgA₂ R A) (S₀ := AlgA₀ R A)
        (U₁ := BimodU₁ R A ε) (U₂ := BimodU₂ R A ε)).obj W) n))
    (n : ℕ) :
    Subsingleton (Ext (ModuleCat.of (AlgΞ R A ε) (ModC R A ε)) W n) := by
  apply PushoutExt.orthogonal (presentation_shortExact R A ε) _ _ _ n
  · intro k
    have := h₁ k
    exact ((adjIndI₁ R A ε).extEquiv (X := modZ₁Cat R A ε)
      (Y := W) (n := k)).toEquiv.subsingleton
  · intro k
    have := h₂ k
    exact ((adjIndI₂ R A ε).extEquiv (X := modZ₂Cat R A ε)
      (Y := W) (n := k)).toEquiv.subsingleton
  · intro k
    have := h₀ k
    exact ((TriAlg3.adjExtZero₀ (R := R) (S₁ := AlgA₁ R A ε) (S₂ := AlgA₂ R A) (S₀ := AlgA₀ R A)
      (U₁ := BimodU₁ R A ε) (U₂ := BimodU₂ R A ε)).extEquiv
      (X := (functorF₁ R A ε).obj (modZ₁Cat R A ε))
      (Y := W) (n := k)).toEquiv.subsingleton

/-- Corner 0 splitting `eval₀(Ξ) ≃ₗ[A₀] A₀ × (U₁ × U₂)`. -/
def eval₀ΞSplitEquiv :
    idemSubgroup (TriAlg3.e₀ : AlgΞ R A ε) (AlgΞ R A ε) ≃ₗ[AlgA₀ R A]
      (AlgA₀ R A × (BimodU₁ R A ε × BimodU₂ R A ε)) where
  toFun x := (x.1.s₀, (x.1.u₁, x.1.u₂))
  invFun p := ⟨⟨0, 0, p.1, p.2.1, p.2.2⟩, by
    change (TriAlg3.e₀ : AlgΞ R A ε) • (⟨0, 0, p.1, p.2.1, p.2.2⟩ : AlgΞ R A ε) = _
    rw [smul_eq_mul]
    apply TriAlg3.ext
    · exact zero_mul 0
    · exact zero_mul 0
    · exact one_mul p.1
    · change op (0 : AlgA₁ R A ε) • (0 : BimodU₁ R A ε) + (1 : AlgA₀ R A) • p.2.1 = p.2.1
      rw [smul_zero, zero_add, one_smul]
    · change op (0 : AlgA₂ R A) • (0 : BimodU₂ R A ε) + (1 : AlgA₀ R A) • p.2.2 = p.2.2
      rw [smul_zero, zero_add, one_smul]⟩
  left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
    have hx' : (TriAlg3.e₀ : AlgΞ R A ε) • x = x := hx
    have h : (TriAlg3.e₀ : AlgΞ R A ε) * x = x := (smul_eq_mul _ _).symm.trans hx'
    change (⟨0, 0, x.s₀, x.u₁, x.u₂⟩ : AlgΞ R A ε) = x
    conv_rhs => rw [← h]
    apply TriAlg3.ext
    · exact (zero_mul x.s₁).symm
    · exact (zero_mul x.s₂).symm
    · exact (one_mul x.s₀).symm
    · change x.u₁ = op x.s₁ • (0 : BimodU₁ R A ε) + (1 : AlgA₀ R A) • x.u₁
      rw [smul_zero, zero_add, one_smul]
    · change x.u₂ = op x.s₂ • (0 : BimodU₂ R A ε) + (1 : AlgA₀ R A) • x.u₂
      rw [smul_zero, zero_add, one_smul])
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a₀ x := Prod.ext rfl
    (Prod.ext
      (by change op x.1.s₁ • (0 : BimodU₁ R A ε) + a₀ • x.1.u₁ = a₀ • x.1.u₁
          rw [smul_zero, zero_add])
      (by change op x.1.s₂ • (0 : BimodU₂ R A ε) + a₀ • x.1.u₂ = a₀ • x.1.u₂
          rw [smul_zero, zero_add]))

/-- **Theorem 5.3 (part 3)**: `InfiniteGrade Ξ C` whenever `InfiniteGrade A M`. -/
theorem infiniteGrade_C
    (hM : InfiniteGrade A (ModuleCat.of A (AugModR R A ε))) :
    InfiniteGrade (AlgΞ R A ε) (ModuleCat.of (AlgΞ R A ε) (ModC R A ε)) := by
  intro n
  apply ext_C_zero_of_corners R A ε (ModuleCat.of (AlgΞ R A ε) (AlgΞ R A ε))
  · intro k
    let iso1 : (TriAlg3.eval₁ (R := R) (S₁ := AlgA₁ R A ε) (S₂ := AlgA₂ R A) (S₀ := AlgA₀ R A)
        (U₁ := BimodU₁ R A ε) (U₂ := BimodU₂ R A ε)).obj (ModuleCat.of (AlgΞ R A ε) (AlgΞ R A ε)) ≅
        ModuleCat.of (AlgA₁ R A ε) (BoxMod R A (AlgJ₁ R A ε) A (AlgJ₁ R A ε)) :=
      LinearEquiv.toModuleIso
        ({ toFun := fun x ↦ x.1.s₁
           invFun := fun s₁ ↦ ⟨⟨s₁, 0, 0, 0, 0⟩, by
             change (TriAlg3.e₁ : AlgΞ R A ε) * ⟨s₁, 0, 0, 0, 0⟩ = ⟨s₁, 0, 0, 0, 0⟩
             apply TriAlg3.ext <;> simp [TriAlg3.e₁]⟩
           left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
             have h : x = (TriAlg3.e₁ : AlgΞ R A ε) * x := hx.symm
             change (⟨x.s₁, 0, 0, 0, 0⟩ : AlgΞ R A ε) = x
             conv_rhs => rw [h]
             apply TriAlg3.ext <;> simp [TriAlg3.e₁])
           right_inv := fun _ ↦ rfl
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } : _ ≃ₗ[AlgA₁ R A ε] AlgA₁ R A ε) ≪≫
        LinearEquiv.toModuleIso (BoxMod.regularEquiv (R := R) (S₁ := A) (S₂ := AlgJ₁ R A ε)).symm
    let isoX1 : modZ₁Cat R A ε ≅
        ModuleCat.of (AlgA₁ R A ε) (BoxMod R A (AlgJ₁ R A ε) (AugModR R A ε) (ModL₁ R A ε)) :=
      LinearEquiv.toModuleIso (boxModCompHomEquiv R A (AlgJ₁ R A ε)
        (AugModR R A ε) (ModL₁ R A ε)).symm
    exact ext_subsingleton_of_iso isoX1 iso1 k
      (ext_box_zero_of_infiniteGrade_left R A (AlgJ₁ R A ε) (AugModR R A ε) hM (AlgJ₁ R A ε) k (ModL₁ R A ε))
  · intro k
    let iso2 : (TriAlg3.eval₂ (R := R) (S₁ := AlgA₁ R A ε) (S₂ := AlgA₂ R A) (S₀ := AlgA₀ R A)
        (U₁ := BimodU₁ R A ε) (U₂ := BimodU₂ R A ε)).obj (ModuleCat.of (AlgΞ R A ε) (AlgΞ R A ε)) ≅
        ModuleCat.of (AlgA₂ R A) (BoxMod R A (AlgJ₂ R A) A (AlgJ₂ R A)) :=
      LinearEquiv.toModuleIso
        ({ toFun := fun x ↦ x.1.s₂
           invFun := fun s₂ ↦ ⟨⟨0, s₂, 0, 0, 0⟩, by
             change (TriAlg3.e₂ : AlgΞ R A ε) * ⟨0, s₂, 0, 0, 0⟩ = ⟨0, s₂, 0, 0, 0⟩
             apply TriAlg3.ext <;> simp [TriAlg3.e₂]⟩
           left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
             have h : x = (TriAlg3.e₂ : AlgΞ R A ε) * x := hx.symm
             change (⟨0, x.s₂, 0, 0, 0⟩ : AlgΞ R A ε) = x
             conv_rhs => rw [h]
             apply TriAlg3.ext <;> simp [TriAlg3.e₂])
           right_inv := fun _ ↦ rfl
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } : _ ≃ₗ[AlgA₂ R A] AlgA₂ R A) ≪≫
        LinearEquiv.toModuleIso (BoxMod.regularEquiv (R := R) (S₁ := A) (S₂ := AlgJ₂ R A)).symm
    let isoX2 : modZ₂Cat R A ε ≅
        ModuleCat.of (AlgA₂ R A) (BoxMod R A (AlgJ₂ R A) (AugModR R A ε) (ModL₂ R A)) :=
      LinearEquiv.toModuleIso (boxModCompHomEquiv R A (AlgJ₂ R A)
        (AugModR R A ε) (ModL₂ R A)).symm
    exact ext_subsingleton_of_iso isoX2 iso2 k
      (ext_box_zero_of_infiniteGrade_left R A (AlgJ₂ R A) (AugModR R A ε) hM (AlgJ₂ R A) k (ModL₂ R A))
  · intro k
    let isoX : (functorF₁ R A ε).obj (modZ₁Cat R A ε) ≅
        ModuleCat.of (AlgA₀ R A) (BoxMod R (WedgeAlg R A) A (WedgeP R A ε) (AugModR R A ε)) :=
      (natIsoF₁ R A ε).app (ModuleCat.of A (AugModR R A ε)) ≪≫
        LinearEquiv.toModuleIso (boxModCompHomEquiv R (WedgeAlg R A) A
          (WedgeP R A ε) (AugModR R A ε)).symm
    let isoY : (TriAlg3.eval₀ (R := R) (S₁ := AlgA₁ R A ε) (S₂ := AlgA₂ R A) (S₀ := AlgA₀ R A)
        (U₁ := BimodU₁ R A ε) (U₂ := BimodU₂ R A ε)).obj (ModuleCat.of (AlgΞ R A ε) (AlgΞ R A ε)) ≅
        ModuleCat.of (AlgA₀ R A)
          (BoxMod R (WedgeAlg R A) A (WedgeAlg R A) A × (BimodU₁ R A ε × BimodU₂ R A ε)) :=
      LinearEquiv.toModuleIso ((eval₀ΞSplitEquiv R A ε).trans
        ((BoxMod.regularEquiv (R := R) (S₁ := WedgeAlg R A) (S₂ := A)).symm.prodCongr
          (LinearEquiv.refl (AlgA₀ R A) (BimodU₁ R A ε × BimodU₂ R A ε))))
    apply ext_subsingleton_of_iso isoX isoY k
    apply ext_subsingleton_prod_right
    · exact ext_box_zero_of_infiniteGrade_right R (WedgeAlg R A) A (WedgeP R A ε)
        (AugModR R A ε) hM (WedgeAlg R A) k
    · apply ext_subsingleton_prod_right
      · exact ext_box_zero_of_infiniteGrade_right R (WedgeAlg R A) A (WedgeP R A ε)
          (AugModR R A ε) hM (Arm1Obj R A ε A) k
      · exact ext_box_zero_of_infiniteGrade_right R (WedgeAlg R A) A (WedgeP R A ε)
          (AugModR R A ε) hM (Arm2Obj R A ε A) k

end NaturalIsos

end Core

end

end IntegralARC.Endomorphism.Wedge
