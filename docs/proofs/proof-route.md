# From a moving graph to one rank-one module

[MainTheorems.lean](../../IntegralARC/MainTheorems.lean) separates the proof
into three steps. A geometric construction gives a returning orbit.
The orbit gives a module of infinite grade, so that every Ext group
into the regular module vanishes, including Hom. A pushout and an
endomorphism ring give Theorem A. Corollary B then follows from Theorem A
with no further geometric input. This guide uses the 17 December draft’s
numbering. Its Corollary B is [Theorem C in the preprint](../MANUSCRIPT.md).

## 1. Why the orbit returns

Start with the graph diagrams of `z ↦ zⁿ` on the projective line.
The successor moves between two localizations of the DG algebra of
diagrams. To transport the graph modules in both directions we need
an inverse. In Proposition 3.9 the manuscript uses division and compares
mapping complexes. Lean constructs a predecessor explicitly as a twisted
complex with 35 cells.

For each ordering of predecessor and successor, the proof constructs
a bimodule map from the diagonal to the composite. Its cone is acyclic
at each of the eight vertices. These two comparisons identify the
two composites with identity functors. This is the whole input to
[the equivalence](../../IntegralARC/Crossing/SuccEquiv.lean). The
punctured square passes to two coordinates. The additional arrows
of Section 4 give a kernel for the successive pairs of marks.
In [the crossing algebra](../../IntegralARC/Crossing/Algebra.lean),
`p1ConeData` includes the six-term alternating complex directly. The
name `p1AltData` in the file's introduction refers to that part of the
cone. There is no separate Lean definition with this name.

The orbit needs the [Hom calculation over fields](../../IntegralARC/Crossing/Fibres.lean).
For the stronger statement of [Proposition 4.7](../../IntegralARC/Crossing/Alternating.lean),
resolve the source by a finite vertex-cell module and form the complex of
graded maps into the target. The resolution map represents the identity.
To see why its class stays a basis after arbitrary base change, consider
any complex X → Y → Z with Y and Z finite free over ℤ. Adjoin the proposed
cycle z as one more column of the first differential. Exactness modulo
every prime gives exactness of this augmented complex after every scalar
extension. Thus the class of z spans. Every integral relation has coefficient
zero on z, since its coefficient vanishes modulo every prime. The coefficient
therefore defines a functional on cycles. It extends to Y because the image
in Z is free. Tensor the functional to read off the unique coefficient
over any ring. This is the [generator criterion](../../IntegralARC/BaseChange/CohomologyGenerator.lean).

The kernel and the marks can be regraded and replaced by nonpositive
models. [One choice of shifts](../../IntegralARC/Kernel/StabEndpoint.lean)
then gives strict separation. In detail, bound the degrees of the algebra
by [−d₀,0], the kernel by [a,b], and the nth mark above by t + nℓ.
Let u bound the first mark below. Choose

    c = max(0, d₀ + b − a + 1),       m = t + c,
    s = min(a + u − m − 1, −ℓ, a, b), d = c + a − s − 1.

Shift the kernel by s and mark n by m − ns, with a positive shift
lowering degrees. The marks are nonpositive. The dual ideal has top
at most s − a, strictly below u − m. The sum of the bounds on the two
tops is (s − a) − c = −d − 1. The same argument carries along any
condition on all shifts of the first mark. For the
[strict orbit](../../IntegralARC/Kernel/StrictPairEndpoint.lean) we
use scalar derived endomorphisms over ℚ and the prime fields.

## 2. Infinite grade from an idempotent

The finite line converts a DG algebra T into an ordinary algebra Λ.
Write |X| for the image of a Λ-module X in the derived category of T.
Over a field, consider finite-dimensional modules X and Y. Suppose
Ext¹(X,Z) vanishes whenever Z is finite-dimensional and |Z| is zero.
The comparison theorem gives surjectivity on Hom and injectivity
on Ext¹. For a free presentation with kernel ΩY, the obstruction to
lifting a map X → Y is its boundary in Ext¹(X,ΩY). If the map dies
in the derived category, its boundary dies there too. Injectivity
forces the obstruction to vanish, so the map factors through a free
module.

Conversely, |Λ| is the regular DG module T. Thus if Hom(|X|,T) vanishes,
every map through a projective dies. This proves the
[stable Hom formula](../../IntegralARC/Line/StableEndBridge.lean)

    Hom_Λ(X,Y) / {maps through projectives} ≅ Hom_D(T)(|X|,|Y|).

Apply this to the module M of the first mark. The degree gap gives
the acyclic vanishing and the two positive Ext vanishings. Strict
separation gives Hom(|M|,T) = 0. Hence the scalar endomorphisms of
the mark give all stable endomorphisms of M in the tested fibres.
[The stable character](../../IntegralARC/Endomorphism/StableCharacter.lean)
gives an integral augmentation on the opposite endomorphism ring of
Λ ⊕ M.

The same [corner adjunction](../../IntegralARC/Endomorphism/Corner.lean)
will be used twice more. For left A-modules put V = A ⊕ M,
B = End_A(V)ᵒᵖ, and let e project onto A. Restriction X ↦ eX is exact
and left adjoint to F = Hom_A(V,−). Evaluation identifies eF(Y) with Y.
If all positive Ext groups from V to Y vanish, applying F to an
injective resolution of Y gives an injective resolution of F(Y).
In Lean this is a [single dimension shift](../../IntegralARC/Endomorphism/BuchweitzGrade.lean)
iterated in the degree. For Y = V we have F(V) ≃ B. When V is
self-orthogonal, every module killed by e therefore has infinite grade.
The stable character kills this idempotent.

## 3. Two pushouts

The augmentation line M has infinite grade. It may still have positive
self-extensions. To eliminate them we use the same exact sequence twice.
If C is obtained by identifying maps from K into U and V, with the
first map injective, then

    0 → K → U ⊕ V → C → 0.

For a target Y the map

    dⁿ : Extⁿ(U,Y) ⊕ Extⁿ(V,Y) → Extⁿ(K,Y)

is the difference of the two restrictions. If dⁿ is onto, restriction
to U and V detects zero in Extⁿ⁺¹(C,Y). If dⁿ⁺¹ is also injective,
this Ext group vanishes. Both facts follow from
[the same long exact sequence](../../IntegralARC/Endomorphism/PushoutExt.lean).

### The two arms

Write A for the augmented algebra and R for the base. The small wedge
algebra W describes diagrams of two A-modules mapping to a common
R-module. Induction from either outer vertex puts N at that vertex
and its underlying R-module at the centre, with the identity arrow.
The corresponding column of W is free of rank two over A, generated
by the vertex idempotent and the arrow. These generators give the
[counit of induction and evaluation](../../IntegralARC/Endomorphism/WedgeActions.lean).

Induce M from each outer vertex and identify the two central lines.
Call this pushout P. The overlap is projective, since it is induced from
R at the centre. Every map from it to P extends along the first induced
module by multiplying its inclusion by a scalar. Thus dⁿ is onto for
every n. By adjunction the two restrictions on Extⁿ⁺¹(P,P) are the
two evaluations, so together they detect zero.

To see that every pair occurs, use the diagram N → N ← N with
identity arrows and restrict the A-action at one outer vertex along
A → R → A. The two choices give exact functors H₁ and H₂. Each takes
M to P. Evaluation after Hᵢ is the identity at vertex i and factors
through R at the other vertex. Since M is free over R, the two
functors give the coordinate inclusions in

    Extⁿ(P,P) ≅ Extⁿ(M,M) ⊕ Extⁿ(M,M)    (n > 0).

In degree zero both functors send a scalar to that same scalar.
An endomorphism of P is determined by its value on the central line,
because both arrows are identities. This proves the required case of
[Lemma 5.4](../../IntegralARC/Endomorphism/WedgeArms.lean).

### The exceptional module

In the notation of Section 5 of the manuscript, take K = I₀(F₁Z₁),
U = I₁Z₁ and V = I₂Z₂ for the inductions Iᵢ of the larger triangular
algebra. In the [presentation of C](../../IntegralARC/Endomorphism/WedgePresentation.lean)
the maps at the common vertex are x ↦ (x,−φx) and (x,y) ↦ φx + y.
At the other vertices exactness reduces to an identity map.

The two [tensor comparisons](../../IntegralARC/Endomorphism/WedgeTensor.lean)
use the same map. An arm has three coordinates. Distribute the tensor
over their product and identify each coordinate with the corresponding
corner. On a pure tensor the map sends (x₁,x₂,x₀) ⊗ y to the triple
with entries xᵢ ⊗ y. This is visibly natural in the first factor. It
intertwines the algebra actions because the two actions on the corner
are precisely those on the two tensor factors.

For Y = C each source summand identifies with Extⁿ(M,M). In degree zero
the difference is subtraction of scalars, so it is onto and its kernel
is the diagonal. In positive degrees the two restrictions include the
two summands of their common target. Their difference is an isomorphism.
Hence C has scalar endomorphisms and no positive self-extensions.
With the regular module as target, K, U and V are all orthogonal to it
in every degree. Thus C has infinite grade as well. This
[one computation](../../IntegralARC/Endomorphism/WedgeExt.lean)
uses the augmentation-line case of the wedge and bypasses Lemma 5.5.

## 4. Restrict to the scalar summand

Let Ξ be the algebra of C. Set Δ = End_Ξ(Ξ ⊕ C)ᵒᵖ. Every endomorphism
preserves C since Hom_Ξ(C,Ξ) = 0. Its restriction is a unique integer
scalar. This is [the final augmentation](../../IntegralARC/Endomorphism/ScalarCorner.lean)
ε. If q projects onto C, then ε(q) = 1 and q b = ε(b) q. The module
defined by ε is killed by 1 − q, so the corner argument gives infinite grade.

Over a field a linear extension h of a map into the augmentation line
becomes a module extension by sending y to h(qy). This proves injectivity.
The line is simple and has no positive self-extensions. Vanishing descends
to ℤ and ascends to every commutative base. Over a nonzero base the line
is nonzero, and infinite grade rules out finite projective dimension.
This proves Theorem A.

## 5. What scalar extension needs

For lattices M and N, use a finite free presentation
0 → K → P → M → 0. The [Hom comparison](../../IntegralARC/BaseChange/Hom.lean)
is injective because the cokernel of Hom(M,N) → Hom(P,N) embeds in
Hom(K,N) and is free over ℤ. The comparison is bijective when
Ext¹(M,N) vanishes. This follows by comparing the two kernels using
injectivity for K.

The obstruction to extending a map K → N across P lies in the cokernel
of the restriction on Hom. If Ext¹ vanishes over every prime field,
this finitely generated cokernel reduces to zero at every prime, so
it vanishes. For ascent, the additional vanishing of Ext²(M,N) gives
the Hom comparison for K. Iterating this
[dimension shift](../../IntegralARC/BaseChange/ExtDescent.lean)
gives descent in a single positive degree and ascent from two adjacent
degrees. No flatness of the new base is assumed.

## 6. The symmetric application

Let D be the integral dual and Σ = Δ ⋉ DΔ. For a Δ-lattice Z with
no positive Ext into Δ use the lift

    T(Z) = Z ⊕ D Hom_Δ(Z,Δ).

It takes a finite free presentation of Z to a finite free presentation
of T(Z). A map from T(Z) to a module inflated from Δ kills the second
summand because the square-zero ideal generates it. The extension
problems for the two presentations therefore agree, also after scalar
extension. [Simultaneous dimension shift](../../IntegralARC/Applications/SymmetricTransfer.lean)
transfers positive Ext vanishing. For the augmentation line S of
Theorem A the second summand is zero, so T(S) is just S with its inflated
action.

Put Γ = End_Σ(Σ ⊕ S)ᵒᵖ. Over a field k, symmetry identifies the
corner of the dual regular Γ_k-module with Σ_k ⊕ S_k. The same
corner adjunction gives Extⁱ(D_k Γ_k,Γ_k) = 0 for i > 0.
[The resolution](../../IntegralARC/Applications/DominantDimension.lean)
has projective-injective terms, and self-injectivity would force the
augmentation line to be projective. See the
[final application](../../IntegralARC/Applications/Symmetric.lean).

## Why the two diagonal comparisons work

For Proposition 3.9 fix any commutative base ring. Write A for the DG
algebra of the eight-vertex diagram and U, V for its two localizations.
In this step D(A) denotes the derived category of right DG modules.
The successor S is a V–U bimodule and the predecessor
P is a U–V bimodule. Both are finite twisted complexes on the right. The
[composition formula](../../IntegralARC/ProjectiveLine/DivisionCore.lean)
for derived Hom reduces the two composites to the following cases.

| Localization B | Composite bimodule M | Comparison in Lean |
| --- | --- | --- |
| U | P ⊗ᴸ_V S | [`exists_psIdBimMap`](../../IntegralARC/ProjectiveLine/PSBim.lean) |
| V | S ⊗ᴸ_U P | [`exists_spIdBimMap`](../../IntegralARC/ProjectiveLine/SPBim.lean) |

In both rows we use the **same** [predecessor](../../IntegralARC/ProjectiveLine/PredStrict.lean).
We want the endofunctor represented by M to be the identity. Since
A → B is a homological epimorphism, restriction from D(B) to D(A)
is fully faithful. Thus it suffices to identify the functors after
restriction. A quasi-isomorphism between M and B as A–B bimodules,
possibly through a common resolution, gives that identification.

### The vertex maps and their compatibility

Let Q be the [small resolution of the diagonal](../../IntegralARC/Crossing/DiagRes.lean)
of A. A map Q ⊗_A B → M is specified by eight degree-zero cycles
xᵢ ∈ eᵢ M eᵢ and one term for each of the 121 arrows. Here eᵢ is the
vertex idempotent. For a from i to j we need h(a) ∈ eⱼ M eᵢ of degree
|a| − 1.
For a closed arrow the equation is

    d(h(a)) = xⱼ a − a xᵢ.

For a general arrow the differential of a also contributes. In the
notation of `P1IdBimMap` the equation becomes

    d(h(a)) = xⱼ a − a xᵢ − ∑_b (∂_b d(a)) · h(b).

The sum uses the Fox derivative. For every occurrence of b in a path of
d(a), the parts of the path on either side act on h(b), with the graded
signs. This equation is precisely the condition that the bimodule map
commute with the differential on the arrow generator of Q.

At vertex i the induced comparison is represented by the map
eᵢ B → eᵢ M taking eᵢ to xᵢ. The cone of each of these eight maps
is acyclic. Since the vertex idempotents are orthogonal and sum to one,
the comparison is a quasi-isomorphism. The arrow equations let us use
this conclusion for bimodules, hence for functors.
[`p1Comp_rHom_iso_id_of_idBimMap`](../../IntegralARC/ProjectiveLine/DivisionCore.lean)
is the common criterion. [Proposition 3.9](../../IntegralARC/Crossing/SuccEquiv.lean)
applies it once to each row of the table.

### Solving the equations in blocks

The formulas for the h(a) use auxiliary elements with prescribed
differentials. A closed right hand side need not be a boundary. Instead,
the [step construction](../../IntegralARC/Kernel/Ladder.lean) groups the
unknowns into rows or columns in a complex with a contraction H. The
identity dH + Hd = 1 turns every cycle z into the boundary d(Hz).
This solves a whole system at once, including the compatibility between
its entries. Starting with the known elements, `Ladder.climb` repeats
this argument and substitutes explicit values as they become available.

The remaining tests are identities of noncommutative polynomials.
A proved normalization procedure preserves their values. Larger
identities are divided into pieces, checked separately, and recombined.
The metaprograms in [Meta](../../IntegralARC/Meta) read the data in
[Tables](../../IntegralARC/Tables) and produce Lean declarations.
The kernel checks the equations by evaluation. The programs that found
the data are outside the trusted proof.

For the ten longest equations, [RegeneratePieces.lean](../../scripts/RegeneratePieces.lean)
recovers all 77 intermediate normal forms from the labels and ladders.
It starts with the unsplit equations and uses the same polynomial
operations as the proof. See [how to repeat the calculation](../../scripts/lean-export/README.md).
