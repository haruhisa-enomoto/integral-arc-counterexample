# Counterexamples to the Auslander–Reiten conjecture over every commutative ring

[Local website and API](docbuild/README.md) · [Independent statements](Challenge.lean) · [Main proofs](IntegralARC/MainTheorems.lean) · [Proof guide](docs/proofs/proof-route.md) · [Paper correspondence](docs/PAPER-CORRESPONDENCE.md) · [Verification](docs/VERIFICATION.md)

This Lean 4 project formalizes the integral counterexample and its
symmetric application in Haruhisa Enomoto’s *An integral algebra refuting the Auslander–Reiten conjecture over every base ring*
([hexagon:2612.03817v1](https://hexagonmath.org/2612.03817v1), [PDF](https://hexagonmath.org/pdf/2612.03817v1)).
The project is intended for researchers in representation theory and
homological algebra, particularly those studying self-orthogonal modules.

**Numbering.** The preprint calls these results Theorems A and C. The
Lean files follow the [17 December draft](docs/MANUSCRIPT.md), where
the symmetric result was Corollary B. The preprint’s Corollary B on
little finitistic dimension lies outside this formalization.

The Auslander–Reiten conjecture asks whether a finitely generated module
`M` over an Artin algebra `Λ` must be projective when `Extⁱ(M,M)` and
`Extⁱ(M,Λ)` vanish for every `i > 0`. One augmented ring over the integers
gives counterexamples over every field, including every finite field.
The same construction works over every nonzero commutative base ring.

## The four compared theorems

Write `X_R = R ⊗_ℤ X`. Lean uses left modules. An augmentation is a
unital ring map to the base ring, and gives the base ring a module structure.

1. **Theorem A** · `integralAugmentedRefutation`
   There is one augmented ring `Δ → ℤ`, free of finite rank over ℤ. Over
   every nonzero commutative ring `R`, its augmentation module `S_R = R`
   has endomorphism ring `R` and infinite projective dimension over `Δ_R`.
   The groups `Extⁱ(S_R,S_R)` vanish for `i > 0`, and `Extⁱ(S_R,Δ_R)` vanish
   even for `i = 0`. Over every field the module is injective and simple.
2. **Every commutative base** · `commRingRefutation`
   Each nonzero commutative ring admits an algebra and a nonprojective
   module satisfying the two positive Ext vanishings. Both are finite
   free over the base.
3. **Finite fields** · `finiteFieldRefutation`
   Over every finite field there is a finite-dimensional algebra and
   a finitely generated nonprojective module satisfying both vanishings.
4. **Theorem C (draft Corollary B)** · `symmetricTachikawaRefutation`
   A finite free symmetric ring `Σ` over ℤ has a rank-one augmentation
   module `S`. Over every nonzero commutative base it has infinite
   projective dimension and no positive self-Ext. Over fields it is
   simple. Put `Γ = End_Σ(Σ ⊕ S)ᵒᵖ`. For every field `k`, the algebra
   `Γ_k` has infinite dominant dimension and is not self-injective, while
   `Extⁱ(D_k Γ_k, Γ_k) = 0` for `i > 0`. Here `D_k` is the vector-space
   dual. These conclusions give counterexamples to the two conjectures
   of Tachikawa and to the Nakayama conjecture.

The paper uses right modules. Lean uses left modules, which accounts
for the opposite on `Γ`. Lean expresses infinite dominant dimension
through an injective resolution with finitely generated projective terms.
The fourth statement asserts existence. Its proof takes the trivial
extension of the ring from Theorem A. The [correspondence table](docs/PAPER-CORRESPONDENCE.md)
explains the conventions and the scope of the four comparisons.

## Read the proof

Start at [MainTheorems](IntegralARC/MainTheorems.lean). The only geometric
input to Theorem A is a strict returning orbit. The orbit gives an
augmentation of infinite grade, meaning that all Ext groups into the
regular module vanish, including Hom. A pushout removes positive
self-extensions. Restricting endomorphisms to a scalar summand gives the
last augmentation. Each of the other three statements follows from
Theorem A.

| Part | Entry point |
| --- | --- |
| Definitions and the two ARC consequences | [Statement](IntegralARC/Statement.lean) |
| Graph diagrams, two coordinates, extra arrows | [ProjectiveLine](IntegralARC/ProjectiveLine), [PuncturedSquare](IntegralARC/PuncturedSquare), [Crossing](IntegralARC/Crossing) |
| Inverse to the successor | [SuccEquiv](IntegralARC/Crossing/SuccEquiv.lean), [kernel-checked tables](IntegralARC/Tables) |
| DG modules and finite kernels | [Lift](IntegralARC/Lift), [Kernel](IntegralARC/Kernel) |
| Orbit to infinite grade | [StableEndBridge](IntegralARC/Line/StableEndBridge.lean), [BaseChange](IntegralARC/BaseChange) |
| Pushout and augmentation | [WedgeExt](IntegralARC/Endomorphism/WedgeExt.lean), [ScalarCorner](IntegralARC/Endomorphism/ScalarCorner.lean) |
| Symmetric algebra and dominant dimension | [Symmetric](IntegralARC/Applications/Symmetric.lean) |

## Build and check

Use the pinned Lean toolchain and a checkout with its subdirectories intact.

```sh
lake exe cache get
lake build IntegralARC Challenge Solution
python3 scripts/generate_challenge.py --check
python3 scripts/audit_axioms.py
python3 scripts/scan_axioms.py
```

[Challenge.lean](Challenge.lean) imports only Mathlib. The four comparison
targets are its only placeholders. [Solution.lean](Solution.lean) proves
all four without importing the challenge. The permitted axioms are
`propext`, `Classical.choice` and `Quot.sound`. The finite calculations
use kernel evaluation. See [how to replay the proofs](docs/VERIFICATION.md)
and the [dated check records](verification/README.md).

Haruhisa Enomoto directed the AI coding agents that wrote the formalization.
Recorded tools include Claude Code with Claude Opus 5.5 and OpenAI Codex
with GPT-6. No independent human review
is recorded. The project adapts parts of the author's earlier six-vertex
formalization and one Tau Ceti module. It also includes 91 unmodified
Tau Ceti modules. See [provenance](PROVENANCE.md) and
[the inventory of reused code](VENDORED.md). No priority claim is made.

Released under the [Apache License 2.0](LICENSE).
