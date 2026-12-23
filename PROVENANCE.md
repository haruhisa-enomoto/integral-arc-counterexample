# Provenance

Haruhisa Enomoto directs and maintains this Lean formalization. The
[Hexagon preprint](https://hexagonmath.org/2612.03817v1) credits him and declares that
the text was primarily AI-generated and that human checking and
understanding cover part of the work. The [version notes](docs/MANUSCRIPT.md)
identify the earlier draft used for the eight-vertex construction.
The project makes no priority claim.

## Contributions

AI coding agents wrote the Lean development under the author's direction.
Work began on 17 December 2026. The early commits before 19 December do
not identify every model. Claude Opus 5.5 in Claude Code contributed the
explicit inverse of Proposition 3.9, the main theorem proofs and the
initial release files. GPT-6 in OpenAI Codex reorganized the orbit and
scalar extension arguments, supplied the corner adjunction, pushout and
scalar restriction proofs, simplified the symmetric application, and
prepared the current verification tools and documentation.

No independent human review of the Lean statements or proofs has been
recorded. The [verification records](verification/README.md) distinguish
compilation, axiom inspection and replay by independent checkers.

## Earlier formalizations and dependencies

The author also maintains a six-vertex construction in
`formalization/finite_field_arc` in the research repository. This package
adapts parts of its DG, localization, finite line and scalar extension
libraries. The earlier construction is not a dependency of the Lean build.
The relevant source revisions are
`936e858e40b24bd5810383458baacf058699af46` and
`05a0b3ca6a971f68d3c2c5e0f2ec1f6df35be3ce`.

The package uses Lean 4.37.0-rc1, Mathlib, Tau Ceti and AxiomMath/Stacks.
[VENDORED.md](VENDORED.md) lists the exact pins and distinguishes the
[91 unchanged Tau Ceti modules](vendor/TauCeti/upstream.json) from the
[adapted modules](verification/module-origins.json), which include a
separate port of a Tau Ceti construction. The separate API documentation project
uses doc-gen4. Only Mathlib is imported by the independent statement.

## Finite identities

Python programs prepared the data in `IntegralARC/Tables/Data`. The Lean
metaprograms read the tables and produce declarations. Kernel evaluation
checks the polynomial identities used in the proof. The original search supplied
two label files and two ladders. A separate Lean calculation reproduces
the four files of intermediate normal forms from those inputs. See the
[reproduction instructions](scripts/lean-export/README.md) and the
[guide to the construction](docs/proofs/proof-route.md).

The package is distributed under the [Apache License 2.0](LICENSE).
Reused files retain their upstream notices.
