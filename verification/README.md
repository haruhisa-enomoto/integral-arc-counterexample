# Verification records

The [verification guide](../docs/VERIFICATION.md) gives the commands for
the four compared statements, the whole-library axiom scan and the
independent replays. The [module inventory](module-origins.json) identifies
the adapted sources.

## 23 December 2026 · local checks

Lean accepted the statements, permitted axioms and proofs for all four
targets at `469a4b7c4`. The independent con-ron checker accepted all
117,921 declarations. The advisory NanoDa replay also succeeded.
A fresh offline build reproduced both exports byte for byte.
See the [dated results and original reports](2026-12-23/README.md).
Hosted verification and registration are separate steps.

## 20 December 2026 · historical check

The following results concern the earlier research checkout at commit
`56f31e823f902453422498edaaf10db2f45d906a`. They predate the changes
to the DG constructions, the split polynomial checks, the new proof
route and the current statements.

| Check | Outcome for that revision |
| --- | --- |
| Library build, challenge and solution | Passed |
| Statement regeneration | Passed |
| Axiom queries on the four targets | Passed |
| Library scan | 83,605 declarations, only `propext`, `Classical.choice` and `Quot.sound` |
| con-ron | Accepted 117,896 declarations |
| NanoDa | Accepted |
| Lean kernel on the export | Incomplete. Stopped at 42 GB |

The full export exposed definition bodies hidden during compilation.
Three constructions now use opaque values with proved formulas. Large
polynomial identities are checked in pieces, with proofs of their
recombination. The December 23 comparison succeeded after these changes.
