# Verification records

The [verification guide](../docs/VERIFICATION.md) gives the commands for
the four compared statements, the whole-library axiom scan and the
independent replays. The [module inventory](module-origins.json) identifies
the adapted sources.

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
recombination. The present version needs a separate replay.
