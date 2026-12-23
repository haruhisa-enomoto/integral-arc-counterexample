# Verification

## What is compared

[Challenge.lean](../Challenge.lean) imports eleven Mathlib modules. It
contains all the definitions used by four statements and one `sorry`
per statement. The [statement source](../IntegralARC/Statement.lean)
supplies the definitions. The [solution](../Solution.lean) imports the
library, which is independent of the challenge.

| Name in `IntegralARC.Challenge` | Content |
| --- | --- |
| `integralAugmentedRefutation` | A single finite free augmented ring over ℤ with the properties of Theorem A after all nonzero commutative base changes |
| `commRingRefutation` | The counterexample over each nonzero commutative ring |
| `finiteFieldRefutation` | The finite-dimensional counterexample over each finite field |
| `symmetricTachikawaRefutation` | The symmetric example and the opposite endomorphism algebra of Corollary B |

The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
See the [correspondence with the manuscript](PAPER-CORRESPONDENCE.md)
for differences of convention, alternative proofs and omissions.

## Reproduce the checks

Use Linux, the toolchain in `lean-toolchain`, Python 3.10 or later,
and Git. Keep the pinned manifests. A clean checkout avoids stale embedded
tables. From the project root run

```sh
python3 scripts/check-lean-sources.py
python3 scripts/generate_challenge.py --check
lake exe cache get
lake build IntegralARC Challenge Solution
python3 scripts/audit_axioms.py
python3 scripts/scan_axioms.py
./scripts/verify-comparator.sh
```

The last command needs Bubblewrap (`bwrap`) on the executable path and
a real `.lake/packages` directory. These commands assume a trusted local
checkout. The build includes proofs by evaluation and can take several
hours. Two import chains limit the number of simultaneous large table
checks. A successful build alone does not establish that replay fits
in memory. The full export exposes definition bodies that an importing
module may have kept hidden.

### What each check establishes

1. The source checker counts physical lines, checks module headers and
   asks the pinned Lean compiler to parse every header. It checks the
   [Tau Ceti files](../vendor/TauCeti/upstream.json) against their recorded
   digests. The generator
   checks the independent challenge against the statement source and
   the four theorem declarations.
2. The first axiom script queries exactly the four comparison targets.
   The second requires every library module and all 91 included Tau Ceti
   modules to be loaded. It inspects their declarations, including private
   ones, and reports the two counts separately.
   Both load proof bodies in an ordinary Lean environment. The reports
   are in `.build-audit/axioms/`.
3. The comparison script exports the two modules with the same targets.
   It also compiles the challenge directly with only Lean, Mathlib and
   Mathlib's dependencies on the search path, under a fresh module
   name. The direct and Lake challenge exports must agree byte for byte.
4. The pinned `lake comparator` checks the statements, allowed axioms
   and proof with Lean's kernel. The separate `con-ron --jobs=2 --verified`
   invocation must explicitly accept the same solution export. The
   script also runs NanoDa. Each independent kernel reads the export in
   a separate Bubblewrap sandbox. A NanoDa timeout is recorded separately.
   A checker rejection fails the command.

By default the checkers run one at a time. On a machine with sufficient
memory use `--jobs 2` to overlap independent checks. To retain the exports
in a new directory and allow a longer advisory check, use

```sh
./scripts/verify-comparator.sh --keep .build-audit/exports --nanoda-seconds 9000
```

The ten longest polynomial equations admit a separate
[reproduction check](../scripts/lean-export/README.md). Its four inputs
are supplied witnesses. The library proves the identities by kernel
evaluation independently of that script.

## Palomar

The [dated records](../verification/README.md) identify the sources
and the checks actually completed. Local replay does not exercise
Palomar's protected build, time limits or editorial review.

The standalone repository includes a manually triggered workflow pinned
to [PalomarSubmission](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61).
It uses the full preflight with the `palomar-standard-v1` execution
profile. A responsible maintainer or an authorized operator must select
the matching relationship. A preflight does not submit the project to
the registry. See the [submitter standard](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
for the separate review process.

For source browsing and the generated Lean API, see the
[website instructions](../docbuild/README.md).
