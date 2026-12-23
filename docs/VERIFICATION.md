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
| `symmetricTachikawaRefutation` | The symmetric example and the opposite endomorphism algebra of Theorem C (draft Corollary B) |

The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
See the [preprint and draft numbering](MANUSCRIPT.md) and the
[correspondence with the manuscript](PAPER-CORRESPONDENCE.md)
for differences of convention, alternative proofs and omissions.

## Reproduce the checks

Use Linux, Python 3.10 or later, Git and Bubblewrap (`bwrap`). Start from
a clean checkout and keep the pinned manifests. The proof and Lean's
kernel use `v4.37.0-rc1`. For this toolchain the
[Palomar checker list](https://github.com/PalomarRegistry/PalomarSubmission/blob/44e9b92236abf993fa0e97c7d01046bd661a8d61/checker-revisions.json)
selects con-ron from `v4.37.0-rc2`. The local script verifies its SHA-256
before running it. With elan, install the second release alongside the
first. Only its con-ron executable is used.

From the project root run

```sh
elan toolchain install leanprover/lean4:v4.37.0-rc2
python3 scripts/check-lean-sources.py
python3 scripts/generate_challenge.py --check
lake exe cache get
lake build IntegralARC Challenge Solution
python3 scripts/audit_axioms.py
python3 scripts/scan_axioms.py
./scripts/verify-comparator.sh
```

The last command needs a real `.lake/packages` directory. Without elan,
use `--con-ron /path/to/con-ron` to supply the same pinned binary.
These commands assume a trusted local checkout. The build includes proofs
by evaluation and can take several hours. Two import chains limit the
number of simultaneous large table checks. Budget memory for the replay
as well. The full export exposes definition bodies that an importing
module may have kept hidden.

### What each check establishes

1. The source checker counts physical lines, checks module headers and
   asks the pinned Lean compiler to parse every header. It checks the
   [Tau Ceti files](../vendor/TauCeti/upstream.json) against their recorded
   digests. The generator checks the independent challenge against the
   statement source and the four theorem declarations.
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

### Saving and replaying the exports

By default the checkers run one at a time. On a machine with sufficient
memory use `--jobs 2` to overlap independent checks. To retain the exports
in a new directory and allow a longer advisory check, run

```sh
./scripts/verify-comparator.sh --keep .build-audit/exports --nanoda-seconds 9000
```

When both exports have been written successfully, the kernel checks can
be repeated independently of the build.

```sh
./scripts/verify-comparator.sh --from-exports .build-audit/exports --nanoda-seconds 9000
```

This command skips the build, both exports and the direct challenge check.
It prints the two digests. Compare them with the saved values from the
original run. The verdict applies to those bytes. Rebuild after changing
the source or the inputs to the build.

The ten longest polynomial equations admit a separate
[reproduction check](../scripts/lean-export/README.md). Its four inputs
are supplied witnesses. The library proves the identities by kernel
evaluation independently of that script.

## Palomar

The [dated records](../verification/README.md) identify the sources
and the checks actually completed. Local replay does not exercise
Palomar's protected build, time limits or editorial review.

On the public standalone repository, run **Palomar preflight** in
GitHub Actions on the revision intended for submission. Select the
relationship that applies to the operator. The workflow calls
[PalomarSubmission](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61)
in full mode with the `palomar-standard-v1` profile and `comparator.json`
at the repository root. Check the commit and the verdict in the
mechanical report. This workflow leaves submission to the maintainer.

Memory is a practical concern. The
[23 December measurements](../verification/2026-12-23/README.md)
exceeded 17 GiB during the Lean comparison alone. The
[submission instructions](https://submit.palomar-registry.org/llms.txt)
normally require a passing report. They allow an exception if the
only failure is that GitHub's runner ran out of memory or time.
Palomar uses a larger machine for its own verification. See the
[submitter standard](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
for the separate review process.

For source browsing and the generated Lean API, see the
[website instructions](../docbuild/README.md).
