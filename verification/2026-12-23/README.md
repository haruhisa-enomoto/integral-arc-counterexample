# Local verification on 23 December 2026

**Lean and con-ron both accepted the proof.** NanoDa also accepted the export.
The saved exports came from standalone commit
`469a4b7c487b639c8e1882430abb826efdf4c7c1`.
We ran the checkers directly on the saved exports. The
[replay script](../../docs/VERIFICATION.md) now supports this operation
and selects the same con-ron binary. Source digests refer to the commit
above, including the earlier script. There is no hosted preflight,
editorial decision or registration for this revision.

## Source and build

Lean, Lake, leanexport and NanoDa used `v4.37.0-rc1`.
[PalomarSubmission at the pinned revision](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61)
selects con-ron from `v4.37.0-rc2` for this toolchain.
The binary matched the SHA-256 in its
[checker manifest](https://github.com/PalomarRegistry/PalomarSubmission/blob/44e9b92236abf993fa0e97c7d01046bd661a8d61/checker-revisions.json).
The [dependency inventory](../../VENDORED.md) gives the exact library revisions.

| Check | Local result |
| --- | --- |
| Source and statement | 666 module headers parsed. Challenge regeneration agreed. All 91 included Tau Ceti sources matched upstream. |
| Dependency audit | Local checks of the pinned manifests passed. Recursively parsing the challenge imports gave 3,842 sources, all trusted. |
| Build | `lake build IntegralARC Challenge Solution` completed 10,834 jobs, including cache hits. |
| Axioms of the four targets | Only `propext`, `Classical.choice` and `Quot.sound` |
| Full axiom scan | 82,579 project declarations and 3,387 Tau Ceti declarations in 663 modules. No other axioms. |
| Independent challenge | Compiling against Lean, Mathlib and Mathlib's dependencies alone produced exactly the Lake challenge export. |

## Rebuilding from source

A fresh clone at `768c0894bf9b3c046a6242aefc9be9d4f76bbc62`
had the same Lean files, build configuration and dependency pins. We
ran `lake build Solution` and `lake build Challenge` in a local
Bubblewrap sandbox with networking disabled and `LEAN_NUM_THREADS=12`.
Only Mathlib and its dependencies supplied cached build files.
Lake compiled 406 Stacks modules, all 91 included Tau Ceti modules,
the 571 library modules and both entry points from source. The two
axiom checks gave the same results. Both new exports matched the
replayed files byte for byte.

Building the solution took 8,321 seconds. The highest sampled
anonymous memory for that build was 20.20 GiB. The separate NanoDa
run overlapped part of the build. The build log includes linter and
deprecation warnings. Only the independent challenge contains the
four `sorry` placeholders.

## Kernel replay

The local and Palomar export lists agreed on 37 targets. The comparison
covers Theorem A, its two ARC consequences and the symmetric example
of [Theorem C (draft Corollary B)](../../docs/MANUSCRIPT.md). We ran
the checkers in sequence on the saved exports. The
[original comparator report](lean-comparator.json) marks build and export
steps as skipped because the command received both files. Statement
comparison, the axiom check and Lean's kernel all returned success.

| Check | Verdict | Elapsed | Highest sampled memory |
| --- | --- | ---: | ---: |
| Lake comparator, including Lean’s kernel | Accepted all four targets | 7,628 s | 17.13 GiB |
| con-ron with two workers | Accepted 117,921 declarations in verified mode | 1,402 s | 7.52 GiB |
| NanoDa with four threads (advisory) | Accepted the same export | 7,889 s | 11.29 GiB |

Memory is the sum of anonymous resident memory over each process tree.
The sampler missed part of the Lean run, including minutes 75 to 89.
These observations on one machine may underestimate the true peaks.
The [local record](local-replay.json) gives the build and replay timings
and the input digests.
The [independent checker log](independent-kernels.log) gives the exit
codes and the exact con-ron acceptance message.

We let NanoDa finish locally. Its run took longer than the
[30 minutes that Palomar allows for this advisory check](https://github.com/PalomarRegistry/PalomarSubmission/blob/44e9b92236abf993fa0e97c7d01046bd661a8d61/README.md).
A hosted timeout at this stage would give a warning.

As controls, Lean, con-ron and NanoDa accepted a small valid proof and
rejected an ill-typed one. Both con-ron stack settings were tested.
Lean also rejected a statement mismatch and a forbidden axiom.

## SHA-256

```text
26288e36149c3e418f57ab78b477b98b3003d685042ec8b9c7ce929acec74e29  Challenge.lean
d054c6f4d1b2e5ac562847ec7294584e76f867785ba75877de6215e96b46cc2f  Solution.lean
7596d0176a332e0c0633783fd047d0e4cc47fd2a9a37d10756104c940e59bb3f  comparator.json
71fc77e410f9cb6bc918e43364ba4c1f0bbd9327e6921d42caefce3f57212abd  challenge.export
6740c58838155a154d3afeb63dd4d92eef7bccc636508abf4f6f8f13a547f6ee  solution.export
```
