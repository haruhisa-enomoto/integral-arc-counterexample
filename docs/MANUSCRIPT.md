# Paper and statement numbers

Haruhisa Enomoto, *An integral algebra refuting the Auslander–Reiten conjecture over every base ring*,
[hexagon:2612.03817v1](https://hexagonmath.org/2612.03817v1), 18 December 2026.
[PDF](https://hexagonmath.org/pdf/2612.03817v1) · [TeX source](https://hexagonmath.org/src/2612.03817v1)

The formalization began with the 17 December draft. The Lean docstrings
and the [detailed correspondence](PAPER-CORRESPONDENCE.md) retain its
numbering. The public preprint gives the symmetric application a new
letter and adds separate corollaries for the two ARC consequences.

| Lean declaration in `IntegralARC.Challenge` | Hexagon v1 | 17 December draft |
| --- | --- | --- |
| `integralAugmentedRefutation` | Theorem A (5.6) and the field conclusion of Corollary 5.7 | Theorem A (5.6) |
| `commRingRefutation` | The ARC conclusion of Corollary 5.8 | Introduction, commutative rings |
| `finiteFieldRefutation` | The ARC conclusion of Corollary 5.7 restricted to finite fields | Introduction, finite fields |
| `symmetricTachikawaRefutation` | The examples in Theorem C (6.6) | Corollary B (6.4) |

**Corollary B in Hexagon v1** is Corollary 6.1 on little finitistic
dimension. It lies outside the four statements. The draft’s Theorem C
concerns orders and also lies outside the formalization.

## Source versions

The earlier draft, *An integral counterexample to the Auslander–Reiten
conjecture*, was frozen at 01:05 JST on 17 December 2026. Its source is
`paper/integral-arc-counterexample/main.tex` at research commit
`936e858e40b24bd5810383458baacf058699af46`.

| Version and file | SHA-256 |
| --- | --- |
| Hexagon v1, TeX | `940b5179539ab18ec61863035c8159af32116496f884226ea5bcd7d6f86058b6` |
| Hexagon v1, PDF | `fc10cc9b77d78efb726e674af1ad765491d9261c8a3591af6bea51e5f82fd666` |
| Draft, TeX | `1ed5852bf78c8c4cf5967126667bb67239142c83d6d71a4f804b24854fb0d9f3` |
| Draft, PDF | `10c6d1744439cc41dcb9e736b61fcde5e4ca916ace106da6e1c83434bce05b2a` |

The [independent statements](../Challenge.lean) can be read and built
without either manuscript.
