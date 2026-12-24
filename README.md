# LocalMinima: the Lean formalization

Lean 4 proofs of all theorems and corollaries stated in the introduction, and of Proposition 6.1, of
*When does local search minimize a repulsive pair energy on a cycle?* ([published article](https://doi.org/10.5281/zenodo.25586430)).
The statements are gathered, in the order of the article, in
[`LocalMinima/Main.lean`](LocalMinima/Main.lean); this is the file to read first.

| Article | Lean (`namespace LocalMinima`) | Proof in |
| --- | --- | --- |
| Theorem 1.1 (gcd odd; odd cycles) | `theorem_1_1`, `theorem_1_1_odd` | `Global.lean` |
| Theorem 1.2 (move or double move gaining `δ/2`) | `theorem_1_2` | `Descent.lean`, `Global.lean` |
| Theorem 1.2 (1), (2), (3) | `theorem_1_2_part1`, `_part2`, `_part3` | `Global.lean` |
| Theorem 1.3 (`D < c(N-1)`: single moves suffice, with a gain) | `theorem_1_3`, `theorem_1_3_no_trap`, `theorem_1_3_gain` | `Descent.lean`, `Ring.lean` |
| Corollary 1.4 (symmetric function with `Φ'' > 0` nonincreasing up to `n/2`) | `corollary_1_4` | `Ring.lean` |
| Corollary 1.4 (1) chord length: powers, logarithm | `corollary_1_4_chord`, `corollary_1_4_log` | `RingKernels.lean` |
| Corollary 1.4 (2) sums over periodic images | `corollary_1_4_periodic`, `_periodic_power`, `_periodic_geom` | `RingKernels.lean` |
| Theorem 1.5 (1) four-point trap | `theorem_1_5_part1` | `FourPoints.lean` |
| Theorem 1.5 (2) `4 ∣ n` or `n < 210` | `theorem_1_5_part2` | `EvenOdd.lean` |
| Theorem 1.5 (3), (4) | `theorem_1_5_part3`, `_part4` | `Threshold.lean` |
| Theorem 1.6 (trap on `C_1122`) | `theorem_1_6` | `BelowCheck.lean`, `BelowThreshold.lean` |
| Corollary 1.7 (`1/h`) | `corollary_1_7`, `corollary_1_7_traps` | `Harmonic.lean` |
| Corollary 1.8 (`r^h`) | `corollary_1_8` | `Geometric.lean` |
| Corollary 1.9 (`h^(-α)`) | `corollary_1_9` | `Power.lean` |
| Proposition 6.1 (moving a block of points) | `proposition_6_1` | `Blocks.lean` |

## Reading the statements

* A configuration is a map `x : ZMod n → Bool`; `count x` is its number of points.
* `energy g x` is the sum of `g (cdist i j)` over the unordered pairs of points, and `cdist` is
  the length of the shorter arc between two vertices.
* `IsMove`, `IsDoubleMove`, `IsWeakMin` (local minimizer), `IsStrictMin`, `IsGlobalMin` and
  `IsTrap` are the notions of the article with the same names; `IsWeakMin` is stated by exchanging
  the two values at an edge `t - 1, t` where they differ.
* `IsBlockMove x y`: a nonempty proper subset of the points moves one step forward, all at once,
  and the number of points does not change (no collision).
* `H1 n g` and `H2 n g` are the hypotheses (H1) and (H2), `thr n g` is the threshold `T(n)`,
  `delta n g` is `δ`, and `curv g h` is `c(h)`.
* `gain n g` is the gain of Theorem 1.3, and `periodic n G h` is the sum of `G |h + k n|` over
  all integers `k`.

## What is checked by evaluation in the kernel

* The sign lemma (Lemma 4.4), for odd `J` from 3 to 33: `SignSearch.lean` defines a pruned
  search, `SignSound.lean` and `SignRotate.lean` prove that it is sound, and `SignLemma.lean`
  evaluates it with `decide +kernel`.
* The costs of all moves of the 374-point trap on `C_1122`: `BelowCheck.lean`.

`native_decide` is not used. Every theorem in `Main.lean` depends only on the axioms `propext`,
`Classical.choice` and `Quot.sound`; the build prints this list.

## What is not formalized

The bound on the number of steps for `1/h`, the remarks (among them the kernels on `C_12` and
`C_16`), the frequency of traps on `C_32`, the
comparison with moves to arbitrary free vertices, the table of thresholds (Table 2), and the equality of `cdist` with the distance
of Mathlib's `SimpleGraph.cycleGraph`.

## Build

Lean 4.37.1 and Mathlib v4.37.1:

```sh
lake exe cache get Challenge.lean
lake build
```

The two evaluations are cut into parts, evaluated one after the other, so that the build needs less
than 3 GB of memory per process. They take about one minute each.

## Palomar preparation

Christian Rolando, independent researcher, France. ORCID: [0009-0008-6423-5366](https://orcid.org/0009-0008-6423-5366).

This code-only copy corresponds to the fixed [published article of 24 December 2026](https://doi.org/10.5281/zenodo.25586430).
The manuscript and Zenodo record are unchanged. `Challenge.lean` restates the 25 signatures
and their concrete definitions independently of the proof modules. `Solution.lean` exports
the proved statements. The proof modules are ported to the Lean module system.
The Solution side keeps its statement definitions in `LocalMinima/StatementDefinitions.lean`.
Its definition surface is identical to the definitions restated in the self-contained Challenge.

With Lean 4.37.1, run `lake exe cache get Challenge.lean` and `lake build`. The maintained
[Palomar submission form](https://submit.palomar-registry.org/) requires a public commit,
and registry verification is distinct from this local replay. See the [submission instructions](https://palomar-registry.org/how-to-submit).
