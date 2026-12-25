# LocalMinima: the Lean formalization

This repository verifies the 25 statements in Appendix A of Christian Rolando's
[*When does local search minimize a repulsive pair energy on a cycle?*](https://doi.org/10.5281/zenodo.25586430)
(Zenodo preprint, version 1.0.0). They cover the main results in the introduction
and Proposition 6.1, not every example or remark in the paper.

Place a fixed number of points on a cycle of `n` vertices. The energy adds
`g(h)` over all unordered pairs, with `h` the shorter arc distance. In a
local minimum no single move to an adjacent empty vertex lowers the energy.
A global minimum has least energy among configurations of the same size.
A trap is a local minimum that is not global. A double move shifts two
antipodal points one step in the same direction into empty vertices.

## What the 25 Lean statements prove

Write `N = floor(n/2)`, `D = g(N−1) − g(N)` and
`c(h) = g(h−1) − 2g(h) + g(h+1)`. The hypothesis `H1` requires `D > 0`
and positive, nonincreasing discrete curvature on `2 ≤ h < N`; `H2`
adds discrete convexity of that curvature (see the exact range in the
[Challenge](Challenge.lean)). `T(n)` is the four-point threshold
(`thr n g` in Lean); `δ = min(D,c(N−1))` for `N ≥ 3` and `δ = D`
otherwise. The Lean names below are in the namespace `LocalMinima`.

| Article | Lean name | Claim |
| --- | --- | --- |
| Theorem 1.1 | `theorem_1_1` | Under H1, for `n ≥ 4` and `0 < a < n` points with odd `gcd(n,a)`, every local minimum is global and is a rotation of the mechanical configuration. |
| Theorem 1.1 | `theorem_1_1_odd` | Under H1, on every odd cycle with `n ≥ 4`, all local minima are global, including the empty and full configurations. |
| Theorem 1.2 | `theorem_1_2` | Under H1 and `n ≥ 4`, a nonglobal configuration admits a single or antipodal double move that lowers energy by at least `δ/2`. |
| Theorem 1.2(1) | `theorem_1_2_part1` | Under the same assumptions, strictly improving single-or-double descent cannot run forever, and any configuration where it stops is global. |
| Theorem 1.2(2) | `theorem_1_2_part2` | Under the same assumptions, every trap admits a strictly improving antipodal double move. |
| Theorem 1.2(3) | `theorem_1_2_part3` | Under the same assumptions, every trap has even cycle length, an even number of occupied vertices, and at least two distinct occupied antipodal pairs. |
| Theorem 1.3 | `theorem_1_3` | Under H1, `n ≥ 6` and `D < c(N−1)`, every nonglobal configuration has a single move lowering energy by at least the positive quantity `gain n g`. |
| Theorem 1.3 | `theorem_1_3_no_trap` | Under those hypotheses, every local minimum is global. |
| Theorem 1.3 | `theorem_1_3_gain` | The expression `gain n g` equals `D` when `2D ≤ c(N−1)`. |
| Corollary 1.4 | `corollary_1_4` | For `n ≥ 4`, a twice differentiable function symmetric about `n/2`, with positive nonincreasing second derivative on the first half, gives no traps. |
| Corollary 1.4(1) | `corollary_1_4_chord` | For `n ≥ 4`, inverse powers of half-chord length with exponent `α > 0` give no traps. |
| Corollary 1.4(1) | `corollary_1_4_log` | For `n ≥ 4`, minus the logarithm of half-chord length gives no traps. |
| Corollary 1.4(2) | `corollary_1_4_periodic` | For `n ≥ 4`, summing over periodic images gives no traps when the underlying function has positive convex second derivative and the series is absolutely summable at each relevant distance. |
| Corollary 1.4(2) | `corollary_1_4_periodic_power` | In particular, summing inverse powers over periodic images gives no traps for `α > 1` and `n ≥ 4`. |
| Corollary 1.4(2) | `corollary_1_4_periodic_geom` | Summing a geometric kernel over periodic images gives no traps for `0 < r < 1` and `n ≥ 4`. |
| Theorem 1.5(1) | `theorem_1_5_part1` | For even `n ≥ 8` under H1, `D ≥ T(n)` gives a four-point trap, strict if the inequality is strict. |
| Theorem 1.5(2) | `theorem_1_5_part2` | For even `n ≥ 8` under H1 and H2, `D < T(n)` rules out all traps when `4` divides `n` or `n < 210`. |
| Theorem 1.5(3) | `theorem_1_5_part3` | For `n ≥ 8` congruent to `2` modulo `4`, H1, H2 and `D < T(n)/2` rule out all traps. |
| Theorem 1.5(4) | `theorem_1_5_part4` | For even `n ≥ 8` under H1 and H2, a four-point trap exists exactly when `D ≥ T(n)`. |
| Theorem 1.6 | `theorem_1_6` | On `C_1122` there is a kernel satisfying H1 and H2 with `D < T(1122)` and a strict trap with 374 points. Thus the four-point threshold need not characterize traps of all sizes. |
| Corollary 1.7 | `corollary_1_7` | For `g(h)=1/h`, all local minima are global exactly on odd cycles, on multiples of `4` up to `28`, or on lengths congruent to `2` modulo `4` up to `62`. The Lean statement includes every positive `n`. |
| Corollary 1.7 | `corollary_1_7_traps` | For the other even lengths, there is a strict four-point trap for `1/h`. |
| Corollary 1.8 | `corollary_1_8` | For the nonperiodized kernel `r^h` with `0 < r < 1`, all local minima are global on every cycle with `n ≥ 4` exactly when `r < (√5−1)/2`. |
| Corollary 1.9 | `corollary_1_9` | For the nonperiodized kernel `h^(−α)` with `α > 0`, sufficiently large even cycles have strict four-point traps; odd cycles have no traps. |
| Proposition 6.1 | `proposition_6_1` | For `n ≥ 4` and a decreasing-or-constant, discretely convex kernel, a nonglobal configuration admits a simultaneous forward shift of a nonempty proper subset of the points that preserves the count and lowers the energy. |

As in Appendix A, Theorem 1.3 includes odd `n ≥ 6`. The half-chord
normalization in Corollary 1.4(1) preserves energy comparisons. The
`Summable` condition in Corollary 1.4(2) expresses absolute convergence.

## Earlier work

The paper credits [Keita Baba's earlier answer to Bushaw–Cody–Leffler,
Question 5.3](https://github.com/kei825/open-questions-2026/tree/d40fc3a/music/maximally-even-energy),
including the harmonic trap on `C_32` and its family on cycles of length
`4x` for `x ≥ 8`. Baba's repository also contains a separate Lean
formalization. The present development does not import it. Its scope is
the criteria for when single moves suffice and the results on double
moves and other kernels listed above.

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

The step-count bound for `1/h`; the kernels in the remarks on `C_12`,
`C_15` and `C_16`; the improvement noted after the proof of Theorem 1.3;
the additional trap on `C_96`; the example on the frequency of traps on
`C_32`; the comparison with jumps to arbitrary free vertices; Table 2;
and the identification of `cdist` with the distance of Mathlib's
`SimpleGraph.cycleGraph` are outside the Lean verification.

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
and their concrete definitions independently of the proof modules. `Solution.lean` re-exports
[`LocalMinima/Main.lean`](LocalMinima/Main.lean), which gathers the checked
statements. The substantive proofs are in the `LocalMinima/` modules in
this same repository, not in an external project.
The Solution side keeps its statement definitions in `LocalMinima/StatementDefinitions.lean`.
Its definition surface is identical to the definitions restated in the self-contained Challenge.

With Lean 4.37.1, run `lake exe cache get Challenge.lean` and `lake build`. The maintained
[Palomar submission form](https://submit.palomar-registry.org/) requires a public commit,
and registry verification is distinct from this local replay. See the [submission instructions](https://palomar-registry.org/how-to-submit).
