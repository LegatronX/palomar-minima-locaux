module

public import LocalMinima.EvenOdd
public import LocalMinima.BelowThreshold
public import LocalMinima.Harmonic
public import LocalMinima.Geometric
public import LocalMinima.Power
public import LocalMinima.Blocks
public import LocalMinima.RingKernels

@[expose] public section

/-!
# The statements of the article, in its order

A configuration on `C_n` is a map `x : ZMod n → Bool`, `count x` is its number of points and
`energy g x` is the sum of `g (d (i, j))` over the unordered pairs of points, where `d` is the
graph distance `cdist`.

* `IsMove x y`: `y` is obtained by moving one point to a free neighbouring vertex;
* `IsDoubleMove x y`: two antipodal points move together by one step in the same direction;
* `IsBlockMove x y`: a nonempty proper subset of the points moves one step forward at once;
* `IsWeakMin g x`: local minimizer, no move lowers the energy;
* `IsStrictMin g x`: every move raises the energy;
* `IsGlobalMin g x`: global minimizer among the configurations with the same number of points;
* `IsTrap g x`: local minimizer that is not global;
* `H1 n g`, `H2 n g`: the hypotheses (H1) and (H2) of the article, with `curv g h = c h`;
* `thr n g`: the threshold `T n`; `delta n g`: the number `δ`;
* `gain n g`: the gain guaranteed by Theorem 1.3, `min (D, c (N - 1) / 2, c (N - 1) - D)`;
* `periodic n G h`: the sum of `G |h + k n|` over all integers `k`.
-/

noncomputable section

namespace LocalMinima

open Compensation EnergySwap Optimalite

variable {n : ℕ} [NeZero n] {g : ℕ → ℝ}

/-- **Theorem 1.1.** -/
theorem theorem_1_1 (hn : 4 ≤ n) (hg : H1 n g) (x : ZMod n → Bool)
    (h0 : 0 < count x) (h1 : count x < n) (hodd : Odd (Nat.gcd n (count x)))
    (hx : IsWeakMin g x) :
    IsGlobalMin g x ∧ ∃ u : ZMod n, ∀ p : ZMod n, x p = mechBit (count x) n (p - u).val :=
  local_min_is_global_of_odd_gcd hn hg x h0 h1 hodd hx

/-- **Theorem 1.1**, last sentence: odd cycles. -/
theorem theorem_1_1_odd (hn : 4 ≤ n) (hodd : Odd n) (hg : H1 n g) (x : ZMod n → Bool)
    (hx : IsWeakMin g x) : IsGlobalMin g x :=
  local_min_is_global_of_odd hn hodd hg x hx

/-- **Theorem 1.2.** -/
theorem theorem_1_2 (hn : 4 ≤ n) (hg : H1 n g) (x : ZMod n → Bool) (hx : ¬ IsGlobalMin g x) :
    ∃ y, (IsMove x y ∨ IsDoubleMove x y) ∧ energy g y ≤ energy g x - delta n g / 2 :=
  double_descent hn hg x hx

/-- **Theorem 1.2 (1).** Descending search with moves and double moves terminates, and it can stop
only at a global minimizer. -/
theorem theorem_1_2_part1 (hn : 4 ≤ n) (hg : H1 n g) :
    (∀ f : ℕ → ZMod n → Bool, ¬ ∀ k, Step g (f k) (f (k + 1))) ∧
      ∀ x : ZMod n → Bool, (∀ y, ¬ Step g x y) → IsGlobalMin g x :=
  ⟨search_terminates g, search_ends_at_global hn hg⟩

/-- **Theorem 1.2 (2).** -/
theorem theorem_1_2_part2 (hn : 4 ≤ n) (hg : H1 n g) (x : ZMod n → Bool) (hx : IsTrap g x) :
    ∃ y, IsDoubleMove x y ∧ energy g y < energy g x :=
  trap_double_move hn hg x hx

/-- **Theorem 1.2 (3).** -/
theorem theorem_1_2_part3 (hn : 4 ≤ n) (hg : H1 n g) (x : ZMod n → Bool) (hx : IsTrap g x) :
    Even n ∧ Even (count x) ∧ 4 ≤ count x ∧
      ∃ p q : ZMod n, x p = true ∧ x (p + anti n) = true ∧ x q = true ∧ x (q + anti n) = true ∧
        p ≠ p + anti n ∧ q ≠ q + anti n ∧ p ≠ q ∧ p ≠ q + anti n ∧ p + anti n ≠ q ∧
        p + anti n ≠ q + anti n :=
  trap_structure hn hg x hx

/-- **Theorem 1.3.** If `D < c (N - 1)`, single moves suffice, with an explicit gain. -/
theorem theorem_1_3 (hn : 6 ≤ n) (hg : H1 n g)
    (hD : g (n / 2 - 1) - g (n / 2) < curv g (n / 2 - 1)) (x : ZMod n → Bool)
    (hx : ¬ IsGlobalMin g x) :
    0 < gain n g ∧ ∃ y, IsMove x y ∧ energy g y ≤ energy g x - gain n g :=
  single_descent hn hg hD x hx

/-- **Theorem 1.3**, consequence: no trap. -/
theorem theorem_1_3_no_trap (hn : 6 ≤ n) (hg : H1 n g)
    (hD : g (n / 2 - 1) - g (n / 2) < curv g (n / 2 - 1)) (x : ZMod n → Bool)
    (hx : IsWeakMin g x) : IsGlobalMin g x :=
  no_trap_of_small_step hn hg hD x hx

/-- **Theorem 1.3**, last sentence: if `2 D ≤ c (N - 1)`, the gain is `D`. -/
theorem theorem_1_3_gain (hD : 2 * (g (n / 2 - 1) - g (n / 2)) ≤ curv g (n / 2 - 1)) :
    gain n g = g (n / 2 - 1) - g (n / 2) :=
  gain_eq hD

/-- **Corollary 1.4.** The restriction of a function that is symmetric about `n / 2` and twice
differentiable on `(0, n)`, with a second derivative that is positive and nonincreasing on
`(0, n / 2]`, has no trap. -/
theorem corollary_1_4 (hn : 4 ≤ n) {Φ Φ₁ Φ₂ : ℝ → ℝ}
    (hsymm : ∀ x : ℝ, 0 < x → x < n → Φ (n - x) = Φ x)
    (hd₁ : ∀ x : ℝ, 0 < x → x < n → HasDerivAt Φ (Φ₁ x) x)
    (hd₂ : ∀ x : ℝ, 0 < x → x < n → HasDerivAt Φ₁ (Φ₂ x) x)
    (hpos : ∀ x : ℝ, 0 < x → x ≤ n / 2 → 0 < Φ₂ x)
    (hanti : ∀ x y : ℝ, 0 < x → x ≤ y → y ≤ n / 2 → Φ₂ y ≤ Φ₂ x)
    (x : ZMod n → Bool) (hx : IsWeakMin (fun h : ℕ => Φ h) x) :
    IsGlobalMin (fun h : ℕ => Φ h) x :=
  ((Smooth.mk hsymm hd₁ hd₂ hpos hanti).rounded hn).no_trap hn x hx

/-- **Corollary 1.4 (1)**, powers of the chord length `2 sin (π h / n)` (the factor `2 ^ (-α)`
does not matter). -/
theorem corollary_1_4_chord (hn : 4 ≤ n) {α : ℝ} (hα : 0 < α) (x : ZMod n → Bool)
    (hx : IsWeakMin (fun h : ℕ => Real.sin (Real.pi * h / n) ^ (-α)) x) :
    IsGlobalMin (fun h : ℕ => Real.sin (Real.pi * h / n) ^ (-α)) x :=
  ((chord_smooth hn hα).rounded hn).no_trap hn x hx

/-- **Corollary 1.4 (1)**, the logarithm of the chord length. -/
theorem corollary_1_4_log (hn : 4 ≤ n) (x : ZMod n → Bool)
    (hx : IsWeakMin (fun h : ℕ => -Real.log (Real.sin (Real.pi * h / n))) x) :
    IsGlobalMin (fun h : ℕ => -Real.log (Real.sin (Real.pi * h / n))) x :=
  ((log_chord_smooth hn).rounded hn).no_trap hn x hx

/-- **Corollary 1.4 (2)**, sums over all periodic images. -/
theorem corollary_1_4_periodic (hn : 4 ≤ n) {G G₁ G₂ : ℝ → ℝ}
    (hd₁ : ∀ x, 0 < x → HasDerivAt G (G₁ x) x) (hd₂ : ∀ x, 0 < x → HasDerivAt G₁ (G₂ x) x)
    (hpos : ∀ x, 0 < x → 0 < G₂ x) (hconv : ConvexOn ℝ (Set.Ioi 0) G₂)
    (hs : ∀ h : ℕ, 1 ≤ h → h ≤ n / 2 → Summable fun k : ℤ => G |(h : ℝ) + k * n|)
    (x : ZMod n → Bool) (hx : IsWeakMin (periodic n G) x) : IsGlobalMin (periodic n G) x :=
  (periodic_rounded hn hd₁ hd₂ hpos hconv hs).no_trap hn x hx

/-- **Corollary 1.4 (2)** for the powers `x ^ (-α)`, `α > 1`. -/
theorem corollary_1_4_periodic_power (hn : 4 ≤ n) {α : ℝ} (hα : 1 < α) (x : ZMod n → Bool)
    (hx : IsWeakMin (periodic n fun x => x ^ (-α)) x) :
    IsGlobalMin (periodic n fun x => x ^ (-α)) x :=
  (periodic_power_rounded hn hα).no_trap hn x hx

/-- **Corollary 1.4 (2)** for `r ^ x`, `0 < r < 1`. -/
theorem corollary_1_4_periodic_geom (hn : 4 ≤ n) {r : ℝ} (h0 : 0 < r) (h1 : r < 1)
    (x : ZMod n → Bool) (hx : IsWeakMin (periodic n fun x => r ^ x) x) :
    IsGlobalMin (periodic n fun x => r ^ x) x :=
  (periodic_geom_rounded hn h0 h1).no_trap hn x hx

/-- **Theorem 1.5 (1).** -/
theorem theorem_1_5_part1 (hn : 8 ≤ n) (hev : Even n) (hg : H1 n g)
    (hD : thr n g ≤ g (n / 2 - 1) - g (n / 2)) :
    ∃ x : ZMod n → Bool, count x = 4 ∧ IsTrap g x ∧
      (thr n g < g (n / 2 - 1) - g (n / 2) → IsStrictMin g x) :=
  ⟨four n, four_trap hn hev hg hD⟩

/-- **Theorem 1.5 (2).** -/
theorem theorem_1_5_part2 (hn : 8 ≤ n) (hev : Even n) (h : 4 ∣ n ∨ n < 210) (hg : H1 n g)
    (hg2 : H2 n g) (hD : g (n / 2 - 1) - g (n / 2) < thr n g) (x : ZMod n → Bool)
    (hx : IsWeakMin g x) : IsGlobalMin g x :=
  no_trap_of_lt hn hev (h.imp_left Nat.mod_eq_zero_of_dvd) hg hg2 hD x hx

/-- **Theorem 1.5 (3).** -/
theorem theorem_1_5_part3 (hn : 8 ≤ n) (h : n % 4 = 2) (hg : H1 n g) (hg2 : H2 n g)
    (hD : g (n / 2 - 1) - g (n / 2) < thr n g / 2) (x : ZMod n → Bool)
    (hx : IsWeakMin g x) : IsGlobalMin g x :=
  no_trap_of_half hn h hg hg2 hD x hx

/-- **Theorem 1.5 (4).** -/
theorem theorem_1_5_part4 (hn : 8 ≤ n) (hev : Even n) (hg : H1 n g) (hg2 : H2 n g) :
    (∃ x : ZMod n → Bool, count x = 4 ∧ IsTrap g x) ↔
      thr n g ≤ g (n / 2 - 1) - g (n / 2) :=
  four_point_trap_iff hn hev hg hg2

/-- **Theorem 1.6.** -/
theorem theorem_1_6 : ∃ g : ℕ → ℝ, H1 1122 g ∧ H2 1122 g ∧
    g (1122 / 2 - 1) - g (1122 / 2) < thr 1122 g ∧
    ∃ x : ZMod 1122 → Bool, count x = 374 ∧ IsTrap g x ∧ IsStrictMin g x :=
  trap_below_threshold

/-- **Corollary 1.7**, the equivalence, for `g h = 1 / h`. -/
theorem corollary_1_7 :
    (∀ x : ZMod n → Bool, IsWeakMin harm x → IsGlobalMin harm x) ↔
      (Odd n ∨ (4 ∣ n ∧ n ≤ 28) ∨ (n % 4 = 2 ∧ n ≤ 62)) := by
  rw [harmonic_iff, Nat.dvd_iff_mod_eq_zero]

/-- **Corollary 1.7**, the traps on every other cycle. -/
theorem corollary_1_7_traps (h : (4 ∣ n ∧ 28 < n) ∨ (n % 4 = 2 ∧ 62 < n)) :
    ∃ x : ZMod n → Bool, count x = 4 ∧ IsTrap harm x ∧ IsStrictMin harm x :=
  harm_trap (by omega)

/-- **Corollary 1.8**, for `g h = r ^ h`: all cycles `C_n` with `n ≥ 4`. -/
theorem corollary_1_8 {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    (∀ (n : ℕ) [NeZero n], 4 ≤ n → ∀ x : ZMod n → Bool,
      IsWeakMin (geom r) x → IsGlobalMin (geom r) x) ↔ r < (Real.sqrt 5 - 1) / 2 := by
  refine ⟨fun h => ?_, fun h n _ _ x => (geometric_iff h0 h1).mpr h n x⟩
  rw [golden_iff h0]
  by_contra hc
  push Not at hc
  obtain ⟨x, -, hx⟩ := geom_trap h0 h1 hc
  exact hx.2 (h 8 (by norm_num) x hx.1)

/-- **Corollary 1.9**, for `g h = h ^ (-α)`. -/
theorem corollary_1_9 {α : ℝ} (hα : 0 < α) :
    (∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n], n₀ ≤ n → Even n →
      ∃ x : ZMod n → Bool, count x = 4 ∧ IsTrap (power α) x ∧ IsStrictMin (power α) x) ∧
    ∀ (n : ℕ) [NeZero n], Odd n → ∀ x : ZMod n → Bool, ¬ IsTrap (power α) x :=
  power_traps hα

/-- **Proposition 6.1.** `g` is nonincreasing with nonnegative second differences up to the
distance `n / 2`; neither strictness nor (H1) is assumed. -/
theorem proposition_6_1 (hmono : ∀ k, 1 ≤ k → k < n / 2 → g (k + 1) ≤ g k)
    (hc : ∀ k, 2 ≤ k → k < n / 2 → 0 ≤ curv g k) (hn : 4 ≤ n)
    (x : ZMod n → Bool) (hx : ¬ IsGlobalMin g x) :
    ∃ y, IsBlockMove x y ∧ energy g y < energy g x := by
  refine block_descent hc ?_ x hx
  have h := hmono (n / 2 - 1) (by omega) (by omega)
  rwa [show n / 2 - 1 + 1 = n / 2 by omega] at h

end LocalMinima

#print axioms LocalMinima.theorem_1_1
#print axioms LocalMinima.theorem_1_1_odd
#print axioms LocalMinima.theorem_1_2
#print axioms LocalMinima.theorem_1_2_part1
#print axioms LocalMinima.theorem_1_2_part2
#print axioms LocalMinima.theorem_1_2_part3
#print axioms LocalMinima.theorem_1_3
#print axioms LocalMinima.theorem_1_3_no_trap
#print axioms LocalMinima.theorem_1_3_gain
#print axioms LocalMinima.corollary_1_4
#print axioms LocalMinima.corollary_1_4_chord
#print axioms LocalMinima.corollary_1_4_log
#print axioms LocalMinima.corollary_1_4_periodic
#print axioms LocalMinima.corollary_1_4_periodic_power
#print axioms LocalMinima.corollary_1_4_periodic_geom
#print axioms LocalMinima.theorem_1_5_part1
#print axioms LocalMinima.theorem_1_5_part2
#print axioms LocalMinima.theorem_1_5_part3
#print axioms LocalMinima.theorem_1_5_part4
#print axioms LocalMinima.theorem_1_6
#print axioms LocalMinima.corollary_1_7
#print axioms LocalMinima.corollary_1_7_traps
#print axioms LocalMinima.corollary_1_8
#print axioms LocalMinima.corollary_1_9
#print axioms LocalMinima.proposition_6_1
