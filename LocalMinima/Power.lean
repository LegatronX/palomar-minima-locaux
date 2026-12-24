module

public import LocalMinima.SmallEven
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# The kernels `h ^ (-α)` (Corollary 1.9)
-/

open Finset

noncomputable section

namespace Compensation

open EnergySwap Optimalite

variable {n : ℕ} {α β : ℝ}

/-- Mean value bounds for `x ^ (-β)`. -/
lemma rpow_diff {a b : ℝ} (hβ : 0 < β) (ha : 0 < a) (hab : a < b) :
    β * (b - a) * b ^ (-β - 1) ≤ a ^ (-β) - b ^ (-β) ∧
      a ^ (-β) - b ^ (-β) ≤ β * (b - a) * a ^ (-β - 1) := by
  obtain ⟨c, ⟨hc1, hc2⟩, hc⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ (-β))
    (fun x => -β * x ^ (-β - 1)) hab
    (fun x hx => (Real.continuousAt_rpow_const x (-β)
      (Or.inl (by have := hx.1; linarith))).continuousWithinAt)
    (fun x hx => Real.hasDerivAt_rpow_const (Or.inl (by have := hx.1; linarith)))
  have hba : 0 < b - a := by linarith
  rw [eq_div_iff hba.ne'] at hc
  have hc0 : 0 < c := by linarith
  have h1 : b ^ (-β - 1) ≤ c ^ (-β - 1) :=
    Real.rpow_le_rpow_of_nonpos hc0 hc2.le (by linarith)
  have h2 : c ^ (-β - 1) ≤ a ^ (-β - 1) :=
    Real.rpow_le_rpow_of_nonpos ha hc1.le (by linarith)
  have h3 : a ^ (-β) - b ^ (-β) = β * (b - a) * c ^ (-β - 1) := by
    linarith
  have h4 : 0 ≤ β * (b - a) := by positivity
  rw [h3]
  exact ⟨mul_le_mul_of_nonneg_left h1 h4, mul_le_mul_of_nonneg_left h2 h4⟩

/-- Strict midpoint convexity of `x ^ (-β)`. -/
lemma rpow_convex {x : ℝ} (hβ : 0 < β) (hx : 1 < x) :
    0 < (x - 1) ^ (-β) - 2 * x ^ (-β) + (x + 1) ^ (-β) := by
  have h1 : 0 < x - 1 := by linarith
  have h2 : 0 < x + 1 := by linarith
  have h0 : 0 < x := by linarith
  have sq : ∀ y : ℝ, 0 < y → y ^ (-β) = (y ^ (-β / 2)) ^ 2 := by
    intro y hy
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    congr 1
    push_cast; ring
  have h3 : (x * x) ^ (-β / 2) < ((x - 1) * (x + 1)) ^ (-β / 2) :=
    Real.rpow_lt_rpow_of_neg (by positivity) (by nlinarith) (by linarith)
  rw [Real.mul_rpow h0.le h0.le, Real.mul_rpow h1.le h2.le] at h3
  rw [sq _ h1, sq _ h0, sq _ h2]
  nlinarith [sq_nonneg ((x - 1) ^ (-β / 2) - (x + 1) ^ (-β / 2))]

/-- The second difference of `x ^ (-α)` is nonincreasing. -/
lemma rpow_curv_antitone (hα : 0 < α) :
    AntitoneOn (fun x : ℝ => (x - 1) ^ (-α) - 2 * x ^ (-α) + (x + 1) ^ (-α)) (Set.Ici 2) := by
  have hd : ∀ x : ℝ, 1 < x → HasDerivAt
      (fun x : ℝ => (x - 1) ^ (-α) - 2 * x ^ (-α) + (x + 1) ^ (-α))
      (-α * ((x - 1) ^ (-α - 1) - 2 * x ^ (-α - 1) + (x + 1) ^ (-α - 1))) x := by
    intro x hx
    have d1 : HasDerivAt (fun x : ℝ => (x - 1) ^ (-α)) (1 * -α * (x - 1) ^ (-α - 1)) x :=
      ((hasDerivAt_id x).sub_const 1).rpow_const (Or.inl (by simp only [id]; linarith))
    have d2 : HasDerivAt (fun x : ℝ => x ^ (-α)) (-α * x ^ (-α - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl (by linarith))
    have d3 : HasDerivAt (fun x : ℝ => (x + 1) ^ (-α)) (1 * -α * (x + 1) ^ (-α - 1)) x :=
      ((hasDerivAt_id x).add_const 1).rpow_const (Or.inl (by simp only [id]; linarith))
    have h := (d1.sub (d2.const_mul 2)).add d3
    convert h using 1
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Ici 2)
  · intro x hx
    have hx' : (2 : ℝ) ≤ x := hx
    exact (hd x (by linarith)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx' : (2 : ℝ) < x := hx
    exact (hd x (by linarith)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx' : (2 : ℝ) < x := hx
    rw [(hd x (by linarith)).deriv]
    have h := rpow_convex (β := α + 1) (x := x) (by linarith) (by linarith)
    rw [show -(α + 1) = -α - 1 by ring] at h
    nlinarith

lemma power_curv {h : ℕ} (hh : 2 ≤ h) : curv (power α) h
    = ((h : ℝ) - 1) ^ (-α) - 2 * (h : ℝ) ^ (-α) + ((h : ℝ) + 1) ^ (-α) := by
  unfold curv power
  rw [Nat.cast_sub (by omega)]
  push_cast; ring

theorem power_H1 (hα : 0 < α) (hn : 4 ≤ n) : H1 n (power α) := by
  refine ⟨?_, fun k h1 _ => ?_, fun k h1 _ => ?_⟩
  · unfold power
    have h1 : (2 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n / 2)
    rw [Nat.cast_sub (by omega), sub_pos]
    push_cast
    exact Real.rpow_lt_rpow_of_neg (by linarith) (by linarith) (by linarith)
  · rw [power_curv h1]
    have : (2 : ℝ) ≤ k := by exact_mod_cast h1
    exact rpow_convex hα (by linarith)
  · rw [power_curv h1, power_curv (by omega)]
    have h2 : (2 : ℝ) ≤ k := by exact_mod_cast h1
    push_cast
    exact rpow_curv_antitone hα (Set.mem_Ici.mpr h2) (Set.mem_Ici.mpr (by linarith)) (by linarith)

/-- Upper bound for the second difference. -/
lemma power_curv_le (hα : 0 < α) {h : ℕ} (hh : 2 ≤ h) :
    curv (power α) h ≤ 2 * α * (α + 1) * ((h : ℝ) - 1) ^ (-(α + 1) - 1) := by
  rw [power_curv hh]
  have h2 : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have d1 := (rpow_diff (a := (h : ℝ) - 1) (b := h) hα (by linarith) (by linarith)).2
  have d2 := (rpow_diff (a := (h : ℝ)) (b := h + 1) hα (by linarith) (by linarith)).1
  have d3 := (rpow_diff (β := α + 1) (a := (h : ℝ) - 1) (b := h + 1) (by linarith) (by linarith)
    (by linarith)).2
  rw [show -(α + 1) = -α - 1 by ring] at d3 ⊢
  have d4 := mul_le_mul_of_nonneg_left d3 hα.le
  have e1 : (h : ℝ) - (h - 1) = 1 := by ring
  have e2 : (h : ℝ) + 1 - h = 1 := by ring
  have e3 : (h : ℝ) + 1 - (h - 1) = 2 := by ring
  rw [e1] at d1
  rw [e2] at d2
  rw [e3] at d4
  linarith

/-- For large even `n` the threshold is passed. -/
lemma power_thr (hα : 0 < α) {K : ℕ} (hK : 4 * (α + 1) * 4 ^ (α + 1) < K) {n : ℕ}
    (hn : 4 * K + 8 ≤ n) (hev : n % 2 = 0) :
    thr n (power α) < power α (n / 2 - 1) - power α (n / 2) := by
  obtain ⟨k, hk⟩ : ∃ k, n / 2 / 2 = k := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, n / 2 = N := ⟨_, rfl⟩
  have hH := power_H1 (n := n) hα (by omega)
  have hck := hH.c_pos k (by omega) (by omega)
  -- the threshold is at most `2 c(k)`
  have h1 : thr n (power α) ≤ 2 * curv (power α) k := by
    unfold thr
    split_ifs with h4
    · rw [show n / 4 = k by omega]; linarith
    · have e1 := hH.c_antitone (j := k) (k := (n - 2) / 4) (by omega) (by omega) (by omega)
      have e2 := hH.c_antitone (j := k) (k := (n + 2) / 4) (by omega) (by omega) (by omega)
      linarith
  have h2 := power_curv_le hα (h := k) (by omega)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (k : ℝ) - 1 := ⟨_, rfl⟩
  have hkK : (K : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : K + 1 ≤ k)
  have hKM : (K : ℝ) ≤ M := by rw [hM]; linarith
  have hpow : (0 : ℝ) < 4 ^ (α + 1) := Real.rpow_pos_of_pos (by norm_num) _
  have hK0 : (0 : ℝ) < K := lt_of_le_of_lt (by positivity) hK
  have hM0 : 0 < M := lt_of_lt_of_le hK0 hKM
  rw [← hM] at h2
  -- lower bound for `D`
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have h3 := (rpow_diff (a := (N : ℝ) - 1) (b := N) hα (by linarith) (by linarith)).1
  have h4 : power α (n / 2 - 1) - power α (n / 2) = ((N : ℝ) - 1) ^ (-α) - (N : ℝ) ^ (-α) := by
    unfold power
    rw [hN, Nat.cast_sub (by omega)]; push_cast; ring
  rw [h4]
  have hN4 : (N : ℝ) ≤ 4 * M := by
    rw [hM]
    have hK1 : 0 < K := by exact_mod_cast hK0
    have : N + 4 ≤ 4 * k := by omega
    have : (N : ℝ) + 4 ≤ 4 * k := by exact_mod_cast this
    linarith
  have h5 : (4 * M) ^ (-α - 1) ≤ (N : ℝ) ^ (-α - 1) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hN4 (by linarith)
  rw [Real.mul_rpow (by norm_num) hM0.le] at h5
  have h6 : M ^ (-(α + 1) - 1) = M ^ (-α - 1) / M := by
    rw [Real.rpow_sub_one hM0.ne', show -(α + 1) = -α - 1 by ring]
  have h7 : (4 : ℝ) ^ (-α - 1) = 1 / 4 ^ (α + 1) := by
    rw [show -α - 1 = -(α + 1) by ring, Real.rpow_neg (by norm_num), one_div]
  rw [h6] at h2
  rw [h7] at h5
  have hMp : 0 < M ^ (-α - 1) := Real.rpow_pos_of_pos hM0 _
  have h8 : 4 * (α + 1) / M < 1 / 4 ^ (α + 1) := by
    rw [div_lt_div_iff₀ hM0 hpow]
    linarith
  have h9 := mul_lt_mul_of_pos_right h8 (mul_pos hα hMp)
  have e : (N : ℝ) - (N - 1) = 1 := by ring
  rw [e, mul_one] at h3
  have h10 := mul_le_mul_of_nonneg_left h5 hα.le
  have h11 : 2 * (2 * α * (α + 1) * (M ^ (-α - 1) / M)) = 4 * (α + 1) / M * (α * M ^ (-α - 1)) := by
    field_simp
    ring
  linarith

/-- **Corollary 1.9.** For `g h = h ^ (-α)`, `α > 0`: all but finitely many even cycles carry a
strict trap, and no odd cycle carries a trap. -/
theorem power_traps (hα : 0 < α) :
    (∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n], n₀ ≤ n → Even n →
      ∃ x : ZMod n → Bool, count x = 4 ∧ IsTrap (power α) x ∧ IsStrictMin (power α) x) ∧
    ∀ (n : ℕ) [NeZero n], Odd n → ∀ x : ZMod n → Bool, ¬ IsTrap (power α) x := by
  constructor
  · obtain ⟨K, hK⟩ := exists_nat_gt (4 * (α + 1) * 4 ^ (α + 1))
    refine ⟨4 * K + 8, fun n _ hn hev => ?_⟩
    have hD := power_thr hα hK hn (Nat.even_iff.mp hev)
    obtain ⟨h3, h4, h5⟩ := four_trap (by omega) hev (power_H1 hα (by omega)) hD.le
    exact ⟨four n, h3, h4, h5 hD⟩
  · intro n _ ho x hx
    exact hx.2 (no_trap_odd_or_small (Or.inl ho) (power_H1 hα) x hx.1)

end Compensation
