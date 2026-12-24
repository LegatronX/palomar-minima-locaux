module

public import LocalMinima.SmallEven
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# The kernels `r ^ h` (Corollary 1.8)
-/

open Finset

noncomputable section

namespace Compensation

open EnergySwap Optimalite

variable {n : ℕ} {r : ℝ}

lemma geom_curv {h : ℕ} (hh : 1 ≤ h) : curv (geom r) h = r ^ (h - 1) * (1 - r) ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hh
  unfold curv geom
  rw [Nat.add_sub_cancel]; ring

lemma geom_D {N : ℕ} (hN : 1 ≤ N) : geom r (N - 1) - geom r N = r ^ (N - 1) * (1 - r) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  unfold geom
  rw [Nat.add_sub_cancel]; ring

theorem geom_H1 (h0 : 0 < r) (h1 : r < 1) (hn : 4 ≤ n) : H1 n (geom r) := by
  have h2 : 0 < 1 - r := by linarith
  refine ⟨?_, fun k h3 _ => ?_, fun k h3 _ => ?_⟩
  · rw [geom_D (by omega)]; positivity
  · rw [geom_curv (by omega)]; positivity
  · rw [geom_curv (by omega), geom_curv (by omega)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0.le h1.le (by omega)) (by positivity)

theorem geom_H2 (h0 : 0 < r) : H2 n (geom r) := by
  intro h h1 _
  rw [geom_curv (by omega), geom_curv (by omega), geom_curv (by omega)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1
  rw [show k + 3 - 1 - 1 = k + 1 by omega, show k + 3 - 1 = k + 2 by omega,
    show k + 3 + 1 - 1 = k + 3 by omega, ← sub_nonneg]
  have : r ^ (k + 1) * (1 - r) ^ 2 + r ^ (k + 3) * (1 - r) ^ 2 - 2 * (r ^ (k + 2) * (1 - r) ^ 2)
      = r ^ (k + 1) * (1 - r) ^ 4 := by ring
  rw [this]
  have : (1 - r) ^ 4 = ((1 - r) ^ 2) ^ 2 := by ring
  rw [this]; positivity

/-- If `r ^ 2 < 1 - r`, no cycle carries a trap. -/
theorem geom_no_trap [NeZero n] (h0 : 0 < r) (hr : r ^ 2 < 1 - r) (x : ZMod n → Bool)
    (hw : IsWeakMin (geom r) x) : IsGlobalMin (geom r) x := by
  have h1 : r < 1 := by nlinarith
  have h2 : 0 < 1 - r := by linarith
  by_cases h6 : Odd n ∨ n ≤ 6
  · exact no_trap_odd_or_small h6 (geom_H1 h0 h1) x hw
  · push Not at h6
    obtain ⟨he, h6⟩ := h6
    have he' := Nat.even_iff.mp he
    rcases (by omega : n % 4 = 0 ∨ n % 4 = 2) with h4 | h4
    · obtain ⟨k, hk⟩ : ∃ k, n = 4 * k := ⟨n / 4, by omega⟩
      refine no_trap_of_four_dvd (by omega) h4 (geom_H1 h0 h1 (by omega)) (geom_H2 h0) ?_ x hw
      unfold thr
      rw [ite_eq_left h4, geom_curv (by omega), geom_D (by omega)]
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      rw [show n / 2 - 1 = (j + 1) + (j + 2) by omega, show n / 4 - 1 = j + 1 by omega, pow_add]
      have h5 : r ^ (j + 2) ≤ r ^ 2 := pow_le_pow_of_le_one h0.le h1.le (by omega)
      have h7 : r ^ (j + 2) < 1 - r := lt_of_le_of_lt h5 hr
      have h8 : 0 < r ^ (j + 1) * (1 - r) := by positivity
      nlinarith [mul_lt_mul_of_pos_left h7 h8]
    · obtain ⟨k, hk⟩ : ∃ k, n = 4 * k + 2 := ⟨n / 4, by omega⟩
      refine no_trap_of_half (by omega) h4 (geom_H1 h0 h1 (by omega)) (geom_H2 h0) ?_ x hw
      unfold thr
      rw [ite_eq_right (by omega), geom_curv (by omega), geom_curv (by omega), geom_D (by omega)]
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      rw [show n / 2 - 1 = (j + 1) + (j + 3) by omega, show (n - 2) / 4 - 1 = j + 1 by omega,
        show (n + 2) / 4 - 1 = j + 2 by omega, pow_add r (j + 1) (j + 3)]
      have h5 : r ^ (j + 3) ≤ r ^ 3 := pow_le_pow_of_le_one h0.le h1.le (by omega)
      have h7 : r ^ 3 < (1 - r ^ 2) / 2 := by nlinarith [mul_lt_mul_of_pos_left hr h0]
      have h8 : 0 < r ^ (j + 1) * (1 - r) := by positivity
      have h9 := mul_lt_mul_of_pos_left (lt_of_le_of_lt h5 h7) h8
      have h10 : r ^ (j + 1) * (1 - r) * ((1 - r ^ 2) / 2)
          = (r ^ (j + 1) * (1 - r) ^ 2 + r ^ (j + 2) * (1 - r) ^ 2) / 2 := by ring
      linarith

/-- If `1 - r ≤ r ^ 2`, there is a four-point trap on `C_8`. -/
theorem geom_trap (h0 : 0 < r) (h1 : r < 1) (hr : 1 - r ≤ r ^ 2) :
    ∃ x : ZMod 8 → Bool, count x = 4 ∧ IsTrap (geom r) x := by
  have hD : thr 8 (geom r) ≤ geom r (8 / 2 - 1) - geom r (8 / 2) := by
    unfold thr
    rw [ite_eq_left (by norm_num), geom_curv (by norm_num), geom_D (by norm_num)]
    norm_num
    have h2 : 0 < 1 - r := by linarith
    have h3 : 0 ≤ r * (1 - r) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hr h3]
  obtain ⟨h3, h4, -⟩ := four_trap (n := 8) le_rfl (by decide) (geom_H1 h0 h1 (by norm_num)) hD
  exact ⟨four 8, h3, h4⟩

lemma golden_iff (h0 : 0 < r) : r < (Real.sqrt 5 - 1) / 2 ↔ r ^ 2 < 1 - r := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · intro h
    have : 2 * r + 1 < Real.sqrt 5 := by linarith
    nlinarith
  · intro h
    by_contra hc
    push Not at hc
    have : Real.sqrt 5 ≤ 2 * r + 1 := by linarith
    nlinarith

/-- **Corollary 1.8.** For `g h = r ^ h` with `0 < r < 1`, every local minimizer on every cycle
is global if and only if `r < (√5 - 1) / 2`. -/
theorem geometric_iff (h0 : 0 < r) (h1 : r < 1) :
    (∀ (n : ℕ) [NeZero n] (x : ZMod n → Bool), IsWeakMin (geom r) x → IsGlobalMin (geom r) x) ↔
      r < (Real.sqrt 5 - 1) / 2 := by
  rw [golden_iff h0]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨x, -, hx⟩ := geom_trap h0 h1 hc
    exact hx.2 (h 8 x hx.1)
  · intro hr n _ x hw
    exact geom_no_trap h0 hr x hw

end Compensation
