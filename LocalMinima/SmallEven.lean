module

public import LocalMinima.EvenOdd
public import LocalMinima.SmallCycles

@[expose] public section

/-!
# The cycles `C_1`, …, `C_4`, `C_6`: no trap
-/

open Finset

noncomputable section

namespace Compensation

open EnergySwap Optimalite

variable {n : ℕ}

/-- **Remark after Theorem 1.5.** For `n ∈ {4, 6}` there is no trap under (H1). -/
theorem no_trap_four_six [NeZero n] (hn : n = 4 ∨ n = 6) {g : ℕ → ℝ} (hg : H1 n g)
    (x : ZMod n → Bool) (hw : IsWeakMin g x) : IsGlobalMin g x := by
  by_contra hx
  have hn4 : 4 ≤ n := by omega
  obtain ⟨ha0, han⟩ := count_bounds_of_not_global g x hx
  rcases osc_cases hn4 hg x ha0 han hw (osc_of_not_global hn4 hg x ha0 han hx) with
    ⟨d, h1, h2, -⟩ | ⟨m, J, u, G⟩
  · omega
  · have hN := G.hN
    have hm2 := G.hm2
    have hJ1 := G.hJ1
    have hJ : J = 1 := by
      by_contra h
      have : 2 * 2 ≤ J * m := Nat.mul_le_mul (by omega) hm2
      omega
    subst hJ
    obtain ⟨eu, -⟩ := transition_anti G.hn G.hg G.hE G.ha0 G.han G.hm G.hm2 G.hJ1 G.hN G.hea
      G.stuck G.hu G.hv G.hR
    rw [G.anti_eq, one_mul] at eu
    have hR := G.hR
    have hnq : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    linarith

/-- For `n ≤ 3` every configuration is a global minimizer. -/
theorem no_trap_le_three [NeZero n] (hn : n ≤ 3) (g : ℕ → ℝ) (x : ZMod n → Bool)
    (hw : IsWeakMin g x) : IsGlobalMin g x := by
  have h0 := NeZero.ne n
  obtain rfl | rfl | rfl : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  · exact weak_min_is_global_C1 g x hw
  · exact weak_min_is_global_C2 g x hw
  · exact weak_min_is_global_C3 g x hw

/-- No trap on odd cycles and on cycles of length at most 6. -/
theorem no_trap_odd_or_small [NeZero n] (hn : Odd n ∨ n ≤ 6) {g : ℕ → ℝ}
    (hg : 4 ≤ n → H1 n g) (x : ZMod n → Bool) (hw : IsWeakMin g x) : IsGlobalMin g x := by
  by_cases h3 : n ≤ 3
  · exact no_trap_le_three h3 g x hw
  · have h4 : 4 ≤ n := by omega
    by_cases ho : Odd n
    · exact local_min_is_global_of_odd h4 ho (hg h4) x hw
    · have he : n % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one n with h | h
        · exact h
        · exact absurd (Nat.odd_iff.mpr h) ho
      have h6 : n ≤ 6 := by rcases hn with h | h; exacts [absurd h ho, h]
      exact no_trap_four_six (by omega) (hg h4) x hw

end Compensation
