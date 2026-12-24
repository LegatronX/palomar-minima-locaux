module

public import LocalMinima.SmallEven

@[expose] public section

/-!
# The kernel `1 / h` (Corollary 1.7)
-/

open Finset

noncomputable section

namespace Compensation

open EnergySwap Optimalite

variable {n : ℕ}

lemma harm_curv {h : ℕ} (hh : 2 ≤ h) :
    curv harm h = 2 / (((h : ℝ) - 1) * h * (h + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hh
  unfold curv harm
  rw [show 2 + k - 1 = k + 1 by omega]
  push_cast
  have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < 2 + (k : ℝ) := by positivity
  have h3 : (0 : ℝ) < 2 + (k : ℝ) + 1 := by positivity
  have h4 : (2 : ℝ) + k - 1 = k + 1 := by ring
  rw [h4]
  field_simp
  ring

lemma harm_D {N : ℕ} (hN : 2 ≤ N) : harm (N - 1) - harm N = 1 / (((N : ℝ) - 1) * N) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  unfold harm
  rw [show 2 + k - 1 = k + 1 by omega]
  push_cast
  have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < 2 + (k : ℝ) := by positivity
  have h4 : (2 : ℝ) + k - 1 = k + 1 := by ring
  rw [h4]
  field_simp
  ring

theorem harm_H1 (hn : 4 ≤ n) : H1 n harm := by
  refine ⟨?_, fun k h1 _ => ?_, fun k h1 _ => ?_⟩
  · rw [harm_D (by omega)]
    have : (2 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n / 2)
    have h2 : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) - 1 := by linarith
    positivity
  · rw [harm_curv h1]
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
    have h2 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    positivity
  · rw [harm_curv h1, harm_curv (by omega)]
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
    have h2 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    push_cast
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have h3 : (k : ℝ) + 1 - 1 = k := by ring
    rw [h3]
    nlinarith

theorem harm_H2 : H2 n harm := by
  intro h h1 _
  rw [harm_curv (by omega), harm_curv (by omega), harm_curv (by omega)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
  rw [show 3 + k - 1 = k + 2 by omega]
  push_cast
  have e1 : (3 : ℝ) + k - 1 = k + 2 := by ring
  have e2 : (3 : ℝ) + k + 1 = k + 4 := by ring
  have e3 : (k : ℝ) + 2 - 1 = k + 1 := by ring
  have e4 : (k : ℝ) + 2 + 1 = k + 3 := by ring
  have e5 : (k : ℝ) + 4 - 1 = k + 3 := by ring
  have e6 : (k : ℝ) + 4 + 1 = k + 5 := by ring
  have e7 : (3 : ℝ) + k = k + 3 := by ring
  rw [e1, e2, e3, e4, e5, e6, e7]
  rw [← sub_nonneg]
  have : 2 / (((k : ℝ) + 1) * (k + 2) * (k + 3)) + 2 / ((k + 3) * (k + 4) * (k + 5))
      - 2 * (2 / ((k + 2) * (k + 3) * (k + 4)))
      = 24 / ((k + 1) * (k + 2) * (k + 3) * (k + 4) * (k + 5)) := by
    field_simp
    ring
  rw [this]
  positivity

/-- `4 ∣ n`: the threshold is passed exactly from `n = 32` on. -/
lemma harm_thr_four {k : ℕ} (hk : 2 ≤ k) :
    (thr (4 * k) harm < harm (4 * k / 2 - 1) - harm (4 * k / 2) ↔ 8 ≤ k) ∧
      (harm (4 * k / 2 - 1) - harm (4 * k / 2) < thr (4 * k) harm ↔ k ≤ 7) := by
  unfold thr
  rw [ite_eq_left (by omega), show 4 * k / 4 = k by omega, show 4 * k / 2 = 2 * k by omega,
    harm_curv hk, harm_D (by omega)]
  push_cast
  have h2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have p1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have p2 : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
  have p3 : (0 : ℝ) < (k : ℝ) := by linarith
  have key : 1 / ((2 * (k : ℝ) - 1) * (2 * k)) - 2 / ((k - 1) * k * (k + 1))
      = ((k : ℝ) ^ 2 - 8 * k + 3) / ((2 * k - 1) * (2 * k) * ((k - 1) * (k + 1))) := by
    field_simp
    ring
  have hden : (0 : ℝ) < (2 * k - 1) * (2 * k) * ((k - 1) * (k + 1)) := by positivity
  constructor
  · rw [← sub_pos, key, div_pos_iff_of_pos_right hden]
    constructor
    · intro h
      by_contra hc
      have : (k : ℝ) ≤ 7 := by exact_mod_cast (by omega : k ≤ 7)
      nlinarith
    · intro h
      have : (8 : ℝ) ≤ k := by exact_mod_cast h
      nlinarith
  · rw [← sub_neg, key, div_neg_iff]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · linarith
      · by_contra hc
        have : (8 : ℝ) ≤ k := by exact_mod_cast (by omega : 8 ≤ k)
        nlinarith
    · intro h
      have : (k : ℝ) ≤ 7 := by exact_mod_cast h
      exact Or.inr ⟨by nlinarith, hden⟩

/-- `n ≡ 2 (mod 4)`: the threshold is passed exactly from `n = 66` on. -/
lemma harm_thr_two {k : ℕ} (hk : 2 ≤ k) :
    (thr (4 * k + 2) harm < harm ((4 * k + 2) / 2 - 1) - harm ((4 * k + 2) / 2) ↔ 16 ≤ k) ∧
      (harm ((4 * k + 2) / 2 - 1) - harm ((4 * k + 2) / 2) < thr (4 * k + 2) harm ↔ k ≤ 15) := by
  unfold thr
  rw [ite_eq_right (by omega), show (4 * k + 2 - 2) / 4 = k by omega,
    show (4 * k + 2 + 2) / 4 = k + 1 by omega, show (4 * k + 2) / 2 = 2 * k + 1 by omega,
    harm_curv hk, harm_curv (by omega), harm_D (by omega)]
  push_cast
  have h2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have p1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have p3 : (0 : ℝ) < (k : ℝ) := by linarith
  have e1 : 2 * (k : ℝ) + 1 - 1 = 2 * k := by ring
  have e2 : (k : ℝ) + 1 - 1 = k := by ring
  have e3 : (k : ℝ) + 1 + 1 = k + 2 := by ring
  rw [e1, e2, e3]
  have key : 1 / (2 * (k : ℝ) * (2 * k + 1))
        - (2 / ((k - 1) * k * (k + 1)) + 2 / (k * (k + 1) * (k + 2)))
      = ((k : ℝ) ^ 3 - 14 * k ^ 2 - 17 * k - 6)
        / (2 * k * (2 * k + 1) * ((k - 1) * (k + 1) * (k + 2))) := by
    field_simp
    ring
  have hden : (0 : ℝ) < 2 * k * (2 * k + 1) * ((k - 1) * (k + 1) * (k + 2)) := by positivity
  have hneg : k ≤ 15 → (k : ℝ) ^ 3 - 14 * k ^ 2 - 17 * k - 6 < 0 := by
    intro h
    interval_cases k <;> norm_num
  have hpos : 16 ≤ k → 0 < (k : ℝ) ^ 3 - 14 * k ^ 2 - 17 * k - 6 := by
    intro h
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    push_cast
    have : ((16 : ℝ) + j) ^ 3 - 14 * (16 + j) ^ 2 - 17 * (16 + j) - 6
        = j ^ 3 + 34 * j ^ 2 + 303 * j + 234 := by ring
    rw [this]; positivity
  constructor
  · rw [← sub_pos, key, div_pos_iff_of_pos_right hden]
    constructor
    · intro h
      by_contra hc
      linarith [hneg (by omega)]
    · exact hpos
  · rw [← sub_neg, key, div_neg_iff]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · linarith
      · by_contra hc
        linarith [hpos (by omega)]
    · intro h
      exact Or.inr ⟨hneg h, hden⟩

/-- On the other even cycles there is a strict trap with four points. -/
theorem harm_trap [NeZero n] (h : (n % 4 = 0 ∧ 32 ≤ n) ∨ (n % 4 = 2 ∧ 66 ≤ n)) :
    ∃ x : ZMod n → Bool, count x = 4 ∧ IsTrap harm x ∧ IsStrictMin harm x := by
  have hD : thr n harm < harm (n / 2 - 1) - harm (n / 2) := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨k, hk⟩ : ∃ k, n = 4 * k := ⟨n / 4, by omega⟩
      rw [hk]
      exact (harm_thr_four (by omega)).1.mpr (by omega)
    · obtain ⟨k, hk⟩ : ∃ k, n = 4 * k + 2 := ⟨n / 4, by omega⟩
      rw [hk]
      exact (harm_thr_two (by omega)).1.mpr (by omega)
  have hev : Even n := Nat.even_iff.mpr (by omega)
  obtain ⟨h3, h4, h5⟩ := four_trap (by omega) hev (harm_H1 (by omega)) hD.le
  exact ⟨four n, h3, h4, h5 hD⟩

/-- **Corollary 1.7.** For `g h = 1 / h`, every local minimizer on `C_n` is global if and only if
`n` is odd, or `4 ∣ n` and `n ≤ 28`, or `n ≡ 2 (mod 4)` and `n ≤ 62`. -/
theorem harmonic_iff [NeZero n] :
    (∀ x : ZMod n → Bool, IsWeakMin harm x → IsGlobalMin harm x) ↔
      (Odd n ∨ (n % 4 = 0 ∧ n ≤ 28) ∨ (n % 4 = 2 ∧ n ≤ 62)) := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2, h3⟩ := hc
    have he : n % 2 = 0 := Nat.even_iff.mp h1
    obtain ⟨x, -, hx, -⟩ := harm_trap (n := n) (by
      rcases (by omega : n % 4 = 0 ∨ n % 4 = 2) with h | h
      · left; exact ⟨h, by have := h2 h; omega⟩
      · right; exact ⟨h, by have := h3 h; omega⟩)
    exact hx.2 (h x hx.1)
  · intro h x hw
    by_cases h6 : Odd n ∨ n ≤ 6
    · exact no_trap_odd_or_small h6 harm_H1 x hw
    · push Not at h6
      have h7 : (n % 4 = 0 ∧ n ≤ 28) ∨ (n % 4 = 2 ∧ n ≤ 62) := by
        rcases h with h | h
        · exact absurd h6.1 (Nat.not_even_iff_odd.mpr h)
        · exact h
      have hev : Even n := Nat.even_iff.mpr (by omega)
      refine no_trap_of_lt (by omega) hev (Or.inr (by omega)) (harm_H1 (by omega)) harm_H2 ?_ x hw
      rcases h7 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨k, hk⟩ : ∃ k, n = 4 * k := ⟨n / 4, by omega⟩
        rw [hk]
        exact (harm_thr_four (by omega)).2.mpr (by omega)
      · obtain ⟨k, hk⟩ : ∃ k, n = 4 * k + 2 := ⟨n / 4, by omega⟩
        rw [hk]
        exact (harm_thr_two (by omega)).2.mpr (by omega)

end Compensation
