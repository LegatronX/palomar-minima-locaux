module

public import LocalMinima.Abel

@[expose] public section

/-!
# Folding the weights at half the antipodal radius

Two inequalities on a convex sequence `c`, used for the threshold on even cycles.
-/

open Finset

noncomputable section

namespace Compensation

/-- Convexity in the form: the decrements `c k - c (k+1)` are nonincreasing. -/
lemma decrement_antitone {c : ℕ → ℝ} {N : ℕ}
    (hconv : ∀ h, 3 ≤ h → h + 2 ≤ N → 2 * c h ≤ c (h - 1) + c (h + 1))
    {j k : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k) (hk : k + 2 ≤ N) :
    c k - c (k + 1) ≤ c j - c (j + 1) := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hjk ih =>
    have h1 := ih (by omega)
    have h2 := hconv (k + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at h2
    linarith

/-- For a convex sequence, `c d + c (N - d)` is smallest in the middle. -/
lemma middle_le {c : ℕ → ℝ} {N : ℕ}
    (hconv : ∀ h, 3 ≤ h → h + 2 ≤ N → 2 * c h ≤ c (h - 1) + c (h + 1))
    {d : ℕ} (hd : 2 ≤ d) (hdN : 2 * d ≤ N) :
    c (N / 2) + c ((N + 1) / 2) ≤ c d + c (N - d) := by
  have key : ∀ e, d ≤ e → 2 * e ≤ N → c e + c (N - e) ≤ c d + c (N - d) := by
    intro e he
    induction e, he using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ e he ih =>
      intro h2
      have h1 := ih (by omega)
      have h3 := decrement_antitone hconv (j := e) (k := N - (e + 1)) (by omega) (by omega)
        (by omega)
      rw [show N - (e + 1) + 1 = N - e by omega] at h3
      linarith
  have h := key (N / 2) (by omega) (by omega)
  rwa [show N - N / 2 = (N + 1) / 2 by omega] at h

/-- If the partial sums of `s` are nonpositive and antisymmetric around `-1`, the weighted sum
is at most minus the two middle weights. -/
theorem folded_bound (c s : ℕ → ℝ) (N : ℕ) (hN : 4 ≤ N)
    (hconv : ∀ h, 3 ≤ h → h + 2 ≤ N → 2 * c h ≤ c (h - 1) + c (h + 1))
    (hT0 : ∀ k, k < N → T s k ≤ 0)
    (hsym : ∀ k, k < N → T s k + T s (N - 1 - k) = -2) :
    ∑ h ∈ Icc 2 (N - 1), c h * s h ≤ -(c (N / 2) + c ((N + 1) / 2)) := by
  set b : ℕ → ℝ := fun h =>
    (if h = N / 2 then (-1 : ℝ) else 0) + (if h = (N + 1) / 2 then (-1 : ℝ) else 0) with hb
  have hTb : ∀ k, T b k = (if N / 2 ≤ k then (-1 : ℝ) else 0)
      + (if (N + 1) / 2 ≤ k then (-1 : ℝ) else 0) := by
    intro k
    rw [hb, T_add, T_single _ (by omega), T_single _ (by omega)]
  have hcb : ∑ h ∈ Icc 2 (N - 1), c h * b h = -(c (N / 2) + c ((N + 1) / 2)) := by
    rw [hb]
    simp only [mul_add]
    rw [Finset.sum_add_distrib, sum_mul_single _ _ _ (by omega) (by omega),
      sum_mul_single _ _ _ (by omega) (by omega)]
    ring
  rw [← hcb]
  set θ : ℕ → ℝ := fun k => T s k - T b k with hθ
  have hs0 : T s 0 = 0 := by simp [T]
  have hs1 : T s 1 = 0 := by simp [T]
  have hanti : ∀ k, k < N → θ (N - 1 - k) = -θ k := by
    intro k hk
    have h1 := hsym k hk
    have h2 : T b k + T b (N - 1 - k) = -2 := by
      rw [hTb, hTb]
      by_cases h : N / 2 ≤ k
      · by_cases h' : (N + 1) / 2 ≤ k
        · rw [ite_eq_left h, ite_eq_left h', ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num
        · rw [ite_eq_left h, ite_eq_right h', ite_eq_left (by omega), ite_eq_right (by omega)]; norm_num
      · rw [ite_eq_right h, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]; norm_num
    show T s (N - 1 - k) - T b (N - 1 - k) = -(T s k - T b k)
    linarith
  have hlow : ∀ k, k < N / 2 → θ k = T s k := by
    intro k hk
    show T s k - T b k = T s k
    rw [hTb, ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  have hθ0 : θ 0 = 0 := by rw [hlow 0 (by omega), hs0]
  have hθ1 : θ 1 = 0 := by rw [hlow 1 (by omega), hs1]
  have hθN1 : θ (N - 1) = 0 := by
    have := hanti 0 (by omega)
    rw [Nat.sub_zero] at this
    rw [this, hθ0, neg_zero]
  have hθN2 : θ (N - 2) = 0 := by
    have := hanti 1 (by omega)
    rw [show N - 1 - 1 = N - 2 by omega] at this
    rw [this, hθ1, neg_zero]
  set A : ℕ → ℝ := fun k => c k - c (k + 1) with hA
  have hmain : ∑ k ∈ Ico 2 (N - 1), A k * θ k ≤ 0 := by
    have e1 : ∑ k ∈ Ico 2 (N - 1), A k * θ k = ∑ k ∈ range N, A k * θ k := by
      apply Finset.sum_subset
      · intro k hk
        rw [Finset.mem_Ico] at hk
        exact Finset.mem_range.mpr (by omega)
      · intro k hk hk'
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Ico] at hk'
        have : k = 0 ∨ k = 1 ∨ k = N - 1 := by omega
        rcases this with rfl | rfl | rfl
        · rw [hθ0, mul_zero]
        · rw [hθ1, mul_zero]
        · rw [hθN1, mul_zero]
    have e2 := Finset.sum_range_reflect (fun k => A k * θ k) N
    have e3 : ∑ k ∈ range N, (A k * θ k + A (N - 1 - k) * θ (N - 1 - k)) ≤ 0 := by
      apply Finset.sum_nonpos
      intro k hk
      rw [Finset.mem_range] at hk
      rw [hanti k hk]
      by_cases hedge : k = 0 ∨ k = 1 ∨ k = N - 2 ∨ k = N - 1
      · have h0 : θ k = 0 := by
          rcases hedge with rfl | rfl | rfl | rfl <;> assumption
        rw [h0]; simp
      · push Not at hedge
        obtain ⟨k0, k1, k2, k3⟩ := hedge
        have hfac : A k * θ k + A (N - 1 - k) * -θ k = (A k - A (N - 1 - k)) * θ k := by ring
        rw [hfac]
        rcases Nat.lt_or_ge k (N / 2) with h | h
        · apply mul_nonpos_of_nonneg_of_nonpos
          · exact sub_nonneg.mpr (decrement_antitone hconv (by omega) (by omega) (by omega))
          · rw [hlow k h]; exact hT0 k hk
        · by_cases h' : N - 1 - k < N / 2
          · apply mul_nonpos_of_nonpos_of_nonneg
            · exact sub_nonpos.mpr (decrement_antitone hconv (by omega) (by omega) (by omega))
            · have h1 := hanti k hk
              have h2 := hlow _ h'
              have h3 := hT0 (N - 1 - k) (by omega)
              linarith
          · have : N - 1 - k = k := by omega
            rw [this, sub_self, zero_mul]
    rw [Finset.sum_add_distrib, e2] at e3
    rw [e1]
    linarith
  have hd := abel_identity c s (N - 1) (by omega)
  have hd' := abel_identity c b (N - 1) (by omega)
  have hlast : T s (N - 1) = T b (N - 1) := by
    have : T s (N - 1) - T b (N - 1) = 0 := hθN1
    linarith
  rw [hd, hd', hlast]
  have : ∑ k ∈ Ico 2 (N - 1), (c k - c (k + 1)) * T s k
      - ∑ k ∈ Ico 2 (N - 1), (c k - c (k + 1)) * T b k
      = ∑ k ∈ Ico 2 (N - 1), A k * θ k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun k _ => by simp only [hA, hθ]; ring)
  linarith

end Compensation
