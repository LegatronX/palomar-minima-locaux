module

public import LocalMinima.Prelude

@[expose] public section

/-
  Summation by parts, a purely algebraic lemma.

  For c, s : ℕ → ℝ and M ≥ 2, with T_k = Σ_{h=2}^{k} s h:
    Σ_{h=2}^{M} c h * s h = Σ_{k=2}^{M-1} (c k - c (k+1)) * T_k + c M * T_M.
  Consequence: if c is nonincreasing on [2, M], c M ≥ 0, T_k ≤ 0 on [2, M] and
  T_k ≤ -r as soon as d ≤ k (2 ≤ d, r ≥ 0), then
    Σ_{h=2}^{M} c h * s h ≤ (if d ≤ M then -r * c d else 0).
  The case d > M (in the application: d = N) only gives ≤ 0; the strict bound then comes from
  the last radius (see LargeDiscrepancy.lean). No hypothesis on the weight D is made here.
-/

open Finset

namespace Compensation

/-- Partial sums that start at radius 2. -/
def T (s : ℕ → ℝ) (k : ℕ) : ℝ := ∑ h ∈ Icc 2 k, s h

lemma T_succ (s : ℕ → ℝ) (k : ℕ) (hk : 2 ≤ k + 1) : T s (k + 1) = T s k + s (k + 1) := by
  unfold T
  rw [Finset.sum_Icc_succ_top hk]

/-- Summation by parts, the identity. -/
theorem abel_identity (c s : ℕ → ℝ) (M : ℕ) (hM : 2 ≤ M) :
    ∑ h ∈ Icc 2 M, c h * s h
      = ∑ k ∈ Ico 2 M, (c k - c (k + 1)) * T s k + c M * T s M := by
  induction M, hM using Nat.le_induction with
  | base => simp [T]
  | succ M hM ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Ico_succ_top hM,
      T_succ s M (by omega)]
    ring

/-- Comparison form: pointwise smaller partial sums give a smaller weighted sum. -/
theorem abel_compare (c s b : ℕ → ℝ) (M : ℕ) (hM : 2 ≤ M)
    (hmono : ∀ k, 2 ≤ k → k < M → c (k + 1) ≤ c k) (hpos : 0 ≤ c M)
    (hT : ∀ k, 2 ≤ k → k ≤ M → T s k ≤ T b k) :
    ∑ h ∈ Icc 2 M, c h * s h ≤ ∑ h ∈ Icc 2 M, c h * b h := by
  rw [abel_identity c s M hM, abel_identity c b M hM]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro k hk
    rw [Finset.mem_Ico] at hk
    exact mul_le_mul_of_nonneg_left (hT k hk.1 hk.2.le)
      (by linarith [hmono k hk.1 hk.2])
  · exact mul_le_mul_of_nonneg_left (hT M hM le_rfl) hpos

/-- Partial sums of a single step. -/
lemma T_single (d : ℕ) (hd : 2 ≤ d) (r : ℝ) (k : ℕ) :
    T (fun h => if h = d then r else 0) k = if d ≤ k then r else 0 := by
  unfold T
  rw [Finset.sum_ite_eq']
  by_cases hdk : d ≤ k
  · rw [ite_eq_left (Finset.mem_Icc.mpr ⟨hd, hdk⟩), ite_eq_left hdk]
  · rw [ite_eq_right (fun h => hdk (Finset.mem_Icc.mp h).2), ite_eq_right hdk]

lemma T_add (s t : ℕ → ℝ) (k : ℕ) : T (fun h => s h + t h) k = T s k + T t k := by
  unfold T
  exact Finset.sum_add_distrib

lemma sum_mul_single (c : ℕ → ℝ) (d M : ℕ) (hd : 2 ≤ d) (hdM : d ≤ M) (r : ℝ) :
    ∑ h ∈ Icc 2 M, c h * (if h = d then r else 0) = c d * r := by
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_Icc.mpr ⟨hd, hdM⟩)]

/-- Summation by parts, the inequality. -/
theorem abel_bound (c s : ℕ → ℝ) (M d : ℕ) (r : ℝ) (hM : 2 ≤ M) (hd : 2 ≤ d)
    (hmono : ∀ k, 2 ≤ k → k < M → c (k + 1) ≤ c k) (hpos : 0 ≤ c M)
    (hT : ∀ k, 2 ≤ k → k ≤ M → T s k ≤ if d ≤ k then -r else 0) :
    ∑ h ∈ Icc 2 M, c h * s h ≤ if d ≤ M then -r * c d else 0 := by
  set b : ℕ → ℝ := fun h => if h = d then -r else 0 with hbdef
  have hTb : ∀ k, T b k = if d ≤ k then -r else 0 := by
    intro k
    unfold T
    rw [hbdef, Finset.sum_ite_eq']
    by_cases hdk : d ≤ k
    · rw [ite_eq_left (Finset.mem_Icc.mpr ⟨hd, hdk⟩), ite_eq_left hdk]
    · rw [ite_eq_right (fun h => hdk (Finset.mem_Icc.mp h).2), ite_eq_right hdk]
  have hb : ∑ h ∈ Icc 2 M, c h * b h = if d ≤ M then -r * c d else 0 := by
    have e : ∀ h ∈ Icc 2 M, c h * b h = if h = d then -r * c d else 0 := by
      intro h _
      show c h * (if h = d then -r else 0) = if h = d then -r * c d else 0
      by_cases hh : h = d
      · rw [ite_eq_left hh, ite_eq_left hh, hh]
        ring
      · rw [ite_eq_right hh, ite_eq_right hh, mul_zero]
    rw [Finset.sum_congr rfl e, Finset.sum_ite_eq']
    by_cases hdM : d ≤ M
    · rw [ite_eq_left (Finset.mem_Icc.mpr ⟨hd, hdM⟩), ite_eq_left hdM]
    · rw [ite_eq_right (fun h => hdM (Finset.mem_Icc.mp h).2), ite_eq_right hdM]
  rw [← hb, abel_identity c s M hM, abel_identity c b M hM]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [hTb k]
    exact mul_le_mul_of_nonneg_left (hT k hk.1 hk.2.le)
      (by linarith [hmono k hk.1 hk.2])
  · rw [hTb M]
    exact mul_le_mul_of_nonneg_left (hT M hM le_rfl) hpos

end Compensation
