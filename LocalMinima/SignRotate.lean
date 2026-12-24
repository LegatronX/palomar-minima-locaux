module

public import LocalMinima.SignLemma

@[expose] public section

/-!
# Rotation to the last minimum of the walk
-/

open Finset

namespace Compensation.Sign

lemma cnt_add (A : ℕ → Bool) (d e : ℕ) :
    cnt A (d + e) = cnt A d + ∑ j ∈ range e, nb A (d + j) := by
  unfold cnt; rw [Finset.sum_range_add]

lemma cnt_shift (A : ℕ → Bool) (z d : ℕ) :
    cnt (fun j => A (z + j)) d + cnt A z = cnt A (z + d) := by
  rw [cnt_add, Nat.add_comm]; rfl

lemma cnt_period {J : ℕ} {A : ℕ → Bool} (hper : ∀ j, A (j + J) = A j) (d : ℕ) :
    cnt A (d + J) = cnt A d + cnt A J := by
  rw [Nat.add_comm d J, cnt_add, Nat.add_comm]
  congr 1
  unfold cnt
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold nb; rw [Nat.add_comm, hper]

/-- Some rotation starts with a negative sign and then keeps a positive walk. -/
lemma exists_rotation {J b : ℕ} (hJ : J = 2 * b + 1) {A : ℕ → Bool}
    (hper : ∀ j, A (j + J) = A j) (hne : ∃ j, A j = true) (hc : cnt A J ≤ b) :
    ∃ z, A z = true ∧ ∀ e, 2 ≤ e → e ≤ J → 2 * cnt (fun j => A (z + j)) e ≤ e := by
  obtain ⟨y, hy⟩ := hne
  -- walk after `y`, minimized with ties broken to the right
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image (range J)
    (fun t => (J : ℤ) * ((t : ℤ) - 2 * (cnt A (y + 1 + t) : ℤ)) - t) ⟨0, by simp; omega⟩
  rw [Finset.mem_range] at ht
  have hJ0 : (0 : ℤ) < J := by omega
  have key : ∀ e, 1 ≤ e → e < J →
      2 * (cnt A (y + 1 + t + e) : ℤ) + 1 ≤ 2 * (cnt A (y + 1 + t) : ℤ) + e := by
    intro e h1 h2
    by_cases h : t + e < J
    · have h3 := hmin (t + e) (Finset.mem_range.mpr h)
      rw [← Nat.add_assoc] at h3
      push_cast at h3
      by_contra hcon
      push Not at hcon
      have h4 : ((t : ℤ) + e - 2 * (cnt A (y + 1 + t + e) : ℤ))
          ≤ t - 2 * (cnt A (y + 1 + t) : ℤ) := by omega
      have h5 := mul_le_mul_of_nonneg_left h4 hJ0.le
      have h6 : (0 : ℤ) < e := by omega
      linarith
    · obtain ⟨w, hw⟩ : ∃ w, t + e = w + J := ⟨t + e - J, by omega⟩
      have hwt : w < t := by omega
      have h3 := hmin w (Finset.mem_range.mpr (by omega))
      have e1 : cnt A (y + 1 + t + e) = cnt A (y + 1 + w) + cnt A J := by
        rw [Nat.add_assoc, hw, ← Nat.add_assoc, cnt_period hper]
      by_contra hcon
      push Not at hcon
      rw [e1] at hcon
      push_cast at hcon
      have h4 : ((w : ℤ) - 2 * (cnt A (y + 1 + w) : ℤ)) + 1
          ≤ t - 2 * (cnt A (y + 1 + t) : ℤ) := by omega
      have h5 := mul_le_mul_of_nonneg_left h4 hJ0.le
      rw [mul_add, mul_one] at h5
      have h6 : (t : ℤ) < J := by exact_mod_cast ht
      have h7 : (0 : ℤ) ≤ w := by positivity
      linarith
  have hz : A (y + t) = true := by
    rcases Nat.eq_zero_or_pos t with rfl | h0
    · exact hy
    · have h3 := hmin (t - 1) (Finset.mem_range.mpr (by omega))
      by_contra hA
      have hA' : A (y + t) = false := by simpa using hA
      have e1 : cnt A (y + 1 + t) = cnt A (y + 1 + (t - 1)) := by
        rw [show y + 1 + t = y + t + 1 by omega, cnt_succ, show y + 1 + (t - 1) = y + t by omega]
        unfold nb; rw [hA']; rfl
      rw [e1, Nat.cast_sub h0] at h3
      push_cast at h3
      have h6 : (1 : ℤ) < J := by
        have : 1 < J := by omega
        exact_mod_cast this
      nlinarith
  refine ⟨y + t, hz, fun e h2 hJe => ?_⟩
  have h3 := cnt_shift A (y + t) e
  have h4 := key (e - 1) (by omega) (by omega)
  rw [show y + 1 + t + (e - 1) = y + t + e by omega] at h4
  have h5 : cnt A (y + 1 + t) = cnt A (y + t) + 1 := by
    rw [show y + 1 + t = y + t + 1 by omega, cnt_succ]; unfold nb; rw [hz]; rfl
  omega

lemma nb_per {J : ℕ} {A : ℕ → Bool} (hper : ∀ j, A (j + J) = A j) {p q : ℕ}
    (h : p = q ∨ p = q + J ∨ q = p + J) : nb A p = nb A q := by
  unfold nb
  rcases h with rfl | rfl | rfl
  · rfl
  · rw [hper]
  · rw [hper]

/-- **Sign lemma.** -/
theorem sign_lemma {J b : ℕ} (hJ : J = 2 * b + 1) (hb : 1 ≤ b) (hb16 : b ≤ 16) {A : ℕ → Bool}
    (hper : ∀ j, A (j + J) = A j) (hne : ∃ j, A j = true) (hc : cnt A J ≤ b) :
    ∃ i, A i = true ∧ ∀ k ≤ b - 1,
      ∑ q ∈ Icc 1 k, ∑ p ∈ Icc 1 q, (nb A (i + p) + nb A (i + J - p)) ≤ ∑ q ∈ Icc 1 k, q := by
  obtain ⟨z, hz, hbal⟩ := exists_rotation hJ hper hne hc
  have hs := search_all hb hb16
  rw [← hJ] at hs
  obtain ⟨i, hi, hA, hG⟩ := good_of_search hJ hb hs (A := fun j => A (z + j)) hz hbal
  refine ⟨z + i, hA, fun k hk => ?_⟩
  refine le_trans (le_of_eq ?_) (hG k hk)
  refine Finset.sum_congr rfl (fun q hq => ?_)
  unfold win ring_
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [Finset.mem_Icc] at hq hp
  congr 1
  · show nb A (z + i + p) = nb A (z + rgt J i p)
    apply nb_per hper
    rw [rgt_eq]; split_ifs <;> omega
  · show nb A (z + i + J - p) = nb A (z + lft J i p)
    apply nb_per hper
    rw [lft_eq]; split_ifs <;> omega

/-- Total number of negative signs, seen from a negative sign. -/
lemma window_total {J b : ℕ} (hJ : J = 2 * b + 1) {A : ℕ → Bool} (hper : ∀ j, A (j + J) = A j)
    {i : ℕ} (hi : A i = true) (hc : cnt A J ≤ b) :
    ∑ p ∈ Icc 1 b, (nb A (i + p) + nb A (i + J - p)) + 1 ≤ b := by
  have h1 : ∑ p ∈ Icc 1 b, (nb A (i + p) + nb A (i + J - p)) + 1
      = ∑ j ∈ range J, nb A (i + j) := by
    rw [hJ, Finset.sum_add_distrib]
    have e1 : ∑ p ∈ Icc 1 b, nb A (i + p) = ∑ j ∈ range b, nb A (i + (j + 1)) := by
      rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun j => nb A (i + j)) 0 b 1]
      rfl
    have e2 : ∑ p ∈ Icc 1 b, nb A (i + (2 * b + 1) - p) = ∑ j ∈ range b, nb A (i + (b + 1 + j)) := by
      rw [← Finset.sum_range_reflect]
      have e3 : ∑ p ∈ Icc 1 b, nb A (i + (2 * b + 1) - p)
          = ∑ j ∈ range b, nb A (i + (2 * b + 1) - (j + 1)) := by
        rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun j => nb A (i + (2 * b + 1) - j)) 0 b 1]
        rfl
      rw [e3]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      congr 1
      omega
    rw [e1, e2, show 2 * b + 1 = b + 1 + b by omega, Finset.sum_range_add,
      Finset.sum_range_succ']
    have : nb A (i + 0) = 1 := by unfold nb; rw [Nat.add_zero, hi]; rfl
    rw [this]; ring
  have h2 := cnt_shift A i J
  rw [cnt_period hper] at h2
  have h3 : cnt (fun j => A (i + j)) J = ∑ j ∈ range J, nb A (i + j) := rfl
  omega

end Compensation.Sign
