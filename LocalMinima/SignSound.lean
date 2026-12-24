module

public import LocalMinima.SignSearch
public import LocalMinima.Prelude

@[expose] public section

/-!
# Soundness of the search on sign sequences
-/

open Finset

namespace Compensation.Sign

/-- `0` or `1`. -/
def nb (A : ℕ → Bool) (j : ℕ) : ℕ := (A j).toNat

/-- Number of negative signs among the first `d`. -/
def cnt (A : ℕ → Bool) (d : ℕ) : ℕ := ∑ j ∈ range d, nb A j

/-- Number of negative signs at distance exactly `q` of `i`. -/
def ring_ (J : ℕ) (A : ℕ → Bool) (i q : ℕ) : ℕ := nb A (rgt J i q) + nb A (lft J i q)

/-- Number of negative signs at distance `1, …, k` of `i`. -/
def win (J : ℕ) (A : ℕ → Bool) (i k : ℕ) : ℕ := ∑ q ∈ Icc 1 k, ring_ J A i q

/-- The sign at `i` is good up to radius `K`. -/
def Good (J : ℕ) (A : ℕ → Bool) (i K : ℕ) : Prop :=
  ∀ k ≤ K, ∑ q ∈ Icc 1 k, win J A i q ≤ ∑ q ∈ Icc 1 k, q

lemma nb_le_one (A : ℕ → Bool) (j : ℕ) : nb A j ≤ 1 := by
  unfold nb; cases A j <;> simp

lemma rgt_eq (J i q : ℕ) : rgt J i q = if i + q < J then i + q else i + q - J := by
  unfold rgt
  by_cases h : i + q < J
  · rw [ite_eq_left h, show Nat.blt (i + q) J = true from Nat.blt_eq.mpr h]; rfl
  · rw [ite_eq_right h, show Nat.blt (i + q) J = false from by
      rw [← Bool.not_eq_true, Nat.blt_eq]; exact h]; rfl

lemma lft_eq (J i q : ℕ) : lft J i q = if q ≤ i then i - q else i + J - q := by
  unfold lft
  by_cases h : q ≤ i
  · rw [ite_eq_left h, show Nat.ble q i = true from Nat.ble_eq.mpr h]; rfl
  · rw [ite_eq_right h, show Nat.ble q i = false from by
      rw [← Bool.not_eq_true, Nat.ble_eq]; exact h]; rfl

lemma una_eq (d p : ℕ) : una d p = if d ≤ p then 1 else 0 := by
  unfold una
  by_cases h : d ≤ p
  · rw [ite_eq_left h, show Nat.ble d p = true from Nat.ble_eq.mpr h]; rfl
  · rw [ite_eq_right h, show Nat.ble d p = false from by
      rw [← Bool.not_eq_true, Nat.ble_eq]; exact h]; rfl

/-- A window that does not wrap onto itself is a set of distinct places. -/
lemma window_le {J i k : ℕ} (hi : i < J) (hk : 2 * k + 1 ≤ J) (f : ℕ → ℕ) :
    ∑ q ∈ Icc 1 k, (f (rgt J i q) + f (lft J i q)) ≤ ∑ j ∈ range J, f j := by
  rw [Finset.sum_add_distrib]
  have i1 : Set.InjOn (rgt J i) (Icc 1 k : Finset ℕ) := by
    intro p hp q hq h
    simp only [Finset.coe_Icc, Set.mem_Icc] at hp hq
    rw [rgt_eq, rgt_eq] at h
    split_ifs at h <;> omega
  have i2 : Set.InjOn (lft J i) (Icc 1 k : Finset ℕ) := by
    intro p hp q hq h
    simp only [Finset.coe_Icc, Set.mem_Icc] at hp hq
    rw [lft_eq, lft_eq] at h
    split_ifs at h <;> omega
  rw [← Finset.sum_image (f := f) i1, ← Finset.sum_image (f := f) i2, ← Finset.sum_union]
  · apply Finset.sum_le_sum_of_subset
    intro j hj
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hj
    rw [Finset.mem_range]
    rcases hj with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · rw [Finset.mem_Icc] at hq
      rw [rgt_eq]; split_ifs <;> omega
    · rw [Finset.mem_Icc] at hq
      rw [lft_eq]; split_ifs <;> omega
  · rw [Finset.disjoint_left]
    intro j h1 h2
    rw [Finset.mem_image] at h1 h2
    obtain ⟨p, hp, rfl⟩ := h1
    obtain ⟨q, hq, h⟩ := h2
    rw [Finset.mem_Icc] at hp hq
    rw [lft_eq, rgt_eq] at h
    split_ifs at h <;> omega

/-- The mask `x` describes `A` on the first `d` places. -/
def Pre (A : ℕ → Bool) (d x : ℕ) : Prop := ∀ p, bit x p = if p < d then nb A p else 0

/-- Unassigned part of `A`. -/
def rest (A : ℕ → Bool) (d p : ℕ) : ℕ := if d ≤ p then nb A p else 0

lemma nb_split {A : ℕ → Bool} {d x : ℕ} (hx : Pre A d x) (p : ℕ) :
    nb A p = bit x p + rest A d p := by
  rw [hx p]; unfold rest
  split_ifs <;> omega

lemma rest_le_una (A : ℕ → Bool) (d p : ℕ) : rest A d p ≤ una d p := by
  rw [una_eq]; unfold rest
  have := nb_le_one A p
  split_ifs <;> omega

lemma sum_rest (A : ℕ → Bool) {d J : ℕ} (hd : d ≤ J) :
    cnt A d + ∑ j ∈ range J, rest A d j = cnt A J := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd
  unfold cnt
  rw [Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∑ j ∈ range d, rest A d j = 0 :=
    Finset.sum_eq_zero (fun j hj => by
      rw [Finset.mem_range] at hj; unfold rest; rw [ite_eq_right (by omega)])
  have h2 : ∑ j ∈ range e, rest A d (d + j) = ∑ j ∈ range e, nb A (d + j) :=
    Finset.sum_congr rfl (fun j _ => by unfold rest; rw [ite_eq_left (by omega)])
  rw [h1, h2]; omega

lemma loop_sound {J d r x i : ℕ} {A : ℕ → Bool} (hi : i < J) (hx : Pre A d x)
    (hr : ∑ j ∈ range J, rest A d j ≤ r) (K : ℕ) (hK : 2 * K + 1 ≤ J) :
    ∀ fuel q P U S : ℕ, q + fuel = K + 1 → 1 ≤ q →
      P = ∑ e ∈ Icc 1 (q - 1), (bit x (rgt J i e) + bit x (lft J i e)) →
      U = ∑ e ∈ Icc 1 (q - 1), (una d (rgt J i e) + una d (lft J i e)) →
      S + ∑ e ∈ Icc 1 (q - 1), win J A i e ≤ ∑ e ∈ Icc 1 (q - 1), e →
      loop J d r x i fuel q P U S = true →
      ∀ k, q ≤ k → k ≤ K → ∑ e ∈ Icc 1 k, win J A i e ≤ ∑ e ∈ Icc 1 k, e := by
  intro fuel
  induction fuel with
  | zero => intro q P U S h _ _ _ _ _ k h1 h2; omega
  | succ fuel ih =>
    intro q P U S hq hq1 hP hU hS hl k h1 h2
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hP hU hS
    unfold loop at hl
    simp only [] at hl
    obtain ⟨N, hN⟩ : ∃ N, N = P + bit x (rgt J i (q + 1)) + bit x (lft J i (q + 1))
      + Nat.min r (U + una d (rgt J i (q + 1)) + una d (lft J i (q + 1))) := ⟨_, rfl⟩
    rw [← hN] at hl
    have hPs : P + bit x (rgt J i (q + 1)) + bit x (lft J i (q + 1))
        = ∑ e ∈ Icc 1 (q + 1), (bit x (rgt J i e) + bit x (lft J i e)) := by
      rw [Finset.sum_Icc_succ_top (by omega), ← hP]; ring
    have hUs : U + una d (rgt J i (q + 1)) + una d (lft J i (q + 1))
        = ∑ e ∈ Icc 1 (q + 1), (una d (rgt J i e) + una d (lft J i e)) := by
      rw [Finset.sum_Icc_succ_top (by omega), ← hU]; ring
    have hwin : win J A i (q + 1) ≤ N := by
      have e1 : win J A i (q + 1)
          = ∑ e ∈ Icc 1 (q + 1), (bit x (rgt J i e) + bit x (lft J i e))
            + ∑ e ∈ Icc 1 (q + 1), (rest A d (rgt J i e) + rest A d (lft J i e)) := by
        unfold win ring_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        rw [nb_split hx (rgt J i e), nb_split hx (lft J i e)]; ring
      have e2 : ∑ e ∈ Icc 1 (q + 1), (rest A d (rgt J i e) + rest A d (lft J i e)) ≤ r :=
        (window_le hi (by omega) _).trans hr
      have e3 : ∑ e ∈ Icc 1 (q + 1), (rest A d (rgt J i e) + rest A d (lft J i e))
          ≤ ∑ e ∈ Icc 1 (q + 1), (una d (rgt J i e) + una d (lft J i e)) :=
        Finset.sum_le_sum (fun e _ => add_le_add (rest_le_una _ _ _) (rest_le_una _ _ _))
      rw [hN, hPs, hUs, e1]
      exact Nat.add_le_add_left (Nat.le_min.mpr ⟨e2, e3⟩) _
    by_cases hc : N ≤ S + (q + 1)
    · rw [show Nat.ble N (S + (q + 1)) = true from Nat.ble_eq.mpr hc] at hl
      simp only [Bool.cond_true] at hl
      have hstep : S + (q + 1) - N + ∑ e ∈ Icc 1 (q + 1), win J A i e
          ≤ ∑ e ∈ Icc 1 (q + 1), e := by
        rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
        omega
      rcases Nat.eq_or_lt_of_le h1 with h | h
      · rw [← h]; omega
      · exact ih (q + 1 + 1) _ _ _ (by omega) (by omega) (by rw [Nat.add_sub_cancel]; exact hPs)
          (by rw [Nat.add_sub_cancel]; exact hUs) (by rw [Nat.add_sub_cancel]; exact hstep) hl
          k (by omega) h2
    · rw [show Nat.ble N (S + (q + 1)) = false from by
        rw [← Bool.not_eq_true, Nat.ble_eq]; exact hc] at hl
      simp at hl

lemma anyGood_sound {J b d r x : ℕ} {A : ℕ → Bool} (hJ : J = 2 * b + 1) (hb : 1 ≤ b)
    (hd : d ≤ J) (hx : Pre A d x) (hr : ∑ j ∈ range J, rest A d j ≤ r) :
    ∀ e ≤ d, anyGood J b d r x e = true → ∃ i < J, A i = true ∧ Good J A i (b - 1) := by
  intro e
  induction e with
  | zero => intro _ h; simp [anyGood] at h
  | succ e ih =>
    intro he h
    unfold anyGood at h
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h1, -, h2⟩ | h
    · refine ⟨e, by omega, ?_, ?_⟩
      · have h3 := Nat.eq_of_beq_eq_true h1
        rw [hx e, ite_eq_left (by omega)] at h3
        unfold nb at h3
        cases hA : A e
        · rw [hA] at h3; simp at h3
        · rfl
      · intro k hk
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · simp
        · exact loop_sound (by omega) hx hr (b - 1) (by omega) (b - 1) 1 0 0 0 (by omega) le_rfl
            (by simp) (by simp) (by simp) h2 k hk0 hk
    · exact ih (by omega) h

lemma pre_pos {A : ℕ → Bool} {d x : ℕ} (hx : Pre A d x) (hA : A d = false) : Pre A (d + 1) x := by
  intro p
  rw [hx p]
  by_cases h : p < d
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · by_cases h' : p = d
    · subst h'
      rw [ite_eq_right h, ite_eq_left (by omega)]; unfold nb; rw [hA]; rfl
    · rw [ite_eq_right h, ite_eq_right (by omega)]

lemma bit_eq (x p : ℕ) : bit x p = (x.testBit p).toNat := by
  unfold bit
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ p) with h | h <;> simp [h]

lemma pre_lt {A : ℕ → Bool} {d x : ℕ} (hx : Pre A d x) : x < 2 ^ d := by
  apply Nat.lt_pow_two_of_testBit
  intro p hp
  have h := hx p
  rw [ite_eq_right (by omega), bit_eq] at h
  cases hb : x.testBit p
  · rfl
  · rw [hb] at h; simp at h

lemma pre_neg {A : ℕ → Bool} {d x : ℕ} (hx : Pre A d x) (hA : A d = true) :
    Pre A (d + 1) (x + 2 ^ d) := by
  intro p
  have hlt := pre_lt hx
  rw [bit_eq, Nat.add_comm]
  rcases Nat.lt_trichotomy p d with h | h | h
  · rw [Nat.testBit_two_pow_add_gt h, ← bit_eq, hx p, ite_eq_left h, ite_eq_left (by omega)]
  · subst h
    rw [Nat.testBit_two_pow_add_eq, ite_eq_left (by omega)]
    have h2 : x.testBit p = false := Nat.testBit_lt_two_pow hlt
    unfold nb
    rw [hA, h2]; rfl
  · rw [ite_eq_right (by omega), Nat.testBit_lt_two_pow]; · rfl
    calc 2 ^ d + x < 2 ^ d + 2 ^ d := by omega
      _ = 2 ^ (d + 1) := by ring
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) h

lemma cnt_succ (A : ℕ → Bool) (d : ℕ) : cnt A (d + 1) = cnt A d + nb A d := by
  unfold cnt; rw [Finset.sum_range_succ]

theorem search_sound {J b : ℕ} {A : ℕ → Bool} (hJ : J = 2 * b + 1) (hb : 1 ≤ b)
    (hbal : ∀ e, 2 ≤ e → e ≤ J → 2 * cnt A e ≤ e) :
    ∀ fuel d x c, 2 ≤ d → d ≤ J → Pre A d x → c = cnt A d → search J b fuel d x c = true →
      ∃ i < J, A i = true ∧ Good J A i (b - 1) := by
  intro fuel
  induction fuel with
  | zero => intro d x c _ _ _ _ h; simp [search] at h
  | succ fuel ih =>
    intro d x c hd2 hd hx hc h
    unfold search at h
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq,
      Nat.blt_eq] at h
    rcases h with h | ⟨⟨h1, h2⟩, h3⟩
    · apply anyGood_sound hJ hb hd hx _ d le_rfl h
      have h4 := sum_rest A hd
      have h5 := hbal J (by omega) le_rfl
      omega
    · cases hA : A d
      · refine ih (d + 1) x c (by omega) h1 (pre_pos hx hA) ?_ h2
        rw [cnt_succ, ← hc]; unfold nb; rw [hA]; rfl
      · have h6 : cnt A (d + 1) = c + 1 := by
          rw [cnt_succ, ← hc]; unfold nb; rw [hA]; rfl
        have h4 := hbal (d + 1) (by omega) h1
        rcases h3 with h3 | h3
        · omega
        · exact ih (d + 1) _ (c + 1) (by omega) h1 (pre_neg hx hA) h6.symm h3

/-- If the search succeeds, a balanced sequence that starts with a negative sign has a good
negative sign. -/
theorem good_of_search {J b : ℕ} {A : ℕ → Bool} (hJ : J = 2 * b + 1) (hb : 1 ≤ b)
    (hs : search J b J 2 1 1 = true) (h0 : A 0 = true)
    (hbal : ∀ e, 2 ≤ e → e ≤ J → 2 * cnt A e ≤ e) :
    ∃ i < J, A i = true ∧ Good J A i (b - 1) := by
  have h1 := hbal 2 le_rfl (by omega)
  have hA1 : A 1 = false := by
    unfold cnt nb at h1
    rw [Finset.sum_range_succ, Finset.sum_range_one, h0] at h1
    cases h : A 1
    · rfl
    · rw [h] at h1; simp at h1
  refine search_sound hJ hb hbal J 2 1 1 le_rfl (by omega) ?_ ?_ hs
  · intro p
    rw [bit_eq]
    rcases p with _ | _ | p
    · unfold nb; rw [h0]; rfl
    · unfold nb; rw [hA1]; rfl
    · rw [ite_eq_right (by omega), Nat.testBit_lt_two_pow]; · rfl
      exact Nat.one_lt_two_pow (by omega)
  · unfold cnt nb
    rw [Finset.sum_range_succ, Finset.sum_range_one, h0, hA1]; rfl

end Compensation.Sign
