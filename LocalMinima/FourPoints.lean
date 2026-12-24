module

public import LocalMinima.Global

@[expose] public section

/-!
# The four-point configuration `{0, k-1, N, N+k-1}` on an even cycle

Here `n = 2 N ≥ 8` and `k = N / 2`. We compute the cost of every move (Proposition 6.1).
-/

open Finset

noncomputable section

namespace Compensation

open EnergySwap Optimalite

variable {n : ℕ}

/-- First differences. -/
def dif (g : ℕ → ℝ) (h : ℕ) : ℝ := g h - g (h + 1)

lemma dif_sub (g : ℕ → ℝ) (h : ℕ) (hh : 1 ≤ h) : dif g (h - 1) - dif g h = curv g h := by
  unfold dif curv
  rw [Nat.sub_add_cancel hh]
  ring

lemma dif_antitone {g : ℕ → ℝ} (hg : H1 n g) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j)
    (hj : j < n / 2) : dif g j ≤ dif g i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have h1 := dif_sub g (j + 1) (by omega)
    rw [Nat.add_sub_cancel] at h1
    have h2 := hg.c_pos (j + 1) (by omega) (by omega)
    linarith [ih (by omega)]

/-- Indicator on `ℕ`, periodic modulo `N`. -/
def fourBit (N k s : ℕ) : Bool := decide (s % N = 0 ∨ s % N = k - 1)

/-- The configuration `{0, k-1, N, N+k-1}` with `N = n / 2` and `k = N / 2`. -/
def four (n : ℕ) (p : ZMod n) : Bool := fourBit (n / 2) (n / 2 / 2) p.val

lemma mod_lt_two_mul {N s : ℕ} (hs : s < 2 * N) : s % N = if s < N then s else s - N := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

lemma four_natCast [NeZero n] (hev : Even n) (s : ℕ) :
    four n (s : ZMod n) = fourBit (n / 2) (n / 2 / 2) s := by
  have hd : n / 2 ∣ n := ⟨2, by obtain ⟨c, hc⟩ := hev; omega⟩
  unfold four fourBit
  rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ hd]

lemma fourBit_shift (N k i s : ℕ) : fourBit N k (i + s) = fourBit N k (i % N + s) := by
  unfold fourBit
  rw [Nat.add_mod i s, Nat.add_mod (i % N) s, Nat.mod_mod]

lemma bval_fourBit {N k : ℕ} (hk : 2 ≤ k) (s : ℕ) :
    bval (fourBit N k s) = (if s % N = 0 then (1 : ℝ) else 0)
      + (if s % N = k - 1 then (1 : ℝ) else 0) := by
  unfold bval fourBit
  by_cases h0 : s % N = 0
  · rw [ite_eq_left (by simp [h0]), ite_eq_left h0, ite_eq_right (by omega), add_zero]
  · by_cases h1 : s % N = k - 1
    · rw [ite_eq_left (by simp [h1]), ite_eq_right h0, ite_eq_left h1, zero_add]
    · rw [ite_eq_right (by simp [h0, h1]), ite_eq_right h0, ite_eq_right h1, add_zero]

/-- Cost of an exchange as a sum over the distances. -/
lemma swap_cost_raw [NeZero n] (hn : 4 ≤ n) (g : ℕ → ℝ) (x : ZMod n → Bool) (t : ZMod n) :
    energy g (swapAt t x) - energy g x
      = sig x t * ∑ j ∈ Ico 1 (n / 2), cpair x t j * dif g j := by
  rw [energy_swap_sub_raw (by omega) g x t, paired_sum hn g x t]
  rfl

/-- The bits around a vertex `t`, in terms of `r = t.val % N`. -/
lemma four_around [NeZero n] (hn : 8 ≤ n) (hev : Even n) (t : ZMod n) :
    ∃ r, r < n / 2 ∧ four n t = fourBit (n / 2) (n / 2 / 2) r ∧
      four n (t - 1) = fourBit (n / 2) (n / 2 / 2) (r + (n / 2 - 1)) ∧
      ∀ j, 1 ≤ j → j < n / 2 → cpair (four n) t j
        = bval (fourBit (n / 2) (n / 2 / 2) (r + j))
          - bval (fourBit (n / 2) (n / 2 / 2) (r + (n / 2 - 1 - j))) := by
  have hnn : n = n / 2 + n / 2 := by obtain ⟨c, hc⟩ := hev; omega
  obtain ⟨i, hi⟩ : ∃ i : ℕ, t = (i : ZMod n) := ⟨t.val, (ZMod.natCast_zmod_val t).symm⟩
  have hback : ∀ j, j < n / 2 → t - 1 - (j : ZMod n)
      = ((i + (n / 2 + (n / 2 - 1 - j)) : ℕ) : ZMod n) := by
    intro j hj
    have h0 : ((i + (n / 2 + (n / 2 - 1 - j)) + (j + 1) : ℕ) : ZMod n) = (i : ZMod n) := by
      rw [show i + (n / 2 + (n / 2 - 1 - j)) + (j + 1) = i + n by omega]
      push_cast
      rw [ZMod.natCast_self, add_zero]
    rw [hi, ← h0]
    push_cast
    ring
  have hper : ∀ s, fourBit (n / 2) (n / 2 / 2) (i + (n / 2 + s))
      = fourBit (n / 2) (n / 2 / 2) (i % (n / 2) + s) := by
    intro s
    rw [← fourBit_shift]
    unfold fourBit
    rw [show i + (n / 2 + s) = i + s + n / 2 by omega, Nat.add_mod_right]
  refine ⟨i % (n / 2), Nat.mod_lt _ (by omega), ?_, ?_, ?_⟩
  · rw [hi, four_natCast hev]
    simpa using fourBit_shift (n / 2) (n / 2 / 2) i 0
  · have h := hback 0 (by omega)
    rw [Nat.cast_zero, sub_zero] at h
    rw [h, four_natCast hev, hper, Nat.sub_zero]
  · intro j h1 h2
    unfold cpair
    rw [hback j h2, four_natCast hev, hper]
    have e : t + (j : ZMod n) = ((i + j : ℕ) : ZMod n) := by rw [hi]; push_cast; ring
    rw [e, four_natCast hev, fourBit_shift]

lemma sum_dif_single (g : ℕ → ℝ) (N A : ℕ) (hA : 1 ≤ A) (hAN : A < N) :
    ∑ j ∈ Ico 1 N, (if j = A then dif g j else 0) = dif g A := by
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_Ico.mpr ⟨hA, hAN⟩)]

/-- Linear form of the indicator, for arguments below `2 N`. -/
lemma bval_fourBit_lt {N k s : ℕ} (hk : 2 ≤ k) (hkN : k ≤ N) (hs : s < 2 * N) :
    bval (fourBit N k s) = (if s = 0 ∨ s = N then (1 : ℝ) else 0)
      + (if s = k - 1 ∨ s = N + (k - 1) then (1 : ℝ) else 0) := by
  rw [bval_fourBit hk, mod_lt_two_mul hs]
  congr 1
  · exact if_congr (by split_ifs <;> omega) rfl rfl
  · exact if_congr (by split_ifs <;> omega) rfl rfl

/-- Pointwise evaluation: the four indicators around `t` in terms of `j`. -/
lemma pair_eval {N k s s' j A B C D : ℕ} (hk : 2 ≤ k) (hkN : k ≤ N) (hs : s < 2 * N)
    (hs' : s' < 2 * N) (w : ℝ)
    (h1 : (s = 0 ∨ s = N) ↔ j = A) (h2 : (s = k - 1 ∨ s = N + (k - 1)) ↔ j = B)
    (h3 : (s' = 0 ∨ s' = N) ↔ j = C) (h4 : (s' = k - 1 ∨ s' = N + (k - 1)) ↔ j = D) :
    (bval (fourBit N k s) - bval (fourBit N k s')) * w
      = (if j = A then w else 0) + (if j = B then w else 0) - (if j = C then w else 0)
        - (if j = D then w else 0) := by
  rw [bval_fourBit_lt hk hkN hs, bval_fourBit_lt hk hkN hs', if_congr h1 rfl rfl,
    if_congr h2 rfl rfl, if_congr h3 rfl rfl, if_congr h4 rfl rfl]
  split_ifs <;> ring

/-- Sum of a single term, or nothing if the place is outside the range. -/
lemma sum_dif_out (g : ℕ → ℝ) (N A : ℕ) (hA : A = 0 ∨ N ≤ A) :
    ∑ j ∈ Ico 1 N, (if j = A then dif g j else 0) = 0 := by
  rw [Finset.sum_ite_eq', ite_eq_right (by rw [Finset.mem_Ico]; omega)]

/-- The weighted sum around `t`. -/
lemma four_sum_eval (g : ℕ → ℝ) {N k r A B C D : ℕ} (hk : 2 ≤ k) (hkN : k ≤ N) (hr : r < N)
    (h1 : ∀ j, 1 ≤ j → j < N → ((r + j = 0 ∨ r + j = N) ↔ j = A))
    (h2 : ∀ j, 1 ≤ j → j < N → ((r + j = k - 1 ∨ r + j = N + (k - 1)) ↔ j = B))
    (h3 : ∀ j, 1 ≤ j → j < N → ((r + (N - 1 - j) = 0 ∨ r + (N - 1 - j) = N) ↔ j = C))
    (h4 : ∀ j, 1 ≤ j → j < N →
      ((r + (N - 1 - j) = k - 1 ∨ r + (N - 1 - j) = N + (k - 1)) ↔ j = D)) :
    ∑ j ∈ Ico 1 N, (bval (fourBit N k (r + j)) - bval (fourBit N k (r + (N - 1 - j)))) * dif g j
      = ∑ j ∈ Ico 1 N, (if j = A then dif g j else 0)
        + ∑ j ∈ Ico 1 N, (if j = B then dif g j else 0)
        - ∑ j ∈ Ico 1 N, (if j = C then dif g j else 0)
        - ∑ j ∈ Ico 1 N, (if j = D then dif g j else 0) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.mem_Ico] at hj
  exact pair_eval hk hkN (by omega) (by omega) _ (h1 j hj.1 hj.2) (h2 j hj.1 hj.2)
    (h3 j hj.1 hj.2) (h4 j hj.1 hj.2)

/-- **Proposition 6.1.** Every move of the four-point configuration costs `D - T(n)`, or at
least `D`. -/
theorem four_cost [NeZero n] (hn : 8 ≤ n) (hev : Even n) {g : ℕ → ℝ} (hg : H1 n g)
    (t : ZMod n) (ht : four n (t - 1) ≠ four n t) :
    energy g (swapAt t (four n)) - energy g (four n)
        = g (n / 2 - 1) - g (n / 2) - thr n g ∨
      g (n / 2 - 1) - g (n / 2) ≤ energy g (swapAt t (four n)) - energy g (four n) := by
  obtain ⟨r, hr, h0, h1, hc⟩ := four_around hn hev t
  have hnn : n = n / 2 + n / 2 := by obtain ⟨c, hc⟩ := hev; omega
  rw [swap_cost_raw (by omega)]
  have hsum : ∑ j ∈ Ico 1 (n / 2), cpair (four n) t j * dif g j
      = ∑ j ∈ Ico 1 (n / 2), (bval (fourBit (n / 2) (n / 2 / 2) (r + j))
          - bval (fourBit (n / 2) (n / 2 / 2) (r + (n / 2 - 1 - j)))) * dif g j := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_Ico] at hj
    rw [hc j hj.1 hj.2]
  rw [hsum]
  have hsig : sig (four n) t = bval (fourBit (n / 2) (n / 2 / 2) (r + (n / 2 - 1)))
      - bval (fourBit (n / 2) (n / 2 / 2) r) := by
    unfold sig; rw [h0, h1]
  rw [hsig]
  rw [h0, h1] at ht
  have hDdif : dif g (n / 2 - 1) = g (n / 2 - 1) - g (n / 2) := by
    unfold dif; rw [Nat.sub_add_cancel (by omega)]
  obtain ⟨N, hN⟩ : ∃ N, n / 2 = N := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, N / 2 = k := ⟨_, rfl⟩
  have hthr : thr n g = dif g (k - 1) - dif g (N - k) := by
    unfold thr
    have a1 := dif_sub g k (by omega)
    split_ifs with h4
    · rw [show n / 4 = k by omega, show N - k = k by omega, a1]
    · have a2 := dif_sub g (k + 1) (by omega)
      rw [Nat.add_sub_cancel] at a2
      rw [show (n - 2) / 4 = k by omega, show (n + 2) / 4 = k + 1 by omega,
        show N - k = k + 1 by omega]
      linarith
  have hanti := fun {i j : ℕ} => dif_antitone hg (i := i) (j := j)
  rw [hN] at hDdif hr ht hanti ⊢
  rw [hk] at ht ⊢
  rw [hthr, ← hDdif]
  have hk2 : 2 ≤ k := by omega
  have hNk : 2 * k ≤ N ∧ N ≤ 2 * k + 1 := by omega
  -- position of `t`
  have hcase : r = 0 ∨ r = k ∨ (3 ≤ k ∧ r = 1) ∨ (3 ≤ k ∧ r = k - 1) := by
    by_contra hne
    push Not at hne
    apply ht
    unfold fourBit
    rw [mod_lt_two_mul (by omega : r + (N - 1) < 2 * N), Nat.mod_eq_of_lt hr]
    congr 1
    apply propext
    split_ifs <;> omega
  have hval : ∀ s, s < 2 * N → bval (fourBit N k s) = (if s = 0 ∨ s = N then (1 : ℝ) else 0)
      + (if s = k - 1 ∨ s = N + (k - 1) then (1 : ℝ) else 0) :=
    fun s hs => bval_fourBit_lt hk2 (by omega) hs
  rw [hval _ (by omega), hval _ (by omega)]
  clear hval hsum hsig hc h0 h1 ht hthr
  rcases hcase with rfl | rfl | ⟨hk3, rfl⟩ | ⟨hk3, rfl⟩
  · left
    rw [four_sum_eval g (A := N) (B := k - 1) (C := N - 1) (D := N - k) hk2 (by omega) hr
      (fun j _ _ => by omega) (fun j _ _ => by omega) (fun j _ _ => by omega)
      (fun j _ _ => by omega),
      sum_dif_out g N _ (by omega), sum_dif_single g N _ (by omega) (by omega),
      sum_dif_single g N _ (by omega) (by omega), sum_dif_single g N _ (by omega) (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
    ring
  · left
    rw [four_sum_eval g (A := N - r) (B := N - 1) (C := r - 1) (D := 0) hk2 (by omega) hr
      (fun j _ _ => by omega) (fun j _ _ => by omega) (fun j _ _ => by omega)
      (fun j _ _ => by omega),
      sum_dif_single g N _ (by omega) (by omega), sum_dif_single g N _ (by omega) (by omega),
      sum_dif_single g N _ (by omega) (by omega), sum_dif_out g N _ (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    ring
  · right
    rw [four_sum_eval g (A := N - 1) (B := k - 2) (C := N) (D := N - k + 1) hk2 (by omega) hr
      (fun j _ _ => by omega) (fun j _ _ => by omega) (fun j _ _ => by omega)
      (fun j _ _ => by omega),
      sum_dif_single g N _ (by omega) (by omega), sum_dif_single g N _ (by omega) (by omega),
      sum_dif_out g N _ (by omega), sum_dif_single g N _ (by omega) (by omega),
      ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    have := hanti (i := k - 2) (j := N - k + 1) (by omega) (by omega) (by omega)
    linarith
  · right
    rw [four_sum_eval g (A := N - k + 1) (B := N) (C := k - 2) (D := N - 1) hk2 (by omega) hr
      (fun j _ _ => by omega) (fun j _ _ => by omega) (fun j _ _ => by omega)
      (fun j _ _ => by omega),
      sum_dif_single g N _ (by omega) (by omega), sum_dif_out g N _ (by omega),
      sum_dif_single g N _ (by omega) (by omega), sum_dif_single g N _ (by omega) (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    have := hanti (i := k - 2) (j := N - k + 1) (by omega) (by omega) (by omega)
    linarith

lemma sum_bval_single (M A : ℕ) (hA : A < M) :
    ∑ j ∈ range M, (if j = A then (1 : ℝ) else 0) = 1 := by
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hA)]

lemma four_sum [NeZero n] (hn : 8 ≤ n) (hev : Even n) (M : ℕ) (h1 : n / 2 / 2 ≤ M)
    (h2 : M ≤ n / 2) : ∑ j ∈ range M, bval (four n (j : ZMod n)) = 2 := by
  have e : ∀ j ∈ range M, bval (four n (j : ZMod n))
      = (if j = 0 then (1 : ℝ) else 0) + (if j = n / 2 / 2 - 1 then (1 : ℝ) else 0) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [four_natCast hev, bval_fourBit (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, sum_bval_single _ _ (by omega),
    sum_bval_single _ _ (by omega)]
  norm_num

lemma four_count [NeZero n] (hn : 8 ≤ n) (hev : Even n) : count (four n) = 4 := by
  have hnn : n = n / 2 + n / 2 := by obtain ⟨c, hc⟩ := hev; omega
  have h : (count (four n) : ℝ) = 4 := by
    unfold count
    push_cast
    have e : ∀ p : ZMod n, (if four n p = true then (1 : ℝ) else 0) = bval (four n p) :=
      fun p => rfl
    simp only [e]
    rw [sum_zmod_eq_sum_range (0 : ZMod n)]
    simp only [zero_add]
    have hs := four_sum hn hev (n / 2) (by omega) le_rfl
    have hr : ∑ j ∈ range n, bval (four n (j : ZMod n))
        = ∑ j ∈ range (n / 2 + n / 2), bval (four n (j : ZMod n)) := by rw [← hnn]
    have h2 : ∑ j ∈ range (n / 2), bval (four n ((n / 2 + j : ℕ) : ZMod n))
        = ∑ j ∈ range (n / 2), bval (four n (j : ZMod n)) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [four_natCast hev, four_natCast hev]
      unfold fourBit
      rw [Nat.add_mod_left]
    rw [hr, Finset.sum_range_add, h2, hs]
    norm_num
  exact_mod_cast h

/-- The four-point configuration is not a global minimizer. -/
theorem four_not_global [NeZero n] (hn : 8 ≤ n) (hev : Even n) {g : ℕ → ℝ} (hg : H1 n g) :
    ¬ IsGlobalMin g (four n) := by
  intro h
  have hc := four_count hn hev
  have hosc := osc_lt_of_global (by omega) hg (four n) (by omega) (by omega) h
    (0 + ((n / 2 / 2 : ℕ) : ZMod n)) 0
  have hf := disc_fwd (disc_isDisc (four n)) 0 (n / 2 / 2)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, hc] at hf
  simp only [zero_add] at hf hosc
  rw [four_sum hn hev _ le_rfl (by omega), nsmul_eq_mul] at hf
  have hk : (4 : ℝ) * ((n / 2 / 2 : ℕ) : ℝ) ≤ n := by
    exact_mod_cast (by omega : 4 * (n / 2 / 2) ≤ n)
  push_cast at hf
  linarith

/-- **Theorem 1.5 (1).** If `D ≥ T(n)` there is a four-point trap on `C_n`; it is strict if
`D > T(n)`. -/
theorem four_trap [NeZero n] (hn : 8 ≤ n) (hev : Even n) {g : ℕ → ℝ} (hg : H1 n g)
    (hD : thr n g ≤ g (n / 2 - 1) - g (n / 2)) :
    count (four n) = 4 ∧ IsTrap g (four n) ∧
      (thr n g < g (n / 2 - 1) - g (n / 2) → IsStrictMin g (four n)) := by
  refine ⟨four_count hn hev, ⟨fun t ht => ?_, four_not_global hn hev hg⟩, fun hD' t ht => ?_⟩
  · rcases four_cost hn hev hg t ht with h | h
    · linarith
    · linarith [hg.D_pos]
  · rcases four_cost hn hev hg t ht with h | h
    · linarith
    · linarith [hg.D_pos]

end Compensation
