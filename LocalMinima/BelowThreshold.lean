module

public import LocalMinima.Threshold
public import LocalMinima.BelowCheck

@[expose] public section

/-!
# A trap below the threshold on `C_1122` (Theorem 1.6)
-/

open Finset

noncomputable section

namespace Compensation

open EnergySwap Optimalite Below

namespace Below

set_option maxRecDepth 100000

theorem last_steps : step 560 < step 559 ∧ step 559 < step 558 ∧
    2 * step 559 ≤ step 558 + step 560 := by decide +kernel

/-- Integer inequalities between consecutive first differences. -/
def stepsOk : ℕ → Bool
  | 0 => true
  | k + 1 => (Nat.blt (step (k + 1)) (step k) &&
      (Nat.ble (2 * step (k + 1)) (step k + step (k + 2)) &&
        Nat.ble (3 * step (k + 1) + step (k + 3)) (step k + 3 * step (k + 2)))) && stepsOk k

theorem stepsOk_eq : stepsOk 558 = true := by decide +kernel

lemma stepsOk_sound : ∀ K, stepsOk K = true → ∀ k < K, step (k + 1) < step k ∧
    2 * step (k + 1) ≤ step k + step (k + 2) ∧
    3 * step (k + 1) + step (k + 3) ≤ step k + 3 * step (k + 2) := by
  intro K
  induction K with
  | zero => intro _ k hk; omega
  | succ K ih =>
    intro h k hk
    unfold stepsOk at h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq,
      Nat.ble_eq] at h
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | h'
    · exact h.1
    · exact ih h.2 k h'

lemma allMoves_sound : ∀ K, allMoves K = true → ∀ k < K, moveOk k = true := by
  intro K
  induction K with
  | zero => intro _ k hk; omega
  | succ K ih =>
    intro h k hk
    unfold allMoves at h
    rw [Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | h'
    · exact h.1
    · exact ih h.2 k h'

/-- The kernel: `g h = ∑_{h ≤ j ≤ 560} step j`. -/
def ker (h : ℕ) : ℝ := ∑ j ∈ Ico h 561, (step j : ℝ)

lemma ker_dif {j : ℕ} (hj : j ≤ 560) : dif ker j = step j := by
  unfold dif ker
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]; ring

attribute [irreducible] ker

lemma ker_curv {h : ℕ} (h1 : 1 ≤ h) (h2 : h ≤ 560) :
    curv ker h = (step (h - 1) : ℝ) - step h := by
  rw [← dif_sub ker h h1, ker_dif (by omega), ker_dif h2]

lemma ker_D : ker 560 - ker 561 = 19999999 := by
  have h := ker_dif (j := 560) le_rfl
  unfold dif at h
  rw [h]
  have : step 560 = 19999999 := by decide +kernel
  rw [this]; norm_num

theorem ker_H1 : H1 1122 ker := by
  have hs := stepsOk_sound 558 stepsOk_eq
  refine ⟨?_, fun k h1 h2 => ?_, fun k h1 h2 => ?_⟩
  · show 0 < ker 560 - ker 561
    rw [ker_D]; norm_num
  · have h2' : k < 561 := h2
    rw [ker_curv (by omega) (by omega)]
    have h3 : step k < step (k - 1) := by
      rcases (by omega : k - 1 < 558 ∨ k = 559 ∨ k = 560) with h | rfl | rfl
      · have h3 := (hs (k - 1) h).1
        rwa [Nat.sub_add_cancel (by omega)] at h3
      · exact last_steps.2.1
      · exact last_steps.1
    have : (step k : ℝ) < step (k - 1) := by exact_mod_cast h3
    linarith
  · have h2' : k + 1 < 561 := h2
    rw [ker_curv (by omega) (by omega), ker_curv (by omega) (by omega), Nat.add_sub_cancel]
    have h3 : 2 * step k ≤ step (k - 1) + step (k + 1) := by
      rcases (by omega : k - 1 < 558 ∨ k = 559) with h | rfl
      · have h3 := (hs (k - 1) h).2.1
        rwa [Nat.sub_add_cancel (by omega), show k - 1 + 2 = k + 1 by omega] at h3
      · exact last_steps.2.2
    have : (2 : ℝ) * step k ≤ step (k - 1) + step (k + 1) := by exact_mod_cast h3
    linarith

theorem ker_H2 : H2 1122 ker := by
  have hs := stepsOk_sound 558 stepsOk_eq
  intro h h1 h2
  have h2' : h + 2 ≤ 561 := h2
  rw [ker_curv (by omega) (by omega), ker_curv (by omega) (by omega),
    ker_curv (by omega) (by omega), Nat.add_sub_cancel]
  have h3 := (hs (h - 2) (by omega)).2.2
  rw [show h - 2 + 1 = h - 1 by omega, show h - 2 + 3 = h + 1 by omega,
    show h - 2 + 2 = h by omega] at h3
  have h4 : (3 : ℝ) * step (h - 1) + step (h + 1) ≤ step (h - 2) + 3 * step h := by
    exact_mod_cast h3
  rw [show h - 1 - 1 = h - 2 by omega]
  linarith

theorem ker_below : ker (1122 / 2 - 1) - ker (1122 / 2) < thr 1122 ker := by
  rw [show 1122 / 2 - 1 = 560 by norm_num, show 1122 / 2 = 561 by norm_num, ker_D]
  unfold thr
  rw [ite_eq_right (by norm_num), show (1122 - 2) / 4 = 280 by norm_num,
    show (1122 + 2) / 4 = 281 by norm_num, ker_curv (by norm_num) (by norm_num),
    ker_curv (by norm_num) (by norm_num)]
  have h1 : step 279 = step 281 + 20000000 := by decide +kernel
  have h2 : (step 279 : ℝ) = step 281 + 20000000 := by rw [h1]; push_cast; ring
  norm_num only
  linarith

/-- The configuration. -/
def conf (p : ZMod 1122) : Bool := Nat.beq (pt p.val) 1

lemma pt_mod (k : ℕ) : pt (k % 561) = pt k := by unfold pt; rw [Nat.mod_mod]

lemma pt_congr {i j : ℕ} (h : i % 561 = j % 561) : pt i = pt j := by
  rw [← pt_mod i, h, pt_mod]

lemma pt_lt (k : ℕ) : pt k < 2 := Nat.mod_lt _ (by norm_num)

lemma conf_cast (k : ℕ) : conf (k : ZMod 1122) = Nat.beq (pt k) 1 := by
  unfold conf
  rw [ZMod.val_natCast, pt_congr (Nat.mod_mod_of_dvd k (by norm_num : 561 ∣ 1122))]

lemma bval_conf (k : ℕ) : bval (conf (k : ZMod 1122)) = (pt k : ℝ) := by
  rw [conf_cast]
  have := pt_lt k
  rcases (by omega : pt k = 0 ∨ pt k = 1) with h | h <;> rw [h] <;> simp [bval]

lemma sumTo_eq (f : ℕ → ℕ) (k : ℕ) : sumTo f k = ∑ j ∈ Ico 1 (k + 1), f j := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Finset.sum_Ico_succ_top (by omega), ← ih]; rfl

/-- Cost of a move for an integer kernel and a periodic word given on `ℕ`. -/
lemma cost_nat {n : ℕ} [NeZero n] (hn : 4 ≤ n) {g : ℕ → ℝ} {x : ZMod n → Bool} {P s : ℕ → ℕ}
    (hx : ∀ k : ℕ, bval (x (k : ZMod n)) = (P k : ℝ))
    (hs : ∀ j, 1 ≤ j → j < n / 2 → dif g j = s j) (i : ℕ) :
    energy g (swapAt (i : ZMod n) x) - energy g x = ((P (i + (n - 1)) : ℝ) - P i)
      * (((∑ j ∈ Ico 1 (n / 2), s j * P (i + j) : ℕ) : ℝ)
        - ((∑ j ∈ Ico 1 (n / 2), s j * P (i + (n - 1) - j) : ℕ) : ℝ)) := by
  have e1 : ∀ j, j ≤ n - 1 → (i : ZMod n) - 1 - (j : ZMod n) = ((i + (n - 1) - j : ℕ) : ZMod n) := by
    intro j hj
    have h0 : ((i + (n - 1) - j + (j + 1) : ℕ) : ZMod n) = (i : ZMod n) := by
      rw [show i + (n - 1) - j + (j + 1) = i + n by omega, Nat.cast_add, ZMod.natCast_self,
        add_zero]
    rw [← h0]; push_cast; ring
  have e0 := e1 0 (by omega)
  rw [Nat.cast_zero, sub_zero, Nat.sub_zero] at e0
  rw [swap_cost_raw hn]
  congr 1
  · unfold sig; rw [e0, hx, hx]
  · push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' := Finset.mem_Ico.mp hj
    rw [hs j hj'.1 hj'.2]
    unfold cpair
    rw [e1 j (by omega), ← Nat.cast_add, hx, hx]
    ring

lemma move_ne {n : ℕ} [NeZero n] {x : ZMod n → Bool} {P : ℕ → ℕ}
    (hx : ∀ k : ℕ, bval (x (k : ZMod n)) = (P k : ℝ)) {i : ℕ}
    (ht : x ((i : ZMod n) - 1) ≠ x (i : ZMod n)) : P (i + (n - 1)) ≠ P i := by
  intro h
  apply ht
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have e0 : (i : ZMod n) - 1 = ((i + (n - 1) : ℕ) : ZMod n) := by
    have h0 : ((i + (n - 1) + 1 : ℕ) : ZMod n) = (i : ZMod n) := by
      rw [show i + (n - 1) + 1 = i + n by omega, Nat.cast_add, ZMod.natCast_self, add_zero]
    rw [← h0]; push_cast; ring
  have h3 : bval (x ((i : ZMod n) - 1)) = bval (x (i : ZMod n)) := by rw [e0, hx, hx, h]
  revert h3
  cases x ((i : ZMod n) - 1) <;> cases x (i : ZMod n) <;> simp [bval]

/-- From the integer comparison to the strict inequality. -/
lemma strict_of_check {n M K : ℕ} [NeZero n] (hn : 4 ≤ n) (hM : n / 2 = M) (hK : n - 1 = K)
    {g : ℕ → ℝ} {x : ZMod n → Bool}
    {P s : ℕ → ℕ} (hx : ∀ k : ℕ, bval (x (k : ZMod n)) = (P k : ℝ))
    (hs : ∀ j, 1 ≤ j → j < M → dif g j = s j) (hP : ∀ k, P k < 2)
    (hok : ∀ i, P (i + K) = P i ∨
      (P i = 0 ∧ ∑ j ∈ Ico 1 M, s j * P (i + K - j) < ∑ j ∈ Ico 1 M, s j * P (i + j)) ∨
      (P i = 1 ∧ ∑ j ∈ Ico 1 M, s j * P (i + j) < ∑ j ∈ Ico 1 M, s j * P (i + K - j))) :
    IsStrictMin g x := by
  subst hM hK
  intro t ht
  obtain ⟨i, hi, rfl⟩ : ∃ i < n, t = ((i : ℕ) : ZMod n) :=
    ⟨t.val, ZMod.val_lt t, (ZMod.natCast_zmod_val t).symm⟩
  have hcost := cost_nat hn hx hs i
  have a1 := hP i
  have a2 := hP (i + (n - 1))
  rcases hok i with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact absurd h (move_ne hx ht)
  · have h3 : P (i + (n - 1)) = 1 ∨ P (i + (n - 1)) = 0 := by omega
    rcases h3 with h3 | h3
    · rw [h1, h3, Nat.cast_one, Nat.cast_zero, sub_zero, one_mul] at hcost
      have h4 : ((∑ j ∈ Ico 1 (n / 2), s j * P (i + (n - 1) - j) : ℕ) : ℝ)
          < ((∑ j ∈ Ico 1 (n / 2), s j * P (i + j) : ℕ) : ℝ) := by exact_mod_cast h2
      linarith
    · exact absurd (h3.trans h1.symm) (move_ne hx ht)
  · have h3 : P (i + (n - 1)) = 1 ∨ P (i + (n - 1)) = 0 := by omega
    rcases h3 with h3 | h3
    · exact absurd (h3.trans h1.symm) (move_ne hx ht)
    · rw [h1, h3, Nat.cast_one, Nat.cast_zero, zero_sub, neg_one_mul] at hcost
      have h4 : ((∑ j ∈ Ico 1 (n / 2), s j * P (i + j) : ℕ) : ℝ)
          < ((∑ j ∈ Ico 1 (n / 2), s j * P (i + (n - 1) - j) : ℕ) : ℝ) := by exact_mod_cast h2
      linarith

lemma moveOk_iff {i : ℕ} (h : moveOk i = true) : pt (i + 1121) = pt i ∨
    (pt i = 0 ∧ ∑ j ∈ Ico 1 561, step j * pt (i + 1121 - j)
      < ∑ j ∈ Ico 1 561, step j * pt (i + j)) ∨
    (pt i = 1 ∧ ∑ j ∈ Ico 1 561, step j * pt (i + j)
      < ∑ j ∈ Ico 1 561, step j * pt (i + 1121 - j)) := by
  unfold moveOk at h
  simp only [sumTo_eq] at h
  have a1 := pt_lt i
  by_cases h1 : pt (i + 1121) = pt i
  · exact Or.inl h1
  · right
    rw [show Nat.beq (pt (i + 1121)) (pt i) = false from by
      rw [← Bool.not_eq_true, Nat.beq_eq]; exact h1, Bool.cond_false] at h
    rcases (by omega : pt i = 0 ∨ pt i = 1) with h0 | h0
    · left
      rw [h0, show Nat.beq 0 0 = true from rfl, Bool.cond_true, Nat.blt_eq] at h
      exact ⟨h0, h⟩
    · right
      rw [h0, show Nat.beq 1 0 = false from rfl, Bool.cond_false, Nat.blt_eq] at h
      exact ⟨h0, h⟩

lemma moves_all (i : ℕ) : pt (i + 1121) = pt i ∨
    (pt i = 0 ∧ ∑ j ∈ Ico 1 561, step j * pt (i + 1121 - j)
      < ∑ j ∈ Ico 1 561, step j * pt (i + j)) ∨
    (pt i = 1 ∧ ∑ j ∈ Ico 1 561, step j * pt (i + j)
      < ∑ j ∈ Ico 1 561, step j * pt (i + 1121 - j)) := by
  have h := moveOk_iff (allMoves_sound 561 allMoves_eq (i % 561) (Nat.mod_lt _ (by norm_num)))
  have hP : ∑ j ∈ Ico 1 561, step j * pt (i % 561 + j)
      = ∑ j ∈ Ico 1 561, step j * pt (i + j) :=
    Finset.sum_congr rfl (fun j _ => by
      rw [pt_congr (show (i % 561 + j) % 561 = (i + j) % 561 by omega)])
  have hQ : ∑ j ∈ Ico 1 561, step j * pt (i % 561 + 1121 - j)
      = ∑ j ∈ Ico 1 561, step j * pt (i + 1121 - j) :=
    Finset.sum_congr rfl (fun j hj => by
      rw [Finset.mem_Ico] at hj
      rw [pt_congr (show (i % 561 + 1121 - j) % 561 = (i + 1121 - j) % 561 by omega)])
  rwa [hP, hQ, pt_mod, pt_congr (show (i % 561 + 1121) % 561 = (i + 1121) % 561 by omega)] at h

/-- Every available move strictly raises the energy. -/
theorem conf_strict : IsStrictMin ker conf := by
  have h := @strict_of_check 1122 561 1121 _ (by norm_num) (by norm_num) (by norm_num) ker conf pt
    step bval_conf (fun _ _ h2 => ker_dif (Nat.le_of_lt_succ h2)) pt_lt moves_all
  with_reducible exact h

theorem conf_weak : IsWeakMin ker conf := by
  with_reducible exact IsStrictMin.weak conf_strict

lemma sumTo_range (f : ℕ → ℕ) (K : ℕ) : sumTo f K + f 0 = ∑ j ∈ range (K + 1), f j := by
  induction K with
  | zero => simp [sumTo]
  | succ K ih => rw [Finset.sum_range_succ, ← ih]; simp only [sumTo]; ring

/-- Number of points, for a word given on `ℕ`. -/
lemma count_nat {n : ℕ} [NeZero n] {x : ZMod n → Bool} {P : ℕ → ℕ}
    (hx : ∀ k : ℕ, bval (x (k : ZMod n)) = (P k : ℝ)) : count x + P n = sumTo P n + P 0 := by
  rw [sumTo_range, Finset.sum_range_succ]
  congr 1
  have h : (count x : ℝ) = ((∑ j ∈ range n, P j : ℕ) : ℝ) := by
    unfold count
    push_cast
    have e : ∀ p : ZMod n, (if x p = true then (1 : ℝ) else 0) = bval (x p) := fun p => rfl
    simp only [e]
    rw [sum_zmod_eq_sum_range (0 : ZMod n)]
    simp only [zero_add, hx]
  exact_mod_cast h

/-- Number of points. -/
theorem conf_count : count conf = 374 := by
  have h := count_nat bval_conf
  have h1 : sumTo pt 1122 = 374 ∧ pt 1122 = pt 0 := by decide +kernel
  omega

theorem conf_not_global : ¬ IsGlobalMin ker conf := by
  intro h
  have hosc := osc_lt_of_global (by norm_num) ker_H1 conf (by rw [conf_count]; norm_num)
    (by rw [conf_count]; norm_num) h (((75 : ℕ) : ZMod 1122) + ((3 : ℕ) : ZMod 1122))
    ((75 : ℕ) : ZMod 1122)
  have hf := disc_fwd (disc_isDisc conf) ((75 : ℕ) : ZMod 1122) 3
  have b0 : bval (conf (((75 : ℕ) : ZMod 1122) + ((0 : ℕ) : ZMod 1122))) = 1 := by
    rw [← Nat.cast_add, bval_conf, show pt (75 + 0) = 1 by decide +kernel]; norm_num
  have b1 : bval (conf (((75 : ℕ) : ZMod 1122) + ((1 : ℕ) : ZMod 1122))) = 0 := by
    rw [← Nat.cast_add, bval_conf, show pt (75 + 1) = 0 by decide +kernel]; norm_num
  have b2 : bval (conf (((75 : ℕ) : ZMod 1122) + ((2 : ℕ) : ZMod 1122))) = 1 := by
    rw [← Nat.cast_add, bval_conf, show pt (75 + 2) = 1 by decide +kernel]; norm_num
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, conf_count,
    b0, b1, b2] at hf
  rw [hf] at hosc
  norm_num at hosc

end Below

/-- **Theorem 1.6.** On `C_1122` there are a kernel satisfying (H1) and (H2) with `D < T(1122)`
and a strict trap with 374 points. -/
theorem trap_below_threshold : ∃ g : ℕ → ℝ, H1 1122 g ∧ H2 1122 g ∧
    g (1122 / 2 - 1) - g (1122 / 2) < thr 1122 g ∧
    ∃ x : ZMod 1122 → Bool, count x = 374 ∧ IsTrap g x ∧ IsStrictMin g x := by
  refine ⟨ker, ker_H1, ker_H2, ker_below, conf, conf_count, ⟨conf_weak, conf_not_global⟩, ?_⟩
  with_reducible exact conf_strict

end Compensation
