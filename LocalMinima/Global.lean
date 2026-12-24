module

public import LocalMinima.Descent

@[expose] public section

/-!
# Local and global minimizers

* Oscillation below one: the configuration is a rotation of the mechanical word, so all these
  configurations with the same number of points have the same energy.
* Theorem 1.1 of the article: for an odd gcd every local minimizer is global.
* Theorem 1.2 of the article: with moves and double moves, descent never stops early.
-/

open Finset

noncomputable section

namespace Compensation

open EnergySwap

namespace Optimalite

variable {n : ℕ}

/-! ## Definitions -/

/-- Rotation : `(rot k x) p = x (p + k)`. -/
def rot (k : ZMod n) (x : ZMod n → Bool) : ZMod n → Bool := fun p => x (p + k)

/-- Number of points on the arc u, u+1, …, u+j−1. -/
def arcCount (x : ZMod n → Bool) (u : ZMod n) (j : ℕ) : ℕ :=
  ∑ i ∈ range j, (if x (u + (i : ZMod n)) then 1 else 0)

/-! ## Number of points, rotation, energy, existence -/

lemma count_swapAt [NeZero n] (t : ZMod n) (x : ZMod n → Bool) :
    count (swapAt t x) = count x := by
  unfold count swapAt
  exact Fintype.sum_equiv (Equiv.swap (t - 1) t) _ _ (fun _ => rfl)

lemma count_rot [NeZero n] (k : ZMod n) (x : ZMod n → Bool) : count (rot k x) = count x := by
  unfold count rot
  exact Fintype.sum_equiv (Equiv.addRight k) _ _ (fun _ => rfl)

lemma cdist_add_right (i j k : ZMod n) : cdist (i + k) (j + k) = cdist i j := by
  unfold cdist
  have e1 : (j + k) - (i + k) = j - i := by ring
  have e2 : (i + k) - (j + k) = i - j := by ring
  rw [e1, e2]

lemma pairTerm_rot (g : ℕ → ℝ) (k : ZMod n) (x : ZMod n → Bool) (i j : ZMod n) :
    pairTerm g (rot k x) i j = pairTerm g x (i + k) (j + k) := by
  unfold pairTerm rot
  rw [cdist_add_right]
  simp only [add_left_inj]

lemma energy_rot [NeZero n] (g : ℕ → ℝ) (k : ZMod n) (x : ZMod n → Bool) :
    energy g (rot k x) = energy g x := by
  have h1 := two_mul_energy g (rot k x)
  have h2 := two_mul_energy g x
  suffices h : energyOrd g (rot k x) = energyOrd g x by linarith
  unfold energyOrd
  simp only [pairTerm_rot]
  apply Fintype.sum_equiv (Equiv.addRight k)
  intro i
  apply Fintype.sum_equiv (Equiv.addRight k)
  intro j
  rfl

lemma exists_global_min [NeZero n] (g : ℕ → ℝ) (x : ZMod n → Bool) :
    ∃ y : ZMod n → Bool, count y = count x ∧ IsGlobalMin g y := by
  classical
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter (fun z : ZMod n → Bool => count z = count x)) (energy g)
    ⟨x, by simp⟩
  have hyc : count y = count x := (Finset.mem_filter.mp hy).2
  refine ⟨y, hyc, fun z hz => hmin z ?_⟩
  simp [hz, hyc]

lemma global_is_weak [NeZero n] (g : ℕ → ℝ) (y : ZMod n → Bool) (hy : IsGlobalMin g y) :
    IsWeakMin g y :=
  fun t _ => hy _ (count_swapAt t y)

/-! ## Oscillation < 1: the mechanical word and its rotations -/

lemma disc_arc [NeZero n] (x : ZMod n → Bool) (u : ZMod n) (j : ℕ) :
    disc x (u + j) - disc x u = (n : ℝ) * arcCount x u j - j * (count x : ℝ) := by
  rw [disc_fwd (disc_isDisc x), sum_sub_distrib, ← mul_sum, sum_const, card_range,
    nsmul_eq_mul]
  unfold arcCount
  push_cast
  simp [bval]

/-- At a maximum u of a configuration of oscillation < 1: F(u, j) = ⌊j·a/n⌋. -/
lemma arc_floor [NeZero n] (x : ZMod n → Bool) (u : ZMod n) (hu : EMax (disc x) u)
    (hR : ∀ p q, disc x p - disc x q < n) (j : ℕ) :
    arcCount x u j = j * count x / n := by
  have h := disc_arc x u j
  have h1 := hu (u + j)
  have h2 := hR u (u + j)
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have lo : arcCount x u j * n ≤ j * count x := by
    have : (arcCount x u j : ℝ) * n ≤ j * count x := by linarith
    exact_mod_cast this
  have hi : j * count x < (arcCount x u j + 1) * n := by
    have : (j : ℝ) * count x < (arcCount x u j + 1) * n := by linarith
    exact_mod_cast this
  apply le_antisymm
  · exact (Nat.le_div_iff_mul_le hn).mpr lo
  · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hn).mpr hi)

lemma bit_mech [NeZero n] (x : ZMod n → Bool) (u : ZMod n) (hu : EMax (disc x) u)
    (hR : ∀ p q, disc x p - disc x q < n) (j : ℕ) :
    x (u + j) = mechBit (count x) n j := by
  have h0 := arc_floor x u hu hR j
  have h1 := arc_floor x u hu hR (j + 1)
  have hs : arcCount x u (j + 1) = arcCount x u j + (if x (u + (j : ZMod n)) then 1 else 0) := by
    unfold arcCount
    rw [Finset.sum_range_succ]
  unfold mechBit
  rw [← h0, ← h1]
  cases hx : x (u + (j : ZMod n)) <;> simp [hx] at hs <;> simp [hs]

/-- **Orbit of the mechanical word.** If the oscillation is < 1, the configuration is the rotation
(by a maximum u of the discrepancy) of the mechanical word of slope count x / n. -/
theorem R_lt_one_orbit [NeZero n] (x : ZMod n → Bool) (hR : ∀ p q, disc x p - disc x q < n) :
    ∃ u : ZMod n, ∀ p : ZMod n, x p = mechBit (count x) n (p - u).val := by
  obtain ⟨u, -, hu⟩ := Finset.exists_max_image Finset.univ (disc x) Finset.univ_nonempty
  refine ⟨u, fun p => ?_⟩
  have e : u + (((p - u).val : ℕ) : ZMod n) = p := by
    rw [ZMod.natCast_zmod_val]
    ring
  rw [← bit_mech x u (fun q => hu q (Finset.mem_univ q)) hR, e]

/-- **Equivalence by rotation.** Two configurations with the same number of points and with
oscillation < 1 are rotations of each other. -/
theorem rotation_of_R_lt_one [NeZero n] (x y : ZMod n → Bool) (hc : count x = count y)
    (hx : ∀ p q, disc x p - disc x q < n) (hy : ∀ p q, disc y p - disc y q < n) :
    ∃ k : ZMod n, x = rot k y := by
  obtain ⟨u, hu⟩ := R_lt_one_orbit x hx
  obtain ⟨w, hw⟩ := R_lt_one_orbit y hy
  refine ⟨w - u, funext fun p => ?_⟩
  have e : p + (w - u) - w = p - u := by ring
  show x p = y (p + (w - u))
  rw [hu, hw, e, hc]

/-! ## Empty and full configurations -/

lemma count_le [NeZero n] (x : ZMod n → Bool) : count x ≤ n := by
  unfold count
  calc ∑ p : ZMod n, (if x p then 1 else 0) ≤ ∑ _p : ZMod n, 1 :=
        Finset.sum_le_sum (fun p _ => by split_ifs <;> omega)
    _ = n := by simp [ZMod.card]

lemma false_of_count_zero [NeZero n] (x : ZMod n → Bool) (h : count x = 0) (p : ZMod n) :
    x p = false := by
  unfold count at h
  have := (Finset.sum_eq_zero_iff.mp h) p (Finset.mem_univ p)
  cases hx : x p
  · rfl
  · simp [hx] at this

lemma true_of_count_full [NeZero n] (x : ZMod n → Bool) (h : count x = n) (p : ZMod n) :
    x p = true := by
  by_contra hp
  simp only [Bool.not_eq_true] at hp
  have hlt : count x < n := by
    unfold count
    calc ∑ q : ZMod n, (if x q then 1 else 0) < ∑ _q : ZMod n, 1 :=
          Finset.sum_lt_sum (fun q _ => by split_ifs <;> omega)
            ⟨p, Finset.mem_univ p, by simp [hp]⟩
      _ = n := by simp [ZMod.card]
  omega

lemma global_of_count_zero [NeZero n] (g : ℕ → ℝ) (x : ZMod n → Bool) (h : count x = 0) :
    IsGlobalMin g x := by
  intro y hy
  have : y = x := funext fun p => by
    rw [false_of_count_zero y (hy.trans h), false_of_count_zero x h]
  rw [this]

lemma global_of_count_full [NeZero n] (g : ℕ → ℝ) (x : ZMod n → Bool) (h : count x = n) :
    IsGlobalMin g x := by
  intro y hy
  have : y = x := funext fun p => by
    rw [true_of_count_full y (hy.trans h), true_of_count_full x h]
  rw [this]

/-! ## Hypothesis (H1) and moves -/

lemma H1.c_antitone {g : ℕ → ℝ} (h : H1 n g) {j k : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k)
    (hk : k < n / 2) : curv g k ≤ curv g j := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hjk ih => exact (h.c_mono k (by omega) (by omega)).trans (ih (by omega))

lemma H1.delta_pos {g : ℕ → ℝ} (h : H1 n g) : 0 < delta n g := by
  unfold delta
  split_ifs with h3
  · exact lt_min h.D_pos (h.c_pos _ (by omega) (by omega))
  · exact h.D_pos

lemma delta_le_D (g : ℕ → ℝ) : delta n g ≤ g (n / 2 - 1) - g (n / 2) := by
  unfold delta
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

lemma H1.delta_le_c {g : ℕ → ℝ} (h : H1 n g) (k : ℕ) (hk : 2 ≤ k) (hkN : k < n / 2) :
    delta n g ≤ curv g k := by
  unfold delta
  rw [ite_eq_left (by omega)]
  exact (min_le_right _ _).trans (h.c_antitone hk (by omega) (by omega))

lemma IsMove.count_eq [NeZero n] {x y : ZMod n → Bool} (h : IsMove x y) :
    count y = count x := by
  obtain ⟨t, -, rfl⟩ := h
  exact count_swapAt t x

lemma IsDoubleMove.count_eq [NeZero n] {x y : ZMod n → Bool} (h : IsDoubleMove x y) :
    count y = count x := by
  obtain ⟨-, t, -, -, -, rfl⟩ := h
  rw [count_swapAt, count_swapAt]

/-- The dichotomy, in terms of moves and double moves. -/
theorem descent_of_osc [NeZero n] (hn : 4 ≤ n) {g : ℕ → ℝ} (hg : H1 n g) (x : ZMod n → Bool)
    (ha0 : 0 < count x) (han : count x < n) (hR : ∃ p q, (n : ℝ) ≤ disc x p - disc x q) :
    (∃ y, IsMove x y ∧ energy g y ≤ energy g x - delta n g / 2) ∨
      ∃ u v, AntipodalPair g x (count x) (disc x) u v (delta n g) := by
  have h0 := hg.delta_pos
  rcases dichotomy hn g (disc_isDisc x) ha0 han hg.c_mono hg.c_pos hg.D_pos
    (γ := delta n g / 2) (ρ := delta n g) (by linarith) (by linarith [delta_le_D (n := n) g])
    (fun k h1 h2 => by linarith [hg.delta_le_c k h1 h2]) hg.delta_le_c hR with ⟨t, h1, h2⟩ | h
  · exact Or.inl ⟨_, ⟨t, h1, rfl⟩, by linarith⟩
  · exact Or.inr h

theorem descent [NeZero n] (hn : 4 ≤ n) {g : ℕ → ℝ} (hg : H1 n g) (x : ZMod n → Bool)
    (ha0 : 0 < count x) (han : count x < n) (hR : ∃ p q, (n : ℝ) ≤ disc x p - disc x q) :
    ∃ y, (IsMove x y ∨ IsDoubleMove x y) ∧ energy g y ≤ energy g x - delta n g / 2 := by
  rcases descent_of_osc hn hg x ha0 han hR with ⟨y, h1, h2⟩ | ⟨u, v, P⟩
  · exact ⟨y, Or.inl h1, h2⟩
  · obtain ⟨t, h1, h2, h3, h4⟩ := P.double_move hn (disc_isDisc x) ha0 han
    have := hg.delta_pos
    exact ⟨_, Or.inr ⟨P.even_n, t, h1, h2, h3, rfl⟩, by linarith⟩

/-- A global minimizer has oscillation below one. -/
theorem osc_lt_of_global [NeZero n] (hn : 4 ≤ n) {g : ℕ → ℝ} (hg : H1 n g) (x : ZMod n → Bool)
    (ha0 : 0 < count x) (han : count x < n) (hx : IsGlobalMin g x) :
    ∀ p q, disc x p - disc x q < n := by
  by_contra hc
  push Not at hc
  obtain ⟨y, h1, h2⟩ := descent hn hg x ha0 han hc
  have hy : count y = count x := h1.elim IsMove.count_eq IsDoubleMove.count_eq
  have := hx y hy
  have := hg.delta_pos
  linarith

/-- Conversely, oscillation below one implies global minimality. -/
theorem global_of_osc_lt [NeZero n] (hn : 4 ≤ n) {g : ℕ → ℝ} (hg : H1 n g) (x : ZMod n → Bool)
    (ha0 : 0 < count x) (han : count x < n) (hx : ∀ p q, disc x p - disc x q < n) :
    IsGlobalMin g x := by
  obtain ⟨y, hyc, hy⟩ := exists_global_min g x
  have hRy := osc_lt_of_global hn hg y (by rw [hyc]; exact ha0) (by rw [hyc]; exact han) hy
  obtain ⟨k, hk⟩ := rotation_of_R_lt_one x y hyc.symm hx hRy
  intro z hz
  rw [hk, energy_rot]
  exact hy z (by rw [hz, hyc])

/-- A configuration with `0 < a < n` points that is not global has oscillation at least one. -/
theorem osc_of_not_global [NeZero n] (hn : 4 ≤ n) {g : ℕ → ℝ} (hg : H1 n g) (x : ZMod n → Bool)
    (ha0 : 0 < count x) (han : count x < n) (hx : ¬ IsGlobalMin g x) :
    ∃ p q, (n : ℝ) ≤ disc x p - disc x q := by
  by_contra hc
  push Not at hc
  exact hx (global_of_osc_lt hn hg x ha0 han hc)

lemma count_bounds_of_not_global [NeZero n] (g : ℕ → ℝ) (x : ZMod n → Bool)
    (hx : ¬ IsGlobalMin g x) : 0 < count x ∧ count x < n := by
  constructor
  · by_contra h
    exact hx (global_of_count_zero g x (by omega))
  · by_contra h
    exact hx (global_of_count_full g x (by have := count_le x; omega))

/-! ## Theorem 1.1 -/

/-- **Theorem 1.1.** Under (H1), if `gcd(n, a)` is odd, every local minimizer with `a` points
is global, and it is a rotation of the mechanical word. -/
theorem local_min_is_global_of_odd_gcd [NeZero n] (hn : 4 ≤ n) {g : ℕ → ℝ} (hg : H1 n g)
    (x : ZMod n → Bool) (ha0 : 0 < count x) (han : count x < n)
    (hL : Odd (Nat.gcd n (count x))) (hw : IsWeakMin g x) :
    IsGlobalMin g x ∧ ∃ u : ZMod n, ∀ p : ZMod n, x p = mechBit (count x) n (p - u).val := by
  have hosc : ∀ p q, disc x p - disc x q < n := by
    by_contra hc
    push Not at hc
    rcases descent_of_osc hn hg x ha0 han hc with ⟨y, ⟨t, ht, rfl⟩, h2⟩ | ⟨u, v, P⟩
    · have := hw t ht
      have := hg.delta_pos
      linarith
    · have h2 : 2 ∣ Nat.gcd n (count x) :=
        Nat.dvd_gcd P.even_n.two_dvd P.even_a.two_dvd
      exact (Nat.not_even_iff_odd.mpr hL) (even_iff_two_dvd.mpr h2)
  exact ⟨global_of_osc_lt hn hg x ha0 han hosc, R_lt_one_orbit x hosc⟩

/-- **Theorem 1.1, last sentence.** Under (H1) every local minimizer on an odd cycle is global. -/
theorem local_min_is_global_of_odd [NeZero n] (hn : 4 ≤ n) (hodd : Odd n) {g : ℕ → ℝ}
    (hg : H1 n g) (x : ZMod n → Bool) (hw : IsWeakMin g x) : IsGlobalMin g x := by
  by_contra hx
  obtain ⟨ha0, han⟩ := count_bounds_of_not_global g x hx
  exact hx (local_min_is_global_of_odd_gcd hn hg x ha0 han
    (hodd.of_dvd_nat (Nat.gcd_dvd_left _ _)) hw).1

/-! ## Theorem 1.2 -/

/-- **Theorem 1.2.** Under (H1), from every configuration that is not a global minimizer, some
move or some double move lowers the energy by at least `δ / 2`. -/
theorem double_descent [NeZero n] (hn : 4 ≤ n) {g : ℕ → ℝ} (hg : H1 n g) (x : ZMod n → Bool)
    (hx : ¬ IsGlobalMin g x) :
    ∃ y, (IsMove x y ∨ IsDoubleMove x y) ∧ energy g y ≤ energy g x - delta n g / 2 := by
  obtain ⟨ha0, han⟩ := count_bounds_of_not_global g x hx
  exact descent hn hg x ha0 han (osc_of_not_global hn hg x ha0 han hx)

/-- **Theorem 1.2 (1), termination.** There is no infinite descending search. -/
theorem search_terminates [NeZero n] (g : ℕ → ℝ) (f : ℕ → ZMod n → Bool) :
    ¬ ∀ k, Step g (f k) (f (k + 1)) := by
  intro h
  have hanti : StrictAnti (fun k => energy g (f k)) := strictAnti_nat_of_succ_lt (fun k => (h k).2)
  have hinj : Function.Injective f := fun a b hab =>
    hanti.injective (show energy g (f a) = energy g (f b) by rw [hab])
  exact not_injective_infinite_finite f hinj

/-- **Theorem 1.2 (1), end of the search.** Where no step is possible, the configuration is a
global minimizer. -/
theorem search_ends_at_global [NeZero n] (hn : 4 ≤ n) {g : ℕ → ℝ} (hg : H1 n g)
    (x : ZMod n → Bool) (hx : ∀ y, ¬ Step g x y) : IsGlobalMin g x := by
  by_contra hc
  obtain ⟨y, h1, h2⟩ := double_descent hn hg x hc
  have := hg.delta_pos
  exact hx y ⟨h1, by linarith⟩

lemma IsStrictMin.weak [NeZero n] {g : ℕ → ℝ} {x : ZMod n → Bool} (h : IsStrictMin g x) :
    IsWeakMin g x := fun t ht => (h t ht).le

/-- **Theorem 1.2 (2).** From every trap some double move lowers the energy. -/
theorem trap_double_move [NeZero n] (hn : 4 ≤ n) {g : ℕ → ℝ} (hg : H1 n g)
    (x : ZMod n → Bool) (hx : IsTrap g x) :
    ∃ y, IsDoubleMove x y ∧ energy g y < energy g x := by
  obtain ⟨y, h1, h2⟩ := double_descent hn hg x hx.2
  have := hg.delta_pos
  rcases h1 with ⟨t, ht, rfl⟩ | h1
  · have := hx.1 t ht
    linarith
  · exact ⟨y, h1, by linarith⟩

/-- At a trap the second case of the dichotomy holds. -/
theorem trap_pair [NeZero n] (hn : 4 ≤ n) {g : ℕ → ℝ} (hg : H1 n g)
    (x : ZMod n → Bool) (hx : IsTrap g x) :
    ∃ u v, AntipodalPair g x (count x) (disc x) u v (delta n g) := by
  obtain ⟨ha0, han⟩ := count_bounds_of_not_global g x hx.2
  rcases descent_of_osc hn hg x ha0 han (osc_of_not_global hn hg x ha0 han hx.2) with
    ⟨y, ⟨t, ht, rfl⟩, h2⟩ | h
  · have := hx.1 t ht
    have := hg.delta_pos
    linarith
  · exact h

/-- **Theorem 1.2 (3).** On a cycle that carries a trap, `n` is even; the trap has an even
number of points, at least four, and contains two disjoint pairs of antipodal points. -/
theorem trap_structure [NeZero n] (hn : 4 ≤ n) {g : ℕ → ℝ} (hg : H1 n g)
    (x : ZMod n → Bool) (hx : IsTrap g x) :
    Even n ∧ Even (count x) ∧ 4 ≤ count x ∧
      ∃ p q : ZMod n, x p = true ∧ x (p + anti n) = true ∧ x q = true ∧ x (q + anti n) = true ∧
        p ≠ p + anti n ∧ q ≠ q + anti n ∧ p ≠ q ∧ p ≠ q + anti n ∧ p + anti n ≠ q ∧
        p + anti n ≠ q + anti n := by
  obtain ⟨ha0, han⟩ := count_bounds_of_not_global g x hx.2
  obtain ⟨u, v, P⟩ := trap_pair hn hg x hx
  have hev := P.even_n
  have hE := disc_isDisc x
  have eu := anti_max hE ha0 han hn P.max (by rw [P.su]; norm_num)
  have ev := anti_min hE ha0 han hn P.min (by rw [P.sv]; norm_num)
  have hu' : EMax (disc x) (u + anti n) := fun p => by rw [eu]; exact P.max p
  have hv' : EMin (disc x) (v + anti n) := fun p => by rw [ev]; exact P.min p
  have a1 := (pattern_max hE ha0 han P.max).1
  have a1' := (pattern_max hE ha0 han hu').1
  have b1 := (pattern_min hE ha0 han P.min).2
  have b1' := (pattern_min hE ha0 han hv').2
  have e : u + anti n - 1 = u - 1 + anti n := by ring
  rw [e] at a1'
  -- a maximum is never the successor of a minimum
  have key : ∀ s t : ZMod n, EMax (disc x) s → EMin (disc x) t → s - 1 ≠ t := by
    intro s t hs ht hst
    have h1 := hE t
    have h2 : t + 1 = s := by rw [← hst]; ring
    have h3 : disc x s = disc x u := le_antisymm (P.max s) (hs u)
    have h4 : disc x t = disc x v := le_antisymm (ht v) (P.min t)
    rw [h2, h3, h4] at h1
    have h5 := bval_le_one (x t)
    have h6 := P.osc
    have h7 : (0 : ℝ) < count x := by exact_mod_cast ha0
    have h8 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    nlinarith
  have hanti : anti n ≠ 0 := by
    intro h
    have h2 := congrArg ZMod.val h
    unfold anti at h2
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at h2
    omega
  have n1 : u - 1 ≠ u - 1 + anti n := fun h => hanti (by linear_combination -h)
  have n2 : v ≠ v + anti n := fun h => hanti (by linear_combination -h)
  have n3 : u - 1 ≠ v := key _ _ P.max P.min
  have n4 : u - 1 ≠ v + anti n := key _ _ P.max hv'
  have n5 : u - 1 + anti n ≠ v := by rw [← e]; exact key _ _ hu' P.min
  have n6 : u - 1 + anti n ≠ v + anti n := by rw [← e]; exact key _ _ hu' hv'
  refine ⟨hev, P.even_a, ?_, u - 1, v, a1, a1', b1, b1', n1, n2, n3, n4, n5, n6⟩
  have hc : count x = (Finset.univ.filter (fun p : ZMod n => x p = true)).card := by
    unfold count
    rw [Finset.card_filter]
  rw [hc]
  have h4 : ({u - 1, u - 1 + anti n, v, v + anti n} : Finset (ZMod n)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using n2
    · simp [n5, n6]
    · simp [n1, n3, n4]
  rw [← h4]
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hp with rfl | rfl | rfl | rfl <;> assumption

end Optimalite

end Compensation
