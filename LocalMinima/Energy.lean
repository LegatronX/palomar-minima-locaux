module

public import LocalMinima.Prelude
public import LocalMinima.StatementDefinitions

@[expose] public section

/-
  Change of the energy when the bits t-1 and t are exchanged on the cycle ℤ/nℤ.

  * `energy`: energy defined by UNORDERED pairs {i, j}, i ≠ j (canonical representative
    i.val < j.val), with bits in ℝ and the cycle distance `cdist`.
  * `two_mul_energy`: 2 · energy = sum over the ordered pairs off the diagonal.
  * `energyOrd_swap_sub` / `energy_swap_sub_raw`: raw change of the energy, derived from the
    sum over pairs (it is not taken as a definition).
  * `sum_range_pair`, `paired_sum`: pairing j ↔ n-1-j (geometry of the cycle).
  * `summation_by_parts_aux`: summation by parts (an algebraic lemma).
  * `energy_swap_formula`: the cost of a move for all n ≥ 4, without any hypothesis of
    convexity or parity, and even without x(t-1) ≠ x(t) (if the two bits are equal, σ = 0 and
    both sides vanish).
  * The two directions (10→01: σ = 1; 01→10: σ = -1) and the cases n = 4 and n = 5.

  The distance `cdist` is defined as the length of the shorter arc; its equality with
  `SimpleGraph.dist` of `cycleGraph n` is not formalized.
-/

open Finset

noncomputable section

namespace EnergySwap

variable {n : ℕ}

/-! ## Definitions -/

/-- Term of an ordered pair (zero on the diagonal). -/
def pairTerm (g : ℕ → ℝ) (x : ZMod n → Bool) (i j : ZMod n) : ℝ :=
  if i = j then 0 else bval (x i) * bval (x j) * g (cdist i j)

/-- Sum over the ordered pairs off the diagonal; it equals `2 * energy`. -/
def energyOrd [NeZero n] (g : ℕ → ℝ) (x : ZMod n → Bool) : ℝ :=
  ∑ i : ZMod n, ∑ j : ZMod n, pairTerm g x i j

/-- σ = x(t-1) - x(t). -/
def sig (x : ZMod n → Bool) (t : ZMod n) : ℝ := bval (x (t - 1)) - bval (x t)

/-- x(t+j) - x(t-1-j). -/
def cpair (x : ZMod n → Bool) (t : ZMod n) (j : ℕ) : ℝ :=
  bval (x (t + (j : ZMod n))) - bval (x (t - 1 - (j : ZMod n)))

/-- S(h) = σ · Σ_{1 ≤ j < h} (x(t+j) - x(t-1-j)). -/
def partialS (x : ZMod n → Bool) (t : ZMod n) (h : ℕ) : ℝ :=
  sig x t * ∑ j ∈ Ico 1 h, cpair x t j

/-- w(h) = g(h-1) - 2 g(h) + g(h+1) si h < N, et w(N) = g(N-1) - g(N). -/
def weight (g : ℕ → ℝ) (N h : ℕ) : ℝ :=
  if h < N then g (h - 1) - 2 * g h + g (h + 1) else g (N - 1) - g N

/-! ## Elementary lemmas -/

lemma cdist_comm (i j : ZMod n) : cdist i j = cdist j i := by
  unfold cdist
  exact min_comm _ _

lemma swapAt_apply_left (t : ZMod n) (x : ZMod n → Bool) : swapAt t x (t - 1) = x t := by
  show x (Equiv.swap (t - 1) t (t - 1)) = x t
  rw [Equiv.swap_apply_left]

lemma swapAt_apply_right (t : ZMod n) (x : ZMod n → Bool) : swapAt t x t = x (t - 1) := by
  show x (Equiv.swap (t - 1) t t) = x (t - 1)
  rw [Equiv.swap_apply_right]

lemma swapAt_apply_of_ne (t : ZMod n) (x : ZMod n → Bool) (k : ZMod n)
    (h1 : k ≠ t - 1) (h2 : k ≠ t) : swapAt t x k = x k := by
  show x (Equiv.swap (t - 1) t k) = x k
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma pairTerm_comm (g : ℕ → ℝ) (z : ZMod n → Bool) (i j : ZMod n) :
    pairTerm g z i j = pairTerm g z j i := by
  unfold pairTerm
  by_cases h : i = j
  · subst h
    rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), cdist_comm i j]
    ring

lemma min_eq_of {a b c : ℕ} (h1 : a ≤ b → a = c) (h2 : b ≤ a → b = c) : min a b = c := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    exact h1 h
  · rw [min_eq_right h]
    exact h2 h

/-- Si `a + b + 1 = n`, alors `t + a = t - 1 - b` dans `ZMod n`. -/
lemma cast_reflect (t : ZMod n) (a b : ℕ) (h : a + b + 1 = n) :
    t + (a : ZMod n) = t - 1 - (b : ZMod n) := by
  have h' : ((a + b + 1 : ℕ) : ZMod n) = 0 := by
    rw [h]
    exact ZMod.natCast_self n
  push_cast at h'
  linear_combination h'

/-- A vertex `t + k` with `0 < k < n - 1` is different from `t` and from `t - 1`. -/
lemma offset_ne (t : ZMod n) (k : ℕ) (hk0 : 0 < k) (hk : k + 1 < n) :
    t + (k : ZMod n) ≠ t ∧ t + (k : ZMod n) ≠ t - 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : (k : ZMod n) = 0 := by linear_combination h
    have h2 := congrArg ZMod.val h1
    rw [ZMod.val_natCast_of_lt (show k < n by omega), ZMod.val_zero] at h2
    omega
  · have h1 : ((k + 1 : ℕ) : ZMod n) = 0 := by
      push_cast
      linear_combination h
    have h2 := congrArg ZMod.val h1
    rw [ZMod.val_natCast_of_lt hk, ZMod.val_zero] at h2
    omega

/-- Distance between `a` and `a + k` for `0 < k < n`: `min k (n - k)`. -/
lemma cdist_offset [NeZero n] (a : ZMod n) (k : ℕ) (hk0 : 0 < k) (hk : k < n) :
    cdist a (a + (k : ZMod n)) = min k (n - k) := by
  have h1 : a + (k : ZMod n) - a = (k : ZMod n) := by ring
  have h2 : a - (a + (k : ZMod n)) = -(k : ZMod n) := by ring
  have hv : (k : ZMod n).val = k := ZMod.val_natCast_of_lt hk
  have hne : (k : ZMod n) ≠ 0 := by
    intro h
    rw [h, ZMod.val_zero] at hv
    omega
  unfold cdist
  rw [h1, h2, ZMod.neg_val, ite_eq_right hne, hv]

/-! ## Unordered pairs and half the sum over ordered pairs -/

lemma sum_offdiag_eq_two_mul [NeZero n] (f : ZMod n → ZMod n → ℝ)
    (hf : ∀ i j, f j i = f i j) :
    (∑ i : ZMod n, ∑ j : ZMod n, if i = j then 0 else f i j)
      = 2 * ∑ i : ZMod n, ∑ j : ZMod n, if i.val < j.val then f i j else 0 := by
  have hsplit : ∀ i j : ZMod n, (if i = j then 0 else f i j)
      = (if i.val < j.val then f i j else 0) + (if j.val < i.val then f i j else 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp
    · have hv : i.val ≠ j.val := fun h => hij (ZMod.val_injective n h)
      rcases lt_or_gt_of_ne hv with h | h
      · rw [ite_eq_right hij, ite_eq_left h, ite_eq_right (lt_asymm h), add_zero]
      · rw [ite_eq_right hij, ite_eq_right (lt_asymm h), ite_eq_left h, zero_add]
  have hswap : (∑ i : ZMod n, ∑ j : ZMod n, if j.val < i.val then f i j else 0)
      = ∑ i : ZMod n, ∑ j : ZMod n, if i.val < j.val then f i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [hf]
  calc (∑ i : ZMod n, ∑ j : ZMod n, if i = j then 0 else f i j)
      = ∑ i : ZMod n, ∑ j : ZMod n,
          ((if i.val < j.val then f i j else 0) + (if j.val < i.val then f i j else 0)) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hsplit i j))
    _ = (∑ i : ZMod n, ∑ j : ZMod n, if i.val < j.val then f i j else 0)
          + ∑ i : ZMod n, ∑ j : ZMod n, if j.val < i.val then f i j else 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_add_distrib)
    _ = 2 * ∑ i : ZMod n, ∑ j : ZMod n, if i.val < j.val then f i j else 0 := by
        rw [hswap]
        ring

/-- The energy by unordered pairs is half the sum over the ordered pairs. -/
lemma two_mul_energy [NeZero n] (g : ℕ → ℝ) (x : ZMod n → Bool) :
    2 * energy g x = energyOrd g x := by
  unfold energy energyOrd pairTerm
  exact (sum_offdiag_eq_two_mul (fun i j => bval (x i) * bval (x j) * g (cdist i j))
    (fun i j => by
      show bval (x j) * bval (x i) * g (cdist j i) = bval (x i) * bval (x j) * g (cdist i j)
      rw [cdist_comm j i]
      ring)).symm

/-! ## Bijection of the vertices: `i ↦ (i - t).val` -/

lemma sum_zmod_eq_sum_range [NeZero n] (t : ZMod n) (F : ZMod n → ℝ) :
    ∑ i : ZMod n, F i = ∑ m ∈ range n, F (t + (m : ZMod n)) := by
  refine Finset.sum_nbij' (fun i => (i - t).val) (fun m => t + (m : ZMod n)) ?_ ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_range.mpr (ZMod.val_lt _)
  · intro m _
    exact Finset.mem_univ _
  · intro i _
    show t + ((i - t).val : ZMod n) = i
    rw [ZMod.natCast_zmod_val]
    ring
  · intro m hm
    show (t + (m : ZMod n) - t).val = m
    rw [show t + (m : ZMod n) - t = (m : ZMod n) by ring]
    exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hm)
  · intro i _
    show F i = F (t + ((i - t).val : ZMod n))
    rw [ZMod.natCast_zmod_val]
    congr 1
    ring

/-- Splitting a double sum over `range (L+2)`: the vertex 0 (= t), the vertices 1..L (outside
the exchanged edge) and the vertex L+1 (= t-1). -/
lemma double_sum_split (D : ℕ → ℕ → ℝ) (L : ℕ)
    (hmid : ∀ i < L, ∀ j < L, D (i + 1) (j + 1) = 0)
    (h00 : D 0 0 = 0) (h0L : D 0 (L + 1) = 0) (hL0 : D (L + 1) 0 = 0)
    (hLL : D (L + 1) (L + 1) = 0) (hsym : ∀ a b, D a b = D b a) :
    ∑ m ∈ range (L + 1 + 1), ∑ m' ∈ range (L + 1 + 1), D m m'
      = 2 * (∑ i ∈ range L, D 0 (i + 1) + ∑ i ∈ range L, D (L + 1) (i + 1)) := by
  have hsplit : ∀ F : ℕ → ℝ,
      ∑ m ∈ range (L + 1 + 1), F m = F 0 + ∑ i ∈ range L, F (i + 1) + F (L + 1) := by
    intro F
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    ring
  rw [hsplit, hsplit, hsplit]
  have hrow : ∑ i ∈ range L, ∑ m' ∈ range (L + 1 + 1), D (i + 1) m'
      = ∑ i ∈ range L, D 0 (i + 1) + ∑ i ∈ range L, D (L + 1) (i + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i < L := Finset.mem_range.mp hi
    have hz : ∑ j ∈ range L, D (i + 1) (j + 1) = 0 :=
      Finset.sum_eq_zero (fun j hj => hmid i hi' j (Finset.mem_range.mp hj))
    rw [hsplit, hz, hsym (i + 1) 0, hsym (i + 1) (L + 1)]
    ring
  linear_combination hrow + h00 + h0L + hL0 + hLL

/-! ## Raw change, from the energy by pairs -/

lemma energyOrd_swap_sub [NeZero n] (hn : 2 ≤ n) (g : ℕ → ℝ) (x : ZMod n → Bool)
    (t : ZMod n) :
    energyOrd g (swapAt t x) - energyOrd g x
      = 2 * (sig x t * ∑ i ∈ range (n - 2), bval (x (t + ((i + 1 : ℕ) : ZMod n))) *
          (g (cdist t (t + ((i + 1 : ℕ) : ZMod n)))
            - g (cdist (t - 1) (t + ((i + 1 : ℕ) : ZMod n))))) := by
  obtain ⟨L, hL⟩ : ∃ L, n = L + 1 + 1 := ⟨n - 2, by omega⟩
  rw [show n - 2 = L by omega]
  have hV0 : t + ((0 : ℕ) : ZMod n) = t := by
    rw [Nat.cast_zero, add_zero]
  have hVL : t + ((L + 1 : ℕ) : ZMod n) = t - 1 := by
    have h := cast_reflect t (L + 1) 0 (by omega)
    rw [Nat.cast_zero, sub_zero] at h
    exact h
  have hne : t ≠ t - 1 := by
    intro h
    have h1 : ((1 : ℕ) : ZMod n) = 0 := by
      rw [Nat.cast_one]
      linear_combination h
    have h2 := congrArg ZMod.val h1
    rw [ZMod.val_natCast_of_lt (show 1 < n by omega), ZMod.val_zero] at h2
    omega
  have hsub : energyOrd g (swapAt t x) - energyOrd g x
      = ∑ i : ZMod n, ∑ j : ZMod n, (pairTerm g (swapAt t x) i j - pairTerm g x i j) := by
    unfold energyOrd
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => (Finset.sum_sub_distrib _ _).symm)
  have hconv : ∀ F : ZMod n → ZMod n → ℝ, ∑ i : ZMod n, ∑ j : ZMod n, F i j
      = ∑ m ∈ range n, ∑ m' ∈ range n, F (t + (m : ZMod n)) (t + (m' : ZMod n)) := by
    intro F
    rw [sum_zmod_eq_sum_range t]
    exact Finset.sum_congr rfl (fun m _ => sum_zmod_eq_sum_range t _)
  -- the pairs without a vertex of the exchanged edge do not change
  have hmid : ∀ i < L, ∀ j < L,
      pairTerm g (swapAt t x) (t + ((i + 1 : ℕ) : ZMod n)) (t + ((j + 1 : ℕ) : ZMod n))
        - pairTerm g x (t + ((i + 1 : ℕ) : ZMod n)) (t + ((j + 1 : ℕ) : ZMod n)) = 0 := by
    intro i hi j hj
    obtain ⟨hi1, hi2⟩ := offset_ne t (i + 1) (by omega) (by omega)
    obtain ⟨hj1, hj2⟩ := offset_ne t (j + 1) (by omega) (by omega)
    simp only [pairTerm, swapAt_apply_of_ne t x _ hi2 hi1, swapAt_apply_of_ne t x _ hj2 hj1,
      sub_self]
  -- diagonale
  have h00 : pairTerm g (swapAt t x) (t + ((0 : ℕ) : ZMod n)) (t + ((0 : ℕ) : ZMod n))
      - pairTerm g x (t + ((0 : ℕ) : ZMod n)) (t + ((0 : ℕ) : ZMod n)) = 0 := by
    simp [pairTerm]
  have hLL : pairTerm g (swapAt t x) (t + ((L + 1 : ℕ) : ZMod n)) (t + ((L + 1 : ℕ) : ZMod n))
      - pairTerm g x (t + ((L + 1 : ℕ) : ZMod n)) (t + ((L + 1 : ℕ) : ZMod n)) = 0 := by
    simp [pairTerm]
  -- the pair {t-1, t} itself does not change
  have h0L : pairTerm g (swapAt t x) (t + ((0 : ℕ) : ZMod n)) (t + ((L + 1 : ℕ) : ZMod n))
      - pairTerm g x (t + ((0 : ℕ) : ZMod n)) (t + ((L + 1 : ℕ) : ZMod n)) = 0 := by
    rw [hV0, hVL]
    simp only [pairTerm, ite_eq_right hne, swapAt_apply_left, swapAt_apply_right]
    ring
  have hL0 : pairTerm g (swapAt t x) (t + ((L + 1 : ℕ) : ZMod n)) (t + ((0 : ℕ) : ZMod n))
      - pairTerm g x (t + ((L + 1 : ℕ) : ZMod n)) (t + ((0 : ℕ) : ZMod n)) = 0 := by
    rw [hV0, hVL]
    simp only [pairTerm, ite_eq_right (Ne.symm hne), swapAt_apply_left, swapAt_apply_right]
    ring
  have hsym : ∀ a b : ℕ,
      pairTerm g (swapAt t x) (t + (a : ZMod n)) (t + (b : ZMod n))
          - pairTerm g x (t + (a : ZMod n)) (t + (b : ZMod n))
        = pairTerm g (swapAt t x) (t + (b : ZMod n)) (t + (a : ZMod n))
          - pairTerm g x (t + (b : ZMod n)) (t + (a : ZMod n)) := by
    intro a b
    rw [pairTerm_comm g (swapAt t x) (t + (a : ZMod n)) (t + (b : ZMod n)),
      pairTerm_comm g x (t + (a : ZMod n)) (t + (b : ZMod n))]
  have key := double_sum_split
    (fun m m' : ℕ => pairTerm g (swapAt t x) (t + (m : ZMod n)) (t + (m' : ZMod n))
      - pairTerm g x (t + (m : ZMod n)) (t + (m' : ZMod n))) L hmid h00 h0L hL0 hLL hsym
  rw [← hL] at key
  beta_reduce at key
  rw [hsub, hconv, key]
  congr 1
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' : i < L := Finset.mem_range.mp hi
  obtain ⟨hk1, hk2⟩ := offset_ne t (i + 1) (by omega) (by omega)
  rw [hV0, hVL]
  simp only [pairTerm, ite_eq_right (Ne.symm hk1), ite_eq_right (Ne.symm hk2), swapAt_apply_left,
    swapAt_apply_right, swapAt_apply_of_ne t x _ hk2 hk1, sig]
  ring

lemma energy_swap_sub_raw [NeZero n] (hn : 2 ≤ n) (g : ℕ → ℝ) (x : ZMod n → Bool)
    (t : ZMod n) :
    energy g (swapAt t x) - energy g x
      = sig x t * ∑ i ∈ range (n - 2), bval (x (t + ((i + 1 : ℕ) : ZMod n))) *
          (g (min (i + 1) (n - (i + 1))) - g (min (i + 1 + 1) (n - (i + 1 + 1)))) := by
  have h2 := energyOrd_swap_sub hn g x t
  rw [← two_mul_energy g (swapAt t x), ← two_mul_energy g x] at h2
  have hcd : ∀ i ∈ range (n - 2),
      bval (x (t + ((i + 1 : ℕ) : ZMod n))) *
          (g (cdist t (t + ((i + 1 : ℕ) : ZMod n)))
            - g (cdist (t - 1) (t + ((i + 1 : ℕ) : ZMod n))))
        = bval (x (t + ((i + 1 : ℕ) : ZMod n))) *
          (g (min (i + 1) (n - (i + 1))) - g (min (i + 1 + 1) (n - (i + 1 + 1)))) := by
    intro i hi
    have hi' : i < n - 2 := Finset.mem_range.mp hi
    have e1 : cdist t (t + ((i + 1 : ℕ) : ZMod n)) = min (i + 1) (n - (i + 1)) :=
      cdist_offset t (i + 1) (by omega) (by omega)
    have e2 : cdist (t - 1) (t + ((i + 1 : ℕ) : ZMod n))
        = min (i + 1 + 1) (n - (i + 1 + 1)) := by
      have e : t + ((i + 1 : ℕ) : ZMod n) = (t - 1) + ((i + 1 + 1 : ℕ) : ZMod n) := by
        push_cast
        ring
      rw [e]
      exact cdist_offset (t - 1) (i + 1 + 1) (by omega) (by omega)
    rw [e1, e2]
  rw [Finset.sum_congr rfl hcd] at h2
  linear_combination h2 / 2

/-! ## Appariement j ↔ n - 1 - j -/

/-- Pairing of the terms `i` and `L - 1 - i` (with a central term if `L` is odd). -/
lemma sum_range_pair (f : ℕ → ℝ) (L : ℕ) :
    ∑ i ∈ range L, f i
      = ∑ i ∈ range (L / 2), (f i + f (L - 1 - i)) + (if L % 2 = 1 then f (L / 2) else 0) := by
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' L
  · subst hk
    have h1 : 2 * k / 2 = k := by omega
    have h2 : ¬ (2 * k % 2 = 1) := by omega
    rw [h1, ite_eq_right h2, add_zero, Finset.sum_add_distrib, two_mul, Finset.sum_range_add]
    congr 1
    calc ∑ x ∈ range k, f (k + x)
        = ∑ j ∈ range k, f (k + (k - 1 - j)) :=
          (Finset.sum_range_reflect (fun x => f (k + x)) k).symm
      _ = ∑ i ∈ range k, f (k + k - 1 - i) := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          have hi' := Finset.mem_range.mp hi
          congr 1
          omega
  · subst hk
    have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : (2 * k + 1) % 2 = 1 := by omega
    have e : ∑ i ∈ range (2 * k + 1), f i = ∑ i ∈ range (k + (k + 1)), f i := by
      rw [show 2 * k + 1 = k + (k + 1) by ring]
    have hrefl : ∑ x ∈ range k, f (k + (x + 1)) = ∑ i ∈ range k, f (2 * k + 1 - 1 - i) := by
      calc ∑ x ∈ range k, f (k + (x + 1))
          = ∑ j ∈ range k, f (k + (k - 1 - j + 1)) :=
            (Finset.sum_range_reflect (fun x => f (k + (x + 1))) k).symm
        _ = ∑ i ∈ range k, f (2 * k + 1 - 1 - i) := by
            refine Finset.sum_congr rfl (fun i hi => ?_)
            have hi' := Finset.mem_range.mp hi
            congr 1
            omega
    rw [h1, ite_eq_left h2, Finset.sum_add_distrib, e, Finset.sum_range_add, Finset.sum_range_succ',
      hrefl, add_zero]
    ring

/-- Geometry: the raw sum becomes a paired sum over `1 ≤ j < N`.
For odd `n`, the vertex `t + N = t - 1 - N` is equidistant and contributes zero. -/
lemma paired_sum [NeZero n] (hn : 4 ≤ n) (g : ℕ → ℝ) (x : ZMod n → Bool) (t : ZMod n) :
    ∑ i ∈ range (n - 2), bval (x (t + ((i + 1 : ℕ) : ZMod n))) *
        (g (min (i + 1) (n - (i + 1))) - g (min (i + 1 + 1) (n - (i + 1 + 1))))
      = ∑ j ∈ Ico 1 (n / 2), cpair x t j * (g j - g (j + 1)) := by
  have hdiv : (n - 2) / 2 = n / 2 - 1 := by omega
  rw [sum_range_pair, Finset.sum_Ico_eq_sum_range, hdiv]
  have key : ∀ A B M : ℝ, A = B → M = 0 → A + M = B := by
    intro A B M h1 h2
    rw [h1, h2, add_zero]
  refine key _ _ _ ?_ ?_
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i < n / 2 - 1 := Finset.mem_range.mp hi
    have e1 : min (i + 1) (n - (i + 1)) = i + 1 :=
      min_eq_of (fun _ => by omega) (fun _ => by omega)
    have e2 : min (i + 1 + 1) (n - (i + 1 + 1)) = i + 1 + 1 :=
      min_eq_of (fun _ => by omega) (fun _ => by omega)
    have e3 : min (n - 2 - 1 - i + 1) (n - (n - 2 - 1 - i + 1)) = i + 1 + 1 :=
      min_eq_of (fun _ => by omega) (fun _ => by omega)
    have e4 : min (n - 2 - 1 - i + 1 + 1) (n - (n - 2 - 1 - i + 1 + 1)) = i + 1 :=
      min_eq_of (fun _ => by omega) (fun _ => by omega)
    have e5 : t + ((n - 2 - 1 - i + 1 : ℕ) : ZMod n) = t - 1 - ((i + 1 : ℕ) : ZMod n) :=
      cast_reflect t _ _ (by omega)
    have e6 : 1 + i = i + 1 := by omega
    rw [e1, e2, e3, e4, e5, e6]
    unfold cpair
    ring
  · by_cases hodd : (n - 2) % 2 = 1
    · have f1 : min (n / 2 - 1 + 1) (n - (n / 2 - 1 + 1)) = n / 2 :=
        min_eq_of (fun _ => by omega) (fun _ => by omega)
      have f2 : min (n / 2 - 1 + 1 + 1) (n - (n / 2 - 1 + 1 + 1)) = n / 2 :=
        min_eq_of (fun _ => by omega) (fun _ => by omega)
      rw [ite_eq_left hodd, f1, f2, sub_self, mul_zero]
    · rw [ite_eq_right hodd]

/-! ## Summation by parts (an algebraic lemma) -/

lemma summation_by_parts_aux (c g : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ j ∈ Ico 1 N, c j * (g j - g (j + 1))
      = (∑ j ∈ Ico 1 N, c j) * (g (N - 1) - g N)
        + ∑ h ∈ Ico 1 N, (∑ j ∈ Ico 1 h, c j) * (g (h - 1) - 2 * g h + g (h + 1)) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ico_succ_top hN, ih, Finset.sum_Ico_succ_top hN,
      Finset.sum_Ico_succ_top hN, Nat.add_sub_cancel]
    ring

/-! ## Main theorem -/

/-- **The cost of a move.** For `n ≥ 4`, `N = ⌊n/2⌋`, every `g : ℕ → ℝ`, every configuration `x`
and every `t`, when the bits `t - 1` and `t` are exchanged:
`E(after) - E(before) = Σ_{h=2}^{N} w(h) S(h)`.
There is no hypothesis of convexity or parity, and `x (t-1) ≠ x t` is not needed (if the bits
are equal, σ = 0 and both sides vanish). -/
theorem energy_swap_formula [NeZero n] (hn : 4 ≤ n) (g : ℕ → ℝ) (x : ZMod n → Bool)
    (t : ZMod n) :
    energy g (swapAt t x) - energy g x
      = ∑ h ∈ Icc 2 (n / 2), weight g (n / 2) h * partialS x t h := by
  rw [energy_swap_sub_raw (by omega) g x t, paired_sum hn g x t, Finset.mul_sum]
  have h1 : ∀ j ∈ Ico 1 (n / 2), sig x t * (cpair x t j * (g j - g (j + 1)))
      = sig x t * cpair x t j * (g j - g (j + 1)) := fun j _ => by ring
  rw [Finset.sum_congr rfl h1, summation_by_parts_aux _ g (n / 2) (by omega)]
  have hS : ∀ h : ℕ, ∑ j ∈ Ico 1 h, sig x t * cpair x t j = partialS x t h := by
    intro h
    unfold partialS
    rw [Finset.mul_sum]
  simp only [hS]
  have hIcc : Icc 2 (n / 2) = Ico 2 (n / 2 + 1) := by
    ext h
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hbot : ∀ F : ℕ → ℝ, ∑ h ∈ Ico 1 (n / 2), F h = F 1 + ∑ h ∈ Ico 2 (n / 2), F h :=
    fun F => Finset.sum_eq_sum_Ico_succ_bot (by omega) F
  have hS1 : partialS x t 1 = 0 := by
    simp [partialS]
  have hw : ∀ h ∈ Ico 2 (n / 2), weight g (n / 2) h * partialS x t h
      = partialS x t h * (g (h - 1) - 2 * g h + g (h + 1)) := by
    intro h hh
    rw [weight, ite_eq_left (Finset.mem_Ico.mp hh).2]
    ring
  rw [hIcc, Finset.sum_Ico_succ_top (by omega : 2 ≤ n / 2), Finset.sum_congr rfl hw, hbot, hS1,
    weight, ite_eq_right (lt_irrefl _)]
  ring

/-! ## The two directions of the exchange -/

lemma sig_of_10 (x : ZMod n → Bool) (t : ZMod n) (h1 : x (t - 1) = true) (h0 : x t = false) :
    sig x t = 1 := by
  simp [sig, bval, h1, h0]

lemma sig_of_01 (x : ZMod n → Bool) (t : ZMod n) (h1 : x (t - 1) = false) (h0 : x t = true) :
    sig x t = -1 := by
  simp [sig, bval, h1, h0]

lemma sig_cases (x : ZMod n → Bool) (t : ZMod n) (h : x (t - 1) ≠ x t) :
    sig x t = 1 ∨ sig x t = -1 := by
  cases hA : x (t - 1) <;> cases hB : x t
  · exact absurd (hA.trans hB.symm) h
  · right
    simp [sig, bval, hA, hB]
  · left
    simp [sig, bval, hA, hB]
  · exact absurd (hA.trans hB.symm) h

/-- Sens 10 → 01 (σ = 1). -/
theorem energy_swap_10_01 [NeZero n] (hn : 4 ≤ n) (g : ℕ → ℝ) (x : ZMod n → Bool)
    (t : ZMod n) (h1 : x (t - 1) = true) (h0 : x t = false) :
    energy g (swapAt t x) - energy g x
      = ∑ h ∈ Icc 2 (n / 2), weight g (n / 2) h * ∑ j ∈ Ico 1 h, cpair x t j := by
  rw [energy_swap_formula hn]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [partialS, sig_of_10 x t h1 h0, one_mul]

/-- Sens 01 → 10 (σ = -1). -/
theorem energy_swap_01_10 [NeZero n] (hn : 4 ≤ n) (g : ℕ → ℝ) (x : ZMod n → Bool)
    (t : ZMod n) (h1 : x (t - 1) = false) (h0 : x t = true) :
    energy g (swapAt t x) - energy g x
      = -∑ h ∈ Icc 2 (n / 2), weight g (n / 2) h * ∑ j ∈ Ico 1 h, cpair x t j := by
  rw [energy_swap_formula hn, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [partialS, sig_of_01 x t h1 h0]
  ring

/-! ## Cas n = 4 et n = 5 (N = 2 : un seul terme, w(2) = g 1 - g 2) -/

theorem energy_swap_n4 (g : ℕ → ℝ) (x : ZMod 4 → Bool) (t : ZMod 4) :
    energy g (swapAt t x) - energy g x = (g 1 - g 2) * (sig x t * cpair x t 1) := by
  rw [energy_swap_formula (by norm_num) g x t]
  have hI : Icc 2 (4 / 2) = ({2} : Finset ℕ) := by
    ext h
    simp only [Finset.mem_Icc, Finset.mem_singleton]
    omega
  have hJ : Ico 1 2 = ({1} : Finset ℕ) := by
    ext h
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  rw [hI, Finset.sum_singleton, weight, partialS, hJ, Finset.sum_singleton]
  norm_num

theorem energy_swap_n5 (g : ℕ → ℝ) (x : ZMod 5 → Bool) (t : ZMod 5) :
    energy g (swapAt t x) - energy g x = (g 1 - g 2) * (sig x t * cpair x t 1) := by
  rw [energy_swap_formula (by norm_num) g x t]
  have hI : Icc 2 (5 / 2) = ({2} : Finset ℕ) := by
    ext h
    simp only [Finset.mem_Icc, Finset.mem_singleton]
    omega
  have hJ : Ico 1 2 = ({1} : Finset ℕ) := by
    ext h
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  rw [hI, Finset.sum_singleton, weight, partialS, hJ, Finset.sum_singleton]
  norm_num

end EnergySwap

/-! ## Axiomes (attendu : propext, Classical.choice, Quot.sound) -/
