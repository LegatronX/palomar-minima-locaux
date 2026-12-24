module

public import Mathlib.Data.Finset.Sort
public import LocalMinima.Global

@[expose] public section

/-!
# Block moves (Proposition 6.1 of the article)

If the kernel is convex up to the distance `n / 2`, every configuration that is not a global
minimizer is improved by moving a nonempty proper subset of its points one step forward at once.

The points are represented by integers `z i` (`Valid`): the order of the indices is the order of
the points on one turn of the cycle. The energy becomes a sum of `phi` over differences of
positions, and `phi` is convex on `[1, n - 1]` (`phi_exchange`). The proof compares the
configuration with a closest global minimizer that lies ahead of it.
-/

open Finset

noncomputable section

namespace LocalMinima

open Compensation EnergySwap Optimalite

variable {n : ℕ}

/-! ## The convex function of the forward distance -/

/-- Kernel as a function of the forward distance `h`, `1 ≤ h ≤ n - 1`. -/
def phi (n : ℕ) (g : ℕ → ℝ) (h : ℕ) : ℝ := g (min h (n - h))

lemma phi_convex {g : ℕ → ℝ} (hc : ∀ k, 2 ≤ k → k < n / 2 → 0 ≤ curv g k)
    (hD : g (n / 2) ≤ g (n / 2 - 1)) (h : ℕ) (h2 : 1 ≤ h) (hn : h + 3 ≤ n) :
    phi n g (h + 1) - phi n g h ≤ phi n g (h + 2) - phi n g (h + 1) := by
  unfold phi
  rcases lt_trichotomy (2 * (h + 1) + 1) n with hlt | heq | hgt
  · by_cases hN : h + 1 < n / 2
    · have := hc (h + 1) (by omega) hN
      unfold curv at this
      rw [min_eq_left (by omega), min_eq_left (by omega), min_eq_left (by omega)]
      simp only [Nat.add_sub_cancel] at this
      have e : h + 1 + 1 = h + 2 := rfl
      rw [e] at this
      linarith
    · have e : n / 2 = h + 1 := by omega
      omega
  · have e : n / 2 = h + 1 := by omega
    rw [e, Nat.add_sub_cancel] at hD
    rw [min_eq_left (by omega), min_eq_left (by omega), min_eq_right (by omega),
      show n - (h + 2) = h + 1 by omega]
    linarith
  · by_cases hev : 2 * (h + 1) = n
    · have e : n / 2 = h + 1 := by omega
      rw [e, Nat.add_sub_cancel] at hD
      rw [min_eq_left (by omega), min_eq_left (by omega), min_eq_right (by omega),
        show n - (h + 2) = h by omega]
      linarith
    · by_cases hod : 2 * (h + 1) = n + 1
      · have e : n / 2 = h := by omega
        rw [e] at hD
        rw [min_eq_left (by omega : h ≤ n - h), min_eq_right (by omega), min_eq_right (by omega),
          show n - (h + 1) = h by omega, show n - (h + 2) = h - 1 by omega]
        linarith
      · have := hc (n - (h + 1)) (by omega) (by omega)
        unfold curv at this
        rw [min_eq_right (by omega), min_eq_right (by omega), min_eq_right (by omega)]
        rw [show n - (h + 1) - 1 = n - (h + 2) by omega,
          show n - (h + 1) + 1 = n - h by omega] at this
        linarith

lemma phi_slope {g : ℕ → ℝ} (hc : ∀ k, 2 ≤ k → k < n / 2 → 0 ≤ curv g k)
    (hD : g (n / 2) ≤ g (n / 2 - 1)) (h : ℕ) (h2 : 1 ≤ h) (j : ℕ) (hn : h + j + 2 ≤ n) :
    phi n g (h + 1) - phi n g h ≤ phi n g (h + j + 1) - phi n g (h + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := phi_convex hc hD (h + j) (by omega) (by omega)
    have h1 := ih (by omega)
    have e1 : h + (j + 1) = h + j + 1 := rfl
    have e2 : h + (j + 1) + 1 = h + j + 2 := rfl
    rw [e2, e1]
    linarith

/-- Moving two integers of `[1, n - 1]` one step towards each other does not raise the sum. -/
lemma phi_exchange {g : ℕ → ℝ} (hc : ∀ k, 2 ≤ k → k < n / 2 → 0 ≤ curv g k)
    (hD : g (n / 2) ≤ g (n / 2 - 1)) (u w : ℕ) (hu : 1 ≤ u) (huw : u < w) (hw : w + 1 ≤ n) :
    phi n g (u + 1) + phi n g (w - 1) ≤ phi n g u + phi n g w := by
  obtain ⟨j, rfl⟩ : ∃ j, w = u + j + 1 := ⟨w - u - 1, by omega⟩
  have := phi_slope hc hD u hu j (by omega)
  rw [Nat.add_sub_cancel]
  linarith

/-! ## Positions -/

variable {a : ℕ}

/-- Integers that represent `a` points in their order on one turn of the cycle. -/
def Valid (n : ℕ) (z : Fin a → ℤ) : Prop :=
  ∀ i j : Fin a, i < j → 1 ≤ z j - z i ∧ z j - z i + 1 ≤ n

/-- Configuration represented by `z`. -/
def conf (n : ℕ) (z : Fin a → ℤ) (p : ZMod n) : Bool :=
  decide (∃ i, ((z i : ℤ) : ZMod n) = p)

lemma conf_iff (z : Fin a → ℤ) (p : ZMod n) :
    conf n z p = true ↔ ∃ i, ((z i : ℤ) : ZMod n) = p := by
  unfold conf
  exact decide_eq_true_iff

lemma Valid.injective {z : Fin a → ℤ} (hz : Valid n z) :
    Function.Injective fun i => ((z i : ℤ) : ZMod n) := by
  have key : ∀ i j : Fin a, i < j → ((z i : ℤ) : ZMod n) ≠ ((z j : ℤ) : ZMod n) := by
    intro i j hij h
    have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
    have h2 := hz i j hij
    have := Int.le_of_dvd (by omega) h1
    omega
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (key i j hij)
  · exact hij
  · exact absurd h.symm (key j i hij)

lemma sum_conf [NeZero n] {z : Fin a → ℤ} (hz : Valid n z) (f : ZMod n → ℝ) :
    ∑ p, bval (conf n z p) * f p = ∑ i, f ((z i : ℤ) : ZMod n) := by
  classical
  rw [← Finset.sum_image (s := univ) (g := fun i => ((z i : ℤ) : ZMod n)) (f := f)
    (fun i _ j _ h => hz.injective h)]
  rw [← Finset.sum_subset (Finset.subset_univ (univ.image fun i => ((z i : ℤ) : ZMod n)))]
  · refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hp
    have : conf n z p = true := (conf_iff z p).mpr ⟨i, hi⟩
    simp [bval, this]
  · intro p _ hp
    have : ¬ conf n z p = true := fun h => by
      obtain ⟨i, hi⟩ := (conf_iff z p).mp h
      exact hp (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
    simp [bval, this]

lemma count_conf [NeZero n] {z : Fin a → ℤ} (hz : Valid n z) : count (conf n z) = a := by
  have h := sum_conf hz fun _ => 1
  have h2 : ((count (conf n z) : ℕ) : ℝ) = (a : ℝ) := by
    unfold count
    push_cast
    simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    rw [← h]
    exact Finset.sum_congr rfl fun p _ => by unfold bval; rfl
  exact_mod_cast h2

/-- Energy term of two positions. -/
def posTerm (n : ℕ) (g : ℕ → ℝ) (z : Fin a → ℤ) (i j : Fin a) : ℝ :=
  if i = j then 0 else phi n g (z j - z i).natAbs

lemma cdist_pos [NeZero n] (g : ℕ → ℝ) {z : Fin a → ℤ} (hz : Valid n z) {i j : Fin a}
    (hij : i < j) :
    g (cdist ((z i : ℤ) : ZMod n) ((z j : ℤ) : ZMod n)) = phi n g (z j - z i).natAbs := by
  obtain ⟨h1, h2⟩ := hz i j hij
  obtain ⟨k, hk⟩ : ∃ k : ℕ, z j - z i = k := ⟨(z j - z i).toNat, by omega⟩
  have e : ((z j : ℤ) : ZMod n) = ((z i : ℤ) : ZMod n) + (k : ZMod n) := by
    rw [show z j = z i + k by omega]
    push_cast
    rfl
  rw [e, cdist_offset _ k (by omega) (by omega), hk, Int.natAbs_natCast]
  rfl

lemma energy_conf [NeZero n] (g : ℕ → ℝ) {z : Fin a → ℤ} (hz : Valid n z) :
    2 * energy g (conf n z) = ∑ i, ∑ j, posTerm n g z i j := by
  rw [two_mul_energy]
  unfold energyOrd
  have h1 : ∀ p q : ZMod n, pairTerm g (conf n z) p q =
      bval (conf n z p) * (bval (conf n z q) * (if p = q then 0 else g (cdist p q))) := by
    intro p q
    unfold pairTerm
    split_ifs <;> ring
  simp_rw [h1, ← Finset.mul_sum]
  rw [sum_conf hz fun p => ∑ q, bval (conf n z q) * (if p = q then 0 else g (cdist p q))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_conf hz fun q => if ((z i : ℤ) : ZMod n) = q then 0
    else g (cdist ((z i : ℤ) : ZMod n) q)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold posTerm
  rcases lt_trichotomy i j with hij | hij | hij
  · rw [ite_eq_right (hz.injective.ne hij.ne), ite_eq_right hij.ne, cdist_pos g hz hij]
  · rw [hij]
    simp
  · rw [ite_eq_right (hz.injective.ne hij.ne'), ite_eq_right hij.ne', cdist_comm, cdist_pos g hz hij,
      ← Int.natAbs_neg, neg_sub]

/-- Every configuration has positions in `[0, n - 1]`. -/
lemma exists_positions [NeZero n] (x : ZMod n → Bool) (h : count x = a) :
    ∃ z : Fin a → ℤ, Valid n z ∧ conf n z = x ∧ ∀ i, 0 ≤ z i ∧ z i < n := by
  classical
  set s : Finset ℕ := (univ.filter fun p : ZMod n => x p = true).image ZMod.val with hs
  have hcard : s.card = a := by
    rw [hs, Finset.card_image_of_injective _ (ZMod.val_injective n), Finset.card_filter, ← h]
    rfl
  have hmem : ∀ i, s.orderEmbOfFin hcard i ∈ s := fun i => Finset.orderEmbOfFin_mem s hcard i
  have hlt : ∀ i, s.orderEmbOfFin hcard i < n := by
    intro i
    obtain ⟨p, -, hp⟩ := Finset.mem_image.mp (hmem i)
    rw [← hp]
    exact ZMod.val_lt p
  refine ⟨fun i => (s.orderEmbOfFin hcard i : ℕ), ?_, ?_, ?_⟩
  · intro i j hij
    have h1 : s.orderEmbOfFin hcard i < s.orderEmbOfFin hcard j :=
      (s.orderEmbOfFin hcard).strictMono hij
    have h2 := hlt j
    show 1 ≤ ((s.orderEmbOfFin hcard j : ℕ) : ℤ) - ((s.orderEmbOfFin hcard i : ℕ) : ℤ) ∧
      ((s.orderEmbOfFin hcard j : ℕ) : ℤ) - ((s.orderEmbOfFin hcard i : ℕ) : ℤ) + 1 ≤ n
    constructor <;> omega
  · funext p
    rw [Bool.eq_iff_iff, conf_iff]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨q, hq, hqi⟩ := Finset.mem_image.mp (hmem i)
      have : q = p := by
        rw [← hi, ← hqi]
        simp
      rw [← this]
      exact (Finset.mem_filter.mp hq).2
    · intro hp
      have hps : p.val ∈ s := Finset.mem_image.mpr ⟨p, by simp [hp], rfl⟩
      have : p.val ∈ Set.range (s.orderEmbOfFin hcard) := by
        rw [Finset.range_orderEmbOfFin]
        exact hps
      obtain ⟨i, hi⟩ := this
      refine ⟨i, ?_⟩
      show (((s.orderEmbOfFin hcard i : ℕ) : ℤ) : ZMod n) = p
      rw [hi]
      simp
  · intro i
    have := hlt i
    show 0 ≤ ((s.orderEmbOfFin hcard i : ℕ) : ℤ) ∧ ((s.orderEmbOfFin hcard i : ℕ) : ℤ) < n
    constructor <;> omega

/-! ## The exchange -/

/-- The four differences after the exchange, for `i < j`. -/
lemma exchange_pair {g : ℕ → ℝ} (hc : ∀ k, 2 ≤ k → k < n / 2 → 0 ≤ curv g k)
    (hD : g (n / 2) ≤ g (n / 2 - 1)) {z w : Fin a → ℤ} (hz : Valid n z) (hw : Valid n w)
    {M : ℤ} (hM : ∀ i, w i - z i ≤ M) {i j : Fin a} (hij : i < j) :
    phi n g ((z j + if w j - z j = M then 1 else 0) -
        (z i + if w i - z i = M then 1 else 0)).natAbs +
      phi n g ((w j - if w j - z j = M then 1 else 0) -
        (w i - if w i - z i = M then 1 else 0)).natAbs ≤
      phi n g (z j - z i).natAbs + phi n g (w j - w i).natAbs := by
  obtain ⟨h1, h2⟩ := hz i j hij
  obtain ⟨h3, h4⟩ := hw i j hij
  have h5 := hM i
  have h6 := hM j
  by_cases hj : w j - z j = M <;> by_cases hi : w i - z i = M
  · simp only [hj, hi, if_true]
    rw [show z j + 1 - (z i + 1) = z j - z i by ring, show w j - 1 - (w i - 1) = w j - w i by ring]
  · simp only [hj, hi, if_true, if_false]
    have := phi_exchange hc hD (z j - z i).natAbs (w j - w i).natAbs (by omega) (by omega)
      (by omega)
    rw [show (z j + 1 - (z i + 0)).natAbs = (z j - z i).natAbs + 1 by omega,
      show (w j - 1 - (w i - 0)).natAbs = (w j - w i).natAbs - 1 by omega]
    exact this
  · simp only [hj, hi, if_true, if_false]
    have := phi_exchange hc hD (w j - w i).natAbs (z j - z i).natAbs (by omega) (by omega)
      (by omega)
    rw [show (z j + 0 - (z i + 1)).natAbs = (z j - z i).natAbs - 1 by omega,
      show (w j - 0 - (w i - 1)).natAbs = (w j - w i).natAbs + 1 by omega]
    linarith
  · simp only [hj, hi, if_false]
    simp

lemma posTerm_comm (g : ℕ → ℝ) (z : Fin a → ℤ) (i j : Fin a) :
    posTerm n g z i j = posTerm n g z j i := by
  unfold posTerm
  by_cases h : i = j
  · rw [h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), ← Int.natAbs_neg, neg_sub]

/-- **Proposition 6.1.** For a kernel that is convex up to the distance `n / 2`, every
configuration that is not a global minimizer has a block move that lowers the energy. -/
theorem block_descent [NeZero n] {g : ℕ → ℝ} (hc : ∀ k, 2 ≤ k → k < n / 2 → 0 ≤ curv g k)
    (hD : g (n / 2) ≤ g (n / 2 - 1)) (x : ZMod n → Bool) (hx : ¬ IsGlobalMin g x) :
    ∃ y, IsBlockMove x y ∧ energy g y < energy g x := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, count x = a := ⟨_, rfl⟩
  have ha0 : 0 < a := ha ▸ (count_bounds_of_not_global g x hx).1
  obtain ⟨z, hz, hzx, hzr⟩ := exists_positions x ha
  -- a closest global minimizer ahead of `z`
  have hex : ∃ k : ℕ, ∃ w : Fin a → ℤ, Valid n w ∧ IsGlobalMin g (conf n w) ∧
      (∀ i, z i ≤ w i) ∧ ∑ i, (w i - z i).toNat = k := by
    obtain ⟨b, hb, hbg⟩ := exists_global_min g x
    obtain ⟨w, hw, hwb, hwr⟩ := exists_positions b (hb.trans ha)
    refine ⟨_, fun i => w i + n, ?_, ?_, ?_, rfl⟩
    · intro i j hij
      have := hw i j hij
      show 1 ≤ w j + n - (w i + n) ∧ w j + n - (w i + n) + 1 ≤ n
      constructor <;> omega
    · have : conf n (fun i => w i + n) = conf n w := by
        funext p
        rw [Bool.eq_iff_iff, conf_iff, conf_iff]
        simp
      rw [this, hwb]
      exact hbg
    · intro i
      have h1 := hzr i
      have h2 := hwr i
      show z i ≤ w i + n
      omega
  obtain ⟨w, hw, hwg, hzw, hwk⟩ := Nat.find_spec hex
  have hmin := fun m (hm : m < Nat.find hex) => Nat.find_min hex hm
  haveI : Nonempty (Fin a) := ⟨⟨0, ha0⟩⟩
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image univ (fun i => w i - z i) Finset.univ_nonempty
  obtain ⟨M, hMm⟩ : ∃ M, w m - z m = M := ⟨_, rfl⟩
  have hM : ∀ i, w i - z i ≤ M := fun i => hMm ▸ hm i (Finset.mem_univ i)
  have hM0 : 1 ≤ M := by
    by_contra h
    apply hx
    have : z = w := by
      funext i
      have h1 := hM i
      have h2 := hzw i
      omega
    rw [← hzx, this]
    exact hwg
  set z' : Fin a → ℤ := fun i => z i + if w i - z i = M then 1 else 0 with hz'
  set w' : Fin a → ℤ := fun i => w i - if w i - z i = M then 1 else 0 with hw'
  have hz'v : Valid n z' := by
    intro i j hij
    have h1 := hz i j hij
    have h2 := hw i j hij
    have h3 := hM i
    have h4 := hM j
    simp only [hz']
    split_ifs <;> constructor <;> omega
  have hw'v : Valid n w' := by
    intro i j hij
    have h1 := hz i j hij
    have h2 := hw i j hij
    have h3 := hM i
    have h4 := hM j
    simp only [hw']
    split_ifs <;> constructor <;> omega
  -- the exchange inequality
  have hsum : energy g (conf n z') + energy g (conf n w') ≤
      energy g (conf n z) + energy g (conf n w) := by
    have e1 := energy_conf g hz'v
    have e2 := energy_conf g hw'v
    have e3 := energy_conf g hz
    have e4 := energy_conf g hw
    have : ∑ i, ∑ j, posTerm n g z' i j + ∑ i, ∑ j, posTerm n g w' i j ≤
        ∑ i, ∑ j, posTerm n g z i j + ∑ i, ∑ j, posTerm n g w i j := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rcases lt_trichotomy i j with hij | hij | hij
      · unfold posTerm
        simp only [ite_eq_right hij.ne]
        exact exchange_pair hc hD hz hw hM hij
      · unfold posTerm
        simp [hij]
      · rw [posTerm_comm g z', posTerm_comm g w', posTerm_comm g z, posTerm_comm g w]
        unfold posTerm
        simp only [ite_eq_right hij.ne]
        exact exchange_pair hc hD hz hw hM hij
    linarith
  -- `w'` is not a global minimizer
  have hw'g : ¬ IsGlobalMin g (conf n w') := by
    intro hglob
    refine hmin (∑ i, (w' i - z i).toNat) ?_ ⟨w', hw'v, hglob, ?_, rfl⟩
    · rw [← hwk]
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨m, Finset.mem_univ m, ?_⟩
      · simp only [hw']
        split_ifs <;> omega
      · simp only [hw', hMm, if_true]
        omega
    · intro i
      have h1 := hzw i
      simp only [hw']
      split_ifs <;> omega
  have hcw : count (conf n w') = count (conf n w) := by rw [count_conf hw'v, count_conf hw]
  have hlt : energy g (conf n w) < energy g (conf n w') := by
    by_contra h
    push Not at h
    exact hw'g fun y hy => h.trans (hwg y (hy.trans hcw))
  have hE : energy g (conf n z') < energy g x := by
    rw [← hzx]
    linarith
  -- the set `S`
  refine ⟨conf n z', ⟨(univ.filter fun i => w i - z i = M).image fun i => ((z i : ℤ) : ZMod n),
    ?_, ?_, ?_, ?_, ?_⟩, hE⟩
  · exact ⟨_, Finset.mem_image.mpr ⟨m, by simp [hMm], rfl⟩⟩
  · intro p hp
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hp
    rw [← hzx]
    exact (conf_iff z p).mpr ⟨i, hi⟩
  · by_contra hall
    push Not at hall
    have hS : ∀ i, w i - z i = M := by
      intro i
      have h1 := hall ((z i : ℤ) : ZMod n) (by rw [← hzx]; exact (conf_iff z _).mpr ⟨i, rfl⟩)
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp h1
      rw [← hz.injective hji]
      exact (Finset.mem_filter.mp hj).2
    have e1 := energy_conf g hz'v
    have e2 := energy_conf g hz
    have : ∑ i, ∑ j, posTerm n g z' i j = ∑ i, ∑ j, posTerm n g z i j := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      unfold posTerm
      simp only [hz', hS, if_true]
      rw [show z j + 1 - (z i + 1) = z j - z i by ring]
    rw [← hzx] at hE
    linarith
  · intro q
    rw [conf_iff, ← hzx, conf_iff]
    constructor
    · rintro ⟨i, hi⟩
      by_cases hiS : w i - z i = M
      · right
        refine Finset.mem_image.mpr ⟨i, by simp [hiS], ?_⟩
        rw [← hi]
        simp [hz', hiS]
      · left
        have hi' : ((z i : ℤ) : ZMod n) = q := by
          rw [← hi]
          simp [hz', hiS]
        refine ⟨⟨i, hi'⟩, fun hq => ?_⟩
        obtain ⟨j, hj, hjq⟩ := Finset.mem_image.mp hq
        have : j = i := hz.injective (hjq.trans hi'.symm)
        exact hiS (this ▸ (Finset.mem_filter.mp hj).2)
    · rintro (⟨⟨i, hi⟩, hq⟩ | hq)
      · refine ⟨i, ?_⟩
        have hiS : ¬ w i - z i = M := fun h =>
          hq (Finset.mem_image.mpr ⟨i, by simp [h], hi⟩)
        rw [← hi]
        simp [hz', hiS]
      · obtain ⟨i, hiS, hi⟩ := Finset.mem_image.mp hq
        have hiS' : w i - z i = M := (Finset.mem_filter.mp hiS).2
        refine ⟨i, ?_⟩
        simp only [hz', hiS', if_true]
        push_cast
        rw [hi]
        ring
  · rw [count_conf hz'v, ha]

end LocalMinima
