module

public import LocalMinima.Threshold
public import LocalMinima.SignRotate

@[expose] public section

/-!
# Cycles of length `n ≡ 2 (mod 4)`, `n < 210` (Theorem 1.5 (2), second case)

At a local minimizer of oscillation one, the extrema form a cyclic sign sequence of odd length
`J`. The sign lemma gives an extremum of the rarer type whose move bounds `D` from below.
-/

open Finset

noncomputable section

namespace Compensation

open EnergySwap Optimalite Sign

variable {n a m J b : ℕ} {x : ZMod n → Bool} {E : ZMod n → ℝ} {u : ZMod n} {g : ℕ → ℝ}

/-- Two summations by parts. -/
lemma two_abel (v w G H : ℕ → ℝ) (b : ℕ) (hG0 : G 0 = 0) (hH0 : H 0 = 0)
    (hG : ∀ k, G (k + 1) = G k + w (k + 1)) (hH : ∀ k, H (k + 1) = H k + G (k + 1))
    (hH' : ∀ k, k < b → 0 ≤ H k)
    (hconv : ∀ q, 1 ≤ q → q + 2 ≤ b → v (q + 1) - v (q + 2) ≤ v q - v (q + 1)) :
    ∀ k, k + 1 ≤ b → v (k + 1) * G (k + 1) + (v k - v (k + 1)) * H k
      ≤ ∑ q ∈ Icc 1 (k + 1), v q * w q := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [hH0, hG, hG0]; simp
  | succ k ih =>
    intro hk
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h1 := ih (by omega)
    have h2 : (v (k + 1) - v (k + 1 + 1)) * H k ≤ (v k - v (k + 1)) * H k := by
      rcases Nat.eq_zero_or_pos k with rfl | h0
      · rw [hH0]; simp
      · exact mul_le_mul_of_nonneg_right (hconv k h0 (by omega)) (hH' k (by omega))
    rw [hG (k + 1), hH k]
    linarith

/-- The folded weights `c h + c (N - h)`. -/
def fold (g : ℕ → ℝ) (N h : ℕ) : ℝ := curv g h + curv g (N - h)

lemma fold_step {N : ℕ} (hconv : ∀ h, 3 ≤ h → h + 2 ≤ N →
      2 * curv g h ≤ curv g (h - 1) + curv g (h + 1))
    {h k : ℕ} (hh : 2 ≤ h) (hhk : h ≤ k) (hk : 2 * (k + 1) ≤ N) :
    fold g N k - fold g N (k + 1) ≤ fold g N h - fold g N (h + 1) := by
  unfold fold
  have h1 := decrement_antitone hconv hh hhk (by omega)
  have h2 := decrement_antitone hconv (j := N - (k + 1)) (k := N - (h + 1)) (by omega) (by omega)
    (by omega)
  rw [show N - (k + 1) + 1 = N - k by omega, show N - (h + 1) + 1 = N - h by omega] at h2
  linarith

lemma fold_step_nonneg {N : ℕ} (hconv : ∀ h, 3 ≤ h → h + 2 ≤ N →
      2 * curv g h ≤ curv g (h - 1) + curv g (h + 1))
    {h : ℕ} (hh : 2 ≤ h) (hk : 2 * (h + 1) ≤ N) :
    0 ≤ fold g N h - fold g N (h + 1) := by
  unfold fold
  have h1 := decrement_antitone hconv (j := h) (k := N - (h + 1)) hh (by omega) (by omega)
  rw [show N - (h + 1) + 1 = N - h by omega] at h1
  linarith

lemma fold_block (g : ℕ → ℝ) (N q m : ℕ) :
    fold g N (q * m) - fold g N ((q + 1) * m)
      = ∑ j ∈ range m, (fold g N (q * m + j) - fold g N (q * m + j + 1)) := by
  have h := Finset.sum_range_sub' (fun j => fold g N (q * m + j)) m
  simp only [Nat.add_zero] at h
  rw [add_mul, one_mul, ← h]
  rfl

/-- Sum over the multiples of `m`. -/
lemma sum_multiples (F : ℕ → ℝ) (hm : 2 ≤ m) (hJ : 1 ≤ J) 
    (hF : ∀ h, 1 ≤ h → h ≤ J * m → ¬ m ∣ h → F h = 0) :
    ∑ h ∈ Icc 2 (J * m - 1), F h = ∑ q ∈ Icc 1 (J - 1), F (q * m) := by
  have hinj : Set.InjOn (fun q => q * m) (Icc 1 (J - 1) : Finset ℕ) :=
    fun p _ q _ h => Nat.eq_of_mul_eq_mul_right (by omega) h
  rw [← Finset.sum_image (f := F) hinj]
  symm
  apply Finset.sum_subset
  · intro h hh
    rw [Finset.mem_image] at hh
    obtain ⟨q, hq, rfl⟩ := hh
    rw [Finset.mem_Icc] at hq ⊢
    have h1 : 1 * m ≤ q * m := Nat.mul_le_mul_right m hq.1
    have h2 : (q + 1) * m ≤ J * m := Nat.mul_le_mul_right m (by omega)
    rw [add_mul, one_mul] at h2
    omega
  · intro h hh hh'
    rw [Finset.mem_Icc] at hh
    apply hF h (by omega) (by omega)
    rintro ⟨q, rfl⟩
    apply hh'
    rw [Finset.mem_image]
    refine ⟨q, ?_, mul_comm _ _⟩
    rw [Finset.mem_Icc]
    constructor
    · rcases Nat.eq_zero_or_pos q with rfl | h0
      · omega
      · exact h0
    · by_contra hcon
      have : J * m ≤ q * m := Nat.mul_le_mul_right m (by omega)
      rw [mul_comm m q] at hh
      omega

/-- Folding a sum with symmetric second factor. -/
lemma sum_fold (c w : ℕ → ℝ) (b : ℕ) (hw : ∀ q, 1 ≤ q → q ≤ 2 * b → w (2 * b + 1 - q) = w q) :
    ∑ q ∈ Icc 1 (2 * b), c q * w q = ∑ q ∈ Icc 1 b, (c q + c (2 * b + 1 - q)) * w q := by
  have e0 : ∀ (f : ℕ → ℝ) (k : ℕ), ∑ q ∈ Icc 1 k, f q = ∑ j ∈ range k, f (j + 1) := by
    intro f k
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' f 0 k 1]; rfl
  rw [e0, e0, two_mul, Finset.sum_range_add]
  rw [← Finset.sum_range_reflect (fun j => c (b + j + 1) * w (b + j + 1)) b,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  have h1 := hw (j + 1) (by omega) (by omega)
  rw [show b + (b - 1 - j) + 1 = b + b + 1 - (j + 1) by omega]
  rw [show 2 * b + 1 - (j + 1) = b + b + 1 - (j + 1) by omega] at h1
  rw [h1]; ring

/-- Costs around grid points of one type, `A` being the indicator of this type. -/
def TypeData (x : ZMod n → Bool) (u : ZMod n) (m J : ℕ) (A : ℕ → Bool) : Prop :=
  ∀ i, A i = true → x (u + ((i * m : ℕ) : ZMod n) - 1) ≠ x (u + ((i * m : ℕ) : ZMod n)) ∧
    (∀ q, 1 ≤ q → q ≤ J → partialS x (u + ((i * m : ℕ) : ZMod n)) (q * m)
      = (nb A (i + q) : ℝ) + nb A (i + 2 * J - q) - 1) ∧
    (∀ h, 1 ≤ h → h ≤ n → ¬ m ∣ h → partialS x (u + ((i * m : ℕ) : ZMod n)) h = 0)

/-- The bound from the sign lemma. -/
theorem fold_le_of_type [NeZero n] (G : GridData g x a E m J u) (hg2 : H2 n g)
    (hJ : J = 2 * b + 1) (hb : 1 ≤ b) (hb16 : b ≤ 16) {A : ℕ → Bool}
    (hper : ∀ j, A (j + J) = A j) (hne : ∃ j, A j = true) (hc : cnt A J ≤ b)
    (hT : TypeData x u m J A) :
    fold g (n / 2) (b * m) ≤ g (n / 2 - 1) - g (n / 2) := by
  obtain ⟨i, hi, hgood⟩ := sign_lemma hJ hb hb16 hper hne hc
  obtain ⟨hmove, hon, hoff⟩ := hT i hi
  have htot := window_total hJ hper hi hc
  have hst := G.stuck _ hmove
  have hhalf := G.half
  have hm2 := G.hm2
  have hN := G.hN
  have hbm : 1 * m ≤ b * m := Nat.mul_le_mul_right m hb
  have hJm : J * m = 2 * (b * m) + m := by rw [hJ]; ring
  set ν : ℕ → ℝ := fun q => (nb A (i + q) : ℝ) + nb A (i + J - q) with hν
  have hν' : ∀ q, 1 ≤ q → q ≤ J → (nb A (i + q) : ℝ) + nb A (i + 2 * J - q) = ν q := by
    intro q h1 h2
    rw [hν]
    have : nb A (i + 2 * J - q) = nb A (i + J - q) := nb_per hper (by omega)
    rw [this]
  have hsym : ∀ q, 1 ≤ q → q ≤ 2 * b → 1 - ν (2 * b + 1 - q) = 1 - ν q := by
    intro q h1 h2
    have e1 : nb A (i + (2 * b + 1 - q)) = nb A (i + J - q) := by
      rw [show i + (2 * b + 1 - q) = i + J - q by omega]
    have e2 : nb A (i + J - (2 * b + 1 - q)) = nb A (i + q) := by
      rw [show i + J - (2 * b + 1 - q) = i + q by omega]
    simp only [hν]
    rw [e1, e2]; ring
  -- the cost of the move
  have hS : partialS x (u + ((i * m : ℕ) : ZMod n)) (n / 2) = 1 := by
    rw [hhalf, hon J (by omega) le_rfl]
    have e1 : nb A (i + J) = 1 := by unfold nb; rw [hper, hi]; rfl
    rw [show i + 2 * J - J = i + J by omega, e1]; norm_num
  have hlow : low g x (u + ((i * m : ℕ) : ZMod n))
      = -∑ q ∈ Icc 1 b, fold g (n / 2) (q * m) * (1 - ν q) := by
    unfold low
    rw [hhalf, sum_multiples (fun h => curv g h * partialS x (u + ((i * m : ℕ) : ZMod n)) h) hm2
      G.hJ1]
    · have e1 : ∑ q ∈ Icc 1 (J - 1), curv g (q * m) * partialS x (u + ((i * m : ℕ) : ZMod n)) (q * m)
          = -∑ q ∈ Icc 1 (2 * b), curv g (q * m) * (1 - ν q) := by
        rw [← Finset.sum_neg_distrib, show J - 1 = 2 * b by omega]
        refine Finset.sum_congr rfl (fun q hq => ?_)
        rw [Finset.mem_Icc] at hq
        rw [hon q hq.1 (by omega), hν' q hq.1 (by omega)]; ring
      rw [e1, sum_fold (fun q => curv g (q * m)) (fun q => 1 - ν q) b hsym]
      congr 1
      refine Finset.sum_congr rfl (fun q hq => ?_)
      rw [Finset.mem_Icc] at hq
      unfold fold
      rw [show (2 * b + 1 - q) * m = J * m - q * m by rw [hJ, Nat.sub_mul]]
    · intro h h1 h3 h2
      show curv g h * partialS x (u + ((i * m : ℕ) : ZMod n)) h = 0
      rw [hoff h h1 (by omega) h2, mul_zero]
  rw [hS, hlow] at hst
  -- the two summations by parts
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, w = fun q => 1 - ν q := ⟨_, rfl⟩
  obtain ⟨Gs, hGs⟩ : ∃ Gs : ℕ → ℝ, Gs = fun k => ∑ q ∈ Icc 1 k, w q := ⟨_, rfl⟩
  obtain ⟨Hs, hHs⟩ : ∃ Hs : ℕ → ℝ, Hs = fun k => ∑ q ∈ Icc 1 k, Gs q := ⟨_, rfl⟩
  have hGval : ∀ k, Gs k = (k : ℝ) - ((∑ p ∈ Icc 1 k, (nb A (i + p) + nb A (i + J - p)) : ℕ) : ℝ) := by
    intro k
    rw [hGs, hw]
    simp only [hν]
    rw [Finset.sum_sub_distrib]
    push_cast
    simp
  have hHnn : ∀ k, k < b → 0 ≤ Hs k := by
    intro k hk
    have h1 := hgood k (by omega)
    have h2 : Hs k = ((∑ q ∈ Icc 1 k, q : ℕ) : ℝ)
        - ((∑ q ∈ Icc 1 k, ∑ p ∈ Icc 1 q, (nb A (i + p) + nb A (i + J - p)) : ℕ) : ℝ) := by
      rw [hHs]
      simp only [hGval]
      rw [Finset.sum_sub_distrib]
      push_cast
      rfl
    rw [h2]
    have h3 : ((∑ q ∈ Icc 1 k, ∑ p ∈ Icc 1 q, (nb A (i + p) + nb A (i + J - p)) : ℕ) : ℝ)
        ≤ ((∑ q ∈ Icc 1 k, q : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have hGb : 1 ≤ Gs b := by
    rw [hGval]
    have : ((∑ p ∈ Icc 1 b, (nb A (i + p) + nb A (i + J - p)) + 1 : ℕ) : ℝ) ≤ (b : ℝ) := by
      exact_mod_cast htot
    push_cast at this ⊢
    linarith
  have hqm : ∀ q, 1 ≤ q → m ≤ q * m := fun q hq => by
    have := Nat.mul_le_mul_right m hq
    omega
  have hqb : ∀ q, q + 1 ≤ b → q * m + m ≤ b * m := fun q hq => by
    have := Nat.mul_le_mul_right m hq
    rw [add_mul, one_mul] at this
    exact this
  have hab := two_abel (fun q => fold g (n / 2) (q * m)) w Gs Hs b (by rw [hGs]; simp)
    (by rw [hHs]; simp)
    (fun k => by rw [hGs]; exact Finset.sum_Icc_succ_top (by omega) _)
    (fun k => by rw [hHs]; exact Finset.sum_Icc_succ_top (by omega) _) hHnn
    (fun q h1 h2 => by
      show fold g (n / 2) ((q + 1) * m) - fold g (n / 2) ((q + 1 + 1) * m)
        ≤ fold g (n / 2) (q * m) - fold g (n / 2) ((q + 1) * m)
      rw [fold_block, fold_block]
      apply Finset.sum_le_sum
      intro j hj
      rw [Finset.mem_range] at hj
      have h3 := hqm q h1
      have h4 := hqb (q + 1) (by omega)
      have h5 : (q + 1) * m = q * m + m := by ring
      exact fold_step hg2 (by omega) (by omega) (by omega)) (b - 1) (by omega)
  rw [Nat.sub_add_cancel hb] at hab
  have hfb : 0 ≤ fold g (n / 2) (b * m) := by
    unfold fold
    have h1 := G.hg.c_pos (b * m) (by omega) (by omega)
    have h2 := G.hg.c_pos (n / 2 - b * m) (by omega) (by omega)
    linarith
  have hlast : 0 ≤ (fold g (n / 2) ((b - 1) * m) - fold g (n / 2) (b * m)) * Hs (b - 1) := by
    rcases Nat.eq_or_lt_of_le hb with h | h
    · have : Hs (b - 1) = 0 := by rw [← h, hHs]; simp
      rw [this, mul_zero]
    · apply mul_nonneg _ (hHnn _ (by omega))
      have e : b * m = (b - 1 + 1) * m := by rw [Nat.sub_add_cancel hb]
      rw [e, fold_block]
      apply Finset.sum_nonneg
      intro j hj
      rw [Finset.mem_range] at hj
      have h3 := hqm (b - 1) (by omega)
      have h4 := hqb (b - 1) (by omega)
      exact fold_step_nonneg hg2 (by omega) (by omega)
  have h1 := mul_le_mul_of_nonneg_left hGb hfb
  have h2 : ∑ q ∈ Icc 1 b, fold g (n / 2) (q * m) * w q
      = ∑ q ∈ Icc 1 b, fold g (n / 2) (q * m) * (1 - ν q) := by rw [hw]
  rw [← h2] at hst
  linarith

/-! ## The two types of extrema -/

lemma GridData.per [NeZero n] (G : GridData g x a E m J u) (j : ℕ) :
    E (u + (((j + J) * m : ℕ) : ZMod n)) = E (u + ((j * m : ℕ) : ZMod n)) := by
  rw [← G.anti_grid j, G.anti_eq]
  congr 1
  push_cast; ring

/-- Common computation for both types: `S` in terms of the deviations. -/
lemma GridData.type_data [NeZero n] (G : GridData g x a E m J u) (hJ : 1 ≤ J) (e : ℝ)
    (he : e = E u ∨ e = E (u + m)) {A : ℕ → Bool}
    (hA : ∀ j, A j = decide (E (u + ((j * m : ℕ) : ZMod n)) = e))
    (hmove : ∀ t, E t = e → x (t - 1) ≠ x t)
    (hS : ∀ t, E t = e → ∀ h : ℕ, 1 ≤ h →
      (n : ℝ) * ((SZ x t h : ℤ) : ℝ) = n - |E (t + h) - e| - |E (t - h) - e|) :
    TypeData x u m J A := by
  have hn : (0 : ℝ) < n := by have := G.hn; exact_mod_cast (by omega : 0 < n)
  have hR := G.hR
  have hN := G.hN
  have hgr := Frontiere.grid_extremes G.hE G.ha0 G.han G.hm G.hu G.hv G.hR
  -- deviations
  have don : ∀ k : ℕ, |E (u + ((k * m : ℕ) : ZMod n)) - e| = n * (1 - (nb A k : ℝ)) := by
    intro k
    unfold nb
    rw [hA k]
    by_cases h : E (u + ((k * m : ℕ) : ZMod n)) = e
    · rw [h]; simp
    · rw [decide_eq_false h]
      have h2 : |E (u + ((k * m : ℕ) : ZMod n)) - e| = n := by
        rcases G.grid_type k with h1 | h1 <;> rcases he with h3 | h3
        · exact absurd (h1.trans h3.symm) h
        · rw [h1, h3, hR, abs_of_pos hn]
        · rw [h1, h3, abs_sub_comm, hR, abs_of_pos hn]
        · exact absurd (h1.trans h3.symm) h
      rw [h2]; simp
  have doff : ∀ k : ℕ, ¬ m ∣ k → 0 < |E (u + ((k : ℕ) : ZMod n)) - e| ∧
      |E (u + ((k : ℕ) : ZMod n)) - e| < n := by
    intro k hk
    have h1 := mt (hgr k).mpr hk
    push Not at h1
    have h2 := G.hu (u + (k : ZMod n))
    have h3 := G.hv (u + (k : ZMod n))
    have h4 := lt_of_le_of_ne h2 h1.1
    have h5 := lt_of_le_of_ne h3 (Ne.symm h1.2)
    rcases he with rfl | rfl
    · rw [abs_of_neg (by linarith)]; constructor <;> linarith
    · rw [abs_of_pos (by linarith)]; constructor <;> linarith
  intro i hi
  have ht : E (u + ((i * m : ℕ) : ZMod n)) = e := by
    rw [hA i] at hi; exact of_decide_eq_true hi
  have hsub : ∀ h : ℕ, h ≤ n → u + ((i * m : ℕ) : ZMod n) - (h : ZMod n)
      = u + ((i * m + (n - h) : ℕ) : ZMod n) := by
    intro h hh
    push_cast [Nat.cast_sub hh]
    rw [ZMod.natCast_self]; ring
  refine ⟨hmove _ ht, fun q h1 h2 => ?_, fun h h1 h2 h3 => ?_⟩
  · have hm2 := G.hm2
    have hqm : q * m ≤ J * m := Nat.mul_le_mul_right m h2
    have hq1 : 1 * m ≤ q * m := Nat.mul_le_mul_right m h1
    have h4 := hS _ ht (q * m) (by omega)
    rw [hsub (q * m) (by omega)] at h4
    have e1 : u + ((i * m : ℕ) : ZMod n) + ((q * m : ℕ) : ZMod n)
        = u + (((i + q) * m : ℕ) : ZMod n) := by push_cast; ring
    have e2 : i * m + (n - q * m) = (i + 2 * J - q) * m := by
      rw [Nat.sub_mul, add_mul, mul_assoc, ← hN]
      omega
    rw [e1, e2, don, don] at h4
    rw [partialS_eq_SZ]
    apply mul_left_cancel₀ hn.ne'
    rw [h4]; ring
  · have hmn : m ∣ n := ⟨2 * J, by rw [hN]; ring⟩
    have h4 := hS _ ht h h1
    rw [hsub h h2] at h4
    have e1 : u + ((i * m : ℕ) : ZMod n) + (h : ZMod n) = u + ((i * m + h : ℕ) : ZMod n) := by
      push_cast; ring
    rw [e1] at h4
    have d1 := doff (i * m + h) (fun hd => h3 ((Nat.dvd_add_right (dvd_mul_left _ _)).mp hd))
    have d2 := doff (i * m + (n - h)) (fun hd => by
      have h5 := (Nat.dvd_add_right (dvd_mul_left _ _)).mp hd
      apply h3
      have h6 := Nat.dvd_sub hmn h5
      rwa [Nat.sub_sub_self h2] at h6)
    have h7 : (n : ℝ) * ((SZ x (u + ((i * m : ℕ) : ZMod n)) h : ℤ) : ℝ) < n * 1 := by linarith
    have h8 : (n : ℝ) * (-1) < n * ((SZ x (u + ((i * m : ℕ) : ZMod n)) h : ℤ) : ℝ) := by linarith
    have h9 := lt_of_mul_lt_mul_left h7 hn.le
    have h10 := lt_of_mul_lt_mul_left h8 hn.le
    have h11 : SZ x (u + ((i * m : ℕ) : ZMod n)) h < 1 := by exact_mod_cast h9
    have h12 : -1 < SZ x (u + ((i * m : ℕ) : ZMod n)) h := by exact_mod_cast h10
    have h13 : SZ x (u + ((i * m : ℕ) : ZMod n)) h = 0 := by omega
    rw [partialS_eq_SZ, h13]; norm_num

/-- **Oscillation one, `J` odd, `3 ≤ J ≤ 33`.** At a local minimizer, `D ≥ mid`. -/
theorem GridData.D_ge [NeZero n] (G : GridData g x a E m J u) (hg2 : H2 n g)
    (hJ : J = 2 * b + 1) (hb : 1 ≤ b) (hb16 : b ≤ 16) :
    mid n g ≤ g (n / 2 - 1) - g (n / 2) := by
  have hhalf := G.half
  have hm2 := G.hm2
  have hbm : 1 * m ≤ b * m := Nat.mul_le_mul_right m hb
  have hJm : J * m = 2 * (b * m) + m := by rw [hJ]; ring
  have hmid : mid n g ≤ fold g (n / 2) (b * m) := middle_le hg2 (by omega) (by omega)
  refine hmid.trans ?_
  have hn : (0 : ℝ) < n := by have := G.hn; exact_mod_cast (by omega : 0 < n)
  have hR := G.hR
  obtain ⟨A, hA⟩ : ∃ A : ℕ → Bool, ∀ j, A j = decide (E (u + ((j * m : ℕ) : ZMod n)) = E u) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Bool,
      ∀ j, B j = decide (E (u + ((j * m : ℕ) : ZMod n)) = E (u + m)) := ⟨_, fun _ => rfl⟩
  have hAB : ∀ j, nb A j + nb B j = 1 := by
    intro j
    unfold nb
    rw [hA, hB]
    rcases G.grid_type j with h | h
    · rw [h, decide_eq_true rfl, decide_eq_false (by linarith)]; rfl
    · rw [h, decide_eq_true rfl, decide_eq_false (by linarith)]; rfl
  have hcAB : cnt A J + cnt B J = J := by
    unfold cnt
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun j _ => hAB j)]
    simp
  have hperA : ∀ j, A (j + J) = A j := fun j => by rw [hA, hA, G.per]
  have hperB : ∀ j, B (j + J) = B j := fun j => by rw [hB, hB, G.per]
  by_cases hc : cnt A J ≤ b
  · refine fold_le_of_type G hg2 hJ hb hb16 hperA ⟨0, by rw [hA]; simp⟩ hc
      (G.type_data G.hJ1 (E u) (Or.inl rfl) hA (fun t ht => ?_) (fun t ht h hh => ?_))
    · have hM : EMax E t := fun p => by rw [ht]; exact G.hu p
      obtain ⟨a1, a0⟩ := pattern_max G.hE G.ha0 G.han hM
      simp [a1, a0]
    · have hM : EMax E t := fun p => by rw [ht]; exact G.hu p
      rw [S_max G.hE G.ha0 G.han hM h hh, ht, abs_of_nonpos (by linarith [G.hu (t + h)]),
        abs_of_nonpos (by linarith [G.hu (t - h)])]
      ring
  · refine fold_le_of_type G hg2 hJ hb hb16 hperB ⟨1, by rw [hB]; simp⟩ (by omega)
      (G.type_data G.hJ1 (E (u + m)) (Or.inr rfl) hB (fun t ht => ?_) (fun t ht h hh => ?_))
    · have hM : EMin E t := fun p => by rw [ht]; exact G.hv p
      obtain ⟨a1, a0⟩ := pattern_min G.hE G.ha0 G.han hM
      simp [a1, a0]
    · have hM : EMin E t := fun p => by rw [ht]; exact G.hv p
      rw [S_min G.hE G.ha0 G.han hM h hh, ht, abs_of_nonneg (by linarith [G.hv (t + h)]),
        abs_of_nonneg (by linarith [G.hv (t - h)])]

/-- **Theorem 1.5 (2), case `n ≡ 2 (mod 4)`, `n < 210`.** If `D < T(n)`, every local minimizer
is global. -/
theorem no_trap_of_two_mod [NeZero n] (hn : 8 ≤ n) (h4 : n % 4 = 2) (h210 : n < 210)
    {g : ℕ → ℝ} (hg : H1 n g) (hg2 : H2 n g) (hD : g (n / 2 - 1) - g (n / 2) < thr n g)
    (x : ZMod n → Bool) (hw : IsWeakMin g x) : IsGlobalMin g x := by
  by_contra hx
  rw [← mid_of_two_mod h4] at hD
  rcases mid_le (by omega) hg hg2 x ⟨hw, hx⟩ with h | ⟨-, m, J, u, G⟩
  · linarith
  · have hN := G.hN
    have hm2 := G.hm2
    have hodd : J * m % 2 = 1 := by omega
    have hJo : J % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one J with h | h
      · rw [Nat.mul_mod, h] at hodd; simp at hodd
      · exact h
    have hmo : m % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one m with h | h
      · rw [Nat.mul_mod, h] at hodd; simp at hodd
      · exact h
    have hJ3 : J ≠ 1 := by
      rintro rfl
      obtain ⟨eu, -⟩ := transition_anti G.hn G.hg G.hE G.ha0 G.han G.hm G.hm2 G.hJ1 G.hN G.hea
        G.stuck G.hu G.hv G.hR
      rw [G.anti_eq, one_mul] at eu
      have hR := G.hR
      have hnq : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      linarith
    have hJ33 : J ≤ 34 := by
      by_contra h
      have : 35 * 3 ≤ J * m := Nat.mul_le_mul (by omega) (by omega)
      omega
    have := G.D_ge hg2 (b := J / 2) (by omega) (by omega) (by omega)
    linarith

/-- **Theorem 1.5 (2).** -/
theorem no_trap_of_lt [NeZero n] (hn : 8 ≤ n) (hev : Even n) (h : n % 4 = 0 ∨ n < 210)
    {g : ℕ → ℝ} (hg : H1 n g) (hg2 : H2 n g) (hD : g (n / 2 - 1) - g (n / 2) < thr n g)
    (x : ZMod n → Bool) (hw : IsWeakMin g x) : IsGlobalMin g x := by
  by_cases h4 : n % 4 = 0
  · exact no_trap_of_four_dvd hn h4 hg hg2 hD x hw
  · have : n % 4 = 2 := by obtain ⟨c, hc⟩ := hev; omega
    exact no_trap_of_two_mod hn this (by omega) hg hg2 hD x hw

end Compensation
