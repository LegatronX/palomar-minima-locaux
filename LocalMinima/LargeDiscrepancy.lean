module

public import LocalMinima.Energy
public import LocalMinima.Certificate
public import LocalMinima.Abel

@[expose] public section

/-
  Discrepancy larger than one: the certificate applied to the configurations of the cycle, and
  the resulting change of the energy (case R > 1).

  Conventions:
  * vertices `ZMod n`, configuration `x : ZMod n → Bool`, `a = count x` (number of points);
  * the discrepancy is MULTIPLIED BY n: `disc x p = n·F(p.val) − a·p.val`, with
    F(m) = Σ_{s<m} x(s); this is `n·e(t)` in the article. The only property used is
    `IsDisc`: disc(p+1) − disc(p) = n·x(p) − a (proved for `disc` in `disc_isDisc`);
  * R > 1 reads `n < disc u − disc v` (u a global maximum, v a global minimum);
  * mobile edge at t = the vertices (t−1, t); `swapAt t x` exchanges their bits;
    σ = x(t−1) − x(t) (EnergySwap.sig); S_t(h) = EnergySwap.partialS x t h;
  * at the maximum u: x(u−1) = 1, x(u) = 0 (σ = +1, move 10 → 01);
    at the minimum v: x(v−1) = 0, x(v) = 1 (σ = −1, move 01 → 10);
  * N = n / 2; the radii 2 ≤ h ≤ N − 1 have weight c(h) = curv g h; the radius N has weight
    D = g(N−1) − g(N); `weight g N` of EnergySwap is c(h) if h < N and D if h = N;
  * d = cdist u v, minimal among all pairs (maximum, minimum).
-/

open Finset

noncomputable section

namespace Compensation

open EnergySwap

variable {n : ℕ}

/-! ## S entier -/

def bz (b : Bool) : ℤ := if b then 1 else 0

lemma bval_eq_bz (b : Bool) : bval b = ((bz b : ℤ) : ℝ) := by
  cases b <;> simp [bval, bz]

lemma bval_nonneg (b : Bool) : 0 ≤ bval b := by cases b <;> simp [bval]

lemma bval_le_one (b : Bool) : bval b ≤ 1 := by cases b <;> simp [bval]

/-- Integer version of `partialS`. -/
def SZ (x : ZMod n → Bool) (t : ZMod n) (h : ℕ) : ℤ :=
  (bz (x (t - 1)) - bz (x t)) *
    ∑ j ∈ Ico 1 h, (bz (x (t + (j : ZMod n))) - bz (x (t - 1 - (j : ZMod n))))

lemma partialS_eq_SZ (x : ZMod n → Bool) (t : ZMod n) (h : ℕ) :
    partialS x t h = ((SZ x t h : ℤ) : ℝ) := by
  unfold partialS sig cpair SZ
  simp only [bval_eq_bz]
  push_cast
  rfl

/-! ## Discrepancy (times n) -/

/-- Increments of the discrepancy multiplied by `n`. -/
def IsDisc (x : ZMod n → Bool) (a : ℕ) (E : ZMod n → ℝ) : Prop :=
  ∀ p : ZMod n, E (p + 1) - E p = (n : ℝ) * bval (x p) - a

def EMax (E : ZMod n → ℝ) (u : ZMod n) : Prop := ∀ p, E p ≤ E u
def EMin (E : ZMod n → ℝ) (v : ZMod n) : Prop := ∀ p, E v ≤ E p

variable {x : ZMod n → Bool} {a : ℕ} {E : ZMod n → ℝ}

lemma disc_fwd (hE : IsDisc x a E) (t : ZMod n) (h : ℕ) :
    E (t + h) - E t = ∑ j ∈ range h, ((n : ℝ) * bval (x (t + j)) - a) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ, ← ih]
    have e := hE (t + h)
    have e2 : t + ((h + 1 : ℕ) : ZMod n) = t + (h : ZMod n) + 1 := by push_cast; ring
    rw [e2]
    linarith

lemma disc_bwd (hE : IsDisc x a E) (t : ZMod n) (h : ℕ) :
    E t - E (t - h) = ∑ j ∈ range h, ((n : ℝ) * bval (x (t - 1 - j)) - a) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ, ← ih]
    have e := hE (t - 1 - h)
    have e1 : t - 1 - (h : ZMod n) + 1 = t - h := by ring
    have e2 : t - ((h + 1 : ℕ) : ZMod n) = t - 1 - (h : ZMod n) := by push_cast; ring
    rw [e1] at e
    rw [e2]
    linarith

/-- The formula for S_t(h) by the discrepancy, multiplied by n:
n·S_t(h) = n·σ² + σ·(E(t+h) + E(t−h) − 2E(t)), for h ≥ 1. -/
lemma n_mul_partialS (hE : IsDisc x a E) (t : ZMod n) (h : ℕ) (hh : 1 ≤ h) :
    (n : ℝ) * partialS x t h
      = n * sig x t ^ 2 + sig x t * (E (t + h) + E (t - h) - 2 * E t) := by
  have f := disc_fwd hE t h
  have b := disc_bwd hE t h
  have hsplit : ∑ j ∈ range h, ((n : ℝ) * bval (x (t + j)) - a)
      - ∑ j ∈ range h, ((n : ℝ) * bval (x (t - 1 - j)) - a)
      = n * (∑ j ∈ Ico 1 h, cpair x t j - sig x t) := by
    rw [← Finset.sum_sub_distrib, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < h)]
    have e : ∀ j ∈ Ico (0 + 1) h, ((n : ℝ) * bval (x (t + j)) - a)
        - ((n : ℝ) * bval (x (t - 1 - j)) - a) = n * cpair x t j := by
      intro j _
      unfold cpair
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    simp only [Nat.cast_zero, add_zero, sub_zero]
    unfold sig
    ring
  unfold partialS
  linear_combination (-(sig x t)) * (f - b + hsplit)

/-! ## Numerical bounds at the extrema -/

lemma extreme_bounds (m : ℝ) (hm : 0 < m) (s : ℤ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : m * s = m - A - B) :
    s ≤ 1 ∧ (0 < s → A = 0 ∧ B = 0) ∧ (m < A → s ≤ -1) ∧ (m < B → s ≤ -1)
      ∧ (m < A → m < B → s ≤ -2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_contra hc
    have : (2 : ℝ) ≤ s := by exact_mod_cast (by omega : (2 : ℤ) ≤ s)
    nlinarith
  · intro hs
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    exact ⟨le_antisymm (by nlinarith) hA, le_antisymm (by nlinarith) hB⟩
  · intro hA'
    by_contra hc
    have : (0 : ℝ) ≤ s := by exact_mod_cast (by omega : (0 : ℤ) ≤ s)
    nlinarith
  · intro hB'
    by_contra hc
    have : (0 : ℝ) ≤ s := by exact_mod_cast (by omega : (0 : ℤ) ≤ s)
    nlinarith
  · intro hA' hB'
    by_contra hc
    have : (-1 : ℝ) ≤ s := by exact_mod_cast (by omega : (-1 : ℤ) ≤ s)
    nlinarith

/-! ## Patterns 10 / 01 at the extrema and the form of S -/

lemma pattern_max (hE : IsDisc x a E) (ha0 : 0 < a) (han : a < n) {u : ZMod n}
    (hu : EMax E u) : x (u - 1) = true ∧ x u = false := by
  have h1 := hE (u - 1)
  rw [sub_add_cancel] at h1
  have h1' := hu (u - 1)
  have h2 := hE u
  have h2' := hu (u + 1)
  have ha : (0 : ℝ) < a := by exact_mod_cast ha0
  have han' : (a : ℝ) < n := by exact_mod_cast han
  constructor
  · cases hx : x (u - 1)
    · simp [bval, hx] at h1
      exfalso
      linarith
    · rfl
  · cases hx : x u
    · rfl
    · simp [bval, hx] at h2
      exfalso
      linarith

lemma pattern_min (hE : IsDisc x a E) (ha0 : 0 < a) (han : a < n) {v : ZMod n}
    (hv : EMin E v) : x (v - 1) = false ∧ x v = true := by
  have h1 := hE (v - 1)
  rw [sub_add_cancel] at h1
  have h1' := hv (v - 1)
  have h2 := hE v
  have h2' := hv (v + 1)
  have ha : (0 : ℝ) < a := by exact_mod_cast ha0
  have han' : (a : ℝ) < n := by exact_mod_cast han
  constructor
  · cases hx : x (v - 1)
    · rfl
    · simp [bval, hx] at h1
      exfalso
      linarith
  · cases hx : x v
    · simp [bval, hx] at h2
      exfalso
      linarith
    · rfl

/-- Au maximum (σ = +1) : n·S_u(h) = n − (E u − E(u+h)) − (E u − E(u−h)). -/
lemma S_max (hE : IsDisc x a E) (ha0 : 0 < a) (han : a < n) {u : ZMod n} (hu : EMax E u)
    (h : ℕ) (hh : 1 ≤ h) :
    (n : ℝ) * ((SZ x u h : ℤ) : ℝ) = n - (E u - E (u + h)) - (E u - E (u - h)) := by
  obtain ⟨h1, h0⟩ := pattern_max hE ha0 han hu
  rw [← partialS_eq_SZ, n_mul_partialS hE u h hh, sig_of_10 x u h1 h0]
  ring

/-- Au minimum (σ = −1) : n·S_v(h) = n − (E(v+h) − E v) − (E(v−h) − E v). -/
lemma S_min (hE : IsDisc x a E) (ha0 : 0 < a) (han : a < n) {v : ZMod n} (hv : EMin E v)
    (h : ℕ) (hh : 1 ≤ h) :
    (n : ℝ) * ((SZ x v h : ℤ) : ℝ) = n - (E (v + h) - E v) - (E (v - h) - E v) := by
  obtain ⟨h1, h0⟩ := pattern_min hE ha0 han hv
  rw [← partialS_eq_SZ, n_mul_partialS hE v h hh, sig_of_01 x v h1 h0]
  ring

/-! ## Distances on the cycle (only upper bounds are used) -/

lemma cdist_add_le (p : ZMod n) (k : ℕ) : cdist p (p + (k : ZMod n)) ≤ k := by
  unfold cdist
  have e : p + (k : ZMod n) - p = (k : ZMod n) := by ring
  rw [e]
  exact (min_le_left _ _).trans (by rw [ZMod.val_natCast]; exact Nat.mod_le _ _)

lemma cdist_add_le' (p : ZMod n) (k : ℕ) : cdist (p + (k : ZMod n)) p ≤ k := by
  rw [cdist_comm]
  exact cdist_add_le p k

lemma cdist_cases [NeZero n] (u v : ZMod n) :
    v = u + (cdist u v : ZMod n) ∨ v = u - (cdist u v : ZMod n) := by
  unfold cdist
  rcases le_total (v - u).val (u - v).val with h | h
  · left
    rw [min_eq_left h, ZMod.natCast_zmod_val]
    ring
  · right
    rw [min_eq_right h, ZMod.natCast_zmod_val]
    ring

lemma cdist_le_half [NeZero n] (u v : ZMod n) : cdist u v ≤ n / 2 := by
  unfold cdist
  have hlt := ZMod.val_lt (v - u)
  have hneg : u - v = -(v - u) := by ring
  rw [hneg, ZMod.neg_val]
  split_ifs with h0
  · simp
  · rcases le_total (v - u).val (n - (v - u).val) with h | h
    · rw [min_eq_left h]
      omega
    · rw [min_eq_right h]
      omega

/-- The increments are < n in absolute value, so R > 1 forces d ≥ 2. -/
lemma two_le_dist [NeZero n] (hE : IsDisc x a E) (ha0 : 0 < a) (han : a < n) {u v : ZMod n}
    (hR : (n : ℝ) < E u - E v) : 2 ≤ cdist u v := by
  have ha : (0 : ℝ) < a := by exact_mod_cast ha0
  have han' : (a : ℝ) < n := by exact_mod_cast han
  have hc := cdist_cases u v
  obtain ⟨d, hd⟩ : ∃ d, cdist u v = d := ⟨_, rfl⟩
  rw [hd] at hc ⊢
  by_contra hlt
  push Not at hlt
  interval_cases d
  · have hvu : v = u := by
      rcases hc with h | h <;> simpa using h
    rw [hvu, sub_self] at hR
    linarith
  · rcases hc with hv | hv
    · have e := hE u
      rw [Nat.cast_one] at hv
      rw [← hv] at e
      have hb := bval_nonneg (x u)
      have : 0 ≤ (n : ℝ) * bval (x u) := mul_nonneg (by positivity) hb
      linarith
    · have e := hE (u - 1)
      rw [Nat.cast_one] at hv
      rw [sub_add_cancel, ← hv] at e
      have hb := bval_le_one (x v)
      have : (n : ℝ) * bval (x v) ≤ n := by
        have := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ n)
        linarith
      linarith

/-- At the maximum: if S_u(h) > 0 (u ± h are maxima), the minimality of d forces h ≥ 2d.
Both orientations v = u + d and v = u − d are treated, without a reflection of the word. -/
lemma two_d_le_max {u v : ZMod n} {d : ℕ}
    (hdv : v = u + (d : ZMod n) ∨ v = u - (d : ZMod n))
    (hmin : ∀ p q, EMax E p → EMin E q → d ≤ cdist p q)
    (hR : E v < E u) (hv : EMin E v) (h : ℕ) (hh : 1 ≤ h)
    (hp : EMax E (u + h)) (hm : EMax E (u - h)) : 2 * d ≤ h := by
  rcases hdv with hdv | hdv
  · rcases lt_trichotomy h d with hlt | heq | hgt
    · have e : v = (u + h) + ((d - h : ℕ) : ZMod n) := by
        rw [hdv]
        push_cast [Nat.cast_sub hlt.le]
        ring
      have h1 := hmin _ _ hp hv
      have h2 : cdist (u + (h : ZMod n)) v ≤ d - h := by
        rw [e]
        exact cdist_add_le _ _
      omega
    · exfalso
      have e : u + (h : ZMod n) = v := by rw [hdv, heq]
      have := hp u
      rw [e] at this
      linarith
    · have e : u + (h : ZMod n) = v + ((h - d : ℕ) : ZMod n) := by
        rw [hdv]
        push_cast [Nat.cast_sub hgt.le]
        ring
      have h1 := hmin _ _ hp hv
      have h2 : cdist (u + (h : ZMod n)) v ≤ h - d := by
        rw [e]
        exact cdist_add_le' _ _
      omega
  · rcases lt_trichotomy h d with hlt | heq | hgt
    · have e : u - (h : ZMod n) = v + ((d - h : ℕ) : ZMod n) := by
        rw [hdv]
        push_cast [Nat.cast_sub hlt.le]
        ring
      have h1 := hmin _ _ hm hv
      have h2 : cdist (u - (h : ZMod n)) v ≤ d - h := by
        rw [e]
        exact cdist_add_le' _ _
      omega
    · exfalso
      have e : u - (h : ZMod n) = v := by rw [hdv, heq]
      have := hm u
      rw [e] at this
      linarith
    · have e : v = (u - h) + ((h - d : ℕ) : ZMod n) := by
        rw [hdv]
        push_cast [Nat.cast_sub hgt.le]
        ring
      have h1 := hmin _ _ hm hv
      have h2 : cdist (u - (h : ZMod n)) v ≤ h - d := by
        rw [e]
        exact cdist_add_le _ _
      omega

/-- At the minimum: symmetric. -/
lemma two_d_le_min {u v : ZMod n} {d : ℕ}
    (hdv : v = u + (d : ZMod n) ∨ v = u - (d : ZMod n))
    (hmin : ∀ p q, EMax E p → EMin E q → d ≤ cdist p q)
    (hR : E v < E u) (hu : EMax E u) (h : ℕ) (hh : 1 ≤ h)
    (hp : EMin E (v + h)) (hm : EMin E (v - h)) : 2 * d ≤ h := by
  rcases hdv with hdv | hdv
  · rcases lt_trichotomy h d with hlt | heq | hgt
    · have e : v - (h : ZMod n) = u + ((d - h : ℕ) : ZMod n) := by
        rw [hdv]
        push_cast [Nat.cast_sub hlt.le]
        ring
      have h1 := hmin _ _ hu hm
      have h2 : cdist u (v - (h : ZMod n)) ≤ d - h := by
        rw [e]
        exact cdist_add_le _ _
      omega
    · exfalso
      have e : v - (h : ZMod n) = u := by rw [hdv, heq]; ring
      have := hm v
      rw [e] at this
      linarith
    · have e : u = (v - h) + ((h - d : ℕ) : ZMod n) := by
        rw [hdv]
        push_cast [Nat.cast_sub hgt.le]
        ring
      have h1 := hmin _ _ hu hm
      have h2 : cdist u (v - (h : ZMod n)) ≤ h - d := by
        rw [e]
        exact cdist_add_le' _ _
      omega
  · rcases lt_trichotomy h d with hlt | heq | hgt
    · have e : u = (v + h) + ((d - h : ℕ) : ZMod n) := by
        rw [hdv]
        push_cast [Nat.cast_sub hlt.le]
        ring
      have h1 := hmin _ _ hu hp
      have h2 : cdist u (v + (h : ZMod n)) ≤ d - h := by
        rw [e]
        exact cdist_add_le' _ _
      omega
    · exfalso
      have e : v + (h : ZMod n) = u := by rw [hdv, heq]; ring
      have := hp v
      rw [e] at this
      linarith
    · have e : v + (h : ZMod n) = u + ((h - d : ℕ) : ZMod n) := by
        rw [hdv]
        push_cast [Nat.cast_sub hgt.le]
        ring
      have h1 := hmin _ _ hu hp
      have h2 : cdist u (v + (h : ZMod n)) ≤ h - d := by
        rw [e]
        exact cdist_add_le _ _
      omega

/-! ## The last radius: a parity bound (gcd(n, a) odd) -/

lemma odd_or_odd_of_odd_gcd {n a : ℕ} (h : Odd (Nat.gcd n a)) : Odd n ∨ Odd a := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := hc
  have h2 : 2 ∣ Nat.gcd n a := Nat.dvd_gcd ⟨k, by omega⟩ ⟨l, by omega⟩
  rw [Nat.odd_iff] at h
  omega

/-- At an extremum t, the vertices t + N and t − N cannot both have the discrepancy of t:
n odd ⇒ t − N = (t + N) + 1 and an increment n·x − a is not zero;
n even, a odd ⇒ t − N = t + N, and n·K = a·N would force a = 2K. -/
lemma no_antipodal_plateau (hE : IsDisc x a E) (ha0 : 0 < a) (han : a < n)
    (hpar : Odd n ∨ Odd a) (t : ZMod n)
    (h1 : E (t + ((n / 2 : ℕ) : ZMod n)) = E t)
    (h2 : E (t - ((n / 2 : ℕ) : ZMod n)) = E t) : False := by
  have ha : (0 : ℝ) < a := by exact_mod_cast ha0
  have han' : (a : ℝ) < n := by exact_mod_cast han
  rcases Nat.even_or_odd n with heven | hodd
  · have hoa : Odd a := by
      rcases hpar with h | h
      · exact absurd h (Nat.not_odd_iff_even.mpr heven)
      · exact h
    have hN : n = n / 2 + n / 2 := by obtain ⟨k, hk⟩ := heven; omega
    have f := disc_fwd hE t (n / 2)
    have hK : ∑ j ∈ range (n / 2), ((n : ℝ) * bval (x (t + (j : ZMod n))) - a)
        = (n : ℝ) * ((∑ j ∈ range (n / 2),
              (if x (t + (j : ZMod n)) then 1 else 0 : ℕ) : ℕ) : ℝ)
          - ((n / 2 : ℕ) : ℝ) * a := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      push_cast
      simp [bval]
    rw [hK, h1, sub_self] at f
    set K := ∑ j ∈ range (n / 2), (if x (t + (j : ZMod n)) then 1 else 0 : ℕ) with hKdef
    have hnq : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) := by
      have : ((n : ℕ) : ℝ) = ((n / 2 + n / 2 : ℕ) : ℝ) := by rw [← hN]
      rw [this]
      push_cast
      ring
    have hNpos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by
      have : 0 < n / 2 := by omega
      exact_mod_cast this
    rw [hnq] at f
    have hz : ((n / 2 : ℕ) : ℝ) * (2 * K - a) = 0 := by linear_combination -f
    have haK : (a : ℝ) = 2 * K := by
      rcases mul_eq_zero.mp hz with h | h
      · linarith
      · linarith
    have haK' : a = 2 * K := by exact_mod_cast haK
    rw [haK'] at hoa
    exact (Nat.not_even_iff_odd.mpr hoa) (even_two_mul K)
  · have e : t - ((n / 2 : ℕ) : ZMod n) = t + ((n / 2 : ℕ) : ZMod n) + 1 := by
      have h0 : ((n / 2 + n / 2 + 1 : ℕ) : ZMod n) = 0 := by
        rw [show n / 2 + n / 2 + 1 = n by obtain ⟨k, hk⟩ := hodd; omega]
        exact ZMod.natCast_self n
      push_cast at h0
      linear_combination -h0
    have hstep := hE (t + ((n / 2 : ℕ) : ZMod n))
    rw [← e, h2, h1, sub_self] at hstep
    cases hx : x (t + ((n / 2 : ℕ) : ZMod n)) <;> simp [bval, hx] at hstep <;>
      linarith

lemma S_last_max (hE : IsDisc x a E) (ha0 : 0 < a) (han : a < n) (hpar : Odd n ∨ Odd a)
    {u : ZMod n} (hu : EMax E u) (hN : 1 ≤ n / 2) : SZ x u (n / 2) ≤ 0 := by
  have hS := S_max hE ha0 han hu (n / 2) hN
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨-, hpos, -⟩ := extreme_bounds (n : ℝ) hnpos _ _ _
    (sub_nonneg.mpr (hu _)) (sub_nonneg.mpr (hu _)) hS
  by_contra hc
  push Not at hc
  obtain ⟨hA, hB⟩ := hpos hc
  exact no_antipodal_plateau hE ha0 han hpar u (by linarith) (by linarith)

lemma S_last_min (hE : IsDisc x a E) (ha0 : 0 < a) (han : a < n) (hpar : Odd n ∨ Odd a)
    {v : ZMod n} (hv : EMin E v) (hN : 1 ≤ n / 2) : SZ x v (n / 2) ≤ 0 := by
  have hS := S_min hE ha0 han hv (n / 2) hN
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨-, hpos, -⟩ := extreme_bounds (n : ℝ) hnpos _ _ _
    (sub_nonneg.mpr (hv _)) (sub_nonneg.mpr (hv _)) hS
  by_contra hc
  push Not at hc
  obtain ⟨hA, hB⟩ := hpos hc
  exact no_antipodal_plateau hE ha0 han hpar v (by linarith) (by linarith)

/-! ## The hypotheses of the certificate for a configuration -/

lemma sum_Icc_split_top (f : ℕ → ℝ) (N : ℕ) (hN : 2 ≤ N) :
    ∑ h ∈ Icc 2 N, f h = ∑ h ∈ Icc 2 (N - 1), f h + f N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel]

/-- Sum over the radii below the antipodal one: the cost without its last term. -/
def low (g : ℕ → ℝ) (x : ZMod n → Bool) (t : ZMod n) : ℝ :=
  ∑ h ∈ Icc 2 (n / 2 - 1), curv g h * partialS x t h

/-- The cost of a move is its low part plus the term of radius `n / 2`, of weight `D`. -/
theorem swap_cost [NeZero n] (hn : 4 ≤ n) (g : ℕ → ℝ) (x : ZMod n → Bool) (t : ZMod n) :
    energy g (swapAt t x) - energy g x
      = low g x t + (g (n / 2 - 1) - g (n / 2)) * partialS x t (n / 2) := by
  rw [energy_swap_formula hn g x t, sum_Icc_split_top _ _ (by omega)]
  unfold low
  congr 1
  · refine Finset.sum_congr rfl (fun h hh => ?_)
    rw [Finset.mem_Icc] at hh
    unfold weight curv
    rw [ite_eq_left (by omega)]
  · unfold weight
    rw [ite_eq_right (lt_irrefl _)]

/-- Facts at a closest pair (maximum `u`, minimum `v`) when the oscillation exceeds one. -/
structure PairFacts [NeZero n] (x : ZMod n → Bool) (u v : ZMod n) (d : ℕ) : Prop where
  two_le : 2 ≤ d
  le_half : d ≤ n / 2
  res : SZ x u d ≤ -1 ∧ SZ x v d ≤ -1
  u1 : ∀ h, 1 ≤ h → SZ x u h ≤ 1
  v1 : ∀ h, 1 ≤ h → SZ x v h ≤ 1
  u2 : ∀ h, 2 ≤ h → 0 < SZ x u h → 2 * d ≤ h ∧ SZ x v (h - d) ≤ -1
  v2 : ∀ h, 2 ≤ h → 0 < SZ x v h → 2 * d ≤ h ∧ SZ x u (h - d) ≤ -1
  u3 : 0 < SZ x u (2 * d) → SZ x v d ≤ -2
  v3 : 0 < SZ x v (2 * d) → SZ x u d ≤ -2

theorem pair_facts [NeZero n] (hE : IsDisc x a E)
    (ha0 : 0 < a) (han : a < n)
    {u v : ZMod n} (hu : EMax E u) (hv : EMin E v) (hR : (n : ℝ) < E u - E v)
    (hmin : ∀ p q, EMax E p → EMin E q → cdist u v ≤ cdist p q) :
    PairFacts x u v (cdist u v) := by
  have hnq : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hRlt : E v < E u := by linarith
  have hd2 := two_le_dist hE ha0 han hR
  have hdN := cdist_le_half u v
  have hdv := cdist_cases u v
  obtain ⟨d, hd⟩ : ∃ d, cdist u v = d := ⟨_, rfl⟩
  rw [hd] at hd2 hdN hdv hmin ⊢
  have Bu := fun (h : ℕ) (hh : 1 ≤ h) => extreme_bounds (n : ℝ) hnq (SZ x u h)
    (E u - E (u + h)) (E u - E (u - h)) (sub_nonneg.mpr (hu _)) (sub_nonneg.mpr (hu _))
    (S_max hE ha0 han hu h hh)
  have Bv := fun (h : ℕ) (hh : 1 ≤ h) => extreme_bounds (n : ℝ) hnq (SZ x v h)
    (E (v + h) - E v) (E (v - h) - E v) (sub_nonneg.mpr (hv _)) (sub_nonneg.mpr (hv _))
    (S_min hE ha0 han hv h hh)
  -- reserved units at radius d (also valid for d = N)
  have hres_any : SZ x u d ≤ -1 ∧ SZ x v d ≤ -1 := by
    rcases hdv with h | h
    · constructor
      · apply (Bu d (by omega)).2.2.1
        rw [← h]
        linarith
      · have e : v - (d : ZMod n) = u := by rw [h]; ring
        apply (Bv d (by omega)).2.2.2.1
        rw [e]
        linarith
    · constructor
      · apply (Bu d (by omega)).2.2.2.1
        rw [← h]
        linarith
      · have e : v + (d : ZMod n) = u := by rw [h]; ring
        apply (Bv d (by omega)).2.2.1
        rw [e]
        linarith
  have hu2 : ∀ h, 2 ≤ h → 0 < SZ x u h → 2 * d ≤ h ∧ SZ x v (h - d) ≤ -1 := by
    intro h h2 hpos
    obtain ⟨hA, hB⟩ := (Bu h (by omega)).2.1 hpos
    have hp : EMax E (u + (h : ZMod n)) := fun p => by linarith [hu p]
    have hm : EMax E (u - (h : ZMod n)) := fun p => by linarith [hu p]
    have h2d := two_d_le_max hdv hmin hRlt hv h (by omega) hp hm
    refine ⟨h2d, ?_⟩
    rcases hdv with hdv | hdv
    · have e : v + ((h - d : ℕ) : ZMod n) = u + (h : ZMod n) := by
        rw [hdv]
        push_cast [Nat.cast_sub (by omega : d ≤ h)]
        ring
      apply (Bv (h - d) (by omega)).2.2.1
      rw [e]
      linarith
    · have e : v - ((h - d : ℕ) : ZMod n) = u - (h : ZMod n) := by
        rw [hdv]
        push_cast [Nat.cast_sub (by omega : d ≤ h)]
        ring
      apply (Bv (h - d) (by omega)).2.2.2.1
      rw [e]
      linarith
  have hv2 : ∀ h, 2 ≤ h → 0 < SZ x v h → 2 * d ≤ h ∧ SZ x u (h - d) ≤ -1 := by
    intro h h2 hpos
    obtain ⟨hA, hB⟩ := (Bv h (by omega)).2.1 hpos
    have hp : EMin E (v + (h : ZMod n)) := fun p => by linarith [hv p]
    have hm : EMin E (v - (h : ZMod n)) := fun p => by linarith [hv p]
    have h2d := two_d_le_min hdv hmin hRlt hu h (by omega) hp hm
    refine ⟨h2d, ?_⟩
    rcases hdv with hdv | hdv
    · have e : u - ((h - d : ℕ) : ZMod n) = v - (h : ZMod n) := by
        rw [hdv]
        push_cast [Nat.cast_sub (by omega : d ≤ h)]
        ring
      apply (Bu (h - d) (by omega)).2.2.2.1
      rw [e]
      linarith
    · have e : u + ((h - d : ℕ) : ZMod n) = v + (h : ZMod n) := by
        rw [hdv]
        push_cast [Nat.cast_sub (by omega : d ≤ h)]
        ring
      apply (Bu (h - d) (by omega)).2.2.1
      rw [e]
      linarith
  -- recouvrement h = 2d
  have hu3 : 0 < SZ x u (2 * d) → SZ x v d ≤ -2 := by
    intro hpos
    obtain ⟨hA, hB⟩ := (Bu (2 * d) (by omega)).2.1 hpos
    rcases hdv with hdv | hdv
    · have e1 : v + (d : ZMod n) = u + ((2 * d : ℕ) : ZMod n) := by
        rw [hdv]; push_cast; ring
      have e2 : v - (d : ZMod n) = u := by rw [hdv]; ring
      apply (Bv d (by omega)).2.2.2.2
      · rw [e1]; linarith
      · rw [e2]; linarith
    · have e1 : v + (d : ZMod n) = u := by rw [hdv]; ring
      have e2 : v - (d : ZMod n) = u - ((2 * d : ℕ) : ZMod n) := by
        rw [hdv]; push_cast; ring
      apply (Bv d (by omega)).2.2.2.2
      · rw [e1]; linarith
      · rw [e2]; linarith
  have hv3 : 0 < SZ x v (2 * d) → SZ x u d ≤ -2 := by
    intro hpos
    obtain ⟨hA, hB⟩ := (Bv (2 * d) (by omega)).2.1 hpos
    rcases hdv with hdv | hdv
    · have e1 : u + (d : ZMod n) = v := by rw [hdv]
      have e2 : u - (d : ZMod n) = v - ((2 * d : ℕ) : ZMod n) := by
        rw [hdv]; push_cast; ring
      apply (Bu d (by omega)).2.2.2.2
      · rw [e1]; linarith
      · rw [e2]; linarith
    · have e1 : u + (d : ZMod n) = v + ((2 * d : ℕ) : ZMod n) := by
        rw [hdv]; push_cast; ring
      have e2 : u - (d : ZMod n) = v := by rw [hdv]
      apply (Bu d (by omega)).2.2.2.2
      · rw [e1]; linarith
      · rw [e2]; linarith
  exact ⟨hd2, hdN, hres_any, fun h hh => (Bu h hh).1, fun h hh => (Bv h hh).1, hu2, hv2, hu3, hv3⟩

lemma T_eq_SZ (x : ZMod n → Bool) (u v : ZMod n) (k : ℕ) :
    T (fun h => partialS x u h + partialS x v h) k
      = ((∑ h ∈ Icc 2 k, (SZ x u h + SZ x v h) : ℤ) : ℝ) := by
  unfold T
  simp only [partialS_eq_SZ]
  push_cast
  rfl

lemma low_add (g : ℕ → ℝ) (x : ZMod n → Bool) (u v : ZMod n) :
    low g x u + low g x v
      = ∑ h ∈ Icc 2 (n / 2 - 1), curv g h * (partialS x u h + partialS x v h) := by
  unfold low
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun h _ => by ring)

/-- Low part of the two costs at a closest pair: at most `-2 c(d)`, or `≤ 0` if `d = n / 2`. -/
theorem low_pair_le [NeZero n] (g : ℕ → ℝ) {u v : ZMod n} {d : ℕ}
    (F : PairFacts x u v d)
    (hcmono : ∀ k, 2 ≤ k → k + 1 < n / 2 → curv g (k + 1) ≤ curv g k)
    (hcpos : ∀ k, 2 ≤ k → k < n / 2 → 0 < curv g k) :
    low g x u + low g x v ≤ if d < n / 2 then -2 * curv g d else 0 := by
  have hd2 := F.two_le
  have hdN := F.le_half
  set M := n / 2 - 1 with hMdef
  have cert := certificate (SZ x u) (SZ x v) d M hd2 (fun h h2 _ => F.u1 h (by omega))
    (fun h h2 _ => F.v1 h (by omega)) (fun h h2 _ => F.u2 h h2) (fun h h2 _ => F.v2 h h2)
    (fun _ => F.u3) (fun _ => F.v3) (fun _ => F.res)
  rw [low_add]
  by_cases hM2 : 2 ≤ M
  · have hab := abel_bound (curv g) (fun h => partialS x u h + partialS x v h) M d 2 hM2 hd2
      (fun k h1 h2 => hcmono k h1 (by omega)) (hcpos M hM2 (by omega)).le (by
        intro k _ hk
        have hc := cert k hk
        rw [T_eq_SZ]
        split_ifs at hc ⊢ <;> exact_mod_cast hc)
    by_cases h : d ≤ M
    · rw [ite_eq_left h] at hab
      rwa [ite_eq_left (by omega)]
    · rw [ite_eq_right h] at hab
      rwa [ite_eq_right (by omega)]
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, ite_eq_right (by omega)]

/-- If moreover both extrema have a positive antipodal term, two more units are lost at
radius `n / 2 - d`. -/
theorem low_pair_le_last [NeZero n] (g : ℕ → ℝ) {u v : ZMod n} {d : ℕ}
    (F : PairFacts x u v d)
    (hcmono : ∀ k, 2 ≤ k → k + 1 < n / 2 → curv g (k + 1) ≤ curv g k)
    (hcpos : ∀ k, 2 ≤ k → k < n / 2 → 0 < curv g k)
    (hu : 0 < SZ x u (n / 2)) (hv : 0 < SZ x v (n / 2)) :
    2 * d ≤ n / 2 ∧
      low g x u + low g x v ≤ -2 * curv g d - 2 * curv g (n / 2 - d) := by
  have hd2 := F.two_le
  have hdN := F.le_half
  have h2d := (F.u2 (n / 2) (by omega) hu).1
  refine ⟨h2d, ?_⟩
  have cert := certificate_last (SZ x u) (SZ x v) d (n / 2) hd2 (fun h h2 _ => F.u1 h (by omega))
    (fun h h2 _ => F.v1 h (by omega)) (fun h h2 _ => F.u2 h h2) (fun h h2 _ => F.v2 h h2)
    (fun _ => F.u3) (fun _ => F.v3) (fun _ => F.res) h2d hu hv
  rw [low_add]
  have hM2 : 2 ≤ n / 2 - 1 := by omega
  have hab := abel_compare (curv g) (fun h => partialS x u h + partialS x v h)
    (fun h => (if h = d then (-2 : ℝ) else 0) + (if h = n / 2 - d then (-2 : ℝ) else 0))
    (n / 2 - 1) hM2
    (fun k h1 h2 => hcmono k h1 (by omega)) (hcpos _ hM2 (by omega)).le (by
      intro k _ hk
      have hc := cert k (by omega)
      rw [T_eq_SZ, T_add, T_single d hd2, T_single (n / 2 - d) (by omega)]
      split_ifs at hc ⊢ <;> exact_mod_cast hc)
  refine hab.trans (le_of_eq ?_)
  simp only [mul_add]
  rw [Finset.sum_add_distrib, sum_mul_single _ d _ hd2 (by omega),
    sum_mul_single _ (n / 2 - d) _ (by omega) (by omega)]
  ring

/-! ## Configurations: the explicit discrepancy -/

/-- F(m) = number of points among the vertices 0, …, m − 1. -/
def Fcum (x : ZMod n → Bool) (m : ℕ) : ℝ := ∑ s ∈ range m, bval (x (s : ZMod n))

/-- Discrepancy multiplied by n: n·e(p) = n·F(p) − a·p. -/
def disc [NeZero n] (x : ZMod n → Bool) (p : ZMod n) : ℝ :=
  (n : ℝ) * Fcum x p.val - (count x : ℝ) * p.val

/-- The discrepancy has the increments stated in `IsDisc`, also across the vertex 0. -/
lemma disc_isDisc [NeZero n] (x : ZMod n → Bool) : IsDisc x (count x) (disc x) := by
  intro p
  have hcount : (count x : ℝ) = Fcum x n := by
    unfold count Fcum
    push_cast
    rw [sum_zmod_eq_sum_range (0 : ZMod n)]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [zero_add]
    simp [bval]
  have hpv := ZMod.val_lt p
  have hp : ((p.val : ℕ) : ZMod n) = p := ZMod.natCast_zmod_val p
  rcases Nat.lt_or_ge (p.val + 1) n with hlt | hge
  · have hv : (p + 1).val = p.val + 1 := by
      have e : p + 1 = ((p.val + 1 : ℕ) : ZMod n) := by push_cast; rw [hp]
      rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    unfold disc Fcum
    rw [hv, Finset.sum_range_succ, hp]
    push_cast
    ring
  · have hpv' : p.val = n - 1 := by omega
    have hp1 : p + 1 = 0 := by
      have e : ((p.val + 1 : ℕ) : ZMod n) = 0 := by
        rw [show p.val + 1 = n by omega]
        exact ZMod.natCast_self n
      push_cast at e
      rwa [hp] at e
    have hF : Fcum x n = Fcum x (n - 1) + bval (x p) := by
      unfold Fcum
      have er : range n = range (n - 1 + 1) := by congr 1; omega
      rw [er, Finset.sum_range_succ, ← hpv', hp]
    have h0 : Fcum x 0 = 0 := by simp [Fcum]
    unfold disc
    rw [hp1, ZMod.val_zero, hpv', hcount, hF, h0]
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
    ring

/-- A closest pair (maximum, minimum) exists. -/
theorem exists_closest_pair [NeZero n] (E : ZMod n → ℝ) :
    ∃ u v : ZMod n, EMax E u ∧ EMin E v ∧
      ∀ p q, EMax E p → EMin E q → cdist u v ≤ cdist p q := by
  classical
  obtain ⟨u0, -, hu0⟩ := Finset.exists_max_image Finset.univ E Finset.univ_nonempty
  obtain ⟨v0, -, hv0⟩ := Finset.exists_min_image Finset.univ E Finset.univ_nonempty
  have hU0 : EMax E u0 := fun p => hu0 p (Finset.mem_univ p)
  have hV0 : EMin E v0 := fun p => hv0 p (Finset.mem_univ p)
  set S := (Finset.univ ×ˢ Finset.univ).filter
    (fun pq : ZMod n × ZMod n => EMax E pq.1 ∧ EMin E pq.2) with hS
  have hne : S.Nonempty := ⟨(u0, v0), by simp [hS, hU0, hV0]⟩
  obtain ⟨⟨u, v⟩, huv, hbest⟩ := Finset.exists_min_image S (fun pq => cdist pq.1 pq.2) hne
  simp only [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at huv
  exact ⟨u, v, huv.1, huv.2, fun p q hp hq => hbest (p, q) (by simp [hS, hp, hq])⟩

end Compensation
