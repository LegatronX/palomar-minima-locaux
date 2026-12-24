module

public import LocalMinima.Global
public import LocalMinima.Folding

@[expose] public section

/-!
# Local minimizers of oscillation at least one, for an even gcd

* Complementing a configuration keeps all costs and exchanges maxima and minima.
* At a local minimizer of oscillation one, the sequence of extrema is invariant under the
  antipodal shift.
* Hence the lower bounds on `D` used in Theorem 1.5.
-/

open Finset

noncomputable section

namespace Compensation

open EnergySwap

variable {n a : ℕ} {x : ZMod n → Bool} {E : ZMod n → ℝ} {u v : ZMod n}

/-! ## Complement -/

/-- The complementary configuration. -/
def comp (x : ZMod n → Bool) : ZMod n → Bool := fun p => !(x p)

lemma bval_not (b : Bool) : bval (!b) = 1 - bval b := by cases b <;> simp [bval]

lemma comp_isDisc (hE : IsDisc x a E) (han : a ≤ n) :
    IsDisc (comp x) (n - a) (fun p => -E p) := by
  intro p
  have h := hE p
  unfold comp
  rw [bval_not, Nat.cast_sub han]
  linarith

lemma comp_partialS (t : ZMod n) (h : ℕ) : partialS (comp x) t h = partialS x t h := by
  unfold partialS sig cpair comp
  simp only [bval_not]
  have : ∀ j ∈ Ico 1 h, (1 - bval (x (t + (j : ZMod n))) - (1 - bval (x (t - 1 - (j : ZMod n)))))
      = -(bval (x (t + (j : ZMod n))) - bval (x (t - 1 - (j : ZMod n)))) := fun j _ => by ring
  rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib]
  ring

lemma comp_low (g : ℕ → ℝ) (t : ZMod n) : low g (comp x) t = low g x t := by
  unfold low
  exact Finset.sum_congr rfl (fun h _ => by rw [comp_partialS])

lemma comp_SZ (t : ZMod n) (h : ℕ) : SZ (comp x) t h = SZ x t h := by
  have := comp_partialS (x := x) t h
  rw [partialS_eq_SZ, partialS_eq_SZ] at this
  exact_mod_cast this

/-- No move lowers the energy, in terms of costs. -/
def Stuck [NeZero n] (g : ℕ → ℝ) (x : ZMod n → Bool) : Prop :=
  ∀ t : ZMod n, x (t - 1) ≠ x t →
    0 ≤ low g x t + (g (n / 2 - 1) - g (n / 2)) * partialS x t (n / 2)

lemma stuck_of_weak [NeZero n] (hn : 4 ≤ n) {g : ℕ → ℝ} (h : Optimalite.IsWeakMin g x) :
    Stuck g x := by
  intro t ht
  rw [← swap_cost hn]
  linarith [h t ht]

lemma Stuck.comp [NeZero n] {g : ℕ → ℝ} (h : Stuck g x) : Stuck g (comp x) := by
  intro t ht
  rw [comp_low, comp_partialS]
  apply h t
  intro he
  apply ht
  unfold Compensation.comp
  rw [he]

lemma Stuck.not_hasMove [NeZero n] (hn : 4 ≤ n) {g : ℕ → ℝ} (h : Stuck g x) {r : ℝ}
    (hr : 0 < r) : ¬ HasMove g x r := by
  rintro ⟨t, h1, h2⟩
  rw [swap_cost hn] at h2
  linarith [h t h1]

/-! ## Invariance under the antipodal shift -/

/-- Common data: a stuck configuration of oscillation one, with even gcd `2 J`. -/
structure GridData [NeZero n] (g : ℕ → ℝ) (x : ZMod n → Bool) (a : ℕ) (E : ZMod n → ℝ)
    (m J : ℕ) (u : ZMod n) : Prop where
  hn : 4 ≤ n
  hg : Optimalite.H1 n g
  hE : IsDisc x a E
  ha0 : 0 < a
  han : a < n
  hm : m = n / n.gcd a
  hm2 : 2 ≤ m
  hJ1 : 1 ≤ J
  hN : n = 2 * (J * m)
  hea : Even a
  hu : EMax E u
  hv : EMin E (u + m)
  hR : E u - E (u + m) = (n : ℝ)
  stuck : Stuck g x

lemma transition_anti [NeZero n] (hn : 4 ≤ n) {g : ℕ → ℝ} (hg : Optimalite.H1 n g)
    (hE : IsDisc x a E) (ha0 : 0 < a) (han : a < n) {m J : ℕ} (hm : m = n / n.gcd a)
    (hm2 : 2 ≤ m) (hJ1 : 1 ≤ J) (hN : n = 2 * (J * m)) (hea : Even a) (hs : Stuck g x)
    {t : ZMod n} (hu : EMax E t) (hv : EMin E (t + m)) (hR : E t - E (t + m) = (n : ℝ)) :
    E (t + anti n) = E t ∧ E (t + m + anti n) = E (t + m) := by
  rcases last_dichotomy hE ha0 han hn hu hv with hle | ⟨-, -, h1, h2⟩
  · exfalso
    have h0 := hg.delta_pos
    exact hs.not_hasMove hn (r := Optimalite.delta n g / 2) (by linarith)
      (hasMove_of_transition hn g hE ha0 han hg.c_mono hg.c_pos hg.D_pos (by linarith)
        (by linarith [Optimalite.delta_le_D (n := n) g])
        (fun k h1 h2 => by linarith [hg.delta_le_c k h1 h2]) hm hm2 hJ1 hN hea hu hv hR hle)
  · exact ⟨anti_max hE ha0 han hn hu (by omega), anti_min hE ha0 han hn hv (by omega)⟩

variable {m J : ℕ} {g : ℕ → ℝ}

lemma gcd_compl (han : a ≤ n) : n.gcd (n - a) = n.gcd a := by
  have h := Nat.gcd_self_sub_right han
  exact h

/-- The complement of the data, with the roles of maxima and minima exchanged. -/
lemma transition_anti' [NeZero n] (G : GridData g x a E m J u) {t : ZMod n}
    (hv : EMin E t) (hu : EMax E (t + m)) (hR : E (t + m) - E t = (n : ℝ)) :
    E (t + anti n) = E t ∧ E (t + m + anti n) = E (t + m) := by
  have han := G.han
  have ha0 := G.ha0
  have hea' : Even (n - a) := by
    obtain ⟨c, hc⟩ := G.hea
    have := G.hN
    exact ⟨J * m - c, by omega⟩
  have h := transition_anti (E := fun p => -E p) G.hn G.hg (comp_isDisc G.hE han.le)
    (by omega) (by omega) (by rw [gcd_compl han.le]; exact G.hm) G.hm2 G.hJ1 G.hN hea' G.stuck.comp
    (t := t) (fun p => neg_le_neg (hv p)) (fun p => neg_le_neg (hu p)) (by
      show -E t - -E (t + m) = (n : ℝ)
      linarith)
  exact ⟨neg_injective h.1, neg_injective h.2⟩

lemma GridData.even_n [NeZero n] (G : GridData g x a E m J u) : Even n :=
  ⟨J * m, by have := G.hN; omega⟩

lemma GridData.half [NeZero n] (G : GridData g x a E m J u) : n / 2 = J * m := by
  have := G.hN; omega

/-- Every grid point is a maximum or a minimum. -/
lemma GridData.grid_type [NeZero n] (G : GridData g x a E m J u) (i : ℕ) :
    E (u + ((i * m : ℕ) : ZMod n)) = E u ∨ E (u + ((i * m : ℕ) : ZMod n)) = E (u + m) :=
  (Frontiere.grid_extremes G.hE G.ha0 G.han G.hm G.hu G.hv G.hR (i * m)).mp (dvd_mul_left _ _)

lemma GridData.anti_eq [NeZero n] (G : GridData g x a E m J u) :
    anti n = ((J * m : ℕ) : ZMod n) := by unfold anti; rw [G.half]

/-- **Antipodal invariance** of the grid of extrema. -/
theorem GridData.anti_grid [NeZero n] (G : GridData g x a E m J u) (i : ℕ) :
    E (u + ((i * m : ℕ) : ZMod n) + anti n) = E (u + ((i * m : ℕ) : ZMod n)) := by
  have hnq : (0 : ℝ) < n := by have := G.hn; exact_mod_cast (by omega : 0 < n)
  have hev := G.even_n
  have hR := G.hR
  -- a change between two consecutive grid points is a transition
  have step : ∀ k : ℕ, E (u + ((k * m : ℕ) : ZMod n)) ≠ E (u + (((k + 1) * m : ℕ) : ZMod n)) →
      E (u + ((k * m : ℕ) : ZMod n) + anti n) = E (u + ((k * m : ℕ) : ZMod n)) ∧
      E (u + (((k + 1) * m : ℕ) : ZMod n) + anti n) = E (u + (((k + 1) * m : ℕ) : ZMod n)) := by
    intro k hk
    have e : u + (((k + 1) * m : ℕ) : ZMod n) = u + ((k * m : ℕ) : ZMod n) + m := by
      push_cast; ring
    rw [e] at hk ⊢
    have h1 := G.grid_type k
    have h2 := G.grid_type (k + 1)
    rw [e] at h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hk
    · exact transition_anti G.hn G.hg G.hE G.ha0 G.han G.hm G.hm2 G.hJ1 G.hN G.hea G.stuck
        (fun p => by rw [h1]; exact G.hu p) (fun p => by rw [h2]; exact G.hv p)
        (by rw [h1, h2]; exact hR)
    · exact transition_anti' G (fun p => by rw [h1]; exact G.hv p)
        (fun p => by rw [h2]; exact G.hu p) (by rw [h1, h2]; exact hR)
    · exact absurd (h1.trans h2.symm) hk
  induction i with
  | zero =>
    have h := (transition_anti G.hn G.hg G.hE G.ha0 G.han G.hm G.hm2 G.hJ1 G.hN G.hea G.stuck
      G.hu G.hv G.hR).1
    simpa using h
  | succ i ih =>
    by_cases hc : E (u + ((i * m : ℕ) : ZMod n)) = E (u + (((i + 1) * m : ℕ) : ZMod n))
    · by_contra hne
      have e1 : ∀ k : ℕ, u + ((k * m : ℕ) : ZMod n) + anti n
          = u + (((k + J) * m : ℕ) : ZMod n) := by
        intro k
        rw [G.anti_eq]; push_cast; ring
      have h := step (i + J) (by
        rw [← e1 i, ih, hc]
        intro h
        apply hne
        rw [e1 (i + 1), show i + 1 + J = i + J + 1 by omega]
        exact h.symm)
      have h2 := h.2
      rw [show i + J + 1 = i + 1 + J by omega, ← e1 (i + 1), add_anti_anti hev] at h2
      exact hne h2.symm
    · exact (step i hc).2

/-- Grid points to the left of `u`. -/
lemma GridData.neg_grid [NeZero n] (G : GridData g x a E m J u) {j : ℕ} (hj : j ≤ 2 * J) :
    u - ((j * m : ℕ) : ZMod n) = u + (((2 * J - j) * m : ℕ) : ZMod n) := by
  have h0 : ((2 * (J * m) : ℕ) : ZMod n) = 0 := by rw [← G.hN, ZMod.natCast_self]
  have h1 : (2 * J - j) * m + j * m = 2 * (J * m) := by
    rw [← add_mul, Nat.sub_add_cancel hj]; ring
  have h2 : (((2 * J - j) * m : ℕ) : ZMod n) + ((j * m : ℕ) : ZMod n) = 0 := by
    rw [← Nat.cast_add, h1, h0]
  linear_combination -h2

/-! ## The bound at a transition -/

/-- **Oscillation one, even gcd.** At a local minimizer, under (H1) and convexity of `c`,
`2 D ≥ c(⌊N/2⌋) + c(⌈N/2⌉)`. -/
theorem GridData.two_D_ge [NeZero n] (G : GridData g x a E m J u)
    (hconv : ∀ h, 3 ≤ h → h + 2 ≤ n / 2 → 2 * curv g h ≤ curv g (h - 1) + curv g (h + 1)) :
    curv g (n / 2 / 2) + curv g ((n / 2 + 1) / 2) ≤ 2 * (g (n / 2 - 1) - g (n / 2)) := by
  have hnq : (0 : ℝ) < n := by have := G.hn; exact_mod_cast (by omega : 0 < n)
  have hev := G.even_n
  have hhalf := G.half
  obtain ⟨eu, ev⟩ := transition_anti G.hn G.hg G.hE G.ha0 G.han G.hm G.hm2 G.hJ1 G.hN G.hea
    G.stuck G.hu G.hv G.hR
  have h4 := four_le_half (E := E) (u := u) hev G.hm2 G.hJ1 hhalf (by have := G.hn; omega) G.hR
    (Or.inl eu)
  have su := SZ_max_eq_one G.hE G.ha0 G.han G.hn hev G.hu eu
  have sv := SZ_min_eq_one G.hE G.ha0 G.han G.hn hev G.hv ev
  -- partial sums, multiplied by `n`
  have hT : ∀ k, (n : ℝ) * T (fun h => partialS x u h + partialS x (u + m) h) k
      = E (u - (((k / m) * m : ℕ) : ZMod n)) - E (u + m + (((k / m) * m : ℕ) : ZMod n)) - n := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hR := G.hR
      simp only [Nat.zero_div, zero_mul, Nat.cast_zero, sub_zero, add_zero]
      rw [show T (fun h => partialS x u h + partialS x (u + m) h) 0 = 0 by simp [T]]
      linarith
    · exact Frontiere.prefix_eq G.hE G.ha0 G.han G.hm G.hm2 G.hu G.hv G.hR k hk
  have hbound := folded_bound (curv g) (fun h => partialS x u h + partialS x (u + m) h) (n / 2) h4
    hconv (by
      intro k _
      apply le_of_mul_le_mul_left _ hnq
      rw [hT, mul_zero]
      have hR := G.hR
      linarith [G.hu (u - (((k/m)*m : ℕ) : ZMod n)), G.hv (u + m + (((k/m)*m : ℕ) : ZMod n))])
    (by
      intro k hk
      have hm0 : 0 < m := by have := G.hm2; omega
      -- blocks `j = k / m` and `J - 1 - j`
      obtain ⟨j, hj⟩ : ∃ j, k / m = j := ⟨_, rfl⟩
      have hkj : j * m ≤ k ∧ k < (j + 1) * m := by
        rw [← hj]
        refine ⟨Nat.div_mul_le_self k m, ?_⟩
        have := Nat.lt_div_mul_add hm0 (a := k)
        rw [add_mul, one_mul]; exact this
      have hjJ : j < J := by
        by_contra h
        have := Nat.mul_le_mul_right m (by omega : J ≤ j)
        omega
      obtain ⟨j', hj'⟩ : ∃ j', J = j + 1 + j' := ⟨J - 1 - j, by omega⟩
      have hexp : J * m = (j + 1) * m + j' * m := by rw [hj', add_mul]
      have hexp2 : (j + 1) * m = j * m + m := by ring
      have hdiv : (n / 2 - 1 - k) / m = j' := by
        apply Nat.div_eq_of_lt_le
        · omega
        · rw [add_mul, one_mul]; omega
      have h1 := hT k
      have h2 := hT (n / 2 - 1 - k)
      rw [hj] at h1
      rw [hdiv] at h2
      have h3 := G.anti_grid (j + 1)
      have h5 := G.anti_grid (2 * J - j)
      rw [← G.neg_grid (by omega)] at h5
      have e1 : u - ((j' * m : ℕ) : ZMod n) = u + (((j + 1) * m : ℕ) : ZMod n) + anti n := by
        rw [← sub_anti hev, G.anti_eq, hexp]; push_cast; ring
      have e2 : u + m + ((j' * m : ℕ) : ZMod n) = u - ((j * m : ℕ) : ZMod n) + anti n := by
        rw [G.anti_eq, hexp]; push_cast; ring
      have e3 : u + m + ((j * m : ℕ) : ZMod n) = u + (((j + 1) * m : ℕ) : ZMod n) := by
        push_cast; ring
      rw [e1, e2, h3, h5] at h2
      rw [e3] at h1
      apply mul_left_cancel₀ hnq.ne'
      linear_combination h1 + h2)
  rw [← low_add] at hbound
  obtain ⟨a1, a0⟩ := pattern_max G.hE G.ha0 G.han G.hu
  obtain ⟨b0, b1⟩ := pattern_min G.hE G.ha0 G.han G.hv
  have h1 := G.stuck u (by simp [a1, a0])
  have h2 := G.stuck (u + m) (by simp [b0, b1])
  rw [partialS_eq_SZ, su] at h1
  rw [partialS_eq_SZ, sv] at h2
  push_cast at h1 h2
  linarith

end Compensation
