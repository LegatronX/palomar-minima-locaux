module

public import LocalMinima.UnitDiscrepancy

@[expose] public section

/-!
# Descent when the oscillation of the discrepancy is at least one

Either one single move lowers the energy by a definite amount, or `n` and the number of points
are even and a maximum and a minimum of the discrepancy both have a positive antipodal term.
In the second case the two double moves at these places have a very negative total cost.
-/

open Finset EnergySwap

noncomputable section

namespace Compensation

variable {n a : ℕ} {x : ZMod n → Bool} {E : ZMod n → ℝ} {u v : ZMod n}

lemma anti_add_anti (hev : Even n) : anti n + anti n = 0 := by
  unfold anti
  rw [← Nat.cast_add, show n / 2 + n / 2 = n by obtain ⟨k, hk⟩ := hev; omega,
    ZMod.natCast_self]

lemma add_anti_anti (hev : Even n) (t : ZMod n) : t + anti n + anti n = t := by
  linear_combination anti_add_anti hev

lemma sub_anti (hev : Even n) (t : ZMod n) : t - anti n = t + anti n := by
  linear_combination -anti_add_anti hev

/-! ## The cost of a double move -/

lemma swapAt_offset (t : ZMod n) (x : ZMod n → Bool) (k : ℕ) (hk0 : 0 < k) (hk : k + 1 < n) :
    swapAt t x (t + (k : ZMod n)) = x (t + (k : ZMod n)) := by
  obtain ⟨h1, h2⟩ := offset_ne t k hk0 hk
  exact swapAt_apply_of_ne t x _ h2 h1

lemma sig_swapAt_anti (hn : 4 ≤ n) (t : ZMod n) :
    sig (swapAt t x) (t + anti n) = sig x (t + anti n) := by
  have e1 : t + anti n - 1 = t + ((n / 2 - 1 : ℕ) : ZMod n) := by
    unfold anti
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  unfold sig
  rw [e1]
  unfold anti
  rw [swapAt_offset t x _ (by omega) (by omega), swapAt_offset t x _ (by omega) (by omega)]

lemma cpair_swapAt_anti (hn : 4 ≤ n) (t : ZMod n) (j : ℕ) (hj : j + 1 < n / 2) :
    cpair (swapAt t x) (t + anti n) j = cpair x (t + anti n) j := by
  have e1 : t + anti n + (j : ZMod n) = t + ((n / 2 + j : ℕ) : ZMod n) := by
    unfold anti; push_cast; ring
  have e2 : t + anti n - 1 - (j : ZMod n) = t + ((n / 2 - 1 - j : ℕ) : ZMod n) := by
    unfold anti
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  unfold cpair
  rw [e1, e2, swapAt_offset t x _ (by omega) (by omega),
    swapAt_offset t x _ (by omega) (by omega)]

lemma cpair_anti_last (hn : 4 ≤ n) (hev : Even n) (y : ZMod n → Bool) (t : ZMod n) :
    cpair y (t + anti n) (n / 2 - 1) = bval (y (t - 1)) - bval (y t) := by
  have h2 := anti_add_anti hev
  have hc : ((n / 2 - 1 : ℕ) : ZMod n) = anti n - 1 := by
    unfold anti
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e1 : t + anti n + ((n / 2 - 1 : ℕ) : ZMod n) = t - 1 := by
    rw [hc]; linear_combination h2
  have e2 : t + anti n - 1 - ((n / 2 - 1 : ℕ) : ZMod n) = t := by
    rw [hc]; ring
  unfold cpair
  rw [e1, e2]

lemma partialS_swapAt_anti (hn : 4 ≤ n) (t : ZMod n) (h : ℕ) (hh : h < n / 2) :
    partialS (swapAt t x) (t + anti n) h = partialS x (t + anti n) h := by
  unfold partialS
  rw [sig_swapAt_anti hn]
  congr 1
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.mem_Ico] at hj
  exact cpair_swapAt_anti hn t j (by omega)

lemma partialS_swapAt_anti_last (hn : 4 ≤ n) (hev : Even n) (t : ZMod n) :
    partialS (swapAt t x) (t + anti n) (n / 2)
      = partialS x (t + anti n) (n / 2) - 2 * (sig x t * sig x (t + anti n)) := by
  unfold partialS
  rw [sig_swapAt_anti hn]
  have hs : ∀ y : ZMod n → Bool, ∑ j ∈ Ico 1 (n / 2), cpair y (t + anti n) j
      = ∑ j ∈ Ico 1 (n / 2 - 1), cpair y (t + anti n) j
        + (bval (y (t - 1)) - bval (y t)) := by
    intro y
    rw [← cpair_anti_last hn hev y t]
    have e : n / 2 = n / 2 - 1 + 1 := by omega
    conv_lhs => rw [e]
    exact Finset.sum_Ico_succ_top (by omega) _
  rw [hs, hs, swapAt_apply_left, swapAt_apply_right]
  have hc : ∑ j ∈ Ico 1 (n / 2 - 1), cpair (swapAt t x) (t + anti n) j
      = ∑ j ∈ Ico 1 (n / 2 - 1), cpair x (t + anti n) j := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_Ico] at hj
    exact cpair_swapAt_anti hn t j (by omega)
  rw [hc]
  unfold sig
  ring

/-- Cost of two simultaneous antipodal exchanges. -/
theorem dswap_cost [NeZero n] (hn : 4 ≤ n) (hev : Even n) (g : ℕ → ℝ) (x : ZMod n → Bool)
    (t : ZMod n) :
    energy g (swapAt (t + anti n) (swapAt t x)) - energy g x
      = low g x t + low g x (t + anti n)
        + (g (n / 2 - 1) - g (n / 2)) * (partialS x t (n / 2) + partialS x (t + anti n) (n / 2)
          - 2 * (sig x t * sig x (t + anti n))) := by
  have h1 := swap_cost hn g x t
  have h2 := swap_cost hn g (swapAt t x) (t + anti n)
  have hl : low g (swapAt t x) (t + anti n) = low g x (t + anti n) := by
    unfold low
    refine Finset.sum_congr rfl (fun h hh => ?_)
    rw [Finset.mem_Icc] at hh
    rw [partialS_swapAt_anti hn t h (by omega)]
  rw [hl, partialS_swapAt_anti_last hn hev] at h2
  linear_combination h1 + h2

/-! ## The antipodal radius -/

lemma disc_count (hE : IsDisc x a E) (t : ZMod n) (h : ℕ) :
    ∃ K : ℕ, E (t + h) - E t = (n : ℝ) * K - h * (a : ℝ) := by
  refine ⟨∑ j ∈ range h, (if x (t + (j : ZMod n)) then 1 else 0 : ℕ), ?_⟩
  rw [disc_fwd hE, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  push_cast
  simp [bval]

lemma SZ_last_max (hE : IsDisc x a E) (ha0 : 0 < a) (han : a < n) (hu : EMax E u)
    (hn : 4 ≤ n) (hev : Even n) : ∃ K : ℕ, SZ x u (n / 2) = 1 + 2 * K - a := by
  have hnq : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hS := S_max hE ha0 han hu (n / 2) (by omega)
  have hs := sub_anti hev u
  unfold anti at hs
  rw [hs] at hS
  obtain ⟨K, hK⟩ := disc_count hE u (n / 2)
  refine ⟨K, ?_⟩
  have hnn : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) := by
    have : n = 2 * (n / 2) := by obtain ⟨k, hk⟩ := hev; omega
    exact_mod_cast this
  have : ((SZ x u (n / 2) : ℤ) : ℝ) = 1 + 2 * K - a := by
    apply mul_left_cancel₀ hnq.ne'
    rw [hS]
    linear_combination 2 * hK + (a : ℝ) * hnn
  exact_mod_cast this

lemma SZ_last_min (hE : IsDisc x a E) (ha0 : 0 < a) (han : a < n) (hv : EMin E v)
    (hn : 4 ≤ n) (hev : Even n) : ∃ K : ℕ, SZ x v (n / 2) = 1 - 2 * K + a := by
  have hnq : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hS := S_min hE ha0 han hv (n / 2) (by omega)
  have hs := sub_anti hev v
  unfold anti at hs
  rw [hs] at hS
  obtain ⟨K, hK⟩ := disc_count hE v (n / 2)
  refine ⟨K, ?_⟩
  have hnn : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) := by
    have : n = 2 * (n / 2) := by obtain ⟨k, hk⟩ := hev; omega
    exact_mod_cast this
  have : ((SZ x v (n / 2) : ℤ) : ℝ) = 1 - 2 * K + a := by
    apply mul_left_cancel₀ hnq.ne'
    rw [hS]
    linear_combination (-2) * hK - (a : ℝ) * hnn
  exact_mod_cast this

lemma SZ_max_le_one (hE : IsDisc x a E) (ha0 : 0 < a) (han : a < n) (hu : EMax E u)
    (h : ℕ) (hh : 1 ≤ h) : SZ x u h ≤ 1 :=
  (extreme_bounds (n : ℝ) (by exact_mod_cast (by omega : 0 < n)) _ _ _
    (sub_nonneg.mpr (hu _)) (sub_nonneg.mpr (hu _)) (S_max hE ha0 han hu h hh)).1

lemma SZ_min_le_one (hE : IsDisc x a E) (ha0 : 0 < a) (han : a < n) (hv : EMin E v)
    (h : ℕ) (hh : 1 ≤ h) : SZ x v h ≤ 1 :=
  (extreme_bounds (n : ℝ) (by exact_mod_cast (by omega : 0 < n)) _ _ _
    (sub_nonneg.mpr (hv _)) (sub_nonneg.mpr (hv _)) (S_min hE ha0 han hv h hh)).1

/-- At the antipodal radius the two terms have a nonpositive sum, or both are equal to one;
the second case needs `n` and `a` even. -/
lemma last_dichotomy (hE : IsDisc x a E) (ha0 : 0 < a) (han : a < n) (hn : 4 ≤ n)
    (hu : EMax E u) (hv : EMin E v) :
    SZ x u (n / 2) + SZ x v (n / 2) ≤ 0 ∨
      (Even n ∧ Even a ∧ SZ x u (n / 2) = 1 ∧ SZ x v (n / 2) = 1) := by
  rcases Nat.even_or_odd n with hev | hodd
  · obtain ⟨K, hK⟩ := SZ_last_max hE ha0 han hu hn hev
    obtain ⟨K', hK'⟩ := SZ_last_min hE ha0 han hv hn hev
    have h1 := SZ_max_le_one hE ha0 han hu (n / 2) (by omega)
    have h2 := SZ_min_le_one hE ha0 han hv (n / 2) (by omega)
    by_cases h : SZ x u (n / 2) + SZ x v (n / 2) ≤ 0
    · exact Or.inl h
    · refine Or.inr ⟨hev, ?_, by omega, by omega⟩
      have : a = 2 * K := by omega
      rw [this]
      exact even_two_mul K
  · left
    have h1 := S_last_max hE ha0 han (Or.inl hodd) hu (by omega)
    have h2 := S_last_min hE ha0 han (Or.inl hodd) hv (by omega)
    omega

/-- A positive antipodal term means that the antipode is an extremum of the same type. -/
lemma anti_max (hE : IsDisc x a E) (ha0 : 0 < a) (han : a < n) (hn : 4 ≤ n)
    (hu : EMax E u) (hS : 0 < SZ x u (n / 2)) : E (u + anti n) = E u := by
  have h := (extreme_bounds (n : ℝ) (by exact_mod_cast (by omega : 0 < n)) _ _ _
    (sub_nonneg.mpr (hu _)) (sub_nonneg.mpr (hu _))
    (S_max hE ha0 han hu (n / 2) (by omega))).2.1 hS
  unfold anti
  linarith [h.1]

lemma anti_min (hE : IsDisc x a E) (ha0 : 0 < a) (han : a < n) (hn : 4 ≤ n)
    (hv : EMin E v) (hS : 0 < SZ x v (n / 2)) : E (v + anti n) = E v := by
  have h := (extreme_bounds (n : ℝ) (by exact_mod_cast (by omega : 0 < n)) _ _ _
    (sub_nonneg.mpr (hv _)) (sub_nonneg.mpr (hv _))
    (S_min hE ha0 han hv (n / 2) (by omega))).2.1 hS
  unfold anti
  linarith [h.1]

lemma SZ_max_eq_one (hE : IsDisc x a E) (ha0 : 0 < a) (han : a < n) (hn : 4 ≤ n)
    (hev : Even n) (hu : EMax E u) (h : E (u + anti n) = E u) : SZ x u (n / 2) = 1 := by
  have hnq : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hS := S_max hE ha0 han hu (n / 2) (by omega)
  have hs := sub_anti hev u
  unfold anti at hs h
  rw [hs, h] at hS
  have : ((SZ x u (n / 2) : ℤ) : ℝ) = 1 := by
    apply mul_left_cancel₀ hnq.ne'
    rw [hS]; ring
  exact_mod_cast this

lemma SZ_min_eq_one (hE : IsDisc x a E) (ha0 : 0 < a) (han : a < n) (hn : 4 ≤ n)
    (hev : Even n) (hv : EMin E v) (h : E (v + anti n) = E v) : SZ x v (n / 2) = 1 := by
  have hnq : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hS := S_min hE ha0 han hv (n / 2) (by omega)
  have hs := sub_anti hev v
  unfold anti at hs h
  rw [hs, h] at hS
  have : ((SZ x v (n / 2) : ℤ) : ℝ) = 1 := by
    apply mul_left_cancel₀ hnq.ne'
    rw [hS]; ring
  exact_mod_cast this

/-! ## The dichotomy -/

/-- A single move whose cost is at most `-r`. -/
def HasMove [NeZero n] (g : ℕ → ℝ) (x : ZMod n → Bool) (r : ℝ) : Prop :=
  ∃ t : ZMod n, x (t - 1) ≠ x t ∧ energy g (swapAt t x) - energy g x ≤ -r

lemma hasMove_of_pair [NeZero n] (g : ℕ → ℝ) (hE : IsDisc x a E) (ha0 : 0 < a) (han : a < n)
    (hu : EMax E u) (hv : EMin E v) {r : ℝ}
    (h : (energy g (swapAt u x) - energy g x) + (energy g (swapAt v x) - energy g x)
      ≤ -(2 * r)) : HasMove g x r := by
  obtain ⟨h1, h0⟩ := pattern_max hE ha0 han hu
  obtain ⟨h0', h1'⟩ := pattern_min hE ha0 han hv
  by_cases hl : energy g (swapAt u x) - energy g x ≤ -r
  · exact ⟨u, by simp [h1, h0], hl⟩
  · exact ⟨v, by simp [h0', h1'], by linarith⟩

/-- A maximum and a minimum of the discrepancy, both with a positive antipodal term. -/
structure AntipodalPair [NeZero n] (g : ℕ → ℝ) (x : ZMod n → Bool) (a : ℕ) (E : ZMod n → ℝ)
    (u v : ZMod n) (r : ℝ) : Prop where
  even_n : Even n
  even_a : Even a
  max : EMax E u
  min : EMin E v
  osc : (n : ℝ) ≤ E u - E v
  su : SZ x u (n / 2) = 1
  sv : SZ x v (n / 2) = 1
  low_le : low g x u + low g x v ≤ -(2 * r)
  low_anti_le : low g x (u + anti n) + low g x (v + anti n) ≤ -(2 * r)

/-- At a closest pair with a nonpositive antipodal sum, some move gains at least `δ`. -/
lemma hasMove_of_closest [NeZero n] (hn : 4 ≤ n) (g : ℕ → ℝ) (hE : IsDisc x a E)
    (ha0 : 0 < a) (han : a < n)
    (hcmono : ∀ k, 2 ≤ k → k + 1 < n / 2 → curv g (k + 1) ≤ curv g k)
    (hcpos : ∀ k, 2 ≤ k → k < n / 2 → 0 < curv g k)
    (hD : 0 < g (n / 2 - 1) - g (n / 2))
    {δ : ℝ} (hδD : δ ≤ g (n / 2 - 1) - g (n / 2))
    (hδc : ∀ k, 2 ≤ k → k < n / 2 → δ ≤ curv g k)
    (hu : EMax E u) (hv : EMin E v) {d : ℕ} (F : PairFacts x u v d)
    (hle : SZ x u (n / 2) + SZ x v (n / 2) ≤ 0) : HasMove g x δ := by
  have hlow := low_pair_le g F hcmono hcpos
  apply hasMove_of_pair g hE ha0 han hu hv
  rw [swap_cost hn, swap_cost hn, partialS_eq_SZ, partialS_eq_SZ]
  have hle' : ((SZ x u (n / 2) : ℤ) : ℝ) + ((SZ x v (n / 2) : ℤ) : ℝ) ≤ 0 := by
    exact_mod_cast hle
  by_cases hdN : d < n / 2
  · rw [ite_eq_left hdN] at hlow
    have := hδc d F.two_le hdN
    nlinarith
  · rw [ite_eq_right hdN] at hlow
    have hdN' : d = n / 2 := by have := F.le_half; omega
    have h1 := F.res
    rw [hdN'] at h1
    have h2 : ((SZ x u (n / 2) : ℤ) : ℝ) + ((SZ x v (n / 2) : ℤ) : ℝ) ≤ -2 := by
      have : SZ x u (n / 2) + SZ x v (n / 2) ≤ -2 := by omega
      exact_mod_cast this
    nlinarith

theorem dichotomy_gt [NeZero n] (hn : 4 ≤ n) (g : ℕ → ℝ) (hE : IsDisc x a E)
    (ha0 : 0 < a) (han : a < n)
    (hcmono : ∀ k, 2 ≤ k → k + 1 < n / 2 → curv g (k + 1) ≤ curv g k)
    (hcpos : ∀ k, 2 ≤ k → k < n / 2 → 0 < curv g k)
    (hD : 0 < g (n / 2 - 1) - g (n / 2))
    {γ ρ : ℝ} (hγD : γ ≤ g (n / 2 - 1) - g (n / 2))
    (hγc : ∀ k, 2 ≤ k → k < n / 2 → γ ≤ curv g k)
    (hρc : ∀ k, 2 ≤ k → k < n / 2 → ρ ≤ curv g k)
    (hR : ∃ p q, (n : ℝ) < E p - E q) :
    HasMove g x γ ∨ ∃ u v, AntipodalPair g x a E u v ρ := by
  obtain ⟨u, v, hu, hv, hmin⟩ := exists_closest_pair E
  have hRuv : (n : ℝ) < E u - E v := by
    obtain ⟨p, q, hpq⟩ := hR
    linarith [hu p, hv q]
  have F := pair_facts hE ha0 han hu hv hRuv hmin
  have hlow := low_pair_le g F hcmono hcpos
  obtain ⟨d, hd⟩ : ∃ d, cdist u v = d := ⟨_, rfl⟩
  rw [hd] at F hlow
  rcases last_dichotomy hE ha0 han hn hu hv with hle | ⟨hev, hea, hu1, hv1⟩
  · exact Or.inl (hasMove_of_closest hn g hE ha0 han hcmono hcpos hD hγD hγc hu hv F hle)
  · right
    have hdN : d < n / 2 := by
      have := (F.u2 (n / 2) (by omega) (by omega)).1
      have := F.two_le
      omega
    have hρd := hρc d F.two_le hdN
    rw [ite_eq_left hdN] at hlow
    have eu := anti_max hE ha0 han hn hu (by omega)
    have ev := anti_min hE ha0 han hn hv (by omega)
    have hu' : EMax E (u + anti n) := fun p => by rw [eu]; exact hu p
    have hv' : EMin E (v + anti n) := fun p => by rw [ev]; exact hv p
    have hcd : cdist (u + anti n) (v + anti n) = cdist u v := by
      unfold cdist
      rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
    have F' := pair_facts hE ha0 han hu' hv' (by rw [eu, ev]; exact hRuv)
      (by rw [hcd]; exact hmin)
    have hlow' := low_pair_le g F' hcmono hcpos
    rw [hcd, hd, ite_eq_left hdN] at hlow'
    exact ⟨u, v, hev, hea, hu, hv, hRuv.le, hu1, hv1, by linarith, by linarith⟩

/-- At a transition with an even gcd, a positive antipodal term forces `n / 2 ≥ 4`. -/
lemma four_le_half {m J : ℕ} (hev : Even n) (hm2 : 2 ≤ m) (hJ1 : 1 ≤ J) (hhalf : n / 2 = J * m)
    (hn0 : 0 < n) (hR : E u - E (u + m) = (n : ℝ))
    (h : E (u + anti n) = E u ∨ E (u + m + anti n) = E (u + m)) : 4 ≤ n / 2 := by
  have hnq : (0 : ℝ) < n := by exact_mod_cast hn0
  have hJ2 : 2 ≤ J := by
    by_contra hf
    have hJ' : J = 1 := by omega
    have hma : anti n = (m : ZMod n) := by unfold anti; rw [hhalf, hJ', one_mul]
    rcases h with h | h
    · rw [hma] at h; linarith
    · rw [← hma, add_anti_anti hev, hma] at h; linarith
  have := Nat.mul_le_mul hJ2 hm2
  omega

/-- At a transition with an even gcd and a nonpositive antipodal sum, some move gains `γ`. -/
lemma hasMove_of_transition [NeZero n] (hn : 4 ≤ n) (g : ℕ → ℝ) (hE : IsDisc x a E)
    (ha0 : 0 < a) (han : a < n)
    (hcmono : ∀ k, 2 ≤ k → k + 1 < n / 2 → curv g (k + 1) ≤ curv g k)
    (hcpos : ∀ k, 2 ≤ k → k < n / 2 → 0 < curv g k)
    (hD : 0 < g (n / 2 - 1) - g (n / 2))
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγD : γ ≤ g (n / 2 - 1) - g (n / 2))
    (hγc : ∀ k, 2 ≤ k → k < n / 2 → 2 * γ ≤ curv g k)
    {m J : ℕ} (hm : m = n / n.gcd a) (hm2 : 2 ≤ m) (hJ1 : 1 ≤ J) (hN : n = 2 * (J * m))
    (hea : Even a)
    (hu : EMax E u) (hv : EMin E (u + m)) (hR : E u - E (u + m) = (n : ℝ))
    (hle : SZ x u (n / 2) + SZ x (u + m) (n / 2) ≤ 0) : HasMove g x γ := by
  have hev : Even n := ⟨J * m, by omega⟩
  have hhalf : n / 2 = J * m := by omega
  have hbig := four_le_half (E := E) (u := u) hev hm2 hJ1 hhalf (by omega) hR
  apply hasMove_of_pair g hE ha0 han hu hv
  rw [swap_cost hn, swap_cost hn, partialS_eq_SZ, partialS_eq_SZ]
  obtain ⟨K, hK⟩ := SZ_last_max hE ha0 han hu hn hev
  obtain ⟨K', hK'⟩ := SZ_last_min hE ha0 han hv hn hev
  obtain ⟨c, hc⟩ := hea
  have h1 := SZ_max_le_one hE ha0 han hu (n / 2) (by omega)
  have h2 := SZ_min_le_one hE ha0 han hv (n / 2) (by omega)
  by_cases h0 : SZ x u (n / 2) + SZ x (u + m) (n / 2) = 0
  · have h4 : 4 ≤ n / 2 := by
      apply hbig
      rcases (by omega : 0 < SZ x u (n / 2) ∨ 0 < SZ x (u + m) (n / 2)) with h | h
      · exact Or.inl (anti_max hE ha0 han hn hu h)
      · exact Or.inr (anti_min hE ha0 han hn hv h)
    have hlow := Frontiere.low_transition_le g hE ha0 han hm hm2 hu hv hR hJ1 hN hcmono
      (by omega)
    have h0' : ((SZ x u (n / 2) : ℤ) : ℝ) + ((SZ x (u + m) (n / 2) : ℤ) : ℝ) = 0 := by
      exact_mod_cast h0
    rw [h0'] at hlow
    have := hγc (n / 2 - 1) (by omega) (by omega)
    linear_combination hlow + this + (g (n / 2 - 1) - g (n / 2)) * h0'
  · have hm2' : ((SZ x u (n / 2) : ℤ) : ℝ) + ((SZ x (u + m) (n / 2) : ℤ) : ℝ) ≤ -2 := by
      have : SZ x u (n / 2) + SZ x (u + m) (n / 2) ≤ -2 := by omega
      exact_mod_cast this
    have hlow : low g x u + low g x (u + m) ≤ 0 := by
      rw [low_add]
      by_cases h3 : 2 ≤ n / 2 - 1
      · have hab := abel_compare (curv g)
          (fun h => partialS x u h + partialS x (u + m) h) (fun _ => 0) (n / 2 - 1) h3
          (fun k h1 h2 => hcmono k h1 (by omega)) (hcpos _ h3 (by omega)).le (by
            intro k hk _
            have := Frontiere.prefix_nonpos hE ha0 han hm hm2 hu hv hR k (by omega)
            refine this.trans (le_of_eq ?_)
            simp [T])
        simpa using hab
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    nlinarith

theorem dichotomy_eq [NeZero n] (hn : 4 ≤ n) (g : ℕ → ℝ) (hE : IsDisc x a E)
    (ha0 : 0 < a) (han : a < n)
    (hcmono : ∀ k, 2 ≤ k → k + 1 < n / 2 → curv g (k + 1) ≤ curv g k)
    (hcpos : ∀ k, 2 ≤ k → k < n / 2 → 0 < curv g k)
    (hD : 0 < g (n / 2 - 1) - g (n / 2))
    {γ ρ : ℝ} (hγ0 : 0 ≤ γ) (hγD : γ ≤ g (n / 2 - 1) - g (n / 2))
    (hγc : ∀ k, 2 ≤ k → k < n / 2 → 2 * γ ≤ curv g k)
    (hρc : ∀ k, 2 ≤ k → k < n / 2 → ρ ≤ curv g k)
    (hbound : ∀ p q, E p - E q ≤ (n : ℝ)) (hatt : ∃ p q, E p - E q = (n : ℝ)) :
    HasMove g x γ ∨ ∃ u v, AntipodalPair g x a E u v ρ := by
  obtain ⟨p, q, hpq⟩ := hatt
  have hp : EMax E p := fun t => by linarith [hbound t q]
  have hq : EMin E q := fun t => by linarith [hbound p t]
  obtain ⟨m, hm⟩ : ∃ m, m = n / n.gcd a := ⟨_, rfl⟩
  obtain ⟨u, hu, hv, hR⟩ := Frontiere.transition hE ha0 han hm hp hq hpq
  have hnq : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rcases Nat.even_or_odd (n.gcd a) with ⟨J, hJ⟩ | hodd
  · -- even gcd
    have hN : n = 2 * (J * m) := by
      have h := Nat.mul_div_cancel' (Nat.gcd_dvd_left n a)
      rw [← hm, hJ] at h
      linarith
    have hJ1 : 1 ≤ J := by
      by_contra h
      have : J = 0 := by omega
      rw [this] at hN
      omega
    have hm2 : 2 ≤ m := by
      by_contra hf
      have hle := Nat.le_of_dvd ha0 (Nat.gcd_dvd_right n a)
      rw [hJ] at hle
      have : m = 0 ∨ m = 1 := by omega
      rcases this with h | h <;> rw [h] at hN <;> omega
    have hev : Even n := ⟨J * m, by omega⟩
    have hhalf : n / 2 = J * m := by omega
    have hea : Even a := by
      have h2 : 2 ∣ n.gcd a := ⟨J, by omega⟩
      exact (h2.trans (Nat.gcd_dvd_right n a)).elim fun c hc => ⟨c, by omega⟩
    have hbig := four_le_half (E := E) (u := u) hev hm2 hJ1 hhalf (by omega) hR
    rcases last_dichotomy hE ha0 han hn hu hv with hle | ⟨-, -, hu1, hv1⟩
    · exact Or.inl (hasMove_of_transition hn g hE ha0 han hcmono hcpos hD hγ0 hγD hγc hm hm2
        hJ1 hN hea hu hv hR hle)
    · right
      have eu := anti_max hE ha0 han hn hu (by omega)
      have ev := anti_min hE ha0 han hn hv (by omega)
      have h4 := hbig (Or.inl eu)
      have hlow := Frontiere.low_transition_le g hE ha0 han hm hm2 hu hv hR hJ1 hN hcmono
        (by omega)
      have hu' : EMax E (u + anti n) := fun p => by rw [eu]; exact hu p
      have e : u + (m : ZMod n) + anti n = u + anti n + m := by ring
      rw [e] at ev
      have hv' : EMin E (u + anti n + m) := fun p => by rw [ev]; exact hv p
      have hlow' := Frontiere.low_transition_le g hE ha0 han hm hm2 hu' hv'
        (by rw [eu, ev]; exact hR) hJ1 hN hcmono (by omega)
      have hsu' := SZ_max_eq_one hE ha0 han hn hev hu' (by rw [add_anti_anti hev, eu])
      have hsv' := SZ_min_eq_one hE ha0 han hn hev hv' (by
        rw [← e, add_anti_anti hev, e, ev])
      have hc := hρc (n / 2 - 1) (by omega) (by omega)
      rw [hu1, hv1] at hlow
      rw [hsu', hsv'] at hlow'
      push_cast at hlow hlow'
      refine ⟨u, u + m, hev, hea, hu, hv, hR.ge, hu1, hv1, by linarith, ?_⟩
      rw [e]
      linarith
  · -- odd gcd
    left
    obtain ⟨b, hb⟩ := hodd
    obtain ⟨he, -⟩ := Frontiere.boundary_E hn g hE ha0 han hm hb hcmono hcpos hu hv hR
    obtain ⟨hm2, hb1, -, hlt, -⟩ := Frontiere.geometry ha0 han hm hb hR
    apply hasMove_of_pair g hE ha0 han hu hv
    have : 2 ≤ b * m := by
      have := Nat.mul_le_mul hb1 hm2
      omega
    have := hγc (b * m) this hlt
    linarith

/-- **Dichotomy** for an oscillation of the discrepancy at least one. The gain `γ` of the single
move and the bound `ρ` for the antipodal pair can be chosen separately. -/
theorem dichotomy [NeZero n] (hn : 4 ≤ n) (g : ℕ → ℝ) (hE : IsDisc x a E)
    (ha0 : 0 < a) (han : a < n)
    (hcmono : ∀ k, 2 ≤ k → k + 1 < n / 2 → curv g (k + 1) ≤ curv g k)
    (hcpos : ∀ k, 2 ≤ k → k < n / 2 → 0 < curv g k)
    (hD : 0 < g (n / 2 - 1) - g (n / 2))
    {γ ρ : ℝ} (hγ0 : 0 ≤ γ) (hγD : γ ≤ g (n / 2 - 1) - g (n / 2))
    (hγc : ∀ k, 2 ≤ k → k < n / 2 → 2 * γ ≤ curv g k)
    (hρc : ∀ k, 2 ≤ k → k < n / 2 → ρ ≤ curv g k)
    (hR : ∃ p q, (n : ℝ) ≤ E p - E q) :
    HasMove g x γ ∨ ∃ u v, AntipodalPair g x a E u v ρ := by
  by_cases hgt : ∃ p q, (n : ℝ) < E p - E q
  · exact dichotomy_gt hn g hE ha0 han hcmono hcpos hD hγD
      (fun k h1 h2 => by linarith [hγc k h1 h2]) hρc hgt
  · push Not at hgt
    obtain ⟨p, q, hpq⟩ := hR
    exact dichotomy_eq hn g hE ha0 han hcmono hcpos hD hγ0 hγD hγc hρc hgt
      ⟨p, q, le_antisymm (hgt p q) hpq⟩

/-- In the second case, one of the two double moves gains at least `2 δ`. -/
theorem AntipodalPair.double_move [NeZero n] (hn : 4 ≤ n) {g : ℕ → ℝ} {r : ℝ}
    (hE : IsDisc x a E) (ha0 : 0 < a) (han : a < n) (P : AntipodalPair g x a E u v r) :
    ∃ t : ZMod n, x (t - 1) ≠ x t ∧ x (t - 1 + anti n) = x (t - 1) ∧ x (t + anti n) = x t ∧
      energy g (swapAt (t + anti n) (swapAt t x)) - energy g x ≤ -(2 * r) := by
  have hev := P.even_n
  have eu := anti_max hE ha0 han hn P.max (by rw [P.su]; norm_num)
  have ev := anti_min hE ha0 han hn P.min (by rw [P.sv]; norm_num)
  have hu' : EMax E (u + anti n) := fun p => by rw [eu]; exact P.max p
  have hv' : EMin E (v + anti n) := fun p => by rw [ev]; exact P.min p
  obtain ⟨a1, a0⟩ := pattern_max hE ha0 han P.max
  obtain ⟨a1', a0'⟩ := pattern_max hE ha0 han hu'
  obtain ⟨b0, b1⟩ := pattern_min hE ha0 han P.min
  obtain ⟨b0', b1'⟩ := pattern_min hE ha0 han hv'
  have hsu' := SZ_max_eq_one hE ha0 han hn hev hu' (by rw [add_anti_anti hev, eu])
  have hsv' := SZ_min_eq_one hE ha0 han hn hev hv' (by rw [add_anti_anti hev, ev])
  have cu := dswap_cost hn hev g x u
  have cv := dswap_cost hn hev g x v
  rw [partialS_eq_SZ, partialS_eq_SZ, P.su, hsu', sig_of_10 x u a1 a0,
    sig_of_10 x _ a1' a0'] at cu
  rw [partialS_eq_SZ, partialS_eq_SZ, P.sv, hsv', sig_of_01 x v b0 b1,
    sig_of_01 x _ b0' b1'] at cv
  have h1 := P.low_le
  have h2 := P.low_anti_le
  push_cast at cu cv
  have e : ∀ t : ZMod n, t - 1 + anti n = t + anti n - 1 := fun t => by ring
  by_cases hl : energy g (swapAt (u + anti n) (swapAt u x)) - energy g x ≤ -(2 * r)
  · exact ⟨u, by simp [a1, a0], by rw [e, a1', a1], by rw [a0', a0], hl⟩
  · refine ⟨v, by simp [b0, b1], by rw [e, b0', b0], by rw [b1', b1], ?_⟩
    linarith

end Compensation
