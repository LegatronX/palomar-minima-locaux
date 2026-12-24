module

public import LocalMinima.LargeDiscrepancy

@[expose] public section

open Finset EnergySwap
noncomputable section

namespace Compensation
namespace Frontiere
variable {n a m : ℕ} {x : ZMod n → Bool} {E : ZMod n → ℝ} {u v : ZMod n}

/-- Congruence of the discrepancies. -/
lemma grid_dvd (hE : IsDisc x a E) (t : ZMod n) (h : ℕ) :
    n ∣ h * a ↔ ∃ z : ℤ, E (t+h) - E t = (n : ℝ) * z := by
  let K := ∑ j ∈ range h, (if x (t + (j : ZMod n)) then 1 else 0 : ℕ)
  have f : E (t+h) - E t = (n : ℝ) * K - h * (a : ℝ) := by
    rw [disc_fwd hE, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    unfold K
    push_cast
    simp [bval]
  constructor
  · rintro ⟨k,hk⟩
    have he : (h : ℝ) * a = (n : ℝ) * k := by exact_mod_cast hk
    refine ⟨(K : ℤ) - k, ?_⟩
    push_cast
    rw [f, he]
    ring
  · rintro ⟨z,hz⟩
    have he : (h : ℝ) * a = (n : ℝ) * ((K : ℝ) - z) := by linarith
    have hi : (n : ℤ) ∣ (h : ℤ) * a := ⟨(K : ℤ) - z, by exact_mod_cast he⟩
    exact_mod_cast hi

lemma period_dvd (ha : 0 < a) (han : a < n) (h : ℕ) :
    n / n.gcd a ∣ h ↔ n ∣ h * a := by
  let L := n.gcd a
  have hL : 0 < L := Nat.gcd_pos_of_pos_left a (by omega)
  have hn : L * (n / L) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n a)
  have ha' : L * (a / L) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_right n a)
  have he : L * (n / L) ∣ L * (a / L * h) ↔ n ∣ h * a := by
    rw [← mul_assoc, hn, ha', mul_comm a h]
  rw [← he, Nat.mul_dvd_mul_iff_left hL]
  exact ⟨fun hd => dvd_mul_of_dvd_right hd _, fun hd =>
    (Nat.coprime_div_gcd_div_gcd hL).dvd_of_dvd_mul_left hd⟩


lemma grid_extremes (hE : IsDisc x a E) (ha : 0 < a) (han : a < n)
    (hm : m = n / n.gcd a) (hu : EMax E u) (hv : EMin E v)
    (hR : E u - E v = (n : ℝ)) (h : ℕ) :
    m ∣ h ↔ E (u+h) = E u ∨ E (u+h) = E v := by
  rw [hm, period_dvd ha han, grid_dvd hE u h]
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  constructor
  · rintro ⟨z,hz⟩
    have hz1 : (z : ℝ) ≤ 0 := by
      apply le_of_mul_le_mul_left _ hn
      linarith [hu (u+h)]
    have hz2 : (-1 : ℝ) ≤ z := by
      apply le_of_mul_le_mul_left _ hn
      linarith [hv (u+h)]
    have h1 : z ≤ 0 := by exact_mod_cast hz1
    have h2 : -1 ≤ z := by exact_mod_cast hz2
    rcases (show z = 0 ∨ z = -1 by omega) with rfl|rfl
    · left; push_cast at hz; linarith
    · right; push_cast at hz; linarith
  · rintro (h1 | h1)
    · exact ⟨0, by rw [h1]; simp⟩
    · exact ⟨-1, by rw [h1]; push_cast; linarith⟩

lemma transition [NeZero n] (hE : IsDisc x a E) (ha : 0 < a) (han : a < n)
    (hm : m = n / n.gcd a) (hu : EMax E u) (hv : EMin E v)
    (hR : E u - E v = (n : ℝ)) :
    ∃ t : ZMod n, EMax E t ∧ EMin E (t+m) ∧ E t - E (t+m) = (n : ℝ) := by
  have hg := grid_extremes hE ha han hm hu hv hR
  have hd : u + ((v-u).val : ZMod n) = v := by rw [ZMod.natCast_zmod_val]; abel
  have hdv : m ∣ (v-u).val := (hg _).mpr (Or.inr (by rw [hd]))
  by_contra hnone
  have allmax : ∀ q : ℕ, E (u + ((m*q : ℕ) : ZMod n)) = E u := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rcases (hg (m*(q+1))).mp (dvd_mul_right _ _) with e|e
      · exact e
      · rw [Nat.mul_succ, Nat.cast_add, ← add_assoc] at e
        exfalso
        apply hnone
        refine ⟨u + ((m*q : ℕ) : ZMod n), ?_, ?_, ?_⟩
        · intro p; rw [ih]; exact hu p
        · intro p; rw [e]; exact hv p
        · rw [ih, e, hR]
  obtain ⟨q,hq⟩ := hdv
  rw [hq] at hd
  have he := allmax q
  rw [hd] at he
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  linarith


lemma int_zero {s : ℤ} (hn : (0 : ℝ) < n)
    (lo : -(n : ℝ) < n * (s : ℝ)) (hi : (n : ℝ) * s < n) : s = 0 := by
  have h1 : (-1 : ℝ) < s := by apply lt_of_mul_lt_mul_left _ hn.le; linarith
  have h2 : (s : ℝ) < 1 := by apply lt_of_mul_lt_mul_left _ hn.le; linarith
  have h3 : -1 < s := by exact_mod_cast h1
  have h4 : s < 1 := by exact_mod_cast h2
  omega

lemma off_grid (hE : IsDisc x a E) (ha : 0 < a) (han : a < n)
    (hm : m = n / n.gcd a) (hu : EMax E u) (hv : EMin E (u+m))
    (hR : E u - E (u+m) = (n : ℝ)) (h : ℕ) (hh : 1 ≤ h) (hd : ¬ m ∣ h) :
    partialS x u h = 0 ∧ partialS x (u+m) h = 0 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hg := grid_extremes hE ha han hm hu hv hR
  have strict : ∀ k : ℕ, ¬ m ∣ k → E (u+m) < E (u+k) ∧ E (u+k) < E u := by
    intro k hk
    have ne := mt (hg k).mpr hk
    exact ⟨lt_of_le_of_ne (hv _) (fun e => ne (.inr e.symm)),
      lt_of_le_of_ne (hu _) (fun e => ne (.inl e))⟩
  obtain ⟨l1,r1⟩ := strict h hd
  have hm' : ¬ m ∣ m + h := fun H => hd ((Nat.dvd_add_iff_right (Nat.dvd_refl m)).mpr H)
  have h2 := strict (m+h) hm'
  rw [Nat.cast_add, ← add_assoc] at h2
  obtain ⟨l2,r2⟩ := h2
  have su := S_max hE ha han hu h hh
  have sv := S_min hE ha han hv h hh
  have zu : SZ x u h = 0 := by
    apply int_zero hn
    · linarith [hv (u-h)]
    · linarith [hu (u-h)]
  have zv : SZ x (u+m) h = 0 := by
    apply int_zero hn
    · linarith [hu (u+m-h)]
    · linarith [hv (u+m-h)]
  simp only [partialS_eq_SZ, zu, zv, Int.cast_zero, and_self]


/-- T(k) = P(-j) - P(j+1) - 1, j = k / m. Keep the factor n. -/
lemma prefix_eq (hE : IsDisc x a E) (ha : 0 < a) (han : a < n)
    (hm : m = n / n.gcd a) (hm2 : 2 ≤ m) (hu : EMax E u) (hv : EMin E (u+m))
    (hR : E u - E (u+m) = (n : ℝ)) (k : ℕ) (hk : 1 ≤ k) :
    (n : ℝ) * T (fun h => partialS x u h + partialS x (u+m) h) k =
    E (u - (((k/m)*m : ℕ) : ZMod n)) - E (u+m + (((k/m)*m : ℕ) : ZMod n)) - n := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Nat.div_eq_of_lt (show 1 < m by omega)]
    simp [T, hR]
  | succ k hk ih =>
    rw [T_succ _ k (by omega)]
    by_cases hd : m ∣ k+1
    · have eq : (k/m)*m + m = k+1 := by
        have f := Nat.div_mul_cancel hd
        rw [Nat.succ_div_of_dvd hd, Nat.add_mul, one_mul] at f
        exact f
      have he : ((k+1 : ℕ) : ZMod n) = (((k/m)*m : ℕ) : ZMod n) + m := by
        exact_mod_cast congrArg (fun j : ℕ => (j : ZMod n)) eq.symm
      have su := S_max hE ha han hu (k+1) (by omega)
      have sv := S_min hE ha han hv (k+1) (by omega)
      rw [← partialS_eq_SZ] at su sv
      have e1 : u + ((k+1 : ℕ) : ZMod n) = u+m + (((k/m)*m : ℕ) : ZMod n) := by
        rw [he]; abel
      have e2 : u+m - ((k+1 : ℕ) : ZMod n) = u - (((k/m)*m : ℕ) : ZMod n) := by
        rw [he]; abel
      rw [e1] at su
      rw [e2] at sv
      rw [Nat.div_mul_cancel hd, mul_add, ih, mul_add]
      linarith
    · obtain ⟨z1,z2⟩ := off_grid hE ha han hm hu hv hR (k+1) (by omega) hd
      rw [Nat.succ_div_of_not_dvd hd, z1, z2, add_zero, add_zero, ih]


lemma geometry (ha : 0 < a) (han : a < n) (hm : m = n / n.gcd a)
    {b : ℕ} (hb : n.gcd a = 2*b+1) (hR : E u - E (u+m) = (n : ℝ)) :
    2 ≤ m ∧ 1 ≤ b ∧ n = (2*b+1)*m ∧ b*m < n/2 ∧ n/2 < (b+1)*m := by
  have hn : n = (2*b+1)*m := by
    rw [hm, ← hb]
    exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left n a)).symm
  have hl := Nat.le_of_dvd ha (Nat.gcd_dvd_right n a)
  have hm2 : 2 ≤ m := by
    by_contra! hf
    rcases (show m = 0 ∨ m = 1 by omega) with h|h <;> rw [h] at hn <;> simp at hn <;> omega
  have hb1 : 1 ≤ b := by
    by_contra! hf
    have hm' : m = n := by rw [show b=0 by omega] at hn; simpa using hn.symm
    rw [hm', ZMod.natCast_self, add_zero, sub_self] at hR
    have hnq : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    linarith
  refine ⟨hm2,hb1,hn,?_⟩
  rw [add_mul, one_mul, mul_assoc] at hn
  rw [add_mul, one_mul]
  omega

lemma prefix_bound (hE : IsDisc x a E) (ha : 0 < a) (han : a < n)
    (hm : m = n / n.gcd a) (hm2 : 2 ≤ m) (hu : EMax E u) (hv : EMin E (u+m))
    (hR : E u - E (u+m) = (n : ℝ)) {b : ℕ} (hn : n = (2*b+1)*m)
    (htop : n/2 < (b+1)*m) (k : ℕ) (hk : 1 ≤ k) (hkN : k ≤ n/2) :
    let s := fun h => partialS x u h + partialS x (u+m) h
    T s k ≤ 0 ∧ (b*m ≤ k → T s k = -1) := by
  dsimp only
  have hnq : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have H := prefix_eq hE ha han hm hm2 hu hv hR k hk
  constructor
  · apply le_of_mul_le_mul_left _ hnq
    rw [H, mul_zero]
    linarith [hu (u - (((k/m)*m : ℕ) : ZMod n)), hv (u+m + (((k/m)*m : ℕ) : ZMod n))]
  · intro hbk
    have hdiv : k/m = b := Nat.div_eq_of_lt_le hbk (by omega)
    have hperiod : (((2*b+1)*m : ℕ) : ZMod n) = 0 := by
      rw [← hn, ZMod.natCast_self]
    have he : u - ((b*m : ℕ) : ZMod n) = u+m + ((b*m : ℕ) : ZMod n) := by
      push_cast at hperiod ⊢
      linear_combination -hperiod
    rw [hdiv, he, sub_self] at H
    apply mul_left_cancel₀ hnq.ne'
    linarith


/-- For R = 1 and an odd gcd, the two moves at a maximum `u` and at a minimum `u + m` have a
negative total cost. The last weight D is free. -/
theorem boundary_E [NeZero n] (hn : 4 ≤ n) (g : ℕ → ℝ) (hE : IsDisc x a E)
    (ha : 0 < a) (han : a < n) (hm : m = n / n.gcd a)
    {b : ℕ} (hb : n.gcd a = 2*b+1)
    (hcmono : ∀ k, 2 ≤ k → k + 1 < n / 2 → curv g (k + 1) ≤ curv g k)
    (hcpos : ∀ k, 2 ≤ k → k < n / 2 → 0 < curv g k)
    (hu : EMax E u) (hv : EMin E (u+m)) (hR : E u - E (u+m) = (n : ℝ)) :
    (energy g (swapAt u x) - energy g x) + (energy g (swapAt (u+(m : ZMod n)) x) - energy g x)
      ≤ -curv g (b*m) ∧ 0 < curv g (b*m) := by
  obtain ⟨hm2,hb1,hper,hlt,htop⟩ := geometry ha han hm hb hR
  have hd : 2 ≤ b*m := by
    have he := Nat.mul_le_mul_right m hb1
    rw [one_mul] at he
    omega
  have hdiv : (n/2)/m = b := Nat.div_eq_of_lt_le hlt.le htop
  have hlast : ¬m ∣ n/2 := by
    intro h
    have f := Nat.div_mul_cancel h
    rw [hdiv] at f
    omega
  obtain ⟨zu,zv⟩ := off_grid hE ha han hm hu hv hR (n/2) (by omega) hlast
  refine ⟨?_, hcpos _ hd hlt⟩
  let M := n/2 - 1
  let s := fun h => partialS x u h + partialS x (u+m) h
  have hdM : b*m ≤ M := by unfold M; omega
  have hM : 2 ≤ M := hd.trans hdM
  have hTs : ∀ k, 2 ≤ k → k ≤ M → T s k ≤ if b*m ≤ k then -(1 : ℝ) else 0 := by
    intro k hk hkM
    have H := prefix_bound hE ha han hm hm2 hu hv hR hper htop k (by omega)
      (by unfold M at hkM; omega)
    split
    · rename_i h
      exact (H.2 h).le
    · exact H.1
  have hab := abel_bound (curv g) s M (b*m) 1 hM hd
    (fun k h1 h2 => hcmono k h1 (by unfold M at h2; omega))
    (hcpos M hM (by unfold M; omega)).le hTs
  rw [ite_eq_left hdM, neg_one_mul] at hab
  rw [energy_swap_formula hn g x u, energy_swap_formula hn g x (u+m),
    ← Finset.sum_add_distrib, sum_Icc_split_top _ _ (by omega)]
  rw [zu,zv,mul_zero,add_zero,add_zero]
  refine le_trans (le_of_eq ?_) hab
  apply Finset.sum_congr rfl
  intro h hh
  have hl : h < n/2 := by
    rw [mem_Icc] at hh
    omega
  unfold weight curv s
  rw [ite_eq_left hl, mul_add]

/-- Partial sum of all radii below `n / 2` at a transition, for an even gcd. -/
lemma prefix_last (hE : IsDisc x a E) (ha : 0 < a) (han : a < n)
    (hm : m = n / n.gcd a) (hm2 : 2 ≤ m) (hu : EMax E u) (hv : EMin E (u+m))
    (hR : E u - E (u+m) = (n : ℝ)) {J : ℕ} (hJ : 1 ≤ J) (hN : n = 2 * (J * m)) :
    T (fun h => partialS x u h + partialS x (u+m) h) (n / 2 - 1)
      = -(((SZ x u (n/2) : ℤ) : ℝ) + ((SZ x (u+m) (n/2) : ℤ) : ℝ) + 2) / 2 := by
  have hnq : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hhalf : n / 2 = J * m := by omega
  have hJm : m ≤ J * m := Nat.le_mul_of_pos_left m hJ
  have hdiv : (n / 2 - 1) / m = J - 1 := by
    obtain ⟨b, rfl⟩ : ∃ b, J = b + 1 := ⟨J - 1, by omega⟩
    rw [hhalf, Nat.add_sub_cancel]
    apply Nat.div_eq_of_lt_le
    · rw [add_mul, one_mul]; omega
    · have : 0 < (b + 1) * m := by omega
      omega
  have hshift : (J - 1) * m + m = n / 2 := by
    rw [hhalf]
    obtain ⟨b, rfl⟩ : ∃ b, J = b + 1 := ⟨J - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  have hcast : (((J - 1) * m : ℕ) : ZMod n) + (m : ZMod n) = ((n / 2 : ℕ) : ZMod n) := by
    rw [← Nat.cast_add, hshift]
  have hper : ((n / 2 : ℕ) : ZMod n) + ((n / 2 : ℕ) : ZMod n) = 0 := by
    rw [← Nat.cast_add, show n / 2 + n / 2 = n by omega, ZMod.natCast_self]
  have H := prefix_eq hE ha han hm hm2 hu hv hR (n / 2 - 1) (by omega)
  rw [hdiv] at H
  have e1 : u - (((J - 1) * m : ℕ) : ZMod n) = u + m - ((n / 2 : ℕ) : ZMod n) := by
    linear_combination -hcast
  have e2 : u + m + (((J - 1) * m : ℕ) : ZMod n) = u + ((n / 2 : ℕ) : ZMod n) := by
    linear_combination hcast
  rw [e1, e2] at H
  have su := S_max hE ha han hu (n / 2) (by omega)
  have sv := S_min hE ha han hv (n / 2) (by omega)
  have e3 : u - ((n / 2 : ℕ) : ZMod n) = u + ((n / 2 : ℕ) : ZMod n) := by
    linear_combination -hper
  have e4 : u + m + ((n / 2 : ℕ) : ZMod n) = u + m - ((n / 2 : ℕ) : ZMod n) := by
    linear_combination hper
  rw [e3] at su
  rw [e4] at sv
  apply mul_left_cancel₀ hnq.ne'
  rw [H]
  linear_combination (1/2) * su + (1/2) * sv - hR

/-- All partial sums at a transition are nonpositive. -/
lemma prefix_nonpos (hE : IsDisc x a E) (ha : 0 < a) (han : a < n)
    (hm : m = n / n.gcd a) (hm2 : 2 ≤ m) (hu : EMax E u) (hv : EMin E (u+m))
    (hR : E u - E (u+m) = (n : ℝ)) (k : ℕ) (hk : 1 ≤ k) :
    T (fun h => partialS x u h + partialS x (u+m) h) k ≤ 0 := by
  have hnq : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have H := prefix_eq hE ha han hm hm2 hu hv hR k hk
  apply le_of_mul_le_mul_left _ hnq
  rw [H, mul_zero]
  linarith [hu (u - (((k/m)*m : ℕ) : ZMod n)), hv (u+m + (((k/m)*m : ℕ) : ZMod n))]

/-- Low part of the two costs at a transition, for an even gcd. -/
theorem low_transition_le (g : ℕ → ℝ) (hE : IsDisc x a E) (ha : 0 < a) (han : a < n)
    (hm : m = n / n.gcd a) (hm2 : 2 ≤ m) (hu : EMax E u) (hv : EMin E (u+m))
    (hR : E u - E (u+m) = (n : ℝ)) {J : ℕ} (hJ : 1 ≤ J) (hN : n = 2 * (J * m))
    (hcmono : ∀ k, 2 ≤ k → k + 1 < n / 2 → curv g (k + 1) ≤ curv g k)
    (h3 : 3 ≤ n / 2) :
    low g x u + low g x (u+m) ≤ -curv g (n / 2 - 1) *
      ((((SZ x u (n/2) : ℤ) : ℝ) + ((SZ x (u+m) (n/2) : ℤ) : ℝ) + 2) / 2) := by
  rw [low_add, abel_identity _ _ _ (by omega : 2 ≤ n / 2 - 1),
    prefix_last hE ha han hm hm2 hu hv hR hJ hN]
  have hsum : ∑ k ∈ Ico 2 (n / 2 - 1), (curv g k - curv g (k + 1)) *
      T (fun h => partialS x u h + partialS x (u+m) h) k ≤ 0 := by
    apply Finset.sum_nonpos
    intro k hk
    rw [Finset.mem_Ico] at hk
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hcmono k hk.1 (by omega)])
      (prefix_nonpos hE ha han hm hm2 hu hv hR k (by omega))
  linarith

end Frontiere

end Compensation
