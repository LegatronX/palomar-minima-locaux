module

public import LocalMinima.Prelude

@[expose] public section

/-
  A combinatorial certificate on S_u + S_v.

  The statement is about two integer sequences `su sv : ℕ → ℤ`, indexed by the radius `h`.
  In the application (LargeDiscrepancy.lean), `su h = S_u(h)` and `sv h = S_v(h)` at two closest
  extrema `u` (a maximum) and `v` (a minimum), `d = cdist u v`, and `M = N - 1` with `N = n / 2`:
  the radii covered are exactly `2 ≤ h ≤ N - 1`. The last radius `h = N` is treated separately,
  because its weight is `D`.

  Hypotheses (all for 2 ≤ h ≤ M):
  * `hu1`, `hv1`: S ≤ 1 at the extrema;
  * `hu2`: S_u(h) > 0 ⇒ h ≥ 2d and S_v(h - d) ≤ -1 (compensation at the opposite centre);
    `hv2` is symmetric;
  * `hu3`: overlap h = 2d: S_u(2d) > 0 ⇒ S_v(d) ≤ -2; `hv3` is symmetric;
  * `hres`: reserved units: if d ≤ M, then S_u(d) ≤ -1 and S_v(d) ≤ -1.
  Conclusion: for all k ≤ M, T_k = Σ_{h=2}^{k} (S_u(h)+S_v(h)) ≤ 0, and ≤ -2 as soon as d ≤ k.
-/

open Finset

namespace Compensation

/-- Summed bound for one centre (s = S at this centre, t = S at the opposite centre).
Each positive term of `s` equals 1; each positive term of `t` at a radius `h + d ≤ k`
uses up one negative unit of `s` at radius `h`; the reserved unit is at radius `d`. -/
lemma one_side (s t : ℕ → ℤ) (d M k K : ℕ) (hd : 2 ≤ d) (hk : k ≤ K) (hK : K ≤ M)
    (hs1 : ∀ h, 2 ≤ h → h ≤ M → s h ≤ 1)
    (hs2 : ∀ h, 2 ≤ h → h ≤ M → 0 < s h → 2 * d ≤ h)
    (ht2 : ∀ h, 2 ≤ h → h ≤ M → 0 < t h → 2 * d ≤ h ∧ s (h - d) ≤ -1)
    (ht3 : 2 * d ≤ M → 0 < t (2 * d) → s d ≤ -2)
    (hres : d ≤ M → s d ≤ -1) :
    ∑ h ∈ Icc 2 k, s h
      ≤ (((Icc 2 k).filter (fun h => 0 < s h)).card : ℤ)
        - (((Icc 2 k).filter (fun h => h + d ≤ K ∧ 0 < t (h + d))).card : ℤ)
        - (if d ≤ k then 1 else 0) := by
  have hpt : ∀ h ∈ Icc 2 k, s h ≤ (if 0 < s h then 1 else 0)
      - (if h + d ≤ K ∧ 0 < t (h + d) then 1 else 0) - (if h = d then 1 else 0) := by
    intro h hh
    rw [Finset.mem_Icc] at hh
    obtain ⟨h2, hhk⟩ := hh
    by_cases hp : 0 < s h
    · have h2d := hs2 h h2 (by omega) hp
      have hs := hs1 h h2 (by omega)
      have hq : ¬ (h + d ≤ K ∧ 0 < t (h + d)) := by
        rintro ⟨h1, h3⟩
        have := (ht2 (h + d) (by omega) (by omega) h3).2
        rw [Nat.add_sub_cancel] at this
        omega
      have hne : h ≠ d := by omega
      rw [ite_eq_left hp, ite_eq_right hq, ite_eq_right hne]
      omega
    · push Not at hp
      rw [ite_eq_right (by omega)]
      by_cases hq : h + d ≤ K ∧ 0 < t (h + d)
      · have hneg := (ht2 (h + d) (by omega) (by omega) hq.2).2
        rw [Nat.add_sub_cancel] at hneg
        by_cases he : h = d
        · have e : h + d = 2 * d := by omega
          have hq2 : 0 < t (2 * d) := by rw [← e]; exact hq.2
          have hsd := ht3 (by omega) hq2
          rw [ite_eq_left hq, ite_eq_left he, he]
          omega
        · rw [ite_eq_left hq, ite_eq_right he]
          omega
      · by_cases he : h = d
        · have hsd := hres (by omega)
          rw [ite_eq_right hq, ite_eq_left he, he]
          omega
        · rw [ite_eq_right hq, ite_eq_right he]
          omega
  refine (Finset.sum_le_sum hpt).trans (le_of_eq ?_)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole,
    Finset.sum_ite_eq']
  congr 1
  by_cases hdk : d ≤ k
  · rw [ite_eq_left (Finset.mem_Icc.mpr ⟨hd, hdk⟩), ite_eq_left hdk]
  · rw [ite_eq_right (fun h => hdk (Finset.mem_Icc.mp h).2), ite_eq_right hdk]

/-- Injective shift h ↦ h - d: the positive terms of `s` (all at radius ≥ 2d) are at most as
many as the radii h ∈ [2, k] with h + d ≤ k and `s (h + d) > 0`. -/
lemma shift_card (s : ℕ → ℤ) (d M k : ℕ) (hd : 2 ≤ d) (hk : k ≤ M)
    (hs2 : ∀ h, 2 ≤ h → h ≤ M → 0 < s h → 2 * d ≤ h) :
    ((Icc 2 k).filter (fun h => 0 < s h)).card
      ≤ ((Icc 2 k).filter (fun h => h + d ≤ k ∧ 0 < s (h + d))).card := by
  apply Finset.card_le_card_of_injOn (fun h => h - d)
  · intro h hh
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hh ⊢
    obtain ⟨⟨h2, hhk⟩, hp⟩ := hh
    have h2d := hs2 h h2 (by omega) hp
    refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
    rw [Nat.sub_add_cancel (by omega)]
    exact hp
  · intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at ha hb
    have ha2 := hs2 a ha.1.1 (by omega) ha.2
    have hb2 := hs2 b hb.1.1 (by omega) hb.2
    have : a - d = b - d := hab
    omega

/-- **Brique (1) — certificat combinatoire.** -/
theorem certificate (su sv : ℕ → ℤ) (d M : ℕ) (hd : 2 ≤ d)
    (hu1 : ∀ h, 2 ≤ h → h ≤ M → su h ≤ 1)
    (hv1 : ∀ h, 2 ≤ h → h ≤ M → sv h ≤ 1)
    (hu2 : ∀ h, 2 ≤ h → h ≤ M → 0 < su h → 2 * d ≤ h ∧ sv (h - d) ≤ -1)
    (hv2 : ∀ h, 2 ≤ h → h ≤ M → 0 < sv h → 2 * d ≤ h ∧ su (h - d) ≤ -1)
    (hu3 : 2 * d ≤ M → 0 < su (2 * d) → sv d ≤ -2)
    (hv3 : 2 * d ≤ M → 0 < sv (2 * d) → su d ≤ -2)
    (hres : d ≤ M → su d ≤ -1 ∧ sv d ≤ -1) :
    ∀ k, k ≤ M → ∑ h ∈ Icc 2 k, (su h + sv h) ≤ if d ≤ k then -2 else 0 := by
  intro k hk
  have Su := one_side su sv d M k k hd le_rfl hk hu1 (fun h a b c => (hu2 h a b c).1) hv2 hv3
    (fun h => (hres h).1)
  have Sv := one_side sv su d M k k hd le_rfl hk hv1 (fun h a b c => (hv2 h a b c).1) hu2 hu3
    (fun h => (hres h).2)
  have Cu := shift_card su d M k hd hk (fun h a b c => (hu2 h a b c).1)
  have Cv := shift_card sv d M k hd hk (fun h a b c => (hv2 h a b c).1)
  rw [Finset.sum_add_distrib]
  split_ifs at Su Sv ⊢ <;> omega

/-- Same shift when the last radius `K` is itself positive: one more unit is consumed. -/
lemma shift_card_last (s : ℕ → ℤ) (d K k : ℕ) (hd : 2 ≤ d) (hk : k < K) (hdK : 2 * d ≤ K)
    (hs2 : ∀ h, 2 ≤ h → h ≤ K → 0 < s h → 2 * d ≤ h) (hlast : 0 < s K) :
    ((Icc 2 k).filter (fun h => 0 < s h)).card + (if K - d ≤ k then 1 else 0)
      ≤ ((Icc 2 k).filter (fun h => h + d ≤ K ∧ 0 < s (h + d))).card := by
  by_cases hKd : K - d ≤ k
  · rw [ite_eq_left hKd]
    have hnot : K ∉ (Icc 2 k).filter (fun h => 0 < s h) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [← Finset.card_insert_of_notMem hnot]
    apply Finset.card_le_card_of_injOn (fun h => h - d)
    · intro h hh
      simp only [Finset.coe_insert, Finset.coe_filter, Finset.mem_Icc, Set.mem_insert_iff,
        Set.mem_ofPred_eq] at hh ⊢
      rcases hh with rfl | ⟨⟨h2, hhk⟩, hp⟩
      · refine ⟨⟨by omega, hKd⟩, by omega, ?_⟩
        rw [Nat.sub_add_cancel (by omega)]
        exact hlast
      · have h2d := hs2 h h2 (by omega) hp
        refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
        rw [Nat.sub_add_cancel (by omega)]
        exact hp
    · intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_filter, Finset.mem_Icc, Set.mem_insert_iff,
        Set.mem_ofPred_eq] at ha hb
      have ha2 : 2 * d ≤ a := by
        rcases ha with rfl | ha
        · exact hdK
        · exact hs2 a ha.1.1 (by omega) ha.2
      have hb2 : 2 * d ≤ b := by
        rcases hb with rfl | hb
        · exact hdK
        · exact hs2 b hb.1.1 (by omega) hb.2
      have : a - d = b - d := hab
      omega
  · rw [ite_eq_right hKd, add_zero]
    apply Finset.card_le_card_of_injOn (fun h => h - d)
    · intro h hh
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hh ⊢
      obtain ⟨⟨h2, hhk⟩, hp⟩ := hh
      have h2d := hs2 h h2 (by omega) hp
      refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
      rw [Nat.sub_add_cancel (by omega)]
      exact hp
    · intro a ha b hb hab
      simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at ha hb
      have ha2 := hs2 a ha.1.1 (by omega) ha.2
      have hb2 := hs2 b hb.1.1 (by omega) hb.2
      have : a - d = b - d := hab
      omega

/-- Certificate when both extrema are positive at the last radius `K` (the antipodal radius):
the partial sums below `K` lose two more units from the radius `K - d` on. -/
theorem certificate_last (su sv : ℕ → ℤ) (d K : ℕ) (hd : 2 ≤ d)
    (hu1 : ∀ h, 2 ≤ h → h ≤ K → su h ≤ 1)
    (hv1 : ∀ h, 2 ≤ h → h ≤ K → sv h ≤ 1)
    (hu2 : ∀ h, 2 ≤ h → h ≤ K → 0 < su h → 2 * d ≤ h ∧ sv (h - d) ≤ -1)
    (hv2 : ∀ h, 2 ≤ h → h ≤ K → 0 < sv h → 2 * d ≤ h ∧ su (h - d) ≤ -1)
    (hu3 : 2 * d ≤ K → 0 < su (2 * d) → sv d ≤ -2)
    (hv3 : 2 * d ≤ K → 0 < sv (2 * d) → su d ≤ -2)
    (hres : d ≤ K → su d ≤ -1 ∧ sv d ≤ -1)
    (hdK : 2 * d ≤ K) (hulast : 0 < su K) (hvlast : 0 < sv K) :
    ∀ k, k < K → ∑ h ∈ Icc 2 k, (su h + sv h)
      ≤ (if d ≤ k then -2 else 0) + (if K - d ≤ k then -2 else 0) := by
  intro k hk
  have Su := one_side su sv d K k K hd hk.le le_rfl hu1 (fun h a b c => (hu2 h a b c).1) hv2 hv3
    (fun h => (hres h).1)
  have Sv := one_side sv su d K k K hd hk.le le_rfl hv1 (fun h a b c => (hv2 h a b c).1) hu2 hu3
    (fun h => (hres h).2)
  have Cu := shift_card_last su d K k hd hk hdK (fun h a b c => (hu2 h a b c).1) hulast
  have Cv := shift_card_last sv d K k hd hk hdK (fun h a b c => (hv2 h a b c).1) hvlast
  rw [Finset.sum_add_distrib]
  split_ifs at Su Sv Cu Cv ⊢ <;> omega

end Compensation
