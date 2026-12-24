module

public import LocalMinima.Grid
public import LocalMinima.FourPoints

@[expose] public section

/-!
# The threshold on even cycles (Theorem 1.5)
-/

open Finset

noncomputable section

namespace Compensation

open EnergySwap Optimalite

variable {n : ℕ}

/-- A local minimizer of oscillation at least one: either it has oscillation above one and
`D ≥ c(d) + c(N-d)` for some `d`, or it has oscillation one and an even gcd. -/
theorem osc_cases [NeZero n] (hn : 4 ≤ n) {g : ℕ → ℝ} (hg : H1 n g) (x : ZMod n → Bool)
    (ha0 : 0 < count x) (han : count x < n) (hw : IsWeakMin g x)
    (hR : ∃ p q, (n : ℝ) ≤ disc x p - disc x q) :
    (∃ d, 2 ≤ d ∧ 2 * d ≤ n / 2 ∧ curv g d + curv g (n / 2 - d) ≤ g (n / 2 - 1) - g (n / 2)) ∨
      ∃ m J u, GridData g x (count x) (disc x) m J u := by
  have hE := disc_isDisc x
  have hs := stuck_of_weak hn hw
  by_cases hgt : ∃ p q, (n : ℝ) < disc x p - disc x q
  · left
    obtain ⟨u, v, hu, hv, hmin⟩ := exists_closest_pair (disc x)
    have hRuv : (n : ℝ) < disc x u - disc x v := by
      obtain ⟨p, q, hpq⟩ := hgt
      linarith [hu p, hv q]
    have F := pair_facts hE ha0 han hu hv hRuv hmin
    rcases last_dichotomy hE ha0 han hn hu hv with hle | ⟨-, -, hu1, hv1⟩
    · exact absurd (hasMove_of_closest hn g hE ha0 han hg.c_mono hg.c_pos hg.D_pos
        (delta_le_D g) hg.delta_le_c hu hv F hle) (hs.not_hasMove hn hg.delta_pos)
    · obtain ⟨h2d, hlow⟩ := low_pair_le_last g F hg.c_mono hg.c_pos (by omega) (by omega)
      obtain ⟨a1, a0⟩ := pattern_max hE ha0 han hu
      obtain ⟨b0, b1⟩ := pattern_min hE ha0 han hv
      have h1 := hs u (by simp [a1, a0])
      have h2 := hs v (by simp [b0, b1])
      rw [partialS_eq_SZ, hu1] at h1
      rw [partialS_eq_SZ, hv1] at h2
      push_cast at h1 h2
      exact ⟨_, F.two_le, h2d, by linarith⟩
  · right
    push Not at hgt
    obtain ⟨p, q, hpq⟩ := hR
    have hpq' : disc x p - disc x q = n := le_antisymm (hgt p q) hpq
    have hp : EMax (disc x) p := fun t => by linarith [hgt t q]
    have hq : EMin (disc x) q := fun t => by linarith [hgt p t]
    obtain ⟨m, hm⟩ : ∃ m, m = n / n.gcd (count x) := ⟨_, rfl⟩
    obtain ⟨u, hu, hv, hRu⟩ := Frontiere.transition hE ha0 han hm hp hq hpq'
    have hev : Even n ∧ Even (count x) := by
      rcases descent_of_osc hn hg x ha0 han ⟨p, q, hpq⟩ with ⟨y, ⟨t, ht, rfl⟩, h2⟩ | ⟨u, v, P⟩
      · exfalso
        linarith [hw t ht, hg.delta_pos]
      · exact ⟨P.even_n, P.even_a⟩
    obtain ⟨J, hJ⟩ : 2 ∣ n.gcd (count x) := Nat.dvd_gcd hev.1.two_dvd hev.2.two_dvd
    have hN : n = 2 * (J * m) := by
      have h := Nat.mul_div_cancel' (Nat.gcd_dvd_left n (count x))
      rw [← hm, hJ] at h
      linarith
    have hJ1 : 1 ≤ J := by
      by_contra h
      have : J = 0 := by omega
      rw [this] at hN
      omega
    have hm2 : 2 ≤ m := by
      by_contra hf
      have hle := Nat.le_of_dvd ha0 (Nat.gcd_dvd_right n (count x))
      rw [hJ] at hle
      have : m = 0 ∨ m = 1 := by omega
      rcases this with h | h <;> rw [h] at hN <;> omega
    exact ⟨m, J, u, hn, hg, hE, ha0, han, hm, hm2, hJ1, hN, hev.2, hu, hv, hRu, hs⟩

/-- The two middle weights. -/
def mid (n : ℕ) (g : ℕ → ℝ) : ℝ := curv g (n / 2 / 2) + curv g ((n / 2 + 1) / 2)

lemma mid_of_four_dvd (h : n % 4 = 0) (g : ℕ → ℝ) : mid n g = 2 * thr n g := by
  unfold mid thr
  rw [ite_eq_left h, show n / 2 / 2 = n / 4 by omega, show (n / 2 + 1) / 2 = n / 4 by omega]
  ring

lemma mid_of_two_mod (h : n % 4 = 2) (g : ℕ → ℝ) : mid n g = thr n g := by
  unfold mid thr
  rw [ite_eq_right (by omega), show n / 2 / 2 = (n - 2) / 4 by omega,
    show (n / 2 + 1) / 2 = (n + 2) / 4 by omega]

lemma thr_pos (hn : 8 ≤ n) (hev : n % 2 = 0) {g : ℕ → ℝ} (hg : H1 n g) : 0 < thr n g := by
  unfold thr
  split_ifs with h
  · exact hg.c_pos _ (by omega) (by omega)
  · have h1 := hg.c_pos ((n - 2) / 4) (by omega) (by omega)
    have h2 := hg.c_pos ((n + 2) / 4) (by omega) (by omega)
    linarith

/-- At a local minimizer of oscillation at least one, `mid ≤ D` or, for oscillation one,
`mid ≤ 2 D`. -/
theorem mid_le [NeZero n] (hn : 4 ≤ n) {g : ℕ → ℝ} (hg : H1 n g) (hg2 : H2 n g)
    (x : ZMod n → Bool) (hx : IsTrap g x) :
    mid n g ≤ g (n / 2 - 1) - g (n / 2) ∨
      (mid n g ≤ 2 * (g (n / 2 - 1) - g (n / 2)) ∧
        ∃ m J u, GridData g x (count x) (disc x) m J u) := by
  obtain ⟨ha0, han⟩ := count_bounds_of_not_global g x hx.2
  rcases osc_cases hn hg x ha0 han hx.1 (osc_of_not_global hn hg x ha0 han hx.2) with
    ⟨d, h1, h2, h3⟩ | ⟨m, J, u, G⟩
  · left
    exact (middle_le hg2 h1 h2).trans h3
  · right
    exact ⟨G.two_D_ge hg2, m, J, u, G⟩

/-- **Theorem 1.5 (2), case `4 ∣ n`.** If `D < T(n)`, every local minimizer is global. -/
theorem no_trap_of_four_dvd [NeZero n] (hn : 8 ≤ n) (h4 : n % 4 = 0) {g : ℕ → ℝ}
    (hg : H1 n g) (hg2 : H2 n g) (hD : g (n / 2 - 1) - g (n / 2) < thr n g)
    (x : ZMod n → Bool) (hw : IsWeakMin g x) : IsGlobalMin g x := by
  by_contra hx
  have hT := thr_pos hn (by omega) hg
  rcases mid_le (by omega) hg hg2 x ⟨hw, hx⟩ with h | ⟨h, -⟩ <;>
    rw [mid_of_four_dvd h4] at h <;> linarith

/-- **Theorem 1.5 (3).** For `n ≡ 2 (mod 4)`, if `D < T(n) / 2`, every local minimizer is
global. -/
theorem no_trap_of_half [NeZero n] (hn : 8 ≤ n) (h4 : n % 4 = 2) {g : ℕ → ℝ}
    (hg : H1 n g) (hg2 : H2 n g) (hD : g (n / 2 - 1) - g (n / 2) < thr n g / 2)
    (x : ZMod n → Bool) (hw : IsWeakMin g x) : IsGlobalMin g x := by
  by_contra hx
  have hT := thr_pos hn (by omega) hg
  rcases mid_le (by omega) hg hg2 x ⟨hw, hx⟩ with h | ⟨h, -⟩ <;>
    rw [mid_of_two_mod h4] at h <;> linarith

/-- **Theorem 1.5 (4).** There is a four-point trap on `C_n` if and only if `D ≥ T(n)`. -/
theorem four_point_trap_iff [NeZero n] (hn : 8 ≤ n) (hev : Even n) {g : ℕ → ℝ}
    (hg : H1 n g) (hg2 : H2 n g) :
    (∃ x : ZMod n → Bool, count x = 4 ∧ IsTrap g x) ↔
      thr n g ≤ g (n / 2 - 1) - g (n / 2) := by
  constructor
  · rintro ⟨x, hc, hx⟩
    by_contra hD
    push Not at hD
    rcases (by obtain ⟨c, hc⟩ := hev; omega : n % 4 = 0 ∨ n % 4 = 2) with h4 | h4
    · exact hx.2 (no_trap_of_four_dvd hn h4 hg hg2 hD x hx.1)
    · rcases mid_le (by omega) hg hg2 x hx with h | ⟨-, m, J, u, G⟩
      · rw [mid_of_two_mod h4] at h
        linarith
      · -- oscillation one would force `J = 1`
        have hJ : J = 1 := by
          have h1 := G.hm
          rw [hc] at h1
          have hgcd : n.gcd 4 = 2 := by
            have h2 : 2 ∣ n.gcd 4 := Nat.dvd_gcd hev.two_dvd (by norm_num)
            have h3 : n.gcd 4 ∣ 4 := Nat.gcd_dvd_right n 4
            have h5 := Nat.gcd_dvd_left n 4
            have h6 := Nat.le_of_dvd (by norm_num) h3
            interval_cases hq : n.gcd 4 <;> omega
          rw [hgcd] at h1
          have h2 := G.hN
          have h3 : 0 < m := by have := G.hm2; omega
          have h5 : J * m = 1 * m := by omega
          exact Nat.eq_of_mul_eq_mul_right h3 h5
        obtain ⟨eu, -⟩ := transition_anti G.hn G.hg G.hE G.ha0 G.han G.hm G.hm2 G.hJ1 G.hN G.hea
          G.stuck G.hu G.hv G.hR
        have h1 := four_le_half (E := disc x) (u := u) G.even_n G.hm2 G.hJ1 G.half (by omega) G.hR
          (Or.inl eu)
        have hma : anti n = (m : ZMod n) := by rw [G.anti_eq, hJ, one_mul]
        have hR := G.hR
        rw [hma] at eu
        have hnq : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        linarith
  · intro hD
    exact ⟨four n, (four_trap hn hev hg hD).1, (four_trap hn hev hg hD).2.1⟩

end Compensation
