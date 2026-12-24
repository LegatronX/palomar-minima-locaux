module

public import LocalMinima.SmallEven
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

/-!
# When the antipodal step is small, single moves suffice

* `single_descent`: Theorem 1.3 of the article. If `D < c (N - 1)`, every configuration that is
  not a global minimizer has an improving single move, with an explicit gain.
* `Rounded n g`: (H1) and, for even `n ≥ 6`, `2 D ≤ c (N - 1)`. In terms of the `n`-periodic
  even kernel, the second difference does not jump up at the antipode.
* `Smooth.rounded`: the restriction of a function that is smooth and symmetric about `n / 2`, with
  a positive second derivative that is nonincreasing up to `n / 2`, is such a kernel.
-/

open Finset

noncomputable section

namespace Compensation

open EnergySwap Optimalite

variable {n : ℕ}

/-- **Theorem 1.3.** Under (H1) with `D < c (N - 1)`, single moves suffice. -/
theorem single_descent [NeZero n] (hn : 6 ≤ n) {g : ℕ → ℝ} (hg : H1 n g)
    (hD : g (n / 2 - 1) - g (n / 2) < curv g (n / 2 - 1)) (x : ZMod n → Bool)
    (hx : ¬ IsGlobalMin g x) :
    0 < gain n g ∧ ∃ y, IsMove x y ∧ energy g y ≤ energy g x - gain n g := by
  have hn4 : 4 ≤ n := by omega
  have h0 : 0 < gain n g :=
    lt_min hg.D_pos (lt_min (half_pos (hg.c_pos _ (by omega) (by omega))) (sub_pos.mpr hD))
  have g1 : gain n g ≤ g (n / 2 - 1) - g (n / 2) := min_le_left _ _
  have g2 : gain n g ≤ curv g (n / 2 - 1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have g3 : gain n g ≤ curv g (n / 2 - 1) - (g (n / 2 - 1) - g (n / 2)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hlast : ∀ k, 2 ≤ k → k < n / 2 → curv g (n / 2 - 1) ≤ curv g k := fun k h1 h2 =>
    hg.c_antitone h1 (by omega) (by omega)
  obtain ⟨ha0, han⟩ := count_bounds_of_not_global g x hx
  have hE := disc_isDisc x
  have key : HasMove g x (gain n g) := by
    rcases dichotomy hn4 g hE ha0 han hg.c_mono hg.c_pos hg.D_pos (γ := gain n g)
      (ρ := curv g (n / 2 - 1)) h0.le g1 (fun k h1 h2 => by linarith [hlast k h1 h2]) hlast
      (osc_of_not_global hn4 hg x ha0 han hx) with h | ⟨u, v, P⟩
    · exact h
    · apply hasMove_of_pair g hE ha0 han P.max P.min
      rw [swap_cost hn4, swap_cost hn4, partialS_eq_SZ, partialS_eq_SZ, P.su, P.sv]
      have := P.low_le
      push_cast
      linarith
  obtain ⟨t, h1, h2⟩ := key
  exact ⟨h0, _, ⟨t, h1, rfl⟩, by linarith⟩

/-- **Theorem 1.3**, local minimizers. -/
theorem no_trap_of_small_step [NeZero n] (hn : 6 ≤ n) {g : ℕ → ℝ} (hg : H1 n g)
    (hD : g (n / 2 - 1) - g (n / 2) < curv g (n / 2 - 1)) (x : ZMod n → Bool)
    (hw : IsWeakMin g x) : IsGlobalMin g x := by
  by_contra hx
  obtain ⟨h0, y, ⟨t, ht, rfl⟩, h2⟩ := single_descent hn hg hD x hx
  linarith [hw t ht]

/-- If `2 D ≤ c (N - 1)`, the guaranteed gain is `D`. -/
lemma gain_eq {g : ℕ → ℝ}
    (hD : 2 * (g (n / 2 - 1) - g (n / 2)) ≤ curv g (n / 2 - 1)) :
    gain n g = g (n / 2 - 1) - g (n / 2) :=
  min_eq_left (le_min (by linarith) (by linarith))

/-! ## Kernels without a corner at the antipode -/

/-- (H1) and, for even `n ≥ 6`, `2 D ≤ c (N - 1)`. -/
structure Rounded (n : ℕ) (g : ℕ → ℝ) : Prop where
  h1 : H1 n g
  mid : Even n → 6 ≤ n → 2 * (g (n / 2 - 1) - g (n / 2)) ≤ curv g (n / 2 - 1)

/-- No trap for a kernel without a corner. -/
theorem Rounded.no_trap [NeZero n] (hn : 4 ≤ n) {g : ℕ → ℝ} (hg : Rounded n g)
    (x : ZMod n → Bool) (hw : IsWeakMin g x) : IsGlobalMin g x := by
  rcases Nat.even_or_odd n with hev | hodd
  · by_cases h6 : 6 ≤ n
    · have h := hg.mid hev h6
      have h0 := hg.h1.D_pos
      exact no_trap_of_small_step h6 hg.h1 (by linarith) x hw
    · have : n = 4 := by obtain ⟨k, hk⟩ := hev; omega
      exact no_trap_four_six (Or.inl this) hg.h1 x hw
  · exact local_min_is_global_of_odd hn hodd hg.h1 x hw

/-- A function on `(0, n)` that is symmetric about `n / 2` and twice differentiable, with a second
derivative that is positive and nonincreasing on `(0, n / 2]`. -/
structure Smooth (n : ℕ) (Φ Φ₁ Φ₂ : ℝ → ℝ) : Prop where
  symm : ∀ x : ℝ, 0 < x → x < n → Φ (n - x) = Φ x
  deriv₁ : ∀ x : ℝ, 0 < x → x < n → HasDerivAt Φ (Φ₁ x) x
  deriv₂ : ∀ x : ℝ, 0 < x → x < n → HasDerivAt Φ₁ (Φ₂ x) x
  pos : ∀ x : ℝ, 0 < x → x ≤ n / 2 → 0 < Φ₂ x
  anti : ∀ x y : ℝ, 0 < x → x ≤ y → y ≤ n / 2 → Φ₂ y ≤ Φ₂ x

namespace Smooth

variable {Φ Φ₁ Φ₂ : ℝ → ℝ}

/-- The derivative vanishes at the centre. -/
lemma centre (hn : 4 ≤ n) (S : Smooth n Φ Φ₁ Φ₂) : Φ₁ (n / 2) = 0 := by
  have hnq : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h := S.deriv₁ (n / 2) (by linarith) (by linarith)
  have h' : HasDerivAt (fun x => Φ (n - x)) (Φ₁ (n / 2) * -1) (n / 2) := by
    have e : HasDerivAt (fun x : ℝ => (n : ℝ) - x) (-1) (n / 2) := by
      simpa using (hasDerivAt_id ((n : ℝ) / 2)).const_sub (n : ℝ)
    have h2 : HasDerivAt Φ (Φ₁ (n / 2)) ((n : ℝ) - n / 2) := by
      rw [show (n : ℝ) - n / 2 = n / 2 by ring]; exact h
    exact h2.comp ((n : ℝ) / 2) e
  have he : (fun x => Φ (n - x)) =ᶠ[nhds ((n : ℝ) / 2)] Φ := by
    filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < n / 2 by linarith)
      (show (n : ℝ) / 2 < n by linarith)] with x hx
    exact S.symm x hx.1 hx.2
  have := (h'.congr_of_eventuallyEq he.symm).unique h
  linarith

lemma strictMono (hn : 4 ≤ n) (S : Smooth n Φ Φ₁ Φ₂) :
    StrictMonoOn Φ₁ (Set.Ioc 0 ((n : ℝ) / 2)) := by
  have hnq : (4 : ℝ) ≤ n := by exact_mod_cast hn
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
  · intro x hx
    exact (S.deriv₂ x hx.1 (by linarith [hx.2])).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(S.deriv₂ x hx.1 (by linarith [hx.2])).deriv]
    exact S.pos x hx.1 hx.2.le

lemma concave (hn : 4 ≤ n) (S : Smooth n Φ Φ₁ Φ₂) :
    ConcaveOn ℝ (Set.Ioc 0 ((n : ℝ) / 2)) Φ₁ := by
  have hnq : (4 : ℝ) ≤ n := by exact_mod_cast hn
  apply AntitoneOn.concaveOn_of_deriv (convex_Ioc _ _)
  · intro x hx
    exact (S.deriv₂ x hx.1 (by linarith [hx.2])).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    exact (S.deriv₂ x hx.1 (by linarith [hx.2])).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [interior_Ioc] at hx hy
    rw [(S.deriv₂ x hx.1 (by linarith [hx.2])).deriv, (S.deriv₂ y hy.1 (by linarith [hy.2])).deriv]
    exact S.anti x y hx.1 hxy hy.2.le

/-- Midpoint form of the concavity of `Φ'`. -/
lemma mid_concave (hn : 4 ≤ n) (S : Smooth n Φ Φ₁ Φ₂) {x t : ℝ} (hx : 0 < x - t) (ht : 0 ≤ t)
    (hx' : x + t ≤ n / 2) : Φ₁ (x - t) + Φ₁ (x + t) ≤ 2 * Φ₁ x := by
  have h := (S.concave hn).2 (show x - t ∈ Set.Ioc (0 : ℝ) (n / 2) from ⟨hx, by linarith⟩)
    (show x + t ∈ Set.Ioc (0 : ℝ) (n / 2) from ⟨by linarith, hx'⟩)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show 1 / 2 * (x - t) + 1 / 2 * (x + t) = x by ring] at h
  linarith

lemma deriv_neg (hn : 4 ≤ n) (S : Smooth n Φ Φ₁ Φ₂) {x : ℝ} (h0 : 0 < x) (hx : x < n / 2) :
    Φ₁ x < 0 := by
  rw [← S.centre hn]
  exact S.strictMono hn ⟨h0, hx.le⟩ ⟨by linarith, le_rfl⟩ hx

lemma strictAnti (hn : 4 ≤ n) (S : Smooth n Φ Φ₁ Φ₂) :
    StrictAntiOn Φ (Set.Ioc 0 ((n : ℝ) / 2)) := by
  have hnq : (4 : ℝ) ≤ n := by exact_mod_cast hn
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · intro x hx
    exact (S.deriv₁ x hx.1 (by linarith [hx.2])).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(S.deriv₁ x hx.1 (by linarith [hx.2])).deriv]
    exact S.deriv_neg hn hx.1 hx.2

lemma strictConvex (hn : 4 ≤ n) (S : Smooth n Φ Φ₁ Φ₂) :
    StrictConvexOn ℝ (Set.Ioc 0 ((n : ℝ) / 2)) Φ := by
  have hnq : (4 : ℝ) ≤ n := by exact_mod_cast hn
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ioc _ _)
  · intro x hx
    exact (S.deriv₁ x hx.1 (by linarith [hx.2])).continuousAt.continuousWithinAt
  · intro x hx y hy hxy
    rw [interior_Ioc] at hx hy
    rw [(S.deriv₁ x hx.1 (by linarith [hx.2])).deriv, (S.deriv₁ y hy.1 (by linarith [hy.2])).deriv]
    exact S.strictMono hn ⟨hx.1, hx.2.le⟩ ⟨hy.1, hy.2.le⟩ hxy

/-- The second difference of `Φ` is nonincreasing. -/
lemma second_diff_antitone (hn : 4 ≤ n) (S : Smooth n Φ Φ₁ Φ₂) :
    AntitoneOn (fun x : ℝ => Φ (x - 1) - 2 * Φ x + Φ (x + 1)) (Set.Icc 2 ((n : ℝ) / 2 - 1)) := by
  have hnq : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : ∀ x : ℝ, 2 ≤ x → x ≤ n / 2 - 1 → HasDerivAt
      (fun x : ℝ => Φ (x - 1) - 2 * Φ x + Φ (x + 1)) (Φ₁ (x - 1) - 2 * Φ₁ x + Φ₁ (x + 1)) x := by
    intro x h1 h2
    have d1 : HasDerivAt (fun x : ℝ => Φ (x - 1)) (Φ₁ (x - 1)) x :=
      HasDerivAt.comp_sub_const x 1 (S.deriv₁ (x - 1) (by linarith) (by linarith))
    have d3 : HasDerivAt (fun x : ℝ => Φ (x + 1)) (Φ₁ (x + 1)) x :=
      HasDerivAt.comp_add_const x 1 (S.deriv₁ (x + 1) (by linarith) (by linarith))
    exact (d1.sub ((S.deriv₁ x (by linarith) (by linarith)).const_mul 2)).add d3
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · intro x hx
    exact (hd x hx.1 hx.2).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hd x hx.1.le hx.2.le).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hd x hx.1.le hx.2.le).deriv]
    linarith [S.mid_concave hn (x := x) (t := 1) (by linarith [hx.1]) (by norm_num)
      (by linarith [hx.2])]

/-- `Φ (M - 2) - 4 Φ (M - 1) + 3 Φ M ≥ 0` for the centre `M = n / 2 ≥ 3`. -/
lemma centre_bound (hn : 6 ≤ n) (S : Smooth n Φ Φ₁ Φ₂) :
    0 ≤ Φ ((n : ℝ) / 2 - 2) - 4 * Φ ((n : ℝ) / 2 - 1) + 3 * Φ ((n : ℝ) / 2) := by
  have hn4 : 4 ≤ n := by omega
  have hnq : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → HasDerivAt
      (fun t : ℝ => Φ ((n : ℝ) / 2 - 2 * t) - 4 * Φ ((n : ℝ) / 2 - t))
      (Φ₁ ((n : ℝ) / 2 - 2 * t) * (-2) - 4 * (Φ₁ ((n : ℝ) / 2 - t) * (-1))) t := by
    intro t h1 h2
    have e1 : HasDerivAt (fun t : ℝ => (n : ℝ) / 2 - 2 * t) (-2) t := by
      simpa using ((hasDerivAt_id t).const_mul 2).const_sub ((n : ℝ) / 2)
    have e2 : HasDerivAt (fun t : ℝ => (n : ℝ) / 2 - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub ((n : ℝ) / 2)
    have p1 := S.deriv₁ ((n : ℝ) / 2 - 2 * t) (by linarith) (by linarith)
    have p2 := S.deriv₁ ((n : ℝ) / 2 - t) (by linarith) (by linarith)
    have d1 : HasDerivAt (fun t : ℝ => Φ ((n : ℝ) / 2 - 2 * t))
        (Φ₁ ((n : ℝ) / 2 - 2 * t) * (-2)) t := HasDerivAt.comp t (h₂ := Φ) p1 e1
    have d2 : HasDerivAt (fun t : ℝ => Φ ((n : ℝ) / 2 - t))
        (Φ₁ ((n : ℝ) / 2 - t) * (-1)) t := HasDerivAt.comp t (h₂ := Φ) p2 e2
    have d3 : HasDerivAt (fun t : ℝ => 4 * Φ ((n : ℝ) / 2 - t))
        (4 * (Φ₁ ((n : ℝ) / 2 - t) * (-1))) t := d2.const_mul 4
    exact d1.fun_sub d3
  have hm : MonotoneOn (fun t : ℝ => Φ ((n : ℝ) / 2 - 2 * t) - 4 * Φ ((n : ℝ) / 2 - t))
      (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro t ht
      exact (hd t ht.1 ht.2).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hd t ht.1.le ht.2.le).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hd t ht.1.le ht.2.le).deriv]
      have h := S.mid_concave hn4 (x := (n : ℝ) / 2 - t) (t := t) (by linarith [ht.2]) ht.1.le
        (by linarith)
      rw [show (n : ℝ) / 2 - t + t = n / 2 by ring, S.centre hn4,
        show (n : ℝ) / 2 - t - t = n / 2 - 2 * t by ring] at h
      linarith
  have h := hm (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [mul_zero, sub_zero, mul_one] at h
  linarith

/-- **Corollary 1.4**, the condition on the kernel. -/
theorem rounded (hn : 4 ≤ n) (S : Smooth n Φ Φ₁ Φ₂) : Rounded n (fun h : ℕ => Φ h) := by
  have hhalf : ((n / 2 : ℕ) : ℝ) ≤ n / 2 := Nat.cast_div_le
  have hN2 : (2 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n / 2)
  have hcurv : ∀ k : ℕ, 2 ≤ k → curv (fun h : ℕ => Φ h) k
      = Φ ((k : ℝ) - 1) - 2 * Φ k + Φ ((k : ℝ) + 1) := by
    intro k hk
    show Φ ((k - 1 : ℕ) : ℝ) - 2 * Φ (k : ℝ) + Φ ((k + 1 : ℕ) : ℝ) = _
    rw [Nat.cast_sub (by omega)]
    push_cast; ring
  refine ⟨⟨?_, fun k h1 h2 => ?_, fun k h1 h2 => ?_⟩, fun hev h6 => ?_⟩
  · show 0 < Φ ((n / 2 - 1 : ℕ) : ℝ) - Φ ((n / 2 : ℕ) : ℝ)
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_pos]
    exact S.strictAnti hn ⟨by linarith, by linarith⟩ ⟨by linarith, hhalf⟩ (by linarith)
  · rw [hcurv k h1]
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast h1
    have hkN : (k : ℝ) + 1 ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast h2
    have h := (S.strictConvex hn).2
      (show (k : ℝ) - 1 ∈ Set.Ioc (0 : ℝ) (n / 2) from ⟨by linarith, by linarith⟩)
      (show (k : ℝ) + 1 ∈ Set.Ioc (0 : ℝ) (n / 2) from ⟨by linarith, by linarith⟩) (by linarith)
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at h
    rw [show 1 / 2 * ((k : ℝ) - 1) + 1 / 2 * ((k : ℝ) + 1) = k by ring] at h
    linarith
  · rw [hcurv k h1, hcurv (k + 1) (by omega)]
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast h1
    have hkN : (k : ℝ) + 2 ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast h2
    have h := S.second_diff_antitone hn (a := (k : ℝ)) (b := (k : ℝ) + 1)
      ⟨hk2, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    push_cast
    exact h
  · have hM : ((n / 2 : ℕ) : ℝ) = n / 2 := by
      obtain ⟨k, hk⟩ := hev
      rw [show n / 2 = k by omega, hk]; push_cast; ring
    have h := S.centre_bound h6
    rw [hcurv _ (by omega)]
    show 2 * (Φ ((n / 2 - 1 : ℕ) : ℝ) - Φ ((n / 2 : ℕ) : ℝ)) ≤ _
    rw [Nat.cast_sub (by omega), Nat.cast_one, hM,
      show (n : ℝ) / 2 - 1 - 1 = n / 2 - 2 by ring, show (n : ℝ) / 2 - 1 + 1 = n / 2 by ring]
    linarith

end Smooth

end Compensation
