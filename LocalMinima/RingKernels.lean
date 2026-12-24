module

public import LocalMinima.Ring
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-!
# Kernels on a ring (Corollary 1.4)

Points at equal steps on a round circle, with a power or the logarithm of the chord length, and
kernels summed over all periodic images: single moves suffice on every cycle.
-/

open Finset

noncomputable section

namespace Compensation

open EnergySwap Optimalite

variable {n : ℕ}

/-! ## The chord length -/

/-- Half of the chord between two points at `h` steps on a regular `n`-gon of radius one. -/
def halfChord (n : ℕ) (x : ℝ) : ℝ := Real.sin (Real.pi * x / n)

lemma halfChord_pos {x : ℝ} (h0 : 0 < x) (hx : x < n) : 0 < halfChord n x := by
  have hn : (0 : ℝ) < n := h0.trans hx
  apply Real.sin_pos_of_pos_of_lt_pi
  · have := Real.pi_pos; positivity
  · rw [div_lt_iff₀ hn]
    exact mul_lt_mul_of_pos_left hx Real.pi_pos

lemma halfChord_symm (hn : 0 < n) (x : ℝ) : halfChord n (n - x) = halfChord n x := by
  have hnq : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold halfChord
  rw [show Real.pi * ((n : ℝ) - x) / n = Real.pi - Real.pi * x / n by field_simp, Real.sin_pi_sub]

lemma halfChord_mono {x y : ℝ} (h0 : 0 < x) (hxy : x ≤ y) (hy : y ≤ n / 2) :
    halfChord n x ≤ halfChord n y := by
  have hn : (0 : ℝ) < n := by linarith
  have hp := Real.pi_pos
  apply Real.sin_le_sin_of_le_of_le_pi_div_two
  · have : 0 ≤ Real.pi * x / n := by positivity
    linarith
  · rw [div_le_iff₀ hn]; nlinarith
  · gcongr

lemma halfChord_deriv (x : ℝ) :
    HasDerivAt (halfChord n) (Real.pi / n * Real.cos (Real.pi * x / n)) x := by
  have h : HasDerivAt (fun x : ℝ => Real.pi * x / n) (Real.pi / n) x := by
    simpa using ((hasDerivAt_id x).const_mul Real.pi).div_const (n : ℝ)
  have := h.sin
  unfold halfChord
  convert this using 1
  ring

lemma cos_deriv (x : ℝ) : HasDerivAt (fun x : ℝ => Real.cos (Real.pi * x / n))
    (-(Real.pi / n * halfChord n x)) x := by
  have h : HasDerivAt (fun x : ℝ => Real.pi * x / n) (Real.pi / n) x := by
    simpa using ((hasDerivAt_id x).const_mul Real.pi).div_const (n : ℝ)
  have := h.cos
  unfold halfChord
  convert this using 1
  ring

/-- Powers of the chord length. -/
theorem chord_smooth (hn : 4 ≤ n) {α : ℝ} (hα : 0 < α) :
    Smooth n (fun x => halfChord n x ^ (-α))
      (fun x => -α * (Real.pi / n) * (Real.cos (Real.pi * x / n) * halfChord n x ^ (-α - 1)))
      (fun x => (Real.pi / n) ^ 2 *
        (halfChord n x ^ (-α - 2) * (α * (α + 1) - α ^ 2 * halfChord n x ^ 2))) := by
  have hnq : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hw : 0 < Real.pi / n := div_pos Real.pi_pos (by linarith)
  have hle : ∀ x, halfChord n x ≤ 1 := fun x => Real.sin_le_one _
  have fac : ∀ x : ℝ, 0 < x → x < n → 0 < α * (α + 1) - α ^ 2 * halfChord n x ^ 2 := by
    intro x h0 hx
    have h1 := halfChord_pos h0 hx
    have h2 : halfChord n x ^ 2 ≤ 1 := by nlinarith [hle x]
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg α)]
  refine ⟨fun x _ _ => ?_, fun x h0 hx => ?_, fun x h0 hx => ?_, fun x h0 hx => ?_,
    fun x y h0 hxy hy => ?_⟩
  · simp only [halfChord_symm (by omega : 0 < n)]
  · have h1 := halfChord_pos h0 hx
    have h := (halfChord_deriv (n := n) x).rpow_const (p := -α) (Or.inl h1.ne')
    convert h using 1
    ring
  · have h1 := halfChord_pos h0 hx
    have h := ((cos_deriv (n := n) x).mul
      ((halfChord_deriv (n := n) x).rpow_const (p := -α - 1) (Or.inl h1.ne'))).const_mul
        (-α * (Real.pi / n))
    convert h using 1
    have e1 : halfChord n x ^ (-α - 1) = halfChord n x ^ (-α - 2) * halfChord n x := by
      rw [show -α - 1 = -α - 2 + 1 by ring, Real.rpow_add h1, Real.rpow_one]
    have e2 : halfChord n x ^ (-α - 1 - 1) = halfChord n x ^ (-α - 2) := by
      congr 1; ring
    have e3 : Real.cos (Real.pi * x / n) ^ 2 = 1 - halfChord n x ^ 2 := by
      have := Real.sin_sq_add_cos_sq (Real.pi * x / n)
      unfold halfChord
      linarith
    rw [e1, e2]
    linear_combination (-α * (α + 1) * (Real.pi / n) ^ 2 * halfChord n x ^ (-α - 2)) * e3
  · have h1 := halfChord_pos h0 (by linarith : x < n)
    exact mul_pos (pow_pos hw 2) (mul_pos (Real.rpow_pos_of_pos h1 _) (fac x h0 (by linarith)))
  · have h1 := halfChord_pos h0 (by linarith : x < n)
    have h2 := halfChord_mono h0 hxy hy
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply mul_le_mul
    · exact Real.rpow_le_rpow_of_nonpos h1 h2 (by linarith)
    · have : halfChord n x ^ 2 ≤ halfChord n y ^ 2 := pow_le_pow_left₀ h1.le h2 2
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg α)]
    · exact (fac y (by linarith) (by linarith)).le
    · exact (Real.rpow_pos_of_pos h1 _).le

/-- The logarithm of the chord length. -/
theorem log_chord_smooth (hn : 4 ≤ n) :
    Smooth n (fun x => -Real.log (halfChord n x))
      (fun x => -(Real.pi / n * Real.cos (Real.pi * x / n) / halfChord n x))
      (fun x => (Real.pi / n) ^ 2 / halfChord n x ^ 2) := by
  have hnq : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hw : 0 < Real.pi / n := div_pos Real.pi_pos (by linarith)
  refine ⟨fun x _ _ => ?_, fun x h0 hx => ?_, fun x h0 hx => ?_, fun x h0 hx => ?_,
    fun x y h0 hxy hy => ?_⟩
  · simp only [halfChord_symm (by omega : 0 < n)]
  · exact ((halfChord_deriv (n := n) x).log (halfChord_pos h0 hx).ne').neg
  · have h1 := halfChord_pos h0 hx
    have h := (((cos_deriv (n := n) x).const_mul (Real.pi / n)).div
      (halfChord_deriv (n := n) x) h1.ne').neg
    convert h using 1
    have e3 : Real.cos (Real.pi * x / n) ^ 2 = 1 - halfChord n x ^ 2 := by
      have := Real.sin_sq_add_cos_sq (Real.pi * x / n)
      unfold halfChord
      linarith
    field_simp
    linear_combination -e3
  · have h1 := halfChord_pos h0 (by linarith : x < n)
    positivity
  · have h1 := halfChord_pos h0 (by linarith : x < n)
    have h2 := halfChord_mono h0 hxy hy
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    exact pow_le_pow_left₀ h1.le h2 2

/-! ## Sums over periodic images -/

/-- `Rounded` is preserved by convergent sums. -/
theorem Rounded.tsum (hn : 4 ≤ n) {ι : Type*} [Nonempty ι] {g : ι → ℕ → ℝ}
    (hg : ∀ i, Rounded n (g i)) (hs : ∀ h, 1 ≤ h → h ≤ n / 2 → Summable fun i => g i h) :
    Rounded n (fun h => ∑' i, g i h) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have sD : Summable fun i => g i (n / 2 - 1) - g i (n / 2) :=
    (hs _ (by omega) (by omega)).sub (hs _ (by omega) le_rfl)
  have eD : ∑' i, g i (n / 2 - 1) - ∑' i, g i (n / 2)
      = ∑' i, (g i (n / 2 - 1) - g i (n / 2)) :=
    ((hs _ (by omega) (by omega)).tsum_sub (hs _ (by omega) le_rfl)).symm
  have hc : ∀ k, 2 ≤ k → k < n / 2 → HasSum (fun i => curv (g i) k)
      (curv (fun h => ∑' i, g i h) k) := by
    intro k h1 h2
    unfold curv
    exact (((hs (k - 1) (by omega) (by omega)).hasSum.sub
      ((hs k (by omega) (by omega)).hasSum.mul_left 2)).add
        (hs (k + 1) (by omega) (by omega)).hasSum)
  refine ⟨⟨?_, fun k h1 h2 => ?_, fun k h1 h2 => ?_⟩, fun hev h6 => ?_⟩
  · show 0 < ∑' i, g i (n / 2 - 1) - ∑' i, g i (n / 2)
    rw [eD]
    exact sD.tsum_pos (fun i => (hg i).h1.D_pos.le) i₀ (hg i₀).h1.D_pos
  · rw [← (hc k h1 h2).tsum_eq]
    exact (hc k h1 h2).summable.tsum_pos (fun i => ((hg i).h1.c_pos k h1 h2).le) i₀
      ((hg i₀).h1.c_pos k h1 h2)
  · exact hasSum_le (fun i => (hg i).h1.c_mono k h1 h2) (hc (k + 1) (by omega) h2)
      (hc k h1 (by omega))
  · show 2 * (∑' i, g i (n / 2 - 1) - ∑' i, g i (n / 2)) ≤ _
    rw [eD]
    exact hasSum_le (fun i => (hg i).mid hev h6) (sD.hasSum.mul_left 2)
      (hc _ (by omega) (by omega))

/-- Two consecutive images give a smooth symmetric kernel. -/
lemma image_smooth (hn : 4 ≤ n) {G G₁ G₂ : ℝ → ℝ} (h1 : ∀ x, 0 < x → HasDerivAt G (G₁ x) x)
    (h2 : ∀ x, 0 < x → HasDerivAt G₁ (G₂ x) x) (hpos : ∀ x, 0 < x → 0 < G₂ x)
    (hconv : ConvexOn ℝ (Set.Ioi 0) G₂) (k : ℕ) :
    Smooth n (fun x => G (x + k * n) + G ((k + 1) * n - x))
      (fun x => G₁ (x + k * n) - G₁ ((k + 1) * n - x))
      (fun x => G₂ (x + k * n) + G₂ ((k + 1) * n - x)) := by
  have hnq : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hk : (0 : ℝ) ≤ k * n := by positivity
  have p1 : ∀ x : ℝ, 0 < x → 0 < x + k * n := fun x hx => by linarith
  have p2 : ∀ x : ℝ, x < n → 0 < (k + 1) * n - x := fun x hx => by linarith
  have e2 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => ((k : ℝ) + 1) * n - x) (-1) x := fun x => by
    simpa using (hasDerivAt_id x).const_sub (((k : ℝ) + 1) * n)
  refine ⟨fun x h0 hx => ?_, fun x h0 hx => ?_, fun x h0 hx => ?_, fun x h0 hx => ?_,
    fun x y h0 hxy hy => ?_⟩
  · show G ((n : ℝ) - x + k * n) + G ((k + 1) * n - ((n : ℝ) - x)) = _
    rw [show (n : ℝ) - x + k * n = (k + 1) * n - x by ring,
      show ((k : ℝ) + 1) * n - ((n : ℝ) - x) = x + k * n by ring, add_comm]
  · have h := (HasDerivAt.comp_add_const x (k * n : ℝ) (h1 _ (p1 x h0))).add
      ((h1 _ (p2 x hx)).comp x (e2 x))
    exact HasDerivAt.congr_deriv h (by ring)
  · have h := (HasDerivAt.comp_add_const x (k * n : ℝ) (h2 _ (p1 x h0))).sub
      ((h2 _ (p2 x hx)).comp x (e2 x))
    exact HasDerivAt.congr_deriv h (by ring)
  · exact add_pos (hpos _ (p1 x h0)) (hpos _ (p2 x (by linarith)))
  · -- `x + kn ≤ y + kn ≤ (k+1)n - y ≤ (k+1)n - x`, with equal sums
    set A : ℝ := x + k * n with hA
    set B : ℝ := (k + 1) * n - x with hB
    have hA0 : 0 < A := p1 x h0
    have hAB : A ≤ B := by rw [hA, hB]; linarith
    rcases hAB.eq_or_lt with he | hlt
    · have hxy' : y = x := by rw [hA, hB] at he; linarith
      rw [hxy']
    · have hd : 0 < B - A := by linarith
      set s : ℝ := (y - x) / (B - A) with hs
      have hs0 : 0 ≤ s := div_nonneg (by linarith) hd.le
      have hs1 : s ≤ 1 := by
        rw [hs, div_le_one hd, hA, hB]; linarith
      have hsm : s * (B - A) = y - x := div_mul_cancel₀ _ hd.ne'
      have c1 := hconv.2 (show A ∈ Set.Ioi (0 : ℝ) from hA0)
        (show B ∈ Set.Ioi (0 : ℝ) from hA0.trans hlt)
        (show 0 ≤ 1 - s by linarith) hs0 (by ring)
      have c2 := hconv.2 (show A ∈ Set.Ioi (0 : ℝ) from hA0)
        (show B ∈ Set.Ioi (0 : ℝ) from hA0.trans hlt)
        hs0 (show 0 ≤ 1 - s by linarith) (by ring)
      simp only [smul_eq_mul] at c1 c2
      rw [show (1 - s) * A + s * B = y + k * n by rw [hA] at *; linarith] at c1
      rw [show s * A + (1 - s) * B = (k + 1) * n - y by rw [hB] at *; linarith] at c2
      linarith

/-- **Corollary 1.4**, sums over periodic images. -/
theorem periodic_rounded (hn : 4 ≤ n) {G G₁ G₂ : ℝ → ℝ}
    (h1 : ∀ x, 0 < x → HasDerivAt G (G₁ x) x) (h2 : ∀ x, 0 < x → HasDerivAt G₁ (G₂ x) x)
    (hpos : ∀ x, 0 < x → 0 < G₂ x) (hconv : ConvexOn ℝ (Set.Ioi 0) G₂)
    (hs : ∀ h : ℕ, 1 ≤ h → h ≤ n / 2 → Summable fun k : ℤ => G |(h : ℝ) + k * n|) :
    Rounded n (periodic n G) := by
  have hnq : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have key : ∀ h : ℕ, 1 ≤ h → h ≤ n / 2 →
      HasSum (fun k : ℕ => G ((h : ℝ) + k * n) + G (((k : ℝ) + 1) * n - h)) (periodic n G h) := by
    intro h hh1 hh2
    have hh : (h : ℝ) ≤ n := by exact_mod_cast (by omega : h ≤ n)
    have H := (hs h hh1 hh2).hasSum.nat_add_neg_add_one
    refine H.congr_fun fun k => ?_
    have a1 : |(h : ℝ) + ((k : ℤ) : ℝ) * n| = h + k * n := by
      push_cast; exact abs_of_nonneg (by positivity)
    have a2 : |(h : ℝ) + ((-((k : ℤ) + 1) : ℤ) : ℝ) * n| = (k + 1) * n - h := by
      push_cast
      have : 0 ≤ (k : ℝ) * n := by positivity
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [a1, a2]
  have R := Rounded.tsum (n := n) hn (ι := ℕ)
    (g := fun k h => G ((h : ℝ) + k * n) + G (((k : ℝ) + 1) * n - h))
    (fun k => (image_smooth hn h1 h2 hpos hconv k).rounded hn)
    (fun h hh1 hh2 => (key h hh1 hh2).summable)
  have E : ∀ h : ℕ, 1 ≤ h → h ≤ n / 2 →
      ∑' k : ℕ, (G ((h : ℝ) + k * n) + G (((k : ℝ) + 1) * n - h)) = periodic n G h :=
    fun h hh1 hh2 => (key h hh1 hh2).tsum_eq
  refine ⟨⟨?_, fun k k1 k2 => ?_, fun k k1 k2 => ?_⟩, fun hev h6 => ?_⟩
  · have := R.h1.D_pos
    simp only [E _ (by omega : 1 ≤ n / 2 - 1) (by omega), E _ (by omega : 1 ≤ n / 2) le_rfl] at this
    exact this
  · have := R.h1.c_pos k k1 k2
    unfold curv at this ⊢
    simp only [E (k - 1) (by omega) (by omega), E k (by omega) (by omega),
      E (k + 1) (by omega) (by omega)] at this
    exact this
  · have := R.h1.c_mono k k1 k2
    unfold curv at this ⊢
    simp only [E (k + 1 - 1) (by omega) (by omega), E (k - 1) (by omega) (by omega),
      E k (by omega) (by omega), E (k + 1) (by omega) (by omega),
      E (k + 1 + 1) (by omega) (by omega)] at this
    exact this
  · have := R.mid hev h6
    unfold curv at this ⊢
    simp only [E (n / 2 - 1) (by omega) (by omega), E (n / 2) (by omega) le_rfl,
      E (n / 2 - 1 - 1) (by omega) (by omega), E (n / 2 - 1 + 1) (by omega) (by omega)] at this
    exact this

/-- Negative powers are convex on the positive half-line. -/
lemma convexOn_rpow_neg' {β : ℝ} (hβ : 0 < β) : ConvexOn ℝ (Set.Ioi 0) fun x : ℝ => x ^ (-β) := by
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt (fun x : ℝ => x ^ (-β)) (-β * x ^ (-β - 1)) x :=
    fun x hx => Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  apply MonotoneOn.convexOn_of_deriv (convex_Ioi 0)
  · intro x hx
    exact (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (hd x hx).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [interior_Ioi] at hx hy
    rw [(hd x hx).deriv, (hd y hy).deriv]
    have := Real.rpow_le_rpow_of_nonpos hx hxy (by linarith : -β - 1 ≤ 0)
    nlinarith

/-- Powers `x ^ (-α)`, `α > 1`, summed over all periodic images. -/
theorem periodic_power_rounded (hn : 4 ≤ n) {α : ℝ} (hα : 1 < α) :
    Rounded n (periodic n fun x => x ^ (-α)) := by
  apply periodic_rounded hn (G₁ := fun x => -α * x ^ (-α - 1))
    (G₂ := fun x => α * (α + 1) * x ^ (-α - 2))
  · intro x hx
    exact Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  · intro x hx
    have h := (Real.hasDerivAt_rpow_const (x := x) (p := -α - 1) (Or.inl hx.ne')).const_mul (-α)
    convert h using 1
    rw [show -α - 1 - 1 = -α - 2 by ring]
    ring
  · intro x hx
    have := Real.rpow_pos_of_pos hx (-α - 2)
    have : 0 < α * (α + 1) := by nlinarith
    positivity
  · have h := (convexOn_rpow_neg' (β := α + 2) (by linarith)).smul
      (by nlinarith : 0 ≤ α * (α + 1))
    rw [show -(α + 2) = -α - 2 by ring] at h
    exact h
  · intro h hh1 hh2
    have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hinj : Function.Injective fun k : ℤ => (h : ℤ) + k * n := fun a b hab => by
      have : a * (n : ℤ) = b * n := by simpa using hab
      exact mul_right_cancel₀ hn0 this
    have := (Real.summable_abs_int_rpow hα).comp_injective hinj
    refine this.congr fun k => ?_
    simp

/-- The kernel `r ^ x`, `0 < r < 1`, summed over all periodic images. -/
theorem periodic_geom_rounded (hn : 4 ≤ n) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    Rounded n (periodic n fun x => r ^ x) := by
  have hl : Real.log r < 0 := Real.log_neg h0 h1
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => r ^ x) (Real.log r * r ^ x) x := fun x => by
    have h := (hasDerivAt_id x).const_rpow (a := r) h0
    exact HasDerivAt.congr_deriv h (by simp)
  apply periodic_rounded hn (G₁ := fun x => Real.log r * r ^ x)
    (G₂ := fun x => Real.log r ^ 2 * r ^ x)
  · exact fun x _ => hd x
  · intro x _
    have h := (hd x).const_mul (Real.log r)
    convert h using 1
    ring
  · intro x _
    have := Real.rpow_pos_of_pos h0 x
    have : 0 < Real.log r ^ 2 := by rw [sq]; exact mul_pos_of_neg_of_neg hl hl
    positivity
  · exact ((convexOn_rpow_left h0).subset (Set.subset_univ _) (convex_Ioi 0)).smul (sq_nonneg _)
  · intro h hh1 hh2
    have hnq : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hh : (h : ℝ) ≤ n := by exact_mod_cast (by omega : h ≤ n)
    have hq0 : 0 ≤ r ^ (n : ℝ) := (Real.rpow_pos_of_pos h0 _).le
    have hq1 : r ^ (n : ℝ) < 1 := Real.rpow_lt_one h0.le h1 (by linarith)
    have hgeo := summable_geometric_of_lt_one hq0 hq1
    have hpow : ∀ k : ℕ, (r ^ (n : ℝ)) ^ k = r ^ ((k : ℝ) * n) := fun k => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le, mul_comm]
    apply Summable.of_nat_of_neg_add_one
    · refine (hgeo.mul_left (r ^ (h : ℝ))).congr fun k => ?_
      rw [hpow, ← Real.rpow_add h0]
      congr 1
      push_cast
      exact (abs_of_nonneg (by positivity)).symm
    · refine (hgeo.mul_left (r ^ ((n : ℝ) - h))).congr fun k => ?_
      rw [hpow, ← Real.rpow_add h0]
      congr 1
      push_cast
      have : 0 ≤ (k : ℝ) * n := by positivity
      rw [abs_of_nonpos (by linarith)]
      ring

end Compensation
