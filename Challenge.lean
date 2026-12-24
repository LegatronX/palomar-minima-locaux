module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Local search on a cycle: statements for comparison

Definitions and signatures below are copied from the frozen source, with their original names.
The only proof holes are intentional challenge placeholders. -/

open Finset
noncomputable section

namespace EnergySwap

variable {n : ℕ}

def bval (b : Bool) : ℝ := if b then 1 else 0

def cdist (i j : ZMod n) : ℕ := min (j - i).val (i - j).val

def swapAt (t : ZMod n) (x : ZMod n → Bool) (k : ZMod n) : Bool :=
  x (Equiv.swap (t - 1) t k)

def energy [NeZero n] (g : ℕ → ℝ) (x : ZMod n → Bool) : ℝ :=
  ∑ i : ZMod n, ∑ j : ZMod n,
    if i.val < j.val then bval (x i) * bval (x j) * g (cdist i j) else 0

end EnergySwap

namespace Compensation
open EnergySwap

variable {n : ℕ}

def curv (g : ℕ → ℝ) (h : ℕ) : ℝ := g (h - 1) - 2 * g h + g (h + 1)

def count [NeZero n] (x : ZMod n → Bool) : ℕ := ∑ p : ZMod n, if x p then 1 else 0

def anti (n : ℕ) : ZMod n := ((n / 2 : ℕ) : ZMod n)

def thr (n : ℕ) (g : ℕ → ℝ) : ℝ :=
  if n % 4 = 0 then curv g (n / 4) else curv g ((n - 2) / 4) + curv g ((n + 2) / 4)

def H2 (n : ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ h, 3 ≤ h → h + 2 ≤ n / 2 → 2 * curv g h ≤ curv g (h - 1) + curv g (h + 1)

def gain (n : ℕ) (g : ℕ → ℝ) : ℝ :=
  min (g (n / 2 - 1) - g (n / 2))
    (min (curv g (n / 2 - 1) / 2) (curv g (n / 2 - 1) - (g (n / 2 - 1) - g (n / 2))))

def periodic (n : ℕ) (G : ℝ → ℝ) (h : ℕ) : ℝ := ∑' k : ℤ, G |(h : ℝ) + k * n|

def harm (h : ℕ) : ℝ := 1 / h

def geom (r : ℝ) (h : ℕ) : ℝ := r ^ h

def power (α : ℝ) (h : ℕ) : ℝ := (h : ℝ) ^ (-α)

end Compensation

namespace Compensation.Optimalite
open EnergySwap Compensation

variable {n : ℕ}

def mechBit (a n j : ℕ) : Bool := decide (j * a / n < (j + 1) * a / n)

def IsWeakMin [NeZero n] (g : ℕ → ℝ) (x : ZMod n → Bool) : Prop :=
  ∀ t : ZMod n, x (t - 1) ≠ x t → energy g x ≤ energy g (swapAt t x)

def IsGlobalMin [NeZero n] (g : ℕ → ℝ) (x : ZMod n → Bool) : Prop :=
  ∀ y : ZMod n → Bool, count y = count x → energy g x ≤ energy g y

structure H1 (n : ℕ) (g : ℕ → ℝ) : Prop where
  D_pos : 0 < g (n / 2 - 1) - g (n / 2)
  c_pos : ∀ k, 2 ≤ k → k < n / 2 → 0 < curv g k
  c_mono : ∀ k, 2 ≤ k → k + 1 < n / 2 → curv g (k + 1) ≤ curv g k

def delta (n : ℕ) (g : ℕ → ℝ) : ℝ :=
  if 3 ≤ n / 2 then min (g (n / 2 - 1) - g (n / 2)) (curv g (n / 2 - 1))
  else g (n / 2 - 1) - g (n / 2)

def IsMove (x y : ZMod n → Bool) : Prop := ∃ t : ZMod n, x (t - 1) ≠ x t ∧ y = swapAt t x

def IsDoubleMove (x y : ZMod n → Bool) : Prop :=
  Even n ∧ ∃ t : ZMod n, x (t - 1) ≠ x t ∧ x (t - 1 + anti n) = x (t - 1) ∧
    x (t + anti n) = x t ∧ y = swapAt (t + anti n) (swapAt t x)

def Step [NeZero n] (g : ℕ → ℝ) (x y : ZMod n → Bool) : Prop :=
  (IsMove x y ∨ IsDoubleMove x y) ∧ energy g y < energy g x

def IsTrap [NeZero n] (g : ℕ → ℝ) (x : ZMod n → Bool) : Prop :=
  IsWeakMin g x ∧ ¬ IsGlobalMin g x

def IsStrictMin [NeZero n] (g : ℕ → ℝ) (x : ZMod n → Bool) : Prop :=
  ∀ t : ZMod n, x (t - 1) ≠ x t → energy g x < energy g (swapAt t x)

end Compensation.Optimalite

namespace LocalMinima
open Compensation EnergySwap Optimalite

variable {n : ℕ}

def IsBlockMove [NeZero n] (x y : ZMod n → Bool) : Prop :=
  ∃ S : Finset (ZMod n), S.Nonempty ∧ (∀ p ∈ S, x p = true) ∧ (∃ p, x p = true ∧ p ∉ S) ∧
    (∀ q, y q = true ↔ (x q = true ∧ q ∉ S) ∨ q - 1 ∈ S) ∧ count y = count x

end LocalMinima

namespace LocalMinima
open Compensation EnergySwap Optimalite
variable {n : ℕ} [NeZero n] {g : ℕ → ℝ}

theorem theorem_1_1 (hn : 4 ≤ n) (hg : H1 n g) (x : ZMod n → Bool)
    (h0 : 0 < count x) (h1 : count x < n) (hodd : Odd (Nat.gcd n (count x)))
    (hx : IsWeakMin g x) :
    IsGlobalMin g x ∧ ∃ u : ZMod n, ∀ p : ZMod n, x p = mechBit (count x) n (p - u).val := by sorry

theorem theorem_1_1_odd (hn : 4 ≤ n) (hodd : Odd n) (hg : H1 n g) (x : ZMod n → Bool)
    (hx : IsWeakMin g x) : IsGlobalMin g x := by sorry

theorem theorem_1_2 (hn : 4 ≤ n) (hg : H1 n g) (x : ZMod n → Bool) (hx : ¬ IsGlobalMin g x) :
    ∃ y, (IsMove x y ∨ IsDoubleMove x y) ∧ energy g y ≤ energy g x - delta n g / 2 := by sorry

theorem theorem_1_2_part1 (hn : 4 ≤ n) (hg : H1 n g) :
    (∀ f : ℕ → ZMod n → Bool, ¬ ∀ k, Step g (f k) (f (k + 1))) ∧
      ∀ x : ZMod n → Bool, (∀ y, ¬ Step g x y) → IsGlobalMin g x := by sorry

theorem theorem_1_2_part2 (hn : 4 ≤ n) (hg : H1 n g) (x : ZMod n → Bool) (hx : IsTrap g x) :
    ∃ y, IsDoubleMove x y ∧ energy g y < energy g x := by sorry

theorem theorem_1_2_part3 (hn : 4 ≤ n) (hg : H1 n g) (x : ZMod n → Bool) (hx : IsTrap g x) :
    Even n ∧ Even (count x) ∧ 4 ≤ count x ∧
      ∃ p q : ZMod n, x p = true ∧ x (p + anti n) = true ∧ x q = true ∧ x (q + anti n) = true ∧
        p ≠ p + anti n ∧ q ≠ q + anti n ∧ p ≠ q ∧ p ≠ q + anti n ∧ p + anti n ≠ q ∧
        p + anti n ≠ q + anti n := by sorry

theorem theorem_1_3 (hn : 6 ≤ n) (hg : H1 n g)
    (hD : g (n / 2 - 1) - g (n / 2) < curv g (n / 2 - 1)) (x : ZMod n → Bool)
    (hx : ¬ IsGlobalMin g x) :
    0 < gain n g ∧ ∃ y, IsMove x y ∧ energy g y ≤ energy g x - gain n g := by sorry

theorem theorem_1_3_no_trap (hn : 6 ≤ n) (hg : H1 n g)
    (hD : g (n / 2 - 1) - g (n / 2) < curv g (n / 2 - 1)) (x : ZMod n → Bool)
    (hx : IsWeakMin g x) : IsGlobalMin g x := by sorry

theorem theorem_1_3_gain (hD : 2 * (g (n / 2 - 1) - g (n / 2)) ≤ curv g (n / 2 - 1)) :
    gain n g = g (n / 2 - 1) - g (n / 2) := by sorry

theorem corollary_1_4 (hn : 4 ≤ n) {Φ Φ₁ Φ₂ : ℝ → ℝ}
    (hsymm : ∀ x : ℝ, 0 < x → x < n → Φ (n - x) = Φ x)
    (hd₁ : ∀ x : ℝ, 0 < x → x < n → HasDerivAt Φ (Φ₁ x) x)
    (hd₂ : ∀ x : ℝ, 0 < x → x < n → HasDerivAt Φ₁ (Φ₂ x) x)
    (hpos : ∀ x : ℝ, 0 < x → x ≤ n / 2 → 0 < Φ₂ x)
    (hanti : ∀ x y : ℝ, 0 < x → x ≤ y → y ≤ n / 2 → Φ₂ y ≤ Φ₂ x)
    (x : ZMod n → Bool) (hx : IsWeakMin (fun h : ℕ => Φ h) x) :
    IsGlobalMin (fun h : ℕ => Φ h) x := by sorry

theorem corollary_1_4_chord (hn : 4 ≤ n) {α : ℝ} (hα : 0 < α) (x : ZMod n → Bool)
    (hx : IsWeakMin (fun h : ℕ => Real.sin (Real.pi * h / n) ^ (-α)) x) :
    IsGlobalMin (fun h : ℕ => Real.sin (Real.pi * h / n) ^ (-α)) x := by sorry

theorem corollary_1_4_log (hn : 4 ≤ n) (x : ZMod n → Bool)
    (hx : IsWeakMin (fun h : ℕ => -Real.log (Real.sin (Real.pi * h / n))) x) :
    IsGlobalMin (fun h : ℕ => -Real.log (Real.sin (Real.pi * h / n))) x := by sorry

theorem corollary_1_4_periodic (hn : 4 ≤ n) {G G₁ G₂ : ℝ → ℝ}
    (hd₁ : ∀ x, 0 < x → HasDerivAt G (G₁ x) x) (hd₂ : ∀ x, 0 < x → HasDerivAt G₁ (G₂ x) x)
    (hpos : ∀ x, 0 < x → 0 < G₂ x) (hconv : ConvexOn ℝ (Set.Ioi 0) G₂)
    (hs : ∀ h : ℕ, 1 ≤ h → h ≤ n / 2 → Summable fun k : ℤ => G |(h : ℝ) + k * n|)
    (x : ZMod n → Bool) (hx : IsWeakMin (periodic n G) x) : IsGlobalMin (periodic n G) x := by sorry

theorem corollary_1_4_periodic_power (hn : 4 ≤ n) {α : ℝ} (hα : 1 < α) (x : ZMod n → Bool)
    (hx : IsWeakMin (periodic n fun x => x ^ (-α)) x) :
    IsGlobalMin (periodic n fun x => x ^ (-α)) x := by sorry

theorem corollary_1_4_periodic_geom (hn : 4 ≤ n) {r : ℝ} (h0 : 0 < r) (h1 : r < 1)
    (x : ZMod n → Bool) (hx : IsWeakMin (periodic n fun x => r ^ x) x) :
    IsGlobalMin (periodic n fun x => r ^ x) x := by sorry

theorem theorem_1_5_part1 (hn : 8 ≤ n) (hev : Even n) (hg : H1 n g)
    (hD : thr n g ≤ g (n / 2 - 1) - g (n / 2)) :
    ∃ x : ZMod n → Bool, count x = 4 ∧ IsTrap g x ∧
      (thr n g < g (n / 2 - 1) - g (n / 2) → IsStrictMin g x) := by sorry

theorem theorem_1_5_part2 (hn : 8 ≤ n) (hev : Even n) (h : 4 ∣ n ∨ n < 210) (hg : H1 n g)
    (hg2 : H2 n g) (hD : g (n / 2 - 1) - g (n / 2) < thr n g) (x : ZMod n → Bool)
    (hx : IsWeakMin g x) : IsGlobalMin g x := by sorry

theorem theorem_1_5_part3 (hn : 8 ≤ n) (h : n % 4 = 2) (hg : H1 n g) (hg2 : H2 n g)
    (hD : g (n / 2 - 1) - g (n / 2) < thr n g / 2) (x : ZMod n → Bool)
    (hx : IsWeakMin g x) : IsGlobalMin g x := by sorry

theorem theorem_1_5_part4 (hn : 8 ≤ n) (hev : Even n) (hg : H1 n g) (hg2 : H2 n g) :
    (∃ x : ZMod n → Bool, count x = 4 ∧ IsTrap g x) ↔
      thr n g ≤ g (n / 2 - 1) - g (n / 2) := by sorry

theorem theorem_1_6 : ∃ g : ℕ → ℝ, H1 1122 g ∧ H2 1122 g ∧
    g (1122 / 2 - 1) - g (1122 / 2) < thr 1122 g ∧
    ∃ x : ZMod 1122 → Bool, count x = 374 ∧ IsTrap g x ∧ IsStrictMin g x := by sorry

theorem corollary_1_7 :
    (∀ x : ZMod n → Bool, IsWeakMin harm x → IsGlobalMin harm x) ↔
      (Odd n ∨ (4 ∣ n ∧ n ≤ 28) ∨ (n % 4 = 2 ∧ n ≤ 62)) := by sorry

theorem corollary_1_7_traps (h : (4 ∣ n ∧ 28 < n) ∨ (n % 4 = 2 ∧ 62 < n)) :
    ∃ x : ZMod n → Bool, count x = 4 ∧ IsTrap harm x ∧ IsStrictMin harm x := by sorry

theorem corollary_1_8 {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    (∀ (n : ℕ) [NeZero n], 4 ≤ n → ∀ x : ZMod n → Bool,
      IsWeakMin (geom r) x → IsGlobalMin (geom r) x) ↔ r < (Real.sqrt 5 - 1) / 2 := by sorry

theorem corollary_1_9 {α : ℝ} (hα : 0 < α) :
    (∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n], n₀ ≤ n → Even n →
      ∃ x : ZMod n → Bool, count x = 4 ∧ IsTrap (power α) x ∧ IsStrictMin (power α) x) ∧
    ∀ (n : ℕ) [NeZero n], Odd n → ∀ x : ZMod n → Bool, ¬ IsTrap (power α) x := by sorry

theorem proposition_6_1 (hmono : ∀ k, 1 ≤ k → k < n / 2 → g (k + 1) ≤ g k)
    (hc : ∀ k, 2 ≤ k → k < n / 2 → 0 ≤ curv g k) (hn : 4 ≤ n)
    (x : ZMod n → Bool) (hx : ¬ IsGlobalMin g x) :
    ∃ y, IsBlockMove x y ∧ energy g y < energy g x := by sorry

end LocalMinima
