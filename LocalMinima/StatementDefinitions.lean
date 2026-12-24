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
This module contains definitions only. -/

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

