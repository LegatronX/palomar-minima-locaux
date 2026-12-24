module

public import LocalMinima.Global

@[expose] public section

/-
  n ∈ {1, 2, 3}: two configurations with the same number of points are rotations of each other
  (checked by `decide` in the Lean kernel, not by native_decide), so every configuration is a
  global minimizer.
-/

namespace Compensation
namespace Optimalite

open EnergySwap

/-- If all configurations with the same number of points are rotations of each other, every
configuration is a global minimizer. -/
theorem global_of_all_rotations {n : ℕ} [NeZero n] (g : ℕ → ℝ)
    (hrot : ∀ x y : ZMod n → Bool, count x = count y → ∃ k : ZMod n, x = rot k y)
    (x : ZMod n → Bool) : IsGlobalMin g x := by
  intro y hy
  obtain ⟨k, hk⟩ := hrot y x hy
  rw [hk, energy_rot]

theorem rotations_C3 :
    ∀ x y : ZMod 3 → Bool, count x = count y → ∃ k : ZMod 3, x = rot k y := by
  decide

theorem rotations_C2 :
    ∀ x y : ZMod 2 → Bool, count x = count y → ∃ k : ZMod 2, x = rot k y := by
  decide

theorem rotations_C1 :
    ∀ x y : ZMod 1 → Bool, count x = count y → ∃ k : ZMod 1, x = rot k y := by
  decide

theorem weak_min_is_global_C3 (g : ℕ → ℝ) (x : ZMod 3 → Bool) (_hw : IsWeakMin g x) :
    IsGlobalMin g x := global_of_all_rotations g rotations_C3 x

theorem weak_min_is_global_C2 (g : ℕ → ℝ) (x : ZMod 2 → Bool) (_hw : IsWeakMin g x) :
    IsGlobalMin g x := global_of_all_rotations g rotations_C2 x

theorem weak_min_is_global_C1 (g : ℕ → ℝ) (x : ZMod 1 → Bool) (_hw : IsWeakMin g x) :
    IsGlobalMin g x := global_of_all_rotations g rotations_C1 x

end Optimalite
end Compensation
