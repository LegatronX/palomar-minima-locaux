module

@[expose] public section

/-!
# The trap on `C_1122`: data and integer check

The word has period `561`; `word` is the mask of its points. The kernel is an explicit
polynomial with integer values. `allMoves` compares, for each available move, the two integer
sums whose difference is the cost.
-/

namespace Compensation.Below

/-- The points in `[0, 561)`: the vertex `3 i` if `s_i = -1` and `3 i - 1` if `s_i = 1`, where
`s` has consecutive blocks `-^26 +^35 -^41 +^35 -^26 +^24`. -/
def word : Nat :=
  0x24924924924924924949249249249249249248924924924924924924924924929249249249249249249249249249248924924924924924924924924929249249249249249249

/-- Bit of the periodic word. -/
def pt (k : Nat) : Nat := (word >>> (k % 561)) % 2

/-- First difference `g j - g (j + 1)` of the kernel. -/
def step (j : Nat) : Nat :=
  19999999 + 10000000 * (560 - j) + 1000 * ((78 - j) * (77 - j) / 2) + (255 - j) * (254 - j) / 2

/-- `f 1 + … + f k`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumTo f k + f (k + 1)

/-- The move across the edge `{i - 1, i}`, if available, raises the energy. -/
def moveOk (i : Nat) : Bool :=
  let p := sumTo (fun j => step j * pt (i + j)) 560
  let q := sumTo (fun j => step j * pt (i + 1121 - j)) 560
  bif Nat.beq (pt (i + 1121)) (pt i) then true
  else bif Nat.beq (pt i) 0 then Nat.blt q p else Nat.blt p q

/-- All moves with `i < k`. -/
def allMoves : Nat → Bool
  | 0 => true
  | k + 1 => moveOk k && allMoves k

/-- The moves with `lo ≤ i < lo + k`. -/
def movesFrom (lo : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => moveOk (lo + k) && movesFrom lo k

theorem allMoves_add {lo : Nat} (h : allMoves lo = true) :
    ∀ k, movesFrom lo k = true → allMoves (lo + k) = true
  | 0, _ => h
  | k + 1, hk => by
    rw [movesFrom, Bool.and_eq_true] at hk
    show (moveOk (lo + k) && allMoves (lo + k)) = true
    rw [hk.1, allMoves_add h k hk.2]
    rfl

/-! The moves are evaluated in seven parts, one after the other; this keeps the memory needed by
the kernel low. -/

set_option Elab.async false
set_option maxRecDepth 100000

theorem moves_0 : movesFrom 0 81 = true := by decide +kernel
theorem moves_1 : movesFrom 81 81 = true := by decide +kernel
theorem moves_2 : movesFrom 162 81 = true := by decide +kernel
theorem moves_3 : movesFrom 243 81 = true := by decide +kernel
theorem moves_4 : movesFrom 324 81 = true := by decide +kernel
theorem moves_5 : movesFrom 405 81 = true := by decide +kernel
theorem moves_6 : movesFrom 486 75 = true := by decide +kernel

theorem allMoves_eq : allMoves 561 = true :=
  have h0 : allMoves 81 = true := allMoves_add (lo := 0) rfl 81 moves_0
  have h1 : allMoves 162 = true := allMoves_add h0 81 moves_1
  have h2 : allMoves 243 = true := allMoves_add h1 81 moves_2
  have h3 : allMoves 324 = true := allMoves_add h2 81 moves_3
  have h4 : allMoves 405 = true := allMoves_add h3 81 moves_4
  have h5 : allMoves 486 = true := allMoves_add h4 81 moves_5
  have h6 : allMoves 561 = true := allMoves_add h5 75 moves_6
  h6

end Compensation.Below
