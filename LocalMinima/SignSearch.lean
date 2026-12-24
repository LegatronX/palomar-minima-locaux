module

@[expose] public section

/-!
# A pruned search on cyclic sign sequences

`search J b` returns `true` if every cyclic sequence of length `J` with a negative sign at `0`,
at most `b` negative signs, and more positive than negative signs in every window `1, …, e`,
has a "good" negative sign. Soundness is proved in `SignLemma.lean`; the kernel evaluates the
search. A partial sequence is a prefix of length `d`, stored as the bit mask `x` of its negative
signs; `c` is their number.
-/

namespace Compensation.Sign

/-- Right neighbour at distance `q` of `i` on the cycle of length `J`. -/
def rgt (J i q : Nat) : Nat := bif Nat.blt (i + q) J then i + q else i + q - J

/-- Left neighbour at distance `q` of `i` on the cycle of length `J`. -/
def lft (J i q : Nat) : Nat := bif Nat.ble q i then i - q else i + J - q

/-- Number (0 or 1) of unassigned places among `p`. -/
def una (d p : Nat) : Nat := bif Nat.ble d p then 1 else 0

/-- Bit of the mask, as a number. -/
def bit (x p : Nat) : Nat := (x >>> p) % 2

/-- Worst case test for the sign at `i`: `r` negative signs are still to be placed. -/
def loop (J d r x i : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => true
  | fuel + 1, q, A, U, S =>
    let A' := A + bit x (rgt J i q) + bit x (lft J i q)
    let U' := U + una d (rgt J i q) + una d (lft J i q)
    let N := A' + Nat.min r U'
    bif Nat.ble N (S + q) then loop J d r x i fuel (q + 1) A' U' (S + q - N) else false

/-- Is some negative sign of the prefix good for every completion? Only ends of negative blocks
are tested. -/
def anyGood (J b d r x : Nat) : Nat → Bool
  | 0 => false
  | i + 1 =>
    (Nat.beq (bit x i) 1 && (Nat.blt (bit x (i + 1) + bit x (i - 1)) 2 &&
      loop J d r x i (b - 1) 1 0 0 0)) || anyGood J b d r x i

/-- The search. -/
def search (J b : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | fuel + 1, d, x, c =>
    anyGood J b d (b - c) x d ||
      (Nat.blt d J && search J b fuel (d + 1) x c &&
        (Nat.blt (d + 1) (2 * (c + 1)) || search J b fuel (d + 1) (x + 2 ^ d) (c + 1)))

end Compensation.Sign
