module

public import LocalMinima.SignSound

@[expose] public section

/-!
# The sign lemma (Lemma 4.4) for `3 ≤ J ≤ 33`

A nonconstant cyclic sign sequence of odd length `J ≤ 33` with fewer negative than positive signs
has a good negative sign. We rotate the sequence to the last minimum of its walk; the
search of `SignSearch.lean` then has few cases and is evaluated by the kernel, piece by piece.
-/

open Finset

namespace Compensation.Sign

set_option maxRecDepth 100000

-- One evaluation after the other, so that the memory of each is released before the next one.
set_option Elab.async false

/-- The search succeeds at a prefix if it succeeds after the only possible next sign. -/
theorem search_step1 {J b fuel d x c : ℕ} (hd : Nat.blt d J = true)
    (h : Nat.blt (d + 1) (2 * (c + 1)) = true) (h1 : search J b fuel (d + 1) x c = true) :
    search J b (fuel + 1) d x c = true := by
  simp only [search, hd, h, h1, Bool.true_and, Bool.true_or, Bool.or_true]

/-- The search succeeds at a prefix if it succeeds after both signs. -/
theorem search_step2 {J b fuel d x c : ℕ} (hd : Nat.blt d J = true)
    (h1 : search J b fuel (d + 1) x c = true)
    (h2 : search J b fuel (d + 1) (x + 2 ^ d) (c + 1) = true) :
    search J b (fuel + 1) d x c = true := by
  simp only [search, hd, h1, h2, Bool.true_and, Bool.or_true]

/-! For large `J` the search is cut into subtrees, each evaluated by its own lemma `sJ_k`; this
keeps the memory needed by the kernel below 3 GB. -/

theorem s33_0 : search 33 16 28 7 1 1 = true := by decide +kernel
theorem s33_1 : search 33 16 27 8 65 2 = true := by decide +kernel
theorem s33_2 : search 33 16 26 9 193 3 = true := by decide +kernel
theorem s33_3 : search 33 16 25 10 449 4 = true := by decide +kernel
theorem s33_4 : search 33 16 25 10 961 5 = true := by decide +kernel
theorem s33_5 : search 33 16 27 8 33 2 = true := by decide +kernel
theorem s33_6 : search 33 16 26 9 161 3 = true := by decide +kernel
theorem s33_7 : search 33 16 26 9 417 4 = true := by decide +kernel
theorem s33_8 : search 33 16 27 8 97 3 = true := by decide +kernel
theorem s33_9 : search 33 16 27 8 225 4 = true := by decide +kernel
theorem s33_10 : search 33 16 28 7 17 2 = true := by decide +kernel
theorem s33_11 : search 33 16 28 7 81 3 = true := by decide +kernel
theorem s33_12 : search 33 16 29 6 49 3 = true := by decide +kernel
theorem s33_13 : search 33 16 28 7 9 2 = true := by decide +kernel
theorem s33_14 : search 33 16 28 7 73 3 = true := by decide +kernel
theorem s33_15 : search 33 16 29 6 41 3 = true := by decide +kernel
theorem search_33 : search 33 16 33 2 1 1 = true :=
  search_step1 rfl rfl
    (search_step2 rfl
      (search_step2 rfl
        (search_step2 rfl
          (search_step2 rfl
            s33_0
            (search_step2 rfl
              s33_1
              (search_step2 rfl
                s33_2
                (search_step2 rfl
                  s33_3
                  s33_4))))
          (search_step2 rfl
            (search_step2 rfl
              s33_5
              (search_step2 rfl
                s33_6
                s33_7))
            (search_step2 rfl
              s33_8
              s33_9)))
        (search_step2 rfl
          (search_step2 rfl
            s33_10
            s33_11)
          s33_12))
      (search_step1 rfl rfl
        (search_step2 rfl
          (search_step2 rfl
            s33_13
            s33_14)
          s33_15)))
theorem s31_0 : search 31 15 27 6 1 1 = true := by decide +kernel
theorem s31_1 : search 31 15 27 6 33 2 = true := by decide +kernel
theorem s31_2 : search 31 15 27 6 17 2 = true := by decide +kernel
theorem s31_3 : search 31 15 27 6 49 3 = true := by decide +kernel
theorem s31_4 : search 31 15 29 4 9 2 = true := by decide +kernel
theorem search_31 : search 31 15 31 2 1 1 = true :=
  search_step1 rfl rfl
    (search_step2 rfl
      (search_step2 rfl
        (search_step2 rfl
          s31_0
          s31_1)
        (search_step2 rfl
          s31_2
          s31_3))
      s31_4)
theorem s29_0 : search 29 14 26 5 1 1 = true := by decide +kernel
theorem s29_1 : search 29 14 26 5 17 2 = true := by decide +kernel
theorem s29_2 : search 29 14 27 4 9 2 = true := by decide +kernel
theorem search_29 : search 29 14 29 2 1 1 = true :=
  search_step1 rfl rfl
    (search_step2 rfl
      (search_step2 rfl
        s29_0
        s29_1)
      s29_2)
theorem search_27 : search 27 13 27 2 1 1 = true := by decide +kernel
theorem search_25 : search 25 12 25 2 1 1 = true := by decide +kernel
theorem search_23 : search 23 11 23 2 1 1 = true := by decide +kernel
theorem search_21 : search 21 10 21 2 1 1 = true := by decide +kernel
theorem search_19 : search 19 9 19 2 1 1 = true := by decide +kernel
theorem search_17 : search 17 8 17 2 1 1 = true := by decide +kernel
theorem search_15 : search 15 7 15 2 1 1 = true := by decide +kernel
theorem search_13 : search 13 6 13 2 1 1 = true := by decide +kernel
theorem search_11 : search 11 5 11 2 1 1 = true := by decide +kernel
theorem search_9 : search 9 4 9 2 1 1 = true := by decide +kernel
theorem search_7 : search 7 3 7 2 1 1 = true := by decide +kernel
theorem search_5 : search 5 2 5 2 1 1 = true := by decide +kernel
theorem search_3 : search 3 1 3 2 1 1 = true := by decide +kernel

theorem search_all {b : ℕ} (hb : 1 ≤ b) (hb16 : b ≤ 16) :
    search (2 * b + 1) b (2 * b + 1) 2 1 1 = true := by
  interval_cases b
  exacts [search_3, search_5, search_7, search_9, search_11, search_13, search_15, search_17,
    search_19, search_21, search_23, search_25, search_27, search_29, search_31, search_33]

end Compensation.Sign
