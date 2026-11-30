/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.SetTheory.Cardinal.Basic

/-!
# Occurrences of `1` in Pascal's Triangle

This file uses Mathlib's inductive definition of binomial coefficients `Nat.choose`
(defined recursively by Pascal's rule in `Mathlib.Data.Nat.Choose.Basic`) to formalize
Pascal's triangle and prove that `1` occurs countably infinitely many times in it.
-/

@[expose] public section

open scoped Cardinal

namespace SingmastersConjecture

/-- Base case `(0, 0)` of Pascal's rule for `Nat.choose`. -/
theorem choose_zero_zero : Nat.choose 0 0 = 1 :=
  rfl

/-- Base case `(0, k + 1)` of Pascal's rule for `Nat.choose`. -/
theorem choose_zero_succ_eq (k : ℕ) : Nat.choose 0 (k + 1) = 0 :=
  Nat.choose_zero_succ k

/-- Left-boundary case `(n + 1, 0)` of Pascal's rule for `Nat.choose`. -/
theorem choose_succ_zero_eq (n : ℕ) : Nat.choose (n + 1) 0 = 1 :=
  Nat.choose_zero_right (n + 1)

/-- Recursive Pascal's-rule step `(n + 1, k + 1)` for `Nat.choose`. -/
theorem choose_succ_succ_eq (n k : ℕ) :
    Nat.choose (n + 1) (k + 1) = Nat.choose n k + Nat.choose n (k + 1) :=
  Nat.choose_succ_succ n k

/-- Every entry on the left edge `(n, 0)` of Pascal's triangle equals `1`. -/
theorem choose_left_edge (n : ℕ) : Nat.choose n 0 = 1 := by
  cases n with
  | zero => exact choose_zero_zero
  | succ n => exact choose_succ_zero_eq n

/-- Every entry on the right edge `(n, n)` of Pascal's triangle equals `1`,
proved inductively from Pascal's rule. -/
theorem choose_right_edge (n : ℕ) : Nat.choose n n = 1 := by
  induction n with
  | zero => exact choose_zero_zero
  | succ n ih =>
    rw [choose_succ_succ_eq, ih, Nat.choose_succ_self]

/-- The set of valid `(row, column)` coordinates in Pascal's triangle, i.e. `k ≤ n`. -/
def coords : Set (ℕ × ℕ) :=
  { p | p.2 ≤ p.1 }

/-- The set of positions `(n, k)` in Pascal's triangle whose entry `Nat.choose n k` equals `1`. -/
def ones : Set (ℕ × ℕ) :=
  { p | p ∈ coords ∧ Nat.choose p.1 p.2 = 1 }

/-- Any pair `(n, k)` with `Nat.choose n k = 1` automatically lies in Pascal's triangle
(`k ≤ n`), because entries with `n < k` are `0`. -/
theorem ones_eq_choose_eq_one : ones = { p : ℕ × ℕ | Nat.choose p.1 p.2 = 1 } := by
  ext ⟨n, k⟩
  simp only [ones, coords, Set.mem_ofPred_eq, and_iff_right_iff_imp]
  intro h
  by_contra hnk
  have hlt : n < k := Nat.lt_of_not_ge hnk
  rw [Nat.choose_eq_zero_of_lt hlt] at h
  exact Nat.zero_ne_one h

/-- The set of occurrences of `1` in Pascal's triangle is countable (as a subset of `ℕ × ℕ`). -/
theorem ones_countable : ones.Countable :=
  Set.to_countable ones

/-- The set of occurrences of `1` in Pascal's triangle is infinite, witnessed by the left edge
`n ↦ (n, 0)`. -/
theorem ones_infinite : ones.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n, 0)) ?_ ?_
  · intro m n h
    exact (Prod.mk.inj h).1
  · intro n
    exact ⟨Nat.zero_le n, choose_left_edge n⟩

/-- `1` occurs countably infinitely many times in Pascal's triangle (`Countable` and `Infinite`). -/
theorem ones_countable_and_infinite : ones.Countable ∧ ones.Infinite :=
  ⟨ones_countable, ones_infinite⟩

/-- Equivalently, the subtype of occurrences of `1` in Pascal's triangle is `Denumerable`
(in bijection with `ℕ`). -/
theorem ones_nonempty_denumerable : Nonempty (Denumerable ones) :=
  Set.countable_infinite_iff_nonempty_denumerable.mp ones_countable_and_infinite

/-- Equivalently, the cardinality of the occurrences of `1` in Pascal's triangle is `ℵ₀`. -/
theorem ones_cardinal_eq_aleph0 : #ones = ℵ₀ := by
  obtain ⟨_⟩ := ones_nonempty_denumerable
  exact Cardinal.mk_denumerable ones

end SingmastersConjecture
