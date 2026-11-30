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

public import Mathlib
public import SingmastersConjecture.FourFive.Defs
public import SingmastersConjecture.FourFive.Sieve.Defs

/-!
# Mordell–Weil Sieve Stage 1 Filters0 (Pillar 6)

Proves `sieve45_stage1_filters_0` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Filters0`). -/
theorem sieve45_stage1_filters_0 (m : Fin 4 → ℤ)
    (hpred_0 : Nat.testBit 0x5368f6 ((((((m 0 + m 1) % (2 : ℤ)) * (2 : ℤ) + ((m 0 +
      m 2) % (2 : ℤ))) * (6 : ℤ) + (((2 : ℤ) * m 0 + (5 : ℤ) * m 1 + m 3) % (6 : ℤ)))).toNat) =
      true)
    (hpred_1 : Nat.testBit 0x8a20848900c1824502 ((((((m 0 + m 1) % (2 : ℤ)) * (2 : ℤ) + ((m 0 +
      m 2) % (2 : ℤ))) * (18 : ℤ) + (((17 : ℤ) * m 0 + (14 : ℤ) * m 1 + (12 : ℤ) * m 2 +
      m 3) % (18 : ℤ)))).toNat) = true)
    (hpred_2 : Nat.testBit 0x6 (((m 0 + m 1 + (2 : ℤ) * m 2 + m 3) % (3 : ℤ)).toNat) = true)
    (hpred_3 : Nat.testBit 0x132 (((m 0 + (4 : ℤ) * m 1 + (8 : ℤ) * m 2 + m 3) % (9 : ℤ)).toNat) =
      true)
    (hpred_4 : Nat.testBit 0x3e ((((3 : ℤ) * m 0 + (2 : ℤ) * m 1 + (4 : ℤ) * m 2 +
      (4 : ℤ) * m 3) % (6 : ℤ)).toNat) = true)
    (hpred_5 : Nat.testBit 0x790fb6d5f ((((m 0 + m 2) % (2 : ℤ)) * (18 : ℤ) + (((2 : ℤ) * m 0 +
      (14 : ℤ) * m 1 + (15 : ℤ) * m 2 + m 3) % (18 : ℤ))).toNat) = true)
    (hpred_6 : Nat.testBit 0x12f34 ((((9 : ℤ) * m 0 + (2 : ℤ) * m 1 + (10 : ℤ) * m 2 +
      (10 : ℤ) * m 3) % (18 : ℤ)).toNat) = true)
    (hpred_7 : Nat.testBit 0x37 ((((2 : ℤ) * m 0 + m 1 + m 2 + (4 : ℤ) * m 3) % (6 : ℤ)).toNat) =
      true)
    (hpred_8 : Nat.testBit 0x1800000300430018400100001001060a2d00 ((((((m 1 +
      m 2) % (2 : ℤ)) * (2 : ℤ) + ((m 1 + m 3) % (2 : ℤ))) * (36 : ℤ) + (((17 : ℤ) * m 0 +
      (5 : ℤ) * m 1 + (12 : ℤ) * m 2 + (28 : ℤ) * m 3) % (36 : ℤ)))).toNat) = true)
    (hpred_9 : Nat.testBit 0xf5e ((((9 : ℤ) * m 0 + (3 : ℤ) * m 1 + (8 : ℤ) * m 2 +
      (10 : ℤ) * m 3) % (12 : ℤ)).toNat) = true)
    (hpred_10 : Nat.testBit 0x9f2 ((((8 : ℤ) * m 0 + (7 : ℤ) * m 1 + m 2 +
      (4 : ℤ) * m 3) % (12 : ℤ)).toNat) = true)
    (hpred_11 : Nat.testBit 0x70882994285f9c529 ((((m 0 + m 3) % (2 : ℤ)) * (36 : ℤ) +
      (((29 : ℤ) * m 0 + (14 : ℤ) * m 1 + (15 : ℤ) * m 2 + (28 : ℤ) * m 3) % (36 : ℤ))).toNat) =
      true)
    (hpred_12 : Nat.testBit 0x80801c114404c18710b82008c810c0107 (((((3 : ℤ) * m 0 + (2 : ℤ) * m 1 +
      m 2) % (4 : ℤ)) * (36 : ℤ) + (((2 : ℤ) * m 0 + (14 : ℤ) * m 1 + (33 : ℤ) * m 2 +
      m 3) % (36 : ℤ))).toNat) = true)
    (hpred_13 : Nat.testBit 0xceffff ((((7 : ℤ) * m 0 + (23 : ℤ) * m 1 + (15 : ℤ) * m 2 +
      m 3) % (24 : ℤ)).toNat) = true)
    (hpred_14 : Nat.testBit 0xdffe ((((m 0 + m 2) % (4 : ℤ)) * (4 : ℤ) + (((2 : ℤ) * m 0 + m 1 +
      (2 : ℤ) * m 3) % (4 : ℤ))).toNat) = true)
    (hpred_15 : Nat.testBit 0x7fcb1afbffbf ((((((m 1) % (2 : ℤ)) * (2 : ℤ) + ((m 0 +
      m 3) % (2 : ℤ))) * (12 : ℤ) + (((5 : ℤ) * m 0 + m 1 + (11 : ℤ) * m 2 +
      (10 : ℤ) * m 3) % (12 : ℤ)))).toNat) = true)
    (hpred_16 : Nat.testBit 0xfbfff3 ((((m 1) % (2 : ℤ)) * (12 : ℤ) + (((4 : ℤ) * m 0 +
      (9 : ℤ) * m 1 + (7 : ℤ) * m 2 + m 3) % (12 : ℤ))).toNat) = true)
    (hpred_17 : Nat.testBit 0xeffb7f ((((m 1 + m 2) % (2 : ℤ)) * (12 : ℤ) + (((6 : ℤ) * m 0 +
      (7 : ℤ) * m 1 + (11 : ℤ) * m 2 + m 3) % (12 : ℤ))).toNat) = true)
    : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (2 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (2 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (2 : ℤ) + qd1 * (2 : ℤ) + qd2 * (0 : ℤ) + qd3 * (6 : ℤ) →
    (Nat.testBit 0x5368f6 ((((1 * n0 + 1 * n1) % 2) * 2 + ((1 * n0 + 1 * n2) % 2)) * 6 + ((2 * n0 +
      5 * n1 + 1 * n3) % 6))) = true) ∧
    (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (2 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (2 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (2 : ℤ) + qd1 * (8 : ℤ) + qd2 * (12 : ℤ) + qd3 * (18 : ℤ) →
    (Nat.testBit 0x8a20848900c1824502 ((((1 * n0 + 1 * n1) % 2) * 2 + ((1 * n0 +
      1 * n2) % 2)) * 18 + ((17 * n0 + 14 * n1 + 12 * n2 + 1 * n3) % 18))) = true) ∧
    (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (2 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (4 : ℤ) + qd1 * (4 : ℤ) + qd2 * (6 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (8 : ℤ) + qd1 * (14 : ℤ) + qd2 * (0 : ℤ) + qd3 * (18 : ℤ) →
    (Nat.testBit 0x6 (((1 * n0 + 1 * n1 + 2 * n2 + 1 * n3) % 3))) = true) ∧
    (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (2 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (10 : ℤ) + qd1 * (4 : ℤ) + qd2 * (18 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (8 : ℤ) + qd1 * (14 : ℤ) + qd2 * (0 : ℤ) + qd3 * (18 : ℤ) →
    (Nat.testBit 0x132 (((1 * n0 + 4 * n1 + 8 * n2 + 1 * n3) % 9))) = true) ∧
    (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (6 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (10 : ℤ) + qd1 * (12 : ℤ) + qd2 * (18 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (8 : ℤ) + qd1 * (6 : ℤ) + qd2 * (0 : ℤ) + qd3 * (18 : ℤ) →
    (Nat.testBit 0x790fb6d5f (((1 * n0 + 1 * n2) % 2) * 18 + ((2 * n0 + 14 * n1 + 15 * n2 +
      1 * n3) % 18)) && Nat.testBit 0x3e (((3 * n0 + 2 * n1 + 4 * n2 + 4 * n3) % 6))) = true) ∧
    (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (18 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (10 : ℤ) + qd1 * (0 : ℤ) + qd2 * (18 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (8 : ℤ) + qd1 * (0 : ℤ) + qd2 * (0 : ℤ) + qd3 * (18 : ℤ) →
    (Nat.testBit 0x12f34 (((9 * n0 + 2 * n1 + 10 * n2 + 10 * n3) % 18))) = true) ∧
    (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (6 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (18 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (12 : ℤ) + qd1 * (0 : ℤ) + qd2 * (18 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (6 : ℤ) + qd1 * (0 : ℤ) + qd2 * (0 : ℤ) + qd3 * (18 : ℤ) →
    (Nat.testBit 0x37 (((2 * n0 + 1 * n1 + 1 * n2 + 4 * n3) % 6))) = true) ∧
    (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (6 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (18 : ℤ) + qd1 * (36 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (12 : ℤ) + qd1 * (0 : ℤ) + qd2 * (18 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (6 : ℤ) + qd1 * (0 : ℤ) + qd2 * (0 : ℤ) + qd3 * (18 : ℤ) →
    (Nat.testBit 0x1800000300430018400100001001060a2d00 ((((1 * n1 + 1 * n2) % 2) * 2 + ((1 * n1 +
      1 * n3) % 2)) * 36 + ((17 * n0 + 5 * n1 + 12 * n2 + 28 *
      n3) % 36)) && Nat.testBit 0xf5e (((9 * n0 + 3 * n1 + 8 * n2 + 10 * n3) % 12))) = true) ∧
    (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (6 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (18 : ℤ) + qd1 * (36 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (30 : ℤ) + qd1 * (0 : ℤ) + qd2 * (36 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (6 : ℤ) + qd1 * (0 : ℤ) + qd2 * (0 : ℤ) + qd3 * (18 : ℤ) →
    (Nat.testBit 0x70882994285f9c529 (((1 * n0 + 1 * n3) % 2) * 36 + ((29 * n0 + 14 * n1 +
      15 * n2 + 28 * n3) % 36)) && Nat.testBit 0x9f2 (((8 * n0 + 7 * n1 + 1 * n2 +
      4 * n3) % 12))) = true) ∧
    (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (6 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (18 : ℤ) + qd1 * (36 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (30 : ℤ) + qd1 * (0 : ℤ) + qd2 * (36 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (6 : ℤ) + qd1 * (0 : ℤ) + qd2 * (0 : ℤ) + qd3 * (36 : ℤ) →
    (Nat.testBit 0x80801c114404c18710b82008c810c0107 (((3 * n0 + 2 * n1 + 1 * n2) % 4) * 36 +
      ((2 * n0 + 14 * n1 + 33 * n2 + 1 * n3) % 36))) = true) ∧
    (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (6 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (18 : ℤ) + qd1 * (36 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (30 : ℤ) + qd1 * (0 : ℤ) + qd2 * (36 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (6 : ℤ) + qd1 * (36 : ℤ) + qd2 * (36 : ℤ) + qd3 * (72 : ℤ) →
    (Nat.testBit 0xceffff (((7 * n0 + 23 * n1 + 15 * n2 + 1 * n3) % 24))) = true) ∧
    (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (12 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (36 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (24 : ℤ) + qd1 * (0 : ℤ) + qd2 * (36 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (12 : ℤ) + qd1 * (36 : ℤ) + qd2 * (36 : ℤ) + qd3 * (72 : ℤ) →
    (Nat.testBit 0x7fcb1afbffbf ((((1 * n1) % 2) * 2 + ((1 * n0 + 1 * n3) % 2)) * 12 + ((5 * n0 +
      1 * n1 + 11 * n2 + 10 * n3) % 12)) && Nat.testBit 0xdffe (((1 * n0 + 1 * n2) % 4) * 4 +
      ((2 * n0 + 1 * n1 + 2 * n3) % 4)) && Nat.testBit 0xfbfff3 (((1 * n1) % 2) * 12 + ((4 * n0 +
      9 * n1 + 7 * n2 + 1 * n3) % 12)) && Nat.testBit 0xeffb7f (((1 * n1 + 1 * n2) % 2) * 12 +
      ((6 * n0 + 7 * n1 + 11 * n2 + 1 * n3) % 12))) = true) :=
  by
  have hdiv_lt : ∀ (z : ℤ) (s : ℕ), 0 < s →
      (z % (s : ℤ)).toNat < s ∧ ((z % (s : ℤ)).toNat : ℤ) = z % (s : ℤ) ∧ z =
        (s : ℤ) * (z / (s : ℤ)) + ((z % (s : ℤ)).toNat : ℤ) := by
    clear * -; intro z s hs
    have hnn := Int.emod_nonneg z (by omega : (s : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos z (by omega : (0 : ℤ) < s)
    have hca := Int.toNat_of_nonneg hnn
    exact ⟨by omega, hca, by linarith only [Int.mul_ediv_add_emod z (s : ℤ), hca]⟩
  have htonat2 : ∀ a b s : ℕ, a * s + b = ((a : ℤ) * (s : ℤ) + (b : ℤ)).toNat := by
    clear * -; intro a b s
    have h : (a : ℤ) * (s : ℤ) + (b : ℤ) = ((a * s + b : ℕ) : ℤ) := by push_cast; rfl
    rw [h, Int.toNat_natCast]
  have htonat3 : ∀ a b c s1 s2 : ℕ, (a * s1 + b) * s2 + c = (((a : ℤ) * (s1 : ℤ) +
      (b : ℤ)) * (s2 : ℤ) + (c : ℤ)).toNat := by
    clear * -; intro a b c s1 s2
    have h : ((a : ℤ) * (s1 : ℤ) + (b : ℤ)) * (s2 : ℤ) + (c : ℤ) =
        (((a * s1 + b) * s2 + c : ℕ) : ℤ) := by push_cast; rfl
    rw [h, Int.toNat_natCast]
  have hs_0 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (2 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (2 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (2 : ℤ) + qd1 * (2 : ℤ) + qd2 * (0 : ℤ) + qd3 * (6 : ℤ) →
    (Nat.testBit 0x5368f6 ((((1 * n0 + 1 * n1) % 2) * 2 + ((1 * n0 + 1 * n2) % 2)) * 6 + ((2 * n0 +
      5 * n1 + 1 * n3) % 6))) = true) := by
    clear * - m htonat2 htonat3 hpred_0
    intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm0' hm1' hm2' hm3'
    have hpf_0 : Nat.testBit 0x5368f6 ((((1 * n0 + 1 * n1) % 2) * 2 + ((1 * n0 +
        1 * n2) % 2)) * 6 + ((2 * n0 + 5 * n1 + 1 * n3) % 6)) = true := by
      have hce : ((((((m 0 + m 1) % (2 : ℤ)) * (2 : ℤ) + ((m 0 + m 2) % (2 : ℤ))) * (6 : ℤ) +
          (((2 : ℤ) * m 0 + (5 : ℤ) * m 1 + m 3) % (6 : ℤ)))).toNat) =
          (((1 * n0 + 1 * n1) % 2) * 2 + ((1 * n0 + 1 * n2) % 2)) * 6 + ((2 * n0 + 5 * n1 +
          1 * n3) % 6) := by
        have hml_0 : (m 0 + m 1) % (2 : ℤ) = (((1 * n0 + 1 * n1) % 2 : ℕ) : ℤ) := by
          have heq : (m 0 + m 1) = ((1 : ℤ) * (n0 : ℤ) + (1 : ℤ) * (n1 : ℤ)) +
              (2 : ℤ) * ((1 : ℤ) * qd0 + (1 : ℤ) * qd1) := by rw [hm0', hm1']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_1 : (m 0 + m 2) % (2 : ℤ) = (((1 * n0 + 1 * n2) % 2 : ℕ) : ℤ) := by
          have heq : (m 0 + m 2) = ((1 : ℤ) * (n0 : ℤ) + (1 : ℤ) * (n2 : ℤ)) +
              (2 : ℤ) * ((1 : ℤ) * qd0 + (1 : ℤ) * qd2) := by rw [hm0', hm2']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_2 : ((2 : ℤ) * m 0 + (5 : ℤ) * m 1 + m 3) % (6 : ℤ) =
            (((2 * n0 + 5 * n1 + 1 * n3) % 6 : ℕ) : ℤ) := by
          have heq : ((2 : ℤ) * m 0 + (5 : ℤ) * m 1 + m 3) = ((2 : ℤ) * (n0 : ℤ) +
              (5 : ℤ) * (n1 : ℤ) + (1 : ℤ) * (n3 : ℤ)) + (6 : ℤ) * ((1 : ℤ) * qd0 + (2 : ℤ) * qd1 +
              (1 : ℤ) * qd3) := by rw [hm0', hm1', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0, hml_1, hml_2]
        exact (htonat3 _ _ _ _ _).symm
      rw [← hce]; exact hpred_0
    simp only [hpf_0]
  have hs_1 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (2 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (2 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (2 : ℤ) + qd1 * (8 : ℤ) + qd2 * (12 : ℤ) + qd3 * (18 : ℤ) →
    (Nat.testBit 0x8a20848900c1824502 ((((1 * n0 + 1 * n1) % 2) * 2 + ((1 * n0 +
      1 * n2) % 2)) * 18 + ((17 * n0 + 14 * n1 + 12 * n2 + 1 * n3) % 18))) = true) := by
    clear * - m htonat2 htonat3 hpred_1
    intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm0' hm1' hm2' hm3'
    have hpf_0 : Nat.testBit 0x8a20848900c1824502 ((((1 * n0 + 1 * n1) % 2) * 2 + ((1 * n0 +
        1 * n2) % 2)) * 18 + ((17 * n0 + 14 * n1 + 12 * n2 + 1 * n3) % 18)) = true := by
      have hce : ((((((m 0 + m 1) % (2 : ℤ)) * (2 : ℤ) + ((m 0 + m 2) % (2 : ℤ))) * (18 : ℤ) +
          (((17 : ℤ) * m 0 + (14 : ℤ) * m 1 + (12 : ℤ) * m 2 + m 3) % (18 : ℤ)))).toNat) =
          (((1 * n0 + 1 * n1) % 2) * 2 + ((1 * n0 + 1 * n2) % 2)) * 18 + ((17 * n0 + 14 * n1 +
          12 * n2 + 1 * n3) % 18) := by
        have hml_0 : (m 0 + m 1) % (2 : ℤ) = (((1 * n0 + 1 * n1) % 2 : ℕ) : ℤ) := by
          have heq : (m 0 + m 1) = ((1 : ℤ) * (n0 : ℤ) + (1 : ℤ) * (n1 : ℤ)) +
              (2 : ℤ) * ((1 : ℤ) * qd0 + (1 : ℤ) * qd1) := by rw [hm0', hm1']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_1 : (m 0 + m 2) % (2 : ℤ) = (((1 * n0 + 1 * n2) % 2 : ℕ) : ℤ) := by
          have heq : (m 0 + m 2) = ((1 : ℤ) * (n0 : ℤ) + (1 : ℤ) * (n2 : ℤ)) +
              (2 : ℤ) * ((1 : ℤ) * qd0 + (1 : ℤ) * qd2) := by rw [hm0', hm2']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_2 : ((17 : ℤ) * m 0 + (14 : ℤ) * m 1 + (12 : ℤ) * m 2 + m 3) % (18 : ℤ) =
            (((17 * n0 + 14 * n1 + 12 * n2 + 1 * n3) % 18 : ℕ) : ℤ) := by
          have heq : ((17 : ℤ) * m 0 + (14 : ℤ) * m 1 + (12 : ℤ) * m 2 + m 3) =
              ((17 : ℤ) * (n0 : ℤ) + (14 : ℤ) * (n1 : ℤ) + (12 : ℤ) * (n2 : ℤ) +
              (1 : ℤ) * (n3 : ℤ)) + (18 : ℤ) * ((2 : ℤ) * qd0 + (2 : ℤ) * qd1 + (2 : ℤ) * qd2 +
              (1 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0, hml_1, hml_2]
        exact (htonat3 _ _ _ _ _).symm
      rw [← hce]; exact hpred_1
    simp only [hpf_0]
  have hs_2 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (2 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (4 : ℤ) + qd1 * (4 : ℤ) + qd2 * (6 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (8 : ℤ) + qd1 * (14 : ℤ) + qd2 * (0 : ℤ) + qd3 * (18 : ℤ) →
    (Nat.testBit 0x6 (((1 * n0 + 1 * n1 + 2 * n2 + 1 * n3) % 3))) = true) := by
    clear * - m htonat2 htonat3 hpred_2
    intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm0' hm1' hm2' hm3'
    have hpf_0 : Nat.testBit 0x6 (((1 * n0 + 1 * n1 + 2 * n2 + 1 * n3) % 3)) = true := by
      have hce : (((m 0 + m 1 + (2 : ℤ) * m 2 + m 3) % (3 : ℤ)).toNat) =
          ((1 * n0 + 1 * n1 + 2 * n2 + 1 * n3) % 3) := by
        have hml_0 : (m 0 + m 1 + (2 : ℤ) * m 2 + m 3) % (3 : ℤ) =
            (((1 * n0 + 1 * n1 + 2 * n2 + 1 * n3) % 3 : ℕ) : ℤ) := by
          have heq : (m 0 + m 1 + (2 : ℤ) * m 2 + m 3) = ((1 : ℤ) * (n0 : ℤ) + (1 : ℤ) * (n1 : ℤ) +
              (2 : ℤ) * (n2 : ℤ) + (1 : ℤ) * (n3 : ℤ)) + (3 : ℤ) * ((6 : ℤ) * qd0 + (8 : ℤ) * qd1 +
              (4 : ℤ) * qd2 + (6 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0]
        exact Int.toNat_natCast _
      rw [← hce]; exact hpred_2
    simp only [hpf_0]
  have hs_3 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (2 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (10 : ℤ) + qd1 * (4 : ℤ) + qd2 * (18 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (8 : ℤ) + qd1 * (14 : ℤ) + qd2 * (0 : ℤ) + qd3 * (18 : ℤ) →
    (Nat.testBit 0x132 (((1 * n0 + 4 * n1 + 8 * n2 + 1 * n3) % 9))) = true) := by
    clear * - m htonat2 htonat3 hpred_3
    intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm0' hm1' hm2' hm3'
    have hpf_0 : Nat.testBit 0x132 (((1 * n0 + 4 * n1 + 8 * n2 + 1 * n3) % 9)) = true := by
      have hce : (((m 0 + (4 : ℤ) * m 1 + (8 : ℤ) * m 2 + m 3) % (9 : ℤ)).toNat) =
          ((1 * n0 + 4 * n1 + 8 * n2 + 1 * n3) % 9) := by
        have hml_0 : (m 0 + (4 : ℤ) * m 1 + (8 : ℤ) * m 2 + m 3) % (9 : ℤ) =
            (((1 * n0 + 4 * n1 + 8 * n2 + 1 * n3) % 9 : ℕ) : ℤ) := by
          have heq : (m 0 + (4 : ℤ) * m 1 + (8 : ℤ) * m 2 + m 3) =
              ((1 : ℤ) * (n0 : ℤ) + (4 : ℤ) * (n1 : ℤ) + (8 : ℤ) * (n2 : ℤ) + (1 : ℤ) * (n3 : ℤ)) +
              (9 : ℤ) * ((10 : ℤ) * qd0 + (6 : ℤ) * qd1 + (16 : ℤ) * qd2 + (2 : ℤ) * qd3) := by
                rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0]
        exact Int.toNat_natCast _
      rw [← hce]; exact hpred_3
    simp only [hpf_0]
  have hs_4 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (6 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (10 : ℤ) + qd1 * (12 : ℤ) + qd2 * (18 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (8 : ℤ) + qd1 * (6 : ℤ) + qd2 * (0 : ℤ) + qd3 * (18 : ℤ) →
    (Nat.testBit 0x790fb6d5f (((1 * n0 + 1 * n2) % 2) * 18 + ((2 * n0 + 14 * n1 + 15 * n2 +
      1 * n3) % 18)) && Nat.testBit 0x3e (((3 * n0 + 2 * n1 + 4 * n2 + 4 * n3) % 6))) = true) := by
    clear * - m htonat2 htonat3 hpred_4 hpred_5
    intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm0' hm1' hm2' hm3'
    have hpf_0 : Nat.testBit 0x790fb6d5f (((1 * n0 + 1 * n2) % 2) * 18 + ((2 * n0 + 14 * n1 +
        15 * n2 + 1 * n3) % 18)) = true := by
      have hce : ((((m 0 + m 2) % (2 : ℤ)) * (18 : ℤ) + (((2 : ℤ) * m 0 + (14 : ℤ) * m 1 +
          (15 : ℤ) * m 2 + m 3) % (18 : ℤ))).toNat) = ((1 * n0 + 1 * n2) % 2) * 18 + ((2 * n0 +
          14 * n1 + 15 * n2 + 1 * n3) % 18) := by
        have hml_0 : (m 0 + m 2) % (2 : ℤ) = (((1 * n0 + 1 * n2) % 2 : ℕ) : ℤ) := by
          have heq : (m 0 + m 2) = ((1 : ℤ) * (n0 : ℤ) + (1 : ℤ) * (n2 : ℤ)) +
              (2 : ℤ) * ((6 : ℤ) * qd0 + (6 : ℤ) * qd1 + (9 : ℤ) * qd2) := by rw [hm0', hm2']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_1 : ((2 : ℤ) * m 0 + (14 : ℤ) * m 1 + (15 : ℤ) * m 2 + m 3) % (18 : ℤ) =
            (((2 * n0 + 14 * n1 + 15 * n2 + 1 * n3) % 18 : ℕ) : ℤ) := by
          have heq : ((2 : ℤ) * m 0 + (14 : ℤ) * m 1 + (15 : ℤ) * m 2 + m 3) =
              ((2 : ℤ) * (n0 : ℤ) + (14 : ℤ) * (n1 : ℤ) + (15 : ℤ) * (n2 : ℤ) +
              (1 : ℤ) * (n3 : ℤ)) + (18 : ℤ) * ((9 : ℤ) * qd0 + (15 : ℤ) * qd1 + (15 : ℤ) * qd2 +
              (1 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0, hml_1]
        exact (htonat2 _ _ _).symm
      rw [← hce]; exact hpred_5
    have hpf_1 : Nat.testBit 0x3e (((3 * n0 + 2 * n1 + 4 * n2 + 4 * n3) % 6)) = true := by
      have hce : ((((3 : ℤ) * m 0 + (2 : ℤ) * m 1 + (4 : ℤ) * m 2 +
          (4 : ℤ) * m 3) % (6 : ℤ)).toNat) = ((3 * n0 + 2 * n1 + 4 * n2 + 4 * n3) % 6) := by
        have hml_0 : ((3 : ℤ) * m 0 + (2 : ℤ) * m 1 + (4 : ℤ) * m 2 + (4 : ℤ) * m 3) % (6 : ℤ) =
            (((3 * n0 + 2 * n1 + 4 * n2 + 4 * n3) % 6 : ℕ) : ℤ) := by
          have heq : ((3 : ℤ) * m 0 + (2 : ℤ) * m 1 + (4 : ℤ) * m 2 + (4 : ℤ) * m 3) =
              ((3 : ℤ) * (n0 : ℤ) + (2 : ℤ) * (n1 : ℤ) + (4 : ℤ) * (n2 : ℤ) + (4 : ℤ) * (n3 : ℤ)) +
              (6 : ℤ) * ((13 : ℤ) * qd0 + (14 : ℤ) * qd1 + (12 : ℤ) * qd2 + (12 : ℤ) * qd3) := by
                rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0]
        exact Int.toNat_natCast _
      rw [← hce]; exact hpred_4
    simp only [hpf_0, hpf_1, Bool.and_self]
  have hs_5 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (18 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (10 : ℤ) + qd1 * (0 : ℤ) + qd2 * (18 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (8 : ℤ) + qd1 * (0 : ℤ) + qd2 * (0 : ℤ) + qd3 * (18 : ℤ) →
    (Nat.testBit 0x12f34 (((9 * n0 + 2 * n1 + 10 * n2 + 10 * n3) % 18))) = true) := by
    clear * - m htonat2 htonat3 hpred_6
    intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm0' hm1' hm2' hm3'
    have hpf_0 : Nat.testBit 0x12f34 (((9 * n0 + 2 * n1 + 10 * n2 + 10 * n3) % 18)) = true := by
      have hce : ((((9 : ℤ) * m 0 + (2 : ℤ) * m 1 + (10 : ℤ) * m 2 +
          (10 : ℤ) * m 3) % (18 : ℤ)).toNat) = ((9 * n0 + 2 * n1 + 10 * n2 + 10 * n3) % 18) := by
        have hml_0 : ((9 : ℤ) * m 0 + (2 : ℤ) * m 1 + (10 : ℤ) * m 2 + (10 : ℤ) * m 3) % (18 : ℤ) =
            (((9 * n0 + 2 * n1 + 10 * n2 + 10 * n3) % 18 : ℕ) : ℤ) := by
          have heq : ((9 : ℤ) * m 0 + (2 : ℤ) * m 1 + (10 : ℤ) * m 2 + (10 : ℤ) * m 3) =
              ((9 : ℤ) * (n0 : ℤ) + (2 : ℤ) * (n1 : ℤ) + (10 : ℤ) * (n2 : ℤ) +
              (10 : ℤ) * (n3 : ℤ)) + (18 : ℤ) * ((11 : ℤ) * qd0 + (2 : ℤ) * qd1 + (10 : ℤ) * qd2 +
              (10 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0]
        exact Int.toNat_natCast _
      rw [← hce]; exact hpred_6
    simp only [hpf_0]
  have hs_6 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (6 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (18 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (12 : ℤ) + qd1 * (0 : ℤ) + qd2 * (18 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (6 : ℤ) + qd1 * (0 : ℤ) + qd2 * (0 : ℤ) + qd3 * (18 : ℤ) →
    (Nat.testBit 0x37 (((2 * n0 + 1 * n1 + 1 * n2 + 4 * n3) % 6))) = true) := by
    clear * - m htonat2 htonat3 hpred_7
    intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm0' hm1' hm2' hm3'
    have hpf_0 : Nat.testBit 0x37 (((2 * n0 + 1 * n1 + 1 * n2 + 4 * n3) % 6)) = true := by
      have hce : ((((2 : ℤ) * m 0 + m 1 + m 2 + (4 : ℤ) * m 3) % (6 : ℤ)).toNat) =
          ((2 * n0 + 1 * n1 + 1 * n2 + 4 * n3) % 6) := by
        have hml_0 : ((2 : ℤ) * m 0 + m 1 + m 2 + (4 : ℤ) * m 3) % (6 : ℤ) =
            (((2 * n0 + 1 * n1 + 1 * n2 + 4 * n3) % 6 : ℕ) : ℤ) := by
          have heq : ((2 : ℤ) * m 0 + m 1 + m 2 + (4 : ℤ) * m 3) =
              ((2 : ℤ) * (n0 : ℤ) + (1 : ℤ) * (n1 : ℤ) + (1 : ℤ) * (n2 : ℤ) + (4 : ℤ) * (n3 : ℤ)) +
              (6 : ℤ) * ((8 : ℤ) * qd0 + (3 : ℤ) * qd1 + (3 : ℤ) * qd2 + (12 : ℤ) * qd3) := by
                rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0]
        exact Int.toNat_natCast _
      rw [← hce]; exact hpred_7
    simp only [hpf_0]
  have hs_7 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (6 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (18 : ℤ) + qd1 * (36 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (12 : ℤ) + qd1 * (0 : ℤ) + qd2 * (18 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (6 : ℤ) + qd1 * (0 : ℤ) + qd2 * (0 : ℤ) + qd3 * (18 : ℤ) →
    (Nat.testBit 0x1800000300430018400100001001060a2d00 ((((1 * n1 + 1 * n2) % 2) * 2 + ((1 * n1 +
      1 * n3) % 2)) * 36 + ((17 * n0 + 5 * n1 + 12 * n2 + 28 *
      n3) % 36)) && Nat.testBit 0xf5e (((9 * n0 + 3 * n1 + 8 * n2 + 10 * n3) % 12))) = true) := by
    clear * - m htonat2 htonat3 hpred_8 hpred_9
    intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm0' hm1' hm2' hm3'
    have hpf_0 : Nat.testBit 0x1800000300430018400100001001060a2d00 ((((1 * n1 + 1 * n2) % 2) * 2 +
        ((1 * n1 + 1 * n3) % 2)) * 36 + ((17 * n0 + 5 * n1 + 12 * n2 + 28 * n3) % 36)) = true := by
      have hce : ((((((m 1 + m 2) % (2 : ℤ)) * (2 : ℤ) + ((m 1 + m 3) % (2 : ℤ))) * (36 : ℤ) +
          (((17 : ℤ) * m 0 + (5 : ℤ) * m 1 + (12 : ℤ) * m 2 + (28 : ℤ) *
          m 3) % (36 : ℤ)))).toNat) = (((1 * n1 + 1 * n2) % 2) * 2 + ((1 * n1 +
          1 * n3) % 2)) * 36 + ((17 * n0 + 5 * n1 + 12 * n2 + 28 * n3) % 36) := by
        have hml_0 : (m 1 + m 2) % (2 : ℤ) = (((1 * n1 + 1 * n2) % 2 : ℕ) : ℤ) := by
          have heq : (m 1 + m 2) = ((1 : ℤ) * (n1 : ℤ) + (1 : ℤ) * (n2 : ℤ)) +
              (2 : ℤ) * ((15 : ℤ) * qd0 + (18 : ℤ) * qd1 + (9 : ℤ) * qd2) := by
                rw [hm1', hm2']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_1 : (m 1 + m 3) % (2 : ℤ) = (((1 * n1 + 1 * n3) % 2 : ℕ) : ℤ) := by
          have heq : (m 1 + m 3) = ((1 : ℤ) * (n1 : ℤ) + (1 : ℤ) * (n3 : ℤ)) +
              (2 : ℤ) * ((12 : ℤ) * qd0 + (18 : ℤ) * qd1 + (9 : ℤ) * qd3) := by
                rw [hm1', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_2 : ((17 : ℤ) * m 0 + (5 : ℤ) * m 1 + (12 : ℤ) * m 2 +
            (28 : ℤ) * m 3) % (36 : ℤ) = (((17 * n0 + 5 * n1 + 12 * n2 + 28 * n3) % 36 : ℕ) : ℤ) :=
            by
          have heq : ((17 : ℤ) * m 0 + (5 : ℤ) * m 1 + (12 : ℤ) * m 2 + (28 : ℤ) * m 3) =
              ((17 : ℤ) * (n0 : ℤ) + (5 : ℤ) * (n1 : ℤ) + (12 : ℤ) * (n2 : ℤ) +
              (28 : ℤ) * (n3 : ℤ)) + (36 : ℤ) * ((14 : ℤ) * qd0 + (5 : ℤ) * qd1 + (6 : ℤ) * qd2 +
              (14 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0, hml_1, hml_2]
        exact (htonat3 _ _ _ _ _).symm
      rw [← hce]; exact hpred_8
    have hpf_1 : Nat.testBit 0xf5e (((9 * n0 + 3 * n1 + 8 * n2 + 10 * n3) % 12)) = true := by
      have hce : ((((9 : ℤ) * m 0 + (3 : ℤ) * m 1 + (8 : ℤ) * m 2 +
          (10 : ℤ) * m 3) % (12 : ℤ)).toNat) = ((9 * n0 + 3 * n1 + 8 * n2 + 10 * n3) % 12) := by
        have hml_0 : ((9 : ℤ) * m 0 + (3 : ℤ) * m 1 + (8 : ℤ) * m 2 + (10 : ℤ) * m 3) % (12 : ℤ) =
            (((9 * n0 + 3 * n1 + 8 * n2 + 10 * n3) % 12 : ℕ) : ℤ) := by
          have heq : ((9 : ℤ) * m 0 + (3 : ℤ) * m 1 + (8 : ℤ) * m 2 + (10 : ℤ) * m 3) =
              ((9 : ℤ) * (n0 : ℤ) + (3 : ℤ) * (n1 : ℤ) + (8 : ℤ) * (n2 : ℤ) +
              (10 : ℤ) * (n3 : ℤ)) + (12 : ℤ) * ((22 : ℤ) * qd0 + (9 : ℤ) * qd1 + (12 : ℤ) * qd2 +
              (15 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0]
        exact Int.toNat_natCast _
      rw [← hce]; exact hpred_9
    simp only [hpf_0, hpf_1, Bool.and_self]
  have hs_8 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (6 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (18 : ℤ) + qd1 * (36 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (30 : ℤ) + qd1 * (0 : ℤ) + qd2 * (36 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (6 : ℤ) + qd1 * (0 : ℤ) + qd2 * (0 : ℤ) + qd3 * (18 : ℤ) →
    (Nat.testBit 0x70882994285f9c529 (((1 * n0 + 1 * n3) % 2) * 36 + ((29 * n0 + 14 * n1 +
      15 * n2 + 28 * n3) % 36)) && Nat.testBit 0x9f2 (((8 * n0 + 7 * n1 + 1 * n2 +
      4 * n3) % 12))) = true) := by
    clear * - m htonat2 htonat3 hpred_10 hpred_11
    intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm0' hm1' hm2' hm3'
    have hpf_0 : Nat.testBit 0x70882994285f9c529 (((1 * n0 + 1 * n3) % 2) * 36 + ((29 * n0 +
        14 * n1 + 15 * n2 + 28 * n3) % 36)) = true := by
      have hce : ((((m 0 + m 3) % (2 : ℤ)) * (36 : ℤ) + (((29 : ℤ) * m 0 + (14 : ℤ) * m 1 +
          (15 : ℤ) * m 2 + (28 : ℤ) * m 3) % (36 : ℤ))).toNat) = ((1 * n0 + 1 * n3) % 2) * 36 +
          ((29 * n0 + 14 * n1 + 15 * n2 + 28 * n3) % 36) := by
        have hml_0 : (m 0 + m 3) % (2 : ℤ) = (((1 * n0 + 1 * n3) % 2 : ℕ) : ℤ) := by
          have heq : (m 0 + m 3) = ((1 : ℤ) * (n0 : ℤ) + (1 : ℤ) * (n3 : ℤ)) +
              (2 : ℤ) * ((6 : ℤ) * qd0 + (9 : ℤ) * qd3) := by rw [hm0', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_1 : ((29 : ℤ) * m 0 + (14 : ℤ) * m 1 + (15 : ℤ) * m 2 +
            (28 : ℤ) * m 3) % (36 : ℤ) = (((29 * n0 + 14 * n1 + 15 * n2 +
            28 * n3) % 36 : ℕ) : ℤ) := by
          have heq : ((29 : ℤ) * m 0 + (14 : ℤ) * m 1 + (15 : ℤ) * m 2 + (28 : ℤ) * m 3) =
              ((29 : ℤ) * (n0 : ℤ) + (14 : ℤ) * (n1 : ℤ) + (15 : ℤ) * (n2 : ℤ) +
              (28 : ℤ) * (n3 : ℤ)) + (36 : ℤ) * ((29 : ℤ) * qd0 + (14 : ℤ) * qd1 + (15 : ℤ) * qd2 +
              (14 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0, hml_1]
        exact (htonat2 _ _ _).symm
      rw [← hce]; exact hpred_11
    have hpf_1 : Nat.testBit 0x9f2 (((8 * n0 + 7 * n1 + 1 * n2 + 4 * n3) % 12)) = true := by
      have hce : ((((8 : ℤ) * m 0 + (7 : ℤ) * m 1 + m 2 + (4 : ℤ) * m 3) % (12 : ℤ)).toNat) =
          ((8 * n0 + 7 * n1 + 1 * n2 + 4 * n3) % 12) := by
        have hml_0 : ((8 : ℤ) * m 0 + (7 : ℤ) * m 1 + m 2 + (4 : ℤ) * m 3) % (12 : ℤ) =
            (((8 * n0 + 7 * n1 + 1 * n2 + 4 * n3) % 12 : ℕ) : ℤ) := by
          have heq : ((8 : ℤ) * m 0 + (7 : ℤ) * m 1 + m 2 + (4 : ℤ) * m 3) =
              ((8 : ℤ) * (n0 : ℤ) + (7 : ℤ) * (n1 : ℤ) + (1 : ℤ) * (n2 : ℤ) + (4 : ℤ) * (n3 : ℤ)) +
              (12 : ℤ) * ((19 : ℤ) * qd0 + (21 : ℤ) * qd1 + (3 : ℤ) * qd2 + (6 : ℤ) * qd3) := by
                rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0]
        exact Int.toNat_natCast _
      rw [← hce]; exact hpred_10
    simp only [hpf_0, hpf_1, Bool.and_self]
  have hs_9 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (6 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (18 : ℤ) + qd1 * (36 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (30 : ℤ) + qd1 * (0 : ℤ) + qd2 * (36 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (6 : ℤ) + qd1 * (0 : ℤ) + qd2 * (0 : ℤ) + qd3 * (36 : ℤ) →
    (Nat.testBit 0x80801c114404c18710b82008c810c0107 (((3 * n0 + 2 * n1 + 1 * n2) % 4) * 36 +
      ((2 * n0 + 14 * n1 + 33 * n2 + 1 * n3) % 36))) = true) := by
    clear * - m htonat2 htonat3 hpred_12
    intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm0' hm1' hm2' hm3'
    have hpf_0 : Nat.testBit 0x80801c114404c18710b82008c810c0107 (((3 * n0 + 2 * n1 +
        1 * n2) % 4) * 36 + ((2 * n0 + 14 * n1 + 33 * n2 + 1 * n3) % 36)) = true := by
      have hce : (((((3 : ℤ) * m 0 + (2 : ℤ) * m 1 + m 2) % (4 : ℤ)) * (36 : ℤ) + (((2 : ℤ) * m 0 +
          (14 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) % (36 : ℤ))).toNat) =
          ((3 * n0 + 2 * n1 + 1 * n2) % 4) * 36 + ((2 * n0 + 14 * n1 + 33 * n2 + 1 * n3) % 36) := by
        have hml_0 : ((3 : ℤ) * m 0 + (2 : ℤ) * m 1 + m 2) % (4 : ℤ) =
            (((3 * n0 + 2 * n1 + 1 * n2) % 4 : ℕ) : ℤ) := by
          have heq : ((3 : ℤ) * m 0 + (2 : ℤ) * m 1 + m 2) = ((3 : ℤ) * (n0 : ℤ) +
              (2 : ℤ) * (n1 : ℤ) + (1 : ℤ) * (n2 : ℤ)) + (4 : ℤ) * ((21 : ℤ) * qd0 +
              (18 : ℤ) * qd1 + (9 : ℤ) * qd2) := by rw [hm0', hm1', hm2']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_1 : ((2 : ℤ) * m 0 + (14 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) % (36 : ℤ) =
            (((2 * n0 + 14 * n1 + 33 * n2 + 1 * n3) % 36 : ℕ) : ℤ) := by
          have heq : ((2 : ℤ) * m 0 + (14 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) =
              ((2 : ℤ) * (n0 : ℤ) + (14 : ℤ) * (n1 : ℤ) + (33 : ℤ) * (n2 : ℤ) +
              (1 : ℤ) * (n3 : ℤ)) + (36 : ℤ) * ((35 : ℤ) * qd0 + (14 : ℤ) * qd1 + (33 : ℤ) * qd2 +
              (1 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0, hml_1]
        exact (htonat2 _ _ _).symm
      rw [← hce]; exact hpred_12
    simp only [hpf_0]
  have hs_10 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (6 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (18 : ℤ) + qd1 * (36 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (30 : ℤ) + qd1 * (0 : ℤ) + qd2 * (36 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (6 : ℤ) + qd1 * (36 : ℤ) + qd2 * (36 : ℤ) + qd3 * (72 : ℤ) →
    (Nat.testBit 0xceffff (((7 * n0 + 23 * n1 + 15 * n2 + 1 * n3) % 24))) = true) := by
    clear * - m htonat2 htonat3 hpred_13
    intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm0' hm1' hm2' hm3'
    have hpf_0 : Nat.testBit 0xceffff (((7 * n0 + 23 * n1 + 15 * n2 + 1 * n3) % 24)) = true := by
      have hce : ((((7 : ℤ) * m 0 + (23 : ℤ) * m 1 + (15 : ℤ) * m 2 + m 3) % (24 : ℤ)).toNat) =
          ((7 * n0 + 23 * n1 + 15 * n2 + 1 * n3) % 24) := by
        have hml_0 : ((7 : ℤ) * m 0 + (23 : ℤ) * m 1 + (15 : ℤ) * m 2 + m 3) % (24 : ℤ) =
            (((7 * n0 + 23 * n1 + 15 * n2 + 1 * n3) % 24 : ℕ) : ℤ) := by
          have heq : ((7 : ℤ) * m 0 + (23 : ℤ) * m 1 + (15 : ℤ) * m 2 + m 3) =
              ((7 : ℤ) * (n0 : ℤ) + (23 : ℤ) * (n1 : ℤ) + (15 : ℤ) * (n2 : ℤ) +
              (1 : ℤ) * (n3 : ℤ)) + (24 : ℤ) * ((38 : ℤ) * qd0 + (36 : ℤ) * qd1 + (24 : ℤ) * qd2 +
              (3 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0]
        exact Int.toNat_natCast _
      rw [← hce]; exact hpred_13
    simp only [hpf_0]
  have hs_11 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (12 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (36 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (24 : ℤ) + qd1 * (0 : ℤ) + qd2 * (36 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (12 : ℤ) + qd1 * (36 : ℤ) + qd2 * (36 : ℤ) + qd3 * (72 : ℤ) →
    (Nat.testBit 0x7fcb1afbffbf ((((1 * n1) % 2) * 2 + ((1 * n0 + 1 * n3) % 2)) * 12 + ((5 * n0 +
      1 * n1 + 11 * n2 + 10 * n3) % 12)) && Nat.testBit 0xdffe (((1 * n0 + 1 * n2) % 4) * 4 +
      ((2 * n0 + 1 * n1 + 2 * n3) % 4)) && Nat.testBit 0xfbfff3 (((1 * n1) % 2) * 12 + ((4 * n0 +
      9 * n1 + 7 * n2 + 1 * n3) % 12)) && Nat.testBit 0xeffb7f (((1 * n1 + 1 * n2) % 2) * 12 +
      ((6 * n0 + 7 * n1 + 11 * n2 + 1 * n3) % 12))) = true) := by
    clear * - m htonat2 htonat3 hpred_14 hpred_15 hpred_16 hpred_17
    intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm0' hm1' hm2' hm3'
    have hpf_0 : Nat.testBit 0x7fcb1afbffbf ((((1 * n1) % 2) * 2 + ((1 * n0 + 1 * n3) % 2)) * 12 +
        ((5 * n0 + 1 * n1 + 11 * n2 + 10 * n3) % 12)) = true := by
      have hce : ((((((m 1) % (2 : ℤ)) * (2 : ℤ) + ((m 0 + m 3) % (2 : ℤ))) * (12 : ℤ) +
          (((5 : ℤ) * m 0 + m 1 + (11 : ℤ) * m 2 + (10 : ℤ) * m 3) % (12 : ℤ)))).toNat) =
          (((1 * n1) % 2) * 2 + ((1 * n0 + 1 * n3) % 2)) * 12 + ((5 * n0 + 1 * n1 + 11 * n2 +
          10 * n3) % 12) := by
        have hml_0 : (m 1) % (2 : ℤ) = (((1 * n1) % 2 : ℕ) : ℤ) := by
          have heq : (m 1) = ((1 : ℤ) * (n1 : ℤ)) + (2 : ℤ) * ((18 : ℤ) * qd1) := by rw [hm1']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_1 : (m 0 + m 3) % (2 : ℤ) = (((1 * n0 + 1 * n3) % 2 : ℕ) : ℤ) := by
          have heq : (m 0 + m 3) = ((1 : ℤ) * (n0 : ℤ) + (1 : ℤ) * (n3 : ℤ)) +
              (2 : ℤ) * ((12 : ℤ) * qd0 + (18 : ℤ) * qd1 + (18 : ℤ) * qd2 + (36 : ℤ) * qd3) := by
                rw [hm0', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_2 : ((5 : ℤ) * m 0 + m 1 + (11 : ℤ) * m 2 + (10 : ℤ) * m 3) % (12 : ℤ) =
            (((5 * n0 + 1 * n1 + 11 * n2 + 10 * n3) % 12 : ℕ) : ℤ) := by
          have heq : ((5 : ℤ) * m 0 + m 1 + (11 : ℤ) * m 2 + (10 : ℤ) * m 3) =
              ((5 : ℤ) * (n0 : ℤ) + (1 : ℤ) * (n1 : ℤ) + (11 : ℤ) * (n2 : ℤ) +
              (10 : ℤ) * (n3 : ℤ)) + (12 : ℤ) * ((37 : ℤ) * qd0 + (33 : ℤ) * qd1 + (63 : ℤ) * qd2 +
              (60 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0, hml_1, hml_2]
        exact (htonat3 _ _ _ _ _).symm
      rw [← hce]; exact hpred_15
    have hpf_1 : Nat.testBit 0xdffe (((1 * n0 + 1 * n2) % 4) * 4 + ((2 * n0 + 1 * n1 +
        2 * n3) % 4)) = true := by
      have hce : ((((m 0 + m 2) % (4 : ℤ)) * (4 : ℤ) + (((2 : ℤ) * m 0 + m 1 +
          (2 : ℤ) * m 3) % (4 : ℤ))).toNat) = ((1 * n0 + 1 * n2) % 4) * 4 + ((2 * n0 + 1 * n1 +
          2 * n3) % 4) := by
        have hml_0 : (m 0 + m 2) % (4 : ℤ) = (((1 * n0 + 1 * n2) % 4 : ℕ) : ℤ) := by
          have heq : (m 0 + m 2) = ((1 : ℤ) * (n0 : ℤ) + (1 : ℤ) * (n2 : ℤ)) +
              (4 : ℤ) * ((9 : ℤ) * qd0 + (9 : ℤ) * qd2) := by rw [hm0', hm2']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_1 : ((2 : ℤ) * m 0 + m 1 + (2 : ℤ) * m 3) % (4 : ℤ) =
            (((2 * n0 + 1 * n1 + 2 * n3) % 4 : ℕ) : ℤ) := by
          have heq : ((2 : ℤ) * m 0 + m 1 + (2 : ℤ) * m 3) = ((2 : ℤ) * (n0 : ℤ) +
              (1 : ℤ) * (n1 : ℤ) + (2 : ℤ) * (n3 : ℤ)) + (4 : ℤ) * ((12 : ℤ) * qd0 +
              (27 : ℤ) * qd1 + (18 : ℤ) * qd2 + (36 : ℤ) * qd3) := by rw [hm0', hm1', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0, hml_1]
        exact (htonat2 _ _ _).symm
      rw [← hce]; exact hpred_14
    have hpf_2 : Nat.testBit 0xfbfff3 (((1 * n1) % 2) * 12 + ((4 * n0 + 9 * n1 + 7 * n2 +
        1 * n3) % 12)) = true := by
      have hce : ((((m 1) % (2 : ℤ)) * (12 : ℤ) + (((4 : ℤ) * m 0 + (9 : ℤ) * m 1 + (7 : ℤ) * m 2 +
          m 3) % (12 : ℤ))).toNat) = ((1 * n1) % 2) * 12 + ((4 * n0 + 9 * n1 + 7 * n2 +
          1 * n3) % 12) := by
        have hml_0 : (m 1) % (2 : ℤ) = (((1 * n1) % 2 : ℕ) : ℤ) := by
          have heq : (m 1) = ((1 : ℤ) * (n1 : ℤ)) + (2 : ℤ) * ((18 : ℤ) * qd1) := by rw [hm1']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_1 : ((4 : ℤ) * m 0 + (9 : ℤ) * m 1 + (7 : ℤ) * m 2 + m 3) % (12 : ℤ) =
            (((4 * n0 + 9 * n1 + 7 * n2 + 1 * n3) % 12 : ℕ) : ℤ) := by
          have heq : ((4 : ℤ) * m 0 + (9 : ℤ) * m 1 + (7 : ℤ) * m 2 + m 3) =
              ((4 : ℤ) * (n0 : ℤ) + (9 : ℤ) * (n1 : ℤ) + (7 : ℤ) * (n2 : ℤ) + (1 : ℤ) * (n3 : ℤ)) +
              (12 : ℤ) * ((19 : ℤ) * qd0 + (30 : ℤ) * qd1 + (24 : ℤ) * qd2 + (6 : ℤ) * qd3) := by
                rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0, hml_1]
        exact (htonat2 _ _ _).symm
      rw [← hce]; exact hpred_16
    have hpf_3 : Nat.testBit 0xeffb7f (((1 * n1 + 1 * n2) % 2) * 12 + ((6 * n0 + 7 * n1 + 11 * n2 +
        1 * n3) % 12)) = true := by
      have hce : ((((m 1 + m 2) % (2 : ℤ)) * (12 : ℤ) + (((6 : ℤ) * m 0 + (7 : ℤ) * m 1 +
          (11 : ℤ) * m 2 + m 3) % (12 : ℤ))).toNat) = ((1 * n1 + 1 * n2) % 2) * 12 + ((6 * n0 +
          7 * n1 + 11 * n2 + 1 * n3) % 12) := by
        have hml_0 : (m 1 + m 2) % (2 : ℤ) = (((1 * n1 + 1 * n2) % 2 : ℕ) : ℤ) := by
          have heq : (m 1 + m 2) = ((1 : ℤ) * (n1 : ℤ) + (1 : ℤ) * (n2 : ℤ)) +
              (2 : ℤ) * ((12 : ℤ) * qd0 + (18 : ℤ) * qd1 + (18 : ℤ) * qd2) := by
                rw [hm1', hm2']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_1 : ((6 : ℤ) * m 0 + (7 : ℤ) * m 1 + (11 : ℤ) * m 2 + m 3) % (12 : ℤ) =
            (((6 * n0 + 7 * n1 + 11 * n2 + 1 * n3) % 12 : ℕ) : ℤ) := by
          have heq : ((6 : ℤ) * m 0 + (7 : ℤ) * m 1 + (11 : ℤ) * m 2 + m 3) =
              ((6 : ℤ) * (n0 : ℤ) + (7 : ℤ) * (n1 : ℤ) + (11 : ℤ) * (n2 : ℤ) +
              (1 : ℤ) * (n3 : ℤ)) + (12 : ℤ) * ((29 : ℤ) * qd0 + (24 : ℤ) * qd1 + (36 : ℤ) * qd2 +
              (6 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0, hml_1]
        exact (htonat2 _ _ _).symm
      rw [← hce]; exact hpred_17
    simp only [hpf_0, hpf_1, hpf_2, hpf_3, Bool.and_self]
  exact ⟨hs_0, hs_1, hs_2, hs_3, hs_4, hs_5, hs_6, hs_7, hs_8, hs_9, hs_10, hs_11⟩

end SingmastersConjecture
