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
# Mordell–Weil Sieve Stage 1 Filters1 (Pillar 6)

Proves `sieve45_stage1_filters_1` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option linter.style.longLine false in
set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Filters1`). -/
theorem sieve45_stage1_filters_1 (m : Fin 4 → ℤ)
    (hpred_18 : Nat.testBit 0x1fb ((((4 : ℤ) * m 0 + (4 : ℤ) * m 1 + (4 : ℤ) * m 2 +
      m 3) % (9 : ℤ)).toNat) = true)
    (hpred_19 : Nat.testBit 0x84cc167483b82080a872e8a3e9cb855b9a3a ((((((m 1) % (2 : ℤ)) *
      (2 : ℤ) + ((m 0 + m 3) % (2 : ℤ))) * (36 : ℤ) + (((11 : ℤ) * m 0 + (7 : ℤ) * m 1 +
      (5 : ℤ) * m 2 + (34 : ℤ) * m 3) % (36 : ℤ)))).toNat) = true)
    (hpred_20 : Nat.testBit 0xe79fffbc7fdfdff76f ((((m 1) % (2 : ℤ)) * (36 : ℤ) +
      (((18 : ℤ) * m 0 + (35 : ℤ) * m 1 + (35 : ℤ) * m 2 + (18 : ℤ) * m 3) % (36 : ℤ))).toNat) =
      true)
    (hpred_21 : Nat.testBit 0xeffffdfff7fefffb5efbbfff53ffdfffef6e6fffffeeffffdd77ff ((((m 2) % (6 :
      ℤ)) * (36 : ℤ) + (((32 : ℤ) * m 0 + (7 : ℤ) * m 1 + m 2 + (33 : ℤ) *
      m 3) % (36 : ℤ))).toNat) = true)
    (hpred_22 : Nat.testBit 0xffebbfffefefdbfbfedfbffbfff ((((m 1 + m 2) % (3 : ℤ)) * (36 : ℤ) +
      (((35 : ℤ) * m 0 + (4 : ℤ) * m 1 + (34 : ℤ) * m 2 + (18 : ℤ) * m 3) % (36 : ℤ))).toNat) =
      true)
    (hpred_23 : Nat.testBit 0xfbfbffffffffffff77 ((((m 1 + m 2) % (2 : ℤ)) * (36 : ℤ) +
      (((19 : ℤ) * m 0 + (7 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) % (36 : ℤ))).toNat) = true)
    (hpred_24 : Nat.testBit
      0x80001040000000000041000020000000000000000000002000010000000000100000800000000000000000000010020000002002800000080100000000000100000000000000400000000100004000000000000000 ((((((m 1 + m 2) % (2 : ℤ)) * (2 : ℤ) + ((m 0 + m 1 + m 2 + m 3) % (2 : ℤ))) * (180 : ℤ) + (((125 : ℤ) * m 0 + (41 : ℤ) * m 1 + (120 : ℤ) * m 2 + (136 : ℤ) * m 3) % (180 : ℤ)))).toNat) = true)
    (hpred_25 : Nat.testBit
      0x20200000800080000000020c000000202000200200e0800100030010022000048400012000c000010018001000420080c10200002a8000c001600002800008100020484205100a001800080020000a8000000400030800011008 ((((((m 1) % (2 : ℤ)) * (2 : ℤ) + ((m 0 + m 1 + m 3) % (2 : ℤ))) * (180 : ℤ) + (((119 : ℤ) * m 0 + (169 : ℤ) * m 1 + (41 : ℤ) * m 2 + (178 : ℤ) * m 3) % (180 : ℤ)))).toNat) = true)
    (hpred_26 : Nat.testBit
      0x9d009a68501802cd94050407811d6862090062241b25fc9040141aa460331602d055682d6d8040280510c526b
      ((((m 2) % (2 : ℤ)) * (180 : ℤ) + (((90 : ℤ) * m 0 + (175 : ℤ) * m 1 + (175 : ℤ) * m 2 +
      (18 : ℤ) * m 3) % (180 : ℤ))).toNat) = true)
    (hpred_27 : Nat.testBit
      0xf7bfff7ffffff3ffffbf7defffbffffbfffbffffffe7fffffffefffffefffffffffffffffffffffeffeffffffe
      ((((m 0) % (2 : ℤ)) * (180 : ℤ) + (((105 : ℤ) * m 0 + (94 : ℤ) * m 1 + (110 : ℤ) * m 2 +
      m 3) % (180 : ℤ))).toNat) = true)
    (hpred_28 : Nat.testBit 0x3fffffff ((((24 : ℤ) * m 0 + (4 : ℤ) * m 1 + (26 : ℤ) * m 2 +
      m 3) % (30 : ℤ)).toNat) = true)
    (hpred_29 : Nat.testBit
      0x1001600200005008000a20003080004400000000a0402000008000001000001000000001000000004026000200000000200020000404041000800000000000080000804100000010000004014008000000006010008040a00000000000002180000000024004000000c001100001099040042400001108000081200000002000080200100804000020000400000000000000008600024000002044080020000004000000000150000000100000004080020840000010404000000000002804001004000081000400011000001000000000009020000240800026840041125 ((((m 1) % (2 : ℤ)) * (900 : ℤ) + (((450 : ℤ) * m 0 + (775 : ℤ) * m 1 + (865 : ℤ) * m 2 + (18 : ℤ) * m 3) % (900 : ℤ))).toNat) = true)
    (hpred_30 : Nat.testBit 0x740a4080241855c ((((57 : ℤ) * m 0 + (15 : ℤ) * m 1 + (56 : ℤ) * m 2 +
      (58 : ℤ) * m 3) % (60 : ℤ)).toNat) = true)
    (hpred_31 : Nat.testBit
      0x59ffe53fbb9e5e32ede0a6edf577fbee15d4ffb33cbe269aadeeef6ef35f9366adf7f6eef6e4fcfb0eeab7eaed8e86d9bfe7e0563b6c75def9b9faff9fffb2fbd97ce7f7ee3efb7df4b9b3ffe0e87dcaeaaffaf3ecc65defbfd5 (((((3 : ℤ) * m 0 + m 2 + (2 : ℤ) * m 3) % (4 : ℤ)) * (180 : ℤ) + (((54 : ℤ) * m 0 + (28 : ℤ) * m 1 + (179 : ℤ) * m 2) % (180 : ℤ))).toNat) = true)
    (hpred_32 : Nat.testBit 0x3ef6b7dfdbfadbcf6d7bf3f ((((75 : ℤ) * m 0 + (64 : ℤ) * m 1 +
      (82 : ℤ) * m 2 + (18 : ℤ) * m 3) % (90 : ℤ)).toNat) = true)
    (hpred_33 : Nat.testBit 0xfff7fdfbf7bdfff ((((57 : ℤ) * m 0 + (2 : ℤ) * m 1 + (25 : ℤ) * m 2 +
      (10 : ℤ) * m 3) % (60 : ℤ)).toNat) = true)
    (hpred_34 : Nat.testBit 0x1f7dffeff7ff ((((m 0 + (2 : ℤ) * m 1) % (3 : ℤ)) * (15 : ℤ) +
      (((11 : ℤ) * m 0 + (11 : ℤ) * m 1 + (2 : ℤ) * m 2 + m 3) % (15 : ℤ))).toNat) = true)
    (hpred_35 : Nat.testBit 0xf7ffdfffdfffffbffffbb77f9effbefffeffdfdffffff ((((84 : ℤ) * m 0 +
      (61 : ℤ) * m 1 + (13 : ℤ) * m 2 + m 3) % (180 : ℤ)).toNat) = true)
    (hpred_36 : Nat.testBit 0xfeffbff3fefbefffffff ((((m 0 + (2 : ℤ) * m 2 +
      (3 : ℤ) * m 3) % (4 : ℤ)) * (20 : ℤ) + (((19 : ℤ) * m 1 + (2 : ℤ) * m 2 +
      (15 : ℤ) * m 3) % (20 : ℤ))).toNat) = true)
    (hpred_37 : Nat.testBit 0xfd7fffffbfffbfffff7feffefffeefffffff7fbffff7b ((((129 : ℤ) * m 0 +
      (166 : ℤ) * m 1 + (87 : ℤ) * m 2 + (120 : ℤ) * m 3) % (180 : ℤ)).toNat) = true)
    (hpred_38 : Nat.testBit 0xffffffddffffffbfffffff3fffffff ((((m 1 + m 2) % (2 : ℤ)) * (60 : ℤ) +
      (((44 : ℤ) * m 0 + (23 : ℤ) * m 1 + (50 : ℤ) * m 2 + m 3) % (60 : ℤ))).toNat) = true)
    (hpred_39 : Nat.testBit 0xeffffffffffffff ((((48 : ℤ) * m 0 + (23 : ℤ) * m 1 + (13 : ℤ) * m 2 +
      m 3) % (60 : ℤ)).toNat) = true)
    : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (36 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (36 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (36 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (36 : ℤ) + qd1 * (36 : ℤ) + qd2 * (36 : ℤ) + qd3 * (72 : ℤ) →
    (Nat.testBit 0x84cc167483b82080a872e8a3e9cb855b9a3a ((((1 * n1) % 2) * 2 + ((1 * n0 +
      1 * n3) % 2)) * 36 + ((11 * n0 + 7 * n1 + 5 * n2 + 34 *
      n3) % 36)) && Nat.testBit 0xe79fffbc7fdfdff76f (((1 * n1) % 2) * 36 + ((18 * n0 + 35 * n1 +
      35 * n2 + 18 *
      n3) % 36)) && Nat.testBit 0xeffffdfff7fefffb5efbbfff53ffdfffef6e6fffffeeffffdd77ff (((1 *
      n2) % 6) * 36 + ((32 * n0 + 7 * n1 + 1 * n2 + 33 * n3) % 36)) && Nat.testBit 0x1fb (((4 *
      n0 + 4 * n1 + 4 * n2 + 1 * n3) % 9)) && Nat.testBit 0xffebbfffefefdbfbfedfbffbfff (((1 * n1 +
      1 * n2) % 3) * 36 + ((35 * n0 + 4 * n1 + 34 * n2 + 18 *
      n3) % 36)) && Nat.testBit 0xfbfbffffffffffff77 (((1 * n1 + 1 * n2) % 2) * 36 + ((19 * n0 +
      7 * n1 + 33 * n2 + 1 * n3) % 36))) = true) ∧
    (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (36 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (36 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (36 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (180 : ℤ) + qd1 * (324 : ℤ) + qd2 * (180 : ℤ) + qd3 * (360 : ℤ) →
    (Nat.testBit
      0x80001040000000000041000020000000000000000000002000010000000000100000800000000000000000000010020000002002800000080100000000000100000000000000400000000100004000000000000000 ((((1 * n1 + 1 * n2) % 2) * 2 + ((1 * n0 + 1 * n1 + 1 * n2 + 1 * n3) % 2)) * 180 + ((125 * n0 + 41 * n1 + 120 * n2 + 136 * n3) % 180))) = true) ∧
    (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (36 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (36 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (36 : ℤ) + qd1 * (144 : ℤ) + qd2 * (180 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (0 : ℤ) + qd1 * (324 : ℤ) + qd2 * (180 : ℤ) + qd3 * (360 : ℤ) →
    (Nat.testBit
      0x20200000800080000000020c000000202000200200e0800100030010022000048400012000c000010018001000420080c10200002a8000c001600002800008100020484205100a001800080020000a8000000400030800011008 ((((1 * n1) % 2) * 2 + ((1 * n0 + 1 * n1 + 1 * n3) % 2)) * 180 + ((119 * n0 + 169 * n1 + 41 * n2 + 178 * n3) % 180))) = true) ∧
    (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (36 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (180 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (36 : ℤ) + qd1 * (0 : ℤ) + qd2 * (180 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (0 : ℤ) + qd1 * (180 : ℤ) + qd2 * (180 : ℤ) + qd3 * (360 : ℤ) →
    (Nat.testBit
      0x9d009a68501802cd94050407811d6862090062241b25fc9040141aa460331602d055682d6d8040280510c526b
      (((1 * n2) % 2) * 180 + ((90 * n0 + 175 * n1 + 175 * n2 + 18 *
      n3) % 180)) && Nat.testBit
      0xf7bfff7ffffff3ffffbf7defffbffffbfffbffffffe7fffffffefffffefffffffffffffffffffffeffeffffffe
      (((1 * n0) % 2) * 180 + ((105 * n0 + 94 * n1 + 110 * n2 + 1 *
      n3) % 180)) && Nat.testBit 0x3fffffff (((24 * n0 + 4 * n1 + 26 * n2 + 1 * n3) % 30))) =
      true) ∧
    (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (36 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (180 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (36 : ℤ) + qd1 * (0 : ℤ) + qd2 * (180 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (720 : ℤ) + qd1 * (900 : ℤ) + qd2 * (900 : ℤ) + qd3 * (1800 : ℤ) →
    (Nat.testBit
      0x1001600200005008000a20003080004400000000a0402000008000001000001000000001000000004026000200000000200020000404041000800000000000080000804100000010000004014008000000006010008040a00000000000002180000000024004000000c001100001099040042400001108000081200000002000080200100804000020000400000000000000008600024000002044080020000004000000000150000000100000004080020840000010404000000000002804001004000081000400011000001000000000009020000240800026840041125 (((1 * n1) % 2) * 900 + ((450 * n0 + 775 * n1 + 865 * n2 + 18 * n3) % 900))) = true) ∧
    (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (180 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (180 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (180 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (900 : ℤ) + qd1 * (900 : ℤ) + qd2 * (900 : ℤ) + qd3 * (1800 : ℤ) →
    (Nat.testBit 0x740a4080241855c (((57 * n0 + 15 * n1 + 56 * n2 +
      58 * n3) % 60)) && Nat.testBit
      0x59ffe53fbb9e5e32ede0a6edf577fbee15d4ffb33cbe269aadeeef6ef35f9366adf7f6eef6e4fcfb0eeab7eaed8e86d9bfe7e0563b6c75def9b9faff9fffb2fbd97ce7f7ee3efb7df4b9b3ffe0e87dcaeaaffaf3ecc65defbfd5 (((3 * n0 + 1 * n2 + 2 * n3) % 4) * 180 + ((54 * n0 + 28 * n1 + 179 * n2) % 180)) && Nat.testBit 0x3ef6b7dfdbfadbcf6d7bf3f (((75 * n0 + 64 * n1 + 82 * n2 + 18 * n3) % 90)) && Nat.testBit 0xfff7fdfbf7bdfff (((57 * n0 + 2 * n1 + 25 * n2 + 10 * n3) % 60)) && Nat.testBit 0x1f7dffeff7ff (((1 * n0 + 2 * n1) % 3) * 15 + ((11 * n0 + 11 * n1 + 2 * n2 + 1 * n3) % 15)) && Nat.testBit 0xf7ffdfffdfffffbffffbb77f9effbefffeffdfdffffff (((84 * n0 + 61 * n1 + 13 * n2 + 1 * n3) % 180)) && Nat.testBit 0xfeffbff3fefbefffffff (((1 * n0 + 2 * n2 + 3 * n3) % 4) * 20 + ((19 * n1 + 2 * n2 + 15 * n3) % 20)) && Nat.testBit 0xfd7fffffbfffbfffff7feffefffeefffffff7fbffff7b (((129 * n0 + 166 * n1 + 87 * n2 + 120 * n3) % 180)) && Nat.testBit 0xffffffddffffffbfffffff3fffffff (((1 * n1 + 1 * n2) % 2) * 60 + ((44 * n0 + 23 * n1 + 50 * n2 + 1 * n3) % 60)) && Nat.testBit 0xeffffffffffffff (((48 * n0 + 23 * n1 + 13 * n2 + 1 * n3) % 60))) = true) :=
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
  have hs_12 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (36 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (36 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (36 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (36 : ℤ) + qd1 * (36 : ℤ) + qd2 * (36 : ℤ) + qd3 * (72 : ℤ) →
    (Nat.testBit 0x84cc167483b82080a872e8a3e9cb855b9a3a ((((1 * n1) % 2) * 2 + ((1 * n0 +
      1 * n3) % 2)) * 36 + ((11 * n0 + 7 * n1 + 5 * n2 + 34 *
      n3) % 36)) && Nat.testBit 0xe79fffbc7fdfdff76f (((1 * n1) % 2) * 36 + ((18 * n0 + 35 * n1 +
      35 * n2 + 18 *
      n3) % 36)) && Nat.testBit 0xeffffdfff7fefffb5efbbfff53ffdfffef6e6fffffeeffffdd77ff (((1 *
      n2) % 6) * 36 + ((32 * n0 + 7 * n1 + 1 * n2 + 33 * n3) % 36)) && Nat.testBit 0x1fb (((4 *
      n0 + 4 * n1 + 4 * n2 + 1 * n3) % 9)) && Nat.testBit 0xffebbfffefefdbfbfedfbffbfff (((1 * n1 +
      1 * n2) % 3) * 36 + ((35 * n0 + 4 * n1 + 34 * n2 + 18 *
      n3) % 36)) && Nat.testBit 0xfbfbffffffffffff77 (((1 * n1 + 1 * n2) % 2) * 36 + ((19 * n0 +
      7 * n1 + 33 * n2 + 1 * n3) % 36))) = true) := by
    clear * - m htonat2 htonat3 hpred_18 hpred_19 hpred_20 hpred_21 hpred_22 hpred_23
    intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm0' hm1' hm2' hm3'
    have hpf_0 : Nat.testBit 0x84cc167483b82080a872e8a3e9cb855b9a3a ((((1 * n1) % 2) * 2 +
        ((1 * n0 + 1 * n3) % 2)) * 36 + ((11 * n0 + 7 * n1 + 5 * n2 + 34 * n3) % 36)) = true := by
      have hce : ((((((m 1) % (2 : ℤ)) * (2 : ℤ) + ((m 0 + m 3) % (2 : ℤ))) * (36 : ℤ) +
          (((11 : ℤ) * m 0 + (7 : ℤ) * m 1 + (5 : ℤ) * m 2 + (34 : ℤ) * m 3) % (36 : ℤ)))).toNat) =
          (((1 * n1) % 2) * 2 + ((1 * n0 + 1 * n3) % 2)) * 36 + ((11 * n0 + 7 * n1 + 5 * n2 +
          34 * n3) % 36) := by
        have hml_0 : (m 1) % (2 : ℤ) = (((1 * n1) % 2 : ℕ) : ℤ) := by
          have heq : (m 1) = ((1 : ℤ) * (n1 : ℤ)) + (2 : ℤ) * ((18 : ℤ) * qd1) := by rw [hm1']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_1 : (m 0 + m 3) % (2 : ℤ) = (((1 * n0 + 1 * n3) % 2 : ℕ) : ℤ) := by
          have heq : (m 0 + m 3) = ((1 : ℤ) * (n0 : ℤ) + (1 : ℤ) * (n3 : ℤ)) +
              (2 : ℤ) * ((36 : ℤ) * qd0 + (18 : ℤ) * qd1 + (18 : ℤ) * qd2 + (36 : ℤ) * qd3) := by
                rw [hm0', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_2 : ((11 : ℤ) * m 0 + (7 : ℤ) * m 1 + (5 : ℤ) * m 2 + (34 : ℤ) * m 3) % (36 : ℤ) =
            (((11 * n0 + 7 * n1 + 5 * n2 + 34 * n3) % 36 : ℕ) : ℤ) := by
          have heq : ((11 : ℤ) * m 0 + (7 : ℤ) * m 1 + (5 : ℤ) * m 2 + (34 : ℤ) * m 3) =
              ((11 : ℤ) * (n0 : ℤ) + (7 : ℤ) * (n1 : ℤ) + (5 : ℤ) * (n2 : ℤ) +
              (34 : ℤ) * (n3 : ℤ)) + (36 : ℤ) * ((45 : ℤ) * qd0 + (41 : ℤ) * qd1 + (39 : ℤ) * qd2 +
              (68 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0, hml_1, hml_2]
        exact (htonat3 _ _ _ _ _).symm
      rw [← hce]; exact hpred_19
    have hpf_1 : Nat.testBit 0xe79fffbc7fdfdff76f (((1 * n1) % 2) * 36 + ((18 * n0 + 35 * n1 +
        35 * n2 + 18 * n3) % 36)) = true := by
      have hce : ((((m 1) % (2 : ℤ)) * (36 : ℤ) + (((18 : ℤ) * m 0 + (35 : ℤ) * m 1 +
          (35 : ℤ) * m 2 + (18 : ℤ) * m 3) % (36 : ℤ))).toNat) = ((1 * n1) % 2) * 36 + ((18 * n0 +
          35 * n1 + 35 * n2 + 18 * n3) % 36) := by
        have hml_0 : (m 1) % (2 : ℤ) = (((1 * n1) % 2 : ℕ) : ℤ) := by
          have heq : (m 1) = ((1 : ℤ) * (n1 : ℤ)) + (2 : ℤ) * ((18 : ℤ) * qd1) := by rw [hm1']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_1 : ((18 : ℤ) * m 0 + (35 : ℤ) * m 1 + (35 : ℤ) * m 2 +
            (18 : ℤ) * m 3) % (36 : ℤ) = (((18 * n0 + 35 * n1 + 35 * n2 +
            18 * n3) % 36 : ℕ) : ℤ) := by
          have heq : ((18 : ℤ) * m 0 + (35 : ℤ) * m 1 + (35 : ℤ) * m 2 + (18 : ℤ) * m 3) =
              ((18 : ℤ) * (n0 : ℤ) + (35 : ℤ) * (n1 : ℤ) + (35 : ℤ) * (n2 : ℤ) +
              (18 : ℤ) * (n3 : ℤ)) + (36 : ℤ) * ((36 : ℤ) * qd0 + (53 : ℤ) * qd1 + (53 : ℤ) * qd2 +
              (36 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0, hml_1]
        exact (htonat2 _ _ _).symm
      rw [← hce]; exact hpred_20
    have hpf_2 : Nat.testBit 0xeffffdfff7fefffb5efbbfff53ffdfffef6e6fffffeeffffdd77ff (((1 *
        n2) % 6) * 36 + ((32 * n0 + 7 * n1 + 1 * n2 + 33 * n3) % 36)) = true := by
      have hce : ((((m 2) % (6 : ℤ)) * (36 : ℤ) + (((32 : ℤ) * m 0 + (7 : ℤ) * m 1 + m 2 +
          (33 : ℤ) * m 3) % (36 : ℤ))).toNat) = ((1 * n2) % 6) * 36 + ((32 * n0 + 7 * n1 + 1 * n2 +
          33 * n3) % 36) := by
        have hml_0 : (m 2) % (6 : ℤ) = (((1 * n2) % 6 : ℕ) : ℤ) := by
          have heq : (m 2) = ((1 : ℤ) * (n2 : ℤ)) + (6 : ℤ) * ((6 : ℤ) * qd2) := by rw [hm2']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_1 : ((32 : ℤ) * m 0 + (7 : ℤ) * m 1 + m 2 + (33 : ℤ) * m 3) % (36 : ℤ) =
            (((32 * n0 + 7 * n1 + 1 * n2 + 33 * n3) % 36 : ℕ) : ℤ) := by
          have heq : ((32 : ℤ) * m 0 + (7 : ℤ) * m 1 + m 2 + (33 : ℤ) * m 3) =
              ((32 : ℤ) * (n0 : ℤ) + (7 : ℤ) * (n1 : ℤ) + (1 : ℤ) * (n2 : ℤ) +
              (33 : ℤ) * (n3 : ℤ)) + (36 : ℤ) * ((65 : ℤ) * qd0 + (40 : ℤ) * qd1 + (34 : ℤ) * qd2 +
              (66 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0, hml_1]
        exact (htonat2 _ _ _).symm
      rw [← hce]; exact hpred_21
    have hpf_3 : Nat.testBit 0x1fb (((4 * n0 + 4 * n1 + 4 * n2 + 1 * n3) % 9)) = true := by
      have hce : ((((4 : ℤ) * m 0 + (4 : ℤ) * m 1 + (4 : ℤ) * m 2 + m 3) % (9 : ℤ)).toNat) =
          ((4 * n0 + 4 * n1 + 4 * n2 + 1 * n3) % 9) := by
        have hml_0 : ((4 : ℤ) * m 0 + (4 : ℤ) * m 1 + (4 : ℤ) * m 2 + m 3) % (9 : ℤ) =
            (((4 * n0 + 4 * n1 + 4 * n2 + 1 * n3) % 9 : ℕ) : ℤ) := by
          have heq : ((4 : ℤ) * m 0 + (4 : ℤ) * m 1 + (4 : ℤ) * m 2 + m 3) =
              ((4 : ℤ) * (n0 : ℤ) + (4 : ℤ) * (n1 : ℤ) + (4 : ℤ) * (n2 : ℤ) + (1 : ℤ) * (n3 : ℤ)) +
              (9 : ℤ) * ((20 : ℤ) * qd0 + (20 : ℤ) * qd1 + (20 : ℤ) * qd2 + (8 : ℤ) * qd3) := by
                rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0]
        exact Int.toNat_natCast _
      rw [← hce]; exact hpred_18
    have hpf_4 : Nat.testBit 0xffebbfffefefdbfbfedfbffbfff (((1 * n1 + 1 * n2) % 3) * 36 +
        ((35 * n0 + 4 * n1 + 34 * n2 + 18 * n3) % 36)) = true := by
      have hce : ((((m 1 + m 2) % (3 : ℤ)) * (36 : ℤ) + (((35 : ℤ) * m 0 + (4 : ℤ) * m 1 +
          (34 : ℤ) * m 2 + (18 : ℤ) * m 3) % (36 : ℤ))).toNat) = ((1 * n1 + 1 * n2) % 3) * 36 +
          ((35 * n0 + 4 * n1 + 34 * n2 + 18 * n3) % 36) := by
        have hml_0 : (m 1 + m 2) % (3 : ℤ) = (((1 * n1 + 1 * n2) % 3 : ℕ) : ℤ) := by
          have heq : (m 1 + m 2) = ((1 : ℤ) * (n1 : ℤ) + (1 : ℤ) * (n2 : ℤ)) +
              (3 : ℤ) * ((12 : ℤ) * qd1 + (12 : ℤ) * qd2) := by rw [hm1', hm2']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_1 : ((35 : ℤ) * m 0 + (4 : ℤ) * m 1 + (34 : ℤ) * m 2 +
            (18 : ℤ) * m 3) % (36 : ℤ) = (((35 * n0 + 4 * n1 + 34 * n2 + 18 * n3) % 36 : ℕ) : ℤ) :=
            by
          have heq : ((35 : ℤ) * m 0 + (4 : ℤ) * m 1 + (34 : ℤ) * m 2 + (18 : ℤ) * m 3) =
              ((35 : ℤ) * (n0 : ℤ) + (4 : ℤ) * (n1 : ℤ) + (34 : ℤ) * (n2 : ℤ) +
              (18 : ℤ) * (n3 : ℤ)) + (36 : ℤ) * ((53 : ℤ) * qd0 + (22 : ℤ) * qd1 + (52 : ℤ) * qd2 +
              (36 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0, hml_1]
        exact (htonat2 _ _ _).symm
      rw [← hce]; exact hpred_22
    have hpf_5 : Nat.testBit 0xfbfbffffffffffff77 (((1 * n1 + 1 * n2) % 2) * 36 + ((19 * n0 +
        7 * n1 + 33 * n2 + 1 * n3) % 36)) = true := by
      have hce : ((((m 1 + m 2) % (2 : ℤ)) * (36 : ℤ) + (((19 : ℤ) * m 0 + (7 : ℤ) * m 1 +
          (33 : ℤ) * m 2 + m 3) % (36 : ℤ))).toNat) = ((1 * n1 + 1 * n2) % 2) * 36 + ((19 * n0 +
          7 * n1 + 33 * n2 + 1 * n3) % 36) := by
        have hml_0 : (m 1 + m 2) % (2 : ℤ) = (((1 * n1 + 1 * n2) % 2 : ℕ) : ℤ) := by
          have heq : (m 1 + m 2) = ((1 : ℤ) * (n1 : ℤ) + (1 : ℤ) * (n2 : ℤ)) +
              (2 : ℤ) * ((18 : ℤ) * qd1 + (18 : ℤ) * qd2) := by rw [hm1', hm2']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_1 : ((19 : ℤ) * m 0 + (7 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) % (36 : ℤ) =
            (((19 * n0 + 7 * n1 + 33 * n2 + 1 * n3) % 36 : ℕ) : ℤ) := by
          have heq : ((19 : ℤ) * m 0 + (7 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) =
              ((19 : ℤ) * (n0 : ℤ) + (7 : ℤ) * (n1 : ℤ) + (33 : ℤ) * (n2 : ℤ) +
              (1 : ℤ) * (n3 : ℤ)) + (36 : ℤ) * ((20 : ℤ) * qd0 + (8 : ℤ) * qd1 + (34 : ℤ) * qd2 +
              (2 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0, hml_1]
        exact (htonat2 _ _ _).symm
      rw [← hce]; exact hpred_23
    simp only [hpf_0, hpf_1, hpf_2, hpf_3, hpf_4, hpf_5, Bool.and_self]
  have hs_13 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (36 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (36 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (36 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (180 : ℤ) + qd1 * (324 : ℤ) + qd2 * (180 : ℤ) + qd3 * (360 : ℤ) →
    (Nat.testBit
      0x80001040000000000041000020000000000000000000002000010000000000100000800000000000000000000010020000002002800000080100000000000100000000000000400000000100004000000000000000 ((((1 * n1 + 1 * n2) % 2) * 2 + ((1 * n0 + 1 * n1 + 1 * n2 + 1 * n3) % 2)) * 180 + ((125 * n0 + 41 * n1 + 120 * n2 + 136 * n3) % 180))) = true) := by
    clear * - m htonat2 htonat3 hpred_24
    intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm0' hm1' hm2' hm3'
    have hpf_0 : Nat.testBit
        0x80001040000000000041000020000000000000000000002000010000000000100000800000000000000000000010020000002002800000080100000000000100000000000000400000000100004000000000000000 ((((1 * n1 + 1 * n2) % 2) * 2 + ((1 * n0 + 1 * n1 + 1 * n2 + 1 * n3) % 2)) * 180 + ((125 * n0 + 41 * n1 + 120 * n2 + 136 * n3) % 180)) = true := by
      have hce : ((((((m 1 + m 2) % (2 : ℤ)) * (2 : ℤ) + ((m 0 + m 1 + m 2 +
          m 3) % (2 : ℤ))) * (180 : ℤ) + (((125 : ℤ) * m 0 + (41 : ℤ) * m 1 + (120 : ℤ) * m 2 +
          (136 : ℤ) * m 3) % (180 : ℤ)))).toNat) = (((1 * n1 + 1 * n2) % 2) * 2 + ((1 * n0 +
          1 * n1 + 1 * n2 + 1 * n3) % 2)) * 180 + ((125 * n0 + 41 * n1 + 120 * n2 +
          136 * n3) % 180) := by
        have hml_0 : (m 1 + m 2) % (2 : ℤ) = (((1 * n1 + 1 * n2) % 2 : ℕ) : ℤ) := by
          have heq : (m 1 + m 2) = ((1 : ℤ) * (n1 : ℤ) + (1 : ℤ) * (n2 : ℤ)) +
              (2 : ℤ) * ((18 : ℤ) * qd1 + (18 : ℤ) * qd2) := by rw [hm1', hm2']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_1 : (m 0 + m 1 + m 2 + m 3) % (2 : ℤ) = (((1 * n0 + 1 * n1 + 1 * n2 +
            1 * n3) % 2 : ℕ) : ℤ) := by
          have heq : (m 0 + m 1 + m 2 + m 3) = ((1 : ℤ) * (n0 : ℤ) + (1 : ℤ) * (n1 : ℤ) +
              (1 : ℤ) * (n2 : ℤ) + (1 : ℤ) * (n3 : ℤ)) + (2 : ℤ) * ((108 : ℤ) * qd0 +
              (180 : ℤ) * qd1 + (108 : ℤ) * qd2 + (180 : ℤ) * qd3) := by
                rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_2 : ((125 : ℤ) * m 0 + (41 : ℤ) * m 1 + (120 : ℤ) * m 2 +
            (136 : ℤ) * m 3) % (180 : ℤ) = (((125 * n0 + 41 * n1 + 120 * n2 +
            136 * n3) % 180 : ℕ) : ℤ) := by
          have heq : ((125 : ℤ) * m 0 + (41 : ℤ) * m 1 + (120 : ℤ) * m 2 + (136 : ℤ) * m 3) =
              ((125 : ℤ) * (n0 : ℤ) + (41 : ℤ) * (n1 : ℤ) + (120 : ℤ) * (n2 : ℤ) +
              (136 : ℤ) * (n3 : ℤ)) + (180 : ℤ) * ((161 : ℤ) * qd0 + (253 : ℤ) * qd1 +
              (160 : ℤ) * qd2 + (272 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0, hml_1, hml_2]
        exact (htonat3 _ _ _ _ _).symm
      rw [← hce]; exact hpred_24
    simp only [hpf_0]
  have hs_14 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (36 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (36 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (36 : ℤ) + qd1 * (144 : ℤ) + qd2 * (180 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (0 : ℤ) + qd1 * (324 : ℤ) + qd2 * (180 : ℤ) + qd3 * (360 : ℤ) →
    (Nat.testBit
      0x20200000800080000000020c000000202000200200e0800100030010022000048400012000c000010018001000420080c10200002a8000c001600002800008100020484205100a001800080020000a8000000400030800011008 ((((1 * n1) % 2) * 2 + ((1 * n0 + 1 * n1 + 1 * n3) % 2)) * 180 + ((119 * n0 + 169 * n1 + 41 * n2 + 178 * n3) % 180))) = true) := by
    clear * - m htonat2 htonat3 hpred_25
    intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm0' hm1' hm2' hm3'
    have hpf_0 : Nat.testBit
        0x20200000800080000000020c000000202000200200e0800100030010022000048400012000c000010018001000420080c10200002a8000c001600002800008100020484205100a001800080020000a8000000400030800011008 ((((1 * n1) % 2) * 2 + ((1 * n0 + 1 * n1 + 1 * n3) % 2)) * 180 + ((119 * n0 + 169 * n1 + 41 * n2 + 178 * n3) % 180)) = true := by
      have hce : ((((((m 1) % (2 : ℤ)) * (2 : ℤ) + ((m 0 + m 1 + m 3) % (2 : ℤ))) * (180 : ℤ) +
          (((119 : ℤ) * m 0 + (169 : ℤ) * m 1 + (41 : ℤ) * m 2 + (178 : ℤ) *
          m 3) % (180 : ℤ)))).toNat) = (((1 * n1) % 2) * 2 + ((1 * n0 + 1 * n1 +
          1 * n3) % 2)) * 180 + ((119 * n0 + 169 * n1 + 41 * n2 + 178 * n3) % 180) := by
        have hml_0 : (m 1) % (2 : ℤ) = (((1 * n1) % 2 : ℕ) : ℤ) := by
          have heq : (m 1) = ((1 : ℤ) * (n1 : ℤ)) + (2 : ℤ) * ((18 : ℤ) * qd1) := by rw [hm1']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_1 : (m 0 + m 1 + m 3) % (2 : ℤ) = (((1 * n0 + 1 * n1 + 1 * n3) % 2 : ℕ) : ℤ) := by
          have heq : (m 0 + m 1 + m 3) = ((1 : ℤ) * (n0 : ℤ) + (1 : ℤ) * (n1 : ℤ) +
              (1 : ℤ) * (n3 : ℤ)) + (2 : ℤ) * ((18 : ℤ) * qd0 + (180 : ℤ) * qd1 + (90 : ℤ) * qd2 +
              (180 : ℤ) * qd3) := by rw [hm0', hm1', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_2 : ((119 : ℤ) * m 0 + (169 : ℤ) * m 1 + (41 : ℤ) * m 2 +
            (178 : ℤ) * m 3) % (180 : ℤ) = (((119 * n0 + 169 * n1 + 41 * n2 +
            178 * n3) % 180 : ℕ) : ℤ) := by
          have heq : ((119 : ℤ) * m 0 + (169 : ℤ) * m 1 + (41 : ℤ) * m 2 + (178 : ℤ) * m 3) =
              ((119 : ℤ) * (n0 : ℤ) + (169 : ℤ) * (n1 : ℤ) + (41 : ℤ) * (n2 : ℤ) +
              (178 : ℤ) * (n3 : ℤ)) + (180 : ℤ) * ((32 : ℤ) * qd0 + (387 : ℤ) * qd1 +
              (219 : ℤ) * qd2 + (356 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0, hml_1, hml_2]
        exact (htonat3 _ _ _ _ _).symm
      rw [← hce]; exact hpred_25
    simp only [hpf_0]
  have hs_15 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (36 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (180 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (36 : ℤ) + qd1 * (0 : ℤ) + qd2 * (180 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (0 : ℤ) + qd1 * (180 : ℤ) + qd2 * (180 : ℤ) + qd3 * (360 : ℤ) →
    (Nat.testBit
      0x9d009a68501802cd94050407811d6862090062241b25fc9040141aa460331602d055682d6d8040280510c526b
      (((1 * n2) % 2) * 180 + ((90 * n0 + 175 * n1 + 175 * n2 + 18 *
      n3) % 180)) && Nat.testBit
      0xf7bfff7ffffff3ffffbf7defffbffffbfffbffffffe7fffffffefffffefffffffffffffffffffffeffeffffffe
      (((1 * n0) % 2) * 180 + ((105 * n0 + 94 * n1 + 110 * n2 + 1 *
      n3) % 180)) && Nat.testBit 0x3fffffff (((24 * n0 + 4 * n1 + 26 * n2 + 1 * n3) % 30))) =
      true) := by
    clear * - m htonat2 htonat3 hpred_26 hpred_27 hpred_28
    intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm0' hm1' hm2' hm3'
    have hpf_0 : Nat.testBit
        0x9d009a68501802cd94050407811d6862090062241b25fc9040141aa460331602d055682d6d8040280510c526b
        (((1 * n2) % 2) * 180 + ((90 * n0 + 175 * n1 + 175 * n2 + 18 * n3) % 180)) = true := by
      have hce : ((((m 2) % (2 : ℤ)) * (180 : ℤ) + (((90 : ℤ) * m 0 + (175 : ℤ) * m 1 +
          (175 : ℤ) * m 2 + (18 : ℤ) * m 3) % (180 : ℤ))).toNat) =
          ((1 * n2) % 2) * 180 + ((90 * n0 + 175 * n1 + 175 * n2 + 18 * n3) % 180) := by
        have hml_0 : (m 2) % (2 : ℤ) = (((1 * n2) % 2 : ℕ) : ℤ) := by
          have heq : (m 2) = ((1 : ℤ) * (n2 : ℤ)) + (2 : ℤ) * ((18 : ℤ) * qd0 + (90 : ℤ) * qd2) :=
              by rw [hm2']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_1 : ((90 : ℤ) * m 0 + (175 : ℤ) * m 1 + (175 : ℤ) * m 2 +
            (18 : ℤ) * m 3) % (180 : ℤ) = (((90 * n0 + 175 * n1 + 175 * n2 +
            18 * n3) % 180 : ℕ) : ℤ) := by
          have heq : ((90 : ℤ) * m 0 + (175 : ℤ) * m 1 + (175 : ℤ) * m 2 + (18 : ℤ) * m 3) =
              ((90 : ℤ) * (n0 : ℤ) + (175 : ℤ) * (n1 : ℤ) + (175 : ℤ) * (n2 : ℤ) +
              (18 : ℤ) * (n3 : ℤ)) + (180 : ℤ) * ((53 : ℤ) * qd0 + (193 : ℤ) * qd1 +
              (193 : ℤ) * qd2 + (36 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0, hml_1]
        exact (htonat2 _ _ _).symm
      rw [← hce]; exact hpred_26
    have hpf_1 : Nat.testBit
        0xf7bfff7ffffff3ffffbf7defffbffffbfffbffffffe7fffffffefffffefffffffffffffffffffffeffeffffffe
        (((1 * n0) % 2) * 180 + ((105 * n0 + 94 * n1 + 110 * n2 + 1 * n3) % 180)) = true := by
      have hce : ((((m 0) % (2 : ℤ)) * (180 : ℤ) + (((105 : ℤ) * m 0 + (94 : ℤ) * m 1 +
          (110 : ℤ) * m 2 + m 3) % (180 : ℤ))).toNat) = ((1 * n0) % 2) * 180 + ((105 * n0 +
          94 * n1 + 110 * n2 + 1 * n3) % 180) := by
        have hml_0 : (m 0) % (2 : ℤ) = (((1 * n0) % 2 : ℕ) : ℤ) := by
          have heq : (m 0) = ((1 : ℤ) * (n0 : ℤ)) + (2 : ℤ) * ((18 : ℤ) * qd0) := by rw [hm0']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_1 : ((105 : ℤ) * m 0 + (94 : ℤ) * m 1 + (110 : ℤ) * m 2 + m 3) % (180 : ℤ) =
            (((105 * n0 + 94 * n1 + 110 * n2 + 1 * n3) % 180 : ℕ) : ℤ) := by
          have heq : ((105 : ℤ) * m 0 + (94 : ℤ) * m 1 + (110 : ℤ) * m 2 + m 3) =
              ((105 : ℤ) * (n0 : ℤ) + (94 : ℤ) * (n1 : ℤ) + (110 : ℤ) * (n2 : ℤ) +
              (1 : ℤ) * (n3 : ℤ)) + (180 : ℤ) * ((43 : ℤ) * qd0 + (95 : ℤ) * qd1 +
              (111 : ℤ) * qd2 + (2 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0, hml_1]
        exact (htonat2 _ _ _).symm
      rw [← hce]; exact hpred_27
    have hpf_2 : Nat.testBit 0x3fffffff (((24 * n0 + 4 * n1 + 26 * n2 + 1 * n3) % 30)) = true := by
      have hce : ((((24 : ℤ) * m 0 + (4 : ℤ) * m 1 + (26 : ℤ) * m 2 + m 3) % (30 : ℤ)).toNat) =
          ((24 * n0 + 4 * n1 + 26 * n2 + 1 * n3) % 30) := by
        have hml_0 : ((24 : ℤ) * m 0 + (4 : ℤ) * m 1 + (26 : ℤ) * m 2 + m 3) % (30 : ℤ) =
            (((24 * n0 + 4 * n1 + 26 * n2 + 1 * n3) % 30 : ℕ) : ℤ) := by
          have heq : ((24 : ℤ) * m 0 + (4 : ℤ) * m 1 + (26 : ℤ) * m 2 + m 3) =
              ((24 : ℤ) * (n0 : ℤ) + (4 : ℤ) * (n1 : ℤ) + (26 : ℤ) * (n2 : ℤ) +
              (1 : ℤ) * (n3 : ℤ)) + (30 : ℤ) * ((60 : ℤ) * qd0 + (30 : ℤ) * qd1 + (162 : ℤ) * qd2 +
              (12 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0]
        exact Int.toNat_natCast _
      rw [← hce]; exact hpred_28
    simp only [hpf_0, hpf_1, hpf_2, Bool.and_self]
  have hs_16 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (36 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (180 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (36 : ℤ) + qd1 * (0 : ℤ) + qd2 * (180 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (720 : ℤ) + qd1 * (900 : ℤ) + qd2 * (900 : ℤ) + qd3 * (1800 : ℤ) →
    (Nat.testBit
      0x1001600200005008000a20003080004400000000a0402000008000001000001000000001000000004026000200000000200020000404041000800000000000080000804100000010000004014008000000006010008040a00000000000002180000000024004000000c001100001099040042400001108000081200000002000080200100804000020000400000000000000008600024000002044080020000004000000000150000000100000004080020840000010404000000000002804001004000081000400011000001000000000009020000240800026840041125 (((1 * n1) % 2) * 900 + ((450 * n0 + 775 * n1 + 865 * n2 + 18 * n3) % 900))) = true) := by
    clear * - m htonat2 htonat3 hpred_29
    intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm0' hm1' hm2' hm3'
    have hpf_0 : Nat.testBit
        0x1001600200005008000a20003080004400000000a0402000008000001000001000000001000000004026000200000000200020000404041000800000000000080000804100000010000004014008000000006010008040a00000000000002180000000024004000000c001100001099040042400001108000081200000002000080200100804000020000400000000000000008600024000002044080020000004000000000150000000100000004080020840000010404000000000002804001004000081000400011000001000000000009020000240800026840041125 (((1 * n1) % 2) * 900 + ((450 * n0 + 775 * n1 + 865 * n2 + 18 * n3) % 900)) = true := by
      have hce : ((((m 1) % (2 : ℤ)) * (900 : ℤ) + (((450 : ℤ) * m 0 + (775 : ℤ) * m 1 +
          (865 : ℤ) * m 2 + (18 : ℤ) * m 3) % (900 : ℤ))).toNat) =
          ((1 * n1) % 2) * 900 + ((450 * n0 + 775 * n1 + 865 * n2 + 18 * n3) % 900) := by
        have hml_0 : (m 1) % (2 : ℤ) = (((1 * n1) % 2 : ℕ) : ℤ) := by
          have heq : (m 1) = ((1 : ℤ) * (n1 : ℤ)) + (2 : ℤ) * ((90 : ℤ) * qd1) := by rw [hm1']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_1 : ((450 : ℤ) * m 0 + (775 : ℤ) * m 1 + (865 : ℤ) * m 2 +
            (18 : ℤ) * m 3) % (900 : ℤ) = (((450 * n0 + 775 * n1 + 865 * n2 +
            18 * n3) % 900 : ℕ) : ℤ) := by
          have heq : ((450 : ℤ) * m 0 + (775 : ℤ) * m 1 + (865 : ℤ) * m 2 + (18 : ℤ) * m 3) =
              ((450 : ℤ) * (n0 : ℤ) + (775 : ℤ) * (n1 : ℤ) + (865 : ℤ) * (n2 : ℤ) +
              (18 : ℤ) * (n3 : ℤ)) + (900 : ℤ) * ((67 : ℤ) * qd0 + (173 : ℤ) * qd1 +
              (191 : ℤ) * qd2 + (36 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0, hml_1]
        exact (htonat2 _ _ _).symm
      rw [← hce]; exact hpred_29
    simp only [hpf_0]
  have hs_17 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (180 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (180 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (180 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (900 : ℤ) + qd1 * (900 : ℤ) + qd2 * (900 : ℤ) + qd3 * (1800 : ℤ) →
    (Nat.testBit 0x740a4080241855c (((57 * n0 + 15 * n1 + 56 * n2 +
      58 * n3) % 60)) && Nat.testBit
      0x59ffe53fbb9e5e32ede0a6edf577fbee15d4ffb33cbe269aadeeef6ef35f9366adf7f6eef6e4fcfb0eeab7eaed8e86d9bfe7e0563b6c75def9b9faff9fffb2fbd97ce7f7ee3efb7df4b9b3ffe0e87dcaeaaffaf3ecc65defbfd5 (((3 * n0 + 1 * n2 + 2 * n3) % 4) * 180 + ((54 * n0 + 28 * n1 + 179 * n2) % 180)) && Nat.testBit 0x3ef6b7dfdbfadbcf6d7bf3f (((75 * n0 + 64 * n1 + 82 * n2 + 18 * n3) % 90)) && Nat.testBit 0xfff7fdfbf7bdfff (((57 * n0 + 2 * n1 + 25 * n2 + 10 * n3) % 60)) && Nat.testBit 0x1f7dffeff7ff (((1 * n0 + 2 * n1) % 3) * 15 + ((11 * n0 + 11 * n1 + 2 * n2 + 1 * n3) % 15)) && Nat.testBit 0xf7ffdfffdfffffbffffbb77f9effbefffeffdfdffffff (((84 * n0 + 61 * n1 + 13 * n2 + 1 * n3) % 180)) && Nat.testBit 0xfeffbff3fefbefffffff (((1 * n0 + 2 * n2 + 3 * n3) % 4) * 20 + ((19 * n1 + 2 * n2 + 15 * n3) % 20)) && Nat.testBit 0xfd7fffffbfffbfffff7feffefffeefffffff7fbffff7b (((129 * n0 + 166 * n1 + 87 * n2 + 120 * n3) % 180)) && Nat.testBit 0xffffffddffffffbfffffff3fffffff (((1 * n1 + 1 * n2) % 2) * 60 + ((44 * n0 + 23 * n1 + 50 * n2 + 1 * n3) % 60)) && Nat.testBit 0xeffffffffffffff (((48 * n0 + 23 * n1 + 13 * n2 + 1 * n3) % 60))) = true) := by
    clear * -
      m htonat2 htonat3 hpred_30 hpred_31 hpred_32 hpred_33 hpred_34 hpred_35 hpred_36 hpred_37
      hpred_38 hpred_39
    intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm0' hm1' hm2' hm3'
    have hpf_0 : Nat.testBit 0x740a4080241855c (((57 * n0 + 15 * n1 + 56 * n2 + 58 * n3) % 60)) =
        true := by
      have hce : ((((57 : ℤ) * m 0 + (15 : ℤ) * m 1 + (56 : ℤ) * m 2 +
          (58 : ℤ) * m 3) % (60 : ℤ)).toNat) = ((57 * n0 + 15 * n1 + 56 * n2 + 58 * n3) % 60) := by
        have hml_0 : ((57 : ℤ) * m 0 + (15 : ℤ) * m 1 + (56 : ℤ) * m 2 +
            (58 : ℤ) * m 3) % (60 : ℤ) = (((57 * n0 + 15 * n1 + 56 * n2 +
            58 * n3) % 60 : ℕ) : ℤ) := by
          have heq : ((57 : ℤ) * m 0 + (15 : ℤ) * m 1 + (56 : ℤ) * m 2 + (58 : ℤ) * m 3) =
              ((57 : ℤ) * (n0 : ℤ) + (15 : ℤ) * (n1 : ℤ) + (56 : ℤ) * (n2 : ℤ) +
              (58 : ℤ) * (n3 : ℤ)) + (60 : ℤ) * ((1041 : ℤ) * qd0 + (915 : ℤ) * qd1 +
              (1038 : ℤ) * qd2 + (1740 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0]
        exact Int.toNat_natCast _
      rw [← hce]; exact hpred_30
    have hpf_1 : Nat.testBit
        0x59ffe53fbb9e5e32ede0a6edf577fbee15d4ffb33cbe269aadeeef6ef35f9366adf7f6eef6e4fcfb0eeab7eaed8e86d9bfe7e0563b6c75def9b9faff9fffb2fbd97ce7f7ee3efb7df4b9b3ffe0e87dcaeaaffaf3ecc65defbfd5 (((3 * n0 + 1 * n2 + 2 * n3) % 4) * 180 + ((54 * n0 + 28 * n1 + 179 * n2) % 180)) = true := by
      have hce : (((((3 : ℤ) * m 0 + m 2 + (2 : ℤ) * m 3) % (4 : ℤ)) * (180 : ℤ) +
          (((54 : ℤ) * m 0 + (28 : ℤ) * m 1 + (179 : ℤ) * m 2) % (180 : ℤ))).toNat) =
          ((3 * n0 + 1 * n2 + 2 * n3) % 4) * 180 + ((54 * n0 + 28 * n1 + 179 * n2) % 180) := by
        have hml_0 : ((3 : ℤ) * m 0 + m 2 + (2 : ℤ) * m 3) % (4 : ℤ) =
            (((3 * n0 + 1 * n2 + 2 * n3) % 4 : ℕ) : ℤ) := by
          have heq : ((3 : ℤ) * m 0 + m 2 + (2 : ℤ) * m 3) = ((3 : ℤ) * (n0 : ℤ) +
              (1 : ℤ) * (n2 : ℤ) + (2 : ℤ) * (n3 : ℤ)) + (4 : ℤ) * ((585 : ℤ) * qd0 +
              (450 : ℤ) * qd1 + (495 : ℤ) * qd2 + (900 : ℤ) * qd3) := by rw [hm0', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_1 : ((54 : ℤ) * m 0 + (28 : ℤ) * m 1 + (179 : ℤ) * m 2) % (180 : ℤ) =
            (((54 * n0 + 28 * n1 + 179 * n2) % 180 : ℕ) : ℤ) := by
          have heq : ((54 : ℤ) * m 0 + (28 : ℤ) * m 1 + (179 : ℤ) * m 2) =
              ((54 : ℤ) * (n0 : ℤ) + (28 : ℤ) * (n1 : ℤ) + (179 : ℤ) * (n2 : ℤ)) +
              (180 : ℤ) * ((54 : ℤ) * qd0 + (28 : ℤ) * qd1 + (179 : ℤ) * qd2) := by
                rw [hm0', hm1', hm2']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0, hml_1]
        exact (htonat2 _ _ _).symm
      rw [← hce]; exact hpred_31
    have hpf_2 : Nat.testBit 0x3ef6b7dfdbfadbcf6d7bf3f (((75 * n0 + 64 * n1 + 82 * n2 +
        18 * n3) % 90)) = true := by
      have hce : ((((75 : ℤ) * m 0 + (64 : ℤ) * m 1 + (82 : ℤ) * m 2 +
          (18 : ℤ) * m 3) % (90 : ℤ)).toNat) = ((75 * n0 + 64 * n1 + 82 * n2 + 18 * n3) % 90) := by
        have hml_0 : ((75 : ℤ) * m 0 + (64 : ℤ) * m 1 + (82 : ℤ) * m 2 +
            (18 : ℤ) * m 3) % (90 : ℤ) = (((75 * n0 + 64 * n1 + 82 * n2 +
            18 * n3) % 90 : ℕ) : ℤ) := by
          have heq : ((75 : ℤ) * m 0 + (64 : ℤ) * m 1 + (82 : ℤ) * m 2 + (18 : ℤ) * m 3) =
              ((75 : ℤ) * (n0 : ℤ) + (64 : ℤ) * (n1 : ℤ) + (82 : ℤ) * (n2 : ℤ) +
              (18 : ℤ) * (n3 : ℤ)) + (90 : ℤ) * ((330 : ℤ) * qd0 + (308 : ℤ) * qd1 +
              (344 : ℤ) * qd2 + (360 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0]
        exact Int.toNat_natCast _
      rw [← hce]; exact hpred_32
    have hpf_3 : Nat.testBit 0xfff7fdfbf7bdfff (((57 * n0 + 2 * n1 + 25 * n2 + 10 * n3) % 60)) =
        true := by
      have hce : ((((57 : ℤ) * m 0 + (2 : ℤ) * m 1 + (25 : ℤ) * m 2 +
          (10 : ℤ) * m 3) % (60 : ℤ)).toNat) = ((57 * n0 + 2 * n1 + 25 * n2 + 10 * n3) % 60) := by
        have hml_0 : ((57 : ℤ) * m 0 + (2 : ℤ) * m 1 + (25 : ℤ) * m 2 +
            (10 : ℤ) * m 3) % (60 : ℤ) = (((57 * n0 + 2 * n1 + 25 * n2 + 10 * n3) % 60 : ℕ) : ℤ) :=
            by
          have heq : ((57 : ℤ) * m 0 + (2 : ℤ) * m 1 + (25 : ℤ) * m 2 + (10 : ℤ) * m 3) =
              ((57 : ℤ) * (n0 : ℤ) + (2 : ℤ) * (n1 : ℤ) + (25 : ℤ) * (n2 : ℤ) +
              (10 : ℤ) * (n3 : ℤ)) + (60 : ℤ) * ((321 : ℤ) * qd0 + (156 : ℤ) * qd1 +
              (225 : ℤ) * qd2 + (300 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0]
        exact Int.toNat_natCast _
      rw [← hce]; exact hpred_33
    have hpf_4 : Nat.testBit 0x1f7dffeff7ff (((1 * n0 + 2 * n1) % 3) * 15 + ((11 * n0 + 11 * n1 +
        2 * n2 + 1 * n3) % 15)) = true := by
      have hce : ((((m 0 + (2 : ℤ) * m 1) % (3 : ℤ)) * (15 : ℤ) + (((11 : ℤ) * m 0 +
          (11 : ℤ) * m 1 + (2 : ℤ) * m 2 + m 3) % (15 : ℤ))).toNat) =
          ((1 * n0 + 2 * n1) % 3) * 15 + ((11 * n0 + 11 * n1 + 2 * n2 + 1 * n3) % 15) := by
        have hml_0 : (m 0 + (2 : ℤ) * m 1) % (3 : ℤ) = (((1 * n0 + 2 * n1) % 3 : ℕ) : ℤ) := by
          have heq : (m 0 + (2 : ℤ) * m 1) = ((1 : ℤ) * (n0 : ℤ) + (2 : ℤ) * (n1 : ℤ)) +
              (3 : ℤ) * ((60 : ℤ) * qd0 + (120 : ℤ) * qd1) := by rw [hm0', hm1']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_1 : ((11 : ℤ) * m 0 + (11 : ℤ) * m 1 + (2 : ℤ) * m 2 + m 3) % (15 : ℤ) =
            (((11 * n0 + 11 * n1 + 2 * n2 + 1 * n3) % 15 : ℕ) : ℤ) := by
          have heq : ((11 : ℤ) * m 0 + (11 : ℤ) * m 1 + (2 : ℤ) * m 2 + m 3) =
              ((11 : ℤ) * (n0 : ℤ) + (11 : ℤ) * (n1 : ℤ) + (2 : ℤ) * (n2 : ℤ) +
              (1 : ℤ) * (n3 : ℤ)) + (15 : ℤ) * ((192 : ℤ) * qd0 + (192 : ℤ) * qd1 +
              (84 : ℤ) * qd2 + (120 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0, hml_1]
        exact (htonat2 _ _ _).symm
      rw [← hce]; exact hpred_34
    have hpf_5 : Nat.testBit 0xf7ffdfffdfffffbffffbb77f9effbefffeffdfdffffff (((84 * n0 + 61 * n1 +
        13 * n2 + 1 * n3) % 180)) = true := by
      have hce : ((((84 : ℤ) * m 0 + (61 : ℤ) * m 1 + (13 : ℤ) * m 2 + m 3) % (180 : ℤ)).toNat) =
          ((84 * n0 + 61 * n1 + 13 * n2 + 1 * n3) % 180) := by
        have hml_0 : ((84 : ℤ) * m 0 + (61 : ℤ) * m 1 + (13 : ℤ) * m 2 + m 3) % (180 : ℤ) =
            (((84 * n0 + 61 * n1 + 13 * n2 + 1 * n3) % 180 : ℕ) : ℤ) := by
          have heq : ((84 : ℤ) * m 0 + (61 : ℤ) * m 1 + (13 : ℤ) * m 2 + m 3) =
              ((84 : ℤ) * (n0 : ℤ) + (61 : ℤ) * (n1 : ℤ) + (13 : ℤ) * (n2 : ℤ) +
              (1 : ℤ) * (n3 : ℤ)) + (180 : ℤ) * ((89 : ℤ) * qd0 + (66 : ℤ) * qd1 + (18 : ℤ) * qd2 +
              (10 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0]
        exact Int.toNat_natCast _
      rw [← hce]; exact hpred_35
    have hpf_6 : Nat.testBit 0xfeffbff3fefbefffffff (((1 * n0 + 2 * n2 + 3 * n3) % 4) * 20 +
        ((19 * n1 + 2 * n2 + 15 * n3) % 20)) = true := by
      have hce : ((((m 0 + (2 : ℤ) * m 2 + (3 : ℤ) * m 3) % (4 : ℤ)) * (20 : ℤ) +
          (((19 : ℤ) * m 1 + (2 : ℤ) * m 2 + (15 : ℤ) * m 3) % (20 : ℤ))).toNat) =
          ((1 * n0 + 2 * n2 + 3 * n3) % 4) * 20 + ((19 * n1 + 2 * n2 + 15 * n3) % 20) := by
        have hml_0 : (m 0 + (2 : ℤ) * m 2 + (3 : ℤ) * m 3) % (4 : ℤ) =
            (((1 * n0 + 2 * n2 + 3 * n3) % 4 : ℕ) : ℤ) := by
          have heq : (m 0 + (2 : ℤ) * m 2 + (3 : ℤ) * m 3) = ((1 : ℤ) * (n0 : ℤ) +
              (2 : ℤ) * (n2 : ℤ) + (3 : ℤ) * (n3 : ℤ)) + (4 : ℤ) * ((720 : ℤ) * qd0 +
              (675 : ℤ) * qd1 + (765 : ℤ) * qd2 + (1350 : ℤ) * qd3) := by
                rw [hm0', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_1 : ((19 : ℤ) * m 1 + (2 : ℤ) * m 2 + (15 : ℤ) * m 3) % (20 : ℤ) =
            (((19 * n1 + 2 * n2 + 15 * n3) % 20 : ℕ) : ℤ) := by
          have heq : ((19 : ℤ) * m 1 + (2 : ℤ) * m 2 + (15 : ℤ) * m 3) =
              ((19 : ℤ) * (n1 : ℤ) + (2 : ℤ) * (n2 : ℤ) + (15 : ℤ) * (n3 : ℤ)) +
              (20 : ℤ) * ((675 : ℤ) * qd0 + (846 : ℤ) * qd1 + (693 : ℤ) * qd2 +
              (1350 : ℤ) * qd3) := by rw [hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0, hml_1]
        exact (htonat2 _ _ _).symm
      rw [← hce]; exact hpred_36
    have hpf_7 : Nat.testBit 0xfd7fffffbfffbfffff7feffefffeefffffff7fbffff7b (((129 * n0 +
        166 * n1 + 87 * n2 + 120 * n3) % 180)) = true := by
      have hce : ((((129 : ℤ) * m 0 + (166 : ℤ) * m 1 + (87 : ℤ) * m 2 +
          (120 : ℤ) * m 3) % (180 : ℤ)).toNat) = ((129 * n0 + 166 * n1 + 87 * n2 +
          120 * n3) % 180) := by
        have hml_0 : ((129 : ℤ) * m 0 + (166 : ℤ) * m 1 + (87 : ℤ) * m 2 +
            (120 : ℤ) * m 3) % (180 : ℤ) = (((129 * n0 + 166 * n1 + 87 * n2 +
            120 * n3) % 180 : ℕ) : ℤ) := by
          have heq : ((129 : ℤ) * m 0 + (166 : ℤ) * m 1 + (87 : ℤ) * m 2 + (120 : ℤ) * m 3) =
              ((129 : ℤ) * (n0 : ℤ) + (166 : ℤ) * (n1 : ℤ) + (87 : ℤ) * (n2 : ℤ) +
              (120 : ℤ) * (n3 : ℤ)) + (180 : ℤ) * ((729 : ℤ) * qd0 + (766 : ℤ) * qd1 +
              (687 : ℤ) * qd2 + (1200 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0]
        exact Int.toNat_natCast _
      rw [← hce]; exact hpred_37
    have hpf_8 : Nat.testBit 0xffffffddffffffbfffffff3fffffff (((1 * n1 + 1 * n2) % 2) * 60 +
        ((44 * n0 + 23 * n1 + 50 * n2 + 1 * n3) % 60)) = true := by
      have hce : ((((m 1 + m 2) % (2 : ℤ)) * (60 : ℤ) + (((44 : ℤ) * m 0 + (23 : ℤ) * m 1 +
          (50 : ℤ) * m 2 + m 3) % (60 : ℤ))).toNat) = ((1 * n1 + 1 * n2) % 2) * 60 + ((44 * n0 +
          23 * n1 + 50 * n2 + 1 * n3) % 60) := by
        have hml_0 : (m 1 + m 2) % (2 : ℤ) = (((1 * n1 + 1 * n2) % 2 : ℕ) : ℤ) := by
          have heq : (m 1 + m 2) = ((1 : ℤ) * (n1 : ℤ) + (1 : ℤ) * (n2 : ℤ)) +
              (2 : ℤ) * ((90 : ℤ) * qd1 + (90 : ℤ) * qd2) := by rw [hm1', hm2']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_1 : ((44 : ℤ) * m 0 + (23 : ℤ) * m 1 + (50 : ℤ) * m 2 + m 3) % (60 : ℤ) =
            (((44 * n0 + 23 * n1 + 50 * n2 + 1 * n3) % 60 : ℕ) : ℤ) := by
          have heq : ((44 : ℤ) * m 0 + (23 : ℤ) * m 1 + (50 : ℤ) * m 2 + m 3) =
              ((44 : ℤ) * (n0 : ℤ) + (23 : ℤ) * (n1 : ℤ) + (50 : ℤ) * (n2 : ℤ) +
              (1 : ℤ) * (n3 : ℤ)) + (60 : ℤ) * ((147 : ℤ) * qd0 + (84 : ℤ) * qd1 +
              (165 : ℤ) * qd2 + (30 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0, hml_1]
        exact (htonat2 _ _ _).symm
      rw [← hce]; exact hpred_38
    have hpf_9 : Nat.testBit 0xeffffffffffffff (((48 * n0 + 23 * n1 + 13 * n2 + 1 * n3) % 60)) =
        true := by
      have hce : ((((48 : ℤ) * m 0 + (23 : ℤ) * m 1 + (13 : ℤ) * m 2 + m 3) % (60 : ℤ)).toNat) =
          ((48 * n0 + 23 * n1 + 13 * n2 + 1 * n3) % 60) := by
        have hml_0 : ((48 : ℤ) * m 0 + (23 : ℤ) * m 1 + (13 : ℤ) * m 2 + m 3) % (60 : ℤ) =
            (((48 * n0 + 23 * n1 + 13 * n2 + 1 * n3) % 60 : ℕ) : ℤ) := by
          have heq : ((48 : ℤ) * m 0 + (23 : ℤ) * m 1 + (13 : ℤ) * m 2 + m 3) =
              ((48 : ℤ) * (n0 : ℤ) + (23 : ℤ) * (n1 : ℤ) + (13 : ℤ) * (n2 : ℤ) +
              (1 : ℤ) * (n3 : ℤ)) + (60 : ℤ) * ((159 : ℤ) * qd0 + (84 : ℤ) * qd1 + (54 : ℤ) * qd2 +
              (30 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0]
        exact Int.toNat_natCast _
      rw [← hce]; exact hpred_39
    simp only [hpf_0, hpf_1, hpf_2, hpf_3, hpf_4, hpf_5, hpf_6, hpf_7, hpf_8, hpf_9, Bool.and_self]
  exact ⟨hs_12, hs_13, hs_14, hs_15, hs_16, hs_17⟩

end SingmastersConjecture
