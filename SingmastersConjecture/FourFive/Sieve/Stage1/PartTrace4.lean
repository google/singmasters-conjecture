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
public import SingmastersConjecture.FourFive.Sieve.Stage1.Trace4Pre
public import SingmastersConjecture.FourFive.Sieve.Stage1.Trace4_0
public import SingmastersConjecture.FourFive.Sieve.Stage1.Trace4_1
public import SingmastersConjecture.FourFive.Sieve.Stage1.Trace4_2
public import SingmastersConjecture.FourFive.Sieve.Stage1.Trace4_3
public import SingmastersConjecture.FourFive.Sieve.Stage1.Trace4_4
public import SingmastersConjecture.FourFive.Sieve.Stage1.Trace4_5
public import SingmastersConjecture.FourFive.Sieve.Stage1.Trace4_6

/-!
# Mordell–Weil Sieve Stage 1 PartTrace4 (Pillar 6)

Proves `sieve45_stage1_part_trace_4` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option linter.style.longLine false in
set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`PartTrace4`). -/
theorem sieve45_stage1_part_trace_4 (m : Fin 4 → ℤ)
    (hcos : (fun i => (m i : ZMod 2)) = ![1, 1, 1, 1])
    (hfilts : ((∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (2 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (2 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (2 : ℤ) + qd1 * (2 : ℤ) + qd2 * (0 : ℤ) + qd3 * (6 : ℤ) →
    (Nat.testBit 0x5368f6 ((((1 * n0 + 1 * n1) % 2) * 2 + ((1 * n0 + 1 * n2) % 2)) * 6 + ((2 * n0 +
      5 * n1 + 1 * n3) % 6))) = true)) ∧ (((∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (2 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (2 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (2 : ℤ) + qd1 * (8 : ℤ) + qd2 * (12 : ℤ) + qd3 * (18 : ℤ) →
    (Nat.testBit 0x8a20848900c1824502 ((((1 * n0 + 1 * n1) % 2) * 2 + ((1 * n0 +
      1 * n2) % 2)) * 18 + ((17 * n0 + 14 * n1 + 12 * n2 + 1 * n3) % 18))) =
      true)) ∧ (((∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (2 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (4 : ℤ) + qd1 * (4 : ℤ) + qd2 * (6 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (8 : ℤ) + qd1 * (14 : ℤ) + qd2 * (0 : ℤ) + qd3 * (18 : ℤ) →
    (Nat.testBit 0x6 (((1 * n0 + 1 * n1 + 2 * n2 + 1 * n3) % 3))) =
      true)) ∧ (((∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (2 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (10 : ℤ) + qd1 * (4 : ℤ) + qd2 * (18 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (8 : ℤ) + qd1 * (14 : ℤ) + qd2 * (0 : ℤ) + qd3 * (18 : ℤ) →
    (Nat.testBit 0x132 (((1 * n0 + 4 * n1 + 8 * n2 + 1 * n3) % 9))) =
      true)) ∧ (((∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (6 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (10 : ℤ) + qd1 * (12 : ℤ) + qd2 * (18 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (8 : ℤ) + qd1 * (6 : ℤ) + qd2 * (0 : ℤ) + qd3 * (18 : ℤ) →
    (Nat.testBit 0x790fb6d5f (((1 * n0 + 1 * n2) % 2) * 18 + ((2 * n0 + 14 * n1 + 15 * n2 +
      1 * n3) % 18)) && Nat.testBit 0x3e (((3 * n0 + 2 * n1 + 4 * n2 + 4 * n3) % 6))) =
      true)) ∧ (((∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (18 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (10 : ℤ) + qd1 * (0 : ℤ) + qd2 * (18 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (8 : ℤ) + qd1 * (0 : ℤ) + qd2 * (0 : ℤ) + qd3 * (18 : ℤ) →
    (Nat.testBit 0x12f34 (((9 * n0 + 2 * n1 + 10 * n2 + 10 * n3) % 18))) =
      true)) ∧ (((∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (6 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (18 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (12 : ℤ) + qd1 * (0 : ℤ) + qd2 * (18 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (6 : ℤ) + qd1 * (0 : ℤ) + qd2 * (0 : ℤ) + qd3 * (18 : ℤ) →
    (Nat.testBit 0x37 (((2 * n0 + 1 * n1 + 1 * n2 + 4 * n3) % 6))) =
      true)) ∧ (((∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (6 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (18 : ℤ) + qd1 * (36 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (12 : ℤ) + qd1 * (0 : ℤ) + qd2 * (18 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (6 : ℤ) + qd1 * (0 : ℤ) + qd2 * (0 : ℤ) + qd3 * (18 : ℤ) →
    (Nat.testBit 0x1800000300430018400100001001060a2d00 ((((1 * n1 + 1 * n2) % 2) * 2 + ((1 * n1 +
      1 * n3) % 2)) * 36 + ((17 * n0 + 5 * n1 + 12 * n2 + 28 *
      n3) % 36)) && Nat.testBit 0xf5e (((9 * n0 + 3 * n1 + 8 * n2 + 10 * n3) % 12))) =
      true)) ∧ (((∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (6 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (18 : ℤ) + qd1 * (36 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (30 : ℤ) + qd1 * (0 : ℤ) + qd2 * (36 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (6 : ℤ) + qd1 * (0 : ℤ) + qd2 * (0 : ℤ) + qd3 * (18 : ℤ) →
    (Nat.testBit 0x70882994285f9c529 (((1 * n0 + 1 * n3) % 2) * 36 + ((29 * n0 + 14 * n1 +
      15 * n2 + 28 * n3) % 36)) && Nat.testBit 0x9f2 (((8 * n0 + 7 * n1 + 1 * n2 +
      4 * n3) % 12))) = true)) ∧ (((∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (6 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (18 : ℤ) + qd1 * (36 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (30 : ℤ) + qd1 * (0 : ℤ) + qd2 * (36 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (6 : ℤ) + qd1 * (0 : ℤ) + qd2 * (0 : ℤ) + qd3 * (36 : ℤ) →
    (Nat.testBit 0x80801c114404c18710b82008c810c0107 (((3 * n0 + 2 * n1 + 1 * n2) % 4) * 36 +
      ((2 * n0 + 14 * n1 + 33 * n2 + 1 * n3) % 36))) = true)) ∧ (((∀ n0 n1 n2 n3 : ℕ,
      ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (6 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (18 : ℤ) + qd1 * (36 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (30 : ℤ) + qd1 * (0 : ℤ) + qd2 * (36 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (6 : ℤ) + qd1 * (36 : ℤ) + qd2 * (36 : ℤ) + qd3 * (72 : ℤ) →
    (Nat.testBit 0xceffff (((7 * n0 + 23 * n1 + 15 * n2 + 1 * n3) % 24))) =
      true)) ∧ (((∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (12 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (36 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (24 : ℤ) + qd1 * (0 : ℤ) + qd2 * (36 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (12 : ℤ) + qd1 * (36 : ℤ) + qd2 * (36 : ℤ) + qd3 * (72 : ℤ) →
    (Nat.testBit 0x7fcb1afbffbf ((((1 * n1) % 2) * 2 + ((1 * n0 + 1 * n3) % 2)) * 12 + ((5 * n0 +
      1 * n1 + 11 * n2 + 10 * n3) % 12)) && Nat.testBit 0xdffe (((1 * n0 + 1 * n2) % 4) * 4 +
      ((2 * n0 + 1 * n1 + 2 * n3) % 4)) && Nat.testBit 0xfbfff3 (((1 * n1) % 2) * 12 + ((4 * n0 +
      9 * n1 + 7 * n2 + 1 * n3) % 12)) && Nat.testBit 0xeffb7f (((1 * n1 + 1 * n2) % 2) * 12 +
      ((6 * n0 + 7 * n1 + 11 * n2 + 1 * n3) % 12))) = true)) ∧ (((∀ n0 n1 n2 n3 : ℕ,
      ∀ qd0 qd1 qd2 qd3 : ℤ,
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
      7 * n1 + 33 * n2 + 1 * n3) % 36))) = true)) ∧ (((∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (36 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (36 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (36 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (180 : ℤ) + qd1 * (324 : ℤ) + qd2 * (180 : ℤ) + qd3 * (360 : ℤ) →
    (Nat.testBit
      0x80001040000000000041000020000000000000000000002000010000000000100000800000000000000000000010020000002002800000080100000000000100000000000000400000000100004000000000000000 ((((1 * n1 + 1 * n2) % 2) * 2 + ((1 * n0 + 1 * n1 + 1 * n2 + 1 * n3) % 2)) * 180 + ((125 * n0 + 41 * n1 + 120 * n2 + 136 * n3) % 180))) = true)) ∧ (((∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (36 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (36 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (36 : ℤ) + qd1 * (144 : ℤ) + qd2 * (180 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (0 : ℤ) + qd1 * (324 : ℤ) + qd2 * (180 : ℤ) + qd3 * (360 : ℤ) →
    (Nat.testBit
      0x20200000800080000000020c000000202000200200e0800100030010022000048400012000c000010018001000420080c10200002a8000c001600002800008100020484205100a001800080020000a8000000400030800011008 ((((1 * n1) % 2) * 2 + ((1 * n0 + 1 * n1 + 1 * n3) % 2)) * 180 + ((119 * n0 + 169 * n1 + 41 * n2 + 178 * n3) % 180))) = true)) ∧ (((∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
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
      true)) ∧ (((∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (36 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (180 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (36 : ℤ) + qd1 * (0 : ℤ) + qd2 * (180 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (720 : ℤ) + qd1 * (900 : ℤ) + qd2 * (900 : ℤ) + qd3 * (1800 : ℤ) →
    (Nat.testBit
      0x1001600200005008000a20003080004400000000a0402000008000001000001000000001000000004026000200000000200020000404041000800000000000080000804100000010000004014008000000006010008040a00000000000002180000000024004000000c001100001099040042400001108000081200000002000080200100804000020000400000000000000008600024000002044080020000004000000000150000000100000004080020840000010404000000000002804001004000081000400011000001000000000009020000240800026840041125 (((1 * n1) % 2) * 900 + ((450 * n0 + 775 * n1 + 865 * n2 + 18 * n3) % 900))) = true)) ∧ (((∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (180 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (180 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (180 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (900 : ℤ) + qd1 * (900 : ℤ) + qd2 * (900 : ℤ) + qd3 * (1800 : ℤ) →
    (Nat.testBit 0x740a4080241855c (((57 * n0 + 15 * n1 + 56 * n2 +
      58 * n3) % 60)) && Nat.testBit
      0x59ffe53fbb9e5e32ede0a6edf577fbee15d4ffb33cbe269aadeeef6ef35f9366adf7f6eef6e4fcfb0eeab7eaed8e86d9bfe7e0563b6c75def9b9faff9fffb2fbd97ce7f7ee3efb7df4b9b3ffe0e87dcaeaaffaf3ecc65defbfd5 (((3 * n0 + 1 * n2 + 2 * n3) % 4) * 180 + ((54 * n0 + 28 * n1 + 179 * n2) % 180)) && Nat.testBit 0x3ef6b7dfdbfadbcf6d7bf3f (((75 * n0 + 64 * n1 + 82 * n2 + 18 * n3) % 90)) && Nat.testBit 0xfff7fdfbf7bdfff (((57 * n0 + 2 * n1 + 25 * n2 + 10 * n3) % 60)) && Nat.testBit 0x1f7dffeff7ff (((1 * n0 + 2 * n1) % 3) * 15 + ((11 * n0 + 11 * n1 + 2 * n2 + 1 * n3) % 15)) && Nat.testBit 0xf7ffdfffdfffffbffffbb77f9effbefffeffdfdffffff (((84 * n0 + 61 * n1 + 13 * n2 + 1 * n3) % 180)) && Nat.testBit 0xfeffbff3fefbefffffff (((1 * n0 + 2 * n2 + 3 * n3) % 4) * 20 + ((19 * n1 + 2 * n2 + 15 * n3) % 20)) && Nat.testBit 0xfd7fffffbfffbfffff7feffefffeefffffff7fbffff7b (((129 * n0 + 166 * n1 + 87 * n2 + 120 * n3) % 180)) && Nat.testBit 0xffffffddffffffbfffffff3fffffff (((1 * n1 + 1 * n2) % 2) * 60 + ((44 * n0 + 23 * n1 + 50 * n2 + 1 * n3) % 60)) && Nat.testBit 0xeffffffffffffff (((48 * n0 + 23 * n1 + 13 * n2 + 1 * n3) % 60))) = true)) ∧ (((∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (180 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (180 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (180 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (8100 : ℤ) + qd1 * (9900 : ℤ) + qd2 * (8100 : ℤ) + qd3 * (12600 : ℤ) →
    (Nat.testBit 0x400121800401285110604a800ec (((1 * n0 + 1 * n2) % 4) * 28 + ((20 * n0 + 5 * n1 +
      6 * n2 + 26 * n3) % 28))) = true)) ∧ (((∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (180 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (180 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (720 : ℤ) + qd1 * (540 : ℤ) + qd2 * (1260 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (2700 : ℤ) + qd1 * (9000 : ℤ) + qd2 * (6300 : ℤ) + qd3 * (12600 : ℤ) →
    (Nat.testBit
      0xe464012baa34ae0a8d5a014283040383914f54800813a39156f9f101701502e4c0ba0994286f7d17427350d642003aa008120ca4bc720a6a0874602c45b361380fd0b6a296a02610b2138985b606f5e817843a9901a00014a9020c72be831881bc070055c20a8f98c7a246090204a293194761594919033010942247a044008501c212dbfc5138b8362b241c583891203c2254096068aee18e53922644a (((129 * n0 + 1246 * n1 + 627 * n2 + 660 * n3) % 1260)) && Nat.testBit 0xf0423ac019c088108386e413700f6a194ce1d870806a0934bb295b83a7d2ca81298851265302c26bc105e8742925203381cb8f111c001ccc05c25d2328ef09f202ab2555085dd4132952400b42159079181a9844523a04785f1454102001a27ea298d709232e77191f (((1 * n1 + 1 * n2) % 2) * 420 + ((164 * n0 + 23 * n1 + 230 * n2 + 1 * n3) % 420))) = true)) ∧ (((∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (180 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (900 : ℤ) + qd1 * (1260 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (900 : ℤ) + qd1 * (0 : ℤ) + qd2 * (1260 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (9900 : ℤ) + qd1 * (6300 : ℤ) + qd2 * (6300 : ℤ) + qd3 * (12600 : ℤ) →
    (Nat.testBit
      0xb4c51188928621401c784441a0420ec200600702a0026111d49201462884c48001012808250d200140729840843282842c800651870601c78810220ca40ad4310320032412100c140821028a1400b0000508945100010700000c3a081811b4820c0d4ac3c220d08880314004050478008220c0220011004610a0308b12002060a3ccb6012550004884680400c2806e494830cc0386004480066a33146566a90013c1131420900312d811c408c1100404510f60084021811110a005070e (((1 * n2) % 6) * 252 + ((164 * n0 + 55 * n1 + 25 * n2 + 249 * n3) % 252)) && Nat.testBit 0x7b9e22fedfe57fd6d3aedfedf3bb06b7ff4dbe25390997fb7a8fd2dbbcfd717cbd6a7aa7ff363b7 (((4 * n0 + 175 * n1 + 187 * n2 + 1 * n3) % 315)) && Nat.testBit 0x7ade3f5c64efcf (((1 * n0 + 1 * n3) % 2) * 28 + ((7 * n1 + 1 * n2 + 26 * n3) % 28)) && Nat.testBit 0xff75ff7 (((2 * n0 + 18 * n1 + 14 * n2 + 1 * n3) % 28)) && Nat.testBit 0x1fffff (((5 * n1 + 18 * n3) % 21))) = true)) ∧ (((∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (1260 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (1260 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (1260 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (6300 : ℤ) + qd1 * (6300 : ℤ) + qd2 * (6300 : ℤ) + qd3 * (12600 : ℤ) →
    (Nat.testBit 0x1cb10260050b0180180424a0208080cd882418211a1080481522542551300124030a9000222200a
      (((1 * n0 + 2 * n1) % 3) * 105 + ((11 * n0 + 101 * n1 + 17 * n2 +
      1 * n3) % 105)) && Nat.testBit
      0x2c1002b0494104d121989a3200a082e0f4a00193a210d060100050be05609091c208021a00699046a10185b64074b191600eb4745238410a8003482222113 (((1 * n1 + 1 * n2) % 2) * 252 + ((199 * n0 + 223 * n1 + 141 * n2 + 1 * n3) % 252)) && Nat.testBit 0x94508817254bc568740e80110403d99654246e5088006aa54952bccbcc880121007180040897a0b449018004f002a4ce080524a490b8b016f481f9ce9d09a8e51520d013464015220e406886d1000080536822caaaca9806649108c0151e68728f3e95e9013de190810c809447aa800048c042a052674295031c0002c05e1402267b068e4208b701ae899ae4154d2164441841ee09c2b4463c961b21c76b08608a244b6a5a9e00890936e24e4b41821b20241d66cda827e1bdcf663aa8402589c68b93a987a1ea3594048f38228ca12e4a144c00544343d5420c0614adc6df783a152d140034418b748112410000f120da3220c60d14110ae16f2cf44504043e157149554016c80c46982aa29290244424aa77b04214128c697c802a8b80ef6780f5022524878c1813a022480b4aa8286b20ce360cd2482d03d71e (((1 * n0) % 2) * 1260 + ((1095 * n0 + 454 * n1 + 110 * n2 + 1 * n3) % 1260)) && Nat.testBit 0x317e8f0047994e883ae0ed2568e174a89063d572e5b6c40c43fc6a07295069 (((147 * n0 + 44 * n1 + 226 * n2 + 14 * n3) % 252)) && Nat.testBit 0x35418d5e51e (((1 * n0 + 2 * n1 + 28 * n2 + 15 * n3) % 42)) && Nat.testBit 0x38b77f2d7271d35fec4d7fcb2eaf57ff01f4dc7faf6f4db5a160f2ca6eee39a989aa5ea7169dadabbffbf4768fded2da492baa21b5cf52b6d338fe771edde06bb49c286ad5d113ef3186a5a67f67ee (((265 * n0 + 134 * n1 + 267 * n2 + 1 * n3) % 630)) && Nat.testBit 0xf72af7acfffeefc7bf733 (((1 * n2) % 2) * 42 + ((22 * n0 + 4 * n1 + 34 * n2 + 1 * n3) % 42)) && Nat.testBit 0xfffffffffefffffff7ffffffffffeefffffffffffdf7dffff7ffffffdfffeff (((95 * n0 + 105 * n1 + 35 * n2 + 250 * n3) % 252)) && Nat.testBit 0x1fdfffbeffffffff7ffffffffff (((88 * n0 + 91 * n1 + 72 * n2 + 1 * n3) % 105)) && Nat.testBit 0x3ffffeffffffffffffffffffffffffff (((41 * n0 + 23 * n1 + 17 * n2 + 119 * n3) % 126)) && Nat.testBit 0x3ffffffffff (((5 * n0 + 30 * n1 + 38 * n2 + 1 * n3) % 42)) && Nat.testBit 0x3ffffffffff (((40 * n0 + 3 * n1 + 36 * n2 + 7 * n3) % 42))) = true)) ∧ (((∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (1260 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (1260 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (1260 : ℤ) + qd1 * (1260 : ℤ) + qd2 * (2520 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (0 : ℤ) + qd3 * (12600 : ℤ) →
    (Nat.testBit
      0x20000040020000000004000400000080001210000480010000000040004000000000800400800000000010000000808000800803020000000000000000000000820000000000000000000800808000020002000000000040008000020000088000c001000000800000100000480020080c10000002200000000600002000008000020004201000000080008000000028000000400010800011000005100a00100000002000080000000000020000001008 ((((1 * n1) % 2) * 2 + ((1 * n0 + 1 * n3) % 2)) * 360 + ((299 * n0 + 79 * n1 + 41 * n2 + 358 * n3) % 360)) && Nat.testBit 0xe735ed67e759b7 (((2 * n0 + 18 * n1 + 14 * n2 + 1 * n3) % 56)) && Nat.testBit 0xfffffffffefffffff7ffffffffffeefffffffffffdf7dffff7ffffffdfffeff (((95 * n0 + 105 * n1 + 35 * n2 + 250 * n3) % 252))) = true)) ∧ (((∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2520 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (1260 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (0 : ℤ) + qd1 * (1260 : ℤ) + qd2 * (2520 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (0 : ℤ) + qd3 * (12600 : ℤ) →
    (Nat.testBit
      0x2014d200900ab0a2018904423005470a1883c78130404a78202043202510a88000020010800400c02500870000b0068400889ac023808200c00b2004a1014108090104100a82400c110b01820010925042200c852710a190100040000340594081384020010280014a722f1000048400420000024c00d124060013c00292080000121000404019c006e0021404218050024044110004082101a21a440000000480822a882040011204000054090142108246a00070044000000200142200010300028149950a540c0000000150100019e818290002d406882623804534058100200710030a100842404c861c80140005811090500402a0004100d26101010a1020000aa15240a830022200004018400102056825000000000000803302014808242e2804a52018738602682144481000d180050881801200140000a08600200424a0a060008091420000a41000b200019248da801c08c0c021a08402580c402038906a08a11140081282288002248140400540003d44204000408841e30381509000024010b240010010000d020c822000205140108004228f445040022144149510012480c06982a001200044024825410000000880960000a8100ef6180c4022000060400102022480b4a28002820ca3404d2402c0010001002088240962509a00890022c24e43008210002404424808266131cb6420a0000089028992208101e82480040e18000ca12c020048001043400100080614a542c9480210241400144080508102400000a1001a1020c408141102e12d0c600400041c0570401440048000429002a282902004202a33b04214120c603c80220b808406007102252483881803a000080000802843000c020840080103c71e (((1 * n0) % 2) * 2520 + ((1725 * n0 + 1714 * n1 + 1370 * n2 + 1 * n3) % 2520)) && Nat.testBit 0x87aec7968a5f (((1 * n1 + 1 * n2) % 2) * 24 + ((18 * n0 + 7 * n1 + 23 * n2 + 1 * n3) % 24)) && Nat.testBit 0xbdeab7b9affebaece6dcfcbfbf67ecd9f36ed992fbcf7d73f69bbb (((1 * n1 + 1 * n2) % 3) * 72 + ((71 * n0 + 40 * n1 + 70 * n2 + 54 * n3) % 72)) && Nat.testBit 0xfffffffffff7fffefff7 (((1 * n1 + 1 * n2) % 2) * 40 + ((26 * n0 + 33 * n1 + 33 * n2 + 1 * n3) % 40))) = true)) ∧ (((∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2520 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (2520 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (2520 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (0 : ℤ) + qd3 * (12600 : ℤ) →
    (Nat.testBit
      0x6a0a8f420800a0204091040b00a3000601d00490004a030e38405c000080067022042060b104040388805200741c000a824526404440c95092a04060104094c02090c0413a000a00480cc0420240460108e300240000400e10800d8005a061138420020100008088a5c000048058058222042094200232450005cc4130902000002100038101a8040500204784e14101020012216a210160923243609110001c8401420d0108ad08b0028b0105080954012150400b42059049080018041238040051104410000082680088c300000e61110e (((1 * n1 + 1 * n2) % 2) * 840 + ((164 * n0 + 233 * n1 + 440 * n2 + 1 * n3) % 840)) && Nat.testBit 0x8807308c445f95c7426afd73c6126a2693c7934da870079f5fb8874642f1347a11c0206c2c68486c (((7 * n0 + 5 * n1 + 2 * n3) % 8) * 40 + ((35 * n0 + 36 * n1 + 38 * n2 + 5 * n3) % 40)) && Nat.testBit 0xfffffe9f75f97f7fff6dfcfd7df5fbdffee2dfff9d7f77ffedffb57ffdef1dfbfffbff (((166 * n0 + 1 * n1 + 152 * n2 + 272 * n3) % 280))) = true)) ∧ (((∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2520 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (2520 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (0 : ℤ) + qd1 * (7560 : ℤ) + qd2 * (12600 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (0 : ℤ) + qd3 * (12600 : ℤ) →
    (Nat.testBit
      0x80010084080012080040806000000000510000000000004401b80c54000001002000840000000600484000202000100000081220010481801460000441000020200000010002040c000220090c000000003009100240000004c0211038000040006120188000200090860000202000000184400100504102010008902300000000080800040400800000001200200000000054602b00460000000000801000030000040200002018000007010002040004800282020080040040400404004006008480808080004 (((7 * n0 + 5 * n1 + 2 * n3) % 8) * 200 + ((115 * n0 + 156 * n1 + 198 * n2 + 5 * n3) % 200)) && Nat.testBit 0xc4150789216224087064008047439c043420002e34802da0780433226040042ea0014aa480011110c40a0229402c74812a242d95014d000 (((285 * n0 + 404 * n1 + 422 * n2 + 18 * n3) % 450))) = true)) ∧ (((∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2520 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (5040 : ℤ) + qd1 * (12600 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (2520 : ℤ) + qd1 * (0 : ℤ) + qd2 * (12600 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (0 : ℤ) + qd3 * (12600 : ℤ) →
    (Nat.testBit
      0x108020000000000400208040012a00080000080040000000000002000400000008000000000000211000000001000080008000000800000000200000000a002300020180008000020002000044000000065000000000810000010080000010040000000002004000000000000000000010800000404010000800000080000200000100600000000000000000080005000002000000000000000000080002420000a00040100400000000000000040000080300304000000080000020000000200000000000400020080002820124400040004000800040004000000000800000000000000000400000000000000000000000040000010000200001000000000000008005400a8000000000000000000000000000004000100000000008000800000000000004000000000000800002004404000200040000000049009280002000000040000000000800020048000042000002000881002000004000100004000000000284000200000000082000020500000000000080000100800004000000000000000c000010000000000000002040100404000000100000100000004000000400801000004000100080000010000002000000000cc0000040440000800000000000020080018000a0400000200000000000000022000000080000000091000000000000001000000040000000000400000000200200202081000402080040000000000802000000080000480100480200000000000020000018040201020000000000000000000000000058400000000000020000000008000420001000000000040010108080020000000010801000101000002400000000000080000000000010004000000004000808000000000010000000000000100200400000002020000000000000000000000000100000000000000000080000000000000000000600000004000000000000000000000200000008100040000500000400008000090410800000002100000100000000000020000000000000400000c00000000080000000020000000100400040000001000000000000000010004010000400000000000001001420000000210002080100018000000000000850010008a000000000400010040010004000000001000100000004000441000000028000041000000601008400000004000000000009000000000000004011000000000210002010028000400000600404001020002000800000010020000000000040000000c0000000080020001000008000000100000000100080000000400000000001000000000800000080000000000000000000000000002020000042000204100004800008000000000000080008000000020010021010000000000202101000020010010000000840102000000000800000000000000000020000000020000000000000010280400000000000000000000080200000a010002 (((1 * n1 + 1 * n2) % 2) * 4200 + ((1844 * n0 + 1493 * n1 + 2540 * n2 + 1 * n3) % 4200))) = true)) ∧ ((∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (12600 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (12600 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (12600 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (0 : ℤ) + qd3 * (12600 : ℤ) →
    (Nat.testBit
      0x4400008020022088848000000000200010404800801000144208001400000040030010000220801020000400200200000020c009800004800004028041100000c0014020400021000000104140414e00080221000000000800200000000080198010004020080008002020000002200000000084000000000000000000400850082028880010088000120100028000000024008400082000000020004220600100a000a2020050000081000081810a000000010280421000001001000040080084000409034011108000000020000000002462080000000000010041080a008020000024002000000502021040000400810180001029000c422881100004000011800000000400000900000000004000400000000010140041200000000000004010000000000000004020100024001400200804008040002200000040001081000000000014002040000000000000002a081028911000001000080000810004110100242001440001000080000240000022200500004048020100510008010000000820200808006000802002008002000040100041014010080240400014008880000204000020000021845000048090110000002000004000000001012281030a0000800000000000008200000000000010210000400000000003002004020d0000000000010280401000000001010040400020000040009000142800040400204002400000200010008000100000003020004422010000c02200120000001010000400004000000000000000000000000020820200000001000000000388c4000000020480000103211101000220000420068040000401000003e0402800342200080810100010200001404820a004119000008c4000020000408000002000200000102900540800012201010202000201402a400020100000a60000040000000000a80000000000000002008040000013000200000000080a00000800188802200e10015003800000000000000040002000001840200404002041003a00608000000910800400008100210008000018004000000420082044000100200041410088120040000004020084008020000400 (((3909 * n0 + 3766 * n1 + 5667 * n2 + 5700 * n3) % 6300)) && Nat.testBit 0x2c462e8a1f8c2170099001a078094201002020a100120112a308b4053b1cdc022b4aae8ee69 (((3 * n0 + 278 * n1 + 295 * n2 + 10 * n3) % 300))) = true))))))))))))))))))))))))))))) :
    ∃ v ∈ knownVectors45 ∪ sieve45Stage1Impostors, ∀ i : Fin 4, (12600 : ℤ) ∣ (m i - v i) :=
  by
  rcases hfilts with ⟨hfilt_0, hfilt_1, hfilt_2, hfilt_3, hfilt_4, hfilt_5, hfilt_6, hfilt_7,
      hfilt_8, hfilt_9, hfilt_10, hfilt_11, hfilt_12, hfilt_13, hfilt_14, hfilt_15, hfilt_16,
      hfilt_17, hfilt_18, hfilt_19, hfilt_20, hfilt_21, hfilt_22, hfilt_23, hfilt_24, hfilt_25,
      hfilt_26, hfilt_27⟩
  have h4 := hcos
  rcases sieve45_stage1_trace_4_pre m h4 hfilt_0 hfilt_1 hfilt_2 hfilt_3 hfilt_4 with ⟨r0, r1, r2,
      r3, hr0, hr1, hr2, hmem_p, q0, q1, q2, q3, hm0, hm1, hm2, hm3⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_p
  rcases hmem_p with hb_0 | hb_1 | hb_2 | hb_3 | hb_4 | hb_5 | hb_6 | hb_7 | hb_8 | hb_9 | hb_10
      | hb_11
      | hb_12
      | hb_13
      | hb_14
      | hb_15
      | hb_16
      | hb_17
      | hb_18
      | hb_19
      | hb_20
      | hb_21
      | hb_22
      | hb_23
      | hb_24
      | hb_25 | hb_26 | hb_27 | hb_28 | hb_29 | hb_30 | hb_31 | hb_32 | hb_33 | hb_34 | hb_35
  · exact sieve45_stage1_trace_4_5 m ⟨r0, r1, r2, r3, hr0, hr1, hr2, by
      rw [hb_0]; simp, q0, q1, q2, q3, hm0, hm1, hm2,
          hm3⟩ hfilt_5 hfilt_6 hfilt_7 hfilt_8 hfilt_9 hfilt_10 hfilt_11 hfilt_12 hfilt_13 hfilt_14
          hfilt_15 hfilt_16 hfilt_17 hfilt_18 hfilt_19 hfilt_20 hfilt_21 hfilt_22 hfilt_23 hfilt_24
          hfilt_25 hfilt_26 hfilt_27
  · exact sieve45_stage1_trace_4_1 m ⟨r0, r1, r2, r3, hr0, hr1, hr2, by
      rw [hb_1]; simp, q0, q1, q2, q3, hm0, hm1, hm2,
          hm3⟩ hfilt_5 hfilt_6 hfilt_7 hfilt_8 hfilt_9 hfilt_10 hfilt_11 hfilt_12 hfilt_13 hfilt_14
          hfilt_15 hfilt_16 hfilt_17 hfilt_18 hfilt_19 hfilt_20 hfilt_21 hfilt_22 hfilt_23 hfilt_24
          hfilt_25 hfilt_26 hfilt_27
  · exact sieve45_stage1_trace_4_5 m ⟨r0, r1, r2, r3, hr0, hr1, hr2, by
      rw [hb_2]; simp, q0, q1, q2, q3, hm0, hm1, hm2,
          hm3⟩ hfilt_5 hfilt_6 hfilt_7 hfilt_8 hfilt_9 hfilt_10 hfilt_11 hfilt_12 hfilt_13 hfilt_14
          hfilt_15 hfilt_16 hfilt_17 hfilt_18 hfilt_19 hfilt_20 hfilt_21 hfilt_22 hfilt_23 hfilt_24
          hfilt_25 hfilt_26 hfilt_27
  · exact sieve45_stage1_trace_4_3 m ⟨r0, r1, r2, r3, hr0, hr1, hr2, by
      rw [hb_3]; simp, q0, q1, q2, q3, hm0, hm1, hm2,
          hm3⟩ hfilt_5 hfilt_6 hfilt_7 hfilt_8 hfilt_9 hfilt_10 hfilt_11 hfilt_12 hfilt_13 hfilt_14
          hfilt_15 hfilt_16 hfilt_17 hfilt_18 hfilt_19 hfilt_20 hfilt_21 hfilt_22 hfilt_23 hfilt_24
          hfilt_25 hfilt_26 hfilt_27
  · exact sieve45_stage1_trace_4_5 m ⟨r0, r1, r2, r3, hr0, hr1, hr2, by
      rw [hb_4]; simp, q0, q1, q2, q3, hm0, hm1, hm2,
          hm3⟩ hfilt_5 hfilt_6 hfilt_7 hfilt_8 hfilt_9 hfilt_10 hfilt_11 hfilt_12 hfilt_13 hfilt_14
          hfilt_15 hfilt_16 hfilt_17 hfilt_18 hfilt_19 hfilt_20 hfilt_21 hfilt_22 hfilt_23 hfilt_24
          hfilt_25 hfilt_26 hfilt_27
  · exact sieve45_stage1_trace_4_5 m ⟨r0, r1, r2, r3, hr0, hr1, hr2, by
      rw [hb_5]; simp, q0, q1, q2, q3, hm0, hm1, hm2,
          hm3⟩ hfilt_5 hfilt_6 hfilt_7 hfilt_8 hfilt_9 hfilt_10 hfilt_11 hfilt_12 hfilt_13 hfilt_14
          hfilt_15 hfilt_16 hfilt_17 hfilt_18 hfilt_19 hfilt_20 hfilt_21 hfilt_22 hfilt_23 hfilt_24
          hfilt_25 hfilt_26 hfilt_27
  · exact sieve45_stage1_trace_4_2 m ⟨r0, r1, r2, r3, hr0, hr1, hr2, by
      rw [hb_6]; simp, q0, q1, q2, q3, hm0, hm1, hm2,
          hm3⟩ hfilt_5 hfilt_6 hfilt_7 hfilt_8 hfilt_9 hfilt_10 hfilt_11 hfilt_12 hfilt_13 hfilt_14
          hfilt_15 hfilt_16 hfilt_17 hfilt_18 hfilt_19 hfilt_20 hfilt_21 hfilt_22 hfilt_23 hfilt_24
          hfilt_25 hfilt_26 hfilt_27
  · exact sieve45_stage1_trace_4_5 m ⟨r0, r1, r2, r3, hr0, hr1, hr2, by
      rw [hb_7]; simp, q0, q1, q2, q3, hm0, hm1, hm2,
          hm3⟩ hfilt_5 hfilt_6 hfilt_7 hfilt_8 hfilt_9 hfilt_10 hfilt_11 hfilt_12 hfilt_13 hfilt_14
          hfilt_15 hfilt_16 hfilt_17 hfilt_18 hfilt_19 hfilt_20 hfilt_21 hfilt_22 hfilt_23 hfilt_24
          hfilt_25 hfilt_26 hfilt_27
  · exact sieve45_stage1_trace_4_4 m ⟨r0, r1, r2, r3, hr0, hr1, hr2, by
      rw [hb_8]; simp, q0, q1, q2, q3, hm0, hm1, hm2,
          hm3⟩ hfilt_5 hfilt_6 hfilt_7 hfilt_8 hfilt_9 hfilt_10 hfilt_11 hfilt_12 hfilt_13 hfilt_14
          hfilt_15 hfilt_16 hfilt_17 hfilt_18 hfilt_19 hfilt_20 hfilt_21 hfilt_22 hfilt_23 hfilt_24
          hfilt_25 hfilt_26 hfilt_27
  · exact sieve45_stage1_trace_4_2 m ⟨r0, r1, r2, r3, hr0, hr1, hr2, by
      rw [hb_9]; simp, q0, q1, q2, q3, hm0, hm1, hm2,
          hm3⟩ hfilt_5 hfilt_6 hfilt_7 hfilt_8 hfilt_9 hfilt_10 hfilt_11 hfilt_12 hfilt_13 hfilt_14
          hfilt_15 hfilt_16 hfilt_17 hfilt_18 hfilt_19 hfilt_20 hfilt_21 hfilt_22 hfilt_23 hfilt_24
          hfilt_25 hfilt_26 hfilt_27
  · exact sieve45_stage1_trace_4_0 m ⟨r0, r1, r2, r3, hr0, hr1, hr2, by
      rw [hb_10]; simp, q0, q1, q2, q3, hm0, hm1, hm2,
          hm3⟩ hfilt_5 hfilt_6 hfilt_7 hfilt_8 hfilt_9 hfilt_10 hfilt_11 hfilt_12 hfilt_13 hfilt_14
          hfilt_15 hfilt_16 hfilt_17 hfilt_18 hfilt_19 hfilt_20 hfilt_21 hfilt_22 hfilt_23 hfilt_24
          hfilt_25 hfilt_26 hfilt_27
  · exact sieve45_stage1_trace_4_4 m ⟨r0, r1, r2, r3, hr0, hr1, hr2, by
      rw [hb_11]; simp, q0, q1, q2, q3, hm0, hm1, hm2,
          hm3⟩ hfilt_5 hfilt_6 hfilt_7 hfilt_8 hfilt_9 hfilt_10 hfilt_11 hfilt_12 hfilt_13 hfilt_14
          hfilt_15 hfilt_16 hfilt_17 hfilt_18 hfilt_19 hfilt_20 hfilt_21 hfilt_22 hfilt_23 hfilt_24
          hfilt_25 hfilt_26 hfilt_27
  · exact sieve45_stage1_trace_4_6 m ⟨r0, r1, r2, r3, hr0, hr1, hr2, by
      rw [hb_12]; simp, q0, q1, q2, q3, hm0, hm1, hm2,
          hm3⟩ hfilt_5 hfilt_6 hfilt_7 hfilt_8 hfilt_9 hfilt_10 hfilt_11 hfilt_12 hfilt_13 hfilt_14
          hfilt_15 hfilt_16 hfilt_17 hfilt_18 hfilt_19 hfilt_20 hfilt_21 hfilt_22 hfilt_23 hfilt_24
          hfilt_25 hfilt_26 hfilt_27
  · exact sieve45_stage1_trace_4_2 m ⟨r0, r1, r2, r3, hr0, hr1, hr2, by
      rw [hb_13]; simp, q0, q1, q2, q3, hm0, hm1, hm2,
          hm3⟩ hfilt_5 hfilt_6 hfilt_7 hfilt_8 hfilt_9 hfilt_10 hfilt_11 hfilt_12 hfilt_13 hfilt_14
          hfilt_15 hfilt_16 hfilt_17 hfilt_18 hfilt_19 hfilt_20 hfilt_21 hfilt_22 hfilt_23 hfilt_24
          hfilt_25 hfilt_26 hfilt_27
  · exact sieve45_stage1_trace_4_5 m ⟨r0, r1, r2, r3, hr0, hr1, hr2, by
      rw [hb_14]; simp, q0, q1, q2, q3, hm0, hm1, hm2,
          hm3⟩ hfilt_5 hfilt_6 hfilt_7 hfilt_8 hfilt_9 hfilt_10 hfilt_11 hfilt_12 hfilt_13 hfilt_14
          hfilt_15 hfilt_16 hfilt_17 hfilt_18 hfilt_19 hfilt_20 hfilt_21 hfilt_22 hfilt_23 hfilt_24
          hfilt_25 hfilt_26 hfilt_27
  · exact sieve45_stage1_trace_4_6 m ⟨r0, r1, r2, r3, hr0, hr1, hr2, by
      rw [hb_15]; simp, q0, q1, q2, q3, hm0, hm1, hm2,
          hm3⟩ hfilt_5 hfilt_6 hfilt_7 hfilt_8 hfilt_9 hfilt_10 hfilt_11 hfilt_12 hfilt_13 hfilt_14
          hfilt_15 hfilt_16 hfilt_17 hfilt_18 hfilt_19 hfilt_20 hfilt_21 hfilt_22 hfilt_23 hfilt_24
          hfilt_25 hfilt_26 hfilt_27
  · exact sieve45_stage1_trace_4_3 m ⟨r0, r1, r2, r3, hr0, hr1, hr2, by
      rw [hb_16]; simp, q0, q1, q2, q3, hm0, hm1, hm2,
          hm3⟩ hfilt_5 hfilt_6 hfilt_7 hfilt_8 hfilt_9 hfilt_10 hfilt_11 hfilt_12 hfilt_13 hfilt_14
          hfilt_15 hfilt_16 hfilt_17 hfilt_18 hfilt_19 hfilt_20 hfilt_21 hfilt_22 hfilt_23 hfilt_24
          hfilt_25 hfilt_26 hfilt_27
  · exact sieve45_stage1_trace_4_5 m ⟨r0, r1, r2, r3, hr0, hr1, hr2, by
      rw [hb_17]; simp, q0, q1, q2, q3, hm0, hm1, hm2,
          hm3⟩ hfilt_5 hfilt_6 hfilt_7 hfilt_8 hfilt_9 hfilt_10 hfilt_11 hfilt_12 hfilt_13 hfilt_14
          hfilt_15 hfilt_16 hfilt_17 hfilt_18 hfilt_19 hfilt_20 hfilt_21 hfilt_22 hfilt_23 hfilt_24
          hfilt_25 hfilt_26 hfilt_27
  · exact sieve45_stage1_trace_4_4 m ⟨r0, r1, r2, r3, hr0, hr1, hr2, by
      rw [hb_18]; simp, q0, q1, q2, q3, hm0, hm1, hm2,
          hm3⟩ hfilt_5 hfilt_6 hfilt_7 hfilt_8 hfilt_9 hfilt_10 hfilt_11 hfilt_12 hfilt_13 hfilt_14
          hfilt_15 hfilt_16 hfilt_17 hfilt_18 hfilt_19 hfilt_20 hfilt_21 hfilt_22 hfilt_23 hfilt_24
          hfilt_25 hfilt_26 hfilt_27
  · exact sieve45_stage1_trace_4_5 m ⟨r0, r1, r2, r3, hr0, hr1, hr2, by
      rw [hb_19]; simp, q0, q1, q2, q3, hm0, hm1, hm2,
          hm3⟩ hfilt_5 hfilt_6 hfilt_7 hfilt_8 hfilt_9 hfilt_10 hfilt_11 hfilt_12 hfilt_13 hfilt_14
          hfilt_15 hfilt_16 hfilt_17 hfilt_18 hfilt_19 hfilt_20 hfilt_21 hfilt_22 hfilt_23 hfilt_24
          hfilt_25 hfilt_26 hfilt_27
  · exact sieve45_stage1_trace_4_5 m ⟨r0, r1, r2, r3, hr0, hr1, hr2, by
      rw [hb_20]; simp, q0, q1, q2, q3, hm0, hm1, hm2,
          hm3⟩ hfilt_5 hfilt_6 hfilt_7 hfilt_8 hfilt_9 hfilt_10 hfilt_11 hfilt_12 hfilt_13 hfilt_14
          hfilt_15 hfilt_16 hfilt_17 hfilt_18 hfilt_19 hfilt_20 hfilt_21 hfilt_22 hfilt_23 hfilt_24
          hfilt_25 hfilt_26 hfilt_27
  · exact sieve45_stage1_trace_4_6 m ⟨r0, r1, r2, r3, hr0, hr1, hr2, by
      rw [hb_21]; simp, q0, q1, q2, q3, hm0, hm1, hm2,
          hm3⟩ hfilt_5 hfilt_6 hfilt_7 hfilt_8 hfilt_9 hfilt_10 hfilt_11 hfilt_12 hfilt_13 hfilt_14
          hfilt_15 hfilt_16 hfilt_17 hfilt_18 hfilt_19 hfilt_20 hfilt_21 hfilt_22 hfilt_23 hfilt_24
          hfilt_25 hfilt_26 hfilt_27
  · exact sieve45_stage1_trace_4_5 m ⟨r0, r1, r2, r3, hr0, hr1, hr2, by
      rw [hb_22]; simp, q0, q1, q2, q3, hm0, hm1, hm2,
          hm3⟩ hfilt_5 hfilt_6 hfilt_7 hfilt_8 hfilt_9 hfilt_10 hfilt_11 hfilt_12 hfilt_13 hfilt_14
          hfilt_15 hfilt_16 hfilt_17 hfilt_18 hfilt_19 hfilt_20 hfilt_21 hfilt_22 hfilt_23 hfilt_24
          hfilt_25 hfilt_26 hfilt_27
  · exact sieve45_stage1_trace_4_5 m ⟨r0, r1, r2, r3, hr0, hr1, hr2, by
      rw [hb_23]; simp, q0, q1, q2, q3, hm0, hm1, hm2,
          hm3⟩ hfilt_5 hfilt_6 hfilt_7 hfilt_8 hfilt_9 hfilt_10 hfilt_11 hfilt_12 hfilt_13 hfilt_14
          hfilt_15 hfilt_16 hfilt_17 hfilt_18 hfilt_19 hfilt_20 hfilt_21 hfilt_22 hfilt_23 hfilt_24
          hfilt_25 hfilt_26 hfilt_27
  · exact sieve45_stage1_trace_4_5 m ⟨r0, r1, r2, r3, hr0, hr1, hr2, by
      rw [hb_24]; simp, q0, q1, q2, q3, hm0, hm1, hm2,
          hm3⟩ hfilt_5 hfilt_6 hfilt_7 hfilt_8 hfilt_9 hfilt_10 hfilt_11 hfilt_12 hfilt_13 hfilt_14
          hfilt_15 hfilt_16 hfilt_17 hfilt_18 hfilt_19 hfilt_20 hfilt_21 hfilt_22 hfilt_23 hfilt_24
          hfilt_25 hfilt_26 hfilt_27
  · exact sieve45_stage1_trace_4_1 m ⟨r0, r1, r2, r3, hr0, hr1, hr2, by
      rw [hb_25]; simp, q0, q1, q2, q3, hm0, hm1, hm2,
          hm3⟩ hfilt_5 hfilt_6 hfilt_7 hfilt_8 hfilt_9 hfilt_10 hfilt_11 hfilt_12 hfilt_13 hfilt_14
          hfilt_15 hfilt_16 hfilt_17 hfilt_18 hfilt_19 hfilt_20 hfilt_21 hfilt_22 hfilt_23 hfilt_24
          hfilt_25 hfilt_26 hfilt_27
  · exact sieve45_stage1_trace_4_0 m ⟨r0, r1, r2, r3, hr0, hr1, hr2, by
      rw [hb_26]; simp, q0, q1, q2, q3, hm0, hm1, hm2,
          hm3⟩ hfilt_5 hfilt_6 hfilt_7 hfilt_8 hfilt_9 hfilt_10 hfilt_11 hfilt_12 hfilt_13 hfilt_14
          hfilt_15 hfilt_16 hfilt_17 hfilt_18 hfilt_19 hfilt_20 hfilt_21 hfilt_22 hfilt_23 hfilt_24
          hfilt_25 hfilt_26 hfilt_27
  · exact sieve45_stage1_trace_4_5 m ⟨r0, r1, r2, r3, hr0, hr1, hr2, by
      rw [hb_27]; simp, q0, q1, q2, q3, hm0, hm1, hm2,
          hm3⟩ hfilt_5 hfilt_6 hfilt_7 hfilt_8 hfilt_9 hfilt_10 hfilt_11 hfilt_12 hfilt_13 hfilt_14
          hfilt_15 hfilt_16 hfilt_17 hfilt_18 hfilt_19 hfilt_20 hfilt_21 hfilt_22 hfilt_23 hfilt_24
          hfilt_25 hfilt_26 hfilt_27
  · exact sieve45_stage1_trace_4_4 m ⟨r0, r1, r2, r3, hr0, hr1, hr2, by
      rw [hb_28]; simp, q0, q1, q2, q3, hm0, hm1, hm2,
          hm3⟩ hfilt_5 hfilt_6 hfilt_7 hfilt_8 hfilt_9 hfilt_10 hfilt_11 hfilt_12 hfilt_13 hfilt_14
          hfilt_15 hfilt_16 hfilt_17 hfilt_18 hfilt_19 hfilt_20 hfilt_21 hfilt_22 hfilt_23 hfilt_24
          hfilt_25 hfilt_26 hfilt_27
  · exact sieve45_stage1_trace_4_1 m ⟨r0, r1, r2, r3, hr0, hr1, hr2, by
      rw [hb_29]; simp, q0, q1, q2, q3, hm0, hm1, hm2,
          hm3⟩ hfilt_5 hfilt_6 hfilt_7 hfilt_8 hfilt_9 hfilt_10 hfilt_11 hfilt_12 hfilt_13 hfilt_14
          hfilt_15 hfilt_16 hfilt_17 hfilt_18 hfilt_19 hfilt_20 hfilt_21 hfilt_22 hfilt_23 hfilt_24
          hfilt_25 hfilt_26 hfilt_27
  · exact sieve45_stage1_trace_4_5 m ⟨r0, r1, r2, r3, hr0, hr1, hr2, by
      rw [hb_30]; simp, q0, q1, q2, q3, hm0, hm1, hm2,
          hm3⟩ hfilt_5 hfilt_6 hfilt_7 hfilt_8 hfilt_9 hfilt_10 hfilt_11 hfilt_12 hfilt_13 hfilt_14
          hfilt_15 hfilt_16 hfilt_17 hfilt_18 hfilt_19 hfilt_20 hfilt_21 hfilt_22 hfilt_23 hfilt_24
          hfilt_25 hfilt_26 hfilt_27
  · exact sieve45_stage1_trace_4_3 m ⟨r0, r1, r2, r3, hr0, hr1, hr2, by
      rw [hb_31]; simp, q0, q1, q2, q3, hm0, hm1, hm2,
          hm3⟩ hfilt_5 hfilt_6 hfilt_7 hfilt_8 hfilt_9 hfilt_10 hfilt_11 hfilt_12 hfilt_13 hfilt_14
          hfilt_15 hfilt_16 hfilt_17 hfilt_18 hfilt_19 hfilt_20 hfilt_21 hfilt_22 hfilt_23 hfilt_24
          hfilt_25 hfilt_26 hfilt_27
  · exact sieve45_stage1_trace_4_4 m ⟨r0, r1, r2, r3, hr0, hr1, hr2, by
      rw [hb_32]; simp, q0, q1, q2, q3, hm0, hm1, hm2,
          hm3⟩ hfilt_5 hfilt_6 hfilt_7 hfilt_8 hfilt_9 hfilt_10 hfilt_11 hfilt_12 hfilt_13 hfilt_14
          hfilt_15 hfilt_16 hfilt_17 hfilt_18 hfilt_19 hfilt_20 hfilt_21 hfilt_22 hfilt_23 hfilt_24
          hfilt_25 hfilt_26 hfilt_27
  · exact sieve45_stage1_trace_4_5 m ⟨r0, r1, r2, r3, hr0, hr1, hr2, by
      rw [hb_33]; simp, q0, q1, q2, q3, hm0, hm1, hm2,
          hm3⟩ hfilt_5 hfilt_6 hfilt_7 hfilt_8 hfilt_9 hfilt_10 hfilt_11 hfilt_12 hfilt_13 hfilt_14
          hfilt_15 hfilt_16 hfilt_17 hfilt_18 hfilt_19 hfilt_20 hfilt_21 hfilt_22 hfilt_23 hfilt_24
          hfilt_25 hfilt_26 hfilt_27
  · exact sieve45_stage1_trace_4_3 m ⟨r0, r1, r2, r3, hr0, hr1, hr2, by
      rw [hb_34]; simp, q0, q1, q2, q3, hm0, hm1, hm2,
          hm3⟩ hfilt_5 hfilt_6 hfilt_7 hfilt_8 hfilt_9 hfilt_10 hfilt_11 hfilt_12 hfilt_13 hfilt_14
          hfilt_15 hfilt_16 hfilt_17 hfilt_18 hfilt_19 hfilt_20 hfilt_21 hfilt_22 hfilt_23 hfilt_24
          hfilt_25 hfilt_26 hfilt_27
  · exact sieve45_stage1_trace_4_4 m ⟨r0, r1, r2, r3, hr0, hr1, hr2, by
      rw [hb_35]; simp, q0, q1, q2, q3, hm0, hm1, hm2,
          hm3⟩ hfilt_5 hfilt_6 hfilt_7 hfilt_8 hfilt_9 hfilt_10 hfilt_11 hfilt_12 hfilt_13 hfilt_14
          hfilt_15 hfilt_16 hfilt_17 hfilt_18 hfilt_19 hfilt_20 hfilt_21 hfilt_22 hfilt_23 hfilt_24
          hfilt_25 hfilt_26 hfilt_27

end SingmastersConjecture
