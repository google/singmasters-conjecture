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
# Mordell–Weil Sieve Stage 1 Trace3 (Pillar 6)

Proves `sieve45_stage1_trace_3` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option linter.style.longLine false in
set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Trace3`). -/
theorem sieve45_stage1_trace_3 (m : Fin 4 → ℤ)
    (hmod2 : (fun i => (m i : ZMod 2)) = ![0, 0, 0, 1])
    (hfilt_0 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (2 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (2 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (2 : ℤ) + qd1 * (2 : ℤ) + qd2 * (0 : ℤ) + qd3 * (6 : ℤ) →
    (Nat.testBit 0x5368f6 ((((1 * n0 + 1 * n1) % 2) * 2 + ((1 * n0 + 1 * n2) % 2)) * 6 + ((2 * n0 +
      5 * n1 + 1 * n3) % 6))) = true))
    (hfilt_1 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (2 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (2 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (2 : ℤ) + qd1 * (8 : ℤ) + qd2 * (12 : ℤ) + qd3 * (18 : ℤ) →
    (Nat.testBit 0x8a20848900c1824502 ((((1 * n0 + 1 * n1) % 2) * 2 + ((1 * n0 +
      1 * n2) % 2)) * 18 + ((17 * n0 + 14 * n1 + 12 * n2 + 1 * n3) % 18))) = true))
    (hfilt_2 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (2 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (4 : ℤ) + qd1 * (4 : ℤ) + qd2 * (6 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (8 : ℤ) + qd1 * (14 : ℤ) + qd2 * (0 : ℤ) + qd3 * (18 : ℤ) →
    (Nat.testBit 0x6 (((1 * n0 + 1 * n1 + 2 * n2 + 1 * n3) % 3))) = true))
    (hfilt_3 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (2 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (10 : ℤ) + qd1 * (4 : ℤ) + qd2 * (18 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (8 : ℤ) + qd1 * (14 : ℤ) + qd2 * (0 : ℤ) + qd3 * (18 : ℤ) →
    (Nat.testBit 0x132 (((1 * n0 + 4 * n1 + 8 * n2 + 1 * n3) % 9))) = true))
    (hfilt_4 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (6 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (10 : ℤ) + qd1 * (12 : ℤ) + qd2 * (18 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (8 : ℤ) + qd1 * (6 : ℤ) + qd2 * (0 : ℤ) + qd3 * (18 : ℤ) →
    (Nat.testBit 0x790fb6d5f (((1 * n0 + 1 * n2) % 2) * 18 + ((2 * n0 + 14 * n1 + 15 * n2 +
      1 * n3) % 18)) && Nat.testBit 0x3e (((3 * n0 + 2 * n1 + 4 * n2 + 4 * n3) % 6))) = true))
    (hfilt_5 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (18 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (10 : ℤ) + qd1 * (0 : ℤ) + qd2 * (18 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (8 : ℤ) + qd1 * (0 : ℤ) + qd2 * (0 : ℤ) + qd3 * (18 : ℤ) →
    (Nat.testBit 0x12f34 (((9 * n0 + 2 * n1 + 10 * n2 + 10 * n3) % 18))) = true))
    (hfilt_6 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (6 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (18 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (12 : ℤ) + qd1 * (0 : ℤ) + qd2 * (18 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (6 : ℤ) + qd1 * (0 : ℤ) + qd2 * (0 : ℤ) + qd3 * (18 : ℤ) →
    (Nat.testBit 0x37 (((2 * n0 + 1 * n1 + 1 * n2 + 4 * n3) % 6))) = true))
    (hfilt_7 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (6 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (18 : ℤ) + qd1 * (36 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (12 : ℤ) + qd1 * (0 : ℤ) + qd2 * (18 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (6 : ℤ) + qd1 * (0 : ℤ) + qd2 * (0 : ℤ) + qd3 * (18 : ℤ) →
    (Nat.testBit 0x1800000300430018400100001001060a2d00 ((((1 * n1 + 1 * n2) % 2) * 2 + ((1 * n1 +
      1 * n3) % 2)) * 36 + ((17 * n0 + 5 * n1 + 12 * n2 + 28 *
      n3) % 36)) && Nat.testBit 0xf5e (((9 * n0 + 3 * n1 + 8 * n2 + 10 * n3) % 12))) = true))
    (hfilt_8 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (6 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (18 : ℤ) + qd1 * (36 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (30 : ℤ) + qd1 * (0 : ℤ) + qd2 * (36 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (6 : ℤ) + qd1 * (0 : ℤ) + qd2 * (0 : ℤ) + qd3 * (18 : ℤ) →
    (Nat.testBit 0x70882994285f9c529 (((1 * n0 + 1 * n3) % 2) * 36 + ((29 * n0 + 14 * n1 +
      15 * n2 + 28 * n3) % 36)) && Nat.testBit 0x9f2 (((8 * n0 + 7 * n1 + 1 * n2 +
      4 * n3) % 12))) = true))
    (hfilt_9 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (6 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (18 : ℤ) + qd1 * (36 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (30 : ℤ) + qd1 * (0 : ℤ) + qd2 * (36 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (6 : ℤ) + qd1 * (0 : ℤ) + qd2 * (0 : ℤ) + qd3 * (36 : ℤ) →
    (Nat.testBit 0x80801c114404c18710b82008c810c0107 (((3 * n0 + 2 * n1 + 1 * n2) % 4) * 36 +
      ((2 * n0 + 14 * n1 + 33 * n2 + 1 * n3) % 36))) = true))
    (hfilt_10 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (6 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (18 : ℤ) + qd1 * (36 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (30 : ℤ) + qd1 * (0 : ℤ) + qd2 * (36 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (6 : ℤ) + qd1 * (36 : ℤ) + qd2 * (36 : ℤ) + qd3 * (72 : ℤ) →
    (Nat.testBit 0xceffff (((7 * n0 + 23 * n1 + 15 * n2 + 1 * n3) % 24))) = true))
    (hfilt_11 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (12 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (36 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (24 : ℤ) + qd1 * (0 : ℤ) + qd2 * (36 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (12 : ℤ) + qd1 * (36 : ℤ) + qd2 * (36 : ℤ) + qd3 * (72 : ℤ) →
    (Nat.testBit 0x7fcb1afbffbf ((((1 * n1) % 2) * 2 + ((1 * n0 + 1 * n3) % 2)) * 12 + ((5 * n0 +
      1 * n1 + 11 * n2 + 10 * n3) % 12)) && Nat.testBit 0xdffe (((1 * n0 + 1 * n2) % 4) * 4 +
      ((2 * n0 + 1 * n1 + 2 * n3) % 4)) && Nat.testBit 0xfbfff3 (((1 * n1) % 2) * 12 + ((4 * n0 +
      9 * n1 + 7 * n2 + 1 * n3) % 12)) && Nat.testBit 0xeffb7f (((1 * n1 + 1 * n2) % 2) * 12 +
      ((6 * n0 + 7 * n1 + 11 * n2 + 1 * n3) % 12))) = true))
    (hfilt_12 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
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
      7 * n1 + 33 * n2 + 1 * n3) % 36))) = true))
    (hfilt_13 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (36 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (36 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (36 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (180 : ℤ) + qd1 * (324 : ℤ) + qd2 * (180 : ℤ) + qd3 * (360 : ℤ) →
    (Nat.testBit
      0x80001040000000000041000020000000000000000000002000010000000000100000800000000000000000000010020000002002800000080100000000000100000000000000400000000100004000000000000000 ((((1 * n1 + 1 * n2) % 2) * 2 + ((1 * n0 + 1 * n1 + 1 * n2 + 1 * n3) % 2)) * 180 + ((125 * n0 + 41 * n1 + 120 * n2 + 136 * n3) % 180))) = true))
    (hfilt_14 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (36 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (36 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (36 : ℤ) + qd1 * (144 : ℤ) + qd2 * (180 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (0 : ℤ) + qd1 * (324 : ℤ) + qd2 * (180 : ℤ) + qd3 * (360 : ℤ) →
    (Nat.testBit
      0x20200000800080000000020c000000202000200200e0800100030010022000048400012000c000010018001000420080c10200002a8000c001600002800008100020484205100a001800080020000a8000000400030800011008 ((((1 * n1) % 2) * 2 + ((1 * n0 + 1 * n1 + 1 * n3) % 2)) * 180 + ((119 * n0 + 169 * n1 + 41 * n2 + 178 * n3) % 180))) = true))
    (hfilt_15 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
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
      n3) % 180)) && Nat.testBit 0x3fffffff (((24 * n0 + 4 * n1 + 26 * n2 + 1 * n3) % 30))) = true))
    (hfilt_16 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (36 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (180 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (36 : ℤ) + qd1 * (0 : ℤ) + qd2 * (180 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (720 : ℤ) + qd1 * (900 : ℤ) + qd2 * (900 : ℤ) + qd3 * (1800 : ℤ) →
    (Nat.testBit
      0x1001600200005008000a20003080004400000000a0402000008000001000001000000001000000004026000200000000200020000404041000800000000000080000804100000010000004014008000000006010008040a00000000000002180000000024004000000c001100001099040042400001108000081200000002000080200100804000020000400000000000000008600024000002044080020000004000000000150000000100000004080020840000010404000000000002804001004000081000400011000001000000000009020000240800026840041125 (((1 * n1) % 2) * 900 + ((450 * n0 + 775 * n1 + 865 * n2 + 18 * n3) % 900))) = true))
    (hfilt_17 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (180 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (180 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (180 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (900 : ℤ) + qd1 * (900 : ℤ) + qd2 * (900 : ℤ) + qd3 * (1800 : ℤ) →
    (Nat.testBit 0x740a4080241855c (((57 * n0 + 15 * n1 + 56 * n2 +
      58 * n3) % 60)) && Nat.testBit
      0x59ffe53fbb9e5e32ede0a6edf577fbee15d4ffb33cbe269aadeeef6ef35f9366adf7f6eef6e4fcfb0eeab7eaed8e86d9bfe7e0563b6c75def9b9faff9fffb2fbd97ce7f7ee3efb7df4b9b3ffe0e87dcaeaaffaf3ecc65defbfd5 (((3 * n0 + 1 * n2 + 2 * n3) % 4) * 180 + ((54 * n0 + 28 * n1 + 179 * n2) % 180)) && Nat.testBit 0x3ef6b7dfdbfadbcf6d7bf3f (((75 * n0 + 64 * n1 + 82 * n2 + 18 * n3) % 90)) && Nat.testBit 0xfff7fdfbf7bdfff (((57 * n0 + 2 * n1 + 25 * n2 + 10 * n3) % 60)) && Nat.testBit 0x1f7dffeff7ff (((1 * n0 + 2 * n1) % 3) * 15 + ((11 * n0 + 11 * n1 + 2 * n2 + 1 * n3) % 15)) && Nat.testBit 0xf7ffdfffdfffffbffffbb77f9effbefffeffdfdffffff (((84 * n0 + 61 * n1 + 13 * n2 + 1 * n3) % 180)) && Nat.testBit 0xfeffbff3fefbefffffff (((1 * n0 + 2 * n2 + 3 * n3) % 4) * 20 + ((19 * n1 + 2 * n2 + 15 * n3) % 20)) && Nat.testBit 0xfd7fffffbfffbfffff7feffefffeefffffff7fbffff7b (((129 * n0 + 166 * n1 + 87 * n2 + 120 * n3) % 180)) && Nat.testBit 0xffffffddffffffbfffffff3fffffff (((1 * n1 + 1 * n2) % 2) * 60 + ((44 * n0 + 23 * n1 + 50 * n2 + 1 * n3) % 60)) && Nat.testBit 0xeffffffffffffff (((48 * n0 + 23 * n1 + 13 * n2 + 1 * n3) % 60))) = true))
    (hfilt_18 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (180 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (180 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (180 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (8100 : ℤ) + qd1 * (9900 : ℤ) + qd2 * (8100 : ℤ) + qd3 * (12600 : ℤ) →
    (Nat.testBit 0x400121800401285110604a800ec (((1 * n0 + 1 * n2) % 4) * 28 + ((20 * n0 + 5 * n1 +
      6 * n2 + 26 * n3) % 28))) = true))
    (hfilt_19 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (180 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (180 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (720 : ℤ) + qd1 * (540 : ℤ) + qd2 * (1260 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (2700 : ℤ) + qd1 * (9000 : ℤ) + qd2 * (6300 : ℤ) + qd3 * (12600 : ℤ) →
    (Nat.testBit
      0xe464012baa34ae0a8d5a014283040383914f54800813a39156f9f101701502e4c0ba0994286f7d17427350d642003aa008120ca4bc720a6a0874602c45b361380fd0b6a296a02610b2138985b606f5e817843a9901a00014a9020c72be831881bc070055c20a8f98c7a246090204a293194761594919033010942247a044008501c212dbfc5138b8362b241c583891203c2254096068aee18e53922644a (((129 * n0 + 1246 * n1 + 627 * n2 + 660 * n3) % 1260)) && Nat.testBit 0xf0423ac019c088108386e413700f6a194ce1d870806a0934bb295b83a7d2ca81298851265302c26bc105e8742925203381cb8f111c001ccc05c25d2328ef09f202ab2555085dd4132952400b42159079181a9844523a04785f1454102001a27ea298d709232e77191f (((1 * n1 + 1 * n2) % 2) * 420 + ((164 * n0 + 23 * n1 + 230 * n2 + 1 * n3) % 420))) = true))
    (hfilt_20 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (180 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (900 : ℤ) + qd1 * (1260 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (900 : ℤ) + qd1 * (0 : ℤ) + qd2 * (1260 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (9900 : ℤ) + qd1 * (6300 : ℤ) + qd2 * (6300 : ℤ) + qd3 * (12600 : ℤ) →
    (Nat.testBit
      0xb4c51188928621401c784441a0420ec200600702a0026111d49201462884c48001012808250d200140729840843282842c800651870601c78810220ca40ad4310320032412100c140821028a1400b0000508945100010700000c3a081811b4820c0d4ac3c220d08880314004050478008220c0220011004610a0308b12002060a3ccb6012550004884680400c2806e494830cc0386004480066a33146566a90013c1131420900312d811c408c1100404510f60084021811110a005070e (((1 * n2) % 6) * 252 + ((164 * n0 + 55 * n1 + 25 * n2 + 249 * n3) % 252)) && Nat.testBit 0x7b9e22fedfe57fd6d3aedfedf3bb06b7ff4dbe25390997fb7a8fd2dbbcfd717cbd6a7aa7ff363b7 (((4 * n0 + 175 * n1 + 187 * n2 + 1 * n3) % 315)) && Nat.testBit 0x7ade3f5c64efcf (((1 * n0 + 1 * n3) % 2) * 28 + ((7 * n1 + 1 * n2 + 26 * n3) % 28)) && Nat.testBit 0xff75ff7 (((2 * n0 + 18 * n1 + 14 * n2 + 1 * n3) % 28)) && Nat.testBit 0x1fffff (((5 * n1 + 18 * n3) % 21))) = true))
    (hfilt_21 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (1260 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (1260 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (1260 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (6300 : ℤ) + qd1 * (6300 : ℤ) + qd2 * (6300 : ℤ) + qd3 * (12600 : ℤ) →
    (Nat.testBit 0x1cb10260050b0180180424a0208080cd882418211a1080481522542551300124030a9000222200a
      (((1 * n0 + 2 * n1) % 3) * 105 + ((11 * n0 + 101 * n1 + 17 * n2 +
      1 * n3) % 105)) && Nat.testBit
      0x2c1002b0494104d121989a3200a082e0f4a00193a210d060100050be05609091c208021a00699046a10185b64074b191600eb4745238410a8003482222113 (((1 * n1 + 1 * n2) % 2) * 252 + ((199 * n0 + 223 * n1 + 141 * n2 + 1 * n3) % 252)) && Nat.testBit 0x94508817254bc568740e80110403d99654246e5088006aa54952bccbcc880121007180040897a0b449018004f002a4ce080524a490b8b016f481f9ce9d09a8e51520d013464015220e406886d1000080536822caaaca9806649108c0151e68728f3e95e9013de190810c809447aa800048c042a052674295031c0002c05e1402267b068e4208b701ae899ae4154d2164441841ee09c2b4463c961b21c76b08608a244b6a5a9e00890936e24e4b41821b20241d66cda827e1bdcf663aa8402589c68b93a987a1ea3594048f38228ca12e4a144c00544343d5420c0614adc6df783a152d140034418b748112410000f120da3220c60d14110ae16f2cf44504043e157149554016c80c46982aa29290244424aa77b04214128c697c802a8b80ef6780f5022524878c1813a022480b4aa8286b20ce360cd2482d03d71e (((1 * n0) % 2) * 1260 + ((1095 * n0 + 454 * n1 + 110 * n2 + 1 * n3) % 1260)) && Nat.testBit 0x317e8f0047994e883ae0ed2568e174a89063d572e5b6c40c43fc6a07295069 (((147 * n0 + 44 * n1 + 226 * n2 + 14 * n3) % 252)) && Nat.testBit 0x35418d5e51e (((1 * n0 + 2 * n1 + 28 * n2 + 15 * n3) % 42)) && Nat.testBit 0x38b77f2d7271d35fec4d7fcb2eaf57ff01f4dc7faf6f4db5a160f2ca6eee39a989aa5ea7169dadabbffbf4768fded2da492baa21b5cf52b6d338fe771edde06bb49c286ad5d113ef3186a5a67f67ee (((265 * n0 + 134 * n1 + 267 * n2 + 1 * n3) % 630)) && Nat.testBit 0xf72af7acfffeefc7bf733 (((1 * n2) % 2) * 42 + ((22 * n0 + 4 * n1 + 34 * n2 + 1 * n3) % 42)) && Nat.testBit 0xfffffffffefffffff7ffffffffffeefffffffffffdf7dffff7ffffffdfffeff (((95 * n0 + 105 * n1 + 35 * n2 + 250 * n3) % 252)) && Nat.testBit 0x1fdfffbeffffffff7ffffffffff (((88 * n0 + 91 * n1 + 72 * n2 + 1 * n3) % 105)) && Nat.testBit 0x3ffffeffffffffffffffffffffffffff (((41 * n0 + 23 * n1 + 17 * n2 + 119 * n3) % 126)) && Nat.testBit 0x3ffffffffff (((5 * n0 + 30 * n1 + 38 * n2 + 1 * n3) % 42)) && Nat.testBit 0x3ffffffffff (((40 * n0 + 3 * n1 + 36 * n2 + 7 * n3) % 42))) = true))
    (hfilt_22 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (1260 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (1260 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (1260 : ℤ) + qd1 * (1260 : ℤ) + qd2 * (2520 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (0 : ℤ) + qd3 * (12600 : ℤ) →
    (Nat.testBit
      0x20000040020000000004000400000080001210000480010000000040004000000000800400800000000010000000808000800803020000000000000000000000820000000000000000000800808000020002000000000040008000020000088000c001000000800000100000480020080c10000002200000000600002000008000020004201000000080008000000028000000400010800011000005100a00100000002000080000000000020000001008 ((((1 * n1) % 2) * 2 + ((1 * n0 + 1 * n3) % 2)) * 360 + ((299 * n0 + 79 * n1 + 41 * n2 + 358 * n3) % 360)) && Nat.testBit 0xe735ed67e759b7 (((2 * n0 + 18 * n1 + 14 * n2 + 1 * n3) % 56)) && Nat.testBit 0xfffffffffefffffff7ffffffffffeefffffffffffdf7dffff7ffffffdfffeff (((95 * n0 + 105 * n1 + 35 * n2 + 250 * n3) % 252))) = true))
    (hfilt_23 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2520 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (1260 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (0 : ℤ) + qd1 * (1260 : ℤ) + qd2 * (2520 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (0 : ℤ) + qd3 * (12600 : ℤ) →
    (Nat.testBit
      0x2014d200900ab0a2018904423005470a1883c78130404a78202043202510a88000020010800400c02500870000b0068400889ac023808200c00b2004a1014108090104100a82400c110b01820010925042200c852710a190100040000340594081384020010280014a722f1000048400420000024c00d124060013c00292080000121000404019c006e0021404218050024044110004082101a21a440000000480822a882040011204000054090142108246a00070044000000200142200010300028149950a540c0000000150100019e818290002d406882623804534058100200710030a100842404c861c80140005811090500402a0004100d26101010a1020000aa15240a830022200004018400102056825000000000000803302014808242e2804a52018738602682144481000d180050881801200140000a08600200424a0a060008091420000a41000b200019248da801c08c0c021a08402580c402038906a08a11140081282288002248140400540003d44204000408841e30381509000024010b240010010000d020c822000205140108004228f445040022144149510012480c06982a001200044024825410000000880960000a8100ef6180c4022000060400102022480b4a28002820ca3404d2402c0010001002088240962509a00890022c24e43008210002404424808266131cb6420a0000089028992208101e82480040e18000ca12c020048001043400100080614a542c9480210241400144080508102400000a1001a1020c408141102e12d0c600400041c0570401440048000429002a282902004202a33b04214120c603c80220b808406007102252483881803a000080000802843000c020840080103c71e (((1 * n0) % 2) * 2520 + ((1725 * n0 + 1714 * n1 + 1370 * n2 + 1 * n3) % 2520)) && Nat.testBit 0x87aec7968a5f (((1 * n1 + 1 * n2) % 2) * 24 + ((18 * n0 + 7 * n1 + 23 * n2 + 1 * n3) % 24)) && Nat.testBit 0xbdeab7b9affebaece6dcfcbfbf67ecd9f36ed992fbcf7d73f69bbb (((1 * n1 + 1 * n2) % 3) * 72 + ((71 * n0 + 40 * n1 + 70 * n2 + 54 * n3) % 72)) && Nat.testBit 0xfffffffffff7fffefff7 (((1 * n1 + 1 * n2) % 2) * 40 + ((26 * n0 + 33 * n1 + 33 * n2 + 1 * n3) % 40))) = true))
    (hfilt_24 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2520 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (2520 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (2520 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (0 : ℤ) + qd3 * (12600 : ℤ) →
    (Nat.testBit
      0x6a0a8f420800a0204091040b00a3000601d00490004a030e38405c000080067022042060b104040388805200741c000a824526404440c95092a04060104094c02090c0413a000a00480cc0420240460108e300240000400e10800d8005a061138420020100008088a5c000048058058222042094200232450005cc4130902000002100038101a8040500204784e14101020012216a210160923243609110001c8401420d0108ad08b0028b0105080954012150400b42059049080018041238040051104410000082680088c300000e61110e (((1 * n1 + 1 * n2) % 2) * 840 + ((164 * n0 + 233 * n1 + 440 * n2 + 1 * n3) % 840)) && Nat.testBit 0x8807308c445f95c7426afd73c6126a2693c7934da870079f5fb8874642f1347a11c0206c2c68486c (((7 * n0 + 5 * n1 + 2 * n3) % 8) * 40 + ((35 * n0 + 36 * n1 + 38 * n2 + 5 * n3) % 40)) && Nat.testBit 0xfffffe9f75f97f7fff6dfcfd7df5fbdffee2dfff9d7f77ffedffb57ffdef1dfbfffbff (((166 * n0 + 1 * n1 + 152 * n2 + 272 * n3) % 280))) = true))
    (hfilt_25 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2520 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (2520 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (0 : ℤ) + qd1 * (7560 : ℤ) + qd2 * (12600 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (0 : ℤ) + qd3 * (12600 : ℤ) →
    (Nat.testBit
      0x80010084080012080040806000000000510000000000004401b80c54000001002000840000000600484000202000100000081220010481801460000441000020200000010002040c000220090c000000003009100240000004c0211038000040006120188000200090860000202000000184400100504102010008902300000000080800040400800000001200200000000054602b00460000000000801000030000040200002018000007010002040004800282020080040040400404004006008480808080004 (((7 * n0 + 5 * n1 + 2 * n3) % 8) * 200 + ((115 * n0 + 156 * n1 + 198 * n2 + 5 * n3) % 200)) && Nat.testBit 0xc4150789216224087064008047439c043420002e34802da0780433226040042ea0014aa480011110c40a0229402c74812a242d95014d000 (((285 * n0 + 404 * n1 + 422 * n2 + 18 * n3) % 450))) = true))
    (hfilt_26 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (2520 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (5040 : ℤ) + qd1 * (12600 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (2520 : ℤ) + qd1 * (0 : ℤ) + qd2 * (12600 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (0 : ℤ) + qd3 * (12600 : ℤ) →
    (Nat.testBit
      0x108020000000000400208040012a00080000080040000000000002000400000008000000000000211000000001000080008000000800000000200000000a002300020180008000020002000044000000065000000000810000010080000010040000000002004000000000000000000010800000404010000800000080000200000100600000000000000000080005000002000000000000000000080002420000a00040100400000000000000040000080300304000000080000020000000200000000000400020080002820124400040004000800040004000000000800000000000000000400000000000000000000000040000010000200001000000000000008005400a8000000000000000000000000000004000100000000008000800000000000004000000000000800002004404000200040000000049009280002000000040000000000800020048000042000002000881002000004000100004000000000284000200000000082000020500000000000080000100800004000000000000000c000010000000000000002040100404000000100000100000004000000400801000004000100080000010000002000000000cc0000040440000800000000000020080018000a0400000200000000000000022000000080000000091000000000000001000000040000000000400000000200200202081000402080040000000000802000000080000480100480200000000000020000018040201020000000000000000000000000058400000000000020000000008000420001000000000040010108080020000000010801000101000002400000000000080000000000010004000000004000808000000000010000000000000100200400000002020000000000000000000000000100000000000000000080000000000000000000600000004000000000000000000000200000008100040000500000400008000090410800000002100000100000000000020000000000000400000c00000000080000000020000000100400040000001000000000000000010004010000400000000000001001420000000210002080100018000000000000850010008a000000000400010040010004000000001000100000004000441000000028000041000000601008400000004000000000009000000000000004011000000000210002010028000400000600404001020002000800000010020000000000040000000c0000000080020001000008000000100000000100080000000400000000001000000000800000080000000000000000000000000002020000042000204100004800008000000000000080008000000020010021010000000000202101000020010010000000840102000000000800000000000000000020000000020000000000000010280400000000000000000000080200000a010002 (((1 * n1 + 1 * n2) % 2) * 4200 + ((1844 * n0 + 1493 * n1 + 2540 * n2 + 1 * n3) % 4200))) = true))
    (hfilt_27 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (12600 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (12600 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (12600 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (0 : ℤ) + qd3 * (12600 : ℤ) →
    (Nat.testBit
      0x4400008020022088848000000000200010404800801000144208001400000040030010000220801020000400200200000020c009800004800004028041100000c0014020400021000000104140414e00080221000000000800200000000080198010004020080008002020000002200000000084000000000000000000400850082028880010088000120100028000000024008400082000000020004220600100a000a2020050000081000081810a000000010280421000001001000040080084000409034011108000000020000000002462080000000000010041080a008020000024002000000502021040000400810180001029000c422881100004000011800000000400000900000000004000400000000010140041200000000000004010000000000000004020100024001400200804008040002200000040001081000000000014002040000000000000002a081028911000001000080000810004110100242001440001000080000240000022200500004048020100510008010000000820200808006000802002008002000040100041014010080240400014008880000204000020000021845000048090110000002000004000000001012281030a0000800000000000008200000000000010210000400000000003002004020d0000000000010280401000000001010040400020000040009000142800040400204002400000200010008000100000003020004422010000c02200120000001010000400004000000000000000000000000020820200000001000000000388c4000000020480000103211101000220000420068040000401000003e0402800342200080810100010200001404820a004119000008c4000020000408000002000200000102900540800012201010202000201402a400020100000a60000040000000000a80000000000000002008040000013000200000000080a00000800188802200e10015003800000000000000040002000001840200404002041003a00608000000910800400008100210008000018004000000420082044000100200041410088120040000004020084008020000400 (((3909 * n0 + 3766 * n1 + 5667 * n2 + 5700 * n3) % 6300)) && Nat.testBit 0x2c462e8a1f8c2170099001a078094201002020a100120112a308b4053b1cdc022b4aae8ee69 (((3 * n0 + 278 * n1 + 295 * n2 + 10 * n3) % 300))) = true))
    : ∃ v ∈ knownVectors45 ∪ sieve45Stage1Impostors, ∀ i : Fin 4, (12600 : ℤ) ∣ (m i - v i) :=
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
  have hunpack : ∀ a b c d : ℕ, a < 16384 → b < 16384 → c < 16384 →
      let pk := a + 16384 * (b + 16384 * (c + 16384 * d))
      pk % 16384 = a ∧ (pk / 16384) % 16384 = b ∧ ((pk / 16384) / 16384) % 16384 =
        c ∧ ((pk / 16384) / 16384) / 16384 = d := by
    clear * -; intro a b c d ha hb hc
    have hq1 : (a + 16384 * (b + 16384 * (c + 16384 * d))) / 16384 = b + 16384 * (c + 16384 * d) :=
        by
      rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt ha, Nat.zero_add]
    have hq2 : (b + 16384 * (c + 16384 * d)) / 16384 = c + 16384 * d := by
      rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hb, Nat.zero_add]
    have hq3 : (c + 16384 * d) / 16384 = d := by
      rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hc, Nat.zero_add]
    exact ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha],
           by rw [hq1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb],
           by rw [hq1, hq2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc],
           by rw [hq1, hq2, hq3]⟩
  have hnat_sub_div : ∀ a b d : ℕ, b ≤ a → (a : ℤ) = (((a - b) % d : ℕ) : ℤ) + (b : ℤ) +
      (((a - b) / d : ℕ) : ℤ) * (d : ℤ) := by
    clear * -; intro a b d hle
    have h1 : a = (a - b) % d + b + ((a - b) / d) * d := by
      calc a = (a - b) + b := (Nat.sub_add_cancel hle).symm
        _ = (d * ((a - b) / d) + (a - b) % d) + b := by rw [Nat.div_add_mod]
        _ = (a - b) % d + b + ((a - b) / d) * d := by ring
    exact_mod_cast h1
  have hnat_div_z : ∀ a d : ℕ, (a : ℤ) = ((a % d : ℕ) : ℤ) + ((a / d : ℕ) : ℤ) * (d : ℤ) := by
    clear * -; intro a d
    have h1 : a = a % d + (a / d) * d := by
      calc a = d * (a / d) + a % d := (Nat.div_add_mod a d).symm
        _ = a % d + (a / d) * d := by ring
    exact_mod_cast h1
  have hstep_mem : ∀ (f : Nat → List Nat → List Nat),
      (∀ x acc y, y ∈ acc → y ∈ f x acc) →
      ∀ (xs : List Nat) (x y : Nat), x ∈ xs → (∀ acc, y ∈ f x acc) →
      y ∈ @List.rec Nat (fun _ => List Nat) ([] : List Nat) (fun hd _ ih => f hd ih) xs := by
    clear * -; intro f hmono xs x y hmem hf; induction xs with
    | nil => cases hmem
    | cons hd tl ih =>
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact hf _
      · exact hmono hd _ y (ih htl)
  have hnat_rec_mem : ∀ (g : ℕ → List ℕ → List ℕ),
      (∀ ti a y, y ∈ a → y ∈ g ti a) →
      ∀ (n : ℕ) (acc : List ℕ) (t y : ℕ), t < n → (∀ a, y ∈ g t a) →
        y ∈ @Nat.rec (fun _ => List ℕ) acc g n := by
    clear * -; intro g hmono n; induction n with
    | zero => intro _ t _ ht; exact absurd ht (Nat.not_lt_zero _)
    | succ k ih =>
      intro acc t y ht hg
      by_cases heq : t = k
      · subst heq; exact hg _
      · exact hmono k _ y (ih acc t y (lt_of_le_of_ne (Nat.lt_succ_iff.mp ht) heq) hg)
  have hall_mem : ∀ (p : Nat → Bool) (xs : List Nat),
      @List.rec Nat (fun _ => Bool) true (fun hd _ ih => p hd && ih) xs = true →
      ∀ x, x ∈ xs → p x = true := by
    clear * -; intro p xs; induction xs with
    | nil => intro _ x hx; cases hx
    | cons hd tl ih =>
      intro h x hx; simp only [Bool.and_eq_true] at h
      rcases List.mem_cons.mp hx with rfl | htl
      · exact h.1
      · exact ih h.2 x htl
  let HNF (h00 h01 h02 h03 h11 h12 h13 h22 h23 h33 : ℕ) (xs : List ℕ) : Prop :=
    ∃ r0 r1 r2 r3 : ℕ, r0 < 16384 ∧ r1 < 16384 ∧ r2 < 16384 ∧
      (r0 + 16384 * (r1 + 16384 * (r2 + 16384 * r3))) ∈ xs ∧
      ∃ q0 q1 q2 q3 : ℤ,
        m 0 = (r0 : ℤ) + q0 * (h00 : ℤ) ∧
        m 1 = (r1 : ℤ) + q0 * (h01 : ℤ) + q1 * (h11 : ℤ) ∧
        m 2 = (r2 : ℤ) + q0 * (h02 : ℤ) + q1 * (h12 : ℤ) + q2 * (h22 : ℤ) ∧
        m 3 = (r3 : ℤ) + q0 * (h03 : ℤ) + q1 * (h13 : ℤ) + q2 * (h23 : ℤ) + q3 * (h33 : ℤ)
  let pushH (hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33 pad1 pad2 pad3 : ℕ)
      (filt : ℕ → ℕ → ℕ → ℕ → Bool) (pk ti : ℕ) (acc : List ℕ) : List ℕ :=
    let u0 := pk % 16384; let q1 := pk / 16384; let u1 := q1 % 16384; let q2 :=
        q1 / 16384; let u2 := q2 % 16384; let u3 := q2 / 16384
    let c0 := u0 + ti * hk0; let d0 := c0 / hn00; let n0 := c0 % hn00
    let s1 := u1 + ti * hk1 + pad1 - d0 * hn01; let d1 := s1 / hn11; let n1 := s1 % hn11
    let s2 := u2 + ti * hk2 + pad2 - (d0 * hn02 + d1 * hn12); let d2 := s2 / hn22; let n2 :=
        s2 % hn22
    let s3 := u3 + ti * hk3 + pad3 - (d0 * hn03 + d1 * hn13 + d2 * hn23); let n3 := s3 % hn33
    match filt n0 n1 n2 n3 with
    | true => (n0 + 16384 * (n1 + 16384 * (n2 + 16384 * n3))) :: acc | false => acc
  let stepH (hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33 pad1 pad2 pad3 s_idx
      : ℕ) (filt : ℕ → ℕ → ℕ → ℕ → Bool) (xs : List ℕ) : List ℕ :=
    @List.rec ℕ (fun _ => List ℕ) ([] : List ℕ) (fun pk _ acc => @Nat.rec (fun _ => List ℕ) acc (fun
      ti a => pushH hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33 pad1 pad2 pad3
      filt pk ti a) s_idx) xs
  have htrans_gen : ∀ (hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33 pad1 pad2
      pad3 P1 P2 P3 s_idx max_d0 max_d1 max_d2 : ℕ),
      (0 < s_idx ∧ 0 < hn00 ∧ 0 < hn11 ∧ 0 < hn22 ∧ 0 < hn33 ∧
       hn00 ≤ 16384 ∧ hn11 ≤ 16384 ∧ hn22 ≤ 16384 ∧
       pad1 = P1 * hn11 ∧ pad2 = P1 * hn12 + P2 * hn22 ∧ pad3 = P1 * hn13 + P2 * hn23 + P3 * hn33 ∧
       (16383 + (s_idx - 1) * hk0) / hn00 ≤ max_d0 ∧ max_d0 * hn01 ≤ pad1 ∧
       (16383 + (s_idx - 1) * hk1 + pad1) / hn11 ≤ max_d1 ∧ max_d0 * hn02 + max_d1 * hn12 ≤ pad2 ∧
       (16383 + (s_idx - 1) * hk2 + pad2) / hn22 ≤ max_d2 ∧ max_d0 * hn03 + max_d1 * hn13 +
         max_d2 * hn23 ≤ pad3) →
      ∀ (filt : ℕ → ℕ → ℕ → ℕ → Bool) (r0 r1 r2 r3 : ℕ), r0 < 16384 → r1 < 16384 → r2 < 16384 →
      ∀ (t : ℕ), t < s_idx → ∀ (xs : List ℕ), (r0 + 16384 * (r1 + 16384 * (r2 + 16384 * r3))) ∈ xs →
      ∀ (qp0 qp1 qp2 qp3 : ℤ),
        m 0 = ((r0 + t * hk0 : ℕ) : ℤ) + qp0 * (hn00 : ℤ) →
        m 1 = ((r1 + t * hk1 : ℕ) : ℤ) + qp0 * (hn01 : ℤ) + qp1 * (hn11 : ℤ) →
        m 2 = ((r2 + t * hk2 : ℕ) : ℤ) + qp0 * (hn02 : ℤ) + qp1 * (hn12 : ℤ) + qp2 * (hn22 : ℤ) →
        m 3 = ((r3 + t * hk3 : ℕ) : ℤ) + qp0 * (hn03 : ℤ) + qp1 * (hn13 : ℤ) + qp2 * (hn23 : ℤ) +
          qp3 * (hn33 : ℤ) →
        (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
          m 0 = (n0 : ℤ) + qd0 * (hn00 : ℤ) → m 1 = (n1 : ℤ) + qd0 * (hn01 : ℤ) + qd1 * (hn11 : ℤ) →
          m 2 = (n2 : ℤ) + qd0 * (hn02 : ℤ) + qd1 * (hn12 : ℤ) + qd2 * (hn22 : ℤ) →
          m 3 = (n3 : ℤ) + qd0 * (hn03 : ℤ) + qd1 * (hn13 : ℤ) + qd2 * (hn23 : ℤ) +
            qd3 * (hn33 : ℤ) →
          filt n0 n1 n2 n3 = true) →
        HNF hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33 (stepH hk0 hk1 hk2 hk3 hn00 hn01 hn02
          hn03 hn11 hn12 hn13 hn22 hn23 hn33 pad1 pad2 pad3 s_idx filt xs) := by
    clear * - hnat_sub_div hnat_div_z hstep_mem hnat_rec_mem hunpack
    intro hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33 pad1 pad2 pad3 P1 P2 P3
      s_idx max_d0 max_d1 max_d2 hconds
    rcases hconds with ⟨hs_pos, hp0, hp1, hp2, hp3, hle0, hle1, hle2, hpad1, hpad2, hpad3, hd0b,
        hb1, hd1b, hb2, hd2b, hb3⟩
    intro filt r0 r1 r2 r3 hr0_lt hr1_lt hr2_lt t ht_lt xs hrmem qp0 qp1 qp2 qp3 hm0 hm1 hm2 hm3
      hfilt
    set c0 : ℕ := r0 + t * hk0; set c1 : ℕ := r1 + t * hk1; set c2 : ℕ :=
        r2 + t * hk2; set c3 : ℕ := r3 + t * hk3
    set d0 : ℕ := c0 / hn00; set n0 : ℕ := c0 % hn00
    set s1 : ℕ := c1 + pad1 - d0 * hn01; set d1 : ℕ := s1 / hn11; set n1 : ℕ := s1 % hn11
    set s2 : ℕ := c2 + pad2 - (d0 * hn02 + d1 * hn12); set d2 : ℕ := s2 / hn22; set n2 : ℕ :=
        s2 % hn22
    set s3 : ℕ := c3 + pad3 - (d0 * hn03 + d1 * hn13 + d2 * hn23); set n3 : ℕ := s3 % hn33
    have hr0_le : r0 ≤ 16383 := Nat.le_pred_of_lt hr0_lt
    have hr1_le : r1 ≤ 16383 := Nat.le_pred_of_lt hr1_lt
    have hr2_le : r2 ≤ 16383 := Nat.le_pred_of_lt hr2_lt
    have ht_le : t ≤ s_idx - 1 := Nat.le_pred_of_lt ht_lt
    have hc0_le : c0 ≤ 16383 + (s_idx - 1) * hk0 :=
        Nat.add_le_add hr0_le (Nat.mul_le_mul_right _ ht_le)
    have hd0_le : d0 ≤ max_d0 := Nat.le_trans (Nat.div_le_div_right hc0_le) hd0b
    have hge1 : d0 * hn01 ≤ c1 + pad1 :=
        Nat.le_trans (Nat.mul_le_mul_right _ hd0_le) (Nat.le_trans hb1 (Nat.le_add_left _ _))
    have hc1_le : c1 + pad1 ≤ 16383 + (s_idx - 1) * hk1 + pad1 :=
        Nat.add_le_add_right (Nat.add_le_add hr1_le (Nat.mul_le_mul_right _ ht_le)) _
    have hd1_le : d1 ≤ max_d1 :=
        Nat.le_trans (Nat.div_le_div_right (Nat.le_trans (Nat.sub_le _ _) hc1_le)) hd1b
    have hge2 : d0 * hn02 + d1 * hn12 ≤ c2 + pad2 :=
        Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ hd0_le) (Nat.mul_le_mul_right _
        hd1_le)) (Nat.le_trans hb2 (Nat.le_add_left _ _))
    have hc2_le : c2 + pad2 ≤ 16383 + (s_idx - 1) * hk2 + pad2 :=
        Nat.add_le_add_right (Nat.add_le_add hr2_le (Nat.mul_le_mul_right _ ht_le)) _
    have hd2_le : d2 ≤ max_d2 :=
        Nat.le_trans (Nat.div_le_div_right (Nat.le_trans (Nat.sub_le _ _) hc2_le)) hd2b
    have hge3 : d0 * hn03 + d1 * hn13 + d2 * hn23 ≤ c3 + pad3 :=
        Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hd0_le)
        (Nat.mul_le_mul_right _ hd1_le)) (Nat.mul_le_mul_right _ hd2_le)) (Nat.le_trans hb3
        (Nat.le_add_left _ _))
    have hc0_z : (c0 : ℤ) = (n0 : ℤ) + (d0 : ℤ) * (hn00 : ℤ) := hnat_div_z c0 hn00
    have hc1_z : (c1 : ℤ) + (pad1 : ℤ) = (n1 : ℤ) + (d0 : ℤ) * (hn01 : ℤ) +
        (d1 : ℤ) * (hn11 : ℤ) := by
      have h := hnat_sub_div (c1 + pad1) (d0 * hn01) hn11 hge1
      simp only [Nat.cast_add, Nat.cast_mul] at h; exact h
    have hc2_z : (c2 : ℤ) + (pad2 : ℤ) = (n2 : ℤ) + ((d0 : ℤ) * (hn02 : ℤ) +
        (d1 : ℤ) * (hn12 : ℤ)) + (d2 : ℤ) * (hn22 : ℤ) := by
      have h := hnat_sub_div (c2 + pad2) (d0 * hn02 + d1 * hn12) hn22 hge2
      simp only [Nat.cast_add, Nat.cast_mul] at h; exact h
    have hc3_z : (c3 : ℤ) + (pad3 : ℤ) = (n3 : ℤ) + ((d0 : ℤ) * (hn03 : ℤ) +
        (d1 : ℤ) * (hn13 : ℤ) + (d2 : ℤ) * (hn23 : ℤ)) + ((s3 / hn33 : ℕ) : ℤ) * (hn33 : ℤ) := by
      have h := hnat_sub_div (c3 + pad3) (d0 * hn03 + d1 * hn13 + d2 * hn23) hn33 hge3
      simp only [Nat.cast_add, Nat.cast_mul] at h; exact h
    have hpad1z : (pad1 : ℤ) = (P1 : ℤ) * (hn11 : ℤ) := by exact_mod_cast hpad1
    have hpad2z : (pad2 : ℤ) = (P1 : ℤ) * (hn12 : ℤ) + (P2 : ℤ) * (hn22 : ℤ) := by
      exact_mod_cast hpad2
    have hpad3z : (pad3 : ℤ) = (P1 : ℤ) * (hn13 : ℤ) + (P2 : ℤ) * (hn23 : ℤ) +
        (P3 : ℤ) * (hn33 : ℤ) := by exact_mod_cast hpad3
    set qd0 : ℤ := qp0 + (d0 : ℤ)
    set qd1 : ℤ := qp1 + (d1 : ℤ) - (P1 : ℤ)
    set qd2 : ℤ := qp2 + (d2 : ℤ) - (P2 : ℤ)
    set qd3 : ℤ := qp3 + ((s3 / hn33 : ℕ) : ℤ) - (P3 : ℤ)
    have hm0' : m 0 = (n0 : ℤ) + qd0 * (hn00 : ℤ) := by rw [hm0]; linear_combination hc0_z
    have hm1' : m 1 = (n1 : ℤ) + qd0 * (hn01 : ℤ) + qd1 * (hn11 : ℤ) := by
      rw [hm1]; linear_combination hc1_z - hpad1z
    have hm2' : m 2 = (n2 : ℤ) + qd0 * (hn02 : ℤ) + qd1 * (hn12 : ℤ) + qd2 * (hn22 : ℤ) := by
      rw [hm2]; linear_combination hc2_z - hpad2z
    have hm3' : m 3 = (n3 : ℤ) + qd0 * (hn03 : ℤ) + qd1 * (hn13 : ℤ) + qd2 * (hn23 : ℤ) +
        qd3 * (hn33 : ℤ) := by rw [hm3]; linear_combination hc3_z - hpad3z
    have hok_f := hfilt n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm0' hm1' hm2' hm3'
    rcases hunpack r0 r1 r2 r3 hr0_lt hr1_lt hr2_lt with ⟨hpk_u0, hpk_u1, hpk_u2, hpk_u3⟩
    have hpush_mono : ∀ pk ti acc y, y ∈ acc →
        y ∈ pushH hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33 pad1 pad2 pad3
        filt pk ti acc := by
      intro pk ti acc y hy; dsimp only [pushH]; split
      · exact List.mem_cons_of_mem _ hy
      · exact hy
    have hhit_t : ∀ acc, (n0 + 16384 * (n1 + 16384 * (n2 + 16384 *
        n3))) ∈ pushH hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33 pad1 pad2
        pad3 filt (r0 + 16384 * (r1 + 16384 * (r2 + 16384 * r3))) t acc := by
      intro acc; dsimp only [pushH]; rw [hpk_u0, hpk_u1, hpk_u2, hpk_u3,
        hok_f]; exact List.mem_cons_self
    have hhit_all : ∀ acc, (n0 + 16384 * (n1 + 16384 * (n2 + 16384 *
        n3))) ∈ @Nat.rec (fun _ => List ℕ) acc (fun ti a => pushH hk0 hk1 hk2 hk3 hn00 hn01 hn02
        hn03 hn11 hn12 hn13 hn22 hn23 hn33 pad1 pad2 pad3 filt (r0 + 16384 * (r1 + 16384 * (r2 +
        16384 * r3))) ti a) s_idx :=
      fun acc => hnat_rec_mem (fun ti a => pushH hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03 hn11 hn12 hn13
        hn22 hn23 hn33 pad1 pad2 pad3 filt _ ti a) (hpush_mono _) s_idx acc t _ ht_lt hhit_t
    have hmono_all : ∀ pk steps acc y, y ∈ acc →
        y ∈ @Nat.rec (fun _ => List ℕ) acc (fun ti a => pushH hk0 hk1 hk2 hk3 hn00 hn01 hn02 hn03
        hn11 hn12 hn13 hn22 hn23 hn33 pad1 pad2 pad3 filt pk ti a) steps := by
      intro pk steps; induction steps with
      | zero => intro acc y hy; exact hy
      | succ k ih => intro acc y hy; exact hpush_mono pk k _ y (ih acc y hy)
    have hmem' :=
        hstep_mem (fun pk acc => @Nat.rec (fun _ => List ℕ) acc (fun ti a => pushH hk0 hk1 hk2 hk3
        hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33 pad1 pad2 pad3 filt pk ti a) s_idx) (fun
        pk acc y hy => hmono_all pk s_idx acc y hy) xs _ _ hrmem hhit_all
    exact ⟨n0, n1, n2, n3, lt_of_lt_of_le (Nat.mod_lt _ hp0) hle0,
        lt_of_lt_of_le (Nat.mod_lt _ hp1) hle1, lt_of_lt_of_le (Nat.mod_lt _ hp2) hle2, hmem', qd0,
        qd1, qd2, qd3, hm0', hm1', hm2', hm3'⟩
  let filt_0 (n0 n1 n2 n3 : ℕ) : Bool := Nat.testBit 0x5368f6 ((((1 * n0 + 1 * n1) % 2) * 2 +
      ((1 * n0 + 1 * n2) % 2)) * 6 + ((2 * n0 + 5 * n1 + 1 * n3) % 6))
  let filt_1 (n0 n1 n2 n3 : ℕ) : Bool := Nat.testBit 0x8a20848900c1824502 ((((1 * n0 +
      1 * n1) % 2) * 2 + ((1 * n0 + 1 * n2) % 2)) * 18 + ((17 * n0 + 14 * n1 + 12 * n2 +
      1 * n3) % 18))
  let filt_2 (n0 n1 n2 n3 : ℕ) : Bool := Nat.testBit 0x6 (((1 * n0 + 1 * n1 + 2 * n2 + 1 * n3) % 3))
  let filt_3 (n0 n1 n2 n3 : ℕ) : Bool := Nat.testBit 0x132 (((1 * n0 + 4 * n1 + 8 * n2 +
      1 * n3) % 9))
  let filt_4 (n0 n1 n2 n3 : ℕ) : Bool := Nat.testBit 0x790fb6d5f (((1 * n0 + 1 * n2) % 2) * 18 +
      ((2 * n0 + 14 * n1 + 15 * n2 + 1 * n3) % 18)) && Nat.testBit 0x3e (((3 * n0 + 2 * n1 +
      4 * n2 + 4 * n3) % 6))
  let filt_5 (n0 n1 n2 n3 : ℕ) : Bool := Nat.testBit 0x12f34 (((9 * n0 + 2 * n1 + 10 * n2 +
      10 * n3) % 18))
  let filt_6 (n0 n1 n2 n3 : ℕ) : Bool := Nat.testBit 0x37 (((2 * n0 + 1 * n1 + 1 * n2 +
      4 * n3) % 6))
  let filt_7 (n0 n1 n2 n3 : ℕ) : Bool := Nat.testBit 0x1800000300430018400100001001060a2d00 ((((1 *
      n1 + 1 * n2) % 2) * 2 + ((1 * n1 + 1 * n3) % 2)) * 36 + ((17 * n0 + 5 * n1 + 12 * n2 +
      28 * n3) % 36)) && Nat.testBit 0xf5e (((9 * n0 + 3 * n1 + 8 * n2 + 10 * n3) % 12))
  let filt_8 (n0 n1 n2 n3 : ℕ) : Bool := Nat.testBit 0x70882994285f9c529 (((1 * n0 +
      1 * n3) % 2) * 36 + ((29 * n0 + 14 * n1 + 15 * n2 + 28 *
      n3) % 36)) && Nat.testBit 0x9f2 (((8 * n0 + 7 * n1 + 1 * n2 + 4 * n3) % 12))
  let filt_9 (n0 n1 n2 n3 : ℕ) : Bool := Nat.testBit 0x80801c114404c18710b82008c810c0107 (((3 *
      n0 + 2 * n1 + 1 * n2) % 4) * 36 + ((2 * n0 + 14 * n1 + 33 * n2 + 1 * n3) % 36))
  let filt_10 (n0 n1 n2 n3 : ℕ) : Bool := Nat.testBit 0xceffff (((7 * n0 + 23 * n1 + 15 * n2 +
      1 * n3) % 24))
  let filt_11 (n0 n1 n2 n3 : ℕ) : Bool := Nat.testBit 0x7fcb1afbffbf ((((1 * n1) % 2) * 2 +
      ((1 * n0 + 1 * n3) % 2)) * 12 + ((5 * n0 + 1 * n1 + 11 * n2 +
      10 * n3) % 12)) && Nat.testBit 0xdffe (((1 * n0 + 1 * n2) % 4) * 4 + ((2 * n0 + 1 * n1 +
      2 * n3) % 4)) && Nat.testBit 0xfbfff3 (((1 * n1) % 2) * 12 + ((4 * n0 + 9 * n1 + 7 * n2 +
      1 * n3) % 12)) && Nat.testBit 0xeffb7f (((1 * n1 + 1 * n2) % 2) * 12 + ((6 * n0 + 7 * n1 +
      11 * n2 + 1 * n3) % 12))
  let filt_12 (n0 n1 n2 n3 : ℕ) : Bool :=
      Nat.testBit 0x84cc167483b82080a872e8a3e9cb855b9a3a ((((1 * n1) % 2) * 2 + ((1 * n0 +
      1 * n3) % 2)) * 36 + ((11 * n0 + 7 * n1 + 5 * n2 + 34 *
      n3) % 36)) && Nat.testBit 0xe79fffbc7fdfdff76f (((1 * n1) % 2) * 36 + ((18 * n0 + 35 * n1 +
      35 * n2 + 18 *
      n3) % 36)) && Nat.testBit 0xeffffdfff7fefffb5efbbfff53ffdfffef6e6fffffeeffffdd77ff (((1 *
      n2) % 6) * 36 + ((32 * n0 + 7 * n1 + 1 * n2 + 33 * n3) % 36)) && Nat.testBit 0x1fb (((4 *
      n0 + 4 * n1 + 4 * n2 + 1 * n3) % 9)) && Nat.testBit 0xffebbfffefefdbfbfedfbffbfff (((1 * n1 +
      1 * n2) % 3) * 36 + ((35 * n0 + 4 * n1 + 34 * n2 + 18 *
      n3) % 36)) && Nat.testBit 0xfbfbffffffffffff77 (((1 * n1 + 1 * n2) % 2) * 36 + ((19 * n0 +
      7 * n1 + 33 * n2 + 1 * n3) % 36))
  let filt_13 (n0 n1 n2 n3 : ℕ) : Bool :=
      Nat.testBit
      0x80001040000000000041000020000000000000000000002000010000000000100000800000000000000000000010020000002002800000080100000000000100000000000000400000000100004000000000000000 ((((1 * n1 + 1 * n2) % 2) * 2 + ((1 * n0 + 1 * n1 + 1 * n2 + 1 * n3) % 2)) * 180 + ((125 * n0 + 41 * n1 + 120 * n2 + 136 * n3) % 180))
  let filt_14 (n0 n1 n2 n3 : ℕ) : Bool :=
      Nat.testBit
      0x20200000800080000000020c000000202000200200e0800100030010022000048400012000c000010018001000420080c10200002a8000c001600002800008100020484205100a001800080020000a8000000400030800011008 ((((1 * n1) % 2) * 2 + ((1 * n0 + 1 * n1 + 1 * n3) % 2)) * 180 + ((119 * n0 + 169 * n1 + 41 * n2 + 178 * n3) % 180))
  let filt_15 (n0 n1 n2 n3 : ℕ) : Bool :=
      Nat.testBit
      0x9d009a68501802cd94050407811d6862090062241b25fc9040141aa460331602d055682d6d8040280510c526b
      (((1 * n2) % 2) * 180 + ((90 * n0 + 175 * n1 + 175 * n2 + 18 *
      n3) % 180)) && Nat.testBit
      0xf7bfff7ffffff3ffffbf7defffbffffbfffbffffffe7fffffffefffffefffffffffffffffffffffeffeffffffe
      (((1 * n0) % 2) * 180 + ((105 * n0 + 94 * n1 + 110 * n2 + 1 *
      n3) % 180)) && Nat.testBit 0x3fffffff (((24 * n0 + 4 * n1 + 26 * n2 + 1 * n3) % 30))
  let filt_16 (n0 n1 n2 n3 : ℕ) : Bool :=
      Nat.testBit
      0x1001600200005008000a20003080004400000000a0402000008000001000001000000001000000004026000200000000200020000404041000800000000000080000804100000010000004014008000000006010008040a00000000000002180000000024004000000c001100001099040042400001108000081200000002000080200100804000020000400000000000000008600024000002044080020000004000000000150000000100000004080020840000010404000000000002804001004000081000400011000001000000000009020000240800026840041125 (((1 * n1) % 2) * 900 + ((450 * n0 + 775 * n1 + 865 * n2 + 18 * n3) % 900))
  let filt_17 (n0 n1 n2 n3 : ℕ) : Bool := Nat.testBit 0x740a4080241855c (((57 * n0 + 15 * n1 +
      56 * n2 + 58 *
      n3) % 60)) && Nat.testBit
      0x59ffe53fbb9e5e32ede0a6edf577fbee15d4ffb33cbe269aadeeef6ef35f9366adf7f6eef6e4fcfb0eeab7eaed8e86d9bfe7e0563b6c75def9b9faff9fffb2fbd97ce7f7ee3efb7df4b9b3ffe0e87dcaeaaffaf3ecc65defbfd5 (((3 * n0 + 1 * n2 + 2 * n3) % 4) * 180 + ((54 * n0 + 28 * n1 + 179 * n2) % 180)) && Nat.testBit 0x3ef6b7dfdbfadbcf6d7bf3f (((75 * n0 + 64 * n1 + 82 * n2 + 18 * n3) % 90)) && Nat.testBit 0xfff7fdfbf7bdfff (((57 * n0 + 2 * n1 + 25 * n2 + 10 * n3) % 60)) && Nat.testBit 0x1f7dffeff7ff (((1 * n0 + 2 * n1) % 3) * 15 + ((11 * n0 + 11 * n1 + 2 * n2 + 1 * n3) % 15)) && Nat.testBit 0xf7ffdfffdfffffbffffbb77f9effbefffeffdfdffffff (((84 * n0 + 61 * n1 + 13 * n2 + 1 * n3) % 180)) && Nat.testBit 0xfeffbff3fefbefffffff (((1 * n0 + 2 * n2 + 3 * n3) % 4) * 20 + ((19 * n1 + 2 * n2 + 15 * n3) % 20)) && Nat.testBit 0xfd7fffffbfffbfffff7feffefffeefffffff7fbffff7b (((129 * n0 + 166 * n1 + 87 * n2 + 120 * n3) % 180)) && Nat.testBit 0xffffffddffffffbfffffff3fffffff (((1 * n1 + 1 * n2) % 2) * 60 + ((44 * n0 + 23 * n1 + 50 * n2 + 1 * n3) % 60)) && Nat.testBit 0xeffffffffffffff (((48 * n0 + 23 * n1 + 13 * n2 + 1 * n3) % 60))
  let filt_18 (n0 n1 n2 n3 : ℕ) : Bool := Nat.testBit 0x400121800401285110604a800ec (((1 * n0 +
      1 * n2) % 4) * 28 + ((20 * n0 + 5 * n1 + 6 * n2 + 26 * n3) % 28))
  let filt_19 (n0 n1 n2 n3 : ℕ) : Bool :=
      Nat.testBit
      0xe464012baa34ae0a8d5a014283040383914f54800813a39156f9f101701502e4c0ba0994286f7d17427350d642003aa008120ca4bc720a6a0874602c45b361380fd0b6a296a02610b2138985b606f5e817843a9901a00014a9020c72be831881bc070055c20a8f98c7a246090204a293194761594919033010942247a044008501c212dbfc5138b8362b241c583891203c2254096068aee18e53922644a (((129 * n0 + 1246 * n1 + 627 * n2 + 660 * n3) % 1260)) && Nat.testBit 0xf0423ac019c088108386e413700f6a194ce1d870806a0934bb295b83a7d2ca81298851265302c26bc105e8742925203381cb8f111c001ccc05c25d2328ef09f202ab2555085dd4132952400b42159079181a9844523a04785f1454102001a27ea298d709232e77191f (((1 * n1 + 1 * n2) % 2) * 420 + ((164 * n0 + 23 * n1 + 230 * n2 + 1 * n3) % 420))
  let filt_20 (n0 n1 n2 n3 : ℕ) : Bool :=
      Nat.testBit
      0xb4c51188928621401c784441a0420ec200600702a0026111d49201462884c48001012808250d200140729840843282842c800651870601c78810220ca40ad4310320032412100c140821028a1400b0000508945100010700000c3a081811b4820c0d4ac3c220d08880314004050478008220c0220011004610a0308b12002060a3ccb6012550004884680400c2806e494830cc0386004480066a33146566a90013c1131420900312d811c408c1100404510f60084021811110a005070e (((1 * n2) % 6) * 252 + ((164 * n0 + 55 * n1 + 25 * n2 + 249 * n3) % 252)) && Nat.testBit 0x7b9e22fedfe57fd6d3aedfedf3bb06b7ff4dbe25390997fb7a8fd2dbbcfd717cbd6a7aa7ff363b7 (((4 * n0 + 175 * n1 + 187 * n2 + 1 * n3) % 315)) && Nat.testBit 0x7ade3f5c64efcf (((1 * n0 + 1 * n3) % 2) * 28 + ((7 * n1 + 1 * n2 + 26 * n3) % 28)) && Nat.testBit 0xff75ff7 (((2 * n0 + 18 * n1 + 14 * n2 + 1 * n3) % 28)) && Nat.testBit 0x1fffff (((5 * n1 + 18 * n3) % 21))
  let filt_21 (n0 n1 n2 n3 : ℕ) : Bool :=
      Nat.testBit 0x1cb10260050b0180180424a0208080cd882418211a1080481522542551300124030a9000222200a
      (((1 * n0 + 2 * n1) % 3) * 105 + ((11 * n0 + 101 * n1 + 17 * n2 +
      1 * n3) % 105)) && Nat.testBit
      0x2c1002b0494104d121989a3200a082e0f4a00193a210d060100050be05609091c208021a00699046a10185b64074b191600eb4745238410a8003482222113 (((1 * n1 + 1 * n2) % 2) * 252 + ((199 * n0 + 223 * n1 + 141 * n2 + 1 * n3) % 252)) && Nat.testBit 0x94508817254bc568740e80110403d99654246e5088006aa54952bccbcc880121007180040897a0b449018004f002a4ce080524a490b8b016f481f9ce9d09a8e51520d013464015220e406886d1000080536822caaaca9806649108c0151e68728f3e95e9013de190810c809447aa800048c042a052674295031c0002c05e1402267b068e4208b701ae899ae4154d2164441841ee09c2b4463c961b21c76b08608a244b6a5a9e00890936e24e4b41821b20241d66cda827e1bdcf663aa8402589c68b93a987a1ea3594048f38228ca12e4a144c00544343d5420c0614adc6df783a152d140034418b748112410000f120da3220c60d14110ae16f2cf44504043e157149554016c80c46982aa29290244424aa77b04214128c697c802a8b80ef6780f5022524878c1813a022480b4aa8286b20ce360cd2482d03d71e (((1 * n0) % 2) * 1260 + ((1095 * n0 + 454 * n1 + 110 * n2 + 1 * n3) % 1260)) && Nat.testBit 0x317e8f0047994e883ae0ed2568e174a89063d572e5b6c40c43fc6a07295069 (((147 * n0 + 44 * n1 + 226 * n2 + 14 * n3) % 252)) && Nat.testBit 0x35418d5e51e (((1 * n0 + 2 * n1 + 28 * n2 + 15 * n3) % 42)) && Nat.testBit 0x38b77f2d7271d35fec4d7fcb2eaf57ff01f4dc7faf6f4db5a160f2ca6eee39a989aa5ea7169dadabbffbf4768fded2da492baa21b5cf52b6d338fe771edde06bb49c286ad5d113ef3186a5a67f67ee (((265 * n0 + 134 * n1 + 267 * n2 + 1 * n3) % 630)) && Nat.testBit 0xf72af7acfffeefc7bf733 (((1 * n2) % 2) * 42 + ((22 * n0 + 4 * n1 + 34 * n2 + 1 * n3) % 42)) && Nat.testBit 0xfffffffffefffffff7ffffffffffeefffffffffffdf7dffff7ffffffdfffeff (((95 * n0 + 105 * n1 + 35 * n2 + 250 * n3) % 252)) && Nat.testBit 0x1fdfffbeffffffff7ffffffffff (((88 * n0 + 91 * n1 + 72 * n2 + 1 * n3) % 105)) && Nat.testBit 0x3ffffeffffffffffffffffffffffffff (((41 * n0 + 23 * n1 + 17 * n2 + 119 * n3) % 126)) && Nat.testBit 0x3ffffffffff (((5 * n0 + 30 * n1 + 38 * n2 + 1 * n3) % 42)) && Nat.testBit 0x3ffffffffff (((40 * n0 + 3 * n1 + 36 * n2 + 7 * n3) % 42))
  let filt_22 (n0 n1 n2 n3 : ℕ) : Bool :=
      Nat.testBit
      0x20000040020000000004000400000080001210000480010000000040004000000000800400800000000010000000808000800803020000000000000000000000820000000000000000000800808000020002000000000040008000020000088000c001000000800000100000480020080c10000002200000000600002000008000020004201000000080008000000028000000400010800011000005100a00100000002000080000000000020000001008 ((((1 * n1) % 2) * 2 + ((1 * n0 + 1 * n3) % 2)) * 360 + ((299 * n0 + 79 * n1 + 41 * n2 + 358 * n3) % 360)) && Nat.testBit 0xe735ed67e759b7 (((2 * n0 + 18 * n1 + 14 * n2 + 1 * n3) % 56)) && Nat.testBit 0xfffffffffefffffff7ffffffffffeefffffffffffdf7dffff7ffffffdfffeff (((95 * n0 + 105 * n1 + 35 * n2 + 250 * n3) % 252))
  let filt_23 (n0 n1 n2 n3 : ℕ) : Bool :=
      Nat.testBit
      0x2014d200900ab0a2018904423005470a1883c78130404a78202043202510a88000020010800400c02500870000b0068400889ac023808200c00b2004a1014108090104100a82400c110b01820010925042200c852710a190100040000340594081384020010280014a722f1000048400420000024c00d124060013c00292080000121000404019c006e0021404218050024044110004082101a21a440000000480822a882040011204000054090142108246a00070044000000200142200010300028149950a540c0000000150100019e818290002d406882623804534058100200710030a100842404c861c80140005811090500402a0004100d26101010a1020000aa15240a830022200004018400102056825000000000000803302014808242e2804a52018738602682144481000d180050881801200140000a08600200424a0a060008091420000a41000b200019248da801c08c0c021a08402580c402038906a08a11140081282288002248140400540003d44204000408841e30381509000024010b240010010000d020c822000205140108004228f445040022144149510012480c06982a001200044024825410000000880960000a8100ef6180c4022000060400102022480b4a28002820ca3404d2402c0010001002088240962509a00890022c24e43008210002404424808266131cb6420a0000089028992208101e82480040e18000ca12c020048001043400100080614a542c9480210241400144080508102400000a1001a1020c408141102e12d0c600400041c0570401440048000429002a282902004202a33b04214120c603c80220b808406007102252483881803a000080000802843000c020840080103c71e (((1 * n0) % 2) * 2520 + ((1725 * n0 + 1714 * n1 + 1370 * n2 + 1 * n3) % 2520)) && Nat.testBit 0x87aec7968a5f (((1 * n1 + 1 * n2) % 2) * 24 + ((18 * n0 + 7 * n1 + 23 * n2 + 1 * n3) % 24)) && Nat.testBit 0xbdeab7b9affebaece6dcfcbfbf67ecd9f36ed992fbcf7d73f69bbb (((1 * n1 + 1 * n2) % 3) * 72 + ((71 * n0 + 40 * n1 + 70 * n2 + 54 * n3) % 72)) && Nat.testBit 0xfffffffffff7fffefff7 (((1 * n1 + 1 * n2) % 2) * 40 + ((26 * n0 + 33 * n1 + 33 * n2 + 1 * n3) % 40))
  let filt_24 (n0 n1 n2 n3 : ℕ) : Bool :=
      Nat.testBit
      0x6a0a8f420800a0204091040b00a3000601d00490004a030e38405c000080067022042060b104040388805200741c000a824526404440c95092a04060104094c02090c0413a000a00480cc0420240460108e300240000400e10800d8005a061138420020100008088a5c000048058058222042094200232450005cc4130902000002100038101a8040500204784e14101020012216a210160923243609110001c8401420d0108ad08b0028b0105080954012150400b42059049080018041238040051104410000082680088c300000e61110e (((1 * n1 + 1 * n2) % 2) * 840 + ((164 * n0 + 233 * n1 + 440 * n2 + 1 * n3) % 840)) && Nat.testBit 0x8807308c445f95c7426afd73c6126a2693c7934da870079f5fb8874642f1347a11c0206c2c68486c (((7 * n0 + 5 * n1 + 2 * n3) % 8) * 40 + ((35 * n0 + 36 * n1 + 38 * n2 + 5 * n3) % 40)) && Nat.testBit 0xfffffe9f75f97f7fff6dfcfd7df5fbdffee2dfff9d7f77ffedffb57ffdef1dfbfffbff (((166 * n0 + 1 * n1 + 152 * n2 + 272 * n3) % 280))
  let filt_25 (n0 n1 n2 n3 : ℕ) : Bool :=
      Nat.testBit
      0x80010084080012080040806000000000510000000000004401b80c54000001002000840000000600484000202000100000081220010481801460000441000020200000010002040c000220090c000000003009100240000004c0211038000040006120188000200090860000202000000184400100504102010008902300000000080800040400800000001200200000000054602b00460000000000801000030000040200002018000007010002040004800282020080040040400404004006008480808080004 (((7 * n0 + 5 * n1 + 2 * n3) % 8) * 200 + ((115 * n0 + 156 * n1 + 198 * n2 + 5 * n3) % 200)) && Nat.testBit 0xc4150789216224087064008047439c043420002e34802da0780433226040042ea0014aa480011110c40a0229402c74812a242d95014d000 (((285 * n0 + 404 * n1 + 422 * n2 + 18 * n3) % 450))
  let filt_26 (n0 n1 n2 n3 : ℕ) : Bool :=
      Nat.testBit
      0x108020000000000400208040012a00080000080040000000000002000400000008000000000000211000000001000080008000000800000000200000000a002300020180008000020002000044000000065000000000810000010080000010040000000002004000000000000000000010800000404010000800000080000200000100600000000000000000080005000002000000000000000000080002420000a00040100400000000000000040000080300304000000080000020000000200000000000400020080002820124400040004000800040004000000000800000000000000000400000000000000000000000040000010000200001000000000000008005400a8000000000000000000000000000004000100000000008000800000000000004000000000000800002004404000200040000000049009280002000000040000000000800020048000042000002000881002000004000100004000000000284000200000000082000020500000000000080000100800004000000000000000c000010000000000000002040100404000000100000100000004000000400801000004000100080000010000002000000000cc0000040440000800000000000020080018000a0400000200000000000000022000000080000000091000000000000001000000040000000000400000000200200202081000402080040000000000802000000080000480100480200000000000020000018040201020000000000000000000000000058400000000000020000000008000420001000000000040010108080020000000010801000101000002400000000000080000000000010004000000004000808000000000010000000000000100200400000002020000000000000000000000000100000000000000000080000000000000000000600000004000000000000000000000200000008100040000500000400008000090410800000002100000100000000000020000000000000400000c00000000080000000020000000100400040000001000000000000000010004010000400000000000001001420000000210002080100018000000000000850010008a000000000400010040010004000000001000100000004000441000000028000041000000601008400000004000000000009000000000000004011000000000210002010028000400000600404001020002000800000010020000000000040000000c0000000080020001000008000000100000000100080000000400000000001000000000800000080000000000000000000000000002020000042000204100004800008000000000000080008000000020010021010000000000202101000020010010000000840102000000000800000000000000000020000000020000000000000010280400000000000000000000080200000a010002 (((1 * n1 + 1 * n2) % 2) * 4200 + ((1844 * n0 + 1493 * n1 + 2540 * n2 + 1 * n3) % 4200))
  let filt_27 (n0 n1 n2 n3 : ℕ) : Bool :=
      Nat.testBit
      0x4400008020022088848000000000200010404800801000144208001400000040030010000220801020000400200200000020c009800004800004028041100000c0014020400021000000104140414e00080221000000000800200000000080198010004020080008002020000002200000000084000000000000000000400850082028880010088000120100028000000024008400082000000020004220600100a000a2020050000081000081810a000000010280421000001001000040080084000409034011108000000020000000002462080000000000010041080a008020000024002000000502021040000400810180001029000c422881100004000011800000000400000900000000004000400000000010140041200000000000004010000000000000004020100024001400200804008040002200000040001081000000000014002040000000000000002a081028911000001000080000810004110100242001440001000080000240000022200500004048020100510008010000000820200808006000802002008002000040100041014010080240400014008880000204000020000021845000048090110000002000004000000001012281030a0000800000000000008200000000000010210000400000000003002004020d0000000000010280401000000001010040400020000040009000142800040400204002400000200010008000100000003020004422010000c02200120000001010000400004000000000000000000000000020820200000001000000000388c4000000020480000103211101000220000420068040000401000003e0402800342200080810100010200001404820a004119000008c4000020000408000002000200000102900540800012201010202000201402a400020100000a60000040000000000a80000000000000002008040000013000200000000080a00000800188802200e10015003800000000000000040002000001840200404002041003a00608000000910800400008100210008000018004000000420082044000100200041410088120040000004020084008020000400 (((3909 * n0 + 3766 * n1 + 5667 * n2 + 5700 * n3) % 6300)) && Nat.testBit 0x2c462e8a1f8c2170099001a078094201002020a100120112a308b4053b1cdc022b4aae8ee69 (((3 * n0 + 278 * n1 + 295 * n2 + 10 * n3) % 300))
  have step0 : ∀ (hp00 hp01 hp02 hp03 hp11 hp12 hp13 hp22 hp23 hp33 hn00 hn01 hn02 hn03 hn11 hn12
      hn13 hn22 hn23 hn33 : ℕ)
      (c01 c02 c03 c12 c13 c23 : ℤ) (pad1 pad2 pad3 P1 P2 P3 s_idx max_d0 max_d1 max_d2 : ℕ),
      (0 < s_idx ∧ 0 < hn00 ∧ 0 < hn11 ∧ 0 < hn22 ∧ 0 < hn33 ∧
       hn00 ≤ 16384 ∧ hn11 ≤ 16384 ∧ hn22 ≤ 16384 ∧
       pad1 = P1 * hn11 ∧ pad2 = P1 * hn12 + P2 * hn22 ∧ pad3 = P1 * hn13 + P2 * hn23 + P3 * hn33 ∧
       (16383 + (s_idx - 1) * hp00) / hn00 ≤ max_d0 ∧ max_d0 * hn01 ≤ pad1 ∧
       (16383 + (s_idx - 1) * hp01 + pad1) / hn11 ≤ max_d1 ∧ max_d0 * hn02 + max_d1 * hn12 ≤ pad2 ∧
       (16383 + (s_idx - 1) * hp02 + pad2) / hn22 ≤ max_d2 ∧ max_d0 * hn03 + max_d1 * hn13 +
         max_d2 * hn23 ≤ pad3) →
      ((hn00 : ℤ) = (s_idx : ℤ) * (hp00 : ℤ) ∧ (hn01 : ℤ) = (s_idx : ℤ) * (hp01 : ℤ) +
        c01 * (hp11 : ℤ) ∧ (hn02 : ℤ) = (s_idx : ℤ) * (hp02 : ℤ) + c01 * (hp12 : ℤ) +
        c02 * (hp22 : ℤ) ∧ (hn03 : ℤ) = (s_idx : ℤ) * (hp03 : ℤ) + c01 * (hp13 : ℤ) +
        c02 * (hp23 : ℤ) + c03 * (hp33 : ℤ) ∧ (hn11 : ℤ) = (hp11 : ℤ) ∧ (hn12 : ℤ) =
        (hp12 : ℤ) + c12 * (hp22 : ℤ) ∧ (hn13 : ℤ) = (hp13 : ℤ) + c12 * (hp23 : ℤ) +
        c13 * (hp33 : ℤ) ∧ (hn22 : ℤ) = (hp22 : ℤ) ∧ (hn23 : ℤ) =
        (hp23 : ℤ) + c23 * (hp33 : ℤ) ∧ (hn33 : ℤ) = (hp33 : ℤ)) →
      ∀ (filt : ℕ → ℕ → ℕ → ℕ → Bool) (xs : List ℕ),
      HNF hp00 hp01 hp02 hp03 hp11 hp12 hp13 hp22 hp23 hp33 xs →
      (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
        m 0 = (n0 : ℤ) + qd0 * (hn00 : ℤ) → m 1 = (n1 : ℤ) + qd0 * (hn01 : ℤ) + qd1 * (hn11 : ℤ) →
        m 2 = (n2 : ℤ) + qd0 * (hn02 : ℤ) + qd1 * (hn12 : ℤ) + qd2 * (hn22 : ℤ) →
        m 3 = (n3 : ℤ) + qd0 * (hn03 : ℤ) + qd1 * (hn13 : ℤ) + qd2 * (hn23 : ℤ) + qd3 * (hn33 : ℤ) →
        filt n0 n1 n2 n3 = true) →
      HNF hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33 (stepH hp00 hp01 hp02 hp03 hn00 hn01
        hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33 pad1 pad2 pad3 s_idx filt xs) := by
    clear * - htrans_gen hdiv_lt
    intro hp00 hp01 hp02 hp03 hp11 hp12 hp13 hp22 hp23 hp33 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22
      hn23 hn33 c01 c02 c03 c12 c13 c23 pad1 pad2 pad3 P1 P2 P3 s_idx max_d0 max_d1 max_d2 hbnds
      hmat filt xs hs hfilt
    rcases hmat with ⟨e00, e01, e02, e03, e11, e12, e13, e22, e23, e33⟩
    rcases hs with ⟨r0, r1, r2, r3, hr0_lt, hr1_lt, hr2_lt, hrmem, q0, q1, q2, q3, hm0, hm1, hm2,
        hm3⟩
    let num : ℤ := q0; have hnum_d : num = q0 := rfl
    let qp0 : ℤ := num / (s_idx : ℤ); let t : ℕ := (num % (s_idx : ℤ)).toNat
    rcases hdiv_lt num s_idx hbnds.1 with ⟨ht_lt, _, hnum_eq⟩
    have hnum_eq' : num = (s_idx : ℤ) * qp0 + (t : ℤ) := hnum_eq
    have hq0_eq : q0 = (s_idx : ℤ) * qp0 + (t : ℤ) := by rw [← hnum_d]; exact hnum_eq'
    let qp1 : ℤ := q1 - qp0 * c01; have hqp1_d : qp1 = q1 - qp0 * c01 := rfl
    have hq1_eq : q1 = qp1 + (qp0 * c01) := by linear_combination -hqp1_d
    let qp2 : ℤ := q2 - qp0 * c02 - qp1 * c12; have hqp2_d : qp2 = q2 - qp0 * c02 - qp1 * c12 := rfl
    have hq2_eq : q2 = qp2 + (qp0 * c02 + qp1 * c12) := by linear_combination -hqp2_d
    let qp3 : ℤ := q3 - qp0 * c03 - qp1 * c13 - qp2 * c23; have hqp3_d : qp3 =
        q3 - qp0 * c03 - qp1 * c13 - qp2 * c23 := rfl
    have hq3_eq : q3 = qp3 + (qp0 * c03 + qp1 * c13 + qp2 * c23) := by linear_combination -hqp3_d
    have hcm0 : m 0 = ((r0 + t * hp00 : ℕ) : ℤ) + qp0 * (hn00 : ℤ) := by
      rw [hm0, hq0_eq, e00]; push_cast; ring
    have hcm1 : m 1 = ((r1 + t * hp01 : ℕ) : ℤ) + qp0 * (hn01 : ℤ) + qp1 * (hn11 : ℤ) := by
      rw [hm1, hq0_eq, hq1_eq, e01, e11]; push_cast; ring
    have hcm2 : m 2 = ((r2 + t * hp02 : ℕ) : ℤ) + qp0 * (hn02 : ℤ) + qp1 * (hn12 : ℤ) +
        qp2 * (hn22 : ℤ) := by rw [hm2, hq0_eq, hq1_eq, hq2_eq, e02, e12, e22]; push_cast; ring
    have hcm3 : m 3 = ((r3 + t * hp03 : ℕ) : ℤ) + qp0 * (hn03 : ℤ) + qp1 * (hn13 : ℤ) +
        qp2 * (hn23 : ℤ) + qp3 * (hn33 : ℤ) := by
          rw [hm3, hq0_eq, hq1_eq, hq2_eq, hq3_eq, e03, e13, e23, e33]; push_cast; ring
    exact htrans_gen hp00 hp01 hp02 hp03 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33 pad1 pad2
        pad3 P1 P2 P3 s_idx max_d0 max_d1 max_d2 hbnds filt r0 r1 r2 r3 hr0_lt hr1_lt hr2_lt t ht_lt
        xs hrmem qp0 qp1 qp2 qp3 hcm0 hcm1 hcm2 hcm3 hfilt
  have step1 : ∀ (hp00 hp01 hp02 hp03 hp11 hp12 hp13 hp22 hp23 hp33 hn00 hn01 hn02 hn03 hn11 hn12
      hn13 hn22 hn23 hn33 : ℕ)
      (c01 c02 c03 c12 c13 c23 : ℤ) (pad1 pad2 pad3 P1 P2 P3 s_idx max_d0 max_d1 max_d2 : ℕ),
      (0 < s_idx ∧ 0 < hn00 ∧ 0 < hn11 ∧ 0 < hn22 ∧ 0 < hn33 ∧
       hn00 ≤ 16384 ∧ hn11 ≤ 16384 ∧ hn22 ≤ 16384 ∧
       pad1 = P1 * hn11 ∧ pad2 = P1 * hn12 + P2 * hn22 ∧ pad3 = P1 * hn13 + P2 * hn23 + P3 * hn33 ∧
       (16383 + (s_idx - 1) * 0) / hn00 ≤ max_d0 ∧ max_d0 * hn01 ≤ pad1 ∧
       (16383 + (s_idx - 1) * hp11 + pad1) / hn11 ≤ max_d1 ∧ max_d0 * hn02 + max_d1 * hn12 ≤ pad2 ∧
       (16383 + (s_idx - 1) * hp12 + pad2) / hn22 ≤ max_d2 ∧ max_d0 * hn03 + max_d1 * hn13 +
         max_d2 * hn23 ≤ pad3) →
      ((hn00 : ℤ) = (hp00 : ℤ) ∧ (hn01 : ℤ) = (hp01 : ℤ) + c01 * (hp11 : ℤ) ∧ (hn02 : ℤ) =
        (hp02 : ℤ) + c01 * (hp12 : ℤ) + c02 * (hp22 : ℤ) ∧ (hn03 : ℤ) =
        (hp03 : ℤ) + c01 * (hp13 : ℤ) + c02 * (hp23 : ℤ) + c03 * (hp33 : ℤ) ∧ (hn11 : ℤ) =
        (s_idx : ℤ) * (hp11 : ℤ) ∧ (hn12 : ℤ) = (s_idx : ℤ) * (hp12 : ℤ) +
        c12 * (hp22 : ℤ) ∧ (hn13 : ℤ) = (s_idx : ℤ) * (hp13 : ℤ) + c12 * (hp23 : ℤ) +
        c13 * (hp33 : ℤ) ∧ (hn22 : ℤ) = (hp22 : ℤ) ∧ (hn23 : ℤ) =
        (hp23 : ℤ) + c23 * (hp33 : ℤ) ∧ (hn33 : ℤ) = (hp33 : ℤ)) →
      ∀ (filt : ℕ → ℕ → ℕ → ℕ → Bool) (xs : List ℕ),
      HNF hp00 hp01 hp02 hp03 hp11 hp12 hp13 hp22 hp23 hp33 xs →
      (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
        m 0 = (n0 : ℤ) + qd0 * (hn00 : ℤ) → m 1 = (n1 : ℤ) + qd0 * (hn01 : ℤ) + qd1 * (hn11 : ℤ) →
        m 2 = (n2 : ℤ) + qd0 * (hn02 : ℤ) + qd1 * (hn12 : ℤ) + qd2 * (hn22 : ℤ) →
        m 3 = (n3 : ℤ) + qd0 * (hn03 : ℤ) + qd1 * (hn13 : ℤ) + qd2 * (hn23 : ℤ) + qd3 * (hn33 : ℤ) →
        filt n0 n1 n2 n3 = true) →
      HNF hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33 (stepH 0 hp11 hp12 hp13 hn00 hn01 hn02
        hn03 hn11 hn12 hn13 hn22 hn23 hn33 pad1 pad2 pad3 s_idx filt xs) := by
    clear * - htrans_gen hdiv_lt
    intro hp00 hp01 hp02 hp03 hp11 hp12 hp13 hp22 hp23 hp33 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22
      hn23 hn33 c01 c02 c03 c12 c13 c23 pad1 pad2 pad3 P1 P2 P3 s_idx max_d0 max_d1 max_d2 hbnds
      hmat filt xs hs hfilt
    rcases hmat with ⟨e00, e01, e02, e03, e11, e12, e13, e22, e23, e33⟩
    rcases hs with ⟨r0, r1, r2, r3, hr0_lt, hr1_lt, hr2_lt, hrmem, q0, q1, q2, q3, hm0, hm1, hm2,
        hm3⟩
    let num : ℤ := q1 - q0 * c01; have hnum_d : num = q1 - q0 * c01 := rfl
    let qp1 : ℤ := num / (s_idx : ℤ); let t : ℕ := (num % (s_idx : ℤ)).toNat
    rcases hdiv_lt num s_idx hbnds.1 with ⟨ht_lt, _, hnum_eq⟩
    have hnum_eq' : num = (s_idx : ℤ) * qp1 + (t : ℤ) := hnum_eq
    have hq1_eq : q1 = (s_idx : ℤ) * qp1 + (t : ℤ) + (q0 * c01) := by
      linear_combination hnum_eq' - hnum_d
    let qp2 : ℤ := q2 - q0 * c02 - qp1 * c12; have hqp2_d : qp2 = q2 - q0 * c02 - qp1 * c12 := rfl
    have hq2_eq : q2 = qp2 + (q0 * c02 + qp1 * c12) := by linear_combination -hqp2_d
    let qp3 : ℤ := q3 - q0 * c03 - qp1 * c13 - qp2 * c23; have hqp3_d : qp3 =
        q3 - q0 * c03 - qp1 * c13 - qp2 * c23 := rfl
    have hq3_eq : q3 = qp3 + (q0 * c03 + qp1 * c13 + qp2 * c23) := by linear_combination -hqp3_d
    have hcm0 : m 0 = ((r0 + t * 0 : ℕ) : ℤ) + q0 * (hn00 : ℤ) := by rw [hm0, e00]; push_cast; ring
    have hcm1 : m 1 = ((r1 + t * hp11 : ℕ) : ℤ) + q0 * (hn01 : ℤ) + qp1 * (hn11 : ℤ) := by
      rw [hm1, hq1_eq, e01, e11]; push_cast; ring
    have hcm2 : m 2 = ((r2 + t * hp12 : ℕ) : ℤ) + q0 * (hn02 : ℤ) + qp1 * (hn12 : ℤ) +
        qp2 * (hn22 : ℤ) := by rw [hm2, hq1_eq, hq2_eq, e02, e12, e22]; push_cast; ring
    have hcm3 : m 3 = ((r3 + t * hp13 : ℕ) : ℤ) + q0 * (hn03 : ℤ) + qp1 * (hn13 : ℤ) +
        qp2 * (hn23 : ℤ) + qp3 * (hn33 : ℤ) := by
          rw [hm3, hq1_eq, hq2_eq, hq3_eq, e03, e13, e23, e33]; push_cast; ring
    exact htrans_gen 0 hp11 hp12 hp13 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33 pad1 pad2
        pad3 P1 P2 P3 s_idx max_d0 max_d1 max_d2 hbnds filt r0 r1 r2 r3 hr0_lt hr1_lt hr2_lt t ht_lt
        xs hrmem q0 qp1 qp2 qp3 hcm0 hcm1 hcm2 hcm3 hfilt
  have step2 : ∀ (hp00 hp01 hp02 hp03 hp11 hp12 hp13 hp22 hp23 hp33 hn00 hn01 hn02 hn03 hn11 hn12
      hn13 hn22 hn23 hn33 : ℕ)
      (c01 c02 c03 c12 c13 c23 : ℤ) (pad1 pad2 pad3 P1 P2 P3 s_idx max_d0 max_d1 max_d2 : ℕ),
      (0 < s_idx ∧ 0 < hn00 ∧ 0 < hn11 ∧ 0 < hn22 ∧ 0 < hn33 ∧
       hn00 ≤ 16384 ∧ hn11 ≤ 16384 ∧ hn22 ≤ 16384 ∧
       pad1 = P1 * hn11 ∧ pad2 = P1 * hn12 + P2 * hn22 ∧ pad3 = P1 * hn13 + P2 * hn23 + P3 * hn33 ∧
       (16383 + (s_idx - 1) * 0) / hn00 ≤ max_d0 ∧ max_d0 * hn01 ≤ pad1 ∧
       (16383 + (s_idx - 1) * 0 + pad1) / hn11 ≤ max_d1 ∧ max_d0 * hn02 + max_d1 * hn12 ≤ pad2 ∧
       (16383 + (s_idx - 1) * hp22 + pad2) / hn22 ≤ max_d2 ∧ max_d0 * hn03 + max_d1 * hn13 +
         max_d2 * hn23 ≤ pad3) →
      ((hn00 : ℤ) = (hp00 : ℤ) ∧ (hn01 : ℤ) = (hp01 : ℤ) ∧ (hn02 : ℤ) =
        (hp02 : ℤ) + c02 * (hp22 : ℤ) ∧ (hn03 : ℤ) = (hp03 : ℤ) + c02 * (hp23 : ℤ) +
        c03 * (hp33 : ℤ) ∧ (hn11 : ℤ) = (hp11 : ℤ) ∧ (hn12 : ℤ) =
        (hp12 : ℤ) + c12 * (hp22 : ℤ) ∧ (hn13 : ℤ) = (hp13 : ℤ) + c12 * (hp23 : ℤ) +
        c13 * (hp33 : ℤ) ∧ (hn22 : ℤ) = (s_idx : ℤ) * (hp22 : ℤ) ∧ (hn23 : ℤ) =
        (s_idx : ℤ) * (hp23 : ℤ) + c23 * (hp33 : ℤ) ∧ (hn33 : ℤ) = (hp33 : ℤ)) →
      ∀ (filt : ℕ → ℕ → ℕ → ℕ → Bool) (xs : List ℕ),
      HNF hp00 hp01 hp02 hp03 hp11 hp12 hp13 hp22 hp23 hp33 xs →
      (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
        m 0 = (n0 : ℤ) + qd0 * (hn00 : ℤ) → m 1 = (n1 : ℤ) + qd0 * (hn01 : ℤ) + qd1 * (hn11 : ℤ) →
        m 2 = (n2 : ℤ) + qd0 * (hn02 : ℤ) + qd1 * (hn12 : ℤ) + qd2 * (hn22 : ℤ) →
        m 3 = (n3 : ℤ) + qd0 * (hn03 : ℤ) + qd1 * (hn13 : ℤ) + qd2 * (hn23 : ℤ) + qd3 * (hn33 : ℤ) →
        filt n0 n1 n2 n3 = true) →
      HNF hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33 (stepH 0 0 hp22 hp23 hn00 hn01 hn02 hn03
        hn11 hn12 hn13 hn22 hn23 hn33 pad1 pad2 pad3 s_idx filt xs) := by
    clear * - htrans_gen hdiv_lt
    intro hp00 hp01 hp02 hp03 hp11 hp12 hp13 hp22 hp23 hp33 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22
      hn23 hn33 c01 c02 c03 c12 c13 c23 pad1 pad2 pad3 P1 P2 P3 s_idx max_d0 max_d1 max_d2 hbnds
      hmat filt xs hs hfilt
    rcases hmat with ⟨e00, e01, e02, e03, e11, e12, e13, e22, e23, e33⟩
    rcases hs with ⟨r0, r1, r2, r3, hr0_lt, hr1_lt, hr2_lt, hrmem, q0, q1, q2, q3, hm0, hm1, hm2,
        hm3⟩
    let num : ℤ := q2 - q0 * c02 - q1 * c12; have hnum_d : num = q2 - q0 * c02 - q1 * c12 := rfl
    let qp2 : ℤ := num / (s_idx : ℤ); let t : ℕ := (num % (s_idx : ℤ)).toNat
    rcases hdiv_lt num s_idx hbnds.1 with ⟨ht_lt, _, hnum_eq⟩
    have hnum_eq' : num = (s_idx : ℤ) * qp2 + (t : ℤ) := hnum_eq
    have hq2_eq : q2 = (s_idx : ℤ) * qp2 + (t : ℤ) + (q0 * c02 + q1 * c12) := by
      linear_combination hnum_eq' - hnum_d
    let qp3 : ℤ := q3 - q0 * c03 - q1 * c13 - qp2 * c23; have hqp3_d : qp3 =
        q3 - q0 * c03 - q1 * c13 - qp2 * c23 := rfl
    have hq3_eq : q3 = qp3 + (q0 * c03 + q1 * c13 + qp2 * c23) := by linear_combination -hqp3_d
    have hcm0 : m 0 = ((r0 + t * 0 : ℕ) : ℤ) + q0 * (hn00 : ℤ) := by rw [hm0, e00]; push_cast; ring
    have hcm1 : m 1 = ((r1 + t * 0 : ℕ) : ℤ) + q0 * (hn01 : ℤ) + q1 * (hn11 : ℤ) := by
      rw [hm1, e01, e11]; push_cast; ring
    have hcm2 : m 2 = ((r2 + t * hp22 : ℕ) : ℤ) + q0 * (hn02 : ℤ) + q1 * (hn12 : ℤ) +
        qp2 * (hn22 : ℤ) := by rw [hm2, hq2_eq, e02, e12, e22]; push_cast; ring
    have hcm3 : m 3 = ((r3 + t * hp23 : ℕ) : ℤ) + q0 * (hn03 : ℤ) + q1 * (hn13 : ℤ) +
        qp2 * (hn23 : ℤ) + qp3 * (hn33 : ℤ) := by
          rw [hm3, hq2_eq, hq3_eq, e03, e13, e23, e33]; push_cast; ring
    exact htrans_gen 0 0 hp22 hp23 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33 pad1 pad2 pad3
        P1 P2 P3 s_idx max_d0 max_d1 max_d2 hbnds filt r0 r1 r2 r3 hr0_lt hr1_lt hr2_lt t ht_lt xs
        hrmem q0 q1 qp2 qp3 hcm0 hcm1 hcm2 hcm3 hfilt
  have step3 : ∀ (hp00 hp01 hp02 hp03 hp11 hp12 hp13 hp22 hp23 hp33 hn00 hn01 hn02 hn03 hn11 hn12
      hn13 hn22 hn23 hn33 : ℕ)
      (c01 c02 c03 c12 c13 c23 : ℤ) (pad1 pad2 pad3 P1 P2 P3 s_idx max_d0 max_d1 max_d2 : ℕ),
      (0 < s_idx ∧ 0 < hn00 ∧ 0 < hn11 ∧ 0 < hn22 ∧ 0 < hn33 ∧
       hn00 ≤ 16384 ∧ hn11 ≤ 16384 ∧ hn22 ≤ 16384 ∧
       pad1 = P1 * hn11 ∧ pad2 = P1 * hn12 + P2 * hn22 ∧ pad3 = P1 * hn13 + P2 * hn23 + P3 * hn33 ∧
       (16383 + (s_idx - 1) * 0) / hn00 ≤ max_d0 ∧ max_d0 * hn01 ≤ pad1 ∧
       (16383 + (s_idx - 1) * 0 + pad1) / hn11 ≤ max_d1 ∧ max_d0 * hn02 + max_d1 * hn12 ≤ pad2 ∧
       (16383 + (s_idx - 1) * 0 + pad2) / hn22 ≤ max_d2 ∧ max_d0 * hn03 + max_d1 * hn13 +
         max_d2 * hn23 ≤ pad3) →
      ((hn00 : ℤ) = (hp00 : ℤ) ∧ (hn01 : ℤ) = (hp01 : ℤ) ∧ (hn02 : ℤ) = (hp02 : ℤ) ∧ (hn03 : ℤ) =
        (hp03 : ℤ) + c03 * (hp33 : ℤ) ∧ (hn11 : ℤ) = (hp11 : ℤ) ∧ (hn12 : ℤ) =
        (hp12 : ℤ) ∧ (hn13 : ℤ) = (hp13 : ℤ) + c13 * (hp33 : ℤ) ∧ (hn22 : ℤ) =
        (hp22 : ℤ) ∧ (hn23 : ℤ) = (hp23 : ℤ) + c23 * (hp33 : ℤ) ∧ (hn33 : ℤ) =
        (s_idx : ℤ) * (hp33 : ℤ)) →
      ∀ (filt : ℕ → ℕ → ℕ → ℕ → Bool) (xs : List ℕ),
      HNF hp00 hp01 hp02 hp03 hp11 hp12 hp13 hp22 hp23 hp33 xs →
      (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
        m 0 = (n0 : ℤ) + qd0 * (hn00 : ℤ) → m 1 = (n1 : ℤ) + qd0 * (hn01 : ℤ) + qd1 * (hn11 : ℤ) →
        m 2 = (n2 : ℤ) + qd0 * (hn02 : ℤ) + qd1 * (hn12 : ℤ) + qd2 * (hn22 : ℤ) →
        m 3 = (n3 : ℤ) + qd0 * (hn03 : ℤ) + qd1 * (hn13 : ℤ) + qd2 * (hn23 : ℤ) + qd3 * (hn33 : ℤ) →
        filt n0 n1 n2 n3 = true) →
      HNF hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33 (stepH 0 0 0 hp33 hn00 hn01 hn02 hn03
        hn11 hn12 hn13 hn22 hn23 hn33 pad1 pad2 pad3 s_idx filt xs) := by
    clear * - htrans_gen hdiv_lt
    intro hp00 hp01 hp02 hp03 hp11 hp12 hp13 hp22 hp23 hp33 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22
      hn23 hn33 c01 c02 c03 c12 c13 c23 pad1 pad2 pad3 P1 P2 P3 s_idx max_d0 max_d1 max_d2 hbnds
      hmat filt xs hs hfilt
    rcases hmat with ⟨e00, e01, e02, e03, e11, e12, e13, e22, e23, e33⟩
    rcases hs with ⟨r0, r1, r2, r3, hr0_lt, hr1_lt, hr2_lt, hrmem, q0, q1, q2, q3, hm0, hm1, hm2,
        hm3⟩
    let num : ℤ := q3 - q0 * c03 - q1 * c13 - q2 * c23; have hnum_d : num =
        q3 - q0 * c03 - q1 * c13 - q2 * c23 := rfl
    let qp3 : ℤ := num / (s_idx : ℤ); let t : ℕ := (num % (s_idx : ℤ)).toNat
    rcases hdiv_lt num s_idx hbnds.1 with ⟨ht_lt, _, hnum_eq⟩
    have hnum_eq' : num = (s_idx : ℤ) * qp3 + (t : ℤ) := hnum_eq
    have hq3_eq : q3 = (s_idx : ℤ) * qp3 + (t : ℤ) + (q0 * c03 + q1 * c13 + q2 * c23) := by
      linear_combination hnum_eq' - hnum_d
    have hcm0 : m 0 = ((r0 + t * 0 : ℕ) : ℤ) + q0 * (hn00 : ℤ) := by rw [hm0, e00]; push_cast; ring
    have hcm1 : m 1 = ((r1 + t * 0 : ℕ) : ℤ) + q0 * (hn01 : ℤ) + q1 * (hn11 : ℤ) := by
      rw [hm1, e01, e11]; push_cast; ring
    have hcm2 : m 2 = ((r2 + t * 0 : ℕ) : ℤ) + q0 * (hn02 : ℤ) + q1 * (hn12 : ℤ) +
        q2 * (hn22 : ℤ) := by rw [hm2, e02, e12, e22]; push_cast; ring
    have hcm3 : m 3 = ((r3 + t * hp33 : ℕ) : ℤ) + q0 * (hn03 : ℤ) + q1 * (hn13 : ℤ) +
        q2 * (hn23 : ℤ) + qp3 * (hn33 : ℤ) := by
          rw [hm3, hq3_eq, e03, e13, e23, e33]; push_cast; ring
    exact htrans_gen 0 0 0 hp33 hn00 hn01 hn02 hn03 hn11 hn12 hn13 hn22 hn23 hn33 pad1 pad2 pad3 P1
        P2 P3 s_idx max_d0 max_d1 max_d2 hbnds filt r0 r1 r2 r3 hr0_lt hr1_lt hr2_lt t ht_lt xs
        hrmem q0 q1 q2 qp3 hcm0 hcm1 hcm2 hcm3 hfilt
  let xs_0 : List Nat := [4398046511104]
  have hst_0 : HNF 2 0 0 0 2 0 0 2 0 2 xs_0 := by
    have hzm : ∀ (z : ℤ) (b : ZMod 2), (z : ZMod 2) = b → (z % 2).toNat = b.val := by
      clear * -; intro z b hzb
      have hnn := Int.emod_nonneg z (by decide : (2 : ℤ) ≠ 0)
      have hca := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod z 2
      have hcast : (((z % 2).toNat : ℕ) : ZMod 2) = b := by
        rw [← hzb]
        have hz' : z = 2 * (z / 2) + ((z % 2).toNat : ℤ) := by linarith only [hdiv, hca]
        have h20 : (2 : ZMod 2) = 0 := by decide
        have htmp : (((z % 2).toNat : ℕ) : ZMod 2) = ((2 * (z / 2) +
            ((z % 2).toNat : ℤ) : ℤ) : ZMod 2) := by push_cast; rw [h20, zero_mul, zero_add]
        rw [← hz'] at htmp; exact htmp
      have hlt2 : (z % 2).toNat < 2 := by
        have := Int.emod_lt_of_pos z (by decide : (0 : ℤ) < 2); omega
      rw [← hcast, ZMod.val_natCast_of_lt hlt2]
    rcases hdiv_lt (m 0) 2 (by decide) with ⟨_, _, hq0⟩
    have e0 : (m 0 % 2).toNat = 0 := hzm (m 0) (0 : ZMod 2) (congrFun hmod2 0)
    push_cast at hq0; rw [e0] at hq0; push_cast at hq0
    rcases hdiv_lt (m 1) 2 (by decide) with ⟨_, _, hq1⟩
    have e1 : (m 1 % 2).toNat = 0 := hzm (m 1) (0 : ZMod 2) (congrFun hmod2 1)
    push_cast at hq1; rw [e1] at hq1; push_cast at hq1
    rcases hdiv_lt (m 2) 2 (by decide) with ⟨_, _, hq2⟩
    have e2 : (m 2 % 2).toNat = 0 := hzm (m 2) (0 : ZMod 2) (congrFun hmod2 2)
    push_cast at hq2; rw [e2] at hq2; push_cast at hq2
    rcases hdiv_lt (m 3) 2 (by decide) with ⟨_, _, hq3⟩
    have e3 : (m 3 % 2).toNat = 1 := hzm (m 3) (1 : ZMod 2) (congrFun hmod2 3)
    push_cast at hq3; rw [e3] at hq3; push_cast at hq3
    refine ⟨0, 0, 0, 1, by
        decide, by
            decide, by
                decide, List.mem_cons_self, m 0 / 2, m 1 / 2, m 2 / 2, m 3 / 2, by
                    push_cast; linarith only [hq0], by
                        push_cast; linarith only [hq1], by
                            push_cast; linarith only [hq2], by push_cast; linarith only [hq3]⟩
  let inFin (pk : Nat) : Bool :=
      Nat.beq pk 4398046511104 || Nat.beq pk 27712091169691804 || Nat.beq pk 55410987993399296
  have hfin_all : ∃ r0 r1 r2 r3 : ℕ, r0 < 16384 ∧ r1 < 16384 ∧ r2 < 16384 ∧
      inFin (r0 + 16384 * (r1 + 16384 * (r2 + 16384 * r3))) = true ∧
      ∃ q0 q1 q2 q3 : ℤ, m 0 = (r0 : ℤ) + q0 * 12600 ∧ m 1 = (r1 : ℤ) + q0 * 0 + q1 * 12600 ∧ m 2 =
        (r2 : ℤ) + q0 * 0 + q1 * 0 + q2 * 12600 ∧ m 3 = (r3 : ℤ) + q0 * 0 + q1 * 0 + q2 * 0 +
        q3 * 12600 := by
    have hrest : ∀ br : List ℕ,
        (@List.rec ℕ (fun _ => Bool) true (fun pk _ ih => inFin pk && ih) (stepH 2520 5040 2520 0
        12600 0 0 0 12600 0 0 12600 0 12600 0 0 0 5 filt_27 (stepH 0 2520 7560 0 2520 5040 2520 0
        12600 0 0 12600 0 12600 37800 25200 0 5 filt_26 (stepH 0 0 2520 0 2520 0 0 0 2520 7560 0
        12600 0 12600 0 50400 0 5 filt_25 (stepH 0 1260 1260 0 2520 0 0 0 2520 0 0 2520 0 12600 0 0
        0 2 filt_24 (stepH 1260 0 1260 0 2520 0 0 0 1260 1260 0 2520 0 12600 0 17640 0 2 filt_23
        (stepH 0 0 1260 6300 1260 0 1260 0 1260 1260 0 2520 0 12600 0 32760 0 2 filt_22 (stepH 180
        900 900 9900 1260 0 0 6300 1260 0 6300 1260 6300 12600 0 0 302400 7 filt_21 (stepH 0 180 540
        9000 180 900 900 9900 1260 0 6300 1260 6300 12600 81900 81900 2721600 7 filt_20 (stepH 0 0
        180 8100 180 0 720 2700 180 540 9000 1260 6300 12600 0 114660 2299500 7 filt_19 (stepH 0 0 0
        1800 180 0 0 8100 180 0 9900 180 8100 12600 0 0 2381400 7 filt_18 (stepH 36 0 36 720 180 0 0
        900 180 0 900 180 900 1800 0 0 246600 5 filt_17 (stepH 0 0 0 360 36 0 36 720 180 0 900 180
        900 1800 0 16380 656100 5 filt_16 (stepH 0 36 144 324 36 0 36 0 180 0 180 180 180 360 0
        16380 66060 5 filt_15 (stepH 0 0 36 180 36 0 36 0 36 144 324 180 180 360 0 81900 327780 5
        filt_14 (stepH 0 0 0 72 36 0 0 180 36 0 324 36 180 360 0 0 311400 5 filt_13 (stepH 12 0 24
        12 36 0 0 36 36 0 36 36 36 72 0 0 49176 3 filt_12 (stepH 6 18 30 6 12 0 24 12 36 0 36 36 36
        72 0 32760 114696 2 filt_11 (stepH 0 0 0 36 6 18 30 6 36 0 36 36 36 72 49140 81900 311256 2
        filt_10 (stepH 0 0 0 18 6 18 30 6 36 0 0 36 0 36 49140 81900 16380 2 filt_9 (stepH 0 0 18 0
        6 18 30 6 36 0 0 36 0 18 49140 81900 16380 2 filt_8 (stepH 0 18 0 0 6 18 12 6 36 0 0 18 0 18
        49140 32760 16380 2 filt_7 (stepH 2 0 10 8 6 0 12 6 18 0 0 18 0 18 0 32778 16398 3 filt_6
        (stepH 0 6 12 6 2 0 10 8 18 0 0 18 0 18 0 81918 65538 3 filt_5 (stepH 0 2 4 14 2 0 10 8 6 12
        6 18 0 18 0 114696 81918 3 filt_4 (stepH 0 0 6 0 2 0 10 8 2 4 14 18 0 18 0 114678 180216 3
        filt_3 (stepH 0 0 2 12 2 0 4 8 2 4 14 6 0 18 0 65532 180216 3 filt_2 (stepH 0 0 0 6 2 0 0 2
        2 0 8 2 12 18 0 0 180216 3 filt_1 (stepH 0 0 0 2 2 0 0 2 2 0 2 2 0 6 0 0 32766 3 filt_0
        br)))))))))))))))))))))))))))) = true) →
        HNF 2 0 0 0 2 0 0 2 0 2 br →
        ∃ s0 s1 s2 s3 : ℕ, s0 < 16384 ∧ s1 < 16384 ∧ s2 < 16384 ∧ inFin (s0 + 16384 * (s1 +
          16384 * (s2 + 16384 * s3))) = true ∧
        ∃ p0 p1 p2 p3 : ℤ, m 0 = (s0 : ℤ) + p0 * 12600 ∧ m 1 = (s1 : ℤ) + p0 * 0 +
          p1 * 12600 ∧ m 2 = (s2 : ℤ) + p0 * 0 + p1 * 0 + p2 * 12600 ∧ m 3 =
          (s3 : ℤ) + p0 * 0 + p1 * 0 + p2 * 0 + p3 * 12600 := by
      intro br hok hb0
      let xs_1 : List ℕ := stepH 0 0 0 2 2 0 0 2 2 0 2 2 0 6 0 0 32766 3 filt_0 br
      have hst_1 : HNF 2 0 0 2 2 0 2 2 0 6 xs_1 :=
          step3 2 0 0 0 2 0 0 2 0 2 2 0 0 2 2 0 2 2 0 6 (0) (0) (1) (0) (1) (0) 0 0 32766 0 0 5461 3
          8191 8191 8191 (by decide) (by decide) filt_0 br hb0 hfilt_0
      let xs_2 : List ℕ := stepH 0 0 0 6 2 0 0 2 2 0 8 2 12 18 0 0 180216 3 filt_1 xs_1
      have hst_2 : HNF 2 0 0 2 2 0 8 2 12 18 xs_2 :=
          step3 2 0 0 2 2 0 2 2 0 6 2 0 0 2 2 0 8 2 12 18 (0) (0) (0) (0) (1) (2) 0 0 180216 0 0
          10012 3 8191 8191 8191 (by decide) (by decide) filt_1 xs_1 hst_1 hfilt_1
      let xs_3 : List ℕ := stepH 0 0 2 12 2 0 4 8 2 4 14 6 0 18 0 65532 180216 3 filt_2 xs_2
      have hst_3 : HNF 2 0 4 8 2 4 14 6 0 18 xs_3 :=
          step2 2 0 0 2 2 0 8 2 12 18 2 0 4 8 2 4 14 6 0 18 (0) (2) (-1) (2) (-1) (-2) 0 65532
          180216 0 10922 10012 3 8191 8191 13653 (by decide) (by decide) filt_2 xs_2 hst_2 hfilt_2
      let xs_4 : List ℕ := stepH 0 0 6 0 2 0 10 8 2 4 14 18 0 18 0 114678 180216 3 filt_3 xs_3
      have hst_4 : HNF 2 0 10 8 2 4 14 18 0 18 xs_4 :=
          step2 2 0 4 8 2 4 14 6 0 18 2 0 10 8 2 4 14 18 0 18 (0) (1) (0) (0) (0) (0) 0 114678
          180216 0 6371 10012 3 8191 8191 7281 (by decide) (by decide) filt_3 xs_3 hst_3 hfilt_3
      let xs_5 : List ℕ := stepH 0 2 4 14 2 0 10 8 6 12 6 18 0 18 0 114696 81918 3 filt_4 xs_4
      have hst_5 : HNF 2 0 10 8 6 12 6 18 0 18 xs_5 :=
          step1 2 0 10 8 2 4 14 18 0 18 2 0 10 8 6 12 6 18 0 18 (0) (0) (0) (0) (-2) (0) 0 114696
          81918 0 6372 4551 3 8191 2731 7282 (by decide) (by decide) filt_4 xs_4 hst_4 hfilt_4
      let xs_6 : List ℕ := stepH 0 6 12 6 2 0 10 8 18 0 0 18 0 18 0 81918 65538 3 filt_5 xs_5
      have hst_6 : HNF 2 0 10 8 18 0 0 18 0 18 xs_6 :=
          step1 2 0 10 8 6 12 6 18 0 18 2 0 10 8 18 0 0 18 0 18 (0) (0) (0) (-2) (-1) (0) 0 81918
          65538 0 4551 3641 3 8191 910 5462 (by decide) (by decide) filt_5 xs_5 hst_5 hfilt_5
      let xs_7 : List ℕ := stepH 2 0 10 8 6 0 12 6 18 0 0 18 0 18 0 32778 16398 3 filt_6 xs_6
      have hst_7 : HNF 6 0 12 6 18 0 0 18 0 18 xs_7 :=
          step0 2 0 10 8 18 0 0 18 0 18 6 0 12 6 18 0 0 18 0 18 (0) (-1) (-1) (0) (0) (0) 0 32778
          16398 0 1821 911 3 2731 910 2732 (by decide) (by decide) filt_6 xs_6 hst_6 hfilt_6
      let xs_8 : List ℕ := stepH 0 18 0 0 6 18 12 6 36 0 0 18 0 18 49140 32760 16380 2 filt_7 xs_7
      have hst_8 : HNF 6 18 12 6 36 0 0 18 0 18 xs_8 :=
          step1 6 0 12 6 18 0 0 18 0 18 6 18 12 6 36 0 0 18 0 18 (1) (0) (0) (0) (0) (0) 49140 32760
          16380 1365 1820 910 2 2730 1820 2730 (by decide) (by decide) filt_7 xs_7 hst_7 hfilt_7
      let xs_9 : List ℕ := stepH 0 0 18 0 6 18 30 6 36 0 0 36 0 18 49140 81900 16380 2 filt_8 xs_8
      have hst_9 : HNF 6 18 30 6 36 0 0 36 0 18 xs_9 :=
          step2 6 18 12 6 36 0 0 18 0 18 6 18 30 6 36 0 0 36 0 18 (0) (1) (0) (0) (0) (0) 49140
          81900 16380 1365 2275 910 2 2730 1820 2730
            (by decide) (by decide) filt_8 xs_8 hst_8 hfilt_8
      let xs_10 : List ℕ := stepH 0 0 0 18 6 18 30 6 36 0 0 36 0 36 49140 81900 16380 2 filt_9 xs_9
      have hst_10 : HNF 6 18 30 6 36 0 0 36 0 36 xs_10 :=
          step3 6 18 30 6 36 0 0 36 0 18 6 18 30 6 36 0 0 36 0 36 (0) (0) (0) (0) (0) (0) 49140
          81900 16380 1365 2275 455 2 2730 1820 2730
            (by decide) (by decide) filt_9 xs_9 hst_9 hfilt_9
      let xs_11 : List ℕ :=
          stepH 0 0 0 36 6 18 30 6 36 0 36 36 36 72 49140 81900 311256 2 filt_10 xs_10
      have hst_11 : HNF 6 18 30 6 36 0 36 36 36 72 xs_11 :=
          step3 6 18 30 6 36 0 0 36 0 36 6 18 30 6 36 0 36 36 36 72 (0) (0) (0) (0) (1) (1) 49140
          81900 311256 1365 2275 2503 2 2730 1820 2730
            (by decide) (by decide) filt_10 xs_10 hst_10 hfilt_10
      let xs_12 : List ℕ :=
          stepH 6 18 30 6 12 0 24 12 36 0 36 36 36 72 0 32760 114696 2 filt_11 xs_11
      have hst_12 : HNF 12 0 24 12 36 0 36 36 36 72 xs_12 :=
          step0 6 18 30 6 36 0 36 36 36 72 12 0 24 12 36 0 36 36 36 72 (-1) (-1) (1) (0) (0) (0) 0
          32760 114696 0 910 1138 2 1365 455 1365
            (by decide) (by decide) filt_11 xs_11 hst_11 hfilt_11
      let xs_13 : List ℕ := stepH 12 0 24 12 36 0 0 36 36 0 36 36 36 72 0 0 49176 3 filt_12 xs_12
      have hst_13 : HNF 36 0 0 36 36 0 36 36 36 72 xs_13 :=
          step0 12 0 24 12 36 0 36 36 36 72 36 0 0 36 36 0 36 36 36 72 (0) (-2) (1) (0) (0) (0) 0 0
          49176 0 0 683 3 455 455 456 (by decide) (by decide) filt_12 xs_12 hst_12 hfilt_12
      let xs_14 : List ℕ := stepH 0 0 0 72 36 0 0 180 36 0 324 36 180 360 0 0 311400 5 filt_13 xs_13
      have hst_14 : HNF 36 0 0 180 36 0 324 36 180 360 xs_14 :=
          step3 36 0 0 36 36 0 36 36 36 72 36 0 0 180 36 0 324 36 180 360 (0) (0) (2) (0) (4) (2) 0
          0 311400 0 0 865 5 455 455 455 (by decide) (by decide) filt_13 xs_13 hst_13 hfilt_13
      let xs_15 : List ℕ :=
          stepH 0 0 36 180 36 0 36 0 36 144 324 180 180 360 0 81900 327780 5 filt_14 xs_14
      have hst_15 : HNF 36 0 36 0 36 144 324 180 180 360 xs_15 :=
          step2 36 0 0 180 36 0 324 36 180 360 36 0 36 0 36 144 324 180 180 360 (0) (1) (-1) (4)
          (-2) (-2) 0 81900 327780 0 455 683 5 455 455 546
            (by decide) (by decide) filt_14 xs_14 hst_14 hfilt_14
      let xs_16 : List ℕ :=
          stepH 0 36 144 324 36 0 36 0 180 0 180 180 180 360 0 16380 66060 5 filt_15 xs_15
      have hst_16 : HNF 36 0 36 0 180 0 180 180 180 360 xs_16 :=
          step1 36 0 36 0 36 144 324 180 180 360 36 0 36 0 180 0 180 180 180 360 (0) (0) (0) (-4)
          (-2) (0) 0 16380 66060 0 91 138 5 455 91 185
            (by decide) (by decide) filt_15 xs_15 hst_15 hfilt_15
      let xs_17 : List ℕ :=
          stepH 0 0 0 360 36 0 36 720 180 0 900 180 900 1800 0 16380 656100 5 filt_16 xs_16
      have hst_17 : HNF 36 0 36 720 180 0 900 180 900 1800 xs_17 :=
          step3 36 0 36 0 180 0 180 180 180 360 36 0 36 720 180 0 900 180 900 1800 (0) (0) (2) (0)
          (2) (2) 0 16380 656100 0 91 319 5 455 91 182
            (by decide) (by decide) filt_16 xs_16 hst_16 hfilt_16
      let xs_18 : List ℕ :=
          stepH 36 0 36 720 180 0 0 900 180 0 900 180 900 1800 0 0 246600 5 filt_17 xs_17
      have hst_18 : HNF 180 0 0 900 180 0 900 180 900 1800 xs_18 :=
          step0 36 0 36 720 180 0 900 180 900 1800 180 0 0 900 180 0 900 180 900 1800 (0) (-1) (-1)
          (0) (0) (0) 0 0 246600 0 0 137 5 91 91 91
            (by decide) (by decide) filt_17 xs_17 hst_17 hfilt_17
      let xs_19 : List ℕ :=
          stepH 0 0 0 1800 180 0 0 8100 180 0 9900 180 8100 12600 0 0 2381400 7 filt_18 xs_18
      have hst_19 : HNF 180 0 0 8100 180 0 9900 180 8100 12600 xs_19 :=
          step3 180 0 0 900 180 0 900 180 900 1800 180 0 0 8100 180 0 9900 180 8100 12600 (0) (0)
          (4) (0) (5) (4) 0 0 2381400 0 0 189 7 91 91 91
            (by decide) (by decide) filt_18 xs_18 hst_18 hfilt_18
      let xs_20 : List ℕ :=
          stepH 0 0 180 8100 180 0 720 2700 180 540 9000 1260 6300 12600 0 114660 2299500 7 filt_19
          xs_19
      have hst_20 : HNF 180 0 720 2700 180 540 9000 1260 6300 12600 xs_20 :=
          step2 180 0 0 8100 180 0 9900 180 8100 12600 180 0 720 2700 180 540 9000 1260 6300 12600
          (0) (4) (-3) (3) (-2) (-4) 0 114660 2299500 0 91 137 7 91 91 104
            (by decide) (by decide) filt_19 xs_19 hst_19 hfilt_19
      let xs_21 : List ℕ :=
          stepH 0 180 540 9000 180 900 900 9900 1260 0 6300 1260 6300 12600 81900 81900 2721600 7
          filt_20 xs_20
      have hst_21 : HNF 180 900 900 9900 1260 0 6300 1260 6300 12600 xs_21 :=
          step1 180 0 720 2700 180 540 9000 1260 6300 12600 180 900 900 9900 1260 0 6300 1260 6300
          12600 (5) (-2) (-2) (-3) (-3) (0) 81900 81900 2721600 65 65 151 7 91 78 80
            (by decide) (by decide) filt_20 xs_20 hst_20 hfilt_20
      let xs_22 : List ℕ :=
          stepH 180 900 900 9900 1260 0 0 6300 1260 0 6300 1260 6300 12600 0 0 302400 7 filt_21
          xs_21
      have hst_22 : HNF 1260 0 0 6300 1260 0 6300 1260 6300 12600 xs_22 :=
          step0 180 900 900 9900 1260 0 6300 1260 6300 12600 1260 0 0 6300 1260 0 6300 1260 6300
          12600 (-5) (-5) (0) (0) (0) (0) 0 0 302400 0 0 24 7 13 17 17
            (by decide) (by decide) filt_21 xs_21 hst_21 hfilt_21
      let xs_23 : List ℕ :=
          stepH 0 0 1260 6300 1260 0 1260 0 1260 1260 0 2520 0 12600 0 32760 0 2 filt_22 xs_22
      have hst_23 : HNF 1260 0 1260 0 1260 1260 0 2520 0 12600 xs_23 :=
          step2 1260 0 0 6300 1260 0 6300 1260 6300 12600 1260 0 1260 0 1260 1260 0 2520 0 12600 (0)
          (1) (-1) (1) (-1) (-1) 0 32760 0 0 13 0 2 13 13 20
            (by decide) (by decide) filt_22 xs_22 hst_22 hfilt_22
      let xs_24 : List ℕ :=
          stepH 1260 0 1260 0 2520 0 0 0 1260 1260 0 2520 0 12600 0 17640 0 2 filt_23 xs_23
      have hst_24 : HNF 2520 0 0 0 1260 1260 0 2520 0 12600 xs_24 :=
          step0 1260 0 1260 0 1260 1260 0 2520 0 12600 2520 0 0 0 1260 1260 0 2520 0 12600 (0) (-1)
          (0) (0) (0) (0) 0 17640 0 0 7 0 2 7 13 14
            (by decide) (by decide) filt_23 xs_23 hst_23 hfilt_23
      let xs_25 : List ℕ :=
          stepH 0 1260 1260 0 2520 0 0 0 2520 0 0 2520 0 12600 0 0 0 2 filt_24 xs_24
      have hst_25 : HNF 2520 0 0 0 2520 0 0 2520 0 12600 xs_25 :=
          step1 2520 0 0 0 1260 1260 0 2520 0 12600 2520 0 0 0 2520 0 0 2520 0 12600 (0) (0) (0)
          (-1) (0) (0) 0 0 0 0 0 0 2 6 7 7 (by decide) (by decide) filt_24 xs_24 hst_24 hfilt_24
      let xs_26 : List ℕ :=
          stepH 0 0 2520 0 2520 0 0 0 2520 7560 0 12600 0 12600 0 50400 0 5 filt_25 xs_25
      have hst_26 : HNF 2520 0 0 0 2520 7560 0 12600 0 12600 xs_26 :=
          step2 2520 0 0 0 2520 0 0 2520 0 12600 2520 0 0 0 2520 7560 0 12600 0 12600 (0) (0) (0)
          (3) (0) (0) 0 50400 0 0 4 0 5 6 6 6 (by decide) (by decide) filt_25 xs_25 hst_25 hfilt_25
      let xs_27 : List ℕ :=
          stepH 0 2520 7560 0 2520 5040 2520 0 12600 0 0 12600 0 12600 37800 25200 0 5 filt_26 xs_26
      have hst_27 : HNF 2520 5040 2520 0 12600 0 0 12600 0 12600 xs_27 :=
          step1 2520 0 0 0 2520 7560 0 12600 0 12600 2520 5040 2520 0 12600 0 0 12600 0 12600 (2)
          (-1) (0) (-3) (0) (0) 37800 25200 0 3 2 0 5 6 5 5
            (by decide) (by decide) filt_26 xs_26 hst_26 hfilt_26
      let xs_28 : List ℕ :=
          stepH 2520 5040 2520 0 12600 0 0 0 12600 0 0 12600 0 12600 0 0 0 5 filt_27 xs_27
      have hst_28 : HNF 12600 0 0 0 12600 0 0 12600 0 12600 xs_28 :=
          step0 2520 5040 2520 0 12600 0 0 12600 0 12600 12600 0 0 0 12600 0 0 12600 0 12600 (-2)
          (-1) (0) (0) (0) (0) 0 0 0 0 0 0 5 2 2 2
            (by decide) (by decide) filt_27 xs_27 hst_27 hfilt_27
      rcases hst_28 with ⟨s0, s1, s2, s3, hs0, hs1, hs2, hmem_b, p0, p1, p2, p3, hp0, hp1, hp2, hp3⟩
      exact ⟨s0, s1, s2, s3, hs0, hs1, hs2, hall_mem inFin _ hok _ hmem_b, p0, p1, p2, p3, hp0,
          hp1, hp2, hp3⟩
    have hok : @List.rec ℕ (fun _ => Bool) true (fun pk _ ih => inFin pk && ih) (stepH 2520 5040
        2520 0 12600 0 0 0 12600 0 0 12600 0 12600 0 0 0 5 filt_27 (stepH 0 2520 7560 0 2520 5040
        2520 0 12600 0 0 12600 0 12600 37800 25200 0 5 filt_26 (stepH 0 0 2520 0 2520 0 0 0 2520
        7560 0 12600 0 12600 0 50400 0 5 filt_25 (stepH 0 1260 1260 0 2520 0 0 0 2520 0 0 2520 0
        12600 0 0 0 2 filt_24 (stepH 1260 0 1260 0 2520 0 0 0 1260 1260 0 2520 0 12600 0 17640 0 2
        filt_23 (stepH 0 0 1260 6300 1260 0 1260 0 1260 1260 0 2520 0 12600 0 32760 0 2 filt_22
        (stepH 180 900 900 9900 1260 0 0 6300 1260 0 6300 1260 6300 12600 0 0 302400 7 filt_21
        (stepH 0 180 540 9000 180 900 900 9900 1260 0 6300 1260 6300 12600 81900 81900 2721600 7
        filt_20 (stepH 0 0 180 8100 180 0 720 2700 180 540 9000 1260 6300 12600 0 114660 2299500 7
        filt_19 (stepH 0 0 0 1800 180 0 0 8100 180 0 9900 180 8100 12600 0 0 2381400 7 filt_18
        (stepH 36 0 36 720 180 0 0 900 180 0 900 180 900 1800 0 0 246600 5 filt_17 (stepH 0 0 0 360
        36 0 36 720 180 0 900 180 900 1800 0 16380 656100 5 filt_16 (stepH 0 36 144 324 36 0 36 0
        180 0 180 180 180 360 0 16380 66060 5 filt_15 (stepH 0 0 36 180 36 0 36 0 36 144 324 180 180
        360 0 81900 327780 5 filt_14 (stepH 0 0 0 72 36 0 0 180 36 0 324 36 180 360 0 0 311400 5
        filt_13 (stepH 12 0 24 12 36 0 0 36 36 0 36 36 36 72 0 0 49176 3 filt_12 (stepH 6 18 30 6 12
        0 24 12 36 0 36 36 36 72 0 32760 114696 2 filt_11 (stepH 0 0 0 36 6 18 30 6 36 0 36 36 36 72
        49140 81900 311256 2 filt_10 (stepH 0 0 0 18 6 18 30 6 36 0 0 36 0 36 49140 81900 16380 2
        filt_9 (stepH 0 0 18 0 6 18 30 6 36 0 0 36 0 18 49140 81900 16380 2 filt_8 (stepH 0 18 0 0 6
        18 12 6 36 0 0 18 0 18 49140 32760 16380 2 filt_7 (stepH 2 0 10 8 6 0 12 6 18 0 0 18 0 18 0
        32778 16398 3 filt_6 (stepH 0 6 12 6 2 0 10 8 18 0 0 18 0 18 0 81918 65538 3 filt_5 (stepH 0
        2 4 14 2 0 10 8 6 12 6 18 0 18 0 114696 81918 3 filt_4 (stepH 0 0 6 0 2 0 10 8 2 4 14 18 0
        18 0 114678 180216 3 filt_3 (stepH 0 0 2 12 2 0 4 8 2 4 14 6 0 18 0 65532 180216 3 filt_2
        (stepH 0 0 0 6 2 0 0 2 2 0 8 2 12 18 0 0 180216 3 filt_1 (stepH 0 0 0 2 2 0 0 2 2 0 2 2 0 6
        0 0 32766 3 filt_0 [4398046511104])))))))))))))))))))))))))))) = true := by decide +kernel
    exact hrest [4398046511104] hok hst_0
  clear * - m hfin_all hunpack inFin
  rcases hfin_all with ⟨r0, r1, r2, r3, hr0_lt, hr1_lt, hr2_lt, hin_f, q0, q1, q2, q3, hm0, hm1,
      hm2, hm3⟩
  rcases hunpack r0 r1 r2 r3 hr0_lt hr1_lt hr2_lt with ⟨eu0, eu1, eu2, eu3⟩
  simp only [inFin, Bool.or_eq_true, Nat.beq_eq] at hin_f
  rcases hin_f with ((h0 | h1) | h2)
  · rw [h0] at eu0 eu1 eu2 eu3
    have er0 : r0 = 0 := eu0.symm
    have er1 : r1 = 0 := eu1.symm
    have er2 : r2 = 0 := eu2.symm
    have er3 : r3 = 1 := eu3.symm
    refine ⟨![0, 0, 0, 1], ?_, ?_⟩
    · exact Finset.mem_union_left _ (by simp [knownVectors45])
    · intro i; fin_cases i
      · refine ⟨q0 + (0), ?_⟩
        change m 0 - (0 : ℤ) = 12600 * (q0 + (0))
        linarith only [hm0, er0]
      · refine ⟨q1 + (0), ?_⟩
        change m 1 - (0 : ℤ) = 12600 * (q1 + (0))
        linarith only [hm1, er1]
      · refine ⟨q2 + (0), ?_⟩
        change m 2 - (0 : ℤ) = 12600 * (q2 + (0))
        linarith only [hm2, er2]
      · refine ⟨q3 + (0), ?_⟩
        change m 3 - (1 : ℤ) = 12600 * (q3 + (0))
        linarith only [hm3, er3]
  · rw [h1] at eu0 eu1 eu2 eu3
    have er0 : r0 = 6300 := eu0.symm
    have er1 : r1 = 6300 := eu1.symm
    have er2 : r2 = 0 := eu2.symm
    have er3 : r3 = 6301 := eu3.symm
    refine ⟨![6300, 6300, 0, 6301], ?_, ?_⟩
    · exact Finset.mem_union_right _ (by simp [sieve45Stage1Impostors])
    · intro i; fin_cases i
      · refine ⟨q0 + (0), ?_⟩
        change m 0 - (6300 : ℤ) = 12600 * (q0 + (0))
        linarith only [hm0, er0]
      · refine ⟨q1 + (0), ?_⟩
        change m 1 - (6300 : ℤ) = 12600 * (q1 + (0))
        linarith only [hm1, er1]
      · refine ⟨q2 + (0), ?_⟩
        change m 2 - (0 : ℤ) = 12600 * (q2 + (0))
        linarith only [hm2, er2]
      · refine ⟨q3 + (0), ?_⟩
        change m 3 - (6301 : ℤ) = 12600 * (q3 + (0))
        linarith only [hm3, er3]
  · rw [h2] at eu0 eu1 eu2 eu3
    have er0 : r0 = 0 := eu0.symm
    have er1 : r1 = 0 := eu1.symm
    have er2 : r2 = 0 := eu2.symm
    have er3 : r3 = 12599 := eu3.symm
    refine ⟨![0, 0, 0, -1], ?_, ?_⟩
    · exact Finset.mem_union_left _ (by simp [knownVectors45])
    · intro i; fin_cases i
      · refine ⟨q0 + (0), ?_⟩
        change m 0 - (0 : ℤ) = 12600 * (q0 + (0))
        linarith only [hm0, er0]
      · refine ⟨q1 + (0), ?_⟩
        change m 1 - (0 : ℤ) = 12600 * (q1 + (0))
        linarith only [hm1, er1]
      · refine ⟨q2 + (0), ?_⟩
        change m 2 - (0 : ℤ) = 12600 * (q2 + (0))
        linarith only [hm2, er2]
      · refine ⟨q3 + (1), ?_⟩
        change m 3 - (-1 : ℤ) = 12600 * (q3 + (1))
        linarith only [hm3, er3]

end SingmastersConjecture
