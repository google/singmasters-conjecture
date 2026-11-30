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
# Mordell–Weil Sieve Stage 1 Filters3 (Pillar 6)

Proves `sieve45_stage1_filters_3` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option linter.style.longLine false in
set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Filters3`). -/
theorem sieve45_stage1_filters_3 (m : Fin 4 → ℤ)
    (hpred_48 : Nat.testBit 0x35418d5e51e (((m 0 + (2 : ℤ) * m 1 + (28 : ℤ) * m 2 +
      (15 : ℤ) * m 3) % (42 : ℤ)).toNat) = true)
    (hpred_49 : Nat.testBit
      0x1cb10260050b0180180424a0208080cd882418211a1080481522542551300124030a9000222200a ((((m 0 +
      (2 : ℤ) * m 1) % (3 : ℤ)) * (105 : ℤ) + (((11 : ℤ) * m 0 + (101 : ℤ) * m 1 + (17 : ℤ) * m 2 +
      m 3) % (105 : ℤ))).toNat) = true)
    (hpred_50 : Nat.testBit
      0x2c1002b0494104d121989a3200a082e0f4a00193a210d060100050be05609091c208021a00699046a10185b64074b191600eb4745238410a8003482222113 ((((m 1 + m 2) % (2 : ℤ)) * (252 : ℤ) + (((199 : ℤ) * m 0 + (223 : ℤ) * m 1 + (141 : ℤ) * m 2 + m 3) % (252 : ℤ))).toNat) = true)
    (hpred_51 : Nat.testBit
      0x94508817254bc568740e80110403d99654246e5088006aa54952bccbcc880121007180040897a0b449018004f002a4ce080524a490b8b016f481f9ce9d09a8e51520d013464015220e406886d1000080536822caaaca9806649108c0151e68728f3e95e9013de190810c809447aa800048c042a052674295031c0002c05e1402267b068e4208b701ae899ae4154d2164441841ee09c2b4463c961b21c76b08608a244b6a5a9e00890936e24e4b41821b20241d66cda827e1bdcf663aa8402589c68b93a987a1ea3594048f38228ca12e4a144c00544343d5420c0614adc6df783a152d140034418b748112410000f120da3220c60d14110ae16f2cf44504043e157149554016c80c46982aa29290244424aa77b04214128c697c802a8b80ef6780f5022524878c1813a022480b4aa8286b20ce360cd2482d03d71e ((((m 0) % (2 : ℤ)) * (1260 : ℤ) + (((1095 : ℤ) * m 0 + (454 : ℤ) * m 1 + (110 : ℤ) * m 2 + m 3) % (1260 : ℤ))).toNat) = true)
    (hpred_52 : Nat.testBit 0x317e8f0047994e883ae0ed2568e174a89063d572e5b6c40c43fc6a07295069 ((((147
      : ℤ) * m 0 + (44 : ℤ) * m 1 + (226 : ℤ) * m 2 + (14 : ℤ) * m 3) % (252 : ℤ)).toNat) = true)
    (hpred_53 : Nat.testBit 0x1fdfffbeffffffff7ffffffffff ((((88 : ℤ) * m 0 + (91 : ℤ) * m 1 +
      (72 : ℤ) * m 2 + m 3) % (105 : ℤ)).toNat) = true)
    (hpred_54 : Nat.testBit
      0x38b77f2d7271d35fec4d7fcb2eaf57ff01f4dc7faf6f4db5a160f2ca6eee39a989aa5ea7169dadabbffbf4768fded2da492baa21b5cf52b6d338fe771edde06bb49c286ad5d113ef3186a5a67f67ee ((((265 : ℤ) * m 0 + (134 : ℤ) * m 1 + (267 : ℤ) * m 2 + m 3) % (630 : ℤ)).toNat) = true)
    (hpred_55 : Nat.testBit 0x3ffffeffffffffffffffffffffffffff ((((41 : ℤ) * m 0 + (23 : ℤ) * m 1 +
      (17 : ℤ) * m 2 + (119 : ℤ) * m 3) % (126 : ℤ)).toNat) = true)
    (hpred_56 : Nat.testBit 0xf72af7acfffeefc7bf733 ((((m 2) % (2 : ℤ)) * (42 : ℤ) +
      (((22 : ℤ) * m 0 + (4 : ℤ) * m 1 + (34 : ℤ) * m 2 + m 3) % (42 : ℤ))).toNat) = true)
    (hpred_57 : Nat.testBit 0x3ffffffffff ((((5 : ℤ) * m 0 + (30 : ℤ) * m 1 + (38 : ℤ) * m 2 +
      m 3) % (42 : ℤ)).toNat) = true)
    (hpred_58 : Nat.testBit 0x3ffffffffff ((((40 : ℤ) * m 0 + (3 : ℤ) * m 1 + (36 : ℤ) * m 2 +
      (7 : ℤ) * m 3) % (42 : ℤ)).toNat) = true)
    (hpred_59 : Nat.testBit 0xfffffffffefffffff7ffffffffffeefffffffffffdf7dffff7ffffffdfffeff ((((95
      : ℤ) * m 0 + (105 : ℤ) * m 1 + (35 : ℤ) * m 2 + (250 : ℤ) * m 3) % (252 : ℤ)).toNat) = true)
    : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (1260 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (1260 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (1260 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (6300 : ℤ) + qd1 * (6300 : ℤ) + qd2 * (6300 : ℤ) + qd3 * (12600 : ℤ) →
    (Nat.testBit 0x1cb10260050b0180180424a0208080cd882418211a1080481522542551300124030a9000222200a
      (((1 * n0 + 2 * n1) % 3) * 105 + ((11 * n0 + 101 * n1 + 17 * n2 +
      1 * n3) % 105)) && Nat.testBit
      0x2c1002b0494104d121989a3200a082e0f4a00193a210d060100050be05609091c208021a00699046a10185b64074b191600eb4745238410a8003482222113 (((1 * n1 + 1 * n2) % 2) * 252 + ((199 * n0 + 223 * n1 + 141 * n2 + 1 * n3) % 252)) && Nat.testBit 0x94508817254bc568740e80110403d99654246e5088006aa54952bccbcc880121007180040897a0b449018004f002a4ce080524a490b8b016f481f9ce9d09a8e51520d013464015220e406886d1000080536822caaaca9806649108c0151e68728f3e95e9013de190810c809447aa800048c042a052674295031c0002c05e1402267b068e4208b701ae899ae4154d2164441841ee09c2b4463c961b21c76b08608a244b6a5a9e00890936e24e4b41821b20241d66cda827e1bdcf663aa8402589c68b93a987a1ea3594048f38228ca12e4a144c00544343d5420c0614adc6df783a152d140034418b748112410000f120da3220c60d14110ae16f2cf44504043e157149554016c80c46982aa29290244424aa77b04214128c697c802a8b80ef6780f5022524878c1813a022480b4aa8286b20ce360cd2482d03d71e (((1 * n0) % 2) * 1260 + ((1095 * n0 + 454 * n1 + 110 * n2 + 1 * n3) % 1260)) && Nat.testBit 0x317e8f0047994e883ae0ed2568e174a89063d572e5b6c40c43fc6a07295069 (((147 * n0 + 44 * n1 + 226 * n2 + 14 * n3) % 252)) && Nat.testBit 0x35418d5e51e (((1 * n0 + 2 * n1 + 28 * n2 + 15 * n3) % 42)) && Nat.testBit 0x38b77f2d7271d35fec4d7fcb2eaf57ff01f4dc7faf6f4db5a160f2ca6eee39a989aa5ea7169dadabbffbf4768fded2da492baa21b5cf52b6d338fe771edde06bb49c286ad5d113ef3186a5a67f67ee (((265 * n0 + 134 * n1 + 267 * n2 + 1 * n3) % 630)) && Nat.testBit 0xf72af7acfffeefc7bf733 (((1 * n2) % 2) * 42 + ((22 * n0 + 4 * n1 + 34 * n2 + 1 * n3) % 42)) && Nat.testBit 0xfffffffffefffffff7ffffffffffeefffffffffffdf7dffff7ffffffdfffeff (((95 * n0 + 105 * n1 + 35 * n2 + 250 * n3) % 252)) && Nat.testBit 0x1fdfffbeffffffff7ffffffffff (((88 * n0 + 91 * n1 + 72 * n2 + 1 * n3) % 105)) && Nat.testBit 0x3ffffeffffffffffffffffffffffffff (((41 * n0 + 23 * n1 + 17 * n2 + 119 * n3) % 126)) && Nat.testBit 0x3ffffffffff (((5 * n0 + 30 * n1 + 38 * n2 + 1 * n3) % 42)) && Nat.testBit 0x3ffffffffff (((40 * n0 + 3 * n1 + 36 * n2 + 7 * n3) % 42))) = true) :=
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
  have hs_21 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (1260 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (1260 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (1260 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (6300 : ℤ) + qd1 * (6300 : ℤ) + qd2 * (6300 : ℤ) + qd3 * (12600 : ℤ) →
    (Nat.testBit 0x1cb10260050b0180180424a0208080cd882418211a1080481522542551300124030a9000222200a
      (((1 * n0 + 2 * n1) % 3) * 105 + ((11 * n0 + 101 * n1 + 17 * n2 +
      1 * n3) % 105)) && Nat.testBit
      0x2c1002b0494104d121989a3200a082e0f4a00193a210d060100050be05609091c208021a00699046a10185b64074b191600eb4745238410a8003482222113 (((1 * n1 + 1 * n2) % 2) * 252 + ((199 * n0 + 223 * n1 + 141 * n2 + 1 * n3) % 252)) && Nat.testBit 0x94508817254bc568740e80110403d99654246e5088006aa54952bccbcc880121007180040897a0b449018004f002a4ce080524a490b8b016f481f9ce9d09a8e51520d013464015220e406886d1000080536822caaaca9806649108c0151e68728f3e95e9013de190810c809447aa800048c042a052674295031c0002c05e1402267b068e4208b701ae899ae4154d2164441841ee09c2b4463c961b21c76b08608a244b6a5a9e00890936e24e4b41821b20241d66cda827e1bdcf663aa8402589c68b93a987a1ea3594048f38228ca12e4a144c00544343d5420c0614adc6df783a152d140034418b748112410000f120da3220c60d14110ae16f2cf44504043e157149554016c80c46982aa29290244424aa77b04214128c697c802a8b80ef6780f5022524878c1813a022480b4aa8286b20ce360cd2482d03d71e (((1 * n0) % 2) * 1260 + ((1095 * n0 + 454 * n1 + 110 * n2 + 1 * n3) % 1260)) && Nat.testBit 0x317e8f0047994e883ae0ed2568e174a89063d572e5b6c40c43fc6a07295069 (((147 * n0 + 44 * n1 + 226 * n2 + 14 * n3) % 252)) && Nat.testBit 0x35418d5e51e (((1 * n0 + 2 * n1 + 28 * n2 + 15 * n3) % 42)) && Nat.testBit 0x38b77f2d7271d35fec4d7fcb2eaf57ff01f4dc7faf6f4db5a160f2ca6eee39a989aa5ea7169dadabbffbf4768fded2da492baa21b5cf52b6d338fe771edde06bb49c286ad5d113ef3186a5a67f67ee (((265 * n0 + 134 * n1 + 267 * n2 + 1 * n3) % 630)) && Nat.testBit 0xf72af7acfffeefc7bf733 (((1 * n2) % 2) * 42 + ((22 * n0 + 4 * n1 + 34 * n2 + 1 * n3) % 42)) && Nat.testBit 0xfffffffffefffffff7ffffffffffeefffffffffffdf7dffff7ffffffdfffeff (((95 * n0 + 105 * n1 + 35 * n2 + 250 * n3) % 252)) && Nat.testBit 0x1fdfffbeffffffff7ffffffffff (((88 * n0 + 91 * n1 + 72 * n2 + 1 * n3) % 105)) && Nat.testBit 0x3ffffeffffffffffffffffffffffffff (((41 * n0 + 23 * n1 + 17 * n2 + 119 * n3) % 126)) && Nat.testBit 0x3ffffffffff (((5 * n0 + 30 * n1 + 38 * n2 + 1 * n3) % 42)) && Nat.testBit 0x3ffffffffff (((40 * n0 + 3 * n1 + 36 * n2 + 7 * n3) % 42))) = true) := by
    clear * -
      m htonat2 htonat3 hpred_48 hpred_49 hpred_50 hpred_51 hpred_52 hpred_53 hpred_54 hpred_55
      hpred_56 hpred_57 hpred_58 hpred_59
    intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm0' hm1' hm2' hm3'
    have hpf_0 : Nat.testBit
        0x1cb10260050b0180180424a0208080cd882418211a1080481522542551300124030a9000222200a (((1 *
        n0 + 2 * n1) % 3) * 105 + ((11 * n0 + 101 * n1 + 17 * n2 + 1 * n3) % 105)) = true := by
      have hce : ((((m 0 + (2 : ℤ) * m 1) % (3 : ℤ)) * (105 : ℤ) + (((11 : ℤ) * m 0 +
          (101 : ℤ) * m 1 + (17 : ℤ) * m 2 + m 3) % (105 : ℤ))).toNat) =
          ((1 * n0 + 2 * n1) % 3) * 105 + ((11 * n0 + 101 * n1 + 17 * n2 + 1 * n3) % 105) := by
        have hml_0 : (m 0 + (2 : ℤ) * m 1) % (3 : ℤ) = (((1 * n0 + 2 * n1) % 3 : ℕ) : ℤ) := by
          have heq : (m 0 + (2 : ℤ) * m 1) = ((1 : ℤ) * (n0 : ℤ) + (2 : ℤ) * (n1 : ℤ)) +
              (3 : ℤ) * ((420 : ℤ) * qd0 + (840 : ℤ) * qd1) := by rw [hm0', hm1']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_1 : ((11 : ℤ) * m 0 + (101 : ℤ) * m 1 + (17 : ℤ) * m 2 + m 3) % (105 : ℤ) =
            (((11 * n0 + 101 * n1 + 17 * n2 + 1 * n3) % 105 : ℕ) : ℤ) := by
          have heq : ((11 : ℤ) * m 0 + (101 : ℤ) * m 1 + (17 : ℤ) * m 2 + m 3) =
              ((11 : ℤ) * (n0 : ℤ) + (101 : ℤ) * (n1 : ℤ) + (17 : ℤ) * (n2 : ℤ) +
              (1 : ℤ) * (n3 : ℤ)) + (105 : ℤ) * ((192 : ℤ) * qd0 + (1272 : ℤ) * qd1 +
              (264 : ℤ) * qd2 + (120 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0, hml_1]
        exact (htonat2 _ _ _).symm
      rw [← hce]; exact hpred_49
    have hpf_1 : Nat.testBit
        0x2c1002b0494104d121989a3200a082e0f4a00193a210d060100050be05609091c208021a00699046a10185b64074b191600eb4745238410a8003482222113 (((1 * n1 + 1 * n2) % 2) * 252 + ((199 * n0 + 223 * n1 + 141 * n2 + 1 * n3) % 252)) = true := by
      have hce : ((((m 1 + m 2) % (2 : ℤ)) * (252 : ℤ) + (((199 : ℤ) * m 0 + (223 : ℤ) * m 1 +
          (141 : ℤ) * m 2 + m 3) % (252 : ℤ))).toNat) = ((1 * n1 + 1 * n2) % 2) * 252 +
          ((199 * n0 + 223 * n1 + 141 * n2 + 1 * n3) % 252) := by
        have hml_0 : (m 1 + m 2) % (2 : ℤ) = (((1 * n1 + 1 * n2) % 2 : ℕ) : ℤ) := by
          have heq : (m 1 + m 2) = ((1 : ℤ) * (n1 : ℤ) + (1 : ℤ) * (n2 : ℤ)) +
              (2 : ℤ) * ((630 : ℤ) * qd1 + (630 : ℤ) * qd2) := by rw [hm1', hm2']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_1 : ((199 : ℤ) * m 0 + (223 : ℤ) * m 1 + (141 : ℤ) * m 2 + m 3) % (252 : ℤ) =
            (((199 * n0 + 223 * n1 + 141 * n2 + 1 * n3) % 252 : ℕ) : ℤ) := by
          have heq : ((199 : ℤ) * m 0 + (223 : ℤ) * m 1 + (141 : ℤ) * m 2 + m 3) =
              ((199 : ℤ) * (n0 : ℤ) + (223 : ℤ) * (n1 : ℤ) + (141 : ℤ) * (n2 : ℤ) +
              (1 : ℤ) * (n3 : ℤ)) + (252 : ℤ) * ((1020 : ℤ) * qd0 + (1140 : ℤ) * qd1 +
              (730 : ℤ) * qd2 + (50 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0, hml_1]
        exact (htonat2 _ _ _).symm
      rw [← hce]; exact hpred_50
    have hpf_2 : Nat.testBit
        0x94508817254bc568740e80110403d99654246e5088006aa54952bccbcc880121007180040897a0b449018004f002a4ce080524a490b8b016f481f9ce9d09a8e51520d013464015220e406886d1000080536822caaaca9806649108c0151e68728f3e95e9013de190810c809447aa800048c042a052674295031c0002c05e1402267b068e4208b701ae899ae4154d2164441841ee09c2b4463c961b21c76b08608a244b6a5a9e00890936e24e4b41821b20241d66cda827e1bdcf663aa8402589c68b93a987a1ea3594048f38228ca12e4a144c00544343d5420c0614adc6df783a152d140034418b748112410000f120da3220c60d14110ae16f2cf44504043e157149554016c80c46982aa29290244424aa77b04214128c697c802a8b80ef6780f5022524878c1813a022480b4aa8286b20ce360cd2482d03d71e (((1 * n0) % 2) * 1260 + ((1095 * n0 + 454 * n1 + 110 * n2 + 1 * n3) % 1260)) = true := by
      have hce : ((((m 0) % (2 : ℤ)) * (1260 : ℤ) + (((1095 : ℤ) * m 0 + (454 : ℤ) * m 1 +
          (110 : ℤ) * m 2 + m 3) % (1260 : ℤ))).toNat) = ((1 * n0) % 2) * 1260 + ((1095 * n0 +
          454 * n1 + 110 * n2 + 1 * n3) % 1260) := by
        have hml_0 : (m 0) % (2 : ℤ) = (((1 * n0) % 2 : ℕ) : ℤ) := by
          have heq : (m 0) = ((1 : ℤ) * (n0 : ℤ)) + (2 : ℤ) * ((630 : ℤ) * qd0) := by
            rw [hm0']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_1 : ((1095 : ℤ) * m 0 + (454 : ℤ) * m 1 + (110 : ℤ) * m 2 + m 3) % (1260 : ℤ) =
            (((1095 * n0 + 454 * n1 + 110 * n2 + 1 * n3) % 1260 : ℕ) : ℤ) := by
          have heq : ((1095 : ℤ) * m 0 + (454 : ℤ) * m 1 + (110 : ℤ) * m 2 + m 3) =
              ((1095 : ℤ) * (n0 : ℤ) + (454 : ℤ) * (n1 : ℤ) + (110 : ℤ) * (n2 : ℤ) +
              (1 : ℤ) * (n3 : ℤ)) + (1260 : ℤ) * ((1100 : ℤ) * qd0 + (459 : ℤ) * qd1 +
              (115 : ℤ) * qd2 + (10 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0, hml_1]
        exact (htonat2 _ _ _).symm
      rw [← hce]; exact hpred_51
    have hpf_3 : Nat.testBit 0x317e8f0047994e883ae0ed2568e174a89063d572e5b6c40c43fc6a07295069 (((147
        * n0 + 44 * n1 + 226 * n2 + 14 * n3) % 252)) = true := by
      have hce : ((((147 : ℤ) * m 0 + (44 : ℤ) * m 1 + (226 : ℤ) * m 2 +
          (14 : ℤ) * m 3) % (252 : ℤ)).toNat) = ((147 * n0 + 44 * n1 + 226 * n2 +
          14 * n3) % 252) := by
        have hml_0 : ((147 : ℤ) * m 0 + (44 : ℤ) * m 1 + (226 : ℤ) * m 2 +
            (14 : ℤ) * m 3) % (252 : ℤ) = (((147 * n0 + 44 * n1 + 226 * n2 +
            14 * n3) % 252 : ℕ) : ℤ) := by
          have heq : ((147 : ℤ) * m 0 + (44 : ℤ) * m 1 + (226 : ℤ) * m 2 + (14 : ℤ) * m 3) =
              ((147 : ℤ) * (n0 : ℤ) + (44 : ℤ) * (n1 : ℤ) + (226 : ℤ) * (n2 : ℤ) +
              (14 : ℤ) * (n3 : ℤ)) + (252 : ℤ) * ((1085 : ℤ) * qd0 + (570 : ℤ) * qd1 +
              (1480 : ℤ) * qd2 + (700 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0]
        exact Int.toNat_natCast _
      rw [← hce]; exact hpred_52
    have hpf_4 : Nat.testBit 0x35418d5e51e (((1 * n0 + 2 * n1 + 28 * n2 + 15 * n3) % 42)) = true :=
        by
      have hce : (((m 0 + (2 : ℤ) * m 1 + (28 : ℤ) * m 2 + (15 : ℤ) * m 3) % (42 : ℤ)).toNat) =
          ((1 * n0 + 2 * n1 + 28 * n2 + 15 * n3) % 42) := by
        have hml_0 : (m 0 + (2 : ℤ) * m 1 + (28 : ℤ) * m 2 + (15 : ℤ) * m 3) % (42 : ℤ) =
            (((1 * n0 + 2 * n1 + 28 * n2 + 15 * n3) % 42 : ℕ) : ℤ) := by
          have heq : (m 0 + (2 : ℤ) * m 1 + (28 : ℤ) * m 2 + (15 : ℤ) * m 3) =
              ((1 : ℤ) * (n0 : ℤ) + (2 : ℤ) * (n1 : ℤ) + (28 : ℤ) * (n2 : ℤ) +
              (15 : ℤ) * (n3 : ℤ)) + (42 : ℤ) * ((2280 : ℤ) * qd0 + (2310 : ℤ) * qd1 +
              (3090 : ℤ) * qd2 + (4500 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0]
        exact Int.toNat_natCast _
      rw [← hce]; exact hpred_48
    have hpf_5 : Nat.testBit
        0x38b77f2d7271d35fec4d7fcb2eaf57ff01f4dc7faf6f4db5a160f2ca6eee39a989aa5ea7169dadabbffbf4768fded2da492baa21b5cf52b6d338fe771edde06bb49c286ad5d113ef3186a5a67f67ee (((265 * n0 + 134 * n1 + 267 * n2 + 1 * n3) % 630)) = true := by
      have hce : ((((265 : ℤ) * m 0 + (134 : ℤ) * m 1 + (267 : ℤ) * m 2 +
          m 3) % (630 : ℤ)).toNat) = ((265 * n0 + 134 * n1 + 267 * n2 + 1 * n3) % 630) := by
        have hml_0 : ((265 : ℤ) * m 0 + (134 : ℤ) * m 1 + (267 : ℤ) * m 2 + m 3) % (630 : ℤ) =
            (((265 * n0 + 134 * n1 + 267 * n2 + 1 * n3) % 630 : ℕ) : ℤ) := by
          have heq : ((265 : ℤ) * m 0 + (134 : ℤ) * m 1 + (267 : ℤ) * m 2 + m 3) =
              ((265 : ℤ) * (n0 : ℤ) + (134 : ℤ) * (n1 : ℤ) + (267 : ℤ) * (n2 : ℤ) +
              (1 : ℤ) * (n3 : ℤ)) + (630 : ℤ) * ((540 : ℤ) * qd0 + (278 : ℤ) * qd1 +
              (544 : ℤ) * qd2 + (20 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0]
        exact Int.toNat_natCast _
      rw [← hce]; exact hpred_54
    have hpf_6 : Nat.testBit 0xf72af7acfffeefc7bf733 (((1 * n2) % 2) * 42 + ((22 * n0 + 4 * n1 +
        34 * n2 + 1 * n3) % 42)) = true := by
      have hce : ((((m 2) % (2 : ℤ)) * (42 : ℤ) + (((22 : ℤ) * m 0 + (4 : ℤ) * m 1 +
          (34 : ℤ) * m 2 + m 3) % (42 : ℤ))).toNat) = ((1 * n2) % 2) * 42 + ((22 * n0 + 4 * n1 +
          34 * n2 + 1 * n3) % 42) := by
        have hml_0 : (m 2) % (2 : ℤ) = (((1 * n2) % 2 : ℕ) : ℤ) := by
          have heq : (m 2) = ((1 : ℤ) * (n2 : ℤ)) + (2 : ℤ) * ((630 : ℤ) * qd2) := by
            rw [hm2']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_1 : ((22 : ℤ) * m 0 + (4 : ℤ) * m 1 + (34 : ℤ) * m 2 + m 3) % (42 : ℤ) =
            (((22 * n0 + 4 * n1 + 34 * n2 + 1 * n3) % 42 : ℕ) : ℤ) := by
          have heq : ((22 : ℤ) * m 0 + (4 : ℤ) * m 1 + (34 : ℤ) * m 2 + m 3) =
              ((22 : ℤ) * (n0 : ℤ) + (4 : ℤ) * (n1 : ℤ) + (34 : ℤ) * (n2 : ℤ) +
              (1 : ℤ) * (n3 : ℤ)) + (42 : ℤ) * ((810 : ℤ) * qd0 + (270 : ℤ) * qd1 +
              (1170 : ℤ) * qd2 + (300 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0, hml_1]
        exact (htonat2 _ _ _).symm
      rw [← hce]; exact hpred_56
    have hpf_7 : Nat.testBit 0xfffffffffefffffff7ffffffffffeefffffffffffdf7dffff7ffffffdfffeff (((95
        * n0 + 105 * n1 + 35 * n2 + 250 * n3) % 252)) = true := by
      have hce : ((((95 : ℤ) * m 0 + (105 : ℤ) * m 1 + (35 : ℤ) * m 2 +
          (250 : ℤ) * m 3) % (252 : ℤ)).toNat) = ((95 * n0 + 105 * n1 + 35 * n2 +
          250 * n3) % 252) := by
        have hml_0 : ((95 : ℤ) * m 0 + (105 : ℤ) * m 1 + (35 : ℤ) * m 2 +
            (250 : ℤ) * m 3) % (252 : ℤ) = (((95 * n0 + 105 * n1 + 35 * n2 +
            250 * n3) % 252 : ℕ) : ℤ) := by
          have heq : ((95 : ℤ) * m 0 + (105 : ℤ) * m 1 + (35 : ℤ) * m 2 + (250 : ℤ) * m 3) =
              ((95 : ℤ) * (n0 : ℤ) + (105 : ℤ) * (n1 : ℤ) + (35 : ℤ) * (n2 : ℤ) +
              (250 : ℤ) * (n3 : ℤ)) + (252 : ℤ) * ((6725 : ℤ) * qd0 + (6775 : ℤ) * qd1 +
              (6425 : ℤ) * qd2 + (12500 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0]
        exact Int.toNat_natCast _
      rw [← hce]; exact hpred_59
    have hpf_8 : Nat.testBit 0x1fdfffbeffffffff7ffffffffff (((88 * n0 + 91 * n1 + 72 * n2 +
        1 * n3) % 105)) = true := by
      have hce : ((((88 : ℤ) * m 0 + (91 : ℤ) * m 1 + (72 : ℤ) * m 2 + m 3) % (105 : ℤ)).toNat) =
          ((88 * n0 + 91 * n1 + 72 * n2 + 1 * n3) % 105) := by
        have hml_0 : ((88 : ℤ) * m 0 + (91 : ℤ) * m 1 + (72 : ℤ) * m 2 + m 3) % (105 : ℤ) =
            (((88 * n0 + 91 * n1 + 72 * n2 + 1 * n3) % 105 : ℕ) : ℤ) := by
          have heq : ((88 : ℤ) * m 0 + (91 : ℤ) * m 1 + (72 : ℤ) * m 2 + m 3) =
              ((88 : ℤ) * (n0 : ℤ) + (91 : ℤ) * (n1 : ℤ) + (72 : ℤ) * (n2 : ℤ) +
              (1 : ℤ) * (n3 : ℤ)) + (105 : ℤ) * ((1116 : ℤ) * qd0 + (1152 : ℤ) * qd1 +
              (924 : ℤ) * qd2 + (120 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0]
        exact Int.toNat_natCast _
      rw [← hce]; exact hpred_53
    have hpf_9 : Nat.testBit 0x3ffffeffffffffffffffffffffffffff (((41 * n0 + 23 * n1 + 17 * n2 +
        119 * n3) % 126)) = true := by
      have hce : ((((41 : ℤ) * m 0 + (23 : ℤ) * m 1 + (17 : ℤ) * m 2 +
          (119 : ℤ) * m 3) % (126 : ℤ)).toNat) = ((41 * n0 + 23 * n1 + 17 * n2 +
          119 * n3) % 126) := by
        have hml_0 : ((41 : ℤ) * m 0 + (23 : ℤ) * m 1 + (17 : ℤ) * m 2 +
            (119 : ℤ) * m 3) % (126 : ℤ) = (((41 * n0 + 23 * n1 + 17 * n2 +
            119 * n3) % 126 : ℕ) : ℤ) := by
          have heq : ((41 : ℤ) * m 0 + (23 : ℤ) * m 1 + (17 : ℤ) * m 2 + (119 : ℤ) * m 3) =
              ((41 : ℤ) * (n0 : ℤ) + (23 : ℤ) * (n1 : ℤ) + (17 : ℤ) * (n2 : ℤ) +
              (119 : ℤ) * (n3 : ℤ)) + (126 : ℤ) * ((6360 : ℤ) * qd0 + (6180 : ℤ) * qd1 +
              (6120 : ℤ) * qd2 + (11900 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0]
        exact Int.toNat_natCast _
      rw [← hce]; exact hpred_55
    have hpf_10 : Nat.testBit 0x3ffffffffff (((5 * n0 + 30 * n1 + 38 * n2 + 1 * n3) % 42)) =
        true := by
      have hce : ((((5 : ℤ) * m 0 + (30 : ℤ) * m 1 + (38 : ℤ) * m 2 + m 3) % (42 : ℤ)).toNat) =
          ((5 * n0 + 30 * n1 + 38 * n2 + 1 * n3) % 42) := by
        have hml_0 : ((5 : ℤ) * m 0 + (30 : ℤ) * m 1 + (38 : ℤ) * m 2 + m 3) % (42 : ℤ) =
            (((5 * n0 + 30 * n1 + 38 * n2 + 1 * n3) % 42 : ℕ) : ℤ) := by
          have heq : ((5 : ℤ) * m 0 + (30 : ℤ) * m 1 + (38 : ℤ) * m 2 + m 3) =
              ((5 : ℤ) * (n0 : ℤ) + (30 : ℤ) * (n1 : ℤ) + (38 : ℤ) * (n2 : ℤ) +
              (1 : ℤ) * (n3 : ℤ)) + (42 : ℤ) * ((300 : ℤ) * qd0 + (1050 : ℤ) * qd1 +
              (1290 : ℤ) * qd2 + (300 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0]
        exact Int.toNat_natCast _
      rw [← hce]; exact hpred_57
    have hpf_11 : Nat.testBit 0x3ffffffffff (((40 * n0 + 3 * n1 + 36 * n2 + 7 * n3) % 42)) =
        true := by
      have hce : ((((40 : ℤ) * m 0 + (3 : ℤ) * m 1 + (36 : ℤ) * m 2 +
          (7 : ℤ) * m 3) % (42 : ℤ)).toNat) = ((40 * n0 + 3 * n1 + 36 * n2 + 7 * n3) % 42) := by
        have hml_0 : ((40 : ℤ) * m 0 + (3 : ℤ) * m 1 + (36 : ℤ) * m 2 + (7 : ℤ) * m 3) % (42 : ℤ) =
            (((40 * n0 + 3 * n1 + 36 * n2 + 7 * n3) % 42 : ℕ) : ℤ) := by
          have heq : ((40 : ℤ) * m 0 + (3 : ℤ) * m 1 + (36 : ℤ) * m 2 + (7 : ℤ) * m 3) =
              ((40 : ℤ) * (n0 : ℤ) + (3 : ℤ) * (n1 : ℤ) + (36 : ℤ) * (n2 : ℤ) +
              (7 : ℤ) * (n3 : ℤ)) + (42 : ℤ) * ((2250 : ℤ) * qd0 + (1140 : ℤ) * qd1 +
              (2130 : ℤ) * qd2 + (2100 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0]
        exact Int.toNat_natCast _
      rw [← hce]; exact hpred_58
    simp only [hpf_0, hpf_1, hpf_2, hpf_3, hpf_4, hpf_5, hpf_6, hpf_7, hpf_8, hpf_9, hpf_10,
        hpf_11, Bool.and_self]
  exact hs_21

end SingmastersConjecture
