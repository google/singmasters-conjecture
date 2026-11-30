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
# Mordell–Weil Sieve Stage 1 Filters2 (Pillar 6)

Proves `sieve45_stage1_filters_2` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option linter.style.longLine false in
set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`Filters2`). -/
theorem sieve45_stage1_filters_2 (m : Fin 4 → ℤ)
    (hpred_40 : Nat.testBit 0x400121800401285110604a800ec ((((m 0 + m 2) % (4 : ℤ)) * (28 : ℤ) +
      (((20 : ℤ) * m 0 + (5 : ℤ) * m 1 + (6 : ℤ) * m 2 + (26 : ℤ) * m 3) % (28 : ℤ))).toNat) = true)
    (hpred_41 : Nat.testBit
      0xf0423ac019c088108386e413700f6a194ce1d870806a0934bb295b83a7d2ca81298851265302c26bc105e8742925203381cb8f111c001ccc05c25d2328ef09f202ab2555085dd4132952400b42159079181a9844523a04785f1454102001a27ea298d709232e77191f ((((m 1 + m 2) % (2 : ℤ)) * (420 : ℤ) + (((164 : ℤ) * m 0 + (23 : ℤ) * m 1 + (230 : ℤ) * m 2 + m 3) % (420 : ℤ))).toNat) = true)
    (hpred_42 : Nat.testBit
      0xe464012baa34ae0a8d5a014283040383914f54800813a39156f9f101701502e4c0ba0994286f7d17427350d642003aa008120ca4bc720a6a0874602c45b361380fd0b6a296a02610b2138985b606f5e817843a9901a00014a9020c72be831881bc070055c20a8f98c7a246090204a293194761594919033010942247a044008501c212dbfc5138b8362b241c583891203c2254096068aee18e53922644a ((((129 : ℤ) * m 0 + (1246 : ℤ) * m 1 + (627 : ℤ) * m 2 + (660 : ℤ) * m 3) % (1260 : ℤ)).toNat) = true)
    (hpred_43 : Nat.testBit 0xff75ff7 ((((2 : ℤ) * m 0 + (18 : ℤ) * m 1 + (14 : ℤ) * m 2 +
      m 3) % (28 : ℤ)).toNat) = true)
    (hpred_44 : Nat.testBit
      0xb4c51188928621401c784441a0420ec200600702a0026111d49201462884c48001012808250d200140729840843282842c800651870601c78810220ca40ad4310320032412100c140821028a1400b0000508945100010700000c3a081811b4820c0d4ac3c220d08880314004050478008220c0220011004610a0308b12002060a3ccb6012550004884680400c2806e494830cc0386004480066a33146566a90013c1131420900312d811c408c1100404510f60084021811110a005070e ((((m 2) % (6 : ℤ)) * (252 : ℤ) + (((164 : ℤ) * m 0 + (55 : ℤ) * m 1 + (25 : ℤ) * m 2 + (249 : ℤ) * m 3) % (252 : ℤ))).toNat) = true)
    (hpred_45 : Nat.testBit
      0x7b9e22fedfe57fd6d3aedfedf3bb06b7ff4dbe25390997fb7a8fd2dbbcfd717cbd6a7aa7ff363b7 ((((4 : ℤ) *
      m 0 + (175 : ℤ) * m 1 + (187 : ℤ) * m 2 + m 3) % (315 : ℤ)).toNat) = true)
    (hpred_46 : Nat.testBit 0x7ade3f5c64efcf ((((m 0 + m 3) % (2 : ℤ)) * (28 : ℤ) +
      (((7 : ℤ) * m 1 + m 2 + (26 : ℤ) * m 3) % (28 : ℤ))).toNat) = true)
    (hpred_47 : Nat.testBit 0x1fffff ((((5 : ℤ) * m 1 + (18 : ℤ) * m 3) % (21 : ℤ)).toNat) = true)
    : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (180 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (180 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (180 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (8100 : ℤ) + qd1 * (9900 : ℤ) + qd2 * (8100 : ℤ) + qd3 * (12600 : ℤ) →
    (Nat.testBit 0x400121800401285110604a800ec (((1 * n0 + 1 * n2) % 4) * 28 + ((20 * n0 + 5 * n1 +
      6 * n2 + 26 * n3) % 28))) = true) ∧
    (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (180 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (180 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (720 : ℤ) + qd1 * (540 : ℤ) + qd2 * (1260 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (2700 : ℤ) + qd1 * (9000 : ℤ) + qd2 * (6300 : ℤ) + qd3 * (12600 : ℤ) →
    (Nat.testBit
      0xe464012baa34ae0a8d5a014283040383914f54800813a39156f9f101701502e4c0ba0994286f7d17427350d642003aa008120ca4bc720a6a0874602c45b361380fd0b6a296a02610b2138985b606f5e817843a9901a00014a9020c72be831881bc070055c20a8f98c7a246090204a293194761594919033010942247a044008501c212dbfc5138b8362b241c583891203c2254096068aee18e53922644a (((129 * n0 + 1246 * n1 + 627 * n2 + 660 * n3) % 1260)) && Nat.testBit 0xf0423ac019c088108386e413700f6a194ce1d870806a0934bb295b83a7d2ca81298851265302c26bc105e8742925203381cb8f111c001ccc05c25d2328ef09f202ab2555085dd4132952400b42159079181a9844523a04785f1454102001a27ea298d709232e77191f (((1 * n1 + 1 * n2) % 2) * 420 + ((164 * n0 + 23 * n1 + 230 * n2 + 1 * n3) % 420))) = true) ∧
    (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (180 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (900 : ℤ) + qd1 * (1260 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (900 : ℤ) + qd1 * (0 : ℤ) + qd2 * (1260 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (9900 : ℤ) + qd1 * (6300 : ℤ) + qd2 * (6300 : ℤ) + qd3 * (12600 : ℤ) →
    (Nat.testBit
      0xb4c51188928621401c784441a0420ec200600702a0026111d49201462884c48001012808250d200140729840843282842c800651870601c78810220ca40ad4310320032412100c140821028a1400b0000508945100010700000c3a081811b4820c0d4ac3c220d08880314004050478008220c0220011004610a0308b12002060a3ccb6012550004884680400c2806e494830cc0386004480066a33146566a90013c1131420900312d811c408c1100404510f60084021811110a005070e (((1 * n2) % 6) * 252 + ((164 * n0 + 55 * n1 + 25 * n2 + 249 * n3) % 252)) && Nat.testBit 0x7b9e22fedfe57fd6d3aedfedf3bb06b7ff4dbe25390997fb7a8fd2dbbcfd717cbd6a7aa7ff363b7 (((4 * n0 + 175 * n1 + 187 * n2 + 1 * n3) % 315)) && Nat.testBit 0x7ade3f5c64efcf (((1 * n0 + 1 * n3) % 2) * 28 + ((7 * n1 + 1 * n2 + 26 * n3) % 28)) && Nat.testBit 0xff75ff7 (((2 * n0 + 18 * n1 + 14 * n2 + 1 * n3) % 28)) && Nat.testBit 0x1fffff (((5 * n1 + 18 * n3) % 21))) = true) :=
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
  have hs_18 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (180 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (180 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (0 : ℤ) + qd1 * (0 : ℤ) + qd2 * (180 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (8100 : ℤ) + qd1 * (9900 : ℤ) + qd2 * (8100 : ℤ) + qd3 * (12600 : ℤ) →
    (Nat.testBit 0x400121800401285110604a800ec (((1 * n0 + 1 * n2) % 4) * 28 + ((20 * n0 + 5 * n1 +
      6 * n2 + 26 * n3) % 28))) = true) := by
    clear * - m htonat2 htonat3 hpred_40
    intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm0' hm1' hm2' hm3'
    have hpf_0 : Nat.testBit 0x400121800401285110604a800ec (((1 * n0 + 1 * n2) % 4) * 28 +
        ((20 * n0 + 5 * n1 + 6 * n2 + 26 * n3) % 28)) = true := by
      have hce : ((((m 0 + m 2) % (4 : ℤ)) * (28 : ℤ) + (((20 : ℤ) * m 0 + (5 : ℤ) * m 1 +
          (6 : ℤ) * m 2 + (26 : ℤ) * m 3) % (28 : ℤ))).toNat) = ((1 * n0 + 1 * n2) % 4) * 28 +
          ((20 * n0 + 5 * n1 + 6 * n2 + 26 * n3) % 28) := by
        have hml_0 : (m 0 + m 2) % (4 : ℤ) = (((1 * n0 + 1 * n2) % 4 : ℕ) : ℤ) := by
          have heq : (m 0 + m 2) = ((1 : ℤ) * (n0 : ℤ) + (1 : ℤ) * (n2 : ℤ)) +
              (4 : ℤ) * ((45 : ℤ) * qd0 + (45 : ℤ) * qd2) := by rw [hm0', hm2']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_1 : ((20 : ℤ) * m 0 + (5 : ℤ) * m 1 + (6 : ℤ) * m 2 + (26 : ℤ) * m 3) % (28 : ℤ) =
            (((20 * n0 + 5 * n1 + 6 * n2 + 26 * n3) % 28 : ℕ) : ℤ) := by
          have heq : ((20 : ℤ) * m 0 + (5 : ℤ) * m 1 + (6 : ℤ) * m 2 + (26 : ℤ) * m 3) =
              ((20 : ℤ) * (n0 : ℤ) + (5 : ℤ) * (n1 : ℤ) + (6 : ℤ) * (n2 : ℤ) +
              (26 : ℤ) * (n3 : ℤ)) + (28 : ℤ) * ((7650 : ℤ) * qd0 + (9225 : ℤ) * qd1 +
              (7560 : ℤ) * qd2 + (11700 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0, hml_1]
        exact (htonat2 _ _ _).symm
      rw [← hce]; exact hpred_40
    simp only [hpf_0]
  have hs_19 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (180 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (0 : ℤ) + qd1 * (180 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (720 : ℤ) + qd1 * (540 : ℤ) + qd2 * (1260 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (2700 : ℤ) + qd1 * (9000 : ℤ) + qd2 * (6300 : ℤ) + qd3 * (12600 : ℤ) →
    (Nat.testBit
      0xe464012baa34ae0a8d5a014283040383914f54800813a39156f9f101701502e4c0ba0994286f7d17427350d642003aa008120ca4bc720a6a0874602c45b361380fd0b6a296a02610b2138985b606f5e817843a9901a00014a9020c72be831881bc070055c20a8f98c7a246090204a293194761594919033010942247a044008501c212dbfc5138b8362b241c583891203c2254096068aee18e53922644a (((129 * n0 + 1246 * n1 + 627 * n2 + 660 * n3) % 1260)) && Nat.testBit 0xf0423ac019c088108386e413700f6a194ce1d870806a0934bb295b83a7d2ca81298851265302c26bc105e8742925203381cb8f111c001ccc05c25d2328ef09f202ab2555085dd4132952400b42159079181a9844523a04785f1454102001a27ea298d709232e77191f (((1 * n1 + 1 * n2) % 2) * 420 + ((164 * n0 + 23 * n1 + 230 * n2 + 1 * n3) % 420))) = true) := by
    clear * - m htonat2 htonat3 hpred_41 hpred_42
    intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm0' hm1' hm2' hm3'
    have hpf_0 : Nat.testBit
        0xe464012baa34ae0a8d5a014283040383914f54800813a39156f9f101701502e4c0ba0994286f7d17427350d642003aa008120ca4bc720a6a0874602c45b361380fd0b6a296a02610b2138985b606f5e817843a9901a00014a9020c72be831881bc070055c20a8f98c7a246090204a293194761594919033010942247a044008501c212dbfc5138b8362b241c583891203c2254096068aee18e53922644a (((129 * n0 + 1246 * n1 + 627 * n2 + 660 * n3) % 1260)) = true := by
      have hce : ((((129 : ℤ) * m 0 + (1246 : ℤ) * m 1 + (627 : ℤ) * m 2 +
          (660 : ℤ) * m 3) % (1260 : ℤ)).toNat) = ((129 * n0 + 1246 * n1 + 627 * n2 +
          660 * n3) % 1260) := by
        have hml_0 : ((129 : ℤ) * m 0 + (1246 : ℤ) * m 1 + (627 : ℤ) * m 2 +
            (660 : ℤ) * m 3) % (1260 : ℤ) = (((129 * n0 + 1246 * n1 + 627 * n2 +
            660 * n3) % 1260 : ℕ) : ℤ) := by
          have heq : ((129 : ℤ) * m 0 + (1246 : ℤ) * m 1 + (627 : ℤ) * m 2 + (660 : ℤ) * m 3) =
              ((129 : ℤ) * (n0 : ℤ) + (1246 : ℤ) * (n1 : ℤ) + (627 : ℤ) * (n2 : ℤ) +
              (660 : ℤ) * (n3 : ℤ)) + (1260 : ℤ) * ((1791 : ℤ) * qd0 + (5161 : ℤ) * qd1 +
              (3927 : ℤ) * qd2 + (6600 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0]
        exact Int.toNat_natCast _
      rw [← hce]; exact hpred_42
    have hpf_1 : Nat.testBit
        0xf0423ac019c088108386e413700f6a194ce1d870806a0934bb295b83a7d2ca81298851265302c26bc105e8742925203381cb8f111c001ccc05c25d2328ef09f202ab2555085dd4132952400b42159079181a9844523a04785f1454102001a27ea298d709232e77191f (((1 * n1 + 1 * n2) % 2) * 420 + ((164 * n0 + 23 * n1 + 230 * n2 + 1 * n3) % 420)) = true := by
      have hce : ((((m 1 + m 2) % (2 : ℤ)) * (420 : ℤ) + (((164 : ℤ) * m 0 + (23 : ℤ) * m 1 +
          (230 : ℤ) * m 2 + m 3) % (420 : ℤ))).toNat) = ((1 * n1 + 1 * n2) % 2) * 420 +
          ((164 * n0 + 23 * n1 + 230 * n2 + 1 * n3) % 420) := by
        have hml_0 : (m 1 + m 2) % (2 : ℤ) = (((1 * n1 + 1 * n2) % 2 : ℕ) : ℤ) := by
          have heq : (m 1 + m 2) = ((1 : ℤ) * (n1 : ℤ) + (1 : ℤ) * (n2 : ℤ)) +
              (2 : ℤ) * ((360 : ℤ) * qd0 + (360 : ℤ) * qd1 + (630 : ℤ) * qd2) := by
                rw [hm1', hm2']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_1 : ((164 : ℤ) * m 0 + (23 : ℤ) * m 1 + (230 : ℤ) * m 2 + m 3) % (420 : ℤ) =
            (((164 * n0 + 23 * n1 + 230 * n2 + 1 * n3) % 420 : ℕ) : ℤ) := by
          have heq : ((164 : ℤ) * m 0 + (23 : ℤ) * m 1 + (230 : ℤ) * m 2 + m 3) =
              ((164 : ℤ) * (n0 : ℤ) + (23 : ℤ) * (n1 : ℤ) + (230 : ℤ) * (n2 : ℤ) +
              (1 : ℤ) * (n3 : ℤ)) + (420 : ℤ) * ((471 : ℤ) * qd0 + (327 : ℤ) * qd1 +
              (705 : ℤ) * qd2 + (30 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0, hml_1]
        exact (htonat2 _ _ _).symm
      rw [← hce]; exact hpred_41
    simp only [hpf_0, hpf_1, Bool.and_self]
  have hs_20 : (∀ n0 n1 n2 n3 : ℕ, ∀ qd0 qd1 qd2 qd3 : ℤ,
    m 0 = (n0 : ℤ) + qd0 * (180 : ℤ) →
    m 1 = (n1 : ℤ) + qd0 * (900 : ℤ) + qd1 * (1260 : ℤ) →
    m 2 = (n2 : ℤ) + qd0 * (900 : ℤ) + qd1 * (0 : ℤ) + qd2 * (1260 : ℤ) →
    m 3 = (n3 : ℤ) + qd0 * (9900 : ℤ) + qd1 * (6300 : ℤ) + qd2 * (6300 : ℤ) + qd3 * (12600 : ℤ) →
    (Nat.testBit
      0xb4c51188928621401c784441a0420ec200600702a0026111d49201462884c48001012808250d200140729840843282842c800651870601c78810220ca40ad4310320032412100c140821028a1400b0000508945100010700000c3a081811b4820c0d4ac3c220d08880314004050478008220c0220011004610a0308b12002060a3ccb6012550004884680400c2806e494830cc0386004480066a33146566a90013c1131420900312d811c408c1100404510f60084021811110a005070e (((1 * n2) % 6) * 252 + ((164 * n0 + 55 * n1 + 25 * n2 + 249 * n3) % 252)) && Nat.testBit 0x7b9e22fedfe57fd6d3aedfedf3bb06b7ff4dbe25390997fb7a8fd2dbbcfd717cbd6a7aa7ff363b7 (((4 * n0 + 175 * n1 + 187 * n2 + 1 * n3) % 315)) && Nat.testBit 0x7ade3f5c64efcf (((1 * n0 + 1 * n3) % 2) * 28 + ((7 * n1 + 1 * n2 + 26 * n3) % 28)) && Nat.testBit 0xff75ff7 (((2 * n0 + 18 * n1 + 14 * n2 + 1 * n3) % 28)) && Nat.testBit 0x1fffff (((5 * n1 + 18 * n3) % 21))) = true) := by
    clear * - m htonat2 htonat3 hpred_43 hpred_44 hpred_45 hpred_46 hpred_47
    intro n0 n1 n2 n3 qd0 qd1 qd2 qd3 hm0' hm1' hm2' hm3'
    have hpf_0 : Nat.testBit
        0xb4c51188928621401c784441a0420ec200600702a0026111d49201462884c48001012808250d200140729840843282842c800651870601c78810220ca40ad4310320032412100c140821028a1400b0000508945100010700000c3a081811b4820c0d4ac3c220d08880314004050478008220c0220011004610a0308b12002060a3ccb6012550004884680400c2806e494830cc0386004480066a33146566a90013c1131420900312d811c408c1100404510f60084021811110a005070e (((1 * n2) % 6) * 252 + ((164 * n0 + 55 * n1 + 25 * n2 + 249 * n3) % 252)) = true := by
      have hce : ((((m 2) % (6 : ℤ)) * (252 : ℤ) + (((164 : ℤ) * m 0 + (55 : ℤ) * m 1 +
          (25 : ℤ) * m 2 + (249 : ℤ) * m 3) % (252 : ℤ))).toNat) =
          ((1 * n2) % 6) * 252 + ((164 * n0 + 55 * n1 + 25 * n2 + 249 * n3) % 252) := by
        have hml_0 : (m 2) % (6 : ℤ) = (((1 * n2) % 6 : ℕ) : ℤ) := by
          have heq : (m 2) = ((1 : ℤ) * (n2 : ℤ)) + (6 : ℤ) * ((150 : ℤ) * qd0 +
              (210 : ℤ) * qd2) := by rw [hm2']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_1 : ((164 : ℤ) * m 0 + (55 : ℤ) * m 1 + (25 : ℤ) * m 2 +
            (249 : ℤ) * m 3) % (252 : ℤ) = (((164 * n0 + 55 * n1 + 25 * n2 +
            249 * n3) % 252 : ℕ) : ℤ) := by
          have heq : ((164 : ℤ) * m 0 + (55 : ℤ) * m 1 + (25 : ℤ) * m 2 + (249 : ℤ) * m 3) =
              ((164 : ℤ) * (n0 : ℤ) + (55 : ℤ) * (n1 : ℤ) + (25 : ℤ) * (n2 : ℤ) +
              (249 : ℤ) * (n3 : ℤ)) + (252 : ℤ) * ((10185 : ℤ) * qd0 + (6500 : ℤ) * qd1 +
              (6350 : ℤ) * qd2 + (12450 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0, hml_1]
        exact (htonat2 _ _ _).symm
      rw [← hce]; exact hpred_44
    have hpf_1 : Nat.testBit
        0x7b9e22fedfe57fd6d3aedfedf3bb06b7ff4dbe25390997fb7a8fd2dbbcfd717cbd6a7aa7ff363b7 (((4 *
        n0 + 175 * n1 + 187 * n2 + 1 * n3) % 315)) = true := by
      have hce : ((((4 : ℤ) * m 0 + (175 : ℤ) * m 1 + (187 : ℤ) * m 2 + m 3) % (315 : ℤ)).toNat) =
          ((4 * n0 + 175 * n1 + 187 * n2 + 1 * n3) % 315) := by
        have hml_0 : ((4 : ℤ) * m 0 + (175 : ℤ) * m 1 + (187 : ℤ) * m 2 + m 3) % (315 : ℤ) =
            (((4 * n0 + 175 * n1 + 187 * n2 + 1 * n3) % 315 : ℕ) : ℤ) := by
          have heq : ((4 : ℤ) * m 0 + (175 : ℤ) * m 1 + (187 : ℤ) * m 2 + m 3) =
              ((4 : ℤ) * (n0 : ℤ) + (175 : ℤ) * (n1 : ℤ) + (187 : ℤ) * (n2 : ℤ) +
              (1 : ℤ) * (n3 : ℤ)) + (315 : ℤ) * ((1068 : ℤ) * qd0 + (720 : ℤ) * qd1 +
              (768 : ℤ) * qd2 + (40 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0]
        exact Int.toNat_natCast _
      rw [← hce]; exact hpred_45
    have hpf_2 : Nat.testBit 0x7ade3f5c64efcf (((1 * n0 + 1 * n3) % 2) * 28 + ((7 * n1 + 1 * n2 +
        26 * n3) % 28)) = true := by
      have hce : ((((m 0 + m 3) % (2 : ℤ)) * (28 : ℤ) + (((7 : ℤ) * m 1 + m 2 +
          (26 : ℤ) * m 3) % (28 : ℤ))).toNat) = ((1 * n0 + 1 * n3) % 2) * 28 + ((7 * n1 + 1 * n2 +
          26 * n3) % 28) := by
        have hml_0 : (m 0 + m 3) % (2 : ℤ) = (((1 * n0 + 1 * n3) % 2 : ℕ) : ℤ) := by
          have heq : (m 0 + m 3) = ((1 : ℤ) * (n0 : ℤ) + (1 : ℤ) * (n3 : ℤ)) +
              (2 : ℤ) * ((5040 : ℤ) * qd0 + (3150 : ℤ) * qd1 + (3150 : ℤ) * qd2 +
              (6300 : ℤ) * qd3) := by rw [hm0', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        have hml_1 : ((7 : ℤ) * m 1 + m 2 + (26 : ℤ) * m 3) % (28 : ℤ) =
            (((7 * n1 + 1 * n2 + 26 * n3) % 28 : ℕ) : ℤ) := by
          have heq : ((7 : ℤ) * m 1 + m 2 + (26 : ℤ) * m 3) = ((7 : ℤ) * (n1 : ℤ) +
              (1 : ℤ) * (n2 : ℤ) + (26 : ℤ) * (n3 : ℤ)) + (28 : ℤ) * ((9450 : ℤ) * qd0 +
              (6165 : ℤ) * qd1 + (5895 : ℤ) * qd2 + (11700 : ℤ) * qd3) := by
                rw [hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0, hml_1]
        exact (htonat2 _ _ _).symm
      rw [← hce]; exact hpred_46
    have hpf_3 : Nat.testBit 0xff75ff7 (((2 * n0 + 18 * n1 + 14 * n2 + 1 * n3) % 28)) = true := by
      have hce : ((((2 : ℤ) * m 0 + (18 : ℤ) * m 1 + (14 : ℤ) * m 2 + m 3) % (28 : ℤ)).toNat) =
          ((2 * n0 + 18 * n1 + 14 * n2 + 1 * n3) % 28) := by
        have hml_0 : ((2 : ℤ) * m 0 + (18 : ℤ) * m 1 + (14 : ℤ) * m 2 + m 3) % (28 : ℤ) =
            (((2 * n0 + 18 * n1 + 14 * n2 + 1 * n3) % 28 : ℕ) : ℤ) := by
          have heq : ((2 : ℤ) * m 0 + (18 : ℤ) * m 1 + (14 : ℤ) * m 2 + m 3) =
              ((2 : ℤ) * (n0 : ℤ) + (18 : ℤ) * (n1 : ℤ) + (14 : ℤ) * (n2 : ℤ) +
              (1 : ℤ) * (n3 : ℤ)) + (28 : ℤ) * ((1395 : ℤ) * qd0 + (1035 : ℤ) * qd1 +
              (855 : ℤ) * qd2 + (450 : ℤ) * qd3) := by rw [hm0', hm1', hm2', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0]
        exact Int.toNat_natCast _
      rw [← hce]; exact hpred_43
    have hpf_4 : Nat.testBit 0x1fffff (((5 * n1 + 18 * n3) % 21)) = true := by
      have hce : ((((5 : ℤ) * m 1 + (18 : ℤ) * m 3) % (21 : ℤ)).toNat) =
          ((5 * n1 + 18 * n3) % 21) := by
        have hml_0 : ((5 : ℤ) * m 1 + (18 : ℤ) * m 3) % (21 : ℤ) =
            (((5 * n1 + 18 * n3) % 21 : ℕ) : ℤ) := by
          have heq : ((5 : ℤ) * m 1 + (18 : ℤ) * m 3) = ((5 : ℤ) * (n1 : ℤ) +
              (18 : ℤ) * (n3 : ℤ)) + (21 : ℤ) * ((8700 : ℤ) * qd0 + (5700 : ℤ) * qd1 +
              (5400 : ℤ) * qd2 + (10800 : ℤ) * qd3) := by rw [hm1', hm3']; ring
          rw [heq, Int.add_mul_emod_self_left]; push_cast; rfl
        rw [hml_0]
        exact Int.toNat_natCast _
      rw [← hce]; exact hpred_47
    simp only [hpf_0, hpf_1, hpf_2, hpf_3, hpf_4, Bool.and_self]
  exact ⟨hs_18, hs_19, hs_20⟩

end SingmastersConjecture
