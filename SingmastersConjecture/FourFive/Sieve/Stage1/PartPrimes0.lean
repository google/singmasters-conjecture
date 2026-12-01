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
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierData1
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierData2
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierData3
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierData4
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierData5
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierGlue0

/-!
# Mordell–Weil Sieve Stage 1 PartPrimes0 (Pillar 6)

Proves `sieve45_stage1_part_primes_0` via unified kernel-verified certificates.
-/

@[expose] public section

namespace SingmastersConjecture

set_option linter.style.longLine false in
/-- Stage 1 bootstrap certificate (`PartPrimes0`). -/
theorem sieve45_stage1_part_primes_0 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    (Nat.testBit 0x132 (((m 0 + (4 : ℤ) * m 1 + (8 : ℤ) * m 2 + m 3) % (9 : ℤ)).toNat) =
      true) ∧ ((Nat.testBit 0x9f2 ((((8 : ℤ) * m 0 + (7 : ℤ) * m 1 + m 2 +
      (4 : ℤ) * m 3) % (12 : ℤ)).toNat) = true) ∧ ((Nat.testBit 0x12f34 ((((9 : ℤ) * m 0 +
      (2 : ℤ) * m 1 + (10 : ℤ) * m 2 + (10 : ℤ) * m 3) % (18 : ℤ)).toNat) =
      true) ∧ ((Nat.testBit
      0x80001040000000000041000020000000000000000000002000010000000000100000800000000000000000000010020000002002800000080100000000000100000000000000400000000100004000000000000000 ((((((m 1 + m 2) % (2 : ℤ)) * (2 : ℤ) + ((m 0 + m 1 + m 2 + m 3) % (2 : ℤ))) * (180 : ℤ) + (((125 : ℤ) * m 0 + (41 : ℤ) * m 1 + (120 : ℤ) * m 2 + (136 : ℤ) * m 3) % (180 : ℤ)))).toNat) = true) ∧ ((Nat.testBit 0x400121800401285110604a800ec ((((m 0 + m 2) % (4 : ℤ)) * (28 : ℤ) + (((20 : ℤ) * m 0 + (5 : ℤ) * m 1 + (6 : ℤ) * m 2 + (26 : ℤ) * m 3) % (28 : ℤ))).toNat) = true) ∧ ((Nat.testBit 0x35418d5e51e (((m 0 + (2 : ℤ) * m 1 + (28 : ℤ) * m 2 + (15 : ℤ) * m 3) % (42 : ℤ)).toNat) = true) ∧ ((Nat.testBit 0xe735ed67e759b7 ((((2 : ℤ) * m 0 + (18 : ℤ) * m 1 + (14 : ℤ) * m 2 + m 3) % (56 : ℤ)).toNat) = true) ∧ ((Nat.testBit 0x80801c114404c18710b82008c810c0107 (((((3 : ℤ) * m 0 + (2 : ℤ) * m 1 + m 2) % (4 : ℤ)) * (36 : ℤ) + (((2 : ℤ) * m 0 + (14 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) % (36 : ℤ))).toNat) = true) ∧ ((Nat.testBit 0x1fb ((((4 : ℤ) * m 0 + (4 : ℤ) * m 1 + (4 : ℤ) * m 2 + m 3) % (9 : ℤ)).toNat) = true) ∧ ((Nat.testBit 0xceffff ((((7 : ℤ) * m 0 + (23 : ℤ) * m 1 + (15 : ℤ) * m 2 + m 3) % (24 : ℤ)).toNat) = true) ∧ ((Nat.testBit 0xfbfff3 ((((m 1) % (2 : ℤ)) * (12 : ℤ) + (((4 : ℤ) * m 0 + (9 : ℤ) * m 1 + (7 : ℤ) * m 2 + m 3) % (12 : ℤ))).toNat) = true) ∧ ((Nat.testBit 0x7ade3f5c64efcf ((((m 0 + m 3) % (2 : ℤ)) * (28 : ℤ) + (((7 : ℤ) * m 1 + m 2 + (26 : ℤ) * m 3) % (28 : ℤ))).toNat) = true) ∧ ((Nat.testBit 0x1cb10260050b0180180424a0208080cd882418211a1080481522542551300124030a9000222200a ((((m 0 + (2 : ℤ) * m 1) % (3 : ℤ)) * (105 : ℤ) + (((11 : ℤ) * m 0 + (101 : ℤ) * m 1 + (17 : ℤ) * m 2 + m 3) % (105 : ℤ))).toNat) = true) ∧ ((Nat.testBit 0xf72af7acfffeefc7bf733 ((((m 2) % (2 : ℤ)) * (42 : ℤ) + (((22 : ℤ) * m 0 + (4 : ℤ) * m 1 + (34 : ℤ) * m 2 + m 3) % (42 : ℤ))).toNat) = true) ∧ ((Nat.testBit 0x2c462e8a1f8c2170099001a078094201002020a100120112a308b4053b1cdc022b4aae8ee69 ((((3 : ℤ) * m 0 + (278 : ℤ) * m 1 + (295 : ℤ) * m 2 + (10 : ℤ) * m 3) % (300 : ℤ)).toNat) = true) ∧ ((Nat.testBit 0xc4150789216224087064008047439c043420002e34802da0780433226040042ea0014aa480011110c40a0229402c74812a242d95014d000 ((((285 : ℤ) * m 0 + (404 : ℤ) * m 1 + (422 : ℤ) * m 2 + (18 : ℤ) * m 3) % (450 : ℤ)).toNat) = true) ∧ ((Nat.testBit 0x1001600200005008000a20003080004400000000a0402000008000001000001000000001000000004026000200000000200020000404041000800000000000080000804100000010000004014008000000006010008040a00000000000002180000000024004000000c001100001099040042400001108000081200000002000080200100804000020000400000000000000008600024000002044080020000004000000000150000000100000004080020840000010404000000000002804001004000081000400011000001000000000009020000240800026840041125 ((((m 1) % (2 : ℤ)) * (900 : ℤ) + (((450 : ℤ) * m 0 + (775 : ℤ) * m 1 + (865 : ℤ) * m 2 + (18 : ℤ) * m 3) % (900 : ℤ))).toNat) = true) ∧ ((Nat.testBit 0x1fffff ((((5 : ℤ) * m 1 + (18 : ℤ) * m 3) % (21 : ℤ)).toNat) = true) ∧ ((Nat.testBit 0x80010084080012080040806000000000510000000000004401b80c54000001002000840000000600484000202000100000081220010481801460000441000020200000010002040c000220090c000000003009100240000004c0211038000040006120188000200090860000202000000184400100504102010008902300000000080800040400800000001200200000000054602b00460000000000801000030000040200002018000007010002040004800282020080040040400404004006008480808080004 (((((7 : ℤ) * m 0 + (5 : ℤ) * m 1 + (2 : ℤ) * m 3) % (8 : ℤ)) * (200 : ℤ) + (((115 : ℤ) * m 0 + (156 : ℤ) * m 1 + (198 : ℤ) * m 2 + (5 : ℤ) * m 3) % (200 : ℤ))).toNat) = true) ∧ ((Nat.testBit 0x2c1002b0494104d121989a3200a082e0f4a00193a210d060100050be05609091c208021a00699046a10185b64074b191600eb4745238410a8003482222113 ((((m 1 + m 2) % (2 : ℤ)) * (252 : ℤ) + (((199 : ℤ) * m 0 + (223 : ℤ) * m 1 + (141 : ℤ) * m 2 + m 3) % (252 : ℤ))).toNat) = true) ∧ ((Nat.testBit 0x3ffffffffff ((((5 : ℤ) * m 0 + (30 : ℤ) * m 1 + (38 : ℤ) * m 2 + m 3) % (42 : ℤ)).toNat) = true) ∧ ((Nat.testBit 0x3fffffff ((((24 : ℤ) * m 0 + (4 : ℤ) * m 1 + (26 : ℤ) * m 2 + m 3) % (30 : ℤ)).toNat) = true) ∧ ((Nat.testBit 0xfffffffffff7fffefff7 ((((m 1 + m 2) % (2 : ℤ)) * (40 : ℤ) + (((26 : ℤ) * m 0 + (33 : ℤ) * m 1 + (33 : ℤ) * m 2 + m 3) % (40 : ℤ))).toNat) = true) ∧ ((Nat.testBit 0xbdeab7b9affebaece6dcfcbfbf67ecd9f36ed992fbcf7d73f69bbb ((((m 1 + m 2) % (3 : ℤ)) * (72 : ℤ) + (((71 : ℤ) * m 0 + (40 : ℤ) * m 1 + (70 : ℤ) * m 2 + (54 : ℤ) * m 3) % (72 : ℤ))).toNat) = true) ∧ ((Nat.testBit 0xeffffffffffffff ((((48 : ℤ) * m 0 + (23 : ℤ) * m 1 + (13 : ℤ) * m 2 + m 3) % (60 : ℤ)).toNat) = true) ∧ ((Nat.testBit 0x18045a2ef1f78e3a60ad5d784c2f28715b16717a2814286a5222a77651250ef11600815a38739a91ca5391c58c5191e7329009d5f42c86baac05971a42f7bd37b147 ((((508 : ℤ) * m 0 + (196 : ℤ) * m 1 + (282 : ℤ) * m 2 + m 3) % (525 : ℤ)).toNat) = true) ∧ ((Nat.testBit 0x7b9e22fedfe57fd6d3aedfedf3bb06b7ff4dbe25390997fb7a8fd2dbbcfd717cbd6a7aa7ff363b7 ((((4 : ℤ) * m 0 + (175 : ℤ) * m 1 + (187 : ℤ) * m 2 + m 3) % (315 : ℤ)).toNat) = true) ∧ ((Nat.testBit 0x3ffffffffff ((((40 : ℤ) * m 0 + (3 : ℤ) * m 1 + (36 : ℤ) * m 2 + (7 : ℤ) * m 3) % (42 : ℤ)).toNat) = true) ∧ ((Nat.testBit 0x108020000000000400208040012a00080000080040000000000002000400000008000000000000211000000001000080008000000800000000200000000a002300020180008000020002000044000000065000000000810000010080000010040000000002004000000000000000000010800000404010000800000080000200000100600000000000000000080005000002000000000000000000080002420000a00040100400000000000000040000080300304000000080000020000000200000000000400020080002820124400040004000800040004000000000800000000000000000400000000000000000000000040000010000200001000000000000008005400a8000000000000000000000000000004000100000000008000800000000000004000000000000800002004404000200040000000049009280002000000040000000000800020048000042000002000881002000004000100004000000000284000200000000082000020500000000000080000100800004000000000000000c000010000000000000002040100404000000100000100000004000000400801000004000100080000010000002000000000cc0000040440000800000000000020080018000a0400000200000000000000022000000080000000091000000000000001000000040000000000400000000200200202081000402080040000000000802000000080000480100480200000000000020000018040201020000000000000000000000000058400000000000020000000008000420001000000000040010108080020000000010801000101000002400000000000080000000000010004000000004000808000000000010000000000000100200400000002020000000000000000000000000100000000000000000080000000000000000000600000004000000000000000000000200000008100040000500000400008000090410800000002100000100000000000020000000000000400000c00000000080000000020000000100400040000001000000000000000010004010000400000000000001001420000000210002080100018000000000000850010008a000000000400010040010004000000001000100000004000441000000028000041000000601008400000004000000000009000000000000004011000000000210002010028000400000600404001020002000800000010020000000000040000000c0000000080020001000008000000100000000100080000000400000000001000000000800000080000000000000000000000000002020000042000204100004800008000000000000080008000000020010021010000000000202101000020010010000000840102000000000800000000000000000020000000020000000000000010280400000000000000000000080200000a010002 ((((m 1 + m 2) % (2 : ℤ)) * (4200 : ℤ) + (((1844 : ℤ) * m 0 + (1493 : ℤ) * m 1 + (2540 : ℤ) * m 2 + m 3) % (4200 : ℤ))).toNat) = true) ∧ (Nat.testBit 0xb4c51188928621401c784441a0420ec200600702a0026111d49201462884c48001012808250d200140729840843282842c800651870601c78810220ca40ad4310320032412100c140821028a1400b0000508945100010700000c3a081811b4820c0d4ac3c220d08880314004050478008220c0220011004610a0308b12002060a3ccb6012550004884680400c2806e494830cc0386004480066a33146566a90013c1131420900312d811c408c1100404510f60084021811110a005070e ((((m 2) % (6 : ℤ)) * (252 : ℤ) + (((164 : ℤ) * m 0 + (55 : ℤ) * m 1 + (25 : ℤ) * m 2 + (249 : ℤ) * m 3) % (252 : ℤ))).toNat) = true))))))))))))))))))))))))))))) :=
  by
  exact ⟨hp_3 hArith hComb m hgp, hp_13 hArith hComb m hgp, hp_17 hArith hComb m hgp, hp_23 hArith
    hComb m hgp, hp_41 hArith hComb m hgp, hp_59 hArith hComb m hgp, hp_61 hArith hComb m hgp,
    hp_71 hArith hComb m hgp, hp_83 hArith hComb m hgp, hp_101 hArith hComb m hgp, hp_103 hArith
    hComb m hgp, hp_127 hArith hComb m hgp, hp_151 hArith hComb m hgp, hp_157 hArith hComb m hgp,
    hp_193 hArith hComb m hgp, hp_233 hArith hComb m hgp, hp_251 hArith hComb m hgp, hp_331 hArith
    hComb m hgp, hp_337 hArith hComb m hgp, hp_383 hArith hComb m hgp, hp_389 hArith hComb m hgp,
    hp_397 hArith hComb m hgp, hp_461 hArith hComb m hgp, hp_547 hArith hComb m hgp, hp_563 hArith
    hComb m hgp, hp_617 hArith hComb m hgp, hp_661 hArith hComb m hgp, hp_787 hArith hComb m hgp,
    hp_809 hArith hComb m hgp, hp_977 hArith hComb m hgp⟩

end SingmastersConjecture
