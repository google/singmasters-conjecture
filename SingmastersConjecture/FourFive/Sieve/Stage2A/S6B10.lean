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
# Mordell–Weil Sieve Stage 2A S6B10 (Pillar 6)

Proves `sieve45_stage2a_s6_b10` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S6B10`). -/
theorem sieve45_stage2a_s6_b10 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (8637829200 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)),
      [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((15 : ℤ) * u 0 + (1 : ℤ) * u 1 +
      (1 : ℤ) * u 2 + (35 : ℤ) * u 3) % (41 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]),
      (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (0 : ℤ) * u 1 + (16 : ℤ) * u 2 +
      (36 : ℤ) * u 3) % (41 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]),
      (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]),
      (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (36 : ℤ) * u 1 + (4 : ℤ) * u 2 +
      (16 : ℤ) * u 3) % (41 : ℤ)).toNat) = true) :=
  by
  have hsub_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((-1 : ℤ), (1 : ℤ), (1 : ℤ),
      (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((15 : ℤ) * u 0 +
      (1 : ℤ) * u 1 + (1 : ℤ) * u 2 + (35 : ℤ) * u 3) % (41 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 479 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 479) ≠ 0 := by decide
      have h2 : (2 : ZMod 479) ≠ 0 := by decide
      have : Fact (Nat.Prime 479) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 479) ≠ 0) := ⟨h5⟩
      rcases hArith 479 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 479 hp h2
      rcases hComb.2.2.2.2.2.1 479 8637829200 943 138 1 903 240 1 ((215, 127, 179, 222))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((138 : ℕ) : ℤ) * u 0 + ((1 : ℕ) : ℤ) * u 1 + ((903 : ℕ) : ℤ) * u 2 +
          ((240 : ℕ) : ℤ) * u 3) % (41 : ℤ)) =
          (((15 : ℤ) * u 0 + (1 : ℤ) * u 1 + (1 : ℤ) * u 2 + (35 : ℤ) * u 3) % (41 : ℤ)) := by
        rw [show (((138 : ℕ) : ℤ) * u 0 + ((1 : ℕ) : ℤ) * u 1 + ((903 : ℕ) : ℤ) * u 2 +
            ((240 : ℕ) : ℤ) * u 3) =
          ((15 : ℤ) * u 0 + (1 : ℤ) * u 1 + (1 : ℤ) * u 2 + (35 : ℤ) * u 3) +
            (41 : ℤ) * ((3 : ℤ) * u 0 + (0 : ℤ) * u 1 + (22 : ℤ) * u 2 + (5 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((8637829200 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 479 96 8637829200 41 943 138 1 903 240 ((215, 127, 179,
          222)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 275)
        ([Sum.inr (false, s45Deg2 472 258 104 131),
            Sum.inl ([(0, 0x2c001301c901b201cf011200f0019a014000b101bd0002008800e60043007f), (0,
              0x15f00f600fa013c01b100b200f201470113012d004400d7002900f300ee0178), (0,
              0x19a01d6012c01b8008c006a000b00a901ab002c012f01070119006600ab0169), (0,
              0xf700f4013801b101d600840055015f0144018e01d1009b00c900eb01d500ed), (0,
              0x12b0164018e01320155006c0060017401b800490147007901d0012c016b0157), (0,
              0x6e01d9013a001b017501bf01dc00dc003900de0149005f015b019a01430113), (0,
              0x15900c2003700f701ad018f0046019c00fe000401c5018001c5003c00a3005a), (0,
              0x1a0019001650112014501cc0060010c003c01600079017001d0019e01560192), (0,
              0x15501b0017c006f005000a2015f0061017e01b301dd0155007a00eb00730098), (1,
              0x11b002a018b0061000101700072001a), (2, 0x1c8014901300154), (4, 198)], (425, 322,
              226, 163)),
            Sum.inr (false, s45Deg1 82 61),
            Sum.inr (false, s45Deg2 8 226 426 405),
            Sum.inl ([(0, 0x19e01db008d0159009501c300f80185017701120009003101860162019e0076), (0,
              0x195009a0179016601d6014d013701bf00c501560121004b01b6012201ca00d5), (0,
              0x2c01aa00a30183002500680139009501d3018d00d300a50112005b0091017c), (0,
              0x10900a900c50076016a00c20115006f006200a1014000a1011800ae004e01a2), (0,
              0x14800df015800a301d60155012001590085016800250044013a000a013e0199), (0,
              0xd4017500e300590021003d002300e6003001c7007500ee0148018200e70199), (0,
              0x1601b90190003b0018007d018101540054010d00aa01bd0194009500f9017d), (0,
              0x192003901ca00e300a900710096015c0079009b00a0019801da002300b000ee), (0,
              0xce007401a400760141014001a1001c006c016a004601750188011a0199013a), (0,
              0xc101b90142012b009c0013016c0178004800a9018c012e0004006a007b01d1), (0,
              0x12d011f011f01b4019800a001a6015d00d2013501a3018700b901b3002601c4), (0,
              0xbd00c9019b01d40057006c010d00e3013d00ad01cd019300ee002f005c015a), (0,
              0x14700ba00d0016d00c200590146009a002200ca0165008a001c01310107015e), (0,
              0x850018000f0148012400720193011001290076015101db00b4011701b90165), (0,
              0x1aa0171010b01db0180015d00720102019101b8009c00f1013f009e005600ff), (0,
              0x11000bd017400a6018a0135005c00d600c501bf009c017300d201510164005c)], (358, 233, 159,
              313)),
            Sum.inl ([(0, 0x170000800b90165003700b7004200a801d200a6002a00e10018014b012c0179), (0,
              0x67001a00db01b3002d01bc011a0191005a000e01aa008f00bd01d900970072), (0,
              0x39005b00470098010400a50122014d011801dd0115005b0031001d01700197), (0,
              0xc801960153004f00b5002101b300d70136006f008800ce000e010601a2003e), (0,
              0x94010501db006e006e004f002501850097006400e9001501cf001700140050), (0,
              0xed017900e900fa00a80017008501c001500068017201cc018f00590053003b), (0,
              0x16c00b6011d010401d100200097004100bf0078003100530038009b00a701bf), (0,
              0xd301db01080155014d01b4008d001c00c1005e004a00c101070110003b0073), (0,
              0xf401da005b015301ac00420051010300f901d200fc015300f000b800d700fd), (0,
              0x41000a00890060006601310156008101b900d300a80161016301a1004801a8), (0,
              0x15200ac00fb01d10177004700ff013d003500a800cb010c00e4007f00cd009c), (0,
              0x14b01d9017d01ba013e013a00c6005100cb004800bc019f01cf002c00da00c8), (0,
              0x1c5019a0004002a01a901c00052017a00de01d6003401c600c2003600720023), (0,
              0x17001cd019b01270151018b016200960164013201d20153008101ac0078010f), (0,
              0x10b01860102009901030195019f006601a301a20143016e0177015b00440019), (0,
              0x350107008f00df017700b1017200760117006501b801b601cb016d01db00d9)], (97, 255, 237,
              69)),
            Sum.inl ([(0, 0x1a400d8001f00ca00da010500b2017a009f009d00200001014f012a012b01b4), (0,
              0x9701d2012d006800aa014c0088014200e4017a0178016e0054012e015c0030), (0,
              0xb401cd0150017c01a9016a00610117005d0061012c008300d4004b0148010d)], (369, 219, 71,
              313)),
            Sum.inr (false, s45Deg1 294 429),
            Sum.inr (false, s45Deg2 265 194 268 80),
            Sum.inl ([(0, 0x7019c01dd016c002600a00174011c00e90148017d00740128008f006201b6), (0,
              0xef006f01b40130016200210022010a003a00fe00f601a9000e00a60060017f), (0,
              0x9001be0021003c001a012f00bd0006017a011d018e01dd00c10009014400ab), (0,
              0x171015101b0012100f40007019a01130126010a018d01220062013201c90102), (0,
              0x29007b00fc0112010e01a1017501a100d501b500d9001a004900eb006101a2), (0,
              0xfe002600f1002a018d010001ba009600ac00c10071003701ac001c00c2001f), (0,
              0x169009a019a014901980112009f00dc00430036018a01870057015501120060), (0,
              0x1a100cc0147006f00720115002b005c012a008a00ef0145009e005f01a301d4), (0,
              0x18400bf006200360075017500b80178017300d4003400d900730040011500c9), (0,
              0x10f01b301c9007c00bd014d0028007c002101aa019b00fe016c007d01de012f), (0,
              0x116010401020183012d018f0195015d0088018c012e006c00e5004501af00db), (0,
              0x34013c0084013c00d3003a00f701c5008201b801a5009c0165012f019a0005), (0,
              0xa400c4003c0010012a01bf013c000a013b011f01d9017f013700ab0004002f), (1,
              0xb7008d014100c5011600ba00e20105), (2, 0x76008801070150)], (207, 208, 208, 108))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hsub_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)),
      [0]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (0 : ℤ) * u 1 + (16 : ℤ) * u 2 +
      (36 : ℤ) * u 3) % (41 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 383 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 383) ≠ 0 := by decide
      have h2 : (2 : ZMod 383) ≠ 0 := by decide
      have : Fact (Nat.Prime 383) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 383) ≠ 0) := ⟨h5⟩
      rcases hArith 383 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 383 hp h2
      rcases hComb.2.2.2.2.2.1 383 8637829200 287 1 205 180 159 0 ((224, 155, 326, 179))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((205 : ℕ) : ℤ) * u 1 + ((180 : ℕ) : ℤ) * u 2 +
          ((159 : ℕ) : ℤ) * u 3) % (41 : ℤ)) =
          (((1 : ℤ) * u 0 + (0 : ℤ) * u 1 + (16 : ℤ) * u 2 + (36 : ℤ) * u 3) % (41 : ℤ)) := by
        rw [show (((1 : ℕ) : ℤ) * u 0 + ((205 : ℕ) : ℤ) * u 1 + ((180 : ℕ) : ℤ) * u 2 +
            ((159 : ℕ) : ℤ) * u 3) =
          ((1 : ℤ) * u 0 + (0 : ℤ) * u 1 + (16 : ℤ) * u 2 + (36 : ℤ) * u 3) +
            (41 : ℤ) * ((0 : ℤ) * u 0 + (5 : ℤ) * u 1 + (4 : ℤ) * u 2 + (3 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((8637829200 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 383 230 8637829200 41 287 1 205 180 159 ((224, 155, 326,
            179)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 3 25)
          ([Sum.inr (false, s45Deg2 218 204 351 101),
            Sum.inl ([(0, 0x8000ee009f0039015b0179006f0049008a011900d8017b0100000f01730156), (0,
              0x1480166011f005600ea001b001c00ed00d3013900d400aa009800e800480171), (0,
              0x95017d0033005b008b008100f700e9006c007b00d6001c0150016d010b0162), (0,
              0x14500940135005d00f100cb007b0166001f0092015d012f01540104006500db), (0,
              0x104017d003f00c800c600e0006200f900eb003f000500800102006900b300f5), (0,
              0x14a00d200ed0109014100780105002b0030012800c600610050011d00d20135), (0,
              0xef00e500ff010000050022006600ce001b017400c2002d0075004d01340126), (0,
              0x14000d200fe006b00ca008f012c007700e3002d00030083015000fe011b0116), (0,
              0xb9017000c5000a01210026000a00ae007e0029003700c800b7005d00df009c), (0,
              0x1010169009f013f0088003a00cb016b000f0081002c00c90014010e00ef0020), (0,
              0x17d00f0014300b2000b005b012c016b002500dd00c600f9003a003500b30056), (1,
              0x7c015600b500370107005400c800fb)], (316, 147, 340, 246)),
            Sum.inr (false, s45Deg2 357 351 93 138),
            Sum.inr (false, s45Deg2 14 171 231 250),
            Sum.inl ([(0, 0x11d0158016f008b002300f800cb00c4000c0132016200ad0120011b00be017c), (1,
              0xd100400002014a00b3004600f10039), (3, 0x3700e1)], (266, 358, 301, 362)),
            Sum.inr (false, s45Deg2 225 55 37 354),
            Sum.inr (false, s45Deg2 28 128 319 118),
            Sum.inl ([(2, 0x3c00760073004f), (4, 333)], (171, 159, 358, 126)),
            Sum.inr (false, s45Deg1 320 266),
            Sum.inr (false, s45Deg2 70 361 224 289),
            Sum.inl ([(0, 0xe6011b00b300110149001700c1017000f7006b008700ee00bf0101012e00d3), (0,
              0x5301710039016d003e0098016f010e004700ca0155005800ff000a00e80092), (3, 0xed0163), (4,
              146)], (206, 68, 175, 136)),
            Sum.inr (false, s45Deg2 165 310 121 380),
            Sum.inr (false, s45Deg2 254 235 261 39),
            Sum.inl ([(0, 0x7d00c0012d00db014600f6008e0033015200b60020000b0039016200e7002a), (1,
              0x7b000d015f00dd009100170067003f), (3, 0x133010d), (4, 102)], (157, 74, 278, 201))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 383 230 8637829200 41 287 1 205 180 159 ((224, 155, 326,
            179)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 275)
          ([Sum.inr (false, s45Deg2 184 164 166 55),
            Sum.inl ([(0, 0x4100c1008500aa010e000201020006017700390138014e006e00d0017b011f), (0,
              0x17701480053014d00e90060008001580137004e012300ad014c008400170118), (0,
              0x169012a004e00bb005c00a5012c00790028005e00ee00630158003300ef0142), (0,
              0x1b016600f40109006d005100f6015b00f80137007d00db00d80019011d003f), (0,
              0x1090134003e001e00de009d0073000100a7003f0024014e01170010008f008b), (0,
              0x158015800e50116010200240086007c003d005401310105008f007801080032), (0,
              0x17201230085005700d3005a015800f4011800ac00e8001601040109012500d4), (0,
              0x4e0059014f0085014e017d00b6014000f500ba0120001f008300d300680175), (3, 0x113011d)],
              (271, 111, 25, 363)),
            Sum.inr (false, s45Deg1 263 268),
            Sum.inr (false, s45Deg2 4 378 191 197),
            Sum.inl ([(0, 0x14c00df00250072015b000b014900730044016b00d9016c00470157003f00ce), (0,
              0x15900e40152009a00220129015b00d3014f00490035010e0008015900b800f3), (0,
              0x4c0030007c016d001500d30111013f006a01280045000701790032000300a6), (0,
              0x15400e4004e005f00ca001b007501400121015400db017a009f013a014b017e), (0,
              0x13200b200c3013c0057008401020116001e012e00780091001900d801680084), (0,
              0x7e0054008f007600fa01080070005d0040005e0102013b007900c800990009), (0,
              0xd1006b00e3009a0058010401540012015400ff001e0024008c0110000c0090), (0,
              0x370051003700a0001500d8010d008e003500e8005100e8004900e30111012b), (0,
              0x150006f006c005000d5004000cc00ff007a01630039003e005a017200c40056), (1,
              0xba011101310075002b003d015700a8), (4, 308)], (379, 250, 178, 113))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hsub_2 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)),
      [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)),
      [0]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (36 : ℤ) * u 1 + (4 : ℤ) * u 2 +
      (16 : ℤ) * u 3) % (41 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 4621 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 4621) ≠ 0 := by decide
      have h2 : (2 : ZMod 4621) ≠ 0 := by decide
      have : Fact (Nat.Prime 4621) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 4621) ≠ 0) := ⟨h5⟩
      rcases hArith 4621 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 4621 hp h2
      rcases hComb.2.2.2.2.2.1 4621 8637829200 41 1 36 4 16 0 ((4525, 483, 3445, 531))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((36 : ℕ) : ℤ) * u 1 + ((4 : ℕ) : ℤ) * u 2 +
          ((16 : ℕ) : ℤ) * u 3) % (41 : ℤ)) =
          (((1 : ℤ) * u 0 + (36 : ℤ) * u 1 + (4 : ℤ) * u 2 + (16 : ℤ) * u 3) % (41 : ℤ)) := by
        push_cast; rfl
      have hmu' : m - v = ((8637829200 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 4621 3697 8637829200 41 41 1 36 4 16 ((4525, 483, 3445,
            531)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 4619 5)
          ([Sum.inr (false, s45Deg2 385 733 791 4303),
            Sum.inl ([(0, 0x9390b6510d901c6094700c00fd00f2809f7020f0f4e08f805e609170d54038c), (0,
              0x610618000f089b062710ff0bf601c211a10b680b2511ee045d05cd0f5305b4), (2,
              0x4af0dd408b30b66), (3, 0xeb00835), (4, 297)], (4022, 1975, 1326, 2324))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 4621 3697 8637829200 41 41 1 36 4 16 ((4525, 483, 3445,
            531)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 4619 4616)
          ([Sum.inr (false, s45Deg2 4022 1975 3295 2297),
            Sum.inl ([(0, 0x5850d7300761199038604370d6a11f102f60a8000cb0da508dc02b60f5d0142), (0,
              0x7bd0f7311b3028f0aa40b690603085c0c0d02ec1000082c00bb040707f909f0), (2,
              0x170a3909db0cd5), (3, 0x6ae06eb), (4, 1354)], (385, 733, 3830, 318))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 4621 3697 8637829200 41 41 1 36 4 16 ((4525, 483, 3445,
            531)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 4620 5)
          ([Sum.inr (false, s45Deg2 3758 467 447 3882),
            Sum.inl ([(0, 0x7a0e520f240f3c01f90646091710890e010166052d0b23014206020b990fe2), (0,
              0x114808d9040502fe0af40b5b06190f13101504ca102510ef056e069409580aa9), (2,
              0x7b6008410eb0f2b), (3, 0x8da1123), (4, 351)], (333, 3350, 1620, 3544))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 4621 3697 8637829200 41 41 1 36 4 16 ((4525, 483, 3445,
            531)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 4620 4616)
          ([Sum.inr (false, s45Deg2 333 3350 3001 1077),
            Sum.inl ([(0, 0xba410c4044402580cd2072c09a505d0061c07e60e470201005f05100b150164), (0,
              0xd5c0a37045011660a060839065a03dc042d01060afa09030d56096c07ab101b), (2,
              0x4309ad0b1d0eba), (3, 0x8cb0ad6), (4, 4)], (3758, 467, 4174, 739))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 4621 3697 8637829200 41 41 1 36 4 16 ((4525, 483, 3445,
            531)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 5)
          ([Sum.inr (false, s45Deg2 3733 1299 1895 2369),
            Sum.inl ([(0, 0xb30a5400540bee11b70c310c5101f8015605270684088208e5075305f91126), (0,
              0x7a110020e130b070516060f046609f402e002770164109e0dff0b6f07c20dc4), (2,
              0xfba0a4111350b35), (3, 0xa4602ff), (4, 1273)], (4409, 1690, 4273, 3229))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 4621 3697 8637829200 41 41 1 36 4 16 ((4525, 483, 3445,
            531)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 4616)
          ([Sum.inr (false, s45Deg2 4409 1690 348 1392),
            Sum.inl ([(0, 0x88b03020d270ee203b406c20dc21167005f0ccb05070c68072c0e530cde01a4), (0,
              0xdfd061d028b0f920f7b09b011e908b5082d083b05280b6506c701c5074f0535), (2,
              0xdae106e0d050a26), (3, 0x4bc0def), (4, 482)], (3733, 1299, 2726, 2252))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 4621 3697 8637829200 41 41 1 36 4 16 ((4525, 483, 3445,
            531)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 5)
          ([Sum.inr (false, s45Deg2 349 1918 1326 420),
            Sum.inl ([(0, 0xbeb0c78112d0971007e045d0e080e920aab02fa051e06710331073e0090016a), (0,
              0x18004c90f4800bd10f70fea0e0604cf0a7500da0e6b0a5f11ce0400053a042f), (2,
              0x45f0fda08350b88), (3, 0x7c30157), (4, 2075)], (11, 3765, 2411, 3883))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 4621 3697 8637829200 41 41 1 36 4 16 ((4525, 483, 3445,
            531)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 4616)
          ([Sum.inr (false, s45Deg2 11 3765 2210 738),
            Sum.inl ([(0, 0xba909720298103904400a500d08114406df0d2e026911f40adb0fe9012a039f), (0,
              0xb5e0706019e104e0965084a08e5119510bf0a4b04e10ea4020201f209020277), (2,
              0x107c0c7110350946), (3, 0xce60685), (4, 1619)], (349, 1918, 3295, 4201))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 4621 3697 8637829200 41 41 1 36 4 16 ((4525, 483, 3445,
            531)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 4616)
          ([Sum.inr (false, s45Deg2 3152 3047 1308 74),
            Sum.inl ([(0, 0xbb700f10a040a580b1b02aa008a10a700eb004e02eb004b063906db008210d0), (0,
              0x30c0a6807d203a10b1709d702c402b6103307380a260ef80be6004310d71100), (2,
              0xaf00b950b9a07a5), (3, 0x250ca0), (4, 1261)], (833, 3486, 4493, 4))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 4621 3697 8637829200 41 41 1 36 4 16 ((4525, 483, 3445,
            531)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 5)
          ([Sum.inr (false, s45Deg2 833 3486 128 4617),
            Sum.inl ([(0, 0x82b04f0086507e30e1c0b0e07e710d10a75023a0f6f00b7071900d804d50aec), (0,
              0xfca0a1400a5077e0fd50e320d1e06db03f00c4b0e88037a034a064b066f003e), (2,
              0x306096101a90ebb), (3, 0x38b000e), (4, 724)], (3152, 3047, 3313, 4547))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 4621 3697 8637829200 41 41 1 36 4 16 ((4525, 483, 3445,
            531)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 3 25)
          ([Sum.inr (false, s45Deg2 876 3153 81 1510),
            Sum.inl ([(0, 0x10900757075e01660865094702220f50047803fb08e70d190b8a08700d1e0fee), (0,
              0x303032f0dee00f008b805780c860a7f01dd07cf05ec033c0afc09e20a630c4d), (2,
              0xa030b9008e0092c), (3, 0x6991024), (4, 3201)], (3096, 989, 1521, 3851))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 4621 3697 8637829200 41 41 1 36 4 16 ((4525, 483, 3445,
            531)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 275)
          ([Sum.inr (false, s45Deg2 3125 933 2379 2218),
            Sum.inl ([(0, 0x30206f20a560d94101907b500f911980b7107200f1d03c2008810e90ca21002), (0,
              0x575066d0fa50d76052c024f108711a0059109310c610bd60bdd11cd11b70f60), (2,
              0x96a004b0a6a0e56), (3, 0x860eeb), (4, 4228)], (519, 3665, 2069, 1241))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  exact ⟨hsub_0, hsub_1, hsub_2⟩

end SingmastersConjecture
