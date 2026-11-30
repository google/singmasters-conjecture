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
# Mordell–Weil Sieve Stage 2A S9B7 (Pillar 6)

Proves `sieve45_stage2a_s9_b7` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S9B7`). -/
theorem sieve45_stage2a_s9_b7 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (1416603988800 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0, 5, 7,
      12, 14])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((0 : ℤ) * u 0 +
      (1 : ℤ) * u 1 + (0 : ℤ) * u 2 + (13 : ℤ) * u 3) % (19 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0, 13]),
      (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0, 6]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0, 7]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0,
      18]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0, 1]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)),
      [0, 1])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 +
      (17 : ℤ) * u 1 + (3 : ℤ) * u 2 + (9 : ℤ) * u 3) % (19 : ℤ)).toNat) = true) :=
  by
  have hsub_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((0 : ℤ), (0 : ℤ), (-1 : ℤ),
      (0 : ℤ)), [0, 5, 7, 12, 14])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((0 : ℤ) * u 0 + (1 : ℤ) * u 1 + (0 : ℤ) * u 2 +
      (13 : ℤ) * u 3) % (19 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 379 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 379) ≠ 0 := by decide
      have h2 : (2 : ZMod 379) ≠ 0 := by decide
      have : Fact (Nat.Prime 379) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 379) ≠ 0) := ⟨h5⟩
      rcases hArith 379 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 379 hp h2
      rcases hComb.2.2.2.2.2.1 379 1416603988800 1273 285 1 1197 146 1 ((180, 149, 223, 374))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((285 : ℕ) : ℤ) * u 0 + ((1 : ℕ) : ℤ) * u 1 + ((1197 : ℕ) : ℤ) * u 2 +
          ((146 : ℕ) : ℤ) * u 3) % (19 : ℤ)) =
          (((0 : ℤ) * u 0 + (1 : ℤ) * u 1 + (0 : ℤ) * u 2 + (13 : ℤ) * u 3) % (19 : ℤ)) := by
        rw [show (((285 : ℕ) : ℤ) * u 0 + ((1 : ℕ) : ℤ) * u 1 + ((1197 : ℕ) : ℤ) * u 2 +
            ((146 : ℕ) : ℤ) * u 3) =
          ((0 : ℤ) * u 0 + (1 : ℤ) * u 1 + (0 : ℤ) * u 2 + (13 : ℤ) * u 3) +
            (19 : ℤ) * ((15 : ℤ) * u 0 + (0 : ℤ) * u 1 + (63 : ℤ) * u 2 + (7 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((1416603988800 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 379 76 1416603988800 19 1273 285 1 1197 146 ((180, 149, 223,
          374)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by
                            rw [hv2]; decide)
                                (by rw [hv3]; decide) hpt_ex [0, 5, 7, 12, 14] (s45Deg1 0 374)
        ([Sum.inr (false, s45Deg2 199 31 156 5),
            Sum.inl ([(0, 0xaa0164010f0038014700f6015f011e012b0074005800f600d20076011000a7), (0,
              0x148007b0125007b008d01000099013e007f0128000700e7004b009a014e0159), (0,
              0x11a0085011a009000de0048007200380083015e0039007c00c70147013900d0), (0,
              0x15200da0172015d00430068010401770050016700f0008700da002600420143), (0,
              0x11d00e3002d00ba00cd0022011800b000970022002f0047016b002b00a6000e), (0,
              0xc100d000e300430064002600d8005700b201130007013f00b40056004b0017), (0,
              0x8800c600dc003b01680142005e011e005c0103016a00cd017200990165002d), (2,
              0xd012900080054), (3, 0x680157), (4, 262)], (49, 151, 96, 266)),
            Sum.inr (false, s45Deg1 130 129),
            Sum.inr (false, s45Deg2 310 255 221 58),
            Sum.inl ([(0, 0x14a016801470003008a015a00be00d300f800af0107006500e300e3005900bb), (0,
              0xbf0030001e017700db010500d600f700cb00bc002f0040003e00be00090052), (0,
              0xc9005f016e013a001700a8000700620092013b00ab009f0133000f00650081), (0,
              0x130009005601370126002f005e008f010f002a006300e60001012a003f00ff), (0,
              0xb00070006b00030029001e009100fc00a300c900400029013900dc00bd0045), (0,
              0xa100d5016700da00ba009300cb000c007c015000ec011b016f0073005500e7), (0,
              0x7300ba00a30134001c00a20152006600b000a40002016d011001680138014b), (0,
              0x85009a00780008008a002400160067003900a2005b00c4016c00360104000e), (0,
              0x400089007900580039009e011001280070015400cf00c400bf00cb00dd0064), (0,
              0x2e0174007f000d011500ce00d20064006000e2001900a900b6010c012c009f), (0,
              0x5100ac00ce005801370056016e00f5007b00d200ad002e00fa0085015e0169), (0,
              0xc00065001400d5005800a000dc00670084012000040090011000400046011e), (0,
              0x500173001500a40155005e005200300174006c005300ca00b2015500f9016c), (2,
              0xdd01110120016a)], (167, 286, 152, 131)),
            Sum.inr (false, s45Deg1 100 337),
            Sum.inr (false, s45Deg2 110 29 228 345),
            Sum.inl ([(0, 0x90006b0129014e013c014e00e5004a00820013004500fe005d00c30088015e), (0,
              0xf8009f00e2004000bb0129014a0075008a013c00090057004d0069017600a9), (0,
              0x40014b003c00ae000100d900d000b000c800d3008000ad01400149006e00f7), (3, 0x8900a9)],
              (110, 29, 151, 34)),
            Sum.inr (true, s45Deg1 100 42),
            Sum.inr (false, s45Deg2 167 286 227 248),
            Sum.inl ([(0, 0xa1006700fe016900b801110132014f005300e20171003100e1004a002e0068), (0,
              0x53009600be0073008d012c003c00580144013100cf00a3013a000d00c10040), (0,
              0xe6016e0145002800cb00960006014700c500ee014a014f0070006400c50161), (0,
              0x169004d01460043006100c7000d01730141013400cb017700170038004200ed), (0,
              0x6700e8002e0110015900ac013d00e4009600d90092015300780113008b004e), (0,
              0x640006011600850005006e00b30013011600210176012b0016003300bf0051), (0,
              0xf9013501340037000a007c00fc0041015e002c011d00360065016600a70089), (0,
              0xce0116016900ce0007006b00e400b700d8016d003d0008005b001f01480125), (0,
              0x13100b100ba00eb001100b8005c007800b500e100ce011d01430044001a00cc), (0,
              0x9900ce00e901360169014900f20069008a00de01580106005500c301720017), (0,
              0xf40017011d0082014800370026016f00cf007d015e0093010000d401130010), (0,
              0x7f00dc0085015801200008015a0004012c001e000300c6002100a9007a00c4), (0,
              0x13c000e0099015e00f8009300e500a700b700540111002b000f00a401270118), (2,
              0x500a2010c0094)], (310, 255, 158, 321)),
            Sum.inr (true, s45Deg1 130 250),
            Sum.inr (false, s45Deg2 49 151 283 113),
            Sum.inl ([(0, 0x14600c0015501180114008c004400560150015800df0038006d000800f50024), (0,
              0x122010e0027011100de005d0006014e01420053004e003c003c017300210175), (0,
              0x101007500c100e2006e01160100005f011e0082007a007f010a001600a6002a), (0,
              0xad0020001b00360040012a01630142000f00c600520035011b016b011300e2), (0,
              0x93014d005d014e00ea0106009300e900fa001b0049011f0046000201680104), (0,
              0x90004500b7009400b20165004900dc016b00f701310118013b0125007c0160), (0,
              0x340008008a005c016c006e00400059013f01280154002b009100af00c00109), (2,
              0xf700e0001900b8), (3, 0xd1008b), (4, 197)], (199, 31, 223, 374)),
            Sum.inr (true, s45Deg1 0 5),
            Sum.inr (false, s45Deg2 57 3 46 275),
            Sum.inl ([(0, 0xa9013e00a8007b0041007b001e0102015d012e01010120011601340100005f), (0,
              0xec00bb015200e400c2012500ec00a400ce013e0168010700d7003a006d0075), (0,
              0xcd00dd00a000df011500a300e3010f002200db002e00ee015f011a0092001d), (0,
              0x15000a900c201300153008c00c700ec0124014b00a900dd015c001600b50017), (0,
              0x1690044013400a000c4007c017700f9007b00ac002300dc0032014b00f60127), (0,
              0x93001301740140015c00fb0116010d005f00a2008d01740057005f006d00fe), (0,
              0x9c0084001c00bb00400164007c00a5007801060059005a011800e500e00116), (0,
              0xfe0084006e00d200ea000c00f000ef00bf00f1009c0049010800af011600a7), (0,
              0xd8015700f90067013700c900fc00c40137011b00a90115014000bf005c0134), (0,
              0x6d002d00a00002008d013b001a0139003d0114016200ae008e006600990080), (0,
              0x2001100046007c013800530123001c00cb006c0017005d014c0147015f0132), (0,
              0x157005a00700067012e0136013f014a00b800aa00a4002500c40133012500c0), (0,
              0x105003900f200ce0079009c0003016c00d30139008100e2013a0002011d00cc), (0,
              0x47000200c300700059002200cf00a4017400560090009600600069001c002a), (2,
              0xfe00d1016d0013), (3, 0xc90085), (4, 289)], (169, 224, 102, 62)),
            Sum.inr (true, s45Deg1 70 25),
            Sum.inr (false, s45Deg2 359 293 106 41),
            Sum.inl ([(0, 0x11004100e5001300e90020014700dd00f200ac002c0158005b0097001c010c), (0,
              0x13c005b011700a000aa0069012800fd0001000c0168004f003a008500ee0060), (0,
              0x13a002400d7013300f2001c007a000c00a80096004200cb008f0011012e0048), (0,
              0x14f014400fe01560029003f00d100170019012e012300560050008000af009e), (0,
              0x78013000850112015a00bb01530177011e014600af0002014300a5002e0032), (3, 0x7b0068), (4,
              149)], (359, 293, 273, 338)),
            Sum.inr (true, s45Deg1 70 354),
            Sum.inr (false, s45Deg2 169 224 277 317),
            Sum.inl ([(0, 0x6400cf005000b20098013d010600f3001b005b004a006300a100a300a200f8), (0,
              0x7e002d0020010f0021010300eb0154004a00f3010300bf0064013f015c002d), (0,
              0x14800e700b1010e014e0046010d0063001c00b4016b004a0033011900e00001), (0,
              0x16a01130055008e000a0116010700a2001f013d00d400c10171006400010058), (0,
              0xd801070029007c0004014500a000cd004800cb00ea0057001e00bb017100f2), (0,
              0x14d00d30045002b00d300100086011e0095006f004200850024003f00eb00c9), (0,
              0xf60013011d01350146014100570010001c0130014901550024015b013c0023), (0,
              0x69005400f0008c002d005c013e00ab00b200e301450026003b0045007600e7), (0,
              0x1600020003001180129005001010106011a00e6003d011200540041000c0115), (0,
              0x9e016d005a0002007e000b004c016b00580112003f00b2013a00a901260008), (0,
              0x1660143003900c70022013a011601070142003900a9007800fa009b01640086), (0,
              0x5800f800f400e4013f00f100fc00a400560033013b00cf0009017801330094), (0,
              0xa00fb0108011f00a600ee017701000007006c00e200d400fb0093012e0173), (0,
              0x175001d017400c8004400c90164016200c600d4017700010128010a004e003b), (2,
              0x910177016000c2), (3, 0x400c1), (4, 56)], (57, 3, 333, 104))]) (by rfl)
              (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hsub_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0, 13]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0, 6]), (((0 : ℤ), (1 : ℤ), (0 : ℤ),
      (0 : ℤ)), [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0, 7]), (((0 : ℤ), (0 : ℤ), (1 : ℤ),
      (0 : ℤ)), [0, 18]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0, 1]), (((0 : ℤ), (0 : ℤ),
      (0 : ℤ), (1 : ℤ)), [0, 1])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (17 : ℤ) * u 1 + (3 : ℤ) * u 2 +
      (9 : ℤ) * u 3) % (19 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 17 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 17) ≠ 0 := by decide
      have h2 : (2 : ZMod 17) ≠ 0 := by decide
      have : Fact (Nat.Prime 17) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 17) ≠ 0) := ⟨h5⟩
      rcases hArith 17 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 17 hp h2
      rcases hComb.2.2.2.2.2.1 17 1416603988800 19 1 17 3 9 0 ((16, 0, 7, 5))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((17 : ℕ) : ℤ) * u 1 + ((3 : ℕ) : ℤ) * u 2 +
          ((9 : ℕ) : ℤ) * u 3) % (19 : ℤ)) =
          (((1 : ℤ) * u 0 + (17 : ℤ) * u 1 + (3 : ℤ) * u 2 + (9 : ℤ) * u 3) % (19 : ℤ)) := by
        push_cast; rfl
      have hmu' : m - v = ((1416603988800 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 17 7 1416603988800 19 19 1 17 3 9 ((16, 0, 7, 5)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 13] (s45Deg1 15 5)
          ([Sum.inr (false, s45Deg2 10 14 13 5),
            Sum.inl ([(1, 0x6000100090002000c0010000f000c), (3, 0x90001), (4, 11)], (10, 14, 4,
              12)),
            Sum.inr (true, s45Deg1 15 12),
            Sum.inr (false, s45Deg2 11 10 1 13),
            Sum.inl ([(4, 11)], (15, 15, 1, 10)),
            Sum.inr (false, s45Deg1 11 0),
            Sum.inr (false, s45Deg2 15 15 16 7),
            Sum.inl ([(4, 14)], (11, 10, 16, 4))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 17 7 1416603988800 19 19 1 17 3 9 ((16, 0, 7, 5)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 6] (s45Deg1 15 12)
          ([Sum.inr (false, s45Deg2 11 10 1 13),
            Sum.inl ([(4, 11)], (15, 15, 1, 10)),
            Sum.inr (false, s45Deg1 11 0),
            Sum.inr (false, s45Deg2 15 15 16 7),
            Sum.inl ([(4, 14)], (11, 10, 16, 4)),
            Sum.inr (true, s45Deg1 15 5),
            Sum.inr (false, s45Deg2 10 14 13 5),
            Sum.inl ([(1, 0x6000100090002000c0010000f000c), (3, 0x90001), (4, 11)], (10, 14, 4,
              12))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 17 7 1416603988800 19 19 1 17 3 9 ((16, 0, 7, 5)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 16 5)
          ([Sum.inr (false, s45Deg2 12 3 13 14),
            Sum.inl ([(3, 0xd0002)], (15, 1, 14, 8)),
            Sum.inr (false, s45Deg2 16 0 0 5),
            Sum.inr (false, s45Deg2 0 0 2 5),
            Sum.inr (false, s45Deg2 7 7 3 3),
            Sum.inl ([(2, 0x80008000f0009), (4, 2)], (13, 9, 1, 6)),
            Sum.inr (false, s45Deg1 6 13),
            Sum.inr (false, s45Deg2 7 4 10 12),
            Sum.inl ([(2, 0xd00050007000d), (4, 12)], (14, 13, 4, 16))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 17 7 1416603988800 19 19 1 17 3 9 ((16, 0, 7, 5)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 7] (s45Deg1 16 12)
          ([Sum.inr (false, s45Deg2 14 13 13 1),
            Sum.inl ([(2, 0x7000b00040006), (4, 13)], (7, 4, 7, 5)),
            Sum.inr (true, s45Deg1 6 4),
            Sum.inr (false, s45Deg2 13 9 16 11),
            Sum.inl ([(2, 0x9000800100002), (3, 0x10010)], (0, 0, 15, 12)),
            Sum.inr (false, s45Deg2 16 0 0 12),
            Sum.inr (false, s45Deg2 15 1 3 9),
            Sum.inr (false, s45Deg2 2 11 6 13),
            Sum.inl ([(4, 1)], (12, 3, 4, 3))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 17 7 1416603988800 19 19 1 17 3 9 ((16, 0, 7, 5)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 18] (s45Deg1 0 5)
          ([Sum.inr (false, s45Deg2 13 4 12 15),
            Sum.inl ([(2, 0xf000c000f000d), (3, 0x1000a)], (11, 0, 3, 12)),
            Sum.inr (false, s45Deg2 10 6 7 5),
            Sum.inr (false, s45Deg2 0 6 10 9),
            Sum.inl ([(2, 0x9000a00020005), (4, 4)], (1, 0, 7, 12)),
            Sum.inr (false, s45Deg2 0 16 12 0),
            Sum.inr (false, s45Deg2 12 6 4 14),
            Sum.inl ([(4, 7)], (9, 16, 13, 1)),
            Sum.inr (true, s45Deg1 1 5)]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 17 7 1416603988800 19 19 1 17 3 9 ((16, 0, 7, 5)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 1] (s45Deg1 0 12)
          ([Sum.inr (true, s45Deg1 1 12),
            Sum.inr (false, s45Deg2 9 16 4 16),
            Sum.inl ([(3, 0xd0003)], (0, 16, 5, 0)),
            Sum.inr (false, s45Deg2 1 0 10 5),
            Sum.inr (false, s45Deg2 13 7 5 5),
            Sum.inl ([(2, 0xe0010000c0001), (4, 5)], (10, 6, 10, 12)),
            Sum.inr (false, s45Deg2 11 0 14 5),
            Sum.inr (false, s45Deg2 16 7 16 13),
            Sum.inl ([(2, 0x8000300040005), (4, 1)], (13, 4, 5, 2))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 17 7 1416603988800 19 19 1 17 3 9 ((16, 0, 7, 5)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 1] (s45Deg1 1 5)
          ([Sum.inr (true, s45Deg1 0 5),
            Sum.inr (false, s45Deg2 13 4 12 15),
            Sum.inl ([(2, 0xf000c000f000d), (3, 0x1000a)], (11, 0, 3, 12)),
            Sum.inr (false, s45Deg2 10 6 7 5),
            Sum.inr (false, s45Deg2 0 6 10 9),
            Sum.inl ([(2, 0x9000a00020005), (4, 4)], (1, 0, 7, 12)),
            Sum.inr (false, s45Deg2 0 16 12 0),
            Sum.inr (false, s45Deg2 12 6 4 14),
            Sum.inl ([(4, 7)], (9, 16, 13, 1))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  exact ⟨hsub_0, hsub_1⟩

end SingmastersConjecture
