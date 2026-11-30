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
# Mordell–Weil Sieve Stage 2B Batch3B (Pillar 6)

Proves `sieve45_stage2b_batch_3_b`: deep prime congruence certificates for `Batch3B` of
  `sieve45Congs`.
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2B deep congruence certificates (`Batch3B`). -/
theorem sieve45_stage2b_batch_3_b (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ)
    (hv : v ∈ knownVectors45) (hmu : m - v = sieve45BBase • u)
    (hgp : Sieve45ValidAtGoodPrimes m) :
    ∀ t ∈ ([(199, 28, 97, 136), (3, 2, 1, 2)] : List (ℕ × ℕ × ℕ × ℕ)),
      (t.1 : ℤ) ∣ (u 0 + (t.2.1 : ℤ) * u 1 + (t.2.2.1 : ℤ) * u 2 + (t.2.2.2 : ℤ) * u 3) :=
  by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · have hres : (199 : ℤ) ∣ (u 0 + (28 : ℤ) * u 1 + (97 : ℤ) * u 2 + (136 : ℤ) * u 3) := by
      have hp : Sieve45GoodPrime 1013 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 1013) ≠ 0 := by decide
      have h2 : (2 : ZMod 1013) ≠ 0 := by decide
      have : Fact (Nat.Prime 1013) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 1013) ≠ 0) := ⟨h5⟩
      rcases hArith 1013 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 1013 hp h2
      have hmu' : m - v = ((392586525373068316813723200 : ℕ) : ℤ) • u := hmu
      rcases hComb.2.2.2.2.2.1 1013 392586525373068316813723200 199 1 28 97 136 0 ((60, 4, 47, 295))
        h2 valid toJ hM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hfull : (199 : ℤ) ∣ (((1 : ℕ) : ℤ) * u 0 + ((28 : ℕ) : ℤ) * u 1 + ((97 : ℕ) : ℤ) * u 2 +
          ((136 : ℕ) : ℤ) * u 3) := by
        simp only [knownVectors45, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hComb.2.2.2.2.2.2.2.1 1013 608 392586525373068316813723200 199 199 1 28 97 136 ((60,
            4, 47, 295)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1011 5)
            ([Sum.inr (false, s45Deg2 102 329 533 527),
          Sum.inl ([(0, 0x8e0049005a0279031403870389037a027d002d03bf0258027203cf035601f6), (0,
            0x30901860302024c01b2012b014c007c029300a80158036903310049001c0323), (0,
            0x3140327027b0324034b019d02e3012a02da035e028a01c7008c002f00b3035a), (0,
            0x1a9015801890312005801f201bd019e01a1005a010902ab01aa02ed016d004f), (0,
            0x15d0218004e03ec0190029100ba022b038f027901d80348034a0296018301e9), (0,
            0x10028301e6026c01a200b802ea020f028901710335014302a003a8021601b8), (0,
            0x30d02a900e7024602c700ec006503e1036502df03b7004c01870083022f00cd), (0,
            0x8500c9000b0369009e02fe00b4023901d7029e00da03a70092009f02e601c3), (0,
            0x4001720317027a02ad005703130057000b013103e9000601ee000c0166002b), (0,
            0x2c9005d022e01c901b402d6007f003300ac028f0038027c01d803240138014c), (0,
            0x2ff013f0308001400e900eb01c70130033a02c2026d024f02f903c500a30304), (1,
            0x95029b01bf03c402b300e500de0339), (3, 0x20033e), (4, 275)], (846, 392, 296, 155)),
          Sum.inr (false, s45Deg1 945 82),
          Sum.inr (false, s45Deg2 418 29 190 13),
          Sum.inl ([(2, 0x15e020c030f00c3), (3, 0x2790309), (4, 644)], (548, 868, 795, 299)),
          Sum.inr (false, s45Deg2 455 71 641 624)]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 1013 608 392586525373068316813723200 199 199 1 28 97 136 ((60,
            4, 47, 295)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1011 1008)
            ([Sum.inr (false, s45Deg2 455 71 372 389),
          Sum.inr (false, s45Deg2 548 868 218 714),
          Sum.inr (false, s45Deg2 677 112 146 114),
          Sum.inl ([(2, 0x29d0324003b020c), (3, 0x3ea007e)], (418, 29, 823, 1000)),
          Sum.inr (false, s45Deg1 945 931),
          Sum.inr (false, s45Deg2 846 392 717 858),
          Sum.inl ([(0, 0x35f015201230307038d03d9024d031c00900010002d00c6013b02160390000b), (0,
            0x1b201a5032a00a7035300e600a3002f03f301a70233015202ee02d8019b0149), (0,
            0x1af00bd01e5029e000d00310183034c0147030b011d0266021702e20057036e), (0,
            0x13f00cf011d00b902a301ed012703da01d2031c00a20015000b004003080024), (0,
            0x23003e201e800fd02b903aa032302a001ef008d011c000c009202da00a101cd), (0,
            0x1d3013b028c011502710077032e013603900231022e005a013b025600aa00f9), (0,
            0x2c3037f00b603b70303012601db028800b202bc016e02db017f033202b800e3), (0,
            0x292035d02a60309021e00b20149000702a4003602910114023703cc039a0169), (0,
            0x34600cb006b03b701690376038803c002c602e9005b0055000f0143032000a5), (0,
            0x1e90155025602250094014b012c0107012b03cd01f4033503d2002e0106017e), (0,
            0x2b40046033c00c102bc039e0290035a00910397004d03e9029e013a014502b4), (1,
            0x1e401f702f401c30138001700fe033f), (3, 0x3430393), (4, 500)], (102, 329, 480,
            486))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 1013 608 392586525373068316813723200 199 199 1 28 97 136 ((60,
            4, 47, 295)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1012 5)
            ([Sum.inr (false, s45Deg2 305 792 575 829),
          Sum.inl ([(0, 0x3c00011019a033a0286039f00a801550394011d005b0171039f03f300cc00a4), (0,
            0x3d9001f01cc024a025800c602dc02970368036b014b033c024102fd00d101a7), (0,
            0x680333030001270288012400a00312033c01e002c30063004a02af02af017f), (0,
            0x21503e9010d01e102d7015701ae03ee0321031003d502c402be032a014301c1), (0,
            0x9a019a019902fa02a403600165031801070039014003f3005d00f702c400c2), (0,
            0x1c6024603b503e9015503e2011100d803d1011101c502a003ea026f03a60006), (0,
            0x10d000802cd02e500e6011c03850214037b02f6000b0153032d01a603700157), (2,
            0x1ff0021015201ba)], (306, 589, 736, 344)),
          Sum.inr (false, s45Deg2 213 12 704 91),
          Sum.inr (false, s45Deg2 810 258 401 76),
          Sum.inl ([(0, 0x1b600e40262004a0231030401e800d903b4004d015a02560321000e01830228), (0,
            0xf102e601bb018c017d02cc03b00314004300b503de028b0088026b0039008e), (0,
            0x11a001201a002b2016d003c011103d700ec009a025903c900c5020001e8020e), (0,
            0x13d03a6006302a100af0023015e0217035000ad01d10321017a017e036f0150), (1,
            0xe3027a0395002b0363004d03d80096), (2, 0xeb00a502ff036e), (3, 0x27702c1), (4, 908)],
            (810, 212, 649, 959))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 1013 608 392586525373068316813723200 199 199 1 28 97 136 ((60,
            4, 47, 295)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1012 1008)
            ([Sum.inr (false, s45Deg2 810 212 364 54),
          Sum.inl ([(0, 0x34d034e02ff0185012c032b021d03a1019c022002f0008f018401c3032401e9), (0,
            0x351032400ad00180044005203b1021603c2034c01b50291018e03c203310386), (0,
            0x35500e1014c026003500019033302fa00f6038a0345032300a6017d021403d4), (0,
            0x32c0005025902f60266009200230144022300ce028b03b201fa00a30068012f), (0,
            0x3d0026c03340331027e030203b400dc02e9018d035500d2028c01c501a801d2)], (213, 12, 309,
            922)),
          Sum.inr (false, s45Deg2 306 589 277 669),
          Sum.inr (false, s45Deg2 878 22 693 934),
          Sum.inl ([(0, 0x2602ab0211026a03d30224035d037a0088020001af039300b202c0025d01bb), (0,
            0x31d01150064008d03b70304029901c80032022b034e0036034003a801bf02f1), (0,
            0x380389023a01cf010e0122024302fb0176022d03da006a0340016402f301d6), (0,
            0x1aa0036031800a702bd0171027a01b403c50279001e03d903e103af0220012b), (0,
            0x1ba037e0266035e0211033900d801fc03b1022a014d03f30296024702a20294), (0,
            0x11e03a200ce018d029100ce005e015602a5002b0223031103bc016202560253), (0,
            0x80019c00b2021800060070019702620064001a01a80205039c03b1015c0211), (3, 0x1ec028e), (4,
            31)], (305, 792, 438, 184))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 1013 608 392586525373068316813723200 199 199 1 28 97 136 ((60,
            4, 47, 295)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 5)
            ([Sum.inr (false, s45Deg2 155 633 663 194),
          Sum.inl ([(0, 0xf4015e0135012403dc035201db010500aa037c02f1009f004700e3001d0284), (0,
            0x2800248027d035b01e0011203850331020c003e03b600bb01ec0138016c007a), (0,
            0x10003da005a01c3016802be03c7034d0047018902bd011803c2013e026702c1), (0,
            0xdd0345023c0002030802a201bb0321017d034803a2030100060233016203e0), (0,
            0x3ec00060212015a01a001700390016501f202d1005f0129021c03d90214012d), (0,
            0x2ea01a100d6012c032003be0039007302910164020802e30388028302db00e0), (0,
            0x10003aa02cb03d4002203c501c50294011c019202cb00f3021f01f302c40319), (0,
            0x9002e8036803d00300037b0001030300d10039006b023d00140312030d0108), (0,
            0x80126035c00da022000190309003c038f02ed02f8014d0313014600830284), (0,
            0x39200cb01550332031201ee0175024601d401f8003f02d20291008301d2001b), (0,
            0x37a02920098007d028401dd02aa038e02e7007f01a50171009b0089033e01be), (0,
            0xb6011500f8039d007701af0190029e009c03ab037c03c4021603eb029201d8), (2,
            0x1f101e202840249), (4, 813)], (841, 307, 881, 734))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 1013 608 392586525373068316813723200 199 199 1 28 97 136 ((60,
            4, 47, 295)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 1008)
            ([Sum.inr (false, s45Deg2 841 307 132 279),
          Sum.inl ([(0, 0x9100d3035e0303031c009502d403b1020e030602ba010c002000f901b303a8), (0,
            0x9202bd013a03e9017e004901ee01ef02db029e007700a70158012800640112), (0,
            0x279011f027d01c101df0065012c012f00aa02ef0399027b01aa03cb003e00a1), (0,
            0x1c102ac00b4028500dc01ed00ad03c403aa02ca025d004602b5019900da02e7), (0,
            0x21f02a2031d019700e6022f011702330220007d03bd01bb033b002f02b603f0), (0,
            0x24c020102b7015400a50363021b0117025b017a005502ac01440105009403bb), (0,
            0x2ad00d603d2024c0335025501a201220355009d016d023e00d4016702cc01f3), (0,
            0x1a5016902f2001c029d00e903bc009e012b00ac030f03a301bf00a2009f0121), (0,
            0x31003e8026e01020094035301f0006202f301fd023303d5001e01ef00530308), (0,
            0x15e020e005c016b02360076012e02ab011600ea027f02eb03c80198008f004b), (0,
            0x30800be02d301cd0301000f02000138031c001401610187017f00b5016f02a0), (0,
            0x1a702eb02ee003f00fd000f00b902eb00a300f7012d0230038902c701210293), (2,
            0x1a90300032101cc), (4, 105)], (155, 633, 350, 819))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 1013 608 392586525373068316813723200 199 199 1 28 97 136 ((60,
            4, 47, 295)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 5)
            ([Sum.inr (false, s45Deg2 592 542 826 843),
          Sum.inl ([(0, 0x21602e202cc00800111006502e7007203b00158022e03a10360025801ae0372), (0,
            0x17a038200cb0189012a03dd0050013e02fd00c301f301270301009c02b800d2), (0,
            0x13c0286014e029500ad005f014b00c4026e03ed01f1026300ec02c803e3021e), (0,
            0x34400de00b4029d01d602ad024d03d90266020c028d01d0011d027701ea0008), (0,
            0x26002260158007c0276037a017501c400ab021c020e039100fb003901100286), (0,
            0x2540236007502e101f1020501f00087002b03a10200008b01d5013200ea0392), (0,
            0x34a02e001d801a10095016002e3032a035600ec0204032f001200ac018e021a), (0,
            0x31102ae01fe03a1019f00dc00bb0253034b000603c40146033300fd01e40390), (0,
            0x3da02e802c300d801aa0180009b00510126011001ed00dd03e20212031e018c), (0,
            0xcf007e039f016103f20265012d009e0237022a02a502dc00e9022400320219), (0,
            0x23a00a90064012d00b7038700ba032f026a0269021201ba00c0031f01a80281), (0,
            0x5702bb00c9036700890091005b01ed00d001ad00fa0399029b007700ef017e), (2,
            0x2c5005301540050), (4, 803)], (912, 101, 107, 844))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 1013 608 392586525373068316813723200 199 199 1 28 97 136 ((60,
            4, 47, 295)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 1008)
            ([Sum.inr (false, s45Deg2 912 101 906 169),
          Sum.inl ([(0, 0xab00f50397032b011701e40233001e03840241023b027c020d00fb007a00cd), (0,
            0x22d039b0318035e0032021d031b0039011201890263012f03b4013c028a0087), (0,
            0x26c00e700fe03c8038a00eb028b0220006a035a00ab005d025003a303d901d8), (0,
            0x254034f031500d1006f004a02b700f7034c03ad03c6036d00f3008e00550018), (0,
            0x15c00df022b025c0066005b039300fd016803160374027d01bf00d100cc0295), (0,
            0x1b002e003790325036d0014016803b5033702050244017300d6017e01d1039f), (0,
            0x78030d007b027d029003db035d019c03a700d5036003de024c02b101cc0193), (0,
            0x22e01500131028f03e5001501bd00e402a8016203d5036d03f200a900e9022b), (0,
            0x277010b0175026d006d03ec035d000803070255030d00d2014602d202fb000f), (0,
            0x396001a0134024a005403b602c7039f03ad034401e301b400bd0208034e026e), (0,
            0x32d00c500d6013e00ee031d037900b603ea0173011a03d503350083007d009c), (0,
            0x3340098004b01c102e902b2036b0250001600a0027e00ac02a000320351010f), (2,
            0x121014c01b801e3), (4, 567)], (592, 542, 187, 170))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 1013 608 392586525373068316813723200 199 199 1 28 97 136 ((60,
            4, 47, 295)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 1008)
            ([Sum.inr (false, s45Deg2 378 789 462 850),
          Sum.inl ([(0, 0x1ed036302b60269020a011c006e024401f5012900dd00bb01f30315033700da), (0,
            0x2da0041012d02960120000702ce03b103dd01080244033d0132038a03180268), (0,
            0x10030a021f02d201ae02ce020e0186036303f201b0033b0362022b02fe009f), (0,
            0x10900870029000e022f0393003802fc00ff0078009d01fc019701810104006f), (0,
            0x350026d02e7015d02de0396023c016b029c00180334033a03650011004e02ca), (0,
            0x46016600680268036603a801660261008802d703db012c02b203c10151001a), (0,
            0x9032801330046033b03eb0360014b016001bc0099016f03c70060011e01af), (0,
            0x280011502af013201cb0159024f03070283015a0110006f02db021e037d02f3), (0,
            0x49022d02db036e01bd00ed01df028f0388028b01af015303a603b302c20345), (0,
            0x3aa03ea00140176030d02ea0153005301f002bb02490177024b02b100210147), (0,
            0x49020e00e7014e024603c403f20283021a03060125030601550055020400bf), (0,
            0x1320321028a021100aa01e2032702c2013501cf00a203c203a5002703bb0252), (2,
            0x890188031f036e), (4, 987)], (548, 786, 498, 615))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 1013 608 392586525373068316813723200 199 199 1 28 97 136 ((60,
            4, 47, 295)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 5)
            ([Sum.inr (false, s45Deg2 548 786 515 398),
          Sum.inl ([(0, 0x1fb004401e3006d028c0195016c02e302d5030d03a7032a00c70021010d01e5), (0,
            0x1b400b8037b037d03c703f1012f01040112030a021b03c40360005f003700ce), (0,
            0x30603b20317018c03b202100291007100c2003501d6014d02a203dd0301018e), (0,
            0x2f80351019c03a1003e007d018a0042036101df0281032702bc001502a90387), (0,
            0x1be0306025d03bc022b03c0011600e9033d033d021c035a02d701f7007e026b), (0,
            0x134023b03d00386027400b9014a0242023603bf02e30327019801ef019e0208), (0,
            0x930210005c031303ea023e024b036b019c013801cc0101006c013200370034), (0,
            0xa3012403a9025b0221029b00bb006b015f02e902f20133000a01dd019701a6), (0,
            0x5a01d2012c001c01750078007f0054025f03a2015300ca010a01a6034a0256), (0,
            0xb802f70224018703dc00bd0334009703e102df03ab01fc016a01ed02b602e2), (0,
            0x28601c40033038500880224017a02100202030202d602e80373016a01d0022c), (0,
            0xae0264015f00d6008d0042010203e803cb002600d002ca00440363026c0351), (2,
            0x127012b02a00026), (4, 544)], (378, 789, 551, 163))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 1013 608 392586525373068316813723200 199 199 1 28 97 136 ((60,
            4, 47, 295)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 3 25)
            ([Sum.inr (false, s45Deg2 720 283 605 570),
          Sum.inl ([(0, 0xba013d026f033001d60188015d039d03e0023e032101a1022d0364027000fb), (0,
            0xea02ff0319037301db03450335029d02a3007f021d029b01ad0016028f0089), (0,
            0x3b102a5012603b401a402c0030b00b903010069026501b7027900c802ca0151), (0,
            0x3500300217028f030c00ef035501a102f00286002503b303c6013c00950292), (0,
            0xb90187017f02610313016500a30290010e00d6007801b602eb039801560143), (0,
            0x21603ef006401d500bb02fb03b401b6007a001b03c003100144009300190334), (0,
            0x1e6006403ea018101ab0066016d030d029d01ba016603c10262036b01390238), (0,
            0x1ee0200012b030f03f30396039e013f0260003f0294000500ff02c301650153), (0,
            0x3950188019500e100fb01e8001303730231035700a703f301e20246023b011b), (1,
            0x17900ec035b00270357011c034b0291), (2, 0x2ba024d015002c5)], (324, 586, 110, 549)),
          Sum.inr (false, s45Deg1 247 103),
          Sum.inr (false, s45Deg2 439 566 525 326),
          Sum.inl ([(0, 0x14000690146005f01bb024c0073023503bb01f600a8008f03b603c8013a0291), (0,
            0x322018d016102e8027300260199035401320002034e018c005a0135000d0153), (2,
            0xa2037100ac00f7), (3, 0x330012b), (4, 634)], (548, 70, 756, 38))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 1013 608 392586525373068316813723200 199 199 1 28 97 136 ((60,
            4, 47, 295)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 7 275)
            ([Sum.inr (false, s45Deg2 852 835 735 349),
          Sum.inl ([(0, 0x36036f02680312012e001700aa00b7031903ac037803d9031f002201df02d5), (0,
            0x10201460086017f039f038a02c902ce0398007c02d8039c020101a70214039d), (0,
            0x37902d3021c02bc036a0083007a01ec00a603d800bb009803910014019003c9), (1,
            0x10400bb01d603d302bb0112005b00a9), (2, 0x181036801680281), (4, 229)], (830, 468, 437,
            836)),
          Sum.inr (false, s45Deg2 923 685 83 10),
          Sum.inr (false, s45Deg2 392 252 491 129),
          Sum.inl ([(0, 0x4e02310019017f005900da0343011c0251014e011f01cb030a019301fd0195), (0,
            0x3950277001101db00900110026903ab008b025f022b0354019a00980104036d), (0,
            0x1a600bc01d8015b00e8006601ef02cc032001b3008200bb00730088025701cf), (0,
            0x16f017900aa033c03d9001c025a026a033501e60100014801b403d100eb029e), (0,
            0xcc03a10084026b0129028b039e0089036103cf00c001cb01da03aa027c038f), (0,
            0x3dc028b003d032d015002ab03f102ab0004013b036e00d900e30081004b002e), (0,
            0x2a40045036e033a00eb034a00e90306005b03d20158018002d400ae032302a0), (0,
            0x3e102cf02cd03cd012802c5033d02b800de00da0088002801ac02000039029e), (2,
            0xd02de016901e1), (3, 0x3cf0129)], (117, 495, 498, 590))]) (by rfl) (by rfl)
      simpa only [Nat.cast_one, one_mul, Nat.cast_ofNat] using hfull
    exact hres
  · have hres : (3 : ℤ) ∣ (u 0 + (2 : ℤ) * u 1 + (1 : ℤ) * u 2 + (2 : ℤ) * u 3) := by
      have hp : Sieve45GoodPrime 263 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 263) ≠ 0 := by decide
      have h2 : (2 : ZMod 263) ≠ 0 := by decide
      have : Fact (Nat.Prime 263) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 263) ≠ 0) := ⟨h5⟩
      rcases hArith 263 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 263 hp h2
      have hmu' : m - v = ((392586525373068316813723200 : ℕ) : ℤ) • u := hmu
      rcases hComb.2.2.2.2.2.1 263 392586525373068316813723200 9 1 8 7 8 0 ((199, 166, 115, 24))
        h2 valid toJ hM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hfull : (3 : ℤ) ∣ (((1 : ℕ) : ℤ) * u 0 + ((8 : ℕ) : ℤ) * u 1 + ((7 : ℕ) : ℤ) * u 2 +
          ((8 : ℕ) : ℤ) * u 3) := by
        simp only [knownVectors45, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hComb.2.2.2.2.2.2.2.1 263 158 392586525373068316813723200 3 9 1 8 7 8 ((199, 166,
            115, 24)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 261 5)
            ([Sum.inr (false, s45Deg2 151 182 54 95),
          Sum.inl ([(2, 0x24006b00e300a7), (3, 0x110058), (4, 261)], (136, 58, 56,
            261))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 263 158 392586525373068316813723200 3 9 1 8 7 8 ((199, 166,
            115, 24)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 261 258)
            ([Sum.inr (false, s45Deg2 136 58 207 2),
          Sum.inl ([(2, 0x3e00cb00f800fb), (3, 0xfa00dc), (4, 130)], (151, 182, 209,
            168))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 263 158 392586525373068316813723200 3 9 1 8 7 8 ((199, 166,
            115, 24)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 262 5)
            ([Sum.inr (false, s45Deg2 219 172 88 221),
          Sum.inl ([(2, 0x20002800e900d9), (3, 0x44009e), (4, 95)], (206, 115, 216,
            2))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 263 158 392586525373068316813723200 3 9 1 8 7 8 ((199, 166,
            115, 24)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 262 258)
            ([Sum.inr (false, s45Deg2 206 115 47 261),
          Sum.inl ([(2, 0x1000f6006400df), (3, 0xcf00ca), (4, 238)], (219, 172, 175,
            42))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 263 158 392586525373068316813723200 3 9 1 8 7 8 ((199, 166,
            115, 24)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 5)
            ([Sum.inr (false, s45Deg2 215 160 143 208),
          Sum.inl ([(2, 0xdd000b008a00b3), (3, 0xc008d), (4, 4)], (230, 90, 122,
            185))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 263 158 392586525373068316813723200 3 9 1 8 7 8 ((199, 166,
            115, 24)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 258)
            ([Sum.inr (false, s45Deg2 230 90 141 78),
          Sum.inl ([(2, 0x6600e70080004e), (3, 0x100034), (4, 1)], (215, 160, 120,
            55))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 263 158 392586525373068316813723200 3 9 1 8 7 8 ((199, 166,
            115, 24)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 5)
            ([Sum.inr (false, s45Deg2 212 128 103 148),
          Sum.inl ([(2, 0x4200cd009b00a6), (3, 0xb80021), (4, 68)], (58, 129, 163,
            31))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 263 158 392586525373068316813723200 3 9 1 8 7 8 ((199, 166,
            115, 24)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 258)
            ([Sum.inr (false, s45Deg2 58 129 100 232),
          Sum.inl ([(2, 0x200c000da0034), (3, 0xfa002e), (4, 181)], (212, 128, 160,
            115))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 263 158 392586525373068316813723200 3 9 1 8 7 8 ((199, 166,
            115, 24)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 258)
            ([Sum.inr (false, s45Deg2 92 11 238 99),
          Sum.inl ([(2, 0x3700f7005900f3), (3, 0x1c00ab), (4, 141)], (253, 250, 97,
            259))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 263 158 392586525373068316813723200 3 9 1 8 7 8 ((199, 166,
            115, 24)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 5)
            ([Sum.inr (false, s45Deg2 253 250 166 4),
          Sum.inl ([(2, 0xd500d9002d0106), (3, 0x5f0052), (4, 8)], (92, 11, 25,
            164))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 263 158 392586525373068316813723200 3 9 1 8 7 8 ((199, 166,
            115, 24)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 3 25)
            ([Sum.inr (false, s45Deg2 233 0 47 5),
          Sum.inl ([(2, 0xcb000a00fd003f), (3, 0x34001a), (4, 38)], (111, 51, 66,
            214))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 263 158 392586525373068316813723200 3 9 1 8 7 8 ((199, 166,
            115, 24)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 7 12)
            ([Sum.inr (false, s45Deg2 180 128 43 29),
          Sum.inl ([(2, 0xcd0042010100cc), (3, 0x300d3), (4, 54)], (141, 126, 32,
            130))]) (by rfl) (by rfl)
      rcases hfull with ⟨d, hd⟩
      exact ⟨d - 2 * u 1 - 2 * u 2 - 2 * u 3, by
        simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at hd
        linear_combination hd⟩
    exact hres

end SingmastersConjecture
