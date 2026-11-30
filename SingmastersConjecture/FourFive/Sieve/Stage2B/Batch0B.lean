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
# Mordell–Weil Sieve Stage 2B Batch0B (Pillar 6)

Proves `sieve45_stage2b_batch_0_b`: deep prime congruence certificates for `Batch0B` of
  `sieve45Congs`.
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2B deep congruence certificates (`Batch0B`). -/
theorem sieve45_stage2b_batch_0_b (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ)
    (hv : v ∈ knownVectors45) (hmu : m - v = sieve45BBase • u)
    (hgp : Sieve45ValidAtGoodPrimes m) :
    ∀ t ∈ ([(79, 64, 52, 77), (83, 13, 78, 55)] : List (ℕ × ℕ × ℕ × ℕ)),
      (t.1 : ℤ) ∣ (u 0 + (t.2.1 : ℤ) * u 1 + (t.2.2.1 : ℤ) * u 2 + (t.2.2.2 : ℤ) * u 3) :=
  by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · have hres : (79 : ℤ) ∣ (u 0 + (64 : ℤ) * u 1 + (52 : ℤ) * u 2 + (77 : ℤ) * u 3) := by
      have hp : Sieve45GoodPrime 911 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 911) ≠ 0 := by decide
      have h2 : (2 : ZMod 911) ≠ 0 := by decide
      have : Fact (Nat.Prime 911) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 911) ≠ 0) := ⟨h5⟩
      rcases hArith 911 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 911 hp h2
      have hmu' : m - v = ((392586525373068316813723200 : ℕ) : ℤ) • u := hmu
      rcases hComb.2.2.2.2.2.1 911 392586525373068316813723200 79 1 64 52 77 0 ((82, 645, 594, 593))
        h2 valid toJ hM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hfull : (79 : ℤ) ∣ (((1 : ℕ) : ℤ) * u 0 + ((64 : ℕ) : ℤ) * u 1 + ((52 : ℕ) : ℤ) * u 2 +
          ((77 : ℕ) : ℤ) * u 3) := by
        simp only [knownVectors45, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hComb.2.2.2.2.2.2.2.1 911 729 392586525373068316813723200 79 79 1 64 52 77 ((82,
            645, 594, 593)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 909 5)
            ([Sum.inr (false, s45Deg2 403 795 160 466),
          Sum.inl ([(0, 0xd60044018902c4007701660294028b00a5025202cb00fd01200280026b0060), (0,
            0x133005d02ea0264035f026e029002770345037f006601e3035e028b0257001b), (0,
            0x319036b028d029802a6030902fe02d3033b00a5027b00050202013f01860157), (0,
            0x2ec02510106012b0064036a004a02990358002401c20340037a0080030302d3), (1,
            0x2390079004e022e029b0330008a001b), (2, 0x10802ce01e6025b), (4, 198)], (747, 556, 48,
            551))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 911 729 392586525373068316813723200 79 79 1 64 52 77 ((82,
            645, 594, 593)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 909 906)
            ([Sum.inr (false, s45Deg2 747 556 863 360),
          Sum.inl ([(0, 0xe900b1003001bf0056005b006601ac0064036d037001af0077010802a10088), (0,
            0x37001d20117033800f000bb007701cc021d02b00350028c025202b301350004), (0,
            0x21702a601dc0295024301fb02110289008402840026029301d700e2023a0244), (0,
            0x386015a024002c30172018402e402cc0346029a000401740319031d0239020d), (1,
            0x2cc02500252038b010a02c100a20112), (2, 0x3860159037a02a5), (4, 535)], (403, 795, 751,
            445))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 911 729 392586525373068316813723200 79 79 1 64 52 77 ((82,
            645, 594, 593)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 910 5)
            ([Sum.inr (false, s45Deg2 568 345 516 780),
          Sum.inl ([(0, 0x3340018027200c3031e00c301e1012502970322033b037a00fe024f028000d9), (0,
            0x1d901d5008d034e001602a101a5037902b201d1038500d2009a0139006e0066), (0,
            0x22e003700500363020802cc00e901df000101ee037101c1020101500353015a), (0,
            0x324012b02170285012f0003038a02bc01dc000d0036004f02c202ed036901ba), (1,
            0x2f0033d037e008e01cb02b801b10018), (2, 0x20d02d8027b01f3), (4, 747)], (510, 904, 106,
            485))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 911 729 392586525373068316813723200 79 79 1 64 52 77 ((82,
            645, 594, 593)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 910 906)
            ([Sum.inr (false, s45Deg2 510 904 805 426),
          Sum.inl ([(0, 0x2e1001e011a014000700347033f014402d90295018b026402f201af034a025f), (0,
            0x1fb037c006702cc0369035f02dd018c02d901ee00f00324026b016b021e0153), (0,
            0x3120338028d01e7017e02db033c029e0132032002620366018b02f0010b0260), (0,
            0x1d019701e4030d008800740290002f01390225023a0200029902d802fc009e), (1,
            0x17701ac00ae0155027b01ea02ff0098), (2, 0x73038e00070248), (4, 522)], (568, 345, 395,
            131))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 911 729 392586525373068316813723200 79 79 1 64 52 77 ((82,
            645, 594, 593)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 5)
            ([Sum.inr (false, s45Deg2 772 309 260 726),
          Sum.inl ([(0, 0x8f010e027000f0022200be00ec00b3036802c3016002640184030a01ad02ff), (0,
            0x28d00fb00b301bb001a02560099004701cc019f025d022403600271006202e2), (0,
            0xbc0145005601500252038b02cd00b602f8038b02860358037c00b50050031f), (2,
            0x2b401f50043009c), (3, 0x2ff013c), (4, 378)], (857, 746, 774, 481)),
          Sum.inr (false, s45Deg2 418 795 219 572),
          Sum.inr (false, s45Deg2 481 753 197 503),
          Sum.inl ([(0, 0x1760241031800fc0204031b014001db000d012501a0020b02790228015701a3), (2,
            0x239009900790243)], (442, 892, 271, 298))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 911 729 392586525373068316813723200 79 79 1 64 52 77 ((82,
            645, 594, 593)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 906)
            ([Sum.inr (false, s45Deg2 442 892 640 613),
          Sum.inl ([(0, 0xc00bb005e0355013102e201dc0291023402bc020b031f0275010200ff00aa), (2,
            0x38b0055006c02f6), (4, 40)], (418, 795, 692, 339)),
          Sum.inr (false, s45Deg2 857 746 137 430),
          Sum.inr (false, s45Deg2 93 485 894 205),
          Sum.inl ([(0, 0x4f03110155022e038c02bc0150012c01d300fc009b035e02f30057035b0327), (0,
            0x8401030307002a02b300cd035b02d4017b00ec03380064020c01a201930113), (0,
            0xc3014f0382038002ea031701d50119017c0346013d035000fb002701be032c), (2,
            0x14900b90107033e), (3, 0x3850389)], (772, 309, 651, 185))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 911 729 392586525373068316813723200 79 79 1 64 52 77 ((82,
            645, 594, 593)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 5)
            ([Sum.inr (false, s45Deg2 370 290 400 86),
          Sum.inl ([(0, 0x87006c0223026b031a00ca022c01090175019802cd036600400246008302e7), (0,
            0x323017e01df01b603080067023d034e007c030f005d00f9012d00ac037a022a), (0,
            0x2e018d00c30116007c0243035f0195038401510023013902f2031002e80023), (0,
            0x216017300e702cd0043010801700057016002af013c031e029b033600dd003b), (1,
            0x302026f014e02800180008c003f0371), (2, 0x1fe01410216010e), (4, 888)], (467, 816, 874,
            883))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 911 729 392586525373068316813723200 79 79 1 64 52 77 ((82,
            645, 594, 593)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 906)
            ([Sum.inr (false, s45Deg2 467 816 37 28),
          Sum.inl ([(0, 0x1b501cd009a01080364018c0267036c00bd02d500d0015b02a6023b00fd007f), (0,
            0x1cf035d0271029803300383035f02a5036b02ca0265024e01c20385033600b2), (0,
            0x38c009402ed01df01f601cf038000c902a8032a012000f201a901630048032b), (0,
            0x3d02f800f2007e0357028900fe02860300022702290016038d02c8014c0186), (1,
            0x34b0361000302160226017d034a0214), (2, 0x35b011100350111), (4, 36)], (370, 290, 511,
            825))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 911 729 392586525373068316813723200 79 79 1 64 52 77 ((82,
            645, 594, 593)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 906)
            ([Sum.inr (false, s45Deg2 829 371 24 84),
          Sum.inl ([(0, 0x18f00ae001000c5032f029e024301e20048010a00a50038038d00ee007402b3), (0,
            0x36e0191008803060259020a0010028900f3002b002602f80339024901890193), (0,
            0xf6003701a902790315018903760229001100fd01880031016e015a024d0055), (0,
            0x24801bb00710097032500db014d01410257037c02d502b700a5012d01b601a9), (1,
            0x18b014602c70342017002eb00f00359), (2, 0x328008f00540042), (4, 689)], (316, 678, 332,
            813))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 911 729 392586525373068316813723200 79 79 1 64 52 77 ((82,
            645, 594, 593)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 5)
            ([Sum.inr (false, s45Deg2 316 678 579 98),
          Sum.inl ([(0, 0x12001b2020b01c300360108036301b3010c0367006101d001a4018f0316009c), (0,
            0x2c00286027700aa01b601b400ec017201fe03180265004d02180322001102ba), (0,
            0x33e01c901bd02bb023a022b037900050071011000c60181004400a7026301dd), (0,
            0x2ec01f502650067020c01c2009902e9034b00640340017b01e4006f01da00a9), (1,
            0x38e002a02670233034902f203160377), (2, 0x36200b200bd028c), (4, 5)], (829, 371, 887,
            827))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 911 729 392586525373068316813723200 79 79 1 64 52 77 ((82,
            645, 594, 593)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 3 25)
            ([Sum.inr (false, s45Deg2 189 632 898 605),
          Sum.inl ([(4, 215)], (18, 371, 713, 533)),
          Sum.inr (false, s45Deg2 490 697 439 475),
          Sum.inr (false, s45Deg2 749 430 284 731),
          Sum.inl ([(0, 0x33100d80051037f010200e10049033b032100d100a701ac02ee036902cb035d), (0,
            0x22902e401a102e1010101680269037a01f803680111038c000301ab02d80139), (2,
            0x1a0032402270096)], (680, 40, 139, 479)),
          Sum.inr (false, s45Deg1 611 865),
          Sum.inr (false, s45Deg2 551 178 224 296),
          Sum.inl ([(0, 0x2350256036d0266033500a40121006d025b0213023f022e0260032b00c602cb), (0,
            0x36001500044018b00d1001702ed010702eb00c10224003d01dd02b601af01d1), (2,
            0x23e01cd00690100)], (203, 742, 613, 548))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 911 729 392586525373068316813723200 79 79 1 64 52 77 ((82,
            645, 594, 593)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 7 275)
            ([Sum.inr (false, s45Deg2 197 704 345 673),
          Sum.inl ([(0, 0x34200ed01f40182000c01180371010b0042000e00590370031f011102bd0349), (0,
            0x262002c017f010802ee02400333009e00a4038001e8024101e10229030e00da), (0,
            0xc2019f023300580336038e01890086033102fc038701a9023b0008005e0050), (0,
            0x65024801d100b502ce0383018602b802f9009602d502e500830206030d00ed), (1,
            0x2dd00500012018d004b015f00a5003b), (2, 0x171016c021a0222), (4, 547)], (811, 635, 729,
            220))]) (by rfl) (by rfl)
      simpa only [Nat.cast_one, one_mul, Nat.cast_ofNat] using hfull
    exact hres
  · have hres : (83 : ℤ) ∣ (u 0 + (13 : ℤ) * u 1 + (78 : ℤ) * u 2 + (55 : ℤ) * u 3) := by
      have hp : Sieve45GoodPrime 353 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 353) ≠ 0 := by decide
      have h2 : (2 : ZMod 353) ≠ 0 := by decide
      have : Fact (Nat.Prime 353) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 353) ≠ 0) := ⟨h5⟩
      rcases hArith 353 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 353 hp h2
      have hmu' : m - v = ((392586525373068316813723200 : ℕ) : ℤ) • u := hmu
      rcases hComb.2.2.2.2.2.1 353 392586525373068316813723200 83 1 13 78 55 0 ((208, 347, 180,
          258))
        h2 valid toJ hM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hfull : (83 : ℤ) ∣ (((1 : ℕ) : ℤ) * u 0 + ((13 : ℕ) : ℤ) * u 1 + ((78 : ℕ) : ℤ) * u 2 +
          ((55 : ℕ) : ℤ) * u 3) := by
        simp only [knownVectors45, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hComb.2.2.2.2.2.2.2.1 353 212 392586525373068316813723200 83 83 1 13 78 55 ((208,
            347, 180, 258)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 351 5)
            ([Sum.inr (false, s45Deg2 11 140 128 338),
          Sum.inl ([(0, 0x120011b0048003a00d900eb007a0022014f015200af01430123004701150117), (0,
            0x124001000f800a400f200330108005000e400e600a401180078005f00b2011c), (0,
            0xd6010f00250118011000c4007500e2005e011900a300d9007f000c00de0056), (4, 193)], (265, 62,
            266, 336)),
          Sum.inr (false, s45Deg2 130 324 233 251),
          Sum.inr (false, s45Deg2 40 139 70 90),
          Sum.inl ([(0, 0x6800d0002d00b70112007700ce00d401310108011f000f00d7006600ab00ad), (2,
            0x7400f6011800f2), (4, 281)], (298, 87, 191, 187)),
          Sum.inr (false, s45Deg1 122 46),
          Sum.inr (false, s45Deg2 22 235 17 58),
          Sum.inl ([(2, 0xc70016002a001b), (3, 0x12d014d), (4, 5)], (6, 348, 275,
            102))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 353 212 392586525373068316813723200 83 83 1 13 78 55 ((208,
            347, 180, 258)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 351 348)
            ([Sum.inr (false, s45Deg2 6 348 78 251),
          Sum.inl ([(2, 0xdd00ae00760075), (3, 0x8c003c), (4, 125)], (22, 235, 336, 295)),
          Sum.inr (false, s45Deg1 122 307),
          Sum.inr (false, s45Deg2 298 87 162 166),
          Sum.inl ([(0, 0x42003301530089001c00ee013100fb008500e5015a011900a4005a00c80138), (2,
            0xd1006a00d6010d), (3, 0x15100d8)], (130, 324, 120, 102)),
          Sum.inr (false, s45Deg2 265 62 87 17),
          Sum.inr (false, s45Deg2 280 218 97 169),
          Sum.inl ([(0, 0x16000640155002400f4015300d90105005800a3002f0061014101070150000e), (0,
            0x14d005a00ee0125013f0001003b005f00e0015a0147012f004100840052008c), (0,
            0xe3002200ea00f5002200d30031004c004400fe013100c400a8005b00b9011d)], (11, 140, 225,
            15))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 353 212 392586525373068316813723200 83 83 1 13 78 55 ((208,
            347, 180, 258)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 352 5)
            ([Sum.inr (false, s45Deg2 2 169 114 92),
          Sum.inl ([(0, 0x15e00e000b7006c009b005f010d006f00a0010c0065010400e1007400c10070), (0,
            0x11b0021012b00aa000e00c1014001010004004700a9000a0085000900ec010b), (0,
            0xae00810084004f00bb00080154015700fd014b00fb015b00e300d7006e00c9), (0,
            0x96008f004200d10128004e009300b7009900a2012600b000a600d00110004a), (0,
            0x660090006700b501360006005b004900e10018007e00a1013e013d006e00de), (4, 263)], (256,
            256, 37, 257))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 353 212 392586525373068316813723200 83 83 1 13 78 55 ((208,
            347, 180, 258)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 352 348)
            ([Sum.inr (false, s45Deg2 256 256 316 96),
          Sum.inl ([(0, 0xd400510104014d0073007d00a900a401320007013d00220030001500e500d0), (0,
            0x119002501440137012b005c0138015500cb010900ef000400c30060005f00b9), (0,
            0x1540142006c00c70050000b00ff00cc0003002f008c00ee0021000a00f70131), (0,
            0x9a0092008a014000ac00cd0144004500ad008d00ca000c0075006701350092), (0,
            0xce000b003201180123007000730079014a00550132011c01490145007500b9), (4, 340)], (2, 169,
            239, 261))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 353 212 392586525373068316813723200 83 83 1 13 78 55 ((208,
            347, 180, 258)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 5)
            ([Sum.inr (false, s45Deg2 11 2 44 197),
          Sum.inl ([(0, 0x8000b600fb007f00460120003800d800aa00c801330098014a00c100ff0127), (0,
            0x12c000c006800bf00ca0068004a015e00500092011300c300410150015700fb), (0,
            0x1200114005901470092013600820029010e012500a700f9012e013d00bf0134), (0,
            0xe60027006e005c0030015e00a400cb014700200110007300dd0076014b00b4), (0,
            0x1e015d000f00e7012d013e00b600ab005300d60059015800150050000b0089), (4, 189)], (100, 38,
            325, 212))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 353 212 392586525373068316813723200 83 83 1 13 78 55 ((208,
            347, 180, 258)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 348)
            ([Sum.inr (false, s45Deg2 100 38 28 141),
          Sum.inl ([(0, 0xc500b40051002000cb003300b00082014a002b00cc00de00020002012f00b0), (0,
            0xc8009600c000420099014f00730075010f00810149008c0094013500360081), (0,
            0xda012700c100750016003d004c008c00a70118001e00b4009300e0003a0007), (0,
            0x8f0088009b0030012000620089009a00330131006c00a9008900e00122003e), (0,
            0x17010c00b90100010b016000b2012b011c00ac00d9000400cc0130011d0014), (4, 91)], (11, 2,
            309, 156))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 353 212 392586525373068316813723200 83 83 1 13 78 55 ((208,
            347, 180, 258)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 5)
            ([Sum.inr (false, s45Deg2 252 151 220 14),
          Sum.inl ([(0, 0x13b009c000400680033007400b700ea0156010e001f0070006e008700e7009c), (0,
            0xcf00130006002a001b0130014d00030054005800380147015700f901250132), (0,
            0x2400d400860076005c00980123012600e2015d00bb00ca00b7002e01270112), (0,
            0x11b00da00ef00040081006200ae01280021000b0074004f0038014200610058), (0,
            0x3a01400075002300c2015e012100970005013301120115004200c3001b00ed), (4, 176)], (225, 10,
            311, 319))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 353 212 392586525373068316813723200 83 83 1 13 78 55 ((208,
            347, 180, 258)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 348)
            ([Sum.inr (false, s45Deg2 225 10 42 34),
          Sum.inl ([(0, 0xc101260128013a014700e7006e003500f000300023015600b7015400c5014f), (0,
            0x151008500a0013c00e700df001a0003001c0148001f006300ec012000df0013), (0,
            0x15d00130067005000630020006f01530021004e0143013100c30075006d008c), (0,
            0x10e00340157009500d700790012007600860053003700ed00b201440051008f), (0,
            0x13d01200030006e00ee015f0020015c00ea001d006500ea00b8013d000200c6), (4, 315)], (252,
            151, 133, 339))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 353 212 392586525373068316813723200 83 83 1 13 78 55 ((208,
            347, 180, 258)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 348)
            ([Sum.inr (false, s45Deg2 237 71 62 275),
          Sum.inl ([(0, 0xcf00ca01170005006b00890037008300160125005700420114007f00ba0097), (0,
            0x11f00cc00a0010c0068001f00cf0137001100010157004a01250099014c0040), (0,
            0x14501210028009d013200db011200570049010300ac013b00b40153005800a7), (1,
            0x680131007a0016006f016000b500a9), (3, 0x730067), (4, 63)], (296, 302, 266, 206)),
          Sum.inr (false, s45Deg1 26 344),
          Sum.inr (false, s45Deg2 225 305 259 194),
          Sum.inl ([(0, 0xa5010300f700a900e9005800ef010500cf0122012600e9011b00e100030104), (2,
            0x5e012600e9002c)], (91, 197, 260, 261))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 353 212 392586525373068316813723200 83 83 1 13 78 55 ((208,
            347, 180, 258)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 5)
            ([Sum.inr (false, s45Deg2 91 197 93 92),
          Sum.inl ([(0, 0x1190093012200b90124011200580010005e00dd0109015201580109011f00c9), (2,
            0xc8012a01190012)], (225, 305, 94, 159)),
          Sum.inr (false, s45Deg1 26 9),
          Sum.inr (false, s45Deg2 296 302 87 147),
          Sum.inl ([(0, 0x5100a800cd0062003900ac00e1014101360032004800a000d7014701230139), (0,
            0x11f01460007006a0030011300bd012c012e0041011500d101210142009300e5), (0,
            0x14002d001b011e0137009c001d00580027010200670029007a0002006300a1), (1,
            0xcd00340067015100a80115008a005f), (3, 0x190048), (4, 248)], (237, 71, 291,
            78))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 353 212 392586525373068316813723200 83 83 1 13 78 55 ((208,
            347, 180, 258)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 3 25)
            ([Sum.inr (false, s45Deg2 1 267 60 331),
          Sum.inl ([(0, 0x9600220108015001520040014d005e002700da009e001b006b00b800f300c8), (0,
            0x640060009f00710015014500ec005900cd00e300d900aa00490155009f00e8), (0,
            0x900102013a001b015a003c014500cc00690132005d00a800a600c7006d00bc), (0,
            0x102001f00ec00f4009c011d003f003500e100b30038003b00a6012d00390086), (0,
            0x201270055005d001800c200f200bf003200b401400156002e011200ed0008), (4, 128)], (111, 53,
            346, 117))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 353 212 392586525373068316813723200 83 83 1 13 78 55 ((208,
            347, 180, 258)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 7 275)
            ([Sum.inr (false, s45Deg2 286 342 288 65),
          Sum.inl ([(0, 0x22010c00600112002a001600820109013000be0037013800c5011800990067), (0,
            0x15400c0001f000600c6010b005b0081003000f400e500ff00ce016000d200a7), (0,
            0x6400210114005900800117014c00d8003d00df0096004200f4015101030084), (0,
            0x1470159003a007f00c50040014c0114015501570053006901190119004c00a5), (0,
            0xc6005400ac003f000300dc00e5013d0160010d00a300d00064009c00fe0039), (4, 272)], (46, 17,
            67, 237))]) (by rfl) (by rfl)
      simpa only [Nat.cast_one, one_mul, Nat.cast_ofNat] using hfull
    exact hres

end SingmastersConjecture
