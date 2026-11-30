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
public import SingmastersConjecture.FourFive.Sieve.Stage1.Batch34
public import SingmastersConjecture.FourFive.Sieve.Stage1.Batch35
public import SingmastersConjecture.FourFive.Sieve.Stage1.Batch36
public import SingmastersConjecture.FourFive.Sieve.Stage1.Batch37
public import SingmastersConjecture.FourFive.Sieve.Stage1.Batch38
public import SingmastersConjecture.FourFive.Sieve.Stage1.Batch39
public import SingmastersConjecture.FourFive.Sieve.Stage1.Batch40
public import SingmastersConjecture.FourFive.Sieve.Stage1.Batch41
public import SingmastersConjecture.FourFive.Sieve.Stage1.Batch42
public import SingmastersConjecture.FourFive.Sieve.Stage1.Batch43
public import SingmastersConjecture.FourFive.Sieve.Stage1.Batch44
public import SingmastersConjecture.FourFive.Sieve.Stage1.Batch45
public import SingmastersConjecture.FourFive.Sieve.Stage1.Batch46
public import SingmastersConjecture.FourFive.Sieve.Stage1.Batch47
public import SingmastersConjecture.FourFive.Sieve.Stage1.Batch48
public import SingmastersConjecture.FourFive.Sieve.Stage1.Batch49
public import SingmastersConjecture.FourFive.Sieve.Stage1.Batch59
public import SingmastersConjecture.FourFive.Sieve.Stage1.Batch60
public import SingmastersConjecture.FourFive.Sieve.Stage1.Batch61
public import SingmastersConjecture.FourFive.Sieve.Stage1.Batch62
public import SingmastersConjecture.FourFive.Sieve.Stage1.Batch63
public import SingmastersConjecture.FourFive.Sieve.Stage1.Batch64

/-!
# Mordell–Weil Sieve Stage 1 PartPrimes1 (Pillar 6)

Proves `sieve45_stage1_part_primes_1` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option linter.style.longLine false in
set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`PartPrimes1`). -/
theorem sieve45_stage1_part_primes_1 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    (Nat.testBit
      0x38b77f2d7271d35fec4d7fcb2eaf57ff01f4dc7faf6f4db5a160f2ca6eee39a989aa5ea7169dadabbffbf4768fded2da492baa21b5cf52b6d338fe771edde06bb49c286ad5d113ef3186a5a67f67ee ((((265 : ℤ) * m 0 + (134 : ℤ) * m 1 + (267 : ℤ) * m 2 + m 3) % (630 : ℤ)).toNat) = true) ∧ ((Nat.testBit 0x3ffffeffffffffffffffffffffffffff ((((41 : ℤ) * m 0 + (23 : ℤ) * m 1 + (17 : ℤ) * m 2 + (119 : ℤ) * m 3) % (126 : ℤ)).toNat) = true) ∧ ((Nat.testBit 0x4400008020022088848000000000200010404800801000144208001400000040030010000220801020000400200200000020c009800004800004028041100000c0014020400021000000104140414e00080221000000000800200000000080198010004020080008002020000002200000000084000000000000000000400850082028880010088000120100028000000024008400082000000020004220600100a000a2020050000081000081810a000000010280421000001001000040080084000409034011108000000020000000002462080000000000010041080a008020000024002000000502021040000400810180001029000c422881100004000011800000000400000900000000004000400000000010140041200000000000004010000000000000004020100024001400200804008040002200000040001081000000000014002040000000000000002a081028911000001000080000810004110100242001440001000080000240000022200500004048020100510008010000000820200808006000802002008002000040100041014010080240400014008880000204000020000021845000048090110000002000004000000001012281030a0000800000000000008200000000000010210000400000000003002004020d0000000000010280401000000001010040400020000040009000142800040400204002400000200010008000100000003020004422010000c02200120000001010000400004000000000000000000000000020820200000001000000000388c4000000020480000103211101000220000420068040000401000003e0402800342200080810100010200001404820a004119000008c4000020000408000002000200000102900540800012201010202000201402a400020100000a60000040000000000a80000000000000002008040000013000200000000080a00000800188802200e10015003800000000000000040002000001840200404002041003a00608000000910800400008100210008000018004000000420082044000100200041410088120040000004020084008020000400 ((((3909 : ℤ) * m 0 + (3766 : ℤ) * m 1 + (5667 : ℤ) * m 2 + (5700 : ℤ) * m 3) % (6300 : ℤ)).toNat) = true) ∧ ((Nat.testBit 0x59ffe53fbb9e5e32ede0a6edf577fbee15d4ffb33cbe269aadeeef6ef35f9366adf7f6eef6e4fcfb0eeab7eaed8e86d9bfe7e0563b6c75def9b9faff9fffb2fbd97ce7f7ee3efb7df4b9b3ffe0e87dcaeaaffaf3ecc65defbfd5 (((((3 : ℤ) * m 0 + m 2 + (2 : ℤ) * m 3) % (4 : ℤ)) * (180 : ℤ) + (((54 : ℤ) * m 0 + (28 : ℤ) * m 1 + (179 : ℤ) * m 2) % (180 : ℤ))).toNat) = true) ∧ ((Nat.testBit 0xfffffffffefffffff7ffffffffffeefffffffffffdf7dffff7ffffffdfffeff ((((95 : ℤ) * m 0 + (105 : ℤ) * m 1 + (35 : ℤ) * m 2 + (250 : ℤ) * m 3) % (252 : ℤ)).toNat) = true) ∧ (Nat.testBit 0x2014d200900ab0a2018904423005470a1883c78130404a78202043202510a88000020010800400c02500870000b0068400889ac023808200c00b2004a1014108090104100a82400c110b01820010925042200c852710a190100040000340594081384020010280014a722f1000048400420000024c00d124060013c00292080000121000404019c006e0021404218050024044110004082101a21a440000000480822a882040011204000054090142108246a00070044000000200142200010300028149950a540c0000000150100019e818290002d406882623804534058100200710030a100842404c861c80140005811090500402a0004100d26101010a1020000aa15240a830022200004018400102056825000000000000803302014808242e2804a52018738602682144481000d180050881801200140000a08600200424a0a060008091420000a41000b200019248da801c08c0c021a08402580c402038906a08a11140081282288002248140400540003d44204000408841e30381509000024010b240010010000d020c822000205140108004228f445040022144149510012480c06982a001200044024825410000000880960000a8100ef6180c4022000060400102022480b4a28002820ca3404d2402c0010001002088240962509a00890022c24e43008210002404424808266131cb6420a0000089028992208101e82480040e18000ca12c020048001043400100080614a542c9480210241400144080508102400000a1001a1020c408141102e12d0c600400041c0570401440048000429002a282902004202a33b04214120c603c80220b808406007102252483881803a000080000802843000c020840080103c71e ((((m 0) % (2 : ℤ)) * (2520 : ℤ) + (((1725 : ℤ) * m 0 + (1714 : ℤ) * m 1 + (1370 : ℤ) * m 2 + m 3) % (2520 : ℤ))).toNat) = true))))) :=
  by
  have hp_1103 : Nat.testBit
      0x38b77f2d7271d35fec4d7fcb2eaf57ff01f4dc7faf6f4db5a160f2ca6eee39a989aa5ea7169dadabbffbf4768fded2da492baa21b5cf52b6d338fe771edde06bb49c286ad5d113ef3186a5a67f67ee ((((265 : ℤ) * m 0 + (134 : ℤ) * m 1 + (267 : ℤ) * m 2 + m 3) % (630 : ℤ)).toNat) = true := by
    have hp : Sieve45GoodPrime 1103 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
    have h5 : (5 : ZMod 1103) ≠ 0 := by decide
    have h2 : (2 : ZMod 1103) ≠ 0 := by decide
    have : Fact (Nat.Prime 1103) := ⟨hp.1⟩
    have : Fact ((5 : ZMod 1103) ≠ 0) := ⟨h5⟩
    rcases hgp 1103 hp h2 with ⟨x, y, W, hy, hs, hpt, hW⟩
    by_cases hlt_0 : x.val < 368
    · exact sieve45_stage1_batch_34 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.zero_le _) hlt_0
    by_cases hlt_1 : x.val < 736
    · exact sieve45_stage1_batch_35 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.le_of_not_lt hlt_0)
        hlt_1
    exact sieve45_stage1_batch_36 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.le_of_not_lt hlt_1)
        x.val_lt
  have hp_1171 : Nat.testBit 0x3ffffeffffffffffffffffffffffffff ((((41 : ℤ) * m 0 +
      (23 : ℤ) * m 1 + (17 : ℤ) * m 2 + (119 : ℤ) * m 3) % (126 : ℤ)).toNat) = true := by
    have hp : Sieve45GoodPrime 1171 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
    have h5 : (5 : ZMod 1171) ≠ 0 := by decide
    have h2 : (2 : ZMod 1171) ≠ 0 := by decide
    have : Fact (Nat.Prime 1171) := ⟨hp.1⟩
    have : Fact ((5 : ZMod 1171) ≠ 0) := ⟨h5⟩
    rcases hgp 1171 hp h2 with ⟨x, y, W, hy, hs, hpt, hW⟩
    by_cases hlt_0 : x.val < 391
    · exact sieve45_stage1_batch_37 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.zero_le _) hlt_0
    by_cases hlt_1 : x.val < 782
    · exact sieve45_stage1_batch_38 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.le_of_not_lt hlt_0)
        hlt_1
    exact sieve45_stage1_batch_39 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.le_of_not_lt hlt_1)
        x.val_lt
  have hp_1187 : Nat.testBit
      0x4400008020022088848000000000200010404800801000144208001400000040030010000220801020000400200200000020c009800004800004028041100000c0014020400021000000104140414e00080221000000000800200000000080198010004020080008002020000002200000000084000000000000000000400850082028880010088000120100028000000024008400082000000020004220600100a000a2020050000081000081810a000000010280421000001001000040080084000409034011108000000020000000002462080000000000010041080a008020000024002000000502021040000400810180001029000c422881100004000011800000000400000900000000004000400000000010140041200000000000004010000000000000004020100024001400200804008040002200000040001081000000000014002040000000000000002a081028911000001000080000810004110100242001440001000080000240000022200500004048020100510008010000000820200808006000802002008002000040100041014010080240400014008880000204000020000021845000048090110000002000004000000001012281030a0000800000000000008200000000000010210000400000000003002004020d0000000000010280401000000001010040400020000040009000142800040400204002400000200010008000100000003020004422010000c02200120000001010000400004000000000000000000000000020820200000001000000000388c4000000020480000103211101000220000420068040000401000003e0402800342200080810100010200001404820a004119000008c4000020000408000002000200000102900540800012201010202000201402a400020100000a60000040000000000a80000000000000002008040000013000200000000080a00000800188802200e10015003800000000000000040002000001840200404002041003a00608000000910800400008100210008000018004000000420082044000100200041410088120040000004020084008020000400 ((((3909 : ℤ) * m 0 + (3766 : ℤ) * m 1 + (5667 : ℤ) * m 2 + (5700 : ℤ) * m 3) % (6300 : ℤ)).toNat) = true := by
    have hp : Sieve45GoodPrime 1187 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
    have h5 : (5 : ZMod 1187) ≠ 0 := by decide
    have h2 : (2 : ZMod 1187) ≠ 0 := by decide
    have : Fact (Nat.Prime 1187) := ⟨hp.1⟩
    have : Fact ((5 : ZMod 1187) ≠ 0) := ⟨h5⟩
    rcases hgp 1187 hp h2 with ⟨x, y, W, hy, hs, hpt, hW⟩
    by_cases hlt_0 : x.val < 396
    · exact sieve45_stage1_batch_40 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.zero_le _) hlt_0
    by_cases hlt_1 : x.val < 792
    · exact sieve45_stage1_batch_41 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.le_of_not_lt hlt_0)
        hlt_1
    exact sieve45_stage1_batch_42 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.le_of_not_lt hlt_1)
        x.val_lt
  have hp_1637 : Nat.testBit
      0x59ffe53fbb9e5e32ede0a6edf577fbee15d4ffb33cbe269aadeeef6ef35f9366adf7f6eef6e4fcfb0eeab7eaed8e86d9bfe7e0563b6c75def9b9faff9fffb2fbd97ce7f7ee3efb7df4b9b3ffe0e87dcaeaaffaf3ecc65defbfd5 (((((3 : ℤ) * m 0 + m 2 + (2 : ℤ) * m 3) % (4 : ℤ)) * (180 : ℤ) + (((54 : ℤ) * m 0 + (28 : ℤ) * m 1 + (179 : ℤ) * m 2) % (180 : ℤ))).toNat) = true := by
    have hp : Sieve45GoodPrime 1637 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
    have h5 : (5 : ZMod 1637) ≠ 0 := by decide
    have h2 : (2 : ZMod 1637) ≠ 0 := by decide
    have : Fact (Nat.Prime 1637) := ⟨hp.1⟩
    have : Fact ((5 : ZMod 1637) ≠ 0) := ⟨h5⟩
    rcases hgp 1637 hp h2 with ⟨x, y, W, hy, hs, hpt, hW⟩
    by_cases hlt_0 : x.val < 410
    · exact sieve45_stage1_batch_43 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.zero_le _) hlt_0
    by_cases hlt_1 : x.val < 820
    · exact sieve45_stage1_batch_44 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.le_of_not_lt hlt_0)
        hlt_1
    by_cases hlt_2 : x.val < 1230
    · exact sieve45_stage1_batch_45 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.le_of_not_lt hlt_1)
        hlt_2
    exact sieve45_stage1_batch_46 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.le_of_not_lt hlt_2)
        x.val_lt
  have hp_1723 : Nat.testBit 0xfffffffffefffffff7ffffffffffeefffffffffffdf7dffff7ffffffdfffeff
      ((((95 : ℤ) * m 0 + (105 : ℤ) * m 1 + (35 : ℤ) * m 2 + (250 : ℤ) * m 3) % (252 : ℤ)).toNat) =
      true := by
    have hp : Sieve45GoodPrime 1723 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
    have h5 : (5 : ZMod 1723) ≠ 0 := by decide
    have h2 : (2 : ZMod 1723) ≠ 0 := by decide
    have : Fact (Nat.Prime 1723) := ⟨hp.1⟩
    have : Fact ((5 : ZMod 1723) ≠ 0) := ⟨h5⟩
    rcases hgp 1723 hp h2 with ⟨x, y, W, hy, hs, hpt, hW⟩
    by_cases hlt_0 : x.val < 575
    · exact sieve45_stage1_batch_47 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.zero_le _) hlt_0
    by_cases hlt_1 : x.val < 1150
    · exact sieve45_stage1_batch_48 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.le_of_not_lt hlt_0)
        hlt_1
    exact sieve45_stage1_batch_49 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.le_of_not_lt hlt_1)
        x.val_lt
  have hp_2467 : Nat.testBit
      0x2014d200900ab0a2018904423005470a1883c78130404a78202043202510a88000020010800400c02500870000b0068400889ac023808200c00b2004a1014108090104100a82400c110b01820010925042200c852710a190100040000340594081384020010280014a722f1000048400420000024c00d124060013c00292080000121000404019c006e0021404218050024044110004082101a21a440000000480822a882040011204000054090142108246a00070044000000200142200010300028149950a540c0000000150100019e818290002d406882623804534058100200710030a100842404c861c80140005811090500402a0004100d26101010a1020000aa15240a830022200004018400102056825000000000000803302014808242e2804a52018738602682144481000d180050881801200140000a08600200424a0a060008091420000a41000b200019248da801c08c0c021a08402580c402038906a08a11140081282288002248140400540003d44204000408841e30381509000024010b240010010000d020c822000205140108004228f445040022144149510012480c06982a001200044024825410000000880960000a8100ef6180c4022000060400102022480b4a28002820ca3404d2402c0010001002088240962509a00890022c24e43008210002404424808266131cb6420a0000089028992208101e82480040e18000ca12c020048001043400100080614a542c9480210241400144080508102400000a1001a1020c408141102e12d0c600400041c0570401440048000429002a282902004202a33b04214120c603c80220b808406007102252483881803a000080000802843000c020840080103c71e ((((m 0) % (2 : ℤ)) * (2520 : ℤ) + (((1725 : ℤ) * m 0 + (1714 : ℤ) * m 1 + (1370 : ℤ) * m 2 + m 3) % (2520 : ℤ))).toNat) = true := by
    have hp : Sieve45GoodPrime 2467 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
    have h5 : (5 : ZMod 2467) ≠ 0 := by decide
    have h2 : (2 : ZMod 2467) ≠ 0 := by decide
    have : Fact (Nat.Prime 2467) := ⟨hp.1⟩
    have : Fact ((5 : ZMod 2467) ≠ 0) := ⟨h5⟩
    rcases hgp 2467 hp h2 with ⟨x, y, W, hy, hs, hpt, hW⟩
    by_cases hlt_0 : x.val < 412
    · exact sieve45_stage1_batch_59 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.zero_le _) hlt_0
    by_cases hlt_1 : x.val < 824
    · exact sieve45_stage1_batch_60 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.le_of_not_lt hlt_0)
        hlt_1
    by_cases hlt_2 : x.val < 1236
    · exact sieve45_stage1_batch_61 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.le_of_not_lt hlt_1)
        hlt_2
    by_cases hlt_3 : x.val < 1648
    · exact sieve45_stage1_batch_62 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.le_of_not_lt hlt_2)
        hlt_3
    by_cases hlt_4 : x.val < 2060
    · exact sieve45_stage1_batch_63 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.le_of_not_lt hlt_3)
        hlt_4
    exact sieve45_stage1_batch_64 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.le_of_not_lt hlt_4)
        x.val_lt
  exact ⟨hp_1103, hp_1171, hp_1187, hp_1637, hp_1723, hp_2467⟩

end SingmastersConjecture
