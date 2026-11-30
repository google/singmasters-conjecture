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
# Mordell–Weil Sieve Stage 2B Batch2B (Pillar 6)

Proves `sieve45_stage2b_batch_2_b`: deep prime congruence certificates for `Batch2B` of
  `sieve45Congs`.
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2B deep congruence certificates (`Batch2B`). -/
theorem sieve45_stage2b_batch_2_b (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ)
    (hv : v ∈ knownVectors45) (hmu : m - v = sieve45BBase • u)
    (hgp : Sieve45ValidAtGoodPrimes m) :
    ∀ t ∈ ([(149, 113, 97, 90), (163, 56, 82, 40)] : List (ℕ × ℕ × ℕ × ℕ)),
      (t.1 : ℤ) ∣ (u 0 + (t.2.1 : ℤ) * u 1 + (t.2.2.1 : ℤ) * u 2 + (t.2.2.2 : ℤ) * u 3) :=
  by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · have hres : (149 : ℤ) ∣ (u 0 + (113 : ℤ) * u 1 + (97 : ℤ) * u 2 + (90 : ℤ) * u 3) := by
      have hp : Sieve45GoodPrime 1103 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 1103) ≠ 0 := by decide
      have h2 : (2 : ZMod 1103) ≠ 0 := by decide
      have : Fact (Nat.Prime 1103) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 1103) ≠ 0) := ⟨h5⟩
      rcases hArith 1103 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 1103 hp h2
      have hmu' : m - v = ((392586525373068316813723200 : ℕ) : ℤ) • u := hmu
      rcases hComb.2.2.2.2.2.1 1103 392586525373068316813723200 149 1 113 97 90 0 ((649, 67, 217,
          70))
        h2 valid toJ hM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hfull : (149 : ℤ) ∣ (((1 : ℕ) : ℤ) * u 0 + ((113 : ℕ) : ℤ) * u 1 +
          ((97 : ℕ) : ℤ) * u 2 + ((90 : ℕ) : ℤ) * u 3) := by
        simp only [knownVectors45, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hComb.2.2.2.2.2.2.2.1 1103 662 392586525373068316813723200 149 149 1 113 97 90
            ((649, 67, 217, 70)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1101 5)
            ([Sum.inr (false, s45Deg2 273 132 724 973),
          Sum.inl ([(0, 0x285019d034500700162023102c300510337003a010b02070233044000e10351), (0,
            0x43c007103a6030d029c00dd03f5018c027102ee00db029700b300a2007e028c), (0,
            0x1f5034d00b5020e01ed010a028b0338014700db02c3025003560204021801d6), (0,
            0x1c800e1043e02780081027f0400036b044e01da033c02340205013b017d023d), (0,
            0x34b00e3005303d201dc03d2014d0099011d000b0004044103f7004402810244), (0,
            0x181032c028002fe026503250022036b019302f9038b01570205025602e602f4), (0,
            0x1ac0246013f00b4006503a903ca02f3012e002e03170214007900590243032b), (0,
            0x1560192001f019d02b003a8008f0233039100ef03ba01ea02d201c300b600c0), (0,
            0x2f1023a011903ab036203f10297010c0146009d00fc000800b7017b005b0004), (3, 0x1a900d6), (4,
            205)], (886, 759, 1001, 330))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 1103 662 392586525373068316813723200 149 149 1 113 97 90
            ((649, 67, 217, 70)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1101 1098)
            ([Sum.inr (false, s45Deg2 886 759 102 773),
          Sum.inl ([(0, 0x42701a70402014d034e009d0021002c0322035403bb039b0180039001d20232), (0,
            0x7a01b5026d033903eb006c007903d50220027301d50317034b010202c2006f), (0,
            0x11202ce028f003003c8022e005d018a02a8040a0145015500a001c20439035b), (0,
            0x12203680399018e021701b60448029102d8013a011f02e3024403cd023c0119), (0,
            0xde021704290054040d041302bb0125006300660220037602f2014001be026b), (0,
            0x3590344016b0358038e02c300d403ed0344020d03f403df00df0026031202fe), (0,
            0x2e100f401820234019903a002340064017e02150383040b036f01f203090342), (0,
            0x17701a0018302a003490050031603db026802af01c0028e024e03e304000081), (0,
            0xa3013c043202b90070000c02490162015302d300e2017b031d023402d40322), (3, 0x2fb0193), (4,
            463)], (273, 132, 379, 130))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 1103 662 392586525373068316813723200 149 149 1 113 97 90
            ((649, 67, 217, 70)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1102 5)
            ([Sum.inr (false, s45Deg2 797 474 946 95),
          Sum.inl ([(0, 0x2b703ed017c022b02690444029401a2016c021a019b0380007e0007011f0009), (0,
            0x950132021402c101fd023402b300ca033e034702040418011c02c202770045), (0,
            0x28a01f8008101b103ce015e005c003601a30408025601950256010d02a80322), (0,
            0x18200c500b203b20334014b00440259026603d100c504380077033d02bd00cc), (0,
            0x36f0042010c03c500e102130109008a037c016803550294030f01c4011701e3), (0,
            0x38d040701ea031702b8026c023c015a027e004b02fc007300d402770322000f), (0,
            0x2ae039802a503ea043d0347032702f5001c022102fc01e60093000d03f2034f), (0,
            0x4390047030402d30094020c02b1018a018b030c0311029d00d7027400b40245), (0,
            0xa2028c0315038603150248014e026901fb012a040c02000161004501ae0201), (3, 0x38701a7), (4,
            755)], (272, 249, 197, 460))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 1103 662 392586525373068316813723200 149 149 1 113 97 90
            ((649, 67, 217, 70)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1102 1098)
            ([Sum.inr (false, s45Deg2 272 249 906 643),
          Sum.inl ([(0, 0x30a001d01be0068039d032a0304024d003802a700aa007b0338025b041900b3), (0,
            0x1eb03c000d70445040d03e101ff00e00353042400940321041102b100ab017b), (0,
            0x4390300008101b200a8025002bc028f03b900e7014600ee0139016503a90441), (0,
            0x3b302020089040003ce00fc036c00790355040003c600ec00870432036d0397), (0,
            0x2e50242027b0212010b02f001770149004801060128033e035300eb01b8015b), (0,
            0x181022a02d403f5007c02c103de004201e7017401e2001300320302032102f3), (0,
            0x1b501ea01300061041101370370029903fe0079005302bc02e6039a0143043f), (0,
            0x3c30252017b010c041e001a00b0035701830153039f03550122028b02070143), (0,
            0x1da001a00ac0307044a0144032003cc014101fa02ba015003c6039201140120), (3, 0x2160021), (4,
            266)], (797, 474, 157, 1008))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 1103 662 392586525373068316813723200 149 149 1 113 97 90
            ((649, 67, 217, 70)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 5)
            ([Sum.inr (false, s45Deg2 486 1094 221 547),
          Sum.inl ([(0, 0x2420327032402ea00ec0143013204050096021901d5023202630377010802d9), (0,
            0x19b009f0338002c01ed03bf022e02fe02af020202db00b403a203b104120301), (0,
            0x134015c026a02f5037b03d001240130027d034a03ba0264006d005102af03ff), (0,
            0x17802ae03a60427027a028500fb028600350443036d015f017a00e4020902c8), (0,
            0x18c03a5033201f201ff012a03e103f0016a00b703ab029f034b014a02c302f9), (0,
            0xbe02f4025f000e01970169023c001f020b041301140226026e03200444005c), (0,
            0x3850199040801b6039a01d300da033c031f020a021100c70298015c027303b8), (0,
            0xce029902ca03830131029f015a02330157016f01a90089009101f002ec011b), (0,
            0x18401ef00d80258030f03cd036f02d8015a0031033d0435027a01c501db0199), (3, 0x1a0296), (4,
            375)], (1084, 492, 457, 875))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 1103 662 392586525373068316813723200 149 149 1 113 97 90
            ((649, 67, 217, 70)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 1098)
            ([Sum.inr (false, s45Deg2 1084 492 646 228),
          Sum.inl ([(0, 0x200042802f30112044303dd015802cd032202570148017c01d20059028e010d), (0,
            0xf501fb00f3014b021b039d040e010e03e300c603a9002603ba015f01d6009f), (0,
            0x26400d3017f00cf036000f2033f042402000427021d03c502ff029b01be024f), (0,
            0x1f101ff0069013e0364009e01920243024f02b3014e013902ba0212026c0185), (0,
            0x2de03ac01ff00510054017700ec0013023103c800d70208012a03c803ff01ed), (0,
            0x30302c80006044c03c80284022801ea0100043a01ea0311012c01bd00cc01a4), (0,
            0x8301280316010d007e02ee039c0193033b0169037501ce0276003f00ed00da), (0,
            0x56032e018503db021e025b042c019a0333037d043c008903ae014e009700e9), (0,
            0xb039301300172023403b2016b019f017303e2043900f5006700ba01fe01d0), (3, 0x23e02d0), (4,
            578)], (486, 1094, 882, 556))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 1103 662 392586525373068316813723200 149 149 1 113 97 90
            ((649, 67, 217, 70)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 5)
            ([Sum.inr (false, s45Deg2 639 534 1033 14),
          Sum.inl ([(0, 0x3b9025503e600f50325021a0268019a008601cf02b2003402460384022300a9), (0,
            0x3d7012e02aa0367022c01fb043a01d100e401210206035a022c003e04280321), (0,
            0x7d02d502af006201da01d203c10436027102f700c4013b00800061013f0201), (0,
            0x21d0077017801d4029e00050265011e033201fd00c300c6019702ca01b80407), (0,
            0x32f0207000f00ef02da041004230084043f022c03f501b902f6026503890283), (0,
            0x381014e0167004a02a801fa02ba00fe04330124007e02fa0337040a04410213), (0,
            0x1c0035030903c103a300fc022d027601e2005503c003a5020b00cf03460103), (0,
            0x9d028f0297041b00e803af02e702ce041c0121019f021f03bc032300f602cd), (0,
            0x27603180119042900cf01dc0350004a022e01af03ec032b0050017c013501e5), (3, 0xcf03fe), (4,
            522)], (287, 870, 588, 737))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 1103 662 392586525373068316813723200 149 149 1 113 97 90
            ((649, 67, 217, 70)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 1098)
            ([Sum.inr (false, s45Deg2 287 870 515 366),
          Sum.inl ([(0, 0xc6028d0079015c032c005602ff01fc03d103d800e402bc018202df01d201c9), (0,
            0x2e6032b01300067005502b800e5039a01ad00f401e203f7013502f7011402c6), (0,
            0x9037202ab01e2002c00a9018a0115000d014c01be02c5028a025a01ef0140), (0,
            0x16202e302a701b900a40407006c032f035b043a0246036c004c032c01240248), (0,
            0x34203ae03c1024e00700129016c012c03f003d503810340027000ec02e70162), (0,
            0x160029f008c0116032e024102aa01f402620189018801cc0276031f031c02c6), (0,
            0x9a01f2026f00d0019d015001b9022100b203d103a40218024b02d3008803c5), (0,
            0x14d030a0299018e01ba03dc019e009b039d040a010501fb021803b402a900c2), (0,
            0x17001c600ec02ba0304042c041101da029c0391043801c1042c00ad00cf01f0), (3, 0x1e30120), (4,
            292)], (639, 534, 70, 1089))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 1103 662 392586525373068316813723200 149 149 1 113 97 90
            ((649, 67, 217, 70)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 1098)
            ([Sum.inr (false, s45Deg2 553 812 456 1038),
          Sum.inl ([(0, 0x226007f043f03a10160042003b6008502d70257029a0106010f0322017a018c), (0,
            0x85032e017f0296018d039100ee00c60266003702ed031d025300af0046017a), (0,
            0x213007c00a303b302f003ec00ba00260185007401c0038f0448006d011100fb), (0,
            0x11b015f034402a601b8008e0018009c01f3000100c003f002830209028502c3), (0,
            0x3e602b403fa005f0334023d018001de004d004f01a003fc018b012a00fb0208), (0,
            0x20700150284039702d502360230024002fb03a00017029603580400025c0308), (0,
            0x43203df042903b602d2031c031f02790288019c024201d601a9023f030f0285), (0,
            0x7301dc041f021202090040025901cb02d1010e025a03f6034b014b0126009e), (0,
            0x3c30367011b022600fb0320020f0442037a011d01c3043f01f103a6014c01e4), (3, 0x1e1034f), (4,
            944)], (646, 977, 116, 558))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 1103 662 392586525373068316813723200 149 149 1 113 97 90
            ((649, 67, 217, 70)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 5)
            ([Sum.inr (false, s45Deg2 646 977 987 545),
          Sum.inl ([(0, 0x2d600ab0368027102aa02d8026000c902a102cb016e041a0332028001e20299), (0,
            0x2d400de0354006300d5029402be023a01ba025a01fc03d5000a021700ae017a), (0,
            0x31f0328003703d8026403e400a302d203dc00d003de0032011c02fd01c100e6), (0,
            0x7803a60228003a018801980188009b03ec000d01ea01d603b601ea004b0444), (0,
            0x1a402d3038f0113008f01e703da00520050037a02fc02b703bd002900c80132), (0,
            0x44a0194024a014403d4006504170141009702780017000d043000c103ba01b5), (0,
            0x4410436035800a7020a02ab0376005102c60378003d019f028d0023023b0314), (0,
            0x2ef01d9033000e903bc029d025a01be01c3003f017b0247037901df00d30165), (0,
            0x36c0073011e0300027800a6000a043d029900fd039302840196042102f102f2), (3, 0x10703fb), (4,
            995)], (553, 812, 647, 65))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 1103 662 392586525373068316813723200 149 149 1 113 97 90
            ((649, 67, 217, 70)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 3 25)
            ([Sum.inr (false, s45Deg2 735 1083 92 15),
          Sum.inl ([(0, 0x18d023e01b6033b02ae01bc019d02ac01c702ba040c014d03bc026a026f0189), (0,
            0x18f03d80208006c02aa003301030316008d0119014201b6012d00d204100051), (0,
            0x44302c003730252028702b602d803dc014602b603150389009903780224015c), (0,
            0x24002150410013f00ed032c01b9044803ff037e041402870148011f00dd03cf), (0,
            0xc8033a00cc011d01ce01a0009e037803fe02ed0323040600b50022017303bd), (0,
            0x28301eb03f602dc0049020d0168023b000a01aa0206022e01be043201b60125), (0,
            0x1203ab003b03cf03ac015f0191041a039b019403b8042c023f0342006c01cf), (0,
            0x17c03b1035f02a20250023001db011701cc01ae019d010a0241004003690086), (0,
            0x13303b8015700e900fb00560092011600fa00ed025f00c000fb031e00990419), (3, 0xa50036), (4,
            772)], (486, 569, 116, 760))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 1103 662 392586525373068316813723200 149 149 1 113 97 90
            ((649, 67, 217, 70)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 7 275)
            ([Sum.inr (false, s45Deg2 337 890 572 129),
          Sum.inl ([(0, 0x156016d00a3032702650230023602d903d404410349037a0188007a01980433), (0,
            0x2dc0350010f02f8020b02aa01b100f00237038800c903150289031a01cc00c9), (0,
            0x36300610190041703e701ad00e300d20060010b004901fa0292009a036800a0), (0,
            0x10002a5003d032a042d043f02420015004c03b10359033b0298004e016602b8), (0,
            0x1ce02e50307024401ea01f3015600ea01e602760364028c03bc035c038e0306), (0,
            0x2f301d003430433044600030066036a02c200fc0435025f0244043c01d200e0), (0,
            0xc40388010f00e4017901e7024a010d0110021501580220000301a501d70280), (0,
            0x25d01a3041f01a4016b030c010802ef0206035d023801fe03a300ac030801a8), (0,
            0x3c043e005d0041028b01c500e7005d031603990372002901b202b10159022c), (3, 0x333011b), (4,
            411)], (334, 1098, 738, 0))]) (by rfl) (by rfl)
      simpa only [Nat.cast_one, one_mul, Nat.cast_ofNat] using hfull
    exact hres
  · have hres : (163 : ℤ) ∣ (u 0 + (56 : ℤ) * u 1 + (82 : ℤ) * u 2 + (40 : ℤ) * u 3) := by
      have hp : Sieve45GoodPrime 4153 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 4153) ≠ 0 := by decide
      have h2 : (2 : ZMod 4153) ≠ 0 := by decide
      have : Fact (Nat.Prime 4153) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 4153) ≠ 0) := ⟨h5⟩
      rcases hArith 4153 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 4153 hp h2
      have hmu' : m - v = ((392586525373068316813723200 : ℕ) : ℤ) • u := hmu
      rcases hComb.2.2.2.2.2.1 4153 392586525373068316813723200 163 1 56 82 40 0 ((2170, 30, 1395,
          3396))
        h2 valid toJ hM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hfull : (163 : ℤ) ∣ (((1 : ℕ) : ℤ) * u 0 + ((56 : ℕ) : ℤ) * u 1 + ((82 : ℕ) : ℤ) * u 2 +
          ((40 : ℕ) : ℤ) * u 3) := by
        simp only [knownVectors45, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hComb.2.2.2.2.2.2.2.1 4153 2492 392586525373068316813723200 163 163 1 56 82 40
            ((2170, 30, 1395, 3396)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 4151 5)
            ([Sum.inr (false, s45Deg2 2958 2354 4089 4050),
          Sum.inl ([(0, 0xa520a680977029204e40d2302690a2c1032055e027a0eee03ef04390a600b03), (0,
            0x2d20bc001a8084f08880fe0091a09b809080c95026b02c308b60f2701210aab), (0,
            0x87b10130e1602b10c9a0f7e063908670ec20b0c012e005500680da5096a0633), (0,
            0x7f40fc60ccb063d0f9f098604d90ab1054f07a809ba06fe0a4c0ce807b80fd7), (0,
            0x3c203940e52024b05a6094a02b00b3001030e3400a107420a4d0e8e027b05a5), (0,
            0xfbe0a4708bf0a1a01e90d3c00cb07860aa000900b010ed206b50c430e890ab0), (0,
            0xefd0bec079c1012005108710058054106b10c000bf5100c0ee409390a7b0d20), (0,
            0x38d004b04c50712024b046408b506b807b4064804df00db0ebe0bf2062d0287), (0,
            0xd92050007ef0af60a650ff3021d04e003a400dd03e8055805e90e9204ea0f45), (0,
            0x128055808d40507002b095d0a7000ab0bce0ffc0ab10dc603a00adb064600fc), (4, 3456)], (268,
            2431, 766, 2738))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4153 2492 392586525373068316813723200 163 163 1 56 82 40
            ((2170, 30, 1395, 3396)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 4151 4148)
            ([Sum.inr (false, s45Deg2 268 2431 3387 1415),
          Sum.inl ([(0, 0xae70b0d0b430f1c06f10a2102020ce6098c09e304c208840c580df3087303f0), (0,
            0x2b60a4803e309c40561042305880784075d0dbc093b08b0076e0836001702ac), (0,
            0xce00e44042f0f5a0f7c013101d90ff506a00ba702f20d0c008e002b06990a2e), (0,
            0x32a0c5601160ef405b5025a008307bd0b3e10080618065f09630aa308dd0c26), (0,
            0xca90bbb085f0af10c89005e03bb038901190a780dee08bf084b0c4d04bd09e7), (0,
            0x71f011a08d90a1f06e0101b00a60bd0003108f605ee042e0a2206a20c7700cb), (0,
            0xcfb053b08cf0f9906dd0a840e7707fb0e0e0acd0cef02a20b45042e02a803d4), (0,
            0xe6904430bc405fa01cd0d480f48095303aa04be0fdd102205fc059b02880ac7), (0,
            0xbb6016f01150879014709f500dc051800ff08eb04f3088e0c7004f60a270678), (0,
            0x7e00946052c031d0a6f08650dd000520ac405d40d0e0ada03980bad0e8b02b8), (4, 657)], (2958,
            2354, 64, 103))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4153 2492 392586525373068316813723200 163 163 1 56 82 40
            ((2170, 30, 1395, 3396)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 4152 5)
            ([Sum.inr (false, s45Deg2 1893 3705 3148 3499),
          Sum.inl ([(0, 0x68e0e5c036d0cc2009701f70aa30853092b03ab060a0d5702ce05920d4b0439), (0,
            0x6820010080c01e70af905b405c509900fb200700dda0a5c008b082f0f2000db), (0,
            0x202017203070035100709f00d570f8c08670b4b01a5098b005d02680f69001c), (0,
            0x7e307e10ab0020a0d46096f0a930d9501a00a7700700c28035402e50ffc0a9c), (0,
            0xc240a830015020e0fae01d009fa076c043410100c6f05b90ec709ab0e6f0327), (0,
            0xb120c8e024c100006c3045d034305fe051808bf09a508120fe80d8000110d82), (0,
            0x61806f20d2b0902102c002300540642087302cb08d6061706f007ba102004a5), (0,
            0xb8b04b20d0903e105370b8e0f1e0513008c0c3f02e6028305a308200e870dd0), (0,
            0xa3f0430050d04620ab30ce50f7608340da503530ee5083404060efb0b7d0953), (0,
            0x9f400c80d4c0f28066b0c5c098f064b065109360c610ed6017c069b01270e89), (4, 281)], (2342,
            545, 1290, 1319))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4153 2492 392586525373068316813723200 163 163 1 56 82 40
            ((2170, 30, 1395, 3396)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 4152 4148)
            ([Sum.inr (false, s45Deg2 2342 545 2863 2834),
          Sum.inl ([(0, 0x8d109dd04040053085c022409ef03d7069405b2009405d00b8a09550da91003), (0,
            0x2700b6803770ae10b320c3008f5097c0ace0fb310100c2d0a410680073a049e), (0,
            0x5a0018803660c760ea8089c0042037d0f60067404f00162039404b20d820d4c), (0,
            0x2230d950b93037f08c001ec0f1b033b052b0e5c0a160b710e6003d50d131030), (0,
            0x889028208f902ed034a0d4206e7083b0cbd04dc002f0056057e0b4009790ec6), (0,
            0xabf0ddb0d750e11045408870a030ba105790422087802a70251049b0e3800fa), (0,
            0xaf03b209780eca0ffc08130d16016e01a30336000b03720e2c05950a5800cd), (0,
            0x8cb06cc02260e9c0d070a2a04730038033e0481038701f00eca0d1c0b240b79), (0,
            0x610a8c076b094f06930b1e069a0f880f6e00e60e0d0179085c03be06a104da), (0,
            0x57a08b40b9a03e203aa01e902d10a650c8709a40a4e08d607dd08a603250468), (4, 995)], (1893,
            3705, 1005, 654))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4153 2492 392586525373068316813723200 163 163 1 56 82 40
            ((2170, 30, 1395, 3396)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 5)
            ([Sum.inr (false, s45Deg2 2452 3708 3276 1151),
          Sum.inl ([(0, 0x3b40b6501d301080e5305180b10029e0b2c09830b9e01c1079f0a3a07ed0f78), (0,
            0xe5019e070d0314052601bb0a540483020d0d430b9f0a9708de038f0aad0ab2), (0,
            0xe1101ac084e012304100c35029d0b8c0e0e032a0d45069c03490dcb0dd20c8d), (0,
            0x98b01e605e20643032d03a0017c072100ed00ca08b0010c0f7f0876016d0a03), (0,
            0xa9e0bbe005b00770783023f0add027e0b180f180c0f01ea0df208b408250e23), (0,
            0x6a0052f0419033a058d0ce2074c08bc0dc20030072702ba0ec60eb90b890741), (0,
            0xdac028e0cee04580e24039f0a22041d0a71093e018100170c4e0d7907bf05fb), (0,
            0x73d05620722099408fd017d08cd07090f8f0f530a790ac1067708ff0b480a74), (0,
            0xec805aa04710be405b30e390a7c015d078604f0055f074e026c0617066505c9), (0,
            0x58401e809f006150a6409c90eba05600a6404170a6d0ecc0eee0e8d0c4c0388), (4, 3417)], (3489,
            3258, 3771, 3049))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4153 2492 392586525373068316813723200 163 163 1 56 82 40
            ((2170, 30, 1395, 3396)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 0 4148)
            ([Sum.inr (false, s45Deg2 3489 3258 382 1104),
          Sum.inl ([(0, 0x32f06c70eac0b6a0df504ed02d00c4c030602510851032608bc060804210673), (0,
            0x25504c3094f0ab101db0fdb0eb306e207500c2b0bb6083a0137095503460de8), (0,
            0xedf0d8b072d08c701ad0f2100380b1201c00a640f9008a90f620ce6020e08c9), (0,
            0xdd40acf00040441087604970cc80cce02a50c980e76008a0ec303b80cfc07fe), (0,
            0x95100c103410fb6018a0f1f05710c460e7708c50a78026405750fb70f3c0776), (0,
            0xc61071b10070e5d06fd0f6a082f09cd0e08019c0661047b060603330f3d033e), (0,
            0x6940f780eae074306ec01cc0d5901c70a30039003670a70017107010ec4030b), (0,
            0x12804cb02580cd20a6e02030d7c0041077506b80b330d7a02f206ce0e140b49), (0,
            0x88302d2063b061804610a83016b01f2071601eb002d07780a5d093f01dd0745), (0,
            0x174043d0273029d0ee00caa00e709800b1d0b0d04d402100a5f0f1f10070e53), (4, 1745)], (2452,
            3708, 877, 3002))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4153 2492 392586525373068316813723200 163 163 1 56 82 40
            ((2170, 30, 1395, 3396)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 5)
            ([Sum.inr (false, s45Deg2 413 304 3135 3667),
          Sum.inl ([(0, 0xa840d7709df0aca04540a48050109f603b00507063405ce060e06370b520fdd), (0,
            0x2cd052d0c2b0f020dd50ac30113022f0d080a06012f0eff0d49074406550dbf), (0,
            0xcc00f1e0d0c050e0afc03d503d90d840aca0ab6066009b5073605710a220fc9), (0,
            0x5d30267026c0a9f07b2096f00ea0cb409c001d503fb042f085f0ab2029f01a5), (0,
            0xb7806fa08660292072f0cc903440ced0687068e0063076b0580055f0b710361), (0,
            0xa16090204ae09a60271096d0b2409ad0be60e63044e027b0d1808040f4503f4), (0,
            0x32b05f60a14083f0ea9076c0bef03b705310163038700380c000a1d08ab0a82), (0,
            0xec308710c9a0df90140076607210216002609740e5802e508100e9f0d960def), (0,
            0xd750a040b2e062601e80a7605840241051701bc0f55030104080e730f1003a7), (0,
            0x1e60d12071d06870ed504d60a84099707f5003f012701dd0bfd0cc90d090af8), (4, 3413)], (928,
            1507, 3987, 133))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4153 2492 392586525373068316813723200 163 163 1 56 82 40
            ((2170, 30, 1395, 3396)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 1 4148)
            ([Sum.inr (false, s45Deg2 928 1507 166 4020),
          Sum.inl ([(0, 0xce70db2072b01e10cd608a90a63013107c401330a490e970e560b5109ee0132), (0,
            0x1034097108ff059a094d0a630452006207ae00ca034e0e3b06d002dd08f809e5), (0,
            0xeb7012e01ac08eb0fe7032a08f50dbd041e06e20f840d8e0a560fea05fe03ea), (0,
            0x21303d405810e4607a309700dea02a501880b7e021d05ab03f40e900b9e0a1e), (0,
            0x9d60bd70ef10c3b01a60cf20a490c0a04660b070e410be90a8a0b94021004c3), (0,
            0x8b1018006bb05c6084c04c609fb031703640faf05460fe80d5901360ecc06de), (0,
            0xeae06ea0f9b076f0cff0d5f03d50d22082207e3075a00ac02b4055806790f3b), (0,
            0x91f033d090e0385077e007702fa080c0ca40b50095a01e60f180e210dae03ad), (0,
            0xd9208cd0a2e07f10ce5073d0479066c09090f060a6d060a0e530c33000404d2), (0,
            0x8ae01ff0aef00760ca20bf60a8a0dc902ab0bcb0c900a010f7400ff0a090856), (4, 114)], (413,
            304, 1018, 486))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4153 2492 392586525373068316813723200 163 163 1 56 82 40
            ((2170, 30, 1395, 3396)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 4148)
            ([Sum.inr (false, s45Deg2 3865 25 1860 2438),
          Sum.inl ([(0, 0x4560c2401df022903350640071b00f5009a0f980b2105590a400fda0a1201d4), (0,
            0xda205ad005f02990bf30b170cdc0bda02f503110c4903f70983037905f30aa7), (0,
            0x1120b1d0fd10f7a03ed09a50fcd0ce2099d04e608e006bf03720081086c07b1), (0,
            0xeb304e7065a04ba05120f38066505400f0a0ea8028d0fea00390ac7067e0979), (0,
            0x71507ee034108ce0bc60e2808f106440adf0a110f8d0bdc01a8037204d705e6), (0,
            0x73909ff0c6404d10f250aeb0a86012b0a820d480e46080102b9039904e1016f), (0,
            0x3a2077d044c0e510ee50a9800b302380c91009f0f6f05c50fa104a30f190b2d), (0,
            0x6c702cd0f69062005930b5506360fb4092d0cbf08c50f700993060f0c1d00df), (0,
            0xdb7044401d202e2077d05010415057703880d0a024f0489072f07da00bc0a60), (0,
            0xa410423031c093407ad00a40aa3098808e00aea06ad06ee05ab05cc0e1f03aa), (4, 20)], (3957,
            367, 3380, 1114))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4153 2492 392586525373068316813723200 163 163 1 56 82 40
            ((2170, 30, 1395, 3396)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 2 5)
            ([Sum.inr (false, s45Deg2 3957 367 773 3039),
          Sum.inl ([(0, 0xa5e0c7f077807b40e1704ca023d02e60597027c01fb06640d610e4a083705d5), (0,
            0xbe70906044a0e7404e80fd906ac0f08042203f6009f0d1c09da03f10e740cc8), (0,
            0xa8d09a20a3f0ef208a809a10dbe019a0359040b0b970e7208220b300d7308ad), (0,
            0x6ea0384081b029502a20ce2094b033907100a020e080f4708d50fbc06620036), (0,
            0x1d1018e01c10ad70cfd08ab07ff01dd0f5a07980c4c01d90aae0bd9002f0c2f), (0,
            0xd820f5c0af405c80ffc08fb00ce0bc80f84102d039d0e280ec0050d052f0645), (0,
            0x4990e2400c1087d01f4039704e60a0a0f0e04cf04ca07f60fd8009508620511), (0,
            0x3af07ad0025095b0af406640e89086005170c77058e0179061402df06a8087f), (0,
            0x36e0e4f028404b6055403c50210015b04170c200bfd035f005d0c3a00de08ab), (0,
            0xa0309860b60011e0bc50c9a05a0004603fb05980a9a0231056b073609cc0e9e), (4, 382)], (3865,
            25, 2293, 1715))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4153 2492 392586525373068316813723200 163 163 1 56 82 40
            ((2170, 30, 1395, 3396)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 3 25)
            ([Sum.inr (false, s45Deg2 1722 470 517 659),
          Sum.inl ([(0, 0xa77060b022a040409c9008a04aa0a110e95034e0b1b08c507fe0508013f0d5e), (0,
            0xa150952068c08ba058602b4072f05520ecf0abe0394010e0cab043906290dd8), (0,
            0xd7c0aaf042f0eb6099a0a6a057001e90cd8046502660f990bb9071909f50a46), (0,
            0x1690ec50d450aec080801df0ff7070309490e5610220d6506a107d20aa30851), (0,
            0x46207f40cc606f90b4f01c205b303090f0b033c040108840eed0c370303035f), (0,
            0x8490e8b028f024a02c50f60050404170e180dca055c102d08590feb00ef0011), (0,
            0x41b041206d500400b7e00bc0ccf04070b3703550cb803cf03cd047d034e07e7), (0,
            0x5930cba03c40c62050d071b042b093404ae0b5103ae07e00c73011804df0cb4), (0,
            0x672093a095f07f60d7a0cf300ca0f6304e80155072e02510e680a3403fe02d8), (0,
            0x48d0b4d0e2501110b0a07fc0bd707b204c9040c1026024f00e9084302431030), (4, 77)], (2642,
            662, 3552, 653))]) (by rfl) (by rfl)
        · exact hComb.2.2.2.2.2.2.2.1 4153 2492 392586525373068316813723200 163 163 1 56 82 40
            ((2170, 30, 1395, 3396)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m _ u hmu'
            (by decide) (by decide) (by decide) (by decide) hpt_ex (s45Deg1 7 275)
            ([Sum.inr (false, s45Deg2 3951 182 3550 2268),
          Sum.inl ([(0, 0x8c004590e02052007d00c6902d4025e060a0e99018501520ef303cf0ef1050c), (0,
            0xfde01f20ed3056b0be610140c0303030acd0e0b02ab069f005603ec08ec0fd0), (0,
            0xcd8077007d00c150cba01dd0268014509a303b307140a9805b90fb6037c0cdd), (0,
            0x4190f8a0d8f094f0fca030504e9057007d609d109c807af0edc07d60b800b40), (0,
            0x3950c0f048e05ae02d1053302160a1b09e808a20585017a102b002d0e2b0ed1), (0,
            0xff00d8d0d8c0aeb0c2209920cf409fb0cf9027f052b01e10e02004907f203bd), (0,
            0x8209e8002e0b320086026c0a7406650f6105fd08ab053509cb08b60c1f0260), (0,
            0xeda0e5f05a406e107860dd009060b5d0da80b490f1208eb09070faf09c3004c), (0,
            0x63c01ec0dba01d506e206dd059c07030e830e76059d0b7e000c005206e70465), (0,
            0x1a90fd1085c09bf07170ba508650cad03ff06dc04a80e3d0b830bd009ad05f6), (4, 3121)], (600,
            995, 657, 2527))]) (by rfl) (by rfl)
      simpa only [Nat.cast_one, one_mul, Nat.cast_ofNat] using hfull
    exact hres

end SingmastersConjecture
