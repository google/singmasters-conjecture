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
# Mordell–Weil Sieve Stage 2A S4B3 (Pillar 6)

Proves `sieve45_stage2a_s4_b3` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S4B3`). -/
theorem sieve45_stage2a_s4_b3 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (91891800 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]),
      (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)),
      [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (1 : ℤ) * u 1 +
      (0 : ℤ) * u 2 + (1 : ℤ) * u 3) % (2 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)),
      [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((0 : ℤ) * u 0 + (0 : ℤ) * u 1 +
      (0 : ℤ) * u 2 + (1 : ℤ) * u 3) % (2 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]),
      (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]),
      (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (1 : ℤ) * u 1 + (1 : ℤ) * u 2 +
      (1 : ℤ) * u 3) % (2 : ℤ)).toNat) = true) :=
  by
  have hsub_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((-1 : ℤ), (-1 : ℤ), (-1 : ℤ),
      (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ),
      (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 +
      (1 : ℤ) * u 1 + (0 : ℤ) * u 2 + (1 : ℤ) * u 3) % (2 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 1013 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 1013) ≠ 0 := by decide
      have h2 : (2 : ZMod 1013) ≠ 0 := by decide
      have : Fact (Nat.Prime 1013) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 1013) ≠ 0) := ⟨h5⟩
      rcases hArith 1013 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 1013 hp h2
      rcases hComb.2.2.2.2.2.1 1013 91891800 398 1 227 296 335 0 ((559, 335, 596, 814))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((227 : ℕ) : ℤ) * u 1 + ((296 : ℕ) : ℤ) * u 2 +
          ((335 : ℕ) : ℤ) * u 3) % (2 : ℤ)) =
          (((1 : ℤ) * u 0 + (1 : ℤ) * u 1 + (0 : ℤ) * u 2 + (1 : ℤ) * u 3) % (2 : ℤ)) := by
        rw [show (((1 : ℕ) : ℤ) * u 0 + ((227 : ℕ) : ℤ) * u 1 + ((296 : ℕ) : ℤ) * u 2 +
            ((335 : ℕ) : ℤ) * u 3) =
          ((1 : ℤ) * u 0 + (1 : ℤ) * u 1 + (0 : ℤ) * u 2 + (1 : ℤ) * u 3) +
            (2 : ℤ) * ((0 : ℤ) * u 0 + (113 : ℤ) * u 1 + (148 : ℤ) * u 2 + (167 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((91891800 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 1013 608 91891800 2 398 1 227 296 335 ((559, 335, 596,
            814)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 5)
          ([Sum.inr (false, s45Deg2 926 705 878 51),
            Sum.inl ([(0, 0x3e202fb006b003d01f7039f02560164022a020e02cd00e8016f00ac00150273), (0,
              0x1db0001021e01d2031602b200da02aa018b013b0180010f005f00ca0236036b), (0,
              0x2dc036f01b400f80096003300d5015e02b5036c007c01b6001800a501d4005d), (0,
              0x14101cc005003870347034b01030270034a005903d3035f02ac036202cc02a6), (0,
              0x184027402bb0377002f0110001102fc031b02e201c00215037403a501ab033a), (0,
              0x2b2038c034703a70016038301a200c102df016b02d3014c015801af019b03b8), (0,
              0x1e702510140006400c7037603e403d300d80075003e001d00bc025700590162), (0,
              0x10b00e103b70313036502c202fa008c02d001a30134001501df01a003f001bb), (0,
              0x32302460318029b003802c00031026902d6000800720156017300d7012c037b), (0,
              0xa4023e01c202e803a1027b028d01fb0275036702860078034602f202010193), (0,
              0xc802a5003c0270006b038a0116031a010e03680231006401e9031703a5021b), (0,
              0xb6021e039f03c100bd023c02bf002f00ca018a02d503500116012702cc02b6), (3, 0x3b60336)],
              (436, 578, 67, 1)),
            Sum.inr (false, s45Deg2 826 908 944 821),
            Sum.inr (false, s45Deg2 265 656 546 731),
            Sum.inl ([(0, 0x177001d019501ce001903b800c802f5023402c5029d034c01d3004b0214015f), (0,
              0x35e03c9028b02c100c30125022b021e01af01d50249008b01b70394014f01f0), (0,
              0x11030a0038008d002d02cc02b90366031c039b001002d3020300fe03af00aa), (0,
              0x3a8010f0370004f01c200f600ce03480094033a027901c102220192031b0241), (0,
              0x17203e50043008301c80333031c025b014001fa02a2020102ab03ed0142032b), (0,
              0x77013c010d03470113015a01e701f2004000b5018d0165009b0311001c01a8), (0,
              0x34003c8039902fa00bb021301df02b600d701e901fc019202110136003e007e), (0,
              0x152002b01e5032400a1023c01f100d003af01a101be0242005a013f02920346), (0,
              0x12101ae01e2032903ae0157019302e3012103e4007603f10243030f02b30193), (0,
              0x29a01f4016e033b001202ad014c0009036c03bb019601ba016b02b40156010c), (0,
              0x173016c039d033700050175016e03620013024100c5025f03bc03de034c029a), (0,
              0x39a037201e803ab01d603d203f2016c030b00d6005c01c50177013b03240283), (1,
              0x32a02dd0397026000e2010a03d3032a)], (220, 773, 231, 676))]) (by rfl)
              (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 1013 608 91891800 2 398 1 227 296 335 ((559, 335, 596,
            814)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 3 25)
          ([Sum.inr (false, s45Deg2 273 844 708 981),
            Sum.inl ([(0, 0x288027b0137001b025d01f601a40060018a030f0270005802b100c2010c0346), (0,
              0x1b8022502e0012b01ae003601590027039002ec0188022a034e00b7021e039f), (0,
              0x3e30113031d03f300eb0016027b001c02fe015c02dd017b00d901ba00100335), (0,
              0x3990068002a00c902a9019202c601c201a601e6005400dd0008039c01580171), (0,
              0x30c024f0107024601ae01740312010d00a102820175031302b001d103a403a3), (1,
              0x337038201ac0031007a037f004b0206), (2, 0x1d6029301f60316)], (398, 406, 269, 862)),
            Sum.inr (false, s45Deg2 788 98 909 928),
            Sum.inr (false, s45Deg2 167 389 674 966),
            Sum.inl ([(1, 0x1a401a700f2015d012001ae0139029e), (2, 0x33203a7029a007a), (3,
              0x39a016d)], (473, 648, 945, 333)),
            Sum.inr (false, s45Deg1 247 103),
            Sum.inr (false, s45Deg2 456 366 983 127),
            Sum.inl ([(0, 0x128002a03c802bb011d02ca037e01ab03bb02cb018f01380113035100600113), (0,
              0x21601ce020e00b4014100f203d9022500c6036f02fe01e2029a015f01f200e4), (0,
              0x3d10063034102fb03e403d60318033402570326036a00ca002300c301360104), (0,
              0x1fd01fa016a0040023a0339023803350308014900c20118011f012c01810044), (0,
              0x3c5024a00a801be01bd007003cd00d900070112004601b202af027000440171), (0,
              0x1650137001e02110280036a0026039d008201470030035400d60116002903df), (0,
              0x2d500ae02ad0072031803e0016f01af025f00570222024703b902da00430129), (0,
              0x2ab03be00bf01570294039003d00332027d036202f803e600be0020025b001c), (0,
              0x21b02d30096019603c500c503740276019a032a0150014103b902ef039c014d), (0,
              0x30a01430186026a03c6009602f003a1030803de00e50087023e029a033d0097), (0,
              0x3c9015d024a021902be032002460268039d021b036e018c01fd03b202c00065), (0,
              0x18c00ca003a0237021702850009017602b8019c0120037802ba03ca01ea000e), (2,
              0x38f0309028c0142), (3, 0x3e10136), (4, 935)], (531, 1008, 54, 422)),
            Sum.inr (false, s45Deg2 921 907 723 802),
            Sum.inr (false, s45Deg2 482 504 503 48),
            Sum.inl ([(0, 0x2b90212038e0133022101f600ea016a006f037e02e6019f00a7013b010802a8), (0,
              0x1b02cd01c902b202cb02690337021a03e6006203cc029102f703ce001a035d), (0,
              0x203017100a9022d026e035f010e019b012503d903b1029802c9029601aa0144), (0,
              0x310014b03a90124009b01c9030d006202cf014602e30070034c010d00a20326), (0,
              0x88012f0124026401f6036f02dd025700fe023e029e033e02030212022502b6), (2,
              0x14f00fc01970290), (4, 872)], (420, 34, 488, 121))]) (by rfl)
              (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 1013 608 91891800 2 398 1 227 296 335 ((559, 335, 596,
            814)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 275)
          ([Sum.inr (false, s45Deg2 868 504 235 683),
            Sum.inl ([(0, 0x1e401fb036b0026033d00fe002a025401b9019902940133014501b8031701bd), (0,
              0x1902d80141039e00c002090362032b022303d601af03ac0135017a02c00357), (0,
              0x19a03b700be02e700f50081029a0001033b00bb037300f6006f0382025702c4), (0,
              0x10019e0149033f024e03a301f302b7031c029001a2038e01dc01be035202d6), (0,
              0x2230142025e03be00c902b9015301e30267008300e30294030d0053007a02a9), (0,
              0x3b0014d0311011001c4001e008d02f5000b0020032d029c035701bd01ae0132), (0,
              0x26303e9011202ec001f004f013601fc01ba016002eb03640179011c03ba0353), (0,
              0x23202c4010301ce031802cc021801e4034d005a0215016f021303a0030d039d), (0,
              0x14d034603e8039700510346017e0011039c01c80140028902e4006e028302f1), (0,
              0x2c10259036301ac03a20087021101ce0381012000cf03d30298013302d90100), (0,
              0x1fc01ef0312004c01a9035701dd033802ea02b202b3025b012000fd01b30157), (0,
              0x1f9018501ef03c102ee01c103d603e101d1028101c4003b03a600ce03ee0009), (0,
              0x2c200d9005001eb023100520278025300ea02eb018703a401c5012d033a0050), (0,
              0x3a10351027501ba034600ef025202f903b202540289003601ef036a008f01c6), (0,
              0x1e701ea02cf010a002603dc03c203610089010501bc01cc014a0037021003ef), (0,
              0x5b013c0384035a0094038902f90136009e02f702700273004703090142030e)], (222, 991, 230,
              823)),
            Sum.inl ([(0, 0x2b1014701bb03840067016d00860171032502db021900460324002900920214), (0,
              0x35006d013e036a0116021e019501b00328023c031e021903530296029f03be), (1,
              0x1620209035002da034c0233031202e5), (3, 0x15a005f)], (239, 646, 159, 684)),
            Sum.inr (false, s45Deg2 629 121 805 204),
            Sum.inr (false, s45Deg2 435 1006 599 568),
            Sum.inl ([(0, 0x198001b0082022003870393010d01280088024d01ff0024020002db02770268), (0,
              0x309020a02c5029b0005034e01d4021302ab015f007b02770118005f038c0011), (0,
              0x2c1007c03bc020a00be002a00e002fb00cc0073038b0126007701150299011f), (0,
              0x281038602be014c033602d50331013800dc021b01d0028502dd002a03ac015c), (0,
              0x6e033d016301e903d00304005c01a4017401b4025403bc008903a6009d0133), (0,
              0x18012c024400e9022501a4032300530264018c02a7017b02c200a901670253)], (315, 500, 806,
              946))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hsub_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((-1 : ℤ), (1 : ℤ), (1 : ℤ),
      (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((0 : ℤ) * u 0 +
      (0 : ℤ) * u 1 + (0 : ℤ) * u 2 + (1 : ℤ) * u 3) % (2 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 61 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 61) ≠ 0 := by decide
      have h2 : (2 : ZMod 61) ≠ 0 := by decide
      have : Fact (Nat.Prime 61) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 61) ≠ 0) := ⟨h5⟩
      rcases hArith 61 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 61 hp h2
      rcases hComb.2.2.2.2.2.1 61 91891800 74 60 36 40 1 3 ((32, 28, 40, 26))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((60 : ℕ) : ℤ) * u 0 + ((36 : ℕ) : ℤ) * u 1 + ((40 : ℕ) : ℤ) * u 2 +
          ((1 : ℕ) : ℤ) * u 3) % (2 : ℤ)) =
          (((0 : ℤ) * u 0 + (0 : ℤ) * u 1 + (0 : ℤ) * u 2 + (1 : ℤ) * u 3) % (2 : ℤ)) := by
        rw [show (((60 : ℕ) : ℤ) * u 0 + ((36 : ℕ) : ℤ) * u 1 + ((40 : ℕ) : ℤ) * u 2 +
            ((1 : ℕ) : ℤ) * u 3) =
          ((0 : ℤ) * u 0 + (0 : ℤ) * u 1 + (0 : ℤ) * u 2 + (1 : ℤ) * u 3) +
            (2 : ℤ) * ((30 : ℤ) * u 0 + (18 : ℤ) * u 1 + (20 : ℤ) * u 2 + (0 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((91891800 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 61 49 91891800 2 74 60 36 40 1 ((32, 28, 40, 26)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 31)
        ([Sum.inr (false, s45Deg2 40 55 22 46),
            Sum.inl ([(0, 0x270031000b0027003b0013002d0018001d00370024001b0038002200260027), (1,
              0x300340032002500320027000c000e), (2, 0x10004001c001b), (3, 0x300032), (4, 47)], (18,
              42, 22, 34)),
            Sum.inr (false, s45Deg2 52 17 4 58),
            Sum.inr (false, s45Deg2 54 41 34 52),
            Sum.inl ([(0, 0x230001002b001d00100011001e000d0034001600260028001b00240028002e), (1,
              0x24002000140028003b001f00080026), (3, 0x10001b), (4, 29)], (33, 52, 24, 8)),
            Sum.inr (true, s45Deg1 43 8),
            Sum.inr (false, s45Deg2 38 36 12 23),
            Sum.inl ([(1, 0x2e002c0039000f0015000a001f0029), (3, 0xa0011)], (11, 18, 25, 45))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hsub_2 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)),
      [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)),
      [0]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (1 : ℤ) * u 1 + (1 : ℤ) * u 2 +
      (1 : ℤ) * u 3) % (2 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 13159 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 13159) ≠ 0 := by decide
      have h2 : (2 : ZMod 13159) ≠ 0 := by decide
      have : Fact (Nat.Prime 13159) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 13159) ≠ 0) := ⟨h5⟩
      rcases hArith 13159 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 13159 hp h2
      rcases hComb.2.2.2.2.2.1 13159 91891800 26 1 15 1 9 0 ((8955, 7428, 2414, 1366))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((15 : ℕ) : ℤ) * u 1 + ((1 : ℕ) : ℤ) * u 2 +
          ((9 : ℕ) : ℤ) * u 3) % (2 : ℤ)) =
          (((1 : ℤ) * u 0 + (1 : ℤ) * u 1 + (1 : ℤ) * u 2 + (1 : ℤ) * u 3) % (2 : ℤ)) := by
        rw [show (((1 : ℕ) : ℤ) * u 0 + ((15 : ℕ) : ℤ) * u 1 + ((1 : ℕ) : ℤ) * u 2 +
            ((9 : ℕ) : ℤ) * u 3) =
          ((1 : ℤ) * u 0 + (1 : ℤ) * u 1 + (1 : ℤ) * u 2 + (1 : ℤ) * u 3) +
            (2 : ℤ) * ((0 : ℤ) * u 0 + (7 : ℤ) * u 1 + (0 : ℤ) * u 2 + (4 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((91891800 : ℕ) : ℤ) • u := by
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
        exact hComb.2.2.2.2.2.2.1 13159 2632 91891800 2 26 1 15 1 9 ((8955, 7428, 2414,
            1366)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 13157 5)
          ([Sum.inr (false, s45Deg2 7321 1120 8362 9020),
            Sum.inl ([(0, 0x20c20fee29661f66211b292931b5121d2b9022cc29f51b832fc4323c245323a7), (1,
              0x162c24a824a228f311821278318d2f66)], (10304, 10216, 115, 11627))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 91891800 2 26 1 15 1 9 ((8955, 7428, 2414,
            1366)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by
                              rw [hv2]; decide)
                                  (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 13157 13154)
          ([Sum.inr (false, s45Deg2 10304 10216 13044 1532),
            Sum.inl ([(0, 0xb52ea108830455308b1ddf17c80a6128bb21a917cf075b20aa0dc032d32ee3), (1,
              0x23f629320aad195e30c702081a4108e8)], (7321, 1120, 4797, 4139))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 91891800 2 26 1 15 1 9 ((8955, 7428, 2414,
            1366)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 13158 5)
          ([Sum.inr (false, s45Deg2 8758 11160 1611 4544),
            Sum.inl ([(0, 0x316a2cd4070308f212771cbd09271916016b2a1d2ac72d8b1b1b21e3051a1192), (1,
              0x155415ad14d02d4604d322e2295f24cf)], (9538, 2688, 8064, 11406))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 91891800 2 26 1 15 1 9 ((8955, 7428, 2414,
            1366)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by
                              rw [hv2]; decide)
                                  (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 13158 13154)
          ([Sum.inr (false, s45Deg2 9538 2688 5095 1753),
            Sum.inl ([(0, 0x1d9e2d1c1bd42db721ce310933411f8130b33125266d302f27d0313c2a403220), (1,
              0xf192a861c3924f5037602f30dd52b31)], (8758, 11160, 11548, 8615))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 91891800 2 26 1 15 1 9 ((8955, 7428, 2414,
            1366)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 5)
          ([Sum.inr (false, s45Deg2 11486 1064 3948 4484),
            Sum.inl ([(0, 0x140a11ac24261c7321111c1c05451b6305c20bc208a2114b00be1bee22d22328), (1,
              0x2c9c261d12a90e1d016418eb3124043d)], (797, 11208, 8083, 3488))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 91891800 2 26 1 15 1 9 ((8955, 7428, 2414,
            1366)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 13154)
          ([Sum.inr (false, s45Deg2 797 11208 5076 9671),
            Sum.inl ([(0, 0x17b820261b832d4d33250a2718890f641b3402e403bd085725de07a905a51fe7), (1,
              0xf1d019b1a4011c412ce073f1bad28ca)], (11486, 1064, 9211, 8675))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 91891800 2 26 1 15 1 9 ((8955, 7428, 2414,
            1366)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 5)
          ([Sum.inr (false, s45Deg2 711 5715 7848 11962),
            Sum.inl ([(0, 0x253b124623eb171a2c770cd832ac101b32740521326820010aa90b672e0527c5), (1,
              0x106c097b2a2f0fae06a20ee40be31f05)], (8934, 9535, 8265, 10857))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 91891800 2 26 1 15 1 9 ((8955, 7428, 2414,
            1366)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 13154)
          ([Sum.inr (false, s45Deg2 8934 9535 4894 2302),
            Sum.inl ([(0, 0x76c2cfb054b32b4180331e517c5254d331d0758009014212a0406ef18851389), (1,
              0x1b060371140d03fc065e07ff11291219)], (711, 5715, 5311, 1197))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 91891800 2 26 1 15 1 9 ((8955, 7428, 2414,
            1366)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 13154)
          ([Sum.inr (false, s45Deg2 2173 12066 6041 8704),
            Sum.inl ([(0, 0x1a9819f51a3101672dab2f44332c0aab0122047c156e02c82931281a2ad101aa), (1,
              0x214428ba137011731a2c29b02ff90541)], (9055, 11893, 3236, 2539))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 91891800 2 26 1 15 1 9 ((8955, 7428, 2414,
            1366)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 5)
          ([Sum.inr (false, s45Deg2 9055 11893 9923 10620),
            Sum.inl ([(0, 0x14a164a1ee803c21dba0d4b0b551eee245a026a2e0d13b4175f08c316bb20d4), (1,
              0x7270d6b103c19b127e01a3612a20637)], (2173, 12066, 7118, 4455))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 91891800 2 26 1 15 1 9 ((8955, 7428, 2414,
            1366)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 3 25)
          ([Sum.inr (false, s45Deg2 10560 85 5626 3787),
            Sum.inl ([(0, 0x13d328b602f2115e0d1b145b19fc1a4724d80e0c11f81a372bc40c472abd2c75), (1,
              0xb8332731bc31aaa0696315615af1dd5)], (11754, 2225, 11636, 11162))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 91891800 2 26 1 15 1 9 ((8955, 7428, 2414,
            1366)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 275)
          ([Sum.inr (false, s45Deg2 9284 6381 12623 12496),
            Sum.inl ([(0, 0x21981653206412812048011e07ed2f4612d42ed5216109452bd422aa140d2a21), (1,
              0x2abb219a15d8249314051f831f390f08)], (9127, 1217, 4464, 12261))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  exact ⟨hsub_0, hsub_1, hsub_2⟩

end SingmastersConjecture
