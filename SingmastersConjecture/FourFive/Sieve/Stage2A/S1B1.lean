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
# Mordell–Weil Sieve Stage 2A S1B1 (Pillar 6)

Proves `sieve45_stage2a_s1_b1` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S1B1`). -/
theorem sieve45_stage2a_s1_b1 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (163800 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0, 9,
      15]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0, 2]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)),
      [0, 7]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0,
      10])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (16 : ℤ) * u 1 +
      (9 : ℤ) * u 2 + (3 : ℤ) * u 3) % (17 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0, 1])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (9 : ℤ) * u 2 +
      (7 : ℤ) * u 3) % (17 : ℤ)).toNat) = true) :=
  by
  have hsub_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)),
      [0, 9, 15]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0, 2]), (((0 : ℤ), (0 : ℤ), (0 : ℤ),
      (1 : ℤ)), [0, 7]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0,
      10])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (16 : ℤ) * u 1 +
      (9 : ℤ) * u 2 + (3 : ℤ) * u 3) % (17 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 137 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 137) ≠ 0 := by decide
      have h2 : (2 : ZMod 137) ≠ 0 := by decide
      have : Fact (Nat.Prime 137) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 137) ≠ 0) := ⟨h5⟩
      rcases hArith 137 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 137 hp h2
      rcases hComb.2.2.2.2.2.1 137 163800 221 1 67 213 88 0 ((87, 52, 105, 122))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((67 : ℕ) : ℤ) * u 1 + ((213 : ℕ) : ℤ) * u 2 +
          ((88 : ℕ) : ℤ) * u 3) % (17 : ℤ)) =
          (((1 : ℤ) * u 0 + (16 : ℤ) * u 1 + (9 : ℤ) * u 2 + (3 : ℤ) * u 3) % (17 : ℤ)) := by
        rw [show (((1 : ℕ) : ℤ) * u 0 + ((67 : ℕ) : ℤ) * u 1 + ((213 : ℕ) : ℤ) * u 2 +
            ((88 : ℕ) : ℤ) * u 3) =
          ((1 : ℤ) * u 0 + (16 : ℤ) * u 1 + (9 : ℤ) * u 2 + (3 : ℤ) * u 3) +
            (17 : ℤ) * ((0 : ℤ) * u 0 + (3 : ℤ) * u 1 + (12 : ℤ) * u 2 + (5 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((163800 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 137 55 163800 17 221 1 67 213 88 ((87, 52, 105,
            122)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by
                              rw [hv2]; decide)
                                  (by rw [hv3]; decide) hpt_ex [0, 9, 15] (s45Deg1 0 5)
          ([Sum.inr (false, s45Deg2 37 105 76 67),
            Sum.inl ([(0, 0xf007f00620005004e003a0064005b000d007f0084004d0038003a00450020), (0,
              0x40005e00400044005600180022006d00420002005800410031005c000c0085), (0,
              0x59004b0081008300780012000a00840088006b007900540001006300180078), (0,
              0x18000700790031007d004700840024000f005f0002001400620059001e007f), (0,
              0x7c0032006c0032004d008000760073002d007d000e005d0006006900520079), (2,
              0x32000d002c006f), (4, 7)], (77, 115, 97, 85)),
            Sum.inr (false, s45Deg2 67 104 83 97),
            Sum.inr (false, s45Deg2 117 94 18 107),
            Sum.inl ([(2, 0x4d00700075002c), (4, 61)], (126, 0, 29, 132)),
            Sum.inr (true, s45Deg1 45 113),
            Sum.inr (false, s45Deg2 41 95 11 121),
            Sum.inl ([(0, 0x4b008400110066000f0043002000130041001300620064006a000d00180057), (0,
              0x200068001e007a008400180032005e001a00440046006c0024005f004d004f), (1,
              0x8006f005500030087006e006b0079), (4, 105)], (37, 45, 120, 115)),
            Sum.inr (false, s45Deg2 47 30 19 61),
            Sum.inr (false, s45Deg2 121 78 71 124),
            Sum.inl ([(0, 0x470088007c00580039003c007200240086000f004e002a0021002300770075), (0,
              0x35007f003300580064000800290047000b0022000800310027002f00240028), (1,
              0x7700580064006a006800120047004f), (2, 0x38000f001e0033), (3, 0x72006d)], (10, 23, 4,
              132)),
            Sum.inr (true, s45Deg1 62 38),
            Sum.inr (false, s45Deg2 37 122 29 74),
            Sum.inl ([(0, 0x1000350074004d000b0061004a003400210027007c001d008000610024004a), (0,
              0x3f00360048004500040005005000830087000200120001006a006900330027), (3, 0x90084)],
              (81, 84, 64, 21))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 137 55 163800 17 221 1 67 213 88 ((87, 52, 105,
            122)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 2] (s45Deg1 0 132)
          ([Sum.inr (false, s45Deg2 81 84 73 116),
            Sum.inl ([(0, 0x2c000300440022001c00490003007f0066000f0064007a0036000b0028003f), (0,
              0x84004500460060003c005e007c00850014001c000b000c0028004e00770028), (3, 0x640020)],
              (37, 122, 108, 63)),
            Sum.inr (true, s45Deg1 62 99),
            Sum.inr (false, s45Deg2 10 23 133 5),
            Sum.inl ([(0, 0x660035003a007f000f005200420020007900650017004e007a002400070005), (0,
              0x12000a002d004400330088000e0004008000880033000a0038001e006d005c), (1,
              0x63000d0022005b004e002300850083), (2, 0x2d0033005b0007), (3, 0x430032), (4, 60)],
              (47, 30, 118, 76)),
            Sum.inr (false, s45Deg2 37 45 17 22),
            Sum.inr (false, s45Deg2 66 12 136 97),
            Sum.inl ([(0, 0x520077005f006800790063005e004d004100040066003c0066005300180038), (0,
              0x1c007a0021003c005c006700030052007c00320014002c0072005600640052), (1,
              0x3b0039005300390040004e00770011)], (41, 95, 126, 16)),
            Sum.inr (false, s45Deg1 45 24),
            Sum.inr (false, s45Deg2 126 0 108 5),
            Sum.inl ([(2, 0x5b0079000f000b), (3, 0x590063)], (67, 104, 54, 40)),
            Sum.inr (false, s45Deg2 77 115 40 52),
            Sum.inr (false, s45Deg2 21 95 98 24),
            Sum.inl ([(0, 0x6b008100750003004a007b004a006d002c007c004a00350042006700390012), (0,
              0x28001300050020004a006f0060007d006200200065005c0010001f000f0074), (0,
              0x5f0057004a0077007d005e003d00630018003800170028004b0013001d0069), (0,
              0x58007b0049001a0044004900610083004e007b006f007700010053000b0038), (0,
              0x190042005c00860018001600830024003600070066006b0007005200660020), (2,
              0x380065001f0010)], (37, 105, 61, 70))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 137 55 163800 17 221 1 67 213 88 ((87, 52, 105,
            122)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 7] (s45Deg1 1 5)
          ([Sum.inr (false, s45Deg2 134 28 116 10),
            Sum.inl ([(0, 0x19004e007a0070006400270007000b007100230052003a006200450025002d), (0,
              0x2f005e0030001e0014002e007c0012004a0014005c00120032006d00070070), (0,
              0x78006800130050000d00530007002400660020005600260054005400830060), (0,
              0x75004c0088002600110036004900530065008800340031007c0001007f0059), (0,
              0x73001e006400270074001f007b00480007003e0002007700380016006a0085), (0,
              0x390049003d004e002b007f0045006400360064001a0039004b001a0003005e), (0,
              0x420048005c005a00340045006e00380043007c00550042005e006c0020005d), (1,
              0x81000f003900100035006300490049), (2, 0x5c003d00040017)], (134, 103, 16, 40)),
            Sum.inr (true, s45Deg1 124 130),
            Sum.inr (false, s45Deg2 13 66 75 55),
            Sum.inl ([(0, 0x2e00470008007f006e002a0053005c0002004d00150087003500590073000e), (0,
              0x7f001a00610040003e001d0048000900470020000300780050004d00590058), (1,
              0x290043005e004e0051005000480030), (3, 0x4f001a)], (119, 97, 42, 89)),
            Sum.inr (false, s45Deg2 109 77 55 115),
            Sum.inr (false, s45Deg2 29 41 60 69),
            Sum.inl ([(0, 0x2d000800650072003b00490009005000280064005e0037006c001800290051), (0,
              0x80053006f003b004e007b002d006b0007002c000b00810002007e007c000b), (0,
              0x3f00210030007700690051002600560017004c005c00410061002e000c0082), (4, 1)], (94, 73,
              7, 102))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 137 55 163800 17 221 1 67 213 88 ((87, 52, 105,
            122)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 10] (s45Deg1 1 132)
          ([Sum.inr (false, s45Deg2 94 73 130 35),
            Sum.inl ([(0, 0x7d0014005e00630055006300230018004a000b0073000b0015005900450085), (0,
              0x540073000b0025000f001300070063006600200013001000740068001c0048), (0,
              0x17007c0071004b00060045007f005600700085007300210077007e000c0063), (3, 0x100078)],
              (109, 77, 82, 22)),
            Sum.inr (false, s45Deg2 119 97 95 48),
            Sum.inr (false, s45Deg2 87 84 20 1),
            Sum.inl ([(0, 0x1c000d00550032001f000d0005001d000200280065007b0083002a0018005c), (0,
              0x5c00830033000c0010005f00030087005a0031006800310052002600740057), (1,
              0x80055001800850068007a0019001f), (4, 133)], (13, 66, 62, 82)),
            Sum.inr (true, s45Deg1 124 7),
            Sum.inr (false, s45Deg2 134 103 121 97),
            Sum.inl ([(0, 0x74005c0026000a00250067003d00330019002e006b00580056005100580014), (0,
              0x5d0001007600520045000b0071008600390037002e003e0067006000080014), (0,
              0x2400320011004a00470072000a003a0061007500070036005d000e005a0006), (0,
              0x3f007e00510047004400420070006200010009002100200031004c0084007f), (0,
              0x2f0049004b0049006e005b004a001a0019002a0062007700600045006c004d), (0,
              0x4d00350030002300050042007d0053005100840058002100870051005b005c), (0,
              0x3c007000480051008000020024006d006b0059000300270016002e005b007c), (1,
              0x2a000c0055005f00110067003b000f), (2, 0x23003d0020001c)], (134, 28, 21, 127))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hsub_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0, 1])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (9 : ℤ) * u 2 +
      (7 : ℤ) * u 3) % (17 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 13159 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 13159) ≠ 0 := by decide
      have h2 : (2 : ZMod 13159) ≠ 0 := by decide
      have : Fact (Nat.Prime 13159) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 13159) ≠ 0) := ⟨h5⟩
      rcases hArith 13159 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 13159 hp h2
      rcases hComb.2.2.2.2.2.1 13159 163800 1326 1 665 859 1231 0 ((3554, 800, 11895, 2700))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((665 : ℕ) : ℤ) * u 1 + ((859 : ℕ) : ℤ) * u 2 +
          ((1231 : ℕ) : ℤ) * u 3) % (17 : ℤ)) =
          (((1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (9 : ℤ) * u 2 + (7 : ℤ) * u 3) % (17 : ℤ)) := by
        rw [show (((1 : ℕ) : ℤ) * u 0 + ((665 : ℕ) : ℤ) * u 1 + ((859 : ℕ) : ℤ) * u 2 +
            ((1231 : ℕ) : ℤ) * u 3) =
          ((1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (9 : ℤ) * u 2 + (7 : ℤ) * u 3) +
            (17 : ℤ) * ((0 : ℤ) * u 0 + (39 : ℤ) * u 1 + (50 : ℤ) * u 2 + (72 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((163800 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 163800 17 1326 1 665 859 1231 ((3554, 800, 11895,
            2700)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 13157 5)
          ([Sum.inr (false, s45Deg2 4673 13107 2260 6455),
            Sum.inl ([(0, 0x1a55068024ec23210e0020071e87009b1db609bf1e47218e0c5f286432cb17fb), (0,
              0xdcf29e52290136d1c24008529aa00d612382e1900da2086148a23cc1e4221e7), (0,
              0x1b3325892486196121ec06db28e7322d2c7616351de61d5c28552d622ce70b74), (0,
              0xc7b0eb602821fe40cb92d6815df197a0ab61d501e222e102d6831db290c2f72), (0,
              0x212b079502c71532082b3047217a285f0238332b2c73008a1fc51d4d15ca0327), (0,
              0xf4928801e901a42307423de32f223d703812bb0141a28c5278a24d12f5c308e), (0,
              0x185b1963265531bb24350dbf29b117d623ad0f9a2e981918219312d826fd12f1), (0,
              0x19442384127414ea1afa2a1d0b3010322bae057b1e50160f00d1105d30051e61), (0,
              0x20c11aba1da801c81ffa017026801304293a16ff2cf525c716e82d8426de060f), (0,
              0x170e2471107721570afa0b702fe91ea92b5507d70922073c196d072916cc25d5), (0,
              0x237923f20aa619242253058b1b2e2f042da624960c9f20b902d325ad1a600ac4), (0,
              0x14542610013d006011ed1bbb08912f93239111592a9c15ed2f372d3f0d8c0df1), (0,
              0xbfd088429ed32991321310c1ec11fd130e7309806e628ba12eb286c335f1920), (0,
              0xd6103fe1eb6075c2ce316fd24340129037909160c31133729990c0e280528e4), (0,
              0x2671a4f30c31b0e105e2979031f0c7815e01e57106c046402b006f625351cc8), (0,
              0x32812871145b0c8909700c372981279309bf2de52e1e2f622a3617b914f206a6)], (10976, 2836,
              11678, 5351)),
            Sum.inl ([(0, 0x32d828d904741de110f918f12cca2a071d370481313d32962d50324e08d01d1d), (0,
              0xcc50af90e4f0bd7017c19d1287a0bce1fd71a1a0c7f07e5085f12de003d20d9), (0,
              0x1980313f2c192032149920af086a15bc1a3e06640439262110a41c2e2b5f2c12), (0,
              0x1a06106a21bc223911d012e711b223c02eea10fa140b18f40bef1aaa076d2663), (0,
              0x26112e5602f323f106ad11ee2aab081610c1030828361b092e4924720fc72690), (0,
              0x117d22262f441bf91af524aa08112151085a310725bc22941f3a2aad157019ba), (0,
              0x30db29650577098a1ca9158224d8222e29a70173240602db1ee809a12d6e2bb5), (0,
              0x17c23c3069a1077068f0294019b00b7056d1c25234706ee12da16e51c722ea1), (0,
              0x18fd06cb307d1a6e2cc331c30d970477334b157a1aa20a762914240e0d703047), (0,
              0x2c3311651b2e2f502b5f2dec31c31f9801d62f59007025ed1df9047120a70004), (0,
              0x284131f6159b142d17da2dfb099429a700720d49082832b20b7d02b923740871), (0,
              0x2cfd0ad21a4b12b904942f182baf237f15d6195a218e0be223ad1ddc0f7e2123), (0,
              0x26440f870f370f4717711d8e04712ad2142e03c424a9289609e80cb831ef1c38), (0,
              0x32c2330120cb2285321725721e6e324c1a98201f03b8163014912e990dea2ac9), (0,
              0x2bb62d2b26f1064b1309081616e92aef17382f46007b2f8817fd2fb41e52299c), (0,
              0x12b32009123c15e12574110c1da7165702082ae5256c2c0628560c46316c1755)], (3518, 3678,
              1185, 8115)),
            Sum.inl ([(0, 0xcd01d5c1893304412e83229153b14b0256a14f91dfa013533631f642caa24ac), (0,
              0x28f01cd42b58157908410148200426ac278301cc27e105fc13b00d390852292d), (0,
              0x19a6202224e00db520cc1cb00981090b0fd51267111b0b5f2f20224a1b3e0642), (0,
              0xab231622ae22844069f1bc005382279324929e910a50ac919922dbe24790c71), (0,
              0x125928ab1712219407eb0d320eb513a21765162a032b249809b129471c2b14ad), (0,
              0x309d14c63331325a0c090e6700b31e502e5e25b10d5031172f5e08bd1e140af8), (0,
              0x144a14532aaa29bd1f5832a8035112b508fa24f11d81054306e80a432b4c0e17), (0,
              0x121101d0e242d1c2db3154e1710003631851296328013b51260200a215b2f09), (0,
              0x149c330806b02a4a08a30a241dbc24460cdd10182838050128c61ecf23990c03), (0,
              0x1886052c204800a219ca1ec50b521bdb0cf12f6700da1287308531cf07b32f0c), (0,
              0x1e711ef0274a3258241d17b416ea2eda145a07251783135d025e197a2ebc2fd0), (0,
              0x27222ef51bf4191928cc13b619182f9d1b8915b207881f3a03f9203410a20adb), (0,
              0x58b2ad01dbe06bc06d923540d48195a134e1b4f0478285016a4245319af0eec), (0,
              0x4ef27111c03268027181971316209302cca1ef91ea4096c2c8c0a002bf817f9), (0,
              0x60c230606d72bb610cf2090248e3082307a09b717d513e7252f07291b693334), (0,
              0x1d1b2c5e163317202fc816ad301d2ced15082d6a2e800f31268d112308a911cd)], (12660, 11775,
              6225, 5531)),
            Sum.inl ([(0, 0x24a200181c37328c06d302d004392b0803a22dec262d2a6114f6156e3139236d), (0,
              0x33412ae4265c0feb2d1e314315702e2a2080170d0993189615c22689059500bf), (0,
              0x6bb283f271c31d92c4929c409c713c52519183f144c32341fb818ae14130041), (0,
              0x2e880c69053107c72a81063d2507051f2ac21c800a69334f28da1dff241312c0), (0,
              0x1d90cab30b72c9b0cbe2d54191d2e9414ed1c8113010c3412141e5b31c830b4), (0,
              0x2998034c2e5c08861c270b1e036302ac05f901370ce3205c24aa0ce51a4c0b6b), (0,
              0x2a7a2e412ae92f8b286f0491074c09e40d902ee00315251a1f2d2f98211a0510), (0,
              0x201d11812e2c2c261fdd13412d100cce2d9c26df071a3164145d274b277b0310), (0,
              0x254106422852311016c505902f0c1dc708f10e842326048029480b9a20450255), (0,
              0x18290876183b262904a7256c109d216007de06cd22cc1a1511c924760fa60a0f), (0,
              0x22f5083b249405bf0b6c0f57221010021a4320870aca298629bf1178080731c9), (0,
              0xfee2c080d25322c03332ae72787231711bf0b151326179c08a625462716310b), (0,
              0x23d3174028e00d7b1b771d2f1ae212c21ef50cc5028d20692cd20529158207ca), (0,
              0x2d4b2bcc2b3130af09ec027827d9088309ed2ba50db4135a32e4178b17640eb9), (0,
              0x31631c6623a524e827c01dd9042807ed0530200e04d809e50103003d160c2ed6), (0,
              0x13691c562c2f16872c061792327d236f04bc021f11db16d4226300831f001feb)], (3072, 6978,
              1430, 9739)),
            Sum.inl ([(0, 0x2ac21ba42fe006c50d6801e00ab0140a0b8e0ddf2c60305c18821af604de0f09), (0,
              0x166e318d28f111cf0ac22ad8197d2c6f1818274909a8156112330eeb0e9b1ab7), (0,
              0x9bf1ce404b80f790671287513270c8e021024382cdd19f929a1048515491524), (0,
              0x11082f9a240f321c153a0165142f044d057b15f3069f23570e1d1bd4326e1b2e), (0,
              0xd88039d1d2e286a1425071a0e0a20cc29122f781d230a6c24582fcf0aa00c5d), (0,
              0x8972e8c33392f01019a21d50c2d0cb5008903c6075502ea2baa22d025b01c70), (0,
              0x180d2320089110f51b1e0cd83090332428c0276231ae29ca10910a811125093c), (0,
              0x2fa82a4006a42389255831d40f7531d511c8080e330a2221312422232550208e), (0,
              0x1f9117a708f102eb1198074809d721f31e340f3c2c5c14d61dd613001b50335c), (0,
              0x1b8414030dae1d912ad41974058726501bc313ee05780127211e28ef2aad14d2), (0,
              0x2a561739248c0e6e0187192e097826a90947063b19272024228f0b140e2324e0), (0,
              0xf050bf10bbf0df11ba41f5d02f50238132d121e03060f6b2a5216ff08581c6d), (0,
              0x276e053d0e9e10bc2ced09b129c2157a24742a4b201010092d5e1fa52585119b), (0,
              0x2965150332430f810466159a2f5722a01b580cf7215032cb115f08c812c71845), (0,
              0x1f6904f2040d1b2815f7187b1e40311514dc0509286e1dfc0eaa03592dfe2aa9), (0,
              0x31a916da13ae032121b2258a033918131d1f2e5f1c8c0a0d2fc7217507871695)], (9148, 10581,
              459, 26)),
            Sum.inl ([(0, 0x1cb22bf725200fb226581dbc1191253026980f2b16b31d582ba50ab00e2623b7), (0,
              0x205d30d21de32a7119c321f919e911c90a6f0e0507ec28642f1a03701c403102), (1,
              0x73f1dac13322a431c34039e220304d6), (2, 0x201a069300560660)], (8599, 5378, 7012,
              7479))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 163800 17 1326 1 665 859 1231 ((3554, 800, 11895,
            2700)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 13158 5)
          ([Sum.inr (false, s45Deg2 12726 3464 1902 2369),
            Sum.inl ([(0, 0x32bf12230a9c0736316e04db308b0b390d1201041dab25562a28298a1cbb2e14), (0,
              0x5d12c8416a802b608cf15061d4811670b4924e922d6000217ae196b315606ef), (0,
              0x44e26f718771ade055d27f50f5d2d5e035701fe2e4528c22f690e9b1f141eab), (0,
              0x1f606712f93277b129b0faf312608a42aa5154e1a1129361b0d2b3227782136), (0,
              0x95d1080220213ec1cde2cf3064e20042d75117805172ad0286e2b730e1e101e), (0,
              0x2024291824c5195f27092cda23d60ccb1d9410d50a9a16c91a031aea25761ca1), (0,
              0xcb10202112819bf2cb3305f3065238306450a072b230bc01d1e2f79170e10b6), (0,
              0x2af42b3b251423f02434107e117c089d118c2da11ff01a461e3c092932031c5e), (0,
              0x27bb043b136f2ff2063703de1e051a0d11991e2a063124561d3b2fe10c2a28e5), (0,
              0x888336110b8290f18ab11cb29e22b500bcf00591d3014652b4a06cf29230ffe), (0,
              0x255b0ed00f0c2b7c0b5f30a2091607d7078e2c872b151b6606822152154320b5), (0,
              0x2d76282c18030515207230bf29431209050925731ad33008033c2046244b0791), (0,
              0x1031150b0ae50fcc08120dd220330a440bbd2085053531a006e81060224e3020), (0,
              0x46a2abb17e80e7005fb1a3323e014e130450fbd08362a7104cd17ec06f9146c), (0,
              0x1b5731a40c5a31c330d8121503911cb11c9b324710661bc401bf16f82e811331), (0,
              0x308731d20c6e1dd31ebf24d82ca80347214421a40b0d00d21ffc224e060d14d2)], (5601, 9038,
              5078, 10889)),
            Sum.inl ([(0, 0x206d0fd523f314af210927c30b8a1060105106f21a2602c011d406122aa21f5e), (0,
              0x3c22f017680aad30012bc807eb22ef2d8c16a70fc732fe1660204524e51d2c), (0,
              0x1ad60956171d14a60bc00d7b28e1184c11850d2d10891df7140300e425c9320a), (0,
              0x23a8029e3107310c0ce8164c0b66225d1d8925a92ca113ff1fcc115801571644), (0,
              0x2b010fa2150315da2324141b0bba0c540cf22c1a08cd158b14be198915960585), (0,
              0x155c22ef11c10a2a02a003600b1116bd1f99059221e01b631f1b1af811952acb), (0,
              0x1d9a1c9732c21b962e14020011b20c1600d311c70f4a11330dbe04a8329c32b2), (0,
              0x227e19e7076609d62620211d2686062815e708112e91180419d104e81a5b053c), (0,
              0x2042049b1104282b1d02332202b5161f28bd25ed21481d050391161004841fc5), (0,
              0xf2b243b0a4a211132db1ae7258d29dd28b201ad19410b09153c0538045029a6), (0,
              0x24be19fc11a51f042e32321e207e18d0149f2e770b6730e7326c16432c470c2a), (0,
              0x138528af13e9064f09ab220b30082c1b32a0254c21bc0990255c0b6c298a2bdb), (0,
              0x32560f3e1a0329eb319c2e8d30c730402e5a2e0b21d722c707e00fec155630f7), (0,
              0x28342261210607f20ea322ea1cce0954066901042b522f64001a1bae1ca423c2), (0,
              0x67e26f3105120a50c592b01292a2d151a671f97313f0ffb26f921ec262f04b1), (0,
              0x299b00cc3047101415cf1dda233b288f2d532c432b441d0c30650fda11da1b6d)], (11892, 6984,
              266, 4168)),
            Sum.inl ([(0, 0x1bee2c9b314321bd29820d08001d257d05b3095c3293308d24d619aa2c111bf1), (0,
              0x8af132d2c4524d1004a23ca33142f18069a17ec2519253633491a3300af2011), (0,
              0x8e624ca1f491c0a1e6a2aab203a17000f4922ea2e910365079032a10e992e20), (0,
              0x4c018a40fa625051381236f07e30c78126202fc2fda131a16ca089b25821967), (0,
              0x1ec01b724292a9d025900af31772a4428881e8f22331d982b8801a41c322fce), (0,
              0x1c0c2ff816812fcb1651146a1e43086b26451126295900190ffb087616b32efd), (0,
              0x131711c90cad19432aca236013f3254b1edc32f51df61f0b26cd0fe71ecb2c4f), (0,
              0x25330505330310b6138d1c08124f123430b02cf523991d15278b123605bb26ed), (0,
              0x1190190284b0ecd31dc31c209a1121f0faf1a502e830b6b0fe124be149d11db), (0,
              0x64417cd0a3c035e1baf007021982d4d20de08aa10cb2f230b8f1e932fe41630), (0,
              0x2f042a6705d52deb2cbe034a259a0ed509b7003729502805118616e731581048), (0,
              0x223f07fd0970106b2cc3151524e40a97001d11f11fb1237606fb23302e1a0771), (0,
              0x28df2a452ef4042718fa09eb226910fa09f325721e131a291ff1105624a20728), (0,
              0x6131d30215e01f716b62e11189f12c5103a1afb04a30bad1c69187725581569), (0,
              0x4372ce924d120a40b5f2c9f0f1c07181d811f9011a726a509a617980c78291c), (0,
              0x32ce0d9807f6103313d91740135e019a071131c701601f411ce021ac1fff0e4c)], (6738, 6060,
              2403, 3323)),
            Sum.inl ([(0, 0x2a60c8e32200fc20ff82abe10750993111613de289825321f9a24d318943339), (0,
              0x19e110ba0d132fe0045231e303fb2c931d711b38020403b10cbb1c2106b90535), (0,
              0x2e7f01872c4f1ed5157d28e11c2018c82fe92d401a1f28b02b581cbd11ba2d31), (0,
              0x2c461d3b12b60c6027e32ba22adb0ff70e2c147633550b3105520211180b2bca), (0,
              0x2505115d16f80e06126106382f5027102d2010f324e106e81f2f0aea2e8c2e68), (0,
              0x1515030d2653281e03e813bd18da08c019bb0f7628971ee30842221c23582663), (0,
              0xb8d2da6080a0d462b1e2b9d17d6113c1dd50318179a16f507942c2e060e19d9), (0,
              0x196801eb21ce07990ae02ca72d72179d2853027d175b1d3c16e1233f052a04dd), (0,
              0x1bc20eb92da70272267a2495116a315f065724b80b2209a1311e11a503ae26a1), (0,
              0x7412a840f1d23f30b1a13be031f120d2aa81c2b2bb2228d1a9621951d0d2140), (0,
              0x31cd04ad168406c61d9f062c209b1ad1097904953353335a14dc28952bba287e), (2,
              0x1b9432470e481754)], (10336, 389, 7670, 1941)),
            Sum.inr (false, s45Deg2 12237 4062 7724 2253),
            Sum.inr (false, s45Deg2 7408 1877 508 2889),
            Sum.inl ([(0, 0x102b1b9e16f11d9f1df1006210ab2e3229dc23bc14740b511756001c04c705ce), (0,
              0x31820f2e26311f5d1c9a0d6a292c00890a3627ac2ea925411a6e045a25350c4d), (0,
              0xc5195b29db1aec0ea02b50117f1be814b10f1f042b26b3220523123155111e), (0,
              0x17241c0517fb0e8016971c79161a1f8d2ec41f81198e2033285f1bad17341459), (0,
              0x22960e161dba072f312a00d7247a2dcd1c5107fb1a06300411341e9f1a08290f), (0,
              0x27f10f930a9218529590e3b059203671b3f0a980c4f03861d5f323f19d82121), (0,
              0x83d2f39058b1cc6319528c82cdd2d1e0073192a249e0d120b4e046c2ec02fa0), (0,
              0x465272d182d29ac31602ab503cc1eb7210c060b2116122f015830f607b814e0), (0,
              0x161b093c2b1208dc2d58131921f817771ed82e5022611cf4336111d8293f0ecb), (0,
              0x1422064411fa037d318329de2ee02a252c882ede057a0fa801752f9f167f2141), (0,
              0x16c42bea2c11105c1e2a144c24cc05e021f80d090caf13d5054f14ed1700202a), (0,
              0x1d86203626d432ba05731a973159272e1de8085111a912bb11840b6f07133199), (0,
              0x12470c48210b331c1bea2ec918d802e71b131d9f066420d429a02279015f2f2b), (0,
              0x108c0e4d0d7805251f0506c6261b18d316080ad61f1c2d192d9202f22e6111ad), (0,
              0xc25032303dc09c5258920631ffd03022c1028772282021d289e318826a50df3), (0,
              0x7dd129300e70db20f2625c92732234500ac0b3003a81fd624740a480cdd1567)], (7611, 627,
              9449, 230)),
            Sum.inl ([(0, 0x105230372b92292c24c714f8185f14280ce0303b05a120b916af1853035e1f48), (0,
              0x1f23047a0e6f0d392e0100bd0f6601db301b01e411262951280e2ccc29900f62), (0,
              0xbd7260c178f1ff902fd194000ef0c491d7629fd30a71a0d26692f0514b930dc), (0,
              0x2d7b0f6c076f0d0630f1150e1d1c066f279a1fc71c2609fc07f420a72e2f11db), (0,
              0x125a20b21c0d1d7d309b0c4b0e9b03260e95007e22112bb705af2f4318381cff), (0,
              0xc9a0f7615fb2d811ed41337302e1e3103621fec1dfc20f2012a27cb32501887), (0,
              0x25ed1c94122c1d0a097b19d40bfd005113f20f9331712239117b1aad2bac29aa), (2,
              0xa4e2342161309ca), (3, 0xcd02d2d)], (1105, 6861, 2391, 4664))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 163800 17 1326 1 665 859 1231 ((3554, 800, 11895,
            2700)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by
                              rw [hv2]; decide)
                                  (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 13158 13154)
          ([Sum.inr (false, s45Deg2 1105 6861 10768 8495),
            Sum.inl ([(0, 0x16fc27c51e0e1b6e0d7e15691ecf2eb720a8174101a0010c100a115516a730b2), (0,
              0x1bfd25ef19e3273613120835068b11182a4d194c2dd92bef19ba307411c61448), (0,
              0x1d4a14a70a71213c284925f230fb25e51b990ee000ed193e0ac20718269917db), (0,
              0xc7718cf007e16232dc6225531b519902e0515ba194c0310144e2fef1dfa0754), (0,
              0x1300144c192803921a9c320d08462bf61fbd0ce112c6224001e312c31d7e20db), (0,
              0x8b803ab0b8c0fc90d78187420aa3097030f071d2f0d2ec104a0210b120f1d81), (0,
              0x24ae078b2a6c22c10c7f05f6016c22f118320c911ec932a31c1f1cc80e3c25c6), (0,
              0x1c6020aa10c40cca088d303d1c3117e9264126350df41c8304d80024200a19cc), (0,
              0x13bc251f186b2c241e12202926be2bc3158908cd175b0b8f2c1e2016035d02eb), (0,
              0x2eb12d0c172309e812070b152da616eb09ee14f22e0f1886098f296d320206c8), (0,
              0x2a012e5105c61eb331eb17b52c2d32d6277c290d31321fcb15fd1530286132d0), (0,
              0x1ec11be507812bda263e22091b5c108218560bc90e5a29e426b92d1b01b42593), (0,
              0xf792c8a060b25010f882760125f0388029a271e28372b0e0fe424d010ff2c64), (0,
              0x206002572d541ee12e201a0400a3151c136a0eab2a820af40d84145e10dd02e5), (0,
              0x1dcf27bd140b06160397222701521a6706462543147832363002318410d33227), (0,
              0x45004ed008d1c1d31e719e5316f01db18ab076b060b06cf068201e70f122b0e)], (10093, 2357,
              13074, 11610)),
            Sum.inl ([(0, 0x291d08af0140158b2a37205318e22a43057b0af716c527be0e231bd8188e1cfc), (0,
              0x2c6512a21e9931580e862485087f1d9c0109295c164d1316031309d006ca26b4), (0,
              0x58d04ee102a05921db721dd138e018204ae2b4f129a32fa0c3a25770aea3338), (0,
              0x258405d213441cf229351180077a0fd0053600440bb706720ce22e222e731bc1), (0,
              0x227d2ba7051601af0c1429b206711f0c193f0d1c31b82873315f29901c0e163f), (0,
              0x7f905b9002927dc035f01ed12081bb80a0909f031870c051bce10532d980b55), (0,
              0x1cec0caf2eb61273175424f2087b25c90987288d31f11f4316d333222ef60f26), (2,
              0x48308b52ae124ca), (3, 0x9531779), (4, 5026)], (12237, 4062, 5435, 10906)),
            Sum.inr (false, s45Deg2 10336 389 5489 11218),
            Sum.inr (false, s45Deg2 2957 8862 6959 4965),
            Sum.inl ([(0, 0x2859305a1b8c319d096f2f58205213132f522186000d29790214023a17940250), (0,
              0x7cb1f620eff28052b0d205f29c90f2e2f440aa1221625ac26f814831d411ac2), (0,
              0x166e2c54195b20f80d3e32f8205315d529cb24812b1426a428c82fe00bcd2d73), (0,
              0x31b14da1f411c5f14a52e0e25c6003a246b2589121331ba11012e172b330478), (0,
              0x29f5192225c70c841df418f80997137b1c6b2df3335e11f603bb25510c8c0263), (0,
              0x29c6057330a909f520ed1dfc0f9f26801d001b19304602dc2da4087832560289), (0,
              0x1ea805001bbf01cb19531ff403f60e52181f2aed1230066d26421eed16771bde), (0,
              0x172e30ab2fab12671097286602320cbe103b14b3086f2ad32a242100268426e7), (0,
              0x2ac6189e25d70241306519a70e1c17cf147b2ba43028334723ae0d8d143605ca), (0,
              0x13ee0f31034d07c52a8b0c9014712ac72ee01e2d1ba80c3d2e2113c130520145), (0,
              0xec31f330ec053827980ccb04622f941d9715f02abb23ff19281355260d290a), (0,
              0x2de51b4c22fe062228d600310bf90ed81e59083101802f9e27f300480a320d5f), (0,
              0x247328aa062516d71a600a0b21f90a6415e822f6052f0c121c1c07d111ac0877), (0,
              0x1799093008770f88208026bb315a32d71dae0df60e1f10f1108606c0068b06e0), (0,
              0x660193011db1e6529551e3008e306ac082507f0146b3142046b1e2d142b0623), (0,
              0x1c87107d053b229e29201fe22ff82a4708d614b321a11db61ab530b633530f31)], (6623, 3867,
              11676, 1410)),
            Sum.inl ([(0, 0x29b22ad72cf906db0591179110fe1bc3290e286814f02b6415f7124d185203a1), (0,
              0x26fb2c5229a8074f319727f916b323b82a0e0755193c20a933451a7516d71108), (0,
              0x2f1a2edb0e5f09d703fa1dc40fe30901298103ae17b206bb176a21c1160505b9), (0,
              0x11b52a452ad21e5728a61ce205aa1e552f291bb02c9a12b10a90273905cd0869), (0,
              0x2eb926e4149d22a8246c0b6a29942c5c2109091e2dab21af1a25245224921502), (0,
              0x229f1d2e203523ea2ae201eb1b8527b10c48330c0cd61fbe2cb3104b116d07ca), (0,
              0x2092304292c0598297e183b2e841fc82f0f10af25e50bac153c116209111e8b), (0,
              0x15af2d1014e42bb7156b2fc20a282a0923e7283c198b150b18302a9f058230e7), (0,
              0x32bb1abe2e43164023891ee71b9020c921bf1bec0e2109e7220c1c4633631888), (0,
              0x28ea2af315811a0b00de1814194b1a8130a8243415992ec808ba1d1e26d725cc), (0,
              0x26831cb81f542e6931140c722087273126e7102000ba0f8522231890168f26a0), (0,
              0x2c710ebc2a701313161801341f961e0e0be6172e232601581111139b13b224cc), (0,
              0x10e02f78021b2e6a1ffa127509d52fd6316d101a179314f021ee0c27286f2257), (0,
              0xac51bfd1f6c0041281d273b320a041c09190832258905c6228730532b8e19db), (0,
              0xf9527820d3f199229da0f001e1729e4283d1e8624fc12cd02dd008118d81a6b), (0,
              0x29922d2d14f009e621ea149b2be704591d9e09ae28b3050f24110f0717230ee2)], (11494, 6373,
              6094, 4490)),
            Sum.inl ([(0, 0x23082489008733041f8e0970021902d60e1a17601d5b28ff280920d01b8f1b85), (0,
              0x2d4c15e42f3f134e1e080c091d41311530f92730112b02a403f31cb821091d00), (0,
              0x148a05c520241ef21ad5110a1fee255315fc2d6a23532b740fcc2d8407002632), (0,
              0x15191ff3073a0886206511bb18c214dd11342d050b3e2c3601df28702e5412b5), (0,
              0x112d18f126940b6410071d391723018f2e1e30e02f381a21062e186f13f5175c), (0,
              0x21932d7c106b2ffd1ae20ce8157c0b20210b119c0ae723ba1f13076023042353), (0,
              0x1dd21070ef718aa216111a323d721932e302a9c209e1d1514cb2f140bfe0a21), (0,
              0x30c423ac0e7824b805ac171517aa23022bb40f0a32a42a661f1710c30c040d78), (0,
              0x21b52ef113e510171a5924480c3c02a8222a0b1329b020a018f5216a0c9330fd), (0,
              0xb74067013a028151173247f1fea12192f2c1b22226e0fc80ee924bb285b2b37), (0,
              0x11a52b5e043f0e9328492bd70c8f1fae2951015f08af13630a6c07f81ba7191b), (0,
              0x2e8a18aa114e01ce0c7012f408840c7430e1275f110631d231f511e825bc2640), (0,
              0x2cda0221032e023d1aa30f1d303a1af921531b5703c215b820a8103e2fef196b), (0,
              0x1d782d5e1e6730cb2b32276d01e70b3722c9072d13a421d829c8109b2ea824ea), (0,
              0x140b30772eb4098b18d7000d1e84241701a31e06138f2cc50ddc07bf0d920f24), (0,
              0x8e72ab507a7069632bc198e2ba427f009a71d212230190d19b52ede023313f4)], (3450, 7947,
              4994, 11090)),
            Sum.inl ([(0, 0x251527ab001816f02e1c1ab60d8531e91e9d11981800181e19252672320e06a9), (0,
              0xec3164931672e4d1e902ec6071624a20f6a0a6c336003390a9f249801e20696), (0,
              0x17fb24d70b0b1574282a2e4a00d111e01a3f27d019692c29112c2c8c049d0533), (0,
              0x5420979160c303c200508370e972d8d0b301d3f0de61aac32ac0ad5132627f1), (0,
              0x1eba2bd4130e28a81749147600b60236065527ed05ac03ba026b0d4d1c00331c), (0,
              0x14272d662b852f461ece219021b71a95330c074c04380c5a092c06b41f5b2201), (0,
              0x245a15d82a8902741fa522bc0da7197b314f214e066a252c20852b5a275712a0), (0,
              0x1975195d1ddf24e5111e16bc2b8b2ade0325200c0de806b3264020d828861f2e), (0,
              0xcf1141311cd08770b7c2e0222ba2ee129fa27ee0ad81879178110b630952e7c), (0,
              0x192a21190dc924fe27a52d6900c61d5407e131f516e90602122006ba24372b9a), (0,
              0x169217424c609bf00311f80298200162e8c08a802872e75200b258d2f7f278f), (3, 0x245c1a8a),
              (4, 1777)], (12726, 3464, 11257, 10790))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 163800 17 1326 1 665 859 1231 ((3554, 800, 11895,
            2700)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 1] (s45Deg1 0 5)
          ([Sum.inr (false, s45Deg2 3385 1745 2738 4397),
            Sum.inl ([(0, 0x1746280b11c22b46253a2a73119c19af22df0d5425dd0944017f1c9d1c332652), (0,
              0x32c403ac1fb704fa31a83205128932a11825125a1f0b03b11efd15a70e7c1e36), (0,
              0x99f14dc138403c314a0120c09ee0d2116f6037c30a91a241a7c2528215b269c), (0,
              0x2dee0baf2d3005281ce62e5b00fc26242b470b7b24651d362ca914f9068f19c2), (0,
              0x1f3b0e65278914b118040d6f3143090b30aa0628315d2d801ca705451ac02990), (0,
              0x1f7814860814191e0631260b09b9232e26df11ed18971eee082b127611271fe9), (0,
              0x238f2d48049a280d1c53231a14ec2427028f0f330d3130e2066413ff28ad192b), (0,
              0xd0a26cb2fae0a9c13ac11960f332aa2119507ed08870173171622750b5a1a88), (0,
              0x18d3321426f9277d26c306a20b13221707cd1e42085e137e2ee0080f2ebf198e), (0,
              0x305f054420f3046e2b020ba9017d0ea918bd18aa0fd50bef319a2d31054c1f05), (0,
              0xe37155920ac116d2dc12e6b186a1267014301a40b8f2f4430a71b9732fd20de), (0,
              0x2ea212611e3d28ce013c1c251b7a00e30e3d10522d16107a0a5d062621161fd4), (0,
              0x16de1f5a2d842c9621b0319d22811124016a06b8136904cc050403ba32050ea7), (0,
              0x1f5c15b71eb71b0c02ca00eb08380fca1f5d16af0cfd300e27de149a1a81074e), (0,
              0x1c816ad18f50b9d3070330a20b00a5d1cc90abf084231dd3142005922742870), (0,
              0x64f33592b213248300023dd095d214f0fe02271310f26041a080a46158313fd)], (8428, 8929,
              11489, 7584)),
            Sum.inl ([(0, 0x27420628194506af1a3d05e00171025000ca27b7286c1fe1187809df20bd0721), (0,
              0x18342c6c1fc42eba116b1ef7001205db10d430bc17382048078020b02cbf0cb4), (0,
              0x29918d703e413b407dd099b244915cd0e3232b202fe25b803b7261600591973), (0,
              0xea72d0803f0233303b82fb328b503e00ae72cd120bf33371fbd177d29da1254), (0,
              0x8f01c5e00370df5082f13ad2efa055f21be06d82a251730199403d5079512da), (0,
              0x3521075191e2dcf150f08850be92eb90fe632c62eeb14af313518a51aa12f55), (0,
              0xcd814db02861a310e64151210040cd82aab2cf71d3e31821c34143b15f52c05), (0,
              0x2d432512033906841b521a112abe07631e9c2230008b2ef520fe11cb0e15093a), (0,
              0x1d71b3c13b61d2b03c128851adc07d02b5410dc08bb203f312809f719600f52), (0,
              0x2db1303624ba0eb120b800b823880d7707f80d2f2e9a2b6909fa1dfe280b1902), (0,
              0xdb22af0052c0cc2196c1fd006ef23c8330f24cd2bef11c60eaf2cd9155a0741), (0,
              0x2668238f01ff320b163d133b23bd02352ecd300d329910ef2a5811dd2a5f0853), (0,
              0x69501f42ed016c528e221190c5022230c052eb40f1c2d3c044321d02be10789), (0,
              0x12620a572d961e8403da0b2f2872206715b31ea92f1819ac32d6326007451bb5), (0,
              0x2f6f1a002e8907c302560c6027062035019502d00ad9003607c126b91b760667), (0,
              0x3129201c218b0b84223a079117ce282f19a012e709870c6d30790e0225700018)], (2806, 3135,
              5644, 3540)),
            Sum.inl ([(0, 0x173222091a2911be07c021d00f6a2dbf260f08e31cfe191d17f72eb104040cb5), (0,
              0x1b6704571a9a2d3506bf063b2637323026060e162b4c2d000bac15c703a12c1b), (0,
              0x168328ff330a083d23a4181c29510eb000152e7a2a8e156a036f08ff2c012d82), (0,
              0x6b149a088405ca2a452d08120b3244277e2285201104ac1e512c5e1689244d), (4, 5237)],
              (12738, 11792, 5703, 1352)),
            Sum.inr (false, s45Deg2 1480 2335 6151 8309),
            Sum.inr (false, s45Deg2 9188 6355 6393 7976),
            Sum.inl ([(0, 0x324e0d5b11af16cc1f992dde09b80db70b14200f19b80e8120c02b9d1d132df2), (0,
              0x26091c03158a1ee111212d6e13762ea0124c0f91334627ad2fb81d5d188a2e9e), (0,
              0x133f306e20fc29df26f20e3e091907dc130124fc3248086d1fe325c831300e61), (0,
              0x123f124c1c1915c2052f181201e42310200c19260a61124a08892cdf020e249d), (0,
              0x153f07892f521730241029f8084a04cc025e301e0af51e9e0ff52d7308b01a94), (0,
              0x1fb2a660716034212df2f6330f02b7c09a22e6f0c0425922f7519712648043b), (0,
              0xf281f8001ef1bd0178a32f232e406fc065a1ff41bab30f3110b0404193a2ca3), (0,
              0x2196253603232eee1d1a15dd0f111b6914dc1430299f1a0c1a9b05211ae7089c), (0,
              0x29f82a9113ee16a206e42d2b183520d622a003bd036531b61e421024289e22b7), (0,
              0x1f5b202a1f43034c100133261de02efa0344151f2f271f0819f30281052b02f7), (0,
              0x1ccd2a1f1ef92d4301101a100a3f09df29421a2e012915cf20880e731854215d), (0,
              0x74f0c7f03f80d8e2fc9307422631ae91dab021b0bad0591320f1bc929f02d6d), (0,
              0x2e8a09441bbc1f242975118f278f1a7b27770b3e13a61d842589098516d410be), (0,
              0x686108d1bc30f22203d31472c67215818910176021503d5324a0d9c29af26f2), (0,
              0x322402cf2d202793196704af1b9210fd2fee255303841af506101c3a2c4c09ec), (0,
              0x23ee31f10bdd0e1526c5020902202cce2194220b07811d5a0f271e1c0359218b)], (1611, 6724,
              1807, 11426)),
            Sum.inl ([(0, 0x27fc15dd2be62a612aeb029021bb01e910ce3314301907470d4d008e1d1d1553), (0,
              0x212c0a8c1410280b0114217c0e4b0e2b32070e2b019c23f32fb415882ebf0f94), (0,
              0x2a8a2d781e8901b718eb126f0e913019212900b00bfa141b335901cf2880148f), (0,
              0x21900c0c0e990b71106f291f24dc1e90059d2c5c2ed72cd52adc1b1806ac26f3), (0,
              0x1bf91cf21f8b0f4e0430055d086522320f3013172da127d531fd2cd012c82cdf), (0,
              0x21c831e4273a0fd20ee80f39238108eb019f1c31283d2634314c0661191100a2), (0,
              0x2ff8063c12dc098104c702ea2cf5156501e20db52da80ab329632ec92dcc2be2), (0,
              0x2beb303013e423702f3513ed2adb25e3231031541f1f1be5160b08422f12227e), (0,
              0x1038260a1036142215d9239e109f2a6e2e8b1a902ae9038e019c05aa02d20015), (0,
              0xb30215d2a120aa500172627263b2a0f2119135831f2067a0ff71ecb2fb417ca), (0,
              0x1b490ad4176d0af51008153a1d8f0d4119e3333b03a70b82204d041a0a9b2411), (0,
              0x1c9b0d4b30fb223a0bdb23d432a21c2e2fd00a171a80031419dc0c922e020747), (1,
              0x18840e2914a51d362f810b9332980b2b), (4, 8985)], (12689, 5043, 7023, 10087)),
            Sum.inr (true, s45Deg1 2546 2632),
            Sum.inr (false, s45Deg2 12912 5387 12951 3210),
            Sum.inl ([(0, 0x150b19391fc91fca2baf261d31001c22287b11db045a19ea09540c5e23da1515), (0,
              0x148c0e3f1e402a27120904e2055d2dbc210e0f632999150a2da92d62318a0e51), (0,
              0x31e82492153b274c16b314760b0015482b4c06a313501cbb13732a9c15fd07a7), (0,
              0x131f199826552ffb0a370bac1b55021417102f4227481aec200809600ac30441), (0,
              0x1bbc300d3030275e29960f731646125120c81060168105661f661beb11c3089b), (0,
              0x13101b61132b17dd0cbd13bf0c55248e2bed009708430aed10b32bde2b3a252d), (0,
              0xc922e2519ca1af0102a1f8302cd0cd3038f17280fb62375017115a2050b1d4d), (0,
              0xa6f1869051c22c31447071c09541dd90fcb2e4a32c81ed52e862f1c1ddd27c2), (0,
              0x12d21ade1bcb065b104c165f05c82b6f18c12f081c8d02bb163d00da1832118c), (0,
              0x32f90c6322ab307f12c71f481a53125e218b157027241e6d01c002e524b42d35), (0,
              0xf62c4f1f5625e50847066f270e20820b370a7b32c21c701cad1379238f10d8), (0,
              0xc932dfb05ae20bd015932d02d3632b4287e12c62529073c290b2c070912226b), (0,
              0x26650a1323ac052a278f0496312310d901ea01a619a61b792c5f2411096c28fb), (1,
              0x2ec8187e130e2aa830f4199414142209), (4, 2952)], (3827, 9311, 10871, 9188)),
            Sum.inr (false, s45Deg2 5728 8835 231 7602),
            Sum.inr (false, s45Deg2 596 11314 768 8394),
            Sum.inl ([(0, 0x25e5312a0c910e772851270e2e990de82f80310d1c14063a041b0aa3298b19f3), (0,
              0xfe32b8221451368248522321c1b32e22ed313712c4a120030ad2c930ba226a3), (0,
              0x2cfa13550f9e08d40a5d1db230501f0c2ead2926101c1142070d06bb21e73338), (0,
              0x129b31bf312c0b8a04561e6d2c4216aa28f605891b042cf61c49049d20252208), (3, 0x2ae531b5),
              (4, 1758)], (2176, 1103, 9045, 7261))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  exact ⟨hsub_0, hsub_1⟩

end SingmastersConjecture
