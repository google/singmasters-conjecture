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
# Mordell–Weil Sieve Stage 2A S1B0 (Pillar 6)

Proves `sieve45_stage2a_s1_b0` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S1B0`). -/
theorem sieve45_stage2a_s1_b0 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (163800 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0, 8,
      11]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0]), (((81900 : ℤ), (81900 : ℤ), (0 : ℤ),
      (81901 : ℤ)), [7, 14])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (16 : ℤ) * u 1 + (9 : ℤ) * u 2 +
      (3 : ℤ) * u 3) % (17 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0, 4,
      10, 16]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0, 7,
      13])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (16 : ℤ) * u 1 +
      (9 : ℤ) * u 2 + (3 : ℤ) * u 3) % (17 : ℤ)).toNat) = true) :=
  by
  have hsub_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)),
      [0, 8, 11]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0]), (((81900 : ℤ), (81900 : ℤ),
      (0 : ℤ), (81901 : ℤ)), [7, 14])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (16 : ℤ) * u 1 + (9 : ℤ) * u 2 +
      (3 : ℤ) * u 3) % (17 : ℤ)).toNat) = true) := by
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
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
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
                                  (by rw [hv3]; decide) hpt_ex [0, 8, 11] (s45Deg1 3 25)
          ([Sum.inr (false, s45Deg2 110 78 120 43),
            Sum.inl ([(1, 0x840085002a0049006c002400510010), (4, 11)], (1, 56, 28, 30)),
            Sum.inr (true, s45Deg1 2 132),
            Sum.inr (false, s45Deg2 49 59 71 134),
            Sum.inl ([(0, 0xa0043008100600025005d0087003c005f00010074002900480068005a0010), (1,
              0x87005e002d001a003e00010032006c), (2, 0x2f006100550067), (4, 2)], (27, 50, 67, 2)),
            Sum.inr (true, s45Deg1 12 134),
            Sum.inr (false, s45Deg2 117 91 46 88),
            Sum.inl ([(0, 0x3a006f004e0022001d0024007f00190070006600110063003a006100790003), (0,
              0x1900340024007b006800010037005100820026005b002400180033006a002e), (1,
              0x5006600310081002e002f00300028), (2, 0x7a00580004007d), (4, 1)], (117, 64, 11, 57)),
            Sum.inr (false, s45Deg1 129 115),
            Sum.inr (false, s45Deg2 45 38 55 114),
            Sum.inl ([(0, 0x2c002a007500460001003c000b00740070000b001f0056004d0059006c0031), (2,
              0x32004600520005), (3, 0x3f0080)], (84, 113, 83, 67)),
            Sum.inr (true, s45Deg1 130 130),
            Sum.inr (false, s45Deg2 1 50 58 108),
            Sum.inl ([(1, 0x68007d003100440085004b0004001f), (4, 90)], (97, 126, 4, 27)),
            Sum.inr (false, s45Deg2 87 52 111 79),
            Sum.inr (false, s45Deg2 77 78 10 95),
            Sum.inr (false, s45Deg2 133 54 122 38),
            Sum.inl ([(0, 0x4004c003b003f005c0074003d0042003d007400130055004f005d0034004c), (0,
              0x4c006e0029000a0084007d0044006700750040007900150058006e00850069), (0,
              0x3e006f006d0070003a005e007700480075008200580002006c0035003d003d), (0,
              0x1500560013002700730039007a000a0015005b00490006001b0067005d004b), (0,
              0x3b00110044007800670030000d00230011004a007a0032002e003400400087), (1,
              0x5e002f001a004300300084003a0025), (2, 0x2d001c00800067), (3, 0xe0029)], (76, 110,
              119, 98))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 137 55 163800 17 221 1 67 213 88 ((87, 52, 105,
            122)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 1)
          ([Sum.inr (false, s45Deg2 112 19 135 27),
            Sum.inl ([(0, 0x4b0015004e00550066000c0071003300500058004600680021004d005d002c), (0,
              0x2e00710006001e008700630079004100430002003e00760046001f00290059), (2,
              0x39001a003c002c), (4, 103)], (67, 18, 26, 111)),
            Sum.inr (false, s45Deg1 48 62),
            Sum.inr (false, s45Deg2 31 34 5 21),
            Sum.inl ([(2, 0x36001200140074), (3, 0x55005a), (4, 59)], (57, 130, 30, 75)),
            Sum.inr (false, s45Deg2 67 41 120 96),
            Sum.inr (false, s45Deg2 117 99 136 108),
            Sum.inl ([(0, 0x1400460087004900390050003f006a00720087006e0029002b002a005d000f), (0,
              0xf006b004b001a004d00020063001a000a00320023003e0026004b006c0042), (0,
              0x51000d001e00330041000d00040013005400840025004e0071004a00570006), (0,
              0x2e007e007c002a005e0077005c00600052005d00390075006c00130055007f), (0,
              0xd0049007a004100150036002f004d00170065003b004f00760087000e0047), (0,
              0x6d00020052007c001d005c00660030007f000c00860027007f0004006a001f), (0,
              0x880078004700320006006500640068008100070030005f00260038005b0073), (0,
              0x5e0074002d007e0001008800430019002f007a003e00410064005800070034), (0,
              0x3a0063006b001e00210013000600200050007d000900300035008300180004), (1,
              0x2c000d006400720034001100180037), (3, 0x400002)], (6, 16, 71, 78)),
            Sum.inr (false, s45Deg2 16 102 35 15),
            Sum.inr (false, s45Deg2 26 26 29 8),
            Sum.inl ([(1, 0x66000b0056008300190025002d002b), (2, 0x5b0030004e0017), (3, 0x360037),
              (4, 84)], (12, 37, 134, 73))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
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
                                  (by rw [hv3]; decide) hpt_ex [7, 14] (s45Deg2 38 117 111 29)
          ([Sum.inl ([(0, 0x4e002b007f0045006400360064001a0039004b001a0003005e0073001e0064), (0,
            0x5a00340045006e00380043007c00550042005e006c0020005d00390049003d), (1,
            0x10003500630049004900420048005c), (2, 0x170081000f0039), (3, 0x3d0004), (4, 92)],
            (134, 103, 16, 40)),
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
              7, 102)),
            Sum.inr (true, s45Deg1 1 5),
            Sum.inr (false, s45Deg2 134 28 116 10),
            Sum.inl ([(0, 0x19004e007a0070006400270007000b007100230052003a006200450025002d), (0,
              0x2f005e0030001e0014002e007c0012004a0014005c00120032006d00070070), (0,
              0x78006800130050000d00530007002400660020005600260054005400830060), (0,
              0x75004c0088002600110036004900530065008800340031007c0001007f0059), (1,
              0x7003e0002007700380016006a0085), (2, 0x74001f007b0048)], (44, 129, 112, 93))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hsub_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0, 4, 10, 16]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0, 7,
      13])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (16 : ℤ) * u 1 +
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
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 135 5)
          ([Sum.inr (false, s45Deg2 13 111 88 37),
            Sum.inl ([(0, 0x300780054001600330022007d0027001d00210088006700300015005b0007), (0,
              0x800620073000d0020001300610080000e0021006e006a005e0046004c000b), (0,
              0x7a0075001500720052008800840031001a005900520022001c000f000b0028), (3, 0x62002d)],
              (106, 30, 24, 118)),
            Sum.inr (false, s45Deg2 116 20 59 83),
            Sum.inr (false, s45Deg2 58 88 85 26),
            Sum.inl ([(0, 0x730015007d00310001007f001b008600700061004b004a0056000a0070006d), (0,
              0x1f00250048002c00020079007e006800330082008300420047003200240053), (1,
              0x87005a0034001c002c0026003e0043), (3, 0x120020)], (17, 82, 18, 21)),
            Sum.inr (false, s45Deg2 7 123 83 97),
            Sum.inr (false, s45Deg2 132 74 130 133),
            Sum.inl ([(0, 0x30002400290063004c008800220016007b0009002d0046004a005200100071), (0,
              0x3e00060037007900410073004b00540081005d00120014002f00740007001c), (0,
              0x6c00550072001f00080066007700070055003c006e003d00750083001a0062), (0,
              0x29007d0065005100190054003b00880010003f0020002d004a006100160084), (0,
              0x6b002600170074001a0044006c005b00590004007100840074004c004c0023)], (120, 21, 77,
              35)),
            Sum.inr (false, s45Deg2 130 14 80 74),
            Sum.inr (false, s45Deg2 103 61 96 4),
            Sum.inl ([(0, 0x3a005f0058004f000e0045000e0082001500360016005f00620037000e0038), (0,
              0x7d004d003800160057005200010023002e00100083004d004d007b00290081), (1,
              0x47005a0044006f00240051000a006e), (4, 24)], (132, 38, 31, 75))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 137 55 163800 17 221 1 67 213 88 ((87, 52, 105,
            122)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 135 132)
          ([Sum.inr (false, s45Deg2 132 38 106 62),
            Sum.inl ([(0, 0x3d0034007b0001000b0011005a001f0003000b004d00430067005a000a003e), (0,
              0x100100007003e001e0018005c003f001d004500580062005b003b001f004b), (1,
              0x64005a0010005f0022005900230058), (3, 0x67003f)], (130, 14, 57, 63)),
            Sum.inr (false, s45Deg2 120 21 60 102),
            Sum.inr (false, s45Deg2 28 39 135 86),
            Sum.inl ([(0, 0x6a005f00640082002d000300230062003a002f0074008700280018007c0022), (0,
              0x2e0075001e0050004a005e0079007a0077003d0011002a003f001000650059), (0,
              0x1d00700029002e004b002c00170079007c00270079002b00820056000d0023), (0,
              0x550049007e0021005b0042001200490011002d006a00100081005800610029), (0,
              0x6c000a003d0018007e0050003a003b00090067002c007600190044000d0069)], (7, 123, 54, 40)),
            Sum.inr (false, s45Deg2 17 82 119 116),
            Sum.inr (false, s45Deg2 85 88 16 113),
            Sum.inl ([(0, 0x8500250081006b00770031004f002800210004003b00400068005000570004), (0,
              0x150084003d00790028007f003d00500085004d005c00740066006d00750023), (1,
              0xf004b005400850018001b0049007f), (3, 0x13001e)], (116, 20, 78, 54)),
            Sum.inr (false, s45Deg2 106 30 113 19),
            Sum.inr (false, s45Deg2 20 111 13 73),
            Sum.inl ([(0, 0x4e00780040001c006000060055005100330088006a001b0043007200510052), (0,
              0x240055003300590036006c00410064001f0013003b001b000e001900800047), (0,
              0x7500710053002600640052007c0011007c001e0066007b006a00510005004e), (4, 136)], (13,
              111, 49, 100))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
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
                                  (by rw [hv3]; decide) hpt_ex [0, 4, 10, 16] (s45Deg1 136 5)
          ([Sum.inr (false, s45Deg2 54 45 109 77),
            Sum.inl ([(1, 0x450002001a00300064005700430017), (3, 0x2e003d)], (50, 66, 42, 126)),
            Sum.inr (false, s45Deg2 60 44 71 117),
            Sum.inr (false, s45Deg2 8 3 97 15),
            Sum.inl ([(2, 0x58003000030055)], (2, 136, 61, 104)),
            Sum.inr (false, s45Deg2 12 45 73 77),
            Sum.inr (false, s45Deg2 26 25 1 133),
            Sum.inl ([(1, 0x1f004b005d004b004d00400042001f), (2, 0x2a007200840072), (4, 125)],
              (130, 132, 91, 26)),
            Sum.inr (false, s45Deg2 3 88 87 71),
            Sum.inr (false, s45Deg2 67 123 7 77),
            Sum.inl ([(3, 0x390036), (4, 37)], (119, 9, 130, 67)),
            Sum.inr (true, s45Deg1 92 76),
            Sum.inr (false, s45Deg2 100 8 20 24),
            Sum.inl ([(0, 0x4300010050005b00830083006d005d005000200086005900480033001c0002), (0,
              0x7000720061002600840076006b0069007f0018001300370066004200830033), (1,
              0x1a0030003100390060000700570058), (2, 0x510080004a0085)], (91, 45, 127, 15)),
            Sum.inr (true, s45Deg1 95 70),
            Sum.inr (false, s45Deg2 48 23 7 21),
            Sum.inl ([(0, 0x26003c0074000400050082003700220008001300290017004a006f00430054), (1,
              0x6800610047005f0024000d0075002b), (3, 0x540013)], (91, 80, 65, 116)),
            Sum.inr (true, s45Deg1 61 80),
            Sum.inr (false, s45Deg2 19 99 104 70),
            Sum.inl ([(0, 0x1001900750006000a0015001e000200540077007700150054002400110071), (0,
              0x6900870015005c0077005c0077002600040073005e0072006b0039002d007b), (2,
              0x1300210041007c), (3, 0x810027), (4, 13)], (49, 96, 36, 32)),
            Sum.inr (false, s45Deg2 59 64 55 26),
            Sum.inr (false, s45Deg2 34 66 46 103),
            Sum.inl ([(0, 0x830021004f004f004c000900050079000e0080002a004f004900320014005c), (0,
              0x7200460026006d00550019001800080084005a005c004c007c0053003b007b), (0,
              0x64001c001b002f0082007e001f0006002300640042003b007e0054001f0084), (0,
              0x2d007e0049002b000200670015005600690048008600400013007100780044), (3, 0x5e0056)],
              (62, 84, 97, 61))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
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
                                  (by rw [hv3]; decide) hpt_ex [0, 7, 13] (s45Deg1 136 132)
          ([Sum.inr (false, s45Deg2 62 84 40 76),
            Sum.inl ([(0, 0x2f006d000e007500670025002d00180026003c003700040079007100330086), (0,
              0x230008006d003a0048007f007f00540082006500750018000f006900400085), (0,
              0x39002d0027007d003e005b0040007400810035001e004e0066005e00680034), (0,
              0x4e0011001b0006005d007a003d006c0020007a00520050001700750040004c), (3, 0xd005c), (4,
              101)], (59, 64, 82, 111)),
            Sum.inr (false, s45Deg2 49 96 101 105),
            Sum.inr (false, s45Deg2 136 96 77 49),
            Sum.inl ([(0, 0x69003b0049003d0033007a0084002d005700380005006b0059006700260024), (0,
              0x6d00520062003f001700500039000d0040000f0011003e007500850074004f), (2,
              0x6b007c0056007e), (3, 0x5c006d)], (19, 99, 33, 67)),
            Sum.inr (true, s45Deg1 61 57),
            Sum.inr (false, s45Deg2 91 80 72 21),
            Sum.inl ([(0, 0xe00170026005a00570041007f0055007f003c00740042001a002e00670042), (1,
              0x3900120014000c0038005d0002003e), (3, 0x7d002e)], (48, 23, 130, 116)),
            Sum.inr (false, s45Deg1 95 67),
            Sum.inr (false, s45Deg2 91 45 10 122),
            Sum.inl ([(0, 0x7a0053006c0063005d007e0064001b002a00130055002f00240064000e001e), (0,
              0x29002b00200005002f00520061006e001a004d001a00030004004400160050), (1,
              0x3a0021003d00740019000b00500074), (2, 0x5d000f006f0051)], (100, 8, 117, 113)),
            Sum.inr (true, s45Deg1 92 61),
            Sum.inr (false, s45Deg2 119 9 7 70),
            Sum.inl ([(2, 0x380037002e0007)], (3, 88, 50, 66)),
            Sum.inr (false, s45Deg2 130 132 46 111),
            Sum.inr (false, s45Deg2 53 46 134 48),
            Sum.inl ([(1, 0x1a0080002f00740084002e0028005f), (2, 0x6005f001e0087), (4, 52)], (12,
              45, 64, 60)),
            Sum.inr (false, s45Deg2 2 136 76 33),
            Sum.inr (false, s45Deg2 88 61 3 1),
            Sum.inl ([(2, 0x37005a005a001f)], (60, 44, 66, 20)),
            Sum.inr (false, s45Deg2 50 66 95 11),
            Sum.inr (false, s45Deg2 135 40 62 31),
            Sum.inl ([(1, 0xc006d004a0003005600760012000f), (4, 52)], (54, 45, 28, 60))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  exact ⟨hsub_0, hsub_1⟩

end SingmastersConjecture
