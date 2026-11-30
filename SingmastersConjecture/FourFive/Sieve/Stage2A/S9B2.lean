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
# Mordell–Weil Sieve Stage 2A S9B2 (Pillar 6)

Proves `sieve45_stage2a_s9_b2` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S9B2`). -/
theorem sieve45_stage2a_s9_b2 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (1416603988800 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0, 7, 13,
      16, 17])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 +
      (14 : ℤ) * u 1 + (3 : ℤ) * u 2 + (6 : ℤ) * u 3) % (19 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0, 2,
      8])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (14 : ℤ) * u 1 +
      (3 : ℤ) * u 2 + (6 : ℤ) * u 3) % (19 : ℤ)).toNat) = true) :=
  by
  have hsub_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)),
      [0, 7, 13, 16, 17])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 +
      (14 : ℤ) * u 1 + (3 : ℤ) * u 2 + (6 : ℤ) * u 3) % (19 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 89 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 89) ≠ 0 := by decide
      have h2 : (2 : ZMod 89) ≠ 0 := by decide
      have : Fact (Nat.Prime 89) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 89) ≠ 0) := ⟨h5⟩
      rcases hArith 89 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 89 hp h2
      rcases hComb.2.2.2.2.2.1 89 1416603988800 703 1 584 3 481 0 ((12, 36, 6, 80))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((584 : ℕ) : ℤ) * u 1 + ((3 : ℕ) : ℤ) * u 2 +
          ((481 : ℕ) : ℤ) * u 3) % (19 : ℤ)) =
          (((1 : ℤ) * u 0 + (14 : ℤ) * u 1 + (3 : ℤ) * u 2 + (6 : ℤ) * u 3) % (19 : ℤ)) := by
        rw [show (((1 : ℕ) : ℤ) * u 0 + ((584 : ℕ) : ℤ) * u 1 + ((3 : ℕ) : ℤ) * u 2 +
            ((481 : ℕ) : ℤ) * u 3) =
          ((1 : ℤ) * u 0 + (14 : ℤ) * u 1 + (3 : ℤ) * u 2 + (6 : ℤ) * u 3) +
            (19 : ℤ) * ((0 : ℤ) * u 0 + (30 : ℤ) * u 1 + (0 : ℤ) * u 2 + (25 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((1416603988800 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 89 18 1416603988800 19 703 1 584 3 481 ((12, 36, 6,
          80)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by
                            rw [hv2]; decide)
                                (by rw [hv3]; decide) hpt_ex [0, 7, 13, 16, 17] (s45Deg1 1 5)
        ([Sum.inr (false, s45Deg2 31 76 8 1),
            Sum.inl ([(0, 0x3500140040002d004f004900260050004c003f00520053002f0050001f004e), (1,
              0x28002500140049000c003600400018), (2, 0x37001700190023), (3, 0x230029)], (53, 9, 46,
              58)),
            Sum.inr (true, s45Deg1 33 12),
            Sum.inr (false, s45Deg2 68 36 1 9),
            Sum.inl ([(4, 3)], (36, 55, 58, 47)),
            Sum.inr (true, s45Deg1 88 84),
            Sum.inr (false, s45Deg2 66 62 69 55),
            Sum.inl ([(0, 0x44000100370052004f004a000e00050052000a002c00450047001c00350023), (3,
              0xe0039), (4, 15)], (72, 40, 39, 12)),
            Sum.inr (false, s45Deg2 72 40 82 2),
            Sum.inr (false, s45Deg2 9 84 82 30),
            Sum.inl ([(0, 0x14001b00110040002b00320058002b00260052004b0033000600390007003c), (0,
              0x15004a000300560051002700230020001e0031004d0004000b0011003c0002), (0,
              0x4d004b0033000a0041000f0048001c001e000200140042000d004300300051), (0,
              0x1a000e004900100054000b004e004c00410013003100190011005000340008), (0,
              0x9000100460008005800340037000e0017004000070053004000340013003d), (0,
              0x1a00280050002100450004002c001700070001001600070047000d004a0019), (0,
              0x460040000700470055001700500013004c002500210014004d0017002d003c), (0,
              0x6000f004100500014002e00330033002e000f0058001300500007002b0002), (3, 0x310001)],
              (74, 52, 19, 70)),
            Sum.inr (false, s45Deg2 74 52 52 0),
            Sum.inr (false, s45Deg2 7 30 52 49),
            Sum.inl ([(1, 0x2200270004000b0032004b004e001c)], (86, 35, 65, 79)),
            Sum.inr (false, s45Deg2 86 35 71 25),
            Sum.inr (false, s45Deg2 26 81 25 33),
            Sum.inr (false, s45Deg1 43 28),
            Sum.inr (false, s45Deg2 32 51 68 20),
            Sum.inl ([(0, 0x42000e004200460014000d0036002f001c00050054004f005500280055001f), (1,
              0xb000b0035002000370020003e0054), (2, 0x2a001d000c0010), (4, 45)], (33, 73, 34, 71)),
            Sum.inr (false, s45Deg2 33 73 17 57),
            Sum.inr (false, s45Deg2 20 23 25 76),
            Sum.inl ([(1, 0x14000c002e004f000b00470044004a), (2, 0x2f004d00010036)], (83, 82, 56,
              61)),
            Sum.inr (false, s45Deg1 46 44),
            Sum.inr (false, s45Deg2 83 36 44 9),
            Sum.inl ([(0, 0x450019002400130026002f00430034001d0048004e000c0024004400540054), (0,
              0x50055002d000a00120006000500010051003a005700210009003000100045), (0,
              0xb002700340046001b004700140007003e003000460027004e001a002d003f), (1,
              0x28001300270042002a00140026000b), (2, 0x54003a00040036), (4, 53)], (20, 84, 55, 19)),
            Sum.inr (false, s45Deg2 20 84 66 84),
            Sum.inr (false, s45Deg2 51 5 57 67),
            Sum.inl ([(0, 0x52001f00510047002e000700400039003d0002002c000b0032002d0018001a), (1,
              0x3d002f001800360002001d00150012), (3, 0x380006)], (71, 34, 69, 14)),
            Sum.inr (false, s45Deg2 71 34 72 31),
            Sum.inr (false, s45Deg2 9 1 58 69),
            Sum.inl ([(1, 0x4d00370029000500140006004a0043), (2, 0x2b001e0051002e), (3, 0x110031)],
              (5, 83, 7, 87)),
            Sum.inr (false, s45Deg2 5 83 58 36),
            Sum.inr (false, s45Deg2 41 41 23 24),
            Sum.inl ([(0, 0x260031002d00380053000b0004004a0049001b003000120036002000510022), (1,
              0x1a0039001800450026004c00320004), (2, 0x1d002400350001), (3, 0x2b0054)], (62, 69, 6,
              81)),
            Sum.inr (false, s45Deg2 62 69 22 87),
            Sum.inr (false, s45Deg2 11 6 29 63),
            Sum.inl ([(4, 25)], (7, 6, 79, 74)),
            Sum.inr (false, s45Deg2 7 6 8 3),
            Sum.inr (false, s45Deg2 1 8 64 24),
            Sum.inl ([(0, 0x58003c0047001d001b00280021003500220022000f004e001c000e0010001b), (3,
              0x4f0049)], (12, 51, 6, 2)),
            Sum.inr (false, s45Deg1 23 19),
            Sum.inr (false, s45Deg2 64 46 29 26),
            Sum.inl ([(0, 0x41003600120021001400310030000f00250028000200350033000300350053), (0,
              0x16000400250036002d0057005000370011002e004c004e003c001600270015), (0,
              0x230006000f00180011004a004100440048004a001900430058003c004f0018), (0,
              0x3e001d000c00420048002b001d004000300037002b00100051003800050043), (0,
              0x9003e0052001d002300250040003900340025002800380017004400080054), (0,
              0x430027001d0007002e00020006001c002f0001001b00390041002b00270057), (0,
              0x53001e0004002d0034000d003a000f00090030005200480011003c001c0042), (0,
              0x300021000300290039003a00560050001400050054003b000f000600160045), (3, 0x50001)],
              (54, 19, 35, 28)),
            Sum.inr (true, s45Deg1 21 24),
            Sum.inr (false, s45Deg2 4 26 43 48),
            Sum.inl ([(1, 0x51003f001d0024001200200005002e)], (85, 45, 43, 87)),
            Sum.inr (true, s45Deg1 9 41),
            Sum.inr (false, s45Deg2 15 52 7 19),
            Sum.inl ([(4, 18)], (52, 9, 16, 52)),
            Sum.inr (false, s45Deg2 52 9 36 82),
            Sum.inr (false, s45Deg2 12 62 27 39),
            Sum.inl ([(0, 0x46001d004a0045003c00460046001d00240003001a0014004f0041003d0029), (1,
              0xf00450054005000150035003a0015), (2, 0x1300390029003c)], (41, 15, 44, 31)),
            Sum.inr (false, s45Deg1 62 43),
            Sum.inr (false, s45Deg2 16 50 47 61),
            Sum.inl ([(1, 0x2e003c001f00140028003500570056), (2, 0x57001e004a0052), (4, 6)], (49,
              80, 77, 62)),
            Sum.inr (false, s45Deg2 49 80 0 44),
            Sum.inr (false, s45Deg2 16 16 68 51),
            Sum.inl ([(0, 0x11002d0017004e0044003e002d00300007004f000900470058003800460046), (0,
              0x3f0033003f004c002b00520035004100180040003a003a000d003e00010056), (0,
              0x220032001e004d004f00310006001e0031002c0037002e0027001500480012), (1,
              0x1d003400500057001f003000520020), (2, 0x2a00410058003d)], (65, 62, 58, 82)),
            Sum.inr (true, s45Deg1 75 50),
            Sum.inr (false, s45Deg2 74 18 63 55),
            Sum.inl ([(0, 0x4f001b00110004001b000e0058000200480013001400420046003700270050), (1,
              0x6002b002e001f002c002a00180016), (3, 0x25000a)], (33, 85, 14, 69)),
            Sum.inr (false, s45Deg1 24 68),
            Sum.inr (false, s45Deg2 21 44 85 80),
            Sum.inl ([(1, 0x4d003a003a003a002000170033002d), (2, 0x28000a003d0047), (3, 0x9004b)],
              (25, 33, 81, 49))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hsub_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((-1 : ℤ), (-1 : ℤ), (-1 : ℤ),
      (-1 : ℤ)), [0, 2, 8])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (14 : ℤ) * u 1 + (3 : ℤ) * u 2 +
      (6 : ℤ) * u 3) % (19 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 89 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 89) ≠ 0 := by decide
      have h2 : (2 : ZMod 89) ≠ 0 := by decide
      have : Fact (Nat.Prime 89) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 89) ≠ 0) := ⟨h5⟩
      rcases hArith 89 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 89 hp h2
      rcases hComb.2.2.2.2.2.1 89 1416603988800 703 1 584 3 481 0 ((12, 36, 6, 80))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((584 : ℕ) : ℤ) * u 1 + ((3 : ℕ) : ℤ) * u 2 +
          ((481 : ℕ) : ℤ) * u 3) % (19 : ℤ)) =
          (((1 : ℤ) * u 0 + (14 : ℤ) * u 1 + (3 : ℤ) * u 2 + (6 : ℤ) * u 3) % (19 : ℤ)) := by
        rw [show (((1 : ℕ) : ℤ) * u 0 + ((584 : ℕ) : ℤ) * u 1 + ((3 : ℕ) : ℤ) * u 2 +
            ((481 : ℕ) : ℤ) * u 3) =
          ((1 : ℤ) * u 0 + (14 : ℤ) * u 1 + (3 : ℤ) * u 2 + (6 : ℤ) * u 3) +
            (19 : ℤ) * ((0 : ℤ) * u 0 + (30 : ℤ) * u 1 + (0 : ℤ) * u 2 + (25 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((1416603988800 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 89 18 1416603988800 19 703 1 584 3 481 ((12, 36, 6,
          80)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 2, 8] (s45Deg1 2 5)
        ([Sum.inr (false, s45Deg2 43 84 20 55),
            Sum.inl ([(2, 0x100320005003c), (3, 0x390053)], (76, 64, 62, 61)),
            Sum.inr (false, s45Deg2 76 64 30 46),
            Sum.inr (false, s45Deg2 81 39 65 81),
            Sum.inl ([(0, 0x1a00350058005600530008000e00550048003c0038002f005600070040004b), (4,
              49)], (9, 15, 50, 32)),
            Sum.inr (true, s45Deg1 66 32),
            Sum.inr (false, s45Deg2 33 45 88 62),
            Sum.inl ([(0, 0xb0045001f0033001e0036002e0034004d002d00570048001b003300290006), (0,
              0x2a001c000600140005005400110024000b004a001400260019002000210008), (0,
              0x1b001f001c000b00020057005600320023004100090011002f0001000f0002), (0,
              0x1600190045002c002e00130022002400340011004a0053001f0055003c0021), (0,
              0x290011003c0029004200300036003e0026002c003d00030025003100210039), (0,
              0x3d00050008003b0021004f0045004b0034004e0002002e002e004b002a0008), (0,
              0x3700180043001f001400580051003100120004001100190005003200500040), (0,
              0x3d004c003d001d003600330058000500350035003d0030000f005200020051), (0,
              0x18000c0041003300140019004700410034000f002d001800540022003a0013), (1,
              0x220058002100320001003d0024001a), (2, 0x2b00010007000d)], (88, 47, 37, 0)),
            Sum.inr (false, s45Deg2 88 47 85 20),
            Sum.inr (false, s45Deg2 62 85 22 73),
            Sum.inl ([(0, 0x42002500430010003b000c0034000200300018004a000c0012004c00170046), (0,
              0x47001b004b002600190044001d0055003200390009003d000b001800400047), (0,
              0x2e000d0002000a004c0048001f0047003e0054001600100031000b00280037), (0,
              0x400010001e00250024003c0038004d0013003000040016001f004200160032), (0,
              0x1c00020013000d001d00460006003600580013005500410002003700190024), (0,
              0x28000b002b00400025002f001c0027004d004500020022000a0030000f0042), (0,
              0x360054000900250010003200220009003e004b002f001e004100070047000a), (0,
              0x2f00060053004b002d001a000b000100460018001e000f0040000500400048), (4, 30)], (14, 48,
              70, 20)),
            Sum.inr (false, s45Deg2 14 48 25 16),
            Sum.inr (false, s45Deg2 31 69 11 68),
            Sum.inl ([(0, 0x90037004f002e0027004b000c002c002b0025002400310031000d0042001c), (0,
              0x55001c004d000a004f00150055000a00290021003f00440027004800250005), (3, 0x560027)],
              (4, 77, 84, 15)),
            Sum.inr (false, s45Deg2 4 77 73 37),
            Sum.inr (false, s45Deg2 80 59 43 66),
            Sum.inl ([(2, 0x18003a00280056), (4, 21)], (43, 10, 12, 52)),
            Sum.inr (false, s45Deg1 19 82),
            Sum.inr (false, s45Deg2 74 80 82 37),
            Sum.inl ([(0, 0x4b000b001f005700250056004a0013004e001d0052003f0036001c002a002c), (3,
              0xc0026)], (29, 49, 6, 81)),
            Sum.inr (false, s45Deg2 29 49 74 43),
            Sum.inr (false, s45Deg2 84 35 32 82),
            Sum.inl ([(0, 0x1b0002000a00100042000f00020054001f003d0013000500350040000f0012), (0,
              0x4100110038002e000d0007003e004c004e0014001c00100028004b002b0004), (0,
              0x52000f003100210010002e0038001d00250035004b0018004a00300036003d), (0,
              0x41001d001a002500170023002e005100450050000a002e001700020050001b), (0,
              0x2e0019004c00090044004b000c00180057005500420009004a003a00170018), (0,
              0x11002b00360040000400380027004c005100300052001a000200360014001d), (0,
              0x3c004b0058001e001e0006003500300012000d0057002b0022002d0033003e), (0,
              0x42001300340057001f00230037001a0003000d0025001e002c005500320038), (0,
              0x460016003d0022000d0030003500570033001000580016000c0019004a000b), (1,
              0x1d0002002f0010001a005700050012), (3, 0x2001e), (4, 60)], (44, 43, 16, 21)),
            Sum.inr (false, s45Deg1 7 81),
            Sum.inr (false, s45Deg2 17 36 86 9),
            Sum.inl ([(0, 0x16004700390014003a00240033000e002c003900020041001b002400140009), (0,
              0x380010004d0025003b0052002e0048003f001c003e004b000a002c00250030), (0,
              0x2600250038002300430018000900540038003b003d002e0037003d001e0007), (0,
              0xe0006000e00070046003c0007002000060016002900380057003b0053004c), (0,
              0x100220016000c001200150028003f002a003d003f004700290013003c0008), (0,
              0x46004e004f004d0016000a00230014004a00420039002b0035004e00470031), (0,
              0x1300560023004700490057004c001100440020003b003100260001003a0020), (0,
              0x2b003e000900260030000a0038003d00460053001a002c001a000d00510036), (4, 25)], (65, 49,
              39, 31)),
            Sum.inr (true, s45Deg1 81 83),
            Sum.inr (false, s45Deg2 2 0 0 84),
            Sum.inl ([(0, 0x1a0036003600070051004b00570032002d00390001000a001b003e00560015), (0,
              0x2900310031002600230010002d0011000600180040000c002e000d004e0057), (3, 0x450052)],
              (37, 56, 87, 38))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  exact ⟨hsub_0, hsub_1⟩

end SingmastersConjecture
