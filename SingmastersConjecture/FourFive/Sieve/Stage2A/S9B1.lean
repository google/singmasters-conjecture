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
# Mordell–Weil Sieve Stage 2A S9B1 (Pillar 6)

Proves `sieve45_stage2a_s9_b1` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S9B1`). -/
theorem sieve45_stage2a_s9_b1 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (1416603988800 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0, 1, 3,
      10, 16])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 +
      (14 : ℤ) * u 1 + (3 : ℤ) * u 2 + (6 : ℤ) * u 3) % (19 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0, 2, 15,
      17])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (14 : ℤ) * u 1 +
      (3 : ℤ) * u 2 + (6 : ℤ) * u 3) % (19 : ℤ)).toNat) = true) :=
  by
  have hsub_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((0 : ℤ), (-1 : ℤ), (0 : ℤ),
      (0 : ℤ)), [0, 1, 3, 10, 16])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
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
                        (by
                            rw [hv2]; decide)
                                (by rw [hv3]; decide) hpt_ex [0, 1, 3, 10, 16] (s45Deg1 88 84)
        ([Sum.inr (false, s45Deg2 66 62 69 55),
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
              (25, 33, 81, 49)),
            Sum.inr (true, s45Deg1 1 5),
            Sum.inr (false, s45Deg2 31 76 8 1),
            Sum.inl ([(0, 0x3500140040002d004f004900260050004c003f00520053002f0050001f004e), (1,
              0x28002500140049000c003600400018), (2, 0x37001700190023), (3, 0x230029)], (53, 9, 46,
              58)),
            Sum.inr (true, s45Deg1 33 12),
            Sum.inr (false, s45Deg2 68 36 1 9),
            Sum.inl ([(4, 3)], (36, 55, 58, 47))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hsub_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)),
      [0, 2, 15, 17])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 +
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
                                (by rw [hv3]; decide) hpt_ex [0, 2, 15, 17] (s45Deg1 2 84)
        ([Sum.inr (false, s45Deg2 37 56 2 51),
            Sum.inl ([(0, 0x25000c000300550018000e004800040002001f003f0011002a001800290035), (0,
              0x1f001a004400400027002000200008004b0043004b001e001d003c0019000b), (3, 0x120041)],
              (2, 0, 0, 5)),
            Sum.inr (true, s45Deg1 81 6),
            Sum.inr (false, s45Deg2 65 49 50 58),
            Sum.inl ([(0, 0x39001a00340040003e00520034001700060024004b00330054002300060010), (0,
              0x4c005100260024001f000b005000540036002c005800090036004d00230034), (0,
              0x22002000120052002c003d000f002a002500450008003800220057001e0010), (0,
              0xf0026005200450034000c0047001e002f00450048002e0032003700390024), (0,
              0x3d000d0032005600560043000700010018003c00250042001c004b00180020), (0,
              0xd004d0054002e0042001d005300280047003d0032003b0017000f003b003c), (0,
              0x1d002d00090017004a00060013001200410017001d000f004d002d003d0007), (0,
              0x50024001a000700100058000b0056004c0024003a0012003200370051004d), (4, 36)], (17, 36,
              3, 80)),
            Sum.inr (true, s45Deg1 7 8),
            Sum.inr (false, s45Deg2 44 43 73 68),
            Sum.inl ([(0, 0x4a0011004b002c003c00440048001000330016002a0040001a0046000b001b), (0,
              0x330058003e001d0021000b000d0058005200100040002d003400040011001c), (0,
              0x3b002500020017001e000c000400390058001f003c000f000c003c0005003e), (0,
              0x40057001d0030000900330033004000350042002c003e0009000e0014001c), (0,
              0x2800310034002d004d00360009001b002d003a0052002b0058000f00400052), (0,
              0x4b002500330013004b00560021000f003a0024000e00100049000300170021), (0,
              0x8001800480023004d004a0031005700180007002a00120044005700410046), (0,
              0x1f002b00170045002100060034000c00360007002e002f003c003400530017), (0,
              0x56000400240043001b00320006003d00240019003d00370020003a003e0030), (1,
              0x240047003a000e001f000900020046), (2, 0x52003100230020)], (29, 49, 15, 46)),
            Sum.inr (false, s45Deg2 29 49 83 8),
            Sum.inr (false, s45Deg2 25 14 58 76),
            Sum.inl ([(0, 0xa0053003600230018001d00580036000f00030046003900360057000e003e), (4,
              81)], (74, 80, 7, 52)),
            Sum.inr (true, s45Deg1 19 7),
            Sum.inr (false, s45Deg2 43 10 77 37),
            Sum.inl ([(2, 0x2f003f00560011), (3, 0x570030)], (4, 77, 16, 52)),
            Sum.inr (false, s45Deg2 4 77 5 74),
            Sum.inr (false, s45Deg2 2 61 37 7),
            Sum.inl ([(0, 0x1f00240027003700230056000e000a002c0011002400480021003d002c000b), (0,
              0x41001e000a002a0045004a003d0039004b000c0039001c0024003100110022), (3, 0x210056)],
              (14, 48, 64, 73)),
            Sum.inr (false, s45Deg2 14 48 19 69),
            Sum.inr (false, s45Deg2 58 25 87 43),
            Sum.inl ([(0, 0x22005800050055003600340038003e00270040003a0010000c001700170012), (0,
              0x4f00450041000e00130031005600230035002a003900080046001200240036), (0,
              0x5200340017004f001200580037001c005700530050001a00160042002d0009), (0,
              0x44000b0024002c00060058001f004e0034003800330046003b004a00020003), (0,
              0x55000b002e0025005100550021001f0018000700330048003f003400100051), (0,
              0x90044004e000a00080058004f003f0044004c000a003e00350040001f0007), (0,
              0x47005700060027002b00150039004e0004002500050039003a000300340022), (0,
              0x1e0003001f00450052001b002e002b004e00250029002300080004001d0007), (4, 74)], (88, 47,
              4, 69)),
            Sum.inr (false, s45Deg2 88 47 52 0),
            Sum.inr (false, s45Deg2 22 37 33 58),
            Sum.inl ([(0, 0x11003a00070056004d00260031002900550004004d00320048001a00410055), (0,
              0x3b0033001c00360053001f000d0048000500520020001f001d001c00050027), (0,
              0xa001f001600290031000b00320052001a0053004d002200470011002d004c), (0,
              0x30001300570044000e00160050001000440004001200160035004700020043), (0,
              0x30021003a0015001c00100035000c0052002b004e0010003b00170050000a), (0,
              0x2e00390015000b003200490056002400250053002e00040013003a001d0018), (0,
              0x5800430052004a003a004b001b00490036003d003e0047001a00310031001b), (0,
              0x350011003000210047004e0046004e002800440037001c004c0032004d0049), (0,
              0x1e003f000f00310008005500060008002d003f0015000f0032000500050031), (1,
              0x3f0012004e0008004d001300380023), (3, 0xe0026), (4, 43)], (33, 45, 1, 27)),
            Sum.inr (false, s45Deg1 66 57),
            Sum.inr (false, s45Deg2 9 15 39 57),
            Sum.inl ([(0, 0x2c0003005200440007004a0014004900070001002e001c004e0048001f0012), (3,
              0x52004d)], (76, 64, 59, 43)),
            Sum.inr (false, s45Deg2 76 64 27 28),
            Sum.inr (false, s45Deg2 84 1 4 6),
            Sum.inl ([(2, 0x120010004e000c), (4, 59)], (43, 84, 69, 34))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  exact ⟨hsub_0, hsub_1⟩

end SingmastersConjecture
