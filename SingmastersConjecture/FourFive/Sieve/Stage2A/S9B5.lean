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
# Mordell–Weil Sieve Stage 2A S9B5 (Pillar 6)

Proves `sieve45_stage2a_s9_b5` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S9B5`). -/
theorem sieve45_stage2a_s9_b5 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (1416603988800 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0, 5, 8,
      9, 12, 17])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 +
      (14 : ℤ) * u 1 + (3 : ℤ) * u 2 + (6 : ℤ) * u 3) % (19 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0,
      17])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (14 : ℤ) * u 1 +
      (3 : ℤ) * u 2 + (6 : ℤ) * u 3) % (19 : ℤ)).toNat) = true) :=
  by
  have hsub_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((0 : ℤ), (0 : ℤ), (-1 : ℤ),
      (0 : ℤ)), [0, 5, 8, 9, 12, 17])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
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
                                (by rw [hv3]; decide) hpt_ex [0, 5, 8, 9, 12, 17] (s45Deg1 0 84)
        ([Sum.inr (false, s45Deg2 57 17 88 86),
            Sum.inl ([(0, 0x1000510028003100040027003a002c00230044002b0030004500100042001e)], (61,
              63, 38, 6)),
            Sum.inr (false, s45Deg2 61 63 18 63),
            Sum.inr (false, s45Deg2 20 29 49 15),
            Sum.inl ([(0, 0x2a00130040001a001600190009004d0020002f003b00490029003d0007004c), (0,
              0x4b00470002000f004700310040005700480041000a002d0004000e00410041), (0,
              0x310019004600010015002a002f003a0020001100550032003c0002001a002f), (3, 0x35003f)],
              (49, 51, 38, 16)),
            Sum.inr (false, s45Deg1 22 86),
            Sum.inr (false, s45Deg2 55 6 30 17),
            Sum.inl ([(3, 0x46001c)], (74, 54, 34, 2)),
            Sum.inr (true, s45Deg1 68 50),
            Sum.inr (false, s45Deg2 11 80 9 61),
            Sum.inl ([(1, 0x470055001300520057003b00050013), (2, 0x11003100340007)], (80, 74, 54,
              44)),
            Sum.inr (true, s45Deg1 48 36),
            Sum.inr (false, s45Deg2 47 17 43 18),
            Sum.inl ([(0, 0x44001200440020002600090058000500030037004a00430056003e00270003), (0,
              0x28003e004100240049002b003d004f000d0004002e00150046001b00390031), (0,
              0x380046003f0007004b003400440032005100330030000a005500170046002b), (0,
              0x60001004d00020012002900340020004600520032003a00470056000d0032), (0,
              0x2000370004000b00370005003d000e000f002800130031002c0024002e001b), (0,
              0x40002100490053002600370010001600260034001d001c00140029002d0035), (0,
              0x45004e002e001f004d002700160026000e0021000a002300230015002e000e), (1,
              0x1d00540012005200320056001b0035), (2, 0x33004200060047)], (26, 26, 54, 33)),
            Sum.inr (true, s45Deg1 28 41),
            Sum.inr (false, s45Deg2 8 19 56 50),
            Sum.inl ([(0, 0x4000160015001e0035004600430022004300060014003e001f000300340043), (0,
              0x13000200410031002200530011002c0028000a0001002b00290023004d0057), (3, 0x270031)],
              (39, 20, 19, 70)),
            Sum.inr (false, s45Deg2 39 20 75 49),
            Sum.inr (false, s45Deg2 7 48 3 53),
            Sum.inl ([(3, 0x34001f)], (51, 69, 27, 43)),
            Sum.inr (false, s45Deg1 54 42),
            Sum.inr (false, s45Deg2 10 60 21 41),
            Sum.inl ([(0, 0x380004002100170040000a002300340018000e004100250002000b00340007), (3,
              0x57001e), (4, 72)], (33, 55, 28, 66)),
            Sum.inr (true, s45Deg1 3 25),
            Sum.inr (false, s45Deg2 8 51 2 68),
            Sum.inl ([(0, 0x550027001f0011001e001a002f0056001a0035004200070047001000150041), (1,
              0x200140005003600450043003e0042), (3, 0x2d0039)], (31, 61, 70, 20)),
            Sum.inr (false, s45Deg2 31 61 84 14),
            Sum.inr (false, s45Deg2 76 75 64 59),
            Sum.inl ([(0, 0x230052004200340029000600200005000d0009004400070025003b0034004c), (0,
              0x53003500520034004b004e00370014002b005500320029003c0020002f001d), (1,
              0x24004f00420047001a000700080019), (2, 0x10046004a0039), (3, 0x290001), (4, 42)], (6,
              0, 51, 84)),
            Sum.inr (false, s45Deg2 6 0 66 84),
            Sum.inr (false, s45Deg2 58 16 76 17),
            Sum.inl ([(1, 0x2000200019004c0040004c002f003a), (2, 0x230040001a0006), (3, 0x7001b),
              (4, 71)], (2, 44, 84, 71)),
            Sum.inr (true, s45Deg1 34 52),
            Sum.inr (false, s45Deg2 72 78 12 75),
            Sum.inl ([(0, 0x40004005600270057003c00030044002c001c003100040031002b00270016), (0,
              0x44002d0027001800360044004500440035001f002c0022000f003500230050), (0,
              0x390013000f002a0032001000030014000e0023003a004c0035001800400001), (3, 0x2d000b), (4,
              15)], (73, 46, 11, 22)),
            Sum.inr (false, s45Deg2 73 46 46 53),
            Sum.inr (false, s45Deg2 30 49 13 55),
            Sum.inl ([(3, 0x2a0006)], (27, 37, 59, 43)),
            Sum.inr (false, s45Deg2 27 37 53 6),
            Sum.inr (false, s45Deg2 40 80 0 28),
            Sum.inl ([(1, 0x320013002d002e003400280047001f), (2, 0x1c004b0016003d)], (47, 68, 74,
              44)),
            Sum.inr (false, s45Deg2 47 68 46 53),
            Sum.inr (false, s45Deg2 34 2 80 76),
            Sum.inl ([(0, 0x4d003a00580040000f003800020017003700280047002c00050027002c0045), (0,
              0x3200140035003100330043002b00290052004a004e002f004e00360012003e), (0,
              0x1d0042001a0031000b0043004700220048004300350021001b00310033002c), (0,
              0x46000e0049004f000a000a005500270001004f0057002d001100150010000b), (0,
              0x15003c0045000c0027000b000d0003003700170026001d004d005700150026), (0,
              0x23001c0017003800510054001c00450057002c00020037001e003500450057), (0,
              0x1f0043000b00410004000800200034002a002e001f00560045004c002b003c), (1,
              0x80029002c0043002e00540023000f), (2, 0x4300010009004d)], (67, 10, 47, 60)),
            Sum.inr (false, s45Deg2 67 10 13 33),
            Sum.inr (false, s45Deg2 41 68 63 35),
            Sum.inl ([(0, 0x50004100320053005700400057002b0012001a0052002500100024003f0034), (0,
              0x50018000b000800400050001e001600370044004000530014004b00250050), (4, 47)], (0, 87,
              27, 13)),
            Sum.inr (true, s45Deg1 56 66),
            Sum.inr (false, s45Deg2 55 40 72 68),
            Sum.inl ([(3, 0x1a0008), (4, 33)], (41, 32, 40, 18)),
            Sum.inr (false, s45Deg2 41 32 86 26),
            Sum.inr (false, s45Deg2 31 13 32 65),
            Sum.inl ([(0, 0x3d0052004a004b003f005400190022004c003b002a0052002b001500080053), (3,
              0x430057), (4, 8)], (3, 71, 67, 2)),
            Sum.inr (false, s45Deg2 3 71 77 61),
            Sum.inr (false, s45Deg2 18 7 36 14),
            Sum.inl ([(0, 0x50005005800230020004a00060007000a004600170002003c002b00280036), (1,
              0x40001b004a00080033001a000f003d), (4, 32)], (31, 81, 19, 78)),
            Sum.inr (true, s45Deg1 64 50),
            Sum.inr (false, s45Deg2 8 65 76 82),
            Sum.inl ([(0, 0x2f00440057004200420028001600380020004c001f0019002e0021004f0012), (0,
              0x25000d0038002e0022003c004b001300550003002400270048001c00080003), (1,
              0x3800400039004e004e0037004f0012), (2, 0x17000f0034001f), (3, 0x52003f), (4, 47)],
              (10, 16, 76, 68))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hsub_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((-1 : ℤ), (0 : ℤ), (0 : ℤ),
      (0 : ℤ)), [0, 17])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 +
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
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 17] (s45Deg1 87 84)
        ([Sum.inr (false, s45Deg2 57 2 39 64),
            Sum.inl ([(0, 0x44003c0018004c004900070032002b0047001b000a003d0046002a00390007), (0,
              0x2f002a00390001000c001800240022004e0002000300370054002800520010), (0,
              0x13004b000200560014001b00300035003a000d000a0001002b001800570049), (0,
              0xa001e002b00520007002b0002001e0012001f0013000f004d001a001e002d), (1,
              0x500030028004f001e004d003b003c), (2, 0x110043004c001b), (3, 0x280040)], (0, 53, 6,
              81)),
            Sum.inr (false, s45Deg2 0 53 58 36),
            Sum.inr (false, s45Deg2 88 80 69 80),
            Sum.inl ([(2, 0x400055000c004a), (3, 0xa000a)], (82, 11, 5, 75)),
            Sum.inr (false, s45Deg2 82 11 80 79),
            Sum.inr (false, s45Deg2 36 80 48 82),
            Sum.inl ([(0, 0x5500310041003200100019003a0038003b0055000400380045004c002c0044), (0,
              0x5100060050000800280049002a005100130027002d0041005700180009003d)], (81, 5, 1, 51)),
            Sum.inr (false, s45Deg2 81 5 50 77),
            Sum.inr (false, s45Deg2 81 65 2 11),
            Sum.inl ([(3, 0x100040), (4, 82)], (40, 26, 11, 22)),
            Sum.inr (false, s45Deg2 40 26 65 78),
            Sum.inr (false, s45Deg2 19 3 61 20),
            Sum.inl ([(0, 0x1c003f0057002000300009004100390015002a0024001b0058004200420034), (0,
              0x2b004b002600500026004c0013005200420025003500150024002300100036), (0,
              0xc003d000c00510040000500030010002700080006003d003a0030000c004a), (0,
              0x1800050027002300050054005200580023000100580012000a0048002b004e), (0,
              0x1c0044004b00270015001b001d0054002a003a000f00080037001f0057004d), (0,
              0x3c0049004a0007000a0024000f0052000400290034000f0057000e0021000b), (0,
              0x200038005600010037004400280045001800030035000b003d002500320031), (0,
              0x320015000e00060019002d002a005400560046002600030011003700010001), (0,
              0x39002c00580039004a0045000100400019003a001600320058003800260051), (0,
              0x520041004a0018001c0014002b003000210016002900130042002400180055), (0,
              0x1600480055002c0057001d0013004500180049003400060041003f002c0014), (0,
              0x5500560016002e0015000f000a003a002b00480016001a00260030002a0058), (0,
              0x1b00450047002f00140014004500530048000f00520036004d005100190022), (3, 0xe0034)],
              (83, 17, 87, 33)),
            Sum.inr (false, s45Deg2 83 17 3 62),
            Sum.inr (false, s45Deg2 49 5 20 35),
            Sum.inl ([(1, 0x3e000300080010003600220036001e), (3, 0x45003b), (4, 65)], (8, 12, 32,
              59)),
            Sum.inr (false, s45Deg2 8 12 10 15),
            Sum.inr (false, s45Deg2 10 52 38 87),
            Sum.inl ([(0, 0x27002500580057005200080053001e0048003a0001004f0052004c00380035), (0,
              0x4900450022002000240022003000030016002e004d004500460032001b0018), (0,
              0x10003c0051003c0033004400260051000e004900020042003a0041004d002b), (0,
              0x3f003d002e001f004e001e00440050003d000e0050003b000d003400020016), (1,
              0x2e0042000a000f0051000800530038), (2, 0x1100370028003c), (4, 56)], (65, 48, 59, 3)),
            Sum.inr (false, s45Deg1 6 28),
            Sum.inr (false, s45Deg2 12 78 83 13),
            Sum.inl ([(2, 0x3e00170051001c), (3, 0xf0006)], (46, 17, 21, 69)),
            Sum.inr (false, s45Deg1 13 51),
            Sum.inr (false, s45Deg2 81 10 66 67),
            Sum.inl ([(0, 0x410054000a001b002100050020002d0015000a003d001c0053004900250011), (0,
              0x3d001000080035004400080038002f000f0041003f00240055002d00460022)], (75, 22, 77, 84)),
            Sum.inr (true, s45Deg1 14 65),
            Sum.inr (false, s45Deg2 11 50 63 22),
            Sum.inl ([(3, 0x10046), (4, 33)], (82, 4, 8, 74)),
            Sum.inr (false, s45Deg1 55 4),
            Sum.inr (false, s45Deg2 85 3 15 69),
            Sum.inl ([(0, 0x3f000a00430046004f00550046005100030052003f0018002800480042002e), (0,
              0x20001a002f00520054003c004800200040005700150044000a003a000e0048), (0,
              0x39005300170021004e00520046004c0033003800070006000b003a00500004), (0,
              0x56004a00550029003a00110006002300400007001c002c0042000900180018), (0,
              0x32001700410049003b0042001700040046001a00520009003e004d00570001), (0,
              0x2e001c0006004700480037003800450037002600490043000400140025000e), (0,
              0x36001f003f0047005000530054001300460036002f0053002b0010000b0004), (0,
              0x20003a00290018005600410002002b00270046003b00530053004100350035), (0,
              0x1300440058002600040019001f000a0036004d003e003a0021000c00560040), (0,
              0x4c001c004c0052002b003f0047002d00120047004a0029004c004000390022), (0,
              0x4f002d000d0002001a0050001d002e0042004e00530028004d001400090038), (0,
              0x270003000b0036005200570022002200090025004900100026002300030025), (0,
              0xd000a0058001f003900090051001c003e003c00250053002c003c003c001f), (3, 0x500036)], (9,
              11, 35, 25)),
            Sum.inr (false, s45Deg1 12 9),
            Sum.inr (false, s45Deg2 44 38 48 68),
            Sum.inl ([(1, 0x4b000d0047005800120042001e000e), (3, 0x3d0046), (4, 76)], (8, 0, 57,
              5))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  exact ⟨hsub_0, hsub_1⟩

end SingmastersConjecture
