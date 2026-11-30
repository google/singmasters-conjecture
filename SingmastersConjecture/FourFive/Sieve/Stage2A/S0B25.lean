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
# Mordell–Weil Sieve Stage 2A S0B25 (Pillar 6)

Proves `sieve45_stage2a_s0_b25` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S0B25`). -/
theorem sieve45_stage2a_s0_b25 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (12600 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0, 2,
      7])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (6 : ℤ) * u 1 +
      (8 : ℤ) * u 2 + (3 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((7561 : ℤ), (7560 : ℤ), (10080 : ℤ), (0 : ℤ)),
      [5, 7])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 +
      (6 : ℤ) * u 1 + (8 : ℤ) * u 2 + (3 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) :=
  by
  have hsub_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((-1 : ℤ), (1 : ℤ), (1 : ℤ),
      (-1 : ℤ)), [0, 2, 7])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (6 : ℤ) * u 1 + (8 : ℤ) * u 2 +
      (3 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 97 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 97) ≠ 0 := by decide
      have h2 : (2 : ZMod 97) ≠ 0 := by decide
      have : Fact (Nat.Prime 97) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 97) ≠ 0) := ⟨h5⟩
      rcases hArith 97 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 97 hp h2
      rcases hComb.2.2.2.2.2.1 97 12600 611 1 110 307 575 0 ((55, 37, 68, 18))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((110 : ℕ) : ℤ) * u 1 + ((307 : ℕ) : ℤ) * u 2 +
          ((575 : ℕ) : ℤ) * u 3) % (13 : ℤ)) =
          (((1 : ℤ) * u 0 + (6 : ℤ) * u 1 + (8 : ℤ) * u 2 + (3 : ℤ) * u 3) % (13 : ℤ)) := by
        rw [show (((1 : ℕ) : ℤ) * u 0 + ((110 : ℕ) : ℤ) * u 1 + ((307 : ℕ) : ℤ) * u 2 +
            ((575 : ℕ) : ℤ) * u 3) =
          ((1 : ℤ) * u 0 + (6 : ℤ) * u 1 + (8 : ℤ) * u 2 + (3 : ℤ) * u 3) +
            (13 : ℤ) * ((0 : ℤ) * u 0 + (8 : ℤ) * u 1 + (23 : ℤ) * u 2 + (44 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((12600 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 97 39 12600 13 611 1 110 307 575 ((55, 37, 68, 18)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 2, 7] (s45Deg1 7 81)
        ([Sum.inr (false, s45Deg2 35 26 21 94),
            Sum.inr (true, s45Deg1 67 70),
            Sum.inr (false, s45Deg2 27 35 80 48),
            Sum.inl ([(0, 0x5e003e0024003d005b00340041002d0007001700470044002c0010000e0017), (1,
              0xb00200010000d00200004002d0054), (4, 66)], (79, 17, 90, 12)),
            Sum.inr (false, s45Deg2 71 25 35 67),
            Sum.inr (false, s45Deg2 64 92 6 2),
            Sum.inl ([(0, 0x440022000a0058002a004c004d000200440015005b00010038003800580033), (0,
              0x4e000e0035000e002000280041004b000200330039001a004a004f0031005a), (0,
              0x340022005500420036005c0029005a001a00510058003300500027004a005a), (0,
              0x2c005e00440052001e00290028002b00040008002e0046004b004900440060), (0,
              0x3f003c0023002f0049002a00140051000f0006001d0039004e00400006000b), (0,
              0x4c0034003a002c001b005b003e000f0046003300110048003e003b00050039), (0,
              0x6004d0014001c004d005d003700150014004f0010003e003d0044004b0050), (0,
              0x3f004800470001003b004d002c0008003300360035002c001c005b0012004d), (0,
              0x400051004e004e001f0048004700250050001500190009005700460001004f), (0,
              0x490012001f0056002b00380003002f003d0041001b00550013001a003f0002), (1,
              0x32005a0030003b0031001500480001), (3, 0x420009), (4, 96)], (75, 8, 60, 49)),
            Sum.inr (false, s45Deg1 47 14),
            Sum.inr (false, s45Deg2 15 35 26 74),
            Sum.inl ([(0, 0x420001003b00490042005a00330034000a00370029004b0060004600260018), (1,
              0x16004a00550017000c004f0060004d), (4, 76)], (70, 50, 1, 3)),
            Sum.inr (false, s45Deg2 78 34 65 69),
            Sum.inr (false, s45Deg2 51 13 16 80),
            Sum.inl ([(1, 0xe0023001500120008005e00270051), (3, 0x43002a)], (25, 90, 93, 87)),
            Sum.inr (true, s45Deg1 2 92),
            Sum.inr (false, s45Deg2 84 81 46 68),
            Sum.inl ([(0, 0x43001800340007004c00130012001000130052000400200016002c00570038), (1,
              0x59004e0034002900010053000b0019), (4, 75)], (25, 11, 51, 14)),
            Sum.inr (false, s45Deg2 33 23 38 43),
            Sum.inr (false, s45Deg2 56 74 68 11),
            Sum.inl ([(0, 0x4000700390050000e00350033000f002b00090049003c00460047004d0017), (1,
              0x1b0031001a001a000a0049001d0043), (4, 38)], (78, 34, 96, 7)),
            Sum.inr (false, s45Deg2 70 50 7 88),
            Sum.inr (false, s45Deg2 68 83 67 1),
            Sum.inl ([(0, 0x310029002800570008004700410027000c000600390016005c002b0008000c), (0,
              0x470018002f0027000c0005000b0051004f003a0030003c0054003c003a0037), (2,
              0x3e00320051004e), (4, 32)], (33, 23, 71, 44)),
            Sum.inr (false, s45Deg2 25 11 80 9),
            Sum.inr (false, s45Deg2 77 57 9 12),
            Sum.inl ([(0, 0x2200080040002900280031002b002e0032003a003d000c004c000e00240044), (0,
              0x3d001b001a003f002c001f0038000c003e00470040000e0040003e00190014), (0,
              0x51002800250026002900600050000d00580032003b003f0002004600580021), (0,
              0x4700100004005f00130058000f000f0043000f0053005d0053001900070030), (0,
              0x4a004600040011005b0038000f0014003300310046005800320009001a0043), (0,
              0xb003c001f005e002e001800350038000700010017002e0036001f003b004a), (0,
              0x310029002f00190026005e0010000c0032001200050014002100310003000d), (0,
              0x1f001600490015003e001d005d0025000b00240013001b00510028003b0028), (2,
              0x4e0056000b003e)], (5, 26, 30, 54)),
            Sum.inr (false, s45Deg2 13 72 76 76),
            Sum.inr (false, s45Deg2 65 78 33 76),
            Sum.inr (false, s45Deg2 73 22 77 59),
            Sum.inr (false, s45Deg2 28 50 41 48),
            Sum.inl ([(0, 0x1005a005b0013005f005100380008002300190011005100600011000a002d), (0,
              0x5100450006006000490008000c0012005f004d00430030001a0051005f005b), (3, 0x4b0002), (4,
              33)], (1, 65, 46, 33)),
            Sum.inr (true, s45Deg1 1 92),
            Sum.inr (false, s45Deg2 28 54 21 5),
            Sum.inl ([(1, 0x390040004a000e004f0031004f0003)], (28, 33, 64, 77)),
            Sum.inr (false, s45Deg2 36 69 96 27),
            Sum.inr (false, s45Deg2 64 93 82 28),
            Sum.inl ([(1, 0x40027000c0049000b000e0002002e), (2, 0x49003d00270007), (3, 0x5c0023),
              (4, 68)], (13, 72, 57, 88)),
            Sum.inr (false, s45Deg2 5 26 96 94),
            Sum.inr (false, s45Deg2 73 22 75 73),
            Sum.inr (false, s45Deg2 65 78 73 87),
            Sum.inr (false, s45Deg2 20 87 85 43),
            Sum.inl ([(0, 0x2c00450011001c00600046003a00100015002f002a0015002a003a0010005f), (1,
              0xd0013001300070036005b00540054), (3, 0x300053)], (76, 18, 83, 46)),
            Sum.inr (false, s45Deg1 44 17),
            Sum.inr (false, s45Deg2 52 70 76 47),
            Sum.inl ([(1, 0x1d0026001d005c001300480045003e)], (71, 25, 5, 0)),
            Sum.inr (false, s45Deg2 79 17 67 35),
            Sum.inr (false, s45Deg2 33 44 85 65),
            Sum.inl ([(2, 0x460039003f0008), (3, 0x5e0035), (4, 50)], (36, 69, 68, 95)),
            Sum.inr (false, s45Deg2 28 33 21 29),
            Sum.inr (false, s45Deg2 92 4 61 41),
            Sum.inl ([(0, 0x20004c000f005c00050010001800590036004000600051003c000400580022), (1,
              0x400054005e00320029005700030007), (3, 0x5f0023)], (15, 87, 48, 43))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hsub_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((7561 : ℤ), (7560 : ℤ), (10080 : ℤ),
      (0 : ℤ)), [5, 7])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 +
      (6 : ℤ) * u 1 + (8 : ℤ) * u 2 + (3 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 97 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 97) ≠ 0 := by decide
      have h2 : (2 : ZMod 97) ≠ 0 := by decide
      have : Fact (Nat.Prime 97) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 97) ≠ 0) := ⟨h5⟩
      rcases hArith 97 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 97 hp h2
      rcases hComb.2.2.2.2.2.1 97 12600 611 1 110 307 575 0 ((55, 37, 68, 18))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((110 : ℕ) : ℤ) * u 1 + ((307 : ℕ) : ℤ) * u 2 +
          ((575 : ℕ) : ℤ) * u 3) % (13 : ℤ)) =
          (((1 : ℤ) * u 0 + (6 : ℤ) * u 1 + (8 : ℤ) * u 2 + (3 : ℤ) * u 3) % (13 : ℤ)) := by
        rw [show (((1 : ℕ) : ℤ) * u 0 + ((110 : ℕ) : ℤ) * u 1 + ((307 : ℕ) : ℤ) * u 2 +
            ((575 : ℕ) : ℤ) * u 3) =
          ((1 : ℤ) * u 0 + (6 : ℤ) * u 1 + (8 : ℤ) * u 2 + (3 : ℤ) * u 3) +
            (13 : ℤ) * ((0 : ℤ) * u 0 + (8 : ℤ) * u 1 + (23 : ℤ) * u 2 + (44 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((12600 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 97 39 12600 13 611 1 110 307 575 ((55, 37, 68, 18)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by
                            rw [hv2]; decide)
                                (by rw [hv3]; decide) hpt_ex [5, 7] (s45Deg2 21 41 28 68)
        ([Sum.inl ([(0, 0x33004800510055003d005e0039001c0037000600010008005600590034004f), (4,
          25)], (77, 69, 45, 67)),
            Sum.inr (false, s45Deg2 85 12 87 83),
            Sum.inr (false, s45Deg2 23 3 25 44),
            Sum.inl ([(0, 0x2100240026004e0042000f00030020004a001100530020000f002600580019), (3,
              0x13004c), (4, 87)], (76, 95, 91, 3)),
            Sum.inr (false, s45Deg1 92 61),
            Sum.inr (false, s45Deg2 30 72 2 78),
            Sum.inl ([(0, 0x35000d0042002600400055005f002c00100011004100520004003e003a004a), (0,
              0x500035005e0051003b001b0037005d004f000c00380020000e0018001e0014), (1,
              0x22003d005100130060001300140056), (3, 0x3c0029), (4, 64)], (85, 12, 42, 52)),
            Sum.inr (false, s45Deg2 77 69 69 90),
            Sum.inr (false, s45Deg2 32 12 31 75),
            Sum.inl ([(0, 0x5a000b00230002004f005f004b004f0009004b0050003900360028004a0031), (0,
              0x2e001c0027002100460044000b002600240019004f001d003e000100240055), (0,
              0xa005f003d002100020007005f0022002600580001004f0022003800390043), (0,
              0x3d0037005b00490018003c0060005f0014001d0035005700030048004a0003), (0,
              0x4006000370031001a002c003200080001003300080001000f002e0042003d), (0,
              0x150056003700570006004e004a000f005f00160012003d002f0008001d0056), (0,
              0x4c0016005e0054000a0002003a0037005c002d0055003c00370056005e001d), (0,
              0x5a000d005000200048001d001b002d000a0004002d0015001c00330047000e), (0,
              0x46002500560026000c00050010005f005f0028000900330025003a00510031), (1,
              0x4500040005004d005f002900140039), (2, 0x1b0032005d0056)], (69, 75, 31, 29)),
            Sum.inr (false, s45Deg2 77 51 89 49),
            Sum.inr (false, s45Deg2 56 60 35 50),
            Sum.inl ([(3, 0x33002b), (4, 62)], (74, 47, 12, 19)),
            Sum.inr (false, s45Deg2 82 63 11 17),
            Sum.inr (false, s45Deg2 6 29 21 24),
            Sum.inl ([(0, 0x5000b0004002b000b001800060006002400450006005f00040053004c000f), (0,
              0x1b0043005b003b0039000300470008004b00570049004e00220020002e0001), (0,
              0x520028002000130059002100530024005c000f004f0030003b0035003a0055), (2,
              0x55003f003a000c), (3, 0x2c001c), (4, 82)], (35, 82, 46, 19)),
            Sum.inr (true, s45Deg1 14 46),
            Sum.inr (false, s45Deg2 35 92 7 91),
            Sum.inl ([(3, 0x44002f)], (77, 51, 46, 81)),
            Sum.inr (false, s45Deg2 69 75 2 19),
            Sum.inr (false, s45Deg2 73 72 27 32),
            Sum.inr (false, s45Deg2 81 80 38 43),
            Sum.inr (false, s45Deg2 36 71 80 90),
            Sum.inl ([(4, 60)], (82, 63, 61, 20)),
            Sum.inr (false, s45Deg2 74 47 71 40),
            Sum.inr (false, s45Deg2 49 25 26 28),
            Sum.inl ([(0, 0x2600450009002700060042003a0032001c005d002c00010005004200280027), (0,
              0x1300130031000e0030002d003000210052002e00310059003f004e00420028), (1,
              0x5d00590029000d0037002d000e001b), (3, 0x15004b), (4, 62)], (4, 62, 0, 19)),
            Sum.inr (true, s45Deg1 96 92),
            Sum.inr (false, s45Deg2 1 78 35 96),
            Sum.inl ([(2, 0x15001c005f003a)], (58, 59, 42, 45)),
            Sum.inr (false, s45Deg2 66 44 51 16),
            Sum.inr (false, s45Deg2 94 93 39 44),
            Sum.inl ([(1, 0x1f0009005a0053005f0049000f0010), (3, 0x210057)], (81, 80, 80, 85)),
            Sum.inr (false, s45Deg2 73 72 92 0),
            Sum.inr (false, s45Deg2 47 64 53 35),
            Sum.inl ([(0, 0x150037002a0025001d0036001f0029004e003a003d003a0008004d0052000d), (0,
              0x18000e004c0002003c0021005f002600160029004e0043003a004800260010), (1,
              0x8004c002c001c0003005d00450002), (3, 0x570048), (4, 70)], (53, 90, 83, 57)),
            Sum.inr (true, s45Deg1 95 5),
            Sum.inr (false, s45Deg2 91 85 7 82),
            Sum.inl ([(3, 0xa0007), (4, 40)], (75, 71, 43, 24)),
            Sum.inr (false, s45Deg1 3 72),
            Sum.inr (false, s45Deg2 64 95 58 18),
            Sum.inl ([(3, 0x420033)], (66, 44, 12, 77)),
            Sum.inr (false, s45Deg2 58 59 81 81),
            Sum.inr (false, s45Deg2 45 21 6 69),
            Sum.inl ([(0, 0x4c005b00120056004100310041004b0017005d004d004f0018004d00480036), (0,
              0x3b004f000f000f005b004300350057003700280047005c0021005f00160058), (0,
              0x2e001e002d0029003f0039002700070045002600190039003d002e001a002a), (0,
              0x10058000f004e004f0008003f0049005f001700350059000b00110017005d), (0,
              0x320015002d00120049005f0053004f0047001300320019005c001300360001), (0,
              0x27003a0033002800050014001c000600440057005900420001004e0006003b), (0,
              0x490019003d00490005003300390055004a004e0026002b0049000a0016001d), (0,
              0x52002400120055003a003f00220017001900150049005d0001000c001d0058), (0,
              0x4f003d000800020051002400490021004500130036002e002f003600240018), (0,
              0x48004f0023002b005500260041005f00210056002a002400080053002f0060), (0,
              0x52001b002200560030003f0049000100240023003c0005001c003500250060), (3, 0x30024), (4,
              26)], (67, 82, 63, 39))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  exact ⟨hsub_0, hsub_1⟩

end SingmastersConjecture
