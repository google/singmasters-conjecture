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
# Mordell–Weil Sieve Stage 2A S0B16 (Pillar 6)

Proves `sieve45_stage2a_s0_b16` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S0B16`). -/
theorem sieve45_stage2a_s0_b16 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (12600 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((6300 : ℤ), (6300 : ℤ), (0 : ℤ), (6301 : ℤ)),
      [1, 8])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 +
      (6 : ℤ) * u 1 + (8 : ℤ) * u 2 + (3 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((6299 : ℤ), (6301 : ℤ), (1 : ℤ), (6299 : ℤ)),
      [2, 8, 10])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 +
      (6 : ℤ) * u 1 + (8 : ℤ) * u 2 + (3 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) :=
  by
  have hsub_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((6300 : ℤ), (6300 : ℤ), (0 : ℤ),
      (6301 : ℤ)), [1, 8])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 +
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
                                (by rw [hv3]; decide) hpt_ex [1, 8] (s45Deg2 3 53 23 15)
        ([Sum.inl ([(0, 0x410014002100400013004e00480052002f004400420059000b001c00550058), (0,
          0x3d003b000f002a0032005300050007003a0042000e005d002b0057004f003d), (0,
          0xf003d001a0056002000560008003c003800330034003d0043000400060008), (0,
          0x51000d0009000a005c0060005e0049002800250057000f002a002c00460013), (0,
          0xb001900550033002d004c000e001c0016001f0006004b00510028003a002e), (0,
          0x5f0053001c004a000f0048000200410053001300490029001b0008003e0044), (0,
          0x140032005e0019002e002c005c000b00260027002800380050000a00440003), (0,
          0x57005a001f0028005700380040001400220015000e0049005f0017002e0014), (2, 0x53001d00600059),
          (3, 0x4d0019), (4, 89)], (71, 25, 62, 30)),
            Sum.inr (false, s45Deg2 79 17 7 85),
            Sum.inr (false, s45Deg2 4 74 92 14),
            Sum.inl ([(0, 0x3c00600028002c0024003500030049002e00130046002c00470012001f0031), (1,
              0x130053002c0042004c003400270017)], (27, 35, 17, 49)),
            Sum.inr (false, s45Deg1 67 27),
            Sum.inr (false, s45Deg2 35 26 76 3),
            Sum.inr (false, s45Deg1 7 16),
            Sum.inr (false, s45Deg2 15 87 49 54),
            Sum.inl ([(0, 0x41002600290014001e0003002a002c005a004c004f0059003f000600030040), (1,
              0x48003f0055001f004f000b004f0051), (3, 0x430001), (4, 63)], (28, 33, 76, 68)),
            Sum.inr (false, s45Deg2 36 69 29 2),
            Sum.inr (false, s45Deg2 91 38 39 80),
            Sum.inl ([(2, 0x50000b00560056), (3, 0x3d0014), (4, 38)], (79, 17, 30, 62)),
            Sum.inr (false, s45Deg2 71 25 92 0),
            Sum.inr (false, s45Deg2 49 79 3 79),
            Sum.inl ([(2, 0x540029003c003a), (3, 0x500051), (4, 86)], (52, 70, 21, 50)),
            Sum.inr (false, s45Deg1 44 80),
            Sum.inr (false, s45Deg2 76 18 14 51),
            Sum.inl ([(0, 0x210019001300520044002100470054005600120028003a00220007002e0024), (1,
              0x29003c005a000d004f003b00210027), (3, 0x56004f), (4, 52)], (65, 78, 24, 10)),
            Sum.inr (false, s45Deg2 73 22 22 24),
            Sum.inr (false, s45Deg2 5 26 1 3),
            Sum.inr (false, s45Deg2 13 72 40 9),
            Sum.inr (false, s45Deg2 29 76 61 78),
            Sum.inl ([(1, 0xe0036003f004a005f004900410005), (2, 0x44005b00420058), (3, 0x390021),
              (4, 33)], (36, 69, 1, 70)),
            Sum.inr (false, s45Deg2 28 33 33 20),
            Sum.inr (false, s45Deg2 51 13 4 51),
            Sum.inl ([(2, 0x490039005a0058), (3, 0x42002f), (4, 86)], (28, 54, 76, 92)),
            Sum.inr (true, s45Deg1 1 5),
            Sum.inr (false, s45Deg2 1 65 51 64),
            Sum.inl ([(0, 0x57001000450045003d004900090018005500580004004c0055004200120041), (0,
              0x2b000c0045000b003000090014001b00310037003600070003000900300042), (2,
              0x5e0054004e0054)], (73, 22, 20, 38)),
            Sum.inr (false, s45Deg2 65 78 64 21),
            Sum.inr (false, s45Deg2 13 72 21 21),
            Sum.inr (false, s45Deg2 5 26 67 43),
            Sum.inr (false, s45Deg2 85 31 31 38),
            Sum.inl ([(0, 0x19000c0005004f002000330041004c000c004c003e00410055004100160019), (0,
              0x2c001e0052005f004f002f0024000900440040002c000d002300570015001a), (0,
              0x5d004a001a0030000e004c0051004f001e00080021001500030054000c0059), (0,
              0x900040020004b004700050043005300190022002f002f004a0043002e0020), (0,
              0x2d0004004e0017002e0045001e0042005a00510001000c003f005400170009), (0,
              0x2c00130011003d005800500027003d005200140044003900460042001e004f), (0,
              0x4f001300460026002400490047005e001f004c001c002b0024004200310012), (0,
              0x1d0009001800520012001a0019004f003b000f0002003d0029003700210032), (2,
              0x33004a005b0007)], (25, 11, 17, 88)),
            Sum.inr (false, s45Deg2 33 23 26 53),
            Sum.inr (false, s45Deg2 31 46 86 3),
            Sum.inl ([(0, 0x52004200380021003e0009002d0032005c003d0040004a000d000b005d0055), (0,
              0x24003800590002004a005b00270031001c0007005c00010015003700390027), (2,
              0x4000030012004d), (4, 64)], (70, 50, 90, 9)),
            Sum.inr (false, s45Deg2 78 34 1 90),
            Sum.inr (false, s45Deg2 53 57 22 66),
            Sum.inl ([(0, 0x390014005b0007001100130034000200450057003e00140011005a001b0006), (1,
              0x27002a00110021001d000600560035), (4, 82)], (33, 23, 59, 54)),
            Sum.inr (false, s45Deg2 25 11 46 83),
            Sum.inr (false, s45Deg2 79 60 23 77),
            Sum.inl ([(0, 0x480024002d003900380050004f000f00190046001c001b002d000e00050009), (1,
              0x4a002d005800090002002f003c004c)], (84, 81, 51, 29)),
            Sum.inr (true, s45Deg1 2 5),
            Sum.inr (false, s45Deg2 25 90 4 10),
            Sum.inl ([(1, 0x5b002b0051002e00240029004a001a), (3, 0x20004e), (4, 34)], (78, 34, 32,
              28)),
            Sum.inr (false, s45Deg2 70 50 96 94),
            Sum.inr (false, s45Deg2 45 34 93 5),
            Sum.inl ([(0, 0x2d0022004c00460056000f0058000b003f000c00080004001c002c005a005f), (1,
              0x420033003e00030008004d000f0052)], (15, 35, 71, 23)),
            Sum.inr (false, s45Deg1 47 83),
            Sum.inr (false, s45Deg2 75 8 37 48),
            Sum.inl ([(0, 0x3000580012001f00590002004b001d00090039000b0034005e0003004f0036), (0,
              0x4f000e001c001f0042000400540034004d00100023004600180024000b0043), (2,
              0x4e00340039005e)], (22, 14, 15, 24))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hsub_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((6299 : ℤ), (6301 : ℤ), (1 : ℤ),
      (6299 : ℤ)), [2, 8, 10])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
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
                        (by
                            rw [hv2]; decide)
                                (by rw [hv3]; decide) hpt_ex [2, 8, 10] (s45Deg2 63 67 48 46)
        ([Sum.inl ([(0, 0x3e00470040000e0040003e00190014002200080040002900280031002b002e), (0,
          0x580032003b003f0002004600580021003d001b001a003f002c001f0038000c), (0,
          0x43000f0053005d00530019000700300051002800250026002900600050000d), (0,
          0x3300310046005800320009001a0043004700100004005f00130058000f000f), (0,
          0x700010017002e0036001f003b004a004a004600040011005b0038000f0014), (0,
          0x32001200050014002100310003000d000b003c001f005e002e001800350038), (0,
          0xb00240013001b00510028003b002800310029002f00190026005e0010000c), (1,
          0x1f001600490015003e001d005d0025), (2, 0x4e0056000b003e)], (5, 26, 30, 54)),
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
              0x400054005e00320029005700030007), (3, 0x5f0023)], (15, 87, 48, 43)),
            Sum.inr (true, s45Deg1 7 81),
            Sum.inr (false, s45Deg2 35 26 21 94),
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
            Sum.inl ([(2, 0x4c000e00240044), (3, 0x3d000c), (4, 58)], (60, 82, 24, 69))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  exact ⟨hsub_0, hsub_1⟩

end SingmastersConjecture
