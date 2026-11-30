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
# Mordell–Weil Sieve Stage 2A S0B1 (Pillar 6)

Proves `sieve45_stage2a_s0_b1` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S0B1`). -/
theorem sieve45_stage2a_s0_b1 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (a : List ℕ)
    (hva : ((v 0, v 1, v 2, v 3), a) ∈ ([(((6300 : ℤ), (6300 : ℤ), (1 : ℤ), (6300 : ℤ)), [0, 1, 2,
      3, 4, 7, 8, 12])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)))
    (hmu : ∀ i : Fin 4, m i - v i = (12600 : ℤ) * u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    a.any (Nat.beq (((1 : ℤ) * u 0 + (6 : ℤ) * u 1 + (8 : ℤ) * u 2 +
      (3 : ℤ) * u 3) % (13 : ℤ)).toNat) = true :=
  by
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
                              (by
                                  rw [hv3]; decide) hpt_ex [0, 1, 2, 3, 4, 7, 8,
                                      12] (s45Deg2 75 39 17 7)
      ([Sum.inl ([(0, 0x21002d00150006000d000600440007005900200010005200480058001c0057), (4, 64)],
        (62, 56, 32, 4)),
          Sum.inr (false, s45Deg2 70 73 66 52),
          Sum.inr (false, s45Deg2 35 76 40 17),
          Sum.inl ([(0, 0x270018002400360020001400560057005c000e00420051003800010007002f), (0,
            0x200260059001900270029003b005d00090043004b003e0026003e005f0050)], (8, 0, 65, 92)),
          Sum.inr (true, s45Deg1 25 28),
          Sum.inr (false, s45Deg1 17 10),
          Sum.inr (false, s45Deg2 31 29 11 73),
          Sum.inl ([(1, 0x3900160028000c0003001d00450054)], (41, 20, 41, 6)),
          Sum.inr (false, s45Deg1 4 91),
          Sum.inr (false, s45Deg2 87 71 81 13),
          Sum.inl ([(1, 0x260025003c000e003f001900270006), (3, 0x220006), (4, 28)], (79, 81, 85,
            33)),
          Sum.inr (false, s45Deg1 50 40),
          Sum.inr (false, s45Deg2 16 75 61 13),
          Sum.inl ([(2, 0x30001e00340036), (3, 0x1f004e)], (70, 73, 77, 39)),
          Sum.inr (false, s45Deg2 62 56 80 9),
          Sum.inr (false, s45Deg2 31 7 32 44),
          Sum.inl ([(3, 0x2a0028)], (62, 56, 17, 88)),
          Sum.inr (false, s45Deg2 70 73 20 58),
          Sum.inr (false, s45Deg2 90 92 13 71),
          Sum.inl ([(2, 0x28001a003e003b), (4, 24)], (16, 75, 36, 84)),
          Sum.inr (true, s45Deg1 50 57),
          Sum.inr (false, s45Deg2 79 81 12 64),
          Sum.inl ([(1, 0x4a005000170045001c00210033003a), (3, 0x27005f), (4, 79)], (87, 71, 16,
            84)),
          Sum.inr (false, s45Deg1 4 6),
          Sum.inr (false, s45Deg2 41 20 56 91),
          Sum.inl ([(1, 0x430029003c00190060001e0002003c)], (31, 29, 86, 24)),
          Sum.inr (true, s45Deg1 17 87),
          Sum.inr (true, s45Deg1 25 69),
          Sum.inr (false, s45Deg2 8 0 32 5),
          Sum.inl ([(0, 0x3b005d001600520021002b00370006001000150022002a0056005f004a0060), (0,
            0x90027000c001a000b0041001c00050038003e0043000600030020002c0011), (4, 92)], (70, 73,
            31, 45)),
          Sum.inr (false, s45Deg2 62 56 65 93),
          Sum.inr (false, s45Deg2 9 80 49 73),
          Sum.inl ([(0, 0x27000a0018005600450036000c002c000f002a0016004c000c0057000d005f), (0,
            0x420011004a000d000700580014002700550055002b002400140030002d0011), (1,
            0x10003300170021003f005d001a0030), (2, 0x2f003f00020045), (4, 28)], (80, 91, 5, 0)),
          Sum.inr (false, s45Deg2 88 58 2 73),
          Sum.inr (false, s45Deg2 37 45 15 61),
          Sum.inl ([(2, 0x2f004300170055)], (74, 65, 8, 47)),
          Sum.inr (true, s45Deg1 70 86),
          Sum.inr (false, s45Deg2 29 20 25 54),
          Sum.inl ([(0, 0x440033000a0045001f0042003b0041001e0021003600440002003800130044), (0,
            0x100220030004800070035002200320015000d004b000a00480004005c001d), (1,
            0x700570024000e0011005200250011), (2, 0x60004600120015), (4, 21)], (57, 84, 34, 51)),
          Sum.inr (false, s45Deg2 65 61 64 86),
          Sum.inr (false, s45Deg2 25 63 23 90),
          Sum.inl ([(1, 0x2c00220002003b0023001c00180012), (3, 0x54000d), (4, 80)], (88, 58, 40,
            86)),
          Sum.inr (false, s45Deg2 80 91 18 7),
          Sum.inr (true, s45Deg1 0 5),
          Sum.inr (false, s45Deg2 16 74 6 66),
          Sum.inl ([(0, 0x550034004a00550055001d004c006000340023005f00430013005c005c0013), (0,
            0x3f003100180035000f002a00530021004e0048001b00430035001d000f0037), (0,
            0x1d000c001c00540008000a00190036002e0049001500070025004c0017005f), (3, 0xe0051)], (65,
            61, 54, 42)),
          Sum.inr (false, s45Deg2 57 84 9 38),
          Sum.inr (false, s45Deg2 2 82 35 17),
          Sum.inl ([(0, 0x15001e002d0005004f0026004a003f00560007003b00370017000a002d004c), (1,
            0x29005c0007000900360022003f0032), (2, 0x7001e004c004e), (3, 0x310021)], (13, 93, 42,
            85)),
          Sum.inr (true, s45Deg1 13 70),
          Sum.inr (false, s45Deg2 10 36 33 64),
          Sum.inl ([(0, 0x1a004b0043004000040009004c0017005200480046001d005e002f0003004a), (0,
            0x3f0042001600510008004f000c005700390025006000330045000900210016), (0,
            0x310018005d0029004e0059000b0013000b0027001700040052002100550052), (0,
            0x90027001b002a004f0004003d001d000e00410052000d0017003200480008), (1,
            0x3a0060000c001100280052002f0030), (2, 0xa000200030004)], (10, 36, 64, 33)),
          Sum.inr (false, s45Deg1 13 27),
          Sum.inr (false, s45Deg2 13 93 55 12),
          Sum.inl ([(0, 0x4e00500051005a00380059002000380044004c0028001c003f0007002b0049), (1,
            0x700600039003c001e002c0057003f), (2, 0x2d003c00280037), (3, 0x3a002a), (4, 32)], (57,
            84, 88, 59)),
          Sum.inr (false, s45Deg2 65 61 43 55),
          Sum.inr (false, s45Deg2 21 16 19 63),
          Sum.inl ([(0, 0x4c000e001500110054004900390035005f0017005800440022004b001a0020), (0,
            0xf003a00410054004800120011001f004e005300150012003d0008003a0018), (0,
            0x1d000d000e004a00230036000e00020054003f0035005d0050000f0058002e), (4, 76)], (16, 74,
            91, 31)),
          Sum.inr (true, s45Deg1 0 92),
          Sum.inr (false, s45Deg2 80 91 79 90),
          Sum.inr (false, s45Deg2 88 58 57 11),
          Sum.inr (false, s45Deg2 65 93 27 67),
          Sum.inl ([(1, 0x1500120007003200330024000e0017), (3, 0x3e0030), (4, 18)], (65, 61, 33,
            11)),
          Sum.inr (false, s45Deg2 57 84 63 46),
          Sum.inr (false, s45Deg2 2 16 95 12),
          Sum.inl ([(0, 0x42000b00530001004a000a0011005c005c005f002d00440026005f00100042), (0,
            0x3b005a001d0053004d00170018000c00130055003300220041001d0023001e), (1,
            0x26000c0018002d005d0033001f0058), (2, 0xf000f00390024)], (29, 20, 72, 43)),
          Sum.inr (true, s45Deg1 70 11),
          Sum.inr (false, s45Deg2 74 65 89 50),
          Sum.inl ([(2, 0x200047005c0019), (4, 58)], (88, 58, 95, 24)),
          Sum.inr (false, s45Deg2 80 91 92 0),
          Sum.inr (false, s45Deg2 81 90 65 92),
          Sum.inl ([(0, 0x330013004a002f004100470040001e00410044005300550017005d00140046), (1,
            0x2004900310009002a00270042005a), (3, 0x5b004c), (4, 90)], (17, 21, 46, 89))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)

end SingmastersConjecture
