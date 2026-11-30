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
# Mordell–Weil Sieve Stage 2A S0B32 (Pillar 6)

Proves `sieve45_stage2a_s0_b32` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S0B32`). -/
theorem sieve45_stage2a_s0_b32 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (12600 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0, 1,
      3])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((4 : ℤ) * u 0 + (1 : ℤ) * u 1 +
      (10 : ℤ) * u 2 + (2 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((6300 : ℤ), (6300 : ℤ), (0 : ℤ), (6301 : ℤ)),
      [0, 3])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((4 : ℤ) * u 0 +
      (1 : ℤ) * u 1 + (10 : ℤ) * u 2 + (2 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) :=
  by
  have hsub_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((-1 : ℤ), (1 : ℤ), (1 : ℤ),
      (-1 : ℤ)), [0, 1, 3])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((4 : ℤ) * u 0 + (1 : ℤ) * u 1 + (10 : ℤ) * u 2 +
      (2 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 83 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 83) ≠ 0 := by decide
      have h2 : (2 : ZMod 83) ≠ 0 := by decide
      have : Fact (Nat.Prime 83) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 83) ≠ 0) := ⟨h5⟩
      rcases hArith 83 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 83 hp h2
      rcases hComb.2.2.2.2.2.1 83 12600 377 290 1 88 80 1 ((76, 23, 27, 15))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((290 : ℕ) : ℤ) * u 0 + ((1 : ℕ) : ℤ) * u 1 + ((88 : ℕ) : ℤ) * u 2 +
          ((80 : ℕ) : ℤ) * u 3) % (13 : ℤ)) =
          (((4 : ℤ) * u 0 + (1 : ℤ) * u 1 + (10 : ℤ) * u 2 + (2 : ℤ) * u 3) % (13 : ℤ)) := by
        rw [show (((290 : ℕ) : ℤ) * u 0 + ((1 : ℕ) : ℤ) * u 1 + ((88 : ℕ) : ℤ) * u 2 +
            ((80 : ℕ) : ℤ) * u 3) =
          ((4 : ℤ) * u 0 + (1 : ℤ) * u 1 + (10 : ℤ) * u 2 + (2 : ℤ) * u 3) +
            (13 : ℤ) * ((22 : ℤ) * u 0 + (0 : ℤ) * u 1 + (6 : ℤ) * u 2 + (6 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((12600 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 83 50 12600 13 377 290 1 88 80 ((76, 23, 27, 15)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 1, 3] (s45Deg1 7 26)
        ([Sum.inr (false, s45Deg2 12 77 10 29),
            Sum.inl ([(0, 0x290015003500440024002900510006000b003e0004004e000100100026004b), (1,
              0xa003c004b002b001a000b00040026), (3, 0x460010)], (77, 11, 54, 9)),
            Sum.inr (false, s45Deg2 11 30 29 25),
            Sum.inr (false, s45Deg2 17 5 59 1),
            Sum.inl ([(0, 0x300005001c001d00180005004a0043004f0035003800260046002b003e0036), (1,
              0xb000a0029002500180044000f0025), (2, 0x2a0014003a001e), (3, 0x230006)], (61, 36, 12,
              28)),
            Sum.inr (false, s45Deg1 21 67),
            Sum.inr (false, s45Deg2 56 16 61 49),
            Sum.inl ([(1, 0x250014003500300011002400180051), (2, 0xb001600260018), (3, 0x1b0031)],
              (13, 32, 70, 66)),
            Sum.inr (false, s45Deg2 30 42 45 22),
            Sum.inr (false, s45Deg2 24 6 66 19),
            Sum.inl ([(2, 0x4c001500490051), (4, 50)], (70, 12, 30, 48)),
            Sum.inr (false, s45Deg2 4 78 33 45),
            Sum.inr (false, s45Deg2 41 36 82 72),
            Sum.inl ([(0, 0x1b00210040004a003b003700250020000c001500460026001f000300520051), (0,
              0x3f002b0026003e0022002c00060048004000180028000a00510013003d0034), (0,
              0x2e0043004c004700240017000d0017002e0040001c00120043003c00420041), (0,
              0x70047003c00470005004d00200044003e0016004500350025004d0047001e), (1,
              0x120030004c0039001f003200520017), (2, 0x18000f002e0005), (3, 0x240038), (4, 2)], (3,
              69, 40, 11)),
            Sum.inr (false, s45Deg2 20 75 22 73),
            Sum.inr (false, s45Deg2 20 13 71 23),
            Sum.inl ([(0, 0x25000d000a0043000c002600320046001b001b0006001f001c000b0003001e), (1,
              0x70008000c001b000c004b00260016), (3, 0xa0002)], (37, 77, 25, 79)),
            Sum.inr (false, s45Deg2 20 31 9 65),
            Sum.inr (false, s45Deg2 32 29 62 48),
            Sum.inl ([(1, 0x16002f0003002400330002002e0049), (4, 30)], (62, 36, 64, 25)),
            Sum.inr (false, s45Deg2 45 63 49 0),
            Sum.inr (false, s45Deg2 2 45 32 80),
            Sum.inl ([(0, 0x46004c0038004b0011002d002a001f004a004400250017001b001d0041004a), (0,
              0x2d00350016002a001e00090035001b000f0028004a003c002300320010004f), (0,
              0x1300390050004c002b002b004b0036004b002400300022001b0015001d0006), (0,
              0x3e000700390017001b0014000400220047000f00500015004400240025002b), (0,
              0x29004a001e00330035004f004b00340038001f004d00300046004800140025), (3, 0x2b0010)],
              (19, 63, 11, 67)),
            Sum.inr (true, s45Deg1 55 28),
            Sum.inr (false, s45Deg2 17 30 1 7),
            Sum.inl ([(0, 0x44002c002a00090001000f0027001d004400220036003b0045002f000b0022), (0,
              0x50008003b0051001f0024003d0034004200480035001c002e004000420041), (0,
              0x4f002400120030001800080001004800180027002e000d0013004d00150038), (4, 43)], (1, 64,
              38, 61)),
            Sum.inr (false, s45Deg1 60 82),
            Sum.inr (false, s45Deg2 53 54 82 51),
            Sum.inl ([(4, 9)], (48, 45, 20, 62)),
            Sum.inr (true, s45Deg1 13 12),
            Sum.inr (false, s45Deg2 57 68 70 13),
            Sum.inl ([(0, 0x420010000d0003004900360036003f0052001700420023001d000d003d001f), (2,
              0x3e0020003c001a), (4, 24)], (39, 4, 74, 75)),
            Sum.inr (false, s45Deg2 22 7 46 36),
            Sum.inr (false, s45Deg2 52 59 59 5),
            Sum.inl ([(2, 0x3e000f00020024), (3, 0x50051)], (73, 8, 51, 43)),
            Sum.inr (false, s45Deg2 56 14 18 40),
            Sum.inr (false, s45Deg2 62 61 66 71),
            Sum.inl ([(3, 0x2c0047), (4, 72)], (77, 61, 37, 63))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hsub_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((6300 : ℤ), (6300 : ℤ), (0 : ℤ),
      (6301 : ℤ)), [0, 3])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((4 : ℤ) * u 0 +
      (1 : ℤ) * u 1 + (10 : ℤ) * u 2 + (2 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 83 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 83) ≠ 0 := by decide
      have h2 : (2 : ZMod 83) ≠ 0 := by decide
      have : Fact (Nat.Prime 83) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 83) ≠ 0) := ⟨h5⟩
      rcases hArith 83 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 83 hp h2
      rcases hComb.2.2.2.2.2.1 83 12600 377 290 1 88 80 1 ((76, 23, 27, 15))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((290 : ℕ) : ℤ) * u 0 + ((1 : ℕ) : ℤ) * u 1 + ((88 : ℕ) : ℤ) * u 2 +
          ((80 : ℕ) : ℤ) * u 3) % (13 : ℤ)) =
          (((4 : ℤ) * u 0 + (1 : ℤ) * u 1 + (10 : ℤ) * u 2 + (2 : ℤ) * u 3) % (13 : ℤ)) := by
        rw [show (((290 : ℕ) : ℤ) * u 0 + ((1 : ℕ) : ℤ) * u 1 + ((88 : ℕ) : ℤ) * u 2 +
            ((80 : ℕ) : ℤ) * u 3) =
          ((4 : ℤ) * u 0 + (1 : ℤ) * u 1 + (10 : ℤ) * u 2 + (2 : ℤ) * u 3) +
            (13 : ℤ) * ((22 : ℤ) * u 0 + (0 : ℤ) * u 1 + (6 : ℤ) * u 2 + (6 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((12600 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 83 50 12600 13 377 290 1 88 80 ((76, 23, 27, 15)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by
                            rw [hv2]; decide)
                                (by rw [hv3]; decide) hpt_ex [0, 3] (s45Deg2 72 71 52 47)
        ([Sum.inr (false, s45Deg2 46 81 1 7),
            Sum.inl ([(4, 31)], (48, 62, 57, 74)),
            Sum.inr (true, s45Deg1 1 5),
            Sum.inr (false, s45Deg2 19 49 58 70),
            Sum.inl ([(2, 0xf002300130012), (4, 33)], (12, 82, 34, 28)),
            Sum.inr (false, s45Deg1 58 24),
            Sum.inr (false, s45Deg2 82 29 27 39),
            Sum.inl ([(2, 0x3c0007004a001a), (3, 0x36000a)], (65, 51, 76, 2)),
            Sum.inr (false, s45Deg2 48 27 0 7),
            Sum.inr (false, s45Deg2 1 39 28 13),
            Sum.inl ([(2, 0x18005200390003), (3, 0x38002f)], (50, 3, 21, 73)),
            Sum.inr (false, s45Deg2 67 61 18 53),
            Sum.inr (false, s45Deg2 40 26 3 0),
            Sum.inl ([(0, 0xf0001000a00340032004300400021004500400043004d00310002004f0025), (2,
              0x4f002800230043), (4, 9)], (12, 35, 24, 74)),
            Sum.inr (false, s45Deg2 78 82 49 0),
            Sum.inr (false, s45Deg2 52 2 34 37),
            Sum.inl ([(2, 0x450018003a004f), (3, 0x33002f), (4, 14)], (26, 73, 3, 39)),
            Sum.inr (false, s45Deg1 77 66),
            Sum.inr (false, s45Deg2 50 47 25 20),
            Sum.inl ([(0, 0x2400240010000d0002004e0049001c004f0032000d0005002c003b0051002f), (4,
              72)], (23, 7, 60, 5)),
            Sum.inr (false, s45Deg2 6 33 25 39),
            Sum.inr (false, s45Deg2 8 32 69 48),
            Sum.inl ([(2, 0x2003a00430006), (3, 0x3b000c), (4, 69)], (64, 1, 37, 47)),
            Sum.inr (false, s45Deg2 81 48 77 16),
            Sum.inr (false, s45Deg2 5 67 67 19),
            Sum.inl ([(0, 0x10003700520026000d001d00370041002400450008002e000f0005004c0011), (0,
              0x3f0013004f00440007001500270044000b003f00070004004100380040004c), (3, 0x4c0040)],
              (58, 73, 78, 53)),
            Sum.inr (false, s45Deg2 75 18 6 76),
            Sum.inr (false, s45Deg2 79 45 41 62),
            Sum.inl ([(4, 37)], (11, 56, 14, 74)),
            Sum.inr (false, s45Deg2 28 32 44 17),
            Sum.inr (false, s45Deg2 77 45 38 61),
            Sum.inl ([(0, 0x3f0016004d003800180012003f001f0034004200320037004c004d0004000c), (0,
              0x300002000c00050023001b0043002c003a001e00240002000b001200470011), (0,
              0x2b003c0048001f002d001700220028003f0005003000150043000a0016001a), (4, 8)], (16, 79,
              69, 78)),
            Sum.inr (false, s45Deg2 33 57 79 26),
            Sum.inr (false, s45Deg2 70 61 39 48),
            Sum.inl ([(0, 0x7004c0052004f002a004d00290014002c0050003d00370042003700460009), (0,
              0x3d0006001b000a0051002c002e0010000c003900310015004e00350009004a), (1,
              0x34000400350023004e002b00290032), (3, 0x50031)], (3, 73, 31, 26)),
            Sum.inr (false, s45Deg2 69 24 50 71),
            Sum.inr (false, s45Deg2 41 57 34 77),
            Sum.inl ([(0, 0x1003e000600350050000e00430001002e004a004a00250023001b00170029), (0,
              0x310005000c0001004c000d001d00510033002e0019003e004d0020000f004e), (0,
              0x230020002e004400020034001f00300024001e001b001200410013003d0006), (0,
              0x9004200370027003100380022001b00370039003600150017000b003b0006), (1,
              0x1200460017003900320016002e001b), (2, 0x2b00010009001f), (4, 61)], (43, 13, 70, 23)),
            Sum.inr (true, s45Deg1 68 8),
            Sum.inr (false, s45Deg2 30 56 30 65),
            Sum.inl ([(0, 0x4b00250007001c003f004d0050004c0011002e001d0013002a0022003c0050), (1,
              0xe0034002b0003001e000d0048000c), (2, 0x43001d003e002e), (3, 0x200046)], (71, 81, 80,
              22)),
            Sum.inr (false, s45Deg2 54 38 26 27),
            Sum.inr (false, s45Deg2 31 76 79 61),
            Sum.inl ([(1, 0x4c001300430026002600490022003a), (2, 0x10029001f0042), (3, 0x37000e),
              (4, 55)], (5, 0, 58, 78)),
            Sum.inr (false, s45Deg2 71 0 1 78),
            Sum.inr (false, s45Deg2 55 74 75 45),
            Sum.inl ([(0, 0x5003b00320025000300350036003c0001003d0037003f003600170027001b), (1,
              0x38003b001d00150015004d0013004c), (3, 0x24004b), (4, 51)], (6, 5, 31, 26))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  exact ⟨hsub_0, hsub_1⟩

end SingmastersConjecture
