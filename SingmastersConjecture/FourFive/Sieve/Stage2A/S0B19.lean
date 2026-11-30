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
# Mordell–Weil Sieve Stage 2A S0B19 (Pillar 6)

Proves `sieve45_stage2a_s0_b19` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S0B19`). -/
theorem sieve45_stage2a_s0_b19 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (12600 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0, 5, 10,
      12])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((4 : ℤ) * u 0 + (1 : ℤ) * u 1 +
      (10 : ℤ) * u 2 + (2 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0, 4, 5,
      10, 11])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((4 : ℤ) * u 0 +
      (1 : ℤ) * u 1 + (10 : ℤ) * u 2 + (2 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) :=
  by
  have hsub_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((0 : ℤ), (-1 : ℤ), (0 : ℤ),
      (0 : ℤ)), [0, 5, 10, 12])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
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
                        (by
                            rw [hv2]; decide)
                                (by rw [hv3]; decide) hpt_ex [0, 5, 10, 12] (s45Deg1 82 78)
        ([Sum.inr (false, s45Deg2 76 10 56 49),
            Sum.inl ([(3, 0x4a0008)], (70, 12, 14, 74)),
            Sum.inr (false, s45Deg2 4 78 7 81),
            Sum.inr (false, s45Deg2 14 30 33 60),
            Sum.inl ([(4, 14)], (15, 50, 24, 74)),
            Sum.inr (false, s45Deg2 81 46 72 56),
            Sum.inr (false, s45Deg2 79 44 63 12),
            Sum.inl ([(3, 0x4b004d)], (13, 32, 53, 21)),
            Sum.inr (false, s45Deg2 30 42 26 10),
            Sum.inr (false, s45Deg2 29 77 3 9),
            Sum.inl ([(2, 0xd004a001d003c), (4, 38)], (41, 54, 69, 11)),
            Sum.inr (true, s45Deg1 23 7),
            Sum.inr (false, s45Deg2 79 79 62 14),
            Sum.inl ([(0, 0x34000e004500060001003c004d000c003c0001001b00200024003100460045), (1,
              0x51003a000f0033002c003900150018), (2, 0x3c001700220020), (4, 58)], (29, 8, 9, 64)),
            Sum.inr (false, s45Deg1 76 72),
            Sum.inr (false, s45Deg2 9 47 46 53),
            Sum.inl ([(1, 0x31000f003b004300500052000e002d)], (77, 11, 19, 14)),
            Sum.inr (false, s45Deg2 11 30 63 29),
            Sum.inr (false, s45Deg2 64 56 34 12),
            Sum.inl ([(0, 0x38004b002b000a0049004100500023003200510046001e001e00420032004d)], (25,
              38, 67, 13)),
            Sum.inr (false, s45Deg1 65 4),
            Sum.inr (false, s45Deg2 33 38 43 32),
            Sum.inl ([(0, 0xb0013003d002c003b001d0015001d0001001a0045002b0020002600510006), (0,
              0x100430038002600320032004c002000050035004c0048002300410007001a), (4, 36)], (34, 62,
              43, 3)),
            Sum.inr (false, s45Deg2 17 67 71 68),
            Sum.inr (false, s45Deg2 14 24 66 44),
            Sum.inl ([(0, 0xb000b003d002e003c0023002a0003003100070048004b000b004100350044), (0,
              0x3d0048002f004a004d004100050030002c001a0011001a0048003a0003000f), (2,
              0x27002200020008), (3, 0x2a0022), (4, 30)], (17, 60, 17, 39)),
            Sum.inr (false, s45Deg2 0 22 21 4),
            Sum.inr (false, s45Deg2 31 58 6 7),
            Sum.inl ([(1, 0x29001f0028000a00160003004e0020), (3, 0x29001b)], (82, 53, 54, 58)),
            Sum.inr (false, s45Deg2 65 72 62 10),
            Sum.inr (false, s45Deg2 24 32 14 42),
            Sum.inl ([(0, 0x37004b00080048000a004d004200350020002b002c00300015003000360034), (0,
              0x28004a0038000c001c001f0022000b003b0028001e00510005000e00380008), (0,
              0x39004600400049003b003a003b0019003d004b004d00460049004000040029), (2,
              0x2f004c002b002d), (4, 40)], (70, 10, 12, 24)),
            Sum.inr (true, s45Deg1 2 5),
            Sum.inr (false, s45Deg2 79 78 54 59),
            Sum.inl ([(2, 0x1001200520046)], (82, 53, 60, 5)),
            Sum.inr (false, s45Deg2 65 72 51 59),
            Sum.inr (false, s45Deg2 1 13 51 79),
            Sum.inl ([(1, 0x10030005000140050003a003f0037), (3, 0x100012)], (17, 60, 41, 76)),
            Sum.inr (false, s45Deg2 0 22 28 3),
            Sum.inr (false, s45Deg2 74 77 13 19),
            Sum.inl ([(0, 0x230043004900240043004b0011003a00500024003400320022002e002e0044), (0,
              0x9003700150046002f00470042002200240021004a000300480052000e0030), (2,
              0x60011000e0019), (3, 0x30045), (4, 74)], (34, 62, 50, 38)),
            Sum.inr (false, s45Deg2 17 67 67 33),
            Sum.inr (false, s45Deg2 70 69 1 79),
            Sum.inl ([(0, 0x3002d001a000300310022000c0031001e001c0045001b0051004300240011), (3,
              0x450051), (4, 4)], (3, 69, 64, 55)),
            Sum.inr (false, s45Deg2 20 75 37 65),
            Sum.inr (false, s45Deg2 26 79 63 2),
            Sum.inl ([(0, 0x1a000c004300160020004500190017001d0038002300420039001c002c001e), (1,
              0x380042001b003b00140003003c0021), (2, 0x3a001a0015002a), (4, 72)], (34, 43, 8, 28)),
            Sum.inr (false, s45Deg1 17 54),
            Sum.inr (false, s45Deg2 75 28 7 64),
            Sum.inl ([(1, 0x19002b00100019004d0048000a0052), (2, 0x30001e0043001d), (3, 0x2e003f),
              (4, 66)], (1, 28, 81, 28)),
            Sum.inr (true, s45Deg1 0 78),
            Sum.inr (false, s45Deg2 66 36 25 17),
            Sum.inl ([(0, 0x15004300100020000600070045002000150023002900370021002100310049), (1,
              0x1a003a001d00090043001d0009000e), (3, 0x180011), (4, 3)], (75, 52, 57, 58))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hsub_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)),
      [0, 4, 5, 10, 11])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((4 : ℤ) * u 0 +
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
                                (by rw [hv3]; decide) hpt_ex [0, 4, 5, 10, 11] (s45Deg1 0 5)
        ([Sum.inr (false, s45Deg2 1 28 2 55),
            Sum.inl ([(1, 0x24001f004c000100100029004f002d), (2, 0x30004001c0032), (3, 0x440014),
              (4, 55)], (75, 28, 76, 19)),
            Sum.inr (true, s45Deg1 17 29),
            Sum.inr (false, s45Deg2 34 43 75 55),
            Sum.inl ([(0, 0x34001f001c0041004f001d000d002600070027002200470017001a00370012), (1,
              0x470034003300290025001b0036003e), (2, 0x1d003000160039), (3, 0x30002c)], (20, 75,
              46, 18)),
            Sum.inr (false, s45Deg2 3 69 19 28),
            Sum.inr (false, s45Deg2 46 73 28 13),
            Sum.inl ([(0, 0x43000a000a00110017002c004d0004004f001d001b004d003c004d00400019), (3,
              0x400045), (4, 1)], (17, 67, 16, 50)),
            Sum.inr (false, s45Deg2 34 62 33 45),
            Sum.inr (false, s45Deg2 71 51 17 27),
            Sum.inl ([(0, 0xc004100390038003400390007001e00470026003b004f001d002200100040), (0,
              0xc00430014001d0029004a003100270047003e0046003900120012000b002f), (2,
              0x43002a0013004f), (3, 0x450037), (4, 65)], (0, 22, 55, 80)),
            Sum.inr (false, s45Deg2 17 60 42 7),
            Sum.inr (false, s45Deg2 55 25 63 63),
            Sum.inl ([(1, 0x2900380036002200430046000b002d), (3, 0x2b0050)], (65, 72, 32, 24)),
            Sum.inr (false, s45Deg2 82 53 23 78),
            Sum.inr (false, s45Deg2 79 25 37 76),
            Sum.inl ([(3, 0x39004c), (4, 59)], (79, 78, 29, 24)),
            Sum.inr (true, s45Deg1 2 78),
            Sum.inr (false, s45Deg2 70 10 71 59),
            Sum.inl ([(0, 0x5100070031004d004e003e004100480040004b002a001800420006003a004d), (0,
              0xc00300009002600520001004d001a001300370040001b001000110032000c), (0,
              0x41001800130047002e00240029002e002a0001000d0043003e0008003c0004), (2,
              0x320029004d0010), (3, 0x51000d)], (65, 72, 21, 73)),
            Sum.inr (false, s45Deg2 82 53 29 25),
            Sum.inr (false, s45Deg2 74 19 34 66),
            Sum.inl ([(1, 0xb00290043004e00330028003b0017), (3, 0x320006)], (0, 22, 62, 79)),
            Sum.inr (false, s45Deg2 17 60 66 44),
            Sum.inr (false, s45Deg2 23 37 4 68),
            Sum.inl ([(0, 0x30026002100340044004d002f00350048003b002f003e0036004f00130018), (0,
              0x460021001b004f002d0014004f00250001004000270007003e003600090041), (2,
              0x4003d00510006), (3, 0x1f0034), (4, 57)], (17, 67, 12, 15)),
            Sum.inr (false, s45Deg2 34 62 40 80),
            Sum.inr (false, s45Deg2 12 38 71 61),
            Sum.inl ([(0, 0x290025001000270050000f0006003c003700130039002e000a004f000e003d), (0,
              0x2d0009004b004c004f004d0044001b0030001b004100290046001f0022000a)], (33, 38, 40, 51)),
            Sum.inr (false, s45Deg1 65 79),
            Sum.inr (false, s45Deg2 25 38 16 70),
            Sum.inl ([(0, 0x1c002f000e004d001c0045003b004300420023003f000f0030001200260023), (4,
              7)], (11, 30, 20, 54)),
            Sum.inr (false, s45Deg2 77 11 64 69),
            Sum.inr (false, s45Deg2 23 3 62 60),
            Sum.inl ([(2, 0x2700340030002f), (3, 0x350012), (4, 74)], (9, 47, 37, 30)),
            Sum.inr (false, s45Deg1 76 11),
            Sum.inr (false, s45Deg2 29 8 74 19),
            Sum.inl ([(0, 0x46000f00420047001a00500004001f00120049000b002e00120019000d0012), (1,
              0x40028003a00250051004c00260005), (2, 0x10003f00440002), (4, 48)], (79, 79, 21, 69)),
            Sum.inr (true, s45Deg1 23 76),
            Sum.inr (false, s45Deg2 41 54 14 72),
            Sum.inl ([(2, 0x29002d00180015), (3, 0x3e004c)], (30, 42, 57, 73)),
            Sum.inr (false, s45Deg2 13 32 30 62),
            Sum.inr (false, s45Deg2 37 56 0 70),
            Sum.inl ([(3, 0x3e003b)], (81, 46, 11, 27)),
            Sum.inr (false, s45Deg2 15 50 59 9),
            Sum.inr (false, s45Deg2 14 30 50 23),
            Sum.inl ([(4, 63)], (4, 78, 76, 2)),
            Sum.inr (false, s45Deg2 70 12 69 9),
            Sum.inr (false, s45Deg2 27 3 13 65),
            Sum.inl ([(4, 34)], (76, 10, 27, 34)),
            Sum.inr (true, s45Deg1 82 5),
            Sum.inr (false, s45Deg2 75 52 26 25),
            Sum.inl ([(0, 0x520039004b0006001e0049001000310016001000150038001d002800350010), (1,
              0x10002e00330047004d0022000a0045), (3, 0x4b0051), (4, 46)], (66, 36, 58, 66))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  exact ⟨hsub_0, hsub_1⟩

end SingmastersConjecture
