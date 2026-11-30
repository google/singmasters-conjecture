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
# Mordell–Weil Sieve Stage 2A S0B21 (Pillar 6)

Proves `sieve45_stage2a_s0_b21` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S0B21`). -/
theorem sieve45_stage2a_s0_b21 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (12600 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0, 1,
      6, 11])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((4 : ℤ) * u 0 +
      (1 : ℤ) * u 1 + (10 : ℤ) * u 2 + (2 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((7561 : ℤ), (7560 : ℤ), (10080 : ℤ), (0 : ℤ)),
      [3, 7]), (((6301 : ℤ), (6300 : ℤ), (2 : ℤ), (6302 : ℤ)), [7,
      11])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (8 : ℤ) * u 1 +
      (4 : ℤ) * u 2 + (3 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) :=
  by
  have hsub_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((-1 : ℤ), (-1 : ℤ), (-1 : ℤ),
      (-1 : ℤ)), [0, 1, 6, 11])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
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
                                (by rw [hv3]; decide) hpt_ex [0, 1, 6, 11] (s45Deg1 2 5)
        ([Sum.inr (false, s45Deg2 79 78 54 59),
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
              0x1a003a001d00090043001d0009000e), (3, 0x180011), (4, 3)], (75, 52, 57, 58)),
            Sum.inr (true, s45Deg1 82 78),
            Sum.inr (false, s45Deg2 76 10 56 49),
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
              0x2f004c002b002d), (4, 40)], (70, 10, 12, 24))]) (by rfl)
              (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hsub_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((7561 : ℤ), (7560 : ℤ), (10080 : ℤ),
      (0 : ℤ)), [3, 7]), (((6301 : ℤ), (6300 : ℤ), (2 : ℤ), (6302 : ℤ)), [7,
      11])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (8 : ℤ) * u 1 +
      (4 : ℤ) * u 2 + (3 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 131 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 131) ≠ 0 := by decide
      have h2 : (2 : ZMod 131) ≠ 0 := by decide
      have : Fact (Nat.Prime 131) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 131) ≠ 0) := ⟨h5⟩
      rcases hArith 131 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 131 hp h2
      rcases hComb.2.2.2.2.2.1 131 12600 169 1 125 121 146 0 ((102, 15, 112, 89))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((125 : ℕ) : ℤ) * u 1 + ((121 : ℕ) : ℤ) * u 2 +
          ((146 : ℕ) : ℤ) * u 3) % (13 : ℤ)) =
          (((1 : ℤ) * u 0 + (8 : ℤ) * u 1 + (4 : ℤ) * u 2 + (3 : ℤ) * u 3) % (13 : ℤ)) := by
        rw [show (((1 : ℕ) : ℤ) * u 0 + ((125 : ℕ) : ℤ) * u 1 + ((121 : ℕ) : ℤ) * u 2 +
            ((146 : ℕ) : ℤ) * u 3) =
          ((1 : ℤ) * u 0 + (8 : ℤ) * u 1 + (4 : ℤ) * u 2 + (3 : ℤ) * u 3) +
            (13 : ℤ) * ((0 : ℤ) * u 0 + (9 : ℤ) * u 1 + (9 : ℤ) * u 2 + (11 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((12600 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 131 105 12600 13 169 1 125 121 146 ((102, 15, 112,
            89)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by
                              rw [hv2]; decide)
                                  (by rw [hv3]; decide) hpt_ex [3, 7] (s45Deg2 50 49 66 71)
          ([Sum.inl ([(3, 0x500072)], (102, 87, 112, 80)),
            Sum.inr (true, s45Deg1 3 25),
            Sum.inr (false, s45Deg2 21 118 10 68),
            Sum.inl ([(0, 0xc008200410012006700060029000a007b005b001c00690004000800570024), (0,
              0x80002000d00040082002d001300340043004a002b004f003f003b00710014), (0,
              0x41005300500079001300550072004f007d005f00690001006100090024005b), (0,
              0xf0020007d00670062007a001900560063001600590039004f00800065006c), (0,
              0x4f0053007d00410030002200580055005e0052007900570031003500320005), (1,
              0x12000100560071004c005c003a0008), (2, 0x3b002e00010075), (4, 79)], (74, 68, 64,
              105)),
            Sum.inr (true, s45Deg1 129 5),
            Sum.inr (false, s45Deg2 35 116 52 47),
            Sum.inl ([(0, 0x1000570051004d00280035001f004a00620053003600140031002800730014), (0,
              0x63003a002c003c007e004b0054006800740057007d0006007d00620036000d), (1,
              0x460010006a00690018007300300001), (2, 0x44002c000b000b)], (68, 49, 43, 27)),
            Sum.inr (false, s45Deg1 50 44),
            Sum.inr (false, s45Deg2 43 112 130 66),
            Sum.inl ([(0, 0xc0007006e002a004b0018003b001e0012001d0029002d006e002b0059006d), (2,
              0x190076007e0072), (3, 0x410036), (4, 40)], (111, 98, 129, 105))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 131 105 12600 13 169 1 125 121 146 ((102, 15, 112,
            89)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by
                              rw [hv2]; decide)
                                  (by rw [hv3]; decide) hpt_ex [7, 11] (s45Deg2 36 68 29 63)
          ([Sum.inl ([(2, 0x44002c000b000b)], (68, 49, 43, 27)),
            Sum.inr (false, s45Deg1 50 44),
            Sum.inr (false, s45Deg2 43 112 130 66),
            Sum.inl ([(0, 0xc0007006e002a004b0018003b001e0012001d0029002d006e002b0059006d), (1,
              0x4800280041003600190076007e0072), (3, 0x500072)], (102, 87, 112, 80)),
            Sum.inr (true, s45Deg1 3 25),
            Sum.inr (false, s45Deg2 21 118 10 68),
            Sum.inl ([(0, 0xc008200410012006700060029000a007b005b001c00690004000800570024), (0,
              0x80002000d00040082002d001300340043004a002b004f003f003b00710014), (0,
              0x41005300500079001300550072004f007d005f00690001006100090024005b), (0,
              0xf0020007d00670062007a001900560063001600590039004f00800065006c), (0,
              0x4f0053007d00410030002200580055005e0052007900570031003500320005), (1,
              0x12000100560071004c005c003a0008), (2, 0x3b002e00010075), (4, 79)], (74, 68, 64,
              105)),
            Sum.inr (true, s45Deg1 129 5),
            Sum.inr (false, s45Deg2 35 116 52 47),
            Sum.inl ([(0, 0x1000570051004d00280035001f004a00620053003600140031002800730014), (0,
              0x63003a002c003c007e004b0054006800740057007d0006007d00620036000d), (2,
              0x18007300300001), (3, 0x6a0069), (4, 16)], (33, 90, 43, 90))]) (by rfl)
              (by rw [hv0, hv1, hv2, hv3]; rfl)
  exact ⟨hsub_0, hsub_1⟩

end SingmastersConjecture
