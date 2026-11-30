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
# Mordell–Weil Sieve Stage 2A S4B1 (Pillar 6)

Proves `sieve45_stage2a_s4_b1` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S4B1`). -/
theorem sieve45_stage2a_s4_b1 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (91891800 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0, 1]),
      (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0, 1]),
      (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0, 1]),
      (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0, 1]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]),
      (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0, 1]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)),
      [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((0 : ℤ) * u 0 + (0 : ℤ) * u 1 +
      (0 : ℤ) * u 2 + (1 : ℤ) * u 3) % (2 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)),
      [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (0 : ℤ) * u 1 +
      (0 : ℤ) * u 2 + (0 : ℤ) * u 3) % (2 : ℤ)).toNat) = true) :=
  by
  have hsub_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0, 1]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)),
      [0, 1]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)),
      [0, 1]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0, 1]), (((1 : ℤ), (1 : ℤ), (1 : ℤ),
      (1 : ℤ)), [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0, 1]), (((1 : ℤ), (0 : ℤ),
      (2 : ℤ), (2 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((0 : ℤ) * u 0 + (0 : ℤ) * u 1 + (0 : ℤ) * u 2 +
      (1 : ℤ) * u 3) % (2 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 61 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 61) ≠ 0 := by decide
      have h2 : (2 : ZMod 61) ≠ 0 := by decide
      have : Fact (Nat.Prime 61) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 61) ≠ 0) := ⟨h5⟩
      rcases hArith 61 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 61 hp h2
      rcases hComb.2.2.2.2.2.1 61 91891800 74 60 36 40 1 3 ((32, 28, 40, 26))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((60 : ℕ) : ℤ) * u 0 + ((36 : ℕ) : ℤ) * u 1 + ((40 : ℕ) : ℤ) * u 2 +
          ((1 : ℕ) : ℤ) * u 3) % (2 : ℤ)) =
          (((0 : ℤ) * u 0 + (0 : ℤ) * u 1 + (0 : ℤ) * u 2 + (1 : ℤ) * u 3) % (2 : ℤ)) := by
        rw [show (((60 : ℕ) : ℤ) * u 0 + ((36 : ℕ) : ℤ) * u 1 + ((40 : ℕ) : ℤ) * u 2 +
            ((1 : ℕ) : ℤ) * u 3) =
          ((0 : ℤ) * u 0 + (0 : ℤ) * u 1 + (0 : ℤ) * u 2 + (1 : ℤ) * u 3) +
            (2 : ℤ) * ((30 : ℤ) * u 0 + (18 : ℤ) * u 1 + (20 : ℤ) * u 2 + (0 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((91891800 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 61 49 91891800 2 74 60 36 40 1 ((32, 28, 40, 26)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 1] (s45Deg1 59 5)
          ([Sum.inr (false, s45Deg2 28 51 36 25),
            Sum.inl ([(3, 0x3a0004)], (4, 56, 14, 42)),
            Sum.inr (false, s45Deg2 38 43 6 2),
            Sum.inr (false, s45Deg2 30 28 24 60),
            Sum.inl ([(1, 0x1900110033003b00300033001c0022)], (5, 52, 53, 54)),
            Sum.inr (false, s45Deg2 32 28 50 16),
            Sum.inr (false, s45Deg2 59 1 58 8),
            Sum.inr (false, s45Deg2 56 44 7 11),
            Sum.inl ([(1, 0x1d001a0002000b0037001c0027000e)], (22, 55, 14, 23)),
            Sum.inr (true, s45Deg1 29 58),
            Sum.inr (false, s45Deg2 17 41 24 8),
            Sum.inl ([(1, 0x6002c0022000d0030000a00040009), (2, 0x100110028003c), (4, 10)], (23,
              37, 51, 5)),
            Sum.inr (false, s45Deg2 57 60 49 18),
            Sum.inr (false, s45Deg2 46 39 50 31),
            Sum.inl ([(0, 0x32000500370025001100240026001f003000330033002a0005002a001c0034), (0,
              0x3a0031000e002a0002000300320007002f000b00130009002f002a00190008)], (2, 59, 36, 22))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 61 49 91891800 2 74 60 36 40 1 ((32, 28, 40, 26)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 59 56)
          ([Sum.inr (false, s45Deg2 2 59 25 39),
            Sum.inl ([(0, 0x8002a0031000900030034000a003800120033000f001c00380010003c003a), (0,
              0x38001c00190030001000200025000e0035003200270025001e000b00340028), (4, 40)], (57, 60,
              12, 43)),
            Sum.inr (false, s45Deg2 23 37 10 56),
            Sum.inr (false, s45Deg2 44 2 12 7),
            Sum.inl ([(1, 0x1000190026001200100037001d0029), (2, 0x2f002d0036002a)], (17, 41, 37,
              53)),
            Sum.inr (false, s45Deg1 29 3),
            Sum.inr (false, s45Deg2 22 55 47 38),
            Sum.inl ([(1, 0x24003c003500360018001a0037001f), (4, 15)], (59, 1, 3, 53)),
            Sum.inr (false, s45Deg2 32 28 11 45),
            Sum.inr (false, s45Deg2 5 52 8 7),
            Sum.inr (false, s45Deg2 53 42 12 35),
            Sum.inl ([(1, 0x5002400350015000e0023002c0023)], (38, 43, 55, 59)),
            Sum.inr (false, s45Deg2 4 56 47 19),
            Sum.inr (false, s45Deg2 2 16 24 39),
            Sum.inl ([(4, 52)], (28, 51, 25, 36))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 61 49 91891800 2 74 60 36 40 1 ((32, 28, 40, 26)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 60 5)
          ([Sum.inr (false, s45Deg2 1 24 14 40),
            Sum.inl ([(2, 0x3b003700180021)], (45, 15, 36, 20)),
            Sum.inr (false, s45Deg2 18 54 31 34),
            Sum.inr (false, s45Deg2 47 17 31 37),
            Sum.inl ([(0, 0x23001c0031002f00130008003100270016001200380029001e001600380033), (0,
              0x170035000e0020000a00140024002900220034000b00310008003b00010030), (2,
              0x1600300036001e), (4, 55)], (39, 15, 49, 44)),
            Sum.inr (false, s45Deg2 5 55 19 47),
            Sum.inr (false, s45Deg2 43 21 2 9),
            Sum.inl ([(0, 0x70021001f0005000d002100060031001e0033001f002b001300160022000b), (1,
              0x3001600220004002a003500250030), (3, 0x31002e), (4, 34)], (14, 28, 47, 26))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 61 49 91891800 2 74 60 36 40 1 ((32, 28, 40, 26)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 60 56)
          ([Sum.inr (false, s45Deg2 14 28 14 35),
            Sum.inl ([(0, 0x160029001f0015001c0013002800250038003a000500310031001000190022), (1,
              0x40008001c001800150031001f002b), (2, 0x3300230001002a)], (5, 55, 42, 14)),
            Sum.inr (false, s45Deg2 39 15 12 17),
            Sum.inr (false, s45Deg2 12 55 35 13),
            Sum.inl ([(0, 0x400020038000c0027000f0005002600110001000700330002000700240039), (0,
              0x310024000b00040003000d001700140034002900360032002f001000110017), (2,
              0x370013002e0011), (4, 57)], (18, 54, 30, 27)),
            Sum.inr (false, s45Deg2 45 15 25 41),
            Sum.inr (false, s45Deg2 49 39 41 58),
            Sum.inl ([(3, 0x2b0020), (4, 40)], (1, 24, 47, 21))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 61 49 91891800 2 74 60 36 40 1 ((32, 28, 40, 26)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 1] (s45Deg1 0 5)
          ([Sum.inr (false, s45Deg2 51 60 22 11),
            Sum.inl ([(0, 0x350036001d00220003001100180034002c00200017001f0031002900190036), (1,
              0x6000a00340032001f000d0013002d), (2, 0x1600230029003b), (3, 0x390031), (4, 40)],
              (19, 29, 33, 50)),
            Sum.inr (true, s45Deg1 32 23),
            Sum.inr (false, s45Deg2 12 6 41 57),
            Sum.inl ([(0, 0x1c00140033001f00080009002f00090038003700170030001900380037001d), (0,
              0x12003600050007001a002e003c000e0039000d0029002c001b0001002c001f), (2,
              0x5002800340012), (3, 0x310030), (4, 34)], (49, 54, 0, 33))]) (by rfl)
              (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 61 49 91891800 2 74 60 36 40 1 ((32, 28, 40, 26)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 56)
          ([Sum.inr (false, s45Deg2 49 54 0 28),
            Sum.inl ([(0, 0x2a000400290027002b0026003a0015002300260016001a001b000d00090022), (0,
              0x220009003900190020002100350034001a00120035003c003000060003000f), (2,
              0x1b003000080011), (3, 0x3b000c), (4, 24)], (12, 6, 20, 4)),
            Sum.inr (false, s45Deg1 32 38),
            Sum.inr (false, s45Deg2 19 29 28 11),
            Sum.inl ([(0, 0x1e000e000f0027001500230031003b00120007000e0036000d002f002d0006), (1,
              0x21003c001a00170039002e000b0008), (2, 0x4000200210032), (3, 0x270001), (4, 44)],
              (51, 60, 39, 50))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 61 49 91891800 2 74 60 36 40 1 ((32, 28, 40, 26)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 1] (s45Deg1 1 5)
          ([Sum.inr (false, s45Deg2 15 8 12 28),
            Sum.inl ([(1, 0x90009003400210005002c00030024), (4, 13)], (31, 29, 48, 8)),
            Sum.inr (false, s45Deg2 4 19 10 12),
            Sum.inr (false, s45Deg2 6 34 43 18),
            Sum.inl ([(1, 0x2c0027000e000800030021000b0029), (3, 0x3a0011)], (3, 47, 7, 0)),
            Sum.inr (false, s45Deg2 30 30 26 40),
            Sum.inr (false, s45Deg2 40 47 53 49),
            Sum.inl ([(1, 0x1400380035003c001b001f0010001a), (2, 0x3002b00200039)], (49, 40, 10,
              38)),
            Sum.inr (false, s45Deg2 15 45 29 37),
            Sum.inr (false, s45Deg2 21 1 29 36),
            Sum.inl ([(1, 0x2a002b000e00180003000d002c000d), (2, 0xd000900300013)], (3, 47, 41,
              24)),
            Sum.inr (false, s45Deg2 30 30 1 4),
            Sum.inr (false, s45Deg2 37 38 35 25),
            Sum.inl ([(2, 0x120002002b0006), (3, 0x160033), (4, 7)], (1, 59, 17, 39)),
            Sum.inr (false, s45Deg2 35 5 36 16),
            Sum.inr (false, s45Deg2 14 12 51 30),
            Sum.inl ([(1, 0x1e002c000800290031000b00150014), (3, 0x37001c), (4, 1)], (48, 1, 7,
              55)),
            Sum.inr (true, s45Deg1 28 13)]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 61 49 91891800 2 74 60 36 40 1 ((32, 28, 40, 26)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 1] (s45Deg1 1 56)
          ([Sum.inr (true, s45Deg1 28 48),
            Sum.inr (false, s45Deg2 48 1 54 6),
            Sum.inl ([(1, 0x29002900120023003b001700110004), (2, 0x34003c0023000b)], (35, 5, 25,
              45)),
            Sum.inr (false, s45Deg2 1 59 44 22),
            Sum.inr (false, s45Deg2 47 2 4 30),
            Sum.inl ([(2, 0x1d002800260031), (3, 0x20035), (4, 56)], (30, 30, 60, 57)),
            Sum.inr (false, s45Deg2 3 47 20 37),
            Sum.inr (false, s45Deg2 27 48 56 47),
            Sum.inl ([(1, 0x2d0002000d000a002a0003000e003c), (2, 0x1b003c001e0010)], (15, 45, 32,
              24)),
            Sum.inr (false, s45Deg2 49 40 51 23),
            Sum.inr (false, s45Deg2 24 46 43 18),
            Sum.inl ([(1, 0xf0024002300270027000100280011), (2, 0x18001500290023)], (30, 30, 35,
              21)),
            Sum.inr (false, s45Deg2 3 47 54 0),
            Sum.inr (false, s45Deg2 58 12 15 15),
            Sum.inl ([(1, 0x60007003a00020031003400250032), (3, 0x1c0004)], (4, 19, 51, 49)),
            Sum.inr (false, s45Deg2 31 29 13 53),
            Sum.inr (false, s45Deg2 59 35 48 31),
            Sum.inl ([(1, 0x30000f0020000f0020000c00380001)], (15, 8, 49, 33))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 61 49 91891800 2 74 60 36 40 1 ((32, 28, 40, 26)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 56)
          ([Sum.inr (false, s45Deg2 53 20 52 29),
            Sum.inl ([(0, 0x30002a000f0006001c000a003a001b001200190014001c0035000d003c0034), (0,
              0x3a0029002f00190030003400030035002d000e003b0017001d001d0018000d), (1,
              0x27000c001c0019001b00340033001f), (4, 31)], (17, 8, 1, 35)),
            Sum.inr (false, s45Deg1 24 7),
            Sum.inr (false, s45Deg2 58 7 55 31),
            Sum.inl ([(4, 35)], (54, 22, 15, 20)),
            Sum.inr (false, s45Deg2 20 40 58 8),
            Sum.inr (false, s45Deg2 13 7 10 44),
            Sum.inl ([(0, 0x5000100200022000d000c000d0032001b002e002200280029002e0031003b), (1,
              0x2f0027001b002a0011000c00380034), (3, 0x80029)], (28, 2, 18, 5))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 61 49 91891800 2 74 60 36 40 1 ((32, 28, 40, 26)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 1] (s45Deg1 2 5)
          ([Sum.inr (false, s45Deg2 28 2 43 56),
            Sum.inl ([(0, 0x3c00090009001f001000190030003c003c001100010016002d001400030002), (1,
              0xc00340033002d00090013001a0013), (3, 0x250038), (4, 54)], (20, 40, 3, 53)),
            Sum.inr (false, s45Deg2 54 22 46 41),
            Sum.inr (false, s45Deg2 58 7 6 30),
            Sum.inr (true, s45Deg1 24 54),
            Sum.inr (false, s45Deg2 17 8 60 26),
            Sum.inl ([(0, 0x2900340016003000300039001b003700370029001b002a001e0030002f0021), (0,
              0x2900080007000b000c002e0016003c000700350006001d0017000d00380028), (1,
              0x2700340012001a000300130028001b), (4, 3)], (53, 20, 9, 32))]) (by rfl)
              (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 61 49 91891800 2 74 60 36 40 1 ((32, 28, 40, 26)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 3 25)
          ([Sum.inr (false, s45Deg2 20 50 31 37),
            Sum.inl ([(0, 0x300015001400010003003700240039001b000f002c003200330009000e0035), (0,
              0x32001e00170027003a0035003000060017002d0018001b001e001f00390020), (1,
              0x22000100390027002e0007003a0010)], (26, 34, 29, 27)),
            Sum.inr (false, s45Deg2 60 37 49 18),
            Sum.inr (false, s45Deg2 51 36 60 43),
            Sum.inl ([(0, 0x2c0038003b0033002f001e002d002f0029003c0030000b001e002000180003), (3,
              0x39001e)], (42, 53, 25, 45)),
            Sum.inr (false, s45Deg2 8 52 49 17),
            Sum.inr (false, s45Deg2 1 0 0 5),
            Sum.inl ([(1, 0x31001b0033001d00390032002f0006), (3, 0x270024)], (12, 59, 23, 31))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hsub_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)),
      [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (0 : ℤ) * u 1 +
      (0 : ℤ) * u 2 + (0 : ℤ) * u 3) % (2 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 25343 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 25343) ≠ 0 := by decide
      have h2 : (2 : ZMod 25343) ≠ 0 := by decide
      have : Fact (Nat.Prime 25343) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 25343) ≠ 0) := ⟨h5⟩
      rcases hArith 25343 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 25343 hp h2
      rcases hComb.2.2.2.2.2.1 25343 91891800 2252 1 1660 1048 884 0 ((6748, 1951, 25055, 25121))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((1660 : ℕ) : ℤ) * u 1 + ((1048 : ℕ) : ℤ) * u 2 +
          ((884 : ℕ) : ℤ) * u 3) % (2 : ℤ)) =
          (((1 : ℤ) * u 0 + (0 : ℤ) * u 1 + (0 : ℤ) * u 2 + (0 : ℤ) * u 3) % (2 : ℤ)) := by
        rw [show (((1 : ℕ) : ℤ) * u 0 + ((1660 : ℕ) : ℤ) * u 1 + ((1048 : ℕ) : ℤ) * u 2 +
            ((884 : ℕ) : ℤ) * u 3) =
          ((1 : ℤ) * u 0 + (0 : ℤ) * u 1 + (0 : ℤ) * u 2 + (0 : ℤ) * u 3) +
            (2 : ℤ) * ((0 : ℤ) * u 0 + (830 : ℤ) * u 1 + (524 : ℤ) * u 2 + (442 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((91891800 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 25343 15206 91891800 2 2252 1 1660 1048 884 ((6748, 1951, 25055,
            25121)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 5)
          ([Sum.inr (false, s45Deg2 1658 7119 22220 7539),
            Sum.inl ([(0, 0x3abf056643433c721051534e549034434f79371e143a4b9a5e1a02f95f532b3b), (0,
              0x6af277c435d3e2511cf32e6390517a639013f071dfa60a6454c2a98223d2c91), (0,
              0x518e160b50865580557260de1348434d4cd4024f2c55610059d151c1079011fe), (0,
              0x59bf0e372afc522e24f44ce357350f383e3b1e0d384c51ee0196256334eb2686), (0,
              0x29d051084e5a219f0e1c42ba3c2c45f31a804f6a286f3675265e22c73c114226), (0,
              0x38eb0c2954075c8d420650fd16593e9c00df40e328e200c35d3d020f543c4531), (0,
              0x38fb46154b6a34ae5112278c210546581fa04ea4119e090613c616c903d3349e), (0,
              0x489f3f7861b119e354983e774de536474d3f2cc23fe45afb141d155f36d219d1), (0,
              0x4d9c2a1c59b520cd4f1c52820dbe4ac84a0d27b958bb2e185efb4cab21b716ab), (0,
              0x61e202a604737c04a0d28be0c644b9c0f964d6820795d0d5d0e42cc5c0a60c6), (0,
              0x3f40382d37273e0811f1230826bd306c1e2518d90ca9018c0fbe0f7442b25c35), (0,
              0x22b46d1212454a72e590960323e021b57920ab2105222e6452c60325e92318a), (0,
              0xa7650bd615a3703260716bd3b971d5241f859ef2da355320b583d9328865656), (0,
              0x1bef62ab0afc29781e1f5c685b3456ce039f0e8e3338298d5bbc0333294f57a1), (0,
              0x5ddd50804f0335692f822c4860110bd348881a3632771862506e51691d582e76), (0,
              0x1e714478232b5f5c384c2230350f10e448bb49033b2124f758e14e58580e5155)], (8543, 16549,
              22720, 7919)),
            Sum.inl ([(0, 0xfbb57ec22a41c6d12b930e343c017c6285a1d7c058609eb0cae34705f43010b), (0,
              0x5cbe61b01d4448002b7818703e5d36b75aa14eef52253bf6023f1420421e0d16), (0,
              0x403f5d4a2fa046dc0d2d2e60185304345a1a3076165341b7463c1d491a6f486c), (0,
              0x4a4a0bf821c72ffd4e3013dc30120de3072e589430e53d4a32ab563e4b630528), (0,
              0xb8a5fea5c61352c3d3549d058d44edd2ed55759113b1bd3233b1af339ba0654), (0,
              0x5b6c0e8412d5385d5fd3567d0c1d62be5aaf5c61344b3c55357d49f548f62a50), (0,
              0x560923a115ba43004fbe402246342ff403b81c91364c2f0938a6050b24352527), (0,
              0x8e026f626452cb44408160b17fd0e3033bc0d42597f320d44cd04eb3b5b3186), (0,
              0xdc90680282135f730655e493403150c231662b0287745b34f4527ff4a953f25), (0,
              0x3f8932500f0d1a6c50c44ea900ee4bea5fd349b62f4e2093256c4c954387247c), (0,
              0x613a30553ba00ec860e84e833da93ce5021a37d5156361de4ddf359a06654dc6), (0,
              0x67507e65fb5292a49f318f4050a4188247a59df586107a64f6455a928c804dd), (0,
              0x49f9093144e24e524c540e5b56a503445b803424408c0925213556d42bf94c7e), (0,
              0x450b1dfe2d0b27c5313039b1163717ec44fb5d7f0464151a455c51a802c80cb3), (0,
              0x52fa0b09270452865a4f444450ad0a0a23aa61d605ec59d201d44bda2d684ea8), (0,
              0xf6757283c160e6754175dd32c5116f1616e0bc24e12216a40221afc0c7c16e4)], (15502, 22583,
              16791, 17413)),
            Sum.inl ([(0, 0x47784b8a0c475666141603c51f00386b1878083d62a12b023b4f5014237d50e3), (0,
              0x41750a6e23ce45dc39b1363d14ca23894435173d07581fb3556425e045860b2d), (0,
              0x1f9754a40b323c0b3e633c1e13be2fb3057d29903fed58441e2362e32943344c), (0,
              0x35310cee0878450847e25b8f6062137801de3268179610a6483252f03825492b), (0,
              0x571b59082b11537d35ab54295f721f8b0f4442855cfc19ee46c336b20b210837), (0,
              0x234f32b115991a1a4484459b61f3378c4dc703dc0bda4a1262b207cc56f21dae), (0,
              0x4f611b5637b30e69042e42622e4c512b30a4152d4bfe37e860e2092144060939), (0,
              0x4bc55323c2108f748661f5e4f4e329648e1492d2f8749de4e9d2cda146740f1), (0,
              0x2674370a2f2900bb1cac05d8586400db3c745be254445874389e49e54bce47bd), (0,
              0x22c418fc2958297d20f1124c2fd209cf5e4e429303fa5d22068361f11838274a), (0,
              0x3118518a33e414965ace3c53270c145d52cd287c282a38fc03fc1e1d1b584f0d), (0,
              0x61471f423db4419d224d40fe1234217e2918127b05425b9407f443c80ec83f3d), (0,
              0x2bfd218b5d3b0fbc320c1b5c0f512b9f2ba0511412f75b6418e83e913b4c0c47), (0,
              0x206c25cc2c984f2a51fa2063172c2fcf5c4a231a61f642ea524a299c235e48df), (0,
              0xeee322e426c5ae22e04494c48f26265598b06c336c1578743ea25e33ae12860), (0,
              0x128521a94a8a5a0e23c600ac27063c1a3f594a451508605d46a90a3f4971369e)], (8619, 12167,
              2932, 12802)),
            Sum.inl ([(0, 0xbc64883066f127f26bd0017577131e20e1f13ca17de2b2840f30837324c1736), (0,
              0x35561dea592035cf1a7f2d502f754c6d36db4f4403df25aa3949243157d42ef5), (0,
              0x5441041f1db1081551e650961319214f3641064d30b3182d4d0a483d0ab96194), (0,
              0x1b6a0ed03a622bba36cc02473f4221c31a692657442300555bc133690c5f2372), (0,
              0x33963143382b342609441be8031f5d1317e51e69565c1ff62a4e597929551d6d), (0,
              0x560849fd360b1e5e1a8a4e0c42f51c1911d5199c187b36192df94adf03cc5e9d), (0,
              0x452224bf10fb432f5a880783416d272233472e4954ad22fc39d04d432b2a56d3), (0,
              0x502f5cf2408a0a483d55196a143118ba5e0520ae2e155c224f3552bb01f31b01), (0,
              0x5a2025d14c2f0cdf454c61f3314011d22a250c2e0478545e01432ab7138b4730), (0,
              0x26da4f02176a061d209b36e212a018434a0160b661d1204d1dab5e6e0d890681), (0,
              0x2b0f0299135232ec57614a5304bc50611dc42ff0608229311525401324e9587c), (0,
              0x264a5228b112ee0fae244262b10a7e3b7642e22c823b40536e5e22561226b6), (0,
              0x49c50d7e454c3dd150fa1bdd02de4e1156e4460a4f4419f919f5433b01c13641), (0,
              0x60585bec092213b102ee2e2e123c302c09c206b723383df2185236690ee745a9), (0,
              0x28f74665290e4f010c6136c24bca4a342ac20f490f720c5f401659e61cf0569d), (0,
              0x2c8402f436713a54083c5ceb61142008304917b721c84024373c3e7c416643bb)], (1535, 7376,
              13455, 10500)),
            Sum.inl ([(0, 0x7a821ac4a803287224862553df52c7a61163f6b5486607f1a803eed4ec514b4), (0,
              0x3ce63f3152cb3102197d07e5457c21840ff0290c37f9157d0d883c6b164b1648), (0,
              0x1361050015a1037c5bab11a00f7d5dc437652f9850ca3b86587a17ce2e961b6f), (0,
              0x4050e7d2f402c561de9038a2f724df44850443151043b0556ac30b553405d14), (0,
              0x32cb2b424b5816db113609aa57b921a057a74ad915180b3710851cc404df53af), (0,
              0xbfa501761a62df20e8d50891a0c130061010789217c41654a5e06a44f3816ea), (0,
              0x33be4ec6000532e60fde03b050e06275140419a20e2f18f31de6417832782611), (0,
              0x514e4c6843ea4cc004930dc647c929dd305614c359590c2706da3c7b211f5948), (0,
              0x2aec28482a01462a3066338424d404194f194477528c5fe248050e83548222c6), (0,
              0x361e215932044b2e2cc802ce0ed34cda1c1b0d896222403c20380c5e32b660a6), (0,
              0x120907b94ca2431a34e622aa533641b13a47082e437a3afc4dc528023bed0888), (0,
              0x9f3415062e6190359360a9020b2562c304c1890455123ec5d0d28243434584c), (0,
              0x526c28bc267232ee42753f1a24f919f95e0d4fbd521e4b1906920e043b17043d), (0,
              0x28920088050e32ed430f44a243e83ed70c2340b53f060d3e384f17d75f763d0c), (0,
              0x308c1cd7257d13b43bce1a790c242ac659bf21e559665d051f90238a171944d1), (0,
              0x412d140b2b58336d4c5e46b2612413f9066b14e40f6451f6105e3c885a7e1a1a)], (18630, 24187,
              15516, 21683)),
            Sum.inl ([(0, 0xb38491a19c2411937954e5a03005e8b1df249f4108f10ab5305140312444264), (0,
              0x4e3339c5d514bb72e6d130c2af13e98255500c006ac46840e1c124c5c641f67), (0,
              0x54040ae7441d38e0370a20d63fc5220d494a4fbf173742b939e209f538a734ea), (0,
              0x15b303a40794311b029430c1418a4fed591b2099196f12803c34411b51db18c9), (0,
              0x4d6c5bf03cc91dc50b0c5d9f32d321a33c9012d61a335e54084b5fa4037d125f), (0,
              0x98d45720893483f314124e72ff501b550ae187f5001597f16fa2fbb1fcf36b9), (0,
              0x3d5c3fe437ad512b4bda4f1b54652689262130a92d9a1083445e62a921810c5a), (0,
              0x2a06278129c344722b54355f4fb30afc58a25644362d21d2280d61ac20d92ecd), (0,
              0x566955791259255650b315182ae85dd809dc4cc63bdd3c1e3b301ad61bc444d8), (0,
              0x23e539442a525742233e16715cce340b0dfb464f1b0f3529176b1ecd58a64be4), (0,
              0xa1d40772acb3d3e4fa93e8237da1a5c598303840dc839a9501c3c19157e16ff), (0,
              0x4f5b424b4aae55832e5d473451b80c7f43ba18f629e90abe5a725f7d487c5381), (0,
              0x1e100f0203c51aea3b341bee1ea214d221fb5ae405ce62ab309c46ed2c0f4e05), (0,
              0x584e1c5b21a015e82d521212287533770a1a41f33bbe27e401924f055dcd3a91), (0,
              0xfa82a0539ec38ad17122de249053db008000e38159442c607c92ed354452e09), (0,
              0x603617fe472443ec251b3186601621aa2eb041904c5e4c4e52dc2089157c370d)], (8907, 1630,
              15523, 5932)),
            Sum.inl ([(0, 0x3072434c522a5d8a58ba531144365acc0d1c5ab703df2dc00bc921ad2d0f1869), (0,
              0x56532e1046e0113010bb61d8426e13a7334061374c3d0ace21f54334454d33df), (0,
              0x6209302e552b028528a321501ed75204298d3c9d5108272f043b101d62ce44b0), (0,
              0x8f1393612301bc836363e6b4057362710082692042d52085bcc51c537371121), (0,
              0x499647e756403cf243e30c984841366e4d5326085dbc4c79322a0a7b0bcc055d), (0,
              0x5374c92592354a00f590fb329b2041111a317ee32de5d972fb742b44f5f35a2), (0,
              0x24cb417213bd22e7527e40282c34013e224462ab3ff103ea31e9530212393016), (0,
              0x3bc114b152f34ccf13383b1611c719263ba65f633e06390a1ce92a33190502f5), (0,
              0x46d038ab4dd422f51663599e5f6d0ad743d43bd214c2014a3313386d0e6d1c82), (0,
              0x2ef90f8552cd5e3220312b561a6603902fa93cad42593eca0bf2165038631f50), (0,
              0x692231306ab4c8339c34b731c943d5e36515fec39ff275b313652f32fb43d0e), (0,
              0x5a5d538228f21f52287262571a8c540619ad1319212a5f5b288c145e136a4789), (0,
              0x35248141410173a58dc4ddd111d148d2161428f0ded320015ca1714160d41cc), (0,
              0x525757392da21e0426ef1b05545653b501300ed45751228618c7141e253a2609), (0,
              0x21403c730bae14361e1c493e14591a9d4c4823bb17550446100f4c15325e0680), (0,
              0xf28273a10152b405f70122d277d34b452fb0e5f1ba508e808c3095c5b2e237b)], (15887, 2889,
              25277, 14118)),
            Sum.inl ([(0, 0x1d3e0d2913be2fe10bd40b5626595a3e17f71e24292b13962a0e2d891e9f6076), (0,
              0x387f3e72536e601643ad32a43f85437911de6141456538b03d7906f93b6c5e46), (0,
              0x47dc08a95eff4c5c15de47d944e656152c3716622dfc1f0f09be2bf858700eaf), (0,
              0x4e3f3113222f58c020d102ea62e839a000c1324519d83e4349b51ec108af1860), (0,
              0x34744ffa43035e5942a120b71a0327c54c4c4d1359554f81566d1c6144902f3a), (0,
              0x599b38dd15170297556a0be149d339a1626f18f60a4740fd120a06083d741bdb), (0,
              0x1df22cfe383958465e564e68224c16af55d00d403137524b62085939276100da), (0,
              0x541b3fb743392e395de52bb94a2560cb400631704c2c24a4230a471541f707c3), (0,
              0x143a5a73227a3f4b482c0bfb3ebb3dc235f1114b18b7004e07f20f4e560560e5), (0,
              0x5fa85f964a9a24913f825d825c622d773b3f4da1145b18183df23eda021c0908), (0,
              0x38545f80363f1ee6099047b00af438302f0a4aa01dfd0f6407e10dab5c2f5a65), (0,
              0x50ca1da61abc5e2b4873518b49f90f4d38c71a8f01bc088a5d41495344761165), (0,
              0x46b857512b2108b1139947550c34624018905cfe50a44030503a2e7556a85cba), (0,
              0xb923ad45b3c2e570f94519350603cb522cf01363d5d15ad4e3b40a60c3f3dcf), (0,
              0x33c03221a821bd50b83198f0c5e247123c4281b41d6249f3833476d553e5a86), (0,
              0x603f5a0a0f6902410dd8587d513d587447cb3f44347801b220c730af1eea47f0)], (8876, 18365,
              18675, 9996)),
            Sum.inl ([(0, 0x26710b7b37701e7933753446620909000b9301d412d237393843549e01891975), (0,
              0x4c73133f59cf4805254a617702da534452230c5c2dd804782b8653c30165526f), (0,
              0x3e3f4a09474c55a1031710e6422749f70d1c03b5277c050c3462606752aa5d1d), (0,
              0x4dd22d62c351ce03f0556b546dc4a32194817351b543d5514cb35b759dc5066), (0,
              0x5d4720b73367564f620462b6105e61e0113460922f9358963eec3bf915a74339), (0,
              0x45591ee456f65bf9273057541a6c61fa4c3513ba219b20193fc744e73d1028ed), (0,
              0x22da0e21372c451c21e14e992a0a376724cb01284b001b2a37f637e95aff56d6), (0,
              0xa3d2344144f36fa5900470e32775cb323112878142d06b10f07265162202f57), (0,
              0x4a37240d11621d2a3e0c537a128f5ca643172cf008514887443453db06f72fcd), (0,
              0x29d201091fef1ab40be605cf1a6e08430fb438904596077422903ff932b615ba), (0,
              0x300d6129419b0fb6216640c744ef41df0abe3a0736be3f313e611e844a8653ae), (0,
              0x764b4529522dce61dd1442281e0ddf35b0611938fa196c51290fd4376d2f79), (1,
              0x3bd5159e0bfa242c2d0d60a4577312a3), (3, 0x188f38d6)], (20787, 6826, 12738, 2756))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 25343 15206 91891800 2 2252 1 1660 1048 884 ((6748, 1951, 25055,
            25121)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 5)
          ([Sum.inr (false, s45Deg2 1453 21540 8932 25137),
            Sum.inl ([(0, 0x4aa86218418d5e9e1761295b512b555a0b2050df51d638585efe25c82d7d46bb), (0,
              0x2a9608ed10df048a19b158fa20334c6a55305308001310052aae14f723014c52), (0,
              0xf202cae2eed1b3f40fa1ed725170b9f1cd451484381274c3b0a2872622c5d30), (0,
              0x35213e4c01ae26b301144c0249d60ced39594dd42d1b03c95541100d291d16d4), (0,
              0x4bef335c11074b3120e54ac45c4f227a04443e6b45010b05291e14f90c0358c4), (0,
              0x50404bb8100642e44bc02b6e5d6e24f007c03d2345c8460f241a045b3c841b1a), (0,
              0x39ab4465389d5c782d6e58575c802f040220158923d152542e124fa34ced4115), (0,
              0x51a8033847275a8853cb60b11cb8583a3a6107454bd73fb060eb1d483dd54c82), (0,
              0x4e8d45740d5e2cdd4e97163b4d0855265352383649e516a6139657e943625723), (0,
              0x2cfb2d5416bf60c007f054a118760d85205707cf478a268456df402a4d6b4fa6), (0,
              0x24c324c6441214eb5c4543e8184a10e44895181e5c0344054a922a24243a3574), (0,
              0x4bb50a3625d235936185af63506008e1e3b2c0e1fc339be2bd73f7b5f153211), (0,
              0x247746b501be0b0d59be15d31f5b12b019c3001e60f22bd9185911c41d603fb1), (0,
              0x564239f029414b4b08b256a1115a56792ab04854526132c31b925ac51466026f), (0,
              0x152f5d9b117f4c5d143d3bf32f7e0b0c3df73b3b2f825f781a4434da5a63193a), (0,
              0x3f992974506508010a7b44f3443d219b01e825d127a22aec38d64c7632ed59f3)], (5150, 19162,
              24850, 19483)),
            Sum.inl ([(0, 0x5764343b4f4f1d56058d01330aae0f7b2004491631e201f2425518c94f6b1828), (0,
              0x54413c331d095cb6432d4ba1376209ab40db5b2a306c19902d491bc640ac4db6), (0,
              0x6065527440d75070033b1bd9495f320d136d1e8541c40a7547ea0b63338a0f2c), (0,
              0x1056179936c727a148fe1be943cb436411c2178e346c5da358a351695fc23715), (0,
              0x440901cd2f9e61605ec91f5b03d504da0ba92294157846f555220434272a44b1), (0,
              0xbd34632487710ff0499437853961b73409755100b50343104f914ad147d5a95), (0,
              0x1873345350d96013403a19cf165f044c44204c965de04a915e582e18309c5c76), (0,
              0x444a4f7553ed5849200b0bc62b0125403067397a2066379254c762ee4d2153af), (0,
              0x2f07456e0b170d744f753509433319ff10c945d94e7143802da23fb155730b2e), (0,
              0xbc9599e617d48f63015500f623b2fac25df50893f201de506b807ec611b609a), (0,
              0x4668449e23a4142846ba195e082549ef2d222c0545e93aa415965b942be00b3f), (0,
              0x3f0b3b29093e512039ef5dd139b222cd308541c71eb3370c45b217c45bb042c2), (0,
              0x5a084a593cbb02f82fc134852b100250548e605d1eaf41cc5b6b2ab51da91c84), (0,
              0x282828b529353fde3e7819b703ee24403bcc57142ce44c41545d367061e21608), (0,
              0x109334a81c321a135ced5e8221c4598b53a55c941fa3595313ac1b65333102c7), (0,
              0x26f03c8a10532b0a3e3215f2120319e15cf710cf1cd63c2d58b600be3b8b2403)], (20857, 1500,
              1861, 13607)),
            Sum.inl ([(0, 0x1baf080a5d60500e5d9e540e5ced2460239b515a2a915fcb0ddb2d982ee85433), (0,
              0xe67201315dc10385fc23042025f5cc83bbc08b62c1c4c2912215ad3320e3c0e), (0,
              0x306b2176544f0f0d3afa107f256249bc1b963db13d685c454fc550ae47664270), (0,
              0x5c483f0b095c0740309b4201135e4e142e1707b21a9c0b1e0bf21a522e0162dc), (0,
              0x12b43c94107500c936e55d68461c1cbe17e4611a220c19414b5838261bbd2d03), (0,
              0x24700c064dea348c126521c62ed81479333628113de11fb1193958fe4475575a), (0,
              0x511446975fe4560e401f0bab58115b3e513b21b729aa0e32112a0e4547fc46eb), (0,
              0x2f2c34b804253cab46ab56cf4648144019dc58a65819186b2afc5d6956ff1b9b), (0,
              0xf6a43440c541490342a0523088822973fbc41cb48392e9a084b60620ec90e56), (0,
              0x1cca43c458e00efb561644ba00814bda3f2132870ecb5a8f60ce2f4e4ae40eb6), (0,
              0x604b042533f7549a0d415dbc02cf1b8a1f734235476343960d291b9641d70522), (0,
              0xbf0242a2c1c5248458b50504100380c03b702f75d1c4ff74e3d571422455396), (0,
              0x2ae9171347b827211f031557253218e84c8e3c53292f06cd2b7c57b70dfb03ba), (0,
              0x26c74c5a0bcf615b58a0623b12630ea02dcf4afc1adc06681b1f26ed319c32f3), (0,
              0x13ff2a82596344cd4fc003804b0f50bd5b7e5f8f0b6f17bc39f0563f31ee2816), (0,
              0x2d3d401209011b322aba3f9a417f1b0e27e1280c1d130492068015cd54f756f3)], (19454, 18731,
              7524, 530)),
            Sum.inl ([(0, 0x14a827f65c44597c397c427716ed01f636f30fd256263c04174250e820b24a3d), (0,
              0x5afb15ee07e7096246a6331444b61ae426ce4eec176a18d162855f1115cc02d2), (0,
              0x5043e592cb524e648dd13c721390f5a38365b32375561873bc062f1437f2a02), (0,
              0xef297230e50bfc34853ee006343e055ec808b8423130e057aa5936250d150e), (0,
              0x1d98597260443ace291651334ba112c00e10126f2ceb225e40f158301b2e3be3), (0,
              0x53760eb1101d4bcd3dde27911a5c542e16cb33c23a955e22627e21d04c1d571d), (0,
              0x24f7613e18a9529e47243f760d663e990b9753d950d825a94068263d202b502f), (0,
              0x1193076534a313824803599833a0317f04a127fd47f70b73273830ba414b2c4a), (0,
              0x3ee915591f1151af2219569206a442c45f272d1a291f118c072e0cde3ea42f01), (0,
              0x35ea15b86148339a138714cc3b4c267e2dc34d2b20d9132041725b601fa31487), (0,
              0x12e8568d15eb54864e381f20253d3dd52b1b228408762f4d5cc3157b4df44b32), (0,
              0x3620454957ad48805dee61074f5e61b1345d478b470b3c571b82255522581acc), (0,
              0xb0700535cda1ffa5565284c02e13483455946c110794de642c730d534d76175), (0,
              0x697274c577859da03ab142b52f75bb111ce22f453d861db3fa531df1a0d3ea9), (0,
              0x58bd18b3119828740748491c1b4725005f98462011ca5a3e10d445f11d8b3cea), (0,
              0x1b35441a216228ed4a7006bf23515a270f391cd21e734faa2d5b05a1394104b9)], (18936, 22273,
              20988, 5017)),
            Sum.inl ([(0, 0x2b7f31312d5f06194ab35d024ce343d733e32cf500725d48149e0bab09db39ae), (0,
              0x3feb5eb35b9d3ec70dfc3d9920a759d0021312b840f53c731f3460d21e2b0329), (0,
              0xf8218e61d2f2a3326105939019c0876152100ab293c011c0eb902372084539c), (0,
              0x41af45a00fe90b4c467f447e03e731e729a30435323732b325c128674c095997), (0,
              0x5fbf1be55df3527125d61bb554082336109119ca337f396018983fb4273441e3), (0,
              0x56cc62331a6b4dfc546c591d09993d0455743ed130f70a3100e0312303671686), (0,
              0x3b503bde3b2b574348cf00344d694c7d1ccf28080b6d2ba25a08268e04d45323), (0,
              0x180613e639c0422b19ef562516d55d412f92210e27a442fc07f52e431cee59c8), (0,
              0x139e0a94348f17dd3aea074d5bf834f22c330ba505f8536258fb387259782bbf), (0,
              0x5ff42289259e46b71de21b845fbe29452e033c2c10b549ab5cfa542d44cc0868), (0,
              0x3635301e1c60513e00ca02e60f48078f2c3801b924ae0ad82e2d013130845e8b), (0,
              0x59e1493817952bfa20a4220a04a64780468730195447296c1f1e325646f92277), (0,
              0x5dff381b2c5052b94f942a66390119d80e1534bd01ef165549fc39c4401e42a6), (0,
              0xa820c800e7b616b0af646f0086135425e861bca1392063258ac41e54bdf222d), (0,
              0x447b4778144b61c158de11c462394b034783533948b6316f319448b05efc6205), (0,
              0x2c31428c44f6553b5819291a5c0f04a3470213b21f481ab6604a058d27dd3202)], (7944, 16708,
              18625, 1857)),
            Sum.inl ([(0, 0x5b2b2f204e0756c5235b0d581b85585e626c00cf3e5b56c609af5b7229cb3585), (0,
              0x15d860ef1d4506574f804b2500e21bae0f830a7c535c2c103dda3cd05ea513b5), (0,
              0x263a0e7d535449ac5406090f56775c3928f14dff45442c4e3bc407ea031603d3), (0,
              0x5bc622480eba1ee962a554aa0ad25c3b24304b94529200284ed925685de30a43), (0,
              0x123a187628d03c1f57f1359b4336273109604067290753710cba57a3401b3af6), (0,
              0x5b812d5e3171528714c7102614c34bd44d064ded43ac00a727463b2923a7530c), (0,
              0x53290d7f2ea00f4e03fa150102071a050264053641bf56cb5a2c55ac319b6002), (0,
              0x4d792b13611462b916cb2a354a560b9d4258628022260fd93bcc009322e658af), (0,
              0xb454fc71dd85d2107ee5bad02133f4418d40bf91fca0cfa625000964fff08f3), (0,
              0x320614851cfe0798536e0f4835cd2d164a3410f7527b112a62cf5a1a36f604e0), (0,
              0x33546170410f269c60fe44404438440a4ecb445631f64d8b5c144b0037852448), (0,
              0x258c44b654c555701815152d551250b635180d080c6a1639211031064d3c5cdb), (0,
              0x3d58590a428618750c90526a2c4519f811f50a5c26c560210b13065d389e08fe), (0,
              0x5c2a297d3cf903153d5f12d32af912b04ed84f8452f560702ebf18073b60440e), (0,
              0xcb60c61605606b901083ac630704b0b3958387245d61dc50e78627259ab4198), (0,
              0x45135d4a3124477d4f6055b048311a2e22fa323b233160fe251f242860b12de4)], (10060, 16417,
              668, 10040)),
            Sum.inl ([(0, 0x2901584a3b49597a32dd3f5d5c68184c3e0c208a5b685e2a5d0632b02e6709c6), (0,
              0x3dce0eb8026a004e0cac11623656541509f200eb204a3f3d4369460b3e930e31), (0,
              0x65758660e705e2328560cf01a4603201d8427ac024636dc248f47335c110049), (0,
              0x66237760d2804a417124e883b2529465e6432674e0631802bd12c205d18518d), (0,
              0x388e5f174d61365942e34fea22421d091d020f7534eb22b0163e02a7157c29a7), (0,
              0x6049627b04d15e0520a31b1001f300e741331b7811535fdf008345d61c403710), (0,
              0x7b11ae6573c48d5386f117a1fcf06391d7f450608b347b509e53ad24bae32cc), (0,
              0x4961ddd0829187d002d15645d7020561ce61fcd1e8a016e0379057737802afb), (0,
              0x45a21694195005fa08d9537b13e246370b2061ec53a30dcf4f35428550e207a0), (0,
              0x4f033e6257a014fb257126d7382c2b0d1389231b22451f1205931cb73a414cc0), (0,
              0x4da60adf381a2e1a1293621201840f9f60c655c537294400462a321f5ba92a47), (0,
              0x273c0c7d0adb26db2f971dfb22d928c32aec61fd2f623f2550c13b9d0bdf3187), (0,
              0x402f357d196f2c93104c4aa238fe33024caa603147420fc215961ac83e090697), (0,
              0x53c43f6d05b4218f0ce94360290c12ac290f145026c7255b0cd227c637d42a9b), (0,
              0x6c71a952cca555524fc075f0ba85d06575341782baa257409742e971717059a), (0,
              0x3a8303624b27443f40c03b0f4d105a294d2925ca4e4221f2492a3b5361770b66)], (17384, 6517,
              7704, 14280)),
            Sum.inl ([(0, 0x3afa3f3a35c32a1b16ce5f1d3507406606dd1d064f09335014e302a844b41a3b), (0,
              0x14c353354e3d3c2f594412d4282750c847e50c63418d0cd3184b2b93076f05a0), (0,
              0x41c70d68201042b55b01608b1b8604de2f2807e44e25537f0ba447e247f4227d), (0,
              0x486f286b0fa811a43194103d55dc5a8a0be40dc32aea19654cc23e7405b30669), (0,
              0xbbb48962038183c17b727a13f5829683a4b2c370b6256db525f4a45409d4266), (0,
              0x25e2606f4bc8344f52d8396f32f90d095caa41b151895e5b25bf53400745497b), (0,
              0x53170fd6438554e63fcb0b6d13463bd83961592e519b2fe22d0a5e4809701738), (0,
              0xb42451118f1393d435d01f1444a1cfe13d72cfe3b6346b7381e22ce519433c5), (0,
              0x1faa59f901c460a62c5e04f160e2114237811ec420595b73569b617e17b70a1b), (0,
              0x121c22a55c592eef06f33900555c237c22420b620dcf3c145b6e2c145c33193e), (0,
              0x48f74fd003d23f2054873b63550917795c18533952c759f643c1607407895e53), (0,
              0x2c672177085d165649b01a721f2758ff3e6a5fcf5a1350611ee849d902460472), (0,
              0x6259414f39cb624b4d4848ba1d8a52e851224f5702fa475037525b62351c2886), (0,
              0x7122a1f59dc29af03e024880c490f72370e13e133ba440d1b0208cd25b242c9), (0,
              0xda60636062586150dd2ebe40464ff614fb018020ee359a292628bc0ff00e3c), (0,
              0xd17541603083c1b285854aa4a4611795b7514a40df43e294eff22485d6102ee)], (15381, 16388,
              17421, 17641)),
            Sum.inl ([(0, 0x4ea905ce192235f15dbb401e11ba0415464831932e1e36523ff03408546c18c8), (0,
              0x61531b3c4219308810d1071824c008f5499831333ea256a144ad3da3527a452a), (0,
              0x3b692ba20e6f25eb3b8f047f083e41450f7b61162349340440e94aa846b95483), (0,
              0x76b42964ca60a922fd227f045f7432856fe439b088b064703a4544e23ac2178), (0,
              0x58f80fc4164524f303b20b88053761885c6a3220347055f73e6d378217a23a2f), (0,
              0x56a00577527462a453ca43340a7b579b2af31a154b4a21cc30e7067941b31fc0), (0,
              0x59645f615ef628cc2e9a619e38c746155f1c162e52f10e6103624cb14d7912ee), (0,
              0x1cc52e4642de519c5b74041145d2589a123627172eda4a3c2bf32a5740423199), (0,
              0x17a93cf63b780438452408782bbc25f303c34787274d61c41b841f864e8259e4), (0,
              0x2109437f00874340178d19bb62a22ebd1c14303f06673af5013f52a70ecb570d), (0,
              0x2edd2d702db958a050484e9448002fc65a0d1aaa2eaf55112a6c5e101ee1025a), (0,
              0x1126553801bc354e5f73091125cf17bb0ae23d6301675eac3a005cef239d2942), (1,
              0xa944be04e2e609a1d7e232e3586122f), (3, 0x54de526c)], (15977, 17187, 21650, 22081))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 25343 15206 91891800 2 2252 1 1660 1048 884 ((6748, 1951, 25055,
            25121)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 25338)
          ([Sum.inr (false, s45Deg2 15977 17187 3693 3262),
            Sum.inl ([(0, 0x1a582505253c2a9d3dea00a451e1066c2afe3dd139c32b485fe45ace1cb20110), (0,
              0x58151d0228ef4131304244a212a053c52c70179e326c3f631f404084193c020a), (0,
              0x14871366467a08383cf54685039539ad0fd7067a52130e81083a08a521aa56a2), (0,
              0x5ee64b484b960ff84d5649732bcb0590302b4522532042141cff08702e2616f2), (0,
              0x38a740b513cc2e7051264c5e0ef21f0314085a1d2b5d17bc354a5c0e5d0e1699), (0,
              0x2247620529d75e9a4ec946f149b4109f4f69075d05bb3be43544179e152c1188), (0,
              0x27565d0d52140d0a0d173a061a3661f54d043ce23f135b3a2db460e9181524db), (0,
              0x61f63057029402a932362354488a0a1530400f8a541a508b2f5d1e4b16dc4609), (0,
              0x5a111bff023d2f563d9b52935a4d30fc4308394b212d445d01d130ab4bdc560f), (0,
              0x92d2a89228d44dd42e31a491d44304b565c5d2d3357548e4de720a849d51171), (0,
              0x3210395a0e8e3929457f3309573555711b0e19323b393db2177c10d261eb1ff7), (0,
              0x173229655e705f1c0ad75e13078b23942d7f3abe5e7f0e8f2a35492d214b3f95), (0,
              0x5a7854ac54be15f004bd25811a185d1d4b5010b13af5104b10b8181560eb00f1), (0,
              0x5586045c0c33532e0104309c5ded1ef610f307e100b22b61338b37bd48940141), (0,
              0x19a5399604cb00995010153255af51b71ac9015339853fbf3f5c184b006f46d6), (0,
              0x5580208d4d130bda171139600d873b15254915aa06ab5c86136e0d1605052411)], (15902, 16535,
              8787, 7826)),
            Sum.inl ([(0, 0x98d1a4f11a407782f361fbf409b480f199e300b5b144db75b4627375e740437), (0,
              0x1bd620e6359e54974fe856ff5fe41bf7531429740d12520d5799439a5f82239f), (0,
              0x257858fe20d8419d4c67343952cb4131138f054428e90d5a00f6442e583210a0), (0,
              0xaf8439d4975601849af1f9641012afc548550a43b3f18a0123d419858da0e36), (0,
              0x358050fe0e0652fe040f33e238132bab09c133194d7535d703ed1eb94c955420), (0,
              0x242c027d337e55be3de536435ac328225962462e5c74351c372a49a24c580197), (0,
              0x2242387900972c950dc41f4a08c919c6159258845fa92d274a5541b951104f58), (0,
              0x373d5d4c28be14ac136748f33a791d6a364a338260db4820249a260914e1115f), (0,
              0x1cc8201f4ddf1ad904bc1442088434c41bbc0ada18dc5c51254a399042594c33), (0,
              0x16312ea5333d098a405711f61cd542815e940fa2388c5e4821e1312a034b5ad7), (0,
              0x36a7373327a0196152db204830b72efc23b8246f4f6e19e70a301d342c24025c), (0,
              0x567c448a2c7b4fa82c52550d441f592c43e23caa1a7f1f2432955a653b8a0ac7), (0,
              0x4d4a57435a4d47a40b8f2d8724fb559717f7424b60d92e2538203ec10aba12ab), (0,
              0x1fe505df1e0314df218748df454a4bf22cf401923a8b1ead2ab3040049e62b1a), (0,
              0x590049fa31d919d22d1a09ed2e8e018c0a8e52285289610b0c6e29e75159337d), (0,
              0x60c3902538d4ea61da31ebe485e5fd351504ae2315a031e1cb412a2461d5428)], (16444, 21777,
              8233, 23461)),
            Sum.inl ([(0, 0x3690229600142b654fc611d86213098501924e1b3595410d3b3f4cc6338e5fa8), (0,
              0x41371806410331e735c515d832ef35ef1463153e1d5c448d518b16cd32b129cf), (0,
              0x36721cd854cd101124b54f1c023306622d9e4101121328f03186278838ce0106), (0,
              0x614c5a6011ff455d0a910afa3e68383440705386290c11940da7024f29442793), (0,
              0x2e3333b502940ad39e63dff41e21b7d51bc1b7e0c592747166a40010a8f03a9), (0,
              0x252454681ccd45245eac3a8944ef30e5012a0ef058f855d72f20011b3f5f36f0), (0,
              0x136c00c65d64588f588732a3258b427b287526212c5c5fc82ef716821a942b6c), (0,
              0x65613f90a8760ce0a72500451563e23013303422ced40a22bf652803ffb188e), (0,
              0x1cb961f750c40645100c3ef55d5933c131c2619a209425a814370284294c279e), (0,
              0x3fb00eac0d775bc44517205359c6481e55571c4a3015000134ca2d6b0a2f3c08), (0,
              0x561d55d9600b1c5d3d4937b95c6002cf0c06405e34741c7e03cd277f32095566), (0,
              0x16e305025fd08fc3126037f1944348725144fd54a8740e7201b49981534054a), (0,
              0x1d255c923480e4d46aa0d8a1b9d22a10e9f4c994a4507581a2e2e902ddf240e), (0,
              0x15da51c512915e6206372f7d514e0d4a48a6082a5f785819136f30ca451b4e19), (0,
              0xeb53515cb829a91879228d48e8311060a35283091b39285bfd4fa561051ea9), (0,
              0x3527be3b5c10411afe37c8314416895ff5291718a6568e514c1c4a0afe1312)], (8264, 7424,
              19213, 9581)),
            Sum.inl ([(0, 0x4372551452c59ee03ef169052e653ee523541b358b95f7860ae38aa60233cc5), (0,
              0x2adc2cd72cdb5de2160a3f0c3cca3fbc376952521913428d40202e3f617e5822), (0,
              0x4341227108a519b522b307631f6548da336d4e7717af5c074b3e1bed29c10746), (0,
              0x263b0c310eba5cc6353c423d366303f4321f4e1e4eee5d7f06924bbf5ab72cbe), (0,
              0x3f6d31012b1800b0186726ae5e4e5906524a311258773660209e1368041459a3), (0,
              0x2eb6495b2bf45aab542c4d7733de4de61a65469e024a58225bb952123ea05a93), (0,
              0x2f4511bb05173cc918ed4a120e501ec8124e594848455d2337a146225fde396c), (0,
              0x10eb2c133bf3128d5c0006761132531d27673dac35855ad8246c229552475f2c), (0,
              0x42f4420254fd17b4083e37835f6e2cb74317504712d1366435ca22a6038942e0), (0,
              0x3c3d22120a59627735295f24461f241a230418a53bc5127a1a29044535ea0b1d), (0,
              0x4a363c95091a125f183643ba366d2191056634214d4f09f3003c5f9f3f79278d), (0,
              0x49711f4122c245233e4159bd39313fe0382947852916533b44710ac6074361ab), (0,
              0x37a8506f038657475ef44cf14d9a4ce9298928b240f85edf40a92a8b0c48034c), (0,
              0x43b13f512d001bf92fb3284b28812f171eb71f0b10f80acd5cdd2d48097c43ff), (0,
              0x475c252a12220bce0b94385e3ab22e5f18ef06152e4e33e511794f7923395266), (0,
              0x569958fc4e1b5f8a5147475f12ac4df4574e37d13eb34aa43b03442109ce378a)], (7764, 388,
              3342, 10659)),
            Sum.inl ([(0, 0x5f0a5f520cdd3df002a919ff048949a931744ba322ac5ef821aa2dcc119e23ec), (0,
              0x233461614459003002ed47ed0947393b2ecf34e80b5d51335a1c19d30a4144cc), (0,
              0x58865be861e71097179323ca3a301ba15a87035a59032c9603b360db30292be9), (0,
              0x4b1562621c0c26bd5a581d1938dc007c2bc44ccf5e1e2b8e447a4cd200b950ce), (0,
              0x266343340344033f5d704e234586188016df60242e0011763a480fde2f225449), (0,
              0x57b100bf2b3b1d7538e7124133495e1f28223bb42ac0401d12c7626e39f3478f), (0,
              0x24140ed92b794b1a29cb299a0c1947653e2f30c0001921b12e3362f852c7392b), (0,
              0x2f470e6329eb0fc81cb71fcf246824430b67528b5856270a1f1061ba27f5531b), (0,
              0x2ca64c34480b03af5eea6290177201c509ac5a5f468116b760c203f905282a65), (0,
              0x519410b162c90bd64e7d14b91bba2c68193d1d60492f4921068d24cf0a46408e), (0,
              0x3d149f255414c06483d5cc7243c291405e8213e45b708a0058f341812a71cca), (0,
              0x1d3d5c0a43e75e883c28055d292c05e634011ea517520cee1f05218a2eb90d94), (0,
              0x218b27244390309e0d63602f47d3521f287621a125bd37f422553f27161b0784), (0,
              0x43e40b9b5ca45b4a503d48b840c45e6c0a650c981af8158e1b5d5acf60301ae6), (0,
              0x54a635ea33c435173c7b5f9c01a835c13e4c1f9235b904b006f654ff597d13f8), (0,
              0x2edf5e4f3f27081f2ac5611762e20fa62cb2507d0e80108033f11c083e621c39)], (19932, 17811,
              12881, 24773)),
            Sum.inl ([(0, 0x1c4429790265216503f314f14b1446d93eb127f801241ad0624f599308041c7d), (0,
              0x1ee4136d281653f14b4038f14b994f5a0d391bdd031d4732229d09da4db51e86), (0,
              0xe410fcc5c2f530b5f2947e302bd32472c25594a54b137b50f6c07eb2af409b5), (0,
              0x3b3461e4257333b1c02060d00081a20576f1bbb38ec3a602b633d862929046f), (0,
              0x24c716573c441acf18ef28fc208e046004711c641613235028030a9762cc6274), (0,
              0x4abf348718d1045516d85416532043ce48af1a1b4ce640f15440607053c629ab), (0,
              0x39ce1ff3289c38f142a416b92bbe2f430539388e5c8f4ee908374ff8489c08c1), (0,
              0x23974f211df8535f29a50f1959522ba43fe11e262e1c4140460c3307050e192f), (0,
              0x2dab06e23fe50ffd0cbe028b4ee65341571d029148f33a034973488025584e95), (0,
              0x2c9144d800964aeb40c2121a4d1944641d6e35a95ac9136a61e65c2e5aa14235), (0,
              0x5fe910131c9a61a727381d5b45223e0533192b0a32a1075f41a507e304350dc6), (0,
              0x47c64f552f0514532c39384b24073b7554a1332803a2486c138558b13b6a4c4e), (0,
              0x1efc2b9011ca03a625e50ed528c637ce31971b7622930258610b368116a53686), (0,
              0x24002f1b1c1a077b53b92fb415bd3c3c140b4b81138250d24d45198d2ceb1631), (0,
              0x112a294d25ad55ea47424ea662b94105610606753b9d1a1161c641f72c9d3759), (0,
              0x1d83b4258d50af43c9b34fb448a4a6a3bda10b15e4a2ae708ab0d1c032552db)], (527, 16081,
              11145, 8782)),
            Sum.inl ([(0, 0x27cf496c4a9f3d890f7d05bc42fa2eee47bc1f7e3abd46803966624c4e392d3e), (0,
              0x37885f8c30ff39ba5fa52e2c1936074f36b058481b2e0ac4549307cf4e24524a), (0,
              0x2e145e8055995813142f4bd51cc21f4433114c98615a41243b5631df02160434), (0,
              0x4c3030a41af245136580978397b277405d01cc708ad0511099818c40414186c), (0,
              0x346e0a4d3c894b481f053a4e405a2d0c553b25f817681afd28cc41e40a882c36), (0,
              0x442e02dd5a982aa53a2e3a8e1ed007d0364c172d492c3ee5139c06d91e860a91), (0,
              0x245030f75d0e45a654e239862276175b565d4a1041a622725b21614246421c3c), (0,
              0x3edd59570bf201f6039c5bcc1dbe4ec945db30a012e20f5446e113d83e274359), (0,
              0x3bc7627e0b7e0e242bb1207a3e3e00f10b5b4e6d53901a6d072a2f0f063f543e), (0,
              0x30f817006275392517343bbb0e6135e5507e238c61940dd7408f243031d41d23), (0,
              0x280b062911c1321e584123885cd21702279f507d3dee0d942595162540a3121f), (0,
              0x4f2606dc3eb10eed325d149248e93e2c4615346f20955f621c1d3062230e1d1c), (0,
              0x195e188134405be30af121b340ef1ad1563e52d74bf43ed22ed554713caf4942), (0,
              0x51c24bba57041674030c010e36fa16964ba41b4229580caa3be1181a0c7d2877), (0,
              0x58512e172e315df95b3022a153ef5abe3de53520512130f52536158f17c400a8), (0,
              0x1b593ab9327c12103f061cb9215f2ed328165b103aca39e1006d55bf10282d0b)], (5845, 16438,
              12120, 19340)),
            Sum.inl ([(0, 0x25dd440b14352bd157ee4ede035f2d355fc14c73229c12db28cf244a09b53d65), (0,
              0xce343925c0658e41dd549f049b21df81a882d8f5e630e7542df495f5fbd353a), (0,
              0x3ad72cc0340e12e143852bfa132f39955567572f3ce64ef12d73121b60fa494c), (0,
              0x231c423a01a936ac51764d1419d13f3e2d87528a16382747454c126f5b765434), (0,
              0x40e036e05cb74f423f1a5d3f3daf3f565d9c46dd151a1970559528dc45b63755), (0,
              0x1d66293c4d550cfa412b235a14d22a8a546817b05f441a6a176c165b1d8d2a3c), (0,
              0x3c694d6a5f4761a122cf34ff045b38f10131227d36fa1759488539084b5932dd), (0,
              0x41044ec65541071e359d305f43c4284544d83a561803495c5a471a512fa837c3), (0,
              0xb930eb3448027f1238a3aab2dbb6070364925c71a8525c6014603880f694827), (0,
              0x2ab21db80cde1e444759293d248d3e04345f3b6c098f2cb755605cf443c11279), (0,
              0x12615b0402834a2b5efc369352162f7738f00ebd3ea062bd2e0f531462790932), (0,
              0x2dce5c1254c810e4208516b232ed38e745a436e13fc82f5e2f9907563eb41aa2), (0,
              0x4948525a44294a893d365c4716d0544041e451801f76199902e42ec027944fe1), (0,
              0x1fc01f47526d2f3f1b060fca5eb652093e2158e40569293713c55803328a2c90), (0,
              0x4d5e541e012403222a4b48c511e300141c0b3a1847eb36464a5a3b0c5be733b3), (0,
              0x17b05ce8247f358c19e106753c035f133cdd12d432dd2071553e59671e136028)], (23598, 15271,
              23793, 9942)),
            Sum.inl ([(0, 0x556e3a674e10601a02d30f3a5e7f629b5f1451fa586342df32fe45ac3168363c), (0,
              0x26524910385442ae0814601628a21d6a5b473dd540f54d3f1a6403d9299a0e68), (0,
              0x233c44b95f743f3414f934422aef592640d62a811980466842d64f41456525c6), (0,
              0x110a015c01db2f5630e333be26fc313a203f4c0310001ab70865018159674b5e), (0,
              0x121278927a3036140f13aff010f089223e9312125a44c41319c071e5a8a3936), (0,
              0x5b883f354987422705cb21025f2c36f71e7f56a22e7a348016224f3a3ad1552f), (0,
              0x563f374d18b7106743c9580a267346ef320336e3233e60fe2af913b45a905304), (0,
              0x1ae921735209293128681d3c03be36af264c05843b2738a822d0215050b92792), (0,
              0x33605c362ca3411b079458d42a7a535545220f3143d242bd176d05ed206a5374), (0,
              0x1e440ccf5dcc0e26032744a40cd5605b49f12f6d150544a45f1f016a62b83d8c), (0,
              0x2f6c2b12291a28271d494a5852cb480c0b4306e151490c454ccc001d115954ed), (0,
              0x60ba1fda040520182dc2118f17890da3298b1f1047741ec82a7e111e1bbb4041), (1,
              0xbd221e449da1bfd13ca480036dd335e), (3, 0x1e6f1a68)], (1453, 21540, 16411, 206))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  exact ⟨hsub_0, hsub_1⟩

end SingmastersConjecture
