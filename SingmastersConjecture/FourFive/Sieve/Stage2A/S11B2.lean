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
# Mordell–Weil Sieve Stage 2A S11B2 (Pillar 6)

Proves `sieve45_stage2a_s11_b2` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S11B2`). -/
theorem sieve45_stage2a_s11_b2 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (1803336877742400 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0, 36]),
      (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (22 : ℤ) * u 1 + (12 : ℤ) * u 2 +
      (31 : ℤ) * u 3) % (37 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]),
      (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]),
      (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (29 : ℤ) * u 1 + (3 : ℤ) * u 2 +
      (0 : ℤ) * u 3) % (37 : ℤ)).toNat) = true) :=
  by
  have hsub_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)),
      [0, 36]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (22 : ℤ) * u 1 + (12 : ℤ) * u 2 +
      (31 : ℤ) * u 3) % (37 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 71 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 71) ≠ 0 := by decide
      have h2 : (2 : ZMod 71) ≠ 0 := by decide
      have : Fact (Nat.Prime 71) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 71) ≠ 0) := ⟨h5⟩
      rcases hArith 71 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 71 hp h2
      rcases hComb.2.2.2.2.2.1 71 1803336877742400 37 1 22 12 31 0 ((70, 65, 4, 13))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((22 : ℕ) : ℤ) * u 1 + ((12 : ℕ) : ℤ) * u 2 +
          ((31 : ℕ) : ℤ) * u 3) % (37 : ℤ)) =
          (((1 : ℤ) * u 0 + (22 : ℤ) * u 1 + (12 : ℤ) * u 2 + (31 : ℤ) * u 3) % (37 : ℤ)) := by
        push_cast; rfl
      have hmu' : m - v = ((1803336877742400 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 71 57 1803336877742400 37 37 1 22 12 31 ((70, 65, 4,
            13)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 36] (s45Deg1 3 25)
          ([Sum.inr (false, s45Deg2 18 1 48 51),
            Sum.inl ([(3, 0x2b0022)], (11, 18, 20, 35)),
            Sum.inr (false, s45Deg2 6 44 26 18),
            Sum.inr (false, s45Deg2 32 24 3 48),
            Sum.inl ([(0, 0x18001400060028001f0020003c0046002a00340030004400300007003c0046)], (18,
              8, 44, 56)),
            Sum.inr (false, s45Deg2 23 42 31 67),
            Sum.inr (false, s45Deg2 60 14 68 57),
            Sum.inl ([(1, 0x1900440037002a001f003700340040), (4, 16)], (11, 18, 9, 13)),
            Sum.inr (false, s45Deg2 6 44 61 55),
            Sum.inr (false, s45Deg2 57 63 63 49),
            Sum.inl ([(4, 27)], (32, 24, 0, 61)),
            Sum.inr (true, s45Deg1 69 66)]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 71 57 1803336877742400 37 37 1 22 12 31 ((70, 65, 4,
            13)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 62)
          ([Sum.inr (false, s45Deg2 67 4 12 52),
            Sum.inl ([(0, 0x160037000b0024004500330044001500170034001f0023003d001800370026), (1,
              0x1000290026003e000f004600420025), (2, 0x3d0013001c000d), (3, 0x3e000f)], (68, 39,
              60, 31)),
            Sum.inr (false, s45Deg1 25 11),
            Sum.inr (false, s45Deg2 2 8 17 14),
            Sum.inl ([(3, 0x1d0009), (4, 54)], (55, 59, 38, 55))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hsub_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)),
      [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)),
      [0]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (29 : ℤ) * u 1 + (3 : ℤ) * u 2 +
      (0 : ℤ) * u 3) % (37 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 89 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 89) ≠ 0 := by decide
      have h2 : (2 : ZMod 89) ≠ 0 := by decide
      have : Fact (Nat.Prime 89) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 89) ≠ 0) := ⟨h5⟩
      rcases hArith 89 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 89 hp h2
      rcases hComb.2.2.2.2.2.1 89 1803336877742400 37 1 29 3 0 0 ((59, 16, 60, 53))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((29 : ℕ) : ℤ) * u 1 + ((3 : ℕ) : ℤ) * u 2 +
          ((0 : ℕ) : ℤ) * u 3) % (37 : ℤ)) =
          (((1 : ℤ) * u 0 + (29 : ℤ) * u 1 + (3 : ℤ) * u 2 + (0 : ℤ) * u 3) % (37 : ℤ)) := by
        push_cast; rfl
      have hmu' : m - v = ((1803336877742400 : ℕ) : ℤ) • u := by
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
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 89 18 1803336877742400 37 37 1 29 3 0 ((59, 16, 60,
            53)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 87 5)
          ([Sum.inr (false, s45Deg2 33 54 59 88),
            Sum.inl ([(0, 0x5600390005004100520023000b001500170032004c005200030029001b0047), (0,
              0x4f002c00450047000d000900520007001f0050002900380050000f00080056), (3, 0x150055), (4,
              87)], (44, 61, 16, 7))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 89 18 1803336877742400 37 37 1 29 3 0 ((59, 16, 60,
            53)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 87 84)
          ([Sum.inr (false, s45Deg2 44 61 73 82),
            Sum.inl ([(0, 0x54005200170048000f003800180008000e0049004f00020047002200270040), (0,
              0x4c0034004c0057004200280015004c000f002600200027001d000f004e0052), (3, 0x330003), (4,
              45)], (33, 54, 30, 1))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 89 18 1803336877742400 37 37 1 29 3 0 ((59, 16, 60,
            53)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 88 5)
          ([Sum.inr (false, s45Deg2 13 56 4 50),
            Sum.inl ([(0, 0x2e0046003a00080023004f002b0004001f00380057001c0015000c0043000f), (0,
              0x260003003d0005002e001b001c0016001e0053003400010008000a0016002e), (3, 0x360056), (4,
              81)], (78, 6, 27, 61))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 89 18 1803336877742400 37 37 1 29 3 0 ((59, 16, 60,
            53)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 88 84)
          ([Sum.inr (false, s45Deg2 78 6 62 28),
            Sum.inl ([(0, 0x580011000f000c0056005700460038003000120003004b0038002900380031), (0,
              0xa001c00080030004b0051000c003700030058003b003f0017002e002f0004), (3, 0x10004b), (4,
              59)], (13, 56, 85, 39))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 89 18 1803336877742400 37 37 1 29 3 0 ((59, 16, 60,
            53)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 5)
          ([Sum.inr (false, s45Deg2 46 26 68 6),
            Sum.inl ([(0, 0x43001e0033003b004600180056004a003b0022003b004a0011005400450047), (0,
              0x1100260034001a0033004b003e004a003a002d0035000b0055000e0054001f), (3, 0x2b0006), (4,
              37)], (41, 13, 17, 31))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 89 18 1803336877742400 37 37 1 29 3 0 ((59, 16, 60,
            53)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 84)
          ([Sum.inr (false, s45Deg2 41 13 72 58),
            Sum.inl ([(0, 0x44000a00450011004b003a002b0023002e0046001b0018000b0026003e001a), (0,
              0x45004a003000120033001e0034003d003b000e001a00330058003e00320029), (3, 0x350024), (4,
              40)], (46, 26, 21, 83))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 89 18 1803336877742400 37 37 1 29 3 0 ((59, 16, 60,
            53)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 5)
          ([Sum.inr (false, s45Deg2 41 3 78 17),
            Sum.inl ([(0, 0x2c0036003900350055002e003b002b0043003c003b001d001a004900200032), (0,
              0x4f000e0049004000120034001f00340001003d0056001e0028005400240005), (3, 0x70039), (4,
              30)], (22, 70, 33, 1))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 89 18 1803336877742400 37 37 1 29 3 0 ((59, 16, 60,
            53)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 84)
          ([Sum.inr (false, s45Deg2 22 70 56 88),
            Sum.inl ([(0, 0x4700560036003f0035000c001c000d0050002f0028005200120014001d002e), (0,
              0x7001700330006002a00060056003d000b00150055001b000b000a00440022), (3, 0x2d0016), (4,
              10)], (41, 3, 11, 72))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 89 18 1803336877742400 37 37 1 29 3 0 ((59, 16, 60,
            53)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 84)
          ([Sum.inr (false, s45Deg2 32 53 29 36),
            Sum.inl ([(0, 0x1e001a00410042001700130006001c00340045002d005800130011004e000e), (0,
              0x56002400200036002700550010000c005400200052000200280040004d0058), (3, 0x23003c), (4,
              36)], (42, 46, 78, 16))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 89 18 1803336877742400 37 37 1 29 3 0 ((59, 16, 60,
            53)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 5)
          ([Sum.inr (false, s45Deg2 42 46 11 73),
            Sum.inl ([(0, 0x450016003c00440002003a0050002d00320036004700200056003b00560004), (0,
              0x5200490008000a001b00380018003d003400290034002e004600090038002a), (3, 0x2004f), (4,
              65)], (32, 53, 60, 53))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 89 18 1803336877742400 37 37 1 29 3 0 ((59, 16, 60,
            53)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 3 25)
          ([Sum.inr (false, s45Deg2 16 43 16 69),
            Sum.inl ([(0, 0x2b003d004b005000420020004300190043000f004a0042004a0054003b002a), (0,
              0x3100580022001c00250037002a0040000b001d001300210045003a002e004a), (3, 0x4a004f), (4,
              28)], (11, 50, 78, 18))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 89 18 1803336877742400 37 37 1 29 3 0 ((59, 16, 60,
            53)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 8)
          ([Sum.inr (false, s45Deg2 12 77 44 26),
            Sum.inl ([(0, 0x500025003b001b00280020002b001e004300180047000f0010002a00380049), (0,
              0x140028000600220009000b00390040001b0011000800200026001300040029), (3, 0x430010), (4,
              86)], (45, 74, 69, 3))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  exact ⟨hsub_0, hsub_1⟩

end SingmastersConjecture
