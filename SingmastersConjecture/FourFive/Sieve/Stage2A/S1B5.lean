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
# Mordell–Weil Sieve Stage 2A S1B5 (Pillar 6)

Proves `sieve45_stage2a_s1_b5` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S1B5`). -/
theorem sieve45_stage2a_s1_b5 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (163800 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0, 6,
      14])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (16 : ℤ) * u 1 +
      (9 : ℤ) * u 2 + (3 : ℤ) * u 3) % (17 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0, 7,
      11])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (16 : ℤ) * u 1 +
      (9 : ℤ) * u 2 + (3 : ℤ) * u 3) % (17 : ℤ)).toNat) = true) :=
  by
  have hsub_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)),
      [0, 6, 14])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 +
      (16 : ℤ) * u 1 + (9 : ℤ) * u 2 + (3 : ℤ) * u 3) % (17 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 137 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 137) ≠ 0 := by decide
      have h2 : (2 : ZMod 137) ≠ 0 := by decide
      have : Fact (Nat.Prime 137) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 137) ≠ 0) := ⟨h5⟩
      rcases hArith 137 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 137 hp h2
      rcases hComb.2.2.2.2.2.1 137 163800 221 1 67 213 88 0 ((87, 52, 105, 122))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((67 : ℕ) : ℤ) * u 1 + ((213 : ℕ) : ℤ) * u 2 +
          ((88 : ℕ) : ℤ) * u 3) % (17 : ℤ)) =
          (((1 : ℤ) * u 0 + (16 : ℤ) * u 1 + (9 : ℤ) * u 2 + (3 : ℤ) * u 3) % (17 : ℤ)) := by
        rw [show (((1 : ℕ) : ℤ) * u 0 + ((67 : ℕ) : ℤ) * u 1 + ((213 : ℕ) : ℤ) * u 2 +
            ((88 : ℕ) : ℤ) * u 3) =
          ((1 : ℤ) * u 0 + (16 : ℤ) * u 1 + (9 : ℤ) * u 2 + (3 : ℤ) * u 3) +
            (17 : ℤ) * ((0 : ℤ) * u 0 + (3 : ℤ) * u 1 + (12 : ℤ) * u 2 + (5 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((163800 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 137 55 163800 17 221 1 67 213 88 ((87, 52, 105,
          122)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by
                            rw [hv2]; decide)
                                (by rw [hv3]; decide) hpt_ex [0, 6, 14] (s45Deg1 2 132)
        ([Sum.inr (false, s45Deg2 49 59 71 134),
            Sum.inl ([(0, 0xa0043008100600025005d0087003c005f00010074002900480068005a0010), (1,
              0x87005e002d001a003e00010032006c), (2, 0x2f006100550067), (4, 2)], (27, 50, 67, 2)),
            Sum.inr (true, s45Deg1 12 134),
            Sum.inr (false, s45Deg2 117 91 46 88),
            Sum.inl ([(0, 0x3a006f004e0022001d0024007f00190070006600110063003a006100790003), (0,
              0x1900340024007b006800010037005100820026005b002400180033006a002e), (1,
              0x5006600310081002e002f00300028), (2, 0x7a00580004007d), (4, 1)], (117, 64, 11, 57)),
            Sum.inr (false, s45Deg1 129 115),
            Sum.inr (false, s45Deg2 45 38 55 114),
            Sum.inl ([(0, 0x2c002a007500460001003c000b00740070000b001f0056004d0059006c0031), (2,
              0x32004600520005), (3, 0x3f0080)], (84, 113, 83, 67)),
            Sum.inr (true, s45Deg1 130 130),
            Sum.inr (false, s45Deg2 1 50 58 108),
            Sum.inl ([(1, 0x68007d003100440085004b0004001f), (4, 90)], (97, 126, 4, 27)),
            Sum.inr (false, s45Deg2 87 52 111 79),
            Sum.inr (false, s45Deg2 77 78 10 95),
            Sum.inr (false, s45Deg2 133 54 122 38),
            Sum.inl ([(0, 0x4004c003b003f005c0074003d0042003d007400130055004f005d0034004c), (0,
              0x4c006e0029000a0084007d0044006700750040007900150058006e00850069), (0,
              0x3e006f006d0070003a005e007700480075008200580002006c0035003d003d), (0,
              0x1500560013002700730039007a000a0015005b00490006001b0067005d004b), (0,
              0x3b00110044007800670030000d00230011004a007a0032002e003400400087), (1,
              0x5e002f001a004300300084003a0025), (2, 0x2d001c00800067), (3, 0xe0029)], (76, 110,
              119, 98)),
            Sum.inr (true, s45Deg1 3 25),
            Sum.inr (false, s45Deg2 110 78 120 43),
            Sum.inl ([(1, 0x840085002a0049006c002400510010), (4, 11)], (1, 56, 28, 30))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hsub_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((-1 : ℤ), (-1 : ℤ), (-1 : ℤ),
      (-1 : ℤ)), [0, 7, 11])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (16 : ℤ) * u 1 + (9 : ℤ) * u 2 +
      (3 : ℤ) * u 3) % (17 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 137 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 137) ≠ 0 := by decide
      have h2 : (2 : ZMod 137) ≠ 0 := by decide
      have : Fact (Nat.Prime 137) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 137) ≠ 0) := ⟨h5⟩
      rcases hArith 137 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 137 hp h2
      rcases hComb.2.2.2.2.2.1 137 163800 221 1 67 213 88 0 ((87, 52, 105, 122))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((67 : ℕ) : ℤ) * u 1 + ((213 : ℕ) : ℤ) * u 2 +
          ((88 : ℕ) : ℤ) * u 3) % (17 : ℤ)) =
          (((1 : ℤ) * u 0 + (16 : ℤ) * u 1 + (9 : ℤ) * u 2 + (3 : ℤ) * u 3) % (17 : ℤ)) := by
        rw [show (((1 : ℕ) : ℤ) * u 0 + ((67 : ℕ) : ℤ) * u 1 + ((213 : ℕ) : ℤ) * u 2 +
            ((88 : ℕ) : ℤ) * u 3) =
          ((1 : ℤ) * u 0 + (16 : ℤ) * u 1 + (9 : ℤ) * u 2 + (3 : ℤ) * u 3) +
            (17 : ℤ) * ((0 : ℤ) * u 0 + (3 : ℤ) * u 1 + (12 : ℤ) * u 2 + (5 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((163800 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 137 55 163800 17 221 1 67 213 88 ((87, 52, 105,
          122)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 7, 11] (s45Deg1 2 5)
        ([Sum.inr (false, s45Deg2 1 56 109 107),
            Sum.inl ([(1, 0x2400880039004d0054005700560020), (4, 103)], (110, 78, 17, 94)),
            Sum.inr (true, s45Deg1 3 112),
            Sum.inr (false, s45Deg2 76 110 18 39),
            Sum.inl ([(0, 0x250049008100290059001f005c004300740037006d0081005d0042000d000b), (0,
              0xa00520062003d00550083004d00010002003c005200210052005100770026), (0,
              0x7400230043007a0001007200230020005f0033001f006d007c00770041000e), (0,
              0x5e004e0076006300300021004e0008006700520010000200720037004d0001), (0,
              0x700200011007b0029007900560049000700540013006b005e001400550017), (1,
              0x840012005400510061008300190040), (2, 0x2c000c007d0038), (3, 0x690005), (4, 45)],
              (77, 78, 127, 42)),
            Sum.inr (false, s45Deg2 87 52 26 58),
            Sum.inr (false, s45Deg2 97 126 133 110),
            Sum.inr (false, s45Deg2 114 102 85 72),
            Sum.inl ([(1, 0x1b0007007400040051007e006c005e)], (1, 50, 79, 29)),
            Sum.inr (true, s45Deg1 130 7),
            Sum.inr (false, s45Deg2 84 113 54 70),
            Sum.inl ([(0, 0x6900510033000e001e003b0074005e001b0001005500750035003800010009), (2,
              0x52001300550071), (3, 0x24005a)], (45, 38, 82, 23)),
            Sum.inr (true, s45Deg1 129 22),
            Sum.inr (false, s45Deg2 117 64 126 80),
            Sum.inl ([(0, 0x4d00060032007d00750036001a006200250075001700710065004500690069), (0,
              0x4c00230066001f005c0053002d0073006a008500570062006e002000340020), (1,
              0x3d007400400048005e0019004b004c), (2, 0x79003500330009), (4, 97)], (117, 91, 91,
              49)),
            Sum.inr (false, s45Deg1 12 3),
            Sum.inr (false, s45Deg2 27 50 70 135),
            Sum.inl ([(0, 0x40050001a0054003c00810006003e003e002a0085007a002d003900050062), (1,
              0x18007000470067004d003f0001006c), (2, 0x34005b00880071), (4, 101)], (49, 59, 66,
              3))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  exact ⟨hsub_0, hsub_1⟩

end SingmastersConjecture
