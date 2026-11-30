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
# Mordell–Weil Sieve Stage 2A S9B15 (Pillar 6)

Proves `sieve45_stage2a_s9_b15` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S9B15`). -/
theorem sieve45_stage2a_s9_b15 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (1416603988800 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0, 18]),
      (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0, 4]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)),
      [0, 15]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0, 15]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ),
      (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 +
      (17 : ℤ) * u 1 + (3 : ℤ) * u 2 + (9 : ℤ) * u 3) % (19 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]),
      (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0, 14]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)),
      [0]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (3 : ℤ) * u 1 + (18 : ℤ) * u 2 +
      (6 : ℤ) * u 3) % (19 : ℤ)).toNat) = true) :=
  by
  have hsub_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((0 : ℤ), (0 : ℤ), (0 : ℤ),
      (-1 : ℤ)), [0, 18]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0, 4]), (((-1 : ℤ), (-1 : ℤ),
      (-1 : ℤ), (-1 : ℤ)), [0, 15]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0, 15]), (((-1 : ℤ),
      (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (17 : ℤ) * u 1 + (3 : ℤ) * u 2 +
      (9 : ℤ) * u 3) % (19 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 17 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 17) ≠ 0 := by decide
      have h2 : (2 : ZMod 17) ≠ 0 := by decide
      have : Fact (Nat.Prime 17) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 17) ≠ 0) := ⟨h5⟩
      rcases hArith 17 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 17 hp h2
      rcases hComb.2.2.2.2.2.1 17 1416603988800 19 1 17 3 9 0 ((16, 0, 7, 5))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((17 : ℕ) : ℤ) * u 1 + ((3 : ℕ) : ℤ) * u 2 +
          ((9 : ℕ) : ℤ) * u 3) % (19 : ℤ)) =
          (((1 : ℤ) * u 0 + (17 : ℤ) * u 1 + (3 : ℤ) * u 2 + (9 : ℤ) * u 3) % (19 : ℤ)) := by
        push_cast; rfl
      have hmu' : m - v = ((1416603988800 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 17 7 1416603988800 19 19 1 17 3 9 ((16, 0, 7, 5)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 18] (s45Deg1 1 12)
          ([Sum.inr (false, s45Deg2 9 16 4 16),
            Sum.inl ([(3, 0xd0003)], (0, 16, 5, 0)),
            Sum.inr (false, s45Deg2 1 0 10 5),
            Sum.inr (false, s45Deg2 13 7 5 5),
            Sum.inl ([(2, 0xe0010000c0001), (4, 5)], (10, 6, 10, 12)),
            Sum.inr (false, s45Deg2 11 0 14 5),
            Sum.inr (false, s45Deg2 16 7 16 13),
            Sum.inl ([(2, 0x8000300040005), (4, 1)], (13, 4, 5, 2)),
            Sum.inr (true, s45Deg1 0 12)]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 17 7 1416603988800 19 19 1 17 3 9 ((16, 0, 7, 5)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 4] (s45Deg1 2 12)
          ([Sum.inr (false, s45Deg2 15 0 5 12),
            Sum.inr (false, s45Deg2 14 2 10 2),
            Sum.inr (false, s45Deg2 4 8 7 5),
            Sum.inr (true, s45Deg1 3 8),
            Sum.inr (false, s45Deg2 9 6 14 11),
            Sum.inl ([(1, 0xa00030005000e000800100001000e), (3, 0x6000b), (4, 6)], (14, 0, 16, 12)),
            Sum.inr (false, s45Deg2 13 3 7 5),
            Sum.inr (false, s45Deg2 0 5 14 6)]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 17 7 1416603988800 19 19 1 17 3 9 ((16, 0, 7, 5)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 15] (s45Deg1 2 5)
          ([Sum.inr (false, s45Deg2 0 5 3 11),
            Sum.inl ([(4, 8)], (13, 3, 10, 12)),
            Sum.inr (false, s45Deg2 14 0 1 5),
            Sum.inr (false, s45Deg2 1 16 11 13),
            Sum.inl ([(1, 0x9000f0005000b000b000a000b000b), (3, 0xc0010)], (9, 6, 3, 6)),
            Sum.inr (true, s45Deg1 3 9),
            Sum.inr (false, s45Deg2 4 8 10 12),
            Sum.inl ([(4, 7)], (14, 2, 7, 15)),
            Sum.inr (false, s45Deg2 15 0 12 5)]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 17 7 1416603988800 19 19 1 17 3 9 ((16, 0, 7, 5)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 15] (s45Deg1 3 8)
          ([Sum.inr (false, s45Deg2 9 6 14 11),
            Sum.inl ([(1, 0xa00030005000e000800100001000e), (3, 0x6000b), (4, 6)], (14, 0, 16, 12)),
            Sum.inr (false, s45Deg2 13 3 7 5),
            Sum.inr (false, s45Deg2 0 5 14 6),
            Sum.inr (true, s45Deg1 2 12),
            Sum.inr (false, s45Deg2 15 0 5 12),
            Sum.inr (false, s45Deg2 14 2 10 2),
            Sum.inr (false, s45Deg2 4 8 7 5)]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 17 7 1416603988800 19 19 1 17 3 9 ((16, 0, 7, 5)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 3)
          ([Sum.inr (false, s45Deg2 8 1 10 12),
            Sum.inl ([(0, 0x5000b0009000b000600060005000a00030008000a0008000b000200050007), (4,
              9)], (3, 2, 10, 15))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hsub_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)),
      [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0, 14]), (((1 : ℤ), (0 : ℤ), (2 : ℤ),
      (2 : ℤ)), [0]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)),
      [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (3 : ℤ) * u 1 +
      (18 : ℤ) * u 2 + (6 : ℤ) * u 3) % (19 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 157 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 157) ≠ 0 := by decide
      have h2 : (2 : ZMod 157) ≠ 0 := by decide
      have : Fact (Nat.Prime 157) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 157) ≠ 0) := ⟨h5⟩
      rcases hArith 157 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 157 hp h2
      rcases hComb.2.2.2.2.2.1 157 1416603988800 19 1 3 18 6 0 ((57, 145, 30, 93))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((3 : ℕ) : ℤ) * u 1 + ((18 : ℕ) : ℤ) * u 2 +
          ((6 : ℕ) : ℤ) * u 3) % (19 : ℤ)) =
          (((1 : ℤ) * u 0 + (3 : ℤ) * u 1 + (18 : ℤ) * u 2 + (6 : ℤ) * u 3) % (19 : ℤ)) := by
        push_cast; rfl
      have hmu' : m - v = ((1416603988800 : ℕ) : ℤ) • u := by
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
        exact hComb.2.2.2.2.2.2.1 157 63 1416603988800 19 19 1 3 18 6 ((57, 145, 30,
            93)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 155 5)
          ([Sum.inr (false, s45Deg2 20 67 31 95),
            Sum.inl ([(1, 0x1d0034003f009b0063000800550075)], (109, 57, 84, 16)),
            Sum.inr (false, s45Deg2 109 57 103 54),
            Sum.inr (false, s45Deg2 51 52 77 30),
            Sum.inl ([(2, 0x580085007b008d), (3, 0x69004a), (4, 104)], (4, 110, 116, 55))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 157 63 1416603988800 19 19 1 3 18 6 ((57, 145, 30,
            93)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 155 152)
          ([Sum.inr (false, s45Deg2 4 110 41 102),
            Sum.inl ([(1, 0x580021004100620007002b001f004e)], (109, 57, 54, 103)),
            Sum.inr (false, s45Deg2 109 57 73 141),
            Sum.inr (false, s45Deg2 142 10 90 133),
            Sum.inl ([(2, 0x6d0072003f007e), (3, 0x160088), (4, 141)], (20, 67, 126, 62))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 157 63 1416603988800 19 19 1 3 18 6 ((57, 145, 30,
            93)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 156 5)
          ([Sum.inr (false, s45Deg2 128 70 146 97),
            Sum.inl ([(1, 0x440093005e007e002b006f0094008d)], (108, 107, 21, 26)),
            Sum.inr (false, s45Deg2 108 107 65 70),
            Sum.inr (false, s45Deg2 53 104 38 98),
            Sum.inl ([(2, 0x1000f00010020), (3, 0x64005a), (4, 26)], (36, 88, 51, 150))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 157 63 1416603988800 19 19 1 3 18 6 ((57, 145, 30,
            93)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 156 152)
          ([Sum.inr (false, s45Deg2 36 88 106 7),
            Sum.inl ([(1, 0x76008e006c003f002f001f00280060)], (108, 107, 92, 87)),
            Sum.inr (false, s45Deg2 108 107 136 131),
            Sum.inr (false, s45Deg2 156 20 26 138),
            Sum.inl ([(2, 0x1c006c00370064), (3, 0x400024), (4, 64)], (128, 70, 11, 60))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 157 63 1416603988800 19 19 1 3 18 6 ((57, 145, 30,
            93)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 5)
          ([Sum.inr (false, s45Deg2 9 22 89 104),
            Sum.inl ([(1, 0x46000b007700820089003d007c002d)], (107, 0, 12, 5)),
            Sum.inr (false, s45Deg2 107 0 82 5),
            Sum.inr (false, s45Deg2 103 87 37 80),
            Sum.inl ([(2, 0x8800090022001b), (3, 0x530035), (4, 10)], (98, 61, 140, 151))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 157 63 1416603988800 19 19 1 3 18 6 ((57, 145, 30,
            93)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 152)
          ([Sum.inr (false, s45Deg2 98 61 17 6),
            Sum.inl ([(1, 0x29006e004500590070008500980030)], (107, 0, 75, 152)),
            Sum.inr (false, s45Deg2 107 0 145 152),
            Sum.inr (false, s45Deg2 147 62 96 70),
            Sum.inl ([(2, 0x97007900610013), (3, 0x710037), (4, 29)], (9, 22, 68, 53))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 157 63 1416603988800 19 19 1 3 18 6 ((57, 145, 30,
            93)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 5)
          ([Sum.inr (false, s45Deg2 4 69 65 61),
            Sum.inl ([(1, 0x86008400880064003d0024006e0030)], (106, 50, 134, 28)),
            Sum.inr (false, s45Deg2 106 50 26 136),
            Sum.inr (false, s45Deg2 64 12 66 105),
            Sum.inl ([(2, 0xd0056001d0089), (3, 0x53008e), (4, 59)], (10, 51, 104, 84))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 157 63 1416603988800 19 19 1 3 18 6 ((57, 145, 30,
            93)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 152)
          ([Sum.inr (false, s45Deg2 10 51 53 73),
            Sum.inl ([(1, 0x87006b003c008c002100450072005c)], (106, 50, 131, 21)),
            Sum.inr (false, s45Deg2 106 50 23 129),
            Sum.inr (false, s45Deg2 74 68 121 37),
            Sum.inl ([(2, 0x370047003f002e), (3, 0x3a0019), (4, 68)], (4, 69, 92, 96))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 157 63 1416603988800 19 19 1 3 18 6 ((57, 145, 30,
            93)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 152)
          ([Sum.inr (false, s45Deg2 96 132 137 113),
            Sum.inl ([(3, 0x88000d), (4, 135)], (100, 17, 5, 109)),
            Sum.inr (false, s45Deg1 131 122),
            Sum.inr (false, s45Deg2 29 117 76 13),
            Sum.inl ([(3, 0x2e003b), (4, 83)], (105, 100, 137, 35)),
            Sum.inr (false, s45Deg2 105 100 66 20),
            Sum.inr (false, s45Deg2 27 97 35 154),
            Sum.inl ([(3, 0x900020), (4, 150)], (133, 113, 58, 60)),
            Sum.inr (false, s45Deg2 133 113 71 84),
            Sum.inr (false, s45Deg2 99 72 79 78),
            Sum.inl ([(3, 0x8e0023)], (87, 139, 63, 55))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 157 63 1416603988800 19 19 1 3 18 6 ((57, 145, 30,
            93)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 14] (s45Deg1 2 5)
          ([Sum.inr (false, s45Deg2 87 139 94 102),
            Sum.inl ([(3, 0x63002b), (4, 143)], (133, 113, 86, 73)),
            Sum.inr (false, s45Deg2 133 113 99 97),
            Sum.inr (false, s45Deg2 92 139 108 69),
            Sum.inl ([(3, 0x180011), (4, 9)], (105, 100, 91, 137)),
            Sum.inr (false, s45Deg2 105 100 20 122),
            Sum.inr (false, s45Deg2 146 20 36 11),
            Sum.inl ([(3, 0x260034)], (29, 117, 81, 144)),
            Sum.inr (true, s45Deg1 131 35),
            Sum.inr (false, s45Deg2 100 17 152 48),
            Sum.inl ([(3, 0x660080), (4, 82)], (96, 132, 20, 44))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 157 63 1416603988800 19 19 1 3 18 6 ((57, 145, 30,
            93)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 3 25)
          ([Sum.inr (false, s45Deg2 144 3 62 134),
            Sum.inl ([(1, 0x7c002a0061006b009b0002007d0080)], (104, 150, 9, 155)),
            Sum.inr (false, s45Deg2 104 150 20 122),
            Sum.inr (false, s45Deg2 81 58 52 73),
            Sum.inl ([(2, 0x4e003400270061), (3, 0x6e003a), (4, 132)], (141, 6, 134, 48))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 157 63 1416603988800 19 19 1 3 18 6 ((57, 145, 30,
            93)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 118)
          ([Sum.inr (false, s45Deg2 29 71 136 99),
            Sum.inl ([(1, 0x8d0051007f004b0052004900810065)], (100, 36, 88, 130)),
            Sum.inr (false, s45Deg2 100 36 27 86),
            Sum.inr (false, s45Deg2 14 103 16 121),
            Sum.inl ([(2, 0x5c0034000c0015), (3, 0x4008e), (4, 149)], (113, 55, 110, 99))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  exact ⟨hsub_0, hsub_1⟩

end SingmastersConjecture
