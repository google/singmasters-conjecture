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
# Mordell–Weil Sieve Stage 2A S1B3 (Pillar 6)

Proves `sieve45_stage2a_s1_b3` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S1B3`). -/
theorem sieve45_stage2a_s1_b3 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (163800 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0, 9]),
      (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0, 8]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0, 13]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0,
      6]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)),
      [0]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (9 : ℤ) * u 1 + (3 : ℤ) * u 2 +
      (1 : ℤ) * u 3) % (17 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0, 1, 5,
      6]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0]), (((81900 : ℤ), (81900 : ℤ), (0 : ℤ),
      (81901 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 +
      (14 : ℤ) * u 1 + (15 : ℤ) * u 2 + (2 : ℤ) * u 3) % (17 : ℤ)).toNat) = true) :=
  by
  have hsub_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)),
      [0, 9]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0, 8]), (((0 : ℤ), (0 : ℤ), (0 : ℤ),
      (1 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0, 13]), (((1 : ℤ), (1 : ℤ),
      (1 : ℤ), (1 : ℤ)), [0, 6]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ),
      (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)),
      [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (9 : ℤ) * u 1 +
      (3 : ℤ) * u 2 + (1 : ℤ) * u 3) % (17 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 41 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 41) ≠ 0 := by decide
      have h2 : (2 : ZMod 41) ≠ 0 := by decide
      have : Fact (Nat.Prime 41) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 41) ≠ 0) := ⟨h5⟩
      rcases hArith 41 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 41 hp h2
      rcases hComb.2.2.2.2.2.1 41 163800 17 1 9 3 1 0 ((37, 13, 29, 37))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((9 : ℕ) : ℤ) * u 1 + ((3 : ℕ) : ℤ) * u 2 +
          ((1 : ℕ) : ℤ) * u 3) % (17 : ℤ)) =
          (((1 : ℤ) * u 0 + (9 : ℤ) * u 1 + (3 : ℤ) * u 2 + (1 : ℤ) * u 3) % (17 : ℤ)) := by
        push_cast; rfl
      have hmu' : m - v = ((163800 : ℕ) : ℤ) • u := by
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
        exact hComb.2.2.2.2.2.2.1 41 33 163800 17 17 1 9 3 1 ((37, 13, 29, 37)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 39 5)
          ([Sum.inr (false, s45Deg2 18 5 7 17),
            Sum.inl ([(2, 0x7000400180007)], (40, 8, 29, 3)),
            Sum.inr (false, s45Deg2 12 3 13 6),
            Sum.inr (false, s45Deg2 36 8 32 18),
            Sum.inl ([(1, 0x700120017001c0016000a000c001f), (4, 31)], (10, 15, 2, 39))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 41 33 163800 17 17 1 9 3 1 ((37, 13, 29, 37)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 39 36)
          ([Sum.inr (false, s45Deg2 10 15 39 2),
            Sum.inl ([(1, 0x1b0024002200060009001f00130010), (3, 0x30020)], (12, 3, 28, 35)),
            Sum.inr (false, s45Deg2 40 8 12 38),
            Sum.inr (false, s45Deg2 15 27 19 28),
            Sum.inl ([(3, 0x230014), (4, 3)], (18, 5, 34, 24))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 41 33 163800 17 17 1 9 3 1 ((37, 13, 29, 37)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 40 5)
          ([Sum.inr (false, s45Deg2 26 35 7 14),
            Sum.inl ([(1, 0xa001e0025001f0024000300150010), (2, 0x1c002500140018), (3, 0xe0009),
              (4, 2)], (34, 6, 20, 16))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 41 33 163800 17 17 1 9 3 1 ((37, 13, 29, 37)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 40 36)
          ([Sum.inr (false, s45Deg2 34 6 21 25),
            Sum.inl ([(1, 0x2002300250017001a001400030015), (2, 0x50002001f000b), (3, 0x27001e),
              (4, 5)], (26, 35, 34, 27))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 41 33 163800 17 17 1 9 3 1 ((37, 13, 29, 37)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 9] (s45Deg1 0 5)
          ([Sum.inr (false, s45Deg2 27 38 24 15),
            Sum.inl ([(2, 0xd001f0008001c), (4, 2)], (0, 31, 22, 8)),
            Sum.inr (false, s45Deg2 28 28 39 34),
            Sum.inr (false, s45Deg2 22 22 0 38),
            Sum.inr (true, s45Deg1 26 12),
            Sum.inr (false, s45Deg2 30 40 12 4),
            Sum.inl ([(2, 0x110025000c0022), (4, 9)], (9, 5, 35, 34)),
            Sum.inr (false, s45Deg2 22 7 31 5)]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 41 33 163800 17 17 1 9 3 1 ((37, 13, 29, 37)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 8] (s45Deg1 0 36)
          ([Sum.inr (false, s45Deg2 22 7 10 36),
            Sum.inr (false, s45Deg2 9 5 6 7),
            Sum.inr (false, s45Deg2 17 2 36 19),
            Sum.inl ([(2, 0xc001b0001000c)], (30, 40, 29, 37)),
            Sum.inr (true, s45Deg1 26 29),
            Sum.inr (false, s45Deg2 22 22 0 3),
            Sum.inl ([(4, 35)], (28, 28, 2, 7)),
            Sum.inr (false, s45Deg2 0 31 19 33),
            Sum.inr (false, s45Deg2 37 7 25 33),
            Sum.inl ([(2, 0xe00200012001b)], (27, 38, 17, 26))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 41 33 163800 17 17 1 9 3 1 ((37, 13, 29, 37)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 5)
          ([Sum.inr (false, s45Deg2 37 4 12 22),
            Sum.inl ([(3, 0x12001a)], (3, 38, 3, 32)),
            Sum.inr (false, s45Deg1 20 38),
            Sum.inr (false, s45Deg2 32 19 17 39),
            Sum.inl ([(1, 0x110023001200120006000500200010), (3, 0x19001f), (4, 38)], (36, 35, 26,
              21))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 41 33 163800 17 17 1 9 3 1 ((37, 13, 29, 37)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 13] (s45Deg1 1 36)
          ([Sum.inr (false, s45Deg2 36 35 15 20),
            Sum.inl ([(1, 0x11000a0001000b001d00200019000e), (3, 0x250017), (4, 18)], (32, 19, 24,
              2)),
            Sum.inr (true, s45Deg1 20 3),
            Sum.inr (false, s45Deg2 3 38 38 9),
            Sum.inl ([(3, 0x260017)], (37, 4, 29, 19))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 41 33 163800 17 17 1 9 3 1 ((37, 13, 29, 37)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 6] (s45Deg1 2 36)
          ([Sum.inr (false, s45Deg2 38 2 10 26),
            Sum.inl ([(2, 0x15000e0021000e)], (18, 4, 29, 37)),
            Sum.inr (true, s45Deg1 14 8),
            Sum.inr (false, s45Deg2 19 10 27 27),
            Sum.inl ([(1, 0x270017001400030022000800180024), (4, 20)], (27, 2, 11, 9))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 41 33 163800 17 17 1 9 3 1 ((37, 13, 29, 37)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 5)
          ([Sum.inr (false, s45Deg2 27 2 30 32),
            Sum.inl ([(1, 0x300150011001c0017002500140005), (4, 4)], (19, 10, 14, 14)),
            Sum.inr (false, s45Deg1 14 33),
            Sum.inr (false, s45Deg2 18 4 12 4),
            Sum.inl ([(2, 0xe002100130005)], (38, 2, 31, 15))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 41 33 163800 17 17 1 9 3 1 ((37, 13, 29, 37)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 3 25)
          ([Sum.inr (false, s45Deg2 17 32 5 25),
            Sum.inl ([(2, 0xd002000050010), (4, 1)], (27, 16, 12, 4)),
            Sum.inr (false, s45Deg2 40 6 2 18),
            Sum.inr (false, s45Deg2 33 39 29 12),
            Sum.inl ([(2, 0x1400160003000d)], (14, 12, 35, 5)),
            Sum.inr (false, s45Deg2 1 32 18 28),
            Sum.inr (false, s45Deg2 34 24 10 2),
            Sum.inl ([(4, 5)], (12, 0, 1, 36)),
            Sum.inr (false, s45Deg2 25 0 6 36)]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 41 33 163800 17 17 1 9 3 1 ((37, 13, 29, 37)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 29)
          ([Sum.inr (false, s45Deg2 6 36 3 12),
            Sum.inl ([(1, 0x240002001700090021001a00160028), (2, 0x7000200210010), (3, 0x250009),
              (4, 9)], (7, 12, 28, 11))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hsub_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)),
      [0, 1, 5, 6]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0]), (((81900 : ℤ), (81900 : ℤ),
      (0 : ℤ), (81901 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (14 : ℤ) * u 1 + (15 : ℤ) * u 2 +
      (2 : ℤ) * u 3) % (17 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 157 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 157) ≠ 0 := by decide
      have h2 : (2 : ZMod 157) ≠ 0 := by decide
      have : Fact (Nat.Prime 157) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 157) ≠ 0) := ⟨h5⟩
      rcases hArith 157 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 157 hp h2
      rcases hComb.2.2.2.2.2.1 157 163800 323 1 269 151 291 0 ((124, 129, 67, 47))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((269 : ℕ) : ℤ) * u 1 + ((151 : ℕ) : ℤ) * u 2 +
          ((291 : ℕ) : ℤ) * u 3) % (17 : ℤ)) =
          (((1 : ℤ) * u 0 + (14 : ℤ) * u 1 + (15 : ℤ) * u 2 + (2 : ℤ) * u 3) % (17 : ℤ)) := by
        rw [show (((1 : ℕ) : ℤ) * u 0 + ((269 : ℕ) : ℤ) * u 1 + ((151 : ℕ) : ℤ) * u 2 +
            ((291 : ℕ) : ℤ) * u 3) =
          ((1 : ℤ) * u 0 + (14 : ℤ) * u 1 + (15 : ℤ) * u 2 + (2 : ℤ) * u 3) +
            (17 : ℤ) * ((0 : ℤ) * u 0 + (15 : ℤ) * u 1 + (8 : ℤ) * u 2 + (17 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((163800 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 157 63 163800 17 323 1 269 151 291 ((124, 129, 67,
            47)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by
                              rw [hv2]; decide)
                                  (by rw [hv3]; decide) hpt_ex [0, 1, 5, 6] (s45Deg1 3 25)
          ([Sum.inr (false, s45Deg2 7 133 131 67),
            Sum.inl ([(2, 0x7f001d00910031)], (77, 148, 127, 143)),
            Sum.inr (true, s45Deg1 138 94),
            Sum.inr (false, s45Deg2 20 34 104 156),
            Sum.inl ([(0, 0x2600410086001c007b0041000f00720092007c001b001d005d007900370038), (0,
              0x4a007a00810076004f0091008100340007006400410035009500120040000e), (0,
              0x83003e0041007c004500600056006000780097003f002b007c003a00780043), (0,
              0x49001c000a00330004000c001500530050003a00780057009b002e0096007c), (0,
              0x5003a006a004f007300180024002a00310055001e00520096003200760065), (0,
              0x8a0074001c001a0049005a0077001000260067005400210081003b00670076), (0,
              0x55001b001e008a00280077001400930037000b005d0018008e007b00310099)], (155, 75, 100,
              106)),
            Sum.inr (true, s45Deg1 31 120),
            Sum.inr (false, s45Deg2 109 71 70 85),
            Sum.inl ([(3, 0x750045)], (145, 71, 115, 49)),
            Sum.inr (true, s45Deg1 15 106),
            Sum.inr (false, s45Deg2 152 108 83 76),
            Sum.inl ([(1, 0x44003d003800820007000d00410014), (3, 0x630048), (4, 13)], (104, 150, 9,
              155)),
            Sum.inr (true, s45Deg1 100 136),
            Sum.inr (false, s45Deg2 153 20 134 15),
            Sum.inl ([(0, 0x6c0078003d004800540030002f0038003e006e005200860085003d00660069), (0,
              0x490031000f00550082001000510055001200610092000f0015009200050039), (0,
              0x10007b0097005e001000460018003e0060001b003a00410038008d00500044), (0,
              0x4d0020005400470006009500800039000e0090000d0083004e000c00270086), (0,
              0x6a000d0002008e000d00590042008a007c001700470064002c00240028008b), (0,
              0x670095006b000900900001007c00360005000a009a000100770092009a0001), (0,
              0x2c0022001900110075004e008d000200230005006500700008001400890068), (0,
              0x3a0055006100380038000d000400850064006c0073008400970068002c0095), (0,
              0x7a004c0080003500360019005a000d005a0050008800670041001f00680044), (0,
              0xe002100760052004b004900350059004b003900460088003300680034001d), (0,
              0x3e0064002d00920016004d0067000f0072008600970068009c009a0094004d), (1,
              0x3a004e00210023000b00140044001f)], (89, 6, 136, 128))]) (by rfl)
              (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 157 63 163800 17 323 1 269 151 291 ((124, 129, 67,
            47)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 118)
          ([Sum.inr (false, s45Deg2 99 155 80 89),
            Sum.inl ([(0, 0x1a00010075006a00170043006d007e0047001a0081009900350070000e001d), (0,
              0x1d001b0073001a003b005c008a00860035005200160012000e000d00260039), (0,
              0x3a003100790027004b002f002d0092003000980039003c000500280017003f), (0,
              0x7a0061007a002d007e009600150031004200180018001b0043006c003c0065), (0,
              0x660072003500830016003a006b004c00440043005b00760024009700070083), (0,
              0x340071008c0061008d007100800080004d00610027002c009500950081006b), (0,
              0x7f008a0079003c0076003a002a0022001d003a0086005c001d007a0037006d), (0,
              0x910072007a007f007f007200400077000700330049003f0042008e00040012), (0,
              0x8b0078003d0033002c008f0026004e00370013000900460004005a000f005b), (0,
              0x9c0051007000040022006d0024007e002100610035007300230042002b0036), (0,
              0x1d00700075008f003b007b000f001400770012001a008e0055005600220019), (0,
              0x360093005000660064007e002400670046003d0084006e00670067001a0089), (0,
              0x4b003f001d005f009c009100800097005500850050005d003c008d002e0049), (0,
              0x1e000a004d0058001b008f003e007f006d001900560065006c004a0005004a), (0,
              0x71006100420019003b007c004f00390053002e004b0004002300850062008e), (0,
              0x5f00680030003d002f004e0074005800550017009800550094003d003a0043)], (155, 15, 112,
              143)),
            Sum.inl ([(0, 0xa005c00720037002a00880069007d0099005a005700970052003900930004), (0,
              0x3b0043003c006a005900860025000f000a0058000d00160056005800190048), (0,
              0x510076007e0026003d0020004a004a003a008e006100180050000200090020), (0,
              0x2800790056006c008e005a00820039009b003d005e004b003d0021002c000a), (4, 9)], (118, 2,
              121, 91))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 157 63 163800 17 323 1 269 151 291 ((124, 129, 67,
            47)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by
                              rw [hv2]; decide)
                                  (by rw [hv3]; decide) hpt_ex [0] (s45Deg2 114 89 129 70)
          ([Sum.inl ([(0, 0xe004e00370086005a0002008d002b00990027001000980093008c003d005a), (0,
            0x85000d005c00760076004300400087004200300072003800520032007b0094), (0,
            0x670008008c001d00860069002b002200930044005a009c0046006700520052), (0,
            0x6c0014007e003d001100570004002d005c001b006a00630043008c001d0087), (0,
            0x9b0061008f006300730046000a008c00060092004d008f0099001c00140051), (0,
            0x52001d008b003e0076007100290084003c001f006e002e0068005c001d0042), (0,
            0x5a00430068002b003e0019001f005f003e00400020006e0070009100970060), (0,
            0x36003b00370082001d003200450080008400760092004f004e00710054007e), (0,
            0x14009a0080004f005e0051001a0087000700460023002900210067002f0055), (0,
            0x29004e007f0094001b0056003f006d00200022008700880022007a0005002e), (0,
            0x1a0061006a001e008c0047004b008a00290051001900570024000600830036), (0,
            0x7e009b005d00730044004900540047004500380017002c0045005c00010067), (1,
            0x6e00980032003d00380012007d0033), (3, 0x760022), (4, 124)], (26, 29, 141, 36)),
            Sum.inr (true, s45Deg1 1 5),
            Sum.inr (false, s45Deg2 113 65 36 67),
            Sum.inl ([(0, 0x7f007c0036008c00850016003a003100550091004d00890056005b00610015), (0,
              0x8a0046006b0010007500780084003e002e003700730061008e001e002a0045), (0,
              0x21008400500042003d005f008000050040007e007b00670007005a000f0047), (0,
              0x15001f001f001c0071008f001a00020070006d000a0047007f0071000f0041), (0,
              0x250022006d005100180046000900050083004700050021003d008200180092), (0,
              0x79004e0013001a0019001c006500540074004f0010007e009b006e00030086), (0,
              0x9800170094000b006500410006001000750053001400290044004a00410061), (2,
              0x5c00730053001f), (4, 64)], (5, 150, 134, 109))]) (by rfl)
              (by rw [hv0, hv1, hv2, hv3]; rfl)
  exact ⟨hsub_0, hsub_1⟩

end SingmastersConjecture
