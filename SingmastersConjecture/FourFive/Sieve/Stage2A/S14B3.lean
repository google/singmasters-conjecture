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
# Mordell–Weil Sieve Stage 2A S14B3 (Pillar 6)

Proves `sieve45_stage2a_s14_b3` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S14B3`). -/
theorem sieve45_stage2a_s14_b3 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (109626652134838238400 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0, 11, 15,
      21]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0, 2, 8]), (((0 : ℤ), (1 : ℤ), (0 : ℤ),
      (0 : ℤ)), [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ),
      (0 : ℤ)), [0, 16]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0,
      7])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (9 : ℤ) * u 1 +
      (13 : ℤ) * u 2 + (4 : ℤ) * u 3) % (23 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0, 15,
      17]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)),
      [0, 4, 10, 12])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 +
      (9 : ℤ) * u 1 + (13 : ℤ) * u 2 + (4 : ℤ) * u 3) % (23 : ℤ)).toNat) = true) :=
  by
  have hsub_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0, 11, 15, 21]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0, 2, 8]), (((0 : ℤ), (1 : ℤ),
      (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ),
      (1 : ℤ), (0 : ℤ)), [0, 16]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0,
      7])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (9 : ℤ) * u 1 +
      (13 : ℤ) * u 2 + (4 : ℤ) * u 3) % (23 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 13 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 13) ≠ 0 := by decide
      have h2 : (2 : ZMod 13) ≠ 0 := by decide
      have : Fact (Nat.Prime 13) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 13) ≠ 0) := ⟨h5⟩
      rcases hArith 13 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 13 hp h2
      rcases hComb.2.2.2.2.2.1 13 109626652134838238400 23 1 9 13 4 0 ((4, 3, 7, 2))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((9 : ℕ) : ℤ) * u 1 + ((13 : ℕ) : ℤ) * u 2 +
          ((4 : ℕ) : ℤ) * u 3) % (23 : ℤ)) =
          (((1 : ℤ) * u 0 + (9 : ℤ) * u 1 + (13 : ℤ) * u 2 + (4 : ℤ) * u 3) % (23 : ℤ)) := by
        push_cast; rfl
      have hmu' : m - v = ((109626652134838238400 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13 8 109626652134838238400 23 23 1 9 13 4 ((4, 3, 7,
            2)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by
                              rw [hv2]; decide)
                                  (by rw [hv3]; decide) hpt_ex [0, 11, 15, 21] (s45Deg1 11 5)
          ([Sum.inr (false, s45Deg2 9 4 12 7),
            Sum.inl ([(2, 0x8000b00030007), (4, 9)], (6, 5, 7, 12)),
            Sum.inr (false, s45Deg2 8 2 2 0),
            Sum.inr (false, s45Deg2 4 4 1 10),
            Sum.inl ([(3, 0xc000b)], (1, 11, 12, 6)),
            Sum.inr (true, s45Deg1 7 2),
            Sum.inr (false, s45Deg2 11 1 10 8),
            Sum.inl ([(4, 10)], (1, 0, 0, 5)),
            Sum.inr (false, s45Deg2 3 0 8 5),
            Sum.inr (true, s45Deg1 2 8),
            Sum.inr (false, s45Deg2 0 9 9 0),
            Sum.inl ([(2, 0x90002000a0005)], (8, 12, 9, 0)),
            Sum.inr (true, s45Deg1 1 8),
            Sum.inr (false, s45Deg2 5 7 1 4)]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13 8 109626652134838238400 23 23 1 9 13 4 ((4, 3, 7,
            2)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by
                              rw [hv2]; decide)
                                  (by rw [hv3]; decide) hpt_ex [0, 2, 8] (s45Deg1 11 8)
          ([Sum.inr (false, s45Deg2 5 7 12 9),
            Sum.inr (true, s45Deg1 1 5),
            Sum.inr (false, s45Deg2 8 12 4 0),
            Sum.inl ([(2, 0x5000300080001)], (0, 9, 4, 0)),
            Sum.inr (true, s45Deg1 2 5),
            Sum.inr (false, s45Deg2 3 0 5 8),
            Sum.inr (false, s45Deg2 1 0 0 8),
            Sum.inr (false, s45Deg2 11 1 3 5),
            Sum.inr (false, s45Deg1 7 11),
            Sum.inr (false, s45Deg2 1 11 1 7),
            Sum.inl ([(3, 0x80003), (4, 5)], (8, 2, 11, 0)),
            Sum.inr (false, s45Deg2 6 5 6 1),
            Sum.inr (false, s45Deg2 4 1 4 0),
            Sum.inl ([(2, 0x7000c00050007)], (9, 4, 1, 6))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13 8 109626652134838238400 23 23 1 9 13 4 ((4, 3, 7,
            2)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 12 5)
          ([Sum.inr (false, s45Deg1 10 7),
            Sum.inr (false, s45Deg2 11 0 0 8),
            Sum.inl ([(0, 0x500070006000a00050002000700010004000600060009000a000b00060003), (2,
              0x9000a000b000b)], (2, 11, 3, 5))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13 8 109626652134838238400 23 23 1 9 13 4 ((4, 3, 7,
            2)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 12 8)
          ([Sum.inr (false, s45Deg2 2 11 10 8),
            Sum.inl ([(0, 0x9000200070004000a00080006000b00040008000b0005000b00050003000a), (2,
              0xc0006000b0009)], (11, 0, 0, 5)),
            Sum.inr (false, s45Deg1 10 6)]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13 8 109626652134838238400 23 23 1 9 13 4 ((4, 3, 7,
            2)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 16] (s45Deg1 0 5)
          ([Sum.inr (false, s45Deg2 1 7 3 2),
            Sum.inr (false, s45Deg2 12 11 0 8),
            Sum.inr (false, s45Deg2 5 4 6 11),
            Sum.inr (false, s45Deg2 7 12 7 2),
            Sum.inr (false, s45Deg2 0 8 8 11),
            Sum.inl ([(3, 0x2000b)], (2, 10, 7, 1)),
            Sum.inr (false, s45Deg2 0 12 0 8),
            Sum.inr (false, s45Deg2 5 6 12 3),
            Sum.inr (false, s45Deg2 3 2 3 11),
            Sum.inr (false, s45Deg2 3 4 1 6),
            Sum.inl ([(4, 9)], (11, 10, 12, 4)),
            Sum.inr (false, s45Deg2 0 4 12 4),
            Sum.inr (false, s45Deg2 12 8 2 8),
            Sum.inl ([(4, 1)], (2, 12, 8, 4)),
            Sum.inr (true, s45Deg1 8 3),
            Sum.inr (false, s45Deg2 11 10 5 10),
            Sum.inr (false, s45Deg2 0 4 3 3),
            Sum.inr (false, s45Deg2 11 7 0 10),
            Sum.inl ([(4, 2)], (9, 5, 10, 10)),
            Sum.inr (false, s45Deg2 7 6 9 4),
            Sum.inr (false, s45Deg2 3 7 9 7)]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13 8 109626652134838238400 23 23 1 9 13 4 ((4, 3, 7,
            2)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 7] (s45Deg1 0 8)
          ([Sum.inr (false, s45Deg2 3 7 4 6),
            Sum.inl ([(4, 2)], (7, 6, 4, 9)),
            Sum.inr (false, s45Deg2 9 5 3 3),
            Sum.inr (false, s45Deg2 11 7 0 3),
            Sum.inl ([(4, 10)], (0, 4, 10, 10)),
            Sum.inr (false, s45Deg2 11 10 8 3),
            Sum.inr (true, s45Deg1 8 10),
            Sum.inr (false, s45Deg2 2 12 5 9),
            Sum.inl ([(3, 0x20004)], (0, 4, 1, 9)),
            Sum.inr (false, s45Deg2 11 10 1 9),
            Sum.inr (false, s45Deg2 3 4 12 7),
            Sum.inl ([(4, 6)], (3, 2, 10, 2)),
            Sum.inr (false, s45Deg2 5 6 1 10),
            Sum.inr (false, s45Deg2 0 12 0 5),
            Sum.inr (false, s45Deg2 2 10 6 12),
            Sum.inr (false, s45Deg2 9 9 7 6),
            Sum.inl ([(3, 0x30007)], (7, 12, 6, 11)),
            Sum.inr (false, s45Deg2 5 4 7 2),
            Sum.inr (false, s45Deg2 12 11 0 5),
            Sum.inr (false, s45Deg2 1 7 10 11)]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hsub_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((-1 : ℤ), (-1 : ℤ), (-1 : ℤ),
      (-1 : ℤ)), [0, 15, 17]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]), (((-1 : ℤ), (1 : ℤ),
      (1 : ℤ), (-1 : ℤ)), [0, 4, 10, 12])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (9 : ℤ) * u 1 + (13 : ℤ) * u 2 +
      (4 : ℤ) * u 3) % (23 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 13 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 13) ≠ 0 := by decide
      have h2 : (2 : ZMod 13) ≠ 0 := by decide
      have : Fact (Nat.Prime 13) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 13) ≠ 0) := ⟨h5⟩
      rcases hArith 13 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 13 hp h2
      rcases hComb.2.2.2.2.2.1 13 109626652134838238400 23 1 9 13 4 0 ((4, 3, 7, 2))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((9 : ℕ) : ℤ) * u 1 + ((13 : ℕ) : ℤ) * u 2 +
          ((4 : ℕ) : ℤ) * u 3) % (23 : ℤ)) =
          (((1 : ℤ) * u 0 + (9 : ℤ) * u 1 + (13 : ℤ) * u 2 + (4 : ℤ) * u 3) % (23 : ℤ)) := by
        push_cast; rfl
      have hmu' : m - v = ((109626652134838238400 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13 8 109626652134838238400 23 23 1 9 13 4 ((4, 3, 7,
            2)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by
                              rw [hv2]; decide)
                                  (by rw [hv3]; decide) hpt_ex [0, 15, 17] (s45Deg1 2 5)
          ([Sum.inr (false, s45Deg2 3 0 5 8),
            Sum.inr (false, s45Deg2 1 0 0 8),
            Sum.inr (false, s45Deg2 11 1 3 5),
            Sum.inr (false, s45Deg1 7 11),
            Sum.inr (false, s45Deg2 1 11 1 7),
            Sum.inl ([(3, 0x80003), (4, 5)], (8, 2, 11, 0)),
            Sum.inr (false, s45Deg2 6 5 6 1),
            Sum.inr (false, s45Deg2 4 1 4 0),
            Sum.inl ([(2, 0x7000c00050007)], (9, 4, 1, 6)),
            Sum.inr (true, s45Deg1 11 8),
            Sum.inr (false, s45Deg2 5 7 12 9),
            Sum.inr (true, s45Deg1 1 5),
            Sum.inr (false, s45Deg2 8 12 4 0),
            Sum.inl ([(2, 0x5000300080001)], (0, 9, 4, 0))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13 8 109626652134838238400 23 23 1 9 13 4 ((4, 3, 7,
            2)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 3 12)
          ([Sum.inr (false, s45Deg2 4 9 6 5),
            Sum.inl ([(2, 0x3000400090005)], (3, 0, 4, 5)),
            Sum.inr (false, s45Deg2 1 0 10 5),
            Sum.inr (false, s45Deg2 6 11 9 5),
            Sum.inl ([(4, 4)], (5, 1, 7, 2)),
            Sum.inr (false, s45Deg1 9 0),
            Sum.inr (false, s45Deg2 5 1 6 11),
            Sum.inl ([(3, 0x90001)], (1, 0, 3, 8)),
            Sum.inr (false, s45Deg2 3 0 9 8),
            Sum.inr (false, s45Deg2 7 2 9 7),
            Sum.inl ([(3, 0x4000a), (4, 8)], (4, 9, 7, 8)),
            Sum.inr (false, s45Deg1 3 1),
            Sum.inr (false, s45Deg2 6 5 2 7),
            Sum.inr (false, s45Deg2 8 2 5 9),
            Sum.inr (false, s45Deg2 8 2 8 4),
            Sum.inr (false, s45Deg2 6 5 11 6)]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13 8 109626652134838238400 23 23 1 9 13 4 ((4, 3, 7,
            2)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by
                              rw [hv2]; decide)
                                  (by rw [hv3]; decide) hpt_ex [0, 4, 10, 12] (s45Deg1 7 2)
          ([Sum.inr (false, s45Deg2 11 1 10 8),
            Sum.inl ([(4, 10)], (1, 0, 0, 5)),
            Sum.inr (false, s45Deg2 3 0 8 5),
            Sum.inr (true, s45Deg1 2 8),
            Sum.inr (false, s45Deg2 0 9 9 0),
            Sum.inl ([(2, 0x90002000a0005)], (8, 12, 9, 0)),
            Sum.inr (true, s45Deg1 1 8),
            Sum.inr (false, s45Deg2 5 7 1 4),
            Sum.inr (true, s45Deg1 11 5),
            Sum.inr (false, s45Deg2 9 4 12 7),
            Sum.inl ([(2, 0x8000b00030007), (4, 9)], (6, 5, 7, 12)),
            Sum.inr (false, s45Deg2 8 2 2 0),
            Sum.inr (false, s45Deg2 4 4 1 10),
            Sum.inl ([(3, 0xc000b)], (1, 11, 12, 6))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  exact ⟨hsub_0, hsub_1⟩

end SingmastersConjecture
