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
# Mordell–Weil Sieve Stage 2A S17B2 (Pillar 6)

Proves `sieve45_stage2a_s17_b2` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S17B2`). -/
theorem sieve45_stage2a_s17_b2 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (511846838817559735089600 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0,
      12]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0, 1]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)),
      [0, 1]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0, 12]), (((1 : ℤ), (0 : ℤ), (2 : ℤ),
      (2 : ℤ)), [0]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)),
      [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (8 : ℤ) * u 1 +
      (4 : ℤ) * u 2 + (3 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0, 1]),
      (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0, 12]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)),
      [0]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (5 : ℤ) * u 2 +
      (10 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]),
      (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]),
      (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (1 : ℤ) * u 2 +
      (9 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) :=
  by
  have hblk_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)),
      [0, 12]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0, 1]), (((1 : ℤ), (1 : ℤ), (1 : ℤ),
      (1 : ℤ)), [0, 1]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0, 12]), (((1 : ℤ), (0 : ℤ),
      (2 : ℤ), (2 : ℤ)), [0]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)),
      [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (8 : ℤ) * u 1 +
      (4 : ℤ) * u 2 + (3 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) ∧ (∀ a : List ℕ, ((v 0, v 1, v 2,
      v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ),
      (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ),
      (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ),
      (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ),
      (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0, 1]), (((-1 : ℤ), (-1 : ℤ),
      (-1 : ℤ), (-1 : ℤ)), [0, 12]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]), (((-1 : ℤ),
      (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (5 : ℤ) * u 2 +
      (10 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hl_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ),
          (0 : ℤ)), [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ),
          (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ),
          (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]),
          (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0, 12]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)),
          [0, 1]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0, 1]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ),
          (-1 : ℤ)), [0, 12]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]), (((-1 : ℤ), (1 : ℤ),
          (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
          a.any (Nat.beq (((1 : ℤ) * u 0 + (8 : ℤ) * u 1 + (4 : ℤ) * u 2 +
          (3 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) := by
        have hp : Sieve45GoodPrime 131 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
        have h5 : (5 : ZMod 131) ≠ 0 := by decide
        have h2 : (2 : ZMod 131) ≠ 0 := by decide
        have : Fact (Nat.Prime 131) := ⟨hp.1⟩
        have : Fact ((5 : ZMod 131) ≠ 0) := ⟨h5⟩
        rcases hArith 131 hp h2 with ⟨valid, toJ, hM⟩
        have hpt_ex := hgp 131 hp h2
        rcases hComb.2.2.2.2.2.1 131 511846838817559735089600 13 1 8 4 3 0 ((128, 2, 0, 5))
          h2 valid toJ hM
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
          ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
        have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((8 : ℕ) : ℤ) * u 1 + ((4 : ℕ) : ℤ) * u 2 +
            ((3 : ℕ) : ℤ) * u 3) % (13 : ℤ)) =
            (((1 : ℤ) * u 0 + (8 : ℤ) * u 1 + (4 : ℤ) * u 2 + (3 : ℤ) * u 3) % (13 : ℤ)) := by
          push_cast; rfl
        have hmu' : m - v = ((511846838817559735089600 : ℕ) : ℤ) • u := by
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
            | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
            | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 131 105 511846838817559735089600 13 13 1 8 4 3 ((128, 2, 0,
              5)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 129 5)
            ([Sum.inr (false, s45Deg2 1 0 0 126),
              Sum.inl ([(1, 0x24007e0050004500780006003c0003), (3, 0x2b0012), (4, 117)], (70, 48,
                39, 87))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 131 105 511846838817559735089600 13 13 1 8 4 3 ((128, 2, 0,
              5)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 129 126)
            ([Sum.inr (false, s45Deg2 70 48 92 44),
              Sum.inl ([(1, 0x550039000d001f005900110035000c), (3, 0x31001d), (4, 99)], (1, 0, 0,
                5))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 131 105 511846838817559735089600 13 13 1 8 4 3 ((128, 2, 0,
              5)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 130 5)
            ([Sum.inr (false, s45Deg2 2 0 0 126),
              Sum.inl ([(1, 0x6d000500310054007c0062005b006a), (3, 0xd005d), (4, 103)], (16, 75,
                119, 83))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 131 105 511846838817559735089600 13 13 1 8 4 3 ((128, 2, 0,
              5)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 130 126)
            ([Sum.inr (false, s45Deg2 16 75 12 48),
              Sum.inl ([(1, 0x77000f003000410069000a0079002f), (3, 0x35005a), (4, 85)], (2, 0, 0,
                5))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 131 105 511846838817559735089600 13 13 1 8 4 3 ((128, 2, 0,
              5)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 5)
            ([Sum.inr (false, s45Deg2 3 2 0 126),
              Sum.inl ([(1, 0x32003f00440047007500180067002c), (3, 0x100081), (4, 130)], (129, 17,
                5, 80))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 131 105 511846838817559735089600 13 13 1 8 4 3 ((128, 2, 0,
              5)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 126)
            ([Sum.inr (false, s45Deg2 129 17 126 51),
              Sum.inl ([(1, 0x660053000e001b005500650051005d), (3, 0x730043), (4, 91)], (3, 2, 0,
                5))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 131 105 511846838817559735089600 13 13 1 8 4 3 ((128, 2, 0,
              5)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 12] (s45Deg1 1 5)
            ([Sum.inr (false, s45Deg2 107 62 68 44),
              Sum.inl ([(1, 0x170064003d007a0076001f006c0063), (3, 0x530023)], (81, 67, 40, 11)),
              Sum.inr (true, s45Deg1 2 126)]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 131 105 511846838817559735089600 13 13 1 8 4 3 ((128, 2, 0,
              5)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by
                                rw [hv2]; decide)
                                    (by rw [hv3]; decide) hpt_ex [0, 1] (s45Deg1 1 126)
            ([Sum.inr (true, s45Deg1 2 5),
              Sum.inr (false, s45Deg2 81 67 91 120),
              Sum.inl ([(1, 0x6200450018003c003b008200710039), (3, 0x540014)], (107, 62, 63, 87))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 131 105 511846838817559735089600 13 13 1 8 4 3 ((128, 2, 0,
              5)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by
                                rw [hv2]; decide)
                                    (by rw [hv3]; decide) hpt_ex [0, 1] (s45Deg1 2 126)
            ([Sum.inr (true, s45Deg1 1 5),
              Sum.inr (false, s45Deg2 107 62 68 44),
              Sum.inl ([(1, 0x170064003d007a0076001f006c0063), (3, 0x530023)], (81, 67, 40, 11))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 131 105 511846838817559735089600 13 13 1 8 4 3 ((128, 2, 0,
              5)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 12] (s45Deg1 2 5)
            ([Sum.inr (false, s45Deg2 81 67 91 120),
              Sum.inl ([(1, 0x6200450018003c003b008200710039), (3, 0x540014)], (107, 62, 63, 87)),
              Sum.inr (true, s45Deg1 1 126)]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 131 105 511846838817559735089600 13 13 1 8 4 3 ((128, 2, 0,
              5)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 3 25)
            ([Sum.inr (false, s45Deg2 117 20 21 44),
              Sum.inl ([(4, 43)], (1, 125, 33, 60)),
              Sum.inr (false, s45Deg2 2 128 11 125),
              Sum.inr (false, s45Deg2 90 3 99 27),
              Sum.inl ([(1, 0x8003c0070007900270069000a002f)], (92, 20, 115, 13))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 131 105 511846838817559735089600 13 13 1 8 4 3 ((128, 2, 0,
              5)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 13)
            ([Sum.inr (false, s45Deg2 20 112 76 68),
              Sum.inl ([(1, 0x20027006c001e005d002600340075), (3, 0x55000a), (4, 117)], (77, 78,
                48, 103))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      have hl_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ),
          (0 : ℤ)), [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ),
          (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ),
          (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]),
          (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)),
          [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0, 1]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ),
          (-1 : ℤ)), [0, 12]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]), (((-1 : ℤ), (1 : ℤ),
          (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
          a.any (Nat.beq (((1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (5 : ℤ) * u 2 +
          (10 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) := by
        have hp : Sieve45GoodPrime 137 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
        have h5 : (5 : ZMod 137) ≠ 0 := by decide
        have h2 : (2 : ZMod 137) ≠ 0 := by decide
        have : Fact (Nat.Prime 137) := ⟨hp.1⟩
        have : Fact ((5 : ZMod 137) ≠ 0) := ⟨h5⟩
        rcases hArith 137 hp h2 with ⟨valid, toJ, hM⟩
        have hpt_ex := hgp 137 hp h2
        rcases hComb.2.2.2.2.2.1 137 511846838817559735089600 13 1 2 5 10 0 ((5, 123, 47, 48))
          h2 valid toJ hM
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
          ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
        have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((2 : ℕ) : ℤ) * u 1 + ((5 : ℕ) : ℤ) * u 2 +
            ((10 : ℕ) : ℤ) * u 3) % (13 : ℤ)) =
            (((1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (5 : ℤ) * u 2 + (10 : ℤ) * u 3) % (13 : ℤ)) := by
          push_cast; rfl
        have hmu' : m - v = ((511846838817559735089600 : ℕ) : ℤ) • u := by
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
            | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
            | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 137 55 511846838817559735089600 13 13 1 2 5 10 ((5, 123, 47,
              48)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 135 5)
            ([Sum.inr (false, s45Deg2 120 118 105 136),
              Sum.inl ([(1, 0xa0087003e003d006700290003000c), (3, 0x7f0083), (4, 78)], (41, 36, 66,
                82))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 137 55 511846838817559735089600 13 13 1 2 5 10 ((5, 123, 47,
              48)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 135 132)
            ([Sum.inr (false, s45Deg2 41 36 71 55),
              Sum.inl ([(1, 0x62000b003400010015001d005a0082), (3, 0xa0056), (4, 80)], (120, 118,
                32, 1))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 137 55 511846838817559735089600 13 13 1 2 5 10 ((5, 123, 47,
              48)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 136 5)
            ([Sum.inr (false, s45Deg2 86 126 72 134),
              Sum.inl ([(1, 0x77002000300053006d0045000f0029), (3, 0x180031), (4, 34)], (64, 58,
                73, 24))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 137 55 511846838817559735089600 13 13 1 2 5 10 ((5, 123, 47,
              48)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 136 132)
            ([Sum.inr (false, s45Deg2 64 58 64 113),
              Sum.inl ([(1, 0x88006800550049006b001e0036007b), (3, 0x200041), (4, 5)], (86, 126,
                65, 3))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 137 55 511846838817559735089600 13 13 1 2 5 10 ((5, 123, 47,
              48)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 5)
            ([Sum.inr (false, s45Deg2 57 24 54 10),
              Sum.inl ([(1, 0x3e00640033000f001c003b00070049), (3, 0x5b0083), (4, 72)], (70, 56,
                26, 57))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 137 55 511846838817559735089600 13 13 1 2 5 10 ((5, 123, 47,
              48)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 132)
            ([Sum.inr (false, s45Deg2 70 56 111 80),
              Sum.inl ([(1, 0x7e0080008600380055003900590040), (3, 0x800009), (4, 39)], (57, 24,
                83, 127))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 137 55 511846838817559735089600 13 13 1 2 5 10 ((5, 123, 47,
              48)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 5)
            ([Sum.inr (false, s45Deg2 82 129 100 88),
              Sum.inl ([(1, 0x37007c004c00840024002c007a0005), (3, 0x680037), (4, 88)], (136, 87,
                122, 87))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 137 55 511846838817559735089600 13 13 1 2 5 10 ((5, 123, 47,
              48)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 132)
            ([Sum.inr (false, s45Deg2 136 87 15 50),
              Sum.inl ([(1, 0x80006e003d003e004b0014006a0027), (3, 0x20078), (4, 127)], (82, 129,
                37, 49))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 137 55 511846838817559735089600 13 13 1 2 5 10 ((5, 123, 47,
              48)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by
                                rw [hv2]; decide)
                                    (by rw [hv3]; decide) hpt_ex [0, 1] (s45Deg1 2 132)
            ([Sum.inr (true, s45Deg1 130 130),
              Sum.inr (false, s45Deg2 59 45 125 8),
              Sum.inl ([(1, 0x1d002c0077006a0010004f0067000d), (3, 0x53002b)], (87, 107, 31, 1))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 137 55 511846838817559735089600 13 13 1 2 5 10 ((5, 123, 47,
              48)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 12] (s45Deg1 2 5)
            ([Sum.inr (false, s45Deg2 87 107 106 136),
              Sum.inl ([(1, 0x840070007f00480045006a00050003), (3, 0x6a0073)], (59, 45, 12, 129)),
              Sum.inr (true, s45Deg1 130 7)]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 137 55 511846838817559735089600 13 13 1 2 5 10 ((5, 123, 47,
              48)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 3 25)
            ([Sum.inr (false, s45Deg2 56 66 103 10),
              Sum.inl ([(1, 0x1b00850054005800220080004e003e), (3, 0x30088), (4, 88)], (73, 22, 50,
                106))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 137 55 511846838817559735089600 13 13 1 2 5 10 ((5, 123, 47,
              48)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 1)
            ([Sum.inr (false, s45Deg2 91 38 133 115),
              Sum.inl ([(1, 0x40029007500730028006600290068), (3, 0x1f002c), (4, 80)], (97, 62, 78,
                20))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      exact ⟨hl_0, hl_1⟩
  have hsub_0 := hblk_0.1
  have hsub_1 := hblk_0.2
  have hsub_2 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)),
      [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)),
      [0]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (1 : ℤ) * u 2 +
      (9 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 13159 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 13159) ≠ 0 := by decide
      have h2 : (2 : ZMod 13159) ≠ 0 := by decide
      have : Fact (Nat.Prime 13159) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 13159) ≠ 0) := ⟨h5⟩
      rcases hArith 13159 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 13159 hp h2
      rcases hComb.2.2.2.2.2.1 13159 511846838817559735089600 13 1 2 1 9 0 ((2397, 3382, 2421,
          4983))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((2 : ℕ) : ℤ) * u 1 + ((1 : ℕ) : ℤ) * u 2 +
          ((9 : ℕ) : ℤ) * u 3) % (13 : ℤ)) =
          (((1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (1 : ℤ) * u 2 + (9 : ℤ) * u 3) % (13 : ℤ)) := by
        push_cast; rfl
      have hmu' : m - v = ((511846838817559735089600 : ℕ) : ℤ) • u := by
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
        exact hComb.2.2.2.2.2.2.1 13159 2632 511846838817559735089600 13 13 1 2 1 9 ((2397, 3382,
            2421, 4983)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 13157 5)
          ([Sum.inr (false, s45Deg2 1760 12723 3125 4667),
            Sum.inl ([(1, 0x2d8a098d086e004c333e1c2314400bfb), (3, 0x2f652969), (4, 12485)],
              (11384, 6544, 7863, 3571))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 511846838817559735089600 13 13 1 2 1 9 ((2397, 3382,
            2421, 4983)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by
                              rw [hv2]; decide)
                                  (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 13157 13154)
          ([Sum.inr (false, s45Deg2 11384 6544 5296 9588),
            Sum.inl ([(1, 0x26a015d71078279e0ded138b2aa01816), (3, 0x9950555), (4, 3781)], (1760,
              12723, 10034, 8492))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 511846838817559735089600 13 13 1 2 1 9 ((2397, 3382,
            2421, 4983)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 13158 5)
          ([Sum.inr (false, s45Deg2 9061 934 8884 5903),
            Sum.inl ([(1, 0x32e11f22d64286a1fd9023f288520c2), (3, 0xa762033), (4, 8639)], (4860,
              7508, 13144, 11641))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 511846838817559735089600 13 13 1 2 1 9 ((2397, 3382,
            2421, 4983)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by
                              rw [hv2]; decide)
                                  (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 13158 13154)
          ([Sum.inr (false, s45Deg2 4860 7508 15 1518),
            Sum.inl ([(1, 0x31101d4d2ec913b00f8f1393102211c4), (3, 0x124a00e9), (4, 2744)], (9061,
              934, 4275, 7256))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 511846838817559735089600 13 13 1 2 1 9 ((2397, 3382,
            2421, 4983)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 5)
          ([Sum.inr (false, s45Deg2 12170 11176 10547 6758),
            Sum.inl ([(1, 0x14671af31ce92cdb221a14b7006b1cc8), (3, 0x9b728d6), (4, 9626)], (1322,
              4069, 7380, 5327))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 511846838817559735089600 13 13 1 2 1 9 ((2397, 3382,
            2421, 4983)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 13154)
          ([Sum.inr (false, s45Deg2 1322 4069 5779 7832),
            Sum.inl ([(1, 0x24cc0cb82900333f0c3207041bce0f86), (3, 0x33630c5c), (4, 1875)], (12170,
              11176, 2612, 6401))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 511846838817559735089600 13 13 1 2 1 9 ((2397, 3382,
            2421, 4983)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 5)
          ([Sum.inr (false, s45Deg2 76 12205 4919 10776),
            Sum.inl ([(1, 0x20121fd915be0cc719e10f08108f0755), (3, 0x12f92810), (4, 6415)], (432,
              8793, 7768, 4677))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 511846838817559735089600 13 13 1 2 1 9 ((2397, 3382,
            2421, 4983)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 13154)
          ([Sum.inr (false, s45Deg2 432 8793 5391 8482),
            Sum.inl ([(1, 0x23b91ee6114f28a224213001010e089f), (3, 0x32082212), (4, 9853)], (76,
              12205, 8240, 2383))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 511846838817559735089600 13 13 1 2 1 9 ((2397, 3382,
            2421, 4983)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 13154)
          ([Sum.inr (false, s45Deg2 11397 6380 11859 1002),
            Sum.inl ([(1, 0xd4e1dbe2af028842b6000230b8e2a45), (3, 0x79c035c), (4, 11751)], (6405,
              4257, 2310, 950))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 511846838817559735089600 13 13 1 2 1 9 ((2397, 3382,
            2421, 4983)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 5)
          ([Sum.inr (false, s45Deg2 6405 4257 10849 12209),
            Sum.inl ([(1, 0xe6101b31d2a0cdd053121e92acd0674), (3, 0x831305c), (4, 6026)], (11397,
              6380, 1300, 12157))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 511846838817559735089600 13 13 1 2 1 9 ((2397, 3382,
            2421, 4983)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 3 25)
          ([Sum.inr (false, s45Deg2 3966 6826 3304 8439),
            Sum.inl ([(1, 0x1472323126ff02cb0a4022552fce0a83), (3, 0x1d4122dc), (4, 328)], (12630,
              3366, 4691, 12254))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 13159 2632 511846838817559735089600 13 13 1 2 1 9 ((2397, 3382,
            2421, 4983)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 275)
          ([Sum.inr (false, s45Deg2 3117 642 597 12043),
            Sum.inl ([(1, 0x2d8f1c44038432862dff254618f41baf), (3, 0x3206186c), (4, 3007)], (10534,
              1069, 5231, 3070))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  exact ⟨hsub_0, hsub_1, hsub_2⟩

end SingmastersConjecture
