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
# Mordell–Weil Sieve Stage 2A S16B1 (Pillar 6)

Proves `sieve45_stage2a_s16_b1` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S16B1`). -/
theorem sieve45_stage2a_s16_b1 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (a : List ℕ)
    (hva : ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((-1 : ℤ),
      (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ),
      (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ),
      (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]), (((0 : ℤ),
      (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]), (((-1 : ℤ),
      (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]), (((-1 : ℤ),
      (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)))
    (hmu : ∀ i : Fin 4, m i - v i = (73120976973937105012800 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    a.any (Nat.beq (((1 : ℤ) * u 0 + (5 : ℤ) * u 1 + (4 : ℤ) * u 2 +
      (5 : ℤ) * u 3) % (7 : ℤ)).toNat) = true :=
  by
  as_aux_lemma =>
    have hp : Sieve45GoodPrime 6551 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
    have h5 : (5 : ZMod 6551) ≠ 0 := by decide
    have h2 : (2 : ZMod 6551) ≠ 0 := by decide
    have : Fact (Nat.Prime 6551) := ⟨hp.1⟩
    have : Fact ((5 : ZMod 6551) ≠ 0) := ⟨h5⟩
    rcases hArith 6551 hp h2 with ⟨valid, toJ, hM⟩
    have hpt_ex := hgp 6551 hp h2
    rcases hComb.2.2.2.2.2.1 6551 73120976973937105012800 7 1 5 4 5 0 ((2675, 3812, 18, 4037))
      h2 valid toJ hM
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
      ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
    have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((5 : ℕ) : ℤ) * u 1 + ((4 : ℕ) : ℤ) * u 2 +
        ((5 : ℕ) : ℤ) * u 3) % (7 : ℤ)) =
        (((1 : ℤ) * u 0 + (5 : ℤ) * u 1 + (4 : ℤ) * u 2 + (5 : ℤ) * u 3) % (7 : ℤ)) := by
      push_cast; rfl
    have hmu' : m - v = ((73120976973937105012800 : ℕ) : ℤ) • u := by
      ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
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
      exact hComb.2.2.2.2.2.2.1 6551 5241 73120976973937105012800 7 7 1 5 4 5 ((2675, 3812, 18,
          4037)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 6549 5)
        ([Sum.inr (false, s45Deg2 1115 2607 1581 4568),
          Sum.inl ([(2, 0x18090ea612b200a1), (4, 2044)], (1677, 2792, 3820, 3643))])
            (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
    · rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 6551 5241 73120976973937105012800 7 7 1 5 4 5 ((2675, 3812, 18,
          4037)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 6549 6546)
        ([Sum.inr (false, s45Deg2 1677 2792 2731 2908),
          Sum.inl ([(2, 0xf64035a04390ccd), (4, 5256)], (1115, 2607, 4970, 1983))])
            (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
    · rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 6551 5241 73120976973937105012800 7 7 1 5 4 5 ((2675, 3812, 18,
          4037)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 6550 5)
        ([Sum.inr (false, s45Deg2 101 3537 2844 1308),
          Sum.inl ([(2, 0x12d813d5039816d5), (4, 166)], (3783, 4307, 4880, 3312))])
            (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
    · rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 6551 5241 73120976973937105012800 7 7 1 5 4 5 ((2675, 3812, 18,
          4037)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 6550 6546)
        ([Sum.inr (false, s45Deg2 3783 4307 1671 3239),
          Sum.inl ([(2, 0xd1318bc0c3918c8), (4, 183)], (101, 3537, 3707, 5243))])
            (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
    · rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 6551 5241 73120976973937105012800 7 7 1 5 4 5 ((2675, 3812, 18,
          4037)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 5)
        ([Sum.inr (false, s45Deg2 3761 3004 325 1547),
          Sum.inl ([(2, 0x1492041c077f03a5), (4, 2365)], (1183, 1455, 3894, 5102))])
            (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
    · rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 6551 5241 73120976973937105012800 7 7 1 5 4 5 ((2675, 3812, 18,
          4037)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 6546)
        ([Sum.inr (false, s45Deg2 1183 1455 2657 1449),
          Sum.inl ([(2, 0x84006a511c40245), (4, 2448)], (3761, 3004, 6226, 5004))])
            (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
    · rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 6551 5241 73120976973937105012800 7 7 1 5 4 5 ((2675, 3812, 18,
          4037)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 5)
        ([Sum.inr (false, s45Deg2 2382 4507 2671 5079),
          Sum.inl ([(2, 0x5df096f12ec1780), (4, 6136)], (2642, 4924, 6512, 2980))])
            (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
    · rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 6551 5241 73120976973937105012800 7 7 1 5 4 5 ((2675, 3812, 18,
          4037)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 6546)
        ([Sum.inr (false, s45Deg2 2642 4924 39 3571),
          Sum.inl ([(2, 0xc54015f12ac1496), (4, 5181)], (2382, 4507, 3880, 1472))])
            (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
    · rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 6551 5241 73120976973937105012800 7 7 1 5 4 5 ((2675, 3812, 18,
          4037)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 6546)
        ([Sum.inr (false, s45Deg2 573 1167 4961 6501),
          Sum.inl ([(2, 0x170a179f011a151d), (4, 1039)], (287, 4209, 4004, 4126))])
            (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
    · rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 6551 5241 73120976973937105012800 7 7 1 5 4 5 ((2675, 3812, 18,
          4037)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 5)
        ([Sum.inr (false, s45Deg2 287 4209 2547 2425),
          Sum.inl ([(2, 0x67c16fa178c002d), (4, 6537)], (573, 1167, 1590, 50))])
            (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
    · rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 6551 5241 73120976973937105012800 7 7 1 5 4 5 ((2675, 3812, 18,
          4037)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 3 25)
        ([Sum.inr (false, s45Deg2 4837 1395 576 1856),
          Sum.inl ([(2, 0x1258187d00a60b3f), (4, 975)], (4589, 4952, 5429, 5350))])
            (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
    · rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 6551 5241 73120976973937105012800 7 7 1 5 4 5 ((2675, 3812, 18,
          4037)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 275)
        ([Sum.inr (false, s45Deg2 3074 114 313 300),
          Sum.inl ([(2, 0x12f8035407340c06), (4, 2666)], (1479, 5471, 1304, 4718))])
            (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)

end SingmastersConjecture
