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
# Mordell–Weil Sieve Stage 2A S15B0 (Pillar 6)

Proves `sieve45_stage2a_s15_b0` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S15B0`). -/
theorem sieve45_stage2a_s15_b0 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (2521412999101279483200 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0, 16]),
      (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0, 13]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0,
      23]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0, 6]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)),
      [0, 6]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0, 23]), (((1 : ℤ), (1 : ℤ), (1 : ℤ),
      (1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 +
      (18 : ℤ) * u 1 + (24 : ℤ) * u 2 + (24 : ℤ) * u 3) % (29 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]),
      (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]),
      (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (19 : ℤ) * u 2 +
      (1 : ℤ) * u 3) % (29 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)),
      [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (3 : ℤ) * u 1 +
      (8 : ℤ) * u 2 + (18 : ℤ) * u 3) % (29 : ℤ)).toNat) = true) :=
  by
  have hsub_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0, 16]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0, 13]), (((0 : ℤ), (1 : ℤ), (0 : ℤ),
      (0 : ℤ)), [0, 23]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0, 6]), (((0 : ℤ), (0 : ℤ),
      (1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ),
      (0 : ℤ), (1 : ℤ)), [0, 6]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0, 23]), (((1 : ℤ),
      (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (18 : ℤ) * u 1 + (24 : ℤ) * u 2 +
      (24 : ℤ) * u 3) % (29 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 37 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 37) ≠ 0 := by decide
      have h2 : (2 : ZMod 37) ≠ 0 := by decide
      have : Fact (Nat.Prime 37) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 37) ≠ 0) := ⟨h5⟩
      rcases hArith 37 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 37 hp h2
      rcases hComb.2.2.2.2.2.1 37 2521412999101279483200 29 1 18 24 24 0 ((33, 12, 25, 27))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((18 : ℕ) : ℤ) * u 1 + ((24 : ℕ) : ℤ) * u 2 +
          ((24 : ℕ) : ℤ) * u 3) % (29 : ℤ)) =
          (((1 : ℤ) * u 0 + (18 : ℤ) * u 1 + (24 : ℤ) * u 2 + (24 : ℤ) * u 3) % (29 : ℤ)) := by
        push_cast; rfl
      have hmu' : m - v = ((2521412999101279483200 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
          | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 37 15 2521412999101279483200 29 29 1 18 24 24 ((33, 12, 25,
            27)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 16] (s45Deg1 35 5)
          ([Sum.inr (false, s45Deg2 34 1 7 28),
            Sum.inl ([(1, 0x1c0012001000230009000f0005000f), (2, 0x12001d0011001c), (3, 0x1c0017)],
              (8, 7, 6, 1)),
            Sum.inr (true, s45Deg1 10 16),
            Sum.inr (false, s45Deg2 36 2 15 0),
            Sum.inl ([(1, 0x12001a001d00200009002100120002), (3, 0x1c0022), (4, 5)], (19, 15, 17,
              34))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 37 15 2521412999101279483200 29 29 1 18 24 24 ((33, 12, 25,
            27)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 13] (s45Deg1 35 32)
          ([Sum.inr (false, s45Deg2 19 15 20 3),
            Sum.inl ([(1, 0xc0011001200220018001a00030016), (3, 0x6001e), (4, 24)], (36, 2, 22, 0)),
            Sum.inr (true, s45Deg1 10 21),
            Sum.inr (false, s45Deg2 8 7 31 36),
            Sum.inl ([(1, 0x20000c001900130002000500120019), (2, 0x1f001b0005001c), (3, 0x16001d)],
              (34, 1, 30, 9))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 37 15 2521412999101279483200 29 29 1 18 24 24 ((33, 12, 25,
            27)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 23] (s45Deg1 36 5)
          ([Sum.inr (false, s45Deg2 17 20 7 31),
            Sum.inl ([(0, 0x11000e000d002200090021000c0004001c000e001d00170015001300240002), (2,
              0x700030020000e), (4, 11)], (20, 10, 29, 2)),
            Sum.inr (true, s45Deg1 1 5),
            Sum.inr (false, s45Deg2 18 9 4 1),
            Sum.inl ([(2, 0x19001800040002)], (34, 4, 8, 15))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 37 15 2521412999101279483200 29 29 1 18 24 24 ((33, 12, 25,
            27)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 6] (s45Deg1 36 32)
          ([Sum.inr (false, s45Deg2 34 4 29 22),
            Sum.inl ([(2, 0x160010000e001c)], (18, 9, 33, 36)),
            Sum.inr (true, s45Deg1 1 32),
            Sum.inr (false, s45Deg2 20 10 8 35),
            Sum.inl ([(0, 0x2300160015002100220019000a001c002300060011000e001800220021001b), (2,
              0xc00130003000d), (4, 18)], (17, 20, 30, 6))]) (by rfl)
              (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 37 15 2521412999101279483200 29 29 1 18 24 24 ((33, 12, 25,
            27)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 5)
          ([Sum.inr (false, s45Deg2 6 34 6 19),
            Sum.inl ([(0, 0x1b00160019000500160020000b000d00020023001b000a001a001500220023), (1,
              0x5001a0007000800230015000f0001), (3, 0x110011), (4, 8)], (33, 33, 25, 9))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 37 15 2521412999101279483200 29 29 1 18 24 24 ((33, 12, 25,
            27)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 32)
          ([Sum.inr (false, s45Deg2 33 33 12 28),
            Sum.inl ([(0, 0x2001d001a0008001500090005000a001f00080001000b0012000e00130016), (1,
              0x15001e00040002001600130003001d), (3, 0x1c0003), (4, 5)], (6, 34, 31, 18))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 37 15 2521412999101279483200 29 29 1 18 24 24 ((33, 12, 25,
            27)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 6] (s45Deg1 1 5)
          ([Sum.inr (false, s45Deg2 18 9 4 1),
            Sum.inl ([(2, 0x19001800040002)], (34, 4, 8, 15)),
            Sum.inr (true, s45Deg1 36 5),
            Sum.inr (false, s45Deg2 17 20 7 31),
            Sum.inl ([(0, 0x11000e000d002200090021000c0004001c000e001d00170015001300240002), (2,
              0x700030020000e), (4, 11)], (20, 10, 29, 2))]) (by rfl)
              (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 37 15 2521412999101279483200 29 29 1 18 24 24 ((33, 12, 25,
            27)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 23] (s45Deg1 1 32)
          ([Sum.inr (false, s45Deg2 20 10 8 35),
            Sum.inl ([(0, 0x2300160015002100220019000a001c002300060011000e001800220021001b), (2,
              0xc00130003000d), (4, 18)], (17, 20, 30, 6)),
            Sum.inr (true, s45Deg1 36 32),
            Sum.inr (false, s45Deg2 34 4 29 22),
            Sum.inl ([(2, 0x160010000e001c)], (18, 9, 33, 36))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 37 15 2521412999101279483200 29 29 1 18 24 24 ((33, 12, 25,
            27)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 32)
          ([Sum.inr (false, s45Deg2 28 14 17 8),
            Sum.inr (false, s45Deg1 18 12),
            Sum.inr (false, s45Deg2 9 33 24 18),
            Sum.inl ([(0, 0x1800120003001300210022000b0001000b0018002100230010000c00210011), (1,
              0x11000e0009001000130015001a0005), (4, 8)], (12, 15, 21, 17))]) (by rfl)
              (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hblk_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)),
      [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)),
      [0]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (19 : ℤ) * u 2 +
      (1 : ℤ) * u 3) % (29 : ℤ)).toNat) = true) ∧ (∀ a : List ℕ, ((v 0, v 1, v 2, v 3),
      a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)),
      [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (3 : ℤ) * u 1 + (8 : ℤ) * u 2 +
      (18 : ℤ) * u 3) % (29 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hl_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ),
          (0 : ℤ)), [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ),
          (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ),
          (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]),
          (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)),
          [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ),
          (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]), (((-1 : ℤ), (1 : ℤ),
          (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
          a.any (Nat.beq (((1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (19 : ℤ) * u 2 +
          (1 : ℤ) * u 3) % (29 : ℤ)).toNat) = true) := by
        have hp : Sieve45GoodPrime 1867 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
        have h5 : (5 : ZMod 1867) ≠ 0 := by decide
        have h2 : (2 : ZMod 1867) ≠ 0 := by decide
        have : Fact (Nat.Prime 1867) := ⟨hp.1⟩
        have : Fact ((5 : ZMod 1867) ≠ 0) := ⟨h5⟩
        rcases hArith 1867 hp h2 with ⟨valid, toJ, hM⟩
        have hpt_ex := hgp 1867 hp h2
        rcases hComb.2.2.2.2.2.1 1867 2521412999101279483200 203 1 31 106 88 0 ((863, 1759, 1809,
            1212))
          h2 valid toJ hM
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
          ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
        have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((31 : ℕ) : ℤ) * u 1 + ((106 : ℕ) : ℤ) * u 2 +
            ((88 : ℕ) : ℤ) * u 3) % (29 : ℤ)) =
            (((1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (19 : ℤ) * u 2 + (1 : ℤ) * u 3) % (29 : ℤ)) := by
          rw [show (((1 : ℕ) : ℤ) * u 0 + ((31 : ℕ) : ℤ) * u 1 + ((106 : ℕ) : ℤ) * u 2 +
              ((88 : ℕ) : ℤ) * u 3) =
            ((1 : ℤ) * u 0 + (2 : ℤ) * u 1 + (19 : ℤ) * u 2 + (1 : ℤ) * u 3) +
              (29 : ℤ) * ((0 : ℤ) * u 0 + (1 : ℤ) * u 1 + (3 : ℤ) * u 2 + (3 : ℤ) * u 3) from by
              push_cast; ring, Int.add_mul_emod_self_left]
        have hmu' : m - v = ((2521412999101279483200 : ℕ) : ℤ) • u := by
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
          exact hComb.2.2.2.2.2.2.1 1867 747 2521412999101279483200 29 203 1 31 106 88 ((863, 1759,
              1809, 1212)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1865 5)
            ([Sum.inr (false, s45Deg2 560 328 1305 1313),
              Sum.inl ([(0, 0x3d403ee04e1040a05d303a902a8033f023c02a3045800ca02ed060004810197), (0,
                0x1fa06f603f5036903a7063b01c4007c038a01af065b06c5011300e3002800c7), (0,
                0x2e4012703d900c9010b018404e800bc020605ac06e306450675004104f004fd), (0,
                0x667054c06a60593063d034e057c05530165012e023c017c036903c403cc03ee), (0,
                0x4760297057506490347056b024d025300c102b6074804790474010a00fc005f), (0,
                0x53f05ef007104ac01b7005800a701ef02a704a904e801d9025f048b012c066e), (0,
                0x166026205fa05ea06000283052301c600eb040600970671032502cf038502ad), (0,
                0x4d203d305580176071c02c8072b067d037204210284023202300713001206e1), (0,
                0x36803d704aa014a02a1058e010d035d062f01a3016603e306040621071e04b7), (0,
                0x46c046203ca046100f1017e05f901f1021603a301a2045801dd03a7026f047c), (0,
                0x1f03c9018901d9025001940595053e0049019c069d00500418028803f800a6), (0,
                0xe4055702fc05d90344007a017e026c045d00450065060602d706c0026201e8), (1,
                0x4f806e406340642050e00c703e705e2), (4, 1493)], (1193, 1079, 528, 1136))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 1867 747 2521412999101279483200 29 203 1 31 106 88 ((863, 1759,
              1809, 1212)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by
                                rw [hv2]; decide)
                                    (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1865 1862)
            ([Sum.inr (false, s45Deg2 1193 1079 1339 731),
              Sum.inl ([(0, 0x3401f1013c017901210065004303b9011e02f3031d00ca04040658011b0359), (0,
                0x147024d01f9061b03c400c803ee03ac01d7035c01b5018b0132028100a00024), (0,
                0x25801ee024d0458027f05b8037800eb039706eb03de0050021601de03c20036), (0,
                0x58e003103870584041505e30028014004ac055c00f4017e02ef054003560371), (0,
                0x54c00770629059a03fe02e6042f018e008d0222023204db027302da016b02bf), (0,
                0x5040512018f006800250495010d04f2048c00f901c8067d020d049e05930489), (0,
                0x3b033a026804ac073103f4046401280192027606d305e5009a073c056e033e), (0,
                0x40e04c5070605c600090071064805070347032404ef0119001f05b4063504a1), (0,
                0x67a04e301e306d2038706590692043005ff0270055f04530509036e07340265), (0,
                0x2be06350062014d0368056a024404b1052b024805c3072c074705aa045e0121), (0,
                0x63905ed04c5014206670333002201d80364059701c9016e033b005803600474), (0,
                0x4af0303070f0240021c056401d106c502e906d503f005dc04cf020a063303e3), (1,
                0x1cb074302f404ca063305a9005b020b), (4, 1006)], (560, 328, 562, 554))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 1867 747 2521412999101279483200 29 203 1 31 106 88 ((863, 1759,
              1809, 1212)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1866 5)
            ([Sum.inr (false, s45Deg2 136 695 1179 480),
              Sum.inl ([(0, 0x8b053d03590287012500cc061d024e054301c8011e048b02a10551063b0354), (0,
                0x3ed03a30608040b061c06d90611073f00a2055806da0368065e053704d5028e), (0,
                0x3d704ad040306b90059023c05100702067f044501a503ce04de06e102350537), (0,
                0x47e0640068106f0038604ae021105c002f8073e008d023d015b073a020c0579), (0,
                0x234000b06b4072c016c03c400a9006602fd043002800236072d003402610439), (0,
                0x5bc034d04eb052105f106c90332066a058c043d00d5065d04f50144047f0331), (0,
                0xbb02b40080009a034f0280043a0724009e02cc04dd043702370558011504e9), (0,
                0x1b00139061000770253014101d30415004f0425030c04d506d201d5047d0715), (0,
                0x3f705470043014503dc051801270282058e074302c8046602700608057e06e5), (0,
                0x54900dd04190112045202cc04200568018604f5016400ff0127073902420458), (0,
                0x5a50104040704d405b5036b0554069f039600e40384069d013b044100d10286), (0,
                0x390029005bf034603bd052c01cb02ca0611045205e401a4029906be06c90002), (1,
                0x180014b050b032d00fe046104a604d2), (4, 1307)], (650, 830, 963, 441))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 1867 747 2521412999101279483200 29 203 1 31 106 88 ((863, 1759,
              1809, 1212)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by
                                rw [hv2]; decide)
                                    (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1866 1862)
            ([Sum.inr (false, s45Deg2 650 830 904 1426),
              Sum.inl ([(0, 0x47f065d0001054b01d602bd06f805f4074205ec00e50412063801ac01e60726), (0,
                0x182013c05bb06a900cd04f102a20490050101f4054906da06bc055304e705ba), (0,
                0x30b041b0683036203d3068302c20604046506ce04f9055b0713011c018101d0), (0,
                0x3230131066605990276061801b905c202c102360363037e014605fe0410059e), (0,
                0x4440659010806ec037f0383072f034907010474029602e103ec06ca0001011f), (0,
                0x4a50252066d04cc012c05660332039607110428025005e2051206ff03430703), (0,
                0x5cf03f70164019505d304820416050c05a3022106c2003b0256016c00240029), (0,
                0x37607370155061c0678072c05fb025d020f029b00700409070806e50669022b), (0,
                0x3fb0363048d051001ae001c02c202f600e303ce044301e3061c010806c10116), (0,
                0x59800aa02f602cd05f90593072506c402e8034a009a016c0257057c04510365), (0,
                0x20302bf04ac041905a303e9001a03d303880621062d020204ad059b03f301e6), (0,
                0xab024603ba03d2010304b904030127029f06de008c040804520526043205ff), (1,
                0x5d802b7063a03bb06e90747021f0027), (4, 52)], (136, 695, 688, 1387))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 1867 747 2521412999101279483200 29 203 1 31 106 88 ((863, 1759,
              1809, 1212)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 5)
            ([Sum.inr (false, s45Deg2 282 1119 82 1247),
              Sum.inl ([(0, 0x7410055043704ee010e05f8052f022d00030151036c0307008704c200ce006d), (0,
                0x32703ac0062072303ba02a3053704cd040b03e702a3071f04cc04fa03a2015c), (0,
                0x36805780713062f015902a400e8071a00f704dc022000e4032d01c705580656), (0,
                0x3580397005c053603c8061c0122035f019d03c30130047c065c0162055e06c9), (0,
                0x58d066b05ad01450600063600190156012c0728062b06450306009901a5053a), (0,
                0x36d04eb071b01c101be005e0558021f00bd01290478013906a90050041e0136), (0,
                0x32d005e003d049c00f504360169072b04ea016003a7063202e802c40161015e), (0,
                0x57c03ed052a009200f105f80364038f013e057a032c03cf0639032b02fa05dd), (0,
                0x53205cb018b00b6045204aa043605f9053c001902d70706026e024604f1045c), (0,
                0x2f50401055901e8053d02c80453058f013802f1020601610444046a00830197), (0,
                0x2c2025d06f8016a00f301e80614062305d405ea004205d905b40599072804b0), (0,
                0xf03ac058f0488043106e7001c053a02d70292043a027601a2014104430365), (1,
                0x37605380543068406f4021e02a106a8), (4, 1095)], (320, 240, 1134, 1232))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 1867 747 2521412999101279483200 29 203 1 31 106 88 ((863, 1759,
              1809, 1212)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 1862)
            ([Sum.inr (false, s45Deg2 320 240 733 635),
              Sum.inl ([(0, 0x5f20617043d04990038005a037601a4010f003302430643025706d002f1013d), (0,
                0x55002d800490407024d027700c105e601760001006304b8017606d60683046c), (0,
                0x6e504680401021e0598041d030302a9030507050087027605f304c506ee0152), (0,
                0x13c010a05dd011e03cd0578054102f4021401dc0106063e027a0098044e0742), (0,
                0x12305c002a7009e04f2054300d801f205d00131069d06a6049d05aa000d024f), (0,
                0x36805840729020503270728064c0595006005b5018e05820110020e014002bd), (0,
                0x2e601f105df04b2002801a7039f0586009705670540058b006e03ee017e0346), (0,
                0x2df02b605250103057f00c701c6054a0705003d051c03b7018606dc04950342), (0,
                0x890192070d00380649057f045e030a033106af0416021204a500a604eb0165), (0,
                0x1eb037500f606c0009b06ed068e072c001701cc021d04a402620617019303b3), (0,
                0x672063e04ba038b027d06d6063202cb02a5000403e602c200b004e8055d014f), (0,
                0xf503d40158003c027e01af034c01a2069a072c041302320062005e03b1025c), (1,
                0x2e00605028d00fd0346042406920246), (4, 1620)], (282, 1119, 1785, 620))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 1867 747 2521412999101279483200 29 203 1 31 106 88 ((863, 1759,
              1809, 1212)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 5)
            ([Sum.inr (false, s45Deg2 408 1021 1320 43),
              Sum.inl ([(0, 0x559052a05b406c703af03d5004a01f6000503720651017d043304e603ec01b8), (0,
                0x44e0225030f03640270013c057503a00384069206d50597030304bd05ce0694), (0,
                0x54c0717067f0257047b00980139011f058b00cd018e054a05f20167017103f8), (0,
                0x24a00f60171061d051504f3038a025c00d302cf00d8000705b201f3004804e7), (0,
                0x1a102c901dd01b900810053011d00f1066a067f01ec068e0189047d02620528), (0,
                0x32700df01e605480334015b06f106250727045e055900fd06440089010503ee), (0,
                0x57803ef045c04b801b901a7061d06e1046e01c80258001a022204b7065500bb), (0,
                0x387035503f60604011800c300d90499010b013901680025003c0526052002e3), (0,
                0x13b037e02bd006702c602fd015f0234048102710257048805d0018f028101ad), (0,
                0x6d6069304410125025a0187062602fb035700730417047b04bf04c1048a019f), (0,
                0x5360599056b064a024a0086031b06a601fb02ed047e019c001706b8029802b9), (0,
                0x402051a02f800c6073001da03a3060506dd0639031903df0193029d00c20023), (1,
                0x705060702aa01b1051d06c40335010b), (4, 129)], (117, 318, 611, 1791))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 1867 747 2521412999101279483200 29 203 1 31 106 88 ((863, 1759,
              1809, 1212)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 1862)
            ([Sum.inr (false, s45Deg2 117 318 1256 76),
              Sum.inl ([(0, 0x50a05000369003d02ae054501ee04be042303f404cb04ca010c023d07060541), (0,
                0x37c03700555058604d906c400de0721070505b6025f072f05130311059e02a3), (0,
                0x5bb06bd031107360360053d053703cb06cd0244049204bc067b03fc004e019a), (0,
                0x1cc02d806c202b3069e016700d9032e0174061d042d0178040902d9031903b9), (0,
                0x39f00740128045802b9023f042206b40338017f02d706be059803e706d60682), (0,
                0x2be02ca045902e902bd01d9062106860192019d03a20438027903af03c70632), (0,
                0x37804d5059104d5034e033300b100c902f3061e00500415067801c8005302f4), (0,
                0x5d7054100c005d9049706130482036b0495069f02bb03810628025300e00704), (0,
                0x15b0605053c04eb0625048c04f0074506cc016f02360543021c05d1013d0360), (0,
                0x69d01cd045907480314051b01250683004b054e06ac0537045e05db051506dc), (0,
                0x279018206f5011f03e60565052d06c405ee05670410020203c7015d00340639), (0,
                0x6b1014b03c4038905bd047501ea04fc02fd05700312062b02fc000500910033), (1,
                0x3a303c9055b052d00a1010f03310526), (4, 237)], (408, 1021, 547, 1824))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 1867 747 2521412999101279483200 29 203 1 31 106 88 ((863, 1759,
              1809, 1212)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 1862)
            ([Sum.inr (false, s45Deg2 1290 1160 750 1560),
              Sum.inl ([(0, 0x1ec067b03ee026201b0058f01ca00e402b806210186054f02910137059a03fd), (0,
                0x3c20304029102a60571012000310206051d02250722018e072f04d805e604d5), (0,
                0x1d00e906ae01ea0499028c05a80042068606140045010401d105ae029102ae), (0,
                0x2705b401a005eb069f000f01c00304066204ea037d05ca044500bf04e402ee), (0,
                0x60000a6004b046301fe0186008401a10302066e028b03f006ee01bc006301a7), (0,
                0x5d3025f0449016a054401a40015070d06850536004802b9011d0509009805eb), (0,
                0x1700651053000670135028603b1016e045303f3026c03c604c30468066702a0), (0,
                0x4e03d3073d046900c103fc0643012000e8052c03a604e1037d0633051c00a1), (0,
                0x32802c106190544054b071f030a018705ff071b004e022406110226007d0407), (0,
                0x4e0425002d00fc070e043605fd020d021c0084068b0616005502c605410120), (0,
                0x22804200138004900ed06e100bf00c402da034c001d0491066505fa000500fe), (0,
                0x7c05200217015904cc01a3027f033803da059603a0048e0747033402bb0044), (1,
                0x575024104ca030a00a200b200220491), (4, 1011)], (402, 879, 105, 1511))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 1867 747 2521412999101279483200 29 203 1 31 106 88 ((863, 1759,
              1809, 1212)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 5)
            ([Sum.inr (false, s45Deg2 402 879 1762 356),
              Sum.inl ([(0, 0x71406af034c026402130735065402c2027601ba052b04850540016a060f0391), (0,
                0x3d304a106310082035c045f01c203f3030b0672004404a905fe05b9074000ec), (0,
                0x54b0625004106ff056a04230551023803320159018d009e033d06d000760006), (0,
                0x7470011000906c501d0039803e2070b02b806960189011504f100e7036c0017), (0,
                0x137072f05a4053501a204c9016304a2053004b605dd039400bc035206340231), (0,
                0x21904fc013106670579039604b6017d0547017300e405d6006204ed02cb0232), (0,
                0x12f047e02fd0239002005260012045e015b0378043904b0031c00f40552059c), (0,
                0x1450206045f06f7004e01ec071c051c02af0453021a02360167030e039e0673), (0,
                0x3ff0700024700a5016a008806ce04c6039903f2042a004601e1030c03ea00cf), (0,
                0x1c06c3012400bf01d605c4008f06e2010106c904e900b900640402073d06c9), (0,
                0x8d035503ae025a0378050e021406ac03ec0075007806c8027c0235057a070e), (0,
                0x441058d03e5035b04df0525037f04320359049504df04db04760160041b00f9), (1,
                0x60f0355060903ab0186064302d50280), (4, 1083)], (1290, 1160, 1117, 307))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 1867 747 2521412999101279483200 29 203 1 31 106 88 ((863, 1759,
              1809, 1212)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 3 25)
            ([Sum.inr (false, s45Deg2 660 1772 1395 505),
              Sum.inl ([(0, 0x2b8007805ce058b05570305051304e805a800e10459018803f0068004d20507), (0,
                0x2c1049c013c05d900bf061d009a05ad06ad053e01b8062805d2035a0489071b), (0,
                0x2d605f603fe054a0480072e03ad068905c7034200e9061e01550381011e00bd), (0,
                0x5a2061b013405a60265056503160709053a0148006c06b203bb04ab03020426), (0,
                0x222052406de072d00fb0175072c06db056602df04c7067a013f037f072d0677), (0,
                0x6405c304c700b904f106da032c03df01ef01dd0683069102dd02630060069c), (0,
                0x42204d901650108025703e606b105e604f702ee042f0413024e041604f30260), (0,
                0x186002200fc05ca0397045202b8036903d30701003d032302b0036a002505ec), (0,
                0x1410718007802770547031e01540285051a02d402ea032c065d03790182001a), (0,
                0x4e206bd004301dc02c1043d01520382040e068202ad035906ea04f1022d0526), (0,
                0x1de00f206de008a0094063502de00d0055d0072061102a602a7000903ff0185), (0,
                0x41105cf050f007f065b00bf049a05d3058d025a02ae02aa006a010705fd0025), (1,
                0x69c0317020e04ed06d500c707220061), (4, 260)], (625, 1461, 1319, 269))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 1867 747 2521412999101279483200 29 203 1 31 106 88 ((863, 1759,
              1809, 1212)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 275)
            ([Sum.inr (false, s45Deg2 1166 1694 1341 922),
              Sum.inl ([(0, 0x192012e042c048a04bb06000229073b03b504b3056004bb02ca00b906ff061f), (0,
                0x1af05b705e8038001cc04a0064e000e031a0709026a03e2046201f70232017d), (0,
                0x101022a074805c6065902cf05d803fb071c015b0087039e05da071f054006dc), (0,
                0xdf02c804d0013f06d80220017c054406270205050a01e102ba0394061c0460), (0,
                0x9e070205c3061005b30270052201ed027e061402da03d904c4041200fb0247), (0,
                0x32401510400003b072105ae03ca052a0671013806f801d3038d0293035c0307), (0,
                0x61001c7031c057405a900e6069b04020536068c067f06d600a10434054903d2), (0,
                0x68706b204d10527010c033301fa05d2051c024d01560708014005c0072d02a3), (0,
                0x13f06ef0711029004ef02d70722029a05550446004d06ab0265035a05d700d4), (0,
                0x69c01f700ba02940128010105700030000e0458072c066301b105b6044a02c0), (0,
                0x41904540213037205cc04e40176073e07480227032804b9066804b9021f068a), (0,
                0x19c02fa043d0416042d0200054000ed04a50587049a0647009f04cf05870434), (1,
                0xf6073501fd04e201cc03b0043202b8), (4, 703)], (925, 923, 1784, 1790))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      have hl_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ),
          (0 : ℤ)), [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ),
          (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ),
          (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]),
          (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
          a.any (Nat.beq (((1 : ℤ) * u 0 + (3 : ℤ) * u 1 + (8 : ℤ) * u 2 +
          (18 : ℤ) * u 3) % (29 : ℤ)).toNat) = true) := by
        have hp : Sieve45GoodPrime 6551 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
        have h5 : (5 : ZMod 6551) ≠ 0 := by decide
        have h2 : (2 : ZMod 6551) ≠ 0 := by decide
        have : Fact (Nat.Prime 6551) := ⟨hp.1⟩
        have : Fact ((5 : ZMod 6551) ≠ 0) := ⟨h5⟩
        rcases hArith 6551 hp h2 with ⟨valid, toJ, hM⟩
        have hpt_ex := hgp 6551 hp h2
        rcases hComb.2.2.2.2.2.1 6551 2521412999101279483200 203 1 61 95 47 0 ((1128, 1415, 3240,
            1769))
          h2 valid toJ hM
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
          ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
        have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((61 : ℕ) : ℤ) * u 1 + ((95 : ℕ) : ℤ) * u 2 +
            ((47 : ℕ) : ℤ) * u 3) % (29 : ℤ)) =
            (((1 : ℤ) * u 0 + (3 : ℤ) * u 1 + (8 : ℤ) * u 2 + (18 : ℤ) * u 3) % (29 : ℤ)) := by
          rw [show (((1 : ℕ) : ℤ) * u 0 + ((61 : ℕ) : ℤ) * u 1 + ((95 : ℕ) : ℤ) * u 2 +
              ((47 : ℕ) : ℤ) * u 3) =
            ((1 : ℤ) * u 0 + (3 : ℤ) * u 1 + (8 : ℤ) * u 2 + (18 : ℤ) * u 3) +
              (29 : ℤ) * ((0 : ℤ) * u 0 + (2 : ℤ) * u 1 + (3 : ℤ) * u 2 + (1 : ℤ) * u 3) from by
              push_cast; ring, Int.add_mul_emod_self_left]
        have hmu' : m - v = ((2521412999101279483200 : ℕ) : ℤ) • u := by
          ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
        intro a hva
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
        rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
            | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
            | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
            | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
            | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 6551 5241 2521412999101279483200 29 203 1 61 95 47 ((1128,
              1415, 3240, 1769)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 6549 5)
            ([Sum.inr (false, s45Deg2 1433 3832 2790 1448),
              Sum.inl ([(0, 0x88417e5046f10f9049901c51717129303ea004b18ad1412023b0dd506c31615), (0,
                0x9390bdd0d2912fb09970d2a0cf70c24084315d90d8010ca0bdc058514fc00d1), (0,
                0x18ca0c87191302300df403a012fe10d30cd5125218cf144d034a0036130f0dde), (0,
                0x11d1040e04460e1c192118ab08b50a06032611d802fa0a820432105013b91381), (0,
                0x4a2153d0c950586073b080e04170a0c06640afe0a5e153102da0c1b0435109e), (0,
                0x13b11411034d09690e871300172809e80bfb0ad0196a0fb40d48118816bd04b3), (0,
                0x173b14ac05440699061910b10afc153801a315170af516f30727149315160445), (0,
                0x25603c9083b055a03bb01f111a208270aac15db01ef189217b10b2b050417ed), (0,
                0x9a50cee006c142e12f2077313eb0ce11338103902fe007a006e106f10831297), (0,
                0x4d312310b930b7e0d0309e50d2912ea140605d704b20cc40f010ff509410667), (0,
                0x8a816581830144318e9030510ce08c21748072c1376175d0fde0b920a330119), (0,
                0x34613240e6303e016690a72014501e9034d09b9009311d5171d17e70dc11501), (1,
                0xa4a0304084c00530c930f800c2a0c33), (4, 1150)], (574, 3172, 5870, 925))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 6551 5241 2521412999101279483200 29 203 1 61 95 47 ((1128,
              1415, 3240, 1769)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by
                                rw [hv2]; decide)
                                    (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 6549 6546)
            ([Sum.inr (false, s45Deg2 574 3172 681 5626),
              Sum.inl ([(0, 0x1ff154312f114570f3009390d62152c088d1211179302020c4e07f918e80b88), (0,
                0x1819036f01ed15e00d7515fa12c6011a0c0b11240bd9060e05531266163318b4), (0,
                0x36e0f6402f505f3130707090b220ff706d816b202c3087f14f90647163b07da), (0,
                0xcd40fc7081711e1005c0f7613f10c2807460ba00b0514c012a801a616b604fe), (0,
                0x4ac02fb1815037b04a213070835194e04e30f8112700acb181a0b0c0cd30682), (0,
                0x15ca197a11c416a20e920546120d047a069e065a15af03800a9a0cf2101c0469), (0,
                0x13900ea8093b05e9180c0a5c17290e2d0a95175714fe09451551019816531186), (0,
                0x15d90c2602ea181a136801a30aab16f313bd0da90af403f60e971659068a0b12), (0,
                0x179a132e0a8a177c01240be30311036c13540d4110d4123715f11233046a16f3), (0,
                0xd1a090c0d1f031e17d50f88187f0c430a130158064f138309f9100311080267), (0,
                0x10f80116158607a204c30de2077911bc0206009509180cc7175a123f16b01690), (0,
                0x9f13f317dd0c091937022c18680bf201c90e370ebe0cc10c72057f069b06bb), (1,
                0x11ea0215055e0a6d07870982093c0cfa), (4, 2172)], (1433, 3832, 3761, 5103))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 6551 5241 2521412999101279483200 29 203 1 61 95 47 ((1128,
              1415, 3240, 1769)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 6550 5)
            ([Sum.inr (false, s45Deg2 1957 449 5103 1469),
              Sum.inl ([(0, 0x8e9148d0a5a0d7c117406a30711117e164c067405c104390dfd0c6700f4114c), (0,
                0x13240ce111d106600d5a054d0ac7068406fe11db03610b5d03f6159508f018f9), (0,
                0x1863044512fc16a3099d101a0b0e176900f10deb133d0c5411d0084203dd08cc), (0,
                0x83e0c0200fa0cf8090d15ec088c0f2e0e16157707c5155507f207f4089b1109), (0,
                0x17bb025702a205430a090e5a116c033e0793163d165b0c0101910b2e0243178d), (0,
                0x7e1110c183817881861025516ee05c2014215190dd309070b7e0f6d098a0df6), (0,
                0x163d0831047018df0b74192a0c5917e40ee107fe056209fa02760d01083910a7), (0,
                0x1546193110e0007202c410a8045b06a701b402a815b20e6e0a6e0a521621035a), (0,
                0x55106500b2d03eb17040a25179d0b2e187f07b00bb708f4066c18a803de0f71), (0,
                0x92118df190104dd05690692041812a704c1155a041518a90b8b03bd03fc0111), (0,
                0x180c174b0c3e000615a8137f16920a6b12310ba4153d09f6167d11d302e5128e), (0,
                0x14d10857001b136d0ce40719150a1541105d0f7310a110cc07ce12a2050f0584), (1,
                0x15210b3d0f0617b307850e2d17c60df6), (4, 3043)], (5993, 2672, 85, 2058))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 6551 5241 2521412999101279483200 29 203 1 61 95 47 ((1128,
              1415, 3240, 1769)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by
                                rw [hv2]; decide)
                                    (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 6550 6546)
            ([Sum.inr (false, s45Deg2 5993 2672 6466 4493),
              Sum.inl ([(0, 0x17ee14d8040d0dd10e08060f095408dc0aed158309aa0f730ede04d712480b74),
                (0, 0x63305bd055b161a038202430c660b4d01c40a2c0f930c5e170e0ec905fa0e27), (0,
                0x1402114104e8098a0c2e08d30c4f109e0c470ff41421098a0d1408c7193f1840), (0,
                0x9f00e5f0212151616ba08fd05700aaf01731193158c151106f607d004ae189e), (0,
                0x15fa0e9b06520a5607e517a10b76019d003816fc145511bb08ce01be14e000e3), (0,
                0xcb10c0700c417d40468068d178f00af10460b2b01a70e2310ea0a2519791126), (0,
                0xa830b4415b3159a051a0cc9150108080f1e001707e8140518630ffa191e13e4), (0,
                0x123a0c1c185a05ba077b041e0e7705a207be004e0d68120d0c3f07de0e7204f2), (0,
                0x11ea01b3003b024502a2159003d1194204a204fc063d0d7e04240cf50c511065), (0,
                0x16bf08bf0a5d03f700e716ca1908026e1730062a17ca135c04a51987099d0adb), (0,
                0xe5b0e02105a18bc0bc41170113018950eed123505f90553110a073101050930), (0,
                0x7d0015006fe0bee0c9e0d351583014503aa07e3076601e5166b084d054f0c9b), (1,
                0x87c132009bd085a0429167108460acd), (4, 2428)], (1957, 449, 1448, 5082))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 6551 5241 2521412999101279483200 29 203 1 61 95 47 ((1128,
              1415, 3240, 1769)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 5)
            ([Sum.inr (false, s45Deg2 6138 1578 5755 1773),
              Sum.inl ([(0, 0x7600856004012200d5a058312230e00161c02bb09da0df11405013411c9078f), (0,
                0x172c08030cdf0eb11710002315b313ef025c0ebe122312ab138f170d09390b49), (0,
                0x134000dd165918d314ad015718a903ad0da20b87113f0dc7011f15ff0a5b10be), (0,
                0xe9b091a0cfe18ab0b19007a08d607f20bee109e155712460da903ed002f08fd), (0,
                0x1720009100bd0f7a15bf16c412c911450a42088f0cf414250d3c0ccc18181874), (0,
                0x13e40eda0e7b0be4076c15d60cc5074816be14900e8217f4137711b90b91034b), (0,
                0x101000b417180943173b0e4c0c8c037316da0a42060317eb0d67083b0e2218e7), (0,
                0x11b00dfa151e0a1609a9005f142d07d011fb07ba007c008400c70c5116bb13ab), (0,
                0xd7600ac07df14b900130711034e175c02ab124c097d0dc2157d0e980caf12d5), (0,
                0xd090fef10b414ed03e403ab09140aa40f1a01cc09d1083d1196040d0e700288), (0,
                0x14e811b802cb15d50c2806720e2614b314c519400188137a14d0060317c30595), (0,
                0xcc107c606b5051c137811220d96166002820c89019115731569186e08c50a40), (1,
                0x67310360f0c01bc0d78073307971337), (4, 1984)], (2530, 6334, 2120, 2755))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 6551 5241 2521412999101279483200 29 203 1 61 95 47 ((1128,
              1415, 3240, 1769)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 6546)
            ([Sum.inr (false, s45Deg2 2530 6334 4431 3796),
              Sum.inl ([(0, 0xc4b17310f1c1279048c0d84056d0bb709d714c60e7c01280ca014bd182f1625), (0,
                0x10f167d0bd60fdf0e3804f1099d12de11c406170fef00b8132005f413b8026b), (0,
                0x4c30b0800771321096301230bc71304053e088910f60432100708c00b110b9e), (0,
                0x17e1180d024e106314e507370cf707511341011605c50a3204c0024c0a521244), (0,
                0xdae141903c90b1e0b840a641591190205d310f907be0b6217cd0ce90d7e0249), (0,
                0x6d40b5f0bb903110a83031e0c2f197d0db6055715b317b20fe0064e147c052f), (0,
                0xca71195136b00170cd3084706c7108a011409ce158c13f712a502a2048f0677), (0,
                0x1d2007315ee07bd0d5f089c0a931321189b13ad110618e410f20a3c193011fe), (0,
                0x18b6026b11d3165f10b905e7002417690634119617e4169604d4099c177e0580), (0,
                0x30200fa02e801d9156301eb161f0385071b18141725148a0e6213a3190015a4), (0,
                0x12a12260b13163e0c8314b3049312a4142b12db133a118608f00e5c12530a92), (0,
                0x7618690b620fc60375022905ee041712720aba078c18c211ce0f810cf50816), (1,
                0x102d03cb14820f151158172e0dc518a6), (4, 1693)], (6138, 1578, 796, 4778))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 6551 5241 2521412999101279483200 29 203 1 61 95 47 ((1128,
              1415, 3240, 1769)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 5)
            ([Sum.inr (false, s45Deg2 3343 3976 1123 2128),
              Sum.inl ([(0, 0x2890d8409af029509bc171f04c7109002c01755042b05800fb10a39194b1038), (0,
                0x14e310b41165148b0e1805570fc213b801e90be7060e0a1d0f300471195e14a7), (0,
                0xb280a3b0aa8096306ff090a161512e510230035068a175d1887006b16f20d31), (0,
                0x6330f0a1936112213770b29067710e9131a135e04f90d2b001218c1002f00ed), (0,
                0x5d40449029e160915a915c300dc0413107603a416a604e107e20dfc199418a2), (0,
                0xa65016d0aa60d3f0394176d027800a4046305510206050a0a0908e814a9057d), (0,
                0x14a8168610620cf80872154217f1012d11d30f6909a0170313fd09ce15ba0d46), (0,
                0xe9a1988070814a1177b0a1c102a07b7142b01830534007111b00f68024317d5), (0,
                0xcdc019512c40e3a11aa0cd70ad70f061464147c041c0125024b181205430ffb), (0,
                0x1b7089c034b019e14da0d1910440fbd08bd119915b10b5f04050b320d711038), (0,
                0xc80016114ea10d80ebd11b1041c00870b54059a14b306a215b60f5718de14de), (0,
                0x13bb0a13077402bb13600c5e020f0f6f0c9906af173d0fe00e8e05fd02d50b4f), (1,
                0xfb30025194410ed090314ac01ad07b7), (4, 1438)], (5241, 3628, 6146, 1700))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      exact ⟨hl_0, hl_1⟩
  have hsub_1 := hblk_1.1
  have hsub_2 := hblk_1.2
  exact ⟨hsub_0, hsub_1, hsub_2⟩

end SingmastersConjecture
