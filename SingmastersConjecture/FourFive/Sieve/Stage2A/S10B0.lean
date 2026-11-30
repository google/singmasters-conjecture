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
# Mordell–Weil Sieve Stage 2A S10B0 (Pillar 6)

Proves `sieve45_stage2a_s10_b0` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S10B0`). -/
theorem sieve45_stage2a_s10_b0 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (26915475787200 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]),
      (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]),
      (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0, 58])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (52 : ℤ) * u 1 + (16 : ℤ) * u 2 +
      (60 : ℤ) * u 3) % (67 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0,
      49]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0, 18]), (((0 : ℤ), (0 : ℤ), (0 : ℤ),
      (1 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ),
      (1 : ℤ)), [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ),
      (2 : ℤ)), [0]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)),
      [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (4 : ℤ) * u 1 +
      (31 : ℤ) * u 2 + (48 : ℤ) * u 3) % (67 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]),
      (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]),
      (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (1 : ℤ) * u 1 + (55 : ℤ) * u 2 +
      (29 : ℤ) * u 3) % (67 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]),
      (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]),
      (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (34 : ℤ) * u 1 + (56 : ℤ) * u 2 +
      (4 : ℤ) * u 3) % (67 : ℤ)).toNat) = true) :=
  by
  have hblk_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)),
      [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)),
      [0]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0, 58])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (52 : ℤ) * u 1 + (16 : ℤ) * u 2 +
      (60 : ℤ) * u 3) % (67 : ℤ)).toNat) = true) ∧ (∀ a : List ℕ, ((v 0, v 1, v 2, v 3),
      a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0, 49]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ),
      (0 : ℤ)), [0, 18]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ),
      (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ),
      (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ),
      (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 +
      (4 : ℤ) * u 1 + (31 : ℤ) * u 2 + (48 : ℤ) * u 3) % (67 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hl_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ),
          (0 : ℤ)), [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ),
          (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ),
          (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]),
          (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)),
          [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ),
          (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]), (((-1 : ℤ), (1 : ℤ),
          (1 : ℤ), (-1 : ℤ)), [0, 58])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
          a.any (Nat.beq (((1 : ℤ) * u 0 + (52 : ℤ) * u 1 + (16 : ℤ) * u 2 +
          (60 : ℤ) * u 3) % (67 : ℤ)).toNat) = true) := by
        have hp : Sieve45GoodPrime 349 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
        have h5 : (5 : ZMod 349) ≠ 0 := by decide
        have h2 : (2 : ZMod 349) ≠ 0 := by decide
        have : Fact (Nat.Prime 349) := ⟨hp.1⟩
        have : Fact ((5 : ZMod 349) ≠ 0) := ⟨h5⟩
        rcases hArith 349 hp h2 with ⟨valid, toJ, hM⟩
        have hpt_ex := hgp 349 hp h2
        rcases hComb.2.2.2.2.2.1 349 26915475787200 67 1 52 16 60 0 ((39, 335, 346, 1))
          h2 valid toJ hM
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
          ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
        have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((52 : ℕ) : ℤ) * u 1 + ((16 : ℕ) : ℤ) * u 2 +
            ((60 : ℕ) : ℤ) * u 3) % (67 : ℤ)) =
            (((1 : ℤ) * u 0 + (52 : ℤ) * u 1 + (16 : ℤ) * u 2 + (60 : ℤ) * u 3) % (67 : ℤ)) := by
          push_cast; rfl
        have hmu' : m - v = ((26915475787200 : ℕ) : ℤ) • u := by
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
          exact hComb.2.2.2.2.2.2.1 349 70 26915475787200 67 67 1 52 16 60 ((39, 335, 346,
              1)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 347 5)
            ([Sum.inr (false, s45Deg2 198 58 78 191),
              Sum.inl ([(0, 0xa6000d0046013e00e101340135001e00c9000500e200d10083003200db0158), (0,
                0x13700310141003600bc009000ec00c100f9003300980041003900bf012f0100), (1,
                0x6f01050047008100f3009e00a800d8)], (9, 203, 109, 75)),
              Sum.inr (false, s45Deg1 124 163),
              Sum.inr (false, s45Deg2 347 89 104 256),
              Sum.inl ([(0, 0x7400f60033010e00df001d0159003500d500e10036001c00ca00ac00e40019), (2,
                0x1f012b00fc00d9), (3, 0xc000e3), (4, 140)], (187, 16, 72, 219))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 349 70 26915475787200 67 67 1 52 16 60 ((39, 335, 346,
              1)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 347 344)
            ([Sum.inr (false, s45Deg2 187 16 277 130),
              Sum.inl ([(0, 0x3200c50030011000e000b6011100180038002f00e6008c0143007401420083), (2,
                0x31013f00cb0038), (3, 0x790002), (4, 123)], (347, 89, 245, 93)),
              Sum.inr (false, s45Deg1 124 186),
              Sum.inr (false, s45Deg2 9 203 240 274),
              Sum.inl ([(0, 0x150003b00b200d0013f000b007d0072012600e7000c015400f4006700e2015a), (0,
                0xac0080006c0042013000ee01040034001f0026007b0046014100a300c600b4), (1,
                0x7400c000a300dc00b000940058001b)], (198, 58, 271, 158))]) (by rfl)
                (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 349 70 26915475787200 67 67 1 52 16 60 ((39, 335, 346,
              1)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 348 5)
            ([Sum.inr (false, s45Deg2 286 151 260 271),
              Sum.inl ([(0, 0x6c003f010700ff011200470123010b0007012000c4003000fe011e010d0044), (0,
                0xc8008a006d00930069007b011c003500dc014800360129013d00e9002f0066), (0,
                0xad003d006d006300f6010700b300b001530125005e00b401170001007f00be), (0,
                0xbf003200a3013f006000aa011f005100e4010000d9002500c100de008c00a2), (4, 251)], (191,
                246, 266, 305))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 349 70 26915475787200 67 67 1 52 16 60 ((39, 335, 346,
              1)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 348 344)
            ([Sum.inr (false, s45Deg2 191 246 83 44),
              Sum.inl ([(0, 0xda00bb00960149009f00190147014a000d0086009800d700a300b300a9007f), (0,
                0xaf0118015c004b0038010d00fb011f00d100c90129012b013900bd00bb011f), (0,
                0xa5004d010e012300aa0095005400a1002e012400d1015800ab00bb00a2013c), (0,
                0x11700280053007b01490065012600ed00ed00ec00f90110008700a101330156), (4, 264)],
                (286, 151, 89, 78))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 349 70 26915475787200 67 67 1 52 16 60 ((39, 335, 346,
              1)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 5)
            ([Sum.inr (false, s45Deg2 55 190 148 190),
              Sum.inl ([(0, 0x6012b010500af002300c7010c0076009300eb0014013500030095009c0078), (0,
                0x14800de013b00db00e900ee0020013a002000c3003200c5008a010b004100be), (3, 0x77004d),
                (4, 172)], (44, 13, 177, 101)),
              Sum.inr (false, s45Deg2 142 236 180 147),
              Sum.inr (false, s45Deg2 119 292 312 320),
              Sum.inl ([(0, 0xf5003401500077008b0023011b00cb00c1010800c8005f013a003201510126), (1,
                0x91015a0001014700ab008f011f014d), (2, 0x6000b5007800c2)], (347, 12, 214, 289))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 349 70 26915475787200 67 67 1 52 16 60 ((39, 335, 346,
              1)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 344)
            ([Sum.inr (false, s45Deg2 347 12 135 60),
              Sum.inl ([(0, 0x3400150085011a0045012b00ca01140009014f0090009400ee01450099011f), (1,
                0x3000700105011e00d400f500fd0090), (2, 0xf600b5006b0120), (4, 296)], (142, 236,
                169, 202)),
              Sum.inr (false, s45Deg2 44 13 172 248),
              Sum.inr (false, s45Deg2 263 80 91 234),
              Sum.inl ([(0, 0x9500b100a3008000da008900b60092001300870033001e00a50095000100a5), (0,
                0x1e007b0103010c012600110053006f00c5003b015500b9013c000600670061), (3, 0xbe0085)],
                (55, 190, 201, 159))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 349 70 26915475787200 67 67 1 52 16 60 ((39, 335, 346,
              1)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 5)
            ([Sum.inr (false, s45Deg2 340 161 178 328),
              Sum.inl ([(0, 0x13601580020004b0081013d003f010400b0009500c50157013d008500670158), (1,
                0x8d00ba003300560050008d00d8013c), (2, 0x119005200aa0007), (4, 229)], (343, 92,
                312, 132)),
              Sum.inr (false, s45Deg2 92 301 134 137),
              Sum.inr (false, s45Deg2 124 31 15 275),
              Sum.inl ([(0, 0xfa0159001b001a006b0017004b0064002b004b00130111010d00bc001e0072), (1,
                0x14e003e0117011a0048004300810158), (2, 0x3f015c015c004a), (4, 343)], (7, 232, 278,
                88)),
              Sum.inr (false, s45Deg2 105 319 110 238),
              Sum.inr (false, s45Deg2 251 4 123 59),
              Sum.inl ([(3, 0x14b012a), (4, 341)], (181, 2, 255, 325))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 349 70 26915475787200 67 67 1 52 16 60 ((39, 335, 346,
              1)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 344)
            ([Sum.inr (false, s45Deg2 181 2 94 24),
              Sum.inl ([(2, 0x34012a00a300aa)], (105, 319, 239, 111)),
              Sum.inr (false, s45Deg2 7 232 71 261),
              Sum.inr (false, s45Deg2 218 43 24 304),
              Sum.inl ([(0, 0x5e014d002a003e007d008400250157000e008f00280024003a008200390157), (1,
                0x117007a01580083014600e1006a00d5), (2, 0x23008500de0073), (4, 144)], (92, 301,
                215, 212)),
              Sum.inr (false, s45Deg2 343 92 37 217),
              Sum.inr (false, s45Deg2 13 170 130 239),
              Sum.inl ([(0, 0x940059008e00da008600dc002e00570093007c013c00d00077008a00540033), (1,
                0x3f00ba011f012f002600f801360069), (2, 0x49001c011c0092)], (340, 161, 171, 21))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 349 70 26915475787200 67 67 1 52 16 60 ((39, 335, 346,
              1)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 344)
            ([Sum.inr (false, s45Deg2 312 60 3 348),
              Sum.inl ([(0, 0x4e000e010600e3014f00db015500d80034007a012100070095009e00840081), (0,
                0xd6005b00730112010d012c00ae00bb00790048001101400155007a00910118), (0,
                0xc1015a00c1002700fa010600b7000900d7011f00d400f400f3011100110029), (0,
                0x135015b0012006200d4015800bc0126006c00c100bb001900f001230095012e), (4, 275)], (43,
                76, 58, 152))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 349 70 26915475787200 67 67 1 52 16 60 ((39, 335, 346,
              1)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 5)
            ([Sum.inr (false, s45Deg2 43 76 291 197),
              Sum.inl ([(0, 0x3f013d00e7014600d5003a00ff00210041009300e800ad012601500135008d), (0,
                0x300c900c900c3008c0131000701420028004c0116010900960049008c0026), (0,
                0x15800ca013c00e4010000de0055002b015600cc00050134006d01380159008e), (0,
                0x3f00f0014800fc0125002d005900b1001200190114001600b501490005015c), (4, 328)], (312,
                60, 346, 1))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 349 70 26915475787200 67 67 1 52 16 60 ((39, 335, 346,
              1)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 3 25)
            ([Sum.inr (false, s45Deg2 111 129 99 306),
              Sum.inl ([(0, 0xef005700cf007900ca0045000e003b00cf00b300c50103000500b801160017), (0,
                0x12b00700059007b011e00c4008f00a6006e0084008900550024007c00b0006c), (0,
                0xb500df010600ae00b0004a00590090003c014e002d00b7005c005c00230095), (0,
                0xb0013a001e012901290117011000f6010c004f005500ca005500e6005d00b6), (4, 175)], (103,
                129, 256, 138))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 349 70 26915475787200 67 67 1 52 16 60 ((39, 335, 346,
              1)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by
                                rw [hv2]; decide)
                                    (by rw [hv3]; decide) hpt_ex [0, 58] (s45Deg1 7 275)
            ([Sum.inr (false, s45Deg2 60 39 269 205),
              Sum.inl ([(0, 0x55014a00870020005d0092011c0117014900ad0009009c00cc011200d90138), (0,
                0x3e01180075013a0059005c001401050030011500fc0020004f005f007f00fd), (0,
                0x14f007200e00083010300a800780133006600a100dc012a012b00950038007c), (1,
                0x1050057013900c6000500b300a6006a)], (67, 80, 130, 273)),
              Sum.inr (true, s45Deg1 333 56),
              Sum.inr (false, s45Deg2 96 83 213 338),
              Sum.inl ([(2, 0xae00e5007500c9), (3, 0x4c0109), (4, 54)], (253, 140, 45, 303))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      have hl_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ),
          (0 : ℤ)), [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ),
          (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ),
          (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0, 49]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0, 18]),
          (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)),
          [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ),
          (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]), (((-1 : ℤ), (1 : ℤ),
          (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
          a.any (Nat.beq (((1 : ℤ) * u 0 + (4 : ℤ) * u 1 + (31 : ℤ) * u 2 +
          (48 : ℤ) * u 3) % (67 : ℤ)).toNat) = true) := by
        have hp : Sieve45GoodPrime 379 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
        have h5 : (5 : ZMod 379) ≠ 0 := by decide
        have h2 : (2 : ZMod 379) ≠ 0 := by decide
        have : Fact (Nat.Prime 379) := ⟨hp.1⟩
        have : Fact ((5 : ZMod 379) ≠ 0) := ⟨h5⟩
        rcases hArith 379 hp h2 with ⟨valid, toJ, hM⟩
        have hpt_ex := hgp 379 hp h2
        rcases hComb.2.2.2.2.2.1 379 26915475787200 67 1 4 31 48 0 ((173, 244, 56, 283))
          h2 valid toJ hM
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
          ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
        have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((4 : ℕ) : ℤ) * u 1 + ((31 : ℕ) : ℤ) * u 2 +
            ((48 : ℕ) : ℤ) * u 3) % (67 : ℤ)) =
            (((1 : ℤ) * u 0 + (4 : ℤ) * u 1 + (31 : ℤ) * u 2 + (48 : ℤ) * u 3) % (67 : ℤ)) := by
          push_cast; rfl
        have hmu' : m - v = ((26915475787200 : ℕ) : ℤ) • u := by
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
          exact hComb.2.2.2.2.2.2.1 379 76 26915475787200 67 67 1 4 31 48 ((173, 244, 56,
              283)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 377 5)
            ([Sum.inr (false, s45Deg2 146 117 285 198),
              Sum.inl ([(0, 0x3c002b00af005b00d700bc00b8010600040039003c00a80164011900670169), (0,
                0x3000c5010c0087010000ab008100a0006f010f001f00ee016400e6015f0120), (0,
                0x6300170105006b00c900d000340004014601140063008c00ac0152013c013d), (0,
                0xfd009d012700cd002d011a002f011a017400020094012b0129003c00a10113), (4, 220)], (79,
                136, 132, 330))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 379 76 26915475787200 67 67 1 4 31 48 ((173, 244, 56,
              283)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 377 374)
            ([Sum.inr (false, s45Deg2 79 136 247 49),
              Sum.inl ([(0, 0xa101720079007c00ad003b0132003000c8003700e300a500c20020005a0032), (0,
                0x10000ac00eb00f301270011005300190071011b00c700bb004a007601270020), (0,
                0x5f001b0083001d017a008a00ca00080015010e00cb00b700db001000b60128), (0,
                0x130007e014800ce012f002e00180119008600b50059008f013d007a015600c2), (4, 294)],
                (146, 117, 94, 181))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 379 76 26915475787200 67 67 1 4 31 48 ((173, 244, 56,
              283)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 378 5)
            ([Sum.inr (false, s45Deg2 251 213 272 160),
              Sum.inl ([(0, 0xca00a700aa011401130138003c0152011c014500aa011f00b60084007c0041), (0,
                0xce01390056001100a9006d0172002d0032000b009a01440077004b00c500ef), (0,
                0x4c003100ad0065008c00290094008b00f6009901230057001301280126016e), (0,
                0x620108016f010f00b4008f000501530073003500b600e9012f0076010c00c8), (4, 72)], (333,
                255, 361, 150))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 379 76 26915475787200 67 67 1 4 31 48 ((173, 244, 56,
              283)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 378 374)
            ([Sum.inr (false, s45Deg2 333 255 18 229),
              Sum.inl ([(0, 0xff0025014a0172002e011301000107010c0069001e00290024007101630154), (0,
                0x13001350146016000d7009d00f6009c01260140016600890040013700c10113), (0,
                0xa9001f0089013c00d6003700ed0142000f005200c40070014d010f0110005f), (0,
                0x3c0140014100af00e30123005a000a00c800e6004e00f3001a00e0002c0024), (4, 10)], (251,
                213, 107, 219))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 379 76 26915475787200 67 67 1 4 31 48 ((173, 244, 56,
              283)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 49] (s45Deg1 0 5)
            ([Sum.inr (false, s45Deg2 50 26 255 71),
              Sum.inl ([(0, 0xa100ff016900a60167010800f9014a00ad005c0166001900f2004d000c004b), (0,
                0x7500df003f0153014b0119005d00c800b80048005b00e2010e0005005500d7), (1,
                0xe8002a00f1004100ae010d00650009), (2, 0x12a00c300550122), (3, 0xb008e), (4, 296)],
                (50, 26, 124, 308)),
              Sum.inr (true, s45Deg1 0 374),
              Sum.inr (false, s45Deg2 165 158 28 241),
              Sum.inl ([(0, 0x1e011200f4002d0164013d001d0133008200c0000c004800a5005300590146)],
                (165, 158, 351, 138))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 379 76 26915475787200 67 67 1 4 31 48 ((173, 244, 56,
              283)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by
                                rw [hv2]; decide)
                                    (by rw [hv3]; decide) hpt_ex [0, 18] (s45Deg1 0 374)
            ([Sum.inr (false, s45Deg2 165 158 28 241),
              Sum.inl ([(0, 0x1e011200f4002d0164013d001d0133008200c0000c004800a5005300590146)],
                (165, 158, 351, 138)),
              Sum.inr (true, s45Deg1 0 5),
              Sum.inr (false, s45Deg2 50 26 255 71),
              Sum.inl ([(0, 0xa100ff016900a60167010800f9014a00ad005c0166001900f2004d000c004b), (0,
                0x7500df003f0153014b0119005d00c800b80048005b00e2010e0005005500d7), (1,
                0xe8002a00f1004100ae010d00650009), (2, 0x12a00c300550122), (3, 0xb008e), (4, 296)],
                (50, 26, 124, 308))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 379 76 26915475787200 67 67 1 4 31 48 ((173, 244, 56,
              283)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 5)
            ([Sum.inr (false, s45Deg2 126 199 123 219),
              Sum.inl ([(0, 0xba010f00870080017300e1004a00480127013b012d01380127010e00a00136), (0,
                0xcd0031014800b500af0109013c00ef017000e7001f001f00fb0028011c00dc), (0,
                0xa300be00cd015b0101011c00df0111006f008c0100009800a500fb00be004a), (0,
                0x134009500200155012400170043017300f0011000dd008c01140152010b0024), (4, 212)],
                (158, 10, 361, 114))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 379 76 26915475787200 67 67 1 4 31 48 ((173, 244, 56,
              283)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 374)
            ([Sum.inr (false, s45Deg2 158 10 18 265),
              Sum.inl ([(0, 0x580048012f004100a90165010d0151009400a400bc00ff009800d8015800ba), (0,
                0xd2010100f5007000e000b600ac006d011b00750067003e00da009d013e0056), (0,
                0xfd007b00a400340042001c005300b100c500b70032012e00030014016900ca), (0,
                0x15401190135015400b400b0004800ce005200de00e00080009300e3009b0110), (4, 171)],
                (126, 199, 256, 160))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 379 76 26915475787200 67 67 1 4 31 48 ((173, 244, 56,
              283)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 374)
            ([Sum.inr (false, s45Deg2 104 268 90 210),
              Sum.inl ([(0, 0x12c0025011c000d011400740084007300e4012a00a700d5008e0080013c0010), (0,
                0x5a003100030052002d003f006f0107010600f30164006b009400ca00320102), (0,
                0x90013a004101720002003f013e00900051005a00dc003c006d0063015300d0), (0,
                0x9e015d0013003c016c010c00c3015800b8009f010500c6006400f20033004b), (4, 327)], (274,
                254, 107, 213))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 379 76 26915475787200 67 67 1 4 31 48 ((173, 244, 56,
              283)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 5)
            ([Sum.inr (false, s45Deg2 274 254 272 166),
              Sum.inl ([(0, 0x15000bc007f0036012b00f5016300bb0010014900a5013e0118010500ec0107), (0,
                0x178016401130103007a0026014700d8001c010400dc004200d7015b017800a0), (0,
                0x17700f7008f006901720123016a00e0011f0167005d008500800121002a0175), (0,
                0x14400e700db007800170177009b006a0027000c011d009b002000060104010d), (4, 150)],
                (104, 268, 289, 169))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 379 76 26915475787200 67 67 1 4 31 48 ((173, 244, 56,
              283)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 3 25)
            ([Sum.inr (false, s45Deg2 211 111 33 353),
              Sum.inl ([(0, 0x1a00c8006c0145003201450161002d004f00fe0089002f0049011b004a00d2), (0,
                0xfd003c00a2013000cb003c001c01750147005300cd00a2015f00bf013a00b8), (0,
                0x5a002e00c5002b007601040069009300af00ef0035016100e700d501390014), (0,
                0x10b0137014f0076003700cf004600a8008e009100390119004f001c0044001d), (4, 275)],
                (281, 4, 317, 82))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 379 76 26915475787200 67 67 1 4 31 48 ((173, 244, 56,
              283)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 275)
            ([Sum.inr (false, s45Deg2 75 152 341 314),
              Sum.inl ([(0, 0x52007200b3001b006b000e012b00530146004e00b6006600820135010b003c), (0,
                0x134017a010200320118007c000e00a6003b00ee00e600160096012c0128004e), (0,
                0xbf007500af01310078007600500110011a016f001c0043008a0109012c00d1), (0,
                0x9a003d00bf00a100c400da014600970114011d00df00d100f7000b00e00129), (4, 251)], (86,
                221, 311, 272))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      exact ⟨hl_0, hl_1⟩
  have hsub_0 := hblk_0.1
  have hsub_1 := hblk_0.2
  have hblk_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)),
      [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)),
      [0]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (1 : ℤ) * u 1 + (55 : ℤ) * u 2 +
      (29 : ℤ) * u 3) % (67 : ℤ)).toNat) = true) ∧ (∀ a : List ℕ, ((v 0, v 1, v 2, v 3),
      a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)),
      [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)),
      [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)),
      [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (34 : ℤ) * u 1 +
      (56 : ℤ) * u 2 + (4 : ℤ) * u 3) % (67 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hl_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ),
          (0 : ℤ)), [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ),
          (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ),
          (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]),
          (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)),
          [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ),
          (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]), (((-1 : ℤ), (1 : ℤ),
          (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
          a.any (Nat.beq (((1 : ℤ) * u 0 + (1 : ℤ) * u 1 + (55 : ℤ) * u 2 +
          (29 : ℤ) * u 3) % (67 : ℤ)).toNat) = true) := by
        have hp : Sieve45GoodPrime 331 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
        have h5 : (5 : ZMod 331) ≠ 0 := by decide
        have h2 : (2 : ZMod 331) ≠ 0 := by decide
        have : Fact (Nat.Prime 331) := ⟨hp.1⟩
        have : Fact ((5 : ZMod 331) ≠ 0) := ⟨h5⟩
        rcases hArith 331 hp h2 with ⟨valid, toJ, hM⟩
        have hpt_ex := hgp 331 hp h2
        rcases hComb.2.2.2.2.2.1 331 26915475787200 67 1 1 55 29 0 ((221, 154, 8, 250))
          h2 valid toJ hM
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
          ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
        have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((1 : ℕ) : ℤ) * u 1 + ((55 : ℕ) : ℤ) * u 2 +
            ((29 : ℕ) : ℤ) * u 3) % (67 : ℤ)) =
            (((1 : ℤ) * u 0 + (1 : ℤ) * u 1 + (55 : ℤ) * u 2 + (29 : ℤ) * u 3) % (67 : ℤ)) := by
          push_cast; rfl
        have hmu' : m - v = ((26915475787200 : ℕ) : ℤ) • u := by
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
          exact hComb.2.2.2.2.2.2.1 331 265 26915475787200 67 67 1 1 55 29 ((221, 154, 8,
              250)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 329 5)
            ([Sum.inr (false, s45Deg2 39 272 90 323),
              Sum.inl ([(0, 0x2500cd005e00900109004d00d70106002e0106006e0087001800c101390017), (0,
                0x11d013c007a00d000830089009300780074005d00d301110068010c005a0137), (0,
                0x129007700b100a4010f00cc00c000fc00e6001900b0005300e5010a013900d2), (2,
                0xbd002900b90033), (3, 0x116011f), (4, 321)], (146, 92, 325, 65)),
              Sum.inr (false, s45Deg2 52 180 74 138),
              Sum.inr (false, s45Deg2 96 56 246 304),
              Sum.inl ([(1, 0xf00ce00e100a100c600dc000f00ca)], (158, 72, 244, 326))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 331 265 26915475787200 67 67 1 1 55 29 ((221, 154, 8,
              250)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 329 326)
            ([Sum.inr (false, s45Deg2 158 72 87 5),
              Sum.inl ([(1, 0x9d014a00810128007e0130005d0093), (4, 219)], (52, 180, 257, 193)),
              Sum.inr (false, s45Deg2 146 92 6 266),
              Sum.inr (false, s45Deg2 159 151 298 49),
              Sum.inl ([(0, 0xe0009900eb010800be012f002f00a10008005800cc004e007700680015002a), (0,
                0x14a00a00047003f002f009600bb0040010000eb00b500e101440094004c00ae), (0,
                0x4200d800dd0072012b00d6010000c6005a00e700fb000a013f005900750091), (2,
                0x21011200de0090), (3, 0xde012e)], (39, 272, 241, 8))]) (by rfl)
                (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 331 265 26915475787200 67 67 1 1 55 29 ((221, 154, 8,
              250)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 330 5)
            ([Sum.inr (false, s45Deg2 283 282 4 330),
              Sum.inl ([(0, 0x89013f01350126004a002f013d00eb0099003c00ec013000d5007f00fd0025), (0,
                0x12b00570076001f00ed010000df008b00f4010a012400f800d800640105003d), (0,
                0x74010900380105008a00a3001600e1008700cb00f801030009003b0047000d), (0,
                0x9b008300c800040075013d001f00d9003e00e10065012a00c800500107001b), (4, 98)], (246,
                246, 100, 6))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 331 265 26915475787200 67 67 1 1 55 29 ((221, 154, 8,
              250)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 330 326)
            ([Sum.inr (false, s45Deg2 246 246 231 325),
              Sum.inl ([(0, 0x8e012500bb002200f0014000420135008b00b000f6011f000f00a500c20087), (0,
                0x9d006c006d013000b00027000b007800c10036011e00d1004c004400770012), (0,
                0x6b00c400cb0108008c00790094005e0050008f0003004f000400e8009c0080), (0,
                0x12e009b012c0110008a008000c4008800f900b50069011f0070002b00f70065), (4, 285)],
                (283, 282, 327, 1))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 331 265 26915475787200 67 67 1 1 55 29 ((221, 154, 8,
              250)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 5)
            ([Sum.inr (false, s45Deg2 262 161 2 115),
              Sum.inl ([(0, 0x12000b00c500b100f8010a009e0035003500e200e9009500d300ce00f6011b), (0,
                0x7a00d100c6003500fc0125010e009e003c0123012e00f90067004a000d0093), (0,
                0x6500c0008200ac011200820114000900bb00c800d3005000cd010000d800d0), (0,
                0x3900e30085007d00640119008d0006010a00f80122012e008b01360040000f), (4, 40)], (88,
                129, 194, 56))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 331 265 26915475787200 67 67 1 1 55 29 ((221, 154, 8,
              250)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 326)
            ([Sum.inr (false, s45Deg2 88 129 137 275),
              Sum.inl ([(0, 0x1002000a700db00f1014a00d401100134008d0010001800be00ae012d00b6), (0,
                0x4a007a00e3000e000200be009700ef0119007b00f50123001500b6002a00d2), (0,
                0xf0148012800630064005700300073001500bf00630139007d00a4011800fc), (0,
                0xf00e500c7002e013c013600b80050002f002b0025005f004600480107009e), (4, 153)], (262,
                161, 329, 216))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 331 265 26915475787200 67 67 1 1 55 29 ((221, 154, 8,
              250)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 5)
            ([Sum.inr (false, s45Deg2 146 5 193 242),
              Sum.inl ([(0, 0x115000400b700e4008600c5004f0112009200cb007e009b000a003300fc00d7), (0,
                0x55008100d1006b003500e8000d00ed0142007b000900ac0064010100540122), (0,
                0x114000200760037002800dd00e0010e00bb013700cc0098009400e000fe002c), (1,
                0xb700f40124005d011c003b011600c2)], (84, 257, 7, 292)),
              Sum.inr (false, s45Deg2 321 215 253 85),
              Sum.inr (false, s45Deg2 16 13 189 205),
              Sum.inl ([(2, 0x11900e70145005a), (3, 0x5e008c)], (51, 282, 231, 197)),
              Sum.inr (false, s45Deg2 145 100 64 133)]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 331 265 26915475787200 67 67 1 1 55 29 ((221, 154, 8,
              250)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 326)
            ([Sum.inr (false, s45Deg2 145 100 267 198),
              Sum.inr (false, s45Deg2 51 282 100 134),
              Sum.inr (false, s45Deg2 158 328 180 1),
              Sum.inl ([(2, 0x290077005000e3), (3, 0x6700ff)], (321, 215, 78, 246)),
              Sum.inr (false, s45Deg2 84 257 324 39),
              Sum.inr (false, s45Deg2 82 101 5 248),
              Sum.inl ([(0, 0xb50052007200ae013d00e5003a0080013f010200c70142009600b2009a00ec), (0,
                0xe500ae00b500c2005f001c0107013500f500d1003c010e012700610056008e), (0,
                0x14300a3012b0051009f00ff001000f500e50084007200a600ab00cb01290121), (2,
                0x135013000960005), (3, 0x13d0056), (4, 308)], (146, 5, 138, 89))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 331 265 26915475787200 67 67 1 1 55 29 ((221, 154, 8,
              250)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 326)
            ([Sum.inr (false, s45Deg2 159 45 52 37),
              Sum.inl ([(0, 0xe601490021005c007d009b004c002a00d3012b008f0010001700ea0124000b), (0,
                0xdb0105004e006c00ae0056014900620040002a00f000b7006900e700c6002d), (0,
                0x25005d001a012701400075013b009500b10085011000ee014900df0112008e), (0,
                0xa300b00092011a005200f200670146012400f400c600a5000d00b501340016), (4, 156)], (130,
                17, 311, 106))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 331 265 26915475787200 67 67 1 1 55 29 ((221, 154, 8,
              250)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 5)
            ([Sum.inr (false, s45Deg2 130 17 20 225),
              Sum.inl ([(0, 0xc6006b0037000e00ee0115005c00fb00ba0042001a01370068008700db0125), (0,
                0xdb002b0040007c0067009400ef009200b000c8014100aa014400f3009e0121), (0,
                0x11c003300c500fd00cc004e0060013a004300fa0056000a00810020013c0002), (0,
                0xa00e6000c00900095001100cc013d01190006014400af005b007200a900e8), (4, 209)], (159,
                45, 279, 294))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 331 265 26915475787200 67 67 1 1 55 29 ((221, 154, 8,
              250)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 3 25)
            ([Sum.inr (false, s45Deg2 295 285 29 312),
              Sum.inl ([(0, 0x13e00f60084012100df00c800f80062014800b300ce002a013b0062005d009f), (0,
                0x12013c00850121006c002200a4013b00e1010000360056011400130106000f), (0,
                0x3b0085000d00250092002300c9012400c300ef006500ba0010008a013c00ae), (0,
                0xd00040133003d00670039007700460042012e00f6008900e10030008d00fd), (4, 87)], (250,
                249, 75, 70))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 331 265 26915475787200 67 67 1 1 55 29 ((221, 154, 8,
              250)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 275)
            ([Sum.inr (false, s45Deg2 93 83 93 31),
              Sum.inl ([(0, 0x4e004700df00770143009d008f012e00e901350019009300570068010100ee), (2,
                0x210070009400dd), (3, 0xc80062)], (115, 43, 0, 258)),
              Sum.inr (false, s45Deg2 209 250 293 287),
              Sum.inr (false, s45Deg2 304 278 233 274),
              Sum.inl ([(0, 0x11e0060011400ea0061004e004001140022001a00d501290044004c00860105), (0,
                0x1010014009f00c800fc013b000c010a009300a2000500df012000f1011e0094), (1,
                0x6e0070010700400091002700980122), (4, 6)], (321, 14, 306, 230))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      have hl_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ),
          (0 : ℤ)), [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ),
          (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ),
          (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]),
          (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)),
          [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ),
          (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]), (((-1 : ℤ), (1 : ℤ),
          (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
          a.any (Nat.beq (((1 : ℤ) * u 0 + (34 : ℤ) * u 1 + (56 : ℤ) * u 2 +
          (4 : ℤ) * u 3) % (67 : ℤ)).toNat) = true) := by
        have hp : Sieve45GoodPrime 839 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
        have h5 : (5 : ZMod 839) ≠ 0 := by decide
        have h2 : (2 : ZMod 839) ≠ 0 := by decide
        have : Fact (Nat.Prime 839) := ⟨hp.1⟩
        have : Fact ((5 : ZMod 839) ≠ 0) := ⟨h5⟩
        rcases hArith 839 hp h2 with ⟨valid, toJ, hM⟩
        have hpt_ex := hgp 839 hp h2
        rcases hComb.2.2.2.2.2.1 839 26915475787200 67 1 34 56 4 0 ((274, 746, 463, 512))
          h2 valid toJ hM
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
          ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
        have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((34 : ℕ) : ℤ) * u 1 + ((56 : ℕ) : ℤ) * u 2 +
            ((4 : ℕ) : ℤ) * u 3) % (67 : ℤ)) =
            (((1 : ℤ) * u 0 + (34 : ℤ) * u 1 + (56 : ℤ) * u 2 + (4 : ℤ) * u 3) % (67 : ℤ)) := by
          push_cast; rfl
        have hmu' : m - v = ((26915475787200 : ℕ) : ℤ) • u := by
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
          exact hComb.2.2.2.2.2.2.1 839 168 26915475787200 67 67 1 34 56 4 ((274, 746, 463,
              512)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 837 5)
            ([Sum.inr (false, s45Deg2 585 619 369 400),
              Sum.inl ([(0, 0x1e008002bf0344009101f401a000110065000b015301b802aa01af01f100c2), (0,
                0x286008c008d017603050167032f01ab011f01d201f702e6023b029401cf004a), (0,
                0x8d0159032d011f013d018a011c01d501af005500cf01890128022801ce0283), (0,
                0xaa018602630218002e01ca02d0000f00400141005f00b4003100a70171010c), (4, 264)], (197,
                125, 432, 785))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 839 168 26915475787200 67 67 1 34 56 4 ((274, 746, 463,
              512)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 837 834)
            ([Sum.inr (false, s45Deg2 197 125 407 54),
              Sum.inl ([(0, 0x220033d010202c4025f010c029a01010178009c01cc0223004e005b01a901b7), (0,
                0xea005a012101b200be014f01fc01f60082021501a4015c01ba00130139009d), (0,
                0x2b701890212005c02dd000b0042013e0191030e023b030d00e4027a022c02a7), (0,
                0x164017502910311018d0302026e0223029b006c02c002be0069031b00f40225), (4, 734)],
                (585, 619, 470, 439))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 839 168 26915475787200 67 67 1 34 56 4 ((274, 746, 463,
              512)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 838 5)
            ([Sum.inr (false, s45Deg2 563 801 154 517),
              Sum.inl ([(0, 0x29300e3011b0152023a003f024202bb008a01ac017d02e401ce001902bb0002), (0,
                0x20f00e501cb009f020b0033011d002a01ef01ea004300810231024102cb01b1), (0,
                0x18a02ae01a200a3014d025002dd001d011400eb0081027e010800de022f02ad), (0,
                0x28c030f0136009f01580328012f033f010901f3026a01ce02dc026000a40145), (4, 330)],
                (221, 481, 237, 221))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 839 168 26915475787200 67 67 1 34 56 4 ((274, 746, 463,
              512)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 838 834)
            ([Sum.inr (false, s45Deg2 221 481 602 618),
              Sum.inl ([(0, 0x1f00194012401a2029000bd0013011c02e4010f030401b60052013603240174), (0,
                0x30c013b018d013d01f300620007016100dc004c00a1011000630004008902f1), (0,
                0x502e6025d0149026901cc028702f401fd005702d9011902cf001d02a10200), (0,
                0x123033a025c0281021900f802a00198018000b3023402190271007603070109), (4, 303)],
                (563, 801, 685, 322))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 839 168 26915475787200 67 67 1 34 56 4 ((274, 746, 463,
              512)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 5)
            ([Sum.inr (false, s45Deg2 338 730 346 754),
              Sum.inl ([(0, 0x1240317024d0319013f0308022401aa00fa020b02da01fb03170330024700b7), (0,
                0x7f003600d801da0172033902dd011b00d401ea0115005b0116021000570184), (0,
                0x284017b031c0065006900b402fe00c302130074033e0044000f011c022302b5), (1,
                0x2fb01d60171026200c40005010b0131), (2, 0x58012d01800122)], (473, 68, 520, 102)),
              Sum.inr (false, s45Deg2 16 22 89 334),
              Sum.inr (false, s45Deg2 369 762 610 179),
              Sum.inl ([(4, 108)], (397, 816, 340, 593)),
              Sum.inr (false, s45Deg2 779 264 482 32),
              Sum.inr (false, s45Deg2 816 762 409 820)]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 839 168 26915475787200 67 67 1 34 56 4 ((274, 746, 463,
              512)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 834)
            ([Sum.inr (false, s45Deg2 816 762 430 19),
              Sum.inl ([(4, 179)], (779, 264, 357, 807)),
              Sum.inr (false, s45Deg2 397 816 499 246),
              Sum.inr (false, s45Deg2 369 762 229 660),
              Sum.inl ([(4, 109)], (16, 22, 750, 505)),
              Sum.inr (false, s45Deg2 473 68 319 737),
              Sum.inr (false, s45Deg2 833 100 688 595),
              Sum.inl ([(0, 0x8d024e030a031d0013024e031a00f50010002402bd020601d10217000802ea), (0,
                0x190208004c020601400218031f020a0166017f02d102450178016301cb006f), (0,
                0x1a700dc01d4004e0125012b01b802ce00f602e90274012f02b0023a029e029c), (1,
                0x30a00db028d011d0265027000360192), (3, 0x261009e), (4, 726)], (338, 730, 493,
                85))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 839 168 26915475787200 67 67 1 34 56 4 ((274, 746, 463,
              512)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 5)
            ([Sum.inr (false, s45Deg2 174 587 365 234),
              Sum.inl ([(0, 0x28800e10324025a00af02d0008003390028000d0110010a02af021901cb0065), (0,
                0x34001cc02a40137003e02460043016e01ec00c4009d0126005d007a0221005f), (0,
                0x15f00fa007c011d02ec02bf00b202380202009a00c402c700df02700188015b), (0,
                0x36033801c602f903450001026b025902940072001d02830330028701e3006d), (4, 783)], (29,
                819, 370, 776))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 839 168 26915475787200 67 67 1 34 56 4 ((274, 746, 463,
              512)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 834)
            ([Sum.inr (false, s45Deg2 29 819 469 63),
              Sum.inl ([(0, 0x331031c0061014f019900ac02e801f3012601e80099016b01a602e30054033f), (0,
                0x2d9023d032d016102d90339017d01f50345027102cb0087025200c4003a00c2), (0,
                0x14602e1010d0200019a02aa0082029701de0099004e0130023c0157011601f3), (0,
                0x2a703260263029901bf0226012602b300400172027102580136033a02ec0069), (4, 50)], (174,
                587, 474, 605))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 839 168 26915475787200 67 67 1 34 56 4 ((274, 746, 463,
              512)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 834)
            ([Sum.inr (false, s45Deg2 146 228 411 272),
              Sum.inl ([(0, 0x34602670223013501f40281024b02f70243004400a502ca020f0308009f0331), (0,
                0xf500bb016b02b100760037032f0166015a00540301024402ca0330023c01b8), (0,
                0x1c201fe02a202a702c501b8027200dc024a02630029020a01e402d3019c0063), (0,
                0x23701e60006023d027100d70311011c0311023101cf02c7003d018002ac0258), (4, 112)],
                (245, 73, 80, 332))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 839 168 26915475787200 67 67 1 34 56 4 ((274, 746, 463,
              512)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 5)
            ([Sum.inr (false, s45Deg2 245 73 759 507),
              Sum.inl ([(0, 0xac01e7027e029f00aa01ab02c801f102fc016e0026028e02dc0012008d0035), (0,
                0x14300b3018002a801f7018701dd008800e402b400ec033b02ef029400d20085), (0,
                0x31001a010c018702f7006202e3018a01f202630139007b0271011b00250301), (0,
                0x16d021601e3019f00a300670295016102ff01ad032800aa0075034102540267), (4, 686)],
                (146, 228, 428, 567))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 839 168 26915475787200 67 67 1 34 56 4 ((274, 746, 463,
              512)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 3 25)
            ([Sum.inr (false, s45Deg2 504 341 478 804),
              Sum.inl ([(0, 0x12001520019031701a7000d012902d5004e008501c702d4028b030c00690071), (0,
                0x11b026c0099014502230306024c010a012701540029025f0136013e0110031b), (0,
                0x1130188000b0096024201e9011f0272001f033c018d02ec00e90213029002fe), (0,
                0x2c401b30210020301020204003d00e7001e0072016b00320025024302e1011d), (4, 173)],
                (420, 573, 578, 347))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 839 168 26915475787200 67 67 1 34 56 4 ((274, 746, 463,
              512)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 275)
            ([Sum.inr (false, s45Deg2 140 194 682 448),
              Sum.inl ([(0, 0x2c1024200660193002100b4019800cb010c01ab0339025601e902f202fc0084), (0,
                0x3f031e03250129002100410092010e007502f80092003900d300e801e7016e), (0,
                0x185016f00e901140299000100b60315026c029c016100b60239031002260056), (0,
                0x3200c600d0022b02db013000140249015502d9018c01ae02f501bc02af00b2), (4, 208)], (395,
                677, 758, 635))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      exact ⟨hl_0, hl_1⟩
  have hsub_2 := hblk_1.1
  have hsub_3 := hblk_1.2
  exact ⟨hsub_0, hsub_1, hsub_2, hsub_3⟩

end SingmastersConjecture
