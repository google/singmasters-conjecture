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
# Mordell–Weil Sieve Stage 2A S13B5 (Pillar 6)

Proves `sieve45_stage2a_s13_b5` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S13B5`). -/
theorem sieve45_stage2a_s13_b5 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (a : List ℕ)
    (hva : ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0, 46]),
      (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0,
      37]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0, 16]), (((0 : ℤ), (0 : ℤ), (1 : ℤ),
      (0 : ℤ)), [0, 17, 43])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)))
    (hmu : ∀ i : Fin 4, m i - v i = (2068427398770532800 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    a.any (Nat.beq (((1 : ℤ) * u 0 + (3 : ℤ) * u 1 + (18 : ℤ) * u 2 +
      (20 : ℤ) * u 3) % (53 : ℤ)).toNat) = true :=
  by
  as_aux_lemma =>
    have hp : Sieve45GoodPrime 101 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
    have h5 : (5 : ZMod 101) ≠ 0 := by decide
    have h2 : (2 : ZMod 101) ≠ 0 := by decide
    have : Fact (Nat.Prime 101) := ⟨hp.1⟩
    have : Fact ((5 : ZMod 101) ≠ 0) := ⟨h5⟩
    rcases hArith 101 hp h2 with ⟨valid, toJ, hM⟩
    have hpt_ex := hgp 101 hp h2
    rcases hComb.2.2.2.2.2.1 101 2068427398770532800 53 1 3 18 20 0 ((78, 73, 100, 39))
      h2 valid toJ hM
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
      ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
    have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((3 : ℕ) : ℤ) * u 1 + ((18 : ℕ) : ℤ) * u 2 +
        ((20 : ℕ) : ℤ) * u 3) % (53 : ℤ)) =
        (((1 : ℤ) * u 0 + (3 : ℤ) * u 1 + (18 : ℤ) * u 2 + (20 : ℤ) * u 3) % (53 : ℤ)) := by
      push_cast; rfl
    have hmu' : m - v = ((2068427398770532800 : ℕ) : ℤ) • u := by
      ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
    rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
        | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩ | ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
    · rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 101 81 2068427398770532800 53 53 1 3 18 20 ((78, 73, 100,
          39)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 46] (s45Deg1 99 5)
        ([Sum.inr (false, s45Deg2 42 78 14 63),
          Sum.inl ([(0, 0x44002400400053003800250057005d0021003c00280041001d002b00030037), (0,
            0x230048005e004e002d0014004300210003000d003d003b004f002300410006), (1,
            0x38000400400017004e003800030010), (2, 0x39003f005a0019)], (39, 26, 58, 35)),
          Sum.inr (true, s45Deg1 95 19),
          Sum.inr (false, s45Deg2 95 74 63 30),
          Sum.inl ([(2, 0x50000f00500027), (4, 8)], (45, 12, 31, 40))])
            (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
    · rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 101 81 2068427398770532800 53 53 1 3 18 20 ((78, 73, 100,
          39)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 99 96)
        ([Sum.inr (false, s45Deg2 45 12 70 61),
          Sum.inl ([(2, 0x2f005d004d0023), (4, 51)], (95, 74, 38, 71)),
          Sum.inr (false, s45Deg1 95 82),
          Sum.inr (false, s45Deg2 39 26 43 66),
          Sum.inl ([(0, 0x64000a002c0022000600330005004e0052002b005f0047005700020062003b), (0,
            0x300340018003600340014002a00360062005a005c0022001e0045000e0017), (1,
            0x14000300630017003b000500140036), (2, 0x43003f00610012)], (42, 78, 87, 38))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
    · rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 101 81 2068427398770532800 53 53 1 3 18 20 ((78, 73, 100,
          39)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 37] (s45Deg1 100 5)
        ([Sum.inr (false, s45Deg2 13 93 13 35),
          Sum.inl ([(0, 0x39001d005e00370030003b001500580023002f005100440046005000140031), (0,
            0x2e00080039003e000700160063000200500060004500250005002c005a0039), (3, 0x34004d), (4,
            35)], (68, 3, 41, 30)),
          Sum.inr (true, s45Deg1 76 3),
          Sum.inr (false, s45Deg2 18 86 61 49),
          Sum.inl ([(1, 0x140016002b0044004a003200550050), (2, 0x1e0008002c003e), (3, 0xa0025)],
            (3, 31, 60, 57))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
    · rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 101 81 2068427398770532800 53 53 1 3 18 20 ((78, 73, 100,
          39)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 16] (s45Deg1 100 96)
        ([Sum.inr (false, s45Deg2 3 31 41 44),
          Sum.inl ([(1, 0x470046000f000f000f00360025001a), (2, 0x1a003c00600009), (3, 0x460061)],
            (18, 86, 40, 52)),
          Sum.inr (true, s45Deg1 76 98),
          Sum.inr (false, s45Deg2 68 3 60 71),
          Sum.inl ([(0, 0x360009001d005c000100530033006000080053002e004b0033001e002b0049), (0,
            0x2f004f00210058002700470025001a0035005d002e003c0026003c001b0037), (3, 0x140058), (4,
            30)], (13, 93, 88, 66))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
    · rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 101 81 2068427398770532800 53 53 1 3 18 20 ((78, 73, 100,
          39)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 17, 43] (s45Deg1 0 5)
        ([Sum.inr (false, s45Deg2 36 89 51 67),
          Sum.inl ([(3, 0x5b0025), (4, 87)], (51, 7, 76, 14)),
          Sum.inr (false, s45Deg1 92 26),
          Sum.inr (false, s45Deg2 20 82 23 76),
          Sum.inl ([(1, 0x62004000440053003c005a0045001f), (3, 0x270015)], (32, 62, 75, 44)),
          Sum.inr (true, s45Deg1 85 23),
          Sum.inr (false, s45Deg2 30 21 9 37),
          Sum.inl ([(0, 0x4f0002001e003f00340028004f004d00500028003900030028002100120057), (1,
            0x700500033001b00490059000c0060)], (99, 85, 16, 92)),
          Sum.inr (true, s45Deg1 59 19),
          Sum.inr (false, s45Deg2 83 95 74 60),
          Sum.inl ([(1, 0x1e003700080030003f005d003a0034)], (93, 19, 62, 95))])
            (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)

end SingmastersConjecture
