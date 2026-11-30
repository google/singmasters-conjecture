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
# Mordell–Weil Sieve Stage 2A S18B4 (Pillar 6)

Proves `sieve45_stage2a_s18_b4` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S18B4`). -/
theorem sieve45_stage2a_s18_b4 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (6654008904628276556164800 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0, 1]),
      (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0,
      13]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0, 46]), (((1 : ℤ), (0 : ℤ), (2 : ℤ),
      (2 : ℤ)), [0, 13]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)),
      [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (6 : ℤ) * u 1 +
      (40 : ℤ) * u 2 + (39 : ℤ) * u 3) % (59 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]),
      (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]),
      (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (23 : ℤ) * u 1 + (0 : ℤ) * u 2 +
      (9 : ℤ) * u 3) % (59 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]),
      (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]),
      (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]),
      (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (53 : ℤ) * u 1 + (0 : ℤ) * u 2 +
      (29 : ℤ) * u 3) % (59 : ℤ)).toNat) = true) :=
  by
  have hsub_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0, 1]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)),
      [0, 13]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0, 46]), (((1 : ℤ), (0 : ℤ), (2 : ℤ),
      (2 : ℤ)), [0, 13]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)),
      [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (6 : ℤ) * u 1 +
      (40 : ℤ) * u 2 + (39 : ℤ) * u 3) % (59 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 139 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 139) ≠ 0 := by decide
      have h2 : (2 : ZMod 139) ≠ 0 := by decide
      have : Fact (Nat.Prime 139) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 139) ≠ 0) := ⟨h5⟩
      rcases hArith 139 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 139 hp h2
      rcases hComb.2.2.2.2.2.1 139 6654008904628276556164800 59 1 6 40 39 0 ((105, 67, 13, 21))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((6 : ℕ) : ℤ) * u 1 + ((40 : ℕ) : ℤ) * u 2 +
          ((39 : ℕ) : ℤ) * u 3) % (59 : ℤ)) =
          (((1 : ℤ) * u 0 + (6 : ℤ) * u 1 + (40 : ℤ) * u 2 + (39 : ℤ) * u 3) % (59 : ℤ)) := by
        push_cast; rfl
      have hmu' : m - v = ((6654008904628276556164800 : ℕ) : ℤ) • u := by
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
        exact hComb.2.2.2.2.2.2.1 139 28 6654008904628276556164800 59 59 1 6 40 39 ((105, 67, 13,
            21)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 1] (s45Deg1 137 5)
          ([Sum.inr (true, s45Deg1 36 72),
            Sum.inr (false, s45Deg2 33 17 81 52),
            Sum.inl ([(0, 0x2e0054008300500065003a003d0066000400260068004100200013006d0055), (0,
              0x1b004c0068007000590011006b001600620079001e000c000c00030035003b), (0,
              0x1d002f005b007a0045002a006e0048004600460071002e00740033002b0048), (1,
              0x1a003d0009008900650033003a004d)], (58, 44, 11, 91))]) (by rfl)
              (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 139 28 6654008904628276556164800 59 59 1 6 40 39 ((105, 67, 13,
            21)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 137 134)
          ([Sum.inr (false, s45Deg2 58 44 128 48),
            Sum.inl ([(0, 0x58005c005b00560024007d007a006b004f001b00330084006a00060066000a), (0,
              0x6200640086002a0034003a0030006e0049006c0050004300180074003e003d), (0,
              0x67001a0002003c006b002f005e001c000f0011003d0011006600780023007b), (1,
              0x66000e005f004c0033000a00230022)], (33, 17, 58, 87)),
            Sum.inr (false, s45Deg1 36 67)]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 139 28 6654008904628276556164800 59 59 1 6 40 39 ((105, 67, 13,
            21)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 138 5)
          ([Sum.inr (false, s45Deg2 45 31 46 70),
            Sum.inl ([(0, 0x2a003f005f0036003b0081002b0030006a0040001a00800014008700840011), (0,
              0x12002500750087002d0028005e007b008500190086002b0034005800040062), (0,
              0x24001900470036006f0018004a0019004b000e0080008400300061003e0039), (1,
              0x51008000530054005b002c00740080), (4, 129)], (73, 109, 28, 10))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 139 28 6654008904628276556164800 59 59 1 6 40 39 ((105, 67, 13,
            21)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 138 134)
          ([Sum.inr (false, s45Deg2 73 109 111 129),
            Sum.inl ([(0, 0x13003f003b0034004000240034007b001000220025007e002c005800700047), (0,
              0x55001200710066004e004100870018006200840049001a0008008200030031), (0,
              0xc000b0038004f00160081002c0017001900690079001a006e0031004a0055), (1,
              0x3b000e0051000c00170037006a0073), (4, 22)], (45, 31, 93, 69))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 139 28 6654008904628276556164800 59 59 1 6 40 39 ((105, 67, 13,
            21)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 5)
          ([Sum.inr (false, s45Deg2 127 46 100 67),
            Sum.inl ([(0, 0x4b0089006200230053001e00720014001b0009003a00110044004e000b0085), (0,
              0x66007a0037000e00340005001b008500060042000a0003002a00620047007a), (0,
              0x2f0053000c006500690089000800430031002200540058002b00720050006b), (1,
              0x7100470038008200470044004e002b), (4, 136)], (108, 4, 93, 9))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 139 28 6654008904628276556164800 59 59 1 6 40 39 ((105, 67, 13,
            21)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 134)
          ([Sum.inr (false, s45Deg2 108 4 46 130),
            Sum.inl ([(0, 0x3a007d00520003006600290088007b001d00550036003c008a00760009003f), (0,
              0x6f001c004f000e0088003f008700390064003e001100550027007a0079001d), (0,
              0x200060007600640032001e0028005600810003005900170016008800410038), (1,
              0x29000d008000840035003700280041), (4, 21)], (127, 46, 39, 72))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 139 28 6654008904628276556164800 59 59 1 6 40 39 ((105, 67, 13,
            21)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 5)
          ([Sum.inr (false, s45Deg2 119 129 65 106),
            Sum.inl ([(0, 0x32004a00140044000800030028004e00020054000e00230060005300140087), (1,
              0x7f003b0051002d007d001b006d0001), (2, 0x5b00460059004b), (4, 126)], (38, 116, 138,
              103)),
            Sum.inr (false, s45Deg2 76 9 94 44),
            Sum.inr (false, s45Deg2 121 125 38 86),
            Sum.inl ([(0, 0x560016002400770056001d0054004a0035004800630014006a0084001f0055), (2,
              0x1a0075007d0048)], (15, 130, 80, 127)),
            Sum.inr (false, s45Deg1 99 85),
            Sum.inr (false, s45Deg2 109 18 91 95),
            Sum.inl ([(2, 0x6200440004005e)], (78, 69, 27, 56))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 139 28 6654008904628276556164800 59 59 1 6 40 39 ((105, 67, 13,
            21)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 134)
          ([Sum.inr (false, s45Deg2 78 69 112 83),
            Sum.inl ([(2, 0x11004e005a0062)], (109, 18, 48, 44)),
            Sum.inr (false, s45Deg1 99 54),
            Sum.inr (false, s45Deg2 15 130 59 12),
            Sum.inl ([(0, 0x4700100044000a0054006d007a005b00440047003500050020001400780066), (2,
              0x4b0089006c0047), (4, 20)], (76, 9, 45, 95)),
            Sum.inr (false, s45Deg2 38 116 1 36),
            Sum.inr (false, s45Deg2 25 54 54 36),
            Sum.inl ([(0, 0x840083006f002800140015005d006a0059004e00550088004a0014003c0081), (1,
              0x2900670032008500640057001a0058), (2, 0x8200240075002d)], (119, 129, 74, 33))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 139 28 6654008904628276556164800 59 59 1 6 40 39 ((105, 67, 13,
            21)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 13] (s45Deg1 2 134)
          ([Sum.inr (false, s45Deg2 118 77 86 130),
            Sum.inl ([(1, 0x3500420074006e007a00570003001d), (3, 0x1d006a), (4, 94)], (6, 64, 34,
              9)),
            Sum.inr (true, s45Deg1 3 114),
            Sum.inr (false, s45Deg2 135 86 53 132),
            Sum.inl ([(1, 0x22001a0075007f000d003d005a0087), (2, 0x820061001f0053), (4, 8)], (86,
              29, 117, 100)),
            Sum.inr (false, s45Deg2 48 34 128 51),
            Sum.inr (false, s45Deg2 34 65 13 12),
            Sum.inl ([(0, 0x71004b00520060007a0024008400230078001f003e00170059007100180029), (1,
              0x7000530055001000270088003f0003), (2, 0xa008300350005), (4, 125)], (108, 9, 55,
              43))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 139 28 6654008904628276556164800 59 59 1 6 40 39 ((105, 67, 13,
            21)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 46] (s45Deg1 2 5)
          ([Sum.inr (false, s45Deg2 108 9 84 96),
            Sum.inl ([(0, 0xe000f0039006e0014002500270039005d00140014006400270007005e007c), (1,
              0x52002f008900500057007a002e001e), (2, 0x36007d0026007e), (3, 0x10005)], (48, 34, 11,
              88)),
            Sum.inr (false, s45Deg2 86 29 22 39),
            Sum.inr (false, s45Deg2 30 53 18 54),
            Sum.inl ([(1, 0x1d0018003d0033004e002a0073006e), (2, 0x650044005d0004)], (135, 86, 86,
              7)),
            Sum.inr (true, s45Deg1 3 25),
            Sum.inr (false, s45Deg2 6 64 105 130),
            Sum.inl ([(1, 0x5b00170060002a001a00810001006e), (3, 0x170066), (4, 28)], (118, 77, 53,
              9))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 139 28 6654008904628276556164800 59 59 1 6 40 39 ((105, 67, 13,
            21)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 13] (s45Deg1 3 25)
          ([Sum.inr (false, s45Deg2 6 64 105 130),
            Sum.inl ([(1, 0x5b00170060002a001a00810001006e), (3, 0x170066), (4, 28)], (118, 77, 53,
              9)),
            Sum.inr (true, s45Deg1 2 5),
            Sum.inr (false, s45Deg2 108 9 84 96),
            Sum.inl ([(0, 0xe000f0039006e0014002500270039005d00140014006400270007005e007c), (1,
              0x52002f008900500057007a002e001e), (2, 0x36007d0026007e), (3, 0x10005)], (48, 34, 11,
              88)),
            Sum.inr (false, s45Deg2 86 29 22 39),
            Sum.inr (false, s45Deg2 30 53 18 54),
            Sum.inl ([(1, 0x1d0018003d0033004e002a0073006e), (2, 0x650044005d0004)], (135, 86, 86,
              7))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      · rw [← hmod_eq]
        exact hComb.2.2.2.2.2.2.1 139 28 6654008904628276556164800 59 59 1 6 40 39 ((105, 67, 13,
            21)) h2 valid toJ hM
          (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
          (by
              rw [hv0]; decide)
                  (by
                      rw [hv1]; decide)
                          (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 136)
          ([Sum.inr (false, s45Deg2 28 81 50 56),
            Sum.inl ([(0, 0x83006f0086003c00010085006b0003008a0003008000120064007c001c0029)], (40,
              44, 42, 84)),
            Sum.inr (false, s45Deg2 78 13 10 15),
            Sum.inr (false, s45Deg2 110 52 40 42),
            Sum.inl ([(0, 0x65006c007e0013002f006c0088002a00110035007a0040007d001300070066), (1,
              0x120004001d0055004800270075005c), (3, 0x520083)], (42, 111, 10, 124)),
            Sum.inr (false, s45Deg2 80 17 36 67),
            Sum.inr (false, s45Deg2 107 85 134 123),
            Sum.inl ([(3, 0x5b007b)], (32, 1, 1, 33)),
            Sum.inr (false, s45Deg1 69 46),
            Sum.inr (false, s45Deg2 102 73 23 46),
            Sum.inl ([(2, 0x7e0073008a0082), (3, 0x82001d), (4, 114)], (12, 68, 79, 101))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hblk_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)),
      [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)),
      [0]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((1 : ℤ) * u 0 + (23 : ℤ) * u 1 + (0 : ℤ) * u 2 +
      (9 : ℤ) * u 3) % (59 : ℤ)).toNat) = true) ∧ (∀ a : List ℕ, ((v 0, v 1, v 2, v 3),
      a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)),
      [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)),
      [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)),
      [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]), (((-1 : ℤ), (1 : ℤ), (1 : ℤ), (-1 : ℤ)),
      [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (53 : ℤ) * u 1 +
      (0 : ℤ) * u 2 + (29 : ℤ) * u 3) % (59 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hl_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ),
          (0 : ℤ)), [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ),
          (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ),
          (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]),
          (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)),
          [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ),
          (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]), (((-1 : ℤ), (1 : ℤ),
          (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
          a.any (Nat.beq (((1 : ℤ) * u 0 + (23 : ℤ) * u 1 + (0 : ℤ) * u 2 +
          (9 : ℤ) * u 3) % (59 : ℤ)).toNat) = true) := by
        have hp : Sieve45GoodPrime 1741 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
        have h5 : (5 : ZMod 1741) ≠ 0 := by decide
        have h2 : (2 : ZMod 1741) ≠ 0 := by decide
        have : Fact (Nat.Prime 1741) := ⟨hp.1⟩
        have : Fact ((5 : ZMod 1741) ≠ 0) := ⟨h5⟩
        rcases hArith 1741 hp h2 with ⟨valid, toJ, hM⟩
        have hpt_ex := hgp 1741 hp h2
        rcases hComb.2.2.2.2.2.1 1741 6654008904628276556164800 59 1 23 0 9 0 ((1090, 250, 789,
            992))
          h2 valid toJ hM
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
          ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
        have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((23 : ℕ) : ℤ) * u 1 + ((0 : ℕ) : ℤ) * u 2 +
            ((9 : ℕ) : ℤ) * u 3) % (59 : ℤ)) =
            (((1 : ℤ) * u 0 + (23 : ℤ) * u 1 + (0 : ℤ) * u 2 + (9 : ℤ) * u 3) % (59 : ℤ)) := by
          push_cast; rfl
        have hmu' : m - v = ((6654008904628276556164800 : ℕ) : ℤ) • u := by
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
          exact hComb.2.2.2.2.2.2.1 1741 1393 6654008904628276556164800 59 59 1 23 0 9 ((1090, 250,
              789, 992)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1739 5)
            ([Sum.inr (false, s45Deg2 640 1218 1025 414),
              Sum.inl ([(0, 0x51b0085055d01d10596015603080306053a005600d9003f007201fe04ef0067), (0,
                0x3fc011806c60646016c0028067200a9015000e506c40273019a022903ee0696), (0,
                0x5ee03b80047063f0668001a021904f701b804a100e3042502720538015e0585), (1,
                0x64e03ab047902fb03cb0344008b0688), (4, 1234)], (955, 1518, 1212, 617))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 1741 1393 6654008904628276556164800 59 59 1 23 0 9 ((1090, 250,
              789, 992)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by
                                rw [hv2]; decide)
                                    (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1739 1736)
            ([Sum.inr (false, s45Deg2 955 1518 529 1124),
              Sum.inl ([(0, 0x16f063f02de05df0214020000e8059b027e043f025402e604b204df001a0441), (0,
                0x3570023031d006c05be02d8059501fb0522058c00e302b900b9048605b40547), (0,
                0xf102cb02e4009d000b01c906a7011506400459063203ad043b051b05a90113), (1,
                0x442046002f704f2050a016c014c01aa), (4, 362)], (640, 1218, 716, 1327))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 1741 1393 6654008904628276556164800 59 59 1 23 0 9 ((1090, 250,
              789, 992)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1740 5)
            ([Sum.inr (false, s45Deg2 1573 815 1398 1177),
              Sum.inl ([(0, 0x3170277016e020806a303750430066e03b20057018b023c06ba01f5025d036c), (0,
                0x66b01a2002c0237005203b305890561039a01d005bf050f06990531057d019e), (0,
                0x2df022d017a032e04f00107035b01a505530601010400b80498026203fe0461), (1,
                0x4dc01bb014d04dd01b604a104aa035c), (4, 1239)], (215, 328, 1008, 678))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 1741 1393 6654008904628276556164800 59 59 1 23 0 9 ((1090, 250,
              789, 992)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by
                                rw [hv2]; decide)
                                    (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1740 1736)
            ([Sum.inr (false, s45Deg2 215 328 733 1063),
              Sum.inl ([(0, 0x24201bc045305cf0512038e014401b605b9024503da06be035100910399040c), (0,
                0x257051b018f05360570009a061f05bb0018055b0250013b0562025802330549), (0,
                0x4a600dd069d04420155031604bb00da03f1055d041201e90486067001e103a2), (1,
                0x2d009f057d007703ae022f00490324), (4, 1430)], (1573, 815, 343, 564))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 1741 1393 6654008904628276556164800 59 59 1 23 0 9 ((1090, 250,
              789, 992)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 5)
            ([Sum.inr (false, s45Deg2 751 773 41 850),
              Sum.inl ([(0, 0xf201cb039302e700e60475031a002d012601d303970174045e04a1022f02f2), (0,
                0x187064704e001840110069a0153069f02ed047f02330095001f01e001b8068f), (0,
                0x45c011b051005f5002a038f064d014c01d404c9044104ca01da057206a80349), (1,
                0x311052304ed00d504c702c700b504bd), (4, 746)], (457, 210, 1475, 345))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 1741 1393 6654008904628276556164800 59 59 1 23 0 9 ((1090, 250,
              789, 992)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 1736)
            ([Sum.inr (false, s45Deg2 457 210 266 1396),
              Sum.inl ([(0, 0x2ac05d905b1068902570492046d064c01e306270395057c036d062600770272), (0,
                0x288036e060104dc05e5034504b80163045e02d703ab01b7064c05c205a40352), (0,
                0x4cf020d004e04970677041604b704da012d049600c2003c052206570409023d), (1,
                0x9303680542009502140016020601cd), (4, 856)], (751, 773, 1700, 891))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 1741 1393 6654008904628276556164800 59 59 1 23 0 9 ((1090, 250,
              789, 992)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 5)
            ([Sum.inr (false, s45Deg2 1696 653 91 1633),
              Sum.inl ([(0, 0x59605100216007a031000b601bf054b016a0623059a04c5012503b4011d000a), (0,
                0x5ac03d3064105300585023802d402cf039904810559058a04af047f02510446), (0,
                0x31c030a045804b501b205fd04460688036f021e00f304f601ac00cf013d0351), (1,
                0x3e000ef002101fe0027015c0304058c), (4, 682)], (1454, 19, 661, 1475))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 1741 1393 6654008904628276556164800 59 59 1 23 0 9 ((1090, 250,
              789, 992)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 1736)
            ([Sum.inr (false, s45Deg2 1454 19 1080 266),
              Sum.inl ([(0, 0xf202fa01ce01b100b6028f0297023a01170148038b03cd02d002f5011a05a0), (0,
                0x3d90685059b049b01df003405050375025d0400058d04290456011c03e403cf), (0,
                0x69e0510065001a300d1034206010319069605d706a701e7012f040005d60555), (1,
                0xb90641037005340547057405c80601), (4, 1365)], (1696, 653, 1650, 108))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 1741 1393 6654008904628276556164800 59 59 1 23 0 9 ((1090, 250,
              789, 992)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 1736)
            ([Sum.inr (false, s45Deg2 1264 1592 313 1704),
              Sum.inl ([(0, 0x4160418047c0381025c003705ff00a10516055104a701e504b604b5021c0522), (0,
                0x21e000901b9023f064001c5037a0369059d01b50464058305a6007100cd0518), (0,
                0x34c010102dd028f067d00eb0075013a013d05f604f4016706c10098062101cb), (1,
                0x66f01e20582025d021e04aa0474061b), (4, 1008)], (593, 701, 1007, 1169))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 1741 1393 6654008904628276556164800 59 59 1 23 0 9 ((1090, 250,
              789, 992)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 5)
            ([Sum.inr (false, s45Deg2 593 701 734 572),
              Sum.inl ([(0, 0x68d053a054a007202aa022201630071010f01f403f4002200540334067f010a), (0,
                0xbd03ef06300198056a05170205053c0067038101c1029001510410065303bb), (0,
                0x65204c102830427063a01b8024105db010c019e02310054008a008e064405bc), (1,
                0x53002b048101df05ff05d503ab01c7), (4, 1383)], (1264, 1592, 1428, 37))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 1741 1393 6654008904628276556164800 59 59 1 23 0 9 ((1090, 250,
              789, 992)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 3 25)
            ([Sum.inr (false, s45Deg2 1719 945 599 752),
              Sum.inl ([(0, 0x353050f060b05ec0155053d0428055e02e100980156012400c101b502d304d6), (0,
                0xe1009b030d00300617017b064b013c058405cd032c031e02e50671008605c1), (0,
                0x51605520050001c00d5065b0695024000330296038e05f6023300b202100664), (1,
                0x460671069c03b0061e007105550153), (4, 22)], (1010, 1311, 252, 780))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 1741 1393 6654008904628276556164800 59 59 1 23 0 9 ((1090, 250,
              789, 992)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 275)
            ([Sum.inr (false, s45Deg2 683 792 192 1051),
              Sum.inl ([(0, 0x1c050a022c01000057030f030f0138025304d201d8051005f9005006a4035b), (0,
                0x2c3014a04ff03340195037701310198032b06b103c20121043605d4034e0215), (0,
                0x5d3039a03ec06cc05970681056e0061025404300075040d066f019b006b043b), (1,
                0x10404ca047403fe038904da05ea0636), (4, 1538)], (1622, 437, 1357, 1532))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      have hl_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ),
          (0 : ℤ)), [0]), (((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (1 : ℤ),
          (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (-1 : ℤ), (0 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ),
          (0 : ℤ), (1 : ℤ), (0 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (-1 : ℤ), (0 : ℤ)), [0]),
          (((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)), [0]), (((0 : ℤ), (0 : ℤ), (0 : ℤ), (-1 : ℤ)),
          [0]), (((1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ)), [0]), (((-1 : ℤ), (-1 : ℤ), (-1 : ℤ),
          (-1 : ℤ)), [0]), (((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0]), (((-1 : ℤ), (1 : ℤ),
          (1 : ℤ), (-1 : ℤ)), [0])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
          a.any (Nat.beq (((1 : ℤ) * u 0 + (53 : ℤ) * u 1 + (0 : ℤ) * u 2 +
          (29 : ℤ) * u 3) % (59 : ℤ)).toNat) = true) := by
        have hp : Sieve45GoodPrime 2521 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
        have h5 : (5 : ZMod 2521) ≠ 0 := by decide
        have h2 : (2 : ZMod 2521) ≠ 0 := by decide
        have : Fact (Nat.Prime 2521) := ⟨hp.1⟩
        have : Fact ((5 : ZMod 2521) ≠ 0) := ⟨h5⟩
        rcases hArith 2521 hp h2 with ⟨valid, toJ, hM⟩
        have hpt_ex := hgp 2521 hp h2
        rcases hComb.2.2.2.2.2.1 2521 6654008904628276556164800 59 1 53 0 29 0 ((2001, 824, 270,
            1847))
          h2 valid toJ hM
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
          ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
        have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((53 : ℕ) : ℤ) * u 1 + ((0 : ℕ) : ℤ) * u 2 +
            ((29 : ℕ) : ℤ) * u 3) % (59 : ℤ)) =
            (((1 : ℤ) * u 0 + (53 : ℤ) * u 1 + (0 : ℤ) * u 2 + (29 : ℤ) * u 3) % (59 : ℤ)) := by
          push_cast; rfl
        have hmu' : m - v = ((6654008904628276556164800 : ℕ) : ℤ) • u := by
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
          exact hComb.2.2.2.2.2.2.1 2521 2017 6654008904628276556164800 59 59 1 53 0 29 ((2001,
              824, 270, 1847)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2519 5)
            ([Sum.inr (false, s45Deg2 30 479 761 2067),
              Sum.inl ([(0, 0x1410891010106e8063707c906e10006096e021f072c09230392073703750061), (0,
                0x30c002e079d040a071700290160068704ed06c0084b07ad006206fc034007d9), (0,
                0x509099d029e0243008004ce070907390351076b05b9041e022409b200170012), (1,
                0xd069b064a094900f9017b0262028f), (4, 749)], (1332, 2067, 1452, 917))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 2521 2017 6654008904628276556164800 59 59 1 53 0 29 ((2001,
              824, 270, 1847)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by
                                rw [hv2]; decide)
                                    (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2519 2516)
            ([Sum.inr (false, s45Deg2 1332 2067 1069 1604),
              Sum.inl ([(0, 0x2ae050b08c808cb0804021a093604510257040f059c036006a7026c01350183), (0,
                0x21303cc022a020006bf08d3034509d1087d009706f6017d091a07b101040705), (0,
                0x2e0234085506530620018a01420837077204d10143076b055e012e025e020e), (1,
                0x2d50693052806ed03a008dc02b5014e), (4, 1109)], (30, 479, 1760, 454))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 2521 2017 6654008904628276556164800 59 59 1 53 0 29 ((2001,
              824, 270, 1847)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2520 5)
            ([Sum.inr (false, s45Deg2 273 402 1073 7),
              Sum.inl ([(0, 0x10e070001c709c4094d068d055306ca0673050501fa05d801530087023106db), (0,
                0x2ad019b054905840611032e089d012b0847061d06be00a606fe013f01330027), (0,
                0x6e4007a084e065d0199065504730506089d074f02a208e0067e060502ec0780), (1,
                0x3b2043a05e401400458008202b50904), (4, 2227)], (1251, 1700, 1459, 1749))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 2521 2017 6654008904628276556164800 59 59 1 53 0 29 ((2001,
              824, 270, 1847)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by
                                rw [hv2]; decide)
                                    (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2520 2516)
            ([Sum.inr (false, s45Deg2 1251 1700 1062 772),
              Sum.inl ([(0, 0x60d085903a1009c016707e4067901d402e4016f08300427029a011d0688005a), (0,
                0x230690090708000913061d07840337004f021e0052066809a5002d023b04b7), (0,
                0x4ec01090470064b07c0028001f703b103be07590781018a0312043f00f108eb), (1,
                0x7ef00190906032d021e0215091a07c3), (4, 989)], (273, 402, 1448, 2514))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 2521 2017 6654008904628276556164800 59 59 1 53 0 29 ((2001,
              824, 270, 1847)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 5)
            ([Sum.inr (false, s45Deg2 339 835 1475 937),
              Sum.inl ([(0, 0x4c401e80797004005880473052e0441041f01a305950922079c04eb06b206b3), (0,
                0x9a303280834042b044805a805a500ce084a060706ea046105eb06fc026603a6), (0,
                0x2b301ff081d0709073d067c04b109b2024100a601e709620151092d0732013d), (1,
                0x3c404e00044031f07e0060802ca09bb), (4, 322)], (641, 1420, 542, 2232))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 2521 2017 6654008904628276556164800 59 59 1 53 0 29 ((2001,
              824, 270, 1847)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 0 2516)
            ([Sum.inr (false, s45Deg2 641 1420 1979 289),
              Sum.inl ([(0, 0x15508ef06f806320519060c028002bc05130690089c067b076c00c0017d040d), (0,
                0x384023200f7096c04be04e603b205c2028b0483017501e30379077a03040705), (0,
                0x25300a906f0073c021c0937039304cc098a0934000e074e09ad06f308970118), (1,
                0xa4038507f0031d0052007b0517013c), (4, 369)], (339, 835, 1046, 1584))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 2521 2017 6654008904628276556164800 59 59 1 53 0 29 ((2001,
              824, 270, 1847)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 5)
            ([Sum.inr (false, s45Deg2 1252 1788 263 264),
              Sum.inl ([(0, 0x152090f0836005002bc0249005e09d0086105b00965029b090407f508b10469), (0,
                0x2f203120631062f04c0026900c7048807ee06a90147039000b109190219097d), (0,
                0x294079900fa05a307fe094d007105d202090720046d029c06f307c300e80295), (1,
                0x101085800bd081c04a8081c042f034f), (4, 1355)], (2286, 1168, 1137, 744))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 2521 2017 6654008904628276556164800 59 59 1 53 0 29 ((2001,
              824, 270, 1847)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 1 2516)
            ([Sum.inr (false, s45Deg2 2286 1168 1384 1777),
              Sum.inl ([(0, 0x9660595061f0154070104e505b103f0040708af09ce028706ef07aa00ba00a2), (0,
                0x4110921047a002b087102e608f4057e02a8011008fe02c702550912059e0255), (0,
                0x7b805d300ce011c005201b002b30718056d07c408b70296047403ab02ef06e8), (1,
                0x1e2098b01cf0237029e075f04a60708), (4, 387)], (1252, 1788, 2258, 2257))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 2521 2017 6654008904628276556164800 59 59 1 53 0 29 ((2001,
              824, 270, 1847)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 2516)
            ([Sum.inr (false, s45Deg2 1121 2019 646 2123),
              Sum.inl ([(0, 0x5fb07110203069f0037008304ca02b3030b06fd01320887092d04e0037d057a), (0,
                0x5d209a702b700cf087108f008c7000b03ba047505ff05d70726033807e90330), (0,
                0x546023f08ac015905c00095099501ad096e02d9092a018f033c038d02f201bb), (1,
                0x7bd001707ea09b3061f045e067f0011), (4, 533)], (1099, 387, 511, 407))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 2521 2017 6654008904628276556164800 59 59 1 53 0 29 ((2001,
              824, 270, 1847)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 2 5)
            ([Sum.inr (false, s45Deg2 1099 387 2010 2114),
              Sum.inl ([(0, 0x641074a014903af02ca052509b908bb0982029308d2022d02b8028202d903dd), (0,
                0x42b072503f004aa07aa0087009804740198047d009f092c0270004e082c03fc), (0,
                0x1ee011607b502550194094507560738032608e5011b0982028a0025040d08c6), (1,
                0x1f306a800a1096d00db075b05bd0432), (4, 2496)], (1121, 2019, 1875, 398))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 2521 2017 6654008904628276556164800 59 59 1 53 0 29 ((2001,
              824, 270, 1847)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 3 25)
            ([Sum.inr (false, s45Deg2 2059 1917 2298 560),
              Sum.inl ([(0, 0x2b105eb0422012b05510661000d079407b4007b062e03900393085309d50860), (0,
                0xfc096f07be012c00d4018f011d0055012a031706f702b20859018e067a0185), (0,
                0x223069200a706f8089407e9077809af08c6061b04c20608077b00e702240387), (1,
                0xd20844054806a207c2032609d10900), (4, 222)], (1258, 1303, 171, 177))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
        · rw [← hmod_eq]
          exact hComb.2.2.2.2.2.2.1 2521 2017 6654008904628276556164800 59 59 1 53 0 29 ((2001,
              824, 270, 1847)) h2 valid toJ hM
            (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
            (by
                rw [hv0]; decide)
                    (by
                        rw [hv1]; decide)
                            (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0] (s45Deg1 7 275)
            ([Sum.inr (false, s45Deg2 937 1398 620 1189),
              Sum.inl ([(0, 0x95f004703c90954018c0984044606da059203f30441088e052e060500c204e1), (0,
                0x81a05b6034308040023063703a304c80474076c0009084e084302780499094c), (0,
                0x6e204f705ba093b0798028d045d055904b408ab00bf039001bd0812092703ba), (1,
                0x1cd0920055c03ae00d20256066a0832), (4, 1515)], (2173, 44, 1810, 1840))])
                  (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
      exact ⟨hl_0, hl_1⟩
  have hsub_1 := hblk_1.1
  have hsub_2 := hblk_1.2
  exact ⟨hsub_0, hsub_1, hsub_2⟩

end SingmastersConjecture
