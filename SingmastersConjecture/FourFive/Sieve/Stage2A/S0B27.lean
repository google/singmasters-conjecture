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
# Mordell–Weil Sieve Stage 2A S0B27 (Pillar 6)

Proves `sieve45_stage2a_s0_b27` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S0B27`). -/
theorem sieve45_stage2a_s0_b27 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (12600 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((7561 : ℤ), (7560 : ℤ), (10080 : ℤ), (0 : ℤ)),
      [0, 2, 7, 8])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((4 : ℤ) * u 0 +
      (1 : ℤ) * u 1 + (10 : ℤ) * u 2 + (2 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((6301 : ℤ), (6300 : ℤ), (2 : ℤ), (6302 : ℤ)),
      [0, 1, 3, 5, 9])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((4 : ℤ) * u 0 +
      (1 : ℤ) * u 1 + (10 : ℤ) * u 2 + (2 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) :=
  by
  have hsub_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((7561 : ℤ), (7560 : ℤ), (10080 : ℤ),
      (0 : ℤ)), [0, 2, 7, 8])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((4 : ℤ) * u 0 + (1 : ℤ) * u 1 + (10 : ℤ) * u 2 +
      (2 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 83 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 83) ≠ 0 := by decide
      have h2 : (2 : ZMod 83) ≠ 0 := by decide
      have : Fact (Nat.Prime 83) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 83) ≠ 0) := ⟨h5⟩
      rcases hArith 83 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 83 hp h2
      rcases hComb.2.2.2.2.2.1 83 12600 377 290 1 88 80 1 ((76, 23, 27, 15))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((290 : ℕ) : ℤ) * u 0 + ((1 : ℕ) : ℤ) * u 1 + ((88 : ℕ) : ℤ) * u 2 +
          ((80 : ℕ) : ℤ) * u 3) % (13 : ℤ)) =
          (((4 : ℤ) * u 0 + (1 : ℤ) * u 1 + (10 : ℤ) * u 2 + (2 : ℤ) * u 3) % (13 : ℤ)) := by
        rw [show (((290 : ℕ) : ℤ) * u 0 + ((1 : ℕ) : ℤ) * u 1 + ((88 : ℕ) : ℤ) * u 2 +
            ((80 : ℕ) : ℤ) * u 3) =
          ((4 : ℤ) * u 0 + (1 : ℤ) * u 1 + (10 : ℤ) * u 2 + (2 : ℤ) * u 3) +
            (13 : ℤ) * ((22 : ℤ) * u 0 + (0 : ℤ) * u 1 + (6 : ℤ) * u 2 + (6 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((12600 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 83 50 12600 13 377 290 1 88 80 ((76, 23, 27, 15)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by
                            rw [hv2]; decide)
                                (by rw [hv3]; decide) hpt_ex [0, 2, 7, 8] (s45Deg2 63 30 33 66)
        ([Sum.inl ([(2, 0xc003d0049004b), (3, 0x32002b)], (22, 48, 28, 13)),
            Sum.inr (true, s45Deg1 12 76),
            Sum.inr (true, s45Deg1 78 46),
            Sum.inr (false, s45Deg2 46 58 67 69),
            Sum.inl ([(0, 0x230008002f001f00330031000f001b0013004d002e00170026004100060012), (0,
              0x45001b00490047002e00140007003d0026004d003f00340035000400240036), (0,
              0x47004b004b0017000a002f003b00180033003400220035003900030015003f), (0,
              0x28000c000e0009004600300049002200120032001700040039003c002b0031), (3, 0x140050)],
              (63, 70, 5, 69)),
            Sum.inr (false, s45Deg1 44 14),
            Sum.inr (false, s45Deg2 16 8 42 23),
            Sum.inl ([(1, 0x30004a0052000d000c0037002c0030), (3, 0x52001b)], (36, 72, 58, 78)),
            Sum.inr (false, s45Deg2 19 43 17 52),
            Sum.inr (false, s45Deg2 22 29 28 22),
            Sum.inl ([(1, 0x4e0047000400200003004d0015004c), (2, 0x14002600220034), (3, 0x300051),
              (4, 37)], (57, 2, 40, 11)),
            Sum.inr (false, s45Deg2 74 13 32 40),
            Sum.inr (false, s45Deg2 36 40 2 22),
            Sum.inl ([(0, 0x1d0005003700450008000c0049002800070010003b0052004300500041004b), (1,
              0x2001400360030004c0003000b003d), (4, 50)], (43, 5, 24, 36)),
            Sum.inr (true, s45Deg1 81 5),
            Sum.inr (false, s45Deg2 0 27 21 48),
            Sum.inl ([(0, 0x2b0034001f004c0020001a0007004500480039002600470001000100050027), (0,
              0x22002b0006000c003f00060042003900490008001900280014001c00510033), (1,
              0x3f004e00310043000f004600170052), (3, 0x2b0043), (4, 70)], (0, 58, 63, 20)),
            Sum.inr (false, s45Deg2 66 60 48 12),
            Sum.inr (false, s45Deg2 24 11 61 25),
            Sum.inl ([(0, 0x2200200009001b00090046004400230008001f000c0045000f0011004a0017)], (4,
              27, 15, 71)),
            Sum.inr (true, s45Deg1 3 58),
            Sum.inr (false, s45Deg2 19 1 19 61),
            Sum.inl ([(2, 0x12002500400029), (3, 0x40000e), (4, 54)], (48, 49, 6, 67)),
            Sum.inr (false, s45Deg2 31 65 70 80),
            Sum.inr (false, s45Deg2 29 47 53 45),
            Sum.inl ([(2, 0x27000a00350011), (4, 46)], (50, 16, 16, 28)),
            Sum.inr (false, s45Deg1 63 13),
            Sum.inr (false, s45Deg2 27 55 45 43),
            Sum.inl ([(0, 0x35000400020047001c002c001f00030007002b004e002600340031001c000c), (0,
              0x3c004e000e002200190011002f00250009000e001d00250008003b00440049), (0,
              0x49002500190004001000270044003d00130024002600280012003400140045), (0,
              0x3001f0014000f0008000e00280032004d0026004c002500110013004c0041), (1,
              0x47003a0038001000270050000d001d), (3, 0x3c002e), (4, 40)], (57, 2, 50, 57)),
            Sum.inr (false, s45Deg2 74 13 68 54),
            Sum.inr (false, s45Deg2 60 66 28 9),
            Sum.inl ([(2, 0x180047003a003c), (4, 66)], (66, 56, 12, 14)),
            Sum.inr (false, s45Deg2 49 15 52 47),
            Sum.inr (false, s45Deg2 37 57 65 2),
            Sum.inl ([(0, 0x1700410018002e001e002d004a00380038000b0021001c002800230037002a), (0,
              0x5000480028002100420031003a00420013001b004b001e003e0051004a0005), (0,
              0x270003001e0033000b0001005100120023000200500007004f002c00070046), (0,
              0x34004b00150037002b000b003e0022000800010015001b0002004e002d0034), (0,
              0x4900200049001d00260037003b0036001f00200049001000230014002e000d)], (62, 26, 32,
              68))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hsub_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((6301 : ℤ), (6300 : ℤ), (2 : ℤ),
      (6302 : ℤ)), [0, 1, 3, 5, 9])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
      a.any (Nat.beq (((4 : ℤ) * u 0 + (1 : ℤ) * u 1 + (10 : ℤ) * u 2 +
      (2 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 83 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 83) ≠ 0 := by decide
      have h2 : (2 : ZMod 83) ≠ 0 := by decide
      have : Fact (Nat.Prime 83) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 83) ≠ 0) := ⟨h5⟩
      rcases hArith 83 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 83 hp h2
      rcases hComb.2.2.2.2.2.1 83 12600 377 290 1 88 80 1 ((76, 23, 27, 15))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((290 : ℕ) : ℤ) * u 0 + ((1 : ℕ) : ℤ) * u 1 + ((88 : ℕ) : ℤ) * u 2 +
          ((80 : ℕ) : ℤ) * u 3) % (13 : ℤ)) =
          (((4 : ℤ) * u 0 + (1 : ℤ) * u 1 + (10 : ℤ) * u 2 + (2 : ℤ) * u 3) % (13 : ℤ)) := by
        rw [show (((290 : ℕ) : ℤ) * u 0 + ((1 : ℕ) : ℤ) * u 1 + ((88 : ℕ) : ℤ) * u 2 +
            ((80 : ℕ) : ℤ) * u 3) =
          ((4 : ℤ) * u 0 + (1 : ℤ) * u 1 + (10 : ℤ) * u 2 + (2 : ℤ) * u 3) +
            (13 : ℤ) * ((22 : ℤ) * u 0 + (0 : ℤ) * u 1 + (6 : ℤ) * u 2 + (6 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((12600 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 83 50 12600 13 377 290 1 88 80 ((76, 23, 27, 15)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by
                            rw [hv2]; decide)
                                (by rw [hv3]; decide) hpt_ex [0, 1, 3, 5, 9] (s45Deg2 34 56 17 32)
        ([Sum.inl ([(3, 0x310051)], (19, 1, 64, 22)),
            Sum.inr (true, s45Deg1 3 25),
            Sum.inr (false, s45Deg2 4 27 68 12),
            Sum.inl ([(0, 0x1b0013004b0008001f003f005100350043000b00100033001a003d004a004a), (4,
              74)], (66, 60, 35, 71)),
            Sum.inr (false, s45Deg2 0 58 20 63),
            Sum.inr (false, s45Deg2 49 81 6 48),
            Sum.inl ([(0, 0x4f00400028000f0052000d003e003b00510038000800150011001f000e0014), (0,
              0x25003c000f0019002b0052001b0011001c00360041005100220032003a002e), (1,
              0x4d000100490028002e000e001f0051), (3, 0x2f004f)], (0, 27, 62, 35)),
            Sum.inr (true, s45Deg1 81 78),
            Sum.inr (false, s45Deg2 43 5 59 47),
            Sum.inl ([(0, 0xf004d000f004d00080022001d001e003d00450036004b00470038003e003a), (1,
              0x3b0006004c003800070045000a004b), (3, 0xd0015)], (74, 13, 51, 43)),
            Sum.inr (false, s45Deg2 57 2 43 72),
            Sum.inr (false, s45Deg2 75 70 28 13),
            Sum.inl ([(1, 0x4f001e0050000d000c001800410004), (2, 0x1e001d00270015), (3, 0x13004d),
              (4, 8)], (19, 43, 66, 31)),
            Sum.inr (false, s45Deg2 36 72 25 5),
            Sum.inr (false, s45Deg2 17 51 31 72),
            Sum.inl ([(1, 0x3d002a00250005003900370004000c), (4, 59)], (16, 8, 41, 60)),
            Sum.inr (true, s45Deg1 44 69),
            Sum.inr (false, s45Deg2 63 70 78 14),
            Sum.inl ([(0, 0xd000d002500300023002d00130034003b0044002600380003002600370032), (0,
              0x90023003c00270048000b002a000700140019002c002c000b000d00040032), (0,
              0x41003c000d002900330030002100090005005200270037000c004400260028), (0,
              0x1e001b00240018003b002a000a000d001a0011004b0023002a003700220026), (3, 0x52004a)],
              (46, 58, 16, 14)),
            Sum.inr (false, s45Deg1 78 37),
            Sum.inr (true, s45Deg1 12 7),
            Sum.inr (false, s45Deg2 22 48 55 70),
            Sum.inl ([(0, 0x290016000c0052000700240027003e002b0010004d0002001b0044002b0052), (0,
              0x4700490006004400080016001700110049002d00080042004a000c0036003c), (0,
              0x35003400040015000a0004003000440020003200200009000f000c003f001e), (0,
              0xe0039004f002900380017003d0023002e0019004e003f00230028002d003e), (0,
              0xf000d00220048003100480050004100100012000e004e0032004d00510011), (1,
              0xd00490049002f001a00300003003b)], (49, 15, 31, 36)),
            Sum.inr (false, s45Deg2 66 56 71 69),
            Sum.inr (false, s45Deg2 16 7 55 72),
            Sum.inl ([(2, 0x130037000d003c), (4, 69)], (74, 13, 15, 29)),
            Sum.inr (false, s45Deg2 57 2 33 26),
            Sum.inr (false, s45Deg2 30 29 65 60),
            Sum.inl ([(0, 0x16000f0022004c002800240045004900200036002900480012000200430042), (0,
              0x3600240003004600300047002c000d003600250009005000090029002a0007), (0,
              0xb004e0022003a0031003c0009003700470039004d0017002c000e000c0041), (0,
              0x31001900370013001b00360037003d00070022001900440047002800070034), (1,
              0xa0005000a0041000e00030040001e), (3, 0x24001f)], (27, 55, 38, 40)),
            Sum.inr (true, s45Deg1 63 70),
            Sum.inr (false, s45Deg2 50 16 67 55),
            Sum.inl ([(2, 0x180030000f004a), (3, 0x3b0010)], (31, 65, 13, 3)),
            Sum.inr (false, s45Deg2 48 49 77 16),
            Sum.inr (false, s45Deg2 30 20 79 8),
            Sum.inl ([(3, 0x23004d), (4, 42)], (25, 25, 29, 72))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  exact ⟨hsub_0, hsub_1⟩

end SingmastersConjecture
