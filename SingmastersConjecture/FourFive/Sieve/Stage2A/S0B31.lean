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
# Mordell–Weil Sieve Stage 2A S0B31 (Pillar 6)

Proves `sieve45_stage2a_s0_b31` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S0B31`). -/
theorem sieve45_stage2a_s0_b31 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (12600 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((-1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0, 2, 4,
      8, 12])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((4 : ℤ) * u 0 +
      (1 : ℤ) * u 1 + (10 : ℤ) * u 2 + (2 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0, 2, 6,
      10, 11])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((4 : ℤ) * u 0 +
      (1 : ℤ) * u 1 + (10 : ℤ) * u 2 + (2 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) :=
  by
  have hsub_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((-1 : ℤ), (0 : ℤ), (0 : ℤ),
      (0 : ℤ)), [0, 2, 4, 8, 12])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) →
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
                                (by rw [hv3]; decide) hpt_ex [0, 2, 4, 8, 12] (s45Deg1 81 78)
        ([Sum.inr (false, s45Deg2 43 5 59 47),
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
            Sum.inl ([(2, 0x30002a0023004d), (3, 0x310051)], (19, 1, 64, 22)),
            Sum.inr (true, s45Deg1 3 25),
            Sum.inr (false, s45Deg2 4 27 68 12),
            Sum.inl ([(0, 0x1b0013004b0008001f003f005100350043000b00100033001a003d004a004a), (4,
              74)], (66, 60, 35, 71)),
            Sum.inr (false, s45Deg2 0 58 20 63),
            Sum.inr (false, s45Deg2 49 81 6 48),
            Sum.inl ([(0, 0x4f00400028000f0052000d003e003b00510038000800150011001f000e0014), (0,
              0x25003c000f0019002b0052001b0011001c00360041005100220032003a002e), (1,
              0x4d000100490028002e000e001f0051), (3, 0x2f004f)], (0, 27, 62, 35))])
                (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hsub_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)),
      [0, 2, 6, 10, 11])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((4 : ℤ) * u 0 +
      (1 : ℤ) * u 1 + (10 : ℤ) * u 2 + (2 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) := by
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
                                (by rw [hv3]; decide) hpt_ex [0, 2, 6, 10, 11] (s45Deg1 3 25)
        ([Sum.inr (false, s45Deg2 4 27 68 12),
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
            Sum.inl ([(2, 0x30002a0023004d), (3, 0x310051)], (19, 1, 64, 22))])
              (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  exact ⟨hsub_0, hsub_1⟩

end SingmastersConjecture
