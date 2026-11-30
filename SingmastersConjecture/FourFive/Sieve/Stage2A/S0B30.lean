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
# Mordell–Weil Sieve Stage 2A S0B30 (Pillar 6)

Proves `sieve45_stage2a_s0_b30` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 2A scalar-cascade certificate (`S0B30`). -/
theorem sieve45_stage2a_s0_b30 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m v u : Fin 4 → ℤ) (hmu : ∀ i : Fin 4, m i - v i = (12600 : ℤ) *
      u i) (hgp : Sieve45ValidAtGoodPrimes m) :
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)), [0, 3,
      5])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 + (6 : ℤ) * u 1 +
      (8 : ℤ) * u 2 + (3 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) ∧
    (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)), [0, 5, 6,
      11])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((4 : ℤ) * u 0 + (1 : ℤ) * u 1 +
      (10 : ℤ) * u 2 + (2 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) :=
  by
  have hsub_0 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (2 : ℤ), (2 : ℤ)),
      [0, 3, 5])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((1 : ℤ) * u 0 +
      (6 : ℤ) * u 1 + (8 : ℤ) * u 2 + (3 : ℤ) * u 3) % (13 : ℤ)).toNat) = true) := by
    as_aux_lemma =>
      have hp : Sieve45GoodPrime 97 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
      have h5 : (5 : ZMod 97) ≠ 0 := by decide
      have h2 : (2 : ZMod 97) ≠ 0 := by decide
      have : Fact (Nat.Prime 97) := ⟨hp.1⟩
      have : Fact ((5 : ZMod 97) ≠ 0) := ⟨h5⟩
      rcases hArith 97 hp h2 with ⟨valid, toJ, hM⟩
      have hpt_ex := hgp 97 hp h2
      rcases hComb.2.2.2.2.2.1 97 12600 611 1 110 307 575 0 ((55, 37, 68, 18))
        h2 valid toJ hM
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by rfl) with
        ⟨hvg, hord, hb0, hb1, hb2, hb3⟩
      have hmod_eq : ((((1 : ℕ) : ℤ) * u 0 + ((110 : ℕ) : ℤ) * u 1 + ((307 : ℕ) : ℤ) * u 2 +
          ((575 : ℕ) : ℤ) * u 3) % (13 : ℤ)) =
          (((1 : ℤ) * u 0 + (6 : ℤ) * u 1 + (8 : ℤ) * u 2 + (3 : ℤ) * u 3) % (13 : ℤ)) := by
        rw [show (((1 : ℕ) : ℤ) * u 0 + ((110 : ℕ) : ℤ) * u 1 + ((307 : ℕ) : ℤ) * u 2 +
            ((575 : ℕ) : ℤ) * u 3) =
          ((1 : ℤ) * u 0 + (6 : ℤ) * u 1 + (8 : ℤ) * u 2 + (3 : ℤ) * u 3) +
            (13 : ℤ) * ((0 : ℤ) * u 0 + (8 : ℤ) * u 1 + (23 : ℤ) * u 2 + (44 : ℤ) * u 3) from by
            push_cast; ring, Int.add_mul_emod_self_left]
      have hmu' : m - v = ((12600 : ℕ) : ℤ) • u := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; exact hmu i
      intro a hva
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hva
      rcases hva with ⟨⟨hv0, hv1, hv2, hv3⟩, rfl⟩
      rw [← hmod_eq]
      exact hComb.2.2.2.2.2.2.1 97 39 12600 13 611 1 110 307 575 ((55, 37, 68, 18)) h2 valid toJ hM
        (by rfl) (by decide) (by decide) (by decide) hvg hord hb0 hb1 hb2 hb3 m v u hmu'
        (by
            rw [hv0]; decide)
                (by
                    rw [hv1]; decide)
                        (by rw [hv2]; decide) (by rw [hv3]; decide) hpt_ex [0, 3, 5] (s45Deg1 3 25)
        ([Sum.inr (false, s45Deg2 75 71 54 73),
            Sum.inl ([(3, 0x5c0038), (4, 42)], (91, 85, 90, 15)),
            Sum.inr (true, s45Deg1 95 92),
            Sum.inr (false, s45Deg2 53 90 14 40),
            Sum.inl ([(0, 0x2d0018002e00220002004f00430018004b00250010004e0016005500050010), (0,
              0x1700470028004c002a00230022006000570026005200470055004400460059), (1,
              0x40043000c001a005400280040002c), (2, 0x1001a00470045)], (73, 72, 5, 0)),
            Sum.inr (false, s45Deg2 81 80 17 12),
            Sum.inr (false, s45Deg2 79 56 4 87),
            Sum.inl ([(1, 0x270055002b004400520021000b000a), (3, 0x190042)], (66, 44, 46, 81)),
            Sum.inr (false, s45Deg2 58 59 55 52),
            Sum.inr (false, s45Deg2 13 34 48 54),
            Sum.inl ([(3, 0x3d002a), (4, 13)], (1, 78, 62, 1)),
            Sum.inr (true, s45Deg1 96 5),
            Sum.inr (false, s45Deg2 4 62 0 78),
            Sum.inl ([(0, 0x5f0044005d0047001c002f003c00430054000a004c0008003e003200540020), (0,
              0x4b00470036001a0029005c004b003a0027002b005500570034004200550005), (1,
              0x45004b003e002000070019000a0055), (2, 0x4b0026003b0059)], (74, 47, 26, 57)),
            Sum.inr (false, s45Deg2 82 63 36 77),
            Sum.inr (false, s45Deg2 36 71 17 7),
            Sum.inl ([(4, 79)], (81, 80, 59, 54)),
            Sum.inr (false, s45Deg2 73 72 70 65),
            Sum.inr (false, s45Deg2 69 75 95 78),
            Sum.inr (false, s45Deg2 77 51 51 16),
            Sum.inr (false, s45Deg2 30 84 87 66),
            Sum.inl ([(4, 43)], (35, 92, 90, 6)),
            Sum.inr (false, s45Deg1 14 51),
            Sum.inr (false, s45Deg2 35 82 51 78),
            Sum.inl ([(0, 0x370036003f001b000b00340019003700470003000a00260031004400180007), (0,
              0x2b001b004a006000430022005e005c0042002c002700510005005d0059003c), (0,
              0x10060001f002100100049001800350028001b005200420025002e004f003c), (1,
              0xd00150014003400590042005f0053)], (82, 63, 86, 80)),
            Sum.inr (false, s45Deg2 74 47 85 78),
            Sum.inr (false, s45Deg2 77 42 85 62),
            Sum.inl ([(3, 0x5f0027), (4, 30)], (77, 51, 8, 48)),
            Sum.inr (false, s45Deg2 69 75 66 68),
            Sum.inr (false, s45Deg2 87 22 72 8),
            Sum.inl ([(0, 0xc005a002c001a002f001c0013004500310026000d00600039004000180009), (0,
              0x4002b002500170045002f00230034003f0007002c0053000200480058005c), (0,
              0x25001e0055005b003c001500470044003b001e001d004b00140045004f0053), (0,
              0x3002a00250018005c0057002100600011000d005d00140039005200280049), (0,
              0x14002400110030003e001000370059005f001f0021005f00020027005c005a), (0,
              0x4200550010000700550041005b004300530020004f001e0016003000040003), (0,
              0x6000510032003e001a0058002d003d0031004a001f000a002800100058000f), (0,
              0x490001001e0037001400220044003c002a0040005600200044002200240007), (0,
              0x2c0046004f0021000e003600550032003d0028004800080041003a00310039), (1,
              0x19002a0034002000010010003d0018), (2, 0x1b00590013000e)], (77, 69, 28, 7)),
            Sum.inr (false, s45Deg2 85 12 55 45),
            Sum.inr (false, s45Deg2 10 32 45 16),
            Sum.inl ([(0, 0x2c00500010004b0059000e0018004d00050001004e002f0001002800150047), (0,
              0x2f001b004a000900500023000e0054000200280035004a005f004800350045), (1,
              0x1b005f0011005f0015003d0031005d), (3, 0x2e0038)], (30, 72, 95, 19)),
            Sum.inr (false, s45Deg1 92 36),
            Sum.inr (false, s45Deg2 76 95 6 94),
            Sum.inl ([(0, 0x540058004e0005000f00240056004e003d003c00530031005100500017002e), (2,
              0x40004b00600014)], (85, 12, 10, 14)),
            Sum.inr (false, s45Deg2 77 69 52 30),
            Sum.inr (false, s45Deg2 79 45 32 26),
            Sum.inl ([(0, 0x3d002d005b005d001800010004004d00110044005100100023005500320013), (0,
              0xd001700020010001900080017003e00240015004100220042002b00570038), (0,
              0x21003700400004001b0056005a003e00180004000400590019004c0008002d), (0,
              0x4d00320029005c000c00200004003d002100060049000c004b0060004a0055), (0,
              0x200040003f000b0026000d003c00330006002f0018002a002f005f00560042), (0,
              0x2f00370005004a0035003b002a003a00230002002f00190060004d0019005f), (0,
              0x4f003d002d002d00350034003b005400270057000e0044003f000300500010), (0,
              0x5d003d001c004a0006005c0056005e000c001a003c00550011005d00540041), (0,
              0x510004005c00180001000f00580009004d002a00360056005b000b0050002a), (0,
              0x4e000b0014005a005c0025000e004a004e005300330047005d000a00170030), (0,
              0xd0022002a00340033003600500058004e003b002300250047001e000f0035), (0,
              0xc005200560025005f00320004000c001b00010040001e0009005d003e001f), (2,
              0x6000400570019), (4, 26)], (58, 59, 16, 16)),
            Sum.inr (false, s45Deg2 66 44 85 20),
            Sum.inr (false, s45Deg2 40 19 85 79),
            Sum.inl ([(4, 39)], (64, 95, 39, 79))]) (by rfl) (by rw [hv0, hv1, hv2, hv3]; rfl)
  have hsub_1 : (∀ a : List ℕ, ((v 0, v 1, v 2, v 3), a) ∈ ([(((1 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)),
      [0, 5, 6, 11])] : List ((ℤ × ℤ × ℤ × ℤ) × List ℕ)) → a.any (Nat.beq (((4 : ℤ) * u 0 +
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
                                (by rw [hv3]; decide) hpt_ex [0, 5, 6, 11] (s45Deg1 81 5)
        ([Sum.inr (false, s45Deg2 0 27 21 48),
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
              0x4900200049001d00260037003b0036001f00200049001000230014002e000d), (2,
              0x3d0049004b002c), (3, 0x2b000c), (4, 50)], (22, 48, 28, 13)),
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
              0x2001400360030004c0003000b003d), (4, 50)], (43, 5, 24, 36))]) (by rfl)
              (by rw [hv0, hv1, hv2, hv3]; rfl)
  exact ⟨hsub_0, hsub_1⟩

end SingmastersConjecture
