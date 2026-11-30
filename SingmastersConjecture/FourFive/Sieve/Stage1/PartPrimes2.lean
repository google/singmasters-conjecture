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
public import SingmastersConjecture.FourFive.Sieve.Stage1.P2_67
public import SingmastersConjecture.FourFive.Sieve.Stage1.P2_131
public import SingmastersConjecture.FourFive.Sieve.Stage1.P2_263C00_0
public import SingmastersConjecture.FourFive.Sieve.Stage1.P2_263C00_1
public import SingmastersConjecture.FourFive.Sieve.Stage1.P2_263C01_0
public import SingmastersConjecture.FourFive.Sieve.Stage1.P2_263C01_1
public import SingmastersConjecture.FourFive.Sieve.Stage1.P2_263C10_0
public import SingmastersConjecture.FourFive.Sieve.Stage1.P2_263C10_1
public import SingmastersConjecture.FourFive.Sieve.Stage1.P2_263C11_0
public import SingmastersConjecture.FourFive.Sieve.Stage1.P2_263C11_1
public import SingmastersConjecture.FourFive.Sieve.Stage1.P2_599_0
public import SingmastersConjecture.FourFive.Sieve.Stage1.P2_599_1
public import SingmastersConjecture.FourFive.Sieve.Stage1.P2_599_2
public import SingmastersConjecture.FourFive.Sieve.Stage1.P2_1747_0
public import SingmastersConjecture.FourFive.Sieve.Stage1.P2_1747_1
public import SingmastersConjecture.FourFive.Sieve.Stage1.P2_1747_2
public import SingmastersConjecture.FourFive.Sieve.Stage1.P2_1747_3
public import SingmastersConjecture.FourFive.Sieve.Stage1.P2_1747_4
public import SingmastersConjecture.FourFive.Sieve.Stage1.P2_1747_5
public import SingmastersConjecture.FourFive.Sieve.Stage1.P2_1747_6
public import SingmastersConjecture.FourFive.Sieve.Stage1.P2_1747_7
public import SingmastersConjecture.FourFive.Sieve.Stage1.P2_1867_0
public import SingmastersConjecture.FourFive.Sieve.Stage1.P2_1867_1
public import SingmastersConjecture.FourFive.Sieve.Stage1.P2_1867_2
public import SingmastersConjecture.FourFive.Sieve.Stage1.P2_1867_3
public import SingmastersConjecture.FourFive.Sieve.Stage1.P2_1867_4
public import SingmastersConjecture.FourFive.Sieve.Stage1.P2_1867_5
public import SingmastersConjecture.FourFive.Sieve.Stage1.P2_1867_6
public import SingmastersConjecture.FourFive.Sieve.Stage1.P2_1867_7

/-!
# Mordell–Weil Sieve Stage 1 PartPrimes2 (Pillar 6)

Proves `sieve45_stage1_part_primes_2` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option linter.style.longLine false in
set_option maxHeartbeats 4000000 in
-- Ported certificate proof from LEMMA graph requires >200k heartbeats
/-- Stage 1 bootstrap certificate (`PartPrimes2`). -/
theorem sieve45_stage1_part_primes_2 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    (Nat.testBit 0x740a4080241855c ((((57 : ℤ) * m 0 + (15 : ℤ) * m 1 + (56 : ℤ) * m 2 +
      (58 : ℤ) * m 3) % (60 : ℤ)).toNat) = true) ∧ ((Nat.testBit 0x87aec7968a5f ((((m 1 +
      m 2) % (2 : ℤ)) * (24 : ℤ) + (((18 : ℤ) * m 0 + (7 : ℤ) * m 1 + (23 : ℤ) * m 2 +
      m 3) % (24 : ℤ))).toNat) =
      true) ∧ ((Nat.testBit
      0x20000040020000000004000400000080001210000480010000000040004000000000800400800000000010000000808000800803020000000000000000000000820000000000000000000800808000020002000000000040008000020000088000c001000000800000100000480020080c10000002200000000600002000008000020004201000000080008000000028000000400010800011000005100a00100000002000080000000000020000001008 ((((((m 1) % (2 : ℤ)) * (2 : ℤ) + ((m 0 + m 3) % (2 : ℤ))) * (360 : ℤ) + (((299 : ℤ) * m 0 + (79 : ℤ) * m 1 + (41 : ℤ) * m 2 + (358 : ℤ) * m 3) % (360 : ℤ)))).toNat) = true) ∧ ((Nat.testBit 0x317e8f0047994e883ae0ed2568e174a89063d572e5b6c40c43fc6a07295069 ((((147 : ℤ) * m 0 + (44 : ℤ) * m 1 + (226 : ℤ) * m 2 + (14 : ℤ) * m 3) % (252 : ℤ)).toNat) = true) ∧ ((Nat.testBit 0xd7f35ffed2ffdeafffebb35f9eeeb6fefa765ddefffec377fddfd4f436fbb3bf2377d1a5daeef1efb9fdfc5f77 ((((84 : ℤ) * m 0 + (61 : ℤ) * m 1 + (193 : ℤ) * m 2 + m 3) % (360 : ℤ)).toNat) = true) ∧ (Nat.testBit 0xfffffe9f75f97f7fff6dfcfd7df5fbdffee2dfff9d7f77ffedffb57ffdef1dfbfffbff ((((166 : ℤ) * m 0 + m 1 + (152 : ℤ) * m 2 + (272 : ℤ) * m 3) % (280 : ℤ)).toNat) = true))))) :=
  by
  have hp_67 : Nat.testBit 0x740a4080241855c ((((57 : ℤ) * m 0 + (15 : ℤ) * m 1 + (56 : ℤ) * m 2 +
      (58 : ℤ) * m 3) % (60 : ℤ)).toNat) = true := sieve45_stage1_p2_67 hArith hComb m hgp
  have hp_131 : Nat.testBit 0x87aec7968a5f ((((m 1 + m 2) % (2 : ℤ)) * (24 : ℤ) +
      (((18 : ℤ) * m 0 + (7 : ℤ) * m 1 + (23 : ℤ) * m 2 + m 3) % (24 : ℤ))).toNat) = true :=
      sieve45_stage1_p2_131 hArith hComb m hgp
  have hp_263 : Nat.testBit
      0x20000040020000000004000400000080001210000480010000000040004000000000800400800000000010000000808000800803020000000000000000000000820000000000000000000800808000020002000000000040008000020000088000c001000000800000100000480020080c10000002200000000600002000008000020004201000000080008000000028000000400010800011000005100a00100000002000080000000000020000001008 ((((((m 1) % (2 : ℤ)) * (2 : ℤ) + ((m 0 + m 3) % (2 : ℤ))) * (360 : ℤ) + (((299 : ℤ) * m 0 + (79 : ℤ) * m 1 + (41 : ℤ) * m 2 + (358 : ℤ) * m 3) % (360 : ℤ)))).toNat) = true := by
    have hp : Sieve45GoodPrime 263 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
    have h5 : (5 : ZMod 263) ≠ 0 := by decide
    have h2 : (2 : ZMod 263) ≠ 0 := by decide
    have : Fact (Nat.Prime 263) := ⟨hp.1⟩
    have : Fact ((5 : ZMod 263) ≠ 0) := ⟨h5⟩
    rcases hgp 263 hp h2 with ⟨x, y, W, hy, hs, hpt, hW⟩
    have h0_cases : (m 1) % (2 : ℤ) = (0 : ℤ) ∨ (m 1) % (2 : ℤ) = (1 : ℤ) := by omega
    have h1_cases : (m 0 + m 3) % (2 : ℤ) = (0 : ℤ) ∨ (m 0 + m 3) % (2 : ℤ) = (1 : ℤ) := by omega
    rcases h0_cases with hfix0 | hfix0 <;> rcases h1_cases with hfix1 | hfix1
    · by_cases hlt_0 : x.val < 132
      · exact sieve45_stage1_p2_263_c00_0 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.zero_le _)
          hlt_0 hfix0 hfix1
      · exact sieve45_stage1_p2_263_c00_1 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.le_of_not_lt
          hlt_0) x.val_lt hfix0 hfix1
    · by_cases hlt_0 : x.val < 132
      · exact sieve45_stage1_p2_263_c01_0 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.zero_le _)
          hlt_0 hfix0 hfix1
      · exact sieve45_stage1_p2_263_c01_1 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.le_of_not_lt
          hlt_0) x.val_lt hfix0 hfix1
    · by_cases hlt_0 : x.val < 132
      · exact sieve45_stage1_p2_263_c10_0 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.zero_le _)
          hlt_0 hfix0 hfix1
      · exact sieve45_stage1_p2_263_c10_1 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.le_of_not_lt
          hlt_0) x.val_lt hfix0 hfix1
    · by_cases hlt_0 : x.val < 132
      · exact sieve45_stage1_p2_263_c11_0 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.zero_le _)
          hlt_0 hfix0 hfix1
      · exact sieve45_stage1_p2_263_c11_1 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.le_of_not_lt
          hlt_0) x.val_lt hfix0 hfix1
  have hp_599 : Nat.testBit 0x317e8f0047994e883ae0ed2568e174a89063d572e5b6c40c43fc6a07295069 ((((147
      : ℤ) * m 0 + (44 : ℤ) * m 1 + (226 : ℤ) * m 2 + (14 : ℤ) * m 3) % (252 : ℤ)).toNat) = true :=
      by
    have hp : Sieve45GoodPrime 599 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
    have h5 : (5 : ZMod 599) ≠ 0 := by decide
    have h2 : (2 : ZMod 599) ≠ 0 := by decide
    have : Fact (Nat.Prime 599) := ⟨hp.1⟩
    have : Fact ((5 : ZMod 599) ≠ 0) := ⟨h5⟩
    rcases hgp 599 hp h2 with ⟨x, y, W, hy, hs, hpt, hW⟩
    by_cases hlt_0 : x.val < 200
    · exact sieve45_stage1_p2_599_0 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.zero_le _) hlt_0
    by_cases hlt_1 : x.val < 400
    · exact sieve45_stage1_p2_599_1 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.le_of_not_lt hlt_0)
        hlt_1
    exact sieve45_stage1_p2_599_2 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.le_of_not_lt hlt_1)
        x.val_lt
  have hp_1747 : Nat.testBit
      0xd7f35ffed2ffdeafffebb35f9eeeb6fefa765ddefffec377fddfd4f436fbb3bf2377d1a5daeef1efb9fdfc5f77
      ((((84 : ℤ) * m 0 + (61 : ℤ) * m 1 + (193 : ℤ) * m 2 + m 3) % (360 : ℤ)).toNat) = true := by
    have hp : Sieve45GoodPrime 1747 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
    have h5 : (5 : ZMod 1747) ≠ 0 := by decide
    have h2 : (2 : ZMod 1747) ≠ 0 := by decide
    have : Fact (Nat.Prime 1747) := ⟨hp.1⟩
    have : Fact ((5 : ZMod 1747) ≠ 0) := ⟨h5⟩
    rcases hgp 1747 hp h2 with ⟨x, y, W, hy, hs, hpt, hW⟩
    by_cases hlt_0 : x.val < 219
    · exact sieve45_stage1_p2_1747_0 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.zero_le _) hlt_0
    by_cases hlt_1 : x.val < 438
    · exact sieve45_stage1_p2_1747_1 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.le_of_not_lt
        hlt_0) hlt_1
    by_cases hlt_2 : x.val < 657
    · exact sieve45_stage1_p2_1747_2 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.le_of_not_lt
        hlt_1) hlt_2
    by_cases hlt_3 : x.val < 876
    · exact sieve45_stage1_p2_1747_3 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.le_of_not_lt
        hlt_2) hlt_3
    by_cases hlt_4 : x.val < 1095
    · exact sieve45_stage1_p2_1747_4 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.le_of_not_lt
        hlt_3) hlt_4
    by_cases hlt_5 : x.val < 1314
    · exact sieve45_stage1_p2_1747_5 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.le_of_not_lt
        hlt_4) hlt_5
    by_cases hlt_6 : x.val < 1533
    · exact sieve45_stage1_p2_1747_6 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.le_of_not_lt
        hlt_5) hlt_6
    exact sieve45_stage1_p2_1747_7 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.le_of_not_lt hlt_6)
        x.val_lt
  have hp_1867 : Nat.testBit
      0xfffffe9f75f97f7fff6dfcfd7df5fbdffee2dfff9d7f77ffedffb57ffdef1dfbfffbff ((((166 : ℤ) * m 0 +
      m 1 + (152 : ℤ) * m 2 + (272 : ℤ) * m 3) % (280 : ℤ)).toNat) = true := by
    have hp : Sieve45GoodPrime 1867 := ⟨by norm_num, by decide, by decide, by decide, by decide⟩
    have h5 : (5 : ZMod 1867) ≠ 0 := by decide
    have h2 : (2 : ZMod 1867) ≠ 0 := by decide
    have : Fact (Nat.Prime 1867) := ⟨hp.1⟩
    have : Fact ((5 : ZMod 1867) ≠ 0) := ⟨h5⟩
    rcases hgp 1867 hp h2 with ⟨x, y, W, hy, hs, hpt, hW⟩
    by_cases hlt_0 : x.val < 234
    · exact sieve45_stage1_p2_1867_0 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.zero_le _) hlt_0
    by_cases hlt_1 : x.val < 468
    · exact sieve45_stage1_p2_1867_1 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.le_of_not_lt
        hlt_0) hlt_1
    by_cases hlt_2 : x.val < 702
    · exact sieve45_stage1_p2_1867_2 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.le_of_not_lt
        hlt_1) hlt_2
    by_cases hlt_3 : x.val < 936
    · exact sieve45_stage1_p2_1867_3 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.le_of_not_lt
        hlt_2) hlt_3
    by_cases hlt_4 : x.val < 1170
    · exact sieve45_stage1_p2_1867_4 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.le_of_not_lt
        hlt_3) hlt_4
    by_cases hlt_5 : x.val < 1404
    · exact sieve45_stage1_p2_1867_5 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.le_of_not_lt
        hlt_4) hlt_5
    by_cases hlt_6 : x.val < 1638
    · exact sieve45_stage1_p2_1867_6 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.le_of_not_lt
        hlt_5) hlt_6
    exact sieve45_stage1_p2_1867_7 hArith hComb m hp h2 x y W hy hs hpt hW (Nat.le_of_not_lt hlt_6)
        x.val_lt
  exact ⟨hp_67, hp_131, hp_263, hp_599, hp_1747, hp_1867⟩

end SingmastersConjecture
