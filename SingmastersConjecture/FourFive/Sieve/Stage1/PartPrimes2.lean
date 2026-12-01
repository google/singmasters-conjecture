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
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierData0
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierData1
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierData4
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierGlue2

/-!
# Mordell–Weil Sieve Stage 1 PartPrimes2 (Pillar 6)

Proves `sieve45_stage1_part_primes_2` via unified kernel-verified certificates.
-/

@[expose] public section

namespace SingmastersConjecture

set_option linter.style.longLine false in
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
  exact ⟨hp_67 hArith hComb m hgp, hp_131 hArith hComb m hgp, hp_263 hArith hComb m hgp, hp_599
    hArith hComb m hgp, hp_1747 hArith hComb m hgp, hp_1867 hArith hComb m hgp⟩

end SingmastersConjecture
