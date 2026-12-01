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
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifier
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierCert599
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSetup599
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice599_0
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice599_1
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierCert1747
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSetup1747
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice1747_0
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice1747_1
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice1747_2
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice1747_3
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice1747_4
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierCert1867
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSetup1867
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice1867_0
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice1867_1
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice1867_2
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice1867_3
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice1867_4

/-!
# Stage 1 Sliced Prime Glue Theorems (PartPrimes2)
-/

@[expose] public section

namespace SingmastersConjecture

theorem hcov_599 :
    ∀ x < 599, ∃ y : Nat,
      let want := if cert_599.isP2 then
        ((s1UnpackBits cert_599.wantChunks).take cert_599.p).getD x true
        else true
      let bst := s1BuildBST (s1Unpack48 cert_599.nBst pksChunks_599)
      let bstDgs := if cert_599.isP2 then
        s1BuildBST (s1Unpack48 nDgs_599 dgsChunks_599) else .nil
      sieve45CheckM1One cert_599.p cert_599.r cert_599.inv5 want
        (if want then bst else bstDgs) x y = true := by
  intro x hx
  by_cases h0 : x < 420
  · exact s1CheckXSlice_sound cert_599 pksChunks_599 dgsChunks_599
      nDgs_599 0 420 chk_599_x0 x (Nat.zero_le _) h0
  exact s1CheckXSlice_sound cert_599 pksChunks_599 dgsChunks_599
    nDgs_599 420 179 chk_599_x1 x (Nat.le_of_not_lt h0) (by omega)

theorem hp_599 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit 0x317e8f0047994e883ae0ed2568e174a89063d572e5b6c40c43fc6a07295069 ((((147 : ℤ) * m
    0 + (44 : ℤ) * m 1 + (226 : ℤ) * m 2 + (14 : ℤ) * m 3) % (252 : ℤ)).toNat) = true := by
  refine s1_testBit_congr (s1CheckCertSetup_sound cert_599 pksChunks_599 dgsChunks_599 nDgs_599
    chk_599_setup hcov_599 hArith hComb m hgp) ?_
  have hr0 : s1EvalLin4 (147, 44, 226, 14) m = (147 : ℤ) * m 0 + (44 : ℤ) * m 1 + (226 : ℤ) * m 2
    + (14 : ℤ) * m 3 := by
    simp only [s1EvalLin4]; ring
  have hlin : cert_599.linRows = [(147, 44, 226, 14)] := rfl
  have hord : cert_599.orders = [252] := rfl
  rw [s1EvalCodeZ, hlin, hord]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
    List.foldl_nil, Nat.cast_ofNat, zero_mul, zero_add, hr0]

theorem hcov_1747 :
    ∀ x < 1747, ∃ y : Nat,
      let want := if cert_1747.isP2 then
        ((s1UnpackBits cert_1747.wantChunks).take cert_1747.p).getD x true
        else true
      let bst := s1BuildBST (s1Unpack48 cert_1747.nBst pksChunks_1747)
      let bstDgs := if cert_1747.isP2 then
        s1BuildBST (s1Unpack48 nDgs_1747 dgsChunks_1747) else .nil
      sieve45CheckM1One cert_1747.p cert_1747.r cert_1747.inv5 want
        (if want then bst else bstDgs) x y = true := by
  intro x hx
  by_cases h0 : x < 375
  · exact s1CheckXSlice_sound cert_1747 pksChunks_1747 dgsChunks_1747
      nDgs_1747 0 375 chk_1747_x0 x (Nat.zero_le _) h0
  by_cases h1 : x < 750
  · exact s1CheckXSlice_sound cert_1747 pksChunks_1747 dgsChunks_1747
      nDgs_1747 375 375 chk_1747_x1 x (Nat.le_of_not_lt h0) (by omega)
  by_cases h2 : x < 1125
  · exact s1CheckXSlice_sound cert_1747 pksChunks_1747 dgsChunks_1747
      nDgs_1747 750 375 chk_1747_x2 x (Nat.le_of_not_lt h1) (by omega)
  by_cases h3 : x < 1500
  · exact s1CheckXSlice_sound cert_1747 pksChunks_1747 dgsChunks_1747
      nDgs_1747 1125 375 chk_1747_x3 x (Nat.le_of_not_lt h2) (by omega)
  exact s1CheckXSlice_sound cert_1747 pksChunks_1747 dgsChunks_1747
    nDgs_1747 1500 247 chk_1747_x4 x (Nat.le_of_not_lt h3) (by omega)

theorem hp_1747 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit
    0xd7f35ffed2ffdeafffebb35f9eeeb6fefa765ddefffec377fddfd4f436fbb3bf2377d1a5daeef1efb9fdfc5f77
    ((((84 : ℤ) * m 0 + (61 : ℤ) * m 1 + (193 : ℤ) * m 2 + m 3) % (360 : ℤ)).toNat) = true := by
  refine s1_testBit_congr (s1CheckCertSetup_sound cert_1747 pksChunks_1747 dgsChunks_1747
    nDgs_1747 chk_1747_setup hcov_1747 hArith hComb m hgp) ?_
  have hr0 : s1EvalLin4 (84, 61, 193, 1) m = (84 : ℤ) * m 0 + (61 : ℤ) * m 1 + (193 : ℤ) * m 2 + m
    3 := by
    simp only [s1EvalLin4]; ring
  have hlin : cert_1747.linRows = [(84, 61, 193, 1)] := rfl
  have hord : cert_1747.orders = [360] := rfl
  rw [s1EvalCodeZ, hlin, hord]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
    List.foldl_nil, Nat.cast_ofNat, zero_mul, zero_add, hr0]

theorem hcov_1867 :
    ∀ x < 1867, ∃ y : Nat,
      let want := if cert_1867.isP2 then
        ((s1UnpackBits cert_1867.wantChunks).take cert_1867.p).getD x true
        else true
      let bst := s1BuildBST (s1Unpack48 cert_1867.nBst pksChunks_1867)
      let bstDgs := if cert_1867.isP2 then
        s1BuildBST (s1Unpack48 nDgs_1867 dgsChunks_1867) else .nil
      sieve45CheckM1One cert_1867.p cert_1867.r cert_1867.inv5 want
        (if want then bst else bstDgs) x y = true := by
  intro x hx
  by_cases h0 : x < 394
  · exact s1CheckXSlice_sound cert_1867 pksChunks_1867 dgsChunks_1867
      nDgs_1867 0 394 chk_1867_x0 x (Nat.zero_le _) h0
  by_cases h1 : x < 788
  · exact s1CheckXSlice_sound cert_1867 pksChunks_1867 dgsChunks_1867
      nDgs_1867 394 394 chk_1867_x1 x (Nat.le_of_not_lt h0) (by omega)
  by_cases h2 : x < 1182
  · exact s1CheckXSlice_sound cert_1867 pksChunks_1867 dgsChunks_1867
      nDgs_1867 788 394 chk_1867_x2 x (Nat.le_of_not_lt h1) (by omega)
  by_cases h3 : x < 1576
  · exact s1CheckXSlice_sound cert_1867 pksChunks_1867 dgsChunks_1867
      nDgs_1867 1182 394 chk_1867_x3 x (Nat.le_of_not_lt h2) (by omega)
  exact s1CheckXSlice_sound cert_1867 pksChunks_1867 dgsChunks_1867
    nDgs_1867 1576 291 chk_1867_x4 x (Nat.le_of_not_lt h3) (by omega)

theorem hp_1867 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit 0xfffffe9f75f97f7fff6dfcfd7df5fbdffee2dfff9d7f77ffedffb57ffdef1dfbfffbff ((((166 :
    ℤ) * m 0 + m 1 + (152 : ℤ) * m 2 + (272 : ℤ) * m 3) % (280 : ℤ)).toNat) = true := by
  refine s1_testBit_congr (s1CheckCertSetup_sound cert_1867 pksChunks_1867 dgsChunks_1867
    nDgs_1867 chk_1867_setup hcov_1867 hArith hComb m hgp) ?_
  have hr0 : s1EvalLin4 (166, 1, 152, 272) m = (166 : ℤ) * m 0 + m 1 + (152 : ℤ) * m 2 + (272 : ℤ)
    * m 3 := by
    simp only [s1EvalLin4]; ring
  have hlin : cert_1867.linRows = [(166, 1, 152, 272)] := rfl
  have hord : cert_1867.orders = [280] := rfl
  rw [s1EvalCodeZ, hlin, hord]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
    List.foldl_nil, Nat.cast_ofNat, zero_mul, zero_add, hr0]

end SingmastersConjecture
