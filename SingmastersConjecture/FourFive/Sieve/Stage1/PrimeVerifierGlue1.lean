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
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierCert1103
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSetup1103
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice1103_0
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice1103_1
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice1103_2
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierCert1171
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSetup1171
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice1171_0
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice1171_1
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice1171_2
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice1171_3
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierCert1187
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSetup1187
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice1187_0
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice1187_1
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice1187_2
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierCert1637
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSetup1637
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice1637_0
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice1637_1
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice1637_2
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice1637_3
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice1637_4
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierCert1723
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSetup1723
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice1723_0
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice1723_1
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice1723_2
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice1723_3
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice1723_4
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice1723_5
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierCert2467
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSetup2467
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice2467_0
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice2467_1
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice2467_2
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice2467_3
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice2467_4
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice2467_5

/-!
# Stage 1 Sliced Prime Glue Theorems (PartPrimes1)
-/

@[expose] public section

namespace SingmastersConjecture

theorem hcov_1103 :
    ∀ x < 1103, ∃ y : Nat,
      let want := if cert_1103.isP2 then
        ((s1UnpackBits cert_1103.wantChunks).take cert_1103.p).getD x true
        else true
      let bst := s1BuildBST (s1Unpack48 cert_1103.nBst pksChunks_1103)
      let bstDgs := if cert_1103.isP2 then
        s1BuildBST (s1Unpack48 nDgs_1103 dgsChunks_1103) else .nil
      sieve45CheckM1One cert_1103.p cert_1103.r cert_1103.inv5 want
        (if want then bst else bstDgs) x y = true := by
  intro x hx
  by_cases h0 : x < 420
  · exact s1CheckXSlice_sound cert_1103 pksChunks_1103 dgsChunks_1103
      nDgs_1103 0 420 chk_1103_x0 x (Nat.zero_le _) h0
  by_cases h1 : x < 840
  · exact s1CheckXSlice_sound cert_1103 pksChunks_1103 dgsChunks_1103
      nDgs_1103 420 420 chk_1103_x1 x (Nat.le_of_not_lt h0) (by omega)
  exact s1CheckXSlice_sound cert_1103 pksChunks_1103 dgsChunks_1103
    nDgs_1103 840 263 chk_1103_x2 x (Nat.le_of_not_lt h1) (by omega)

set_option linter.style.longLine false in
theorem hp_1103 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit
    0x38b77f2d7271d35fec4d7fcb2eaf57ff01f4dc7faf6f4db5a160f2ca6eee39a989aa5ea7169dadabbffbf4768fded2da492baa21b5cf52b6d338fe771edde06bb49c286ad5d113ef3186a5a67f67ee
    ((((265 : ℤ) * m 0 + (134 : ℤ) * m 1 + (267 : ℤ) * m 2 + m 3) % (630 : ℤ)).toNat) = true := by
  refine s1_testBit_congr (s1CheckCertSetup_sound cert_1103 pksChunks_1103 dgsChunks_1103
    nDgs_1103 chk_1103_setup hcov_1103 hArith hComb m hgp) ?_
  have hr0 : s1EvalLin4 (265, 134, 267, 1) m = (265 : ℤ) * m 0 + (134 : ℤ) * m 1 + (267 : ℤ) * m 2
    + m 3 := by
    simp only [s1EvalLin4]; ring
  have hlin : cert_1103.linRows = [(265, 134, 267, 1)] := rfl
  have hord : cert_1103.orders = [630] := rfl
  rw [s1EvalCodeZ, hlin, hord]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
    List.foldl_nil, Nat.cast_ofNat, zero_mul, zero_add, hr0]

theorem hcov_1171 :
    ∀ x < 1171, ∃ y : Nat,
      let want := if cert_1171.isP2 then
        ((s1UnpackBits cert_1171.wantChunks).take cert_1171.p).getD x true
        else true
      let bst := s1BuildBST (s1Unpack48 cert_1171.nBst pksChunks_1171)
      let bstDgs := if cert_1171.isP2 then
        s1BuildBST (s1Unpack48 nDgs_1171 dgsChunks_1171) else .nil
      sieve45CheckM1One cert_1171.p cert_1171.r cert_1171.inv5 want
        (if want then bst else bstDgs) x y = true := by
  intro x hx
  by_cases h0 : x < 375
  · exact s1CheckXSlice_sound cert_1171 pksChunks_1171 dgsChunks_1171
      nDgs_1171 0 375 chk_1171_x0 x (Nat.zero_le _) h0
  by_cases h1 : x < 750
  · exact s1CheckXSlice_sound cert_1171 pksChunks_1171 dgsChunks_1171
      nDgs_1171 375 375 chk_1171_x1 x (Nat.le_of_not_lt h0) (by omega)
  by_cases h2 : x < 1125
  · exact s1CheckXSlice_sound cert_1171 pksChunks_1171 dgsChunks_1171
      nDgs_1171 750 375 chk_1171_x2 x (Nat.le_of_not_lt h1) (by omega)
  exact s1CheckXSlice_sound cert_1171 pksChunks_1171 dgsChunks_1171
    nDgs_1171 1125 46 chk_1171_x3 x (Nat.le_of_not_lt h2) (by omega)

theorem hp_1171 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit 0x3ffffeffffffffffffffffffffffffff ((((41 : ℤ) * m 0 + (23 : ℤ) * m 1 + (17 : ℤ) *
    m 2 + (119 : ℤ) * m 3) % (126 : ℤ)).toNat) = true := by
  refine s1_testBit_congr (s1CheckCertSetup_sound cert_1171 pksChunks_1171 dgsChunks_1171
    nDgs_1171 chk_1171_setup hcov_1171 hArith hComb m hgp) ?_
  have hr0 : s1EvalLin4 (41, 23, 17, 119) m = (41 : ℤ) * m 0 + (23 : ℤ) * m 1 + (17 : ℤ) * m 2 +
    (119 : ℤ) * m 3 := by
    simp only [s1EvalLin4]; ring
  have hlin : cert_1171.linRows = [(41, 23, 17, 119)] := rfl
  have hord : cert_1171.orders = [126] := rfl
  rw [s1EvalCodeZ, hlin, hord]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
    List.foldl_nil, Nat.cast_ofNat, zero_mul, zero_add, hr0]

theorem hcov_1187 :
    ∀ x < 1187, ∃ y : Nat,
      let want := if cert_1187.isP2 then
        ((s1UnpackBits cert_1187.wantChunks).take cert_1187.p).getD x true
        else true
      let bst := s1BuildBST (s1Unpack48 cert_1187.nBst pksChunks_1187)
      let bstDgs := if cert_1187.isP2 then
        s1BuildBST (s1Unpack48 nDgs_1187 dgsChunks_1187) else .nil
      sieve45CheckM1One cert_1187.p cert_1187.r cert_1187.inv5 want
        (if want then bst else bstDgs) x y = true := by
  intro x hx
  by_cases h0 : x < 420
  · exact s1CheckXSlice_sound cert_1187 pksChunks_1187 dgsChunks_1187
      nDgs_1187 0 420 chk_1187_x0 x (Nat.zero_le _) h0
  by_cases h1 : x < 840
  · exact s1CheckXSlice_sound cert_1187 pksChunks_1187 dgsChunks_1187
      nDgs_1187 420 420 chk_1187_x1 x (Nat.le_of_not_lt h0) (by omega)
  exact s1CheckXSlice_sound cert_1187 pksChunks_1187 dgsChunks_1187
    nDgs_1187 840 347 chk_1187_x2 x (Nat.le_of_not_lt h1) (by omega)

set_option linter.style.longLine false in
theorem hp_1187 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit
    0x4400008020022088848000000000200010404800801000144208001400000040030010000220801020000400200200000020c009800004800004028041100000c0014020400021000000104140414e00080221000000000800200000000080198010004020080008002020000002200000000084000000000000000000400850082028880010088000120100028000000024008400082000000020004220600100a000a2020050000081000081810a000000010280421000001001000040080084000409034011108000000020000000002462080000000000010041080a008020000024002000000502021040000400810180001029000c422881100004000011800000000400000900000000004000400000000010140041200000000000004010000000000000004020100024001400200804008040002200000040001081000000000014002040000000000000002a081028911000001000080000810004110100242001440001000080000240000022200500004048020100510008010000000820200808006000802002008002000040100041014010080240400014008880000204000020000021845000048090110000002000004000000001012281030a0000800000000000008200000000000010210000400000000003002004020d0000000000010280401000000001010040400020000040009000142800040400204002400000200010008000100000003020004422010000c02200120000001010000400004000000000000000000000000020820200000001000000000388c4000000020480000103211101000220000420068040000401000003e0402800342200080810100010200001404820a004119000008c4000020000408000002000200000102900540800012201010202000201402a400020100000a60000040000000000a80000000000000002008040000013000200000000080a00000800188802200e10015003800000000000000040002000001840200404002041003a00608000000910800400008100210008000018004000000420082044000100200041410088120040000004020084008020000400
    ((((3909 : ℤ) * m 0 + (3766 : ℤ) * m 1 + (5667 : ℤ) * m 2 + (5700 : ℤ) * m 3) % (6300 :
    ℤ)).toNat) = true := by
  refine s1_testBit_congr (s1CheckCertSetup_sound cert_1187 pksChunks_1187 dgsChunks_1187
    nDgs_1187 chk_1187_setup hcov_1187 hArith hComb m hgp) ?_
  have hr0 : s1EvalLin4 (3909, 3766, 5667, 5700) m = (3909 : ℤ) * m 0 + (3766 : ℤ) * m 1 + (5667 :
    ℤ) * m 2 + (5700 : ℤ) * m 3 := by
    simp only [s1EvalLin4]; ring
  have hlin : cert_1187.linRows = [(3909, 3766, 5667, 5700)] := rfl
  have hord : cert_1187.orders = [6300] := rfl
  rw [s1EvalCodeZ, hlin, hord]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
    List.foldl_nil, Nat.cast_ofNat, zero_mul, zero_add, hr0]

theorem hcov_1637 :
    ∀ x < 1637, ∃ y : Nat,
      let want := if cert_1637.isP2 then
        ((s1UnpackBits cert_1637.wantChunks).take cert_1637.p).getD x true
        else true
      let bst := s1BuildBST (s1Unpack48 cert_1637.nBst pksChunks_1637)
      let bstDgs := if cert_1637.isP2 then
        s1BuildBST (s1Unpack48 nDgs_1637 dgsChunks_1637) else .nil
      sieve45CheckM1One cert_1637.p cert_1637.r cert_1637.inv5 want
        (if want then bst else bstDgs) x y = true := by
  intro x hx
  by_cases h0 : x < 357
  · exact s1CheckXSlice_sound cert_1637 pksChunks_1637 dgsChunks_1637
      nDgs_1637 0 357 chk_1637_x0 x (Nat.zero_le _) h0
  by_cases h1 : x < 714
  · exact s1CheckXSlice_sound cert_1637 pksChunks_1637 dgsChunks_1637
      nDgs_1637 357 357 chk_1637_x1 x (Nat.le_of_not_lt h0) (by omega)
  by_cases h2 : x < 1071
  · exact s1CheckXSlice_sound cert_1637 pksChunks_1637 dgsChunks_1637
      nDgs_1637 714 357 chk_1637_x2 x (Nat.le_of_not_lt h1) (by omega)
  by_cases h3 : x < 1428
  · exact s1CheckXSlice_sound cert_1637 pksChunks_1637 dgsChunks_1637
      nDgs_1637 1071 357 chk_1637_x3 x (Nat.le_of_not_lt h2) (by omega)
  exact s1CheckXSlice_sound cert_1637 pksChunks_1637 dgsChunks_1637
    nDgs_1637 1428 209 chk_1637_x4 x (Nat.le_of_not_lt h3) (by omega)

set_option linter.style.longLine false in
theorem hp_1637 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit
    0x59ffe53fbb9e5e32ede0a6edf577fbee15d4ffb33cbe269aadeeef6ef35f9366adf7f6eef6e4fcfb0eeab7eaed8e86d9bfe7e0563b6c75def9b9faff9fffb2fbd97ce7f7ee3efb7df4b9b3ffe0e87dcaeaaffaf3ecc65defbfd5
    (((((3 : ℤ) * m 0 + m 2 + (2 : ℤ) * m 3) % (4 : ℤ)) * (180 : ℤ) + (((54 : ℤ) * m 0 + (28 : ℤ)
    * m 1 + (179 : ℤ) * m 2) % (180 : ℤ))).toNat) = true := by
  refine s1_testBit_congr (s1CheckCertSetup_sound cert_1637 pksChunks_1637 dgsChunks_1637
    nDgs_1637 chk_1637_setup hcov_1637 hArith hComb m hgp) ?_
  have hr0 : s1EvalLin4 (3, 0, 1, 2) m = (3 : ℤ) * m 0 + m 2 + (2 : ℤ) * m 3 := by
    simp only [s1EvalLin4]; ring
  have hr1 : s1EvalLin4 (54, 28, 179, 0) m = (54 : ℤ) * m 0 + (28 : ℤ) * m 1 + (179 : ℤ) * m 2 :=
    by
    simp only [s1EvalLin4]; ring
  have hlin : cert_1637.linRows = [(3, 0, 1, 2), (54, 28, 179, 0)] := rfl
  have hord : cert_1637.orders = [4, 180] := rfl
  rw [s1EvalCodeZ, hlin, hord]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
    List.foldl_nil, Nat.cast_ofNat, zero_mul, zero_add, hr0, hr1]

theorem hcov_1723 :
    ∀ x < 1723, ∃ y : Nat,
      let want := if cert_1723.isP2 then
        ((s1UnpackBits cert_1723.wantChunks).take cert_1723.p).getD x true
        else true
      let bst := s1BuildBST (s1Unpack48 cert_1723.nBst pksChunks_1723)
      let bstDgs := if cert_1723.isP2 then
        s1BuildBST (s1Unpack48 nDgs_1723 dgsChunks_1723) else .nil
      sieve45CheckM1One cert_1723.p cert_1723.r cert_1723.inv5 want
        (if want then bst else bstDgs) x y = true := by
  intro x hx
  by_cases h0 : x < 312
  · exact s1CheckXSlice_sound cert_1723 pksChunks_1723 dgsChunks_1723
      nDgs_1723 0 312 chk_1723_x0 x (Nat.zero_le _) h0
  by_cases h1 : x < 624
  · exact s1CheckXSlice_sound cert_1723 pksChunks_1723 dgsChunks_1723
      nDgs_1723 312 312 chk_1723_x1 x (Nat.le_of_not_lt h0) (by omega)
  by_cases h2 : x < 936
  · exact s1CheckXSlice_sound cert_1723 pksChunks_1723 dgsChunks_1723
      nDgs_1723 624 312 chk_1723_x2 x (Nat.le_of_not_lt h1) (by omega)
  by_cases h3 : x < 1248
  · exact s1CheckXSlice_sound cert_1723 pksChunks_1723 dgsChunks_1723
      nDgs_1723 936 312 chk_1723_x3 x (Nat.le_of_not_lt h2) (by omega)
  by_cases h4 : x < 1560
  · exact s1CheckXSlice_sound cert_1723 pksChunks_1723 dgsChunks_1723
      nDgs_1723 1248 312 chk_1723_x4 x (Nat.le_of_not_lt h3) (by omega)
  exact s1CheckXSlice_sound cert_1723 pksChunks_1723 dgsChunks_1723
    nDgs_1723 1560 163 chk_1723_x5 x (Nat.le_of_not_lt h4) (by omega)

theorem hp_1723 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit 0xfffffffffefffffff7ffffffffffeefffffffffffdf7dffff7ffffffdfffeff ((((95 : ℤ) * m
    0 + (105 : ℤ) * m 1 + (35 : ℤ) * m 2 + (250 : ℤ) * m 3) % (252 : ℤ)).toNat) = true := by
  refine s1_testBit_congr (s1CheckCertSetup_sound cert_1723 pksChunks_1723 dgsChunks_1723
    nDgs_1723 chk_1723_setup hcov_1723 hArith hComb m hgp) ?_
  have hr0 : s1EvalLin4 (95, 105, 35, 250) m = (95 : ℤ) * m 0 + (105 : ℤ) * m 1 + (35 : ℤ) * m 2 +
    (250 : ℤ) * m 3 := by
    simp only [s1EvalLin4]; ring
  have hlin : cert_1723.linRows = [(95, 105, 35, 250)] := rfl
  have hord : cert_1723.orders = [252] := rfl
  rw [s1EvalCodeZ, hlin, hord]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
    List.foldl_nil, Nat.cast_ofNat, zero_mul, zero_add, hr0]

theorem hcov_2467 :
    ∀ x < 2467, ∃ y : Nat,
      let want := if cert_2467.isP2 then
        ((s1UnpackBits cert_2467.wantChunks).take cert_2467.p).getD x true
        else true
      let bst := s1BuildBST (s1Unpack48 cert_2467.nBst pksChunks_2467)
      let bstDgs := if cert_2467.isP2 then
        s1BuildBST (s1Unpack48 nDgs_2467 dgsChunks_2467) else .nil
      sieve45CheckM1One cert_2467.p cert_2467.r cert_2467.inv5 want
        (if want then bst else bstDgs) x y = true := by
  intro x hx
  by_cases h0 : x < 420
  · exact s1CheckXSlice_sound cert_2467 pksChunks_2467 dgsChunks_2467
      nDgs_2467 0 420 chk_2467_x0 x (Nat.zero_le _) h0
  by_cases h1 : x < 840
  · exact s1CheckXSlice_sound cert_2467 pksChunks_2467 dgsChunks_2467
      nDgs_2467 420 420 chk_2467_x1 x (Nat.le_of_not_lt h0) (by omega)
  by_cases h2 : x < 1260
  · exact s1CheckXSlice_sound cert_2467 pksChunks_2467 dgsChunks_2467
      nDgs_2467 840 420 chk_2467_x2 x (Nat.le_of_not_lt h1) (by omega)
  by_cases h3 : x < 1680
  · exact s1CheckXSlice_sound cert_2467 pksChunks_2467 dgsChunks_2467
      nDgs_2467 1260 420 chk_2467_x3 x (Nat.le_of_not_lt h2) (by omega)
  by_cases h4 : x < 2100
  · exact s1CheckXSlice_sound cert_2467 pksChunks_2467 dgsChunks_2467
      nDgs_2467 1680 420 chk_2467_x4 x (Nat.le_of_not_lt h3) (by omega)
  exact s1CheckXSlice_sound cert_2467 pksChunks_2467 dgsChunks_2467
    nDgs_2467 2100 367 chk_2467_x5 x (Nat.le_of_not_lt h4) (by omega)

set_option linter.style.longLine false in
theorem hp_2467 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit
    0x2014d200900ab0a2018904423005470a1883c78130404a78202043202510a88000020010800400c02500870000b0068400889ac023808200c00b2004a1014108090104100a82400c110b01820010925042200c852710a190100040000340594081384020010280014a722f1000048400420000024c00d124060013c00292080000121000404019c006e0021404218050024044110004082101a21a440000000480822a882040011204000054090142108246a00070044000000200142200010300028149950a540c0000000150100019e818290002d406882623804534058100200710030a100842404c861c80140005811090500402a0004100d26101010a1020000aa15240a830022200004018400102056825000000000000803302014808242e2804a52018738602682144481000d180050881801200140000a08600200424a0a060008091420000a41000b200019248da801c08c0c021a08402580c402038906a08a11140081282288002248140400540003d44204000408841e30381509000024010b240010010000d020c822000205140108004228f445040022144149510012480c06982a001200044024825410000000880960000a8100ef6180c4022000060400102022480b4a28002820ca3404d2402c0010001002088240962509a00890022c24e43008210002404424808266131cb6420a0000089028992208101e82480040e18000ca12c020048001043400100080614a542c9480210241400144080508102400000a1001a1020c408141102e12d0c600400041c0570401440048000429002a282902004202a33b04214120c603c80220b808406007102252483881803a000080000802843000c020840080103c71e
    ((((m 0) % (2 : ℤ)) * (2520 : ℤ) + (((1725 : ℤ) * m 0 + (1714 : ℤ) * m 1 + (1370 : ℤ) * m 2 +
    m 3) % (2520 : ℤ))).toNat) = true := by
  refine s1_testBit_congr (s1CheckCertSetup_sound cert_2467 pksChunks_2467 dgsChunks_2467
    nDgs_2467 chk_2467_setup hcov_2467 hArith hComb m hgp) ?_
  have hr0 : s1EvalLin4 (1, 0, 0, 0) m = m 0 := by simp only [s1EvalLin4]; ring
  have hr1 : s1EvalLin4 (1725, 1714, 1370, 1) m = (1725 : ℤ) * m 0 + (1714 : ℤ) * m 1 + (1370 : ℤ)
    * m 2 + m 3 := by
    simp only [s1EvalLin4]; ring
  have hlin : cert_2467.linRows = [(1, 0, 0, 0), (1725, 1714, 1370, 1)] := rfl
  have hord : cert_2467.orders = [2, 2520] := rfl
  rw [s1EvalCodeZ, hlin, hord]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
    List.foldl_nil, Nat.cast_ofNat, zero_mul, zero_add, hr0, hr1]

end SingmastersConjecture
