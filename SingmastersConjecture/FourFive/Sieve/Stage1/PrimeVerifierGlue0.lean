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
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierCert661
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSetup661
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice661_0
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice661_1
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierCert787
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSetup787
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice787_0
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice787_1
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice787_2
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierCert809
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSetup809
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice809_0
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice809_1
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierCert977
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSetup977
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice977_0
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice977_1
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierSlice977_2

/-!
# Stage 1 Sliced Prime Glue Theorems (PartPrimes0)
-/

@[expose] public section

namespace SingmastersConjecture

theorem hcov_661 :
    ∀ x < 661, ∃ y : Nat,
      let want := if cert_661.isP2 then
        ((s1UnpackBits cert_661.wantChunks).take cert_661.p).getD x true
        else true
      let bst := s1BuildBST (s1Unpack48 cert_661.nBst pksChunks_661)
      let bstDgs := if cert_661.isP2 then
        s1BuildBST (s1Unpack48 nDgs_661 dgsChunks_661) else .nil
      sieve45CheckM1One cert_661.p cert_661.r cert_661.inv5 want
        (if want then bst else bstDgs) x y = true := by
  intro x hx
  by_cases h0 : x < 416
  · exact s1CheckXSlice_sound cert_661 pksChunks_661 dgsChunks_661
      nDgs_661 0 416 chk_661_x0 x (Nat.zero_le _) h0
  exact s1CheckXSlice_sound cert_661 pksChunks_661 dgsChunks_661
    nDgs_661 416 245 chk_661_x1 x (Nat.le_of_not_lt h0) (by omega)

theorem hp_661 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit 0x7b9e22fedfe57fd6d3aedfedf3bb06b7ff4dbe25390997fb7a8fd2dbbcfd717cbd6a7aa7ff363b7
    ((((4 : ℤ) * m 0 + (175 : ℤ) * m 1 + (187 : ℤ) * m 2 + m 3) % (315 : ℤ)).toNat) = true := by
  refine s1_testBit_congr (s1CheckCertSetup_sound cert_661 pksChunks_661 dgsChunks_661 nDgs_661
    chk_661_setup hcov_661 hArith hComb m hgp) ?_
  have hr0 : s1EvalLin4 (4, 175, 187, 1) m = (4 : ℤ) * m 0 + (175 : ℤ) * m 1 + (187 : ℤ) * m 2 + m
    3 := by
    simp only [s1EvalLin4]; ring
  have hlin : cert_661.linRows = [(4, 175, 187, 1)] := rfl
  have hord : cert_661.orders = [315] := rfl
  rw [s1EvalCodeZ, hlin, hord]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
    List.foldl_nil, Nat.cast_ofNat, zero_mul, zero_add, hr0]

theorem hcov_787 :
    ∀ x < 787, ∃ y : Nat,
      let want := if cert_787.isP2 then
        ((s1UnpackBits cert_787.wantChunks).take cert_787.p).getD x true
        else true
      let bst := s1BuildBST (s1Unpack48 cert_787.nBst pksChunks_787)
      let bstDgs := if cert_787.isP2 then
        s1BuildBST (s1Unpack48 nDgs_787 dgsChunks_787) else .nil
      sieve45CheckM1One cert_787.p cert_787.r cert_787.inv5 want
        (if want then bst else bstDgs) x y = true := by
  intro x hx
  by_cases h0 : x < 375
  · exact s1CheckXSlice_sound cert_787 pksChunks_787 dgsChunks_787
      nDgs_787 0 375 chk_787_x0 x (Nat.zero_le _) h0
  by_cases h1 : x < 750
  · exact s1CheckXSlice_sound cert_787 pksChunks_787 dgsChunks_787
      nDgs_787 375 375 chk_787_x1 x (Nat.le_of_not_lt h0) (by omega)
  exact s1CheckXSlice_sound cert_787 pksChunks_787 dgsChunks_787
    nDgs_787 750 37 chk_787_x2 x (Nat.le_of_not_lt h1) (by omega)

theorem hp_787 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit 0x3ffffffffff ((((40 : ℤ) * m 0 + (3 : ℤ) * m 1 + (36 : ℤ) * m 2 + (7 : ℤ) * m 3)
    % (42 : ℤ)).toNat) = true := by
  refine s1_testBit_congr (s1CheckCertSetup_sound cert_787 pksChunks_787 dgsChunks_787 nDgs_787
    chk_787_setup hcov_787 hArith hComb m hgp) ?_
  have hr0 : s1EvalLin4 (40, 3, 36, 7) m = (40 : ℤ) * m 0 + (3 : ℤ) * m 1 + (36 : ℤ) * m 2 + (7 :
    ℤ) * m 3 := by
    simp only [s1EvalLin4]; ring
  have hlin : cert_787.linRows = [(40, 3, 36, 7)] := rfl
  have hord : cert_787.orders = [42] := rfl
  rw [s1EvalCodeZ, hlin, hord]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
    List.foldl_nil, Nat.cast_ofNat, zero_mul, zero_add, hr0]

theorem hcov_809 :
    ∀ x < 809, ∃ y : Nat,
      let want := if cert_809.isP2 then
        ((s1UnpackBits cert_809.wantChunks).take cert_809.p).getD x true
        else true
      let bst := s1BuildBST (s1Unpack48 cert_809.nBst pksChunks_809)
      let bstDgs := if cert_809.isP2 then
        s1BuildBST (s1Unpack48 nDgs_809 dgsChunks_809) else .nil
      sieve45CheckM1One cert_809.p cert_809.r cert_809.inv5 want
        (if want then bst else bstDgs) x y = true := by
  intro x hx
  by_cases h0 : x < 420
  · exact s1CheckXSlice_sound cert_809 pksChunks_809 dgsChunks_809
      nDgs_809 0 420 chk_809_x0 x (Nat.zero_le _) h0
  exact s1CheckXSlice_sound cert_809 pksChunks_809 dgsChunks_809
    nDgs_809 420 389 chk_809_x1 x (Nat.le_of_not_lt h0) (by omega)

set_option linter.style.longLine false in
theorem hp_809 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit
    0x108020000000000400208040012a00080000080040000000000002000400000008000000000000211000000001000080008000000800000000200000000a002300020180008000020002000044000000065000000000810000010080000010040000000002004000000000000000000010800000404010000800000080000200000100600000000000000000080005000002000000000000000000080002420000a00040100400000000000000040000080300304000000080000020000000200000000000400020080002820124400040004000800040004000000000800000000000000000400000000000000000000000040000010000200001000000000000008005400a8000000000000000000000000000004000100000000008000800000000000004000000000000800002004404000200040000000049009280002000000040000000000800020048000042000002000881002000004000100004000000000284000200000000082000020500000000000080000100800004000000000000000c000010000000000000002040100404000000100000100000004000000400801000004000100080000010000002000000000cc0000040440000800000000000020080018000a0400000200000000000000022000000080000000091000000000000001000000040000000000400000000200200202081000402080040000000000802000000080000480100480200000000000020000018040201020000000000000000000000000058400000000000020000000008000420001000000000040010108080020000000010801000101000002400000000000080000000000010004000000004000808000000000010000000000000100200400000002020000000000000000000000000100000000000000000080000000000000000000600000004000000000000000000000200000008100040000500000400008000090410800000002100000100000000000020000000000000400000c00000000080000000020000000100400040000001000000000000000010004010000400000000000001001420000000210002080100018000000000000850010008a000000000400010040010004000000001000100000004000441000000028000041000000601008400000004000000000009000000000000004011000000000210002010028000400000600404001020002000800000010020000000000040000000c0000000080020001000008000000100000000100080000000400000000001000000000800000080000000000000000000000000002020000042000204100004800008000000000000080008000000020010021010000000000202101000020010010000000840102000000000800000000000000000020000000020000000000000010280400000000000000000000080200000a010002
    ((((m 1 + m 2) % (2 : ℤ)) * (4200 : ℤ) + (((1844 : ℤ) * m 0 + (1493 : ℤ) * m 1 + (2540 : ℤ) *
    m 2 + m 3) % (4200 : ℤ))).toNat) = true := by
  refine s1_testBit_congr (s1CheckCertSetup_sound cert_809 pksChunks_809 dgsChunks_809 nDgs_809
    chk_809_setup hcov_809 hArith hComb m hgp) ?_
  have hr0 : s1EvalLin4 (0, 1, 1, 0) m = m 1 + m 2 := by simp only [s1EvalLin4]; ring
  have hr1 : s1EvalLin4 (1844, 1493, 2540, 1) m = (1844 : ℤ) * m 0 + (1493 : ℤ) * m 1 + (2540 : ℤ)
    * m 2 + m 3 := by
    simp only [s1EvalLin4]; ring
  have hlin : cert_809.linRows = [(0, 1, 1, 0), (1844, 1493, 2540, 1)] := rfl
  have hord : cert_809.orders = [2, 4200] := rfl
  rw [s1EvalCodeZ, hlin, hord]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
    List.foldl_nil, Nat.cast_ofNat, zero_mul, zero_add, hr0, hr1]

theorem hcov_977 :
    ∀ x < 977, ∃ y : Nat,
      let want := if cert_977.isP2 then
        ((s1UnpackBits cert_977.wantChunks).take cert_977.p).getD x true
        else true
      let bst := s1BuildBST (s1Unpack48 cert_977.nBst pksChunks_977)
      let bstDgs := if cert_977.isP2 then
        s1BuildBST (s1Unpack48 nDgs_977 dgsChunks_977) else .nil
      sieve45CheckM1One cert_977.p cert_977.r cert_977.inv5 want
        (if want then bst else bstDgs) x y = true := by
  intro x hx
  by_cases h0 : x < 420
  · exact s1CheckXSlice_sound cert_977 pksChunks_977 dgsChunks_977
      nDgs_977 0 420 chk_977_x0 x (Nat.zero_le _) h0
  by_cases h1 : x < 840
  · exact s1CheckXSlice_sound cert_977 pksChunks_977 dgsChunks_977
      nDgs_977 420 420 chk_977_x1 x (Nat.le_of_not_lt h0) (by omega)
  exact s1CheckXSlice_sound cert_977 pksChunks_977 dgsChunks_977
    nDgs_977 840 137 chk_977_x2 x (Nat.le_of_not_lt h1) (by omega)

set_option linter.style.longLine false in
theorem hp_977 (hArith : Sieve45AllArithSound) (hComb : Sieve45CombSound)
    (m : Fin 4 → ℤ) (hgp : Sieve45ValidAtGoodPrimes m) :
    Nat.testBit
    0xb4c51188928621401c784441a0420ec200600702a0026111d49201462884c48001012808250d200140729840843282842c800651870601c78810220ca40ad4310320032412100c140821028a1400b0000508945100010700000c3a081811b4820c0d4ac3c220d08880314004050478008220c0220011004610a0308b12002060a3ccb6012550004884680400c2806e494830cc0386004480066a33146566a90013c1131420900312d811c408c1100404510f60084021811110a005070e
    ((((m 2) % (6 : ℤ)) * (252 : ℤ) + (((164 : ℤ) * m 0 + (55 : ℤ) * m 1 + (25 : ℤ) * m 2 + (249 :
    ℤ) * m 3) % (252 : ℤ))).toNat) = true := by
  refine s1_testBit_congr (s1CheckCertSetup_sound cert_977 pksChunks_977 dgsChunks_977 nDgs_977
    chk_977_setup hcov_977 hArith hComb m hgp) ?_
  have hr0 : s1EvalLin4 (0, 0, 1, 0) m = m 2 := by simp only [s1EvalLin4]; ring
  have hr1 : s1EvalLin4 (164, 55, 25, 249) m = (164 : ℤ) * m 0 + (55 : ℤ) * m 1 + (25 : ℤ) * m 2 +
    (249 : ℤ) * m 3 := by
    simp only [s1EvalLin4]; ring
  have hlin : cert_977.linRows = [(0, 0, 1, 0), (164, 55, 25, 249)] := rfl
  have hord : cert_977.orders = [6, 252] := rfl
  rw [s1EvalCodeZ, hlin, hord]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
    List.foldl_nil, Nat.cast_ofNat, zero_mul, zero_add, hr0, hr1]

end SingmastersConjecture
