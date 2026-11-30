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

/-!
# Integral Basis and Discriminant of `K45`

Proves `integralClosure ℤ K45 = ZTheta45` and `NumberField.discr K45 = 848569`.
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
/-- Proves `integralClosure ℤ K45 = ZTheta45` and `NumberField.discr K45 = 848569`. -/
theorem quintic_integral_basis_and_discr [Fact (Irreducible (polyF45 ℚ))] :
    integralClosure ℤ K45 = ZTheta45 ∧ NumberField.discr K45 = 848569 :=
by
  let Tmat : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of fun i j =>
    match i.1 + j.1 with
    | 0 => 5 | 1 => 0 | 2 => 10 | 3 => 0 | 4 => 34
    | 5 => -25 | 6 => 130 | 7 => -175 | _ => 514
  have hTmat_det : Tmat.det = 848569 := by
    let L : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of fun i j =>
      match i.1, j.1 with
      | 0, 0 => 1 | 1, 1 => 1 | 2, 0 => 2 | 2, 2 => 1
      | 3, 1 => 17 / 5 | 3, 2 => -25 / 14 | 3, 3 => 1
      | 4, 0 => 34 / 5 | 4, 1 => -5 / 2 | 4, 2 => 31 / 7 | 4, 3 => -50 / 73 | 4, 4 => 1
      | _, _ => 0
    let U : Matrix (Fin 5) (Fin 5) ℚ := Matrix.of fun i j =>
      match i.1, j.1 with
      | 0, 0 => 5 | 0, 2 => 10 | 0, 4 => 34
      | 1, 1 => 10 | 1, 3 => 34 | 1, 4 => -25
      | 2, 2 => 14 | 2, 3 => -25 | 2, 4 => 62
      | 3, 3 => -2117 / 70 | 3, 4 => 145 / 7
      | 4, 4 => -29261 / 730
      | _, _ => 0
    have hLU : Tmat = L * U := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_five]
      fin_cases i <;> fin_cases j <;>
        (dsimp only [Tmat, L, U, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two];
         norm_num)
    have hL_tri : L.BlockTriangular OrderDual.toDual := by
      intro i j hij
      rw [OrderDual.toDual_lt_toDual] at hij
      fin_cases i <;> fin_cases j <;>
        first | (exfalso; exact absurd hij (by decide)) | rfl
    have hU_tri : U.BlockTriangular id := by
      intro i j hij
      dsimp only [id] at hij
      fin_cases i <;> fin_cases j <;>
        first | (exfalso; exact absurd hij (by decide)) | rfl
    have hL_det : L.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular L hL_tri, Fin.prod_univ_five]
      change L ⟨0, by omega⟩ ⟨0, by omega⟩ * L ⟨1, by omega⟩ ⟨1, by omega⟩ *
        L ⟨2, by omega⟩ ⟨2, by omega⟩ * L ⟨3, by omega⟩ ⟨3, by omega⟩ *
        L ⟨4, by omega⟩ ⟨4, by omega⟩ = 1
      dsimp only [L, Matrix.of_apply]
      norm_num
    have hU_det : U.det = 848569 := by
      rw [Matrix.det_of_isUpperTriangular hU_tri, Fin.prod_univ_five]
      change U ⟨0, by omega⟩ ⟨0, by omega⟩ * U ⟨1, by omega⟩ ⟨1, by omega⟩ *
        U ⟨2, by omega⟩ ⟨2, by omega⟩ * U ⟨3, by omega⟩ ⟨3, by omega⟩ *
        U ⟨4, by omega⟩ ⟨4, by omega⟩ = 848569
      dsimp only [U, Matrix.of_apply]
      norm_num
    rw [hLU, Matrix.det_mul, hL_det, hU_det, one_mul]
  have hlowQ : (-(5 : Polynomial ℚ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5).natDegree < 5 := by
    compute_degree!
  have hdegQ : (polyF45 ℚ).natDegree = 5 := by
    have heqQ : polyF45 ℚ = Polynomial.X ^ 5 +
        (-(5 : Polynomial ℚ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5) := by
      simp only [polyF45]; ring
    rw [heqQ, Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_X_pow]; exact hlowQ), Polynomial.natDegree_X_pow]
  have hfQ_ne : polyF45 ℚ ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hdegQ; omega
  let pb := AdjoinRoot.powerBasis hfQ_ne
  have hdim : pb.dim = 5 := by rw [AdjoinRoot.powerBasis_dim, hdegQ]
  let b5 : Module.Basis (Fin 5) ℚ K45 := pb.basis.reindex (finCongr hdim)
  have hb5_apply : ∀ i : Fin 5, b5 i = theta45 ^ (i : ℕ) := by
    intro i
    simp only [b5, Module.Basis.reindex_apply, finCongr_symm, finCongr_apply,
      PowerBasis.basis_eq_pow, pb, AdjoinRoot.powerBasis_gen, theta45, Fin.val_cast]
  have hθ_root : theta45 ^ 5 - 5 * theta45 ^ 3 + 4 * theta45 + 5 = 0 := by
    have h : Polynomial.eval₂ (AdjoinRoot.of (polyF45 ℚ)) theta45
        (Polynomial.X ^ 5 - 5 * Polynomial.X ^ 3 + 4 * Polynomial.X + 5) = 0 :=
      AdjoinRoot.eval₂_root (polyF45 ℚ)
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat] at h
    exact h
  have hθ_int : IsIntegral ℤ theta45 := by
    refine ⟨polyF45 ℤ, ?_, ?_⟩
    · have hlowZ : (-(5 : Polynomial ℤ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5).natDegree < 5 :=
        by
        compute_degree!
      have heqZ : polyF45 ℤ = Polynomial.X ^ 5 +
          (-(5 : Polynomial ℤ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5) := by
        simp only [polyF45]; ring
      have hdegZ : (polyF45 ℤ).natDegree = 5 := by
        rw [heqZ, Polynomial.natDegree_add_eq_left_of_natDegree_lt
          (by rw [Polynomial.natDegree_X_pow]; exact hlowZ), Polynomial.natDegree_X_pow]
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hdegZ, heqZ, Polynomial.coeff_add,
        Polynomial.coeff_X_pow_self, Polynomial.coeff_eq_zero_of_natDegree_lt hlowZ, add_zero]
    · simpa [polyF45] using hθ_root
  have hθ_mem : theta45 ∈ integralClosure ℤ K45 := hθ_int
  have hrepr_eq : ∀ (x : K45) (v : Fin 5 → ℚ),
      x = v 0 • (1 : K45) + v 1 • theta45 + v 2 • theta45 ^ 2 +
          v 3 • theta45 ^ 3 + v 4 • theta45 ^ 4 →
      ∀ i : Fin 5, b5.repr x i = v i := by
    intro x v hx i
    have hsum : x = ∑ j : Fin 5, v j • b5 j := by
      rw [Fin.sum_univ_five]
      simp only [hb5_apply]
      change x = v 0 • theta45 ^ 0 + v 1 • theta45 ^ 1 + v 2 • theta45 ^ 2 +
        v 3 • theta45 ^ 3 + v 4 • theta45 ^ 4
      simpa only [pow_zero, pow_one] using hx
    rw [hsum]
    exact congrFun (b5.repr_sum_self v) i
  have hr_base : ∀ (j i : Fin 5), b5.repr (theta45 ^ (j : ℕ)) i = if j = i then 1 else 0 := by
    intro j i
    rw [← hb5_apply j, b5.repr_self, Finsupp.single_apply]
  have hr5 : ∀ i : Fin 5, b5.repr (theta45 ^ 5) i =
      match i.1 with | 0 => -5 | 1 => -4 | 2 => 0 | 3 => 5 | _ => 0 :=
    hrepr_eq _ _ (by
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
        show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl]
      simp only [Algebra.smul_def, map_neg, map_ofNat, map_zero]
      linear_combination hθ_root)
  have hr6 : ∀ i : Fin 5, b5.repr (theta45 ^ 6) i =
      match i.1 with | 0 => 0 | 1 => -5 | 2 => -4 | 3 => 0 | _ => 5 :=
    hrepr_eq _ _ (by
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
        show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl]
      simp only [Algebra.smul_def, map_neg, map_ofNat, map_zero]
      linear_combination theta45 * hθ_root)
  have hr7 : ∀ i : Fin 5, b5.repr (theta45 ^ 7) i =
      match i.1 with | 0 => -25 | 1 => -20 | 2 => -5 | 3 => 21 | _ => 0 :=
    hrepr_eq _ _ (by
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
        show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl]
      simp only [Algebra.smul_def, map_neg, map_ofNat, map_zero]
      linear_combination (theta45 ^ 2 + 5) * hθ_root)
  have hr8 : ∀ i : Fin 5, b5.repr (theta45 ^ 8) i =
      match i.1 with | 0 => 0 | 1 => -25 | 2 => -20 | 3 => -5 | _ => 21 :=
    hrepr_eq _ _ (by
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
        show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl]
      simp only [Algebra.smul_def, map_neg, map_ofNat, map_zero]
      linear_combination (theta45 ^ 3 + 5 * theta45) * hθ_root)
  have htr_pow : ∀ k : ℕ, Algebra.trace ℚ K45 (theta45 ^ k) =
      ∑ i : Fin 5, b5.repr (theta45 ^ (k + (i : ℕ))) i := by
    intro k
    rw [Algebra.trace_eq_matrix_trace b5, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, hb5_apply, ← pow_add]
  have hs0 : Algebra.trace ℚ K45 (theta45 ^ 0) = 5 := by
    rw [htr_pow 0, Fin.sum_univ_five]
    change b5.repr (theta45 ^ (0 : Fin 5).val) 0 + b5.repr (theta45 ^ (1 : Fin 5).val) 1 +
      b5.repr (theta45 ^ (2 : Fin 5).val) 2 + b5.repr (theta45 ^ (3 : Fin 5).val) 3 +
      b5.repr (theta45 ^ (4 : Fin 5).val) 4 = 5
    rw [hr_base 0 0, hr_base 1 1, hr_base 2 2, hr_base 3 3, hr_base 4 4]
    norm_num
  have hs1 : Algebra.trace ℚ K45 (theta45 ^ 1) = 0 := by
    rw [htr_pow 1, Fin.sum_univ_five]
    change b5.repr (theta45 ^ (1 : Fin 5).val) 0 + b5.repr (theta45 ^ (2 : Fin 5).val) 1 +
      b5.repr (theta45 ^ (3 : Fin 5).val) 2 + b5.repr (theta45 ^ (4 : Fin 5).val) 3 +
      b5.repr (theta45 ^ 5) 4 = 0
    rw [hr_base 1 0, hr_base 2 1, hr_base 3 2, hr_base 4 3, hr5 4]
    simp only [show ((4 : Fin 5) : ℕ) = 4 from rfl, Fin.reduceEq, ↓reduceIte]
    norm_num
  have hs2 : Algebra.trace ℚ K45 (theta45 ^ 2) = 10 := by
    rw [htr_pow 2, Fin.sum_univ_five]
    change b5.repr (theta45 ^ (2 : Fin 5).val) 0 + b5.repr (theta45 ^ (3 : Fin 5).val) 1 +
      b5.repr (theta45 ^ (4 : Fin 5).val) 2 + b5.repr (theta45 ^ 5) 3 +
      b5.repr (theta45 ^ 6) 4 = 10
    rw [hr_base 2 0, hr_base 3 1, hr_base 4 2, hr5 3, hr6 4]
    simp only [show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl,
      Fin.reduceEq, ↓reduceIte]
    norm_num
  have hs3 : Algebra.trace ℚ K45 (theta45 ^ 3) = 0 := by
    rw [htr_pow 3, Fin.sum_univ_five]
    change b5.repr (theta45 ^ (3 : Fin 5).val) 0 + b5.repr (theta45 ^ (4 : Fin 5).val) 1 +
      b5.repr (theta45 ^ 5) 2 + b5.repr (theta45 ^ 6) 3 +
      b5.repr (theta45 ^ 7) 4 = 0
    rw [hr_base 3 0, hr_base 4 1, hr5 2, hr6 3, hr7 4]
    simp only [Fin.val_two, show ((3 : Fin 5) : ℕ) = 3 from rfl,
      show ((4 : Fin 5) : ℕ) = 4 from rfl, Fin.reduceEq, ↓reduceIte]
    norm_num
  have hs4 : Algebra.trace ℚ K45 (theta45 ^ 4) = 34 := by
    rw [htr_pow 4, Fin.sum_univ_five]
    change b5.repr (theta45 ^ (4 : Fin 5).val) 0 + b5.repr (theta45 ^ 5) 1 +
      b5.repr (theta45 ^ 6) 2 + b5.repr (theta45 ^ 7) 3 +
      b5.repr (theta45 ^ 8) 4 = 34
    rw [hr_base 4 0, hr5 1, hr6 2, hr7 3, hr8 4]
    simp only [Fin.val_one, Fin.val_two, show ((3 : Fin 5) : ℕ) = 3 from rfl,
      show ((4 : Fin 5) : ℕ) = 4 from rfl, Fin.reduceEq, ↓reduceIte]
    norm_num
  have htr_rec : ∀ m : ℕ, Algebra.trace ℚ K45 (theta45 ^ (m + 5)) =
      5 * Algebra.trace ℚ K45 (theta45 ^ (m + 3)) -
      4 * Algebra.trace ℚ K45 (theta45 ^ (m + 1)) -
      5 * Algebra.trace ℚ K45 (theta45 ^ m) := by
    intro m
    have hpow : theta45 ^ (m + 5) =
        (5 : ℚ) • theta45 ^ (m + 3) - (4 : ℚ) • theta45 ^ (m + 1) - (5 : ℚ) • theta45 ^ m := by
      simp only [Algebra.smul_def, map_ofNat]
      linear_combination theta45 ^ m * hθ_root
    rw [hpow, map_sub, map_sub, map_smul, map_smul, map_smul]
    simp only [smul_eq_mul]
  have hs5 : Algebra.trace ℚ K45 (theta45 ^ 5) = -25 := by
    rw [show (5 : ℕ) = 0 + 5 from rfl, htr_rec 0, hs3, hs1, hs0]; norm_num
  have hs6 : Algebra.trace ℚ K45 (theta45 ^ 6) = 130 := by
    rw [show (6 : ℕ) = 1 + 5 from rfl, htr_rec 1, hs4, hs2, hs1]; norm_num
  have hs7 : Algebra.trace ℚ K45 (theta45 ^ 7) = -175 := by
    rw [show (7 : ℕ) = 2 + 5 from rfl, htr_rec 2, hs5, hs3, hs2]; norm_num
  have hs8 : Algebra.trace ℚ K45 (theta45 ^ 8) = 514 := by
    rw [show (8 : ℕ) = 3 + 5 from rfl, htr_rec 3, hs6, hs4, hs3]; norm_num
  have htr_tab : ∀ n : ℕ, n ≤ 8 → Algebra.trace ℚ K45 (theta45 ^ n) =
      match n with
      | 0 => 5 | 1 => 0 | 2 => 10 | 3 => 0 | 4 => 34
      | 5 => -25 | 6 => 130 | 7 => -175 | _ => 514 := by
    intro n hn
    interval_cases n
    · exact hs0
    · exact hs1
    · exact hs2
    · exact hs3
    · exact hs4
    · exact hs5
    · exact hs6
    · exact hs7
    · exact hs8
  have hTmat : Algebra.traceMatrix ℚ (fun i : Fin 5 => theta45 ^ (i : ℕ)) = Tmat := by
    ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, ← pow_add,
      htr_tab ((i : ℕ) + (j : ℕ)) (by omega)]
    rfl
  have h_discr_pb : Algebra.discr ℚ (fun i : Fin 5 => theta45 ^ (i : ℕ)) = 848569 := by
    rw [Algebra.discr_def, hTmat, hTmat_det]
  have hZTheta_le : ZTheta45 ≤ integralClosure ℤ K45 := by
    rw [ZTheta45, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact hθ_mem
  have hS_shift : ∀ z : K45, (∀ i : Fin 5, ∃ m : ℤ, (m : ℚ) = b5.repr z i) →
      ∀ i : Fin 5, ∃ m : ℤ, (m : ℚ) = b5.repr (theta45 * z) i := by
    intro z hz
    choose m hm using hz
    have hz_eq : z = (m 0 : ℚ) • (1 : K45) + (m 1 : ℚ) • theta45 + (m 2 : ℚ) • theta45 ^ 2 +
        (m 3 : ℚ) • theta45 ^ 3 + (m 4 : ℚ) • theta45 ^ 4 := by
      have hsum := (b5.sum_repr z).symm
      rw [Fin.sum_univ_five] at hsum
      simp only [hb5_apply, ← hm] at hsum
      change z = (m 0 : ℚ) • theta45 ^ 0 + (m 1 : ℚ) • theta45 ^ 1 + (m 2 : ℚ) • theta45 ^ 2 +
        (m 3 : ℚ) • theta45 ^ 3 + (m 4 : ℚ) • theta45 ^ 4 at hsum
      simpa only [pow_zero, pow_one] using hsum
    let v : Fin 5 → ℤ := fun i =>
      match i.1 with
      | 0 => -5 * m 4 | 1 => m 0 - 4 * m 4 | 2 => m 1 | 3 => m 2 + 5 * m 4 | _ => m 3
    have htz : theta45 * z = (v 0 : ℚ) • (1 : K45) + (v 1 : ℚ) • theta45 +
        (v 2 : ℚ) • theta45 ^ 2 + (v 3 : ℚ) • theta45 ^ 3 + (v 4 : ℚ) • theta45 ^ 4 := by
      rw [hz_eq]
      dsimp only [v]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
        show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl]
      simp only [Algebra.smul_def, map_intCast]
      push_cast
      linear_combination (m 4 : K45) * hθ_root
    intro i
    exact ⟨v i, (hrepr_eq (theta45 * z) (fun j => (v j : ℚ)) htz i).symm⟩
  have hS_pow_shift : ∀ (n : ℕ) (z : K45), (∀ i : Fin 5, ∃ m : ℤ, (m : ℚ) = b5.repr z i) →
      ∀ i : Fin 5, ∃ m : ℤ, (m : ℚ) = b5.repr (theta45 ^ n * z) i := by
    intro n
    induction n with
    | zero => intro z hz; simpa using hz
    | succ n ih =>
      intro z hz
      rw [pow_succ', mul_assoc]
      exact hS_shift _ (ih z hz)
  have hS_add : ∀ x y : K45, (∀ i : Fin 5, ∃ m : ℤ, (m : ℚ) = b5.repr x i) →
      (∀ i : Fin 5, ∃ m : ℤ, (m : ℚ) = b5.repr y i) →
      ∀ i : Fin 5, ∃ m : ℤ, (m : ℚ) = b5.repr (x + y) i := by
    intro x y hx hy i
    rcases hx i with ⟨mx, hmx⟩
    rcases hy i with ⟨my, hmy⟩
    refine ⟨mx + my, ?_⟩
    rw [map_add, Finsupp.add_apply, ← hmx, ← hmy, Int.cast_add]
  have hS_zsmul : ∀ (c : ℤ) (x : K45), (∀ i : Fin 5, ∃ m : ℤ, (m : ℚ) = b5.repr x i) →
      ∀ i : Fin 5, ∃ m : ℤ, (m : ℚ) = b5.repr ((c : ℚ) • x) i := by
    intro c x hx i
    rcases hx i with ⟨mx, hmx⟩
    refine ⟨c * mx, ?_⟩
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ← hmx, Int.cast_mul]
  let S_alg : Subalgebra ℤ K45 :=
    { carrier := {x : K45 | ∀ i : Fin 5, ∃ m : ℤ, (m : ℚ) = b5.repr x i}
      add_mem' := fun hx hy => hS_add _ _ hx hy
      mul_mem' := fun {x y} hx hy => by
        choose m hm using hx
        have hxy : x * y = ∑ j : Fin 5, (m j : ℚ) • (theta45 ^ (j : ℕ) * y) := by
          have hx_eq : x = ∑ j : Fin 5, (m j : ℚ) • theta45 ^ (j : ℕ) := by
            have hsum := (b5.sum_repr x).symm
            simpa only [hb5_apply, ← hm] using hsum
          rw [hx_eq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [smul_mul_assoc]
        rw [hxy, Fin.sum_univ_five]
        refine hS_add _ _ (hS_add _ _ (hS_add _ _ (hS_add _ _ ?_ ?_) ?_) ?_) ?_ <;>
          exact hS_zsmul _ _ (hS_pow_shift _ y hy)
      algebraMap_mem' := fun r i => by
        have h1 : algebraMap ℤ K45 r = (r : ℚ) • b5 0 := by
          rw [hb5_apply, Fin.val_zero, pow_zero, Algebra.smul_def, mul_one,
            eq_intCast, map_intCast]
        rw [h1, map_smul, b5.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
        by_cases hi : (0 : Fin 5) = i
        · exact ⟨r, by simp [hi]⟩
        · exact ⟨0, by simp [hi]⟩ }
  have hZTheta_iff : ∀ x : K45, x ∈ ZTheta45 ↔ ∀ i : Fin 5, ∃ m : ℤ, (m : ℚ) = b5.repr x i := by
    intro x
    constructor
    · intro hx
      have hle : ZTheta45 ≤ S_alg := by
        rw [ZTheta45, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
        intro i
        have h1 : theta45 = b5 1 := by rw [hb5_apply]; simp
        rw [h1, b5.repr_self, Finsupp.single_apply]
        by_cases hi : (1 : Fin 5) = i
        · exact ⟨1, by simp [hi]⟩
        · exact ⟨0, by simp [hi]⟩
      exact hle hx
    · intro hx
      choose m hm using hx
      have hx_eq : x = ∑ i : Fin 5, m i • theta45 ^ (i : ℕ) := by
        have hsum := (b5.sum_repr x).symm
        rw [hsum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hm i, hb5_apply, Int.cast_smul_eq_zsmul ℚ]
      rw [hx_eq]
      refine sum_mem fun i _ => ?_
      refine zsmul_mem (pow_mem ?_ _) _
      exact Algebra.subset_adjoin (Set.mem_singleton theta45)
  have h_prime_eq_29 : ∀ (p : ℕ), p.Prime → ∀ (a : Fin 5 → ℤ),
      (∃ k : Fin 5, ¬ ((p : ℤ) ∣ a k)) →
      (∑ i : Fin 5, ((a i : ℚ) / (p : ℚ)) • theta45 ^ (i : ℕ)) ∈ integralClosure ℤ K45 →
      p = 29 := by
    intro p hp a ⟨k, hk⟩ hy
    let c : Fin 5 → ℚ := fun j => (a j : ℚ) / (p : ℚ)
    let P : Matrix (Fin 5) (Fin 5) ℚ := (1 : Matrix (Fin 5) (Fin 5) ℚ).updateRow k c
    have hc_eq : c = ∑ r : Fin 5, c r • (1 : Matrix (Fin 5) (Fin 5) ℚ) r := by
      ext j
      simp [Matrix.one_apply]
    have hP_det : P.det = c k := by
      change ((1 : Matrix (Fin 5) (Fin 5) ℚ).updateRow k c).det = c k
      conv_lhs => rw [hc_eq]
      rw [Matrix.det_updateRow_sum, Matrix.det_one, smul_eq_mul, mul_one]
    let b' : Fin 5 → K45 :=
      (P.map (algebraMap ℚ K45)).mulVec (fun i : Fin 5 => theta45 ^ (i : ℕ))
    have hb'_int : ∀ i : Fin 5, IsIntegral ℤ (b' i) := by
      intro i
      have hbi : b' i = ∑ j : Fin 5, P i j • theta45 ^ (j : ℕ) := by
        simp only [b', Matrix.mulVec, dotProduct, Matrix.map_apply, Algebra.smul_def]
      rw [hbi]
      by_cases hik : i = k
      · subst hik
        have hrow : (∑ j : Fin 5, P i j • theta45 ^ (j : ℕ)) =
            ∑ j : Fin 5, c j • theta45 ^ (j : ℕ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [P, Matrix.updateRow_self]
        rw [hrow]
        exact hy
      · have hrow : (∑ j : Fin 5, P i j • theta45 ^ (j : ℕ)) = theta45 ^ (i : ℕ) := by
          have : ∀ j : Fin 5, P i j • theta45 ^ (j : ℕ) =
              if i = j then theta45 ^ (j : ℕ) else 0 := by
            intro j
            simp only [P, Matrix.updateRow_ne hik, Matrix.one_apply]
            split_ifs <;> simp
          simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [hrow]
        exact hθ_int.pow (i : ℕ)
    have hdiscr_scale : Algebra.discr ℚ b' = (c k) ^ 2 * 848569 := by
      rw [Algebra.discr_of_matrix_mulVec, hP_det, h_discr_pb]
    have hM_ex : ∀ i j : Fin 5, ∃ m : ℤ, (m : ℚ) = Algebra.traceMatrix ℚ b' i j := by
      intro i j
      rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
      have hint : IsIntegral ℤ (Algebra.trace ℚ K45 (b' i * b' j)) :=
        Algebra.isIntegral_trace ((hb'_int i).mul (hb'_int j))
      simpa using (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hint
    choose Mfun hM using hM_ex
    let M : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of Mfun
    have hTM : Algebra.traceMatrix ℚ b' = (Int.castRingHom ℚ).mapMatrix M := by
      ext i j
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]
      exact (hM i j).symm
    have hdiscr_int : Algebra.discr ℚ b' = (M.det : ℚ) := by
      rw [Algebra.discr_def, hTM, ← RingHom.map_det, Int.coe_castRingHom]
    have hpQ_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have heqQ : (((p : ℤ) ^ 2 * M.det : ℤ) : ℚ) = (((a k) ^ 2 * 848569 : ℤ) : ℚ) := by
      have h1 : (M.det : ℚ) = ((a k : ℚ) / (p : ℚ)) ^ 2 * 848569 := by
        rw [← hdiscr_int, hdiscr_scale]
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
      rw [h1, div_pow]
      have hp2Q : (p : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hpQ_ne
      calc (p : ℚ) ^ 2 * ((a k : ℚ) ^ 2 / (p : ℚ) ^ 2 * 848569)
          = ((p : ℚ) ^ 2 * ((a k : ℚ) ^ 2 / (p : ℚ) ^ 2)) * 848569 := by ring
        _ = (a k : ℚ) ^ 2 * 848569 := by rw [mul_div_cancel₀ _ hp2Q]
    have heqZ : (p : ℤ) ^ 2 * M.det = (a k) ^ 2 * 848569 := Int.cast_injective heqQ
    have hp_dvd1 : (p : ℤ) ∣ 848569 := by
      have h1 : (p : ℤ) ∣ a k * (a k * 848569) :=
        ⟨(p : ℤ) * M.det, by linear_combination -heqZ⟩
      rcases Int.Prime.dvd_mul' hp h1 with h | h
      · exact absurd h hk
      · rcases Int.Prime.dvd_mul' hp h with h' | h'
        · exact absurd h' hk
        · exact h'
    rcases hp_dvd1 with ⟨D1, hD1⟩
    have hpZ_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
    have heqZ1 : (p : ℤ) * M.det = (a k) ^ 2 * D1 := by
      apply mul_left_cancel₀ hpZ_ne
      linear_combination heqZ + (a k) ^ 2 * hD1
    have hp_dvd2 : (p : ℤ) ∣ D1 := by
      have h1 : (p : ℤ) ∣ a k * (a k * D1) :=
        ⟨M.det, by linear_combination -heqZ1⟩
      rcases Int.Prime.dvd_mul' hp h1 with h | h
      · exact absurd h hk
      · rcases Int.Prime.dvd_mul' hp h with h' | h'
        · exact absurd h' hk
        · exact h'
    rcases hp_dvd2 with ⟨D2, hD2⟩
    have hp2_dvdZ : (((p ^ 2 : ℕ) : ℤ)) ∣ ((848569 : ℕ) : ℤ) := by
      refine ⟨D2, ?_⟩
      push_cast
      linear_combination hD1 + (p : ℤ) * hD2
    have hp2_dvd : p ^ 2 ∣ 848569 := Int.natCast_dvd_natCast.mp hp2_dvdZ
    have hp_dvd_nat : p ∣ 29 * (29 * 1009) := by
      have : p ∣ p ^ 2 := ⟨p, by ring⟩
      exact this.trans hp2_dvd
    have h29p : Nat.Prime 29 := by norm_num
    have h1009p : Nat.Prime 1009 := by norm_num
    rcases hp.dvd_mul.mp hp_dvd_nat with h29 | hrest
    · exact (Nat.prime_dvd_prime_iff_eq hp h29p).mp h29
    · rcases hp.dvd_mul.mp hrest with h29 | h1009
      · exact (Nat.prime_dvd_prime_iff_eq hp h29p).mp h29
      · have hp1009 : p = 1009 := (Nat.prime_dvd_prime_iff_eq hp h1009p).mp h1009
        rw [hp1009] at hp2_dvd
        have hle := Nat.le_of_dvd (by norm_num) hp2_dvd
        omega
  have h_no_29 : ∀ (a : Fin 5 → ℤ),
      (∃ k : Fin 5, ¬ ((29 : ℤ) ∣ a k)) →
      (∑ i : Fin 5, ((a i : ℚ) / 29) • theta45 ^ (i : ℕ)) ∉ integralClosure ℤ K45 := by
    intro a ⟨k, hk⟩ hy
    let y : K45 := ∑ i : Fin 5, ((a i : ℚ) / 29) • theta45 ^ (i : ℕ)
    have htr_int : ∀ j : ℕ, ∃ t : ℤ, (t : ℚ) = Algebra.trace ℚ K45 (y * theta45 ^ j) := by
      intro j
      have hint : IsIntegral ℤ (Algebra.trace ℚ K45 (y * theta45 ^ j)) :=
        Algebra.isIntegral_trace (IsIntegral.mul hy (hθ_int.pow j))
      simpa using (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hint
    rcases htr_int 0 with ⟨t0, ht0⟩
    rcases htr_int 1 with ⟨t1, ht1⟩
    rcases htr_int 2 with ⟨t2, ht2⟩
    have htr_y_mul : ∀ j : ℕ, Algebra.trace ℚ K45 (y * theta45 ^ j) =
        ∑ i : Fin 5, ((a i : ℚ) / 29) * Algebra.trace ℚ K45 (theta45 ^ ((i : ℕ) + j)) := by
      intro j
      simp only [y, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, map_smul, smul_eq_mul, ← pow_add]
    have heq0 : 5 * a 0 + 10 * a 2 + 34 * a 4 = 29 * t0 := by
      rw [htr_y_mul 0, Fin.sum_univ_five] at ht0
      change (t0 : ℚ) = ((a 0 : ℚ) / 29) * Algebra.trace ℚ K45 (theta45 ^ 0) +
        ((a 1 : ℚ) / 29) * Algebra.trace ℚ K45 (theta45 ^ 1) +
        ((a 2 : ℚ) / 29) * Algebra.trace ℚ K45 (theta45 ^ 2) +
        ((a 3 : ℚ) / 29) * Algebra.trace ℚ K45 (theta45 ^ 3) +
        ((a 4 : ℚ) / 29) * Algebra.trace ℚ K45 (theta45 ^ 4) at ht0
      rw [hs0, hs1, hs2, hs3, hs4] at ht0
      have hQ : ((5 * a 0 + 10 * a 2 + 34 * a 4 : ℤ) : ℚ) = ((29 * t0 : ℤ) : ℚ) := by
        push_cast; linarith only [ht0]
      exact Int.cast_injective hQ
    have heq1 : 10 * a 1 + 34 * a 3 - 25 * a 4 = 29 * t1 := by
      rw [htr_y_mul 1, Fin.sum_univ_five] at ht1
      change (t1 : ℚ) = ((a 0 : ℚ) / 29) * Algebra.trace ℚ K45 (theta45 ^ 1) +
        ((a 1 : ℚ) / 29) * Algebra.trace ℚ K45 (theta45 ^ 2) +
        ((a 2 : ℚ) / 29) * Algebra.trace ℚ K45 (theta45 ^ 3) +
        ((a 3 : ℚ) / 29) * Algebra.trace ℚ K45 (theta45 ^ 4) +
        ((a 4 : ℚ) / 29) * Algebra.trace ℚ K45 (theta45 ^ 5) at ht1
      rw [hs1, hs2, hs3, hs4, hs5] at ht1
      have hQ : ((10 * a 1 + 34 * a 3 - 25 * a 4 : ℤ) : ℚ) = ((29 * t1 : ℤ) : ℚ) := by
        push_cast; linarith only [ht1]
      exact Int.cast_injective hQ
    have heq2 : 10 * a 0 + 34 * a 2 - 25 * a 3 + 130 * a 4 = 29 * t2 := by
      rw [htr_y_mul 2, Fin.sum_univ_five] at ht2
      change (t2 : ℚ) = ((a 0 : ℚ) / 29) * Algebra.trace ℚ K45 (theta45 ^ 2) +
        ((a 1 : ℚ) / 29) * Algebra.trace ℚ K45 (theta45 ^ 3) +
        ((a 2 : ℚ) / 29) * Algebra.trace ℚ K45 (theta45 ^ 4) +
        ((a 3 : ℚ) / 29) * Algebra.trace ℚ K45 (theta45 ^ 5) +
        ((a 4 : ℚ) / 29) * Algebra.trace ℚ K45 (theta45 ^ 6) at ht2
      rw [hs2, hs3, hs4, hs5, hs6] at ht2
      have hQ : ((10 * a 0 + 34 * a 2 - 25 * a 3 + 130 * a 4 : ℤ) : ℚ) = ((29 * t2 : ℤ) : ℚ) := by
        push_cast; linarith only [ht2]
      exact Int.cast_injective hQ
    let q0 : ℤ := -2 * t0 + 4 * t2 - a 0 - 4 * a 2 + 3 * a 3 - 16 * a 4
    let q1 : ℤ := 3 * t1 - a 1 - 4 * a 3 + 2 * a 4
    let q2 : ℤ := 4 * t0 - 2 * t2 + a 2 - 2 * a 3 + 4 * a 4
    have ha0 : a 0 = 13 * a 3 + 12 * a 4 + 29 * q0 := by
      simp only [q0]; linear_combination -2 * heq0 + 4 * heq2
    have ha1 : a 1 = 14 * a 3 + 17 * a 4 + 29 * q1 := by
      simp only [q1]; linear_combination 3 * heq1
    have ha2 : a 2 = 8 * a 3 + 8 * a 4 + 29 * q2 := by
      simp only [q2]; linear_combination 4 * heq0 - 2 * heq2
    have hnot_both : ¬ ((29 : ℤ) ∣ a 3 ∧ (29 : ℤ) ∣ a 4) := by
      rintro ⟨⟨u3, hu3⟩, ⟨u4, hu4⟩⟩
      apply hk
      fin_cases k
      · change (29 : ℤ) ∣ a 0
        exact ⟨13 * u3 + 12 * u4 + q0, by linear_combination ha0 + 13 * hu3 + 12 * hu4⟩
      · change (29 : ℤ) ∣ a 1
        exact ⟨14 * u3 + 17 * u4 + q1, by linear_combination ha1 + 14 * hu3 + 17 * hu4⟩
      · change (29 : ℤ) ∣ a 2
        exact ⟨8 * u3 + 8 * u4 + q2, by linear_combination ha2 + 8 * hu3 + 8 * hu4⟩
      · change (29 : ℤ) ∣ a 3
        exact ⟨u3, hu3⟩
      · change (29 : ℤ) ∣ a 4
        exact ⟨u4, hu4⟩
    let c1 : ℤ := a 4
    let c0 : ℤ := a 3 - 8 * a 4
    let zker : K45 := (q0 + a 3 - 4 * a 4) • (1 : K45) +
      (q1 + 2 * a 3 - 11 * a 4) • theta45 + (q2 + 4 * a 4) • theta45 ^ 2
    have hzker_mem : zker ∈ integralClosure ℤ K45 :=
      add_mem (add_mem (zsmul_mem (one_mem _) _) (zsmul_mem hθ_mem _))
        (zsmul_mem (pow_mem hθ_mem 2) _)
    let y1 : K45 := y - zker
    have hy1_mem : y1 ∈ integralClosure ℤ K45 := sub_mem hy hzker_mem
    have h29_cancel : ∀ x z : K45, (29 : ℚ) • x = z → x = ((1 : ℚ) / 29) • z := by
      intro x z h
      rw [← h, smul_smul]
      norm_num
    have h29y : (29 : ℚ) • y = (a 0 : K45) * 1 + (a 1 : K45) * theta45 +
        (a 2 : K45) * theta45 ^ 2 + (a 3 : K45) * theta45 ^ 3 + (a 4 : K45) * theta45 ^ 4 := by
      have hsum : (29 : ℚ) • y = ∑ i : Fin 5, (a i : ℚ) • theta45 ^ (i : ℕ) := by
        simp only [y, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, mul_div_cancel₀ _ (by norm_num : (29 : ℚ) ≠ 0)]
      rw [hsum, Fin.sum_univ_five]
      simp only [Algebra.smul_def, map_intCast]
      change (a 0 : K45) * theta45 ^ 0 + (a 1 : K45) * theta45 ^ 1 + (a 2 : K45) * theta45 ^ 2 +
        (a 3 : K45) * theta45 ^ 3 + (a 4 : K45) * theta45 ^ 4 = _
      rw [pow_zero, pow_one]
    have hy1_eq : y1 = ((1 : ℚ) / 29) •
        (((c0 : K45) + (c1 : K45) * theta45) * (theta45 - 4) * (theta45 ^ 2 + 12 * theta45 + 4)) :=
          by
      apply h29_cancel
      have ha0K : (a 0 : K45) = 13 * (a 3 : K45) + 12 * (a 4 : K45) + 29 * (q0 : K45) := by
        exact_mod_cast ha0
      have ha1K : (a 1 : K45) = 14 * (a 3 : K45) + 17 * (a 4 : K45) + 29 * (q1 : K45) := by
        exact_mod_cast ha1
      have ha2K : (a 2 : K45) = 8 * (a 3 : K45) + 8 * (a 4 : K45) + 29 * (q2 : K45) := by
        exact_mod_cast ha2
      have hc0K : (c0 : K45) = (a 3 : K45) - 8 * (a 4 : K45) := by
        simp only [c0]; push_cast; ring
      have hc1K : (c1 : K45) = (a 4 : K45) := rfl
      rw [show y1 = y - zker from rfl, smul_sub, h29y]
      simp only [zker, Algebra.smul_def, eq_intCast, map_ofNat]
      rw [ha0K, ha1K, ha2K, hc0K, hc1K]
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      ring
    let W : K45 := (theta45 - 4) ^ 2 * (theta45 ^ 2 + 12 * theta45 + 4)
    let h29 : K45 := 3 * theta45 ^ 3 - 16 * theta45 ^ 2 + 20 * theta45 + 9
    have hW_mem : W ∈ integralClosure ℤ K45 := by
      have hsub : theta45 - 4 ∈ integralClosure ℤ K45 :=
        sub_mem hθ_mem (natCast_mem _ 4)
      have hq : theta45 ^ 2 + 12 * theta45 + 4 ∈ integralClosure ℤ K45 :=
        add_mem (add_mem (pow_mem hθ_mem 2) (mul_mem (natCast_mem _ 12) hθ_mem))
          (natCast_mem _ 4)
      exact mul_mem (pow_mem hsub 2) hq
    have hh29_mem : h29 ∈ integralClosure ℤ K45 :=
      add_mem (add_mem (sub_mem (mul_mem (natCast_mem _ 3) (pow_mem hθ_mem 3))
        (mul_mem (natCast_mem _ 16) (pow_mem hθ_mem 2)))
        (mul_mem (natCast_mem _ 20) hθ_mem)) (natCast_mem _ 9)
    have h_pow3 : (theta45 - 4) ^ 3 * (theta45 ^ 2 + 12 * theta45 + 4) = -29 * h29 := by
      simp only [h29]; linear_combination hθ_root
    have hex_c : ∃ c : ℤ, ¬ ((29 : ℤ) ∣ c) ∧ ((c : ℚ) / 29) • W ∈ integralClosure ℤ K45 := by
      by_cases hdiv : (29 : ℤ) ∣ (c0 + 4 * c1)
      · rcases hdiv with ⟨r, hr⟩
        have hc1_ndvd : ¬ ((29 : ℤ) ∣ c1) := by
          intro ⟨u4, hu4⟩
          apply hnot_both
          refine ⟨⟨r - 4 * u4 + 8 * u4, ?_⟩, ⟨u4, hu4⟩⟩
          have : a 3 = c0 + 8 * c1 := by simp only [c0, c1]; ring
          linear_combination this + hr + 4 * hu4
        refine ⟨c1, hc1_ndvd, ?_⟩
        have hmem : y1 - r • ((theta45 - 4) * (theta45 ^ 2 + 12 * theta45 + 4)) ∈
            integralClosure ℤ K45 := by
          have hfac : (theta45 - 4) * (theta45 ^ 2 + 12 * theta45 + 4) ∈ integralClosure ℤ K45 :=
            mul_mem (sub_mem hθ_mem (natCast_mem _ 4))
              (add_mem (add_mem (pow_mem hθ_mem 2) (mul_mem (natCast_mem _ 12) hθ_mem))
                (natCast_mem _ 4))
          exact sub_mem hy1_mem (zsmul_mem hfac r)
        have heq_W : ((c1 : ℚ) / 29) • W =
            y1 - r • ((theta45 - 4) * (theta45 ^ 2 + 12 * theta45 + 4)) := by
          have h29_lhs : (29 : ℚ) • (((c1 : ℚ) / 29) • W) = (c1 : K45) * W := by
            rw [smul_smul, mul_div_cancel₀ _ (by norm_num : (29 : ℚ) ≠ 0),
              Algebra.smul_def, map_intCast]
          have h29_rhs : (29 : ℚ) • (y1 - r • ((theta45 - 4) * (theta45 ^ 2 + 12 * theta45 + 4))) =
              (c1 : K45) * W := by
            have hrK : (c0 : K45) + 4 * (c1 : K45) = 29 * (r : K45) := by exact_mod_cast hr
            rw [smul_sub, hy1_eq, smul_smul, show (29 : ℚ) * ((1 : ℚ) / 29) = 1 by norm_num,
              one_smul]
            simp only [W, Algebra.smul_def, eq_intCast, map_ofNat]
            linear_combination ((theta45 - 4) * (theta45 ^ 2 + 12 * theta45 + 4)) * hrK
          have h1 := h29_cancel _ _ h29_lhs
          have h2 := h29_cancel _ _ h29_rhs
          rw [h1, h2]
        rw [heq_W]
        exact hmem
      · refine ⟨c0 + 4 * c1, hdiv, ?_⟩
        have hmem : (theta45 - 4) * y1 + c1 • h29 ∈ integralClosure ℤ K45 :=
          add_mem (mul_mem (sub_mem hθ_mem (natCast_mem _ 4)) hy1_mem) (zsmul_mem hh29_mem c1)
        have heq_W : (((c0 + 4 * c1 : ℤ) : ℚ) / 29) • W = (theta45 - 4) * y1 + c1 • h29 := by
          have h29_lhs : (29 : ℚ) • ((((c0 + 4 * c1 : ℤ) : ℚ) / 29) • W) =
              ((c0 : K45) + 4 * (c1 : K45)) * W := by
            rw [smul_smul, mul_div_cancel₀ _ (by norm_num : (29 : ℚ) ≠ 0),
              Algebra.smul_def, map_intCast]
            push_cast; rfl
          have h29_rhs : (29 : ℚ) • ((theta45 - 4) * y1 + c1 • h29) =
              ((c0 : K45) + 4 * (c1 : K45)) * W := by
            rw [smul_add, ← mul_smul_comm, hy1_eq, smul_smul,
              show (29 : ℚ) * ((1 : ℚ) / 29) = 1 by norm_num, one_smul]
            simp only [W, Algebra.smul_def, eq_intCast, map_ofNat]
            linear_combination (c1 : K45) * h_pow3
          have h1 := h29_cancel _ _ h29_lhs
          have h2 := h29_cancel _ _ h29_rhs
          rw [h1, h2]
        rw [heq_W]
        exact hmem
    rcases hex_c with ⟨c, hc_ndvd, hcW⟩
    have hgcd1 : c.gcd 29 = 1 := by
      have h29p : Nat.Prime 29 := by norm_num
      have hndvd_nat : ¬ (29 ∣ c.natAbs) := fun h => hc_ndvd (Int.ofNat_dvd_left.mpr h)
      have hcop : Nat.Coprime 29 c.natAbs := (h29p.coprime_iff_not_dvd).mpr hndvd_nat
      exact hcop.symm.gcd_eq_one
    let u : ℤ := c.gcdA 29
    let v : ℤ := c.gcdB 29
    have hbez : c * u + 29 * v = 1 := by
      have h := Int.gcd_eq_gcd_ab c 29
      rw [hgcd1] at h
      simpa [u, v] using h.symm
    let w : K45 := ((1 : ℚ) / 29) • W
    have hw_eq : w = u • (((c : ℚ) / 29) • W) + v • W := by
      dsimp only [w]
      rw [← Int.cast_smul_eq_zsmul ℚ u, ← Int.cast_smul_eq_zsmul ℚ v, smul_smul, ← add_smul]
      congr 1
      have hbezQ : (c : ℚ) * (u : ℚ) + 29 * (v : ℚ) = 1 := by exact_mod_cast hbez
      linear_combination -(1 / 29 : ℚ) * hbezQ
    have hw_mem : w ∈ integralClosure ℤ K45 := by
      rw [hw_eq]
      exact add_mem (zsmul_mem hcW u) (zsmul_mem hW_mem v)
    have hw3_int : IsIntegral ℤ (Algebra.trace ℚ K45 (w ^ 3)) :=
      Algebra.isIntegral_trace (IsIntegral.pow hw_mem 3)
    rcases (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hw3_int with ⟨tw, htw⟩
    rw [eq_intCast] at htw
    have h29w3 : (29 : ℚ) • (w ^ 3) =
        (-8927 : ℚ) • theta45 ^ 4 + (17277 : ℚ) • theta45 ^ 3 +
        (7569 : ℚ) • theta45 ^ 2 + (-8521 : ℚ) • theta45 ^ 1 + (-17686 : ℚ) • theta45 ^ 0 := by
      have hstep1 : (29 : ℚ) • (w ^ 3) = h29 ^ 2 * (theta45 ^ 2 + 12 * theta45 + 4) := by
        have hW3 : W ^ 3 = ((theta45 - 4) ^ 3 * (theta45 ^ 2 + 12 * theta45 + 4)) ^ 2 *
            (theta45 ^ 2 + 12 * theta45 + 4) := by simp only [W]; ring
        simp only [w, smul_pow, smul_smul]
        rw [hW3, h_pow3]
        have hsq : (-29 * h29) ^ 2 * (theta45 ^ 2 + 12 * theta45 + 4) =
            (29 ^ 2 : ℚ) • (h29 ^ 2 * (theta45 ^ 2 + 12 * theta45 + 4)) := by
          simp only [Algebra.smul_def, map_pow, map_ofNat]; ring
        rw [hsq, smul_smul]
        norm_num
      rw [hstep1]
      simp only [h29, Algebra.smul_def, map_neg, map_ofNat, pow_zero, pow_one]
      linear_combination (9 * theta45 ^ 3 + 12 * theta45 ^ 2 - 695 * theta45 + 3602) * hθ_root
    have htr_w3 := congrArg (Algebra.trace ℚ K45) h29w3
    simp only [map_add, map_smul, smul_eq_mul, hs4, hs3, hs2, hs1, hs0] at htr_w3
    rw [← htw] at htr_w3
    have hZ_contra : ((29 * tw : ℤ) : ℚ) = ((-316258 : ℤ) : ℚ) := by
      push_cast; linarith only [htr_w3]
    have hZ_eq : (29 : ℤ) * tw = -316258 := Int.cast_injective hZ_contra
    omega
  have h_ok : integralClosure ℤ K45 = ZTheta45 := by
    apply le_antisymm _ hZTheta_le
    intro x hx
    by_contra hx_not
    let c : Fin 5 → ℚ := fun i => b5.repr x i
    let d : ℕ := Finset.univ.lcm (fun i : Fin 5 => (c i).den)
    have hd_ne0 : d ≠ 0 := by
      intro h0
      rw [Finset.lcm_eq_zero_iff] at h0
      rcases h0 with ⟨i, _, hi⟩
      exact (Rat.den_pos (c i)).ne' hi
    have hd_ne1 : d ≠ 1 := by
      intro h1
      apply hx_not
      rw [hZTheta_iff]
      intro i
      have hdvd1 : (c i).den ∣ 1 := h1 ▸ Finset.dvd_lcm (Finset.mem_univ i)
      have hden1 : (c i).den = 1 := Nat.eq_one_of_dvd_one hdvd1
      refine ⟨(c i).num, ?_⟩
      have hmul := Rat.mul_den_eq_num (c i)
      rw [hden1, Nat.cast_one, mul_one] at hmul
      exact hmul.symm
    rcases Nat.exists_prime_and_dvd hd_ne1 with ⟨p, hp, hpd⟩
    let m : ℕ := d / p
    have hpm : p * m = d := Nat.mul_div_cancel' hpd
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · rw [h0, mul_zero] at hpm; exact absurd hpm.symm hd_ne0
      · exact hpos
    let q : Fin 5 → ℕ := fun i => d / (c i).den
    have hqd : ∀ i : Fin 5, (c i).den * q i = d :=
      fun i => Nat.mul_div_cancel' (Finset.dvd_lcm (Finset.mem_univ i))
    let a : Fin 5 → ℤ := fun i => (c i).num * (q i : ℤ)
    let y : K45 := (m : ℤ) • x
    have hy_mem : y ∈ integralClosure ℤ K45 := zsmul_mem hx (m : ℤ)
    have hpQ_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hy_eq : y = ∑ i : Fin 5, ((a i : ℚ) / (p : ℚ)) • theta45 ^ (i : ℕ) := by
      have hx_sum : x = ∑ i : Fin 5, c i • theta45 ^ (i : ℕ) := by
        have hsum := (b5.sum_repr x).symm
        simpa only [hb5_apply] using hsum
      calc y = ((m : ℤ) : ℚ) • x := (Int.cast_smul_eq_zsmul ℚ (m : ℤ) x).symm
        _ = (m : ℚ) • ∑ i : Fin 5, c i • theta45 ^ (i : ℕ) := by rw [Int.cast_natCast, hx_sum]
        _ = ∑ i : Fin 5, ((m : ℚ) * c i) • theta45 ^ (i : ℕ) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => by rw [smul_smul]
        _ = ∑ i : Fin 5, ((a i : ℚ) / (p : ℚ)) • theta45 ^ (i : ℕ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          have h1 : (p : ℚ) * ((m : ℚ) * c i) = (a i : ℚ) := by
            have hpmQ : (p : ℚ) * (m : ℚ) = (d : ℚ) := by exact_mod_cast hpm
            have hqdQ : ((c i).den : ℚ) * (q i : ℚ) = (d : ℚ) := by exact_mod_cast hqd i
            have hnum := Rat.mul_den_eq_num (c i)
            simp only [a, Int.cast_mul, Int.cast_natCast]
            calc (p : ℚ) * ((m : ℚ) * c i)
                = ((p : ℚ) * (m : ℚ)) * c i := by ring
              _ = (((c i).den : ℚ) * (q i : ℚ)) * c i := by rw [hpmQ, ← hqdQ]
              _ = (c i * ((c i).den : ℚ)) * (q i : ℚ) := by ring
              _ = ((c i).num : ℚ) * (q i : ℚ) := by rw [hnum]
          exact eq_div_of_mul_eq hpQ_ne (by linarith only [h1])
    have ha_ndvd : ∃ k : Fin 5, ¬ ((p : ℤ) ∣ a k) := by
      by_contra hall
      push Not at hall
      have hden_dvd_m : ∀ i : Fin 5, (c i).den ∣ m := by
        intro i
        rcases Int.Prime.dvd_mul' hp (hall i) with hnum | hqi
        · have hp_dvd_abs : p ∣ (c i).num.natAbs := Int.ofNat_dvd_left.mp hnum
          have hnot_den : ¬ (p ∣ (c i).den) := by
            intro hp_den
            have hdvd_gcd : p ∣ (c i).num.natAbs.gcd (c i).den :=
              Nat.dvd_gcd hp_dvd_abs hp_den
            rw [(c i).reduced.gcd_eq_one] at hdvd_gcd
            exact hp.not_dvd_one hdvd_gcd
          have hcop : Nat.Coprime (c i).den p := (hp.coprime_iff_not_dvd.mpr hnot_den).symm
          have hden_dvd_pm : (c i).den ∣ p * m := hpm.symm ▸ Finset.dvd_lcm (Finset.mem_univ i)
          exact hcop.dvd_of_dvd_mul_left hden_dvd_pm
        · have hp_dvd_qi : p ∣ q i := Int.natCast_dvd_natCast.mp hqi
          rcases hp_dvd_qi with ⟨r, hr⟩
          refine ⟨r, ?_⟩
          apply mul_left_cancel₀ hp.ne_zero
          calc p * m = d := hpm
            _ = (c i).den * q i := (hqd i).symm
            _ = p * ((c i).den * r) := by rw [hr]; ring
      have hd_dvd_m : d ∣ m := Finset.lcm_dvd fun i _ => hden_dvd_m i
      rw [← hpm] at hd_dvd_m
      have hle : p * m ≤ m := Nat.le_of_dvd hm_pos hd_dvd_m
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith only [hle, hp2, hm_pos]
    rw [hy_eq] at hy_mem
    have hp29 : p = 29 := h_prime_eq_29 p hp a ha_ndvd hy_mem
    subst hp29
    exact h_no_29 a ha_ndvd (by simpa using hy_mem)
  have h_discr : NumberField.discr K45 = 848569 := by
    let v : Fin 5 → NumberField.RingOfIntegers K45 :=
      fun i => ⟨theta45 ^ (i : ℕ), pow_mem hθ_mem (i : ℕ)⟩
    have hli_K : LinearIndependent ℤ (⇑b5) := b5.linearIndependent.restrict_scalars' ℤ
    have hcomp : (integralClosure ℤ K45).val.toLinearMap ∘ v = ⇑b5 := by
      funext i
      exact (hb5_apply i).symm
    have hli : LinearIndependent ℤ v :=
      LinearIndependent.of_comp (integralClosure ℤ K45).val.toLinearMap (hcomp ▸ hli_K)
    have hsp : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
      intro x _
      rw [Submodule.mem_span_range_iff_exists_fun ℤ]
      have hxZ : (x : K45) ∈ ZTheta45 := h_ok ▸ x.2
      have hcoords := (hZTheta_iff (x : K45)).mp hxZ
      choose m hm using hcoords
      refine ⟨m, ?_⟩
      apply NumberField.RingOfIntegers.ext
      change (algebraMap (NumberField.RingOfIntegers K45) K45) (∑ i : Fin 5, m i • v i) = (x : K45)
      rw [map_sum]
      have hsum := b5.sum_repr (x : K45)
      rw [← hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, ← hm i, hb5_apply, Int.cast_smul_eq_zsmul ℚ]
      rfl
    let b_int : Module.Basis (Fin 5) ℤ (NumberField.RingOfIntegers K45) :=
      Module.Basis.mk hli hsp
    have hb_int_coe : ∀ i : Fin 5, ((b_int i : NumberField.RingOfIntegers K45) : K45) =
        theta45 ^ (i : ℕ) := by
      intro i
      dsimp only [b_int]
      rw [Module.Basis.mk_apply]
      rfl
    have hdiscr_Q : ((NumberField.discr K45 : ℤ) : ℚ) = 848569 := by
      rw [← NumberField.discr_eq_discr K45 b_int, Algebra.discr_def]
      change (Int.castRingHom ℚ) (Algebra.traceMatrix ℤ b_int).det = 848569
      rw [RingHom.map_det]
      have hmat : (Int.castRingHom ℚ).mapMatrix (Algebra.traceMatrix ℤ b_int) =
          Algebra.traceMatrix ℚ (fun i : Fin 5 => theta45 ^ (i : ℕ)) := by
        ext i j
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]
        dsimp only
        rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply,
          Algebra.traceMatrix_apply, Algebra.traceForm_apply, Algebra.coe_trace_int]
        change Algebra.trace ℚ K45
            (((b_int i : NumberField.RingOfIntegers K45) : K45) *
             ((b_int j : NumberField.RingOfIntegers K45) : K45)) = _
        rw [hb_int_coe, hb_int_coe]
      rw [hmat, ← Algebra.discr_def, h_discr_pb]
    exact Int.cast_injective (by simpa using hdiscr_Q)
  exact ⟨h_ok, h_discr⟩

end SingmastersConjecture
