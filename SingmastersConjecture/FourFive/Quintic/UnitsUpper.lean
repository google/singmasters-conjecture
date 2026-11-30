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
# Fundamental Unit Candidates and Regulator Upper Bound for `K45`

Proves `eps1_45` and `eps2_45` are units with regulator upper bound.
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
/-- Proves `eps1_45` and `eps2_45` are units with regulator upper bound. -/
theorem quintic_eps_units_and_reg_upper [Fact (Irreducible (polyF45 ℚ))]
    (h_ok : integralClosure ℤ K45 = ZTheta45)
    (h_real : NumberField.InfinitePlace.nrRealPlaces K45 = 1)
    (h_cplx : NumberField.InfinitePlace.nrComplexPlaces K45 = 2) :
    ∃ (u₁ u₂ : (NumberField.RingOfIntegers K45)ˣ),
      ((u₁ : NumberField.RingOfIntegers K45) : K45) = eps1_45 ∧
      ((u₂ : NumberField.RingOfIntegers K45) : K45) = eps2_45 ∧
      Algebra.norm ℚ eps1_45 = -1 ∧
      Algebra.norm ℚ eps2_45 = 1 ∧
      ∀ (h_rk : NumberField.Units.rank K45 = 2),
        NumberField.Units.regOfFamily
          (fun i : Fin (NumberField.Units.rank K45) =>
            (![u₁, u₂] : Fin 2 → (NumberField.RingOfIntegers K45)ˣ) (i.cast h_rk)) < 33 :=
by
  have h_f : theta45 ^ 5 - 5 * theta45 ^ 3 + 4 * theta45 + 5 = 0 := by
    have h : Polynomial.eval₂ (AdjoinRoot.of (polyF45 ℚ)) theta45
        (Polynomial.X ^ 5 - 5 * Polynomial.X ^ 3 + 4 * Polynomial.X + 5) = 0 :=
      AdjoinRoot.eval₂_root (polyF45 ℚ)
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat] at h
    exact h
  let eps1_inv : K45 := theta45 ^ 4 - 6 * theta45 ^ 2 + theta45 + 8
  let eps2_inv : K45 := theta45 ^ 4 - 2 * theta45 ^ 3 - theta45 ^ 2 + theta45 + 3
  have heps1_mul : eps1_45 * eps1_inv = 1 := by
    simp only [eps1_45, eps1_inv]
    linear_combination (theta45 ^ 3 + 2 * theta45 ^ 2 - 3 * theta45 - 5) * h_f
  have heps2_mul : eps2_45 * eps2_inv = 1 := by
    simp only [eps2_45, eps2_inv]
    linear_combination (theta45 ^ 3 - 2 * theta45 - 2) * h_f
  have h_part1 :
      ∃ (u₁ u₂ : (NumberField.RingOfIntegers K45)ˣ),
        ((u₁ : NumberField.RingOfIntegers K45) : K45) = eps1_45 ∧
        ((u₂ : NumberField.RingOfIntegers K45) : K45) = eps2_45 ∧
        Algebra.norm ℚ eps1_45 = -1 ∧
        Algebra.norm ℚ eps2_45 = 1 := by
    let M₁ : Matrix (Fin 5) (Fin 5) ℤ :=
      !![-3, -5, -10, -15, -30;
         -4, -7, -13, -22, -39;
         -2, -4, -7, -13, -22;
          2,  3,  6,   8,  17;
          1,  2,  3,   6,   8]
    let M₂ : Matrix (Fin 5) (Fin 5) ℤ :=
      !![-3, -5, -10, -15, -25;
         -5, -7, -13, -22, -35;
         -2, -5, -7, -13, -22;
          2,  3,  5,   8,  12;
          1,  2,  3,   5,   8]
    have hdet₁ : M₁.det = -1 := by
      clear h_ok h_real h_cplx h_f eps1_inv eps2_inv heps1_mul heps2_mul M₂
      let U1 : Matrix (Fin 5) (Fin 5) ℤ :=
        !![1, 0, 0,  0, -2;
           0, 1, 0, -2,  0;
           0, 0, 1,  0, -2;
           0, 0, 0,  1,  0;
           0, 0, 0,  0,  1]
      let L : Matrix (Fin 5) (Fin 5) ℤ :=
        !![ 1,  0, 0, 0, 0;
            0,  1, 0, 0, 0;
            0,  0, 1, 0, 0;
           -2, -1, 3, 1, 0;
           -1, -1, 2, 1, 1]
      let P : Matrix (Fin 5) (Fin 5) ℤ :=
        !![ 3,  2, -4, -2, -2;
            4,  3, -6, -2,  0;
            2,  2, -3, -2, -2;
           -2, -1,  3,  1,  0;
           -1, -1,  2,  1,  1]
      let U2 : Matrix (Fin 5) (Fin 5) ℤ :=
        !![-1, -1, -4, -3, -14;
            0, -1, -1, -6,  -5;
            0,  0, -1, -1,  -6;
            0,  0,  0, -1,   2;
            0,  0,  0,  0,  -1]
      have hP : U1 * L = P := by
        ext i j; rw [Matrix.mul_apply, Fin.sum_univ_five]; fin_cases i <;> fin_cases j <;> rfl
      have hM : M₁ = U1 * L * U2 := by
        rw [hP]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_five];
            fin_cases i <;> fin_cases j <;> rfl
      have hU1 : U1.BlockTriangular id := by
        intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
      have hL : L.BlockTriangular OrderDual.toDual := by
        intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
      have hU2 : U2.BlockTriangular id := by
        intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
      rw [hM, Matrix.det_mul, Matrix.det_mul,
        Matrix.det_of_isUpperTriangular hU1,
        Matrix.det_of_isLowerTriangular L hL,
        Matrix.det_of_isUpperTriangular hU2,
        Fin.prod_univ_five, Fin.prod_univ_five, Fin.prod_univ_five]
      rfl
    have hdet₂ : M₂.det = 1 := by
      clear h_ok h_real h_cplx h_f eps1_inv eps2_inv heps1_mul heps2_mul M₁ hdet₁
      let U1 : Matrix (Fin 5) (Fin 5) ℤ :=
        !![1, 0, 0,  0, -2;
           0, 1, 0, -1, -4;
           0, 0, 1,  0, -2;
           0, 0, 0,  1,  2;
           0, 0, 0,  0,  1]
      let L : Matrix (Fin 5) (Fin 5) ℤ :=
        !![ 1,  0,  0,  0, 0;
            1,  1,  0,  0, 0;
            0, -1,  1,  0, 0;
            0, -1,  1,  1, 0;
           -1,  1, -3, -7, 1]
      let P : Matrix (Fin 5) (Fin 5) ℤ :=
        !![ 3, -2,  6,  14, -2;
            5, -2, 11,  27, -4;
            2, -3,  7,  14, -2;
           -2,  1, -5, -13,  2;
           -1,  1, -3,  -7,  1]
      let U2 : Matrix (Fin 5) (Fin 5) ℤ :=
        !![-1, -1, -4, -5, -9;
            0,  1,  2,  1,  2;
            0,  0,  1, -2, -4;
            0,  0,  0,  1,  2;
            0,  0,  0,  0, -1]
      have hP : U1 * L = P := by
        ext i j; rw [Matrix.mul_apply, Fin.sum_univ_five]; fin_cases i <;> fin_cases j <;> rfl
      have hM : M₂ = U1 * L * U2 := by
        rw [hP]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_five];
            fin_cases i <;> fin_cases j <;> rfl
      have hU1 : U1.BlockTriangular id := by
        intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
      have hL : L.BlockTriangular OrderDual.toDual := by
        intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
      have hU2 : U2.BlockTriangular id := by
        intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
      rw [hM, Matrix.det_mul, Matrix.det_mul,
        Matrix.det_of_isUpperTriangular hU1,
        Matrix.det_of_isLowerTriangular L hL,
        Matrix.det_of_isUpperTriangular hU2,
        Fin.prod_univ_five, Fin.prod_univ_five, Fin.prod_univ_five]
      rfl
    have hθ_mem : theta45 ∈ ZTheta45 := Algebra.subset_adjoin (Set.mem_singleton theta45)
    have hpoly_mem : ∀ a b c d e : ℤ,
        (a : K45) * theta45 ^ 4 + (b : K45) * theta45 ^ 3 + (c : K45) * theta45 ^ 2 +
          (d : K45) * theta45 + (e : K45) ∈ integralClosure ℤ K45 := by
      intro a b c d e
      rw [h_ok]
      refine ZTheta45.add_mem (ZTheta45.add_mem (ZTheta45.add_mem (ZTheta45.add_mem ?_ ?_) ?_) ?_)
          ?_
      · exact ZTheta45.mul_mem (ZTheta45.intCast_mem a) (ZTheta45.pow_mem hθ_mem 4)
      · exact ZTheta45.mul_mem (ZTheta45.intCast_mem b) (ZTheta45.pow_mem hθ_mem 3)
      · exact ZTheta45.mul_mem (ZTheta45.intCast_mem c) (ZTheta45.pow_mem hθ_mem 2)
      · exact ZTheta45.mul_mem (ZTheta45.intCast_mem d) hθ_mem
      · exact ZTheta45.intCast_mem e
    have hmem_e1 : eps1_45 ∈ integralClosure ℤ K45 := by
      have heq : eps1_45 = ((1 : ℤ) : K45) * theta45 ^ 4 + ((2 : ℤ) : K45) * theta45 ^ 3 +
          ((-2 : ℤ) : K45) * theta45 ^ 2 + ((-4 : ℤ) : K45) * theta45 + ((-3 : ℤ) : K45) := by
        simp only [eps1_45]; push_cast; ring
      rw [heq]; exact hpoly_mem 1 2 (-2) (-4) (-3)
    have hmem_e1i : eps1_inv ∈ integralClosure ℤ K45 := by
      have heq : eps1_inv = ((1 : ℤ) : K45) * theta45 ^ 4 + ((0 : ℤ) : K45) * theta45 ^ 3 +
          ((-6 : ℤ) : K45) * theta45 ^ 2 + ((1 : ℤ) : K45) * theta45 + ((8 : ℤ) : K45) := by
        simp only [eps1_inv]; push_cast; ring
      rw [heq]; exact hpoly_mem 1 0 (-6) 1 8
    have hmem_e2 : eps2_45 ∈ integralClosure ℤ K45 := by
      have heq : eps2_45 = ((1 : ℤ) : K45) * theta45 ^ 4 + ((2 : ℤ) : K45) * theta45 ^ 3 +
          ((-2 : ℤ) : K45) * theta45 ^ 2 + ((-5 : ℤ) : K45) * theta45 + ((-3 : ℤ) : K45) := by
        simp only [eps2_45]; push_cast; ring
      rw [heq]; exact hpoly_mem 1 2 (-2) (-5) (-3)
    have hmem_e2i : eps2_inv ∈ integralClosure ℤ K45 := by
      have heq : eps2_inv = ((1 : ℤ) : K45) * theta45 ^ 4 + ((-2 : ℤ) : K45) * theta45 ^ 3 +
          ((-1 : ℤ) : K45) * theta45 ^ 2 + ((1 : ℤ) : K45) * theta45 + ((3 : ℤ) : K45) := by
        simp only [eps2_inv]; push_cast; ring
      rw [heq]; exact hpoly_mem 1 (-2) (-1) 1 3
    let x₁ : NumberField.RingOfIntegers K45 := ⟨eps1_45, hmem_e1⟩
    let y₁ : NumberField.RingOfIntegers K45 := ⟨eps1_inv, hmem_e1i⟩
    let x₂ : NumberField.RingOfIntegers K45 := ⟨eps2_45, hmem_e2⟩
    let y₂ : NumberField.RingOfIntegers K45 := ⟨eps2_inv, hmem_e2i⟩
    have hxy₁ : x₁ * y₁ = 1 := NumberField.RingOfIntegers.ext heps1_mul
    have hxy₂ : x₂ * y₂ = 1 := NumberField.RingOfIntegers.ext heps2_mul
    let u₁ : (NumberField.RingOfIntegers K45)ˣ := Units.mkOfMulEqOne x₁ y₁ hxy₁
    let u₂ : (NumberField.RingOfIntegers K45)ˣ := Units.mkOfMulEqOne x₂ y₂ hxy₂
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
    let b : Module.Basis (Fin 5) ℚ K45 := pb.basis.reindex (finCongr hdim)
    have hb_apply : ∀ j : Fin 5, b j = theta45 ^ (j : ℕ) := by
      intro j
      simp only [b, Module.Basis.reindex_apply, finCongr_symm, finCongr_apply]
      rw [PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis_gen]
      rfl
    have hmul_mat : ∀ (x : K45) (M : Matrix (Fin 5) (Fin 5) ℤ),
        (∀ j : Fin 5, x * b j = ∑ k : Fin 5, ((M k j : ℤ) : ℚ) • b k) →
        Algebra.leftMulMatrix b x = (Int.castRingHom ℚ).mapMatrix M := by
      intro x M hcols
      ext i j
      rw [Algebra.leftMulMatrix_eq_repr_mul, hcols j]
      exact congrFun (b.repr_sum_self (fun k => ((M k j : ℤ) : ℚ))) i
    have hcol_aux : ∀ (x : K45) (M : Matrix (Fin 5) (Fin 5) ℤ) (j : Fin 5) (a0 a1 a2 a3 a4 : ℤ),
        M 0 j = a0 → M 1 j = a1 → M 2 j = a2 → M 3 j = a3 → M 4 j = a4 →
        x * theta45 ^ (j : ℕ) = (a0 : K45) + (a1 : K45) * theta45 + (a2 : K45) * theta45 ^ 2 +
          (a3 : K45) * theta45 ^ 3 + (a4 : K45) * theta45 ^ 4 →
        x * b j = ∑ k : Fin 5, ((M k j : ℤ) : ℚ) • b k := by
      intro x M j a0 a1 a2 a3 a4 h0 h1 h2 h3 h4 heq
      rw [hb_apply j, heq, Fin.sum_univ_five]
      simp only [hb_apply, Algebra.smul_def, map_intCast, h0, h1, h2, h3, h4]
      have hv0 : ((0 : Fin 5) : ℕ) = 0 := rfl
      have hv1 : ((1 : Fin 5) : ℕ) = 1 := rfl
      have hv2 : ((2 : Fin 5) : ℕ) = 2 := rfl
      have hv3 : ((3 : Fin 5) : ℕ) = 3 := rfl
      have hv4 : ((4 : Fin 5) : ℕ) = 4 := rfl
      rw [hv0, hv1, hv2, hv3, hv4]
      ring
    have hLM₁ : Algebra.leftMulMatrix b eps1_45 = (Int.castRingHom ℚ).mapMatrix M₁ := by
      apply hmul_mat eps1_45 M₁
      intro j
      fin_cases j
      · exact hcol_aux eps1_45 M₁ _ (-3) (-4) (-2) 2 1 rfl rfl rfl rfl rfl
          (by dsimp only; simp only [eps1_45]; push_cast; ring)
      · exact hcol_aux eps1_45 M₁ _ (-5) (-7) (-4) 3 2 rfl rfl rfl rfl rfl
          (by dsimp only; simp only [eps1_45]; push_cast; linear_combination (1 : K45) * h_f)
      · exact hcol_aux eps1_45 M₁ _ (-10) (-13) (-7) 6 3 rfl rfl rfl rfl rfl
          (by dsimp only; simp only [eps1_45]; push_cast; linear_combination (theta45 + 2) * h_f)
      · exact hcol_aux eps1_45 M₁ _ (-15) (-22) (-13) 8 6 rfl rfl rfl rfl rfl
          (by dsimp only; simp only [eps1_45]; push_cast; linear_combination (theta45 ^ 2 +
            2 * theta45 + 3) * h_f)
      · exact hcol_aux eps1_45 M₁ _ (-30) (-39) (-22) 17 8 rfl rfl rfl rfl rfl
          (by dsimp only; simp only [eps1_45]; push_cast; linear_combination (theta45 ^ 3 +
            2 * theta45 ^ 2 + 3 * theta45 + 6) * h_f)
    have hLM₂ : Algebra.leftMulMatrix b eps2_45 = (Int.castRingHom ℚ).mapMatrix M₂ := by
      apply hmul_mat eps2_45 M₂
      intro j
      fin_cases j
      · exact hcol_aux eps2_45 M₂ _ (-3) (-5) (-2) 2 1 rfl rfl rfl rfl rfl
          (by dsimp only; simp only [eps2_45]; push_cast; ring)
      · exact hcol_aux eps2_45 M₂ _ (-5) (-7) (-5) 3 2 rfl rfl rfl rfl rfl
          (by dsimp only; simp only [eps2_45]; push_cast; linear_combination (1 : K45) * h_f)
      · exact hcol_aux eps2_45 M₂ _ (-10) (-13) (-7) 5 3 rfl rfl rfl rfl rfl
          (by dsimp only; simp only [eps2_45]; push_cast; linear_combination (theta45 + 2) * h_f)
      · exact hcol_aux eps2_45 M₂ _ (-15) (-22) (-13) 8 5 rfl rfl rfl rfl rfl
          (by dsimp only; simp only [eps2_45]; push_cast; linear_combination (theta45 ^ 2 +
            2 * theta45 + 3) * h_f)
      · exact hcol_aux eps2_45 M₂ _ (-25) (-35) (-22) 12 8 rfl rfl rfl rfl rfl
          (by dsimp only; simp only [eps2_45]; push_cast; linear_combination (theta45 ^ 3 +
            2 * theta45 ^ 2 + 3 * theta45 + 5) * h_f)
    have hnorm₁ : Algebra.norm ℚ eps1_45 = -1 := by
      rw [Algebra.norm_eq_matrix_det b, hLM₁, ← RingHom.map_det, hdet₁]
      simp
    have hnorm₂ : Algebra.norm ℚ eps2_45 = 1 := by
      rw [Algebra.norm_eq_matrix_det b, hLM₂, ← RingHom.map_det, hdet₂]
      simp
    exact ⟨u₁, u₂, rfl, rfl, hnorm₁, hnorm₂⟩
  have h_log_bounds :
      ∀ w : NumberField.InfinitePlace K45,
        (-3 : ℝ) ≤ Real.log (w eps1_45) ∧
        Real.log (w eps1_45) ≤ (101 : ℝ) / 50 ∧
        (-4 : ℝ) ≤ Real.log (w eps2_45) ∧
        Real.log (w eps2_45) ≤ 2 := by
    clear h_ok h_real h_cplx h_part1
    have he1_2 : eps1_45 ^ 2 =
        3 * theta45 ^ 4 + 3 * theta45 ^ 3 - 12 * theta45 ^ 2 - 17 * theta45 - 11 := by
      simp only [eps1_45]
      linear_combination (theta45 ^ 3 + 4 * theta45 ^ 2 + 5 * theta45 + 4) * h_f
    have he1_3 : eps1_45 ^ 3 =
        -39 * theta45 ^ 4 - 70 * theta45 ^ 3 + 69 * theta45 ^ 2 + 136 * theta45 + 103 := by
      calc eps1_45 ^ 3 = eps1_45 * eps1_45 ^ 2 := by ring
        _ = _ := by
          rw [he1_2]; simp only [eps1_45]
          linear_combination (3 * theta45 ^ 3 + 9 * theta45 ^ 2 + 3 * theta45 - 14) * h_f
    have he1_4 : eps1_45 ^ 4 =
        -150 * theta45 ^ 4 - 195 * theta45 ^ 3 + 535 * theta45 ^ 2 + 800 * theta45 + 541 := by
      calc eps1_45 ^ 4 = eps1_45 * eps1_45 ^ 3 := by ring
        _ = _ := by
          rw [he1_3]; simp only [eps1_45]
          linear_combination (-39 * theta45 ^ 3 - 148 * theta45 ^ 2 - 188 * theta45 - 170) * h_f
    have he1_5 : eps1_45 ^ 5 =
        1376 * theta45 ^ 4 + 2582 * theta45 ^ 3 - 2192 * theta45 ^ 2 - 4579 * theta45 - 3548 := by
      calc eps1_45 ^ 5 = eps1_45 * eps1_45 ^ 4 := by ring
        _ = _ := by
          rw [he1_4]; simp only [eps1_45]
          linear_combination (-150 * theta45 ^ 3 - 495 * theta45 ^ 2 - 305 * theta45 + 385) * h_f
    have hrecip_pos : ∀ (x y c₄ c₃ c₂ c₁ : K45),
        x * y = 1 →
        x ^ 5 + c₄ * x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + 1 = 0 →
        y ^ 5 + c₁ * y ^ 4 + c₂ * y ^ 3 + c₃ * y ^ 2 + c₄ * y + 1 = 0 := by
      intro x y c₄ c₃ c₂ c₁ hxy hP
      have h : y ^ 5 * (x ^ 5 + c₄ * x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + 1) = 0 := by
        rw [hP, mul_zero]
      have h1 : y ^ 5 * (x ^ 5 + c₄ * x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + 1) =
          (x * y) ^ 5 + c₄ * y * (x * y) ^ 4 + c₃ * y ^ 2 * (x * y) ^ 3 +
          c₂ * y ^ 3 * (x * y) ^ 2 + c₁ * y ^ 4 * (x * y) + y ^ 5 := by ring
      rw [h1, hxy] at h
      linear_combination h
    have hrecip_neg : ∀ (x y c₄ c₃ c₂ c₁ : K45),
        x * y = 1 →
        x ^ 5 + c₄ * x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x - 1 = 0 →
        y ^ 5 + (-c₁) * y ^ 4 + (-c₂) * y ^ 3 + (-c₃) * y ^ 2 + (-c₄) * y + (-1) = 0 := by
      intro x y c₄ c₃ c₂ c₁ hxy hP
      have h : -(y ^ 5) * (x ^ 5 + c₄ * x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x - 1) = 0 := by
        rw [hP, mul_zero]
      have h1 : -(y ^ 5) * (x ^ 5 + c₄ * x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x - 1) =
          -((x * y) ^ 5 + c₄ * y * (x * y) ^ 4 + c₃ * y ^ 2 * (x * y) ^ 3 +
          c₂ * y ^ 3 * (x * y) ^ 2 + c₁ * y ^ 4 * (x * y) - y ^ 5) := by ring
      rw [h1, hxy] at h
      linear_combination h
    have hP1 : eps1_45 ^ 5 + 1 * eps1_45 ^ 4 + 37 * eps1_45 ^ 3 + 77 * eps1_45 ^ 2 +
        (-14) * eps1_45 + 1 = 0 := by
      rw [he1_5, he1_4, he1_3, he1_2]; simp only [eps1_45]; ring
    have hP1_inv : eps1_inv ^ 5 + (-14) * eps1_inv ^ 4 + 77 * eps1_inv ^ 3 +
        37 * eps1_inv ^ 2 + 1 * eps1_inv + 1 = 0 :=
      hrecip_pos eps1_45 eps1_inv 1 37 77 (-14) heps1_mul hP1
    have he2_2 : eps2_45 ^ 2 =
        -theta45 ^ 4 - 3 * theta45 ^ 3 - 3 * theta45 ^ 2 - 3 * theta45 - 1 := by
      simp only [eps2_45]
      linear_combination (theta45 ^ 3 + 4 * theta45 ^ 2 + 5 * theta45 + 2) * h_f
    have he2_3 : eps2_45 ^ 3 =
        -39 * theta45 ^ 4 - 62 * theta45 ^ 3 + 99 * theta45 ^ 2 + 166 * theta45 + 118 := by
      calc eps2_45 ^ 3 = eps2_45 * eps2_45 ^ 2 := by ring
        _ = _ := by
          rw [he2_2]; simp only [eps2_45]
          linear_combination (-theta45 ^ 3 - 5 * theta45 ^ 2 - 12 * theta45 - 23) * h_f
    have he2_4 : eps2_45 ^ 4 =
        125 * theta45 ^ 4 + 265 * theta45 ^ 3 - 95 * theta45 ^ 2 - 310 * theta45 - 269 := by
      calc eps2_45 ^ 4 = eps2_45 * eps2_45 ^ 3 := by ring
        _ = _ := by
          rw [he2_3]; simp only [eps2_45]
          linear_combination (-39 * theta45 ^ 3 - 140 * theta45 ^ 2 - 142 * theta45 - 17) * h_f
    have he2_5 : eps2_45 ^ 5 =
        1151 * theta45 ^ 4 + 1677 * theta45 ^ 3 - 3442 * theta45 ^ 2 - 5455 * theta45 - 3793 := by
      calc eps2_45 ^ 5 = eps2_45 * eps2_45 ^ 4 := by ring
        _ = _ := by
          rw [he2_4]; simp only [eps2_45]
          linear_combination (125 * theta45 ^ 3 + 515 * theta45 ^ 2 + 810 * theta45 + 920) * h_f
    have hP2 : eps2_45 ^ 5 + 1 * eps2_45 ^ 4 + 35 * eps2_45 ^ 3 + (-50) * eps2_45 ^ 2 +
        39 * eps2_45 - 1 = 0 := by
      rw [he2_5, he2_4, he2_3, he2_2]; simp only [eps2_45]; ring
    have hP2_inv : eps2_inv ^ 5 + (-39) * eps2_inv ^ 4 + (-(-50)) * eps2_inv ^ 3 +
        (-35) * eps2_inv ^ 2 + (-1) * eps2_inv + (-1) = 0 :=
      hrecip_neg eps2_45 eps2_inv 1 35 (-50) 39 heps2_mul hP2
    have hcauchy : ∀ (z : ℂ) (c₄ c₃ c₂ c₁ c₀ R : ℝ),
        0 < R →
        z ^ 5 + (c₄ : ℂ) * z ^ 4 + (c₃ : ℂ) * z ^ 3 + (c₂ : ℂ) * z ^ 2 +
          (c₁ : ℂ) * z + (c₀ : ℂ) = 0 →
        |c₄| * R ^ 4 + |c₃| * R ^ 3 + |c₂| * R ^ 2 + |c₁| * R + |c₀| < R ^ 5 →
        ‖z‖ ≤ R := by
      intro z c₄ c₃ c₂ c₁ c₀ R hR hz hbound
      have hz5 : z ^ 5 = -((c₄ : ℂ) * z ^ 4 + (c₃ : ℂ) * z ^ 3 + (c₂ : ℂ) * z ^ 2 +
          (c₁ : ℂ) * z + (c₀ : ℂ)) := by
        linear_combination hz
      have hnorm : ‖z‖ ^ 5 ≤ |c₄| * ‖z‖ ^ 4 + |c₃| * ‖z‖ ^ 3 + |c₂| * ‖z‖ ^ 2 +
          |c₁| * ‖z‖ + |c₀| := by
        calc ‖z‖ ^ 5 = ‖z ^ 5‖ := (norm_pow z 5).symm
          _ = ‖(c₄ : ℂ) * z ^ 4 + (c₃ : ℂ) * z ^ 3 + (c₂ : ℂ) * z ^ 2 +
                (c₁ : ℂ) * z + (c₀ : ℂ)‖ := by rw [hz5, norm_neg]
          _ ≤ ‖(c₄ : ℂ) * z ^ 4 + (c₃ : ℂ) * z ^ 3 + (c₂ : ℂ) * z ^ 2 + (c₁ : ℂ) * z‖ +
                ‖(c₀ : ℂ)‖ := norm_add_le _ _
          _ ≤ ‖(c₄ : ℂ) * z ^ 4 + (c₃ : ℂ) * z ^ 3 + (c₂ : ℂ) * z ^ 2‖ +
                ‖(c₁ : ℂ) * z‖ + ‖(c₀ : ℂ)‖ := by
              linarith only [norm_add_le
                ((c₄ : ℂ) * z ^ 4 + (c₃ : ℂ) * z ^ 3 + (c₂ : ℂ) * z ^ 2) ((c₁ : ℂ) * z)]
          _ ≤ ‖(c₄ : ℂ) * z ^ 4 + (c₃ : ℂ) * z ^ 3‖ + ‖(c₂ : ℂ) * z ^ 2‖ +
                ‖(c₁ : ℂ) * z‖ + ‖(c₀ : ℂ)‖ := by
              linarith only [norm_add_le
                ((c₄ : ℂ) * z ^ 4 + (c₃ : ℂ) * z ^ 3) ((c₂ : ℂ) * z ^ 2)]
          _ ≤ ‖(c₄ : ℂ) * z ^ 4‖ + ‖(c₃ : ℂ) * z ^ 3‖ + ‖(c₂ : ℂ) * z ^ 2‖ +
                ‖(c₁ : ℂ) * z‖ + ‖(c₀ : ℂ)‖ := by
              linarith only [norm_add_le ((c₄ : ℂ) * z ^ 4) ((c₃ : ℂ) * z ^ 3)]
          _ = |c₄| * ‖z‖ ^ 4 + |c₃| * ‖z‖ ^ 3 + |c₂| * ‖z‖ ^ 2 + |c₁| * ‖z‖ + |c₀| := by
              simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      by_contra hlt
      push Not at hlt
      have hz_pos : 0 < ‖z‖ := hR.trans hlt
      have hle : R ≤ ‖z‖ := hlt.le
      have hp1 : R ^ 1 ≤ ‖z‖ ^ 1 := pow_le_pow_left₀ hR.le hle 1
      have hp2 : R ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hR.le hle 2
      have hp3 : R ^ 3 ≤ ‖z‖ ^ 3 := pow_le_pow_left₀ hR.le hle 3
      have hp4 : R ^ 4 ≤ ‖z‖ ^ 4 := pow_le_pow_left₀ hR.le hle 4
      have hp5 : R ^ 5 ≤ ‖z‖ ^ 5 := pow_le_pow_left₀ hR.le hle 5
      have hR5_pos : 0 < R ^ 5 := pow_pos hR 5
      have hz5_pos : 0 < ‖z‖ ^ 5 := pow_pos hz_pos 5
      have hk4 : R ^ 5 * ‖z‖ ^ 4 ≤ R ^ 4 * ‖z‖ ^ 5 := by
        have :=
            mul_le_mul_of_nonneg_right hp1 (mul_nonneg (pow_nonneg hR.le 4) (pow_nonneg hz_pos.le
            4))
        linarith only [this]
      have hk3 : R ^ 5 * ‖z‖ ^ 3 ≤ R ^ 3 * ‖z‖ ^ 5 := by
        have :=
            mul_le_mul_of_nonneg_right hp2 (mul_nonneg (pow_nonneg hR.le 3) (pow_nonneg hz_pos.le
            3))
        linarith only [this]
      have hk2 : R ^ 5 * ‖z‖ ^ 2 ≤ R ^ 2 * ‖z‖ ^ 5 := by
        have :=
            mul_le_mul_of_nonneg_right hp3 (mul_nonneg (pow_nonneg hR.le 2) (pow_nonneg hz_pos.le
            2))
        linarith only [this]
      have hk1 : R ^ 5 * ‖z‖ ≤ R * ‖z‖ ^ 5 := by
        have := mul_le_mul_of_nonneg_right hp4 (mul_nonneg hR.le hz_pos.le)
        linarith only [this]
      have hmul_norm : R ^ 5 * ‖z‖ ^ 5 ≤
          |c₄| * (R ^ 5 * ‖z‖ ^ 4) + |c₃| * (R ^ 5 * ‖z‖ ^ 3) +
          |c₂| * (R ^ 5 * ‖z‖ ^ 2) + |c₁| * (R ^ 5 * ‖z‖) + |c₀| * R ^ 5 := by
        have := mul_le_mul_of_nonneg_left hnorm hR5_pos.le
        linarith only [this]
      have hstep : |c₄| * (R ^ 5 * ‖z‖ ^ 4) + |c₃| * (R ^ 5 * ‖z‖ ^ 3) +
          |c₂| * (R ^ 5 * ‖z‖ ^ 2) + |c₁| * (R ^ 5 * ‖z‖) + |c₀| * R ^ 5 ≤
          (|c₄| * R ^ 4 + |c₃| * R ^ 3 + |c₂| * R ^ 2 + |c₁| * R + |c₀|) * ‖z‖ ^ 5 := by
        have h4 := mul_le_mul_of_nonneg_left hk4 (abs_nonneg c₄)
        have h3 := mul_le_mul_of_nonneg_left hk3 (abs_nonneg c₃)
        have h2 := mul_le_mul_of_nonneg_left hk2 (abs_nonneg c₂)
        have h1 := mul_le_mul_of_nonneg_left hk1 (abs_nonneg c₁)
        have h0 := mul_le_mul_of_nonneg_left hp5 (abs_nonneg c₀)
        linarith only [h4, h3, h2, h1, h0]
      have hstrict : (|c₄| * R ^ 4 + |c₃| * R ^ 3 + |c₂| * R ^ 2 + |c₁| * R + |c₀|) * ‖z‖ ^ 5 <
          R ^ 5 * ‖z‖ ^ 5 := mul_lt_mul_of_pos_right hbound hz5_pos
      linarith only [hmul_norm, hstep, hstrict]
    have he1_gt : (2718 : ℝ) / 1000 < Real.exp 1 := by
      linarith only [Real.exp_one_gt_d9]
    have he2_gt : ((2718 : ℝ) / 1000) ^ 2 < Real.exp 2 := by
      have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      rw [h2]; exact pow_lt_pow_left₀ he1_gt (by norm_num) (by norm_num)
    have he3_gt : ((2718 : ℝ) / 1000) ^ 3 < Real.exp 3 := by
      have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      rw [h3]; exact pow_lt_pow_left₀ he1_gt (by norm_num) (by norm_num)
    have he4_gt : ((2718 : ℝ) / 1000) ^ 4 < Real.exp 4 := by
      have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      rw [h4]; exact pow_lt_pow_left₀ he1_gt (by norm_num) (by norm_num)
    have hexp_101 : (15 : ℝ) / 2 ≤ Real.exp ((101 : ℝ) / 50) := by
      have hstep : (51 : ℝ) / 50 ≤ Real.exp (1 / 50) := by
        linarith only [Real.add_one_le_exp ((1 : ℝ) / 50)]
      have hprod : ((2718 : ℝ) / 1000) ^ 2 * ((51 : ℝ) / 50) ≤ Real.exp 2 * Real.exp (1 / 50) :=
        mul_le_mul he2_gt.le hstep (by norm_num) (Real.exp_pos 2).le
      rw [← Real.exp_add, show (2 : ℝ) + 1 / 50 = (101 : ℝ) / 50 by norm_num] at hprod
      linarith only [hprod]
    have hexp_3 : (20 : ℝ) ≤ Real.exp 3 := by linarith only [he3_gt]
    have hexp_2 : (71 : ℝ) / 10 ≤ Real.exp 2 := by linarith only [he2_gt]
    have hexp_4 : (50 : ℝ) ≤ Real.exp 4 := by linarith only [he4_gt]
    have he1_ne : eps1_45 ≠ 0 := by
      intro h0; rw [h0, zero_mul] at heps1_mul; exact zero_ne_one heps1_mul
    have he1i_ne : eps1_inv ≠ 0 := by
      intro h0; rw [h0, mul_zero] at heps1_mul; exact zero_ne_one heps1_mul
    have he2_ne : eps2_45 ≠ 0 := by
      intro h0; rw [h0, zero_mul] at heps2_mul; exact zero_ne_one heps2_mul
    have he2i_ne : eps2_inv ≠ 0 := by
      intro h0; rw [h0, mul_zero] at heps2_mul; exact zero_ne_one heps2_mul
    intro w
    have hw_e1 : w eps1_45 ≤ (15 : ℝ) / 2 := by
      rw [← NumberField.InfinitePlace.norm_embedding_eq]
      apply hcauchy (w.embedding eps1_45) 1 37 77 (-14) 1 ((15 : ℝ) / 2) (by norm_num)
      · have h := congrArg w.embedding hP1
        simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero] at h
        generalize w.embedding eps1_45 = z at h ⊢
        push_cast; linear_combination h
      · norm_num
    have hw_e1i : w eps1_inv ≤ 20 := by
      rw [← NumberField.InfinitePlace.norm_embedding_eq]
      apply hcauchy (w.embedding eps1_inv) (-14) 77 37 1 1 20 (by norm_num)
      · have h := congrArg w.embedding hP1_inv
        simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero] at h
        generalize w.embedding eps1_inv = z at h ⊢
        push_cast; linear_combination h
      · norm_num
    have hw_e2 : w eps2_45 ≤ (71 : ℝ) / 10 := by
      rw [← NumberField.InfinitePlace.norm_embedding_eq]
      apply hcauchy (w.embedding eps2_45) 1 35 (-50) 39 (-1) ((71 : ℝ) / 10) (by norm_num)
      · have h := congrArg w.embedding hP2
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero] at h
        generalize w.embedding eps2_45 = z at h ⊢
        push_cast; linear_combination h
      · norm_num
    have hw_e2i : w eps2_inv ≤ 50 := by
      rw [← NumberField.InfinitePlace.norm_embedding_eq]
      apply hcauchy (w.embedding eps2_inv) (-39) 50 (-35) (-1) (-1) 50 (by norm_num)
      · have h := congrArg w.embedding hP2_inv
        simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero] at h
        generalize w.embedding eps2_inv = z at h ⊢
        push_cast; linear_combination h
      · norm_num
    have hpos_e1 : 0 < w eps1_45 := NumberField.InfinitePlace.pos_iff.mpr he1_ne
    have hpos_e1i : 0 < w eps1_inv := NumberField.InfinitePlace.pos_iff.mpr he1i_ne
    have hpos_e2 : 0 < w eps2_45 := NumberField.InfinitePlace.pos_iff.mpr he2_ne
    have hpos_e2i : 0 < w eps2_inv := NumberField.InfinitePlace.pos_iff.mpr he2i_ne
    have hlog_e1_ub : Real.log (w eps1_45) ≤ (101 : ℝ) / 50 :=
      (Real.log_le_iff_le_exp hpos_e1).mpr (hw_e1.trans hexp_101)
    have hlog_e1i_ub : Real.log (w eps1_inv) ≤ 3 :=
      (Real.log_le_iff_le_exp hpos_e1i).mpr (hw_e1i.trans hexp_3)
    have hlog_e2_ub : Real.log (w eps2_45) ≤ 2 :=
      (Real.log_le_iff_le_exp hpos_e2).mpr (hw_e2.trans hexp_2)
    have hlog_e2i_ub : Real.log (w eps2_inv) ≤ 4 :=
      (Real.log_le_iff_le_exp hpos_e2i).mpr (hw_e2i.trans hexp_4)
    have hw1_inv : w eps1_inv = (w eps1_45)⁻¹ := by
      have hm : w eps1_45 * w eps1_inv = 1 := by rw [← map_mul, heps1_mul, map_one]
      exact eq_inv_of_mul_eq_one_right hm
    have hw2_inv : w eps2_inv = (w eps2_45)⁻¹ := by
      have hm : w eps2_45 * w eps2_inv = 1 := by rw [← map_mul, heps2_mul, map_one]
      exact eq_inv_of_mul_eq_one_right hm
    rw [hw1_inv, Real.log_inv] at hlog_e1i_ub
    rw [hw2_inv, Real.log_inv] at hlog_e2i_ub
    exact ⟨by linarith only [hlog_e1i_ub], hlog_e1_ub, by linarith only [hlog_e2i_ub], hlog_e2_ub⟩
  rcases h_part1 with ⟨u₁, u₂, hu₁, hu₂, hnorm₁, hnorm₂⟩
  refine ⟨u₁, u₂, hu₁, hu₂, hnorm₁, hnorm₂, ?_⟩
  intro h_rk
  clear h_ok h_f eps1_inv eps2_inv heps1_mul heps2_mul
  classical
  have hcard_real : Fintype.card {w : NumberField.InfinitePlace K45 // w.IsReal} = 1 := by
    rw [← h_real]
  rcases Fintype.card_eq_one_iff.mp hcard_real with ⟨⟨w₀, hw₀_real⟩, hw₀_uniq⟩
  have hw₀_iff : ∀ w : NumberField.InfinitePlace K45, w.IsReal ↔ w = w₀ := by
    intro w
    constructor
    · intro hw; exact congrArg Subtype.val (hw₀_uniq ⟨w, hw⟩)
    · rintro rfl; exact hw₀_real
  have hcard_all : (Finset.univ : Finset (NumberField.InfinitePlace K45)).card = 3 := by
    rw [Finset.card_univ, NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      h_real, h_cplx]
  have hcard_erase : (Finset.univ.erase w₀ : Finset (NumberField.InfinitePlace K45)).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ w₀), hcard_all]
  rcases Finset.card_eq_two.mp hcard_erase with ⟨w₁, w₂, hw₁₂, herase_eq⟩
  have hw₁₀ : w₁ ≠ w₀ := (Finset.mem_erase.mp (herase_eq ▸ Finset.mem_insert_self w₁ {w₂})).1
  have hw₂₀ : w₂ ≠ w₀ :=
      (Finset.mem_erase.mp (herase_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂))).1
  have huniv_eq : (Finset.univ : Finset (NumberField.InfinitePlace K45)) = {w₀, w₁, w₂} := by
    rw [← herase_eq, Finset.insert_erase (Finset.mem_univ w₀)]
  have hw_cases : ∀ w : NumberField.InfinitePlace K45, w ≠ w₀ → w = w₁ ∨ w = w₂ := by
    intro w hw
    have hmem : w ∈ (Finset.univ.erase w₀ : Finset (NumberField.InfinitePlace K45)) :=
      Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩
    rw [herase_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem
  have hw₁_cplx : w₁.IsComplex :=
    NumberField.InfinitePlace.not_isReal_iff_isComplex.mp (fun hr => hw₁₀ ((hw₀_iff w₁).mp hr))
  have hw₂_cplx : w₂.IsComplex :=
    NumberField.InfinitePlace.not_isReal_iff_isComplex.mp (fun hr => hw₂₀ ((hw₀_iff w₂).mp hr))
  have hmult₀ : w₀.mult = 1 := NumberField.InfinitePlace.mult_isReal ⟨w₀, hw₀_real⟩
  have hmult₁ : w₁.mult = 2 := NumberField.InfinitePlace.mult_isComplex ⟨w₁, hw₁_cplx⟩
  have hmult₂ : w₂.mult = 2 := NumberField.InfinitePlace.mult_isComplex ⟨w₂, hw₂_cplx⟩
  let x₀ : ℝ := Real.log (w₀ eps1_45)
  let x₁ : ℝ := 2 * Real.log (w₁ eps1_45)
  let x₂ : ℝ := 2 * Real.log (w₂ eps1_45)
  let y₀ : ℝ := Real.log (w₀ eps2_45)
  let y₁ : ℝ := 2 * Real.log (w₁ eps2_45)
  let y₂ : ℝ := 2 * Real.log (w₂ eps2_45)
  let σ : {w : NumberField.InfinitePlace K45 // w ≠ w₀} ≃ Fin 2 :=
    { toFun := fun w => if w.1 = w₁ then 0 else 1
      invFun := fun j => if j = 0 then ⟨w₁, hw₁₀⟩ else ⟨w₂, hw₂₀⟩
      left_inv := fun ⟨w, hw⟩ => by
        rcases hw_cases w hw with rfl | rfl
        · simp
        · simp [hw₁₂.symm]
      right_inv := fun j => by
        fin_cases j
        · simp
        · simp [hw₁₂.symm] }
  let e : {w : NumberField.InfinitePlace K45 // w ≠ w₀} ≃ Fin (NumberField.Units.rank K45) :=
    σ.trans (finCongr h_rk.symm)
  let u_fam : Fin (NumberField.Units.rank K45) → (NumberField.RingOfIntegers K45)ˣ :=
    fun i => (![u₁, u₂] : Fin 2 → (NumberField.RingOfIntegers K45)ˣ) (i.cast h_rk)
  have hreg_eq : NumberField.Units.regOfFamily u_fam = |x₁ * y₂ - x₂ * y₁| := by
    rw [NumberField.Units.regOfFamily_eq_det u_fam w₀ e, ← Matrix.det_reindex_self σ,
      Matrix.det_fin_two]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, e,
      Equiv.trans_apply, Equiv.apply_symm_apply, u_fam, finCongr_apply, Fin.cast_cast,
      Fin.cast_refl, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ← NumberField.RingOfIntegers.coe_eq_algebraMap, hu₁, hu₂]
    have hσ0 : (σ.symm 0).1 = w₁ := by simp [σ]
    have hσ1 : (σ.symm 1).1 = w₂ := by simp [σ]
    rw [hσ0, hσ1, hmult₁, hmult₂]
    norm_num [x₁, x₂, y₁, y₂]
  have he1_ne : eps1_45 ≠ 0 := by
    intro h0; rw [h0, Algebra.norm_zero] at hnorm₁; norm_num at hnorm₁
  have he2_ne : eps2_45 ≠ 0 := by
    intro h0; rw [h0, Algebra.norm_zero] at hnorm₂; norm_num at hnorm₂
  have hw0_not_mem : w₀ ∉ ({w₁, w₂} : Finset (NumberField.InfinitePlace K45)) := by
    simp [hw₁₀.symm, hw₂₀.symm]
  have hw1_not_mem : w₁ ∉ ({w₂} : Finset (NumberField.InfinitePlace K45)) := by
    simp [hw₁₂]
  have hx_sum : x₀ + x₁ + x₂ = 0 := by
    have hprod := NumberField.InfinitePlace.prod_eq_abs_norm eps1_45
    rw [huniv_eq, Finset.prod_insert hw0_not_mem, Finset.prod_insert hw1_not_mem,
      Finset.prod_singleton, hmult₀, hmult₁, hmult₂, pow_one, hnorm₁] at hprod
    norm_num at hprod
    have h0p : 0 < w₀ eps1_45 := NumberField.InfinitePlace.pos_iff.mpr he1_ne
    have h1p : 0 < w₁ eps1_45 := NumberField.InfinitePlace.pos_iff.mpr he1_ne
    have h2p : 0 < w₂ eps1_45 := NumberField.InfinitePlace.pos_iff.mpr he1_ne
    have hlog := congrArg Real.log hprod
    rw [Real.log_mul h0p.ne' (mul_pos (pow_pos h1p 2) (pow_pos h2p 2)).ne',
      Real.log_mul (pow_pos h1p 2).ne' (pow_pos h2p 2).ne',
      Real.log_pow, Real.log_pow, Real.log_one] at hlog
    simp only [Nat.cast_ofNat] at hlog
    linarith only [hlog]
  have hy_sum : y₀ + y₁ + y₂ = 0 := by
    have hprod := NumberField.InfinitePlace.prod_eq_abs_norm eps2_45
    rw [huniv_eq, Finset.prod_insert hw0_not_mem, Finset.prod_insert hw1_not_mem,
      Finset.prod_singleton, hmult₀, hmult₁, hmult₂, pow_one, hnorm₂] at hprod
    norm_num at hprod
    have h0p : 0 < w₀ eps2_45 := NumberField.InfinitePlace.pos_iff.mpr he2_ne
    have h1p : 0 < w₁ eps2_45 := NumberField.InfinitePlace.pos_iff.mpr he2_ne
    have h2p : 0 < w₂ eps2_45 := NumberField.InfinitePlace.pos_iff.mpr he2_ne
    have hlog := congrArg Real.log hprod
    rw [Real.log_mul h0p.ne' (mul_pos (pow_pos h1p 2) (pow_pos h2p 2)).ne',
      Real.log_mul (pow_pos h1p 2).ne' (pow_pos h2p 2).ne',
      Real.log_pow, Real.log_pow, Real.log_one] at hlog
    simp only [Nat.cast_ofNat] at hlog
    linarith only [hlog]
  have h_sign_bound : ∀ z₀ z₁ z₂ a b : ℝ,
      0 ≤ a → 0 ≤ b → z₀ + z₁ + z₂ = 0 →
      -b ≤ z₀ → z₀ ≤ a → z₁ ≤ 2 * a → z₂ ≤ 2 * a →
      z₀ ^ 2 + z₁ ^ 2 + z₂ ^ 2 ≤ max (14 * a ^ 2) (2 * b ^ 2) := by
    intro z₀ z₁ z₂ a b ha hb hsum hlb h0u h1u h2u
    rcases le_total 0 z₀ with hz₀ | hz₀ <;>
    rcases le_total 0 z₁ with hz₁ | hz₁ <;>
    rcases le_total 0 z₂ with hz₂ | hz₂
    · exact le_max_of_le_left (by nlinarith only [hsum, hz₀, hz₁, hz₂, ha])
    · exact le_max_of_le_left (by nlinarith only [hsum, hz₀, hz₁, hz₂, h0u, h1u, ha])
    · exact le_max_of_le_left (by nlinarith only [hsum, hz₀, hz₁, hz₂, h0u, h2u, ha])
    · exact le_max_of_le_left (by nlinarith only [hsum, hz₀, hz₁, hz₂, h0u, ha])
    · exact le_max_of_le_right (by nlinarith only [hsum, hz₀, hz₁, hz₂, hlb, hb])
    · exact le_max_of_le_left (by nlinarith only [hsum, hz₀, hz₁, hz₂, h1u, ha])
    · exact le_max_of_le_left (by nlinarith only [hsum, hz₀, hz₁, hz₂, h2u, ha])
    · exact le_max_of_le_left (by nlinarith only [hsum, hz₀, hz₁, hz₂, ha])
  have hb_w0 := h_log_bounds w₀
  have hb_w1 := h_log_bounds w₁
  have hb_w2 := h_log_bounds w₂
  have hx_norm_sq : x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 ≤ (71407 : ℝ) / 1250 := by
    have h := h_sign_bound x₀ x₁ x₂ ((101 : ℝ) / 50) 3 (by norm_num) (by norm_num) hx_sum
      hb_w0.1 hb_w0.2.1 (by dsimp [x₁]; linarith only [hb_w1.2.1])
      (by dsimp [x₂]; linarith only [hb_w2.2.1])
    have hmax : max (14 * ((101 : ℝ) / 50) ^ 2) (2 * (3 : ℝ) ^ 2) = (71407 : ℝ) / 1250 := by
      norm_num
    linarith only [h, hmax]
  have hy_norm_sq : y₀ ^ 2 + y₁ ^ 2 + y₂ ^ 2 ≤ 56 := by
    have h := h_sign_bound y₀ y₁ y₂ 2 4 (by norm_num) (by norm_num) hy_sum
      hb_w0.2.2.1 hb_w0.2.2.2 (by dsimp [y₁]; linarith only [hb_w1.2.2.2])
      (by dsimp [y₂]; linarith only [hb_w2.2.2.2])
    have hmax : max (14 * (2 : ℝ) ^ 2) (2 * (4 : ℝ) ^ 2) = 56 := by norm_num
    linarith only [h, hmax]
  have hlagrange : 3 * (x₁ * y₂ - x₂ * y₁) ^ 2 + (x₀ * y₀ + x₁ * y₁ + x₂ * y₂) ^ 2 =
      (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2) * (y₀ ^ 2 + y₁ ^ 2 + y₂ ^ 2) := by
    have hx0 : x₀ = -(x₁ + x₂) := by linarith only [hx_sum]
    have hy0 : y₀ = -(y₁ + y₂) := by linarith only [hy_sum]
    rw [hx0, hy0]; ring
  have hprod_bound : (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2) * (y₀ ^ 2 + y₁ ^ 2 + y₂ ^ 2) ≤
      ((71407 : ℝ) / 1250) * 56 :=
    mul_le_mul hx_norm_sq hy_norm_sq (by positivity) (by norm_num)
  have hsq_lt : (x₁ * y₂ - x₂ * y₁) ^ 2 < (33 : ℝ) ^ 2 := by
    have hdot_nn : 0 ≤ (x₀ * y₀ + x₁ * y₁ + x₂ * y₂) ^ 2 := sq_nonneg _
    linarith only [hlagrange, hprod_bound, hdot_nn]
  rw [show (fun i : Fin (NumberField.Units.rank K45) =>
      (![u₁, u₂] : Fin 2 → (NumberField.RingOfIntegers K45)ˣ) (i.cast h_rk)) = u_fam from rfl,
    hreg_eq]
  exact abs_lt_of_sq_lt_sq hsq_lt (by norm_num)

end SingmastersConjecture
