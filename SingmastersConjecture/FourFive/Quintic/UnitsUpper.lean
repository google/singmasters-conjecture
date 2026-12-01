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
public import SingmastersConjecture.FourFive.Quintic.Signature

/-!
# Fundamental Unit Candidates and Regulator Upper Bound for `K45`

Proves `eps1_45` and `eps2_45` are units with regulator upper bound.
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 400000 in
-- Combined 5x5 norm, Cauchy root-bound, and regulator matrix computations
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
  have h_f := QuinticAux.theta45_rel
  let eps1_inv : K45 := theta45 ^ 4 - 6 * theta45 ^ 2 + theta45 + 8
  let eps2_inv : K45 := theta45 ^ 4 - 2 * theta45 ^ 3 - theta45 ^ 2 + theta45 + 3
  have heps1_mul : eps1_45 * eps1_inv = 1 := by
    simp only [eps1_45, eps1_inv]
    linear_combination (theta45 ^ 3 + 2 * theta45 ^ 2 - 3 * theta45 - 5) * h_f
  have heps2_mul : eps2_45 * eps2_inv = 1 := by
    simp only [eps2_45, eps2_inv]
    linear_combination (theta45 ^ 3 - 2 * theta45 - 2) * h_f
  have h_part1 : ∃ (u₁ u₂ : (NumberField.RingOfIntegers K45)ˣ),
      ((u₁ : NumberField.RingOfIntegers K45) : K45) = eps1_45 ∧
      ((u₂ : NumberField.RingOfIntegers K45) : K45) = eps2_45 ∧
      Algebra.norm ℚ eps1_45 = -1 ∧ Algebra.norm ℚ eps2_45 = 1 := by
    let C := QuinticAux.companionMat45
    have hC2 : C ^ 2 = !![0, 0, 0, -5, 0; 0, 0, 0, -4, -5; 1, 0, 0, 0, -4;
        0, 1, 0, 5, 0; 0, 0, 1, 0, 5] := by decide
    have hC3 : C ^ 3 = !![0, 0, -5, 0, -25; 0, 0, -4, -5, -20; 0, 0, 0, -4, -5;
        1, 0, 5, 0, 21; 0, 1, 0, 5, 0] := by rw [pow_succ, hC2]; decide
    have hC4 : C ^ 4 = !![0, -5, 0, -25, 0; 0, -4, -5, -20, -25; 0, 0, -4, -5, -20;
        0, 5, 0, 21, -5; 1, 0, 5, 0, 21] := by rw [pow_succ, hC3]; decide
    let M₁ : Matrix (Fin 5) (Fin 5) ℤ :=
      C ^ 4 + (2 : ℤ) • C ^ 3 + (-2 : ℤ) • C ^ 2 + (-4 : ℤ) • C + (-3 : ℤ) • 1
    let M₂ : Matrix (Fin 5) (Fin 5) ℤ :=
      C ^ 4 + (2 : ℤ) • C ^ 3 + (-2 : ℤ) • C ^ 2 + (-5 : ℤ) • C + (-3 : ℤ) • 1
    have hM₁_eq : M₁ = !![-3, -5, -10, -15, -30; -4, -7, -13, -22, -39;
        -2, -4, -7, -13, -22; 2, 3, 6, 8, 17; 1, 2, 3, 6, 8] := by
      dsimp only [M₁]; rw [hC2, hC3, hC4]; decide
    have hM₂_eq : M₂ = !![-3, -5, -10, -15, -25; -5, -7, -13, -22, -35;
        -2, -5, -7, -13, -22; 2, 3, 5, 8, 12; 1, 2, 3, 5, 8] := by
      dsimp only [M₂]; rw [hC2, hC3, hC4]; decide
    have hdet₁ : M₁.det = -1 := by
      rw [hM₁_eq, QuinticAux.det5_eq]
      simp only [Matrix.det_fin_three, Fin.sum_univ_five, Fin.sum_univ_four, Matrix.submatrix_apply]
      decide
    have hdet₂ : M₂.det = 1 := by
      rw [hM₂_eq, QuinticAux.det5_eq]
      simp only [Matrix.det_fin_three, Fin.sum_univ_five, Fin.sum_univ_four, Matrix.submatrix_apply]
      decide
    have hθ_mem : theta45 ∈ ZTheta45 := Algebra.subset_adjoin (Set.mem_singleton theta45)
    have hpoly_mem : ∀ a b c d e : ℤ,
        (a : K45) * theta45 ^ 4 + (b : K45) * theta45 ^ 3 + (c : K45) * theta45 ^ 2 +
          (d : K45) * theta45 + (e : K45) ∈ integralClosure ℤ K45 := fun a b c d e => by
      rw [h_ok]
      exact ZTheta45.add_mem (ZTheta45.add_mem (ZTheta45.add_mem (ZTheta45.add_mem
        (ZTheta45.mul_mem (ZTheta45.intCast_mem a) (ZTheta45.pow_mem hθ_mem 4))
        (ZTheta45.mul_mem (ZTheta45.intCast_mem b) (ZTheta45.pow_mem hθ_mem 3)))
        (ZTheta45.mul_mem (ZTheta45.intCast_mem c) (ZTheta45.pow_mem hθ_mem 2)))
        (ZTheta45.mul_mem (ZTheta45.intCast_mem d) hθ_mem)) (ZTheta45.intCast_mem e)
    let x₁ : NumberField.RingOfIntegers K45 := ⟨eps1_45, by
      rw [show eps1_45 = (1 : ℤ) * theta45 ^ 4 + (2 : ℤ) * theta45 ^ 3 + (-2 : ℤ) * theta45 ^ 2 +
        (-4 : ℤ) * theta45 + (-3 : ℤ) by simp only [eps1_45]; push_cast; ring]
      exact hpoly_mem 1 2 (-2) (-4) (-3)⟩
    let y₁ : NumberField.RingOfIntegers K45 := ⟨eps1_inv, by
      rw [show eps1_inv = (1 : ℤ) * theta45 ^ 4 + (0 : ℤ) * theta45 ^ 3 + (-6 : ℤ) * theta45 ^ 2 +
        (1 : ℤ) * theta45 + (8 : ℤ) by push_cast; ring]
      exact hpoly_mem 1 0 (-6) 1 8⟩
    let x₂ : NumberField.RingOfIntegers K45 := ⟨eps2_45, by
      rw [show eps2_45 = (1 : ℤ) * theta45 ^ 4 + (2 : ℤ) * theta45 ^ 3 + (-2 : ℤ) * theta45 ^ 2 +
        (-5 : ℤ) * theta45 + (-3 : ℤ) by simp only [eps2_45]; push_cast; ring]
      exact hpoly_mem 1 2 (-2) (-5) (-3)⟩
    let y₂ : NumberField.RingOfIntegers K45 := ⟨eps2_inv, by
      rw [show eps2_inv = (1 : ℤ) * theta45 ^ 4 + (-2 : ℤ) * theta45 ^ 3 + (-1 : ℤ) * theta45 ^ 2 +
        (1 : ℤ) * theta45 + (3 : ℤ) by push_cast; ring]
      exact hpoly_mem 1 (-2) (-1) 1 3⟩
    let u₁ := Units.mkOfMulEqOne x₁ y₁ (NumberField.RingOfIntegers.ext heps1_mul)
    let u₂ := Units.mkOfMulEqOne x₂ y₂ (NumberField.RingOfIntegers.ext heps2_mul)
    let b5 : Module.Basis (Fin 5) ℚ K45 :=
      (AdjoinRoot.powerBasis (QuinticAux.polyF45_ne_zero ℚ)).basis.reindex
        (finCongr (by rw [AdjoinRoot.powerBasis_dim, QuinticAux.polyF45_natDegree]))
    have hLMθ : Algebra.leftMulMatrix b5 theta45 = C.map (Int.castRingHom ℚ) := by
      ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul]
      have hcol : theta45 * b5 j = ∑ k : Fin 5, ((C.map (Int.castRingHom ℚ)) k j) • b5 k := by
        have hb : ∀ k : Fin 5, b5 k = theta45 ^ (k : ℕ) := fun k => by
          simp [b5, AdjoinRoot.powerBasis_gen, theta45]
        fin_cases j <;> simp [Fin.sum_univ_five, hb, C, QuinticAux.companionMat45,
          Algebra.smul_def, Int.coe_castRingHom]
        · ring
        · ring
        · ring
        · linear_combination h_f
      rw [hcol, map_sum, Finsupp.finsetSum_apply]
      simp [map_smul, b5.repr_self, Finsupp.single_apply]
    have hnorm_deg4 : ∀ (a₄ a₃ a₂ a₁ a₀ : ℤ) (M : Matrix (Fin 5) (Fin 5) ℤ),
        M = a₄ • C ^ 4 + a₃ • C ^ 3 + a₂ • C ^ 2 + a₁ • C + a₀ • 1 →
        Algebra.norm ℚ (a₄ • theta45 ^ 4 + a₃ • theta45 ^ 3 + a₂ • theta45 ^ 2 +
          a₁ • theta45 + a₀ • (1 : K45)) = (M.det : ℚ) := by
      intro a₄ a₃ a₂ a₁ a₀ M hM
      rw [Algebra.norm_eq_matrix_det b5, hM]
      have hLM : Algebra.leftMulMatrix b5 (a₄ • theta45 ^ 4 + a₃ • theta45 ^ 3 +
          a₂ • theta45 ^ 2 + a₁ • theta45 + a₀ • (1 : K45)) =
          (Int.castRingHom ℚ).mapMatrix (a₄ • C ^ 4 + a₃ • C ^ 3 + a₂ • C ^ 2 +
            a₁ • C + a₀ • 1) := by
        simp only [map_add, map_zsmul, map_one, map_pow, hLMθ]; rfl
      rw [hLM, ← RingHom.map_det, Int.coe_castRingHom]
    have hnorm₁ : Algebra.norm ℚ eps1_45 = -1 := by
      rw [show eps1_45 = (1 : ℤ) • theta45 ^ 4 + (2 : ℤ) • theta45 ^ 3 + (-2 : ℤ) • theta45 ^ 2 +
        (-4 : ℤ) • theta45 + (-3 : ℤ) • (1 : K45) by simp [eps1_45, zsmul_eq_mul]; ring,
        hnorm_deg4 1 2 (-2) (-4) (-3) M₁ (by simp only [M₁, one_zsmul]), hdet₁]; norm_num
    have hnorm₂ : Algebra.norm ℚ eps2_45 = 1 := by
      rw [show eps2_45 = (1 : ℤ) • theta45 ^ 4 + (2 : ℤ) • theta45 ^ 3 + (-2 : ℤ) • theta45 ^ 2 +
        (-5 : ℤ) • theta45 + (-3 : ℤ) • (1 : K45) by simp [eps2_45, zsmul_eq_mul]; ring,
        hnorm_deg4 1 2 (-2) (-5) (-3) M₂ (by simp only [M₂, one_zsmul]), hdet₂]; norm_num
    exact ⟨u₁, u₂, rfl, rfl, hnorm₁, hnorm₂⟩
  have h_log_bounds : ∀ w : NumberField.InfinitePlace K45,
      (-3 : ℝ) ≤ Real.log (w eps1_45) ∧ Real.log (w eps1_45) ≤ (101 : ℝ) / 50 ∧
      (-4 : ℝ) ≤ Real.log (w eps2_45) ∧ Real.log (w eps2_45) ≤ 2 := by
    have he1_2 : eps1_45 ^ 2 =
        3 * theta45 ^ 4 + 3 * theta45 ^ 3 - 12 * theta45 ^ 2 - 17 * theta45 - 11 := by
      simp only [eps1_45]
      linear_combination (theta45 ^ 3 + 4 * theta45 ^ 2 + 5 * theta45 + 4) * h_f
    have he1_3 : eps1_45 ^ 3 =
        -39 * theta45 ^ 4 - 70 * theta45 ^ 3 + 69 * theta45 ^ 2 + 136 * theta45 + 103 := by
      calc eps1_45 ^ 3 = eps1_45 * eps1_45 ^ 2 := by ring
        _ = _ := by rw [he1_2]; simp only [eps1_45]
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
    have hP1 : eps1_45 ^ 5 + 1 * eps1_45 ^ 4 + 37 * eps1_45 ^ 3 + 77 * eps1_45 ^ 2 +
        (-14) * eps1_45 + 1 = 0 := by
      rw [he1_5, he1_4, he1_3, he1_2]; simp only [eps1_45]; ring
    have hP2 : eps2_45 ^ 5 + 1 * eps2_45 ^ 4 + 35 * eps2_45 ^ 3 + (-50) * eps2_45 ^ 2 +
        39 * eps2_45 + (-1) = 0 := by
      rw [he2_5, he2_4, he2_3, he2_2]; simp only [eps2_45]; ring
    have hrecip : ∀ (x y c₄ c₃ c₂ c₁ c₀ : K45), x * y = 1 → (c₀ = 1 ∨ c₀ = -1) →
        x ^ 5 + c₄ * x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀ = 0 →
        y ^ 5 + (c₀ * c₁) * y ^ 4 + (c₀ * c₂) * y ^ 3 + (c₀ * c₃) * y ^ 2 +
          (c₀ * c₄) * y + c₀ = 0 := by
      intro x y c₄ c₃ c₂ c₁ c₀ hxy hc₀ hP
      have h : c₀ * y ^ 5 * (x ^ 5 + c₄ * x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀) = 0 := by
        rw [hP, mul_zero]
      have h1 : c₀ * y ^ 5 * (x ^ 5 + c₄ * x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀) =
          c₀ * ((x * y) ^ 5 + c₄ * y * (x * y) ^ 4 + c₃ * y ^ 2 * (x * y) ^ 3 +
            c₂ * y ^ 3 * (x * y) ^ 2 + c₁ * y ^ 4 * (x * y)) + c₀ ^ 2 * y ^ 5 := by ring
      rw [h1, hxy] at h
      rcases hc₀ with rfl | rfl <;> linear_combination h
    have hP1_inv := hrecip eps1_45 eps1_inv 1 37 77 (-14) 1 heps1_mul (Or.inl rfl) hP1
    have hP2_inv := hrecip eps2_45 eps2_inv 1 35 (-50) 39 (-1) heps2_mul (Or.inr rfl) hP2
    have hcauchy : ∀ (z : ℂ) (c₄ c₃ c₂ c₁ c₀ R : ℝ), 0 < R →
        z ^ 5 + (c₄ : ℂ) * z ^ 4 + (c₃ : ℂ) * z ^ 3 + (c₂ : ℂ) * z ^ 2 +
          (c₁ : ℂ) * z + (c₀ : ℂ) = 0 →
        |c₄| * R ^ 4 + |c₃| * R ^ 3 + |c₂| * R ^ 2 + |c₁| * R + |c₀| < R ^ 5 →
        ‖z‖ ≤ R := by
      intro z c₄ c₃ c₂ c₁ c₀ R hR hz hbound
      have hz5 : z ^ 5 = -((c₄ : ℂ) * z ^ 4 + (c₃ : ℂ) * z ^ 3 + (c₂ : ℂ) * z ^ 2 +
          (c₁ : ℂ) * z + (c₀ : ℂ)) := by linear_combination hz
      have hnorm : ‖z‖ ^ 5 ≤ |c₄| * ‖z‖ ^ 4 + |c₃| * ‖z‖ ^ 3 + |c₂| * ‖z‖ ^ 2 +
          |c₁| * ‖z‖ + |c₀| := by
        rw [← norm_pow, hz5, norm_neg]
        have h4 := norm_add_le ((c₄ : ℂ) * z ^ 4 + (c₃ : ℂ) * z ^ 3 + (c₂ : ℂ) * z ^ 2 +
          (c₁ : ℂ) * z) (c₀ : ℂ)
        have h3 := norm_add_le ((c₄ : ℂ) * z ^ 4 + (c₃ : ℂ) * z ^ 3 + (c₂ : ℂ) * z ^ 2)
          ((c₁ : ℂ) * z)
        have h2 := norm_add_le ((c₄ : ℂ) * z ^ 4 + (c₃ : ℂ) * z ^ 3) ((c₂ : ℂ) * z ^ 2)
        have h1 := norm_add_le ((c₄ : ℂ) * z ^ 4) ((c₃ : ℂ) * z ^ 3)
        simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] at h1 h2 h3 h4
        linarith only [h1, h2, h3, h4]
      by_contra hlt; push Not at hlt
      have hk : ∀ k : ℕ, k ≤ 5 → R ^ 5 * ‖z‖ ^ k ≤ R ^ k * ‖z‖ ^ 5 := fun k hk => by
        have hpow : R ^ (5 - k) ≤ ‖z‖ ^ (5 - k) := pow_le_pow_left₀ hR.le hlt.le (5 - k)
        calc R ^ 5 * ‖z‖ ^ k = R ^ k * R ^ (5 - k) * ‖z‖ ^ k := by
              rw [← pow_add, Nat.add_sub_of_le hk]
          _ ≤ R ^ k * ‖z‖ ^ (5 - k) * ‖z‖ ^ k := by gcongr
          _ = R ^ k * ‖z‖ ^ 5 := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
      have h4 := mul_le_mul_of_nonneg_left (hk 4 (by omega)) (abs_nonneg c₄)
      have h3 := mul_le_mul_of_nonneg_left (hk 3 (by omega)) (abs_nonneg c₃)
      have h2 := mul_le_mul_of_nonneg_left (hk 2 (by omega)) (abs_nonneg c₂)
      have h1 := mul_le_mul_of_nonneg_left (hk 1 (by omega)) (abs_nonneg c₁)
      have h0 := mul_le_mul_of_nonneg_left (hk 0 (by omega)) (abs_nonneg c₀)
      have hm := mul_le_mul_of_nonneg_left hnorm (pow_nonneg hR.le 5)
      have hs := mul_lt_mul_of_pos_right hbound (pow_pos (hR.trans hlt) 5)
      linarith only [hm, h4, h3, h2, h1, h0, hs]
    have he1_gt : (2718 : ℝ) / 1000 < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have hexp_pow : ∀ n : ℕ, ((2718 : ℝ) / 1000) ^ n ≤ Real.exp n := fun n => by
      rw [← mul_one (n : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) he1_gt.le n
    have hexp_101 : (15 : ℝ) / 2 ≤ Real.exp ((101 : ℝ) / 50) := by
      have h := mul_le_mul (hexp_pow 2) (by linarith only [Real.add_one_le_exp ((1 : ℝ) / 50)] :
        (51 : ℝ) / 50 ≤ Real.exp (1 / 50)) (by norm_num) (Real.exp_pos 2).le
      rw [← Real.exp_add] at h; norm_num at h ⊢; linarith only [h]
    have hexp_3 : (20 : ℝ) ≤ Real.exp 3 := by linarith only [hexp_pow 3]
    have hexp_2 : (71 : ℝ) / 10 ≤ Real.exp 2 := by linarith only [hexp_pow 2]
    have hexp_4 : (50 : ℝ) ≤ Real.exp 4 := by linarith only [hexp_pow 4]
    have he1_ne : eps1_45 ≠ 0 :=
      fun h => by rw [h, zero_mul] at heps1_mul; exact zero_ne_one heps1_mul
    have he1i_ne : eps1_inv ≠ 0 :=
      fun h => by rw [h, mul_zero] at heps1_mul; exact zero_ne_one heps1_mul
    have he2_ne : eps2_45 ≠ 0 :=
      fun h => by rw [h, zero_mul] at heps2_mul; exact zero_ne_one heps2_mul
    have he2i_ne : eps2_inv ≠ 0 :=
      fun h => by rw [h, mul_zero] at heps2_mul; exact zero_ne_one heps2_mul
    have hlog_ub : ∀ (w : NumberField.InfinitePlace K45) (x : K45) (c₄ c₃ c₂ c₁ c₀ : ℤ)
        (R B : ℝ), x ≠ 0 → 0 < R → R ≤ Real.exp B →
        x ^ 5 + (c₄ : K45) * x ^ 4 + (c₃ : K45) * x ^ 3 + (c₂ : K45) * x ^ 2 +
          (c₁ : K45) * x + (c₀ : K45) = 0 →
        |(c₄ : ℝ)| * R ^ 4 + |(c₃ : ℝ)| * R ^ 3 + |(c₂ : ℝ)| * R ^ 2 +
          |(c₁ : ℝ)| * R + |(c₀ : ℝ)| < R ^ 5 →
        Real.log (w x) ≤ B := by
      intro w x c₄ c₃ c₂ c₁ c₀ R B hx hR hRB hP hbd
      refine (Real.log_le_iff_le_exp (NumberField.InfinitePlace.pos_iff.mpr hx)).mpr ?_
      refine le_trans ?_ hRB
      rw [← NumberField.InfinitePlace.norm_embedding_eq]
      apply hcauchy (w.embedding x) c₄ c₃ c₂ c₁ c₀ R hR _ hbd
      have h := congrArg w.embedding hP
      simp only [map_add, map_mul, map_pow, map_intCast, map_zero] at h
      simpa only [← Complex.ofReal_intCast] using h
    intro w
    have h1u : Real.log (w eps1_45) ≤ 101 / 50 := by
      apply hlog_ub w eps1_45 1 37 77 (-14) 1 (15 / 2) (101 / 50) he1_ne (by norm_num) hexp_101
      · push_cast; exact hP1
      · norm_num
    have h1l : Real.log (w eps1_inv) ≤ 3 := by
      apply hlog_ub w eps1_inv (-14) 77 37 1 1 20 3 he1i_ne (by norm_num) hexp_3
      · push_cast; linear_combination hP1_inv
      · norm_num
    have h2u : Real.log (w eps2_45) ≤ 2 := by
      apply hlog_ub w eps2_45 1 35 (-50) 39 (-1) (71 / 10) 2 he2_ne (by norm_num) hexp_2
      · push_cast; exact hP2
      · norm_num
    have h2l : Real.log (w eps2_inv) ≤ 4 := by
      apply hlog_ub w eps2_inv (-39) 50 (-35) (-1) (-1) 50 4 he2i_ne (by norm_num) hexp_4
      · push_cast; linear_combination hP2_inv
      · norm_num
    have hw1 : w eps1_inv = (w eps1_45)⁻¹ :=
      eq_inv_of_mul_eq_one_right (by rw [← map_mul, heps1_mul, map_one])
    have hw2 : w eps2_inv = (w eps2_45)⁻¹ :=
      eq_inv_of_mul_eq_one_right (by rw [← map_mul, heps2_mul, map_one])
    rw [hw1, Real.log_inv] at h1l
    rw [hw2, Real.log_inv] at h2l
    exact ⟨by linarith only [h1l], h1u, by linarith only [h2l], h2u⟩
  rcases h_part1 with ⟨u₁, u₂, hu₁, hu₂, hnorm₁, hnorm₂⟩
  refine ⟨u₁, u₂, hu₁, hu₂, hnorm₁, hnorm₂, fun h_rk => ?_⟩
  classical
  obtain ⟨w₀, w₁, w₂, _, _, _, h01, h02, h12, _, hm1, hm2, hw_all, hlog_sum⟩ :=
    QuinticAux.places_K45 h_real h_cplx
  let x₀ : ℝ := Real.log (w₀ eps1_45); let x₁ : ℝ := 2 * Real.log (w₁ eps1_45)
  let x₂ : ℝ := 2 * Real.log (w₂ eps1_45)
  let y₀ : ℝ := Real.log (w₀ eps2_45); let y₁ : ℝ := 2 * Real.log (w₁ eps2_45)
  let y₂ : ℝ := 2 * Real.log (w₂ eps2_45)
  have hw_cases : ∀ w : NumberField.InfinitePlace K45, w ≠ w₀ → w = w₁ ∨ w = w₂ := fun w hw =>
    (hw_all w).resolve_left hw
  let σ : {w : NumberField.InfinitePlace K45 // w ≠ w₀} ≃ Fin 2 :=
    { toFun := fun w => if w.1 = w₁ then 0 else 1
      invFun := fun j => if j = 0 then ⟨w₁, h01.symm⟩ else ⟨w₂, h02.symm⟩
      left_inv := fun ⟨w, hw⟩ => by rcases hw_cases w hw with rfl | rfl <;> simp [h12.symm]
      right_inv := fun j => by fin_cases j <;> simp [h12.symm] }
  let e := σ.trans (finCongr h_rk.symm)
  let u_fam : Fin (NumberField.Units.rank K45) → (NumberField.RingOfIntegers K45)ˣ :=
    fun i => (![u₁, u₂] : Fin 2 → (NumberField.RingOfIntegers K45)ˣ) (i.cast h_rk)
  have hreg_eq : NumberField.Units.regOfFamily u_fam = |x₁ * y₂ - x₂ * y₁| := by
    rw [NumberField.Units.regOfFamily_eq_det u_fam w₀ e, ← Matrix.det_reindex_self σ,
      Matrix.det_fin_two]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, e, Equiv.trans_apply,
      Equiv.apply_symm_apply, u_fam, finCongr_apply, Fin.cast_cast, Fin.cast_refl, id_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ← NumberField.RingOfIntegers.coe_eq_algebraMap, hu₁, hu₂]
    have hσ0 : (σ.symm 0).1 = w₁ := by simp [σ]
    have hσ1 : (σ.symm 1).1 = w₂ := by simp [σ]
    rw [hσ0, hσ1, hm1, hm2]; norm_num [x₁, x₂, y₁, y₂]
  have hx_sum : x₀ + x₁ + x₂ = 0 := hlog_sum eps1_45 (by rw [hnorm₁]; norm_num)
  have hy_sum : y₀ + y₁ + y₂ = 0 := hlog_sum eps2_45 (by rw [hnorm₂]; norm_num)
  have h_sign_bound : ∀ z₀ z₁ z₂ a b : ℝ, 0 ≤ a → 0 ≤ b → z₀ + z₁ + z₂ = 0 →
      -b ≤ z₀ → z₀ ≤ a → z₁ ≤ 2 * a → z₂ ≤ 2 * a →
      z₀ ^ 2 + z₁ ^ 2 + z₂ ^ 2 ≤ max (14 * a ^ 2) (2 * b ^ 2) := by
    intro z₀ z₁ z₂ a b ha hb hsum hlb h0u h1u h2u
    rcases le_total 0 z₀ with hz₀ | hz₀ <;> rcases le_total 0 z₁ with hz₁ | hz₁ <;>
      rcases le_total 0 z₂ with hz₂ | hz₂
    · exact le_max_of_le_left (by nlinarith only [hsum, hz₀, hz₁, hz₂, ha])
    · exact le_max_of_le_left (by nlinarith only [hsum, hz₀, hz₁, hz₂, h0u, h1u, ha])
    · exact le_max_of_le_left (by nlinarith only [hsum, hz₀, hz₁, hz₂, h0u, h2u, ha])
    · exact le_max_of_le_left (by nlinarith only [hsum, hz₀, hz₁, hz₂, h0u, ha])
    · exact le_max_of_le_right (by nlinarith only [hsum, hz₀, hz₁, hz₂, hlb, hb])
    · exact le_max_of_le_left (by nlinarith only [hsum, hz₀, hz₁, hz₂, h1u, ha])
    · exact le_max_of_le_left (by nlinarith only [hsum, hz₀, hz₁, hz₂, h2u, ha])
    · exact le_max_of_le_left (by nlinarith only [hsum, hz₀, hz₁, hz₂, ha])
  have hb0 := h_log_bounds w₀; have hb1 := h_log_bounds w₁; have hb2 := h_log_bounds w₂
  have hx_norm_sq : x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 ≤ (71407 : ℝ) / 1250 := by
    have h := h_sign_bound x₀ x₁ x₂ (101 / 50) 3 (by norm_num) (by norm_num) hx_sum hb0.1 hb0.2.1
      (by dsimp [x₁]; linarith only [hb1.2.1]) (by dsimp [x₂]; linarith only [hb2.2.1])
    have hmax : max (14 * ((101 : ℝ) / 50) ^ 2) (2 * (3 : ℝ) ^ 2) = 71407 / 1250 := by norm_num
    linarith only [h, hmax]
  have hy_norm_sq : y₀ ^ 2 + y₁ ^ 2 + y₂ ^ 2 ≤ 56 := by
    have h := h_sign_bound y₀ y₁ y₂ 2 4 (by norm_num) (by norm_num) hy_sum hb0.2.2.1 hb0.2.2.2
      (by dsimp [y₁]; linarith only [hb1.2.2.2]) (by dsimp [y₂]; linarith only [hb2.2.2.2])
    have hmax : max (14 * (2 : ℝ) ^ 2) (2 * (4 : ℝ) ^ 2) = 56 := by norm_num
    linarith only [h, hmax]
  have hlagrange : 3 * (x₁ * y₂ - x₂ * y₁) ^ 2 + (x₀ * y₀ + x₁ * y₁ + x₂ * y₂) ^ 2 =
      (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2) * (y₀ ^ 2 + y₁ ^ 2 + y₂ ^ 2) := by
    have hx0 : x₀ = -(x₁ + x₂) := by linarith only [hx_sum]
    have hy0 : y₀ = -(y₁ + y₂) := by linarith only [hy_sum]
    rw [hx0, hy0]; ring
  have hsq_lt : (x₁ * y₂ - x₂ * y₁) ^ 2 < (33 : ℝ) ^ 2 := by
    have hp := mul_le_mul hx_norm_sq hy_norm_sq (by positivity) (by norm_num)
    linarith only [hlagrange, hp, sq_nonneg (x₀ * y₀ + x₁ * y₁ + x₂ * y₂)]
  rw [show (fun i : Fin (NumberField.Units.rank K45) =>
      (![u₁, u₂] : Fin 2 → (NumberField.RingOfIntegers K45)ˣ) (i.cast h_rk)) = u_fam from rfl,
    hreg_eq]
  exact abs_lt_of_sq_lt_sq hsq_lt (by norm_num)

end SingmastersConjecture
