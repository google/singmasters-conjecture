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
public import SingmastersConjecture.FourFive.KummerFastDefs
public import SingmastersConjecture.FourFive.Jacobian.Defs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Defs
public import SingmastersConjecture.FourFive.Jacobian.FiniteCerts.Defs

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 1000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_regulator_det_centered_bound :
    ∀ M : Matrix (Fin 4) (Fin 4) ℝ, M.IsSymm →
      |M 0 0 - (67 : ℝ) / 50| ≤ (2 : ℝ) / 125 →
      |M 1 1 - (22 : ℝ) / 25| ≤ (2 : ℝ) / 125 →
      |M 2 2 - (77 : ℝ) / 100| ≤ (2 : ℝ) / 125 →
      |M 3 3 - (39 : ℝ) / 50| ≤ (2 : ℝ) / 125 →
      |M 0 0 + 2 * M 0 1 + M 1 1 - (46 : ℝ) / 25| ≤ (2 : ℝ) / 125 →
      |M 0 0 + 2 * M 0 2 + M 2 2 - (46 : ℝ) / 25| ≤ (2 : ℝ) / 125 →
      |M 0 0 + 2 * M 0 3 + M 3 3 - (103 : ℝ) / 100| ≤ (2 : ℝ) / 125 →
      |M 1 1 + 2 * M 1 2 + M 2 2 - (31 : ℝ) / 25| ≤ (2 : ℝ) / 125 →
      |M 1 1 + 2 * M 1 3 + M 3 3 - (179 : ℝ) / 100| ≤ (2 : ℝ) / 125 →
      |M 2 2 + 2 * M 2 3 + M 3 3 - (81 : ℝ) / 100| ≤ (2 : ℝ) / 125 →
      M.det ≤ (17 : ℝ) / 50 :=
by
  have h_pure_M0 : ∀ x0 x1 x2 x3 y0 y1 y2 y3 : ℝ,
      y0 = 7 * x0 + x1 + x2 + 7 * x3 →
      y1 = 9 * x1 + 3 * x2 + 3 * x3 →
      y2 = 10 * x2 + 9 * x3 →
      y3 = 15 * x3 →
      54 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) ≤
        (67 : ℝ) / 50 * y0 ^ 2 + 22 / 25 * y1 ^ 2 + 77 / 100 * y2 ^ 2 + 39 / 50 * y3 ^ 2 +
        2 * (-19 / 100) * y0 * y1 + 2 * (-27 / 200) * y0 * y2 +
        2 * (-109 / 200) * y0 * y3 + 2 * (-41 / 200) * y1 * y2 +
        2 * (13 / 200) * y1 * y3 + 2 * (-37 / 100) * y2 * y3 := by
    intro x0 x1 x2 x3 y0 y1 y2 y3 hy0 hy1 hy2 hy3
    have hid :
        (67 : ℝ) / 50 * y0 ^ 2 + 22 / 25 * y1 ^ 2 + 77 / 100 * y2 ^ 2 + 39 / 50 * y3 ^ 2 +
          2 * (-19 / 100) * y0 * y1 + 2 * (-27 / 200) * y0 * y2 +
          2 * (-109 / 200) * y0 * y3 + 2 * (-41 / 200) * y1 * y2 +
          2 * (13 / 200) * y1 * y3 + 2 * (-37 / 100) * y2 * y3 -
          54 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) =
        (95 : ℝ) / 100 * x0 ^ 2 + 621 / 100 * x1 ^ 2 + 798 / 100 * x2 ^ 2 +
        439 / 100 * x3 ^ 2 + 259 / 100 * (x0 - x1) ^ 2 + 406 / 100 * (x0 - x2) ^ 2 +
        406 / 100 * (x0 - x3) ^ 2 + 302 / 100 * (x1 + x2) ^ 2 +
        338 / 100 * (x1 + x3) ^ 2 + 106 / 100 * (x2 - x3) ^ 2 := by
      rw [hy0, hy1, hy2, hy3]
      ring
    have ht : ∀ c z : ℝ, 0 ≤ c → 0 ≤ c * z ^ 2 := fun c z hc => mul_nonneg hc (sq_nonneg z)
    have hnn : 0 ≤
        (95 : ℝ) / 100 * x0 ^ 2 + 621 / 100 * x1 ^ 2 + 798 / 100 * x2 ^ 2 +
        439 / 100 * x3 ^ 2 + 259 / 100 * (x0 - x1) ^ 2 + 406 / 100 * (x0 - x2) ^ 2 +
        406 / 100 * (x0 - x3) ^ 2 + 302 / 100 * (x1 + x2) ^ 2 +
        338 / 100 * (x1 + x3) ^ 2 + 106 / 100 * (x2 - x3) ^ 2 :=
      add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg
          (ht _ _ (by norm_num)) (ht _ _ (by norm_num)))
          (ht _ _ (by norm_num))) (ht _ _ (by norm_num)))
          (ht _ _ (by norm_num))) (ht _ _ (by norm_num)))
          (ht _ _ (by norm_num))) (ht _ _ (by norm_num)))
          (ht _ _ (by norm_num))) (ht _ _ (by norm_num))
    linarith only [hid, hnn]
  have h_pure_y : ∀ x0 x1 x2 x3 y0 y1 y2 y3 : ℝ,
      y0 = 7 * x0 + x1 + x2 + 7 * x3 →
      y1 = 9 * x1 + 3 * x2 + 3 * x3 →
      y2 = 10 * x2 + 9 * x3 →
      y3 = 15 * x3 →
      y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 ≤
        605 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) := by
    intro x0 x1 x2 x3 y0 y1 y2 y3 hy0 hy1 hy2 hy3
    have hid :
        605 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) -
          (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2) =
        505 * x0 ^ 2 + 406 * x1 ^ 2 + 225 * x2 ^ 2 +
        (7 * x1 - x0) ^ 2 + (7 * x2 - x0) ^ 2 + (7 * x3 - 7 * x0) ^ 2 +
        (x2 - x1) ^ 2 + (x3 - 7 * x1) ^ 2 + (x3 - 7 * x2) ^ 2 +
        (9 * x2 - 3 * x1) ^ 2 + (9 * x3 - 3 * x1) ^ 2 + (3 * x3 - 3 * x2) ^ 2 +
        (10 * x3 - 9 * x2) ^ 2 := by
      rw [hy0, hy1, hy2, hy3]
      ring
    have ht : ∀ c z : ℝ, 0 ≤ c → 0 ≤ c * z ^ 2 := fun c z hc => mul_nonneg hc (sq_nonneg z)
    have hnn : 0 ≤
        505 * x0 ^ 2 + 406 * x1 ^ 2 + 225 * x2 ^ 2 +
        (7 * x1 - x0) ^ 2 + (7 * x2 - x0) ^ 2 + (7 * x3 - 7 * x0) ^ 2 +
        (x2 - x1) ^ 2 + (x3 - 7 * x1) ^ 2 + (x3 - 7 * x2) ^ 2 +
        (9 * x2 - 3 * x1) ^ 2 + (9 * x3 - 3 * x1) ^ 2 + (3 * x3 - 3 * x2) ^ 2 +
        (10 * x3 - 9 * x2) ^ 2 :=
      add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
          (ht _ _ (by norm_num)) (ht _ _ (by norm_num)))
          (ht _ _ (by norm_num))) (sq_nonneg _))
          (sq_nonneg _)) (sq_nonneg _))
          (sq_nonneg _)) (sq_nonneg _))
          (sq_nonneg _)) (sq_nonneg _))
          (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
    linarith only [hid, hnn]
  have h_pure_E : ∀ y0 y1 y2 y3 e00 e11 e22 e33 e01 e02 e03 e12 e13 e23 : ℝ,
      -(2 : ℝ) / 125 ≤ e00 → -(2 : ℝ) / 125 ≤ e11 →
      -(2 : ℝ) / 125 ≤ e22 → -(2 : ℝ) / 125 ≤ e33 →
      -(3 : ℝ) / 125 ≤ e01 → e01 ≤ 3 / 125 →
      -(3 : ℝ) / 125 ≤ e02 → e02 ≤ 3 / 125 →
      -(3 : ℝ) / 125 ≤ e03 → e03 ≤ 3 / 125 →
      -(3 : ℝ) / 125 ≤ e12 → e12 ≤ 3 / 125 →
      -(3 : ℝ) / 125 ≤ e13 → e13 ≤ 3 / 125 →
      -(3 : ℝ) / 125 ≤ e23 → e23 ≤ 3 / 125 →
      -(11 : ℝ) / 125 * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2) ≤
        e00 * y0 ^ 2 + e11 * y1 ^ 2 + e22 * y2 ^ 2 + e33 * y3 ^ 2 +
        2 * e01 * y0 * y1 + 2 * e02 * y0 * y2 + 2 * e03 * y0 * y3 +
        2 * e12 * y1 * y2 + 2 * e13 * y1 * y3 + 2 * e23 * y2 * y3 := by
    intro y0 y1 y2 y3 e00 e11 e22 e33 e01 e02 e03 e12 e13 e23
      h00l h11l h22l h33l h01l h01u h02l h02u h03l h03u h12l h12u h13l h13u h23l h23u
    have hdiag : ∀ a u : ℝ, -(2 : ℝ) / 125 ≤ a → 0 ≤ ((2 : ℝ) / 125 + a) * u ^ 2 :=
      fun a u ha => mul_nonneg (by linarith only [ha]) (sq_nonneg u)
    have hpair : ∀ a u v : ℝ, -(3 : ℝ) / 125 ≤ a → a ≤ 3 / 125 →
        0 ≤ (1 : ℝ) / 2 * (3 / 125 - a) * (u - v) ^ 2 +
            1 / 2 * (3 / 125 + a) * (u + v) ^ 2 :=
      fun a u v hal hau => add_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hau])) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hal])) (sq_nonneg _))
    have hid :
        (e00 * y0 ^ 2 + e11 * y1 ^ 2 + e22 * y2 ^ 2 + e33 * y3 ^ 2 +
          2 * e01 * y0 * y1 + 2 * e02 * y0 * y2 + 2 * e03 * y0 * y3 +
          2 * e12 * y1 * y2 + 2 * e13 * y1 * y3 + 2 * e23 * y2 * y3) +
          (11 : ℝ) / 125 * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2) =
        ((2 : ℝ) / 125 + e00) * y0 ^ 2 + ((2 : ℝ) / 125 + e11) * y1 ^ 2 +
        ((2 : ℝ) / 125 + e22) * y2 ^ 2 + ((2 : ℝ) / 125 + e33) * y3 ^ 2 +
        ((1 : ℝ) / 2 * (3 / 125 - e01) * (y0 - y1) ^ 2 +
          1 / 2 * (3 / 125 + e01) * (y0 + y1) ^ 2) +
        ((1 : ℝ) / 2 * (3 / 125 - e02) * (y0 - y2) ^ 2 +
          1 / 2 * (3 / 125 + e02) * (y0 + y2) ^ 2) +
        ((1 : ℝ) / 2 * (3 / 125 - e03) * (y0 - y3) ^ 2 +
          1 / 2 * (3 / 125 + e03) * (y0 + y3) ^ 2) +
        ((1 : ℝ) / 2 * (3 / 125 - e12) * (y1 - y2) ^ 2 +
          1 / 2 * (3 / 125 + e12) * (y1 + y2) ^ 2) +
        ((1 : ℝ) / 2 * (3 / 125 - e13) * (y1 - y3) ^ 2 +
          1 / 2 * (3 / 125 + e13) * (y1 + y3) ^ 2) +
        ((1 : ℝ) / 2 * (3 / 125 - e23) * (y2 - y3) ^ 2 +
          1 / 2 * (3 / 125 + e23) * (y2 + y3) ^ 2) := by
      ring
    have hnn : 0 ≤
        ((2 : ℝ) / 125 + e00) * y0 ^ 2 + ((2 : ℝ) / 125 + e11) * y1 ^ 2 +
        ((2 : ℝ) / 125 + e22) * y2 ^ 2 + ((2 : ℝ) / 125 + e33) * y3 ^ 2 +
        ((1 : ℝ) / 2 * (3 / 125 - e01) * (y0 - y1) ^ 2 +
          1 / 2 * (3 / 125 + e01) * (y0 + y1) ^ 2) +
        ((1 : ℝ) / 2 * (3 / 125 - e02) * (y0 - y2) ^ 2 +
          1 / 2 * (3 / 125 + e02) * (y0 + y2) ^ 2) +
        ((1 : ℝ) / 2 * (3 / 125 - e03) * (y0 - y3) ^ 2 +
          1 / 2 * (3 / 125 + e03) * (y0 + y3) ^ 2) +
        ((1 : ℝ) / 2 * (3 / 125 - e12) * (y1 - y2) ^ 2 +
          1 / 2 * (3 / 125 + e12) * (y1 + y2) ^ 2) +
        ((1 : ℝ) / 2 * (3 / 125 - e13) * (y1 - y3) ^ 2 +
          1 / 2 * (3 / 125 + e13) * (y1 + y3) ^ 2) +
        ((1 : ℝ) / 2 * (3 / 125 - e23) * (y2 - y3) ^ 2 +
          1 / 2 * (3 / 125 + e23) * (y2 + y3) ^ 2) :=
      add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg
          (hdiag e00 y0 h00l) (hdiag e11 y1 h11l))
          (hdiag e22 y2 h22l)) (hdiag e33 y3 h33l))
          (hpair e01 y0 y1 h01l h01u)) (hpair e02 y0 y2 h02l h02u))
          (hpair e03 y0 y3 h03l h03u)) (hpair e12 y1 y2 h12l h12u))
          (hpair e13 y1 y3 h13l h13u)) (hpair e23 y2 y3 h23l h23u)
    linarith only [hid, hnn]
  have h_quad_form : ∀ (A : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 4 → ℝ),
      (∀ i j : Fin 4, A j i = A i j) →
      u ⬝ᵥ A.mulVec u =
        A 0 0 * u 0 ^ 2 + A 1 1 * u 1 ^ 2 + A 2 2 * u 2 ^ 2 + A 3 3 * u 3 ^ 2 +
        2 * A 0 1 * u 0 * u 1 + 2 * A 0 2 * u 0 * u 2 + 2 * A 0 3 * u 0 * u 3 +
        2 * A 1 2 * u 1 * u 2 + 2 * A 1 3 * u 1 * u 3 + 2 * A 2 3 * u 2 * u 3 := by
    intro A u hAs
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
    rw [hAs 0 1, hAs 0 2, hAs 0 3, hAs 1 2, hAs 1 3, hAs 2 3]
    ring
  have h_amgm4 : ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
      256 * (a * b * c * d) ≤ (a + b + c + d) ^ 4 := by
    intro a b c d ha hb hc hd
    have h01 : 4 * (a * b) ≤ (a + b) ^ 2 := by
      have : 0 ≤ (a - b) ^ 2 := sq_nonneg _
      linarith only [this]
    have h23 : 4 * (c * d) ≤ (c + d) ^ 2 := by
      have : 0 ≤ (c - d) ^ 2 := sq_nonneg _
      linarith only [this]
    have hprod1 : 16 * (a * b * c * d) ≤ ((a + b) * (c + d)) ^ 2 := by
      calc 16 * (a * b * c * d)
          = (4 * (a * b)) * (4 * (c * d)) := by ring
        _ ≤ (a + b) ^ 2 * (c + d) ^ 2 :=
            mul_le_mul h01 h23 (mul_nonneg (by norm_num) (mul_nonneg hc hd)) (sq_nonneg _)
        _ = ((a + b) * (c + d)) ^ 2 := by ring
    have hpair : 4 * ((a + b) * (c + d)) ≤ (a + b + c + d) ^ 2 := by
      have : 0 ≤ ((a + b) - (c + d)) ^ 2 := sq_nonneg _
      linarith only [this]
    have hsq : 16 * ((a + b) * (c + d)) ^ 2 ≤ (a + b + c + d) ^ 4 := by
      have hp := pow_le_pow_left₀
        (mul_nonneg (by norm_num) (mul_nonneg (add_nonneg ha hb) (add_nonneg hc hd))) hpair 2
      calc 16 * ((a + b) * (c + d)) ^ 2
          = (4 * ((a + b) * (c + d))) ^ 2 := by ring
        _ ≤ ((a + b + c + d) ^ 2) ^ 2 := hp
        _ = (a + b + c + d) ^ 4 := by ring
    linarith only [hprod1, hsq]
  intro M hMsymm h00 h11 h22 h33 h01 h02 h03 h12 h13 h23
  let M₀ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
    ![![(67 : ℝ) / 50, -(19 : ℝ) / 100, -(27 : ℝ) / 200, -(109 : ℝ) / 200],
      ![-(19 : ℝ) / 100, (22 : ℝ) / 25, -(41 : ℝ) / 200, (13 : ℝ) / 200],
      ![-(27 : ℝ) / 200, -(41 : ℝ) / 200, (77 : ℝ) / 100, -(37 : ℝ) / 100],
      ![-(109 : ℝ) / 200, (13 : ℝ) / 200, -(37 : ℝ) / 100, (39 : ℝ) / 50]]
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
    ![![7, 0, 0, 0],
      ![1, 9, 0, 0],
      ![1, 3, 10, 0],
      ![7, 3, 9, 15]]
  let E : Matrix (Fin 4) (Fin 4) ℝ := M - M₀
  let N : Matrix (Fin 4) (Fin 4) ℝ := B * M * B.transpose
  have hB_tri : B.BlockTriangular ⇑OrderDual.toDual := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact False.elim (by revert hij; decide)
      | rfl
  have hB_det : B.det = 9450 := by
    rw [Matrix.det_of_isLowerTriangular B hB_tri, Fin.prod_univ_four]
    rw [show B 0 0 = 7 from rfl, show B 1 1 = 9 from rfl,
      show B 2 2 = 10 from rfl, show B 3 3 = 15 from rfl]
    norm_num
  have hN_det : N.det = 9450 ^ 2 * M.det := by
    dsimp only [N]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hB_det]
    ring
  have hN_herm : N.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [N]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hMsymm.eq, Matrix.mul_assoc]
  have hb00 := abs_le.mp h00
  have hb11 := abs_le.mp h11
  have hb22 := abs_le.mp h22
  have hb33 := abs_le.mp h33
  have hb01 := abs_le.mp h01
  have hb02 := abs_le.mp h02
  have hb03 := abs_le.mp h03
  have hb12 := abs_le.mp h12
  have hb13 := abs_le.mp h13
  have hb23 := abs_le.mp h23
  have hM0_00 : M₀ 0 0 = 67 / 50 := rfl
  have hM0_11 : M₀ 1 1 = 22 / 25 := rfl
  have hM0_22 : M₀ 2 2 = 77 / 100 := rfl
  have hM0_33 : M₀ 3 3 = 39 / 50 := rfl
  have hM0_01 : M₀ 0 1 = -19 / 100 := rfl
  have hM0_02 : M₀ 0 2 = -27 / 200 := rfl
  have hM0_03 : M₀ 0 3 = -109 / 200 := rfl
  have hM0_12 : M₀ 1 2 = -41 / 200 := rfl
  have hM0_13 : M₀ 1 3 = 13 / 200 := rfl
  have hM0_23 : M₀ 2 3 = -37 / 100 := rfl
  have hM0_symm : ∀ i j : Fin 4, M₀ j i = M₀ i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have hE00 : -(2 : ℝ) / 125 ≤ E 0 0 ∧ E 0 0 ≤ 2 / 125 := by
    simp only [E, Matrix.sub_apply, hM0_00]
    constructor <;> linarith only [hb00.1, hb00.2]
  have hE11 : -(2 : ℝ) / 125 ≤ E 1 1 ∧ E 1 1 ≤ 2 / 125 := by
    simp only [E, Matrix.sub_apply, hM0_11]
    constructor <;> linarith only [hb11.1, hb11.2]
  have hE22 : -(2 : ℝ) / 125 ≤ E 2 2 ∧ E 2 2 ≤ 2 / 125 := by
    simp only [E, Matrix.sub_apply, hM0_22]
    constructor <;> linarith only [hb22.1, hb22.2]
  have hE33 : -(2 : ℝ) / 125 ≤ E 3 3 ∧ E 3 3 ≤ 2 / 125 := by
    simp only [E, Matrix.sub_apply, hM0_33]
    constructor <;> linarith only [hb33.1, hb33.2]
  have hE01 : -(3 : ℝ) / 125 ≤ E 0 1 ∧ E 0 1 ≤ 3 / 125 := by
    simp only [E, Matrix.sub_apply, hM0_01]
    constructor <;> linarith only [hb00.1, hb00.2, hb11.1, hb11.2, hb01.1, hb01.2]
  have hE02 : -(3 : ℝ) / 125 ≤ E 0 2 ∧ E 0 2 ≤ 3 / 125 := by
    simp only [E, Matrix.sub_apply, hM0_02]
    constructor <;> linarith only [hb00.1, hb00.2, hb22.1, hb22.2, hb02.1, hb02.2]
  have hE03 : -(3 : ℝ) / 125 ≤ E 0 3 ∧ E 0 3 ≤ 3 / 125 := by
    simp only [E, Matrix.sub_apply, hM0_03]
    constructor <;> linarith only [hb00.1, hb00.2, hb33.1, hb33.2, hb03.1, hb03.2]
  have hE12 : -(3 : ℝ) / 125 ≤ E 1 2 ∧ E 1 2 ≤ 3 / 125 := by
    simp only [E, Matrix.sub_apply, hM0_12]
    constructor <;> linarith only [hb11.1, hb11.2, hb22.1, hb22.2, hb12.1, hb12.2]
  have hE13 : -(3 : ℝ) / 125 ≤ E 1 3 ∧ E 1 3 ≤ 3 / 125 := by
    simp only [E, Matrix.sub_apply, hM0_13]
    constructor <;> linarith only [hb11.1, hb11.2, hb33.1, hb33.2, hb13.1, hb13.2]
  have hE23 : -(3 : ℝ) / 125 ≤ E 2 3 ∧ E 2 3 ≤ 3 / 125 := by
    simp only [E, Matrix.sub_apply, hM0_23]
    constructor <;> linarith only [hb22.1, hb22.2, hb33.1, hb33.2, hb23.1, hb23.2]
  have hE_symm : ∀ i j : Fin 4, E j i = E i j := by
    intro i j
    simp only [E, Matrix.sub_apply, hMsymm.apply i j, hM0_symm i j]
  have hN_psd : N.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hN_herm, fun x => ?_⟩
    let y : Fin 4 → ℝ := B.transpose.mulVec x
    have hvec : Matrix.vecMul x B = y := by
      dsimp only [y]
      rw [← Matrix.vecMul_transpose B.transpose x, Matrix.transpose_transpose]
    have hquad : star x ⬝ᵥ N.mulVec x = y ⬝ᵥ M₀.mulVec y + y ⬝ᵥ E.mulVec y := by
      have hM_eq : M = M₀ + E := (add_sub_cancel M₀ M).symm
      rw [star_trivial]
      calc x ⬝ᵥ N.mulVec x
          = x ⬝ᵥ (B * (M * B.transpose)).mulVec x := by dsimp only [N]; rw [Matrix.mul_assoc]
        _ = x ⬝ᵥ B.mulVec ((M * B.transpose).mulVec x) := by rw [Matrix.mulVec_mulVec]
        _ = Matrix.vecMul x B ⬝ᵥ (M * B.transpose).mulVec x := Matrix.dotProduct_mulVec x B _
        _ = y ⬝ᵥ M.mulVec y := by rw [hvec, Matrix.mulVec_mulVec]
        _ = y ⬝ᵥ (M₀ + E).mulVec y := by rw [hM_eq]
        _ = y ⬝ᵥ M₀.mulVec y + y ⬝ᵥ E.mulVec y := by rw [Matrix.add_mulVec, dotProduct_add]
    have hy0 : y 0 = 7 * x 0 + x 1 + x 2 + 7 * x 3 := by
      simp only [y, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.transpose_apply]
      rw [show B 0 0 = 7 from rfl, show B 1 0 = 1 from rfl,
        show B 2 0 = 1 from rfl, show B 3 0 = 7 from rfl]
      ring
    have hy1 : y 1 = 9 * x 1 + 3 * x 2 + 3 * x 3 := by
      simp only [y, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.transpose_apply]
      rw [show B 0 1 = 0 from rfl, show B 1 1 = 9 from rfl,
        show B 2 1 = 3 from rfl, show B 3 1 = 3 from rfl]
      ring
    have hy2 : y 2 = 10 * x 2 + 9 * x 3 := by
      simp only [y, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.transpose_apply]
      rw [show B 0 2 = 0 from rfl, show B 1 2 = 0 from rfl,
        show B 2 2 = 10 from rfl, show B 3 2 = 9 from rfl]
      ring
    have hy3 : y 3 = 15 * x 3 := by
      simp only [y, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.transpose_apply]
      rw [show B 0 3 = 0 from rfl, show B 1 3 = 0 from rfl,
        show B 2 3 = 0 from rfl, show B 3 3 = 15 from rfl]
      ring
    have hM0_lb : 54 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ≤ y ⬝ᵥ M₀.mulVec y := by
      rw [h_quad_form M₀ y hM0_symm, hM0_00, hM0_11, hM0_22, hM0_33,
        hM0_01, hM0_02, hM0_03, hM0_12, hM0_13, hM0_23]
      exact h_pure_M0 (x 0) (x 1) (x 2) (x 3) (y 0) (y 1) (y 2) (y 3) hy0 hy1 hy2 hy3
    have hy_ub : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 ≤
        605 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) :=
      h_pure_y (x 0) (x 1) (x 2) (x 3) (y 0) (y 1) (y 2) (y 3) hy0 hy1 hy2 hy3
    have hE_lb : -(11 : ℝ) / 125 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) ≤ y ⬝ᵥ E.mulVec y := by
      rw [h_quad_form E y hE_symm]
      exact h_pure_E (y 0) (y 1) (y 2) (y 3) (E 0 0) (E 1 1) (E 2 2) (E 3 3)
        (E 0 1) (E 0 2) (E 0 3) (E 1 2) (E 1 3) (E 2 3)
        hE00.1 hE11.1 hE22.1 hE33.1
        hE01.1 hE01.2 hE02.1 hE02.2 hE03.1 hE03.2
        hE12.1 hE12.2 hE13.1 hE13.2 hE23.1 hE23.2
    have hx_nn : 0 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 :=
      add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
    rw [hquad]
    linarith only [hM0_lb, hy_ub, hE_lb, hx_nn]
  have hN_trace_eq : N.trace =
      -111 * M 0 0 - 36 * M 1 1 - 84 * M 2 2 - 60 * M 3 3 +
      33 * (M 0 0 + 2 * M 0 1 + M 1 1) + 73 * (M 0 0 + 2 * M 0 2 + M 2 2) +
      105 * (M 0 0 + 2 * M 0 3 + M 3 3) + 57 * (M 1 1 + 2 * M 1 2 + M 2 2) +
      45 * (M 1 1 + 2 * M 1 3 + M 3 3) + 135 * (M 2 2 + 2 * M 2 3 + M 3 3) := by
    simp only [N, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four, Matrix.mul_apply,
      Matrix.transpose_apply]
    rw [show B 0 0 = 7 from rfl, show B 0 1 = 0 from rfl, show B 0 2 = 0 from rfl, show B 0 3 =
        0 from rfl,
      show B 1 0 = 1 from rfl, show B 1 1 = 9 from rfl, show B 1 2 = 0 from rfl, show B 1 3 =
          0 from rfl,
      show B 2 0 = 1 from rfl, show B 2 1 = 3 from rfl, show B 2 2 = 10 from rfl, show B 2 3 =
          0 from rfl,
      show B 3 0 = 7 from rfl, show B 3 1 = 3 from rfl, show B 3 2 = 9 from rfl, show B 3 3 =
          15 from rfl]
    rw [hMsymm.apply 0 1, hMsymm.apply 0 2, hMsymm.apply 0 3,
      hMsymm.apply 1 2, hMsymm.apply 1 3, hMsymm.apply 2 3]
    ring
  have hN_trace_ub : N.trace ≤ 284 := by
    linarith only [hN_trace_eq, hb00.1, hb11.1, hb22.1, hb33.1,
      hb01.2, hb02.2, hb03.2, hb12.2, hb13.2, hb23.2]
  let ev := hN_psd.isHermitian.eigenvalues
  have hev_nn : ∀ i : Fin 4, 0 ≤ ev i := hN_psd.eigenvalues_nonneg
  have hN_det_ev : N.det = ev 0 * ev 1 * ev 2 * ev 3 := by
    rw [hN_psd.isHermitian.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq, Fin.prod_univ_four]
    rfl
  have hN_trace_ev : N.trace = ev 0 + ev 1 + ev 2 + ev 3 := by
    rw [hN_psd.isHermitian.trace_eq_sum_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq, Fin.sum_univ_four]
    rfl
  have hN_trace_nn : 0 ≤ N.trace := by
    rw [hN_trace_ev]
    linarith only [hev_nn 0, hev_nn 1, hev_nn 2, hev_nn 3]
  have hAMGM : 256 * N.det ≤ N.trace ^ 4 := by
    rw [hN_det_ev, hN_trace_ev]
    exact h_amgm4 (ev 0) (ev 1) (ev 2) (ev 3) (hev_nn 0) (hev_nn 1) (hev_nn 2) (hev_nn 3)
  have htrace_pow : N.trace ^ 4 ≤ (284 : ℝ) ^ 4 :=
    pow_le_pow_left₀ hN_trace_nn hN_trace_ub 4
  have hnum : (284 : ℝ) ^ 4 ≤ (17 : ℝ) / 50 * (256 * 9450 ^ 2) := by norm_num
  linarith only [hN_det, hAMGM, htrace_pow, hnum]

end SingmastersConjecture
