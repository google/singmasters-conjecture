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

@[expose] public section

namespace SingmastersConjecture

theorem matrix_inv_row_sum_bound_of_col_prod (n : ℕ) (hn : 1 ≤ n)
    (U : Matrix (Fin n) (Fin n) ℝ) (hU : U.det ≠ 0)
    (C c : ℝ) (hC : 0 < C) (hc : 0 < c)
    (hprod : ∏ k : Fin n, Real.sqrt (∑ j : Fin n, U j k ^ 2) ≤ C * |U.det|)
    (hcol : ∀ k : Fin n, c ≤ Real.sqrt (∑ j : Fin n, U j k ^ 2)) :
    ∀ k : Fin n, ∑ j : Fin n, |U⁻¹ k j| ≤ (n : ℝ) * C / c :=
by
  have _ := hn
  have _ := hC
  have hadamard : ∀ B : Matrix (Fin n) (Fin n) ℝ,
      |B.det| ≤ ∏ m : Fin n, Real.sqrt (∑ i : Fin n, B m i ^ 2) := by
    intro B
    let r : Fin n → ℝ := fun m => Real.sqrt (∑ i : Fin n, B m i ^ 2)
    have hsum_nn : ∀ m : Fin n, 0 ≤ ∑ i : Fin n, B m i ^ 2 :=
      fun m => Finset.sum_nonneg fun i _ => sq_nonneg (B m i)
    have hr_nn : ∀ m : Fin n, 0 ≤ r m := fun m => Real.sqrt_nonneg _
    by_cases hzero : ∃ m₀ : Fin n, r m₀ = 0
    · rcases hzero with ⟨m₀, hm₀⟩
      have hsum0 : ∑ i : Fin n, B m₀ i ^ 2 = 0 :=
        (Real.sqrt_eq_zero (hsum_nn m₀)).mp hm₀
      have hrow0 : ∀ i : Fin n, B m₀ i = 0 := fun i => by
        have hsq0 : B m₀ i ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (B m₀ j))).mp hsum0 i
            (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp hsq0
      have hdet0 : B.det = 0 := Matrix.det_eq_zero_of_row_eq_zero m₀ hrow0
      rw [hdet0, abs_zero]
      exact Finset.prod_nonneg fun m _ => hr_nn m
    · push Not at hzero
      have hr_pos : ∀ m : Fin n, 0 < r m :=
        fun m => lt_of_le_of_ne (hr_nn m) (Ne.symm (hzero m))
      let Btilde : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun m => (r m)⁻¹) * B
      let A : Matrix (Fin n) (Fin n) ℝ := Btilde * Btilde.conjTranspose
      have hBtilde_det : Btilde.det = (∏ m : Fin n, r m)⁻¹ * B.det := by
        simp only [Btilde, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_inv_distrib]
      have hA_det : A.det = Btilde.det ^ 2 := by
        simp only [A, Matrix.det_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.det_transpose, sq]
      have hA_diag : ∀ m : Fin n, A m m = 1 := by
        intro m
        have hr_sq : r m ^ 2 = ∑ i : Fin n, B m i ^ 2 := Real.sq_sqrt (hsum_nn m)
        have hr_sq_ne : r m ^ 2 ≠ 0 := pow_ne_zero 2 (hr_pos m).ne'
        calc
          A m m = ∑ i : Fin n, Btilde m i * Btilde m i := by
            simp only [A, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply,
              Matrix.transpose_apply]
          _ = ∑ i : Fin n, ((r m)⁻¹ * B m i) * ((r m)⁻¹ * B m i) := by
            simp only [Btilde, Matrix.diagonal_mul]
          _ = ∑ i : Fin n, (r m ^ 2)⁻¹ * B m i ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← inv_pow]
            ring
          _ = (r m ^ 2)⁻¹ * ∑ i : Fin n, B m i ^ 2 := (Finset.mul_sum _ _ _).symm
          _ = (r m ^ 2)⁻¹ * r m ^ 2 := by rw [hr_sq]
          _ = 1 := inv_mul_cancel₀ hr_sq_ne
      have hA_trace : A.trace = (n : ℝ) := by
        change ∑ m : Fin n, A m m = (n : ℝ)
        simp only [hA_diag, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      have hA_psd : A.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose Btilde
      let hA_herm : A.IsHermitian := hA_psd.isHermitian
      have hdet_eig : A.det = ∏ i : Fin n, hA_herm.eigenvalues i :=
        hA_herm.det_eq_prod_eigenvalues
      have htr_eig : A.trace = ∑ i : Fin n, hA_herm.eigenvalues i :=
        hA_herm.trace_eq_sum_eigenvalues
      have hBtilde_sq_le : Btilde.det ^ 2 ≤ 1 := by
        calc
          Btilde.det ^ 2 = A.det := hA_det.symm
          _ = ∏ i : Fin n, hA_herm.eigenvalues i := hdet_eig
          _ ≤ ∏ i : Fin n, Real.exp (hA_herm.eigenvalues i - 1) := by
            refine Finset.prod_le_prod (fun i _ => hA_psd.eigenvalues_nonneg i) fun i _ => ?_
            simpa only [sub_add_cancel] using Real.add_one_le_exp (hA_herm.eigenvalues i - 1)
          _ = Real.exp (∑ i : Fin n, (hA_herm.eigenvalues i - 1)) := (Real.exp_sum _ _).symm
          _ = Real.exp ((∑ i : Fin n, hA_herm.eigenvalues i) - (n : ℝ)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
          _ = Real.exp ((n : ℝ) - (n : ℝ)) := by rw [← htr_eig, hA_trace]
          _ = 1 := by rw [sub_self, Real.exp_zero]
      have hBtilde_abs_le : |Btilde.det| ≤ 1 := by
        have h1 : |Btilde.det| ^ 2 ≤ 1 := by rwa [sq_abs]
        nlinarith [abs_nonneg Btilde.det]
      set P : ℝ := ∏ m : Fin n, r m
      have hP_pos : 0 < P := Finset.prod_pos fun m _ => hr_pos m
      have hdiv_le : |B.det| / P ≤ 1 := by
        calc
          |B.det| / P = P⁻¹ * |B.det| := (inv_mul_eq_div P |B.det|).symm
          _ = |P⁻¹| * |B.det| := by rw [abs_inv, abs_of_pos hP_pos]
          _ = |P⁻¹ * B.det| := (abs_mul P⁻¹ B.det).symm
          _ = |Btilde.det| := by rw [hBtilde_det]
          _ ≤ 1 := hBtilde_abs_le
      exact (div_le_one hP_pos).mp hdiv_le
  intro k
  let rU : Fin n → ℝ := fun m => Real.sqrt (∑ i : Fin n, U i m ^ 2)
  have hentry : ∀ j : Fin n, |U⁻¹ k j| ≤ C / c := by
    intro j
    let B : Matrix (Fin n) (Fin n) ℝ := U.transpose.updateRow k (Pi.single j (1 : ℝ))
    have hinv_eq : U⁻¹ k j = (U.det)⁻¹ * B.det := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
      congr 1
      calc
        U.adjugate k j = U.adjugate.transpose j k := (Matrix.transpose_apply U.adjugate j k).symm
        _ = U.transpose.adjugate j k := by rw [Matrix.adjugate_transpose]
        _ = B.det := Matrix.adjugate_apply U.transpose j k
    have habs_inv : |U⁻¹ k j| = |B.det| / |U.det| := by
      rw [hinv_eq, abs_mul, abs_inv, inv_mul_eq_div]
    have hB_row_k : Real.sqrt (∑ i : Fin n, B k i ^ 2) = 1 := by
      have hsum1 : ∑ i : Fin n, B k i ^ 2 = 1 := by
        have hterm : ∀ i : Fin n, B k i ^ 2 = if i = j then (1 : ℝ) else 0 := by
          intro i
          simp only [B, Matrix.updateRow_self, Pi.single_apply]
          split_ifs <;> norm_num
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum1, Real.sqrt_one]
    have hB_row_ne : ∀ m ∈ (Finset.univ : Finset (Fin n)).erase k,
        Real.sqrt (∑ i : Fin n, B m i ^ 2) = rU m := by
      intro m hm
      have hmk : m ≠ k := (Finset.mem_erase.mp hm).1
      simp only [B, rU, Matrix.updateRow_ne hmk, Matrix.transpose_apply]
    have hB_prod : ∏ m : Fin n, Real.sqrt (∑ i : Fin n, B m i ^ 2) =
        ∏ m ∈ (Finset.univ : Finset (Fin n)).erase k, rU m := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun m => Real.sqrt (∑ i : Fin n, B m i ^ 2)) (Finset.mem_univ k)]
      rw [hB_row_k, one_mul]
      exact Finset.prod_congr rfl hB_row_ne
    have hB_det_le : |B.det| ≤ ∏ m ∈ (Finset.univ : Finset (Fin n)).erase k, rU m := by
      rw [← hB_prod]
      exact hadamard B
    have hrk_pos : 0 < rU k := lt_of_lt_of_le hc (hcol k)
    have hcross : |B.det| * c ≤ C * |U.det| := by
      calc
        |B.det| * c ≤ |B.det| * rU k := mul_le_mul_of_nonneg_left (hcol k) (abs_nonneg _)
        _ = rU k * |B.det| := mul_comm _ _
        _ ≤ rU k * ∏ m ∈ (Finset.univ : Finset (Fin n)).erase k, rU m :=
          mul_le_mul_of_nonneg_left hB_det_le hrk_pos.le
        _ = ∏ m : Fin n, rU m := Finset.mul_prod_erase Finset.univ rU (Finset.mem_univ k)
        _ ≤ C * |U.det| := hprod
    rw [habs_inv, div_le_div_iff₀ (abs_pos.mpr hU) hc]
    exact hcross
  calc
    ∑ j : Fin n, |U⁻¹ k j| ≤ (Finset.univ : Finset (Fin n)).card • (C / c) :=
      Finset.sum_le_card_nsmul _ _ _ (fun j _ => hentry j)
    _ = (n : ℝ) * (C / c) := by rw [Finset.card_fin, nsmul_eq_mul]
    _ = (n : ℝ) * C / c := (mul_div_assoc (n : ℝ) C c).symm

end SingmastersConjecture
