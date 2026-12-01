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
public import SingmastersConjecture.FourFive.Baker.Common

@[expose] public section

namespace SingmastersConjecture
theorem matrix_inv_row_sum_bound_of_col_prod (n : ℕ) (hn : 1 ≤ n)
    (U : Matrix (Fin n) (Fin n) ℝ) (hU : U.det ≠ 0)
    (C c : ℝ) (hC : 0 < C) (hc : 0 < c)
    (hprod : ∏ k : Fin n, Real.sqrt (∑ j : Fin n, U j k ^ 2) ≤ C * |U.det|)
    (hcol : ∀ k : Fin n, c ≤ Real.sqrt (∑ j : Fin n, U j k ^ 2)) :
    ∀ k : Fin n, ∑ j : Fin n, |U⁻¹ k j| ≤ (n : ℝ) * C / c := by
  have _ := hn; have _ := hC; intro k; let rU := fun m => Real.sqrt (∑ i : Fin n, U i m ^ 2)
  refine (Finset.sum_le_sum (g := fun _ => C / c) fun j _ => ?_).trans_eq (by simp [mul_div_assoc])
  let B := U.transpose.updateRow k (Pi.single j (1 : ℝ))
  have hinv : U⁻¹ k j = (U.det)⁻¹ * B.det := (by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]; congr 1
    rw [← Matrix.transpose_apply U.adjugate j k, Matrix.adjugate_transpose, Matrix.adjugate_apply])
  have hBdet : |B.det| ≤ ∏ m ∈ Finset.univ.erase k, rU m := (abs_det_le_prod_row_norm B).trans_eq
    (by rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), show Real.sqrt
        (∑ i, B k i ^ 2) = 1 by simp [B, Pi.single_apply, ite_pow], one_mul]
        exact Finset.prod_congr rfl fun m hm => by
          simp [B, rU, Matrix.updateRow_ne (Finset.mem_erase.mp hm).1])
  rw [hinv, abs_mul, abs_inv, inv_mul_eq_div, div_le_div_iff₀ (abs_pos.mpr hU) hc]
  exact (mul_le_mul hBdet (hcol k) hc.le ((abs_nonneg _).trans hBdet)).trans
    ((Finset.prod_erase_mul Finset.univ rU (Finset.mem_univ k)).symm ▸ hprod)
end SingmastersConjecture
