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
public import SingmastersConjecture.FourFive.Matveev
public import SingmastersConjecture.FourFive.Baker.Common

@[expose] public section

namespace SingmastersConjecture

private lemma remak_subgauss_coeff (m : ℕ) :
    2 * (1 ^ (2 * m) + 3 ^ (2 * m) + 5 ^ (2 * m) + 7 ^ (2 * m) + 9 ^ (2 * m) : ℝ) /
      ((2 * m).factorial : ℝ) ≤ 10 * (33 / 2 : ℝ) ^ m / (m.factorial : ℝ) := by
  have hind : ∀ n : ℕ, 3 ≤ n → 162 ^ n * n.factorial ≤ 33 ^ n * (2 * n).factorial := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => rw [Nat.factorial_succ, show Nat.factorial 2 = 2 from rfl,
        show Nat.factorial 6 = 720 from rfl]; norm_num
    | succ k _ ih =>
      calc 162 ^ (k + 1) * (k + 1).factorial = 162 * (k + 1) * (162 ^ k * k.factorial) := by
            rw [pow_succ, Nat.factorial_succ]; ring
        _ ≤ 66 * (2 * k + 1) * (k + 1) * (33 ^ k * (2 * k).factorial) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right (k + 1) (by omega)) ih
        _ = 33 ^ (k + 1) * (2 * (k + 1)).factorial := by
            rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ,
              Nat.factorial_succ, pow_succ]; ring
  match m with
  | 0 => norm_num
  | 1 => rw [mul_one, Nat.factorial_one, show Nat.factorial 2 = 2 from rfl]; norm_num
  | 2 => rw [show 2 * 2 = 4 by rfl, show Nat.factorial 2 = 2 from rfl,
      show Nat.factorial 4 = 24 from rfl]; norm_num
  | k + 3 =>
    have hb (c : ℝ) (h0 : 0 ≤ c) (h9 : c ≤ 9) : c ^ (2 * (k + 3)) ≤ (81 : ℝ) ^ (k + 3) :=
      (pow_le_pow_left₀ h0 h9 _).trans_eq (by rw [pow_mul]; norm_num)
    have hnum : (1 : ℝ) ^ (2 * (k + 3)) + 3 ^ (2 * (k + 3)) + 5 ^ (2 * (k + 3)) +
        7 ^ (2 * (k + 3)) + 9 ^ (2 * (k + 3)) ≤ 5 * (81 : ℝ) ^ (k + 3) := by
      linarith only [hb 1 (by norm_num) (by norm_num), hb 3 (by norm_num) (by norm_num),
        hb 5 (by norm_num) (by norm_num), hb 7 (by norm_num) (by norm_num),
        hb 9 (by norm_num) le_rfl]
    have hfac1 : (0 : ℝ) < ((k + 3).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hfac2 : (0 : ℝ) < ((2 * (k + 3)).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hnat : ((162 : ℝ) ^ (k + 3)) * ((k + 3).factorial : ℝ) ≤
        ((33 : ℝ) ^ (k + 3)) * ((2 * (k + 3)).factorial : ℝ) := by
      exact_mod_cast hind (k + 3) (by omega)
    calc 2 * (1 ^ (2 * (k + 3)) + 3 ^ (2 * (k + 3)) + 5 ^ (2 * (k + 3)) +
          7 ^ (2 * (k + 3)) + 9 ^ (2 * (k + 3)) : ℝ) / ((2 * (k + 3)).factorial : ℝ)
        ≤ 10 * (81 : ℝ) ^ (k + 3) / ((2 * (k + 3)).factorial : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [hnum]) hfac2.le
      _ ≤ 10 * (33 / 2 : ℝ) ^ (k + 3) / ((k + 3).factorial : ℝ) := by
          rw [div_pow, mul_div_assoc', div_le_div_iff₀ hfac2 hfac1, div_mul_eq_mul_div,
            le_div_iff₀ (show (0 : ℝ) < 2 ^ (k + 3) by positivity),
            show (10 : ℝ) * 81 ^ (k + 3) * ((k + 3).factorial : ℝ) * 2 ^ (k + 3) =
              10 * (((81 : ℝ) ^ (k + 3) * (2 : ℝ) ^ (k + 3)) * ((k + 3).factorial : ℝ)) by ring,
            ← mul_pow, show (81 * 2 : ℝ) = 162 by norm_num]
          linarith only [mul_le_mul_of_nonneg_left hnat (by norm_num : (0 : ℝ) ≤ 10)]

private lemma sum_fin10_symm (g : ℕ → ℝ) : ∑ j : Fin 10, g j.val =
    (g 5 + g 4) + (g 6 + g 3) + (g 7 + g 2) + (g 8 + g 1) + (g 9 + g 0) := by
  rw [(by decide : (Finset.univ : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9})]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Fin.isValue, Fin.reduceEq, or_self, not_false_eq_true]
  change g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + (g 8 + g 9)))))))) = _; ring

private lemma remak_subgauss (x : ℝ) :
    ∑ j : Fin 10, Real.exp ((2 * (j : ℝ) - 9) * x) ≤ 10 * Real.exp ((33 / 2 : ℝ) * x ^ 2) := by
  have hpair_sum (y : ℝ) : Summable (fun m : ℕ => 2 * y ^ (2 * m) / ((2 * m).factorial : ℝ)) :=
    (y.hasSum_cosh.summable.mul_left 2).congr fun m => (mul_div_assoc _ _ _).symm
  have hpair (y : ℝ) : Real.exp y + Real.exp (-y) =
      ∑' m : ℕ, 2 * y ^ (2 * m) / ((2 * m).factorial : ℝ) := by
    rw [show Real.exp y + Real.exp (-y) = 2 * Real.cosh y by rw [Real.cosh_eq]; ring,
      Real.cosh_eq_tsum, ← tsum_mul_left]
    exact tsum_congr fun m => (mul_div_assoc _ _ _).symm
  have hlhs_group : ∑ j : Fin 10, Real.exp ((2 * (j : ℝ) - 9) * x) =
      (Real.exp x + Real.exp (-x)) + (Real.exp (3 * x) + Real.exp (-(3 * x))) +
      (Real.exp (5 * x) + Real.exp (-(5 * x))) + (Real.exp (7 * x) + Real.exp (-(7 * x))) +
      (Real.exp (9 * x) + Real.exp (-(9 * x))) := by
    rw [sum_fin10_symm (fun k => Real.exp ((2 * (k : ℝ) - 9) * x))]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    rw [show (2 * (5 : ℝ) - 9) * x = x by ring, show (2 * (4 : ℝ) - 9) * x = -x by ring,
      show (2 * (6 : ℝ) - 9) * x = 3 * x by ring, show (2 * (3 : ℝ) - 9) * x = -(3 * x) by ring,
      show (2 * (7 : ℝ) - 9) * x = 5 * x by ring, show (2 * (2 : ℝ) - 9) * x = -(5 * x) by ring,
      show (2 * (8 : ℝ) - 9) * x = 7 * x by ring, show (2 * (1 : ℝ) - 9) * x = -(7 * x) by ring,
      show (2 * (9 : ℝ) - 9) * x = 9 * x by ring, show (2 * (0 : ℝ) - 9) * x = -(9 * x) by ring]
  let fL (m : ℕ) : ℝ := (2 * (1 ^ (2 * m) + 3 ^ (2 * m) + 5 ^ (2 * m) + 7 ^ (2 * m) +
    9 ^ (2 * m) : ℝ) / ((2 * m).factorial : ℝ)) * (x ^ 2) ^ m
  let fR (m : ℕ) : ℝ := (10 * (33 / 2 : ℝ) ^ m / (m.factorial : ℝ)) * (x ^ 2) ^ m
  let hs (c : ℝ) := hpair_sum (c * x); let hs1 := hpair_sum x
  have hL_eq : ∑ j : Fin 10, Real.exp ((2 * (j : ℝ) - 9) * x) = ∑' m : ℕ, fL m := by
    rw [hlhs_group, hpair x, hpair (3 * x), hpair (5 * x), hpair (7 * x), hpair (9 * x),
      ← hs1.tsum_add (hs 3), ← (hs1.add (hs 3)).tsum_add (hs 5),
      ← ((hs1.add (hs 3)).add (hs 5)).tsum_add (hs 7),
      ← (((hs1.add (hs 3)).add (hs 5)).add (hs 7)).tsum_add (hs 9)]
    exact tsum_congr fun m => by simp only [fL, mul_pow, pow_mul]; ring
  have hsL : Summable fL := ((((hs1.add (hs 3)).add (hs 5)).add (hs 7)).add (hs 9)).congr
    fun m => by simp only [fL, mul_pow, pow_mul]; ring
  have hR_eq : 10 * Real.exp ((33 / 2 : ℝ) * x ^ 2) = ∑' m : ℕ, fR m := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ, ← tsum_mul_left]
    exact tsum_congr fun m => by simp only [fR, smul_eq_mul, inv_mul_eq_div, mul_pow]; ring
  have hsR : Summable fR := ((Real.summable_pow_div_factorial ((33 / 2 : ℝ) * x ^ 2)).mul_left 10)
    |>.congr fun m => by simp only [fR, mul_pow]; ring
  rw [hL_eq, hR_eq]
  exact hsL.tsum_le_tsum (fun m => mul_le_mul_of_nonneg_right (remak_subgauss_coeff m)
    (pow_nonneg (sq_nonneg x) m)) hsR

private lemma remak_power_discr (K : Type) [Field K] [NumberField K] (d : ℕ)
    (hd : Module.finrank ℚ K = d) (x : K) (hx_int : IsIntegral ℤ x)
    (hgen : IntermediateField.adjoin ℚ ({x} : Set K) = ⊤) (e : Fin d ≃ (K →ₐ[ℚ] ℂ)) :
    (|NumberField.discr K| : ℝ) ≤
      ‖(Algebra.embeddingsMatrixReindex ℚ ℂ (fun j : Fin d => x ^ (j : ℕ)) e).det‖ ^ 2 := by
  have hmin_deg : (minpoly ℚ x).natDegree = d := by
    rw [← IntermediateField.adjoin.finrank hx_int.tower_top, hgen,
      (IntermediateField.topEquiv (F := ℚ) (E := K)).toLinearEquiv.finrank_eq, hd]
  have hli : LinearIndependent ℚ (fun j : Fin d => x ^ (j : ℕ)) :=
    Fintype.linearIndependent_iff.mpr fun c hc => by
      let p : Polynomial ℚ := ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)
      have hpc (k : ℕ) : p.coeff k = ∑ j : Fin d, if (j : ℕ) = k then c j else 0 := by
        simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        exact Finset.sum_congr rfl fun j _ => by by_cases h : (j : ℕ) = k <;> simp [h, ne_comm.mp]
      have hp0 : p = 0 := by_contra fun hne => Polynomial.leadingCoeff_ne_zero.mpr hne (by
        have := hmin_deg ▸ Polynomial.natDegree_le_of_dvd
          (minpoly.dvd ℚ x (by simpa [p, Algebra.smul_def] using hc)) hne
        rw [Polynomial.leadingCoeff, hpc]; exact Finset.sum_eq_zero fun j _ => if_neg (by omega))
      intro j; have h0 := congrArg (fun q : Polynomial ℚ => q.coeff (j : ℕ)) hp0
      rw [Polynomial.coeff_zero, hpc, Finset.sum_eq_single j
        (fun _ _ hij => if_neg (fun h => hij (Fin.ext h)))
        (fun hj => absurd (Finset.mem_univ j) hj)] at h0; simpa using h0
  let e_idx := Fintype.equivFinOfCardEq (by
    rw [← Module.finrank_eq_card_basis (NumberField.integralBasis K), hd] : Fintype.card _ = d)
  let b_int : Module.Basis (Fin d) ℚ K := (NumberField.integralBasis K).reindex e_idx
  let xO : NumberField.RingOfIntegers K := ⟨x, hx_int⟩
  let P : Matrix (Fin d) (Fin d) ℤ :=
    Matrix.of fun i j => (NumberField.RingOfIntegers.basis K).repr (xO ^ (j : ℕ)) (e_idx.symm i)
  let PQ : Matrix (Fin d) (Fin d) ℚ := P.map (algebraMap ℤ ℚ)
  have hvec : (fun j : Fin d => x ^ (j : ℕ)) = Matrix.vecMul b_int (PQ.map (algebraMap ℚ K)) := by
    ext j; rw [Matrix.vecMul, dotProduct,
      ((NumberField.integralBasis K).sum_repr (x ^ (j : ℕ))).symm, ← Equiv.sum_comp e_idx.symm]
    exact Finset.sum_congr rfl fun i _ => by
      rw [show (NumberField.integralBasis K).repr (x ^ (j : ℕ)) (e_idx.symm i) = PQ i j from
          (show (algebraMap (NumberField.RingOfIntegers K) K) (xO ^ (j : ℕ)) = x ^ (j : ℕ) from by
            rw [map_pow]; rfl) ▸
            NumberField.integralBasis_repr_apply K (xO ^ (j : ℕ)) (e_idx.symm i),
        Matrix.map_apply, Algebra.smul_def, mul_comm,
        show b_int i = (NumberField.integralBasis K) (e_idx.symm i) by
          simp [b_int, Module.Basis.coe_reindex]]
  have hdiscr_eq : Algebra.discr ℚ (fun j : Fin d => x ^ (j : ℕ)) =
      PQ.det ^ 2 * (NumberField.discr K : ℚ) := by
    rw [hvec, Algebra.discr_of_matrix_vecMul]; congr 1; simp only [b_int, Module.Basis.coe_reindex]
    rw [Algebra.discr_reindex ℚ (NumberField.integralBasis K) e_idx, ← NumberField.coe_discr K]
  have hPQ_det : PQ.det = (P.det : ℚ) := (RingHom.map_det (algebraMap ℤ ℚ) P).symm
  have hPdet_ne : P.det ≠ 0 := fun h0 => by
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr (by rw [hPQ_det, h0, Int.cast_zero] : PQ.det = 0)
      with ⟨v, hv_ne, hv_zero⟩
    refine hv_ne (funext (Fintype.linearIndependent_iff.mp hli v ?_))
    calc ∑ k : Fin d, v k • x ^ (k : ℕ)
        = ∑ k : Fin d, ∑ i : Fin d, (PQ i k * v k) • b_int i := Finset.sum_congr rfl fun k _ => by
            rw [congrFun hvec k, Matrix.vecMul, dotProduct, Finset.smul_sum]
            exact Finset.sum_congr rfl fun i _ => by
              rw [Matrix.map_apply, Algebra.smul_def, Algebra.smul_def, map_mul]; ring
      _ = ∑ i : Fin d, (∑ k : Fin d, PQ i k * v k) • b_int i := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_smul.symm
      _ = 0 := Finset.sum_eq_zero fun i _ => by
          have hi := congrFun hv_zero i; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
          rw [hi, zero_smul]
  have h2 := congrArg norm (Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ
    (fun j : Fin d => x ^ (j : ℕ)) e)
  simp only [eq_ratCast, Complex.norm_ratCast, norm_pow] at h2; rw [← h2]
  exact_mod_cast (show (|NumberField.discr K| : ℚ) ≤
      |Algebra.discr ℚ (fun j : Fin d => x ^ (j : ℕ))| by
    rw [hdiscr_eq, abs_mul, abs_of_nonneg (sq_nonneg PQ.det)]
    exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right
      (by rw [hPQ_det]; exact_mod_cast (sq_pos_of_ne_zero hPdet_ne : (1 : ℤ) ≤ P.det ^ 2))
      (abs_nonneg _)))

private lemma hadamard_power_bound {K : Type} [Field K] [NumberField K] (d : ℕ)
    (x : K) (e : Fin d ≃ (K →ₐ[ℚ] ℂ)) (c : Fin d → ℂ) :
    (∏ i : Fin d, ‖c i‖) ^ 2 *
        ‖(Algebra.embeddingsMatrixReindex ℚ ℂ (fun j : Fin d => x ^ (j : ℕ)) e).det‖ ^ 2 ≤
      ∏ i : Fin d, ∑ j : Fin d, (‖c i‖ * ‖e i x‖ ^ (j : ℕ)) ^ 2 := by
  let W : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal c *
    (Algebra.embeddingsMatrixReindex ℚ ℂ (fun j : Fin d => x ^ (j : ℕ)) e).transpose
  rw [← mul_pow, ← show ‖W.det‖ = (∏ i, ‖c i‖) *
      ‖(Algebra.embeddingsMatrixReindex ℚ ℂ (fun j : Fin d => x ^ (j : ℕ)) e).det‖ by
    simp only [W, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose, norm_mul, norm_prod]]
  exact (hadamard_det_norm_sq_le W).trans_eq (Finset.prod_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by
      simp [W, Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix_apply, norm_pow])

private lemma exp_mul_lt_pow {a b : ℝ} {k : ℕ} (ha : a < (k : ℝ)) (hb : (28 / 10 : ℝ) ≤ b)
    (hk : k ≠ 0) : Real.exp a < b ^ k :=
  (Real.exp_lt_exp.mpr ha).trans <|
    (by rw [← Real.exp_nat_mul, mul_one] : Real.exp (k : ℝ) = Real.exp 1 ^ k) ▸
      pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by linarith only [hb])) (Real.exp_pos 1).le hk

private lemma remak_minkowski5 (v : Fin 5 → Fin 5 → ℝ) (hdet : (Matrix.of v).det ≠ 0)
    (hmin : ∀ n : Fin 5 → ℤ, n ≠ 0 → let w : Fin 5 → ℝ := fun j => ∑ k : Fin 5, (n k : ℝ) * v k j
      (1 : ℝ) ≤ (w 0) ^ 2 + (w 1) ^ 2 + (1 / 2 : ℝ) * (w 2) ^ 2 + (1 / 2 : ℝ) * (w 3) ^ 2 +
        (1 / 2 : ℝ) * (w 4) ^ 2 + (1 / 2 : ℝ) * (w 0 + w 1 + w 2 + w 3 + w 4) ^ 2) :
    (19 : ℝ) / 100 ≤ |(Matrix.of v).det| := by
  let dT : Fin 5 → ℝ := ![1 / Real.sqrt 2, Real.sqrt (5 / 8), 1 / (2 * Real.sqrt 2), 1 / 2, 1 / 2]
  let A_Z : Matrix (Fin 5) (Fin 5) ℤ := !![1,-1,0,0,0; 1,1,0,0,0; 1,1,2,2,0; 0,0,1,-1,0; 1,1,1,1,2]
  let L2 : Matrix (Fin 5) (Fin 5) ℤ := !![2,0,0,0,0; 2,2,0,0,0; 2,2,2,0,0; 0,0,1,2,0; 2,2,1,0,2]
  let U_Z : Matrix (Fin 5) (Fin 5) ℤ := !![1,-1,0,0,0; 0,2,0,0,0; 0,0,2,2,0; 0,0,0,-2,0; 0,0,0,0,2]
  have hALU_Z : (Matrix.diagonal fun _ : Fin 5 => (2 : ℤ)) * A_Z = L2 * U_Z := by decide
  have hL_tri : L2.BlockTriangular OrderDual.toDual := fun i j (hij : i < j) => by
    simpa [hij] using congrFun (congrFun (by decide :
      (Matrix.of fun i j : Fin 5 => if i < j then L2 i j else 0) = 0) i) j
  have hU_tri : U_Z.BlockTriangular id := fun i j (hij : j < i) => by
    simpa [hij] using congrFun (congrFun (by decide :
      (Matrix.of fun i j : Fin 5 => if j < i then U_Z i j else 0) = 0) i) j
  let A : Matrix (Fin 5) (Fin 5) ℝ := (algebraMap ℤ ℝ).mapMatrix A_Z
  have hA_det : A.det = -16 := by
    have hZ : A_Z.det = -16 := by
      have hm := congrArg Matrix.det hALU_Z
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
        Matrix.det_of_isLowerTriangular L2 hL_tri, Matrix.det_of_isUpperTriangular hU_tri,
        (by decide : (∏ _ : Fin 5, (2 : ℤ)) = 32),
        (by decide : (∏ i : Fin 5, L2 i i) * (∏ i : Fin 5, U_Z i i) = 32 * (-16))] at hm
      omega
    rw [show A = (algebraMap ℤ ℝ).mapMatrix A_Z from rfl, ← RingHom.map_det, hZ]; norm_num
  let T : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal dT * A
  have hT_det : T.det = -Real.sqrt (5 / 8) := by
    rw [show T = Matrix.diagonal dT * A from rfl, Matrix.det_mul, Matrix.det_diagonal, hA_det,
      Fin.prod_univ_five]
    change (1 / Real.sqrt 2) * Real.sqrt (5 / 8) * (1 / (2 * Real.sqrt 2)) * (1 / 2) *
      (1 / 2) * -16 = _
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hT_quad (w : Fin 5 → ℝ) : ∑ i : Fin 5, (T.mulVec w i) ^ 2 =
      (w 0) ^ 2 + (w 1) ^ 2 + (1 / 2 : ℝ) * (w 2) ^ 2 + (1 / 2 : ℝ) * (w 3) ^ 2 +
      (1 / 2 : ℝ) * (w 4) ^ 2 + (1 / 2 : ℝ) * (w 0 + w 1 + w 2 + w 3 + w 4) ^ 2 := by
    have hrow (i : Fin 5) : T.mulVec w i = dT i * (A.mulVec w i) := by
      simp only [T, Matrix.diagonal_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hAm (i : Fin 5) : A.mulVec w i = ![w 0 - w 1, w 0 + w 1, w 0 + w 1 + 2 * w 2 + 2 * w 3,
        w 2 - w 3, w 0 + w 1 + w 2 + w 3 + 2 * w 4] i := by
      fin_cases i <;>
        (dsimp; rw [show A.mulVec w _ = ∑ j : Fin 5, ((A_Z _ j : ℤ) : ℝ) * w j from rfl,
          Fin.sum_univ_five]; simp only [A_Z, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Int.cast_zero, Int.cast_one,
            Int.cast_neg, Int.cast_ofNat]; ring)
    rw [Fin.sum_univ_five, hrow 0, hrow 1, hrow 2, hrow 3, hrow 4,
      hAm 0, hAm 1, hAm 2, hAm 3, hAm 4]
    change (1 / Real.sqrt 2 * (w 0 - w 1)) ^ 2 + (Real.sqrt (5 / 8) * (w 0 + w 1)) ^ 2 +
      (1 / (2 * Real.sqrt 2) * (w 0 + w 1 + 2 * w 2 + 2 * w 3)) ^ 2 +
      (1 / 2 * (w 2 - w 3)) ^ 2 + (1 / 2 * (w 0 + w 1 + w 2 + w 3 + 2 * w 4)) ^ 2 = _
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, div_pow, div_pow, mul_pow,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; ring
  let B : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of v * T.transpose
  have hB_abs : |B.det| = |(Matrix.of v).det| * Real.sqrt (5 / 8) := by
    simp only [B, Matrix.det_mul, Matrix.det_transpose, abs_mul, hT_det, abs_neg,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  have hB_li : LinearIndependent ℝ (fun k : Fin 5 => B k) :=
    Fintype.linearIndependent_iff.mpr fun c hc k => by
      have hBT_ne : B.transpose.det ≠ 0 := by
        rw [Matrix.det_transpose, show B.det = (Matrix.of v).det * T.det by simp [B], hT_det]
        exact mul_ne_zero hdet (neg_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
      have hmul : B.transpose.mulVec c = 0 := by
        ext j; have hj := congrFun hc j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
        simpa [Matrix.mulVec, dotProduct, mul_comm] using hj
      rw [show c = 0 from by_contra fun hne =>
        hBT_ne (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hne, hmul⟩)]; rfl
  let b_pi := basisOfLinearIndependentOfCardEqFinrank hB_li (by simp)
  let e_Lp : (Fin 5 → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 5) := (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm
  let b_E := b_pi.map e_Lp; have hvol_fund : MeasureTheory.volume (ZSpan.fundamentalDomain b_E) =
      ENNReal.ofReal (|(Matrix.of v).det| * Real.sqrt (5 / 8)) := by
    rw [← (PiLp.volume_preserving_toLp (Fin 5)).measure_preimage
        (ZSpan.fundamentalDomain_measurableSet b_E).nullMeasurableSet,
      (by ext x; simp only [Set.mem_preimage, ZSpan.mem_fundamentalDomain, b_E,
        Module.Basis.map_repr]; rfl :
        (WithLp.toLp 2) ⁻¹' (ZSpan.fundamentalDomain b_E) = ZSpan.fundamentalDomain b_pi),
      ZSpan.volume_fundamentalDomain b_pi, (by ext k j; simp [b_pi] : Matrix.of ⇑b_pi = B), hB_abs]
  let s : Set (EuclideanSpace ℝ (Fin 5)) := Metric.ball 0 1
  have hvol_ball : MeasureTheory.volume s = ENNReal.ofReal ((8 / 15 : ℝ) * Real.pi ^ 2) := by
    rw [show s = Metric.ball 0 1 from rfl, EuclideanSpace.volume_ball, Fintype.card_fin,
      ENNReal.ofReal_one, one_pow, one_mul]; congr 1
    have hG : Real.Gamma ((5 : ℝ) / 2 + 1) = (15 / 8 : ℝ) * Real.sqrt Real.pi := by
      rw [Real.Gamma_add_one (by norm_num), show (5 : ℝ) / 2 = (3 / 2 : ℝ) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), show (3 : ℝ) / 2 = (1 / 2 : ℝ) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
    rw [Nat.cast_ofNat, hG, show Real.sqrt Real.pi ^ 5 = (Real.sqrt Real.pi ^ 2) ^ 2 *
      Real.sqrt Real.pi by ring, Real.sq_sqrt Real.pi_pos.le]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hno_pt : ¬ ∃ x : ↥(Submodule.span ℤ (Set.range ⇑b_E)).toAddSubgroup,
      x ≠ 0 ∧ (x : EuclideanSpace ℝ (Fin 5)) ∈ s := by
    rintro ⟨⟨x, hx_mem⟩, hx_ne, hx_ball⟩
    rcases (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx_mem with ⟨n, rfl⟩
    let w : Fin 5 → ℝ := fun j => ∑ k : Fin 5, (n k : ℝ) * v k j
    have hofLp : (∑ k : Fin 5, n k • b_E k).ofLp = T.mulVec w := by
      ext i
      rw [show (∑ k : Fin 5, n k • b_E k).ofLp i = ∑ k : Fin 5, (n k : ℝ) * B k i by
        change (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)) (∑ k : Fin 5, n k • b_E k) i = _
        rw [map_sum, Finset.sum_apply]; exact Finset.sum_congr rfl fun k _ => by
          rw [map_zsmul, Pi.smul_apply, ← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul,
            show (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)) (b_E k) i = B k i by simp [b_E, e_Lp, b_pi]]]
      simp only [Matrix.mulVec, dotProduct, w, B, Matrix.mul_apply, Matrix.of_apply,
        Matrix.transpose_apply]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hnorm_ge : (1 : ℝ) ≤ ‖∑ k : Fin 5, n k • b_E k‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, hofLp, show ∑ i : Fin 5, ‖T.mulVec w i‖ ^ 2 =
        ∑ i : Fin 5, (T.mulVec w i) ^ 2 from Finset.sum_congr rfl fun i _ => by
          rw [Real.norm_eq_abs, sq_abs], hT_quad w]
      exact hmin n (fun h0 => hx_ne (Subtype.ext (by simp [h0])))
    nlinarith only [hnorm_ge, (by simpa [s, mem_ball_zero_iff] using hx_ball :
      ‖∑ k : Fin 5, n k • b_E k‖ < 1), norm_nonneg (∑ k : Fin 5, n k • b_E k)]
  have : Countable ↥(Submodule.span ℤ (Set.range ⇑b_E)).toAddSubgroup :=
    Function.Surjective.countable (f := fun n : Fin 5 → ℤ => (⟨∑ k, n k • b_E k,
      Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)⟩ :
      ↥(Submodule.span ℤ (Set.range ⇑b_E)).toAddSubgroup)) fun ⟨_, hx⟩ =>
        (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx |>.elim fun n hn => ⟨n, by subst hn; rfl⟩
  have hle_enn : MeasureTheory.volume s ≤ MeasureTheory.volume (ZSpan.fundamentalDomain b_E) *
      2 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) := by
    by_contra hlt; push Not at hlt
    exact hno_pt (MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (ZSpan.isAddFundamentalDomain' b_E MeasureTheory.volume)
      (fun x hx => by simpa [s, mem_ball_zero_iff] using hx) (convex_ball 0 1) hlt)
  rw [hvol_ball, hvol_fund, finrank_euclideanSpace_fin,
    show (2 : ENNReal) ^ 5 = ENNReal.ofReal 32 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
    at hle_enn
  have hsq58 : Real.sqrt (5 / 8) ≤ 4 / 5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  linarith only [(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn,
    (by nlinarith only [Real.pi_gt_d2, Real.pi_pos] : (3.14 : ℝ) ^ 2 < Real.pi ^ 2),
    (by nlinarith only [hsq58, abs_nonneg (Matrix.of v).det] :
      |(Matrix.of v).det| * Real.sqrt (5 / 8) * 32 ≤ |(Matrix.of v).det| * (4 / 5) * 32)]

private lemma integral_mem_bot {K : Type} [Field K] [NumberField K] (x : K)
    (hx : x ∈ (⊥ : IntermediateField ℚ K)) (hx_int : IsIntegral ℤ x) :
    ∃ m : ℤ, x = algebraMap ℚ K (m : ℚ) := by
  rcases IntermediateField.mem_bot.mp hx with ⟨q, hq⟩
  rcases IsIntegrallyClosed.isIntegral_iff.mp
    ((isIntegral_algebraMap_iff (algebraMap ℚ K).injective).mp (hq ▸ hx_int)) with ⟨m, hm⟩
  exact ⟨m, by rw [← hq, ← hm]; rfl⟩

set_option maxHeartbeats 2000000 in
-- Ported Minkowski 5D regulator and Lehmer-type height bounds require >200k heartbeats
theorem remak_regulator_and_unit_height_bounds (F : Type) [Field F] [NumberField F]
    (N : Type) [Field N] [NumberField N] [Algebra F N] [IsScalarTower ℚ F N]
    (hdegF : Module.finrank ℚ F = 10)
    (hr1F : NumberField.InfinitePlace.nrRealPlaces F = 2)
    (hr2F : NumberField.InfinitePlace.nrComplexPlaces F = 4)
    (hdiscrF : |NumberField.discr F| = 29 ^ 6 * 1009 ^ 3)
    (hminF : ∀ E : IntermediateField ℚ F, E = ⊥ ∨ E = ⊤)
    (hdegN : Module.finrank ℚ N = 20)
    (hdiscrN : (29 ^ 6 * 1009 ^ 3) ^ 2 ≤ |NumberField.discr N|) :
    (19 : ℝ) / 100 ≤ NumberField.Units.regulator F ∧
      ∀ μ : (NumberField.RingOfIntegers N)ˣ,
        Algebra.norm F ((μ : NumberField.RingOfIntegers N) : N) = 1 →
        μ ∉ NumberField.Units.torsion N →
        (1 : ℝ) / 100 ≤ absLogHeight ((μ : NumberField.RingOfIntegers N) : N) := by
  constructor
  · classical
    let eR : Fin 2 ≃ {w : NumberField.InfinitePlace F // w.IsReal} :=
      (Fintype.equivFinOfCardEq (by convert hr1F)).symm
    let eC : Fin 4 ≃ {w : NumberField.InfinitePlace F // w.IsComplex} :=
      (Fintype.equivFinOfCardEq (by convert hr2F)).symm
    let v₀ := (eR 0).1; let v₁ := (eR 1).1
    let w₀ := (eC 0).1; let w₁ := (eC 1).1; let w₂ := (eC 2).1; let w₃ := (eC 3).1
    have hreal_ne_cplx (a : Fin 2) (b : Fin 4) : (eR a).1 ≠ (eC b).1 := fun hab =>
      (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr (eC b).2) (hab ▸ (eR a).2)
    have hconj_ne (b : Fin 4) :
        NumberField.ComplexEmbedding.conjugate (eC b).1.embedding ≠ (eC b).1.embedding := fun h =>
      (NumberField.InfinitePlace.isComplex_iff.mp (eC b).2)
        (NumberField.ComplexEmbedding.isReal_iff.mpr h)
    let φ : Fin 10 → (F →+* ℂ) := fun i =>
      if h : i.val < 2 then (eR ⟨i.val, h⟩).1.embedding
      else if i.val % 2 = 0 then (eC ⟨(i.val - 2) / 2, by omega⟩).1.embedding
      else NumberField.ComplexEmbedding.conjugate (eC ⟨(i.val - 2) / 2, by omega⟩).1.embedding
    have hmk_φ_ge (i : Fin 10) (hi : ¬i.val < 2) :
        NumberField.InfinitePlace.mk (φ i) = (eC ⟨(i.val - 2) / 2, by omega⟩).1 := by
      simp only [φ, dif_neg hi]; split_ifs
      · exact NumberField.InfinitePlace.mk_embedding _
      · rw [NumberField.InfinitePlace.mk_conjugate_eq, NumberField.InfinitePlace.mk_embedding]
    have hφ_inj : Function.Injective φ := fun i j hij => by
      have hmk := congrArg NumberField.InfinitePlace.mk hij
      by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
      · simp only [φ, dif_pos hi, dif_pos hj, NumberField.InfinitePlace.mk_embedding] at hmk
        exact Fin.ext (congrArg (Fin.val : Fin 2 → ℕ) (eR.injective (Subtype.ext hmk)))
      · simp only [φ, dif_pos hi, NumberField.InfinitePlace.mk_embedding, hmk_φ_ge j hj] at hmk
        exact absurd hmk (hreal_ne_cplx _ _)
      · simp only [φ, dif_pos hj, NumberField.InfinitePlace.mk_embedding, hmk_φ_ge i hi] at hmk
        exact absurd hmk.symm (hreal_ne_cplx _ _)
      · rw [hmk_φ_ge i hi, hmk_φ_ge j hj] at hmk
        have hdiv : (i.val - 2) / 2 = (j.val - 2) / 2 :=
          congrArg Fin.val (eC.injective (Subtype.ext hmk))
        by_cases hmod : i.val % 2 = j.val % 2
        · exact Fin.ext (by omega)
        · simp only [φ, dif_neg hi, dif_neg hj, show (⟨(i.val - 2) / 2, by omega⟩ : Fin 4) =
            ⟨(j.val - 2) / 2, by omega⟩ from Fin.ext hdiv] at hij
          by_cases him : i.val % 2 = 0 <;>
            [rw [if_pos him, if_neg (by omega : j.val % 2 ≠ 0)] at hij;
              rw [if_neg him, if_pos (by omega : j.val % 2 = 0)] at hij] <;>
            exact absurd (by first | exact hij.symm | exact hij) (hconj_ne _)
    let eRing : Fin 10 ≃ (F →+* ℂ) := Equiv.ofBijective φ
      ((Fintype.bijective_iff_injective_and_card φ).mpr
        ⟨hφ_inj, by rw [Fintype.card_fin, NumberField.Embeddings.card F ℂ, hdegF]⟩)
    let e : Fin 10 ≃ (F →ₐ[ℚ] ℂ) := eRing.trans
      { toFun := RingHom.toRatAlgHom, invFun := AlgHom.toRingHom,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have hnorm_e (i : Fin 10) (x : F) : ‖e i x‖ = if h : i.val < 2 then (eR ⟨i.val, h⟩).1 x
        else (eC ⟨(i.val - 2) / 2, by omega⟩).1 x := by
      change ‖φ i x‖ = _; by_cases hi : i.val < 2
      · simp only [φ, dif_pos hi, NumberField.InfinitePlace.norm_embedding_eq]
      · simp only [φ, dif_neg hi]; split_ifs
        · exact NumberField.InfinitePlace.norm_embedding_eq _ _
        · rw [NumberField.ComplexEmbedding.conjugate_coe_eq, Complex.norm_conj,
            NumberField.InfinitePlace.norm_embedding_eq]
    have hQ_ge (u : (NumberField.RingOfIntegers F)ˣ) (hu_nt : u ∉ NumberField.Units.torsion F) :
        let x : F := ((u : NumberField.RingOfIntegers F) : F)
        let w : Fin 5 → ℝ := ![Real.log (v₀ x), Real.log (v₁ x),
          2 * Real.log (w₀ x), 2 * Real.log (w₁ x), 2 * Real.log (w₂ x)]
        (1 : ℝ) ≤ (w 0) ^ 2 + (w 1) ^ 2 + (1 / 2 : ℝ) * (w 2) ^ 2 + (1 / 2 : ℝ) * (w 3) ^ 2 +
          (1 / 2 : ℝ) * (w 4) ^ 2 + (1 / 2 : ℝ) * (w 0 + w 1 + w 2 + w 3 + w 4) ^ 2 := by
      let x : F := ((u : NumberField.RingOfIntegers F) : F)
      have hx_ne : x ≠ 0 := fun h0 => u.ne_zero (Subtype.ext h0)
      have hx_int : IsIntegral ℤ x := NumberField.RingOfIntegers.isIntegral_coe _
      have hgen : IntermediateField.adjoin ℚ ({x} : Set F) = ⊤ :=
        (hminF _).resolve_left fun hbot => by
          rcases integral_mem_bot x (hbot ▸ IntermediateField.subset_adjoin ℚ _ rfl) hx_int
            with ⟨m, hxm⟩
          have hnu := NumberField.Units.norm F u
          change |Algebra.norm ℚ x| = 1 at hnu; rw [hxm, Algebra.norm_algebraMap, hdegF] at hnu
          have habs_m : |m| ^ 10 = 1 :=
            by exact_mod_cast (by rw [← abs_pow]; exact hnu : (|(m : ℚ)|) ^ 10 = 1)
          have hm_sq : m ^ 2 = 1 := by
            have hle1 : |m| ≤ 1 := by_contra fun h => by
              have := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 2) (by omega : 2 ≤ |m|) 10; omega
            rcases (by have := abs_nonneg m; omega : |m| = 0 ∨ |m| = 1) with h0 | h1
            · rw [h0] at habs_m; norm_num at habs_m
            · rw [← sq_abs, h1, one_pow]
          refine hu_nt ((NumberField.Units.mem_torsion _).mpr fun p => by
            have hp2 : (p x) ^ 2 = 1 := by
              rw [← map_pow, show x ^ 2 = 1 by
                rw [hxm, ← map_pow, show (m : ℚ) ^ 2 = 1 by exact_mod_cast hm_sq, map_one], map_one]
            nlinarith only [hp2, apply_nonneg p x])
      have hV_discr : (29 ^ 6 * 1009 ^ 3 : ℝ) ≤
          ‖(Algebra.embeddingsMatrixReindex ℚ ℂ (fun j : Fin 10 => x ^ (j : ℕ)) e).det‖ ^ 2 :=
        (le_of_eq (by exact_mod_cast hdiscrF.symm :
          (29 ^ 6 * 1009 ^ 3 : ℝ) = |(NumberField.discr F : ℝ)|)).trans
          (remak_power_discr F 10 hdegF x hx_int hgen e)
      let ξ : Fin 10 → ℝ := fun i => Real.log ‖e i x‖
      have hnorm_pos (i : Fin 10) : 0 < ‖e i x‖ := norm_pos_iff.mpr ((map_ne_zero (e i)).mpr hx_ne)
      have hsum_ξ : ∑ i : Fin 10, ξ i = 0 := by
        rw [← Real.log_prod fun i _ => (hnorm_pos i).ne', show ∏ i : Fin 10, ‖e i x‖ = 1 by
          change ∏ i : Fin 10, ‖eRing i x‖ = 1; rw [Equiv.prod_comp eRing (fun σ => ‖σ x‖)]
          exact prod_emb_norm_eq_one_of_unit u, Real.log_one]
      let c : Fin 10 → ℂ := fun i => (Real.exp (-(9 / 2 : ℝ) * ξ i) : ℂ)
      have hc_prod : ∏ i : Fin 10, ‖c i‖ = 1 := by
        rw [Finset.prod_congr rfl fun i _ => by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)],
          ← Real.exp_sum, ← Finset.mul_sum, hsum_ξ, mul_zero, Real.exp_zero]
      have hhad := hadamard_power_bound 10 x e c; rw [hc_prod, one_pow, one_mul] at hhad
      have h_bound : (29 ^ 6 * 1009 ^ 3 : ℝ) ≤
          (10 : ℝ) ^ 10 * Real.exp ((33 / 2 : ℝ) * ∑ i : Fin 10, (ξ i) ^ 2) :=
        hV_discr.trans hhad |>.trans (Finset.prod_le_prod
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) fun i _ =>
          (Finset.sum_congr rfl fun j _ => by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
              ← Real.exp_log (hnorm_pos i), ← Real.exp_nat_mul, ← Real.exp_add,
              ← Real.exp_nat_mul]; congr 1; push_cast; ring).trans_le (remak_subgauss (ξ i)))
          |>.trans_eq (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, ← Real.exp_sum, ← Finset.mul_sum])
      have hsum_sq_ge : (1 : ℝ) ≤ ∑ i : Fin 10, (ξ i) ^ 2 := by
        by_contra hlt; push Not at hlt; have hsq_le : (29 ^ 6 * 1009 ^ 3 : ℝ) ^ 2 ≤
            (10 : ℝ) ^ 20 * Real.exp (33 * ∑ i : Fin 10, (ξ i) ^ 2) :=
          (pow_le_pow_left₀ (by norm_num) h_bound 2).trans_eq
            (by rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul]; congr 2; push_cast; ring)
        have hexp_lt : Real.exp (33 * ∑ i : Fin 10, (ξ i) ^ 2) < (28 / 10 : ℝ) ^ 33 :=
          exp_mul_lt_pow (by rw [Nat.cast_ofNat]; linarith only [hlt]) le_rfl (by norm_num)
        have hfinal := lt_of_le_of_lt hsq_le (mul_lt_mul_of_pos_left hexp_lt (by positivity))
        norm_num at hfinal
      have hξ (i : Fin 10) : ξ i = if h : i.val < 2 then Real.log ((eR ⟨i.val, h⟩).1 x) else
          Real.log ((eC ⟨(i.val - 2) / 2, by omega⟩).1 x) := by
        dsimp [ξ]; rw [hnorm_e i x]; split_ifs <;> rfl
      have hsum10 (g : ℝ → ℝ) : (∑ i : Fin 10, g (ξ i)) = g (Real.log (v₀ x)) +
          g (Real.log (v₁ x)) + 2 * g (Real.log (w₀ x)) + 2 * g (Real.log (w₁ x)) +
          2 * g (Real.log (w₂ x)) + 2 * g (Real.log (w₃ x)) := by
        rw [(by decide : (Finset.univ : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9})]
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
          Fin.isValue, Fin.reduceEq, or_self, not_false_eq_true, hξ]
        dsimp [v₀, v₁, w₀, w₁, w₂, w₃]; ring
      have hsum_exp := hsum10 id |>.symm.trans hsum_ξ
      have hQ_eq : (Real.log (v₀ x)) ^ 2 + (Real.log (v₁ x)) ^ 2 +
          (1 / 2 : ℝ) * (2 * Real.log (w₀ x)) ^ 2 + (1 / 2 : ℝ) * (2 * Real.log (w₁ x)) ^ 2 +
          (1 / 2 : ℝ) * (2 * Real.log (w₂ x)) ^ 2 + (1 / 2 : ℝ) * (Real.log (v₀ x) +
            Real.log (v₁ x) + 2 * Real.log (w₀ x) + 2 * Real.log (w₁ x) + 2 * Real.log (w₂ x)) ^ 2 =
          ∑ i : Fin 10, (ξ i) ^ 2 := by
        rw [hsum10 (· ^ 2), show Real.log (w₃ x) = -(Real.log (v₀ x) + Real.log (v₁ x) +
          2 * Real.log (w₀ x) + 2 * Real.log (w₁ x) + 2 * Real.log (w₂ x)) / 2 by
          dsimp [id] at hsum_exp; linarith only [hsum_exp]]; ring
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val]
        using hQ_eq.symm ▸ hsum_sq_ge
    have h_rk : NumberField.Units.rank F = 5 := by
      change Fintype.card (NumberField.InfinitePlace F) - 1 = 5
      rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, hr1F, hr2F]
    let p₅ : Fin 5 → NumberField.InfinitePlace F := fun j =>
      if h : j.val < 2 then (eR ⟨j.val, h⟩).1 else (eC ⟨j.val - 2, by omega⟩).1
    have hp₅_ne (j : Fin 5) : p₅ j ≠ w₃ := by
      by_cases hj : j.val < 2
      · simp only [p₅, dif_pos hj]; exact hreal_ne_cplx ⟨j.val, hj⟩ 3
      · simp only [p₅, dif_neg hj]; intro hEq
        have := congrArg Fin.val (eC.injective (Subtype.ext hEq)); dsimp at this; omega
    have hp₅_inj : Function.Injective p₅ := fun i j hij => by
      by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
      · simp only [p₅, dif_pos hi, dif_pos hj] at hij
        exact Fin.ext (congrArg (Fin.val : Fin 2 → ℕ) (eR.injective (Subtype.ext hij)))
      · simp only [p₅, dif_pos hi, dif_neg hj] at hij; exact absurd hij (hreal_ne_cplx _ _)
      · simp only [p₅, dif_neg hi, dif_pos hj] at hij; exact absurd hij.symm (hreal_ne_cplx _ _)
      · simp only [p₅, dif_neg hi, dif_neg hj] at hij
        have := congrArg Fin.val (eC.injective (Subtype.ext hij)); dsimp at this
        exact Fin.ext (by omega)
    let σ_inv : Fin 5 → {p : NumberField.InfinitePlace F // p ≠ w₃} := fun j => ⟨p₅ j, hp₅_ne j⟩
    let σ_p := (Equiv.ofBijective σ_inv ((Fintype.bijective_iff_injective_and_card σ_inv).mpr
      ⟨fun i j h => hp₅_inj (congrArg Subtype.val h), by
        rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
          NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, hr1F, hr2F]⟩)).symm
    let e_w := σ_p.trans (finCongr h_rk.symm)
    let f₅ : Fin 5 → (NumberField.RingOfIntegers F)ˣ :=
      fun k => NumberField.Units.fundSystem F (k.cast h_rk.symm)
    let v : Fin 5 → Fin 5 → ℝ :=
      fun k j => ((p₅ j).mult : ℝ) * Real.log (p₅ j ((f₅ k : NumberField.RingOfIntegers F) : F))
    have hreg_eq : NumberField.Units.regulator F = |(Matrix.of v).det| := by
      rw [NumberField.Units.regulator_eq_det F w₃ e_w, ← Matrix.det_reindex_self σ_p]
      congr 2; ext k j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
        v, f₅, show e_w (σ_p.symm k) = k.cast h_rk.symm by
          simp only [e_w, Equiv.trans_apply, Equiv.apply_symm_apply, finCongr_apply]]; rfl
    have hv_det_ne : (Matrix.of v).det ≠ 0 := fun h0 => by
      have hpos := NumberField.Units.regulator_pos F; rw [hreg_eq, h0, abs_zero] at hpos
      exact lt_irrefl 0 hpos
    rw [hreg_eq]; refine remak_minkowski5 v hv_det_ne fun n hn => ?_
    let u : (NumberField.RingOfIntegers F)ˣ := ∏ k : Fin 5, (f₅ k) ^ (n k)
    have hu_nt : u ∉ NumberField.Units.torsion F := fun hu_t => by
      let n_rk : Fin (NumberField.Units.rank F) → ℤ := fun i => n (i.cast h_rk)
      rcases NumberField.Units.exist_unique_eq_mul_prod F u with ⟨_, _, huniq⟩
      have hEq := (huniq (1, n_rk) (by
        dsimp only; rw [OneMemClass.coe_one, one_mul]
        exact Equiv.prod_comp (finCongr h_rk.symm)
          fun i => NumberField.Units.fundSystem F i ^ n_rk i)).trans
        (huniq (⟨u, hu_t⟩, 0) (by simp)).symm
      exact hn (funext fun k => by
        simpa [n_rk] using congrFun (congrArg Prod.snd hEq) (k.cast h_rk.symm))
    have hu_coe : ((u : NumberField.RingOfIntegers F) : F) =
        ∏ k : Fin 5, ((f₅ k : NumberField.RingOfIntegers F) : F) ^ (n k) := by
      rw [show ((u : NumberField.RingOfIntegers F) : F) = (Units.coeHom F)
        (Units.map (algebraMap (NumberField.RingOfIntegers F) F).toMonoidHom u) from rfl,
        map_prod, map_prod]
      exact Finset.prod_congr rfl fun k _ => by rw [map_zpow, map_zpow]; rfl
    have hw_eq (j : Fin 5) : ((p₅ j).mult : ℝ) *
        Real.log (p₅ j ((u : NumberField.RingOfIntegers F) : F)) =
        ∑ k : Fin 5, (n k : ℝ) * v k j := by
      rw [hu_coe, map_prod, Real.log_prod fun k _ => by
        rw [map_zpow₀]; exact zpow_ne_zero _
          ((p₅ j).pos_iff.mpr fun h0 => (f₅ k).ne_zero (Subtype.ext h0)).ne', Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_zpow₀, Real.log_zpow]; dsimp [v]; ring
    dsimp only; let uf : F := ((u : NumberField.RingOfIntegers F) : F)
    have hwR (i : Fin 2) (j : Fin 5) (hj : j.val = i.val) :
        Real.log ((eR i).1 uf) = ∑ k, (n k : ℝ) * v k j := by
      have hpj : p₅ j = (eR i).1 := by
        simp only [p₅, dif_pos (by omega : j.val < 2)]
        rw [show (⟨j.val, by omega⟩ : Fin 2) = i from Fin.ext hj]
      simpa [hpj, uf, NumberField.InfinitePlace.mult_isReal (eR i)] using hw_eq j
    have hwC (i : Fin 4) (j : Fin 5) (hj : j.val = i.val + 2) :
        2 * Real.log ((eC i).1 uf) = ∑ k, (n k : ℝ) * v k j := by
      have hpj : p₅ j = (eC i).1 := by
        simp only [p₅, dif_neg (by omega : ¬ j.val < 2)]
        rw [show (⟨j.val - 2, by omega⟩ : Fin 4) = i from Fin.ext (Nat.sub_eq_of_eq_add hj)]
      simpa [hpj, uf, NumberField.InfinitePlace.mult_isComplex (eC i)] using hw_eq j
    rw [← hwR 0 0 rfl, ← hwR 1 1 rfl, ← hwC 0 2 rfl, ← hwC 1 3 rfl, ← hwC 2 4 rfl]
    exact hQ_ge u hu_nt
  · intro μ hnorm hnt
    let x : N := ((μ : NumberField.RingOfIntegers N) : N)
    have h_dich : (∃ m : ℤ, 3 ≤ |m| ∧ x ^ 2 - (m : N) * x + 1 = 0) ∨
        IntermediateField.adjoin ℚ ({x} : Set N) = ⊤ := by
      have : FiniteDimensional F N := Module.Finite.of_restrictScalars_finite ℚ F N
      have hdegFN : Module.finrank F N = 2 := by
        have := Module.finrank_mul_finrank ℚ F N; rw [hdegF, hdegN] at this; omega
      have hpow_ne_one (k : ℕ) (hk : 0 < k) (hxk : x ^ k = 1) : False := hnt <|
        (NumberField.Units.mem_torsion _).mpr fun w => by
          have h1 : (w x) ^ k = 1 := by rw [← map_pow, hxk, map_one]
          rcases lt_trichotomy (w x) 1 with hlt | heq | hgt
          · linarith only [h1, pow_lt_one₀ (apply_nonneg w x) hlt hk.ne']
          · exact heq
          · linarith only [h1, one_lt_pow₀ hgt hk.ne']
      have hx_not_F : x ∉ Set.range (algebraMap F N) := fun ⟨y, hy⟩ =>
          hpow_ne_one 2 (by norm_num) <| by
        have hny : y ^ 2 = 1 := by
          have h1 : Algebra.norm F (algebraMap F N y) = y ^ Module.finrank F N :=
            Algebra.norm_algebraMap y
          rw [hy, hnorm, hdegFN] at h1; exact h1.symm
        rw [← hy, ← map_pow, hny, map_one]
      let b_vec : Fin 2 → N := ![1, x]
      have hli : LinearIndependent F b_vec := Fintype.linearIndependent_iff.mpr fun a ha => by
        rw [Fin.sum_univ_two] at ha
        simp only [b_vec, Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def, mul_one]
          at ha
        have ha1 : a 1 = 0 := by_contra fun h1 => hx_not_F ⟨-(a 1)⁻¹ * a 0, by
          have hmul : algebraMap F N (a 1) * x = -algebraMap F N (a 0) :=
            eq_neg_of_add_eq_zero_right ha
          rw [map_mul, map_neg, map_inv₀]; field_simp [(map_ne_zero _).mpr h1]
          linear_combination -hmul⟩
        have ha0 : a 0 = 0 := by
          rw [ha1, map_zero, zero_mul, add_zero] at ha
          exact (map_eq_zero_iff (algebraMap F N) (algebraMap F N).injective).mp ha
        intro i; fin_cases i <;> assumption
      let bF := basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hdegFN])
      have hbF0 : bF 0 = 1 := by simp [bF, b_vec]
      have hbF1 : bF 1 = x := by simp [bF, b_vec]
      let c0 := bF.repr (x * x) 0; let c1 := bF.repr (x * x) 1
      have hxx : x * x = algebraMap F N c0 + algebraMap F N c1 * x := by
        have h := (bF.sum_repr (x * x)).symm; rw [Fin.sum_univ_two, hbF0, hbF1] at h
        simpa [c0, c1, Algebra.smul_def] using h
      have hc0 : c0 = -1 := by
        have hM := Algebra.norm_eq_matrix_det bF x
        have h00 : Algebra.leftMulMatrix bF x 0 0 = 0 := by
          rw [Algebra.leftMulMatrix_eq_repr_mul, hbF0, mul_one, ← hbF1, bF.repr_self]; simp
        have h10 : Algebra.leftMulMatrix bF x 1 0 = 1 := by
          rw [Algebra.leftMulMatrix_eq_repr_mul, hbF0, mul_one, ← hbF1, bF.repr_self]; simp
        rw [Matrix.det_fin_two, h00, h10, show Algebra.leftMulMatrix bF x 0 1 = c0 by
            rw [Algebra.leftMulMatrix_eq_repr_mul, hbF1], zero_mul, mul_one, zero_sub, hnorm] at hM
        exact neg_eq_iff_eq_neg.mp hM.symm
      have hc1_eq : algebraMap F N c1 = x + x⁻¹ := by
        have h1 : algebraMap F N c1 * x = x ^ 2 + 1 := by
          linear_combination -(by rw [sq, hxx, hc0, map_neg, map_one]; ring :
            x ^ 2 - algebraMap F N c1 * x + 1 = 0)
        rw [← mul_one (algebraMap F N c1), ← mul_inv_cancel₀
          (fun h0 => μ.ne_zero (Subtype.ext h0) : x ≠ 0), ← mul_assoc, h1]; field_simp
      have hxinv_int : IsIntegral ℤ (x⁻¹) := by
        let μinv : NumberField.RingOfIntegers N := (μ⁻¹ : (NumberField.RingOfIntegers N)ˣ)
        exact (inv_eq_of_mul_eq_one_right (by
          change ((↑(μ * μ⁻¹) : NumberField.RingOfIntegers N) : N) = 1; simp : x * μinv = 1)) ▸
          μinv.2
      let E := IntermediateField.adjoin ℚ ({x} : Set N)
      let EF := E.comap (IsScalarTower.toAlgHom ℚ F N)
      have hc1_mem : c1 ∈ EF := by
        change algebraMap F N c1 ∈ E; rw [hc1_eq]
        exact E.add_mem (IntermediateField.subset_adjoin ℚ _ rfl)
          (E.inv_mem (IntermediateField.subset_adjoin ℚ _ rfl))
      rcases hminF EF with hbot | htop
      · left
        rcases integral_mem_bot c1 (hbot ▸ hc1_mem) ((isIntegral_algebraMap_iff
          (algebraMap F N).injective).mp (hc1_eq ▸
            (NumberField.RingOfIntegers.isIntegral_coe _).add hxinv_int)) with ⟨m, hm_eq⟩
        have hquad_m : x ^ 2 - (m : N) * x + 1 = 0 := by
          rw [← show algebraMap F N c1 = (m : N) by
              rw [hm_eq, ← IsScalarTower.algebraMap_apply ℚ F N]; exact map_intCast _ m,
            sq, hxx, hc0, map_neg, map_one]; ring
        refine ⟨m, by_contra fun hlt => hpow_ne_one 12 (by norm_num) ?_, hquad_m⟩; push Not at hlt
        rcases (by have := abs_lt.mp hlt; omega : m = -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2) with
          rfl | rfl | rfl | rfl | rfl <;> push_cast at hquad_m
        · rw [eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp
            (by linear_combination hquad_m : (x + 1) ^ 2 = 0))]; norm_num
        · rw [show (12 : ℕ) = 3 * 4 by rfl, pow_mul, sub_eq_zero.mp (by
            linear_combination (x - 1) * hquad_m : x ^ 3 - 1 = 0), one_pow]
        · rw [show (12 : ℕ) = 2 * 6 by rfl, pow_mul, (by
            linear_combination hquad_m : x ^ 2 = -1)]; norm_num
        · rw [show (12 : ℕ) = 3 * 4 by rfl, pow_mul, eq_neg_of_add_eq_zero_left (by
            linear_combination (x + 1) * hquad_m : x ^ 3 + 1 = 0)]; norm_num
        · rw [sub_eq_zero.mp (sq_eq_zero_iff.mp
            (by linear_combination hquad_m : (x - 1) ^ 2 = 0))]; norm_num
      · right
        have hlt_sub : (IsScalarTower.toAlgHom ℚ F N).fieldRange.toSubmodule < E.toSubmodule :=
          lt_of_le_of_ne (by rintro z ⟨y, rfl⟩; exact show y ∈ EF from htop ▸ trivial) fun heq =>
            hx_not_F (show x ∈ (IsScalarTower.toAlgHom ℚ F N).fieldRange.toSubmodule from
              heq ▸ IntermediateField.subset_adjoin ℚ ({x} : Set N) rfl)
        have hfin_F : Module.finrank ℚ (IsScalarTower.toAlgHom ℚ F N).fieldRange.toSubmodule = 10 :=
          by have h1 :=
              (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom ℚ F N)).toLinearEquiv.finrank_eq
             rw [← AlgHom.fieldRange_toSubalgebra] at h1; exact h1.symm.trans hdegF
        have hfinE : Module.finrank ℚ E.toSubmodule = 20 := by
          have hmulE := Module.finrank_mul_finrank ℚ E N; rw [hdegN] at hmulE
          have hgt : 10 < Module.finrank ℚ E := hfin_F ▸ Submodule.finrank_lt_finrank_of_lt hlt_sub
          have h2 : ¬ 2 ≤ Module.finrank E N := fun _ => by nlinarith
          have h1 : Module.finrank E N = 1 := by have := Module.finrank_pos (R := E) (M := N); omega
          change Module.finrank ℚ E = 20; rw [h1, mul_one] at hmulE; exact hmulE
        exact eq_top_iff.mpr fun z _ => show z ∈ E.toSubmodule from
          (Submodule.eq_top_of_finrank_eq (by rw [hfinE, hdegN])).symm ▸ trivial
    rcases h_dich with ⟨m, hm, hquad⟩ | hgen
    · classical
      let M : ℝ := (|m| : ℝ); have hM3 : 3 ≤ M := by dsimp only [M]; exact_mod_cast hm
      have hM2_ge : 5 ≤ M ^ 2 - 4 := by nlinarith only [hM3]
      have hsqrt_gt2 : 2 < Real.sqrt (M ^ 2 - 4) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by linarith only [hM2_ge])
      let R : ℝ := (M + Real.sqrt (M ^ 2 - 4)) / 2
      have hR_gt : (5 / 2 : ℝ) < R := by simp only [R]; linarith only [hM3, hsqrt_gt2]
      have hR_gt1 : 1 < R := by linarith only [hR_gt]
      have hR_pos : 0 < R := by linarith only [hR_gt]
      have hRinv_eq : R⁻¹ = (M - Real.sqrt (M ^ 2 - 4)) / 2 := (eq_inv_of_mul_eq_one_right (by
        simp only [R]; nlinarith only [Real.sq_sqrt (by linarith only [hM2_ge] : 0 ≤ M ^ 2 - 4)]))
        |>.symm
      have hR_sum : R + R⁻¹ = M := by rw [hRinv_eq]; simp only [R]; ring
      have hmod_dich (σ : N →+* ℂ) : ‖σ x‖ = R ∨ ‖σ x‖ = R⁻¹ := by
        have hq : (σ x) ^ 2 - (m : ℂ) * σ x + 1 = 0 := by simpa [x] using congrArg σ hquad
        let sgn : ℝ := if 0 ≤ m then 1 else -1
        have hmM : (m : ℂ) = ((sgn * (R + R⁻¹) : ℝ) : ℂ) := by
          rw [hR_sum, ← Complex.ofReal_intCast]; congr 1; dsimp [M, sgn]; split_ifs with h0
          · rw [abs_of_nonneg (by exact_mod_cast h0), one_mul]
          · rw [abs_of_neg (by exact_mod_cast not_le.mp h0)]; ring
        rw [hmM, Complex.ofReal_mul, Complex.ofReal_add] at hq
        have hfac : (σ x - (sgn : ℂ) * (R : ℂ)) * (σ x - (sgn : ℂ) * ((R⁻¹ : ℝ) : ℂ)) = 0 := by
          have hs2 : ((sgn : ℝ) : ℂ) ^ 2 = 1 := by
            exact_mod_cast (by dsimp [sgn]; split_ifs <;> norm_num : sgn ^ 2 = 1)
          have hRRinv : (R : ℂ) * ((R⁻¹ : ℝ) : ℂ) = 1 := by
            rw [← Complex.ofReal_mul, mul_inv_cancel₀ hR_pos.ne', Complex.ofReal_one]
          linear_combination hq + (R : ℂ) * ((R⁻¹ : ℝ) : ℂ) * hs2 + hRRinv
        have hsgn_abs (t : ℝ) (ht : 0 < t) : ‖(sgn : ℂ) * (t : ℂ)‖ = t := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos ht, show |sgn| = 1 by dsimp [sgn]; split_ifs <;> norm_num, one_mul]
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact Or.inl (by rw [sub_eq_zero.mp h1, hsgn_abs R hR_pos])
        · exact Or.inr (by rw [sub_eq_zero.mp h2, hsgn_abs R⁻¹ (inv_pos.mpr hR_pos)])
      let S_hi := Finset.univ.filter (fun σ : N →+* ℂ => ‖σ x‖ = R)
      let S_lo := Finset.univ.filter (fun σ : N →+* ℂ => ‖σ x‖ ≠ R)
      have hab : S_hi.card + S_lo.card = Module.finrank ℚ N := by
        rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, NumberField.Embeddings.card]
      have ha_eq_b : S_hi.card = S_lo.card := (pow_right_strictMono₀ hR_gt1).injective <| by
        rw [← one_mul (R ^ S_lo.card), ← prod_emb_norm_eq_one_of_unit μ,
          ← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (N →+* ℂ)))
            (p := fun σ => ‖σ x‖ = R),
          Finset.prod_congr rfl (fun σ hσ => (Finset.mem_filter.mp hσ).2), Finset.prod_const,
          (Finset.prod_congr rfl fun σ hσ =>
            (hmod_dich σ).resolve_left (Finset.mem_filter.mp hσ).2).trans (Finset.prod_const _),
          mul_assoc, ← mul_pow, inv_mul_cancel₀ hR_pos.ne', one_pow, mul_one]
      have ha_pos : 0 < S_hi.card := by rw [hdegN] at hab; omega
      have hmulH : Height.mulHeight₁ x = R ^ S_hi.card := by
        rw [NumberField.mulHeight₁_eq,
          finprod_finitePlace_max_eq_one (NumberField.RingOfIntegers.isIntegral_coe _), mul_one,
          infinitePlace_prod_max_eq_emb x, ← Finset.prod_filter_mul_prod_filter_not
            (s := (Finset.univ : Finset (N →+* ℂ))) (p := fun σ => ‖σ x‖ = R),
          (Finset.prod_congr rfl fun σ hσ => by
            rw [(Finset.mem_filter.mp hσ).2, max_eq_left hR_gt1.le]).trans (Finset.prod_const _),
          Finset.prod_eq_one fun σ hσ => by
            rw [(hmod_dich σ).resolve_left (Finset.mem_filter.mp hσ).2,
              max_eq_right (inv_lt_one_of_one_lt₀ hR_gt1).le], mul_one]
      have habsH : absLogHeight x = (1 / 2 : ℝ) * Real.log R := by
        simp only [absLogHeight, Height.logHeight₁_eq_log_mulHeight₁, hmulH, Real.log_pow,
          show Module.finrank ℚ N = 2 * S_hi.card by omega, Nat.cast_mul, Nat.cast_ofNat]
        field_simp [(Nat.cast_ne_zero.mpr ha_pos.ne' : (S_hi.card : ℝ) ≠ 0)]
      linarith only [habsH, Real.log_le_log (by norm_num : (0 : ℝ) < 5 / 2) hR_gt.le,
        Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 5),
        show Real.log (5 / 2 : ℝ) = -Real.log (2 / 5 : ℝ) by rw [← Real.log_inv]; norm_num]
    · classical
      have hx_int : IsIntegral ℤ x := NumberField.RingOfIntegers.isIntegral_coe _
      let eRingN : Fin 20 ≃ (N →+* ℂ) :=
        (Fintype.equivFinOfCardEq (by rw [NumberField.Embeddings.card N ℂ, hdegN])).symm
      let eN : Fin 20 ≃ (N →ₐ[ℚ] ℂ) := eRingN.trans
        { toFun := RingHom.toRatAlgHom, invFun := AlgHom.toRingHom,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      have hV_discr : ((29 ^ 6 * 1009 ^ 3 : ℝ) ^ 2) ≤
          ‖(Algebra.embeddingsMatrixReindex ℚ ℂ (fun j : Fin 20 => x ^ (j : ℕ)) eN).det‖ ^ 2 :=
        ((by exact_mod_cast hdiscrN : ((29 ^ 6 * 1009 ^ 3) ^ 2 : ℝ) ≤
          |(NumberField.discr N : ℝ)|)).trans (remak_power_discr N 20 hdegN x hx_int hgen eN)
      let c : Fin 20 → ℂ := fun i => if 1 ≤ ‖eN i x‖ then (eN i x) ^ (-19 : ℤ) else 1
      have hhad : (∏ i : Fin 20, ‖c i‖) ^ 2 *
          ‖(Algebra.embeddingsMatrixReindex ℚ ℂ (fun j : Fin 20 => x ^ (j : ℕ)) eN).det‖ ^ 2 ≤
          (20 : ℝ) ^ 20 := (hadamard_power_bound 20 x eN c).trans <|
        (Finset.prod_le_prod (g := fun _ => (20 : ℝ))
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) fun i _ =>
          (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun j _ => by
            have hle : ‖c i‖ * ‖eN i x‖ ^ (j : ℕ) ≤ 1 := by
              dsimp only [c]; split_ifs with h1
              · rw [norm_zpow, ← zpow_natCast, ← zpow_add₀ (by linarith only [h1])]
                exact zpow_le_one_of_nonpos₀ h1 (by omega)
              · rw [norm_one, one_mul]; exact pow_le_one₀ (norm_nonneg _) (le_of_not_ge h1)
            nlinarith only [hle, mul_nonneg (norm_nonneg (c i))
              (pow_nonneg (norm_nonneg (eN i x)) (j : ℕ))]).trans_eq (by simp)).trans_eq (by simp)
      have hc_inv : (∏ i : Fin 20, ‖c i‖) * (∏ i : Fin 20, max ‖eN i x‖ 1) ^ 19 = 1 := by
        rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun i _ => by
          dsimp only [c]; split_ifs with h1
          · rw [max_eq_left h1, norm_zpow, ← zpow_natCast ‖eN i x‖ 19,
              ← zpow_add₀ (by linarith only [h1]), show (-19 : ℤ) + (19 : ℕ) = 0 by norm_num,
              zpow_zero]
          · rw [max_eq_right (le_of_not_ge h1), norm_one, one_pow, mul_one]
      have hmulH_eq : ∏ i : Fin 20, max ‖eN i x‖ 1 = Height.mulHeight₁ x := by
        rw [NumberField.mulHeight₁_eq, finprod_finitePlace_max_eq_one hx_int, mul_one,
          infinitePlace_prod_max_eq_emb x]; exact Equiv.prod_comp eRingN (fun σ => max ‖σ x‖ 1)
      have hV_le : ‖(Algebra.embeddingsMatrixReindex ℚ ℂ (fun j : Fin 20 => x ^ (j : ℕ)) eN).det‖ ^
          2 ≤ (20 : ℝ) ^ 20 * (Height.mulHeight₁ x) ^ 38 := by
        have hm1 : (∏ i : Fin 20, ‖c i‖) ^ 2 * (Height.mulHeight₁ x) ^ 38 = 1 := by
          rw [← hmulH_eq, show (∏ i : Fin 20, max ‖eN i x‖ 1) ^ 38 =
              ((∏ i : Fin 20, max ‖eN i x‖ 1) ^ 19) ^ 2 by ring, ← mul_pow, hc_inv, one_pow]
        have hmul := mul_le_mul_of_nonneg_left hhad
          (pow_nonneg (zero_le_one.trans (Height.one_le_mulHeight₁ x)) 38)
        rwa [← mul_assoc, mul_comm ((Height.mulHeight₁ x) ^ 38), hm1, one_mul,
          mul_comm ((Height.mulHeight₁ x) ^ 38)] at hmul
      by_contra hlt; push Not at hlt
      have hpow38 : (Height.mulHeight₁ x) ^ 38 < (3 : ℝ) ^ 8 := by
        rw [show Height.mulHeight₁ x = Real.exp (Height.logHeight₁ x) from by
            rw [Height.logHeight₁_eq_log_mulHeight₁,
              Real.exp_log (zero_lt_one.trans_le (Height.one_le_mulHeight₁ x))], ← Real.exp_nat_mul]
        exact exp_mul_lt_pow (by
          simp only [absLogHeight, hdegN, Nat.cast_ofNat] at hlt; push_cast; linarith only [hlt])
          (by norm_num) (by norm_num)
      exact absurd (lt_of_le_of_lt (hV_discr.trans hV_le) (mul_lt_mul_of_pos_left hpow38
        (by positivity))) (by norm_num)

end SingmastersConjecture
