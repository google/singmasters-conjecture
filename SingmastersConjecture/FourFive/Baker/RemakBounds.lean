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

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 2000000 in
-- Ported monolithic proof from LEMMA proof graph.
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
        (1 : ℝ) / 100 ≤ absLogHeight ((μ : NumberField.RingOfIntegers N) : N) :=
by
  have h_hadamard : ∀ (n : ℕ) (W : Matrix (Fin n) (Fin n) ℂ),
      ‖W.det‖ ^ 2 ≤ ∏ i : Fin n, ∑ j : Fin n, ‖W i j‖ ^ 2 := by
    intro n W
    cases n with
    | zero => simp
    | succ m =>
      let f : Fin (m + 1) → EuclideanSpace ℂ (Fin (m + 1)) := fun i => WithLp.toLp 2 (W i)
      let std := EuclideanSpace.basisFun (Fin (m + 1)) ℂ
      have h_dim : Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1))) =
        Fintype.card (Fin (m + 1)) := by
        rw [finrank_euclideanSpace_fin, Fintype.card_fin]
      let e := InnerProductSpace.gramSchmidtOrthonormalBasis h_dim f
      have hmat_f : std.toBasis.toMatrix f = W.transpose := by
        ext j i
        rw [Module.Basis.toMatrix_apply, Matrix.transpose_apply]
        change (std.repr (f i)).ofLp j = W i j
        rw [EuclideanSpace.basisFun_repr]
      have hdet_std : std.toBasis.det f = W.det := by
        rw [Module.Basis.det_apply, hmat_f, Matrix.det_transpose]
      let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := std.toBasis.toMatrix e
      have hU_entry : ∀ k i, U k i = (e i).ofLp k := fun k i => by
        simp only [U, Module.Basis.toMatrix_apply]
        change (std.repr (e i)).ofLp k = (e i).ofLp k
        rw [EuclideanSpace.basisFun_repr]
      have hUU : U.conjTranspose * U = 1 := by
        ext i j
        rw [Matrix.mul_apply, Matrix.one_apply]
        have hsum : ∑ k : Fin (m + 1), U.conjTranspose i k * U k j = inner ℂ (e i) (e j) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.conjTranspose_apply, hU_entry k i, hU_entry k j, Pi.star_apply, mul_comm]
        rw [hsum]
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl, inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]
          simp
        · rw [if_neg hij, e.orthonormal.2 hij]
      have hUdet_norm : ‖U.det‖ = 1 := by
        have h1 : (‖U.det‖ : ℂ) ^ 2 = 1 := by
          calc (‖U.det‖ : ℂ) ^ 2
              = starRingEnd ℂ U.det * U.det := (Complex.conj_mul' U.det).symm
            _ = U.conjTranspose.det * U.det := by rw [Matrix.det_conjTranspose]; rfl
            _ = (U.conjTranspose * U).det := (Matrix.det_mul _ _).symm
            _ = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det := by rw [hUU]
            _ = 1 := Matrix.det_one
        have h2 : ‖U.det‖ ^ 2 = 1 := by exact_mod_cast h1
        have hnn : 0 ≤ ‖U.det‖ := norm_nonneg _
        nlinarith only [h2, hnn]
      have hmul_mat : U * e.toBasis.toMatrix f = std.toBasis.toMatrix f :=
        Module.Basis.toMatrix_mul_toMatrix std.toBasis e.toBasis f
      have hWdet : W.det = U.det * e.toBasis.det f := by
        rw [← hdet_std, Module.Basis.det_apply, Module.Basis.det_apply, ← hmul_mat, Matrix.det_mul]
      have hgs : e.toBasis.det f = ∏ i : Fin (m + 1), inner ℂ (e i) (f i) :=
        InnerProductSpace.gramSchmidtOrthonormalBasis_det h_dim f
      have hnorm_le : ‖W.det‖ ≤ ∏ i : Fin (m + 1), ‖f i‖ := by
        rw [hWdet, norm_mul, hUdet_norm, one_mul, hgs, norm_prod]
        refine Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => ?_
        calc ‖inner ℂ (e i) (f i)‖ ≤ ‖e i‖ * ‖f i‖ := norm_inner_le_norm (e i) (f i)
          _ = 1 * ‖f i‖ := by rw [e.orthonormal.1 i]
          _ = ‖f i‖ := one_mul _
      calc ‖W.det‖ ^ 2 ≤ (∏ i : Fin (m + 1), ‖f i‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        _ = ∏ i : Fin (m + 1), ‖f i‖ ^ 2 := (Finset.prod_pow _ _ _).symm
        _ = ∏ i : Fin (m + 1), ∑ j : Fin (m + 1), ‖W i j‖ ^ 2 := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [EuclideanSpace.norm_sq_eq]
  have h_subgauss : ∀ x : ℝ,
      ∑ j : Fin 10, Real.exp ((2 * (j : ℝ) - 9) * x) ≤ 10 * Real.exp ((33 / 2 : ℝ) * x ^ 2) := by
    intro x
    have hexp_tsum : ∀ y : ℝ, Real.exp y = ∑' n : ℕ, y ^ n / (n.factorial : ℝ) := by
      intro y
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
      refine tsum_congr fun n => ?_
      rw [smul_eq_mul, inv_mul_eq_div]
    have hpair_sum : ∀ y : ℝ,
      Summable (fun m : ℕ => 2 * y ^ (2 * m) / ((2 * m).factorial : ℝ)) := by
      intro y
      have hs := (Real.summable_pow_div_factorial y).comp_injective
        (fun a b (h : 2 * a = 2 * b) => by omega)
      simpa [Function.comp_def, mul_div_assoc] using hs.mul_left 2
    have hpair : ∀ y : ℝ,
        Real.exp y + Real.exp (-y) = ∑' m : ℕ, 2 * y ^ (2 * m) / ((2 * m).factorial : ℝ) := by
      intro y
      rw [hexp_tsum y, hexp_tsum (-y),
        ← (Real.summable_pow_div_factorial y).tsum_add (Real.summable_pow_div_factorial (-y))]
      have hs_add : Summable
        (fun n : ℕ => y ^ n / (n.factorial : ℝ) + (-y) ^ n / (n.factorial : ℝ)) :=
        (Real.summable_pow_div_factorial y).add (Real.summable_pow_div_factorial (-y))
      have hs_even := hs_add.comp_injective (fun a b (h : 2 * a = 2 * b) => by omega)
      have hs_odd := hs_add.comp_injective (fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega)
      rw [← tsum_even_add_odd hs_even hs_odd]
      have hodd_zero : (∑' k : ℕ, (y ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) +
          (-y) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))) = 0 := by
        have h0 : (fun k : ℕ => y ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) +
            (-y) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) = fun _ => 0 := by
          ext k
          rw [Odd.neg_pow ⟨k, rfl⟩, neg_div, add_neg_cancel]
        rw [h0, tsum_zero]
      rw [hodd_zero, add_zero]
      refine tsum_congr fun k => ?_
      rw [Even.neg_pow ⟨k, by ring⟩]
      ring
    have hlhs_group : ∑ j : Fin 10, Real.exp ((2 * (j : ℝ) - 9) * x) =
        (Real.exp x + Real.exp (-x)) + (Real.exp (3 * x) + Real.exp (-(3 * x))) +
        (Real.exp (5 * x) + Real.exp (-(5 * x))) + (Real.exp (7 * x) + Real.exp (-(7 * x))) +
        (Real.exp (9 * x) + Real.exp (-(9 * x))) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
        Nat.cast_zero, Nat.cast_add, Nat.cast_one, add_zero]
      have h0 : (2 * (0 : ℝ) - 9) * x = -(9 * x) := by ring
      have h1 : (2 * ((0 : ℝ) + 1) - 9) * x = -(7 * x) := by ring
      have h2 : (2 * ((0 : ℝ) + 1 + 1) - 9) * x = -(5 * x) := by ring
      have h3 : (2 * ((0 : ℝ) + 1 + 1 + 1) - 9) * x = -(3 * x) := by ring
      have h4 : (2 * ((0 : ℝ) + 1 + 1 + 1 + 1) - 9) * x = -x := by ring
      have h5 : (2 * ((0 : ℝ) + 1 + 1 + 1 + 1 + 1) - 9) * x = x := by ring
      have h6 : (2 * ((0 : ℝ) + 1 + 1 + 1 + 1 + 1 + 1) - 9) * x = 3 * x := by ring
      have h7 : (2 * ((0 : ℝ) + 1 + 1 + 1 + 1 + 1 + 1 + 1) - 9) * x = 5 * x := by ring
      have h8 : (2 * ((0 : ℝ) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) - 9) * x = 7 * x := by ring
      have h9 : (2 * ((0 : ℝ) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) - 9) * x = 9 * x := by ring
      rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
      ring
    let fL : ℕ → ℝ := fun m =>
      (2 * (1 ^ (2 * m) + 3 ^ (2 * m) + 5 ^ (2 * m) + 7 ^ (2 * m) + 9 ^ (2 * m) : ℝ) /
        ((2 * m).factorial : ℝ)) * (x ^ 2) ^ m
    let fR : ℕ → ℝ := fun m =>
      (10 * (33 / 2 : ℝ) ^ m / (m.factorial : ℝ)) * (x ^ 2) ^ m
    have hs1 := hpair_sum x
    have hs3 := hpair_sum (3 * x)
    have hs5 := hpair_sum (5 * x)
    have hs7 := hpair_sum (7 * x)
    have hs9 := hpair_sum (9 * x)
    have hL_eq : ∑ j : Fin 10, Real.exp ((2 * (j : ℝ) - 9) * x) = ∑' m : ℕ, fL m := by
      rw [hlhs_group, hpair x, hpair (3 * x), hpair (5 * x), hpair (7 * x), hpair (9 * x)]
      rw [← hs1.tsum_add hs3, ← (hs1.add hs3).tsum_add hs5,
        ← ((hs1.add hs3).add hs5).tsum_add hs7, ← (((hs1.add hs3).add hs5).add hs7).tsum_add hs9]
      refine tsum_congr fun m => ?_
      simp only [fL, mul_pow, pow_mul]
      ring
    have hsL : Summable fL := by
      have h := (((hs1.add hs3).add hs5).add hs7).add hs9
      refine h.congr fun m => ?_
      simp only [fL, mul_pow, pow_mul]
      ring
    have hR_eq : 10 * Real.exp ((33 / 2 : ℝ) * x ^ 2) = ∑' m : ℕ, fR m := by
      rw [hexp_tsum ((33 / 2 : ℝ) * x ^ 2), ← tsum_mul_left]
      refine tsum_congr fun m => ?_
      simp only [fR, mul_pow]
      ring
    have hsR : Summable fR := by
      have h := (Real.summable_pow_div_factorial ((33 / 2 : ℝ) * x ^ 2)).mul_left 10
      refine h.congr fun m => ?_
      simp only [fR, mul_pow]
      ring
    have hind : ∀ m : ℕ, 3 ≤ m → 162 ^ m * m.factorial ≤ 33 ^ m * (2 * m).factorial := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        have hf3 : Nat.factorial 3 = 6 := rfl
        have hf6 : Nat.factorial 6 = 720 := rfl
        rw [show 2 * 3 = 6 by rfl, hf3, hf6]
        norm_num
      | succ k hk ih =>
        have hfac : (2 * (k + 1)).factorial = 2 * (k + 1) * (2 * k + 1) * (2 * k).factorial := by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
          ring
        have h162 : 162 ≤ 66 * (2 * k + 1) := by omega
        calc 162 ^ (k + 1) * (k + 1).factorial
            = 162 * (k + 1) * (162 ^ k * k.factorial) := by
                rw [pow_succ, Nat.factorial_succ]; ring
          _ ≤ 66 * (2 * k + 1) * (k + 1) * (33 ^ k * (2 * k).factorial) :=
                Nat.mul_le_mul (Nat.mul_le_mul_right (k + 1) h162) ih
          _ = 33 ^ (k + 1) * (2 * (k + 1)).factorial := by
                rw [hfac, pow_succ]; ring
    rw [hL_eq, hR_eq]
    refine hsL.tsum_le_tsum (fun m => ?_) hsR
    dsimp only [fL, fR]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (sq_nonneg x) m)
    match m with
    | 0 =>
      have hf0 : Nat.factorial 0 = 1 := rfl
      rw [show 2 * 0 = 0 by rfl, hf0]; norm_num
    | 1 =>
      have hf1 : Nat.factorial 1 = 1 := rfl
      have hf2 : Nat.factorial 2 = 2 := rfl
      rw [show 2 * 1 = 2 by rfl, hf1, hf2]; norm_num
    | 2 =>
      have hf2 : Nat.factorial 2 = 2 := rfl
      have hf4 : Nat.factorial 4 = 24 := rfl
      rw [show 2 * 2 = 4 by rfl, hf2, hf4]; norm_num
    | k + 3 =>
      have hnum : (1 : ℝ) ^ (2 * (k + 3)) + 3 ^ (2 * (k + 3)) + 5 ^ (2 * (k + 3)) +
          7 ^ (2 * (k + 3)) + 9 ^ (2 * (k + 3)) ≤ 5 * (81 : ℝ) ^ (k + 3) := by
        have h9 : (9 : ℝ) ^ (2 * (k + 3)) = (81 : ℝ) ^ (k + 3) := by
          rw [pow_mul]; norm_num
        have h1 : (1 : ℝ) ^ (2 * (k + 3)) ≤ 9 ^ (2 * (k + 3)) :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
        have h3 : (3 : ℝ) ^ (2 * (k + 3)) ≤ 9 ^ (2 * (k + 3)) :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
        have h5 : (5 : ℝ) ^ (2 * (k + 3)) ≤ 9 ^ (2 * (k + 3)) :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
        have h7 : (7 : ℝ) ^ (2 * (k + 3)) ≤ 9 ^ (2 * (k + 3)) :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
        linarith only [h9, h1, h3, h5, h7]
      have hfac1 : (0 : ℝ) < ((k + 3).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 3)
      have hfac2 : (0 : ℝ) < ((2 * (k + 3)).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos (2 * (k + 3))
      have hnat : ((162 : ℝ) ^ (k + 3)) * ((k + 3).factorial : ℝ) ≤
          ((33 : ℝ) ^ (k + 3)) * ((2 * (k + 3)).factorial : ℝ) := by
        exact_mod_cast hind (k + 3) (by omega)
      have h162 : (162 : ℝ) ^ (k + 3) = (81 : ℝ) ^ (k + 3) * (2 : ℝ) ^ (k + 3) := by
        rw [← mul_pow]; norm_num
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k + 3) := by positivity
      have hstep : 10 * (81 : ℝ) ^ (k + 3) / ((2 * (k + 3)).factorial : ℝ) ≤
          10 * (33 / 2 : ℝ) ^ (k + 3) / ((k + 3).factorial : ℝ) := by
        rw [div_pow, div_le_div_iff₀ hfac2 hfac1]
        have hmul : (81 : ℝ) ^ (k + 3) * ((k + 3).factorial : ℝ) ≤
            (33 : ℝ) ^ (k + 3) / (2 : ℝ) ^ (k + 3) * ((2 * (k + 3)).factorial : ℝ) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ h2pos]
          rw [h162] at hnat
          calc (81 : ℝ) ^ (k + 3) * ((k + 3).factorial : ℝ) * (2 : ℝ) ^ (k + 3)
              = (81 : ℝ) ^ (k + 3) * (2 : ℝ) ^ (k + 3) * ((k + 3).factorial : ℝ) := by ring
            _ ≤ (33 : ℝ) ^ (k + 3) * ((2 * (k + 3)).factorial : ℝ) := hnat
        linarith only [hmul]
      calc 2 * ((1 : ℝ) ^ (2 * (k + 3)) + 3 ^ (2 * (k + 3)) + 5 ^ (2 * (k + 3)) +
              7 ^ (2 * (k + 3)) + 9 ^ (2 * (k + 3))) / ((2 * (k + 3)).factorial : ℝ)
          ≤ 2 * (5 * (81 : ℝ) ^ (k + 3)) / ((2 * (k + 3)).factorial : ℝ) :=
              div_le_div_of_nonneg_right (by linarith only [hnum]) hfac2.le
        _ = 10 * (81 : ℝ) ^ (k + 3) / ((2 * (k + 3)).factorial : ℝ) := by ring
        _ ≤ 10 * (33 / 2 : ℝ) ^ (k + 3) / ((k + 3).factorial : ℝ) := hstep
  have h_power_discr : ∀ (K : Type) [Field K] [NumberField K] (d : ℕ),
      Module.finrank ℚ K = d →
      ∀ (x : K), IsIntegral ℤ x → IntermediateField.adjoin ℚ ({x} : Set K) = ⊤ →
        (|NumberField.discr K| : ℚ) ≤ |Algebra.discr ℚ (fun j : Fin d => x ^ (j : ℕ))| := by
    intro K _ _ d hd x hx_int hgen
    have hx_intQ : IsIntegral ℚ x := hx_int.tower_top
    have hmin_deg : (minpoly ℚ x).natDegree = d := by
      rw [← IntermediateField.adjoin.finrank hx_intQ, hgen]
      rw [(IntermediateField.topEquiv (F := ℚ) (E := K)).toLinearEquiv.finrank_eq, hd]
    have hli : LinearIndependent ℚ (fun j : Fin d => x ^ (j : ℕ)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let p : Polynomial ℚ := ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)
      have hp_eval : Polynomial.aeval x p = 0 := by
        simp only [p, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
        simpa [Algebra.smul_def] using hc
      have hp_coeff : ∀ k : ℕ, p.coeff k = ∑ j : Fin d, if (j : ℕ) = k then c j else 0 := by
        intro k
        simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hjk : (j : ℕ) = k
        · simp [hjk]
        · have hkj : k ≠ (j : ℕ) := fun h => hjk h.symm
          simp [hjk, hkj]
      have hp0 : p = 0 := by
        by_contra hne
        have hdvd : minpoly ℚ x ∣ p := minpoly.dvd ℚ x hp_eval
        have hdeg_ge : d ≤ p.natDegree := by
          rw [← hmin_deg]
          exact Polynomial.natDegree_le_of_dvd hdvd hne
        have hlc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
        apply hlc
        rw [hp_coeff]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [if_neg (by omega)]
      intro j
      have h0 : p.coeff (j : ℕ) = 0 := by rw [hp0, Polynomial.coeff_zero]
      rw [hp_coeff] at h0
      have hsum : (∑ i : Fin d, if (i : ℕ) = (j : ℕ) then c i else 0) = c j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; rw [if_neg (fun h => hij (Fin.ext h))]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hsum] at h0
      exact h0
    have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers K)) =
      d := by
      rw [← Module.finrank_eq_card_basis (NumberField.integralBasis K), hd]
    let e_idx := Fintype.equivFinOfCardEq hcard
    let b_int : Module.Basis (Fin d) ℚ K := (NumberField.integralBasis K).reindex e_idx
    let xO : NumberField.RingOfIntegers K := ⟨x, hx_int⟩
    let P : Matrix (Fin d) (Fin d) ℤ :=
      Matrix.of fun i j => (NumberField.RingOfIntegers.basis K).repr (xO ^ (j : ℕ)) (e_idx.symm i)
    let PQ : Matrix (Fin d) (Fin d) ℚ := P.map (algebraMap ℤ ℚ)
    have hvec : (fun j : Fin d => x ^ (j : ℕ)) = Matrix.vecMul b_int (PQ.map (algebraMap ℚ K)) := by
      ext j
      rw [Matrix.vecMul, dotProduct]
      have hxpow : (algebraMap (NumberField.RingOfIntegers K) K) (xO ^ (j : ℕ)) = x ^ (j : ℕ) := by
        rw [map_pow]; rfl
      have hsum0 := ((NumberField.integralBasis K).sum_repr (x ^ (j : ℕ))).symm
      rw [hsum0, ← Equiv.sum_comp e_idx.symm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hrep : (NumberField.integralBasis K).repr (x ^ (j : ℕ)) (e_idx.symm i) = PQ i j := by
        rw [← hxpow]
        exact NumberField.integralBasis_repr_apply K (xO ^ (j : ℕ)) (e_idx.symm i)
      rw [hrep, Matrix.map_apply, Algebra.smul_def, mul_comm]
      have hb : b_int i = (NumberField.integralBasis K) (e_idx.symm i) := by
        simp [b_int, Module.Basis.coe_reindex]
      rw [hb]
    have hdiscr_eq : Algebra.discr ℚ (fun j : Fin d => x ^ (j : ℕ)) =
        PQ.det ^ 2 * (NumberField.discr K : ℚ) := by
      rw [hvec, Algebra.discr_of_matrix_vecMul]
      congr 1
      simp only [b_int, Module.Basis.coe_reindex]
      rw [Algebra.discr_reindex ℚ (NumberField.integralBasis K) e_idx, ← NumberField.coe_discr K]
    have hPQ_det : PQ.det = (P.det : ℚ) := (RingHom.map_det (algebraMap ℤ ℚ) P).symm
    have hPdet_ne : P.det ≠ 0 := by
      intro h0
      have hPQ0 : PQ.det = 0 := by rw [hPQ_det, h0, Int.cast_zero]
      rcases Matrix.exists_mulVec_eq_zero_iff.mpr hPQ0 with ⟨v, hv_ne, hv_zero⟩
      apply hv_ne
      rw [Fintype.linearIndependent_iff] at hli
      ext j
      exact hli v (by
        have h1 : ∑ k : Fin d, v k • x ^ (k : ℕ) =
            ∑ i : Fin d, (∑ k : Fin d, PQ i k * v k) • b_int i := by
          calc ∑ k : Fin d, v k • x ^ (k : ℕ)
              = ∑ k : Fin d, v k • (∑ i : Fin d, PQ i k • b_int i) := by
                  refine Finset.sum_congr rfl fun k _ => ?_
                  have hxk := congrFun hvec k
                  rw [hxk, Matrix.vecMul, dotProduct]
                  congr 1
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Matrix.map_apply, Algebra.smul_def, mul_comm]
            _ = ∑ k : Fin d, ∑ i : Fin d, (PQ i k * v k) • b_int i := by
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [Finset.smul_sum]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [smul_smul, mul_comm]
            _ = ∑ i : Fin d, ∑ k : Fin d, (PQ i k * v k) • b_int i := Finset.sum_comm
            _ = ∑ i : Fin d, (∑ k : Fin d, PQ i k * v k) • b_int i := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_smul]
        rw [h1]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hi := congrFun hv_zero i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
        rw [hi, zero_smul]) j
    have hPQ_ge : (1 : ℚ) ≤ PQ.det ^ 2 := by
      have habs : (1 : ℤ) ≤ |P.det| := Int.one_le_abs hPdet_ne
      have hsq : |P.det| ^ 2 = P.det ^ 2 := sq_abs P.det
      have h1 : (1 : ℤ) ≤ P.det ^ 2 := by nlinarith only [habs, hsq]
      rw [hPQ_det]
      exact_mod_cast h1
    rw [hdiscr_eq, abs_mul, abs_of_nonneg (sq_nonneg PQ.det)]
    calc |(NumberField.discr K : ℚ)| = 1 * |(NumberField.discr K : ℚ)| := (one_mul _).symm
      _ ≤ PQ.det ^ 2 * |(NumberField.discr K : ℚ)| :=
          mul_le_mul_of_nonneg_right hPQ_ge (abs_nonneg _)
  have h_unit_emb_prod : ∀ (K : Type) [Field K] [NumberField K]
      (u : (NumberField.RingOfIntegers K)ˣ),
      ∏ σ : K →+* ℂ, ‖σ ((u : NumberField.RingOfIntegers K) : K)‖ = 1 := by
    intro K _ _ u
    classical
    let x : K := ((u : NumberField.RingOfIntegers K) : K)
    have hfib := Finset.prod_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (K →+* ℂ)))
      (t := (Finset.univ : Finset (NumberField.InfinitePlace K)))
      (g := NumberField.InfinitePlace.mk)
      (fun _ _ => Finset.mem_univ _)
      (fun σ => ‖σ x‖)
    rw [← hfib]
    have h1 : (∏ w : NumberField.InfinitePlace K,
        ∏ σ ∈ Finset.univ.filter (fun σ => NumberField.InfinitePlace.mk σ = w), ‖σ x‖) =
        ∏ w : NumberField.InfinitePlace K, w x ^ w.mult := by
      refine Finset.prod_congr rfl fun w _ => ?_
      have hconst : ∀ σ ∈ Finset.univ.filter (fun σ => NumberField.InfinitePlace.mk σ = w),
          ‖σ x‖ = w x := by
        intro σ hσ
        rw [← (Finset.mem_filter.mp hσ).2, NumberField.InfinitePlace.apply]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const,
        NumberField.InfinitePlace.card_filter_mk_eq]
    rw [h1, NumberField.InfinitePlace.prod_eq_abs_norm x]
    have hnu := NumberField.Units.norm K u
    change |(Algebra.norm ℚ) x| = 1 at hnu
    exact_mod_cast hnu
  have h_int_mulHeight : ∀ (K : Type) [Field K] [NumberField K] (x : K),
      IsIntegral ℤ x →
      Height.mulHeight₁ x = ∏ σ : K →+* ℂ, max ‖σ x‖ 1 := by
    intro K _ _ x hx_int
    classical
    have hfin1 : ∏ᶠ w : NumberField.FinitePlace K, max (w x) 1 = 1 := by
      have hle : ∀ w : NumberField.FinitePlace K, max (w x) 1 = 1 := by
        intro w
        refine max_eq_right ?_
        rw [← NumberField.FinitePlace.norm_embedding_eq]
        exact NumberField.FinitePlace.norm_le_one (K := K) (v := w.maximalIdeal) ⟨x, hx_int⟩
      simp [hle]
    rw [NumberField.mulHeight₁_eq, hfin1, mul_one]
    have hfib := Finset.prod_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (K →+* ℂ)))
      (t := (Finset.univ : Finset (NumberField.InfinitePlace K)))
      (g := NumberField.InfinitePlace.mk)
      (fun _ _ => Finset.mem_univ _)
      (fun σ => max ‖σ x‖ 1)
    rw [← hfib]
    refine Finset.prod_congr rfl fun w _ => ?_
    have hconst : ∀ σ ∈ Finset.univ.filter (fun σ => NumberField.InfinitePlace.mk σ = w),
        max ‖σ x‖ 1 = max (w x) 1 := by
      intro σ hσ
      rw [← (Finset.mem_filter.mp hσ).2, NumberField.InfinitePlace.apply]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const,
      NumberField.InfinitePlace.card_filter_mk_eq]
  constructor
  · have h_minkowski5 : ∀ (v : Fin 5 → Fin 5 → ℝ),
        (Matrix.of v).det ≠ 0 →
        (∀ n : Fin 5 → ℤ, n ≠ 0 →
          let w : Fin 5 → ℝ := fun j => ∑ k : Fin 5, (n k : ℝ) * v k j
          (1 : ℝ) ≤ (w 0) ^ 2 + (w 1) ^ 2 + (1 / 2 : ℝ) * (w 2) ^ 2 +
            (1 / 2 : ℝ) * (w 3) ^ 2 + (1 / 2 : ℝ) * (w 4) ^ 2 +
            (1 / 2 : ℝ) * (w 0 + w 1 + w 2 + w 3 + w 4) ^ 2) →
        (19 : ℝ) / 100 ≤ |(Matrix.of v).det| := by
      intro v hdet hmin
      let dT : Fin 5 → ℝ :=
        ![1 / Real.sqrt 2, Real.sqrt (5 / 8), 1 / (2 * Real.sqrt 2), 1 / 2, 1 / 2]
      let A : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j =>
        match i.val, j.val with
        | 0, 0 => 1 | 0, 1 => -1
        | 1, 0 => 1 | 1, 1 => 1
        | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 2 | 2, 3 => 2
        | 3, 2 => 1 | 3, 3 => -1
        | 4, 0 => 1 | 4, 1 => 1 | 4, 2 => 1 | 4, 3 => 1 | 4, 4 => 2
        | _, _ => 0
      let L : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j =>
        match i.val, j.val with
        | 0, 0 => 1
        | 1, 0 => 1 | 1, 1 => 1
        | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 1
        | 3, 2 => 1 / 2 | 3, 3 => 1
        | 4, 0 => 1 | 4, 1 => 1 | 4, 2 => 1 / 2 | 4, 4 => 1
        | _, _ => 0
      let U : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j =>
        match i.val, j.val with
        | 0, 0 => 1 | 0, 1 => -1
        | 1, 1 => 2
        | 2, 2 => 2 | 2, 3 => 2
        | 3, 3 => -2
        | 4, 4 => 2
        | _, _ => 0
      have hALU : A = L * U := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          (simp only [Matrix.mul_apply, Fin.sum_univ_five, A, L, U, Matrix.of_apply]; norm_num)
      have hL_tri : L.BlockTriangular OrderDual.toDual := by
        intro i j hij
        change i < j at hij
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
      have hU_tri : U.BlockTriangular id := by
        intro i j hij
        change j < i at hij
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
      have hL_det : L.det = 1 := by
        rw [Matrix.det_of_isLowerTriangular L hL_tri, Fin.prod_univ_five]
        simp only [L, Matrix.of_apply]; norm_num
      have hU_det : U.det = -16 := by
        rw [Matrix.det_of_isUpperTriangular hU_tri, Fin.prod_univ_five]
        simp only [U, Matrix.of_apply]; norm_num
      have hA_det : A.det = -16 := by
        rw [hALU, Matrix.det_mul, hL_det, hU_det, one_mul]
      let T : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal dT * A
      have hT_det : T.det = -Real.sqrt (5 / 8) := by
        rw [show T = Matrix.diagonal dT * A from rfl, Matrix.det_mul, Matrix.det_diagonal,
          hA_det, Fin.prod_univ_five]
        have hd0 : dT 0 = 1 / Real.sqrt 2 := rfl
        have hd1 : dT 1 = Real.sqrt (5 / 8) := rfl
        have hd2 : dT 2 = 1 / (2 * Real.sqrt 2) := rfl
        have hd3 : dT 3 = 1 / 2 := rfl
        have hd4 : dT 4 = 1 / 2 := rfl
        rw [hd0, hd1, hd2, hd3, hd4]
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hne2]
        nlinarith only [hsq2]
      have hT_abs : |T.det| = Real.sqrt (5 / 8) := by
        rw [hT_det, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hT_quad : ∀ w : Fin 5 → ℝ,
          ∑ i : Fin 5, (T.mulVec w i) ^ 2 =
            (w 0) ^ 2 + (w 1) ^ 2 + (1 / 2 : ℝ) * (w 2) ^ 2 +
            (1 / 2 : ℝ) * (w 3) ^ 2 + (1 / 2 : ℝ) * (w 4) ^ 2 +
            (1 / 2 : ℝ) * (w 0 + w 1 + w 2 + w 3 + w 4) ^ 2 := by
        intro w
        rw [Fin.sum_univ_five]
        have hrow : ∀ i : Fin 5, T.mulVec w i = dT i * (A.mulVec w i) := fun i => by
          simp only [T, Matrix.diagonal_mul, Matrix.mulVec, dotProduct]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        have hA0 : A.mulVec w 0 = w 0 - w 1 := by
          simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_five]; ring
        have hA1 : A.mulVec w 1 = w 0 + w 1 := by
          simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
        have hA2 : A.mulVec w 2 = w 0 + w 1 + 2 * w 2 + 2 * w 3 := by
          simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
        have hA3 : A.mulVec w 3 = w 2 - w 3 := by
          simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_five]; ring
        have hA4 : A.mulVec w 4 = w 0 + w 1 + w 2 + w 3 + 2 * w 4 := by
          simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
        rw [hrow 0, hrow 1, hrow 2, hrow 3, hrow 4, hA0, hA1, hA2, hA3, hA4]
        have hd0 : dT 0 = 1 / Real.sqrt 2 := rfl
        have hd1 : dT 1 = Real.sqrt (5 / 8) := rfl
        have hd2 : dT 2 = 1 / (2 * Real.sqrt 2) := rfl
        have hd3 : dT 3 = 1 / 2 := rfl
        have hd4 : dT 4 = 1 / 2 := rfl
        rw [hd0, hd1, hd2, hd3, hd4]
        have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hs58 : Real.sqrt (5 / 8) ^ 2 = 5 / 8 := Real.sq_sqrt (by norm_num)
        rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, div_pow, div_pow, mul_pow, hs2, hs58]
        ring
      let B : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of v * T.transpose
      have hB_det : B.det = (Matrix.of v).det * T.det := by
        simp only [B, Matrix.det_mul, Matrix.det_transpose]
      have hB_abs : |B.det| = |(Matrix.of v).det| * Real.sqrt (5 / 8) := by
        rw [hB_det, abs_mul, hT_abs]
      have hB_det_ne : B.det ≠ 0 := by
        rw [hB_det]
        exact mul_ne_zero hdet
          (by rw [hT_det]; exact neg_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
      have hB_li : LinearIndependent ℝ (fun k : Fin 5 => B k) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hBT_ne : B.transpose.det ≠ 0 := by rw [Matrix.det_transpose]; exact hB_det_ne
        have hmul : B.transpose.mulVec c = 0 := by
          ext j
          have hj := congrFun hc j
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
          simpa [mul_comm] using hj
        have hc0 : c = 0 := by
          by_contra hne
          exact hBT_ne (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hne, hmul⟩)
        intro k; rw [hc0]; rfl
      let b_pi : Module.Basis (Fin 5) ℝ (Fin 5 → ℝ) :=
        basisOfLinearIndependentOfCardEqFinrank hB_li (by simp)
      have hb_pi_eq : (Matrix.of ⇑b_pi) = B := by ext k j; simp [b_pi]
      let e_Lp : (Fin 5 → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 5) :=
        (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm
      let b_E : Module.Basis (Fin 5) ℝ (EuclideanSpace ℝ (Fin 5)) := b_pi.map e_Lp
      let L_E : AddSubgroup (EuclideanSpace ℝ (Fin 5)) :=
        (Submodule.span ℤ (Set.range ⇑b_E)).toAddSubgroup
      have hL_count : Countable ↥L_E := by
        let g : (Fin 5 → ℤ) → ↥L_E := fun n =>
          ⟨∑ k : Fin 5, n k • b_E k, by
            change (∑ k : Fin 5, n k • b_E k) ∈ Submodule.span ℤ (Set.range ⇑b_E)
            exact Submodule.sum_mem _ fun k _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)⟩
        have hg : Function.Surjective g := by
          rintro ⟨x, hx⟩
          change x ∈ Submodule.span ℤ (Set.range ⇑b_E) at hx
          rw [Submodule.mem_span_range_iff_exists_fun] at hx
          rcases hx with ⟨n, rfl⟩
          exact ⟨n, Subtype.ext rfl⟩
        exact hg.countable
      have hfund := ZSpan.isAddFundamentalDomain' b_E MeasureTheory.volume
      have hvol_fund : MeasureTheory.volume (ZSpan.fundamentalDomain b_E) =
          ENNReal.ofReal (|(Matrix.of v).det| * Real.sqrt (5 / 8)) := by
        have hpre : (WithLp.toLp 2) ⁻¹' (ZSpan.fundamentalDomain b_E) =
          ZSpan.fundamentalDomain b_pi := by
          ext x
          simp only [Set.mem_preimage, ZSpan.mem_fundamentalDomain, b_E, Module.Basis.map_repr]
          rfl
        rw [← (PiLp.volume_preserving_toLp (Fin 5)).measure_preimage
          (ZSpan.fundamentalDomain_measurableSet b_E).nullMeasurableSet,
          hpre, ZSpan.volume_fundamentalDomain b_pi, hb_pi_eq, hB_abs]
      let s : Set (EuclideanSpace ℝ (Fin 5)) := Metric.ball 0 1
      have hvol_ball : MeasureTheory.volume s = ENNReal.ofReal ((8 / 15 : ℝ) * Real.pi ^ 2) := by
        rw [show s = Metric.ball 0 1 from rfl, EuclideanSpace.volume_ball]
        rw [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
        congr 1
        have hG : Real.Gamma ((5 : ℝ) / 2 + 1) = (15 / 8 : ℝ) * Real.sqrt Real.pi := by
          rw [Real.Gamma_add_one (by norm_num),
            show (5 : ℝ) / 2 = (3 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
            show (3 : ℝ) / 2 = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
            Real.Gamma_one_half_eq]
          ring
        rw [Nat.cast_ofNat, hG]
        have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
        have hnepi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        have hpow5 : Real.sqrt Real.pi ^ 5 = Real.pi ^ 2 * Real.sqrt Real.pi := by
          calc Real.sqrt Real.pi ^ 5 = (Real.sqrt Real.pi ^ 2) ^ 2 * Real.sqrt Real.pi := by ring
            _ = Real.pi ^ 2 * Real.sqrt Real.pi := by rw [hsqpi]
        rw [hpow5]
        field_simp [hnepi]
      have hno_pt : ¬ ∃ x : ↥L_E, x ≠ 0 ∧ (x : EuclideanSpace ℝ (Fin 5)) ∈ s := by
        rintro ⟨⟨x, hx_mem⟩, hx_ne, hx_ball⟩
        change x ∈ Submodule.span ℤ (Set.range ⇑b_E) at hx_mem
        rw [Submodule.mem_span_range_iff_exists_fun] at hx_mem
        rcases hx_mem with ⟨n, rfl⟩
        have hn_ne : n ≠ 0 := by
          intro h0; apply hx_ne; apply Subtype.ext; simp [h0]
        let w : Fin 5 → ℝ := fun j => ∑ k : Fin 5, (n k : ℝ) * v k j
        have hofLp : (∑ k : Fin 5, n k • b_E k).ofLp = T.mulVec w := by
          ext i
          have hsmul : (∑ k : Fin 5, n k • b_E k).ofLp i = ∑ k : Fin 5, (n k : ℝ) * B k i := by
            change (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)) (∑ k : Fin 5, n k • b_E k) i = _
            rw [map_sum, Finset.sum_apply]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [map_zsmul, Pi.smul_apply, ← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul]
            have hk : (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)) (b_E k) i = B k i := by
              simp [b_E, e_Lp, b_pi]
            rw [hk]
          rw [hsmul]
          simp only [Matrix.mulVec, dotProduct, w, B, Matrix.mul_apply, Matrix.of_apply,
            Matrix.transpose_apply]
          calc ∑ k : Fin 5, (n k : ℝ) * ∑ j : Fin 5, v k j * T i j
              = ∑ k : Fin 5, ∑ j : Fin 5, T i j * ((n k : ℝ) * v k j) := by
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => by ring
            _ = ∑ j : Fin 5, ∑ k : Fin 5, T i j * ((n k : ℝ) * v k j) := Finset.sum_comm
            _ = ∑ j : Fin 5, T i j * ∑ k : Fin 5, (n k : ℝ) * v k j := by
                  refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
        have hnorm_ge : (1 : ℝ) ≤ ‖∑ k : Fin 5, n k • b_E k‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, hofLp]
          have hsq : ∑ i : Fin 5, ‖T.mulVec w i‖ ^ 2 = ∑ i : Fin 5, (T.mulVec w i) ^ 2 :=
            Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
          rw [hsq, hT_quad w]
          exact hmin n hn_ne
        have hnorm_lt : ‖∑ k : Fin 5, n k • b_E k‖ < 1 := by
          simpa [s, mem_ball_zero_iff] using hx_ball
        have hnn_x : 0 ≤ ‖∑ k : Fin 5, n k • b_E k‖ := norm_nonneg _
        nlinarith only [hnorm_ge, hnorm_lt, hnn_x]
      have hle_enn : MeasureTheory.volume s ≤
          MeasureTheory.volume (ZSpan.fundamentalDomain b_E) *
            2 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) := by
        by_contra hlt
        push Not at hlt
        exact hno_pt (MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
          hfund (fun x hx => by simpa [s, mem_ball_zero_iff] using hx) (convex_ball 0 1) hlt)
      rw [hvol_ball, hvol_fund, finrank_euclideanSpace_fin] at hle_enn
      have h2pow : ((2 : ENNReal) ^ 5) = ENNReal.ofReal 32 := by
        rw [show (2 : ENNReal) ^ 5 = (32 : ENNReal) by norm_num, ENNReal.ofReal_ofNat]
      rw [h2pow, ← ENNReal.ofReal_mul (by positivity)] at hle_enn
      have hle_real : (8 / 15 : ℝ) * Real.pi ^ 2 ≤
          |(Matrix.of v).det| * Real.sqrt (5 / 8) * 32 :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
      have hsq58 : Real.sqrt (5 / 8) ≤ 4 / 5 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
      have hpi_sq : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith only [hpi, hpi_pos]
      have hdet_nn : 0 ≤ |(Matrix.of v).det| := abs_nonneg _
      have h1 : |(Matrix.of v).det| * Real.sqrt (5 / 8) * 32 ≤
          |(Matrix.of v).det| * (4 / 5) * 32 := by
        nlinarith only [hsq58, hdet_nn]
      linarith only [hle_real, hpi_sq, h1]
    classical
    have hR_card : Fintype.card {w : NumberField.InfinitePlace F // w.IsReal} = 2 := by
      convert hr1F
    have hC_card : Fintype.card {w : NumberField.InfinitePlace F // w.IsComplex} = 4 := by
      convert hr2F
    let eR : Fin 2 ≃ {w : NumberField.InfinitePlace F // w.IsReal} :=
      (Fintype.equivFinOfCardEq hR_card).symm
    let eC : Fin 4 ≃ {w : NumberField.InfinitePlace F // w.IsComplex} :=
      (Fintype.equivFinOfCardEq hC_card).symm
    let v₀ : NumberField.InfinitePlace F := (eR 0).1
    let v₁ : NumberField.InfinitePlace F := (eR 1).1
    let w₀ : NumberField.InfinitePlace F := (eC 0).1
    let w₁ : NumberField.InfinitePlace F := (eC 1).1
    let w₂ : NumberField.InfinitePlace F := (eC 2).1
    let w₃ : NumberField.InfinitePlace F := (eC 3).1
    have hreal_ne_cplx : ∀ (a : Fin 2) (b : Fin 4), (eR a).1 ≠ (eC b).1 := by
      intro a b hab
      have h1 : (eR a).1.IsReal := (eR a).2
      have h2 : ¬(eC b).1.IsReal := NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr (eC b).2
      rw [hab] at h1
      exact h2 h1
    have hconj_ne : ∀ b : Fin 4,
        NumberField.ComplexEmbedding.conjugate (eC b).1.embedding ≠ (eC b).1.embedding := by
      intro b hEq
      have h1 : ¬NumberField.ComplexEmbedding.IsReal (eC b).1.embedding :=
        NumberField.InfinitePlace.isComplex_iff.mp (eC b).2
      exact h1 (NumberField.ComplexEmbedding.isReal_iff.mpr hEq)
    let φ : Fin 10 → (F →+* ℂ) := fun i =>
      if h : i.val < 2 then (eR ⟨i.val, h⟩).1.embedding
      else if i.val % 2 = 0 then (eC ⟨(i.val - 2) / 2, by omega⟩).1.embedding
      else NumberField.ComplexEmbedding.conjugate (eC ⟨(i.val - 2) / 2, by omega⟩).1.embedding
    have hmk_φ_lt : ∀ (i : Fin 10) (hi : i.val < 2),
        NumberField.InfinitePlace.mk (φ i) = (eR ⟨i.val, hi⟩).1 := by
      intro i hi
      simp only [φ, dif_pos hi, NumberField.InfinitePlace.mk_embedding]
    have hmk_φ_ge : ∀ (i : Fin 10) (hi : ¬i.val < 2),
        NumberField.InfinitePlace.mk (φ i) = (eC ⟨(i.val - 2) / 2, by omega⟩).1 := by
      intro i hi
      simp only [φ, dif_neg hi]
      split_ifs
      · exact NumberField.InfinitePlace.mk_embedding _
      · rw [NumberField.InfinitePlace.mk_conjugate_eq, NumberField.InfinitePlace.mk_embedding]
    have hφ_inj : Function.Injective φ := by
      intro i j hij
      have hmk := congrArg NumberField.InfinitePlace.mk hij
      by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
      · rw [hmk_φ_lt i hi, hmk_φ_lt j hj] at hmk
        have hEq := eR.injective (Subtype.ext hmk)
        have hval : i.val = j.val := congrArg (fun x : Fin 2 => x.val) hEq
        exact Fin.ext hval
      · rw [hmk_φ_lt i hi, hmk_φ_ge j hj] at hmk
        exact absurd hmk (hreal_ne_cplx _ _)
      · rw [hmk_φ_ge i hi, hmk_φ_lt j hj] at hmk
        exact absurd hmk.symm (hreal_ne_cplx _ _)
      · rw [hmk_φ_ge i hi, hmk_φ_ge j hj] at hmk
        have hEq := eC.injective (Subtype.ext hmk)
        have hdiv : (i.val - 2) / 2 = (j.val - 2) / 2 := congrArg Fin.val hEq
        by_cases hmod : i.val % 2 = j.val % 2
        · exact Fin.ext (by omega)
        · simp only [φ, dif_neg hi, dif_neg hj] at hij
          have hidx : (⟨(i.val - 2) / 2, by omega⟩ : Fin 4) = ⟨(j.val - 2) / 2, by omega⟩ :=
            Fin.ext hdiv
          rw [hidx] at hij
          by_cases him : i.val % 2 = 0
          · have hjm : j.val % 2 ≠ 0 := by omega
            rw [if_pos him, if_neg hjm] at hij
            exact absurd hij.symm (hconj_ne _)
          · have hjm : j.val % 2 = 0 := by omega
            rw [if_neg him, if_pos hjm] at hij
            exact absurd hij (hconj_ne _)
    have hcard_emb : Fintype.card (F →+* ℂ) = 10 := by
      rw [NumberField.Embeddings.card F ℂ, hdegF]
    have hφ_bij : Function.Bijective φ :=
      (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by rw [Fintype.card_fin, hcard_emb]⟩
    let eRing : Fin 10 ≃ (F →+* ℂ) := Equiv.ofBijective φ hφ_bij
    let eRat : (F →+* ℂ) ≃ (F →ₐ[ℚ] ℂ) :=
      { toFun := RingHom.toRatAlgHom
        invFun := AlgHom.toRingHom
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let e : Fin 10 ≃ (F →ₐ[ℚ] ℂ) := eRing.trans eRat
    have hnorm_e : ∀ (i : Fin 10) (x : F),
        ‖e i x‖ = if h : i.val < 2 then (eR ⟨i.val, h⟩).1 x
                  else (eC ⟨(i.val - 2) / 2, by omega⟩).1 x := by
      intro i x
      change ‖φ i x‖ = _
      by_cases hi : i.val < 2
      · simp only [φ, dif_pos hi, NumberField.InfinitePlace.norm_embedding_eq]
      · simp only [φ, dif_neg hi]
        split_ifs
        · exact NumberField.InfinitePlace.norm_embedding_eq _ _
        · rw [NumberField.ComplexEmbedding.conjugate_coe_eq, Complex.norm_conj,
            NumberField.InfinitePlace.norm_embedding_eq]
    have hQ_ge : ∀ u : (NumberField.RingOfIntegers F)ˣ, u ∉ NumberField.Units.torsion F →
        let x : F := ((u : NumberField.RingOfIntegers F) : F)
        let w : Fin 5 → ℝ := ![Real.log (v₀ x), Real.log (v₁ x),
          2 * Real.log (w₀ x), 2 * Real.log (w₁ x), 2 * Real.log (w₂ x)]
        (1 : ℝ) ≤ (w 0) ^ 2 + (w 1) ^ 2 + (1 / 2 : ℝ) * (w 2) ^ 2 +
          (1 / 2 : ℝ) * (w 3) ^ 2 + (1 / 2 : ℝ) * (w 4) ^ 2 +
          (1 / 2 : ℝ) * (w 0 + w 1 + w 2 + w 3 + w 4) ^ 2 := by
      intro u hu_nt
      let x : F := ((u : NumberField.RingOfIntegers F) : F)
      have hx_ne : x ≠ 0 := fun h0 => u.ne_zero (Subtype.ext h0)
      have hx_int : IsIntegral ℤ x := NumberField.RingOfIntegers.isIntegral_coe _
      have hgen : IntermediateField.adjoin ℚ ({x} : Set F) = ⊤ := by
        rcases hminF (IntermediateField.adjoin ℚ ({x} : Set F)) with hbot | htop
        · exfalso
          have hx_bot : x ∈ (⊥ : IntermediateField ℚ F) := by
            rw [← hbot]
            exact IntermediateField.subset_adjoin ℚ ({x} : Set F) (Set.mem_singleton x)
          rcases IntermediateField.mem_bot.mp hx_bot with ⟨q, hq⟩
          have hq_int : IsIntegral ℤ q := by
            rw [← isIntegral_algebraMap_iff (algebraMap ℚ F).injective, hq]
            exact hx_int
          rcases IsIntegrallyClosed.isIntegral_iff.mp hq_int with ⟨m, hm⟩
          have hxm : x = algebraMap ℚ F (m : ℚ) := by rw [← hq, ← hm]; rfl
          have hnu := NumberField.Units.norm F u
          change |Algebra.norm ℚ x| = 1 at hnu
          rw [hxm, Algebra.norm_algebraMap, hdegF] at hnu
          have habs_m : |m| ^ 10 = 1 := by
            have h1 : (|(m : ℚ)|) ^ 10 = 1 := by rw [← abs_pow]; exact hnu
            exact_mod_cast h1
          have hm_cases : m = 1 ∨ m = -1 := by
            have hge1 : |m| = 1 := by
              by_contra hne1
              have h0or2 : |m| = 0 ∨ 2 ≤ |m| := by
                have := abs_nonneg m; omega
              rcases h0or2 with h0 | h2
              · rw [h0] at habs_m; norm_num at habs_m
              · have hpow : (2 : ℤ) ^ 10 ≤ |m| ^ 10 :=
                  pow_le_pow_left₀ (by norm_num) h2 10
                omega
            rcases eq_or_eq_neg_of_abs_eq hge1 with h | h <;> simp [h]
          have hx2 : x ^ 2 = 1 := by
            rcases hm_cases with rfl | rfl
            · rw [hxm]; norm_num
            · rw [hxm]; norm_num
          apply hu_nt
          rw [NumberField.Units.mem_torsion]
          intro p
          have hp2 : (p x) ^ 2 = 1 := by rw [← map_pow, hx2, map_one]
          have hnn : 0 ≤ p x := apply_nonneg p x
          nlinarith only [hp2, hnn]
        · exact htop
      have hdiscr_le : (29 ^ 6 * 1009 ^ 3 : ℚ) ≤
          |Algebra.discr ℚ (fun j : Fin 10 => x ^ (j : ℕ))| := by
        have h := h_power_discr F 10 hdegF x hx_int hgen
        have hF : |(NumberField.discr F : ℚ)| = 29 ^ 6 * 1009 ^ 3 := by exact_mod_cast hdiscrF
        rw [hF] at h
        exact h
      let V := Algebra.embeddingsMatrixReindex ℚ ℂ (fun j : Fin 10 => x ^ (j : ℕ)) e
      have hV_discr : (29 ^ 6 * 1009 ^ 3 : ℝ) ≤ ‖V.det‖ ^ 2 := by
        have h1 := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ
          (fun j : Fin 10 => x ^ (j : ℕ)) e
        have h2 := congrArg norm h1
        simp only [eq_ratCast, Complex.norm_ratCast, norm_pow] at h2
        have h3 : (29 ^ 6 * 1009 ^ 3 : ℝ) ≤
            |(Algebra.discr ℚ (fun j : Fin 10 => x ^ (j : ℕ)) : ℝ)| := by
          exact_mod_cast hdiscr_le
        rw [← h2]
        exact h3
      let ξ : Fin 10 → ℝ := fun i => Real.log ‖e i x‖
      have hnorm_pos : ∀ i : Fin 10, 0 < ‖e i x‖ :=
        fun i => norm_pos_iff.mpr ((map_ne_zero (e i)).mpr hx_ne)
      have hexp_ξ : ∀ i : Fin 10, Real.exp (ξ i) = ‖e i x‖ :=
        fun i => Real.exp_log (hnorm_pos i)
      have hprod_e : ∏ i : Fin 10, ‖e i x‖ = 1 := by
        have h1 : ∏ i : Fin 10, ‖e i x‖ = ∏ σ : F →+* ℂ, ‖σ x‖ :=
          Equiv.prod_comp eRing (fun σ => ‖σ x‖)
        rw [h1]
        exact h_unit_emb_prod F u
      have hsum_ξ : ∑ i : Fin 10, ξ i = 0 := by
        rw [← Real.log_prod (fun i _ => (hnorm_pos i).ne'), hprod_e, Real.log_one]
      let W : Matrix (Fin 10) (Fin 10) ℂ :=
        Matrix.diagonal (fun i : Fin 10 => (Real.exp (-(9 / 2 : ℝ) * ξ i) : ℂ)) * V.transpose
      have hW_det : ‖W.det‖ = ‖V.det‖ := by
        simp only [W, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose,
          norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs]
        have hprod_exp : (∏ i : Fin 10, |Real.exp (-(9 / 2 : ℝ) * ξ i)|) = 1 := by
          calc (∏ i : Fin 10, |Real.exp (-(9 / 2 : ℝ) * ξ i)|)
              = ∏ i : Fin 10, Real.exp (-(9 / 2 : ℝ) * ξ i) :=
                  Finset.prod_congr rfl fun i _ => abs_of_pos (Real.exp_pos _)
            _ = Real.exp (∑ i : Fin 10, -(9 / 2 : ℝ) * ξ i) := (Real.exp_sum _ _).symm
            _ = Real.exp (-(9 / 2 : ℝ) * ∑ i : Fin 10, ξ i) := by rw [← Finset.mul_sum]
            _ = 1 := by rw [hsum_ξ, mul_zero, Real.exp_zero]
        rw [hprod_exp, one_mul]
      have hW_entry : ∀ i j : Fin 10, ‖W i j‖ ^ 2 = Real.exp ((2 * (j : ℝ) - 9) * ξ i) := by
        intro i j
        have hWij : W i j = (Real.exp (-(9 / 2 : ℝ) * ξ i) : ℂ) * (e i x) ^ (j : ℕ) := by
          simp only [W, Matrix.diagonal_mul, Matrix.transpose_apply, V,
            Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix_apply,
            Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
            Equiv.symm_symm, map_pow]
        rw [hWij, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          norm_pow, ← hexp_ξ i, ← Real.exp_nat_mul, mul_pow, ← Real.exp_nat_mul,
          ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring
      have h_bound : (29 ^ 6 * 1009 ^ 3 : ℝ) ≤
          (10 : ℝ) ^ 10 * Real.exp ((33 / 2 : ℝ) * ∑ i : Fin 10, (ξ i) ^ 2) := by
        calc (29 ^ 6 * 1009 ^ 3 : ℝ)
            ≤ ‖V.det‖ ^ 2 := hV_discr
          _ = ‖W.det‖ ^ 2 := by rw [hW_det]
          _ ≤ ∏ i : Fin 10, ∑ j : Fin 10, ‖W i j‖ ^ 2 := h_hadamard 10 W
          _ = ∏ i : Fin 10, ∑ j : Fin 10, Real.exp ((2 * (j : ℝ) - 9) * ξ i) := by
                refine Finset.prod_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hW_entry i j
          _ ≤ ∏ i : Fin 10, (10 * Real.exp ((33 / 2 : ℝ) * (ξ i) ^ 2)) :=
                Finset.prod_le_prod
                  (fun i _ => Finset.sum_nonneg fun j _ => (Real.exp_pos _).le)
                  (fun i _ => h_subgauss (ξ i))
          _ = (10 : ℝ) ^ 10 * Real.exp ((33 / 2 : ℝ) * ∑ i : Fin 10, (ξ i) ^ 2) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                  ← Real.exp_sum, ← Finset.mul_sum]
      have hsum_sq_ge : (1 : ℝ) ≤ ∑ i : Fin 10, (ξ i) ^ 2 := by
        by_contra hlt
        push Not at hlt
        have hsq_le : (29 ^ 6 * 1009 ^ 3 : ℝ) ^ 2 ≤
            (10 : ℝ) ^ 20 * Real.exp (33 * ∑ i : Fin 10, (ξ i) ^ 2) := by
          calc (29 ^ 6 * 1009 ^ 3 : ℝ) ^ 2
              ≤ ((10 : ℝ) ^ 10 * Real.exp ((33 / 2 : ℝ) * ∑ i : Fin 10, (ξ i) ^ 2)) ^ 2 :=
                  pow_le_pow_left₀ (by norm_num) h_bound 2
            _ = (10 : ℝ) ^ 20 * Real.exp (33 * ∑ i : Fin 10, (ξ i) ^ 2) := by
                  rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul]
                  congr 2
                  push_cast
                  ring
        have hexp_lt : Real.exp (33 * ∑ i : Fin 10, (ξ i) ^ 2) < (28 / 10 : ℝ) ^ 33 := by
          have h1 : Real.exp (33 * ∑ i : Fin 10, (ξ i) ^ 2) < Real.exp 33 :=
            Real.exp_lt_exp.mpr (by linarith only [hlt])
          have h2 : Real.exp 33 = (Real.exp 1) ^ 33 := by
            rw [← Real.exp_nat_mul]; norm_num
          have h3 : Real.exp 1 < 28 / 10 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          have h4 : (Real.exp 1) ^ 33 < (28 / 10 : ℝ) ^ 33 :=
            pow_lt_pow_left₀ h3 (Real.exp_pos 1).le (by norm_num)
          linarith only [h1, h2, h4]
        have hfinal : (29 ^ 6 * 1009 ^ 3 : ℝ) ^ 2 < (10 : ℝ) ^ 20 * (28 / 10 : ℝ) ^ 33 :=
          lt_of_le_of_lt hsq_le (mul_lt_mul_of_pos_left hexp_lt (by positivity))
        norm_num at hfinal
      have hξ0 : ξ 0 = Real.log (v₀ x) := by simp only [ξ, hnorm_e]; rfl
      have hξ1 : ξ 1 = Real.log (v₁ x) := by simp only [ξ, hnorm_e]; rfl
      have hξ2 : ξ 2 = Real.log (w₀ x) := by simp only [ξ, hnorm_e]; rfl
      have hξ3 : ξ 3 = Real.log (w₀ x) := by simp only [ξ, hnorm_e]; rfl
      have hξ4 : ξ 4 = Real.log (w₁ x) := by simp only [ξ, hnorm_e]; rfl
      have hξ5 : ξ 5 = Real.log (w₁ x) := by simp only [ξ, hnorm_e]; rfl
      have hξ6 : ξ 6 = Real.log (w₂ x) := by simp only [ξ, hnorm_e]; rfl
      have hξ7 : ξ 7 = Real.log (w₂ x) := by simp only [ξ, hnorm_e]; rfl
      have hξ8 : ξ 8 = Real.log (w₃ x) := by simp only [ξ, hnorm_e]; rfl
      have hξ9 : ξ 9 = Real.log (w₃ x) := by simp only [ξ, hnorm_e]; rfl
      have huniv10 : (Finset.univ : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
      have hsum_exp : Real.log (v₀ x) + Real.log (v₁ x) + 2 * Real.log (w₀ x) +
          2 * Real.log (w₁ x) + 2 * Real.log (w₂ x) + 2 * Real.log (w₃ x) = 0 := by
        rw [huniv10] at hsum_ξ
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
          Fin.isValue, Fin.reduceEq, or_self, not_false_eq_true,
          hξ0, hξ1, hξ2, hξ3, hξ4, hξ5, hξ6, hξ7, hξ8, hξ9] at hsum_ξ
        linarith only [hsum_ξ]
      have hsq_exp : ∑ i : Fin 10, (ξ i) ^ 2 =
          (Real.log (v₀ x)) ^ 2 + (Real.log (v₁ x)) ^ 2 +
          2 * (Real.log (w₀ x)) ^ 2 + 2 * (Real.log (w₁ x)) ^ 2 +
          2 * (Real.log (w₂ x)) ^ 2 + 2 * (Real.log (w₃ x)) ^ 2 := by
        rw [huniv10]
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
          Fin.isValue, Fin.reduceEq, or_self, not_false_eq_true,
          hξ0, hξ1, hξ2, hξ3, hξ4, hξ5, hξ6, hξ7, hξ8, hξ9]
        ring
      have hw3_eq : Real.log (w₃ x) =
          -(Real.log (v₀ x) + Real.log (v₁ x) + 2 * Real.log (w₀ x) +
            2 * Real.log (w₁ x) + 2 * Real.log (w₂ x)) / 2 := by
        linarith only [hsum_exp]
      dsimp only
      have hQ_eq : (Real.log (v₀ x)) ^ 2 + (Real.log (v₁ x)) ^ 2 +
          (1 / 2 : ℝ) * (2 * Real.log (w₀ x)) ^ 2 +
          (1 / 2 : ℝ) * (2 * Real.log (w₁ x)) ^ 2 +
          (1 / 2 : ℝ) * (2 * Real.log (w₂ x)) ^ 2 +
          (1 / 2 : ℝ) * (Real.log (v₀ x) + Real.log (v₁ x) + 2 * Real.log (w₀ x) +
            2 * Real.log (w₁ x) + 2 * Real.log (w₂ x)) ^ 2 = ∑ i : Fin 10, (ξ i) ^ 2 := by
        rw [hsq_exp, hw3_eq]; ring
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val] using hQ_eq.symm ▸ hsum_sq_ge
    have hcard_inf : Fintype.card (NumberField.InfinitePlace F) = 6 := by
      rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, hr1F, hr2F]
    have h_rk : NumberField.Units.rank F = 5 := by
      change Fintype.card (NumberField.InfinitePlace F) - 1 = 5
      omega
    let p₅ : Fin 5 → NumberField.InfinitePlace F := fun j =>
      if h : j.val < 2 then (eR ⟨j.val, h⟩).1 else (eC ⟨j.val - 2, by omega⟩).1
    have hp₅_ne : ∀ j : Fin 5, p₅ j ≠ w₃ := by
      intro j
      by_cases hj : j.val < 2
      · simp only [p₅, dif_pos hj]
        exact hreal_ne_cplx ⟨j.val, hj⟩ 3
      · simp only [p₅, dif_neg hj]
        intro hEq
        have hval : j.val - 2 = 3 :=
          congrArg (fun x : Fin 4 => x.val) (eC.injective (Subtype.ext hEq))
        have hjlt := j.isLt
        omega
    have hp₅_inj : Function.Injective p₅ := by
      intro i j hij
      by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
      · simp only [p₅, dif_pos hi, dif_pos hj] at hij
        have hval : i.val = j.val :=
          congrArg (fun x : Fin 2 => x.val) (eR.injective (Subtype.ext hij))
        exact Fin.ext hval
      · simp only [p₅, dif_pos hi, dif_neg hj] at hij
        exact absurd hij (hreal_ne_cplx ⟨i.val, hi⟩ ⟨j.val - 2, by omega⟩)
      · simp only [p₅, dif_neg hi, dif_pos hj] at hij
        exact absurd hij.symm (hreal_ne_cplx ⟨j.val, hj⟩ ⟨i.val - 2, by omega⟩)
      · simp only [p₅, dif_neg hi, dif_neg hj] at hij
        have hval : i.val - 2 = j.val - 2 :=
          congrArg (fun x : Fin 4 => x.val) (eC.injective (Subtype.ext hij))
        exact Fin.ext (by omega)
    let σ_inv : Fin 5 → {p : NumberField.InfinitePlace F // p ≠ w₃} := fun j => ⟨p₅ j, hp₅_ne j⟩
    have hcard_sub : Fintype.card {p : NumberField.InfinitePlace F // p ≠ w₃} = 5 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard_inf]
    have hσ_bij : Function.Bijective σ_inv :=
      (Fintype.bijective_iff_injective_and_card σ_inv).mpr
        ⟨fun i j h => hp₅_inj (congrArg Subtype.val h), by rw [Fintype.card_fin, hcard_sub]⟩
    let σ_p : {p : NumberField.InfinitePlace F // p ≠ w₃} ≃ Fin 5 :=
      (Equiv.ofBijective σ_inv hσ_bij).symm
    let e_w : {p : NumberField.InfinitePlace F // p ≠ w₃} ≃ Fin (NumberField.Units.rank F) :=
      σ_p.trans (finCongr h_rk.symm)
    let f₅ : Fin 5 → (NumberField.RingOfIntegers F)ˣ :=
      fun k => NumberField.Units.fundSystem F (k.cast h_rk.symm)
    let v : Fin 5 → Fin 5 → ℝ :=
      fun k j => ((p₅ j).mult : ℝ) * Real.log (p₅ j ((f₅ k : NumberField.RingOfIntegers F) : F))
    have hreg_eq : NumberField.Units.regulator F = |(Matrix.of v).det| := by
      rw [NumberField.Units.regulator_eq_det F w₃ e_w, ← Matrix.det_reindex_self σ_p]
      have hre : Matrix.reindex σ_p σ_p
          (Matrix.of fun (i w : {p : NumberField.InfinitePlace F // p ≠ w₃}) =>
            ((w.1.mult : ℝ) *
              Real.log (w.1 ((algebraMap (NumberField.RingOfIntegers F) F)
                (NumberField.Units.fundSystem F (e_w i) : NumberField.RingOfIntegers F))))) =
          Matrix.of v := by
        ext k j
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, v, f₅]
        have hσj : (σ_p.symm j).1 = p₅ j := rfl
        have hek : e_w (σ_p.symm k) = k.cast h_rk.symm := by
          simp only [e_w, Equiv.trans_apply, Equiv.apply_symm_apply, finCongr_apply]
        rw [hσj, hek]
      rw [hre]
    have hv_det_ne : (Matrix.of v).det ≠ 0 := by
      intro h0
      have hpos := NumberField.Units.regulator_pos F
      rw [hreg_eq, h0, abs_zero] at hpos
      exact lt_irrefl 0 hpos
    rw [hreg_eq]
    refine h_minkowski5 v hv_det_ne fun n hn => ?_
    let u : (NumberField.RingOfIntegers F)ˣ := ∏ k : Fin 5, (f₅ k) ^ (n k)
    have hu_nt : u ∉ NumberField.Units.torsion F := by
      intro hu_t
      let n_rk : Fin (NumberField.Units.rank F) → ℤ := fun i => n (i.cast h_rk)
      have hu1 : u = ((1 : NumberField.Units.torsion F) : (NumberField.RingOfIntegers F)ˣ) *
          ∏ i : Fin (NumberField.Units.rank F), NumberField.Units.fundSystem F i ^ n_rk i := by
        rw [OneMemClass.coe_one, one_mul]
        exact Equiv.prod_comp (finCongr h_rk.symm)
          (fun i => NumberField.Units.fundSystem F i ^ n_rk i)
      have hu2 : u = ((⟨u, hu_t⟩ : NumberField.Units.torsion F) : (NumberField.RingOfIntegers F)ˣ) *
          ∏ i : Fin (NumberField.Units.rank F),
            NumberField.Units.fundSystem F i ^ (0 : Fin (NumberField.Units.rank F) → ℤ) i := by
        simp
      rcases NumberField.Units.exist_unique_eq_mul_prod F u with ⟨ζe, _, huniq⟩
      have hEq1 := huniq (1, n_rk) hu1
      have hEq2 := huniq (⟨u, hu_t⟩, 0) hu2
      have hnrk0 : n_rk = 0 := congrArg Prod.snd (hEq1.trans hEq2.symm)
      apply hn
      ext k
      have hk := congrFun hnrk0 (k.cast h_rk.symm)
      simpa [n_rk] using hk
    have hu_coe : ((u : NumberField.RingOfIntegers F) : F) =
        ∏ k : Fin 5, ((f₅ k : NumberField.RingOfIntegers F) : F) ^ (n k) := by
      let coeU : (NumberField.RingOfIntegers F)ˣ →* Fˣ :=
        Units.map (algebraMap (NumberField.RingOfIntegers F) F).toMonoidHom
      have hzpow_val : ∀ (a : Fˣ) (z : ℤ), ((a ^ z : Fˣ) : F) = (a : F) ^ z := by
        intro a z
        cases z with
        | ofNat m => simp
        | negSucc m => simp
      have h1 : ((u : NumberField.RingOfIntegers F) : F) = (Units.coeHom F) (coeU u) := rfl
      rw [h1, map_prod, map_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [map_zpow]
      exact hzpow_val (coeU (f₅ k)) (n k)
    have hw_eq : ∀ j : Fin 5,
        ((p₅ j).mult : ℝ) * Real.log (p₅ j ((u : NumberField.RingOfIntegers F) : F)) =
        ∑ k : Fin 5, (n k : ℝ) * v k j := by
      intro j
      rw [hu_coe, map_prod]
      have hne : ∀ k : Fin 5,
          (p₅ j) (((f₅ k : NumberField.RingOfIntegers F) : F) ^ (n k)) ≠ 0 := fun k => by
        rw [map_zpow₀]
        exact zpow_ne_zero _ ((p₅ j).pos_iff.mpr (fun h0 => (f₅ k).ne_zero (Subtype.ext h0))).ne'
      rw [Real.log_prod (fun k _ => hne k), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_zpow₀, Real.log_zpow]
      simp only [v]
      ring
    have hp₅0 : p₅ 0 = v₀ := by simp [p₅, v₀]
    have hp₅1 : p₅ 1 = v₁ := by simp [p₅, v₁]
    have hp₅2 : p₅ 2 = w₀ := by simp [p₅, w₀]
    have hp₅3 : p₅ 3 = w₁ := by simp [p₅, w₁]
    have hp₅4 : p₅ 4 = w₂ := by simp [p₅, w₂]
    have hm0 : (p₅ 0).mult = 1 := by rw [hp₅0]; exact NumberField.InfinitePlace.mult_isReal (eR 0)
    have hm1 : (p₅ 1).mult = 1 := by rw [hp₅1]; exact NumberField.InfinitePlace.mult_isReal (eR 1)
    have hm2 : (p₅ 2).mult = 2 :=
      by rw [hp₅2]; exact NumberField.InfinitePlace.mult_isComplex (eC 0)
    have hm3 : (p₅ 3).mult = 2 :=
      by rw [hp₅3]; exact NumberField.InfinitePlace.mult_isComplex (eC 1)
    have hm4 : (p₅ 4).mult = 2 :=
      by rw [hp₅4]; exact NumberField.InfinitePlace.mult_isComplex (eC 2)
    have hw0 := hw_eq 0; rw [hm0, hp₅0, Nat.cast_one, one_mul] at hw0
    have hw1 := hw_eq 1; rw [hm1, hp₅1, Nat.cast_one, one_mul] at hw1
    have hw2 := hw_eq 2; rw [hm2, hp₅2, Nat.cast_ofNat] at hw2
    have hw3 := hw_eq 3; rw [hm3, hp₅3, Nat.cast_ofNat] at hw3
    have hw4 := hw_eq 4; rw [hm4, hp₅4, Nat.cast_ofNat] at hw4
    have hQ := hQ_ge u hu_nt
    dsimp only at hQ ⊢
    rw [← hw0, ← hw1, ← hw2, ← hw3, ← hw4]
    simpa using hQ
  · intro μ hnorm hnt
    let x : N := ((μ : NumberField.RingOfIntegers N) : N)
    have h_dich : (∃ m : ℤ, 3 ≤ |m| ∧ x ^ 2 - (m : N) * x + 1 = 0) ∨
        IntermediateField.adjoin ℚ ({x} : Set N) = ⊤ := by
      have : FiniteDimensional F N := Module.Finite.of_restrictScalars_finite ℚ F N
      have hdegFN : Module.finrank F N = 2 := by
        have hmul := Module.finrank_mul_finrank ℚ F N
        rw [hdegF, hdegN] at hmul
        omega
      have hpow_ne_one : ∀ k : ℕ, 0 < k → x ^ k ≠ 1 := by
        intro k hk hxk
        apply hnt
        rw [NumberField.Units.mem_torsion]
        intro w
        have h1 : (w x) ^ k = 1 := by rw [← map_pow, hxk, map_one]
        have hnn : 0 ≤ w x := apply_nonneg w x
        rcases lt_trichotomy (w x) 1 with hlt | heq | hgt
        · have : (w x) ^ k < 1 := pow_lt_one₀ hnn hlt hk.ne'
          linarith only [h1, this]
        · exact heq
        · have : 1 < (w x) ^ k := one_lt_pow₀ hgt hk.ne'
          linarith only [h1, this]
      have hx_not_F : x ∉ Set.range (algebraMap F N) := by
        rintro ⟨y, hy⟩
        have hny : y ^ 2 = 1 := by
          have h1 : Algebra.norm F (algebraMap F N y) = y ^ Module.finrank F N :=
            Algebra.norm_algebraMap y
          rw [hy, hnorm, hdegFN] at h1
          exact h1.symm
        have hx2 : x ^ 2 = 1 := by rw [← hy, ← map_pow, hny, map_one]
        exact hpow_ne_one 2 (by norm_num) hx2
      let b_vec : Fin 2 → N := ![1, x]
      have hli : LinearIndependent F b_vec := by
        rw [Fintype.linearIndependent_iff]
        intro a ha
        rw [Fin.sum_univ_two] at ha
        simp only [b_vec, Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def,
          mul_one] at ha
        have ha1 : a 1 = 0 := by
          by_contra h1
          apply hx_not_F
          refine ⟨-(a 1)⁻¹ * a 0, ?_⟩
          have hmap1 : algebraMap F N (a 1) ≠ 0 := (map_ne_zero _).mpr h1
          have hmul : algebraMap F N (a 1) * x = -algebraMap F N (a 0) :=
            eq_neg_of_add_eq_zero_right ha
          calc algebraMap F N (-(a 1)⁻¹ * a 0)
              = (algebraMap F N (a 1))⁻¹ * (-algebraMap F N (a 0)) := by
                  rw [map_mul, map_neg, map_inv₀]; ring
            _ = (algebraMap F N (a 1))⁻¹ * (algebraMap F N (a 1) * x) := by rw [← hmul]
            _ = x := by rw [← mul_assoc, inv_mul_cancel₀ hmap1, one_mul]
        have ha0 : a 0 = 0 := by
          rw [ha1, map_zero, zero_mul, add_zero] at ha
          exact (map_eq_zero_iff (algebraMap F N) (algebraMap F N).injective).mp ha
        intro i; fin_cases i <;> assumption
      let bF : Module.Basis (Fin 2) F N :=
        basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hdegFN])
      have hbF0 : bF 0 = 1 := by simp [bF, b_vec]
      have hbF1 : bF 1 = x := by simp [bF, b_vec]
      let c0 : F := bF.repr (x * x) 0
      let c1 : F := bF.repr (x * x) 1
      have hxx : x * x = algebraMap F N c0 + algebraMap F N c1 * x := by
        have h := (bF.sum_repr (x * x)).symm
        rw [Fin.sum_univ_two, hbF0, hbF1] at h
        simpa [c0, c1, Algebra.smul_def] using h
      have hc0 : c0 = -1 := by
        have hM : Algebra.norm F x = (Algebra.leftMulMatrix bF x).det :=
          Algebra.norm_eq_matrix_det bF x
        rw [Matrix.det_fin_two] at hM
        have h00 : Algebra.leftMulMatrix bF x 0 0 = 0 := by
          rw [Algebra.leftMulMatrix_eq_repr_mul, hbF0, mul_one, ← hbF1, bF.repr_self]; simp
        have h10 : Algebra.leftMulMatrix bF x 1 0 = 1 := by
          rw [Algebra.leftMulMatrix_eq_repr_mul, hbF0, mul_one, ← hbF1, bF.repr_self]; simp
        have h01 : Algebra.leftMulMatrix bF x 0 1 = c0 := by
          rw [Algebra.leftMulMatrix_eq_repr_mul, hbF1]
        rw [h00, h10, h01, zero_mul, mul_one, zero_sub, hnorm] at hM
        exact neg_eq_iff_eq_neg.mp hM.symm
      have hquadF : x ^ 2 - algebraMap F N c1 * x + 1 = 0 := by
        rw [sq, hxx, hc0, map_neg, map_one]; ring
      have hx_ne : x ≠ 0 := fun h0 => μ.ne_zero (Subtype.ext h0)
      have hc1_eq : algebraMap F N c1 = x + x⁻¹ := by
        have h1 : algebraMap F N c1 * x = x ^ 2 + 1 := by linear_combination -hquadF
        calc algebraMap F N c1 = (algebraMap F N c1 * x) * x⁻¹ := by
                rw [mul_assoc, mul_inv_cancel₀ hx_ne, mul_one]
          _ = (x ^ 2 + 1) * x⁻¹ := by rw [h1]
          _ = x + x⁻¹ := by field_simp [hx_ne]
      have hxinv_int : IsIntegral ℤ (x⁻¹) := by
        let μinv : NumberField.RingOfIntegers N := (μ⁻¹ : (NumberField.RingOfIntegers N)ˣ)
        have hmul : x * (μinv : N) = 1 := by
          have h1 : ((μ * μ⁻¹ : (NumberField.RingOfIntegers N)ˣ) : NumberField.RingOfIntegers N)
            = 1 := by
            rw [mul_inv_cancel]; rfl
          have h2 := congrArg (fun z : NumberField.RingOfIntegers N => (z : N)) h1
          simp [x, μinv]
        have hinv_eq : x⁻¹ = (μinv : N) := by
          calc x⁻¹ = x⁻¹ * (x * (μinv : N)) := by rw [hmul, mul_one]
            _ = (μinv : N) := by rw [← mul_assoc, inv_mul_cancel₀ hx_ne, one_mul]
        rw [hinv_eq]
        exact NumberField.RingOfIntegers.isIntegral_coe μinv
      have hc1_int : IsIntegral ℤ c1 := by
        rw [← isIntegral_algebraMap_iff (algebraMap F N).injective, hc1_eq]
        exact (NumberField.RingOfIntegers.isIntegral_coe _).add hxinv_int
      let E : IntermediateField ℚ N := IntermediateField.adjoin ℚ ({x} : Set N)
      let EF : IntermediateField ℚ F := E.comap (IsScalarTower.toAlgHom ℚ F N)
      have hc1_mem : c1 ∈ EF := by
        change algebraMap F N c1 ∈ E
        rw [hc1_eq]
        have hxE : x ∈ E := IntermediateField.subset_adjoin ℚ ({x} : Set N) (Set.mem_singleton x)
        exact E.add_mem hxE (E.inv_mem hxE)
      rcases hminF EF with hbot | htop
      · left
        rw [hbot, IntermediateField.mem_bot] at hc1_mem
        rcases hc1_mem with ⟨q, hq⟩
        have hq_int : IsIntegral ℤ q := by
          rw [← isIntegral_algebraMap_iff (algebraMap ℚ F).injective, hq]
          exact hc1_int
        rcases IsIntegrallyClosed.isIntegral_iff.mp hq_int with ⟨m, hm_eq⟩
        have hmc1 : algebraMap F N c1 = (m : N) := by
          rw [← hq, ← hm_eq, ← IsScalarTower.algebraMap_apply ℚ F N]
          change algebraMap ℚ N (m : ℚ) = (m : N)
          rw [map_intCast]
        have hquad_m : x ^ 2 - (m : N) * x + 1 = 0 := by rw [← hmc1]; exact hquadF
        refine ⟨m, ?_, hquad_m⟩
        by_contra hlt
        push Not at hlt
        have hm_cases : m = -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2 := by
          have := abs_lt.mp hlt; omega
        have hx12 : x ^ 12 = 1 := by
          rcases hm_cases with rfl | rfl | rfl | rfl | rfl
          · have h1 : (x + 1) ^ 2 = 0 := by push_cast at hquad_m; linear_combination hquad_m
            have h3 : x = -1 := eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero h1)
            rw [h3]; norm_num
          · have h1 : x ^ 3 - 1 = 0 := by push_cast at hquad_m; linear_combination (x - 1) * hquad_m
            have h3 : x ^ 3 = 1 := sub_eq_zero.mp h1
            calc x ^ 12 = (x ^ 3) ^ 4 := by ring
              _ = 1 := by rw [h3]; norm_num
          · have h1 : x ^ 2 = -1 := by push_cast at hquad_m; linear_combination hquad_m
            calc x ^ 12 = (x ^ 2) ^ 6 := by ring
              _ = 1 := by rw [h1]; norm_num
          · have h1 : x ^ 3 + 1 = 0 := by push_cast at hquad_m; linear_combination (x + 1) * hquad_m
            have h3 : x ^ 3 = -1 := eq_neg_of_add_eq_zero_left h1
            calc x ^ 12 = (x ^ 3) ^ 4 := by ring
              _ = 1 := by rw [h3]; norm_num
          · have h1 : (x - 1) ^ 2 = 0 := by push_cast at hquad_m; linear_combination hquad_m
            have h3 : x = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero h1)
            rw [h3]; norm_num
        exact hpow_ne_one 12 (by norm_num) hx12
      · right
        let F_in_N : IntermediateField ℚ N := (IsScalarTower.toAlgHom ℚ F N).fieldRange
        have hle : F_in_N ≤ E := by
          rintro z ⟨y, rfl⟩
          have hy : y ∈ EF := by rw [htop]; trivial
          exact hy
        have hlt_sub : F_in_N.toSubmodule < E.toSubmodule := by
          refine lt_of_le_of_ne hle ?_
          intro heq
          have hxE : x ∈ E.toSubmodule :=
            IntermediateField.subset_adjoin ℚ ({x} : Set N) (Set.mem_singleton x)
          rw [← heq] at hxE
          rcases hxE with ⟨y, hy⟩
          exact hx_not_F ⟨y, hy⟩
        have hfin_F : Module.finrank ℚ F_in_N.toSubmodule = 10 := by
          let eF := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom ℚ F N)
          have h1 : Module.finrank ℚ F = Module.finrank ℚ ↥(IsScalarTower.toAlgHom ℚ F N).range :=
            eF.toLinearEquiv.finrank_eq
          change Module.finrank ℚ ↥(Subalgebra.toSubmodule F_in_N.toSubalgebra) = 10
          rw [AlgHom.fieldRange_toSubalgebra]
          change Module.finrank ℚ ↥(IsScalarTower.toAlgHom ℚ F N).range = 10
          rw [← h1, hdegF]
        have hfin_gt : 10 < Module.finrank ℚ E.toSubmodule := by
          rw [← hfin_F]
          exact Submodule.finrank_lt_finrank_of_lt hlt_sub
        have hmulE := Module.finrank_mul_finrank ℚ E N
        rw [hdegN] at hmulE
        have hEN_pos : 0 < Module.finrank E N := Module.finrank_pos
        have hfinE : Module.finrank ℚ E.toSubmodule = 20 := by
          change Module.finrank ℚ E = 20
          have hgt : 10 < Module.finrank ℚ E := hfin_gt
          have hcases : Module.finrank E N = 1 ∨ 2 ≤ Module.finrank E N := by omega
          rcases hcases with h1 | h2
          · rw [h1, mul_one] at hmulE; exact hmulE
          · nlinarith only [hmulE, hgt, h2]
        have htop_sub : E.toSubmodule = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [hfinE, hdegN])
        ext z
        simp only [IntermediateField.mem_top, iff_true]
        have : z ∈ (⊤ : Submodule ℚ N) := trivial
        rw [← htop_sub] at this
        exact this
    rcases h_dich with ⟨m, hm, hquad⟩ | hgen
    · classical
      let M : ℝ := (|m| : ℝ)
      have hM3 : 3 ≤ M := by dsimp only [M]; exact_mod_cast hm
      have hM2_ge : 5 ≤ M ^ 2 - 4 := by nlinarith only [hM3]
      have hsqrt_gt2 : 2 < Real.sqrt (M ^ 2 - 4) := by
        rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by linarith only [hM2_ge])
      let R : ℝ := (M + Real.sqrt (M ^ 2 - 4)) / 2
      have hR_gt : (5 / 2 : ℝ) < R := by simp only [R]; linarith only [hM3, hsqrt_gt2]
      have hR_gt1 : 1 < R := by linarith only [hR_gt]
      have hR_pos : 0 < R := by linarith only [hR_gt]
      have hRinv_eq : R⁻¹ = (M - Real.sqrt (M ^ 2 - 4)) / 2 := by
        have hprod : R * ((M - Real.sqrt (M ^ 2 - 4)) / 2) = 1 := by
          simp only [R]
          have hsq : Real.sqrt (M ^ 2 - 4) ^ 2 = M ^ 2 - 4 :=
            Real.sq_sqrt (by linarith only [hM2_ge])
          nlinarith only [hsq]
        exact (eq_inv_of_mul_eq_one_right hprod).symm
      have hR_sum : R + R⁻¹ = M := by rw [hRinv_eq]; simp only [R]; ring
      have hRinv_lt1 : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR_gt1
      have hRinv_pos : 0 < R⁻¹ := inv_pos.mpr hR_pos
      have hmod_dich : ∀ σ : N →+* ℂ, ‖σ x‖ = R ∨ ‖σ x‖ = R⁻¹ := by
        intro σ
        have hq : (σ x) ^ 2 - (m : ℂ) * σ x + 1 = 0 := by
          have h := congrArg σ hquad
          simpa [x] using h
        have hRRinv : (R : ℂ) * ((R⁻¹ : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, mul_inv_cancel₀ hR_pos.ne', Complex.ofReal_one]
        by_cases hm0 : 0 ≤ m
        · have hmM : (m : ℂ) = ((R + R⁻¹ : ℝ) : ℂ) := by
            rw [hR_sum]
            have : (m : ℝ) = M := by simp only [M]; exact_mod_cast (abs_of_nonneg hm0).symm
            exact_mod_cast this
          have hfac : (σ x - (R : ℂ)) * (σ x - ((R⁻¹ : ℝ) : ℂ)) = 0 := by
            rw [hmM, Complex.ofReal_add] at hq
            linear_combination hq + hRRinv
          rcases mul_eq_zero.mp hfac with h1 | h2
          · left; rw [sub_eq_zero.mp h1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
          · right; rw [sub_eq_zero.mp h2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRinv_pos]
        · push Not at hm0
          have hmM : (m : ℂ) = -((R + R⁻¹ : ℝ) : ℂ) := by
            rw [hR_sum]
            have : (m : ℝ) = -M := by
              simp only [M]
              have : |m| = -m := abs_of_neg hm0
              exact_mod_cast (by omega : m = -|m|)
            exact_mod_cast this
          have hfac : (σ x + (R : ℂ)) * (σ x + ((R⁻¹ : ℝ) : ℂ)) = 0 := by
            rw [hmM, Complex.ofReal_add] at hq
            linear_combination hq + hRRinv
          rcases mul_eq_zero.mp hfac with h1 | h2
          · left
            rw [eq_neg_of_add_eq_zero_left h1, norm_neg, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos hR_pos]
          · right
            rw [eq_neg_of_add_eq_zero_left h2, norm_neg, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos hRinv_pos]
      let S_hi : Finset (N →+* ℂ) := Finset.univ.filter (fun σ => ‖σ x‖ = R)
      let S_lo : Finset (N →+* ℂ) := Finset.univ.filter (fun σ => ‖σ x‖ ≠ R)
      let a : ℕ := S_hi.card
      let b : ℕ := S_lo.card
      have hab : a + b = Module.finrank ℚ N := by
        have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (N →+* ℂ)))
          (p := fun σ => ‖σ x‖ = R)
        rw [Finset.card_univ, NumberField.Embeddings.card N ℂ] at h1
        exact h1
      have hprod_emb : ∏ σ : N →+* ℂ, ‖σ x‖ = R ^ a * (R⁻¹) ^ b := by
        rw [← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (N →+* ℂ)))
          (p := fun σ => ‖σ x‖ = R)]
        have hhi : ∏ σ ∈ S_hi, ‖σ x‖ = R ^ a := by
          rw [Finset.prod_congr rfl (fun σ hσ => (Finset.mem_filter.mp hσ).2), Finset.prod_const]
        have hlo : ∏ σ ∈ S_lo, ‖σ x‖ = (R⁻¹) ^ b := by
          refine (Finset.prod_congr rfl fun σ hσ => ?_).trans (Finset.prod_const _)
          rcases hmod_dich σ with h1 | h2
          · exact absurd h1 (Finset.mem_filter.mp hσ).2
          · exact h2
        exact congrArg₂ (· * ·) hhi hlo
      have ha_eq_b : a = b := by
        have h1 : R ^ a = R ^ b := by
          have h2 : R ^ a * (R⁻¹) ^ b = 1 := by rw [← hprod_emb, h_unit_emb_prod N μ]
          calc R ^ a = (R ^ a * (R⁻¹) ^ b) * R ^ b := by
                  rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hR_pos.ne', one_pow, mul_one]
            _ = 1 * R ^ b := by rw [h2]
            _ = R ^ b := one_mul _
        exact (pow_right_strictMono₀ hR_gt1).injective h1
      have hd_eq : Module.finrank ℚ N = 2 * a := by omega
      have ha_pos : 0 < a := by omega
      have hmulH : Height.mulHeight₁ x = R ^ a := by
        rw [h_int_mulHeight N x (NumberField.RingOfIntegers.isIntegral_coe _)]
        rw [← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (N →+* ℂ)))
          (p := fun σ => ‖σ x‖ = R)]
        have hhi : ∏ σ ∈ S_hi, max ‖σ x‖ 1 = R ^ a := by
          refine (Finset.prod_congr rfl fun σ hσ => ?_).trans (Finset.prod_const _)
          rw [(Finset.mem_filter.mp hσ).2, max_eq_left hR_gt1.le]
        have hlo : ∏ σ ∈ S_lo, max ‖σ x‖ 1 = 1 := by
          refine Finset.prod_eq_one fun σ hσ => ?_
          rcases hmod_dich σ with h1 | h2
          · exact absurd h1 (Finset.mem_filter.mp hσ).2
          · rw [h2, max_eq_right hRinv_lt1.le]
        rw [hhi, hlo, mul_one]
      have hlogR : (3 / 5 : ℝ) ≤ Real.log R := by
        have h1 : Real.log (5 / 2 : ℝ) ≤ Real.log R := Real.log_le_log (by norm_num) hR_gt.le
        have h2 : Real.log (2 / 5 : ℝ) ≤ (2 / 5 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
        have h3 : Real.log (5 / 2 : ℝ) = -Real.log (2 / 5 : ℝ) := by
          rw [← Real.log_inv]; norm_num
        linarith only [h1, h2, h3]
      have habsH : absLogHeight x = (1 / 2 : ℝ) * Real.log R := by
        simp only [absLogHeight, Height.logHeight₁_eq_log_mulHeight₁, hmulH, Real.log_pow, hd_eq,
          Nat.cast_mul, Nat.cast_ofNat]
        have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast ha_pos.ne'
        field_simp [ha_ne]
      rw [habsH]
      linarith only [hlogR]
    · classical
      have hx_int : IsIntegral ℤ x := NumberField.RingOfIntegers.isIntegral_coe _
      have hdiscr_le : ((29 ^ 6 * 1009 ^ 3) ^ 2 : ℚ) ≤
          |Algebra.discr ℚ (fun j : Fin 20 => x ^ (j : ℕ))| := by
        have h1 := h_power_discr N 20 hdegN x hx_int hgen
        have h2 : ((29 ^ 6 * 1009 ^ 3) ^ 2 : ℚ) ≤ |(NumberField.discr N : ℚ)| := by
          exact_mod_cast hdiscrN
        exact h2.trans h1
      have hcardN : Fintype.card (N →+* ℂ) = 20 := by
        rw [NumberField.Embeddings.card N ℂ, hdegN]
      let eRingN : Fin 20 ≃ (N →+* ℂ) := (Fintype.equivFinOfCardEq hcardN).symm
      let eRatN : (N →+* ℂ) ≃ (N →ₐ[ℚ] ℂ) :=
        { toFun := RingHom.toRatAlgHom
          invFun := AlgHom.toRingHom
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let eN : Fin 20 ≃ (N →ₐ[ℚ] ℂ) := eRingN.trans eRatN
      let V := Algebra.embeddingsMatrixReindex ℚ ℂ (fun j : Fin 20 => x ^ (j : ℕ)) eN
      have hV_discr : ((29 ^ 6 * 1009 ^ 3 : ℝ) ^ 2) ≤ ‖V.det‖ ^ 2 := by
        have h1 := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ
          (fun j : Fin 20 => x ^ (j : ℕ)) eN
        have h2 := congrArg norm h1
        simp only [eq_ratCast, Complex.norm_ratCast, norm_pow] at h2
        have h3 : ((29 ^ 6 * 1009 ^ 3 : ℝ) ^ 2) ≤
            |(Algebra.discr ℚ (fun j : Fin 20 => x ^ (j : ℕ)) : ℝ)| := by
          exact_mod_cast hdiscr_le
        rw [← h2]
        exact h3
      let c : Fin 20 → ℂ := fun i => if 1 ≤ ‖eN i x‖ then (eN i x) ^ (-19 : ℤ) else 1
      let W : Matrix (Fin 20) (Fin 20) ℂ := Matrix.diagonal c * V.transpose
      have hW_entry_le : ∀ i j : Fin 20, ‖W i j‖ ≤ 1 := by
        intro i j
        have hWij : W i j = c i * (eN i x) ^ (j : ℕ) := by
          simp only [W, Matrix.diagonal_mul, Matrix.transpose_apply, V,
            Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix_apply,
            Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
            Equiv.symm_symm, map_pow]
        rw [hWij, norm_mul, norm_pow]
        dsimp only [c]
        split_ifs with h1
        · rw [norm_zpow, ← zpow_natCast, ← zpow_add₀ (by linarith only [h1])]
          have hj : (j : ℕ) < 20 := j.isLt
          exact zpow_le_one_of_nonpos₀ h1 (by omega)
        · rw [norm_one, one_mul]
          exact pow_le_one₀ (norm_nonneg _) (le_of_not_ge h1)
      have hW_det_le : ‖W.det‖ ^ 2 ≤ (20 : ℝ) ^ 20 := by
        calc ‖W.det‖ ^ 2
            ≤ ∏ i : Fin 20, ∑ j : Fin 20, ‖W i j‖ ^ 2 := h_hadamard 20 W
          _ ≤ ∏ _i : Fin 20, ∑ _j : Fin 20, (1 : ℝ) := by
                refine Finset.prod_le_prod
                  (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
                  fun i _ => Finset.sum_le_sum fun j _ => ?_
                have hle := hW_entry_le i j
                have hnn := norm_nonneg (W i j)
                nlinarith only [hle, hnn]
          _ = (20 : ℝ) ^ 20 := by simp
      have hc_cancel : ∀ i : Fin 20, ‖c i‖ * (max ‖eN i x‖ 1) ^ 19 = 1 := by
        intro i
        dsimp only [c]
        split_ifs with h1
        · rw [max_eq_left h1, norm_zpow, zpow_neg]
          exact inv_mul_cancel₀ (pow_ne_zero 19 (by linarith only [h1]))
        · rw [max_eq_right (le_of_not_ge h1), norm_one, one_pow, mul_one]
      have hV_eq : ‖V.det‖ = ‖W.det‖ * (∏ i : Fin 20, max ‖eN i x‖ 1) ^ 19 := by
        have hW_det : ‖W.det‖ = (∏ i : Fin 20, ‖c i‖) * ‖V.det‖ := by
          simp only [W, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose, norm_mul,
            norm_prod]
        rw [hW_det, mul_right_comm, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
        have hprod1 : ∏ i : Fin 20, ‖c i‖ * (max ‖eN i x‖ 1) ^ 19 = 1 :=
          Finset.prod_eq_one fun i _ => hc_cancel i
        rw [hprod1, one_mul]
      have hmulH_eq : ∏ i : Fin 20, max ‖eN i x‖ 1 = Height.mulHeight₁ x := by
        rw [h_int_mulHeight N x hx_int]
        exact Equiv.prod_comp eRingN (fun σ => max ‖σ x‖ 1)
      have hmain : ((29 ^ 6 * 1009 ^ 3 : ℝ) ^ 2) ≤ (20 : ℝ) ^ 20 * (Height.mulHeight₁ x) ^ 38 := by
        have hsq : ‖V.det‖ ^ 2 = ‖W.det‖ ^ 2 * (Height.mulHeight₁ x) ^ 38 := by
          rw [hV_eq, hmulH_eq, mul_pow, ← pow_mul]
        calc ((29 ^ 6 * 1009 ^ 3 : ℝ) ^ 2)
            ≤ ‖V.det‖ ^ 2 := hV_discr
          _ = ‖W.det‖ ^ 2 * (Height.mulHeight₁ x) ^ 38 := hsq
          _ ≤ (20 : ℝ) ^ 20 * (Height.mulHeight₁ x) ^ 38 :=
              mul_le_mul_of_nonneg_right hW_det_le
                (pow_nonneg (le_trans zero_le_one (Height.one_le_mulHeight₁ x)) 38)
      by_contra hlt
      push Not at hlt
      have hlog_lt : Height.logHeight₁ x < 1 / 5 := by
        simp only [absLogHeight, hdegN, Nat.cast_ofNat] at hlt
        linarith only [hlt]
      have hmul_pos : 0 < Height.mulHeight₁ x :=
        lt_of_lt_of_le zero_lt_one (Height.one_le_mulHeight₁ x)
      have hpow38 : (Height.mulHeight₁ x) ^ 38 < (3 : ℝ) ^ 8 := by
        have hexp : Height.mulHeight₁ x = Real.exp (Height.logHeight₁ x) := by
          rw [Height.logHeight₁_eq_log_mulHeight₁, Real.exp_log hmul_pos]
        rw [hexp, ← Real.exp_nat_mul]
        have h1 : Real.exp ((38 : ℕ) * Height.logHeight₁ x) < Real.exp 8 := by
          refine Real.exp_lt_exp.mpr ?_
          push_cast
          linarith only [hlog_lt]
        have h2 : Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
        have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h4 : (Real.exp 1) ^ 8 < (3 : ℝ) ^ 8 :=
          pow_lt_pow_left₀ h3 (Real.exp_pos 1).le (by norm_num)
        linarith only [h1, h2, h4]
      have hcontra : ((29 ^ 6 * 1009 ^ 3 : ℝ) ^ 2) < (20 : ℝ) ^ 20 * (3 : ℝ) ^ 8 :=
        lt_of_le_of_lt hmain (mul_lt_mul_of_pos_left hpow38 (by positivity))
      norm_num at hcontra

end SingmastersConjecture
