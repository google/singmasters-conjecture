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
# Lower Bound on the Regulator of `K45`

Proves `529 / 800 ≤ NumberField.Units.regulator K45`.
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 1000000 in
-- Combines Hadamard, unit discriminant, Lagrange, and regulator matrix proofs (>200k heartbeats)
/-- Proves `529 / 800 ≤ NumberField.Units.regulator K45`. -/
theorem quintic_regulator_lower_bound [Fact (Irreducible (polyF45 ℚ))]
    (_h_ok : integralClosure ℤ K45 = ZTheta45)
    (h_discr : NumberField.discr K45 = 848569)
    (h_real : NumberField.InfinitePlace.nrRealPlaces K45 = 1)
    (h_cplx : NumberField.InfinitePlace.nrComplexPlaces K45 = 2) :
    (529 : ℝ) / 800 ≤ NumberField.Units.regulator K45 :=
by
  classical
  have h_finrank := QuinticAux.finrank_K45
  have h_hadamard : ∀ W : Matrix (Fin 5) (Fin 5) ℂ,
      ‖W.det‖ ^ 2 ≤ ∏ i : Fin 5, ∑ j : Fin 5, ‖W i j‖ ^ 2 := fun W => by
    let f : Fin 5 → EuclideanSpace ℂ (Fin 5) := fun i => WithLp.toLp 2 (W i)
    let std := EuclideanSpace.basisFun (Fin 5) ℂ
    have h_dim : Module.finrank ℂ (EuclideanSpace ℂ (Fin 5)) = Fintype.card (Fin 5) := by
      rw [finrank_euclideanSpace_fin, Fintype.card_fin]
    let e := InnerProductSpace.gramSchmidtOrthonormalBasis h_dim f
    have h_det_fac : W.det = std.toBasis.det e.toBasis * e.toBasis.det f := by
      have h_std_det : std.toBasis.det f = W.det := by
        rw [Module.Basis.det_apply, show std.toBasis.toMatrix f = W.transpose from by
          ext j i; simp [std, Module.Basis.toMatrix_apply, f], Matrix.det_transpose]
      rw [← h_std_det, Module.Basis.det_apply, Module.Basis.det_apply, Module.Basis.det_apply,
        ← Module.Basis.toMatrix_mul_toMatrix std.toBasis e.toBasis f, Matrix.det_mul]
    have h_norm_le : ‖W.det‖ ≤ ∏ i : Fin 5, ‖f i‖ := by
      rw [h_det_fac, norm_mul, OrthonormalBasis.coe_toBasis, std.det_to_matrix_orthonormalBasis e,
        one_mul, InnerProductSpace.gramSchmidtOrthonormalBasis_det h_dim f, norm_prod]
      exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ =>
        (norm_inner_le_norm (e i) (f i)).trans_eq (by rw [e.orthonormal.1 i, one_mul])
    calc ‖W.det‖ ^ 2 ≤ (∏ i : Fin 5, ‖f i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h_norm_le 2
      _ = ∏ i : Fin 5, ‖f i‖ ^ 2 := (Finset.prod_pow _ _ _).symm
      _ = ∏ i : Fin 5, ∑ j : Fin 5, ‖W i j‖ ^ 2 :=
        Finset.prod_congr rfl fun i _ => EuclideanSpace.norm_sq_eq (f i)
  have h_unit_discr : ∀ u : (NumberField.RingOfIntegers K45)ˣ, u ≠ 1 → u ≠ -1 →
      (848569 : ℚ) ≤ Algebra.discr ℚ (fun j : Fin 5 =>
        (algebraMap (NumberField.RingOfIntegers K45) K45 u) ^ (j : ℕ)) := by
    intro u hu1 hum1
    set x : K45 := algebraMap (NumberField.RingOfIntegers K45) K45 u
    let b_u : Fin 5 → K45 := fun j => x ^ (j : ℕ)
    have hx_intZ : IsIntegral ℤ x :=
      NumberField.RingOfIntegers.isIntegral_coe (u : NumberField.RingOfIntegers K45)
    have hx_intQ : IsIntegral ℚ x := hx_intZ.tower_top
    have h_min_deg : (minpoly ℚ x).natDegree = 5 := by
      let E := IntermediateField.adjoin ℚ ({x} : Set K45)
      have hmul : Module.finrank ℚ E * Module.finrank E K45 = 5 := by
        rw [Module.finrank_mul_finrank ℚ E K45, h_finrank]
      have hdegE : Module.finrank ℚ E = (minpoly ℚ x).natDegree :=
        IntermediateField.adjoin.finrank hx_intQ
      rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp ⟨Module.finrank E K45, hmul.symm⟩
        with h1 | h5
      · exfalso
        have hmd1 : (minpoly ℚ x).natDegree = 1 := hdegE.symm.trans h1
        have hp_eq : minpoly ℚ x = Polynomial.X + Polynomial.C ((minpoly ℚ x).coeff 0) := by
          have hc1 : (minpoly ℚ x).coeff 1 = 1 := by
            rw [← hmd1, ← Polynomial.leadingCoeff, (minpoly.monic hx_intQ).leadingCoeff]
          conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow (minpoly ℚ x), hmd1]
          rw [Finset.sum_range_succ, Finset.sum_range_one, hc1]; simp [add_comm]
        have haev := minpoly.aeval ℚ x
        rw [hp_eq, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at haev
        set q : ℚ := -(minpoly ℚ x).coeff 0
        have hxq : x = algebraMap ℚ K45 q := by
          simp only [q, map_neg]; exact eq_neg_of_add_eq_zero_left haev
        rcases IsIntegrallyClosed.isIntegral_iff.mp ((isIntegral_algebraMap_iff
          (algebraMap ℚ K45).injective).mp (hxq ▸ hx_intZ)) with ⟨m, hm⟩
        have hxm : x = algebraMap ℚ K45 (m : ℚ) := by rw [hxq, ← hm]; rfl
        have hnorm_u := NumberField.Units.norm K45 u
        rw [show (u : K45) = x from rfl, hxm, Algebra.norm_algebraMap, h_finrank] at hnorm_u
        have hm_abs : |(m : ℤ)| ^ 5 = 1 := by
          exact_mod_cast (by simpa [abs_pow] using hnorm_u : (|(m : ℤ)| ^ 5 : ℚ) = 1)
        have hm_cases : m = 1 ∨ m = -1 := by
          have : |(m : ℤ)| < 2 := by
            by_contra hge; push Not at hge
            have : (2 : ℤ) ^ 5 ≤ |(m : ℤ)| ^ 5 := pow_le_pow_left₀ (by norm_num) hge 5; omega
          have hne0 : |(m : ℤ)| ≠ 0 := fun h => by rw [h, zero_pow (by norm_num)] at hm_abs; omega
          exact (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp (by have := abs_nonneg m; omega)
        have hinj : Function.Injective (algebraMap (NumberField.RingOfIntegers K45) K45) :=
          Subtype.val_injective
        rcases hm_cases with rfl | rfl
        · exact hu1 (Units.ext (hinj (by change x = algebraMap _ K45 1; rw [hxm]; simp)))
        · exact hum1 (Units.ext (hinj (by change x = algebraMap _ K45 (-1); rw [hxm]; simp)))
      · exact hdegE.symm.trans h5
    have hli : LinearIndependent ℚ b_u := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      let p : Polynomial ℚ := ∑ j : Fin 5, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)
      have haev : Polynomial.aeval x p = 0 := by
        simpa only [p, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
          Algebra.smul_def, b_u] using hc
      have hp0 : p = 0 := by
        by_contra hpne
        have hle1 : 5 ≤ p.natDegree :=
          h_min_deg ▸ Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ x haev) hpne
        have hle2 : p.natDegree ≤ 4 := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
          simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
          exact Finset.sum_eq_zero fun j _ => if_neg (by omega)
        omega
      intro j
      have hcoeff : p.coeff (j : ℕ) = c j := by
        simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single j (fun k _ hkj => if_neg (fun h => hkj (Fin.ext h.symm)))
          (fun hj => absurd (Finset.mem_univ j) hj), if_pos rfl]
      rw [← hcoeff, hp0, Polynomial.coeff_zero]
    let b₀ := NumberField.integralBasis K45
    have hcard_idx : Fintype.card
        (Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers K45)) = 5 := by
      rw [← Module.finrank_eq_card_basis b₀, h_finrank]
    let e_idx := Fintype.equivFinOfCardEq hcard_idx
    let b_int : Module.Basis (Fin 5) ℚ K45 := b₀.reindex e_idx
    let P : Matrix (Fin 5) (Fin 5) ℤ := fun i j =>
      ((NumberField.RingOfIntegers.basis K45).repr
        ((u : NumberField.RingOfIntegers K45) ^ (j : ℕ))) (e_idx.symm i)
    let P_Q : Matrix (Fin 5) (Fin 5) ℚ := P.map (algebraMap ℤ ℚ)
    have h_vecMul : b_u = Matrix.vecMul b_int (P_Q.map (algebraMap ℚ K45)) := funext fun j => by
      rw [← b_int.sum_repr (b_u j), Matrix.vecMul, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.map_apply, Algebra.smul_def, mul_comm]; congr 1
      simp only [P_Q, Matrix.map_apply]; congr 1
      rw [show b_int.repr (b_u j) i = b₀.repr (b_u j) (e_idx.symm i) by simp [b_int],
        show b_u j = algebraMap (NumberField.RingOfIntegers K45) K45
          ((u : NumberField.RingOfIntegers K45) ^ (j : ℕ)) by simp [b_u, x],
        NumberField.integralBasis_repr_apply]
    have hPQ_eq : P_Q.det = (P.det : ℚ) := (RingHom.map_det (algebraMap ℤ ℚ) P).symm
    have hP_det_ne : P.det ≠ 0 := fun hdet0 => by
      obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
        (by rw [hPQ_eq, hdet0, Int.cast_zero] : P_Q.det = 0)
      have hlin : ∑ j : Fin 5, v j • b_u j = 0 := by
        have h1 : ∀ j : Fin 5, b_u j = ∑ i : Fin 5, P_Q i j • b_int i := fun j => by
          rw [congrFun h_vecMul j, Matrix.vecMul, dotProduct]
          exact Finset.sum_congr rfl fun i _ => by rw [Matrix.map_apply, Algebra.smul_def, mul_comm]
        simp_rw [h1, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun i _ => by
          rw [← Finset.sum_smul, show ∑ j : Fin 5, v j * P_Q i j = 0 by
            simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hv_mul i, zero_smul]
      exact hv_ne (funext (Fintype.linearIndependent_iff.mp hli v hlin))
    have hPQ_det_sq : (1 : ℚ) ≤ P_Q.det ^ 2 := by
      rw [hPQ_eq]
      exact_mod_cast (by have := sq_pos_of_ne_zero hP_det_ne; omega : (1 : ℤ) ≤ P.det ^ 2)
    have hdiscr_int : Algebra.discr ℚ b_int = (848569 : ℚ) := by
      rw [show (b_int : Fin 5 → K45) = (b₀ : _ → K45) ∘ e_idx.symm from funext fun i => by
        simp [b_int], Algebra.discr_reindex ℚ b₀ e_idx, ← NumberField.coe_discr K45, h_discr]
      norm_num
    change (848569 : ℚ) ≤ Algebra.discr ℚ b_u
    rw [h_vecMul, Algebra.discr_of_matrix_vecMul b_int P_Q, hdiscr_int]
    exact le_mul_of_one_le_left (by norm_num) hPQ_det_sq
  let g : ℝ → ℝ := fun y =>
    1 + Real.exp (2 * y) + Real.exp (-(2 * y)) + Real.exp (4 * y) + Real.exp (-(4 * y))
  have h_exp_bound_s3 : ∀ x₀ x₁ x₂ : ℝ, x₀ + x₁ + x₂ = 0 →
      (848569 : ℝ) ≤ g x₀ * g (x₁ / 2) ^ 2 * g (x₂ / 2) ^ 2 →
      (529 : ℝ) / 400 < x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 := by
    intro x₀ x₁ x₂ hsum hbound; by_contra hnot; push Not at hnot
    have habs_coord : ∀ a b c : ℝ, a + b + c = 0 → a ^ 2 + b ^ 2 + c ^ 2 ≤ 529 / 400 →
        |a| ≤ 47 / 50 := fun a b c habc hsq => by
      have hid : 3 * a ^ 2 = 2 * (a ^ 2 + b ^ 2 + c ^ 2) - (b - c) ^ 2 := by
        rw [show a = -(b + c) by linarith only [habc]]; ring
      have ha2 : a ^ 2 ≤ (47 / 50 : ℝ) ^ 2 := by nlinarith only [hid, hsq, sq_nonneg (b - c)]
      exact abs_le.mpr ⟨by nlinarith only [ha2], by nlinarith only [ha2]⟩
    have hx0 := habs_coord x₀ x₁ x₂ hsum hnot
    have hx1 := habs_coord x₁ x₂ x₀ (by linarith only [hsum]) (by linarith only [hnot])
    have hx2 := habs_coord x₂ x₀ x₁ (by linarith only [hsum]) (by linarith only [hnot])
    have hxh : ∀ x : ℝ, |x| ≤ 47 / 50 → |x / 2| ≤ 47 / 100 := fun x hx => by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hx]
    have hg_mono : ∀ y B : ℝ, |y| ≤ B → g y ≤ g B := fun y B hyB => by
      have hB0 : 0 ≤ B := (abs_nonneg y).trans hyB
      have hch : ∀ k : ℝ, 0 < k → Real.cosh (k * y) ≤ Real.cosh (k * B) := fun k hk =>
        Real.cosh_le_cosh.mpr (by
          rw [abs_mul, abs_mul, abs_of_pos hk, abs_of_nonneg hB0]; nlinarith only [hk, hyB])
      simp only [g]; linarith only [Real.cosh_eq (2 * y), Real.cosh_eq (2 * B),
        Real.cosh_eq (4 * y), Real.cosh_eq (4 * B), hch 2 (by norm_num), hch 4 (by norm_num)]
    have hg_pos : ∀ y : ℝ, 0 < g y := fun y => by simp only [g]; positivity
    have hg_ub : ∀ x e b : ℝ, 0 ≤ x → x ≤ 1 → 1 + x + x ^ 2 / 2 + 2 / 9 * x ^ 3 ≤ e →
        1 + e ^ 2 + (2 * x + 1)⁻¹ + e ^ 4 + (4 * x + 1)⁻¹ ≤ b → g x ≤ b := by
      intro x e b hx hx1 hxe hb
      have hbd := Real.exp_bound (x := x) (by rwa [abs_of_nonneg hx]) (n := 3) (by norm_num)
      rw [abs_of_nonneg hx, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        at hbd
      norm_num [Nat.factorial] at hbd
      have he : Real.exp x ≤ e := by linarith only [(abs_le.mp hbd).2, hxe]
      have hp : ∀ n : ℕ, Real.exp ((n : ℝ) * x) ≤ e ^ n := fun n => by
        rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (Real.exp_pos _).le he n
      have hneg : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ (t + 1)⁻¹ := fun t ht => by
        rw [Real.exp_neg]; exact inv_anti₀ (by linarith only [ht]) (Real.add_one_le_exp t)
      have h2p := hp 2; have h4p := hp 4; norm_num at h2p h4p
      linarith only [h2p, h4p, hneg (2 * x) (by positivity), hneg (4 * x) (by positivity), hb]
    have hg1 := hg_ub (47 / 50) (257 / 100) (518 / 10) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hg2 := hg_ub (47 / 100) (161 / 100) (112 / 10) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have h0 := hg_mono x₀ (47 / 50) hx0
    have h1 := pow_le_pow_left₀ (hg_pos _).le (hg_mono _ _ (hxh _ hx1)) 2
    have h2 := pow_le_pow_left₀ (hg_pos _).le (hg_mono _ _ (hxh _ hx2)) 2
    have hprod_le : g x₀ * g (x₁ / 2) ^ 2 * g (x₂ / 2) ^ 2 ≤ g (47 / 50) * g (47 / 100) ^ 4 :=
      calc g x₀ * g (x₁ / 2) ^ 2 * g (x₂ / 2) ^ 2
          = g x₀ * (g (x₁ / 2) ^ 2 * g (x₂ / 2) ^ 2) := mul_assoc _ _ _
        _ ≤ g (47 / 50) * (g (47 / 100) ^ 2 * g (47 / 100) ^ 2) := mul_le_mul h0
            (mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)) (by positivity) ((hg_pos _).le.trans h0)
        _ = g (47 / 50) * g (47 / 100) ^ 4 := by ring
    linarith [hbound.trans (hprod_le.trans (mul_le_mul hg1
      (pow_le_pow_left₀ (hg_pos _).le hg2 4) (by positivity) (by norm_num : (0 : ℝ) ≤ 518 / 10))),
      (by norm_num : (518 / 10 : ℝ) * (112 / 10) ^ 4 < 848569)]
  have h_lagrange : ∀ (v₁ v₂ : Fin 3 → ℝ) (c : ℝ), v₁ 0 + v₁ 1 + v₁ 2 = 0 →
      v₂ 0 + v₂ 1 + v₂ 2 = 0 → 0 < c → 0 < |v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0| →
      (∀ n₁ n₂ : ℤ, (n₁ ≠ 0 ∨ n₂ ≠ 0) →
        c ≤ (n₁ * v₁ 0 + n₂ * v₂ 0) ^ 2 + (n₁ * v₁ 1 + n₂ * v₂ 1) ^ 2 +
          (n₁ * v₁ 2 + n₂ * v₂ 2) ^ 2) →
      c / 2 ≤ |v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0| := by
    intro v₁ v₂ c hv1 hv2 hc hD hmin
    let Q : ℤ → ℤ → ℝ := fun n₁ n₂ =>
      (n₁ * v₁ 0 + n₂ * v₂ 0) ^ 2 + (n₁ * v₁ 1 + n₂ * v₂ 1) ^ 2 + (n₁ * v₁ 2 + n₂ * v₂ 2) ^ 2
    set D := |v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0|
    have hD2_eq : D ^ 2 = (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) ^ 2 := sq_abs _
    have hD2_pos : 0 < D ^ 2 := sq_pos_of_pos hD
    set M₂ := Q 1 0
    have hM2_pos : 0 < M₂ := lt_of_lt_of_le hc (hmin 1 0 (Or.inl one_ne_zero))
    have hcramer : ∀ n₁ n₂ : ℤ, Q n₁ n₂ ≤ M₂ →
        (n₁ : ℝ) ^ 2 * D ^ 2 ≤ M₂ * Q 0 1 ∧ (n₂ : ℝ) ^ 2 * D ^ 2 ≤ M₂ * M₂ := fun n₁ n₂ hQ => by
      have hlag2d : ∀ x₀ x₁ y₀ y₁ : ℝ,
          (x₀ * y₁ - x₁ * y₀) ^ 2 ≤ (x₀ ^ 2 + x₁ ^ 2) * (y₀ ^ 2 + y₁ ^ 2) :=
        fun x₀ x₁ y₀ y₁ => by nlinarith only [sq_nonneg (x₀ * y₀ + x₁ * y₁)]
      set w₀ := n₁ * v₁ 0 + n₂ * v₂ 0; set w₁ := n₁ * v₁ 1 + n₂ * v₂ 1
      have hw01 : w₀ ^ 2 + w₁ ^ 2 ≤ M₂ :=
        (show w₀ ^ 2 + w₁ ^ 2 ≤ Q n₁ n₂ by
          simp only [Q, w₀, w₁]; linarith only [sq_nonneg ((n₁ : ℝ) * v₁ 2 + n₂ * v₂ 2)]).trans hQ
      have hQ01 : v₂ 0 ^ 2 + v₂ 1 ^ 2 ≤ Q 0 1 := by
        simp only [Q, Int.cast_zero, zero_mul, zero_add, Int.cast_one, one_mul]
        linarith only [sq_nonneg (v₂ 2)]
      have hQ10 : v₁ 0 ^ 2 + v₁ 1 ^ 2 ≤ M₂ := by
        simp only [M₂, Q, Int.cast_zero, zero_mul, add_zero, Int.cast_one, one_mul]
        linarith only [sq_nonneg (v₁ 2)]
      constructor
      · exact (show (n₁ : ℝ) ^ 2 * D ^ 2 ≤ (w₀ ^ 2 + w₁ ^ 2) * (v₂ 0 ^ 2 + v₂ 1 ^ 2) by
          rw [hD2_eq, ← mul_pow, show (n₁ : ℝ) * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) =
            w₀ * v₂ 1 - w₁ * v₂ 0 by simp only [w₀, w₁]; ring]; exact hlag2d _ _ _ _).trans
          (mul_le_mul hw01 hQ01 (by positivity) hM2_pos.le)
      · exact (show (n₂ : ℝ) ^ 2 * D ^ 2 ≤ (v₁ 0 ^ 2 + v₁ 1 ^ 2) * (w₀ ^ 2 + w₁ ^ 2) by
          rw [hD2_eq, ← mul_pow, show (n₂ : ℝ) * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) =
            v₁ 0 * w₁ - v₁ 1 * w₀ by simp only [w₀, w₁]; ring]; exact hlag2d _ _ _ _).trans
          (mul_le_mul hQ10 hw01 (by positivity) hM2_pos.le)
    obtain ⟨B, hB⟩ := exists_nat_gt (max (1 : ℝ) (max (M₂ * Q 0 1 / D ^ 2) (M₂ * M₂ / D ^ 2)))
    have hB1 : (1 : ℝ) < B := lt_of_le_of_lt (le_max_left _ _) hB
    have hB_sq : (B : ℝ) ≤ (B : ℝ) ^ 2 := by nlinarith only [hB1]
    let I := Finset.Icc (-(B : ℤ)) (B : ℤ); let S := (I ×ˢ I).erase (0, 0)
    have h10_mem : ((1 : ℤ), (0 : ℤ)) ∈ S := by
      rw [Finset.mem_erase, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      have : (1 : ℤ) ≤ B := by exact_mod_cast hB1.le
      exact ⟨by decide, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    obtain ⟨⟨p, q⟩, hpq_mem, hpq_min⟩ :=
      Finset.exists_min_image S (fun pq => Q pq.1 pq.2) ⟨(1, 0), h10_mem⟩
    have hpq_ne : p ≠ 0 ∨ q ≠ 0 := by
      by_contra h; push Not at h; exact (Finset.mem_erase.mp hpq_mem).1 (Prod.ext h.1 h.2)
    have hglobal : ∀ n₁ n₂ : ℤ, (n₁ ≠ 0 ∨ n₂ ≠ 0) → Q p q ≤ Q n₁ n₂ := fun n₁ n₂ hne => by
      by_cases hQ : Q n₁ n₂ ≤ M₂
      · obtain ⟨h1, h2⟩ := hcramer n₁ n₂ hQ
        have h1' : (n₁ : ℝ) ^ 2 < (B : ℝ) ^ 2 := ((le_div_iff₀ hD2_pos).mpr h1).trans_lt
          ((lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hB).trans_le hB_sq)
        have h2' : (n₂ : ℝ) ^ 2 < (B : ℝ) ^ 2 := ((le_div_iff₀ hD2_pos).mpr h2).trans_lt
          ((lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hB).trans_le hB_sq)
        have hbd : ∀ n : ℤ, (n : ℝ) ^ 2 < (B : ℝ) ^ 2 → -(B : ℤ) ≤ n ∧ n ≤ (B : ℤ) := fun n hn =>
          ⟨by exact_mod_cast (by nlinarith only [hn, hB1] : -(B : ℝ) ≤ n),
           by exact_mod_cast (by nlinarith only [hn, hB1] : (n : ℝ) ≤ B)⟩
        exact hpq_min (n₁, n₂) (Finset.mem_erase.mpr ⟨fun h => by
          rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; exact hne.elim (· rfl) (· rfl),
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (hbd _ h1'), Finset.mem_Icc.mpr (hbd _ h2')⟩⟩)
      · exact (hpq_min (1, 0) h10_mem).trans (not_le.mp hQ).le
    let d : ℕ := Int.gcd p q
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 => by
      obtain ⟨rfl, rfl⟩ := Int.gcd_eq_zero_iff.mp hd0; exact hpq_ne.elim (· rfl) (· rfl)
    obtain ⟨p', hp'⟩ := Int.gcd_dvd_left p q; obtain ⟨q', hq'⟩ := Int.gcd_dvd_right p q
    have hpq'_ne : p' ≠ 0 ∨ q' ≠ 0 := by
      by_contra h; push Not at h
      rcases hpq_ne with h0 | h0
      · exact h0 (by rw [hp', h.1, mul_zero])
      · exact h0 (by rw [hq', h.2, mul_zero])
    have hd_eq1 : d = 1 := by
      have hQ_scale : Q p q = (d : ℝ) ^ 2 * Q p' q' := by
        dsimp only [Q]
        rw [show (p : ℝ) = d * p' by exact_mod_cast hp',
          show (q : ℝ) = d * q' by exact_mod_cast hq']; ring
      have hd2_le : (d : ℝ) ^ 2 ≤ 1 := le_of_mul_le_mul_right
        ((mul_le_mul_of_nonneg_left (hglobal p' q' hpq'_ne) (sq_nonneg _)).trans_eq
          (hQ_scale.symm.trans (one_mul _).symm)) (lt_of_lt_of_le hc (hmin p q hpq_ne))
      by_contra hne1; have h2 : (2 : ℝ) ≤ d := by exact_mod_cast (by omega : 2 ≤ d)
      nlinarith only [hd2_le, h2]
    let s : ℤ := p.gcdA q; let r : ℤ := -(p.gcdB q)
    have hbez : p * s - q * r = 1 := by
      have h := Int.gcd_eq_gcd_ab p q
      rw [(by exact_mod_cast hd_eq1 : (Int.gcd p q : ℤ) = 1)] at h
      simp only [s, r]; linarith only [h]
    set a0 := (p : ℝ) * v₁ 0 + q * v₂ 0; set a1 := (p : ℝ) * v₁ 1 + q * v₂ 1
    set a2 := (p : ℝ) * v₁ 2 + q * v₂ 2; set b00 := (r : ℝ) * v₁ 0 + s * v₂ 0
    set b01 := (r : ℝ) * v₁ 1 + s * v₂ 1; set b02 := (r : ℝ) * v₁ 2 + s * v₂ 2
    set A := a0 ^ 2 + a1 ^ 2 + a2 ^ 2; have hA_ge : c ≤ A := hmin p q hpq_ne
    have hA_pos : 0 < A := lt_of_lt_of_le hc hA_ge
    set τ := (a0 * b00 + a1 * b01 + a2 * b02) / A; let k : ℤ := ⌊τ + 1 / 2⌋
    set b0 := b00 - k * a0; set b1 := b01 - k * a1; set b2 := b02 - k * a2
    set B_sq := b0 ^ 2 + b1 ^ 2 + b2 ^ 2
    have ha2 : a2 = -(a0 + a1) := by
      dsimp only [a0, a1, a2]; linear_combination (p : ℝ) * hv1 + q * hv2
    have hb2 : b2 = -(b0 + b1) := by
      dsimp only [b0, b1, b2, b00, b01, b02, a0, a1, a2]
      linear_combination (r - k * p : ℝ) * hv1 + (s - k * q : ℝ) * hv2
    have hdet_ab : a0 * b1 - a1 * b0 = v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 :=
      calc a0 * b1 - a1 * b0 = ((p : ℝ) * s - q * r) * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) := by
            simp only [a0, a1, b0, b1, b00, b01]; ring
        _ = v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 := by
            rw [(by exact_mod_cast hbez : (p : ℝ) * s - q * r = 1), one_mul]
    have hB_ge_A : A ≤ B_sq := by
      have hne_rk : r - k * p ≠ 0 ∨ s - k * q ≠ 0 := by
        by_contra h; push Not at h
        have : p * s - q * r = 0 := by linear_combination p * h.2 - q * h.1
        omega
      rw [show B_sq = ((r - k * p : ℤ) * v₁ 0 + (s - k * q : ℤ) * v₂ 0) ^ 2 +
          ((r - k * p : ℤ) * v₁ 1 + (s - k * q : ℤ) * v₂ 1) ^ 2 +
          ((r - k * p : ℤ) * v₁ 2 + (s - k * q : ℤ) * v₂ 2) ^ 2 by
        simp only [B_sq, b0, b1, b2, b00, b01, b02, a0, a1, a2]; push_cast; ring]
      exact hglobal (r - k * p) (s - k * q) hne_rk
    set ip := a0 * b0 + a1 * b1 + a2 * b2
    have hip_sq : ip ^ 2 ≤ A ^ 2 / 4 := by
      have hip_eq : ip = (τ - k) * A := by
        rw [show ip = (a0 * b00 + a1 * b01 + a2 * b02) - k * A by
          simp only [ip, b0, b1, b2, A]; ring,
          ← div_mul_cancel₀ (a0 * b00 + a1 * b01 + a2 * b02) hA_pos.ne']; ring
      have htk : (τ - k) ^ 2 ≤ 1 / 4 := by
        nlinarith only [Int.floor_le (τ + 1 / 2), Int.lt_floor_add_one (τ + 1 / 2)]
      rw [hip_eq, mul_pow]
      exact (mul_le_mul_of_nonneg_right htk (sq_nonneg A)).trans_eq (by ring)
    have h3D2 : 3 * D ^ 2 = A * B_sq - ip ^ 2 := by
      rw [sq_abs, ← hdet_ab]; dsimp only [A, B_sq, ip]; rw [ha2, hb2]; ring
    have hc2_le : c ^ 2 ≤ 4 * D ^ 2 := by
      have hAB : A ^ 2 ≤ A * B_sq := (sq A).symm ▸ mul_le_mul_of_nonneg_left hB_ge_A hA_pos.le
      have hcA : c ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ hc.le hA_ge 2
      linarith only [h3D2, hAB, hip_sq, hcA]
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hD.le (by linarith only [hc2_le])
  obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, h01, h02, h12, hm0, hm1, hm2, hw_all, hlog_sum⟩ :=
    QuinticAux.places_K45 h_real h_cplx
  let φ : Fin 5 → (K45 →+* ℂ) :=
    ![w₀.embedding, w₁.embedding, NumberField.ComplexEmbedding.conjugate w₁.embedding,
      w₂.embedding, NumberField.ComplexEmbedding.conjugate w₂.embedding]
  have hmk_conj : ∀ w : NumberField.InfinitePlace K45,
      NumberField.InfinitePlace.mk (NumberField.ComplexEmbedding.conjugate w.embedding) = w :=
    fun w => (NumberField.InfinitePlace.mk_eq_iff.mpr (Or.inr rfl)).symm.trans
      (NumberField.InfinitePlace.mk_embedding w)
  have hconj_ne : ∀ {w : NumberField.InfinitePlace K45}, w.IsComplex →
      NumberField.ComplexEmbedding.conjugate w.embedding ≠ w.embedding := fun hw h =>
    (NumberField.InfinitePlace.isComplex_iff.mp hw) (NumberField.ComplexEmbedding.isReal_iff.mpr h)
  have hφ_inj : Function.Injective φ := fun i j hij => by
    have hmk : (![w₀, w₁, w₁, w₂, w₂] : Fin 5 → _) i = ![w₀, w₁, w₁, w₂, w₂] j := by
      have hmk_φ : ∀ k : Fin 5, NumberField.InfinitePlace.mk (φ k) = ![w₀, w₁, w₁, w₂, w₂] k :=
        fun k => by fin_cases k <;> simp [φ, NumberField.InfinitePlace.mk_embedding, hmk_conj]
      rw [← hmk_φ i, ← hmk_φ j, hij]
    fin_cases i <;> fin_cases j <;> dsimp only [φ] at hij hmk ⊢ <;> first
      | rfl | exact absurd hmk h01 | exact absurd hmk h01.symm
      | exact absurd hmk h02 | exact absurd hmk h02.symm
      | exact absurd hmk h12 | exact absurd hmk h12.symm
      | exact absurd hij (hconj_ne hw₁).symm | exact absurd hij (hconj_ne hw₁)
      | exact absurd hij (hconj_ne hw₂).symm | exact absurd hij (hconj_ne hw₂)
  let e : Fin 5 ≃ (K45 →ₐ[ℚ] ℂ) :=
    (Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨hφ_inj, by rw [Fintype.card_fin, NumberField.Embeddings.card K45 ℂ, h_finrank]⟩)).trans
      { toFun := RingHom.toRatAlgHom, invFun := AlgHom.toRingHom,
        left_inv := fun _ => rfl, right_inv := fun _ => AlgHom.ext fun _ => rfl }
  have he_norm : ∀ z : K45, ‖e 0 z‖ = w₀ z ∧ ‖e 1 z‖ = w₁ z ∧ ‖e 2 z‖ = w₁ z ∧
      ‖e 3 z‖ = w₂ z ∧ ‖e 4 z‖ = w₂ z := fun z => by
    have hconj : ∀ w : NumberField.InfinitePlace K45,
        ‖(NumberField.ComplexEmbedding.conjugate w.embedding) z‖ = w z := fun w => by
      rw [NumberField.ComplexEmbedding.conjugate_coe_eq, Complex.norm_conj,
        NumberField.InfinitePlace.norm_embedding_eq]
    exact ⟨NumberField.InfinitePlace.norm_embedding_eq w₀ z,
      NumberField.InfinitePlace.norm_embedding_eq w₁ z, hconj w₁,
      NumberField.InfinitePlace.norm_embedding_eq w₂ z, hconj w₂⟩
  let toK : (NumberField.RingOfIntegers K45)ˣ → K45 := fun u =>
    algebraMap (NumberField.RingOfIntegers K45) K45 u
  have htoK_ne : ∀ u : (NumberField.RingOfIntegers K45)ˣ, toK u ≠ 0 := fun u h =>
    Units.ne_zero u ((map_eq_zero_iff
      (algebraMap (NumberField.RingOfIntegers K45) K45) Subtype.val_injective).mp h)
  let L : (NumberField.RingOfIntegers K45)ˣ → (Fin 3 → ℝ) := fun u j => match j with
    | 0 => Real.log (w₀ (toK u))
    | 1 => 2 * Real.log (w₁ (toK u))
    | 2 => 2 * Real.log (w₂ (toK u))
  have hL_sum : ∀ u : (NumberField.RingOfIntegers K45)ˣ, L u 0 + L u 1 + L u 2 = 0 := fun u =>
    hlog_sum (toK u) (NumberField.Units.norm K45 u)
  have hL_lin : ∀ (u v : (NumberField.RingOfIntegers K45)ˣ) (n₁ n₂ : ℤ) (j : Fin 3),
      L (u ^ n₁ * v ^ n₂) j = (n₁ : ℝ) * L u j + (n₂ : ℝ) * L v j := fun u v n₁ n₂ j => by
    have hlog_w : ∀ w : NumberField.InfinitePlace K45,
        Real.log (w (toK (u ^ n₁ * v ^ n₂))) =
          n₁ * Real.log (w (toK u)) + n₂ * Real.log (w (toK v)) := fun w => by
      have hwu : w (toK u) ≠ 0 := (NumberField.InfinitePlace.pos_iff.mpr (htoK_ne u)).ne'
      have hwv : w (toK v) ≠ 0 := (NumberField.InfinitePlace.pos_iff.mpr (htoK_ne v)).ne'
      have htz : ∀ (a : (NumberField.RingOfIntegers K45)ˣ) (n : ℤ), toK (a ^ n) = toK a ^ n :=
        fun a n => by
          simpa only [toK, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
            Units.val_zpow_eq_zpow_val] using congrArg Units.val (map_zpow
              (Units.map (algebraMap (NumberField.RingOfIntegers K45) K45).toMonoidHom) a n)
      rw [show toK (u ^ n₁ * v ^ n₂) = toK (u ^ n₁) * toK (v ^ n₂) by simp [toK], htz, htz,
        map_mul, map_zpow₀, map_zpow₀, Real.log_mul (zpow_ne_zero _ hwu) (zpow_ne_zero _ hwv),
        Real.log_zpow, Real.log_zpow]
    match j with
    | 0 => change Real.log (w₀ _) = _; rw [hlog_w]
    | 1 => change 2 * Real.log (w₁ _) = _; rw [hlog_w]; ring
    | 2 => change 2 * Real.log (w₂ _) = _; rw [hlog_w]; ring
  have hL_short : ∀ u : (NumberField.RingOfIntegers K45)ˣ, u ≠ 1 → u ≠ -1 →
      (529 : ℝ) / 400 < L u 0 ^ 2 + L u 1 ^ 2 + L u 2 ^ 2 := fun u hu1 hum1 => by
    set x := toK u; have hx_ne := htoK_ne u
    let b_u : Fin 5 → K45 := fun j => x ^ (j : ℕ)
    let V := Algebra.embeddingsMatrixReindex ℚ ℂ b_u e
    have hV_norm_sq : (848569 : ℝ) ≤ ‖V.det‖ ^ 2 := by
      have hR : (848569 : ℝ) ≤ (Algebra.discr ℚ b_u : ℝ) := by
        exact_mod_cast h_unit_discr u hu1 hum1
      have hnorm : ‖(algebraMap ℚ ℂ) (Algebra.discr ℚ b_u)‖ = |(Algebra.discr ℚ b_u : ℝ)| := by
        change ‖((Algebra.discr ℚ b_u : ℚ) : ℂ)‖ = _; rw [Complex.norm_ratCast]
      rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b_u e, norm_pow] at hnorm
      linarith only [hR, hnorm, le_abs_self (Algebra.discr ℚ b_u : ℝ)]
    have he_ne : ∀ i : Fin 5, e i x ≠ 0 := fun i => (map_ne_zero (e i)).mpr hx_ne
    let W : Matrix (Fin 5) (Fin 5) ℂ :=
      Matrix.diagonal (fun i : Fin 5 => (e i x) ^ (-2 : ℤ)) * V.transpose
    have hW_entry : ∀ i j : Fin 5, W i j = (e i x) ^ ((j : ℤ) - 2) := fun i j => by
      simp only [W, Matrix.diagonal_mul, Matrix.transpose_apply]
      have hVji : V j i = e i (b_u j) := by
        change (Matrix.reindex (Equiv.refl (Fin 5)) e.symm
          (Algebra.embeddingsMatrix ℚ ℂ b_u)) j i = _
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
          Equiv.symm_symm, Algebra.embeddingsMatrix_apply]
      rw [hVji]; simp only [b_u, map_pow]
      rw [← zpow_natCast (e i x) (j : ℕ), ← zpow_add₀ (he_ne i),
        show (-2 : ℤ) + (j : ℤ) = (j : ℤ) - 2 by omega]
    have hW_det_norm : ‖W.det‖ = ‖V.det‖ := by
      have hprod_emb : ∏ i : Fin 5, e i x = (algebraMap ℚ ℂ) (Algebra.norm ℚ x) := by
        rw [Algebra.norm_eq_prod_embeddings ℚ ℂ x]
        exact Equiv.prod_comp e (fun σ : K45 →ₐ[ℚ] ℂ => σ x)
      have hprod_norm : ‖∏ i : Fin 5, e i x‖ = 1 := by
        rw [hprod_emb]; change ‖((Algebra.norm ℚ x : ℚ) : ℂ)‖ = 1
        rw [Complex.norm_ratCast]; exact_mod_cast NumberField.Units.norm K45 u
      rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose, norm_mul,
        show ‖∏ i : Fin 5, (e i x) ^ (-2 : ℤ)‖ = 1 by
          rw [Finset.prod_zpow, norm_zpow, hprod_norm, one_zpow], one_mul]
    have hrow_sum : ∀ i : Fin 5, ∑ j : Fin 5, ‖W i j‖ ^ 2 = g (Real.log ‖e i x‖) := fun i => by
      set y := Real.log ‖e i x‖
      have hexp_y : Real.exp y = ‖e i x‖ := Real.exp_log (norm_pos_iff.mpr (he_ne i))
      have hexp_zpow : ∀ z : ℤ, (Real.exp y ^ z) ^ 2 = Real.exp (2 * (z : ℝ) * y) := fun z => by
        cases z with
        | ofNat n =>
          change (Real.exp y ^ (n : ℤ)) ^ 2 = Real.exp (2 * ((n : ℤ) : ℝ) * y)
          rw [zpow_natCast, ← pow_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
        | negSucc n =>
          rw [zpow_negSucc, inv_pow, ← pow_mul, ← Real.exp_nat_mul, ← Real.exp_neg]
          congr 1; push_cast; ring
      calc ∑ j : Fin 5, ‖W i j‖ ^ 2
          = ∑ j : Fin 5, Real.exp (2 * (((j : ℤ) - 2 : ℤ) : ℝ) * y) :=
            Finset.sum_congr rfl fun j _ => by rw [hW_entry i j, norm_zpow, ← hexp_y, hexp_zpow]
        _ = g y := by
            rw [Fin.sum_univ_five]; push_cast
            have hfv : ((0 : Fin 5) : ℝ) = 0 ∧ ((1 : Fin 5) : ℝ) = 1 ∧ ((2 : Fin 5) : ℝ) = 2 ∧
                ((3 : Fin 5) : ℝ) = 3 ∧ ((4 : Fin 5) : ℝ) = 4 := by
              refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
            rw [hfv.1, hfv.2.1, hfv.2.2.1, hfv.2.2.2.1, hfv.2.2.2.2,
              show 2 * ((0 : ℝ) - 2) * y = -(4 * y) by ring,
              show 2 * ((1 : ℝ) - 2) * y = -(2 * y) by ring,
              show 2 * ((2 : ℝ) - 2) * y = 0 by ring, show 2 * ((3 : ℝ) - 2) * y = 2 * y by ring,
              show 2 * ((4 : ℝ) - 2) * y = 4 * y by ring, Real.exp_zero]
            simp only [g]; ring
    have hprod_g : ∏ i : Fin 5, ∑ j : Fin 5, ‖W i j‖ ^ 2 =
        g (L u 0) * g (L u 1 / 2) ^ 2 * g (L u 2 / 2) ^ 2 := by
      simp_rw [hrow_sum]; rw [Fin.prod_univ_five]
      have hw1 : ∀ z : ℂ, ‖z‖ = w₁ x → Real.log ‖z‖ = L u 1 / 2 := fun z hz => by
        rw [hz]; change Real.log (w₁ (toK u)) = 2 * Real.log (w₁ (toK u)) / 2; ring
      have hw2 : ∀ z : ℂ, ‖z‖ = w₂ x → Real.log ‖z‖ = L u 2 / 2 := fun z hz => by
        rw [hz]; change Real.log (w₂ (toK u)) = 2 * Real.log (w₂ (toK u)) / 2; ring
      rw [show Real.log ‖e 0 x‖ = L u 0 from by rw [(he_norm x).1],
        hw1 _ (he_norm x).2.1, hw1 _ (he_norm x).2.2.1,
        hw2 _ (he_norm x).2.2.2.1, hw2 _ (he_norm x).2.2.2.2]; ring
    have hbd_g : (848569 : ℝ) ≤ g (L u 0) * g (L u 1 / 2) ^ 2 * g (L u 2 / 2) ^ 2 := by
      rw [← hprod_g]; exact hV_norm_sq.trans (by rw [← hW_det_norm]; exact h_hadamard W)
    exact h_exp_bound_s3 (L u 0) (L u 1) (L u 2) (hL_sum u) hbd_g
  have h_rk : NumberField.Units.rank K45 = 2 := by
    rw [NumberField.Units.rank, NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      h_real, h_cplx]
  let f₁ := NumberField.Units.fundSystem K45 ((0 : Fin 2).cast h_rk.symm)
  let f₂ := NumberField.Units.fundSystem K45 ((1 : Fin 2).cast h_rk.symm)
  let σ : {w : NumberField.InfinitePlace K45 // w ≠ w₂} ≃ Fin 2 :=
    { toFun := fun w => if w.1 = w₀ then 0 else 1
      invFun := fun j => if j = 0 then ⟨w₀, h02⟩ else ⟨w₁, h12⟩
      left_inv := fun ⟨w, hw⟩ => by
        rcases hw_all w with rfl | rfl | rfl <;> [simp; simp [h01.symm]; exact (hw rfl).elim]
      right_inv := fun j => by fin_cases j <;> simp [h01.symm] }
  let e_f := σ.trans (finCongr h_rk.symm)
  have hreg_eq : NumberField.Units.regulator K45 = |L f₁ 0 * L f₂ 1 - L f₁ 1 * L f₂ 0| := by
    rw [NumberField.Units.regulator_eq_det K45 w₂ e_f, ← Matrix.det_reindex_self σ,
      Matrix.det_fin_two]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, e_f,
      Equiv.trans_apply, Equiv.apply_symm_apply, finCongr_apply]
    have hσ0 : (σ.symm 0).1 = w₀ := by simp [σ]
    have hσ1 : (σ.symm 1).1 = w₁ := by simp [σ]
    rw [hσ0, hσ1, hm0, hm1]
    simp only [Nat.cast_one, Nat.cast_ofNat, one_mul]; rfl
  have hD_pos : 0 < |L f₁ 0 * L f₂ 1 - L f₁ 1 * L f₂ 0| :=
    hreg_eq ▸ NumberField.Units.regulator_pos K45
  have h_min_lat : ∀ n₁ n₂ : ℤ, (n₁ ≠ 0 ∨ n₂ ≠ 0) →
      (529 : ℝ) / 400 ≤ (n₁ * L f₁ 0 + n₂ * L f₂ 0) ^ 2 +
        (n₁ * L f₁ 1 + n₂ * L f₂ 1) ^ 2 + (n₁ * L f₁ 2 + n₂ * L f₂ 2) ^ 2 := by
    intro n₁ n₂ hne
    let u : (NumberField.RingOfIntegers K45)ˣ := f₁ ^ n₁ * f₂ ^ n₂
    have h_not_tors : u ∉ NumberField.Units.torsion K45 := fun hu_t => by
      let exn : Fin (NumberField.Units.rank K45) → ℤ := fun i => ![n₁, n₂] (i.cast h_rk)
      have hprod_eq : ∏ i : Fin (NumberField.Units.rank K45),
          NumberField.Units.fundSystem K45 i ^ exn i = u := by
        rw [← (finCongr h_rk.symm).prod_comp, Fin.prod_univ_two, finCongr_apply, finCongr_apply,
          show exn ((0 : Fin 2).cast h_rk.symm) = n₁ from rfl,
          show exn ((1 : Fin 2).cast h_rk.symm) = n₂ from rfl]
      let p₁ : NumberField.Units.torsion K45 × _ := (1, exn)
      let p₂ : NumberField.Units.torsion K45 × (Fin (NumberField.Units.rank K45) → ℤ) :=
        (⟨u, hu_t⟩, 0)
      have hrep1 : u = (p₁.1 : (NumberField.RingOfIntegers K45)ˣ) *
          ∏ i : Fin (NumberField.Units.rank K45), NumberField.Units.fundSystem K45 i ^ p₁.2 i := by
        change u = ((1 : NumberField.Units.torsion K45) : (NumberField.RingOfIntegers K45)ˣ) * _
        rw [hprod_eq, Subgroup.coe_one, one_mul]
      have hrep2 : u = (p₂.1 : (NumberField.RingOfIntegers K45)ˣ) *
          ∏ i : Fin (NumberField.Units.rank K45), NumberField.Units.fundSystem K45 i ^ p₂.2 i := by
        simp [p₂]
      have heq_exp : exn = 0 := congrArg Prod.snd
        ((NumberField.Units.exist_unique_eq_mul_prod K45 u).unique hrep1 hrep2)
      rcases hne with h | h
      · exact h (show n₁ = 0 from congrFun heq_exp ((0 : Fin 2).cast h_rk.symm))
      · exact h (show n₂ = 0 from congrFun heq_exp ((1 : Fin 2).cast h_rk.symm))
    have hu1 : u ≠ 1 := fun h => h_not_tors (h ▸ Subgroup.one_mem _)
    have hum1 : u ≠ -1 := fun h => h_not_tors ((QuinticAux.torsion_mem_iff u).mpr (Or.inr h))
    rw [← hL_lin f₁ f₂ n₁ n₂ 0, ← hL_lin f₁ f₂ n₁ n₂ 1, ← hL_lin f₁ f₂ n₁ n₂ 2]
    exact (hL_short u hu1 hum1).le
  have h_min := h_lagrange (L f₁) (L f₂) (529 / 400) (hL_sum f₁) (hL_sum f₂)
    (by norm_num) hD_pos h_min_lat
  rw [hreg_eq]
  linarith only [h_min]

end SingmastersConjecture
