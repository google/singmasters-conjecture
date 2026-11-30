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
# Lower Bound on the Regulator of `K45`

Proves `14 < NumberField.Units.regulator K45`.
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
/-- Proves `14 < NumberField.Units.regulator K45`. -/
theorem quintic_regulator_lower_bound [Fact (Irreducible (polyF45 ℚ))]
    (_h_ok : integralClosure ℤ K45 = ZTheta45)
    (h_discr : NumberField.discr K45 = 848569)
    (h_real : NumberField.InfinitePlace.nrRealPlaces K45 = 1)
    (h_cplx : NumberField.InfinitePlace.nrComplexPlaces K45 = 2) :
    (529 : ℝ) / 800 ≤ NumberField.Units.regulator K45 :=
by
  classical
  have h_hadamard : ∀ W : Matrix (Fin 5) (Fin 5) ℂ,
      ‖W.det‖ ^ 2 ≤ ∏ i : Fin 5, ∑ j : Fin 5, ‖W i j‖ ^ 2 := by
    clear h_discr h_real h_cplx
    intro W
    let f : Fin 5 → EuclideanSpace ℂ (Fin 5) := fun i => WithLp.toLp 2 (W i)
    let std : OrthonormalBasis (Fin 5) ℂ (EuclideanSpace ℂ (Fin 5)) :=
      EuclideanSpace.basisFun (Fin 5) ℂ
    have h_dim : Module.finrank ℂ (EuclideanSpace ℂ (Fin 5)) = Fintype.card (Fin 5) := by
      rw [finrank_euclideanSpace_fin, Fintype.card_fin]
    let e : OrthonormalBasis (Fin 5) ℂ (EuclideanSpace ℂ (Fin 5)) :=
      InnerProductSpace.gramSchmidtOrthonormalBasis h_dim f
    have h_std_repr : ∀ (v : EuclideanSpace ℂ (Fin 5)) (k : Fin 5),
        (std.toBasis.repr v) k = v.ofLp k := by
      intro v k
      have h1 : (std.toBasis.repr v) k = (std.repr v).ofLp k := by
        simp [OrthonormalBasis.toBasis]
      rw [h1, OrthonormalBasis.repr_apply_apply, EuclideanSpace.basisFun_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      change ∑ j : Fin 5, v.ofLp j * star ((Pi.single k (1 : ℂ) : Fin 5 → ℂ) j) = v.ofLp k
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        rw [Pi.single_eq_of_ne hjk, star_zero, mul_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have h_toMat_f : std.toBasis.toMatrix f = W.transpose := by
      ext j i
      rw [Module.Basis.toMatrix_apply, h_std_repr]
      rfl
    have h_std_det : std.toBasis.det f = W.det := by
      rw [Module.Basis.det_apply, h_toMat_f, Matrix.det_transpose]
    let U : Matrix (Fin 5) (Fin 5) ℂ := std.toBasis.toMatrix e.toBasis
    have h_U_entry : ∀ k i : Fin 5, U k i = (e i).ofLp k := by
      intro k i
      simp only [U, Module.Basis.toMatrix_apply, h_std_repr, OrthonormalBasis.coe_toBasis]
    have h_U_unitary : U.conjTranspose * U = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      have h_eq : ∑ k : Fin 5, U.conjTranspose i k * U k j = inner ℂ (e i) (e j) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Matrix.conjTranspose_apply, h_U_entry k i, h_U_entry k j, Pi.star_apply, mul_comm]
      rw [h_eq]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]
        simp
      · rw [if_neg hij, e.orthonormal.2 hij]
    have h_U_det_norm : ‖U.det‖ = 1 := by
      have hdet1 : (U.conjTranspose * U).det = 1 := by rw [h_U_unitary, Matrix.det_one]
      rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.conj_mul'] at hdet1
      have hsq : ‖U.det‖ ^ 2 = 1 := by
        have hre := congrArg Complex.re hdet1
        simpa [sq] using hre
      have hnn : 0 ≤ ‖U.det‖ := norm_nonneg _
      nlinarith only [hsq, hnn]
    have h_det_fac : W.det = U.det * e.toBasis.det f := by
      rw [← h_std_det, Module.Basis.det_apply, Module.Basis.det_apply,
        ← Module.Basis.toMatrix_mul_toMatrix std.toBasis e.toBasis f, Matrix.det_mul]
    have h_e_det : e.toBasis.det f = ∏ i : Fin 5, inner ℂ (e i) (f i) :=
      InnerProductSpace.gramSchmidtOrthonormalBasis_det h_dim f
    have h_norm_le : ‖W.det‖ ≤ ∏ i : Fin 5, ‖f i‖ := by
      rw [h_det_fac, h_e_det, norm_mul, h_U_det_norm, one_mul, norm_prod]
      refine Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => ?_)
      calc ‖inner ℂ (e i) (f i)‖ ≤ ‖e i‖ * ‖f i‖ := norm_inner_le_norm (e i) (f i)
        _ = 1 * ‖f i‖ := by rw [e.orthonormal.1 i]
        _ = ‖f i‖ := one_mul _
    have h_sq_le : ‖W.det‖ ^ 2 ≤ (∏ i : Fin 5, ‖f i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg W.det) h_norm_le 2
    calc ‖W.det‖ ^ 2 ≤ (∏ i : Fin 5, ‖f i‖) ^ 2 := h_sq_le
      _ = ∏ i : Fin 5, ‖f i‖ ^ 2 := by rw [Finset.prod_pow]
      _ = ∏ i : Fin 5, ∑ j : Fin 5, ‖W i j‖ ^ 2 := by
        refine Finset.prod_congr rfl (fun i _ => ?_)
        rw [EuclideanSpace.norm_sq_eq]
  have hdegQ : (polyF45 ℚ).natDegree = 5 := by
    have hlowQ : (-(5 : Polynomial ℚ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5).natDegree < 5 := by
      compute_degree!
    have heqQ : polyF45 ℚ = Polynomial.X ^ 5 +
        (-(5 : Polynomial ℚ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5) := by
      simp only [polyF45]; ring
    rw [heqQ, Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_X_pow]; exact hlowQ), Polynomial.natDegree_X_pow]
  have hfQ_ne : polyF45 ℚ ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hdegQ; omega
  have h_finrank : Module.finrank ℚ K45 = 5 := by
    let pb := AdjoinRoot.powerBasis hfQ_ne
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hdegQ]
  have h_unit_discr : ∀ u : (NumberField.RingOfIntegers K45)ˣ,
      u ≠ 1 → u ≠ -1 →
      (848569 : ℚ) ≤
        Algebra.discr ℚ (fun j : Fin 5 =>
          (algebraMap (NumberField.RingOfIntegers K45) K45 (u : NumberField.RingOfIntegers K45)) ^
            (j : ℕ)) := by
    clear h_real h_cplx h_hadamard hdegQ hfQ_ne
    intro u hu1 hum1
    set x : K45 :=
        algebraMap (NumberField.RingOfIntegers K45) K45 (u : NumberField.RingOfIntegers K45)
    let b_u : Fin 5 → K45 := fun j => x ^ (j : ℕ)
    have hx_intZ : IsIntegral ℤ x :=
        NumberField.RingOfIntegers.isIntegral_coe (u : NumberField.RingOfIntegers K45)
    have hx_intQ : IsIntegral ℚ x := hx_intZ.tower_top
    have h_min_deg : (minpoly ℚ x).natDegree = 5 := by
      let E : IntermediateField ℚ K45 := IntermediateField.adjoin ℚ ({x} : Set K45)
      have hmul : Module.finrank ℚ E * Module.finrank E K45 = 5 := by
        rw [Module.finrank_mul_finrank ℚ E K45, h_finrank]
      have hdegE : Module.finrank ℚ E = (minpoly ℚ x).natDegree :=
        IntermediateField.adjoin.finrank hx_intQ
      have hdiv5 : Module.finrank ℚ E ∣ 5 := ⟨Module.finrank E K45, hmul.symm⟩
      rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdiv5 with h1 | h5
      · exfalso
        have hmd1 : (minpoly ℚ x).natDegree = 1 := hdegE.symm.trans h1
        have hmon : (minpoly ℚ x).Monic := minpoly.monic hx_intQ
        have hp_eq : minpoly ℚ x = Polynomial.X + Polynomial.C ((minpoly ℚ x).coeff 0) := by
          have hc1 : (minpoly ℚ x).coeff 1 = 1 := by
            rw [← hmd1, ← Polynomial.leadingCoeff, hmon.leadingCoeff]
          conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow (minpoly ℚ x), hmd1]
          rw [Finset.sum_range_succ, Finset.sum_range_one, hc1]
          simp [add_comm]
        have haev : Polynomial.aeval x (minpoly ℚ x) = 0 := minpoly.aeval ℚ x
        rw [hp_eq, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at haev
        set q : ℚ := -(minpoly ℚ x).coeff 0
        have hxq : x = algebraMap ℚ K45 q := by
          simp only [q, map_neg]
          exact eq_neg_of_add_eq_zero_left haev
        have hq_intZ : IsIntegral ℤ q := by
          rw [← isIntegral_algebraMap_iff (algebraMap ℚ K45).injective, ← hxq]
          exact hx_intZ
        rcases (IsIntegrallyClosed.isIntegral_iff.mp hq_intZ) with ⟨m, hm⟩
        have hxm : x = algebraMap ℚ K45 (m : ℚ) := by
          rw [hxq, ← hm]; rfl
        have hnorm_u : |Algebra.norm ℚ x| = 1 := NumberField.Units.norm K45 u
        rw [hxm, Algebra.norm_algebraMap, h_finrank] at hnorm_u
        have hm_abs : |(m : ℤ)| ^ 5 = 1 := by
          have hq1 : (|(m : ℤ)| ^ 5 : ℚ) = 1 := by
            simpa [abs_pow] using hnorm_u
          exact_mod_cast hq1
        have hm_cases : m = 1 ∨ m = -1 := by
          have h0 : |(m : ℤ)| ≠ 0 := by
            intro h; rw [h, zero_pow (by norm_num)] at hm_abs; omega
          have hlt2 : |(m : ℤ)| < 2 := by
            by_contra hge
            push Not at hge
            have : (2 : ℤ) ^ 5 ≤ |(m : ℤ)| ^ 5 := pow_le_pow_left₀ (by norm_num) hge 5
            omega
          have h1' : |(m : ℤ)| = 1 := by
            have := abs_nonneg m; omega
          rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h1' with h | h
          · exact Or.inl h
          · exact Or.inr h
        have hinj : Function.Injective (algebraMap (NumberField.RingOfIntegers K45) K45) :=
          Subtype.val_injective
        rcases hm_cases with rfl | rfl
        · apply hu1; apply Units.ext; apply hinj
          simp only [Units.val_one, map_one]
          simpa [x] using hxm
        · apply hum1; apply Units.ext; apply hinj
          simp only [Units.val_neg, Units.val_one, map_neg, map_one]
          simpa [x] using hxm
      · exact hdegE.symm.trans h5
    have hli : LinearIndependent ℚ b_u := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let p : Polynomial ℚ := ∑ j : Fin 5, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)
      have haev : Polynomial.aeval x p = 0 := by
        simp only [p, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
        simpa only [Algebra.smul_def, b_u] using hc
      have hdvd : minpoly ℚ x ∣ p := minpoly.dvd ℚ x haev
      have hp0 : p = 0 := by
        by_contra hpne
        have hle1 : 5 ≤ p.natDegree := by
          rw [← h_min_deg]
          exact Polynomial.natDegree_le_of_dvd hdvd hpne
        have hle2 : p.natDegree ≤ 4 := by
          refine (Polynomial.natDegree_sum_le _ _).trans ?_
          rw [Finset.fold_max_le]
          refine ⟨by omega, fun j _ => ?_⟩
          exact (Polynomial.natDegree_C_mul_le (c j) _).trans
            ((Polynomial.natDegree_X_pow_le (j : ℕ)).trans (by omega))
        omega
      intro j
      have hcoeff : p.coeff (j : ℕ) = c j := by
        simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj
          have : (j : ℕ) ≠ (k : ℕ) := fun h => hkj (Fin.ext h.symm)
          simp [this]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [← hcoeff, hp0, Polynomial.coeff_zero]
    let b₀ := NumberField.integralBasis K45
    have hcard_idx : Fintype.card (Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers K45))
        = 5 := by
      rw [← Module.finrank_eq_card_basis b₀, h_finrank]
    let e_idx : Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers K45) ≃ Fin 5 :=
      Fintype.equivFinOfCardEq hcard_idx
    let b_int : Module.Basis (Fin 5) ℚ K45 := b₀.reindex e_idx
    let P : Matrix (Fin 5) (Fin 5) ℤ := fun i j =>
      ((NumberField.RingOfIntegers.basis K45).repr
        ((u : NumberField.RingOfIntegers K45) ^ (j : ℕ))) (e_idx.symm i)
    let P_Q : Matrix (Fin 5) (Fin 5) ℚ := P.map (algebraMap ℤ ℚ)
    have h_vecMul : b_u = Matrix.vecMul b_int (P_Q.map (algebraMap ℚ K45)) := by
      funext j
      have hsum := (b_int.sum_repr (b_u j)).symm
      rw [hsum, Matrix.vecMul, dotProduct]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Matrix.map_apply, Algebra.smul_def, mul_comm]
      congr 1
      simp only [P_Q, Matrix.map_apply]
      congr 1
      have hrepr : b_int.repr (b_u j) i = b₀.repr (b_u j) (e_idx.symm i) := by
        simp [b_int]
      rw [hrepr]
      have hbu_eq : b_u j = algebraMap (NumberField.RingOfIntegers K45) K45
          ((u : NumberField.RingOfIntegers K45) ^ (j : ℕ)) := by
        simp [b_u, x]
      rw [hbu_eq, NumberField.integralBasis_repr_apply]
    have hPQ_eq : P_Q.det = (P.det : ℚ) := (RingHom.map_det (algebraMap ℤ ℚ) P).symm
    have hP_det_ne : P.det ≠ 0 := by
      intro hdet0
      have hPQ_det0 : P_Q.det = 0 := by
        rw [hPQ_eq, hdet0, Int.cast_zero]
      rcases Matrix.exists_mulVec_eq_zero_iff.mpr hPQ_det0 with ⟨v, hv_ne, hv_mul⟩
      have hlin : ∑ j : Fin 5, v j • b_u j = 0 := by
        have h1 : ∀ j : Fin 5, b_u j = ∑ i : Fin 5, P_Q i j • b_int i := by
          intro j
          rw [congrFun h_vecMul j, Matrix.vecMul, dotProduct]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Matrix.map_apply, Algebra.smul_def, mul_comm]
        simp_rw [h1, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero (fun i _ => ?_)
        rw [← Finset.sum_smul]
        have hi := congrFun hv_mul i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
        have hi' : ∑ j : Fin 5, v j * P_Q i j = 0 := by
          simpa [mul_comm] using hi
        rw [hi', zero_smul]
      have hv0 : ∀ j : Fin 5, v j = 0 := Fintype.linearIndependent_iff.mp hli v hlin
      exact hv_ne (funext hv0)
    have hPQ_det_sq : (1 : ℚ) ≤ P_Q.det ^ 2 := by
      rw [hPQ_eq]
      have hZ1 : (1 : ℤ) ≤ P.det ^ 2 := by
        have hpos : (0 : ℤ) < P.det ^ 2 := sq_pos_of_ne_zero hP_det_ne
        omega
      exact_mod_cast hZ1
    have hdiscr_int : Algebra.discr ℚ b_int = (848569 : ℚ) := by
      have h1 : (b_int : Fin 5 → K45) = (b₀ : _ → K45) ∘ e_idx.symm := by
        funext i; simp [b_int]
      rw [h1, Algebra.discr_reindex ℚ b₀ e_idx, ← NumberField.coe_discr K45, h_discr]
      norm_num
    change (848569 : ℚ) ≤ Algebra.discr ℚ b_u
    rw [h_vecMul, Algebra.discr_of_matrix_vecMul b_int P_Q, hdiscr_int]
    exact le_mul_of_one_le_left (by norm_num) hPQ_det_sq
  let g : ℝ → ℝ := fun y =>
    1 + Real.exp (2 * y) + Real.exp (-(2 * y)) + Real.exp (4 * y) + Real.exp (-(4 * y))
  have h_exp_bound_s3 : ∀ x₀ x₁ x₂ : ℝ,
      x₀ + x₁ + x₂ = 0 →
      (848569 : ℝ) ≤ g x₀ * g (x₁ / 2) ^ 2 * g (x₂ / 2) ^ 2 →
      (529 : ℝ) / 400 < x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 := by
    clear h_discr h_real h_cplx h_hadamard hdegQ hfQ_ne h_finrank h_unit_discr
    intro x₀ x₁ x₂ hsum hbound
    by_contra hnot
    push Not at hnot
    have habs_coord : ∀ a b c : ℝ, a + b + c = 0 → a ^ 2 + b ^ 2 + c ^ 2 ≤ 529 / 400 →
        |a| ≤ 47 / 50 := by
      intro a b c habc hsq
      have hid : 3 * a ^ 2 = 2 * (a ^ 2 + b ^ 2 + c ^ 2) - (b - c) ^ 2 := by
        have ha : a = -(b + c) := by linarith only [habc]
        rw [ha]; ring
      have ha2 : a ^ 2 ≤ (47 / 50 : ℝ) ^ 2 := by
        nlinarith only [hid, hsq, sq_nonneg (b - c)]
      rw [abs_le]
      constructor <;> nlinarith only [ha2]
    have hx0 : |x₀| ≤ 47 / 50 := habs_coord x₀ x₁ x₂ hsum hnot
    have hx1 : |x₁| ≤ 47 / 50 :=
        habs_coord x₁ x₂ x₀ (by linarith only [hsum]) (by linarith only [hnot])
    have hx2 : |x₂| ≤ 47 / 50 :=
        habs_coord x₂ x₀ x₁ (by linarith only [hsum]) (by linarith only [hnot])
    have hx1h : |x₁ / 2| ≤ 47 / 100 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hx1]
    have hx2h : |x₂ / 2| ≤ 47 / 100 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hx2]
    have hcosh_mono : ∀ t T : ℝ, 0 ≤ t → t ≤ T →
        Real.exp t + Real.exp (-t) ≤ Real.exp T + Real.exp (-T) := by
      intro t T ht htT
      rw [Real.exp_neg, Real.exp_neg]
      set a := Real.exp t
      set b := Real.exp T
      have ha1 : 1 ≤ a := Real.one_le_exp ht
      have hab : a ≤ b := Real.exp_le_exp.mpr htT
      have ha0 : 0 < a := Real.exp_pos t
      have hb0 : 0 < b := Real.exp_pos T
      have hdiff : (b + b⁻¹) - (a + a⁻¹) = (b - a) * (a * b - 1) / (a * b) := by
        field_simp; ring
      have hab1 : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha1 (ha1.trans hab)
      have hnn : 0 ≤ (b - a) * (a * b - 1) / (a * b) :=
        div_nonneg (mul_nonneg (by linarith only [hab]) (by linarith only [hab1])) (mul_pos ha0
          hb0).le
      linarith only [hdiff, hnn]
    have hg_mono : ∀ y B : ℝ, |y| ≤ B → g y ≤ g B := by
      intro y B hyB
      have hg_abs : g y = g |y| := by
        rcases le_total 0 y with hy | hy
        · rw [abs_of_nonneg hy]
        · rw [abs_of_nonpos hy]
          simp only [g, mul_neg, neg_neg]
          ring
      rw [hg_abs]
      have h2 := hcosh_mono (2 * |y|) (2 * B) (by positivity) (by linarith only [hyB])
      have h4 := hcosh_mono (4 * |y|) (4 * B) (by positivity) (by linarith only [hyB])
      simp only [g]
      linarith only [h2, h4]
    have hg_pos : ∀ y : ℝ, 0 < g y := fun y => by
      simp only [g]; positivity
    have hprod_alg : ∀ a b c A B : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
        a ≤ A → b ≤ B → c ≤ B → a * b ^ 2 * c ^ 2 ≤ A * B ^ 4 := by
      intro a b c A B ha hb hc hA hB1 hB2
      have h1 : b ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hb hB1 2
      have h2 : c ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hc hB2 2
      calc a * b ^ 2 * c ^ 2 = a * (b ^ 2 * c ^ 2) := mul_assoc _ _ _
        _ ≤ A * (B ^ 2 * B ^ 2) := mul_le_mul hA (mul_le_mul h1 h2 (sq_nonneg c) (sq_nonneg B))
              (by positivity) (ha.trans hA)
        _ = A * B ^ 4 := by ring
    have hprod_le : g x₀ * g (x₁ / 2) ^ 2 * g (x₂ / 2) ^ 2 ≤
        g (47 / 50) * g (47 / 100) ^ 4 :=
      hprod_alg (g x₀) (g (x₁ / 2)) (g (x₂ / 2)) (g (47 / 50)) (g (47 / 100))
        (hg_pos _).le (hg_pos _).le (hg_pos _).le
        (hg_mono x₀ (47 / 50) hx0) (hg_mono (x₁ / 2) (47 / 100) hx1h)
        (hg_mono (x₂ / 2) (47 / 100) hx2h)
    have hexp_deg3 : ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        Real.exp r ≤ 1 + r + r ^ 2 / 2 + 2 / 9 * r ^ 3 := by
      intro r hr0 hr1
      have hbd := Real.exp_bound (x := r) (by rw [abs_of_nonneg hr0]; exact hr1) (n :=
          3) (by norm_num)
      have hsum3 : ∑ m ∈ Finset.range 3, r ^ m / (m.factorial : ℝ) = 1 + r + r ^ 2 / 2 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        have hf0 : Nat.factorial 0 = 1 := rfl
        have hf1 : Nat.factorial 1 = 1 := rfl
        have hf2 : Nat.factorial 2 = 2 := rfl
        rw [hf0, hf1, hf2]
        push_cast
        ring
      have hcoeff : ((Nat.succ 3 : ℕ) : ℝ) / ((Nat.factorial 3 : ℕ) * (3 : ℕ)) = 2 / 9 := by
        have h1 : Nat.succ 3 = 4 := rfl
        have h2 : Nat.factorial 3 = 6 := rfl
        rw [h1, h2]
        norm_num
      rw [abs_of_nonneg hr0, hsum3, hcoeff] at hbd
      have hle := (abs_le.mp hbd).2
      linarith only [hle]
    have hexp_neg_le : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ (t + 1)⁻¹ := by
      intro t ht
      rw [Real.exp_neg]
      exact inv_anti₀ (by linarith only [ht]) (Real.add_one_le_exp t)
    have he1 : Real.exp (47 / 50) ≤ 257 / 100 := by
      have h := hexp_deg3 (47 / 50) (by norm_num) (by norm_num)
      linarith only [h]
    have he2 : Real.exp (47 / 100) ≤ 161 / 100 := by
      have h := hexp_deg3 (47 / 100) (by norm_num) (by norm_num)
      linarith only [h]
    have hg1 : g (47 / 50) ≤ 518 / 10 := by
      have h2p : Real.exp (2 * (47 / 50 : ℝ)) ≤ (257 / 100 : ℝ) ^ 2 := by
        rw [show (2 : ℝ) * (47 / 50) = (2 : ℕ) * (47 / 50) by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le he1 2
      have h4p : Real.exp (4 * (47 / 50 : ℝ)) ≤ (257 / 100 : ℝ) ^ 4 := by
        rw [show (4 : ℝ) * (47 / 50) = (4 : ℕ) * (47 / 50) by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le he1 4
      have h2n : Real.exp (-(2 * (47 / 50 : ℝ))) ≤ (2 * (47 / 50 : ℝ) + 1)⁻¹ :=
        hexp_neg_le _ (by norm_num)
      have h4n : Real.exp (-(4 * (47 / 50 : ℝ))) ≤ (4 * (47 / 50 : ℝ) + 1)⁻¹ :=
        hexp_neg_le _ (by norm_num)
      simp only [g]
      have hnum : (1 : ℝ) + (257 / 100) ^ 2 + (2 * (47 / 50) + 1)⁻¹ +
          (257 / 100) ^ 4 + (4 * (47 / 50) + 1)⁻¹ ≤ 518 / 10 := by norm_num
      linarith only [h2p, h4p, h2n, h4n, hnum]
    have hg2 : g (47 / 100) ≤ 112 / 10 := by
      have h2p : Real.exp (2 * (47 / 100 : ℝ)) ≤ (161 / 100 : ℝ) ^ 2 := by
        rw [show (2 : ℝ) * (47 / 100) = (2 : ℕ) * (47 / 100) by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le he2 2
      have h4p : Real.exp (4 * (47 / 100 : ℝ)) ≤ (161 / 100 : ℝ) ^ 4 := by
        rw [show (4 : ℝ) * (47 / 100) = (4 : ℕ) * (47 / 100) by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le he2 4
      have h2n : Real.exp (-(2 * (47 / 100 : ℝ))) ≤ (2 * (47 / 100 : ℝ) + 1)⁻¹ :=
        hexp_neg_le _ (by norm_num)
      have h4n : Real.exp (-(4 * (47 / 100 : ℝ))) ≤ (4 * (47 / 100 : ℝ) + 1)⁻¹ :=
        hexp_neg_le _ (by norm_num)
      simp only [g]
      have hnum : (1 : ℝ) + (161 / 100) ^ 2 + (2 * (47 / 100) + 1)⁻¹ +
          (161 / 100) ^ 4 + (4 * (47 / 100) + 1)⁻¹ ≤ 112 / 10 := by norm_num
      linarith only [h2p, h4p, h2n, h4n, hnum]
    have hg2_4 : g (47 / 100) ^ 4 ≤ (112 / 10 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (hg_pos _).le hg2 4
    have hfinal : g (47 / 50) * g (47 / 100) ^ 4 ≤ (518 / 10 : ℝ) * (112 / 10) ^ 4 :=
      mul_le_mul hg1 hg2_4 (by positivity) (by norm_num)
    have hcontra : (518 / 10 : ℝ) * (112 / 10) ^ 4 < 848569 := by norm_num
    exact lt_irrefl (848569 : ℝ) (lt_of_le_of_lt (hbound.trans (hprod_le.trans hfinal)) hcontra)
  have h_lagrange : ∀ (v₁ v₂ : Fin 3 → ℝ) (c : ℝ),
      v₁ 0 + v₁ 1 + v₁ 2 = 0 →
      v₂ 0 + v₂ 1 + v₂ 2 = 0 →
      0 < c →
      0 < |v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0| →
      (∀ n₁ n₂ : ℤ, (n₁ ≠ 0 ∨ n₂ ≠ 0) →
        c ≤ (n₁ * v₁ 0 + n₂ * v₂ 0) ^ 2 + (n₁ * v₁ 1 + n₂ * v₂ 1) ^ 2 +
            (n₁ * v₁ 2 + n₂ * v₂ 2) ^ 2) →
      c / 2 ≤ |v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0| := by
    clear h_discr h_real h_cplx h_hadamard hdegQ hfQ_ne h_finrank h_unit_discr g h_exp_bound_s3
    intro v₁ v₂ c hv1 hv2 hc hD hmin
    have h_prim_min : ∃ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) ∧ Int.gcd p q = 1 ∧
        ∀ n₁ n₂ : ℤ, (n₁ ≠ 0 ∨ n₂ ≠ 0) →
          (p * v₁ 0 + q * v₂ 0) ^ 2 + (p * v₁ 1 + q * v₂ 1) ^ 2 + (p * v₁ 2 + q * v₂ 2) ^ 2 ≤
          (n₁ * v₁ 0 + n₂ * v₂ 0) ^ 2 + (n₁ * v₁ 1 + n₂ * v₂ 1) ^ 2 + (n₁ * v₁ 2 +
            n₂ * v₂ 2) ^ 2 := by
      have hlag2d : ∀ x₀ x₁ y₀ y₁ : ℝ,
          (x₀ * y₁ - x₁ * y₀) ^ 2 ≤ (x₀ ^ 2 + x₁ ^ 2) * (y₀ ^ 2 + y₁ ^ 2) := by
        intro x₀ x₁ y₀ y₁
        nlinarith only [sq_nonneg (x₀ * y₀ + x₁ * y₁)]
      set D : ℝ := |v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0|
      have hD2_eq : D ^ 2 = (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) ^ 2 := sq_abs _
      have hD2_pos : 0 < D ^ 2 := sq_pos_of_pos hD
      let Q : ℤ → ℤ → ℝ := fun n₁ n₂ =>
        (n₁ * v₁ 0 + n₂ * v₂ 0) ^ 2 + (n₁ * v₁ 1 + n₂ * v₂ 1) ^ 2 + (n₁ * v₁ 2 + n₂ * v₂ 2) ^ 2
      set M₂ : ℝ := Q 1 0
      have hM2_pos : 0 < M₂ := lt_of_lt_of_le hc (hmin 1 0 (Or.inl one_ne_zero))
      have hcramer : ∀ n₁ n₂ : ℤ, Q n₁ n₂ ≤ M₂ →
          (n₁ : ℝ) ^ 2 * D ^ 2 ≤ M₂ * Q 0 1 ∧ (n₂ : ℝ) ^ 2 * D ^ 2 ≤ M₂ * M₂ := by
        intro n₁ n₂ hQ
        set w₀ : ℝ := n₁ * v₁ 0 + n₂ * v₂ 0
        set w₁ : ℝ := n₁ * v₁ 1 + n₂ * v₂ 1
        have hw01 : w₀ ^ 2 + w₁ ^ 2 ≤ M₂ := by
          have : w₀ ^ 2 + w₁ ^ 2 ≤ Q n₁ n₂ := by
            simp only [Q, w₀, w₁]; linarith only [sq_nonneg ((n₁ : ℝ) * v₁ 2 + (n₂ : ℝ) * v₂ 2)]
          exact this.trans hQ
        have hQ01 : v₂ 0 ^ 2 + v₂ 1 ^ 2 ≤ Q 0 1 := by
          simp only [Q, Int.cast_zero, zero_mul, zero_add, Int.cast_one, one_mul]
          linarith only [sq_nonneg (v₂ 2)]
        have hQ10 : v₁ 0 ^ 2 + v₁ 1 ^ 2 ≤ M₂ := by
          simp only [M₂, Q, Int.cast_zero, zero_mul, add_zero, Int.cast_one, one_mul]
          linarith only [sq_nonneg (v₁ 2)]
        constructor
        · have hid1 : (n₁ : ℝ) * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) = w₀ * v₂ 1 - w₁ * v₂ 0 := by
            simp only [w₀, w₁]; ring
          have hstep1 : (n₁ : ℝ) ^ 2 * D ^ 2 ≤ (w₀ ^ 2 + w₁ ^ 2) * (v₂ 0 ^ 2 + v₂ 1 ^ 2) := by
            rw [hD2_eq, ← mul_pow, hid1]; exact hlag2d w₀ w₁ (v₂ 0) (v₂ 1)
          exact hstep1.trans (mul_le_mul hw01 hQ01 (by positivity) hM2_pos.le)
        · have hid2 : (n₂ : ℝ) * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) = v₁ 0 * w₁ - v₁ 1 * w₀ := by
            simp only [w₀, w₁]; ring
          have hstep1 : (n₂ : ℝ) ^ 2 * D ^ 2 ≤ (v₁ 0 ^ 2 + v₁ 1 ^ 2) * (w₀ ^ 2 + w₁ ^ 2) := by
            rw [hD2_eq, ← mul_pow, hid2]; exact hlag2d (v₁ 0) (v₁ 1) w₀ w₁
          exact hstep1.trans (mul_le_mul hQ10 hw01 (by positivity) hM2_pos.le)
      obtain ⟨B, hB⟩ := exists_nat_gt (max (1 : ℝ) (max (M₂ * Q 0 1 / D ^ 2) (M₂ * M₂ / D ^ 2)))
      have hB1 : (1 : ℝ) < (B : ℝ) := lt_of_le_of_lt (le_max_left _ _) hB
      have hB_ge1 : (1 : ℤ) ≤ (B : ℤ) := by
        have : (1 : ℝ) ≤ (B : ℝ) := hB1.le
        exact_mod_cast this
      have hB_sq : (B : ℝ) ≤ (B : ℝ) ^ 2 := by nlinarith only [hB1]
      let I : Finset ℤ := Finset.Icc (-(B : ℤ)) (B : ℤ)
      let S : Finset (ℤ × ℤ) := (I ×ˢ I).erase (0, 0)
      have h10_mem : ((1 : ℤ), (0 : ℤ)) ∈ S := by
        rw [Finset.mem_erase, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        refine ⟨by decide, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      obtain ⟨⟨p, q⟩, hpq_mem, hpq_min⟩ :=
        Finset.exists_min_image S (fun pq => Q pq.1 pq.2) ⟨(1, 0), h10_mem⟩
      have hpq_ne : p ≠ 0 ∨ q ≠ 0 := by
        have hne : (p, q) ≠ (0, 0) := (Finset.mem_erase.mp hpq_mem).1
        by_contra h
        push Not at h
        exact hne (Prod.ext h.1 h.2)
      have hglobal : ∀ n₁ n₂ : ℤ, (n₁ ≠ 0 ∨ n₂ ≠ 0) → Q p q ≤ Q n₁ n₂ := by
        intro n₁ n₂ hne
        by_cases hQ : Q n₁ n₂ ≤ M₂
        · have ⟨h1, h2⟩ := hcramer n₁ n₂ hQ
          have h1' : (n₁ : ℝ) ^ 2 < (B : ℝ) ^ 2 := by
            have hd1 : (n₁ : ℝ) ^ 2 ≤ M₂ * Q 0 1 / D ^ 2 := (le_div_iff₀ hD2_pos).mpr h1
            have hb1 : M₂ * Q 0 1 / D ^ 2 < (B : ℝ) :=
              lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hB
            exact lt_of_le_of_lt hd1 (lt_of_lt_of_le hb1 hB_sq)
          have h2' : (n₂ : ℝ) ^ 2 < (B : ℝ) ^ 2 := by
            have hd2 : (n₂ : ℝ) ^ 2 ≤ M₂ * M₂ / D ^ 2 := (le_div_iff₀ hD2_pos).mpr h2
            have hb2 : M₂ * M₂ / D ^ 2 < (B : ℝ) :=
              lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hB
            exact lt_of_le_of_lt hd2 (lt_of_lt_of_le hb2 hB_sq)
          have hn1_bd : -(B : ℤ) ≤ n₁ ∧ n₁ ≤ (B : ℤ) := by
            have hr : -(B : ℝ) < (n₁ : ℝ) ∧ (n₁ : ℝ) < (B : ℝ) := by
              constructor <;> nlinarith only [h1', hB1]
            exact ⟨by exact_mod_cast hr.1.le, by exact_mod_cast hr.2.le⟩
          have hn2_bd : -(B : ℤ) ≤ n₂ ∧ n₂ ≤ (B : ℤ) := by
            have hr : -(B : ℝ) < (n₂ : ℝ) ∧ (n₂ : ℝ) < (B : ℝ) := by
              constructor <;> nlinarith only [h2', hB1]
            exact ⟨by exact_mod_cast hr.1.le, by exact_mod_cast hr.2.le⟩
          have hmem : (n₁, n₂) ∈ S := by
            rw [Finset.mem_erase, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
            refine ⟨fun h => ?_, hn1_bd, hn2_bd⟩
            rcases hne with h1 | h2
            · exact h1 (congrArg Prod.fst h)
            · exact h2 (congrArg Prod.snd h)
          exact hpq_min (n₁, n₂) hmem
        · push Not at hQ
          exact (hpq_min (1, 0) h10_mem).trans hQ.le
      let d : ℕ := Int.gcd p q
      have hd_pos : 0 < d := by
        rcases Nat.eq_zero_or_pos d with hd0 | hdpos
        · exfalso
          have ⟨hp0, hq0⟩ := Int.gcd_eq_zero_iff.mp hd0
          rcases hpq_ne with h | h <;> exact h (by assumption)
        · exact hdpos
      rcases Int.gcd_dvd_left p q with ⟨p', hp'⟩
      rcases Int.gcd_dvd_right p q with ⟨q', hq'⟩
      have hpq'_ne : p' ≠ 0 ∨ q' ≠ 0 := by
        by_contra h
        push Not at h
        rcases hpq_ne with hp0 | hq0
        · exact hp0 (by rw [hp', h.1, mul_zero])
        · exact hq0 (by rw [hq', h.2, mul_zero])
      have hd_eq1 : d = 1 := by
        have hp1 : p = (d : ℤ) * p' := hp'
        have hq1 : q = (d : ℤ) * q' := hq'
        have hQ_scale : Q p q = (d : ℝ) ^ 2 * Q p' q' := by
          simp only [Q]
          rw [hp1, hq1]
          push_cast
          ring
        have hmin' : Q p q ≤ Q p' q' := hglobal p' q' hpq'_ne
        have hQpq_pos : 0 < Q p q := lt_of_lt_of_le hc (hmin p q hpq_ne)
        have hd2_le : (d : ℝ) ^ 2 ≤ 1 := by
          have hle : (d : ℝ) ^ 2 * Q p q ≤ 1 * Q p q := by
            calc (d : ℝ) ^ 2 * Q p q ≤ (d : ℝ) ^ 2 * Q p' q' :=
                  mul_le_mul_of_nonneg_left hmin' (sq_nonneg _)
              _ = Q p q := hQ_scale.symm
              _ = 1 * Q p q := (one_mul _).symm
          exact le_of_mul_le_mul_right hle hQpq_pos
        have hd_le1 : d ≤ 1 := by
          by_contra hge
          have h2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 ≤ d by omega)
          nlinarith only [hd2_le, h2]
        omega
      exact ⟨p, q, hpq_ne, hd_eq1, hglobal⟩
    obtain ⟨p, q, hpq_ne, hd_eq1, hglobal⟩ := h_prim_min
    have hhyper_alg : ∀ a0 a1 b0 b1 : ℝ,
        (a0 ^ 2 + a1 ^ 2 + (-(a0 + a1)) ^ 2) * (b0 ^ 2 + b1 ^ 2 + (-(b0 + b1)) ^ 2) -
          (a0 * b0 + a1 * b1 + (-(a0 + a1)) * (-(b0 + b1))) ^ 2 =
        3 * (a0 * b1 - a1 * b0) ^ 2 := by
      intro a0 a1 b0 b1; ring
    have hfinish_alg : ∀ c0 A0 B0 ip0 D0 : ℝ,
        0 < c0 → 0 < D0 → c0 ≤ A0 → A0 ≤ B0 → ip0 ^ 2 ≤ A0 ^ 2 / 4 →
        3 * D0 ^ 2 = A0 * B0 - ip0 ^ 2 → c0 / 2 ≤ D0 := by
      intro c0 A0 B0 ip0 D0 hc0 hD0 hcA hAB hip h3D
      have h1 : 3 / 4 * A0 ^ 2 ≤ 3 * D0 ^ 2 := by nlinarith only [h3D, hAB, hip, hc0, hcA]
      have h2 : c0 ^ 2 ≤ A0 ^ 2 := by nlinarith only [hcA, hc0]
      have h3 : (c0 / 2) ^ 2 ≤ D0 ^ 2 := by linarith only [h1, h2]
      nlinarith only [h3, hD0, hc0]
    let s : ℤ := p.gcdA q
    let r : ℤ := -(p.gcdB q)
    have hbez : p * s - q * r = 1 := by
      have h := Int.gcd_eq_gcd_ab p q
      have hd1z : (Int.gcd p q : ℤ) = 1 := by exact_mod_cast hd_eq1
      rw [hd1z] at h
      simp only [s, r]
      linarith only [h]
    set a0 : ℝ := (p : ℝ) * v₁ 0 + (q : ℝ) * v₂ 0
    set a1 : ℝ := (p : ℝ) * v₁ 1 + (q : ℝ) * v₂ 1
    set a2 : ℝ := (p : ℝ) * v₁ 2 + (q : ℝ) * v₂ 2
    set b00 : ℝ := (r : ℝ) * v₁ 0 + (s : ℝ) * v₂ 0
    set b01 : ℝ := (r : ℝ) * v₁ 1 + (s : ℝ) * v₂ 1
    set b02 : ℝ := (r : ℝ) * v₁ 2 + (s : ℝ) * v₂ 2
    set A : ℝ := a0 ^ 2 + a1 ^ 2 + a2 ^ 2
    have hA_ge : c ≤ A := hmin p q hpq_ne
    have hA_pos : 0 < A := lt_of_lt_of_le hc hA_ge
    set τ : ℝ := (a0 * b00 + a1 * b01 + a2 * b02) / A
    let k : ℤ := ⌊τ + 1 / 2⌋
    set b0 : ℝ := b00 - (k : ℝ) * a0
    set b1 : ℝ := b01 - (k : ℝ) * a1
    set b2 : ℝ := b02 - (k : ℝ) * a2
    set B_sq : ℝ := b0 ^ 2 + b1 ^ 2 + b2 ^ 2
    have ha2 : a2 = -(a0 + a1) := by
      have : a0 + a1 + a2 = 0 := by
        simp only [a0, a1, a2]; linear_combination (p : ℝ) * hv1 + (q : ℝ) * hv2
      linarith only [this]
    have hb2 : b2 = -(b0 + b1) := by
      have hb0sum : b00 + b01 + b02 = 0 := by
        simp only [b00, b01, b02]; linear_combination (r : ℝ) * hv1 + (s : ℝ) * hv2
      have hasum : a0 + a1 + a2 = 0 := by linarith only [ha2]
      have : b0 + b1 + b2 = 0 := by
        simp only [b0, b1, b2]; linear_combination hb0sum - (k : ℝ) * hasum
      linarith only [this]
    have hdet_ab : a0 * b1 - a1 * b0 = v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 := by
      have hstep1 : a0 * b1 - a1 * b0 = a0 * b01 - a1 * b00 := by
        simp only [b0, b1]; ring
      have hbezR : (p : ℝ) * (s : ℝ) - (q : ℝ) * (r : ℝ) = 1 := by exact_mod_cast hbez
      have hstep2 : a0 * b01 - a1 * b00 =
          ((p : ℝ) * (s : ℝ) - (q : ℝ) * (r : ℝ)) * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) := by
        simp only [a0, a1, b00, b01]; ring
      rw [hstep1, hstep2, hbezR, one_mul]
    have hB_ge_A : A ≤ B_sq := by
      have hne_rk : r - k * p ≠ 0 ∨ s - k * q ≠ 0 := by
        by_contra h
        push Not at h
        have h1 : p * (s - k * q) - q * (r - k * p) = 0 := by rw [h.1, h.2]; ring
        have h2 : p * s - q * r = 0 := by linarith only [h1]
        omega
      have hB_eq : B_sq =
          ((r - k * p : ℤ) * v₁ 0 + (s - k * q : ℤ) * v₂ 0) ^ 2 +
          ((r - k * p : ℤ) * v₁ 1 + (s - k * q : ℤ) * v₂ 1) ^ 2 +
          ((r - k * p : ℤ) * v₁ 2 + (s - k * q : ℤ) * v₂ 2) ^ 2 := by
        simp only [B_sq, b0, b1, b2, b00, b01, b02, a0, a1, a2]
        push_cast
        ring
      rw [hB_eq]
      exact hglobal (r - k * p) (s - k * q) hne_rk
    set ip : ℝ := a0 * b0 + a1 * b1 + a2 * b2
    have hip_eq : ip = (τ - (k : ℝ)) * A := by
      have hτA : τ * A = a0 * b00 + a1 * b01 + a2 * b02 := div_mul_cancel₀ _ hA_pos.ne'
      have hsub : ip = (a0 * b00 + a1 * b01 + a2 * b02) - (k : ℝ) * A := by
        simp only [ip, b0, b1, b2, A]; ring
      rw [hsub, ← hτA]; ring
    have htk_le : (τ - (k : ℝ)) ^ 2 ≤ 1 / 4 := by
      have h1 : (k : ℝ) ≤ τ + 1 / 2 := Int.floor_le (τ + 1 / 2)
      have h2 : τ + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (τ + 1 / 2)
      nlinarith only [h1, h2]
    have hip_sq : ip ^ 2 ≤ A ^ 2 / 4 := by
      rw [hip_eq, mul_pow]
      calc (τ - (k : ℝ)) ^ 2 * A ^ 2 ≤ (1 / 4 : ℝ) * A ^ 2 :=
            mul_le_mul_of_nonneg_right htk_le (sq_nonneg A)
        _ = A ^ 2 / 4 := by rw [one_div, inv_mul_eq_div]
    have h3D2 : 3 * |v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0| ^ 2 = A * B_sq - ip ^ 2 := by
      have hid := hhyper_alg a0 a1 b0 b1
      rw [← ha2, ← hb2] at hid
      rw [sq_abs, ← hdet_ab, ← hid]
    exact hfinish_alg c A B_sq ip |v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0| hc hD hA_ge hB_ge_A hip_sq h3D2
  clear h_discr hdegQ hfQ_ne
  have h_real_card : Fintype.card {w : NumberField.InfinitePlace K45 // w.IsReal} = 1 := h_real
  have h_cplx_card : Fintype.card {w : NumberField.InfinitePlace K45 // w.IsComplex} = 2 := h_cplx
  obtain ⟨⟨w₀, hw₀⟩, _⟩ := Fintype.card_eq_one_iff.mp h_real_card
  let e_cplx : {w : NumberField.InfinitePlace K45 // w.IsComplex} ≃ Fin 2 :=
    Fintype.equivFinOfCardEq h_cplx_card
  let w₁ : NumberField.InfinitePlace K45 := (e_cplx.symm 0).1
  let w₂ : NumberField.InfinitePlace K45 := (e_cplx.symm 1).1
  have hw₁ : w₁.IsComplex := (e_cplx.symm 0).2
  have hw₂ : w₂.IsComplex := (e_cplx.symm 1).2
  have hw₁₂ : w₁ ≠ w₂ := by
    intro h
    have hsub : e_cplx.symm 0 = e_cplx.symm 1 := Subtype.ext h
    have h01 : (0 : Fin 2) = 1 := e_cplx.symm.injective hsub
    exact absurd h01 (by decide)
  have hw₀₁ : w₀ ≠ w₁ := by
    intro h
    rw [h] at hw₀
    exact (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr hw₁) hw₀
  have hw₀₂ : w₀ ≠ w₂ := by
    intro h
    rw [h] at hw₀
    exact (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr hw₂) hw₀
  have hmult₀ : w₀.mult = 1 := NumberField.InfinitePlace.mult_isReal ⟨w₀, hw₀⟩
  have hmult₁ : w₁.mult = 2 := NumberField.InfinitePlace.mult_isComplex ⟨w₁, hw₁⟩
  have hmult₂ : w₂.mult = 2 := NumberField.InfinitePlace.mult_isComplex ⟨w₂, hw₂⟩
  have hcard_places : Fintype.card (NumberField.InfinitePlace K45) = 3 := by
    rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, h_real, h_cplx]
  have huniv_places : (Finset.univ : Finset (NumberField.InfinitePlace K45)) = {w₀, w₁, w₂} := by
    symm
    apply Finset.eq_univ_of_card
    rw [hcard_places, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simp [hw₁₂]
    · simp [hw₀₁, hw₀₂]
  let φ : Fin 5 → (K45 →+* ℂ) :=
    ![w₀.embedding, w₁.embedding, NumberField.ComplexEmbedding.conjugate w₁.embedding,
      w₂.embedding, NumberField.ComplexEmbedding.conjugate w₂.embedding]
  have hmk_conj : ∀ w : NumberField.InfinitePlace K45,
      NumberField.InfinitePlace.mk (NumberField.ComplexEmbedding.conjugate w.embedding) = w := by
    intro w
    exact (NumberField.InfinitePlace.mk_eq_iff.mpr (Or.inr rfl)).symm.trans
      (NumberField.InfinitePlace.mk_embedding w)
  have hconj_ne₁ : NumberField.ComplexEmbedding.conjugate w₁.embedding ≠ w₁.embedding := by
    intro h
    exact (NumberField.InfinitePlace.isComplex_iff.mp hw₁)
      (NumberField.ComplexEmbedding.isReal_iff.mpr h)
  have hconj_ne₂ : NumberField.ComplexEmbedding.conjugate w₂.embedding ≠ w₂.embedding := by
    intro h
    exact (NumberField.InfinitePlace.isComplex_iff.mp hw₂)
      (NumberField.ComplexEmbedding.isReal_iff.mpr h)
  have hmk_φ : ∀ i : Fin 5, NumberField.InfinitePlace.mk (φ i) = ![w₀, w₁, w₁, w₂, w₂] i := by
    intro i
    fin_cases i <;>
      simp [φ, NumberField.InfinitePlace.mk_embedding, hmk_conj]
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    have hmk : (![w₀, w₁, w₁, w₂, w₂] : Fin 5 → _) i = ![w₀, w₁, w₁, w₂, w₂] j := by
      rw [← hmk_φ i, ← hmk_φ j, hij]
    fin_cases i <;> fin_cases j
    all_goals dsimp only [φ] at hij hmk ⊢
    all_goals first
      | rfl
      | exact absurd hmk hw₀₁
      | exact absurd hmk hw₀₁.symm
      | exact absurd hmk hw₀₂
      | exact absurd hmk hw₀₂.symm
      | exact absurd hmk hw₁₂
      | exact absurd hmk hw₁₂.symm
      | exact absurd hij hconj_ne₁.symm
      | exact absurd hij hconj_ne₁
      | exact absurd hij hconj_ne₂.symm
      | exact absurd hij hconj_ne₂
  have hcard_emb : Fintype.card (K45 →+* ℂ) = 5 := by
    rw [NumberField.Embeddings.card K45 ℂ, h_finrank]
  let e_ring : Fin 5 ≃ (K45 →+* ℂ) :=
    Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨hφ_inj, by rw [Fintype.card_fin, hcard_emb]⟩)
  let e_alg : (K45 →+* ℂ) ≃ (K45 →ₐ[ℚ] ℂ) :=
    { toFun := RingHom.toRatAlgHom
      invFun := AlgHom.toRingHom
      left_inv := fun _ => rfl
      right_inv := fun _ => AlgHom.ext (fun _ => rfl) }
  let e : Fin 5 ≃ (K45 →ₐ[ℚ] ℂ) := e_ring.trans e_alg
  have he_norm0 : ∀ z : K45, ‖e 0 z‖ = w₀ z := fun z => by
    change ‖w₀.embedding z‖ = w₀ z
    exact NumberField.InfinitePlace.norm_embedding_eq w₀ z
  have he_norm1 : ∀ z : K45, ‖e 1 z‖ = w₁ z := fun z => by
    change ‖w₁.embedding z‖ = w₁ z
    exact NumberField.InfinitePlace.norm_embedding_eq w₁ z
  have he_norm2 : ∀ z : K45, ‖e 2 z‖ = w₁ z := fun z => by
    change ‖(NumberField.ComplexEmbedding.conjugate w₁.embedding) z‖ = w₁ z
    rw [NumberField.ComplexEmbedding.conjugate_coe_eq, Complex.norm_conj,
      NumberField.InfinitePlace.norm_embedding_eq]
  have he_norm3 : ∀ z : K45, ‖e 3 z‖ = w₂ z := fun z => by
    change ‖w₂.embedding z‖ = w₂ z
    exact NumberField.InfinitePlace.norm_embedding_eq w₂ z
  have he_norm4 : ∀ z : K45, ‖e 4 z‖ = w₂ z := fun z => by
    change ‖(NumberField.ComplexEmbedding.conjugate w₂.embedding) z‖ = w₂ z
    rw [NumberField.ComplexEmbedding.conjugate_coe_eq, Complex.norm_conj,
      NumberField.InfinitePlace.norm_embedding_eq]
  let toK : (NumberField.RingOfIntegers K45)ˣ → K45 := fun u =>
    algebraMap (NumberField.RingOfIntegers K45) K45 (u : NumberField.RingOfIntegers K45)
  have htoK_ne : ∀ u : (NumberField.RingOfIntegers K45)ˣ, toK u ≠ 0 := by
    intro u h0
    have h1 : (u : NumberField.RingOfIntegers K45) = 0 :=
      Subtype.val_injective (by simp only [toK] at h0; exact h0)
    exact Units.ne_zero u h1
  have htoK_mul : ∀ u v : (NumberField.RingOfIntegers K45)ˣ, toK (u * v) = toK u * toK v := by
    intro u v; simp [toK]
  have htoK_zpow : ∀ (u : (NumberField.RingOfIntegers K45)ˣ) (n : ℤ),
      toK (u ^ n) = (toK u) ^ n := by
    intro u n
    let hhom : (NumberField.RingOfIntegers K45)ˣ →* K45ˣ :=
      Units.map (algebraMap (NumberField.RingOfIntegers K45) K45).toMonoidHom
    have h := congrArg Units.val (map_zpow hhom u n)
    simpa only [toK, hhom, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      Units.val_zpow_eq_zpow_val] using h
  let L : (NumberField.RingOfIntegers K45)ˣ → (Fin 3 → ℝ) := fun u j =>
    match j with
    | 0 => Real.log (w₀ (toK u))
    | 1 => 2 * Real.log (w₁ (toK u))
    | 2 => 2 * Real.log (w₂ (toK u))
  have hL_sum : ∀ u : (NumberField.RingOfIntegers K45)ˣ, L u 0 + L u 1 + L u 2 = 0 := by
    intro u
    have hne := htoK_ne u
    have hp0 : 0 < w₀ (toK u) := NumberField.InfinitePlace.pos_iff.mpr hne
    have hp1 : 0 < w₁ (toK u) := NumberField.InfinitePlace.pos_iff.mpr hne
    have hp2 : 0 < w₂ (toK u) := NumberField.InfinitePlace.pos_iff.mpr hne
    have hprod := NumberField.InfinitePlace.prod_eq_abs_norm (toK u)
    rw [huniv_places, Finset.prod_insert (by simp [hw₀₁, hw₀₂]),
      Finset.prod_insert (by simp [hw₁₂]), Finset.prod_singleton,
      hmult₀, hmult₁, hmult₂, pow_one, NumberField.Units.norm K45 u] at hprod
    have hlog := congrArg Real.log hprod
    rw [Rat.cast_one, Real.log_one,
      Real.log_mul hp0.ne' (mul_pos (sq_pos_of_pos hp1) (sq_pos_of_pos hp2)).ne',
      Real.log_mul (sq_pos_of_pos hp1).ne' (sq_pos_of_pos hp2).ne',
      Real.log_pow, Real.log_pow] at hlog
    change Real.log (w₀ (toK u)) + 2 * Real.log (w₁ (toK u)) + 2 * Real.log (w₂ (toK u)) = 0
    norm_num at hlog
    linarith only [hlog]
  have hL_lin : ∀ (u v : (NumberField.RingOfIntegers K45)ˣ) (n₁ n₂ : ℤ) (j : Fin 3),
      L (u ^ n₁ * v ^ n₂) j = (n₁ : ℝ) * L u j + (n₂ : ℝ) * L v j := by
    intro u v n₁ n₂ j
    have hu := htoK_ne u
    have hv := htoK_ne v
    have hlog_w : ∀ w : NumberField.InfinitePlace K45,
        Real.log (w (toK (u ^ n₁ * v ^ n₂))) =
          (n₁ : ℝ) * Real.log (w (toK u)) + (n₂ : ℝ) * Real.log (w (toK v)) := by
      intro w
      have hwu : w (toK u) ≠ 0 := (NumberField.InfinitePlace.pos_iff.mpr hu).ne'
      have hwv : w (toK v) ≠ 0 := (NumberField.InfinitePlace.pos_iff.mpr hv).ne'
      rw [htoK_mul, htoK_zpow, htoK_zpow, map_mul, map_zpow₀, map_zpow₀,
        Real.log_mul (zpow_ne_zero n₁ hwu) (zpow_ne_zero n₂ hwv),
        Real.log_zpow, Real.log_zpow]
    match j with
    | 0 => change Real.log (w₀ _) = _; rw [hlog_w]
    | 1 => change 2 * Real.log (w₁ _) = _; rw [hlog_w]; ring
    | 2 => change 2 * Real.log (w₂ _) = _; rw [hlog_w]; ring
  have hL_short : ∀ u : (NumberField.RingOfIntegers K45)ˣ,
      u ≠ 1 → u ≠ -1 →
      (529 : ℝ) / 400 < L u 0 ^ 2 + L u 1 ^ 2 + L u 2 ^ 2 := by
    intro u hu1 hum1
    set x : K45 := toK u
    have hx_ne : x ≠ 0 := htoK_ne u
    let b_u : Fin 5 → K45 := fun j => x ^ (j : ℕ)
    have hdiscr_ge : (848569 : ℚ) ≤ Algebra.discr ℚ b_u := h_unit_discr u hu1 hum1
    let V : Matrix (Fin 5) (Fin 5) ℂ := Algebra.embeddingsMatrixReindex ℚ ℂ b_u e
    have hV_det_sq : (algebraMap ℚ ℂ) (Algebra.discr ℚ b_u) = V.det ^ 2 :=
      Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b_u e
    have hV_norm_sq : (848569 : ℝ) ≤ ‖V.det‖ ^ 2 := by
      have hR : (848569 : ℝ) ≤ (Algebra.discr ℚ b_u : ℝ) := by exact_mod_cast hdiscr_ge
      have hnorm : ‖(algebraMap ℚ ℂ) (Algebra.discr ℚ b_u)‖ = |(Algebra.discr ℚ b_u : ℝ)| := by
        change ‖((Algebra.discr ℚ b_u : ℚ) : ℂ)‖ = _
        rw [Complex.norm_ratCast]
      have hnorm2 : ‖(algebraMap ℚ ℂ) (Algebra.discr ℚ b_u)‖ = ‖V.det‖ ^ 2 := by
        rw [hV_det_sq, norm_pow]
      linarith only [hR, hnorm, hnorm2, le_abs_self (Algebra.discr ℚ b_u : ℝ)]
    have he_ne : ∀ i : Fin 5, e i x ≠ 0 := fun i =>
      (map_ne_zero (e i)).mpr hx_ne
    let W : Matrix (Fin 5) (Fin 5) ℂ :=
      Matrix.diagonal (fun i : Fin 5 => (e i x) ^ (-2 : ℤ)) * V.transpose
    have hW_entry : ∀ i j : Fin 5, W i j = (e i x) ^ ((j : ℤ) - 2) := by
      intro i j
      simp only [W, Matrix.diagonal_mul, Matrix.transpose_apply]
      have hVji : V j i = e i (b_u j) := by
        change (Matrix.reindex (Equiv.refl (Fin 5)) e.symm
          (Algebra.embeddingsMatrix ℚ ℂ b_u)) j i = _
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
          Equiv.symm_symm, Algebra.embeddingsMatrix_apply]
      rw [hVji]
      simp only [b_u, map_pow]
      rw [← zpow_natCast (e i x) (j : ℕ), ← zpow_add₀ (he_ne i),
        show (-2 : ℤ) + (j : ℤ) = (j : ℤ) - 2 by omega]
    have hW_det_norm : ‖W.det‖ = ‖V.det‖ := by
      have hprod_emb : ∏ i : Fin 5, e i x = (algebraMap ℚ ℂ) (Algebra.norm ℚ x) := by
        rw [Algebra.norm_eq_prod_embeddings ℚ ℂ x]
        exact Equiv.prod_comp e (fun σ : K45 →ₐ[ℚ] ℂ => σ x)
      have hprod_norm : ‖∏ i : Fin 5, e i x‖ = 1 := by
        rw [hprod_emb]
        change ‖((Algebra.norm ℚ x : ℚ) : ℂ)‖ = 1
        rw [Complex.norm_ratCast]
        have hnu := NumberField.Units.norm K45 u
        exact_mod_cast hnu
      have hdiag_norm : ‖∏ i : Fin 5, (e i x) ^ (-2 : ℤ)‖ = 1 := by
        rw [Finset.prod_zpow, norm_zpow, hprod_norm, one_zpow]
      rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose, norm_mul, hdiag_norm, one_mul]
    have hhad := h_hadamard W
    rw [hW_det_norm] at hhad
    have hrow_sum : ∀ i : Fin 5,
        ∑ j : Fin 5, ‖W i j‖ ^ 2 = g (Real.log ‖e i x‖) := by
      intro i
      set y := Real.log ‖e i x‖
      have hpos : 0 < ‖e i x‖ := norm_pos_iff.mpr (he_ne i)
      have hexp_y : Real.exp y = ‖e i x‖ := Real.exp_log hpos
      have hexp_zpow : ∀ z : ℤ, (Real.exp y ^ z) ^ 2 = Real.exp (2 * (z : ℝ) * y) := by
        intro z
        cases z with
        | ofNat n =>
          rw [Int.ofNat_eq_natCast, zpow_natCast, ← pow_mul, ← Real.exp_nat_mul]
          congr 1; push_cast; ring
        | negSucc n =>
          rw [zpow_negSucc, inv_pow, ← pow_mul, ← Real.exp_nat_mul, ← Real.exp_neg]
          congr 1; push_cast; ring
      have hterm : ∀ j : Fin 5, ‖W i j‖ ^ 2 = Real.exp (2 * ((j : ℤ) - 2 : ℝ) * y) := by
        intro j
        rw [hW_entry i j, norm_zpow, ← hexp_y, hexp_zpow]
        push_cast
        rfl
      simp_rw [hterm]
      rw [Fin.sum_univ_five]
      have hv0 : ((0 : Fin 5) : ℕ) = 0 := rfl
      have hv1 : ((1 : Fin 5) : ℕ) = 1 := rfl
      have hv2 : ((2 : Fin 5) : ℕ) = 2 := rfl
      have hv3 : ((3 : Fin 5) : ℕ) = 3 := rfl
      have hv4 : ((4 : Fin 5) : ℕ) = 4 := rfl
      rw [hv0, hv1, hv2, hv3, hv4]
      push_cast
      have h0 : 2 * ((0 : ℝ) - 2) * y = -(4 * y) := by ring
      have h1 : 2 * ((1 : ℝ) - 2) * y = -(2 * y) := by ring
      have h2 : 2 * ((2 : ℝ) - 2) * y = 0 := by ring
      have h3 : 2 * ((3 : ℝ) - 2) * y = 2 * y := by ring
      have h4 : 2 * ((4 : ℝ) - 2) * y = 4 * y := by ring
      rw [h0, h1, h2, h3, h4, Real.exp_zero]
      simp only [g]
      ring
    have hmul5 : ∀ a b c : ℝ, a * b * b * c * c = a * b ^ 2 * c ^ 2 := by
      intro a b c; ring
    have hprod_g : (∏ i : Fin 5, ∑ j : Fin 5, ‖W i j‖ ^ 2) =
        g (L u 0) * g (L u 1 / 2) ^ 2 * g (L u 2 / 2) ^ 2 := by
      simp_rw [hrow_sum]
      rw [Fin.prod_univ_five, he_norm0, he_norm1, he_norm2, he_norm3, he_norm4]
      change g (Real.log (w₀ x)) * g (Real.log (w₁ x)) * g (Real.log (w₁ x)) *
        g (Real.log (w₂ x)) * g (Real.log (w₂ x)) =
        g (Real.log (w₀ x)) * g (2 * Real.log (w₁ x) / 2) ^ 2 *
        g (2 * Real.log (w₂ x) / 2) ^ 2
      have h1 : 2 * Real.log (w₁ x) / 2 = Real.log (w₁ x) := by ring
      have h2 : 2 * Real.log (w₂ x) / 2 = Real.log (w₂ x) := by ring
      rw [h1, h2]
      exact hmul5 _ _ _
    have hg_bound : (848569 : ℝ) ≤ g (L u 0) * g (L u 1 / 2) ^ 2 * g (L u 2 / 2) ^ 2 :=
      hV_norm_sq.trans (hhad.trans_eq hprod_g)
    exact h_exp_bound_s3 (L u 0) (L u 1) (L u 2) (hL_sum u) hg_bound
  have h_rk : NumberField.Units.rank K45 = 2 := by
    rw [NumberField.Units.rank, NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      h_real, h_cplx]
  let f₀ : (NumberField.RingOfIntegers K45)ˣ :=
    NumberField.Units.fundSystem K45 ((0 : Fin 2).cast h_rk.symm)
  let f₁ : (NumberField.RingOfIntegers K45)ˣ :=
    NumberField.Units.fundSystem K45 ((1 : Fin 2).cast h_rk.symm)
  let v₁ : Fin 3 → ℝ := L f₀
  let v₂ : Fin 3 → ℝ := L f₁
  have h_ne_w2 : ∀ w : {w : NumberField.InfinitePlace K45 // w ≠ w₂}, w.1 = w₀ ∨ w.1 = w₁ := by
    rintro ⟨w, hw⟩
    have hmem : w ∈ ({w₀, w₁, w₂} : Finset (NumberField.InfinitePlace K45)) := by
      rw [← huniv_places]; exact Finset.mem_univ w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hw
  let e_fin2 : {w : NumberField.InfinitePlace K45 // w ≠ w₂} ≃ Fin 2 :=
    { toFun := fun w => if w.1 = w₀ then 0 else 1
      invFun := fun i => if i = 0 then ⟨w₀, hw₀₂⟩ else ⟨w₁, hw₁₂⟩
      left_inv := fun w => by
        rcases h_ne_w2 w with h0 | h1
        · ext; simp [h0]
        · ext; simp [h1, hw₀₁.symm]
      right_inv := fun i => by
        fin_cases i
        · simp
        · simp [hw₀₁.symm] }
  let e_w : {w : NumberField.InfinitePlace K45 // w ≠ w₂} ≃ Fin (NumberField.Units.rank K45) :=
    e_fin2.trans (finCongr h_rk.symm)
  have hreg_eq : NumberField.Units.regulator K45 = |v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0| := by
    rw [NumberField.Units.regulator_eq_det K45 w₂ e_w]
    let M : Matrix {w : NumberField.InfinitePlace K45 // w ≠ w₂}
        {w : NumberField.InfinitePlace K45 // w ≠ w₂} ℝ :=
      Matrix.of fun i w =>
        (w.1.mult : ℝ) * Real.log (w.1 (toK (NumberField.Units.fundSystem K45 (e_w i))))
    have hdet : M.det = (Matrix.reindex e_fin2 e_fin2 M).det :=
      (Matrix.det_reindex_self e_fin2 M).symm
    change |M.det| = _
    rw [hdet, Matrix.det_fin_two]
    have hew0 : e_w (e_fin2.symm 0) = (0 : Fin 2).cast h_rk.symm := by
      simp only [e_w, Equiv.trans_apply, Equiv.apply_symm_apply, finCongr_apply]
    have hew1 : e_w (e_fin2.symm 1) = (1 : Fin 2).cast h_rk.symm := by
      simp only [e_w, Equiv.trans_apply, Equiv.apply_symm_apply, finCongr_apply]
    have hsym0 : e_fin2.symm 0 = ⟨w₀, hw₀₂⟩ := by simp [e_fin2]
    have hsym1 : e_fin2.symm 1 = ⟨w₁, hw₁₂⟩ := by simp [e_fin2]
    have h00 : (Matrix.reindex e_fin2 e_fin2 M) 0 0 = v₁ 0 := by
      rw [Matrix.reindex_apply, Matrix.submatrix_apply]
      simp only [M, Matrix.of_apply]
      rw [hew0, hsym0]
      simp only [hmult₀, Nat.cast_one, one_mul]
      rfl
    have h01 : (Matrix.reindex e_fin2 e_fin2 M) 0 1 = v₁ 1 := by
      rw [Matrix.reindex_apply, Matrix.submatrix_apply]
      simp only [M, Matrix.of_apply]
      rw [hew0, hsym1]
      simp only [hmult₁, Nat.cast_ofNat]
      rfl
    have h10 : (Matrix.reindex e_fin2 e_fin2 M) 1 0 = v₂ 0 := by
      rw [Matrix.reindex_apply, Matrix.submatrix_apply]
      simp only [M, Matrix.of_apply]
      rw [hew1, hsym0]
      simp only [hmult₀, Nat.cast_one, one_mul]
      rfl
    have h11 : (Matrix.reindex e_fin2 e_fin2 M) 1 1 = v₂ 1 := by
      rw [Matrix.reindex_apply, Matrix.submatrix_apply]
      simp only [M, Matrix.of_apply]
      rw [hew1, hsym1]
      simp only [hmult₁, Nat.cast_ofNat]
      rfl
    rw [h00, h01, h10, h11]
  have hD_pos : 0 < |v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0| := by
    rw [← hreg_eq]; exact NumberField.Units.regulator_pos K45
  have h_min_lat : ∀ n₁ n₂ : ℤ, (n₁ ≠ 0 ∨ n₂ ≠ 0) →
      (529 : ℝ) / 400 ≤
        (n₁ * v₁ 0 + n₂ * v₂ 0) ^ 2 + (n₁ * v₁ 1 + n₂ * v₂ 1) ^ 2 +
        (n₁ * v₁ 2 + n₂ * v₂ 2) ^ 2 := by
    intro n₁ n₂ hne
    let u : (NumberField.RingOfIntegers K45)ˣ := f₀ ^ n₁ * f₁ ^ n₂
    have h_not_tors : u ∉ NumberField.Units.torsion K45 := by
      intro hu_tors
      let exp_vec : Fin (NumberField.Units.rank K45) → ℤ :=
        fun i => (![n₁, n₂] : Fin 2 → ℤ) (i.cast h_rk)
      have hprod_eq : ∏ i : Fin (NumberField.Units.rank K45),
          NumberField.Units.fundSystem K45 i ^ exp_vec i = u := by
        rw [← (finCongr h_rk.symm).prod_comp]
        rw [Fin.prod_univ_two]
        simp [exp_vec, u, f₀, f₁]
      let ζe₁ : (NumberField.Units.torsion K45) × (Fin (NumberField.Units.rank K45) → ℤ) :=
        (1, exp_vec)
      let ζe₂ : (NumberField.Units.torsion K45) × (Fin (NumberField.Units.rank K45) → ℤ) :=
        (⟨u, hu_tors⟩, 0)
      have hrep1 : u = (ζe₁.1 : (NumberField.RingOfIntegers K45)ˣ) *
          ∏ i : Fin (NumberField.Units.rank K45),
            NumberField.Units.fundSystem K45 i ^ ζe₁.2 i := by
        change u = ((1 : NumberField.Units.torsion K45) : (NumberField.RingOfIntegers K45)ˣ) * _
        rw [hprod_eq, Subgroup.coe_one, one_mul]
      have hrep2 : u = (ζe₂.1 : (NumberField.RingOfIntegers K45)ˣ) *
          ∏ i : Fin (NumberField.Units.rank K45),
            NumberField.Units.fundSystem K45 i ^ ζe₂.2 i := by
        simp [ζe₂]
      have heq_pair : ζe₁ = ζe₂ :=
        (NumberField.Units.exist_unique_eq_mul_prod K45 u).unique hrep1 hrep2
      have heq_exp : exp_vec = 0 := congrArg Prod.snd heq_pair
      have hn1 : n₁ = 0 := by
        have := congrFun heq_exp ((0 : Fin 2).cast h_rk.symm)
        simpa [exp_vec] using this
      have hn2 : n₂ = 0 := by
        have := congrFun heq_exp ((1 : Fin 2).cast h_rk.symm)
        simpa [exp_vec] using this
      rcases hne with h | h
      · exact h hn1
      · exact h hn2
    have hu1 : u ≠ 1 := fun h => h_not_tors (h ▸ Subgroup.one_mem _)
    have hum1 : u ≠ -1 := by
      intro h
      apply h_not_tors
      rw [h, NumberField.Units.mem_torsion]
      intro w
      rw [Units.val_neg, Units.val_one, map_neg, map_one,
        ← NumberField.InfinitePlace.norm_embedding_eq, map_neg, map_one, norm_neg, norm_one]
    have hgt := hL_short u hu1 hum1
    rw [hL_lin f₀ f₁ n₁ n₂ 0, hL_lin f₀ f₁ n₁ n₂ 1, hL_lin f₀ f₁ n₁ n₂ 2] at hgt
    exact hgt.le
  have h_res := h_lagrange v₁ v₂ (529 / 400) (hL_sum f₀) (hL_sum f₁) (by norm_num) hD_pos h_min_lat
  rw [hreg_eq]
  linarith only [h_res]

end SingmastersConjecture
