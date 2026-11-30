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
# Pillar 2: Exact Square Factorization for Integral Points on `C_{4,5}`

Proves that `u - θ = (r - θ) β²` in `ℤ[θ]` for some `r ∈ {-2, -1, 0, 1, 2}`.
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
/-- Proves that `u - θ = (r - θ) β²` in `ℤ[θ]` for some `r ∈ {-2, -1, 0, 1, 2}`. -/
theorem integral_point_exact_square_factorization [Fact (Irreducible (polyF45 ℚ))]
    (h_ok : integralClosure ℤ K45 = ZTheta45)
    (_h_discr : NumberField.discr K45 = 848569)
    (h_pid : IsPrincipalIdealRing (NumberField.RingOfIntegers K45))
    (h_units : ∃ (u₁ u₂ : (NumberField.RingOfIntegers K45)ˣ),
      ((u₁ : NumberField.RingOfIntegers K45) : K45) = eps1_45 ∧
      ((u₂ : NumberField.RingOfIntegers K45) : K45) = eps2_45 ∧
      Algebra.norm ℚ eps1_45 = -1 ∧
      Algebra.norm ℚ eps2_45 = 1 ∧
      Subgroup.closure ({(-1 : (NumberField.RingOfIntegers K45)ˣ), u₁, u₂}) = ⊤)
    (u Z : ℤ) (hcurve : 5 * Z ^ 2 = u ^ 5 - 5 * u ^ 3 + 4 * u + 5)
    (r : ℤ) (hr : r ∈ ({-2, -1, 0, 1, 2} : Finset ℤ)) (hmod : (5 : ℤ) ∣ u - r) :
    ∃ β ∈ ZTheta45, (u : K45) - theta45 = ((r : K45) - theta45) * β ^ 2 :=
by
  classical
  have htheta_mem_Z : theta45 ∈ ZTheta45 :=
    Algebra.subset_adjoin (Set.mem_singleton theta45)
  have htheta_mem_O : theta45 ∈ integralClosure ℤ K45 := by
    rw [h_ok]; exact htheta_mem_Z
  let θO : NumberField.RingOfIntegers K45 := ⟨theta45, htheta_mem_O⟩
  have hθO_coe : (θO : K45) = theta45 := rfl
  have htheta_eq : theta45 ^ 5 - 5 * theta45 ^ 3 + 4 * theta45 + 5 = 0 := by
    have h : Polynomial.eval₂ (AdjoinRoot.of (polyF45 ℚ)) theta45
        (Polynomial.X ^ 5 - 5 * Polynomial.X ^ 3 + 4 * Polynomial.X + 5) = 0 :=
      AdjoinRoot.eval₂_root (polyF45 ℚ)
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat] at h
    exact h
  have htheta5 : theta45 ^ 5 = 5 * theta45 ^ 3 - 4 * theta45 - 5 := by
    linear_combination htheta_eq
  have hθO_eq : θO ^ 5 - 5 * θO ^ 3 + 4 * θO + 5 = 0 := by
    apply Subtype.ext
    change algebraMap (NumberField.RingOfIntegers K45) K45 (θO ^ 5 - 5 * θO ^ 3 + 4 * θO + 5) =
      algebraMap (NumberField.RingOfIntegers K45) K45 0
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero]
    exact htheta_eq
  have hcofactor : ∀ a : ℤ,
      ((a ^ 5 - 5 * a ^ 3 + 4 * a + 5 : ℤ) : NumberField.RingOfIntegers K45) ∈
        Ideal.span {((a : NumberField.RingOfIntegers K45) - θO)} := by
    intro a
    rw [Ideal.mem_span_singleton]
    refine ⟨(a : NumberField.RingOfIntegers K45) ^ 4 + (a : NumberField.RingOfIntegers K45) ^ 3 *
        θO +
        (a : NumberField.RingOfIntegers K45) ^ 2 * θO ^ 2 + (a : NumberField.RingOfIntegers K45) *
          θO ^ 3 +
        θO ^ 4 - 5 * ((a : NumberField.RingOfIntegers K45) ^ 2 +
          (a : NumberField.RingOfIntegers K45) * θO +
        θO ^ 2) + 4, ?_⟩
    push_cast
    linear_combination hθO_eq
  have hZ_ne : Z ≠ 0 := by
    intro hZ0
    rw [hZ0] at hcurve
    have h0 : ((u ^ 5 - 5 * u ^ 3 + 4 * u + 5 : ℤ) : ZMod 2) = 0 := by
      have : u ^ 5 - 5 * u ^ 3 + 4 * u + 5 = 0 := by linarith
      rw [this]; simp
    push_cast at h0
    have hmod2 : ∀ x : ZMod 2, x ^ 5 - 5 * x ^ 3 + 4 * x + 5 ≠ 0 := by decide
    exact hmod2 (u : ZMod 2) h0
  have hZ_natAbs_ne : Z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hZ_ne
  have hr_val : ∀ r' : ℤ, r' ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) →
      r' ^ 5 - 5 * r' ^ 3 + 4 * r' + 5 = 5 := by
    intro r' hr'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hf_deg : (polyF45 ℚ).natDegree = 5 := by
    have hlow : (-(5 : Polynomial ℚ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5).natDegree < 5 := by
      compute_degree!
    have heq : polyF45 ℚ = Polynomial.X ^ 5 +
        (-(5 : Polynomial ℚ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5) := by
      simp only [polyF45]; ring
    rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by simpa [Polynomial.natDegree_X_pow] using hlow), Polynomial.natDegree_X_pow]
  have hf_ne : polyF45 ℚ ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hf_deg; omega
  let pb : PowerBasis ℚ K45 := AdjoinRoot.powerBasis hf_ne
  have hpb_dim : pb.dim = 5 := by
    rw [AdjoinRoot.powerBasis_dim, hf_deg]
  have h_finrank : Module.finrank ℚ K45 = 5 := by
    rw [pb.finrank, hpb_dim]
  let B : Module.Basis (Fin 5) ℚ K45 := pb.basis.reindex (finCongr hpb_dim)
  have hB : ∀ i : Fin 5, B i = theta45 ^ (i : ℕ) := by
    intro i
    dsimp only [B]
    rw [Module.Basis.reindex_apply, pb.basis_eq_pow, AdjoinRoot.powerBasis_gen]
    rfl
  have h_norm_sub : ∀ a : ℚ,
      Algebra.norm ℚ ((a : K45) - theta45) = a ^ 5 - 5 * a ^ 3 + 4 * a + 5 := by
    intro a
    let M : Matrix (Fin 5) (Fin 5) ℚ :=
      ![![a, 0, 0, 0, 5],
        ![-1, a, 0, 0, 4],
        ![0, -1, a, 0, 0],
        ![0, 0, -1, a, -5],
        ![0, 0, 0, -1, a]]
    have hcol : ∀ j : Fin 5, ((a : K45) - theta45) * B j = ∑ k : Fin 5, M k j • B k := by
      intro j
      fin_cases j
      · simp [Fin.sum_univ_five, hB, M, Algebra.smul_def]; ring
      · simp [Fin.sum_univ_five, hB, M, Algebra.smul_def]; ring
      · simp [Fin.sum_univ_five, hB, M, Algebra.smul_def]; ring
      · simp [Fin.sum_univ_five, hB, M, Algebra.smul_def]; ring
      · simp [Fin.sum_univ_five, hB, M, Algebra.smul_def]; linear_combination -htheta5
    have hmat : Algebra.leftMulMatrix B ((a : K45) - theta45) = M := by
      ext i j
      rw [Algebra.leftMulMatrix_eq_repr_mul, hcol j, map_sum]
      simp [map_smul, B.repr_self, Finsupp.single_apply]
    rw [Algebra.norm_eq_matrix_det B, hmat]
    let M0 : Matrix (Fin 4) (Fin 4) ℚ :=
      ![![a, 0, 0, 4], ![-1, a, 0, 0], ![0, -1, a, -5], ![0, 0, -1, a]]
    let M4 : Matrix (Fin 4) (Fin 4) ℚ :=
      ![![-1, a, 0, 0], ![0, -1, a, 0], ![0, 0, -1, a], ![0, 0, 0, -1]]
    have hM0_sub : M.submatrix Fin.succ (0 : Fin 5).succAbove = M0 := by
      ext i k; fin_cases i <;> fin_cases k <;> rfl
    have hM4_sub : M.submatrix Fin.succ (4 : Fin 5).succAbove = M4 := by
      ext i k; fin_cases i <;> fin_cases k <;> rfl
    have hM0_det : M0.det = a ^ 4 - 5 * a ^ 2 + 4 := by
      let A0 : Matrix (Fin 3) (Fin 3) ℚ := ![![a, 0, 0], ![-1, a, -5], ![0, -1, a]]
      let A3 : Matrix (Fin 3) (Fin 3) ℚ := ![![-1, a, 0], ![0, -1, a], ![0, 0, -1]]
      have hA0 : M0.submatrix Fin.succ (0 : Fin 4).succAbove = A0 := by
        ext i k; fin_cases i <;> fin_cases k <;> rfl
      have hA3 : M0.submatrix Fin.succ (3 : Fin 4).succAbove = A3 := by
        ext i k; fin_cases i <;> fin_cases k <;> rfl
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      have h00 : M0 0 0 = a := rfl
      have h01 : M0 0 1 = 0 := rfl
      have h02 : M0 0 2 = 0 := rfl
      have h03 : M0 0 3 = 4 := rfl
      rw [h00, h01, h02, h03, hA0, hA3]
      simp only [mul_zero, zero_mul, add_zero, Matrix.det_fin_three]
      simp only [A0, A3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
      ring
    have hM4_det : M4.det = 1 := by
      let B0 : Matrix (Fin 3) (Fin 3) ℚ := ![![-1, a, 0], ![0, -1, a], ![0, 0, -1]]
      let B1 : Matrix (Fin 3) (Fin 3) ℚ := ![![0, a, 0], ![0, -1, a], ![0, 0, -1]]
      have hB0 : M4.submatrix Fin.succ (0 : Fin 4).succAbove = B0 := by
        ext i k; fin_cases i <;> fin_cases k <;> rfl
      have hB1 : M4.submatrix Fin.succ (1 : Fin 4).succAbove = B1 := by
        ext i k; fin_cases i <;> fin_cases k <;> rfl
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      have h00 : M4 0 0 = -1 := rfl
      have h01 : M4 0 1 = a := rfl
      have h02 : M4 0 2 = 0 := rfl
      have h03 : M4 0 3 = 0 := rfl
      rw [h00, h01, h02, h03, hB0, hB1]
      simp only [mul_zero, zero_mul, add_zero, Matrix.det_fin_three]
      simp only [B0, B1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
    have hM00 : M 0 0 = a := rfl
    have hM01 : M 0 1 = 0 := rfl
    have hM02 : M 0 2 = 0 := rfl
    have hM03 : M 0 3 = 0 := rfl
    have hM04 : M 0 4 = 5 := rfl
    rw [hM00, hM01, hM02, hM03, hM04, hM0_sub, hM4_sub, hM0_det, hM4_det]
    norm_num
    ring
  have h_int : IsIntegral ℤ theta45 := htheta_mem_O
  have hf_monic : (polyF45 ℚ).Monic := by
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hf_deg]
    simp [polyF45, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have haeval : Polynomial.aeval theta45 (polyF45 ℚ) = 0 := by
    simp only [polyF45, map_add, map_sub, map_mul, map_pow, map_ofNat, Polynomial.aeval_X]
    exact htheta_eq
  have hminQ : minpoly ℚ theta45 = polyF45 ℚ :=
    (minpoly.eq_of_irreducible_of_monic Fact.out haeval hf_monic).symm
  have hminZ : minpoly ℤ theta45 = polyF45 ℤ := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    have hfrac := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h_int
    change Polynomial.map (algebraMap ℤ ℚ) (minpoly ℤ theta45) =
      Polynomial.map (algebraMap ℤ ℚ) (polyF45 ℤ)
    rw [← hfrac, hminQ]
    simp [polyF45]
  let e : NumberField.RingOfIntegers K45 ≃ₐ[ℤ] AdjoinRoot (minpoly ℤ theta45) :=
    (Subalgebra.equivOfEq (integralClosure ℤ K45) ZTheta45 h_ok).trans
      (minpoly.equivAdjoin h_int).symm
  have he_symm_root : e.symm (AdjoinRoot.root (minpoly ℤ theta45)) = θO := by
    apply Subtype.ext
    change ((minpoly.equivAdjoin h_int (AdjoinRoot.root (minpoly ℤ theta45)) : ZTheta45) : K45) =
      theta45
    rw [minpoly.coe_equivAdjoin]
    simp [AdjoinRoot.Minpoly.toAdjoin]
  have he_theta : e θO = AdjoinRoot.root (minpoly ℤ theta45) := by
    rw [← he_symm_root, AlgEquiv.apply_symm_apply]
  have h_eval_zmod : ∀ (q : ℕ) (a : ℤ),
      (q : ℤ) ∣ a ^ 5 - 5 * a ^ 3 + 4 * a + 5 →
      ∃ φ : NumberField.RingOfIntegers K45 →+* ZMod q,
        φ θO = (a : ZMod q) ∧
        Function.Surjective φ ∧
        RingHom.ker φ =
          Ideal.span {(q : NumberField.RingOfIntegers K45),
            (a : NumberField.RingOfIntegers K45) - θO} ∧
        (Nat.Prime q →
          (Ideal.span {(q : NumberField.RingOfIntegers K45),
            (a : NumberField.RingOfIntegers K45) - θO}).IsMaximal ∧
          Ideal.absNorm (Ideal.span {(q : NumberField.RingOfIntegers K45),
            (a : NumberField.RingOfIntegers K45) - θO}) = q) := by
    intro q a hdvd
    have heval : Polynomial.eval₂ (Int.castRingHom (ZMod q)) (a : ZMod q) (minpoly ℤ theta45) =
        0 := by
      rw [hminZ]
      simp only [polyF45, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
        Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat]
      have h0 : ((a ^ 5 - 5 * a ^ 3 + 4 * a + 5 : ℤ) : ZMod q) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdvd
      push_cast at h0
      exact h0
    let liftφ : AdjoinRoot (minpoly ℤ theta45) →+* ZMod q :=
      AdjoinRoot.lift (Int.castRingHom (ZMod q)) (a : ZMod q) heval
    let φ : NumberField.RingOfIntegers K45 →+* ZMod q := liftφ.comp e.toRingHom
    have hφ_theta : φ θO = (a : ZMod q) := by
      change liftφ (e θO) = (a : ZMod q)
      rw [he_theta]
      exact AdjoinRoot.lift_root heval
    have hφ_surj : Function.Surjective φ := by
      intro z
      obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
      exact ⟨(n : NumberField.RingOfIntegers K45), map_intCast φ n⟩
    have hφ_ker : RingHom.ker φ =
        Ideal.span {(q : NumberField.RingOfIntegers K45),
          (a : NumberField.RingOfIntegers K45) - θO} := by
      apply le_antisymm
      · intro x hx
        rw [RingHom.mem_ker] at hx
        obtain ⟨g, hg⟩ := AdjoinRoot.mk_surjective (e x)
        have hgx : Polynomial.eval₂ (Int.castRingHom (ZMod q)) (a : ZMod q) g = 0 := by
          have h1 : liftφ (e x) = 0 := hx
          rw [← hg] at h1
          simpa [liftφ, AdjoinRoot.lift_mk] using h1
        have hga_zmod : ((g.eval a : ℤ) : ZMod q) = 0 := by
          have hhom := Polynomial.hom_eval₂ g (RingHom.id ℤ) (Int.castRingHom (ZMod q)) a
          have heq_id : (Int.castRingHom (ZMod q)).comp (RingHom.id ℤ) = Int.castRingHom (ZMod q) :=
            RingHom.ext fun _ => rfl
          rw [heq_id] at hhom
          change (Int.castRingHom (ZMod q)) (g.eval a) = 0
          rw [Polynomial.eval, hhom]
          exact hgx
        have hq_dvd : (q : ℤ) ∣ g.eval a :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd (g.eval a) q).mp hga_zmod
        obtain ⟨k, hk⟩ := hq_dvd
        have hroot : (g - Polynomial.C (g.eval a)).IsRoot a := by
          simp [Polynomial.IsRoot]
        obtain ⟨h, hh⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
        have hg_split : g = Polynomial.C k * Polynomial.C (q : ℤ) +
            (-h) * (Polynomial.C a - Polynomial.X) := by
          have h1 : g = Polynomial.C (g.eval a) + (Polynomial.X - Polynomial.C a) * h :=
            eq_add_of_sub_eq' hh
          rw [h1, hk, map_mul]
          ring
        let ψ : Polynomial ℤ →+* NumberField.RingOfIntegers K45 :=
          e.symm.toRingHom.comp (AdjoinRoot.mk (minpoly ℤ theta45))
        have hψ_C : ∀ n : ℤ, ψ (Polynomial.C n) = (n : NumberField.RingOfIntegers K45) := by
          intro n
          change e.symm (AdjoinRoot.of (minpoly ℤ theta45) n) = _
          rw [show AdjoinRoot.of (minpoly ℤ theta45) n = (n : AdjoinRoot (minpoly ℤ theta45)) from
            map_intCast (AdjoinRoot.of (minpoly ℤ theta45)) n, map_intCast]
        have hψ_X : ψ Polynomial.X = θO := by
          change e.symm (AdjoinRoot.root (minpoly ℤ theta45)) = θO
          exact he_symm_root
        have hx_eq : x = (k : NumberField.RingOfIntegers K45) *
            (q : NumberField.RingOfIntegers K45) +
            ψ (-h) * ((a : NumberField.RingOfIntegers K45) - θO) := by
          have hψg : ψ g = x := by
            change e.symm (AdjoinRoot.mk (minpoly ℤ theta45) g) = x
            rw [hg, AlgEquiv.symm_apply_apply]
          rw [← hψg]
          conv_lhs => rw [hg_split]
          simp only [map_add, map_mul, map_sub, hψ_C, hψ_X, Int.cast_natCast]
        rw [hx_eq]
        exact Ideal.add_mem _
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton
            _))))
      · rw [Ideal.span_le]
        rintro y (rfl | rfl)
        · rw [SetLike.mem_coe, RingHom.mem_ker, map_natCast, ZMod.natCast_self]
        · rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_intCast, hφ_theta, sub_self]
    refine ⟨φ, hφ_theta, hφ_surj, hφ_ker, fun hq => ?_⟩
    have : Fact q.Prime := ⟨hq⟩
    let eQ := RingHom.quotientKerEquivOfSurjective hφ_surj
    have hfield : IsField (NumberField.RingOfIntegers K45 ⧸ RingHom.ker φ) :=
      eQ.toMulEquiv.isField (Field.toIsField (ZMod q))
    have hmax : (RingHom.ker φ).IsMaximal :=
      (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr hfield
    have hnorm : Ideal.absNorm (RingHom.ker φ) = q := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_congr eQ.toEquiv, Nat.card_zmod]
    rw [hφ_ker] at hmax hnorm
    exact ⟨hmax, hnorm⟩
  let α_u : NumberField.RingOfIntegers K45 := (u : NumberField.RingOfIntegers K45) - θO
  let α_r : NumberField.RingOfIntegers K45 := (r : NumberField.RingOfIntegers K45) - θO
  have hnorm_uQ : Algebra.norm ℚ ((u : K45) - theta45) = 5 * (Z : ℚ) ^ 2 := by
    have h1 := h_norm_sub (u : ℚ)
    have hcq : 5 * (Z : ℚ) ^ 2 = (u : ℚ) ^ 5 - 5 * (u : ℚ) ^ 3 + 4 * (u : ℚ) + 5 := by
      exact_mod_cast hcurve
    simpa [hcq] using h1
  have hnorm_rQ : Algebra.norm ℚ ((r : K45) - theta45) = 5 := by
    have h1 := h_norm_sub (r : ℚ)
    have hrv : (r : ℚ) ^ 5 - 5 * (r : ℚ) ^ 3 + 4 * (r : ℚ) + 5 = 5 := by
      exact_mod_cast hr_val r hr
    simpa [hrv] using h1
  have hnorm_uZ : Algebra.norm ℤ α_u = 5 * Z ^ 2 := by
    apply Int.cast_injective (α := ℚ)
    rw [Algebra.coe_norm_int]
    have hcoe : (α_u : K45) = (u : K45) - theta45 := by dsimp only [α_u, θO]; rfl
    rw [hcoe, hnorm_uQ]
    push_cast; rfl
  let J : Ideal (NumberField.RingOfIntegers K45) := Ideal.span {α_u}
  let p0 : Ideal (NumberField.RingOfIntegers K45) := Ideal.span {α_r}
  have hJ_norm : Ideal.absNorm J = 5 * Z.natAbs ^ 2 := by
    rw [Ideal.absNorm_span_singleton, hnorm_uZ]
    have hnn : (0 : ℤ) ≤ 5 * Z ^ 2 := by positivity
    zify [hnn]
    rw [abs_of_nonneg hnn]
    simp [sq_abs]
  have hp0_eq : p0 = Ideal.span {(5 : NumberField.RingOfIntegers K45), α_r} := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro x rfl
      exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · rw [Ideal.span_le]
      rintro x (rfl | rfl)
      · have h5 := hcofactor r
        rw [hr_val r hr] at h5
        simpa [p0, α_r] using h5
      · exact Ideal.subset_span (Set.mem_singleton _)
  have hp0_props : p0.IsPrime ∧ p0 ≠ ⊥ ∧ Ideal.absNorm p0 = 5 := by
    have hdvd5 : ((5 : ℕ) : ℤ) ∣ r ^ 5 - 5 * r ^ 3 + 4 * r + 5 := by
      rw [hr_val r hr]; exact dvd_refl 5
    rcases h_eval_zmod 5 r hdvd5 with ⟨_, _, _, _, hprime5⟩
    rcases hprime5 (by norm_num) with ⟨hmax, hnorm⟩
    have hmax' : p0.IsMaximal := by simpa [hp0_eq, α_r] using hmax
    have hnorm' : Ideal.absNorm p0 = 5 := by simpa [hp0_eq, α_r] using hnorm
    have hne : p0 ≠ ⊥ := by
      intro hbot
      rw [Ideal.absNorm_eq_zero_iff.mpr hbot] at hnorm'
      omega
    exact ⟨hmax'.isPrime, hne, hnorm'⟩
  have hJ_le_p0 : J ≤ p0 := by
    rw [Ideal.span_singleton_le_iff_mem, hp0_eq]
    obtain ⟨k, hk⟩ := hmod
    have hu_eq : α_u = (k : NumberField.RingOfIntegers K45) *
        (5 : NumberField.RingOfIntegers K45) + α_r := by
      have hkO : (u : NumberField.RingOfIntegers K45) - (r : NumberField.RingOfIntegers K45) =
          (5 : NumberField.RingOfIntegers K45) * (k : NumberField.RingOfIntegers K45) := by
        exact_mod_cast hk
      dsimp only [α_u, α_r]
      linear_combination hkO
    rw [hu_eq]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hP_char : ∀ P : Ideal (NumberField.RingOfIntegers K45),
      P.IsPrime → P ≠ ⊥ → J ≤ P →
      Nat.Prime (Ideal.absNorm P) ∧
      P = Ideal.span {((Ideal.absNorm P : ℕ) : NumberField.RingOfIntegers K45), α_u} := by
    intro P hP_prime _ hJP
    have hαu_P : α_u ∈ P := hJP (Ideal.subset_span (Set.mem_singleton _))
    let JZ : Ideal ℤ := Ideal.under ℤ P
    have hJZ_prime : JZ.IsPrime := Ideal.IsPrime.under ℤ P
    have hf_in_J : ((u ^ 5 - 5 * u ^ 3 + 4 * u + 5 : ℤ) : NumberField.RingOfIntegers K45) ∈ J :=
      hcofactor u
    have hf_in_JZ : u ^ 5 - 5 * u ^ 3 + 4 * u + 5 ∈ JZ := hJP hf_in_J
    have hf_ne_zero : u ^ 5 - 5 * u ^ 3 + 4 * u + 5 ≠ 0 := by
      rw [← hcurve]; positivity
    let q : ℕ := Ideal.absNorm JZ
    have hJZ_eq : Ideal.span {(q : ℤ)} = JZ := Int.ideal_span_absNorm_eq_self JZ
    have hq_ne_zero : (q : ℤ) ≠ 0 := by
      intro hq0
      rw [← hJZ_eq, hq0, Ideal.mem_span_singleton, zero_dvd_iff] at hf_in_JZ
      exact hf_ne_zero hf_in_JZ
    have hq_prime_int : Prime (q : ℤ) := by
      rw [← Ideal.span_singleton_prime hq_ne_zero, hJZ_eq]
      exact hJZ_prime
    have hq_prime : Nat.Prime q := by
      simpa using Int.prime_iff_natAbs_prime.mp hq_prime_int
    have hq_in_P : (q : NumberField.RingOfIntegers K45) ∈ P := by
      have hq_in_JZ : (q : ℤ) ∈ JZ := by
        rw [← hJZ_eq]; exact Ideal.subset_span (Set.mem_singleton _)
      have hmem : algebraMap ℤ (NumberField.RingOfIntegers K45) (q : ℤ) ∈ P := hq_in_JZ
      simpa using hmem
    have hq_dvd_f : (q : ℤ) ∣ u ^ 5 - 5 * u ^ 3 + 4 * u + 5 := by
      rw [← hJZ_eq, Ideal.mem_span_singleton] at hf_in_JZ
      exact hf_in_JZ
    rcases h_eval_zmod q u hq_dvd_f with ⟨_, _, _, _, hprime_q⟩
    rcases hprime_q hq_prime with ⟨hmax_q, hnorm_q⟩
    have hIq_le_P : Ideal.span {(q : NumberField.RingOfIntegers K45), α_u} ≤ P := by
      rw [Ideal.span_le]
      rintro x (rfl | rfl)
      · exact hq_in_P
      · exact hαu_P
    have hP_eq : Ideal.span {(q : NumberField.RingOfIntegers K45), α_u} = P :=
      hmax_q.eq_of_le hP_prime.ne_top hIq_le_P
    have hnormP : Ideal.absNorm P = q := by
      rw [← hP_eq]; exact hnorm_q
    exact ⟨hnormP ▸ hq_prime, by rw [hnormP]; exact hP_eq.symm⟩
  have hJ_fac_ex : ∃ I : Ideal (NumberField.RingOfIntegers K45), J = p0 * I ^ 2 := by
    have hstep4 : ∀ (J' p0' : Ideal (NumberField.RingOfIntegers K45)) (zn : ℕ),
        zn ≠ 0 →
        Ideal.absNorm J' = 5 * zn ^ 2 →
        p0'.IsPrime → p0' ≠ ⊥ → Ideal.absNorm p0' = 5 → J' ≤ p0' →
        (∀ P : Ideal (NumberField.RingOfIntegers K45), P.IsPrime → P ≠ ⊥ → J' ≤ P →
          Nat.Prime (Ideal.absNorm P)) →
        (∀ P₁ P₂ : Ideal (NumberField.RingOfIntegers K45),
          P₁.IsPrime → P₁ ≠ ⊥ → J' ≤ P₁ →
          P₂.IsPrime → P₂ ≠ ⊥ → J' ≤ P₂ →
          Ideal.absNorm P₁ = Ideal.absNorm P₂ → P₁ = P₂) →
        ∃ I : Ideal (NumberField.RingOfIntegers K45), J' = p0' * I ^ 2 := by
      intro J' p0' zn hzn hJ'_norm hp0'_p hp0'_ne hp0'_norm hJ'_le hp_prime hp_uniq
      have hJ'_ne : J' ≠ 0 := by
        intro h0
        have hbot : J' = ⊥ := h0
        have hnorm0 : Ideal.absNorm J' = 0 := Ideal.absNorm_eq_zero_iff.mpr hbot
        rw [hJ'_norm] at hnorm0
        have hpos : 0 < 5 * zn ^ 2 := by positivity
        omega
      obtain ⟨M, hM_def⟩ : ∃ M : Multiset (Ideal (NumberField.RingOfIntegers K45)),
          M = UniqueFactorizationMonoid.normalizedFactors J' := ⟨_, rfl⟩
      have hM_prod : M.prod = J' := by
        rcases UniqueFactorizationMonoid.prod_normalizedFactors hJ'_ne with ⟨uI, huI⟩
        have hu1 : (uI : Ideal (NumberField.RingOfIntegers K45)) = 1 := by
          rw [Ideal.one_eq_top]
          exact Ideal.isUnit_iff.mp uI.isUnit
        rw [hu1, mul_one] at huI
        exact hM_def ▸ huI
      have hM_prime_props : ∀ P ∈ M, P.IsPrime ∧ P ≠ ⊥ ∧ J' ≤ P := by
        intro P hPM
        have hP : Prime P :=
          UniqueFactorizationMonoid.prime_of_normalized_factor P (hM_def ▸ hPM)
        have hdvd : P ∣ J' := by
          rw [← hM_prod]; exact Multiset.dvd_prod hPM
        exact ⟨Ideal.isPrime_of_prime hP, hP.ne_zero, Ideal.dvd_iff_le.mp hdvd⟩
      have hM_norm_prime : ∀ P ∈ M, Nat.Prime (Ideal.absNorm P) := by
        intro P hPM
        rcases hM_prime_props P hPM with ⟨h1, h2, h3⟩
        exact hp_prime P h1 h2 h3
      have hM_inj : ∀ P₁ ∈ M, ∀ P₂ ∈ M, Ideal.absNorm P₁ = Ideal.absNorm P₂ → P₁ = P₂ := by
        intro P₁ h1 P₂ h2 hneq
        rcases hM_prime_props P₁ h1 with ⟨hp1, hne1, hle1⟩
        rcases hM_prime_props P₂ h2 with ⟨hp2, hne2, hle2⟩
        exact hp_uniq P₁ P₂ hp1 hne1 hle1 hp2 hne2 hle2 hneq
      have hcount_map : ∀ (s : Multiset (Ideal (NumberField.RingOfIntegers K45))),
          (∀ x ∈ s, ∀ y ∈ s, Ideal.absNorm x = Ideal.absNorm y → x = y) →
          ∀ x ∈ s, (s.map Ideal.absNorm).count (Ideal.absNorm x) = s.count x := by
        intro s
        refine Multiset.induction_on s (by simp) ?_
        intro a t ih hinj x hx
        rw [Multiset.map_cons, Multiset.count_cons, Multiset.count_cons]
        have hiff : Ideal.absNorm x = Ideal.absNorm a ↔ x = a :=
          ⟨fun h => hinj x hx a (Multiset.mem_cons_self _ _) h, congrArg _⟩
        have ht_inj : ∀ u ∈ t, ∀ v ∈ t, Ideal.absNorm u = Ideal.absNorm v → u = v :=
          fun u hu v hv => hinj u (Multiset.mem_cons_of_mem hu) v (Multiset.mem_cons_of_mem hv)
        rcases Multiset.mem_cons.mp hx with rfl | hxt
        · rw [if_pos rfl, if_pos rfl]
          by_cases hxt' : x ∈ t
          · rw [ih ht_inj x hxt']
          · have hnot : Ideal.absNorm x ∉ t.map Ideal.absNorm := by
              intro hmem
              rcases Multiset.mem_map.mp hmem with ⟨b, hbt, hba⟩
              have hxb : x = b := hinj x (Multiset.mem_cons_self _ _) b
                (Multiset.mem_cons_of_mem hbt) hba.symm
              exact hxt' (hxb ▸ hbt)
            rw [Multiset.count_eq_zero.mpr hxt', Multiset.count_eq_zero.mpr hnot]
        · rw [if_congr hiff rfl rfl, ih ht_inj x hxt]
      have hfact_multiset : ∀ (N : Multiset ℕ), (∀ q ∈ N, Nat.Prime q) →
          N.prod ≠ 0 ∧ ∀ q : ℕ, Nat.Prime q → N.prod.factorization q = N.count q := by
        intro N
        refine Multiset.induction_on N ?_ ?_
        · intro _; exact ⟨by simp, fun q _ => by simp⟩
        · intro a t ih hprime
          have ha : Nat.Prime a := hprime a (Multiset.mem_cons_self _ _)
          have ht : ∀ q ∈ t, Nat.Prime q := fun q hq => hprime q (Multiset.mem_cons_of_mem hq)
          rcases ih ht with ⟨ht_ne, ht_fact⟩
          refine ⟨by rw [Multiset.prod_cons]; exact mul_ne_zero ha.ne_zero ht_ne, fun q hq => ?_⟩
          rw [Multiset.prod_cons, Nat.factorization_mul ha.ne_zero ht_ne, Finsupp.add_apply,
            ht_fact q hq, Multiset.count_cons, ha.factorization, Finsupp.single_apply]
          by_cases haq : a = q
          · subst haq; simp; ring
          · have hqa : q ≠ a := fun h => haq h.symm
            simp [haq, hqa]
      have hMap_prod : (M.map Ideal.absNorm).prod = 5 * zn ^ 2 := by
        rw [← map_multiset_prod Ideal.absNorm M, hM_prod, hJ'_norm]
      have hMap_prime : ∀ q ∈ M.map Ideal.absNorm, Nat.Prime q := by
        intro q hq
        rcases Multiset.mem_map.mp hq with ⟨P, hPM, rfl⟩
        exact hM_norm_prime P hPM
      have hMap_count : ∀ q : ℕ, Nat.Prime q →
          (M.map Ideal.absNorm).count q = (5 * zn ^ 2).factorization q := by
        intro q hq
        rw [← hMap_prod]
        exact ((hfact_multiset (M.map Ideal.absNorm) hMap_prime).2 q hq).symm
      have hfact_5Z2 : ∀ q : ℕ, Nat.Prime q →
          (5 * zn ^ 2).factorization q =
            (if q = 5 then 1 else 0) + 2 * zn.factorization q := by
        intro q hq
        have h5p : Nat.Prime 5 := by norm_num
        rw [Nat.factorization_mul (by norm_num) (pow_ne_zero 2 hzn), Finsupp.add_apply,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, h5p.factorization,
          Finsupp.single_apply]
        by_cases hq5 : q = 5
        · subst hq5; simp
        · have h5q : (5 : ℕ) ≠ q := fun h => hq5 h.symm
          simp [hq5, h5q]
      have hp0'_mem : p0' ∈ M := by
        have hcnt5 : (M.map Ideal.absNorm).count 5 = 1 + 2 * zn.factorization 5 := by
          rw [hMap_count 5 (by norm_num), hfact_5Z2 5 (by norm_num)]; simp
        have hpos5 : 0 < (M.map Ideal.absNorm).count 5 := by omega
        have h5_in : 5 ∈ M.map Ideal.absNorm := Multiset.count_pos.mp hpos5
        rcases Multiset.mem_map.mp h5_in with ⟨P, hPM, hPnorm⟩
        rcases hM_prime_props P hPM with ⟨hpP, hneP, hleP⟩
        have hP_eq : P = p0' :=
          hp_uniq P p0' hpP hneP hleP hp0'_p hp0'_ne hJ'_le (hPnorm.trans hp0'_norm.symm)
        exact hP_eq ▸ hPM
      have hcount_p0' : M.count p0' = 1 + 2 * zn.factorization 5 := by
        rw [← hcount_map M hM_inj p0' hp0'_mem, hp0'_norm,
          hMap_count 5 (by norm_num), hfact_5Z2 5 (by norm_num)]
        simp
      have hcount_other : ∀ P ∈ M, P ≠ p0' →
          M.count P = 2 * zn.factorization (Ideal.absNorm P) := by
        intro P hPM hne
        have hq_prime : Nat.Prime (Ideal.absNorm P) := hM_norm_prime P hPM
        have hq_ne5 : Ideal.absNorm P ≠ 5 := by
          intro h5
          rcases hM_prime_props P hPM with ⟨hpP, hneP, hleP⟩
          exact hne (hp_uniq P p0' hpP hneP hleP hp0'_p hp0'_ne hJ'_le (h5.trans hp0'_norm.symm))
        rw [← hcount_map M hM_inj P hPM, hMap_count _ hq_prime, hfact_5Z2 _ hq_prime,
          if_neg hq_ne5, zero_add]
      refine ⟨∏ P ∈ M.toFinset, P ^ (M.count P / 2), ?_⟩
      have hp0'_fin : p0' ∈ M.toFinset := Multiset.mem_toFinset.mpr hp0'_mem
      have hI2 : (∏ P ∈ M.toFinset, P ^ (M.count P / 2)) ^ 2 =
          ∏ P ∈ M.toFinset, P ^ (2 * (M.count P / 2)) := by
        rw [← Finset.prod_pow]
        apply Finset.prod_congr rfl
        intro P _
        rw [← pow_mul, mul_comm _ 2]
      have hsplit1 :=
        Finset.mul_prod_erase M.toFinset (fun P => P ^ (2 * (M.count P / 2))) hp0'_fin
      have hsplit2 :=
        Finset.mul_prod_erase M.toFinset (fun P => P ^ M.count P) hp0'_fin
      symm
      calc p0' * (∏ P ∈ M.toFinset, P ^ (M.count P / 2)) ^ 2
          = p0' * (p0' ^ (2 * (M.count p0' / 2)) *
              ∏ P ∈ M.toFinset.erase p0', P ^ (2 * (M.count P / 2))) := by
            rw [hI2, ← hsplit1]
        _ = p0' ^ (1 + 2 * (M.count p0' / 2)) *
              ∏ P ∈ M.toFinset.erase p0', P ^ (2 * (M.count P / 2)) := by
            rw [← mul_assoc, pow_add, pow_one]
        _ = p0' ^ M.count p0' * ∏ P ∈ M.toFinset.erase p0', P ^ M.count P := by
            have he1 : 1 + 2 * (M.count p0' / 2) = M.count p0' := by omega
            rw [he1]
            congr 1
            apply Finset.prod_congr rfl
            intro P hP
            have hne : P ≠ p0' := (Finset.mem_erase.mp hP).1
            have hPM : P ∈ M := Multiset.mem_toFinset.mp (Finset.mem_erase.mp hP).2
            have heven := hcount_other P hPM hne
            have he2 : 2 * (M.count P / 2) = M.count P := by omega
            rw [he2]
        _ = ∏ P ∈ M.toFinset, P ^ M.count P := hsplit2
        _ = M.prod := (Finset.prod_multiset_count M).symm
        _ = J' := hM_prod
    exact hstep4 J p0 Z.natAbs hZ_natAbs_ne hJ_norm hp0_props.1 hp0_props.2.1 hp0_props.2.2
      hJ_le_p0
      (fun P h1 h2 h3 => (hP_char P h1 h2 h3).1)
      (fun P₁ P₂ hp1 hne1 hle1 hp2 hne2 hle2 hneq => by
        rw [(hP_char P₁ hp1 hne1 hle1).2, (hP_char P₂ hp2 hne2 hle2).2, hneq])
  rcases hJ_fac_ex with ⟨I, hJ_fac⟩
  have : IsPrincipalIdealRing (NumberField.RingOfIntegers K45) := h_pid
  let γ : NumberField.RingOfIntegers K45 := Submodule.IsPrincipal.generator I
  have hI_eq : I = Ideal.span {γ} := (Submodule.IsPrincipal.span_singleton_generator I).symm
  have hspan_eq : Ideal.span {α_u} = Ideal.span {α_r * γ ^ 2} := by
    change J = Ideal.span {α_r * γ ^ 2}
    rw [hJ_fac, hI_eq]
    dsimp only [p0]
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]
  have hassoc : Associated (α_r * γ ^ 2) α_u :=
    Ideal.span_singleton_eq_span_singleton.mp hspan_eq.symm
  rcases hassoc with ⟨w, hw⟩
  have hα_w : α_u = (w : NumberField.RingOfIntegers K45) * α_r * γ ^ 2 := by
    rw [← hw]; ring
  rcases h_units with ⟨u₁, u₂, hu₁_coe, hu₂_coe, hu₁_norm, hu₂_norm, hclosure⟩
  let bp : (NumberField.RingOfIntegers K45)ˣ → Bool → (NumberField.RingOfIntegers K45)ˣ :=
    fun g b => if b then g else 1
  have hbp_mul : ∀ g (d₁ d₂ : Bool),
      bp g d₁ * bp g d₂ = bp g (xor d₁ d₂) * (bp g (d₁ && d₂)) ^ 2 := by
    intro g d₁ d₂; cases d₁ <;> cases d₂ <;> simp [bp, sq]
  have hw_coset : ∃ (a b c : Bool) (s : (NumberField.RingOfIntegers K45)ˣ),
      w = bp (-1) a * bp u₁ b * bp u₂ c * s ^ 2 := by
    have hw_mem : w ∈ Subgroup.closure
        ({(-1 : (NumberField.RingOfIntegers K45)ˣ), u₁, u₂} :
          Set (NumberField.RingOfIntegers K45)ˣ) := by
      rw [hclosure]; trivial
    refine Subgroup.closure_induction (k := ({(-1 : (NumberField.RingOfIntegers K45)ˣ), u₁, u₂} :
        Set (NumberField.RingOfIntegers K45)ˣ))
      (p := fun x _ => ∃ (a b c : Bool) (s : (NumberField.RingOfIntegers K45)ˣ),
        x = bp (-1) a * bp u₁ b * bp u₂ c * s ^ 2) ?_ ?_ ?_ ?_ hw_mem
    · rintro x (rfl | rfl | rfl)
      · exact ⟨true, false, false, 1, by simp [bp]⟩
      · exact ⟨false, true, false, 1, by simp [bp]⟩
      · exact ⟨false, false, true, 1, by simp [bp]⟩
    · exact ⟨false, false, false, 1, by simp [bp]⟩
    · rintro x y _ _ ⟨a₁, b₁, c₁, s₁, rfl⟩ ⟨a₂, b₂, c₂, s₂, rfl⟩
      refine ⟨xor a₁ a₂, xor b₁ b₂, xor c₁ c₂,
        bp (-1) (a₁ && a₂) * bp u₁ (b₁ && b₂) * bp u₂ (c₁ && c₂) * s₁ * s₂, ?_⟩
      have h1 := hbp_mul (-1) a₁ a₂
      have h2 := hbp_mul u₁ b₁ b₂
      have h3 := hbp_mul u₂ c₁ c₂
      calc (bp (-1) a₁ * bp u₁ b₁ * bp u₂ c₁ * s₁ ^ 2) *
            (bp (-1) a₂ * bp u₁ b₂ * bp u₂ c₂ * s₂ ^ 2)
          = (bp (-1) a₁ * bp (-1) a₂) * (bp u₁ b₁ * bp u₁ b₂) *
            (bp u₂ c₁ * bp u₂ c₂) * (s₁ ^ 2 * s₂ ^ 2) := by
            ac_rfl
        _ = (bp (-1) (xor a₁ a₂) * bp (-1) (a₁ && a₂) ^ 2) *
            (bp u₁ (xor b₁ b₂) * bp u₁ (b₁ && b₂) ^ 2) *
            (bp u₂ (xor c₁ c₂) * bp u₂ (c₁ && c₂) ^ 2) * (s₁ ^ 2 * s₂ ^ 2) := by
            rw [h1, h2, h3]
        _ = bp (-1) (xor a₁ a₂) * bp u₁ (xor b₁ b₂) * bp u₂ (xor c₁ c₂) *
            (bp (-1) (a₁ && a₂) * bp u₁ (b₁ && b₂) * bp u₂ (c₁ && c₂) * s₁ * s₂) ^ 2 := by
            simp only [mul_pow]; ac_rfl
    · rintro x _ ⟨a, b, c, s, rfl⟩
      let η := bp (-1) a * bp u₁ b * bp u₂ c
      refine ⟨a, b, c, η⁻¹ * s⁻¹, ?_⟩
      change (η * s ^ 2)⁻¹ = η * (η⁻¹ * s⁻¹) ^ 2
      calc (η * s ^ 2)⁻¹ = η⁻¹ * (s ^ 2)⁻¹ := mul_inv _ _
        _ = η⁻¹ * (s⁻¹) ^ 2 := by rw [inv_pow]
        _ = (η * η⁻¹) * η⁻¹ * (s⁻¹) ^ 2 := by rw [mul_inv_cancel, one_mul]
        _ = η * (η⁻¹ * s⁻¹) ^ 2 := by rw [mul_pow, sq η⁻¹]; ac_rfl
  rcases hw_coset with ⟨a, b, c, s, hw_eq⟩
  let η : (NumberField.RingOfIntegers K45)ˣ := bp (-1) a * bp u₁ b * bp u₂ c
  let β₀ : NumberField.RingOfIntegers K45 := (s : NumberField.RingOfIntegers K45) * γ
  have hα_eq : α_u = (η : NumberField.RingOfIntegers K45) * α_r * β₀ ^ 2 := by
    rw [hα_w, hw_eq]
    dsimp only [η, β₀]
    push_cast
    ring
  have hK_eq : (u : K45) - theta45 =
      ((η : NumberField.RingOfIntegers K45) : K45) * ((r : K45) - theta45) * (β₀ : K45) ^ 2 := by
    have h := congrArg (algebraMap (NumberField.RingOfIntegers K45) K45) hα_eq
    simp only [α_u, α_r, θO, map_mul, map_pow] at h
    exact h
  have hnorm_eq : 5 * (Z : ℚ) ^ 2 =
      Algebra.norm ℚ ((η : NumberField.RingOfIntegers K45) : K45) * 5 *
        (Algebra.norm ℚ (β₀ : K45)) ^ 2 := by
    have h := congrArg (Algebra.norm ℚ) hK_eq
    rw [map_mul, map_mul, map_pow, hnorm_uQ, hnorm_rQ] at h
    exact h
  have hnorm_neg1 : Algebra.norm ℚ (-1 : K45) = -1 := by
    rw [show (-1 : K45) = algebraMap ℚ K45 (-1) by simp, Algebra.norm_algebraMap, h_finrank]
    norm_num
  have hZq_pos : (0 : ℚ) < (Z : ℚ) ^ 2 := by
    have : (Z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hZ_ne
    positivity
  have hu₁_O : (u₁ : NumberField.RingOfIntegers K45) =
      θO ^ 4 + 2 * θO ^ 3 - 2 * θO ^ 2 - 4 * θO - 3 := by
    apply Subtype.ext
    change ((u₁ : NumberField.RingOfIntegers K45) : K45) =
      algebraMap (NumberField.RingOfIntegers K45) K45
        (θO ^ 4 + 2 * θO ^ 3 - 2 * θO ^ 2 - 4 * θO - 3)
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    exact hu₁_coe
  have hu₂_O : (u₂ : NumberField.RingOfIntegers K45) =
      θO ^ 4 + 2 * θO ^ 3 - 2 * θO ^ 2 - 5 * θO - 3 := by
    apply Subtype.ext
    change ((u₂ : NumberField.RingOfIntegers K45) : K45) =
      algebraMap (NumberField.RingOfIntegers K45) K45
        (θO ^ 4 + 2 * θO ^ 3 - 2 * θO ^ 2 - 5 * θO - 3)
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    exact hu₂_coe
  have hmod5_kill : ∀ (r' : ℤ), r' ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) → r' ≠ r →
      ∃ φ : NumberField.RingOfIntegers K45 →+* ZMod 5,
        φ θO = (r' : ZMod 5) ∧ φ (η : NumberField.RingOfIntegers K45) * (φ β₀) ^ 2 = 1 := by
    intro r' hr' hne
    have hdvd5 : ((5 : ℕ) : ℤ) ∣ r' ^ 5 - 5 * r' ^ 3 + 4 * r' + 5 := by
      rw [hr_val r' hr']; exact dvd_refl 5
    rcases h_eval_zmod 5 r' hdvd5 with ⟨φ, hφ_theta, _, _, _⟩
    refine ⟨φ, hφ_theta, ?_⟩
    have hmap := congrArg φ hα_eq
    simp only [α_u, α_r, map_mul, map_sub, map_pow, map_intCast, hφ_theta] at hmap
    have hur5 : (u : ZMod 5) = (r : ZMod 5) := by
      have h0 : ((u - r : ℤ) : ZMod 5) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (u - r) 5).mpr (by simpa using hmod)
      push_cast at h0
      exact sub_eq_zero.mp h0
    rw [hur5] at hmap
    have hdiff_ne : (r : ZMod 5) - (r' : ZMod 5) ≠ 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr hr'
      rcases hr with rfl | rfl | rfl | rfl | rfl <;>
        rcases hr' with rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hne | decide
    have hmul_eq : ((r : ZMod 5) - (r' : ZMod 5)) *
        (φ (η : NumberField.RingOfIntegers K45) * (φ β₀) ^ 2) =
        ((r : ZMod 5) - (r' : ZMod 5)) * 1 := by
      linear_combination -hmap
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    exact mul_left_cancel₀ hdiff_ne hmul_eq
  have hnsq2 : ∀ x : ZMod 5, (2 : ZMod 5) * x ^ 2 ≠ 1 := by decide
  have hnsq3 : ∀ x : ZMod 5, (3 : ZMod 5) * x ^ 2 ≠ 1 := by decide
  cases a <;> cases b <;> cases c
  · have hη1 : ((η : NumberField.RingOfIntegers K45) : K45) = 1 := by simp [η, bp]
    rw [hη1, one_mul] at hK_eq
    exact ⟨(β₀ : K45), h_ok ▸ β₀.2, hK_eq⟩
  · have hη_eq : (η : NumberField.RingOfIntegers K45) = (u₂ : NumberField.RingOfIntegers K45) := by
      simp [η, bp]
    by_cases hr0 : r = 0
    · rcases hmod5_kill 1 (by decide) (by omega) with ⟨φ, hφ_theta, h1⟩
      have hval : φ (η : NumberField.RingOfIntegers K45) = 3 := by
        rw [hη_eq, hu₂_O]
        simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, hφ_theta]
        decide
      rw [hval] at h1
      exact False.elim (hnsq3 (φ β₀) h1)
    · rcases hmod5_kill 0 (by decide) (fun h => hr0 h.symm) with ⟨φ, hφ_theta, h1⟩
      have hval : φ (η : NumberField.RingOfIntegers K45) = 2 := by
        rw [hη_eq, hu₂_O]
        simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, hφ_theta]
        decide
      rw [hval] at h1
      exact False.elim (hnsq2 (φ β₀) h1)
  · have hη_norm : Algebra.norm ℚ ((η : NumberField.RingOfIntegers K45) : K45) = -1 := by
      simp [η, bp, hu₁_coe, hu₁_norm]
    rw [hη_norm] at hnorm_eq
    nlinarith [sq_nonneg (Algebra.norm ℚ (β₀ : K45))]
  · have hη_norm : Algebra.norm ℚ ((η : NumberField.RingOfIntegers K45) : K45) = -1 := by
      have hcoe : ((η : NumberField.RingOfIntegers K45) : K45) = eps1_45 * eps2_45 := by
        simp [η, bp, hu₁_coe, hu₂_coe]
      rw [hcoe, map_mul, hu₁_norm, hu₂_norm]; norm_num
    rw [hη_norm] at hnorm_eq
    nlinarith [sq_nonneg (Algebra.norm ℚ (β₀ : K45))]
  · have hη_norm : Algebra.norm ℚ ((η : NumberField.RingOfIntegers K45) : K45) = -1 := by
      have hcoe : ((η : NumberField.RingOfIntegers K45) : K45) = -1 := by simp [η, bp]
      rw [hcoe, hnorm_neg1]
    rw [hη_norm] at hnorm_eq
    nlinarith [sq_nonneg (Algebra.norm ℚ (β₀ : K45))]
  · have hη_norm : Algebra.norm ℚ ((η : NumberField.RingOfIntegers K45) : K45) = -1 := by
      have hcoe : ((η : NumberField.RingOfIntegers K45) : K45) = (-1) * eps2_45 := by
        simp [η, bp, hu₂_coe]
      rw [hcoe, map_mul, hnorm_neg1, hu₂_norm]; norm_num
    rw [hη_norm] at hnorm_eq
    nlinarith [sq_nonneg (Algebra.norm ℚ (β₀ : K45))]
  · have hη_eq : (η : NumberField.RingOfIntegers K45) = -(u₁ : NumberField.RingOfIntegers K45) := by
      simp [η, bp]
    by_cases hrm2 : r = -2
    · rcases hmod5_kill (-1) (by decide) (by omega) with ⟨φ, hφ_theta, h1⟩
      have hval : φ (η : NumberField.RingOfIntegers K45) = 2 := by
        rw [hη_eq, hu₁_O]
        simp only [map_neg, map_sub, map_add, map_mul, map_pow, map_ofNat, hφ_theta]
        decide
      rw [hval] at h1
      exact False.elim (hnsq2 (φ β₀) h1)
    · rcases hmod5_kill (-2) (by decide) (fun h => hrm2 h.symm) with ⟨φ, hφ_theta, h1⟩
      have hval : φ (η : NumberField.RingOfIntegers K45) = 3 := by
        rw [hη_eq, hu₁_O]
        simp only [map_neg, map_sub, map_add, map_mul, map_pow, map_ofNat, hφ_theta]
        decide
      rw [hval] at h1
      exact False.elim (hnsq3 (φ β₀) h1)
  · have hη_eq : (η : NumberField.RingOfIntegers K45) =
        -(u₁ : NumberField.RingOfIntegers K45) * (u₂ : NumberField.RingOfIntegers K45) := by
      simp [η, bp]
    by_cases hrm2 : r = -2
    · rcases hmod5_kill (-1) (by decide) (by omega) with ⟨φ, hφ_theta, h1⟩
      have hval : φ (η : NumberField.RingOfIntegers K45) = 3 := by
        rw [hη_eq, hu₁_O, hu₂_O]
        simp only [map_neg, map_sub, map_add, map_mul, map_pow, map_ofNat, hφ_theta]
        decide
      rw [hval] at h1
      exact False.elim (hnsq3 (φ β₀) h1)
    · rcases hmod5_kill (-2) (by decide) (fun h => hrm2 h.symm) with ⟨φ, hφ_theta, h1⟩
      have hval : φ (η : NumberField.RingOfIntegers K45) = 2 := by
        rw [hη_eq, hu₁_O, hu₂_O]
        simp only [map_neg, map_sub, map_add, map_mul, map_pow, map_ofNat, hφ_theta]
        decide
      rw [hval] at h1
      exact False.elim (hnsq2 (φ β₀) h1)

end SingmastersConjecture
