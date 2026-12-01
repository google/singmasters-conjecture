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
# Signature `(1, 2)` of the Quintic Number Field `K45`

Proves `quintic_signature_1_2`: `K45 = ℚ(θ)` has `1` real place and `2` complex places,
along with shared quintic helper lemmas in `QuinticAux`.
-/

@[expose] public section

namespace SingmastersConjecture

namespace QuinticAux

/-- `polyF45 R` has degree `5` over any nontrivial commutative ring `R`. -/
lemma polyF45_natDegree (R : Type*) [CommRing R] [Nontrivial R] : (polyF45 R).natDegree = 5 := by
  unfold polyF45; compute_degree!

/-- `polyF45 R` is nonzero over any nontrivial commutative ring `R`. -/
lemma polyF45_ne_zero (R : Type*) [CommRing R] [Nontrivial R] : polyF45 R ≠ 0 := fun h => by
  have := polyF45_natDegree R; rw [h, Polynomial.natDegree_zero] at this; omega

/-- `polyF45 R` is monic over any commutative ring `R`. -/
lemma polyF45_monic (R : Type*) [CommRing R] : (polyF45 R).Monic := by
  unfold polyF45; monicity!

/-- Minimal polynomial relation satisfied by `theta45` in `K45`. -/
lemma theta45_rel : theta45 ^ 5 - 5 * theta45 ^ 3 + 4 * theta45 + 5 = 0 := by
  have h : Polynomial.eval₂ (AdjoinRoot.of (polyF45 ℚ)) theta45
      (Polynomial.X ^ 5 - 5 * Polynomial.X ^ 3 + 4 * Polynomial.X + 5) = 0 :=
    AdjoinRoot.eval₂_root (polyF45 ℚ)
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat] at h
  exact h

/-- `[K45 : ℚ] = 5`. -/
lemma finrank_K45 : Module.finrank ℚ K45 = 5 := by
  rw [(AdjoinRoot.powerBasis (polyF45_ne_zero ℚ)).finrank, AdjoinRoot.powerBasis_dim,
    polyF45_natDegree]

/-- Power basis `(1, θ, θ², θ³, θ⁴)` of `K45` over `ℚ`. -/
noncomputable def basisK45 : Module.Basis (Fin 5) ℚ K45 :=
  (AdjoinRoot.powerBasis (polyF45_ne_zero ℚ)).basis.reindex
    (finCongr (by rw [AdjoinRoot.powerBasis_dim, polyF45_natDegree]))

/-- Evaluation of `basisK45` on `i : Fin 5`. -/
lemma basisK45_apply (i : Fin 5) : basisK45 i = theta45 ^ (i : ℕ) := by
  simp [basisK45, AdjoinRoot.powerBasis_gen, theta45]

/-- Companion matrix of `polyF45` in the basis `(1, θ, θ², θ³, θ⁴)`. -/
def companionMat45 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 0, -5; 1, 0, 0, 0, -4; 0, 1, 0, 0, 0; 0, 0, 1, 0, 5; 0, 0, 0, 1, 0]

/-- Multiplication by `theta45` in `basisK45` is `companionMat45`. -/
lemma leftMulMatrix_theta45 :
    Algebra.leftMulMatrix basisK45 theta45 = companionMat45.map (Int.castRingHom ℚ) := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  have hcol : theta45 * basisK45 j =
      ∑ k : Fin 5, ((companionMat45.map (Int.castRingHom ℚ)) k j) • basisK45 k := by
    fin_cases j <;> simp [Fin.sum_univ_five, basisK45_apply, companionMat45, Algebra.smul_def,
      Int.coe_castRingHom]
    · ring
    · ring
    · ring
    · linear_combination theta45_rel
  rw [hcol, map_sum, Finsupp.finsetSum_apply]
  simp [map_smul, basisK45.repr_self, Finsupp.single_apply]

/-- Two-step cofactor expansion for `5 × 5` determinants down to `3 × 3` minors. -/
lemma det5_eq {R : Type*} [CommRing R] (A : Matrix (Fin 5) (Fin 5) R) :
    A.det = ∑ i : Fin 5, ∑ j : Fin 4,
      (-1 : R) ^ (i : ℕ) * A 0 i * ((-1 : R) ^ (j : ℕ) * A 1 (i.succAbove j) *
        ((A.submatrix Fin.succ i.succAbove).submatrix Fin.succ j.succAbove).det) := by
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.det_succ_row_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one]

/-- Norm of `a₀ + a₁ θ + a₂ θ² + a₃ θ³` as an integer determinant. -/
lemma norm_deg3_K45 (a₀ a₁ a₂ a₃ : ℤ) :
    Algebra.norm ℚ ((a₀ : K45) + (a₁ : K45) * theta45 + (a₂ : K45) * theta45 ^ 2 +
      (a₃ : K45) * theta45 ^ 3) =
      (((a₀ • (1 : Matrix (Fin 5) (Fin 5) ℤ) + a₁ • companionMat45 + a₂ • companionMat45 ^ 2 +
        a₃ • companionMat45 ^ 3).det : ℤ) : ℚ) := by
  have hx : (a₀ : K45) + (a₁ : K45) * theta45 + (a₂ : K45) * theta45 ^ 2 +
      (a₃ : K45) * theta45 ^ 3 =
      (a₀ : ℤ) • (1 : K45) + (a₁ : ℤ) • theta45 + (a₂ : ℤ) • theta45 ^ 2 +
      (a₃ : ℤ) • theta45 ^ 3 := by
    simp [zsmul_eq_mul]
  rw [hx, Algebra.norm_eq_matrix_det basisK45]
  have hm : Algebra.leftMulMatrix basisK45 ((a₀ : ℤ) • (1 : K45) + (a₁ : ℤ) • theta45 +
      (a₂ : ℤ) • theta45 ^ 2 + (a₃ : ℤ) • theta45 ^ 3) =
      (Int.castRingHom ℚ).mapMatrix (a₀ • 1 + a₁ • companionMat45 + a₂ • companionMat45 ^ 2 +
        a₃ • companionMat45 ^ 3) := by
    simp only [map_add, map_zsmul, map_one, map_pow, leftMulMatrix_theta45]
    rfl
  rw [hm, ← RingHom.map_det, Int.coe_castRingHom]

/-- Norm of `a - θ` in `K45` equals `polyF45(a)`. -/
lemma norm_sub_K45 (a : ℚ) :
    Algebra.norm ℚ ((a : K45) - theta45) = a ^ 5 - 5 * a ^ 3 + 4 * a + 5 := by
  have hx : (a : K45) - theta45 = a • 1 - theta45 := by simp [Algebra.smul_def]
  rw [hx, Algebra.norm_eq_matrix_det basisK45, map_sub, map_smul, map_one, leftMulMatrix_theta45]
  let M : Matrix (Fin 5) (Fin 5) ℚ :=
    !![a, 0, 0, 0, 5; -1, a, 0, 0, 4; 0, -1, a, 0, 0; 0, 0, -1, a, -5; 0, 0, 0, -1, a]
  have hM : a • (1 : Matrix (Fin 5) (Fin 5) ℚ) - companionMat45.map (Int.castRingHom ℚ) = M := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, companionMat45]
  let M0 : Matrix (Fin 4) (Fin 4) ℚ :=
    !![a, 0, 0, 4; -1, a, 0, 0; 0, -1, a, -5; 0, 0, -1, a]
  let M4 : Matrix (Fin 4) (Fin 4) ℚ :=
    !![-1, a, 0, 0; 0, -1, a, 0; 0, 0, -1, a; 0, 0, 0, -1]
  have h0 : M.submatrix Fin.succ (0 : Fin 5).succAbove = M0 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h4 : M.submatrix Fin.succ (4 : Fin 5).succAbove = M4 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have d0 : M0.det = a ^ 4 - 5 * a ^ 2 + 4 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    have s0 : M0.submatrix Fin.succ (0 : Fin 4).succAbove = !![a, 0, 0; -1, a, -5;
        0, -1, a] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    have s3 : M0.submatrix Fin.succ (3 : Fin 4).succAbove = !![-1, a, 0; 0, -1, a;
        0, 0, -1] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    have c0 : M0 0 0 = a := rfl; have c1 : M0 0 1 = 0 := rfl
    have c2 : M0 0 2 = 0 := rfl; have c3 : M0 0 3 = 4 := rfl
    rw [c0, c1, c2, c3, s0, s3]
    simp only [mul_zero, zero_mul, add_zero, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num; ring
  have d4 : M4.det = 1 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    have s0 : M4.submatrix Fin.succ (0 : Fin 4).succAbove = !![-1, a, 0; 0, -1, a;
        0, 0, -1] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    have s1 : M4.submatrix Fin.succ (1 : Fin 4).succAbove = !![0, a, 0; 0, -1, a;
        0, 0, -1] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    have c0 : M4 0 0 = -1 := rfl; have c1 : M4 0 1 = a := rfl
    have c2 : M4 0 2 = 0 := rfl; have c3 : M4 0 3 = 0 := rfl
    rw [c0, c1, c2, c3, s0, s1]
    simp only [mul_zero, zero_mul, add_zero, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  rw [hM, Matrix.det_succ_row_zero, Fin.sum_univ_five]
  have e0 : M 0 0 = a := rfl; have e1 : M 0 1 = 0 := rfl; have e2 : M 0 2 = 0 := rfl
  have e3 : M 0 3 = 0 := rfl; have e4 : M 0 4 = 5 := rfl
  rw [e0, e1, e2, e3, e4, h0, h4, d0, d4]; norm_num; ring

/-- Torsion units of `𝒪_{K45}` are exactly `±1`. -/
lemma torsion_mem_iff [Fact (Irreducible (polyF45 ℚ))]
    (z : (NumberField.RingOfIntegers K45)ˣ) :
    z ∈ NumberField.Units.torsion K45 ↔ z = 1 ∨ z = -1 := by
  have ht := NumberField.Units.torsionOrder_eq_two_of_odd_finrank (K := K45)
    (by rw [finrank_K45]; exact ⟨2, rfl⟩)
  rw [← NumberField.Units.rootsOfUnity_eq_torsion, ht, mem_rootsOfUnity]
  constructor
  · intro hz
    have hval : (z : NumberField.RingOfIntegers K45) ^ 2 = 1 := by
      simpa using congrArg Units.val hz
    rcases sq_eq_one_iff.mp hval with h | h
    · exact Or.inl (Units.ext h)
    · exact Or.inr (Units.ext h)
  · rintro (rfl | rfl) <;> simp

/-- Unpacks the real place `w₀` and two complex places `w₁, w₂` of `K45` and product formula. -/
lemma places_K45 [Fact (Irreducible (polyF45 ℚ))]
    (h_real : NumberField.InfinitePlace.nrRealPlaces K45 = 1)
    (h_cplx : NumberField.InfinitePlace.nrComplexPlaces K45 = 2) :
    ∃ w₀ w₁ w₂ : NumberField.InfinitePlace K45,
      w₀.IsReal ∧ w₁.IsComplex ∧ w₂.IsComplex ∧ w₀ ≠ w₁ ∧ w₀ ≠ w₂ ∧ w₁ ≠ w₂ ∧
      w₀.mult = 1 ∧ w₁.mult = 2 ∧ w₂.mult = 2 ∧
      (∀ w : NumberField.InfinitePlace K45, w = w₀ ∨ w = w₁ ∨ w = w₂) ∧
      (∀ x : K45, |Algebra.norm ℚ x| = 1 →
        Real.log (w₀ x) + 2 * Real.log (w₁ x) + 2 * Real.log (w₂ x) = 0) := by
  classical
  obtain ⟨⟨w₀, hw₀⟩, _⟩ := Fintype.card_eq_one_iff.mp h_real
  let eC : {w : NumberField.InfinitePlace K45 // w.IsComplex} ≃ Fin 2 :=
    Fintype.equivFinOfCardEq h_cplx
  let w₁ := (eC.symm 0).1; let w₂ := (eC.symm 1).1
  have hw₁ : w₁.IsComplex := (eC.symm 0).2
  have hw₂ : w₂.IsComplex := (eC.symm 1).2
  have h12 : w₁ ≠ w₂ := fun h => by have := eC.symm.injective (Subtype.ext h); cases this
  have h01 : w₀ ≠ w₁ := fun h =>
    (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr hw₁) (h ▸ hw₀)
  have h02 : w₀ ≠ w₂ := fun h =>
    (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr hw₂) (h ▸ hw₀)
  have hm0 : w₀.mult = 1 := NumberField.InfinitePlace.mult_isReal ⟨w₀, hw₀⟩
  have hm1 : w₁.mult = 2 := NumberField.InfinitePlace.mult_isComplex ⟨w₁, hw₁⟩
  have hm2 : w₂.mult = 2 := NumberField.InfinitePlace.mult_isComplex ⟨w₂, hw₂⟩
  have huniv : (Finset.univ : Finset (NumberField.InfinitePlace K45)) = {w₀, w₁, w₂} := by
    symm; apply Finset.eq_univ_of_card
    have hcard : (Finset.univ : Finset (NumberField.InfinitePlace K45)).card = 3 := by
      rw [Finset.card_univ, NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
        h_real, h_cplx]
    rw [← Finset.card_univ, hcard, Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  refine ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, h01, h02, h12, hm0, hm1, hm2, fun w => by
      have hw := Finset.mem_univ w
      rwa [huniv, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw,
    fun x hx => ?_⟩
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx
  have hp0 : 0 < w₀ x := NumberField.InfinitePlace.pos_iff.mpr hx0
  have hprod := NumberField.InfinitePlace.prod_eq_abs_norm x
  rw [huniv, Finset.prod_insert (by simp [h01, h02]), Finset.prod_insert (by simp [h12]),
    Finset.prod_singleton, hm0, hm1, hm2, pow_one, hx, Rat.cast_one] at hprod
  have hlog := congrArg Real.log hprod
  have hp1 : 0 < w₁ x := NumberField.InfinitePlace.pos_iff.mpr hx0
  have hp2 : 0 < w₂ x := NumberField.InfinitePlace.pos_iff.mpr hx0
  rw [Real.log_one, Real.log_mul hp0.ne' (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog; linarith

/-- Evaluation homomorphism `𝒪_{K45} →+* ZMod q` at a root `a` mod `q` of `polyF45`. -/
lemma eval_zmod_K45 [Fact (Irreducible (polyF45 ℚ))]
    (h_ok : integralClosure ℤ K45 = ZTheta45) (q : ℕ) (a : ℤ)
    (hdvd : (q : ℤ) ∣ a ^ 5 - 5 * a ^ 3 + 4 * a + 5) :
    let θO : NumberField.RingOfIntegers K45 :=
      ⟨theta45, h_ok ▸ Algebra.subset_adjoin (Set.mem_singleton theta45)⟩
    ∃ φ : NumberField.RingOfIntegers K45 →+* ZMod q,
      φ θO = (a : ZMod q) ∧ Function.Surjective φ ∧
      RingHom.ker φ = Ideal.span {(q : NumberField.RingOfIntegers K45),
        (a : NumberField.RingOfIntegers K45) - θO} ∧
      (Nat.Prime q →
        (Ideal.span {(q : NumberField.RingOfIntegers K45),
          (a : NumberField.RingOfIntegers K45) - θO}).IsMaximal ∧
        Ideal.absNorm (Ideal.span {(q : NumberField.RingOfIntegers K45),
          (a : NumberField.RingOfIntegers K45) - θO}) = q) := by
  intro θO
  have haevalQ : Polynomial.aeval theta45 (polyF45 ℚ) = 0 := by
    simpa [polyF45, Polynomial.aeval_X, map_ofNat] using theta45_rel
  have haevalZ : Polynomial.aeval theta45 (polyF45 ℤ) = 0 := by
    rw [← Polynomial.aeval_map_algebraMap ℚ theta45 (polyF45 ℤ)]
    simpa [polyF45] using haevalQ
  have h_int : IsIntegral ℤ theta45 := ⟨polyF45 ℤ, polyF45_monic ℤ, haevalZ⟩
  have hminQ : minpoly ℚ theta45 = polyF45 ℚ :=
    (minpoly.eq_of_irreducible_of_monic Fact.out haevalQ (polyF45_monic ℚ)).symm
  have hminZ : minpoly ℤ theta45 = polyF45 ℤ := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    have hfrac := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h_int
    change Polynomial.map (algebraMap ℤ ℚ) (minpoly ℤ theta45) =
      Polynomial.map (algebraMap ℤ ℚ) (polyF45 ℤ)
    rw [← hfrac, hminQ]; simp [polyF45]
  let e : NumberField.RingOfIntegers K45 ≃ₐ[ℤ] AdjoinRoot (minpoly ℤ theta45) :=
    (Subalgebra.equivOfEq (integralClosure ℤ K45) ZTheta45 h_ok).trans
      (minpoly.equivAdjoin h_int).symm
  have he_symm : e.symm (AdjoinRoot.root (minpoly ℤ theta45)) = θO := by
    apply Subtype.ext
    change ((minpoly.equivAdjoin h_int (AdjoinRoot.root (minpoly ℤ theta45)) : ZTheta45) : K45) =
      theta45
    rw [minpoly.coe_equivAdjoin]; simp [AdjoinRoot.Minpoly.toAdjoin]
  have he_θ : e θO = AdjoinRoot.root (minpoly ℤ theta45) := by
    rw [← he_symm, AlgEquiv.apply_symm_apply]
  have heval : Polynomial.eval₂ (Int.castRingHom (ZMod q)) (a : ZMod q)
      (minpoly ℤ theta45) = 0 := by
    rw [hminZ, polyF45]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat]
    have h0 : ((a ^ 5 - 5 * a ^ 3 + 4 * a + 5 : ℤ) : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdvd
    push_cast at h0; exact h0
  let liftφ := AdjoinRoot.lift (Int.castRingHom (ZMod q)) (a : ZMod q) heval
  let φ : NumberField.RingOfIntegers K45 →+* ZMod q := liftφ.comp e.toRingHom
  have hφ_θ : φ θO = (a : ZMod q) := by
    change liftφ (e θO) = _; rw [he_θ, AdjoinRoot.lift_root]
  have hφ_surj : Function.Surjective φ := fun z => by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z; exact ⟨n, map_intCast φ n⟩
  have hφ_ker : RingHom.ker φ =
      Ideal.span {(q : NumberField.RingOfIntegers K45),
        (a : NumberField.RingOfIntegers K45) - θO} := by
    apply le_antisymm
    · intro x hx
      obtain ⟨g, hg⟩ := AdjoinRoot.mk_surjective (e x)
      have hgx : Polynomial.eval₂ (Int.castRingHom (ZMod q)) (a : ZMod q) g = 0 := by
        have h1 : liftφ (e x) = 0 := hx
        rw [← hg] at h1; simpa [liftφ] using h1
      have hga : ((g.eval a : ℤ) : ZMod q) = 0 := by
        have hhom := Polynomial.hom_eval₂ g (RingHom.id ℤ) (Int.castRingHom (ZMod q)) a
        rw [show (Int.castRingHom (ZMod q)).comp (RingHom.id ℤ) = Int.castRingHom (ZMod q) from
          rfl] at hhom
        change (Int.castRingHom (ZMod q)) (g.eval a) = 0
        rw [Polynomial.eval, hhom]; exact hgx
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (g.eval a) q).mp hga
      obtain ⟨h, hh⟩ := Polynomial.dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot] :
        (g - Polynomial.C (g.eval a)).IsRoot a)
      have hg_split : g = Polynomial.C k * Polynomial.C (q : ℤ) +
          (-h) * (Polynomial.C a - Polynomial.X) := by
        have h1 := eq_add_of_sub_eq' hh; rw [h1, hk, map_mul]; ring
      let ψ : Polynomial ℤ →+* NumberField.RingOfIntegers K45 :=
        e.symm.toRingHom.comp (AdjoinRoot.mk (minpoly ℤ theta45))
      have hψg : ψ g = x := by
        change e.symm (AdjoinRoot.mk (minpoly ℤ theta45) g) = x
        rw [hg, AlgEquiv.symm_apply_apply]
      have hψ_C : ∀ n : ℤ, ψ (Polynomial.C n) = n := fun n => by
        change e.symm (AdjoinRoot.of (minpoly ℤ theta45) n) = n
        rw [show AdjoinRoot.of (minpoly ℤ theta45) n =
          (n : AdjoinRoot (minpoly ℤ theta45)) from
          map_intCast (AdjoinRoot.of (minpoly ℤ theta45)) n, map_intCast]
      have hx_eq : x = (k : NumberField.RingOfIntegers K45) * q +
          ψ (-h) * ((a : NumberField.RingOfIntegers K45) - θO) := by
        rw [← hψg]; conv_lhs => rw [hg_split]
        simp only [map_add, map_mul, map_sub, hψ_C, Int.cast_natCast]
        change (k : NumberField.RingOfIntegers K45) * q +
          ψ (-h) * (a - e.symm (AdjoinRoot.root (minpoly ℤ theta45))) = _
        rw [he_symm]
      rw [hx_eq]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _
          (Set.mem_singleton _))))
    · rw [Ideal.span_le]; rintro y (rfl | rfl) <;>
        simp [RingHom.mem_ker, hφ_θ]
  refine ⟨φ, hφ_θ, hφ_surj, hφ_ker, fun hq => ?_⟩
  have : Fact q.Prime := ⟨hq⟩
  let eQ := RingHom.quotientKerEquivOfSurjective hφ_surj
  rw [← hφ_ker]
  exact ⟨(Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr
      (eQ.toMulEquiv.isField (Field.toIsField (ZMod q))),
    by rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_congr eQ.toEquiv,
      Nat.card_zmod]⟩

end QuinticAux

/-- `K45 = ℚ(θ)` has signature `(1, 2)`: one real embedding and two pairs of complex embeddings. -/
theorem quintic_signature_1_2 [Fact (Irreducible (polyF45 ℚ))] :
    NumberField.InfinitePlace.nrRealPlaces K45 = 1 ∧
    NumberField.InfinitePlace.nrComplexPlaces K45 = 2 :=
by
  have hEvalR : ∀ x : ℝ, (polyF45 ℝ).eval x = x ^ 5 - 5 * x ^ 3 + 4 * x + 5 := fun x => by
    simp [polyF45]
  have hpos : ∀ x : ℝ, -2 ≤ x → 0 < (polyF45 ℝ).eval x := by
    intro x hx; rw [hEvalR]
    by_cases h2 : 2 ≤ x
    · have : 0 ≤ x := by linarith
      have : 0 ≤ x ^ 2 - 1 := by nlinarith
      have : 0 ≤ x ^ 2 - 4 := by nlinarith
      have : 0 ≤ x * (x ^ 2 - 1) * (x ^ 2 - 4) := by positivity
      linarith [show x ^ 5 - 5 * x ^ 3 + 4 * x + 5 = x * (x ^ 2 - 1) * (x ^ 2 - 4) + 5 by ring]
    · by_cases h1 : 1 ≤ x
      · have : 0 ≤ x := by linarith
        have : 0 ≤ x * (x ^ 2 - 5 / 2) ^ 2 := by positivity
        linarith [show x ^ 5 - 5 * x ^ 3 + 4 * x + 5 =
          5 - 9 / 4 * x + x * (x ^ 2 - 5 / 2) ^ 2 by ring]
      · by_cases hm1 : -1 ≤ x
        · have : 0 ≤ x + 1 := by linarith
          have : 0 ≤ 1 - x ^ 2 := by nlinarith
          have : 0 ≤ 4 - x ^ 2 := by nlinarith
          have : 0 ≤ 5 - x ^ 2 := by nlinarith
          have : 0 ≤ (x + 1) * (1 - x ^ 2) * (4 - x ^ 2) + x ^ 2 * (5 - x ^ 2) := by positivity
          linarith [show x ^ 5 - 5 * x ^ 3 + 4 * x + 5 =
            (x + 1) * (1 - x ^ 2) * (4 - x ^ 2) + x ^ 2 * (5 - x ^ 2) + 1 by ring]
        · have : 0 ≤ -x := by linarith
          have : 0 ≤ x ^ 2 - 1 := by nlinarith
          have : 0 ≤ 4 - x ^ 2 := by nlinarith
          have : 0 ≤ (-x) * (x ^ 2 - 1) * (4 - x ^ 2) := by positivity
          linarith [show x ^ 5 - 5 * x ^ 3 + 4 * x + 5 =
            (-x) * (x ^ 2 - 1) * (4 - x ^ 2) + 5 by ring]
  have hmono : ∀ x y : ℝ, x < y → y ≤ -2 → (polyF45 ℝ).eval x < (polyF45 ℝ).eval y := by
    intro x y hxy hy; rw [hEvalR, hEvalR]
    set u : ℝ := -2 - x; set v : ℝ := -2 - y
    have hv : 0 ≤ v := by linarith
    have hu : 0 ≤ u := by linarith
    have huv : 0 < u - v := by linarith
    let Q : ℝ := u ^ 4 + u ^ 3 * v + 10 * u ^ 3 + u ^ 2 * v ^ 2 + 10 * u ^ 2 * v +
      35 * u ^ 2 + u * v ^ 3 + 10 * u * v ^ 2 + 35 * u * v + 50 * u +
      v ^ 4 + 10 * v ^ 3 + 35 * v ^ 2 + 50 * v + 24
    have hdiff : (y ^ 5 - 5 * y ^ 3 + 4 * y + 5) - (x ^ 5 - 5 * x ^ 3 + 4 * x + 5) =
        (u - v) * Q := by simp only [Q, u, v]; ring
    have hQ : 0 < Q := by simp only [Q]; positivity
    linarith [mul_pos huv hQ]
  have h0mem : (0 : ℝ) ∈ Set.Icc ((polyF45 ℝ).eval (-3)) ((polyF45 ℝ).eval (-2)) := by
    rw [hEvalR, hEvalR]; constructor <;> norm_num
  obtain ⟨ρ₀, _, hρ₀⟩ := intermediate_value_Icc (by norm_num : (-3 : ℝ) ≤ -2)
    (Polynomial.continuous (polyF45 ℝ)).continuousOn h0mem
  have hρ₀_uniq : ∀ x : ℝ, (polyF45 ℝ).eval x = 0 → x = ρ₀ := by
    intro x hx
    have hρ_lt : ρ₀ < -2 := by by_contra h; push Not at h; linarith [hpos ρ₀ h, hρ₀]
    have hx_lt : x < -2 := by by_contra h; push Not at h; linarith [hpos x h, hx]
    rcases lt_trichotomy x ρ₀ with hlt | rfl | hgt
    · linarith [hmono x ρ₀ hlt hρ_lt.le, hx, hρ₀]
    · rfl
    · linarith [hmono ρ₀ x hgt hx_lt.le, hx, hρ₀]
  have h_eval₂ : Polynomial.eval₂ (Rat.castHom ℝ) ρ₀ (polyF45 ℚ) = 0 := by
    simpa [polyF45, hEvalR] using hρ₀
  let φ₀ : K45 →+* ℂ := Complex.ofRealHom.comp (AdjoinRoot.lift (Rat.castHom ℝ) ρ₀ h_eval₂)
  have hφ₀_real : NumberField.ComplexEmbedding.IsReal φ₀ := by
    rw [NumberField.ComplexEmbedding.isReal_iff]
    exact RingHom.ext fun z => by
      rw [NumberField.ComplexEmbedding.conjugate_coe_eq]
      simp [φ₀]
  have hreal_uniq : ∀ (ψ : K45 →+* ℂ), NumberField.ComplexEmbedding.IsReal ψ → ψ = φ₀ := by
    intro ψ hψ
    have hψR_root : (polyF45 ℝ).eval (hψ.embedding theta45) = 0 := by
      rw [hEvalR]
      simpa [map_ofNat] using congrArg hψ.embedding QuinticAux.theta45_rel
    have hψ_root : ψ theta45 = φ₀ theta45 := by
      rw [show φ₀ theta45 = (ρ₀ : ℂ) by simp [φ₀, theta45], ← hρ₀_uniq _ hψR_root]
      exact (NumberField.ComplexEmbedding.IsReal.coe_embedding_apply hψ theta45).symm
    exact AdjoinRoot.ringHom_ext (RingHom.ext_rat _ _) hψ_root
  classical
  have h_real : NumberField.InfinitePlace.nrRealPlaces K45 = 1 := by
    rw [← NumberField.InfinitePlace.card_real_embeddings K45, Fintype.card_eq_one_iff]
    exact ⟨⟨φ₀, hφ₀_real⟩, fun ⟨ψ, hψ⟩ => Subtype.ext (hreal_uniq ψ hψ)⟩
  have h_cplx : NumberField.InfinitePlace.nrComplexPlaces K45 = 2 := by
    have h_tot : Fintype.card (K45 →+* ℂ) = 5 := by
      rw [NumberField.Embeddings.card K45 ℂ, QuinticAux.finrank_K45]
    have h_compl := Fintype.card_subtype_compl (fun φ : K45 →+* ℂ =>
      NumberField.ComplexEmbedding.IsReal φ)
    have h_ce : 2 * NumberField.InfinitePlace.nrComplexPlaces K45 = _ :=
      (NumberField.InfinitePlace.card_complex_embeddings K45).symm
    have h_re : NumberField.InfinitePlace.nrRealPlaces K45 = _ :=
      (NumberField.InfinitePlace.card_real_embeddings K45).symm
    omega
  exact ⟨h_real, h_cplx⟩

end SingmastersConjecture
