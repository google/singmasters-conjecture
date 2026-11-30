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
public import SingmastersConjecture.FourFive.Baker.Hecke.Defs

@[expose] public section

namespace SingmastersConjecture

theorem ideal_class_unit_orbit_unfolding (N : Type) [Field N] [NumberField N]
    (hplaces : 2 ≤ NumberField.InfinitePlace.nrRealPlaces N +
      NumberField.InfinitePlace.nrComplexPlaces N)
    (s : ℝ) (hs : 0 < s)
    (a : nonZeroDivisors (Ideal (NumberField.RingOfIntegers N)))
    (α : {I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers N)) //
        ClassGroup.mk0 I = (ClassGroup.mk0 a)⁻¹} → NumberField.RingOfIntegers N)
    (hα : ∀ I, (a : Ideal (NumberField.RingOfIntegers N)) *
        (I.1 : Ideal (NumberField.RingOfIntegers N)) = Ideal.span {α I}) :
    ENNReal.ofReal (NumberField.Units.torsionOrder N : ℝ) *
      ∑' I : {I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers N)) //
          ClassGroup.mk0 I = (ClassGroup.mk0 a)⁻¹},
        heckeMellinIntegral N s ((α I : NumberField.RingOfIntegers N) : N) =
    ENNReal.ofReal
      (((Module.finrank ℚ N : ℝ) * (2 : ℝ) ^ (NumberField.InfinitePlace.nrRealPlaces N) *
        NumberField.Units.regulator N) / 2) *
      ∫⁻ t : ℝ,
        (∫⁻ z' in Set.univ.pi (fun _ : Fin (NumberField.Units.rank N) => Set.Ico (0 : ℝ) 1),
          ∑' β : {x : NumberField.RingOfIntegers N //
              x ∈ (a : Ideal (NumberField.RingOfIntegers N)) ∧ x ≠ 0},
            ENNReal.ofReal (Real.exp (-Real.pi * ∑ w : NumberField.InfinitePlace N,
              (w.mult : ℝ) * heckeUnitParam N t z' w *
                (w ((β.1 : NumberField.RingOfIntegers N) : N)) ^ 2))) *
        ENNReal.ofReal (Real.exp ((Module.finrank ℚ N : ℝ) * s * t / 2)) :=
by
  classical
  have _ := hs
  set D : ℕ := Module.finrank ℚ N
  set r₁ : ℕ := NumberField.InfinitePlace.nrRealPlaces N
  set r₂ : ℕ := NumberField.InfinitePlace.nrComplexPlaces N
  set r : ℕ := NumberField.Units.rank N
  set R : ℝ := NumberField.Units.regulator N
  set wN : ℕ := NumberField.Units.torsionOrder N
  let Q : Set (Fin r → ℝ) := Set.univ.pi (fun _ : Fin r => Set.Ico (0 : ℝ) 1)
  have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi (fun _ => measurableSet_Ico)
  have hcardP : Fintype.card (NumberField.InfinitePlace N) = r + 1 := by
    have h1 := NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces N
    have hr_def : r = Fintype.card (NumberField.InfinitePlace N) - 1 := rfl
    omega
  obtain ⟨p⟩ : Nonempty (Fin (r + 1) ≃ NumberField.InfinitePlace N) :=
    ⟨(Fintype.equivFinOfCardEq hcardP).symm⟩
  let M_L : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
    Matrix.of fun i k =>
      Fin.cases (1 : ℝ)
        (fun j : Fin r => 2 * Real.log (p i ((NumberField.Units.fundSystem N j :
          NumberField.RingOfIntegers N) : N))) k
  have hML_det : |M_L.det| = ((D : ℝ) * (2 : ℝ) ^ r₁ * R) / 2 := by
    have hcard_eq : r + 1 = r₁ + r₂ := by
      have h1 := NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces N
      omega
    have hpow2 : (2 : ℝ) * (2 : ℝ) ^ r = (2 : ℝ) ^ r₁ * (2 : ℝ) ^ r₂ := by
      rw [← pow_succ', hcard_eq, pow_add]
    let D_mult : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
      Matrix.diagonal (fun i : Fin (r + 1) => ((p i).mult : ℝ))
    have hD_det : D_mult.det = (2 : ℝ) ^ r₂ := by
      rw [Matrix.det_diagonal,
        Equiv.prod_comp p (fun w : NumberField.InfinitePlace N => (w.mult : ℝ)),
        NumberField.InfinitePlace.prod_eq_prod_mul_prod]
      have hreal : (∏ w : {w : NumberField.InfinitePlace N // w.IsReal}, ((w.1).mult : ℝ)) = 1 := by
        refine Finset.prod_eq_one fun w _ => ?_
        rw [NumberField.InfinitePlace.mult_isReal w, Nat.cast_one]
      have hcplx : (∏ w : {w : NumberField.InfinitePlace N // w.IsComplex}, ((w.1).mult : ℝ)) =
          (2 : ℝ) ^ r₂ := by
        have hconst : ∀ w : {w : NumberField.InfinitePlace N // w.IsComplex}, ((w.1).mult : ℝ) =
          2 := by
          intro w; rw [NumberField.InfinitePlace.mult_isComplex w]; norm_num
        simp_rw [hconst, Finset.prod_const, Finset.card_univ]
        rfl
      rw [hreal, hcplx, one_mul]
    let U : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
      Matrix.of fun i k => if i = 0 ∨ i = k then (1 : ℝ) else 0
    have hU_tri : U.BlockTriangular id := by
      intro i k hki
      have hi0 : i ≠ 0 := by intro h0; subst h0; exact not_lt_of_ge (Fin.zero_le k) hki
      have hik : i ≠ k := ne_of_gt hki
      simp only [U, Matrix.of_apply, hi0, hik, or_self, ite_false]
    have hU_det : U.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hU_tri]
      refine Finset.prod_eq_one fun i _ => ?_
      simp only [U, Matrix.of_apply, or_true, ite_true]
    let A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := U * (D_mult * M_L)
    have hA00 : A 0 0 = (D : ℝ) := by
      dsimp only [A, D_mult]; rw [Matrix.mul_apply]
      simp only [Matrix.diagonal_mul, U, Matrix.of_apply, true_or, ite_true, one_mul,
        M_L, Fin.cases_zero, mul_one]
      rw [Equiv.sum_comp p (fun w : NumberField.InfinitePlace N => (w.mult : ℝ))]
      exact_mod_cast NumberField.InfinitePlace.sum_mult_eq (K := N)
    have hA0s : ∀ j : Fin r, A 0 j.succ = 0 := by
      intro j
      dsimp only [A, D_mult]; rw [Matrix.mul_apply]
      simp only [Matrix.diagonal_mul, U, Matrix.of_apply, true_or, ite_true, one_mul,
        M_L, Fin.cases_succ]
      have hfactor : ∑ m : Fin (r + 1), ((p m).mult : ℝ) *
            (2 * Real.log (p m
              ((NumberField.Units.fundSystem N j : NumberField.RingOfIntegers N) : N))) =
          2 * ∑ m : Fin (r + 1), ((p m).mult : ℝ) *
            Real.log (p m ((NumberField.Units.fundSystem N j : NumberField.RingOfIntegers N)
              : N)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      rw [hfactor, Equiv.sum_comp p (fun w : NumberField.InfinitePlace N =>
        (w.mult : ℝ) * Real.log
          (w ((NumberField.Units.fundSystem N j : NumberField.RingOfIntegers N) : N)))]
      have hlog0 := NumberField.Units.sum_mult_mul_log (K := N) (NumberField.Units.fundSystem N j)
      simp only [← NumberField.RingOfIntegers.coe_eq_algebraMap] at hlog0
      rw [hlog0, mul_zero]
    have hAss : ∀ a b : Fin r, A a.succ b.succ =
        2 * (((p a.succ).mult : ℝ) *
          Real.log (p a.succ
            ((NumberField.Units.fundSystem N b : NumberField.RingOfIntegers N) : N))) := by
      intro a b
      dsimp only [A, D_mult]; rw [Matrix.mul_apply]
      simp only [Matrix.diagonal_mul, U, Matrix.of_apply, Fin.succ_ne_zero, false_or,
        M_L, Fin.cases_succ]
      rw [Finset.sum_eq_single a.succ]
      · simp only [ite_true, one_mul]; ring
      · intro m _ hm; simp only [hm.symm, ite_false, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    let B : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun a b =>
      ((p a.succ).mult : ℝ) *
        Real.log (p a.succ ((NumberField.Units.fundSystem N b : NumberField.RingOfIntegers N) : N))
    have hsub : A.submatrix Fin.succ Fin.succ = (2 : ℝ) • B := by
      ext a b; simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, B,
        Matrix.of_apply]
      exact hAss a b
    have hAdet : A.det = (D : ℝ) * (2 : ℝ) ^ r * B.det := by
      rw [Matrix.det_succ_row_zero A, Fin.sum_univ_succ]
      have hrest : ∑ j : Fin r, (-1) ^ (j.succ : ℕ) * A 0 j.succ *
          (A.submatrix Fin.succ j.succ.succAbove).det = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_; rw [hA0s j, mul_zero, zero_mul]
      rw [hrest, add_zero, Fin.val_zero, pow_zero, one_mul, hA00]
      have hsucc0 : (0 : Fin (r + 1)).succAbove = Fin.succ := Fin.succAbove_zero
      rw [hsucc0, hsub, Matrix.det_smul, Fintype.card_fin]; ring
    let w₀ : NumberField.InfinitePlace N := p 0
    let e : {w : NumberField.InfinitePlace N // w ≠ w₀} ≃ Fin r :=
      { toFun := fun w => (p.symm w.1).pred (fun h => w.2 (by rw [← p.apply_symm_apply w.1, h]))
        invFun := fun j => ⟨p j.succ, fun h => Fin.succ_ne_zero j (p.injective h)⟩
        left_inv := fun w =>
          by apply Subtype.ext; dsimp only; rw [Fin.succ_pred, p.apply_symm_apply]
        right_inv := fun j => by dsimp only; simp only [Equiv.symm_apply_apply, Fin.pred_succ] }
    have hBdet : |B.det| = R := by
      dsimp only [R]
      rw [NumberField.Units.regulator_eq_det N w₀ e, ← Matrix.det_reindex_self e]
      have hreidx : Matrix.reindex e e
          (Matrix.of fun (i w : {w : NumberField.InfinitePlace N // w ≠ w₀}) =>
            ((w.1).mult : ℝ) *
              Real.log (w.1 ((algebraMap (NumberField.RingOfIntegers N) N)
                (NumberField.Units.fundSystem N (e i) : NumberField.RingOfIntegers N)))) =
                  B.transpose := by
        ext a b
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
          Matrix.transpose_apply, B, Equiv.apply_symm_apply,
          ← NumberField.RingOfIntegers.coe_eq_algebraMap]
        rfl
      rw [hreidx, Matrix.det_transpose]
    have hmul : A.det = (2 : ℝ) ^ r₂ * M_L.det := by
      simp only [A, Matrix.det_mul, hU_det, hD_det, one_mul]
    have habs : (2 : ℝ) ^ r₂ * |M_L.det| = (D : ℝ) * (2 : ℝ) ^ r * R := by
      have h1 := congrArg abs (hmul.symm.trans hAdet)
      have h2r2 : (0 : ℝ) ≤ (2 : ℝ) ^ r₂ := by positivity
      have hDnn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
      have h2r : (0 : ℝ) ≤ (2 : ℝ) ^ r := by positivity
      rw [abs_mul, abs_of_nonneg h2r2, abs_mul, abs_mul, abs_of_nonneg hDnn,
        abs_of_nonneg h2r, hBdet] at h1
      exact h1
    have h2r2_pos : (0 : ℝ) < (2 : ℝ) ^ r₂ := by positivity
    have h2eq : (2 : ℝ) ^ r₂ * (2 * |M_L.det|) = (2 : ℝ) ^ r₂ * ((D : ℝ) * (2 : ℝ) ^ r₁ * R) := by
      calc (2 : ℝ) ^ r₂ * (2 * |M_L.det|)
          = 2 * ((2 : ℝ) ^ r₂ * |M_L.det|) := by ring
        _ = 2 * ((D : ℝ) * (2 : ℝ) ^ r * R) := by rw [habs]
        _ = (D : ℝ) * (2 * (2 : ℝ) ^ r) * R := by ring
        _ = (D : ℝ) * ((2 : ℝ) ^ r₁ * (2 : ℝ) ^ r₂) * R := by rw [hpow2]
        _ = (2 : ℝ) ^ r₂ * ((D : ℝ) * (2 : ℝ) ^ r₁ * R) := by ring
    linarith [mul_left_cancel₀ h2r2_pos.ne' h2eq]
  have hML_ne : M_L.det ≠ 0 := by
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    have hR_pos : 0 < R := NumberField.Units.regulator_pos N
    exact abs_pos.mp (by rw [hML_det]; positivity)
  have hexp_orthant : ∀ (G : (Fin (r + 1) → ℝ) → ENNReal),
      ∫⁻ y in Set.univ.pi (fun _ : Fin (r + 1) => Set.Ioi (0 : ℝ)), G y =
      ENNReal.ofReal |M_L.det| *
        ∫⁻ v : Fin (r + 1) → ℝ,
          ENNReal.ofReal (∏ i : Fin (r + 1), Real.exp (M_L.mulVec v i)) *
            G (fun i => Real.exp (M_L.mulVec v i)) := by
    intro G
    let f : (Fin (r + 1) → ℝ) → (Fin (r + 1) → ℝ) := fun v i => Real.exp (M_L.mulVec v i)
    let L : (Fin (r + 1) → ℝ) →L[ℝ] (Fin (r + 1) → ℝ) := M_L.toLin'.toContinuousLinearMap
    let f' : (Fin (r + 1) → ℝ) → (Fin (r + 1) → ℝ) →L[ℝ] (Fin (r + 1) → ℝ) := fun v =>
      ((Matrix.diagonal (f v)).toLin'.toContinuousLinearMap).comp L
    have hf_deriv : ∀ v ∈ (Set.univ : Set (Fin (r + 1) → ℝ)),
        HasFDerivWithinAt f (f' v) Set.univ v := by
      intro v _
      have hpi : HasFDerivAt f
          (ContinuousLinearMap.pi fun i : Fin (r + 1) =>
            f v i • ((ContinuousLinearMap.proj (R := ℝ) i).comp L)) v := by
        rw [hasFDerivAt_pi]
        intro i
        let Li : (Fin (r + 1) → ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) i).comp L
        have hLi_apply : ∀ x, Li x = M_L.mulVec x i := fun x => by
          simp only [Li, L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
            LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
        have hcomp := (Real.hasDerivAt_exp (Li v)).comp_hasFDerivAt v Li.hasFDerivAt
        simpa only [Function.comp_def, hLi_apply, f] using hcomp
      have heq : ContinuousLinearMap.pi (fun i : Fin (r + 1) =>
          f v i • ((ContinuousLinearMap.proj (R := ℝ) i).comp L)) = f' v := by
        apply ContinuousLinearMap.ext; intro h; funext i
        simp only [f', L, ContinuousLinearMap.pi_apply, smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec_diagonal,
          smul_eq_mul]
      rw [heq] at hpi
      exact hpi.hasFDerivWithinAt
    have hdet_unit : IsUnit M_L.det := isUnit_iff_ne_zero.mpr hML_ne
    have hM_unit : IsUnit M_L := (Matrix.isUnit_iff_isUnit_det M_L).mpr hdet_unit
    have hf_inj : Set.InjOn f Set.univ := by
      intro v₁ _ v₂ _ hfv
      have hmv : M_L.mulVec v₁ = M_L.mulVec v₂ :=
        by funext i; exact Real.exp_injective (congrFun hfv i)
      exact Matrix.mulVec_injective_of_isUnit hM_unit hmv
    have hf_img : f '' Set.univ = Set.univ.pi (fun _ : Fin (r + 1) => Set.Ioi (0 : ℝ)) := by
      ext y
      simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_pi, true_implies, Set.mem_Ioi]
      constructor
      · rintro ⟨v, rfl⟩ i; exact Real.exp_pos _
      · intro hy
        let u : Fin (r + 1) → ℝ := fun i => Real.log (y i)
        refine ⟨M_L⁻¹.mulVec u, ?_⟩
        funext i
        have hmv : M_L.mulVec (M_L⁻¹.mulVec u) = u := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M_L hdet_unit, Matrix.one_mulVec]
        simp only [f, hmv, u]; exact Real.exp_log (hy i)
    have hf'_det : ∀ v, ENNReal.ofReal |(f' v).det| =
        ENNReal.ofReal |M_L.det| * ENNReal.ofReal (∏ i : Fin (r + 1), f v i) := by
      intro v
      have hdet : (f' v).det = (∏ i : Fin (r + 1), f v i) * M_L.det := by
        change LinearMap.det ((f' v : (Fin (r + 1) → ℝ) →ₗ[ℝ] (Fin (r + 1) → ℝ))) = _
        have hcoe : (f' v : (Fin (r + 1) → ℝ) →ₗ[ℝ] (Fin (r + 1) → ℝ)) =
            (Matrix.diagonal (f v)).toLin'.comp M_L.toLin' := by
          apply LinearMap.ext; intro h; funext i
          simp only [f', L, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
            LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply]
        rw [hcoe, LinearMap.det_comp, LinearMap.det_toLin', LinearMap.det_toLin',
          Matrix.det_diagonal]
      have hprod_nn : 0 ≤ ∏ i : Fin (r + 1), f v i := Finset.prod_nonneg fun i _ =>
        (Real.exp_pos _).le
      rw [hdet, abs_mul, abs_of_nonneg hprod_nn, mul_comm, ENNReal.ofReal_mul (abs_nonneg _)]
    have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
      MeasureTheory.volume MeasurableSet.univ hf_deriv hf_inj G
    rw [hf_img, MeasureTheory.setLIntegral_univ] at hcov
    rw [hcov]
    simp_rw [hf'_det, mul_assoc]
    exact MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have htile : ∀ (F : (Fin r → ℝ) → ENNReal),
      ∫⁻ z' : Fin r → ℝ, F z' =
      ∑' k : Fin r → ℤ, ∫⁻ z' in Q, F (fun j => (k j : ℝ) + z' j) := by
    intro F
    let T : (Fin r → ℤ) → Set (Fin r → ℝ) := fun k =>
      Set.univ.pi (fun j : Fin r => Set.Ico (k j : ℝ) ((k j : ℝ) + 1))
    have hT_meas : ∀ k, MeasurableSet (T k) :=
      fun k => MeasurableSet.univ_pi (fun _ => measurableSet_Ico)
    have hT_disj : Pairwise (Function.onFun Disjoint T) := by
      intro k₁ k₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro z hz₁ hz₂; apply hne; funext j
      have hf1 : ⌊z j⌋ = k₁ j := Int.floor_eq_iff.mpr (hz₁ j (Set.mem_univ j))
      have hf2 : ⌊z j⌋ = k₂ j := Int.floor_eq_iff.mpr (hz₂ j (Set.mem_univ j))
      exact hf1.symm.trans hf2
    have hT_cover : (⋃ k : Fin r → ℤ, T k) = Set.univ := by
      ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨fun j => ⌊z j⌋, fun j _ => ⟨Int.floor_le (z j), Int.lt_floor_add_one (z j)⟩⟩
    have hunion := MeasureTheory.lintegral_iUnion (μ := MeasureTheory.volume) hT_meas hT_disj F
    rw [hT_cover, MeasureTheory.setLIntegral_univ] at hunion
    rw [hunion]
    refine tsum_congr fun k => ?_
    let kR : Fin r → ℝ := fun j => (k j : ℝ)
    rw [← MeasureTheory.lintegral_indicator (hT_meas k) F,
      ← MeasureTheory.lintegral_add_left_eq_self (Set.indicator (T k) F) kR]
    have hind : (fun z' : Fin r → ℝ => Set.indicator (T k) F (kR + z')) =
        Set.indicator Q (fun z' => F (fun j => (k j : ℝ) + z' j)) := by
      funext z'
      have hmem : kR + z' ∈ T k ↔ z' ∈ Q := by
        simp only [T, Q, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico, Pi.add_apply, kR]
        constructor <;> intro h j <;> have hj := h j <;> constructor <;> linarith
      simp only [Set.indicator_apply, hmem]; rfl
    rw [hind, MeasureTheory.lintegral_indicator hQ_meas]
  let ℐa := {I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers N)) //
    ClassGroup.mk0 I = (ClassGroup.mk0 a)⁻¹}
  have hΦ_ex : ∃ Φ : ℐa × (NumberField.Units.torsion N × (Fin r → ℤ)) ≃
      {x : NumberField.RingOfIntegers N //
        x ∈ (a : Ideal (NumberField.RingOfIntegers N)) ∧ x ≠ 0},
      ∀ (I : ℐa) (ζ : NumberField.Units.torsion N) (k : Fin r → ℤ),
        (Φ (I, (ζ, k))).1 =
          (((ζ.1 * ∏ j : Fin r, (NumberField.Units.fundSystem N j) ^ (k j) :
            (NumberField.RingOfIntegers N)ˣ) : NumberField.RingOfIntegers N)) * α I := by
    let ε : NumberField.Units.torsion N × (Fin r → ℤ) → (NumberField.RingOfIntegers N)ˣ :=
      fun ζk => ζk.1.1 * ∏ j : Fin r, (NumberField.Units.fundSystem N j) ^ (ζk.2 j)
    have hα_ne : ∀ I : ℐa, α I ≠ 0 := by
      intro I h0
      have hbot : (a : Ideal (NumberField.RingOfIntegers N)) *
          (I.1 : Ideal (NumberField.RingOfIntegers N)) = ⊥ := by
        rw [hα I, h0, Ideal.span_singleton_zero]
      have hne : (a : Ideal (NumberField.RingOfIntegers N)) *
          (I.1 : Ideal (NumberField.RingOfIntegers N)) ≠ ⊥ := by
        simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero (a * I.1).2
      exact hne hbot
    let toFun : ℐa × (NumberField.Units.torsion N × (Fin r → ℤ)) →
        {x : NumberField.RingOfIntegers N //
          x ∈ (a : Ideal (NumberField.RingOfIntegers N)) ∧ x ≠ 0} :=
      fun q => ⟨((ε q.2 : (NumberField.RingOfIntegers N)ˣ) : NumberField.RingOfIntegers N) * α q.1,
        ⟨by
          have hmemα : α q.1 ∈ (a : Ideal (NumberField.RingOfIntegers N)) := by
            rw [← Ideal.span_singleton_le_iff_mem, ← hα q.1]
            exact Ideal.mul_le_left
          exact Ideal.mul_mem_left _ _ hmemα,
         mul_ne_zero (Units.ne_zero (ε q.2)) (hα_ne q.1)⟩⟩
    have htoFun_inj : Function.Injective toFun := by
      rintro ⟨I₁, ζk₁⟩ ⟨I₂, ζk₂⟩ hq
      have hval : ((ε ζk₁ : (NumberField.RingOfIntegers N)ˣ) : NumberField.RingOfIntegers N) *
        α I₁ =
          ((ε ζk₂ : (NumberField.RingOfIntegers N)ˣ) : NumberField.RingOfIntegers N) * α I₂ :=
        congrArg Subtype.val hq
      have hassoc : Associated (α I₁) (α I₂) := by
        refine ⟨ε ζk₁ * (ε ζk₂)⁻¹, ?_⟩
        calc α I₁ * ((ε ζk₁ * (ε ζk₂)⁻¹ : (NumberField.RingOfIntegers N)ˣ)
          : NumberField.RingOfIntegers N)
            = (((ε ζk₂)⁻¹ : (NumberField.RingOfIntegers N)ˣ) : NumberField.RingOfIntegers N) *
                (((ε ζk₁ : (NumberField.RingOfIntegers N)ˣ) : NumberField.RingOfIntegers N) *
                  α I₁) := by
              simp only [Units.val_mul]; ring
          _ = (((ε ζk₂)⁻¹ : (NumberField.RingOfIntegers N)ˣ) : NumberField.RingOfIntegers N) *
                (((ε ζk₂ : (NumberField.RingOfIntegers N)ˣ) : NumberField.RingOfIntegers N) *
                  α I₂) := by
              rw [hval]
          _ = α I₂ := by
              rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      have hspan : Ideal.span {α I₁} = Ideal.span {α I₂} :=
        Ideal.span_singleton_eq_span_singleton.mpr hassoc
      have hmul_eq : (a : Ideal (NumberField.RingOfIntegers N)) *
        (I₁.1 : Ideal (NumberField.RingOfIntegers N)) =
          (a : Ideal (NumberField.RingOfIntegers N)) *
            (I₂.1 : Ideal (NumberField.RingOfIntegers N)) := by
        rw [hα I₁, hα I₂, hspan]
      have hI_val : (I₁.1 : Ideal (NumberField.RingOfIntegers N)) =
          (I₂.1 : Ideal (NumberField.RingOfIntegers N)) :=
        mul_left_cancel₀ (nonZeroDivisors.ne_zero a.2) hmul_eq
      have hI_eq : I₁ = I₂ := Subtype.ext (Subtype.ext hI_val)
      subst hI_eq
      have hε_eq : ε ζk₁ = ε ζk₂ := Units.ext (mul_right_cancel₀ (hα_ne I₁) hval)
      have hζk_eq : ζk₁ = ζk₂ :=
        (NumberField.Units.exist_unique_eq_mul_prod N (ε ζk₁)).unique rfl hε_eq
      rw [hζk_eq]
    have htoFun_surj : Function.Surjective toFun := by
      rintro ⟨x, hxa, hx0⟩
      rcases Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hxa) with ⟨J, hJ⟩
      have hJ_ne : J ≠ 0 := by
        intro h0
        rw [h0, mul_zero, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] at hJ
        exact hx0 hJ
      let J₀ : nonZeroDivisors (Ideal (NumberField.RingOfIntegers N)) :=
        ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ_ne⟩
      have hmk1 : ClassGroup.mk0 (a * J₀) = 1 := by
        rw [ClassGroup.mk0_eq_one_iff]; refine ⟨⟨x, ?_⟩⟩; simpa [J₀] using hJ.symm
      have hmkJ : ClassGroup.mk0 J₀ = (ClassGroup.mk0 a)⁻¹ := by
        rw [map_mul] at hmk1; exact eq_inv_of_mul_eq_one_right hmk1
      let I : ℐa := ⟨J₀, hmkJ⟩
      have hspan : Ideal.span {α I} = Ideal.span {x} := by rw [← hα I, hJ]
      rcases Ideal.span_singleton_eq_span_singleton.mp hspan with ⟨u, hu⟩
      rcases (NumberField.Units.exist_unique_eq_mul_prod N u).exists with ⟨ζk, hζk⟩
      refine ⟨(I, ζk), Subtype.ext ?_⟩
      dsimp only [toFun, ε]; rw [← hζk, mul_comm]; exact hu
    refine ⟨Equiv.ofBijective toFun ⟨htoFun_inj, htoFun_surj⟩, fun I ζ k => ?_⟩
    exact congrArg Subtype.val (Equiv.ofBijective_apply toFun ⟨htoFun_inj, htoFun_surj⟩ (I, (ζ, k)))
  rcases hΦ_ex with ⟨Φ, hΦ⟩
  have : Countable N :=
    Countable.of_equiv (Fin D → ℚ) (Module.finBasis ℚ N).equivFun.symm.toEquiv
  have : Countable (NumberField.RingOfIntegers N) := Subtype.val_injective.countable
  have : Countable (ℐa × (NumberField.Units.torsion N × (Fin r → ℤ))) :=
    Countable.of_equiv _ Φ.symm
  have : Countable ℐa := Function.Injective.countable
    (f := fun I : ℐa => (I, ((1 : NumberField.Units.torsion N), (0 : Fin r → ℤ))))
    (fun I₁ I₂ h => congrArg Prod.fst h)
  let E : N → ℝ → (Fin r → ℝ) → ENNReal := fun γ t z' =>
    ENNReal.ofReal (Real.exp (-Real.pi * ∑ w : NumberField.InfinitePlace N,
      (w.mult : ℝ) * heckeUnitParam N t z' w * (w γ) ^ 2))
  have hE_cont : ∀ γ : N, Continuous (fun q : ℝ × (Fin r → ℝ) => E γ q.1 q.2) := by
    intro γ
    refine ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul ?_))
    refine continuous_finsetSum _ fun w _ => (continuous_const.mul ?_).mul continuous_const
    refine Real.continuous_exp.comp (continuous_fst.add (continuous_const.mul ?_))
    refine continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp continuous_snd).mul continuous_const
  have hEk_meas2 : ∀ (γ : N) (k : Fin r → ℤ),
      Measurable (fun q : ℝ × (Fin r → ℝ) => E γ q.1 (fun j => (k j : ℝ) + q.2 j)) :=
    fun γ k => ((hE_cont γ).comp (continuous_fst.prodMk
      (continuous_pi fun j =>
        continuous_const.add ((continuous_apply j).comp continuous_snd)))).measurable
  have hsum_meas : ∀ γ : N,
      Measurable (fun q : ℝ × (Fin r → ℝ) =>
        ∑' k : Fin r → ℤ, E γ q.1 (fun j => (k j : ℝ) + q.2 j)) :=
    fun γ => Measurable.tsum (hEk_meas2 γ)
  have hExp_meas : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp ((D : ℝ) * s * t / 2))) :=
    (ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const 2))).measurable
  have hjac_cancel : ∀ (t : ℝ) (z' : Fin r → ℝ),
      (∏ w : NumberField.InfinitePlace N, heckeUnitParam N t z' w) *
        (∏ w : NumberField.InfinitePlace N,
          (heckeUnitParam N t z' w) ^ ((w.mult : ℝ) * s / 2 - 1)) =
      Real.exp ((D : ℝ) * s * t / 2) := by
    intro t z'
    rw [← Finset.prod_mul_distrib]
    have hterm : ∀ w : NumberField.InfinitePlace N,
        heckeUnitParam N t z' w * (heckeUnitParam N t z' w) ^ ((w.mult : ℝ) * s / 2 - 1) =
        Real.exp ((w.mult : ℝ) * s * t / 2 +
          s * ∑ j : Fin r, z' j * ((w.mult : ℝ) *
            Real.log (w ((NumberField.Units.fundSystem N j : NumberField.RingOfIntegers N)
              : N)))) := by
      intro w
      have hpos : 0 < heckeUnitParam N t z' w := Real.exp_pos _
      calc heckeUnitParam N t z' w * (heckeUnitParam N t z' w) ^ ((w.mult : ℝ) * s / 2 - 1)
          = (heckeUnitParam N t z' w) ^ (1 : ℝ) *
              (heckeUnitParam N t z' w) ^ ((w.mult : ℝ) * s / 2 - 1) := by rw [Real.rpow_one]
        _ = (heckeUnitParam N t z' w) ^ ((1 : ℝ) + ((w.mult : ℝ) * s / 2 - 1)) := by
              rw [← Real.rpow_add hpos]
        _ = (heckeUnitParam N t z' w) ^ ((w.mult : ℝ) * s / 2) := by congr 1; ring
        _ = Real.exp ((w.mult : ℝ) * s * t / 2 +
              s * ∑ j : Fin r, z' j * ((w.mult : ℝ) *
                Real.log (w ((NumberField.Units.fundSystem N j : NumberField.RingOfIntegers N)
                  : N)))) := by
              simp only [heckeUnitParam, ← Real.exp_mul]
              congr 1
              rw [add_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
              congr 1
              · ring
              · refine Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.prod_congr rfl fun w _ => hterm w, ← Real.exp_sum]
    congr 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    have hsum_mult : ∑ w : NumberField.InfinitePlace N, (w.mult : ℝ) * s * t / 2 =
        (D : ℝ) * s * t / 2 := by
      rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul]
      have hsm : (∑ w : NumberField.InfinitePlace N, (w.mult : ℝ)) = (D : ℝ) := by
        exact_mod_cast NumberField.InfinitePlace.sum_mult_eq (K := N)
      rw [hsm]
    have hsum_log : ∑ j : Fin r, ∑ w : NumberField.InfinitePlace N,
        z' j * ((w.mult : ℝ) *
          Real.log (w ((NumberField.Units.fundSystem N j : NumberField.RingOfIntegers N) : N))) =
            0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.mul_sum]
      have hlog0 := NumberField.Units.sum_mult_mul_log (K := N) (NumberField.Units.fundSystem N j)
      simp only [← NumberField.RingOfIntegers.coe_eq_algebraMap] at hlog0
      rw [hlog0, mul_zero]
    rw [hsum_mult, hsum_log, mul_zero, add_zero]
  have hshift : ∀ (I : ℐa) (ζ : NumberField.Units.torsion N) (k : Fin r → ℤ)
      (t : ℝ) (z' : Fin r → ℝ),
      E ((α I : NumberField.RingOfIntegers N) : N) t (fun j => (k j : ℝ) + z' j) =
      E (((Φ (I, (ζ, k))).1 : NumberField.RingOfIntegers N) : N) t z' := by
    intro I ζ k t z'
    simp only [E]
    congr 2
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [mul_assoc, mul_assoc]
    congr 1
    let ψ : (NumberField.RingOfIntegers N)ˣ →* N :=
      (algebraMap (NumberField.RingOfIntegers N) N).toMonoidHom.comp
        (Units.coeHom (NumberField.RingOfIntegers N))
    have hΦ_coe : (((Φ (I, (ζ, k))).1 : NumberField.RingOfIntegers N) : N) =
        ψ ζ.1 * (∏ j : Fin r, (ψ (NumberField.Units.fundSystem N j)) ^ (k j)) *
          ((α I : NumberField.RingOfIntegers N) : N) := by
      rw [hΦ I ζ k, NumberField.RingOfIntegers.coe_eq_algebraMap, map_mul]
      congr 1
      change ψ (ζ.1 * ∏ j : Fin r, (NumberField.Units.fundSystem N j) ^ (k j)) = _
      rw [map_mul, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun j _ => map_zpow ψ _ _
    have hw_ζ : w (ψ ζ.1) = 1 := (NumberField.Units.mem_torsion N).mp ζ.2 w
    have hw_Φ : w (((Φ (I, (ζ, k))).1 : NumberField.RingOfIntegers N) : N) ^ 2 =
        (∏ j : Fin r, (w (ψ (NumberField.Units.fundSystem N j)) ^ (k j)) ^ 2) *
          (w ((α I : NumberField.RingOfIntegers N) : N)) ^ 2 := by
      rw [hΦ_coe, map_mul, map_mul, hw_ζ, one_mul, map_prod, mul_pow, Finset.prod_pow]
      simp_rw [map_zpow₀ w]
    have hparam_shift : heckeUnitParam N t (fun j => (k j : ℝ) + z' j) w =
        heckeUnitParam N t z' w *
          ∏ j : Fin r, (w (ψ (NumberField.Units.fundSystem N j)) ^ (k j)) ^ 2 := by
      simp only [heckeUnitParam]
      have hsum : t + 2 * ∑ j : Fin r, ((k j : ℝ) + z' j) *
            Real.log (w ((NumberField.Units.fundSystem N j : NumberField.RingOfIntegers N) : N)) =
          (t + 2 * ∑ j : Fin r, z' j *
            Real.log (w ((NumberField.Units.fundSystem N j : NumberField.RingOfIntegers N) : N))) +
          ∑ j : Fin r, 2 * ((k j : ℝ) *
            Real.log (w ((NumberField.Units.fundSystem N j : NumberField.RingOfIntegers N)
              : N))) := by
        have hsplit : ∑ j : Fin r, ((k j : ℝ) + z' j) *
              Real.log (w ((NumberField.Units.fundSystem N j : NumberField.RingOfIntegers N) : N)) =
            (∑ j : Fin r, (k j : ℝ) *
              Real.log (w ((NumberField.Units.fundSystem N j : NumberField.RingOfIntegers N)
                : N))) +
            (∑ j : Fin r, z' j *
              Real.log (w ((NumberField.Units.fundSystem N j : NumberField.RingOfIntegers N)
                : N))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsplit, mul_add, Finset.mul_sum]
        ring
      rw [hsum, Real.exp_add, Real.exp_sum]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      have hψ_eq : ψ (NumberField.Units.fundSystem N j) =
          ((NumberField.Units.fundSystem N j : NumberField.RingOfIntegers N) : N) :=
        (NumberField.RingOfIntegers.coe_eq_algebraMap _).symm
      rw [hψ_eq]
      have hu_ne : ((NumberField.Units.fundSystem N j : NumberField.RingOfIntegers N) : N) ≠ 0 := by
        intro h0
        exact Units.ne_zero (NumberField.Units.fundSystem N j) (Subtype.ext h0)
      have hw_pos : 0 < w ((NumberField.Units.fundSystem N j : NumberField.RingOfIntegers N) : N) :=
        NumberField.InfinitePlace.pos_iff.mpr hu_ne
      have hexp2 : Real.exp (2 * ((k j : ℝ) *
            Real.log (w ((NumberField.Units.fundSystem N j : NumberField.RingOfIntegers N) : N)))) =
          (Real.exp (Real.log
            (w ((NumberField.Units.fundSystem N j : NumberField.RingOfIntegers N) : N)) *
            (k j : ℝ))) ^ 2 := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      rw [hexp2, ← Real.rpow_def_of_pos hw_pos, Real.rpow_intCast]
    rw [hparam_shift, hw_Φ]
    ring
  have hmellin_eq : ∀ γ : N,
      heckeMellinIntegral N s γ =
      ENNReal.ofReal |M_L.det| *
        ∫⁻ t : ℝ,
          (∫⁻ z' in Q, ∑' k : Fin r → ℤ, E γ t (fun j => (k j : ℝ) + z' j)) *
          ENNReal.ofReal (Real.exp ((D : ℝ) * s * t / 2)) := by
    intro γ
    let eP : (Fin (r + 1) → ℝ) ≃ᵐ (NumberField.InfinitePlace N → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ : NumberField.InfinitePlace N => ℝ) p
    have heP_mp : MeasureTheory.MeasurePreserving eP MeasureTheory.volume MeasureTheory.volume :=
      MeasureTheory.volume_measurePreserving_piCongrLeft _ p
    let H : (NumberField.InfinitePlace N → ℝ) → ENNReal := fun y =>
      ENNReal.ofReal
        (Real.exp (-Real.pi * ∑ w : NumberField.InfinitePlace N,
            (w.mult : ℝ) * y w * (w γ) ^ 2) *
          ∏ w : NumberField.InfinitePlace N, (y w) ^ ((w.mult : ℝ) * s / 2 - 1))
    have hpre : eP ⁻¹' Set.univ.pi (fun _ : NumberField.InfinitePlace N => Set.Ioi (0 : ℝ)) =
        Set.univ.pi (fun _ : Fin (r + 1) => Set.Ioi (0 : ℝ)) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioi]
      constructor
      · intro h i
        have hi := h (p i)
        simpa only [eP, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply] using hi
      · intro h w
        have hw := h (p.symm w)
        have happ : eP y w = y (p.symm w) := by
          have := Equiv.piCongrLeft_apply_apply (fun _ : NumberField.InfinitePlace N => ℝ)
            p y (p.symm w)
          simpa only [eP, MeasurableEquiv.coe_piCongrLeft, Equiv.apply_symm_apply] using this
        rw [happ]
        exact hw
    have hstep1 : heckeMellinIntegral N s γ =
        ∫⁻ y in Set.univ.pi (fun _ : Fin (r + 1) => Set.Ioi (0 : ℝ)), H (eP y) := by
      change ∫⁻ y in Set.univ.pi (fun _ : NumberField.InfinitePlace N => Set.Ioi (0 : ℝ)), H y = _
      rw [← hpre]
      exact (heP_mp.setLIntegral_comp_preimage_emb eP.measurableEmbedding H _).symm
    rw [hstep1, hexp_orthant]
    congr 1
    let esp : ℝ × (Fin r → ℝ) ≃ᵐ (Fin (r + 1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) 0).symm
    have hesp_mp : MeasureTheory.MeasurePreserving esp MeasureTheory.volume MeasureTheory.volume :=
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) 0).symm
    rw [← hesp_mp.lintegral_comp_emb esp.measurableEmbedding]
    have hmulVec_eq : ∀ (t : ℝ) (z' : Fin r → ℝ) (i : Fin (r + 1)),
        Real.exp (M_L.mulVec (esp (t, z')) i) = heckeUnitParam N t z' (p i) := by
      intro t z' i
      simp only [heckeUnitParam]
      congr 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, M_L, Matrix.of_apply,
        Fin.cases_zero, Fin.cases_succ, one_mul]
      have h0 : esp (t, z') 0 = t := by
        simp [esp, MeasurableEquiv.piFinSuccAbove_symm_apply]
      have hs : ∀ j : Fin r, esp (t, z') j.succ = z' j := fun j => by
        simp [esp, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [h0, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hs j]
      ring
    have hint_eq : ∀ q : ℝ × (Fin r → ℝ),
        ENNReal.ofReal (∏ i : Fin (r + 1), Real.exp (M_L.mulVec (esp q) i)) *
          H (eP (fun i => Real.exp (M_L.mulVec (esp q) i))) =
        E γ q.1 q.2 * ENNReal.ofReal (Real.exp ((D : ℝ) * s * q.1 / 2)) := by
      rintro ⟨t, z'⟩
      have hprod_nn : 0 ≤ ∏ i : Fin (r + 1), Real.exp (M_L.mulVec (esp (t, z')) i) :=
        Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
      simp only [H, E]
      rw [← ENNReal.ofReal_mul hprod_nn, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      have heP_val : ∀ i : Fin (r + 1),
          eP (fun i => Real.exp (M_L.mulVec (esp (t, z')) i)) (p i) =
            heckeUnitParam N t z' (p i) := by
        intro i
        simp only [eP, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply, hmulVec_eq]
      have hsum_w : ∑ w : NumberField.InfinitePlace N,
            (w.mult : ℝ) * eP (fun i => Real.exp (M_L.mulVec (esp (t, z')) i)) w * (w γ) ^ 2 =
          ∑ w : NumberField.InfinitePlace N, (w.mult : ℝ) * heckeUnitParam N t z' w *
            (w γ) ^ 2 := by
        rw [← Equiv.sum_comp p, ← Equiv.sum_comp p]
        refine Finset.sum_congr rfl fun i _ => by rw [heP_val i]
      have hprod_w : (∏ i : Fin (r + 1), Real.exp (M_L.mulVec (esp (t, z')) i)) *
            (∏ w : NumberField.InfinitePlace N,
              (eP (fun i => Real.exp (M_L.mulVec (esp (t, z')) i)) w)
                ^ ((w.mult : ℝ) * s / 2 - 1)) =
          Real.exp ((D : ℝ) * s * t / 2) := by
        rw [← hjac_cancel t z']
        congr 1
        · rw [← Equiv.prod_comp p]
          exact Finset.prod_congr rfl fun i _ => hmulVec_eq t z' i
        · rw [← Equiv.prod_comp p, ← Equiv.prod_comp p]
          exact Finset.prod_congr rfl fun i _ => by rw [heP_val i]
      rw [hsum_w, mul_left_comm, hprod_w]
    simp_rw [hint_eq]
    have hmeas_prod : Measurable (fun q : ℝ × (Fin r → ℝ) =>
        E γ q.1 q.2 * ENNReal.ofReal (Real.exp ((D : ℝ) * s * q.1 / 2))) :=
      (hE_cont γ).measurable.mul
        (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
          ((continuous_const.mul continuous_fst).div_const 2))).measurable
    have hvol_prod : (MeasureTheory.volume : MeasureTheory.Measure (ℝ × (Fin r → ℝ))) =
        MeasureTheory.volume.prod MeasureTheory.volume := rfl
    rw [hvol_prod, MeasureTheory.lintegral_prod _ hmeas_prod.aemeasurable]
    refine MeasureTheory.lintegral_congr fun t => ?_
    dsimp only
    rw [MeasureTheory.lintegral_mul_const' (ENNReal.ofReal (Real.exp ((D : ℝ) * s * t / 2)))
      (fun z' => E γ t z') ENNReal.ofReal_ne_top]
    refine congrArg (· * _) ?_
    rw [htile]
    have hEk_meas : ∀ k : Fin r → ℤ,
        AEMeasurable (fun z' : Fin r → ℝ => E γ t (fun j => (k j : ℝ) + z' j))
          (MeasureTheory.volume.restrict Q) :=
      fun k => ((hEk_meas2 γ k).comp (measurable_const.prodMk measurable_id)).aemeasurable
    exact (MeasureTheory.lintegral_tsum hEk_meas).symm
  have htsum_eq :
      (∑' I : ℐa, heckeMellinIntegral N s ((α I : NumberField.RingOfIntegers N) : N)) =
      ∑' I : ℐa, ENNReal.ofReal |M_L.det| *
        ∫⁻ t : ℝ,
          (∫⁻ z' in Q, ∑' k : Fin r → ℤ,
            E ((α I : NumberField.RingOfIntegers N) : N) t (fun j => (k j : ℝ) + z' j)) *
          ENNReal.ofReal (Real.exp ((D : ℝ) * s * t / 2)) :=
    tsum_congr fun I => hmellin_eq ((α I : NumberField.RingOfIntegers N) : N)
  change ENNReal.ofReal (wN : ℝ) *
      (∑' I : ℐa, heckeMellinIntegral N s ((α I : NumberField.RingOfIntegers N) : N)) = _
  rw [htsum_eq, ENNReal.tsum_mul_left, mul_left_comm, hML_det]
  refine congrArg (ENNReal.ofReal (((D : ℝ) * (2 : ℝ) ^ r₁ * R) / 2) * ·) ?_
  have hI_meas : ∀ I : ℐa,
      AEMeasurable (fun t : ℝ =>
        (∫⁻ z' in Q, ∑' k : Fin r → ℤ,
          E ((α I : NumberField.RingOfIntegers N) : N) t (fun j => (k j : ℝ) + z' j)) *
        ENNReal.ofReal (Real.exp ((D : ℝ) * s * t / 2))) MeasureTheory.volume :=
    fun I => (((hsum_meas _).lintegral_prod_right' (ν := MeasureTheory.volume.restrict Q)).mul
      hExp_meas).aemeasurable
  have hswap_t :
      ENNReal.ofReal (wN : ℝ) *
        ∑' I : ℐa, ∫⁻ t : ℝ,
          (∫⁻ z' in Q, ∑' k : Fin r → ℤ,
            E ((α I : NumberField.RingOfIntegers N) : N) t (fun j => (k j : ℝ) + z' j)) *
          ENNReal.ofReal (Real.exp ((D : ℝ) * s * t / 2)) =
      ∫⁻ t : ℝ,
        ENNReal.ofReal (wN : ℝ) *
          ∑' I : ℐa,
            (∫⁻ z' in Q, ∑' k : Fin r → ℤ,
              E ((α I : NumberField.RingOfIntegers N) : N) t (fun j => (k j : ℝ) + z' j)) *
            ENNReal.ofReal (Real.exp ((D : ℝ) * s * t / 2)) :=
    (congrArg (ENNReal.ofReal (wN : ℝ) * ·) (MeasureTheory.lintegral_tsum hI_meas).symm).trans
      (MeasureTheory.lintegral_const_mul' (ENNReal.ofReal (wN : ℝ)) _ ENNReal.ofReal_ne_top).symm
  refine hswap_t.trans (MeasureTheory.lintegral_congr fun t => ?_)
  have hpull_exp :
      ENNReal.ofReal (wN : ℝ) *
        ∑' I : ℐa,
          (∫⁻ z' in Q, ∑' k : Fin r → ℤ,
            E ((α I : NumberField.RingOfIntegers N) : N) t (fun j => (k j : ℝ) + z' j)) *
          ENNReal.ofReal (Real.exp ((D : ℝ) * s * t / 2)) =
      (ENNReal.ofReal (wN : ℝ) *
        ∑' I : ℐa, ∫⁻ z' in Q, ∑' k : Fin r → ℤ,
          E ((α I : NumberField.RingOfIntegers N) : N) t (fun j => (k j : ℝ) + z' j)) *
        ENNReal.ofReal (Real.exp ((D : ℝ) * s * t / 2)) :=
    (congrArg (ENNReal.ofReal (wN : ℝ) * ·) ENNReal.tsum_mul_right).trans (mul_assoc _ _ _).symm
  refine hpull_exp.trans (congrArg (· * ENNReal.ofReal (Real.exp ((D : ℝ) * s * t / 2))) ?_)
  have hIz_meas : ∀ I : ℐa,
      AEMeasurable (fun z' : Fin r → ℝ =>
        ∑' k : Fin r → ℤ,
          E ((α I : NumberField.RingOfIntegers N) : N) t (fun j => (k j : ℝ) + z' j))
        (MeasureTheory.volume.restrict Q) :=
    fun I => ((hsum_meas _).comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hswap_z :
      ENNReal.ofReal (wN : ℝ) *
        ∑' I : ℐa, ∫⁻ z' in Q, ∑' k : Fin r → ℤ,
          E ((α I : NumberField.RingOfIntegers N) : N) t (fun j => (k j : ℝ) + z' j) =
      ∫⁻ z' in Q,
        ENNReal.ofReal (wN : ℝ) *
          ∑' I : ℐa, ∑' k : Fin r → ℤ,
            E ((α I : NumberField.RingOfIntegers N) : N) t (fun j => (k j : ℝ) + z' j) :=
    (congrArg (ENNReal.ofReal (wN : ℝ) * ·) (MeasureTheory.lintegral_tsum hIz_meas).symm).trans
      (MeasureTheory.lintegral_const_mul' (ENNReal.ofReal (wN : ℝ)) _ ENNReal.ofReal_ne_top).symm
  refine hswap_z.trans (MeasureTheory.lintegral_congr fun z' => ?_)
  have htors : ∀ I : ℐa,
      ENNReal.ofReal (wN : ℝ) *
        ∑' k : Fin r → ℤ,
          E ((α I : NumberField.RingOfIntegers N) : N) t (fun j => (k j : ℝ) + z' j) =
      ∑' ζ : NumberField.Units.torsion N,
        ∑' k : Fin r → ℤ,
          E (((Φ (I, (ζ, k))).1 : NumberField.RingOfIntegers N) : N) t z' := by
    intro I
    rw [ENNReal.ofReal_natCast]
    let : Fintype (NumberField.Units.torsion N) := Fintype.ofFinite _
    have hcard_tors : wN = Fintype.card (NumberField.Units.torsion N) :=
      Nat.card_eq_fintype_card
    rw [hcard_tors, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
      ← tsum_fintype (L := SummationFilter.unconditional _)]
    exact tsum_congr fun ζ => tsum_congr fun k => hshift I ζ k t z'
  calc ENNReal.ofReal (wN : ℝ) *
        ∑' I : ℐa, ∑' k : Fin r → ℤ,
          E ((α I : NumberField.RingOfIntegers N) : N) t (fun j => (k j : ℝ) + z' j)
      = ∑' I : ℐa, ENNReal.ofReal (wN : ℝ) *
          ∑' k : Fin r → ℤ,
            E ((α I : NumberField.RingOfIntegers N) : N) t (fun j => (k j : ℝ) + z' j) :=
        ENNReal.tsum_mul_left.symm
    _ = ∑' I : ℐa, ∑' ζ : NumberField.Units.torsion N, ∑' k : Fin r → ℤ,
          E (((Φ (I, (ζ, k))).1 : NumberField.RingOfIntegers N) : N) t z' :=
        tsum_congr htors
    _ = ∑' I : ℐa, ∑' ζk : NumberField.Units.torsion N × (Fin r → ℤ),
          E (((Φ (I, ζk)).1 : NumberField.RingOfIntegers N) : N) t z' :=
        tsum_congr fun I => (ENNReal.tsum_prod' (f := fun ζk =>
          E (((Φ (I, ζk)).1 : NumberField.RingOfIntegers N) : N) t z')).symm
    _ = ∑' q : ℐa × (NumberField.Units.torsion N × (Fin r → ℤ)),
          E (((Φ q).1 : NumberField.RingOfIntegers N) : N) t z' :=
        (ENNReal.tsum_prod' (f := fun q =>
          E (((Φ q).1 : NumberField.RingOfIntegers N) : N) t z')).symm
    _ = ∑' β : {x : NumberField.RingOfIntegers N //
            x ∈ (a : Ideal (NumberField.RingOfIntegers N)) ∧ x ≠ 0},
          E ((β.1 : NumberField.RingOfIntegers N) : N) t z' :=
        Equiv.tsum_eq Φ (fun β => E ((β.1 : NumberField.RingOfIntegers N) : N) t z')

end SingmastersConjecture
