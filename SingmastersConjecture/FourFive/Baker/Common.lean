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

/-- Hadamard's inequality for complex square matrices (row form). -/
theorem hadamard_det_norm_sq_le {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) :
    ‖W.det‖ ^ 2 ≤ ∏ i : Fin n, ∑ j : Fin n, ‖W i j‖ ^ 2 := by
  cases n with
  | zero => simp
  | succ m =>
    let f : Fin (m + 1) → EuclideanSpace ℂ (Fin (m + 1)) := fun i => WithLp.toLp 2 (W i)
    let std := EuclideanSpace.basisFun (Fin (m + 1)) ℂ
    have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1))) = Fintype.card (Fin (m + 1)) :=
      by rw [finrank_euclideanSpace_fin, Fintype.card_fin]
    let e := InnerProductSpace.gramSchmidtOrthonormalBasis hdim f
    have hmat_f : std.toBasis.toMatrix f = W.transpose := by
      ext j i; rw [Module.Basis.toMatrix_apply, Matrix.transpose_apply]
      change (std.repr (f i)).ofLp j = W i j; rw [EuclideanSpace.basisFun_repr]
    let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := std.toBasis.toMatrix e
    have hUU : U.conjTranspose * U = 1 := by
      ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
      have hsum : ∑ k, U.conjTranspose i k * U k j = inner ℂ (e i) (e j) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk (t : Fin (m + 1)) : U k t = (e t).ofLp k := by
          simp only [U, Module.Basis.toMatrix_apply]
          change (std.repr (e t)).ofLp k = (e t).ofLp k; rw [EuclideanSpace.basisFun_repr]
        rw [Matrix.conjTranspose_apply, hk i, hk j, Pi.star_apply, mul_comm]
      rw [hsum]; by_cases hij : i = j
      · subst hij; rw [if_pos rfl, inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]; simp
      · rw [if_neg hij, e.orthonormal.2 hij]
    have hUdet : ‖U.det‖ = 1 := by
      have h2 : ‖U.det‖ ^ 2 = 1 := by
        exact_mod_cast (show (‖U.det‖ : ℂ) ^ 2 = 1 by
          calc (‖U.det‖ : ℂ) ^ 2 = starRingEnd ℂ U.det * U.det := (Complex.conj_mul' _).symm
            _ = (U.conjTranspose * U).det := by rw [Matrix.det_mul, Matrix.det_conjTranspose]; rfl
            _ = 1 := by rw [hUU, Matrix.det_one])
      nlinarith [norm_nonneg U.det]
    have hWdet : W.det = U.det * e.toBasis.det f := by
      rw [← Matrix.det_transpose, ← hmat_f,
        ← Module.Basis.toMatrix_mul_toMatrix std.toBasis e.toBasis f, Matrix.det_mul,
        Module.Basis.det_apply]; rfl
    have hnorm_le : ‖W.det‖ ≤ ∏ i, ‖f i‖ := by
      rw [hWdet, norm_mul, hUdet, one_mul,
        InnerProductSpace.gramSchmidtOrthonormalBasis_det hdim f, norm_prod]
      refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
      exact (norm_inner_le_norm (e i) (f i)).trans_eq (by rw [e.orthonormal.1 i, one_mul])
    calc ‖W.det‖ ^ 2 ≤ (∏ i, ‖f i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ = ∏ i, ‖f i‖ ^ 2 := (Finset.prod_pow _ _ _).symm
      _ = ∏ i, ∑ j, ‖W i j‖ ^ 2 := Finset.prod_congr rfl fun i _ => EuclideanSpace.norm_sq_eq _

/-- Hadamard's inequality for real square matrices (row form). -/
theorem abs_det_le_prod_row_norm {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    |B.det| ≤ ∏ i : Fin n, Real.sqrt (∑ j : Fin n, B i j ^ 2) := by
  have h := hadamard_det_norm_sq_le (B.map Complex.ofRealHom)
  have hdet : ‖(B.map Complex.ofRealHom).det‖ = |B.det| := by
    change ‖(Complex.ofRealHom.mapMatrix B).det‖ = _
    rw [← RingHom.map_det, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs]
  have hrhs : (∏ i : Fin n, ∑ j : Fin n, ‖(B.map Complex.ofRealHom) i j‖ ^ 2) =
      (∏ i : Fin n, Real.sqrt (∑ j : Fin n, B i j ^ 2)) ^ 2 := by
    rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Finset.sum_congr rfl fun j _ => by simp [Complex.norm_real, Real.norm_eq_abs]
  rw [hdet, hrhs] at h
  exact (abs_le_of_sq_le_sq' h (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)).2

/-- Any number field with a real embedding has torsion unit group of order `2`. -/
theorem torsionOrder_eq_two_of_realHom {K : Type} [Field K] [NumberField K] (τ : K →+* ℝ) :
    NumberField.Units.torsionOrder K = 2 := by
  classical
  rw [NumberField.Units.torsionOrder]; let e1 : NumberField.Units.torsion K := ⟨1, one_mem _⟩
  let em1 : NumberField.Units.torsion K := ⟨-1, by
    rw [NumberField.Units.mem_torsion]; intro w; change w.1 (-1 : K) = 1; rw [w.1.map_neg, map_one]⟩
  have hne : e1 ≠ em1 := fun h => absurd (show (2 : K) = 0 by
    linear_combination (by
      simpa [e1, em1] using congrArg
        (fun x : NumberField.Units.torsion K => ((x.1 : NumberField.RingOfIntegers K) : K)) h :
      (1 : K) = -1)) (by norm_num)
  let : Fintype (NumberField.Units.torsion K) := Fintype.ofFinite _
  have huniv : (Finset.univ : Finset (NumberField.Units.torsion K)) = {e1, em1} := by
    ext ⟨u, hu⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rw [NumberField.Units.mem_torsion] at hu
    have hval : |τ ((u : NumberField.RingOfIntegers K) : K)| = 1 := by
      simpa [NumberField.InfinitePlace.apply, Complex.norm_real] using
        hu (NumberField.InfinitePlace.mk (Complex.ofRealHom.comp τ))
    rcases abs_eq zero_le_one |>.mp hval with h1 | hm1
    · left; refine Subtype.ext (Units.ext (Subtype.ext (τ.injective <| by
        change τ ((u : NumberField.RingOfIntegers K) : K) = τ 1; rw [h1, map_one])))
    · right; refine Subtype.ext (Units.ext (Subtype.ext (τ.injective <| by
        change τ ((u : NumberField.RingOfIntegers K) : K) = τ (-1); rw [hm1, map_neg, map_one])))
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, huniv, Finset.card_pair hne]

/-- Characterization of torsion units when `torsionOrder K = 2`. -/
theorem mem_torsion_iff_eq_pm_one {K : Type} [Field K] [NumberField K]
    (hw : NumberField.Units.torsionOrder K = 2) (x : (NumberField.RingOfIntegers K)ˣ) :
    x ∈ NumberField.Units.torsion K ↔ x = 1 ∨ x = -1 := by
  rw [← NumberField.Units.rootsOfUnity_eq_torsion K, hw, mem_rootsOfUnity]
  refine ⟨fun hx => (sq_eq_one_iff.mp <| by
      simpa using congrArg
        (fun u : (NumberField.RingOfIntegers K)ˣ => (u : NumberField.RingOfIntegers K)) hx).imp
    Units.ext Units.ext, by rintro (rfl | rfl) <;> simp⟩

/-- Integer-power products of units are algebraic integers. -/
theorem isIntegral_prod_zpow_units {N ι : Type} [Field N] [NumberField N] [Fintype ι]
    (μ : ι → (NumberField.RingOfIntegers N)ˣ) (b : ι → ℤ) :
    IsIntegral ℤ (∏ k : ι, ((μ k : NumberField.RingOfIntegers N) : N) ^ b k) := by
  let coeUnit : (NumberField.RingOfIntegers N)ˣ →* Nˣ :=
    Units.map (algebraMap (NumberField.RingOfIntegers N) N).toMonoidHom
  let uProd : (NumberField.RingOfIntegers N)ˣ := ∏ k : ι, μ k ^ b k
  have hcoe : ((uProd : NumberField.RingOfIntegers N) : N) =
      ∏ k : ι, ((μ k : NumberField.RingOfIntegers N) : N) ^ b k := by
    change ((coeUnit uProd : Nˣ) : N) = _; simp only [uProd, map_prod, ← Units.coeHom_apply]
    exact Finset.prod_congr rfl fun k _ => by
      rw [Units.coeHom_apply, map_zpow, Units.val_zpow_eq_zpow_val]; rfl
  rw [← hcoe]; exact (uProd : NumberField.RingOfIntegers N).2

theorem finitePlace_le_one {K : Type} [Field K] [NumberField K]
    (w : NumberField.FinitePlace K) {x : K} (hx : IsIntegral ℤ x) : w x ≤ 1 := by
  rw [← NumberField.FinitePlace.norm_embedding_eq]
  exact NumberField.FinitePlace.norm_le_one (K := K) (v := w.maximalIdeal) ⟨x, hx⟩

theorem finiteMulSupport_max {K : Type} [Field K] [NumberField K] (x : K) :
    (Function.mulSupport (fun w : NumberField.FinitePlace K => max (w x) 1)).Finite := by
  by_cases hx : x = 0
  · subst hx; simp [Function.mulSupport]
  · refine (NumberField.FinitePlace.hasFiniteMulSupport hx).subset fun w hw => ?_
    simp only [Function.mem_mulSupport] at hw ⊢; exact fun h1 => hw (by rw [h1, max_self])

theorem finprod_le_of_mulSupport {α : Type} {f g : α → ℝ}
    (hf : (Function.mulSupport f).Finite) (hg : (Function.mulSupport g).Finite)
    (h0 : ∀ i, 0 ≤ f i) (hle : ∀ i, f i ≤ g i) : ∏ᶠ i, f i ≤ ∏ᶠ i, g i := by
  classical
  rw [finprod_eq_prod_of_mulSupport_subset f (fun _ hi => Finset.mem_union_left _
      (hf.mem_toFinset.mpr hi)),
    finprod_eq_prod_of_mulSupport_subset g (fun _ hi => Finset.mem_union_right _
      (hg.mem_toFinset.mpr hi))]
  exact Finset.prod_le_prod (fun i _ => h0 i) (fun i _ => hle i)

theorem finprod_finitePlace_max_ge_one {K : Type} [Field K] [NumberField K] (x : K) :
    (1 : ℝ) ≤ ∏ᶠ w : NumberField.FinitePlace K, max (w x) 1 := by
  rw [finprod_eq_prod _ (finiteMulSupport_max x)]
  simpa using Finset.prod_le_prod (s := (finiteMulSupport_max x).toFinset)
    (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) fun _ _ => le_max_right _ _

theorem finprod_finitePlace_max_eq_one {K : Type} [Field K] [NumberField K]
    {x : K} (hx : IsIntegral ℤ x) : ∏ᶠ w : NumberField.FinitePlace K, max (w x) 1 = 1 := by
  rw [show (fun w : NumberField.FinitePlace K => max (w x) 1) = fun _ => 1 from
    funext fun w => max_eq_right (finitePlace_le_one w hx), finprod_one]

theorem finprod_finitePlace_max_le_absNorm {K : Type} [Field K] [NumberField K]
    (a y : K) (ha : a ≠ 0) (ha_int : IsIntegral ℤ a) (hay_int : IsIntegral ℤ (a * y)) :
    (∏ᶠ w : NumberField.FinitePlace K, max (w y) 1) ≤ (|Algebra.norm ℚ a| : ℝ) := by
  have hsupp_inv : (Function.mulSupport (fun w : NumberField.FinitePlace K => (w a)⁻¹)).Finite :=
    (NumberField.FinitePlace.hasFiniteMulSupport ha).subset fun w hw => by
      simp only [Function.mem_mulSupport] at hw ⊢; exact fun h1 => hw (by rw [h1, inv_one])
  have hle : (∏ᶠ w : NumberField.FinitePlace K, max (w y) 1) ≤
      ∏ᶠ w : NumberField.FinitePlace K, (w a)⁻¹ := by
    refine finprod_le_of_mulSupport (finiteMulSupport_max y) hsupp_inv (fun _ => by positivity)
      fun w => ?_
    have hwa_pos : 0 < w a := NumberField.FinitePlace.pos_iff.mpr ha
    refine max_le ?_ ((one_le_inv₀ hwa_pos).mpr (finitePlace_le_one w ha_int))
    rw [← one_div, le_div_iff₀' hwa_pos, ← map_mul]; exact finitePlace_le_one w hay_int
  refine hle.trans_eq ?_; rw [finprod_inv_distrib]; have hpf := NumberField.prod_abs_eq_one ha
  rw [NumberField.InfinitePlace.prod_eq_abs_norm a, Rat.cast_abs] at hpf
  exact (eq_inv_of_mul_eq_one_left hpf).symm

private lemma infinitePlace_prod_emb {K : Type} [Field K] [NumberField K] (F : ℝ → ℝ) (x : K) :
    ∏ w : NumberField.InfinitePlace K, F (w x) ^ w.mult = ∏ σ : K →+* ℂ, F ‖σ x‖ := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := NumberField.InfinitePlace.mk) (fun _ _ => Finset.mem_univ _) (fun σ => F ‖σ x‖)]
  refine Finset.prod_congr rfl fun w _ => ?_
  have hconst : ∀ σ ∈ Finset.univ.filter (fun σ : K →+* ℂ =>
      NumberField.InfinitePlace.mk σ = w), F ‖σ x‖ = F (w x) := fun σ hσ => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rw [← hσ, NumberField.InfinitePlace.apply]
  rw [Finset.prod_congr rfl hconst, Finset.prod_const, NumberField.InfinitePlace.card_filter_mk_eq]

theorem infinitePlace_prod_max_eq_emb {K : Type} [Field K] [NumberField K] (x : K) :
    ∏ w : NumberField.InfinitePlace K, max (w x) 1 ^ w.mult = ∏ σ : K →+* ℂ, max ‖σ x‖ 1 :=
  infinitePlace_prod_emb (max · 1) x

theorem infinitePlace_prod_max_embed {K₁ K₂ : Type} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] (φ : K₁ →+* K₂) (x : K₁) :
    let _ : Algebra K₁ K₂ := φ.toAlgebra
    ∏ w : NumberField.InfinitePlace K₂, max (w (φ x)) 1 ^ w.mult =
      (∏ v : NumberField.InfinitePlace K₁, max (v x) 1 ^ v.mult) ^ Module.finrank K₁ K₂ := by
  classical
  dsimp only; let : Algebra K₁ K₂ := φ.toAlgebra
  have : IsScalarTower ℚ K₁ K₂ := IsScalarTower.of_algebraMap_eq fun q => by
    change algebraMap ℚ K₂ q = φ (algebraMap ℚ K₁ q); simp [eq_ratCast]
  have : FiniteDimensional K₁ K₂ := Module.Finite.of_restrictScalars_finite ℚ K₁ K₂
  rw [infinitePlace_prod_max_eq_emb (φ x), infinitePlace_prod_max_eq_emb x, ← Finset.prod_pow,
    ← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun σ : K₂ →+* ℂ => σ.comp φ) (fun _ _ => Finset.mem_univ _)
      (fun σ => max ‖σ (φ x)‖ 1)]
  refine Finset.prod_congr rfl fun τ _ => ?_
  have hconst : ∀ σ ∈ Finset.univ.filter (fun σ : K₂ →+* ℂ => σ.comp φ = τ),
      max ‖σ (φ x)‖ 1 = max ‖τ x‖ 1 := fun σ hσ => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ; rw [← hσ, RingHom.comp_apply]
  rw [Finset.prod_congr rfl hconst, Finset.prod_const]; congr 1; let : Algebra K₁ ℂ := τ.toAlgebra
  rw [← AlgHom.card K₁ K₂ ℂ, ← Finset.card_univ]
  exact Finset.card_bij (fun σ hσ =>
    { toRingHom := σ, commutes' := fun r => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        change σ (φ r) = τ r; rw [← hσ, RingHom.comp_apply] })
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg AlgHom.toRingHom h)
    (fun f _ => ⟨f.toRingHom, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; ext r; exact f.commutes r,
      by ext y; rfl⟩)

theorem absLogHeight_neg {K : Type} [Field K] [NumberField K] (x : K) :
    absLogHeight (-x) = absLogHeight x := by simp [absLogHeight, Height.logHeight₁_neg]

theorem absLogHeight_inv {K : Type} [Field K] [NumberField K] (x : K) :
    absLogHeight x⁻¹ = absLogHeight x := by simp [absLogHeight, Height.logHeight₁_inv]

theorem absLogHeight_mul_le {K : Type} [Field K] [NumberField K] (x y : K) :
    absLogHeight (x * y) ≤ absLogHeight x + absLogHeight y := by
  simp only [absLogHeight, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (by positivity)

theorem absLogHeight_zpow {K : Type} [Field K] [NumberField K] (x : K) (z : ℤ) :
    absLogHeight (x ^ z) = (z.natAbs : ℝ) * absLogHeight x := by
  simp [absLogHeight, Height.logHeight₁_zpow, mul_div_assoc]

theorem absLogHeight_prod_le {K ι : Type} [Field K] [NumberField K] (s : Finset ι) (x : ι → K) :
    absLogHeight (∏ i ∈ s, x i) ≤ ∑ i ∈ s, absLogHeight (x i) := by
  simp only [absLogHeight, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_prod_le s x) (by positivity)

theorem abs_log_infinitePlace_le {K : Type} [Field K] [NumberField K]
    (v : NumberField.InfinitePlace K) {x : K} (hx : x ≠ 0) :
    |Real.log (v x)| ≤ (Module.finrank ℚ K : ℝ) * absLogHeight x := by
  have hD : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hEq : (Module.finrank ℚ K : ℝ) * absLogHeight x = Height.logHeight₁ x := by
    simp only [absLogHeight]; field_simp [hD.ne']
  have hbound (y : K) (hy : y ≠ 0) : Real.log (v y) ≤ Height.logHeight₁ y := by
    rw [Height.logHeight₁_eq_log_mulHeight₁, NumberField.mulHeight₁_eq]
    refine Real.log_le_log (v.pos_iff.mpr hy) (le_mul_of_one_le_right
      (Finset.prod_nonneg fun _ _ => by positivity) (finprod_finitePlace_max_ge_one y) |>.trans' ?_)
    refine ((le_max_left (v y) 1).trans (le_self_pow₀ (le_max_right (v y) 1)
      (NumberField.InfinitePlace.mult_pos (w := v)).ne')).trans ?_
    classical
    rw [← Finset.mul_prod_erase Finset.univ
      (fun w : NumberField.InfinitePlace K => max (w y) 1 ^ w.mult) (Finset.mem_univ v)]
    exact le_mul_of_one_le_right (by positivity) <|
      (Finset.prod_const_one (s := Finset.univ.erase v) : _).symm.trans_le <|
        Finset.prod_le_prod (fun _ _ => zero_le_one) fun _ _ => one_le_pow₀ (le_max_right _ _)
  rw [hEq, abs_le]; refine ⟨?_, hbound x hx⟩; have hinv := hbound x⁻¹ (inv_ne_zero hx)
  rw [map_inv₀, Real.log_inv, Height.logHeight₁_inv] at hinv; linarith

private lemma emb_finrank_eq {K₁ K₂ : Type} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] (φ : K₁ →+* K₂) :
    let _ : Algebra K₁ K₂ := φ.toAlgebra
    (Module.finrank ℚ K₂ : ℝ) = Module.finrank ℚ K₁ * Module.finrank K₁ K₂ ∧
      (0 : ℝ) < Module.finrank K₁ K₂ ∧ (0 : ℝ) < Module.finrank ℚ K₁ := by
  let : Algebra K₁ K₂ := φ.toAlgebra
  have : IsScalarTower ℚ K₁ K₂ := IsScalarTower.of_algebraMap_eq fun q => by
    change algebraMap ℚ K₂ q = φ (algebraMap ℚ K₁ q); simp [eq_ratCast]
  have : FiniteDimensional K₁ K₂ := Module.Finite.of_restrictScalars_finite ℚ K₁ K₂
  exact ⟨by exact_mod_cast (Module.finrank_mul_finrank ℚ K₁ K₂).symm,
    by exact_mod_cast Module.finrank_pos (R := K₁) (M := K₂),
    by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K₁)⟩

theorem absLogHeight_embed_of_isIntegral {K₁ K₂ : Type} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] (φ : K₁ →+* K₂) {x : K₁} (hx : IsIntegral ℤ x) :
    absLogHeight (φ x) = absLogHeight x := by
  let : Algebra K₁ K₂ := φ.toAlgebra
  have hmul : Height.mulHeight₁ (φ x) = Height.mulHeight₁ x ^ Module.finrank K₁ K₂ := by
    rw [NumberField.mulHeight₁_eq, NumberField.mulHeight₁_eq, finprod_finitePlace_max_eq_one hx,
      finprod_finitePlace_max_eq_one (x := φ x) (hx.map φ.toIntAlgHom), mul_one, mul_one]
    exact infinitePlace_prod_max_embed φ x
  obtain ⟨hdeg, h1, h2⟩ := emb_finrank_eq φ
  simp only [absLogHeight, Height.logHeight₁_eq_log_mulHeight₁, hmul, Real.log_pow, hdeg]
  field_simp [h1.ne', h2.ne']

theorem absLogHeight_embed_le_of_denom {K₁ K₂ : Type} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] (φ : K₁ →+* K₂) (x a : K₁)
    (ha : a ≠ 0) (ha_int : IsIntegral ℤ a) (hax_int : IsIntegral ℤ (a * x)) :
    absLogHeight (φ x) ≤
      absLogHeight x + Real.log (|Algebra.norm ℚ a| : ℝ) / (Module.finrank ℚ K₁ : ℝ) := by
  let : Algebra K₁ K₂ := φ.toAlgebra
  have : IsScalarTower ℚ K₁ K₂ := IsScalarTower.of_algebraMap_eq fun q => by
    change algebraMap ℚ K₂ q = φ (algebraMap ℚ K₁ q); simp [eq_ratCast]
  have : FiniteDimensional K₁ K₂ := Module.Finite.of_restrictScalars_finite ℚ K₁ K₂
  have hfin_le : (∏ᶠ w : NumberField.FinitePlace K₂, max (w (φ x)) 1) ≤
      (|Algebra.norm ℚ a| : ℝ) ^ Module.finrank K₁ K₂ := by
    have h1 := finprod_finitePlace_max_le_absNorm (φ a) (φ x) ((map_ne_zero φ).mpr ha)
      (ha_int.map φ.toIntAlgHom) (by rw [← map_mul]; exact hax_int.map φ.toIntAlgHom)
    have hnt : Algebra.norm ℚ (φ a) = (Algebra.norm ℚ a) ^ Module.finrank K₁ K₂ := by
      have ha2 : Algebra.norm K₁ (φ a) = a ^ Module.finrank K₁ K₂ :=
        Algebra.norm_algebraMap (R := K₁) (S := K₂) a
      rw [← Algebra.norm_norm (R := ℚ) (S := K₁) (A := K₂) (a := φ a), ha2, map_pow]
    rwa [hnt, Rat.cast_pow, abs_pow] at h1
  have hmul_le : Height.mulHeight₁ (φ x) ≤
      (Height.mulHeight₁ x * (|Algebra.norm ℚ a| : ℝ)) ^ Module.finrank K₁ K₂ := by
    rw [NumberField.mulHeight₁_eq, infinitePlace_prod_max_embed φ x, mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => by positivity)
      ((NumberField.mulHeight₁_eq x).symm ▸ le_mul_of_one_le_right
        (Finset.prod_nonneg fun _ _ => by positivity) (finprod_finitePlace_max_ge_one x)) _)
      hfin_le (zero_le_one.trans (finprod_finitePlace_max_ge_one _))
      (pow_nonneg (zero_le_one.trans (Height.one_le_mulHeight₁ x)) _)
  have hnorm_pos : (0 : ℝ) < (|Algebra.norm ℚ a| : ℝ) := by
    rw [← Rat.cast_abs, ← NumberField.InfinitePlace.prod_eq_abs_norm a]
    exact Finset.prod_pos fun w _ => pow_pos (w.pos_iff.mpr ha) _
  have hlog : Height.logHeight₁ (φ x) ≤
      (Module.finrank K₁ K₂ : ℝ) * (Height.logHeight₁ x + Real.log (|Algebra.norm ℚ a| : ℝ)) := by
    rw [Height.logHeight₁_eq_log_mulHeight₁, Height.logHeight₁_eq_log_mulHeight₁,
      ← Real.log_mul (Height.mulHeight₁_ne_zero x) hnorm_pos.ne', ← Real.log_pow]
    exact Real.log_le_log (zero_lt_one.trans_le (Height.one_le_mulHeight₁ _)) hmul_le
  obtain ⟨hdeg, h1, h2⟩ := emb_finrank_eq φ; simp only [absLogHeight, hdeg, ← add_div]
  refine (div_le_div_of_nonneg_right hlog (by positivity)).trans_eq ?_; field_simp [h1.ne', h2.ne']

theorem absLogHeight_div_le_of_emb_le {K : Type} [Field K] [NumberField K]
    (x y : K) (hy : y ≠ 0) (hx_int : IsIntegral ℤ x) (hy_int : IsIntegral ℤ y)
    (M : ℝ) (hM : 1 ≤ M) (hbnd : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ M ∧ ‖σ y‖ ≤ M) :
    absLogHeight (x / y) ≤ Real.log M := by
  have _ := hM; have hfin := finprod_finitePlace_max_le_absNorm y (x / y) hy hy_int
    (by rwa [mul_div_cancel₀ _ hy])
  rw [← Rat.cast_abs, ← NumberField.InfinitePlace.prod_eq_abs_norm y] at hfin
  have hmul_le : Height.mulHeight₁ (x / y) ≤ M ^ Module.finrank ℚ K := by
    rw [NumberField.mulHeight₁_eq]
    refine (mul_le_mul_of_nonneg_left hfin (Finset.prod_nonneg fun _ _ => by positivity)).trans ?_
    rw [← Finset.prod_mul_distrib]
    refine (Finset.prod_le_prod (fun _ _ => by positivity) fun w _ => ?_).trans_eq
      (by rw [Finset.prod_pow_eq_pow_sum, NumberField.InfinitePlace.sum_mult_eq])
    rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ _
    have hwy : 0 < w y := w.pos_iff.mpr hy
    rw [map_div₀, max_mul_of_nonneg _ _ hwy.le, div_mul_cancel₀ _ hwy.ne', one_mul]
    have ⟨hbx, hby⟩ := hbnd w.embedding
    rw [NumberField.InfinitePlace.norm_embedding_eq] at hbx hby; exact max_le hbx hby
  simp only [absLogHeight, Height.logHeight₁_eq_log_mulHeight₁]
  rw [div_le_iff₀ (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K))]
  have hlog := Real.log_le_log (zero_lt_one.trans_le (Height.one_le_mulHeight₁ _)) hmul_le
  rwa [Real.log_pow, mul_comm] at hlog

theorem prod_emb_norm_eq_one_of_unit {K : Type} [Field K] [NumberField K]
    (u : (NumberField.RingOfIntegers K)ˣ) :
    ∏ σ : K →+* ℂ, ‖σ ((u : NumberField.RingOfIntegers K) : K)‖ = 1 := by
  have hinf : (∏ w : NumberField.InfinitePlace K,
      w ((u : NumberField.RingOfIntegers K) : K) ^ w.mult) = 1 := by
    rw [NumberField.InfinitePlace.prod_eq_abs_norm]
    exact_mod_cast (NumberField.Units.norm K u :
      |Algebra.norm ℚ ((u : NumberField.RingOfIntegers K) : K)| = 1)
  simpa using (infinitePlace_prod_emb id ((u : NumberField.RingOfIntegers K) : K)).symm.trans hinf

end SingmastersConjecture
