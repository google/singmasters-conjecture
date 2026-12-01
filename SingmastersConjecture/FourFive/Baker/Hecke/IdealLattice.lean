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

section
open MeasureTheory Real Finset ZSpan Module
open ENNReal (ofReal)
open NumberField (InfinitePlace discr fractionalIdealBasis basisOfFractionalIdeal)
open NumberField.InfinitePlace (mult_isReal mult_isComplex prod_eq_prod_mul_prod
  sum_eq_sum_add_sum nrRealPlaces nrComplexPlaces card_add_two_mul_card_eq_rank
  embedding_of_isReal_apply norm_embedding_eq)
open NumberField.mixedEmbedding (mixedSpace fractionalIdealLatticeBasis
  fractionalIdealLatticeBasis_apply mixedEmbedding_apply_isReal mixedEmbedding_apply_isComplex
  idealLattice fundamentalDomain_idealLattice covolume_idealLattice)
open Complex (basisOneI coe_basisOneI_repr measurableEquivRealProd measurableEquivRealProd_apply)
theorem ideal_lattice_weighted_basis (N : Type) [Field N] [NumberField N]
    (a : Ideal (NumberField.RingOfIntegers N)) (ha : a ≠ ⊥)
    (y : NumberField.InfinitePlace N → ℝ) (hy : ∀ w, 0 < y w) :
    ∃ (B : Matrix (Fin (Module.finrank ℚ N)) (Fin (Module.finrank ℚ N)) ℝ)
      (ψ : (Fin (Module.finrank ℚ N) → ℤ) ≃ a),
      |B.det| = (Ideal.absNorm a : ℝ) * Real.sqrt |(NumberField.discr N : ℝ)| *
        ∏ w : NumberField.InfinitePlace N, (y w) ^ ((w.mult : ℝ) / 2) ∧
      ∀ k : Fin (Module.finrank ℚ N) → ℤ,
        ∑ i : Fin (Module.finrank ℚ N), (∑ j : Fin (Module.finrank ℚ N), B i j * (k j : ℝ)) ^ 2 =
          ∑ w : NumberField.InfinitePlace N,
            (w.mult : ℝ) * y w * (w ((ψ k : NumberField.RingOfIntegers N) : N)) ^ 2 :=
by
 classical
 set D := Module.finrank ℚ N; set r₂ := nrComplexPlaces N; let R := NumberField.RingOfIntegers N
 let IP := InfinitePlace N; let P_re := {w : IP // w.IsReal}; let P_cx := {w : IP // w.IsComplex}
 let ι := P_re ⊕ (P_cx × Fin 2); let σ : ι ≃ Fin D := Fintype.equivFinOfCardEq (by
   simp only [ι, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, D, P_re, P_cx]
   change nrRealPlaces N + r₂ * 2 = _; rw [mul_comm]; exact card_add_two_mul_card_eq_rank N)
 let e_real : Basis ι ℝ (mixedSpace N) := (Pi.basisFun ℝ P_re).prod ((Pi.basis fun _ : P_cx =>
   basisOneI).reindex (Equiv.sigmaEquivProd P_cx (Fin 2)))
 let e_fin := e_real.reindex σ; have he_inl (x) (v) : e_real.repr x (Sum.inl v) = x.1 v := by
  rw [Basis.prod_repr_inl, Pi.basisFun_repr]
 have he_inr (x) (w) (j) : e_real.repr x (Sum.inr (w, j)) = basisOneI.repr (x.2 w) j := by
  rw [Basis.prod_repr_inr, Basis.repr_reindex_apply, Equiv.sigmaEquivProd_symm_apply, Pi.basis_repr]
 let S₁ : Set (P_re → ℝ) := Set.univ.pi (fun _ => Set.Ico (0 : ℝ) 1); let S₂ : Set (P_cx → ℂ) :=
  Set.univ.pi (fun _ => measurableEquivRealProd ⁻¹' (Set.Ico 0 1 ×ˢ Set.Ico 0 1))
 have hfd_eq : fundamentalDomain e_real = S₁ ×ˢ S₂ := by
  ext x; simp only [mem_fundamentalDomain, Set.mem_prod, S₁, S₂, Set.mem_univ_pi, Set.mem_preimage,
   measurableEquivRealProd_apply]
  refine ⟨fun hx => ⟨fun v => by simpa [he_inl] using hx (Sum.inl v), fun w => ⟨by
     simpa [he_inr, coe_basisOneI_repr] using hx (Sum.inr (w, 0)), by
     simpa [he_inr, coe_basisOneI_repr] using hx (Sum.inr (w, 1))⟩⟩, fun ⟨h1, h2⟩ s => ?_⟩
  rcases s with v | ⟨w, j⟩; · rw [he_inl]; exact h1 v
  · fin_cases j <;> simpa [he_inr, coe_basisOneI_repr] using (by first | exact (h2 w).1 | exact
     (h2 w).2)
 have hvol_efin : volume (fundamentalDomain e_fin) = 1 := by
  rw [fundamentalDomain_reindex, hfd_eq, Measure.volume_eq_prod, Measure.prod_prod, show volume S₁
    = 1 by simp [S₁, volume_pi_pi, volume_Ico], one_mul]; dsimp [S₂]; rw [volume_pi_pi]
  exact prod_eq_one fun _ _ => by
   rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
     (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod]; simp [volume_Ico]
 let a₀ : nonZeroDivisors (Ideal R) := ⟨a, mem_nonZeroDivisors_of_ne_zero (by
   rwa [Ideal.zero_eq_bot])⟩; let I_a := FractionalIdeal.mk0 N a₀
 let FI := FractionalIdeal (nonZeroDivisors R) N; have hI_coe : (I_a : FI) =
  FractionalIdeal.coeIdeal a := FractionalIdeal.coe_mk0 N a₀
 let b_lat := fractionalIdealLatticeBasis N I_a; let IaM := ↥((I_a : FI) : Submodule R N)
 let τ := Fintype.equivFinOfCardEq (show Fintype.card (Free.ChooseBasisIndex ℤ IaM) = D from
   (Module.finrank_eq_card_basis (basisOfFractionalIdeal N I_a)).symm)
 let b_fin := b_lat.reindex τ; have hmem_Ia (x : N) : x ∈ ((I_a : FI) : Submodule R N) ↔ ∃ x' : R,
   x' ∈ a ∧ (x' : N) = x := by change x ∈ (I_a : FI) ↔ _; rw [hI_coe, FractionalIdeal.mem_coeIdeal]
 let ch (z : IaM) := Classical.choose ((hmem_Ia z.1).1 z.2); have hch (z : IaM) :=
  Classical.choose_spec ((hmem_Ia z.1).1 z.2); let e_a : a ≃ IaM := ⟨fun x => ⟨(x.1 : N),
   (hmem_Ia (x.1 : N)).2 ⟨x.1, x.2, rfl⟩⟩, fun z => ⟨ch z, (hch z).1⟩, fun _ => by ext; exact
   (hch _).2, fun z => Subtype.ext (hch z).2⟩; let ψ : (Fin D → ℤ) ≃ a :=
  ((fractionalIdealBasis N (I_a : FI)).reindex τ).equivFun.symm.toEquiv.trans e_a.symm
 let M₀ : Matrix (Fin D) (Fin D) ℝ := e_fin.toMatrix b_fin; let f := e_fin.equiv b_fin (.refl _)
 have hf_repr (x) (i) : b_fin.repr (f x) i = e_fin.repr x i := by
  rw [show f x = ∑ j : Fin D, (e_fin.repr x j) • b_fin j from (by
    conv_lhs => rw [← e_fin.sum_repr x]; rw [map_sum]
    exact sum_congr rfl fun j _ => by rw [map_smul]; simp [f]), map_sum,
   Finsupp.coe_finsetSum, Finset.sum_apply]; simp [Basis.repr_self, Finsupp.single_apply]
 have hdet_M₀ : |M₀.det| = (Ideal.absNorm a : ℝ) * (2 : ℝ)⁻¹ ^ r₂ * √|(discr N : ℝ)| := by
  have hvol : volume (fundamentalDomain b_fin) = ofReal |M₀.det| := by
   rw [show fundamentalDomain b_fin = f '' fundamentalDomain e_fin from (by
     ext m; simp only [Set.mem_image, mem_fundamentalDomain]; exact ⟨fun hm => ⟨f.symm m, fun i =>
      by rw [← hf_repr, f.apply_symm_apply]; exact hm i, f.apply_symm_apply m⟩, fun ⟨x, hx, hfx⟩
      i => hfx ▸ (hf_repr x i).symm ▸ hx i⟩)]; change volume (⇑f.toLinearMap '' fundamentalDomain
     e_fin) = _; rw [Measure.addHaar_image_linearMap (volume (α := mixedSpace N)) f.toLinearMap
     (fundamentalDomain e_fin), show LinearMap.det f.toLinearMap = M₀.det from (by
       rw [← LinearMap.det_toMatrix e_fin]; congr 1; ext i j
       simp [M₀, f, LinearMap.toMatrix_apply, Basis.toMatrix_apply]), hvol_efin, mul_one]
  rw [show |M₀.det| = volume.real (fundamentalDomain b_lat) by rw [measureReal_def,
    ← fundamentalDomain_reindex b_lat τ, hvol, ENNReal.toReal_ofReal (abs_nonneg _)],
   ← ZLattice.covolume_eq_measure_fundamentalDomain (idealLattice N I_a) volume
    (fundamentalDomain_idealLattice N I_a), covolume_idealLattice N I_a, hI_coe,
   FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]
 let c_y (i : Fin D) : ℝ :=
  match σ.symm i with | Sum.inl v => √(y v.1) | Sum.inr (w, _) => √(2 * y w.1)
 let B : Matrix (Fin D) (Fin D) ℝ := Matrix.diagonal c_y * M₀
 let pw (w : IP) := (y w) ^ ((w.mult : ℝ) / 2)
 have hprod_cy : ∏ i : Fin D, c_y i = (2 : ℝ) ^ r₂ * ∏ w : IP, pw w := by
  rw [← Fintype.prod_equiv σ (fun idx => c_y (σ idx)) c_y (fun _ => rfl)]; dsimp [ι]
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type, show ∏ v : P_re, c_y (σ (Sum.inl v)) =
    ∏ v : P_re, pw v.1 from prod_congr rfl fun v _ => (by
    simp [c_y, pw, mult_isReal v, sqrt_eq_rpow]), show ∏ w : P_cx, ∏ j : Fin 2, c_y (σ (Sum.inr
    (w, j))) = (2 : ℝ) ^ r₂ * ∏ w : P_cx, pw w.1 from (by
    rw [prod_congr rfl fun w _ => show ∏ j : Fin 2, c_y (σ (Sum.inr (w, j))) = 2 * pw w.1 from (by
      rw [Fin.prod_univ_two]; simp only [c_y, pw, Equiv.symm_apply_apply, mult_isComplex w,
       Nat.cast_ofNat]; rw [mul_self_sqrt (mul_pos two_pos (hy w.1)).le, div_self two_ne_zero,
     rpow_one]), prod_mul_distrib, prod_const, card_univ]), mul_left_comm, ← prod_eq_prod_mul_prod]
 have hdet_B : |B.det| = (Ideal.absNorm a : ℝ) * √|(discr N : ℝ)| * ∏ w, pw w := by
  rw [Matrix.det_mul, Matrix.det_diagonal, abs_mul, abs_of_pos (prod_pos fun i _ => by
    dsimp [c_y]; rcases σ.symm i with v | ⟨w, _⟩ <;> [exact sqrt_pos.2 (hy v.1); exact sqrt_pos.2
     (mul_pos two_pos (hy w.1))]), hprod_cy, hdet_M₀, show (2 : ℝ) ^ r₂ * (∏ w, pw w) *
    ((Ideal.absNorm a : ℝ) * (2 : ℝ)⁻¹ ^ r₂ * √|(discr N : ℝ)|) = ((2 : ℝ) * (2 : ℝ)⁻¹) ^ r₂ *
    ((Ideal.absNorm a : ℝ) * √|(discr N : ℝ)| * ∏ w, pw w) by rw [mul_pow]; ring,
   mul_inv_cancel₀ (by norm_num), one_pow, one_mul]
 have hquad (k : Fin D → ℤ) : ∑ i : Fin D, (∑ j : Fin D, B i j * (k j : ℝ)) ^ 2 = ∑ w : IP,
   (w.mult : ℝ) * y w * (w ((ψ k : R) : N)) ^ 2 := by
  set α : N := ((ψ k : R) : N); set x := NumberField.mixedEmbedding N α; let ex := e_fin.repr x
  have hx_eq : x = ∑ j : Fin D, (k j : ℝ) • b_fin j := by
   rw [show x = NumberField.mixedEmbedding N (∑ j : Fin D, k j • basisOfFractionalIdeal N I_a
     (τ.symm j)) by dsimp [x]; congr 1; simp only [α, ψ, Equiv.trans_apply,
     LinearEquiv.coe_toEquiv, show ∀ z, ((e_a.symm z : R) : N) = (z : N) from fun z => (hch z).2,
     Basis.equivFun_symm_apply, AddSubmonoidClass.coe_finsetSum, AddSubgroupClass.coe_zsmul,
     Basis.reindex_apply, NumberField.basisOfFractionalIdeal_apply], map_sum]
   exact sum_congr rfl fun j _ => by rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]; simp [b_fin,
    b_lat, Basis.reindex_apply, fractionalIdealLatticeBasis_apply]
  simp_rw [fun i : Fin D => show ∑ j : Fin D, B i j * (k j : ℝ) = c_y i * ex i from (by
    simp_rw [show ∀ j : Fin D, B i j * (k j : ℝ) = c_y i * ((k j : ℝ) * e_fin.repr (b_fin j) i)
      from fun j => (by simp only [B, M₀, Matrix.diagonal_mul, Basis.toMatrix_apply]; ring),
     ← mul_sum, ex, hx_eq, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, map_smul,
     Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]), ← Fintype.sum_equiv σ (fun idx => (c_y
    (σ idx) * ex (σ idx)) ^ 2) (fun i => (c_y i * ex i) ^ 2) (fun _ => rfl)]; dsimp [ι]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, show ∑ v : P_re, (c_y (σ (Sum.inl v)) * ex
    (σ (Sum.inl v))) ^ 2 = ∑ v : P_re, (v.1.mult : ℝ) * y v.1 * (v.1 α) ^ 2 from sum_congr rfl
    fun v _ => by simp [ex, c_y, e_fin, he_inl, mult_isReal v, mul_pow, sq_sqrt (hy v.1).le, show
     (x.1 v) ^ 2 = (v.1 α) ^ 2 from (by
      rw [mixedEmbedding_apply_isReal N α v, ← sq_abs, ← norm_eq_abs, ← Complex.norm_real,
       embedding_of_isReal_apply, norm_embedding_eq])], show ∑ w : P_cx, ∑ j : Fin 2, (c_y (σ
     (Sum.inr (w, j))) * ex (σ (Sum.inr (w, j)))) ^ 2 = ∑ w : P_cx, (w.1.mult : ℝ) * y w.1 * (w.1
     α) ^ 2 from sum_congr rfl fun w _ => by rw [Fin.sum_univ_two]; simp only [ex, c_y,
     Equiv.symm_apply_apply, e_fin, Basis.repr_reindex_apply, he_inr, coe_basisOneI_repr,
     mult_isComplex w, Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one]; rw [mul_pow,
     mul_pow, sq_sqrt (by linarith [hy w.1]), ← mul_add, show (x.2 w).re ^ 2 + (x.2 w).im ^ 2 =
     (w.1 α) ^ 2 from (by
       rw [show (x.2 w).re ^ 2 + (x.2 w).im ^ 2 = Complex.normSq (x.2 w) by
         rw [Complex.normSq_apply]; ring, Complex.normSq_eq_norm_sq,
        mixedEmbedding_apply_isComplex N α w, norm_embedding_eq])],
    ← sum_eq_sum_add_sum (fun w : IP => (w.mult : ℝ) * y w * (w α) ^ 2)]
 exact ⟨B, ψ, hdet_B, hquad⟩
end
end SingmastersConjecture
