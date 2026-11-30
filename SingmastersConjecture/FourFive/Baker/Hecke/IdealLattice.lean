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
  set D : ℕ := Module.finrank ℚ N
  set r₂ : ℕ := NumberField.InfinitePlace.nrComplexPlaces N
  let ι := {w : NumberField.InfinitePlace N // w.IsReal} ⊕
    ({w : NumberField.InfinitePlace N // w.IsComplex} × Fin 2)
  have hcard_ι : Fintype.card ι = D := by
    dsimp only [ι, D]
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    change NumberField.InfinitePlace.nrRealPlaces N +
      NumberField.InfinitePlace.nrComplexPlaces N * 2 = Module.finrank ℚ N
    rw [mul_comm]
    exact NumberField.InfinitePlace.card_add_two_mul_card_eq_rank N
  let σ : ι ≃ Fin D := Fintype.equivFinOfCardEq hcard_ι
  let e_real : Module.Basis ι ℝ (NumberField.mixedEmbedding.mixedSpace N) :=
    (Pi.basisFun ℝ {w : NumberField.InfinitePlace N // w.IsReal}).prod
      ((Pi.basis fun _ : {w : NumberField.InfinitePlace N // w.IsComplex} =>
        Complex.basisOneI).reindex
        (Equiv.sigmaEquivProd {w : NumberField.InfinitePlace N // w.IsComplex} (Fin 2)))
  let e_fin : Module.Basis (Fin D) ℝ (NumberField.mixedEmbedding.mixedSpace N) :=
    e_real.reindex σ
  have he_real_inl : ∀ (x : NumberField.mixedEmbedding.mixedSpace N)
      (v : {w : NumberField.InfinitePlace N // w.IsReal}),
      e_real.repr x (Sum.inl v) = x.1 v := by
    rintro ⟨x1, x2⟩ v
    have hstep := Module.Basis.prod_repr_inl
      (Pi.basisFun ℝ {w : NumberField.InfinitePlace N // w.IsReal})
      ((Pi.basis fun _ : {w : NumberField.InfinitePlace N // w.IsComplex} =>
        Complex.basisOneI).reindex
        (Equiv.sigmaEquivProd {w : NumberField.InfinitePlace N // w.IsComplex} (Fin 2)))
      (x1, x2) v
    change ((Pi.basisFun ℝ {w : NumberField.InfinitePlace N // w.IsReal}).prod
      ((Pi.basis fun _ : {w : NumberField.InfinitePlace N // w.IsComplex} =>
        Complex.basisOneI).reindex
        (Equiv.sigmaEquivProd {w : NumberField.InfinitePlace N // w.IsComplex} (Fin 2)))).repr
      (x1, x2) (Sum.inl v) = x1 v
    rw [hstep, Pi.basisFun_repr]
  have he_real_inr0 : ∀ (x : NumberField.mixedEmbedding.mixedSpace N)
      (w : {w : NumberField.InfinitePlace N // w.IsComplex}),
      e_real.repr x (Sum.inr (w, 0)) = (x.2 w).re := by
    rintro ⟨x1, x2⟩ w
    have hstep := Module.Basis.prod_repr_inr
      (Pi.basisFun ℝ {w : NumberField.InfinitePlace N // w.IsReal})
      ((Pi.basis fun _ : {w : NumberField.InfinitePlace N // w.IsComplex} =>
        Complex.basisOneI).reindex
        (Equiv.sigmaEquivProd {w : NumberField.InfinitePlace N // w.IsComplex} (Fin 2)))
      (x1, x2) (w, 0)
    change ((Pi.basisFun ℝ {w : NumberField.InfinitePlace N // w.IsReal}).prod
      ((Pi.basis fun _ : {w : NumberField.InfinitePlace N // w.IsComplex} =>
        Complex.basisOneI).reindex
        (Equiv.sigmaEquivProd {w : NumberField.InfinitePlace N // w.IsComplex} (Fin 2)))).repr
      (x1, x2) (Sum.inr (w, 0)) = (x2 w).re
    rw [hstep, Module.Basis.repr_reindex_apply, Equiv.sigmaEquivProd_symm_apply, Pi.basis_repr]
    exact congrFun (Complex.coe_basisOneI_repr (x2 w)) 0
  have he_real_inr1 : ∀ (x : NumberField.mixedEmbedding.mixedSpace N)
      (w : {w : NumberField.InfinitePlace N // w.IsComplex}),
      e_real.repr x (Sum.inr (w, 1)) = (x.2 w).im := by
    rintro ⟨x1, x2⟩ w
    have hstep := Module.Basis.prod_repr_inr
      (Pi.basisFun ℝ {w : NumberField.InfinitePlace N // w.IsReal})
      ((Pi.basis fun _ : {w : NumberField.InfinitePlace N // w.IsComplex} =>
        Complex.basisOneI).reindex
        (Equiv.sigmaEquivProd {w : NumberField.InfinitePlace N // w.IsComplex} (Fin 2)))
      (x1, x2) (w, 1)
    change ((Pi.basisFun ℝ {w : NumberField.InfinitePlace N // w.IsReal}).prod
      ((Pi.basis fun _ : {w : NumberField.InfinitePlace N // w.IsComplex} =>
        Complex.basisOneI).reindex
        (Equiv.sigmaEquivProd {w : NumberField.InfinitePlace N // w.IsComplex} (Fin 2)))).repr
      (x1, x2) (Sum.inr (w, 1)) = (x2 w).im
    rw [hstep, Module.Basis.repr_reindex_apply, Equiv.sigmaEquivProd_symm_apply, Pi.basis_repr]
    exact congrFun (Complex.coe_basisOneI_repr (x2 w)) 1
  let S₁ : Set ({w : NumberField.InfinitePlace N // w.IsReal} → ℝ) :=
    Set.univ.pi (fun _ => Set.Ico (0 : ℝ) 1)
  let S₂ : Set ({w : NumberField.InfinitePlace N // w.IsComplex} → ℂ) :=
    Set.univ.pi (fun _ => Complex.measurableEquivRealProd ⁻¹'
      (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1))
  have hfd_eq : ZSpan.fundamentalDomain e_real = S₁ ×ˢ S₂ := by
    ext x
    simp only [ZSpan.mem_fundamentalDomain, Set.mem_prod, S₁, S₂, Set.mem_univ_pi,
      Set.mem_preimage, Complex.measurableEquivRealProd_apply]
    constructor
    · intro hx
      refine ⟨fun v => ?_, fun w => ⟨?_, ?_⟩⟩
      · simpa [he_real_inl] using hx (Sum.inl v)
      · simpa [he_real_inr0] using hx (Sum.inr (w, 0))
      · simpa [he_real_inr1] using hx (Sum.inr (w, 1))
    · rintro ⟨h1, h2⟩ (v | ⟨w, j⟩)
      · rw [he_real_inl]; exact h1 v
      · fin_cases j
        · simpa [he_real_inr0] using (h2 w).1
        · simpa [he_real_inr1] using (h2 w).2
  have hvol_efin : MeasureTheory.volume (ZSpan.fundamentalDomain e_fin) = 1 := by
    rw [ZSpan.fundamentalDomain_reindex, hfd_eq]
    change MeasureTheory.volume (S₁ ×ˢ S₂) = 1
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
    have hvol1 : MeasureTheory.volume S₁ = 1 := by
      simp [S₁, MeasureTheory.volume_pi_pi, Real.volume_Ico]
    have hvol2 : MeasureTheory.volume S₂ = 1 := by
      simp only [S₂, MeasureTheory.volume_pi_pi]
      refine Finset.prod_eq_one fun _ _ => ?_
      rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
        (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet]
      rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
      simp [Real.volume_Ico]
    rw [hvol1, hvol2, one_mul]
  let a₀ : nonZeroDivisors (Ideal (NumberField.RingOfIntegers N)) :=
    ⟨a, mem_nonZeroDivisors_of_ne_zero (by rwa [Ideal.zero_eq_bot])⟩
  let I_a : (FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers N)) N)ˣ :=
    FractionalIdeal.mk0 N a₀
  have hI_coe : (I_a : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers N)) N) =
      FractionalIdeal.coeIdeal a :=
    FractionalIdeal.coe_mk0 N a₀
  let b_I := NumberField.fractionalIdealBasis N
    (I_a : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers N)) N)
  let b_lat := NumberField.mixedEmbedding.fractionalIdealLatticeBasis N I_a
  have hcard_J : Fintype.card
      (Module.Free.ChooseBasisIndex ℤ
        ↥((I_a : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers N)) N) :
          Submodule (NumberField.RingOfIntegers N) N)) = D :=
    (Module.finrank_eq_card_basis (NumberField.basisOfFractionalIdeal N I_a)).symm
  let τ : Module.Free.ChooseBasisIndex ℤ
      ↥((I_a : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers N)) N) :
        Submodule (NumberField.RingOfIntegers N) N) ≃ Fin D :=
    Fintype.equivFinOfCardEq hcard_J
  let b_Ifin := b_I.reindex τ
  let b_fin : Module.Basis (Fin D) ℝ (NumberField.mixedEmbedding.mixedSpace N) :=
    b_lat.reindex τ
  have hmem_Ia : ∀ x : N,
      x ∈ ((I_a : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers N)) N) :
        Submodule (NumberField.RingOfIntegers N) N) ↔
      ∃ x' : NumberField.RingOfIntegers N, x' ∈ a ∧ (x' : N) = x := by
    intro x
    change x ∈ (I_a : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers N)) N) ↔ _
    rw [hI_coe, FractionalIdeal.mem_coeIdeal]
  let e_a : a ≃
      ↥((I_a : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers N)) N) :
        Submodule (NumberField.RingOfIntegers N) N) :=
    { toFun := fun x => ⟨(x.1 : N), (hmem_Ia (x.1 : N)).mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun z =>
        ⟨Classical.choose ((hmem_Ia z.1).mp z.2),
         (Classical.choose_spec ((hmem_Ia z.1).mp z.2)).1⟩
      left_inv := fun x => by
        ext
        have hspec := (Classical.choose_spec ((hmem_Ia (x.1 : N)).mp
          ((hmem_Ia (x.1 : N)).mpr ⟨x.1, x.2, rfl⟩))).2
        exact hspec
      right_inv := fun z => by
        ext
        exact (Classical.choose_spec ((hmem_Ia z.1).mp z.2)).2 }
  have he_a_symm_coe : ∀ z :
      ↥((I_a : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers N)) N) :
        Submodule (NumberField.RingOfIntegers N) N),
      ((e_a.symm z : NumberField.RingOfIntegers N) : N) = (z : N) := by
    intro z
    exact (Classical.choose_spec ((hmem_Ia z.1).mp z.2)).2
  let ψ : (Fin D → ℤ) ≃ a := b_Ifin.equivFun.symm.toEquiv.trans e_a.symm
  let M₀ : Matrix (Fin D) (Fin D) ℝ := e_fin.toMatrix b_fin
  let f : NumberField.mixedEmbedding.mixedSpace N ≃ₗ[ℝ]
      NumberField.mixedEmbedding.mixedSpace N :=
    e_fin.equiv b_fin (Equiv.refl (Fin D))
  have hf_repr : ∀ (x : NumberField.mixedEmbedding.mixedSpace N) (i : Fin D),
      b_fin.repr (f x) i = e_fin.repr x i := by
    intro x i
    have hfx : f x = ∑ j : Fin D, (e_fin.repr x j) • b_fin j := by
      conv_lhs => rw [← e_fin.sum_repr x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]
      dsimp only [f]
      rw [Module.Basis.equiv_apply, Equiv.refl_apply]
    rw [hfx, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    have hterm : ∀ j : Fin D,
        (b_fin.repr (e_fin.repr x j • b_fin j)) i =
          if j = i then e_fin.repr x i else 0 := by
      intro j
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs with h
      · subst h; ring
      · ring
    simp_rw [hterm]
    simp
  have hf_image : f '' ZSpan.fundamentalDomain e_fin = ZSpan.fundamentalDomain b_fin := by
    ext m
    simp only [Set.mem_image, ZSpan.mem_fundamentalDomain]
    constructor
    · rintro ⟨x, hx, rfl⟩ i
      rw [hf_repr]
      exact hx i
    · intro hm
      refine ⟨f.symm m, fun i => ?_, f.apply_symm_apply m⟩
      rw [← hf_repr, f.apply_symm_apply]
      exact hm i
  have hf_mat : LinearMap.toMatrix e_fin e_fin f.toLinearMap = M₀ := by
    ext i j
    dsimp only [M₀]
    rw [LinearMap.toMatrix_apply, LinearEquiv.coe_coe, Module.Basis.equiv_apply,
      Equiv.refl_apply, Module.Basis.toMatrix_apply]
  have hf_det : LinearMap.det f.toLinearMap = M₀.det := by
    rw [← LinearMap.det_toMatrix e_fin, hf_mat]
  have hvol_bfin : MeasureTheory.volume (ZSpan.fundamentalDomain b_fin) =
      ENNReal.ofReal |M₀.det| := by
    rw [← hf_image]
    have hhaar := MeasureTheory.Measure.addHaar_image_linearMap
      (MeasureTheory.volume (α := NumberField.mixedEmbedding.mixedSpace N))
      f.toLinearMap (ZSpan.fundamentalDomain e_fin)
    change MeasureTheory.volume (⇑f.toLinearMap '' ZSpan.fundamentalDomain e_fin) = _
    rw [hhaar, hf_det, hvol_efin, mul_one]
  have hdet_M₀ : |M₀.det| = (Ideal.absNorm a : ℝ) * (2 : ℝ)⁻¹ ^ r₂ *
      Real.sqrt |(NumberField.discr N : ℝ)| := by
    have h1 : |M₀.det| = MeasureTheory.volume.real (ZSpan.fundamentalDomain b_lat) := by
      rw [MeasureTheory.measureReal_def, ← ZSpan.fundamentalDomain_reindex b_lat τ]
      change |M₀.det| = (MeasureTheory.volume (ZSpan.fundamentalDomain b_fin)).toReal
      rw [hvol_bfin, ENNReal.toReal_ofReal (abs_nonneg _)]
    rw [h1, ← ZLattice.covolume_eq_measure_fundamentalDomain
      (NumberField.mixedEmbedding.idealLattice N I_a) MeasureTheory.volume
      (NumberField.mixedEmbedding.fundamentalDomain_idealLattice N I_a),
      NumberField.mixedEmbedding.covolume_idealLattice N I_a,
      hI_coe, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]
  let c_y : Fin D → ℝ := fun i =>
    match σ.symm i with
    | Sum.inl v => Real.sqrt (y v.1)
    | Sum.inr (w, _) => Real.sqrt (2 * y w.1)
  let B : Matrix (Fin D) (Fin D) ℝ := Matrix.diagonal c_y * M₀
  have hc_y_pos : ∀ i : Fin D, 0 < c_y i := by
    intro i
    dsimp only [c_y]
    rcases σ.symm i with v | ⟨w, j⟩
    · exact Real.sqrt_pos.mpr (hy v.1)
    · exact Real.sqrt_pos.mpr (mul_pos two_pos (hy w.1))
  have hprod_cy : ∏ i : Fin D, c_y i =
      (2 : ℝ) ^ r₂ * ∏ w : NumberField.InfinitePlace N, (y w) ^ ((w.mult : ℝ) / 2) := by
    rw [← Fintype.prod_equiv σ (fun idx => c_y (σ idx)) c_y (fun _ => rfl)]
    dsimp only [ι]
    rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
    have hreal : ∏ v : {w : NumberField.InfinitePlace N // w.IsReal}, c_y (σ (Sum.inl v)) =
        ∏ v : {w : NumberField.InfinitePlace N // w.IsReal}, (y v.1) ^ ((v.1.mult : ℝ) / 2) := by
      refine Finset.prod_congr rfl fun v _ => ?_
      simp only [c_y, Equiv.symm_apply_apply, NumberField.InfinitePlace.mult_isReal v,
        Nat.cast_one, Real.sqrt_eq_rpow]
    have hcplx :
        ∏ w : {w : NumberField.InfinitePlace N // w.IsComplex},
          ∏ j : Fin 2, c_y (σ (Sum.inr (w, j))) =
        (2 : ℝ) ^ r₂ *
          ∏ w : {w : NumberField.InfinitePlace N // w.IsComplex},
            (y w.1) ^ ((w.1.mult : ℝ) / 2) := by
      have hinner : ∀ w : {w : NumberField.InfinitePlace N // w.IsComplex},
          ∏ j : Fin 2, c_y (σ (Sum.inr (w, j))) =
            2 * (y w.1) ^ ((w.1.mult : ℝ) / 2) := by
        intro w
        rw [Fin.prod_univ_two]
        simp only [c_y, Equiv.symm_apply_apply, NumberField.InfinitePlace.mult_isComplex w,
          Nat.cast_ofNat]
        rw [Real.mul_self_sqrt (by linarith [hy w.1]), div_self (by norm_num), Real.rpow_one]
      simp_rw [hinner]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    rw [hreal, hcplx, mul_left_comm,
      ← NumberField.InfinitePlace.prod_eq_prod_mul_prod
        (fun w : NumberField.InfinitePlace N => (y w) ^ ((w.mult : ℝ) / 2))]
  have hdet_B : |B.det| = (Ideal.absNorm a : ℝ) * Real.sqrt |(NumberField.discr N : ℝ)| *
      ∏ w : NumberField.InfinitePlace N, (y w) ^ ((w.mult : ℝ) / 2) := by
    dsimp only [B]
    rw [Matrix.det_mul, Matrix.det_diagonal, abs_mul,
      abs_of_pos (Finset.prod_pos fun i _ => hc_y_pos i), hprod_cy, hdet_M₀]
    have h2cancel : (2 : ℝ) ^ r₂ * (2 : ℝ)⁻¹ ^ r₂ = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
    calc (2 : ℝ) ^ r₂ * (∏ w : NumberField.InfinitePlace N, (y w) ^ ((w.mult : ℝ) / 2)) *
            ((Ideal.absNorm a : ℝ) * (2 : ℝ)⁻¹ ^ r₂ * Real.sqrt |(NumberField.discr N : ℝ)|)
        = ((2 : ℝ) ^ r₂ * (2 : ℝ)⁻¹ ^ r₂) *
            ((Ideal.absNorm a : ℝ) * Real.sqrt |(NumberField.discr N : ℝ)| *
              ∏ w : NumberField.InfinitePlace N, (y w) ^ ((w.mult : ℝ) / 2)) := by ring
      _ = _ := by rw [h2cancel, one_mul]
  have hquad : ∀ k : Fin D → ℤ,
      ∑ i : Fin D, (∑ j : Fin D, B i j * (k j : ℝ)) ^ 2 =
        ∑ w : NumberField.InfinitePlace N,
          (w.mult : ℝ) * y w * (w ((ψ k : NumberField.RingOfIntegers N) : N)) ^ 2 := by
    intro k
    set α : N := ((ψ k : NumberField.RingOfIntegers N) : N)
    set x : NumberField.mixedEmbedding.mixedSpace N := NumberField.mixedEmbedding N α
    have hα_eq : α = ∑ j : Fin D,
        k j • NumberField.basisOfFractionalIdeal N I_a (τ.symm j) := by
      dsimp only [α, ψ]
      rw [Equiv.trans_apply, LinearEquiv.coe_toEquiv, he_a_symm_coe,
        Module.Basis.equivFun_symm_apply]
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [AddSubgroupClass.coe_zsmul]
      congr 1
      simp only [b_Ifin, Module.Basis.reindex_apply, NumberField.basisOfFractionalIdeal_apply, b_I]
    have hx_eq : x = ∑ j : Fin D, (k j : ℝ) • b_fin j := by
      dsimp only [x]
      rw [hα_eq, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
      congr 1
      simp only [b_fin, b_lat, Module.Basis.reindex_apply,
        NumberField.mixedEmbedding.fractionalIdealLatticeBasis_apply]
    have hBk : ∀ i : Fin D,
        ∑ j : Fin D, B i j * (k j : ℝ) = c_y i * e_fin.repr x i := by
      intro i
      have hrow : ∀ j : Fin D, B i j * (k j : ℝ) =
          c_y i * ((k j : ℝ) * e_fin.repr (b_fin j) i) := by
        intro j
        dsimp only [B, M₀]
        rw [Matrix.diagonal_mul, Module.Basis.toMatrix_apply]
        ring
      simp_rw [hrow, ← Finset.mul_sum]
      congr 1
      rw [hx_eq, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    simp_rw [hBk]
    rw [← Fintype.sum_equiv σ (fun idx => (c_y (σ idx) * e_fin.repr x (σ idx)) ^ 2)
      (fun i => (c_y i * e_fin.repr x i) ^ 2) (fun _ => rfl)]
    dsimp only [ι]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hreal_sum :
        ∑ v : {w : NumberField.InfinitePlace N // w.IsReal},
          (c_y (σ (Sum.inl v)) * e_fin.repr x (σ (Sum.inl v))) ^ 2 =
        ∑ v : {w : NumberField.InfinitePlace N // w.IsReal},
          (v.1.mult : ℝ) * y v.1 * (v.1 α) ^ 2 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      have hrepr : e_fin.repr x (σ (Sum.inl v)) = x.1 v := by
        simp [e_fin, he_real_inl]
      have hxv : (x.1 v) ^ 2 = (v.1 α) ^ 2 := by
        have hx1 : x.1 v = NumberField.InfinitePlace.embedding_of_isReal v.2 α :=
          NumberField.mixedEmbedding.mixedEmbedding_apply_isReal N α v
        rw [hx1, ← sq_abs, ← Real.norm_eq_abs, ← Complex.norm_real,
          NumberField.InfinitePlace.embedding_of_isReal_apply,
          NumberField.InfinitePlace.norm_embedding_eq]
      simp only [c_y, Equiv.symm_apply_apply, hrepr, NumberField.InfinitePlace.mult_isReal v,
        Nat.cast_one, one_mul]
      rw [mul_pow, Real.sq_sqrt (hy v.1).le, hxv]
    have hcplx_sum :
        ∑ w : {w : NumberField.InfinitePlace N // w.IsComplex},
          ∑ j : Fin 2, (c_y (σ (Sum.inr (w, j))) * e_fin.repr x (σ (Sum.inr (w, j)))) ^ 2 =
        ∑ w : {w : NumberField.InfinitePlace N // w.IsComplex},
          (w.1.mult : ℝ) * y w.1 * (w.1 α) ^ 2 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Fin.sum_univ_two]
      have hrepr0 : e_fin.repr x (σ (Sum.inr (w, 0))) = (x.2 w).re := by
        simp [e_fin, he_real_inr0]
      have hrepr1 : e_fin.repr x (σ (Sum.inr (w, 1))) = (x.2 w).im := by
        simp [e_fin, he_real_inr1]
      have hxw : (x.2 w).re ^ 2 + (x.2 w).im ^ 2 = (w.1 α) ^ 2 := by
        have hx2 : x.2 w = w.1.embedding α :=
          NumberField.mixedEmbedding.mixedEmbedding_apply_isComplex N α w
        have hnsq : (x.2 w).re ^ 2 + (x.2 w).im ^ 2 = Complex.normSq (x.2 w) := by
          rw [Complex.normSq_apply]; ring
        rw [hnsq, Complex.normSq_eq_norm_sq, hx2, NumberField.InfinitePlace.norm_embedding_eq]
      simp only [c_y, Equiv.symm_apply_apply, hrepr0, hrepr1,
        NumberField.InfinitePlace.mult_isComplex w, Nat.cast_ofNat]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith [hy w.1]), ← mul_add, hxw]
    rw [hreal_sum, hcplx_sum,
      ← NumberField.InfinitePlace.sum_eq_sum_add_sum
        (fun w : NumberField.InfinitePlace N => (w.mult : ℝ) * y w * (w α) ^ 2)]
  exact ⟨B, ψ, hdet_B, hquad⟩

end SingmastersConjecture
