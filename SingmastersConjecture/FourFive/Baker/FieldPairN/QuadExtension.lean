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
public import SingmastersConjecture.FourFive.Baker.FieldPairN.Defs

@[expose] public section

namespace SingmastersConjecture

theorem n45_quadratic_extension_invariants (r : ℤ)
    [Fact (Irreducible (polyGs45 ℚ))]
    [Fact (Irreducible (quadPoly45 r))]
    [NumberField (N45 r)]
    (hdegF : Module.finrank ℚ F45 = 10)
    (hs_int : IsIntegral ℤ s45)
    (hp_int : IsIntegral ℤ p45)
    (hdiscrF : |NumberField.discr F45| = 29 ^ 6 * 1009 ^ 3)
    (hr1F : NumberField.InfinitePlace.nrRealPlaces F45 = 2)
    (hr2F : NumberField.InfinitePlace.nrComplexPlaces F45 = 4)
    (hα_pos : ∀ τ : F45 →+* ℝ, 0 < τ (alpha45 r))
    (hα_norm : Algebra.norm ℚ (alpha45 r) = 625) :
    ∃ (ι : N45 r ≃ₐ[F45] N45 r) (vPlus : Fin 6 → NumberField.InfinitePlace (N45 r)),
      ι (sqrtAlpha45 r) = -sqrtAlpha45 r ∧
      Module.finrank ℚ (N45 r) = 20 ∧
      NumberField.InfinitePlace.nrRealPlaces (N45 r) = 4 ∧
      NumberField.InfinitePlace.nrComplexPlaces (N45 r) = 8 ∧
      NumberField.Units.torsionOrder (N45 r) = 2 ∧
      (29 ^ 6 * 1009 ^ 3) ^ 2 ≤ |NumberField.discr (N45 r)| ∧
      |NumberField.discr (N45 r)| ≤ 2 ^ 20 * 5 ^ 4 * (29 ^ 6 * 1009 ^ 3) ^ 2 ∧
      (∀ x : N45 r, ι (ι x) = x) ∧
      (∀ x : N45 r, algebraMap F45 (N45 r) (Algebra.norm F45 x) = x * ι x) ∧
      Function.Bijective (Sum.elim vPlus (fun i => (vPlus i).comap ι.toRingHom)) ∧
      (∀ i : Fin 6, ((vPlus i).comap (algebraMap F45 (N45 r))).mult = (vPlus i).mult) ∧
      Function.Bijective (fun i : Fin 6 => (vPlus i).comap (algebraMap F45 (N45 r))) :=
by
  classical
  have : IsScalarTower ℚ F45 (N45 r) :=
    IsScalarTower.of_algebraMap_eq (fun q => by
      change algebraMap ℚ (N45 r) q = algebraMap F45 (N45 r) (algebraMap ℚ F45 q)
      simp only [eq_ratCast, map_ratCast])
  have hdegQ : (quadPoly45 r).natDegree = 2 := by
    simp only [quadPoly45]
    exact Polynomial.natDegree_X_pow_sub_C
  have hQ_ne : quadPoly45 r ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdegQ
    omega
  let pb : PowerBasis F45 (N45 r) := AdjoinRoot.powerBasis hQ_ne
  have : Module.Finite F45 (N45 r) := pb.finite
  have hdim : pb.dim = 2 := by
    rw [AdjoinRoot.powerBasis_dim, hdegQ]
  have hdegNF : Module.finrank F45 (N45 r) = 2 := by
    rw [pb.finrank, hdim]
  have hdegN : Module.finrank ℚ (N45 r) = 20 := by
    rw [← Module.finrank_mul_finrank ℚ F45 (N45 r), hdegF, hdegNF]
  let b₂ : Module.Basis (Fin 2) F45 (N45 r) := pb.basis.reindex (finCongr hdim)
  have hb₂0 : b₂ 0 = 1 := by
    simp only [b₂, Module.Basis.reindex_apply, finCongr_symm, finCongr_apply,
      PowerBasis.basis_eq_pow, Fin.val_cast, Fin.val_zero, pow_zero]
  have hb₂1 : b₂ 1 = sqrtAlpha45 r := by
    simp only [b₂, Module.Basis.reindex_apply, finCongr_symm, finCongr_apply,
      PowerBasis.basis_eq_pow, Fin.val_cast, Fin.val_one, pow_one, pb, AdjoinRoot.powerBasis_gen]
    rfl
  have hω_sq : sqrtAlpha45 r ^ 2 = algebraMap F45 (N45 r) (alpha45 r) := by
    have h0 : Polynomial.eval₂ (algebraMap F45 (N45 r)) (sqrtAlpha45 r)
        (Polynomial.X ^ 2 - Polynomial.C (alpha45 r)) = 0 :=
      AdjoinRoot.eval₂_root (quadPoly45 r)
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h0
    exact sub_eq_zero.mp h0
  have hev_neg : Polynomial.eval₂ (Algebra.ofId F45 (N45 r) : F45 →+* N45 r)
      (-sqrtAlpha45 r) (quadPoly45 r) = 0 := by
    simp only [quadPoly45, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
      neg_sq]
    change sqrtAlpha45 r ^ 2 - algebraMap F45 (N45 r) (alpha45 r) = 0
    rw [hω_sq, sub_self]
  let ι₀ : N45 r →ₐ[F45] N45 r :=
    AdjoinRoot.liftAlgHom (quadPoly45 r) (Algebra.ofId F45 (N45 r)) (-sqrtAlpha45 r) hev_neg
  have hι₀_root : ι₀ (sqrtAlpha45 r) = -sqrtAlpha45 r :=
    AdjoinRoot.liftAlgHom_root (quadPoly45 r) (Algebra.ofId F45 (N45 r)) (-sqrtAlpha45 r) hev_neg
  have hι₀_comp : ι₀.comp ι₀ = AlgHom.id F45 (N45 r) := by
    apply AdjoinRoot.algHom_ext
    change ι₀ (ι₀ (sqrtAlpha45 r)) = sqrtAlpha45 r
    rw [hι₀_root, map_neg, hι₀_root, neg_neg]
  let ι : N45 r ≃ₐ[F45] N45 r := AlgEquiv.ofAlgHom ι₀ ι₀ hι₀_comp hι₀_comp
  have hι_root : ι (sqrtAlpha45 r) = -sqrtAlpha45 r := hι₀_root
  have hι_inv : ∀ x : N45 r, ι (ι x) = x := fun x => AlgHom.congr_fun hι₀_comp x
  have hcoord_repr : ∀ x : N45 r,
      x = algebraMap F45 (N45 r) (b₂.repr x 0) +
        algebraMap F45 (N45 r) (b₂.repr x 1) * sqrtAlpha45 r := by
    intro x
    have hs := (b₂.sum_repr x).symm
    rw [Fin.sum_univ_two, hb₂0, hb₂1, Algebra.smul_def, Algebra.smul_def, mul_one] at hs
    exact hs
  have hcoord : ∀ x : N45 r,
      ∃ u v : F45, x = algebraMap F45 (N45 r) u + algebraMap F45 (N45 r) v * sqrtAlpha45 r :=
    fun x => ⟨b₂.repr x 0, b₂.repr x 1, hcoord_repr x⟩
  have hleftMul_entries : ∀ x : N45 r,
      Algebra.leftMulMatrix b₂ x 0 0 = b₂.repr x 0 ∧
      Algebra.leftMulMatrix b₂ x 1 0 = b₂.repr x 1 ∧
      Algebra.leftMulMatrix b₂ x 0 1 = alpha45 r * b₂.repr x 1 ∧
      Algebra.leftMulMatrix b₂ x 1 1 = b₂.repr x 0 := by
    intro x
    set u : F45 := b₂.repr x 0
    set v : F45 := b₂.repr x 1
    have hx_mul0 : x * b₂ 0 = x := by rw [hb₂0, mul_one]
    have hx_mul1 : x * b₂ 1 = (alpha45 r * v) • b₂ 0 + u • b₂ 1 := by
      rw [hb₂0, hb₂1, Algebra.smul_def, Algebra.smul_def, mul_one, map_mul]
      calc x * sqrtAlpha45 r
          = (algebraMap F45 (N45 r) u + algebraMap F45 (N45 r) v * sqrtAlpha45 r) *
              sqrtAlpha45 r := by rw [← hcoord_repr x]
        _ = algebraMap F45 (N45 r) u * sqrtAlpha45 r +
              algebraMap F45 (N45 r) v * sqrtAlpha45 r ^ 2 := by ring
        _ = algebraMap F45 (N45 r) u * sqrtAlpha45 r +
              algebraMap F45 (N45 r) v * algebraMap F45 (N45 r) (alpha45 r) := by rw [hω_sq]
        _ = algebraMap F45 (N45 r) (alpha45 r) * algebraMap F45 (N45 r) v +
              algebraMap F45 (N45 r) u * sqrtAlpha45 r := by ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Algebra.leftMulMatrix_eq_repr_mul, hx_mul0]
    · rw [Algebra.leftMulMatrix_eq_repr_mul, hx_mul0]
    · rw [Algebra.leftMulMatrix_eq_repr_mul, hx_mul1, map_add, map_smul, map_smul,
        b₂.repr_self, b₂.repr_self]
      simp
    · rw [Algebra.leftMulMatrix_eq_repr_mul, hx_mul1, map_add, map_smul, map_smul,
        b₂.repr_self, b₂.repr_self]
      simp
  have hι_norm : ∀ x : N45 r, algebraMap F45 (N45 r) (Algebra.norm F45 x) = x * ι x := by
    intro x
    set u : F45 := b₂.repr x 0
    set v : F45 := b₂.repr x 1
    rcases hleftMul_entries x with ⟨h00, h10, h01, h11⟩
    have hnorm : Algebra.norm F45 x = u ^ 2 - alpha45 r * v ^ 2 := by
      rw [Algebra.norm_eq_matrix_det b₂ x, Matrix.det_fin_two, h00, h10, h01, h11]
      ring
    have hιx : ι x = algebraMap F45 (N45 r) u - algebraMap F45 (N45 r) v * sqrtAlpha45 r := by
      conv_lhs => rw [hcoord_repr x]
      rw [map_add, map_mul, ι.commutes, ι.commutes, hι_root]
      ring
    rw [hnorm, map_sub, map_pow, map_mul, map_pow]
    conv_rhs => rw [hιx, hcoord_repr x]
    calc algebraMap F45 (N45 r) u ^ 2 -
            algebraMap F45 (N45 r) (alpha45 r) * algebraMap F45 (N45 r) v ^ 2
        = algebraMap F45 (N45 r) u ^ 2 -
            sqrtAlpha45 r ^ 2 * algebraMap F45 (N45 r) v ^ 2 := by rw [hω_sq]
      _ = (algebraMap F45 (N45 r) u + algebraMap F45 (N45 r) v * sqrtAlpha45 r) *
            (algebraMap F45 (N45 r) u - algebraMap F45 (N45 r) v * sqrtAlpha45 r) := by ring
  have htr_all : ∀ x : N45 r, Algebra.trace F45 (N45 r) x = 2 * b₂.repr x 0 := by
    intro x
    rcases hleftMul_entries x with ⟨h00, _, _, h11⟩
    rw [Algebra.trace_eq_matrix_trace b₂ x, Matrix.trace_fin_two, h00, h11, two_mul]
  have htr_base : ∀ u : F45,
      Algebra.trace F45 (N45 r) (algebraMap F45 (N45 r) u) = 2 * u := by
    intro u
    rw [htr_all]
    have hu : algebraMap F45 (N45 r) u = u • b₂ 0 := by
      rw [hb₂0, Algebra.smul_def, mul_one]
    rw [hu, map_smul, b₂.repr_self]
    simp
  have htr_omega : ∀ u : F45,
      Algebra.trace F45 (N45 r) (algebraMap F45 (N45 r) u * sqrtAlpha45 r) = 0 := by
    intro u
    rw [htr_all]
    have hu : algebraMap F45 (N45 r) u * sqrtAlpha45 r = u • b₂ 1 := by
      rw [hb₂1, Algebra.smul_def]
    rw [hu, map_smul, b₂.repr_self]
    simp
  let wR : (F45 →+* ℝ) → Bool → ℝ := fun τR b =>
    if b then Real.sqrt (τR (alpha45 r)) else -Real.sqrt (τR (alpha45 r))
  have hwR_sq : ∀ (τR : F45 →+* ℝ) (b : Bool), (wR τR b) ^ 2 = τR (alpha45 r) := by
    intro τR b
    dsimp only [wR]
    split_ifs
    · exact Real.sq_sqrt (hα_pos τR).le
    · rw [neg_sq]; exact Real.sq_sqrt (hα_pos τR).le
  have hevR : ∀ (τR : F45 →+* ℝ) (b : Bool),
      Polynomial.eval₂ τR (wR τR b) (quadPoly45 r) = 0 := by
    intro τR b
    simp only [quadPoly45, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    rw [hwR_sq, sub_self]
  let liftR : (F45 →+* ℝ) → Bool → (N45 r →+* ℝ) := fun τR b =>
    AdjoinRoot.lift τR (wR τR b) (hevR τR b)
  have hisReal_ofReal : ∀ (σR : N45 r →+* ℝ),
      NumberField.ComplexEmbedding.IsReal (Complex.ofRealHom.comp σR) := by
    intro σR
    rw [NumberField.ComplexEmbedding.isReal_iff]
    apply RingHom.ext; intro x
    rw [NumberField.ComplexEmbedding.conjugate_coe_eq]
    simp [Complex.conj_ofReal]
  have hisReal_restrict : ∀ (σ : N45 r →+* ℂ),
      NumberField.ComplexEmbedding.IsReal σ →
      NumberField.ComplexEmbedding.IsReal (σ.comp (algebraMap F45 (N45 r))) := by
    intro σ hσ
    rw [NumberField.ComplexEmbedding.isReal_iff] at hσ ⊢
    apply RingHom.ext; intro x
    rw [NumberField.ComplexEmbedding.conjugate_coe_eq]
    have h := RingHom.congr_fun hσ (algebraMap F45 (N45 r) x)
    rw [NumberField.ComplexEmbedding.conjugate_coe_eq] at h
    exact h
  let eReal : {τ : F45 →+* ℂ // NumberField.ComplexEmbedding.IsReal τ} × Bool ≃
      {σ : N45 r →+* ℂ // NumberField.ComplexEmbedding.IsReal σ} :=
    { toFun := fun p =>
        ⟨Complex.ofRealHom.comp (liftR p.1.2.embedding p.2),
          hisReal_ofReal (liftR p.1.2.embedding p.2)⟩
      invFun := fun q =>
        (⟨q.1.comp (algebraMap F45 (N45 r)), hisReal_restrict q.1 q.2⟩,
          decide (0 < q.2.embedding (sqrtAlpha45 r)))
      left_inv := by
        rintro ⟨⟨τ, hτ⟩, b⟩
        apply Prod.ext
        · apply Subtype.ext
          apply RingHom.ext; intro x
          simp only [RingHom.comp_apply, Complex.ofRealHom_eq_coe, liftR]
          rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
          exact hτ.coe_embedding_apply x
        · dsimp only
          have hσ_emb : (hisReal_ofReal (liftR hτ.embedding b)).embedding (sqrtAlpha45 r) =
              wR hτ.embedding b := by
            apply Complex.ofReal_injective
            rw [(hisReal_ofReal (liftR hτ.embedding b)).coe_embedding_apply]
            simp only [RingHom.comp_apply, Complex.ofRealHom_eq_coe, liftR, sqrtAlpha45,
              AdjoinRoot.lift_root]
          rw [hσ_emb]
          have hsqp : 0 < Real.sqrt (hτ.embedding (alpha45 r)) :=
            Real.sqrt_pos.mpr (hα_pos hτ.embedding)
          cases b
          · simp only [wR, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, not_lt]
            linarith
          · simp only [wR, ↓reduceIte, decide_eq_true_eq]
            exact hsqp
      right_inv := by
        rintro ⟨σ, hσ⟩
        apply Subtype.ext
        dsimp only
        let hτ := hisReal_restrict σ hσ
        let b : Bool := decide (0 < hσ.embedding (sqrtAlpha45 r))
        apply AdjoinRoot.ringHom_ext
        · apply RingHom.ext; intro x
          simp only [RingHom.comp_apply, Complex.ofRealHom_eq_coe, liftR, AdjoinRoot.lift_of]
          rw [hτ.coe_embedding_apply, RingHom.comp_apply, AdjoinRoot.algebraMap_eq]
        · simp only [RingHom.comp_apply, Complex.ofRealHom_eq_coe, liftR, AdjoinRoot.lift_root]
          change ((wR hτ.embedding b : ℝ) : ℂ) = σ (sqrtAlpha45 r)
          rw [← hσ.coe_embedding_apply]
          congr 1
          have hτ_eq : hτ.embedding = hσ.embedding.comp (algebraMap F45 (N45 r)) := by
            apply RingHom.ext; intro x
            apply Complex.ofReal_injective
            rw [hτ.coe_embedding_apply, RingHom.comp_apply, RingHom.comp_apply,
              hσ.coe_embedding_apply]
          have hsq : (hσ.embedding (sqrtAlpha45 r)) ^ 2 =
              (Real.sqrt (hτ.embedding (alpha45 r))) ^ 2 := by
            rw [Real.sq_sqrt (hα_pos hτ.embedding).le, ← map_pow, hω_sq, hτ_eq,
              RingHom.comp_apply]
          have hsqp : 0 < Real.sqrt (hτ.embedding (alpha45 r)) :=
            Real.sqrt_pos.mpr (hα_pos hτ.embedding)
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
          · have hb : b = true := by
              simp only [b, hpos, decide_eq_true_eq]
              exact hsqp
            simp only [wR, hb, ↓reduceIte, hpos]
          · have hb : b = false := by
              simp only [b, hneg, decide_eq_false_iff_not, not_lt]
              linarith
            simp only [wR, hb, Bool.false_eq_true, ↓reduceIte, hneg] }
  have hr1N : NumberField.InfinitePlace.nrRealPlaces (N45 r) = 4 := by
    rw [← NumberField.InfinitePlace.card_real_embeddings (N45 r),
      ← Fintype.card_congr eReal, Fintype.card_prod, Fintype.card_bool,
      NumberField.InfinitePlace.card_real_embeddings F45, hr1F]
  have hr2N : NumberField.InfinitePlace.nrComplexPlaces (N45 r) = 8 := by
    have hsig := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (N45 r)
    rw [hr1N, hdegN] at hsig
    omega
  have hcard_realN_pos :
      0 < Fintype.card {σ : N45 r →+* ℂ // NumberField.ComplexEmbedding.IsReal σ} := by
    rw [NumberField.InfinitePlace.card_real_embeddings, hr1N]
    norm_num
  rcases Fintype.card_pos_iff.mp hcard_realN_pos with ⟨⟨σ₀, hσ₀⟩⟩
  let σR₀ : N45 r →+* ℝ := hσ₀.embedding
  have hwN : NumberField.Units.torsionOrder (N45 r) = 2 := by
    rw [NumberField.Units.torsionOrder]
    let e1 : NumberField.Units.torsion (N45 r) := ⟨1, one_mem _⟩
    let em1 : NumberField.Units.torsion (N45 r) := ⟨-1, by
      rw [NumberField.Units.mem_torsion]
      intro w
      change w.1 (-1 : N45 r) = 1
      rw [w.1.map_neg, map_one]⟩
    have hne : e1 ≠ em1 := by
      intro h
      have h1 : (1 : N45 r) = (-1 : N45 r) := by
        have := congrArg (fun x : NumberField.Units.torsion (N45 r) =>
          ((x.1 : NumberField.RingOfIntegers (N45 r)) : N45 r)) h
        simpa [e1, em1] using this
      have h2 : (2 : N45 r) = 0 := by linear_combination h1
      exact absurd h2 (by norm_num)
    let : Fintype (NumberField.Units.torsion (N45 r)) := Fintype.ofFinite _
    have huniv : (Finset.univ : Finset (NumberField.Units.torsion (N45 r))) = {e1, em1} := by
      ext ⟨u, hu⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rw [NumberField.Units.mem_torsion] at hu
      let w : NumberField.InfinitePlace (N45 r) :=
        NumberField.InfinitePlace.mk (Complex.ofRealHom.comp σR₀)
      have hw := hu w
      have hval : w ((u : NumberField.RingOfIntegers (N45 r)) : N45 r) =
          |σR₀ ((u : NumberField.RingOfIntegers (N45 r)) : N45 r)| := by
        rw [NumberField.InfinitePlace.apply, RingHom.comp_apply, Complex.ofRealHom_eq_coe,
          Complex.norm_real, Real.norm_eq_abs]
      rw [hval, abs_eq zero_le_one] at hw
      have hσR₀_inj : Function.Injective σR₀ := by
        intro a b hab
        by_contra hne
        have hsub : a - b ≠ 0 := sub_ne_zero.mpr hne
        have h1 : σR₀ ((a - b) * (a - b)⁻¹) = 1 := by rw [mul_inv_cancel₀ hsub, map_one]
        rw [map_mul, map_sub, hab, sub_self, zero_mul] at h1
        exact zero_ne_one h1
      rcases hw with h1 | hm1
      · left
        apply Subtype.ext; apply Units.ext; apply Subtype.ext
        apply hσR₀_inj
        change σR₀ ((u : NumberField.RingOfIntegers (N45 r)) : N45 r) = σR₀ (1 : N45 r)
        rw [h1, map_one]
      · right
        apply Subtype.ext; apply Units.ext; apply Subtype.ext
        apply hσR₀_inj
        change σR₀ ((u : NumberField.RingOfIntegers (N45 r)) : N45 r) = σR₀ (-1 : N45 r)
        rw [hm1, map_neg, map_one]
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, huniv, Finset.card_pair hne]
  have hα_ne : alpha45 r ≠ 0 := by
    have hcardF_pos :
        0 < Fintype.card {τ : F45 →+* ℂ // NumberField.ComplexEmbedding.IsReal τ} := by
      rw [NumberField.InfinitePlace.card_real_embeddings, hr1F]
      norm_num
    rcases Fintype.card_pos_iff.mp hcardF_pos with ⟨⟨τ₀, hτ₀⟩⟩
    intro h0
    have hpos := hα_pos hτ₀.embedding
    rw [h0, map_zero] at hpos
    exact lt_irrefl 0 hpos
  have hcardF_pl : Fintype.card (NumberField.InfinitePlace F45) = 6 := by
    rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, hr1F, hr2F]
  have hcardN_pl : Fintype.card (NumberField.InfinitePlace (N45 r)) = 12 := by
    rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, hr1N, hr2N]
  let eF : Fin 6 ≃ NumberField.InfinitePlace F45 := (Fintype.equivFinOfCardEq hcardF_pl).symm
  have hlift_exists : ∀ v : NumberField.InfinitePlace F45,
      ∃ σ : N45 r →+* ℂ,
        σ.comp (algebraMap F45 (N45 r)) = v.embedding ∧
        (NumberField.ComplexEmbedding.IsReal σ ↔ v.IsReal) := by
    intro v
    by_cases hv : v.IsReal
    · have hτ : NumberField.ComplexEmbedding.IsReal v.embedding :=
        NumberField.InfinitePlace.isReal_iff.mp hv
      let σ : N45 r →+* ℂ := Complex.ofRealHom.comp (liftR hτ.embedding true)
      refine ⟨σ, ?_, ?_⟩
      · apply RingHom.ext; intro x
        simp only [σ, RingHom.comp_apply, Complex.ofRealHom_eq_coe, liftR]
        rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
        exact hτ.coe_embedding_apply x
      · exact ⟨fun _ => hv, fun _ => hisReal_ofReal (liftR hτ.embedding true)⟩
    · rcases IsAlgClosed.exists_pow_nat_eq (v.embedding (alpha45 r)) (by norm_num : 0 < 2)
        with ⟨wC, hwC⟩
      have hevC : Polynomial.eval₂ v.embedding wC (quadPoly45 r) = 0 := by
        simp only [quadPoly45, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
        rw [hwC, sub_self]
      let σ : N45 r →+* ℂ := AdjoinRoot.lift v.embedding wC hevC
      have hcomp : σ.comp (algebraMap F45 (N45 r)) = v.embedding := by
        apply RingHom.ext; intro x
        simp only [σ, RingHom.comp_apply]
        rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
      refine ⟨σ, hcomp, ?_⟩
      constructor
      · intro hσ_real
        have hτ_real : NumberField.ComplexEmbedding.IsReal v.embedding := by
          rw [← hcomp]
          exact hisReal_restrict σ hσ_real
        exact absurd (NumberField.InfinitePlace.isReal_iff.mpr hτ_real) hv
      · intro h; exact absurd h hv
  let σLift : Fin 6 → (N45 r →+* ℂ) := fun i => Classical.choose (hlift_exists (eF i))
  have hσLift_comp : ∀ i : Fin 6,
      (σLift i).comp (algebraMap F45 (N45 r)) = (eF i).embedding :=
    fun i => (Classical.choose_spec (hlift_exists (eF i))).1
  have hσLift_real : ∀ i : Fin 6,
      NumberField.ComplexEmbedding.IsReal (σLift i) ↔ (eF i).IsReal :=
    fun i => (Classical.choose_spec (hlift_exists (eF i))).2
  let vPlus : Fin 6 → NumberField.InfinitePlace (N45 r) :=
    fun i => NumberField.InfinitePlace.mk (σLift i)
  have hv_comap_eq : ∀ i : Fin 6, (vPlus i).comap (algebraMap F45 (N45 r)) = eF i := by
    intro i
    simp only [vPlus]
    rw [NumberField.InfinitePlace.comap_mk, hσLift_comp i, NumberField.InfinitePlace.mk_embedding]
  have hv_Fbij : Function.Bijective
    (fun i : Fin 6 => (vPlus i).comap (algebraMap F45 (N45 r))) := by
    have hfun : (fun i : Fin 6 => (vPlus i).comap (algebraMap F45 (N45 r))) = eF :=
      funext hv_comap_eq
    rw [hfun]
    exact eF.bijective
  have hv_mult : ∀ i : Fin 6,
      ((vPlus i).comap (algebraMap F45 (N45 r))).mult = (vPlus i).mult := by
    intro i
    rw [hv_comap_eq i]
    have hiff : (vPlus i).IsReal ↔ (eF i).IsReal := by
      simp only [vPlus]
      rw [NumberField.InfinitePlace.isReal_mk_iff, hσLift_real i]
    by_cases hv : (eF i).IsReal
    · have hv' : (vPlus i).IsReal := hiff.mpr hv
      rw [NumberField.InfinitePlace.mult_isReal ⟨eF i, hv⟩,
        NumberField.InfinitePlace.mult_isReal ⟨vPlus i, hv'⟩]
    · have hc : (eF i).IsComplex := NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hv
      have hc' : (vPlus i).IsComplex :=
        NumberField.InfinitePlace.not_isReal_iff_isComplex.mp (fun h => hv (hiff.mp h))
      rw [NumberField.InfinitePlace.mult_isComplex ⟨eF i, hc⟩,
        NumberField.InfinitePlace.mult_isComplex ⟨vPlus i, hc'⟩]
  have hv_comap_ι : ∀ i : Fin 6,
      ((vPlus i).comap ι.toRingHom).comap (algebraMap F45 (N45 r)) = eF i := by
    intro i
    simp only [vPlus]
    rw [NumberField.InfinitePlace.comap_mk, NumberField.InfinitePlace.comap_mk, RingHom.comp_assoc]
    have hι_alg : ι.toRingHom.comp (algebraMap F45 (N45 r)) = algebraMap F45 (N45 r) := by
      apply RingHom.ext; intro x
      exact ι.commutes x
    rw [hι_alg, hσLift_comp i, NumberField.InfinitePlace.mk_embedding]
  have hv_neq_ι : ∀ i : Fin 6, vPlus i ≠ (vPlus i).comap ι.toRingHom := by
    intro i heq
    simp only [vPlus] at heq
    rw [NumberField.InfinitePlace.comap_mk, NumberField.InfinitePlace.mk_eq_iff] at heq
    have hroot_ne : σLift i (sqrtAlpha45 r) ≠ 0 := by
      intro h0
      have hsq : σLift i (sqrtAlpha45 r ^ 2) = 0 := by rw [map_pow, h0, zero_pow (by norm_num)]
      rw [hω_sq] at hsq
      have hα0 : (eF i).embedding (alpha45 r) = 0 := by
        rw [← hσLift_comp i, RingHom.comp_apply]
        exact hsq
      exact (map_ne_zero (eF i).embedding).mpr hα_ne hα0
    have hcaseA : σLift i = (σLift i).comp ι.toRingHom → False := by
      intro h
      have h1 := RingHom.congr_fun h (sqrtAlpha45 r)
      rw [RingHom.comp_apply] at h1
      change σLift i (sqrtAlpha45 r) = σLift i (ι (sqrtAlpha45 r)) at h1
      rw [hι_root, map_neg] at h1
      have h2 : (2 : ℂ) * σLift i (sqrtAlpha45 r) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp h2 with h20 | hr0
      · norm_num at h20
      · exact hroot_ne hr0
    rcases heq with hA | hB
    · exact hcaseA hA
    · by_cases hv : (eF i).IsReal
      · have hσ_real : NumberField.ComplexEmbedding.IsReal (σLift i) := (hσLift_real i).mpr hv
        rw [NumberField.ComplexEmbedding.isReal_iff.mp hσ_real] at hB
        exact hcaseA hB
      · have hτ_real : NumberField.ComplexEmbedding.IsReal (eF i).embedding := by
          rw [NumberField.ComplexEmbedding.isReal_iff]
          apply RingHom.ext; intro x
          rw [NumberField.ComplexEmbedding.conjugate_coe_eq]
          have h1 := RingHom.congr_fun hB (algebraMap F45 (N45 r) x)
          rw [NumberField.ComplexEmbedding.conjugate_coe_eq, RingHom.comp_apply] at h1
          change (starRingEnd ℂ) (σLift i (algebraMap F45 (N45 r) x)) =
            σLift i (ι (algebraMap F45 (N45 r) x)) at h1
          rw [ι.commutes] at h1
          have h2 : σLift i (algebraMap F45 (N45 r) x) = (eF i).embedding x := by
            rw [← hσLift_comp i, RingHom.comp_apply]
          rw [h2] at h1
          exact h1
        exact hv (NumberField.InfinitePlace.isReal_iff.mpr hτ_real)
  have hv_bij :
      Function.Bijective (Sum.elim vPlus (fun i => (vPlus i).comap ι.toRingHom)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · intro a b hab
      rcases a with i | i <;> rcases b with j | j
      · have h := congrArg (fun w => w.comap (algebraMap F45 (N45 r))) hab
        simp only [Sum.elim_inl, hv_comap_eq] at h
        rw [eF.injective h]
      · have h := congrArg (fun w => w.comap (algebraMap F45 (N45 r))) hab
        simp only [Sum.elim_inl, Sum.elim_inr, hv_comap_eq, hv_comap_ι] at h
        have hij := eF.injective h
        subst hij
        exact absurd hab (hv_neq_ι i)
      · have h := congrArg (fun w => w.comap (algebraMap F45 (N45 r))) hab
        simp only [Sum.elim_inl, Sum.elim_inr, hv_comap_eq, hv_comap_ι] at h
        have hij := eF.injective h
        subst hij
        exact absurd hab.symm (hv_neq_ι i)
      · have h := congrArg (fun w => w.comap (algebraMap F45 (N45 r))) hab
        simp only [Sum.elim_inr, hv_comap_ι] at h
        rw [eF.injective h]
    · rw [Fintype.card_sum, Fintype.card_fin, hcardN_pl]
  have hα_int : IsIntegral ℤ (alpha45 r) := by
    have hr_int : IsIntegral ℤ (r : F45) := by
      simpa using (isIntegral_algebraMap (R := ℤ) (A := F45) (x := r))
    unfold alpha45
    exact ((hr_int.pow 2).sub (hr_int.mul hs_int)).add hp_int
  have hω_int : IsIntegral ℤ (sqrtAlpha45 r) := by
    have hsq_int : IsIntegral ℤ (sqrtAlpha45 r ^ 2) := by
      rw [hω_sq]
      exact hα_int.map (algebraMap F45 (N45 r)).toIntAlgHom
    exact IsIntegral.of_pow (by norm_num : 0 < 2) hsq_int
  let ιF := Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers F45)
  let bF_Z : Module.Basis ιF ℤ (NumberField.RingOfIntegers F45) :=
    NumberField.RingOfIntegers.basis F45
  let bF_Q : Module.Basis ιF ℚ F45 := NumberField.integralBasis F45
  have hcardιF : Fintype.card ιF = 10 := by
    rw [← Module.finrank_eq_card_basis bF_Q, hdegF]
  let bN_Q : ιF ⊕ ιF → N45 r :=
    Sum.elim (fun i => algebraMap F45 (N45 r) (bF_Q i))
      (fun i => algebraMap F45 (N45 r) (bF_Q i) * sqrtAlpha45 r)
  have hbN_int : ∀ k : ιF ⊕ ιF, IsIntegral ℤ (bN_Q k) := by
    rintro (i | i)
    · have hi : IsIntegral ℤ (bF_Q i) := by
        rw [show bF_Q i = ((bF_Z i : NumberField.RingOfIntegers F45) : F45) from
          NumberField.integralBasis_apply F45 i]
        exact (bF_Z i).2
      exact hi.map (algebraMap F45 (N45 r)).toIntAlgHom
    · have hi : IsIntegral ℤ (bF_Q i) := by
        rw [show bF_Q i = ((bF_Z i : NumberField.RingOfIntegers F45) : F45) from
          NumberField.integralBasis_apply F45 i]
        exact (bF_Z i).2
      exact (hi.map (algebraMap F45 (N45 r)).toIntAlgHom).mul hω_int
  let bN_Z : ιF ⊕ ιF → NumberField.RingOfIntegers (N45 r) := fun k => ⟨bN_Q k, hbN_int k⟩
  let T_F : Matrix ιF ιF ℚ := Algebra.traceMatrix ℚ bF_Q
  let M_α : Matrix ιF ιF ℚ := Algebra.leftMulMatrix bF_Q (alpha45 r)
  have hTM_eq : Algebra.traceMatrix ℚ bN_Q =
      Matrix.fromBlocks ((2 : ℚ) • T_F) 0 0 ((2 : ℚ) • (T_F * M_α)) := by
    ext k l
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply,
      ← Algebra.trace_trace (R := ℚ) (S := F45) (T := N45 r)]
    rcases k with i | i <;> rcases l with j | j
    · simp only [bN_Q, Sum.elim_inl, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, smul_eq_mul,
        ← map_mul, htr_base]
      rw [two_mul, map_add, ← two_mul]
      dsimp only [T_F]
      rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    · simp only [bN_Q, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      rw [← mul_assoc, ← map_mul, htr_omega, map_zero]
    · simp only [bN_Q, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      have hmul : algebraMap F45 (N45 r) (bF_Q i) * sqrtAlpha45 r *
          algebraMap F45 (N45 r) (bF_Q j) =
          algebraMap F45 (N45 r) (bF_Q i * bF_Q j) * sqrtAlpha45 r := by
        rw [map_mul]; ring
      rw [hmul, htr_omega, map_zero]
    · simp only [bN_Q, Sum.elim_inr, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul]
      have hmul : algebraMap F45 (N45 r) (bF_Q i) * sqrtAlpha45 r *
          (algebraMap F45 (N45 r) (bF_Q j) * sqrtAlpha45 r) =
          algebraMap F45 (N45 r) (bF_Q i * (alpha45 r * bF_Q j)) := by
        rw [map_mul, map_mul]
        calc algebraMap F45 (N45 r) (bF_Q i) * sqrtAlpha45 r *
              (algebraMap F45 (N45 r) (bF_Q j) * sqrtAlpha45 r)
            = algebraMap F45 (N45 r) (bF_Q i) *
                (sqrtAlpha45 r ^ 2 * algebraMap F45 (N45 r) (bF_Q j)) := by ring
          _ = algebraMap F45 (N45 r) (bF_Q i) *
                (algebraMap F45 (N45 r) (alpha45 r) * algebraMap F45 (N45 r) (bF_Q j)) := by
              rw [hω_sq]
      rw [hmul, htr_base, two_mul, map_add, ← two_mul]
      have hexp : alpha45 r * bF_Q j = ∑ m : ιF, M_α m j • bF_Q m := by
        have h := (bF_Q.sum_repr (alpha45 r * bF_Q j)).symm
        refine h.trans (Finset.sum_congr rfl fun m _ => ?_)
        dsimp only [M_α]
        rw [Algebra.leftMulMatrix_eq_repr_mul]
      rw [hexp, Finset.mul_sum, map_sum, Matrix.mul_apply]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_smul_comm, map_smul, smul_eq_mul]
      dsimp only [T_F]
      rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, mul_comm]
  have hdiscr_bN : Algebra.discr ℚ bN_Q =
      ((2 ^ 20 * 5 ^ 4 * (29 ^ 6 * 1009 ^ 3) ^ 2 : ℤ) : ℚ) := by
    rw [Algebra.discr_def, hTM_eq, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul,
      Matrix.det_smul, Matrix.det_mul, hcardιF]
    have hTF_det : T_F.det = (NumberField.discr F45 : ℚ) := by
      dsimp only [T_F]
      rw [← Algebra.discr_def ℚ bF_Q, NumberField.coe_discr F45]
    have hMα_det : M_α.det = 625 := by
      dsimp only [M_α]
      rw [← Algebra.norm_eq_matrix_det bF_Q, hα_norm]
    have hdiscrF_sq : (NumberField.discr F45 : ℚ) ^ 2 = ((29 ^ 6 * 1009 ^ 3 : ℤ) : ℚ) ^ 2 := by
      have h1 : (NumberField.discr F45) ^ 2 = (29 ^ 6 * 1009 ^ 3 : ℤ) ^ 2 := by
        rw [← sq_abs (NumberField.discr F45), hdiscrF]
      exact_mod_cast h1
    rw [hTF_det, hMα_det]
    calc (2 : ℚ) ^ 10 * (NumberField.discr F45 : ℚ) *
          ((2 : ℚ) ^ 10 * ((NumberField.discr F45 : ℚ) * 625))
        = (2 : ℚ) ^ 20 * 5 ^ 4 * (NumberField.discr F45 : ℚ) ^ 2 := by ring
      _ = (2 : ℚ) ^ 20 * 5 ^ 4 * ((29 ^ 6 * 1009 ^ 3 : ℤ) : ℚ) ^ 2 := by rw [hdiscrF_sq]
      _ = ((2 ^ 20 * 5 ^ 4 * (29 ^ 6 * 1009 ^ 3) ^ 2 : ℤ) : ℚ) := by norm_num
  let α_O : NumberField.RingOfIntegers F45 := ⟨alpha45 r, hα_int⟩
  let M₀ : Matrix ιF ιF ℤ := Algebra.leftMulMatrix bF_Z α_O
  have hM₀_map : (Int.castRingHom ℚ).mapMatrix M₀ = M_α := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]
    have hsumZ : α_O * bF_Z j = ∑ m : ιF, M₀ m j • bF_Z m := by
      have h := (bF_Z.sum_repr (α_O * bF_Z j)).symm
      refine h.trans (Finset.sum_congr rfl fun m _ => ?_)
      dsimp only [M₀]
      rw [Algebra.leftMulMatrix_eq_repr_mul]
    have hsumQ : alpha45 r * bF_Q j = ∑ m : ιF, (M₀ m j : ℚ) • bF_Q m := by
      have h := congrArg (algebraMap (NumberField.RingOfIntegers F45) F45) hsumZ
      rw [map_mul, map_sum] at h
      have hlhs : algebraMap (NumberField.RingOfIntegers F45) F45 α_O *
          algebraMap (NumberField.RingOfIntegers F45) F45 (bF_Z j) = alpha45 r * bF_Q j := by
        rw [NumberField.integralBasis_apply F45 j]; rfl
      rw [hlhs] at h
      refine h.trans (Finset.sum_congr rfl fun m _ => ?_)
      rw [map_zsmul, NumberField.integralBasis_apply F45 m, zsmul_eq_mul,
        Algebra.smul_def, map_intCast]
    rw [show M_α i j = bF_Q.repr (alpha45 r * bF_Q j) i from
      Algebra.leftMulMatrix_eq_repr_mul bF_Q (alpha45 r) i j, hsumQ, map_sum]
    simp only [map_smul, bF_Q.repr_self, Finsupp.coe_finsetSum, Finsupp.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hM₀_det : M₀.det = 625 := by
    have hq : (M₀.det : ℚ) = (625 : ℚ) := by
      calc (M₀.det : ℚ) = ((Int.castRingHom ℚ) M₀.det) := rfl
        _ = ((Int.castRingHom ℚ).mapMatrix M₀).det := RingHom.map_det (Int.castRingHom ℚ) M₀
        _ = M_α.det := by rw [hM₀_map]
        _ = Algebra.norm ℚ (alpha45 r) := (Algebra.norm_eq_matrix_det bF_Q _).symm
        _ = 625 := hα_norm
    exact_mod_cast hq
  let y_O : NumberField.RingOfIntegers F45 :=
    ∑ i : ιF, (M₀.adjugate.mulVec ⇑(bF_Z.repr 1) i) • bF_Z i
  have hy_repr : ⇑(bF_Z.repr y_O) = M₀.adjugate.mulVec ⇑(bF_Z.repr 1) := by
    ext j
    simp only [y_O, map_sum, map_smul, bF_Z.repr_self, Finsupp.coe_finsetSum,
      Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hy_eq : alpha45 r * (y_O : F45) = 625 := by
    have hmulO : α_O * y_O = (625 : ℤ) • (1 : NumberField.RingOfIntegers F45) := by
      apply bF_Z.repr.injective
      apply Finsupp.ext
      intro j
      have hvec : ⇑(bF_Z.repr (α_O * y_O)) =
          ⇑(bF_Z.repr ((625 : ℤ) • (1 : NumberField.RingOfIntegers F45))) := by
        calc ⇑(bF_Z.repr (α_O * y_O))
            = M₀.mulVec ⇑(bF_Z.repr y_O) := (Algebra.leftMulMatrix_mulVec_repr bF_Z α_O y_O).symm
          _ = M₀.mulVec (M₀.adjugate.mulVec ⇑(bF_Z.repr 1)) := by rw [hy_repr]
          _ = (M₀ * M₀.adjugate).mulVec ⇑(bF_Z.repr 1) := Matrix.mulVec_mulVec _ _ _
          _ = (M₀.det • (1 : Matrix ιF ιF ℤ)).mulVec ⇑(bF_Z.repr 1) := by rw [Matrix.mul_adjugate]
          _ = M₀.det • ((1 : Matrix ιF ιF ℤ).mulVec ⇑(bF_Z.repr 1)) := Matrix.smul_mulVec _ _ _
          _ = (625 : ℤ) • ⇑(bF_Z.repr 1) := by rw [hM₀_det, Matrix.one_mulVec]
          _ = ⇑(bF_Z.repr ((625 : ℤ) • (1 : NumberField.RingOfIntegers F45))) := by
              rw [map_smul]; rfl
      exact congrFun hvec j
    have h := congrArg (algebraMap (NumberField.RingOfIntegers F45) F45) hmulO
    rw [map_mul, map_zsmul, map_one, zsmul_eq_mul, mul_one] at h
    change alpha45 r * (y_O : F45) = ((625 : ℤ) : F45) at h
    simpa using h
  have h1250_mem : ∀ z : NumberField.RingOfIntegers (N45 r),
      ∃ q : ιF ⊕ ιF → ℤ, (1250 : ℤ) • z = ∑ k : ιF ⊕ ιF, q k • bN_Z k := by
    intro z
    rcases hcoord (z : N45 r) with ⟨u, v, hz_eq⟩
    have hιz_int : IsIntegral ℤ (ι (z : N45 r)) :=
      z.2.map ι.toRingHom.toIntAlgHom
    have hιz_eq : ι (z : N45 r) =
        algebraMap F45 (N45 r) u - algebraMap F45 (N45 r) v * sqrtAlpha45 r := by
      rw [hz_eq, map_add, map_mul, ι.commutes, ι.commutes, hι_root]; ring
    have h2u_int : IsIntegral ℤ (2 * u) := by
      rw [← isIntegral_algebraMap_iff (A := F45) (B := N45 r)
        (algebraMap F45 (N45 r)).injective]
      have hsum : algebraMap F45 (N45 r) (2 * u) = (z : N45 r) + ι (z : N45 r) := by
        rw [hιz_eq, hz_eq, map_mul, map_ofNat]; ring
      rw [hsum]
      exact z.2.add hιz_int
    have h1250u_int : IsIntegral ℤ (1250 * u) := by
      have h625 : IsIntegral ℤ (625 : F45) := by
        simpa using (isIntegral_algebraMap (R := ℤ) (A := F45) (x := (625 : ℤ)))
      have heq : (1250 : F45) * u = (625 : F45) * (2 * u) := by ring
      rw [heq]
      exact h625.mul h2u_int
    have h4v2α_int : IsIntegral ℤ (4 * v ^ 2 * alpha45 r) := by
      rw [← isIntegral_algebraMap_iff (A := F45) (B := N45 r)
        (algebraMap F45 (N45 r)).injective]
      have hdiff : algebraMap F45 (N45 r) (4 * v ^ 2 * alpha45 r) =
          ((z : N45 r) - ι (z : N45 r)) ^ 2 := by
        rw [hιz_eq, hz_eq, map_mul, map_mul, map_ofNat, map_pow]
        calc (4 : N45 r) * algebraMap F45 (N45 r) v ^ 2 * algebraMap F45 (N45 r) (alpha45 r)
            = (4 : N45 r) * algebraMap F45 (N45 r) v ^ 2 * sqrtAlpha45 r ^ 2 := by rw [hω_sq]
          _ = (algebraMap F45 (N45 r) u + algebraMap F45 (N45 r) v * sqrtAlpha45 r -
                (algebraMap F45 (N45 r) u - algebraMap F45 (N45 r) v * sqrtAlpha45 r)) ^ 2 := by
              ring
      rw [hdiff]
      exact (z.2.sub hιz_int).pow 2
    have h2αv_int : IsIntegral ℤ (2 * alpha45 r * v) := by
      refine IsIntegral.of_pow (by norm_num : 0 < 2) ?_
      have heq : (2 * alpha45 r * v) ^ 2 = alpha45 r * (4 * v ^ 2 * alpha45 r) := by ring
      rw [heq]
      exact hα_int.mul h4v2α_int
    have h1250v_int : IsIntegral ℤ (1250 * v) := by
      have heq : (1250 : F45) * v = (2 * alpha45 r * v) * (y_O : F45) := by
        calc (1250 : F45) * v = 2 * 625 * v := by ring
          _ = 2 * (alpha45 r * (y_O : F45)) * v := by rw [hy_eq]
          _ = (2 * alpha45 r * v) * (y_O : F45) := by ring
      rw [heq]
      exact h2αv_int.mul y_O.2
    let u_O : NumberField.RingOfIntegers F45 := ⟨1250 * u, h1250u_int⟩
    let v_O : NumberField.RingOfIntegers F45 := ⟨1250 * v, h1250v_int⟩
    let q : ιF ⊕ ιF → ℤ := Sum.elim (fun i => bF_Z.repr u_O i) (fun i => bF_Z.repr v_O i)
    refine ⟨q, ?_⟩
    apply Subtype.ext
    change algebraMap (NumberField.RingOfIntegers (N45 r)) (N45 r) ((1250 : ℤ) • z) =
      algebraMap (NumberField.RingOfIntegers (N45 r)) (N45 r) (∑ k : ιF ⊕ ιF, q k • bN_Z k)
    rw [map_zsmul, map_sum, Fintype.sum_sum_type]
    have hsum_u : ∑ i : ιF, (bF_Z.repr u_O i : F45) * bF_Q i = 1250 * u := by
      have h := congrArg (algebraMap (NumberField.RingOfIntegers F45) F45) (bF_Z.sum_repr u_O)
      rw [map_sum] at h
      refine (Finset.sum_congr rfl fun i _ => ?_).trans h
      rw [map_zsmul, NumberField.integralBasis_apply F45 i, zsmul_eq_mul]
    have hsum_v : ∑ i : ιF, (bF_Z.repr v_O i : F45) * bF_Q i = 1250 * v := by
      have h := congrArg (algebraMap (NumberField.RingOfIntegers F45) F45) (bF_Z.sum_repr v_O)
      rw [map_sum] at h
      refine (Finset.sum_congr rfl fun i _ => ?_).trans h
      rw [map_zsmul, NumberField.integralBasis_apply F45 i, zsmul_eq_mul]
    have hL : ∑ i : ιF, algebraMap (NumberField.RingOfIntegers (N45 r)) (N45 r)
          (q (Sum.inl i) • bN_Z (Sum.inl i)) =
        algebraMap F45 (N45 r) (1250 * u) := by
      rw [← hsum_u, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, zsmul_eq_mul, map_mul, map_intCast]
      rfl
    have hR : ∑ i : ιF, algebraMap (NumberField.RingOfIntegers (N45 r)) (N45 r)
          (q (Sum.inr i) • bN_Z (Sum.inr i)) =
        algebraMap F45 (N45 r) (1250 * v) * sqrtAlpha45 r := by
      rw [← hsum_v, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, zsmul_eq_mul, map_mul, map_intCast, mul_assoc]
      rfl
    rw [hL, hR, zsmul_eq_mul]
    change (1250 : N45 r) * (z : N45 r) = _
    rw [hz_eq, map_mul, map_mul, map_ofNat]
    ring
  let ιN := Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers (N45 r))
  have hcardιN : Fintype.card ιN = 20 := by
    rw [← Module.finrank_eq_card_basis (NumberField.integralBasis (N45 r)), hdegN]
  have hcard_sum : Fintype.card (ιF ⊕ ιF) = 20 := by
    rw [Fintype.card_sum, hcardιF]
  let e : ιN ≃ ιF ⊕ ιF := Fintype.equivOfCardEq (by omega)
  let bON_Z : Module.Basis (ιF ⊕ ιF) ℤ (NumberField.RingOfIntegers (N45 r)) :=
    (NumberField.RingOfIntegers.basis (N45 r)).reindex e
  let bON_Q : Module.Basis (ιF ⊕ ιF) ℚ (N45 r) :=
    (NumberField.integralBasis (N45 r)).reindex e
  have hbON_coe : ∀ k : ιF ⊕ ιF,
      algebraMap (NumberField.RingOfIntegers (N45 r)) (N45 r) (bON_Z k) = bON_Q k := by
    intro k
    simp only [bON_Z, bON_Q, Module.Basis.reindex_apply]
    exact (NumberField.integralBasis_apply (N45 r) (e.symm k)).symm
  have hdiscr_bON : Algebra.discr ℚ bON_Q = (NumberField.discr (N45 r) : ℚ) := by
    simp only [bON_Q]
    rw [Module.Basis.coe_reindex, Algebra.discr_reindex, NumberField.coe_discr (N45 r)]
  let P : Matrix (ιF ⊕ ιF) (ιF ⊕ ιF) ℤ := fun k j => bON_Z.repr (bN_Z k) j
  let Q : Matrix (ιF ⊕ ιF) (ιF ⊕ ιF) ℤ := fun k j => Classical.choose (h1250_mem (bON_Z k)) j
  have hP_sum : ∀ k : ιF ⊕ ιF, bN_Z k = ∑ j : ιF ⊕ ιF, P k j • bON_Z j :=
    fun k => (bON_Z.sum_repr (bN_Z k)).symm
  have hQ_sum : ∀ k : ιF ⊕ ιF, (1250 : ℤ) • bON_Z k = ∑ j : ιF ⊕ ιF, Q k j • bN_Z j :=
    fun k => Classical.choose_spec (h1250_mem (bON_Z k))
  have hQP : Q * P = (1250 : ℤ) • (1 : Matrix (ιF ⊕ ιF) (ιF ⊕ ιF) ℤ) := by
    ext k m
    have h1 : (1250 : ℤ) • bON_Z k = ∑ m' : ιF ⊕ ιF,
      (∑ j : ιF ⊕ ιF, Q k j * P j m') • bON_Z m' := by
      calc (1250 : ℤ) • bON_Z k
          = ∑ j : ιF ⊕ ιF, Q k j • bN_Z j := hQ_sum k
        _ = ∑ j : ιF ⊕ ιF, Q k j • (∑ m' : ιF ⊕ ιF, P j m' • bON_Z m') := by
            refine Finset.sum_congr rfl fun j _ => ?_; rw [hP_sum j]
        _ = ∑ j : ιF ⊕ ιF, ∑ m' : ιF ⊕ ιF, (Q k j * P j m') • bON_Z m' := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun m' _ => ?_
            rw [smul_smul]
        _ = ∑ m' : ιF ⊕ ιF, ∑ j : ιF ⊕ ιF, (Q k j * P j m') • bON_Z m' := Finset.sum_comm
        _ = ∑ m' : ιF ⊕ ιF, (∑ j : ιF ⊕ ιF, Q k j * P j m') • bON_Z m' := by
            refine Finset.sum_congr rfl fun m' _ => ?_; rw [Finset.sum_smul]
    have h2 := congrArg (fun z => bON_Z.repr z m) h1
    simp only [map_smul, map_sum, bON_Z.repr_self, Finsupp.coe_finsetSum, Finsupp.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h2
    rw [Matrix.mul_apply, ← h2]
    simp [Matrix.one_apply]
  have hQP_det : Q.det * P.det = (1250 : ℤ) ^ 20 := by
    rw [← Matrix.det_mul, hQP, Matrix.det_smul, Matrix.det_one, hcard_sum, mul_one]
  let P_Q : Matrix (ιF ⊕ ιF) (ιF ⊕ ιF) ℚ := (Int.castRingHom ℚ).mapMatrix P
  have hbN_mulVec : bN_Q = (P_Q.map (algebraMap ℚ (N45 r))).mulVec bON_Q := by
    ext k
    have h := congrArg (algebraMap (NumberField.RingOfIntegers (N45 r)) (N45 r)) (hP_sum k)
    rw [map_sum] at h
    refine h.trans ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, P_Q, RingHom.mapMatrix_apply,
      Int.coe_castRingHom]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, zsmul_eq_mul, hbON_coe j, map_intCast]
  have hdiscr_eq : P.det ^ 2 * NumberField.discr (N45 r) =
      2 ^ 20 * 5 ^ 4 * (29 ^ 6 * 1009 ^ 3) ^ 2 := by
    have hq : ((P.det ^ 2 * NumberField.discr (N45 r) : ℤ) : ℚ) =
        ((2 ^ 20 * 5 ^ 4 * (29 ^ 6 * 1009 ^ 3) ^ 2 : ℤ) : ℚ) := by
      have hPQ_det : P_Q.det = (P.det : ℚ) := (RingHom.map_det (Int.castRingHom ℚ) P).symm
      have h1 := Algebra.discr_of_matrix_mulVec bON_Q P_Q
      rw [← hbN_mulVec, hdiscr_bN, hdiscr_bON, hPQ_det] at h1
      push_cast at h1 ⊢
      linarith only [h1]
    exact_mod_cast hq
  have hP_ne : P.det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hQP_det
    norm_num at hQP_det
  have hP_sq_ge1 : (1 : ℤ) ≤ P.det ^ 2 := by
    have hpos : (0 : ℤ) < P.det ^ 2 := sq_pos_of_ne_zero hP_ne
    omega
  have hdiscrN_hi : |NumberField.discr (N45 r)| ≤
      2 ^ 20 * 5 ^ 4 * (29 ^ 6 * 1009 ^ 3) ^ 2 := by
    have habs : P.det ^ 2 * |NumberField.discr (N45 r)| =
        2 ^ 20 * 5 ^ 4 * (29 ^ 6 * 1009 ^ 3) ^ 2 := by
      have h := congrArg abs hdiscr_eq
      have hrhs_nn : (0 : ℤ) ≤ 2 ^ 20 * 5 ^ 4 * (29 ^ 6 * 1009 ^ 3) ^ 2 := by positivity
      rw [abs_mul, abs_of_nonneg (sq_nonneg P.det), abs_of_nonneg hrhs_nn] at h
      exact h
    calc |NumberField.discr (N45 r)| = 1 * |NumberField.discr (N45 r)| := (one_mul _).symm
      _ ≤ P.det ^ 2 * |NumberField.discr (N45 r)| :=
          mul_le_mul_of_nonneg_right hP_sq_ge1 (abs_nonneg _)
      _ = 2 ^ 20 * 5 ^ 4 * (29 ^ 6 * 1009 ^ 3) ^ 2 := habs
  have hdiscrN_lo : (29 ^ 6 * 1009 ^ 3) ^ 2 ≤ |NumberField.discr (N45 r)| := by
    have hcop_29 : IsCoprime (1250 : ℤ) 29 := ⟨10, -431, by norm_num⟩
    have hcop_1009 : IsCoprime (1250 : ℤ) 1009 := ⟨-314, 389, by norm_num⟩
    have hcop_base : IsCoprime (1250 : ℤ) (29 ^ 6 * 1009 ^ 3) :=
      (hcop_29.pow_right (n := 6)).mul_right (hcop_1009.pow_right (n := 3))
    have hcop_pow : IsCoprime ((1250 : ℤ) ^ 40) ((29 ^ 6 * 1009 ^ 3) ^ 2) :=
      (hcop_base.pow_left (m := 40)).pow_right (n := 2)
    have h40 : P.det ^ 2 * Q.det ^ 2 = (1250 : ℤ) ^ 40 := by
      calc P.det ^ 2 * Q.det ^ 2 = (Q.det * P.det) ^ 2 := by ring
        _ = ((1250 : ℤ) ^ 20) ^ 2 := by rw [hQP_det]
        _ = (1250 : ℤ) ^ 40 := by ring
    rw [← h40] at hcop_pow
    have hcop_P2 : IsCoprime ((29 ^ 6 * 1009 ^ 3) ^ 2 : ℤ) (P.det ^ 2) :=
      hcop_pow.of_mul_left_left.symm
    have hdvd_prod : ((29 ^ 6 * 1009 ^ 3) ^ 2 : ℤ) ∣ P.det ^ 2 * NumberField.discr (N45 r) :=
      ⟨2 ^ 20 * 5 ^ 4, by rw [hdiscr_eq]; ring⟩
    have hdvd : ((29 ^ 6 * 1009 ^ 3) ^ 2 : ℤ) ∣ NumberField.discr (N45 r) :=
      hcop_P2.dvd_of_dvd_mul_left hdvd_prod
    have hdvd_abs : ((29 ^ 6 * 1009 ^ 3) ^ 2 : ℤ) ∣ |NumberField.discr (N45 r)| := by
      rcases le_or_gt 0 (NumberField.discr (N45 r)) with hnn | hneg
      · rwa [abs_of_nonneg hnn]
      · rw [abs_of_neg hneg]; exact hdvd.neg_right
    exact Int.le_of_dvd (abs_pos.mpr (NumberField.discr_ne_zero (N45 r))) hdvd_abs
  exact ⟨ι, vPlus, hι_root, hdegN, hr1N, hr2N, hwN, hdiscrN_lo, hdiscrN_hi,
    hι_inv, hι_norm, hv_bij, hv_mult, hv_Fbij⟩

end SingmastersConjecture
