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
public import SingmastersConjecture.FourFive.Baker.Common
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
  have : IsScalarTower ℚ F45 (N45 r) := IsScalarTower.of_algebraMap_eq fun q => by
    change algebraMap ℚ (N45 r) q = algebraMap F45 (N45 r) (algebraMap ℚ F45 q); simp [eq_ratCast]
  have hdegQ : (quadPoly45 r).natDegree = 2 := by
    simp only [quadPoly45]; exact Polynomial.natDegree_X_pow_sub_C
  let pb := AdjoinRoot.powerBasis (fun h0 => by
    rw [h0, Polynomial.natDegree_zero] at hdegQ; omega : quadPoly45 r ≠ 0)
  have : Module.Finite F45 (N45 r) := pb.finite
  have hdim : pb.dim = 2 := by rw [AdjoinRoot.powerBasis_dim, hdegQ]
  have hdegN : Module.finrank ℚ (N45 r) = 20 := by
    rw [← Module.finrank_mul_finrank ℚ F45 (N45 r), hdegF, pb.finrank, hdim]
  let b₂ : Module.Basis (Fin 2) F45 (N45 r) := pb.basis.reindex (finCongr hdim)
  have hb₂0 : b₂ 0 = 1 := by simp [b₂]
  have hb₂1 : b₂ 1 = sqrtAlpha45 r := by simp [b₂, pb, AdjoinRoot.powerBasis_gen]; rfl
  have hω_sq : sqrtAlpha45 r ^ 2 = algebraMap F45 (N45 r) (alpha45 r) := sub_eq_zero.mp <| by
    have h0 := AdjoinRoot.eval₂_root (quadPoly45 r)
    rwa [show quadPoly45 r = Polynomial.X ^ 2 - Polynomial.C (alpha45 r) from rfl,
      Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h0
  have hev_neg : Polynomial.eval₂ (Algebra.ofId F45 (N45 r) : F45 →+* N45 r)
      (-sqrtAlpha45 r) (quadPoly45 r) = 0 := by
    simp only [quadPoly45, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, neg_sq]
    change sqrtAlpha45 r ^ 2 - algebraMap F45 (N45 r) (alpha45 r) = 0; rw [hω_sq, sub_self]
  let ι₀ := AdjoinRoot.liftAlgHom (quadPoly45 r) (Algebra.ofId F45 (N45 r)) (-sqrtAlpha45 r) hev_neg
  have hι₀_root : ι₀ (sqrtAlpha45 r) = -sqrtAlpha45 r :=
    AdjoinRoot.liftAlgHom_root (quadPoly45 r) (Algebra.ofId F45 (N45 r)) (-sqrtAlpha45 r) hev_neg
  have hι₀_comp : ι₀.comp ι₀ = AlgHom.id F45 (N45 r) := AdjoinRoot.algHom_ext <| by
    change ι₀ (ι₀ (sqrtAlpha45 r)) = sqrtAlpha45 r; rw [hι₀_root, map_neg, hι₀_root, neg_neg]
  let ι : N45 r ≃ₐ[F45] N45 r := AlgEquiv.ofAlgHom ι₀ ι₀ hι₀_comp hι₀_comp
  have hι_root : ι (sqrtAlpha45 r) = -sqrtAlpha45 r := hι₀_root
  have hι_inv (x : N45 r) : ι (ι x) = x := AlgHom.congr_fun hι₀_comp x
  have hcoord_repr (x : N45 r) : x = algebraMap F45 (N45 r) (b₂.repr x 0) +
      algebraMap F45 (N45 r) (b₂.repr x 1) * sqrtAlpha45 r := by
    have hs := (b₂.sum_repr x).symm
    rwa [Fin.sum_univ_two, hb₂0, hb₂1, Algebra.smul_def, Algebra.smul_def, mul_one] at hs
  have hleftMul_entries (x : N45 r) :
      Algebra.leftMulMatrix b₂ x 0 0 = b₂.repr x 0 ∧ Algebra.leftMulMatrix b₂ x 1 0 = b₂.repr x 1 ∧
      Algebra.leftMulMatrix b₂ x 0 1 = alpha45 r * b₂.repr x 1 ∧
      Algebra.leftMulMatrix b₂ x 1 1 = b₂.repr x 0 := by
    have hx0 : x * b₂ 0 = x := by rw [hb₂0, mul_one]
    have hx1 : x * b₂ 1 = (alpha45 r * b₂.repr x 1) • b₂ 0 + b₂.repr x 0 • b₂ 1 := by
      rw [hb₂0, hb₂1, Algebra.smul_def, Algebra.smul_def, mul_one, map_mul]
      conv_lhs => rw [hcoord_repr x]
      linear_combination (algebraMap F45 (N45 r) (b₂.repr x 1)) * hω_sq
    refine ⟨by rw [Algebra.leftMulMatrix_eq_repr_mul, hx0],
      by rw [Algebra.leftMulMatrix_eq_repr_mul, hx0], ?_, ?_⟩ <;>
      simp [Algebra.leftMulMatrix_eq_repr_mul, hx1]
  have hι_norm (x : N45 r) : algebraMap F45 (N45 r) (Algebra.norm F45 x) = x * ι x := by
    rcases hleftMul_entries x with ⟨h00, h10, h01, h11⟩
    have hnorm : Algebra.norm F45 x = b₂.repr x 0 ^ 2 - alpha45 r * b₂.repr x 1 ^ 2 := by
      rw [Algebra.norm_eq_matrix_det b₂ x, Matrix.det_fin_two, h00, h10, h01, h11]; ring
    have hιx : ι x = algebraMap F45 (N45 r) (b₂.repr x 0) -
        algebraMap F45 (N45 r) (b₂.repr x 1) * sqrtAlpha45 r := by
      conv_lhs => rw [hcoord_repr x]
      rw [map_add, map_mul, ι.commutes, ι.commutes, hι_root]; ring
    rw [hnorm, map_sub, map_pow, map_mul, map_pow, ← hω_sq]
    (conv_rhs => arg 2; rw [hιx]); (conv_rhs => arg 1; rw [hcoord_repr x]); ring
  have htr_all (x : N45 r) : Algebra.trace F45 (N45 r) x = 2 * b₂.repr x 0 := by
    rcases hleftMul_entries x with ⟨h00, _, _, h11⟩
    rw [Algebra.trace_eq_matrix_trace b₂ x, Matrix.trace_fin_two, h00, h11, two_mul]
  have htr_base (u : F45) : Algebra.trace F45 (N45 r) (algebraMap F45 (N45 r) u) = 2 * u := by
    rw [htr_all, show algebraMap F45 (N45 r) u = u • b₂ 0 by rw [hb₂0, Algebra.smul_def, mul_one],
      map_smul, b₂.repr_self]; simp
  have htr_omega (u : F45) :
      Algebra.trace F45 (N45 r) (algebraMap F45 (N45 r) u * sqrtAlpha45 r) = 0 := by
    rw [htr_all, show algebraMap F45 (N45 r) u * sqrtAlpha45 r = u • b₂ 1 by
      rw [hb₂1, Algebra.smul_def], map_smul, b₂.repr_self]; simp
  let wR (τR : F45 →+* ℝ) (b : Bool) : ℝ :=
    if b then Real.sqrt (τR (alpha45 r)) else -Real.sqrt (τR (alpha45 r))
  have hwR_sq (τR : F45 →+* ℝ) (b : Bool) : (wR τR b) ^ 2 = τR (alpha45 r) := by
    dsimp [wR]; split_ifs <;> simp [Real.sq_sqrt (hα_pos τR).le]
  let liftR (τR : F45 →+* ℝ) (b : Bool) : N45 r →+* ℝ := AdjoinRoot.lift τR (wR τR b) (by
    simp only [quadPoly45, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
      hwR_sq, sub_self])
  have hisReal_ofReal (σR : N45 r →+* ℝ) :
      NumberField.ComplexEmbedding.IsReal (Complex.ofRealHom.comp σR) :=
    NumberField.ComplexEmbedding.isReal_iff.mpr <| RingHom.ext fun x => by
      rw [NumberField.ComplexEmbedding.conjugate_coe_eq]; simp [Complex.conj_ofReal]
  have hisReal_restrict (σ : N45 r →+* ℂ) (hσ : NumberField.ComplexEmbedding.IsReal σ) :
      NumberField.ComplexEmbedding.IsReal (σ.comp (algebraMap F45 (N45 r))) :=
    NumberField.ComplexEmbedding.isReal_iff.mpr <| RingHom.ext fun x => by
      have h := RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.mp hσ)
        (algebraMap F45 (N45 r) x)
      rwa [NumberField.ComplexEmbedding.conjugate_coe_eq] at h ⊢
  let eReal : {τ : F45 →+* ℂ // NumberField.ComplexEmbedding.IsReal τ} × Bool ≃
      {σ : N45 r →+* ℂ // NumberField.ComplexEmbedding.IsReal σ} :=
    { toFun := fun p => ⟨Complex.ofRealHom.comp (liftR p.1.2.embedding p.2), hisReal_ofReal _⟩
      invFun := fun q => (⟨q.1.comp (algebraMap F45 (N45 r)), hisReal_restrict q.1 q.2⟩,
        decide (0 < q.2.embedding (sqrtAlpha45 r)))
      left_inv := fun ⟨⟨τ, hτ⟩, b⟩ => Prod.ext (Subtype.ext <| RingHom.ext fun x => by
        simp only [RingHom.comp_apply, Complex.ofRealHom_eq_coe, liftR, AdjoinRoot.algebraMap_eq,
          AdjoinRoot.lift_of]; exact hτ.coe_embedding_apply x) (by
        have hσ : (hisReal_ofReal (liftR hτ.embedding b)).embedding (sqrtAlpha45 r) =
            wR hτ.embedding b := Complex.ofReal_injective <| by
          rw [(hisReal_ofReal _).coe_embedding_apply]; simp [liftR, sqrtAlpha45]
        have hsqp := Real.sqrt_pos.mpr (hα_pos hτ.embedding)
        cases b <;> simp [wR, hσ, hsqp, hsqp.le])
      right_inv := fun ⟨σ, hσ⟩ => Subtype.ext <| by
        dsimp only; let hτ := hisReal_restrict σ hσ
        let b : Bool := decide (0 < hσ.embedding (sqrtAlpha45 r))
        refine AdjoinRoot.ringHom_ext (RingHom.ext fun x => by
          simp only [RingHom.comp_apply, Complex.ofRealHom_eq_coe, liftR, AdjoinRoot.lift_of]
          rw [hτ.coe_embedding_apply, RingHom.comp_apply, AdjoinRoot.algebraMap_eq]) ?_
        simp only [RingHom.comp_apply, Complex.ofRealHom_eq_coe, liftR, sqrtAlpha45,
          AdjoinRoot.lift_root]
        change ((wR hτ.embedding b : ℝ) : ℂ) = σ (sqrtAlpha45 r)
        rw [← hσ.coe_embedding_apply]; congr 1
        have hτ_eq : hτ.embedding = hσ.embedding.comp (algebraMap F45 (N45 r)) :=
          RingHom.ext fun x => Complex.ofReal_injective <| by
            rw [hτ.coe_embedding_apply, RingHom.comp_apply, RingHom.comp_apply,
              hσ.coe_embedding_apply]
        have hsq : (hσ.embedding (sqrtAlpha45 r)) ^ 2 =
            (Real.sqrt (hτ.embedding (alpha45 r))) ^ 2 := by
          rw [Real.sq_sqrt (hα_pos hτ.embedding).le, ← map_pow, hω_sq, hτ_eq, RingHom.comp_apply]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;> dsimp only [wR]
        · rw [show b = true from decide_eq_true (h ▸ Real.sqrt_pos.mpr (hα_pos _)), if_pos rfl, h]
        · rw [show b = false from decide_eq_false (h ▸ not_lt.mpr (neg_nonpos.mpr
            (Real.sqrt_nonneg _))), if_neg Bool.false_ne_true, h] }
  have hr1N : NumberField.InfinitePlace.nrRealPlaces (N45 r) = 4 := by
    rw [← NumberField.InfinitePlace.card_real_embeddings (N45 r), ← Fintype.card_congr eReal,
      Fintype.card_prod, Fintype.card_bool, NumberField.InfinitePlace.card_real_embeddings F45,
      hr1F]
  have hr2N : NumberField.InfinitePlace.nrComplexPlaces (N45 r) = 8 := by
    have := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (N45 r)
    rw [hr1N, hdegN] at this; omega
  rcases Fintype.card_pos_iff.mp
      (by rw [NumberField.InfinitePlace.card_real_embeddings, hr1N]; norm_num :
        0 < Fintype.card {σ : N45 r →+* ℂ // NumberField.ComplexEmbedding.IsReal σ})
    with ⟨⟨σ₀, hσ₀⟩⟩
  have hwN := torsionOrder_eq_two_of_realHom hσ₀.embedding
  have hα_ne : alpha45 r ≠ 0 := fun h0 => by
    rcases Fintype.card_pos_iff.mp
        (by rw [NumberField.InfinitePlace.card_real_embeddings, hr1F]; norm_num :
          0 < Fintype.card {τ : F45 →+* ℂ // NumberField.ComplexEmbedding.IsReal τ})
      with ⟨⟨τ₀, hτ₀⟩⟩
    have := hα_pos hτ₀.embedding; rw [h0, map_zero] at this; exact lt_irrefl 0 this
  have hcardF_pl : Fintype.card (NumberField.InfinitePlace F45) = 6 := by
    rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, hr1F, hr2F]
  have hcardN_pl : Fintype.card (NumberField.InfinitePlace (N45 r)) = 12 := by
    rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, hr1N, hr2N]
  let eF : Fin 6 ≃ NumberField.InfinitePlace F45 := (Fintype.equivFinOfCardEq hcardF_pl).symm
  have hlift_exists (v : NumberField.InfinitePlace F45) :
      ∃ σ : N45 r →+* ℂ, σ.comp (algebraMap F45 (N45 r)) = v.embedding ∧
        (NumberField.ComplexEmbedding.IsReal σ ↔ v.IsReal) := by
    by_cases hv : v.IsReal
    · have hτ := NumberField.InfinitePlace.isReal_iff.mp hv
      refine ⟨Complex.ofRealHom.comp (liftR hτ.embedding true), RingHom.ext fun x => by
        simp only [RingHom.comp_apply, Complex.ofRealHom_eq_coe, liftR, AdjoinRoot.algebraMap_eq,
          AdjoinRoot.lift_of]; exact hτ.coe_embedding_apply x,
        ⟨fun _ => hv, fun _ => hisReal_ofReal _⟩⟩
    · rcases IsAlgClosed.exists_pow_nat_eq (v.embedding (alpha45 r)) (by norm_num : 0 < 2)
        with ⟨wC, hwC⟩
      let σ : N45 r →+* ℂ := AdjoinRoot.lift v.embedding wC (by simp only [quadPoly45,
        Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hwC, sub_self])
      have hcomp : σ.comp (algebraMap F45 (N45 r)) = v.embedding := RingHom.ext fun x => by
        simp only [σ, RingHom.comp_apply]; rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
      exact ⟨σ, hcomp, ⟨fun hσ => absurd (NumberField.InfinitePlace.isReal_iff.mpr
        (hcomp ▸ hisReal_restrict σ hσ)) hv, fun h => absurd h hv⟩⟩
  let σLift : Fin 6 → (N45 r →+* ℂ) := fun i => Classical.choose (hlift_exists (eF i))
  have hσLift_comp : ∀ i, (σLift i).comp (algebraMap F45 (N45 r)) = (eF i).embedding :=
    fun i => (Classical.choose_spec (hlift_exists (eF i))).1
  have hσLift_real : ∀ i, NumberField.ComplexEmbedding.IsReal (σLift i) ↔ (eF i).IsReal :=
    fun i => (Classical.choose_spec (hlift_exists (eF i))).2
  let vPlus : Fin 6 → NumberField.InfinitePlace (N45 r) :=
    fun i => NumberField.InfinitePlace.mk (σLift i)
  have hv_comap_eq : ∀ i, (vPlus i).comap (algebraMap F45 (N45 r)) = eF i := fun i => by
    simp only [vPlus]
    rw [NumberField.InfinitePlace.comap_mk, hσLift_comp i, NumberField.InfinitePlace.mk_embedding]
  have hv_Fbij :
      Function.Bijective (fun i : Fin 6 => (vPlus i).comap (algebraMap F45 (N45 r))) := by
    rw [show (fun i : Fin 6 => (vPlus i).comap (algebraMap F45 (N45 r))) = eF from
      funext hv_comap_eq]; exact eF.bijective
  have hv_mult : ∀ i : Fin 6, ((vPlus i).comap (algebraMap F45 (N45 r))).mult = (vPlus i).mult :=
    fun i => by
      rw [hv_comap_eq i]
      have hiff : (vPlus i).IsReal ↔ (eF i).IsReal := by
        simp only [vPlus, NumberField.InfinitePlace.isReal_mk_iff, hσLift_real i]
      by_cases hv : (eF i).IsReal
      · rw [NumberField.InfinitePlace.mult_isReal ⟨eF i, hv⟩,
          NumberField.InfinitePlace.mult_isReal ⟨vPlus i, hiff.mpr hv⟩]
      · rw [NumberField.InfinitePlace.mult_isComplex ⟨eF i,
            NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hv⟩,
          NumberField.InfinitePlace.mult_isComplex ⟨vPlus i,
            NumberField.InfinitePlace.not_isReal_iff_isComplex.mp (fun h => hv (hiff.mp h))⟩]
  have hv_comap_ι : ∀ i, ((vPlus i).comap ι.toRingHom).comap (algebraMap F45 (N45 r)) = eF i :=
    fun i => by
      simp only [vPlus, NumberField.InfinitePlace.comap_mk, RingHom.comp_assoc,
        show ι.toRingHom.comp (algebraMap F45 (N45 r)) = algebraMap F45 (N45 r) from
          RingHom.ext fun x => ι.commutes x, hσLift_comp i, NumberField.InfinitePlace.mk_embedding]
  have hv_neq_ι : ∀ i, vPlus i ≠ (vPlus i).comap ι.toRingHom := fun i heq => by
    simp only [vPlus, NumberField.InfinitePlace.comap_mk,
      NumberField.InfinitePlace.mk_eq_iff] at heq
    have hcaseA : σLift i = (σLift i).comp ι.toRingHom → False := fun h => by
      have h1 := RingHom.congr_fun h (sqrtAlpha45 r)
      change σLift i (sqrtAlpha45 r) = σLift i (ι (sqrtAlpha45 r)) at h1
      rw [hι_root, map_neg] at h1
      have h20 : σLift i (sqrtAlpha45 r) = 0 :=
        (mul_eq_zero.mp (by linear_combination h1 : (2 : ℂ) * _ = 0)).resolve_left (by norm_num)
      have hsq : σLift i (sqrtAlpha45 r ^ 2) = 0 := by rw [map_pow, h20, zero_pow (by norm_num)]
      rw [hω_sq, ← RingHom.comp_apply, hσLift_comp i] at hsq
      exact (map_ne_zero (eF i).embedding).mpr hα_ne hsq
    rcases heq with hA | hB
    · exact hcaseA hA
    · by_cases hv : (eF i).IsReal
      · exact hcaseA (by rwa [NumberField.ComplexEmbedding.isReal_iff.mp ((hσLift_real i).mpr hv)]
          at hB)
      · refine hv (NumberField.InfinitePlace.isReal_iff.mpr <|
          NumberField.ComplexEmbedding.isReal_iff.mpr <| RingHom.ext fun x => ?_)
        have h1 := RingHom.congr_fun hB (algebraMap F45 (N45 r) x)
        rw [NumberField.ComplexEmbedding.conjugate_coe_eq, RingHom.comp_apply] at h1
        change starRingEnd ℂ (σLift i (algebraMap F45 (N45 r) x)) =
          σLift i (ι (algebraMap F45 (N45 r) x)) at h1
        rw [ι.commutes, ← RingHom.comp_apply (σLift i), hσLift_comp i] at h1
        rwa [NumberField.ComplexEmbedding.conjugate_coe_eq]
  have hv_bij : Function.Bijective (Sum.elim vPlus (fun i => (vPlus i).comap ι.toRingHom)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b hab => ?_, by rw [Fintype.card_sum, Fintype.card_fin, hcardN_pl]⟩
    have hc := congrArg (fun w => w.comap (algebraMap F45 (N45 r))) hab
    rcases a with i | i <;> rcases b with j | j <;>
      simp only [Sum.elim_inl, Sum.elim_inr, hv_comap_eq, hv_comap_ι] at hc <;>
      obtain rfl := eF.injective hc <;>
      first | rfl | exact absurd hab (hv_neq_ι _) | exact absurd hab.symm (hv_neq_ι _)
  have hα_int : IsIntegral ℤ (alpha45 r) :=
    (((isIntegral_algebraMap (R := ℤ) (A := F45) (x := r)).pow 2).sub
      ((isIntegral_algebraMap (R := ℤ) (A := F45) (x := r)).mul hs_int)).add hp_int
  have hω_int : IsIntegral ℤ (sqrtAlpha45 r) := IsIntegral.of_pow (by norm_num : 0 < 2) <| by
    rw [hω_sq]; exact hα_int.map (algebraMap F45 (N45 r)).toIntAlgHom
  let ιF := Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers F45)
  let bF_Z := NumberField.RingOfIntegers.basis F45; let bF_Q := NumberField.integralBasis F45
  have hcardιF : Fintype.card ιF = 10 := by rw [← Module.finrank_eq_card_basis bF_Q, hdegF]
  let bN_Q : ιF ⊕ ιF → N45 r := Sum.elim (fun i => algebraMap F45 (N45 r) (bF_Q i))
    (fun i => algebraMap F45 (N45 r) (bF_Q i) * sqrtAlpha45 r)
  have hbN_int : ∀ k, IsIntegral ℤ (bN_Q k) := fun k => by
    have hbQ : ∀ i, IsIntegral ℤ (bF_Q i) := fun i =>
      (show bF_Q i = ((bF_Z i : NumberField.RingOfIntegers F45) : F45) from
        NumberField.integralBasis_apply F45 i) ▸ (bF_Z i).2
    rcases k with i | i
    · exact (hbQ i).map (algebraMap F45 (N45 r)).toIntAlgHom
    · exact ((hbQ i).map (algebraMap F45 (N45 r)).toIntAlgHom).mul hω_int
  let bN_Z : ιF ⊕ ιF → NumberField.RingOfIntegers (N45 r) := fun k => ⟨bN_Q k, hbN_int k⟩
  let T_F := Algebra.traceMatrix ℚ bF_Q; let M_α := Algebra.leftMulMatrix bF_Q (alpha45 r)
  have hTM_eq : Algebra.traceMatrix ℚ bN_Q =
      Matrix.fromBlocks ((2 : ℚ) • T_F) 0 0 ((2 : ℚ) • (T_F * M_α)) := by
    ext k l; rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply,
      ← Algebra.trace_trace (R := ℚ) (S := F45) (T := N45 r)]
    rcases k with i | i <;> rcases l with j | j
    · simp only [bN_Q, Sum.elim_inl, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, smul_eq_mul,
        ← map_mul, htr_base, two_mul, map_add, T_F, Algebra.traceMatrix_apply,
        Algebra.traceForm_apply]
    · simp only [bN_Q, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      rw [← mul_assoc, ← map_mul, htr_omega, map_zero]
    · simp only [bN_Q, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      rw [show algebraMap F45 (N45 r) (bF_Q i) * sqrtAlpha45 r * algebraMap F45 (N45 r) (bF_Q j) =
        algebraMap F45 (N45 r) (bF_Q i * bF_Q j) * sqrtAlpha45 r by rw [map_mul]; ring,
        htr_omega, map_zero]
    · simp only [bN_Q, Sum.elim_inr, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul]
      rw [show algebraMap F45 (N45 r) (bF_Q i) * sqrtAlpha45 r *
          (algebraMap F45 (N45 r) (bF_Q j) * sqrtAlpha45 r) =
          algebraMap F45 (N45 r) (bF_Q i * (alpha45 r * bF_Q j)) by
        rw [map_mul, map_mul]
        linear_combination (algebraMap F45 (N45 r) (bF_Q i) *
          algebraMap F45 (N45 r) (bF_Q j)) * hω_sq,
        htr_base, two_mul, map_add, ← two_mul,
        show alpha45 r * bF_Q j = ∑ m : ιF, M_α m j • bF_Q m from (bF_Q.sum_repr _).symm.trans
          (Finset.sum_congr rfl fun _ _ => by simp [M_α, Algebra.leftMulMatrix_eq_repr_mul]),
        Finset.mul_sum, map_sum, Matrix.mul_apply]
      congr 1; exact Finset.sum_congr rfl fun m _ => by
        rw [mul_smul_comm, map_smul, smul_eq_mul]
        simp [T_F, Algebra.traceMatrix_apply, Algebra.traceForm_apply, mul_comm]
  have hdiscr_bN : Algebra.discr ℚ bN_Q = ((2 ^ 20 * 5 ^ 4 * (29 ^ 6 * 1009 ^ 3) ^ 2 : ℤ) : ℚ) := by
    rw [Algebra.discr_def, hTM_eq, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_smul,
      Matrix.det_mul, hcardιF,
      show T_F.det = (NumberField.discr F45 : ℚ) by
        dsimp [T_F]; rw [← Algebra.discr_def ℚ bF_Q, NumberField.coe_discr F45],
      show M_α.det = 625 by dsimp [M_α]; rw [← Algebra.norm_eq_matrix_det bF_Q, hα_norm]]
    have hdiscrF_sq : (NumberField.discr F45 : ℚ) ^ 2 = ((29 ^ 6 * 1009 ^ 3 : ℤ) : ℚ) ^ 2 := by
      exact_mod_cast (by rw [← sq_abs (NumberField.discr F45), hdiscrF] :
        (NumberField.discr F45) ^ 2 = (29 ^ 6 * 1009 ^ 3 : ℤ) ^ 2)
    linear_combination (2 ^ 20 * 5 ^ 4 : ℚ) * hdiscrF_sq
  let α_O : NumberField.RingOfIntegers F45 := ⟨alpha45 r, hα_int⟩
  let M₀ := Algebra.leftMulMatrix bF_Z α_O; have hsum_F : ∀ w : NumberField.RingOfIntegers F45,
      ∑ i : ιF, (bF_Z.repr w i : F45) * bF_Q i = (w : F45) := fun w =>
    (Finset.sum_congr rfl fun i _ => by
      rw [map_zsmul, NumberField.integralBasis_apply F45 i, zsmul_eq_mul]).trans
      ((map_sum _ _ _).symm.trans (congrArg (algebraMap (NumberField.RingOfIntegers F45) F45)
        (bF_Z.sum_repr w)))
  have hM₀_map : (Int.castRingHom ℚ).mapMatrix M₀ = M_α := by
    ext i j; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]
    have hsumQ : alpha45 r * bF_Q j = ∑ m : ιF, (M₀ m j : ℚ) • bF_Q m := by
      have h := congrArg (algebraMap (NumberField.RingOfIntegers F45) F45)
        ((bF_Z.sum_repr (α_O * bF_Z j)).symm.trans (Finset.sum_congr rfl fun m _ =>
          congrArg (fun c : ℤ => c • bF_Z m) (Algebra.leftMulMatrix_eq_repr_mul bF_Z α_O m j).symm))
      rw [map_mul, map_sum, ← NumberField.integralBasis_apply F45 j] at h
      exact h.trans (Finset.sum_congr rfl fun m _ => by
        rw [map_zsmul, NumberField.integralBasis_apply F45 m, zsmul_eq_mul, Algebra.smul_def,
          map_intCast])
    rw [show M_α i j = bF_Q.repr (alpha45 r * bF_Q j) i from
      Algebra.leftMulMatrix_eq_repr_mul bF_Q (alpha45 r) i j, hsumQ, bF_Q.repr_sum_self]
  have hM₀_det : M₀.det = 625 := Int.cast_injective (α := ℚ) <| by
    rw [← eq_intCast (Int.castRingHom ℚ), RingHom.map_det, hM₀_map,
      ← Algebra.norm_eq_matrix_det bF_Q, hα_norm]; norm_num
  let y_O : NumberField.RingOfIntegers F45 :=
    ∑ i : ιF, (M₀.adjugate.mulVec ⇑(bF_Z.repr 1) i) • bF_Z i
  have hy_eq : alpha45 r * (y_O : F45) = 625 := by
    have hmulO : α_O * y_O = (625 : ℤ) • (1 : NumberField.RingOfIntegers F45) :=
      bF_Z.repr.injective <| Finsupp.ext fun j => congrFun (by
        rw [← Algebra.leftMulMatrix_mulVec_repr bF_Z α_O y_O,
          show ⇑(bF_Z.repr y_O) = M₀.adjugate.mulVec ⇑(bF_Z.repr 1) from bF_Z.repr_sum_self _,
          Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, hM₀_det,
          Matrix.one_mulVec, map_smul bF_Z.repr (625 : ℤ) 1, Finsupp.coe_smul]) j
    have h := congrArg (algebraMap (NumberField.RingOfIntegers F45) F45) hmulO
    rwa [map_mul, map_zsmul, map_one, zsmul_eq_mul, mul_one] at h
  have h1250_mem : ∀ z : NumberField.RingOfIntegers (N45 r),
      ∃ q : ιF ⊕ ιF → ℤ, (1250 : ℤ) • z = ∑ k : ιF ⊕ ιF, q k • bN_Z k := fun z => by
    let u := b₂.repr (z : N45 r) 0; let v := b₂.repr (z : N45 r) 1
    have hz_eq := hcoord_repr (z : N45 r)
    have hιz_int : IsIntegral ℤ (ι (z : N45 r)) := z.2.map ι.toRingHom.toIntAlgHom
    have hιz_eq : ι (z : N45 r) =
        algebraMap F45 (N45 r) u - algebraMap F45 (N45 r) v * sqrtAlpha45 r := by
      conv_lhs => rw [hz_eq]; simp only [map_add, map_mul, ι.commutes, hι_root]; ring
    have h1250u_int : IsIntegral ℤ (1250 * u) :=
      (show (1250 : F45) * u = (625 : F45) * (2 * u) by ring) ▸
        (isIntegral_algebraMap (R := ℤ) (A := F45) (x := (625 : ℤ))).mul
        ((isIntegral_algebraMap_iff (A := F45) (B := N45 r) (algebraMap F45 (N45 r)).injective).mp
          <| by rw [show algebraMap F45 (N45 r) (2 * u) = (z : N45 r) + ι (z : N45 r) by
            rw [hιz_eq, map_mul, map_ofNat]; dsimp only [u, v]; linear_combination -hz_eq]
                exact z.2.add hιz_int)
    have h4v2α_int : IsIntegral ℤ (4 * v ^ 2 * alpha45 r) :=
      (isIntegral_algebraMap_iff (A := F45) (B := N45 r) (algebraMap F45 (N45 r)).injective).mp <|
        by rw [show algebraMap F45 (N45 r) (4 * v ^ 2 * alpha45 r) = ((z : N45 r) -
            ι (z : N45 r)) ^ 2 by
          rw [show (z : N45 r) - ι (z : N45 r) = 2 * algebraMap F45 (N45 r) v * sqrtAlpha45 r by
            rw [hιz_eq]; linear_combination hz_eq, mul_pow, mul_pow, hω_sq, map_mul, map_mul,
            map_ofNat, map_pow]; ring]
           exact (z.2.sub hιz_int).pow 2
    have h1250v_int : IsIntegral ℤ (1250 * v) := by
      have h2αv : IsIntegral ℤ (2 * alpha45 r * v) := IsIntegral.of_pow (by norm_num : 0 < 2) <| by
        rw [show (2 * alpha45 r * v) ^ 2 = alpha45 r * (4 * v ^ 2 * alpha45 r) by ring]
        exact hα_int.mul h4v2α_int
      exact (show (1250 : F45) * v = (2 * alpha45 r * v) * (y_O : F45) by
        linear_combination -2 * v * hy_eq) ▸ h2αv.mul y_O.2
    let u_O : NumberField.RingOfIntegers F45 := ⟨1250 * u, h1250u_int⟩
    let v_O : NumberField.RingOfIntegers F45 := ⟨1250 * v, h1250v_int⟩
    refine ⟨Sum.elim (fun i => bF_Z.repr u_O i) (fun i => bF_Z.repr v_O i), Subtype.ext ?_⟩
    change algebraMap (NumberField.RingOfIntegers (N45 r)) (N45 r) ((1250 : ℤ) • z) =
      algebraMap (NumberField.RingOfIntegers (N45 r)) (N45 r) _
    rw [map_zsmul, map_sum, Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr]
    have hL : ∑ i : ιF, algebraMap (NumberField.RingOfIntegers (N45 r)) (N45 r)
        (bF_Z.repr u_O i • bN_Z (Sum.inl i)) = algebraMap F45 (N45 r) (1250 * u) := by
      rw [show (1250 * u : F45) = (u_O : F45) from rfl, ← hsum_F u_O, map_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_zsmul, zsmul_eq_mul, map_mul, map_intCast]; rfl
    have hR : ∑ i : ιF, algebraMap (NumberField.RingOfIntegers (N45 r)) (N45 r)
        (bF_Z.repr v_O i • bN_Z (Sum.inr i)) = algebraMap F45 (N45 r) (1250 * v) * sqrtAlpha45 r :=
      by rw [show (1250 * v : F45) = (v_O : F45) from rfl, ← hsum_F v_O, map_sum, Finset.sum_mul]
         exact Finset.sum_congr rfl fun i _ => by
           rw [map_zsmul, zsmul_eq_mul, map_mul, map_intCast, mul_assoc]; rfl
    rw [hL, hR, zsmul_eq_mul]; change (1250 : N45 r) * (z : N45 r) = _
    (conv_lhs => rw [hz_eq]); rw [map_mul, map_mul, map_ofNat]; ring
  let ιN := Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers (N45 r))
  have hcard_sum : Fintype.card (ιF ⊕ ιF) = 20 := by rw [Fintype.card_sum, hcardιF]
  let e : ιN ≃ ιF ⊕ ιF := Fintype.equivOfCardEq <| by
    rw [← Module.finrank_eq_card_basis (NumberField.integralBasis (N45 r)), hdegN, hcard_sum]
  let bON_Z := (NumberField.RingOfIntegers.basis (N45 r)).reindex e
  let bON_Q := (NumberField.integralBasis (N45 r)).reindex e
  let P : Matrix (ιF ⊕ ιF) (ιF ⊕ ιF) ℤ := fun k j => bON_Z.repr (bN_Z k) j
  let Q : Matrix (ιF ⊕ ιF) (ιF ⊕ ιF) ℤ := fun k j => Classical.choose (h1250_mem (bON_Z k)) j
  have hP_sum (k : ιF ⊕ ιF) : bN_Z k = ∑ j, P k j • bON_Z j := (bON_Z.sum_repr (bN_Z k)).symm
  have hQP : Q * P = (1250 : ℤ) • (1 : Matrix (ιF ⊕ ιF) (ιF ⊕ ιF) ℤ) := by
    ext k m
    have h1 : (1250 : ℤ) • bON_Z k = ∑ m' : ιF ⊕ ιF, (∑ j, Q k j * P j m') • bON_Z m' := by
      calc (1250 : ℤ) • bON_Z k = ∑ j, Q k j • bN_Z j := Classical.choose_spec (h1250_mem (bON_Z k))
        _ = ∑ j, ∑ m', (Q k j * P j m') • bON_Z m' := Finset.sum_congr rfl fun j _ => by
            rw [hP_sum j, Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ => smul_smul _ _ _
        _ = ∑ m', (∑ j, Q k j * P j m') • bON_Z m' := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_smul.symm
    have h2 := congrArg (fun z => bON_Z.repr z m) h1
    rw [map_zsmul, bON_Z.repr_self, bON_Z.repr_sum_self, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, Finsupp.single_apply] at h2
    rw [Matrix.mul_apply, ← h2]; simp [Matrix.one_apply]
  have hQP_det : Q.det * P.det = (1250 : ℤ) ^ 20 := by
    rw [← Matrix.det_mul, hQP, Matrix.det_smul, Matrix.det_one, hcard_sum, mul_one]
  let P_Q := (Int.castRingHom ℚ).mapMatrix P
  have hbN_mulVec : bN_Q = (P_Q.map (algebraMap ℚ (N45 r))).mulVec bON_Q := by
    ext k; refine (congrArg (algebraMap (NumberField.RingOfIntegers (N45 r)) (N45 r))
      (hP_sum k)).trans ?_
    simp only [map_sum, Matrix.mulVec, dotProduct, Matrix.map_apply, P_Q, RingHom.mapMatrix_apply,
      Int.coe_castRingHom]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_zsmul, zsmul_eq_mul, map_intCast]; congr 1
      simp only [bON_Q, bON_Z, Module.Basis.reindex_apply]
      exact (NumberField.integralBasis_apply (N45 r) (e.symm j)).symm
  have hdiscr_eq : P.det ^ 2 * NumberField.discr (N45 r) =
      2 ^ 20 * 5 ^ 4 * (29 ^ 6 * 1009 ^ 3) ^ 2 := Int.cast_injective (α := ℚ) <| by
    have h1 := Algebra.discr_of_matrix_mulVec bON_Q P_Q
    rw [← hbN_mulVec, hdiscr_bN, show Algebra.discr ℚ bON_Q = (NumberField.discr (N45 r) : ℚ) by
      simp [bON_Q, NumberField.coe_discr], (RingHom.map_det (Int.castRingHom ℚ) P).symm,
      eq_intCast] at h1
    exact_mod_cast h1.symm
  have hdiscrN_hi : |NumberField.discr (N45 r)| ≤ 2 ^ 20 * 5 ^ 4 * (29 ^ 6 * 1009 ^ 3) ^ 2 := by
    have hP_sq_ge1 : (1 : ℤ) ≤ P.det ^ 2 := sq_pos_of_ne_zero (a := P.det) fun h0 => by
      rw [h0, mul_zero] at hQP_det; norm_num at hQP_det
    have habs := congrArg abs hdiscr_eq
    rw [abs_mul, abs_of_nonneg (sq_nonneg P.det),
      show |(2 ^ 20 * 5 ^ 4 * (29 ^ 6 * 1009 ^ 3) ^ 2 : ℤ)| =
        2 ^ 20 * 5 ^ 4 * (29 ^ 6 * 1009 ^ 3) ^ 2 by norm_num] at habs
    exact (one_mul _).symm.trans_le
      ((mul_le_mul_of_nonneg_right hP_sq_ge1 (abs_nonneg _)).trans_eq habs)
  have hdiscrN_lo : (29 ^ 6 * 1009 ^ 3) ^ 2 ≤ |NumberField.discr (N45 r)| := by
    have hcop_pow : IsCoprime ((1250 : ℤ) ^ 40) ((29 ^ 6 * 1009 ^ 3) ^ 2) :=
      ((Int.isCoprime_iff_nat_coprime.mpr (by decide)).pow_left (m := 40)).pow_right (n := 2)
    rw [show (1250 : ℤ) ^ 40 = P.det ^ 2 * Q.det ^ 2 by
      rw [← mul_pow, mul_comm P.det, hQP_det]; norm_num] at hcop_pow
    have hdvd : ((29 ^ 6 * 1009 ^ 3) ^ 2 : ℤ) ∣ NumberField.discr (N45 r) :=
      hcop_pow.of_mul_left_left.symm.dvd_of_dvd_mul_left ⟨2 ^ 20 * 5 ^ 4, by rw [hdiscr_eq]; ring⟩
    exact Int.le_of_dvd (abs_pos.mpr (NumberField.discr_ne_zero (N45 r)))
      (by rcases abs_choice (NumberField.discr (N45 r)) with h | h <;> rw [h]
          · exact hdvd
          · exact dvd_neg.mpr hdvd)
  exact ⟨ι, vPlus, hι_root, hdegN, hr1N, hr2N, hwN, hdiscrN_lo, hdiscrN_hi,
    hι_inv, hι_norm, hv_bij, hv_mult, hv_Fbij⟩

end SingmastersConjecture
