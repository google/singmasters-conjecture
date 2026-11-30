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
public import SingmastersConjecture.FourFive.Matveev
public import SingmastersConjecture.FourFive.Baker.FieldPairN
public import SingmastersConjecture.FourFive.Baker.RemakBounds
public import SingmastersConjecture.FourFive.Baker.HeckeRegulator
public import SingmastersConjecture.FourFive.Baker.RelativeUnitHkz

/-!
# Pillar 3: Baker–Matveev Height Bound (`log u ≤ 10^120`)

Combines the four unconditionally proved Pillar 3 subtrees (`FieldPairN`, `RemakBounds`,
`HeckeRegulator`, `RelativeUnitHkz`) with the explicit Matveev (2000) real linear-form
hypothesis `MatveevRealLinearFormBound` to prove `baker_matveev_height_bound`.
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported Pillar 3 glue proof from LEMMA graph requires >200k heartbeats
/-- Conditional on Matveev's real linear-form lower bound, every solution of
`u - θ = (r - θ) β²` with `u ≥ 3` satisfies `log u ≤ 10^120`. -/
theorem baker_matveev_height_bound
    (h_matveev : MatveevRealLinearFormBound)
    (u : ℤ) (hu : 3 ≤ u)
    (r : ℤ) (hr : r ∈ ({-2, -1, 0, 1, 2} : Finset ℤ))
    (β : K45) (hβ : β ∈ ZTheta45)
    (heq : (u : K45) - theta45 = ((r : K45) - theta45) * β ^ 2) :
    Real.log (u : ℝ) ≤ (10 : ℝ) ^ 120 :=
by
  by_cases hu10 : u < 10
  · have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < u)
    have hlog_le : Real.log (u : ℝ) ≤ (u : ℝ) - 1 := Real.log_le_sub_one_of_pos hu_pos
    have hu_le : (u : ℝ) ≤ 9 := by exact_mod_cast (by omega : u ≤ 9)
    linarith [show (9 : ℝ) ≤ (10 : ℝ) ^ 120 by norm_num]
  have hu_ge10 : 10 ≤ u := by omega
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < u)
  have hlog_u_pos : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast (by omega : (1 : ℤ) <
      u))
  have h_finprod_le : ∀ {α : Type} {f g : α → ℝ},
      (Function.mulSupport f).Finite → (Function.mulSupport g).Finite →
      (∀ i, 0 ≤ f i) → (∀ i, f i ≤ g i) → ∏ᶠ i, f i ≤ ∏ᶠ i, g i := by
    intro α f g hf hg h0 hle
    classical
    let S : Finset α := hf.toFinset ∪ hg.toFinset
    have hS1 : Function.mulSupport f ⊆ (S : Set α) := fun i hi => by
      simp only [S, Finset.coe_union, Set.Finite.coe_toFinset, Set.mem_union]
      exact Or.inl hi
    have hS2 : Function.mulSupport g ⊆ (S : Set α) := fun i hi => by
      simp only [S, Finset.coe_union, Set.Finite.coe_toFinset, Set.mem_union]
      exact Or.inr hi
    rw [finprod_eq_prod_of_mulSupport_subset f hS1,
      finprod_eq_prod_of_mulSupport_subset g hS2]
    exact Finset.prod_le_prod (fun i _ => h0 i) (fun i _ => hle i)
  have h_mulSupp_max : ∀ {K : Type} [Field K] [NumberField K] (x : K),
      (Function.mulSupport (fun w : NumberField.FinitePlace K => max (w x) 1)).Finite := by
    intro K _ _ x
    by_cases hx : x = 0
    · subst hx
      have : (fun w : NumberField.FinitePlace K => max (w 0) 1) = fun _ => 1 := by
        ext w; simp
      rw [this]; simp
    · refine (NumberField.FinitePlace.hasFiniteMulSupport hx).subset fun w hw => ?_
      simp only [Function.mem_mulSupport] at hw ⊢
      intro h1; exact hw (by rw [h1, max_self])
  have h_fin_le_one : ∀ {K : Type} [Field K] [NumberField K]
      (w : NumberField.FinitePlace K) (x : K), IsIntegral ℤ x → w x ≤ 1 := by
    intro K _ _ w x hx
    rw [← NumberField.FinitePlace.norm_embedding_eq]
    exact NumberField.FinitePlace.norm_le_one (K := K) (v := w.maximalIdeal) ⟨x, hx⟩
  have h_absLogHeight_neg : ∀ {K : Type} [Field K] [NumberField K] (x : K),
      absLogHeight (-x) = absLogHeight x := by
    intro K _ _ x
    have hneg_inf : ∀ v : NumberField.InfinitePlace K, v (-x) = v x := fun v => v.1.map_neg x
    have hneg_fin : ∀ v : NumberField.FinitePlace K, v (-x) = v x := fun v => v.1.map_neg x
    simp only [absLogHeight, Height.logHeight₁_eq_log_mulHeight₁, NumberField.mulHeight₁_eq,
      hneg_inf, hneg_fin]
  have h_absLogHeight_inv : ∀ {K : Type} [Field K] [NumberField K] (x : K),
      absLogHeight x⁻¹ = absLogHeight x := fun x => by
    simp only [absLogHeight, Height.logHeight₁_inv]
  have h_absLogHeight_mul_le : ∀ {K : Type} [Field K] [NumberField K] (x y : K),
      absLogHeight (x * y) ≤ absLogHeight x + absLogHeight y := by
    intro K _ _ x y
    have hD : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
      exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
    simp only [absLogHeight]
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hD.le
    rw [Height.logHeight₁_eq_log_mulHeight₁, Height.logHeight₁_eq_log_mulHeight₁,
      Height.logHeight₁_eq_log_mulHeight₁,
      ← Real.log_mul (Height.mulHeight₁_ne_zero x) (Height.mulHeight₁_ne_zero y)]
    refine Real.log_le_log (lt_of_lt_of_le zero_lt_one (Height.one_le_mulHeight₁ _)) ?_
    rw [NumberField.mulHeight₁_eq, NumberField.mulHeight₁_eq, NumberField.mulHeight₁_eq]
    have hmax : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → max (a * b) 1 ≤ max a 1 * max b 1 := by
      intro a b ha hb
      rcases le_total a 1 with ha1 | ha1 <;> rcases le_total b 1 with hb1 | hb1
      · rw [max_eq_right ha1, max_eq_right hb1, mul_one]; exact max_le (by nlinarith) le_rfl
      · rw [max_eq_right ha1, max_eq_left hb1, one_mul]; exact max_le (by nlinarith) hb1
      · rw [max_eq_left ha1, max_eq_right hb1, mul_one]; exact max_le (by nlinarith) ha1
      · rw [max_eq_left ha1, max_eq_left hb1]; exact max_le le_rfl (by nlinarith)
    have hinf : (∏ v : NumberField.InfinitePlace K, max (v (x * y)) 1 ^ v.mult) ≤
        (∏ v : NumberField.InfinitePlace K, max (v x) 1 ^ v.mult) *
        (∏ v : NumberField.InfinitePlace K, max (v y) 1 ^ v.mult) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod (fun v _ => by positivity) fun v _ => ?_
      rw [← mul_pow, map_mul]
      exact pow_le_pow_left₀ (by positivity)
        (hmax (v x) (v y) (apply_nonneg v x) (apply_nonneg v y)) _
    have hfin : (∏ᶠ v : NumberField.FinitePlace K, max (v (x * y)) 1) ≤
        (∏ᶠ v : NumberField.FinitePlace K, max (v x) 1) *
        (∏ᶠ v : NumberField.FinitePlace K, max (v y) 1) := by
      rw [← finprod_mul_distrib (h_mulSupp_max x) (h_mulSupp_max y)]
      have hsupp_prod : (Function.mulSupport (fun v : NumberField.FinitePlace K =>
          max (v x) 1 * max (v y) 1)).Finite :=
        ((h_mulSupp_max x).union (h_mulSupp_max y)).subset fun w hw => by
          simp only [Function.mem_mulSupport, Set.mem_union] at hw ⊢
          by_contra h; push Not at h; exact hw (by rw [h.1, h.2, mul_one])
      refine h_finprod_le (h_mulSupp_max (x * y)) hsupp_prod
        (fun v => by positivity) fun v => ?_
      rw [map_mul]
      exact hmax (v x) (v y) (apply_nonneg v x) (apply_nonneg v y)
    have hfin_nn : 0 ≤ ∏ᶠ v : NumberField.FinitePlace K, max (v (x * y)) 1 := by
      rw [finprod_eq_prod _ (h_mulSupp_max (x * y))]
      exact Finset.prod_nonneg (fun v _ => by positivity)
    have hinf_xy_nn : 0 ≤ ∏ v : NumberField.InfinitePlace K, max (v x) 1 ^ v.mult :=
      Finset.prod_nonneg (fun v _ => by positivity)
    have hinf_y_nn : 0 ≤ ∏ v : NumberField.InfinitePlace K, max (v y) 1 ^ v.mult :=
      Finset.prod_nonneg (fun v _ => by positivity)
    calc (∏ v : NumberField.InfinitePlace K, max (v (x * y)) 1 ^ v.mult) *
          ∏ᶠ (v : NumberField.FinitePlace K), max (v (x * y)) 1
        ≤ ((∏ v : NumberField.InfinitePlace K, max (v x) 1 ^ v.mult) *
            (∏ v : NumberField.InfinitePlace K, max (v y) 1 ^ v.mult)) *
          ((∏ᶠ (v : NumberField.FinitePlace K), max (v x) 1) *
            (∏ᶠ (v : NumberField.FinitePlace K), max (v y) 1)) :=
          mul_le_mul hinf hfin hfin_nn (mul_nonneg hinf_xy_nn hinf_y_nn)
      _ = ((∏ v : NumberField.InfinitePlace K, max (v x) 1 ^ v.mult) *
            ∏ᶠ (v : NumberField.FinitePlace K), max (v x) 1) *
          ((∏ v : NumberField.InfinitePlace K, max (v y) 1 ^ v.mult) *
            ∏ᶠ (v : NumberField.FinitePlace K), max (v y) 1) := by ring
  have h_abs_log_inf_le : ∀ {K : Type} [Field K] [NumberField K]
      (v : NumberField.InfinitePlace K) (x : K), x ≠ 0 →
      |Real.log (v x)| ≤ (Module.finrank ℚ K : ℝ) * absLogHeight x := by
    intro K _ _ v x hx
    have hD : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
      exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
    have hEq : (Module.finrank ℚ K : ℝ) * absLogHeight x = Height.logHeight₁ x := by
      simp only [absLogHeight]; field_simp [hD.ne']
    rw [hEq]
    have hbound : ∀ y : K, y ≠ 0 → Real.log (v y) ≤ Height.logHeight₁ y := by
      intro y hy
      rw [Height.logHeight₁_eq_log_mulHeight₁]
      have hvy_pos : 0 < v y := v.pos_iff.mpr hy
      refine Real.log_le_log hvy_pos ?_
      rw [NumberField.mulHeight₁_eq]
      have h1 : v y ≤ max (v y) 1 ^ v.mult := by
        calc v y ≤ max (v y) 1 := le_max_left _ _
          _ = max (v y) 1 ^ 1 := (pow_one _).symm
          _ ≤ max (v y) 1 ^ v.mult :=
            pow_le_pow_right₀ (le_max_right _ _) NumberField.InfinitePlace.mult_pos
      have h2 : max (v y) 1 ^ v.mult ≤
          ∏ w : NumberField.InfinitePlace K, max (w y) 1 ^ w.mult := by
        classical
        rw [← Finset.mul_prod_erase Finset.univ
          (fun w : NumberField.InfinitePlace K => max (w y) 1 ^ w.mult) (Finset.mem_univ v)]
        have herase : (1 : ℝ) ≤
            ∏ w ∈ Finset.univ.erase v, max (w y) 1 ^ w.mult := by
          calc (1 : ℝ) = ∏ _w ∈ Finset.univ.erase v, (1 : ℝ) := by simp
            _ ≤ ∏ w ∈ Finset.univ.erase v, max (w y) 1 ^ w.mult :=
              Finset.prod_le_prod (fun _ _ => zero_le_one)
                (fun w _ => one_le_pow₀ (le_max_right _ _))
        calc max (v y) 1 ^ v.mult = max (v y) 1 ^ v.mult * 1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left herase (by positivity)
      have h3 : (1 : ℝ) ≤ ∏ᶠ w : NumberField.FinitePlace K, max (w y) 1 := by
        rw [finprod_eq_prod _ (h_mulSupp_max y)]
        calc (1 : ℝ) = ∏ _w ∈ (h_mulSupp_max y).toFinset, (1 : ℝ) := by simp
          _ ≤ ∏ w ∈ (h_mulSupp_max y).toFinset, max (w y) 1 :=
            Finset.prod_le_prod (fun _ _ => zero_le_one) (fun w _ => le_max_right _ _)
      calc v y ≤ ∏ w : NumberField.InfinitePlace K, max (w y) 1 ^ w.mult := h1.trans h2
        _ = (∏ w : NumberField.InfinitePlace K, max (w y) 1 ^ w.mult) * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (Finset.prod_nonneg (fun w _ => by positivity))
    rw [abs_le]
    constructor
    · have := hbound x⁻¹ (inv_ne_zero hx)
      rw [map_inv₀, Real.log_inv, Height.logHeight₁_inv] at this
      linarith
    · exact hbound x hx
  have h_arch_prod_eq_emb : ∀ (K : Type) [Field K] [NumberField K] (x : K),
      ∏ w : NumberField.InfinitePlace K, max (w x) 1 ^ w.mult =
        ∏ σ : K →+* ℂ, max ‖σ x‖ 1 := by
    intro K _ _ x
    classical
    have h1 := Finset.prod_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (K →+* ℂ)))
      (t := (Finset.univ : Finset (NumberField.InfinitePlace K)))
      (g := NumberField.InfinitePlace.mk)
      (fun _ _ => Finset.mem_univ _)
      (fun σ => max ‖σ x‖ 1)
    rw [← h1]
    refine Finset.prod_congr rfl fun w _ => ?_
    have hconst : ∀ σ ∈ Finset.univ.filter (fun σ : K →+* ℂ => NumberField.InfinitePlace.mk σ = w),
        max ‖σ x‖ 1 = max (w x) 1 := by
      intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      rw [← hσ, NumberField.InfinitePlace.apply]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const,
      NumberField.InfinitePlace.card_filter_mk_eq]
  have h_arch_prod_embed : ∀ {K₁ K₂ : Type} [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂]
      (φ : K₁ →+* K₂) (x : K₁),
      let : Algebra K₁ K₂ := φ.toAlgebra
      ∏ w : NumberField.InfinitePlace K₂, max (w (φ x)) 1 ^ w.mult =
        (∏ v : NumberField.InfinitePlace K₁, max (v x) 1 ^ v.mult) ^ Module.finrank K₁ K₂ := by
    intro K₁ K₂ _ _ _ _ φ x
    classical
    dsimp only
    let : Algebra K₁ K₂ := φ.toAlgebra
    have : IsScalarTower ℚ K₁ K₂ :=
      IsScalarTower.of_algebraMap_eq (fun q => by
        change algebraMap ℚ K₂ q = φ (algebraMap ℚ K₁ q)
        simp only [eq_ratCast, map_ratCast])
    have : FiniteDimensional K₁ K₂ := Module.Finite.of_restrictScalars_finite ℚ K₁ K₂
    rw [h_arch_prod_eq_emb K₂ (φ x), h_arch_prod_eq_emb K₁ x, ← Finset.prod_pow]
    have hfib := Finset.prod_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (K₂ →+* ℂ)))
      (t := (Finset.univ : Finset (K₁ →+* ℂ)))
      (g := fun σ => σ.comp φ)
      (fun _ _ => Finset.mem_univ _)
      (fun σ => max ‖σ (φ x)‖ 1)
    rw [← hfib]
    refine Finset.prod_congr rfl fun τ _ => ?_
    have hconst : ∀ σ ∈ Finset.univ.filter (fun σ : K₂ →+* ℂ => σ.comp φ = τ),
        max ‖σ (φ x)‖ 1 = max ‖τ x‖ 1 := by
      intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      rw [← hσ, RingHom.comp_apply]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    congr 1
    let : Algebra K₁ ℂ := τ.toAlgebra
    have hcard : Fintype.card (K₂ →ₐ[K₁] ℂ) = Module.finrank K₁ K₂ :=
      AlgHom.card K₁ K₂ ℂ
    have heq_card : (Finset.univ.filter (fun σ : K₂ →+* ℂ => σ.comp φ = τ)).card =
        Fintype.card (K₂ →ₐ[K₁] ℂ) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun σ hσ =>
        { toRingHom := σ
          commutes' := fun r => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
            change σ (φ r) = τ r
            rw [← hσ, RingHom.comp_apply] })
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg AlgHom.toRingHom h)
        (fun f _ => ⟨f.toRingHom, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          ext r; exact f.commutes r, by ext y; rfl⟩)
    rw [heq_card, hcard]
  have h_embed_unit : ∀ {K₁ K₂ : Type} [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂]
      (φ : K₁ →+* K₂) (x : K₁), IsIntegral ℤ x → absLogHeight (φ x) = absLogHeight x := by
    intro K₁ K₂ _ _ _ _ φ x hx
    let : Algebra K₁ K₂ := φ.toAlgebra
    have : IsScalarTower ℚ K₁ K₂ :=
      IsScalarTower.of_algebraMap_eq (fun q => by
        change algebraMap ℚ K₂ q = φ (algebraMap ℚ K₁ q)
        simp only [eq_ratCast, map_ratCast])
    have : FiniteDimensional K₁ K₂ := Module.Finite.of_restrictScalars_finite ℚ K₁ K₂
    have hx2 : IsIntegral ℤ (φ x) := hx.map φ.toIntAlgHom
    have hfin1 : ∏ᶠ (v : NumberField.FinitePlace K₁), max (v x) 1 = 1 := by
      have : (fun v : NumberField.FinitePlace K₁ => max (v x) 1) = fun _ => 1 := by
        ext v; exact max_eq_right (h_fin_le_one v x hx)
      rw [this, finprod_one]
    have hfin2 : ∏ᶠ (w : NumberField.FinitePlace K₂), max (w (φ x)) 1 = 1 := by
      have : (fun w : NumberField.FinitePlace K₂ => max (w (φ x)) 1) = fun _ => 1 := by
        ext w; exact max_eq_right (h_fin_le_one w (φ x) hx2)
      rw [this, finprod_one]
    have hmul : Height.mulHeight₁ (φ x) =
        Height.mulHeight₁ x ^ Module.finrank K₁ K₂ := by
      rw [NumberField.mulHeight₁_eq, NumberField.mulHeight₁_eq, hfin1, hfin2, mul_one, mul_one]
      exact h_arch_prod_embed φ x
    have hdeg_mul : (Module.finrank ℚ K₂ : ℝ) =
        (Module.finrank ℚ K₁ : ℝ) * (Module.finrank K₁ K₂ : ℝ) := by
      exact_mod_cast (Module.finrank_mul_finrank ℚ K₁ K₂).symm
    have hK₁K₂_pos : (0 : ℝ) < (Module.finrank K₁ K₂ : ℝ) := by
      exact_mod_cast Module.finrank_pos (R := K₁) (M := K₂)
    have hK₁_pos : (0 : ℝ) < (Module.finrank ℚ K₁ : ℝ) := by
      exact_mod_cast Module.finrank_pos (R := ℚ) (M := K₁)
    simp only [absLogHeight, Height.logHeight₁_eq_log_mulHeight₁, hmul, Real.log_pow, hdeg_mul]
    field_simp [hK₁K₂_pos.ne', hK₁_pos.ne']
  have h_embed_denom : ∀ {K₁ K₂ : Type} [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂]
      (φ : K₁ →+* K₂) (x a : K₁), a ≠ 0 → IsIntegral ℤ a → IsIntegral ℤ (a * x) →
      absLogHeight (φ x) ≤
        absLogHeight x + Real.log (|Algebra.norm ℚ a| : ℝ) / (Module.finrank ℚ K₁ : ℝ) := by
    intro K₁ K₂ _ _ _ _ φ x a ha ha_int hax_int
    let : Algebra K₁ K₂ := φ.toAlgebra
    have : IsScalarTower ℚ K₁ K₂ :=
      IsScalarTower.of_algebraMap_eq (fun q => by
        change algebraMap ℚ K₂ q = φ (algebraMap ℚ K₁ q)
        simp only [eq_ratCast, map_ratCast])
    have : FiniteDimensional K₁ K₂ := Module.Finite.of_restrictScalars_finite ℚ K₁ K₂
    have hb_ne : φ a ≠ 0 := (map_ne_zero φ).mpr ha
    have hb_int : IsIntegral ℤ (φ a) := ha_int.map φ.toIntAlgHom
    have hbx_int : IsIntegral ℤ (φ a * φ x) := by
      rw [← map_mul]; exact hax_int.map φ.toIntAlgHom
    have hfin_le : (∏ᶠ w : NumberField.FinitePlace K₂, max (w (φ x)) 1) ≤
        (∏ᶠ w : NumberField.FinitePlace K₂, (w (φ a))⁻¹) := by
      have hsupp_inv : (Function.mulSupport (fun w : NumberField.FinitePlace K₂ =>
          (w (φ a))⁻¹)).Finite :=
        (NumberField.FinitePlace.hasFiniteMulSupport hb_ne).subset fun w hw => by
          simp only [Function.mem_mulSupport] at hw ⊢
          intro h1; exact hw (by rw [h1, inv_one])
      refine h_finprod_le (h_mulSupp_max (φ x)) hsupp_inv
        (fun w => by positivity) fun w => ?_
      have hwb_pos : 0 < w (φ a) := (NumberField.FinitePlace.pos_iff).mpr hb_ne
      have hwb_le : w (φ a) ≤ 1 := h_fin_le_one w (φ a) hb_int
      have hwbx_le : w (φ a) * w (φ x) ≤ 1 := by
        rw [← map_mul]; exact h_fin_le_one w _ hbx_int
      refine max_le ?_ ?_
      · rw [← one_div, le_div_iff₀' hwb_pos]; exact hwbx_le
      · exact (one_le_inv₀ hwb_pos).mpr hwb_le
    have hprod_fin_b : (∏ᶠ w : NumberField.FinitePlace K₂, (w (φ a))⁻¹) =
        (|Algebra.norm ℚ (φ a)| : ℝ) := by
      rw [finprod_inv_distrib]
      have hpf := NumberField.prod_abs_eq_one hb_ne
      have hinf := NumberField.InfinitePlace.prod_eq_abs_norm (φ a)
      rw [hinf, Rat.cast_abs] at hpf
      have hne : (∏ᶠ w : NumberField.FinitePlace K₂, w (φ a)) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hpf; exact zero_ne_one hpf
      have : (∏ᶠ w : NumberField.FinitePlace K₂, w (φ a))⁻¹ = (|Algebra.norm ℚ (φ a)| : ℝ) := by
        field_simp [hne]; linarith
      exact this
    have hnorm_tower : (|Algebra.norm ℚ (φ a)| : ℝ) =
        (|Algebra.norm ℚ a| : ℝ) ^ Module.finrank K₁ K₂ := by
      have hnt : Algebra.norm ℚ (φ a) = (Algebra.norm ℚ a) ^ Module.finrank K₁ K₂ := by
        have h1 : Algebra.norm ℚ (Algebra.norm K₁ (φ a)) = Algebra.norm ℚ (φ a) :=
          Algebra.norm_norm (R := ℚ) (S := K₁) (A := K₂) (a := φ a)
        have h2 : Algebra.norm K₁ (φ a) = a ^ Module.finrank K₁ K₂ :=
          Algebra.norm_algebraMap (R := K₁) (S := K₂) a
        rw [← h1, h2, map_pow]
      rw [hnt, Rat.cast_pow, abs_pow]
    have harch_le : ∏ v : NumberField.InfinitePlace K₁, max (v x) 1 ^ v.mult ≤
        Height.mulHeight₁ x := by
      rw [NumberField.mulHeight₁_eq]
      have h3 : (1 : ℝ) ≤ ∏ᶠ v : NumberField.FinitePlace K₁, max (v x) 1 := by
        rw [finprod_eq_prod _ (h_mulSupp_max x)]
        calc (1 : ℝ) = ∏ _v ∈ (h_mulSupp_max x).toFinset, (1 : ℝ) := by simp
          _ ≤ ∏ v ∈ (h_mulSupp_max x).toFinset, max (v x) 1 :=
            Finset.prod_le_prod (fun _ _ => zero_le_one) (fun v _ => le_max_right _ _)
      calc ∏ v : NumberField.InfinitePlace K₁, max (v x) 1 ^ v.mult
          = (∏ v : NumberField.InfinitePlace K₁, max (v x) 1 ^ v.mult) * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (Finset.prod_nonneg (fun v _ => by positivity))
    have hmul_le : Height.mulHeight₁ (φ x) ≤
        (Height.mulHeight₁ x * (|Algebra.norm ℚ a| : ℝ)) ^ Module.finrank K₁ K₂ := by
      rw [NumberField.mulHeight₁_eq, h_arch_prod_embed φ x, mul_pow]
      refine mul_le_mul
        (pow_le_pow_left₀ (Finset.prod_nonneg (fun v _ => by positivity)) harch_le _)
        (hfin_le.trans (by rw [hprod_fin_b, hnorm_tower]))
        (by rw [finprod_eq_prod _ (h_mulSupp_max (φ x))]; exact Finset.prod_nonneg (fun _ _ => by
          positivity))
        (pow_nonneg (le_trans zero_le_one (Height.one_le_mulHeight₁ x)) _)
    have hnorm_pos : (0 : ℝ) < (|Algebra.norm ℚ a| : ℝ) := by
      have hna : Algebra.norm ℚ a ≠ 0 := by
        intro h0
        have hinf := NumberField.InfinitePlace.prod_eq_abs_norm a
        rw [h0, abs_zero, Rat.cast_zero] at hinf
        have hpos : (0 : ℝ) < ∏ w : NumberField.InfinitePlace K₁, w a ^ w.mult :=
          Finset.prod_pos (fun w _ => pow_pos (w.pos_iff.mpr ha) _)
        linarith
      exact_mod_cast abs_pos.mpr hna
    have hdeg_mul : (Module.finrank ℚ K₂ : ℝ) =
        (Module.finrank ℚ K₁ : ℝ) * (Module.finrank K₁ K₂ : ℝ) := by
      exact_mod_cast (Module.finrank_mul_finrank ℚ K₁ K₂).symm
    have hK₁K₂_pos : (0 : ℝ) < (Module.finrank K₁ K₂ : ℝ) := by
      exact_mod_cast Module.finrank_pos (R := K₁) (M := K₂)
    have hK₁_pos : (0 : ℝ) < (Module.finrank ℚ K₁ : ℝ) := by
      exact_mod_cast Module.finrank_pos (R := ℚ) (M := K₁)
    have hlog_le : Height.logHeight₁ (φ x) ≤
        (Module.finrank K₁ K₂ : ℝ) * (Height.logHeight₁ x + Real.log (|Algebra.norm ℚ a| : ℝ)) := by
      rw [Height.logHeight₁_eq_log_mulHeight₁, Height.logHeight₁_eq_log_mulHeight₁,
        ← Real.log_mul (Height.mulHeight₁_ne_zero x) hnorm_pos.ne', ← Real.log_pow]
      exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (Height.one_le_mulHeight₁ _)) hmul_le
    simp only [absLogHeight]
    rw [hdeg_mul, ← add_div]
    calc Height.logHeight₁ (φ x) / ((Module.finrank ℚ K₁ : ℝ) * (Module.finrank K₁ K₂ : ℝ))
        ≤ ((Module.finrank K₁ K₂ : ℝ) * (Height.logHeight₁ x + Real.log (|Algebra.norm ℚ a| : ℝ))) /
            ((Module.finrank ℚ K₁ : ℝ) * (Module.finrank K₁ K₂ : ℝ)) :=
          div_le_div_of_nonneg_right hlog_le (by positivity)
      _ = (Height.logHeight₁ x + Real.log (|Algebra.norm ℚ a| : ℝ)) / (Module.finrank ℚ K₁ : ℝ) :=
        by
          field_simp [hK₁K₂_pos.ne', hK₁_pos.ne']
  clear h_finprod_le h_mulSupp_max h_fin_le_one h_arch_prod_eq_emb h_arch_prod_embed
  rcases field_pair_N_invariants_and_lambda r hr with
    ⟨d, hdegF, hr1F, hr2F, hwF, hdiscrF, hminF,
      hdegN, hr1N, hr2N, hwN, hdiscrN_lo, hdiscrN_hi,
      hι_inv, hι_norm, hv_bij, hv_mult, hv_Fbij,
      hD_lo, hD_hi, hc₀_pos, hc₀_h, hlam_all⟩
  let := d.instFieldF
  let := d.instNFF
  let := d.instFieldN
  let := d.instNFN
  let := d.instAlgFN
  let := d.instTowerQFN
  let := d.instFieldL
  let := d.instNFL
  rcases hlam_all u hu_ge10 β hβ heq with
    ⟨lam, hlam_ne, hlam_norm, hlam_p1, hlam_p2, hratio, hΛ_pos, hΛ_lt, hlam_emb⟩
  rcases remak_regulator_and_unit_height_bounds d.F d.N
      hdegF hr1F hr2F hdiscrF hminF hdegN hdiscrN_lo with ⟨hRF, hv₀⟩
  have hGamma_7_5 : Real.Gamma (7 / 5 : ℝ) ≤ 1 := by
    have hG2 : Real.Gamma (2 : ℝ) = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one,
          mul_one]
    have hconv := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (0 : ℝ) ≤ 3 / 5 by norm_num)
      (show (0 : ℝ) ≤ 2 / 5 by norm_num) (by norm_num)
    simp only [smul_eq_mul, Real.Gamma_one, hG2] at hconv
    norm_num at hconv
    exact hconv
  have hGamma_7_10 : Real.Gamma (7 / 10 : ℝ) ≤ Real.sqrt Real.pi := by
    have hanti := Real.Gamma_strictAntiOn_Ioc
      (show (1 / 2 : ℝ) ∈ Set.Ioc 0 1 by norm_num)
      (show (7 / 10 : ℝ) ∈ Set.Ioc 0 1 by norm_num)
      (by norm_num)
    rw [Real.Gamma_one_half_eq] at hanti
    exact hanti.le
  have hRN_bound : NumberField.Units.regulator d.N ≤ 3 * (10 : ℝ) ^ 31 := by
    have hhecke := hecke_regulator_upper_bound d.N (by omega) (by omega) (7 / 5 : ℝ)
      (by norm_num) (by norm_num)
    rw [hr1N, hr2N, hwN, hdegN] at hhecke
    have hclass_ge1 : (1 : ℝ) ≤ (NumberField.classNumber d.N : ℝ) := by
      exact_mod_cast NumberField.classNumber_pos d.N
    have hRN_pos : 0 < NumberField.Units.regulator d.N := NumberField.Units.regulator_pos d.N
    have hlhs_ge : (100 / 7 : ℝ) * NumberField.Units.regulator d.N ≤
        ((2 : ℝ) ^ 4 * (NumberField.classNumber d.N : ℝ) * NumberField.Units.regulator d.N) /
          (((2 : ℕ) : ℝ) * (7 / 5) * ((7 / 5) - 1)) := by
      have h1 : NumberField.Units.regulator d.N ≤
          (NumberField.classNumber d.N : ℝ) * NumberField.Units.regulator d.N := by
        nlinarith
      have h2 : ((2 : ℝ) ^ 4 * (NumberField.classNumber d.N : ℝ) *
          NumberField.Units.regulator d.N) /
          (((2 : ℕ) : ℝ) * (7 / 5) * ((7 / 5) - 1)) =
          (100 / 7 : ℝ) * ((NumberField.classNumber d.N : ℝ) * NumberField.Units.regulator d.N) :=
            by
        norm_num; ring
      rw [h2]; linarith
    have hdiscr_real : |(NumberField.discr d.N : ℝ)| ≤
        (2 ^ 10 * 5 ^ 2 * 29 ^ 6 * 1009 ^ 3 : ℝ) ^ 2 := by
      have h1 : |(NumberField.discr d.N : ℝ)| ≤
          (2 ^ 20 * 5 ^ 4 * (29 ^ 6 * 1009 ^ 3) ^ 2 : ℝ) := by exact_mod_cast hdiscrN_hi
      linarith [show (2 ^ 20 * 5 ^ 4 * (29 ^ 6 * 1009 ^ 3) ^ 2 : ℝ) =
        (2 ^ 10 * 5 ^ 2 * 29 ^ 6 * 1009 ^ 3 : ℝ) ^ 2 by ring]
    have hsqrt_le : Real.sqrt |(NumberField.discr d.N : ℝ)| ≤
        (2 ^ 10 * 5 ^ 2 * 29 ^ 6 * 1009 ^ 3 : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hdiscr_real⟩
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have hpi_pow10 : Real.pi ^ (((20 : ℕ) : ℝ) / 2) = Real.pi ^ (10 : ℕ) := by
      rw [show ((20 : ℕ) : ℝ) / 2 = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hA_le : Real.sqrt |(NumberField.discr d.N : ℝ)| /
        ((2 : ℝ) ^ 8 * Real.pi ^ (((20 : ℕ) : ℝ) / 2)) ≤
        (100 * 29 ^ 6 * 1009 ^ 3 : ℝ) / Real.pi ^ (10 : ℕ) := by
      rw [hpi_pow10]
      have hdiv : (2 ^ 10 * 5 ^ 2 * 29 ^ 6 * 1009 ^ 3 : ℝ) / ((2 : ℝ) ^ 8 * Real.pi ^ (10 : ℕ)) =
          (100 * 29 ^ 6 * 1009 ^ 3 : ℝ) / Real.pi ^ (10 : ℕ) := by
        field_simp [hpi_pos.ne']; ring
      rw [← hdiv]
      exact div_le_div_of_nonneg_right hsqrt_le (by positivity)
    have hA_rpow : (Real.sqrt |(NumberField.discr d.N : ℝ)| /
        ((2 : ℝ) ^ 8 * Real.pi ^ (((20 : ℕ) : ℝ) / 2))) ^ ((7 : ℝ) / 5) ≤
        (51 * (10 : ℝ) ^ 26) / Real.pi ^ (14 : ℕ) := by
      have hpi14 : (Real.pi ^ (10 : ℕ)) ^ ((7 : ℝ) / 5) = Real.pi ^ (14 : ℕ) := by
        rw [← Real.rpow_natCast Real.pi 10, ← Real.rpow_mul hpi_pos.le,
          show ((10 : ℕ) : ℝ) * (7 / 5) = ((14 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hnum : (100 * 29 ^ 6 * 1009 ^ 3 : ℝ) ^ ((7 : ℝ) / 5) ≤ 51 * (10 : ℝ) ^ 26 := by
        rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (5 : ℕ) ≠ 0 by norm_num)]
        rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (by positivity),
          show (7 / 5 : ℝ) * ((5 : ℕ) : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      calc (Real.sqrt |(NumberField.discr d.N : ℝ)| /
            ((2 : ℝ) ^ 8 * Real.pi ^ (((20 : ℕ) : ℝ) / 2))) ^ ((7 : ℝ) / 5)
          ≤ ((100 * 29 ^ 6 * 1009 ^ 3 : ℝ) / Real.pi ^ (10 : ℕ)) ^ ((7 : ℝ) / 5) :=
            Real.rpow_le_rpow (by positivity) hA_le (by norm_num)
        _ = (100 * 29 ^ 6 * 1009 ^ 3 : ℝ) ^ ((7 : ℝ) / 5) / (Real.pi ^ (10 : ℕ)) ^ ((7 : ℝ) / 5) :=
            Real.div_rpow (by positivity) (by positivity) _
        _ = (100 * 29 ^ 6 * 1009 ^ 3 : ℝ) ^ ((7 : ℝ) / 5) / Real.pi ^ (14 : ℕ) := by rw [hpi14]
        _ ≤ (51 * (10 : ℝ) ^ 26) / Real.pi ^ (14 : ℕ) :=
            div_le_div_of_nonneg_right hnum (by positivity)
    have hG1_pos : 0 ≤ Real.Gamma ((7 / 5 : ℝ) / 2) :=
      (Real.Gamma_pos_of_pos (by norm_num)).le
    have hG2_pos : 0 ≤ Real.Gamma (7 / 5 : ℝ) :=
      (Real.Gamma_pos_of_pos (by norm_num)).le
    have hG1_pow : Real.Gamma ((7 / 5 : ℝ) / 2) ^ 4 ≤ Real.pi ^ (2 : ℕ) := by
      have hle : Real.Gamma ((7 / 5 : ℝ) / 2) ≤ Real.sqrt Real.pi := by
        rw [show (7 / 5 : ℝ) / 2 = 7 / 10 by norm_num]; exact hGamma_7_10
      calc Real.Gamma ((7 / 5 : ℝ) / 2) ^ 4 ≤ (Real.sqrt Real.pi) ^ 4 :=
            pow_le_pow_left₀ hG1_pos hle 4
        _ = ((Real.sqrt Real.pi) ^ 2) ^ 2 := by ring
        _ = Real.pi ^ (2 : ℕ) := by rw [Real.sq_sqrt hpi_pos.le]
    have hG2_pow : Real.Gamma (7 / 5 : ℝ) ^ 8 ≤ 1 := by
      calc Real.Gamma (7 / 5 : ℝ) ^ 8 ≤ 1 ^ 8 := pow_le_pow_left₀ hG2_pos hGamma_7_5 8
        _ = 1 := one_pow 8
    have hrhs_le : ((Real.sqrt |(NumberField.discr d.N : ℝ)|) /
        ((2 : ℝ) ^ 8 * Real.pi ^ (((20 : ℕ) : ℝ) / 2))) ^ ((7 : ℝ) / 5) *
        Real.Gamma ((7 / 5 : ℝ) / 2) ^ 4 * Real.Gamma (7 / 5 : ℝ) ^ 8 *
        ((7 / 5 : ℝ) / ((7 / 5 : ℝ) - 1)) ^ 20 ≤
        (51 * (10 : ℝ) ^ 26 / (3.14 : ℝ) ^ 12) * (7 / 2 : ℝ) ^ 20 := by
      have hstep1 : ((Real.sqrt |(NumberField.discr d.N : ℝ)|) /
          ((2 : ℝ) ^ 8 * Real.pi ^ (((20 : ℕ) : ℝ) / 2))) ^ ((7 : ℝ) / 5) *
          Real.Gamma ((7 / 5 : ℝ) / 2) ^ 4 * Real.Gamma (7 / 5 : ℝ) ^ 8 ≤
          ((51 * (10 : ℝ) ^ 26) / Real.pi ^ (14 : ℕ)) * Real.pi ^ (2 : ℕ) * 1 := by
        refine mul_le_mul (mul_le_mul hA_rpow hG1_pow (by positivity) (by positivity))
          hG2_pow (by positivity) (by positivity)
      have hstep2 : ((51 * (10 : ℝ) ^ 26) / Real.pi ^ (14 : ℕ)) * Real.pi ^ (2 : ℕ) * 1 ≤
          51 * (10 : ℝ) ^ 26 / (3.14 : ℝ) ^ 12 := by
        have hcancel : ((51 * (10 : ℝ) ^ 26) / Real.pi ^ (14 : ℕ)) * Real.pi ^ (2 : ℕ) * 1 =
            51 * (10 : ℝ) ^ 26 / Real.pi ^ (12 : ℕ) := by
          field_simp [hpi_pos.ne']
        rw [hcancel]
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        exact pow_le_pow_left₀ (by norm_num) Real.pi_gt_d2.le 12
      have hratio72 : ((7 / 5 : ℝ) / ((7 / 5 : ℝ) - 1)) ^ 20 = (7 / 2 : ℝ) ^ 20 := by norm_num
      rw [hratio72]
      exact mul_le_mul_of_nonneg_right (hstep1.trans hstep2) (by positivity)
    have hcomb := hlhs_ge.trans (hhecke.trans hrhs_le)
    have hnum_final : (7 / 100 : ℝ) * ((51 * (10 : ℝ) ^ 26 / (3.14 : ℝ) ^ 12) * (7 / 2 : ℝ) ^ 20) ≤
        3 * (10 : ℝ) ^ 31 := by norm_num
    linarith
  rcases relative_unit_hkz_basis_and_reduction d.F d.N
      hdegF hr1F hr2F hwF hdegN hr1N hr2N hwN
      d.ι hι_inv hι_norm d.vPlus hv_bij hv_mult hv_Fbij
      ((1 : ℝ) / 100) (by norm_num) hv₀ with
    ⟨μ, hμ_norm, hμ_nt, hμ_prod, hμ_red⟩
  have hμ_ge : ∀ k : Fin 6, (1 : ℝ) / 100 ≤
      absLogHeight ((μ k : NumberField.RingOfIntegers d.N) : d.N) :=
    fun k => hv₀ (μ k) (hμ_norm k) (hμ_nt k)
  have h43_bound : ((4 : ℝ) / 3) ^ ((15 : ℝ) / 2) ≤ 87 / 10 := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (2 : ℕ) ≠ 0 by norm_num)]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
      show ((15 : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hμ_prod_bound : ∏ k : Fin 6, absLogHeight ((μ k : NumberField.RingOfIntegers d.N) : d.N) ≤
      (10 : ℝ) ^ 28 := by
    have hR_div : 2 * NumberField.Units.regulator d.N / NumberField.Units.regulator d.F ≤
        2 * (3 * (10 : ℝ) ^ 31) / ((19 : ℝ) / 100) := by
      refine div_le_div₀ (by positivity) (by linarith) (by norm_num) hRF
    have hfac : 6 ^ 3 * ((4 : ℝ) / 3) ^ ((15 : ℝ) / 2) / 20 ^ 6 ≤
        6 ^ 3 * (87 / 10 : ℝ) / 20 ^ 6 := by
      gcongr
    have hR_div_nn : 0 ≤ 2 * NumberField.Units.regulator d.N / NumberField.Units.regulator d.F :=
      div_nonneg (mul_nonneg (by norm_num) (NumberField.Units.regulator_pos d.N).le)
        (NumberField.Units.regulator_pos d.F).le
    have h1 := hμ_prod.trans (mul_le_mul hfac hR_div hR_div_nn (by positivity))
    have h2 : (6 ^ 3 * (87 / 10 : ℝ) / 20 ^ 6) *
        (2 * (3 * (10 : ℝ) ^ 31) / ((19 : ℝ) / 100)) ≤ (10 : ℝ) ^ 28 := by norm_num
    exact h1.trans h2
  have hμ_max_bound : ∀ k₀ : Fin 6,
      absLogHeight ((μ k₀ : NumberField.RingOfIntegers d.N) : d.N) ≤ (10 : ℝ) ^ 38 := by
    intro k₀
    have hsplit : ∏ k : Fin 6, absLogHeight ((μ k : NumberField.RingOfIntegers d.N) : d.N) =
        absLogHeight ((μ k₀ : NumberField.RingOfIntegers d.N) : d.N) *
        ∏ k ∈ Finset.univ.erase k₀, absLogHeight ((μ k : NumberField.RingOfIntegers d.N) : d.N) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)).symm
    have herase_ge : ((1 : ℝ) / 100) ^ 5 ≤
        ∏ k ∈ Finset.univ.erase k₀, absLogHeight ((μ k : NumberField.RingOfIntegers d.N) : d.N) :=
          by
      have hcard : (Finset.univ.erase k₀).card = 5 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin]
      rw [← hcard, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => by norm_num) (fun k _ => hμ_ge k)
    have hpos_k0 : 0 ≤ absLogHeight ((μ k₀ : NumberField.RingOfIntegers d.N) : d.N) :=
      le_trans (by norm_num) (hμ_ge k₀)
    have hmul_le : absLogHeight ((μ k₀ : NumberField.RingOfIntegers d.N) : d.N) *
        ((1 : ℝ) / 100) ^ 5 ≤
        (10 : ℝ) ^ 28 := by
      calc absLogHeight ((μ k₀ : NumberField.RingOfIntegers d.N) : d.N) * ((1 : ℝ) / 100) ^ 5
          ≤ absLogHeight ((μ k₀ : NumberField.RingOfIntegers d.N) : d.N) *
              ∏ k ∈ Finset.univ.erase k₀,
                absLogHeight ((μ k : NumberField.RingOfIntegers d.N) : d.N) :=
            mul_le_mul_of_nonneg_left herase_ge hpos_k0
        _ = ∏ k : Fin 6, absLogHeight ((μ k : NumberField.RingOfIntegers d.N) : d.N) := hsplit.symm
        _ ≤ (10 : ℝ) ^ 28 := hμ_prod_bound
    linarith [show (10 : ℝ) ^ 38 * ((1 : ℝ) / 100) ^ 5 = (10 : ℝ) ^ 28 by norm_num]
  have hM_pos : 0 < Real.log (u : ℝ) + 3 := by linarith
  rcases hμ_red lam hlam_ne (Real.log (u : ℝ) + 3) hM_pos hlam_emb with
    ⟨δ, b, hδ_ne, hδ_eq, hb_bound, hδ_h⟩
  have hlog848 : Real.log (848569 : ℝ) ≤ 20 * (10 : ℝ) ^ 5 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 848569 by norm_num)
    linarith
  have hδ_h_num : absLogHeight δ ≤ 3 * (10 : ℝ) ^ 38 + (10 : ℝ) ^ 5 := by
    have hsum : ∑ k : Fin 6, absLogHeight ((μ k : NumberField.RingOfIntegers d.N) : d.N) ≤
        6 * (10 : ℝ) ^ 38 := by
      calc ∑ k : Fin 6, absLogHeight ((μ k : NumberField.RingOfIntegers d.N) : d.N)
          ≤ ∑ _k : Fin 6, (10 : ℝ) ^ 38 := Finset.sum_le_sum (fun k _ => hμ_max_bound k)
        _ = 6 * (10 : ℝ) ^ 38 := by simp
    have hnorm_cast : (|Algebra.norm ℚ (lam : d.N)| : ℝ) = 848569 := by exact_mod_cast hlam_norm
    rw [hnorm_cast] at hδ_h
    linarith
  have hμ_emb_h : ∀ (φ : d.N →+* d.L) (k : Fin 6),
      absLogHeight (φ ((μ k : NumberField.RingOfIntegers d.N) : d.N)) =
        absLogHeight ((μ k : NumberField.RingOfIntegers d.N) : d.N) :=
    fun φ k => h_embed_unit φ _ (μ k : NumberField.RingOfIntegers d.N).2
  have hδ_emb_h : ∀ φ : d.N →+* d.L,
      absLogHeight (φ δ) ≤ 3 * (10 : ℝ) ^ 38 + 2 * (10 : ℝ) ^ 5 := by
    intro φ
    have hlam_coe_ne : (lam : d.N) ≠ 0 := by
      intro h0; exact hlam_ne (Subtype.ext h0)
    have hιlam_ne : d.ι (lam : d.N) ≠ 0 := (map_ne_zero d.ι).mpr hlam_coe_ne
    have hιlam_int : IsIntegral ℤ (d.ι (lam : d.N)) :=
      lam.2.map d.ι.toRingHom.toIntAlgHom
    have hprod_inv_int : IsIntegral ℤ (∏ k : Fin 6,
        ((μ k : NumberField.RingOfIntegers d.N) : d.N) ^ (-b k)) := by
      refine IsIntegral.prod _ fun k _ => ?_
      have hpos : IsIntegral ℤ ((μ k : NumberField.RingOfIntegers d.N) : d.N) :=
        (μ k : NumberField.RingOfIntegers d.N).2
      have hinv : IsIntegral ℤ (((μ k : NumberField.RingOfIntegers d.N) : d.N)⁻¹) := by
        have hmul1 : ((μ k : NumberField.RingOfIntegers d.N) : d.N) *
            (((μ k).inv : NumberField.RingOfIntegers d.N) : d.N) = 1 := by
          exact_mod_cast (μ k).val_inv
        rw [← eq_inv_of_mul_eq_one_right hmul1]
        exact (μ k).inv.2
      cases hbk : -b k with
      | ofNat m =>
        change IsIntegral ℤ (((μ k : NumberField.RingOfIntegers d.N) : d.N) ^ (m : ℤ))
        rw [zpow_natCast]
        exact hpos.pow m
      | negSucc m =>
        rw [zpow_negSucc, ← inv_pow]
        exact hinv.pow (m + 1)
    have hιlamδ_eq : d.ι (lam : d.N) * δ =
        (lam : d.N) * ∏ k : Fin 6, ((μ k : NumberField.RingOfIntegers d.N) : d.N) ^ (-b k) := by
      have h1 : (lam : d.N) = d.ι (lam : d.N) * (δ * ∏ k : Fin 6,
          ((μ k : NumberField.RingOfIntegers d.N) : d.N) ^ (b k)) := by
        rw [← hδ_eq, mul_div_cancel₀ _ hιlam_ne]
      have h2 : (∏ k : Fin 6, ((μ k : NumberField.RingOfIntegers d.N) : d.N) ^ (b k)) *
          (∏ k : Fin 6, ((μ k : NumberField.RingOfIntegers d.N) : d.N) ^ (-b k)) = 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun k _ => ?_
        rw [← zpow_add₀ (by
          intro h0; exact (μ k).ne_zero (Subtype.ext h0)), add_neg_cancel, zpow_zero]
      calc d.ι (lam : d.N) * δ
          = (d.ι (lam : d.N) * (δ * ∏ k : Fin 6,
            ((μ k : NumberField.RingOfIntegers d.N) : d.N) ^ (b k))) *
              ∏ k : Fin 6, ((μ k : NumberField.RingOfIntegers d.N) : d.N) ^ (-b k) := by
            rw [mul_assoc, mul_assoc, h2, mul_one]
        _ = (lam : d.N) * ∏ k : Fin 6, ((μ k : NumberField.RingOfIntegers d.N) : d.N) ^ (-b k) := by
            rw [← h1]
    have hιlamδ_int : IsIntegral ℤ (d.ι (lam : d.N) * δ) := by
      rw [hιlamδ_eq]
      exact lam.2.mul hprod_inv_int
    have hnorm_ι : Algebra.norm ℚ (d.ι (lam : d.N)) = Algebra.norm ℚ (lam : d.N) :=
      Algebra.norm_eq_of_algEquiv (d.ι.restrictScalars ℚ) (lam : d.N)
    have hstep := h_embed_denom φ δ (d.ι (lam : d.N)) hιlam_ne hιlam_int hιlamδ_int
    rw [hnorm_ι, hdegN] at hstep
    have hnorm_cast : (|Algebra.norm ℚ (lam : d.N)| : ℝ) = 848569 := by exact_mod_cast hlam_norm
    rw [hnorm_cast] at hstep
    have hdeg_cast : ((20 : ℕ) : ℝ) = 20 := by norm_num
    rw [hdeg_cast] at hstep
    linarith only [hstep, hδ_h_num, hlog848]
  let raw0 : d.L := d.c₀ * (d.φ₂ δ / d.φ₁ δ)
  let rawk : Fin 6 → d.L := fun k =>
    d.φ₂ ((μ k : NumberField.RingOfIntegers d.N) : d.N) /
      d.φ₁ ((μ k : NumberField.RingOfIntegers d.N) : d.N)
  let α : Fin 7 → d.L := Fin.cons
    (if 0 < d.ιL raw0 then raw0 else -raw0)
    (fun k => if 0 < d.ιL (rawk k) then rawk k else -(rawk k))
  let b' : Fin 7 → ℤ := Fin.cons 1 b
  have hc₀_ne : d.c₀ ≠ 0 := by
    intro h0; rw [h0, map_zero] at hc₀_pos; exact lt_irrefl 0 hc₀_pos
  have hraw0_ne : d.ιL raw0 ≠ 0 := by
    have h1 : d.φ₂ δ ≠ 0 := (map_ne_zero d.φ₂).mpr hδ_ne
    have h2 : d.φ₁ δ ≠ 0 := (map_ne_zero d.φ₁).mpr hδ_ne
    exact (map_ne_zero d.ιL).mpr (mul_ne_zero hc₀_ne (div_ne_zero h1 h2))
  have hμ_coe_ne : ∀ k : Fin 6, ((μ k : NumberField.RingOfIntegers d.N) : d.N) ≠ 0 := fun k h0 =>
    (μ k).ne_zero (Subtype.ext h0)
  have hrawk_ne : ∀ k : Fin 6, d.ιL (rawk k) ≠ 0 := fun k =>
    (map_ne_zero d.ιL).mpr (div_ne_zero ((map_ne_zero d.φ₂).mpr (hμ_coe_ne k))
      ((map_ne_zero d.φ₁).mpr (hμ_coe_ne k)))
  have hα0_val : d.ιL (α 0) = |d.ιL raw0| := by
    simp only [α, Fin.cons_zero]
    split_ifs with h
    · exact (abs_of_pos h).symm
    · rw [map_neg]
      exact (abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hraw0_ne)).symm
  have hαk_val : ∀ k : Fin 6, d.ιL (α k.succ) = |d.ιL (rawk k)| := by
    intro k
    simp only [α, Fin.cons_succ]
    split_ifs with h
    · exact (abs_of_pos h).symm
    · rw [map_neg]
      exact (abs_of_neg (lt_of_le_of_ne (not_lt.mp h) (hrawk_ne k))).symm
  have hα_pos : ∀ j : Fin 7, 0 < d.ιL (α j) := by
    intro j
    refine Fin.cases ?_ ?_ j
    · rw [hα0_val]; exact abs_pos.mpr hraw0_ne
    · intro k; rw [hαk_val k]; exact abs_pos.mpr (hrawk_ne k)
  have hΛ_eq : ∑ j : Fin 7, (b' j : ℝ) * Real.log (d.ιL (α j)) =
      2 * Real.log (d.ιL (d.φ₂ (lam : d.N)) / d.ιL (d.φ₁ (lam : d.N))) := by
    rw [Fin.sum_univ_succ]
    simp only [b', Fin.cons_zero, Fin.cons_succ, Int.cast_one, one_mul, hα0_val, hαk_val]
    have hprod_eq : (d.ιL (d.φ₂ (lam : d.N)) / d.ιL (d.φ₁ (lam : d.N))) ^ 2 =
        |d.ιL raw0| * ∏ k : Fin 6, |d.ιL (rawk k)| ^ (b k) := by
      have hL_eq : d.c₀ * (d.φ₂ ((lam : d.N) / d.ι (lam : d.N)) /
          d.φ₁ ((lam : d.N) / d.ι (lam : d.N))) =
          raw0 * ∏ k : Fin 6, (rawk k) ^ (b k) := by
        rw [hδ_eq, map_mul, map_mul, map_prod, map_prod]
        simp only [map_zpow₀, raw0, rawk]
        have hdiv_prod : (∏ x : Fin 6,
            d.φ₂ ((μ x : NumberField.RingOfIntegers d.N) : d.N) ^ (b x)) /
            (∏ x : Fin 6, d.φ₁ ((μ x : NumberField.RingOfIntegers d.N) : d.N) ^ (b x)) =
            ∏ x : Fin 6, (d.φ₂ ((μ x : NumberField.RingOfIntegers d.N) : d.N) /
              d.φ₁ ((μ x : NumberField.RingOfIntegers d.N) : d.N)) ^ (b x) := by
          rw [← Finset.prod_div_distrib]
          exact Finset.prod_congr rfl fun x _ => (div_zpow _ _ _).symm
        calc d.c₀ * ((d.φ₂ δ * ∏ x : Fin 6,
            d.φ₂ ((μ x : NumberField.RingOfIntegers d.N) : d.N) ^ (b x)) /
              (d.φ₁ δ * ∏ x : Fin 6, d.φ₁ ((μ x : NumberField.RingOfIntegers d.N) : d.N) ^ (b x)))
            = d.c₀ * (d.φ₂ δ / d.φ₁ δ) *
              ((∏ x : Fin 6, d.φ₂ ((μ x : NumberField.RingOfIntegers d.N) : d.N) ^ (b x)) /
               (∏ x : Fin 6, d.φ₁ ((μ x : NumberField.RingOfIntegers d.N) : d.N) ^ (b x))) := by
                 ring
          _ = d.c₀ * (d.φ₂ δ / d.φ₁ δ) *
              ∏ x : Fin 6, (d.φ₂ ((μ x : NumberField.RingOfIntegers d.N) : d.N) /
                d.φ₁ ((μ x : NumberField.RingOfIntegers d.N) : d.N)) ^ (b x) := by rw [hdiv_prod]
      have hreal := hratio.symm
      rw [hL_eq, map_mul, map_prod] at hreal
      simp only [map_zpow₀] at hreal
      have hpos_lhs : 0 < (d.ιL (d.φ₂ (lam : d.N)) / d.ιL (d.φ₁ (lam : d.N))) ^ 2 :=
        sq_pos_of_pos (div_pos hlam_p2 hlam_p1)
      rw [← abs_of_pos hpos_lhs, hreal, abs_mul, Finset.abs_prod]
      congr 1
      exact Finset.prod_congr rfl fun k _ => abs_zpow _ _
    have hlog_lhs : Real.log ((d.ιL (d.φ₂ (lam : d.N)) / d.ιL (d.φ₁ (lam : d.N))) ^ 2) =
        2 * Real.log (d.ιL (d.φ₂ (lam : d.N)) / d.ιL (d.φ₁ (lam : d.N))) := by
      rw [Real.log_pow]; norm_num
    rw [← hlog_lhs, hprod_eq,
      Real.log_mul (abs_pos.mpr hraw0_ne).ne'
        (Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (abs_pos.mpr (hrawk_ne k)).ne'),
      Real.log_prod (fun k _ => zpow_ne_zero _ (abs_pos.mpr (hrawk_ne k)).ne')]
    congr 1
    exact Finset.sum_congr rfl fun k _ => (Real.log_zpow _ _).symm
  let B : ℝ := 2610 * (Real.log (u : ℝ) + 4)
  have hB1 : 1 ≤ B := by simp only [B]; linarith only [hlog_u_pos]
  have hB_all : ∀ j : Fin 7, |(b' j : ℝ)| ≤ B := by
    intro j
    refine Fin.cases ?_ ?_ j
    · simp only [b', Fin.cons_zero, Int.cast_one, abs_one]; exact hB1
    · intro k
      simp only [b', Fin.cons_succ]
      have hsq6 : Real.sqrt 6 ≤ 5 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hcoef : 4 * (6 * Real.sqrt 6 * ((4 : ℝ) / 3) ^ ((15 : ℝ) / 2) / (20 *
          ((1 : ℝ) / 100))) ≤ 2610 := by
        have h1 : 6 * Real.sqrt 6 * ((4 : ℝ) / 3) ^ ((15 : ℝ) / 2) ≤ 6 * (5 / 2) * (87 / 10) := by
          gcongr
        have h2 : (20 : ℝ) * ((1 : ℝ) / 100) = 1 / 5 := by norm_num
        rw [h2]
        linarith only [h1]
      have hbk := hb_bound k
      have hmul : 4 * (6 * Real.sqrt 6 * ((4 : ℝ) / 3) ^ ((15 : ℝ) / 2) / (20 * ((1 : ℝ) / 100))) *
          (Real.log (u : ℝ) + 3) + 1 ≤ 2610 * (Real.log (u : ℝ) + 3) + 1 := by
        nlinarith only [hcoef, hM_pos]
      simp only [B]
      linarith only [hbk, hmul]
  let D : ℝ := (Module.finrank ℚ d.L : ℝ)
  have hD_lo_r : (20 : ℝ) ≤ D := by dsimp only [D]; exact_mod_cast hD_lo
  have hD_hi_r : D ≤ 120 := by dsimp only [D]; exact_mod_cast hD_hi
  let A : Fin 7 → ℝ := Fin.cons (D * (7 * (10 : ℝ) ^ 38))
    (fun k => 2 * D * absLogHeight ((μ k : NumberField.RingOfIntegers d.N) : d.N))
  have hα0_h : absLogHeight (α 0) ≤ 7 * (10 : ℝ) ^ 38 := by
    have heq0 : absLogHeight (α 0) = absLogHeight raw0 := by
      simp only [α, Fin.cons_zero]
      split_ifs
      · rfl
      · exact h_absLogHeight_neg raw0
    rw [heq0]
    have hm1 := h_absLogHeight_mul_le d.c₀ (d.φ₂ δ * (d.φ₁ δ)⁻¹)
    have hm2 := h_absLogHeight_mul_le (d.φ₂ δ) ((d.φ₁ δ)⁻¹)
    have hinv1 := h_absLogHeight_inv (d.φ₁ δ)
    have hraw0_eq : raw0 = d.c₀ * (d.φ₂ δ * (d.φ₁ δ)⁻¹) := by simp only [raw0, div_eq_mul_inv]
    rw [hraw0_eq]
    have h2 := hδ_emb_h d.φ₂
    have h3 := hδ_emb_h d.φ₁
    linarith only [hm1, hm2, hinv1, hc₀_h, h2, h3]
  have hαk_h : ∀ k : Fin 6,
      absLogHeight (α k.succ) ≤ 2 * absLogHeight ((μ k : NumberField.RingOfIntegers d.N) : d.N) :=
        by
    intro k
    have heqk : absLogHeight (α k.succ) = absLogHeight (rawk k) := by
      simp only [α, Fin.cons_succ]
      split_ifs
      · rfl
      · exact h_absLogHeight_neg (rawk k)
    rw [heqk]
    have hm := h_absLogHeight_mul_le (d.φ₂ ((μ k : NumberField.RingOfIntegers d.N) : d.N))
      ((d.φ₁ ((μ k : NumberField.RingOfIntegers d.N) : d.N))⁻¹)
    have hinv1 := h_absLogHeight_inv (d.φ₁ ((μ k : NumberField.RingOfIntegers d.N) : d.N))
    have hrawk_eq : rawk k = d.φ₂ ((μ k : NumberField.RingOfIntegers d.N) : d.N) *
        (d.φ₁ ((μ k : NumberField.RingOfIntegers d.N) : d.N))⁻¹ := by
      simp only [rawk, div_eq_mul_inv]
    rw [hrawk_eq]
    have he2 := hμ_emb_h d.φ₂ k
    have he1 := hμ_emb_h d.φ₁ k
    linarith only [hm, hinv1, he2, he1]
  have hA_h : ∀ j : Fin 7, (Module.finrank ℚ d.L : ℝ) * absLogHeight (α j) ≤ A j := by
    intro j
    refine Fin.cases ?_ ?_ j
    · simp only [A, Fin.cons_zero]
      exact mul_le_mul_of_nonneg_left hα0_h (by linarith only [hD_lo_r])
    · intro k
      simp only [A, Fin.cons_succ]
      calc D * absLogHeight (α k.succ)
          ≤ D * (2 * absLogHeight ((μ k : NumberField.RingOfIntegers d.N) : d.N)) :=
            mul_le_mul_of_nonneg_left (hαk_h k) (by linarith only [hD_lo_r])
        _ = 2 * D * absLogHeight ((μ k : NumberField.RingOfIntegers d.N) : d.N) := by ring
  have hA_log : ∀ j : Fin 7, |Real.log (d.ιL (α j))| ≤ A j := by
    intro j
    refine Fin.cases ?_ ?_ j
    · let vL : NumberField.InfinitePlace d.L :=
        NumberField.InfinitePlace.mk (Complex.ofRealHom.comp d.ιL)
      have hvL : vL (α 0) = d.ιL (α 0) := by
        rw [NumberField.InfinitePlace.apply, RingHom.comp_apply, Complex.ofRealHom_eq_coe,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hα_pos 0)]
      have hα0_ne : α 0 ≠ 0 := by
        intro h0; have := hα_pos 0; rw [h0, map_zero] at this; exact lt_irrefl 0 this
      rw [← hvL]
      exact (h_abs_log_inf_le vL (α 0) hα0_ne).trans (hA_h 0)
    · intro k
      simp only [A, Fin.cons_succ, hαk_val k, rawk, map_div₀, abs_div]
      let v₁ : NumberField.InfinitePlace d.N :=
        NumberField.InfinitePlace.mk (Complex.ofRealHom.comp (d.ιL.comp d.φ₁))
      let v₂ : NumberField.InfinitePlace d.N :=
        NumberField.InfinitePlace.mk (Complex.ofRealHom.comp (d.ιL.comp d.φ₂))
      have hv₁ : v₁ ((μ k : NumberField.RingOfIntegers d.N) : d.N) =
          |d.ιL (d.φ₁ ((μ k : NumberField.RingOfIntegers d.N) : d.N))| := by
        rw [NumberField.InfinitePlace.apply, RingHom.comp_apply, RingHom.comp_apply,
          Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs]
      have hv₂ : v₂ ((μ k : NumberField.RingOfIntegers d.N) : d.N) =
          |d.ιL (d.φ₂ ((μ k : NumberField.RingOfIntegers d.N) : d.N))| := by
        rw [NumberField.InfinitePlace.apply, RingHom.comp_apply, RingHom.comp_apply,
          Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs]
      have hne1 : |d.ιL (d.φ₁ ((μ k : NumberField.RingOfIntegers d.N) : d.N))| ≠ 0 :=
        abs_ne_zero.mpr ((map_ne_zero d.ιL).mpr ((map_ne_zero d.φ₁).mpr (hμ_coe_ne k)))
      have hne2 : |d.ιL (d.φ₂ ((μ k : NumberField.RingOfIntegers d.N) : d.N))| ≠ 0 :=
        abs_ne_zero.mpr ((map_ne_zero d.ιL).mpr ((map_ne_zero d.φ₂).mpr (hμ_coe_ne k)))
      rw [Real.log_div hne2 hne1, ← hv₁, ← hv₂]
      have h1 := h_abs_log_inf_le v₁ ((μ k : NumberField.RingOfIntegers d.N) : d.N) (hμ_coe_ne k)
      have h2 := h_abs_log_inf_le v₂ ((μ k : NumberField.RingOfIntegers d.N) : d.N) (hμ_coe_ne k)
      rw [hdegN] at h1 h2
      have h20 : ((20 : ℕ) : ℝ) = 20 := by norm_num
      rw [h20] at h1 h2
      have htri : |Real.log (v₂ ((μ k : NumberField.RingOfIntegers d.N) : d.N)) -
          Real.log (v₁ ((μ k : NumberField.RingOfIntegers d.N) : d.N))| ≤
          |Real.log (v₂ ((μ k : NumberField.RingOfIntegers d.N) : d.N))| +
          |Real.log (v₁ ((μ k : NumberField.RingOfIntegers d.N) : d.N))| :=
        abs_sub _ _
      have hhk_nn : 0 ≤ absLogHeight ((μ k : NumberField.RingOfIntegers d.N) : d.N) :=
        le_trans (by norm_num) (hμ_ge k)
      nlinarith only [h1, h2, htri, hD_lo_r, hhk_nn]
  have hA_min : ∀ j : Fin 7, (16 : ℝ) / 100 ≤ A j := by
    intro j
    refine Fin.cases ?_ ?_ j
    · simp only [A, Fin.cons_zero]; nlinarith only [hD_lo_r]
    · intro k; simp only [A, Fin.cons_succ]; nlinarith only [hD_lo_r, hμ_ge k]
  have hΛ_ne : ∑ j : Fin 7, (b' j : ℝ) * Real.log (d.ιL (α j)) ≠ 0 := by
    rw [hΛ_eq]; exact hΛ_pos.ne'
  have hmat := h_matveev d.L d.ιL 7 (by norm_num) α hα_pos b' hΛ_ne
    B hB1 hB_all A hA_h hA_log hA_min
  rw [hΛ_eq, abs_of_pos hΛ_pos] at hmat
  have h7cast : ((7 : ℕ) : ℝ) = 7 := by norm_num
  rw [h7cast] at hmat
  have hlogΛ_lt : Real.log (2 * Real.log (d.ιL (d.φ₂ (lam : d.N)) / d.ιL (d.φ₁ (lam : d.N)))) <
      Real.log 6 - Real.log (u : ℝ) := by
    rw [← Real.log_div (by norm_num) hu_pos.ne']
    exact Real.log_lt_log hΛ_pos hΛ_lt
  have hC_bound : (14 / 10 : ℝ) * (30 : ℝ) ^ (7 + 3) * (7 : ℝ) ^ ((9 : ℝ) / 2) *
      D ^ 2 * (1 + Real.log D) * (∏ j : Fin 7, A j) ≤ 2 * (10 : ℝ) ^ 108 := by
    have h7pow : (7 : ℝ) ^ ((9 : ℝ) / 2) ≤ 6353 := by
      rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (2 : ℕ) ≠ 0 by norm_num)]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
        show ((9 : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have hlogD : 1 + Real.log D ≤ 120 := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < D by linarith only [hD_lo_r])
      linarith only [h1, hD_hi_r]
    have hprodA : ∏ j : Fin 7, A j ≤ (120 * (7 * (10 : ℝ) ^ 38)) * (240 : ℝ) ^ 6 * (10 : ℝ) ^ 28 :=
        by
      rw [Fin.prod_univ_succ]
      simp only [A, Fin.cons_zero, Fin.cons_succ]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have h1 : D * (7 * (10 : ℝ) ^ 38) ≤ 120 * (7 * (10 : ℝ) ^ 38) := by nlinarith only [hD_hi_r]
      have h2 : (2 * D) ^ 6 ≤ (240 : ℝ) ^ 6 :=
        pow_le_pow_left₀ (by linarith only [hD_lo_r]) (by linarith only [hD_hi_r]) 6
      have h3 : (2 * D) ^ 6 * ∏ k : Fin 6,
          absLogHeight ((μ k : NumberField.RingOfIntegers d.N) : d.N) ≤
          (240 : ℝ) ^ 6 * (10 : ℝ) ^ 28 :=
        mul_le_mul h2 hμ_prod_bound
          (Finset.prod_nonneg (fun k _ => le_trans (by norm_num) (hμ_ge k))) (by positivity)
      calc D * (7 * (10 : ℝ) ^ 38) *
            ((2 * D) ^ 6 * ∏ k : Fin 6, absLogHeight ((μ k : NumberField.RingOfIntegers d.N) : d.N))
          ≤ (120 * (7 * (10 : ℝ) ^ 38)) * ((240 : ℝ) ^ 6 * (10 : ℝ) ^ 28) :=
            mul_le_mul h1 h3 (by
              refine mul_nonneg (pow_nonneg (by linarith only [hD_lo_r]) 6)
                (Finset.prod_nonneg (fun k _ => le_trans (by norm_num) (hμ_ge k))))
              (by positivity)
        _ = (120 * (7 * (10 : ℝ) ^ 38)) * (240 : ℝ) ^ 6 * (10 : ℝ) ^ 28 := by ring
    have hD2 : D ^ 2 ≤ 120 ^ 2 := pow_le_pow_left₀ (by linarith only [hD_lo_r]) hD_hi_r 2
    have hlogD_nn : 0 ≤ 1 + Real.log D := by
      have h1 : 0 ≤ Real.log D := Real.log_nonneg (by linarith only [hD_lo_r])
      linarith only [h1]
    have hprodA_nn : 0 ≤ ∏ j : Fin 7, A j :=
      Finset.prod_nonneg (fun j _ => le_trans (by norm_num) (hA_min j))
    have hstep1 : (14 / 10 : ℝ) * (30 : ℝ) ^ (7 + 3) * (7 : ℝ) ^ ((9 : ℝ) / 2) *
        D ^ 2 * (1 + Real.log D) * (∏ j : Fin 7, A j) ≤
        (14 / 10 : ℝ) * (30 : ℝ) ^ (7 + 3) * 6353 * 120 ^ 2 * 120 *
          ((120 * (7 * (10 : ℝ) ^ 38)) * (240 : ℝ) ^ 6 * (10 : ℝ) ^ 28) := by
      gcongr
    have hstep2 : (14 / 10 : ℝ) * (30 : ℝ) ^ (7 + 3) * 6353 * 120 ^ 2 * 120 *
        ((120 * (7 * (10 : ℝ) ^ 38)) * (240 : ℝ) ^ 6 * (10 : ℝ) ^ 28) ≤
        2 * (10 : ℝ) ^ 108 := by norm_num
    exact hstep1.trans hstep2
  have h1logB_nn : 0 ≤ 1 + Real.log B := by
    have h1 : 0 ≤ Real.log B := Real.log_nonneg hB1
    linarith only [h1]
  have hmain : Real.log (u : ℝ) - Real.log 6 < 2 * (10 : ℝ) ^ 108 * (1 + Real.log B) := by
    have hrearr : -(14 / 10 : ℝ) * (30 : ℝ) ^ (7 + 3) * (7 : ℝ) ^ ((9 : ℝ) / 2) *
        D ^ 2 * (1 + Real.log D) * (1 + Real.log B) * (∏ j : Fin 7, A j) =
        -((14 / 10 : ℝ) * (30 : ℝ) ^ (7 + 3) * (7 : ℝ) ^ ((9 : ℝ) / 2) *
          D ^ 2 * (1 + Real.log D) * (∏ j : Fin 7, A j)) * (1 + Real.log B) := by ring
    change -(14 / 10 : ℝ) * (30 : ℝ) ^ (7 + 3) * (7 : ℝ) ^ ((9 : ℝ) / 2) *
        D ^ 2 * (1 + Real.log D) * (1 + Real.log B) * (∏ j : Fin 7, A j) < _ at hmat
    rw [hrearr] at hmat
    have hlt := hmat.trans hlogΛ_lt
    have hmul := mul_le_mul_of_nonneg_right hC_bound h1logB_nn
    linarith only [hlt, hmul]
  by_contra hgt
  push Not at hgt
  set x : ℝ := Real.log (u : ℝ)
  have hx_pos : 0 < x := lt_trans (by positivity) hgt
  have hB_lt : B ≤ 5220 * x := by
    have h4 : (4 : ℝ) ≤ x := by linarith only [hgt, show (4 : ℝ) ≤ (10 : ℝ) ^ 120 by norm_num]
    dsimp only [B]
    linarith only [h4]
  have hlogB_le : 1 + Real.log B ≤ 6300 * (x / (10 : ℝ) ^ 120) := by
    have hsplit : 5220 * x = (5220 : ℝ) * ((10 : ℝ) ^ 120 * (x / (10 : ℝ) ^ 120)) := by
      field_simp [show ((10 : ℝ) ^ 120) ≠ 0 by positivity]
    have h1 : Real.log B ≤ Real.log 5220 + ((120 : ℕ) : ℝ) * Real.log 10 +
        Real.log (x / (10 : ℝ) ^ 120) := by
      calc Real.log B ≤ Real.log (5220 * x) :=
            Real.log_le_log (lt_of_lt_of_le zero_lt_one hB1) hB_lt
        _ = Real.log ((5220 : ℝ) * ((10 : ℝ) ^ 120 * (x / (10 : ℝ) ^ 120))) := by rw [hsplit]
        _ = Real.log 5220 + Real.log ((10 : ℝ) ^ 120 * (x / (10 : ℝ) ^ 120)) :=
            Real.log_mul (by norm_num) (by positivity)
        _ = Real.log 5220 + (Real.log ((10 : ℝ) ^ 120) + Real.log (x / (10 : ℝ) ^ 120)) := by
            rw [Real.log_mul (by positivity) (by positivity)]
        _ = Real.log 5220 + ((120 : ℕ) : ℝ) * Real.log 10 + Real.log (x / (10 : ℝ) ^ 120) := by
            rw [Real.log_pow]; ring
    have hl5220 : Real.log (5220 : ℝ) ≤ 5219 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5220 by norm_num)
      linarith only [h]
    have hl10 : Real.log (10 : ℝ) ≤ 9 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num)
      linarith only [h]
    have hlt_t : Real.log (x / (10 : ℝ) ^ 120) ≤ x / (10 : ℝ) ^ 120 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have ht_gt1 : 1 < x / (10 : ℝ) ^ 120 := (one_lt_div (by positivity)).mpr hgt
    have hcast120 : ((120 : ℕ) : ℝ) = 120 := by norm_num
    rw [hcast120] at h1
    linarith only [h1, hl5220, hl10, hlt_t, ht_gt1]
  have hlog6 : Real.log (6 : ℝ) ≤ 5 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
    linarith only [h]
  have hfinal : x - 5 < 2 * (10 : ℝ) ^ 108 * (6300 * (x / (10 : ℝ) ^ 120)) := by
    have h2 : 2 * (10 : ℝ) ^ 108 * (1 + Real.log B) ≤
        2 * (10 : ℝ) ^ 108 * (6300 * (x / (10 : ℝ) ^ 120)) :=
      mul_le_mul_of_nonneg_left hlogB_le (by positivity)
    linarith only [hmain, hlog6, h2]
  have hsmall : 2 * (10 : ℝ) ^ 108 * (6300 * (x / (10 : ℝ) ^ 120)) ≤ (1 / 2 : ℝ) * x := by
    have hcoef : 2 * (10 : ℝ) ^ 108 * 6300 / (10 : ℝ) ^ 120 ≤ (1 / 2 : ℝ) := by norm_num
    have heq_rhs : 2 * (10 : ℝ) ^ 108 * (6300 * (x / (10 : ℝ) ^ 120)) =
        (2 * (10 : ℝ) ^ 108 * 6300 / (10 : ℝ) ^ 120) * x := by ring
    rw [heq_rhs]
    exact mul_le_mul_of_nonneg_right hcoef hx_pos.le
  linarith only [hfinal, hsmall, hgt, show (10 : ℝ) < (10 : ℝ) ^ 120 by norm_num]

end SingmastersConjecture
