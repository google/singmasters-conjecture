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
public import SingmastersConjecture.FourFive.Baker.FieldPairN.Defs

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 2000000 in
-- Ported monolithic proof from LEMMA proof graph.
theorem f45_roots_signature_and_enclosures [Fact (Irreducible (polyGs45 ℚ))] :
    NumberField.InfinitePlace.nrRealPlaces F45 = 2 ∧
    NumberField.InfinitePlace.nrComplexPlaces F45 = 4 ∧
    (∃ s₁ s₂ : ℝ,
      (polyGs45 ℝ).IsRoot s₁ ∧
      (polyGs45 ℝ).IsRoot s₂ ∧
      (3359 : ℝ) / 1000 < s₁ ∧ s₁ < (3360 : ℝ) / 1000 ∧
      -(1207 : ℝ) / 1000 < s₂ ∧ s₂ < -(1206 : ℝ) / 1000 ∧
      (∀ s : ℝ, (polyGs45 ℝ).IsRoot s → s = s₁ ∨ s = s₂) ∧
      (634 : ℝ) / 10000 < Polynomial.aeval s₁ p45Poly - s₁ ^ 2 / 4 ∧
      Polynomial.aeval s₁ p45Poly - s₁ ^ 2 / 4 < (646 : ℝ) / 10000 ∧
      (4316 : ℝ) / 10000 < Polynomial.aeval s₂ p45Poly - s₂ ^ 2 / 4 ∧
      Polynomial.aeval s₂ p45Poly - s₂ ^ 2 / 4 < (4432 : ℝ) / 10000 ∧
      s₂ ^ 3 + 2 * s₁ * s₂ ^ 2 +
        (2 * s₁ ^ 2 - Polynomial.aeval s₁ p45Poly - 5) * s₂ +
        s₁ * Polynomial.aeval s₁ p45Poly = 0) ∧
    (∀ τ : F45 →+* ℂ,
      ∃ ζ₁ ζ₂ : ℂ,
        (polyF45 ℂ).IsRoot ζ₁ ∧ (polyF45 ℂ).IsRoot ζ₂ ∧
        τ s45 = ζ₁ + ζ₂ ∧ τ p45 = ζ₁ * ζ₂ ∧
        ‖ζ₁‖ < (216 : ℝ) / 100 ∧ ‖ζ₂‖ < (216 : ℝ) / 100 ∧
        (1 : ℝ) / 4 < ‖ζ₁ - ζ₂‖ ^ 2 ∧ ‖ζ₁ - ζ₂‖ ^ 2 < 20) ∧
    (∀ r : ℤ, r ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) →
      Algebra.norm ℚ (alpha45 r) = 625) :=
by
  have hP1 : ∃ (ρ₀ : ℝ) (ρ₁ ρ₃ : ℂ), 0 < ρ₁.im ∧ 0 < ρ₃.im ∧ ρ₁ ≠ ρ₃ ∧
      polyF45 ℂ =
        (Polynomial.X - Polynomial.C (ρ₀ : ℂ)) *
        (Polynomial.X - Polynomial.C ρ₁) *
        (Polynomial.X - Polynomial.C (starRingEnd ℂ ρ₁)) *
        (Polynomial.X - Polynomial.C ρ₃) *
        (Polynomial.X - Polynomial.C (starRingEnd ℂ ρ₃)) := by
    classical
    have hF_C_monic : (polyF45 ℂ).Monic := by
      have h1 : polyF45 ℂ = Polynomial.X ^ 5 +
          (-(5 : Polynomial ℂ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5) := by
        simp only [polyF45]; ring
      rw [h1]
      exact Polynomial.monic_X_pow_add (by compute_degree!)
    have hF_C_deg : (polyF45 ℂ).natDegree = 5 := by
      simp only [polyF45]; compute_degree!
    have hF_C_ne : polyF45 ℂ ≠ 0 := hF_C_monic.ne_zero
    have hF_C_sep : (polyF45 ℂ).Separable := by
      have hderiv : Polynomial.derivative (polyF45 ℂ) =
          5 * Polynomial.X ^ 4 - 15 * Polynomial.X ^ 2 + 4 := by
        simp only [polyF45, Polynomial.derivative_add, Polynomial.derivative_sub,
          Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
          Polynomial.derivative_ofNat, Polynomial.C_eq_natCast]
        norm_num
        ring
      let cInv : Polynomial ℂ := Polynomial.C ((2867578 : ℂ)⁻¹)
      let aF : Polynomial ℂ := cInv *
        ((1022 * Polynomial.X - 1125) *
          (98 * (-5) - (70 * Polynomial.X + 125) * (-5 * Polynomial.X)) -
          154541 * (-5 * Polynomial.X))
      let bF : Polynomial ℂ := cInv *
        ((1022 * Polynomial.X - 1125) *
          (98 * Polynomial.X - (70 * Polynomial.X + 125) * (Polynomial.X ^ 2 - 2)) -
          154541 * (Polynomial.X ^ 2 - 2))
      refine ⟨aF, bF, ?_⟩
      have hc : cInv * (2867578 : Polynomial ℂ) = 1 := by
        change Polynomial.C ((2867578 : ℂ)⁻¹) * Polynomial.C (2867578 : ℂ) = 1
        rw [← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
      have hpoly :
          ((1022 * Polynomial.X - 1125) *
            (98 * (-5) - (70 * Polynomial.X + 125) * (-5 * Polynomial.X)) -
            154541 * (-5 * Polynomial.X)) * polyF45 ℂ +
          ((1022 * Polynomial.X - 1125) *
            (98 * Polynomial.X - (70 * Polynomial.X + 125) * (Polynomial.X ^ 2 - 2)) -
            154541 * (Polynomial.X ^ 2 - 2)) * Polynomial.derivative (polyF45 ℂ) =
          (2867578 : Polynomial ℂ) := by
        rw [hderiv]
        simp only [polyF45]
        ring
      calc aF * polyF45 ℂ + bF * Polynomial.derivative (polyF45 ℂ)
          = cInv * (((1022 * Polynomial.X - 1125) *
              (98 * (-5) - (70 * Polynomial.X + 125) * (-5 * Polynomial.X)) -
              154541 * (-5 * Polynomial.X)) * polyF45 ℂ +
            ((1022 * Polynomial.X - 1125) *
              (98 * Polynomial.X - (70 * Polynomial.X + 125) * (Polynomial.X ^ 2 - 2)) -
              154541 * (Polynomial.X ^ 2 - 2)) * Polynomial.derivative (polyF45 ℂ)) := by
            dsimp only [aF, bF]; ring
        _ = cInv * (2867578 : Polynomial ℂ) := by rw [hpoly]
        _ = 1 := hc
    have hF_C_nodup : (polyF45 ℂ).roots.Nodup := Polynomial.nodup_roots hF_C_sep
    have hF_C_roots_card : (polyF45 ℂ).roots.card = 5 := by
      have hsp := IsAlgClosed.splits (polyF45 ℂ)
      have hc := hsp.natDegree_eq_card_roots
      omega
    have hF_C_prod_m : ((polyF45 ℂ).roots.map (fun a => Polynomial.X - Polynomial.C a)).prod =
        polyF45 ℂ :=
      Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hF_C_monic (by omega)
    let S : Finset ℂ := (polyF45 ℂ).roots.toFinset
    have hS_card : S.card = 5 := by
      dsimp only [S]
      rw [Multiset.toFinset_card_of_nodup hF_C_nodup, hF_C_roots_card]
    have hS_mem : ∀ z : ℂ, z ∈ S ↔ (polyF45 ℂ).IsRoot z := by
      intro z
      simp only [S, Multiset.mem_toFinset, Polynomial.mem_roots hF_C_ne]
    have hS_prod : ∏ a ∈ S, (Polynomial.X - Polynomial.C a) = polyF45 ℂ := by
      dsimp only [S, Finset.prod]
      rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hF_C_nodup]
      exact hF_C_prod_m
    have hF_R_eval : ∀ x : ℝ, (polyF45 ℝ).eval x = x * (x ^ 2 - 1) * (x ^ 2 - 4) + 5 := by
      intro x
      simp only [polyF45, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
      ring
    have hF_R_pos_ge_m2 : ∀ x : ℝ, -2 ≤ x → 0 < (polyF45 ℝ).eval x := by
      intro x hx
      rw [hF_R_eval]
      by_cases h2 : 2 ≤ x
      · have hx2 : 4 ≤ x ^ 2 := by nlinarith only [h2]
        have h1 : 0 ≤ (x ^ 2 - 1) * (x ^ 2 - 4) := by nlinarith only [hx2]
        nlinarith only [h2, h1]
      · push Not at h2
        by_cases h1 : 1 ≤ x
        · have hx2_lo : 1 ≤ x ^ 2 := by nlinarith only [h1]
          have hx2_hi : x ^ 2 ≤ 4 := by nlinarith only [h1, h2]
          have hsq : (x ^ 2 - 1) * (4 - x ^ 2) ≤ 9 / 4 := by
            have : 0 ≤ (x ^ 2 - 5 / 2) ^ 2 := sq_nonneg _
            nlinarith only [this]
          have hnn : 0 ≤ (x ^ 2 - 1) * (4 - x ^ 2) := by nlinarith only [hx2_lo, hx2_hi]
          have hprod : x * ((x ^ 2 - 1) * (4 - x ^ 2)) ≤ 2 * (9 / 4) := by
            nlinarith only [h1, h2, hsq, hnn]
          linarith only [hprod,
            show x * (x ^ 2 - 1) * (x ^ 2 - 4) = -(x * ((x ^ 2 - 1) * (4 - x ^ 2))) by ring]
        · push Not at h1
          by_cases h0 : 0 ≤ x
          · have hx2 : x ^ 2 ≤ 1 := by nlinarith only [h0, h1]
            have hnn : 0 ≤ (x ^ 2 - 1) * (x ^ 2 - 4) := by nlinarith only [hx2]
            nlinarith only [h0, hnn]
          · push Not at h0
            by_cases hm1 : -1 ≤ x
            · set y := -x
              have hy0 : 0 < y := by linarith only [h0]
              have hy1 : y ≤ 1 := by linarith only [hm1]
              have h1y : 0 ≤ 1 - y ^ 2 := by nlinarith only [hy0, hy1]
              have h4y : 0 ≤ 4 - y ^ 2 := by nlinarith only [hy0, hy1]
              have h14 : (1 - y ^ 2) * (4 - y ^ 2) ≤ 4 := by nlinarith only [hy0, hy1, h1y, h4y]
              have hprod : y * ((1 - y ^ 2) * (4 - y ^ 2)) ≤ 4 := by
                nlinarith only [hy0, hy1, h1y, h4y, h14]
              have heq : x * (x ^ 2 - 1) * (x ^ 2 - 4) = -(y * ((1 - y ^ 2) * (4 - y ^ 2))) := by
                dsimp only [y]; ring
              linarith only [hprod, heq]
            · push Not at hm1
              set y := -x
              have hy1 : 1 < y := by linarith only [hm1]
              have hy2 : y ≤ 2 := by linarith only [hx]
              have hy2_lo : 1 ≤ y ^ 2 := by nlinarith only [hy1]
              have hy2_hi : y ^ 2 ≤ 4 := by nlinarith only [hy1, hy2]
              have hnn : 0 ≤ (y ^ 2 - 1) * (4 - y ^ 2) := by nlinarith only [hy2_lo, hy2_hi]
              have heq : x * (x ^ 2 - 1) * (x ^ 2 - 4) = y * ((y ^ 2 - 1) * (4 - y ^ 2)) := by
                dsimp only [y]; ring
              nlinarith only [hy1, hnn, heq]
    have hF_R_strictMono : ∀ a b : ℝ, a < b → b ≤ -2 →
        (polyF45 ℝ).eval a < (polyF45 ℝ).eval b := by
      intro a b hab hb
      rw [hF_R_eval, hF_R_eval]
      have hdiff : (b * (b ^ 2 - 1) * (b ^ 2 - 4) + 5) - (a * (a ^ 2 - 1) * (a ^ 2 - 4) + 5) =
          (b - a) * (b ^ 2 * (b ^ 2 - 4) + a ^ 2 * (a ^ 2 - 4) +
            ((b ^ 2 - 1) * (a ^ 2 - 1) - 1) + b * a * (b ^ 2 + a ^ 2 - 5) + 4) := by ring
      have ha2 : 4 ≤ a ^ 2 := by nlinarith only [hab, hb]
      have hb2 : 4 ≤ b ^ 2 := by nlinarith only [hb]
      have hab4 : 4 ≤ b * a := by nlinarith only [hab, hb]
      have hpos2 : 0 < b ^ 2 * (b ^ 2 - 4) + a ^ 2 * (a ^ 2 - 4) +
          ((b ^ 2 - 1) * (a ^ 2 - 1) - 1) + b * a * (b ^ 2 + a ^ 2 - 5) + 4 := by
        nlinarith only [ha2, hb2, hab4]
      nlinarith only [hab, hdiff, hpos2]
    have hF_R_m3 : (polyF45 ℝ).eval (-3) < 0 := by rw [hF_R_eval]; norm_num
    have hF_R_m2 : 0 < (polyF45 ℝ).eval (-2) := by rw [hF_R_eval]; norm_num
    have hρ0_ex : ∃ ρ₀ ∈ Set.Icc (-3 : ℝ) (-2), (polyF45 ℝ).eval ρ₀ = 0 :=
      intermediate_value_Icc (by norm_num) (polyF45 ℝ).continuous.continuousOn
        ⟨hF_R_m3.le, hF_R_m2.le⟩
    rcases hρ0_ex with ⟨ρ₀, _, hρ0_root⟩
    have hF_R_uniq : ∀ x : ℝ, (polyF45 ℝ).eval x = 0 → x = ρ₀ := by
      intro x hx
      have hx_lt : x < -2 := by
        by_contra hge; push Not at hge; linarith only [hx, hF_R_pos_ge_m2 x hge]
      have hρ0_lt : ρ₀ < -2 := by
        by_contra hge; push Not at hge; linarith only [hρ0_root, hF_R_pos_ge_m2 ρ₀ hge]
      rcases lt_trichotomy x ρ₀ with hlt | heq | hgt
      · linarith only [hx, hρ0_root, hF_R_strictMono x ρ₀ hlt hρ0_lt.le]
      · exact heq
      · linarith only [hx, hρ0_root, hF_R_strictMono ρ₀ x hgt hx_lt.le]
    have hmapF_RC : (polyF45 ℝ).map (algebraMap ℝ ℂ) = polyF45 ℂ := by
      simp only [polyF45, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
    have hF_eval_ofReal : ∀ r : ℝ,
        (polyF45 ℂ).eval (r : ℂ) = Complex.ofReal ((polyF45 ℝ).eval r) := by
      intro r; simp [polyF45]
    have hS_conj : ∀ z : ℂ, z ∈ S ↔ starRingEnd ℂ z ∈ S := by
      intro z
      rw [hS_mem, hS_mem, Polynomial.IsRoot.def, Polynomial.IsRoot.def, ← hmapF_RC,
        Polynomial.eval_map, Polynomial.eval_map, ← Polynomial.aeval_def, ← Polynomial.aeval_def]
      constructor
      · intro h
        rw [Polynomial.aeval_conj, h, map_zero]
      · intro h
        have h' := congrArg (starRingEnd ℂ) h
        rw [Polynomial.aeval_conj, Complex.conj_conj, map_zero] at h'
        exact h'
    let SR : Finset ℂ := S.filter (fun z => z.im = 0)
    let SP : Finset ℂ := S.filter (fun z => 0 < z.im)
    let SM : Finset ℂ := S.filter (fun z => z.im < 0)
    have hSR_eq : SR = {(ρ₀ : ℂ)} := by
      ext z
      simp only [SR, Finset.mem_filter, Finset.mem_singleton, hS_mem, Polynomial.IsRoot.def]
      constructor
      · rintro ⟨hz, him⟩
        have hz_re : (z.re : ℂ) = z := Complex.ext rfl (by simp [him])
        have hrev : (polyF45 ℝ).eval z.re = 0 := by
          apply Complex.ofReal_injective
          rw [← hF_eval_ofReal, hz_re, hz, Complex.ofReal_zero]
        have hre : z.re = ρ₀ := hF_R_uniq z.re hrev
        rw [← hz_re, hre]
      · rintro rfl
        refine ⟨?_, Complex.ofReal_im ρ₀⟩
        rw [hF_eval_ofReal, hρ0_root, Complex.ofReal_zero]
    have hSM_eq : SM = SP.image (starRingEnd ℂ) := by
      ext z
      simp only [SM, SP, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hz, him⟩
        refine ⟨starRingEnd ℂ z, ⟨(hS_conj z).mp hz, ?_⟩, Complex.conj_conj z⟩
        simp only [Complex.conj_im]; linarith only [him]
      · rintro ⟨w, ⟨hw, hwim⟩, rfl⟩
        refine ⟨(hS_conj w).mp hw, ?_⟩
        simp only [Complex.conj_im]; linarith only [hwim]
    have hSM_card : SM.card = SP.card := by
      rw [hSM_eq, Finset.card_image_of_injective _ (RingHom.injective (starRingEnd ℂ))]
    have hS_union : S = SR ∪ (SP ∪ SM) := by
      ext z
      simp only [SR, SP, SM, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hz
        rcases lt_trichotomy z.im 0 with h | h | h
        · exact Or.inr (Or.inr ⟨hz, h⟩)
        · exact Or.inl ⟨hz, h⟩
        · exact Or.inr (Or.inl ⟨hz, h⟩)
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    have hdisj1 : Disjoint SP SM := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      simp only [SP, SM, Finset.mem_filter] at h1 h2
      linarith only [h1.2, h2.2]
    have hdisj2 : Disjoint SR (SP ∪ SM) := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      simp only [SR, SP, SM, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h2 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith only [h1.2, h2]
    have hSP_card : SP.card = 2 := by
      have hc := hS_card
      rw [hS_union, Finset.card_union_of_disjoint hdisj2,
        Finset.card_union_of_disjoint hdisj1, hSR_eq, Finset.card_singleton, hSM_card] at hc
      omega
    rcases Finset.card_eq_two.mp hSP_card with ⟨ρ₁, ρ₃, hρ13_ne, hSP_eq⟩
    have hρ1_im : 0 < ρ₁.im := by
      have hmem : ρ₁ ∈ SP := by rw [hSP_eq]; simp
      exact (Finset.mem_filter.mp hmem).2
    have hρ3_im : 0 < ρ₃.im := by
      have hmem : ρ₃ ∈ SP := by rw [hSP_eq]; simp
      exact (Finset.mem_filter.mp hmem).2
    have hSM_eq2 : SM = {starRingEnd ℂ ρ₁, starRingEnd ℂ ρ₃} := by
      rw [hSM_eq, hSP_eq, Finset.image_insert, Finset.image_singleton]
    have hS_five : S = {(ρ₀ : ℂ), ρ₁, starRingEnd ℂ ρ₁, ρ₃, starRingEnd ℂ ρ₃} := by
      rw [hS_union, hSR_eq, hSP_eq, hSM_eq2]
      ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hne_0_1 : (ρ₀ : ℂ) ≠ ρ₁ := fun h => by
      have := congrArg Complex.im h; simp at this; linarith only [this, hρ1_im]
    have hne_0_1c : (ρ₀ : ℂ) ≠ starRingEnd ℂ ρ₁ := fun h => by
      have := congrArg Complex.im h; simp at this; linarith only [this, hρ1_im]
    have hne_0_3 : (ρ₀ : ℂ) ≠ ρ₃ := fun h => by
      have := congrArg Complex.im h; simp at this; linarith only [this, hρ3_im]
    have hne_0_3c : (ρ₀ : ℂ) ≠ starRingEnd ℂ ρ₃ := fun h => by
      have := congrArg Complex.im h; simp at this; linarith only [this, hρ3_im]
    have hne_1_1c : ρ₁ ≠ starRingEnd ℂ ρ₁ := fun h => by
      have := congrArg Complex.im h; simp at this; linarith only [this, hρ1_im]
    have hne_1_3c : ρ₁ ≠ starRingEnd ℂ ρ₃ := fun h => by
      have := congrArg Complex.im h; simp at this; linarith only [this, hρ1_im, hρ3_im]
    have hne_1c_3 : starRingEnd ℂ ρ₁ ≠ ρ₃ := fun h => by
      have := congrArg Complex.im h; simp at this; linarith only [this, hρ1_im, hρ3_im]
    have hne_1c_3c : starRingEnd ℂ ρ₁ ≠ starRingEnd ℂ ρ₃ := fun h =>
      hρ13_ne ((RingHom.injective (starRingEnd ℂ)) h)
    have hne_3_3c : ρ₃ ≠ starRingEnd ℂ ρ₃ := fun h => by
      have := congrArg Complex.im h; simp at this; linarith only [this, hρ3_im]
    refine ⟨ρ₀, ρ₁, ρ₃, hρ1_im, hρ3_im, hρ13_ne, ?_⟩
    rw [← hS_prod, hS_five]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
      hne_0_1, hne_0_1c, hne_0_3, hne_0_3c, hne_1_1c, hρ13_ne, hne_1_3c, hne_1c_3, hne_1c_3c,
      hne_3_3c, or_self, not_false_eq_true, mul_assoc]
  rcases hP1 with ⟨ρ₀, ρ₁, ρ₃, hρ1_im, hρ3_im, hρ13_ne, hF_fac⟩
  let ρ : Fin 5 → ℂ := ![(ρ₀ : ℂ), ρ₁, starRingEnd ℂ ρ₁, ρ₃, starRingEnd ℂ ρ₃]
  have hρ_inj : Function.Injective ρ := by
    have hne_0_1 : (ρ₀ : ℂ) ≠ ρ₁ := fun h => by
      have := congrArg Complex.im h; simp at this; linarith only [this, hρ1_im]
    have hne_0_1c : (ρ₀ : ℂ) ≠ starRingEnd ℂ ρ₁ := fun h => by
      have := congrArg Complex.im h; simp at this; linarith only [this, hρ1_im]
    have hne_0_3 : (ρ₀ : ℂ) ≠ ρ₃ := fun h => by
      have := congrArg Complex.im h; simp at this; linarith only [this, hρ3_im]
    have hne_0_3c : (ρ₀ : ℂ) ≠ starRingEnd ℂ ρ₃ := fun h => by
      have := congrArg Complex.im h; simp at this; linarith only [this, hρ3_im]
    have hne_1_1c : ρ₁ ≠ starRingEnd ℂ ρ₁ := fun h => by
      have := congrArg Complex.im h; simp at this; linarith only [this, hρ1_im]
    have hne_1_3c : ρ₁ ≠ starRingEnd ℂ ρ₃ := fun h => by
      have := congrArg Complex.im h; simp at this; linarith only [this, hρ1_im, hρ3_im]
    have hne_1c_3 : starRingEnd ℂ ρ₁ ≠ ρ₃ := fun h => by
      have := congrArg Complex.im h; simp at this; linarith only [this, hρ1_im, hρ3_im]
    have hne_1c_3c : starRingEnd ℂ ρ₁ ≠ starRingEnd ℂ ρ₃ := fun h =>
      hρ13_ne ((RingHom.injective (starRingEnd ℂ)) h)
    have hne_3_3c : ρ₃ ≠ starRingEnd ℂ ρ₃ := fun h => by
      have := congrArg Complex.im h; simp at this; linarith only [this, hρ3_im]
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      dsimp only [ρ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons] at hij
    all_goals first | rfl | exact absurd hij hne_0_1 | exact absurd hij.symm hne_0_1 |
      exact absurd hij hne_0_1c | exact absurd hij.symm hne_0_1c |
      exact absurd hij hne_0_3 | exact absurd hij.symm hne_0_3 |
      exact absurd hij hne_0_3c | exact absurd hij.symm hne_0_3c |
      exact absurd hij hne_1_1c | exact absurd hij.symm hne_1_1c |
      exact absurd hij hρ13_ne | exact absurd hij.symm hρ13_ne |
      exact absurd hij hne_1_3c | exact absurd hij.symm hne_1_3c |
      exact absurd hij hne_1c_3 | exact absurd hij.symm hne_1c_3 |
      exact absurd hij hne_1c_3c | exact absurd hij.symm hne_1c_3c |
      exact absurd hij hne_3_3c | exact absurd hij.symm hne_3_3c
  have hF_prod : polyF45 ℂ = ∏ i : Fin 5, (Polynomial.X - Polynomial.C (ρ i)) := by
    rw [Fin.prod_univ_five]
    simpa [ρ] using hF_fac
  have hρ_root : ∀ i : Fin 5, (polyF45 ℂ).IsRoot (ρ i) := by
    intro i
    rw [Polynomial.IsRoot.def, hF_prod, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hp45_eval_C : ∀ s : ℂ, Polynomial.aeval s p45Poly =
      (-1 / 25 : ℂ) * s ^ 7 + (14 / 25 : ℂ) * s ^ 5 - (49 / 25 : ℂ) * s ^ 3 +
      (13 / 5 : ℂ) * s ^ 2 + (36 / 25 : ℂ) * s - (17 / 5 : ℂ) := by
    intro s
    simp only [p45Poly, map_sub, map_add, map_smul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    simp only [Algebra.smul_def, eq_ratCast]
    push_cast
    ring
  have hp45_eval_R : ∀ s : ℝ, Polynomial.aeval s p45Poly =
      (-1 / 25 : ℝ) * s ^ 7 + (14 / 25 : ℝ) * s ^ 5 - (49 / 25 : ℝ) * s ^ 3 +
      (13 / 5 : ℝ) * s ^ 2 + (36 / 25 : ℝ) * s - (17 / 5 : ℝ) := by
    intro s
    simp only [p45Poly, map_sub, map_add, map_smul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    simp only [Algebra.smul_def, eq_ratCast]
    push_cast
    ring
  have hmapGs_C : (polyGs45 ℚ).map (algebraMap ℚ ℂ) = polyGs45 ℂ := by
    simp only [polyGs45, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
  have hcard_embs : Fintype.card (F45 →+* ℂ) = 10 := by
    have hdegGs : (polyGs45 ℚ).natDegree = 10 := by simp only [polyGs45]; compute_degree!
    have hGs_ne : polyGs45 ℚ ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hdegGs; omega
    rw [NumberField.Embeddings.card F45 ℂ, (AdjoinRoot.powerBasis hGs_ne).finrank,
      AdjoinRoot.powerBasis_dim, hdegGs]
  have hP2 : ∃ e : {p : Fin 5 × Fin 5 // p.1 < p.2} ≃ (F45 →+* ℂ),
      ∀ p, e p s45 = ρ p.1.1 + ρ p.1.2 ∧ e p p45 = ρ p.1.1 * ρ p.1.2 := by
    clear hF_fac hρ1_im hρ3_im hρ13_ne hp45_eval_R
    let Q1 : ℂ → ℂ → Polynomial ℂ := fun s p =>
      Polynomial.X ^ 3 + Polynomial.C s * Polynomial.X ^ 2 +
        Polynomial.C (s ^ 2 - p - 5) * Polynomial.X +
        Polynomial.C (s ^ 3 - (2 * p + 5) * s)
    let Ap : ℂ → ℂ → ℂ := fun s p => p ^ 2 + (5 - 3 * s ^ 2) * p + (s ^ 4 - 5 * s ^ 2 + 4)
    let Bp : ℂ → ℂ → ℂ := fun s p => 2 * s * p ^ 2 + (5 * s - s ^ 3) * p + 5
    let Dp : ℂ → ℂ := fun s => 5 * s * (s ^ 2 - 1)
    let Np : ℂ → ℂ := fun s => 2 * s ^ 5 - 10 * s ^ 3 + 8 * s - 5
    let Vp : ℂ → ℂ → ℂ := fun s p => -(Dp s * p + Np s + Dp s * (5 - 3 * s ^ 2))
    let Up : ℂ → ℂ → ℂ := fun s p => Dp s ^ 2 - 2 * s * Vp s p
    have hid1 : ∀ s p : ℂ,
        polyF45 ℂ = (Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C p) * Q1 s p +
          Polynomial.C (Ap s p) * Polynomial.X + Polynomial.C (Bp s p) := by
      intro s p
      simp only [polyF45, Q1, Ap, Bp, map_add, map_sub, map_mul, map_pow, map_ofNat]
      ring
    have hid2 : ∀ s p : ℂ, 2 * s * Ap s p - Bp s p = Np s - Dp s * p := by
      intro s p; dsimp only [Ap, Bp, Dp, Np]; ring
    have hid3 : ∀ s p : ℂ, Up s p * Ap s p + Vp s p * Bp s p = -(polyGs45 ℂ).eval s := by
      intro s p
      simp only [Up, Vp, Ap, Bp, Dp, Np, polyGs45, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
      ring
    have hid4 : ∀ s : ℂ,
        Dp s * Polynomial.aeval s p45Poly - Np s = -(1 / 5 : ℂ) * (polyGs45 ℂ).eval s := by
      intro s
      rw [hp45_eval_C]
      simp only [Dp, Np, polyGs45, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
      ring
    have hD_ne : ∀ s : ℂ, (polyGs45 ℂ).eval s = 0 → Dp s ≠ 0 := by
      intro s hs
      have hne0 : s ≠ 0 := by
        intro h0; rw [h0] at hs
        simp only [polyGs45, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat] at hs
        norm_num at hs
      have hne1 : s ≠ 1 := by
        intro h1; rw [h1] at hs
        simp only [polyGs45, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat] at hs
        norm_num at hs
      have hnem1 : s ≠ -1 := by
        intro hm1; rw [hm1] at hs
        simp only [polyGs45, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat] at hs
        norm_num at hs
      have hfacD : Dp s = 5 * s * (s - 1) * (s + 1) := by dsimp only [Dp]; ring
      rw [hfacD]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hne0) (sub_ne_zero.mpr hne1)) ?_
      intro h0; exact hnem1 (by linear_combination h0)
    have hpair_props : ∀ p : {p : Fin 5 × Fin 5 // p.1 < p.2},
        (polyGs45 ℂ).eval (ρ p.1.1 + ρ p.1.2) = 0 ∧
        Polynomial.aeval (ρ p.1.1 + ρ p.1.2) p45Poly = ρ p.1.1 * ρ p.1.2 := by
      rintro ⟨⟨i, j⟩, hij⟩
      set s := ρ i + ρ j
      set pr := ρ i * ρ j
      have hne : ρ i ≠ ρ j := fun h => hij.ne (hρ_inj h)
      have hq_i : ρ i ^ 2 - s * ρ i + pr = 0 := by dsimp only [s, pr]; ring
      have hq_j : ρ j ^ 2 - s * ρ j + pr = 0 := by dsimp only [s, pr]; ring
      have hev_i : Ap s pr * ρ i + Bp s pr = 0 := by
        have h1 := congrArg (Polynomial.eval (ρ i)) (hid1 s pr)
        rw [(hρ_root i).eq_zero] at h1
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C] at h1
        linear_combination -h1 + (Q1 s pr).eval (ρ i) * hq_i
      have hev_j : Ap s pr * ρ j + Bp s pr = 0 := by
        have h1 := congrArg (Polynomial.eval (ρ j)) (hid1 s pr)
        rw [(hρ_root j).eq_zero] at h1
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C] at h1
        linear_combination -h1 + (Q1 s pr).eval (ρ j) * hq_j
      have hA0 : Ap s pr = 0 := by
        have hsub : Ap s pr * (ρ i - ρ j) = 0 := by linear_combination hev_i - hev_j
        exact (mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hne)
      have hB0 : Bp s pr = 0 := by linear_combination hev_i - ρ i * hA0
      have hgs0 : (polyGs45 ℂ).eval s = 0 := by
        have h3 := hid3 s pr
        rw [hA0, hB0] at h3
        linear_combination h3
      have hD0 : Dp s ≠ 0 := hD_ne s hgs0
      have h2 := hid2 s pr
      rw [hA0, hB0] at h2
      have h4 := hid4 s
      rw [hgs0] at h4
      have hmul : Dp s * (Polynomial.aeval s p45Poly - pr) = 0 := by
        linear_combination h4 - h2
      exact ⟨hgs0, sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hD0)⟩
    let Φ : {p : Fin 5 × Fin 5 // p.1 < p.2} → (F45 →+* ℂ) := fun p =>
      AdjoinRoot.lift (algebraMap ℚ ℂ) (ρ p.1.1 + ρ p.1.2) (by
        rw [← Polynomial.eval_map, hmapGs_C]
        exact (hpair_props p).1)
    have hΦ_s : ∀ p, Φ p s45 = ρ p.1.1 + ρ p.1.2 := fun p => AdjoinRoot.lift_root _
    have hΦ_p : ∀ p, Φ p p45 = ρ p.1.1 * ρ p.1.2 := by
      intro p
      simp only [p45, Polynomial.aeval_def, Polynomial.hom_eval₂, hΦ_s p]
      exact (congrArg (fun f => Polynomial.eval₂ f (ρ p.1.1 + ρ p.1.2) p45Poly)
        (RingHom.ext_rat _ _)).trans (hpair_props p).2
    have hΦ_surj : Function.Surjective Φ := by
      intro τ
      have hτ_rat : τ.comp (algebraMap ℚ F45) = algebraMap ℚ ℂ := RingHom.ext_rat _ _
      set s := τ s45
      set pr := τ p45
      have hpr_eq : pr = Polynomial.aeval s p45Poly := by
        simp only [pr, p45, Polynomial.aeval_def, Polynomial.hom_eval₂, s]
        exact congrArg (fun f => Polynomial.eval₂ f s p45Poly) (RingHom.ext_rat _ _)
      have hgs0 : (polyGs45 ℂ).eval s = 0 := by
        rw [← hmapGs_C, Polynomial.eval_map, ← hτ_rat, ← Polynomial.hom_eval₂]
        have h0 : Polynomial.eval₂ (algebraMap ℚ F45) s45 (polyGs45 ℚ) = 0 :=
          AdjoinRoot.eval₂_root (polyGs45 ℚ)
        rw [h0, map_zero]
      have hD0 : Dp s ≠ 0 := hD_ne s hgs0
      have hDN : Dp s * pr = Np s := by
        have h4 := hid4 s
        rw [← hpr_eq, hgs0] at h4
        linear_combination h4
      have hBA : Bp s pr = 2 * s * Ap s pr := by
        have h2 := hid2 s pr
        linear_combination -h2 + hDN
      have hA0 : Ap s pr = 0 := by
        have h3 := hid3 s pr
        rw [hgs0, hBA] at h3
        have hDA : Dp s ^ 2 * Ap s pr = 0 := by
          dsimp only [Up] at h3
          linear_combination h3
        exact (mul_eq_zero.mp hDA).resolve_left (pow_ne_zero 2 hD0)
      have hB0 : Bp s pr = 0 := by rw [hBA, hA0, mul_zero]
      let q : Polynomial ℂ := Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C pr
      have hF_q : polyF45 ℂ = q * Q1 s pr := by
        have h1 := hid1 s pr
        rw [hA0, hB0, map_zero, zero_mul, add_zero, add_zero] at h1
        exact h1
      have hq_monic : q.Monic := by
        have h1 : q = Polynomial.X ^ 2 + (-Polynomial.C s * Polynomial.X + Polynomial.C pr) := by
          dsimp only [q]; ring
        rw [h1]
        exact Polynomial.monic_X_pow_add (by compute_degree!)
      have hq_deg : q.natDegree = 2 := by
        dsimp only [q]; compute_degree!
      have hq_roots_card : q.roots.card = 2 := by
        have hsp := IsAlgClosed.splits q
        have hc := hsp.natDegree_eq_card_roots
        omega
      rcases Multiset.card_eq_two.mp hq_roots_card with ⟨ζ₁, ζ₂, hq_roots⟩
      have hq_fac : q = (Polynomial.X - Polynomial.C ζ₁) * (Polynomial.X - Polynomial.C ζ₂) := by
        have hpm := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hq_monic (by omega)
        rw [hq_roots] at hpm
        simpa using hpm.symm
      have hζ_sum : ζ₁ + ζ₂ = s := by
        have h1 := congrArg (fun P : Polynomial ℂ => P.coeff 1) hq_fac
        have hq_exp : (Polynomial.X - Polynomial.C ζ₁) * (Polynomial.X - Polynomial.C ζ₂) =
            Polynomial.X ^ 2 + Polynomial.C (-(ζ₁ + ζ₂)) * Polynomial.X +
              Polynomial.C (ζ₁ * ζ₂) := by
          simp only [map_neg, map_add, map_mul]; ring
        rw [hq_exp] at h1
        simp only [q, sub_eq_add_neg, Polynomial.coeff_add, Polynomial.coeff_neg,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
            Polynomial.coeff_C] at h1
        norm_num at h1
        linear_combination h1
      have hF_fac2 : (Polynomial.X - Polynomial.C ζ₁) *
        ((Polynomial.X - Polynomial.C ζ₂) * Q1 s pr) =
          ∏ k : Fin 5, (Polynomial.X - Polynomial.C (ρ k)) := by
        rw [← hF_prod, hF_q, hq_fac, mul_assoc]
      have hζ1_ex : ∃ i : Fin 5, ζ₁ = ρ i := by
        have h0 := congrArg (Polynomial.eval ζ₁) hF_fac2
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          sub_self, zero_mul, Polynomial.eval_prod] at h0
        rcases Finset.prod_eq_zero_iff.mp h0.symm with ⟨i, _, hi⟩
        exact ⟨i, sub_eq_zero.mp hi⟩
      rcases hζ1_ex with ⟨i, rfl⟩
      have hcancel : (Polynomial.X - Polynomial.C ζ₂) * Q1 s pr =
          ∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (ρ k)) := by
        have hsplit : ∏ k : Fin 5, (Polynomial.X - Polynomial.C (ρ k)) =
            (Polynomial.X - Polynomial.C (ρ i)) *
            ∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (ρ k)) :=
          (Finset.mul_prod_erase Finset.univ (fun k => Polynomial.X - Polynomial.C (ρ k))
            (Finset.mem_univ i)).symm
        rw [hsplit] at hF_fac2
        exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (ρ i)) hF_fac2
      have hζ2_ex : ∃ j : Fin 5, j ≠ i ∧ ζ₂ = ρ j := by
        have h0 := congrArg (Polynomial.eval ζ₂) hcancel
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          sub_self, zero_mul, Polynomial.eval_prod] at h0
        rcases Finset.prod_eq_zero_iff.mp h0.symm with ⟨j, hj_mem, hj⟩
        exact ⟨j, (Finset.mem_erase.mp hj_mem).1, sub_eq_zero.mp hj⟩
      rcases hζ2_ex with ⟨j, hji, rfl⟩
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · refine ⟨⟨(j, i), hlt⟩, ?_⟩
        apply AdjoinRoot.ringHom_ext (RingHom.ext_rat _ _)
        change Φ ⟨(j, i), hlt⟩ s45 = τ s45
        rw [hΦ_s, add_comm, hζ_sum]
      · refine ⟨⟨(i, j), hgt⟩, ?_⟩
        apply AdjoinRoot.ringHom_ext (RingHom.ext_rat _ _)
        change Φ ⟨(i, j), hgt⟩ s45 = τ s45
        rw [hΦ_s, hζ_sum]
    have huniv10 : (Finset.univ : Finset {p : Fin 5 × Fin 5 // p.1 < p.2}) =
        {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩, ⟨(0, 4), by decide⟩,
         ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(1, 4), by decide⟩,
         ⟨(2, 3), by decide⟩, ⟨(2, 4), by decide⟩, ⟨(3, 4), by decide⟩} := by
      ext ⟨⟨i, j⟩, hij⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        Prod.mk.injEq, true_iff]
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    have hcard_pairs : Fintype.card {p : Fin 5 × Fin 5 // p.1 < p.2} = 10 := by
      rw [← Finset.card_univ, huniv10]
      simp
    have hΦ_bij : Function.Bijective Φ :=
      (Fintype.bijective_iff_surjective_and_card Φ).mpr ⟨hΦ_surj, by rw [hcard_pairs, hcard_embs]⟩
    exact ⟨Equiv.ofBijective Φ hΦ_bij, fun p => ⟨hΦ_s p, hΦ_p p⟩⟩
  rcases hP2 with ⟨e, he_sp⟩
  have he_s : ∀ p, e p s45 = ρ p.1.1 + ρ p.1.2 := fun p => (he_sp p).1
  have he_p : ∀ p, e p p45 = ρ p.1.1 * ρ p.1.2 := fun p => (he_sp p).2
  have hisReal_iff_im : ∀ τ : F45 →+* ℂ,
      NumberField.ComplexEmbedding.IsReal τ ↔ (τ s45).im = 0 := by
    intro τ
    rw [NumberField.ComplexEmbedding.isReal_iff]
    constructor
    · intro h
      have h1 : (starRingEnd ℂ) (τ s45) = τ s45 := by
        have := congrArg (fun f : F45 →+* ℂ => f s45) h
        simpa [NumberField.ComplexEmbedding.conjugate_coe_eq] using this
      have him := congrArg Complex.im h1
      simp only [Complex.conj_im] at him
      linarith only [him]
    · intro him
      apply AdjoinRoot.ringHom_ext (RingHom.ext_rat _ _)
      change NumberField.ComplexEmbedding.conjugate τ s45 = τ s45
      rw [NumberField.ComplexEmbedding.conjugate_coe_eq]
      apply Complex.ext <;> simp [him]
  let p12 : {p : Fin 5 × Fin 5 // p.1 < p.2} := ⟨(1, 2), by decide⟩
  let p34 : {p : Fin 5 × Fin 5 // p.1 < p.2} := ⟨(3, 4), by decide⟩
  have he_real_iff : ∀ p : {p : Fin 5 × Fin 5 // p.1 < p.2},
      NumberField.ComplexEmbedding.IsReal (e p) ↔ p = p12 ∨ p = p34 := by
    intro p
    rw [hisReal_iff_im, he_s]
    have him_neq : ρ₁.im ≠ ρ₃.im := by
      intro heq_im
      have hsum_eq : e ⟨(1, 4), by decide⟩ s45 = e ⟨(2, 3), by decide⟩ s45 := by
        rw [he_s, he_s]
        have h14 : ρ 1 = ρ₁ ∧ ρ 4 = starRingEnd ℂ ρ₃ := ⟨rfl, rfl⟩
        have h23 : ρ 2 = starRingEnd ℂ ρ₁ ∧ ρ 3 = ρ₃ := ⟨rfl, rfl⟩
        change ρ 1 + ρ 4 = ρ 2 + ρ 3
        rw [h14.1, h14.2, h23.1, h23.2]
        apply Complex.ext
        · simp only [Complex.add_re, Complex.conj_re]
        · simp only [Complex.add_im, Complex.conj_im]; linarith only [heq_im]
      have he_eq : e ⟨(1, 4), by decide⟩ = e ⟨(2, 3), by decide⟩ :=
        AdjoinRoot.ringHom_ext (RingHom.ext_rat _ _) hsum_eq
      have hp_eq := e.injective he_eq
      revert hp_eq; decide
    rcases p with ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j
    all_goals first
      | (exfalso; revert hij; decide)
      | (simp only [p12, p34, ρ, Complex.add_im, Complex.ofReal_im, Complex.conj_im,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Subtype.mk.injEq, Prod.mk.injEq, Fin.reduceEq, and_self,
          and_false, and_true, or_true, or_false, iff_false, iff_true];
          first | done | linarith only [] | (intro h; linarith only [h, hρ1_im, hρ3_im]) |
            (intro h; exact him_neq (by linarith only [h])))
  have hr1F : NumberField.InfinitePlace.nrRealPlaces F45 = 2 := by
    classical
    have hreal_set : Finset.univ.filter (fun τ : F45 →+* ℂ =>
        NumberField.ComplexEmbedding.IsReal τ) = {e p12, e p34} := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hτ
        have h1 := (he_real_iff (e.symm τ)).mp (by simpa using hτ)
        rcases h1 with h | h
        · left; exact e.symm_apply_eq.mp h
        · right; exact e.symm_apply_eq.mp h
      · rintro (rfl | rfl)
        · exact (he_real_iff p12).mpr (Or.inl rfl)
        · exact (he_real_iff p34).mpr (Or.inr rfl)
    have he_p12_ne_p34 : e p12 ≠ e p34 := fun h => by
      have := e.injective h; revert this; decide
    rw [← NumberField.InfinitePlace.card_real_embeddings, Fintype.card_subtype, hreal_set,
      Finset.card_pair he_p12_ne_p34]
  have hr2F : NumberField.InfinitePlace.nrComplexPlaces F45 = 4 := by
    classical
    have hc1 := NumberField.InfinitePlace.card_complex_embeddings F45
    have hc2 := Fintype.card_subtype_compl (fun τ : F45 →+* ℂ =>
      NumberField.ComplexEmbedding.IsReal τ)
    rw [NumberField.InfinitePlace.card_real_embeddings, hr1F, hcard_embs] at hc2
    omega
  have he_p12_s : e p12 s45 = Complex.ofReal (2 * ρ₁.re) := by
    rw [he_s]
    have hval : ρ p12.1.1 = ρ₁ ∧ ρ p12.1.2 = starRingEnd ℂ ρ₁ := ⟨rfl, rfl⟩
    rw [hval.1, hval.2]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im] <;> ring
  have he_p34_s : e p34 s45 = Complex.ofReal (2 * ρ₃.re) := by
    rw [he_s]
    have hval : ρ p34.1.1 = ρ₃ ∧ ρ p34.1.2 = starRingEnd ℂ ρ₃ := ⟨rfl, rfl⟩
    rw [hval.1, hval.2]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im] <;> ring
  have hreal_all : ∀ s : ℝ, (polyGs45 ℝ).IsRoot s → s = 2 * ρ₁.re ∨ s = 2 * ρ₃.re := by
    intro s hs
    have hGs_eval_ofReal : (polyGs45 ℂ).eval (s : ℂ) = Complex.ofReal ((polyGs45 ℝ).eval s) := by
      simp [polyGs45]
    have hsC : (polyGs45 ℂ).eval (s : ℂ) = 0 := by
      rw [hGs_eval_ofReal, hs.eq_zero, Complex.ofReal_zero]
    let τ : F45 →+* ℂ := AdjoinRoot.lift (algebraMap ℚ ℂ) (s : ℂ) (by
      rw [← Polynomial.eval_map, hmapGs_C]; exact hsC)
    have hτ_s : τ s45 = (s : ℂ) := AdjoinRoot.lift_root _
    have hτ_real : NumberField.ComplexEmbedding.IsReal τ := by
      rw [hisReal_iff_im, hτ_s, Complex.ofReal_im]
    have h1 := (he_real_iff (e.symm τ)).mp (by simpa using hτ_real)
    rcases h1 with h | h
    · left
      apply Complex.ofReal_injective
      rw [← hτ_s, e.symm_apply_eq.mp h, he_p12_s]
    · right
      apply Complex.ofReal_injective
      rw [← hτ_s, e.symm_apply_eq.mp h, he_p34_s]
  have hp45_real_bridge : ∀ (x : ℝ),
      Polynomial.aeval (x : ℂ) p45Poly = Complex.ofReal (Polynomial.aeval x p45Poly) := by
    intro x
    rw [hp45_eval_C, hp45_eval_R]
    push_cast
    ring
  have hp1_val : Polynomial.aeval (2 * ρ₁.re) p45Poly = ρ₁.re ^ 2 + ρ₁.im ^ 2 := by
    apply Complex.ofReal_injective
    rw [← hp45_real_bridge, ← he_p12_s]
    have hrat : (e p12).comp (algebraMap ℚ F45) = algebraMap ℚ ℂ := RingHom.ext_rat _ _
    have hlhs : Polynomial.aeval (e p12 s45) p45Poly = e p12 p45 := by
      simp only [p45, Polynomial.aeval_def, Polynomial.hom_eval₂]
      exact congrArg (fun f => Polynomial.eval₂ f (e p12 s45) p45Poly) (RingHom.ext_rat _ _)
    have hval : ρ p12.1.1 = ρ₁ ∧ ρ p12.1.2 = starRingEnd ℂ ρ₁ := ⟨rfl, rfl⟩
    rw [hlhs, he_p, hval.1, hval.2]
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im] <;> ring
  have hp3_val : Polynomial.aeval (2 * ρ₃.re) p45Poly = ρ₃.re ^ 2 + ρ₃.im ^ 2 := by
    apply Complex.ofReal_injective
    rw [← hp45_real_bridge, ← he_p34_s]
    have hlhs : Polynomial.aeval (e p34 s45) p45Poly = e p34 p45 := by
      simp only [p45, Polynomial.aeval_def, Polynomial.hom_eval₂]
      exact congrArg (fun f => Polynomial.eval₂ f (e p34 s45) p45Poly) (RingHom.ext_rat _ _)
    have hval : ρ p34.1.1 = ρ₃ ∧ ρ p34.1.2 = starRingEnd ℂ ρ₃ := ⟨rfl, rfl⟩
    rw [hlhs, he_p, hval.1, hval.2]
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im] <;> ring
  have hα_norm_all : ∀ r : ℤ, r ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) →
      Algebra.norm ℚ (alpha45 r) = 625 := by
    have hnorm_gen : ∀ (K : Type) [Field K] [NumberField K] (x : K),
        (Algebra.norm ℚ x : ℂ) = ∏ σ : K →ₐ[ℚ] ℂ, σ x := by
      intro K _ _ x
      simpa [eq_ratCast] using Algebra.norm_eq_prod_embeddings ℚ ℂ x
    have h2_gen : ∀ (f : Fin 5 → ℂ),
        (∏ p : Fin 5 × Fin 5, if p.1 < p.2 then f p.1 * f p.2 else 1) =
        (∏ i : Fin 5, f i) ^ 4 := by
      intro f
      rw [Fintype.prod_prod_type]
      simp only [Fin.prod_univ_five, Fin.isValue, Fin.reduceLT, ite_true, ite_false,
        mul_one, one_mul]
      ring
    intro r hr
    apply Rat.cast_injective (α := ℂ)
    rw [hnorm_gen F45 (alpha45 r)]
    let eAlg : {p : Fin 5 × Fin 5 // p.1 < p.2} ≃ (F45 →ₐ[ℚ] ℂ) :=
      { toFun := fun p => (e p).toRatAlgHom
        invFun := fun σ => e.symm σ.toRingHom
        left_inv := fun p => by simp
        right_inv := fun σ => by ext; simp }
    rw [← Fintype.prod_equiv eAlg
      (fun p => ((r : ℂ) - ρ p.1.1) * ((r : ℂ) - ρ p.1.2))
      (fun σ => σ (alpha45 r)) (fun p => by
        change ((r : ℂ) - ρ p.1.1) * ((r : ℂ) - ρ p.1.2) = e p (alpha45 r)
        simp only [alpha45, map_add, map_sub, map_mul, map_pow, map_intCast, he_s, he_p]
        ring)]
    have hprod10 : (∏ p : {p : Fin 5 × Fin 5 // p.1 < p.2},
        ((r : ℂ) - ρ p.1.1) * ((r : ℂ) - ρ p.1.2)) =
        ((polyF45 ℂ).eval (r : ℂ)) ^ 4 := by
      let d : Fin 5 → ℂ := fun i => (r : ℂ) - ρ i
      have h1 : (∏ p : {p : Fin 5 × Fin 5 // p.1 < p.2}, d p.1.1 * d p.1.2) =
          ∏ p : Fin 5 × Fin 5, if p.1 < p.2 then d p.1 * d p.2 else 1 := by
        rw [← Fintype.prod_subtype_mul_prod_subtype (fun p : Fin 5 × Fin 5 => p.1 < p.2)
          (fun p => if p.1 < p.2 then d p.1 * d p.2 else 1)]
        have hpos : (∏ p : {p : Fin 5 × Fin 5 // p.1 < p.2},
            if p.1.1 < p.1.2 then d p.1.1 * d p.1.2 else 1) =
            ∏ p : {p : Fin 5 × Fin 5 // p.1 < p.2}, d p.1.1 * d p.1.2 :=
          Fintype.prod_congr _ _ fun p => if_pos p.2
        have hneg : (∏ p : {p : Fin 5 × Fin 5 // ¬ p.1 < p.2},
            if p.1.1 < p.1.2 then d p.1.1 * d p.1.2 else 1) = 1 :=
          Fintype.prod_eq_one _ fun p => if_neg p.2
        rw [hpos, hneg, mul_one]
      have h3 : (polyF45 ℂ).eval (r : ℂ) = ∏ i : Fin 5, d i := by
        rw [hF_prod, Polynomial.eval_prod]
        exact Finset.prod_congr rfl fun i _ => by simp [d]
      change (∏ p : {p : Fin 5 × Fin 5 // p.1 < p.2}, d p.1.1 * d p.1.2) = _
      rw [h1, h2_gen d, h3]
    rw [hprod10]
    have hfr : (polyF45 ℂ).eval (r : ℂ) = 5 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      simp only [polyF45, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num
    rw [hfr]
    norm_num
  have hP4 : ∃ s₁ s₂ : ℝ,
      (polyGs45 ℝ).IsRoot s₁ ∧ (polyGs45 ℝ).IsRoot s₂ ∧
      (3359 : ℝ) / 1000 < s₁ ∧ s₁ < (3360 : ℝ) / 1000 ∧
      -(1207 : ℝ) / 1000 < s₂ ∧ s₂ < -(1206 : ℝ) / 1000 ∧
      (634 : ℝ) / 10000 < Polynomial.aeval s₁ p45Poly - s₁ ^ 2 / 4 ∧
      Polynomial.aeval s₁ p45Poly - s₁ ^ 2 / 4 < (646 : ℝ) / 10000 ∧
      (4316 : ℝ) / 10000 < Polynomial.aeval s₂ p45Poly - s₂ ^ 2 / 4 ∧
      Polynomial.aeval s₂ p45Poly - s₂ ^ 2 / 4 < (4432 : ℝ) / 10000 := by
    clear * - hp45_eval_R
    have hgs_horner : ∀ x : ℝ, (polyGs45 ℝ).eval x =
        (((((((((x * x - 15) * x) * x + 63) * x - 55) * x - 85) * x + 100) * x + 36) * x - 45) *
          x - 25) := by
      intro x
      simp only [polyGs45, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
      ring
    have hgs_a1 : (polyGs45 ℝ).eval (215 / 64 : ℝ) < 0 := by rw [hgs_horner]; norm_num
    have hgs_b1 : 0 < (polyGs45 ℝ).eval (84 / 25 : ℝ) := by rw [hgs_horner]; norm_num
    have hs1_ex : ∃ s₁ ∈ Set.Icc ((215 : ℝ) / 64) ((84 : ℝ) / 25), (polyGs45 ℝ).eval s₁ = 0 :=
      intermediate_value_Icc (by norm_num) (polyGs45 ℝ).continuous.continuousOn
        ⟨hgs_a1.le, hgs_b1.le⟩
    rcases hs1_ex with ⟨s₁, ⟨hs1_a, hs1_b⟩, hs1_root⟩
    have hs1_lo : (3359 : ℝ) / 1000 < s₁ := by linarith only [hs1_a]
    have hs1_hi : s₁ < (3360 : ℝ) / 1000 := by
      have hne : s₁ ≠ (84 : ℝ) / 25 := fun h =>
        by rw [h] at hs1_root; linarith only [hs1_root, hgs_b1]
      have hlt : s₁ < (84 : ℝ) / 25 := lt_of_le_of_ne hs1_b hne
      linarith only [hlt]
    have hgs_a2 : 0 < (polyGs45 ℝ).eval (-35 / 29 : ℝ) := by rw [hgs_horner]; norm_num
    have hgs_b2 : (polyGs45 ℝ).eval (-117 / 97 : ℝ) < 0 := by rw [hgs_horner]; norm_num
    have hs2_ex : ∃ s₂ ∈ Set.Icc (-(35 : ℝ) / 29) (-(117 : ℝ) / 97), (polyGs45 ℝ).eval s₂ = 0 :=
      intermediate_value_Icc' (by norm_num) (polyGs45 ℝ).continuous.continuousOn
        ⟨hgs_b2.le, hgs_a2.le⟩
    rcases hs2_ex with ⟨s₂, ⟨hs2_a, hs2_b⟩, hs2_root⟩
    have hs2_lo : -(1207 : ℝ) / 1000 < s₂ := by linarith only [hs2_a]
    have hs2_hi : s₂ < -(1206 : ℝ) / 1000 := by linarith only [hs2_b]
    have hI_formula : ∀ s : ℝ, (polyGs45 ℝ).eval s = 0 → s * (s ^ 2 - 1) ≠ 0 →
        Polynomial.aeval s p45Poly - s ^ 2 / 4 =
          (3 / 20 : ℝ) * s ^ 2 - 8 / 5 - 1 / (s * (s ^ 2 - 1)) := by
      intro s hs hden
      have hidR : 25 * s * (s ^ 2 - 1) * Polynomial.aeval s p45Poly -
          5 * (2 * s ^ 5 - 10 * s ^ 3 + 8 * s - 5) = -(polyGs45 ℝ).eval s := by
        rw [hp45_eval_R]
        simp only [polyGs45, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
        ring
      rw [hs, neg_zero] at hidR
      have h4 : 4 * (s * (s ^ 2 - 1)) ≠ 0 := mul_ne_zero (by norm_num) hden
      apply mul_left_cancel₀ h4
      have hinv : s * (s ^ 2 - 1) * (1 / (s * (s ^ 2 - 1))) = 1 := mul_one_div_cancel hden
      linear_combination (4 / 25 : ℝ) * hidR + 4 * hinv
    have hs1_den : s₁ * (s₁ ^ 2 - 1) ≠ 0 := by nlinarith only [hs1_a]
    have hI1_eq := hI_formula s₁ hs1_root hs1_den
    have hI1_lo : (634 : ℝ) / 10000 < Polynomial.aeval s₁ p45Poly - s₁ ^ 2 / 4 := by
      rw [hI1_eq]
      have hsq : ((215 : ℝ) / 64) ^ 2 ≤ s₁ ^ 2 := by nlinarith only [hs1_a]
      have hcub_pos : (0 : ℝ) < (215 / 64 : ℝ) * ((215 / 64 : ℝ) ^ 2 - 1) := by norm_num
      have hcub : (215 / 64 : ℝ) * ((215 / 64 : ℝ) ^ 2 - 1) ≤ s₁ * (s₁ ^ 2 - 1) := by
        nlinarith only [hs1_a, hsq]
      have hinv := one_div_le_one_div_of_le hcub_pos hcub
      have hnum : (634 : ℝ) / 10000 <
          (3 / 20 : ℝ) * ((215 : ℝ) / 64) ^ 2 - 8 / 5 -
            1 / ((215 / 64 : ℝ) * ((215 / 64 : ℝ) ^ 2 - 1)) := by norm_num
      linarith only [hsq, hinv, hnum]
    have hI1_hi : Polynomial.aeval s₁ p45Poly - s₁ ^ 2 / 4 < (646 : ℝ) / 10000 := by
      rw [hI1_eq]
      have hsq : s₁ ^ 2 ≤ ((84 : ℝ) / 25) ^ 2 := by nlinarith only [hs1_a, hs1_b]
      have hcub_pos : (0 : ℝ) < s₁ * (s₁ ^ 2 - 1) := by nlinarith only [hs1_a]
      have hcub : s₁ * (s₁ ^ 2 - 1) ≤ (84 / 25 : ℝ) * ((84 / 25 : ℝ) ^ 2 - 1) := by
        nlinarith only [hs1_a, hs1_b, hsq]
      have hinv := one_div_le_one_div_of_le hcub_pos hcub
      have hnum : (3 / 20 : ℝ) * ((84 : ℝ) / 25) ^ 2 - 8 / 5 -
          1 / ((84 / 25 : ℝ) * ((84 / 25 : ℝ) ^ 2 - 1)) < (646 : ℝ) / 10000 := by norm_num
      linarith only [hsq, hinv, hnum]
    have hs2_den : s₂ * (s₂ ^ 2 - 1) ≠ 0 := by nlinarith only [hs2_b]
    have hI2_eq : Polynomial.aeval s₂ p45Poly - s₂ ^ 2 / 4 =
        (3 / 20 : ℝ) * (-s₂) ^ 2 - 8 / 5 + 1 / ((-s₂) * ((-s₂) ^ 2 - 1)) := by
      rw [hI_formula s₂ hs2_root hs2_den]
      have hden' : (-s₂) * ((-s₂) ^ 2 - 1) = -(s₂ * (s₂ ^ 2 - 1)) := by ring
      rw [hden', div_neg]
      ring
    set t₂ : ℝ := -s₂
    have ht2_lo : (117 : ℝ) / 97 ≤ t₂ := by dsimp only [t₂]; linarith only [hs2_b]
    have ht2_hi : t₂ ≤ (35 : ℝ) / 29 := by dsimp only [t₂]; linarith only [hs2_a]
    have hI2_lo : (4316 : ℝ) / 10000 < Polynomial.aeval s₂ p45Poly - s₂ ^ 2 / 4 := by
      rw [hI2_eq]
      have hsq : ((117 : ℝ) / 97) ^ 2 ≤ t₂ ^ 2 := by nlinarith only [ht2_lo]
      have hcub_pos : (0 : ℝ) < t₂ * (t₂ ^ 2 - 1) := by nlinarith only [ht2_lo]
      have hcub : t₂ * (t₂ ^ 2 - 1) ≤ (35 / 29 : ℝ) * ((35 / 29 : ℝ) ^ 2 - 1) := by
        nlinarith only [ht2_lo, ht2_hi]
      have hinv := one_div_le_one_div_of_le hcub_pos hcub
      have hnum : (4316 : ℝ) / 10000 <
          (3 / 20 : ℝ) * ((117 : ℝ) / 97) ^ 2 - 8 / 5 +
            1 / ((35 / 29 : ℝ) * ((35 / 29 : ℝ) ^ 2 - 1)) := by norm_num
      linarith only [hsq, hinv, hnum]
    have hI2_hi : Polynomial.aeval s₂ p45Poly - s₂ ^ 2 / 4 < (4432 : ℝ) / 10000 := by
      rw [hI2_eq]
      have hsq : t₂ ^ 2 ≤ ((35 : ℝ) / 29) ^ 2 := by nlinarith only [ht2_lo, ht2_hi]
      have hcub_pos : (0 : ℝ) < (117 / 97 : ℝ) * ((117 / 97 : ℝ) ^ 2 - 1) := by norm_num
      have hcub : (117 / 97 : ℝ) * ((117 / 97 : ℝ) ^ 2 - 1) ≤ t₂ * (t₂ ^ 2 - 1) := by
        nlinarith only [ht2_lo]
      have hinv := one_div_le_one_div_of_le hcub_pos hcub
      have hnum : (3 / 20 : ℝ) * ((35 : ℝ) / 29) ^ 2 - 8 / 5 +
          1 / ((117 / 97 : ℝ) * ((117 / 97 : ℝ) ^ 2 - 1)) < (4432 : ℝ) / 10000 := by norm_num
      linarith only [hsq, hinv, hnum]
    exact ⟨s₁, s₂, hs1_root, hs2_root, hs1_lo, hs1_hi, hs2_lo, hs2_hi, hI1_lo, hI1_hi,
      hI2_lo, hI2_hi⟩
  rcases hP4 with ⟨s₁, s₂, hs1_root, hs2_root, hs1_lo, hs1_hi, hs2_lo, hs2_hi,
    hI1_lo, hI1_hi, hI2_lo, hI2_hi⟩
  have hs12_match :
      (s₁ = 2 * ρ₁.re ∧ s₂ = 2 * ρ₃.re) ∨ (s₁ = 2 * ρ₃.re ∧ s₂ = 2 * ρ₁.re) := by
    rcases hreal_all s₁ hs1_root with h1 | h1 <;> rcases hreal_all s₂ hs2_root with h2 | h2
    · exfalso; linarith only [h1, h2, hs1_lo, hs2_hi]
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exfalso; linarith only [h1, h2, hs1_lo, hs2_hi]
  have hs_all : ∀ s : ℝ, (polyGs45 ℝ).IsRoot s → s = s₁ ∨ s = s₂ := by
    intro s hs
    rcases hreal_all s hs with h | h <;> rcases hs12_match with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (by linarith only [h, h1])
    · exact Or.inr (by linarith only [h, h2])
    · exact Or.inr (by linarith only [h, h2])
    · exact Or.inl (by linarith only [h, h1])
  have halign : ∃ z₁ z₃ : ℂ,
      polyF45 ℂ = (Polynomial.X - Polynomial.C (ρ₀ : ℂ)) *
        (Polynomial.X - Polynomial.C z₁) *
        (Polynomial.X - Polynomial.C (starRingEnd ℂ z₁)) *
        (Polynomial.X - Polynomial.C z₃) *
        (Polynomial.X - Polynomial.C (starRingEnd ℂ z₃)) ∧
      2 * z₁.re = s₁ ∧ 2 * z₃.re = s₂ ∧
      z₁.re ^ 2 + z₁.im ^ 2 = Polynomial.aeval s₁ p45Poly ∧
      z₃.re ^ 2 + z₃.im ^ 2 = Polynomial.aeval s₂ p45Poly := by
    rcases hs12_match with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨ρ₁, ρ₃, hF_fac, h1.symm, h2.symm, ?_, ?_⟩
      · rw [h1, hp1_val]
      · rw [h2, hp3_val]
    · refine ⟨ρ₃, ρ₁, ?_, h1.symm, h2.symm, ?_, ?_⟩
      · rw [hF_fac]
        have hswap : ∀ a b c d e : Polynomial ℂ, a * b * c * d * e = a * d * e * b * c :=
          fun a b c d e => by ring
        exact hswap _ _ _ _ _
      · rw [h1, hp3_val]
      · rw [h2, hp1_val]
  rcases halign with ⟨z₁, z₃, hF_zfac, hz1_re, hz3_re, hz1_norm, hz3_norm⟩
  have hP5_gen : ∀ (ρ₀ s₁ s₂ p₁ p₂ : ℝ) (z₁ z₃ : ℂ),
      polyF45 ℂ = (Polynomial.X - Polynomial.C (ρ₀ : ℂ)) *
        (Polynomial.X - Polynomial.C z₁) *
        (Polynomial.X - Polynomial.C (starRingEnd ℂ z₁)) *
        (Polynomial.X - Polynomial.C z₃) *
        (Polynomial.X - Polynomial.C (starRingEnd ℂ z₃)) →
      2 * z₁.re = s₁ → 2 * z₃.re = s₂ →
      z₁.re ^ 2 + z₁.im ^ 2 = p₁ → z₃.re ^ 2 + z₃.im ^ 2 = p₂ →
      (3359 : ℝ) / 1000 < s₁ → s₁ < (3360 : ℝ) / 1000 →
      -(1207 : ℝ) / 1000 < s₂ → s₂ < -(1206 : ℝ) / 1000 →
      (634 : ℝ) / 10000 < p₁ - s₁ ^ 2 / 4 → p₁ - s₁ ^ 2 / 4 < (646 : ℝ) / 10000 →
      (4316 : ℝ) / 10000 < p₂ - s₂ ^ 2 / 4 → p₂ - s₂ ^ 2 / 4 < (4432 : ℝ) / 10000 →
      s₂ ^ 3 + 2 * s₁ * s₂ ^ 2 + (2 * s₁ ^ 2 - p₁ - 5) * s₂ + s₁ * p₁ = 0 ∧
      ∀ ζ₁ ζ₂ : ℂ, (polyF45 ℂ).IsRoot ζ₁ → (polyF45 ℂ).IsRoot ζ₂ → ζ₁ ≠ ζ₂ →
        ‖ζ₁‖ < (216 : ℝ) / 100 ∧ ‖ζ₂‖ < (216 : ℝ) / 100 ∧
        (1 : ℝ) / 4 < ‖ζ₁ - ζ₂‖ ^ 2 ∧ ‖ζ₁ - ζ₂‖ ^ 2 < 20 := by
    clear * -
    intro ρ₀ s₁ s₂ p₁ p₂ z₁ z₃ hF_zfac hz1_re hz3_re hz1_norm hz3_norm
      hs1_lo hs1_hi hs2_lo hs2_hi hI1_lo hI1_hi hI2_lo hI2_hi
    have hz1_im_sq : z₁.im ^ 2 = p₁ - s₁ ^ 2 / 4 := by rw [← hz1_re, ← hz1_norm]; ring
    have hz3_im_sq : z₃.im ^ 2 = p₂ - s₂ ^ 2 / 4 := by rw [← hz3_re, ← hz3_norm]; ring
    have hz1_im_lo : (634 : ℝ) / 10000 < z₁.im ^ 2 := by rw [hz1_im_sq]; exact hI1_lo
    have hz1_im_hi : z₁.im ^ 2 < (646 : ℝ) / 10000 := by rw [hz1_im_sq]; exact hI1_hi
    have hz3_im_lo : (4316 : ℝ) / 10000 < z₃.im ^ 2 := by rw [hz3_im_sq]; exact hI2_lo
    have hz3_im_hi : z₃.im ^ 2 < (4432 : ℝ) / 10000 := by rw [hz3_im_sq]; exact hI2_hi
    have hquad_pair : ∀ z : ℂ,
        (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C (starRingEnd ℂ z)) =
        Polynomial.X ^ 2 - Polynomial.C ((2 * z.re : ℝ) : ℂ) * Polynomial.X +
          Polynomial.C ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
      intro z
      have hsum : z + starRingEnd ℂ z = ((2 * z.re : ℝ) : ℂ) := by
        apply Complex.ext <;>
          simp only [Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
            Complex.ofReal_re, Complex.ofReal_im] <;> ring
      have hmul : z * starRingEnd ℂ z = ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
        apply Complex.ext <;>
          simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
            Complex.ofReal_re, Complex.ofReal_im] <;> ring
      calc (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C (starRingEnd ℂ z))
          = Polynomial.X ^ 2 - Polynomial.C (z + starRingEnd ℂ z) * Polynomial.X +
              Polynomial.C (z * starRingEnd ℂ z) := by
            simp only [map_add, map_mul]; ring
        _ = _ := by rw [hsum, hmul]
    have hF_exp : polyF45 ℂ =
        Polynomial.X ^ 5 +
        Polynomial.C ((-(ρ₀ + s₁ + s₂) : ℝ) : ℂ) * Polynomial.X ^ 4 +
        Polynomial.C ((p₁ + p₂ + ρ₀ * s₁ + ρ₀ * s₂ + s₁ * s₂ : ℝ) : ℂ) * Polynomial.X ^ 3 +
        Polynomial.C ((-p₁ * ρ₀ - p₁ * s₂ - p₂ * ρ₀ - p₂ * s₁ - ρ₀ * s₁ * s₂ : ℝ) : ℂ) *
          Polynomial.X ^ 2 +
        Polynomial.C ((p₁ * p₂ + ρ₀ * (s₁ * p₂ + s₂ * p₁) : ℝ) : ℂ) * Polynomial.X +
        Polynomial.C ((-ρ₀ * p₁ * p₂ : ℝ) : ℂ) := by
      have h1 : polyF45 ℂ = (Polynomial.X - Polynomial.C (ρ₀ : ℂ)) *
          ((Polynomial.X - Polynomial.C z₁) * (Polynomial.X - Polynomial.C (starRingEnd ℂ z₁))) *
          ((Polynomial.X - Polynomial.C z₃) *
            (Polynomial.X - Polynomial.C (starRingEnd ℂ z₃))) := by
        rw [hF_zfac]; simp only [mul_assoc]
      rw [h1, hquad_pair z₁, hquad_pair z₃, hz1_re, hz3_re, hz1_norm, hz3_norm]
      simp only [Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
        map_neg, map_add, map_sub, map_mul]
      ring
    have hc4 : -(ρ₀ + s₁ + s₂) = 0 := by
      apply Complex.ofReal_injective
      have h := congrArg (fun P : Polynomial ℂ => P.coeff 4) hF_exp
      simp only [polyF45, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
        show (5 : Polynomial ℂ) = Polynomial.C 5 from rfl,
        show (4 : Polynomial ℂ) = Polynomial.C 4 from rfl] at h
      simpa using h.symm
    have hc3 : p₁ + p₂ + ρ₀ * s₁ + ρ₀ * s₂ + s₁ * s₂ = -5 := by
      apply Complex.ofReal_injective
      have h := congrArg (fun P : Polynomial ℂ => P.coeff 3) hF_exp
      simp only [polyF45, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
        show (5 : Polynomial ℂ) = Polynomial.C 5 from rfl,
        show (4 : Polynomial ℂ) = Polynomial.C 4 from rfl] at h
      simpa using h.symm
    have hc2 : -p₁ * ρ₀ - p₁ * s₂ - p₂ * ρ₀ - p₂ * s₁ - ρ₀ * s₁ * s₂ = 0 := by
      apply Complex.ofReal_injective
      have h := congrArg (fun P : Polynomial ℂ => P.coeff 2) hF_exp
      simp only [polyF45, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
        show (5 : Polynomial ℂ) = Polynomial.C 5 from rfl,
        show (4 : Polynomial ℂ) = Polynomial.C 4 from rfl] at h
      simpa using h.symm
    have hρ0_eq : ρ₀ = -(s₁ + s₂) := by linarith only [hc4]
    have hcubic : s₂ ^ 3 + 2 * s₁ * s₂ ^ 2 + (2 * s₁ ^ 2 - p₁ - 5) * s₂ + s₁ * p₁ = 0 := by
      rw [hρ0_eq] at hc2 hc3
      linear_combination hc2 - s₂ * hc3
    have hρ0_norm : ‖(ρ₀ : ℂ)‖ < (216 : ℝ) / 100 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith only [hρ0_eq, hs1_lo, hs1_hi, hs2_lo, hs2_hi]
    have hz1_norm_lt : ‖z₁‖ < (216 : ℝ) / 100 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      exact (Real.sqrt_lt' (by norm_num)).mpr
        (by nlinarith only [hz1_re, hs1_lo, hs1_hi, hz1_im_hi])
    have hz1c_norm_lt : ‖starRingEnd ℂ z₁‖ < (216 : ℝ) / 100 := by
      rw [Complex.norm_conj]; exact hz1_norm_lt
    have hz3_norm_lt : ‖z₃‖ < (216 : ℝ) / 100 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      exact (Real.sqrt_lt' (by norm_num)).mpr
        (by nlinarith only [hz3_re, hs2_lo, hs2_hi, hz3_im_hi])
    have hz3c_norm_lt : ‖starRingEnd ℂ z₃‖ < (216 : ℝ) / 100 := by
      rw [Complex.norm_conj]; exact hz3_norm_lt
    have hroot_cases : ∀ ζ : ℂ, (polyF45 ℂ).IsRoot ζ →
        ζ = (ρ₀ : ℂ) ∨ ζ = z₁ ∨ ζ = starRingEnd ℂ z₁ ∨ ζ = z₃ ∨ ζ = starRingEnd ℂ z₃ := by
      intro ζ hζ
      rw [Polynomial.IsRoot.def, hF_zfac] at hζ
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        mul_eq_zero, sub_eq_zero] at hζ
      tauto
    have hroot_norm : ∀ ζ : ℂ, (polyF45 ℂ).IsRoot ζ → ‖ζ‖ < (216 : ℝ) / 100 := by
      intro ζ hζ
      rcases hroot_cases ζ hζ with rfl | rfl | rfl | rfl | rfl
      · exact hρ0_norm
      · exact hz1_norm_lt
      · exact hz1c_norm_lt
      · exact hz3_norm_lt
      · exact hz3c_norm_lt
    have hgap_re : ∀ x y u v : ℝ, (1 : ℝ) / 2 < x - y ∨ (1 : ℝ) / 2 < y - x →
        (1 : ℝ) / 4 < (x - y) * (x - y) + (u - v) * (u - v) := by
      intro x y u v h
      have him_nn : 0 ≤ (u - v) * (u - v) := mul_self_nonneg _
      rcases h with h | h <;> nlinarith only [h, him_nn]
    refine ⟨hcubic, fun ζ₁ ζ₂ h1 h2 hne => ?_⟩
    refine ⟨hroot_norm ζ₁ h1, hroot_norm ζ₂ h2, ?_, ?_⟩
    · rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      rcases hroot_cases ζ₁ h1 with rfl | rfl | rfl | rfl | rfl <;>
        rcases hroot_cases ζ₂ h2 with rfl | rfl | rfl | rfl | rfl
      all_goals
        try simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
        first
          | exact absurd rfl hne
          | nlinarith only [hz1_im_lo, hz3_im_lo]
          | (apply hgap_re; left; linarith only
            [hρ0_eq, hz1_re, hz3_re, hs1_lo, hs1_hi, hs2_lo, hs2_hi])
          | (apply hgap_re; right; linarith only
            [hρ0_eq, hz1_re, hz3_re, hs1_lo, hs1_hi, hs2_lo, hs2_hi])
    · have htri : ‖ζ₁ - ζ₂‖ ≤ ‖ζ₁‖ + ‖ζ₂‖ := norm_sub_le ζ₁ ζ₂
      have hlt1 := hroot_norm ζ₁ h1
      have hlt2 := hroot_norm ζ₂ h2
      have hnn : 0 ≤ ‖ζ₁ - ζ₂‖ := norm_nonneg _
      nlinarith only [htri, hlt1, hlt2, hnn]
  have hP5 := hP5_gen ρ₀ s₁ s₂ (Polynomial.aeval s₁ p45Poly) (Polynomial.aeval s₂ p45Poly) z₁ z₃
    hF_zfac hz1_re hz3_re hz1_norm hz3_norm hs1_lo hs1_hi hs2_lo hs2_hi
    hI1_lo hI1_hi hI2_lo hI2_hi
  refine ⟨hr1F, hr2F,
    ⟨s₁, s₂, hs1_root, hs2_root, hs1_lo, hs1_hi, hs2_lo, hs2_hi, hs_all,
      hI1_lo, hI1_hi, hI2_lo, hI2_hi, hP5.1⟩,
    ?_, hα_norm_all⟩
  intro τ
  let p := e.symm τ
  have heq : e p = τ := e.apply_symm_apply τ
  have hne : ρ p.1.1 ≠ ρ p.1.2 := fun h => p.2.ne (hρ_inj h)
  have hbounds := hP5.2 (ρ p.1.1) (ρ p.1.2) (hρ_root p.1.1) (hρ_root p.1.2) hne
  refine ⟨ρ p.1.1, ρ p.1.2, hρ_root p.1.1, hρ_root p.1.2, ?_, ?_,
    hbounds.1, hbounds.2.1, hbounds.2.2.1, hbounds.2.2.2⟩
  · rw [← heq, he_s]
  · rw [← heq, he_p]

end SingmastersConjecture
