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

Proves `quintic_signature_1_2`: `K45 = ℚ(θ)` has `1` real place and `2` complex places.
-/

@[expose] public section

namespace SingmastersConjecture

/-- `K45 = ℚ(θ)` has signature `(1, 2)`: one real embedding and two pairs of complex embeddings. -/
theorem quintic_signature_1_2 [Fact (Irreducible (polyF45 ℚ))] :
    NumberField.InfinitePlace.nrRealPlaces K45 = 1 ∧
    NumberField.InfinitePlace.nrComplexPlaces K45 = 2 :=
by
  have hlowQ : (-(5 : Polynomial ℚ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5).natDegree < 5 := by
    compute_degree!
  have hdegQ : (polyF45 ℚ).natDegree = 5 := by
    have heqQ : polyF45 ℚ = Polynomial.X ^ 5 +
        (-(5 : Polynomial ℚ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5) := by
      simp only [polyF45]; ring
    rw [heqQ, Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_X_pow]; exact hlowQ), Polynomial.natDegree_X_pow]
  have hfQ_ne : polyF45 ℚ ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hdegQ; omega
  have h_finrank : Module.finrank ℚ K45 = 5 := by
    let pb := AdjoinRoot.powerBasis hfQ_ne
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hdegQ]
  have hEvalR : ∀ x : ℝ, (polyF45 ℝ).eval x = x ^ 5 - 5 * x ^ 3 + 4 * x + 5 := by
    intro x
    simp only [polyF45, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
  have hpos : ∀ x : ℝ, -2 ≤ x → 0 < (polyF45 ℝ).eval x := by
    intro x hx
    rw [hEvalR]
    by_cases h2 : 2 ≤ x
    · have hfac : x ^ 5 - 5 * x ^ 3 + 4 * x + 5 = x * (x ^ 2 - 1) * (x ^ 2 - 4) + 5 := by ring
      rw [hfac]
      have hx0 : 0 ≤ x := by linarith
      have h1 : 0 ≤ x ^ 2 - 1 := by nlinarith
      have h4 : 0 ≤ x ^ 2 - 4 := by nlinarith
      have hprod : 0 ≤ x * (x ^ 2 - 1) * (x ^ 2 - 4) := by positivity
      linarith
    · by_cases h1 : 1 ≤ x
      · have hfac : x ^ 5 - 5 * x ^ 3 + 4 * x + 5 =
            5 - x * ((x ^ 2 - 1) * (4 - x ^ 2)) := by ring
        rw [hfac]
        have ht1 : 0 ≤ x ^ 2 - 1 := by nlinarith
        have ht4 : 0 ≤ 4 - x ^ 2 := by nlinarith
        have hq_nn : 0 ≤ (x ^ 2 - 1) * (4 - x ^ 2) := mul_nonneg ht1 ht4
        have hq_le : (x ^ 2 - 1) * (4 - x ^ 2) ≤ 9 / 4 := by
          have hsq : (x ^ 2 - 1) * (4 - x ^ 2) = 9 / 4 - (x ^ 2 - 5 / 2) ^ 2 := by ring
          nlinarith [sq_nonneg (x ^ 2 - 5 / 2)]
        have hmul : x * ((x ^ 2 - 1) * (4 - x ^ 2)) ≤ 2 * (9 / 4) :=
          mul_le_mul (by linarith) hq_le hq_nn (by norm_num)
        linarith
      · by_cases h0 : 0 ≤ x
        · have hfac : x ^ 5 - 5 * x ^ 3 + 4 * x + 5 = x * (1 - x ^ 2) * (4 - x ^ 2) + 5 := by ring
          rw [hfac]
          have ha : 0 ≤ 1 - x ^ 2 := by nlinarith
          have hb : 0 ≤ 4 - x ^ 2 := by nlinarith
          have hprod : 0 ≤ x * (1 - x ^ 2) * (4 - x ^ 2) := by positivity
          linarith
        · by_cases hm1 : -1 ≤ x
          · have hfac : x ^ 5 - 5 * x ^ 3 + 4 * x + 5 =
                5 - (-x) * ((1 - x ^ 2) * (4 - x ^ 2)) := by ring
            rw [hfac]
            have hnx1 : -x ≤ 1 := by linarith
            have ha0 : 0 ≤ 1 - x ^ 2 := by nlinarith
            have ha1 : 1 - x ^ 2 ≤ 1 := by nlinarith
            have hb0 : 0 ≤ 4 - x ^ 2 := by nlinarith
            have hb4 : 4 - x ^ 2 ≤ 4 := by nlinarith
            have hab0 : 0 ≤ (1 - x ^ 2) * (4 - x ^ 2) := mul_nonneg ha0 hb0
            have hab4 : (1 - x ^ 2) * (4 - x ^ 2) ≤ 1 * 4 :=
              mul_le_mul ha1 hb4 hb0 (by norm_num)
            have hmul : (-x) * ((1 - x ^ 2) * (4 - x ^ 2)) ≤ 1 * (1 * 4) :=
              mul_le_mul hnx1 hab4 hab0 (by norm_num)
            linarith
          · have hfac : x ^ 5 - 5 * x ^ 3 + 4 * x + 5 =
                (-x) * (x ^ 2 - 1) * (4 - x ^ 2) + 5 := by ring
            rw [hfac]
            have hnx0 : 0 ≤ -x := by linarith
            have ha : 0 ≤ x ^ 2 - 1 := by nlinarith
            have hb : 0 ≤ 4 - x ^ 2 := by nlinarith
            have hprod : 0 ≤ (-x) * (x ^ 2 - 1) * (4 - x ^ 2) := by positivity
            linarith
  have hmono : ∀ x y : ℝ, x < y → y ≤ -2 → (polyF45 ℝ).eval x < (polyF45 ℝ).eval y := by
    intro x y hxy hy
    rw [hEvalR, hEvalR]
    set u : ℝ := -2 - x
    set v : ℝ := -2 - y
    have hv : 0 ≤ v := by linarith
    have huv : 0 < u - v := by linarith
    have hu : 0 ≤ u := by linarith
    let Q : ℝ := u ^ 4 + u ^ 3 * v + 10 * u ^ 3 + u ^ 2 * v ^ 2 + 10 * u ^ 2 * v +
      35 * u ^ 2 + u * v ^ 3 + 10 * u * v ^ 2 + 35 * u * v + 50 * u +
      v ^ 4 + 10 * v ^ 3 + 35 * v ^ 2 + 50 * v + 24
    have hdiff : (y ^ 5 - 5 * y ^ 3 + 4 * y + 5) - (x ^ 5 - 5 * x ^ 3 + 4 * x + 5) =
        (u - v) * Q := by
      simp only [Q, u, v]
      ring
    have hQ : 0 < Q := by
      simp only [Q]
      positivity
    have hprod : 0 < (u - v) * Q := mul_pos huv hQ
    linarith
  have hex_root : ∃ ρ₀ : ℝ, (polyF45 ℝ).eval ρ₀ = 0 ∧
      ∀ x : ℝ, (polyF45 ℝ).eval x = 0 → x = ρ₀ := by
    have hm3 : (polyF45 ℝ).eval (-3) = -115 := by rw [hEvalR]; norm_num
    have hm2 : (polyF45 ℝ).eval (-2) = 5 := by rw [hEvalR]; norm_num
    have hcont : ContinuousOn (fun x : ℝ => (polyF45 ℝ).eval x) (Set.Icc (-3 : ℝ) (-2)) :=
      (Polynomial.continuous (polyF45 ℝ)).continuousOn
    have h0mem : (0 : ℝ) ∈ Set.Icc ((polyF45 ℝ).eval (-3)) ((polyF45 ℝ).eval (-2)) := by
      rw [hm3, hm2]; norm_num
    rcases intermediate_value_Icc (by norm_num : (-3 : ℝ) ≤ -2) hcont h0mem with ⟨ρ₀, _, hρ₀⟩
    refine ⟨ρ₀, hρ₀, ?_⟩
    intro x hx
    have hρ_lt : ρ₀ < -2 := by
      by_contra hge
      push Not at hge
      linarith [hpos ρ₀ hge, hρ₀]
    have hx_lt : x < -2 := by
      by_contra hge
      push Not at hge
      linarith [hpos x hge, hx]
    rcases lt_trichotomy x ρ₀ with hlt | heq | hgt
    · linarith [hmono x ρ₀ hlt hρ_lt.le, hx, hρ₀]
    · exact heq
    · linarith [hmono ρ₀ x hgt hx_lt.le, hx, hρ₀]
  rcases hex_root with ⟨ρ₀, hρ₀, hρ₀_uniq⟩
  have h_eval₂ : Polynomial.eval₂ (Rat.castHom ℝ) ρ₀ (polyF45 ℚ) = 0 := by
    simp only [polyF45, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat]
    simpa [hEvalR] using hρ₀
  let ψ₀ : K45 →+* ℝ := AdjoinRoot.lift (Rat.castHom ℝ) ρ₀ h_eval₂
  let φ₀ : K45 →+* ℂ := Complex.ofRealHom.comp ψ₀
  have hφ₀_root : φ₀ theta45 = (ρ₀ : ℂ) := by
    simp only [φ₀, ψ₀, theta45, RingHom.comp_apply, AdjoinRoot.lift_root, Complex.ofRealHom_eq_coe]
  have hφ₀_real : NumberField.ComplexEmbedding.IsReal φ₀ := by
    rw [NumberField.ComplexEmbedding.isReal_iff]
    apply RingHom.ext
    intro z
    rw [NumberField.ComplexEmbedding.conjugate_coe_eq]
    simp only [φ₀, RingHom.comp_apply, Complex.ofRealHom_eq_coe, Complex.conj_ofReal]
  have hθ_rel : theta45 ^ 5 - 5 * theta45 ^ 3 + 4 * theta45 + 5 = 0 := by
    have h : Polynomial.eval₂ (AdjoinRoot.of (polyF45 ℚ)) theta45
        (Polynomial.X ^ 5 - 5 * Polynomial.X ^ 3 + 4 * Polynomial.X + 5) = 0 :=
      AdjoinRoot.eval₂_root (polyF45 ℚ)
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat] at h
    exact h
  have hreal_uniq : ∀ (ψ : K45 →+* ℂ), NumberField.ComplexEmbedding.IsReal ψ → ψ = φ₀ := by
    intro ψ hψ
    let ψR : K45 →+* ℝ := hψ.embedding
    have hψR_root : (polyF45 ℝ).eval (ψR theta45) = 0 := by
      rw [hEvalR]
      have h := congrArg ψR hθ_rel
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at h
      exact h
    have hψR_eq : ψR theta45 = ρ₀ := hρ₀_uniq (ψR theta45) hψR_root
    have hψ_root : ψ theta45 = φ₀ theta45 := by
      rw [hφ₀_root, ← hψR_eq]
      exact (NumberField.ComplexEmbedding.IsReal.coe_embedding_apply hψ theta45).symm
    exact AdjoinRoot.ringHom_ext (RingHom.ext_rat _ _) hψ_root
  classical
  have h_real : NumberField.InfinitePlace.nrRealPlaces K45 = 1 := by
    rw [← NumberField.InfinitePlace.card_real_embeddings K45, Fintype.card_eq_one_iff]
    refine ⟨⟨φ₀, hφ₀_real⟩, fun ⟨ψ, hψ⟩ => Subtype.ext (hreal_uniq ψ hψ)⟩
  have h_cplx : NumberField.InfinitePlace.nrComplexPlaces K45 = 2 := by
    have h_tot : Fintype.card (K45 →+* ℂ) = 5 := by
      rw [NumberField.Embeddings.card K45 ℂ, h_finrank]
    have h_compl :
        Fintype.card { φ : K45 →+* ℂ // ¬ NumberField.ComplexEmbedding.IsReal φ } =
        Fintype.card (K45 →+* ℂ) -
        Fintype.card { φ : K45 →+* ℂ // NumberField.ComplexEmbedding.IsReal φ } :=
      Fintype.card_subtype_compl (fun φ : K45 →+* ℂ => NumberField.ComplexEmbedding.IsReal φ)
    have h_ce : 2 * NumberField.InfinitePlace.nrComplexPlaces K45 =
        Fintype.card { φ : K45 →+* ℂ // ¬ NumberField.ComplexEmbedding.IsReal φ } := by
      convert (NumberField.InfinitePlace.card_complex_embeddings K45).symm
    have h_re : NumberField.InfinitePlace.nrRealPlaces K45 =
        Fintype.card { φ : K45 →+* ℂ // NumberField.ComplexEmbedding.IsReal φ } := by
      convert (NumberField.InfinitePlace.card_real_embeddings K45).symm
    omega
  exact ⟨h_real, h_cplx⟩

end SingmastersConjecture
