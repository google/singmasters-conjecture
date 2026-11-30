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
public import SingmastersConjecture.FourFive.Jacobian.Defs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Defs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.ScalePrimEquiv
public import SingmastersConjecture.FourFive.Jacobian.Kummer.IdealCompReduce
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Deg4Reduction
public import SingmastersConjecture.FourFive.Jacobian.Kummer.DupDeg1
public import SingmastersConjecture.FourFive.Jacobian.Kummer.DupDeg2

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 1000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_kummer_duplication_compat (h_mum : J45MumfordRep ℚ)
    (hirred : Irreducible (polyF45 ℚ)) :
    let κ := rkummerMap45 h_mum
    ∀ D : J45 ℚ,
      κ ((2 : ℕ) • D) = rkummerPrimDouble45 (κ D) ∨
      κ ((2 : ℕ) • D) = -rkummerPrimDouble45 (κ D) :=
by
  intro κ D
  rcases j45_kummer_scale_prim_equiv with ⟨_, hs_scale, hs_dup⟩
  rcases j45_mumford_ideal_comp_and_reduce h_mum with ⟨hm_cong, hm_comp, _, hm_red, hm_self⟩
  set p := j45MumfordPair45 h_mum D
  set a := p.1
  set b := p.2
  have hred : IsReducedMumford45 a b := (Classical.choose_spec (h_mum.2.2.2 D).exists).1
  set v := rkummerRat45 a b
  have hκD : κ D = rkummerScaleInt45 v := rfl
  have hdeg_le : a.natDegree ≤ 2 := hred.2.1
  interval_cases hdeg : a.natDegree
  · have ha1 : a = 1 := Polynomial.eq_one_of_monic_natDegree_zero hred.1 hdeg
    have hb0 : b = 0 := by
      have hdeg_b : b.degree < (1 : Polynomial ℚ).degree := by simpa [ha1] using hred.2.2.1
      by_contra hb_ne
      have h0 : (0 : WithBot ℕ) ≤ b.degree := by
        rw [Polynomial.degree_eq_natDegree hb_ne]
        exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
      rw [Polynomial.degree_one] at hdeg_b
      exact not_le_of_gt hdeg_b h0
    have hv : v = ![0, 0, 0, 1] := by
      simp only [v, rkummerRat45, hdeg, ↓reduceIte]
    have hv_ne : v ≠ 0 := by
      intro h0
      have h3 := congrFun h0 3
      rw [hv] at h3
      simp at h3
    have hdv : rkummerDeltaR45 v = ![0, 0, 0, 1] := by
      rw [hv]
      ext i
      fin_cases i <;>
        simp [rkummerDeltaR45, rkummerDelta1R45, rkummerDelta2R45,
          rkummerDelta3R45, rkummerDelta4R45]
    have hdv_ne : rkummerDeltaR45 v ≠ 0 := by
      intro h0
      have h3 := congrFun h0 3
      rw [hdv] at h3
      simp at h3
    have hI_top : j45MumfordIdeal a b = ⊤ := by
      rw [ha1, hb0, j45MumfordIdeal, Ideal.eq_top_iff_one]
      exact Ideal.subset_span (Set.mem_insert _ _)
    have hmul : j45MumfordIdeal a b * j45MumfordIdeal a b = j45MumfordIdeal a b := by
      rw [hI_top, Ideal.top_mul]
    have hpair2 : j45MumfordPair45 h_mum ((2 : ℕ) • D) = (a, b) :=
      hm_self D a b hred hmul
    have hκ2 : κ ((2 : ℕ) • D) = rkummerScaleInt45 ![0, 0, 0, 1] := by
      dsimp only [κ, rkummerMap45]
      rw [hpair2]
      exact congrArg rkummerScaleInt45 hv
    rcases hs_dup v hv_ne hdv_ne with h | h
    · left
      rw [hκ2, hκD, h, hdv]
    · right
      rw [hκ2, hκD, h, hdv, neg_neg]
  · have hv : v = ![0, 1, -a.coeff 0, (-a.coeff 0) ^ 2] := by
      simp only [v, rkummerRat45, hdeg, Nat.add_one_ne_zero, ↓reduceIte]
    have hv_ne : v ≠ 0 := by
      intro h0
      have h1 := congrFun h0 1
      rw [hv] at h1
      simp at h1
    rcases j45_kummer_dup_deg1_algebra hirred a b hred hdeg with
      ⟨_, ⟨ha_div, hred2⟩, ⟨h4Fu_ne, hdelta_eq⟩⟩
    set u : ℚ := -a.coeff 0
    set y₀ : ℚ := b.coeff 0
    set F_u : ℚ := (curvePoly45 ℚ).eval u
    set F_u' : ℚ := (curvePoly45 ℚ).derivative.eval u
    set H : Polynomial ℚ :=
      Polynomial.C y₀ + Polynomial.C (F_u' / (2 * y₀)) * (Polynomial.X - Polynomial.C u)
    have hI_cong : j45MumfordIdeal a b = j45MumfordIdeal a H := (hm_cong a H b ha_div).symm
    have hI_mul : j45MumfordIdeal a b * j45MumfordIdeal a b = j45MumfordIdeal (a * a) H := by
      rw [hI_cong]
      exact hm_comp a a H hred.1 hred.1 hred2.2.2.2
    have hpair2 : j45MumfordPair45 h_mum ((2 : ℕ) • D) = (a * a, H) :=
      hm_self D (a * a) H hred2 hI_mul
    have hκ2 : κ ((2 : ℕ) • D) = rkummerScaleInt45 (rkummerRat45 (a * a) H) := by
      dsimp only [κ, rkummerMap45]
      rw [hpair2]
    have haa_deg : (a * a).natDegree = 2 := by
      rw [Polynomial.natDegree_mul hred.1.ne_zero hred.1.ne_zero, hdeg]
    have hr0 : rkummerRat45 (a * a) H 0 = 1 := by
      simp [rkummerRat45, haa_deg]
    have hdv_ne : rkummerDeltaR45 v ≠ 0 := by
      have h0 := hdelta_eq 0
      rw [hr0, mul_one] at h0
      intro hd0
      rw [hd0, Pi.zero_apply, mul_zero] at h0
      exact h4Fu_ne h0.symm
    have hprop : ∀ i : Fin 4, rkummerDeltaR45 v i = ((4 * F_u) / 5) * rkummerRat45 (a * a) H i := by
      intro i
      linarith only [hdelta_eq i]
    have hc_ne : (4 * F_u) / 5 ≠ 0 := div_ne_zero h4Fu_ne (by norm_num)
    rcases hs_dup v hv_ne hdv_ne with h1 | h1 <;>
      rcases hs_scale (rkummerDeltaR45 v) (rkummerRat45 (a * a) H) ((4 * F_u) / 5)
        hdv_ne hc_ne hprop with h2 | h2
    · left; rw [hκ2, hκD, h1, h2]
    · right; rw [hκ2, hκD, h1, h2, neg_neg]
    · right; rw [hκ2, hκD, h1, h2, neg_neg]
    · left; rw [hκ2, hκD, h1, h2, neg_neg]
  · have hv0 : v 0 = 1 := by
      simp [v, rkummerRat45, hdeg]
    have hv_ne : v ≠ 0 := by
      intro h0
      rw [h0, Pi.zero_apply] at hv0
      exact zero_ne_one hv0
    rcases j45_kummer_dup_deg2_algebra hirred a b hred hdeg with
      ⟨c₃, c₂, c₁, c₀, hDh_ne, ha2, hdiv_H, hfac_H, hdelta_eq⟩
    set s₁ : ℚ := -a.coeff 1
    set s₂ : ℚ := a.coeff 0
    set b₁ : ℚ := b.coeff 1
    set b₀ : ℚ := b.coeff 0
    set N_b : ℚ := b₁ ^ 2 * s₂ + b₁ * b₀ * s₁ + b₀ ^ 2
    set D_h : ℚ := 2 * N_b
    set H_num : Polynomial ℚ :=
      Polynomial.C c₃ * Polynomial.X ^ 3 + Polynomial.C c₂ * Polynomial.X ^ 2 +
        Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀
    set E₁ : ℚ := 2 * s₁
    set E₂ : ℚ := s₁ ^ 2 + 2 * s₂
    set E₃ : ℚ := 2 * s₁ * s₂
    set E₄ : ℚ := s₂ ^ 2
    set A : Polynomial ℚ :=
      Polynomial.X ^ 4 - Polynomial.C E₁ * Polynomial.X ^ 3 +
        Polynomial.C E₂ * Polynomial.X ^ 2 - Polynomial.C E₃ * Polynomial.X + Polynomial.C E₄
    set z₁ : ℚ := c₃ ^ 2
    set z₂ : ℚ := 5 * D_h ^ 2 - 2 * c₃ * c₂ - E₁ * c₃ ^ 2
    set z₃ : ℚ := c₂ ^ 2 + 2 * c₃ * c₁ - E₁ * z₂ - E₂ * c₃ ^ 2
    set W : ℚ := E₁ * c₂ * c₃ + E₂ * c₃ ^ 2 - c₁ * c₃ + c₂ ^ 2
    set rest : ℚ :=
      -E₁ * E₂ * c₃ ^ 2 - E₁ * c₂ ^ 2 - 5 * E₁ * c₃ ^ 2 + 5 * E₂ * D_h ^ 2 -
        4 * E₂ * c₂ * c₃ + 25 * D_h ^ 2 + 2 * c₁ * c₂ - 10 * c₂ * c₃
    set z₄ : ℚ := W ^ 2 / (5 * D_h ^ 2) + rest
    set z : Fin 4 → ℚ := ![z₁, z₂, z₃, z₄]
    have hfac_A : H_num ^ 2 - Polynomial.C D_h ^ 2 * curvePoly45 ℚ =
        A * (Polynomial.C z₁ * Polynomial.X ^ 2 - Polynomial.C z₂ * Polynomial.X +
          Polynomial.C z₃) := by
      rw [← ha2]
      exact hfac_H
    rcases j45_kummer_of_deg4_reduction E₁ E₂ E₃ E₄ c₃ c₂ c₁ c₀ D_h hDh_ne hfac_A with
      ⟨hz_ne, a_red, ℓ, μ, ha_red_monic, ha_red_deg, hℓ_ne, hμ_ne, hred_fac, hz_eq⟩
    set H : Polynomial ℚ := Polynomial.C D_h⁻¹ * H_num
    have hdiv_Hb : a ∣ H - b := by
      rcases hdiv_H with ⟨q, hq⟩
      refine ⟨Polynomial.C D_h⁻¹ * q, ?_⟩
      calc H - b = Polynomial.C D_h⁻¹ * H_num - Polynomial.C D_h⁻¹ * (Polynomial.C D_h * b) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hDh_ne, map_one, one_mul]
        _ = Polynomial.C D_h⁻¹ * (H_num - Polynomial.C D_h * b) := by ring
        _ = Polynomial.C D_h⁻¹ * (a * q) := by rw [hq]
        _ = a * (Polynomial.C D_h⁻¹ * q) := by ring
    have hI_cong : j45MumfordIdeal a b = j45MumfordIdeal a H := (hm_cong a H b hdiv_Hb).symm
    have hA_dvd : a * a ∣ curvePoly45 ℚ - H ^ 2 := by
      refine ⟨-(Polynomial.C ℓ * a_red), ?_⟩
      have h1 : curvePoly45 ℚ - H ^ 2 = -(H ^ 2 - curvePoly45 ℚ) := by ring
      have hred_fac' : H ^ 2 - curvePoly45 ℚ = A * (Polynomial.C ℓ * a_red) := hred_fac
      rw [h1, hred_fac', ← ha2, sq]
      ring
    have hI_mul : j45MumfordIdeal a b * j45MumfordIdeal a b = j45MumfordIdeal A H := by
      rw [hI_cong, hm_comp a a H hred.1 hred.1 hA_dvd, ← sq, ha2]
    have hA_monic : A.Monic := by
      rw [← ha2, sq]
      exact hred.1.mul hred.1
    have hpair2 : j45MumfordPair45 h_mum ((2 : ℕ) • D) = (a_red, (-H) %ₘ a_red) :=
      hm_red D A a_red H ℓ hA_monic ha_red_monic ha_red_deg hℓ_ne hI_mul hred_fac
    have hκ2 : κ ((2 : ℕ) • D) = rkummerScaleInt45 (rkummerRat45 a_red ((-H) %ₘ a_red)) := by
      dsimp only [κ, rkummerMap45]
      rw [hpair2]
    have hdv_ne : rkummerDeltaR45 v ≠ 0 := by
      intro hd0
      apply hz_ne
      ext i
      have hi := hdelta_eq i
      rw [hd0, Pi.zero_apply, mul_zero] at hi
      have hzi : z i = 0 := by linarith only [hi]
      simpa [z, z₁, z₂, z₃, z₄, W, rest] using hzi
    have hprop : ∀ i : Fin 4, rkummerDeltaR45 v i = ((4 * μ) / 125) *
        rkummerRat45 a_red ((-H) %ₘ a_red) i := by
      intro i
      have h1 := hdelta_eq i
      have h2 := hz_eq i
      linarith only [h1, h2]
    have hc_ne : (4 * μ) / 125 ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hμ_ne) (by norm_num)
    rcases hs_dup v hv_ne hdv_ne with h1 | h1 <;>
      rcases hs_scale (rkummerDeltaR45 v) (rkummerRat45 a_red ((-H) %ₘ a_red)) ((4 * μ) / 125)
        hdv_ne hc_ne hprop with h2 | h2
    · left; rw [hκ2, hκD, h1, h2]
    · right; rw [hκ2, hκD, h1, h2, neg_neg]
    · right; rw [hκ2, hκD, h1, h2, neg_neg]
    · left; rw [hκ2, hκD, h1, h2, neg_neg]

end SingmastersConjecture
