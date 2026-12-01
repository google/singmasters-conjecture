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
-- Duplication compatibility of the primitive Kummer map for degree 0, 1, and 2 Mumford pairs.
theorem j45_kummer_duplication_compat (h_mum : J45MumfordRep ℚ)
    (hirred : Irreducible (polyF45 ℚ)) :
    let κ := rkummerMap45 h_mum
    ∀ D : J45 ℚ,
      κ ((2 : ℕ) • D) = rkummerPrimDouble45 (κ D) ∨
      κ ((2 : ℕ) • D) = -rkummerPrimDouble45 (κ D) := by
  intro κ D
  rcases j45_kummer_scale_prim_equiv with ⟨_, hs_scale, hs_dup⟩
  rcases j45_mumford_ideal_comp_and_reduce h_mum with ⟨hm_cong, hm_comp, _, hm_red, hm_self⟩
  set p := j45MumfordPair45 h_mum D; set a := p.1; set b := p.2
  have hred : IsReducedMumford45 a b := (Classical.choose_spec (h_mum.2.2.2 D).exists).1
  set v := rkummerRat45 a b
  have hcombine : ∀ (w : Fin 4 → ℚ) (c : ℚ), v ≠ 0 → rkummerDeltaR45 v ≠ 0 → c ≠ 0 →
      κ ((2 : ℕ) • D) = rkummerScaleInt45 w → (∀ i : Fin 4, rkummerDeltaR45 v i = c * w i) →
      κ ((2 : ℕ) • D) = rkummerPrimDouble45 (κ D) ∨
      κ ((2 : ℕ) • D) = -rkummerPrimDouble45 (κ D) := by
    intro w c hv hdv hc hκ2 hprop
    rcases hs_dup v hv hdv with h1 | h1 <;> rcases hs_scale _ w c hdv hc hprop with h2 | h2
    · exact Or.inl (by rw [hκ2, ← h2, ← h1]; rfl)
    · exact Or.inr (by rw [hκ2, show rkummerScaleInt45 w = -rkummerScaleInt45 (rkummerDeltaR45 v) by
        rw [h2, neg_neg], ← h1]; rfl)
    · exact Or.inr (by rw [hκ2, ← h2, show rkummerScaleInt45 (rkummerDeltaR45 v) =
        -rkummerPrimDouble45 (κ D) by
          change _ = -rkummerPrimDouble45 (rkummerScaleInt45 v); rw [h1, neg_neg]])
    · exact Or.inl (by rw [hκ2, show rkummerScaleInt45 w = -rkummerScaleInt45 (rkummerDeltaR45 v) by
        rw [h2, neg_neg], show -rkummerScaleInt45 (rkummerDeltaR45 v) = rkummerPrimDouble45 (κ D) by
          change _ = rkummerPrimDouble45 (rkummerScaleInt45 v); rw [h1]])
  have hdeg_le : a.natDegree ≤ 2 := hred.2.1
  interval_cases hdeg : a.natDegree
  · have ha1 : a = 1 := Polynomial.eq_one_of_monic_natDegree_zero hred.1 hdeg
    have hb0 : b = 0 := by simpa [ha1] using hred.2.2.1
    have hv : v = ![0, 0, 0, 1] := by simp only [v, rkummerRat45, hdeg, ↓reduceIte]
    have hdv : rkummerDeltaR45 v = ![0, 0, 0, 1] := by
      rw [hv]; ext i; fin_cases i <;> simp [rkummerDeltaR45, rkummerDelta1R45, rkummerDelta2R45,
        rkummerDelta3R45, rkummerDelta4R45]
    have hv_ne : v ≠ 0 := fun h0 => by have := congrFun h0 3; simp [hv] at this
    have hdv_ne : rkummerDeltaR45 v ≠ 0 := fun h0 => by have := congrFun h0 3; simp [hdv] at this
    have hI_top : j45MumfordIdeal a b = ⊤ := by
      rw [ha1, hb0, j45MumfordIdeal, Ideal.eq_top_iff_one]
      exact Ideal.subset_span (Set.mem_insert _ _)
    have hpair2 := hm_self D a b hred (by rw [hI_top, Ideal.top_mul])
    exact hcombine ![0, 0, 0, 1] 1 hv_ne hdv_ne one_ne_zero
      (by dsimp only [κ, rkummerMap45]; rw [hpair2]; exact congrArg rkummerScaleInt45 hv)
      fun i => by rw [hdv, one_mul]
  · have hv : v = ![0, 1, -a.coeff 0, (-a.coeff 0) ^ 2] := by
      simp only [v, rkummerRat45, hdeg, Nat.add_one_ne_zero, ↓reduceIte]
    have hv_ne : v ≠ 0 := fun h0 => by have := congrFun h0 1; simp [hv] at this
    rcases j45_kummer_dup_deg1_algebra hirred a b hred hdeg with
      ⟨_, ⟨ha_div, hred2⟩, ⟨h4Fu_ne, hdelta_eq⟩⟩
    set u := -a.coeff 0; set y₀ := b.coeff 0
    set F_u := (curvePoly45 ℚ).eval u; set F_u' := (curvePoly45 ℚ).derivative.eval u
    set H := Polynomial.C y₀ + Polynomial.C (F_u' / (2 * y₀)) * (Polynomial.X - Polynomial.C u)
    have hpair2 := hm_self D (a * a) H hred2 (by
      rw [← hm_cong a H b ha_div]; exact hm_comp a a H hred.1 hred.1 hred2.2.2.2)
    have haa_deg : (a * a).natDegree = 2 := by
      rw [Polynomial.natDegree_mul hred.1.ne_zero hred.1.ne_zero, hdeg]
    have hdv_ne : rkummerDeltaR45 v ≠ 0 := fun hd0 => by
      have h0 := hdelta_eq 0
      rw [hd0, Pi.zero_apply, mul_zero, show rkummerRat45 (a * a) H 0 = 1 by
        simp [rkummerRat45, haa_deg], mul_one] at h0
      exact h4Fu_ne h0.symm
    exact hcombine (rkummerRat45 (a * a) H) ((4 * F_u) / 5) hv_ne hdv_ne
      (div_ne_zero h4Fu_ne (by norm_num))
      (by dsimp only [κ, rkummerMap45]; rw [hpair2]) fun i => by linarith only [hdelta_eq i]
  · have hv_ne : v ≠ 0 := fun h0 => by
      have := congrFun h0 0; simp [v, rkummerRat45, hdeg] at this
    rcases j45_kummer_dup_deg2_algebra hirred a b hred hdeg with
      ⟨c₃, c₂, c₁, c₀, hDh_ne, ha2, hdiv_H, hfac_H, hdelta_eq⟩
    set s₁ := -a.coeff 1; set s₂ := a.coeff 0; set b₁ := b.coeff 1; set b₀ := b.coeff 0
    set D_h : ℚ := 2 * (b₁ ^ 2 * s₂ + b₁ * b₀ * s₁ + b₀ ^ 2)
    set H_num := Polynomial.C c₃ * Polynomial.X ^ 3 + Polynomial.C c₂ * Polynomial.X ^ 2 +
      Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀
    set A := Polynomial.X ^ 4 - Polynomial.C (2 * s₁) * Polynomial.X ^ 3 +
      Polynomial.C (s₁ ^ 2 + 2 * s₂) * Polynomial.X ^ 2 -
      Polynomial.C (2 * s₁ * s₂) * Polynomial.X + Polynomial.C (s₂ ^ 2)
    rcases j45_kummer_of_deg4_reduction (2 * s₁) (s₁ ^ 2 + 2 * s₂) (2 * s₁ * s₂) (s₂ ^ 2)
        c₃ c₂ c₁ c₀ D_h hDh_ne (ha2 ▸ hfac_H) with
      ⟨hz_ne, a_red, ℓ, μ, ha_red_monic, ha_red_deg, hℓ_ne, hμ_ne, hred_fac, hz_eq⟩
    set H := Polynomial.C D_h⁻¹ * H_num
    have hdiv_Hb : a ∣ H - b := by
      rcases hdiv_H with ⟨q, hq⟩
      refine ⟨Polynomial.C D_h⁻¹ * q, ?_⟩
      have hc : Polynomial.C D_h⁻¹ * Polynomial.C D_h = (1 : Polynomial ℚ) := by
        rw [← map_mul, inv_mul_cancel₀ hDh_ne, map_one]
      dsimp only [H]; linear_combination Polynomial.C D_h⁻¹ * hq + b * hc
    have hA_dvd : a * a ∣ curvePoly45 ℚ - H ^ 2 :=
      ⟨-(Polynomial.C ℓ * a_red), by rw [← sq, ha2]; linear_combination -hred_fac⟩
    have hpair2 := hm_red D A a_red H ℓ (by rw [← ha2, sq]; exact hred.1.mul hred.1)
      ha_red_monic ha_red_deg hℓ_ne
      (by rw [← hm_cong a H b hdiv_Hb, hm_comp a a H hred.1 hred.1 hA_dvd, ← sq, ha2]) hred_fac
    have hdv_ne : rkummerDeltaR45 v ≠ 0 := fun hd0 => hz_ne <| funext fun i => by
      have hi := hdelta_eq i; rw [hd0, Pi.zero_apply, mul_zero] at hi
      rw [Pi.zero_apply]; linarith only [hi]
    exact hcombine (rkummerRat45 a_red ((-H) %ₘ a_red)) ((4 * μ) / 125) hv_ne hdv_ne
      (div_ne_zero (mul_ne_zero (by norm_num) hμ_ne) (by norm_num))
      (by dsimp only [κ, rkummerMap45]; rw [hpair2])
      fun i => by linarith only [hdelta_eq i, hz_eq i]

end SingmastersConjecture
