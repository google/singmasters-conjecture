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
public import SingmastersConjecture.FourFive.Jacobian.Kummer.SharedRoot.Defs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.SharedRoot.ScaleClassBridge
public import SingmastersConjecture.FourFive.Jacobian.Kummer.SharedRoot.PolyClassify
public import SingmastersConjecture.FourFive.Jacobian.Kummer.SharedRoot.Case1
public import SingmastersConjecture.FourFive.Jacobian.Kummer.SharedRoot.Case2a
public import SingmastersConjecture.FourFive.Jacobian.Kummer.SharedRoot.Case2bSetupTop3
public import SingmastersConjecture.FourFive.Jacobian.Kummer.SharedRoot.Row4

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 1000000 in
-- Shared-root degree-2 biquadratic identity assembling Cases 1, 2a, and 2b
theorem j45_kummer_biquadratic_shared_root_deg2 (h_mum : J45MumfordRep ℚ)
    (hirred : Irreducible (polyF45 ℚ))
    (h_quartic : ∀ D : J45 ℚ, rkummerQuartic45 (rkummerMap45 h_mum D) = 0)
    (h_neg : ∀ D : J45 ℚ, rkummerMap45 h_mum (-D) = rkummerMap45 h_mum D)
    (h_dup : ∀ D : J45 ℚ,
      rkummerMap45 h_mum ((2 : ℕ) • D) = rkummerPrimDouble45 (rkummerMap45 h_mum D) ∨
      rkummerMap45 h_mum ((2 : ℕ) • D) = -rkummerPrimDouble45 (rkummerMap45 h_mum D))
    (D₁ D₂ : J45 ℚ)
    (hdeg1 : (j45MumfordPair45 h_mum D₁).1.natDegree = 2)
    (hdeg2 : (j45MumfordPair45 h_mum D₂).1.natDegree = 2)
    (hnotcop : ¬ IsCoprime (j45MumfordPair45 h_mum D₁).1 (j45MumfordPair45 h_mum D₂).1)
    (hne1 : D₁ ≠ D₂) (hne2 : D₁ ≠ -D₂) :
    ∃ lam : ℚ, ∀ i j : Fin 4,
      ((rkummerMap45 h_mum (D₁ + D₂) i : ℚ) * (rkummerMap45 h_mum (D₁ - D₂) j : ℚ) +
       (rkummerMap45 h_mum (D₁ + D₂) j : ℚ) * (rkummerMap45 h_mum (D₁ - D₂) i : ℚ)) =
        2 * lam * rkummerBiquad45 i j
          (fun t => (rkummerMap45 h_mum D₁ t : ℚ))
          (fun t => (rkummerMap45 h_mum D₂ t : ℚ)) := by
  have _ := h_dup
  rcases j45_kummer_scale_prim_equiv with ⟨hs_prim, _, _⟩
  rcases j45_mumford_ideal_comp_and_reduce h_mum with ⟨hm_cong, hm_comp, hm_red, _, _⟩
  rcases j45_kummer_biquad_scale_and_class_bridge h_mum with
    ⟨hb_symm_ij, hb_symm_xy, _, hq_hom, hb_transfer,
     hpair_spec, hcls_inj, hcls_neg, hcls_add, hcls_strip, hpair_of_cls, hpair_of_red,
     hrat_dist, hrat_dbl⟩
  let Target (A B : J45 ℚ) : Prop :=
    ∃ lam : ℚ, ∀ i j : Fin 4,
      ((rkummerMap45 h_mum (A + B) i : ℚ) * (rkummerMap45 h_mum (A - B) j : ℚ) +
       (rkummerMap45 h_mum (A + B) j : ℚ) * (rkummerMap45 h_mum (A - B) i : ℚ)) =
        2 * lam * rkummerBiquad45 i j
          (fun t => (rkummerMap45 h_mum A t : ℚ)) (fun t => (rkummerMap45 h_mum B t : ℚ))
  have htarget_symm : ∀ A B : J45 ℚ, Target B A → Target A B := fun A B ⟨lam, hlam⟩ =>
    ⟨lam, fun i j => by
      rw [add_comm A B, show A - B = -(B - A) from (neg_sub B A).symm, h_neg (B - A),
        hb_symm_xy i j]; exact hlam i j⟩
  have htarget_neg_right : ∀ A B : J45 ℚ, Target A (-B) → Target A B := fun A B ⟨lam, hlam⟩ =>
    ⟨lam, fun i j => by
      have h := hlam i j
      rw [← sub_eq_add_neg, sub_neg_eq_add, h_neg B] at h; rw [← h]; ring⟩
  have hk_scale : ∀ D : J45 ℚ, ∃ α : ℚ, α ≠ 0 ∧ ∀ i : Fin 4,
      (rkummerMap45 h_mum D i : ℚ) =
        α * rkummerRat45 (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2 i := fun D => by
    rcases hs_prim _ (hpair_spec D).2.2 with ⟨_, α, hα, h⟩; exact ⟨α, hα.ne', h⟩
  have hquartic_rat : ∀ D : J45 ℚ,
      rkummerQuarticR45
        (rkummerRat45 (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2) = 0 := fun D => by
    rcases hk_scale D with ⟨α, hα, hα_eq⟩
    have hq_rat : rkummerQuarticR45 (fun t => (rkummerMap45 h_mum D t : ℚ)) = 0 := by
      have : rkummerQuarticR45 (fun t => (rkummerMap45 h_mum D t : ℚ)) =
          ((rkummerQuartic45 (rkummerMap45 h_mum D) : ℤ) : ℚ) := by
        simp only [rkummerQuarticR45, rkummerQuartic45]; push_cast; rfl
      rw [this, h_quartic D, Int.cast_zero]
    rw [show (fun t => (rkummerMap45 h_mum D t : ℚ)) = _ from funext hα_eq, hq_hom] at hq_rat
    exact (mul_eq_zero.mp hq_rat).resolve_left (pow_ne_zero 4 hα)
  have hx_sub_ne : ∀ r : ℚ, (⟨Polynomial.X - Polynomial.C r, 0⟩ : CoordRing45 ℚ) ≠ 0 :=
    fun r h0 => Polynomial.X_sub_C_ne_zero r (congrArg QuadraticAlgebra.re h0)
  have hpt_canc : ∀ r y : ℚ, y ^ 2 = (curvePoly45 ℚ).eval r →
      j45MumfordIdeal (Polynomial.X - Polynomial.C r) (Polynomial.C y) *
      j45MumfordIdeal (Polynomial.X - Polynomial.C r) (-Polynomial.C y) =
        Ideal.span {(⟨Polynomial.X - Polynomial.C r, 0⟩ : CoordRing45 ℚ)} := fun r y hy =>
    h_mum.2.2.1 _ _ (Polynomial.monic_X_sub_C r) <| by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_C, hy, sub_self]
  have hI_dist : ∀ (r₁ r₂ y₁ y₂ : ℚ) (b : Polynomial ℚ),
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) ∣
        curvePoly45 ℚ - b ^ 2 → b.eval r₁ = y₁ → b.eval r₂ = y₂ →
      j45MumfordIdeal ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) b =
        j45MumfordIdeal (Polynomial.X - Polynomial.C r₁) (Polynomial.C y₁) *
        j45MumfordIdeal (Polynomial.X - Polynomial.C r₂) (Polynomial.C y₂) := by
    intro r₁ r₂ y₁ y₂ b hdvd hr1 hr2
    rw [← hm_comp _ _ b (Polynomial.monic_X_sub_C r₁) (Polynomial.monic_X_sub_C r₂) hdvd]
    have h1 : Polynomial.X - Polynomial.C r₁ ∣ b - Polynomial.C y₁ := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_C, hr1, sub_self]
    have h2 : Polynomial.X - Polynomial.C r₂ ∣ b - Polynomial.C y₂ := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_C, hr2, sub_self]
    rw [hm_cong _ b _ h1, hm_cong _ b _ h2]
  have hI_dbl : ∀ (r y : ℚ) (H : Polynomial ℚ),
      (Polynomial.X - Polynomial.C r) ^ 2 ∣ curvePoly45 ℚ - H ^ 2 →
      Polynomial.X - Polynomial.C r ∣ H - Polynomial.C y →
      j45MumfordIdeal ((Polynomial.X - Polynomial.C r) ^ 2) H =
        j45MumfordIdeal (Polynomial.X - Polynomial.C r) (Polynomial.C y) *
        j45MumfordIdeal (Polynomial.X - Polynomial.C r) (Polynomial.C y) := by
    intro r y H hdvd h1
    rw [sq, ← hm_comp _ _ H (Polynomial.monic_X_sub_C r) (Polynomial.monic_X_sub_C r)
      (by rwa [← sq]), hm_cong _ H _ h1]
  have hdeg4_pair : ∀ (A B : J45 ℚ) (A_cl H_cl a_red : Polynomial ℚ) (D_cl ℓ : ℚ),
      D_cl ≠ 0 → ℓ ≠ 0 → A_cl.Monic → a_red.Monic → a_red.natDegree ≤ 2 →
      (j45MumfordPair45 h_mum A).1 * (j45MumfordPair45 h_mum B).1 = A_cl →
      (j45MumfordPair45 h_mum A).1 ∣ H_cl - Polynomial.C D_cl * (j45MumfordPair45 h_mum A).2 →
      (j45MumfordPair45 h_mum B).1 ∣ H_cl - Polynomial.C D_cl * (j45MumfordPair45 h_mum B).2 →
      (Polynomial.C D_cl⁻¹ * H_cl) ^ 2 - curvePoly45 ℚ = A_cl * (Polynomial.C ℓ * a_red) →
      j45MumfordPair45 h_mum (A + B) = (a_red, (-(Polynomial.C D_cl⁻¹ * H_cl)) %ₘ a_red) := by
    intro A B A_cl H_cl a_red D_cl ℓ hD hℓ hAm ham hadeg hAeq hd1 hd2 hfac
    set H_rat : Polynomial ℚ := Polynomial.C D_cl⁻¹ * H_cl
    have hdiv_sc : ∀ {a b : Polynomial ℚ}, a ∣ H_cl - Polynomial.C D_cl * b → a ∣ b - H_rat := by
      rintro a b ⟨q, hq⟩; refine ⟨-(Polynomial.C D_cl⁻¹ * q), ?_⟩
      have hc : Polynomial.C D_cl⁻¹ * Polynomial.C D_cl = (1 : Polynomial ℚ) := by
        rw [← map_mul, inv_mul_cancel₀ hD, map_one]
      dsimp only [H_rat]; linear_combination -(Polynomial.C D_cl⁻¹ * hq) - b * hc
    have hdiv_A : A_cl ∣ curvePoly45 ℚ - H_rat ^ 2 :=
      ⟨-(Polynomial.C ℓ * a_red), by linear_combination -hfac⟩
    have hdiv_a : a_red ∣ curvePoly45 ℚ - H_rat ^ 2 :=
      ⟨-(Polynomial.C ℓ * A_cl), by linear_combination -hfac⟩
    have hI : j45MumfordIdeal (j45MumfordPair45 h_mum A).1 (j45MumfordPair45 h_mum A).2 *
        j45MumfordIdeal (j45MumfordPair45 h_mum B).1 (j45MumfordPair45 h_mum B).2 =
        j45MumfordIdeal A_cl H_rat := by
      rw [hm_cong _ _ H_rat (hdiv_sc hd1), hm_cong _ _ H_rat (hdiv_sc hd2), ← hAeq]
      exact hm_comp _ _ H_rat (hpair_spec A).1.1 (hpair_spec B).1.1 (hAeq.symm ▸ hdiv_A)
    have hcls_sum := hcls_add A B _ _ (hpair_spec A).2.1 (hpair_spec B).2.1
    rw [hI] at hcls_sum
    exact hpair_of_red (A + B) _ a_red H_rat hcls_sum ham hadeg hdiv_a
      (hm_red A_cl a_red H_rat ℓ hAm ham hℓ hfac)
  have hp1_red := (hpair_spec D₁).1; have hp2_red := (hpair_spec D₂).1
  have hp1_cls := (hpair_spec D₁).2.1; have hp2_cls := (hpair_spec D₂).2.1
  have hpair_ne1 : j45MumfordPair45 h_mum D₁ ≠ j45MumfordPair45 h_mum D₂ := fun h =>
    hne1 (hcls_inj D₁ D₂ _ hp1_cls (h ▸ hp2_cls))
  have hpair_ne2 : j45MumfordPair45 h_mum D₁ ≠
      ((j45MumfordPair45 h_mum D₂).1, -(j45MumfordPair45 h_mum D₂).2) := fun h => by
    apply hne2
    have hneg2 := hcls_neg D₂ _ _ hp2_red.1 hp2_red.2.2.2 hp2_cls
    have hI_eq : j45MumfordIdeal (j45MumfordPair45 h_mum D₁).1 (j45MumfordPair45 h_mum D₁).2 =
        j45MumfordIdeal (j45MumfordPair45 h_mum D₂).1 (-(j45MumfordPair45 h_mum D₂).2) := by
      rw [congrArg Prod.fst h, congrArg Prod.snd h]
    exact hcls_inj D₁ (-D₂) _ hp1_cls (hI_eq ▸ hneg2)
  rcases j45_shared_root_deg2_poly_classify hirred _ _ _ _
      hp1_red hp2_red hdeg1 hdeg2 hnotcop hpair_ne1 hpair_ne2 with
    ⟨ha_eq, r₁, r₂, y₁, y₂, hr, hy₁, hy₂, hF₁, hF₂, ha1_eq, hb1_eq, hb2_eq⟩ |
    ⟨_, swapped, negated, r, u₂, y_r, y₂, hru₂, hyr, hy₂, hFr, hFu₂, hp2_1, hb2'_eq, h2ab⟩
  · set b₁ := Polynomial.C ((y₂ - y₁) / (r₂ - r₁)) * (Polynomial.X - Polynomial.C r₁) +
        Polynomial.C y₁
    set b₂ := Polynomial.C ((-y₂ - y₁) / (r₂ - r₁)) * (Polynomial.X - Polynomial.C r₁) +
        Polynomial.C y₁
    set H₁ := Polynomial.C ((curvePoly45 ℚ).derivative.eval r₁ / (2 * y₁)) *
      (Polynomial.X - Polynomial.C r₁) + Polynomial.C y₁
    set H₂ := Polynomial.C ((curvePoly45 ℚ).derivative.eval r₂ / (2 * y₂)) *
      (Polynomial.X - Polynomial.C r₂) + Polynomial.C y₂
    rcases hrat_dist r₁ r₂ y₁ y₂ hr hF₁ hF₂ with ⟨hred_b1, hb1_r1, hb1_r2, _⟩
    rcases hrat_dist r₁ r₂ y₁ (-y₂) hr hF₁ (by rwa [neg_sq]) with ⟨hred_b2, hb2_r1, hb2_r2, _⟩
    rcases hrat_dbl r₁ y₁ hy₁ hF₁ with ⟨hred_H1, _, hdvd_H1_r1, _, _⟩
    rcases hrat_dbl r₂ y₂ hy₂ hF₂ with ⟨hred_H2, _, hdvd_H2_r2, _, _⟩
    have hI_D1 : j45MumfordIdeal (j45MumfordPair45 h_mum D₁).1 (j45MumfordPair45 h_mum D₁).2 =
        j45MumfordIdeal (Polynomial.X - Polynomial.C r₁) (Polynomial.C y₁) *
        j45MumfordIdeal (Polynomial.X - Polynomial.C r₂) (Polynomial.C y₂) := by
      rw [ha1_eq, hb1_eq]; exact hI_dist r₁ r₂ y₁ y₂ b₁ hred_b1.2.2.2 hb1_r1 hb1_r2
    have hI_D2 : j45MumfordIdeal (j45MumfordPair45 h_mum D₂).1 (j45MumfordPair45 h_mum D₂).2 =
        j45MumfordIdeal (Polynomial.X - Polynomial.C r₁) (Polynomial.C y₁) *
        j45MumfordIdeal (Polynomial.X - Polynomial.C r₂) (-Polynomial.C y₂) := by
      rw [← ha_eq, ha1_eq, hb2_eq, ← map_neg]
      exact hI_dist r₁ r₂ y₁ (-y₂) b₂ hred_b2.2.2.2 hb2_r1 hb2_r2
    have hI_nD2 : j45MumfordIdeal (j45MumfordPair45 h_mum D₂).1 (-(j45MumfordPair45 h_mum D₂).2) =
        j45MumfordIdeal (Polynomial.X - Polynomial.C r₁) (-Polynomial.C y₁) *
        j45MumfordIdeal (Polynomial.X - Polynomial.C r₂) (Polynomial.C y₂) := by
      rw [← ha_eq, ha1_eq, hb2_eq, ← map_neg]
      exact hI_dist r₁ r₂ (-y₁) y₂ (-b₂) (by rw [neg_sq]; exact hred_b2.2.2.2)
        (by rw [Polynomial.eval_neg, hb2_r1]) (by rw [Polynomial.eval_neg, hb2_r2, neg_neg])
    have hpair_add : j45MumfordPair45 h_mum (D₁ + D₂) =
        ((Polynomial.X - Polynomial.C r₁) ^ 2, H₁) := by
      have hcls := hcls_add D₁ D₂ _ _ hp1_cls hp2_cls
      rw [hI_D1, hI_D2] at hcls
      have heq : (j45MumfordIdeal (Polynomial.X - Polynomial.C r₁) (Polynomial.C y₁) *
          j45MumfordIdeal (Polynomial.X - Polynomial.C r₂) (Polynomial.C y₂)) *
        (j45MumfordIdeal (Polynomial.X - Polynomial.C r₁) (Polynomial.C y₁) *
          j45MumfordIdeal (Polynomial.X - Polynomial.C r₂) (-Polynomial.C y₂)) =
        j45MumfordIdeal ((Polynomial.X - Polynomial.C r₁) ^ 2) H₁ *
          Ideal.span {(⟨Polynomial.X - Polynomial.C r₂, 0⟩ : CoordRing45 ℚ)} := by
        rw [hI_dbl r₁ y₁ H₁ hred_H1.2.2.2 hdvd_H1_r1, ← hpt_canc r₂ y₂ hF₂]; ac_rfl
      rw [heq] at hcls
      exact hpair_of_cls (D₁ + D₂) _ H₁ hred_H1 (hcls_strip _ _ _ (hx_sub_ne r₂) hcls)
    have hpair_sub : j45MumfordPair45 h_mum (D₁ - D₂) =
        ((Polynomial.X - Polynomial.C r₂) ^ 2, H₂) := by
      have hcls := hcls_add D₁ (-D₂) _ _ hp1_cls (hcls_neg D₂ _ _ hp2_red.1 hp2_red.2.2.2 hp2_cls)
      rw [← sub_eq_add_neg, hI_D1, hI_nD2] at hcls
      have heq : (j45MumfordIdeal (Polynomial.X - Polynomial.C r₁) (Polynomial.C y₁) *
          j45MumfordIdeal (Polynomial.X - Polynomial.C r₂) (Polynomial.C y₂)) *
        (j45MumfordIdeal (Polynomial.X - Polynomial.C r₁) (-Polynomial.C y₁) *
          j45MumfordIdeal (Polynomial.X - Polynomial.C r₂) (Polynomial.C y₂)) =
        j45MumfordIdeal ((Polynomial.X - Polynomial.C r₂) ^ 2) H₂ *
          Ideal.span {(⟨Polynomial.X - Polynomial.C r₁, 0⟩ : CoordRing45 ℚ)} := by
        rw [hI_dbl r₂ y₂ H₂ hred_H2.2.2.2 hdvd_H2_r2, ← hpt_canc r₁ y₁ hF₁]; ac_rfl
      rw [heq] at hcls
      exact hpair_of_cls (D₁ - D₂) _ H₂ hred_H2 (hcls_strip _ _ _ (hx_sub_ne r₁) hcls)
    rcases j45_shared_root_deg2_case1_alg r₁ r₂ y₁ y₂ hr hy₁ hy₂ hF₁ hF₂ with
      ⟨hd1_eq, hd2_eq, ⟨hf1_ne, hf2_ne⟩, hbiquad_id⟩
    rcases hk_scale D₁ with ⟨αx, hαx, hx⟩; rcases hk_scale D₂ with ⟨αy, hαy, hy⟩
    rcases hk_scale (D₁ + D₂) with ⟨αz, _, hz⟩; rcases hk_scale (D₁ - D₂) with ⟨αw, _, hw⟩
    rw [ha1_eq, hb1_eq] at hx; rw [← ha_eq, ha1_eq, hb2_eq] at hy
    rw [hpair_add] at hz; rw [hpair_sub] at hw
    exact hb_transfer _ _ _ _ _ _ _ _ αx αy (αz / (4 * (polyF45 ℚ).eval r₁))
      (αw / (4 * (polyF45 ℚ).eval r₂)) ((r₁ - r₂) ^ 4) hαx hαy hx hy
      (fun i => by rw [hz i, hd1_eq i]; dsimp only [H₁]; rw [← mul_assoc, div_mul_cancel₀ _ hf1_ne])
      (fun i => by rw [hw i, hd2_eq i]; dsimp only [H₂]; rw [← mul_assoc, div_mul_cancel₀ _ hf2_ne])
      hbiquad_id
  · let D₁' : J45 ℚ := if swapped then D₂ else D₁
    let D₂' : J45 ℚ := if swapped then D₁ else D₂
    let B' : J45 ℚ := if negated then -D₂' else D₂'
    have hp1'_eq : j45MumfordPair45 h_mum D₁' =
        (if swapped then j45MumfordPair45 h_mum D₂ else j45MumfordPair45 h_mum D₁) := by
      cases swapped <;> rfl
    have hp2'_eq : j45MumfordPair45 h_mum D₂' =
        (if swapped then j45MumfordPair45 h_mum D₁ else j45MumfordPair45 h_mum D₂) := by
      cases swapped <;> rfl
    have hB'_pair : j45MumfordPair45 h_mum B' =
        ((j45MumfordPair45 h_mum D₂').1,
         if negated then -(j45MumfordPair45 h_mum D₂').2 else (j45MumfordPair45 h_mum D₂').2) := by
      cases negated
      · rfl
      · have hD2r := (hpair_spec D₂').1
        change j45MumfordPair45 h_mum (-D₂') =
          ((j45MumfordPair45 h_mum D₂').1, -(j45MumfordPair45 h_mum D₂').2)
        exact hpair_of_cls (-D₂') _ _
          ⟨hD2r.1, hD2r.2.1, by rw [Polynomial.degree_neg]; exact hD2r.2.2.1,
            by rw [neg_sq]; exact hD2r.2.2.2⟩
          (hcls_neg D₂' _ _ hD2r.1 hD2r.2.2.2 (hpair_spec D₂').2.1)
    have hpB'_1 : (j45MumfordPair45 h_mum B').1 =
        (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C u₂) := by
      rw [hB'_pair]; dsimp only; rw [hp2'_eq]; exact hp2_1
    have hpB'_2 : (j45MumfordPair45 h_mum B').2 =
        Polynomial.C ((y₂ - y_r) / (u₂ - r)) * (Polynomial.X - Polynomial.C r) +
          Polynomial.C y_r := by
      rw [hB'_pair]; dsimp only; rw [hp2'_eq]; exact hb2'_eq
    have hTarget_canon : Target D₁' B' := by
      have hm_r : (Polynomial.X - Polynomial.C r).Monic := Polynomial.monic_X_sub_C r
      have hm_u2 : (Polynomial.X - Polynomial.C u₂).Monic := Polynomial.monic_X_sub_C u₂
      rcases hrat_dist r u₂ y_r y₂ hru₂ hFr hFu₂ with ⟨hred_RU, hRU_r, hRU_u2, _⟩
      rcases hrat_dist r u₂ y_r (-y₂) hru₂ hFr (by rwa [neg_sq]) with ⟨hred_RmU, hRmU_r, hRmU_u2, _⟩
      have hI_nB' : j45MumfordIdeal (j45MumfordPair45 h_mum B').1 (-(j45MumfordPair45 h_mum B').2) =
          j45MumfordIdeal (Polynomial.X - Polynomial.C r) (-Polynomial.C y_r) *
          j45MumfordIdeal (Polynomial.X - Polynomial.C u₂) (-Polynomial.C y₂) := by
        rw [hpB'_1, hpB'_2, ← map_neg, ← map_neg]
        exact hI_dist r u₂ (-y_r) (-y₂) _ (by rw [neg_sq]; exact hred_RU.2.2.2)
          (by rw [Polynomial.eval_neg, hRU_r]) (by rw [Polynomial.eval_neg, hRU_u2])
      have hneg_B'_cls := hcls_neg B' _ _ (hpair_spec B').1.1 (hpair_spec B').1.2.2.2
        (hpair_spec B').2.1
      rcases h2ab with ⟨hp1_1, hp1_2⟩ | ⟨u₁, y₁, hu1r, hu1u2, hy₁, hFu₁, hp1_1, hp1_2⟩
      · have hpD1'_1 : (j45MumfordPair45 h_mum D₁').1 = (Polynomial.X - Polynomial.C r) ^ 2 := by
          rw [hp1'_eq]; exact hp1_1
        have hpD1'_2 : (j45MumfordPair45 h_mum D₁').2 =
            Polynomial.C ((curvePoly45 ℚ).derivative.eval r / (2 * y_r)) *
              (Polynomial.X - Polynomial.C r) + Polynomial.C y_r := by
          rw [hp1'_eq]; exact hp1_2
        rcases hrat_dbl r y_r hyr hFr with ⟨hred_HR, _, hdvd_HR_r, _, hdelta_2R⟩
        rcases j45_shared_root_deg2_case2a_alg r u₂ y_r y₂ hru₂.symm hyr hy₂ hFr hFu₂ with
          ⟨hD_E2_ne, hAE2_exp, hHE2_exp, hdeg4_eq, ⟨hdvd_E2_1, hdvd_E2_2⟩, hbiquad_id⟩
        let D_E2 := j45Sr2aDE2 r u₂ y_r; let H_E2 := j45Sr2aHE2 r u₂ y_r y₂
        let A_E2 := j45Sr2aAE2 r u₂
        rcases j45_kummer_of_deg4_reduction (3 * r + u₂) (3 * r ^ 2 + 3 * r * u₂)
            (r ^ 3 + 3 * r ^ 2 * u₂) (r ^ 3 * u₂)
            (H_E2.coeff 3) (H_E2.coeff 2) (H_E2.coeff 1) (H_E2.coeff 0) D_E2 hD_E2_ne
            (by rw [← hAE2_exp, ← hHE2_exp]; exact hdeg4_eq) with
          ⟨_, a_red, ℓ, μ, ha_red_m, ha_red_deg, hℓ_ne, hμ_ne, hfac_red, hz_eq⟩
        rw [← hAE2_exp, ← hHE2_exp] at hfac_red; rw [← hHE2_exp] at hz_eq
        have hpair_add := hdeg4_pair D₁' B' A_E2 H_E2 a_red D_E2 ℓ hD_E2_ne hℓ_ne
          ((hm_r.pow 3).mul hm_u2) ha_red_m ha_red_deg
          (by rw [hpD1'_1, hpB'_1]; dsimp only [A_E2, j45Sr2aAE2]; ring)
          (by rw [hpD1'_1, hpD1'_2]; exact hdvd_E2_1) (by rw [hpB'_1, hpB'_2]; exact hdvd_E2_2)
          hfac_red
        have hpair_sub : j45MumfordPair45 h_mum (D₁' - B') =
            ((Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C u₂),
             Polynomial.C ((-y₂ - y_r) / (u₂ - r)) * (Polynomial.X - Polynomial.C r) +
               Polynomial.C y_r) := by
          have hsub_cls := hcls_add D₁' (-B') _ _ (hpair_spec D₁').2.1 hneg_B'_cls
          rw [← sub_eq_add_neg, hpD1'_1, hpD1'_2, hI_dbl r y_r _ hred_HR.2.2.2 hdvd_HR_r,
            hI_nB'] at hsub_cls
          have hI_RmU : j45MumfordIdeal
              ((Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C u₂))
              (Polynomial.C ((-y₂ - y_r) / (u₂ - r)) * (Polynomial.X - Polynomial.C r) +
                Polynomial.C y_r) =
              j45MumfordIdeal (Polynomial.X - Polynomial.C r) (Polynomial.C y_r) *
              j45MumfordIdeal (Polynomial.X - Polynomial.C u₂) (-Polynomial.C y₂) := by
            rw [← map_neg]; exact hI_dist r u₂ y_r (-y₂) _ hred_RmU.2.2.2 hRmU_r hRmU_u2
          have heq : (j45MumfordIdeal (Polynomial.X - Polynomial.C r) (Polynomial.C y_r) *
              j45MumfordIdeal (Polynomial.X - Polynomial.C r) (Polynomial.C y_r)) *
            (j45MumfordIdeal (Polynomial.X - Polynomial.C r) (-Polynomial.C y_r) *
              j45MumfordIdeal (Polynomial.X - Polynomial.C u₂) (-Polynomial.C y₂)) =
            j45MumfordIdeal ((Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C u₂))
              (Polynomial.C ((-y₂ - y_r) / (u₂ - r)) * (Polynomial.X - Polynomial.C r) +
                Polynomial.C y_r) *
              Ideal.span {(⟨Polynomial.X - Polynomial.C r, 0⟩ : CoordRing45 ℚ)} := by
            rw [hI_RmU, ← hpt_canc r y_r hFr]; ac_rfl
          rw [heq] at hsub_cls
          exact hpair_of_cls (D₁' - B') _ _ hred_RmU (hcls_strip _ _ _ (hx_sub_ne r) hsub_cls)
        have h4f_ne : 4 * (polyF45 ℚ).eval r ≠ 0 := by
          have h5f : 5 * (polyF45 ℚ).eval r = y_r ^ 2 := by
            rw [hFr]; simp only [curvePoly45, Polynomial.eval_mul, Polynomial.eval_ofNat]
          intro h0; exact hyr (sq_eq_zero_iff.mp (by linarith only [h5f, h0]))
        have h5ur_ne : 5 * (u₂ - r) ^ 2 ≠ 0 :=
          mul_ne_zero (by norm_num) (pow_ne_zero 2 (sub_ne_zero.mpr hru₂.symm))
        rcases hk_scale D₁' with ⟨αx, hαx, hx⟩; rcases hk_scale B' with ⟨αy, hαy, hy⟩
        rcases hk_scale (D₁' + B') with ⟨αz, _, hz⟩; rcases hk_scale (D₁' - B') with ⟨αw, _, hw⟩
        exact hb_transfer _ _ _ _ _ _ _ _
          (αx / (4 * (polyF45 ℚ).eval r)) (αy / (5 * (u₂ - r) ^ 2))
          (αz * (125 / μ)) (αw / (5 * (u₂ - r) ^ 2)) ((u₂ - r) ^ 2)
          (div_ne_zero hαx h4f_ne) (div_ne_zero hαy h5ur_ne)
          (fun i => by rw [hx i, hpD1'_1, hpD1'_2, hdelta_2R i, ← mul_assoc,
            div_mul_cancel₀ _ h4f_ne])
          (fun i => by rw [hy i, hpB'_1, hpB'_2]; dsimp only [j45Sr2aYUs]; field_simp [h5ur_ne])
          (fun i => by
            have hze : j45Sr2aZE2 r u₂ y_r y₂ i =
                μ * rkummerRat45 a_red (-(Polynomial.C D_E2⁻¹ * H_E2) %ₘ a_red) i := hz_eq i
            rw [hz i, hpair_add, hze]; field_simp [hμ_ne])
          (fun i => by rw [hw i, hpair_sub]; dsimp only [j45Sr2aYUs]; field_simp [h5ur_ne])
          hbiquad_id
      · have hpD1'_1 : (j45MumfordPair45 h_mum D₁').1 =
            (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C u₁) := by
          rw [hp1'_eq]; exact hp1_1
        have hpD1'_2 : (j45MumfordPair45 h_mum D₁').2 =
            Polynomial.C ((y₁ - y_r) / (u₁ - r)) * (Polynomial.X - Polynomial.C r) +
              Polynomial.C y_r := by
          rw [hp1'_eq]; exact hp1_2
        set h₁ : ℚ := u₁ - r; set h₂ : ℚ := u₂ - r
        have hh₁ : h₁ ≠ 0 := sub_ne_zero.mpr hu1r
        have hh₂ : h₂ ≠ 0 := sub_ne_zero.mpr hru₂.symm
        have hdiff : h₁ ≠ h₂ := fun h => hu1u2 (by linarith only [h])
        have hrh1 : r + h₁ = u₁ := by dsimp only [h₁]; ring
        have hrh2 : r + h₂ = u₂ := by dsimp only [h₂]; ring
        rw [← hrh1] at hu1r hpD1'_1 hu1u2 hFu₁
        rw [← hrh2] at hru₂ hpB'_1 hI_nB' hu1u2 hFu₂
        let u₁' := r + h₁; let u₂' := r + h₂; let Fr := j45Sr2Fr r
        let x₄ := j45Sr2X4 r h₁ y_r y₁; let y₄ := j45Sr2X4 r h₂ y_r y₂
        let X := j45Sr2X r h₁ x₄; let Y := j45Sr2X r h₂ y₄
        let D_cl := 2 * y_r * (h₁ - h₂); let H_cl := j45Sr2Hcl r h₁ h₂ y_r y₁ y₂
        let A_cl := j45Sr2Acl r h₁ h₂
        rcases j45_shared_root_deg2_case2b_setup_top3 r h₁ h₂ y_r y₁ y₂ hh₁ hh₂ hdiff hyr hFr hFu₁
            hFu₂ with
          ⟨hDcl_ne, hFr_eq, hX_eq, hY_eq, hAcl_exp, hHcl_exp,
           ⟨_, _, _, hz1_eq, hz2_eq, hz3_eq, hz4_eq⟩, hdeg4_eq, ⟨hdvd_cl1, hdvd_cl2⟩,
           hw_eq, htop3⟩
        rcases j45_kummer_of_deg4_reduction (2 * r + u₁' + u₂')
            (r ^ 2 + 2 * r * (u₁' + u₂') + u₁' * u₂')
            (r ^ 2 * (u₁' + u₂') + 2 * r * u₁' * u₂') (r ^ 2 * u₁' * u₂')
            (H_cl.coeff 3) (H_cl.coeff 2) (H_cl.coeff 1) (H_cl.coeff 0) D_cl hDcl_ne
            (by rw [← hAcl_exp, ← hHcl_exp]; exact hdeg4_eq) with
          ⟨_, a_red, ℓ, μ, ha_red_m, ha_red_deg, hℓ_ne, hμ_ne, hfac_red, hz_eq⟩
        rw [← hAcl_exp, ← hHcl_exp] at hfac_red; rw [← hHcl_exp] at hz_eq
        have hpair_add := hdeg4_pair D₁' B' A_cl H_cl a_red D_cl ℓ hDcl_ne hℓ_ne
          (((hm_r.pow 2).mul (Polynomial.monic_X_sub_C u₁')).mul (Polynomial.monic_X_sub_C u₂'))
          ha_red_m ha_red_deg
          (by rw [hpD1'_1, hpB'_1]; dsimp only [A_cl, j45Sr2Acl]; ring)
          (by rw [hpD1'_1, hpD1'_2]; exact hdvd_cl1) (by rw [hpB'_1, hpB'_2]; exact hdvd_cl2)
          hfac_red
        rcases hrat_dist r u₁' y_r y₁ hu1r.symm hFr hFu₁ with ⟨hred_RU1, hRU1_r, hRU1_u1, _⟩
        rcases hrat_dist u₁' u₂' y₁ (-y₂) hu1u2 hFu₁ (by rwa [neg_sq]) with
          ⟨hred_diff, hdiff_u1, hdiff_u2, _⟩
        let H_diff := Polynomial.C ((-y₂ - y₁) / (u₂' - u₁')) * (Polynomial.X - Polynomial.C u₁') +
          Polynomial.C y₁
        have hpair_sub : j45MumfordPair45 h_mum (D₁' - B') =
            ((Polynomial.X - Polynomial.C u₁') * (Polynomial.X - Polynomial.C u₂'), H_diff) := by
          have hsub_cls := hcls_add D₁' (-B') _ _ (hpair_spec D₁').2.1 hneg_B'_cls
          have hI_D1' : j45MumfordIdeal (j45MumfordPair45 h_mum D₁').1
              (j45MumfordPair45 h_mum D₁').2 =
              j45MumfordIdeal (Polynomial.X - Polynomial.C r) (Polynomial.C y_r) *
              j45MumfordIdeal (Polynomial.X - Polynomial.C u₁') (Polynomial.C y₁) := by
            rw [hpD1'_1, hpD1'_2]
            change j45MumfordIdeal ((Polynomial.X - Polynomial.C r) *
              (Polynomial.X - Polynomial.C u₁'))
              (Polynomial.C ((y₁ - y_r) / h₁) * (Polynomial.X - Polynomial.C r) +
                Polynomial.C y_r) = _
            rw [show h₁ = u₁' - r by dsimp only [u₁']; ring]
            exact hI_dist r u₁' y_r y₁ _ hred_RU1.2.2.2 hRU1_r hRU1_u1
          have hI_diff : j45MumfordIdeal
              ((Polynomial.X - Polynomial.C u₁') * (Polynomial.X - Polynomial.C u₂')) H_diff =
              j45MumfordIdeal (Polynomial.X - Polynomial.C u₁') (Polynomial.C y₁) *
              j45MumfordIdeal (Polynomial.X - Polynomial.C u₂') (-Polynomial.C y₂) := by
            rw [← map_neg]; exact hI_dist u₁' u₂' y₁ (-y₂) H_diff hred_diff.2.2.2 hdiff_u1 hdiff_u2
          rw [← sub_eq_add_neg, hI_D1', hI_nB'] at hsub_cls
          have heq : (j45MumfordIdeal (Polynomial.X - Polynomial.C r) (Polynomial.C y_r) *
              j45MumfordIdeal (Polynomial.X - Polynomial.C u₁') (Polynomial.C y₁)) *
            (j45MumfordIdeal (Polynomial.X - Polynomial.C r) (-Polynomial.C y_r) *
              j45MumfordIdeal (Polynomial.X - Polynomial.C u₂') (-Polynomial.C y₂)) =
            j45MumfordIdeal ((Polynomial.X - Polynomial.C u₁') * (Polynomial.X - Polynomial.C u₂'))
              H_diff *
              Ideal.span {(⟨Polynomial.X - Polynomial.C r, 0⟩ : CoordRing45 ℚ)} := by
            rw [hI_diff, ← hpt_canc r y_r hFr]; ac_rfl
          rw [heq] at hsub_cls
          exact hpair_of_cls (D₁' - B') _ H_diff hred_diff (hcls_strip _ _ _ (hx_sub_ne r) hsub_cls)
        have hX_rat : X = rkummerRat45 (j45MumfordPair45 h_mum D₁').1
            (j45MumfordPair45 h_mum D₁').2 := by rw [hpD1'_1, hpD1'_2]; exact hX_eq
        have hY_rat : Y = rkummerRat45 (j45MumfordPair45 h_mum B').1
            (j45MumfordPair45 h_mum B').2 := by rw [hpB'_1, hpB'_2]; exact hY_eq
        have hKx : rkummerQuarticR45 X = 0 := hX_rat ▸ hquartic_rat D₁'
        have hKy : rkummerQuarticR45 Y = 0 := hY_rat ▸ hquartic_rat B'
        have hrow4 := j45_shared_root_deg2_case2b_row4_poly r h₁ h₂ x₄ y₄ hKx hKy
        have hFr_ne : Fr ≠ 0 := fun h0 =>
          hyr (sq_eq_zero_iff.mp (by rw [hFr, hFr_eq]; exact h0))
        have h20Fr_ne : 20 * Fr ≠ 0 := mul_ne_zero (by norm_num) hFr_ne
        let z_E1 := j45Sr2ZE1 r h₁ h₂ y_r y₁ y₂; let w_vec := j45Sr2WVec r h₁ h₂ y₁ y₂
        let lam_E1 : ℚ := 100 * Fr * (h₁ - h₂) ^ 2
        have hcol3 : ∀ i : Fin 4,
            z_E1 i * w_vec 3 + z_E1 3 * w_vec i = 2 * lam_E1 * rkummerBiquad45 i 3 X Y := by
          intro i; fin_cases i
          · change z_E1 0 * w_vec 3 + z_E1 3 * w_vec 0 = 2 * lam_E1 * rkummerBiquad45 0 3 X Y
            dsimp only [w_vec]; rw [hw_eq]; apply mul_left_cancel₀ h20Fr_ne
            dsimp only [z_E1, lam_E1, Fr, X, Y, x₄, y₄]
            linear_combination hrow4.1 +
              j45Sr2WPoly r h₁ h₂ (j45Sr2X4 r h₁ y_r y₁) (j45Sr2X4 r h₂ y_r y₂) 0 * hz4_eq +
              20 * j45Sr2Fr r *
                j45Sr2WPoly r h₁ h₂ (j45Sr2X4 r h₁ y_r y₁) (j45Sr2X4 r h₂ y_r y₂) 3 * hz1_eq
          · change z_E1 1 * w_vec 3 + z_E1 3 * w_vec 1 = 2 * lam_E1 * rkummerBiquad45 1 3 X Y
            dsimp only [w_vec]; rw [hw_eq]; apply mul_left_cancel₀ h20Fr_ne
            dsimp only [z_E1, lam_E1, Fr, X, Y, x₄, y₄]
            linear_combination hrow4.2.1 +
              j45Sr2WPoly r h₁ h₂ (j45Sr2X4 r h₁ y_r y₁) (j45Sr2X4 r h₂ y_r y₂) 1 * hz4_eq +
              20 * j45Sr2Fr r *
                j45Sr2WPoly r h₁ h₂ (j45Sr2X4 r h₁ y_r y₁) (j45Sr2X4 r h₂ y_r y₂) 3 * hz2_eq
          · change z_E1 2 * w_vec 3 + z_E1 3 * w_vec 2 = 2 * lam_E1 * rkummerBiquad45 2 3 X Y
            dsimp only [w_vec]; rw [hw_eq]; apply mul_left_cancel₀ h20Fr_ne
            dsimp only [z_E1, lam_E1, Fr, X, Y, x₄, y₄]
            linear_combination hrow4.2.2.1 +
              j45Sr2WPoly r h₁ h₂ (j45Sr2X4 r h₁ y_r y₁) (j45Sr2X4 r h₂ y_r y₂) 2 * hz4_eq +
              20 * j45Sr2Fr r *
                j45Sr2WPoly r h₁ h₂ (j45Sr2X4 r h₁ y_r y₁) (j45Sr2X4 r h₂ y_r y₂) 3 * hz3_eq
          · change z_E1 3 * w_vec 3 + z_E1 3 * w_vec 3 = 2 * lam_E1 * rkummerBiquad45 3 3 X Y
            dsimp only [w_vec]; rw [hw_eq]; apply mul_left_cancel₀ h20Fr_ne
            dsimp only [z_E1, lam_E1, Fr, X, Y, x₄, y₄]
            linear_combination hrow4.2.2.2 +
              2 * j45Sr2WPoly r h₁ h₂ (j45Sr2X4 r h₁ y_r y₁) (j45Sr2X4 r h₂ y_r y₂) 3 * hz4_eq
        have hbiquad_all : ∀ i j : Fin 4,
            z_E1 i * w_vec j + z_E1 j * w_vec i = 2 * lam_E1 * rkummerBiquad45 i j X Y := by
          intro i j
          by_cases hj : j.val ≤ 2
          · by_cases hi : i.val ≤ 2
            · dsimp only [w_vec]; rw [hw_eq]; exact htop3 hKx hKy i j hi hj
            · have hi3 : i = 3 := Fin.ext (by omega)
              rw [hi3, add_comm]
              exact (hcol3 j).trans (congrArg (2 * lam_E1 * ·) (hb_symm_ij j 3 X Y))
          · have hj3 : j = 3 := Fin.ext (by omega)
            rw [hj3]; exact hcol3 i
        rcases hk_scale D₁' with ⟨αx, hαx, hx⟩; rcases hk_scale B' with ⟨αy, hαy, hy⟩
        rcases hk_scale (D₁' + B') with ⟨αz, _, hz⟩; rcases hk_scale (D₁' - B') with ⟨αw, _, hw⟩
        exact hb_transfer _ _ _ _ _ _ _ _ αx αy (αz / μ) (αw / (4 * Fr * (h₁ - h₂) ^ 2))
          lam_E1 hαx hαy
          (fun i => by rw [hx i, hX_rat]) (fun i => by rw [hy i, hY_rat])
          (fun i => by
            have hze : z_E1 i =
                μ * rkummerRat45 a_red (-(Polynomial.C D_cl⁻¹ * H_cl) %ₘ a_red) i := hz_eq i
            rw [hz i, hpair_add, hze]; field_simp [hμ_ne])
          (fun i => by rw [hw i, hpair_sub]; dsimp only [w_vec, j45Sr2WVec, Fr, H_diff, u₁', u₂']
                       have hFr' : j45Sr2Fr r ≠ 0 := hFr_ne
                       field_simp [hFr', sub_ne_zero.mpr hdiff])
          hbiquad_all
    cases swapped <;> cases negated
    · exact hTarget_canon
    · exact htarget_neg_right D₁ D₂ hTarget_canon
    · exact htarget_symm D₁ D₂ hTarget_canon
    · exact htarget_symm D₁ D₂ (htarget_neg_right D₂ D₁ hTarget_canon)

end SingmastersConjecture
