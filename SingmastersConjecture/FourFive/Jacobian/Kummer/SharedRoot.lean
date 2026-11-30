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

set_option maxHeartbeats 2000000 in
-- Ported proof from LEMMA proof graph.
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
  let Target : J45 ℚ → J45 ℚ → Prop := fun A B =>
    ∃ lam : ℚ, ∀ i j : Fin 4,
      ((rkummerMap45 h_mum (A + B) i : ℚ) * (rkummerMap45 h_mum (A - B) j : ℚ) +
       (rkummerMap45 h_mum (A + B) j : ℚ) * (rkummerMap45 h_mum (A - B) i : ℚ)) =
        2 * lam * rkummerBiquad45 i j
          (fun t => (rkummerMap45 h_mum A t : ℚ))
          (fun t => (rkummerMap45 h_mum B t : ℚ))
  have htarget_symm : ∀ A B : J45 ℚ, Target B A → Target A B := by
    rintro A B ⟨lam, hlam⟩
    refine ⟨lam, fun i j => ?_⟩
    have hadd : A + B = B + A := add_comm A B
    have hsub : A - B = -(B - A) := (neg_sub B A).symm
    rw [hadd, hsub, h_neg (B - A), hb_symm_xy i j]
    exact hlam i j
  have htarget_neg_right : ∀ A B : J45 ℚ, Target A (-B) → Target A B := by
    rintro A B ⟨lam, hlam⟩
    refine ⟨lam, fun i j => ?_⟩
    have hadd : A + (-B) = A - B := (sub_eq_add_neg A B).symm
    have hsub : A - (-B) = A + B := sub_neg_eq_add A B
    have h := hlam i j
    rw [hadd, hsub, h_neg B] at h
    rw [← h]
    ring
  have hk_scale : ∀ D : J45 ℚ,
      ∃ α : ℚ, α ≠ 0 ∧ ∀ i : Fin 4,
        (rkummerMap45 h_mum D i : ℚ) =
          α * rkummerRat45 (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2 i := by
    intro D
    rcases hs_prim (rkummerRat45 (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2)
        (hpair_spec D).2.2 with ⟨_, α, hα_pos, hα_eq⟩
    exact ⟨α, hα_pos.ne', hα_eq⟩
  have hquartic_rat : ∀ D : J45 ℚ,
      rkummerQuarticR45 (rkummerRat45 (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2) =
        0 := by
    intro D
    rcases hk_scale D with ⟨α, hα, hα_eq⟩
    have hq_int : rkummerQuartic45 (rkummerMap45 h_mum D) = 0 := h_quartic D
    have hq_rat : rkummerQuarticR45 (fun t => (rkummerMap45 h_mum D t : ℚ)) = 0 := by
      have heq : rkummerQuarticR45 (fun t => (rkummerMap45 h_mum D t : ℚ)) =
          ((rkummerQuartic45 (rkummerMap45 h_mum D) : ℤ) : ℚ) := by
        simp only [rkummerQuarticR45, rkummerQuartic45]
        push_cast
        rfl
      rw [heq, hq_int, Int.cast_zero]
    have hfun : (fun t => (rkummerMap45 h_mum D t : ℚ)) =
        fun t => α * rkummerRat45 (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2 t :=
      funext hα_eq
    rw [hfun, hq_hom] at hq_rat
    exact (mul_eq_zero.mp hq_rat).resolve_left (pow_ne_zero 4 hα)
  have hx_sub_ne : ∀ r : ℚ, (⟨Polynomial.X - Polynomial.C r, 0⟩ : CoordRing45 ℚ) ≠ 0 := by
    intro r h0
    exact Polynomial.X_sub_C_ne_zero r (congrArg QuadraticAlgebra.re h0)
  have hcurve_dvd_pt : ∀ r y : ℚ, y ^ 2 = (curvePoly45 ℚ).eval r →
      Polynomial.X - Polynomial.C r ∣ curvePoly45 ℚ - (Polynomial.C y) ^ 2 := by
    intro r y hy
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_C, hy, sub_self]
  have hp1_red := (hpair_spec D₁).1
  have hp2_red := (hpair_spec D₂).1
  have hp1_cls := (hpair_spec D₁).2.1
  have hp2_cls := (hpair_spec D₂).2.1
  have hpair_ne1 : j45MumfordPair45 h_mum D₁ ≠ j45MumfordPair45 h_mum D₂ := by
    intro h
    apply hne1
    exact hcls_inj D₁ D₂ (j45MumfordIdeal (j45MumfordPair45 h_mum D₁).1 (j45MumfordPair45 h_mum
        D₁).2)
      hp1_cls (by rw [h]; exact hp2_cls)
  have hpair_ne2 :
      j45MumfordPair45 h_mum D₁ ≠
        ((j45MumfordPair45 h_mum D₂).1, -(j45MumfordPair45 h_mum D₂).2) := by
    intro h
    apply hne2
    have hneg2 : j45ClassOfIdeal (-D₂)
        (j45MumfordIdeal (j45MumfordPair45 h_mum D₂).1 (-(j45MumfordPair45 h_mum D₂).2)) :=
      hcls_neg D₂ _ _ hp2_red.1 hp2_red.2.2.2 hp2_cls
    have hI_eq : j45MumfordIdeal (j45MumfordPair45 h_mum D₁).1 (j45MumfordPair45 h_mum D₁).2 =
        j45MumfordIdeal (j45MumfordPair45 h_mum D₂).1 (-(j45MumfordPair45 h_mum D₂).2) := by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp only at h1 h2
      rw [h1, h2]
    rw [← hI_eq] at hneg2
    exact hcls_inj D₁ (-D₂) _ hp1_cls hneg2
  rcases j45_shared_root_deg2_poly_classify hirred
      (j45MumfordPair45 h_mum D₁).1 (j45MumfordPair45 h_mum D₁).2
      (j45MumfordPair45 h_mum D₂).1 (j45MumfordPair45 h_mum D₂).2
      hp1_red hp2_red hdeg1 hdeg2 hnotcop hpair_ne1 hpair_ne2 with
    ⟨ha_eq, r₁, r₂, y₁, y₂, hr, hy₁, hy₂, hF₁, hF₂, ha1_eq, hb1_eq, hb2_eq⟩ |
    ⟨_, swapped, negated, r, u₂, y_r, y₂, hru₂, hyr, hy₂, hFr, hFu₂, hp2_1, hb2'_eq, h2ab⟩
  · set a := (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)
    set b₁ := Polynomial.C ((y₂ - y₁) / (r₂ - r₁)) * (Polynomial.X - Polynomial.C r₁) +
        Polynomial.C y₁
    set b₂ := Polynomial.C ((-y₂ - y₁) / (r₂ - r₁)) * (Polynomial.X - Polynomial.C r₁) +
        Polynomial.C y₁
    set H₁ := Polynomial.C ((curvePoly45 ℚ).derivative.eval r₁ / (2 * y₁)) *
      (Polynomial.X - Polynomial.C r₁) + Polynomial.C y₁
    set H₂ := Polynomial.C ((curvePoly45 ℚ).derivative.eval r₂ / (2 * y₂)) *
      (Polynomial.X - Polynomial.C r₂) + Polynomial.C y₂
    rcases hrat_dist r₁ r₂ y₁ y₂ hr hF₁ hF₂ with ⟨hred_b1, hb1_r1, hb1_r2, _⟩
    rcases hrat_dist r₁ r₂ y₁ (-y₂) hr hF₁ (by
        rw [neg_sq]; exact hF₂) with ⟨hred_b2, hb2_r1, hb2_r2, _⟩
    rcases hrat_dbl r₁ y₁ hy₁ hF₁ with ⟨hred_H1, _, hdvd_H1_r1, _, _⟩
    rcases hrat_dbl r₂ y₂ hy₂ hF₂ with ⟨hred_H2, _, hdvd_H2_r2, _, _⟩
    have hm1 : (Polynomial.X - Polynomial.C r₁).Monic := Polynomial.monic_X_sub_C r₁
    have hm2 : (Polynomial.X - Polynomial.C r₂).Monic := Polynomial.monic_X_sub_C r₂
    have hI_D1 : j45MumfordIdeal (j45MumfordPair45 h_mum D₁).1 (j45MumfordPair45 h_mum D₁).2 =
        j45MumfordIdeal (Polynomial.X - Polynomial.C r₁) (Polynomial.C y₁) *
        j45MumfordIdeal (Polynomial.X - Polynomial.C r₂) (Polynomial.C y₂) := by
      rw [ha1_eq, hb1_eq, ← hm_comp (Polynomial.X - Polynomial.C r₁) (Polynomial.X -
          Polynomial.C r₂)
        b₁ hm1 hm2 hred_b1.2.2.2]
      have hd1 : Polynomial.X - Polynomial.C r₁ ∣ b₁ - Polynomial.C y₁ := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_C, hb1_r1, sub_self]
      have hd2 : Polynomial.X - Polynomial.C r₂ ∣ b₁ - Polynomial.C y₂ := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_C, hb1_r2, sub_self]
      rw [hm_cong _ b₁ (Polynomial.C y₁) hd1, hm_cong _ b₁ (Polynomial.C y₂) hd2]
    have hI_D2 : j45MumfordIdeal (j45MumfordPair45 h_mum D₂).1 (j45MumfordPair45 h_mum D₂).2 =
        j45MumfordIdeal (Polynomial.X - Polynomial.C r₁) (Polynomial.C y₁) *
        j45MumfordIdeal (Polynomial.X - Polynomial.C r₂) (-Polynomial.C y₂) := by
      rw [← ha_eq, ha1_eq, hb2_eq, ← hm_comp (Polynomial.X - Polynomial.C r₁) (Polynomial.X -
          Polynomial.C r₂)
        b₂ hm1 hm2 hred_b2.2.2.2]
      have hd1 : Polynomial.X - Polynomial.C r₁ ∣ b₂ - Polynomial.C y₁ := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_C, hb2_r1, sub_self]
      have hd2 : Polynomial.X - Polynomial.C r₂ ∣ b₂ - (-Polynomial.C y₂) := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_neg, Polynomial.eval_C, hb2_r2, sub_self]
      rw [hm_cong _ b₂ (Polynomial.C y₁) hd1, hm_cong _ b₂ (-Polynomial.C y₂) hd2]
    have hI_nD2 : j45MumfordIdeal (j45MumfordPair45 h_mum D₂).1 (-(j45MumfordPair45 h_mum D₂).2) =
        j45MumfordIdeal (Polynomial.X - Polynomial.C r₁) (-Polynomial.C y₁) *
        j45MumfordIdeal (Polynomial.X - Polynomial.C r₂) (Polynomial.C y₂) := by
      rw [← ha_eq, ha1_eq, hb2_eq]
      have hdiv_nb2 : a ∣ curvePoly45 ℚ - (-b₂) ^ 2 := by rw [neg_sq]; exact hred_b2.2.2.2
      rw [← hm_comp (Polynomial.X - Polynomial.C r₁) (Polynomial.X - Polynomial.C r₂)
        (-b₂) hm1 hm2 hdiv_nb2]
      have hd1 : Polynomial.X - Polynomial.C r₁ ∣ (-b₂) - (-Polynomial.C y₁) := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_neg, Polynomial.eval_neg, Polynomial.eval_C, hb2_r1, sub_self]
      have hd2 : Polynomial.X - Polynomial.C r₂ ∣ (-b₂) - Polynomial.C y₂ := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_neg, Polynomial.eval_C, hb2_r2, neg_neg, sub_self]
      rw [hm_cong _ (-b₂) (-Polynomial.C y₁) hd1, hm_cong _ (-b₂) (Polynomial.C y₂) hd2]
    have hI_H1 : j45MumfordIdeal ((Polynomial.X - Polynomial.C r₁) ^ 2) H₁ =
        j45MumfordIdeal (Polynomial.X - Polynomial.C r₁) (Polynomial.C y₁) *
        j45MumfordIdeal (Polynomial.X - Polynomial.C r₁) (Polynomial.C y₁) := by
      rw [sq, ← hm_comp (Polynomial.X - Polynomial.C r₁) (Polynomial.X - Polynomial.C r₁)
        H₁ hm1 hm1 (by rw [← sq]; exact hred_H1.2.2.2)]
      rw [hm_cong _ H₁ (Polynomial.C y₁) hdvd_H1_r1]
    have hI_H2 : j45MumfordIdeal ((Polynomial.X - Polynomial.C r₂) ^ 2) H₂ =
        j45MumfordIdeal (Polynomial.X - Polynomial.C r₂) (Polynomial.C y₂) *
        j45MumfordIdeal (Polynomial.X - Polynomial.C r₂) (Polynomial.C y₂) := by
      rw [sq, ← hm_comp (Polynomial.X - Polynomial.C r₂) (Polynomial.X - Polynomial.C r₂)
        H₂ hm2 hm2 (by rw [← sq]; exact hred_H2.2.2.2)]
      rw [hm_cong _ H₂ (Polynomial.C y₂) hdvd_H2_r2]
    have hcanc1 :
        j45MumfordIdeal (Polynomial.X - Polynomial.C r₁) (Polynomial.C y₁) *
        j45MumfordIdeal (Polynomial.X - Polynomial.C r₁) (-Polynomial.C y₁) =
          Ideal.span {(⟨Polynomial.X - Polynomial.C r₁, 0⟩ : CoordRing45 ℚ)} :=
      h_mum.2.2.1 (Polynomial.X - Polynomial.C r₁) (Polynomial.C y₁) hm1 (hcurve_dvd_pt r₁ y₁ hF₁)
    have hcanc2 :
        j45MumfordIdeal (Polynomial.X - Polynomial.C r₂) (Polynomial.C y₂) *
        j45MumfordIdeal (Polynomial.X - Polynomial.C r₂) (-Polynomial.C y₂) =
          Ideal.span {(⟨Polynomial.X - Polynomial.C r₂, 0⟩ : CoordRing45 ℚ)} :=
      h_mum.2.2.1 (Polynomial.X - Polynomial.C r₂) (Polynomial.C y₂) hm2 (hcurve_dvd_pt r₂ y₂ hF₂)
    have hpair_add :
        j45MumfordPair45 h_mum (D₁ + D₂) = ((Polynomial.X - Polynomial.C r₁) ^ 2, H₁) := by
      have hadd_cls := hcls_add D₁ D₂ _ _ hp1_cls hp2_cls
      rw [hI_D1, hI_D2] at hadd_cls
      have hid_eq :
          (j45MumfordIdeal (Polynomial.X - Polynomial.C r₁) (Polynomial.C y₁) *
            j45MumfordIdeal (Polynomial.X - Polynomial.C r₂) (Polynomial.C y₂)) *
          (j45MumfordIdeal (Polynomial.X - Polynomial.C r₁) (Polynomial.C y₁) *
            j45MumfordIdeal (Polynomial.X - Polynomial.C r₂) (-Polynomial.C y₂)) =
          j45MumfordIdeal ((Polynomial.X - Polynomial.C r₁) ^ 2) H₁ *
            Ideal.span {(⟨Polynomial.X - Polynomial.C r₂, 0⟩ : CoordRing45 ℚ)} := by
        rw [hI_H1, ← hcanc2]
        let A₁ := j45MumfordIdeal (Polynomial.X - Polynomial.C r₁) (Polynomial.C y₁)
        let B₁ := j45MumfordIdeal (Polynomial.X - Polynomial.C r₂) (Polynomial.C y₂)
        let B₂ := j45MumfordIdeal (Polynomial.X - Polynomial.C r₂) (-Polynomial.C y₂)
        calc (A₁ * B₁) * (A₁ * B₂)
            = A₁ * (B₁ * (A₁ * B₂)) := @Ideal.mul_assoc _ _ A₁ B₁ (A₁ * B₂)
          _ = A₁ * ((B₁ * A₁) * B₂) := by rw [← @Ideal.mul_assoc _ _ B₁ A₁ B₂]
          _ = A₁ * ((A₁ * B₁) * B₂) := by rw [@Ideal.mul_comm _ _ B₁ A₁]
          _ = A₁ * (A₁ * (B₁ * B₂)) := by rw [@Ideal.mul_assoc _ _ A₁ B₁ B₂]
          _ = (A₁ * A₁) * (B₁ * B₂) := (@Ideal.mul_assoc _ _ A₁ A₁ (B₁ * B₂)).symm
      rw [hid_eq] at hadd_cls
      exact hpair_of_cls (D₁ + D₂) _ H₁ hred_H1 (hcls_strip _ _ _ (hx_sub_ne r₂) hadd_cls)
    have hpair_sub :
        j45MumfordPair45 h_mum (D₁ - D₂) = ((Polynomial.X - Polynomial.C r₂) ^ 2, H₂) := by
      have hneg_cls : j45ClassOfIdeal (-D₂)
          (j45MumfordIdeal (j45MumfordPair45 h_mum D₂).1 (-(j45MumfordPair45 h_mum D₂).2)) :=
        hcls_neg D₂ _ _ hp2_red.1 hp2_red.2.2.2 hp2_cls
      have hsub_cls := hcls_add D₁ (-D₂) _ _ hp1_cls hneg_cls
      rw [← sub_eq_add_neg, hI_D1, hI_nD2] at hsub_cls
      have hid_eq :
          (j45MumfordIdeal (Polynomial.X - Polynomial.C r₁) (Polynomial.C y₁) *
            j45MumfordIdeal (Polynomial.X - Polynomial.C r₂) (Polynomial.C y₂)) *
          (j45MumfordIdeal (Polynomial.X - Polynomial.C r₁) (-Polynomial.C y₁) *
            j45MumfordIdeal (Polynomial.X - Polynomial.C r₂) (Polynomial.C y₂)) =
          j45MumfordIdeal ((Polynomial.X - Polynomial.C r₂) ^ 2) H₂ *
            Ideal.span {(⟨Polynomial.X - Polynomial.C r₁, 0⟩ : CoordRing45 ℚ)} := by
        rw [hI_H2, ← hcanc1]
        let A₁ := j45MumfordIdeal (Polynomial.X - Polynomial.C r₁) (Polynomial.C y₁)
        let A₂ := j45MumfordIdeal (Polynomial.X - Polynomial.C r₁) (-Polynomial.C y₁)
        let B₁ := j45MumfordIdeal (Polynomial.X - Polynomial.C r₂) (Polynomial.C y₂)
        calc (A₁ * B₁) * (A₂ * B₁)
            = A₁ * (B₁ * (A₂ * B₁)) := @Ideal.mul_assoc _ _ A₁ B₁ (A₂ * B₁)
          _ = A₁ * ((B₁ * A₂) * B₁) := by rw [← @Ideal.mul_assoc _ _ B₁ A₂ B₁]
          _ = A₁ * ((A₂ * B₁) * B₁) := by rw [@Ideal.mul_comm _ _ B₁ A₂]
          _ = A₁ * (A₂ * (B₁ * B₁)) := by rw [@Ideal.mul_assoc _ _ A₂ B₁ B₁]
          _ = (A₁ * A₂) * (B₁ * B₁) := (@Ideal.mul_assoc _ _ A₁ A₂ (B₁ * B₁)).symm
          _ = (B₁ * B₁) * (A₁ * A₂) := @Ideal.mul_comm _ _ (A₁ * A₂) (B₁ * B₁)
      rw [hid_eq] at hsub_cls
      exact hpair_of_cls (D₁ - D₂) _ H₂ hred_H2 (hcls_strip _ _ _ (hx_sub_ne r₁) hsub_cls)
    rcases j45_shared_root_deg2_case1_alg r₁ r₂ y₁ y₂ hr hy₁ hy₂ hF₁ hF₂ with
      ⟨hd1_eq, hd2_eq, ⟨hf1_ne, hf2_ne⟩, hbiquad_id⟩
    rcases hk_scale D₁ with ⟨αx, hαx, hx⟩
    rcases hk_scale D₂ with ⟨αy, hαy, hy⟩
    rcases hk_scale (D₁ + D₂) with ⟨αz, hαz, hz⟩
    rcases hk_scale (D₁ - D₂) with ⟨αw, hαw, hw⟩
    rw [ha1_eq, hb1_eq] at hx
    rw [← ha_eq, ha1_eq, hb2_eq] at hy
    rw [hpair_add] at hz
    rw [hpair_sub] at hw
    have hz' : ∀ i : Fin 4,
        (rkummerMap45 h_mum (D₁ + D₂) i : ℚ) =
          (αz / (4 * (polyF45 ℚ).eval r₁)) * rkummerDeltaR45 ![0, 1, r₁, r₁ ^ 2] i := by
      intro i
      rw [hz i, hd1_eq i]
      symm
      rw [← mul_assoc, div_mul_cancel₀ _ hf1_ne]
    have hw' : ∀ i : Fin 4,
        (rkummerMap45 h_mum (D₁ - D₂) i : ℚ) =
          (αw / (4 * (polyF45 ℚ).eval r₂)) * rkummerDeltaR45 ![0, 1, r₂, r₂ ^ 2] i := by
      intro i
      rw [hw i, hd2_eq i]
      symm
      rw [← mul_assoc, div_mul_cancel₀ _ hf2_ne]
    exact hb_transfer _ _ _ _ _ _ _ _ αx αy (αz / (4 * (polyF45 ℚ).eval r₁))
      (αw / (4 * (polyF45 ℚ).eval r₂)) ((r₁ - r₂) ^ 4) hαx hαy hx hy hz' hw' hbiquad_id
  · let D₁' : J45 ℚ := if swapped then D₂ else D₁
    let D₂' : J45 ℚ := if swapped then D₁ else D₂
    let B' : J45 ℚ := if negated then -D₂' else D₂'
    have hD1'_red : IsReducedMumford45
        (j45MumfordPair45 h_mum D₁').1 (j45MumfordPair45 h_mum D₁').2 := (hpair_spec D₁').1
    have hD1'_cls : j45ClassOfIdeal D₁'
        (j45MumfordIdeal (j45MumfordPair45 h_mum D₁').1 (j45MumfordPair45 h_mum D₁').2) :=
      (hpair_spec D₁').2.1
    have hD2'_red : IsReducedMumford45
        (j45MumfordPair45 h_mum D₂').1 (j45MumfordPair45 h_mum D₂').2 := (hpair_spec D₂').1
    have hD2'_cls : j45ClassOfIdeal D₂'
        (j45MumfordIdeal (j45MumfordPair45 h_mum D₂').1 (j45MumfordPair45 h_mum D₂').2) :=
      (hpair_spec D₂').2.1
    have hp1'_eq : j45MumfordPair45 h_mum D₁' =
        (if swapped then (j45MumfordPair45 h_mum D₂) else (j45MumfordPair45 h_mum D₁)) := by
      cases swapped <;> rfl
    have hp2'_eq : j45MumfordPair45 h_mum D₂' =
        (if swapped then (j45MumfordPair45 h_mum D₁) else (j45MumfordPair45 h_mum D₂)) := by
      cases swapped <;> rfl
    have hB'_pair : j45MumfordPair45 h_mum B' =
        ((j45MumfordPair45 h_mum D₂').1,
         if negated then -(j45MumfordPair45 h_mum D₂').2 else (j45MumfordPair45 h_mum D₂').2) := by
      cases negated
      · rfl
      · change j45MumfordPair45 h_mum (-D₂') = _
        have hred_neg : IsReducedMumford45
            (j45MumfordPair45 h_mum D₂').1 (-(j45MumfordPair45 h_mum D₂').2) := by
          refine ⟨hD2'_red.1, hD2'_red.2.1, ?_, ?_⟩
          · rw [Polynomial.degree_neg]; exact hD2'_red.2.2.1
          · rw [neg_sq]; exact hD2'_red.2.2.2
        exact hpair_of_cls (-D₂') _ _ hred_neg
          (hcls_neg D₂' _ _ hD2'_red.1 hD2'_red.2.2.2 hD2'_cls)
    have hB'_red : IsReducedMumford45 (j45MumfordPair45 h_mum B').1 (j45MumfordPair45 h_mum B').2 :=
      (hpair_spec B').1
    have hB'_cls : j45ClassOfIdeal B'
        (j45MumfordIdeal (j45MumfordPair45 h_mum B').1 (j45MumfordPair45 h_mum B').2) :=
      (hpair_spec B').2.1
    have hpB'_1 : (j45MumfordPair45 h_mum B').1 =
        (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C u₂) := by
      rw [hB'_pair]
      dsimp only
      rw [hp2'_eq]
      exact hp2_1
    have hpB'_2 : (j45MumfordPair45 h_mum B').2 =
        Polynomial.C ((y₂ - y_r) / (u₂ - r)) * (Polynomial.X - Polynomial.C r) +
          Polynomial.C y_r := by
      rw [hB'_pair]
      dsimp only
      rw [hp2'_eq]
      exact hb2'_eq
    have hTarget_canon : Target D₁' B' := by
      have hm_r : (Polynomial.X - Polynomial.C r).Monic := Polynomial.monic_X_sub_C r
      have hm_u2 : (Polynomial.X - Polynomial.C u₂).Monic := Polynomial.monic_X_sub_C u₂
      rcases hrat_dist r u₂ y_r y₂ hru₂ hFr hFu₂ with ⟨hred_RU, hRU_r, hRU_u2, _⟩
      rcases hrat_dist r u₂ y_r (-y₂) hru₂ hFr (by rw [neg_sq]; exact hFu₂) with
        ⟨hred_RmU, hRmU_r, hRmU_u2, _⟩
      have hI_B' : j45MumfordIdeal (j45MumfordPair45 h_mum B').1 (j45MumfordPair45 h_mum B').2 =
          j45MumfordIdeal (Polynomial.X - Polynomial.C r) (Polynomial.C y_r) *
          j45MumfordIdeal (Polynomial.X - Polynomial.C u₂) (Polynomial.C y₂) := by
        rw [hpB'_1, hpB'_2, ← hm_comp (Polynomial.X - Polynomial.C r) (Polynomial.X -
            Polynomial.C u₂)
          _ hm_r hm_u2 hred_RU.2.2.2]
        have hd1 : Polynomial.X - Polynomial.C r ∣
            (Polynomial.C ((y₂ - y_r) / (u₂ - r)) * (Polynomial.X - Polynomial.C r) +
              Polynomial.C y_r) -
              Polynomial.C y_r := by
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
            Polynomial.eval_C, hRU_r, sub_self]
        have hd2 : Polynomial.X - Polynomial.C u₂ ∣
            (Polynomial.C ((y₂ - y_r) / (u₂ - r)) * (Polynomial.X - Polynomial.C r) +
              Polynomial.C y_r) -
              Polynomial.C y₂ := by
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
            Polynomial.eval_C, hRU_u2, sub_self]
        rw [hm_cong _ _ (Polynomial.C y_r) hd1, hm_cong _ _ (Polynomial.C y₂) hd2]
      have hI_nB' : j45MumfordIdeal (j45MumfordPair45 h_mum B').1 (-(j45MumfordPair45 h_mum B').2) =
          j45MumfordIdeal (Polynomial.X - Polynomial.C r) (-Polynomial.C y_r) *
          j45MumfordIdeal (Polynomial.X - Polynomial.C u₂) (-Polynomial.C y₂) := by
        rw [hpB'_1, hpB'_2]
        have hdiv_nRU :
            (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C u₂) ∣
              curvePoly45 ℚ -
                (-(Polynomial.C ((y₂ - y_r) / (u₂ - r)) * (Polynomial.X - Polynomial.C r) +
                  Polynomial.C y_r)) ^ 2 := by
          rw [neg_sq]; exact hred_RU.2.2.2
        rw [← hm_comp (Polynomial.X - Polynomial.C r) (Polynomial.X -
            Polynomial.C u₂) _ hm_r hm_u2 hdiv_nRU]
        have hd1 : Polynomial.X - Polynomial.C r ∣
            -(Polynomial.C ((y₂ - y_r) / (u₂ - r)) * (Polynomial.X - Polynomial.C r) +
              Polynomial.C y_r) -
              (-Polynomial.C y_r) := by
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
            Polynomial.eval_neg, Polynomial.eval_neg, Polynomial.eval_C, hRU_r, sub_self]
        have hd2 : Polynomial.X - Polynomial.C u₂ ∣
            -(Polynomial.C ((y₂ - y_r) / (u₂ - r)) * (Polynomial.X - Polynomial.C r) +
              Polynomial.C y_r) -
              (-Polynomial.C y₂) := by
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
            Polynomial.eval_neg, Polynomial.eval_neg, Polynomial.eval_C, hRU_u2, sub_self]
        rw [hm_cong _ _ (-Polynomial.C y_r) hd1, hm_cong _ _ (-Polynomial.C y₂) hd2]
      have hcanc_r :
          j45MumfordIdeal (Polynomial.X - Polynomial.C r) (Polynomial.C y_r) *
          j45MumfordIdeal (Polynomial.X - Polynomial.C r) (-Polynomial.C y_r) =
            Ideal.span {(⟨Polynomial.X - Polynomial.C r, 0⟩ : CoordRing45 ℚ)} :=
        h_mum.2.2.1 (Polynomial.X -
          Polynomial.C r) (Polynomial.C y_r) hm_r (hcurve_dvd_pt r y_r hFr)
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
        let D_E2 : ℚ := j45Sr2aDE2 r u₂ y_r
        let H_E2 : Polynomial ℚ := j45Sr2aHE2 r u₂ y_r y₂
        let A_E2 : Polynomial ℚ := j45Sr2aAE2 r u₂
        rcases j45_kummer_of_deg4_reduction (3 * r + u₂) (3 * r ^ 2 + 3 * r * u₂)
            (r ^ 3 + 3 * r ^ 2 * u₂) (r ^ 3 * u₂)
            (H_E2.coeff 3) (H_E2.coeff 2) (H_E2.coeff 1) (H_E2.coeff 0) D_E2 hD_E2_ne
            (by rw [← hAE2_exp, ← hHE2_exp]; exact hdeg4_eq) with
          ⟨_, a_red, ℓ, μ, ha_red_m, ha_red_deg, hℓ_ne, hμ_ne, hfac_red, hz_eq⟩
        rw [← hAE2_exp] at hfac_red
        rw [← hHE2_exp] at hfac_red hz_eq
        let H_rat : Polynomial ℚ := Polynomial.C D_E2⁻¹ * H_E2
        have hA_E2_m : A_E2.Monic := (hm_r.pow 3).mul hm_u2
        have hdiv_A_E2 : A_E2 ∣ curvePoly45 ℚ - H_rat ^ 2 := by
          refine ⟨-(Polynomial.C ℓ * a_red), ?_⟩
          calc curvePoly45 ℚ - H_rat ^ 2
              = -((Polynomial.C D_E2⁻¹ * H_E2) ^ 2 - curvePoly45 ℚ) := by dsimp only [H_rat]; ring
            _ = -(A_E2 * (Polynomial.C ℓ * a_red)) := congrArg Neg.neg hfac_red
            _ = A_E2 * -(Polynomial.C ℓ * a_red) := by ring
        have hdiv_ared : a_red ∣ curvePoly45 ℚ - H_rat ^ 2 := by
          refine ⟨-(Polynomial.C ℓ * A_E2), ?_⟩
          calc curvePoly45 ℚ - H_rat ^ 2
              = -((Polynomial.C D_E2⁻¹ * H_E2) ^ 2 - curvePoly45 ℚ) := by dsimp only [H_rat]; ring
            _ = -(A_E2 * (Polynomial.C ℓ * a_red)) := congrArg Neg.neg hfac_red
            _ = a_red * -(Polynomial.C ℓ * A_E2) := by ring
        have hI_add :
            j45MumfordIdeal (j45MumfordPair45 h_mum D₁').1 (j45MumfordPair45 h_mum D₁').2 *
            j45MumfordIdeal (j45MumfordPair45 h_mum B').1 (j45MumfordPair45 h_mum B').2 =
              j45MumfordIdeal A_E2 H_rat := by
          have hdiv_scale : ∀ (D : ℚ) (hD : D ≠ 0) (a H b q : Polynomial ℚ),
              H - Polynomial.C D * b = a * q → a ∣ b - Polynomial.C D⁻¹ * H := by
            intro D hD a H b q hq
            refine ⟨-(Polynomial.C D⁻¹ * q), ?_⟩
            have hc : Polynomial.C D⁻¹ * Polynomial.C D = (1 : Polynomial ℚ) := by
              rw [← map_mul, inv_mul_cancel₀ hD, map_one]
            calc b - Polynomial.C D⁻¹ * H
                = -(Polynomial.C D⁻¹ * (H - Polynomial.C D * b)) := by
                    rw [mul_sub, ← mul_assoc, hc, one_mul, neg_sub]
              _ = -(Polynomial.C D⁻¹ * (a * q)) := by rw [hq]
              _ = a * -(Polynomial.C D⁻¹ * q) := by ring
          have hdvd1 : (j45MumfordPair45 h_mum D₁').1 ∣ (j45MumfordPair45 h_mum D₁').2 - H_rat := by
            rw [hpD1'_1, hpD1'_2]
            rcases hdvd_E2_1 with ⟨q, hq⟩
            exact hdiv_scale D_E2 hD_E2_ne _ H_E2 _ q hq
          have hdvd2 : (j45MumfordPair45 h_mum B').1 ∣ (j45MumfordPair45 h_mum B').2 - H_rat := by
            rw [hpB'_1, hpB'_2]
            rcases hdvd_E2_2 with ⟨q, hq⟩
            exact hdiv_scale D_E2 hD_E2_ne _ H_E2 _ q hq
          rw [hm_cong _ _ H_rat hdvd1, hm_cong _ _ H_rat hdvd2, hpD1'_1, hpB'_1]
          have hA_eq : (Polynomial.X - Polynomial.C r) ^ 2 *
              ((Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C u₂)) = A_E2 := by
            dsimp only [A_E2, j45Sr2aAE2]; ring
          rw [← hA_eq] at hdiv_A_E2 ⊢
          exact hm_comp _ _ H_rat (hm_r.pow 2) (hm_r.mul hm_u2) hdiv_A_E2
        have hpair_add : j45MumfordPair45 h_mum (D₁' + B') = (a_red, (-H_rat) %ₘ a_red) := by
          have hcls_sum := hcls_add D₁' B' _ _ hD1'_cls hB'_cls
          rw [hI_add] at hcls_sum
          exact hpair_of_red (D₁' + B') (j45MumfordIdeal A_E2 H_rat) a_red H_rat hcls_sum
            ha_red_m ha_red_deg hdiv_ared (hm_red A_E2 a_red H_rat ℓ hA_E2_m ha_red_m hℓ_ne
              hfac_red)
        have hI_D1'_fac :
            j45MumfordIdeal (j45MumfordPair45 h_mum D₁').1 (j45MumfordPair45 h_mum D₁').2 =
              j45MumfordIdeal (Polynomial.X - Polynomial.C r) (Polynomial.C y_r) *
              j45MumfordIdeal (Polynomial.X - Polynomial.C r) (Polynomial.C y_r) := by
          rw [hpD1'_1, hpD1'_2, sq, ← hm_comp (Polynomial.X - Polynomial.C r) (Polynomial.X -
              Polynomial.C r)
            _ hm_r hm_r (by
                rw [← sq]; exact hred_HR.2.2.2), hm_cong _ _ (Polynomial.C y_r) hdvd_HR_r]
        have hpair_sub :
            j45MumfordPair45 h_mum (D₁' - B') =
              ((Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C u₂),
               Polynomial.C ((-y₂ - y_r) / (u₂ - r)) * (Polynomial.X - Polynomial.C r) +
                 Polynomial.C y_r) := by
          have hneg_B'_cls : j45ClassOfIdeal (-B')
              (j45MumfordIdeal (j45MumfordPair45 h_mum B').1 (-(j45MumfordPair45 h_mum B').2)) :=
            hcls_neg B' _ _ hB'_red.1 hB'_red.2.2.2 hB'_cls
          have hsub_cls := hcls_add D₁' (-B') _ _ hD1'_cls hneg_B'_cls
          rw [← sub_eq_add_neg, hI_D1'_fac, hI_nB'] at hsub_cls
          have hI_RmU :
              j45MumfordIdeal ((Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C u₂))
                (Polynomial.C ((-y₂ - y_r) / (u₂ - r)) * (Polynomial.X - Polynomial.C r) +
                  Polynomial.C y_r) =
                j45MumfordIdeal (Polynomial.X - Polynomial.C r) (Polynomial.C y_r) *
                j45MumfordIdeal (Polynomial.X - Polynomial.C u₂) (-Polynomial.C y₂) := by
            rw [← hm_comp (Polynomial.X - Polynomial.C r) (Polynomial.X - Polynomial.C u₂)
              _ hm_r hm_u2 hred_RmU.2.2.2]
            have hd1 : Polynomial.X - Polynomial.C r ∣
                (Polynomial.C ((-y₂ - y_r) / (u₂ - r)) * (Polynomial.X - Polynomial.C r) +
                  Polynomial.C y_r) -
                  Polynomial.C y_r := by
              rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
                Polynomial.eval_C, hRmU_r, sub_self]
            have hd2 : Polynomial.X - Polynomial.C u₂ ∣
                (Polynomial.C ((-y₂ - y_r) / (u₂ - r)) * (Polynomial.X - Polynomial.C r) +
                  Polynomial.C y_r) -
                  (-Polynomial.C y₂) := by
              rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
                Polynomial.eval_neg, Polynomial.eval_C, hRmU_u2, sub_self]
            rw [hm_cong _ _ (Polynomial.C y_r) hd1, hm_cong _ _ (-Polynomial.C y₂) hd2]
          have hid_eq :
              (j45MumfordIdeal (Polynomial.X - Polynomial.C r) (Polynomial.C y_r) *
                j45MumfordIdeal (Polynomial.X - Polynomial.C r) (Polynomial.C y_r)) *
              (j45MumfordIdeal (Polynomial.X - Polynomial.C r) (-Polynomial.C y_r) *
                j45MumfordIdeal (Polynomial.X - Polynomial.C u₂) (-Polynomial.C y₂)) =
              j45MumfordIdeal ((Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C u₂))
                (Polynomial.C ((-y₂ - y_r) / (u₂ - r)) * (Polynomial.X - Polynomial.C r) +
                  Polynomial.C y_r) *
                Ideal.span {(⟨Polynomial.X - Polynomial.C r, 0⟩ : CoordRing45 ℚ)} := by
            rw [hI_RmU, ← hcanc_r]
            let A₁ := j45MumfordIdeal (Polynomial.X - Polynomial.C r) (Polynomial.C y_r)
            let A₂ := j45MumfordIdeal (Polynomial.X - Polynomial.C r) (-Polynomial.C y_r)
            let B₂ := j45MumfordIdeal (Polynomial.X - Polynomial.C u₂) (-Polynomial.C y₂)
            calc (A₁ * A₁) * (A₂ * B₂)
                = A₁ * (A₁ * (A₂ * B₂)) := @Ideal.mul_assoc _ _ A₁ A₁ (A₂ * B₂)
              _ = A₁ * ((A₁ * A₂) * B₂) := by rw [← @Ideal.mul_assoc _ _ A₁ A₂ B₂]
              _ = A₁ * (B₂ * (A₁ * A₂)) := by rw [@Ideal.mul_comm _ _ (A₁ * A₂) B₂]
              _ = (A₁ * B₂) * (A₁ * A₂) := (@Ideal.mul_assoc _ _ A₁ B₂ (A₁ * A₂)).symm
          rw [hid_eq] at hsub_cls
          exact hpair_of_cls (D₁' - B') _ _ hred_RmU (hcls_strip _ _ _ (hx_sub_ne r) hsub_cls)
        have h4f_ne : 4 * (polyF45 ℚ).eval r ≠ 0 := by
          have h5f : 5 * (polyF45 ℚ).eval r = y_r ^ 2 := by
            rw [hFr]; simp only [curvePoly45, Polynomial.eval_mul, Polynomial.eval_ofNat]
          intro h0
          have hy0 : y_r ^ 2 = 0 := by linarith only [h5f, h0]
          exact hyr (eq_zero_of_pow_eq_zero hy0)
        have h5ur_ne : 5 * (u₂ - r) ^ 2 ≠ 0 :=
          mul_ne_zero (by norm_num) (pow_ne_zero 2 (sub_ne_zero.mpr hru₂.symm))
        rcases hk_scale D₁' with ⟨αx, hαx, hx⟩
        rcases hk_scale B' with ⟨αy, hαy, hy⟩
        rcases hk_scale (D₁' + B') with ⟨αz, hαz, hz⟩
        rcases hk_scale (D₁' - B') with ⟨αw, hαw, hw⟩
        have hx' : ∀ i : Fin 4,
            (rkummerMap45 h_mum D₁' i : ℚ) =
              (αx / (4 * (polyF45 ℚ).eval r)) * rkummerDeltaR45 ![0, 1, r, r ^ 2] i := by
          intro i
          rw [hx i, hpD1'_1, hpD1'_2, hdelta_2R i]
          symm
          rw [← mul_assoc, div_mul_cancel₀ _ h4f_ne]
        have hy' : ∀ i : Fin 4,
            (rkummerMap45 h_mum B' i : ℚ) =
              (αy / (5 * (u₂ - r) ^ 2)) * j45Sr2aYUs r u₂ y_r y₂ i := by
          intro i
          rw [hy i, hpB'_1, hpB'_2]
          dsimp only [j45Sr2aYUs]
          symm
          rw [← mul_assoc, div_mul_cancel₀ _ h5ur_ne]
        let z_E2 : Fin 4 → ℚ := j45Sr2aZE2 r u₂ y_r y₂
        have hz' : ∀ i : Fin 4,
            (rkummerMap45 h_mum (D₁' + B') i : ℚ) =
              (αz * (125 / μ)) * (z_E2 i / 125) := by
          intro i
          have hzi : rkummerRat45 a_red ((-H_rat) %ₘ a_red) i = z_E2 i / μ := by
            have hze := hz_eq i
            dsimp only [H_rat, z_E2, j45Sr2aZE2]
            rw [hze]
            field_simp [hμ_ne]
            ring
          rw [hz i, hpair_add, hzi]
          field_simp [hμ_ne]
        have hw' : ∀ i : Fin 4,
            (rkummerMap45 h_mum (D₁' - B') i : ℚ) =
              (αw / (5 * (u₂ - r) ^ 2)) * j45Sr2aYUs r u₂ y_r (-y₂) i := by
          intro i
          rw [hw i, hpair_sub]
          dsimp only [j45Sr2aYUs]
          symm
          rw [← mul_assoc, div_mul_cancel₀ _ h5ur_ne]
        exact hb_transfer _ _ _ _ _ _ _ _
          (αx / (4 * (polyF45 ℚ).eval r)) (αy / (5 * (u₂ - r) ^ 2))
          (αz * (125 / μ)) (αw / (5 * (u₂ - r) ^ 2)) ((u₂ - r) ^ 2)
          (div_ne_zero hαx h4f_ne) (div_ne_zero hαy h5ur_ne)
          hx' hy' hz' hw' hbiquad_id
      · have hpD1'_1 : (j45MumfordPair45 h_mum D₁').1 =
            (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C u₁) := by
          rw [hp1'_eq]; exact hp1_1
        have hpD1'_2 : (j45MumfordPair45 h_mum D₁').2 =
            Polynomial.C ((y₁ - y_r) / (u₁ - r)) * (Polynomial.X - Polynomial.C r) +
              Polynomial.C y_r := by
          rw [hp1'_eq]; exact hp1_2
        set h₁ : ℚ := u₁ - r
        set h₂ : ℚ := u₂ - r
        have hh₁ : h₁ ≠ 0 := sub_ne_zero.mpr hu1r
        have hh₂ : h₂ ≠ 0 := sub_ne_zero.mpr hru₂.symm
        have hdiff : h₁ ≠ h₂ := fun h => hu1u2 (by linarith only [h])
        have hrh1 : r + h₁ = u₁ := by dsimp only [h₁]; ring
        have hrh2 : r + h₂ = u₂ := by dsimp only [h₂]; ring
        rw [← hrh1] at hu1r hpD1'_1 hu1u2 hFu₁
        rw [← hrh2] at hru₂ hpB'_1 hI_B' hI_nB' hu1u2 hFu₂
        let u₁' : ℚ := r + h₁
        let u₂' : ℚ := r + h₂
        let Fr : ℚ := j45Sr2Fr r
        let x₄ : ℚ := j45Sr2X4 r h₁ y_r y₁
        let y₄ : ℚ := j45Sr2X4 r h₂ y_r y₂
        let X : Fin 4 → ℚ := j45Sr2X r h₁ x₄
        let Y : Fin 4 → ℚ := j45Sr2X r h₂ y₄
        let D_cl : ℚ := 2 * y_r * (h₁ - h₂)
        let H_cl : Polynomial ℚ := j45Sr2Hcl r h₁ h₂ y_r y₁ y₂
        let A_cl : Polynomial ℚ := j45Sr2Acl r h₁ h₂
        let E₁ : ℚ := 2 * r + u₁' + u₂'
        let E₂ : ℚ := r ^ 2 + 2 * r * (u₁' + u₂') + u₁' * u₂'
        let E₃ : ℚ := r ^ 2 * (u₁' + u₂') + 2 * r * u₁' * u₂'
        let E₄ : ℚ := r ^ 2 * u₁' * u₂'
        rcases j45_shared_root_deg2_case2b_setup_top3 r h₁ h₂ y_r y₁ y₂ hh₁ hh₂ hdiff hyr hFr hFu₁
            hFu₂ with
          ⟨hDcl_ne, hFr_eq, hX_eq, hY_eq, hAcl_exp, hHcl_exp,
           ⟨_, _, _, hz1_eq, hz2_eq, hz3_eq, hz4_eq⟩,
           hdeg4_eq, ⟨hdvd_cl1, hdvd_cl2⟩, hw_eq, htop3⟩
        rcases j45_kummer_of_deg4_reduction E₁ E₂ E₃ E₄
            (H_cl.coeff 3) (H_cl.coeff 2) (H_cl.coeff 1) (H_cl.coeff 0) D_cl hDcl_ne
            (by rw [← hAcl_exp, ← hHcl_exp]; exact hdeg4_eq) with
          ⟨_, a_red, ℓ, μ, ha_red_m, ha_red_deg, hℓ_ne, hμ_ne, hfac_red, hz_eq⟩
        rw [← hAcl_exp] at hfac_red
        rw [← hHcl_exp] at hfac_red hz_eq
        let H_rat : Polynomial ℚ := Polynomial.C D_cl⁻¹ * H_cl
        have hA_cl_m : A_cl.Monic :=
          ((hm_r.pow 2).mul (Polynomial.monic_X_sub_C u₁')).mul (Polynomial.monic_X_sub_C u₂')
        have hdiv_A_cl : A_cl ∣ curvePoly45 ℚ - H_rat ^ 2 := by
          refine ⟨-(Polynomial.C ℓ * a_red), ?_⟩
          calc curvePoly45 ℚ - H_rat ^ 2
              = -((Polynomial.C D_cl⁻¹ * H_cl) ^ 2 - curvePoly45 ℚ) := by dsimp only [H_rat]; ring
            _ = -(A_cl * (Polynomial.C ℓ * a_red)) := congrArg Neg.neg hfac_red
            _ = A_cl * -(Polynomial.C ℓ * a_red) := by ring
        have hdiv_ared : a_red ∣ curvePoly45 ℚ - H_rat ^ 2 := by
          refine ⟨-(Polynomial.C ℓ * A_cl), ?_⟩
          calc curvePoly45 ℚ - H_rat ^ 2
              = -((Polynomial.C D_cl⁻¹ * H_cl) ^ 2 - curvePoly45 ℚ) := by dsimp only [H_rat]; ring
            _ = -(A_cl * (Polynomial.C ℓ * a_red)) := congrArg Neg.neg hfac_red
            _ = a_red * -(Polynomial.C ℓ * A_cl) := by ring
        have hI_add :
            j45MumfordIdeal (j45MumfordPair45 h_mum D₁').1 (j45MumfordPair45 h_mum D₁').2 *
            j45MumfordIdeal (j45MumfordPair45 h_mum B').1 (j45MumfordPair45 h_mum B').2 =
              j45MumfordIdeal A_cl H_rat := by
          have hdiv_scale : ∀ (D : ℚ) (hD : D ≠ 0) (a H b q : Polynomial ℚ),
              H - Polynomial.C D * b = a * q → a ∣ b - Polynomial.C D⁻¹ * H := by
            intro D hD a H b q hq
            refine ⟨-(Polynomial.C D⁻¹ * q), ?_⟩
            have hc : Polynomial.C D⁻¹ * Polynomial.C D = (1 : Polynomial ℚ) := by
              rw [← map_mul, inv_mul_cancel₀ hD, map_one]
            calc b - Polynomial.C D⁻¹ * H
                = -(Polynomial.C D⁻¹ * (H - Polynomial.C D * b)) := by
                    rw [mul_sub, ← mul_assoc, hc, one_mul, neg_sub]
              _ = -(Polynomial.C D⁻¹ * (a * q)) := by rw [hq]
              _ = a * -(Polynomial.C D⁻¹ * q) := by ring
          have hdvd1 : (j45MumfordPair45 h_mum D₁').1 ∣ (j45MumfordPair45 h_mum D₁').2 - H_rat := by
            rw [hpD1'_1, hpD1'_2]
            rcases hdvd_cl1 with ⟨q, hq⟩
            exact hdiv_scale D_cl hDcl_ne _ H_cl _ q hq
          have hdvd2 : (j45MumfordPair45 h_mum B').1 ∣ (j45MumfordPair45 h_mum B').2 - H_rat := by
            rw [hpB'_1, hpB'_2]
            rcases hdvd_cl2 with ⟨q, hq⟩
            exact hdiv_scale D_cl hDcl_ne _ H_cl _ q hq
          rw [hm_cong _ _ H_rat hdvd1, hm_cong _ _ H_rat hdvd2, hpD1'_1, hpB'_1]
          have hA_eq :
              ((Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C (r + h₁))) *
              ((Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C (r + h₂))) = A_cl :=
                by
            dsimp only [A_cl, j45Sr2Acl]; ring
          rw [← hA_eq] at hdiv_A_cl ⊢
          exact hm_comp _ _ H_rat (hm_r.mul (Polynomial.monic_X_sub_C (r + h₁)))
            (hm_r.mul (Polynomial.monic_X_sub_C (r + h₂))) hdiv_A_cl
        have hpair_add : j45MumfordPair45 h_mum (D₁' + B') = (a_red, (-H_rat) %ₘ a_red) := by
          have hcls_sum := hcls_add D₁' B' _ _ hD1'_cls hB'_cls
          rw [hI_add] at hcls_sum
          exact hpair_of_red (D₁' + B') (j45MumfordIdeal A_cl H_rat) a_red H_rat hcls_sum
            ha_red_m ha_red_deg hdiv_ared (hm_red A_cl a_red H_rat ℓ hA_cl_m ha_red_m hℓ_ne
              hfac_red)
        have hm_u1 : (Polynomial.X - Polynomial.C u₁').Monic := Polynomial.monic_X_sub_C u₁'
        have hm_u2' : (Polynomial.X - Polynomial.C u₂').Monic := Polynomial.monic_X_sub_C u₂'
        rcases hrat_dist r u₁' y_r y₁ hu1r.symm hFr hFu₁ with ⟨hred_RU1, hRU1_r, hRU1_u1, _⟩
        have hu1'_sub : u₁' - r = h₁ := by dsimp only [u₁']; ring
        rw [hu1'_sub] at hred_RU1
        rcases hrat_dist u₁' u₂' y₁ (-y₂) hu1u2 hFu₁ (by rw [neg_sq]; exact hFu₂) with
          ⟨hred_diff, hdiff_u1, hdiff_u2, _⟩
        let H_diff : Polynomial ℚ :=
          Polynomial.C ((-y₂ - y₁) / (u₂' - u₁')) * (Polynomial.X - Polynomial.C u₁') +
            Polynomial.C y₁
        have hI_D1'_fac :
            j45MumfordIdeal (j45MumfordPair45 h_mum D₁').1 (j45MumfordPair45 h_mum D₁').2 =
              j45MumfordIdeal (Polynomial.X - Polynomial.C r) (Polynomial.C y_r) *
              j45MumfordIdeal (Polynomial.X - Polynomial.C u₁') (Polynomial.C y₁) := by
          rw [hpD1'_1, hpD1'_2]
          change j45MumfordIdeal ((Polynomial.X - Polynomial.C r) * (Polynomial.X -
              Polynomial.C u₁'))
              (Polynomial.C ((y₁ - y_r) / h₁) * (Polynomial.X - Polynomial.C r) +
                Polynomial.C y_r) = _
          rw [← hm_comp (Polynomial.X - Polynomial.C r) (Polynomial.X - Polynomial.C u₁')
            _ hm_r hm_u1 hred_RU1.2.2.2]
          have hd1 : Polynomial.X - Polynomial.C r ∣
              (Polynomial.C ((y₁ - y_r) / h₁) * (Polynomial.X - Polynomial.C r) +
                Polynomial.C y_r) -
                Polynomial.C y_r := by
            rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
            simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
              Polynomial.eval_X, Polynomial.eval_C, sub_self, mul_zero, zero_add]
          have hd2 : Polynomial.X - Polynomial.C u₁' ∣
              (Polynomial.C ((y₁ - y_r) / h₁) * (Polynomial.X - Polynomial.C r) +
                Polynomial.C y_r) -
                Polynomial.C y₁ := by
            rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
            simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
              Polynomial.eval_X, Polynomial.eval_C]
            have hdiv : ((y₁ - y_r) / h₁) * (u₁' - r) + y_r - y₁ = 0 := by
              rw [hu1'_sub]
              field_simp [hh₁]
              ring
            exact hdiv
          rw [hm_cong _ _ (Polynomial.C y_r) hd1, hm_cong _ _ (Polynomial.C y₁) hd2]
        have hpair_sub :
            j45MumfordPair45 h_mum (D₁' - B') =
              ((Polynomial.X - Polynomial.C u₁') * (Polynomial.X - Polynomial.C u₂'), H_diff) := by
          have hneg_B'_cls : j45ClassOfIdeal (-B')
              (j45MumfordIdeal (j45MumfordPair45 h_mum B').1 (-(j45MumfordPair45 h_mum B').2)) :=
            hcls_neg B' _ _ hB'_red.1 hB'_red.2.2.2 hB'_cls
          have hsub_cls := hcls_add D₁' (-B') _ _ hD1'_cls hneg_B'_cls
          rw [← sub_eq_add_neg, hI_D1'_fac, hI_nB'] at hsub_cls
          have hI_diff :
              j45MumfordIdeal ((Polynomial.X - Polynomial.C u₁') * (Polynomial.X -
                Polynomial.C u₂')) H_diff =
                j45MumfordIdeal (Polynomial.X - Polynomial.C u₁') (Polynomial.C y₁) *
                j45MumfordIdeal (Polynomial.X - Polynomial.C u₂') (-Polynomial.C y₂) := by
            rw [← hm_comp (Polynomial.X - Polynomial.C u₁') (Polynomial.X - Polynomial.C u₂')
              H_diff hm_u1 hm_u2' hred_diff.2.2.2]
            have hd1 : Polynomial.X - Polynomial.C u₁' ∣ H_diff - Polynomial.C y₁ := by
              rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
                Polynomial.eval_C, hdiff_u1, sub_self]
            have hd2 : Polynomial.X - Polynomial.C u₂' ∣ H_diff - (-Polynomial.C y₂) := by
              rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
                Polynomial.eval_neg, Polynomial.eval_C, hdiff_u2, sub_self]
            rw [hm_cong _ H_diff (Polynomial.C y₁) hd1, hm_cong _ H_diff (-Polynomial.C y₂) hd2]
          have hid_eq :
              (j45MumfordIdeal (Polynomial.X - Polynomial.C r) (Polynomial.C y_r) *
                j45MumfordIdeal (Polynomial.X - Polynomial.C u₁') (Polynomial.C y₁)) *
              (j45MumfordIdeal (Polynomial.X - Polynomial.C r) (-Polynomial.C y_r) *
                j45MumfordIdeal (Polynomial.X - Polynomial.C u₂') (-Polynomial.C y₂)) =
              j45MumfordIdeal ((Polynomial.X - Polynomial.C u₁') * (Polynomial.X -
                Polynomial.C u₂')) H_diff *
                Ideal.span {(⟨Polynomial.X - Polynomial.C r, 0⟩ : CoordRing45 ℚ)} := by
            rw [hI_diff, ← hcanc_r]
            let A₁ := j45MumfordIdeal (Polynomial.X - Polynomial.C r) (Polynomial.C y_r)
            let A₂ := j45MumfordIdeal (Polynomial.X - Polynomial.C r) (-Polynomial.C y_r)
            let B₁ := j45MumfordIdeal (Polynomial.X - Polynomial.C u₁') (Polynomial.C y₁)
            let B₂ := j45MumfordIdeal (Polynomial.X - Polynomial.C u₂') (-Polynomial.C y₂)
            calc (A₁ * B₁) * (A₂ * B₂)
                = A₁ * (B₁ * (A₂ * B₂)) := @Ideal.mul_assoc _ _ A₁ B₁ (A₂ * B₂)
              _ = A₁ * ((B₁ * A₂) * B₂) := by rw [← @Ideal.mul_assoc _ _ B₁ A₂ B₂]
              _ = A₁ * ((A₂ * B₁) * B₂) := by rw [@Ideal.mul_comm _ _ B₁ A₂]
              _ = A₁ * (A₂ * (B₁ * B₂)) := by rw [@Ideal.mul_assoc _ _ A₂ B₁ B₂]
              _ = (A₁ * A₂) * (B₁ * B₂) := (@Ideal.mul_assoc _ _ A₁ A₂ (B₁ * B₂)).symm
              _ = (B₁ * B₂) * (A₁ * A₂) := @Ideal.mul_comm _ _ (A₁ * A₂) (B₁ * B₂)
          rw [hid_eq] at hsub_cls
          exact hpair_of_cls (D₁' - B') _ H_diff hred_diff (hcls_strip _ _ _ (hx_sub_ne r) hsub_cls)
        have hX_rat : X =
            rkummerRat45 (j45MumfordPair45 h_mum D₁').1 (j45MumfordPair45 h_mum D₁').2 := by
          rw [hpD1'_1, hpD1'_2]; exact hX_eq
        have hY_rat : Y =
            rkummerRat45 (j45MumfordPair45 h_mum B').1 (j45MumfordPair45 h_mum B').2 := by
          rw [hpB'_1, hpB'_2]; exact hY_eq
        have hKx : rkummerQuarticR45 X = 0 := by rw [hX_rat]; exact hquartic_rat D₁'
        have hKy : rkummerQuarticR45 Y = 0 := by rw [hY_rat]; exact hquartic_rat B'
        have hrow4 := j45_shared_root_deg2_case2b_row4_poly r h₁ h₂ x₄ y₄ hKx hKy
        have hFr_val : Fr = (curvePoly45 ℚ).eval r := hFr_eq.symm
        have hFr_ne : Fr ≠ 0 := by
          intro h0
          have hy0 : y_r ^ 2 = 0 := by rw [hFr, ← hFr_val, h0]
          exact hyr (eq_zero_of_pow_eq_zero hy0)
        have h20Fr_ne : 20 * Fr ≠ 0 := mul_ne_zero (by norm_num) hFr_ne
        let z_E1 : Fin 4 → ℚ := j45Sr2ZE1 r h₁ h₂ y_r y₁ y₂
        let w_vec : Fin 4 → ℚ := j45Sr2WVec r h₁ h₂ y₁ y₂
        let zc : Fin 4 → ℚ := j45Sr2ZVecC r h₁ h₂ x₄ y₄
        let wp : Fin 4 → ℚ := j45Sr2WPoly r h₁ h₂ x₄ y₄
        let lam_E1 : ℚ := 100 * Fr * (h₁ - h₂) ^ 2
        have htop3' : ∀ i j : Fin 4, i.val ≤ 2 → j.val ≤ 2 →
            z_E1 i * w_vec j + z_E1 j * w_vec i = 2 * lam_E1 * rkummerBiquad45 i j X Y := by
          intro i j hi hj
          dsimp only [w_vec]
          rw [hw_eq]
          exact htop3 hKx hKy i j hi hj
        have hrow4_step : ∀ (z_k z4_val wa wb zc_k z4c_val br : ℚ),
            20 * Fr * z4_val = z4c_val → z_k = zc_k →
            20 * Fr * zc_k * wb + z4c_val * wa = 40 * Fr * lam_E1 * br →
            z_k * wb + z4_val * wa = 2 * lam_E1 * br := by
          intro z_k z4_val wa wb zc_k z4c_val br hz4_c hz_k_c heq
          apply mul_left_cancel₀ h20Fr_ne
          calc 20 * Fr * (z_k * wb + z4_val * wa)
              = 20 * Fr * z_k * wb + (20 * Fr * z4_val) * wa := by ring
            _ = 20 * Fr * zc_k * wb + z4c_val * wa := by rw [hz_k_c, hz4_c]
            _ = 40 * Fr * lam_E1 * br := heq
            _ = 20 * Fr * (2 * lam_E1 * br) := by ring
        have hrow4_33 : ∀ (z4_val wb z4c_val br : ℚ),
            20 * Fr * z4_val = z4c_val →
            2 * z4c_val * wb = 40 * Fr * lam_E1 * br →
            z4_val * wb + z4_val * wb = 2 * lam_E1 * br := by
          intro z4_val wb z4c_val br hz4_c heq
          apply mul_left_cancel₀ h20Fr_ne
          calc 20 * Fr * (z4_val * wb + z4_val * wb)
              = 2 * (20 * Fr * z4_val) * wb := by ring
            _ = 2 * z4c_val * wb := by rw [hz4_c]
            _ = 40 * Fr * lam_E1 * br := heq
            _ = 20 * Fr * (2 * lam_E1 * br) := by ring
        have hbiquad_all : ∀ i j : Fin 4,
            z_E1 i * w_vec j + z_E1 j * w_vec i = 2 * lam_E1 * rkummerBiquad45 i j X Y := by
          have hcol3 : ∀ i : Fin 4,
              z_E1 i * w_vec 3 + z_E1 3 * w_vec i = 2 * lam_E1 * rkummerBiquad45 i 3 X Y := by
            intro i
            dsimp only [w_vec]
            rw [hw_eq]
            fin_cases i
            · exact hrow4_step (z_E1 0) (z_E1 3) (wp 0) (wp 3) (zc 0) (zc 3)
                (rkummerBiquad45 0 3 X Y) hz4_eq hz1_eq hrow4.1
            · exact hrow4_step (z_E1 1) (z_E1 3) (wp 1) (wp 3) (zc 1) (zc 3)
                (rkummerBiquad45 1 3 X Y) hz4_eq hz2_eq hrow4.2.1
            · exact hrow4_step (z_E1 2) (z_E1 3) (wp 2) (wp 3) (zc 2) (zc 3)
                (rkummerBiquad45 2 3 X Y) hz4_eq hz3_eq hrow4.2.2.1
            · exact hrow4_33 (z_E1 3) (wp 3) (zc 3) (rkummerBiquad45 3 3 X Y) hz4_eq hrow4.2.2.2
          intro i j
          fin_cases i <;> fin_cases j
          · exact htop3' 0 0 (by decide) (by decide)
          · exact htop3' 0 1 (by decide) (by decide)
          · exact htop3' 0 2 (by decide) (by decide)
          · exact hcol3 0
          · exact htop3' 1 0 (by decide) (by decide)
          · exact htop3' 1 1 (by decide) (by decide)
          · exact htop3' 1 2 (by decide) (by decide)
          · exact hcol3 1
          · exact htop3' 2 0 (by decide) (by decide)
          · exact htop3' 2 1 (by decide) (by decide)
          · exact htop3' 2 2 (by decide) (by decide)
          · exact hcol3 2
          · rw [add_comm]
            exact (hcol3 0).trans (congrArg (2 * lam_E1 * ·) (hb_symm_ij 0 3 X Y))
          · rw [add_comm]
            exact (hcol3 1).trans (congrArg (2 * lam_E1 * ·) (hb_symm_ij 1 3 X Y))
          · rw [add_comm]
            exact (hcol3 2).trans (congrArg (2 * lam_E1 * ·) (hb_symm_ij 2 3 X Y))
          · exact hcol3 3
        have hw_scale_ne : 4 * Fr * (h₁ - h₂) ^ 2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) hFr_ne) (pow_ne_zero 2 (sub_ne_zero.mpr hdiff))
        rcases hk_scale D₁' with ⟨αx, hαx, hx⟩
        rcases hk_scale B' with ⟨αy, hαy, hy⟩
        rcases hk_scale (D₁' + B') with ⟨αz, hαz, hz⟩
        rcases hk_scale (D₁' - B') with ⟨αw, hαw, hw⟩
        have hx' : ∀ i : Fin 4, (rkummerMap45 h_mum D₁' i : ℚ) = αx * X i := by
          intro i; rw [hx i, hX_rat]
        have hy' : ∀ i : Fin 4, (rkummerMap45 h_mum B' i : ℚ) = αy * Y i := by
          intro i; rw [hy i, hY_rat]
        have hz' : ∀ i : Fin 4, (rkummerMap45 h_mum (D₁' + B') i : ℚ) = (αz / μ) * z_E1 i := by
          intro i
          have hzi : rkummerRat45 a_red ((-H_rat) %ₘ a_red) i = z_E1 i / μ := by
            have hze := hz_eq i
            dsimp only [E₁, E₂, u₁', u₂', D_cl, Fr, H_cl] at hze
            dsimp only [H_rat, z_E1, j45Sr2ZE1, Fr, H_cl, D_cl]
            symm
            rw [hze, mul_div_cancel_left₀ _ hμ_ne]
          rw [hz i, hpair_add, hzi]
          ring
        have hw' : ∀ i : Fin 4,
            (rkummerMap45 h_mum (D₁' - B') i : ℚ) = (αw / (4 * Fr * (h₁ - h₂) ^ 2)) * w_vec i := by
          intro i
          rw [hw i, hpair_sub]
          dsimp only [w_vec, j45Sr2WVec, Fr, u₁', u₂', H_diff]
          dsimp only [Fr] at hw_scale_ne
          symm
          rw [← mul_assoc, div_mul_cancel₀ _ hw_scale_ne]
        exact hb_transfer _ _ _ _ _ _ _ _ αx αy (αz / μ) (αw / (4 * Fr * (h₁ - h₂) ^ 2))
          lam_E1 hαx hαy hx' hy' hz' hw' hbiquad_all
    cases swapped <;> cases negated
    · exact hTarget_canon
    · exact htarget_neg_right D₁ D₂ hTarget_canon
    · exact htarget_symm D₁ D₂ hTarget_canon
    · exact htarget_symm D₁ D₂ (htarget_neg_right D₂ D₁ hTarget_canon)

end SingmastersConjecture
