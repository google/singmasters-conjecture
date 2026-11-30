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
public import SingmastersConjecture.FourFive.Jacobian.Kummer.SharedRoot.Defs

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 1000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_shared_root_deg2_poly_classify (hirred : Irreducible (polyF45 ℚ))
    (a₁ b₁ a₂ b₂ : Polynomial ℚ)
    (hred1 : IsReducedMumford45 a₁ b₁) (hred2 : IsReducedMumford45 a₂ b₂)
    (hdeg1 : a₁.natDegree = 2) (hdeg2 : a₂.natDegree = 2)
    (hnotcop : ¬ IsCoprime a₁ a₂)
    (hne1 : (a₁, b₁) ≠ (a₂, b₂)) (hne2 : (a₁, b₁) ≠ (a₂, -b₂)) :
    (a₁ = a₂ ∧
      ∃ r₁ r₂ y₁ y₂ : ℚ,
        r₁ ≠ r₂ ∧ y₁ ≠ 0 ∧ y₂ ≠ 0 ∧
        y₁ ^ 2 = (curvePoly45 ℚ).eval r₁ ∧ y₂ ^ 2 = (curvePoly45 ℚ).eval r₂ ∧
        a₁ = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) ∧
        b₁ = Polynomial.C ((y₂ - y₁) / (r₂ - r₁)) * (Polynomial.X - Polynomial.C r₁) +
          Polynomial.C y₁ ∧
        b₂ = Polynomial.C ((-y₂ - y₁) / (r₂ - r₁)) * (Polynomial.X - Polynomial.C r₁) +
          Polynomial.C y₁) ∨
    (a₁ ≠ a₂ ∧
      ∃ swapped negated : Bool,
        let p₁ := if swapped then (a₂, b₂) else (a₁, b₁)
        let p₂ := if swapped then (a₁, b₁) else (a₂, b₂)
        let b₂' := if negated then -p₂.2 else p₂.2
        ∃ r u₂ y_r y₂ : ℚ,
          r ≠ u₂ ∧ y_r ≠ 0 ∧ y₂ ≠ 0 ∧
          y_r ^ 2 = (curvePoly45 ℚ).eval r ∧ y₂ ^ 2 = (curvePoly45 ℚ).eval u₂ ∧
          p₂.1 = (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C u₂) ∧
          b₂' = Polynomial.C ((y₂ - y_r) / (u₂ - r)) * (Polynomial.X - Polynomial.C r) +
            Polynomial.C y_r ∧
          ((p₁.1 = (Polynomial.X - Polynomial.C r) ^ 2 ∧
            p₁.2 = Polynomial.C ((curvePoly45 ℚ).derivative.eval r / (2 * y_r)) *
              (Polynomial.X - Polynomial.C r) + Polynomial.C y_r) ∨
           (∃ u₁ y₁ : ℚ,
             u₁ ≠ r ∧ u₁ ≠ u₂ ∧ y₁ ≠ 0 ∧ y₁ ^ 2 = (curvePoly45 ℚ).eval u₁ ∧
             p₁.1 = (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C u₁) ∧
             p₁.2 = Polynomial.C ((y₁ - y_r) / (u₁ - r)) * (Polynomial.X - Polynomial.C r) +
               Polynomial.C y_r))) :=
by
  classical
  have hdegF5 : (polyF45 ℚ).natDegree = 5 := by
    have hX5 : ((Polynomial.X ^ 5 : Polynomial ℚ)).natDegree = 5 := by simp
    have hlow : (-(5 : Polynomial ℚ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5).natDegree < 5 := by
      compute_degree!
    have heq : polyF45 ℚ =
        Polynomial.X ^ 5 + (-(5 : Polynomial ℚ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5) := by
      simp only [polyF45]; ring
    rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)]
    exact hX5
  have hno_root : ∀ x : ℚ, (curvePoly45 ℚ).eval x ≠ 0 := by
    intro x hx
    have hFx : (polyF45 ℚ).eval x = 0 := by
      have h5 : (curvePoly45 ℚ).eval x = 5 * (polyF45 ℚ).eval x := by
        simp only [curvePoly45, Polynomial.eval_mul, Polynomial.eval_ofNat]
      rw [h5] at hx
      exact (mul_eq_zero.mp hx).resolve_left (by norm_num)
    rcases Polynomial.dvd_iff_isRoot.mpr hFx with ⟨q, hq⟩
    have hFne : polyF45 ℚ ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hdegF5; omega
    have hqne : q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hq; exact hFne hq
    have hqdeg : q.natDegree = 4 := by
      have hd := congrArg Polynomial.natDegree hq
      rw [hdegF5, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero x) hqne,
        Polynomial.natDegree_X_sub_C] at hd
      omega
    rcases hirred.isUnit_or_isUnit hq with hu | hu
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.natDegree_X_sub_C] at this
      omega
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
  have heval_sq_ne_zero : ∀ (a b : Polynomial ℚ) (r : ℚ),
      Polynomial.X - Polynomial.C r ∣ a → a ∣ curvePoly45 ℚ - b ^ 2 →
      b.eval r ^ 2 = (curvePoly45 ℚ).eval r ∧ b.eval r ≠ 0 := by
    intro a b r hxa hab
    have hxd : Polynomial.X - Polynomial.C r ∣ curvePoly45 ℚ - b ^ 2 := dvd_trans hxa hab
    have hroot : (curvePoly45 ℚ - b ^ 2).eval r = 0 := Polynomial.dvd_iff_isRoot.mp hxd
    simp only [Polynomial.eval_sub, Polynomial.eval_pow] at hroot
    have hsq : b.eval r ^ 2 = (curvePoly45 ℚ).eval r := by linarith only [hroot]
    refine ⟨hsq, ?_⟩
    intro hb0
    rw [hb0, zero_pow (by norm_num)] at hsq
    exact hno_root r hsq.symm
  have hdeg_lt_two : ∀ (p : Polynomial ℚ), p.degree < (2 : WithBot ℕ) →
      ∀ r : ℚ, p.natDegree ≤ 1 ∧
        p = Polynomial.C (p.coeff 1) * (Polynomial.X - Polynomial.C r) + Polynomial.C (p.eval r) :=
          by
    intro p hp r
    have hnd : p.natDegree ≤ 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      exact (Polynomial.degree_lt_iff_coeff_zero p 2).mp hp N (by omega)
    refine ⟨hnd, ?_⟩
    have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one hnd
    have hev : p.eval r = p.coeff 1 * r + p.coeff 0 := by
      conv_lhs => rw [hlin]
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    calc p = Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) := hlin
      _ = Polynomial.C (p.coeff 1) * (Polynomial.X - Polynomial.C r) +
          Polynomial.C (p.coeff 1 * r + p.coeff 0) := by
        simp only [map_add, map_mul]
        ring
      _ = Polynomial.C (p.coeff 1) * (Polynomial.X - Polynomial.C r) + Polynomial.C (p.eval r) := by
        rw [hev]
  have hinterp_deg_lt_two : ∀ (p : Polynomial ℚ), p.degree < (2 : WithBot ℕ) →
      ∀ r₁ r₂ : ℚ, r₁ ≠ r₂ →
      p = Polynomial.C ((p.eval r₂ - p.eval r₁) / (r₂ - r₁)) * (Polynomial.X - Polynomial.C r₁) +
        Polynomial.C (p.eval r₁) := by
    intro p hp r₁ r₂ hne
    have hp_eq := (hdeg_lt_two p hp r₁).2
    have hev2 : p.eval r₂ = p.coeff 1 * (r₂ - r₁) + p.eval r₁ := by
      conv_lhs => rw [hp_eq]
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_C, Polynomial.eval_X]
    have hsub_ne : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    have hm : p.coeff 1 = (p.eval r₂ - p.eval r₁) / (r₂ - r₁) := by
      field_simp
      linarith only [hev2]
    rw [← hm]
    exact hp_eq
  have hfactor_monic_deg2 : ∀ (a : Polynomial ℚ), a.Monic → a.natDegree = 2 →
      ∀ r : ℚ, Polynomial.X - Polynomial.C r ∣ a →
      ∃ u : ℚ, a = (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C u) := by
    intro a hmon hdeg r hdvd
    rcases hdvd with ⟨q, hq⟩
    have hane : a ≠ 0 := hmon.ne_zero
    have hqne : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact hane hq
    have hqdeg : q.natDegree = 1 := by
      have hd := congrArg Polynomial.natDegree hq
      rw [hdeg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hqne,
        Polynomial.natDegree_X_sub_C] at hd
      omega
    have hqmon : q.Monic := by
      rw [hq] at hmon
      exact Polynomial.Monic.of_mul_monic_left (Polynomial.monic_X_sub_C r) hmon
    have hq1 : q.coeff 1 = 1 := by
      have hlc := hqmon.leadingCoeff
      rw [← Polynomial.coeff_natDegree, hqdeg] at hlc
      exact hlc
    have hqlin := Polynomial.eq_X_add_C_of_natDegree_le_one (by omega : q.natDegree ≤ 1)
    have hq_eq : q = Polynomial.X - Polynomial.C (-q.coeff 0) := by
      calc q = Polynomial.C (q.coeff 1) * Polynomial.X + Polynomial.C (q.coeff 0) := hqlin
        _ = Polynomial.X + Polynomial.C (q.coeff 0) := by rw [hq1, map_one, one_mul]
        _ = Polynomial.X - Polynomial.C (-q.coeff 0) := by rw [map_neg, sub_neg_eq_add]
    exact ⟨-q.coeff 0, by rw [hq]; exact congrArg ((Polynomial.X - Polynomial.C r) * ·) hq_eq⟩
  have hdeg1_root : ∀ (g : Polynomial ℚ), g.natDegree = 1 →
      ∃ r : ℚ, Polynomial.X - Polynomial.C r ∣ g := by
    intro g hg
    have hgne : g ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hg; omega
    have hc1 : g.coeff 1 ≠ 0 := by
      have hlc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hgne
      rwa [← Polynomial.coeff_natDegree, hg] at hlc
    let r : ℚ := -g.coeff 0 / g.coeff 1
    refine ⟨r, Polynomial.dvd_iff_isRoot.mpr ?_⟩
    rw [Polynomial.IsRoot.def]
    have hglin := Polynomial.eq_X_add_C_of_natDegree_le_one (by omega : g.natDegree ≤ 1)
    conv_lhs => rw [hglin]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, r]
    field_simp
    ring
  by_cases ha : a₁ = a₂
  · left
    refine ⟨ha, ?_⟩
    have hb_ne1 : b₁ ≠ b₂ := fun h => hne1 (Prod.ext ha h)
    have hb_ne2 : b₁ ≠ -b₂ := fun h => hne2 (Prod.ext ha h)
    have hsub_ne : b₁ - b₂ ≠ 0 := sub_ne_zero.mpr hb_ne1
    have hadd_ne : b₁ + b₂ ≠ 0 := fun h => hb_ne2 (eq_neg_of_add_eq_zero_left h)
    have ha1_ne : a₁ ≠ 0 := hred1.1.ne_zero
    have ha1_deg : a₁.degree = (2 : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree ha1_ne, hdeg1]
      rfl
    have hb1_deg : b₁.degree < (2 : WithBot ℕ) := by
      have := hred1.2.2.1; rwa [ha1_deg] at this
    have hb2_deg : b₂.degree < (2 : WithBot ℕ) := by
      have := hred2.2.2.1; rwa [← ha, ha1_deg] at this
    have hsub_deg : (b₁ - b₂).degree < a₁.degree := by
      rw [ha1_deg]
      exact lt_of_le_of_lt (Polynomial.degree_sub_le b₁ b₂) (max_lt hb1_deg hb2_deg)
    have hadd_deg : (b₁ + b₂).degree < a₁.degree := by
      rw [ha1_deg]
      exact lt_of_le_of_lt (Polynomial.degree_add_le b₁ b₂) (max_lt hb1_deg hb2_deg)
    have hndvd_sub : ¬ (a₁ ∣ b₁ - b₂) := fun hd =>
      hsub_ne (Polynomial.eq_zero_of_dvd_of_degree_lt hd hsub_deg)
    have hndvd_add : ¬ (a₁ ∣ b₁ + b₂) := fun hd =>
      hadd_ne (Polynomial.eq_zero_of_dvd_of_degree_lt hd hadd_deg)
    have hdvd_prod : a₁ ∣ (b₁ - b₂) * (b₁ + b₂) := by
      have h1 : a₁ ∣ curvePoly45 ℚ - b₁ ^ 2 := hred1.2.2.2
      have h2 : a₁ ∣ curvePoly45 ℚ - b₂ ^ 2 := by rw [ha]; exact hred2.2.2.2
      have heq : (b₁ - b₂) * (b₁ + b₂) = (curvePoly45 ℚ - b₂ ^ 2) - (curvePoly45 ℚ - b₁ ^ 2) := by
        ring
      rw [heq]
      exact dvd_sub h2 h1
    have hncop_sub : ¬ IsCoprime a₁ (b₁ - b₂) := fun hc =>
      hndvd_add (hc.dvd_of_dvd_mul_left hdvd_prod)
    let g₁ := EuclideanDomain.gcd a₁ (b₁ - b₂)
    have hg1_nu : ¬ IsUnit g₁ := by
      rw [EuclideanDomain.gcd_isUnit_iff]
      exact hncop_sub
    have hg1_pos : 0 < g₁.natDegree :=
      Polynomial.natDegree_pos_of_not_isUnit_of_dvd_monic hred1.1 hg1_nu
        (EuclideanDomain.gcd_dvd_left a₁ (b₁ - b₂))
    have hsub_nd : (b₁ - b₂).natDegree ≤ 1 :=
      (hdeg_lt_two (b₁ - b₂) (by rwa [← ha1_deg]) 0).1
    have hg1_le : g₁.natDegree ≤ (b₁ - b₂).natDegree :=
      Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right a₁ (b₁ - b₂)) hsub_ne
    have hg1_deg : g₁.natDegree = 1 := by omega
    rcases hdeg1_root g₁ hg1_deg with ⟨r₁, hr1_g⟩
    have hr1_a : Polynomial.X - Polynomial.C r₁ ∣ a₁ :=
      dvd_trans hr1_g (EuclideanDomain.gcd_dvd_left a₁ (b₁ - b₂))
    have hr1_sub : Polynomial.X - Polynomial.C r₁ ∣ b₁ - b₂ :=
      dvd_trans hr1_g (EuclideanDomain.gcd_dvd_right a₁ (b₁ - b₂))
    rcases hfactor_monic_deg2 a₁ hred1.1 hdeg1 r₁ hr1_a with ⟨r₂, hr2_a⟩
    have hr_ne : r₁ ≠ r₂ := by
      intro heq_r
      subst heq_r
      rcases hr1_sub with ⟨q, hq⟩
      have hqne : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact hsub_ne hq
      have hqdeg : q.natDegree = 0 := by
        have hd := congrArg Polynomial.natDegree hq
        rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r₁) hqne,
          Polynomial.natDegree_X_sub_C] at hd
        omega
      have hqc := Polynomial.eq_C_of_natDegree_eq_zero hqdeg
      set c₀ : ℚ := q.coeff 0
      have hqc_ne : c₀ ≠ 0 := by
        intro h0; rw [hqc, h0, map_zero] at hqne; exact hqne rfl
      rcases hdvd_prod with ⟨t, ht⟩
      have hq' : b₁ - b₂ = (Polynomial.X - Polynomial.C r₁) * Polynomial.C c₀ := by
        calc b₁ - b₂ = (Polynomial.X - Polynomial.C r₁) * q := hq
          _ = (Polynomial.X - Polynomial.C r₁) * Polynomial.C c₀ := by rw [hqc]
      rw [hr2_a, hq'] at ht
      have ht' : (Polynomial.X - Polynomial.C r₁) * t =
          Polynomial.C c₀ * (b₁ + b₂) := by
        apply mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero r₁)
        linear_combination -ht
      have hev_add := congrArg (Polynomial.eval r₁) ht'
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_self, zero_mul, Polynomial.eval_add] at hev_add
      have hadd0 : b₁.eval r₁ + b₂.eval r₁ = 0 := by
        rcases mul_eq_zero.mp hev_add.symm with hc0 | hb0
        · exact absurd hc0 hqc_ne
        · exact hb0
      have hsub0 : b₁.eval r₁ - b₂.eval r₁ = 0 := by
        have := congrArg (Polynomial.eval r₁) hq
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_C, sub_self, zero_mul] at this
        exact this
      have hb1_0 : b₁.eval r₁ = 0 := by linarith only [hadd0, hsub0]
      exact (heval_sq_ne_zero a₁ b₁ r₁ hr1_a hred1.2.2.2).2 hb1_0
    set y₁ := b₁.eval r₁
    set y₂ := b₁.eval r₂
    have hy1_spec := heval_sq_ne_zero a₁ b₁ r₁ hr1_a hred1.2.2.2
    have hr2_dvd : Polynomial.X - Polynomial.C r₂ ∣ a₁ :=
      ⟨Polynomial.X - Polynomial.C r₁, by rw [hr2_a]; ring⟩
    have hy2_spec := heval_sq_ne_zero a₁ b₁ r₂ hr2_dvd hred1.2.2.2
    have hb2_r1 : b₂.eval r₁ = y₁ := by
      have hr : (b₁ - b₂).eval r₁ = 0 := Polynomial.dvd_iff_isRoot.mp hr1_sub
      simp only [Polynomial.eval_sub] at hr
      linarith only [hr]
    have hb2_r2 : b₂.eval r₂ = -y₂ := by
      have hdvd_r2 : Polynomial.X - Polynomial.C r₂ ∣ (b₁ - b₂) * (b₁ + b₂) :=
        dvd_trans hr2_dvd hdvd_prod
      have hev_r2 := Polynomial.dvd_iff_isRoot.mp hdvd_r2
      simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_add] at hev_r2
      rcases mul_eq_zero.mp hev_r2 with hsub_r2 | hadd_r2
      · have hsub_r1 : (b₁ - b₂).eval r₁ = 0 := Polynomial.dvd_iff_isRoot.mp hr1_sub
        have hsub_lt2 : (b₁ - b₂).degree < (2 : WithBot ℕ) := by rwa [← ha1_deg]
        have hsub_interp := hinterp_deg_lt_two (b₁ - b₂) hsub_lt2 r₁ r₂ hr_ne
        have hsub_r2' : (b₁ - b₂).eval r₂ = 0 := by simpa [Polynomial.eval_sub] using hsub_r2
        rw [hsub_r1, hsub_r2'] at hsub_interp
        simp only [sub_zero, zero_div, map_zero, zero_mul, add_zero] at hsub_interp
        exact absurd hsub_interp hsub_ne
      · linarith only [hadd_r2]
    have hb1_eq := hinterp_deg_lt_two b₁ hb1_deg r₁ r₂ hr_ne
    have hb2_eq := hinterp_deg_lt_two b₂ hb2_deg r₁ r₂ hr_ne
    rw [hb2_r1, hb2_r2] at hb2_eq
    exact ⟨r₁, r₂, y₁, y₂, hr_ne, hy1_spec.2, hy2_spec.2, hy1_spec.1, hy2_spec.1,
      hr2_a, hb1_eq, hb2_eq⟩
  · right
    refine ⟨ha, ?_⟩
    let g := EuclideanDomain.gcd a₁ a₂
    have hg_nu : ¬ IsUnit g := by
      rw [EuclideanDomain.gcd_isUnit_iff]
      exact hnotcop
    have hg_pos : 0 < g.natDegree :=
      Polynomial.natDegree_pos_of_not_isUnit_of_dvd_monic hred1.1 hg_nu
        (EuclideanDomain.gcd_dvd_left a₁ a₂)
    have hg_le : g.natDegree ≤ 2 := by
      have hle : g.natDegree ≤ a₁.natDegree :=
        Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left a₁ a₂) hred1.1.ne_zero
      omega
    have hg_ne2 : g.natDegree ≠ 2 := by
      intro hg2
      rcases EuclideanDomain.gcd_dvd_left a₁ a₂ with ⟨q₁, hq1⟩
      rcases EuclideanDomain.gcd_dvd_right a₁ a₂ with ⟨q₂, hq2⟩
      have hgne : g ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hg2; omega
      have hq1ne : q₁ ≠ 0 := by intro h0; rw [h0, mul_zero] at hq1; exact hred1.1.ne_zero hq1
      have hq2ne : q₂ ≠ 0 := by intro h0; rw [h0, mul_zero] at hq2; exact hred2.1.ne_zero hq2
      have hq1deg : q₁.natDegree = 0 := by
        have hd := congrArg Polynomial.natDegree hq1
        rw [hdeg1, Polynomial.natDegree_mul hgne hq1ne, hg2] at hd
        omega
      have hq2deg : q₂.natDegree = 0 := by
        have hd := congrArg Polynomial.natDegree hq2
        rw [hdeg2, Polynomial.natDegree_mul hgne hq2ne, hg2] at hd
        omega
      have hq1c := Polynomial.eq_C_of_natDegree_eq_zero hq1deg
      have hq2c := Polynomial.eq_C_of_natDegree_eq_zero hq2deg
      have hqlc1 : q₁.leadingCoeff = q₁.coeff 0 := by rw [Polynomial.leadingCoeff, hq1deg]
      have hqlc2 : q₂.leadingCoeff = q₂.coeff 0 := by rw [Polynomial.leadingCoeff, hq2deg]
      have hlc1 : (1 : ℚ) = g.leadingCoeff * q₁.coeff 0 := by
        have h := congrArg Polynomial.leadingCoeff hq1
        rw [hred1.1.leadingCoeff, Polynomial.leadingCoeff_mul, hqlc1] at h
        exact h
      have hlc2 : (1 : ℚ) = g.leadingCoeff * q₂.coeff 0 := by
        have h := congrArg Polynomial.leadingCoeff hq2
        rw [hred2.1.leadingCoeff, Polynomial.leadingCoeff_mul, hqlc2] at h
        exact h
      have hglc_ne : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hgne
      have hc_eq : q₁.coeff 0 = q₂.coeff 0 :=
        mul_left_cancel₀ hglc_ne (hlc1.symm.trans hlc2)
      have hq_eq : q₁ = q₂ := by rw [hq1c, hq2c, hc_eq]
      exact ha (hq1.trans ((congrArg (g * ·) hq_eq).trans hq2.symm))
    have hg_deg : g.natDegree = 1 := by omega
    rcases hdeg1_root g hg_deg with ⟨r, hr_g⟩
    have hr_a1 : Polynomial.X - Polynomial.C r ∣ a₁ :=
      dvd_trans hr_g (EuclideanDomain.gcd_dvd_left a₁ a₂)
    have hr_a2 : Polynomial.X - Polynomial.C r ∣ a₂ :=
      dvd_trans hr_g (EuclideanDomain.gcd_dvd_right a₁ a₂)
    rcases hfactor_monic_deg2 a₁ hred1.1 hdeg1 r hr_a1 with ⟨u₁, hu1_a⟩
    rcases hfactor_monic_deg2 a₂ hred2.1 hdeg2 r hr_a2 with ⟨u₂, hu2_a⟩
    have hu_ne : u₁ ≠ u₂ := fun h => ha (by rw [hu1_a, hu2_a, h])
    let swapped : Bool := decide (u₂ = r)
    let p₁ := if swapped then (a₂, b₂) else (a₁, b₁)
    let p₂ := if swapped then (a₁, b₁) else (a₂, b₂)
    let u₁' : ℚ := if swapped then u₂ else u₁
    let u₂' : ℚ := if swapped then u₁ else u₂
    have hp1_red : IsReducedMumford45 p₁.1 p₁.2 := by
      dsimp only [p₁]; split_ifs <;> assumption
    have hp2_red : IsReducedMumford45 p₂.1 p₂.2 := by
      dsimp only [p₂]; split_ifs <;> assumption
    have hp1_deg : p₁.1.natDegree = 2 := by
      dsimp only [p₁]; split_ifs <;> assumption
    have hp2_deg : p₂.1.natDegree = 2 := by
      dsimp only [p₂]; split_ifs <;> assumption
    have hp1_fac : p₁.1 = (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C u₁') := by
      dsimp only [p₁, u₁']; split_ifs <;> assumption
    have hp2_fac : p₂.1 = (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C u₂') := by
      dsimp only [p₂, u₂']; split_ifs <;> assumption
    have hr_ne_u2' : r ≠ u₂' := by
      dsimp only [u₂', swapped]
      by_cases h2r : u₂ = r
      · simp only [h2r, decide_true, ↓reduceIte]
        exact fun h => hu_ne (h.symm.trans h2r.symm)
      · simp only [h2r, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact Ne.symm h2r
    have hu1'_ne_u2' : u₁' ≠ u₂' := by
      dsimp only [u₁', u₂', swapped]
      split_ifs
      · exact hu_ne.symm
      · exact hu_ne
    have hr_p1 : Polynomial.X - Polynomial.C r ∣ p₁.1 := ⟨Polynomial.X - Polynomial.C u₁', hp1_fac⟩
    have hr_p2 : Polynomial.X - Polynomial.C r ∣ p₂.1 := ⟨Polynomial.X - Polynomial.C u₂', hp2_fac⟩
    have hu2'_p2 : Polynomial.X - Polynomial.C u₂' ∣ p₂.1 :=
      ⟨Polynomial.X - Polynomial.C r, by rw [hp2_fac]; ring⟩
    let y_r := p₁.2.eval r
    have hyr_spec := heval_sq_ne_zero p₁.1 p₁.2 r hr_p1 hp1_red.2.2.2
    have hp2r_spec := heval_sq_ne_zero p₂.1 p₂.2 r hr_p2 hp2_red.2.2.2
    have hp2r_pm : p₂.2.eval r = y_r ∨ p₂.2.eval r = -y_r :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (hp2r_spec.1.trans hyr_spec.1.symm)
    let negated : Bool := decide (p₂.2.eval r ≠ y_r)
    let b₂' := if negated then -p₂.2 else p₂.2
    have hb2'_eval_r : b₂'.eval r = y_r := by
      dsimp only [b₂', negated]
      by_cases h : p₂.2.eval r = y_r
      · simp [h]
      · simp only [h, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, Polynomial.eval_neg]
        rcases hp2r_pm with h1 | h1
        · exact absurd h1 h
        · rw [h1, neg_neg]
    have hp1_b_deg : p₁.2.degree < (2 : WithBot ℕ) := by
      have h2 : p₁.1.degree = (2 : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hp1_red.1.ne_zero, hp1_deg]; rfl
      have := hp1_red.2.2.1; rwa [h2] at this
    have hp2_b_deg : p₂.2.degree < (2 : WithBot ℕ) := by
      have h2 : p₂.1.degree = (2 : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hp2_red.1.ne_zero, hp2_deg]; rfl
      have := hp2_red.2.2.1; rwa [h2] at this
    have hb2'_deg : b₂'.degree < (2 : WithBot ℕ) := by
      dsimp only [b₂']
      split_ifs
      · rwa [Polynomial.degree_neg]
      · exact hp2_b_deg
    have hb2'_dvd : p₂.1 ∣ curvePoly45 ℚ - b₂' ^ 2 := by
      dsimp only [b₂']
      split_ifs
      · rw [neg_sq]; exact hp2_red.2.2.2
      · exact hp2_red.2.2.2
    let y₂ := b₂'.eval u₂'
    have hy2_spec := heval_sq_ne_zero p₂.1 b₂' u₂' hu2'_p2 hb2'_dvd
    have hb2'_eq := hinterp_deg_lt_two b₂' hb2'_deg r u₂' hr_ne_u2'
    rw [hb2'_eval_r] at hb2'_eq
    refine ⟨swapped, negated, r, u₂', y_r, y₂, hr_ne_u2', hyr_spec.2, hy2_spec.2,
      hyr_spec.1, hy2_spec.1, hp2_fac, hb2'_eq, ?_⟩
    by_cases hu1r : u₁' = r
    · left
      have hp1_sq : p₁.1 = (Polynomial.X - Polynomial.C r) ^ 2 := by
        rw [hp1_fac, hu1r, sq]
      refine ⟨hp1_sq, ?_⟩
      have hp1_lin := (hdeg_lt_two p₁.2 hp1_b_deg r).2
      set m : ℚ := p₁.2.coeff 1
      have hp1_dvd : (Polynomial.X - Polynomial.C r) ^ 2 ∣ curvePoly45 ℚ - p₁.2 ^ 2 := by
        rw [← hp1_sq]; exact hp1_red.2.2.2
      rcases hp1_dvd with ⟨Q, hQ⟩
      have hderiv := congrArg Polynomial.derivative hQ
      have hp1_deriv : p₁.2.derivative = Polynomial.C m := by
        conv_lhs => rw [hp1_lin]
        simp [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
          Polynomial.derivative_sub, Polynomial.derivative_X]
      have hLHS : (curvePoly45 ℚ - p₁.2 ^ 2).derivative =
          (curvePoly45 ℚ).derivative - 2 * p₁.2 * Polynomial.C m := by
        rw [Polynomial.derivative_sub, Polynomial.derivative_pow, hp1_deriv]
        simp only [Nat.cast_ofNat, map_ofNat]
        ring
      have hRHS : ((Polynomial.X - Polynomial.C r) ^ 2 * Q).derivative =
          2 * (Polynomial.X - Polynomial.C r) * Q + (Polynomial.X -
            Polynomial.C r) ^ 2 * Q.derivative := by
        rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X_sub_C]
        simp only [Nat.cast_ofNat, map_ofNat]
        ring
      rw [hLHS, hRHS] at hderiv
      have hev := congrArg (Polynomial.eval r) hderiv
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        sub_self, zero_mul, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero] at hev
      have hm_eq : m = (curvePoly45 ℚ).derivative.eval r / (2 * y_r) := by
        have h2yr : 2 * y_r ≠ 0 := mul_ne_zero (by norm_num) hyr_spec.2
        have hyr_ne : y_r ≠ 0 := hyr_spec.2
        change (curvePoly45 ℚ).derivative.eval r - 2 * y_r * m = 0 at hev
        field_simp [hyr_ne]
        linarith only [hev]
      rw [← hm_eq]
      exact hp1_lin
    · right
      have hu1'_p1 : Polynomial.X - Polynomial.C u₁' ∣ p₁.1 :=
        ⟨Polynomial.X - Polynomial.C r, by rw [hp1_fac]; ring⟩
      let y₁ := p₁.2.eval u₁'
      have hy1_spec := heval_sq_ne_zero p₁.1 p₁.2 u₁' hu1'_p1 hp1_red.2.2.2
      have hp1_eq := hinterp_deg_lt_two p₁.2 hp1_b_deg r u₁' (Ne.symm hu1r)
      exact ⟨u₁', y₁, hu1r, hu1'_ne_u2', hy1_spec.2, hy1_spec.1, hp1_fac, hp1_eq⟩

end SingmastersConjecture
