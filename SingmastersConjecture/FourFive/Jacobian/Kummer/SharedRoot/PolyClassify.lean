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

section Helpers
open Polynomial
private lemma sr_no_root (hirred : Irreducible (polyF45 ℚ)) (x : ℚ) :
    (curvePoly45 ℚ).eval x ≠ 0 := by
  have hdegF5 : (polyF45 ℚ).natDegree = 5 := by simp only [polyF45]; compute_degree!
  intro hx
  rcases dvd_iff_isRoot.mpr (by simpa [curvePoly45] using hx : (polyF45 ℚ).eval x = 0) with ⟨q, hq⟩
  have hqdeg : q.natDegree = 4 := by
    have hd := congrArg natDegree hq
    rw [hdegF5, natDegree_mul (X_sub_C_ne_zero x) (right_ne_zero_of_mul
      (hq ▸ ne_zero_of_natDegree_gt (by omega : 0 < (polyF45 ℚ).natDegree))),
      natDegree_X_sub_C] at hd; omega
  rcases hirred.isUnit_or_isUnit hq with hu | hu <;>
    have := natDegree_eq_zero_of_isUnit hu <;> simp_all
private lemma sr_deg2 {a b : Polynomial ℚ} (h : IsReducedMumford45 a b) (hd : a.natDegree = 2) :
    b.degree < (2 : WithBot ℕ) := by
  have := h.2.2.1; rwa [degree_eq_natDegree h.1.ne_zero, hd] at this
private lemma sr_eval_sq (hno : ∀ x : ℚ, (curvePoly45 ℚ).eval x ≠ 0)
    {a b : Polynomial ℚ} (r : ℚ) (hxa : X - C r ∣ a) (hab : a ∣ curvePoly45 ℚ - b ^ 2) :
    b.eval r ^ 2 = (curvePoly45 ℚ).eval r ∧ b.eval r ≠ 0 := by
  have hr : (curvePoly45 ℚ).eval r - b.eval r ^ 2 = 0 := by
    simpa [eval_sub, eval_pow] using dvd_iff_isRoot.mp (hxa.trans hab)
  exact ⟨by linarith, fun h0 => hno r (by rw [h0] at hr; linarith)⟩
private lemma sr_deg_lt2 {p : Polynomial ℚ} (hp : p.degree < (2 : WithBot ℕ)) (r : ℚ) :
    p.natDegree ≤ 1 ∧ p = C (p.coeff 1) * (X - C r) + C (p.eval r) := by
  have hnd : p.natDegree ≤ 1 := natDegree_le_iff_coeff_eq_zero.mpr fun N hN =>
    (degree_lt_iff_coeff_zero p 2).mp hp N (by omega)
  have hlin := eq_X_add_C_of_natDegree_le_one hnd
  have hev : p.eval r = p.coeff 1 * r + p.coeff 0 := by conv_lhs => rw [hlin]; simp
  exact ⟨hnd, by rw [hev, map_add, map_mul]; (conv_lhs => rw [hlin]); ring⟩
private lemma sr_interp {p : Polynomial ℚ} (hp : p.degree < (2 : WithBot ℕ))
    {r₁ r₂ : ℚ} (hne : r₁ ≠ r₂) :
    p = C ((p.eval r₂ - p.eval r₁) / (r₂ - r₁)) * (X - C r₁) + C (p.eval r₁) := by
  have hp_eq := (sr_deg_lt2 hp r₁).2
  have hev2 : p.eval r₂ = p.coeff 1 * (r₂ - r₁) + p.eval r₁ := by conv_lhs => rw [hp_eq]; simp
  rwa [show p.coeff 1 = (p.eval r₂ - p.eval r₁) / (r₂ - r₁) by
    rw [hev2, add_sub_cancel_right, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne.symm)]] at hp_eq
private lemma sr_factor_deg2 {a : Polynomial ℚ} (hmon : a.Monic) (hdeg : a.natDegree = 2)
    {r : ℚ} (hdvd : X - C r ∣ a) : ∃ u : ℚ, a = (X - C r) * (X - C u) := by
  rcases hdvd with ⟨q, hq⟩
  have hqdeg : q.natDegree = 1 := by
    have hd := congrArg natDegree hq
    rw [hdeg, natDegree_mul (X_sub_C_ne_zero r) (right_ne_zero_of_mul (hq ▸ hmon.ne_zero)),
      natDegree_X_sub_C] at hd; omega
  have hq1 : q.coeff 1 = 1 := by
    rw [← hqdeg, coeff_natDegree]
    exact (Monic.of_mul_monic_left (monic_X_sub_C r) (hq ▸ hmon)).leadingCoeff
  refine ⟨-q.coeff 0, hq.trans (congrArg ((X - C r) * ·) ?_)⟩
  (conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hqdeg.le])
  rw [hq1, map_one, one_mul, map_neg, sub_neg_eq_add]
private lemma sr_deg1_root {g : Polynomial ℚ} (hg : g.natDegree = 1) : ∃ r : ℚ, X - C r ∣ g := by
  have hc1 : g.coeff 1 ≠ 0 := by
    simpa [← coeff_natDegree, hg] using
      leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < g.natDegree))
  refine ⟨-g.coeff 0 / g.coeff 1, dvd_iff_isRoot.mpr ?_⟩
  rw [IsRoot.def]; (conv_lhs => arg 2; rw [eq_X_add_C_of_natDegree_le_one hg.le])
  simp only [eval_add, eval_mul, eval_C, eval_X]; field_simp; ring

private lemma sr_case2_norm (hno : ∀ x : ℚ, (curvePoly45 ℚ).eval x ≠ 0)
    {a₁ b₁ a₂ b₂ : Polynomial ℚ} {r u₁ u₂ : ℚ} (hred1 : IsReducedMumford45 a₁ b₁)
    (hred2 : IsReducedMumford45 a₂ b₂) (hdeg1 : a₁.natDegree = 2) (hdeg2 : a₂.natDegree = 2)
    (ha1 : a₁ = (X - C r) * (X - C u₁)) (ha2 : a₂ = (X - C r) * (X - C u₂))
    (hr_ne : r ≠ u₂) (hu_ne : u₁ ≠ u₂) (hevr : b₂.eval r = b₁.eval r) :
    ∃ r' u₂' y_r y₂ : ℚ, r' ≠ u₂' ∧ y_r ≠ 0 ∧ y₂ ≠ 0 ∧
      y_r ^ 2 = (curvePoly45 ℚ).eval r' ∧ y₂ ^ 2 = (curvePoly45 ℚ).eval u₂' ∧
      a₂ = (X - C r') * (X - C u₂') ∧ b₂ = C ((y₂ - y_r) / (u₂' - r')) * (X - C r') + C y_r ∧
      ((a₁ = (X - C r') ^ 2 ∧
        b₁ = C ((curvePoly45 ℚ).derivative.eval r' / (2 * y_r)) * (X - C r') + C y_r) ∨
       (∃ u₁' y₁ : ℚ, u₁' ≠ r' ∧ u₁' ≠ u₂' ∧ y₁ ≠ 0 ∧ y₁ ^ 2 = (curvePoly45 ℚ).eval u₁' ∧
         a₁ = (X - C r') * (X - C u₁') ∧
         b₁ = C ((y₁ - y_r) / (u₁' - r')) * (X - C r') + C y_r)) := by
  have hb1_deg := sr_deg2 hred1 hdeg1; have hyr := sr_eval_sq hno r ⟨X - C u₁, ha1⟩ hred1.2.2.2
  have hy2 := sr_eval_sq hno u₂ ⟨X - C r, by rw [ha2]; ring⟩ hred2.2.2.2
  have hb2_eq := sr_interp (sr_deg2 hred2 hdeg2) hr_ne; rw [hevr] at hb2_eq
  refine ⟨r, u₂, b₁.eval r, b₂.eval u₂, hr_ne, hyr.2, hy2.2, hyr.1, hy2.1, ha2, hb2_eq, ?_⟩
  by_cases hu1r : u₁ = r
  · left
    have ha1_sq : a₁ = (X - C r) ^ 2 := by rw [ha1, hu1r, sq]
    have hb1_lin := (sr_deg_lt2 hb1_deg r).2; rcases (ha1_sq ▸ hred1.2.2.2) with ⟨Q, hQ⟩
    have hb1_d : b₁.derivative = C (b₁.coeff 1) := by conv_lhs => rw [hb1_lin]; simp
    have hderiv : (curvePoly45 ℚ).derivative.eval r - 2 * b₁.eval r * b₁.coeff 1 = 0 := by
      have hd := congrArg (fun p => p.derivative.eval r) hQ
      rw [derivative_sub, derivative_pow, derivative_mul, derivative_pow, derivative_X_sub_C,
        hb1_d] at hd; simpa using hd
    exact ⟨ha1_sq, (show b₁.coeff 1 = (curvePoly45 ℚ).derivative.eval r / (2 * b₁.eval r) by
      have := hyr.2; field_simp; linarith) ▸ hb1_lin⟩
  · right
    have hy1 := sr_eval_sq hno u₁ ⟨X - C r, by rw [ha1]; ring⟩ hred1.2.2.2
    exact ⟨u₁, b₁.eval u₁, hu1r, hu_ne, hy1.2, hy1.1, ha1, sr_interp hb1_deg (Ne.symm hu1r)⟩

end Helpers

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
               Polynomial.C y_r))) := by
  classical
  open Polynomial in
  have hno := sr_no_root hirred
  by_cases ha : a₁ = a₂
  · left; refine ⟨ha, ?_⟩
    have hsub_ne : b₁ - b₂ ≠ 0 := sub_ne_zero.mpr fun h => hne1 (Prod.ext ha h)
    have hadd_ne : b₁ + b₂ ≠ 0 := fun h => hne2 (Prod.ext ha (eq_neg_of_add_eq_zero_left h))
    have hb1_deg := sr_deg2 hred1 hdeg1; have hb2_deg := sr_deg2 hred2 hdeg2
    have hsub_deg : (b₁ - b₂).degree < (2 : WithBot ℕ) :=
      lt_of_le_of_lt (degree_sub_le _ _) (max_lt hb1_deg hb2_deg)
    have hdvd_prod : a₁ ∣ (b₁ - b₂) * (b₁ + b₂) :=
      (by ring : (b₁ - b₂) * (b₁ + b₂) = (curvePoly45 ℚ - b₂ ^ 2) - (curvePoly45 ℚ - b₁ ^ 2)) ▸
        dvd_sub (ha ▸ hred2.2.2.2) hred1.2.2.2
    have hncop_sub : ¬ IsCoprime a₁ (b₁ - b₂) := fun hc =>
      hadd_ne (eq_zero_of_dvd_of_degree_lt (hc.dvd_of_dvd_mul_left hdvd_prod) (by
        rw [degree_eq_natDegree hred1.1.ne_zero, hdeg1]
        exact lt_of_le_of_lt (degree_add_le _ _) (max_lt hb1_deg hb2_deg)))
    have hgl := EuclideanDomain.gcd_dvd_left a₁ (b₁ - b₂)
    have hgr := EuclideanDomain.gcd_dvd_right a₁ (b₁ - b₂)
    rcases sr_deg1_root (le_antisymm
      ((natDegree_le_of_dvd hgr hsub_ne).trans (sr_deg_lt2 hsub_deg 0).1)
      (natDegree_pos_of_not_isUnit_of_dvd_monic hred1.1
        (EuclideanDomain.gcd_isUnit_iff.not.mpr hncop_sub) hgl)) with ⟨r₁, hr1_g⟩
    have hr1_a : X - C r₁ ∣ a₁ := hr1_g.trans hgl
    have hr1_sub : X - C r₁ ∣ b₁ - b₂ := hr1_g.trans hgr
    rcases sr_factor_deg2 hred1.1 hdeg1 hr1_a with ⟨r₂, hr2_a⟩
    have hsub0 : b₁.eval r₁ - b₂.eval r₁ = 0 := by simpa [eval_sub] using dvd_iff_isRoot.mp hr1_sub
    have hr_ne : r₁ ≠ r₂ := by
      rintro rfl
      have ⟨q, hq⟩ := hr1_sub; have hqne : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hsub_ne)
      have hqdeg : q.natDegree = 0 := by
        have hd := congrArg natDegree hq
        rw [natDegree_mul (X_sub_C_ne_zero r₁) hqne, natDegree_X_sub_C] at hd
        have := (sr_deg_lt2 hsub_deg 0).1; omega
      have hqc := eq_C_of_natDegree_eq_zero hqdeg; obtain ⟨t, ht⟩ := hdvd_prod
      have ht' : (X - C r₁) * t = C (q.coeff 0) * (b₁ + b₂) :=
        mul_left_cancel₀ (X_sub_C_ne_zero r₁) (by rw [hr2_a, hq, hqc] at ht; linear_combination -ht)
      have hadd0 : b₁.eval r₁ + b₂.eval r₁ = 0 := by
        have := congrArg (eval r₁) ht'
        simp only [eval_mul, eval_sub, eval_add, eval_X, eval_C, sub_self, zero_mul] at this
        exact (mul_eq_zero.mp this.symm).resolve_left fun h0 => hqne (by rw [hqc, h0, map_zero])
      exact (sr_eval_sq hno r₁ hr1_a hred1.2.2.2).2 (by linarith)
    have hy1 := sr_eval_sq hno r₁ hr1_a hred1.2.2.2
    have hr2_dvd : X - C r₂ ∣ a₁ := ⟨X - C r₁, by rw [hr2_a]; ring⟩
    have hy2 := sr_eval_sq hno r₂ hr2_dvd hred1.2.2.2
    have hb2_r2 : b₂.eval r₂ = -b₁.eval r₂ := by
      have hev : (b₁.eval r₂ - b₂.eval r₂) * (b₁.eval r₂ + b₂.eval r₂) = 0 := by
        simpa [eval_mul, eval_sub, eval_add] using dvd_iff_isRoot.mp (hr2_dvd.trans hdvd_prod)
      rcases mul_eq_zero.mp hev with hsub_r2 | hadd_r2
      · exfalso; apply hsub_ne
        have h1 : (b₁ - b₂).eval r₁ = 0 := dvd_iff_isRoot.mp hr1_sub
        have h2 : (b₁ - b₂).eval r₂ = 0 := by simpa [eval_sub] using hsub_r2
        simpa [h1, h2] using sr_interp hsub_deg hr_ne
      · linarith
    have hb2_eq := sr_interp hb2_deg hr_ne
    rw [show b₂.eval r₁ = b₁.eval r₁ by linarith, hb2_r2] at hb2_eq
    exact ⟨r₁, r₂, b₁.eval r₁, b₁.eval r₂, hr_ne, hy1.2, hy2.2, hy1.1, hy2.1,
      hr2_a, sr_interp hb1_deg hr_ne, hb2_eq⟩
  · right; refine ⟨ha, ?_⟩
    let g := EuclideanDomain.gcd a₁ a₂
    have hgl : g ∣ a₁ := EuclideanDomain.gcd_dvd_left _ _
    have hgr : g ∣ a₂ := EuclideanDomain.gcd_dvd_right _ _
    have hg_pos : 0 < g.natDegree := natDegree_pos_of_not_isUnit_of_dvd_monic hred1.1
      (EuclideanDomain.gcd_isUnit_iff.not.mpr hnotcop) hgl
    have hg_le : g.natDegree ≤ 2 := hdeg1 ▸ natDegree_le_of_dvd hgl hred1.1.ne_zero
    have hg_ne2 : g.natDegree ≠ 2 := fun hg2 => by
      have hassoc : ∀ a : Polynomial ℚ, a.Monic → a.natDegree = 2 → g ∣ a → Associated g a := by
        intro a hmon hd ⟨q, hq⟩
        have hqne : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hmon.ne_zero)
        have hqdeg : q.natDegree = 0 := by
          have := congrArg natDegree hq
          rw [hd, natDegree_mul (left_ne_zero_of_mul (hq ▸ hmon.ne_zero)) hqne, hg2] at this; omega
        have hqu : IsUnit q := eq_C_of_natDegree_eq_zero hqdeg ▸ (IsUnit.mk0 (q.coeff 0) fun h0 =>
          hqne (by rw [eq_C_of_natDegree_eq_zero hqdeg, h0, map_zero])).map C
        exact ⟨hqu.unit, by simpa using hq.symm⟩
      exact ha (eq_of_monic_of_associated hred1.1 hred2.1
        ((hassoc a₁ hred1.1 hdeg1 hgl).symm.trans (hassoc a₂ hred2.1 hdeg2 hgr)))
    rcases sr_deg1_root (by omega : g.natDegree = 1) with ⟨r, hr_g⟩
    rcases sr_factor_deg2 hred1.1 hdeg1 (hr_g.trans hgl) with ⟨u₁, hu1⟩
    rcases sr_factor_deg2 hred2.1 hdeg2 (hr_g.trans hgr) with ⟨u₂, hu2⟩
    have hu_ne : u₁ ≠ u₂ := fun h => ha (by rw [hu1, hu2, h])
    have h1 := sr_eval_sq hno r ⟨X - C u₁, hu1⟩ hred1.2.2.2
    have h2 := sr_eval_sq hno r ⟨X - C u₂, hu2⟩ hred2.2.2.2
    have hneg : ∀ {a b : Polynomial ℚ}, IsReducedMumford45 a b → IsReducedMumford45 a (-b) :=
      fun h => ⟨h.1, h.2.1, by simpa using h.2.2.1, by simpa using h.2.2.2⟩
    by_cases h2r : u₂ = r
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h1.1.trans h2.1.symm) with heq | hne
      · exact ⟨true, false, sr_case2_norm hno hred2 hred1 hdeg2 hdeg1 hu2 hu1
          (fun h => hu_ne (h.symm.trans h2r.symm)) hu_ne.symm heq⟩
      · exact ⟨true, true, sr_case2_norm hno hred2 (hneg hred1) hdeg2 hdeg1 hu2 hu1
          (fun h => hu_ne (h.symm.trans h2r.symm)) hu_ne.symm (by simp [hne])⟩
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h2.1.trans h1.1.symm) with heq | hne
      · exact ⟨false, false, sr_case2_norm hno hred1 hred2 hdeg1 hdeg2 hu1 hu2
          (Ne.symm h2r) hu_ne heq⟩
      · exact ⟨false, true, sr_case2_norm hno hred1 (hneg hred2) hdeg1 hdeg2 hu1 hu2
          (Ne.symm h2r) hu_ne (by simp [hne])⟩

end SingmastersConjecture
