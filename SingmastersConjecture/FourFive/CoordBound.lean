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
public import SingmastersConjecture.FourFive.CoordBound.Defs
public import SingmastersConjecture.FourFive.CoordBound.CantorHelpers
public import SingmastersConjecture.FourFive.CoordBound.Mod2Parity
public import SingmastersConjecture.FourFive.CoordBound.CantorEmbedding
public import SingmastersConjecture.FourFive.CoordBound.Kummer
public import SingmastersConjecture.FourFive.CoordBound.HeightBoundsNullstellensatz
public import SingmastersConjecture.FourFive.CoordBound.TateHeight
public import SingmastersConjecture.FourFive.CoordBound.HeightMatrixLower

/-!
# Integral point coordinate bound and mod-2 parity (Pillar 5)

Proves `integral_point_coord_bound_and_parity` (ported from the LEMMA proof graph).
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported proof from LEMMA graph requires >200k heartbeats
/-- Integral point coordinate bound and mod-2 parity (Pillar 5). -/
theorem integral_point_coord_bound_and_parity (u Z : ℤ) (hu : 3 ≤ u)
    (hcurve : 5 * Z ^ 2 = u ^ 5 - 5 * u ^ 3 + 4 * u + 5)
    (hlog : Real.log (u : ℝ) ≤ (10 : ℝ) ^ 120)
    (r : ℤ) (hr : r ∈ ({-2, -1, 0, 1, 2} : Finset ℤ))
    (β : K45) (hβ : β ∈ ZTheta45)
    (heq : (u : K45) - theta45 = ((r : K45) - theta45) * β ^ 2)
    (hy : (5 * (Z : ℚ)) ^ 2 = (curvePoly45 ℚ).eval (u : ℚ))
    (hsmooth : 2 * (5 * (Z : ℚ)) ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval (u : ℚ) ≠ 0)
    (m : Fin 4 → ℤ)
    (hlin : j45Point (u : ℚ) (5 * (Z : ℚ)) hy hsmooth = j45LinComb m) :
    (fun i => (m i : ZMod 2)) ∈ allowedCosets45 ∧
    (m 0) ^ 2 + (m 1) ^ 2 + (m 2) ^ 2 + (m 3) ^ 2 ≤ (10 : ℤ) ^ 122 :=
  by
  have _ := hcurve
  refine ⟨integral_point_mod2_parity u Z r hr β hβ heq hy hsmooth m hlin, ?_⟩
  rcases cantor_mumford_group_embedding with
    ⟨Φ, hΦ_inj, hΦ_zero_raw, hΦ_pt, h0_mem, hneg_mem, hadd_mem, hΦ_neg_raw, hΦ_add_raw⟩
  let : Zero MumfordRed45 := ⟨⟨cantorZero45, h0_mem⟩⟩
  let : Add MumfordRed45 := ⟨fun D₁ D₂ => ⟨cantorAdd45 D₁.1 D₂.1, hadd_mem D₁.1 D₂.1 D₁.2 D₂.2⟩⟩
  let : Neg MumfordRed45 := ⟨fun D => ⟨cantorNeg45 D.1, hneg_mem D.1 D.2⟩⟩
  let : Sub MumfordRed45 := ⟨fun D₁ D₂ => D₁ + (-D₂)⟩
  let : SMul ℕ MumfordRed45 := ⟨nsmulRec⟩
  let : SMul ℤ MumfordRed45 := ⟨zsmulRec⟩
  have hΦ_zero : Φ 0 = 0 := hΦ_zero_raw h0_mem
  have hΦ_add : ∀ x y : MumfordRed45, Φ (x + y) = Φ x + Φ y :=
    fun x y => hΦ_add_raw x.1 y.1 x.2 y.2 _
  have hΦ_neg : ∀ x : MumfordRed45, Φ (-x) = -Φ x := fun x => hΦ_neg_raw x.1 x.2 _
  have hΦ_sub : ∀ x y : MumfordRed45, Φ (x - y) = Φ x - Φ y := fun x y => by
    change Φ (x + -y) = Φ x - Φ y; rw [hΦ_add, hΦ_neg, sub_eq_add_neg]
  have hΦ_nsmul : ∀ (x : MumfordRed45) (n : ℕ), Φ (n • x) = n • Φ x := fun x n => by
    induction n with
    | zero => change Φ 0 = 0 • Φ x; rw [hΦ_zero, zero_nsmul]
    | succ n ih => change Φ (n • x + x) = (n + 1) • Φ x; rw [hΦ_add, ih, succ_nsmul]
  have hΦ_zsmul : ∀ (x : MumfordRed45) (n : ℤ), Φ (n • x) = n • Φ x := fun x n => by
    cases n with
    | ofNat k => change Φ (k • x) = (k : ℤ) • Φ x; rw [hΦ_nsmul, natCast_zsmul]
    | negSucc k =>
      change Φ (-((k + 1) • x)) = Int.negSucc k • Φ x
      rw [hΦ_neg, hΦ_nsmul, negSucc_zsmul]
  let : AddCommGroup MumfordRed45 :=
    Function.Injective.addCommGroup Φ hΦ_inj hΦ_zero hΦ_add hΦ_neg hΦ_sub hΦ_nsmul hΦ_zsmul
  have hpt_red : ∀ (a b : ℚ), b ^ 2 = (curvePoly45 ℚ).eval a →
      IsMumfordRed45 (Polynomial.X - Polynomial.C a) (Polynomial.C b) := fun a b hb =>
    ⟨Polynomial.monic_X_sub_C a, by rw [Polynomial.natDegree_X_sub_C]; omega,
      by rw [Polynomial.degree_X_sub_C]; exact lt_of_le_of_lt Polynomial.degree_C_le (by decide),
      by rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_C, hb, sub_self]⟩
  have hEvalF : ∀ x : ℚ, (curvePoly45 ℚ).eval x = 5 * (x ^ 5 - 5 * x ^ 3 + 4 * x + 5) :=
    fun x => by simp [curvePoly45, polyF45]
  have hy_m2 : (5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval (-2) := by rw [hEvalF]; norm_num
  have hy_m1 : (5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval (-1) := by rw [hEvalF]; norm_num
  have hy_0 : (5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval 0 := by rw [hEvalF]; norm_num
  have hy_1 : (5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval 1 := by rw [hEvalF]; norm_num
  let Pm : Fin 4 → MumfordRed45 :=
    ![⟨(Polynomial.X - Polynomial.C (-2), Polynomial.C 5), hpt_red (-2) 5 hy_m2⟩,
      ⟨(Polynomial.X - Polynomial.C (-1), Polynomial.C 5), hpt_red (-1) 5 hy_m1⟩,
      ⟨(Polynomial.X - Polynomial.C 0, Polynomial.C 5), hpt_red 0 5 hy_0⟩,
      ⟨(Polynomial.X - Polynomial.C 1, Polynomial.C 5), hpt_red 1 5 hy_1⟩]
  let Qm : MumfordRed45 :=
    ⟨(Polynomial.X - Polynomial.C (u : ℚ), Polynomial.C (5 * (Z : ℚ))),
      hpt_red (u : ℚ) (5 * (Z : ℚ)) hy⟩
  have hQ_eq : Qm = m 0 • Pm 0 + m 1 • Pm 1 + m 2 • Pm 2 + m 3 • Pm 3 := by
    apply hΦ_inj
    rw [hΦ_add, hΦ_add, hΦ_add, hΦ_zsmul, hΦ_zsmul, hΦ_zsmul, hΦ_zsmul]
    change Φ ⟨(Polynomial.X - Polynomial.C (u : ℚ), Polynomial.C (5 * (Z : ℚ))),
        hpt_red (u : ℚ) (5 * (Z : ℚ)) hy⟩ =
      m 0 • Φ ⟨(Polynomial.X - Polynomial.C (-2), Polynomial.C 5), hpt_red (-2) 5 hy_m2⟩ +
      m 1 • Φ ⟨(Polynomial.X - Polynomial.C (-1), Polynomial.C 5), hpt_red (-1) 5 hy_m1⟩ +
      m 2 • Φ ⟨(Polynomial.X - Polynomial.C 0, Polynomial.C 5), hpt_red 0 5 hy_0⟩ +
      m 3 • Φ ⟨(Polynomial.X - Polynomial.C 1, Polynomial.C 5), hpt_red 1 5 hy_1⟩
    rw [hΦ_pt (-2) 5 _ _ _, hΦ_pt (-1) 5 _ _ _, hΦ_pt 0 5 _ _ _, hΦ_pt 1 5 _ _ _,
      hΦ_pt _ _ hy hsmooth _]
    exact hlin
  rcases kummer_height_bounds_and_nullstellensatz with
    ⟨hscale, hbi_ht, hdup_up_ht, hdup_lo_ht⟩
  let hM : MumfordRed45 → ℝ := fun D => naiveKummerHeight45 (kummerVec45 D.1)
  have hM0 : hM 0 = 0 := by
    change naiveKummerHeight45 (kummerVec45 cantorZero45) = 0
    rw [show kummerVec45 cantorZero45 = ![0, 0, 0, 1] by simp [kummerVec45, cantorZero45]]
    have hcl0 : kummerClearDen45 (![(0 : ℚ), 0, 0, 1]) = ![0, 0, 0, 1] := by
      ext i; fin_cases i <;> simp [kummerClearDen45]
    dsimp only [naiveKummerHeight45]
    rw [hcl0]; simp [vec4MaxNatAbs45, vec4Gcd45]
  have hM_neg : ∀ D : MumfordRed45, hM (-D) = hM D := fun D => by
    change naiveKummerHeight45 (kummerVec45 (cantorNeg45 D.1)) =
      naiveKummerHeight45 (kummerVec45 D.1)
    rw [kummerVec45_neg]
  have hM_dup_up : ∀ D : MumfordRed45, hM (D + D) ≤ 4 * hM D + 23 * Real.log 2 := fun D =>
    hdup_up_ht (kummerVec45 D.1) (kummerVec45 (D + D).1)
      (kummer_quartic_and_biquadratic_law D.1 D.1 D.2 D.2).1
      (kummer_quartic_and_biquadratic_law (D + D).1 (D + D).1 (D + D).2 (D + D).2).1
      (kummer_quartic_and_biquadratic_law D.1 D.1 D.2 D.2).2.2.2
  have hM_dup_lo : ∀ D : MumfordRed45, 4 * hM D - hM (D + D) ≤ 68 * Real.log 2 := fun D =>
    hdup_lo_ht (kummerVec45 D.1) (kummerVec45 (D + D).1)
      (kummer_quartic_and_biquadratic_law D.1 D.1 D.2 D.2).1
      (kummer_quartic_and_biquadratic_law (D + D).1 (D + D).1 (D + D).2 (D + D).2).1
      (kummer_quartic_and_biquadratic_law D.1 D.1 D.2 D.2).2.1
      (kummer_quartic_and_biquadratic_law D.1 D.1 D.2 D.2).2.2.2
  have hM_bi : ∀ D E : MumfordRed45,
      hM (D + E) + hM (D - E) ≤ 2 * hM D + 2 * hM E + 24 * Real.log 2 := fun D E =>
    hbi_ht (kummerVec45 D.1) (kummerVec45 E.1) (kummerVec45 (D + E).1) (kummerVec45 (D - E).1)
      (kummer_quartic_and_biquadratic_law D.1 E.1 D.2 E.2).1
      (kummer_quartic_and_biquadratic_law E.1 E.1 E.2 E.2).1
      (kummer_quartic_and_biquadratic_law (D + E).1 (D + E).1 (D + E).2 (D + E).2).1
      (kummer_quartic_and_biquadratic_law (D - E).1 (D - E).1 (D - E).2 (D - E).2).1
      (kummer_quartic_and_biquadratic_law D.1 E.1 D.2 E.2).2.2.1
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_nn : (0 : ℝ) ≤ Real.log 2 := le_of_lt hlog2_pos
  rcases tate_canonical_height_quadratic_form hM (23 * Real.log 2) (68 * Real.log 2)
      (24 * Real.log 2) (by positivity) (by positivity) (by positivity)
      hM0 hM_neg hM_dup_up hM_dup_lo hM_bi with
    ⟨hhat, hh_diff, hh_pow2, hh_neg, hh_zero, hh_quad⟩
  let M : Fin 4 → Fin 4 → ℝ := fun i j => (hhat (Pm i + Pm j) - hhat (Pm i - Pm j)) / 4
  have hM_symm : ∀ i j : Fin 4, M i j = M j i := fun i j => by
    simp only [M]
    rw [add_comm (Pm i) (Pm j), show Pm i - Pm j = -(Pm j - Pm i) by abel, hh_neg]
  have hM_diag : ∀ i : Fin 4, M i i = hhat (Pm i) := fun i => by
    simp only [M, sub_self, hh_zero, sub_zero]
    rw [show Pm i + Pm i = (2 ^ 1 : ℕ) • Pm i by simp [two_nsmul], hh_pow2 (Pm i) 1]; norm_num
  have hcantor_deg1 : ∀ (u₁ y₁ u₂ y₂ : ℚ), u₁ ≠ u₂ →
      y₁ ^ 2 = (curvePoly45 ℚ).eval u₁ → y₂ ^ 2 = (curvePoly45 ℚ).eval u₂ →
      cantorAdd45 (Polynomial.X - Polynomial.C u₁, Polynomial.C y₁)
                  (Polynomial.X - Polynomial.C u₂, Polynomial.C y₂) =
        ((Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C u₂),
         Polynomial.C ((y₁ - y₂) / (u₁ - u₂)) * Polynomial.X +
           Polynomial.C ((u₁ * y₂ - u₂ * y₁) / (u₁ - u₂))) := by
    intro u₁ y₁ u₂ y₂ hne hy₁ hy₂
    have h₁ := hpt_red u₁ y₁ hy₁; have h₂ := hpt_red u₂ y₂ hy₂
    have hd : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
    have hcop : IsCoprime (Polynomial.X - Polynomial.C u₁) (Polynomial.X - Polynomial.C u₂) :=
      ⟨-Polynomial.C (u₁ - u₂)⁻¹, Polynomial.C (u₁ - u₂)⁻¹, by
        calc _ = Polynomial.C (u₁ - u₂)⁻¹ * Polynomial.C (u₁ - u₂) := by rw [map_sub]; ring
          _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hd, map_one]⟩
    have hS := cantor_spec45 (D₁ := (Polynomial.X - Polynomial.C u₁, Polynomial.C y₁))
      (D₂ := (Polynomial.X - Polynomial.C u₂, Polynomial.C y₂)) h₁ h₂
    have hdeg2 : ((Polynomial.X - Polynomial.C u₁) *
        (Polynomial.X - Polynomial.C u₂)).natDegree ≤ 2 := by
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero u₁) (Polynomial.X_sub_C_ne_zero u₂),
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
    let H : Polynomial ℚ := Polynomial.C ((y₁ - y₂) / (u₁ - u₂)) * Polynomial.X +
      Polynomial.C ((u₁ * y₂ - u₂ * y₁) / (u₁ - u₂))
    have hA_deg : ((Polynomial.X - Polynomial.C u₁) *
        (Polynomial.X - Polynomial.C u₂)).degree = ((2 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree (h₁.1.mul h₂.1).ne_zero,
        Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero u₁) (Polynomial.X_sub_C_ne_zero u₂),
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
    have hHdeg : H.degree < ((Polynomial.X - Polynomial.C u₁) *
        (Polynomial.X - Polynomial.C u₂)).degree := by
      rw [hA_deg, Polynomial.degree_lt_iff_coeff_zero]; intro k hk
      simp [H, Polynomial.coeff_X, Polynomial.coeff_C, show 1 ≠ k by omega, show k ≠ 0 by omega]
    have hu1 : H.eval u₁ = y₁ := by simp [H]; field_simp [hd]; ring
    have hu2 : H.eval u₂ = y₂ := by simp [H]; field_simp [hd]; ring
    exact cantorAdd45_of_unit_d (D₁ := (Polynomial.X - Polynomial.C u₁, Polynomial.C y₁))
      (D₂ := (Polynomial.X - Polynomial.C u₂, Polynomial.C y₂))
      h₁ h₂ (hcop.isUnit_of_dvd' hS.2.1 hS.2.2.1) hdeg2 H hHdeg
      (by rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_C, hu1, sub_self])
      (by rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_C, hu2, sub_self])
      (hcop.mul_dvd
        (by rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_pow, hu1, hy₁, sub_self])
        (by rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_pow, hu2, hy₂, sub_self]))
  have hdup_homog : ∀ (c : ℚ) (v : Fin 4 → ℚ),
      kummerDup45 (fun r => c * v r) = fun r => c ^ 4 * kummerDup45 v r := fun c v => by
    ext i; fin_cases i <;>
      simp only [kummerDup45, kummerBiquad45, kummerM14_45, kummerM24_45,
        kummerM34_45, kummerM44_45] <;> ring
  have hiter_scale : ∀ (D : MumfordRed45) (v : Fin 4 → ℚ) (n : ℕ),
      (∃ c : ℚ, c ≠ 0 ∧ kummerVec45 D.1 = fun r => c * v r) →
      ∃ cn : ℚ, cn ≠ 0 ∧
        kummerVec45 ((2 ^ n : ℕ) • D).1 = fun r => cn * (kummerDup45^[n] v) r := by
    intro D v n
    induction n with
    | zero => rintro ⟨c, hc, hDv⟩; exact ⟨c, hc, by simpa using hDv⟩
    | succ n ih =>
      intro h0; rcases ih h0 with ⟨cn, hcn, hDn⟩
      set E : MumfordRed45 := (2 ^ n : ℕ) • D
      have hE2 : ((2 ^ (n + 1) : ℕ) • D) = E + E := by
        simp only [E]; rw [pow_succ, mul_nsmul, two_nsmul]
      rcases (kummer_quartic_and_biquadratic_law E.1 E.1 E.2 E.2).2.2.2 with ⟨lam2, hlam2, hdupE⟩
      refine ⟨cn ^ 4 / lam2, div_ne_zero (pow_ne_zero 4 hcn) hlam2, ?_⟩
      rw [hE2]; ext r
      have hr1 := congrFun hdupE r; have hr2 := congrFun (hdup_homog cn (kummerDup45^[n] v)) r
      rw [hDn, hr2] at hr1
      change cn ^ 4 * kummerDup45 (kummerDup45^[n] v) r = lam2 * kummerVec45 (E + E).1 r at hr1
      rw [Function.iterate_succ_apply']; field_simp [hlam2]; linarith only [hr1]
  have hM_from_init : ∀ (D : MumfordRed45) (k₀ : Fin 4 → ℤ),
      (∃ c : ℚ, c ≠ 0 ∧ kummerVec45 D.1 = fun r => c * (k₀ r : ℚ)) →
      hM ((2 ^ 4 : ℕ) • D) = naiveKummerHeight45 (kummerDup45^[4] (fun r => (k₀ r : ℚ))) := by
    intro D k₀ hinit
    rcases hiter_scale D (fun r => (k₀ r : ℚ)) 4 hinit with ⟨c4, hc4, hD4⟩
    change naiveKummerHeight45 (kummerVec45 ((2 ^ 4 : ℕ) • D).1) = _
    rw [hD4, hscale c4 _ hc4]
  have hhat_interval : ∀ (D : MumfordRed45) (p : ℕ),
      (p : ℝ) * Real.log 2 ≤ hM ((2 ^ 4 : ℕ) • D) →
      hM ((2 ^ 4 : ℕ) • D) ≤ ((p : ℝ) + 1) * Real.log 2 →
      |hhat D - ((p : ℝ) - 7) / 256 * Real.log 2| ≤ 47 / 768 * Real.log 2 := by
    intro D p hlo hhi
    have hd := hh_diff ((2 ^ 4 : ℕ) • D); rw [hh_pow2 D 4] at hd
    norm_num at hd hlo hhi; rw [abs_le]; constructor <;> linarith only [hd.1, hd.2, hlo, hhi]
  have hdeg1_pt_kummer : ∀ (a b : ℚ),
      kummerVec45 (Polynomial.X - Polynomial.C a, Polynomial.C b) = ![0, 1, a, 5 * a ^ 2] := by
    intro a b
    have hdeg : (Polynomial.X - Polynomial.C a).natDegree = 1 := Polynomial.natDegree_X_sub_C a
    have hc0 : (Polynomial.X - Polynomial.C a).coeff 0 = -a := by simp
    simp only [kummerVec45, hdeg, hc0, neg_neg]; norm_num
  have hdiag_init : ∀ i : Fin 4,
      ∃ c : ℚ, c ≠ 0 ∧ kummerVec45 (Pm i).1 = fun r => c * (kummerDiagInit45 i r : ℚ) := by
    intro i; refine ⟨1, one_ne_zero, ?_⟩
    fin_cases i <;>
      (change kummerVec45 (Polynomial.X - Polynomial.C _, Polynomial.C 5) = _;
       rw [hdeg1_pt_kummer]; ext r; fin_cases r <;> simp [kummerDiagInit45] <;> norm_num)
  have hdeg1_kummer : ∀ (u₁ y₁ u₂ y₂ : ℚ), u₁ ≠ u₂ →
      y₁ ^ 2 = (curvePoly45 ℚ).eval u₁ → y₂ ^ 2 = (curvePoly45 ℚ).eval u₂ →
      kummerVec45 (cantorAdd45 (Polynomial.X - Polynomial.C u₁, Polynomial.C y₁)
                               (Polynomial.X - Polynomial.C u₂, Polynomial.C y₂)) =
        ![1, u₁ + u₂, u₁ * u₂,
          ((y₁ - y₂) / (u₁ - u₂)) ^ 2 - 5 * (u₁ + u₂) * ((u₁ + u₂) ^ 2 - u₁ * u₂ - 5)] := by
    intro u₁ y₁ u₂ y₂ hne hy₁ hy₂; rw [hcantor_deg1 u₁ y₁ u₂ y₂ hne hy₁ hy₂]
    have ha_deg : ((Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C u₂)).natDegree =
        2 := by
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero u₁) (Polynomial.X_sub_C_ne_zero u₂),
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
    have ha_eq : (Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C u₂) =
        Polynomial.X ^ 2 + Polynomial.C (-(u₁ + u₂)) * Polynomial.X + Polynomial.C (u₁ * u₂) := by
      simp only [map_neg, map_add, map_mul]; ring
    have hc1 : ((Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C u₂)).coeff 1 =
        -(u₁ + u₂) := by rw [ha_eq]; simp
    have hc0 : ((Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C u₂)).coeff 0 =
        u₁ * u₂ := by rw [ha_eq]; simp [Polynomial.coeff_X]
    have hb1 : (Polynomial.C ((y₁ - y₂) / (u₁ - u₂)) * Polynomial.X +
        Polynomial.C ((u₁ * y₂ - u₂ * y₁) / (u₁ - u₂))).coeff 1 = (y₁ - y₂) / (u₁ - u₂) := by simp
    simp only [kummerVec45, ha_deg, hc1, hc0, hb1, neg_neg]; norm_num
  have hpm_step : ∀ (u₁ u₂ c y₂ : ℚ) (v : Fin 4 → ℤ) (v0 v1 v2 v3 : ℤ), u₁ ≠ u₂ → c ≠ 0 →
      (5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval u₁ → y₂ ^ 2 = (curvePoly45 ℚ).eval u₂ →
      v = ![v0, v1, v2, v3] →
      (1 : ℚ) = c * (v0 : ℚ) ∧ u₁ + u₂ = c * (v1 : ℚ) ∧ u₁ * u₂ = c * (v2 : ℚ) ∧
        ((5 - y₂) / (u₁ - u₂)) ^ 2 - 5 * (u₁ + u₂) * ((u₁ + u₂) ^ 2 - u₁ * u₂ - 5) =
          c * (v3 : ℚ) →
      ∃ c' : ℚ, c' ≠ 0 ∧
        kummerVec45 (cantorAdd45 (Polynomial.X - Polynomial.C u₁, Polynomial.C 5)
          (Polynomial.X - Polynomial.C u₂, Polynomial.C y₂)) = fun r => c' * (v r : ℚ) := by
    intro u₁ u₂ c y₂ v v0 v1 v2 v3 hne hc hy₁ hy₂ hv h
    refine ⟨c, hc, ?_⟩
    rw [hdeg1_kummer u₁ 5 u₂ y₂ hne hy₁ hy₂, hv]; ext r; fin_cases r
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  have hplus_init : ∀ i j : Fin 4, i < j →
      ∃ c : ℚ, c ≠ 0 ∧ kummerVec45 (Pm i + Pm j).1 = fun r => c * (kummerPlusInit45 i j r : ℚ) :=
    fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp at hij
      · exact hpm_step (-2) (-1) 1 5 _ 1 (-3) 2 30 (by norm_num) one_ne_zero hy_m2 hy_m1 rfl
          (by norm_num)
      · exact hpm_step (-2) 0 1 5 _ 1 (-2) 0 (-10) (by norm_num) one_ne_zero hy_m2 hy_0 rfl
          (by norm_num)
      · exact hpm_step (-2) 1 1 5 _ 1 (-1) (-2) (-10) (by norm_num) one_ne_zero hy_m2 hy_1 rfl
          (by norm_num)
      · exact hpm_step (-1) 0 1 5 _ 1 (-1) 0 (-20) (by norm_num) one_ne_zero hy_m1 hy_0 rfl
          (by norm_num)
      · exact hpm_step (-1) 1 1 5 _ 1 0 (-1) 0 (by norm_num) one_ne_zero hy_m1 hy_1 rfl
          (by norm_num)
      · exact hpm_step 0 1 1 5 _ 1 1 0 20 (by norm_num) one_ne_zero hy_0 hy_1 rfl (by norm_num)
  have hminus_init : ∀ i j : Fin 4, i < j →
      ∃ c : ℚ, c ≠ 0 ∧ kummerVec45 (Pm i - Pm j).1 = fun r => c * (kummerMinusInit45 i j r : ℚ) :=
        by
    have hy_m1n : (-5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval (-1) := by rw [neg_sq]; exact hy_m1
    have hy_0n : (-5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval 0 := by rw [neg_sq]; exact hy_0
    have hy_1n : (-5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval 1 := by rw [neg_sq]; exact hy_1
    have hnegC : (-Polynomial.C (5 : ℚ) : Polynomial ℚ) = Polynomial.C (-5 : ℚ) := by simp
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;>
      (change ∃ c : ℚ, c ≠ 0 ∧ kummerVec45 (cantorAdd45 _ (_, -Polynomial.C 5)) = _; rw [hnegC])
    · exact hpm_step (-2) (-1) 1 (-5) _ 1 (-3) 2 130 (by norm_num) one_ne_zero hy_m2 hy_m1n rfl
        (by norm_num)
    · exact hpm_step (-2) 0 1 (-5) _ 1 (-2) 0 15 (by norm_num) one_ne_zero hy_m2 hy_0n rfl
        (by norm_num)
    · exact hpm_step (-2) 1 (1 / 9) (-5) _ 9 (-9) (-18) 10 (by norm_num) (by norm_num) hy_m2 hy_1n
        rfl (by norm_num)
    · exact hpm_step (-1) 0 1 (-5) _ 1 (-1) 0 80 (by norm_num) one_ne_zero hy_m1 hy_0n rfl
        (by norm_num)
    · exact hpm_step (-1) 1 1 (-5) _ 1 0 (-1) 25 (by norm_num) one_ne_zero hy_m1 hy_1n rfl
        (by norm_num)
    · exact hpm_step 0 1 1 (-5) _ 1 1 0 120 (by norm_num) one_ne_zero hy_0 hy_1n rfl (by norm_num)
  rcases kummer_height_matrix_lower_bound with ⟨hbits_diag, hbits_plus, hbits_minus, hmat_lo⟩
  have hM_diag_bd : ∀ i : Fin 4,
      |M i i - ((kummerDiagBits45 i : ℝ) - 7) / 256 * Real.log 2| ≤ 47 / 768 * Real.log 2 :=
    fun i => by
      rw [hM_diag i]
      have hbd := hbits_diag i
      have heq4 := hM_from_init (Pm i) (kummerDiagInit45 i) (hdiag_init i)
      exact hhat_interval (Pm i) (kummerDiagBits45 i) (heq4 ▸ hbd.1) (heq4 ▸ hbd.2)
  have hM_off_bd : ∀ i j : Fin 4, i < j →
      |M i j - ((kummerPlusBits45 i j : ℝ) - (kummerMinusBits45 i j : ℝ)) / 1024 * Real.log 2| ≤
        47 / 1536 * Real.log 2 := fun i j hij => by
    have hbp := hbits_plus i j hij; have hbm := hbits_minus i j hij
    have hep4 := hM_from_init (Pm i + Pm j) (kummerPlusInit45 i j) (hplus_init i j hij)
    have hem4 := hM_from_init (Pm i - Pm j) (kummerMinusInit45 i j) (hminus_init i j hij)
    have hip := hhat_interval (Pm i + Pm j) (kummerPlusBits45 i j) (hep4 ▸ hbp.1) (hep4 ▸ hbp.2)
    have him := hhat_interval (Pm i - Pm j) (kummerMinusBits45 i j) (hem4 ▸ hbm.1) (hem4 ▸ hbm.2)
    rw [abs_le] at hip him ⊢; simp only [M]; constructor <;> linarith only [hip.1, hip.2, him.1,
      him.2]
  have hquad_lo :
      (1 / 40 : ℝ) * ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 + (m 2 : ℝ) ^ 2 + (m 3 : ℝ) ^ 2) ≤ hhat Qm := by
    rw [hQ_eq, hh_quad Pm m]; exact hmat_lo M hM_symm hM_diag_bd hM_off_bd m
  have hM_Q : hM Qm = Real.log (5 * (u : ℝ) ^ 2) := by
    have hkQ : kummerVec45 Qm.1 = fun r => ((![(0 : ℤ), 1, u, 5 * u ^ 2] r : ℤ) : ℚ) := by
      change kummerVec45 (Polynomial.X - Polynomial.C (u : ℚ), Polynomial.C (5 * (Z : ℚ))) = _
      rw [hdeg1_pt_kummer]; ext r; fin_cases r <;> simp
    change naiveKummerHeight45 (kummerVec45 Qm.1) = Real.log (5 * (u : ℝ) ^ 2)
    rw [hkQ]
    have hclear : kummerClearDen45 (fun r => ((![(0 : ℤ), 1, u, 5 * u ^ 2] r : ℤ) : ℚ)) =
        ![(0 : ℤ), 1, u, 5 * u ^ 2] := by
      ext r; unfold kummerClearDen45
      simp only [Rat.den_intCast, Rat.num_intCast, Nat.lcm_self, Nat.div_one, Nat.cast_one, mul_one]
    dsimp only [naiveKummerHeight45]; rw [hclear]
    have hgcd1 : vec4Gcd45 ![(0 : ℤ), 1, u, 5 * u ^ 2] = 1 := by unfold vec4Gcd45; simp
    have hmax : vec4MaxNatAbs45 ![(0 : ℤ), 1, u, 5 * u ^ 2] = (5 * u ^ 2).natAbs := by
      unfold vec4MaxNatAbs45
      have h1 : (1 : ℤ).natAbs ≤ (5 * u ^ 2).natAbs := by
        zify; rw [abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 1),
          abs_of_nonneg (by positivity : (0 : ℤ) ≤ 5 * u ^ 2)]; nlinarith only [hu]
      have h2 : u.natAbs ≤ (5 * u ^ 2).natAbs := by
        zify; rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ u),
          abs_of_nonneg (by positivity : (0 : ℤ) ≤ 5 * u ^ 2)]; nlinarith only [hu]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Int.natAbs_zero, Int.natAbs_one, zero_le, max_eq_right]; omega
    rw [hgcd1, hmax, Nat.div_one]; congr 1
    have hnn : (0 : ℤ) ≤ 5 * u ^ 2 := by positivity
    calc (((5 * u ^ 2).natAbs : ℕ) : ℝ) = ((((5 * u ^ 2).natAbs : ℕ) : ℤ) : ℝ) :=
          (Int.cast_natCast _).symm
      _ = ((5 * u ^ 2 : ℤ) : ℝ) := by rw [Int.natAbs_of_nonneg hnn]
      _ = 5 * (u : ℝ) ^ 2 := by push_cast; ring
  have hhat_Q_up : hhat Qm ≤ 2 * (10 : ℝ) ^ 120 + 8 := by
    have h1 := (hh_diff Qm).2; rw [hM_Q] at h1
    have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < u)
    have hlog_split : Real.log (5 * (u : ℝ) ^ 2) = Real.log 5 + 2 * Real.log (u : ℝ) := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero 2 (ne_of_gt hu_pos)), Real.log_pow]; ring
    have hlog5 : Real.log 5 ≤ 3 * Real.log 2 := by
      have hle : Real.log (5 : ℝ) ≤ Real.log ((2 : ℝ) ^ 3) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at hle; simpa using hle
    have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    linarith only [h1, hlog_split, hlog5, hlog, hlog2_lt]
  have hreal_bound :
      ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 + (m 2 : ℝ) ^ 2 + (m 3 : ℝ) ^ 2) ≤ (10 : ℝ) ^ 122 := by
    have h8 : 40 * (2 * (10 : ℝ) ^ 120 + 8) ≤ (10 : ℝ) ^ 122 := by norm_num
    linarith only [hquad_lo, hhat_Q_up, h8]
  exact_mod_cast hreal_bound

end SingmastersConjecture
