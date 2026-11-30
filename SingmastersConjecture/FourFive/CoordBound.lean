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
  have hΦ_neg : ∀ x : MumfordRed45, Φ (-x) = -Φ x :=
    fun x => hΦ_neg_raw x.1 x.2 _
  have hΦ_sub : ∀ x y : MumfordRed45, Φ (x - y) = Φ x - Φ y := fun x y => by
    change Φ (x + -y) = Φ x - Φ y
    rw [hΦ_add, hΦ_neg, sub_eq_add_neg]
  have hΦ_nsmul : ∀ (x : MumfordRed45) (n : ℕ), Φ (n • x) = n • Φ x := by
    intro x n
    induction n with
    | zero =>
      change Φ 0 = 0 • Φ x
      rw [hΦ_zero, zero_nsmul]
    | succ n ih =>
      change Φ (n • x + x) = (n + 1) • Φ x
      rw [hΦ_add, ih, succ_nsmul]
  have hΦ_zsmul : ∀ (x : MumfordRed45) (n : ℤ), Φ (n • x) = n • Φ x := by
    intro x n
    cases n with
    | ofNat k =>
      change Φ (k • x) = (k : ℤ) • Φ x
      rw [hΦ_nsmul, natCast_zsmul]
    | negSucc k =>
      change Φ (-((k + 1) • x)) = Int.negSucc k • Φ x
      rw [hΦ_neg, hΦ_nsmul, negSucc_zsmul]
  let : AddCommGroup MumfordRed45 :=
    Function.Injective.addCommGroup Φ hΦ_inj hΦ_zero hΦ_add hΦ_neg hΦ_sub hΦ_nsmul hΦ_zsmul
  have hpt_red : ∀ (a b : ℚ), b ^ 2 = (curvePoly45 ℚ).eval a →
      IsMumfordRed45 (Polynomial.X - Polynomial.C a) (Polynomial.C b) := by
    intro a b hb
    refine ⟨Polynomial.monic_X_sub_C a, ?_, ?_, ?_⟩
    · rw [Polynomial.natDegree_X_sub_C]; omega
    · rw [Polynomial.degree_X_sub_C]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_C, hb, sub_self]
  have hEvalF : ∀ x : ℚ, (curvePoly45 ℚ).eval x = 5 * (x ^ 5 - 5 * x ^ 3 + 4 * x + 5) := by
    intro x
    simp only [curvePoly45, polyF45, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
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
    have hP0 : Φ (Pm 0) = P1_45 := hΦ_pt (-2) 5 _ _ _
    have hP1 : Φ (Pm 1) = P2_45 := hΦ_pt (-1) 5 _ _ _
    have hP2 : Φ (Pm 2) = P3_45 := hΦ_pt 0 5 _ _ _
    have hP3 : Φ (Pm 3) = P4_45 := hΦ_pt 1 5 _ _ _
    have hQ : Φ Qm = j45Point (u : ℚ) (5 * (Z : ℚ)) hy hsmooth := hΦ_pt _ _ hy hsmooth _
    rw [hP0, hP1, hP2, hP3, hQ]
    exact hlin
  rcases kummer_height_bounds_and_nullstellensatz with
    ⟨hscale, hbi_ht, hdup_up_ht, hdup_lo_ht⟩
  let hM : MumfordRed45 → ℝ := fun D => naiveKummerHeight45 (kummerVec45 D.1)
  have hM0 : hM 0 = 0 := by
    have hk0 : kummerVec45 cantorZero45 = ![0, 0, 0, 1] := by
      simp [kummerVec45, cantorZero45]
    change naiveKummerHeight45 (kummerVec45 cantorZero45) = 0
    rw [hk0]
    have hcl0 : kummerClearDen45 (![(0 : ℚ), 0, 0, 1]) = ![0, 0, 0, 1] := by
      ext i
      fin_cases i <;> simp [kummerClearDen45]
    dsimp only [naiveKummerHeight45]
    rw [hcl0]
    simp only [vec4MaxNatAbs45, vec4Gcd45, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
    norm_num
  have hk_neg : ∀ D : Polynomial ℚ × Polynomial ℚ, kummerVec45 (cantorNeg45 D) = kummerVec45 D := by
    intro D
    simp only [kummerVec45, cantorNeg45, Polynomial.coeff_neg, neg_sq]
  have hM_neg : ∀ D : MumfordRed45, hM (-D) = hM D := fun D => by
    change naiveKummerHeight45 (kummerVec45 (cantorNeg45 D.1)) =
        naiveKummerHeight45 (kummerVec45 D.1)
    rw [hk_neg]
  have hM_dup_up : ∀ D : MumfordRed45, hM (D + D) ≤ 4 * hM D + 23 * Real.log 2 := by
    intro D
    have hD := kummer_quartic_and_biquadratic_law D.1 D.1 D.2 D.2
    have hDD := kummer_quartic_and_biquadratic_law (D + D).1 (D + D).1 (D + D).2 (D + D).2
    exact hdup_up_ht (kummerVec45 D.1) (kummerVec45 (D + D).1) hD.1 hDD.1 hD.2.2.2
  have hM_dup_lo : ∀ D : MumfordRed45, 4 * hM D - hM (D + D) ≤ 68 * Real.log 2 := by
    intro D
    have hD := kummer_quartic_and_biquadratic_law D.1 D.1 D.2 D.2
    have hDD := kummer_quartic_and_biquadratic_law (D + D).1 (D + D).1 (D + D).2 (D + D).2
    exact hdup_lo_ht (kummerVec45 D.1) (kummerVec45 (D + D).1) hD.1 hDD.1 hD.2.1 hD.2.2.2
  have hM_bi : ∀ D E : MumfordRed45,
      hM (D + E) + hM (D - E) ≤ 2 * hM D + 2 * hM E + 24 * Real.log 2 := by
    intro D E
    have hDE := kummer_quartic_and_biquadratic_law D.1 E.1 D.2 E.2
    have hE := kummer_quartic_and_biquadratic_law E.1 E.1 E.2 E.2
    have hplus := kummer_quartic_and_biquadratic_law (D + E).1 (D + E).1 (D + E).2 (D + E).2
    have hminus := kummer_quartic_and_biquadratic_law (D - E).1 (D - E).1 (D - E).2 (D - E).2
    exact hbi_ht (kummerVec45 D.1) (kummerVec45 E.1) (kummerVec45 (D + E).1) (kummerVec45 (D - E).1)
      hDE.1 hE.1 hplus.1 hminus.1 hDE.2.2.1
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_nn : (0 : ℝ) ≤ Real.log 2 := le_of_lt hlog2_pos
  rcases tate_canonical_height_quadratic_form hM (23 * Real.log 2) (68 * Real.log 2) (24 *
      Real.log 2)
      (by positivity) (by positivity) (by positivity) hM0 hM_neg hM_dup_up hM_dup_lo hM_bi with
    ⟨hhat, hh_diff, hh_pow2, hh_neg, hh_zero, hh_quad⟩
  let M : Fin 4 → Fin 4 → ℝ := fun i j => (hhat (Pm i + Pm j) - hhat (Pm i - Pm j)) / 4
  have hM_symm : ∀ i j : Fin 4, M i j = M j i := by
    intro i j
    simp only [M]
    rw [add_comm (Pm i) (Pm j), show Pm i - Pm j = -(Pm j - Pm i) by abel, hh_neg]
  have hM_diag : ∀ i : Fin 4, M i i = hhat (Pm i) := by
    intro i
    simp only [M, sub_self, hh_zero, sub_zero]
    have h2 : Pm i + Pm i = (2 ^ 1 : ℕ) • Pm i := by simp [two_nsmul]
    rw [h2, hh_pow2 (Pm i) 1]
    norm_num
  have hcantor_deg1 : ∀ (u₁ y₁ u₂ y₂ : ℚ), u₁ ≠ u₂ →
      y₁ ^ 2 = (curvePoly45 ℚ).eval u₁ →
      y₂ ^ 2 = (curvePoly45 ℚ).eval u₂ →
      cantorAdd45 (Polynomial.X - Polynomial.C u₁, Polynomial.C y₁)
                  (Polynomial.X - Polynomial.C u₂, Polynomial.C y₂) =
        ((Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C u₂),
         Polynomial.C ((y₁ - y₂) / (u₁ - u₂)) * Polynomial.X +
           Polynomial.C ((u₁ * y₂ - u₂ * y₁) / (u₁ - u₂))) := by
    intro u₁ y₁ u₂ y₂ hne hy₁ hy₂
    have hsub_ne : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
    set a₁ : Polynomial ℚ := Polynomial.X - Polynomial.C u₁
    set b₁ : Polynomial ℚ := Polynomial.C y₁
    set a₂ : Polynomial ℚ := Polynomial.X - Polynomial.C u₂
    set b₂ : Polynomial ℚ := Polynomial.C y₂
    set d₁ := EuclideanDomain.gcd a₁ a₂
    set e₁ := EuclideanDomain.gcdA a₁ a₂
    set e₂ := EuclideanDomain.gcdB a₁ a₂
    set d := EuclideanDomain.gcd d₁ (b₁ + b₂)
    set c₁ := EuclideanDomain.gcdA d₁ (b₁ + b₂)
    set c₂ := EuclideanDomain.gcdB d₁ (b₁ + b₂)
    set s₁ := c₁ * e₁
    set s₂ := c₁ * e₂
    set s₃ := c₂
    have hd1_dvd : d₁ ∣ Polynomial.C (u₁ - u₂) := by
      have hsub : a₂ - a₁ = Polynomial.C (u₁ - u₂) := by
        simp only [a₁, a₂, map_sub]; ring
      rw [← hsub]
      exact dvd_sub (EuclideanDomain.gcd_dvd_right a₁ a₂) (EuclideanDomain.gcd_dvd_left a₁ a₂)
    have hd_dvd : d ∣ Polynomial.C (u₁ - u₂) :=
      dvd_trans (EuclideanDomain.gcd_dvd_left d₁ (b₁ + b₂)) hd1_dvd
    have hC_ne : Polynomial.C (u₁ - u₂) ≠ 0 := Polynomial.C_ne_zero.mpr hsub_ne
    have hd_ne : d ≠ 0 := fun h0 => hC_ne (zero_dvd_iff.mp (h0 ▸ hd_dvd))
    have hd_deg : d.natDegree = 0 := by
      have hle := Polynomial.natDegree_le_of_dvd hd_dvd hC_ne
      rw [Polynomial.natDegree_C] at hle
      omega
    set c : ℚ := d.coeff 0
    have hd_eq : d = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hd_deg
    have hc_ne : c ≠ 0 := fun h0 => hd_ne (by rw [hd_eq, h0, map_zero])
    have ha12_monic : (a₁ * a₂).Monic :=
      (Polynomial.monic_X_sub_C u₁).mul (Polynomial.monic_X_sub_C u₂)
    have ha12_deg : (a₁ * a₂).natDegree = 2 := by
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero u₁) (Polynomial.X_sub_C_ne_zero u₂),
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
    have hdiv_C : ∀ (p : Polynomial ℚ) (α : ℚ), α ≠ 0 →
        p / Polynomial.C α = Polynomial.C α⁻¹ * p := by
      intro p α hα
      have hCα_ne : Polynomial.C α ≠ 0 := Polynomial.C_ne_zero.mpr hα
      have hmul : Polynomial.C α * (Polynomial.C α⁻¹ * p) = p := by
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hα, map_one, one_mul]
      have hdvd : Polynomial.C α ∣ p := ⟨Polynomial.C α⁻¹ * p, hmul.symm⟩
      have hcan := EuclideanDomain.mul_div_cancel' hCα_ne hdvd
      exact mul_left_cancel₀ hCα_ne (hcan.trans hmul.symm)
    have ha3_eq : polyMonic45 ((a₁ * a₂) / (d * d)) = a₁ * a₂ := by
      have hdd : d * d = Polynomial.C (c * c) := by rw [hd_eq, map_mul]
      rw [hdd, hdiv_C (a₁ * a₂) (c * c) (mul_ne_zero hc_ne hc_ne)]
      unfold polyMonic45
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, ha12_monic.leadingCoeff,
        mul_one, inv_inv, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (mul_ne_zero hc_ne hc_ne),
        map_one, one_mul]
    have hbez : s₁ * a₁ + s₂ * a₂ + s₃ * (b₁ + b₂) = d := by
      have h1 : d₁ = a₁ * e₁ + a₂ * e₂ := EuclideanDomain.gcd_eq_gcd_ab a₁ a₂
      have h2 : d = d₁ * c₁ + (b₁ + b₂) * c₂ := EuclideanDomain.gcd_eq_gcd_ab d₁ (b₁ + b₂)
      rw [h2, h1]
      simp only [s₁, s₂, s₃]
      ring
    set raw : Polynomial ℚ :=
      (s₁ * a₁ * b₂ + s₂ * a₂ * b₁ + s₃ * (b₁ * b₂ + curvePoly45 ℚ)) / d
    set b₃ : Polynomial ℚ := raw %ₘ (a₁ * a₂)
    set b_exp : Polynomial ℚ :=
      Polynomial.C ((y₁ - y₂) / (u₁ - u₂)) * Polynomial.X +
        Polynomial.C ((u₁ * y₂ - u₂ * y₁) / (u₁ - u₂))
    have hraw_eq : raw = Polynomial.C c⁻¹ *
        (s₁ * a₁ * b₂ + s₂ * a₂ * b₁ + s₃ * (b₁ * b₂ + curvePoly45 ℚ)) := by
      simp only [raw, hd_eq]
      exact hdiv_C _ c hc_ne
    have hraw_u1 : raw.eval u₁ = y₁ := by
      have hb_u1 := congrArg (Polynomial.eval u₁) hbez
      simp only [Polynomial.eval_add, Polynomial.eval_mul, a₁, b₁, b₂, hd_eq,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
        mul_zero, zero_add] at hb_u1
      rw [hraw_eq]
      simp only [Polynomial.eval_mul, Polynomial.eval_add, a₁, b₁, b₂,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
        mul_zero, zero_mul, zero_add, ← hy₁]
      have hfac : s₂.eval u₁ * a₂.eval u₁ * y₁ + s₃.eval u₁ * (y₁ * y₂ + y₁ ^ 2) =
          (s₂.eval u₁ * a₂.eval u₁ + s₃.eval u₁ * (y₁ + y₂)) * y₁ := by ring
      rw [hfac, hb_u1, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
    have hraw_u2 : raw.eval u₂ = y₂ := by
      have hb_u2 := congrArg (Polynomial.eval u₂) hbez
      simp only [Polynomial.eval_add, Polynomial.eval_mul, a₂, b₁, b₂, hd_eq,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
        mul_zero, add_zero] at hb_u2
      rw [hraw_eq]
      simp only [Polynomial.eval_mul, Polynomial.eval_add, a₂, b₁, b₂,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
        mul_zero, zero_mul, add_zero, ← hy₂]
      have hfac : s₁.eval u₂ * a₁.eval u₂ * y₂ + s₃.eval u₂ * (y₁ * y₂ + y₂ ^ 2) =
          (s₁.eval u₂ * a₁.eval u₂ + s₃.eval u₂ * (y₁ + y₂)) * y₂ := by ring
      rw [hfac, hb_u2, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
    have hb3_u1 : b₃.eval u₁ = y₁ := by
      have hmod := Polynomial.modByMonic_add_div raw (a₁ * a₂)
      have hev := congrArg (Polynomial.eval u₁) hmod
      simp only [Polynomial.eval_add, Polynomial.eval_mul, a₁,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
        zero_mul, add_zero] at hev
      exact hev.trans hraw_u1
    have hb3_u2 : b₃.eval u₂ = y₂ := by
      have hmod := Polynomial.modByMonic_add_div raw (a₁ * a₂)
      have hev := congrArg (Polynomial.eval u₂) hmod
      simp only [Polynomial.eval_add, Polynomial.eval_mul, a₂,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
        mul_zero, zero_mul, add_zero] at hev
      exact hev.trans hraw_u2
    have hbexp_u1 : b_exp.eval u₁ = y₁ := by
      simp only [b_exp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
      field_simp [hsub_ne]; ring
    have hbexp_u2 : b_exp.eval u₂ = y₂ := by
      simp only [b_exp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
      field_simp [hsub_ne]; ring
    have hb3_eq : b₃ = b_exp := by
      by_contra hdiff
      have hsub_ne0 : b₃ - b_exp ≠ 0 := sub_ne_zero.mpr hdiff
      have hr1 : a₁ ∣ b₃ - b_exp := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub, hb3_u1,
            hbexp_u1, sub_self]
      rcases hr1 with ⟨q, hq⟩
      have hq_u2 : q.eval u₂ = 0 := by
        have hev := congrArg (Polynomial.eval u₂) hq
        rw [Polynomial.eval_sub, hb3_u2, hbexp_u2, sub_self, Polynomial.eval_mul] at hev
        have ha1_u2 : a₁.eval u₂ ≠ 0 := by
          simp only [a₁, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          exact sub_ne_zero.mpr hne.symm
        rcases mul_eq_zero.mp hev.symm with h0 | h0
        · exact absurd h0 ha1_u2
        · exact h0
      have hr2 : a₂ ∣ q := Polynomial.dvd_iff_isRoot.mpr hq_u2
      rcases hr2 with ⟨w, hw⟩
      have hdvd12 : a₁ * a₂ ∣ b₃ - b_exp := ⟨w, by rw [hq, hw, mul_assoc]⟩
      have hdeg_le : (a₁ * a₂).degree ≤ (b₃ - b_exp).degree :=
        Polynomial.degree_le_of_dvd hdvd12 hsub_ne0
      have hdeg_a12 : (a₁ * a₂).degree = 2 := by
        rw [Polynomial.degree_eq_natDegree ha12_monic.ne_zero, ha12_deg]; rfl
      have hdeg_b3 : b₃.degree < 2 := by
        rw [← hdeg_a12]
        exact Polynomial.degree_modByMonic_lt raw ha12_monic
      have hdeg_bexp : b_exp.degree < 2 := by
        calc b_exp.degree
            ≤ max (Polynomial.C ((y₁ - y₂) / (u₁ - u₂)) * Polynomial.X).degree
                  (Polynomial.C ((u₁ * y₂ - u₂ * y₁) / (u₁ - u₂))).degree :=
              Polynomial.degree_add_le _ _
          _ ≤ max (0 + 1) 0 := by
              refine max_le_max ?_ Polynomial.degree_C_le
              calc (Polynomial.C ((y₁ - y₂) / (u₁ - u₂)) * Polynomial.X).degree
                  ≤ (Polynomial.C ((y₁ - y₂) / (u₁ - u₂))).degree + Polynomial.X.degree :=
                    Polynomial.degree_mul_le _ _
                _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X])
          _ < 2 := by decide
      have hdeg_sub : (b₃ - b_exp).degree < 2 :=
        lt_of_le_of_lt (Polynomial.degree_sub_le b₃ b_exp) (max_lt hdeg_b3 hdeg_bexp)
      rw [hdeg_a12] at hdeg_le
      exact not_lt_of_ge hdeg_le hdeg_sub
    change (let a₃ := polyMonic45 ((a₁ * a₂) / (d * d))
          let b₃' := raw %ₘ a₃
          if a₃.natDegree ≤ 2 then (a₃, b₃')
          else let a' := polyMonic45 ((curvePoly45 ℚ - b₃' ^ 2) / a₃); (a', (-b₃') %ₘ a')) =
         (a₁ * a₂, b_exp)
    simp only [ha3_eq, ha12_deg, le_refl, ↓reduceIte]
    exact Prod.ext rfl hb3_eq
  have hdup_homog : ∀ (c : ℚ) (v : Fin 4 → ℚ),
      kummerDup45 (fun r => c * v r) = fun r => c ^ 4 * kummerDup45 v r := by
    intro c v
    ext i
    fin_cases i <;>
      simp only [kummerDup45, kummerBiquad45, kummerM14_45, kummerM24_45,
        kummerM34_45, kummerM44_45] <;>
      ring
  have hiter_scale : ∀ (D : MumfordRed45) (v : Fin 4 → ℚ) (n : ℕ),
      (∃ c : ℚ, c ≠ 0 ∧ kummerVec45 D.1 = fun r => c * v r) →
      ∃ cn : ℚ, cn ≠ 0 ∧
        kummerVec45 ((2 ^ n : ℕ) • D).1 = fun r => cn * (kummerDup45^[n] v) r := by
    intro D v n
    induction n with
    | zero =>
      rintro ⟨c, hc, hDv⟩
      refine ⟨c, hc, ?_⟩
      simpa using hDv
    | succ n ih =>
      intro h0
      rcases ih h0 with ⟨cn, hcn, hDn⟩
      set E : MumfordRed45 := (2 ^ n : ℕ) • D
      have hE2 : ((2 ^ (n + 1) : ℕ) • D) = E + E := by
        simp only [E]
        rw [pow_succ, mul_nsmul, two_nsmul]
      rcases (kummer_quartic_and_biquadratic_law E.1 E.1 E.2 E.2).2.2.2 with ⟨lam2, hlam2, hdupE⟩
      refine ⟨cn ^ 4 / lam2, div_ne_zero (pow_ne_zero 4 hcn) hlam2, ?_⟩
      rw [hE2]
      ext r
      have hr1 := congrFun hdupE r
      have hr2 := congrFun (hdup_homog cn (kummerDup45^[n] v)) r
      rw [hDn, hr2] at hr1
      change cn ^ 4 * kummerDup45 (kummerDup45^[n] v) r = lam2 * kummerVec45 (E + E).1 r at hr1
      rw [Function.iterate_succ_apply']
      field_simp [hlam2]
      linarith only [hr1]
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
    have hd := hh_diff ((2 ^ 4 : ℕ) • D)
    rw [hh_pow2 D 4] at hd
    norm_num at hd hlo hhi
    rw [abs_le]
    constructor <;> linarith only [hd.1, hd.2, hlo, hhi]
  have hdeg1_pt_kummer : ∀ (a b : ℚ),
      kummerVec45 (Polynomial.X - Polynomial.C a, Polynomial.C b) = ![0, 1, a, 5 * a ^ 2] := by
    intro a b
    have hdeg : (Polynomial.X - Polynomial.C a).natDegree = 1 := Polynomial.natDegree_X_sub_C a
    have hc0 : (Polynomial.X - Polynomial.C a).coeff 0 = -a := by simp
    simp only [kummerVec45, hdeg, hc0, neg_neg]
    norm_num
  have hdiag_init : ∀ i : Fin 4,
      ∃ c : ℚ, c ≠ 0 ∧ kummerVec45 (Pm i).1 = fun r => c * (kummerDiagInit45 i r : ℚ) := by
    intro i
    refine ⟨1, one_ne_zero, ?_⟩
    fin_cases i
    · change kummerVec45 (Polynomial.X - Polynomial.C (-2), Polynomial.C 5) = _
      rw [hdeg1_pt_kummer]
      ext r; (fin_cases r <;> simp [kummerDiagInit45]); norm_num
    · change kummerVec45 (Polynomial.X - Polynomial.C (-1), Polynomial.C 5) = _
      rw [hdeg1_pt_kummer]
      ext r; fin_cases r <;> simp [kummerDiagInit45]
    · change kummerVec45 (Polynomial.X - Polynomial.C 0, Polynomial.C 5) = _
      rw [hdeg1_pt_kummer]
      ext r; fin_cases r <;> simp [kummerDiagInit45]
    · change kummerVec45 (Polynomial.X - Polynomial.C 1, Polynomial.C 5) = _
      rw [hdeg1_pt_kummer]
      ext r; fin_cases r <;> simp [kummerDiagInit45]
  have hdeg1_kummer : ∀ (u₁ y₁ u₂ y₂ : ℚ), u₁ ≠ u₂ →
      y₁ ^ 2 = (curvePoly45 ℚ).eval u₁ →
      y₂ ^ 2 = (curvePoly45 ℚ).eval u₂ →
      kummerVec45 (cantorAdd45 (Polynomial.X - Polynomial.C u₁, Polynomial.C y₁)
                               (Polynomial.X - Polynomial.C u₂, Polynomial.C y₂)) =
        ![1, u₁ + u₂, u₁ * u₂,
          ((y₁ - y₂) / (u₁ - u₂)) ^ 2 - 5 * (u₁ + u₂) * ((u₁ + u₂) ^ 2 - u₁ * u₂ - 5)] := by
    intro u₁ y₁ u₂ y₂ hne hy₁ hy₂
    rw [hcantor_deg1 u₁ y₁ u₂ y₂ hne hy₁ hy₂]
    have ha_deg : ((Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C u₂)).natDegree =
        2 := by
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero u₁) (Polynomial.X_sub_C_ne_zero u₂),
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
    have ha_eq : (Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C u₂) =
        Polynomial.X ^ 2 + Polynomial.C (-(u₁ + u₂)) * Polynomial.X + Polynomial.C (u₁ * u₂) := by
      simp only [map_neg, map_add, map_mul]; ring
    have hc1 : ((Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C u₂)).coeff 1 =
        -(u₁ + u₂) := by
      rw [ha_eq]; simp
    have hc0 : ((Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C u₂)).coeff 0 =
        u₁ * u₂ := by
      rw [ha_eq]; simp [Polynomial.coeff_X]
    have hb1 : (Polynomial.C ((y₁ - y₂) / (u₁ - u₂)) * Polynomial.X +
        Polynomial.C ((u₁ * y₂ - u₂ * y₁) / (u₁ - u₂))).coeff 1 = (y₁ - y₂) / (u₁ - u₂) := by
      simp
    simp only [kummerVec45, ha_deg, hc1, hc0, hb1, neg_neg]
    norm_num
  have hplus_init : ∀ i j : Fin 4, i < j →
      ∃ c : ℚ, c ≠ 0 ∧ kummerVec45 (Pm i + Pm j).1 = fun r => c * (kummerPlusInit45 i j r : ℚ) := by
    intro i j hij
    refine ⟨1, one_ne_zero, ?_⟩
    fin_cases i <;> fin_cases j <;> simp at hij
    · change kummerVec45 (cantorAdd45 (Polynomial.X - Polynomial.C (-2), Polynomial.C 5)
        (Polynomial.X - Polynomial.C (-1), Polynomial.C 5)) = _
      rw [hdeg1_kummer (-2) 5 (-1) 5 (by norm_num) hy_m2 hy_m1]
      ext r; fin_cases r <;> simp [kummerPlusInit45] <;> norm_num
    · change kummerVec45 (cantorAdd45 (Polynomial.X - Polynomial.C (-2), Polynomial.C 5)
        (Polynomial.X - Polynomial.C 0, Polynomial.C 5)) = _
      rw [hdeg1_kummer (-2) 5 0 5 (by norm_num) hy_m2 hy_0]
      ext r; (fin_cases r <;> simp [kummerPlusInit45]); norm_num
    · change kummerVec45 (cantorAdd45 (Polynomial.X - Polynomial.C (-2), Polynomial.C 5)
        (Polynomial.X - Polynomial.C 1, Polynomial.C 5)) = _
      rw [hdeg1_kummer (-2) 5 1 5 (by norm_num) hy_m2 hy_1]
      ext r; fin_cases r <;> simp [kummerPlusInit45] <;> norm_num
    · change kummerVec45 (cantorAdd45 (Polynomial.X - Polynomial.C (-1), Polynomial.C 5)
        (Polynomial.X - Polynomial.C 0, Polynomial.C 5)) = _
      rw [hdeg1_kummer (-1) 5 0 5 (by norm_num) hy_m1 hy_0]
      ext r; (fin_cases r <;> simp [kummerPlusInit45]); norm_num
    · change kummerVec45 (cantorAdd45 (Polynomial.X - Polynomial.C (-1), Polynomial.C 5)
        (Polynomial.X - Polynomial.C 1, Polynomial.C 5)) = _
      rw [hdeg1_kummer (-1) 5 1 5 (by norm_num) hy_m1 hy_1]
      ext r; fin_cases r <;> simp [kummerPlusInit45]
    · change kummerVec45 (cantorAdd45 (Polynomial.X - Polynomial.C 0, Polynomial.C 5)
        (Polynomial.X - Polynomial.C 1, Polynomial.C 5)) = _
      rw [hdeg1_kummer 0 5 1 5 (by norm_num) hy_0 hy_1]
      ext r; (fin_cases r <;> simp [kummerPlusInit45]); norm_num
  have hminus_init : ∀ i j : Fin 4, i < j →
      ∃ c : ℚ, c ≠ 0 ∧ kummerVec45 (Pm i - Pm j).1 = fun r => c * (kummerMinusInit45 i j r : ℚ) :=
        by
    have hy_m1n : (-5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval (-1) := by rw [neg_sq]; exact hy_m1
    have hy_0n : (-5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval 0 := by rw [neg_sq]; exact hy_0
    have hy_1n : (-5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval 1 := by rw [neg_sq]; exact hy_1
    have hnegC : (-Polynomial.C (5 : ℚ) : Polynomial ℚ) = Polynomial.C (-5 : ℚ) := by simp
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    · refine ⟨1, one_ne_zero, ?_⟩
      change kummerVec45 (cantorAdd45 (Polynomial.X - Polynomial.C (-2), Polynomial.C 5)
        (Polynomial.X - Polynomial.C (-1), -Polynomial.C 5)) = _
      rw [hnegC, hdeg1_kummer (-2) 5 (-1) (-5) (by norm_num) hy_m2 hy_m1n]
      ext r; fin_cases r <;> simp [kummerMinusInit45] <;> norm_num
    · refine ⟨1, one_ne_zero, ?_⟩
      change kummerVec45 (cantorAdd45 (Polynomial.X - Polynomial.C (-2), Polynomial.C 5)
        (Polynomial.X - Polynomial.C 0, -Polynomial.C 5)) = _
      rw [hnegC, hdeg1_kummer (-2) 5 0 (-5) (by norm_num) hy_m2 hy_0n]
      ext r; (fin_cases r <;> simp [kummerMinusInit45]); norm_num
    · refine ⟨1 / 9, by norm_num, ?_⟩
      change kummerVec45 (cantorAdd45 (Polynomial.X - Polynomial.C (-2), Polynomial.C 5)
        (Polynomial.X - Polynomial.C 1, -Polynomial.C 5)) = _
      rw [hnegC, hdeg1_kummer (-2) 5 1 (-5) (by norm_num) hy_m2 hy_1n]
      ext r; fin_cases r <;> simp [kummerMinusInit45] <;> norm_num
    · refine ⟨1, one_ne_zero, ?_⟩
      change kummerVec45 (cantorAdd45 (Polynomial.X - Polynomial.C (-1), Polynomial.C 5)
        (Polynomial.X - Polynomial.C 0, -Polynomial.C 5)) = _
      rw [hnegC, hdeg1_kummer (-1) 5 0 (-5) (by norm_num) hy_m1 hy_0n]
      ext r; (fin_cases r <;> simp [kummerMinusInit45]); norm_num
    · refine ⟨1, one_ne_zero, ?_⟩
      change kummerVec45 (cantorAdd45 (Polynomial.X - Polynomial.C (-1), Polynomial.C 5)
        (Polynomial.X - Polynomial.C 1, -Polynomial.C 5)) = _
      rw [hnegC, hdeg1_kummer (-1) 5 1 (-5) (by norm_num) hy_m1 hy_1n]
      ext r; (fin_cases r <;> simp [kummerMinusInit45]); norm_num
    · refine ⟨1, one_ne_zero, ?_⟩
      change kummerVec45 (cantorAdd45 (Polynomial.X - Polynomial.C 0, Polynomial.C 5)
        (Polynomial.X - Polynomial.C 1, -Polynomial.C 5)) = _
      rw [hnegC, hdeg1_kummer 0 5 1 (-5) (by norm_num) hy_0 hy_1n]
      ext r; (fin_cases r <;> simp [kummerMinusInit45]); norm_num
  rcases kummer_height_matrix_lower_bound with ⟨hbits_diag, hbits_plus, hbits_minus, hmat_lo⟩
  have hM_diag_bd : ∀ i : Fin 4,
      |M i i - ((kummerDiagBits45 i : ℝ) - 7) / 256 * Real.log 2| ≤ 47 / 768 * Real.log 2 := by
    intro i
    rw [hM_diag i]
    have hbd := hbits_diag i
    have heq4 := hM_from_init (Pm i) (kummerDiagInit45 i) (hdiag_init i)
    exact hhat_interval (Pm i) (kummerDiagBits45 i) (heq4 ▸ hbd.1) (heq4 ▸ hbd.2)
  have hM_off_bd : ∀ i j : Fin 4, i < j →
      |M i j - ((kummerPlusBits45 i j : ℝ) - (kummerMinusBits45 i j : ℝ)) / 1024 * Real.log 2| ≤
        47 / 1536 * Real.log 2 := by
    intro i j hij
    have hbp := hbits_plus i j hij
    have hbm := hbits_minus i j hij
    have hep4 := hM_from_init (Pm i + Pm j) (kummerPlusInit45 i j) (hplus_init i j hij)
    have hem4 := hM_from_init (Pm i - Pm j) (kummerMinusInit45 i j) (hminus_init i j hij)
    have hip := hhat_interval (Pm i + Pm j) (kummerPlusBits45 i j) (hep4 ▸ hbp.1) (hep4 ▸ hbp.2)
    have him := hhat_interval (Pm i - Pm j) (kummerMinusBits45 i j) (hem4 ▸ hbm.1) (hem4 ▸ hbm.2)
    rw [abs_le] at hip him ⊢
    simp only [M]
    constructor <;> linarith only [hip.1, hip.2, him.1, him.2]
  have hquad_lo :
      (1 / 40 : ℝ) * ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 + (m 2 : ℝ) ^ 2 + (m 3 : ℝ) ^ 2) ≤ hhat Qm := by
    rw [hQ_eq, hh_quad Pm m]
    exact hmat_lo M hM_symm hM_diag_bd hM_off_bd m
  have hM_Q : hM Qm = Real.log (5 * (u : ℝ) ^ 2) := by
    have hkQ : kummerVec45 Qm.1 = fun r => ((![(0 : ℤ), 1, u, 5 * u ^ 2] r : ℤ) : ℚ) := by
      change kummerVec45 (Polynomial.X - Polynomial.C (u : ℚ), Polynomial.C (5 * (Z : ℚ))) = _
      rw [hdeg1_pt_kummer]
      ext r
      fin_cases r <;> simp
    change naiveKummerHeight45 (kummerVec45 Qm.1) = Real.log (5 * (u : ℝ) ^ 2)
    rw [hkQ]
    have hclear : kummerClearDen45 (fun r => ((![(0 : ℤ), 1, u, 5 * u ^ 2] r : ℤ) : ℚ)) =
        ![(0 : ℤ), 1, u, 5 * u ^ 2] := by
      ext r
      unfold kummerClearDen45
      simp only [Rat.den_intCast, Rat.num_intCast, Nat.lcm_self, Nat.div_one, Nat.cast_one, mul_one]
    dsimp only [naiveKummerHeight45]
    rw [hclear]
    have hgcd1 : vec4Gcd45 ![(0 : ℤ), 1, u, 5 * u ^ 2] = 1 := by
      unfold vec4Gcd45
      simp
    have hmax : vec4MaxNatAbs45 ![(0 : ℤ), 1, u, 5 * u ^ 2] = (5 * u ^ 2).natAbs := by
      unfold vec4MaxNatAbs45
      have h1 : (1 : ℤ).natAbs ≤ (5 * u ^ 2).natAbs := by
        zify
        rw [abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 1),
          abs_of_nonneg (by positivity : (0 : ℤ) ≤ 5 * u ^ 2)]
        nlinarith only [hu]
      have h2 : u.natAbs ≤ (5 * u ^ 2).natAbs := by
        zify
        rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ u),
          abs_of_nonneg (by positivity : (0 : ℤ) ≤ 5 * u ^ 2)]
        nlinarith only [hu]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Int.natAbs_zero, Int.natAbs_one, zero_le, max_eq_right]
      omega
    rw [hgcd1, hmax, Nat.div_one]
    congr 1
    have hnn : (0 : ℤ) ≤ 5 * u ^ 2 := by positivity
    have hcast : (((5 * u ^ 2).natAbs : ℕ) : ℤ) = 5 * u ^ 2 := Int.natAbs_of_nonneg hnn
    calc
      (((5 * u ^ 2).natAbs : ℕ) : ℝ) = ((((5 * u ^ 2).natAbs : ℕ) : ℤ) : ℝ) :=
        (Int.cast_natCast _).symm
      _ = ((5 * u ^ 2 : ℤ) : ℝ) := by rw [hcast]
      _ = 5 * (u : ℝ) ^ 2 := by push_cast; ring
  have hhat_Q_up : hhat Qm ≤ 2 * (10 : ℝ) ^ 120 + 8 := by
    have h1 := (hh_diff Qm).2
    rw [hM_Q] at h1
    have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < u)
    have hlog_split : Real.log (5 * (u : ℝ) ^ 2) = Real.log 5 + 2 * Real.log (u : ℝ) := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero 2 (ne_of_gt hu_pos)), Real.log_pow]
      ring
    have hlog5 : Real.log 5 ≤ 3 * Real.log 2 := by
      have hle : Real.log (5 : ℝ) ≤ Real.log ((2 : ℝ) ^ 3) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at hle
      simpa using hle
    have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    linarith only [h1, hlog_split, hlog5, hlog, hlog2_lt]
  have hreal_bound :
      ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 + (m 2 : ℝ) ^ 2 + (m 3 : ℝ) ^ 2) ≤ (10 : ℝ) ^ 122 := by
    have h8 : 40 * (2 * (10 : ℝ) ^ 120 + 8) ≤ (10 : ℝ) ^ 122 := by norm_num
    linarith only [hquad_lo, hhat_Q_up, h8]
  exact_mod_cast hreal_bound

end SingmastersConjecture
