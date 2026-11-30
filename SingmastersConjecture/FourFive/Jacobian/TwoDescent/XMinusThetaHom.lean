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

@[expose] public section

namespace SingmastersConjecture

theorem j45_x_minus_theta_hom (h_mum : J45MumfordRep ℚ)
    [Fact (Irreducible (polyF45 ℚ))] :
    ∃ δ : ClassGroup (CoordRing45 ℚ) →*
        K45ˣ ⧸ (powMonoidHom 2 : K45ˣ →* K45ˣ).range,
      (∀ (D : J45 ℚ) (a b : Polynomial ℚ),
        IsReducedMumford45 a b →
        j45ClassOfIdeal D (j45MumfordIdeal a b) →
        ∃ hne : (-5 : K45) ^ a.natDegree * Polynomial.aeval theta45 a ≠ 0,
          δ (Additive.toMul D) =
            QuotientGroup.mk
              (Units.mk0 ((-5 : K45) ^ a.natDegree * Polynomial.aeval theta45 a) hne)) ∧
      (∀ i : Fin 4,
        let x : ℚ := (![-2, -1, 0, 1] : Fin 4 → ℚ) i
        ∃ hne : (5 : K45) * ((x : K45) - theta45) ≠ 0,
          δ (Additive.toMul (j45Basis i)) =
            QuotientGroup.mk
              (Units.mk0 ((5 : K45) * ((x : K45) - theta45)) hne)) :=
by
  have hf_eq : polyF45 ℚ = Polynomial.X ^ 5 +
      (-(5 : Polynomial ℚ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5) := by
    simp only [polyF45]; ring
  have hlow_deg : (-(5 : Polynomial ℚ) * Polynomial.X ^ 3 + 4 * Polynomial.X + 5).natDegree < 5 :=
      by
    compute_degree!
  have hX5_deg : ((Polynomial.X : Polynomial ℚ) ^ 5).natDegree = 5 :=
    Polynomial.natDegree_X_pow 5
  have hf_deg : (polyF45 ℚ).natDegree = 5 := by
    rw [hf_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hX5_deg]
  have hf_lc : (polyF45 ℚ).leadingCoeff = 1 := by
    rw [hf_eq, Polynomial.leadingCoeff_add_of_degree_lt'
      (Polynomial.degree_lt_degree (by omega)), Polynomial.leadingCoeff_X_pow]
  have hF_eq : curvePoly45 ℚ = Polynomial.C (5 : ℚ) * polyF45 ℚ := rfl
  have hF_deg : (curvePoly45 ℚ).natDegree = 5 := by
    rw [hF_eq, Polynomial.natDegree_C_mul (by norm_num), hf_deg]
  have hF_lc : (curvePoly45 ℚ).leadingCoeff = 5 := by
    rw [hF_eq, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hf_lc, mul_one]
  have hF_ne : curvePoly45 ℚ ≠ 0 := by
    intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hF_lc; norm_num at hF_lc
  have hf_ev : Polynomial.aeval theta45 (polyF45 ℚ) = 0 := by
    rw [theta45, Polynomial.aeval_def]
    exact AdjoinRoot.eval₂_root (polyF45 ℚ)
  have hF_ev : Polynomial.aeval theta45 (curvePoly45 ℚ) = 0 := by
    rw [hF_eq, map_mul, hf_ev, mul_zero]
  let evalTheta : CoordRing45 ℚ →+* K45 :=
    { toFun := fun w => Polynomial.aeval theta45 w.re
      map_one' := by
        change Polynomial.aeval theta45 (1 : Polynomial ℚ) = 1
        exact map_one _
      map_mul' := fun w₁ w₂ => by
        simp only [QuadraticAlgebra.re_mul, map_add, map_mul, hF_ev, zero_mul, add_zero]
      map_zero' := by
        change Polynomial.aeval theta45 (0 : Polynomial ℚ) = 0
        exact map_zero _
      map_add' := fun w₁ w₂ => by
        simp only [QuadraticAlgebra.re_add, map_add] }
  have hneg5 : (-5 : K45) ≠ 0 := by norm_num
  have h_red_aeval_ne : ∀ a : Polynomial ℚ, a.Monic → a.natDegree ≤ 2 →
      Polynomial.aeval theta45 a ≠ 0 := by
    intro a ha_mon ha_deg h0
    have hmk : AdjoinRoot.mk (polyF45 ℚ) a = 0 := by
      rwa [← AdjoinRoot.aeval_eq (f := polyF45 ℚ)]
    have hdvd : polyF45 ℚ ∣ a := (AdjoinRoot.mk_eq_zero).mp hmk
    have hle : (polyF45 ℚ).natDegree ≤ a.natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd ha_mon.ne_zero
    omega
  have h_red_val_ne : ∀ a : Polynomial ℚ, a.Monic → a.natDegree ≤ 2 →
      (-5 : K45) ^ a.natDegree * Polynomial.aeval theta45 a ≠ 0 :=
    fun a hm hd => mul_ne_zero (pow_ne_zero _ hneg5) (h_red_aeval_ne a hm hd)
  let φ : ℚ →+* K45 := algebraMap ℚ K45
  have hnorm_sq : ∀ z : CoordRing45 ℚ, Polynomial.aeval theta45 z.re ≠ 0 →
      let g := QuadraticAlgebra.norm z
      let g₀ := Polynomial.C g.leadingCoeff⁻¹ * g
      g ≠ 0 ∧ ∃ t : K45, t ≠ 0 ∧
        (-5 : K45) ^ g₀.natDegree * Polynomial.aeval theta45 g₀ = t ^ 2 := by
    intro z hz
    set p : Polynomial ℚ := z.re
    set q : Polynomial ℚ := z.im
    set g : Polynomial ℚ := QuadraticAlgebra.norm z
    set g₀ : Polynomial ℚ := Polynomial.C g.leadingCoeff⁻¹ * g
    have hg_eq : g = p ^ 2 - curvePoly45 ℚ * q ^ 2 := by
      change QuadraticAlgebra.norm z = _
      rw [QuadraticAlgebra.norm_def]
      simp [p, q, sq, mul_assoc]
    have hp_ne : p ≠ 0 := by
      intro h0; apply hz; rw [h0, map_zero]
    have hp_lc_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
    have hφp_ne : φ p.leadingCoeff ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr hp_lc_ne
    have hg_ev : Polynomial.aeval theta45 g = (Polynomial.aeval theta45 p) ^ 2 := by
      rw [hg_eq, map_sub, map_pow, map_mul, hF_ev, zero_mul, sub_zero]
    have hg_ev_ne : Polynomial.aeval theta45 g ≠ 0 := by
      rw [hg_ev]; exact pow_ne_zero 2 hz
    have hg_ne : g ≠ 0 := by
      intro h0; apply hg_ev_ne; rw [h0, map_zero]
    have hgc_ne : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
    have hg0_deg : g₀.natDegree = g.natDegree :=
      Polynomial.natDegree_C_mul (inv_ne_zero hgc_ne)
    have hg0_ev : Polynomial.aeval theta45 g₀ =
        (φ g.leadingCoeff)⁻¹ * (Polynomial.aeval theta45 p) ^ 2 := by
      rw [show g₀ = Polynomial.C g.leadingCoeff⁻¹ * g from rfl, map_mul,
        Polynomial.aeval_C, map_inv₀, hg_ev]
    refine ⟨hg_ne, ?_⟩
    have h_even_case : g.natDegree = 2 * p.natDegree →
        g.leadingCoeff = p.leadingCoeff ^ 2 →
        ∃ t : K45, t ≠ 0 ∧
          (-5 : K45) ^ g₀.natDegree * Polynomial.aeval theta45 g₀ = t ^ 2 := by
      intro hdeg hlc
      refine ⟨(-5 : K45) ^ p.natDegree * (φ p.leadingCoeff)⁻¹ * Polynomial.aeval theta45 p, ?_, ?_⟩
      · exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hneg5) (inv_ne_zero hφp_ne)) hz
      · rw [hg0_deg, hdeg, hg0_ev, hlc, map_pow, ← inv_pow,
          show 2 * p.natDegree = p.natDegree * 2 from mul_comm _ _, pow_mul]
        ring
    by_cases hq : q = 0
    · apply h_even_case
      · rw [hg_eq, hq, zero_pow (by norm_num), mul_zero, sub_zero, Polynomial.natDegree_pow]
      · rw [hg_eq, hq, zero_pow (by norm_num), mul_zero, sub_zero, Polynomial.leadingCoeff_pow]
    · have hp2_deg : (p ^ 2).natDegree = 2 * p.natDegree := Polynomial.natDegree_pow p 2
      have hFq2_deg : (curvePoly45 ℚ * q ^ 2).natDegree = 5 + 2 * q.natDegree := by
        rw [Polynomial.natDegree_mul hF_ne (pow_ne_zero 2 hq), hF_deg, Polynomial.natDegree_pow]
      rcases lt_or_gt_of_ne (show 2 * p.natDegree ≠ 5 + 2 * q.natDegree by omega) with hlt | hgt
      · have hlt' : (p ^ 2).natDegree < (curvePoly45 ℚ * q ^ 2).natDegree := by omega
        have hdeg : g.natDegree = 5 + 2 * q.natDegree := by
          rw [hg_eq, Polynomial.natDegree_sub_eq_right_of_natDegree_lt hlt', hFq2_deg]
        have hlc : g.leadingCoeff = (-5 : ℚ) * q.leadingCoeff ^ 2 := by
          rw [hg_eq, Polynomial.leadingCoeff_sub_of_degree_lt' (Polynomial.degree_lt_degree hlt'),
            Polynomial.leadingCoeff_mul, hF_lc, Polynomial.leadingCoeff_pow]
          ring
        have hq_lc_ne : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
        have hφq_ne : φ q.leadingCoeff ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr hq_lc_ne
        refine ⟨(-5 : K45) ^ (2 + q.natDegree) * (φ q.leadingCoeff)⁻¹ * Polynomial.aeval theta45 p,
          ?_, ?_⟩
        · exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hneg5) (inv_ne_zero hφq_ne)) hz
        · have hφc : φ g.leadingCoeff = (-5 : K45) * (φ q.leadingCoeff) ^ 2 := by
            rw [hlc, map_mul, map_neg, map_ofNat, map_pow]
          have hpow5 : (-5 : K45) ^ (5 + 2 * q.natDegree) * (-5 : K45)⁻¹ =
              ((-5 : K45) ^ (2 + q.natDegree)) ^ 2 := by
            have hexp : 5 + 2 * q.natDegree = (2 + q.natDegree) * 2 + 1 := by omega
            rw [hexp, pow_succ, mul_assoc, mul_inv_cancel₀ hneg5, mul_one, pow_mul]
          rw [hg0_deg, hdeg, hg0_ev, hφc, mul_inv_rev, ← inv_pow]
          calc
            (-5 : K45) ^ (5 + 2 * q.natDegree) *
                (((φ q.leadingCoeff)⁻¹) ^ 2 * (-5 : K45)⁻¹ * (Polynomial.aeval theta45 p) ^ 2)
                = ((-5 : K45) ^ (5 + 2 * q.natDegree) * (-5 : K45)⁻¹) *
                    (((φ q.leadingCoeff)⁻¹) ^ 2 * (Polynomial.aeval theta45 p) ^ 2) := by ring
            _ = ((-5 : K45) ^ (2 + q.natDegree)) ^ 2 *
                  (((φ q.leadingCoeff)⁻¹) ^ 2 * (Polynomial.aeval theta45 p) ^ 2) := by rw [hpow5]
            _ = ((-5 : K45) ^ (2 + q.natDegree) * (φ q.leadingCoeff)⁻¹ *
                  Polynomial.aeval theta45 p) ^ 2 := by ring
      · have hgt' : (curvePoly45 ℚ * q ^ 2).natDegree < (p ^ 2).natDegree := by omega
        apply h_even_case
        · rw [hg_eq, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hgt', hp2_deg]
        · rw [hg_eq, Polynomial.leadingCoeff_sub_of_degree_lt (Polynomial.degree_lt_degree hgt'),
            Polynomial.leadingCoeff_pow]
  let σ : CoordRing45 ℚ →+* CoordRing45 ℚ :=
    { toFun := fun w => ⟨w.re, -w.im⟩
      map_one' := by
        apply QuadraticAlgebra.ext
        · rfl
        · exact neg_zero
      map_mul' := fun w₁ w₂ => by
        apply QuadraticAlgebra.ext
        · simp
        · simp; ring
      map_zero' := by
        apply QuadraticAlgebra.ext
        · rfl
        · exact neg_zero
      map_add' := fun w₁ w₂ => by
        apply QuadraticAlgebra.ext
        · rfl
        · exact neg_add _ _ }
  have hσ_mul : ∀ w : CoordRing45 ℚ, w * σ w = ⟨QuadraticAlgebra.norm w, 0⟩ := by
    intro w
    apply QuadraticAlgebra.ext
    · simp only [σ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.norm_def]
      ring
    · simp only [σ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        QuadraticAlgebra.im_mul]
      ring
  have hσ_ideal : ∀ a b : Polynomial ℚ,
      Ideal.map σ (j45MumfordIdeal a b) = j45MumfordIdeal a (-b) := by
    intro a b
    rw [j45MumfordIdeal, j45MumfordIdeal, Ideal.map_span, Set.image_pair]
    have hσ1 : σ ⟨a, 0⟩ = ⟨a, 0⟩ := by apply QuadraticAlgebra.ext <;> simp [σ]
    have hσ2 : σ ⟨-b, 1⟩ = -(⟨-(-b), 1⟩ : CoordRing45 ℚ) := by
      apply QuadraticAlgebra.ext <;> simp [σ]
    rw [hσ1, hσ2]
    apply le_antisymm <;> rw [Ideal.span_le] <;> rintro z (rfl | rfl) <;> rw [SetLike.mem_coe]
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · exact Submodule.neg_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · have hneg := Submodule.neg_mem _
        (Ideal.subset_span (Set.mem_insert_of_mem (⟨a, 0⟩ : CoordRing45 ℚ)
          (Set.mem_singleton (-(⟨-(-b), 1⟩ : CoordRing45 ℚ)))))
      simpa only [neg_neg] using hneg
  have hspan_monic_eq : ∀ M g : Polynomial ℚ, M.Monic → g ≠ 0 →
      Ideal.span {(⟨M, 0⟩ : CoordRing45 ℚ)} = Ideal.span {⟨g, 0⟩} →
      M = Polynomial.C g.leadingCoeff⁻¹ * g := by
    intro M g hM hg hspan
    have hM_mem : (⟨M, 0⟩ : CoordRing45 ℚ) ∈ Ideal.span {(⟨g, 0⟩ : CoordRing45 ℚ)} := by
      rw [← hspan]; exact Ideal.subset_span (Set.mem_singleton _)
    rcases Ideal.mem_span_singleton.mp hM_mem with ⟨w₁, hw₁⟩
    have hM_eq : M = g * w₁.re := by
      have := congrArg QuadraticAlgebra.re hw₁
      simpa only [QuadraticAlgebra.re_mul, zero_mul, mul_zero, add_zero] using this
    have hdeg_le : g.natDegree ≤ M.natDegree :=
      Polynomial.natDegree_le_of_dvd ⟨w₁.re, hM_eq⟩ hM.ne_zero
    have hg_mem : (⟨g, 0⟩ : CoordRing45 ℚ) ∈ Ideal.span {(⟨M, 0⟩ : CoordRing45 ℚ)} := by
      rw [hspan]; exact Ideal.subset_span (Set.mem_singleton _)
    rcases Ideal.mem_span_singleton.mp hg_mem with ⟨w₂, hw₂⟩
    have hg_eq : g = M * w₂.re := by
      have := congrArg QuadraticAlgebra.re hw₂
      simpa only [QuadraticAlgebra.re_mul, zero_mul, mul_zero, add_zero] using this
    have hw₂_ne : w₂.re ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hg_eq; exact hg hg_eq
    have hw₂_deg : w₂.re.natDegree = 0 := by
      have hdeg := congrArg Polynomial.natDegree hg_eq
      rw [Polynomial.natDegree_mul hM.ne_zero hw₂_ne] at hdeg
      omega
    have hw₂_C : w₂.re = Polynomial.C (w₂.re.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero hw₂_deg
    have hglc : g.leadingCoeff = w₂.re.coeff 0 := by
      calc
        g.leadingCoeff = (M * w₂.re).leadingCoeff := by rw [hg_eq]
        _ = M.leadingCoeff * w₂.re.leadingCoeff := Polynomial.leadingCoeff_mul M w₂.re
        _ = 1 * (Polynomial.C (w₂.re.coeff 0)).leadingCoeff := by rw [hM.leadingCoeff, ← hw₂_C]
        _ = w₂.re.coeff 0 := by rw [Polynomial.leadingCoeff_C, one_mul]
    have hg_eq' : g = M * Polynomial.C g.leadingCoeff := by
      rw [hglc, ← hw₂_C, ← hg_eq]
    have hlc_ne : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg
    calc
      M = M * (Polynomial.C g.leadingCoeff * Polynomial.C g.leadingCoeff⁻¹) := by
        rw [← map_mul, mul_inv_cancel₀ hlc_ne, map_one, mul_one]
      _ = Polynomial.C g.leadingCoeff⁻¹ * (M * Polynomial.C g.leadingCoeff) := by ring
      _ = Polynomial.C g.leadingCoeff⁻¹ * g := by rw [← hg_eq']
  let rep : ClassGroup (CoordRing45 ℚ) → Polynomial ℚ × Polynomial ℚ := fun C =>
    Classical.choose (h_mum.2.2.2 (Additive.ofMul C)).exists
  have hrep : ∀ C : ClassGroup (CoordRing45 ℚ),
      IsReducedMumford45 (rep C).1 (rep C).2 ∧
      j45ClassOfIdeal (Additive.ofMul C) (j45MumfordIdeal (rep C).1 (rep C).2) := fun C =>
    Classical.choose_spec (h_mum.2.2.2 (Additive.ofMul C)).exists
  have hrep_ne : ∀ C : ClassGroup (CoordRing45 ℚ),
      (-5 : K45) ^ (rep C).1.natDegree * Polynomial.aeval theta45 (rep C).1 ≠ 0 := fun C =>
    h_red_val_ne (rep C).1 (hrep C).1.1 (hrep C).1.2.1
  let δ_fun : ClassGroup (CoordRing45 ℚ) →
      K45ˣ ⧸ (powMonoidHom 2 : K45ˣ →* K45ˣ).range := fun C =>
    QuotientGroup.mk
      (Units.mk0 ((-5 : K45) ^ (rep C).1.natDegree * Polynomial.aeval theta45 (rep C).1)
        (hrep_ne C))
  have hmk0_eq : ∀ x y : K45, x = y → ∀ hx : x ≠ 0,
      ∃ hy : y ≠ 0,
        (QuotientGroup.mk (Units.mk0 x hx) :
          K45ˣ ⧸ (powMonoidHom 2 : K45ˣ →* K45ˣ).range) =
        QuotientGroup.mk (Units.mk0 y hy) := by
    rintro x _ rfl hx
    exact ⟨hx, rfl⟩
  have hδ_eval : ∀ (D : J45 ℚ) (a b : Polynomial ℚ),
      IsReducedMumford45 a b →
      j45ClassOfIdeal D (j45MumfordIdeal a b) →
      ∃ hne : (-5 : K45) ^ a.natDegree * Polynomial.aeval theta45 a ≠ 0,
        δ_fun (Additive.toMul D) =
          QuotientGroup.mk
            (Units.mk0 ((-5 : K45) ^ a.natDegree * Polynomial.aeval theta45 a) hne) := by
    intro D a b hred hcls
    let C := Additive.toMul D
    have hrep_D : IsReducedMumford45 (rep C).1 (rep C).2 ∧
        j45ClassOfIdeal D (j45MumfordIdeal (rep C).1 (rep C).2) := by
      simpa only [C, ofMul_toMul] using hrep C
    have hpair : rep C = (a, b) := (h_mum.2.2.2 D).unique hrep_D ⟨hred, hcls⟩
    have hfst : (rep C).1 = a := congrArg Prod.fst hpair
    have hval : (-5 : K45) ^ (rep C).1.natDegree * Polynomial.aeval theta45 (rep C).1 =
        (-5 : K45) ^ a.natDegree * Polynomial.aeval theta45 a :=
      congrArg (fun p : Polynomial ℚ => (-5 : K45) ^ p.natDegree * Polynomial.aeval theta45 p) hfst
    exact hmk0_eq _ _ hval (hrep_ne C)
  have hδ_one : δ_fun 1 = 1 := by
    let S := nonZeroDivisors (CoordRing45 ℚ)
    let K := FractionRing (CoordRing45 ℚ)
    have hred0 : IsReducedMumford45 (1 : Polynomial ℚ) 0 := by
      refine ⟨Polynomial.monic_one, ?_, ?_, one_dvd _⟩
      · rw [Polynomial.natDegree_one]; omega
      · rw [Polynomial.degree_zero, Polynomial.degree_one]
        exact WithBot.bot_lt_coe 0
    have hI0 : j45MumfordIdeal (1 : Polynomial ℚ) 0 = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      exact Ideal.subset_span (Set.mem_insert _ _)
    have hcls0 : j45ClassOfIdeal (0 : J45 ℚ) (j45MumfordIdeal (1 : Polynomial ℚ) 0) := by
      refine ⟨(1 : (FractionalIdeal S K)ˣ), ?_, ?_⟩
      · rw [hI0, Units.val_one, FractionalIdeal.coeIdeal_top]
      · rw [map_one]; rfl
    rcases hδ_eval (0 : J45 ℚ) 1 0 hred0 hcls0 with ⟨hne, hδ⟩
    rw [toMul_zero] at hδ
    rw [hδ]
    have hval1 : (-5 : K45) ^ (1 : Polynomial ℚ).natDegree *
        Polynomial.aeval theta45 (1 : Polynomial ℚ) = 1 := by
      rw [Polynomial.natDegree_one, pow_zero, map_one, one_mul]
    have hu1 : Units.mk0 ((-5 : K45) ^ (1 : Polynomial ℚ).natDegree *
        Polynomial.aeval theta45 (1 : Polynomial ℚ)) hne = 1 := by
      apply Units.ext
      simpa only [Units.val_mk0, Units.val_one] using hval1
    rw [hu1, QuotientGroup.mk_one]
  have hδ_mul : ∀ C₁ C₂ : ClassGroup (CoordRing45 ℚ),
      δ_fun (C₁ * C₂) = δ_fun C₁ * δ_fun C₂ := by
    intro C₁ C₂
    let S := nonZeroDivisors (CoordRing45 ℚ)
    let K := FractionRing (CoordRing45 ℚ)
    let C₃ := C₁ * C₂
    let a₁ := (rep C₁).1; let b₁ := (rep C₁).2
    let a₂ := (rep C₂).1; let b₂ := (rep C₂).2
    let a₃ := (rep C₃).1; let b₃ := (rep C₃).2
    let I₁ := j45MumfordIdeal a₁ b₁; let I1m := j45MumfordIdeal a₁ (-b₁)
    let I₂ := j45MumfordIdeal a₂ b₂; let I2m := j45MumfordIdeal a₂ (-b₂)
    let I₃ := j45MumfordIdeal a₃ b₃; let I3m := j45MumfordIdeal a₃ (-b₃)
    rcases (hrep C₁).2 with ⟨U₁, hU₁_coe, hU₁_cls⟩
    rcases (hrep C₂).2 with ⟨U₂, hU₂_coe, hU₂_cls⟩
    rcases (hrep C₃).2 with ⟨U₃, hU₃_coe, hU₃_cls⟩
    have hmk1 : ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U₁ = C₁ :=
        (Additive.ofMul.injective hU₁_cls).symm
    have hmk2 : ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U₂ = C₂ :=
        (Additive.ofMul.injective hU₂_cls).symm
    have hmk3 : ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U₃ = C₃ :=
        (Additive.ofMul.injective hU₃_cls).symm
    have h1_prod : I₁ * I1m = Ideal.span {(⟨a₁, 0⟩ : CoordRing45 ℚ)} :=
      h_mum.2.2.1 a₁ b₁ (hrep C₁).1.1 (hrep C₁).1.2.2.2
    have h2_prod : I₂ * I2m = Ideal.span {(⟨a₂, 0⟩ : CoordRing45 ℚ)} :=
      h_mum.2.2.1 a₂ b₂ (hrep C₂).1.1 (hrep C₂).1.2.2.2
    have h3_prod : I₃ * I3m = Ideal.span {(⟨a₃, 0⟩ : CoordRing45 ℚ)} :=
      h_mum.2.2.1 a₃ b₃ (hrep C₃).1.1 (hrep C₃).1.2.2.2
    let x₃ : CoordRing45 ℚ := ⟨a₃, 0⟩
    have hx₃_ne : x₃ ≠ 0 := by
      intro h0
      exact (hrep C₃).1.1.ne_zero (congrArg QuadraticAlgebra.re h0)
    have hx₃_map : algebraMap (CoordRing45 ℚ) K x₃ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (CoordRing45 ℚ) K)).mpr hx₃_ne
    let U3m : (FractionalIdeal S K)ˣ :=
      Units.mkOfMulEqOne
        (I3m : FractionalIdeal S K)
        (FractionalIdeal.spanSingleton S (algebraMap (CoordRing45 ℚ) K x₃)⁻¹ *
          (I₃ : FractionalIdeal S K))
        (by
          rw [mul_left_comm, ← FractionalIdeal.coeIdeal_mul, Ideal.mul_comm I3m I₃, h3_prod,
            FractionalIdeal.coeIdeal_span_singleton,
            FractionalIdeal.spanSingleton_mul_spanSingleton,
            inv_mul_cancel₀ hx₃_map, FractionalIdeal.spanSingleton_one])
    have hmk3_inv : ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U3m = C₃⁻¹ := by
      have hcoe3 : ((U₃ * U3m : (FractionalIdeal S K)ˣ) : FractionalIdeal S K) =
          ((I₃ * I3m : Ideal (CoordRing45 ℚ)) : FractionalIdeal S K) := by
        rw [Units.val_mul, hU₃_coe, FractionalIdeal.coeIdeal_mul]
        rfl
      have hprod1 : ClassGroup.mk (FractionRing (CoordRing45 ℚ)) (U₃ * U3m) = 1 :=
        (ClassGroup.mk_eq_one_of_coe_ideal hcoe3).mpr ⟨x₃, hx₃_ne,
          h3_prod⟩
      rw [map_mul, hmk3] at hprod1
      exact (eq_inv_of_mul_eq_one_right hprod1)
    have hcoe_all : ((U₁ * U₂ * U3m : (FractionalIdeal S K)ˣ) : FractionalIdeal S K) =
        ((I₁ * I₂ * I3m : Ideal (CoordRing45 ℚ)) : FractionalIdeal S K) := by
      rw [Units.val_mul, Units.val_mul, hU₁_coe, hU₂_coe,
        FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_mul]
      rfl
    have hmk_all : ClassGroup.mk (FractionRing (CoordRing45 ℚ)) (U₁ * U₂ * U3m) = 1 := by
      rw [map_mul, map_mul, hmk1, hmk2, hmk3_inv]
      exact mul_inv_cancel C₃
    rcases (ClassGroup.mk_eq_one_of_coe_ideal hcoe_all).mp hmk_all
        with ⟨z, hz_ne, hprod⟩
    have ha_mem : (⟨a₁, 0⟩ : CoordRing45 ℚ) * ⟨a₂, 0⟩ * ⟨a₃, 0⟩ ∈ Ideal.span {z} := by
      rw [← hprod]
      exact Ideal.mul_mem_mul
        (Ideal.mul_mem_mul
          (Ideal.subset_span (Set.mem_insert _ _))
          (Ideal.subset_span (Set.mem_insert _ _)))
        (Ideal.subset_span (Set.mem_insert _ _))
    rcases Ideal.mem_span_singleton.mp ha_mem with ⟨w, hw⟩
    have hz_ev : Polynomial.aeval theta45 z.re ≠ 0 := by
      intro h0
      have hev := congrArg evalTheta hw
      simp only [map_mul] at hev
      have hzero : evalTheta z = 0 := h0
      rw [hzero, zero_mul] at hev
      have hne1 := h_red_aeval_ne a₁ (hrep C₁).1.1 (hrep C₁).1.2.1
      have hne2 := h_red_aeval_ne a₂ (hrep C₂).1.1 (hrep C₂).1.2.1
      have hne3 := h_red_aeval_ne a₃ (hrep C₃).1.1 (hrep C₃).1.2.1
      exact mul_ne_zero (mul_ne_zero hne1 hne2) hne3 hev
    have hprod_conj : I1m * I2m * I₃ = Ideal.span {σ z} := by
      have hmap := congrArg (Ideal.map σ) hprod
      simp only [Ideal.map_mul, Ideal.map_span, Set.image_singleton,
        I₁, I₂, I3m, hσ_ideal, neg_neg] at hmap
      exact hmap
    have hmul_ideals :
        (I₁ * I₂ * I3m) * (I1m * I2m * I₃) =
        ((I₁ * I1m) * (I₂ * I2m)) * (I₃ * I3m) := by
      calc
        (I₁ * I₂ * I3m) * (I1m * I2m * I₃)
            = (I₁ * I₂) * (I3m * (I1m * I2m * I₃)) := Ideal.mul_assoc
        _ = (I₁ * I₂) * ((I1m * I2m) * (I3m * I₃)) := by
              rw [Ideal.mul_comm I3m (I1m * I2m * I₃),
                show (I1m * I2m * I₃) * I3m = (I1m * I2m) * (I₃ * I3m) from Ideal.mul_assoc,
                Ideal.mul_comm I₃ I3m]
        _ = ((I₁ * I₂) * (I1m * I2m)) * (I₃ * I3m) := by
              rw [show (I₁ * I₂) * ((I1m * I2m) * (I3m * I₃)) =
                  ((I₁ * I₂) * (I1m * I2m)) * (I3m * I₃) from Ideal.mul_assoc.symm,
                Ideal.mul_comm I3m I₃]
        _ = (I₁ * (I₂ * (I1m * I2m))) * (I₃ * I3m) := by
              rw [show (I₁ * I₂) * (I1m * I2m) = I₁ * (I₂ * (I1m * I2m)) from Ideal.mul_assoc]
        _ = (I₁ * (I1m * (I₂ * I2m))) * (I₃ * I3m) := by
              rw [show I₂ * (I1m * I2m) = (I₂ * I1m) * I2m from Ideal.mul_assoc.symm,
                Ideal.mul_comm I₂ I1m,
                show (I1m * I₂) * I2m = I1m * (I₂ * I2m) from Ideal.mul_assoc]
        _ = ((I₁ * I1m) * (I₂ * I2m)) * (I₃ * I3m) := by
              rw [show I₁ * (I1m * (I₂ * I2m)) = (I₁ * I1m) * (I₂ * I2m) from Ideal.mul_assoc.symm]
    have hspan_eq :
        Ideal.span {(⟨a₁ * a₂ * a₃, 0⟩ : CoordRing45 ℚ)} =
        Ideal.span {(⟨QuadraticAlgebra.norm z, 0⟩ : CoordRing45 ℚ)} := by
      have h1 : ((I₁ * I1m) * (I₂ * I2m)) * (I₃ * I3m) =
          Ideal.span {z} * Ideal.span {σ z} := by
        rw [← hmul_ideals, hprod, hprod_conj]
      rw [h1_prod, h2_prod, h3_prod,
        Ideal.span_singleton_mul_span_singleton,
        Ideal.span_singleton_mul_span_singleton,
        Ideal.span_singleton_mul_span_singleton,
        hσ_mul z] at h1
      have ha_prod : (⟨a₁, 0⟩ : CoordRing45 ℚ) * ⟨a₂, 0⟩ * ⟨a₃, 0⟩ = ⟨a₁ * a₂ * a₃, 0⟩ := by
        apply QuadraticAlgebra.ext <;> simp
      rwa [ha_prod] at h1
    let M : Polynomial ℚ := a₁ * a₂ * a₃
    have hM_mon : M.Monic := ((hrep C₁).1.1.mul (hrep C₂).1.1).mul (hrep C₃).1.1
    rcases hnorm_sq z hz_ev with ⟨hg_ne, t, ht_ne, ht_sq⟩
    have hM_eq : M = Polynomial.C (QuadraticAlgebra.norm z).leadingCoeff⁻¹ *
        QuadraticAlgebra.norm z :=
      hspan_monic_eq M (QuadraticAlgebra.norm z) hM_mon hg_ne hspan_eq
    have hM_sq : (-5 : K45) ^ M.natDegree * Polynomial.aeval theta45 M = t ^ 2 := by
      rw [hM_eq]; exact ht_sq
    have hM_deg : M.natDegree = a₁.natDegree + a₂.natDegree + a₃.natDegree := by
      rw [show M = (a₁ * a₂) * a₃ from rfl,
        Polynomial.Monic.natDegree_mul ((hrep C₁).1.1.mul (hrep C₂).1.1) (hrep C₃).1.1,
        Polynomial.Monic.natDegree_mul (hrep C₁).1.1 (hrep C₂).1.1]
    have hprod_sq :
        ((-5 : K45) ^ a₁.natDegree * Polynomial.aeval theta45 a₁) *
        ((-5 : K45) ^ a₂.natDegree * Polynomial.aeval theta45 a₂) *
        ((-5 : K45) ^ a₃.natDegree * Polynomial.aeval theta45 a₃) = t ^ 2 := by
      rw [hM_deg, show M = a₁ * a₂ * a₃ from rfl, map_mul, map_mul, pow_add, pow_add] at hM_sq
      calc
        ((-5 : K45) ^ a₁.natDegree * Polynomial.aeval theta45 a₁) *
          ((-5 : K45) ^ a₂.natDegree * Polynomial.aeval theta45 a₂) *
          ((-5 : K45) ^ a₃.natDegree * Polynomial.aeval theta45 a₃)
            = (-5 : K45) ^ a₁.natDegree * (-5 : K45) ^ a₂.natDegree * (-5 : K45) ^ a₃.natDegree *
                (Polynomial.aeval theta45 a₁ * Polynomial.aeval theta45 a₂ *
                  Polynomial.aeval theta45 a₃) := by ring
        _ = t ^ 2 := hM_sq
    let u₁ : K45ˣ := Units.mk0 ((-5 : K45) ^ a₁.natDegree *
        Polynomial.aeval theta45 a₁) (hrep_ne C₁)
    let u₂ : K45ˣ := Units.mk0 ((-5 : K45) ^ a₂.natDegree *
        Polynomial.aeval theta45 a₂) (hrep_ne C₂)
    let u₃ : K45ˣ := Units.mk0 ((-5 : K45) ^ a₃.natDegree *
        Polynomial.aeval theta45 a₃) (hrep_ne C₃)
    let v : K45ˣ := Units.mk0 t ht_ne
    have hu : u₁ * u₂ * u₃ = v ^ 2 := by
      apply Units.ext
      rw [sq, Units.val_mul, Units.val_mul, Units.val_mul,
        Units.val_mk0, Units.val_mk0, Units.val_mk0, Units.val_mk0, ← sq]
      exact hprod_sq
    change (QuotientGroup.mk u₃ : K45ˣ ⧸ (powMonoidHom 2 : K45ˣ →* K45ˣ).range) =
      QuotientGroup.mk u₁ * QuotientGroup.mk u₂
    rw [← QuotientGroup.mk_mul, eq_comm, QuotientGroup.eq, MonoidHom.mem_range]
    refine ⟨(u₁ * u₂)⁻¹ * v, ?_⟩
    rw [powMonoidHom_apply, mul_pow, ← hu, sq ((u₁ * u₂)⁻¹),
      mul_assoc ((u₁ * u₂)⁻¹) ((u₁ * u₂)⁻¹) ((u₁ * u₂) * u₃),
      ← mul_assoc ((u₁ * u₂)⁻¹) (u₁ * u₂) u₃, inv_mul_cancel, one_mul]
  let δ : ClassGroup (CoordRing45 ℚ) →*
      K45ˣ ⧸ (powMonoidHom 2 : K45ˣ →* K45ˣ).range :=
    { toFun := δ_fun
      map_one' := hδ_one
      map_mul' := hδ_mul }
  have hδ_pt : ∀ (x : ℚ) (hy : (5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval x)
      (hs : 2 * (5 : ℚ) ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval x ≠ 0),
      ∃ hne : (5 : K45) * ((x : K45) - theta45) ≠ 0,
        δ (Additive.toMul (j45Point x 5 hy hs)) =
          QuotientGroup.mk (Units.mk0 ((5 : K45) * ((x : K45) - theta45)) hne) := by
    intro x hy hs
    let a : Polynomial ℚ := Polynomial.X - Polynomial.C x
    let b : Polynomial ℚ := Polynomial.C 5
    have hred : IsReducedMumford45 a b := by
      refine ⟨Polynomial.monic_X_sub_C x, ?_, ?_, ?_⟩
      · rw [show a = Polynomial.X - Polynomial.C x from rfl, Polynomial.natDegree_X_sub_C]
        omega
      · rw [show b = Polynomial.C (5 : ℚ) from rfl, show a = Polynomial.X - Polynomial.C x from rfl,
          Polynomial.degree_C (by norm_num), Polynomial.degree_X_sub_C]
        exact WithBot.coe_lt_coe.mpr (by norm_num)
      · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_C, ← hy, sub_self]
    have hcls : j45ClassOfIdeal (j45Point x 5 hy hs) (j45MumfordIdeal a b) :=
      ⟨j45PointUnit x 5 hy hs, rfl, rfl⟩
    rcases hδ_eval (j45Point x 5 hy hs) a b hred hcls with ⟨hne₁, hδ₁⟩
    have hval : (-5 : K45) ^ a.natDegree * Polynomial.aeval theta45 a =
        (5 : K45) * ((x : K45) - theta45) := by
      simp only [a, Polynomial.natDegree_X_sub_C, pow_one, map_sub, Polynomial.aeval_X,
        Polynomial.aeval_C, eq_ratCast]
      ring
    rcases hmk0_eq _ _ hval hne₁ with ⟨hne, hq⟩
    exact ⟨hne, hδ₁.trans hq⟩
  have hδ_basis : ∀ i : Fin 4,
      let x : ℚ := (![-2, -1, 0, 1] : Fin 4 → ℚ) i
      ∃ hne : (5 : K45) * ((x : K45) - theta45) ≠ 0,
        δ (Additive.toMul (j45Basis i)) =
          QuotientGroup.mk
            (Units.mk0 ((5 : K45) * ((x : K45) - theta45)) hne) := by
    intro i
    fin_cases i
    · exact hδ_pt (-2) _ _
    · exact hδ_pt (-1) _ _
    · exact hδ_pt 0 _ _
    · exact hδ_pt 1 _ _
  exact ⟨δ, hδ_eval, hδ_basis⟩

end SingmastersConjecture
