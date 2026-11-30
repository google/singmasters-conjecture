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
public import SingmastersConjecture.FourFive.Jacobian.LocDefs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.ScalePrimEquiv
public import SingmastersConjecture.FourFive.Jacobian.Kummer.BadPrimes.Mod29Nullstellensatz
public import SingmastersConjecture.FourFive.Jacobian.Kummer.BadPrimes.Mod1009Nullstellensatz
public import SingmastersConjecture.FourFive.Jacobian.Kummer.BadPrimes.NonintNewton
public import SingmastersConjecture.FourFive.Jacobian.Kummer.BadPrimes.DoubleRoot
public import SingmastersConjecture.FourFive.Jacobian.Kummer.BadPrimes.SimpleAndDegLeOne

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 2000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_kummer_bad_primes_29_1009 (a b : Polynomial ℚ)
    (hred : IsReducedMumford45 a b) :
    let k := rkummerScaleInt45 (rkummerRat45 a b)
    ¬ (29 ∣ rkummerGcd45 (rkummerDelta45 k)) ∧
    ¬ (1009 ∣ rkummerGcd45 (rkummerDelta45 k)) :=
by
  intro k
  set v : Fin 4 → ℚ := rkummerRat45 a b
  have hk_def : k = rkummerScaleInt45 v := rfl
  have hdeg_le : a.natDegree ≤ 2 := hred.2.1
  have hv_ne : v ≠ 0 := by
    intro hv0
    interval_cases hdeg : a.natDegree
    · have h3 := congrFun hv0 3
      simp [v, rkummerRat45, hdeg] at h3
    · have h1 := congrFun hv0 1
      simp [v, rkummerRat45, hdeg] at h1
    · have h0 := congrFun hv0 0
      simp [v, rkummerRat45, hdeg] at h0
  rcases j45_kummer_scale_prim_equiv.1 v hv_ne with ⟨hprim, α, _, hα_eq⟩
  have hprim_k : IsPrimTuple45 k := by simpa [hk_def] using hprim
  have hv_quartic : rkummerQuarticR45 v = 0 := by
    interval_cases hdeg : a.natDegree
    · have hv : v = ![0, 0, 0, 1] := by simp [v, rkummerRat45, hdeg]
      rw [hv]
      simp [rkummerQuarticR45]
    · have hv : v = ![0, 1, -a.coeff 0, (-a.coeff 0) ^ 2] := by
        simp [v, rkummerRat45, hdeg]
      rw [hv]
      simp [rkummerQuarticR45]
      ring
    · let s₁ : ℚ := -a.coeff 1
      let s₂ : ℚ := a.coeff 0
      let b₁ : ℚ := b.coeff 1
      let b₀ : ℚ := b.coeff 0
      have ha_eq : a = Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ := by
        ext m
        rcases lt_trichotomy m 2 with hm2 | rfl | hm2
        · interval_cases m <;> simp [s₁, s₂]
        · have ha2 : a.coeff 2 = 1 := by
            rw [← hdeg]
            exact hred.1
          rw [ha2]
          simp [s₁, s₂]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
            Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
          split_ifs <;> first | omega | ring
      have ha_deg : a.degree = (2 : ℕ) := by
        rw [Polynomial.degree_eq_natDegree hred.1.ne_zero, hdeg]
      have hb_lt : b.degree < (2 : ℕ) := ha_deg ▸ hred.2.2.1
      have hb_zero : ∀ m : ℕ, 2 ≤ m → b.coeff m = 0 :=
        (Polynomial.degree_lt_iff_coeff_zero b 2).mp hb_lt
      have hb_eq : b = Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀ := by
        ext m
        by_cases hm : m < 2
        · interval_cases m <;> simp [b₁, b₀]
        · rw [hb_zero m (by omega)]
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
            Polynomial.coeff_C]
          split_ifs <;> first | omega | ring
      let q₀ : Polynomial ℚ :=
        5 * Polynomial.X ^ 3 +
        Polynomial.C (5 * s₁) * Polynomial.X ^ 2 +
        Polynomial.C (5 * s₁ ^ 2 - 5 * s₂ - 25) * Polynomial.X +
        Polynomial.C (5 * s₁ ^ 3 - 10 * s₁ * s₂ - 25 * s₁ - b₁ ^ 2)
      let R₁ : ℚ :=
        (5 * s₁ ^ 4 - 15 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ + 20) -
          s₁ * b₁ ^ 2 - 2 * b₁ * b₀
      let R₀ : ℚ :=
        (-5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25) +
          s₂ * b₁ ^ 2 - b₀ ^ 2
      have hpoly : curvePoly45 ℚ - b ^ 2 - a * q₀ = Polynomial.C R₁ * Polynomial.X +
          Polynomial.C R₀ := by
        rw [ha_eq, hb_eq]
        simp only [curvePoly45, polyF45, q₀, R₁, R₀, map_add, map_sub, map_mul, map_pow,
          map_neg, map_ofNat]
        ring
      have hdvd_rem : a ∣ Polynomial.C R₁ * Polynomial.X + Polynomial.C R₀ := by
        rw [← hpoly]
        exact dvd_sub hred.2.2.2 (dvd_mul_right a q₀)
      have hrem_lt : (Polynomial.C R₁ * Polynomial.X + Polynomial.C R₀).degree < a.degree := by
        rw [ha_deg, Polynomial.degree_lt_iff_coeff_zero]
        intro m hm
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          Polynomial.coeff_C]
        split_ifs <;> first | omega | ring
      have hrem0 : Polynomial.C R₁ * Polynomial.X + Polynomial.C R₀ = 0 :=
        Polynomial.eq_zero_of_dvd_of_degree_lt hdvd_rem hrem_lt
      have hR1 : R₁ = 0 := by
        have := congrArg (fun p : Polynomial ℚ => p.coeff 1) hrem0
        simpa using this
      have hR0 : R₀ = 0 := by
        have := congrArg (fun p : Polynomial ℚ => p.coeff 0) hrem0
        simpa using this
      have hv : v = ![1, s₁, s₂, (1 / 5 : ℚ) * b₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)] := by
        simp [v, rkummerRat45, hdeg, s₁, s₂, b₁]
      rw [hv]
      have hq25 : 25 * rkummerQuarticR45 ![1, s₁, s₂, (1 / 5 : ℚ) * b₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ -
          5)] =
          R₁ ^ 2 + 4 * b₁ * b₀ * R₁ - 4 * b₁ ^ 2 * R₀ := by
        simp [rkummerQuarticR45, R₁, R₀]
        ring
      rw [hR1, hR0] at hq25
      linarith
  have hkq : rkummerQuartic45 k = 0 := by
    have hhom : ∀ (t : ℚ) (u : Fin 4 → ℚ),
        rkummerQuarticR45 (fun i => t * u i) = t ^ 4 * rkummerQuarticR45 u := fun t u => by
      simp only [rkummerQuarticR45]
      ring
    have hcast : ((rkummerQuartic45 k : ℤ) : ℚ) =
        rkummerQuarticR45 (fun i => (k i : ℚ)) := by
      simp only [rkummerQuartic45, rkummerQuarticR45]
      push_cast
      rfl
    have hfun : (fun i : Fin 4 => (k i : ℚ)) = fun i => α * v i := funext fun i => by
      simpa [hk_def] using hα_eq i
    have hzero : ((rkummerQuartic45 k : ℤ) : ℚ) = ((0 : ℤ) : ℚ) := by
      rw [hcast, hfun, hhom, hv_quartic, mul_zero, Int.cast_zero]
    exact Int.cast_injective hzero
  have hdvd_delta : ∀ (m : ℕ), m ∣ rkummerGcd45 (rkummerDelta45 k) →
      ∀ i : Fin 4, (m : ℤ) ∣ rkummerDelta45 k i := by
    intro m hm i
    apply Int.ofNat_dvd_left.mpr
    fin_cases i
    · exact dvd_trans hm (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
    · exact dvd_trans hm (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    · exact dvd_trans hm (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    · exact dvd_trans hm (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  have hshift29 : ∃ P : Polynomial ℤ,
      (curvePoly45 ℤ).comp (Polynomial.C 4 + Polynomial.C (29 : ℤ) * Polynomial.X) =
        Polynomial.C ((125 : ℤ) * 29) + Polynomial.C ((29 : ℤ) ^ 2) * P := by
    refine ⟨121945 * Polynomial.X ^ 5 + 84100 * Polynomial.X ^ 4 +
      22475 * Polynomial.X ^ 3 + 2900 * Polynomial.X ^ 2 + 180 * Polynomial.X, ?_⟩
    simp only [curvePoly45, polyF45, Polynomial.add_comp, Polynomial.sub_comp,
      Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.ofNat_comp, map_mul, map_pow, map_ofNat, Nat.cast_ofNat]
    ring
  have hshift1009 : ∃ P : Polynomial ℤ,
      (curvePoly45 ℤ).comp (Polynomial.C 830 + Polynomial.C (1009 : ℤ) * Polynomial.X) =
        Polynomial.C ((164 : ℤ) * 1009) + Polynomial.C ((1009 : ℤ) ^ 2) * P := by
    refine ⟨5136218645 * Polynomial.X ^ 5 + 21125180750 * Polynomial.X ^ 4 +
      34754979775 * Polynomial.X ^ 3 + 28589287750 * Polynomial.X ^ 2 +
      11758700280 * Polynomial.X + 1934527829, ?_⟩
    simp only [curvePoly45, polyF45, Polynomial.add_comp, Polynomial.sub_comp,
      Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.ofNat_comp, map_mul, map_pow, map_ofNat, Nat.cast_ofNat]
    ring
  have h16_29 : ((4 : ℤ) : ZMod 29) ^ 2 = (16 : ZMod 29) := by decide
  have h4_29 : ((4 : ℤ) : ZMod 29) = (4 : ZMod 29) := by decide
  have h8_29 : 2 * ((4 : ℤ) : ZMod 29) = (8 : ZMod 29) := by decide
  have h762_1009 : ((830 : ℤ) : ZMod 1009) ^ 2 = (762 : ZMod 1009) := by decide
  have h830_1009 : ((830 : ℤ) : ZMod 1009) = (830 : ZMod 1009) := by decide
  have h651_1009 : 2 * ((830 : ℤ) : ZMod 1009) = (651 : ZMod 1009) := by decide
  have hc_1009 : (830 : ZMod 1009) * 651 = 2 * 762 := by decide
  constructor
  · intro h29_gcd
    have : Fact (Nat.Prime 29) := ⟨by norm_num⟩
    have hdelta : ∀ i : Fin 4, (29 : ℤ) ∣ rkummerDelta45 k i := hdvd_delta 29 h29_gcd
    have hkq_z : rkummerQuarticR45 (fun i => (k i : ZMod 29)) = 0 := by
      have hcast : rkummerQuarticR45 (fun i => (k i : ZMod 29)) =
          ((rkummerQuartic45 k : ℤ) : ZMod 29) := by
        simp only [rkummerQuarticR45, rkummerQuartic45]
        push_cast
        rfl
      rw [hcast, hkq, Int.cast_zero]
    have hdelta_z : ∀ i : Fin 4, rkummerDeltaR45 (fun j => (k j : ZMod 29)) i = 0 := by
      intro i
      have hd_dvd : ((rkummerDelta45 k i : ℤ) : ZMod 29) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).mpr (hdelta i)
      have hcast : rkummerDeltaR45 (fun j => (k j : ZMod 29)) i =
          ((rkummerDelta45 k i : ℤ) : ZMod 29) := by
        fin_cases i
        · simp only [rkummerDeltaR45, rkummerDelta45, rkummerDelta1R45, rkummerDelta1_45]
          push_cast; rfl
        · simp only [rkummerDeltaR45, rkummerDelta45, rkummerDelta2R45, rkummerDelta2_45]
          push_cast; rfl
        · simp only [rkummerDeltaR45, rkummerDelta45, rkummerDelta3R45, rkummerDelta3_45]
          push_cast; rfl
        · simp only [rkummerDeltaR45, rkummerDelta45, rkummerDelta4R45, rkummerDelta4_45]
          push_cast; rfl
      rw [hcast, hd_dvd]
    have hlin29 : 16 * (k 0 : ZMod 29) - 4 * (k 1 : ZMod 29) + (k 2 : ZMod 29) = 0 :=
      j45_kummer_mod29_nullstellensatz.1 (fun i => (k i : ZMod 29)) hkq_z hdelta_z
    have hlin : ((4 : ℤ) : ZMod 29) ^ 2 * (k 0 : ZMod 29) -
        ((4 : ℤ) : ZMod 29) * (k 1 : ZMod 29) + (k 2 : ZMod 29) = 0 := by
      rw [h16_29, h4_29]
      exact hlin29
    by_cases hdeg1 : a.natDegree ≤ 1
    · exact j45_kummer_bad_prime_simple_and_deg_le_one 29 (by norm_num) (by norm_num)
        4 125 (by norm_num) hshift29 a b hred hprim_k hdelta hlin (Or.inl hdeg1)
    · have hdeg2 : a.natDegree = 2 := by omega
      by_cases hk0 : (29 : ℤ) ∣ k 0
      · exact j45_kummer_bad_prime_nonint_newton 29 (by norm_num) (by norm_num)
          4 125 (by norm_num) hshift29 a b hred hdeg2 hprim_k hkq hk0 hdelta hlin
      · by_cases hsimp : 2 * ((4 : ℤ) : ZMod 29) * (k 0 : ZMod 29) - (k 1 : ZMod 29) ≠ 0
        · exact j45_kummer_bad_prime_simple_and_deg_le_one 29 (by norm_num) (by norm_num)
            4 125 (by norm_num) hshift29 a b hred hprim_k hdelta hlin
            (Or.inr ⟨hdeg2, hk0, hsimp⟩)
        · push Not at hsimp
          have hk0_z : (k 0 : ZMod 29) ≠ 0 :=
            fun h0 => hk0 ((ZMod.intCast_zmod_eq_zero_iff_dvd (k 0) 29).mp h0)
          have hk1_eq : (k 1 : ZMod 29) = 8 * (k 0 : ZMod 29) := by
            rw [h8_29] at hsimp
            exact (sub_eq_zero.mp hsimp).symm
          have hk2_eq : (k 2 : ZMod 29) = 16 * (k 0 : ZMod 29) := by
            rw [hk1_eq] at hlin29
            linear_combination hlin29
          set t : ZMod 29 := (k 3 : ZMod 29) * (k 0 : ZMod 29)⁻¹
          have hk3_eq : (k 3 : ZMod 29) = t * (k 0 : ZMod 29) := by
            dsimp only [t]
            rw [mul_assoc, inv_mul_cancel₀ hk0_z, mul_one]
          have hvec : (fun i => (k i : ZMod 29)) = fun i => (k 0 : ZMod 29) * ![1, 8, 16, t] i := by
            ext i
            fin_cases i
            · simp
            · simp [hk1_eq, mul_comm]
            · simp [hk2_eq, mul_comm]
            · simp [hk3_eq, mul_comm]
          have hd1_hom : rkummerDelta1R45 (fun i => (k i : ZMod 29)) =
              (k 0 : ZMod 29) ^ 4 * rkummerDelta1R45 ![1, 8, 16, t] := by
            rw [hvec]
            dsimp only [rkummerDelta1R45]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            ring
          have hd1_0 : rkummerDelta1R45 (fun i => (k i : ZMod 29)) = 0 := by
            simpa [rkummerDeltaR45] using hdelta_z 0
          rw [hd1_0] at hd1_hom
          have hdt : rkummerDelta1R45 ![1, 8, 16, t] = 0 :=
            (mul_eq_zero.mp hd1_hom.symm).resolve_left (pow_ne_zero 4 hk0_z)
          have ht4 : t = 4 := j45_kummer_mod29_nullstellensatz.2 t hdt
          have hk3_4 : (k 3 : ZMod 29) = 4 * (k 0 : ZMod 29) := by
            rw [hk3_eq, ht4, mul_comm]
          exact j45_kummer_bad_prime_double_root.1 a b hred hdeg2 hk0_z hk1_eq hk2_eq hk3_4
  · intro h1009_gcd
    have : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
    have hdelta : ∀ i : Fin 4, (1009 : ℤ) ∣ rkummerDelta45 k i := hdvd_delta 1009 h1009_gcd
    have hkq_z : rkummerQuarticR45 (fun i => (k i : ZMod 1009)) = 0 := by
      have hcast : rkummerQuarticR45 (fun i => (k i : ZMod 1009)) =
          ((rkummerQuartic45 k : ℤ) : ZMod 1009) := by
        simp only [rkummerQuarticR45, rkummerQuartic45]
        push_cast
        rfl
      rw [hcast, hkq, Int.cast_zero]
    have hdelta_z : ∀ i : Fin 4, rkummerDeltaR45 (fun j => (k j : ZMod 1009)) i = 0 := by
      intro i
      have hd_dvd : ((rkummerDelta45 k i : ℤ) : ZMod 1009) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 1009).mpr (hdelta i)
      have hcast : rkummerDeltaR45 (fun j => (k j : ZMod 1009)) i =
          ((rkummerDelta45 k i : ℤ) : ZMod 1009) := by
        fin_cases i
        · simp only [rkummerDeltaR45, rkummerDelta45, rkummerDelta1R45, rkummerDelta1_45]
          push_cast; rfl
        · simp only [rkummerDeltaR45, rkummerDelta45, rkummerDelta2R45, rkummerDelta2_45]
          push_cast; rfl
        · simp only [rkummerDeltaR45, rkummerDelta45, rkummerDelta3R45, rkummerDelta3_45]
          push_cast; rfl
        · simp only [rkummerDeltaR45, rkummerDelta45, rkummerDelta4R45, rkummerDelta4_45]
          push_cast; rfl
      rw [hcast, hd_dvd]
    have hlin1009 : 762 * (k 0 : ZMod 1009) - 830 * (k 1 : ZMod 1009) + (k 2 : ZMod 1009) = 0 :=
      j45_kummer_mod1009_nullstellensatz.1 (fun i => (k i : ZMod 1009)) hkq_z hdelta_z
    have hlin : ((830 : ℤ) : ZMod 1009) ^ 2 * (k 0 : ZMod 1009) -
        ((830 : ℤ) : ZMod 1009) * (k 1 : ZMod 1009) + (k 2 : ZMod 1009) = 0 := by
      rw [h762_1009, h830_1009]
      exact hlin1009
    by_cases hdeg1 : a.natDegree ≤ 1
    · exact j45_kummer_bad_prime_simple_and_deg_le_one 1009 (by norm_num) (by norm_num)
        830 164 (by norm_num) hshift1009 a b hred hprim_k hdelta hlin (Or.inl hdeg1)
    · have hdeg2 : a.natDegree = 2 := by omega
      by_cases hk0 : (1009 : ℤ) ∣ k 0
      · exact j45_kummer_bad_prime_nonint_newton 1009 (by norm_num) (by norm_num)
          830 164 (by norm_num) hshift1009 a b hred hdeg2 hprim_k hkq hk0 hdelta hlin
      · by_cases hsimp : 2 * ((830 : ℤ) : ZMod 1009) * (k 0 : ZMod 1009) - (k 1 : ZMod 1009) ≠ 0
        · exact j45_kummer_bad_prime_simple_and_deg_le_one 1009 (by norm_num) (by norm_num)
            830 164 (by norm_num) hshift1009 a b hred hprim_k hdelta hlin
            (Or.inr ⟨hdeg2, hk0, hsimp⟩)
        · push Not at hsimp
          have hk0_z : (k 0 : ZMod 1009) ≠ 0 :=
            fun h0 => hk0 ((ZMod.intCast_zmod_eq_zero_iff_dvd (k 0) 1009).mp h0)
          have hk1_eq : (k 1 : ZMod 1009) = 651 * (k 0 : ZMod 1009) := by
            rw [h651_1009] at hsimp
            exact (sub_eq_zero.mp hsimp).symm
          have hk2_eq : (k 2 : ZMod 1009) = 762 * (k 0 : ZMod 1009) := by
            rw [hk1_eq, ← mul_assoc, hc_1009] at hlin1009
            rw [show (762 : ZMod 1009) * (k 0 : ZMod 1009) -
                (2 * 762 : ZMod 1009) * (k 0 : ZMod 1009) + (k 2 : ZMod 1009) =
                (k 2 : ZMod 1009) - 762 * (k 0 : ZMod 1009) by ring] at hlin1009
            exact sub_eq_zero.mp hlin1009
          set t : ZMod 1009 := (k 3 : ZMod 1009) * (k 0 : ZMod 1009)⁻¹
          have hk3_eq : (k 3 : ZMod 1009) = t * (k 0 : ZMod 1009) := by
            dsimp only [t]
            rw [mul_assoc, inv_mul_cancel₀ hk0_z, mul_one]
          have hvec : (fun i => (k i : ZMod 1009)) =
              fun i => (k 0 : ZMod 1009) * ![1, 651, 762, t] i := by
            ext i
            fin_cases i
            · simp
            · simp [hk1_eq, mul_comm]
            · simp [hk2_eq, mul_comm]
            · simp [hk3_eq, mul_comm]
          have hd1_hom : rkummerDelta1R45 (fun i => (k i : ZMod 1009)) =
              (k 0 : ZMod 1009) ^ 4 * rkummerDelta1R45 ![1, 651, 762, t] := by
            rw [hvec]
            dsimp only [rkummerDelta1R45]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            ring
          have hd4_hom : rkummerDelta4R45 (fun i => (k i : ZMod 1009)) =
              (k 0 : ZMod 1009) ^ 4 * rkummerDelta4R45 ![1, 651, 762, t] := by
            rw [hvec]
            dsimp only [rkummerDelta4R45]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            ring
          have hd1_0 : rkummerDelta1R45 (fun i => (k i : ZMod 1009)) = 0 := by
            simpa [rkummerDeltaR45] using hdelta_z 0
          have hd4_0 : rkummerDelta4R45 (fun i => (k i : ZMod 1009)) = 0 := by
            simpa [rkummerDeltaR45] using hdelta_z 3
          rw [hd1_0] at hd1_hom
          rw [hd4_0] at hd4_hom
          have hdt1 : rkummerDelta1R45 ![1, 651, 762, t] = 0 :=
            (mul_eq_zero.mp hd1_hom.symm).resolve_left (pow_ne_zero 4 hk0_z)
          have hdt4 : rkummerDelta4R45 ![1, 651, 762, t] = 0 :=
            (mul_eq_zero.mp hd4_hom.symm).resolve_left (pow_ne_zero 4 hk0_z)
          have ht163 : t = 163 := j45_kummer_mod1009_nullstellensatz.2.1 t hdt1 hdt4
          have hk3_163 : (k 3 : ZMod 1009) = 163 * (k 0 : ZMod 1009) := by
            rw [hk3_eq, ht163, mul_comm]
          exact j45_kummer_bad_prime_double_root.2 a b hred hdeg2 hk0_z hk1_eq hk2_eq hk3_163
            j45_kummer_mod1009_nullstellensatz.2.2

end SingmastersConjecture
