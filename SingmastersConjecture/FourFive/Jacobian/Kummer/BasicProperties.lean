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

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 2000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_kummer_basic_properties (h_mum : J45MumfordRep ℚ) :
    let κ := rkummerMap45 h_mum
    (∀ D : J45 ℚ, IsPrimTuple45 (κ D)) ∧
    (∀ D : J45 ℚ, rkummerQuartic45 (κ D) = 0) ∧
    (∀ D : J45 ℚ, (κ D = ![0, 0, 0, 1] ∨ κ D = -![0, 0, 0, 1]) ↔ D = 0) ∧
    (∀ D₁ D₂ : J45 ℚ, (κ D₁ = κ D₂ ∨ κ D₁ = -κ D₂) → (D₁ = D₂ ∨ D₁ = -D₂)) ∧
    (∀ D : J45 ℚ, κ (-D) = κ D) ∧
    (∀ i : Fin 4,
      κ (j45Basis i) = rkummerBasisTuple45 i ∨
      κ (j45Basis i) = -rkummerBasisTuple45 i) ∧
    (∀ i j : Fin 4, i < j →
      κ (j45Basis i + j45Basis j) = rkummerPairTuple45 i j ∨
      κ (j45Basis i + j45Basis j) = -rkummerPairTuple45 i j) :=
by
  intro κ
  have hscale_prim : ∀ v : Fin 4 → ℚ, (∃ i₀ : Fin 4, v i₀ ≠ 0) →
      IsPrimTuple45 (rkummerScaleInt45 v) ∧
      ∃ c : ℚ, c ≠ 0 ∧ ∀ i : Fin 4, ((rkummerScaleInt45 v i : ℤ) : ℚ) = c * v i := by
    intro v ⟨i₀, hi₀⟩
    let L : ℕ := (v 0).den * (v 1).den * (v 2).den * (v 3).den
    let w : Fin 4 → ℤ := fun i => (v i).num * ((L / (v i).den : ℕ) : ℤ)
    let g : ℕ := rkummerGcd45 w
    have hden_pos : ∀ i : Fin 4, 0 < (v i).den := fun i => Rat.den_pos (v i)
    have hL_pos : 0 < L :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hden_pos 0) (hden_pos 1)) (hden_pos 2)) (hden_pos 3)
    have hden_dvd : ∀ i : Fin 4, (v i).den ∣ L := by
      intro i
      fin_cases i
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      · exact dvd_mul_left _ _
    have hw_rat : ∀ i : Fin 4, ((w i : ℤ) : ℚ) = (L : ℚ) * v i := by
      intro i
      have hdi : ((v i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hden_pos i).ne'
      have hmul_num : v i * ((v i).den : ℚ) = ((v i).num : ℚ) := Rat.mul_den_eq_num (v i)
      have hdiv : ((L / (v i).den : ℕ) : ℚ) * ((v i).den : ℚ) = (L : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel (hden_dvd i)
      apply mul_right_cancel₀ hdi
      calc
        ((w i : ℤ) : ℚ) * ((v i).den : ℚ)
            = ((v i).num : ℚ) * (((L / (v i).den : ℕ) : ℚ) * ((v i).den : ℚ)) := by
                dsimp only [w]; rw [Int.cast_mul, Int.cast_natCast, mul_assoc]
        _ = ((v i).num : ℚ) * (L : ℚ) := by rw [hdiv]
        _ = (v i * ((v i).den : ℚ)) * (L : ℚ) := by rw [hmul_num]
        _ = ((L : ℚ) * v i) * ((v i).den : ℚ) := by ring
    have hwi₀ : (w i₀).natAbs ≠ 0 := by
      intro h0
      have hw0 : w i₀ = 0 := Int.natAbs_eq_zero.mp h0
      have hq0 : ((w i₀ : ℤ) : ℚ) = 0 := by rw [hw0, Int.cast_zero]
      rw [hw_rat i₀] at hq0
      rcases mul_eq_zero.mp hq0 with hL0 | hv0
      · exact hL_pos.ne' (Nat.cast_eq_zero.mp hL0)
      · exact hi₀ hv0
    have hg_ne : g ≠ 0 := by
      intro hg0
      have h12 : Nat.gcd (w 0).natAbs (w 1).natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_left hg0
      have h34 : Nat.gcd (w 2).natAbs (w 3).natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_right hg0
      have h0 : (w 0).natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_left h12
      have h1 : (w 1).natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_right h12
      have h2 : (w 2).natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_left h34
      have h3 : (w 3).natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_right h34
      fin_cases i₀
      · exact hwi₀ h0
      · exact hwi₀ h1
      · exact hwi₀ h2
      · exact hwi₀ h3
    have hg_pos : 0 < g := Nat.pos_of_ne_zero hg_ne
    have hscale_eq : ∀ i : Fin 4, rkummerScaleInt45 v i = w i / (g : ℤ) := by
      intro i
      dsimp only [rkummerScaleInt45]
      rw [if_neg hg_ne]
    have hg_dvd : ∀ i : Fin 4, (g : ℤ) ∣ w i := by
      intro i
      apply Int.ofNat_dvd_left.mpr
      fin_cases i
      · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    have hg_mul : ∀ i : Fin 4, (g : ℤ) * rkummerScaleInt45 v i = w i := fun i => by
      rw [hscale_eq i]
      exact Int.mul_ediv_cancel' (hg_dvd i)
    have hnat_mul : ∀ i : Fin 4, g * (rkummerScaleInt45 v i).natAbs = (w i).natAbs := fun i => by
      calc
        g * (rkummerScaleInt45 v i).natAbs
            = (g : ℤ).natAbs * (rkummerScaleInt45 v i).natAbs := by rw [Int.natAbs_natCast]
        _ = ((g : ℤ) * rkummerScaleInt45 v i).natAbs := (Int.natAbs_mul _ _).symm
        _ = (w i).natAbs := by rw [hg_mul i]
    have hprim : IsPrimTuple45 (rkummerScaleInt45 v) := by
      dsimp only [IsPrimTuple45]
      symm
      apply Nat.mul_left_cancel hg_pos
      rw [mul_one]
      calc
        g = rkummerGcd45 w := rfl
        _ = Nat.gcd (Nat.gcd (g * (rkummerScaleInt45 v 0).natAbs) (g *
          (rkummerScaleInt45 v 1).natAbs))
              (Nat.gcd (g * (rkummerScaleInt45 v 2).natAbs) (g *
                (rkummerScaleInt45 v 3).natAbs)) := by
              simp only [rkummerGcd45, hnat_mul]
        _ = g * rkummerGcd45 (rkummerScaleInt45 v) := by
              simp only [rkummerGcd45, ← Nat.gcd_mul_left]
    refine ⟨hprim, (L : ℚ) / (g : ℚ),
      div_ne_zero (Nat.cast_ne_zero.mpr hL_pos.ne') (Nat.cast_ne_zero.mpr hg_ne), fun i => ?_⟩
    have hgq : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_ne
    have h1 : (g : ℚ) * ((rkummerScaleInt45 v i : ℤ) : ℚ) = (L : ℚ) * v i := by
      rw [← hw_rat i, ← hg_mul i]
      push_cast
      rfl
    calc
      ((rkummerScaleInt45 v i : ℤ) : ℚ)
          = (g : ℚ)⁻¹ * ((g : ℚ) * ((rkummerScaleInt45 v i : ℤ) : ℚ)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hgq, one_mul]
      _ = (g : ℚ)⁻¹ * ((L : ℚ) * v i) := by rw [h1]
      _ = ((L : ℚ) / (g : ℚ)) * v i := by ring
  have hscale_int_prim : ∀ t : Fin 4 → ℤ, IsPrimTuple45 t →
      rkummerScaleInt45 (fun i => (t i : ℚ)) = t := by
    intro t ht
    ext i
    dsimp only [rkummerScaleInt45]
    simp only [Rat.den_intCast, Rat.num_intCast, mul_one, Nat.div_self (by norm_num : 0 < 1),
      Nat.cast_one]
    change (if rkummerGcd45 t = 0 then 0 else fun j => t j / (rkummerGcd45 t : ℤ)) i = t i
    rw [show rkummerGcd45 t = 1 from ht, if_neg one_ne_zero]
    simp
  have hprim_of_one : ∀ t : Fin 4 → ℤ, (t 0 = 1 ∨ t 1 = 1 ∨ t 3 = 1) → IsPrimTuple45 t := by
    intro t ht
    simp only [IsPrimTuple45, rkummerGcd45]
    rcases ht with h | h | h <;> rw [h] <;> simp
  have hscale_of_vec4 : ∀ (x₀ x₁ x₂ x₃ : ℚ) (a b c d : ℤ),
      x₀ = (a : ℚ) → x₁ = (b : ℚ) → x₂ = (c : ℚ) → x₃ = (d : ℚ) →
      (a = 1 ∨ b = 1 ∨ d = 1) →
      rkummerScaleInt45 ![x₀, x₁, x₂, x₃] = ![a, b, c, d] := by
    intro x₀ x₁ x₂ x₃ a b c d h0 h1 h2 h3 hone
    have hv : (![x₀, x₁, x₂, x₃] : Fin 4 → ℚ) =
        fun r => ((![a, b, c, d] : Fin 4 → ℤ) r : ℚ) := by
      rw [h0, h1, h2, h3]
      ext r
      fin_cases r <;> rfl
    rw [hv]
    exact hscale_int_prim ![a, b, c, d] (hprim_of_one ![a, b, c, d] hone)
  have hmum_deg0 : ∀ a b : Polynomial ℚ, IsReducedMumford45 a b → a.natDegree = 0 →
      a = 1 ∧ b = 0 ∧ rkummerRat45 a b = ![0, 0, 0, 1] := by
    intro a b hred hdeg
    have ha : a = 1 := Polynomial.eq_one_of_monic_natDegree_zero hred.1 hdeg
    have hb_lt : b.degree < (0 : ℕ) := by
      have hb' := hred.2.2.1
      rw [ha, Polynomial.degree_one] at hb'
      exact hb'
    have hb_coeff : ∀ m : ℕ, 0 ≤ m → b.coeff m = 0 :=
      (Polynomial.degree_lt_iff_coeff_zero b 0).mp hb_lt
    have hb : b = 0 := Polynomial.ext fun m => hb_coeff m (Nat.zero_le m)
    have hk : rkummerRat45 a b = ![0, 0, 0, 1] := by
      simp only [rkummerRat45, hdeg, ↓reduceIte]
    exact ⟨ha, hb, hk⟩
  have hmum_deg1 : ∀ a b : Polynomial ℚ, IsReducedMumford45 a b → a.natDegree = 1 →
      ∃ u y₀ : ℚ, a = Polynomial.X - Polynomial.C u ∧ b = Polynomial.C y₀ ∧
        y₀ ^ 2 = (curvePoly45 ℚ).eval u ∧ rkummerRat45 a b = ![0, 1, u, u ^ 2] := by
    intro a b hred hdeg
    let u : ℚ := -a.coeff 0
    let y₀ : ℚ := b.coeff 0
    have ha_add : a = Polynomial.X + Polynomial.C (a.coeff 0) :=
      Polynomial.Monic.eq_X_add_C hred.1 hdeg
    have ha : a = Polynomial.X - Polynomial.C u := by
      rw [ha_add]
      simp only [u, map_neg, sub_neg_eq_add]
    have ha_deg : a.degree = (1 : ℕ) := by
      rw [ha]
      exact Polynomial.degree_X_sub_C u
    have hb_lt : b.degree < (1 : ℕ) := ha_deg ▸ hred.2.2.1
    have hb_zero : ∀ m : ℕ, 1 ≤ m → b.coeff m = 0 :=
      (Polynomial.degree_lt_iff_coeff_zero b 1).mp hb_lt
    have hb : b = Polynomial.C y₀ := by
      ext m
      cases m with
      | zero => simp [y₀]
      | succ k => simp [hb_zero (k + 1) (by omega)]
    have hy0 : y₀ ^ 2 = (curvePoly45 ℚ).eval u := by
      have hdvd : Polynomial.X - Polynomial.C u ∣ curvePoly45 ℚ - (Polynomial.C y₀) ^ 2 := by
        rw [← ha, ← hb]
        exact hred.2.2.2
      have hroot := Polynomial.dvd_iff_isRoot.mp hdvd
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_C] at hroot
      exact (sub_eq_zero.mp hroot).symm
    have hk : rkummerRat45 a b = ![0, 1, u, u ^ 2] := by
      simp only [rkummerRat45, hdeg, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, u]
    exact ⟨u, y₀, ha, hb, hy0, hk⟩
  have hmum_deg2 : ∀ a b : Polynomial ℚ, IsReducedMumford45 a b → a.natDegree = 2 →
      ∃ s₁ s₂ b₁ b₀ : ℚ,
        a = Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ ∧
        b = Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀ ∧
        (5 * s₁ ^ 4 - 15 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ + 20) -
          s₁ * b₁ ^ 2 - 2 * b₁ * b₀ = 0 ∧
        (-5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25) +
          s₂ * b₁ ^ 2 - b₀ ^ 2 = 0 ∧
        rkummerRat45 a b = ![1, s₁, s₂, (1 / 5 : ℚ) * b₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)] := by
    intro a b hred hdeg
    let s₁ : ℚ := -a.coeff 1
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
    have hk : rkummerRat45 a b = ![1, s₁, s₂, (1 / 5 : ℚ) * b₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)] := by
      simp only [rkummerRat45, hdeg, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
        ↓reduceIte, s₁, s₂, b₁]
    exact ⟨s₁, s₂, b₁, b₀, ha_eq, hb_eq, hR1, hR0, hk⟩
  have hk_nz_quartic : ∀ a b : Polynomial ℚ, IsReducedMumford45 a b →
      (∃ i₀ : Fin 4, rkummerRat45 a b i₀ ≠ 0) ∧ rkummerQuarticR45 (rkummerRat45 a b) = 0 := by
    intro a b hred
    have hdeg_le : a.natDegree ≤ 2 := hred.2.1
    interval_cases hdeg : a.natDegree
    · rcases hmum_deg0 a b hred hdeg with ⟨_, _, hk⟩
      rw [hk]
      refine ⟨⟨3, by simp⟩, ?_⟩
      simp [rkummerQuarticR45]
    · rcases hmum_deg1 a b hred hdeg with ⟨u, _, _, _, _, hk⟩
      rw [hk]
      refine ⟨⟨1, by simp⟩, ?_⟩
      simp [rkummerQuarticR45]
      ring
    · rcases hmum_deg2 a b hred hdeg with ⟨s₁, s₂, b₁, b₀, _, _, hR1, hR0, hk⟩
      rw [hk]
      refine ⟨⟨0, by simp⟩, ?_⟩
      let R₁ : ℚ :=
        (5 * s₁ ^ 4 - 15 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ + 20) -
          s₁ * b₁ ^ 2 - 2 * b₁ * b₀
      let R₀ : ℚ :=
        (-5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25) +
          s₂ * b₁ ^ 2 - b₀ ^ 2
      have hq25 : 25 * rkummerQuarticR45 ![1, s₁, s₂, (1 / 5 : ℚ) * b₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ -
          5)] =
          R₁ ^ 2 + 4 * b₁ * b₀ * R₁ - 4 * b₁ ^ 2 * R₀ := by
        simp [rkummerQuarticR45, R₁, R₀]
        ring
      have hR1' : R₁ = 0 := hR1
      have hR0' : R₀ = 0 := hR0
      rw [hR1', hR0'] at hq25
      linarith
  have hκ_prim : ∀ D : J45 ℚ, IsPrimTuple45 (κ D) := by
    intro D
    let p := j45MumfordPair45 h_mum D
    have hp : IsReducedMumford45 p.1 p.2 := (Classical.choose_spec (h_mum.2.2.2 D).exists).1
    exact (hscale_prim (rkummerRat45 p.1 p.2) (hk_nz_quartic p.1 p.2 hp).1).1
  have hκ_quartic : ∀ D : J45 ℚ, rkummerQuartic45 (κ D) = 0 := by
    intro D
    let p := j45MumfordPair45 h_mum D
    have hp : IsReducedMumford45 p.1 p.2 := (Classical.choose_spec (h_mum.2.2.2 D).exists).1
    have hnzq := hk_nz_quartic p.1 p.2 hp
    rcases hscale_prim (rkummerRat45 p.1 p.2) hnzq.1 with ⟨_, c, _, hc⟩
    have hhom : ∀ (t : ℚ) (u : Fin 4 → ℚ),
        rkummerQuarticR45 (fun i => t * u i) = t ^ 4 * rkummerQuarticR45 u := fun t u => by
      simp only [rkummerQuarticR45]
      ring
    have hcast : ((rkummerQuartic45 (κ D) : ℤ) : ℚ) =
        rkummerQuarticR45 (fun i => ((κ D i : ℤ) : ℚ)) := by
      simp only [rkummerQuartic45, rkummerQuarticR45]
      push_cast
      rfl
    have hfun : (fun i : Fin 4 => ((κ D i : ℤ) : ℚ)) = fun i => c * rkummerRat45 p.1 p.2 i :=
      funext hc
    have hzero : ((rkummerQuartic45 (κ D) : ℤ) : ℚ) = ((0 : ℤ) : ℚ) := by
      rw [hcast, hfun, hhom, hnzq.2, mul_zero, Int.cast_zero]
    exact Int.cast_injective hzero
  have hpair_unique : ∀ (D : J45 ℚ) (a b : Polynomial ℚ),
      IsReducedMumford45 a b → j45ClassOfIdeal D (j45MumfordIdeal a b) →
      j45MumfordPair45 h_mum D = (a, b) := by
    intro D a b hred hcls
    exact (h_mum.2.2.2 D).unique (Classical.choose_spec (h_mum.2.2.2 D).exists) ⟨hred, hcls⟩
  have hpair_eq_class : ∀ (D₁ D₂ : J45 ℚ) (I : Ideal (CoordRing45 ℚ)),
      j45ClassOfIdeal D₁ I → j45ClassOfIdeal D₂ I → D₁ = D₂ := by
    intro D₁ D₂ I ⟨U₁, hU₁, hD₁⟩ ⟨U₂, hU₂, hD₂⟩
    have hU : U₁ = U₂ := Units.ext (hU₁.trans hU₂.symm)
    rw [hD₁, hD₂, hU]
  have hred_zero : IsReducedMumford45 (1 : Polynomial ℚ) 0 := by
    refine ⟨Polynomial.monic_one, by simp, ?_, one_dvd _⟩
    rw [Polynomial.degree_zero, Polynomial.degree_one]
    exact WithBot.bot_lt_coe 0
  have hcls_zero : j45ClassOfIdeal (0 : J45 ℚ) (j45MumfordIdeal 1 0) := by
    have htop : j45MumfordIdeal (1 : Polynomial ℚ) 0 = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      have h1 : (1 : CoordRing45 ℚ) = ⟨1, 0⟩ := rfl
      rw [h1]
      exact Ideal.subset_span (Set.mem_insert _ _)
    refine ⟨1, ?_, ?_⟩
    · rw [htop, FractionalIdeal.coeIdeal_top]
      rfl
    · rw [map_one, ofMul_one]
  have hpair_zero : j45MumfordPair45 h_mum 0 = (1, 0) :=
    hpair_unique 0 1 0 hred_zero hcls_zero
  have hpair_neg : ∀ D : J45 ℚ,
      let p := j45MumfordPair45 h_mum D
      IsReducedMumford45 p.1 (-p.2) ∧
      j45ClassOfIdeal (-D) (j45MumfordIdeal p.1 (-p.2)) ∧
      j45MumfordPair45 h_mum (-D) = (p.1, -p.2) := by
    intro D
    let p := j45MumfordPair45 h_mum D
    have hp_spec := Classical.choose_spec (h_mum.2.2.2 D).exists
    have hred : IsReducedMumford45 p.1 p.2 := hp_spec.1
    rcases hp_spec.2 with ⟨U, hU_coe, hD_eq⟩
    have hred_neg : IsReducedMumford45 p.1 (-p.2) := by
      refine ⟨hred.1, hred.2.1, ?_, ?_⟩
      · rw [Polynomial.degree_neg]
        exact hred.2.2.1
      · rw [neg_sq]
        exact hred.2.2.2
    let S := nonZeroDivisors (CoordRing45 ℚ)
    let K := FractionRing (CoordRing45 ℚ)
    let xEl : CoordRing45 ℚ := ⟨p.1, 0⟩
    have hxne : xEl ≠ 0 := by
      intro h0
      exact hred.1.ne_zero (congrArg QuadraticAlgebra.re h0)
    have hxmap : algebraMap (CoordRing45 ℚ) K xEl ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hxne
    have hprod : j45MumfordIdeal p.1 p.2 * j45MumfordIdeal p.1 (-p.2) = Ideal.span {xEl} :=
      h_mum.2.2.1 p.1 p.2 hred.1 hred.2.2.2
    let Uneg : (FractionalIdeal S K)ˣ :=
      Units.mkOfMulEqOne
        (j45MumfordIdeal p.1 (-p.2) : FractionalIdeal S K)
        (FractionalIdeal.spanSingleton S (algebraMap (CoordRing45 ℚ) K xEl)⁻¹ *
          (j45MumfordIdeal p.1 p.2 : FractionalIdeal S K))
        (by
          rw [mul_left_comm, ← FractionalIdeal.coeIdeal_mul, Ideal.mul_comm, hprod,
            FractionalIdeal.coeIdeal_span_singleton,
              FractionalIdeal.spanSingleton_mul_spanSingleton,
            inv_mul_cancel₀ hxmap, FractionalIdeal.spanSingleton_one])
    have hcoe : ((U * Uneg : (FractionalIdeal S K)ˣ) : FractionalIdeal S K) =
        ((j45MumfordIdeal p.1 p.2 * j45MumfordIdeal p.1 (-p.2) : Ideal (CoordRing45 ℚ)) :
          FractionalIdeal S K) := by
      rw [Units.val_mul, FractionalIdeal.coeIdeal_mul, hU_coe]
      rfl
    have hmk1 : ClassGroup.mk (FractionRing (CoordRing45 ℚ)) (U * Uneg) = 1 :=
      (ClassGroup.mk_eq_one_of_coe_ideal hcoe).mpr ⟨xEl, hxne, hprod⟩
    have hsum0 : Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 ℚ)) Uneg) + D = 0 := by
      rw [hD_eq, ← ofMul_mul, ← map_mul, mul_comm Uneg U, hmk1, ofMul_one]
    have hcls_neg : j45ClassOfIdeal (-D) (j45MumfordIdeal p.1 (-p.2)) :=
      ⟨Uneg, rfl, (add_eq_zero_iff_eq_neg.mp hsum0).symm⟩
    exact ⟨hred_neg, hcls_neg, hpair_unique (-D) p.1 (-p.2) hred_neg hcls_neg⟩
  have hκ_neg : ∀ D : J45 ℚ, κ (-D) = κ D := by
    intro D
    dsimp only [κ, rkummerMap45]
    rw [(hpair_neg D).2.2]
    have hrat_neg : rkummerRat45 (j45MumfordPair45 h_mum D).1 (-(j45MumfordPair45 h_mum D).2) =
        rkummerRat45 (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2 := by
      simp only [rkummerRat45, Polynomial.coeff_neg, neg_sq]
    rw [hrat_neg]
  have hκ_zero : ∀ D : J45 ℚ, (κ D = ![0, 0, 0, 1] ∨ κ D = -![0, 0, 0, 1]) ↔ D = 0 := by
    intro D
    constructor
    · intro h
      have h0 : κ D 0 = 0 := by
        rcases h with h | h <;> rw [h] <;> simp
      have h1 : κ D 1 = 0 := by
        rcases h with h | h <;> rw [h] <;> simp
      let p := j45MumfordPair45 h_mum D
      have hp_spec := Classical.choose_spec (h_mum.2.2.2 D).exists
      have hred : IsReducedMumford45 p.1 p.2 := hp_spec.1
      have hcls : j45ClassOfIdeal D (j45MumfordIdeal p.1 p.2) := hp_spec.2
      rcases hscale_prim (rkummerRat45 p.1 p.2) (hk_nz_quartic p.1 p.2 hred).1 with
        ⟨_, c, hc_ne, hc⟩
      have hv0 : rkummerRat45 p.1 p.2 0 = 0 := by
        have hq : ((κ D 0 : ℤ) : ℚ) = c * rkummerRat45 p.1 p.2 0 := hc 0
        rw [h0, Int.cast_zero] at hq
        exact (mul_eq_zero.mp hq.symm).resolve_left hc_ne
      have hv1 : rkummerRat45 p.1 p.2 1 = 0 := by
        have hq : ((κ D 1 : ℤ) : ℚ) = c * rkummerRat45 p.1 p.2 1 := hc 1
        rw [h1, Int.cast_zero] at hq
        exact (mul_eq_zero.mp hq.symm).resolve_left hc_ne
      have hdeg_le : p.1.natDegree ≤ 2 := hred.2.1
      interval_cases hdeg : p.1.natDegree
      · rcases hmum_deg0 p.1 p.2 hred hdeg with ⟨ha1, hb0, _⟩
        rw [ha1, hb0] at hcls
        exact hpair_eq_class D 0 (j45MumfordIdeal 1 0) hcls hcls_zero
      · rcases hmum_deg1 p.1 p.2 hred hdeg with ⟨_, _, _, _, _, hk⟩
        rw [hk] at hv1
        norm_num at hv1
      · rcases hmum_deg2 p.1 p.2 hred hdeg with ⟨_, _, _, _, _, _, _, _, hk⟩
        rw [hk] at hv0
        norm_num at hv0
    · intro hD0
      subst hD0
      left
      dsimp only [κ, rkummerMap45]
      rw [hpair_zero]
      have hrat0 : rkummerRat45 (1 : Polynomial ℚ) 0 =
          fun i : Fin 4 => ((![0, 0, 0, 1] : Fin 4 → ℤ) i : ℚ) := by
        ext i
        simp only [rkummerRat45, Polynomial.natDegree_one, ↓reduceIte]
        fin_cases i <;> rfl
      rw [hrat0]
      exact hscale_int_prim ![0, 0, 0, 1] (hprim_of_one ![0, 0, 0, 1] (Or.inr (Or.inr rfl)))
  have hκ_fiber : ∀ D₁ D₂ : J45 ℚ, (κ D₁ = κ D₂ ∨ κ D₁ = -κ D₂) → (D₁ = D₂ ∨ D₁ = -D₂) := by
    intro D₁ D₂ hκeq
    let p₁ := j45MumfordPair45 h_mum D₁
    let p₂ := j45MumfordPair45 h_mum D₂
    have hp₁ := Classical.choose_spec (h_mum.2.2.2 D₁).exists
    have hp₂ := Classical.choose_spec (h_mum.2.2.2 D₂).exists
    have hred₁ : IsReducedMumford45 p₁.1 p₁.2 := hp₁.1
    have hred₂ : IsReducedMumford45 p₂.1 p₂.2 := hp₂.1
    have hcls₁ : j45ClassOfIdeal D₁ (j45MumfordIdeal p₁.1 p₁.2) := hp₁.2
    have hcls₂ : j45ClassOfIdeal D₂ (j45MumfordIdeal p₂.1 p₂.2) := hp₂.2
    rcases hscale_prim (rkummerRat45 p₁.1 p₁.2) (hk_nz_quartic p₁.1 p₁.2 hred₁).1 with
      ⟨_, c₁, hc₁_ne, hc₁⟩
    rcases hscale_prim (rkummerRat45 p₂.1 p₂.2) (hk_nz_quartic p₂.1 p₂.2 hred₂).1 with
      ⟨_, c₂, hc₂_ne, hc₂⟩
    have hc₁' : ∀ i : Fin 4, ((κ D₁ i : ℤ) : ℚ) = c₁ * rkummerRat45 p₁.1 p₁.2 i := hc₁
    have hc₂' : ∀ i : Fin 4, ((κ D₂ i : ℤ) : ℚ) = c₂ * rkummerRat45 p₂.1 p₂.2 i := hc₂
    have hprop : ∃ c : ℚ, c ≠ 0 ∧ ∀ i : Fin 4, rkummerRat45 p₁.1 p₁.2 i =
        c * rkummerRat45 p₂.1 p₂.2 i := by
      rcases hκeq with hpos | hneg
      · refine ⟨c₂ / c₁, div_ne_zero hc₂_ne hc₁_ne, fun i => ?_⟩
        have hq : ((κ D₁ i : ℤ) : ℚ) = ((κ D₂ i : ℤ) : ℚ) := by rw [hpos]
        rw [hc₁' i, hc₂' i] at hq
        calc
          rkummerRat45 p₁.1 p₁.2 i = c₁⁻¹ * (c₁ * rkummerRat45 p₁.1 p₁.2 i) := by
              rw [← mul_assoc, inv_mul_cancel₀ hc₁_ne, one_mul]
          _ = c₁⁻¹ * (c₂ * rkummerRat45 p₂.1 p₂.2 i) := by rw [hq]
          _ = (c₂ / c₁) * rkummerRat45 p₂.1 p₂.2 i := by ring
      · refine ⟨-c₂ / c₁, div_ne_zero (neg_ne_zero.mpr hc₂_ne) hc₁_ne, fun i => ?_⟩
        have hq : ((κ D₁ i : ℤ) : ℚ) = -((κ D₂ i : ℤ) : ℚ) := by rw [hneg]; simp
        rw [hc₁' i, hc₂' i] at hq
        calc
          rkummerRat45 p₁.1 p₁.2 i = c₁⁻¹ * (c₁ * rkummerRat45 p₁.1 p₁.2 i) := by
              rw [← mul_assoc, inv_mul_cancel₀ hc₁_ne, one_mul]
          _ = c₁⁻¹ * -(c₂ * rkummerRat45 p₂.1 p₂.2 i) := by rw [hq]
          _ = (-c₂ / c₁) * rkummerRat45 p₂.1 p₂.2 i := by ring
    rcases hprop with ⟨c, hc_ne, hvec⟩
    have hdeg1_le : p₁.1.natDegree ≤ 2 := hred₁.2.1
    have hdeg2_le : p₂.1.natDegree ≤ 2 := hred₂.2.1
    interval_cases hd1 : p₁.1.natDegree <;> interval_cases hd2 : p₂.1.natDegree
    · rcases hmum_deg0 p₁.1 p₁.2 hred₁ hd1 with ⟨ha1, hb1, _⟩
      rcases hmum_deg0 p₂.1 p₂.2 hred₂ hd2 with ⟨ha2, hb2, _⟩
      rw [ha1, hb1] at hcls₁
      rw [ha2, hb2] at hcls₂
      exact Or.inl (hpair_eq_class D₁ D₂ (j45MumfordIdeal 1 0) hcls₁ hcls₂)
    · rcases hmum_deg0 p₁.1 p₁.2 hred₁ hd1 with ⟨_, _, hk1⟩
      rcases hmum_deg1 p₂.1 p₂.2 hred₂ hd2 with ⟨_, _, _, _, _, hk2⟩
      have h1 := hvec 1
      rw [hk1, hk2] at h1
      change (0 : ℚ) = c * 1 at h1
      rw [mul_one] at h1
      exact absurd h1.symm hc_ne
    · rcases hmum_deg0 p₁.1 p₁.2 hred₁ hd1 with ⟨_, _, hk1⟩
      rcases hmum_deg2 p₂.1 p₂.2 hred₂ hd2 with ⟨_, _, _, _, _, _, _, _, hk2⟩
      have h0 := hvec 0
      rw [hk1, hk2] at h0
      change (0 : ℚ) = c * 1 at h0
      rw [mul_one] at h0
      exact absurd h0.symm hc_ne
    · rcases hmum_deg1 p₁.1 p₁.2 hred₁ hd1 with ⟨_, _, _, _, _, hk1⟩
      rcases hmum_deg0 p₂.1 p₂.2 hred₂ hd2 with ⟨_, _, hk2⟩
      have h1 := hvec 1
      rw [hk1, hk2] at h1
      change (1 : ℚ) = c * 0 at h1
      norm_num at h1
    · rcases hmum_deg1 p₁.1 p₁.2 hred₁ hd1 with ⟨u₁, y₁, ha1, hb1, hy1, hk1⟩
      rcases hmum_deg1 p₂.1 p₂.2 hred₂ hd2 with ⟨u₂, y₂, ha2, hb2, hy2, hk2⟩
      have h1 := hvec 1
      have h2 := hvec 2
      rw [hk1, hk2] at h1 h2
      change (1 : ℚ) = c * 1 at h1
      change u₁ = c * u₂ at h2
      have hc1 : c = 1 := by linarith
      rw [hc1, one_mul] at h2
      have ha_eq : p₁.1 = p₂.1 := by rw [ha1, ha2, h2]
      have hy_sq : y₁ ^ 2 = y₂ ^ 2 := by rw [hy1, hy2, h2]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with hy_eq | hy_neg
      · have hb_eq : p₁.2 = p₂.2 := by rw [hb1, hb2, hy_eq]
        rw [ha_eq, hb_eq] at hcls₁
        exact Or.inl (hpair_eq_class D₁ D₂ (j45MumfordIdeal p₂.1 p₂.2) hcls₁ hcls₂)
      · have hb_eq : p₁.2 = -p₂.2 := by rw [hb1, hb2, hy_neg, map_neg]
        rw [ha_eq, hb_eq] at hcls₁
        exact Or.inr (hpair_eq_class D₁ (-D₂) (j45MumfordIdeal p₂.1 (-p₂.2)) hcls₁ (hpair_neg
            D₂).2.1)
    · rcases hmum_deg1 p₁.1 p₁.2 hred₁ hd1 with ⟨_, _, _, _, _, hk1⟩
      rcases hmum_deg2 p₂.1 p₂.2 hred₂ hd2 with ⟨_, _, _, _, _, _, _, _, hk2⟩
      have h0 := hvec 0
      rw [hk1, hk2] at h0
      change (0 : ℚ) = c * 1 at h0
      rw [mul_one] at h0
      exact absurd h0.symm hc_ne
    · rcases hmum_deg2 p₁.1 p₁.2 hred₁ hd1 with ⟨_, _, _, _, _, _, _, _, hk1⟩
      rcases hmum_deg0 p₂.1 p₂.2 hred₂ hd2 with ⟨_, _, hk2⟩
      have h0 := hvec 0
      rw [hk1, hk2] at h0
      change (1 : ℚ) = c * 0 at h0
      norm_num at h0
    · rcases hmum_deg2 p₁.1 p₁.2 hred₁ hd1 with ⟨_, _, _, _, _, _, _, _, hk1⟩
      rcases hmum_deg1 p₂.1 p₂.2 hred₂ hd2 with ⟨_, _, _, _, _, hk2⟩
      have h0 := hvec 0
      rw [hk1, hk2] at h0
      change (1 : ℚ) = c * 0 at h0
      norm_num at h0
    · rcases hmum_deg2 p₁.1 p₁.2 hred₁ hd1 with ⟨s₁, s₂, β₁, β₀, ha1, hb1, hR1, hR0, hk1⟩
      rcases hmum_deg2 p₂.1 p₂.2 hred₂ hd2 with ⟨t₁, t₂, δ₁, δ₀, ha2, hb2, hS1, hS0, hk2⟩
      have h0 := hvec 0
      have h1 := hvec 1
      have h2 := hvec 2
      have h3 := hvec 3
      rw [hk1, hk2] at h0 h1 h2 h3
      change (1 : ℚ) = c * 1 at h0
      change s₁ = c * t₁ at h1
      change s₂ = c * t₂ at h2
      change (1 / 5 : ℚ) * β₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5) =
        c * ((1 / 5 : ℚ) * δ₁ ^ 2 - t₁ * (t₁ ^ 2 - t₂ - 5)) at h3
      have hc1 : c = 1 := by linarith
      rw [hc1, one_mul] at h1 h2 h3
      have hs1_eq : s₁ = t₁ := h1
      have hs2_eq : s₂ = t₂ := h2
      have ha_eq : p₁.1 = p₂.1 := by rw [ha1, ha2, hs1_eq, hs2_eq]
      have hβ1_sq : β₁ ^ 2 = δ₁ ^ 2 := by
        rw [hs1_eq, hs2_eq] at h3
        linarith
      by_cases hβ1_zero : β₁ = 0
      · have hδ1_zero : δ₁ = 0 := by
          rw [hβ1_zero, zero_pow (by norm_num)] at hβ1_sq
          exact eq_zero_of_pow_eq_zero hβ1_sq.symm
        have hβ0_sq : β₀ ^ 2 = δ₀ ^ 2 := by
          rw [hs1_eq, hs2_eq, hβ1_zero] at hR0
          rw [hδ1_zero] at hS0
          linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hβ0_sq with hβ0_eq | hβ0_neg
        · have hb_eq : p₁.2 = p₂.2 := by rw [hb1, hb2, hβ1_zero, hδ1_zero, hβ0_eq]
          rw [ha_eq, hb_eq] at hcls₁
          exact Or.inl (hpair_eq_class D₁ D₂ (j45MumfordIdeal p₂.1 p₂.2) hcls₁ hcls₂)
        · have hb_eq : p₁.2 = -p₂.2 := by
            rw [hb1, hb2, hβ1_zero, hδ1_zero, hβ0_neg]
            simp only [map_zero, zero_mul, zero_add, map_neg]
          rw [ha_eq, hb_eq] at hcls₁
          exact Or.inr (hpair_eq_class D₁ (-D₂) (j45MumfordIdeal p₂.1 (-p₂.2)) hcls₁ (hpair_neg
              D₂).2.1)
      · have hmul_eq : 2 * β₁ * β₀ = 2 * δ₁ * δ₀ := by
          rw [hs1_eq, hs2_eq, hβ1_sq] at hR1
          linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hβ1_sq with hβ1_eq | hβ1_neg
        · have h2β : 2 * β₁ ≠ 0 := mul_ne_zero (by norm_num) hβ1_zero
          have hβ0_eq : β₀ = δ₀ := mul_left_cancel₀ h2β (by rw [← hβ1_eq] at hmul_eq; exact hmul_eq)
          have hb_eq : p₁.2 = p₂.2 := by rw [hb1, hb2, hβ1_eq, hβ0_eq]
          rw [ha_eq, hb_eq] at hcls₁
          exact Or.inl (hpair_eq_class D₁ D₂ (j45MumfordIdeal p₂.1 p₂.2) hcls₁ hcls₂)
        · have h2β : 2 * β₁ ≠ 0 := mul_ne_zero (by norm_num) hβ1_zero
          have hδ1_eq : δ₁ = -β₁ := by linarith
          have hmul_eq' : 2 * β₁ * β₀ = 2 * β₁ * (-δ₀) := by
            rw [hδ1_eq] at hmul_eq
            linarith
          have hβ0_neg : β₀ = -δ₀ := mul_left_cancel₀ h2β hmul_eq'
          have hb_eq : p₁.2 = -p₂.2 := by
            rw [hb1, hb2, hβ1_neg, hβ0_neg]
            simp only [map_neg]
            ring
          rw [ha_eq, hb_eq] at hcls₁
          exact Or.inr (hpair_eq_class D₁ (-D₂) (j45MumfordIdeal p₂.1 (-p₂.2)) hcls₁ (hpair_neg
              D₂).2.1)
  have hκ_pt5 : ∀ (u : ℚ) (hy : (5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval u)
      (hs : 2 * (5 : ℚ) ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval u ≠ 0),
      rkummerRat45 (j45MumfordPair45 h_mum (j45Point u 5 hy hs)).1
        (j45MumfordPair45 h_mum (j45Point u 5 hy hs)).2 = ![0, 1, u, u ^ 2] := by
    intro u hy hs
    let a := Polynomial.X - Polynomial.C u
    let b := Polynomial.C (5 : ℚ)
    have hred : IsReducedMumford45 a b := by
      refine ⟨Polynomial.monic_X_sub_C u, ?_, ?_, ?_⟩
      · rw [Polynomial.natDegree_X_sub_C]; norm_num
      · rw [Polynomial.degree_X_sub_C, Polynomial.degree_C (by norm_num : (5 : ℚ) ≠ 0)]
        exact WithBot.coe_lt_coe.mpr (by norm_num)
      · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_C, ← hy, sub_self]
    have hcls : j45ClassOfIdeal (j45Point u 5 hy hs) (j45MumfordIdeal a b) :=
      ⟨j45PointUnit u 5 hy hs, rfl, rfl⟩
    rw [hpair_unique (j45Point u 5 hy hs) a b hred hcls]
    have hdeg : a.natDegree = 1 := Polynomial.natDegree_X_sub_C u
    have ha0 : -a.coeff 0 = u := by simp [a]
    simp only [rkummerRat45, hdeg, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, ha0]
  have hκ_basis : ∀ i : Fin 4,
      κ (j45Basis i) = rkummerBasisTuple45 i ∨
      κ (j45Basis i) = -rkummerBasisTuple45 i := by
    intro i
    left
    fin_cases i
    · change κ P1_45 = rkummerBasisTuple45 0
      rw [show rkummerBasisTuple45 0 = ![0, 1, -2, 4] from rfl]
      dsimp only [κ, rkummerMap45, P1_45]
      rw [hκ_pt5]
      apply hscale_of_vec4 <;> norm_num
    · change κ P2_45 = rkummerBasisTuple45 1
      rw [show rkummerBasisTuple45 1 = ![0, 1, -1, 1] from rfl]
      dsimp only [κ, rkummerMap45, P2_45]
      rw [hκ_pt5]
      apply hscale_of_vec4 <;> norm_num
    · change κ P3_45 = rkummerBasisTuple45 2
      rw [show rkummerBasisTuple45 2 = ![0, 1, 0, 0] from rfl]
      dsimp only [κ, rkummerMap45, P3_45]
      rw [hκ_pt5]
      apply hscale_of_vec4 <;> norm_num
    · change κ P4_45 = rkummerBasisTuple45 3
      rw [show rkummerBasisTuple45 3 = ![0, 1, 1, 1] from rfl]
      dsimp only [κ, rkummerMap45, P4_45]
      rw [hκ_pt5]
      apply hscale_of_vec4 <;> norm_num
  have hspan_coprime : ∀ (a₁ a₂ h s t : Polynomial ℚ) (c : ℚ), c ≠ 0 →
      s * a₁ + t * a₂ = Polynomial.C c →
      Ideal.span {(⟨a₁, 0⟩ : CoordRing45 ℚ), ⟨-h, 1⟩} *
      Ideal.span {(⟨a₂, 0⟩ : CoordRing45 ℚ), ⟨-h, 1⟩} =
      Ideal.span {(⟨a₁ * a₂, 0⟩ : CoordRing45 ℚ), ⟨-h, 1⟩} := by
    intro a₁ a₂ h s t c hc hst
    apply le_antisymm
    · rw [Ideal.span_mul_span, Ideal.span_le]
      rintro z ⟨x, hx, y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rw [SetLike.mem_coe]
      dsimp only
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · have : (⟨a₁, 0⟩ : CoordRing45 ℚ) * ⟨a₂, 0⟩ = ⟨a₁ * a₂, 0⟩ := by
          apply QuadraticAlgebra.ext <;> simp
        rw [this]
        exact Ideal.subset_span (Set.mem_insert _ _)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton
          _)))
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton
          _)))
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton
          _)))
    · rw [Ideal.span_le]
      rintro z (rfl | rfl)
      · rw [SetLike.mem_coe]
        have := Ideal.mul_mem_mul
          (Ideal.subset_span (Set.mem_insert (⟨a₁, 0⟩ : CoordRing45 ℚ) {⟨-h, 1⟩}))
          (Ideal.subset_span (Set.mem_insert (⟨a₂, 0⟩ : CoordRing45 ℚ) {⟨-h, 1⟩}))
        convert this using 1
        apply QuadraticAlgebra.ext <;> simp
      · rw [SetLike.mem_coe]
        have h1 := Ideal.mul_mem_left _ (⟨s, 0⟩ : CoordRing45 ℚ) (Ideal.mul_mem_mul
          (Ideal.subset_span (Set.mem_insert (⟨a₁, 0⟩ : CoordRing45 ℚ) {⟨-h, 1⟩}))
          (Ideal.subset_span (Set.mem_insert_of_mem (⟨a₂,
            0⟩ : CoordRing45 ℚ) (Set.mem_singleton ⟨-h, 1⟩))))
        have h2 := Ideal.mul_mem_left _ (⟨t, 0⟩ : CoordRing45 ℚ) (Ideal.mul_mem_mul
          (Ideal.subset_span (Set.mem_insert_of_mem (⟨a₁,
            0⟩ : CoordRing45 ℚ) (Set.mem_singleton ⟨-h, 1⟩)))
          (Ideal.subset_span (Set.mem_insert (⟨a₂, 0⟩ : CoordRing45 ℚ) {⟨-h, 1⟩})))
        have hsum := Ideal.mul_mem_left _ (⟨Polynomial.C c⁻¹, 0⟩ : CoordRing45 ℚ)
          (Ideal.add_mem _ h1 h2)
        have hcc : Polynomial.C c⁻¹ * Polynomial.C c = (1 : Polynomial ℚ) := by
          rw [← map_mul, inv_mul_cancel₀ hc, map_one]
        convert hsum using 1
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, mul_zero, zero_mul,
            add_zero, neg_mul]
          calc
            -h = Polynomial.C c⁻¹ * Polynomial.C c * (-h) := by rw [hcc, one_mul]
            _ = Polynomial.C c⁻¹ * ((s * a₁ + t * a₂) * (-h)) := by rw [hst, mul_assoc]
            _ = Polynomial.C c⁻¹ * (s * (a₁ * -h) + t * -(h * a₂)) := by ring
        · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_add, mul_zero, zero_mul,
            mul_one, one_mul, add_zero, zero_add]
          calc
            (1 : Polynomial ℚ) = Polynomial.C c⁻¹ * Polynomial.C c := hcc.symm
            _ = Polynomial.C c⁻¹ * (s * a₁ + t * a₂) := by rw [hst]
  have hκ_pair5 : ∀ (u₁ u₂ : ℚ), u₁ ≠ u₂ →
      ∀ (hy₁ : (5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval u₁)
        (hs₁ : 2 * (5 : ℚ) ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval u₁ ≠ 0)
        (hy₂ : (5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval u₂)
        (hs₂ : 2 * (5 : ℚ) ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval u₂ ≠ 0),
        rkummerRat45 (j45MumfordPair45 h_mum (j45Point u₁ 5 hy₁ hs₁ + j45Point u₂ 5 hy₂ hs₂)).1
          (j45MumfordPair45 h_mum (j45Point u₁ 5 hy₁ hs₁ + j45Point u₂ 5 hy₂ hs₂)).2 =
        ![1, u₁ + u₂, u₁ * u₂, -(u₁ + u₂) * ((u₁ + u₂) ^ 2 - u₁ * u₂ - 5)] := by
    intro u₁ u₂ hne hy₁ hs₁ hy₂ hs₂
    let a := (Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C u₂)
    let b := Polynomial.C (5 : ℚ)
    have hmon : a.Monic := (Polynomial.monic_X_sub_C u₁).mul (Polynomial.monic_X_sub_C u₂)
    have hdeg : a.natDegree = 2 := by
      dsimp only [a]
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero u₁) (Polynomial.X_sub_C_ne_zero u₂),
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
    have hdvd : a ∣ curvePoly45 ℚ - b ^ 2 := by
      have hdiv1 : Polynomial.X - Polynomial.C u₁ ∣ curvePoly45 ℚ - b ^ 2 := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_C, ← hy₁, sub_self]
      rcases hdiv1 with ⟨Q, hQ⟩
      have hev2 := congrArg (Polynomial.eval u₂) hQ
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X, ← hy₂, sub_self, b] at hev2
      have hQ2 : Q.eval u₂ = 0 := (mul_eq_zero.mp hev2.symm).resolve_left (sub_ne_zero.mpr hne.symm)
      rcases Polynomial.dvd_iff_isRoot.mpr hQ2 with ⟨R, hR⟩
      exact ⟨R, by rw [hQ, hR, ← mul_assoc]⟩
    have hred : IsReducedMumford45 a b := by
      refine ⟨hmon, by omega, ?_, hdvd⟩
      rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg,
        Polynomial.degree_C (by norm_num : (5 : ℚ) ≠ 0)]
      exact WithBot.coe_lt_coe.mpr (by norm_num)
    let U := j45PointUnit u₁ 5 hy₁ hs₁ * j45PointUnit u₂ 5 hy₂ hs₂
    have hst : (1 : Polynomial ℚ) * (Polynomial.X - Polynomial.C u₁) +
        (-1 : Polynomial ℚ) * (Polynomial.X - Polynomial.C u₂) = Polynomial.C (u₂ - u₁) := by
      rw [map_sub]; ring
    have hid_prod : j45PointIdeal u₁ 5 * j45PointIdeal u₂ 5 = j45MumfordIdeal a b :=
      hspan_coprime (Polynomial.X - Polynomial.C u₁) (Polynomial.X - Polynomial.C u₂)
        (Polynomial.C 5) 1 (-1) (u₂ - u₁) (sub_ne_zero.mpr hne.symm) hst
    have hcls : j45ClassOfIdeal (j45Point u₁ 5 hy₁ hs₁ + j45Point u₂ 5 hy₂ hs₂)
        (j45MumfordIdeal a b) := by
      refine ⟨U, ?_, ?_⟩
      · rw [← hid_prod, FractionalIdeal.coeIdeal_mul]
        exact Units.val_mul _ _
      · dsimp only [j45Point, U]
        rw [map_mul, ofMul_mul]
    rw [hpair_unique (j45Point u₁ 5 hy₁ hs₁ + j45Point u₂ 5 hy₂ hs₂) a b hred hcls]
    have ha_eq : a = Polynomial.X ^ 2 - Polynomial.C (u₁ + u₂) * Polynomial.X +
        Polynomial.C (u₁ * u₂) := by
      dsimp only [a]
      rw [map_add, map_mul]
      ring
    have ha1 : -a.coeff 1 = u₁ + u₂ := by
      rw [ha_eq]
      simp
    have ha0 : a.coeff 0 = u₁ * u₂ := by
      rw [ha_eq]
      simp
    have hb1 : b.coeff 1 = 0 := by
      simp [b]
    simp only [rkummerRat45, hdeg, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
      ↓reduceIte, ha1, ha0, hb1]
    ring_nf
  have hκ_pair : ∀ i j : Fin 4, i < j →
      κ (j45Basis i + j45Basis j) = rkummerPairTuple45 i j ∨
      κ (j45Basis i + j45Basis j) = -rkummerPairTuple45 i j := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · left
      change κ (P1_45 + P2_45) = rkummerPairTuple45 0 1
      rw [show rkummerPairTuple45 0 1 = ![1, -3, 2, 6] from rfl]
      dsimp only [κ, rkummerMap45, P1_45, P2_45]
      rw [hκ_pair5 (-2) (-1) (by norm_num)]
      apply hscale_of_vec4 <;> norm_num
    · left
      change κ (P1_45 + P3_45) = rkummerPairTuple45 0 2
      rw [show rkummerPairTuple45 0 2 = ![1, -2, 0, -2] from rfl]
      dsimp only [κ, rkummerMap45, P1_45, P3_45]
      rw [hκ_pair5 (-2) 0 (by norm_num)]
      apply hscale_of_vec4 <;> norm_num
    · left
      change κ (P1_45 + P4_45) = rkummerPairTuple45 0 3
      rw [show rkummerPairTuple45 0 3 = ![1, -1, -2, -2] from rfl]
      dsimp only [κ, rkummerMap45, P1_45, P4_45]
      rw [hκ_pair5 (-2) 1 (by norm_num)]
      apply hscale_of_vec4 <;> norm_num
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · left
      change κ (P2_45 + P3_45) = rkummerPairTuple45 1 2
      rw [show rkummerPairTuple45 1 2 = ![1, -1, 0, -4] from rfl]
      dsimp only [κ, rkummerMap45, P2_45, P3_45]
      rw [hκ_pair5 (-1) 0 (by norm_num)]
      apply hscale_of_vec4 <;> norm_num
    · left
      change κ (P2_45 + P4_45) = rkummerPairTuple45 1 3
      rw [show rkummerPairTuple45 1 3 = ![1, 0, -1, 0] from rfl]
      dsimp only [κ, rkummerMap45, P2_45, P4_45]
      rw [hκ_pair5 (-1) 1 (by norm_num)]
      apply hscale_of_vec4 <;> norm_num
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · left
      change κ (P3_45 + P4_45) = rkummerPairTuple45 2 3
      rw [show rkummerPairTuple45 2 3 = ![1, 1, 0, 4] from rfl]
      dsimp only [κ, rkummerMap45, P3_45, P4_45]
      rw [hκ_pair5 0 1 (by norm_num)]
      apply hscale_of_vec4 <;> norm_num
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
  exact ⟨hκ_prim, hκ_quartic, hκ_zero, hκ_fiber, hκ_neg, hκ_basis, hκ_pair⟩

end SingmastersConjecture
