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
public import SingmastersConjecture.FourFive.Jacobian.Kummer.CoprimeDeg2.Defs

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 2000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_coprime_deg2_crt_and_deg4 (h_mum : J45MumfordRep ℚ)
    (D₁ D₂ : J45 ℚ)
    (hdeg1 : (j45MumfordPair45 h_mum D₁).1.natDegree = 2)
    (hdeg2 : (j45MumfordPair45 h_mum D₂).1.natDegree = 2)
    (hcop : IsCoprime (j45MumfordPair45 h_mum D₁).1 (j45MumfordPair45 h_mum D₂).1) :
    let p₁ := j45MumfordPair45 h_mum D₁
    let p₂ := j45MumfordPair45 h_mum D₂
    let s₁ : ℚ := -p₁.1.coeff 1
    let s₂ : ℚ := p₁.1.coeff 0
    let b₁ : ℚ := p₁.2.coeff 1
    let b₀ : ℚ := p₁.2.coeff 0
    let t₁ : ℚ := -p₂.1.coeff 1
    let t₂ : ℚ := p₂.1.coeff 0
    let d₁ : ℚ := p₂.2.coeff 1
    let d₀ : ℚ := p₂.2.coeff 0
    let R : ℚ := (s₁ - t₁) ^ 2 * s₂ + (s₁ - t₁) * (t₂ - s₂) * s₁ + (t₂ - s₂) ^ 2
    let X : Fin 4 → ℚ := ![1, s₁, s₂, (1 / 5 : ℚ) * b₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)]
    let Y : Fin 4 → ℚ := ![1, t₁, t₂, (1 / 5 : ℚ) * d₁ ^ 2 - t₁ * (t₁ ^ 2 - t₂ - 5)]
    R ≠ 0 ∧
    2 * b₁ * b₀ = 5 * (s₁ ^ 4 - 3 * s₁ ^ 2 * s₂ + s₂ ^ 2 - 5 * s₁ ^ 2 + 5 * s₂ + 4) - s₁ * b₁ ^ 2 ∧
    b₀ ^ 2 = 5 * (-s₁ ^ 3 * s₂ + 2 * s₁ * s₂ ^ 2 + 5 * s₁ * s₂ + 5) + s₂ * b₁ ^ 2 ∧
    2 * d₁ * d₀ = 5 * (t₁ ^ 4 - 3 * t₁ ^ 2 * t₂ + t₂ ^ 2 - 5 * t₁ ^ 2 + 5 * t₂ + 4) - t₁ * d₁ ^ 2 ∧
    d₀ ^ 2 = 5 * (-t₁ ^ 3 * t₂ + 2 * t₁ * t₂ ^ 2 + 5 * t₁ * t₂ + 5) + t₂ * d₁ ^ 2 ∧
    ∃ rp rm c₁ c₂ : ℚ, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
      (∀ t : Fin 4, (rkummerMap45 h_mum (D₁ + D₂) t : ℚ) =
        rp * j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ 1 t) ∧
      (∀ t : Fin 4, (rkummerMap45 h_mum (D₁ - D₂) t : ℚ) =
        rm * j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ (-1) t) ∧
      (∀ t : Fin 4, (rkummerMap45 h_mum D₁ t : ℚ) = c₁ * X t) ∧
      (∀ t : Fin 4, (rkummerMap45 h_mum D₂ t : ℚ) = c₂ * Y t) := by
  exact
    have deg4_extract (A H : Polynomial ℚ)
        (hA_mon : A.Monic) (hA_deg : A.natDegree = 4) (hH_deg : H.natDegree ≤ 3)
        (hA_dvd : A ∣ curvePoly45 ℚ - H ^ 2) :
        let E₁ := -A.coeff 3
        let E₂ := A.coeff 2
        let c₃ := H.coeff 3
        let c₂ := H.coeff 2
        let c₁ := H.coeff 1
        let z₁ := c₃ ^ 2
        let z₂ := 5 - 2 * c₃ * c₂ - E₁ * c₃ ^ 2
        let z₃ := c₂ ^ 2 + 2 * c₃ * c₁ - E₁ * z₂ - E₂ * c₃ ^ 2
        let W := E₁ * c₂ * c₃ + E₂ * c₃ ^ 2 - c₁ * c₃ + c₂ ^ 2
        let rest :=
          -E₁ * E₂ * c₃ ^ 2 - E₁ * c₂ ^ 2 - 5 * E₁ * c₃ ^ 2 + 5 * E₂ -
            4 * E₂ * c₂ * c₃ + 25 + 2 * c₁ * c₂ - 10 * c₂ * c₃
        let z₄ := W ^ 2 / 5 + rest
        let Q := -(Polynomial.C z₁ * Polynomial.X ^ 2 - Polynomial.C z₂ * Polynomial.X +
            Polynomial.C z₃)
        Q ≠ 0 ∧
        curvePoly45 ℚ - H ^ 2 = A * Q ∧
        ∃ (a_new : Polynomial ℚ) (ℓ α : ℚ),
          a_new.Monic ∧ 1 ≤ a_new.natDegree ∧ a_new.natDegree ≤ 2 ∧ ℓ ≠ 0 ∧ α ≠ 0 ∧
          H ^ 2 - curvePoly45 ℚ = A * (Polynomial.C ℓ * a_new) ∧
          IsReducedMumford45 a_new ((-H) %ₘ a_new) ∧
          ∀ t : Fin 4, α * rkummerRat45 a_new ((-H) %ₘ a_new) t = ![z₁, z₂, z₃, z₄] t := by
      intro E₁ E₂ c₃ c₂ c₁ z₁ z₂ z₃ W rest z₄ Q
      set E₃ := -A.coeff 1
      set E₄ := A.coeff 0
      set c₀ := H.coeff 0
      have hA_eq : A = Polynomial.X ^ 4 - Polynomial.C E₁ * Polynomial.X ^ 3 +
          Polynomial.C E₂ * Polynomial.X ^ 2 - Polynomial.C E₃ * Polynomial.X + Polynomial.C E₄ :=
            by
        ext n
        rcases lt_or_ge n 5 with hn | hn
        · interval_cases n <;> simp [E₁, E₂, E₃, E₄, Polynomial.coeff_X_pow, Polynomial.coeff_X,
            Polynomial.coeff_C]
          have := hA_mon.coeff_natDegree
          rwa [hA_deg] at this
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
            show n ≠ 4 by omega, show n ≠ 3 by omega, show n ≠ 2 by omega,
            show (1 : ℕ) ≠ n by omega, show n ≠ 0 by omega]
      have hH_eq : H = Polynomial.C c₃ * Polynomial.X ^ 3 + Polynomial.C c₂ * Polynomial.X ^ 2 +
          Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀ := by
        ext n
        rcases lt_or_ge n 4 with hn | hn
        · interval_cases n <;> simp [c₃, c₂, c₁, c₀, Polynomial.coeff_X_pow, Polynomial.coeff_X,
            Polynomial.coeff_C]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
            show n ≠ 3 by omega, show n ≠ 2 by omega,
            show (1 : ℕ) ≠ n by omega, show n ≠ 0 by omega]
      have hF_eq : curvePoly45 ℚ =
          5 * Polynomial.X ^ 5 - 25 * Polynomial.X ^ 3 + 20 * Polynomial.X + 25 := by
        simp only [curvePoly45, polyF45]; ring
      let poly6 (a₆ a₅ a₄ a₃ a₂ a₁ a₀ : ℚ) : Polynomial ℚ :=
        Polynomial.C a₆ * Polynomial.X ^ 6 + Polynomial.C a₅ * Polynomial.X ^ 5 +
        Polynomial.C a₄ * Polynomial.X ^ 4 + Polynomial.C a₃ * Polynomial.X ^ 3 +
        Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀
      have hp6_6 : ∀ a₆ a₅ a₄ a₃ a₂ a₁ a₀ : ℚ, (poly6 a₆ a₅ a₄ a₃ a₂ a₁ a₀).coeff 6 = a₆ := by
        intro a₆ a₅ a₄ a₃ a₂ a₁ a₀
        simp [poly6, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hp6_5 : ∀ a₆ a₅ a₄ a₃ a₂ a₁ a₀ : ℚ, (poly6 a₆ a₅ a₄ a₃ a₂ a₁ a₀).coeff 5 = a₅ := by
        intro a₆ a₅ a₄ a₃ a₂ a₁ a₀
        simp [poly6, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hp6_4 : ∀ a₆ a₅ a₄ a₃ a₂ a₁ a₀ : ℚ, (poly6 a₆ a₅ a₄ a₃ a₂ a₁ a₀).coeff 4 = a₄ := by
        intro a₆ a₅ a₄ a₃ a₂ a₁ a₀
        simp [poly6, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hp6_3 : ∀ a₆ a₅ a₄ a₃ a₂ a₁ a₀ : ℚ, (poly6 a₆ a₅ a₄ a₃ a₂ a₁ a₀).coeff 3 = a₃ := by
        intro a₆ a₅ a₄ a₃ a₂ a₁ a₀
        simp [poly6, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hFH_expand : curvePoly45 ℚ - H ^ 2 =
          poly6 (-c₃ ^ 2) (5 - 2 * c₃ * c₂) (-c₂ ^ 2 - 2 * c₃ * c₁)
            (-25 - 2 * c₃ * c₀ - 2 * c₂ * c₁) (-c₁ ^ 2 - 2 * c₂ * c₀)
            (20 - 2 * c₁ * c₀) (25 - c₀ ^ 2) := by
        rw [hF_eq, hH_eq]
        dsimp only [poly6]
        simp only [map_neg, map_sub, map_mul, map_pow, map_ofNat]
        ring
      rcases hA_dvd with ⟨Q', hQ'⟩
      have hQ'_ne : Q' ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hQ'
        by_cases hc3 : c₃ = 0
        · have h5 := congrArg (fun p : Polynomial ℚ => p.coeff 5) hQ'
          rw [hFH_expand, hp6_5] at h5
          simp [hc3] at h5
        · have h6 := congrArg (fun p : Polynomial ℚ => p.coeff 6) hQ'
          rw [hFH_expand, hp6_6] at h6
          simp [hc3] at h6
      have hFH_deg_le : (curvePoly45 ℚ - H ^ 2).natDegree ≤ 6 := by
        rw [hFH_expand]
        dsimp only [poly6]
        compute_degree!
      have hQ'_deg_le : Q'.natDegree ≤ 2 := by
        have hmul_deg := Polynomial.natDegree_mul hA_mon.ne_zero hQ'_ne
        rw [← hQ', hA_deg] at hmul_deg
        omega
      set q₂ := Q'.coeff 2
      set q₁ := Q'.coeff 1
      set q₀ := Q'.coeff 0
      have hQ'_eq : Q' = Polynomial.C q₂ * Polynomial.X ^ 2 + Polynomial.C q₁ * Polynomial.X +
          Polynomial.C q₀ := by
        ext n
        rcases lt_or_ge n 3 with hn | hn
        · interval_cases n <;> simp [q₂, q₁, q₀, Polynomial.coeff_X_pow, Polynomial.coeff_X,
            Polynomial.coeff_C]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
            show n ≠ 2 by omega, show (1 : ℕ) ≠ n by omega, show n ≠ 0 by omega]
      have hAQ'_expand : A * Q' =
          poly6 q₂ (q₁ - E₁ * q₂) (q₀ - E₁ * q₁ + E₂ * q₂) (-E₁ * q₀ + E₂ * q₁ - E₃ * q₂)
            (E₂ * q₀ - E₃ * q₁ + E₄ * q₂) (-E₃ * q₀ + E₄ * q₁) (E₄ * q₀) := by
        rw [hA_eq, hQ'_eq]
        dsimp only [poly6]
        simp only [map_neg, map_sub, map_add, map_mul]
        ring
      have hrel : curvePoly45 ℚ - H ^ 2 = A * Q' := hQ'
      rw [hFH_expand, hAQ'_expand] at hrel
      have hc6 : -c₃ ^ 2 = q₂ := by
        have h := congrArg (fun p : Polynomial ℚ => p.coeff 6) hrel
        rwa [hp6_6, hp6_6] at h
      have hc5 : 5 - 2 * c₃ * c₂ = q₁ - E₁ * q₂ := by
        have h := congrArg (fun p : Polynomial ℚ => p.coeff 5) hrel
        rwa [hp6_5, hp6_5] at h
      have hc4 : -c₂ ^ 2 - 2 * c₃ * c₁ = q₀ - E₁ * q₁ + E₂ * q₂ := by
        have h := congrArg (fun p : Polynomial ℚ => p.coeff 4) hrel
        rwa [hp6_4, hp6_4] at h
      have hc3_id : -25 - 2 * c₃ * c₀ - 2 * c₂ * c₁ = -E₁ * q₀ + E₂ * q₁ - E₃ * q₂ := by
        have h := congrArg (fun p : Polynomial ℚ => p.coeff 3) hrel
        rwa [hp6_3, hp6_3] at h
      have hq2 : q₂ = -z₁ := by dsimp only [z₁]; linarith only [hc6]
      have hq1 : q₁ = z₂ := by
        dsimp only [z₂, z₁]
        rw [hq2] at hc5
        linear_combination -hc5
      have hq0 : q₀ = -z₃ := by
        dsimp only [z₃, z₂, z₁]
        rw [hq2, hq1] at hc4
        linear_combination -hc4
      have hQQ' : Q' = Q := by
        rw [hQ'_eq, hq2, hq1, hq0]
        dsimp only [Q]
        simp only [map_neg]
        ring
      have hQ_ne : Q ≠ 0 := hQQ' ▸ hQ'_ne
      have hQ_fac : curvePoly45 ℚ - H ^ 2 = A * Q := hQQ' ▸ hQ'
      refine ⟨hQ_ne, hQ_fac, ?_⟩
      by_cases hc3z : c₃ = 0
      · have hz1 : z₁ = 0 := by dsimp only [z₁]; rw [hc3z]; ring
        have hz2 : z₂ = 5 := by dsimp only [z₂]; rw [hc3z]; ring
        have hX3 : 2 * c₁ * c₂ + 25 + 5 * E₂ + E₁ * z₃ = 0 := by
          rw [hq2, hq1, hq0, hz1, hz2, hc3z] at hc3_id
          linarith only [hc3_id]
        set a_new : Polynomial ℚ := Polynomial.X - Polynomial.C (z₃ / 5)
        have ha_mon : a_new.Monic := Polynomial.monic_X_sub_C _
        have ha_deg : a_new.natDegree = 1 := Polynomial.natDegree_X_sub_C _
        have hQ_eq : Q = Polynomial.C (5 : ℚ) * a_new := by
          dsimp only [Q, a_new]
          rw [hz1, hz2]
          calc -(Polynomial.C 0 * Polynomial.X ^ 2 - Polynomial.C 5 * Polynomial.X +
              Polynomial.C z₃)
              = Polynomial.C 5 * Polynomial.X - Polynomial.C (5 * (z₃ / 5)) := by
                rw [show (5 : ℚ) * (z₃ / 5) = z₃ by ring]
                simp only [map_zero, zero_mul, zero_sub]
                ring
            _ = Polynomial.C 5 * (Polynomial.X - Polynomial.C (z₃ / 5)) := by
                rw [mul_sub, map_mul]
        have hfac : H ^ 2 - curvePoly45 ℚ = A * (Polynomial.C (-5 : ℚ) * a_new) := by
          calc H ^ 2 - curvePoly45 ℚ = -(curvePoly45 ℚ - H ^ 2) := by ring
            _ = -(A * Q) := by rw [hQ_fac]
            _ = -(A * (Polynomial.C (5 : ℚ) * a_new)) := by rw [hQ_eq]
            _ = A * (Polynomial.C (-5 : ℚ) * a_new) := by simp only [map_neg]; ring
        have ha_dvd : a_new ∣ curvePoly45 ℚ - ((-H) %ₘ a_new) ^ 2 := by
          have hdivH : a_new ∣ (-H) - (-H) %ₘ a_new := by
            have h := Polynomial.modByMonic_add_div (-H) a_new
            exact ⟨(-H) /ₘ a_new, by linear_combination -h⟩
          have hdiv_sq : a_new ∣ (-H) ^ 2 - ((-H) %ₘ a_new) ^ 2 := by
            have hsq : (-H) ^ 2 - ((-H) %ₘ a_new) ^ 2 = ((-H) - (-H) %ₘ a_new) * ((-H) +
                (-H) %ₘ a_new) := by ring
            rw [hsq]
            exact dvd_mul_of_dvd_left hdivH _
          have ha_dvd_Q : a_new ∣ curvePoly45 ℚ - (-H) ^ 2 := by
            rw [neg_sq, hQ_fac, hQ_eq]
            exact ⟨A * Polynomial.C 5, by ring⟩
          simpa [sub_sub_sub_cancel_left] using dvd_add ha_dvd_Q hdiv_sq
        refine ⟨a_new, -5, 5, ha_mon, by omega, by omega, by norm_num, by norm_num, hfac, ?_, ?_⟩
        · exact ⟨ha_mon, by omega, Polynomial.degree_modByMonic_lt (-H) ha_mon, ha_dvd⟩
        · intro t
          have ha0 : a_new.coeff 0 = -(z₃ / 5) := by
            simp [a_new, Polynomial.coeff_X, Polynomial.coeff_C]
          have hrat : rkummerRat45 a_new ((-H) %ₘ a_new) = ![0, 1, z₃ / 5, (z₃ / 5) ^ 2] := by
            simp [rkummerRat45, ha_deg, ha0]
          rw [hrat]
          fin_cases t
          · simp [hz1]
          · simp [hz2]
          · simp; ring
          · have hW : W = c₂ ^ 2 := by dsimp only [W]; rw [hc3z]; ring
            have hrest : rest = -E₁ * c₂ ^ 2 + 5 * E₂ + 25 + 2 * c₁ * c₂ := by
              dsimp only [rest]; rw [hc3z]; ring
            have hz3' : z₃ = c₂ ^ 2 - 5 * E₁ := by
              dsimp only [z₃]; rw [hc3z, hz2]; ring
            change (5 : ℚ) * (z₃ / 5) ^ 2 = z₄
            dsimp only [z₄]
            rw [hW, hrest]
            have h21 : 2 * c₁ * c₂ + 25 + 5 * E₂ = -E₁ * z₃ := by linarith only [hX3]
            have hsq : z₃ ^ 2 = (c₂ ^ 2) ^ 2 - 5 * E₁ * c₂ ^ 2 - 5 * E₁ * z₃ := by
              rw [hz3']; ring
            linear_combination (1 / 5 : ℚ) * hsq - h21
      · have hz1_ne : z₁ ≠ 0 := by dsimp only [z₁]; exact pow_ne_zero 2 hc3z
        set s₁n : ℚ := z₂ / z₁
        set s₂n : ℚ := z₃ / z₁
        set a_new : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C s₁n * Polynomial.X +
            Polynomial.C s₂n
        have ha_mon : a_new.Monic := by
          have hX2 : (Polynomial.X ^ 2 : Polynomial ℚ).Monic := Polynomial.monic_X_pow 2
          have hlow : (-Polynomial.C s₁n * Polynomial.X + Polynomial.C s₂n).degree <
              (Polynomial.X ^ 2 : Polynomial ℚ).degree := by
            rw [Polynomial.degree_X_pow]
            exact (Polynomial.degree_lt_iff_coeff_zero _ 2).mpr fun m hm => by
              simp [Polynomial.coeff_X, Polynomial.coeff_C, show (1 : ℕ) ≠ m by omega,
                  show m ≠ 0 by omega]
          simpa [a_new, add_assoc, sub_eq_add_neg] using hX2.add_of_left hlow
        have ha_deg : a_new.natDegree = 2 := by
          have ha_eq : a_new = Polynomial.X ^ 2 + (-Polynomial.C s₁n * Polynomial.X +
              Polynomial.C s₂n) := by
            dsimp only [a_new]; ring
          have hlow : (-Polynomial.C s₁n * Polynomial.X + Polynomial.C s₂n).natDegree < 2 := by
            compute_degree!
          rw [ha_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hlow),
              Polynomial.natDegree_X_pow]
        have hQ_eq : Q = Polynomial.C (-z₁) * a_new := by
          dsimp only [Q, a_new, s₁n, s₂n]
          have h1 : z₁ * (z₂ / z₁) = z₂ := mul_div_cancel₀ _ hz1_ne
          have h2 : z₁ * (z₃ / z₁) = z₃ := mul_div_cancel₀ _ hz1_ne
          ext n
          rcases lt_or_ge n 3 with hn | hn
          · interval_cases n <;> simp [Polynomial.coeff_X_pow, Polynomial.coeff_X,
              Polynomial.coeff_C, h1, h2]
          · simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
              show n ≠ 2 by omega, show (1 : ℕ) ≠ n by omega, show n ≠ 0 by omega]
        have hfac : H ^ 2 - curvePoly45 ℚ = A * (Polynomial.C z₁ * a_new) := by
          calc H ^ 2 - curvePoly45 ℚ = -(curvePoly45 ℚ - H ^ 2) := by ring
            _ = -(A * Q) := by rw [hQ_fac]
            _ = -(A * (Polynomial.C (-z₁) * a_new)) := by rw [hQ_eq]
            _ = A * (Polynomial.C z₁ * a_new) := by simp only [map_neg]; ring
        have ha_dvd : a_new ∣ curvePoly45 ℚ - ((-H) %ₘ a_new) ^ 2 := by
          have hdivH : a_new ∣ (-H) - (-H) %ₘ a_new := by
            have h := Polynomial.modByMonic_add_div (-H) a_new
            exact ⟨(-H) /ₘ a_new, by linear_combination -h⟩
          have hdiv_sq : a_new ∣ (-H) ^ 2 - ((-H) %ₘ a_new) ^ 2 := by
            have hsq : (-H) ^ 2 - ((-H) %ₘ a_new) ^ 2 = ((-H) - (-H) %ₘ a_new) * ((-H) +
                (-H) %ₘ a_new) := by ring
            rw [hsq]
            exact dvd_mul_of_dvd_left hdivH _
          have ha_dvd_Q : a_new ∣ curvePoly45 ℚ - (-H) ^ 2 := by
            rw [neg_sq, hQ_fac, hQ_eq]
            exact ⟨A * Polynomial.C (-z₁), by ring⟩
          simpa [sub_sub_sub_cancel_left] using dvd_add ha_dvd_Q hdiv_sq
        set h₁ : ℚ := c₃ * (s₁n ^ 2 - s₂n) + c₂ * s₁n + c₁
        set h₀ : ℚ := -c₃ * s₁n * s₂n - c₂ * s₂n + c₀
        have hrem_eq : (-H) %ₘ a_new = Polynomial.C (-h₁) * Polynomial.X + Polynomial.C (-h₀) := by
          set r_lin : Polynomial ℚ := Polynomial.C (-h₁) * Polynomial.X + Polynomial.C (-h₀)
          have hsub_dvd : a_new ∣ (-H) - r_lin := by
            refine ⟨-(Polynomial.C c₃ * Polynomial.X + Polynomial.C (c₂ + c₃ * s₁n)), ?_⟩
            rw [hH_eq]
            dsimp only [a_new, r_lin, h₁, h₀]
            simp only [map_neg, map_add, map_mul, map_sub, map_pow]
            ring
          have hdiv_mod : a_new ∣ (-H) - (-H) %ₘ a_new := by
            have h := Polynomial.modByMonic_add_div (-H) a_new
            exact ⟨(-H) /ₘ a_new, by linear_combination -h⟩
          have hdiv_diff : a_new ∣ (-H) %ₘ a_new - r_lin := by
            simpa [sub_sub_sub_cancel_left] using dvd_sub hsub_dvd hdiv_mod
          have hdeg_r : r_lin.degree < a_new.degree := by
            rw [Polynomial.degree_eq_natDegree ha_mon.ne_zero, ha_deg]
            exact (Polynomial.degree_lt_iff_coeff_zero _ 2).mpr fun m hm => by
              simp [r_lin, Polynomial.coeff_X, Polynomial.coeff_C, show (1 : ℕ) ≠ m by omega,
                  show m ≠ 0 by omega]
          have hdeg_diff : ((-H) %ₘ a_new - r_lin).degree < a_new.degree :=
            lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt (Polynomial.degree_modByMonic_lt
              (-H) ha_mon) hdeg_r)
          exact sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt hdiv_diff hdeg_diff)
        refine ⟨a_new, z₁, z₁, ha_mon, by omega, by omega, hz1_ne, hz1_ne, hfac, ?_, ?_⟩
        · exact ⟨ha_mon, by omega, Polynomial.degree_modByMonic_lt (-H) ha_mon, ha_dvd⟩
        · intro t
          have ha1 : -a_new.coeff 1 = s₁n := by
            simp [a_new, Polynomial.coeff_X_pow, Polynomial.coeff_C]
          have ha0 : a_new.coeff 0 = s₂n := by
            simp [a_new, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
          have hb1 : ((-H) %ₘ a_new).coeff 1 = -h₁ := by
            rw [hrem_eq]; simp [Polynomial.coeff_C]
          have hrat : rkummerRat45 a_new ((-H) %ₘ a_new) =
              ![1, s₁n, s₂n, (1 / 5 : ℚ) * (-h₁) ^ 2 - s₁n * (s₁n ^ 2 - s₂n - 5)] := by
            simp [rkummerRat45, ha_deg, ha1, ha0, hb1]
          rw [hrat]
          fin_cases t
          · simp
          · simp [s₁n, mul_div_cancel₀ _ hz1_ne]
          · simp [s₂n, mul_div_cancel₀ _ hz1_ne]
          · change z₁ * ((1 / 5 : ℚ) * (-h₁) ^ 2 - s₁n * (s₁n ^ 2 - s₂n - 5)) = z₄
            have hh1_id : c₃ ^ 3 * h₁ = 25 - 15 * c₂ * c₃ - 5 * E₁ * c₃ ^ 2 + c₃ ^ 2 * W := by
              dsimp only [h₁, s₁n, s₂n, z₃, z₂, z₁, W]
              field_simp [hc3z]
              ring
            have hh1_val : h₁ = (25 - 15 * c₂ * c₃ - 5 * E₁ * c₃ ^ 2 + c₃ ^ 2 * W) / c₃ ^ 3 :=
              eq_div_of_mul_eq (pow_ne_zero 3 hc3z) (by rw [mul_comm]; exact hh1_id)
            rw [show (-h₁) ^ 2 = h₁ ^ 2 by ring, hh1_val]
            dsimp only [z₄, W, rest, s₁n, s₂n, z₃, z₂, z₁]
            field_simp [hc3z]
            ring
    have test_cong (a h₁ h₂ : Polynomial ℚ) (hdvd : a ∣ h₁ - h₂) :
        j45MumfordIdeal a h₁ = j45MumfordIdeal a h₂ := by
      rcases hdvd with ⟨q, hq⟩
      apply le_antisymm <;> rw [j45MumfordIdeal, j45MumfordIdeal, Ideal.span_le] <;> rintro z (rfl
        | rfl) <;> rw [SetLike.mem_coe]
      · exact Ideal.subset_span (Set.mem_insert _ _)
      · have hsub := Ideal.sub_mem _
          (Ideal.subset_span (Set.mem_insert_of_mem (⟨a,
            0⟩ : CoordRing45 ℚ) (Set.mem_singleton (⟨-h₂, 1⟩ : CoordRing45 ℚ))))
          (Ideal.mul_mem_right (⟨q, 0⟩ : CoordRing45 ℚ) _
            (Ideal.subset_span (Set.mem_insert (⟨a, 0⟩ : CoordRing45 ℚ) {⟨-h₂, 1⟩})))
        convert hsub using 1
        apply QuadraticAlgebra.ext <;> simp
        linear_combination -hq
      · exact Ideal.subset_span (Set.mem_insert _ _)
      · have hadd := Ideal.add_mem _
          (Ideal.subset_span (Set.mem_insert_of_mem (⟨a,
            0⟩ : CoordRing45 ℚ) (Set.mem_singleton (⟨-h₁, 1⟩ : CoordRing45 ℚ))))
          (Ideal.mul_mem_right (⟨q, 0⟩ : CoordRing45 ℚ) _
            (Ideal.subset_span (Set.mem_insert (⟨a, 0⟩ : CoordRing45 ℚ) {⟨-h₁, 1⟩})))
        convert hadd using 1
        apply QuadraticAlgebra.ext <;> simp
        linear_combination hq
    have test_reduce_equiv (A a_red H : Polynomial ℚ) (ℓ : ℚ)
        (hℓ : ℓ ≠ 0) (hfac : H ^ 2 - curvePoly45 ℚ = A * (Polynomial.C ℓ * a_red)) :
        Ideal.span {(⟨a_red, 0⟩ : CoordRing45 ℚ)} * j45MumfordIdeal A H =
        Ideal.span {(⟨-H, 1⟩ : CoordRing45 ℚ)} * j45MumfordIdeal a_red (-H) := by
      apply le_antisymm <;>
        rw [j45MumfordIdeal, j45MumfordIdeal, Ideal.span_mul_span, Ideal.span_le]
      · rintro z ⟨x, hx, y, hy, rfl⟩
        simp only [Set.mem_singleton_iff, Set.mem_insert_iff] at hx hy
        rcases hx with rfl
        rcases hy with rfl | rfl
        · rw [SetLike.mem_coe]
          have hmem := Ideal.mul_mem_mul
            (Ideal.subset_span (Set.mem_singleton (⟨-H, 1⟩ : CoordRing45 ℚ)))
            (Ideal.mul_mem_left _ (⟨-Polynomial.C ℓ⁻¹, 0⟩ : CoordRing45 ℚ)
              (Ideal.subset_span (Set.mem_insert_of_mem (⟨a_red,
                0⟩ : CoordRing45 ℚ) (Set.mem_singleton (⟨-(-H), 1⟩ : CoordRing45 ℚ)))))
          convert hmem using 1
          apply QuadraticAlgebra.ext
          · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, mul_zero, zero_mul,
              add_zero,
              neg_mul, mul_neg, neg_neg, mul_one]
            have hc : Polynomial.C ℓ⁻¹ * Polynomial.C ℓ = 1 := by
              rw [← map_mul, inv_mul_cancel₀ hℓ, map_one]
            calc a_red * A
                = Polynomial.C ℓ⁻¹ * Polynomial.C ℓ * (a_red * A) := by rw [hc, one_mul]
              _ = Polynomial.C ℓ⁻¹ * (A * (Polynomial.C ℓ * a_red)) := by ring
              _ = Polynomial.C ℓ⁻¹ * (H ^ 2 - curvePoly45 ℚ) := by rw [hfac]
              _ = -H * -(Polynomial.C ℓ⁻¹ * H) + curvePoly45 ℚ * -Polynomial.C ℓ⁻¹ := by ring
            ring
          · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, mul_zero, zero_mul,
              add_zero,
              neg_mul, mul_neg, neg_neg, mul_one]
            ring
        · rw [SetLike.mem_coe]
          have hmem := Ideal.mul_mem_mul
            (Ideal.subset_span (Set.mem_singleton (⟨-H, 1⟩ : CoordRing45 ℚ)))
            (Ideal.subset_span (Set.mem_insert (⟨a_red, 0⟩ : CoordRing45 ℚ) {⟨-(-H), 1⟩}))
          convert hmem using 1
          ring
      · rintro z ⟨x, hx, y, hy, rfl⟩
        simp only [Set.mem_singleton_iff, Set.mem_insert_iff] at hx hy
        rcases hx with rfl
        rcases hy with rfl | rfl
        · rw [SetLike.mem_coe]
          have hmem := Ideal.mul_mem_mul
            (Ideal.subset_span (Set.mem_singleton (⟨a_red, 0⟩ : CoordRing45 ℚ)))
            (Ideal.subset_span (Set.mem_insert_of_mem (⟨A,
              0⟩ : CoordRing45 ℚ) (Set.mem_singleton (⟨-H, 1⟩ : CoordRing45 ℚ))))
          convert hmem using 1
          ring
        · rw [SetLike.mem_coe]
          have hmem := Ideal.mul_mem_mul
            (Ideal.subset_span (Set.mem_singleton (⟨a_red, 0⟩ : CoordRing45 ℚ)))
            (Ideal.mul_mem_left _ (⟨-Polynomial.C ℓ, 0⟩ : CoordRing45 ℚ)
              (Ideal.subset_span (Set.mem_insert (⟨A, 0⟩ : CoordRing45 ℚ) {⟨-H, 1⟩})))
          convert hmem using 1
          apply QuadraticAlgebra.ext
          · simp only [QuadraticAlgebra.re_mul, mul_zero, zero_mul, add_zero, neg_mul, mul_neg,
              neg_neg, mul_one]
            calc -(H * H) + curvePoly45 ℚ = -(H ^ 2 - curvePoly45 ℚ) := by ring
              _ = -(A * (Polynomial.C ℓ * a_red)) := by rw [hfac]
              _ = a_red * -(Polynomial.C ℓ * A) := by ring
            ring
          · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, mul_zero, zero_mul,
              add_zero,
              mul_one, one_mul]
            ring
    have test_pair_neg (h_mum : J45MumfordRep ℚ) (D : J45 ℚ) :
        j45ClassOfIdeal (-D) (j45MumfordIdeal (j45MumfordPair45 h_mum D).1 (-(j45MumfordPair45 h_mum
          D).2)) := by
      set p := j45MumfordPair45 h_mum D
      have hspec : IsReducedMumford45 p.1 p.2 ∧ j45ClassOfIdeal D (j45MumfordIdeal p.1 p.2) :=
        Classical.choose_spec (h_mum.2.2.2 D).exists
      have hred : IsReducedMumford45 p.1 p.2 := hspec.1
      rcases hspec.2 with ⟨U, hU_coe, hD_eq⟩
      have hmul : j45MumfordIdeal p.1 p.2 * j45MumfordIdeal p.1 (-p.2) = Ideal.span {⟨p.1, 0⟩} :=
        h_mum.2.2.1 p.1 p.2 hred.1 hred.2.2.2
      let S := nonZeroDivisors (CoordRing45 ℚ)
      let x : CoordRing45 ℚ := ⟨p.1, 0⟩
      have hx_ne : x ≠ 0 := fun h0 => hred.1.ne_zero (congrArg QuadraticAlgebra.re h0)
      have hx_map : algebraMap (CoordRing45 ℚ) (FractionRing (CoordRing45 ℚ)) x ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hx_ne
      let V : (FractionalIdeal S (FractionRing (CoordRing45 ℚ)))ˣ :=
        Units.mkOfMulEqOne
          (j45MumfordIdeal p.1 (-p.2) : FractionalIdeal S (FractionRing (CoordRing45 ℚ)))
          (FractionalIdeal.spanSingleton S (algebraMap (CoordRing45 ℚ) (FractionRing (CoordRing45
            ℚ)) x)⁻¹ *
            (U : FractionalIdeal S (FractionRing (CoordRing45 ℚ))))
          (by
            rw [mul_left_comm, hU_coe, ← FractionalIdeal.coeIdeal_mul,
              mul_comm (j45MumfordIdeal p.1 (-p.2)), hmul,
              FractionalIdeal.coeIdeal_span_singleton,
                FractionalIdeal.spanSingleton_mul_spanSingleton,
              inv_mul_cancel₀ hx_map, FractionalIdeal.spanSingleton_one])
      refine ⟨V, rfl, ?_⟩
      have hUV : ClassGroup.mk (FractionRing (CoordRing45 ℚ)) (U * V) = 1 := by
        have hcoe : ((U * V : (FractionalIdeal S (FractionRing (CoordRing45 ℚ)))ˣ) :
            FractionalIdeal S (FractionRing (CoordRing45 ℚ))) =
            ((Ideal.span {x} : Ideal (CoordRing45 ℚ)) :
              FractionalIdeal S (FractionRing (CoordRing45 ℚ))) := by
          have hV_coe : (V : FractionalIdeal S (FractionRing (CoordRing45 ℚ))) =
              (j45MumfordIdeal p.1 (-p.2) : FractionalIdeal S (FractionRing (CoordRing45 ℚ))) := rfl
          rw [Units.val_mul, hU_coe, hV_coe, ← FractionalIdeal.coeIdeal_mul, hmul]
        exact (ClassGroup.mk_eq_one_of_coe_ideal hcoe).mpr ⟨x, hx_ne, rfl⟩
      have hsum : Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U) +
          Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 ℚ)) V) = 0 := by
        change Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U *
            ClassGroup.mk (FractionRing (CoordRing45 ℚ)) V) = Additive.ofMul 1
        rw [← map_mul, hUV]
      rw [hD_eq]
      exact (eq_neg_of_add_eq_zero_right hsum).symm
    have test_coprime_crt_and_comp
        (a₁ b₁ a₂ b₂ : Polynomial ℚ)
        (hred1 : IsReducedMumford45 a₁ b₁) (hred2 : IsReducedMumford45 a₂ b₂)
        (hdeg1 : a₁.natDegree = 2) (hdeg2 : a₂.natDegree = 2)
        (hcop : IsCoprime a₁ a₂) (ε : ℚ) (hε : ε = 1 ∨ ε = -1) :
        let s₁ := -a₁.coeff 1; let s₂ := a₁.coeff 0
        let b₁c := b₁.coeff 1; let b₀c := b₁.coeff 0
        let t₁ := -a₂.coeff 1; let t₂ := a₂.coeff 0
        let d₁c := b₂.coeff 1; let d₀c := b₂.coeff 0
        let α₁ := s₁ - t₁; let α₀ := t₂ - s₂
        let R := α₁ ^ 2 * s₂ + α₁ * α₀ * s₁ + α₀ ^ 2
        let u₁ := b₁c * α₀ - b₀c * α₁
        let u₀ := b₁c * α₁ * s₂ + b₀c * (α₁ * s₁ + α₀)
        let v₁ := -d₁c * α₀ + d₀c * α₁
        let v₀ := -d₁c * α₁ * t₂ - d₀c * (α₁ * t₁ + α₀)
        let u_t := Polynomial.C u₁ * Polynomial.X + Polynomial.C u₀
        let v_t := Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀
        let H_num := a₂ * u_t + Polynomial.C ε * a₁ * v_t
        let H_t := Polynomial.C R⁻¹ * H_num
        R ≠ 0 ∧
        (a₁ * a₂).Monic ∧
        (a₁ * a₂).natDegree = 4 ∧
        H_t.natDegree ≤ 3 ∧
        a₁ * a₂ ∣ curvePoly45 ℚ - H_t ^ 2 ∧
        j45MumfordIdeal a₁ b₁ * j45MumfordIdeal a₂ (Polynomial.C ε * b₂) =
          j45MumfordIdeal (a₁ * a₂) H_t := by
      intro s₁ s₂ b₁c b₀c t₁ t₂ d₁c d₀c α₁ α₀ R u₁ u₀ v₁ v₀ u_t v_t H_num H_t
      have ha1_eq : a₁ = Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ := by
        ext n
        rcases lt_or_ge n 3 with hn | hn
        · interval_cases n <;> simp [s₁, s₂, Polynomial.coeff_X_pow, Polynomial.coeff_X,
            Polynomial.coeff_C]
          simpa [hdeg1] using hred1.1.coeff_natDegree
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
            show n ≠ 2 by omega, show (1 : ℕ) ≠ n by omega, show n ≠ 0 by omega]
      have ha2_eq : a₂ = Polynomial.X ^ 2 - Polynomial.C t₁ * Polynomial.X + Polynomial.C t₂ := by
        ext n
        rcases lt_or_ge n 3 with hn | hn
        · interval_cases n <;> simp [t₁, t₂, Polynomial.coeff_X_pow, Polynomial.coeff_X,
            Polynomial.coeff_C]
          simpa [hdeg2] using hred2.1.coeff_natDegree
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
            show n ≠ 2 by omega, show (1 : ℕ) ≠ n by omega, show n ≠ 0 by omega]
      have hb1_deg : b₁.degree < (2 : ℕ) := by
        have := hred1.2.2.1
        rwa [Polynomial.degree_eq_natDegree hred1.1.ne_zero, hdeg1] at this
      have hb2_deg : b₂.degree < (2 : ℕ) := by
        have := hred2.2.2.1
        rwa [Polynomial.degree_eq_natDegree hred2.1.ne_zero, hdeg2] at this
      have hb1_nat : b₁.natDegree ≤ 1 := by
        by_cases h0 : b₁ = 0
        · simp [h0]
        · rw [Polynomial.degree_eq_natDegree h0] at hb1_deg
          exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hb1_deg)
      have hb2_nat : b₂.natDegree ≤ 1 := by
        by_cases h0 : b₂ = 0
        · simp [h0]
        · rw [Polynomial.degree_eq_natDegree h0] at hb2_deg
          exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hb2_deg)
      have hb1_eq : b₁ = Polynomial.C b₁c * Polynomial.X + Polynomial.C b₀c :=
        Polynomial.eq_X_add_C_of_natDegree_le_one hb1_nat
      have hb2_eq : b₂ = Polynomial.C d₁c * Polynomial.X + Polynomial.C d₀c :=
        Polynomial.eq_X_add_C_of_natDegree_le_one hb2_nat
      set L₁ : Polynomial ℚ := -Polynomial.C α₁ * Polynomial.X + Polynomial.C (α₁ * s₁ + α₀)
      set L₂ : Polynomial ℚ := Polynomial.C α₁ * Polynomial.X - Polynomial.C (α₁ * t₁ + α₀)
      have hL_id : L₁ * a₂ + L₂ * a₁ = Polynomial.C R := by
        rw [ha1_eq, ha2_eq]
        dsimp only [L₁, L₂, R, α₁, α₀]
        simp only [map_add, map_sub, map_mul, map_pow]
        ring
      have hR_ne : R ≠ 0 := by
        intro hR0
        by_cases hα1 : α₁ = 0
        · have hα0 : α₀ = 0 := by
            have hR' : R = α₀ ^ 2 := by dsimp only [R]; rw [hα1]; ring
            rw [hR', sq_eq_zero_iff] at hR0
            exact hR0
          have hs1 : s₁ = t₁ := sub_eq_zero.mp hα1
          have hs2 : s₂ = t₂ := (sub_eq_zero.mp hα0).symm
          have ha_eq : a₁ = a₂ := by rw [ha1_eq, ha2_eq, hs1, hs2]
          have hu : IsUnit a₁ := hcop.isUnit_of_dvd (ha_eq ▸ dvd_refl a₂)
          have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
          omega
        · set r : ℚ := -α₀ / α₁
          have hr1 : a₁.eval r = 0 := by
            rw [ha1_eq]
            simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
              Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
            dsimp only [r]
            have hnum : (-α₀ / α₁) ^ 2 - s₁ * (-α₀ / α₁) + s₂ = R / α₁ ^ 2 := by
              field_simp [hα1]; dsimp only [R, α₁, α₀]; ring
            rw [hnum, hR0, zero_div]
          have hr2 : a₂.eval r = 0 := by
            rw [ha2_eq]
            simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
              Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
            dsimp only [r]
            have hnum : (-α₀ / α₁) ^ 2 - t₁ * (-α₀ / α₁) + t₂ = R / α₁ ^ 2 := by
              field_simp [hα1]; dsimp only [R, α₁, α₀]; ring
            rw [hnum, hR0, zero_div]
          have hdvd1 : Polynomial.X - Polynomial.C r ∣ a₁ := Polynomial.dvd_iff_isRoot.mpr hr1
          have hdvd2 : Polynomial.X - Polynomial.C r ∣ a₂ := Polynomial.dvd_iff_isRoot.mpr hr2
          have hu : IsUnit (Polynomial.X - Polynomial.C r) := hcop.isUnit_of_dvd' hdvd1 hdvd2
          have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
          rw [Polynomial.natDegree_X_sub_C] at h0
          omega
      have hu_cong : a₁ ∣ L₁ * b₁ - u_t := by
        refine ⟨Polynomial.C (-α₁ * b₁c), ?_⟩
        rw [ha1_eq, hb1_eq]
        dsimp only [L₁, u_t, u₁, u₀, α₁, α₀]
        simp only [map_neg, map_add, map_sub, map_mul]
        ring
      have hv_cong : a₂ ∣ L₂ * b₂ - v_t := by
        refine ⟨Polynomial.C (α₁ * d₁c), ?_⟩
        rw [ha2_eq, hb2_eq]
        dsimp only [L₂, v_t, v₁, v₀, α₁, α₀]
        simp only [map_neg, map_add, map_sub, map_mul]
        ring
      have ha1_div_H : a₁ ∣ H_t - b₁ := by
        have hdiff : H_num - Polynomial.C R * b₁ =
            a₂ * (u_t - L₁ * b₁) + a₁ * (Polynomial.C ε * v_t - L₂ * b₁) := by
          dsimp only [H_num]
          linear_combination b₁ * hL_id
        have hdvd_num : a₁ ∣ H_num - Polynomial.C R * b₁ := by
          rw [hdiff, show u_t - L₁ * b₁ = -(L₁ * b₁ - u_t) by ring]
          exact dvd_add (dvd_mul_of_dvd_right (dvd_neg.mpr hu_cong) a₂) (dvd_mul_right a₁ _)
        rcases hdvd_num with ⟨k₁, hk₁⟩
        refine ⟨Polynomial.C R⁻¹ * k₁, ?_⟩
        have hc : Polynomial.C R⁻¹ * Polynomial.C R = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hR_ne, map_one]
        calc H_t - b₁ = Polynomial.C R⁻¹ * H_num - Polynomial.C R⁻¹ * (Polynomial.C R * b₁) := by
              rw [← mul_assoc, hc, one_mul]
          _ = Polynomial.C R⁻¹ * (H_num - Polynomial.C R * b₁) := by ring
          _ = Polynomial.C R⁻¹ * (a₁ * k₁) := by rw [hk₁]
          _ = a₁ * (Polynomial.C R⁻¹ * k₁) := by ring
      have ha2_div_H : a₂ ∣ H_t - Polynomial.C ε * b₂ := by
        have hdiff : H_num - Polynomial.C (ε * R) * b₂ =
            a₁ * (Polynomial.C ε * (v_t - L₂ * b₂)) + a₂ * (u_t - Polynomial.C ε * L₁ * b₂) := by
          dsimp only [H_num]
          rw [map_mul]
          linear_combination (Polynomial.C ε * b₂) * hL_id
        have hdvd_num : a₂ ∣ H_num - Polynomial.C (ε * R) * b₂ := by
          rw [hdiff, show v_t - L₂ * b₂ = -(L₂ * b₂ - v_t) by ring]
          exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_neg.mpr hv_cong) _) _)
            (dvd_mul_right a₂ _)
        rcases hdvd_num with ⟨k₂, hk₂⟩
        refine ⟨Polynomial.C R⁻¹ * k₂, ?_⟩
        have hc : Polynomial.C R⁻¹ * Polynomial.C R = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hR_ne, map_one]
        calc H_t - Polynomial.C ε * b₂
            = Polynomial.C R⁻¹ * H_num - Polynomial.C R⁻¹ * (Polynomial.C (ε * R) * b₂) := by
              rw [map_mul, ← mul_assoc, mul_left_comm (Polynomial.C R⁻¹), hc, mul_one]
          _ = Polynomial.C R⁻¹ * (H_num - Polynomial.C (ε * R) * b₂) := by ring
          _ = Polynomial.C R⁻¹ * (a₂ * k₂) := by rw [hk₂]
          _ = a₂ * (Polynomial.C R⁻¹ * k₂) := by ring
      have ha12_mon : (a₁ * a₂).Monic := hred1.1.mul hred2.1
      have ha12_deg : (a₁ * a₂).natDegree = 4 := by
        rw [Polynomial.natDegree_mul hred1.1.ne_zero hred2.1.ne_zero, hdeg1, hdeg2]
      have hHt_deg : H_t.natDegree ≤ 3 := by
        have hu_deg : u_t.natDegree ≤ 1 := by dsimp only [u_t]; compute_degree!
        have hv_deg : v_t.natDegree ≤ 1 := by dsimp only [v_t]; compute_degree!
        have h1 : (a₂ * u_t).natDegree ≤ 3 :=
          (Polynomial.natDegree_mul_le).trans (by omega)
        have h2 : (Polynomial.C ε * a₁ * v_t).natDegree ≤ 3 := by
          calc (Polynomial.C ε * a₁ * v_t).natDegree
              ≤ (Polynomial.C ε * a₁).natDegree + v_t.natDegree := Polynomial.natDegree_mul_le
            _ ≤ (Polynomial.C ε).natDegree + a₁.natDegree + v_t.natDegree := by
                gcongr; exact Polynomial.natDegree_mul_le
            _ ≤ 0 + 2 + 1 := by simp [Polynomial.natDegree_C, hdeg1]; omega
        have hnum_deg : H_num.natDegree ≤ 3 :=
          (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)
        calc H_t.natDegree ≤ (Polynomial.C R⁻¹).natDegree + H_num.natDegree :=
            Polynomial.natDegree_mul_le
          _ ≤ 0 + 3 := by simp; omega
      have ha12_dvd : a₁ * a₂ ∣ curvePoly45 ℚ - H_t ^ 2 := by
        have hd1 : a₁ ∣ curvePoly45 ℚ - H_t ^ 2 := by
          have hsq : a₁ ∣ b₁ ^ 2 - H_t ^ 2 := by
            have hneg : a₁ ∣ b₁ - H_t := dvd_neg.mp (by simpa using ha1_div_H)
            rw [show b₁ ^ 2 - H_t ^ 2 = (b₁ - H_t) * (b₁ + H_t) by ring]
            exact dvd_mul_of_dvd_left hneg _
          simpa [sub_add_sub_cancel] using dvd_add hred1.2.2.2 hsq
        have hd2 : a₂ ∣ curvePoly45 ℚ - H_t ^ 2 := by
          have hε2 : (Polynomial.C ε * b₂) ^ 2 = b₂ ^ 2 := by
            rcases hε with rfl | rfl <;> simp
          have hsq : a₂ ∣ (Polynomial.C ε * b₂) ^ 2 - H_t ^ 2 := by
            have hneg : a₂ ∣ Polynomial.C ε * b₂ - H_t := dvd_neg.mp (by simpa using ha2_div_H)
            rw [show (Polynomial.C ε * b₂) ^ 2 - H_t ^ 2 = (Polynomial.C ε * b₂ -
                H_t) * (Polynomial.C ε * b₂ + H_t) by ring]
            exact dvd_mul_of_dvd_left hneg _
          rw [hε2] at hsq
          simpa [sub_add_sub_cancel] using dvd_add hred2.2.2.2 hsq
        exact hcop.mul_dvd hd1 hd2
      refine ⟨hR_ne, ha12_mon, ha12_deg, hHt_deg, ha12_dvd, ?_⟩
      rcases ha1_div_H with ⟨k₁, hk₁⟩
      rcases ha2_div_H with ⟨k₂, hk₂⟩
      have hb1_H : (⟨-b₁, 1⟩ : CoordRing45 ℚ) = ⟨-H_t, 1⟩ + ⟨k₁, 0⟩ * ⟨a₁, 0⟩ := by
        apply QuadraticAlgebra.ext <;> simp
        linear_combination hk₁
      have hb2_H : (⟨-(Polynomial.C ε * b₂), 1⟩ : CoordRing45 ℚ) = ⟨-H_t, 1⟩ + ⟨k₂, 0⟩ * ⟨a₂, 0⟩ :=
          by
        apply QuadraticAlgebra.ext <;> simp
        linear_combination hk₂
      apply le_antisymm
      · rw [j45MumfordIdeal, j45MumfordIdeal, j45MumfordIdeal, Ideal.span_mul_span, Ideal.span_le]
        rintro z ⟨x, hx, y, hy, rfl⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rw [SetLike.mem_coe]
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> dsimp only
        · have : (⟨a₁, 0⟩ : CoordRing45 ℚ) * ⟨a₂, 0⟩ = ⟨a₁ * a₂, 0⟩ := by
            apply QuadraticAlgebra.ext <;> simp
          rw [this]
          exact Ideal.subset_span (Set.mem_insert _ _)
        · rw [hb2_H, mul_add]
          refine Ideal.add_mem _
            (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton
              _))))
            (?_)
          have hmul : (⟨a₁, 0⟩ : CoordRing45 ℚ) * ⟨a₂, 0⟩ = ⟨a₁ * a₂, 0⟩ := by
            apply QuadraticAlgebra.ext <;> simp
          rw [mul_left_comm, hmul]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
        · rw [hb1_H, add_mul]
          refine Ideal.add_mem _
            (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton
              _))))
            (?_)
          have hmul : (⟨a₁, 0⟩ : CoordRing45 ℚ) * ⟨a₂, 0⟩ = ⟨a₁ * a₂, 0⟩ := by
            apply QuadraticAlgebra.ext <;> simp
          rw [mul_assoc, hmul]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
        · rw [hb1_H, hb2_H]
          have hsq : (⟨-H_t, 1⟩ : CoordRing45 ℚ) * ⟨-H_t, 1⟩ ∈
              Ideal.span {(⟨a₁ * a₂, 0⟩ : CoordRing45 ℚ), ⟨-H_t, 1⟩} := by
            rcases ha12_dvd with ⟨q, hq⟩
            have hmem :
                (⟨q, 0⟩ : CoordRing45 ℚ) * ⟨a₁ * a₂, 0⟩ + ⟨-2 * H_t, 0⟩ * ⟨-H_t, 1⟩ ∈
                  Ideal.span {(⟨a₁ * a₂, 0⟩ : CoordRing45 ℚ), ⟨-H_t, 1⟩} :=
              Ideal.add_mem _
                (Ideal.mul_mem_left _ (⟨q,
                  0⟩ : CoordRing45 ℚ) (Ideal.subset_span (Set.mem_insert _ _)))
                (Ideal.mul_mem_left _ (⟨-2 * H_t, 0⟩ : CoordRing45 ℚ)
                  (Ideal.subset_span (Set.mem_insert_of_mem (⟨a₁ * a₂,
                    0⟩ : CoordRing45 ℚ) (Set.mem_singleton _))))
            convert hmem using 1
            apply QuadraticAlgebra.ext
            · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, mul_zero, add_zero,
                mul_one, neg_mul]
              linear_combination hq
            · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_add, mul_zero, zero_mul,
                add_zero, mul_one, one_mul]
              ring
          have h12 : (⟨a₁, 0⟩ : CoordRing45 ℚ) * ⟨a₂, 0⟩ = ⟨a₁ * a₂, 0⟩ := by
            apply QuadraticAlgebra.ext <;> simp
          have ha1_mem : (⟨a₁, 0⟩ : CoordRing45 ℚ) * ⟨-H_t, 1⟩ ∈
              Ideal.span {(⟨a₁ * a₂, 0⟩ : CoordRing45 ℚ), ⟨-H_t, 1⟩} :=
            Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton
              _)))
          have ha2_mem : (⟨-H_t, 1⟩ : CoordRing45 ℚ) * ⟨a₂, 0⟩ ∈
              Ideal.span {(⟨a₁ * a₂, 0⟩ : CoordRing45 ℚ), ⟨-H_t, 1⟩} :=
            Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton
              _)))
          have hprod : (⟨k₁, 0⟩ : CoordRing45 ℚ) * ⟨a₁, 0⟩ * (⟨k₂, 0⟩ * ⟨a₂, 0⟩) ∈
              Ideal.span {(⟨a₁ * a₂, 0⟩ : CoordRing45 ℚ), ⟨-H_t, 1⟩} := by
            rw [show (⟨k₁, 0⟩ : CoordRing45 ℚ) * ⟨a₁, 0⟩ * (⟨k₂, 0⟩ * ⟨a₂, 0⟩) =
                (⟨k₁, 0⟩ * ⟨k₂, 0⟩) * (⟨a₁, 0⟩ * ⟨a₂, 0⟩) by ring, h12]
            exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
          have hexp :
              ((⟨-H_t, 1⟩ : CoordRing45 ℚ) + (⟨k₁, 0⟩ : CoordRing45 ℚ) * (⟨a₁,
                0⟩ : CoordRing45 ℚ)) *
                ((⟨-H_t, 1⟩ : CoordRing45 ℚ) + (⟨k₂, 0⟩ : CoordRing45 ℚ) * (⟨a₂,
                  0⟩ : CoordRing45 ℚ)) =
              (⟨-H_t, 1⟩ : CoordRing45 ℚ) * (⟨-H_t, 1⟩ : CoordRing45 ℚ) +
                (⟨k₂, 0⟩ : CoordRing45 ℚ) * ((⟨-H_t, 1⟩ : CoordRing45 ℚ) * (⟨a₂,
                  0⟩ : CoordRing45 ℚ)) +
                (⟨k₁, 0⟩ : CoordRing45 ℚ) * ((⟨a₁, 0⟩ : CoordRing45 ℚ) * (⟨-H_t,
                  1⟩ : CoordRing45 ℚ)) +
                (⟨k₁, 0⟩ : CoordRing45 ℚ) * (⟨a₁, 0⟩ : CoordRing45 ℚ) *
                  ((⟨k₂, 0⟩ : CoordRing45 ℚ) * (⟨a₂, 0⟩ : CoordRing45 ℚ)) := by ring
          rw [hexp]
          exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ hsq (Ideal.mul_mem_left _ _
              ha2_mem))
            (Ideal.mul_mem_left _ _ ha1_mem)) hprod
      · rw [j45MumfordIdeal, Ideal.span_le]
        rintro z (rfl | rfl) <;> rw [SetLike.mem_coe]
        · have hmem := Ideal.mul_mem_mul
            (Ideal.subset_span (Set.mem_insert (⟨a₁, 0⟩ : CoordRing45 ℚ) {⟨-b₁, 1⟩}))
            (Ideal.subset_span (Set.mem_insert (⟨a₂, 0⟩ : CoordRing45 ℚ) {⟨-(Polynomial.C ε * b₂),
              1⟩}))
          have heq : (⟨a₁, 0⟩ : CoordRing45 ℚ) * ⟨a₂, 0⟩ = ⟨a₁ * a₂, 0⟩ := by
            apply QuadraticAlgebra.ext <;> simp
          rw [← heq]
          exact hmem
        · have hH_in1 : (⟨-H_t, 1⟩ : CoordRing45 ℚ) ∈ j45MumfordIdeal a₁ b₁ := by
            have : (⟨-H_t, 1⟩ : CoordRing45 ℚ) = ⟨-b₁, 1⟩ - ⟨k₁, 0⟩ * ⟨a₁, 0⟩ := by
              linear_combination -hb1_H
            rw [this]
            exact Ideal.sub_mem _
              (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
              (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
          have hH_in2 : (⟨-H_t, 1⟩ : CoordRing45 ℚ) ∈ j45MumfordIdeal a₂ (Polynomial.C ε * b₂) := by
            have : (⟨-H_t, 1⟩ : CoordRing45 ℚ) = ⟨-(Polynomial.C ε * b₂), 1⟩ - ⟨k₂, 0⟩ * ⟨a₂, 0⟩ :=
                by
              linear_combination -hb2_H
            rw [this]
            exact Ideal.sub_mem _
              (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
              (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
          have h1 := Ideal.mul_mem_left _ (⟨Polynomial.C R⁻¹ * L₁, 0⟩ : CoordRing45 ℚ)
            (Ideal.mul_mem_mul hH_in1
              (Ideal.subset_span (Set.mem_insert (⟨a₂, 0⟩ : CoordRing45 ℚ) {⟨-(Polynomial.C ε *
                b₂), 1⟩})))
          have h2 := Ideal.mul_mem_left _ (⟨Polynomial.C R⁻¹ * L₂, 0⟩ : CoordRing45 ℚ)
            (Ideal.mul_mem_mul
              (Ideal.subset_span (Set.mem_insert (⟨a₁, 0⟩ : CoordRing45 ℚ) {⟨-b₁, 1⟩})) hH_in2)
          have hsum := Ideal.add_mem _ h1 h2
          have heq : (⟨Polynomial.C R⁻¹ * L₁, 0⟩ : CoordRing45 ℚ) * (⟨-H_t, 1⟩ * ⟨a₂, 0⟩) +
              ⟨Polynomial.C R⁻¹ * L₂, 0⟩ * (⟨a₁, 0⟩ * ⟨-H_t, 1⟩) = ⟨-H_t, 1⟩ := by
            have hc : Polynomial.C R⁻¹ * Polynomial.C R = 1 := by
              rw [← map_mul, inv_mul_cancel₀ hR_ne, map_one]
            have h1_alg : (⟨Polynomial.C R⁻¹ * L₁, 0⟩ : CoordRing45 ℚ) * (⟨-H_t, 1⟩ * ⟨a₂, 0⟩) +
                ⟨Polynomial.C R⁻¹ * L₂, 0⟩ * (⟨a₁, 0⟩ * ⟨-H_t, 1⟩) =
                ⟨Polynomial.C R⁻¹ * (L₁ * a₂ + L₂ * a₁), 0⟩ * ⟨-H_t, 1⟩ := by
              apply QuadraticAlgebra.ext <;> simp <;> ring
            rw [h1_alg, hL_id, hc]
            apply QuadraticAlgebra.ext <;> simp
          rwa [heq] at hsum
    have rkummerScaleInt45_prop (v : Fin 4 → ℚ) (hv : v ≠ 0) :
        ∃ c : ℚ, c ≠ 0 ∧ ∀ i : Fin 4, (rkummerScaleInt45 v i : ℚ) = c * v i := by
      let L : ℕ := (v 0).den * (v 1).den * (v 2).den * (v 3).den
      let w : Fin 4 → ℤ := fun i => (v i).num * (L / (v i).den : ℕ)
      let g := rkummerGcd45 w
      have hL_pos : 0 < L := by
        have h0 : 0 < (v 0).den := (v 0).pos
        have h1 : 0 < (v 1).den := (v 1).pos
        have h2 : 0 < (v 2).den := (v 2).pos
        have h3 : 0 < (v 3).den := (v 3).pos
        positivity
      have hL_ne : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
      have hdvd_L : ∀ i : Fin 4, (v i).den ∣ L := by
        intro i
        fin_cases i
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
        · exact dvd_mul_left _ _
      have hw_eq : ∀ i : Fin 4, (w i : ℚ) = (L : ℚ) * v i := by
        intro i
        have hdiv : ((L / (v i).den : ℕ) : ℚ) = (L : ℚ) / ((v i).den : ℚ) :=
          Nat.cast_div (hdvd_L i) (Nat.cast_ne_zero.mpr (v i).den_nz)
        have hnum : ((v i).num : ℚ) / ((v i).den : ℚ) = v i := Rat.num_div_den (v i)
        have hw_mul : (w i : ℚ) = ((v i).num : ℚ) * ((L / (v i).den : ℕ) : ℚ) := by
          dsimp [w]
          rw [Int.cast_mul]
          congr 1
        rw [hw_mul, hdiv]
        conv_rhs => rw [← hnum]
        ring
      have hw_ne0 : ∃ i₀ : Fin 4, w i₀ ≠ 0 := by
        by_contra h
        push Not at h
        apply hv
        ext i
        have hwi := congrArg (Int.cast : ℤ → ℚ) (h i)
        rw [hw_eq i, Int.cast_zero] at hwi
        exact (mul_eq_zero.mp hwi).resolve_left hL_ne
      have hg_ne0 : g ≠ 0 := by
        rcases hw_ne0 with ⟨i₀, hi₀⟩
        have ha : (w i₀).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hi₀
        intro hg0
        dsimp [g, rkummerGcd45] at hg0
        rw [Nat.gcd_eq_zero_iff, Nat.gcd_eq_zero_iff, Nat.gcd_eq_zero_iff] at hg0
        fin_cases i₀ <;> simp_all
      have hg_dvd : ∀ i : Fin 4, (g : ℤ) ∣ w i := by
        intro i
        refine Int.natCast_dvd.mpr ?_
        dsimp [g, rkummerGcd45]
        fin_cases i
        · exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
        · exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
        · exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
        · exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
      refine ⟨(L : ℚ) / (g : ℚ), div_ne_zero hL_ne (Nat.cast_ne_zero.mpr hg_ne0), ?_⟩
      intro i
      change ((if g = 0 then (0 : Fin 4 → ℤ) else fun j => w j / (g : ℤ)) i : ℚ) = _
      rw [if_neg hg_ne0]
      have hcast : ((w i / (g : ℤ) : ℤ) : ℚ) = (w i : ℚ) / (g : ℚ) := by
        rcases hg_dvd i with ⟨k, hk⟩
        have hgq : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hg_ne0
        rw [hk, Int.mul_ediv_cancel_left _ hgq]
        push_cast
        have hgqq : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_ne0
        field_simp [hgqq]
      rw [hcast, hw_eq i]
      ring
    have rkummerRat45_ne_zero {a b : Polynomial ℚ} (hdeg : a.natDegree ≤ 2) :
        rkummerRat45 a b ≠ 0 := by
      intro h0
      by_cases h_0 : a.natDegree = 0
      · have := congrFun h0 3; simp [rkummerRat45, h_0] at this
      · by_cases h_1 : a.natDegree = 1
        · have := congrFun h0 1; simp [rkummerRat45, h_1] at this
        · have h_2 : a.natDegree = 2 := by omega
          have := congrFun h0 0; simp [rkummerRat45, h_2] at this
    have reduced_mumford_elim (a b : Polynomial ℚ)
        (hred : IsReducedMumford45 a b) (hdeg : a.natDegree = 2) :
        let s₁ := -a.coeff 1
        let s₂ := a.coeff 0
        let b₁ := b.coeff 1
        let b₀ := b.coeff 0
        let x₄ := (1 / 5 : ℚ) * b₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)
        a = Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ ∧
        b = Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀ ∧
        b₁ ^ 2 = 5 * (x₄ + s₁ * (s₁ ^ 2 - s₂ - 5)) ∧
        2 * b₁ * b₀ = (5 * s₁ ^ 4 - (15 * s₂ + 25) * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ +
          20) - s₁ * b₁ ^ 2 ∧
        b₀ ^ 2 = (-5 * s₂ * s₁ ^ 3 + (10 * s₂ ^ 2 + 25 * s₂) * s₁ + 25) + s₂ * b₁ ^ 2 ∧
        (let k1 := (1 : ℚ); let k2 := s₁; let k3 := s₂; let k4 := x₄
         16 * k1^4 + 100 * k1^3 * k2 + 40 * k1^3 * k3 - 20 * k1^3 * k4 +
           20 * k1^2 * k2 * k3 - 8 * k1^2 * k2 * k4 +
         33 * k1^2 * k3^2 - 20 * k1 * k2^3 - 16 * k1 * k2^2 * k3 + 10 * k1 * k2 * k3 * k4 +
           10 * k1 * k3^3 -
         4 * k1 * k3 * k4^2 + k2^2 * k4^2 - 2 * k2 * k3^2 * k4 + k3^4 = 0) := by
      intro s₁ s₂ b₁ b₀ x₄
      have ha_eq : a = Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ := by
        ext n
        rcases lt_or_ge n 3 with hn | hn
        · interval_cases n <;> simp [s₁, s₂, Polynomial.coeff_X_pow, Polynomial.coeff_X,
            Polynomial.coeff_C]
          simpa [hdeg] using hred.1.coeff_natDegree
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
            show n ≠ 2 by omega, show (1 : ℕ) ≠ n by omega, show n ≠ 0 by omega]
      have hb_deg : b.degree < (2 : ℕ) := by
        have := hred.2.2.1
        rwa [Polynomial.degree_eq_natDegree hred.1.ne_zero, hdeg] at this
      have hb_nat : b.natDegree ≤ 1 := by
        by_cases hb0 : b = 0
        · simp [hb0]
        · rw [Polynomial.degree_eq_natDegree hb0] at hb_deg
          exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hb_deg)
      have hb_eq : b = Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀ :=
        Polynomial.eq_X_add_C_of_natDegree_le_one hb_nat
      set Q : Polynomial ℚ :=
        5 * Polynomial.X ^ 3 + Polynomial.C (5 * s₁) * Polynomial.X ^ 2 +
        Polynomial.C (5 * s₁ ^ 2 - 5 * s₂ - 25) * Polynomial.X +
        Polynomial.C (5 * s₁ ^ 3 - 10 * s₁ * s₂ - 25 * s₁ - b₁ ^ 2)
      set r₁ : ℚ := (5 * s₁ ^ 4 - (15 * s₂ + 25) * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ +
          20) - s₁ * b₁ ^ 2 - 2 * b₁ * b₀
      set r₀ : ℚ := (-5 * s₂ * s₁ ^ 3 + (10 * s₂ ^ 2 + 25 * s₂) * s₁ + 25) + s₂ * b₁ ^ 2 - b₀ ^ 2
      set rem : Polynomial ℚ := Polynomial.C r₁ * Polynomial.X + Polynomial.C r₀
      have hdiv_id : curvePoly45 ℚ - b ^ 2 = a * Q + rem := by
        rw [ha_eq, hb_eq]
        dsimp only [curvePoly45, polyF45, Q, rem, r₁, r₀]
        simp only [map_neg, map_add, map_sub, map_mul, map_pow, map_ofNat]
        ring
      have hdvd_rem : a ∣ rem := by
        have h1 : a ∣ curvePoly45 ℚ - b ^ 2 := hred.2.2.2
        rw [hdiv_id] at h1
        exact (dvd_add_right (dvd_mul_right a Q)).mp h1
      have hrem_deg : rem.natDegree < a.natDegree := by
        have hrem_le : rem.natDegree ≤ 1 := by dsimp only [rem]; compute_degree!
        omega
      have hrem_zero : rem = 0 := by
        rcases hdvd_rem with ⟨k, hk⟩
        by_contra hne
        have hk0 : k ≠ 0 := by intro hk0; rw [hk0, mul_zero] at hk; exact hne hk
        have hmul_deg := Polynomial.natDegree_mul hred.1.ne_zero hk0
        rw [← hk] at hmul_deg
        omega
      have hr1 : r₁ = 0 := by
        have h := congrArg (fun p : Polynomial ℚ => p.coeff 1) hrem_zero
        simpa [rem, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] using h
      have hr0 : r₀ = 0 := by
        have h := congrArg (fun p : Polynomial ℚ => p.coeff 0) hrem_zero
        simpa [rem, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] using h
      have h2b1b0 : 2 * b₁ * b₀ = (5 * s₁ ^ 4 - (15 * s₂ + 25) * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ +
          20) - s₁ * b₁ ^ 2 := by
        linarith [hr1]
      have hb0sq : b₀ ^ 2 = (-5 * s₂ * s₁ ^ 3 + (10 * s₂ ^ 2 + 25 * s₂) * s₁ + 25) + s₂ * b₁ ^ 2 :=
          by
        linarith [hr0]
      have hb1sq : b₁ ^ 2 = 5 * (x₄ + s₁ * (s₁ ^ 2 - s₂ - 5)) := by dsimp only [x₄]; ring
      have hkx : 16 * 1^4 + 100 * 1^3 * s₁ + 40 * 1^3 * s₂ - 20 * 1^3 * x₄ +
          20 * 1^2 * s₁ * s₂ - 8 * 1^2 * s₁ * x₄ +
          33 * 1^2 * s₂^2 - 20 * 1 * s₁^3 - 16 * 1 * s₁^2 * s₂ + 10 * 1 * s₁ * s₂ * x₄ +
            10 * 1 * s₂^3 -
          4 * 1 * s₂ * x₄^2 + s₁^2 * x₄^2 - 2 * s₁ * s₂^2 * x₄ + s₂^4 = 0 := by
        have h0 : (2 * b₁ * b₀) ^ 2 - 4 * (b₁ ^ 2) * (b₀ ^ 2) = 0 := by ring
        have h25 : (2 * b₁ * b₀) ^ 2 - 4 * (b₁ ^ 2) * (b₀ ^ 2) =
            25 * (16 * 1^4 + 100 * 1^3 * s₁ + 40 * 1^3 * s₂ - 20 * 1^3 * x₄ +
              20 * 1^2 * s₁ * s₂ - 8 * 1^2 * s₁ * x₄ +
              33 * 1^2 * s₂^2 - 20 * 1 * s₁^3 - 16 * 1 * s₁^2 * s₂ + 10 * 1 * s₁ * s₂ * x₄ +
                10 * 1 * s₂^3 -
              4 * 1 * s₂ * x₄^2 + s₁^2 * x₄^2 - 2 * s₁ * s₂^2 * x₄ + s₂^4) := by
          rw [h2b1b0, hb0sq, hb1sq]; ring
        linarith only [h0, h25]
      exact ⟨ha_eq, hb_eq, hb1sq, h2b1b0, hb0sq, hkx⟩
    have j45ClassOfIdeal_add {D₁ D₂ : J45 ℚ} {I₁ I₂ : Ideal (CoordRing45 ℚ)}
        (h1 : j45ClassOfIdeal D₁ I₁) (h2 : j45ClassOfIdeal D₂ I₂) :
        j45ClassOfIdeal (D₁ + D₂) (I₁ * I₂) := by
      rcases h1 with ⟨U₁, hU₁, rfl⟩
      rcases h2 with ⟨U₂, hU₂, rfl⟩
      refine ⟨U₁ * U₂, ?_, ?_⟩
      · rw [Units.val_mul, hU₁, hU₂, FractionalIdeal.coeIdeal_mul]
      · change Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U₁) +
          Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U₂) =
            Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 ℚ)) (U₁ * U₂))
        rw [map_mul]
        rfl
    have classOfIdeal_mul_principal (h_isded : IsDedekindDomain (CoordRing45 ℚ))
        (D : J45 ℚ) (I J : Ideal (CoordRing45 ℚ)) (x y : CoordRing45 ℚ)
        (hx : x ≠ 0) (hy : y ≠ 0)
        (hIJ : Ideal.span {x} * I = Ideal.span {y} * J)
        (hI : j45ClassOfIdeal D I) : j45ClassOfIdeal D J := by
      rcases hI with ⟨U, hU_coe, hD⟩
      let S := nonZeroDivisors (CoordRing45 ℚ)
      let K := FractionRing (CoordRing45 ℚ)
      have hx_map : algebraMap (CoordRing45 ℚ) K x ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hx
      have hy_map : algebraMap (CoordRing45 ℚ) K y ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hy
      let Px : (FractionalIdeal S K)ˣ := Units.mkOfMulEqOne
        (FractionalIdeal.spanSingleton S (algebraMap (CoordRing45 ℚ) K x))
        (FractionalIdeal.spanSingleton S (algebraMap (CoordRing45 ℚ) K x)⁻¹)
        (by rw [FractionalIdeal.spanSingleton_mul_spanSingleton, mul_inv_cancel₀ hx_map,
          FractionalIdeal.spanSingleton_one])
      let Py : (FractionalIdeal S K)ˣ := Units.mkOfMulEqOne
        (FractionalIdeal.spanSingleton S (algebraMap (CoordRing45 ℚ) K y))
        (FractionalIdeal.spanSingleton S (algebraMap (CoordRing45 ℚ) K y)⁻¹)
        (by rw [FractionalIdeal.spanSingleton_mul_spanSingleton, mul_inv_cancel₀ hy_map,
          FractionalIdeal.spanSingleton_one])
      have hPx1 : ClassGroup.mk (FractionRing (CoordRing45 ℚ)) Px = 1 :=
        (ClassGroup.mk_eq_one_of_coe_ideal (FractionalIdeal.coeIdeal_span_singleton x).symm).mpr ⟨x,
          hx, rfl⟩
      have hPy1 : ClassGroup.mk (FractionRing (CoordRing45 ℚ)) Py = 1 :=
        (ClassGroup.mk_eq_one_of_coe_ideal (FractionalIdeal.coeIdeal_span_singleton y).symm).mpr ⟨y,
          hy, rfl⟩
      let V : (FractionalIdeal S K)ˣ := Py⁻¹ * Px * U
      refine ⟨V, ?_, ?_⟩
      · have hmul_coe : (Py : FractionalIdeal S K) * (J : FractionalIdeal S K) =
            (Px : FractionalIdeal S K) * (U : FractionalIdeal S K) := by
          have h1 : (Py : FractionalIdeal S K) =
              ((Ideal.span {y} : Ideal (CoordRing45 ℚ)) : FractionalIdeal S K) :=
            (FractionalIdeal.coeIdeal_span_singleton y).symm
          have h2 : (Px : FractionalIdeal S K) =
              ((Ideal.span {x} : Ideal (CoordRing45 ℚ)) : FractionalIdeal S K) :=
            (FractionalIdeal.coeIdeal_span_singleton x).symm
          rw [h1, h2, hU_coe, ← FractionalIdeal.coeIdeal_mul, ← FractionalIdeal.coeIdeal_mul, hIJ]
        have hV_coe : (V : FractionalIdeal S K) =
            ((Py⁻¹ : (FractionalIdeal S K)ˣ) : FractionalIdeal S K) *
            ((Px : FractionalIdeal S K) * (U : FractionalIdeal S K)) := by
          change ((Py⁻¹ * Px * U : (FractionalIdeal S K)ˣ) : FractionalIdeal S K) = _
          rw [Units.val_mul, Units.val_mul, mul_assoc]
        rw [hV_coe, ← hmul_coe, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            one_mul]
      · rw [hD]
        congr 1
        dsimp [V]
        rw [map_mul, map_mul, map_inv, hPx1, hPy1, inv_one, one_mul, one_mul]
    by
      dsimp only
      set p₁ := j45MumfordPair45 h_mum D₁
      set p₂ := j45MumfordPair45 h_mum D₂
      set s₁ : ℚ := -p₁.1.coeff 1
      set s₂ : ℚ := p₁.1.coeff 0
      set b₁c : ℚ := p₁.2.coeff 1
      set b₀c : ℚ := p₁.2.coeff 0
      set t₁ : ℚ := -p₂.1.coeff 1
      set t₂ : ℚ := p₂.1.coeff 0
      set d₁c : ℚ := p₂.2.coeff 1
      set d₀c : ℚ := p₂.2.coeff 0
      set α₁ : ℚ := s₁ - t₁
      set α₀ : ℚ := t₂ - s₂
      set R : ℚ := α₁ ^ 2 * s₂ + α₁ * α₀ * s₁ + α₀ ^ 2
      set X : Fin 4 → ℚ := ![1, s₁, s₂, (1 / 5 : ℚ) * b₁c ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)]
      set Y : Fin 4 → ℚ := ![1, t₁, t₂, (1 / 5 : ℚ) * d₁c ^ 2 - t₁ * (t₁ ^ 2 - t₂ - 5)]
      have hspec1 : IsReducedMumford45 p₁.1 p₁.2 ∧ j45ClassOfIdeal D₁ (j45MumfordIdeal p₁.1 p₁.2) :=
        Classical.choose_spec (h_mum.2.2.2 D₁).exists
      have hspec2 : IsReducedMumford45 p₂.1 p₂.2 ∧ j45ClassOfIdeal D₂ (j45MumfordIdeal p₂.1 p₂.2) :=
        Classical.choose_spec (h_mum.2.2.2 D₂).exists
      obtain ⟨ha1, _, _, h2b1b0, hb0sq, _⟩ := reduced_mumford_elim p₁.1 p₁.2 hspec1.1 hdeg1
      obtain ⟨ha2, _, _, h2d1d0, hd0sq, _⟩ := reduced_mumford_elim p₂.1 p₂.2 hspec2.1 hdeg2
      have hA_expand : p₁.1 * p₂.1 = Polynomial.X ^ 4 - Polynomial.C (s₁ + t₁) * Polynomial.X ^ 3 +
          Polynomial.C (s₂ + t₂ + s₁ * t₁) * Polynomial.X ^ 2 -
          Polynomial.C (s₁ * t₂ + t₁ * s₂) * Polynomial.X + Polynomial.C (s₂ * t₂) := by
        rw [ha1, ha2]
        simp only [map_add, map_mul]
        ring
      have hE1 : -(p₁.1 * p₂.1).coeff 3 = s₁ + t₁ := by
        rw [hA_expand]
        simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
        norm_num
      have hE2 : (p₁.1 * p₂.1).coeff 2 = s₂ + t₂ + s₁ * t₁ := by
        rw [hA_expand]
        simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
        norm_num
      have h_add_vec : ∀ (ε : ℚ), ε = 1 ∨ ε = -1 →
          R ≠ 0 ∧ ∃ rε : ℚ, ∀ t : Fin 4,
            (rkummerMap45 h_mum (if ε = 1 then D₁ + D₂ else D₁ - D₂) t : ℚ) =
              rε * j45CoprimeU4 s₁ s₂ b₁c b₀c t₁ t₂ d₁c d₀c ε t := by
        intro ε hε
        have hcrt :=
            test_coprime_crt_and_comp p₁.1 p₁.2 p₂.1 p₂.2 hspec1.1 hspec2.1 hdeg1 hdeg2 hcop ε hε
        dsimp only at hcrt
        obtain ⟨hR_ne, hA_mon, hA_deg, hH_deg, hA_dvd, hI_mul⟩ := hcrt
        refine ⟨hR_ne, ?_⟩
        set u₁ := b₁c * α₀ - b₀c * α₁
        set u₀ := b₁c * α₁ * s₂ + b₀c * (α₁ * s₁ + α₀)
        set v₁ := -d₁c * α₀ + d₀c * α₁
        set v₀ := -d₁c * α₁ * t₂ - d₀c * (α₁ * t₁ + α₀)
        set H_t : Polynomial ℚ := Polynomial.C R⁻¹ *
          (p₂.1 * (Polynomial.C u₁ * Polynomial.X + Polynomial.C u₀) +
           Polynomial.C ε * p₁.1 * (Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀))
        set Dε : J45 ℚ := if ε = 1 then D₁ + D₂ else D₁ - D₂
        have hcls2 : j45ClassOfIdeal (if ε =
            1 then D₂ else -D₂) (j45MumfordIdeal p₂.1 (Polynomial.C ε * p₂.2)) := by
          rcases hε with rfl | rfl
          · simp only [↓reduceIte, map_one, one_mul]
            exact hspec2.2
          · have hne : (-1 : ℚ) ≠ 1 := by norm_num
            simp only [hne, ↓reduceIte, map_neg, map_one, neg_mul, one_mul]
            exact test_pair_neg h_mum D₂
        have hcls_add : j45ClassOfIdeal Dε (j45MumfordIdeal (p₁.1 * p₂.1) H_t) := by
          have hD_eq : Dε = D₁ + (if ε = 1 then D₂ else -D₂) := by
            rcases hε with rfl | rfl
            · simp [Dε]
            · have hne : (-1 : ℚ) ≠ 1 := by norm_num
              simp [Dε, hne, sub_eq_add_neg]
          rw [hD_eq, ← hI_mul]
          exact j45ClassOfIdeal_add hspec1.2 hcls2
        have hdeg4 := deg4_extract (p₁.1 * p₂.1) H_t hA_mon hA_deg hH_deg hA_dvd
        dsimp only at hdeg4
        obtain ⟨_, _, a_new, ℓ, α, ha_mon, ha_ge1, ha_le2, hℓ_ne, hα_ne, hH_fac, hred_new,
            hvec_new⟩ := hdeg4
        have hred_eq := test_reduce_equiv (p₁.1 * p₂.1) a_new H_t ℓ hℓ_ne hH_fac
        have hdiv_mod : a_new ∣ (-H_t) - (-H_t) %ₘ a_new := by
          have h := Polynomial.modByMonic_add_div (-H_t) a_new
          exact ⟨(-H_t) /ₘ a_new, by linear_combination -h⟩
        rw [test_cong a_new (-H_t) ((-H_t) %ₘ a_new) hdiv_mod] at hred_eq
        have hx_ne : (⟨a_new, 0⟩ : CoordRing45 ℚ) ≠ 0 := by
          intro h0
          have hre := congrArg QuadraticAlgebra.re h0
          dsimp only at hre
          exact ha_mon.ne_zero hre
        have hy_ne : (⟨-H_t, 1⟩ : CoordRing45 ℚ) ≠ 0 := by
          intro h0
          have him := congrArg QuadraticAlgebra.im h0
          dsimp only at him
          exact one_ne_zero him
        have hcls_new : j45ClassOfIdeal Dε (j45MumfordIdeal a_new ((-H_t) %ₘ a_new)) :=
          classOfIdeal_mul_principal h_mum.1 Dε _ _ _ _ hx_ne hy_ne hred_eq hcls_add
        have hpair_eq : j45MumfordPair45 h_mum Dε = (a_new, (-H_t) %ₘ a_new) := by
          have hspec_e : IsReducedMumford45 (j45MumfordPair45 h_mum Dε).1 (j45MumfordPair45 h_mum
              Dε).2 ∧
              j45ClassOfIdeal Dε (j45MumfordIdeal (j45MumfordPair45 h_mum Dε).1 (j45MumfordPair45
                h_mum Dε).2) :=
            Classical.choose_spec (h_mum.2.2.2 Dε).exists
          exact (h_mum.2.2.2 Dε).unique hspec_e ⟨hred_new, hcls_new⟩
        obtain ⟨c_sc, _, hc_sc⟩ := rkummerScaleInt45_prop (rkummerRat45 a_new ((-H_t) %ₘ a_new))
          (rkummerRat45_ne_zero ha_le2)
        set C₃ : ℚ := u₁ + ε * v₁
        set C₂ : ℚ := (u₀ - t₁ * u₁) + ε * (v₀ - s₁ * v₁)
        set C₁ : ℚ := (t₂ * u₁ - t₁ * u₀) + ε * (s₂ * v₁ - s₁ * v₀)
        have hH_expand :
            p₂.1 * (Polynomial.C u₁ * Polynomial.X + Polynomial.C u₀) +
            Polynomial.C ε * p₁.1 * (Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀) =
            Polynomial.C C₃ * Polynomial.X ^ 3 +
            Polynomial.C C₂ * Polynomial.X ^ 2 +
            Polynomial.C C₁ * Polynomial.X +
            Polynomial.C (t₂ * u₀ + ε * s₂ * v₀) := by
          rw [ha1, ha2]
          dsimp only [C₃, C₂, C₁]
          simp only [map_add, map_sub, map_mul]
          ring
        have hRc3 : R * H_t.coeff 3 = C₃ := by
          dsimp only [H_t]
          rw [hH_expand, Polynomial.coeff_C_mul]
          have hcf : (Polynomial.C C₃ * Polynomial.X ^ 3 + Polynomial.C C₂ * Polynomial.X ^ 2 +
              Polynomial.C C₁ * Polynomial.X + Polynomial.C (t₂ * u₀ + ε * s₂ * v₀)).coeff 3 =
                C₃ := by
            simp [Polynomial.coeff_X_pow]
          rw [hcf, ← mul_assoc, mul_inv_cancel₀ hR_ne, one_mul]
        have hRc2 : R * H_t.coeff 2 = C₂ := by
          dsimp only [H_t]
          rw [hH_expand, Polynomial.coeff_C_mul]
          have hcf : (Polynomial.C C₃ * Polynomial.X ^ 3 + Polynomial.C C₂ * Polynomial.X ^ 2 +
              Polynomial.C C₁ * Polynomial.X + Polynomial.C (t₂ * u₀ + ε * s₂ * v₀)).coeff 2 =
                C₂ := by
            simp [Polynomial.coeff_X_pow]
          rw [hcf, ← mul_assoc, mul_inv_cancel₀ hR_ne, one_mul]
        have hRc1 : R * H_t.coeff 1 = C₁ := by
          dsimp only [H_t]
          rw [hH_expand, Polynomial.coeff_C_mul]
          have hcf : (Polynomial.C C₃ * Polynomial.X ^ 3 + Polynomial.C C₂ * Polynomial.X ^ 2 +
              Polynomial.C C₁ * Polynomial.X + Polynomial.C (t₂ * u₀ + ε * s₂ * v₀)).coeff 1 =
                C₁ := by
            simp [Polynomial.coeff_X_pow, Polynomial.coeff_C]
          rw [hcf, ← mul_assoc, mul_inv_cancel₀ hR_ne, one_mul]
        have hR2_match : ∀ t : Fin 4,
            R ^ 2 * (α * rkummerRat45 a_new ((-H_t) %ₘ a_new) t) =
              j45CoprimeU4 s₁ s₂ b₁c b₀c t₁ t₂ d₁c d₀c ε t := by
          have hcore : ∀ (e1 e2 c3 c2 c1 R' C3' C2' C1' : ℚ),
              R' ≠ 0 → R' * c3 = C3' → R' * c2 = C2' → R' * c1 = C1' →
              (R' ^ 2 * (c3 ^ 2) = C3' ^ 2) ∧
              (R' ^ 2 * (5 - 2 * c3 * c2 - e1 * c3 ^ 2) = 5 * R' ^ 2 - 2 * C3' * C2' -
                e1 * C3' ^ 2) ∧
              (R' ^ 2 * (c2 ^ 2 + 2 * c3 * c1 - e1 * (5 - 2 * c3 * c2 - e1 * c3 ^ 2) -
                e2 * c3 ^ 2) =
                C2' ^ 2 + 2 * C3' * C1' - e1 * (5 * R' ^ 2 - 2 * C3' * C2' - e1 * C3' ^ 2) -
                  e2 * C3' ^ 2) ∧
              (R' ^ 2 * ((e1 * c2 * c3 + e2 * c3 ^ 2 - c1 * c3 + c2 ^ 2) ^ 2 / 5 +
                  (-e1 * e2 * c3 ^ 2 - e1 * c2 ^ 2 - 5 * e1 * c3 ^ 2 + 5 * e2 -
                    4 * e2 * c2 * c3 + 25 + 2 * c1 * c2 - 10 * c2 * c3)) =
                (e1 * C2' * C3' + e2 * C3' ^ 2 - C1' * C3' + C2' ^ 2) ^ 2 / (5 * R' ^ 2) +
                  (-e1 * e2 * C3' ^ 2 - e1 * C2' ^ 2 - 5 * e1 * C3' ^ 2 + 5 * e2 * R' ^ 2 -
                    4 * e2 * C2' * C3' + 25 * R' ^ 2 + 2 * C1' * C2' - 10 * C2' * C3')) := by
            intro e1 e2 c3 c2 c1 R' C3' C2' C1' hR0 h3 h2' h1'
            subst h3; subst h2'; subst h1'
            refine ⟨by ring, by ring, by ring, ?_⟩
            field_simp [hR0]
          have hm := hcore (s₁ + t₁) (s₂ + t₂ + s₁ * t₁) (H_t.coeff 3) (H_t.coeff 2) (H_t.coeff 1)
            R C₃ C₂ C₁ hR_ne hRc3 hRc2 hRc1
          intro t
          rw [hvec_new t]
          fin_cases t
          · change R ^ 2 * (H_t.coeff 3 ^ 2) = C₃ ^ 2
            exact hm.1
          · change R ^ 2 * (5 - 2 * H_t.coeff 3 * H_t.coeff 2 - -(p₁.1 * p₂.1).coeff 3 *
              H_t.coeff 3 ^ 2) =
              5 * R ^ 2 - 2 * C₃ * C₂ - (s₁ + t₁) * C₃ ^ 2
            rw [hE1]; exact hm.2.1
          · change R ^ 2 * (H_t.coeff 2 ^ 2 + 2 * H_t.coeff 3 * H_t.coeff 1 -
                -(p₁.1 * p₂.1).coeff 3 * (5 - 2 * H_t.coeff 3 * H_t.coeff 2 -
                  -(p₁.1 * p₂.1).coeff 3 * H_t.coeff 3 ^ 2) -
                (p₁.1 * p₂.1).coeff 2 * H_t.coeff 3 ^ 2) =
              C₂ ^ 2 + 2 * C₃ * C₁ - (s₁ + t₁) * (5 * R ^ 2 - 2 * C₃ * C₂ - (s₁ + t₁) * C₃ ^ 2) -
                (s₂ + t₂ + s₁ * t₁) * C₃ ^ 2
            rw [hE1, hE2]; exact hm.2.2.1
          · change R ^ 2 * ((-(p₁.1 * p₂.1).coeff 3 * H_t.coeff 2 * H_t.coeff 3 +
                  (p₁.1 * p₂.1).coeff 2 * H_t.coeff 3 ^ 2 - H_t.coeff 1 * H_t.coeff 3 +
                    H_t.coeff 2 ^ 2) ^ 2 / 5 +
                (-(-(p₁.1 * p₂.1).coeff 3) * (p₁.1 * p₂.1).coeff 2 * H_t.coeff 3 ^ 2 -
                  -(p₁.1 * p₂.1).coeff 3 * H_t.coeff 2 ^ 2 - 5 * -(p₁.1 * p₂.1).coeff 3 *
                    H_t.coeff 3 ^ 2 +
                  5 * (p₁.1 * p₂.1).coeff 2 - 4 * (p₁.1 * p₂.1).coeff 2 * H_t.coeff 2 *
                    H_t.coeff 3 + 25 +
                  2 * H_t.coeff 1 * H_t.coeff 2 - 10 * H_t.coeff 2 * H_t.coeff 3)) =
              ((s₁ + t₁) * C₂ * C₃ + (s₂ + t₂ + s₁ * t₁) * C₃ ^ 2 - C₁ * C₃ +
                C₂ ^ 2) ^ 2 / (5 * R ^ 2) +
                (-(s₁ + t₁) * (s₂ + t₂ + s₁ * t₁) * C₃ ^ 2 - (s₁ + t₁) * C₂ ^ 2 - 5 * (s₁ +
                  t₁) * C₃ ^ 2 +
                  5 * (s₂ + t₂ + s₁ * t₁) * R ^ 2 - 4 * (s₂ + t₂ + s₁ * t₁) * C₂ * C₃ + 25 * R ^ 2 +
                  2 * C₁ * C₂ - 10 * C₂ * C₃)
            rw [hE1, hE2]; exact hm.2.2.2
        refine ⟨c_sc * (α * R ^ 2)⁻¹, ?_⟩
        intro t
        have hmap : (rkummerMap45 h_mum Dε t : ℚ) = c_sc *
            rkummerRat45 a_new ((-H_t) %ₘ a_new) t := by
          dsimp only [rkummerMap45]
          rw [hpair_eq]
          exact hc_sc t
        rw [hmap, ← hR2_match t]
        have hαR : α * R ^ 2 ≠ 0 := mul_ne_zero hα_ne (pow_ne_zero 2 hR_ne)
        calc c_sc * rkummerRat45 a_new ((-H_t) %ₘ a_new) t
            = c_sc * ((α * R ^ 2) * (α * R ^ 2)⁻¹) * rkummerRat45 a_new ((-H_t) %ₘ a_new) t := by
              rw [mul_inv_cancel₀ hαR, mul_one]
          _ = c_sc * (α * R ^ 2)⁻¹ * (R ^ 2 * (α * rkummerRat45 a_new ((-H_t) %ₘ a_new) t)) := by
              ring
      have hplus := h_add_vec 1 (Or.inl rfl)
      have hminus := h_add_vec (-1) (Or.inr rfl)
      simp only [↓reduceIte, show (-1 : ℚ) ≠ 1 by norm_num] at hplus hminus
      obtain ⟨hR_ne, rp, hrp⟩ := hplus
      obtain ⟨_, rm, hrm⟩ := hminus
      have hrat1 : rkummerRat45 p₁.1 p₁.2 = X := by
        dsimp only [rkummerRat45]
        simp only [hdeg1, ↓reduceIte]
        rfl
      have hrat2 : rkummerRat45 p₂.1 p₂.2 = Y := by
        dsimp only [rkummerRat45]
        simp only [hdeg2, ↓reduceIte]
        rfl
      obtain ⟨c₁, hc₁_ne, hc₁⟩ := rkummerScaleInt45_prop (rkummerRat45 p₁.1 p₁.2)
        (rkummerRat45_ne_zero (by omega))
      obtain ⟨c₂, hc₂_ne, hc₂⟩ := rkummerScaleInt45_prop (rkummerRat45 p₂.1 p₂.2)
        (rkummerRat45_ne_zero (by omega))
      refine ⟨hR_ne, ?_, ?_, ?_, ?_, rp, rm, c₁, c₂, hc₁_ne, hc₂_ne, hrp, hrm, ?_, ?_⟩
      · linear_combination h2b1b0
      · linear_combination hb0sq
      · linear_combination h2d1d0
      · linear_combination hd0sq
      · intro t; dsimp only [rkummerMap45]; rw [hc₁ t, hrat1]
      · intro t; dsimp only [rkummerMap45]; rw [hc₂ t, hrat2]

end SingmastersConjecture
