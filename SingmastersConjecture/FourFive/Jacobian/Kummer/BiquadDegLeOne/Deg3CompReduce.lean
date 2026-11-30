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
theorem j45_mumford_deg3_comp_and_reduce (h_mum : J45MumfordRep ℚ) :
    (∀ v : Fin 4 → ℚ, v ≠ 0 →
      ∃ α : ℚ, α ≠ 0 ∧ ∀ i : Fin 4, (rkummerScaleInt45 v i : ℚ) = α * v i) ∧
    ((∀ D : J45 ℚ,
        IsReducedMumford45 (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2 ∧
        rkummerRat45 (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2 ≠ 0 ∧
        j45MumfordPair45 h_mum (-D) =
          ((j45MumfordPair45 h_mum D).1, -(j45MumfordPair45 h_mum D).2)) ∧
     (∀ D₁ D₂ : J45 ℚ,
        j45MumfordPair45 h_mum D₁ = j45MumfordPair45 h_mum D₂ → D₁ = D₂)) ∧
    (∀ (D₁ D₂ : J45 ℚ) (A H : Polynomial ℚ),
      IsReducedMumford45 A H →
      (j45MumfordPair45 h_mum D₁).1 * (j45MumfordPair45 h_mum D₂).1 = A →
      (j45MumfordPair45 h_mum D₁).1 ∣ H - (j45MumfordPair45 h_mum D₁).2 →
      (j45MumfordPair45 h_mum D₂).1 ∣ H - (j45MumfordPair45 h_mum D₂).2 →
      j45MumfordPair45 h_mum (D₁ + D₂) = (A, H)) ∧
    (∀ (D₁ D₂ : J45 ℚ) (a_rem : Polynomial ℚ),
      a_rem.Monic → a_rem.natDegree ≤ 2 →
      (j45MumfordPair45 h_mum D₁).1 = (j45MumfordPair45 h_mum D₂).1 * a_rem →
      (j45MumfordPair45 h_mum D₂).1 ∣
        (j45MumfordPair45 h_mum D₁).2 - (j45MumfordPair45 h_mum D₂).2 →
      j45MumfordPair45 h_mum (D₁ - D₂) =
        (a_rem, (j45MumfordPair45 h_mum D₁).2 %ₘ a_rem)) ∧
    (∀ (D₁ D₂ : J45 ℚ) (A H_num : Polynomial ℚ) (E₁ E₂ E₃ c₂ c₁ c₀ d_den : ℚ),
      let z₁ := 5 * d_den ^ 2
      let z₂ := c₂ ^ 2 - 5 * d_den ^ 2 * E₁
      let z₃ := -25 * d_den ^ 2 - 2 * c₂ * c₁ - E₁ * z₂ - 5 * d_den ^ 2 * E₂
      let z₄ := 5 * E₁ * E₂ * d_den ^ 2 - E₂ * c₂ ^ 2 + c₁ ^ 2
      A = Polynomial.X ^ 3 - Polynomial.C E₁ * Polynomial.X ^ 2 +
        Polynomial.C E₂ * Polynomial.X - Polynomial.C E₃ →
      H_num = Polynomial.C c₂ * Polynomial.X ^ 2 +
        Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀ →
      d_den ≠ 0 →
      (j45MumfordPair45 h_mum D₁).1 * (j45MumfordPair45 h_mum D₂).1 = A →
      (j45MumfordPair45 h_mum D₁).1 ∣ H_num - Polynomial.C d_den * (j45MumfordPair45 h_mum D₁).2 →
      (j45MumfordPair45 h_mum D₂).1 ∣ H_num - Polynomial.C d_den * (j45MumfordPair45 h_mum D₂).2 →
      A ∣ Polynomial.C (d_den ^ 2) * curvePoly45 ℚ - H_num ^ 2 →
      ∃ α : ℚ, α ≠ 0 ∧ ∀ i : Fin 4,
        (rkummerMap45 h_mum (D₁ + D₂) i : ℚ) = α * (![z₁, z₂, z₃, z₄] i)) :=
by
  have h_scale : ∀ v : Fin 4 → ℚ, v ≠ 0 →
      ∃ α : ℚ, α ≠ 0 ∧ ∀ i : Fin 4, (rkummerScaleInt45 v i : ℚ) = α * v i := by
    intro v hv
    let L : ℕ := (v 0).den * (v 1).den * (v 2).den * (v 3).den
    let w : Fin 4 → ℤ := fun i => (v i).num * ((L / (v i).den : ℕ) : ℤ)
    have hL_pos : 0 < L := by
      refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ?_ ?_) ?_) ?_ <;> exact Rat.den_pos _
    have hL_ne : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
    have hdvd_L : ∀ i : Fin 4, (v i).den ∣ L := by
      intro i
      fin_cases i
      · exact ⟨(v 1).den * (v 2).den * (v 3).den, by dsimp [L]; ring⟩
      · exact ⟨(v 0).den * (v 2).den * (v 3).den, by dsimp [L]; ring⟩
      · exact ⟨(v 0).den * (v 1).den * (v 3).den, by dsimp [L]; ring⟩
      · exact ⟨(v 0).den * (v 1).den * (v 2).den, by dsimp [L]; ring⟩
    have hw_eq : ∀ i : Fin 4, (w i : ℚ) = (L : ℚ) * v i := by
      intro i
      have hden_ne : ((v i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_pos (v i)).ne'
      have hdiv_mul : ((L / (v i).den : ℕ) : ℚ) * ((v i).den : ℚ) = (L : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel (hdvd_L i)
      have hrat := Rat.mul_den_eq_num (v i)
      apply mul_right_cancel₀ hden_ne
      have hw_cast : (w i : ℚ) = ((v i).num : ℚ) * ((L / (v i).den : ℕ) : ℚ) := by
        change (((v i).num * ((L / (v i).den : ℕ) : ℤ) : ℤ) : ℚ) = _
        rw [Int.cast_mul, Int.cast_natCast]
      calc
        (w i : ℚ) * ((v i).den : ℚ)
            = ((v i).num : ℚ) * (((L / (v i).den : ℕ) : ℚ) * ((v i).den : ℚ)) := by
                rw [hw_cast]; ring
        _ = ((v i).num : ℚ) * (L : ℚ) := by rw [hdiv_mul]
        _ = (v i * ((v i).den : ℚ)) * (L : ℚ) := by rw [← hrat]
        _ = (L : ℚ) * v i * ((v i).den : ℚ) := by ring
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    have hw_ne : w i₀ ≠ 0 := by
      intro h0
      have : (w i₀ : ℚ) = 0 := by exact_mod_cast h0
      rw [hw_eq i₀] at this
      exact hi₀ ((mul_eq_zero.mp this).resolve_left hL_ne)
    let g : ℕ := rkummerGcd45 w
    have hg_ne : g ≠ 0 := by
      intro hg0
      dsimp only [g, rkummerGcd45] at hg0
      simp only [Nat.gcd_eq_zero_iff] at hg0
      have h_all : ∀ i : Fin 4, (w i).natAbs = 0 := by
        intro i
        fin_cases i <;> tauto
      exact hw_ne (Int.natAbs_eq_zero.mp (h_all i₀))
    have hg_dvd : ∀ i : Fin 4, (g : ℤ) ∣ w i := by
      intro i
      rw [Int.ofNat_dvd_left]
      dsimp only [g, rkummerGcd45]
      fin_cases i
      · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    have hg_q_ne : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_ne
    refine ⟨(L : ℚ) / (g : ℚ), div_ne_zero hL_ne hg_q_ne, ?_⟩
    intro i
    have hscale_def : rkummerScaleInt45 v i = w i / (g : ℤ) := by
      change (if g = 0 then (0 : Fin 4 → ℤ) else fun j => w j / (g : ℤ)) i = w i / (g : ℤ)
      rw [if_neg hg_ne]
    have hmul_int : (g : ℤ) * rkummerScaleInt45 v i = w i := by
      rw [hscale_def]
      exact Int.mul_ediv_cancel' (hg_dvd i)
    have hmul_rat : (g : ℚ) * (rkummerScaleInt45 v i : ℚ) = (w i : ℚ) := by
      exact_mod_cast hmul_int
    rw [hw_eq i] at hmul_rat
    apply mul_left_cancel₀ hg_q_ne
    calc
      (g : ℚ) * (rkummerScaleInt45 v i : ℚ) = (L : ℚ) * v i := hmul_rat
      _ = (g : ℚ) * ((L : ℚ) / (g : ℚ) * v i) := by field_simp [hg_q_ne]
  have h_cong : ∀ (a h₁ h₂ : Polynomial ℚ), a ∣ h₁ - h₂ →
      j45MumfordIdeal a h₁ = j45MumfordIdeal a h₂ := by
    intro a h₁ h₂ ⟨q, hq⟩
    apply le_antisymm <;> rw [j45MumfordIdeal, Ideal.span_le] <;>
      rintro x hx <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx <;>
      rcases hx with rfl | rfl
    · exact Ideal.subset_span (by simp)
    · have heq : (⟨-h₁, 1⟩ : CoordRing45 ℚ) = ⟨-h₂, 1⟩ - ⟨q, 0⟩ * ⟨a, 0⟩ := by
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul, mul_zero, add_zero]
          linear_combination -hq
        · simp only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul,
            mul_zero, zero_mul, add_zero, sub_zero]
      rw [heq]
      exact Ideal.sub_mem _ (Ideal.subset_span (by simp))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    · exact Ideal.subset_span (by simp)
    · have heq : (⟨-h₂, 1⟩ : CoordRing45 ℚ) = ⟨-h₁, 1⟩ + ⟨q, 0⟩ * ⟨a, 0⟩ := by
        apply QuadraticAlgebra.ext
        · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, mul_zero, add_zero]
          linear_combination hq
        · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, mul_zero, zero_mul,
            add_zero]
      rw [heq]
      exact Ideal.add_mem _ (Ideal.subset_span (by simp))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  have hunit : ∀ (a b : Polynomial ℚ), a.Monic → a ∣ curvePoly45 ℚ - b ^ 2 →
      ∃ U : (FractionalIdeal (nonZeroDivisors (CoordRing45 ℚ))
        (FractionRing (CoordRing45 ℚ)))ˣ,
        (U : FractionalIdeal (nonZeroDivisors (CoordRing45 ℚ))
          (FractionRing (CoordRing45 ℚ))) =
          (j45MumfordIdeal a b : FractionalIdeal (nonZeroDivisors (CoordRing45 ℚ))
            (FractionRing (CoordRing45 ℚ))) := by
    intro a b ha hdiv
    let R := CoordRing45 ℚ
    let S := nonZeroDivisors R
    let K := FractionRing R
    have ha0 : (⟨a, 0⟩ : R) ≠ 0 := by
      intro h
      exact ha.ne_zero (congrArg QuadraticAlgebra.re h)
    let α : K := algebraMap R K ⟨a, 0⟩
    have hα : α ≠ 0 := by
      intro h; apply ha0; apply IsFractionRing.injective R K; rw [map_zero]; exact h
    let u_val : FractionalIdeal S K := (j45MumfordIdeal a b : FractionalIdeal S K)
    let u_inv : FractionalIdeal S K :=
      (j45MumfordIdeal a (-b) : FractionalIdeal S K) * FractionalIdeal.spanSingleton S α⁻¹
    have hmul : u_val * u_inv = 1 := by
      calc
        u_val * u_inv
            = ((j45MumfordIdeal a b : FractionalIdeal S K) *
                (j45MumfordIdeal a (-b) : FractionalIdeal S K)) *
                FractionalIdeal.spanSingleton S α⁻¹ := by rw [mul_assoc]
        _ = (↑(j45MumfordIdeal a b * j45MumfordIdeal a (-b)) : FractionalIdeal S K) *
              FractionalIdeal.spanSingleton S α⁻¹ := by rw [← FractionalIdeal.coeIdeal_mul]
        _ = (↑(Ideal.span {(⟨a, 0⟩ : R)}) : FractionalIdeal S K) *
              FractionalIdeal.spanSingleton S α⁻¹ := by rw [h_mum.2.2.1 a b ha hdiv]
        _ = FractionalIdeal.spanSingleton S α * FractionalIdeal.spanSingleton S α⁻¹ := by
              rw [FractionalIdeal.coeIdeal_span_singleton]
        _ = FractionalIdeal.spanSingleton S (α * α⁻¹) :=
              FractionalIdeal.spanSingleton_mul_spanSingleton α α⁻¹
        _ = FractionalIdeal.spanSingleton S 1 := by rw [mul_inv_cancel₀ hα]
        _ = 1 := FractionalIdeal.spanSingleton_one
    exact ⟨⟨u_val, u_inv, hmul, by rw [mul_comm, hmul]⟩, rfl⟩
  have hsqueeze : ∀ (L₁ L₂ R₁ R₂ : Ideal (CoordRing45 ℚ)) (r : CoordRing45 ℚ),
      r ≠ 0 → L₁ ≤ R₁ → L₂ ≤ R₂ →
      R₁ * R₂ = Ideal.span {r} → L₁ * L₂ = Ideal.span {r} → L₁ = R₁ := by
    intro L₁ L₂ R₁ R₂ r hr hL₁ hL₂ hR hL
    let R := CoordRing45 ℚ
    let S := nonZeroDivisors R
    let K := FractionRing R
    let ρ : K := algebraMap R K r
    have hρ : ρ ≠ 0 := by
      intro h; apply hr; apply IsFractionRing.injective R K; rw [map_zero]; exact h
    let invρ : FractionalIdeal S K := FractionalIdeal.spanSingleton S ρ⁻¹
    have hR_frac : (R₁ : FractionalIdeal S K) * (R₂ : FractionalIdeal S K) * invρ = 1 := by
      rw [← FractionalIdeal.coeIdeal_mul, hR, FractionalIdeal.coeIdeal_span_singleton,
        FractionalIdeal.spanSingleton_mul_spanSingleton, mul_inv_cancel₀ hρ,
        FractionalIdeal.spanSingleton_one]
    have hL_frac : (L₁ : FractionalIdeal S K) * (L₂ : FractionalIdeal S K) * invρ = 1 := by
      rw [← FractionalIdeal.coeIdeal_mul, hL, FractionalIdeal.coeIdeal_span_singleton,
        FractionalIdeal.spanSingleton_mul_spanSingleton, mul_inv_cancel₀ hρ,
        FractionalIdeal.spanSingleton_one]
    let X₁ : FractionalIdeal S K := (L₁ : FractionalIdeal S K) * ((R₂ : FractionalIdeal S K) * invρ)
    let X₂ : FractionalIdeal S K := (L₂ : FractionalIdeal S K) * ((R₁ : FractionalIdeal S K) * invρ)
    have hX₁_le : X₁ ≤ 1 := by
      have h1 : (L₁ : FractionalIdeal S K) ≤ (R₁ : FractionalIdeal S K) :=
        (FractionalIdeal.coeIdeal_le_coeIdeal K).mpr hL₁
      calc
        X₁ = ((R₂ : FractionalIdeal S K) * invρ) * (L₁ : FractionalIdeal S K) :=
              mul_comm _ _
        _ ≤ ((R₂ : FractionalIdeal S K) * invρ) * (R₁ : FractionalIdeal S K) :=
              mul_le_mul_of_nonneg_left h1 (FractionalIdeal.zero_le _)
        _ = (R₁ : FractionalIdeal S K) * (R₂ : FractionalIdeal S K) * invρ := by ac_rfl
        _ = 1 := hR_frac
    have hX₂_le : X₂ ≤ 1 := by
      have h2 : (L₂ : FractionalIdeal S K) ≤ (R₂ : FractionalIdeal S K) :=
        (FractionalIdeal.coeIdeal_le_coeIdeal K).mpr hL₂
      calc
        X₂ = ((R₁ : FractionalIdeal S K) * invρ) * (L₂ : FractionalIdeal S K) :=
              mul_comm _ _
        _ ≤ ((R₁ : FractionalIdeal S K) * invρ) * (R₂ : FractionalIdeal S K) :=
              mul_le_mul_of_nonneg_left h2 (FractionalIdeal.zero_le _)
        _ = (R₁ : FractionalIdeal S K) * (R₂ : FractionalIdeal S K) * invρ := by ac_rfl
        _ = 1 := hR_frac
    have hX₁₂ : X₁ * X₂ = 1 := by
      calc
        X₁ * X₂
            = ((L₁ : FractionalIdeal S K) * (L₂ : FractionalIdeal S K) * invρ) *
                ((R₁ : FractionalIdeal S K) * (R₂ : FractionalIdeal S K) * invρ) := by
                  dsimp only [X₁, X₂]; ac_rfl
        _ = 1 * 1 := by rw [hL_frac, hR_frac]
        _ = 1 := one_mul 1
    have h1_le_X₁ : 1 ≤ X₁ := by
      rw [← hX₁₂]
      exact mul_le_of_le_one_right (FractionalIdeal.zero_le X₁) hX₂_le
    have hX₁_eq : X₁ = 1 := le_antisymm hX₁_le h1_le_X₁
    have h_eq : (L₁ : FractionalIdeal S K) = (R₁ : FractionalIdeal S K) := by
      calc
        (L₁ : FractionalIdeal S K)
            = (L₁ : FractionalIdeal S K) *
                ((R₁ : FractionalIdeal S K) * (R₂ : FractionalIdeal S K) * invρ) := by
                  rw [hR_frac, mul_one]
        _ = X₁ * (R₁ : FractionalIdeal S K) := by
              dsimp only [X₁]; ac_rfl
        _ = 1 * (R₁ : FractionalIdeal S K) := by rw [hX₁_eq]
        _ = (R₁ : FractionalIdeal S K) := one_mul _
    exact FractionalIdeal.coeIdeal_injective h_eq
  have h_ideal_reassoc : ∀ (A B C D : Ideal (CoordRing45 ℚ)),
      (A * B) * (C * D) = (A * C) * (B * D) := by
    intro A B C D
    calc
      (A * B) * (C * D)
          = A * (B * (C * D)) := @Ideal.mul_assoc (CoordRing45 ℚ) _ _ _ _
      _ = A * ((B * C) * D) := by rw [← @Ideal.mul_assoc (CoordRing45 ℚ) _ B C D]
      _ = A * ((C * B) * D) := by rw [@Ideal.mul_comm (CoordRing45 ℚ) _ B C]
      _ = A * (C * (B * D)) := by rw [@Ideal.mul_assoc (CoordRing45 ℚ) _ C B D]
      _ = (A * C) * (B * D) := (@Ideal.mul_assoc (CoordRing45 ℚ) _ _ _ _).symm
  have h_comp : ∀ (a₁ a₂ H : Polynomial ℚ), a₁.Monic → a₂.Monic →
      a₁ * a₂ ∣ curvePoly45 ℚ - H ^ 2 →
      j45MumfordIdeal a₁ H * j45MumfordIdeal a₂ H = j45MumfordIdeal (a₁ * a₂) H := by
    intro a₁ a₂ H ha₁ ha₂ hdvd
    have h_le : ∀ (p₁ p₂ h : Polynomial ℚ), p₁ * p₂ ∣ curvePoly45 ℚ - h ^ 2 →
        j45MumfordIdeal p₁ h * j45MumfordIdeal p₂ h ≤ j45MumfordIdeal (p₁ * p₂) h := by
      intro p₁ p₂ h ⟨q, hq⟩
      rw [j45MumfordIdeal, j45MumfordIdeal, Ideal.span_mul_span, Ideal.span_le]
      intro w hw
      rw [Set.mem_mul] at hw
      rcases hw with ⟨x, hx, y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · have heq : (⟨p₁, 0⟩ : CoordRing45 ℚ) * ⟨p₂, 0⟩ = ⟨p₁ * p₂, 0⟩ := by
          apply QuadraticAlgebra.ext <;>
            simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring
        rw [heq]
        exact Ideal.subset_span (by simp)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
      · have heq : (⟨-h, 1⟩ : CoordRing45 ℚ) * ⟨-h, 1⟩ =
            ⟨q, 0⟩ * ⟨p₁ * p₂, 0⟩ + ⟨-2 * h, 0⟩ * ⟨-h, 1⟩ := by
          apply QuadraticAlgebra.ext <;>
            simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
              QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
              mul_zero, zero_mul, add_zero, mul_one, one_mul]
          · linear_combination hq
          · ring
        rw [heq]
        exact Ideal.add_mem _
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    have hL₁ : j45MumfordIdeal a₁ H * j45MumfordIdeal a₂ H ≤ j45MumfordIdeal (a₁ * a₂) H :=
      h_le a₁ a₂ H hdvd
    have hdvd_neg : a₁ * a₂ ∣ curvePoly45 ℚ - (-H) ^ 2 := by simpa [neg_sq] using hdvd
    have hL₂ : j45MumfordIdeal a₁ (-H) * j45MumfordIdeal a₂ (-H) ≤ j45MumfordIdeal (a₁ * a₂) (-H) :=
      h_le a₁ a₂ (-H) hdvd_neg
    have hdvd₁ : a₁ ∣ curvePoly45 ℚ - H ^ 2 := dvd_trans (dvd_mul_right a₁ a₂) hdvd
    have hdvd₂ : a₂ ∣ curvePoly45 ℚ - H ^ 2 := dvd_trans (dvd_mul_left a₂ a₁) hdvd
    have hR_prod : j45MumfordIdeal (a₁ * a₂) H * j45MumfordIdeal (a₁ * a₂) (-H) =
        Ideal.span {⟨a₁ * a₂, 0⟩} :=
      h_mum.2.2.1 (a₁ * a₂) H (ha₁.mul ha₂) hdvd
    have hmul_pt : (⟨a₁, 0⟩ : CoordRing45 ℚ) * ⟨a₂, 0⟩ = ⟨a₁ * a₂, 0⟩ := by
      apply QuadraticAlgebra.ext <;>
        simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring
    have hL_prod :
        (j45MumfordIdeal a₁ H * j45MumfordIdeal a₂ H) *
          (j45MumfordIdeal a₁ (-H) * j45MumfordIdeal a₂ (-H)) =
        Ideal.span {⟨a₁ * a₂, 0⟩} := by
      rw [h_ideal_reassoc, h_mum.2.2.1 a₁ H ha₁ hdvd₁, h_mum.2.2.1 a₂ H ha₂ hdvd₂,
        Ideal.span_singleton_mul_span_singleton, hmul_pt]
    have hr0 : (⟨a₁ * a₂, 0⟩ : CoordRing45 ℚ) ≠ 0 := by
      intro h; exact (ha₁.mul ha₂).ne_zero (congrArg QuadraticAlgebra.re h)
    exact hsqueeze _ _ _ _ ⟨a₁ * a₂, 0⟩ hr0 hL₁ hL₂ hR_prod hL_prod
  have h_red : ∀ (A a_red H : Polynomial ℚ) (ℓ : ℚ),
      A.Monic → a_red.Monic → ℓ ≠ 0 →
      H ^ 2 - curvePoly45 ℚ = A * (Polynomial.C ℓ * a_red) →
      j45MumfordIdeal A H * j45MumfordIdeal a_red H = Ideal.span {⟨-H, 1⟩} := by
    intro A a_red H ℓ hA ha_red hℓ hdiv
    have hdivA : A ∣ curvePoly45 ℚ - H ^ 2 :=
      ⟨-(Polynomial.C ℓ * a_red), by linear_combination -hdiv⟩
    have hdiv_a : a_red ∣ curvePoly45 ℚ - H ^ 2 :=
      ⟨-(Polynomial.C ℓ * A), by linear_combination -hdiv⟩
    let z : CoordRing45 ℚ := ⟨-(Polynomial.C ℓ⁻¹ * H), -Polynomial.C ℓ⁻¹⟩
    have hz_mul : (⟨-H, 1⟩ : CoordRing45 ℚ) * z = ⟨A * a_red, 0⟩ := by
      apply QuadraticAlgebra.ext <;>
        simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero]
      · have hC : Polynomial.C ℓ⁻¹ * Polynomial.C ℓ = (1 : Polynomial ℚ) := by
          rw [← Polynomial.C_mul, inv_mul_cancel₀ hℓ, Polynomial.C_1]
        calc (-H) * (-(Polynomial.C ℓ⁻¹ * H)) + curvePoly45 ℚ * 1 * (-Polynomial.C ℓ⁻¹)
            = Polynomial.C ℓ⁻¹ * (H ^ 2 - curvePoly45 ℚ) := by ring
          _ = (Polynomial.C ℓ⁻¹ * Polynomial.C ℓ) * (A * a_red) := by rw [hdiv]; ring
          _ = A * a_red := by rw [hC, one_mul]
      · ring
    have hz_H : (⟨-Polynomial.C ℓ, 0⟩ : CoordRing45 ℚ) * z = ⟨H, 1⟩ := by
      have hC : Polynomial.C ℓ * Polynomial.C ℓ⁻¹ = (1 : Polynomial ℚ) := by
        rw [← Polynomial.C_mul, mul_inv_cancel₀ hℓ, Polynomial.C_1]
      apply QuadraticAlgebra.ext
      · dsimp only [z]
        simp only [QuadraticAlgebra.re_mul, mul_zero, zero_mul, add_zero]
        calc (-Polynomial.C ℓ) * (-(Polynomial.C ℓ⁻¹ * H))
            = (Polynomial.C ℓ * Polynomial.C ℓ⁻¹) * H := by ring
          _ = H := by rw [hC, one_mul]
      · dsimp only [z]
        simp only [QuadraticAlgebra.im_mul, mul_zero, zero_mul, add_zero]
        calc (-Polynomial.C ℓ) * (-Polynomial.C ℓ⁻¹)
            = Polynomial.C ℓ * Polynomial.C ℓ⁻¹ := by ring
          _ = 1 := hC
    have hL₁ : j45MumfordIdeal A H * j45MumfordIdeal a_red H ≤ Ideal.span {⟨-H, 1⟩} := by
      rw [j45MumfordIdeal, j45MumfordIdeal, Ideal.span_mul_span, Ideal.span_le]
      intro w hw
      rw [Set.mem_mul] at hw
      rcases hw with ⟨x, hx, y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · have hAA : (⟨A, 0⟩ : CoordRing45 ℚ) * ⟨a_red, 0⟩ = z * ⟨-H, 1⟩ := by
          rw [mul_comm z ⟨-H, 1⟩, hz_mul]
          apply QuadraticAlgebra.ext <;>
            simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring
        rw [hAA]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    have hL₂ : j45MumfordIdeal A (-H) * j45MumfordIdeal a_red (-H) ≤ Ideal.span {z} := by
      rw [j45MumfordIdeal, j45MumfordIdeal, Ideal.span_mul_span, Ideal.span_le]
      intro w hw
      rw [Set.mem_mul] at hw
      rcases hw with ⟨x, hx, y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      have hH_mem : (⟨-(-H), 1⟩ : CoordRing45 ℚ) ∈ Ideal.span {z} := by
        rw [neg_neg, ← hz_H]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · have hAA : (⟨A, 0⟩ : CoordRing45 ℚ) * ⟨a_red, 0⟩ = ⟨-H, 1⟩ * z := by
          rw [hz_mul]
          apply QuadraticAlgebra.ext <;>
            simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring
        rw [hAA]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · exact Ideal.mul_mem_left _ _ hH_mem
      · exact Ideal.mul_mem_right _ _ hH_mem
      · exact Ideal.mul_mem_left _ _ hH_mem
    have hR_prod : Ideal.span {(⟨-H, 1⟩ : CoordRing45 ℚ)} * Ideal.span {z} =
        Ideal.span {⟨A * a_red, 0⟩} := by
      rw [Ideal.span_singleton_mul_span_singleton, hz_mul]
    have hmul_pt : (⟨A, 0⟩ : CoordRing45 ℚ) * ⟨a_red, 0⟩ = ⟨A * a_red, 0⟩ := by
      apply QuadraticAlgebra.ext <;>
        simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring
    have hL_prod :
        (j45MumfordIdeal A H * j45MumfordIdeal a_red H) *
          (j45MumfordIdeal A (-H) * j45MumfordIdeal a_red (-H)) =
        Ideal.span {⟨A * a_red, 0⟩} := by
      rw [h_ideal_reassoc, h_mum.2.2.1 A H hA hdivA, h_mum.2.2.1 a_red H ha_red hdiv_a,
        Ideal.span_singleton_mul_span_singleton, hmul_pt]
    have hr0 : (⟨A * a_red, 0⟩ : CoordRing45 ℚ) ≠ 0 := by
      intro h; exact (hA.mul ha_red).ne_zero (congrArg QuadraticAlgebra.re h)
    exact hsqueeze _ _ _ _ ⟨A * a_red, 0⟩ hr0 hL₁ hL₂ hR_prod hL_prod
  have h_pair : ∀ D : J45 ℚ,
      IsReducedMumford45 (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2 ∧
      rkummerRat45 (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2 ≠ 0 ∧
      j45MumfordPair45 h_mum (-D) =
        ((j45MumfordPair45 h_mum D).1, -(j45MumfordPair45 h_mum D).2) := by
    intro D
    have hspec := Classical.choose_spec (h_mum.2.2.2 D).exists
    change IsReducedMumford45 (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2 ∧
      j45ClassOfIdeal D (j45MumfordIdeal (j45MumfordPair45 h_mum D).1 (j45MumfordPair45 h_mum D).2)
        at hspec
    refine ⟨hspec.1, ?_, ?_⟩
    · have hdeg_le := hspec.1.2.1
      dsimp only [rkummerRat45]
      interval_cases hdeg : (j45MumfordPair45 h_mum D).1.natDegree
      · simp only [↓reduceIte, ne_eq]
        intro h0
        have := congrFun h0 3
        simp at this
      · simp only [Nat.one_ne_zero, ↓reduceIte, ne_eq]
        intro h0
        have := congrFun h0 1
        simp at this
      · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, ne_eq]
        intro h0
        have := congrFun h0 0
        simp at this
    · have hred_neg : IsReducedMumford45 (j45MumfordPair45 h_mum D).1 (-(j45MumfordPair45 h_mum
        D).2) :=
        ⟨hspec.1.1, hspec.1.2.1,
          by simpa [Polynomial.degree_neg] using hspec.1.2.2.1,
          by simpa [neg_sq] using hspec.1.2.2.2⟩
      obtain ⟨U_D, hU_D, hD_eq⟩ := hspec.2
      obtain ⟨U_neg, hU_neg⟩ := hunit _ _ hred_neg.1 hred_neg.2.2.2
      have ha0 : (⟨(j45MumfordPair45 h_mum D).1, 0⟩ : CoordRing45 ℚ) ≠ 0 := by
        intro h; exact hspec.1.1.ne_zero (congrArg QuadraticAlgebra.re h)
      have hprod : (↑(U_D * U_neg) : FractionalIdeal (nonZeroDivisors (CoordRing45 ℚ))
            (FractionRing (CoordRing45 ℚ))) =
          (↑(Ideal.span {(⟨(j45MumfordPair45 h_mum D).1, 0⟩ : CoordRing45 ℚ)}) :
            FractionalIdeal (nonZeroDivisors (CoordRing45 ℚ)) (FractionRing (CoordRing45 ℚ))) := by
        rw [Units.val_mul, hU_D, hU_neg, ← FractionalIdeal.coeIdeal_mul,
          h_mum.2.2.1 _ _ hspec.1.1 hspec.1.2.2.2]
      have hmk_one : ClassGroup.mk (FractionRing (CoordRing45 ℚ)) (U_D * U_neg) = 1 :=
        (ClassGroup.mk_eq_one_of_coe_ideal hprod).mpr ⟨_, ha0, rfl⟩
      have hsum0 : D + Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U_neg) = 0 := by
        rw [hD_eq]
        change Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U_D *
            ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U_neg) = Additive.ofMul 1
        rw [← map_mul, hmk_one]
      have hnegD : -D = Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U_neg) :=
        (eq_neg_of_add_eq_zero_right hsum0).symm
      have hspec_neg := Classical.choose_spec (h_mum.2.2.2 (-D)).exists
      exact (h_mum.2.2.2 (-D)).unique hspec_neg ⟨hred_neg, U_neg, hU_neg, hnegD⟩
  have h_inj : ∀ D₁ D₂ : J45 ℚ,
      j45MumfordPair45 h_mum D₁ = j45MumfordPair45 h_mum D₂ → D₁ = D₂ := by
    intro D₁ D₂ hp
    have h1 := (Classical.choose_spec (h_mum.2.2.2 D₁).exists).2
    have h2 := (Classical.choose_spec (h_mum.2.2.2 D₂).exists).2
    change j45ClassOfIdeal D₁ (j45MumfordIdeal (j45MumfordPair45 h_mum D₁).1 (j45MumfordPair45 h_mum
        D₁).2) at h1
    change j45ClassOfIdeal D₂ (j45MumfordIdeal (j45MumfordPair45 h_mum D₂).1 (j45MumfordPair45 h_mum
        D₂).2) at h2
    obtain ⟨U₁, hU₁, hD₁⟩ := h1
    obtain ⟨U₂, hU₂, hD₂⟩ := h2
    have hU_eq : U₁ = U₂ := by
      apply Units.ext
      rw [hU₁, hU₂, hp]
    rw [hD₁, hD₂, hU_eq]
  have h_comp_pair : ∀ (D₁ D₂ : J45 ℚ) (A H : Polynomial ℚ),
      IsReducedMumford45 A H →
      (j45MumfordPair45 h_mum D₁).1 * (j45MumfordPair45 h_mum D₂).1 = A →
      (j45MumfordPair45 h_mum D₁).1 ∣ H - (j45MumfordPair45 h_mum D₁).2 →
      (j45MumfordPair45 h_mum D₂).1 ∣ H - (j45MumfordPair45 h_mum D₂).2 →
      j45MumfordPair45 h_mum (D₁ + D₂) = (A, H) := by
    intro D₁ D₂ A H hredA hmul hdvd1 hdvd2
    have h1 := Classical.choose_spec (h_mum.2.2.2 D₁).exists
    have h2 := Classical.choose_spec (h_mum.2.2.2 D₂).exists
    change IsReducedMumford45 (j45MumfordPair45 h_mum D₁).1 (j45MumfordPair45 h_mum D₁).2 ∧
      j45ClassOfIdeal D₁ (j45MumfordIdeal (j45MumfordPair45 h_mum D₁).1 (j45MumfordPair45 h_mum
        D₁).2) at h1
    change IsReducedMumford45 (j45MumfordPair45 h_mum D₂).1 (j45MumfordPair45 h_mum D₂).2 ∧
      j45ClassOfIdeal D₂ (j45MumfordIdeal (j45MumfordPair45 h_mum D₂).1 (j45MumfordPair45 h_mum
        D₂).2) at h2
    obtain ⟨U₁, hU₁, hD₁⟩ := h1.2
    obtain ⟨U₂, hU₂, hD₂⟩ := h2.2
    have hdvd_prod : (j45MumfordPair45 h_mum D₁).1 * (j45MumfordPair45 h_mum D₂).1 ∣
        curvePoly45 ℚ - H ^ 2 := by
      rw [hmul]; exact hredA.2.2.2
    have hid_eq :
        j45MumfordIdeal (j45MumfordPair45 h_mum D₁).1 (j45MumfordPair45 h_mum D₁).2 *
          j45MumfordIdeal (j45MumfordPair45 h_mum D₂).1 (j45MumfordPair45 h_mum D₂).2 =
        j45MumfordIdeal A H := by
      rw [h_cong (j45MumfordPair45 h_mum D₁).1 _ H
            (dvd_neg.mpr hdvd1 |> fun h => by simpa [neg_sub] using h),
        h_cong (j45MumfordPair45 h_mum D₂).1 _ H
            (dvd_neg.mpr hdvd2 |> fun h => by simpa [neg_sub] using h),
        h_comp _ _ H h1.1.1 h2.1.1 hdvd_prod, hmul]
    have hcls : j45ClassOfIdeal (D₁ + D₂) (j45MumfordIdeal A H) := by
      refine ⟨U₁ * U₂, ?_, ?_⟩
      · rw [Units.val_mul, hU₁, hU₂, ← FractionalIdeal.coeIdeal_mul, hid_eq]
      · rw [hD₁, hD₂]
        change Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U₁ *
            ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U₂) =
            Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 ℚ)) (U₁ * U₂))
        rw [← map_mul]
    exact (h_mum.2.2.2 (D₁ + D₂)).unique (Classical.choose_spec (h_mum.2.2.2 (D₁ + D₂)).exists)
      ⟨hredA, hcls⟩
  have h_sub_pair : ∀ (D₁ D₂ : J45 ℚ) (a_rem : Polynomial ℚ),
      a_rem.Monic → a_rem.natDegree ≤ 2 →
      (j45MumfordPair45 h_mum D₁).1 = (j45MumfordPair45 h_mum D₂).1 * a_rem →
      (j45MumfordPair45 h_mum D₂).1 ∣
        (j45MumfordPair45 h_mum D₁).2 - (j45MumfordPair45 h_mum D₂).2 →
      j45MumfordPair45 h_mum (D₁ - D₂) =
        (a_rem, (j45MumfordPair45 h_mum D₁).2 %ₘ a_rem) := by
    intro D₁ D₂ a_rem ha_monic ha_deg hmul hdvd_sub
    let p₁ := j45MumfordPair45 h_mum D₁
    let p₂ := j45MumfordPair45 h_mum D₂
    let b_rem := p₁.2 %ₘ a_rem
    have h1 := Classical.choose_spec (h_mum.2.2.2 D₁).exists
    have h2 := Classical.choose_spec (h_mum.2.2.2 D₂).exists
    change IsReducedMumford45 p₁.1 p₁.2 ∧ j45ClassOfIdeal D₁ (j45MumfordIdeal p₁.1 p₁.2) at h1
    change IsReducedMumford45 p₂.1 p₂.2 ∧ j45ClassOfIdeal D₂ (j45MumfordIdeal p₂.1 p₂.2) at h2
    have hdvd_rem : a_rem ∣ p₁.2 - b_rem := by
      refine ⟨p₁.2 /ₘ a_rem, ?_⟩
      have hmod := Polynomial.modByMonic_add_div p₁.2 a_rem
      linear_combination -hmod
    have hred_rem : IsReducedMumford45 a_rem b_rem := by
      refine ⟨ha_monic, ha_deg, Polynomial.degree_modByMonic_lt p₁.2 ha_monic, ?_⟩
      have ha_dvd_F : a_rem ∣ curvePoly45 ℚ - p₁.2 ^ 2 :=
        dvd_trans ⟨p₂.1, by rw [hmul, mul_comm]⟩ h1.1.2.2.2
      have ha_dvd_sq : a_rem ∣ p₁.2 ^ 2 - b_rem ^ 2 := by
        rw [sq_sub_sq]
        exact dvd_mul_of_dvd_right hdvd_rem _
      simpa using dvd_add ha_dvd_F ha_dvd_sq
    obtain ⟨U₁, hU₁, hD₁⟩ := h1.2
    obtain ⟨U₂, hU₂, hD₂⟩ := h2.2
    obtain ⟨U_rem, hU_rem⟩ := hunit a_rem b_rem hred_rem.1 hred_rem.2.2.2
    have hcomp_id : j45MumfordIdeal p₂.1 p₂.2 * j45MumfordIdeal a_rem b_rem =
        j45MumfordIdeal p₁.1 p₁.2 := by
      have hdvd_p2 : p₂.1 ∣ p₂.2 - p₁.2 := by
        rcases hdvd_sub with ⟨q, hq⟩
        exact ⟨-q, by linear_combination -hq⟩
      have hdvd_ar : a_rem ∣ b_rem - p₁.2 := by
        rcases hdvd_rem with ⟨q, hq⟩
        exact ⟨-q, by linear_combination -hq⟩
      have hdvd_mul : p₂.1 * a_rem ∣ curvePoly45 ℚ - p₁.2 ^ 2 := by
        rw [← hmul]; exact h1.1.2.2.2
      rw [h_cong p₂.1 p₂.2 p₁.2 hdvd_p2, h_cong a_rem b_rem p₁.2 hdvd_ar,
        h_comp p₂.1 a_rem p₁.2 h2.1.1 ha_monic hdvd_mul, ← hmul]
    have hU_eq : U₂ * U_rem = U₁ := by
      apply Units.ext
      rw [Units.val_mul, hU₂, hU_rem, hU₁, ← FractionalIdeal.coeIdeal_mul, hcomp_id]
    have hD_sub : D₁ - D₂ = Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U_rem) :=
        by
      apply eq_comm.mp
      apply eq_sub_iff_add_eq.mpr
      rw [hD₁, hD₂, ← hU_eq]
      change Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U_rem *
          ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U₂) =
          Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 ℚ)) (U₂ * U_rem))
      rw [← map_mul, mul_comm]
    exact (h_mum.2.2.2 (D₁ - D₂)).unique
      (Classical.choose_spec (h_mum.2.2.2 (D₁ - D₂)).exists)
      ⟨hred_rem, U_rem, hU_rem, hD_sub⟩
  refine ⟨h_scale, ⟨h_pair, h_inj⟩, h_comp_pair, h_sub_pair, ?_⟩
  intro D₁ D₂ A H_num E₁ E₂ E₃ c₂ c₁ c₀ d_den z₁ z₂ z₃ z₄ hA hH hd_ne hmul hdvd1 hdvd2 hdvdA
  let H : Polynomial ℚ := Polynomial.C d_den⁻¹ * H_num
  have hdvd1_H : (j45MumfordPair45 h_mum D₁).1 ∣ H - (j45MumfordPair45 h_mum D₁).2 := by
    rcases hdvd1 with ⟨q, hq⟩
    refine ⟨Polynomial.C d_den⁻¹ * q, ?_⟩
    have hC : Polynomial.C d_den⁻¹ * Polynomial.C d_den = (1 : Polynomial ℚ) := by
      rw [← Polynomial.C_mul, inv_mul_cancel₀ hd_ne, Polynomial.C_1]
    calc H - (j45MumfordPair45 h_mum D₁).2
        = Polynomial.C d_den⁻¹ * (H_num - Polynomial.C d_den * (j45MumfordPair45 h_mum D₁).2) := by
            dsimp [H]; rw [mul_sub, ← mul_assoc, hC, one_mul]
      _ = (j45MumfordPair45 h_mum D₁).1 * (Polynomial.C d_den⁻¹ * q) := by
            rw [hq]; ring
  have hdvd2_H : (j45MumfordPair45 h_mum D₂).1 ∣ H - (j45MumfordPair45 h_mum D₂).2 := by
    rcases hdvd2 with ⟨q, hq⟩
    refine ⟨Polynomial.C d_den⁻¹ * q, ?_⟩
    have hC : Polynomial.C d_den⁻¹ * Polynomial.C d_den = (1 : Polynomial ℚ) := by
      rw [← Polynomial.C_mul, inv_mul_cancel₀ hd_ne, Polynomial.C_1]
    calc H - (j45MumfordPair45 h_mum D₂).2
        = Polynomial.C d_den⁻¹ * (H_num - Polynomial.C d_den * (j45MumfordPair45 h_mum D₂).2) := by
            dsimp [H]; rw [mul_sub, ← mul_assoc, hC, one_mul]
      _ = (j45MumfordPair45 h_mum D₂).1 * (Polynomial.C d_den⁻¹ * q) := by
            rw [hq]; ring
  have hA_monic : A.Monic := by
    rw [hA]
    have hA_eq : Polynomial.X ^ 3 - Polynomial.C E₁ * Polynomial.X ^ 2 +
        Polynomial.C E₂ * Polynomial.X - Polynomial.C E₃ =
        Polynomial.X ^ 3 + (-Polynomial.C E₁ * Polynomial.X ^ 2 +
          Polynomial.C E₂ * Polynomial.X - Polynomial.C E₃) := by ring
    rw [hA_eq]
    refine Polynomial.monic_X_pow_add ?_
    compute_degree!
  have hA_deg : A.degree = (3 : WithBot ℕ) := by
    rw [hA]
    compute_degree!
  have h_quot : Polynomial.C (d_den ^ 2) * curvePoly45 ℚ - H_num ^ 2 =
      A * (Polynomial.C z₁ * Polynomial.X ^ 2 - Polynomial.C z₂ * Polynomial.X +
        Polynomial.C z₃) := by
    let diff := (Polynomial.C (d_den ^ 2) * curvePoly45 ℚ - H_num ^ 2) -
      A * (Polynomial.C z₁ * Polynomial.X ^ 2 - Polynomial.C z₂ * Polynomial.X + Polynomial.C z₃)
    have hdvd_diff : A ∣ diff := dvd_sub hdvdA (dvd_mul_right A _)
    let d₂ : ℚ := E₁ * z₃ + E₂ * z₂ + E₃ * z₁ - 2 * c₂ * c₀ - c₁ ^ 2
    let d₁ : ℚ := -E₂ * z₃ - E₃ * z₂ + 20 * d_den ^ 2 - 2 * c₁ * c₀
    let d₀ : ℚ := E₃ * z₃ + 25 * d_den ^ 2 - c₀ ^ 2
    have hdiff_eq : diff = Polynomial.C d₂ * Polynomial.X ^ 2 + Polynomial.C d₁ * Polynomial.X +
        Polynomial.C d₀ := by
      dsimp only [diff, d₂, d₁, d₀]
      rw [hA, hH]
      dsimp only [z₁, z₂, z₃]
      simp only [curvePoly45, polyF45, Polynomial.C_mul, Polynomial.C_add,
        Polynomial.C_sub, Polynomial.C_neg, Polynomial.C_pow, map_ofNat]
      ring
    have hdiff_lt : diff.degree < (3 : WithBot ℕ) := by
      rw [hdiff_eq]
      compute_degree!
    have hdiff_zero : diff = 0 :=
      Polynomial.eq_zero_of_dvd_of_degree_lt hdvd_diff (by rw [hA_deg]; exact hdiff_lt)
    exact sub_eq_zero.mp hdiff_zero
  have hz1_ne : z₁ ≠ 0 := by
    dsimp only [z₁]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hd_ne)
  let s₁' : ℚ := z₂ / z₁
  let s₂' : ℚ := z₃ / z₁
  let a_red : Polynomial ℚ :=
    Polynomial.X ^ 2 - Polynomial.C s₁' * Polynomial.X + Polynomial.C s₂'
  have ha_red_monic : a_red.Monic := by
    have ha_eq : a_red = Polynomial.X ^ 2 + (-Polynomial.C s₁' * Polynomial.X +
        Polynomial.C s₂') := by
      dsimp only [a_red]; ring
    rw [ha_eq]
    refine Polynomial.monic_X_pow_add ?_
    compute_degree!
  have ha_red_deg : a_red.degree = (2 : WithBot ℕ) := by
    dsimp only [a_red]
    compute_degree!
  have ha_red_natDeg : a_red.natDegree = 2 :=
    Polynomial.natDegree_eq_of_degree_eq_some ha_red_deg
  have hz1_a : Polynomial.C z₁ * a_red =
      Polynomial.C z₁ * Polynomial.X ^ 2 - Polynomial.C z₂ * Polynomial.X + Polynomial.C z₃ := by
    dsimp only [a_red, s₁', s₂']
    simp only [mul_add, mul_sub, ← mul_assoc, ← Polynomial.C_mul, mul_div_cancel₀ _ hz1_ne]
  have h_red_id : H ^ 2 - curvePoly45 ℚ = A * (Polynomial.C (-5 : ℚ) * a_red) := by
    have hC_sq : Polynomial.C (d_den⁻¹ ^ 2) * Polynomial.C (d_den ^ 2) = (1 : Polynomial ℚ) := by
      rw [← Polynomial.C_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hd_ne), Polynomial.C_1]
    have hH_sq : H ^ 2 = Polynomial.C (d_den⁻¹ ^ 2) * H_num ^ 2 := by
      dsimp only [H]; rw [mul_pow, ← Polynomial.C_pow]
    have hscale_5 : -Polynomial.C (d_den⁻¹ ^ 2) * Polynomial.C z₁ = Polynomial.C (-5 : ℚ) := by
      rw [neg_mul, ← Polynomial.C_mul, ← Polynomial.C_neg]
      congr 1
      dsimp only [z₁]
      field_simp [hd_ne]
    calc H ^ 2 - curvePoly45 ℚ
        = -Polynomial.C (d_den⁻¹ ^ 2) * (Polynomial.C (d_den ^ 2) * curvePoly45 ℚ - H_num ^ 2) := by
            rw [hH_sq, mul_sub, neg_mul, neg_mul, ← mul_assoc (Polynomial.C (d_den⁻¹ ^ 2)), hC_sq,
                one_mul]; ring
      _ = -Polynomial.C (d_den⁻¹ ^ 2) * (A * (Polynomial.C z₁ * a_red)) := by
            rw [h_quot, ← hz1_a]
      _ = A * ((-Polynomial.C (d_den⁻¹ ^ 2) * Polynomial.C z₁) * a_red) := by ring
      _ = A * (Polynomial.C (-5 : ℚ) * a_red) := by rw [hscale_5]
  have hA_dvd_FH : A ∣ curvePoly45 ℚ - H ^ 2 :=
    ⟨-(Polynomial.C (-5 : ℚ) * a_red), by linear_combination -h_red_id⟩
  have hm_dvd_FH : (j45MumfordPair45 h_mum D₁).1 * (j45MumfordPair45 h_mum D₂).1 ∣
      curvePoly45 ℚ - H ^ 2 := by
    rw [hmul]; exact hA_dvd_FH
  let b_red : Polynomial ℚ := (-H) %ₘ a_red
  have hbred_deg : b_red.degree < a_red.degree :=
    Polynomial.degree_modByMonic_lt (-H) ha_red_monic
  have hdvd_bred : a_red ∣ (-H) - b_red := by
    refine ⟨(-H) /ₘ a_red, ?_⟩
    have hmod := Polynomial.modByMonic_add_div (-H) a_red
    linear_combination -hmod
  have hred_bred : IsReducedMumford45 a_red b_red := by
    refine ⟨ha_red_monic, by omega, hbred_deg, ?_⟩
    have ha_dvd_F : a_red ∣ curvePoly45 ℚ - (-H) ^ 2 :=
      ⟨-(Polynomial.C (-5 : ℚ) * A), by linear_combination -h_red_id⟩
    have ha_dvd_sq : a_red ∣ (-H) ^ 2 - b_red ^ 2 := by
      rw [sq_sub_sq]
      exact dvd_mul_of_dvd_right hdvd_bred _
    simpa using dvd_add ha_dvd_F ha_dvd_sq
  have hp_sum : j45MumfordPair45 h_mum (D₁ + D₂) = (a_red, b_red) := by
    have h1 := Classical.choose_spec (h_mum.2.2.2 D₁).exists
    have h2 := Classical.choose_spec (h_mum.2.2.2 D₂).exists
    change IsReducedMumford45 (j45MumfordPair45 h_mum D₁).1 (j45MumfordPair45 h_mum D₁).2 ∧
      j45ClassOfIdeal D₁ (j45MumfordIdeal (j45MumfordPair45 h_mum D₁).1 (j45MumfordPair45 h_mum
        D₁).2) at h1
    change IsReducedMumford45 (j45MumfordPair45 h_mum D₂).1 (j45MumfordPair45 h_mum D₂).2 ∧
      j45ClassOfIdeal D₂ (j45MumfordIdeal (j45MumfordPair45 h_mum D₂).1 (j45MumfordPair45 h_mum
        D₂).2) at h2
    obtain ⟨U₁, hU₁, hD₁⟩ := h1.2
    obtain ⟨U₂, hU₂, hD₂⟩ := h2.2
    have ha_dvd_F_pos : a_red ∣ curvePoly45 ℚ - H ^ 2 :=
      ⟨-(Polynomial.C (-5 : ℚ) * A), by linear_combination -h_red_id⟩
    have ha_dvd_F_neg : a_red ∣ curvePoly45 ℚ - (-H) ^ 2 := by simpa [neg_sq] using ha_dvd_F_pos
    obtain ⟨U_pos, hU_pos⟩ := hunit a_red H ha_red_monic ha_dvd_F_pos
    obtain ⟨U_red, hU_red⟩ := hunit a_red (-H) ha_red_monic ha_dvd_F_neg
    have hcomp_AH :
        j45MumfordIdeal (j45MumfordPair45 h_mum D₁).1 (j45MumfordPair45 h_mum D₁).2 *
          j45MumfordIdeal (j45MumfordPair45 h_mum D₂).1 (j45MumfordPair45 h_mum D₂).2 =
        j45MumfordIdeal A H := by
      have hd1 : (j45MumfordPair45 h_mum D₁).1 ∣ (j45MumfordPair45 h_mum D₁).2 - H := by
        rcases hdvd1_H with ⟨q, hq⟩; exact ⟨-q, by linear_combination -hq⟩
      have hd2 : (j45MumfordPair45 h_mum D₂).1 ∣ (j45MumfordPair45 h_mum D₂).2 - H := by
        rcases hdvd2_H with ⟨q, hq⟩; exact ⟨-q, by linear_combination -hq⟩
      rw [h_cong _ _ H hd1, h_cong _ _ H hd2, h_comp _ _ H h1.1.1 h2.1.1 hm_dvd_FH, hmul]
    have hred_AH : j45MumfordIdeal A H * j45MumfordIdeal a_red H = Ideal.span {⟨-H, 1⟩} :=
      h_red A a_red H (-5 : ℚ) hA_monic ha_red_monic (by norm_num) h_red_id
    have hH_ne0 : (⟨-H, 1⟩ : CoordRing45 ℚ) ≠ 0 := by
      intro h; exact one_ne_zero (congrArg QuadraticAlgebra.im h)
    have ha_ne0 : (⟨a_red, 0⟩ : CoordRing45 ℚ) ≠ 0 := by
      intro h; exact ha_red_monic.ne_zero (congrArg QuadraticAlgebra.re h)
    have hprod1 : (↑((U₁ * U₂) * U_pos) : FractionalIdeal (nonZeroDivisors (CoordRing45 ℚ))
          (FractionRing (CoordRing45 ℚ))) =
        (↑(Ideal.span {(⟨-H, 1⟩ : CoordRing45 ℚ)}) :
          FractionalIdeal (nonZeroDivisors (CoordRing45 ℚ)) (FractionRing (CoordRing45 ℚ))) := by
      rw [Units.val_mul, Units.val_mul, hU₁, hU₂, hU_pos,
        ← FractionalIdeal.coeIdeal_mul, ← FractionalIdeal.coeIdeal_mul, hcomp_AH, hred_AH]
    have hprod2 : (↑(U_pos * U_red) : FractionalIdeal (nonZeroDivisors (CoordRing45 ℚ))
          (FractionRing (CoordRing45 ℚ))) =
        (↑(Ideal.span {(⟨a_red, 0⟩ : CoordRing45 ℚ)}) :
          FractionalIdeal (nonZeroDivisors (CoordRing45 ℚ)) (FractionRing (CoordRing45 ℚ))) := by
      rw [Units.val_mul, hU_pos, hU_red, ← FractionalIdeal.coeIdeal_mul,
        h_mum.2.2.1 a_red H ha_red_monic ha_dvd_F_pos]
    have hmk1 : ClassGroup.mk (FractionRing (CoordRing45 ℚ)) ((U₁ * U₂) * U_pos) = 1 :=
      (ClassGroup.mk_eq_one_of_coe_ideal hprod1).mpr ⟨_, hH_ne0, rfl⟩
    have hmk2 : ClassGroup.mk (FractionRing (CoordRing45 ℚ)) (U_pos * U_red) = 1 :=
      (ClassGroup.mk_eq_one_of_coe_ideal hprod2).mpr ⟨_, ha_ne0, rfl⟩
    have hmk_eq : ClassGroup.mk (FractionRing (CoordRing45 ℚ)) (U₁ * U₂) =
        ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U_red := by
      calc ClassGroup.mk (FractionRing (CoordRing45 ℚ)) (U₁ * U₂)
          = ClassGroup.mk (FractionRing (CoordRing45 ℚ)) (U₁ * U₂) *
            (ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U_pos *
            ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U_red) := by
              rw [← map_mul, hmk2, mul_one]
        _ = (ClassGroup.mk (FractionRing (CoordRing45 ℚ)) (U₁ * U₂) *
          ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U_pos) *
          ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U_red := by
              rw [← mul_assoc]
        _ = ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U_red := by rw [← map_mul, hmk1, one_mul]
    have hD_sum : D₁ + D₂ = Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U_red) :=
        by
      rw [hD₁, hD₂, ← hmk_eq]
      change Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U₁ *
          ClassGroup.mk (FractionRing (CoordRing45 ℚ)) U₂) =
          Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 ℚ)) (U₁ * U₂))
      rw [← map_mul]
    have hU_red' : (U_red : FractionalIdeal (nonZeroDivisors (CoordRing45 ℚ))
          (FractionRing (CoordRing45 ℚ))) =
        (j45MumfordIdeal a_red b_red : FractionalIdeal (nonZeroDivisors (CoordRing45 ℚ))
          (FractionRing (CoordRing45 ℚ))) := by
      rw [hU_red, h_cong a_red (-H) b_red hdvd_bred]
    exact (h_mum.2.2.2 (D₁ + D₂)).unique
      (Classical.choose_spec (h_mum.2.2.2 (D₁ + D₂)).exists)
      ⟨hred_bred, U_red, hU_red', hD_sum⟩
  let q_H : Polynomial ℚ := -Polynomial.C (c₂ / d_den)
  let r_H : Polynomial ℚ :=
    -Polynomial.C ((c₂ * s₁' + c₁) / d_den) * Polynomial.X -
      Polynomial.C ((c₀ - c₂ * s₂') / d_den)
  have hdiv_rH : -H = a_red * q_H + r_H := by
    have hX2 : -(d_den⁻¹ * c₂) = -(c₂ / d_den) := by field_simp [hd_ne]
    have hX1 : -(d_den⁻¹ * c₁) = s₁' * (c₂ / d_den) - (c₂ * s₁' + c₁) / d_den := by
      field_simp [hd_ne]; ring
    have hX0 : -(d_den⁻¹ * c₀) = -(s₂' * (c₂ / d_den)) - (c₀ - c₂ * s₂') / d_den := by
      field_simp [hd_ne]; ring
    calc -H
        = Polynomial.C (-(d_den⁻¹ * c₂)) * Polynomial.X ^ 2 +
            Polynomial.C (-(d_den⁻¹ * c₁)) * Polynomial.X +
            Polynomial.C (-(d_den⁻¹ * c₀)) := by
              simp only [H, hH, Polynomial.C_neg, Polynomial.C_mul]
              ring
      _ = Polynomial.C (-(c₂ / d_den)) * Polynomial.X ^ 2 +
            Polynomial.C (s₁' * (c₂ / d_den) - (c₂ * s₁' + c₁) / d_den) * Polynomial.X +
            Polynomial.C (-(s₂' * (c₂ / d_den)) - (c₀ - c₂ * s₂') / d_den) := by
              rw [hX2, hX1, hX0]
      _ = a_red * q_H + r_H := by
              simp only [a_red, q_H, r_H, Polynomial.C_sub, Polynomial.C_neg, Polynomial.C_mul]
              ring
  have hr_deg : r_H.degree < (2 : WithBot ℕ) := by
    dsimp only [r_H]
    compute_degree!
  have hbred_eq : b_red = r_H := by
    have hsub_eq : r_H - b_red = ((-H) - b_red) - a_red * q_H := by
      rw [hdiv_rH]; ring
    have hdvd_sub : a_red ∣ r_H - b_red := by
      rw [hsub_eq]
      exact dvd_sub hdvd_bred (dvd_mul_right a_red q_H)
    have hsub_deg : (r_H - b_red).degree < a_red.degree := by
      calc (r_H - b_red).degree
          ≤ max r_H.degree b_red.degree := Polynomial.degree_sub_le r_H b_red
        _ < a_red.degree := max_lt (by rw [ha_red_deg]; exact hr_deg) hbred_deg
    exact (sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt hdvd_sub hsub_deg)).symm
  have ha_c1 : a_red.coeff 1 = -s₁' := by
    dsimp only [a_red]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have ha_c0 : a_red.coeff 0 = s₂' := by
    dsimp only [a_red]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hr_c1 : r_H.coeff 1 = -((c₂ * s₁' + c₁) / d_den) := by
    dsimp only [r_H]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C]
    norm_num
  let v : Fin 4 → ℚ := rkummerRat45 a_red r_H
  have hv_def : v = ![1, s₁', s₂',
      (1 / 5 : ℚ) * (-((c₂ * s₁' + c₁) / d_den)) ^ 2 - s₁' * (s₁' ^ 2 - s₂' - 5)] := by
    dsimp only [v, rkummerRat45]
    rw [ha_red_natDeg]
    simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, ha_c1, ha_c0, hr_c1, neg_neg]
  have hz_match : ∀ i : Fin 4, z₁ * v i = ![z₁, z₂, z₃, z₄] i := by
    intro i
    rw [hv_def]
    fin_cases i
    · simp
    · simp; dsimp only [s₁']; field_simp [hz1_ne]
    · simp; dsimp only [s₂']; field_simp [hz1_ne]
    · simp; dsimp only [z₁, z₂, z₃, z₄, s₁', s₂']; field_simp [hd_ne]; ring
  have hv_ne : v ≠ 0 := by
    intro h0
    have := congrFun h0 0
    rw [hv_def] at this
    simp at this
  obtain ⟨α', hα'_ne, hα'_eq⟩ := h_scale v hv_ne
  have hrk_eq : rkummerMap45 h_mum (D₁ + D₂) = rkummerScaleInt45 v := by
    dsimp only [rkummerMap45]
    rw [hp_sum, hbred_eq]
  refine ⟨α' / z₁, div_ne_zero hα'_ne hz1_ne, ?_⟩
  intro i
  rw [hrk_eq, hα'_eq i, ← hz_match i]
  field_simp [hz1_ne]

end SingmastersConjecture
