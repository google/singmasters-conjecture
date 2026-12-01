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
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Deg4Reduction
public import SingmastersConjecture.FourFive.Jacobian.Kummer.IdealCompReduce
public import SingmastersConjecture.FourFive.Jacobian.Kummer.ScalePrimEquiv

@[expose] public section

namespace SingmastersConjecture

private lemma cd2_quad_expand {a : Polynomial ℚ} (hmon : a.Monic) (hdeg : a.natDegree = 2) :
    a = Polynomial.X ^ 2 - Polynomial.C (-a.coeff 1) * Polynomial.X + Polynomial.C (a.coeff 0) := by
  ext n; rcases lt_or_ge n 3 with hn | hn
  · interval_cases n <;> simp [Polynomial.coeff_X_pow]
    simpa [hdeg] using hmon.coeff_natDegree
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
      show n ≠ 2 by omega, show (1 : ℕ) ≠ n by omega, show n ≠ 0 by omega]

private lemma cd2_lin_expand {a b : Polynomial ℚ} (hred : IsReducedMumford45 a b)
    (hdeg : a.natDegree = 2) :
    b = Polynomial.C (b.coeff 1) * Polynomial.X + Polynomial.C (b.coeff 0) := by
  have hb_deg : b.degree < (2 : ℕ) := by
    have := hred.2.2.1; rwa [Polynomial.degree_eq_natDegree hred.1.ne_zero, hdeg] at this
  exact Polynomial.eq_X_add_C_of_natDegree_le_one <| by
    by_cases hb0 : b = 0
    · simp [hb0]
    · rw [Polynomial.degree_eq_natDegree hb0] at hb_deg
      exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hb_deg)

private lemma cd2_reduced_elim {a b : Polynomial ℚ} (hred : IsReducedMumford45 a b)
    (hdeg : a.natDegree = 2) :
    let s₁ := -a.coeff 1; let s₂ := a.coeff 0
    let b₁ := b.coeff 1; let b₀ := b.coeff 0
    2 * b₁ * b₀ = 5 * (s₁ ^ 4 - 3 * s₁ ^ 2 * s₂ + s₂ ^ 2 - 5 * s₁ ^ 2 + 5 * s₂ + 4) -
      s₁ * b₁ ^ 2 ∧
    b₀ ^ 2 = 5 * (-s₁ ^ 3 * s₂ + 2 * s₁ * s₂ ^ 2 + 5 * s₁ * s₂ + 5) + s₂ * b₁ ^ 2 := by
  intro s₁ s₂ b₁ b₀
  set Q : Polynomial ℚ := 5 * Polynomial.X ^ 3 + Polynomial.C (5 * s₁) * Polynomial.X ^ 2 +
    Polynomial.C (5 * s₁ ^ 2 - 5 * s₂ - 25) * Polynomial.X +
    Polynomial.C (5 * s₁ ^ 3 - 10 * s₁ * s₂ - 25 * s₁ - b₁ ^ 2)
  set r₁ : ℚ := 5 * (s₁ ^ 4 - 3 * s₁ ^ 2 * s₂ + s₂ ^ 2 - 5 * s₁ ^ 2 + 5 * s₂ + 4) -
    s₁ * b₁ ^ 2 - 2 * b₁ * b₀
  set r₀ : ℚ := 5 * (-s₁ ^ 3 * s₂ + 2 * s₁ * s₂ ^ 2 + 5 * s₁ * s₂ + 5) + s₂ * b₁ ^ 2 - b₀ ^ 2
  set rem : Polynomial ℚ := Polynomial.C r₁ * Polynomial.X + Polynomial.C r₀
  have hdiv : curvePoly45 ℚ - b ^ 2 = a * Q + rem := by
    rw [cd2_quad_expand hred.1 hdeg, cd2_lin_expand hred hdeg]
    dsimp only [curvePoly45, polyF45, Q, rem, r₁, r₀, s₁, s₂, b₁, b₀]
    simp only [map_neg, map_add, map_sub, map_mul, map_pow, map_ofNat]; ring
  have hdvd_rem : a ∣ rem := (dvd_add_right (dvd_mul_right a Q)).mp (hdiv ▸ hred.2.2.2)
  have hrem0 : rem = 0 := Polynomial.eq_zero_of_dvd_of_degree_lt hdvd_rem <| by
    rw [Polynomial.degree_eq_natDegree hred.1.ne_zero, hdeg]
    exact (Polynomial.degree_lt_iff_coeff_zero _ 2).mpr fun m hm => by
      simp [rem, Polynomial.coeff_X, Polynomial.coeff_C,
        show (1 : ℕ) ≠ m by omega, show m ≠ 0 by omega]
  have hr1 : r₁ = 0 := by simpa [rem] using congrArg (fun p : Polynomial ℚ => p.coeff 1) hrem0
  have hr0 : r₀ = 0 := by simpa [rem] using congrArg (fun p : Polynomial ℚ => p.coeff 0) hrem0
  exact ⟨by linarith [hr1], by linarith [hr0]⟩

private lemma cd2_rat_ne_zero {a b : Polynomial ℚ} (hdeg : a.natDegree ≤ 2) :
    rkummerRat45 a b ≠ 0 := by
  intro h0
  by_cases h_0 : a.natDegree = 0
  · have := congrFun h0 3; simp [rkummerRat45, h_0] at this
  · by_cases h_1 : a.natDegree = 1
    · have := congrFun h0 1; simp [rkummerRat45, h_1] at this
    · have := congrFun h0 0; simp [rkummerRat45, show a.natDegree = 2 by omega] at this

private lemma cd2_class_neg_of_mul_principal {D : J45 ℚ} {I J : Ideal (CoordRing45 ℚ)}
    {x : CoordRing45 ℚ} (hx : x ≠ 0) (hmul : I * J = Ideal.span {x})
    (hI : j45ClassOfIdeal D I) : j45ClassOfIdeal (-D) J := by
  rcases hI with ⟨U, hU, hD⟩
  let S := nonZeroDivisors (CoordRing45 ℚ)
  let K := FractionRing (CoordRing45 ℚ)
  have hx_m : algebraMap (CoordRing45 ℚ) K x ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hx
  let V : (FractionalIdeal S K)ˣ := Units.mkOfMulEqOne (J : FractionalIdeal S K)
    (FractionalIdeal.spanSingleton S (algebraMap (CoordRing45 ℚ) K x)⁻¹ * (U : FractionalIdeal S K))
    (by
      rw [mul_left_comm, hU, ← FractionalIdeal.coeIdeal_mul, mul_comm J I, hmul,
        FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_mul_spanSingleton,
        inv_mul_cancel₀ hx_m, FractionalIdeal.spanSingleton_one])
  refine ⟨V, rfl, ?_⟩
  have hcoe : ((U * V : (FractionalIdeal S K)ˣ) : FractionalIdeal S K) =
      ((Ideal.span {x} : Ideal (CoordRing45 ℚ)) : FractionalIdeal S K) := by
    rw [Units.val_mul, hU]; change _ * (J : FractionalIdeal S K) = _
    rw [← FractionalIdeal.coeIdeal_mul, hmul]
  have hUV : ClassGroup.mk K (U * V) = 1 :=
    (ClassGroup.mk_eq_one_of_coe_ideal hcoe).mpr ⟨x, hx, rfl⟩
  have hsum : Additive.ofMul (ClassGroup.mk K U) + Additive.ofMul (ClassGroup.mk K V) = 0 := by
    change Additive.ofMul (ClassGroup.mk K U * ClassGroup.mk K V) = Additive.ofMul 1
    rw [← map_mul, hUV]
  rw [hD]; exact (eq_neg_of_add_eq_zero_right hsum).symm

private lemma cd2_class_add {D₁ D₂ : J45 ℚ} {I₁ I₂ : Ideal (CoordRing45 ℚ)}
    (h1 : j45ClassOfIdeal D₁ I₁) (h2 : j45ClassOfIdeal D₂ I₂) :
    j45ClassOfIdeal (D₁ + D₂) (I₁ * I₂) := by
  rcases h1 with ⟨U₁, hU₁, rfl⟩; rcases h2 with ⟨U₂, hU₂, rfl⟩
  refine ⟨U₁ * U₂, by rw [Units.val_mul, hU₁, hU₂, FractionalIdeal.coeIdeal_mul], ?_⟩
  change Additive.ofMul (ClassGroup.mk _ U₁) + Additive.ofMul (ClassGroup.mk _ U₂) =
    Additive.ofMul (ClassGroup.mk _ (U₁ * U₂))
  rw [map_mul]; rfl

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
  dsimp only
  set p₁ := j45MumfordPair45 h_mum D₁; set p₂ := j45MumfordPair45 h_mum D₂
  set s₁ : ℚ := -p₁.1.coeff 1; set s₂ : ℚ := p₁.1.coeff 0
  set b₁ : ℚ := p₁.2.coeff 1; set b₀ : ℚ := p₁.2.coeff 0
  set t₁ : ℚ := -p₂.1.coeff 1; set t₂ : ℚ := p₂.1.coeff 0
  set d₁ : ℚ := p₂.2.coeff 1; set d₀ : ℚ := p₂.2.coeff 0
  set α₁ : ℚ := s₁ - t₁; set α₀ : ℚ := t₂ - s₂
  set R : ℚ := α₁ ^ 2 * s₂ + α₁ * α₀ * s₁ + α₀ ^ 2
  set X : Fin 4 → ℚ := ![1, s₁, s₂, (1 / 5 : ℚ) * b₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)]
  set Y : Fin 4 → ℚ := ![1, t₁, t₂, (1 / 5 : ℚ) * d₁ ^ 2 - t₁ * (t₁ ^ 2 - t₂ - 5)]
  have hspec1 : IsReducedMumford45 p₁.1 p₁.2 ∧ j45ClassOfIdeal D₁ (j45MumfordIdeal p₁.1 p₁.2) :=
    Classical.choose_spec (h_mum.2.2.2 D₁).exists
  have hspec2 : IsReducedMumford45 p₂.1 p₂.2 ∧ j45ClassOfIdeal D₂ (j45MumfordIdeal p₂.1 p₂.2) :=
    Classical.choose_spec (h_mum.2.2.2 D₂).exists
  have ha1 := cd2_quad_expand hspec1.1.1 hdeg1
  have ha2 := cd2_quad_expand hspec2.1.1 hdeg2
  have hb1 := cd2_lin_expand hspec1.1 hdeg1
  have hb2 := cd2_lin_expand hspec2.1 hdeg2
  obtain ⟨h2b1b0, hb0sq⟩ := cd2_reduced_elim hspec1.1 hdeg1
  obtain ⟨h2d1d0, hd0sq⟩ := cd2_reduced_elim hspec2.1 hdeg2
  obtain ⟨hcong, hmul_id, hred_mul, _, _⟩ := j45_mumford_ideal_comp_and_reduce h_mum
  set L₁ : Polynomial ℚ := -Polynomial.C α₁ * Polynomial.X + Polynomial.C (α₁ * s₁ + α₀)
  set L₂ : Polynomial ℚ := Polynomial.C α₁ * Polynomial.X - Polynomial.C (α₁ * t₁ + α₀)
  have hL_id : L₁ * p₂.1 + L₂ * p₁.1 = Polynomial.C R := by
    rw [ha1, ha2]; dsimp only [L₁, L₂, R, α₁, α₀, s₁, s₂, t₁, t₂]
    simp only [map_add, map_sub, map_mul, map_pow]; ring
  have hR_ne : R ≠ 0 := by
    intro hR0
    by_cases hα1 : α₁ = 0
    · have hα0 : α₀ = 0 := sq_eq_zero_iff.mp (by dsimp only [R] at hR0; rw [hα1] at hR0; linarith)
      have ha_eq : p₁.1 = p₂.1 := by
        rw [ha1, ha2, show -p₁.1.coeff 1 = -p₂.1.coeff 1 from sub_eq_zero.mp hα1,
          show p₁.1.coeff 0 = p₂.1.coeff 0 from (sub_eq_zero.mp hα0).symm]
      have := Polynomial.natDegree_eq_zero_of_isUnit (hcop.isUnit_of_dvd (ha_eq ▸ dvd_refl p₂.1))
      omega
    · set r : ℚ := -α₀ / α₁
      have hr1 : p₁.1.eval r = 0 := by
        rw [ha1]; simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        have : r ^ 2 - s₁ * r + s₂ = R / α₁ ^ 2 := by
          dsimp only [r, R]; field_simp [hα1]; dsimp only [α₁, α₀]; ring
        rw [this, hR0, zero_div]
      have hr2 : p₂.1.eval r = 0 := by
        rw [ha2]; simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        have : r ^ 2 - t₁ * r + t₂ = R / α₁ ^ 2 := by
          dsimp only [r, R]; field_simp [hα1]; dsimp only [α₁, α₀]; ring
        rw [this, hR0, zero_div]
      have := Polynomial.natDegree_eq_zero_of_isUnit
        (hcop.isUnit_of_dvd' (Polynomial.dvd_iff_isRoot.mpr hr1)
          (Polynomial.dvd_iff_isRoot.mpr hr2))
      rw [Polynomial.natDegree_X_sub_C] at this; omega
  have hA_expand : p₁.1 * p₂.1 = Polynomial.X ^ 4 - Polynomial.C (s₁ + t₁) * Polynomial.X ^ 3 +
      Polynomial.C (s₂ + t₂ + s₁ * t₁) * Polynomial.X ^ 2 -
      Polynomial.C (s₁ * t₂ + t₁ * s₂) * Polynomial.X + Polynomial.C (s₂ * t₂) := by
    rw [ha1, ha2]; simp only [map_add, map_mul]; ring
  set u₁ := b₁ * α₀ - b₀ * α₁; set u₀ := b₁ * α₁ * s₂ + b₀ * (α₁ * s₁ + α₀)
  set v₁ := -d₁ * α₀ + d₀ * α₁; set v₀ := -d₁ * α₁ * t₂ - d₀ * (α₁ * t₁ + α₀)
  set u_t : Polynomial ℚ := Polynomial.C u₁ * Polynomial.X + Polynomial.C u₀
  set v_t : Polynomial ℚ := Polynomial.C v₁ * Polynomial.X + Polynomial.C v₀
  have hu_cong : p₁.1 ∣ L₁ * p₁.2 - u_t := ⟨Polynomial.C (-α₁ * b₁), by
    rw [ha1, hb1]; dsimp only [L₁, u_t, u₁, u₀, α₁, α₀, s₁, s₂, b₁, b₀]
    simp only [map_neg, map_add, map_sub, map_mul]; ring⟩
  have hv_cong : p₂.1 ∣ L₂ * p₂.2 - v_t := ⟨Polynomial.C (α₁ * d₁), by
    rw [ha2, hb2]; dsimp only [L₂, v_t, v₁, v₀, α₁, α₀, t₁, t₂, d₁, d₀]
    simp only [map_neg, map_add, map_sub, map_mul]; ring⟩
  have h_add_vec : ∀ ε : ℚ, ε = 1 ∨ ε = -1 → ∃ rε : ℚ, ∀ t : Fin 4,
      (rkummerMap45 h_mum (if ε = 1 then D₁ + D₂ else D₁ - D₂) t : ℚ) =
        rε * j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ ε t := by
    intro ε hε
    set H_num : Polynomial ℚ := p₂.1 * u_t + Polynomial.C ε * p₁.1 * v_t
    set H_t : Polynomial ℚ := Polynomial.C R⁻¹ * H_num
    have hCRinv : Polynomial.C R⁻¹ * Polynomial.C R = (1 : Polynomial ℚ) := by
      rw [← map_mul, inv_mul_cancel₀ hR_ne, map_one]
    have ha1_div : p₁.1 ∣ H_t - p₁.2 := by
      have hd : p₁.1 ∣ H_num - Polynomial.C R * p₁.2 := by
        have : H_num - Polynomial.C R * p₁.2 =
            -(p₂.1 * (L₁ * p₁.2 - u_t)) + p₁.1 * (Polynomial.C ε * v_t - L₂ * p₁.2) := by
          dsimp only [H_num]; linear_combination p₁.2 * hL_id
        rw [this]; exact dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_right hu_cong _)) (dvd_mul_right _ _)
      rcases hd with ⟨k, hk⟩
      exact ⟨Polynomial.C R⁻¹ * k, by
        dsimp only [H_t]; linear_combination Polynomial.C R⁻¹ * hk + p₁.2 * hCRinv⟩
    have ha2_div : p₂.1 ∣ H_t - Polynomial.C ε * p₂.2 := by
      have hd : p₂.1 ∣ H_num - Polynomial.C (ε * R) * p₂.2 := by
        have : H_num - Polynomial.C (ε * R) * p₂.2 =
            -(p₁.1 * (Polynomial.C ε * (L₂ * p₂.2 - v_t))) +
            p₂.1 * (u_t - Polynomial.C ε * L₁ * p₂.2) := by
          dsimp only [H_num]; rw [map_mul]; linear_combination (Polynomial.C ε * p₂.2) * hL_id
        rw [this]
        exact dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hv_cong _) _))
          (dvd_mul_right _ _)
      rcases hd with ⟨k, hk⟩
      exact ⟨Polynomial.C R⁻¹ * k, by
        dsimp only [H_t]; rw [map_mul] at hk
        linear_combination Polynomial.C R⁻¹ * hk + Polynomial.C ε * p₂.2 * hCRinv⟩
    have hε2 : (Polynomial.C ε * p₂.2) ^ 2 = p₂.2 ^ 2 := by rcases hε with rfl | rfl <;> simp
    have ha12_dvd : p₁.1 * p₂.1 ∣ curvePoly45 ℚ - H_t ^ 2 := by
      refine hcop.mul_dvd ?_ ?_
      · have hsq : p₁.1 ∣ p₁.2 ^ 2 - H_t ^ 2 := by
          rw [show p₁.2 ^ 2 - H_t ^ 2 = -(H_t - p₁.2) * (p₁.2 + H_t) by ring]
          exact dvd_mul_of_dvd_left (dvd_neg.mpr ha1_div) _
        simpa [sub_add_sub_cancel] using dvd_add hspec1.1.2.2.2 hsq
      · have hsq : p₂.1 ∣ p₂.2 ^ 2 - H_t ^ 2 := by
          rw [← hε2, show (Polynomial.C ε * p₂.2) ^ 2 - H_t ^ 2 =
            -(H_t - Polynomial.C ε * p₂.2) * (Polynomial.C ε * p₂.2 + H_t) by ring]
          exact dvd_mul_of_dvd_left (dvd_neg.mpr ha2_div) _
        simpa [sub_add_sub_cancel] using dvd_add hspec2.1.2.2.2 hsq
    set C₃ := u₁ + ε * v₁
    set C₂ := (u₀ - t₁ * u₁) + ε * (v₀ - s₁ * v₁)
    set C₁ := (t₂ * u₁ - t₁ * u₀) + ε * (s₂ * v₁ - s₁ * v₀)
    set C₀ := t₂ * u₀ + ε * s₂ * v₀
    have hHnum_eq : H_num = Polynomial.C C₃ * Polynomial.X ^ 3 +
        Polynomial.C C₂ * Polynomial.X ^ 2 + Polynomial.C C₁ * Polynomial.X + Polynomial.C C₀ := by
      dsimp only [H_num, u_t, v_t, C₃, C₂, C₁, C₀]; rw [ha1, ha2]
      simp only [map_add, map_sub, map_mul]; ring
    set E₁ := s₁ + t₁; set E₂ := s₂ + t₂ + s₁ * t₁
    set z₁ := C₃ ^ 2; set z₂ := 5 * R ^ 2 - 2 * C₃ * C₂ - E₁ * C₃ ^ 2
    set z₃ := C₂ ^ 2 + 2 * C₃ * C₁ - E₁ * z₂ - E₂ * C₃ ^ 2
    have hdeg4_eq : H_num ^ 2 - Polynomial.C R ^ 2 * curvePoly45 ℚ =
        (p₁.1 * p₂.1) * (Polynomial.C z₁ * Polynomial.X ^ 2 -
          Polynomial.C z₂ * Polynomial.X + Polynomial.C z₃) := by
      have hdvd_num : p₁.1 * p₂.1 ∣ H_num ^ 2 - Polynomial.C R ^ 2 * curvePoly45 ℚ := by
        rcases ha12_dvd with ⟨q, hq⟩
        refine ⟨-Polynomial.C R ^ 2 * q, ?_⟩
        have hCR_H : Polynomial.C R * H_t = H_num := by
          dsimp only [H_t]; linear_combination H_num * hCRinv
        have hsq : H_num ^ 2 - Polynomial.C R ^ 2 * curvePoly45 ℚ =
            -Polynomial.C R ^ 2 * (curvePoly45 ℚ - H_t ^ 2) := by
          rw [← hCR_H]; ring
        rw [hsq, hq]; ring
      refine sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt
        (dvd_sub hdvd_num (dvd_mul_right _ _)) ?_)
      have hA_deg : (p₁.1 * p₂.1).degree = (4 : ℕ) := by
        rw [Polynomial.degree_eq_natDegree (hspec1.1.1.mul hspec2.1.1).ne_zero,
          Polynomial.natDegree_mul hspec1.1.1.ne_zero hspec2.1.1.ne_zero, hdeg1, hdeg2]
      rw [hA_deg, Polynomial.degree_lt_iff_coeff_zero]; intro n hn
      have hF : curvePoly45 ℚ = Polynomial.C 5 * Polynomial.X ^ 5 -
          Polynomial.C 25 * Polynomial.X ^ 3 + Polynomial.C 20 * Polynomial.X +
          Polynomial.C 25 := by
        simp only [curvePoly45, polyF45, map_ofNat]; ring
      set E₃ := s₁ * t₂ + t₁ * s₂; set E₄ := s₂ * t₂
      have hdiff : H_num ^ 2 - Polynomial.C R ^ 2 * curvePoly45 ℚ -
          (p₁.1 * p₂.1) * (Polynomial.C z₁ * Polynomial.X ^ 2 -
            Polynomial.C z₂ * Polynomial.X + Polynomial.C z₃) =
          Polynomial.C (2 * C₃ * C₀ + 2 * C₂ * C₁ + 25 * R ^ 2 + E₁ * z₃ + E₂ * z₂ + E₃ * z₁) *
            Polynomial.X ^ 3 +
          Polynomial.C (C₁ ^ 2 + 2 * C₂ * C₀ - E₂ * z₃ - E₃ * z₂ - E₄ * z₁) * Polynomial.X ^ 2 +
          Polynomial.C (2 * C₁ * C₀ - 20 * R ^ 2 + E₃ * z₃ + E₄ * z₂) * Polynomial.X +
          Polynomial.C (C₀ ^ 2 - 25 * R ^ 2 - E₄ * z₃) := by
        rw [hHnum_eq, hF, hA_expand]
        dsimp only [z₁, z₂, z₃, E₁, E₂, E₃, E₄]
        clear_value R C₃ C₂ C₁ C₀ s₁ s₂ t₁ t₂
        simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]; ring
      rw [hdiff]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C, show n ≠ 3 by omega, show n ≠ 2 by omega,
        show (1 : ℕ) ≠ n by omega, show n ≠ 0 by omega, ↓reduceIte, mul_zero, add_zero]
    have hdeg4 := j45_kummer_of_deg4_reduction E₁ E₂ (s₁ * t₂ + t₁ * s₂) (s₂ * t₂) C₃ C₂ C₁ C₀ R
      hR_ne (by simpa only [← hA_expand, ← hHnum_eq] using hdeg4_eq)
    obtain ⟨_, a_red, ℓ, μ, ha_mon, ha_le2, hℓ_ne, hμ_ne, hfac, hvec⟩ := hdeg4
    rw [← hA_expand, ← hHnum_eq] at hfac
    rw [← hHnum_eq] at hvec
    set Dε : J45 ℚ := if ε = 1 then D₁ + D₂ else D₁ - D₂
    have hcls2 : j45ClassOfIdeal (if ε = 1 then D₂ else -D₂)
        (j45MumfordIdeal p₂.1 (Polynomial.C ε * p₂.2)) := by
      rcases hε with rfl | rfl
      · simpa using hspec2.2
      · simp only [show (-1 : ℚ) ≠ 1 by norm_num, ↓reduceIte, map_neg, map_one, neg_mul, one_mul]
        exact cd2_class_neg_of_mul_principal
          (fun h0 => hspec2.1.1.ne_zero (congrArg QuadraticAlgebra.re h0))
          (h_mum.2.2.1 p₂.1 p₂.2 hspec2.1.1 hspec2.1.2.2.2) hspec2.2
    have hcls_add : j45ClassOfIdeal Dε (j45MumfordIdeal (p₁.1 * p₂.1) H_t) := by
      have hD_eq : Dε = D₁ + (if ε = 1 then D₂ else -D₂) := by
        rcases hε with rfl | rfl <;> simp [Dε, sub_eq_add_neg, show (-1 : ℚ) ≠ 1 by norm_num]
      rw [hD_eq, ← hmul_id p₁.1 p₂.1 H_t hspec1.1.1 hspec2.1.1 ha12_dvd,
        ← hcong p₁.1 p₁.2 H_t (dvd_neg.mp (by simpa using ha1_div)),
        ← hcong p₂.1 (Polynomial.C ε * p₂.2) H_t (dvd_neg.mp (by simpa using ha2_div))]
      exact cd2_class_add hspec1.2 hcls2
    have hcls_neg_red : j45ClassOfIdeal (-Dε) (j45MumfordIdeal a_red H_t) :=
      cd2_class_neg_of_mul_principal
        (fun h0 => one_ne_zero (congrArg QuadraticAlgebra.im h0))
        (hred_mul (p₁.1 * p₂.1) a_red H_t ℓ (hspec1.1.1.mul hspec2.1.1) ha_mon hℓ_ne hfac)
        hcls_add
    have ha_dvd_H : a_red ∣ curvePoly45 ℚ - H_t ^ 2 :=
      ⟨-(p₁.1 * p₂.1 * Polynomial.C ℓ), by linear_combination -hfac⟩
    have hcls_new : j45ClassOfIdeal Dε (j45MumfordIdeal a_red ((-H_t) %ₘ a_red)) := by
      have h1 : j45ClassOfIdeal (-(-Dε)) (j45MumfordIdeal a_red (-H_t)) :=
        cd2_class_neg_of_mul_principal
          (fun h0 => ha_mon.ne_zero (congrArg QuadraticAlgebra.re h0))
          (h_mum.2.2.1 a_red H_t ha_mon ha_dvd_H) hcls_neg_red
      rw [neg_neg] at h1
      have hdiv_mod : a_red ∣ (-H_t) - (-H_t) %ₘ a_red :=
        ⟨(-H_t) /ₘ a_red, by linear_combination -(Polynomial.modByMonic_add_div (-H_t) a_red)⟩
      rwa [hcong a_red (-H_t) ((-H_t) %ₘ a_red) hdiv_mod] at h1
    have hred_new : IsReducedMumford45 a_red ((-H_t) %ₘ a_red) := by
      refine ⟨ha_mon, ha_le2, Polynomial.degree_modByMonic_lt (-H_t) ha_mon, ?_⟩
      have hdiv_mod : a_red ∣ (-H_t) - (-H_t) %ₘ a_red :=
        ⟨(-H_t) /ₘ a_red, by linear_combination -(Polynomial.modByMonic_add_div (-H_t) a_red)⟩
      have hsq : a_red ∣ (-H_t) ^ 2 - ((-H_t) %ₘ a_red) ^ 2 := by
        rw [show (-H_t) ^ 2 - ((-H_t) %ₘ a_red) ^ 2 =
            ((-H_t) - (-H_t) %ₘ a_red) * ((-H_t) + (-H_t) %ₘ a_red) by ring]
        exact dvd_mul_of_dvd_left hdiv_mod _
      simpa [neg_sq, sub_add_sub_cancel] using dvd_add ha_dvd_H hsq
    have hpair_eq : j45MumfordPair45 h_mum Dε = (a_red, (-H_t) %ₘ a_red) :=
      (h_mum.2.2.2 Dε).unique (Classical.choose_spec (h_mum.2.2.2 Dε).exists) ⟨hred_new, hcls_new⟩
    obtain ⟨_, c_sc, _, hc_sc⟩ := j45_kummer_scale_prim_equiv.1
      (rkummerRat45 a_red ((-H_t) %ₘ a_red)) (cd2_rat_ne_zero ha_le2)
    refine ⟨c_sc * μ⁻¹, fun t => ?_⟩
    have hmap : (rkummerMap45 h_mum Dε t : ℚ) = c_sc * rkummerRat45 a_red ((-H_t) %ₘ a_red) t := by
      dsimp only [rkummerMap45]; rw [hpair_eq]; exact hc_sc t
    have hv : j45CoprimeU4 s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ ε t =
        μ * rkummerRat45 a_red ((-H_t) %ₘ a_red) t := hvec t
    rw [hmap, hv]; field_simp [hμ_ne]
  obtain ⟨rp, hrp⟩ := h_add_vec 1 (Or.inl rfl)
  obtain ⟨rm, hrm⟩ := h_add_vec (-1) (Or.inr rfl)
  simp only [↓reduceIte, show (-1 : ℚ) ≠ 1 by norm_num] at hrp hrm
  obtain ⟨_, c₁, hc₁_pos, hc₁⟩ := j45_kummer_scale_prim_equiv.1
    (rkummerRat45 p₁.1 p₁.2) (cd2_rat_ne_zero (by omega))
  obtain ⟨_, c₂, hc₂_pos, hc₂⟩ := j45_kummer_scale_prim_equiv.1
    (rkummerRat45 p₂.1 p₂.2) (cd2_rat_ne_zero (by omega))
  have hrat1 : rkummerRat45 p₁.1 p₁.2 = X := by
    dsimp only [rkummerRat45]; simp only [hdeg1, ↓reduceIte]; rfl
  have hrat2 : rkummerRat45 p₂.1 p₂.2 = Y := by
    dsimp only [rkummerRat45]; simp only [hdeg2, ↓reduceIte]; rfl
  exact ⟨hR_ne, h2b1b0, hb0sq, h2d1d0, hd0sq, rp, rm, c₁, c₂, hc₁_pos.ne', hc₂_pos.ne', hrp, hrm,
    fun t => by dsimp only [rkummerMap45]; rw [hc₁ t, hrat1],
    fun t => by dsimp only [rkummerMap45]; rw [hc₂ t, hrat2]⟩

end SingmastersConjecture
