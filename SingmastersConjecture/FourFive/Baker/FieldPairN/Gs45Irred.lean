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
public import SingmastersConjecture.FourFive.Baker.FieldPairN.Defs

@[expose] public section

namespace SingmastersConjecture

theorem gs45_irreducible_and_mod19_factorization : Irreducible (polyGs45 ℚ) ∧
    ∃ h₁ h₃ h₆ : Polynomial (ZMod 19),
      h₁.Monic ∧ h₃.Monic ∧ h₆.Monic ∧
      h₁.natDegree = 1 ∧ h₃.natDegree = 3 ∧ h₆.natDegree = 6 ∧
      Irreducible h₁ ∧ Irreducible h₃ ∧ Irreducible h₆ ∧
      IsCoprime h₁ h₃ ∧ IsCoprime h₁ h₆ ∧ IsCoprime h₃ h₆ ∧
      polyGs45 (ZMod 19) = h₁ * h₃ * h₆ :=
by
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hh3_nz : ∀ x : ZMod 19, x ^ 3 + 7 * x ^ 2 + 16 ≠ 0 := by decide
  have hf2_nz : ∀ x : ZMod 19, x ^ 2 + 6 * x + 10 ≠ 0 := by decide
  have hf3_nz : ∀ x : ZMod 19, x ^ 3 + 13 * x ^ 2 + 2 * x + 10 ≠ 0 := by decide
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
    have h : ((2 : ℕ) : Polynomial (ZMod 2)) = 0 := by
      rw [← Polynomial.C_eq_natCast, ZMod.natCast_self, map_zero]
    simpa using h
  let a₁ : Polynomial (ZMod 2) := Polynomial.X ^ 5 + Polynomial.X ^ 2 + 1
  let a₂ : Polynomial (ZMod 2) :=
    Polynomial.X ^ 5 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1
  let q₂ : Polynomial (ZMod 2) := Polynomial.X ^ 2 + Polynomial.X + 1
  have hgs_mod2 : polyGs45 (ZMod 2) = a₁ * a₂ := by
    simp only [polyGs45, a₁, a₂]
    linear_combination
      (-8 * Polynomial.X ^ 8 - Polynomial.X ^ 7 + 31 * Polynomial.X ^ 6 -
        29 * Polynomial.X ^ 5 - 43 * Polynomial.X ^ 4 + 49 * Polynomial.X ^ 3 +
        17 * Polynomial.X ^ 2 - 23 * Polynomial.X - 13) * h2
  have ha1_eq : a₁ = Polynomial.X ^ 5 + (Polynomial.X ^ 2 + 1) := by dsimp [a₁]; ring
  have ha2_eq : a₂ = Polynomial.X ^ 5 +
    (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) := by
    dsimp [a₂]; ring
  have hq2_eq : q₂ = Polynomial.X ^ 2 + (Polynomial.X + 1) := by dsimp [q₂]; ring
  have ha1_monic : a₁.Monic := by
    rw [ha1_eq]; exact Polynomial.monic_X_pow_add (by compute_degree!)
  have ha2_monic : a₂.Monic := by
    rw [ha2_eq]; exact Polynomial.monic_X_pow_add (by compute_degree!)
  have hq2_monic : q₂.Monic := by
    rw [hq2_eq]; exact Polynomial.monic_X_pow_add (by compute_degree!)
  have ha1_deg : a₁.natDegree = 5 := by
    rw [ha1_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_X_pow]; compute_degree!), Polynomial.natDegree_X_pow]
  have ha2_deg : a₂.natDegree = 5 := by
    rw [ha2_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_X_pow]; compute_degree!), Polynomial.natDegree_X_pow]
  have hq2_deg : q₂.natDegree = 2 := by
    rw [hq2_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_X_pow]; compute_degree!), Polynomial.natDegree_X_pow]
  have ha1_noroots : ∀ x : ZMod 2, a₁.eval x ≠ 0 := by
    intro x
    simp only [a₁, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    fin_cases x <;> decide
  have ha2_noroots : ∀ x : ZMod 2, a₂.eval x ≠ 0 := by
    intro x
    simp only [a₂, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    fin_cases x <;> decide
  have hq2_ndvd_a1 : ¬ (q₂ ∣ a₁) := by
    intro hdvd
    have hbez : 1 * a₁ + (Polynomial.X ^ 3 + Polynomial.X ^ 2) * q₂ = 1 := by
      dsimp only [a₁, q₂]
      linear_combination (Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 +
        Polynomial.X ^ 2) * h2
    have hq1 : q₂ ∣ 1 := by
      rw [← hbez]
      exact dvd_add (dvd_mul_of_dvd_right hdvd _) (dvd_mul_left _ _)
    have hle := Polynomial.natDegree_le_of_dvd hq1 one_ne_zero
    rw [hq2_deg, Polynomial.natDegree_one] at hle
    omega
  have hq2_ndvd_a2 : ¬ (q₂ ∣ a₂) := by
    intro hdvd
    have hbez : (Polynomial.X + 1) * a₂ + Polynomial.X ^ 4 * q₂ = 1 := by
      dsimp only [a₂, q₂]
      linear_combination
        (Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 +
          Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X) * h2
    have hq1 : q₂ ∣ 1 := by
      rw [← hbez]
      exact dvd_add (dvd_mul_of_dvd_right hdvd _) (dvd_mul_left _ _)
    have hle := Polynomial.natDegree_le_of_dvd hq1 one_ne_zero
    rw [hq2_deg, Polynomial.natDegree_one] at hle
    omega
  have hirred_deg5_mod2 : ∀ p : Polynomial (ZMod 2),
      p.natDegree = 5 → (∀ x : ZMod 2, p.eval x ≠ 0) → ¬ (q₂ ∣ p) → Irreducible p := by
    intro p hp_deg hp_noroots hp_nq2
    have hp_ne : p ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hp_deg; omega
    have hp_not_unit : ¬ IsUnit p := by
      intro hu
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hp_ne, hp_deg] at hu
      exact absurd hu (by decide)
    refine ⟨hp_not_unit, fun u v hpuv => ?_⟩
    have hu_ne : u ≠ 0 := by intro h0; rw [h0, zero_mul] at hpuv; exact hp_ne hpuv
    have hv_ne : v ≠ 0 := by intro h0; rw [h0, mul_zero] at hpuv; exact hp_ne hpuv
    have hdeg_sum : u.natDegree + v.natDegree = 5 := by
      rw [← Polynomial.natDegree_mul hu_ne hv_ne, ← hpuv, hp_deg]
    by_cases hu0 : u.natDegree = 0
    · left
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hu_ne, hu0]
      rfl
    by_cases hv0 : v.natDegree = 0
    · right
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hv_ne, hv0]
      rfl
    have hsmall : ∃ w : Polynomial (ZMod 2), w ∣ p ∧ w ≠ 0 ∧ 1 ≤ w.natDegree ∧ w.natDegree ≤ 2 := by
      by_cases hule : u.natDegree ≤ 2
      · exact ⟨u, ⟨v, hpuv⟩, hu_ne, by omega, hule⟩
      · exact ⟨v, ⟨u, by rw [mul_comm, hpuv]⟩, hv_ne, by omega, by omega⟩
    rcases hsmall with ⟨w, hw_dvd, hw_ne, hw_ge1, hw_le2⟩
    have hw_lc : w.leadingCoeff = 1 :=
      (hz2 w.leadingCoeff).resolve_left (Polynomial.leadingCoeff_ne_zero.mpr hw_ne)
    have hroot_absurd : ∀ x : ZMod 2, w.eval x = 0 → False := by
      intro x hx
      rcases hw_dvd with ⟨t, ht⟩
      have hp0 : p.eval x = 0 := by rw [ht, Polynomial.eval_mul, hx, zero_mul]
      exact hp_noroots x hp0
    exfalso
    have hw_cases : w.natDegree = 1 ∨ w.natDegree = 2 := by omega
    rcases hw_cases with hw1 | hw2
    · have hw_expand : w = Polynomial.C (w.coeff 0) + Polynomial.X := by
        have hsum := Polynomial.as_sum_range_C_mul_X_pow w
        rw [hw1, Finset.sum_range_succ, Finset.sum_range_one] at hsum
        have hc1 : w.coeff 1 = 1 := by rw [← hw_lc, ← Polynomial.coeff_natDegree, hw1]
        simpa [hc1] using hsum
      rcases hz2 (w.coeff 0) with hc0 | hc0
      · apply hroot_absurd 0
        rw [hw_expand, hc0]; simp
      · apply hroot_absurd 1
        rw [hw_expand, hc0]
        simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
        decide
    · have hw_expand : w = Polynomial.C (w.coeff 0) + Polynomial.C (w.coeff 1) * Polynomial.X +
          Polynomial.X ^ 2 := by
        have hsum := Polynomial.as_sum_range_C_mul_X_pow w
        rw [hw2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
        have hc2 : w.coeff 2 = 1 := by rw [← hw_lc, ← Polynomial.coeff_natDegree, hw2]
        simpa [hc2] using hsum
      rcases hz2 (w.coeff 0) with hc0 | hc0 <;> rcases hz2 (w.coeff 1) with hc1 | hc1
      · apply hroot_absurd 0
        rw [hw_expand, hc0, hc1]; simp
      · apply hroot_absurd 0
        rw [hw_expand, hc0, hc1]; simp
      · apply hroot_absurd 1
        rw [hw_expand, hc0, hc1]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X]
        decide
      · have hq2_eq_w : q₂ = w := by
          rw [hw_expand, hc0, hc1]; dsimp only [q₂]; simp only [map_one, one_mul]; ring
        exact hp_nq2 (hq2_eq_w ▸ hw_dvd)
  have ha1_irred : Irreducible a₁ := hirred_deg5_mod2 a₁ ha1_deg ha1_noroots hq2_ndvd_a1
  have ha2_irred : Irreducible a₂ := hirred_deg5_mod2 a₂ ha2_deg ha2_noroots hq2_ndvd_a2
  have h19 : (19 : Polynomial (ZMod 19)) = 0 := by
    have h : ((19 : ℕ) : Polynomial (ZMod 19)) = 0 := by
      rw [← Polynomial.C_eq_natCast, ZMod.natCast_self, map_zero]
    simpa using h
  let h₁ : Polynomial (ZMod 19) := Polynomial.X + 6
  let h₃ : Polynomial (ZMod 19) := Polynomial.X ^ 3 + 7 * Polynomial.X ^ 2 + 16
  let h₆ : Polynomial (ZMod 19) :=
    Polynomial.X ^ 6 + 6 * Polynomial.X ^ 5 + 17 * Polynomial.X ^ 4 +
    5 * Polynomial.X ^ 3 + 4 * Polynomial.X ^ 2 + 13 * Polynomial.X + 13
  have hgs_mod19 : polyGs45 (ZMod 19) = h₁ * h₃ * h₆ := by
    simp only [polyGs45, h₁, h₃, h₆]
    linear_combination
      (-Polynomial.X ^ 9 - 8 * Polynomial.X ^ 8 - 26 * Polynomial.X ^ 7 -
        48 * Polynomial.X ^ 6 - 62 * Polynomial.X ^ 5 - 113 * Polynomial.X ^ 4 -
        61 * Polynomial.X ^ 3 - 58 * Polynomial.X ^ 2 - 79 * Polynomial.X - 67) * h19
  have hh1_eq : h₁ = Polynomial.X + Polynomial.C (6 : ZMod 19) := by
    dsimp only [h₁]; rw [map_ofNat]
  have hh3_eq : h₃ = Polynomial.X ^ 3 + (7 * Polynomial.X ^ 2 + 16) := by dsimp [h₃]; ring
  have hh6_eq : h₆ = Polynomial.X ^ 6 +
      (6 * Polynomial.X ^ 5 + 17 * Polynomial.X ^ 4 + 5 * Polynomial.X ^ 3 +
       4 * Polynomial.X ^ 2 + 13 * Polynomial.X + 13) := by dsimp [h₆]; ring
  have hm₁ : h₁.Monic := by rw [hh1_eq]; exact Polynomial.monic_X_add_C 6
  have hm₃ : h₃.Monic := by rw [hh3_eq]; exact Polynomial.monic_X_pow_add (by compute_degree!)
  have hm₆ : h₆.Monic := by rw [hh6_eq]; exact Polynomial.monic_X_pow_add (by compute_degree!)
  have hd₁ : h₁.natDegree = 1 := by rw [hh1_eq]; exact Polynomial.natDegree_X_add_C 6
  have hd₃ : h₃.natDegree = 3 := by
    rw [hh3_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_X_pow]; compute_degree!), Polynomial.natDegree_X_pow]
  have hd₆ : h₆.natDegree = 6 := by
    rw [hh6_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_X_pow]; compute_degree!), Polynomial.natDegree_X_pow]
  have hi₁ : Irreducible h₁ := by
    apply Polynomial.irreducible_of_degree_eq_one
    rw [Polynomial.degree_eq_natDegree hm₁.ne_zero, hd₁]
    rfl
  have hi₃ : Irreducible h₃ := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [hd₃]; decide
    · intro x hx
      rw [Polynomial.IsRoot.def] at hx
      simp only [h₃, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_ofNat] at hx
      exact hh3_nz x hx
  have hc₁₃ : IsCoprime h₁ h₃ := by
    refine ⟨4 * Polynomial.X ^ 2 + 4 * Polynomial.X + 14, 15, ?_⟩
    dsimp only [h₁, h₃]
    linear_combination
      (Polynomial.X ^ 3 + 7 * Polynomial.X ^ 2 + 2 * Polynomial.X + 17) * h19
  have hc₁₆ : IsCoprime h₁ h₆ := by
    refine ⟨10 * Polynomial.X ^ 5 + 18 * Polynomial.X ^ 3 + 18 * Polynomial.X ^ 2 +
      8 * Polynomial.X + 6, 9, ?_⟩
    dsimp only [h₁, h₆]
    linear_combination
      (Polynomial.X ^ 6 + 6 * Polynomial.X ^ 5 + 9 * Polynomial.X ^ 4 +
        9 * Polynomial.X ^ 3 + 8 * Polynomial.X ^ 2 + 9 * Polynomial.X + 8) * h19
  have hc₃₆ : IsCoprime h₃ h₆ := by
    refine ⟨8 * Polynomial.X ^ 5 + 5 * Polynomial.X ^ 4 + 7 * Polynomial.X ^ 3 +
      2 * Polynomial.X ^ 2 + 5 * Polynomial.X + 4,
      11 * Polynomial.X ^ 2 + 6 * Polynomial.X + 1, ?_⟩
    dsimp only [h₃, h₆]
    linear_combination
      (Polynomial.X ^ 8 + 7 * Polynomial.X ^ 7 + 14 * Polynomial.X ^ 6 +
        18 * Polynomial.X ^ 5 + 10 * Polynomial.X ^ 4 + 17 * Polynomial.X ^ 3 +
        15 * Polynomial.X ^ 2 + 9 * Polynomial.X + 4) * h19
  let f₂ : Polynomial (ZMod 19) := Polynomial.X ^ 2 + 6 * Polynomial.X + 10
  let f₃ : Polynomial (ZMod 19) :=
    Polynomial.X ^ 3 + 13 * Polynomial.X ^ 2 + 2 * Polynomial.X + 10
  let P : Polynomial (ZMod 19) :=
    2 * Polynomial.X ^ 5 + 15 * Polynomial.X ^ 4 + 7 * Polynomial.X ^ 3 +
    3 * Polynomial.X ^ 2 + 18 * Polynomial.X + 5
  have hf2_eq : f₂ = Polynomial.X ^ 2 + (6 * Polynomial.X + 10) := by dsimp [f₂]; ring
  have hf3_eq : f₃ = Polynomial.X ^ 3 + (13 * Polynomial.X ^ 2 + 2 * Polynomial.X + 10) := by
    dsimp [f₃]; ring
  have hf2_monic : f₂.Monic := by
    rw [hf2_eq]; exact Polynomial.monic_X_pow_add (by compute_degree!)
  have hf3_monic : f₃.Monic := by
    rw [hf3_eq]; exact Polynomial.monic_X_pow_add (by compute_degree!)
  have hf2_deg : f₂.natDegree = 2 := by
    rw [hf2_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_X_pow]; compute_degree!), Polynomial.natDegree_X_pow]
  have hf3_deg : f₃.natDegree = 3 := by
    rw [hf3_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_X_pow]; compute_degree!), Polynomial.natDegree_X_pow]
  have hf2_irred : Irreducible f₂ := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [hf2_deg]; decide
    · intro x hx
      rw [Polynomial.IsRoot.def] at hx
      simp only [f₂, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_ofNat] at hx
      exact hf2_nz x hx
  have hf3_irred : Irreducible f₃ := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [hf3_deg]; decide
    · intro x hx
      rw [Polynomial.IsRoot.def] at hx
      simp only [f₃, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_ofNat] at hx
      exact hf3_nz x hx
  let K₂ := AdjoinRoot f₂
  have : Fact (Irreducible f₂) := ⟨hf2_irred⟩
  let pb₂ := AdjoinRoot.powerBasis hf2_monic.ne_zero
  have hfinrank_K2 : Module.finrank (ZMod 19) K₂ = 2 := by
    rw [pb₂.finrank, AdjoinRoot.powerBasis_dim, hf2_deg]
  have : Module.Finite (ZMod 19) K₂ := pb₂.finite
  let f₃' : Polynomial K₂ := f₃.map (algebraMap (ZMod 19) K₂)
  have hf3'_monic : f₃'.Monic := hf3_monic.map _
  have hf3'_deg : f₃'.natDegree = 3 := by
    rw [hf3_monic.natDegree_map, hf3_deg]
  have hf3'_irred : Irreducible f₃' := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [hf3'_deg]; decide
    · intro x hx
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at hx
      have hx_int : IsIntegral (ZMod 19) x := ⟨f₃, hf3_monic, hx⟩
      have hdvd : minpoly (ZMod 19) x ∣ f₃ := minpoly.dvd (ZMod 19) x hx
      have hm_irred : Irreducible (minpoly (ZMod 19) x) := minpoly.irreducible hx_int
      have hassoc : Associated f₃ (minpoly (ZMod 19) x) :=
        ((Irreducible.dvd_iff hf3_irred).mp hdvd).resolve_left hm_irred.not_isUnit
      have hm_eq : f₃ = minpoly (ZMod 19) x :=
        Polynomial.eq_of_monic_of_associated hf3_monic (minpoly.monic hx_int) hassoc
      have hdim_x : Module.finrank (ZMod 19) (Algebra.adjoin (ZMod 19) ({x} : Set K₂)) = 3 := by
        rw [(Algebra.adjoin.powerBasis hx_int).finrank, Algebra.adjoin.powerBasis_dim hx_int,
          ← hm_eq, hf3_deg]
      have hle : Module.finrank (ZMod 19) (Algebra.adjoin (ZMod 19) ({x} : Set K₂)).toSubmodule ≤
          Module.finrank (ZMod 19) K₂ := Submodule.finrank_le _
      change Module.finrank (ZMod 19) (Algebra.adjoin (ZMod 19) ({x} : Set K₂)) ≤
          Module.finrank (ZMod 19) K₂ at hle
      omega
  let K₆ := AdjoinRoot f₃'
  have : Fact (Irreducible f₃') := ⟨hf3'_irred⟩
  let pb₆ := AdjoinRoot.powerBasis hf3'_monic.ne_zero
  have hfinrank_K2_K6 : Module.finrank K₂ K₆ = 3 := by
    rw [pb₆.finrank, AdjoinRoot.powerBasis_dim, hf3'_deg]
  have : Module.Finite K₂ K₆ := pb₆.finite
  have hfinrank_K6 : Module.finrank (ZMod 19) K₆ = 6 := by
    have hmul := Module.finrank_mul_finrank (ZMod 19) K₂ K₆
    rw [hfinrank_K2, hfinrank_K2_K6] at hmul
    omega
  let ρ : K₆ := algebraMap K₂ K₆ (AdjoinRoot.root f₂)
  let σ : K₆ := AdjoinRoot.root f₃'
  let γ : K₆ := ρ + σ
  have h19_K6 : (19 : K₆) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 19) K₆) 19,
      show (19 : ZMod 19) = 0 from by simpa using ZMod.natCast_self 19, map_zero]
  have hρ_raw : ρ ^ 2 + 6 * ρ + 10 = 0 := by
    have h0 : Polynomial.aeval (AdjoinRoot.root f₂) f₂ = 0 := AdjoinRoot.eval₂_root f₂
    simp only [f₂, map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X] at h0
    have h1 := congrArg (algebraMap K₂ K₆) h0
    simpa only [ρ, map_add, map_mul, map_pow, map_ofNat, map_zero] using h1
  have hρ : ρ ^ 2 - (13 * ρ + 9) = 0 := by
    linear_combination hρ_raw - (ρ + 1) * h19_K6
  have hσ_raw : σ ^ 3 + 13 * σ ^ 2 + 2 * σ + 10 = 0 := by
    have hf3'_expand : f₃' = Polynomial.X ^ 3 + 13 * Polynomial.X ^ 2 + 2 * Polynomial.X + 10 := by
      simp only [f₃', f₃, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_ofNat]
    have h0 : Polynomial.aeval σ f₃' = 0 := AdjoinRoot.eval₂_root f₃'
    have h1 : Polynomial.aeval σ
        (Polynomial.X ^ 3 + 13 * Polynomial.X ^ 2 + 2 * Polynomial.X + 10 : Polynomial K₂) = 0 := by
      rw [← hf3'_expand]; exact h0
    simpa only [map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X] using h1
  have hσ : σ ^ 3 - (6 * σ ^ 2 + 17 * σ + 9) = 0 := by
    linear_combination hσ_raw - (σ ^ 2 + σ + 1) * h19_K6
  have hγ2 : γ ^ 2 = 2 * ρ * σ + 13 * ρ + σ ^ 2 + 9 := by
    dsimp only [γ]
    linear_combination hρ
  have hγ3 : γ ^ 3 = 3 * ρ * σ ^ 2 + ρ * σ + 7 * ρ + 6 * σ ^ 2 + 6 * σ + 12 := by
    have hstep : γ ^ 3 = γ ^ 2 * (ρ + σ) := by dsimp only [γ]; ring
    rw [hstep, hγ2]
    linear_combination
      (2 * σ + 13) * hρ + hσ + (2 * ρ * σ + 9 * ρ + 2 * σ + 6) * h19_K6
  have hγ4 : γ ^ 4 = 7 * ρ * σ ^ 2 + ρ * σ + 16 * ρ + 12 * σ ^ 2 + 9 * σ + 3 := by
    have hstep : γ ^ 4 = γ ^ 3 * (ρ + σ) := by dsimp only [γ]; ring
    rw [hstep, hγ3]
    linear_combination
      (3 * σ ^ 2 + σ + 7) * hρ + (3 * ρ + 6) * hσ +
        (3 * ρ * σ ^ 2 + 4 * ρ * σ + 6 * ρ + 3 * σ ^ 2 + 6 * σ + 6) * h19_K6
  have hγ5 : γ ^ 5 = 13 * ρ * σ ^ 2 + 5 * ρ * σ + 8 * ρ + 11 * σ ^ 2 + 7 * σ + 5 := by
    have hstep : γ ^ 5 = γ ^ 4 * (ρ + σ) := by dsimp only [γ]; ring
    rw [hstep, hγ4]
    linear_combination
      (7 * σ ^ 2 + σ + 16) * hρ + (7 * ρ + 12) * hσ +
        (7 * ρ * σ ^ 2 + 8 * ρ * σ + 14 * ρ + 7 * σ ^ 2 + 11 * σ + 13) * h19_K6
  have hγ6 : γ ^ 6 = 16 * ρ * σ ^ 2 + 16 * ρ * σ + 17 * ρ + 9 * σ := by
    have hstep : γ ^ 6 = γ ^ 5 * (ρ + σ) := by dsimp only [γ]; ring
    rw [hstep, hγ5]
    linear_combination
      (13 * σ ^ 2 + 5 * σ + 8) * hρ + (13 * ρ + 11) * hσ +
        (13 * ρ * σ ^ 2 + 15 * ρ * σ + 11 * ρ + 10 * σ ^ 2 + 12 * σ + 9) * h19_K6
  have hγ_root : Polynomial.aeval γ h₆ = 0 := by
    simp only [h₆, map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X]
    rw [hγ6, hγ5, hγ4, hγ3, hγ2]
    dsimp only [γ]
    linear_combination
      (12 * ρ * σ ^ 2 + 4 * ρ * σ + 23 * ρ + 16 * σ ^ 2 + 13 * σ + 10) * h19_K6
  have hγ_rho : Polynomial.aeval γ P = ρ := by
    simp only [P, map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X]
    rw [hγ5, hγ4, hγ3, hγ2]
    dsimp only [γ]
    linear_combination
      (8 * ρ * σ ^ 2 + 2 * ρ * σ + 19 * ρ + 13 * σ ^ 2 + 11 * σ + 9) * h19_K6
  let S : Subalgebra (ZMod 19) K₆ := Algebra.adjoin (ZMod 19) ({γ} : Set K₆)
  have hγ_mem : γ ∈ S := Algebra.subset_adjoin rfl
  have hρ_mem : ρ ∈ S := by
    rw [← hγ_rho]
    exact Polynomial.aeval_mem_adjoin_singleton (ZMod 19) γ
  have hσ_mem : σ ∈ S := by
    have hsub : σ = γ - ρ := by dsimp only [γ]; ring
    rw [hsub]
    exact sub_mem hγ_mem hρ_mem
  have hK2_mem : ∀ c : K₂, algebraMap K₂ K₆ c ∈ S := by
    intro c
    refine AdjoinRoot.induction_on f₂ c fun p => ?_
    rw [← AdjoinRoot.aeval_eq p]
    have hhom : algebraMap K₂ K₆ (Polynomial.aeval (AdjoinRoot.root f₂) p) =
        Polynomial.aeval ρ p := by
      change (IsScalarTower.toAlgHom (ZMod 19) K₂ K₆) (Polynomial.aeval (AdjoinRoot.root f₂) p) = _
      rw [← Polynomial.aeval_algHom_apply]
      rfl
    rw [hhom]
    have hle : Algebra.adjoin (ZMod 19) ({ρ} : Set K₆) ≤ S :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr hρ_mem)
    exact hle (Polynomial.aeval_mem_adjoin_singleton (ZMod 19) ρ)
  have hS_top : S.toSubmodule = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro z
    change z ∈ S
    refine AdjoinRoot.induction_on f₃' z fun q => ?_
    rw [← AdjoinRoot.aeval_eq q, Polynomial.aeval_def]
    refine Polynomial.induction_on' q (fun q₁ q₂ h1 h2 => ?_) (fun n c => ?_)
    · rw [Polynomial.eval₂_add]; exact add_mem h1 h2
    · rw [Polynomial.eval₂_monomial]
      exact mul_mem (hK2_mem c) (pow_mem hσ_mem n)
  have hirred_of_prim_elem : ∀ {E : Type} [Field E] [Algebra (ZMod 19) E]
    [Module.Finite (ZMod 19) E],
      Module.finrank (ZMod 19) E = 6 →
      ∀ (g : E), Polynomial.aeval g h₆ = 0 →
        (Algebra.adjoin (ZMod 19) ({g} : Set E)).toSubmodule = ⊤ →
        Irreducible h₆ := by
    intro E _ _ _ hfinE g hg_root hg_top
    have hfinrank_Sg : Module.finrank (ZMod 19) (Algebra.adjoin (ZMod 19) ({g} : Set E)) = 6 := by
      change Module.finrank (ZMod 19) (Algebra.adjoin (ZMod 19) ({g} : Set E)).toSubmodule = 6
      rw [hg_top, finrank_top, hfinE]
    have hg_int : IsIntegral (ZMod 19) g := ⟨h₆, hm₆, hg_root⟩
    have hmg_deg : (minpoly (ZMod 19) g).natDegree = 6 := by
      have h1 := (Algebra.adjoin.powerBasis hg_int).finrank
      rw [Algebra.adjoin.powerBasis_dim hg_int] at h1
      omega
    have hmg_eq_h6 : h₆ = minpoly (ZMod 19) g := by
      rcases minpoly.dvd (ZMod 19) g hg_root with ⟨r, hr⟩
      have hmg_monic : (minpoly (ZMod 19) g).Monic := minpoly.monic hg_int
      have hr_ne : r ≠ 0 := by intro h0; rw [h0, mul_zero] at hr; exact hm₆.ne_zero hr
      have hr_deg : r.natDegree = 0 := by
        have hdeg := congrArg Polynomial.natDegree hr
        rw [hd₆, Polynomial.natDegree_mul hmg_monic.ne_zero hr_ne, hmg_deg] at hdeg
        omega
      have hr_C : r = Polynomial.C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hr_deg
      have hlc := congrArg Polynomial.leadingCoeff hr
      rw [hm₆.leadingCoeff, Polynomial.leadingCoeff_mul, hmg_monic.leadingCoeff, one_mul,
        hr_C, Polynomial.leadingCoeff_C] at hlc
      rw [hr, hr_C, ← hlc, map_one, mul_one]
    rw [hmg_eq_h6]
    exact minpoly.irreducible hg_int
  have : Module.Finite (ZMod 19) K₆ := Module.Finite.trans K₂ K₆
  have hi₆ : Irreducible h₆ := hirred_of_prim_elem hfinrank_K6 γ hγ_root hS_top
  have dvd_irreducible_natDegree : ∀ {k : Type} [Field k] {q D : Polynomial k},
      Irreducible q → D ∣ q → D.natDegree = 0 ∨ D.natDegree = q.natDegree := by
    intro k _ q D hq hD
    rcases (Irreducible.dvd_iff hq).mp hD with hunit | hassoc
    · left
      rcases Polynomial.isUnit_iff.mp hunit with ⟨r, _, rfl⟩
      exact Polynomial.natDegree_C r
    · right
      rcases hassoc with ⟨u, hu⟩
      rcases Polynomial.isUnit_iff.mp u.isUnit with ⟨r, hr, hru⟩
      have hu_ne : (u : Polynomial k) ≠ 0 := u.ne_zero
      rw [← hu, Polynomial.natDegree_mul hq.ne_zero hu_ne, ← hru, Polynomial.natDegree_C, add_zero]
  have dvd_mul_irreducible_natDegree : ∀ {k : Type} [Field k] {q B D : Polynomial k},
      Irreducible q → B ≠ 0 → D ∣ q * B →
      (∃ R, R ∣ B ∧ D.natDegree = q.natDegree + R.natDegree) ∨ D ∣ B := by
    intro k _ q B D hq hB hD
    by_cases hqD : q ∣ D
    · left
      rcases hqD with ⟨R, rfl⟩
      have hRB : R ∣ B := (mul_dvd_mul_iff_left hq.ne_zero).mp hD
      have hR_ne : R ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hD
        rcases hD with ⟨t, ht⟩
        rw [zero_mul] at ht
        exact mul_ne_zero hq.ne_zero hB ht
      exact ⟨R, hRB, Polynomial.natDegree_mul hq.ne_zero hR_ne⟩
    · right
      have hrel : IsRelPrime D q := ((hq.isRelPrime_iff_not_dvd).mpr hqD).symm
      exact hrel.dvd_of_dvd_mul_left hD
  have hmod2_degs : ∀ D : Polynomial (ZMod 2), D ∣ polyGs45 (ZMod 2) →
      D.natDegree = 0 ∨ D.natDegree = 5 ∨ D.natDegree = 10 := by
    intro D hD
    rw [hgs_mod2] at hD
    rcases dvd_mul_irreducible_natDegree ha1_irred ha2_monic.ne_zero hD with
      ⟨R, hR, hDR⟩ | hDa2
    · rcases dvd_irreducible_natDegree ha2_irred hR with hR0 | hR5
      · right; left; omega
      · right; right; omega
    · rcases dvd_irreducible_natDegree ha2_irred hDa2 with hD0 | hD5
      · left; exact hD0
      · right; left; omega
  have hmod19_deg_ne5 : ∀ D : Polynomial (ZMod 19), D ∣ polyGs45 (ZMod 19) →
      D.natDegree ≠ 5 := by
    intro D hD
    rw [hgs_mod19, mul_assoc] at hD
    have h36_ne : h₃ * h₆ ≠ 0 := mul_ne_zero hm₃.ne_zero hm₆.ne_zero
    have hdeg36 : ∀ E : Polynomial (ZMod 19), E ∣ h₃ * h₆ →
        E.natDegree = 0 ∨ E.natDegree = 3 ∨ E.natDegree = 6 ∨ E.natDegree = 9 := by
      intro E hE
      rcases dvd_mul_irreducible_natDegree hi₃ hm₆.ne_zero hE with ⟨R, hR, hER⟩ | hEh6
      · rcases dvd_irreducible_natDegree hi₆ hR with hR0 | hR6 <;> omega
      · rcases dvd_irreducible_natDegree hi₆ hEh6 with hE0 | hE6 <;> omega
    rcases dvd_mul_irreducible_natDegree hi₁ h36_ne hD with ⟨R, hR, hDR⟩ | hD36
    · rcases hdeg36 R hR with h | h | h | h <;> omega
    · rcases hdeg36 D hD36 with h | h | h | h <;> omega
  let gZ : Polynomial ℤ := polyGs45 ℤ
  have hgZ_eq : gZ = Polynomial.X ^ 10 +
      (-15 * Polynomial.X ^ 8 + 63 * Polynomial.X ^ 6 - 55 * Polynomial.X ^ 5 -
        85 * Polynomial.X ^ 4 + 100 * Polynomial.X ^ 3 + 36 * Polynomial.X ^ 2 -
        45 * Polynomial.X - 25) := by
    dsimp only [gZ, polyGs45]; ring
  have hgZ_monic : gZ.Monic := by
    rw [hgZ_eq]; exact Polynomial.monic_X_pow_add (by compute_degree!)
  have hgZ_deg : gZ.natDegree = 10 := by
    rw [hgZ_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_X_pow]; compute_degree!), Polynomial.natDegree_X_pow]
  have hgZ_map_Q : gZ.map (Int.castRingHom ℚ) = polyGs45 ℚ := by
    simp only [gZ, polyGs45, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
  have hgZ_map_2 : gZ.map (Int.castRingHom (ZMod 2)) = polyGs45 (ZMod 2) := by
    simp only [gZ, polyGs45, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
  have hgZ_map_19 : gZ.map (Int.castRingHom (ZMod 19)) = polyGs45 (ZMod 19) := by
    simp only [gZ, polyGs45, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
  have hgZ_irred : Irreducible gZ := by
    have hgZ_not_unit : ¬ IsUnit gZ := by
      intro hu
      rcases Polynomial.isUnit_iff.mp hu with ⟨r, _, hr⟩
      have h0 : gZ.natDegree = 0 := by rw [← hr, Polynomial.natDegree_C]
      omega
    refine ⟨hgZ_not_unit, fun P Q hPQ => ?_⟩
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hPn, hQn⟩
    have hP_ne : P ≠ 0 := by intro h0; rw [h0, zero_mul] at hPQ; exact hgZ_monic.ne_zero hPQ
    have hQ_ne : Q ≠ 0 := by intro h0; rw [h0, mul_zero] at hPQ; exact hgZ_monic.ne_zero hPQ
    have hlc_mul : P.leadingCoeff * Q.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hPQ, hgZ_monic.leadingCoeff]
    have hP_lc_unit : IsUnit P.leadingCoeff := IsUnit.of_mul_eq_one Q.leadingCoeff hlc_mul
    have hQ_lc_unit : IsUnit Q.leadingCoeff :=
      IsUnit.of_mul_eq_one P.leadingCoeff (by rw [mul_comm]; exact hlc_mul)
    have hP_deg_pos : 1 ≤ P.natDegree := by
      by_contra hlt
      have hP0 : P.natDegree = 0 := by omega
      have hPC : P = Polynomial.C P.leadingCoeff := by
        rw [← Polynomial.coeff_natDegree, hP0]
        exact Polynomial.eq_C_of_natDegree_eq_zero hP0
      exact hPn (Polynomial.isUnit_iff.mpr ⟨P.leadingCoeff, hP_lc_unit, hPC.symm⟩)
    have hQ_deg_pos : 1 ≤ Q.natDegree := by
      by_contra hlt
      have hQ0 : Q.natDegree = 0 := by omega
      have hQC : Q = Polynomial.C Q.leadingCoeff := by
        rw [← Polynomial.coeff_natDegree, hQ0]
        exact Polynomial.eq_C_of_natDegree_eq_zero hQ0
      exact hQn (Polynomial.isUnit_iff.mpr ⟨Q.leadingCoeff, hQ_lc_unit, hQC.symm⟩)
    have hdeg_sum : P.natDegree + Q.natDegree = 10 := by
      rw [← Polynomial.natDegree_mul hP_ne hQ_ne, ← hPQ, hgZ_deg]
    have hP2_deg : (P.map (Int.castRingHom (ZMod 2))).natDegree = P.natDegree :=
      Polynomial.natDegree_map_of_leadingCoeff_ne_zero _
        (hP_lc_unit.map (Int.castRingHom (ZMod 2))).ne_zero
    have hP19_deg : (P.map (Int.castRingHom (ZMod 19))).natDegree = P.natDegree :=
      Polynomial.natDegree_map_of_leadingCoeff_ne_zero _
        (hP_lc_unit.map (Int.castRingHom (ZMod 19))).ne_zero
    have hP2_dvd : P.map (Int.castRingHom (ZMod 2)) ∣ polyGs45 (ZMod 2) := by
      refine ⟨Q.map (Int.castRingHom (ZMod 2)), ?_⟩
      rw [← Polynomial.map_mul, ← hPQ, hgZ_map_2]
    have hP19_dvd : P.map (Int.castRingHom (ZMod 19)) ∣ polyGs45 (ZMod 19) := by
      refine ⟨Q.map (Int.castRingHom (ZMod 19)), ?_⟩
      rw [← Polynomial.map_mul, ← hPQ, hgZ_map_19]
    have h2_cases := hmod2_degs _ hP2_dvd
    have h19_ne5 := hmod19_deg_ne5 _ hP19_dvd
    omega
  have hgQ_irred : Irreducible (polyGs45 ℚ) := by
    rw [← hgZ_map_Q]
    exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      hgZ_monic.isPrimitive).mp hgZ_irred
  exact ⟨hgQ_irred, h₁, h₃, h₆, hm₁, hm₃, hm₆, hd₁, hd₃, hd₆, hi₁, hi₃, hi₆,
    hc₁₃, hc₁₆, hc₃₆, hgs_mod19⟩

end SingmastersConjecture
