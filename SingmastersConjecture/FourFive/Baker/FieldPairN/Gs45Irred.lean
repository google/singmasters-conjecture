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
  have hz19_h3 : ∀ x : ZMod 19, x ^ 3 + (7 * x ^ 2 + 16) ≠ 0 := by decide
  have hz19_f2 : ∀ x : ZMod 19, x ^ 2 + (6 * x + 10) ≠ 0 := by decide
  have hz19_f3 : ∀ x : ZMod 19, x ^ 3 + (13 * x ^ 2 + 2 * x + 10) ≠ 0 := by decide
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
    rw [← map_ofNat Polynomial.C 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
  have h19 : (19 : Polynomial (ZMod 19)) = 0 := by
    rw [← map_ofNat Polynomial.C 19, show (19 : ZMod 19) = 0 from rfl, map_zero]
  let a₁ : Polynomial (ZMod 2) := Polynomial.X ^ 5 + (Polynomial.X ^ 2 + 1)
  let a₂ : Polynomial (ZMod 2) :=
    Polynomial.X ^ 5 + (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1)
  let q₂ : Polynomial (ZMod 2) := Polynomial.X ^ 2 + (Polynomial.X + 1)
  have hgs_mod2 : polyGs45 (ZMod 2) = a₁ * a₂ := by
    simp only [polyGs45, a₁, a₂]
    linear_combination (-8 * Polynomial.X ^ 8 - Polynomial.X ^ 7 + 31 * Polynomial.X ^ 6 -
      29 * Polynomial.X ^ 5 - 43 * Polynomial.X ^ 4 + 49 * Polynomial.X ^ 3 +
      17 * Polynomial.X ^ 2 - 23 * Polynomial.X - 13) * h2
  have mon_deg (k : Type) [Field k] (n : ℕ) (t : Polynomial k) (hdeg : t.degree < n)
      (hnd : t.natDegree < n) :
      (Polynomial.X ^ n + t).Monic ∧ (Polynomial.X ^ n + t).natDegree = n :=
    ⟨Polynomial.monic_X_pow_add hdeg, by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
        (by rw [Polynomial.natDegree_X_pow]; exact hnd), Polynomial.natDegree_X_pow]⟩
  have ⟨ha1_monic, ha1_deg⟩ :=
    mon_deg (ZMod 2) 5 (Polynomial.X ^ 2 + 1) (by compute_degree!) (by compute_degree!)
  have ⟨ha2_monic, ha2_deg⟩ :=
    mon_deg (ZMod 2) 5 (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1)
      (by compute_degree!) (by compute_degree!)
  have ⟨_, hq2_deg⟩ :=
    mon_deg (ZMod 2) 2 (Polynomial.X + 1) (by compute_degree!) (by compute_degree!)
  have hq2_ndvd : ∀ p b : Polynomial (ZMod 2),
      b * p + (Polynomial.X ^ 3 + Polynomial.X ^ 2) * q₂ = 1 ∨
      b * p + Polynomial.X ^ 4 * q₂ = 1 → ¬ (q₂ ∣ p) := fun p b hbez hdvd => by
    have hq1 : q₂ ∣ 1 := by
      rcases hbez with h | h <;> rw [← h] <;>
        exact dvd_add (dvd_mul_of_dvd_right hdvd _) (dvd_mul_left _ _)
    have hle := Polynomial.natDegree_le_of_dvd hq1 one_ne_zero
    rw [hq2_deg, Polynomial.natDegree_one] at hle; omega
  have hirred_deg5 : ∀ p : Polynomial (ZMod 2), p.natDegree = 5 →
      (∀ x : ZMod 2, p.eval x ≠ 0) → ¬ (q₂ ∣ p) → Irreducible p := fun p hp_deg hp_nz hp_nq2 => by
    have hp_ne : p ≠ 0 := fun h0 => by simp [h0] at hp_deg
    refine ⟨fun hu => absurd (by rwa [Polynomial.isUnit_iff_degree_eq_zero,
      Polynomial.degree_eq_natDegree hp_ne, hp_deg] at hu) (by decide), fun u v hpuv => ?_⟩
    have hu_ne : u ≠ 0 := fun h0 => hp_ne (by simp [hpuv, h0])
    have hv_ne : v ≠ 0 := fun h0 => hp_ne (by simp [hpuv, h0])
    have hdeg_sum : u.natDegree + v.natDegree = 5 := by
      rw [← Polynomial.natDegree_mul hu_ne hv_ne, ← hpuv, hp_deg]
    by_cases hu0 : u.natDegree = 0
    · exact Or.inl (by
        rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hu_ne, hu0]; rfl)
    by_cases hv0 : v.natDegree = 0
    · exact Or.inr (by
        rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hv_ne, hv0]; rfl)
    exfalso
    obtain ⟨w, hw_dvd, hw_ne, hw_ge1, hw_le2⟩ :
        ∃ w : Polynomial (ZMod 2), w ∣ p ∧ w ≠ 0 ∧ 1 ≤ w.natDegree ∧ w.natDegree ≤ 2 :=
      if h : u.natDegree ≤ 2 then ⟨u, ⟨v, hpuv⟩, hu_ne, by omega, h⟩
      else ⟨v, ⟨u, by rw [mul_comm, hpuv]⟩, hv_ne, by omega, by omega⟩
    have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have hw_lc : w.leadingCoeff = 1 :=
      (hz2 w.leadingCoeff).resolve_left (Polynomial.leadingCoeff_ne_zero.mpr hw_ne)
    have hrt : ∀ x : ZMod 2, w.eval x ≠ 0 := fun x hx =>
      hp_nz x (by rcases hw_dvd with ⟨t, rfl⟩; simp [hx])
    have hc0 : w.coeff 0 = 1 := (hz2 (w.coeff 0)).resolve_left fun h0 =>
      hrt 0 (by rw [← Polynomial.coeff_zero_eq_eval_zero, h0])
    have hexp := Polynomial.as_sum_range_C_mul_X_pow w
    rcases (by omega : w.natDegree = 1 ∨ w.natDegree = 2) with hw1 | hw2
    · have hc1 : w.coeff 1 = 1 := by rw [← hw_lc, ← Polynomial.coeff_natDegree, hw1]
      rw [hw1] at hexp; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        pow_zero, mul_one, pow_one, hc0, hc1, map_one, one_mul] at hexp
      exact hrt 1 (by rw [hexp]; simp [show (1 : ZMod 2) + 1 = 0 from rfl])
    · have hc2 : w.coeff 2 = 1 := by rw [← hw_lc, ← Polynomial.coeff_natDegree, hw2]
      rw [hw2] at hexp; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        pow_zero, mul_one, pow_one, hc0, hc2, map_one, one_mul] at hexp
      rcases hz2 (w.coeff 1) with hc1 | hc1 <;> rw [hc1] at hexp
      · exact hrt 1 (by rw [hexp]; simp [show (1 : ZMod 2) + 1 = 0 from rfl])
      · exact hp_nq2 (by convert hw_dvd using 1; rw [hexp]; dsimp [q₂]; simp; ring)
  have ha1_irred : Irreducible a₁ := hirred_deg5 a₁ ha1_deg
    (fun x => by dsimp [a₁]; simp only [Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]; fin_cases x <;> decide)
    (hq2_ndvd a₁ 1 <| Or.inl <| by
      dsimp [a₁, q₂]
      linear_combination
        (Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2) * h2)
  have ha2_irred : Irreducible a₂ := hirred_deg5 a₂ ha2_deg
    (fun x => by dsimp [a₂]; simp only [Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]; fin_cases x <;> decide)
    (hq2_ndvd a₂ (Polynomial.X + 1) <| Or.inr <| by
      dsimp [a₂, q₂]
      linear_combination (Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 +
        Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X) * h2)
  let h₁ : Polynomial (ZMod 19) := Polynomial.X + 6
  let h₃ : Polynomial (ZMod 19) := Polynomial.X ^ 3 + (7 * Polynomial.X ^ 2 + 16)
  let h₆ : Polynomial (ZMod 19) := Polynomial.X ^ 6 + (6 * Polynomial.X ^ 5 +
    17 * Polynomial.X ^ 4 + 5 * Polynomial.X ^ 3 + 4 * Polynomial.X ^ 2 + 13 * Polynomial.X + 13)
  have hgs_mod19 : polyGs45 (ZMod 19) = h₁ * h₃ * h₆ := by
    simp only [polyGs45, h₁, h₃, h₆]
    linear_combination (-Polynomial.X ^ 9 - 8 * Polynomial.X ^ 8 - 26 * Polynomial.X ^ 7 -
      48 * Polynomial.X ^ 6 - 62 * Polynomial.X ^ 5 - 113 * Polynomial.X ^ 4 -
      61 * Polynomial.X ^ 3 - 58 * Polynomial.X ^ 2 - 79 * Polynomial.X - 67) * h19
  have hh1_eq : h₁ = Polynomial.X + Polynomial.C (6 : ZMod 19) := by dsimp [h₁]; rw [map_ofNat]
  have hm₁ : h₁.Monic := hh1_eq ▸ Polynomial.monic_X_add_C 6
  have hd₁ : h₁.natDegree = 1 := hh1_eq ▸ Polynomial.natDegree_X_add_C 6
  have ⟨hm₃, hd₃⟩ :=
    mon_deg (ZMod 19) 3 (7 * Polynomial.X ^ 2 + 16) (by compute_degree!) (by compute_degree!)
  have ⟨hm₆, hd₆⟩ := mon_deg (ZMod 19) 6 (6 * Polynomial.X ^ 5 + 17 * Polynomial.X ^ 4 +
    5 * Polynomial.X ^ 3 + 4 * Polynomial.X ^ 2 + 13 * Polynomial.X + 13)
    (by compute_degree!) (by compute_degree!)
  have irred23 (p : Polynomial (ZMod 19)) (hd : p.natDegree = 2 ∨ p.natDegree = 3)
      (hnz : ∀ x : ZMod 19, p.eval x ≠ 0) : Irreducible p :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot
      (by rcases hd with h | h <;> rw [h] <;> norm_num)
      fun x hx => hnz x (Polynomial.IsRoot.def.mp hx)
  have hi₁ : Irreducible h₁ := Polynomial.irreducible_of_degree_eq_one
    (by rw [Polynomial.degree_eq_natDegree hm₁.ne_zero, hd₁]; rfl)
  have hi₃ : Irreducible h₃ := irred23 h₃ (Or.inr hd₃) fun x => by
    dsimp [h₃]; simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X]; exact hz19_h3 x
  have hc₁₃ : IsCoprime h₁ h₃ := ⟨4 * Polynomial.X ^ 2 + 4 * Polynomial.X + 14, 15, by
    dsimp [h₁, h₃]; linear_combination
      (Polynomial.X ^ 3 + 7 * Polynomial.X ^ 2 + 2 * Polynomial.X + 17) * h19⟩
  have hc₁₆ : IsCoprime h₁ h₆ := ⟨10 * Polynomial.X ^ 5 + 18 * Polynomial.X ^ 3 +
    18 * Polynomial.X ^ 2 + 8 * Polynomial.X + 6, 9, by
    dsimp [h₁, h₆]; linear_combination (Polynomial.X ^ 6 + 6 * Polynomial.X ^ 5 +
      9 * Polynomial.X ^ 4 + 9 * Polynomial.X ^ 3 + 8 * Polynomial.X ^ 2 +
      9 * Polynomial.X + 8) * h19⟩
  have hc₃₆ : IsCoprime h₃ h₆ := ⟨8 * Polynomial.X ^ 5 + 5 * Polynomial.X ^ 4 +
    7 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + 5 * Polynomial.X + 4,
    11 * Polynomial.X ^ 2 + 6 * Polynomial.X + 1, by
    dsimp [h₃, h₆]; linear_combination (Polynomial.X ^ 8 + 7 * Polynomial.X ^ 7 +
      14 * Polynomial.X ^ 6 + 18 * Polynomial.X ^ 5 + 10 * Polynomial.X ^ 4 +
      17 * Polynomial.X ^ 3 + 15 * Polynomial.X ^ 2 + 9 * Polynomial.X + 4) * h19⟩
  let f₂ : Polynomial (ZMod 19) := Polynomial.X ^ 2 + (6 * Polynomial.X + 10)
  let f₃ : Polynomial (ZMod 19) :=
    Polynomial.X ^ 3 + (13 * Polynomial.X ^ 2 + 2 * Polynomial.X + 10)
  let P : Polynomial (ZMod 19) := 2 * Polynomial.X ^ 5 + 15 * Polynomial.X ^ 4 +
    7 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 + 18 * Polynomial.X + 5
  have ⟨hf2_monic, hf2_deg⟩ :=
    mon_deg (ZMod 19) 2 (6 * Polynomial.X + 10) (by compute_degree!) (by compute_degree!)
  have ⟨hf3_monic, hf3_deg⟩ := mon_deg (ZMod 19) 3
    (13 * Polynomial.X ^ 2 + 2 * Polynomial.X + 10) (by compute_degree!) (by compute_degree!)
  have hf2_irred : Irreducible f₂ := irred23 f₂ (Or.inl hf2_deg) fun x => by
    dsimp [f₂]; simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X]; exact hz19_f2 x
  have hf3_irred : Irreducible f₃ := irred23 f₃ (Or.inr hf3_deg) fun x => by
    dsimp [f₃]; simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X]; exact hz19_f3 x
  let K₂ := AdjoinRoot f₂; have : Fact (Irreducible f₂) := ⟨hf2_irred⟩
  let pb₂ := AdjoinRoot.powerBasis hf2_monic.ne_zero
  have hfinrank_K2 : Module.finrank (ZMod 19) K₂ = 2 := by
    rw [pb₂.finrank, AdjoinRoot.powerBasis_dim, hf2_deg]
  have : Module.Finite (ZMod 19) K₂ := pb₂.finite
  let f₃' : Polynomial K₂ := f₃.map (algebraMap (ZMod 19) K₂)
  have hf3'_irred : Irreducible f₃' := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [hf3_monic.natDegree_map, hf3_deg]; decide
    · intro x hx
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at hx
      have hx_int : IsIntegral (ZMod 19) x := ⟨f₃, hf3_monic, hx⟩
      have hm_eq : f₃ = minpoly (ZMod 19) x := Polynomial.eq_of_monic_of_associated hf3_monic
        (minpoly.monic hx_int) (((Irreducible.dvd_iff hf3_irred).mp
          (minpoly.dvd (ZMod 19) x hx)).resolve_left (minpoly.irreducible hx_int).not_isUnit)
      have hdim_x : Module.finrank (ZMod 19) (Algebra.adjoin (ZMod 19) ({x} : Set K₂)) = 3 := by
        rw [(Algebra.adjoin.powerBasis hx_int).finrank, Algebra.adjoin.powerBasis_dim hx_int,
          ← hm_eq, hf3_deg]
      have hle : Module.finrank (ZMod 19) (Algebra.adjoin (ZMod 19) ({x} : Set K₂)) ≤
          Module.finrank (ZMod 19) K₂ :=
        Submodule.finrank_le (Algebra.adjoin (ZMod 19) ({x} : Set K₂)).toSubmodule
      omega
  let K₆ := AdjoinRoot f₃'; have : Fact (Irreducible f₃') := ⟨hf3'_irred⟩
  let pb₆ := AdjoinRoot.powerBasis (hf3_monic.map (algebraMap (ZMod 19) K₂)).ne_zero
  have : Module.Finite K₂ K₆ := pb₆.finite
  have hfinrank_K6 : Module.finrank (ZMod 19) K₆ = 6 := by
    have hmul := Module.finrank_mul_finrank (ZMod 19) K₂ K₆
    rw [hfinrank_K2, pb₆.finrank, AdjoinRoot.powerBasis_dim, hf3_monic.natDegree_map, hf3_deg]
      at hmul; exact hmul.symm
  let ρ : K₆ := algebraMap K₂ K₆ (AdjoinRoot.root f₂); let σ : K₆ := AdjoinRoot.root f₃'
  let γ : K₆ := ρ + σ
  have h19_K6 : (19 : K₆) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 19) K₆) 19, show (19 : ZMod 19) = 0 from rfl, map_zero]
  have hρ : ρ ^ 2 - (13 * ρ + 9) = 0 := by
    have h0 := congrArg (algebraMap K₂ K₆) (AdjoinRoot.eval₂_root f₂)
    simp only [f₂, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_ofNat, map_add, map_mul, map_pow, map_ofNat,
      map_zero] at h0
    linear_combination h0 - (ρ + 1) * h19_K6
  have hσ : σ ^ 3 - (6 * σ ^ 2 + 17 * σ + 9) = 0 := by
    have h0 := AdjoinRoot.eval₂_root f₃'
    simp only [f₃', f₃, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_ofNat, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat] at h0
    linear_combination h0 - (σ ^ 2 + σ + 1) * h19_K6
  have hγ2 : γ ^ 2 = 2 * ρ * σ + 13 * ρ + σ ^ 2 + 9 := by dsimp [γ]; linear_combination hρ
  have hγ3 : γ ^ 3 = 3 * ρ * σ ^ 2 + ρ * σ + 7 * ρ + 6 * σ ^ 2 + 6 * σ + 12 := by
    rw [show γ ^ 3 = γ ^ 2 * (ρ + σ) by dsimp [γ]; ring, hγ2]
    linear_combination (2 * σ + 13) * hρ + hσ + (2 * ρ * σ + 9 * ρ + 2 * σ + 6) * h19_K6
  have hγ4 : γ ^ 4 = 7 * ρ * σ ^ 2 + ρ * σ + 16 * ρ + 12 * σ ^ 2 + 9 * σ + 3 := by
    rw [show γ ^ 4 = γ ^ 3 * (ρ + σ) by dsimp [γ]; ring, hγ3]
    linear_combination (3 * σ ^ 2 + σ + 7) * hρ + (3 * ρ + 6) * hσ +
      (3 * ρ * σ ^ 2 + 4 * ρ * σ + 6 * ρ + 3 * σ ^ 2 + 6 * σ + 6) * h19_K6
  have hγ5 : γ ^ 5 = 13 * ρ * σ ^ 2 + 5 * ρ * σ + 8 * ρ + 11 * σ ^ 2 + 7 * σ + 5 := by
    rw [show γ ^ 5 = γ ^ 4 * (ρ + σ) by dsimp [γ]; ring, hγ4]
    linear_combination (7 * σ ^ 2 + σ + 16) * hρ + (7 * ρ + 12) * hσ +
      (7 * ρ * σ ^ 2 + 8 * ρ * σ + 14 * ρ + 7 * σ ^ 2 + 11 * σ + 13) * h19_K6
  have hγ6 : γ ^ 6 = 16 * ρ * σ ^ 2 + 16 * ρ * σ + 17 * ρ + 9 * σ := by
    rw [show γ ^ 6 = γ ^ 5 * (ρ + σ) by dsimp [γ]; ring, hγ5]
    linear_combination (13 * σ ^ 2 + 5 * σ + 8) * hρ + (13 * ρ + 11) * hσ +
      (13 * ρ * σ ^ 2 + 15 * ρ * σ + 11 * ρ + 10 * σ ^ 2 + 12 * σ + 9) * h19_K6
  have hγ_root : Polynomial.aeval γ h₆ = 0 := by
    simp only [h₆, map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X, hγ6, hγ5, hγ4, hγ3,
      hγ2]
    dsimp [γ]; linear_combination
      (12 * ρ * σ ^ 2 + 4 * ρ * σ + 23 * ρ + 16 * σ ^ 2 + 13 * σ + 10) * h19_K6
  have hγ_rho : Polynomial.aeval γ P = ρ := by
    simp only [P, map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X, hγ5, hγ4, hγ3, hγ2]
    dsimp [γ]; linear_combination
      (8 * ρ * σ ^ 2 + 2 * ρ * σ + 19 * ρ + 13 * σ ^ 2 + 11 * σ + 9) * h19_K6
  let S : Subalgebra (ZMod 19) K₆ := Algebra.adjoin (ZMod 19) ({γ} : Set K₆)
  have hγ_mem : γ ∈ S := Algebra.subset_adjoin rfl
  have hρ_mem : ρ ∈ S := hγ_rho ▸ Polynomial.aeval_mem_adjoin_singleton (ZMod 19) γ
  have hσ_mem : σ ∈ S := by rw [show σ = γ - ρ by dsimp [γ]; ring]; exact sub_mem hγ_mem hρ_mem
  have hS_top : S.toSubmodule = ⊤ := Submodule.eq_top_iff'.mpr fun z => by
    change z ∈ S; refine AdjoinRoot.induction_on f₃' z fun q => ?_
    rw [← AdjoinRoot.aeval_eq q, Polynomial.aeval_def]
    refine Polynomial.induction_on' q (fun _ _ h1 h2 => by
      rw [Polynomial.eval₂_add]; exact add_mem h1 h2) fun n c => by
        rw [Polynomial.eval₂_monomial]; refine mul_mem ?_ (pow_mem hσ_mem n)
        refine AdjoinRoot.induction_on f₂ c fun p => ?_
        rw [← AdjoinRoot.aeval_eq p]; change (IsScalarTower.toAlgHom (ZMod 19) K₂ K₆)
          (Polynomial.aeval (AdjoinRoot.root f₂) p) ∈ S
        rw [← Polynomial.aeval_algHom_apply]
        exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hρ_mem)
          (Polynomial.aeval_mem_adjoin_singleton (ZMod 19) ρ)
  have : Module.Finite (ZMod 19) K₆ := Module.Finite.trans K₂ K₆
  have hi₆ : Irreducible h₆ := by
    have hγ_int : IsIntegral (ZMod 19) γ := ⟨h₆, hm₆, hγ_root⟩
    have hmg_deg : (minpoly (ZMod 19) γ).natDegree = 6 := by
      have h1 := (Algebra.adjoin.powerBasis hγ_int).finrank
      rw [Algebra.adjoin.powerBasis_dim hγ_int] at h1
      change Module.finrank (ZMod 19) S.toSubmodule = _ at h1
      rw [hS_top, finrank_top, hfinrank_K6] at h1; exact h1.symm
    have hmg_eq : h₆ = minpoly (ZMod 19) γ := by
      rcases minpoly.dvd (ZMod 19) γ hγ_root with ⟨r, hr⟩
      have hr0 : r.natDegree = 0 := by
        have := congrArg Polynomial.natDegree hr
        rw [hd₆, Polynomial.natDegree_mul (minpoly.monic hγ_int).ne_zero
          (fun h0 => hm₆.ne_zero (by change h₆ = 0; rw [hr, h0, mul_zero])), hmg_deg] at this
        omega
      have hrc := Polynomial.eq_C_of_natDegree_eq_zero hr0
      have hlc : r.coeff 0 = 1 := by
        have this := congrArg Polynomial.leadingCoeff hr
        rw [hrc, hm₆.leadingCoeff, Polynomial.leadingCoeff_mul,
          (minpoly.monic hγ_int).leadingCoeff, one_mul, Polynomial.leadingCoeff_C] at this
        exact this.symm
      rw [hr, hrc, hlc, map_one, mul_one]
    exact hmg_eq ▸ minpoly.irreducible hγ_int
  have dvd_irred_deg {k : Type} [Field k] {q D : Polynomial k} (hq : Irreducible q) (hD : D ∣ q) :
      D.natDegree = 0 ∨ D.natDegree = q.natDegree := by
    rcases (Irreducible.dvd_iff hq).mp hD with hu | ⟨u, hu⟩
    · rcases Polynomial.isUnit_iff.mp hu with ⟨_, _, rfl⟩; exact Or.inl (Polynomial.natDegree_C _)
    · rcases Polynomial.isUnit_iff.mp u.isUnit with ⟨_, _, hru⟩; exact Or.inr <| by
        rw [← hu, Polynomial.natDegree_mul hq.ne_zero u.ne_zero, ← hru, Polynomial.natDegree_C,
          add_zero]
  have dvd_mul_irred_deg {k : Type} [Field k] {q B D : Polynomial k}
      (hq : Irreducible q) (hB : B ≠ 0) (hD : D ∣ q * B) :
      (∃ R, R ∣ B ∧ D.natDegree = q.natDegree + R.natDegree) ∨ D ∣ B := by
    by_cases hqD : q ∣ D
    · rcases hqD with ⟨R, rfl⟩
      exact Or.inl ⟨R, (mul_dvd_mul_iff_left hq.ne_zero).mp hD, Polynomial.natDegree_mul hq.ne_zero
        fun h0 => mul_ne_zero hq.ne_zero hB <| by
          rcases hD with ⟨t, ht⟩; rwa [h0, mul_zero, zero_mul] at ht⟩
    · exact Or.inr ((hq.isRelPrime_iff_not_dvd.mpr hqD).symm.dvd_of_dvd_mul_left hD)
  have hmod2_degs (D : Polynomial (ZMod 2)) (hD : D ∣ polyGs45 (ZMod 2)) :
      D.natDegree = 0 ∨ D.natDegree = 5 ∨ D.natDegree = 10 := by
    rw [hgs_mod2] at hD
    rcases dvd_mul_irred_deg ha1_irred ha2_monic.ne_zero hD with ⟨R, hR, hDR⟩ | hDa2 <;>
      rcases dvd_irred_deg ha2_irred (by first | exact hR | exact hDa2) with h | h <;>
      rw [ha1_deg, ha2_deg] at * <;> omega
  have hmod19_ne5 (D : Polynomial (ZMod 19)) (hD : D ∣ polyGs45 (ZMod 19)) : D.natDegree ≠ 5 := by
    rw [hgs_mod19, mul_assoc] at hD; have h36 (E : Polynomial (ZMod 19)) (hE : E ∣ h₃ * h₆) :
        E.natDegree = 0 ∨ E.natDegree = 3 ∨ E.natDegree = 6 ∨ E.natDegree = 9 := by
      rcases dvd_mul_irred_deg hi₃ hm₆.ne_zero hE with ⟨R, hR, hER⟩ | hEh6 <;>
        rcases dvd_irred_deg hi₆ (by first | exact hR | exact hEh6) with h | h <;>
        (try rw [hd₃] at hER) <;> (try rw [hd₆] at h) <;> omega
    rcases dvd_mul_irred_deg hi₁ (mul_ne_zero hm₃.ne_zero hm₆.ne_zero) hD with ⟨R, hR, hDR⟩ | hD36
    · rw [hd₁] at hDR; rcases h36 R hR with h | h | h | h <;> omega
    · rcases h36 D hD36 with h | h | h | h <;> omega
  let gZ := polyGs45 ℤ; have hgZ_monic := polyGs45_monic ℤ; have hgZ_deg := polyGs45_natDegree ℤ
  have hgZ_irred : Irreducible gZ := by
    refine ⟨fun hu => by
      rcases Polynomial.isUnit_iff.mp hu with ⟨_, _, hr⟩
      have h0 := congrArg Polynomial.natDegree hr
      rw [Polynomial.natDegree_C] at h0; change 0 = (polyGs45 ℤ).natDegree at h0; omega,
      fun P Q hPQ => ?_⟩
    by_contra hnot; push Not at hnot; rcases hnot with ⟨hPn, hQn⟩
    have hlc : P.leadingCoeff * Q.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hPQ, hgZ_monic.leadingCoeff]
    have hPu := IsUnit.of_mul_eq_one _ hlc
    have hQu := IsUnit.of_mul_eq_one P.leadingCoeff (by rw [mul_comm]; exact hlc)
    have hdeg_pos (R : Polynomial ℤ) (hRn : ¬IsUnit R) (hRu : IsUnit R.leadingCoeff) :
        1 ≤ R.natDegree := by_contra fun hlt => hRn <| Polynomial.isUnit_iff.mpr ⟨R.leadingCoeff,
      hRu, by
        have h0 : R.natDegree = 0 := by omega
        rw [← Polynomial.coeff_natDegree, h0]
        exact (Polynomial.eq_C_of_natDegree_eq_zero h0).symm⟩
    have _ := hdeg_pos P hPn hPu; have _ := hdeg_pos Q hQn hQu
    have hsum : P.natDegree + Q.natDegree = 10 := by
      rw [← Polynomial.natDegree_mul
        (fun h0 => hgZ_monic.ne_zero (by rw [show polyGs45 ℤ = P * Q from hPQ, h0, zero_mul]))
        (fun h0 => hgZ_monic.ne_zero (by rw [show polyGs45 ℤ = P * Q from hPQ, h0, mul_zero])),
        ← hPQ, hgZ_deg]
    have _ := Polynomial.natDegree_map_of_leadingCoeff_ne_zero (Int.castRingHom (ZMod 2))
      (hPu.map (Int.castRingHom (ZMod 2))).ne_zero
    have _ := Polynomial.natDegree_map_of_leadingCoeff_ne_zero (Int.castRingHom (ZMod 19))
      (hPu.map (Int.castRingHom (ZMod 19))).ne_zero
    have _ := hmod2_degs _ ⟨Q.map (Int.castRingHom (ZMod 2)), by
      rw [← Polynomial.map_mul, ← hPQ, polyGs45_map]⟩
    have _ := hmod19_ne5 _ ⟨Q.map (Int.castRingHom (ZMod 19)), by
      rw [← Polynomial.map_mul, ← hPQ, polyGs45_map]⟩
    omega
  exact ⟨(polyGs45_map (Int.castRingHom ℚ)) ▸
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      hgZ_monic.isPrimitive).mp hgZ_irred,
    h₁, h₃, h₆, hm₁, hm₃, hm₆, hd₁, hd₃, hd₆, hi₁, hi₃, hi₆, hc₁₃, hc₁₆, hc₃₆, hgs_mod19⟩

end SingmastersConjecture
