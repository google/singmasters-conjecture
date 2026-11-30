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

public import SingmastersConjecture.Statements
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.Chebyshev

/-!
# Vaughan's Identity, Shorter-than-Dyadic Decomposition, and Summation by Parts

This module establishes:
1. Exact **Vaughan's identity** in `ArithmeticFunction ℝ` (Iwaniec–Kowalski Proposition 13.4),
   together with coefficient and support bounds for the Type I, Type I', and Type II pieces.
2. Exact divisor-sum rearrangement over integer intervals `Finset.Ioc ⌊α⌋₊ ⌊β⌋₊`.
3. A disjoint **shorter-than-dyadic** partition of `(y, B]` into intervals `(x_r, (1 + δ) x_r]`.
4. **Abel summation** (summation by parts) lemmas for removing `log k`, removing `1 / log t`,
   and applying `StrongPNT` to `∑ Λ(n) g(n) - ∫ g(t) dt`.
-/

@[expose] public section

open Real Finset ArithmeticFunction MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Chebyshev Interval

namespace SingmastersConjecture.Equidistribution

/-! ## Part 1: Exact Vaughan's Identity -/

/-- Möbius function truncated to `d ≤ y`. -/
def moebiusLe (y : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d ≤ y then (μ d : ℝ) else 0, by simp⟩

/-- Möbius function restricted to `d > y`. -/
def moebiusGt (y : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if y < d then (μ d : ℝ) else 0, by simp⟩

/-- von Mangoldt function truncated to `k ≤ z`. -/
noncomputable def vonMangoldtLe (z : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun k => if k ≤ z then Λ k else 0, by simp⟩

/-- von Mangoldt function restricted to `k > z`. -/
noncomputable def vonMangoldtGt (z : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun k => if z < k then Λ k else 0, by simp⟩

lemma moebiusLe_add_moebiusGt (y : ℕ) :
    moebiusLe y + moebiusGt y = (μ : ArithmeticFunction ℝ) := by
  ext n
  rw [ArithmeticFunction.add_apply]
  simp only [moebiusLe, moebiusGt, coe_mk, intCoe_apply]
  by_cases h : n ≤ y
  · rw [if_pos h, if_neg (by omega), add_zero]
  · rw [if_neg h, if_pos (by omega), zero_add]

lemma vonMangoldtLe_add_vonMangoldtGt (z : ℕ) :
    vonMangoldtLe z + vonMangoldtGt z = Λ := by
  ext n
  rw [ArithmeticFunction.add_apply]
  simp only [vonMangoldtLe, vonMangoldtGt, coe_mk]
  by_cases h : n ≤ z
  · rw [if_pos h, if_neg (by omega), add_zero]
  · rw [if_neg h, if_pos (by omega), zero_add]

/-- **Vaughan's identity** in `ArithmeticFunction ℝ`:
`Λ = Λ_{≤ z} + μ_{≤ y} * log - (μ_{≤ y} * Λ_{≤ z}) * ζ + μ_{> y} * (Λ_{> z} * ζ)`. -/
theorem vaughan_identity (y z : ℕ) :
    (Λ : ArithmeticFunction ℝ) =
      vonMangoldtLe z +
      moebiusLe y * ArithmeticFunction.log -
      (moebiusLe y * vonMangoldtLe z) * (ζ : ArithmeticFunction ℝ) +
      moebiusGt y * (vonMangoldtGt z * (ζ : ArithmeticFunction ℝ)) := by
  have hμ : moebiusGt y = (μ : ArithmeticFunction ℝ) - moebiusLe y :=
    eq_sub_of_add_eq' (moebiusLe_add_moebiusGt y)
  have hΛ : vonMangoldtGt z = Λ - vonMangoldtLe z :=
    eq_sub_of_add_eq' (vonMangoldtLe_add_vonMangoldtGt z)
  have hlog : (ArithmeticFunction.log : ArithmeticFunction ℝ) = Λ * (ζ : ArithmeticFunction ℝ) :=
    vonMangoldt_mul_zeta.symm
  have hinv : (μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ) = 1 :=
    coe_moebius_mul_coe_zeta
  rw [hμ, hΛ, hlog]
  calc (Λ : ArithmeticFunction ℝ)
      = vonMangoldtLe z + ((μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) * Λ -
          ((μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) * vonMangoldtLe z := by
        rw [hinv, one_mul, one_mul]; ring
    _ = vonMangoldtLe z + moebiusLe y * (Λ * (ζ : ArithmeticFunction ℝ)) -
          (moebiusLe y * vonMangoldtLe z) * (ζ : ArithmeticFunction ℝ) +
          ((μ : ArithmeticFunction ℝ) - moebiusLe y) *
            ((Λ - vonMangoldtLe z) * (ζ : ArithmeticFunction ℝ)) := by ring

/-- Pointwise Vaughan's identity for `z < n`. -/
theorem vaughan_identity_apply {y z n : ℕ} (hn : z < n) :
    Λ n = (moebiusLe y * ArithmeticFunction.log) n -
      ((moebiusLe y * vonMangoldtLe z) * (ζ : ArithmeticFunction ℝ)) n +
      (moebiusGt y * (vonMangoldtGt z * (ζ : ArithmeticFunction ℝ))) n := by
  have h := congr_arg (fun f : ArithmeticFunction ℝ => f n) (vaughan_identity y z)
  have hle : vonMangoldtLe z n = 0 := by
    simp only [vonMangoldtLe, coe_mk, if_neg (by omega : ¬n ≤ z)]
  rw [ArithmeticFunction.add_apply] at h
  have hsub : (vonMangoldtLe z + moebiusLe y * ArithmeticFunction.log -
      (moebiusLe y * vonMangoldtLe z) * (ζ : ArithmeticFunction ℝ)) n =
      vonMangoldtLe z n + (moebiusLe y * ArithmeticFunction.log) n -
        ((moebiusLe y * vonMangoldtLe z) * (ζ : ArithmeticFunction ℝ)) n := by
    rw [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.add_apply,
      ArithmeticFunction.neg_apply, ← sub_eq_add_neg]
  rw [hsub, hle, zero_add] at h
  exact h

/-! ## Coefficient and Support Bounds for Vaughan's Identity -/

lemma abs_moebiusLe_le_one (y d : ℕ) : |moebiusLe y d| ≤ 1 := by
  simp only [moebiusLe, coe_mk]
  split_ifs
  · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  · simp

lemma abs_moebiusGt_le_one (y d : ℕ) : |moebiusGt y d| ≤ 1 := by
  simp only [moebiusGt, coe_mk]
  split_ifs
  · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  · simp

lemma moebiusLe_eq_zero_of_gt {y d : ℕ} (hd : y < d) : moebiusLe y d = 0 := by
  simp only [moebiusLe, coe_mk, if_neg (by omega : ¬d ≤ y)]

lemma moebiusGt_eq_zero_of_le {y d : ℕ} (hd : d ≤ y) : moebiusGt y d = 0 := by
  simp only [moebiusGt, coe_mk, if_neg (by omega : ¬y < d)]

lemma moebiusLe_mul_vonMangoldtLe_eq_zero_of_gt {y z m : ℕ} (hm : y * z < m) :
    (moebiusLe y * vonMangoldtLe z) m = 0 := by
  rw [mul_apply]
  refine Finset.sum_eq_zero (fun p hp => ?_)
  rw [Nat.mem_divisorsAntidiagonal] at hp
  by_cases h1 : p.1 ≤ y
  · have h2 : ¬p.2 ≤ z := by
      intro hle
      have : p.1 * p.2 ≤ y * z := Nat.mul_le_mul h1 hle
      omega
    simp only [vonMangoldtLe, coe_mk, if_neg h2, mul_zero]
  · simp only [moebiusLe, coe_mk, if_neg h1, zero_mul]

lemma abs_moebiusLe_mul_vonMangoldtLe_le (y z m : ℕ) :
    |(moebiusLe y * vonMangoldtLe z) m| ≤ Real.log m := by
  rw [mul_apply]
  calc |∑ p ∈ m.divisorsAntidiagonal, moebiusLe y p.1 * vonMangoldtLe z p.2|
      ≤ ∑ p ∈ m.divisorsAntidiagonal, |moebiusLe y p.1 * vonMangoldtLe z p.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ m.divisorsAntidiagonal, Λ p.2 := by
        refine Finset.sum_le_sum (fun p _ => ?_)
        rw [abs_mul]
        have h1 : |moebiusLe y p.1| ≤ 1 := abs_moebiusLe_le_one y p.1
        have h2 : |vonMangoldtLe z p.2| ≤ Λ p.2 := by
          simp only [vonMangoldtLe, coe_mk]
          split_ifs
          · rw [abs_of_nonneg vonMangoldt_nonneg]
          · rw [abs_zero]; exact vonMangoldt_nonneg
        calc |moebiusLe y p.1| * |vonMangoldtLe z p.2| ≤ 1 * Λ p.2 :=
              mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = Λ p.2 := one_mul _
    _ = ∑ k ∈ m.divisors, Λ k := by
        rw [Nat.sum_divisorsAntidiagonal' (f := fun _ k => Λ k)]
    _ = Real.log m := vonMangoldt_sum

lemma vonMangoldtGt_mul_zeta_nonneg (z k : ℕ) :
    0 ≤ (vonMangoldtGt z * (ζ : ArithmeticFunction ℝ)) k := by
  rw [coe_mul_zeta_apply]
  refine Finset.sum_nonneg (fun d _ => ?_)
  simp only [vonMangoldtGt, coe_mk]
  split_ifs
  · exact vonMangoldt_nonneg
  · exact le_rfl

lemma vonMangoldtGt_mul_zeta_le_log (z k : ℕ) :
    (vonMangoldtGt z * (ζ : ArithmeticFunction ℝ)) k ≤ Real.log k := by
  rw [coe_mul_zeta_apply, ← vonMangoldt_sum]
  refine Finset.sum_le_sum (fun d _ => ?_)
  simp only [vonMangoldtGt, coe_mk]
  split_ifs
  · exact le_rfl
  · exact vonMangoldt_nonneg

lemma abs_vonMangoldtGt_mul_zeta_le_log (z k : ℕ) :
    |(vonMangoldtGt z * (ζ : ArithmeticFunction ℝ)) k| ≤ Real.log k := by
  rw [abs_of_nonneg (vonMangoldtGt_mul_zeta_nonneg z k)]
  exact vonMangoldtGt_mul_zeta_le_log z k

lemma vonMangoldtGt_mul_zeta_eq_zero_of_le {z k : ℕ} (hk : k ≤ z) :
    (vonMangoldtGt z * (ζ : ArithmeticFunction ℝ)) k = 0 := by
  rw [coe_mul_zeta_apply]
  refine Finset.sum_eq_zero (fun d hd => ?_)
  have hd_le : d ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
    (Nat.mem_divisors.mp hd).1
  simp only [vonMangoldtGt, coe_mk, if_neg (by omega : ¬z < d)]

/-! ## Part 2: Exact Divisor-Sum Rearrangement Over `Ioc ⌊α⌋₊ ⌊β⌋₊` -/

lemma mul_le_floor_iff_le_floor_div {x : ℝ} (hx : 0 ≤ x) {m k : ℕ} (hm : 0 < m) :
    m * k ≤ ⌊x⌋₊ ↔ k ≤ ⌊x / (m : ℝ)⌋₊ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [Nat.le_floor_iff hx, Nat.le_floor_iff (div_nonneg hx hm_pos.le),
    Nat.cast_mul, le_div_iff₀ hm_pos, mul_comm]

lemma floor_lt_mul_iff_floor_div_lt {x : ℝ} (hx : 0 ≤ x) {m k : ℕ} (hm : 0 < m) :
    ⌊x⌋₊ < m * k ↔ ⌊x / (m : ℝ)⌋₊ < k := by
  rw [← not_le, ← not_le, mul_le_floor_iff_le_floor_div hx hm]

/-- Exact rearrangement of a Dirichlet convolution sum over `n ∈ Ioc ⌊α⌋₊ ⌊β⌋₊`. -/
theorem sum_Ioc_dirichlet_mul {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β)
    (a b : ArithmeticFunction ℝ) (f : ℕ → ℂ) {M_max : ℕ}
    (ha_supp : ∀ m : ℕ, M_max < m → a m = 0) :
    ∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, (((a * b) n : ℝ) : ℂ) * f n =
      ∑ m ∈ Finset.Icc 1 M_max, (a m : ℂ) *
        ∑ k ∈ Finset.Ioc ⌊α / (m : ℝ)⌋₊ ⌊β / (m : ℝ)⌋₊, (b k : ℂ) * f (m * k) := by
  have hβ : 0 ≤ β := hα.trans hαβ
  -- Expand LHS into a sum over pairs `(m, k)` with `m ∈ Icc 1 M_max`, `k ∈ Ioc ⌊α/m⌋₊ ⌊β/m⌋₊`.
  have hLHS : ∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, (((a * b) n : ℝ) : ℂ) * f n =
      ∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊,
        ∑ p ∈ n.divisorsAntidiagonal, (a p.1 : ℂ) * (b p.2 : ℂ) * f (p.1 * p.2) := by
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [Complex.ofReal_mul, (Nat.mem_divisorsAntidiagonal.mp hp).1]
  rw [hLHS]
  -- Rewrite RHS as a single sigma sum over `(m, k)`.
  have hRHS : ∑ m ∈ Finset.Icc 1 M_max, (a m : ℂ) *
        ∑ k ∈ Finset.Ioc ⌊α / (m : ℝ)⌋₊ ⌊β / (m : ℝ)⌋₊, (b k : ℂ) * f (m * k) =
      ∑ m ∈ Finset.Icc 1 M_max,
        ∑ k ∈ Finset.Ioc ⌊α / (m : ℝ)⌋₊ ⌊β / (m : ℝ)⌋₊, (a m : ℂ) * (b k : ℂ) * f (m * k) := by
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  rw [hRHS]
  -- Drop `p.1 > M_max` terms from LHS, then biject sigma sets via `(n, (m, k)) ↔ (m, k)`.
  have hLHS_filter : ∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊,
        ∑ p ∈ n.divisorsAntidiagonal, (a p.1 : ℂ) * (b p.2 : ℂ) * f (p.1 * p.2) =
      ∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊,
        ∑ p ∈ n.divisorsAntidiagonal.filter (fun p => p.1 ≤ M_max),
          (a p.1 : ℂ) * (b p.2 : ℂ) * f (p.1 * p.2) := by
    refine Finset.sum_congr rfl (fun n _ => ?_)
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun p hp hp_not => ?_)
    rw [Finset.mem_filter] at hp_not
    have hgt : M_max < p.1 := by
      have : ¬p.1 ≤ M_max := fun hle => hp_not ⟨hp, hle⟩
      omega
    rw [ha_supp p.1 hgt]; simp
  rw [hLHS_filter]
  have hsigL : ∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊,
        ∑ p ∈ n.divisorsAntidiagonal.filter (fun p => p.1 ≤ M_max),
          (a p.1 : ℂ) * (b p.2 : ℂ) * f (p.1 * p.2) =
      ∑ x ∈ (Finset.Ioc ⌊α⌋₊ ⌊β⌋₊).sigma
          (fun n => n.divisorsAntidiagonal.filter (fun p => p.1 ≤ M_max)),
        (a x.2.1 : ℂ) * (b x.2.2 : ℂ) * f (x.2.1 * x.2.2) :=
    Finset.sum_sigma' _ _ _
  have hsigR : ∑ m ∈ Finset.Icc 1 M_max,
        ∑ k ∈ Finset.Ioc ⌊α / (m : ℝ)⌋₊ ⌊β / (m : ℝ)⌋₊, (a m : ℂ) * (b k : ℂ) * f (m * k) =
      ∑ y ∈ (Finset.Icc 1 M_max).sigma (fun m => Finset.Ioc ⌊α / (m : ℝ)⌋₊ ⌊β / (m : ℝ)⌋₊),
        (a y.1 : ℂ) * (b y.2 : ℂ) * f (y.1 * y.2) :=
    Finset.sum_sigma' _ _ _
  rw [hsigL, hsigR]
  refine Finset.sum_nbij (fun x => ⟨x.2.1, x.2.2⟩) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_sigma] at hx ⊢
    have hn := Finset.mem_Ioc.mp hx.1
    have hp := Finset.mem_filter.mp hx.2
    have hdiv := Nat.mem_divisorsAntidiagonal.mp hp.1
    have hm_pos : 0 < x.2.1 := Nat.pos_of_ne_zero (fun h0 => by
      rw [h0, zero_mul] at hdiv; exact hdiv.2 hdiv.1.symm)
    refine ⟨Finset.mem_Icc.mpr ⟨hm_pos, hp.2⟩, Finset.mem_Ioc.mpr ?_⟩
    rw [← hdiv.1] at hn
    exact ⟨(floor_lt_mul_iff_floor_div_lt hα hm_pos).mp hn.1,
      (mul_le_floor_iff_le_floor_div hβ hm_pos).mp hn.2⟩
  · intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_sigma] at hx hy
    have hdivx := Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hx.2).1
    have hdivy := Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hy.2).1
    have h1 : x.2.1 = y.2.1 := congr_arg Sigma.fst hxy
    have h2 : x.2.2 = y.2.2 := by
      have := congr_arg Sigma.snd hxy
      simpa using this
    have hfst : x.1 = y.1 := by rw [← hdivx.1, ← hdivy.1, h1, h2]
    cases x with | mk x1 x2 =>
    cases y with | mk y1 y2 =>
    cases x2 with | mk x21 x22 =>
    cases y2 with | mk y21 y22 =>
    simp only at h1 h2 hfst
    subst hfst h1 h2; rfl
  · intro y hy
    rw [Finset.mem_coe, Finset.mem_sigma] at hy
    have hm := Finset.mem_Icc.mp hy.1
    have hk := Finset.mem_Ioc.mp hy.2
    have hm_pos : 0 < y.1 := hm.1
    have hmk_lo : ⌊α⌋₊ < y.1 * y.2 := (floor_lt_mul_iff_floor_div_lt hα hm_pos).mpr hk.1
    have hmk_hi : y.1 * y.2 ≤ ⌊β⌋₊ := (mul_le_floor_iff_le_floor_div hβ hm_pos).mpr hk.2
    refine ⟨⟨y.1 * y.2, (y.1, y.2)⟩, Finset.mem_coe.mpr ?_, rfl⟩
    rw [Finset.mem_sigma]
    refine ⟨Finset.mem_Ioc.mpr ⟨hmk_lo, hmk_hi⟩, Finset.mem_filter.mpr ?_⟩
    exact ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, mul_ne_zero (by omega) (by omega)⟩, hm.2⟩
  · intro x _
    rfl

/-- Type I' rearrangement: `∑_{n ∈ Ioc ⌊α⌋₊ ⌊β⌋₊} (a * log)(n) * f(n)`. -/
lemma sum_Ioc_dirichlet_mul_log {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β)
    (a : ArithmeticFunction ℝ) (f : ℕ → ℂ) {M_max : ℕ}
    (ha_supp : ∀ m : ℕ, M_max < m → a m = 0) :
    ∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, (((a * ArithmeticFunction.log) n : ℝ) : ℂ) * f n =
      ∑ m ∈ Finset.Icc 1 M_max, (a m : ℂ) *
        ∑ k ∈ Finset.Ioc ⌊α / (m : ℝ)⌋₊ ⌊β / (m : ℝ)⌋₊, (Real.log k : ℂ) * f (m * k) :=
  sum_Ioc_dirichlet_mul hα hαβ a ArithmeticFunction.log f ha_supp

/-- Type I rearrangement: `∑_{n ∈ Ioc ⌊α⌋₊ ⌊β⌋₊} (a * ζ)(n) * f(n)`. -/
lemma sum_Ioc_dirichlet_mul_zeta {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β)
    (a : ArithmeticFunction ℝ) (f : ℕ → ℂ) {M_max : ℕ}
    (ha_supp : ∀ m : ℕ, M_max < m → a m = 0) :
    ∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, (((a * (ζ : ArithmeticFunction ℝ)) n : ℝ) : ℂ) * f n =
      ∑ m ∈ Finset.Icc 1 M_max, (a m : ℂ) *
        ∑ k ∈ Finset.Ioc ⌊α / (m : ℝ)⌋₊ ⌊β / (m : ℝ)⌋₊, f (m * k) := by
  rw [sum_Ioc_dirichlet_mul hα hαβ a (ζ : ArithmeticFunction ℝ) f ha_supp]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  congr 1
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk_ne : k ≠ 0 := by have := (Finset.mem_Ioc.mp hk).1; omega
  simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hk_ne]

/-- Type II rearrangement: restricts `m` to `Ioc y ⌊β⌋₊` and `k` to `Ioc z ⌊β⌋₊`. -/
lemma sum_Ioc_type_ii {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β)
    {y z : ℕ} (a b : ArithmeticFunction ℝ) (f : ℕ → ℂ)
    (ha_lo : ∀ m ≤ y, a m = 0) (hb_lo : ∀ k ≤ z, b k = 0) :
    ∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, (((a * b) n : ℝ) : ℂ) * f n =
      ∑ m ∈ Finset.Ioc y ⌊β⌋₊, (a m : ℂ) *
        ∑ k ∈ (Finset.Ioc z ⌊β⌋₊).filter (fun k => k ∈ Finset.Ioc ⌊α / (m : ℝ)⌋₊ ⌊β / (m : ℝ)⌋₊),
          (b k : ℂ) * f (m * k) := by
  have hβ : 0 ≤ β := hα.trans hαβ
  -- Use `M_max = ⌊β⌋₊` since any divisor `m` of `n ≤ ⌊β⌋₊` has `m ≤ ⌊β⌋₊`.
  let a' : ArithmeticFunction ℝ := ⟨fun m => if m ≤ ⌊β⌋₊ then a m else 0, by simp⟩
  have hconv : ∀ n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, (a * b) n = (a' * b) n := by
    intro n hn
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hdiv := Nat.mem_divisorsAntidiagonal.mp hp
    have hp1 : p.1 ≤ ⌊β⌋₊ := by
      have hn_le := (Finset.mem_Ioc.mp hn).2
      have hp2_pos : 0 < p.2 := Nat.pos_of_ne_zero (fun h0 => by
        rw [h0, mul_zero] at hdiv; exact hdiv.2 hdiv.1.symm)
      calc p.1 ≤ p.1 * p.2 := Nat.le_mul_of_pos_right p.1 hp2_pos
        _ = n := hdiv.1
        _ ≤ ⌊β⌋₊ := hn_le
    simp only [a', coe_mk, if_pos hp1]
  rw [Finset.sum_congr rfl (fun n hn => by rw [hconv n hn])]
  rw [sum_Ioc_dirichlet_mul hα hαβ a' b f (M_max := ⌊β⌋₊) (fun m hm => by
    simp only [a', coe_mk, if_neg (by omega : ¬m ≤ ⌊β⌋₊)])]
  -- Drop `m ≤ y` from `Icc 1 ⌊β⌋₊` to get `Ioc y ⌊β⌋₊`.
  have hdrop_m : ∑ m ∈ Finset.Icc 1 ⌊β⌋₊, (a' m : ℂ) *
        ∑ k ∈ Finset.Ioc ⌊α / (m : ℝ)⌋₊ ⌊β / (m : ℝ)⌋₊, (b k : ℂ) * f (m * k) =
      ∑ m ∈ Finset.Ioc y ⌊β⌋₊, (a m : ℂ) *
        ∑ k ∈ Finset.Ioc ⌊α / (m : ℝ)⌋₊ ⌊β / (m : ℝ)⌋₊, (b k : ℂ) * f (m * k) := by
    have hsub : Finset.Ioc y ⌊β⌋₊ ⊆ Finset.Icc 1 ⌊β⌋₊ := by
      intro m hm; rw [Finset.mem_Ioc] at hm; exact Finset.mem_Icc.mpr ⟨by omega, hm.2⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl (fun m hm => ?_)
      simp only [a', coe_mk, if_pos (Finset.mem_Ioc.mp hm).2]
    · intro m hm hm_not
      rw [Finset.mem_Icc] at hm; rw [Finset.mem_Ioc] at hm_not
      have hmy : m ≤ y := by omega
      simp only [a', coe_mk, if_pos hm.2, ha_lo m hmy, Complex.ofReal_zero, zero_mul]
  rw [hdrop_m]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  congr 1
  have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
  have hsub_k : (Finset.Ioc z ⌊β⌋₊).filter (fun k => k ∈ Finset.Ioc ⌊α / (m : ℝ)⌋₊ ⌊β / (m : ℝ)⌋₊) ⊆
      Finset.Ioc ⌊α / (m : ℝ)⌋₊ ⌊β / (m : ℝ)⌋₊ :=
    fun k hk => (Finset.mem_filter.mp hk).2
  symm
  refine Finset.sum_subset hsub_k (fun k hk hk_not => ?_)
  rw [Finset.mem_Ioc] at hk
  rw [Finset.mem_filter, Finset.mem_Ioc] at hk_not
  have hk_le_β : k ≤ ⌊β⌋₊ := by
    have h1 : m * k ≤ ⌊β⌋₊ := (mul_le_floor_iff_le_floor_div hβ hm_pos).mpr hk.2
    exact le_trans (Nat.le_mul_of_pos_left k hm_pos) h1
  have hkz : k ≤ z := by
    by_contra hgt
    exact hk_not ⟨⟨by omega, hk_le_β⟩, Finset.mem_Ioc.mpr hk⟩
  rw [hb_lo k hkz]; simp

/-! ## Part 3: Shorter-than-Dyadic Partition -/

lemma half_mul_le_log_one_add {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    δ / 2 ≤ Real.log (1 + δ) := by
  have hpos : 0 < 1 + δ := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h
  have hfrac : δ / 2 ≤ 1 - (1 + δ)⁻¹ := by
    have h1 : 1 - (1 + δ)⁻¹ = δ / (1 + δ) := by field_simp [hpos.ne']; ring
    rw [h1, div_le_div_iff₀ two_pos hpos]
    nlinarith
  linarith

/-- Disjoint partition of `Ioc ⌊x 0⌋₊ ⌊x R⌋₊` along any monotone sequence `x : ℕ → ℝ`. -/
lemma sum_Ioc_partition_mono {E : Type*} [AddCommMonoid E] (x : ℕ → ℝ) (R : ℕ)
    (hx : ∀ r < R, 0 ≤ x r ∧ x r ≤ x (r + 1)) (g : ℕ → E) :
    ∑ n ∈ Finset.Ioc ⌊x 0⌋₊ ⌊x R⌋₊, g n =
      ∑ r ∈ Finset.range R, ∑ n ∈ Finset.Ioc ⌊x r⌋₊ ⌊x (r + 1)⌋₊, g n := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ, ← ih (fun r hr => hx r (by omega))]
    have h0R : ⌊x 0⌋₊ ≤ ⌊x R⌋₊ := by
      have hmono : x 0 ≤ x R := by
        clear ih
        induction R with
        | zero => exact le_rfl
        | succ m ihm =>
          exact (ihm (fun r hr => hx r (by omega))).trans (hx m (by omega)).2
      exact Nat.floor_mono hmono
    have hRR1 : ⌊x R⌋₊ ≤ ⌊x (R + 1)⌋₊ := Nat.floor_mono (hx R (by omega)).2
    have hdisj : Disjoint (Finset.Ioc ⌊x 0⌋₊ ⌊x R⌋₊) (Finset.Ioc ⌊x R⌋₊ ⌊x (R + 1)⌋₊) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      rw [Finset.mem_Ioc] at h1 h2; omega
    have hunion : Finset.Ioc ⌊x 0⌋₊ ⌊x (R + 1)⌋₊ =
        Finset.Ioc ⌊x 0⌋₊ ⌊x R⌋₊ ∪ Finset.Ioc ⌊x R⌋₊ ⌊x (R + 1)⌋₊ := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union hdisj]

/-- Shorter-than-dyadic covering parameter: for `1 ≤ y`, `0 < B`, `0 < δ ≤ 1`, setting
`x r = y * (1 + δ) ^ r` and `R = ⌈2 * log (B + 1) / δ⌉₊ + 1` ensures `B ≤ x R`. -/
lemma shorter_than_dyadic_cover {y : ℕ} {B δ : ℝ} (hy : 1 ≤ y) (hB : 0 ≤ B)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let R := ⌈2 * Real.log (B + 1) / δ⌉₊ + 1
    B ≤ (y : ℝ) * (1 + δ) ^ R := by
  intro R
  have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hlog_ge : δ / 2 ≤ Real.log (1 + δ) := half_mul_le_log_one_add hδ0.le hδ1
  have hR_ge : 2 * Real.log (B + 1) / δ ≤ (R : ℝ) := by
    have h1 : 2 * Real.log (B + 1) / δ ≤ (⌈2 * Real.log (B + 1) / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈2 * Real.log (B + 1) / δ⌉₊ : ℝ) ≤ (R : ℝ) := by exact_mod_cast Nat.le_succ _
    linarith
  have hexp_ge : Real.log (B + 1) ≤ (R : ℝ) * Real.log (1 + δ) := by
    calc Real.log (B + 1) = (2 * Real.log (B + 1) / δ) * (δ / 2) := by field_simp [hδ0.ne']
      _ ≤ (R : ℝ) * Real.log (1 + δ) := by
          have hnn : 0 ≤ 2 * Real.log (B + 1) / δ := by
            have : 0 ≤ Real.log (B + 1) := Real.log_nonneg (by linarith)
            positivity
          exact mul_le_mul hR_ge hlog_ge (by positivity) (Nat.cast_nonneg _)
  have hpow : B + 1 ≤ (1 + δ) ^ R := by
    have hpow_exp : (1 + δ) ^ R = Real.exp ((R : ℝ) * Real.log (1 + δ)) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos h1δ_pos R)]
    rw [← Real.exp_log (by linarith : 0 < B + 1), hpow_exp]
    exact Real.exp_le_exp.mpr hexp_ge
  nlinarith

/-! ## Part 4: Summation by Parts & Elementary Harmonic / Power Sums -/

/-- Summation by parts bound: if `‖∑_{n ∈ Ioc ⌊α⌋₊ ⌊t⌋₊} c n‖ ≤ M` for all `t ∈ [α, β]`
and `g` is `C¹` on `[α, β]`, then
`‖∑_{n ∈ Ioc ⌊α⌋₊ ⌊β⌋₊} (g n : ℂ) * c n‖ ≤ (|g β| + ∫ t in α..β, |g' t|) * M`. -/
theorem norm_sum_Ioc_mul_smooth_le {α β M : ℝ} {g g' : ℝ → ℝ} {c : ℕ → ℂ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (_hM : 0 ≤ M)
    (hg : ∀ t ∈ Set.Icc α β, HasDerivAt g (g' t) t)
    (hg'_cont : ContinuousOn g' (Set.Icc α β))
    (hc_bound : ∀ t ∈ Set.Icc α β, ‖∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊t⌋₊, c n‖ ≤ M) :
    ‖∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, (g n : ℂ) * c n‖ ≤
      (|g β| + ∫ t in α..β, |g' t|) * M := by
  let c' : ℕ → ℂ := fun n => if ⌊α⌋₊ < n then c n else 0
  have hsum_c' : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c' k = ∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊t⌋₊, c k := by
    intro t
    simp only [c', ← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, zero_le, true_and, and_comm]
  have hLHS : ∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, (g n : ℂ) * c n =
      ∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, (g n : ℂ) * c' n := by
    refine Finset.sum_congr rfl (fun n hn => ?_)
    simp only [c', if_pos (Finset.mem_Ioc.mp hn).1]
  have hf_diff : ∀ t ∈ Set.Icc α β, DifferentiableAt ℝ (fun x => (g x : ℂ)) t :=
    fun t ht => (hg t ht).ofReal_comp.differentiableAt
  have hf_deriv : ∀ t ∈ Set.Icc α β, deriv (fun x => (g x : ℂ)) t = (g' t : ℂ) :=
    fun t ht => (hg t ht).ofReal_comp.deriv
  have hf_int : IntegrableOn (deriv (fun x => (g x : ℂ))) (Set.Icc α β) := by
    refine (Complex.continuous_ofReal.comp_continuousOn hg'_cont).integrableOn_Icc.congr_fun ?_
      measurableSet_Icc
    intro t ht; exact (hf_deriv t ht).symm
  have habel := sum_mul_eq_sub_sub_integral_mul c' (f := fun x => (g x : ℂ)) hα hαβ hf_diff hf_int
  rw [hLHS, habel]
  have hα_zero : ∑ k ∈ Finset.Icc 0 ⌊α⌋₊, c' k = 0 := by
    rw [hsum_c', Finset.Ioc_eq_empty_of_le le_rfl, Finset.sum_empty]
  rw [hα_zero, mul_zero, sub_zero, hsum_c' β, ← intervalIntegral.integral_of_le hαβ]
  have hint_bound :
      ‖∫ t in α..β, deriv (fun x => (g x : ℂ)) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c' k‖ ≤
        (∫ t in α..β, |g' t|) * M := by
    calc ‖∫ t in α..β, deriv (fun x => (g x : ℂ)) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c' k‖
        ≤ ∫ t in α..β, ‖deriv (fun x => (g x : ℂ)) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c' k‖ :=
          norm_integral_le_integral_norm hαβ
      _ ≤ ∫ t in α..β, |g' t| * M := by
          refine intervalIntegral.integral_mono_on hαβ ?_ ?_ (fun t ht => ?_)
          · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hαβ]
            exact (integrableOn_mul_sum_Icc (m := 0) c' hα hf_int).norm
          · exact (hg'_cont.abs.mul continuousOn_const).intervalIntegrable_of_Icc hαβ
          · rw [hf_deriv t ht, norm_mul, Complex.norm_real, Real.norm_eq_abs, hsum_c' t]
            exact mul_le_mul_of_nonneg_left (hc_bound t ht) (abs_nonneg _)
      _ = (∫ t in α..β, |g' t|) * M := intervalIntegral.integral_mul_const M _
  calc ‖(g β : ℂ) * ∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, c k -
          ∫ t in α..β, deriv (fun x => (g x : ℂ)) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c' k‖
      ≤ ‖(g β : ℂ) * ∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, c k‖ +
          ‖∫ t in α..β, deriv (fun x => (g x : ℂ)) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c' k‖ :=
        norm_sub_le _ _
    _ ≤ |g β| * M + (∫ t in α..β, |g' t|) * M := by
        gcongr
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hc_bound β ⟨hαβ, le_rfl⟩) (abs_nonneg _)
    _ = (|g β| + ∫ t in α..β, |g' t|) * M := by ring

/-- Special case of summation by parts for multiplying by `log n`:
for `1 ≤ α ≤ β`, `‖∑_{n ∈ Ioc ⌊α⌋₊ ⌊β⌋₊} (log n : ℂ) * c n‖ ≤ 2 * log β * M`. -/
theorem norm_sum_Ioc_mul_log_le {α β M : ℝ} {c : ℕ → ℂ}
    (hα : 1 ≤ α) (hαβ : α ≤ β) (hM : 0 ≤ M)
    (hc_bound : ∀ t ∈ Set.Icc α β, ‖∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊t⌋₊, c n‖ ≤ M) :
    ‖∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, (Real.log n : ℂ) * c n‖ ≤ 2 * Real.log β * M := by
  have h1 := norm_sum_Ioc_mul_smooth_le (g := Real.log) (g' := fun t => t⁻¹)
    (by linarith) hαβ hM
    (fun t ht => Real.hasDerivAt_log (by linarith [ht.1]))
    (continuousOn_id.inv₀ (fun t ht => by simp only [id_eq]; linarith [ht.1]))
    hc_bound
  have hint : ∫ t in α..β, |t⁻¹| = Real.log β - Real.log α := by
    have hcongr : ∫ t in α..β, |t⁻¹| = ∫ t in α..β, t⁻¹ := by
      refine intervalIntegral.integral_congr (fun t ht => ?_)
      rw [Set.uIcc_of_le hαβ] at ht
      exact abs_of_pos (inv_pos.mpr (by linarith [ht.1]))
    rw [hcongr]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => Real.hasDerivAt_log (by rw [Set.uIcc_of_le hαβ] at ht; linarith [ht.1]))
      ((continuousOn_id.inv₀ (fun t ht => by
        simp only [id_eq]; linarith [ht.1])).intervalIntegrable_of_Icc hαβ)
  have hlogα : 0 ≤ Real.log α := Real.log_nonneg hα
  have hlogβ : 0 ≤ Real.log β := Real.log_nonneg (hα.trans hαβ)
  rw [hint, abs_of_nonneg hlogβ] at h1
  calc ‖∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, (Real.log n : ℂ) * c n‖
      ≤ (Real.log β + (Real.log β - Real.log α)) * M := h1
    _ ≤ (2 * Real.log β) * M := by gcongr; linarith
    _ = 2 * Real.log β * M := by ring

/-- Passing from `∑ c(n) - ∫ φ(t) dt` to `∑ c(n) / log n - ∫ φ(t) / log t dt`
via Abel summation and integration by parts. -/
theorem norm_sum_Ioc_sub_integral_div_log_le {α β E : ℝ} {c : ℕ → ℂ} {φ : ℝ → ℂ}
    (hα : 2 ≤ α) (hαβ : α ≤ β) (_hE : 0 ≤ E)
    (hφ : ContinuousOn φ (Set.Icc α β))
    (hbound : ∀ x ∈ Set.Icc α β,
      ‖(∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊x⌋₊, c n) - ∫ t in α..x, φ t‖ ≤ E) :
    ‖(∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, c n / (Real.log n : ℂ)) -
        ∫ t in α..β, φ t / (Real.log t : ℂ)‖ ≤
      E * (1 / Real.log β + (β - α) / (α * Real.log α ^ 2)) := by
  have hlog_pos : ∀ t ∈ Set.Icc α β, 0 < Real.log t :=
    fun t ht => Real.log_pos (by linarith [ht.1])
  let u : ℝ → ℂ := fun t => ((Real.log t)⁻¹ : ℝ)
  let u' : ℝ → ℂ := fun t => (-(t * Real.log t ^ 2)⁻¹ : ℝ)
  have hu_deriv : ∀ t ∈ Set.Icc α β, HasDerivAt u (u' t) t := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlt := hlog_pos t ht
    have hr : HasDerivAt (fun s => (Real.log s)⁻¹) (-(t * Real.log t ^ 2)⁻¹) t := by
      refine ((Real.hasDerivAt_log ht_pos.ne').inv hlt.ne').congr_deriv ?_
      field_simp [ht_pos.ne', hlt.ne']
    exact hr.ofReal_comp
  have hu'_cont : ContinuousOn u' (Set.Icc α β) := by
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    refine ContinuousOn.neg ?_
    refine (continuousOn_id.mul ((Real.continuousOn_log.mono
      (fun t ht => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith [ht.1])).pow 2)).inv₀ (fun t ht => ?_)
    exact mul_ne_zero (by simp only [id_eq]; linarith [ht.1])
      (pow_ne_zero 2 (hlog_pos t ht).ne')
  -- 1. Abel summation for the discrete sum.
  let c' : ℕ → ℂ := fun n => if ⌊α⌋₊ < n then c n else 0
  have hsum_c' : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c' k = ∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊t⌋₊, c k := by
    intro t
    simp only [c', ← Finset.sum_filter]
    congr 1; ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, zero_le, true_and, and_comm]
  have hsum_eq : ∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, c n / (Real.log n : ℂ) =
      u β * (∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, c k) -
        ∫ t in α..β, u' t * (∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊t⌋₊, c k) := by
    have hrew : ∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, c n / (Real.log n : ℂ) =
        ∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, u n * c' n := by
      refine Finset.sum_congr rfl (fun n hn => ?_)
      simp only [u, c', if_pos (Finset.mem_Ioc.mp hn).1, div_eq_mul_inv, Complex.ofReal_inv]
      ring
    have hu_int : IntegrableOn (deriv u) (Set.Icc α β) := by
      refine hu'_cont.integrableOn_Icc.congr_fun ?_ measurableSet_Icc
      intro t ht; exact (hu_deriv t ht).deriv.symm
    have habel := sum_mul_eq_sub_sub_integral_mul c' (f := u) (by linarith) hαβ
      (fun t ht => (hu_deriv t ht).differentiableAt) hu_int
    rw [hrew, habel]
    have hα0 : ∑ k ∈ Finset.Icc 0 ⌊α⌋₊, c' k = 0 := by
      rw [hsum_c', Finset.Ioc_eq_empty_of_le le_rfl, Finset.sum_empty]
    rw [hα0, mul_zero, sub_zero, hsum_c' β, ← intervalIntegral.integral_of_le hαβ]
    congr 1
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le hαβ] at ht
    rw [(hu_deriv t ht).deriv, hsum_c' t]
  -- 2. Integration by parts for the integral.
  let v : ℝ → ℂ := fun x => ∫ t in α..x, φ t
  have hφ_int : IntervalIntegrable φ volume α β := hφ.intervalIntegrable_of_Icc hαβ
  have hv_cont : ContinuousOn v (Set.uIcc α β) :=
    intervalIntegral.continuousOn_primitive_interval' hφ_int Set.left_mem_uIcc
  have hu_cont : ContinuousOn u (Set.uIcc α β) := by
    rw [Set.uIcc_of_le hαβ]
    exact fun t ht => (hu_deriv t ht).continuousAt.continuousWithinAt
  have hv_deriv : ∀ t ∈ Set.Ioo (min α β) (max α β), HasDerivAt v (φ t) t := by
    intro t ht
    rw [min_eq_left hαβ, max_eq_right hαβ] at ht
    have ht_nhds : Set.Icc α β ∈ nhds t := Icc_mem_nhds ht.1 ht.2
    have hcont_at : ContinuousAt φ t := hφ.continuousAt ht_nhds
    refine integral_hasDerivAt_right
      ((hφ.mono (Set.Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
      ((hφ.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      hcont_at
  have hibp : ∫ t in α..β, u t * φ t = u β * v β - ∫ t in α..β, u' t * v t := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu_cont hv_cont
      (fun t ht => hu_deriv t (by
        rw [min_eq_left hαβ, max_eq_right hαβ] at ht
        exact Set.Ioo_subset_Icc_self ht))
      hv_deriv
      (hu'_cont.intervalIntegrable_of_Icc hαβ)
      hφ_int
    have hvα : v α = 0 := intervalIntegral.integral_same
    rw [hvα, mul_zero, sub_zero] at h
    exact h
  have hint_eq : ∫ t in α..β, φ t / (Real.log t : ℂ) = u β * v β - ∫ t in α..β, u' t * v t := by
    rw [← hibp]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only [u, div_eq_mul_inv, Complex.ofReal_inv]
    ring
  -- 3. Subtract discrete and continuous formulas.
  have hu_int : IntegrableOn (deriv u) (Set.Icc α β) :=
    hu'_cont.integrableOn_Icc.congr_fun (fun t ht => (hu_deriv t ht).deriv.symm) measurableSet_Icc
  have hint_disc :
      IntervalIntegrable (fun t => u' t * ∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊t⌋₊, c k) volume α β := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hαβ]
    refine (integrableOn_mul_sum_Icc (m := 0) c' (by linarith) hu_int).congr_fun ?_
      measurableSet_Icc
    intro t ht
    dsimp only
    rw [(hu_deriv t ht).deriv, hsum_c' t]
  have hint_cont : IntervalIntegrable (fun t => u' t * v t) volume α β := by
    rw [Set.uIcc_of_le hαβ] at hv_cont
    exact (hu'_cont.mul hv_cont).intervalIntegrable_of_Icc hαβ
  have hdiff : (∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, c n / (Real.log n : ℂ)) -
        ∫ t in α..β, φ t / (Real.log t : ℂ) =
      u β * ((∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, c k) - v β) -
        ∫ t in α..β, u' t * ((∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊t⌋₊, c k) - v t) := by
    rw [hsum_eq, hint_eq]
    have hsub_int : (∫ t in α..β, u' t * ∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊t⌋₊, c k) -
          ∫ t in α..β, u' t * v t =
        ∫ t in α..β, u' t * ((∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊t⌋₊, c k) - v t) := by
      rw [← intervalIntegral.integral_sub hint_disc hint_cont]
      refine intervalIntegral.integral_congr (fun t _ => by ring)
    calc (u β * ∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, c k -
            ∫ t in α..β, u' t * ∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊t⌋₊, c k) -
          (u β * v β - ∫ t in α..β, u' t * v t)
        = u β * ((∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, c k) - v β) -
            ((∫ t in α..β, u' t * ∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊t⌋₊, c k) -
              ∫ t in α..β, u' t * v t) := by ring
      _ = u β * ((∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, c k) - v β) -
            ∫ t in α..β, u' t * ((∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊t⌋₊, c k) - v t) := by rw [hsub_int]
  rw [hdiff]
  have hlogβ_pos : 0 < Real.log β := hlog_pos β ⟨hαβ, le_rfl⟩
  have hlogα_pos : 0 < Real.log α := hlog_pos α ⟨le_rfl, hαβ⟩
  have hb1 : ‖u β * ((∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, c k) - v β)‖ ≤ E * (1 / Real.log β) := by
    have huβ_norm : ‖u β‖ = 1 / Real.log β := by
      simp only [u, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hlogβ_pos, one_div]
    rw [norm_mul, huβ_norm]
    have hbd : ‖(∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, c k) - v β‖ ≤ E := hbound β ⟨hαβ, le_rfl⟩
    calc (1 / Real.log β) * ‖(∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, c k) - v β‖
        ≤ (1 / Real.log β) * E := mul_le_mul_of_nonneg_left hbd (one_div_nonneg.mpr hlogβ_pos.le)
      _ = E * (1 / Real.log β) := mul_comm _ _
  have hb2 : ‖∫ t in α..β, u' t * ((∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊t⌋₊, c k) - v t)‖ ≤
      E * ((β - α) / (α * Real.log α ^ 2)) := by
    have hconst : ∀ t ∈ Set.uIoc α β,
        ‖u' t * ((∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊t⌋₊, c k) - v t)‖ ≤ E / (α * Real.log α ^ 2) := by
      intro t ht
      rw [Set.uIoc_of_le hαβ] at ht
      have ht_Icc : t ∈ Set.Icc α β := Set.Ioc_subset_Icc_self ht
      have ht_pos : 0 < t := by linarith [ht_Icc.1]
      have hlt_pos := hlog_pos t ht_Icc
      have hu'_norm : ‖u' t‖ ≤ 1 / (α * Real.log α ^ 2) := by
        simp only [u', Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_inv,
          abs_of_pos (mul_pos ht_pos (pow_pos hlt_pos 2)), one_div]
        refine inv_anti₀ (mul_pos (by linarith) (pow_pos hlogα_pos 2)) ?_
        have hlog_le : Real.log α ≤ Real.log t := Real.log_le_log (by linarith) ht_Icc.1
        gcongr
        exact ht_Icc.1
      rw [norm_mul]
      calc ‖u' t‖ * ‖(∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊t⌋₊, c k) - v t‖
          ≤ (1 / (α * Real.log α ^ 2)) * E :=
            mul_le_mul hu'_norm (hbound t ht_Icc) (norm_nonneg _)
              (one_div_nonneg.mpr (mul_nonneg (by linarith) (sq_nonneg _)))
        _ = E / (α * Real.log α ^ 2) := by ring
    calc ‖∫ t in α..β, u' t * ((∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊t⌋₊, c k) - v t)‖
        ≤ (E / (α * Real.log α ^ 2)) * |β - α| := norm_integral_le_of_norm_le_const hconst
      _ = (E / (α * Real.log α ^ 2)) * (β - α) := by rw [abs_of_nonneg (sub_nonneg.mpr hαβ)]
      _ = E * ((β - α) / (α * Real.log α ^ 2)) := by ring
  calc ‖u β * ((∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, c k) - v β) -
          ∫ t in α..β, u' t * ((∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊t⌋₊, c k) - v t)‖
      ≤ ‖u β * ((∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, c k) - v β)‖ +
          ‖∫ t in α..β, u' t * ((∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊t⌋₊, c k) - v t)‖ := norm_sub_le _ _
    _ ≤ E * (1 / Real.log β) + E * ((β - α) / (α * Real.log α ^ 2)) := add_le_add hb1 hb2
    _ = E * (1 / Real.log β + (β - α) / (α * Real.log α ^ 2)) := by ring

/-- Exact identity relating `∑ Λ(n) g(n) - ∫ g(t) dt` to `ψ(t) - t` via Abel summation
and integration by parts. -/
theorem sum_Ioc_vonMangoldt_mul_sub_integral_eq {α β : ℝ} {g g' : ℝ → ℂ}
    (hα : 0 ≤ α) (hαβ : α ≤ β)
    (hg : ∀ t ∈ Set.Icc α β, HasDerivAt g (g' t) t)
    (hg'_cont : ContinuousOn g' (Set.Icc α β)) :
    (∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, (Λ n : ℂ) * g n) - ∫ t in α..β, g t =
      g β * ((ψ β - β : ℝ) : ℂ) - g α * ((ψ α - α : ℝ) : ℂ) -
        ∫ t in α..β, g' t * ((ψ t - t : ℝ) : ℂ) := by
  have hg_cont : ContinuousOn g (Set.Icc α β) :=
    fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hg'_int : IntegrableOn (deriv g) (Set.Icc α β) :=
    hg'_cont.integrableOn_Icc.congr_fun (fun t ht => (hg t ht).deriv.symm) measurableSet_Icc
  -- 1. Abel summation for `c n = (Λ n : ℂ)`.
  have habel := sum_mul_eq_sub_sub_integral_mul (fun n => (Λ n : ℂ)) (f := g) hα hαβ
    (fun t ht => (hg t ht).differentiableAt) hg'_int
  have hpsi_eq : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (Λ k : ℂ) = (ψ t : ℂ) := by
    intro t
    rw [Chebyshev.psi_eq_sum_Icc, Complex.ofReal_sum]
  have hsum_eq : ∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, (Λ n : ℂ) * g n =
      g β * (ψ β : ℂ) - g α * (ψ α : ℂ) - ∫ t in α..β, g' t * (ψ t : ℂ) := by
    have hcomm : ∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, (Λ n : ℂ) * g n =
        ∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, g n * (Λ n : ℂ) :=
      Finset.sum_congr rfl (fun n _ => mul_comm _ _)
    rw [hcomm, habel, hpsi_eq β, hpsi_eq α, ← intervalIntegral.integral_of_le hαβ]
    congr 1
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le hαβ] at ht
    rw [(hg t ht).deriv, hpsi_eq t]
  -- 2. Integration by parts for `∫ t in α..β, g t * 1`.
  have hibp : ∫ t in α..β, g t =
      g β * (β : ℂ) - g α * (α : ℂ) - ∫ t in α..β, g' t * (t : ℂ) := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := g) (u' := g') (v := fun t : ℝ => (t : ℂ)) (v' := fun _ => (1 : ℂ))
      (fun t ht => hg t (by rwa [Set.uIcc_of_le hαβ] at ht))
      (fun t _ => Complex.ofRealCLM.hasDerivAt)
      (hg'_cont.intervalIntegrable_of_Icc hαβ)
      (continuousOn_const.intervalIntegrable_of_Icc hαβ)
    simpa only [mul_one] using h
  -- 3. Subtract.
  have hint_psi : IntervalIntegrable (fun t => g' t * (ψ t : ℂ)) volume α β := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hαβ]
    have h1 := integrableOn_mul_sum_Icc (m := 0) (fun n => (Λ n : ℂ)) hα hg'_int
    refine h1.congr_fun ?_ measurableSet_Icc
    intro t ht
    dsimp only
    rw [(hg t ht).deriv, hpsi_eq t]
  have hint_t : IntervalIntegrable (fun t => g' t * (t : ℂ)) volume α β :=
    (hg'_cont.mul Complex.continuous_ofReal.continuousOn).intervalIntegrable_of_Icc hαβ
  rw [hsum_eq, hibp]
  have hsub_int : (∫ t in α..β, g' t * (ψ t : ℂ)) - ∫ t in α..β, g' t * (t : ℂ) =
      ∫ t in α..β, g' t * ((ψ t - t : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub hint_psi hint_t]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    push_cast; ring
  calc (g β * (ψ β : ℂ) - g α * (ψ α : ℂ) - ∫ t in α..β, g' t * (ψ t : ℂ)) -
          (g β * (β : ℂ) - g α * (α : ℂ) - ∫ t in α..β, g' t * (t : ℂ))
      = g β * ((ψ β - β : ℝ) : ℂ) - g α * ((ψ α - α : ℝ) : ℂ) -
          ((∫ t in α..β, g' t * (ψ t : ℂ)) - ∫ t in α..β, g' t * (t : ℂ)) := by
        push_cast; ring
    _ = g β * ((ψ β - β : ℝ) : ℂ) - g α * ((ψ α - α : ℝ) : ℂ) -
          ∫ t in α..β, g' t * ((ψ t - t : ℝ) : ℂ) := by rw [hsub_int]

/-! ## Elementary Harmonic and Inverse-Power Sums -/

lemma sum_inv_Icc_le_one_add_log (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (max (N : ℝ) 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hstep : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) - Real.log (N : ℝ) := by
        have hpos : (0 : ℝ) < (N : ℝ) / ((N + 1 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos hpos
        rw [Real.log_div hN_pos.ne' (by positivity)] at hlog
        have hsub : (N : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 = -(1 / ((N + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [show (N : ℝ) + 1 ≠ 0 by positivity]; ring
        linarith
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
      have hmax1 : max (N : ℝ) 1 = (N : ℝ) := max_eq_left hN1
      have hmax2 : max ((N + 1 : ℕ) : ℝ) 1 = ((N + 1 : ℕ) : ℝ) :=
        max_eq_left (by exact_mod_cast (by omega : 1 ≤ N + 1))
      rw [hmax1] at ih
      rw [hmax2]
      linarith

lemma sum_rpow_neg_Icc_le {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, ((d : ℝ) ^ (-c)) ≤ (N : ℝ) ^ (1 - c) / (1 - c) := by
  have h1c : 0 < 1 - c := by linarith
  have hstep : ∀ d : ℕ, 1 ≤ d →
      ((d : ℝ) ^ (-c)) ≤ ((d : ℝ) ^ (1 - c) - ((d - 1 : ℕ) : ℝ) ^ (1 - c)) / (1 - c) := by
    intro d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    rcases eq_or_lt_of_le hd with rfl | hgt
    · simp only [Nat.cast_one, Real.one_rpow, Nat.sub_self, Nat.cast_zero,
        Real.zero_rpow h1c.ne', sub_zero]
      rw [le_div_iff₀ h1c]
      linarith
    · have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
      have hlt : ((d - 1 : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : d - 1 < d)
      have hderiv : ∀ x ∈ Set.Ioo ((d - 1 : ℕ) : ℝ) (d : ℝ),
          HasDerivAt (fun t : ℝ => t ^ (1 - c)) ((1 - c) * x ^ (-c)) x := by
        intro x hx
        have hx_pos : 0 < x := lt_trans hd1_pos hx.1
        refine (Real.hasDerivAt_rpow_const (p := 1 - c) (Or.inl hx_pos.ne')).congr_deriv ?_
        ring_nf
      have hcont : ContinuousOn (fun t : ℝ => t ^ (1 - c)) (Set.Icc ((d - 1 : ℕ) : ℝ) (d : ℝ)) :=
        fun x hx => (Real.continuousAt_rpow_const x (1 - c)
          (Or.inl (lt_of_lt_of_le hd1_pos hx.1).ne')).continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (1 - c))
        (fun x => (1 - c) * x ^ (-c)) hlt hcont hderiv
      have hden : (d : ℝ) - ((d - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub hd, Nat.cast_one]; ring
      rw [hden, div_one] at hslope
      rw [le_div_iff₀ h1c, mul_comm, ← hslope]
      have hξ_pos : 0 < ξ := lt_trans hd1_pos hξ.1
      have hrpow_le : (d : ℝ) ^ (-c) ≤ ξ ^ (-c) :=
        Real.rpow_le_rpow_of_nonpos hξ_pos hξ.2.le (by linarith)
      exact mul_le_mul_of_nonneg_left hrpow_le h1c.le
  induction N with
  | zero =>
    simp [Real.zero_rpow h1c.ne']
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    have h1 := hstep (N + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h1
    have hadd : (N : ℝ) ^ (1 - c) / (1 - c) +
        (((N + 1 : ℕ) : ℝ) ^ (1 - c) - (N : ℝ) ^ (1 - c)) / (1 - c) =
        ((N + 1 : ℕ) : ℝ) ^ (1 - c) / (1 - c) := by ring
    linarith

end SingmastersConjecture.Equidistribution
