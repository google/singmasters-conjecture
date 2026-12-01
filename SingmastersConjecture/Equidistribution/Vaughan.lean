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

Vaughan's identity in `ArithmeticFunction ℝ`, divisor-sum rearrangement over `Finset.Ioc ⌊α⌋₊ ⌊β⌋₊`,
shorter-than-dyadic interval covers, and Abel summation bounds.
-/

@[expose] public section

open Real Finset ArithmeticFunction MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Chebyshev Interval

namespace SingmastersConjecture.Equidistribution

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
  ext n; rw [ArithmeticFunction.add_apply, moebiusLe, moebiusGt]; dsimp only [coe_mk]
  split_ifs <;> simp <;> omega

lemma vonMangoldtLe_add_vonMangoldtGt (z : ℕ) :
    vonMangoldtLe z + vonMangoldtGt z = Λ := by
  ext n; rw [ArithmeticFunction.add_apply, vonMangoldtLe, vonMangoldtGt]; dsimp only [coe_mk]
  split_ifs <;> simp <;> omega

/-- **Vaughan's identity** in `ArithmeticFunction ℝ`. -/
theorem vaughan_identity (y z : ℕ) :
    (Λ : ArithmeticFunction ℝ) =
      vonMangoldtLe z +
      moebiusLe y * ArithmeticFunction.log -
      (moebiusLe y * vonMangoldtLe z) * (ζ : ArithmeticFunction ℝ) +
      moebiusGt y * (vonMangoldtGt z * (ζ : ArithmeticFunction ℝ)) := by
  rw [eq_sub_of_add_eq' (moebiusLe_add_moebiusGt y),
    eq_sub_of_add_eq' (vonMangoldtLe_add_vonMangoldtGt z), ← vonMangoldt_mul_zeta]
  calc (Λ : ArithmeticFunction ℝ)
      = vonMangoldtLe z + ((μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) * Λ -
          ((μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) * vonMangoldtLe z := by
        rw [coe_moebius_mul_coe_zeta, one_mul, one_mul]; ring
    _ = _ := by ring

/-- Pointwise Vaughan's identity for `z < n`. -/
theorem vaughan_identity_apply {y z n : ℕ} (hn : z < n) :
    Λ n = (moebiusLe y * ArithmeticFunction.log) n -
      ((moebiusLe y * vonMangoldtLe z) * (ζ : ArithmeticFunction ℝ)) n +
      (moebiusGt y * (vonMangoldtGt z * (ζ : ArithmeticFunction ℝ))) n := by
  have h := congr_arg (fun f : ArithmeticFunction ℝ => f n) (vaughan_identity y z)
  have hz0 : vonMangoldtLe z n = 0 := by simp [vonMangoldtLe, if_neg (by omega : ¬n ≤ z)]
  simpa only [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply,
    hz0, zero_add] using h

lemma abs_moebiusLe_le_one (y d : ℕ) : |moebiusLe y d| ≤ 1 := by
  simp only [moebiusLe, coe_mk]; split_ifs
  · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  · simp

lemma abs_moebiusGt_le_one (y d : ℕ) : |moebiusGt y d| ≤ 1 := by
  simp only [moebiusGt, coe_mk]; split_ifs
  · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  · simp

lemma moebiusLe_eq_zero_of_gt {y d : ℕ} (hd : y < d) : moebiusLe y d = 0 := by
  simp [moebiusLe, if_neg (by omega : ¬d ≤ y)]

lemma moebiusGt_eq_zero_of_le {y d : ℕ} (hd : d ≤ y) : moebiusGt y d = 0 := by
  simp [moebiusGt, if_neg (by omega : ¬y < d)]

lemma moebiusLe_mul_vonMangoldtLe_eq_zero_of_gt {y z m : ℕ} (hm : y * z < m) :
    (moebiusLe y * vonMangoldtLe z) m = 0 := by
  rw [mul_apply]; refine Finset.sum_eq_zero fun p hp => ?_
  rw [Nat.mem_divisorsAntidiagonal] at hp
  by_cases h1 : p.1 ≤ y
  · have h2 : ¬p.2 ≤ z := fun hle => by have := Nat.mul_le_mul h1 hle; omega
    simp [vonMangoldtLe, if_neg h2]
  · simp [moebiusLe, if_neg h1]

lemma abs_moebiusLe_mul_vonMangoldtLe_le (y z m : ℕ) :
    |(moebiusLe y * vonMangoldtLe z) m| ≤ Real.log m := by
  rw [mul_apply, ← vonMangoldt_sum, ← Nat.sum_divisorsAntidiagonal' (f := fun _ k => Λ k)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [abs_mul]
  have h2 : |vonMangoldtLe z p.2| ≤ Λ p.2 := by
    simp only [vonMangoldtLe, coe_mk]; split_ifs
    · exact (abs_of_nonneg vonMangoldt_nonneg).le
    · rw [abs_zero]; exact vonMangoldt_nonneg
  exact (mul_le_mul (abs_moebiusLe_le_one y p.1) h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

lemma vonMangoldtGt_mul_zeta_nonneg (z k : ℕ) :
    0 ≤ (vonMangoldtGt z * (ζ : ArithmeticFunction ℝ)) k := by
  rw [coe_mul_zeta_apply]; refine Finset.sum_nonneg fun d _ => ?_
  simp only [vonMangoldtGt, coe_mk]; split_ifs <;> [exact vonMangoldt_nonneg; exact le_rfl]

lemma vonMangoldtGt_mul_zeta_le_log (z k : ℕ) :
    (vonMangoldtGt z * (ζ : ArithmeticFunction ℝ)) k ≤ Real.log k := by
  rw [coe_mul_zeta_apply, ← vonMangoldt_sum]; refine Finset.sum_le_sum fun d _ => ?_
  simp only [vonMangoldtGt, coe_mk]; split_ifs <;> [exact le_rfl; exact vonMangoldt_nonneg]

lemma abs_vonMangoldtGt_mul_zeta_le_log (z k : ℕ) :
    |(vonMangoldtGt z * (ζ : ArithmeticFunction ℝ)) k| ≤ Real.log k :=
  (abs_of_nonneg (vonMangoldtGt_mul_zeta_nonneg z k)).trans_le (vonMangoldtGt_mul_zeta_le_log z k)

lemma vonMangoldtGt_mul_zeta_eq_zero_of_le {z k : ℕ} (hk : k ≤ z) :
    (vonMangoldtGt z * (ζ : ArithmeticFunction ℝ)) k = 0 := by
  rw [coe_mul_zeta_apply]; refine Finset.sum_eq_zero fun d hd => ?_
  have hd_le := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
    (Nat.mem_divisors.mp hd).1
  simp [vonMangoldtGt, if_neg (by omega : ¬z < d)]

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
  have hLHS : ∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, (((a * b) n : ℝ) : ℂ) * f n =
      ∑ x ∈ (Finset.Ioc ⌊α⌋₊ ⌊β⌋₊).sigma
          (fun n => n.divisorsAntidiagonal.filter (fun p => p.1 ≤ M_max)),
        (a x.2.1 : ℂ) * (b x.2.2 : ℂ) * f (x.2.1 * x.2.2) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Finset.sum_mul,
      ← Finset.sum_subset (Finset.filter_subset (fun p : ℕ × ℕ => p.1 ≤ M_max) _)]
    · exact Finset.sum_congr rfl fun p hp => by
        dsimp only
        rw [Complex.ofReal_mul, (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hp).1).1]
    · intro p hp hp_not
      rw [ha_supp p.1 (not_le.mp fun hle => hp_not (Finset.mem_filter.mpr ⟨hp, hle⟩))]; simp
  have hRHS : ∑ m ∈ Finset.Icc 1 M_max, (a m : ℂ) *
        ∑ k ∈ Finset.Ioc ⌊α / (m : ℝ)⌋₊ ⌊β / (m : ℝ)⌋₊, (b k : ℂ) * f (m * k) =
      ∑ y ∈ (Finset.Icc 1 M_max).sigma (fun m => Finset.Ioc ⌊α / (m : ℝ)⌋₊ ⌊β / (m : ℝ)⌋₊),
        (a y.1 : ℂ) * (b y.2 : ℂ) * f (y.1 * y.2) := by
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun m _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by dsimp only; ring
  rw [hLHS, hRHS]
  refine Finset.sum_nbij (fun x => ⟨x.2.1, x.2.2⟩) ?_ ?_ ?_ fun _ _ => rfl
  · intro x hx
    rw [Finset.mem_sigma] at hx ⊢
    have hn := Finset.mem_Ioc.mp hx.1
    have hp := Finset.mem_filter.mp hx.2
    have hdiv := Nat.mem_divisorsAntidiagonal.mp hp.1
    have hm_pos : 0 < x.2.1 := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, zero_mul] at hdiv; exact hdiv.2 hdiv.1.symm
    rw [← hdiv.1] at hn
    exact ⟨Finset.mem_Icc.mpr ⟨hm_pos, hp.2⟩, Finset.mem_Ioc.mpr
      ⟨(floor_lt_mul_iff_floor_div_lt hα hm_pos).mp hn.1,
        (mul_le_floor_iff_le_floor_div hβ hm_pos).mp hn.2⟩⟩
  · intro ⟨x1, x21, x22⟩ hx ⟨y1, y21, y22⟩ hy hxy
    rw [Finset.mem_coe, Finset.mem_sigma] at hx hy; dsimp only at hx hy
    have h1 : x21 = y21 := congr_arg Sigma.fst hxy
    have h2 : x22 = y22 := by simpa using congr_arg Sigma.snd hxy
    subst h1 h2
    have hx1 : x21 * x22 = x1 := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hx.2).1).1
    have hy1 : x21 * x22 = y1 := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hy.2).1).1
    rw [← hx1, ← hy1]
  · intro y hy
    rw [Finset.mem_coe, Finset.mem_sigma] at hy
    have hm := Finset.mem_Icc.mp hy.1
    have hk := Finset.mem_Ioc.mp hy.2
    refine ⟨⟨y.1 * y.2, (y.1, y.2)⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr
      ⟨Finset.mem_Ioc.mpr ⟨(floor_lt_mul_iff_floor_div_lt hα hm.1).mpr hk.1,
        (mul_le_floor_iff_le_floor_div hβ hm.1).mpr hk.2⟩,
       Finset.mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
        ⟨rfl, mul_ne_zero (by omega) (by omega)⟩, hm.2⟩⟩), rfl⟩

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
  refine Finset.sum_congr rfl fun m _ => congrArg (_ * ·) (Finset.sum_congr rfl fun k hk => ?_)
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
  let a' : ArithmeticFunction ℝ := ⟨fun m => if m ≤ ⌊β⌋₊ then a m else 0, by simp⟩
  have hconv (n) (hn : n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊) : (a * b) n = (a' * b) n := by
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hdiv := Nat.mem_divisorsAntidiagonal.mp hp
    have hp2 : 0 < p.2 := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hdiv; exact hdiv.2 hdiv.1.symm
    have hp1 : p.1 ≤ ⌊β⌋₊ :=
      (Nat.le_mul_of_pos_right p.1 hp2).trans (hdiv.1.le.trans (Finset.mem_Ioc.mp hn).2)
    simp [a', if_pos hp1]
  rw [Finset.sum_congr rfl fun n hn => by rw [hconv n hn],
    sum_Ioc_dirichlet_mul hα hαβ a' b f (M_max := ⌊β⌋₊) fun m hm => by
      simp [a', if_neg (by omega : ¬m ≤ ⌊β⌋₊)],
    ← Finset.sum_subset (s₁ := Finset.Ioc y ⌊β⌋₊)
      (fun m hm => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hm).1; omega,
        (Finset.mem_Ioc.mp hm).2⟩)
      (fun m hm hm_not => by
        rw [Finset.mem_Icc] at hm; rw [Finset.mem_Ioc] at hm_not
        simp [a', ha_lo m (by omega)])]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [a', coe_mk, if_pos (Finset.mem_Ioc.mp hm).2]
  congr 1; symm
  have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
  refine Finset.sum_subset (fun k hk => (Finset.mem_filter.mp hk).2) fun k hk hk_not => ?_
  rw [Finset.mem_Ioc] at hk; rw [Finset.mem_filter, Finset.mem_Ioc] at hk_not
  have hk_le : k ≤ ⌊β⌋₊ := (Nat.le_mul_of_pos_left k hm_pos).trans
    ((mul_le_floor_iff_le_floor_div hβ hm_pos).mpr hk.2)
  have hkz : k ≤ z := by by_contra hgt; exact hk_not ⟨⟨by omega, hk_le⟩, Finset.mem_Ioc.mpr hk⟩
  simp [hb_lo k hkz]

lemma half_mul_le_log_one_add {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    δ / 2 ≤ Real.log (1 + δ) := by
  have hpos : 0 < 1 + δ := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv, show (1 + δ)⁻¹ - 1 = -(δ / (1 + δ)) by field_simp [hpos.ne']; ring] at h
  have : δ / 2 ≤ δ / (1 + δ) := by rw [div_le_div_iff₀ two_pos hpos]; nlinarith
  linarith

/-- Disjoint partition of `Ioc ⌊x 0⌋₊ ⌊x R⌋₊` along any monotone sequence `x : ℕ → ℝ`. -/
lemma sum_Ioc_partition_mono {E : Type*} [AddCommMonoid E] (x : ℕ → ℝ) (R : ℕ)
    (hx : ∀ r < R, 0 ≤ x r ∧ x r ≤ x (r + 1)) (g : ℕ → E) :
    ∑ n ∈ Finset.Ioc ⌊x 0⌋₊ ⌊x R⌋₊, g n =
      ∑ r ∈ Finset.range R, ∑ n ∈ Finset.Ioc ⌊x r⌋₊ ⌊x (r + 1)⌋₊, g n := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ, ← ih fun r hr => hx r (by omega)]
    have h0R : ⌊x 0⌋₊ ≤ ⌊x R⌋₊ := Nat.floor_mono <| by
      clear ih; induction R with
      | zero => exact le_rfl
      | succ m ihm => exact (ihm fun r hr => hx r (by omega)).trans (hx m (by omega)).2
    have hRR1 : ⌊x R⌋₊ ≤ ⌊x (R + 1)⌋₊ := Nat.floor_mono (hx R (by omega)).2
    have hdisj : Disjoint (Finset.Ioc ⌊x 0⌋₊ ⌊x R⌋₊) (Finset.Ioc ⌊x R⌋₊ ⌊x (R + 1)⌋₊) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => by rw [Finset.mem_Ioc] at h1 h2; omega
    have hunion : Finset.Ioc ⌊x 0⌋₊ ⌊x (R + 1)⌋₊ =
        Finset.Ioc ⌊x 0⌋₊ ⌊x R⌋₊ ∪ Finset.Ioc ⌊x R⌋₊ ⌊x (R + 1)⌋₊ := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union hdisj]

/-- Shorter-than-dyadic covering parameter ensuring `B ≤ y * (1 + δ) ^ R`. -/
lemma shorter_than_dyadic_cover {y : ℕ} {B δ : ℝ} (hy : 1 ≤ y) (hB : 0 ≤ B)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let R := ⌈2 * Real.log (B + 1) / δ⌉₊ + 1
    B ≤ (y : ℝ) * (1 + δ) ^ R := by
  intro R
  have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hR_ge : 2 * Real.log (B + 1) / δ ≤ (R : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have hnn : 0 ≤ 2 * Real.log (B + 1) / δ := div_nonneg
    (mul_nonneg zero_le_two (Real.log_nonneg (by linarith))) hδ0.le
  have hexp_ge : Real.log (B + 1) ≤ (R : ℝ) * Real.log (1 + δ) := by
    calc Real.log (B + 1) = (2 * Real.log (B + 1) / δ) * (δ / 2) := by field_simp [hδ0.ne']
      _ ≤ (R : ℝ) * Real.log (1 + δ) :=
          mul_le_mul hR_ge (half_mul_le_log_one_add hδ0.le hδ1) (by positivity) (Nat.cast_nonneg _)
  have hpow : B + 1 ≤ (1 + δ) ^ R := by
    rw [← Real.exp_log (by linarith : 0 < B + 1), ← Real.exp_log (pow_pos h1δ_pos R), Real.log_pow]
    exact Real.exp_le_exp.mpr hexp_ge
  nlinarith

private lemma sum_Ioc_mul_eq_abel {α β : ℝ} {u u' : ℝ → ℂ} (c : ℕ → ℂ)
    (hα : 0 ≤ α) (hαβ : α ≤ β)
    (hu : ∀ t ∈ Set.Icc α β, HasDerivAt u (u' t) t)
    (hu'_cont : ContinuousOn u' (Set.Icc α β)) :
    (∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, u n * c n =
      u β * (∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, c k) -
        ∫ t in α..β, u' t * ∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊t⌋₊, c k) ∧
    IntervalIntegrable (fun t => u' t * ∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊t⌋₊, c k) volume α β := by
  let c' : ℕ → ℂ := fun n => if ⌊α⌋₊ < n then c n else 0
  have hsum_c' (t : ℝ) : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c' k = ∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊t⌋₊, c k := by
    simp only [c', ← Finset.sum_filter]; congr 1; ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, zero_le, true_and, and_comm]
  have hu_int : IntegrableOn (deriv u) (Set.Icc α β) :=
    hu'_cont.integrableOn_Icc.congr_fun (fun t ht => (hu t ht).deriv.symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul c' (f := u) hα hαβ
    (fun t ht => (hu t ht).differentiableAt) hu_int
  refine ⟨?_, ?_⟩
  · rw [show ∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, u n * c n = ∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, u n * c' n from
        Finset.sum_congr rfl fun n hn => by simp [c', (Finset.mem_Ioc.mp hn).1],
      habel, hsum_c' α, Finset.Ioc_eq_empty_of_le le_rfl, Finset.sum_empty, mul_zero, sub_zero,
      hsum_c' β, ← intervalIntegral.integral_of_le hαβ]
    exact congrArg (u β * _ - ·) <| intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le hαβ] at ht; rw [(hu t ht).deriv, hsum_c' t]
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hαβ]
    exact (integrableOn_mul_sum_Icc (m := 0) c' hα hu_int).congr_fun
      (fun t ht => by dsimp only; rw [(hu t ht).deriv, hsum_c' t]) measurableSet_Icc

/-- Summation by parts bound for multiplying `c n` by a `C¹` weight `g n`. -/
theorem norm_sum_Ioc_mul_smooth_le {α β M : ℝ} {g g' : ℝ → ℝ} {c : ℕ → ℂ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (_hM : 0 ≤ M)
    (hg : ∀ t ∈ Set.Icc α β, HasDerivAt g (g' t) t)
    (hg'_cont : ContinuousOn g' (Set.Icc α β))
    (hc_bound : ∀ t ∈ Set.Icc α β, ‖∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊t⌋₊, c n‖ ≤ M) :
    ‖∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, (g n : ℂ) * c n‖ ≤
      (|g β| + ∫ t in α..β, |g' t|) * M := by
  obtain ⟨habel, hint⟩ := sum_Ioc_mul_eq_abel c hα hαβ (fun t ht => (hg t ht).ofReal_comp)
    (Complex.continuous_ofReal.comp_continuousOn hg'_cont)
  rw [habel]
  have hint_bd : ‖∫ t in α..β, (g' t : ℂ) * ∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊t⌋₊, c k‖ ≤
      (∫ t in α..β, |g' t|) * M := by
    refine (intervalIntegral.norm_integral_le_integral_norm hαβ).trans <|
      (intervalIntegral.integral_mono_on hαβ hint.norm
        ((hg'_cont.abs.mul continuousOn_const).intervalIntegrable_of_Icc hαβ)
        fun t ht => ?_).trans_eq (intervalIntegral.integral_mul_const M _)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hc_bound t ht) (abs_nonneg _)
  have hbdry : ‖(g β : ℂ) * ∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, c k‖ ≤ |g β| * M := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hc_bound β ⟨hαβ, le_rfl⟩) (abs_nonneg _)
  linarith [norm_sub_le ((g β : ℂ) * ∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, c k)
      (∫ t in α..β, (g' t : ℂ) * ∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊t⌋₊, c k),
    show |g β| * M + (∫ t in α..β, |g' t|) * M = (|g β| + ∫ t in α..β, |g' t|) * M by ring]

/-- Special case of summation by parts for multiplying by `log n`. -/
theorem norm_sum_Ioc_mul_log_le {α β M : ℝ} {c : ℕ → ℂ}
    (hα : 1 ≤ α) (hαβ : α ≤ β) (hM : 0 ≤ M)
    (hc_bound : ∀ t ∈ Set.Icc α β, ‖∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊t⌋₊, c n‖ ≤ M) :
    ‖∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, (Real.log n : ℂ) * c n‖ ≤ 2 * Real.log β * M := by
  have hinv_cont : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc α β) :=
    continuousOn_id.inv₀ fun t ht => by simp only [id_eq]; linarith [ht.1]
  have h1 := norm_sum_Ioc_mul_smooth_le (g := Real.log) (g' := fun t => t⁻¹) (by linarith) hαβ hM
    (fun t ht => Real.hasDerivAt_log (by linarith [ht.1])) hinv_cont hc_bound
  have hint : ∫ t in α..β, |t⁻¹| = Real.log β - Real.log α := by
    rw [intervalIntegral.integral_congr fun t ht =>
      abs_of_pos (inv_pos.mpr (by rw [Set.uIcc_of_le hαβ] at ht; linarith [ht.1]))]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => Real.hasDerivAt_log (by rw [Set.uIcc_of_le hαβ] at ht; linarith [ht.1]))
      (hinv_cont.intervalIntegrable_of_Icc hαβ)
  rw [hint, abs_of_nonneg (Real.log_nonneg (hα.trans hαβ))] at h1
  have hle : Real.log β + (Real.log β - Real.log α) ≤ 2 * Real.log β := by
    linarith [Real.log_nonneg hα]
  exact h1.trans <| (mul_le_mul_of_nonneg_right hle hM).trans_eq (by ring)

/-- Passing from `∑ c(n) - ∫ φ(t) dt` to `∑ c(n) / log n - ∫ φ(t) / log t dt`. -/
theorem norm_sum_Ioc_sub_integral_div_log_le {α β E : ℝ} {c : ℕ → ℂ} {φ : ℝ → ℂ}
    (hα : 2 ≤ α) (hαβ : α ≤ β) (_hE : 0 ≤ E)
    (hφ : ContinuousOn φ (Set.Icc α β))
    (hbound : ∀ x ∈ Set.Icc α β,
      ‖(∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊x⌋₊, c n) - ∫ t in α..x, φ t‖ ≤ E) :
    ‖(∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, c n / (Real.log n : ℂ)) -
        ∫ t in α..β, φ t / (Real.log t : ℂ)‖ ≤
      E * (1 / Real.log β + (β - α) / (α * Real.log α ^ 2)) := by
  have hlog_pos (t) (ht : t ∈ Set.Icc α β) : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
  let u : ℝ → ℂ := fun t => ((Real.log t)⁻¹ : ℝ)
  let u' : ℝ → ℂ := fun t => (-(t * Real.log t ^ 2)⁻¹ : ℝ)
  have hu_deriv (t) (ht : t ∈ Set.Icc α β) : HasDerivAt u (u' t) t := by
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlt := hlog_pos t ht
    exact (((Real.hasDerivAt_log ht_pos.ne').inv hlt.ne').congr_deriv
      (by field_simp [ht_pos.ne', hlt.ne'])).ofReal_comp
  have hu'_cont : ContinuousOn u' (Set.Icc α β) :=
    Complex.continuous_ofReal.comp_continuousOn <| ContinuousOn.neg <|
      (continuousOn_id.mul ((Real.continuousOn_log.mono fun t ht => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.1]).pow 2)).inv₀
        fun t ht => mul_ne_zero (by simp only [id_eq]; linarith [ht.1])
          (pow_ne_zero 2 (hlog_pos t ht).ne')
  obtain ⟨habel, hint_disc⟩ := sum_Ioc_mul_eq_abel c (by linarith) hαβ hu_deriv hu'_cont
  let S (x : ℝ) : ℂ := ∑ k ∈ Finset.Ioc ⌊α⌋₊ ⌊x⌋₊, c k
  have hsum_eq : ∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, c n / (Real.log n : ℂ) =
      u β * S β - ∫ t in α..β, u' t * S t := by
    rw [show u β * S β - ∫ t in α..β, u' t * S t = _ from habel.symm]
    exact Finset.sum_congr rfl fun n _ => by simp only [u, div_eq_mul_inv, Complex.ofReal_inv]; ring
  let v : ℝ → ℂ := fun x => ∫ t in α..x, φ t
  have hφ_int : IntervalIntegrable φ volume α β := hφ.intervalIntegrable_of_Icc hαβ
  have hv_cont : ContinuousOn v (Set.uIcc α β) :=
    intervalIntegral.continuousOn_primitive_interval' hφ_int Set.left_mem_uIcc
  have hu_cont : ContinuousOn u (Set.uIcc α β) := by
    rw [Set.uIcc_of_le hαβ]; exact fun t ht => (hu_deriv t ht).continuousAt.continuousWithinAt
  have hint_eq : ∫ t in α..β, φ t / (Real.log t : ℂ) = u β * v β - ∫ t in α..β, u' t * v t := by
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu_cont hv_cont
      (fun t ht => hu_deriv t (by
        rw [min_eq_left hαβ, max_eq_right hαβ] at ht; exact Set.Ioo_subset_Icc_self ht))
      (fun t ht => by
        rw [min_eq_left hαβ, max_eq_right hαβ] at ht
        exact integral_hasDerivAt_right
          ((hφ.mono (Set.Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
          ((hφ.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
          (hφ.continuousAt (Icc_mem_nhds ht.1 ht.2)))
      (hu'_cont.intervalIntegrable_of_Icc hαβ) hφ_int
    rw [show v α = 0 from intervalIntegral.integral_same, mul_zero, sub_zero] at hibp
    rw [← hibp]
    exact intervalIntegral.integral_congr fun t _ => by
      simp only [u, div_eq_mul_inv, Complex.ofReal_inv]; ring
  have hint_cont : IntervalIntegrable (fun t => u' t * v t) volume α β := by
    rw [Set.uIcc_of_le hαβ] at hv_cont
    exact (hu'_cont.mul hv_cont).intervalIntegrable_of_Icc hαβ
  have hdiff : (∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, c n / (Real.log n : ℂ)) -
        ∫ t in α..β, φ t / (Real.log t : ℂ) =
      u β * (S β - v β) - ∫ t in α..β, u' t * (S t - v t) := by
    rw [hsum_eq, hint_eq, show (u β * S β - ∫ t in α..β, u' t * S t) -
        (u β * v β - ∫ t in α..β, u' t * v t) =
      u β * (S β - v β) - ((∫ t in α..β, u' t * S t) - ∫ t in α..β, u' t * v t) by ring,
      ← intervalIntegral.integral_sub hint_disc hint_cont]
    exact congrArg (_ - ·) (intervalIntegral.integral_congr fun _ _ => by ring)
  rw [hdiff]
  have hlogβ_pos := hlog_pos β ⟨hαβ, le_rfl⟩
  have hlogα_pos := hlog_pos α ⟨le_rfl, hαβ⟩
  have hb1 : ‖u β * (S β - v β)‖ ≤ E * (1 / Real.log β) := by
    have huβ : ‖u β‖ = 1 / Real.log β := by simp [u, abs_of_pos hlogβ_pos]
    rw [norm_mul, huβ]
    exact (mul_le_mul_of_nonneg_left (hbound β ⟨hαβ, le_rfl⟩)
      (one_div_nonneg.mpr hlogβ_pos.le)).trans_eq (mul_comm _ _)
  have hb2 : ‖∫ t in α..β, u' t * (S t - v t)‖ ≤ E * ((β - α) / (α * Real.log α ^ 2)) := by
    refine (norm_integral_le_of_norm_le_const (C := E / (α * Real.log α ^ 2)) fun t ht => ?_).trans
      (by rw [abs_of_nonneg (sub_nonneg.mpr hαβ)]; exact le_of_eq (by ring))
    rw [Set.uIoc_of_le hαβ] at ht
    have ht_Icc := Set.Ioc_subset_Icc_self ht
    have ht_pos : 0 < t := by linarith [ht_Icc.1]
    have hlt_pos := hlog_pos t ht_Icc
    have hu'_le : ‖u' t‖ ≤ 1 / (α * Real.log α ^ 2) := by
      simp only [u', Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_inv,
        abs_of_pos (mul_pos ht_pos (pow_pos hlt_pos 2)), one_div]
      have hlog_le := Real.log_le_log (by linarith) ht_Icc.1
      have hαt := ht_Icc.1
      exact inv_anti₀ (mul_pos (by linarith) (pow_pos hlogα_pos 2)) (by gcongr)
    rw [norm_mul]
    exact (mul_le_mul hu'_le (hbound t ht_Icc) (norm_nonneg _)
      (one_div_nonneg.mpr (mul_nonneg (by linarith) (sq_nonneg _)))).trans_eq (by ring)
  linarith [norm_sub_le (u β * (S β - v β)) (∫ t in α..β, u' t * (S t - v t)),
    show E * (1 / Real.log β) + E * ((β - α) / (α * Real.log α ^ 2)) =
      E * (1 / Real.log β + (β - α) / (α * Real.log α ^ 2)) by ring]

/-- Exact identity relating `∑ Λ(n) g(n) - ∫ g(t) dt` to `ψ(t) - t`. -/
theorem sum_Ioc_vonMangoldt_mul_sub_integral_eq {α β : ℝ} {g g' : ℝ → ℂ}
    (hα : 0 ≤ α) (hαβ : α ≤ β)
    (hg : ∀ t ∈ Set.Icc α β, HasDerivAt g (g' t) t)
    (hg'_cont : ContinuousOn g' (Set.Icc α β)) :
    (∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, (Λ n : ℂ) * g n) - ∫ t in α..β, g t =
      g β * ((ψ β - β : ℝ) : ℂ) - g α * ((ψ α - α : ℝ) : ℂ) -
        ∫ t in α..β, g' t * ((ψ t - t : ℝ) : ℂ) := by
  have hg'_int : IntegrableOn (deriv g) (Set.Icc α β) :=
    hg'_cont.integrableOn_Icc.congr_fun (fun t ht => (hg t ht).deriv.symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul (fun n => (Λ n : ℂ)) (f := g) hα hαβ
    (fun t ht => (hg t ht).differentiableAt) hg'_int
  have hpsi (t : ℝ) : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (Λ k : ℂ) = (ψ t : ℂ) := by
    rw [Chebyshev.psi_eq_sum_Icc, Complex.ofReal_sum]
  have hsum_eq : ∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, (Λ n : ℂ) * g n =
      g β * (ψ β : ℂ) - g α * (ψ α : ℂ) - ∫ t in α..β, g' t * (ψ t : ℂ) := by
    rw [Finset.sum_congr rfl fun n _ => mul_comm (Λ n : ℂ) (g n), habel, hpsi β, hpsi α,
      ← intervalIntegral.integral_of_le hαβ]
    exact congrArg (_ - ·) <| intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le hαβ] at ht; rw [(hg t ht).deriv, hpsi t]
  have hibp : ∫ t in α..β, g t =
      g β * (β : ℂ) - g α * (α : ℂ) - ∫ t in α..β, g' t * (t : ℂ) := by
    simpa only [mul_one] using intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := g) (u' := g') (v := fun t : ℝ => (t : ℂ)) (v' := fun _ => (1 : ℂ))
      (fun t ht => hg t (by rwa [Set.uIcc_of_le hαβ] at ht))
      (fun _ _ => Complex.ofRealCLM.hasDerivAt)
      (hg'_cont.intervalIntegrable_of_Icc hαβ) (continuousOn_const.intervalIntegrable_of_Icc hαβ)
  have hint_psi : IntervalIntegrable (fun t => g' t * (ψ t : ℂ)) volume α β := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hαβ]
    exact (integrableOn_mul_sum_Icc (m := 0) (fun n => (Λ n : ℂ)) hα hg'_int).congr_fun
      (fun t ht => by dsimp only; rw [(hg t ht).deriv, hpsi t]) measurableSet_Icc
  have hint_t : IntervalIntegrable (fun t => g' t * (t : ℂ)) volume α β :=
    (hg'_cont.mul Complex.continuous_ofReal.continuousOn).intervalIntegrable_of_Icc hαβ
  rw [hsum_eq, hibp, show (g β * (ψ β : ℂ) - g α * (ψ α : ℂ) - ∫ t in α..β, g' t * (ψ t : ℂ)) -
        (g β * (β : ℂ) - g α * (α : ℂ) - ∫ t in α..β, g' t * (t : ℂ)) =
      g β * ((ψ β - β : ℝ) : ℂ) - g α * ((ψ α - α : ℝ) : ℂ) -
        ((∫ t in α..β, g' t * (ψ t : ℂ)) - ∫ t in α..β, g' t * (t : ℂ)) by push_cast; ring,
    ← intervalIntegral.integral_sub hint_psi hint_t]
  exact congrArg (_ - ·) (intervalIntegral.integral_congr fun _ _ => by push_cast; ring)

lemma sum_inv_Icc_le_one_add_log (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (max (N : ℝ) 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hlog := Real.log_le_sub_one_of_pos
        (by positivity : (0 : ℝ) < (N : ℝ) / ((N + 1 : ℕ) : ℝ))
      rw [Real.log_div hN_pos.ne' (by positivity),
        show (N : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 = -(1 / ((N + 1 : ℕ) : ℝ)) by
          push_cast; field_simp [show (N : ℝ) + 1 ≠ 0 by positivity]; ring] at hlog
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1),
        max_eq_left (by exact_mod_cast (by omega : 1 ≤ N + 1))]
      rw [max_eq_left (by exact_mod_cast hN : (1 : ℝ) ≤ (N : ℝ))] at ih
      linarith

lemma sum_rpow_neg_Icc_le {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, ((d : ℝ) ^ (-c)) ≤ (N : ℝ) ^ (1 - c) / (1 - c) := by
  have h1c : 0 < 1 - c := by linarith
  have hstep (d : ℕ) (hd : 1 ≤ d) :
      ((d : ℝ) ^ (-c)) ≤ ((d : ℝ) ^ (1 - c) - ((d - 1 : ℕ) : ℝ) ^ (1 - c)) / (1 - c) := by
    rcases eq_or_lt_of_le hd with rfl | hgt
    · simp only [Nat.cast_one, Real.one_rpow, Nat.sub_self, Nat.cast_zero,
        Real.zero_rpow h1c.ne', sub_zero]
      rw [le_div_iff₀ h1c]; linarith
    · have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
      have hlt : ((d - 1 : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : d - 1 < d)
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (1 - c))
        (fun x => (1 - c) * x ^ (-c)) hlt
        (fun x hx => (Real.continuousAt_rpow_const x (1 - c)
          (Or.inl (lt_of_lt_of_le hd1_pos hx.1).ne')).continuousWithinAt)
        fun x hx => (Real.hasDerivAt_rpow_const (p := 1 - c)
          (Or.inl (lt_trans hd1_pos hx.1).ne')).congr_deriv (by congr 2; ring)
      rw [show (d : ℝ) - ((d - 1 : ℕ) : ℝ) = 1 by rw [Nat.cast_sub hd, Nat.cast_one]; ring,
        div_one] at hslope
      rw [le_div_iff₀ h1c, mul_comm, ← hslope]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (lt_trans hd1_pos hξ.1) hξ.2.le (by linarith)) h1c.le
  induction N with
  | zero => simp [Real.zero_rpow h1c.ne']
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    have h1 := hstep (N + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h1
    linarith [show (N : ℝ) ^ (1 - c) / (1 - c) +
      (((N + 1 : ℕ) : ℝ) ^ (1 - c) - (N : ℝ) ^ (1 - c)) / (1 - c) =
      ((N + 1 : ℕ) : ℝ) ^ (1 - c) / (1 - c) by ring]

end SingmastersConjecture.Equidistribution
