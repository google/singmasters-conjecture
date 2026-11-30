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
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Section 3.2: Sawtooth Fourier Expansion, Smooth Periodic Bump, and Oscillatory Integrals

This module provides the three analytic tools used in the proof of Proposition 3.2 of
Matomäki–Radziwiłł–Shao–Tao–Teräväinen (arXiv:2106.03335):
1. The truncated Fourier expansion of `1/2 - Int.fract x` (Eq. (3.7) / Iwaniec–Kowalski (4.18)),
   with explicit constant `2` via the Dirichlet kernel integral representation.
2. An explicit `C^3` `ℤ`-periodic bump function `periodicBump η` built from the degree-7 Hermite
   spline, together with its lifting to `SmoothPeriodic2D` with `C^3` bound `O(η^(-3))`.
3. Self-contained weighted first-derivative (Iwaniec–Kowalski Lemma 8.9) and second-derivative
   (van der Corput) oscillatory integral bounds.
-/

@[expose] public section

open Real MeasureTheory

namespace SingmastersConjecture.Distance

/-! ## Distance to the Nearest Integer and Basic Character Bounds -/

/-- Distance from a real number `x` to the nearest integer `ℤ`. -/
noncomputable def distZ (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

lemma distZ_eq_abs_sub_round (x : ℝ) : distZ x = |x - round x| :=
  (abs_sub_round_eq_min x).symm

lemma distZ_nonneg (x : ℝ) : 0 ≤ distZ x := by
  rw [distZ_eq_abs_sub_round]
  exact abs_nonneg _

lemma distZ_le_half (x : ℝ) : distZ x ≤ 1 / 2 := by
  rw [distZ_eq_abs_sub_round]
  exact abs_sub_round x

lemma distZ_add_int (x : ℝ) (k : ℤ) : distZ (x + k) = distZ x := by
  simp [distZ, Int.fract_add_intCast]

lemma norm_eChar_sub_one_le (x : ℝ) : ‖eChar x - 1‖ ≤ 2 * Real.pi * |x| := by
  unfold eChar
  have harg : (2 * Real.pi * Complex.I * (x : ℂ)) = Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) := by
    push_cast; ring
  rw [harg]
  calc ‖Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) - 1‖
      ≤ ‖2 * Real.pi * x‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = |2 * Real.pi * x| := Real.norm_eq_abs _
    _ = 2 * Real.pi * |x| := by
        rw [abs_mul, abs_of_pos Real.two_pi_pos]

lemma hasDerivAt_eChar {φ : ℝ → ℝ} {φ' t : ℝ} (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun s => eChar (φ s))
      (2 * Real.pi * Complex.I * (φ' : ℂ) * eChar (φ t)) t := by
  unfold eChar
  have h1 : HasDerivAt (fun s => (2 * Real.pi * Complex.I : ℂ) * (φ s : ℂ))
      ((2 * Real.pi * Complex.I : ℂ) * (φ' : ℂ)) t := by
    simpa using (hφ.ofReal_comp).const_mul (2 * Real.pi * Complex.I : ℂ)
  have h2 := (Complex.hasDerivAt_exp _).comp t h1
  exact h2.congr_deriv (by ring)

/-! ## Part 1: Truncated Fourier Expansion of the Sawtooth Function (Eq. 3.7) -/

/-- The truncated Fourier sum `∑_{0 < |n| ≤ N₀} e(nx) / (2πin)` approximating `1/2 - {x}`. -/
noncomputable def sawtoothFourierSum (N₀ : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).filter (· ≠ 0),
    eChar ((n : ℝ) * x) / (2 * Real.pi * Complex.I * (n : ℂ))

/-- The real sine sum `∑_{n=1}^{N₀} sin(2πnx) / (πn)`. -/
noncomputable def sawtoothSineSum (N₀ : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N₀, Real.sin (2 * Real.pi * (n : ℝ) * x) / (Real.pi * (n : ℝ))

lemma eChar_sub_eChar_neg (y : ℝ) :
    eChar y - eChar (-y) = 2 * Complex.I * (Real.sin (2 * Real.pi * y) : ℂ) := by
  unfold eChar
  have h1 : (2 * Real.pi * Complex.I * (y : ℂ)) = ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : (2 * Real.pi * Complex.I * ((-y : ℝ) : ℂ)) =
      (-((2 * Real.pi * y : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_sin]
  ring

/-- The complex Fourier sum equals the real sine sum. -/
lemma sawtoothFourierSum_eq_real (N₀ : ℕ) (x : ℝ) :
    sawtoothFourierSum N₀ x = (sawtoothSineSum N₀ x : ℂ) := by
  unfold sawtoothFourierSum sawtoothSineSum
  set posSet : Finset ℤ := (Finset.Icc 1 N₀).image (fun n : ℕ => (n : ℤ))
  set negSet : Finset ℤ := (Finset.Icc 1 N₀).image (fun n : ℕ => -(n : ℤ))
  have hdisj : Disjoint posSet negSet := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [posSet, negSet, Finset.mem_image, Finset.mem_Icc] at hz1 hz2
    obtain ⟨a, ⟨ha1, _⟩, rfl⟩ := hz1
    obtain ⟨b, ⟨hb1, _⟩, hab⟩ := hz2
    omega
  have hunion : (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).filter (· ≠ 0) = posSet ∪ negSet := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, posSet, negSet,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · right
        refine ⟨z.natAbs, ⟨by omega, by omega⟩, by omega⟩
      · left
        refine ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨n, ⟨hn1, hn2⟩, rfl⟩ | ⟨n, ⟨hn1, hn2⟩, rfl⟩) <;> omega
  rw [hunion, Finset.sum_union hdisj]
  have hpos : ∑ n ∈ posSet, eChar ((n : ℝ) * x) / (2 * Real.pi * Complex.I * (n : ℂ)) =
      ∑ n ∈ Finset.Icc 1 N₀, eChar ((n : ℝ) * x) / (2 * Real.pi * Complex.I * (n : ℂ)) := by
    rw [Finset.sum_image (fun a _ b _ h => by exact_mod_cast h)]
    simp
  have hneg : ∑ n ∈ negSet, eChar ((n : ℝ) * x) / (2 * Real.pi * Complex.I * (n : ℂ)) =
      ∑ n ∈ Finset.Icc 1 N₀,
        eChar (-((n : ℝ) * x)) / (2 * Real.pi * Complex.I * (-(n : ℂ))) := by
    rw [Finset.sum_image (fun a _ b _ h => by omega)]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [neg_mul]
  rw [hpos, hneg, ← Finset.sum_add_distrib, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn_ne : (n : ℂ) ≠ 0 := by
    have : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    exact_mod_cast (show n ≠ 0 by omega)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI_ne : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hpair : eChar ((n : ℝ) * x) / (2 * Real.pi * Complex.I * (n : ℂ)) +
      eChar (-((n : ℝ) * x)) / (2 * Real.pi * Complex.I * (-(n : ℂ))) =
      (eChar ((n : ℝ) * x) - eChar (-((n : ℝ) * x))) / (2 * Real.pi * Complex.I * (n : ℂ)) := by
    field_simp
    ring
  rw [hpair, eChar_sub_eChar_neg ((n : ℝ) * x)]
  have harg : 2 * Real.pi * ((n : ℝ) * x) = 2 * Real.pi * (n : ℝ) * x := by ring
  rw [harg]
  push_cast
  field_simp

/-- Telescoping identity for the Dirichlet kernel:
`(1 + 2 ∑_{n=1}^N cos(2πnt)) * sin(πt) = sin((2N + 1)πt)`. -/
lemma dirichlet_kernel_mul_sin (N : ℕ) (t : ℝ) :
    (1 + 2 * ∑ n ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (n : ℝ) * t)) *
      Real.sin (Real.pi * t) =
      Real.sin ((2 * (N : ℝ) + 1) * Real.pi * t) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hIcc, Finset.sum_insert hnotmem]
    have hstep : 2 * Real.cos (2 * Real.pi * ((N + 1 : ℕ) : ℝ) * t) * Real.sin (Real.pi * t) =
        Real.sin ((2 * ((N + 1 : ℕ) : ℝ) + 1) * Real.pi * t) -
          Real.sin ((2 * (N : ℝ) + 1) * Real.pi * t) := by
      have hA : (2 * ((N + 1 : ℕ) : ℝ) + 1) * Real.pi * t =
          2 * Real.pi * ((N + 1 : ℕ) : ℝ) * t + Real.pi * t := by push_cast; ring
      have hB : (2 * (N : ℝ) + 1) * Real.pi * t =
          2 * Real.pi * ((N + 1 : ℕ) : ℝ) * t - Real.pi * t := by push_cast; ring
      rw [hA, hB, Real.sin_add, Real.sin_sub]
      ring
    linarith

/-- Remainder function `f_N(u) = (1/2 - u) - ∑_{n=1}^N sin(2πnu) / (πn)`. -/
private noncomputable def sawtoothRem (N : ℕ) (u : ℝ) : ℝ :=
  (1 / 2 - u) - sawtoothSineSum N u

private lemma sawtoothRem_half (N : ℕ) : sawtoothRem N (1 / 2) = 0 := by
  unfold sawtoothRem sawtoothSineSum
  have hsum : ∑ n ∈ Finset.Icc 1 N,
      Real.sin (2 * Real.pi * (n : ℝ) * (1 / 2)) / (Real.pi * (n : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun n _ => ?_
    have harg : 2 * Real.pi * (n : ℝ) * (1 / 2) = (n : ℝ) * Real.pi := by ring
    rw [harg, Real.sin_nat_mul_pi, zero_div]
  linarith

private lemma sawtoothRem_one_sub (N : ℕ) (u : ℝ) :
    sawtoothRem N (1 - u) = -sawtoothRem N u := by
  unfold sawtoothRem sawtoothSineSum
  have hsum : ∑ n ∈ Finset.Icc 1 N,
      Real.sin (2 * Real.pi * (n : ℝ) * (1 - u)) / (Real.pi * (n : ℝ)) =
      -(∑ n ∈ Finset.Icc 1 N, Real.sin (2 * Real.pi * (n : ℝ) * u) / (Real.pi * (n : ℝ))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    have harg : 2 * Real.pi * (n : ℝ) * (1 - u) =
        -(2 * Real.pi * (n : ℝ) * u) + (n : ℕ) * (2 * Real.pi) := by
      ring
    rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_neg, neg_div]
  linarith

private lemma hasDerivAt_sawtoothRem (N : ℕ) (t : ℝ) :
    HasDerivAt (sawtoothRem N)
      (-(1 + 2 * ∑ n ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (n : ℝ) * t))) t := by
  unfold sawtoothRem sawtoothSineSum
  have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) / 2 - x) (-1) t := by
    exact ((hasDerivAt_const t ((1 : ℝ) / 2)).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ => ∑ n ∈ Finset.Icc 1 N,
      Real.sin (2 * Real.pi * (n : ℝ) * x) / (Real.pi * (n : ℝ)))
      (∑ n ∈ Finset.Icc 1 N, 2 * Real.cos (2 * Real.pi * (n : ℝ) * t)) t := by
    refine HasDerivAt.fun_sum fun n hn => ?_
    have hn_ne : (n : ℝ) ≠ 0 := by
      have : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      exact_mod_cast (show n ≠ 0 by omega)
    have hlin : HasDerivAt (fun x : ℝ => 2 * Real.pi * (n : ℝ) * x)
        (2 * Real.pi * (n : ℝ)) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * (n : ℝ))
    have hsin : HasDerivAt (fun x : ℝ => Real.sin (2 * Real.pi * (n : ℝ) * x))
        (Real.cos (2 * Real.pi * (n : ℝ) * t) * (2 * Real.pi * (n : ℝ))) t :=
      (Real.hasDerivAt_sin _).comp t hlin
    have hdiv := hsin.div_const (Real.pi * (n : ℝ))
    refine hdiv.congr_deriv ?_
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  refine (h1.fun_sub h2).congr_deriv ?_
  rw [Finset.mul_sum]
  ring

/-- Decay bound `|sawtoothRem N u| ≤ 1 / (2 * N * u)` for `0 < u ≤ 1/2` and `1 ≤ N`. -/
private lemma abs_sawtoothRem_le_inv {N : ℕ} (hN : 1 ≤ N) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1 / 2) :
    |sawtoothRem N u| ≤ 1 / (2 * (N : ℝ) * u) := by
  set M : ℝ := 2 * (N : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsin_pos : ∀ t ∈ Set.uIcc u (1 / 2), 0 < Real.sin (Real.pi * t) := by
    intro t ht
    rw [Set.uIcc_of_le hu1] at ht
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact mul_pos hpi_pos (lt_of_lt_of_le hu0 ht.1)
    · nlinarith [ht.2]
  -- Integral representation: `sawtoothRem N u = ∫ t in u..(1/2), sin(Mπt) / sin(πt)`.
  have hrep : sawtoothRem N u =
      ∫ t in u..(1 / 2 : ℝ), Real.sin (M * Real.pi * t) / Real.sin (Real.pi * t) := by
    have hder : ∀ t ∈ Set.uIcc u (1 / 2),
        HasDerivAt (fun x => -sawtoothRem N x)
          (Real.sin (M * Real.pi * t) / Real.sin (Real.pi * t)) t := by
      intro t ht
      refine (hasDerivAt_sawtoothRem N t).fun_neg.congr_deriv ?_
      have hne : Real.sin (Real.pi * t) ≠ 0 := (hsin_pos t ht).ne'
      rw [neg_neg, eq_div_iff hne]
      exact dirichlet_kernel_mul_sin N t
    have hcont : ContinuousOn
        (fun t => Real.sin (M * Real.pi * t) / Real.sin (Real.pi * t)) (Set.uIcc u (1 / 2)) := by
      refine ContinuousOn.div ?_ ?_ (fun t ht => (hsin_pos t ht).ne')
      · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
      · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable)
    rw [sawtoothRem_half N] at hint
    linarith
  -- Integration by parts with `U t = (sin(πt))⁻¹` and `V t = -cos(Mπt) / (Mπ)`.
  let U : ℝ → ℝ := fun t => (Real.sin (Real.pi * t))⁻¹
  let U' : ℝ → ℝ := fun t => -(Real.pi * Real.cos (Real.pi * t)) / (Real.sin (Real.pi * t)) ^ 2
  let V : ℝ → ℝ := fun t => -Real.cos (M * Real.pi * t) / (M * Real.pi)
  let V' : ℝ → ℝ := fun t => Real.sin (M * Real.pi * t)
  have hU : ∀ t ∈ Set.uIcc u (1 / 2), HasDerivAt U (U' t) t := by
    intro t ht
    have hlin : HasDerivAt (fun x => Real.pi * x) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    have hsin : HasDerivAt (fun x => Real.sin (Real.pi * x))
        (Real.cos (Real.pi * t) * Real.pi) t :=
      (Real.hasDerivAt_sin _).comp t hlin
    exact (hsin.inv (hsin_pos t ht).ne').congr_deriv (by dsimp only [U']; ring)
  have hV : ∀ t ∈ Set.uIcc u (1 / 2), HasDerivAt V (V' t) t := by
    intro t _
    have hlin : HasDerivAt (fun x => M * Real.pi * x) (M * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (M * Real.pi)
    have hcos : HasDerivAt (fun x => -Real.cos (M * Real.pi * x) / (M * Real.pi))
        (-(-Real.sin (M * Real.pi * t) * (M * Real.pi)) / (M * Real.pi)) t :=
      ((Real.hasDerivAt_cos _).comp t hlin).fun_neg.div_const (M * Real.pi)
    refine hcos.congr_deriv ?_
    dsimp only [V']
    have hne : M * Real.pi ≠ 0 := by positivity
    field_simp
  have hU'_cont : ContinuousOn U' (Set.uIcc u (1 / 2)) := by
    refine ContinuousOn.div ?_ ?_ (fun t ht => pow_ne_zero 2 (hsin_pos t ht).ne')
    · exact ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).const_mul
        Real.pi).neg.continuousOn
    · exact ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).continuousOn
  have hV'_cont : ContinuousOn V' (Set.uIcc u (1 / 2)) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hU hV
    hU'_cont.intervalIntegrable hV'_cont.intervalIntegrable
  have hrep2 : sawtoothRem N u =
      U (1 / 2) * V (1 / 2) - U u * V u - ∫ t in u..(1 / 2 : ℝ), U' t * V t := by
    rw [hrep, ← hibp]
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only [U, V']
    ring
  have hsin_u_pos : 0 < Real.sin (Real.pi * u) := hsin_pos u (Set.left_mem_uIcc)
  have hsin_u_le1 : Real.sin (Real.pi * u) ≤ 1 := Real.sin_le_one _
  have hMpi_pos : 0 < M * Real.pi := by positivity
  -- Bound the boundary terms.
  have hbd1 : |U (1 / 2) * V (1 / 2)| ≤ 1 / (M * Real.pi * Real.sin (Real.pi * u)) := by
    dsimp only [U, V]
    have hsin_half : Real.sin (Real.pi * (1 / 2)) = 1 := by
      rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    rw [hsin_half, inv_one, one_mul, abs_div, abs_neg, abs_of_pos hMpi_pos]
    calc |Real.cos (M * Real.pi * (1 / 2))| / (M * Real.pi)
        ≤ 1 / (M * Real.pi) := div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hMpi_pos.le
      _ ≤ 1 / (M * Real.pi * Real.sin (Real.pi * u)) := by
          rw [div_le_div_iff₀ hMpi_pos (mul_pos hMpi_pos hsin_u_pos)]
          nlinarith
  have hbd2 : |U u * V u| ≤ 1 / (M * Real.pi * Real.sin (Real.pi * u)) := by
    dsimp only [U, V]
    rw [abs_mul, abs_inv, abs_of_pos hsin_u_pos, abs_div, abs_neg, abs_of_pos hMpi_pos]
    calc (Real.sin (Real.pi * u))⁻¹ * (|Real.cos (M * Real.pi * u)| / (M * Real.pi))
        ≤ (Real.sin (Real.pi * u))⁻¹ * (1 / (M * Real.pi)) := by
          gcongr
          exact Real.abs_cos_le_one _
      _ = 1 / (M * Real.pi * Real.sin (Real.pi * u)) := by field_simp
  -- Bound the integral term using `U' t ≤ 0` on `[u, 1/2]`.
  have hU'_nonpos : ∀ t ∈ Set.Icc u (1 / 2), U' t ≤ 0 := by
    intro t ht
    dsimp only [U']
    have hcos : 0 ≤ Real.cos (Real.pi * t) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    have hnum : 0 ≤ Real.pi * Real.cos (Real.pi * t) := mul_nonneg hpi_pos.le hcos
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) (sq_nonneg _)
  have hint_bound : |∫ t in u..(1 / 2 : ℝ), U' t * V t| ≤
      1 / (M * Real.pi * Real.sin (Real.pi * u)) := by
    have hV_cont : ContinuousOn V (Set.uIcc u (1 / 2)) :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).neg.div_const _).continuousOn
    have hnorm : |∫ t in u..(1 / 2 : ℝ), U' t * V t| ≤
        ∫ t in u..(1 / 2 : ℝ), |U' t * V t| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := fun t => U' t * V t) hu1
    have hmono : ∫ t in u..(1 / 2 : ℝ), |U' t * V t| ≤
        ∫ t in u..(1 / 2 : ℝ), (1 / (M * Real.pi)) * (-U' t) := by
      refine intervalIntegral.integral_mono_on hu1
        (hU'_cont.mul hV_cont).abs.intervalIntegrable
        (hU'_cont.neg.const_mul _).intervalIntegrable fun t ht => ?_
      rw [abs_mul, abs_of_nonpos (hU'_nonpos t ht)]
      have hVt : |V t| ≤ 1 / (M * Real.pi) := by
        dsimp only [V]
        rw [abs_div, abs_neg, abs_of_pos hMpi_pos]
        exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hMpi_pos.le
      have hnegU' : 0 ≤ -U' t := neg_nonneg.mpr (hU'_nonpos t ht)
      nlinarith
    have heval : ∫ t in u..(1 / 2 : ℝ), (1 / (M * Real.pi)) * (-U' t) =
        (1 / (M * Real.pi)) * (U u - U (1 / 2)) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hU hU'_cont.intervalIntegrable
      rw [hftc]
      ring
    have hU_half_pos : 0 ≤ U (1 / 2) := by
      dsimp only [U]
      rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      norm_num
    calc |∫ t in u..(1 / 2 : ℝ), U' t * V t|
        ≤ ∫ t in u..(1 / 2 : ℝ), |U' t * V t| := hnorm
      _ ≤ ∫ t in u..(1 / 2 : ℝ), (1 / (M * Real.pi)) * (-U' t) := hmono
      _ = (1 / (M * Real.pi)) * (U u - U (1 / 2)) := heval
      _ ≤ (1 / (M * Real.pi)) * U u := by
          gcongr; linarith
      _ = 1 / (M * Real.pi * Real.sin (Real.pi * u)) := by
          dsimp only [U]; field_simp
  -- Combine with `sin(πu) ≥ 2u` and `M ≥ 2N`, `π > 3`.
  have hrem_le : |sawtoothRem N u| ≤ 3 / (M * Real.pi * Real.sin (Real.pi * u)) := by
    rw [hrep2]
    have htri : |U (1 / 2) * V (1 / 2) - U u * V u - ∫ t in u..(1 / 2 : ℝ), U' t * V t| ≤
        |U (1 / 2) * V (1 / 2)| + |U u * V u| + |∫ t in u..(1 / 2 : ℝ), U' t * V t| := by
      linarith [abs_sub (U (1 / 2) * V (1 / 2) - U u * V u) (∫ t in u..(1 / 2 : ℝ), U' t * V t),
        abs_sub (U (1 / 2) * V (1 / 2)) (U u * V u)]
    have hsum3 : 1 / (M * Real.pi * Real.sin (Real.pi * u)) +
        1 / (M * Real.pi * Real.sin (Real.pi * u)) +
        1 / (M * Real.pi * Real.sin (Real.pi * u)) =
        3 / (M * Real.pi * Real.sin (Real.pi * u)) := by ring
    linarith
  have hsin_ge : 2 * u ≤ Real.sin (Real.pi * u) := by
    have h := Real.mul_le_sin (x := Real.pi * u) (by positivity) (by nlinarith)
    have heq : 2 / Real.pi * (Real.pi * u) = 2 * u := by field_simp
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  calc |sawtoothRem N u|
      ≤ 3 / (M * Real.pi * Real.sin (Real.pi * u)) := hrem_le
    _ ≤ 3 / (M * Real.pi * (2 * u)) := by
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
    _ ≤ 1 / (2 * (N : ℝ) * u) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        dsimp only [M]
        have hMpi : 6 * (N : ℝ) ≤ (2 * (N : ℝ) + 1) * Real.pi := by nlinarith
        nlinarith

/-- Uniform bound `|sawtoothRem N u| ≤ 3/2` for `0 < u ≤ 1/2` and `1 ≤ N`. -/
private lemma abs_sawtoothRem_le_three_halves {N : ℕ} (hN : 1 ≤ N) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1 / 2) :
    |sawtoothRem N u| ≤ 3 / 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  by_cases hsmall : u ≤ 1 / (2 * (N : ℝ))
  · unfold sawtoothRem sawtoothSineSum
    have h1 : |1 / 2 - u| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
    have h2 : |∑ n ∈ Finset.Icc 1 N,
        Real.sin (2 * Real.pi * (n : ℝ) * u) / (Real.pi * (n : ℝ))| ≤ 1 := by
      calc |∑ n ∈ Finset.Icc 1 N,
              Real.sin (2 * Real.pi * (n : ℝ) * u) / (Real.pi * (n : ℝ))|
          ≤ ∑ n ∈ Finset.Icc 1 N,
              |Real.sin (2 * Real.pi * (n : ℝ) * u) / (Real.pi * (n : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Finset.Icc 1 N, (2 * u) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn_pos : (0 : ℝ) < (n : ℝ) := by
              have : 1 ≤ n := (Finset.mem_Icc.mp hn).1
              exact_mod_cast (show 0 < n by omega)
            have hden : 0 < Real.pi * (n : ℝ) := mul_pos Real.pi_pos hn_pos
            rw [abs_div, abs_of_pos hden]
            calc |Real.sin (2 * Real.pi * (n : ℝ) * u)| / (Real.pi * (n : ℝ))
                ≤ |2 * Real.pi * (n : ℝ) * u| / (Real.pi * (n : ℝ)) :=
                  div_le_div_of_nonneg_right Real.abs_sin_le_abs hden.le
              _ = (2 * Real.pi * (n : ℝ) * u) / (Real.pi * (n : ℝ)) := by
                  rw [abs_of_pos (by positivity)]
              _ = 2 * u := by field_simp
        _ = (N : ℝ) * (2 * u) := by simp [Nat.card_Icc]
        _ ≤ 1 := by
            have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ))).mp hsmall
            linarith
    linarith [abs_sub (1 / 2 - u) (∑ n ∈ Finset.Icc 1 N,
      Real.sin (2 * Real.pi * (n : ℝ) * u) / (Real.pi * (n : ℝ)))]
  · push Not at hsmall
    have hinv := abs_sawtoothRem_le_inv hN hu0 hu1
    have hprod : 1 < 2 * (N : ℝ) * u := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ))).mp hsmall
      linarith
    have hle1 : 1 / (2 * (N : ℝ) * u) ≤ 1 := (div_le_one (by linarith)).mpr hprod.le
    linarith

/-- **Truncated Fourier expansion of the sawtooth function** (Eq. (3.7) / Iwaniec–Kowalski (4.18)):
for all `1 ≤ N₀` and `x : ℝ`,
`‖(1/2 - {x}) - ∑_{0 < |n| ≤ N₀} e(nx) / (2πin)‖ ≤ 2 / (1 + N₀ * dist(x, ℤ))`. -/
theorem sawtooth_fourier_bound {N₀ : ℕ} (hN : 1 ≤ N₀) (x : ℝ) :
    ‖((1 / 2 - Int.fract x : ℝ) : ℂ) - sawtoothFourierSum N₀ x‖ ≤
      2 / (1 + (N₀ : ℝ) * distZ x) := by
  rw [sawtoothFourierSum_eq_real, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  -- Reduce to `u = Int.fract x ∈ [0, 1)` by `ℤ`-periodicity of `sawtoothSineSum`.
  set u : ℝ := Int.fract x
  have hu0 : 0 ≤ u := Int.fract_nonneg x
  have hu1 : u < 1 := Int.fract_lt_one x
  have hper : sawtoothSineSum N₀ x = sawtoothSineSum N₀ u := by
    unfold sawtoothSineSum
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 1
    have hx_eq : x = u + (⌊x⌋ : ℝ) := (Int.fract_add_floor x).symm
    rw [hx_eq, mul_add]
    have harg : 2 * Real.pi * (n : ℝ) * (⌊x⌋ : ℝ) = ((n * ⌊x⌋ : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [harg, Real.sin_add_int_mul_two_pi]
  have hdist : distZ x = min u (1 - u) := rfl
  rw [hper, hdist]
  change |sawtoothRem N₀ u| ≤ 2 / (1 + (N₀ : ℝ) * min u (1 - u))
  have hden_pos : 0 < 1 + (N₀ : ℝ) * min u (1 - u) := by
    have : 0 ≤ min u (1 - u) := le_min hu0 (by linarith)
    positivity
  rw [le_div_iff₀ hden_pos]
  rcases eq_or_lt_of_le hu0 with hu_zero | hu_pos
  · rw [← hu_zero]
    have hrem0 : sawtoothRem N₀ 0 = 1 / 2 := by
      unfold sawtoothRem sawtoothSineSum; simp
    rw [hrem0]
    norm_num
  · rcases le_or_gt u (1 / 2) with hle | hgt
    · have hmin : min u (1 - u) = u := min_eq_left (by linarith)
      rw [hmin]
      have h1 := abs_sawtoothRem_le_three_halves hN hu_pos hle
      have h2 := abs_sawtoothRem_le_inv hN hu_pos hle
      have hN_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (show 0 < N₀ by omega)
      have h3 : (N₀ : ℝ) * u * |sawtoothRem N₀ u| ≤ 1 / 2 := by
        have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (N₀ : ℝ) * u)
        have hsimp : (N₀ : ℝ) * u * (1 / (2 * (N₀ : ℝ) * u)) = 1 / 2 := by field_simp
        linarith
      nlinarith
    · have hmin : min u (1 - u) = 1 - u := min_eq_right (by linarith)
      rw [hmin, ← neg_neg (sawtoothRem N₀ u), abs_neg, ← sawtoothRem_one_sub N₀ u]
      have hv0 : 0 < 1 - u := by linarith
      have hv1 : 1 - u ≤ 1 / 2 := by linarith
      have h1 := abs_sawtoothRem_le_three_halves hN hv0 hv1
      have h2 := abs_sawtoothRem_le_inv hN hv0 hv1
      have hN_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (show 0 < N₀ by omega)
      have h3 : (N₀ : ℝ) * (1 - u) * |sawtoothRem N₀ (1 - u)| ≤ 1 / 2 := by
        have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (N₀ : ℝ) * (1 - u))
        have hsimp : (N₀ : ℝ) * (1 - u) * (1 / (2 * (N₀ : ℝ) * (1 - u))) = 1 / 2 := by field_simp
        linarith
      nlinarith

/-- Split form of Eq. (3.7): for any `1 ≤ N₀` and `0 < η`, the remainder is at most
`2 * 1_{distZ x ≤ η} + 2 / (N₀ * η)`. -/
theorem sawtooth_fourier_bound_split {N₀ : ℕ} (hN : 1 ≤ N₀) {η : ℝ} (hη : 0 < η) (x : ℝ) :
    ‖((1 / 2 - Int.fract x : ℝ) : ℂ) - sawtoothFourierSum N₀ x‖ ≤
      2 * (if distZ x ≤ η then (1 : ℝ) else 0) + 2 / ((N₀ : ℝ) * η) := by
  have hbase := sawtooth_fourier_bound hN x
  have hN_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (show 0 < N₀ by omega)
  have hdist_nn : 0 ≤ distZ x := distZ_nonneg x
  by_cases hle : distZ x ≤ η
  · rw [if_pos hle, mul_one]
    have h1 : 2 / (1 + (N₀ : ℝ) * distZ x) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h2 : 0 ≤ 2 / ((N₀ : ℝ) * η) := by positivity
    linarith
  · rw [if_neg hle, mul_zero, zero_add]
    push Not at hle
    have h1 : (N₀ : ℝ) * η ≤ 1 + (N₀ : ℝ) * distZ x := by nlinarith
    exact le_trans hbase (div_le_div_of_nonneg_left (by norm_num) (by positivity) h1)

/-- Uniform `O(1)` bound on the truncated Fourier sum: `‖sawtoothFourierSum N₀ x‖ ≤ 5 / 2`. -/
theorem norm_sawtoothFourierSum_le {N₀ : ℕ} (hN : 1 ≤ N₀) (x : ℝ) :
    ‖sawtoothFourierSum N₀ x‖ ≤ 5 / 2 := by
  have herr := sawtooth_fourier_bound hN x
  have h1 : 2 / (1 + (N₀ : ℝ) * distZ x) ≤ 2 := by
    have hdist_nn : 0 ≤ distZ x := distZ_nonneg x
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h2 : ‖((1 / 2 - Int.fract x : ℝ) : ℂ)‖ ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    have := Int.fract_nonneg x
    have := Int.fract_lt_one x
    constructor <;> linarith
  have htri : ‖sawtoothFourierSum N₀ x‖ ≤
      ‖((1 / 2 - Int.fract x : ℝ) : ℂ)‖ +
        ‖((1 / 2 - Int.fract x : ℝ) : ℂ) - sawtoothFourierSum N₀ x‖ := by
    have heq : sawtoothFourierSum N₀ x =
        ((1 / 2 - Int.fract x : ℝ) : ℂ) -
          (((1 / 2 - Int.fract x : ℝ) : ℂ) - sawtoothFourierSum N₀ x) := by ring
    calc ‖sawtoothFourierSum N₀ x‖
        = ‖((1 / 2 - Int.fract x : ℝ) : ℂ) -
            (((1 / 2 - Int.fract x : ℝ) : ℂ) - sawtoothFourierSum N₀ x)‖ := by rw [← heq]
      _ ≤ _ := norm_sub_le _ _
  linarith

/-! ## Part 2: Explicit `C^3` `ℤ`-Periodic Bump Cutoff -/

/-- Degree-7 Hermite spline `p(u) = 35u^4 - 84u^5 + 70u^6 - 20u^7` and its first 3 derivatives. -/
def hermiteP0 (u : ℝ) : ℝ := 35 * u ^ 4 - 84 * u ^ 5 + 70 * u ^ 6 - 20 * u ^ 7
def hermiteP1 (u : ℝ) : ℝ := 140 * u ^ 3 - 420 * u ^ 4 + 420 * u ^ 5 - 140 * u ^ 6
def hermiteP2 (u : ℝ) : ℝ := 420 * u ^ 2 - 1680 * u ^ 3 + 2100 * u ^ 4 - 840 * u ^ 5
def hermiteP3 (u : ℝ) : ℝ := 840 * u - 5040 * u ^ 2 + 8400 * u ^ 3 - 4200 * u ^ 4

/-- Smooth `C^3` ramp equal to `0` on `(-∞, 0]` and `1` on `[1, ∞)`. -/
noncomputable def hermiteRamp (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 then hermiteP0 u else 1

noncomputable def hermiteRamp1 (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 then hermiteP1 u else 0

noncomputable def hermiteRamp2 (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 then hermiteP2 u else 0

noncomputable def hermiteRamp3 (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if u ≤ 1 then hermiteP3 u else 0

private lemma hasDerivAt_piecewise_01 {p p' : ℝ → ℝ} {c0 c1 : ℝ}
    (hp : ∀ u, HasDerivAt p (p' u) u)
    (hp0 : p 0 = c0) (hp1 : p 1 = c1)
    (hp'0 : p' 0 = 0) (hp'1 : p' 1 = 0) (u : ℝ) :
    HasDerivAt (fun x => if x ≤ 0 then c0 else if x ≤ 1 then p x else c1)
      (if u ≤ 0 then 0 else if u ≤ 1 then p' u else 0) u := by
  let f : ℝ → ℝ := fun x => if x ≤ 0 then c0 else if x ≤ 1 then p x else c1
  change HasDerivAt f _ u
  by_cases hu0 : u < 0
  · rw [if_pos hu0.le]
    have heq : f =ᶠ[nhds u] fun _ => c0 := by
      filter_upwards [Iio_mem_nhds hu0] with x hx
      simp only [f, if_pos (le_of_lt (Set.mem_Iio.mp hx))]
    exact (hasDerivAt_const u c0).congr_of_eventuallyEq heq
  · push Not at hu0
    rcases eq_or_lt_of_le hu0 with rfl | hu0'
    · rw [if_pos le_rfl]
      have hleft : HasDerivWithinAt f 0 (Set.Iic 0) 0 := by
        refine (hasDerivAt_const (0 : ℝ) c0).hasDerivWithinAt.congr ?_ ?_
        · intro x hx; simp only [f, if_pos (Set.mem_Iic.mp hx)]
        · simp only [f, if_pos le_rfl]
      have hright : HasDerivWithinAt f 0 (Set.Icc 0 1) 0 := by
        have h := (hp 0).hasDerivWithinAt (s := Set.Icc 0 1)
        rw [hp'0] at h
        refine h.congr ?_ ?_
        · intro x hx
          simp only [f]
          rcases eq_or_lt_of_le hx.1 with rfl | hxpos
          · simp [hp0]
          · rw [if_neg (not_le.mpr hxpos), if_pos hx.2]
        · simp only [f, if_pos le_rfl, hp0]
      have hunion : HasDerivWithinAt f 0 (Set.Iic 0 ∪ Set.Icc 0 1) 0 := hleft.union hright
      have hmem : Set.Iic (0 : ℝ) ∪ Set.Icc 0 1 ∈ nhds (0 : ℝ) := by
        refine Filter.mem_of_superset (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)) fun x hx => ?_
        rcases le_or_gt x 0 with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h.le, hx.le⟩
      exact hunion.hasDerivAt hmem
    · by_cases hu1 : u < 1
      · rw [if_neg (not_le.mpr hu0'), if_pos hu1.le]
        have heq : f =ᶠ[nhds u] p := by
          filter_upwards [Ioo_mem_nhds hu0' hu1] with x hx
          simp only [f, if_neg (not_le.mpr hx.1), if_pos hx.2.le]
        exact (hp u).congr_of_eventuallyEq heq
      · push Not at hu1
        rcases eq_or_lt_of_le hu1 with rfl | hu1'
        · rw [if_neg (by norm_num), if_pos le_rfl, hp'1]
          have hleft : HasDerivWithinAt f 0 (Set.Icc 0 1) 1 := by
            have h := (hp 1).hasDerivWithinAt (s := Set.Icc 0 1)
            rw [hp'1] at h
            refine h.congr ?_ ?_
            · intro x hx
              simp only [f]
              rcases eq_or_lt_of_le hx.1 with rfl | hxpos
              · simp [hp0]
              · rw [if_neg (not_le.mpr hxpos), if_pos hx.2]
            · simp only [f, if_neg (by norm_num : ¬((1 : ℝ) ≤ 0)), if_pos le_rfl]
          have hright : HasDerivWithinAt f 0 (Set.Ici 1) 1 := by
            refine (hasDerivAt_const (1 : ℝ) c1).hasDerivWithinAt.congr ?_ ?_
            · intro x hx
              simp only [f]
              rw [if_neg (by linarith [Set.mem_Ici.mp hx])]
              rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hxgt
              · simp [hp1]
              · rw [if_neg (not_le.mpr hxgt)]
            · simp only [f, if_neg (by norm_num : ¬((1 : ℝ) ≤ 0)), if_pos le_rfl, hp1]
          have hunion := hleft.union hright
          have hmem : Set.Icc (0 : ℝ) 1 ∪ Set.Ici 1 ∈ nhds (1 : ℝ) := by
            refine Filter.mem_of_superset (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)) fun x hx => ?_
            rcases le_or_gt x 1 with h | h
            · exact Or.inl ⟨hx.le, h⟩
            · exact Or.inr h.le
          exact hunion.hasDerivAt hmem
        · rw [if_neg (not_le.mpr hu0'), if_neg (not_le.mpr hu1')]
          have heq : f =ᶠ[nhds u] fun _ => c1 := by
            filter_upwards [Ioi_mem_nhds hu1'] with x hx
            have hx1 : 1 < x := Set.mem_Ioi.mp hx
            simp only [f, if_neg (show ¬(x ≤ 0) by linarith), if_neg (not_le.mpr hx1)]
          exact (hasDerivAt_const u c1).congr_of_eventuallyEq heq

private lemma hasDerivAt_hermiteP0 (u : ℝ) : HasDerivAt hermiteP0 (hermiteP1 u) u := by
  unfold hermiteP0 hermiteP1
  have h4 := (hasDerivAt_pow 4 u).const_mul (35 : ℝ)
  have h5 := (hasDerivAt_pow 5 u).const_mul (84 : ℝ)
  have h6 := (hasDerivAt_pow 6 u).const_mul (70 : ℝ)
  have h7 := (hasDerivAt_pow 7 u).const_mul (20 : ℝ)
  exact (((h4.fun_sub h5).fun_add h6).fun_sub h7).congr_deriv (by ring)

private lemma hasDerivAt_hermiteP1 (u : ℝ) : HasDerivAt hermiteP1 (hermiteP2 u) u := by
  unfold hermiteP1 hermiteP2
  have h3 := (hasDerivAt_pow 3 u).const_mul (140 : ℝ)
  have h4 := (hasDerivAt_pow 4 u).const_mul (420 : ℝ)
  have h5 := (hasDerivAt_pow 5 u).const_mul (420 : ℝ)
  have h6 := (hasDerivAt_pow 6 u).const_mul (140 : ℝ)
  exact (((h3.fun_sub h4).fun_add h5).fun_sub h6).congr_deriv (by ring)

private lemma hasDerivAt_hermiteP2 (u : ℝ) : HasDerivAt hermiteP2 (hermiteP3 u) u := by
  unfold hermiteP2 hermiteP3
  have h2 := (hasDerivAt_pow 2 u).const_mul (420 : ℝ)
  have h3 := (hasDerivAt_pow 3 u).const_mul (1680 : ℝ)
  have h4 := (hasDerivAt_pow 4 u).const_mul (2100 : ℝ)
  have h5 := (hasDerivAt_pow 5 u).const_mul (840 : ℝ)
  exact (((h2.fun_sub h3).fun_add h4).fun_sub h5).congr_deriv (by ring)

private lemma hasDerivAt_hermiteRamp (u : ℝ) : HasDerivAt hermiteRamp (hermiteRamp1 u) u :=
  hasDerivAt_piecewise_01 hasDerivAt_hermiteP0
    (by norm_num [hermiteP0]) (by norm_num [hermiteP0])
    (by norm_num [hermiteP1]) (by norm_num [hermiteP1]) u

private lemma hasDerivAt_hermiteRamp1 (u : ℝ) : HasDerivAt hermiteRamp1 (hermiteRamp2 u) u :=
  hasDerivAt_piecewise_01 hasDerivAt_hermiteP1
    (by norm_num [hermiteP1]) (by norm_num [hermiteP1])
    (by norm_num [hermiteP2]) (by norm_num [hermiteP2]) u

private lemma hasDerivAt_hermiteRamp2 (u : ℝ) : HasDerivAt hermiteRamp2 (hermiteRamp3 u) u :=
  hasDerivAt_piecewise_01 hasDerivAt_hermiteP2
    (by norm_num [hermiteP2]) (by norm_num [hermiteP2])
    (by norm_num [hermiteP3]) (by norm_num [hermiteP3]) u

private lemma continuous_hermiteRamp3 : Continuous hermiteRamp3 := by
  have hp3_cont : Continuous hermiteP3 := by
    unfold hermiteP3; fun_prop
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu0 : u < 0
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds hu0] with x hx
    simp [hermiteRamp3, le_of_lt (Set.mem_Iio.mp hx)]
  · push Not at hu0
    rcases eq_or_lt_of_le hu0 with rfl | hu0'
    · have hl : ContinuousWithinAt hermiteRamp3 (Set.Iic 0) 0 := by
        refine (continuousWithinAt_const (b := (0 : ℝ))).congr ?_ (by simp [hermiteRamp3])
        intro x hx; simp [hermiteRamp3, Set.mem_Iic.mp hx]
      have hr : ContinuousWithinAt hermiteRamp3 (Set.Icc 0 1) 0 := by
        refine hp3_cont.continuousWithinAt.congr ?_ (by norm_num [hermiteRamp3, hermiteP3])
        intro x hx
        rcases eq_or_lt_of_le hx.1 with rfl | hxp
        · norm_num [hermiteRamp3, hermiteP3]
        · simp [hermiteRamp3, not_le.mpr hxp, hx.2]
      have hmem : Set.Iic (0 : ℝ) ∪ Set.Icc 0 1 ∈ nhds (0 : ℝ) := by
        refine Filter.mem_of_superset (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)) fun x hx => ?_
        rcases le_or_gt x 0 with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h.le, hx.le⟩
      exact (hl.union hr).continuousAt hmem
    · by_cases hu1 : u < 1
      · refine hp3_cont.continuousAt.congr ?_
        filter_upwards [Ioo_mem_nhds hu0' hu1] with x hx
        simp [hermiteRamp3, not_le.mpr hx.1, hx.2.le]
      · push Not at hu1
        rcases eq_or_lt_of_le hu1 with rfl | hu1'
        · have hl : ContinuousWithinAt hermiteRamp3 (Set.Icc 0 1) 1 := by
            refine hp3_cont.continuousWithinAt.congr ?_
              (by norm_num [hermiteRamp3, hermiteP3])
            intro x hx
            rcases eq_or_lt_of_le hx.1 with rfl | hxp
            · norm_num [hermiteRamp3, hermiteP3]
            · simp [hermiteRamp3, not_le.mpr hxp, hx.2]
          have hr : ContinuousWithinAt hermiteRamp3 (Set.Ici 1) 1 := by
            refine (continuousWithinAt_const (b := (0 : ℝ))).congr ?_
              (by norm_num [hermiteRamp3, hermiteP3])
            intro x hx
            rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hxg
            · norm_num [hermiteRamp3, hermiteP3]
            · simp [hermiteRamp3, show ¬(x ≤ 0) by linarith, not_le.mpr hxg]
          have hmem : Set.Icc (0 : ℝ) 1 ∪ Set.Ici 1 ∈ nhds (1 : ℝ) := by
            refine Filter.mem_of_superset (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)) fun x hx => ?_
            rcases le_or_gt x 1 with h | h
            · exact Or.inl ⟨hx.le, h⟩
            · exact Or.inr h.le
          exact (hl.union hr).continuousAt hmem
        · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          filter_upwards [Ioi_mem_nhds hu1'] with x hx
          have hx1 : 1 < x := Set.mem_Ioi.mp hx
          simp [hermiteRamp3, show ¬(x ≤ 0) by linarith, not_le.mpr hx1]

lemma deriv_hermiteRamp : deriv hermiteRamp = hermiteRamp1 :=
  funext fun u => (hasDerivAt_hermiteRamp u).deriv

lemma deriv_hermiteRamp1 : deriv hermiteRamp1 = hermiteRamp2 :=
  funext fun u => (hasDerivAt_hermiteRamp1 u).deriv

lemma deriv_hermiteRamp2 : deriv hermiteRamp2 = hermiteRamp3 :=
  funext fun u => (hasDerivAt_hermiteRamp2 u).deriv

lemma contDiff_hermiteRamp : ContDiff ℝ 3 hermiteRamp := by
  have hc3 : ContDiff ℝ 0 hermiteRamp3 := contDiff_zero.mpr continuous_hermiteRamp3
  have hc2 : ContDiff ℝ 1 hermiteRamp2 := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨fun u => (hasDerivAt_hermiteRamp2 u).differentiableAt, by simp,
      by rw [deriv_hermiteRamp2]; exact hc3⟩
  have hc1 : ContDiff ℝ 2 hermiteRamp1 := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨fun u => (hasDerivAt_hermiteRamp1 u).differentiableAt, by simp,
      by rw [deriv_hermiteRamp1]; exact hc2⟩
  rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨fun u => (hasDerivAt_hermiteRamp u).differentiableAt, by simp,
    by rw [deriv_hermiteRamp]; exact hc1⟩

lemma hermiteRamp_nonneg (u : ℝ) : 0 ≤ hermiteRamp u := by
  unfold hermiteRamp
  split_ifs with h1 h2
  · rfl
  · push Not at h1
    have hp0_nonneg : 0 ≤ hermiteP0 u := by
      have hmono : MonotoneOn hermiteP0 (Set.Icc 0 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        · exact (by unfold hermiteP0; fun_prop : Continuous hermiteP0).continuousOn
        · exact fun x _ => (hasDerivAt_hermiteP0 x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [(hasDerivAt_hermiteP0 x).deriv]
          have hfac1 : hermiteP1 x = 140 * x ^ 3 * (1 - x) ^ 3 := by unfold hermiteP1; ring
          rw [hfac1, interior_Icc] at *
          have hx0 : 0 ≤ x := hx.1.le
          have hx1 : 0 ≤ 1 - x := by linarith [hx.2]
          positivity
      have h0 : hermiteP0 0 = 0 := by norm_num [hermiteP0]
      rw [← h0]
      exact hmono ⟨le_rfl, zero_le_one⟩ ⟨h1.le, h2⟩ h1.le
    exact hp0_nonneg
  · exact zero_le_one

lemma hermiteRamp_le_one (u : ℝ) : hermiteRamp u ≤ 1 := by
  unfold hermiteRamp
  split_ifs with h1 h2
  · exact zero_le_one
  · push Not at h1
    have hmono : MonotoneOn hermiteP0 (Set.Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      · exact (by unfold hermiteP0; fun_prop : Continuous hermiteP0).continuousOn
      · exact fun x _ => (hasDerivAt_hermiteP0 x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [(hasDerivAt_hermiteP0 x).deriv]
        have hfac1 : hermiteP1 x = 140 * x ^ 3 * (1 - x) ^ 3 := by unfold hermiteP1; ring
        rw [hfac1, interior_Icc] at *
        have hx0 : 0 ≤ x := hx.1.le
        have hx1 : 0 ≤ 1 - x := by linarith [hx.2]
        positivity
    have h1eq : hermiteP0 1 = 1 := by norm_num [hermiteP0]
    rw [← h1eq]
    exact hmono ⟨h1.le, h2⟩ ⟨zero_le_one, le_rfl⟩ h2
  · rfl

lemma hermiteRamp_eq_zero_of_le {u : ℝ} (h : u ≤ 0) : hermiteRamp u = 0 := by
  simp [hermiteRamp, h]

lemma hermiteRamp_eq_one_of_ge {u : ℝ} (h : 1 ≤ u) : hermiteRamp u = 1 := by
  unfold hermiteRamp
  rw [if_neg (by linarith)]
  rcases eq_or_lt_of_le h with rfl | hgt
  · norm_num [hermiteP0]
  · rw [if_neg (not_le.mpr hgt)]

lemma abs_iteratedDeriv_hermiteRamp_le {k : ℕ} (hk : k ≤ 3) (u : ℝ) :
    |iteratedDeriv k hermiteRamp u| ≤ 20000 := by
  have hid0 : iteratedDeriv 0 hermiteRamp = hermiteRamp := by ext x; simp
  have hid1 : iteratedDeriv 1 hermiteRamp = hermiteRamp1 := by
    rw [iteratedDeriv_one, deriv_hermiteRamp]
  have hid2 : iteratedDeriv 2 hermiteRamp = hermiteRamp2 := by
    rw [iteratedDeriv_succ, hid1, deriv_hermiteRamp1]
  have hid3 : iteratedDeriv 3 hermiteRamp = hermiteRamp3 := by
    rw [iteratedDeriv_succ, hid2, deriv_hermiteRamp2]
  interval_cases k
  · rw [hid0, abs_of_nonneg (hermiteRamp_nonneg u)]
    linarith [hermiteRamp_le_one u]
  · rw [hid1]
    unfold hermiteRamp1
    split_ifs with h1 h2
    · norm_num
    · push Not at h1
      have hfac1 : hermiteP1 u = 140 * u ^ 3 * (1 - u) ^ 3 := by unfold hermiteP1; ring
      have h1u_nn : 0 ≤ 1 - u := by linarith
      have hu_nn : 0 ≤ u := h1.le
      rw [hfac1, abs_of_nonneg (by positivity)]
      have hu3 : u ^ 3 ≤ 1 := pow_le_one₀ h1.le h2
      have h1u3 : (1 - u) ^ 3 ≤ 1 := pow_le_one₀ h1u_nn (by linarith)
      nlinarith
    · norm_num
  · rw [hid2]
    unfold hermiteRamp2
    split_ifs with h1 h2
    · norm_num
    · push Not at h1
      unfold hermiteP2
      have hp2 : u ^ 2 ≤ 1 := pow_le_one₀ h1.le h2
      have hp3 : u ^ 3 ≤ 1 := pow_le_one₀ h1.le h2
      have hp4 : u ^ 4 ≤ 1 := pow_le_one₀ h1.le h2
      have hp5 : u ^ 5 ≤ 1 := pow_le_one₀ h1.le h2
      have hnn2 : 0 ≤ u ^ 2 := by positivity
      have hnn3 : 0 ≤ u ^ 3 := by positivity
      have hnn4 : 0 ≤ u ^ 4 := by positivity
      have hnn5 : 0 ≤ u ^ 5 := by positivity
      rw [abs_le]; constructor <;> nlinarith
    · norm_num
  · rw [hid3]
    unfold hermiteRamp3
    split_ifs with h1 h2
    · norm_num
    · push Not at h1
      unfold hermiteP3
      have hp2 : u ^ 2 ≤ 1 := pow_le_one₀ h1.le h2
      have hp3 : u ^ 3 ≤ 1 := pow_le_one₀ h1.le h2
      have hp4 : u ^ 4 ≤ 1 := pow_le_one₀ h1.le h2
      have hnn2 : 0 ≤ u ^ 2 := by positivity
      have hnn3 : 0 ≤ u ^ 3 := by positivity
      have hnn4 : 0 ≤ u ^ 4 := by positivity
      rw [abs_le]; constructor <;> nlinarith
    · norm_num

/-- Smooth bump on `[-2η, 2η]` equal to `1` on `[-η, η]`, `0` outside `(-2η, 2η)`. -/
noncomputable def smoothBump (η : ℝ) (x : ℝ) : ℝ :=
  hermiteRamp (η⁻¹ * x + 2) * hermiteRamp ((-η⁻¹) * x + 2)

lemma smoothBump_nonneg (η x : ℝ) : 0 ≤ smoothBump η x :=
  mul_nonneg (hermiteRamp_nonneg _) (hermiteRamp_nonneg _)

lemma smoothBump_le_one (η x : ℝ) : smoothBump η x ≤ 1 := by
  calc smoothBump η x ≤ 1 * 1 :=
        mul_le_mul (hermiteRamp_le_one _) (hermiteRamp_le_one _) (hermiteRamp_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma smoothBump_eq_one {η x : ℝ} (hη : 0 < η) (hx : |x| ≤ η) :
    smoothBump η x = 1 := by
  rw [abs_le] at hx
  unfold smoothBump
  have h1 : 1 ≤ η⁻¹ * x + 2 := by
    have : -1 ≤ η⁻¹ * x := by
      have := mul_le_mul_of_nonneg_left hx.1 (inv_nonneg.mpr hη.le)
      rwa [mul_neg, inv_mul_cancel₀ hη.ne'] at this
    linarith
  have h2 : 1 ≤ (-η⁻¹) * x + 2 := by
    have : -1 ≤ (-η⁻¹) * x := by
      have := mul_le_mul_of_nonneg_left hx.2 (inv_nonneg.mpr hη.le)
      rw [inv_mul_cancel₀ hη.ne'] at this
      linarith
    linarith
  rw [hermiteRamp_eq_one_of_ge h1, hermiteRamp_eq_one_of_ge h2, mul_one]

lemma smoothBump_eq_zero {η x : ℝ} (hη : 0 < η) (hx : 2 * η ≤ |x|) :
    smoothBump η x = 0 := by
  unfold smoothBump
  rcases le_abs.mp hx with hpos | hneg
  · have h2 : (-η⁻¹) * x + 2 ≤ 0 := by
      have := mul_le_mul_of_nonneg_left hpos (inv_nonneg.mpr hη.le)
      have heq : η⁻¹ * (2 * η) = 2 := by field_simp
      linarith
    rw [hermiteRamp_eq_zero_of_le h2, mul_zero]
  · have h1 : η⁻¹ * x + 2 ≤ 0 := by
      have := mul_le_mul_of_nonneg_left (show x ≤ -(2 * η) by linarith) (inv_nonneg.mpr hη.le)
      have heq : η⁻¹ * (-(2 * η)) = -2 := by field_simp
      linarith
    rw [hermiteRamp_eq_zero_of_le h1, zero_mul]

lemma contDiff_smoothBump (η : ℝ) : ContDiff ℝ 3 (smoothBump η) := by
  unfold smoothBump
  have hf : ContDiff ℝ 3 (fun x : ℝ => hermiteRamp (η⁻¹ * x + 2)) :=
    contDiff_hermiteRamp.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hg : ContDiff ℝ 3 (fun x : ℝ => hermiteRamp ((-η⁻¹) * x + 2)) :=
    contDiff_hermiteRamp.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  exact hf.mul hg

/-- Explicit `C^3` bound for `smoothBump η`: `|iteratedDeriv k (smoothBump η) x| ≤ 3.2e9 / η^3`. -/
lemma abs_iteratedDeriv_smoothBump_le {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    {k : ℕ} (hk : k ≤ 3) (x : ℝ) :
    |iteratedDeriv k (smoothBump η) x| ≤ 3200000000 / η ^ 3 := by
  let f : ℝ → ℝ := fun t => hermiteRamp (η⁻¹ * t + 2)
  let g : ℝ → ℝ := fun t => hermiteRamp ((-η⁻¹) * t + 2)
  have hf_cd : ContDiff ℝ 3 f :=
    contDiff_hermiteRamp.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hg_cd : ContDiff ℝ 3 g :=
    contDiff_hermiteRamp.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hcomp_bound : ∀ (c : ℝ) (i : ℕ), i ≤ 3 →
      |iteratedDeriv i (fun t => hermiteRamp (c * t + 2)) x| ≤ |c| ^ i * 20000 := by
    intro c i hi
    have hshift : ContDiff ℝ i (fun t => hermiteRamp (t + 2)) :=
      (contDiff_hermiteRamp.of_le (by exact_mod_cast hi)).comp (contDiff_id.add contDiff_const)
    have h1 := congr_fun (iteratedDeriv_comp_const_mul hshift c) x
    have h2 := congr_fun (iteratedDeriv_comp_add_const i hermiteRamp 2) (c * x)
    rw [h1, h2, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (abs_iteratedDeriv_hermiteRamp_le hi _)
      (pow_nonneg (abs_nonneg c) i)
  have hmul := iteratedDeriv_mul (f := f) (g := g) (n := k) (x := x)
    ((hf_cd.of_le (by exact_mod_cast hk)).contDiffAt)
    ((hg_cd.of_le (by exact_mod_cast hk)).contDiffAt)
  change |iteratedDeriv k (f * g) x| ≤ _
  rw [hmul]
  have hinv_ge1 : 1 ≤ η⁻¹ := (one_le_inv₀ hη).mpr hη1
  have hinv_k : (η⁻¹) ^ k ≤ (η⁻¹) ^ 3 := pow_le_pow_right₀ hinv_ge1 hk
  calc |∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * iteratedDeriv i f x * iteratedDeriv (k - i) g x|
      ≤ ∑ i ∈ Finset.range (k + 1),
          |(k.choose i : ℝ) * iteratedDeriv i f x * iteratedDeriv (k - i) g x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ((η⁻¹) ^ k * 400000000) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [abs_mul, abs_mul, Nat.abs_cast]
        have hf_i := hcomp_bound η⁻¹ i (by omega)
        have hg_i := hcomp_bound (-η⁻¹) (k - i) (by omega)
        rw [abs_of_pos (inv_pos.mpr hη)] at hf_i
        rw [abs_neg, abs_of_pos (inv_pos.mpr hη)] at hg_i
        have hpow_add : (η⁻¹) ^ i * (η⁻¹) ^ (k - i) = (η⁻¹) ^ k := by
          rw [← pow_add, Nat.add_sub_of_le hik]
        have hprod : |iteratedDeriv i f x| * |iteratedDeriv (k - i) g x| ≤
            (η⁻¹) ^ k * 400000000 := by
          calc |iteratedDeriv i f x| * |iteratedDeriv (k - i) g x|
              ≤ ((η⁻¹) ^ i * 20000) * ((η⁻¹) ^ (k - i) * 20000) :=
                mul_le_mul hf_i hg_i (abs_nonneg _) (by positivity)
            _ = ((η⁻¹) ^ i * (η⁻¹) ^ (k - i)) * 400000000 := by ring
            _ = (η⁻¹) ^ k * 400000000 := by rw [hpow_add]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
    _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * ((η⁻¹) ^ k * 400000000) := by
        rw [← Finset.sum_mul]
    _ = (2 : ℝ) ^ k * ((η⁻¹) ^ k * 400000000) := by
        rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (2 : ℝ) ^ 3 * ((η⁻¹) ^ 3 * 400000000) := by
        have h2k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) hk
        gcongr
    _ = 3200000000 / η ^ 3 := by rw [inv_pow]; ring

/-- `ℤ`-periodic `C^3` bump localized to `distZ x ≤ 2η`, equal to `1` on `distZ x ≤ η`
(valid for `0 < η ≤ 1/5`). -/
noncomputable def periodicBump (η : ℝ) (x : ℝ) : ℝ :=
  smoothBump η (x - round x)

lemma periodicBump_nonneg (η x : ℝ) : 0 ≤ periodicBump η x :=
  smoothBump_nonneg η _

lemma periodicBump_le_one (η x : ℝ) : periodicBump η x ≤ 1 :=
  smoothBump_le_one η _

lemma periodicBump_add_one (η x : ℝ) : periodicBump η (x + 1) = periodicBump η x := by
  unfold periodicBump
  rw [round_add_one]
  push_cast
  congr 1
  ring

lemma periodicBump_add_int (η x : ℝ) (k : ℤ) : periodicBump η (x + k) = periodicBump η x := by
  unfold periodicBump
  rw [round_add_intCast]
  push_cast
  congr 1
  ring

lemma periodicBump_eq_one_of_distZ_le {η x : ℝ} (hη : 0 < η) (hx : distZ x ≤ η) :
    periodicBump η x = 1 := by
  rw [distZ_eq_abs_sub_round] at hx
  exact smoothBump_eq_one hη hx

lemma periodicBump_eq_zero_of_distZ_ge {η x : ℝ} (hη : 0 < η) (hx : 2 * η ≤ distZ x) :
    periodicBump η x = 0 := by
  rw [distZ_eq_abs_sub_round] at hx
  exact smoothBump_eq_zero hη hx

/-- Locally around every point `x₀`, `periodicBump η` agrees either with a translate of
`smoothBump η` or with the constant `0` function (for `0 < η ≤ 1/5`). -/
private lemma periodicBump_eventuallyEq_local {η : ℝ} (hη : 0 < η) (hη5 : η ≤ 1 / 5) (x₀ : ℝ) :
    (∃ k : ℤ, periodicBump η =ᶠ[nhds x₀] fun x => smoothBump η (x - (k : ℝ))) ∨
    (periodicBump η =ᶠ[nhds x₀] fun _ => (0 : ℝ)) := by
  by_cases hnear : distZ x₀ < 9 / 20
  · left
    refine ⟨round x₀, ?_⟩
    rw [distZ_eq_abs_sub_round] at hnear
    have hmem : Set.Ioo ((round x₀ : ℝ) - 1 / 2) ((round x₀ : ℝ) + 1 / 2) ∈ nhds x₀ := by
      apply Ioo_mem_nhds
      · linarith [abs_lt.mp hnear]
      · linarith [abs_lt.mp hnear]
    filter_upwards [hmem] with x hx
    have hrx : round x = round x₀ := round_eq_iff.mpr ⟨hx.1.le, hx.2⟩
    simp [periodicBump, hrx]
  · right
    push Not at hnear
    -- Since `distZ x₀ ≥ 9/20` and `2η ≤ 2/5 = 8/20`, for `|x - x₀| < 1/40` we have `distZ x ≥ 2η`.
    have hmem : Set.Ioo (x₀ - 1 / 40) (x₀ + 1 / 40) ∈ nhds x₀ :=
      Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hmem] with x hx
    have hdist_x : 2 * η ≤ distZ x := by
      rw [distZ_eq_abs_sub_round] at hnear ⊢
      have h1 : |x₀ - round x| ≥ |x₀ - round x₀| := round_le x₀ (round x)
      have h2 : |x₀ - round x| ≤ |x₀ - x| + |x - round x| := by
        have : x₀ - round x = (x₀ - x) + (x - round x) := by ring
        rw [this]; exact abs_add_le _ _
      have h3 : |x₀ - x| ≤ 1 / 40 := by
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
      linarith
    exact periodicBump_eq_zero_of_distZ_ge hη hdist_x

lemma contDiff_periodicBump {η : ℝ} (hη : 0 < η) (hη5 : η ≤ 1 / 5) :
    ContDiff ℝ 3 (periodicBump η) := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  rcases periodicBump_eventuallyEq_local hη hη5 x₀ with ⟨k, heq⟩ | heq
  · have hcd : ContDiff ℝ 3 (fun x : ℝ => smoothBump η (x - (k : ℝ))) :=
      (contDiff_smoothBump η).comp (contDiff_id.sub contDiff_const)
    exact hcd.contDiffAt.congr_of_eventuallyEq heq
  · exact contDiffAt_const.congr_of_eventuallyEq heq

private lemma iteratedDeriv_const_succ_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (k : ℕ) (c : E) (x : ℝ) :
    iteratedDeriv (k + 1) (fun _ : ℝ => c) x = 0 := by
  induction k generalizing x with
  | zero => simp [iteratedDeriv_one]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv (k + 1) (fun _ : ℝ => c) = fun _ => (0 : E) := funext ih
    rw [hfun, deriv_const']

lemma abs_iteratedDeriv_periodicBump_le {η : ℝ} (hη : 0 < η) (hη5 : η ≤ 1 / 5)
    {k : ℕ} (hk : k ≤ 3) (x : ℝ) :
    |iteratedDeriv k (periodicBump η) x| ≤ 3200000000 / η ^ 3 := by
  rcases periodicBump_eventuallyEq_local hη hη5 x with ⟨m, heq⟩ | heq
  · rw [heq.iteratedDeriv_eq k]
    have hshift := congr_fun (iteratedDeriv_comp_sub_const k (smoothBump η) (m : ℝ)) x
    rw [hshift]
    exact abs_iteratedDeriv_smoothBump_le hη (by linarith) hk (x - m)
  · rw [heq.iteratedDeriv_eq k]
    have hzero : iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) x = 0 := by
      cases k with
      | zero => simp
      | succ k => exact iteratedDeriv_const_succ_eq_zero k (0 : ℝ) x
    rw [hzero, abs_zero]
    positivity

/-- Iterated derivative commutes with `Complex.ofReal` for `C^n` real functions. -/
lemma iteratedDeriv_ofReal {n : ℕ} :
    ∀ k ≤ n, ∀ {f : ℝ → ℝ}, ContDiff ℝ n f → ∀ x : ℝ,
      iteratedDeriv k (fun t => (f t : ℂ)) x = ((iteratedDeriv k f x : ℝ) : ℂ) := by
  intro k
  induction k generalizing n with
  | zero => intro _ _ _ x; simp
  | succ k ih =>
    intro hk f hf x
    have hcd1 : ContDiff ℝ (k + 1) f := hf.of_le (by exact_mod_cast hk)
    rw [contDiff_succ_iff_deriv] at hcd1
    have hder_eq : deriv (fun t : ℝ => (f t : ℂ)) = fun t => ((deriv f t : ℝ) : ℂ) :=
      funext fun t => ((hcd1.1 t).hasDerivAt.ofReal_comp).deriv
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hder_eq]
    exact ih (n := k) le_rfl hcd1.2.2 x

/-- Constant `C_bump = 3.2e9` for the `C^3` norm of `periodicBump η`. -/
def bumpConst : ℝ := 3200000000

lemma smoothPeriodic2D_periodicBump_fst {η : ℝ} (hη : 0 < η) (hη5 : η ≤ 1 / 5) :
    SmoothPeriodic2D (fun x _ => (periodicBump η x : ℂ)) (bumpConst / η ^ 3) where
  nonneg_B := by unfold bumpConst; positivity
  continuous_W := by
    have hc : Continuous (periodicBump η) := (contDiff_periodicBump hη hη5).continuous
    exact Complex.continuous_ofReal.comp (hc.comp continuous_fst)
  periodic_x := fun x _ => by simp [periodicBump_add_one]
  periodic_y := fun _ _ => rfl
  contDiff_x := fun _ =>
    Complex.ofRealCLM.contDiff.comp (contDiff_periodicBump hη hη5)
  contDiff_y := fun _ => contDiff_const
  bound_x := fun k hk x _ => by
    rw [iteratedDeriv_ofReal k hk (contDiff_periodicBump hη hη5) x,
      Complex.norm_real, Real.norm_eq_abs]
    exact abs_iteratedDeriv_periodicBump_le hη hη5 hk x
  bound_y := fun k _ x y => by
    cases k with
    | zero =>
      simp only [iteratedDeriv_zero, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (periodicBump_nonneg η x)]
      have h1 : periodicBump η x ≤ 1 := periodicBump_le_one η x
      have hη3 : η ^ 3 ≤ 1 := pow_le_one₀ hη.le (by linarith)
      have h2 : (1 : ℝ) ≤ bumpConst / η ^ 3 := by
        rw [le_div_iff₀ (pow_pos hη 3)]
        unfold bumpConst
        nlinarith
      linarith
    | succ k =>
      rw [iteratedDeriv_const_succ_eq_zero k (periodicBump η x : ℂ) y, norm_zero]
      unfold bumpConst; positivity

lemma smoothPeriodic2D_periodicBump_snd {η : ℝ} (hη : 0 < η) (hη5 : η ≤ 1 / 5) :
    SmoothPeriodic2D (fun _ y => (periodicBump η y : ℂ)) (bumpConst / η ^ 3) where
  nonneg_B := by unfold bumpConst; positivity
  continuous_W := by
    have hc : Continuous (periodicBump η) := (contDiff_periodicBump hη hη5).continuous
    exact Complex.continuous_ofReal.comp (hc.comp continuous_snd)
  periodic_x := fun _ _ => rfl
  periodic_y := fun _ y => by simp [periodicBump_add_one]
  contDiff_x := fun _ => contDiff_const
  contDiff_y := fun _ =>
    Complex.ofRealCLM.contDiff.comp (contDiff_periodicBump hη hη5)
  bound_x := fun k _ x y => by
    cases k with
    | zero =>
      simp only [iteratedDeriv_zero, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (periodicBump_nonneg η y)]
      have h1 : periodicBump η y ≤ 1 := periodicBump_le_one η y
      have hη3 : η ^ 3 ≤ 1 := pow_le_one₀ hη.le (by linarith)
      have h2 : (1 : ℝ) ≤ bumpConst / η ^ 3 := by
        rw [le_div_iff₀ (pow_pos hη 3)]
        unfold bumpConst
        nlinarith
      linarith
    | succ k =>
      rw [iteratedDeriv_const_succ_eq_zero k (periodicBump η y : ℂ) x, norm_zero]
      unfold bumpConst; positivity
  bound_y := fun k hk _ y => by
    rw [iteratedDeriv_ofReal k hk (contDiff_periodicBump hη hη5) y,
      Complex.norm_real, Real.norm_eq_abs]
    exact abs_iteratedDeriv_periodicBump_le hη hη5 hk y

/-- Unit-interval integral bound: `∫ u in 0..1, periodicBump η u ≤ 4 * η`. -/
lemma integral_periodicBump_unit_le {η : ℝ} (hη : 0 < η) (hη5 : η ≤ 1 / 5) :
    ∫ u in (0 : ℝ)..1, periodicBump η u ≤ 4 * η := by
  have hc : Continuous (periodicBump η) := (contDiff_periodicBump hη hη5).continuous
  have h1 : ∫ u in (0 : ℝ)..1, periodicBump η u =
      (∫ u in (0 : ℝ)..(2 * η), periodicBump η u) +
      (∫ u in (2 * η)..(1 - 2 * η), periodicBump η u) +
      (∫ u in (1 - 2 * η)..1, periodicBump η u) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
        intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  rw [h1]
  have hmid : ∫ u in (2 * η)..(1 - 2 * η), periodicBump η u = 0 := by
    rw [← intervalIntegral.integral_zero (a := 2 * η) (b := 1 - 2 * η) (μ := volume)]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by linarith)] at hu
    apply periodicBump_eq_zero_of_distZ_ge hη
    have hfr : Int.fract u = u := Int.fract_eq_self.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    simp only [distZ, hfr, le_min_iff]
    exact ⟨hu.1, by linarith [hu.2]⟩
  have hleft : ∫ u in (0 : ℝ)..(2 * η), periodicBump η u ≤ 2 * η := by
    calc ∫ u in (0 : ℝ)..(2 * η), periodicBump η u
        ≤ ∫ _u in (0 : ℝ)..(2 * η), (1 : ℝ) :=
          intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
            intervalIntegrable_const (fun u _ => periodicBump_le_one η u)
      _ = 2 * η := by simp
  have hright : ∫ u in (1 - 2 * η)..1, periodicBump η u ≤ 2 * η := by
    calc ∫ u in (1 - 2 * η)..1, periodicBump η u
        ≤ ∫ _u in (1 - 2 * η)..1, (1 : ℝ) :=
          intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
            intervalIntegrable_const (fun u _ => periodicBump_le_one η u)
      _ = 2 * η := by simp
  linarith

/-- Interval integral bound for `periodicBump η` over any `[a, b]`:
`∫ u in a..b, periodicBump η u ≤ (b - a + 2) * (4 * η)`. -/
lemma integral_periodicBump_le {η a b : ℝ} (hη : 0 < η) (hη5 : η ≤ 1 / 5) (hab : a ≤ b) :
    ∫ u in a..b, periodicBump η u ≤ (b - a + 2) * (4 * η) := by
  have hc : Continuous (periodicBump η) := (contDiff_periodicBump hη hη5).continuous
  set k₀ : ℤ := ⌊a⌋
  set k₁ : ℤ := ⌈b⌉
  have hk₀_le_a : (k₀ : ℝ) ≤ a := Int.floor_le a
  have hb_le_k₁ : b ≤ (k₁ : ℝ) := Int.le_ceil b
  have hk₀_le_k₁ : k₀ ≤ k₁ := by exact_mod_cast (le_trans hk₀_le_a (le_trans hab hb_le_k₁))
  set m : ℕ := (k₁ - k₀).toNat
  have hm_eq : (k₀ : ℝ) + (m : ℝ) = (k₁ : ℝ) := by
    have : (m : ℤ) = k₁ - k₀ := Int.toNat_of_nonneg (by omega)
    exact_mod_cast (by omega : k₀ + (m : ℤ) = k₁)
  -- Enlarge `[a, b]` to `[k₀, k₁]`.
  have henlarge : ∫ u in a..b, periodicBump η u ≤ ∫ u in (k₀ : ℝ)..(k₁ : ℝ), periodicBump η u := by
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (a := (k₀ : ℝ)) (b := a) (c := b) (μ := volume)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (a := (k₀ : ℝ)) (b := b) (c := (k₁ : ℝ)) (μ := volume)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    have hnn1 : 0 ≤ ∫ u in (k₀ : ℝ)..a, periodicBump η u :=
      intervalIntegral.integral_nonneg hk₀_le_a (fun u _ => periodicBump_nonneg η u)
    have hnn2 : 0 ≤ ∫ u in b..(k₁ : ℝ), periodicBump η u :=
      intervalIntegral.integral_nonneg hb_le_k₁ (fun u _ => periodicBump_nonneg η u)
    linarith
  -- Compute `∫_{k₀}^{k₀ + m} periodicBump η = m * ∫_0^1 periodicBump η` by induction on `m`.
  have hshift_sum : ∀ n : ℕ,
      ∫ u in (k₀ : ℝ)..((k₀ : ℝ) + (n : ℝ)), periodicBump η u ≤ (n : ℝ) * (4 * η) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (a := (k₀ : ℝ)) (b := (k₀ : ℝ) + (n : ℝ)) (c := (k₀ : ℝ) + ((n + 1 : ℕ) : ℝ)) (μ := volume)
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
      have hstep : ∫ u in ((k₀ : ℝ) + (n : ℝ))..((k₀ : ℝ) + ((n + 1 : ℕ) : ℝ)),
          periodicBump η u = ∫ u in (0 : ℝ)..1, periodicBump η u := by
        have hcomp := intervalIntegral.integral_comp_add_right
          (f := periodicBump η) (a := (0 : ℝ)) (b := 1) ((k₀ : ℝ) + (n : ℝ))
        have hcongr : ∫ u in (0 : ℝ)..1, periodicBump η (u + ((k₀ : ℝ) + (n : ℝ))) =
            ∫ u in (0 : ℝ)..1, periodicBump η u := by
          refine intervalIntegral.integral_congr fun u _ => ?_
          have hk : ((k₀ : ℝ) + (n : ℝ)) = ((k₀ + (n : ℤ) : ℤ) : ℝ) := by push_cast; ring
          rw [hk, periodicBump_add_int]
        rw [zero_add, add_comm 1 _] at hcomp
        have heq_end : ((k₀ : ℝ) + (n : ℝ)) + 1 = (k₀ : ℝ) + ((n + 1 : ℕ) : ℝ) := by
          push_cast; ring
        rw [heq_end] at hcomp
        linarith
      have hunit := integral_periodicBump_unit_le hη hη5
      push_cast at hsplit hstep ⊢
      linarith
  have hm_le : (m : ℝ) ≤ b - a + 2 := by
    have ha_lt : a < (k₀ : ℝ) + 1 := Int.lt_floor_add_one a
    have hk₁_lt : (k₁ : ℝ) < b + 1 := Int.ceil_lt_add_one b
    linarith
  calc ∫ u in a..b, periodicBump η u
      ≤ ∫ u in (k₀ : ℝ)..(k₁ : ℝ), periodicBump η u := henlarge
    _ = ∫ u in (k₀ : ℝ)..((k₀ : ℝ) + (m : ℝ)), periodicBump η u := by rw [hm_eq]
    _ ≤ (m : ℝ) * (4 * η) := hshift_sum m
    _ ≤ (b - a + 2) * (4 * η) := by gcongr

/-! ## Part 3: Weighted Oscillatory Integral Bounds (Iwaniec–Kowalski Lemma 8.9 & van der Corput) -/

/-- **Weighted first-derivative oscillatory integral bound** (generalizing Iwaniec–Kowalski
Lemma 8.9): if `φ` is `C^2` on `[a, b]` with `φ''` of constant sign and `|φ'| ≥ lam > 0`, and `g`
is `C^1` on `[a, b]` with `|g| ≤ G`, `|g'| ≤ G'`, then
`‖∫ t in a..b, g(t) * e(φ(t))‖ ≤ (2 * G + (b - a) * G') / (π * lam)`. -/
theorem oscillatory_first_deriv_weighted {a b lam G G' : ℝ} {φ φ' φ'' g g' : ℝ → ℝ}
    (hab : a ≤ b) (hlam : 0 < lam) (hG : 0 ≤ G) (hG' : 0 ≤ G')
    (hφ : ∀ t ∈ Set.Icc a b, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ Set.Icc a b, HasDerivAt φ' (φ'' t) t)
    (hφ''_cont : ContinuousOn φ'' (Set.Icc a b))
    (hφ''_sign : (∀ t ∈ Set.Icc a b, 0 ≤ φ'' t) ∨ (∀ t ∈ Set.Icc a b, φ'' t ≤ 0))
    (hφ'_lb : ∀ t ∈ Set.Icc a b, lam ≤ |φ' t|)
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hg'_cont : ContinuousOn g' (Set.Icc a b))
    (hg_ub : ∀ t ∈ Set.Icc a b, |g t| ≤ G)
    (hg'_ub : ∀ t ∈ Set.Icc a b, |g' t| ≤ G') :
    ‖∫ t in a..b, (g t : ℂ) * eChar (φ t)‖ ≤ (2 * G + (b - a) * G') / (Real.pi * lam) := by
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hφ'_ne : ∀ t ∈ Set.Icc a b, φ' t ≠ 0 := fun t ht =>
    abs_pos.mp (lt_of_lt_of_le hlam (hφ'_lb t ht))
  have hφ'_ne_C : ∀ t ∈ Set.Icc a b, (φ' t : ℂ) ≠ 0 := fun t ht =>
    Complex.ofReal_ne_zero.mpr (hφ'_ne t ht)
  have h2piI_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  -- Define `U t = g t / (2πi φ' t)` and `V t = eChar (φ t)`.
  let U : ℝ → ℂ := fun t => (g t : ℂ) / (2 * Real.pi * Complex.I * (φ' t : ℂ))
  let U' : ℝ → ℂ := fun t =>
    ((g' t : ℂ) * (φ' t : ℂ) - (g t : ℂ) * (φ'' t : ℂ)) /
      (2 * Real.pi * Complex.I * ((φ' t : ℂ) ^ 2))
  let V : ℝ → ℂ := fun t => eChar (φ t)
  let V' : ℝ → ℂ := fun t => 2 * Real.pi * Complex.I * (φ' t : ℂ) * eChar (φ t)
  have hU : ∀ t ∈ Set.uIcc a b, HasDerivAt U (U' t) t := by
    intro t ht
    rw [huIcc] at ht
    have hg_c : HasDerivAt (fun s => (g s : ℂ)) (g' t : ℂ) t := (hg t ht).ofReal_comp
    have hden_c : HasDerivAt (fun s => 2 * Real.pi * Complex.I * (φ' s : ℂ))
        (2 * Real.pi * Complex.I * (φ'' t : ℂ)) t := by
      simpa using ((hφ' t ht).ofReal_comp).const_mul (2 * Real.pi * Complex.I : ℂ)
    have hdiv := hg_c.div hden_c (mul_ne_zero h2piI_ne (hφ'_ne_C t ht))
    refine hdiv.congr_deriv ?_
    dsimp only [U']
    have hne1 := hφ'_ne_C t ht
    field_simp
  have hV : ∀ t ∈ Set.uIcc a b, HasDerivAt V (V' t) t := by
    intro t ht
    rw [huIcc] at ht
    exact hasDerivAt_eChar (hφ t ht)
  have hφ_cont : ContinuousOn φ (Set.Icc a b) := fun t ht =>
    (hφ t ht).continuousAt.continuousWithinAt
  have hφ'_cont : ContinuousOn φ' (Set.Icc a b) := fun t ht =>
    (hφ' t ht).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g (Set.Icc a b) := fun t ht =>
    (hg t ht).continuousAt.continuousWithinAt
  have hU'_cont : ContinuousOn U' (Set.uIcc a b) := by
    rw [huIcc]
    refine ContinuousOn.div ?_ ?_ (fun t ht =>
      mul_ne_zero h2piI_ne (pow_ne_zero 2 (hφ'_ne_C t ht)))
    · exact ((Complex.continuous_ofReal.comp_continuousOn hg'_cont).mul
        (Complex.continuous_ofReal.comp_continuousOn hφ'_cont)).sub
        ((Complex.continuous_ofReal.comp_continuousOn hg_cont).mul
        (Complex.continuous_ofReal.comp_continuousOn hφ''_cont))
    · exact continuousOn_const.mul
        ((Complex.continuous_ofReal.comp_continuousOn hφ'_cont).pow 2)
  have hV'_cont : ContinuousOn V' (Set.uIcc a b) := by
    rw [huIcc]
    have heChar_cont : ContinuousOn (fun t => eChar (φ t)) (Set.Icc a b) := by
      unfold eChar
      exact Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφ_cont))
    exact (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφ'_cont)).mul
      heChar_cont
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hU hV
    hU'_cont.intervalIntegrable hV'_cont.intervalIntegrable
  have hlhs : (∫ t in a..b, (g t : ℂ) * eChar (φ t)) =
      U b * V b - U a * V a - ∫ t in a..b, U' t * V t := by
    rw [← hibp]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [huIcc] at ht
    dsimp only [U, V']
    have hne := hφ'_ne_C t ht
    field_simp
  -- Bound boundary terms.
  have hU_bound : ∀ t ∈ Set.Icc a b, ‖U t * V t‖ ≤ G / (2 * Real.pi * lam) := by
    intro t ht
    dsimp only [U, V]
    rw [norm_mul, norm_eChar, mul_one, norm_div, Complex.norm_real, Real.norm_eq_abs,
      norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    calc |g t| / (2 * Real.pi * |φ' t|)
        ≤ G / (2 * Real.pi * |φ' t|) := div_le_div_of_nonneg_right (hg_ub t ht) (by positivity)
      _ ≤ G / (2 * Real.pi * lam) := by
          exact div_le_div_of_nonneg_left hG (by positivity)
            (mul_le_mul_of_nonneg_left (hφ'_lb t ht) (by positivity))
  have hbd : ‖U b * V b - U a * V a‖ ≤ G / (Real.pi * lam) := by
    calc ‖U b * V b - U a * V a‖
        ≤ ‖U b * V b‖ + ‖U a * V a‖ := norm_sub_le _ _
      _ ≤ G / (2 * Real.pi * lam) + G / (2 * Real.pi * lam) :=
          add_le_add (hU_bound b ⟨hab, le_rfl⟩) (hU_bound a ⟨le_rfl, hab⟩)
      _ = G / (Real.pi * lam) := by ring
  -- Bound the integral term `‖∫ U' V‖`.
  have hV_cont : ContinuousOn V (Set.uIcc a b) := by
    rw [huIcc]
    unfold V eChar
    exact Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφ_cont))
  have hnorm_int : ‖∫ t in a..b, U' t * V t‖ ≤
      ∫ t in a..b, (G' / (2 * Real.pi * lam) + G / (2 * Real.pi) * (|φ'' t| / (φ' t) ^ 2)) := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm
      (f := fun t => U' t * V t) (μ := volume) hab
    refine le_trans h1 (intervalIntegral.integral_mono_on hab ?_ ?_ ?_)
    · exact (hU'_cont.mul hV_cont).norm.intervalIntegrable
    · have hterm2 : ContinuousOn (fun t => |φ'' t| / (φ' t) ^ 2) (Set.Icc a b) :=
        hφ''_cont.abs.div (hφ'_cont.pow 2) (fun t ht => pow_ne_zero 2 (hφ'_ne t ht))
      exact (continuousOn_const.add (continuousOn_const.mul hterm2)).intervalIntegrable_of_Icc hab
    · intro t ht
      dsimp only [U', V]
      rw [norm_mul, norm_eChar, mul_one, norm_div]
      have hden_norm : ‖(2 * Real.pi * Complex.I * (φ' t : ℂ) ^ 2 : ℂ)‖ =
          2 * Real.pi * (φ' t) ^ 2 := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, sq_abs]
      rw [hden_norm]
      have hnum_le : ‖(g' t : ℂ) * (φ' t : ℂ) - (g t : ℂ) * (φ'' t : ℂ)‖ ≤
          |g' t| * |φ' t| + |g t| * |φ'' t| := by
        calc ‖(g' t : ℂ) * (φ' t : ℂ) - (g t : ℂ) * (φ'' t : ℂ)‖
            ≤ ‖(g' t : ℂ) * (φ' t : ℂ)‖ + ‖(g t : ℂ) * (φ'' t : ℂ)‖ := norm_sub_le _ _
          _ = |g' t| * |φ' t| + |g t| * |φ'' t| := by
              simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hφ'sq_pos : 0 < (φ' t) ^ 2 := sq_pos_of_ne_zero (hφ'_ne t ht)
      have hφ'abs_pos : 0 < |φ' t| := abs_pos.mpr (hφ'_ne t ht)
      calc ‖(g' t : ℂ) * (φ' t : ℂ) - (g t : ℂ) * (φ'' t : ℂ)‖ / (2 * Real.pi * (φ' t) ^ 2)
          ≤ (|g' t| * |φ' t| + |g t| * |φ'' t|) / (2 * Real.pi * (φ' t) ^ 2) :=
            div_le_div_of_nonneg_right hnum_le (by positivity)
        _ = |g' t| / (2 * Real.pi * |φ' t|) +
            |g t| / (2 * Real.pi) * (|φ'' t| / (φ' t) ^ 2) := by
            have hsq : (φ' t) ^ 2 = |φ' t| * |φ' t| := by rw [← sq_abs, sq]
            rw [hsq]
            field_simp [Real.pi_ne_zero, hφ'abs_pos.ne']
        _ ≤ G' / (2 * Real.pi * lam) + G / (2 * Real.pi) * (|φ'' t| / (φ' t) ^ 2) := by
            refine add_le_add ?_ ?_
            · calc |g' t| / (2 * Real.pi * |φ' t|)
                  ≤ G' / (2 * Real.pi * |φ' t|) :=
                    div_le_div_of_nonneg_right (hg'_ub t ht) (by positivity)
                _ ≤ G' / (2 * Real.pi * lam) :=
                    div_le_div_of_nonneg_left hG' (by positivity)
                      (mul_le_mul_of_nonneg_left (hφ'_lb t ht) (by positivity))
            · exact mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (hg_ub t ht) (by positivity)) (by positivity)
  -- Evaluate `∫_a^b |φ'' t| / (φ' t)^2 dt ≤ 2 / lam` using FTC on `-1 / φ'`.
  have hint_φ'' : ∫ t in a..b, |φ'' t| / (φ' t) ^ 2 ≤ 2 / lam := by
    have hftc : ∫ t in a..b, φ'' t / (φ' t) ^ 2 = (φ' a)⁻¹ - (φ' b)⁻¹ := by
      have hder : ∀ t ∈ Set.uIcc a b,
          HasDerivAt (fun s => -(φ' s)⁻¹) (φ'' t / (φ' t) ^ 2) t := by
        intro t ht
        rw [huIcc] at ht
        exact ((hφ' t ht).inv (hφ'_ne t ht)).fun_neg.congr_deriv (by ring)
      have hcont : ContinuousOn (fun t => φ'' t / (φ' t) ^ 2) (Set.uIcc a b) := by
        rw [huIcc]
        exact hφ''_cont.div (hφ'_cont.pow 2) (fun t ht => pow_ne_zero 2 (hφ'_ne t ht))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
      ring
    have habs_inv : |(φ' a)⁻¹ - (φ' b)⁻¹| ≤ 2 / lam := by
      have ha : |(φ' a)⁻¹| ≤ 1 / lam := by
        rw [abs_inv, one_div]
        exact inv_anti₀ hlam (hφ'_lb a ⟨le_rfl, hab⟩)
      have hb : |(φ' b)⁻¹| ≤ 1 / lam := by
        rw [abs_inv, one_div]
        exact inv_anti₀ hlam (hφ'_lb b ⟨hab, le_rfl⟩)
      have hsum : 1 / lam + 1 / lam = 2 / lam := by ring
      linarith [abs_sub (φ' a)⁻¹ (φ' b)⁻¹]
    rcases hφ''_sign with hpos | hneg
    · have heq : ∫ t in a..b, |φ'' t| / (φ' t) ^ 2 = ∫ t in a..b, φ'' t / (φ' t) ^ 2 := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [huIcc] at ht
        rw [abs_of_nonneg (hpos t ht)]
      rw [heq, hftc]
      exact le_trans (le_abs_self _) habs_inv
    · have heq : ∫ t in a..b, |φ'' t| / (φ' t) ^ 2 = -(∫ t in a..b, φ'' t / (φ' t) ^ 2) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [huIcc] at ht
        rw [abs_of_nonpos (hneg t ht), neg_div]
      rw [heq, hftc]
      exact le_trans (neg_le_abs _) habs_inv
  -- Combine the integral pieces.
  have hterm2_int : IntervalIntegrable (fun t => |φ'' t| / (φ' t) ^ 2) volume a b := by
    exact (hφ''_cont.abs.div (hφ'_cont.pow 2)
      (fun t ht => pow_ne_zero 2 (hφ'_ne t ht))).intervalIntegrable_of_Icc hab
  have hsplit : ∫ t in a..b,
        (G' / (2 * Real.pi * lam) + G / (2 * Real.pi) * (|φ'' t| / (φ' t) ^ 2)) =
      (b - a) * (G' / (2 * Real.pi * lam)) +
        G / (2 * Real.pi) * (∫ t in a..b, |φ'' t| / (φ' t) ^ 2) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const (hterm2_int.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
  have hint_final : ‖∫ t in a..b, U' t * V t‖ ≤
      (b - a) * G' / (2 * Real.pi * lam) + G / (Real.pi * lam) := by
    have hmul : G / (2 * Real.pi) * (∫ t in a..b, |φ'' t| / (φ' t) ^ 2) ≤ G / (Real.pi * lam) := by
      calc G / (2 * Real.pi) * (∫ t in a..b, |φ'' t| / (φ' t) ^ 2)
          ≤ G / (2 * Real.pi) * (2 / lam) :=
            mul_le_mul_of_nonneg_left hint_φ'' (by positivity)
        _ = G / (Real.pi * lam) := by field_simp
    rw [hsplit] at hnorm_int
    have hrw : (b - a) * (G' / (2 * Real.pi * lam)) = (b - a) * G' / (2 * Real.pi * lam) := by ring
    linarith
  -- Final triangle inequality.
  have htri : ‖∫ t in a..b, (g t : ℂ) * eChar (φ t)‖ ≤
      ‖U b * V b - U a * V a‖ + ‖∫ t in a..b, U' t * V t‖ := by
    rw [hlhs]; exact norm_sub_le _ _
  have hhalf : (b - a) * G' / (2 * Real.pi * lam) ≤ (b - a) * G' / (Real.pi * lam) := by
    have hnn : 0 ≤ (b - a) * G' := mul_nonneg (sub_nonneg.mpr hab) hG'
    exact div_le_div_of_nonneg_left hnn (by positivity) (by nlinarith [Real.pi_pos])
  have hcombine : G / (Real.pi * lam) + ((b - a) * G' / (Real.pi * lam) + G / (Real.pi * lam)) =
      (2 * G + (b - a) * G') / (Real.pi * lam) := by ring
  linarith

/-- Unweighted first-derivative oscillatory integral bound (Iwaniec–Kowalski Lemma 8.9):
`‖∫ t in a..b, e(φ(t))‖ ≤ 2 / (π * lam)`. -/
theorem oscillatory_first_deriv {a b lam : ℝ} {φ φ' φ'' : ℝ → ℝ}
    (hab : a ≤ b) (hlam : 0 < lam)
    (hφ : ∀ t ∈ Set.Icc a b, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ Set.Icc a b, HasDerivAt φ' (φ'' t) t)
    (hφ''_cont : ContinuousOn φ'' (Set.Icc a b))
    (hφ''_sign : (∀ t ∈ Set.Icc a b, 0 ≤ φ'' t) ∨ (∀ t ∈ Set.Icc a b, φ'' t ≤ 0))
    (hφ'_lb : ∀ t ∈ Set.Icc a b, lam ≤ |φ' t|) :
    ‖∫ t in a..b, eChar (φ t)‖ ≤ 2 / (Real.pi * lam) := by
  have h := oscillatory_first_deriv_weighted (g := fun _ => 1) (g' := fun _ => 0)
    (G := 1) (G' := 0) hab hlam zero_le_one le_rfl hφ hφ' hφ''_cont hφ''_sign hφ'_lb
    (fun t _ => hasDerivAt_const t (1 : ℝ)) continuousOn_const
    (fun _ _ => by norm_num) (fun _ _ => by norm_num)
  simpa using h

/-- **Weighted second-derivative oscillatory integral bound** (van der Corput):
if `b - a ≤ 1`, `φ''` has constant sign with `|φ''| ≥ mu > 0` on `[a, b]`, and `|g| ≤ G`,
`|g'| ≤ G'`, then `‖∫ t in a..b, g(t) * e(φ(t))‖ ≤ (4 * G + (4 * G + 2 * G') / π) / √mu`. -/
theorem oscillatory_second_deriv_weighted {a b mu G G' : ℝ} {φ φ' φ'' g g' : ℝ → ℝ}
    (hab : a ≤ b) (hlen : b - a ≤ 1) (hmu : 0 < mu) (hG : 0 ≤ G) (hG' : 0 ≤ G')
    (hφ : ∀ t ∈ Set.Icc a b, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ Set.Icc a b, HasDerivAt φ' (φ'' t) t)
    (hφ''_cont : ContinuousOn φ'' (Set.Icc a b))
    (hφ''_sign : (∀ t ∈ Set.Icc a b, 0 ≤ φ'' t) ∨ (∀ t ∈ Set.Icc a b, φ'' t ≤ 0))
    (hφ''_lb : ∀ t ∈ Set.Icc a b, mu ≤ |φ'' t|)
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hg'_cont : ContinuousOn g' (Set.Icc a b))
    (hg_ub : ∀ t ∈ Set.Icc a b, |g t| ≤ G)
    (hg'_ub : ∀ t ∈ Set.Icc a b, |g' t| ≤ G') :
    ‖∫ t in a..b, (g t : ℂ) * eChar (φ t)‖ ≤
      (4 * G + (4 * G + 2 * G') / Real.pi) / Real.sqrt mu := by
  set lam : ℝ := Real.sqrt mu
  have hlam : 0 < lam := Real.sqrt_pos.mpr hmu
  have hφ_cont : ContinuousOn φ (Set.Icc a b) := fun t ht =>
    (hφ t ht).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g (Set.Icc a b) := fun t ht =>
    (hg t ht).continuousAt.continuousWithinAt
  have hint_all : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b →
      IntervalIntegrable (fun t => (g t : ℂ) * eChar (φ t)) volume u v := by
    intro u v hau huv hvb
    have hsub : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hau hvb
    have heChar_cont : ContinuousOn (fun t => eChar (φ t)) (Set.Icc u v) := by
      unfold eChar
      exact Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (hφ_cont.mono hsub)))
    exact ((Complex.continuous_ofReal.comp_continuousOn (hg_cont.mono hsub)).mul
      heChar_cont).intervalIntegrable_of_Icc huv
  -- Helper: on any subinterval `[u, v] ⊆ [a, b]` with `|φ'| ≥ lam`, first-derivative bound applies.
  have hsub_first : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b →
      (∀ t ∈ Set.Icc u v, lam ≤ |φ' t|) →
      ‖∫ t in u..v, (g t : ℂ) * eChar (φ t)‖ ≤ (2 * G + G') / (Real.pi * lam) := by
    intro u v hau huv hvb hlb
    have hsub : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hau hvb
    have h1 := oscillatory_first_deriv_weighted huv hlam hG hG'
      (fun t ht => hφ t (hsub ht)) (fun t ht => hφ' t (hsub ht))
      (hφ''_cont.mono hsub)
      (hφ''_sign.imp (fun h t ht => h t (hsub ht)) (fun h t ht => h t (hsub ht)))
      hlb (fun t ht => hg t (hsub ht)) (hg'_cont.mono hsub)
      (fun t ht => hg_ub t (hsub ht)) (fun t ht => hg'_ub t (hsub ht))
    have hvu : v - u ≤ 1 := by linarith
    calc ‖∫ t in u..v, (g t : ℂ) * eChar (φ t)‖
        ≤ (2 * G + (v - u) * G') / (Real.pi * lam) := h1
      _ ≤ (2 * G + 1 * G') / (Real.pi * lam) := by gcongr
      _ = (2 * G + G') / (Real.pi * lam) := by ring
  by_cases hall : ∀ t ∈ Set.Icc a b, lam ≤ |φ' t|
  · have h1 := hsub_first a b le_rfl hab le_rfl hall
    have hrw : (4 * G + (4 * G + 2 * G') / Real.pi) / lam =
        4 * G / lam + 2 * ((2 * G + G') / (Real.pi * lam)) := by field_simp; ring
    rw [hrw]
    have hnn1 : 0 ≤ 4 * G / lam := by positivity
    have hnn2 : 0 ≤ (2 * G + G') / (Real.pi * lam) := by positivity
    linarith
  · push Not at hall
    obtain ⟨s₀, hs₀_mem, hs₀_lt⟩ := hall
    set δ : ℝ := 2 * lam / mu
    have hδ_pos : 0 < δ := by positivity
    set s₁ : ℝ := max a (s₀ - δ)
    set s₂ : ℝ := min b (s₀ + δ)
    have ha_le_s₁ : a ≤ s₁ := le_max_left _ _
    have hs₁_le_s₀ : s₁ ≤ s₀ := max_le hs₀_mem.1 (by linarith)
    have hs₀_le_s₂ : s₀ ≤ s₂ := le_min hs₀_mem.2 (by linarith)
    have hs₂_le_b : s₂ ≤ b := min_le_left _ _
    have hs₁_le_s₂ : s₁ ≤ s₂ := le_trans hs₁_le_s₀ hs₀_le_s₂
    -- Mean-value lower bound: `|φ' y - φ' x| ≥ mu * (y - x)` for `a ≤ x ≤ y ≤ b`.
    have hmvt : ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b → mu * (y - x) ≤ |φ' y - φ' x| := by
      intro x y hax hxy hyb
      have hsub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hax hyb
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hφ' t (hsub (by rwa [Set.uIcc_of_le hxy] at ht)))
        ((hφ''_cont.mono hsub).intervalIntegrable_of_Icc hxy)
      rw [← hftc]
      rcases hφ''_sign with hpos | hneg
      · have hge : mu * (y - x) ≤ ∫ t in x..y, φ'' t := by
          calc mu * (y - x) = ∫ _t in x..y, mu := by simp [mul_comm]
            _ ≤ ∫ t in x..y, φ'' t :=
              intervalIntegral.integral_mono_on hxy intervalIntegrable_const
                ((hφ''_cont.mono hsub).intervalIntegrable_of_Icc hxy) fun t ht => by
                have h := hφ''_lb t (hsub ht)
                rwa [abs_of_nonneg (hpos t (hsub ht))] at h
        exact le_trans hge (le_abs_self _)
      · have hle : ∫ t in x..y, φ'' t ≤ -(mu * (y - x)) := by
          calc ∫ t in x..y, φ'' t
              ≤ ∫ _t in x..y, (-mu) :=
                intervalIntegral.integral_mono_on hxy
                  ((hφ''_cont.mono hsub).intervalIntegrable_of_Icc hxy)
                  intervalIntegrable_const fun t ht => by
                  have h := hφ''_lb t (hsub ht)
                  rw [abs_of_nonpos (hneg t (hsub ht))] at h
                  linarith
            _ = -(mu * (y - x)) := by simp [mul_comm]
        have hneg_le : mu * (y - x) ≤ -(∫ t in x..y, φ'' t) := by linarith
        exact le_trans hneg_le (neg_le_abs _)
    -- Bound on `[a, s₁]`.
    have hleft : ‖∫ t in a..s₁, (g t : ℂ) * eChar (φ t)‖ ≤ (2 * G + G') / (Real.pi * lam) := by
      rcases eq_or_lt_of_le ha_le_s₁ with ha_eq | ha_lt
      · rw [← ha_eq, intervalIntegral.integral_same, norm_zero]
        positivity
      · have hs₁_eq : s₁ = s₀ - δ := max_eq_right_of_lt (by
          by_contra hc; push Not at hc
          have : s₁ = a := max_eq_left hc
          linarith)
        refine hsub_first a s₁ le_rfl ha_le_s₁ (le_trans hs₁_le_s₂ hs₂_le_b) fun t ht => ?_
        have hdiff := hmvt t s₀ ht.1 (le_trans ht.2 hs₁_le_s₀) hs₀_mem.2
        have hdist : δ ≤ s₀ - t := by linarith [ht.2, hs₁_eq]
        have h2lam : 2 * lam ≤ |φ' s₀ - φ' t| := by
          have : mu * δ = 2 * lam := by dsimp only [δ]; field_simp
          nlinarith
        have htri : |φ' s₀ - φ' t| ≤ |φ' s₀| + |φ' t| := abs_sub _ _
        linarith
    -- Bound on `[s₂, b]`.
    have hright : ‖∫ t in s₂..b, (g t : ℂ) * eChar (φ t)‖ ≤ (2 * G + G') / (Real.pi * lam) := by
      rcases eq_or_lt_of_le hs₂_le_b with hb_eq | hb_lt
      · rw [hb_eq, intervalIntegral.integral_same, norm_zero]
        positivity
      · have hs₂_eq : s₂ = s₀ + δ := min_eq_right_of_lt (by
          by_contra hc; push Not at hc
          have : s₂ = b := min_eq_left hc
          linarith)
        refine hsub_first s₂ b (le_trans ha_le_s₁ hs₁_le_s₂) hs₂_le_b le_rfl fun t ht => ?_
        have hdiff := hmvt s₀ t hs₀_mem.1 (le_trans hs₀_le_s₂ ht.1) ht.2
        have hdist : δ ≤ t - s₀ := by linarith [ht.1, hs₂_eq]
        have h2lam : 2 * lam ≤ |φ' t - φ' s₀| := by
          have : mu * δ = 2 * lam := by dsimp only [δ]; field_simp
          nlinarith
        have htri : |φ' t - φ' s₀| ≤ |φ' t| + |φ' s₀| := abs_sub _ _
        linarith
    -- Trivial bound on `[s₁, s₂]`.
    have hmid : ‖∫ t in s₁..s₂, (g t : ℂ) * eChar (φ t)‖ ≤ 4 * G / lam := by
      have h1 : ‖∫ t in s₁..s₂, (g t : ℂ) * eChar (φ t)‖ ≤ G * (s₂ - s₁) := by
        have hsub : Set.Icc s₁ s₂ ⊆ Set.Icc a b :=
          Set.Icc_subset_Icc ha_le_s₁ hs₂_le_b
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := s₁) (b := s₂) (C := G) (f := fun t => (g t : ℂ) * eChar (φ t))
          fun t ht => by
            rw [Set.uIoc_of_le hs₁_le_s₂] at ht
            rw [norm_mul, norm_eChar, mul_one, Complex.norm_real, Real.norm_eq_abs]
            exact hg_ub t (hsub ⟨ht.1.le, ht.2⟩)
        rwa [abs_of_nonneg (sub_nonneg.mpr hs₁_le_s₂)] at hle
      have hlen_mid : s₂ - s₁ ≤ 2 * δ := by
        have h1' : s₀ - δ ≤ s₁ := le_max_right _ _
        have h2' : s₂ ≤ s₀ + δ := min_le_right _ _
        linarith
      have hsimp : G * (2 * δ) = 4 * G / lam := by
        dsimp only [δ, lam]
        have hsq : Real.sqrt mu * Real.sqrt mu = mu := Real.mul_self_sqrt hmu.le
        field_simp [hmu.ne', (Real.sqrt_pos.mpr hmu).ne']
        nlinarith
      calc ‖∫ t in s₁..s₂, (g t : ℂ) * eChar (φ t)‖
          ≤ G * (s₂ - s₁) := h1
        _ ≤ G * (2 * δ) := mul_le_mul_of_nonneg_left hlen_mid hG
        _ = 4 * G / lam := hsimp
    -- Split `∫_a^b = ∫_a^{s₁} + ∫_{s₁}^{s₂} + ∫_{s₂}^b`.
    have hsplit : (∫ t in a..b, (g t : ℂ) * eChar (φ t)) =
        (∫ t in a..s₁, (g t : ℂ) * eChar (φ t)) +
        (∫ t in s₁..s₂, (g t : ℂ) * eChar (φ t)) +
        (∫ t in s₂..b, (g t : ℂ) * eChar (φ t)) := by
      rw [intervalIntegral.integral_add_adjacent_intervals
            (hint_all a s₁ le_rfl ha_le_s₁ (le_trans hs₁_le_s₂ hs₂_le_b))
            (hint_all s₁ s₂ ha_le_s₁ hs₁_le_s₂ hs₂_le_b),
          intervalIntegral.integral_add_adjacent_intervals
            (hint_all a s₂ le_rfl (le_trans ha_le_s₁ hs₁_le_s₂) hs₂_le_b)
            (hint_all s₂ b (le_trans ha_le_s₁ hs₁_le_s₂) hs₂_le_b le_rfl)]
    rw [hsplit]
    have htri : ‖(∫ t in a..s₁, (g t : ℂ) * eChar (φ t)) +
          (∫ t in s₁..s₂, (g t : ℂ) * eChar (φ t)) +
          (∫ t in s₂..b, (g t : ℂ) * eChar (φ t))‖ ≤
        ‖∫ t in a..s₁, (g t : ℂ) * eChar (φ t)‖ +
        ‖∫ t in s₁..s₂, (g t : ℂ) * eChar (φ t)‖ +
        ‖∫ t in s₂..b, (g t : ℂ) * eChar (φ t)‖ := by
      exact le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
    have hrw : (4 * G + (4 * G + 2 * G') / Real.pi) / lam =
        4 * G / lam + 2 * ((2 * G + G') / (Real.pi * lam)) := by field_simp; ring
    linarith

end SingmastersConjecture.Distance
