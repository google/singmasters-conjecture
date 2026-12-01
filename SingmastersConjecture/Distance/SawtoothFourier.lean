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

@[expose] public section
open Real MeasureTheory
namespace SingmastersConjecture.Distance

noncomputable def distZ (x : ℝ) : ℝ := min (Int.fract x) (1 - Int.fract x)
lemma distZ_eq_abs_sub_round (x : ℝ) : distZ x = |x - round x| := (abs_sub_round_eq_min x).symm
lemma distZ_nonneg (x : ℝ) : 0 ≤ distZ x := distZ_eq_abs_sub_round x ▸ abs_nonneg _
lemma distZ_le_half (x : ℝ) : distZ x ≤ 1 / 2 := distZ_eq_abs_sub_round x ▸ abs_sub_round x
lemma distZ_add_int (x : ℝ) (k : ℤ) : distZ (x + k) = distZ x := by
  simp [distZ, Int.fract_add_intCast]
lemma norm_eChar_sub_one_le (x : ℝ) : ‖eChar x - 1‖ ≤ 2 * Real.pi * |x| := by
  unfold eChar; rw [show 2 * Real.pi * Complex.I * (x : ℂ) = Complex.I * ↑(2 * Real.pi * x) by
    push_cast; ring]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq
    (by rw [Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos])
lemma hasDerivAt_eChar {φ : ℝ → ℝ} {φ' t : ℝ} (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun s => eChar (φ s)) (2 * Real.pi * Complex.I * (φ' : ℂ) * eChar (φ t)) t := by
  unfold eChar; have h1 : HasDerivAt (fun s => (2 * Real.pi * Complex.I : ℂ) * (φ s : ℂ))
      ((2 * Real.pi * Complex.I : ℂ) * (φ' : ℂ)) t := by
    simpa using hφ.ofReal_comp.const_mul (2 * Real.pi * Complex.I : ℂ)
  exact ((Complex.hasDerivAt_exp _).comp t h1).congr_deriv (by ring)
noncomputable def sawtoothFourierSum (N₀ : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).filter (· ≠ 0),
    eChar ((n : ℝ) * x) / (2 * Real.pi * Complex.I * (n : ℂ))
noncomputable def sawtoothSineSum (N₀ : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N₀, Real.sin (2 * Real.pi * (n : ℝ) * x) / (Real.pi * (n : ℝ))
lemma eChar_sub_eChar_neg (y : ℝ) :
    eChar y - eChar (-y) = 2 * Complex.I * (Real.sin (2 * Real.pi * y) : ℂ) := by
  unfold eChar; rw [show 2 * Real.pi * Complex.I * (y : ℂ) = ↑(2 * Real.pi * y) * Complex.I by
      push_cast; ring, show 2 * Real.pi * Complex.I * ↑(-y) = -↑(2 * Real.pi * y) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_sin]; ring
lemma sawtoothFourierSum_eq_real (N₀ : ℕ) (x : ℝ) :
    sawtoothFourierSum N₀ x = (sawtoothSineSum N₀ x : ℂ) := by
  unfold sawtoothFourierSum sawtoothSineSum
  set posSet : Finset ℤ := (Finset.Icc 1 N₀).image (fun n : ℕ => (n : ℤ))
  set negSet : Finset ℤ := (Finset.Icc 1 N₀).image (fun n : ℕ => -(n : ℤ))
  have hdisj : Disjoint posSet negSet := by
    rw [Finset.disjoint_left]; simp only [posSet, negSet, Finset.mem_image, Finset.mem_Icc]
    rintro _ ⟨a, ⟨_, _⟩, rfl⟩ ⟨b, ⟨_, _⟩, _⟩; omega
  have hunion : (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).filter (· ≠ 0) = posSet ∪ negSet := by
    ext z; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, posSet, negSet,
      Finset.mem_image]
    refine ⟨fun ⟨⟨_, _⟩, hne⟩ => ?_, by rintro (⟨n, _, rfl⟩ | ⟨n, _, rfl⟩) <;> omega⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inr ⟨z.natAbs, ⟨by omega, by omega⟩, by omega⟩
    · exact Or.inl ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => by exact_mod_cast h),
    Finset.sum_image (fun a _ b _ h => by omega), ← Finset.sum_add_distrib, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith [(Finset.mem_Icc.mp hn).1])
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI_ne := Complex.I_ne_zero; simp only [Int.cast_natCast, Int.cast_neg, neg_mul]
  have hpair : eChar ((n : ℝ) * x) / (2 * Real.pi * Complex.I * (n : ℂ)) +
      eChar (-((n : ℝ) * x)) / -(2 * Real.pi * Complex.I * (n : ℂ)) =
      (eChar ((n : ℝ) * x) - eChar (-((n : ℝ) * x))) / (2 * Real.pi * Complex.I * (n : ℂ)) := by
    field_simp; ring
  rw [mul_neg, hpair, eChar_sub_eChar_neg ((n : ℝ) * x),
    show 2 * Real.pi * ((n : ℝ) * x) = 2 * Real.pi * (n : ℝ) * x by ring]; push_cast; field_simp
lemma dirichlet_kernel_mul_sin (N : ℕ) (t : ℝ) :
    (1 + 2 * ∑ n ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (n : ℝ) * t)) *
      Real.sin (Real.pi * t) = Real.sin ((2 * (N : ℝ) + 1) * Real.pi * t) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
    have hstep : 2 * Real.cos (2 * Real.pi * ((N + 1 : ℕ) : ℝ) * t) * Real.sin (Real.pi * t) =
        Real.sin ((2 * ((N + 1 : ℕ) : ℝ) + 1) * Real.pi * t) -
          Real.sin ((2 * (N : ℝ) + 1) * Real.pi * t) := by
      rw [show (2 * ((N + 1 : ℕ) : ℝ) + 1) * Real.pi * t =
          2 * Real.pi * ((N + 1 : ℕ) : ℝ) * t + Real.pi * t by push_cast; ring,
        show (2 * (N : ℝ) + 1) * Real.pi * t =
          2 * Real.pi * ((N + 1 : ℕ) : ℝ) * t - Real.pi * t by push_cast; ring,
        Real.sin_add, Real.sin_sub]; ring
    linarith
private noncomputable def sawtoothRem (N : ℕ) (u : ℝ) : ℝ := (1 / 2 - u) - sawtoothSineSum N u
private lemma sawtoothRem_half (N : ℕ) : sawtoothRem N (1 / 2) = 0 := by
  unfold sawtoothRem sawtoothSineSum; rw [Finset.sum_eq_zero fun n _ => by
    rw [show 2 * Real.pi * (n : ℝ) * (1 / 2) = n * Real.pi by ring, Real.sin_nat_mul_pi, zero_div]]
  ring
private lemma sawtoothRem_one_sub (N : ℕ) (u : ℝ) : sawtoothRem N (1 - u) = -sawtoothRem N u := by
  unfold sawtoothRem sawtoothSineSum
  suffices ∀ n : ℕ, Real.sin (2 * Real.pi * n * (1 - u)) / (Real.pi * n) =
      -(Real.sin (2 * Real.pi * n * u) / (Real.pi * n)) by
    simp only [this, Finset.sum_neg_distrib]; ring
  intro n; rw [show 2 * Real.pi * n * (1 - u) = -(2 * Real.pi * n * u) + n * (2 * Real.pi) by ring,
    Real.sin_add_nat_mul_two_pi, Real.sin_neg, neg_div]
private lemma hasDerivAt_sawtoothRem (N : ℕ) (t : ℝ) :
    HasDerivAt (sawtoothRem N)
      (-(1 + 2 * ∑ n ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (n : ℝ) * t))) t := by
  unfold sawtoothRem sawtoothSineSum
  have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) / 2 - x) (-1) t :=
    ((hasDerivAt_const t ((1 : ℝ) / 2)).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ => ∑ n ∈ Finset.Icc 1 N,
      Real.sin (2 * Real.pi * (n : ℝ) * x) / (Real.pi * (n : ℝ)))
      (∑ n ∈ Finset.Icc 1 N, 2 * Real.cos (2 * Real.pi * (n : ℝ) * t)) t :=
    HasDerivAt.fun_sum fun n hn => by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith [(Finset.mem_Icc.mp hn).1])
      have hpi_ne := Real.pi_ne_zero
      have hlin : HasDerivAt (fun x : ℝ => 2 * Real.pi * (n : ℝ) * x)
          (2 * Real.pi * (n : ℝ)) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * (n : ℝ))
      exact (((Real.hasDerivAt_sin _).comp t hlin).div_const (Real.pi * (n : ℝ))).congr_deriv
        (by field_simp)
  exact (h1.fun_sub h2).congr_deriv (by rw [Finset.mul_sum]; ring)
private lemma abs_sawtoothRem_le_inv {N : ℕ} (hN : 1 ≤ N) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 2) :
    |sawtoothRem N u| ≤ 1 / (2 * (N : ℝ) * u) := by
  set M : ℝ := 2 * (N : ℝ) + 1; have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hMpi_pos : 0 < M * Real.pi := by positivity
  have hsin_pos (t : ℝ) (ht : t ∈ Set.uIcc u (1 / 2)) : 0 < Real.sin (Real.pi * t) := by
    rw [Set.uIcc_of_le hu1] at ht
    exact Real.sin_pos_of_pos_of_lt_pi (mul_pos hpi_pos (hu0.trans_le ht.1)) (by nlinarith [ht.2])
  have hc {f : ℝ → ℝ} (hf : Continuous f) (c : ℝ) :
      ContinuousOn (fun t => f (c * t)) (Set.uIcc u (1 / 2)) :=
    (hf.comp (continuous_const.mul continuous_id)).continuousOn
  have hcsin := hc Real.continuous_sin; have hccos := hc Real.continuous_cos
  have hrep : sawtoothRem N u =
      ∫ t in u..(1 / 2 : ℝ), Real.sin (M * Real.pi * t) / Real.sin (Real.pi * t) := by
    have hder (t : ℝ) (ht : t ∈ Set.uIcc u (1 / 2)) : HasDerivAt (fun x => -sawtoothRem N x)
        (Real.sin (M * Real.pi * t) / Real.sin (Real.pi * t)) t :=
      (hasDerivAt_sawtoothRem N t).fun_neg.congr_deriv <| by
        rw [neg_neg, eq_div_iff (hsin_pos t ht).ne']; exact dirichlet_kernel_mul_sin N t
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((hcsin (M * Real.pi)).div (hcsin Real.pi) fun t ht => (hsin_pos t ht).ne').intervalIntegrable
    linarith [sawtoothRem_half N]
  let U (t : ℝ) := (Real.sin (Real.pi * t))⁻¹
  let U' (t : ℝ) := -(Real.pi * Real.cos (Real.pi * t)) / (Real.sin (Real.pi * t)) ^ 2
  let V (t : ℝ) := -Real.cos (M * Real.pi * t) / (M * Real.pi)
  have hU (t : ℝ) (ht : t ∈ Set.uIcc u (1 / 2)) : HasDerivAt U (U' t) t :=
    (((Real.hasDerivAt_sin _).comp t
      ((hasDerivAt_id t).const_mul Real.pi |>.congr_deriv (mul_one _))).inv
      (hsin_pos t ht).ne').congr_deriv (by dsimp only [U', Function.comp_apply, id_eq]; ring)
  have hV (t : ℝ) (_ : t ∈ Set.uIcc u (1 / 2)) : HasDerivAt V (Real.sin (M * Real.pi * t)) t :=
    (((Real.hasDerivAt_cos _).comp t
      ((hasDerivAt_id t).const_mul (M * Real.pi) |>.congr_deriv (mul_one _))).fun_neg.div_const
      (M * Real.pi)).congr_deriv
      (by rw [id_eq, neg_mul, neg_neg, mul_div_cancel_right₀ _ hMpi_pos.ne'])
  have hU'_cont : ContinuousOn U' (Set.uIcc u (1 / 2)) :=
    ((hccos Real.pi).const_mul Real.pi).neg.div ((hcsin Real.pi).pow 2)
      fun t ht => pow_ne_zero 2 (hsin_pos t ht).ne'
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hU hV
    hU'_cont.intervalIntegrable (hcsin (M * Real.pi)).intervalIntegrable
  have hrep2 : sawtoothRem N u =
      U (1 / 2) * V (1 / 2) - U u * V u - ∫ t in u..(1 / 2 : ℝ), U' t * V t := by
    rw [hrep, ← hibp]; exact intervalIntegral.integral_congr fun t _ => by dsimp only [U]; ring
  have hsin_u_pos : 0 < Real.sin (Real.pi * u) := hsin_pos u Set.left_mem_uIcc
  have hV_le : ∀ t, |V t| ≤ 1 / (M * Real.pi) := fun t => by
    dsimp only [V]; rw [abs_div, abs_neg, abs_of_pos hMpi_pos]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hMpi_pos.le
  have hU_half : U (1 / 2) = 1 := by
    dsimp only [U]; rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two, inv_one]
  have hbd1 : |U (1 / 2) * V (1 / 2)| ≤ 1 / (M * Real.pi * Real.sin (Real.pi * u)) := by
    rw [hU_half, one_mul]
    exact (hV_le _).trans <| (div_le_div_iff₀ hMpi_pos (mul_pos hMpi_pos hsin_u_pos)).mpr
      (by nlinarith [Real.sin_le_one (Real.pi * u)])
  have hbd2 : |U u * V u| ≤ 1 / (M * Real.pi * Real.sin (Real.pi * u)) := by
    rw [abs_mul, show |U u| = (Real.sin (Real.pi * u))⁻¹ from abs_of_pos (inv_pos.mpr hsin_u_pos)]
    exact (mul_le_mul_of_nonneg_left (hV_le u) (by positivity)).trans_eq (by field_simp)
  have hU'_np : ∀ t ∈ Set.Icc u (1 / 2), U' t ≤ 0 := fun t ht =>
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr <| mul_nonneg hpi_pos.le <|
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩) (sq_nonneg _)
  have hint_bd : |∫ t in u..(1 / 2 : ℝ), U' t * V t| ≤
      1 / (M * Real.pi * Real.sin (Real.pi * u)) := by
    have hV_cont : ContinuousOn V (Set.uIcc u (1 / 2)) := ((hccos (M * Real.pi)).neg).div_const _
    have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun t => U' t * V t) hu1
    rw [Real.norm_eq_abs] at hn
    have h1 : |∫ t in u..(1 / 2 : ℝ), U' t * V t| ≤
        ∫ t in u..(1 / 2 : ℝ), (1 / (M * Real.pi)) * (-U' t) :=
      hn.trans <| intervalIntegral.integral_mono_on hu1
        (hU'_cont.mul hV_cont).norm.intervalIntegrable
        (hU'_cont.neg.const_mul _).intervalIntegrable fun t ht => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos (hU'_np t ht)]
          nlinarith [hV_le t, hU'_np t ht]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hU hU'_cont.intervalIntegrable, hU_half] at h1
    exact h1.trans <| (mul_le_mul_of_nonneg_left (by linarith : -(1 - U u) ≤ U u)
      (by positivity)).trans_eq (by dsimp only [U]; field_simp)
  have hrem_le : |sawtoothRem N u| ≤ 3 / (M * Real.pi * Real.sin (Real.pi * u)) := by
    rw [hrep2]
    linarith [abs_sub (U (1 / 2) * V (1 / 2) - U u * V u) (∫ t in u..(1 / 2 : ℝ), U' t * V t),
      abs_sub (U (1 / 2) * V (1 / 2)) (U u * V u), hbd1, hbd2, hint_bd,
      show 1 / (M * Real.pi * Real.sin (Real.pi * u)) + 1 / (M * Real.pi * Real.sin (Real.pi * u)) +
        1 / (M * Real.pi * Real.sin (Real.pi * u)) = 3 / (M * Real.pi * Real.sin (Real.pi * u)) by
        ring]
  have hsin_ge : 2 * u ≤ Real.sin (Real.pi * u) := by
    have h := Real.mul_le_sin (x := Real.pi * u) (by positivity) (by nlinarith)
    linarith [show 2 / Real.pi * (Real.pi * u) = 2 * u by field_simp]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  calc |sawtoothRem N u| ≤ 3 / (M * Real.pi * (2 * u)) :=
        hrem_le.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr))
    _ ≤ 1 / (2 * (N : ℝ) * u) := (div_le_div_iff₀ (by positivity) (by positivity)).mpr <| by
        have hM6 : 6 * (N : ℝ) ≤ M * Real.pi := by dsimp only [M]; nlinarith [Real.pi_gt_three]
        nlinarith
private lemma abs_sawtoothRem_le_three_halves {N : ℕ} (hN : 1 ≤ N) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1 / 2) : |sawtoothRem N u| ≤ 3 / 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  by_cases hsmall : u ≤ 1 / (2 * (N : ℝ))
  · unfold sawtoothRem sawtoothSineSum
    have h1 : |1 / 2 - u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : |∑ n ∈ Finset.Icc 1 N,
        Real.sin (2 * Real.pi * (n : ℝ) * u) / (Real.pi * (n : ℝ))| ≤ 1 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum (g := fun _ => 2 * u) fun n hn => ?_).trans ?_
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by linarith [(Finset.mem_Icc.mp hn).1])
        have hden : 0 < Real.pi * (n : ℝ) := mul_pos Real.pi_pos hn_pos
        rw [abs_div, abs_of_pos hden]
        exact (div_le_div_of_nonneg_right Real.abs_sin_le_abs hden.le).trans_eq
          (by rw [abs_of_pos (by positivity)]; field_simp)
      · simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ))).mp hsmall]
    linarith [abs_sub (1 / 2 - u) (∑ n ∈ Finset.Icc 1 N,
      Real.sin (2 * Real.pi * (n : ℝ) * u) / (Real.pi * (n : ℝ)))]
  · push Not at hsmall; have hprod : 1 < 2 * (N : ℝ) * u := by
      linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * N)).mp hsmall]
    linarith [abs_sawtoothRem_le_inv hN hu0 hu1, (div_le_one (by linarith)).mpr hprod.le]
theorem sawtooth_fourier_bound {N₀ : ℕ} (hN : 1 ≤ N₀) (x : ℝ) :
    ‖((1 / 2 - Int.fract x : ℝ) : ℂ) - sawtoothFourierSum N₀ x‖ ≤
      2 / (1 + (N₀ : ℝ) * distZ x) := by
  rw [sawtoothFourierSum_eq_real, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  set u : ℝ := Int.fract x; have hu0 : 0 ≤ u := Int.fract_nonneg x
  have hu1 : u < 1 := Int.fract_lt_one x
  have hper : sawtoothSineSum N₀ x = sawtoothSineSum N₀ u :=
    Finset.sum_congr rfl fun n _ => congrArg (· / _) <| by
      rw [show x = u + (⌊x⌋ : ℝ) from (Int.fract_add_floor x).symm, mul_add,
        show 2 * Real.pi * (n : ℝ) * (⌊x⌋ : ℝ) = ((n * ⌊x⌋ : ℤ) : ℝ) * (2 * Real.pi) by
          push_cast; ring, Real.sin_add_int_mul_two_pi]
  rw [hper, show distZ x = min u (1 - u) from rfl]
  change |sawtoothRem N₀ u| ≤ 2 / (1 + (N₀ : ℝ) * min u (1 - u))
  have hmin_nn : 0 ≤ min u (1 - u) := le_min hu0 (by linarith); rw [le_div_iff₀ (by positivity)]
  have hhalf : ∀ v : ℝ, 0 < v → v ≤ 1 / 2 → |sawtoothRem N₀ v| * (1 + (N₀ : ℝ) * v) ≤ 2 := by
    intro v hv0 hv1; have hN_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (show 0 < N₀ by omega)
    have hmul := mul_le_mul_of_nonneg_left (abs_sawtoothRem_le_inv hN hv0 hv1)
      (by positivity : (0 : ℝ) ≤ (N₀ : ℝ) * v)
    rw [show (N₀ : ℝ) * v * (1 / (2 * (N₀ : ℝ) * v)) = 1 / 2 by field_simp] at hmul
    nlinarith [abs_sawtoothRem_le_three_halves hN hv0 hv1]
  rcases eq_or_lt_of_le hu0 with hu_zero | hu_pos
  · rw [← hu_zero, show sawtoothRem N₀ 0 = 1 / 2 by unfold sawtoothRem sawtoothSineSum; simp]
    norm_num
  · rcases le_or_gt u (1 / 2) with hle | hgt
    · rw [min_eq_left (by linarith)]; exact hhalf u hu_pos hle
    · rw [min_eq_right (by linarith), ← neg_neg (sawtoothRem N₀ u), abs_neg,
        ← sawtoothRem_one_sub N₀ u]; exact hhalf (1 - u) (by linarith) (by linarith)
theorem sawtooth_fourier_bound_split {N₀ : ℕ} (hN : 1 ≤ N₀) {η : ℝ} (hη : 0 < η) (x : ℝ) :
    ‖((1 / 2 - Int.fract x : ℝ) : ℂ) - sawtoothFourierSum N₀ x‖ ≤
      2 * (if distZ x ≤ η then (1 : ℝ) else 0) + 2 / ((N₀ : ℝ) * η) := by
  have hbase := sawtooth_fourier_bound hN x; have hdist_nn : 0 ≤ distZ x := distZ_nonneg x
  have hN_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (show 0 < N₀ by omega)
  by_cases hle : distZ x ≤ η
  · rw [if_pos hle, mul_one]
    linarith [(div_le_iff₀ (by positivity)).mpr (by nlinarith : (2 : ℝ) ≤ 2 * (1 + N₀ * distZ x)),
      show (0 : ℝ) ≤ 2 / (N₀ * η) by positivity]
  · rw [if_neg hle, mul_zero, zero_add]
    exact hbase.trans <| div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
theorem norm_sawtoothFourierSum_le {N₀ : ℕ} (hN : 1 ≤ N₀) (x : ℝ) :
    ‖sawtoothFourierSum N₀ x‖ ≤ 5 / 2 := by
  have herr := sawtooth_fourier_bound hN x; have hdist_nn : 0 ≤ distZ x := distZ_nonneg x
  have h1 : 2 / (1 + (N₀ : ℝ) * distZ x) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have h2 : ‖((1 / 2 - Int.fract x : ℝ) : ℂ)‖ ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [Int.fract_lt_one x], by linarith [Int.fract_nonneg x]⟩
  have htri := norm_sub_le ((1 / 2 - Int.fract x : ℝ) : ℂ)
    (((1 / 2 - Int.fract x : ℝ) : ℂ) - sawtoothFourierSum N₀ x)
  rw [sub_sub_cancel] at htri; linarith
def hermiteP0 (u : ℝ) : ℝ := 35 * u ^ 4 - 84 * u ^ 5 + 70 * u ^ 6 - 20 * u ^ 7
def hermiteP1 (u : ℝ) : ℝ := 140 * u ^ 3 - 420 * u ^ 4 + 420 * u ^ 5 - 140 * u ^ 6
def hermiteP2 (u : ℝ) : ℝ := 420 * u ^ 2 - 1680 * u ^ 3 + 2100 * u ^ 4 - 840 * u ^ 5
def hermiteP3 (u : ℝ) : ℝ := 840 * u - 5040 * u ^ 2 + 8400 * u ^ 3 - 4200 * u ^ 4
noncomputable def hermiteRamp (u : ℝ) : ℝ := if u ≤ 0 then 0 else if u ≤ 1 then hermiteP0 u else 1
noncomputable def hermiteRamp1 (u : ℝ) : ℝ := if u ≤ 0 then 0 else if u ≤ 1 then hermiteP1 u else 0
noncomputable def hermiteRamp2 (u : ℝ) : ℝ := if u ≤ 0 then 0 else if u ≤ 1 then hermiteP2 u else 0
noncomputable def hermiteRamp3 (u : ℝ) : ℝ := if u ≤ 0 then 0 else if u ≤ 1 then hermiteP3 u else 0
private lemma hasDerivAt_if_le {f g f' g' : ℝ → ℝ} {a : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hfg : f a = g a) (hf'g' : f' a = g' a) (u : ℝ) :
    HasDerivAt (fun x => if x ≤ a then f x else g x) (if u ≤ a then f' u else g' u) u := by
  let h : ℝ → ℝ := fun x => if x ≤ a then f x else g x; change HasDerivAt h _ u
  rcases lt_trichotomy u a with hlt | rfl | hgt
  · rw [if_pos hlt.le]; refine (hf u).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with x hx; exact if_pos (le_of_lt (Set.mem_Iio.mp hx))
  · rw [if_pos le_rfl]
    have hl : HasDerivWithinAt h (f' u) (Set.Iic u) u :=
      (hf u).hasDerivWithinAt.congr (fun x hx => if_pos (Set.mem_Iic.mp hx)) (if_pos le_rfl)
    have hr : HasDerivWithinAt h (f' u) (Set.Ici u) u := by
      have hg' := (hg u).hasDerivWithinAt (s := Set.Ici u); rw [← hf'g'] at hg'
      refine hg'.congr (fun x hx => ?_) (by simp [h, hfg])
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hxp
      · simp [h, hfg]
      · exact if_neg (not_le.mpr hxp)
    exact (hl.union hr).hasDerivAt (by rw [Set.Iic_union_Ici]; exact Filter.univ_mem)
  · rw [if_neg (not_le.mpr hgt)]; refine (hg u).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with x hx; exact if_neg (not_le.mpr (Set.mem_Ioi.mp hx))
private lemma hasDerivAt_piecewise_01 {p p' : ℝ → ℝ} {c0 c1 : ℝ} (hp : ∀ u, HasDerivAt p (p' u) u)
    (hp0 : p 0 = c0) (hp1 : p 1 = c1) (hp'0 : p' 0 = 0) (hp'1 : p' 1 = 0) (u : ℝ) :
    HasDerivAt (fun x => if x ≤ 0 then c0 else if x ≤ 1 then p x else c1)
      (if u ≤ 0 then 0 else if u ≤ 1 then p' u else 0) u :=
  hasDerivAt_if_le (fun x => hasDerivAt_const x c0)
    (hasDerivAt_if_le hp (fun x => hasDerivAt_const x c1) hp1 hp'1)
    (by simp [hp0]) (by simp [hp'0]) u
private lemma hasDerivAt_hermiteP0 (u : ℝ) : HasDerivAt hermiteP0 (hermiteP1 u) u := by
  unfold hermiteP0 hermiteP1; exact (((((hasDerivAt_pow 4 u).const_mul 35).fun_sub
    ((hasDerivAt_pow 5 u).const_mul 84)).fun_add ((hasDerivAt_pow 6 u).const_mul 70)).fun_sub
    ((hasDerivAt_pow 7 u).const_mul 20)).congr_deriv (by ring)
private lemma hasDerivAt_hermiteP1 (u : ℝ) : HasDerivAt hermiteP1 (hermiteP2 u) u := by
  unfold hermiteP1 hermiteP2; exact (((((hasDerivAt_pow 3 u).const_mul 140).fun_sub
    ((hasDerivAt_pow 4 u).const_mul 420)).fun_add ((hasDerivAt_pow 5 u).const_mul 420)).fun_sub
    ((hasDerivAt_pow 6 u).const_mul 140)).congr_deriv (by ring)
private lemma hasDerivAt_hermiteP2 (u : ℝ) : HasDerivAt hermiteP2 (hermiteP3 u) u := by
  unfold hermiteP2 hermiteP3; exact (((((hasDerivAt_pow 2 u).const_mul 420).fun_sub
    ((hasDerivAt_pow 3 u).const_mul 1680)).fun_add ((hasDerivAt_pow 4 u).const_mul 2100)).fun_sub
    ((hasDerivAt_pow 5 u).const_mul 840)).congr_deriv (by ring)
private lemma hasDerivAt_hermiteRamp (u : ℝ) : HasDerivAt hermiteRamp (hermiteRamp1 u) u :=
  hasDerivAt_piecewise_01 hasDerivAt_hermiteP0 (by norm_num [hermiteP0]) (by norm_num [hermiteP0])
    (by norm_num [hermiteP1]) (by norm_num [hermiteP1]) u
private lemma hasDerivAt_hermiteRamp1 (u : ℝ) : HasDerivAt hermiteRamp1 (hermiteRamp2 u) u :=
  hasDerivAt_piecewise_01 hasDerivAt_hermiteP1 (by norm_num [hermiteP1]) (by norm_num [hermiteP1])
    (by norm_num [hermiteP2]) (by norm_num [hermiteP2]) u
private lemma hasDerivAt_hermiteRamp2 (u : ℝ) : HasDerivAt hermiteRamp2 (hermiteRamp3 u) u :=
  hasDerivAt_piecewise_01 hasDerivAt_hermiteP2 (by norm_num [hermiteP2]) (by norm_num [hermiteP2])
    (by norm_num [hermiteP3]) (by norm_num [hermiteP3]) u
private lemma continuous_hermiteRamp3 : Continuous hermiteRamp3 := by
  have heq : hermiteRamp3 = fun u => hermiteP3 (max 0 (min u 1)) := funext fun u => by
    unfold hermiteRamp3; split_ifs with h1 h2
    · rw [min_eq_left (by linarith), max_eq_left h1]; norm_num [hermiteP3]
    · rw [min_eq_left h2, max_eq_right (by linarith)]
    · rw [min_eq_right (by linarith), max_eq_right zero_le_one]; norm_num [hermiteP3]
  rw [heq]; unfold hermiteP3; fun_prop
lemma deriv_hermiteRamp : deriv hermiteRamp = hermiteRamp1 :=
  funext fun u => (hasDerivAt_hermiteRamp u).deriv
lemma deriv_hermiteRamp1 : deriv hermiteRamp1 = hermiteRamp2 :=
  funext fun u => (hasDerivAt_hermiteRamp1 u).deriv
lemma deriv_hermiteRamp2 : deriv hermiteRamp2 = hermiteRamp3 :=
  funext fun u => (hasDerivAt_hermiteRamp2 u).deriv
lemma contDiff_hermiteRamp : ContDiff ℝ 3 hermiteRamp :=
  contDiff_succ_iff_deriv.mpr ⟨fun u => (hasDerivAt_hermiteRamp u).differentiableAt, by simp,
    deriv_hermiteRamp.symm ▸ contDiff_succ_iff_deriv.mpr
      ⟨fun u => (hasDerivAt_hermiteRamp1 u).differentiableAt, by simp,
        deriv_hermiteRamp1.symm ▸ contDiff_succ_iff_deriv.mpr
          ⟨fun u => (hasDerivAt_hermiteRamp2 u).differentiableAt, by simp,
            deriv_hermiteRamp2.symm ▸ contDiff_zero.mpr continuous_hermiteRamp3⟩⟩⟩
lemma hermiteRamp_nonneg (u : ℝ) : 0 ≤ hermiteRamp u := by
  unfold hermiteRamp; split_ifs with h1 h2; · rfl
  · have hu : 0 ≤ u := (by linarith); have h1u : 0 ≤ 1 - u := by linarith
    rw [show hermiteP0 u = u ^ 4 * (1 + 4 * (1 - u) + 10 * (1 - u) ^ 2 + 20 * (1 - u) ^ 3)
      by unfold hermiteP0; ring]; positivity
  · exact zero_le_one
lemma hermiteRamp_le_one (u : ℝ) : hermiteRamp u ≤ 1 := by
  unfold hermiteRamp; split_ifs with h1 h2; · exact zero_le_one
  · have hu : 0 ≤ u := (by linarith); have h1u : 0 ≤ 1 - u := by linarith
    linarith [show 0 ≤ (1 - u) ^ 4 * (1 + 4 * u + 10 * u ^ 2 + 20 * u ^ 3) by positivity,
      show 1 - hermiteP0 u = (1 - u) ^ 4 * (1 + 4 * u + 10 * u ^ 2 + 20 * u ^ 3)
        by unfold hermiteP0; ring]
  · rfl
lemma hermiteRamp_eq_zero_of_le {u : ℝ} (h : u ≤ 0) : hermiteRamp u = 0 := by simp [hermiteRamp, h]
lemma hermiteRamp_eq_one_of_ge {u : ℝ} (h : 1 ≤ u) : hermiteRamp u = 1 := by
  unfold hermiteRamp; rw [if_neg (by linarith)]; rcases eq_or_lt_of_le h with rfl | hgt
  · norm_num [hermiteP0]
  · rw [if_neg (not_le.mpr hgt)]
lemma abs_iteratedDeriv_hermiteRamp_le {k : ℕ} (hk : k ≤ 3) (u : ℝ) :
    |iteratedDeriv k hermiteRamp u| ≤ 20000 := by
  have d1 : iteratedDeriv 1 hermiteRamp = hermiteRamp1 := iteratedDeriv_one.trans deriv_hermiteRamp
  have d2 : iteratedDeriv 2 hermiteRamp = hermiteRamp2 := by
    rw [iteratedDeriv_succ, d1, deriv_hermiteRamp1]
  have d3 : iteratedDeriv 3 hermiteRamp = hermiteRamp3 := by
    rw [iteratedDeriv_succ, d2, deriv_hermiteRamp2]
  have hp : ¬ u ≤ 0 → u ≤ 1 → ∀ n : ℕ, 0 ≤ u ^ n ∧ u ^ n ≤ 1 := fun h0 h1 n =>
    ⟨pow_nonneg (by linarith) n, pow_le_one₀ (by linarith) h1⟩
  interval_cases k
  · rw [iteratedDeriv_zero, abs_of_nonneg (hermiteRamp_nonneg u)]; linarith [hermiteRamp_le_one u]
  · rw [d1]; unfold hermiteRamp1 hermiteP1; split_ifs with h1 h2 <;> try norm_num
    have p := hp h1 h2; rw [abs_le]
    exact ⟨by linarith [(p 3).1, (p 4).2, (p 5).1, (p 6).2],
      by linarith [(p 3).2, (p 4).1, (p 5).2, (p 6).1]⟩
  · rw [d2]; unfold hermiteRamp2 hermiteP2; split_ifs with h1 h2 <;> try norm_num
    have p := hp h1 h2; rw [abs_le]
    exact ⟨by linarith [(p 2).1, (p 3).2, (p 4).1, (p 5).2],
      by linarith [(p 2).2, (p 3).1, (p 4).2, (p 5).1]⟩
  · rw [d3]; unfold hermiteRamp3 hermiteP3; split_ifs with h1 h2 <;> try norm_num
    have p := hp h1 h2; rw [abs_le]
    exact ⟨by linarith [(p 2).2, (p 3).1, (p 4).2], by linarith [(p 2).1, (p 3).2, (p 4).1]⟩
noncomputable def smoothBump (η : ℝ) (x : ℝ) : ℝ :=
  hermiteRamp (η⁻¹ * x + 2) * hermiteRamp ((-η⁻¹) * x + 2)
lemma smoothBump_nonneg (η x : ℝ) : 0 ≤ smoothBump η x :=
  mul_nonneg (hermiteRamp_nonneg _) (hermiteRamp_nonneg _)
lemma smoothBump_le_one (η x : ℝ) : smoothBump η x ≤ 1 :=
  (mul_le_mul (hermiteRamp_le_one _) (hermiteRamp_le_one _) (hermiteRamp_nonneg _)
    zero_le_one).trans_eq (one_mul 1)
lemma smoothBump_eq_one {η x : ℝ} (hη : 0 < η) (hx : |x| ≤ η) : smoothBump η x = 1 := by
  rw [abs_le] at hx; unfold smoothBump
  have h1 := mul_le_mul_of_nonneg_left hx.1 (inv_nonneg.mpr hη.le)
  have h2 := mul_le_mul_of_nonneg_left hx.2 (inv_nonneg.mpr hη.le)
  rw [mul_neg, inv_mul_cancel₀ hη.ne'] at h1; rw [inv_mul_cancel₀ hη.ne'] at h2
  rw [hermiteRamp_eq_one_of_ge (by linarith), hermiteRamp_eq_one_of_ge (by linarith), mul_one]
lemma smoothBump_eq_zero {η x : ℝ} (hη : 0 < η) (hx : 2 * η ≤ |x|) : smoothBump η x = 0 := by
  unfold smoothBump; rcases le_abs.mp hx with hpos | hneg
  · have h := mul_le_mul_of_nonneg_left hpos (inv_nonneg.mpr hη.le)
    rw [show η⁻¹ * (2 * η) = 2 by field_simp] at h
    rw [hermiteRamp_eq_zero_of_le (show (-η⁻¹) * x + 2 ≤ 0 by linarith), mul_zero]
  · have h := mul_le_mul_of_nonneg_left (show x ≤ -(2 * η) by linarith) (inv_nonneg.mpr hη.le)
    rw [show η⁻¹ * -(2 * η) = -2 by field_simp] at h
    rw [hermiteRamp_eq_zero_of_le (show η⁻¹ * x + 2 ≤ 0 by linarith), zero_mul]
lemma contDiff_smoothBump (η : ℝ) : ContDiff ℝ 3 (smoothBump η) :=
  (contDiff_hermiteRamp.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).mul
    (contDiff_hermiteRamp.comp ((contDiff_const.mul contDiff_id).add contDiff_const))
lemma abs_iteratedDeriv_smoothBump_le {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) {k : ℕ} (hk : k ≤ 3)
    (x : ℝ) : |iteratedDeriv k (smoothBump η) x| ≤ 3200000000 / η ^ 3 := by
  let f (t : ℝ) := hermiteRamp (η⁻¹ * t + 2); let g (t : ℝ) := hermiteRamp ((-η⁻¹) * t + 2)
  have hcd (c : ℝ) : ContDiff ℝ 3 (fun t => hermiteRamp (c * t + 2)) :=
    contDiff_hermiteRamp.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hcomp (c : ℝ) (i : ℕ) (hi : i ≤ 3) :
      |iteratedDeriv i (fun t => hermiteRamp (c * t + 2)) x| ≤ |c| ^ i * 20000 := by
    have hshift : ContDiff ℝ i (fun t => hermiteRamp (t + 2)) :=
      (contDiff_hermiteRamp.of_le (by exact_mod_cast hi)).comp (contDiff_id.add contDiff_const)
    rw [congr_fun (iteratedDeriv_comp_const_mul hshift c) x,
      congr_fun (iteratedDeriv_comp_add_const i hermiteRamp 2) (c * x), abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (abs_iteratedDeriv_hermiteRamp_le hi _) (by positivity)
  change |iteratedDeriv k (f * g) x| ≤ _
  rw [iteratedDeriv_mul (((hcd η⁻¹).of_le (by exact_mod_cast hk)).contDiffAt)
    (((hcd (-η⁻¹)).of_le (by exact_mod_cast hk)).contDiffAt)]
  have hinv_k : (η⁻¹) ^ k ≤ (η⁻¹) ^ 3 := pow_le_pow_right₀ ((one_le_inv₀ hη).mpr hη1) hk
  have h2k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) hk
  refine (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum (g := fun i => (k.choose i : ℝ) * ((η⁻¹) ^ k * 400000000))
      fun i hi => ?_).trans ?_
  · have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [abs_mul, abs_mul, Nat.abs_cast, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hf_i := hcomp η⁻¹ i (by omega); have hg_i := hcomp (-η⁻¹) (k - i) (by omega)
    rw [abs_of_pos (inv_pos.mpr hη)] at hf_i; rw [abs_neg, abs_of_pos (inv_pos.mpr hη)] at hg_i
    exact (mul_le_mul hf_i hg_i (abs_nonneg _) (by positivity)).trans_eq
      (by rw [show ((η⁻¹) ^ i * 20000) * ((η⁻¹) ^ (k - i) * 20000) =
            ((η⁻¹) ^ i * (η⁻¹) ^ (k - i)) * (400000000 : ℝ) by ring,
          ← pow_add, Nat.add_sub_of_le hik])
  · rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    exact (by gcongr : (2 : ℝ) ^ k * ((η⁻¹) ^ k * 400000000) ≤
      (2 : ℝ) ^ 3 * ((η⁻¹) ^ 3 * 400000000)).trans_eq (by rw [inv_pow]; ring)
noncomputable def periodicBump (η : ℝ) (x : ℝ) : ℝ := smoothBump η (x - round x)
lemma periodicBump_nonneg (η x : ℝ) : 0 ≤ periodicBump η x := smoothBump_nonneg η _
lemma periodicBump_le_one (η x : ℝ) : periodicBump η x ≤ 1 := smoothBump_le_one η _
lemma periodicBump_add_one (η x : ℝ) : periodicBump η (x + 1) = periodicBump η x := by
  unfold periodicBump; rw [round_add_one]; push_cast; congr 1; ring
lemma periodicBump_add_int (η x : ℝ) (k : ℤ) : periodicBump η (x + k) = periodicBump η x := by
  unfold periodicBump; rw [round_add_intCast]; push_cast; congr 1; ring
lemma periodicBump_eq_one_of_distZ_le {η x : ℝ} (hη : 0 < η) (hx : distZ x ≤ η) :
    periodicBump η x = 1 := smoothBump_eq_one hη (distZ_eq_abs_sub_round x ▸ hx)
lemma periodicBump_eq_zero_of_distZ_ge {η x : ℝ} (hη : 0 < η) (hx : 2 * η ≤ distZ x) :
    periodicBump η x = 0 := smoothBump_eq_zero hη (distZ_eq_abs_sub_round x ▸ hx)
private lemma periodicBump_eventuallyEq_local {η : ℝ} (hη : 0 < η) (hη5 : η ≤ 1 / 5) (x₀ : ℝ) :
    (∃ k : ℤ, periodicBump η =ᶠ[nhds x₀] fun x => smoothBump η (x - (k : ℝ))) ∨
    (periodicBump η =ᶠ[nhds x₀] fun _ => (0 : ℝ)) := by
  by_cases hnear : distZ x₀ < 9 / 20
  · left; refine ⟨round x₀, ?_⟩; rw [distZ_eq_abs_sub_round] at hnear
    filter_upwards [Ioo_mem_nhds (by linarith [abs_lt.mp hnear] : (round x₀ : ℝ) - 1 / 2 < x₀)
      (by linarith [abs_lt.mp hnear] : x₀ < (round x₀ : ℝ) + 1 / 2)] with x hx
    simp [periodicBump, round_eq_iff.mpr ⟨hx.1.le, hx.2⟩]
  · right; push Not at hnear
    filter_upwards [Ioo_mem_nhds (by linarith : x₀ - 1 / 40 < x₀)
      (by linarith : x₀ < x₀ + 1 / 40)] with x hx
    apply periodicBump_eq_zero_of_distZ_ge hη; rw [distZ_eq_abs_sub_round] at hnear ⊢
    have htri := abs_add_le (x₀ - x) (x - round x); rw [sub_add_sub_cancel] at htri
    have hdx : |x₀ - x| ≤ 1 / 40 := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    linarith [round_le x₀ (round x)]
lemma contDiff_periodicBump {η : ℝ} (hη : 0 < η) (hη5 : η ≤ 1 / 5) :
    ContDiff ℝ 3 (periodicBump η) := by
  rw [contDiff_iff_contDiffAt]; intro x₀
  rcases periodicBump_eventuallyEq_local hη hη5 x₀ with ⟨k, heq⟩ | heq
  · exact ((contDiff_smoothBump η).comp (contDiff_id.sub contDiff_const)).contDiffAt
      |>.congr_of_eventuallyEq heq
  · exact contDiffAt_const.congr_of_eventuallyEq heq
private lemma iteratedDeriv_const_succ_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (k : ℕ) (c : E) (x : ℝ) :
    iteratedDeriv (k + 1) (fun _ : ℝ => c) x = 0 := by
  induction k generalizing x with
  | zero => simp [iteratedDeriv_one]
  | succ k ih => rw [iteratedDeriv_succ, show iteratedDeriv (k + 1) (fun _ : ℝ => c) =
      fun _ => (0 : E) from funext ih, deriv_const']
lemma abs_iteratedDeriv_periodicBump_le {η : ℝ} (hη : 0 < η) (hη5 : η ≤ 1 / 5) {k : ℕ} (hk : k ≤ 3)
    (x : ℝ) : |iteratedDeriv k (periodicBump η) x| ≤ 3200000000 / η ^ 3 := by
  rcases periodicBump_eventuallyEq_local hη hη5 x with ⟨m, heq⟩ | heq
  · rw [heq.iteratedDeriv_eq k, congr_fun (iteratedDeriv_comp_sub_const k (smoothBump η) (m : ℝ)) x]
    exact abs_iteratedDeriv_smoothBump_le hη (by linarith) hk (x - m)
  · rw [heq.iteratedDeriv_eq k]; cases k with
    | zero => simp only [iteratedDeriv_zero, abs_zero]; positivity
    | succ k => rw [iteratedDeriv_const_succ_eq_zero k (0 : ℝ) x, abs_zero]; positivity
lemma iteratedDeriv_ofReal {n : ℕ} :
    ∀ k ≤ n, ∀ {f : ℝ → ℝ}, ContDiff ℝ n f → ∀ x : ℝ,
      iteratedDeriv k (fun t => (f t : ℂ)) x = ((iteratedDeriv k f x : ℝ) : ℂ) := by
  intro k; induction k generalizing n with
  | zero => intro _ _ _ x; simp
  | succ k ih =>
    intro hk f hf x; have hcd1 : ContDiff ℝ (k + 1) f := hf.of_le (by exact_mod_cast hk)
    rw [contDiff_succ_iff_deriv] at hcd1
    rw [iteratedDeriv_succ', iteratedDeriv_succ', show deriv (fun t : ℝ => (f t : ℂ)) =
      fun t => ((deriv f t : ℝ) : ℂ) from funext fun t => (hcd1.1 t).hasDerivAt.ofReal_comp.deriv]
    exact ih (n := k) le_rfl hcd1.2.2 x
def bumpConst : ℝ := 3200000000
lemma smoothPeriodic2D_periodicBump_fst {η : ℝ} (hη : 0 < η) (hη5 : η ≤ 1 / 5) :
    SmoothPeriodic2D (fun x _ => (periodicBump η x : ℂ)) (bumpConst / η ^ 3) where
  nonneg_B := by unfold bumpConst; positivity
  continuous_W := Complex.continuous_ofReal.comp
    ((contDiff_periodicBump hη hη5).continuous.comp continuous_fst)
  periodic_x := fun x _ => by simp [periodicBump_add_one]
  periodic_y := fun _ _ => rfl
  contDiff_x := fun _ => Complex.ofRealCLM.contDiff.comp (contDiff_periodicBump hη hη5)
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
      have hη3 : η ^ 3 ≤ 1 := pow_le_one₀ hη.le (by linarith)
      exact (periodicBump_le_one η x).trans <| (le_div_iff₀ (pow_pos hη 3)).mpr
        (by unfold bumpConst; nlinarith)
    | succ k =>
      rw [iteratedDeriv_const_succ_eq_zero k (periodicBump η x : ℂ) y, norm_zero]
      unfold bumpConst; positivity
lemma smoothPeriodic2D_periodicBump_snd {η : ℝ} (hη : 0 < η) (hη5 : η ≤ 1 / 5) :
    SmoothPeriodic2D (fun _ y => (periodicBump η y : ℂ)) (bumpConst / η ^ 3) :=
  let h := smoothPeriodic2D_periodicBump_fst hη hη5
  ⟨h.nonneg_B, h.continuous_W.comp continuous_swap, fun _ _ => rfl, fun x y => h.periodic_x y x,
    h.contDiff_y, h.contDiff_x, fun k hk x y => h.bound_y k hk y x,
    fun k hk x y => h.bound_x k hk y x⟩
lemma integral_periodicBump_unit_le {η : ℝ} (hη : 0 < η) (hη5 : η ≤ 1 / 5) :
    ∫ u in (0 : ℝ)..1, periodicBump η u ≤ 4 * η := by
  have hi (x y : ℝ) : IntervalIntegrable (periodicBump η) volume x y :=
    (contDiff_periodicBump hη hη5).continuous.intervalIntegrable x y
  have h1 : ∫ u in (0 : ℝ)..1, periodicBump η u = (∫ u in (0 : ℝ)..(2 * η), periodicBump η u) +
      (∫ u in (2 * η)..(1 - 2 * η), periodicBump η u) +
      (∫ u in (1 - 2 * η)..1, periodicBump η u) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hi 0 (2 * η)) (hi (2 * η) (1 - 2 * η)),
      intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 - 2 * η)) (hi (1 - 2 * η) 1)]
  have hmid : ∫ u in (2 * η)..(1 - 2 * η), periodicBump η u = 0 := by
    rw [← intervalIntegral.integral_zero (a := 2 * η) (b := 1 - 2 * η) (μ := volume)]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hfr : Int.fract u = u := Int.fract_eq_self.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    refine periodicBump_eq_zero_of_distZ_ge hη ?_
    simp only [distZ, hfr, le_min_iff]; exact ⟨hu.1, by linarith [hu.2]⟩
  have hbd (a b : ℝ) (hab : a ≤ b) : ∫ u in a..b, periodicBump η u ≤ b - a :=
    (intervalIntegral.integral_mono_on hab (hi a b) intervalIntegrable_const
      fun u _ => periodicBump_le_one η u).trans_eq (by simp)
  linarith [hbd 0 (2 * η) (by linarith), hbd (1 - 2 * η) 1 (by linarith)]
lemma integral_periodicBump_le {η a b : ℝ} (hη : 0 < η) (hη5 : η ≤ 1 / 5) (hab : a ≤ b) :
    ∫ u in a..b, periodicBump η u ≤ (b - a + 2) * (4 * η) := by
  have hi (x y : ℝ) : IntervalIntegrable (periodicBump η) volume x y :=
    (contDiff_periodicBump hη hη5).continuous.intervalIntegrable x y
  set k₀ : ℤ := ⌊a⌋; set k₁ : ℤ := ⌈b⌉
  have hk₀_le_a : (k₀ : ℝ) ≤ a := Int.floor_le a; have hb_le_k₁ : b ≤ (k₁ : ℝ) := Int.le_ceil b
  have hk₀_le_k₁ : k₀ ≤ k₁ := (by exact_mod_cast hk₀_le_a.trans (hab.trans hb_le_k₁))
  set m : ℕ := (k₁ - k₀).toNat
  have hm_eq : (k₀ : ℝ) + (m : ℝ) = (k₁ : ℝ) := by
    have : (m : ℤ) = k₁ - k₀ := Int.toNat_of_nonneg (by omega)
    exact_mod_cast (by omega : k₀ + (m : ℤ) = k₁)
  have henlarge : ∫ u in a..b, periodicBump η u ≤ ∫ u in (k₀ : ℝ)..(k₁ : ℝ), periodicBump η u := by
    have hn {x y : ℝ} (h : x ≤ y) : 0 ≤ ∫ u in x..y, periodicBump η u :=
      intervalIntegral.integral_nonneg h fun u _ => periodicBump_nonneg η u
    linarith [intervalIntegral.integral_add_adjacent_intervals (hi k₀ a) (hi a b),
      intervalIntegral.integral_add_adjacent_intervals (hi k₀ b) (hi b k₁),
      hn hk₀_le_a, hn hb_le_k₁]
  have hshift (n : ℕ) : ∫ u in (k₀ : ℝ)..((k₀ : ℝ) + (n : ℝ)), periodicBump η u ≤
      (n : ℝ) * (4 * η) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := intervalIntegral.integral_add_adjacent_intervals
        (hi (k₀ : ℝ) ((k₀ : ℝ) + (n : ℝ))) (hi ((k₀ : ℝ) + (n : ℝ)) ((k₀ : ℝ) + ((n + 1 : ℕ) : ℝ)))
      have hcomp := intervalIntegral.integral_comp_add_right
        (f := periodicBump η) (a := (0 : ℝ)) (b := 1) ((k₀ : ℝ) + (n : ℝ))
      have hcongr : ∫ u in (0 : ℝ)..1, periodicBump η (u + ((k₀ : ℝ) + (n : ℝ))) =
          ∫ u in (0 : ℝ)..1, periodicBump η u :=
        intervalIntegral.integral_congr fun u _ => by
          rw [show (k₀ : ℝ) + (n : ℝ) = ((k₀ + (n : ℤ) : ℤ) : ℝ) by push_cast; ring,
            periodicBump_add_int]
      rw [zero_add, add_comm 1 _, show ((k₀ : ℝ) + (n : ℝ)) + 1 =
        (k₀ : ℝ) + ((n + 1 : ℕ) : ℝ) by push_cast; ring] at hcomp
      push_cast at hs hcomp ⊢; linarith [integral_periodicBump_unit_le hη hη5]
  have hm_le : (m : ℝ) ≤ b - a + 2 := by linarith [Int.lt_floor_add_one a, Int.ceil_lt_add_one b]
  exact henlarge.trans <| (hm_eq ▸ hshift m).trans (by gcongr)
private lemma continuousOn_ofReal {s : Set ℝ} {f : ℝ → ℝ} (h : ContinuousOn f s) :
    ContinuousOn (fun t => (f t : ℂ)) s := Complex.continuous_ofReal.comp_continuousOn h
private lemma continuousOn_eChar {s : Set ℝ} {φ : ℝ → ℝ} (h : ContinuousOn φ s) :
    ContinuousOn (fun t => eChar (φ t)) s :=
  Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul (continuousOn_ofReal h))
private lemma continuousOn_of_hasDerivAt {s : Set ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ s, HasDerivAt f (f' t) t) : ContinuousOn f s :=
  fun t ht => (hf t ht).continuousAt.continuousWithinAt
theorem oscillatory_first_deriv_weighted {a b lam G G' : ℝ} {φ φ' φ'' g g' : ℝ → ℝ}
    (hab : a ≤ b) (hlam : 0 < lam) (hG : 0 ≤ G) (hG' : 0 ≤ G')
    (hφ : ∀ t ∈ Set.Icc a b, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ Set.Icc a b, HasDerivAt φ' (φ'' t) t) (hφ''_cont : ContinuousOn φ'' (Set.Icc a b))
    (hφ''_sign : (∀ t ∈ Set.Icc a b, 0 ≤ φ'' t) ∨ (∀ t ∈ Set.Icc a b, φ'' t ≤ 0))
    (hφ'_lb : ∀ t ∈ Set.Icc a b, lam ≤ |φ' t|)
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t) (hg'_cont : ContinuousOn g' (Set.Icc a b))
    (hg_ub : ∀ t ∈ Set.Icc a b, |g t| ≤ G) (hg'_ub : ∀ t ∈ Set.Icc a b, |g' t| ≤ G') :
    ‖∫ t in a..b, (g t : ℂ) * eChar (φ t)‖ ≤ (2 * G + (b - a) * G') / (Real.pi * lam) := by
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hφ'_ne (t : ℝ) (ht : t ∈ Set.Icc a b) : φ' t ≠ 0 := abs_pos.mp (hlam.trans_le (hφ'_lb t ht))
  have hφ'_ne_C (t : ℝ) (ht : t ∈ Set.Icc a b) : (φ' t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hφ'_ne t ht)
  have h2piI_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  let U (t : ℝ) : ℂ := (g t : ℂ) / (2 * Real.pi * Complex.I * (φ' t : ℂ))
  let U' (t : ℝ) : ℂ := ((g' t : ℂ) * (φ' t : ℂ) - (g t : ℂ) * (φ'' t : ℂ)) /
    (2 * Real.pi * Complex.I * ((φ' t : ℂ) ^ 2))
  let V (t : ℝ) : ℂ := eChar (φ t)
  let V' (t : ℝ) : ℂ := 2 * Real.pi * Complex.I * (φ' t : ℂ) * eChar (φ t)
  have hU (t : ℝ) (ht : t ∈ Set.uIcc a b) : HasDerivAt U (U' t) t := by
    rw [huIcc] at ht
    have hden_c : HasDerivAt (fun s => 2 * Real.pi * Complex.I * (φ' s : ℂ))
        (2 * Real.pi * Complex.I * (φ'' t : ℂ)) t := by
      simpa using ((hφ' t ht).ofReal_comp).const_mul (2 * Real.pi * Complex.I : ℂ)
    refine (((hg t ht).ofReal_comp).div hden_c
      (mul_ne_zero h2piI_ne (hφ'_ne_C t ht))).congr_deriv ?_
    dsimp only [U']; have := hφ'_ne_C t ht; field_simp
  have hV (t : ℝ) (ht : t ∈ Set.uIcc a b) : HasDerivAt V (V' t) t :=
    hasDerivAt_eChar (hφ t (huIcc ▸ ht))
  have hφ_cont := continuousOn_of_hasDerivAt hφ; have hφ'_cont := continuousOn_of_hasDerivAt hφ'
  have hg_cont := continuousOn_of_hasDerivAt hg
  have hU'_cont : ContinuousOn U' (Set.uIcc a b) := huIcc ▸ ContinuousOn.div
    (((continuousOn_ofReal hg'_cont).mul (continuousOn_ofReal hφ'_cont)).sub
      ((continuousOn_ofReal hg_cont).mul (continuousOn_ofReal hφ''_cont)))
    (continuousOn_const.mul ((continuousOn_ofReal hφ'_cont).pow 2))
    fun t ht => mul_ne_zero h2piI_ne (pow_ne_zero 2 (hφ'_ne_C t ht))
  have hV_cont : ContinuousOn V (Set.uIcc a b) := huIcc ▸ continuousOn_eChar hφ_cont
  have hV'_cont : ContinuousOn V' (Set.uIcc a b) :=
    huIcc ▸ (continuousOn_const.mul (continuousOn_ofReal hφ'_cont)).mul (continuousOn_eChar hφ_cont)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hU hV
    hU'_cont.intervalIntegrable hV'_cont.intervalIntegrable
  have hlhs : (∫ t in a..b, (g t : ℂ) * eChar (φ t)) =
      U b * V b - U a * V a - ∫ t in a..b, U' t * V t := by
    rw [← hibp]; refine intervalIntegral.integral_congr fun t ht => ?_
    dsimp only [U, V']; have := hφ'_ne_C t (huIcc ▸ ht); field_simp
  have h2piI : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have hU_bound (t : ℝ) (ht : t ∈ Set.Icc a b) : ‖U t * V t‖ ≤ G / (2 * Real.pi * lam) := by
    dsimp only [U, V]; rw [norm_mul, norm_eChar, mul_one, norm_div, norm_mul, h2piI,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (div_le_div_of_nonneg_right (hg_ub t ht) (by positivity)).trans
      (div_le_div_of_nonneg_left hG (by positivity)
        (mul_le_mul_of_nonneg_left (hφ'_lb t ht) (by positivity)))
  have hbd : ‖U b * V b - U a * V a‖ ≤ G / (Real.pi * lam) :=
    (norm_sub_le _ _).trans <| (add_le_add (hU_bound b ⟨hab, le_rfl⟩)
      (hU_bound a ⟨le_rfl, hab⟩)).trans_eq (by ring)
  have hterm2_cont : ContinuousOn (fun t => |φ'' t| / (φ' t) ^ 2) (Set.Icc a b) :=
    hφ''_cont.abs.div (hφ'_cont.pow 2) fun t ht => pow_ne_zero 2 (hφ'_ne t ht)
  have hnorm_int : ‖∫ t in a..b, U' t * V t‖ ≤
      ∫ t in a..b, (G' / (2 * Real.pi * lam) + G / (2 * Real.pi) * (|φ'' t| / (φ' t) ^ 2)) := by
    refine (intervalIntegral.norm_integral_le_integral_norm (f := fun t => U' t * V t) hab).trans
      (intervalIntegral.integral_mono_on hab (hU'_cont.mul hV_cont).norm.intervalIntegrable
        (continuousOn_const.add (continuousOn_const.mul hterm2_cont)
          |>.intervalIntegrable_of_Icc hab) fun t ht => ?_)
    dsimp only [U', V]; rw [norm_mul, norm_eChar, mul_one, norm_div, norm_mul, h2piI, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hnum : ‖(g' t : ℂ) * (φ' t : ℂ) - (g t : ℂ) * (φ'' t : ℂ)‖ ≤
        |g' t| * |φ' t| + |g t| * |φ'' t| :=
      (norm_sub_le _ _).trans_eq (by simp [Complex.norm_real])
    have habs_pos : 0 < |φ' t| := abs_pos.mpr (hφ'_ne t ht)
    refine (div_le_div_of_nonneg_right hnum (by positivity)).trans <| (?_ : _ =
      |g' t| / (2 * Real.pi * |φ' t|) + |g t| / (2 * Real.pi) * (|φ'' t| / (φ' t) ^ 2)).trans_le ?_
    · rw [show (φ' t) ^ 2 = |φ' t| * |φ' t| by rw [← sq_abs, sq]]
      field_simp [Real.pi_ne_zero, habs_pos.ne']
    · exact add_le_add ((div_le_div_of_nonneg_right (hg'_ub t ht) (by positivity)).trans
        (div_le_div_of_nonneg_left hG' (by positivity)
          (mul_le_mul_of_nonneg_left (hφ'_lb t ht) (by positivity))))
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hg_ub t ht) (by positivity))
          (by positivity))
  have hint_φ'' : ∫ t in a..b, |φ'' t| / (φ' t) ^ 2 ≤ 2 / lam := by
    have hftc : ∫ t in a..b, φ'' t / (φ' t) ^ 2 = (φ' a)⁻¹ - (φ' b)⁻¹ := by
      have hder (t : ℝ) (ht : t ∈ Set.uIcc a b) : HasDerivAt (fun s => -(φ' s)⁻¹)
          (φ'' t / (φ' t) ^ 2) t :=
        ((hφ' t (huIcc ▸ ht)).inv (hφ'_ne t (huIcc ▸ ht))).fun_neg.congr_deriv (by ring)
      have hcont : ContinuousOn (fun t => φ'' t / (φ' t) ^ 2) (Set.uIcc a b) :=
        huIcc ▸ hφ''_cont.div (hφ'_cont.pow 2) fun t ht => pow_ne_zero 2 (hφ'_ne t ht)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]; ring
    have hinv {t : ℝ} (ht : t ∈ Set.Icc a b) : |(φ' t)⁻¹| ≤ 1 / lam := by
      rw [abs_inv, one_div]; exact inv_anti₀ hlam (hφ'_lb t ht)
    have habs_inv : |(φ' a)⁻¹ - (φ' b)⁻¹| ≤ 2 / lam := by
      linarith [abs_sub (φ' a)⁻¹ (φ' b)⁻¹, hinv ⟨le_rfl, hab⟩, hinv ⟨hab, le_rfl⟩,
        show 1 / lam + 1 / lam = 2 / lam by ring]
    rcases hφ''_sign with hpos | hneg
    · rw [intervalIntegral.integral_congr fun t ht => by rw [abs_of_nonneg (hpos t (huIcc ▸ ht))],
        hftc]; exact (le_abs_self _).trans habs_inv
    · rw [show (∫ t in a..b, |φ'' t| / (φ' t) ^ 2) = -(∫ t in a..b, φ'' t / (φ' t) ^ 2) by
        rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun t ht => by
          rw [abs_of_nonpos (hneg t (huIcc ▸ ht)), neg_div], hftc]
      exact (neg_le_abs _).trans habs_inv
  rw [intervalIntegral.integral_add intervalIntegrable_const
      ((hterm2_cont.intervalIntegrable_of_Icc hab).const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul] at hnorm_int
  have hmul : G / (2 * Real.pi) * (∫ t in a..b, |φ'' t| / (φ' t) ^ 2) ≤ G / (Real.pi * lam) :=
    (mul_le_mul_of_nonneg_left hint_φ'' (by positivity)).trans_eq (by field_simp)
  have hhalf : (b - a) * (G' / (2 * Real.pi * lam)) ≤ (b - a) * G' / (Real.pi * lam) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hab) hG')
      (by positivity) (by nlinarith [Real.pi_pos])
  have htri : ‖∫ t in a..b, (g t : ℂ) * eChar (φ t)‖ ≤
      ‖U b * V b - U a * V a‖ + ‖∫ t in a..b, U' t * V t‖ := hlhs ▸ norm_sub_le _ _
  linarith [show G / (Real.pi * lam) + ((b - a) * G' / (Real.pi * lam) + G / (Real.pi * lam)) =
    (2 * G + (b - a) * G') / (Real.pi * lam) by ring]
theorem oscillatory_first_deriv {a b lam : ℝ} {φ φ' φ'' : ℝ → ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    (hφ : ∀ t ∈ Set.Icc a b, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ Set.Icc a b, HasDerivAt φ' (φ'' t) t) (hφ''_cont : ContinuousOn φ'' (Set.Icc a b))
    (hφ''_sign : (∀ t ∈ Set.Icc a b, 0 ≤ φ'' t) ∨ (∀ t ∈ Set.Icc a b, φ'' t ≤ 0))
    (hφ'_lb : ∀ t ∈ Set.Icc a b, lam ≤ |φ' t|) :
    ‖∫ t in a..b, eChar (φ t)‖ ≤ 2 / (Real.pi * lam) := by
  simpa using oscillatory_first_deriv_weighted (g := fun _ => 1) (g' := fun _ => 0)
    (G := 1) (G' := 0) hab hlam zero_le_one le_rfl hφ hφ' hφ''_cont hφ''_sign hφ'_lb
    (fun t _ => hasDerivAt_const t (1 : ℝ)) continuousOn_const
    (fun _ _ => by norm_num) (fun _ _ => by norm_num)
theorem oscillatory_second_deriv_weighted {a b mu G G' : ℝ} {φ φ' φ'' g g' : ℝ → ℝ}
    (hab : a ≤ b) (hlen : b - a ≤ 1) (hmu : 0 < mu) (hG : 0 ≤ G) (hG' : 0 ≤ G')
    (hφ : ∀ t ∈ Set.Icc a b, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ Set.Icc a b, HasDerivAt φ' (φ'' t) t) (hφ''_cont : ContinuousOn φ'' (Set.Icc a b))
    (hφ''_sign : (∀ t ∈ Set.Icc a b, 0 ≤ φ'' t) ∨ (∀ t ∈ Set.Icc a b, φ'' t ≤ 0))
    (hφ''_lb : ∀ t ∈ Set.Icc a b, mu ≤ |φ'' t|)
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t) (hg'_cont : ContinuousOn g' (Set.Icc a b))
    (hg_ub : ∀ t ∈ Set.Icc a b, |g t| ≤ G) (hg'_ub : ∀ t ∈ Set.Icc a b, |g' t| ≤ G') :
    ‖∫ t in a..b, (g t : ℂ) * eChar (φ t)‖ ≤
      (4 * G + (4 * G + 2 * G') / Real.pi) / Real.sqrt mu := by
  set lam : ℝ := Real.sqrt mu; have hlam : 0 < lam := Real.sqrt_pos.mpr hmu
  have hφ_cont := continuousOn_of_hasDerivAt hφ; have hg_cont := continuousOn_of_hasDerivAt hg
  have hint_all (u v : ℝ) (hu : a ≤ u) (huv : u ≤ v) (hb : v ≤ b) :
      IntervalIntegrable (fun t => (g t : ℂ) * eChar (φ t)) volume u v :=
    ((continuousOn_ofReal (hg_cont.mono (Set.Icc_subset_Icc hu hb))).mul
      (continuousOn_eChar (hφ_cont.mono (Set.Icc_subset_Icc hu hb)))).intervalIntegrable_of_Icc huv
  have hsub_first (u v : ℝ) (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b)
      (hlb : ∀ t ∈ Set.Icc u v, lam ≤ |φ' t|) :
      ‖∫ t in u..v, (g t : ℂ) * eChar (φ t)‖ ≤ (2 * G + G') / (Real.pi * lam) := by
    have hs : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hau hvb
    refine (oscillatory_first_deriv_weighted huv hlam hG hG' (fun t ht => hφ t (hs ht))
      (fun t ht => hφ' t (hs ht)) (hφ''_cont.mono hs)
      (hφ''_sign.imp (fun h t ht => h t (hs ht)) (fun h t ht => h t (hs ht)))
      hlb (fun t ht => hg t (hs ht)) (hg'_cont.mono hs)
      (fun t ht => hg_ub t (hs ht)) (fun t ht => hg'_ub t (hs ht))).trans ?_
    have hvu : v - u ≤ 1 := by linarith
    exact (by gcongr : (2 * G + (v - u) * G') / (Real.pi * lam) ≤
      (2 * G + 1 * G') / (Real.pi * lam)).trans_eq (by ring)
  have hrhs_eq : (4 * G + (4 * G + 2 * G') / Real.pi) / lam =
      4 * G / lam + 2 * ((2 * G + G') / (Real.pi * lam)) := by field_simp; ring
  by_cases hall : ∀ t ∈ Set.Icc a b, lam ≤ |φ' t|
  · rw [hrhs_eq]
    linarith [hsub_first a b le_rfl hab le_rfl hall, show 0 ≤ 4 * G / lam by positivity,
      show 0 ≤ (2 * G + G') / (Real.pi * lam) by positivity]
  · push Not at hall; obtain ⟨s₀, hs₀_mem, hs₀_lt⟩ := hall
    set δ : ℝ := 2 * lam / mu; have hδ_pos : 0 < δ := by positivity
    set s₁ : ℝ := max a (s₀ - δ); set s₂ : ℝ := min b (s₀ + δ)
    have ha_le_s₁ : a ≤ s₁ := le_max_left _ _; have hs₂_le_b : s₂ ≤ b := min_le_left _ _
    have hs₁_le_s₀ : s₁ ≤ s₀ := max_le hs₀_mem.1 (by linarith)
    have hs₀_le_s₂ : s₀ ≤ s₂ := le_min hs₀_mem.2 (by linarith)
    have hs₁_le_s₂ : s₁ ≤ s₂ := hs₁_le_s₀.trans hs₀_le_s₂
    have hmvt (x y : ℝ) (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
        mu * (y - x) ≤ |φ' y - φ' x| := by
      have hs : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hax hyb
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hφ' t (hs (Set.uIcc_of_le hxy ▸ ht)))
        ((hφ''_cont.mono hs).intervalIntegrable_of_Icc hxy)]
      rcases hφ''_sign with hpos | hneg
      · refine (?_ : mu * (y - x) ≤ ∫ t in x..y, φ'' t).trans (le_abs_self _)
        rw [show mu * (y - x) = ∫ _t in x..y, mu by simp [mul_comm]]
        exact intervalIntegral.integral_mono_on hxy intervalIntegrable_const
          ((hφ''_cont.mono hs).intervalIntegrable_of_Icc hxy) fun t ht =>
          abs_of_nonneg (hpos t (hs ht)) ▸ hφ''_lb t (hs ht)
      · refine (?_ : mu * (y - x) ≤ -(∫ t in x..y, φ'' t)).trans (neg_le_abs _)
        have hle := intervalIntegral.integral_mono_on (μ := volume) hxy
          ((hφ''_cont.mono hs).intervalIntegrable_of_Icc hxy) intervalIntegrable_const fun t ht =>
          (show φ'' t ≤ -mu by
            have h := hφ''_lb t (hs ht); rw [abs_of_nonpos (hneg t (hs ht))] at h; linarith)
        rw [intervalIntegral.integral_const, smul_eq_mul] at hle; linarith
    have hmuδ : mu * δ = 2 * lam := by dsimp only [δ]; field_simp
    have hleft : ‖∫ t in a..s₁, (g t : ℂ) * eChar (φ t)‖ ≤ (2 * G + G') / (Real.pi * lam) := by
      rcases le_total (s₀ - δ) a with hle | hle
      · rw [show s₁ = a from max_eq_left hle, intervalIntegral.integral_same, norm_zero]; positivity
      · refine hsub_first a s₁ le_rfl ha_le_s₁ (hs₁_le_s₂.trans hs₂_le_b) fun t ht => ?_
        have hdiff := hmvt t s₀ ht.1 (ht.2.trans hs₁_le_s₀) hs₀_mem.2
        nlinarith [abs_sub (φ' s₀) (φ' t),
          show δ ≤ s₀ - t by linarith [ht.2, show s₁ = s₀ - δ from max_eq_right hle]]
    have hright : ‖∫ t in s₂..b, (g t : ℂ) * eChar (φ t)‖ ≤ (2 * G + G') / (Real.pi * lam) := by
      rcases le_total b (s₀ + δ) with hle | hle
      · rw [show s₂ = b from min_eq_left hle, intervalIntegral.integral_same, norm_zero]; positivity
      · refine hsub_first s₂ b (ha_le_s₁.trans hs₁_le_s₂) hs₂_le_b le_rfl fun t ht => ?_
        have hdiff := hmvt s₀ t hs₀_mem.1 (hs₀_le_s₂.trans ht.1) ht.2
        nlinarith [abs_sub (φ' t) (φ' s₀),
          show δ ≤ t - s₀ by linarith [ht.1, show s₂ = s₀ + δ from min_eq_right hle]]
    have hmid : ‖∫ t in s₁..s₂, (g t : ℂ) * eChar (φ t)‖ ≤ 4 * G / lam := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := s₁) (b := s₂) (C := G)
        (f := fun t => (g t : ℂ) * eChar (φ t)) fun t ht => by
          rw [Set.uIoc_of_le hs₁_le_s₂] at ht
          rw [norm_mul, norm_eChar, mul_one, Complex.norm_real, Real.norm_eq_abs]
          exact hg_ub t ⟨ha_le_s₁.trans ht.1.le, ht.2.trans hs₂_le_b⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hs₁_le_s₂)] at hle
      refine hle.trans <| (mul_le_mul_of_nonneg_left
        (by linarith [le_max_right a (s₀ - δ), min_le_right b (s₀ + δ)] : s₂ - s₁ ≤ 2 * δ)
        hG).trans_eq ?_
      dsimp only [δ, lam]; have hsq : Real.sqrt mu * Real.sqrt mu = mu := Real.mul_self_sqrt hmu.le
      field_simp [hmu.ne', (Real.sqrt_pos.mpr hmu).ne']; nlinarith
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hint_all a s₂ le_rfl (ha_le_s₁.trans hs₁_le_s₂) hs₂_le_b)
          (hint_all s₂ b (ha_le_s₁.trans hs₁_le_s₂) hs₂_le_b le_rfl),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hint_all a s₁ le_rfl ha_le_s₁ (hs₁_le_s₂.trans hs₂_le_b))
          (hint_all s₁ s₂ ha_le_s₁ hs₁_le_s₂ hs₂_le_b), hrhs_eq]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)
end SingmastersConjecture.Distance
