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

public import SingmastersConjecture.Equidistribution.OscillatoryIntegral
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # Kusmin–Landau Lemma, Van der Corput `k = 2` Test, and Weyl `k = 5` Bound -/

@[expose] public section

open Real Finset Complex
open scoped BigOperators

namespace SingmastersConjecture.Equidistribution

lemma sin_pi_mul_ge_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    2 * x ≤ Real.sin (Real.pi * x) :=
  (by field_simp [Real.pi_pos.ne'] : 2 * x = 2 / Real.pi * (Real.pi * x)).trans_le
    (Real.mul_le_sin (by positivity) (by nlinarith [Real.pi_pos]))

lemma sin_pi_mul_ge_of_mem_Icc {θ x : ℝ} (hθ0 : 0 < θ) (_hθ1 : θ ≤ 1 / 2)
    (hx1 : θ ≤ x) (hx2 : x ≤ 1 - θ) : 2 * θ ≤ Real.sin (Real.pi * x) := by
  rcases le_or_gt x (1 / 2) with h | h
  · exact (by linarith : 2 * θ ≤ 2 * x).trans (sin_pi_mul_ge_two_mul (by linarith) h)
  · rw [show Real.pi * x = Real.pi - Real.pi * (1 - x) by ring, Real.sin_pi_sub]
    exact (by linarith : 2 * θ ≤ 2 * (1 - x)).trans
      (sin_pi_mul_ge_two_mul (by linarith) (by linarith))

lemma cot_antitoneOn_Ioo {u v : ℝ} (hu0 : 0 < u) (huv : u ≤ v) (hv : v < Real.pi) :
    Real.cos v / Real.sin v ≤ Real.cos u / Real.sin u := by
  rw [div_le_div_iff₀ (Real.sin_pos_of_pos_of_lt_pi (hu0.trans_le huv) hv)
    (Real.sin_pos_of_pos_of_lt_pi hu0 (huv.trans_lt hv))]
  have h := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr huv) (by linarith)
  rw [Real.sin_sub] at h; linarith

lemma sum_abs_sub_eq_of_mono {a : ℕ → ℝ} {M N : ℕ} (hMN : M ≤ N)
    (hmono : ∀ n ∈ Finset.Ico M N, a n ≤ a (n + 1)) :
    ∑ n ∈ Finset.Ico M N, |a (n + 1) - a n| = a N - a M := by
  induction N with
  | zero => cases Nat.eq_zero_of_le_zero hMN; simp
  | succ N ih =>
    rcases eq_or_lt_of_le hMN with rfl | hlt; · simp
    rw [sum_Ico_succ_top (by omega),
      ih (by omega) fun n hn => hmono n (by rw [mem_Ico] at hn ⊢; omega),
      abs_of_nonneg (sub_nonneg.mpr (hmono N (by rw [mem_Ico]; omega)))]; ring

lemma sum_abs_sub_eq_of_anti {a : ℕ → ℝ} {M N : ℕ} (hMN : M ≤ N)
    (hanti : ∀ n ∈ Finset.Ico M N, a (n + 1) ≤ a n) :
    ∑ n ∈ Finset.Ico M N, |a (n + 1) - a n| = a M - a N := by
  have h := sum_abs_sub_eq_of_mono (a := fun n => -a n) hMN fun n hn => neg_le_neg (hanti n hn)
  have hc : ∀ n, |-a (n + 1) - -a n| = |a (n + 1) - a n| := fun n => by
    rw [show -a (n + 1) - -a n = -(a (n + 1) - a n) by ring, abs_neg]
  simp_rw [hc] at h; linarith

lemma sum_rpow_neg_half_le (H : ℕ) :
    ∑ h ∈ Finset.Ico 1 H, ((h : ℝ) ^ (-(1 : ℝ) / 2)) ≤ 2 * Real.sqrt H := by
  suffices hs : ∑ h ∈ Ico 1 H, ((h : ℝ) ^ (-(1 : ℝ) / 2)) ≤ 2 * sqrt (H - 1 : ℕ) from
    hs.trans (by gcongr; exact_mod_cast Nat.sub_le H 1)
  induction H with
  | zero => simp
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm; · simp
    rw [sum_Ico_succ_top hm, Nat.add_sub_cancel]
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hstep : (m : ℝ) ^ (-(1 : ℝ) / 2) ≤ 2 * (sqrt m - sqrt (m - 1 : ℕ)) := by
      rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, rpow_neg hm_pos.le,
        ← sqrt_eq_rpow, inv_le_iff_one_le_mul₀' (sqrt_pos.mpr hm_pos)]
      have h2 : sqrt (m - 1 : ℕ) ^ 2 = (m : ℝ) - 1 := by
        rw [sq_sqrt (Nat.cast_nonneg _), Nat.cast_sub hm, Nat.cast_one]
      nlinarith [sq_sqrt hm_pos.le, sq_nonneg (sqrt m - sqrt (m - 1 : ℕ))]
    linarith

private lemma sum_Icc_eq_sum_Ico_add {M N : ℕ} (hMN : M ≤ N) (g : ℕ → ℂ) :
    ∑ n ∈ Icc M N, g n = (∑ n ∈ Ico M N, g n) + g N := by
  rw [show Icc M N = insert N (Ico M N) by
    ext n; simp only [mem_Icc, mem_insert, mem_Ico]; omega, sum_insert (by simp), add_comm]
private noncomputable def cotWeight (t : ℝ) : ℂ :=
  (-1 / 2 : ℂ) - (I / 2) * ((Real.cos (Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ)
private lemma cotWeight_mul_eChar_sub_one {t : ℝ} (hsin : Real.sin (Real.pi * t) ≠ 0) :
    cotWeight t * (eChar t - 1) = 1 := by
  set u := Real.pi * t; set s : ℂ := ((Real.sin u : ℝ) : ℂ); set c : ℂ := ((Real.cos u : ℝ) : ℂ)
  have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hsc : s ^ 2 + c ^ 2 = 1 := by simp only [s, c]; exact_mod_cast Real.sin_sq_add_cos_sq u
  have he : eChar t = 2 * c ^ 2 - 1 + 2 * I * c * s := by
    unfold eChar; rw [show 2 * Real.pi * I * (t : ℂ) = ((2 * u : ℝ) : ℂ) * I by
      simp only [u]; push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_two_mul, Real.sin_two_mul]
    simp only [s, c]; push_cast; ring
  rw [show cotWeight t = (-1 / 2 : ℂ) - I / 2 * (c / s) by
    simp only [cotWeight, u, s, c, Complex.ofReal_div], he]; field_simp [hs_ne]
  calc (-s - I * c) * (2 * c ^ 2 - 1 + 2 * I * c * s - 1)
      = (-s - I * c) * (2 * c ^ 2 - 2 * (s ^ 2 + c ^ 2) + 2 * s * c * I) := by rw [hsc]; ring
    _ = 2 * s * (s ^ 2 + c ^ 2) := by ring_nf; simp [Complex.I_sq]
    _ = 2 * s := by rw [hsc, mul_one]
private lemma norm_cotWeight {t : ℝ} (hsin : 0 < Real.sin (Real.pi * t)) :
    ‖cotWeight t‖ = 1 / (2 * Real.sin (Real.pi * t)) := by
  set r : ℝ := Real.cos (Real.pi * t) / Real.sin (Real.pi * t)
  set z : ℂ := (-1 / 2 : ℂ) - (I / 2) * (r : ℂ); change ‖z‖ = _
  have hsq : ‖z‖ ^ 2 = (1 / (2 * Real.sin (Real.pi * t))) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, show z.re = -1 / 2 by simp [z],
      show z.im = -r / 2 by simp [z]; ring]
    simp only [r]; field_simp [hsin.ne']; nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
  have hpos : 0 ≤ 1 / (2 * Real.sin (Real.pi * t)) := by positivity
  nlinarith [norm_nonneg z]
private lemma sum_by_parts_diff {M N : ℕ} (hMN : M < N) (d v : ℕ → ℂ) :
    ∑ n ∈ Ico M N, d n * (v (n + 1) - v n) =
      d (N - 1) * v N - d M * v M - ∑ n ∈ Ico M (N - 1), (d (n + 1) - d n) * v (n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = M + k + 1 := ⟨N - M - 1, by omega⟩; induction k with
  | zero => simp [Nat.Ico_succ_singleton]; ring
  | succ k ih =>
    rw [show M + (k + 1) + 1 - 1 = M + k + 1 by omega,
      show M + (k + 1) + 1 = (M + k + 1) + 1 by omega, sum_Ico_succ_top (by omega),
      ih (by omega), show M + k + 1 - 1 = M + k by omega, sum_Ico_succ_top (by omega)]; ring

theorem kusmin_landau {M N : ℕ} {θ : ℝ} {x : ℕ → ℝ} (hMN : M ≤ N) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (hrange : ∀ n ∈ Finset.Ico M N, θ ≤ x (n + 1) - x n ∧ x (n + 1) - x n ≤ 1 - θ)
    (hmono : (∀ n ∈ Finset.Ico M (N - 1), x (n + 1) - x n ≤ x (n + 2) - x (n + 1)) ∨
             (∀ n ∈ Finset.Ico M (N - 1), x (n + 2) - x (n + 1) ≤ x (n + 1) - x n)) :
    ‖∑ n ∈ Finset.Icc M N, eChar (x n)‖ ≤ 2 / θ := by
  rcases eq_or_lt_of_le hMN with rfl | hlt
  · simp only [Icc_self, sum_singleton, norm_eChar]; exact (le_div_iff₀ hθ0).mpr (by linarith)
  set Δ : ℕ → ℝ := fun n => x (n + 1) - x n; set d : ℕ → ℂ := fun n => cotWeight (Δ n)
  set c : ℕ → ℝ := fun n => Real.cos (Real.pi * Δ n) / Real.sin (Real.pi * Δ n)
  have hsin_ge : ∀ n ∈ Ico M N, 2 * θ ≤ Real.sin (Real.pi * Δ n) :=
    fun n hn => sin_pi_mul_ge_of_mem_Icc hθ0 hθ1 (hrange n hn).1 (hrange n hn).2
  have hsin_pos : ∀ n ∈ Ico M N, 0 < Real.sin (Real.pi * Δ n) :=
    fun n hn => lt_of_lt_of_le (by positivity) (hsin_ge n hn)
  have hd_norm : ∀ n ∈ Ico M N, ‖d n‖ ≤ 1 / (4 * θ) := fun n hn => by
    rw [norm_cotWeight (hsin_pos n hn)]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [hsin_ge n hn])
  have hc_abs : ∀ n ∈ Ico M N, |c n| ≤ 1 / (2 * θ) := fun n hn => by
    simp only [c, abs_div, abs_of_pos (hsin_pos n hn)]
    exact (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (hsin_pos n hn).le).trans
      (one_div_le_one_div_of_le (by positivity) (hsin_ge n hn))
  have hterm (n) (hn : n ∈ Ico M N) : eChar (x n) = d n * (eChar (x (n + 1)) - eChar (x n)) := by
    rw [show x (n + 1) = x n + Δ n by simp [Δ], eChar_add,
      show d n * (eChar (x n) * eChar (Δ n) - eChar (x n)) =
        eChar (x n) * (d n * (eChar (Δ n) - 1)) by ring,
      cotWeight_mul_eChar_sub_one (hsin_pos n hn).ne', mul_one]
  have hc_ord : ∀ {a b}, a ∈ Ico M N → b ∈ Ico M N → Δ a ≤ Δ b → c b ≤ c a :=
    fun ha hb hab => cot_antitoneOn_Ioo (by nlinarith [(hrange _ ha).1, Real.pi_pos])
      (mul_le_mul_of_nonneg_left hab Real.pi_pos.le) (by nlinarith [(hrange _ hb).2, Real.pi_pos])
  have hM_in : M ∈ Ico M N := mem_Ico.mpr ⟨le_rfl, hlt⟩
  have hN1_in : N - 1 ∈ Ico M N := mem_Ico.mpr ⟨by omega, by omega⟩
  have hmem : ∀ {n}, n ∈ Ico M (N - 1) → n ∈ Ico M N ∧ n + 1 ∈ Ico M N := fun hn => by
    rw [mem_Ico] at hn; exact ⟨mem_Ico.mpr ⟨hn.1, by omega⟩, mem_Ico.mpr ⟨by omega, by omega⟩⟩
  have htele : ∑ n ∈ Ico M (N - 1), |c (n + 1) - c n| ≤ 1 / θ := by
    have hm1 := abs_le.mp (hc_abs M hM_in); have hm2 := abs_le.mp (hc_abs (N - 1) hN1_in)
    have hsum_eq : 1 / (2 * θ) + 1 / (2 * θ) = 1 / θ := by ring
    rcases hmono with hinc | hdec
    · rw [sum_abs_sub_eq_of_anti (by omega) fun n hn =>
        hc_ord (hmem hn).1 (hmem hn).2 (hinc n hn)]; linarith
    · rw [sum_abs_sub_eq_of_mono (by omega) fun n hn =>
        hc_ord (hmem hn).2 (hmem hn).1 (hdec n hn)]; linarith
  have hsum_norm : ‖∑ n ∈ Ico M (N - 1), (d (n + 1) - d n) * eChar (x (n + 1))‖ ≤ 1 / (2 * θ) := by
    have hpt : ∀ n, ‖(d (n + 1) - d n) * eChar (x (n + 1))‖ = |c (n + 1) - c n| / 2 := fun n => by
      rw [norm_mul, norm_eChar, mul_one,
        show d (n + 1) - d n = -(I / 2) * ((c (n + 1) - c n : ℝ) : ℂ) by
          simp only [d, cotWeight, c]; push_cast; ring,
        norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs]; ring
    refine (norm_sum_le _ _).trans ?_; simp_rw [hpt, ← sum_div]
    exact (div_le_div_of_nonneg_right htele (by norm_num)).trans_eq (by ring)
  rw [sum_Icc_eq_sum_Ico_add hlt.le, sum_congr rfl hterm,
    sum_by_parts_diff hlt d (fun n => eChar (x n))]
  set u₁ := d (N - 1) * eChar (x N); set u₂ := d M * eChar (x M)
  set u₃ := ∑ n ∈ Ico M (N - 1), (d (n + 1) - d n) * eChar (x (n + 1))
  have h1 : ‖u₁‖ ≤ 1 / (4 * θ) := by simpa [u₁, norm_eChar] using hd_norm (N - 1) hN1_in
  have h2 : ‖u₂‖ ≤ 1 / (4 * θ) := by simpa [u₂, norm_eChar] using hd_norm M hM_in
  linarith [norm_add_le (u₁ - u₂ - u₃) (eChar (x N)), norm_sub_le (u₁ - u₂) u₃,
    norm_sub_le u₁ u₂, norm_eChar (x N), (le_div_iff₀ hθ0).mpr (by linarith : (1 : ℝ) * θ ≤ 1),
    show 1 / (4 * θ) + 1 / (4 * θ) + 1 / (2 * θ) + 1 / θ = 2 / θ by ring]

theorem kusmin_landau_int_shift {M N : ℕ} {θ : ℝ} {k : ℤ} {x : ℕ → ℝ}
    (hMN : M ≤ N) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2) (hrange : ∀ n ∈ Finset.Ico M N,
      (k : ℝ) + θ ≤ x (n + 1) - x n ∧ x (n + 1) - x n ≤ (k : ℝ) + 1 - θ)
    (hmono : (∀ n ∈ Finset.Ico M (N - 1), x (n + 1) - x n ≤ x (n + 2) - x (n + 1)) ∨
             (∀ n ∈ Finset.Ico M (N - 1), x (n + 2) - x (n + 1) ≤ x (n + 1) - x n)) :
    ‖∑ n ∈ Finset.Icc M N, eChar (x n)‖ ≤ 2 / θ := by
  let y : ℕ → ℝ := fun n => x n - k * n; have he : ∀ n, eChar (x n) = eChar (y n) := fun n => by
    rw [show x n = y n + ((k * (n : ℤ) : ℤ) : ℝ) by simp only [y]; push_cast; ring, eChar_add_int]
  have hdiff : ∀ n, y (n + 1) - y n = x (n + 1) - x n - k := fun n => by
    simp only [y]; push_cast; ring
  simp_rw [he]; exact kusmin_landau hMN hθ0 hθ1
    (fun n hn => ⟨by linarith [(hrange n hn).1, hdiff n], by linarith [(hrange n hn).2, hdiff n]⟩)
    (hmono.imp (fun h n hn => by linarith [h n hn, hdiff n, hdiff (n + 1)])
      (fun h n hn => by linarith [h n hn, hdiff n, hdiff (n + 1)]))
private lemma exists_step_diff_eq_deriv {a b d : ℝ} {g g' : ℝ → ℝ} (hd : 0 < d) (t : ℝ)
    (ht : Set.Icc t (t + d) ⊆ Set.Icc a b) (hg : ∀ s ∈ Set.Icc a b, HasDerivAt g (g' s) s) :
    ∃ ξ ∈ Set.Ioo t (t + d), g (t + d) - g t = d * g' ξ := by
  obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope g g' (by linarith)
    (fun s hs => (hg s (ht hs)).continuousAt.continuousWithinAt)
    (fun s hs => hg s (ht (Set.Ioo_subset_Icc_self hs)))
  exact ⟨ξ, hξ, by rw [add_sub_cancel_left, eq_div_iff hd.ne'] at h; linarith⟩
private lemma second_diff_bounds {M N : ℕ} {lam eta : ℝ} {f f' f'' : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc (M : ℝ) (N : ℝ), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (M : ℝ) (N : ℝ), HasDerivAt f' (f'' t) t)
    (hf''_bounds : ∀ t ∈ Set.Icc (M : ℝ) (N : ℝ), lam ≤ f'' t ∧ f'' t ≤ eta * lam)
    {n : ℕ} (hnM : M ≤ n) (hn2 : n + 2 ≤ N) :
    lam ≤ (f (n + 2 : ℕ) - f (n + 1 : ℕ)) - (f (n + 1 : ℕ) - f (n : ℕ)) ∧
    (f (n + 2 : ℕ) - f (n + 1 : ℕ)) - (f (n + 1 : ℕ) - f (n : ℕ)) ≤ eta * lam := by
  have hM : (M : ℝ) ≤ n := Nat.cast_le.mpr hnM
  have hN : (n : ℝ) + 2 ≤ N := by exact_mod_cast hn2
  obtain ⟨ξ, hξ, h1⟩ := exists_step_diff_eq_deriv (a := M) (b := (N : ℝ) - 1)
    (g := fun s => f (s + 1) - f s) (g' := fun s => f' (s + 1) - f' s) zero_lt_one n
    (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩) fun s hs =>
      (((hf (s + 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩).comp s
        ((hasDerivAt_id s).add_const 1)).congr_deriv (mul_one _)).sub
        (hf s ⟨hs.1, by linarith [hs.2]⟩)
  obtain ⟨ζ, hζ, h2⟩ := exists_step_diff_eq_deriv (a := M) (b := N) (g := f') (g' := f'')
    zero_lt_one ξ (fun s hs => ⟨by linarith [hξ.1, hs.1], by linarith [hξ.2, hs.2]⟩) hf'
  rw [show (f (n + 2 : ℕ) - f (n + 1 : ℕ)) - (f (n + 1 : ℕ) - f (n : ℕ)) = f'' ζ by
    push_cast; rw [show (n : ℝ) + 2 = (n : ℝ) + 1 + 1 by ring]; linarith]
  exact hf''_bounds ζ ⟨by linarith [hξ.1, hζ.1], by linarith [hξ.2, hζ.2]⟩
private lemma vdc_second_deriv_pos {M N : ℕ} {lam eta : ℝ} {f f' f'' : ℝ → ℝ}
    (hMN : M ≤ N) (hlam : 0 < lam) (hlam_le : lam ≤ 1 / 16) (heta : 1 ≤ eta)
    (hf : ∀ t ∈ Set.Icc (M : ℝ) (N : ℝ), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (M : ℝ) (N : ℝ), HasDerivAt f' (f'' t) t)
    (hf''_bounds : ∀ t ∈ Set.Icc (M : ℝ) (N : ℝ), lam ≤ f'' t ∧ f'' t ≤ eta * lam) :
    ‖∑ n ∈ Icc M N, eChar (f n)‖ ≤
      13 * (eta * ((N - M + 1 : ℕ) : ℝ) * sqrt lam + 1 / sqrt lam) := by
  set L : ℝ := ((N - M + 1 : ℕ) : ℝ); set δ : ℝ := sqrt lam
  have hδ_pos : 0 < δ := sqrt_pos.mpr hlam
  have hδ_sq : δ * δ = lam := mul_self_sqrt hlam.le
  have hδ_le : δ ≤ 1 / 4 := by rw [sqrt_le_left (by norm_num)]; linarith
  rcases eq_or_lt_of_le hMN with rfl | hlt
  · simp only [Icc_self, sum_singleton, norm_eChar]
    linarith [(le_div_iff₀ hδ_pos).mpr (by linarith : (4 : ℝ) * δ ≤ 1),
      show 0 ≤ eta * L * δ by positivity]
  set Δ : ℕ → ℝ := fun n => f (n + 1 : ℕ) - f (n : ℕ)
  have hΔ_growth : ∀ {n₁ n₂}, M ≤ n₁ → n₁ ≤ n₂ → n₂ < N →
      lam * ((n₂ - n₁ : ℕ) : ℝ) ≤ Δ n₂ - Δ n₁ ∧ Δ n₂ - Δ n₁ ≤ eta * lam * ((n₂ - n₁ : ℕ) : ℝ) := by
    intro n₁ n₂ hn1 h12 hn2; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12; induction d with
    | zero => simp
    | succ d ih =>
      obtain ⟨hlo, hhi⟩ := ih (by omega) (by omega)
      have ⟨slo, shi⟩ : lam ≤ Δ (n₁ + d + 1) - Δ (n₁ + d) ∧
          Δ (n₁ + d + 1) - Δ (n₁ + d) ≤ eta * lam :=
        second_diff_bounds hf hf' hf''_bounds (n := n₁ + d) (by omega) (by omega)
      rw [Nat.add_sub_cancel_left] at hlo hhi ⊢
      rw [← add_assoc]; push_cast; exact ⟨by nlinarith, by nlinarith⟩
  have hΔ_mono : ∀ {n₁ n₂}, M ≤ n₁ → n₁ ≤ n₂ → n₂ < N → Δ n₁ ≤ Δ n₂ := by
    intro n₁ n₂ hn1 h12 hn2
    linarith [(hΔ_growth hn1 h12 hn2).1, show 0 ≤ lam * ((n₂ - n₁ : ℕ) : ℝ) by positivity]
  have hshort : ∀ T : Finset ℕ, T ⊆ Ico M N → (∀ u ∈ T, ∀ v ∈ T, Δ v - Δ u ≤ δ) →
      ‖∑ n ∈ T, eChar (f n)‖ ≤ 1 / δ + 1 := by
    intro T hT hdiam; refine (norm_sum_le _ _).trans ?_
    simp only [norm_eChar, sum_const, nsmul_eq_mul, mul_one]
    rcases T.eq_empty_or_nonempty with rfl | hne; · rw [card_empty, Nat.cast_zero]; positivity
    set u := T.min' hne; set v := T.max' hne
    have huv : u ≤ v := min'_le T v (max'_mem T hne)
    have hu := mem_Ico.mp (hT (min'_mem T hne)); have hv := mem_Ico.mp (hT (max'_mem T hne))
    have hgr := (hΔ_growth hu.1 huv hv.2).1
    have hd := hdiam u (min'_mem T hne) v (max'_mem T hne)
    have hvu : ((v - u : ℕ) : ℝ) ≤ 1 / δ := (le_div_iff₀' hδ_pos).mpr (by nlinarith)
    have hcard : T.card ≤ v - u + 1 := (card_le_card (t := Icc u v) fun n hn =>
      mem_Icc.mpr ⟨min'_le T n hn, le_max' T n hn⟩).trans_eq (by rw [Nat.card_Icc]; omega)
    linarith [(by exact_mod_cast hcard : (T.card : ℝ) ≤ ((v - u : ℕ) : ℝ) + 1)]
  set k₀ : ℤ := ⌊Δ M⌋; set k₁ : ℤ := ⌊Δ (N - 1)⌋
  have hk_maps : ∀ n ∈ Ico M N, ⌊Δ n⌋ ∈ Icc k₀ k₁ := fun n hn => by
    obtain ⟨h1, h2⟩ := mem_Ico.mp hn
    exact mem_Icc.mpr ⟨Int.floor_mono (hΔ_mono le_rfl h1 h2),
      Int.floor_mono (hΔ_mono h1 (by omega) (by omega))⟩
  have hfiber_bound : ∀ k ∈ Icc k₀ k₁,
      ‖∑ n ∈ (Ico M N).filter (fun n => ⌊Δ n⌋ = k), eChar (f n)‖ ≤ 5 / δ := by
    intro k _; set S := (Ico M N).filter (fun n => ⌊Δ n⌋ = k)
    set S₁ := S.filter (fun n => ¬(Δ n < (k : ℝ) + δ))
    set A := S.filter (fun n => Δ n < (k : ℝ) + δ)
    set B := S₁.filter (fun n => Δ n ≤ (k : ℝ) + 1 - δ)
    set C := S₁.filter (fun n => ¬(Δ n ≤ (k : ℝ) + 1 - δ))
    have hA : ‖∑ n ∈ A, eChar (f n)‖ ≤ 1 / δ + 1 :=
      hshort A ((filter_subset _ _).trans (filter_subset _ _)) fun u hu v hv => by
        have : (k : ℝ) ≤ Δ u := by
          rw [← (mem_filter.mp (mem_filter.mp hu).1).2]; exact Int.floor_le _
        linarith [(mem_filter.mp hv).2]
    have hC : ‖∑ n ∈ C, eChar (f n)‖ ≤ 1 / δ + 1 :=
      hshort C ((filter_subset _ _).trans ((filter_subset _ _).trans (filter_subset _ _)))
        fun u hu v hv => by
          have : Δ v < (k : ℝ) + 1 := by
            rw [← (mem_filter.mp (mem_filter.mp (mem_filter.mp hv).1).1).2]
            exact Int.lt_floor_add_one _
          linarith [not_le.mp (mem_filter.mp hu).2]
    have hB : ‖∑ n ∈ B, eChar (f n)‖ ≤ 2 / δ := by
      have hB_mem (n) : n ∈ B ↔ n ∈ Ico M N ∧ (k : ℝ) + δ ≤ Δ n ∧ Δ n ≤ (k : ℝ) + 1 - δ := by
        simp only [B, S₁, S, mem_filter, not_lt]
        exact ⟨fun ⟨⟨⟨hI, _⟩, h1⟩, h2⟩ => ⟨hI, h1, h2⟩, fun ⟨hI, h1, h2⟩ =>
          ⟨⟨⟨hI, Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩⟩, h1⟩, h2⟩⟩
      rcases B.eq_empty_or_nonempty with hBe | hne
      · rw [hBe, sum_empty, norm_zero]; positivity
      set u := B.min' hne; set v := B.max' hne
      obtain ⟨huI, hu1, _⟩ := (hB_mem u).mp (min'_mem B hne)
      obtain ⟨hvI, _, hv2⟩ := (hB_mem v).mp (max'_mem B hne); rw [mem_Ico] at huI hvI
      have hB_eq : B = Icc u v := by
        ext n; rw [hB_mem, mem_Icc]
        exact ⟨fun hn => ⟨min'_le B n ((hB_mem n).mpr hn), le_max' B n ((hB_mem n).mpr hn)⟩,
          fun ⟨h1, h2⟩ => ⟨mem_Ico.mpr ⟨huI.1.trans h1, h2.trans_lt hvI.2⟩,
            hu1.trans (hΔ_mono huI.1 h1 (h2.trans_lt hvI.2)),
            (hΔ_mono (huI.1.trans h1) h2 hvI.2).trans hv2⟩⟩
      rw [hB_eq]; refine kusmin_landau_int_shift (k := k) (min'_le B v (max'_mem B hne))
        hδ_pos (by linarith) (fun n hn => ?_) (Or.inl fun n hn => ?_)
      · refine ((hB_mem n).mp ?_).2
        rw [hB_eq]; exact mem_Icc.mpr ⟨(mem_Ico.mp hn).1, (mem_Ico.mp hn).2.le⟩
      · rw [mem_Ico] at hn; exact hΔ_mono (huI.1.trans hn.1) (Nat.le_succ n) (by omega)
    rw [← sum_filter_add_sum_filter_not S (fun n => Δ n < (k : ℝ) + δ),
      ← sum_filter_add_sum_filter_not S₁ (fun n => Δ n ≤ (k : ℝ) + 1 - δ)]
    linarith [norm_add_le (∑ n ∈ A, eChar (f n)) ((∑ n ∈ B, eChar (f n)) + ∑ n ∈ C, eChar (f n)),
      norm_add_le (∑ n ∈ B, eChar (f n)) (∑ n ∈ C, eChar (f n)),
      (le_div_iff₀ hδ_pos).mpr (by linarith : (2 : ℝ) * δ ≤ 1),
      show 1 / δ + 2 / δ + 1 / δ + 1 / δ = 5 / δ by ring]
  have hcard_k : ((Icc k₀ k₁).card : ℝ) ≤ eta * lam * L + 2 := by
    have hk01 : k₀ ≤ k₁ := Int.floor_mono (hΔ_mono le_rfl (by omega) (by omega))
    have hc : ((Icc k₀ k₁).card : ℤ) = k₁ + 1 - k₀ := by
      rw [Int.card_Icc]; exact Int.toNat_of_nonneg (by omega)
    have hNM : eta * lam * ((N - 1 - M : ℕ) : ℝ) ≤ eta * lam * L := by
      gcongr; dsimp only [L]; exact_mod_cast (by omega : N - 1 - M ≤ N - M + 1)
    linarith [(by exact_mod_cast hc : ((Icc k₀ k₁).card : ℝ) = (k₁ : ℝ) + 1 - k₀),
      (hΔ_growth le_rfl (n₂ := N - 1) (by omega) (by omega)).2,
      Int.floor_le (Δ (N - 1)), Int.lt_floor_add_one (Δ M)]
  have hIco : ‖∑ n ∈ Ico M N, eChar (f n)‖ ≤ (eta * lam * L + 2) * (5 / δ) := by
    rw [← sum_fiberwise_of_maps_to hk_maps]
    refine (norm_sum_le _ _).trans ((sum_le_sum hfiber_bound).trans ?_)
    rw [sum_const, nsmul_eq_mul]; gcongr
  rw [sum_Icc_eq_sum_Ico_add hlt.le]
  have htot : ‖(∑ n ∈ Ico M N, eChar (f n)) + eChar (f N)‖ ≤ 5 * eta * L * δ + 10 * (1 / δ) + 1 :=
    (norm_add_le _ _).trans ((add_le_add hIco (norm_eChar _).le).trans_eq
      (by rw [← hδ_sq]; field_simp [hδ_pos.ne']; ring))
  linarith [(le_div_iff₀ hδ_pos).mpr (by linarith : (1 : ℝ) * δ ≤ 1),
    show 0 ≤ eta * L * δ by positivity]

theorem vdc_second_deriv {M N : ℕ} {lam eta : ℝ} {f f' f'' : ℝ → ℝ}
    (hMN : M ≤ N) (hlam : 0 < lam) (heta : 1 ≤ eta)
    (hf : ∀ t ∈ Set.Icc (M : ℝ) (N : ℝ), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (M : ℝ) (N : ℝ), HasDerivAt f' (f'' t) t)
    (hf''_cont : ContinuousOn f'' (Set.Icc (M : ℝ) (N : ℝ)))
    (hf''_bounds : ∀ t ∈ Set.Icc (M : ℝ) (N : ℝ), lam ≤ |f'' t| ∧ |f'' t| ≤ eta * lam) :
    ‖∑ n ∈ Finset.Icc M N, eChar (f n)‖ ≤
      13 * (eta * ((N - M + 1 : ℕ) : ℝ) * Real.sqrt lam + 1 / Real.sqrt lam) := by
  by_cases hsmall : lam ≤ 1 / 16
  · rcases constant_sign_of_abs_ge (by exact_mod_cast hMN) hlam hf''_cont
      (fun t ht => (hf''_bounds t ht).1) with hpos | hneg
    · refine vdc_second_deriv_pos hMN hlam hsmall heta hf hf' fun t ht => ⟨hpos t ht, ?_⟩
      simpa [abs_of_nonneg (hlam.le.trans (hpos t ht))] using (hf''_bounds t ht).2
    · rw [← norm_star, star_sum]; simp_rw [star_eChar]
      refine vdc_second_deriv_pos hMN hlam hsmall heta (fun t ht => (hf t ht).neg)
        (fun t ht => (hf' t ht).neg) fun t ht => ⟨by linarith [hneg t ht], ?_⟩
      simpa [abs_of_nonpos (by linarith [hneg t ht] : f'' t ≤ 0)] using (hf''_bounds t ht).2
  · have hsqrt : (1 : ℝ) / 4 ≤ sqrt lam := (le_sqrt (by norm_num) hlam.le).mpr (by linarith)
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_eChar, sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc,
      show N + 1 - M = N - M + 1 by omega]
    nlinarith [show (1 : ℝ) ≤ 4 * eta * sqrt lam by nlinarith,
      Nat.cast_nonneg (α := ℝ) (N - M + 1), show 0 ≤ 1 / sqrt lam by positivity]

theorem weyl_van_der_corput_step {M N H : ℕ} (hH : 1 ≤ H) (f : ℝ → ℝ) :
    let L : ℝ := ((Finset.Icc M N).card : ℝ)
    ‖∑ n ∈ Finset.Icc M N, eChar (f n)‖ ^ 2 ≤ ((L + H) / H) * (L + 2 * ∑ h ∈ Finset.Ico 1 H,
      if M + h ≤ N then ‖∑ n ∈ Finset.Icc M (N - h), eChar (f (n + h : ℕ) - f (n : ℕ))‖
      else 0) := by
  intro L; have hH_pos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  by_cases hMN : M ≤ N
  · set S : ℂ := ∑ n ∈ Icc M N, eChar (f n)
    let z : ℤ → ℂ := fun k => if (M : ℤ) ≤ k ∧ k ≤ N then eChar (f k.toNat) else 0
    have hz_nat : ∀ n, M ≤ n → n ≤ N → z n = eChar (f n) := fun n h1 h2 => by simp [z, h1, h2]
    have hz_out : ∀ m : ℤ, ¬((M : ℤ) ≤ m ∧ m ≤ N) → z m = 0 := fun _ hm => if_neg hm
    set K : Finset ℤ := Icc ((M : ℤ) - H + 1) N
    have hK_card : (K.card : ℝ) ≤ L + H := by
      have hc : (K.card : ℤ) = (N : ℤ) + 1 - ((M : ℤ) - H + 1) := by
        rw [Int.card_Icc]; exact Int.toNat_of_nonneg (by omega)
      have hLr : L = (N : ℝ) - M + 1 := by
        simp only [L, Nat.card_Icc, show N + 1 - M = N - M + 1 by omega]
        rw [Nat.cast_add, Nat.cast_sub hMN, Nat.cast_one]
      linarith [(by exact_mod_cast hc : (K.card : ℝ) = (N : ℝ) + 1 - ((M : ℝ) - H + 1))]
    have hshift : ∀ {h : ℕ}, h < H → ∀ F : ℤ → ℂ,
        (∀ m : ℤ, ¬((M : ℤ) ≤ m ∧ m ≤ N) → F m = 0) →
        ∑ k ∈ K, F (k + h) = ∑ n ∈ Icc M N, F n := by
      intro h hh F hF
      have hsub : (Icc M N).image (fun n : ℕ => (n : ℤ) - h) ⊆ K := fun k hk => by
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hk; rw [mem_Icc] at hn ⊢; omega
      rw [← sum_subset hsub fun k _ hk => hF _ fun hm => hk
        (mem_image.mpr ⟨(k + h).toNat, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩),
        sum_image fun a _ b _ hab => by omega]
      exact sum_congr rfl fun n _ => by rw [sub_add_cancel]
    have hHS : (H : ℂ) * S = ∑ k ∈ K, ∑ h ∈ range H, z (k + h) := by
      rw [sum_comm, sum_congr rfl fun h hh => ?_, sum_const, card_range, nsmul_eq_mul]
      exact (hshift (mem_range.mp hh) z hz_out).trans
        (sum_congr rfl fun n hn => hz_nat n (mem_Icc.mp hn).1 (mem_Icc.mp hn).2)
    have hCS : (H : ℝ) ^ 2 * ‖S‖ ^ 2 ≤ K.card * ∑ k ∈ K, ‖∑ h ∈ range H, z (k + h)‖ ^ 2 := by
      have h1 : ‖(H : ℂ) * S‖ ^ 2 ≤ (∑ k ∈ K, ‖∑ h ∈ range H, z (k + h)‖) ^ 2 := by
        rw [hHS]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      rw [norm_mul, Complex.norm_natCast, mul_pow] at h1
      exact h1.trans (sq_sum_le_card_mul_sum_sq (s := K) (f := _))
    have hexpand : ∑ k ∈ K, ‖∑ h ∈ range H, z (k + h)‖ ^ 2 =
        (∑ h₁ ∈ range H, ∑ h₂ ∈ range H, ∑ k ∈ K, z (k + h₁) * star (z (k + h₂))).re := by
      have hpt : ∀ k ∈ K, ‖∑ h ∈ range H, z (k + h)‖ ^ 2 =
          (∑ h₁ ∈ range H, ∑ h₂ ∈ range H, z (k + h₁) * star (z (k + h₂))).re := by
        intro k _; set w := ∑ h ∈ range H, z (k + h)
        rw [show ‖w‖ ^ 2 = (w * star w).re by
          rw [Complex.star_def, mul_conj, normSq_eq_norm_sq, ofReal_re]]
        congr 1; simp only [w, star_sum, sum_mul, mul_sum]; exact sum_comm
      rw [sum_congr rfl hpt, ← re_sum]; congr 1
      rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
    set g : ℕ → ℝ := fun d => if M + d ≤ N then
        ‖∑ n ∈ Icc M (N - d), eChar (f (n + d : ℕ) - f (n : ℕ))‖ else 0
    have hcorr_diag : ∀ h ∈ range H, ‖∑ k ∈ K, z (k + h) * star (z (k + h))‖ ≤ L := by
      intro h hh; rw [hshift (mem_range.mp hh) (fun m => z m * star (z m))
        fun m hm => by rw [hz_out m hm, zero_mul]]
      refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => (1 : ℝ)) fun n hn => ?_
        ).trans_eq (by simp only [sum_const, nsmul_eq_mul, mul_one]; rfl))
      obtain ⟨h1, h2⟩ := mem_Icc.mp hn; simp [hz_nat n h1 h2, norm_eChar]
    have hcorr_off : ∀ {h₁ h₂}, h₁ < H → h₂ < h₁ →
        ‖∑ k ∈ K, z (k + h₁) * star (z (k + h₂))‖ = g (h₁ - h₂) := by
      intro h₁ h₂ hh₁ hlt; set d := h₁ - h₂
      have h1 : ∑ k ∈ K, z (k + h₁) * star (z (k + h₂)) =
          ∑ n ∈ Icc M N, z ((n + d : ℕ)) * star (z n) := by
        trans ∑ k ∈ K, z ((k + h₂) + d) * star (z (k + h₂))
        · exact sum_congr rfl fun k _ => by rw [show k + (h₁ : ℤ) = k + h₂ + d by omega]
        · exact (hshift (hlt.trans hh₁) (fun m => z (m + d) * star (z m))
            fun m hm => by rw [hz_out m hm, star_zero, mul_zero]).trans
            (sum_congr rfl fun n _ => by push_cast; rfl)
      rw [h1]; simp only [g]; split_ifs with hMd
      · congr 1
        rw [show Icc M N = Icc M (N - d) ∪ Ioc (N - d) N by
            ext n; simp only [mem_Icc, mem_union, mem_Ioc]; omega,
          sum_union (by rw [disjoint_left]; simp; omega),
          sum_eq_zero (s := Ioc (N - d) N) fun n hn => ?_, add_zero]
        · refine sum_congr rfl fun n hn => ?_; obtain ⟨hn1, hn2⟩ := mem_Icc.mp hn
          rw [hz_nat (n + d) (by omega) (by omega), hz_nat n hn1 (by omega),
            star_eChar, ← eChar_add, sub_eq_add_neg]
        · simp only [mem_Ioc] at hn; rw [hz_out _ (by omega), zero_mul]
      · rw [sum_eq_zero fun n hn => ?_, norm_zero]
        simp only [mem_Icc] at hn; rw [hz_out _ (by omega), zero_mul]
    have hg_nn : ∀ d, 0 ≤ g d := fun d => by simp only [g]; split_ifs <;> positivity
    have hdouble : (∑ h₁ ∈ range H, ∑ h₂ ∈ range H,
        ∑ k ∈ K, z (k + h₁) * star (z (k + h₂))).re ≤ H * L + 2 * H * ∑ d ∈ Ico 1 H, g d := by
      refine (re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
      have hrow : ∀ h₁ ∈ range H, ‖∑ h₂ ∈ range H, ∑ k ∈ K, z (k + h₁) * star (z (k + h₂))‖ ≤
          L + 2 * ∑ d ∈ Ico 1 H, g d := by
        intro h₁ hh₁; rw [mem_range] at hh₁
        refine (norm_sum_le _ _).trans ((sum_le_sum
          (g := fun h₂ => if h₁ = h₂ then L else if h₂ < h₁ then g (h₁ - h₂) else g (h₂ - h₁))
          fun h₂ hh₂ => ?_).trans ?_)
        · rw [mem_range] at hh₂; split_ifs with heq hlt
          · subst heq; exact hcorr_diag h₁ (mem_range.mpr hh₁)
          · exact (hcorr_off hh₁ hlt).le
          · have hstar : star (∑ k ∈ K, z (k + h₂) * star (z (k + h₁))) =
                ∑ k ∈ K, z (k + h₁) * star (z (k + h₂)) := by
              rw [star_sum]; exact sum_congr rfl fun _ _ => by rw [star_mul, star_star, mul_comm]
            rw [← hstar, norm_star]; exact (hcorr_off hh₂ (by omega)).le
        · rw [sum_Ico_eq_sum_range]
          conv_lhs => rw [show H = (h₁ + 1) + (H - 1 - h₁) by omega,
            sum_range_add, sum_range_succ, if_pos rfl]
          have hs1 : ∑ x ∈ range h₁,
              (if h₁ = x then L else if x < h₁ then g (h₁ - x) else g (x - h₁)) =
              ∑ x ∈ range h₁, g (1 + x) := by
            trans ∑ x ∈ range h₁, g (h₁ - x)
            · exact sum_congr rfl fun x hx => by
                rw [mem_range] at hx; rw [if_neg (by omega), if_pos hx]
            · rw [← sum_range_reflect (fun x => g (1 + x)) h₁]
              exact sum_congr rfl fun x hx => by rw [mem_range] at hx; congr 1; omega
          have hs2 : ∑ x ∈ range (H - 1 - h₁), (if h₁ = h₁ + 1 + x then L
              else if h₁ + 1 + x < h₁ then g (h₁ - (h₁ + 1 + x)) else g (h₁ + 1 + x - h₁)) =
              ∑ x ∈ range (H - 1 - h₁), g (1 + x) :=
            sum_congr rfl fun x _ => by rw [if_neg (by omega), if_neg (by omega)]; congr 1; omega
          rw [hs1, hs2]
          linarith [sum_le_sum_of_subset_of_nonneg (f := fun x => g (1 + x))
              (range_mono (by omega : h₁ ≤ H - 1)) (fun _ _ _ => hg_nn _),
            sum_le_sum_of_subset_of_nonneg (f := fun x => g (1 + x))
              (range_mono (by omega : H - 1 - h₁ ≤ H - 1)) (fun _ _ _ => hg_nn _)]
      refine (sum_le_sum hrow).trans_eq ?_; simp only [sum_const, card_range, nsmul_eq_mul]; ring
    change ‖S‖ ^ 2 ≤ ((L + H) / H) * (L + 2 * ∑ d ∈ Ico 1 H, g d)
    refine le_of_mul_le_mul_left ?_ (pow_pos hH_pos 2); rw [hexpand] at hCS
    have hrhs_nn : 0 ≤ (H : ℝ) * L + 2 * H * ∑ d ∈ Ico 1 H, g d := by
      have := sum_nonneg fun d (_ : d ∈ Ico 1 H) => hg_nn d
      have : 0 ≤ L := Nat.cast_nonneg _; positivity
    exact ((hCS.trans ((mul_le_mul_of_nonneg_left hdouble (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hK_card hrhs_nn)))).trans_eq (by field_simp [hH_pos.ne'])
  · simp only [Icc_eq_empty hMN, sum_empty, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    have hnn : 0 ≤ ∑ h ∈ Ico 1 H, if M + h ≤ N then
        ‖∑ n ∈ Icc M (N - h), eChar (f (n + h : ℕ) - f (n : ℕ))‖ else 0 :=
      sum_nonneg fun _ _ => by split_ifs <;> positivity
    exact mul_nonneg (by have : 0 ≤ L := Nat.cast_nonneg _; positivity)
      (by have : 0 ≤ L := Nat.cast_nonneg _; linarith)

def fwdDiff (h : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := f (t + h) - f t
private lemma weyl_A_step_trunc {M N D H : ℕ} (hH1 : 1 ≤ H)
    (hHL : (H : ℝ) ≤ ((Icc M N).card : ℝ)) (g : ℝ → ℝ) :
    let L : ℝ := ((Icc M N).card : ℝ)
    (if M + D ≤ N then ‖∑ n ∈ Icc M (N - D), eChar (g n)‖ else 0) ^ 2 ≤
      2 * L ^ 2 / H + 4 * L / H * ∑ h ∈ Ico 1 H, if M + (D + h) ≤ N then
        ‖∑ n ∈ Icc M (N - (D + h)), eChar (fwdDiff h g n)‖ else 0 := by
  intro L; have hH_pos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hL_nn : 0 ≤ L := Nat.cast_nonneg _
  have hsum_nn : 0 ≤ ∑ h ∈ Ico 1 H, if M + (D + h) ≤ N then
      ‖∑ n ∈ Icc M (N - (D + h)), eChar (fwdDiff h g n)‖ else 0 :=
    sum_nonneg fun _ _ => by split_ifs <;> positivity
  split_ifs with hMD
  · have hL' : ((Icc M (N - D)).card : ℝ) ≤ L := by
      dsimp only [L]; exact_mod_cast card_le_card (Icc_subset_Icc_right (Nat.sub_le N D))
    have hbase := weyl_van_der_corput_step (M := M) (N := N - D) hH1 g
    have hcongr : (∑ h ∈ Ico 1 H, if M + h ≤ N - D then
        ‖∑ n ∈ Icc M (N - D - h), eChar (g (n + h : ℕ) - g (n : ℕ))‖ else 0) =
        ∑ h ∈ Ico 1 H, if M + (D + h) ≤ N then
          ‖∑ n ∈ Icc M (N - (D + h)), eChar (fwdDiff h g n)‖ else 0 := by
      refine sum_congr rfl fun h _ => ?_
      have hiff : M + h ≤ N - D ↔ M + (D + h) ≤ N := by omega
      by_cases hc : M + (D + h) ≤ N
      · rw [if_pos (hiff.mpr hc), if_pos hc, show N - D - h = N - (D + h) by omega]
        congr 1; exact sum_congr rfl fun n _ => by simp [fwdDiff, Nat.cast_add]
      · rw [if_neg (fun hh => hc (hiff.mp hh)), if_neg hc]
    rw [hcongr] at hbase
    have hfac : (((Icc M (N - D)).card : ℝ) + H) / H ≤ 2 * L / H := by gcongr; linarith
    exact (hbase.trans (by gcongr : _ ≤ (2 * L / H) * (L + 2 * ∑ h ∈ Ico 1 H,
      if M + (D + h) ≤ N then ‖∑ n ∈ Icc M (N - (D + h)), eChar (fwdDiff h g n)‖
      else 0))).trans_eq (by ring)
  · rw [zero_pow (by norm_num : 2 ≠ 0)]; positivity
private lemma sq_add_sum_step {ι : Type*} (s : Finset ι) {U c₁ c₂ d₁ d₂ K : ℝ} {X Y : ι → ℝ}
    (hU : 0 ≤ U) (hd₁ : 0 ≤ d₁) (hK : (s.card : ℝ) ≤ K)
    (hU_le : U ≤ c₁ + c₂ * ∑ i ∈ s, X i) (hX_sq : ∀ i ∈ s, X i ^ 2 ≤ d₁ + d₂ * Y i) :
    U ^ 2 ≤ 2 * c₁ ^ 2 + 2 * c₂ ^ 2 * K ^ 2 * d₁ + 2 * c₂ ^ 2 * K * d₂ * ∑ i ∈ s, Y i := by
  have hK0 : 0 ≤ K := (Nat.cast_nonneg _).trans hK
  have hsq : U ^ 2 ≤ 2 * c₁ ^ 2 + 2 * c₂ ^ 2 * (∑ i ∈ s, X i) ^ 2 := by
    have := pow_le_pow_left₀ hU hU_le 2; nlinarith [sq_nonneg (c₁ - c₂ * ∑ i ∈ s, X i)]
  have hsum_sq : ∑ i ∈ s, X i ^ 2 ≤ K * d₁ + d₂ * ∑ i ∈ s, Y i :=
    (sum_le_sum hX_sq).trans ((by rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] :
      _ = s.card * d₁ + d₂ * ∑ i ∈ s, Y i).trans_le (by gcongr))
  have hcs : (∑ i ∈ s, X i) ^ 2 ≤ K * (K * d₁ + d₂ * ∑ i ∈ s, Y i) :=
    (sq_sum_le_card_mul_sum_sq (s := s) (f := X)).trans
      (mul_le_mul hK hsum_sq (sum_nonneg fun _ _ => sq_nonneg _) hK0)
  linarith [mul_le_mul_of_nonneg_left hcs (show 0 ≤ 2 * c₂ ^ 2 by positivity)]

theorem weyl_van_der_corput_three_steps {M N H : ℕ} (hH1 : 1 ≤ H)
    (hHL : (H : ℝ) ≤ ((Finset.Icc M N).card : ℝ)) (f : ℝ → ℝ) :
    let L : ℝ := ((Finset.Icc M N).card : ℝ)
    ‖∑ n ∈ Finset.Icc M N, eChar (f n)‖ ^ 8 ≤ 75904 * L ^ 8 / (H : ℝ) +
      131072 * L ^ 7 / (H : ℝ) ^ 3 * ∑ h₁ ∈ Finset.Ico 1 H, ∑ h₂ ∈ Finset.Ico 1 H,
        ∑ h₃ ∈ Finset.Ico 1 H, if M + h₁ + h₂ + h₃ ≤ N then
          ‖∑ n ∈ Finset.Icc M (N - (h₁ + h₂ + h₃)),
            eChar (fwdDiff h₃ (fwdDiff h₂ (fwdDiff h₁ f)) n)‖ else 0 := by
  intro L; have hH_pos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hL_nn : 0 ≤ L := Nat.cast_nonneg _; have hH_ge1 : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have hMN : M ≤ N := by
    by_contra hlt; simp only [Icc_eq_empty hlt, card_empty, CharP.cast_eq_zero] at hHL; linarith
  set J := Ico 1 H; have hcard : (J.card : ℝ) ≤ H := by
    rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le H 1
  set S1 : ℕ → ℝ := fun h₁ =>
    if M + h₁ ≤ N then ‖∑ n ∈ Icc M (N - h₁), eChar (fwdDiff h₁ f n)‖ else 0
  set S2 : ℕ → ℕ → ℝ := fun h₁ h₂ => if M + h₁ + h₂ ≤ N then
      ‖∑ n ∈ Icc M (N - (h₁ + h₂)), eChar (fwdDiff h₂ (fwdDiff h₁ f) n)‖ else 0
  set S3 : ℕ → ℕ → ℕ → ℝ := fun h₁ h₂ h₃ => if M + h₁ + h₂ + h₃ ≤ N then
      ‖∑ n ∈ Icc M (N - (h₁ + h₂ + h₃)),
        eChar (fwdDiff h₃ (fwdDiff h₂ (fwdDiff h₁ f)) n)‖ else 0
  have hstep0 : ‖∑ n ∈ Icc M N, eChar (f n)‖ ^ 2 ≤
      2 * L ^ 2 / H + 4 * L / H * ∑ h₁ ∈ J, S1 h₁ := by
    simpa only [S1, J, Nat.add_zero, zero_add, Nat.sub_zero, hMN, ↓reduceIte] using
      weyl_A_step_trunc (D := 0) hH1 hHL f
  have hstep1 : ∀ h₁ ∈ J, S1 h₁ ^ 2 ≤ 2 * L ^ 2 / H + 4 * L / H * ∑ h₂ ∈ J, S2 h₁ h₂ :=
    fun h₁ _ => by simpa only [S1, S2, J, Nat.add_assoc] using
      weyl_A_step_trunc (D := h₁) hH1 hHL (fwdDiff h₁ f)
  have hstep2 : ∀ p ∈ J ×ˢ J, S2 p.1 p.2 ^ 2 ≤ 2 * L ^ 2 / H + 4 * L / H * ∑ h ∈ J, S3 p.1 p.2 h :=
    fun p _ => by simpa only [S2, S3, J, Nat.add_assoc] using
      weyl_A_step_trunc (D := p.1 + p.2) hH1 hHL (fwdDiff p.2 (fwdDiff p.1 f))
  have h4 : ‖∑ n ∈ Icc M N, eChar (f n)‖ ^ 4 ≤
      72 * L ^ 4 / H + 128 * L ^ 3 / H ^ 2 * ∑ p ∈ J ×ˢ J, S2 p.1 p.2 := by
    rw [show ‖∑ n ∈ Icc M N, eChar (f n)‖ ^ 4 = (‖∑ n ∈ Icc M N, eChar (f n)‖ ^ 2) ^ 2 by ring]
    refine (sq_add_sum_step J (by positivity) (by positivity) hcard hstep0 hstep1).trans ?_
    simp only [sum_product]; have hH2 : 8 * L ^ 4 / (H : ℝ) ^ 2 ≤ 8 * L ^ 4 / H :=
      (div_le_div_iff₀ (pow_pos hH_pos 2) hH_pos).mpr
        (by nlinarith [show 0 ≤ L ^ 4 * H by positivity])
    have hsimp : 2 * (2 * L ^ 2 / H) ^ 2 + 2 * (4 * L / H) ^ 2 * H ^ 2 * (2 * L ^ 2 / H) +
        2 * (4 * L / H) ^ 2 * H * (4 * L / H) * ∑ h₁ ∈ J, ∑ h₂ ∈ J, S2 h₁ h₂ =
        8 * L ^ 4 / H ^ 2 + 64 * L ^ 4 / H + 128 * L ^ 3 / H ^ 2 *
          ∑ h₁ ∈ J, ∑ h₂ ∈ J, S2 h₁ h₂ := by field_simp [hH_pos.ne']; ring
    rw [hsimp]; linarith [show 8 * L ^ 4 / (H : ℝ) + 64 * L ^ 4 / H = 72 * L ^ 4 / H by ring]
  have hcard2 : ((J ×ˢ J).card : ℝ) ≤ (H : ℝ) ^ 2 := by
    rw [card_product, Nat.cast_mul, sq]; exact mul_le_mul hcard hcard (Nat.cast_nonneg _) hH_pos.le
  rw [show ‖∑ n ∈ Icc M N, eChar (f n)‖ ^ 8 = (‖∑ n ∈ Icc M N, eChar (f n)‖ ^ 4) ^ 2 by ring]
  refine (sq_add_sum_step (J ×ˢ J) (by positivity) (by positivity) hcard2 h4 hstep2).trans ?_
  change _ ≤ 75904 * L ^ 8 / (H : ℝ) +
    131072 * L ^ 7 / (H : ℝ) ^ 3 * ∑ x ∈ J, ∑ y ∈ J, ∑ h₃ ∈ J, S3 x y h₃
  simp only [sum_product]; have hH2 : 10368 * L ^ 8 / (H : ℝ) ^ 2 ≤ 10368 * L ^ 8 / H :=
    (div_le_div_iff₀ (pow_pos hH_pos 2) hH_pos).mpr
      (by nlinarith [show 0 ≤ L ^ 8 * H by positivity])
  have hsimp : 2 * (72 * L ^ 4 / H) ^ 2 + 2 * (128 * L ^ 3 / H ^ 2) ^ 2 * (H ^ 2) ^ 2 *
      (2 * L ^ 2 / H) + 2 * (128 * L ^ 3 / H ^ 2) ^ 2 * H ^ 2 * (4 * L / H) *
      ∑ x ∈ J, ∑ y ∈ J, ∑ h₃ ∈ J, S3 x y h₃ =
      10368 * L ^ 8 / H ^ 2 + 65536 * L ^ 8 / H + 131072 * L ^ 7 / H ^ 3 *
        ∑ x ∈ J, ∑ y ∈ J, ∑ h₃ ∈ J, S3 x y h₃ := by field_simp [hH_pos.ne']; ring
  rw [hsimp]
  linarith [show 10368 * L ^ 8 / (H : ℝ) + 65536 * L ^ 8 / H = 75904 * L ^ 8 / H by ring]

lemma contDiffAt_iteratedDeriv {m i : ℕ} {n : WithTop ℕ∞} {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ n f t) (hmn : (m : WithTop ℕ∞) + i ≤ n) :
    ContDiffAt ℝ m (iteratedDeriv i f) t := by
  change ContDiffAt ℝ m
    ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin i) ℝ).symm ∘ iteratedFDeriv ℝ i f) t
  exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin i) ℝ).symm.contDiff.contDiffAt).comp t
    (hf.iteratedFDeriv_right hmn)

lemma hasDerivAt_iteratedDeriv {i : ℕ} {n : WithTop ℕ∞} {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ n f t) (hmn : (1 : WithTop ℕ∞) + i ≤ n) :
    HasDerivAt (iteratedDeriv i f) (iteratedDeriv (i + 1) f t) t := by
  rw [iteratedDeriv_succ]
  exact ((contDiffAt_iteratedDeriv (m := 1) hf (by simpa using hmn)).differentiableAt
    (by norm_num)).hasDerivAt

lemma iteratedDeriv_fwdDiff {m : ℕ} {h t : ℝ} {f : ℝ → ℝ}
    (hf1 : ContDiffAt ℝ m f (t + h)) (hf2 : ContDiffAt ℝ m f t) :
    iteratedDeriv m (fwdDiff h f) t = iteratedDeriv m f (t + h) - iteratedDeriv m f t := by
  have heq : fwdDiff h f = (fun s => f (s + h)) - f := rfl
  have hshift : ContDiffAt ℝ m (fun s => f (s + h)) t :=
    hf1.comp t (contDiffAt_id.add contDiffAt_const)
  rw [heq, iteratedDeriv_sub hshift hf2, congr_fun (iteratedDeriv_comp_add_const m f h) t]

lemma fwdDiff_contDiffAt {m : ℕ} {h t : ℝ} {f : ℝ → ℝ}
    (hf1 : ContDiffAt ℝ m f (t + h)) (hf2 : ContDiffAt ℝ m f t) :
    ContDiffAt ℝ m (fwdDiff h f) t := (hf1.comp t (contDiffAt_id.add contDiffAt_const)).sub hf2

lemma fwdDiff_iteratedDeriv_bounds {m : ℕ} {a b d lo hi : ℝ} {f : ℝ → ℝ}
    (hd : 0 < d) (_hab : a ≤ b - d) (hf : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ (m + 1) f t)
    (hbounds : ∀ t ∈ Set.Icc a b,
      lo ≤ |iteratedDeriv (m + 1) f t| ∧ |iteratedDeriv (m + 1) f t| ≤ hi) :
    (∀ t ∈ Set.Icc a (b - d), ContDiffAt ℝ m (fwdDiff d f) t) ∧ (∀ t ∈ Set.Icc a (b - d),
      d * lo ≤ |iteratedDeriv m (fwdDiff d f) t| ∧ |iteratedDeriv m (fwdDiff d f) t| ≤ d * hi) := by
  refine ⟨fun t ht => fwdDiff_contDiffAt
    ((hf (t + d) ⟨by linarith [ht.1], by linarith [ht.2]⟩).of_le (by norm_cast; omega))
    ((hf t ⟨ht.1, by linarith [ht.2]⟩).of_le (by norm_cast; omega)), fun t ht => ?_⟩
  have hsub : Set.Icc t (t + d) ⊆ Set.Icc a b :=
    fun s hs => ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  rw [iteratedDeriv_fwdDiff ((hf (t + d) (hsub ⟨by linarith, le_rfl⟩)).of_le (by norm_cast; omega))
    ((hf t (hsub ⟨le_rfl, by linarith⟩)).of_le (by norm_cast; omega))]
  obtain ⟨ξ, hξ, heq⟩ := exists_step_diff_eq_deriv (g := iteratedDeriv m f)
    (g' := iteratedDeriv (m + 1) f) hd t hsub fun s hs =>
    hasDerivAt_iteratedDeriv (hf s hs) (by norm_cast; omega)
  rw [heq, abs_mul, abs_of_pos hd]
  obtain ⟨hlo, hhi⟩ := hbounds ξ (hsub (Set.Ioo_subset_Icc_self hξ))
  exact ⟨mul_le_mul_of_nonneg_left hlo hd.le, mul_le_mul_of_nonneg_left hhi hd.le⟩
private lemma weyl_triple_sum_bounds {H : ℕ} {lam : ℝ} (hH1 : 1 ≤ H) :
    (∑ h₁ ∈ Ico 1 H, ∑ h₂ ∈ Ico 1 H, ∑ h₃ ∈ Ico 1 H,
      sqrt ((h₁ : ℝ) * h₂ * h₃ * lam) ≤ (H : ℝ) ^ (9 / 2 : ℝ) * sqrt lam) ∧
    (∑ h₁ ∈ Ico 1 H, ∑ h₂ ∈ Ico 1 H, ∑ h₃ ∈ Ico 1 H,
      1 / sqrt ((h₁ : ℝ) * h₂ * h₃ * lam) ≤ 8 * (H : ℝ) ^ (3 / 2 : ℝ) / sqrt lam) := by
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hcube : ∀ (u : ℕ → ℝ) (c : ℝ), ∑ h₁ ∈ Ico 1 H, ∑ h₂ ∈ Ico 1 H, ∑ h₃ ∈ Ico 1 H,
      u h₁ * (u h₂ * (u h₃ * c)) = (∑ h ∈ Ico 1 H, u h) ^ 3 * c := fun u c => by
    simp_rw [← mul_sum, ← sum_mul]; ring
  refine ⟨?_, ?_⟩
  · have hf1 : ∀ h₁ h₂ h₃ : ℕ, sqrt ((h₁ : ℝ) * h₂ * h₃ * lam) =
        sqrt h₁ * (sqrt h₂ * (sqrt h₃ * sqrt lam)) := fun _ _ _ => by
      rw [sqrt_mul (by positivity), sqrt_mul (by positivity), sqrt_mul (by positivity)]; ring
    simp_rw [hf1, hcube]
    have hsum : ∑ h ∈ Ico 1 H, sqrt h ≤ (H : ℝ) ^ (3 / 2 : ℝ) := by
      refine (sum_le_sum (g := fun _ => sqrt H) fun h hh =>
        sqrt_le_sqrt (by exact_mod_cast (mem_Ico.mp hh).2.le)).trans ?_
      rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
      refine (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le H 1 : ((H - 1 : ℕ) : ℝ) ≤ H)
        (sqrt_nonneg _)).trans_eq ?_
      rw [sqrt_eq_rpow, ← rpow_one_add' hH_pos.le (by norm_num)]; norm_num
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg fun _ _ => sqrt_nonneg _)
      hsum 3) (by positivity)).trans_eq ?_
    rw [← rpow_natCast ((H : ℝ) ^ (3 / 2 : ℝ)) 3, ← rpow_mul hH_pos.le]; norm_num
  · let a : ℕ → ℝ := fun h => (h : ℝ) ^ (-(1 : ℝ) / 2)
    have hf2 : ∀ h₁ h₂ h₃ : ℕ, 1 / sqrt ((h₁ : ℝ) * h₂ * h₃ * lam) =
        a h₁ * (a h₂ * (a h₃ * (1 / sqrt lam))) := fun _ _ _ => by
      rw [sqrt_mul (by positivity), sqrt_mul (by positivity), sqrt_mul (by positivity)]
      simp only [a, show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring,
        rpow_neg (Nat.cast_nonneg _), ← sqrt_eq_rpow]; ring
    simp_rw [hf2, hcube]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity)
      (sum_rpow_neg_half_le H) 3) (by positivity)).trans_eq ?_
    rw [mul_pow, sqrt_eq_rpow, ← rpow_natCast ((H : ℝ) ^ (1 / 2 : ℝ)) 3,
      ← rpow_mul hH_pos.le]; norm_num; ring
private lemma add_pow8_le_pow8_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 8 + b ^ 8 ≤ (a + b) ^ 8 := by
  have h2 : a ^ 4 + b ^ 4 ≤ ((a + b) ^ 2) ^ 2 :=
    (by nlinarith [sq_nonneg a, sq_nonneg b] : a ^ 4 + b ^ 4 ≤ (a ^ 2 + b ^ 2) ^ 2).trans
      (pow_le_pow_left₀ (by positivity) (by nlinarith : a ^ 2 + b ^ 2 ≤ (a + b) ^ 2) 2)
  exact (by nlinarith [pow_nonneg ha 4, pow_nonneg hb 4] : a ^ 8 + b ^ 8 ≤ (a ^ 4 + b ^ 4) ^ 2
    ).trans ((pow_le_pow_left₀ (by positivity) h2 2).trans_eq (by ring))
private lemma weyl_fifth_deriv_algebra {S L lam eta : ℝ} {H : ℕ}
    (hL : 0 < L) (hlam : 0 < lam) (heta : 1 ≤ eta) (hH1 : 1 ≤ H)
    (hH_le : (H : ℝ) ≤ lam ^ (-(1 : ℝ) / 5)) (hX_le : lam ^ (-(1 : ℝ) / 5) ≤ 2 * (H : ℝ))
    (hbound : S ^ 8 ≤ 75904 * L ^ 8 / (H : ℝ) + 131072 * L ^ 7 / (H : ℝ) ^ 3 *
      (13 * eta * L * ((H : ℝ) ^ (9 / 2 : ℝ) * sqrt lam) +
        13 * (8 * (H : ℝ) ^ (3 / 2 : ℝ) / sqrt lam))) :
    S ≤ 10 * eta ^ ((1 : ℝ) / 8) * L *
      (lam ^ ((1 : ℝ) / 40) + (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 40)) := by
  set X : ℝ := lam ^ (-(1 : ℝ) / 5); have hX_pos : 0 < X := by positivity
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have ht1 : 75904 * L ^ 8 / (H : ℝ) ≤ 151808 * eta * L ^ 8 * lam ^ ((1 : ℝ) / 5) := by
    have hinv : 1 / (H : ℝ) ≤ 2 * lam ^ ((1 : ℝ) / 5) := by
      simpa [X, show (-(1 : ℝ) / 5) = -((1 : ℝ) / 5) by ring, rpow_neg hlam.le] using
        (div_le_div_iff₀ hH_pos hX_pos).mpr (by linarith : 1 * X ≤ 2 * H)
    refine (by rw [div_eq_mul_one_div]; gcongr :
      75904 * L ^ 8 / (H : ℝ) ≤ 75904 * L ^ 8 * (2 * lam ^ ((1 : ℝ) / 5))).trans ?_
    nlinarith [show 0 ≤ L ^ 8 * lam ^ ((1 : ℝ) / 5) by positivity]
  have ht2 : 131072 * L ^ 7 / (H : ℝ) ^ 3 * (13 * eta * L * ((H : ℝ) ^ (9 / 2 : ℝ) * sqrt lam)) ≤
      1703936 * eta * L ^ 8 * lam ^ ((1 : ℝ) / 5) := by
    have hHpow : (H : ℝ) ^ (9 / 2 : ℝ) / (H : ℝ) ^ 3 = (H : ℝ) ^ (3 / 2 : ℝ) := by
      rw [← rpow_natCast (H : ℝ) 3, ← rpow_sub hH_pos]; norm_num
    have hbd : (H : ℝ) ^ (3 / 2 : ℝ) * sqrt lam ≤ lam ^ ((1 : ℝ) / 5) := by
      refine (mul_le_mul_of_nonneg_right (rpow_le_rpow hH_pos.le hH_le (by norm_num))
        (by positivity)).trans_eq ?_
      simp only [X, sqrt_eq_rpow]; rw [← rpow_mul hlam.le, ← rpow_add hlam]; norm_num
    rw [show 131072 * L ^ 7 / (H : ℝ) ^ 3 * (13 * eta * L * ((H : ℝ) ^ (9 / 2 : ℝ) * sqrt lam)) =
      1703936 * eta * L ^ 8 * (((H : ℝ) ^ (9 / 2 : ℝ) / (H : ℝ) ^ 3) * sqrt lam) by ring, hHpow]
    gcongr
  have ht3 : 131072 * L ^ 7 / (H : ℝ) ^ 3 * (13 * (8 * (H : ℝ) ^ (3 / 2 : ℝ) / sqrt lam)) ≤
      50000000 * eta * L ^ 8 * (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 5) := by
    have hHpow : (H : ℝ) ^ (3 / 2 : ℝ) / (H : ℝ) ^ 3 = (H : ℝ) ^ (-(3 : ℝ) / 2) := by
      rw [← rpow_natCast (H : ℝ) 3, ← rpow_sub hH_pos]; norm_num
    have hbd : (H : ℝ) ^ (-(3 : ℝ) / 2) / sqrt lam ≤ 3 * lam ^ (-(1 : ℝ) / 5) := by
      have hpow_le := rpow_le_rpow_of_nonpos (by positivity) (by linarith : X / 2 ≤ H)
        (by norm_num : -(3 : ℝ) / 2 ≤ 0)
      have h2pow : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
        have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ 3 ^ 2 := by
          rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
        nlinarith [rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (3 / 2 : ℝ)]
      have h2eq : (2 : ℝ) ^ (-(3 : ℝ) / 2) = ((2 : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        rw [show (-(3 : ℝ) / 2) = -(3 / 2 : ℝ) by ring, rpow_neg (by norm_num)]
      have hXeq : X ^ (-(3 : ℝ) / 2) / sqrt lam = lam ^ (-(1 : ℝ) / 5) := by
        simp only [X, sqrt_eq_rpow]; rw [← rpow_mul hlam.le, ← rpow_sub hlam]; norm_num
      calc (H : ℝ) ^ (-(3 : ℝ) / 2) / sqrt lam
          ≤ (X / 2) ^ (-(3 : ℝ) / 2) / sqrt lam := by gcongr
        _ = (2 : ℝ) ^ (3 / 2 : ℝ) * lam ^ (-(1 : ℝ) / 5) := by
            rw [div_rpow hX_pos.le (by norm_num), h2eq, div_inv_eq_mul, mul_div_right_comm,
              hXeq, mul_comm]
        _ ≤ 3 * lam ^ (-(1 : ℝ) / 5) := by gcongr
    have hLrew : L ^ 7 * lam ^ (-(1 : ℝ) / 5) = L ^ 8 * (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 5) := by
      rw [mul_rpow hlam.le (pow_nonneg hL.le 5), ← rpow_natCast L 5, ← rpow_mul hL.le]; norm_num
      rw [rpow_neg_one]; field_simp [hL.ne']
    calc _ = 13631488 * L ^ 7 * (((H : ℝ) ^ (3 / 2 : ℝ) / (H : ℝ) ^ 3) / sqrt lam) := by ring
      _ ≤ 13631488 * L ^ 7 * (3 * lam ^ (-(1 : ℝ) / 5)) := by rw [hHpow]; gcongr
      _ = 40894464 * L ^ 8 * (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 5) := by
          rw [show 13631488 * L ^ 7 * (3 * lam ^ (-(1 : ℝ) / 5)) =
            40894464 * (L ^ 7 * lam ^ (-(1 : ℝ) / 5)) by ring, hLrew]; ring
      _ ≤ 50000000 * eta * L ^ 8 * (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 5) := by
          nlinarith [show 0 ≤ L ^ 8 * (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 5) by positivity]
  have hsum8 : S ^ 8 ≤ 10 ^ 8 * eta * L ^ 8 *
      (lam ^ ((1 : ℝ) / 5) + (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 5)) := by
    have hexp : 131072 * L ^ 7 / (H : ℝ) ^ 3 *
        (13 * eta * L * ((H : ℝ) ^ (9 / 2 : ℝ) * sqrt lam) +
          13 * (8 * (H : ℝ) ^ (3 / 2 : ℝ) / sqrt lam)) =
      131072 * L ^ 7 / (H : ℝ) ^ 3 * (13 * eta * L * ((H : ℝ) ^ (9 / 2 : ℝ) * sqrt lam)) +
      131072 * L ^ 7 / (H : ℝ) ^ 3 * (13 * (8 * (H : ℝ) ^ (3 / 2 : ℝ) / sqrt lam)) := by ring
    nlinarith [show 0 ≤ eta * L ^ 8 * lam ^ ((1 : ℝ) / 5) by positivity,
      show 0 ≤ eta * L ^ 8 * (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 5) by positivity]
  refine le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) (by positivity) (hsum8.trans ?_)
  have heta8 : (eta ^ ((1 : ℝ) / 8)) ^ (8 : ℕ) = eta := by
    rw [← rpow_natCast, ← rpow_mul (by linarith)]; norm_num
  have hp1 : (lam ^ ((1 : ℝ) / 40)) ^ (8 : ℕ) = lam ^ ((1 : ℝ) / 5) := by
    rw [← rpow_natCast, ← rpow_mul hlam.le]; norm_num
  have hp2 : ((lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 40)) ^ (8 : ℕ) =
      (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 5) := by
    rw [← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
  have hpow_add : lam ^ ((1 : ℝ) / 5) + (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 5) ≤
      (lam ^ ((1 : ℝ) / 40) + (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 40)) ^ (8 : ℕ) := by
    rw [← hp1, ← hp2]; exact add_pow8_le_pow8_add (by positivity) (by positivity)
  exact (mul_le_mul_of_nonneg_left hpow_add (by positivity)).trans_eq
    (by rw [mul_pow, mul_pow, mul_pow, heta8])

private lemma weyl_fifth_deriv_inner {M N h₁ h₂ h₃ : ℕ} {L lam eta : ℝ} {f : ℝ → ℝ}
    (hL_eq : L = ((Icc M N).card : ℝ)) (hlam : 0 < lam) (heta : 1 ≤ eta)
    (hh1 : 1 ≤ h₁) (hh2 : 1 ≤ h₂) (hh3 : 1 ≤ h₃)
    (hf : ∀ t ∈ Set.Icc (M : ℝ) (N : ℝ), ContDiffAt ℝ 5 f t) (hf5 : ∀ t ∈ Set.Icc (M : ℝ) (N : ℝ),
      lam ≤ |iteratedDeriv 5 f t| ∧ |iteratedDeriv 5 f t| ≤ eta * lam) :
    (if M + h₁ + h₂ + h₃ ≤ N then ‖∑ n ∈ Icc M (N - (h₁ + h₂ + h₃)),
      eChar (fwdDiff h₃ (fwdDiff h₂ (fwdDiff h₁ f)) n)‖ else 0) ≤
    13 * (eta * L * sqrt ((h₁ : ℝ) * h₂ * h₃ * lam) +
      1 / sqrt ((h₁ : ℝ) * h₂ * h₃ * lam)) := by
  have hh1p : (0 : ℝ) < h₁ := Nat.cast_pos.mpr (by omega)
  have hh2p : (0 : ℝ) < h₂ := Nat.cast_pos.mpr (by omega)
  have hh3p : (0 : ℝ) < h₃ := Nat.cast_pos.mpr (by omega)
  split_ifs with hM123
  · have hM_r : (M : ℝ) + h₁ + h₂ + h₃ ≤ N := by exact_mod_cast hM123
    have hN3_eq : ((N - (h₁ + h₂ + h₃) : ℕ) : ℝ) = (N : ℝ) - h₁ - h₂ - h₃ := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add]; ring
    have hd1 := fwdDiff_iteratedDeriv_bounds (m := 4) hh1p (by linarith) hf hf5
    have hd2 := fwdDiff_iteratedDeriv_bounds (m := 3) hh2p (by linarith) hd1.1 hd1.2
    have hd3 := fwdDiff_iteratedDeriv_bounds (m := 2) hh3p (by linarith) hd2.1 hd2.2
    set g := fwdDiff h₃ (fwdDiff h₂ (fwdDiff h₁ f))
    have hg_cd : ∀ t ∈ Set.Icc (M : ℝ) ((N - (h₁ + h₂ + h₃) : ℕ) : ℝ), ContDiffAt ℝ 2 g t := by
      rw [hN3_eq]; exact hd3.1
    have hvdc := vdc_second_deriv (by omega) (by positivity : 0 < (h₁ : ℝ) * h₂ * h₃ * lam) heta
      (fun t ht => ((hg_cd t ht).differentiableAt (by norm_num)).hasDerivAt)
      (fun t ht => by simpa [iteratedDeriv_one] using
        hasDerivAt_iteratedDeriv (i := 1) (hg_cd t ht) (by norm_num))
      (fun t ht => (contDiffAt_iteratedDeriv (m := 0) (i := 2) (hg_cd t ht)
        (by norm_num)).continuousAt.continuousWithinAt)
      fun t ht => by
        rw [hN3_eq] at ht; obtain ⟨h1, h2⟩ := hd3.2 t ht; exact ⟨by linarith, by linarith⟩
    have hL_sub : ((N - (h₁ + h₂ + h₃) - M + 1 : ℕ) : ℝ) ≤ L := by
      rw [show N - (h₁ + h₂ + h₃) - M + 1 = (Icc M (N - (h₁ + h₂ + h₃))).card by
        rw [Nat.card_Icc]; omega, hL_eq]
      exact_mod_cast card_le_card (Icc_subset_Icc_right (Nat.sub_le N _))
    exact hvdc.trans (by gcongr)
  · rw [hL_eq]; have : 0 ≤ ((Icc M N).card : ℝ) := Nat.cast_nonneg _; positivity

theorem weyl_fifth_deriv {M N : ℕ} {L_max lam eta : ℝ} {f : ℝ → ℝ}
    (hlam : 0 < lam) (heta : 1 ≤ eta) (hL_max : 1 ≤ L_max)
    (hcard : ((Finset.Icc M N).card : ℝ) ≤ L_max)
    (hf : ∀ t ∈ Set.Icc (M : ℝ) (N : ℝ), ContDiffAt ℝ 5 f t) (hf5 : ∀ t ∈ Set.Icc (M : ℝ) (N : ℝ),
      lam ≤ |iteratedDeriv 5 f t| ∧ |iteratedDeriv 5 f t| ≤ eta * lam) :
    ‖∑ n ∈ Finset.Icc M N, eChar (f n)‖ ≤ 10 * eta ^ ((1 : ℝ) / 8) * L_max *
      (lam ^ ((1 : ℝ) / 40) + (lam * L_max ^ (5 : ℕ)) ^ (-(1 : ℝ) / 40)) := by
  set L : ℝ := ((Icc M N).card : ℝ); have hL_nn : 0 ≤ L := Nat.cast_nonneg _
  set S : ℝ := ‖∑ n ∈ Icc M N, eChar (f n)‖
  have htriv : S ≤ L := (norm_sum_le _ _).trans_eq (by simp [norm_eChar, L])
  have heta_pow : 1 ≤ eta ^ ((1 : ℝ) / 8) := one_le_rpow heta (by norm_num)
  suffices hL_bound : S ≤ 10 * eta ^ ((1 : ℝ) / 8) * L *
      (lam ^ ((1 : ℝ) / 40) + (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 40)) by
    rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
    · rw [← hL0, mul_zero, zero_mul] at hL_bound; exact hL_bound.trans (by positivity)
    · have hrew : ∀ {x : ℝ}, 0 < x → x * (lam * x ^ (5 : ℕ)) ^ (-(1 : ℝ) / 40) =
          x ^ ((7 : ℝ) / 8) * lam ^ (-(1 : ℝ) / 40) := fun {x} hx => by
        rw [mul_rpow hlam.le (pow_nonneg hx.le 5), ← rpow_natCast x 5, ← rpow_mul hx.le,
          Nat.cast_ofNat, show x * (lam ^ (-(1 : ℝ) / 40) * x ^ ((5 : ℝ) * (-(1 : ℝ) / 40))) =
            (x ^ (1 : ℝ) * x ^ ((5 : ℝ) * (-(1 : ℝ) / 40))) * lam ^ (-(1 : ℝ) / 40) by
              rw [rpow_one]; ring, ← rpow_add hx]; norm_num
      have ht2 : L * (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 40) ≤
          L_max * (lam * L_max ^ (5 : ℕ)) ^ (-(1 : ℝ) / 40) := by
        rw [hrew hL_pos, hrew (by linarith)]; gcongr
      have ht1 : L * lam ^ ((1 : ℝ) / 40) ≤ L_max * lam ^ ((1 : ℝ) / 40) := by gcongr
      nlinarith
  rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos; · rw [← hL0] at htriv ⊢; simpa using htriv
  by_cases htriv_case : 1 < lam ∨ lam * L ^ (5 : ℕ) < 1
  · have h1 : 1 ≤ lam ^ ((1 : ℝ) / 40) + (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 40) := by
      rcases htriv_case with h1 | h2
      · linarith [one_le_rpow h1.le (by norm_num : (0 : ℝ) ≤ 1 / 40),
          show 0 ≤ (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 40) by positivity]
      · have hp : 1 ≤ (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 40) := by
          rw [show (-(1 : ℝ) / 40) = -((1 : ℝ) / 40) by ring, rpow_neg (by positivity)]
          exact (one_le_inv₀ (by positivity)).mpr (rpow_le_one (by positivity) h2.le (by norm_num))
        linarith [show 0 ≤ lam ^ ((1 : ℝ) / 40) by positivity]
    have hfac : 1 ≤ 10 * eta ^ ((1 : ℝ) / 8) *
        (lam ^ ((1 : ℝ) / 40) + (lam * L ^ (5 : ℕ)) ^ (-(1 : ℝ) / 40)) := by nlinarith
    nlinarith
  push Not at htriv_case; obtain ⟨hlam1, hF1⟩ := htriv_case
  set X : ℝ := lam ^ (-(1 : ℝ) / 5)
  have hX_ge1 : 1 ≤ X := by
    simp only [X, show (-(1 : ℝ) / 5) = -((1 : ℝ) / 5) by ring, rpow_neg hlam.le]
    exact (one_le_inv₀ (by positivity)).mpr (rpow_le_one hlam.le hlam1 (by norm_num))
  have hX_leL : X ≤ L := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) hL_nn ?_
    simp only [X]; rw [← rpow_natCast, ← rpow_mul hlam.le]; norm_num
    rw [rpow_neg_one]; exact (inv_le_iff_one_le_mul₀' hlam).mpr hF1
  set H : ℕ := ⌊X⌋₊; have hH1 : 1 ≤ H := Nat.le_floor (by norm_cast)
  have hH_leX : (H : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hX_le2H : X ≤ 2 * (H : ℝ) := by
    linarith [Nat.lt_floor_add_one X, (by exact_mod_cast hH1 : (1 : ℝ) ≤ H)]
  have hA3 := weyl_van_der_corput_three_steps (M := M) (N := N) hH1 (hH_leX.trans hX_leL) f
  obtain ⟨htp1, htp2⟩ := weyl_triple_sum_bounds (lam := lam) hH1
  have htriple : ∑ h₁ ∈ Ico 1 H, ∑ h₂ ∈ Ico 1 H, ∑ h₃ ∈ Ico 1 H,
      (if M + h₁ + h₂ + h₃ ≤ N then ‖∑ n ∈ Icc M (N - (h₁ + h₂ + h₃)),
        eChar (fwdDiff h₃ (fwdDiff h₂ (fwdDiff h₁ f)) n)‖ else 0) ≤
      13 * eta * L * ((H : ℝ) ^ (9 / 2 : ℝ) * sqrt lam) +
        13 * (8 * (H : ℝ) ^ (3 / 2 : ℝ) / sqrt lam) :=
    calc _ ≤ ∑ h₁ ∈ Ico 1 H, ∑ h₂ ∈ Ico 1 H, ∑ h₃ ∈ Ico 1 H,
            (13 * eta * L * sqrt ((h₁ : ℝ) * h₂ * h₃ * lam) +
              13 * (1 / sqrt ((h₁ : ℝ) * h₂ * h₃ * lam))) :=
          sum_le_sum fun h₁ hh₁ => sum_le_sum fun h₂ hh₂ => sum_le_sum fun h₃ hh₃ => by
            linarith [weyl_fifth_deriv_inner (L := L) rfl hlam heta (mem_Ico.mp hh₁).1
              (mem_Ico.mp hh₂).1 (mem_Ico.mp hh₃).1 hf hf5]
      _ = 13 * eta * L * (∑ h₁ ∈ Ico 1 H, ∑ h₂ ∈ Ico 1 H, ∑ h₃ ∈ Ico 1 H,
            sqrt ((h₁ : ℝ) * h₂ * h₃ * lam)) +
          13 * (∑ h₁ ∈ Ico 1 H, ∑ h₂ ∈ Ico 1 H, ∑ h₃ ∈ Ico 1 H,
            1 / sqrt ((h₁ : ℝ) * h₂ * h₃ * lam)) := by simp_rw [sum_add_distrib, ← mul_sum]
      _ ≤ 13 * eta * L * ((H : ℝ) ^ (9 / 2 : ℝ) * sqrt lam) +
            13 * (8 * (H : ℝ) ^ (3 / 2 : ℝ) / sqrt lam) := by gcongr
  have hS8 : S ^ 8 ≤ 75904 * L ^ 8 / (H : ℝ) + 131072 * L ^ 7 / (H : ℝ) ^ 3 *
      (13 * eta * L * ((H : ℝ) ^ (9 / 2 : ℝ) * sqrt lam) +
        13 * (8 * (H : ℝ) ^ (3 / 2 : ℝ) / sqrt lam)) := hA3.trans (by gcongr)
  exact weyl_fifth_deriv_algebra hL_pos hlam heta hH1 hH_leX hX_le2H hS8

end SingmastersConjecture.Equidistribution
