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

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import SingmastersConjecture.Prerequisites.VinogradovMVT
public import SingmastersConjecture.Statements

/-!
# Proof of Vinogradov's Exponential Sum Estimate (`VinogradovExpSum`)

This module proves `SingmastersConjecture.VinogradovExpSum` (Lemma 4.1 of
Matomäki–Radziwiłł–Shao–Tao–Teräväinen, arXiv:2106.03335; Iwaniec–Kowalski, Theorem 8.25)
unconditionally from Mathlib and `VinogradovMVT.lean`.

## Proof Outline
1. **1D Weyl sums**: geometric series bound `‖∑_{h=-H}^H e(x h)‖ ≤ min(2H+1, 1/(2‖x‖))` and
   summation over `|u| ≤ H` via harmonic series for `0 < |θ| ≤ 1/2`.
2. **Double-Hölder reduction**: reduces the bilinear Weyl sum `∑_{x,y=1}^V e(∑ β_r (xy)^r)` to
   `J_{s, k}(V)^2` times the product of 1D linear exponential sums over `r = 1, ..., k`.
3. **Triangle saving**: for `L = log F / log X ≥ 4` and `r ∈ [⌈1.02 L⌉, ⌊1.96 L⌋]`, the
   derivative bounds force `0 < |β_r| ≤ 1/2` and yield an aggregate saving of `≥ 0.14 L^2 log X`.
4. **Taylor approximation + bilinear shift**: replaces `f(n + xy)` by its degree-`k` Taylor
   polynomial (`k = ⌈2.2 L⌉`) on the interior of `[a, b]` with error `O(X^(1/2))`, and combines
   with `vinogradov_mvt` (`l = 4k`, `s = 5k^2`) to beat `-2^(-18) (log X)^3 / (log F)^2`.
-/

@[expose] public section

noncomputable section

open Real Finset

namespace SingmastersConjecture.Prerequisites

/-! ## Section 1: Character Bounds, 1D Geometric Sums, and Harmonic Sums -/

/-- Distance from a real number `x` to the nearest integer: `‖x‖ = |x - round x|`. -/
def distToInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

lemma distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x := abs_nonneg _

lemma distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := abs_sub_round x

/-- Exact identity `‖eChar t - 1‖ = 2 * |sin (π * t)|`. -/
lemma norm_eChar_sub_one (t : ℝ) : ‖eChar t - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
  have hsq : ‖eChar t - 1‖ ^ 2 = (2 * |Real.sin (Real.pi * t)|) ^ 2 := by
    have harg : 2 * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hexp : eChar t - 1 =
        ((Real.cos (2 * Real.pi * t) - 1 : ℝ) : ℂ) +
          ((Real.sin (2 * Real.pi * t) : ℝ) : ℂ) * Complex.I := by
      unfold eChar
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast
      ring
    rw [← Complex.normSq_eq_norm_sq, hexp]
    have hre :
        (((Real.cos (2 * Real.pi * t) - 1 : ℝ) : ℂ) +
            ((Real.sin (2 * Real.pi * t) : ℝ) : ℂ) * Complex.I).re =
          Real.cos (2 * Real.pi * t) - 1 := by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
    have him :
        (((Real.cos (2 * Real.pi * t) - 1 : ℝ) : ℂ) +
            ((Real.sin (2 * Real.pi * t) : ℝ) : ℂ) * Complex.I).im =
          Real.sin (2 * Real.pi * t) := by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, mul_zero, mul_one, add_zero, zero_add]
    rw [Complex.normSq_apply, hre, him]
    have hcos : Real.cos (2 * Real.pi * t) = 1 - 2 * Real.sin (Real.pi * t) ^ 2 := by
      rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.cos_two_mul']
      have := Real.sin_sq_add_cos_sq (Real.pi * t)
      linarith
    have hsin : Real.sin (2 * Real.pi * t) =
        2 * Real.sin (Real.pi * t) * Real.cos (Real.pi * t) := by
      rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.sin_two_mul]
    rw [hcos, hsin, mul_pow, sq_abs]
    have hpyth := Real.sin_sq_add_cos_sq (Real.pi * t)
    nlinarith
  have h1 : 0 ≤ ‖eChar t - 1‖ := norm_nonneg _
  have h2 : 0 ≤ 2 * |Real.sin (Real.pi * t)| := by positivity
  nlinarith

/-- Lipschitz bound for the additive character `eChar`. -/
lemma norm_eChar_sub_le (u v : ℝ) : ‖eChar u - eChar v‖ ≤ 2 * Real.pi * |u - v| := by
  have hfact : eChar u - eChar v = eChar v * (eChar (u - v) - 1) := by
    rw [mul_sub, mul_one, ← eChar_add, add_sub_cancel]
  rw [hfact, norm_mul, norm_eChar, one_mul, norm_eChar_sub_one]
  have hsin : |Real.sin (Real.pi * (u - v))| ≤ |Real.pi * (u - v)| := Real.abs_sin_le_abs
  rw [abs_mul, abs_of_pos Real.pi_pos] at hsin
  linarith

/-- Jordan lower bound: `4 * distToInt x ≤ ‖eChar x - 1‖`. -/
lemma four_mul_distToInt_le_norm_eChar_sub_one (x : ℝ) :
    4 * distToInt x ≤ ‖eChar x - 1‖ := by
  have hper : eChar x = eChar (x - (round x : ℝ)) := by
    have h := eChar_add_int (x - (round x : ℝ)) (round x)
    rw [sub_add_cancel] at h
    exact h
  rw [hper, norm_eChar_sub_one]
  have hsin_abs : |Real.sin (Real.pi * (x - (round x : ℝ)))| =
      Real.sin (Real.pi * distToInt x) := by
    unfold distToInt
    rcases le_total 0 (x - (round x : ℝ)) with hnn | hnp
    · rw [abs_of_nonneg hnn]
      have hle : Real.pi * (x - (round x : ℝ)) ≤ Real.pi / 2 := by
        have := abs_sub_round x
        rw [abs_of_nonneg hnn] at this
        nlinarith [Real.pi_pos]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by linarith [Real.pi_pos]))
    · rw [abs_of_nonpos hnp]
      have hnn' : 0 ≤ -(x - (round x : ℝ)) := neg_nonneg.mpr hnp
      have hle : Real.pi * (-(x - (round x : ℝ))) ≤ Real.pi / 2 := by
        have := abs_sub_round x
        rw [abs_of_nonpos hnp] at this
        nlinarith [Real.pi_pos]
      have hsin_nn : 0 ≤ Real.sin (Real.pi * (-(x - (round x : ℝ)))) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      rw [mul_neg, Real.sin_neg] at hsin_nn ⊢
      exact abs_of_nonpos (by linarith)
  rw [hsin_abs]
  have h0 : 0 ≤ Real.pi * distToInt x := by
    have := distToInt_nonneg x; positivity
  have hpi2 : Real.pi * distToInt x ≤ Real.pi / 2 := by
    have := distToInt_le_half x; nlinarith [Real.pi_pos]
  have hjordan := Real.mul_le_sin h0 hpi2
  have hcancel : 2 / Real.pi * (Real.pi * distToInt x) = 2 * distToInt x := by
    field_simp [Real.pi_ne_zero]
  linarith

/-- Trivial bound on the symmetric 1D geometric exponential sum. -/
lemma norm_sum_eChar_Icc_le_card (H : ℕ) (x : ℝ) :
    ‖∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), eChar (x * (h : ℝ))‖ ≤ 2 * (H : ℝ) + 1 := by
  calc
    ‖∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), eChar (x * (h : ℝ))‖
        ≤ ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), ‖eChar (x * (h : ℝ))‖ := norm_sum_le _ _
    _ = ∑ _h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun _ _ => norm_eChar _
    _ = ((Finset.Icc (-(H : ℤ)) (H : ℤ)).card : ℝ) := by simp
    _ = 2 * (H : ℝ) + 1 := by
          have hcard : (Finset.Icc (-(H : ℤ)) (H : ℤ)).card = 2 * H + 1 := by
            rw [Int.card_Icc]; omega
          rw [hcard]; push_cast; ring

/-- Geometric series bound on the symmetric 1D exponential sum when `distToInt x > 0`. -/
lemma norm_sum_eChar_Icc_le_inv (H : ℕ) {x : ℝ} (hx : 0 < distToInt x) :
    ‖∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), eChar (x * (h : ℝ))‖ ≤ 1 / (2 * distToInt x) := by
  set S : ℂ := ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), eChar (x * (h : ℝ))
  have hgeom_sum :
      S = eChar (x * (-(H : ℤ) : ℝ)) * ∑ n ∈ Finset.range (2 * H + 1), (eChar x) ^ n := by
    dsimp only [S]
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun h _ => (h + (H : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro h hh
      rcases Finset.mem_Icc.mp hh with ⟨h1, h2⟩
      rw [Finset.mem_range]
      omega
    · intro h₁ hh₁ h₂ hh₂ heq
      rcases Finset.mem_Icc.mp hh₁ with ⟨h1, _⟩
      rcases Finset.mem_Icc.mp hh₂ with ⟨h2, _⟩
      omega
    · intro n hn
      rw [Finset.mem_range] at hn
      refine ⟨(n : ℤ) - (H : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro h hh
      rcases Finset.mem_Icc.mp hh with ⟨h1, _⟩
      have hpow : ∀ m : ℕ, (eChar x) ^ m = eChar (x * (m : ℝ)) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, ih, ← eChar_add]
          congr 1; push_cast; ring
      rw [hpow, ← eChar_add]
      congr 1
      have hnat : ((h + (H : ℤ)).toNat : ℤ) = h + (H : ℤ) := Int.toNat_of_nonneg (by omega)
      have hreal : ((h + (H : ℤ)).toNat : ℝ) = (h : ℝ) + (H : ℝ) := by exact_mod_cast hnat
      rw [hreal]
      push_cast; ring
  have htel : ‖(eChar x - 1) * S‖ ≤ 2 := by
    rw [hgeom_sum, mul_left_comm, mul_comm (eChar x - 1), geom_sum_mul, norm_mul, norm_eChar,
      one_mul]
    calc
      ‖(eChar x) ^ (2 * H + 1) - 1‖ ≤ ‖(eChar x) ^ (2 * H + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_eChar, one_pow, norm_one]; norm_num
  have hlb := four_mul_distToInt_le_norm_eChar_sub_one x
  have hmul : 4 * distToInt x * ‖S‖ ≤ 2 := by
    calc
      4 * distToInt x * ‖S‖ ≤ ‖eChar x - 1‖ * ‖S‖ :=
        mul_le_mul_of_nonneg_right hlb (norm_nonneg S)
      _ = ‖(eChar x - 1) * S‖ := (norm_mul _ _).symm
      _ ≤ 2 := htel
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Elementary harmonic series upper bound: `∑_{j=1}^M 1/j ≤ 1 + log M` for `M ≥ 1`. -/
lemma harmonic_sum_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  induction M with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp
    · have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hm_pos' : (0 : ℝ) < m := by exact_mod_cast hm_pos
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos' hm1_pos)
        rw [Real.log_div hm_pos'.ne' hm1_pos.ne'] at hlog
        have hsub : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hm1_pos.ne']; ring
        linarith
      linarith [ih hm_pos]

/-- Harmonic-block summation helper: if `g : A → Icc 0 M_t` is injective and `f u` is bounded by
`2 H + 1` when `g u = 0` and `1 / (2 t g u)` otherwise, then `∑ u ∈ A, f u` is bounded by
`(2 H + 1) + (1 / (2 t)) (1 + log (1 / t))`. -/
private lemma sum_harmonic_step_le {H M_t : ℕ} {t : ℝ}
    (ht_pos : 0 < t)
    (hMt_ge1 : 1 ≤ M_t) (hlog_Mt : Real.log (M_t : ℝ) ≤ Real.log (1 / t))
    (A : Finset ℕ) (f : ℕ → ℝ) (g : ℕ → ℕ)
    (hg_mem : ∀ u ∈ A, g u ∈ Finset.Icc 0 M_t)
    (hg_inj : Set.InjOn g (A : Set ℕ))
    (hf_le : ∀ u ∈ A, f u ≤ if g u = 0 then 2 * (H : ℝ) + 1 else 1 / (2 * t * (g u : ℝ))) :
    ∑ u ∈ A, f u ≤ (2 * (H : ℝ) + 1) + (1 / (2 * t)) * (1 + Real.log (1 / t)) := by
  let F : ℕ → ℝ := fun j => if j = 0 then 2 * (H : ℝ) + 1 else 1 / (2 * t * (j : ℝ))
  calc
    ∑ u ∈ A, f u ≤ ∑ u ∈ A, F (g u) := Finset.sum_le_sum hf_le
    _ = ∑ j ∈ A.image g, F j :=
          (Finset.sum_image (f := F) (g := g) (fun u₁ h₁ u₂ h₂ h => hg_inj h₁ h₂ h)).symm
    _ ≤ ∑ j ∈ Finset.Icc 0 M_t, F j := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr hg_mem) fun j _ _ => ?_
          dsimp only [F]; split_ifs <;> positivity
    _ = (2 * (H : ℝ) + 1) + ∑ j ∈ Finset.Icc 1 M_t, 1 / (2 * t * (j : ℝ)) := by
          have hIcc : Finset.Icc 0 M_t = insert 0 (Finset.Icc 1 M_t) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          dsimp only [F]
          simp only [↓reduceIte]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj0 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
          rw [if_neg hj0]
    _ = (2 * (H : ℝ) + 1) + (1 / (2 * t)) * ∑ j ∈ Finset.Icc 1 M_t, (1 : ℝ) / (j : ℝ) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ (2 * (H : ℝ) + 1) + (1 / (2 * t)) * (1 + Real.log (1 / t)) := by
          gcongr
          exact (harmonic_sum_le hMt_ge1).trans (by linarith only [hlog_Mt])

/-- 1D Weyl linear exponential sum estimate for `0 < |θ| ≤ 1 / 2` and `H ≥ 1`. -/
lemma sum_norm_sum_eChar_le {H : ℕ} (hH : 1 ≤ H) {θ : ℝ} (hθ0 : 0 < |θ|) (hθ1 : |θ| ≤ 1 / 2) :
    ∑ u ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
        ‖∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), eChar (θ * (u : ℝ) * (h : ℝ))‖ ≤
      30 * (1 + Real.log (1 / |θ|)) * (|θ| * (H : ℝ) ^ 2 + (H : ℝ) + 1 / |θ|) := by
  -- First show the sum depends only on |θ| (via h ↦ -h if θ < 0)
  have hsym_θ :
      (∑ u ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
          ‖∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), eChar (θ * (u : ℝ) * (h : ℝ))‖) =
        ∑ u ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
          ‖∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), eChar (|θ| * (u : ℝ) * (h : ℝ))‖ := by
    rcases le_or_gt 0 θ with hpos | hneg
    · rw [abs_of_nonneg hpos]
    · rw [abs_of_neg hneg]
      refine Finset.sum_congr rfl fun u _ => ?_
      congr 1
      refine Finset.sum_bij (fun h _ => -h) ?_ ?_ ?_ ?_
      · intro h hh; rcases Finset.mem_Icc.mp hh with ⟨h1, h2⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro h₁ _ h₂ _ heq; omega
      · intro h hh; rcases Finset.mem_Icc.mp hh with ⟨h1, h2⟩
        exact ⟨-h, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
      · intro h _; congr 1; push_cast; ring
  rw [hsym_θ]
  set t : ℝ := |θ|
  have ht_pos : 0 < t := hθ0
  have ht_half : t ≤ 1 / 2 := hθ1
  set S : ℤ → ℝ := fun u =>
    ‖∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), eChar (t * (u : ℝ) * (h : ℝ))‖
  -- Split Icc (-H) H into {0}, Icc 1 H, and Icc (-H) (-1)
  have hsplit_u :
      ∑ u ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), S u =
        S 0 + 2 * ∑ u ∈ Finset.Icc 1 H, S (u : ℤ) := by
    have hU : Finset.Icc (-(H : ℤ)) (H : ℤ) =
        insert 0 ((Finset.Icc (1 : ℤ) (H : ℤ)) ∪ (Finset.Icc (-(H : ℤ)) (-1 : ℤ))) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc (1 : ℤ) (H : ℤ)) (Finset.Icc (-(H : ℤ)) (-1 : ℤ)) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      rcases Finset.mem_Icc.mp h1 with ⟨_, _⟩
      rcases Finset.mem_Icc.mp h2 with ⟨_, _⟩; omega
    have h0_not : (0 : ℤ) ∉ (Finset.Icc (1 : ℤ) (H : ℤ)) ∪ (Finset.Icc (-(H : ℤ)) (-1 : ℤ)) := by
      simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [hU, Finset.sum_insert h0_not, Finset.sum_union hdisj]
    have hneg_eq : ∑ u ∈ Finset.Icc (-(H : ℤ)) (-1 : ℤ), S u =
        ∑ u ∈ Finset.Icc (1 : ℤ) (H : ℤ), S u := by
      refine Finset.sum_bij (fun u _ => -u) ?_ ?_ ?_ ?_
      · intro u hu; rcases Finset.mem_Icc.mp hu with ⟨_, _⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro u₁ _ u₂ _ heq; omega
      · intro u hu; rcases Finset.mem_Icc.mp hu with ⟨_, _⟩
        exact ⟨-u, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
      · intro u _
        dsimp only [S]
        congr 1
        refine Finset.sum_bij (fun h _ => -h) ?_ ?_ ?_ ?_
        · intro h hh; rcases Finset.mem_Icc.mp hh with ⟨_, _⟩
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro h₁ _ h₂ _ heq; omega
        · intro h hh; rcases Finset.mem_Icc.mp hh with ⟨_, _⟩
          exact ⟨-h, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
        · intro h _; congr 1; push_cast; ring
    have hnat_eq : ∑ u ∈ Finset.Icc (1 : ℤ) (H : ℤ), S u = ∑ u ∈ Finset.Icc 1 H, S (u : ℤ) := by
      refine Finset.sum_bij (fun u _ => u.toNat) ?_ ?_ ?_ ?_
      · intro u hu; rcases Finset.mem_Icc.mp hu with ⟨_, _⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro u₁ hu₁ u₂ hu₂ heq
        rcases Finset.mem_Icc.mp hu₁ with ⟨_, _⟩
        rcases Finset.mem_Icc.mp hu₂ with ⟨_, _⟩; omega
      · intro u hu; rcases Finset.mem_Icc.mp hu with ⟨_, _⟩
        exact ⟨(u : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro u hu; rcases Finset.mem_Icc.mp hu with ⟨_, _⟩
        congr 1; omega
    rw [hneg_eq, hnat_eq]; ring
  -- Bound ∑ u ∈ Icc 1 H, S u by grouping by m = (round (t * u)).toNat ∈ Icc 0 ⌈t * H⌉₊
  set K : ℕ := ⌈t * (H : ℝ)⌉₊
  set M_t : ℕ := ⌊1 / (2 * t)⌋₊
  have hMt_ge1 : 1 ≤ M_t := by
    have h1 : ((1 : ℕ) : ℝ) ≤ 1 / (2 * t) := by
      push_cast; rw [le_div_iff₀ (by positivity)]; linarith
    exact Nat.le_floor h1
  have hlog_Mt : Real.log (M_t : ℝ) ≤ Real.log (1 / t) := by
    refine Real.log_le_log (by exact_mod_cast hMt_ge1) ?_
    calc
      (M_t : ℝ) ≤ 1 / (2 * t) := Nat.floor_le (by positivity)
      _ ≤ 1 / t := by
            rw [div_le_div_iff₀ (by positivity) ht_pos]; linarith
  have hround_range : ∀ u ∈ Finset.Icc 1 H,
      0 ≤ round (t * (u : ℝ)) ∧ round (t * (u : ℝ)) ≤ (K : ℤ) := by
    intro u hu
    rcases Finset.mem_Icc.mp hu with ⟨hu1, huH⟩
    have htu_pos : 0 < t * (u : ℝ) := mul_pos ht_pos (by exact_mod_cast hu1)
    have htu_le : t * (u : ℝ) ≤ (K : ℝ) := by
      calc
        t * (u : ℝ) ≤ t * (H : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast huH) ht_pos.le
        _ ≤ (K : ℝ) := Nat.le_ceil _
    have habs := abs_sub_round (t * (u : ℝ))
    rw [abs_le] at habs
    constructor
    · by_contra hlt; push Not at hlt
      have hle : (round (t * (u : ℝ)) : ℝ) ≤ -1 := by
        exact_mod_cast (by omega : round (t * (u : ℝ)) ≤ -1)
      linarith
    · by_contra hgt; push Not at hgt
      have hge : ((K : ℤ) + 1 : ℝ) ≤ (round (t * (u : ℝ)) : ℝ) := by
        exact_mod_cast (by omega : (K : ℤ) + 1 ≤ round (t * (u : ℝ)))
      push_cast at hge
      linarith
  have hblock : ∀ m ∈ Finset.Icc 0 K,
      ∑ u ∈ (Finset.Icc 1 H).filter (fun u : ℕ => round (t * (u : ℝ)) = (m : ℤ)), S (u : ℤ) ≤
        2 * (2 * (H : ℝ) + 1) + (1 / t) * (1 + Real.log (1 / t)) := by
    intro m _
    set U := (Finset.Icc 1 H).filter (fun u : ℕ => round (t * (u : ℝ)) = (m : ℤ))
    set Upos := U.filter (fun u : ℕ => (m : ℝ) ≤ t * (u : ℝ))
    set Uneg := U.filter (fun u : ℕ => ¬((m : ℝ) ≤ t * (u : ℝ)))
    have hU_split : ∑ u ∈ U, S (u : ℤ) = ∑ u ∈ Upos, S (u : ℤ) + ∑ u ∈ Uneg, S (u : ℤ) :=
      (Finset.sum_filter_add_sum_filter_not U (fun u : ℕ => (m : ℝ) ≤ t * (u : ℝ))
        (fun u : ℕ => S (u : ℤ))).symm
    have hpos_le : ∑ u ∈ Upos, S (u : ℤ) ≤
        (2 * (H : ℝ) + 1) + (1 / (2 * t)) * (1 + Real.log (1 / t)) := by
      by_cases hne : Upos.Nonempty
      · set u₀ := Upos.min' hne
        have hu₀_mem : u₀ ∈ Upos := Finset.min'_mem Upos hne
        have hu₀_ge : (m : ℝ) ≤ t * (u₀ : ℝ) := (Finset.mem_filter.mp hu₀_mem).2
        have hstep : ∀ u ∈ Upos,
            u - u₀ ∈ Finset.Icc 0 M_t ∧
              S (u : ℤ) ≤ if u - u₀ = 0 then 2 * (H : ℝ) + 1
                else 1 / (2 * t * ((u - u₀ : ℕ) : ℝ)) := by
          intro u hu
          have hu_ge_u₀ : u₀ ≤ u := Finset.min'_le Upos u hu
          have hu_round : round (t * (u : ℝ)) = (m : ℤ) :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
          have hu_ge_m : (m : ℝ) ≤ t * (u : ℝ) := (Finset.mem_filter.mp hu).2
          have hdist_ge : t * ((u - u₀ : ℕ) : ℝ) ≤ distToInt (t * (u : ℝ)) := by
            unfold distToInt
            rw [hu_round, Int.cast_natCast, abs_of_nonneg (by linarith), Nat.cast_sub hu_ge_u₀]
            linarith
          have hj_le : u - u₀ ≤ M_t := by
            have h1 : t * ((u - u₀ : ℕ) : ℝ) ≤ 1 / 2 := hdist_ge.trans (distToInt_le_half _)
            have h2 : ((u - u₀ : ℕ) : ℝ) ≤ 1 / (2 * t) := by
              rw [le_div_iff₀ (by positivity)]; linarith
            exact Nat.le_floor h2
          refine ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hj_le⟩, ?_⟩
          split_ifs with hj0
          · exact norm_sum_eChar_Icc_le_card H (t * (u : ℝ))
          · have hj_pos : (0 : ℝ) < ((u - u₀ : ℕ) : ℝ) := by
              exact_mod_cast Nat.pos_of_ne_zero hj0
            have hd_pos : 0 < distToInt (t * (u : ℝ)) :=
              lt_of_lt_of_le (mul_pos ht_pos hj_pos) hdist_ge
            calc
              S (u : ℤ) ≤ 1 / (2 * distToInt (t * (u : ℝ))) := norm_sum_eChar_Icc_le_inv H hd_pos
              _ ≤ 1 / (2 * t * ((u - u₀ : ℕ) : ℝ)) := by
                    rw [one_div_le_one_div (by positivity) (by positivity)]; linarith
        have hinj : Set.InjOn (fun u => u - u₀) (Upos : Set ℕ) := by
          intro u₁ h₁ u₂ h₂ heq
          dsimp only at heq
          have g₁ : u₀ ≤ u₁ := Finset.min'_le Upos u₁ h₁
          have g₂ : u₀ ≤ u₂ := Finset.min'_le Upos u₂ h₂
          omega
        exact sum_harmonic_step_le ht_pos hMt_ge1 hlog_Mt Upos (fun u => S (u : ℤ))
          (fun u => u - u₀) (fun u hu => (hstep u hu).1) hinj (fun u hu => (hstep u hu).2)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        have h1_lt : 1 < 1 / t := by rw [lt_div_iff₀ ht_pos]; linarith
        have hlog_nn : 0 ≤ Real.log (1 / t) := Real.log_nonneg h1_lt.le
        positivity
    have hneg_le : ∑ u ∈ Uneg, S (u : ℤ) ≤
        (2 * (H : ℝ) + 1) + (1 / (2 * t)) * (1 + Real.log (1 / t)) := by
      by_cases hne : Uneg.Nonempty
      · set u₁ := Uneg.max' hne
        have hu₁_mem : u₁ ∈ Uneg := Finset.max'_mem Uneg hne
        have hu₁_lt : t * (u₁ : ℝ) < (m : ℝ) := not_le.mp (Finset.mem_filter.mp hu₁_mem).2
        have hstep : ∀ u ∈ Uneg,
            u₁ - u ∈ Finset.Icc 0 M_t ∧
              S (u : ℤ) ≤ if u₁ - u = 0 then 2 * (H : ℝ) + 1
                else 1 / (2 * t * ((u₁ - u : ℕ) : ℝ)) := by
          intro u hu
          have hu_le_u₁ : u ≤ u₁ := Finset.le_max' Uneg u hu
          have hu_round : round (t * (u : ℝ)) = (m : ℤ) :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
          have hu_lt_m : t * (u : ℝ) < (m : ℝ) := not_le.mp (Finset.mem_filter.mp hu).2
          have hdist_ge : t * ((u₁ - u : ℕ) : ℝ) ≤ distToInt (t * (u : ℝ)) := by
            unfold distToInt
            rw [hu_round, Int.cast_natCast, abs_of_neg (by linarith), Nat.cast_sub hu_le_u₁]
            linarith
          have hj_le : u₁ - u ≤ M_t := by
            have h1 : t * ((u₁ - u : ℕ) : ℝ) ≤ 1 / 2 := hdist_ge.trans (distToInt_le_half _)
            have h2 : ((u₁ - u : ℕ) : ℝ) ≤ 1 / (2 * t) := by
              rw [le_div_iff₀ (by positivity)]; linarith
            exact Nat.le_floor h2
          refine ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hj_le⟩, ?_⟩
          split_ifs with hj0
          · exact norm_sum_eChar_Icc_le_card H (t * (u : ℝ))
          · have hj_pos : (0 : ℝ) < ((u₁ - u : ℕ) : ℝ) := by
              exact_mod_cast Nat.pos_of_ne_zero hj0
            have hd_pos : 0 < distToInt (t * (u : ℝ)) :=
              lt_of_lt_of_le (mul_pos ht_pos hj_pos) hdist_ge
            calc
              S (u : ℤ) ≤ 1 / (2 * distToInt (t * (u : ℝ))) := norm_sum_eChar_Icc_le_inv H hd_pos
              _ ≤ 1 / (2 * t * ((u₁ - u : ℕ) : ℝ)) := by
                    rw [one_div_le_one_div (by positivity) (by positivity)]; linarith
        have hinj : Set.InjOn (fun u => u₁ - u) (Uneg : Set ℕ) := by
          intro u₁' h₁ u₂' h₂ heq
          dsimp only at heq
          have l₁ : u₁' ≤ u₁ := Finset.le_max' Uneg u₁' h₁
          have l₂ : u₂' ≤ u₁ := Finset.le_max' Uneg u₂' h₂
          omega
        exact sum_harmonic_step_le ht_pos hMt_ge1 hlog_Mt Uneg (fun u => S (u : ℤ))
          (fun u => u₁ - u) (fun u hu => (hstep u hu).1) hinj (fun u hu => (hstep u hu).2)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        have h1_lt : 1 < 1 / t := by rw [lt_div_iff₀ ht_pos]; linarith
        have hlog_nn : 0 ≤ Real.log (1 / t) := Real.log_nonneg h1_lt.le
        positivity
    rw [hU_split]
    have hhalf : (1 / (2 * t)) * (1 + Real.log (1 / t)) + (1 / (2 * t)) * (1 + Real.log (1 / t)) =
        (1 / t) * (1 + Real.log (1 / t)) := by ring
    linarith
  have hpart :
      ∑ u ∈ Finset.Icc 1 H, S (u : ℤ) =
        ∑ m ∈ Finset.Icc 0 K,
          ∑ u ∈ (Finset.Icc 1 H).filter (fun u : ℕ => round (t * (u : ℝ)) = (m : ℤ)),
            S (u : ℤ) := by
    have heq : Finset.Icc 1 H =
        (Finset.Icc 0 K).biUnion fun m =>
          (Finset.Icc 1 H).filter (fun u : ℕ => round (t * (u : ℝ)) = (m : ℤ)) := by
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro hu
        have hr := hround_range u (Finset.mem_Icc.mpr hu)
        refine ⟨(round (t * (u : ℝ))).toNat, ⟨Nat.zero_le _, by omega⟩, hu, by omega⟩
      · rintro ⟨_, _, hu, _⟩; exact hu
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 0 K : Set ℕ)
        (fun m => (Finset.Icc 1 H).filter (fun u : ℕ => round (t * (u : ℝ)) = (m : ℤ))) := by
      intro m₁ _ m₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro u h₁ h₂
      have e1 := (Finset.mem_filter.mp h₁).2
      have e2 := (Finset.mem_filter.mp h₂).2
      have : (m₁ : ℤ) = (m₂ : ℤ) := e1.symm.trans e2
      exact hne (Int.ofNat.inj this)
    conv_lhs => rw [heq]
    rw [Finset.sum_biUnion hdisj]
  have hpos_sum :
      ∑ u ∈ Finset.Icc 1 H, S (u : ℤ) ≤
        (t * (H : ℝ) + 2) * (2 * (2 * (H : ℝ) + 1) + (1 / t) * (1 + Real.log (1 / t))) := by
    rw [hpart]
    calc
      ∑ m ∈ Finset.Icc 0 K,
          ∑ u ∈ (Finset.Icc 1 H).filter (fun u : ℕ => round (t * (u : ℝ)) = (m : ℤ)), S (u : ℤ)
          ≤ ∑ _m ∈ Finset.Icc 0 K, (2 * (2 * (H : ℝ) + 1) + (1 / t) * (1 + Real.log (1 / t))) :=
            Finset.sum_le_sum hblock
      _ = ((K + 1 : ℕ) : ℝ) * (2 * (2 * (H : ℝ) + 1) + (1 / t) * (1 + Real.log (1 / t))) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul]
      _ ≤ (t * (H : ℝ) + 2) * (2 * (2 * (H : ℝ) + 1) + (1 / t) * (1 + Real.log (1 / t))) := by
            have hK_lt : (K : ℝ) < t * (H : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
            have h1_lt : 1 < 1 / t := by rw [lt_div_iff₀ ht_pos]; linarith
            have hlog_nn : 0 ≤ Real.log (1 / t) := Real.log_nonneg h1_lt.le
            have hfac_nn : 0 ≤ 2 * (2 * (H : ℝ) + 1) + (1 / t) * (1 + Real.log (1 / t)) := by
              positivity
            push_cast
            nlinarith
  have hS0 : S 0 ≤ 2 * (H : ℝ) + 1 := norm_sum_eChar_Icc_le_card H (t * (0 : ℤ))
  have hH_ge1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have h1_lt : 1 < 1 / t := by rw [lt_div_iff₀ ht_pos]; linarith
  have hL_ge1 : 1 ≤ 1 + Real.log (1 / t) := by linarith [Real.log_nonneg h1_lt.le]
  have hmul_cancel : t * (H : ℝ) * (1 / t) = (H : ℝ) := by field_simp [ht_pos.ne']
  rw [hsplit_u]
  set L := 1 + Real.log (1 / t)
  have hexpand :
      (2 * (H : ℝ) + 1) + 2 * ((t * (H : ℝ) + 2) * (2 * (2 * (H : ℝ) + 1) + (1 / t) * L)) =
        (8 * (H : ℝ) ^ 2 + 4 * (H : ℝ)) * t + (18 * (H : ℝ) + 9 + 2 * (H : ℝ) * L) +
          4 * (1 / t) * L := by
    have h1 : t * (H : ℝ) * ((1 / t) * L) = (H : ℝ) * L := by
      rw [← mul_assoc, hmul_cancel]
    calc
      (2 * (H : ℝ) + 1) + 2 * ((t * (H : ℝ) + 2) * (2 * (2 * (H : ℝ) + 1) + (1 / t) * L))
          = (2 * (H : ℝ) + 1) + 4 * (t * (H : ℝ) + 2) * (2 * (H : ℝ) + 1) +
              2 * (t * (H : ℝ) * ((1 / t) * L)) + 4 * ((1 / t) * L) := by ring
      _ = (2 * (H : ℝ) + 1) + 4 * (t * (H : ℝ) + 2) * (2 * (H : ℝ) + 1) +
              2 * ((H : ℝ) * L) + 4 * ((1 / t) * L) := by rw [h1]
      _ = (8 * (H : ℝ) ^ 2 + 4 * (H : ℝ)) * t + (18 * (H : ℝ) + 9 + 2 * (H : ℝ) * L) +
              4 * (1 / t) * L := by ring
  have hbound :
      (8 * (H : ℝ) ^ 2 + 4 * (H : ℝ)) * t + (18 * (H : ℝ) + 9 + 2 * (H : ℝ) * L) +
        4 * (1 / t) * L ≤ 30 * L * (t * (H : ℝ) ^ 2 + (H : ℝ) + 1 / t) := by
    have h1 : (8 * (H : ℝ) ^ 2 + 4 * (H : ℝ)) * t ≤ 30 * L * (t * (H : ℝ) ^ 2) := by
      have : 8 * (H : ℝ) ^ 2 + 4 * (H : ℝ) ≤ 12 * (H : ℝ) ^ 2 := by nlinarith
      nlinarith
    have h2 : 18 * (H : ℝ) + 9 + 2 * (H : ℝ) * L ≤ 30 * L * (H : ℝ) := by nlinarith
    have h3 : 4 * (1 / t) * L ≤ 30 * L * (1 / t) := by
      have : 0 < 1 / t := by positivity
      nlinarith
    linarith
  linarith

/-! ## Section 2: Double-Hölder Reduction for Bilinear Weyl Sums -/

/-- The bilinear Weyl exponential sum `∑_{x=1}^V ∑_{y=1}^V e(∑_{r=1}^k β_r (xy)^r)`. -/
def bilinearWeylSum (V k : ℕ) (β : Fin k → ℝ) : ℂ :=
  ∑ x ∈ Finset.Icc 1 V, ∑ y ∈ Finset.Icc 1 V,
    eChar (∑ r : Fin k, β r * ((x : ℝ) * (y : ℝ)) ^ (r.val + 1))

/-- The shifted box `{1, ..., V}^s ⊆ (Fin s → ℤ)`. -/
def box1 (s V : ℕ) : Finset (Fin s → ℤ) :=
  Fintype.piFinset (fun _ : Fin s => Finset.Icc (1 : ℤ) (V : ℤ))

/-- The difference box `∏_{r=1}^k [-s V^r, s V^r]`. -/
def diffBox (s k V : ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset fun r : Fin k =>
    Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ)

/-- Number of pairs `(x, y) ∈ box1 s V × box1 s V` with `powTuple k x - powTuple k y = d`. -/
def diffCount1 (s k V : ℕ) (d : Fin k → ℤ) : ℕ :=
  ((box1 s V ×ˢ box1 s V).filter fun p => powTuple k p.1 - powTuple k p.2 = d).card

lemma box1_eq_image_boxSet (s V : ℕ) :
    box1 s V = (boxSet s V).image (fun x i => x i + 1) := by
  ext y
  simp only [box1, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_image, mem_boxSet]
  constructor
  · intro hy
    refine ⟨fun i => y i - 1, fun i => ?_, by ext i; ring⟩
    dsimp only; have := hy i; omega
  · rintro ⟨x, hx, rfl⟩ i
    dsimp only; have := hx i; omega

lemma diffCount1_le_J (s k V : ℕ) (d : Fin k → ℤ) : diffCount1 s k V d ≤ J s k V := by
  calc
    diffCount1 s k V d ≤ JSet (box1 s V) k := diffCount_le_JSet (box1 s V) d
    _ = JSet ((boxSet s V).image fun x i => x i + 1) k := by rw [box1_eq_image_boxSet]
    _ = J s k V := JSet_image_shift (boxSet s V) 1

lemma powTuple_sub_mem_diffBox {s k V : ℕ} {x y : Fin s → ℤ}
    (hx : x ∈ box1 s V) (hy : y ∈ box1 s V) :
    powTuple k x - powTuple k y ∈ diffBox s k V := by
  have hpos : ∀ z ∈ box1 s V, ∀ r : Fin k,
      0 ≤ powTuple k z r ∧ powTuple k z r ≤ (s * V ^ (r.val + 1) : ℤ) := by
    intro z hz r
    have hz' : ∀ i : Fin s, 1 ≤ z i ∧ z i ≤ (V : ℤ) := fun i =>
      Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hz i)
    constructor
    · exact Finset.sum_nonneg fun i _ => pow_nonneg (by linarith [(hz' i).1]) _
    · calc
        ∑ i : Fin s, (z i) ^ (r.val + 1)
            ≤ ∑ _i : Fin s, (V : ℤ) ^ (r.val + 1) :=
              Finset.sum_le_sum fun i _ =>
                pow_le_pow_left₀ (by linarith [(hz' i).1]) (hz' i).2 _
        _ = (s : ℤ) * (V : ℤ) ^ (r.val + 1) := by simp
  refine Fintype.mem_piFinset.mpr fun r => Finset.mem_Icc.mpr ?_
  have h1 := hpos x hx r
  have h2 := hpos y hy r
  simp only [Pi.sub_apply]
  constructor <;> linarith

lemma sum_diffCount1 (s k V : ℕ) : ∑ d ∈ diffBox s k V, diffCount1 s k V d = V ^ (2 * s) := by
  have heq : box1 s V ×ˢ box1 s V =
      (diffBox s k V).biUnion fun d =>
        (box1 s V ×ˢ box1 s V).filter fun p => powTuple k p.1 - powTuple k p.2 = d := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨hp1, hp2⟩
      exact ⟨powTuple k p.1 - powTuple k p.2, powTuple_sub_mem_diffBox hp1 hp2, ⟨hp1, hp2⟩, rfl⟩
    · rintro ⟨_, _, hp, _⟩; exact hp
  have hdisj : Set.PairwiseDisjoint (diffBox s k V : Set (Fin k → ℤ))
      (fun d => (box1 s V ×ˢ box1 s V).filter fun p => powTuple k p.1 - powTuple k p.2 = d) := by
    intro d₁ _ d₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro p h₁ h₂
    exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have hcard : (box1 s V ×ˢ box1 s V).card = ∑ d ∈ diffBox s k V, diffCount1 s k V d := by
    conv_lhs => rw [heq]
    rw [Finset.card_biUnion hdisj]
    rfl
  rw [← hcard, Finset.card_product, box1, Fintype.card_piFinset]
  have hIcc : (Finset.Icc (1 : ℤ) (V : ℤ)).card = V := by rw [Int.card_Icc]; omega
  simp [hIcc, ← pow_add, two_mul]

/-- Exact expansion of `‖∑_{y=1}^V e(∑_r γ_r y^r)‖^(2s)` as a weighted sum over `diffBox s k V`. -/
lemma norm_weyl_pow_two_mul (s k V : ℕ) (γ : Fin k → ℝ) :
    ((‖∑ y ∈ Finset.Icc 1 V, eChar (∑ r : Fin k, γ r * (y : ℝ) ^ (r.val + 1))‖ ^ (2 * s) : ℝ) : ℂ) =
      ∑ d ∈ diffBox s k V, (diffCount1 s k V d : ℂ) *
        eChar (∑ r : Fin k, γ r * (d r : ℝ)) := by
  set Z : ℂ := ∑ y ∈ Finset.Icc 1 V, eChar (∑ r : Fin k, γ r * (y : ℝ) ^ (r.val + 1))
  have hpow :
      ((‖Z‖ ^ (2 * s) : ℝ) : ℂ) = Z ^ s * starRingEnd ℂ (Z ^ s) := by
    rw [Complex.mul_conj', norm_pow, ← Complex.ofReal_pow, ← pow_mul, mul_comm s 2]
  have hZs : Z ^ s = ∑ y ∈ box1 s V, eChar (∑ r : Fin k, γ r * (powTuple k y r : ℝ)) := by
    have hZ_int :
        Z = ∑ y ∈ Finset.Icc (1 : ℤ) (V : ℤ), eChar (∑ r : Fin k, γ r * (y : ℝ) ^ (r.val + 1)) := by
      dsimp only [Z]
      refine Finset.sum_bij (fun y _ => (y : ℤ)) ?_ ?_ ?_ ?_
      · intro y hy; rcases Finset.mem_Icc.mp hy with ⟨h1, h2⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro y₁ _ y₂ _ heq; exact Int.ofNat.inj heq
      · intro y hy; rcases Finset.mem_Icc.mp hy with ⟨h1, h2⟩
        exact ⟨y.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro y _; simp
    have hconst : Z ^ s = ∏ _i : Fin s, Z := by simp
    rw [hconst, hZ_int]
    have hprod :
        (∏ _i : Fin s, ∑ y ∈ Finset.Icc (1 : ℤ) (V : ℤ),
            eChar (∑ r : Fin k, γ r * (y : ℝ) ^ (r.val + 1))) =
          ∑ g : Fin s → Finset.Icc (1 : ℤ) (V : ℤ),
            ∏ i : Fin s, eChar (∑ r : Fin k, γ r * ((g i).1 : ℝ) ^ (r.val + 1)) := by
      have h1 :
          (∑ y ∈ Finset.Icc (1 : ℤ) (V : ℤ), eChar (∑ r : Fin k, γ r * (y : ℝ) ^ (r.val + 1))) =
            ∑ y : Finset.Icc (1 : ℤ) (V : ℤ), eChar (∑ r : Fin k, γ r * (y.1 : ℝ) ^ (r.val + 1)) :=
        (Finset.sum_coe_sort _ _).symm
      simp_rw [h1]
      exact Fintype.prod_sum _
    rw [hprod, ← Finset.sum_coe_sort (box1 s V)]
    symm
    refine Finset.sum_bij (fun y _ => fun i => ⟨y.1 i, Fintype.mem_piFinset.mp y.2 i⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro y₁ _ y₂ _ heq
      apply Subtype.ext; ext i; exact congr_arg Subtype.val (congr_fun heq i)
    · intro g _
      refine ⟨⟨fun i => (g i).1, Fintype.mem_piFinset.mpr fun i => (g i).2⟩, Finset.mem_univ _, ?_⟩
      ext i; rfl
    · intro y _
      have heq : ∀ T : Finset (Fin s),
          eChar (∑ r : Fin k, γ r * ((∑ i ∈ T, (y.1 i) ^ (r.val + 1) : ℤ) : ℝ)) =
            ∏ i ∈ T, eChar (∑ r : Fin k, γ r * ((y.1 i : ℝ) ^ (r.val + 1))) := by
        intro T
        induction T using Finset.cons_induction with
        | empty => simp
        | cons a T ha ih =>
          rw [Finset.prod_cons, ← ih, ← eChar_add]
          congr 1; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_cons]; push_cast; ring
      simpa [powTuple] using heq Finset.univ
  rw [hpow, hZs, map_sum, Finset.sum_mul]
  have hexp :
      (∑ x ∈ box1 s V, eChar (∑ r : Fin k, γ r * (powTuple k x r : ℝ)) *
          ∑ y ∈ box1 s V, (starRingEnd ℂ) (eChar (∑ r : Fin k, γ r * (powTuple k y r : ℝ)))) =
        ∑ p ∈ box1 s V ×ˢ box1 s V,
          eChar (∑ r : Fin k, γ r * ((powTuple k p.1 r - powTuple k p.2 r : ℤ) : ℝ)) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Complex.star_def, ← eChar_neg, ← eChar_add]
    congr 1; rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    push_cast; ring
  rw [hexp]
  have hpart : box1 s V ×ˢ box1 s V =
      (diffBox s k V).biUnion fun d =>
        (box1 s V ×ˢ box1 s V).filter fun p => powTuple k p.1 - powTuple k p.2 = d := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨hp1, hp2⟩
      exact ⟨powTuple k p.1 - powTuple k p.2, powTuple_sub_mem_diffBox hp1 hp2, ⟨hp1, hp2⟩, rfl⟩
    · rintro ⟨_, _, hp, _⟩; exact hp
  have hdisj : Set.PairwiseDisjoint (diffBox s k V : Set (Fin k → ℤ))
      (fun d => (box1 s V ×ˢ box1 s V).filter fun p => powTuple k p.1 - powTuple k p.2 = d) := by
    intro d₁ _ d₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro p h₁ h₂
    exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hconst :
      ∀ p ∈ (box1 s V ×ˢ box1 s V).filter (fun p => powTuple k p.1 - powTuple k p.2 = d),
        eChar (∑ r : Fin k, γ r * ((powTuple k p.1 r - powTuple k p.2 r : ℤ) : ℝ)) =
          eChar (∑ r : Fin k, γ r * (d r : ℝ)) := by
    intro p hp
    have hd := (Finset.mem_filter.mp hp).2
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    have hr := congr_fun hd r
    simp only [Pi.sub_apply] at hr
    rw [hr]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, diffCount1]

/-- **Double-Hölder Reduction** (Iwaniec–Kowalski, pp. 218–220): reduces the `(4 s^2)`-th power
of a bilinear Weyl sum to `J_{s, k}(V)^2` times the product of 1D linear exponential sums. -/
lemma bilinear_weyl_double_holder {V k s : ℕ} (hV : 1 ≤ V) (hs : 1 ≤ s) (β : Fin k → ℝ) :
    ‖bilinearWeylSum V k β‖ ^ (4 * s ^ 2) ≤
      (V : ℝ) ^ (8 * s ^ 2 - 4 * s) * (J s k V : ℝ) ^ 2 *
        ∏ r : Fin k,
          ∑ u ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
            ‖∑ h ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
              eChar (β r * (u : ℝ) * (h : ℝ))‖ := by
  -- Step 1: 2s-th power Hölder in x ∈ Icc 1 V
  have hstep1 :
      ‖bilinearWeylSum V k β‖ ^ (2 * s) ≤
        (V : ℝ) ^ (2 * s - 1) *
          ∑ h ∈ diffBox s k V, (diffCount1 s k V h : ℝ) *
            ‖∑ x ∈ Finset.Icc 1 V,
              eChar (∑ r : Fin k, β r * (h r : ℝ) * (x : ℝ) ^ (r.val + 1))‖ := by
    have hIcc_card : (Finset.Icc 1 V).card = V := by simp
    have h1 :
        ‖bilinearWeylSum V k β‖ ^ (2 * s) ≤
          (V : ℝ) ^ (2 * s - 1) *
            ∑ x ∈ Finset.Icc 1 V,
              ‖∑ y ∈ Finset.Icc 1 V,
                eChar (∑ r : Fin k, β r * ((x : ℝ) * (y : ℝ)) ^ (r.val + 1))‖ ^ (2 * s) := by
      calc
        ‖bilinearWeylSum V k β‖ ^ (2 * s)
            ≤ (∑ x ∈ Finset.Icc 1 V,
                ‖∑ y ∈ Finset.Icc 1 V,
                  eChar (∑ r : Fin k, β r * ((x : ℝ) * (y : ℝ)) ^ (r.val + 1))‖) ^ (2 * s) :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
        _ ≤ ((Finset.Icc 1 V).card : ℝ) ^ (2 * s - 1) *
              ∑ x ∈ Finset.Icc 1 V,
                ‖∑ y ∈ Finset.Icc 1 V,
                  eChar (∑ r : Fin k, β r * ((x : ℝ) * (y : ℝ)) ^ (r.val + 1))‖ ^ (2 * s) :=
              pow_sum_le_card_mul_sum_pow _ _ (fun _ _ => norm_nonneg _) (by omega)
        _ = (V : ℝ) ^ (2 * s - 1) *
              ∑ x ∈ Finset.Icc 1 V,
                ‖∑ y ∈ Finset.Icc 1 V,
                  eChar (∑ r : Fin k, β r * ((x : ℝ) * (y : ℝ)) ^ (r.val + 1))‖ ^ (2 * s) := by
              rw [hIcc_card]
    have hswap :
        ∑ x ∈ Finset.Icc 1 V,
            ‖∑ y ∈ Finset.Icc 1 V,
              eChar (∑ r : Fin k, β r * ((x : ℝ) * (y : ℝ)) ^ (r.val + 1))‖ ^ (2 * s) ≤
          ∑ h ∈ diffBox s k V, (diffCount1 s k V h : ℝ) *
            ‖∑ x ∈ Finset.Icc 1 V,
              eChar (∑ r : Fin k, β r * (h r : ℝ) * (x : ℝ) ^ (r.val + 1))‖ := by
      have hC :
          ((∑ x ∈ Finset.Icc 1 V,
              ‖∑ y ∈ Finset.Icc 1 V,
                eChar (∑ r : Fin k, β r * ((x : ℝ) * (y : ℝ)) ^ (r.val + 1))‖ ^ (2 * s) : ℝ) : ℂ) =
            ∑ h ∈ diffBox s k V, (diffCount1 s k V h : ℂ) *
              ∑ x ∈ Finset.Icc 1 V,
                eChar (∑ r : Fin k, β r * (h r : ℝ) * (x : ℝ) ^ (r.val + 1)) := by
        rw [Complex.ofReal_sum]
        have hterm : ∀ x ∈ Finset.Icc 1 V,
            ((‖∑ y ∈ Finset.Icc 1 V,
                eChar (∑ r : Fin k, β r * ((x : ℝ) * (y : ℝ)) ^ (r.val + 1))‖ ^ (2 * s) : ℝ) : ℂ) =
              ∑ h ∈ diffBox s k V, (diffCount1 s k V h : ℂ) *
                eChar (∑ r : Fin k, β r * (h r : ℝ) * (x : ℝ) ^ (r.val + 1)) := by
          intro x _
          have hmul_pow :
              (∑ y ∈ Finset.Icc 1 V,
                  eChar (∑ r : Fin k, β r * ((x : ℝ) * (y : ℝ)) ^ (r.val + 1))) =
                ∑ y ∈ Finset.Icc 1 V,
                  eChar (∑ r : Fin k, (β r * (x : ℝ) ^ (r.val + 1)) * (y : ℝ) ^ (r.val + 1)) := by
            refine Finset.sum_congr rfl fun y _ => by
              congr 1; refine Finset.sum_congr rfl fun r _ => by rw [mul_pow]; ring
          rw [hmul_pow, norm_weyl_pow_two_mul s k V (fun r => β r * (x : ℝ) ^ (r.val + 1))]
          refine Finset.sum_congr rfl fun h _ => by
            congr 2; refine Finset.sum_congr rfl fun r _ => by ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => (Finset.mul_sum _ _ _).symm
      have hnn : 0 ≤ ∑ x ∈ Finset.Icc 1 V,
          ‖∑ y ∈ Finset.Icc 1 V,
            eChar (∑ r : Fin k, β r * ((x : ℝ) * (y : ℝ)) ^ (r.val + 1))‖ ^ (2 * s) :=
        Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _
      calc
        ∑ x ∈ Finset.Icc 1 V,
            ‖∑ y ∈ Finset.Icc 1 V,
              eChar (∑ r : Fin k, β r * ((x : ℝ) * (y : ℝ)) ^ (r.val + 1))‖ ^ (2 * s)
            = ‖((∑ x ∈ Finset.Icc 1 V,
                ‖∑ y ∈ Finset.Icc 1 V,
                  eChar (∑ r : Fin k, β r * ((x : ℝ) * (y : ℝ)) ^ (r.val + 1))‖
                    ^ (2 * s) : ℝ) : ℂ)‖ := by
              rw [Complex.norm_real, Real.norm_of_nonneg hnn]
        _ = ‖∑ h ∈ diffBox s k V, (diffCount1 s k V h : ℂ) *
              ∑ x ∈ Finset.Icc 1 V,
                eChar (∑ r : Fin k, β r * (h r : ℝ) * (x : ℝ) ^ (r.val + 1))‖ := by rw [hC]
        _ ≤ ∑ h ∈ diffBox s k V,
              ‖(diffCount1 s k V h : ℂ) *
                ∑ x ∈ Finset.Icc 1 V,
                  eChar (∑ r : Fin k, β r * (h r : ℝ) * (x : ℝ) ^ (r.val + 1))‖ := norm_sum_le _ _
        _ = ∑ h ∈ diffBox s k V, (diffCount1 s k V h : ℝ) *
              ‖∑ x ∈ Finset.Icc 1 V,
                eChar (∑ r : Fin k, β r * (h r : ℝ) * (x : ℝ) ^ (r.val + 1))‖ := by
              refine Finset.sum_congr rfl fun h _ => by rw [norm_mul, Complex.norm_natCast]
    exact h1.trans (mul_le_mul_of_nonneg_left hswap (by positivity))
  -- Step 2: Weighted 2s-th power Hölder in h ∈ diffBox s k V
  set A : (Fin k → ℤ) → ℝ := fun h =>
    ‖∑ x ∈ Finset.Icc 1 V, eChar (∑ r : Fin k, β r * (h r : ℝ) * (x : ℝ) ^ (r.val + 1))‖
  have hstep2 :
      (∑ h ∈ diffBox s k V, (diffCount1 s k V h : ℝ) * A h) ^ (2 * s) ≤
        ((V : ℝ) ^ (2 * s)) ^ (2 * s - 1) * (J s k V : ℝ) *
          ∑ h ∈ diffBox s k V, (A h) ^ (2 * s) := by
    have hsum_w : ∑ h ∈ diffBox s k V, (diffCount1 s k V h : ℝ) = (V : ℝ) ^ (2 * s) := by
      exact_mod_cast sum_diffCount1 s k V
    calc
      (∑ h ∈ diffBox s k V, (diffCount1 s k V h : ℝ) * A h) ^ (2 * s)
          ≤ (∑ h ∈ diffBox s k V, (diffCount1 s k V h : ℝ)) ^ (2 * s - 1) *
              ∑ h ∈ diffBox s k V, (diffCount1 s k V h : ℝ) * (A h) ^ (2 * s) :=
            pow_sum_mul_le_sum_pow_mul_sum_pow (diffBox s k V)
              (fun h => (diffCount1 s k V h : ℝ)) A
              (fun _ _ => Nat.cast_nonneg _) (fun _ _ => norm_nonneg _) (by omega)
      _ = ((V : ℝ) ^ (2 * s)) ^ (2 * s - 1) *
            ∑ h ∈ diffBox s k V, (diffCount1 s k V h : ℝ) * (A h) ^ (2 * s) := by rw [hsum_w]
      _ ≤ ((V : ℝ) ^ (2 * s)) ^ (2 * s - 1) *
            ∑ h ∈ diffBox s k V, (J s k V : ℝ) * (A h) ^ (2 * s) := by
            gcongr with h
            exact_mod_cast diffCount1_le_J s k V h
      _ = ((V : ℝ) ^ (2 * s)) ^ (2 * s - 1) * (J s k V : ℝ) *
            ∑ h ∈ diffBox s k V, (A h) ^ (2 * s) := by rw [← Finset.mul_sum, mul_assoc]
  -- Step 3: Expand ∑ h ∈ diffBox s k V, (A h)^(2 * s) and factor the product over r : Fin k
  have hstep3 :
      ∑ h ∈ diffBox s k V, (A h) ^ (2 * s) ≤
        (J s k V : ℝ) *
          ∏ r : Fin k,
            ∑ u ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
              ‖∑ h ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
                eChar (β r * (u : ℝ) * (h : ℝ))‖ := by
    have hfactor_h : ∀ u : Fin k → ℤ,
        (∑ h ∈ diffBox s k V, eChar (∑ r : Fin k, β r * (h r : ℝ) * (u r : ℝ))) =
          ∏ r : Fin k,
            ∑ hr ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
              eChar (β r * (u r : ℝ) * (hr : ℝ)) := by
      intro u
      have hprod :
          (∏ r : Fin k,
              ∑ hr ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
                eChar (β r * (u r : ℝ) * (hr : ℝ))) =
            ∑ g : (r : Fin k) → Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
              ∏ r : Fin k, eChar (β r * (u r : ℝ) * ((g r).1 : ℝ)) := by
        have h1 : ∀ r : Fin k,
            (∑ hr ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
                eChar (β r * (u r : ℝ) * (hr : ℝ))) =
              ∑ hr : Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
                eChar (β r * (u r : ℝ) * (hr.1 : ℝ)) :=
          fun r => (Finset.sum_coe_sort _ _).symm
        simp_rw [h1]
        exact Fintype.prod_sum _
      rw [hprod, ← Finset.sum_coe_sort (diffBox s k V)]
      refine Finset.sum_bij (fun h _ => fun r => ⟨h.1 r, Fintype.mem_piFinset.mp h.2 r⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro h₁ _ h₂ _ heq
        apply Subtype.ext; ext r; exact congr_arg Subtype.val (congr_fun heq r)
      · intro g _
        refine ⟨⟨fun r => (g r).1, Fintype.mem_piFinset.mpr fun r => (g r).2⟩,
          Finset.mem_univ _, ?_⟩
        ext r; rfl
      · intro h _
        have hsum_prod : ∀ T : Finset (Fin k),
            eChar (∑ r ∈ T, β r * (h.1 r : ℝ) * (u r : ℝ)) =
              ∏ r ∈ T, eChar (β r * (u r : ℝ) * (h.1 r : ℝ)) := by
          intro T
          induction T using Finset.cons_induction with
          | empty => simp
          | cons a T ha ih =>
            rw [Finset.sum_cons, Finset.prod_cons, eChar_add, ih]
            congr 2; ring
        exact hsum_prod Finset.univ
    have hfactor_u :
        (∑ u ∈ diffBox s k V,
            ∏ r : Fin k,
              ‖∑ hr ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
                eChar (β r * (u r : ℝ) * (hr : ℝ))‖) =
          ∏ r : Fin k,
            ∑ ur ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
              ‖∑ hr ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
                eChar (β r * (ur : ℝ) * (hr : ℝ))‖ := by
      have hprod :
          (∏ r : Fin k,
              ∑ ur ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
                ‖∑ hr ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
                  eChar (β r * (ur : ℝ) * (hr : ℝ))‖) =
            ∑ g : (r : Fin k) → Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
              ∏ r : Fin k,
                ‖∑ hr ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
                  eChar (β r * ((g r).1 : ℝ) * (hr : ℝ))‖ := by
        have h1 : ∀ r : Fin k,
            (∑ ur ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
                ‖∑ hr ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
                  eChar (β r * (ur : ℝ) * (hr : ℝ))‖) =
              ∑ ur : Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
                ‖∑ hr ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
                  eChar (β r * (ur.1 : ℝ) * (hr : ℝ))‖ :=
          fun r => (Finset.sum_coe_sort _ _).symm
        simp_rw [h1]
        exact Fintype.prod_sum _
      rw [hprod, ← Finset.sum_coe_sort (diffBox s k V)]
      refine Finset.sum_bij (fun u _ => fun r => ⟨u.1 r, Fintype.mem_piFinset.mp u.2 r⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u₁ _ u₂ _ heq
        apply Subtype.ext; ext r; exact congr_arg Subtype.val (congr_fun heq r)
      · intro g _
        refine ⟨⟨fun r => (g r).1, Fintype.mem_piFinset.mpr fun r => (g r).2⟩,
          Finset.mem_univ _, ?_⟩
        ext r; rfl
      · intro _ _; rfl
    have hC :
        ((∑ h ∈ diffBox s k V, (A h) ^ (2 * s) : ℝ) : ℂ) =
          ∑ u ∈ diffBox s k V, (diffCount1 s k V u : ℂ) *
            ∏ r : Fin k,
              ∑ hr ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
                eChar (β r * (u r : ℝ) * (hr : ℝ)) := by
      rw [Complex.ofReal_sum]
      have hterm : ∀ h ∈ diffBox s k V,
          (((A h) ^ (2 * s) : ℝ) : ℂ) =
            ∑ u ∈ diffBox s k V, (diffCount1 s k V u : ℂ) *
              eChar (∑ r : Fin k, β r * (h r : ℝ) * (u r : ℝ)) := fun h _ =>
        norm_weyl_pow_two_mul s k V (fun r => β r * (h r : ℝ))
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.mul_sum, hfactor_h u]
    have hnn : 0 ≤ ∑ h ∈ diffBox s k V, (A h) ^ (2 * s) :=
      Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _
    calc
      ∑ h ∈ diffBox s k V, (A h) ^ (2 * s)
          = ‖((∑ h ∈ diffBox s k V, (A h) ^ (2 * s) : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      _ = ‖∑ u ∈ diffBox s k V, (diffCount1 s k V u : ℂ) *
            ∏ r : Fin k,
              ∑ hr ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
                eChar (β r * (u r : ℝ) * (hr : ℝ))‖ := by rw [hC]
      _ ≤ ∑ u ∈ diffBox s k V,
            ‖(diffCount1 s k V u : ℂ) *
              ∏ r : Fin k,
                ∑ hr ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
                  eChar (β r * (u r : ℝ) * (hr : ℝ))‖ := norm_sum_le _ _
      _ = ∑ u ∈ diffBox s k V, (diffCount1 s k V u : ℝ) *
            ∏ r : Fin k,
              ‖∑ hr ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
                eChar (β r * (u r : ℝ) * (hr : ℝ))‖ := by
            refine Finset.sum_congr rfl fun u _ => by rw [norm_mul, Complex.norm_natCast, norm_prod]
      _ ≤ ∑ u ∈ diffBox s k V, (J s k V : ℝ) *
            ∏ r : Fin k,
              ‖∑ hr ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
                eChar (β r * (u r : ℝ) * (hr : ℝ))‖ := by
            gcongr with u
            exact_mod_cast diffCount1_le_J s k V u
      _ = (J s k V : ℝ) *
            ∏ r : Fin k,
              ∑ ur ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
                ‖∑ hr ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
                  eChar (β r * (ur : ℝ) * (hr : ℝ))‖ := by
            rw [← Finset.mul_sum, hfactor_u]
  -- Combine Steps 1, 2, 3
  have hexp_V :
      ((V : ℝ) ^ (2 * s - 1)) ^ (2 * s) * ((V : ℝ) ^ (2 * s)) ^ (2 * s - 1) =
        (V : ℝ) ^ (8 * s ^ 2 - 4 * s) := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    have h1 : (2 * s - 1) * (2 * s) + 2 * s * (2 * s - 1) = 4 * s * (2 * s - 1) := by ring
    rw [h1, Nat.mul_sub_left_distrib]
    have h2 : 4 * s * (2 * s) = 8 * s ^ 2 := by ring
    rw [h2, mul_one]
  calc
    ‖bilinearWeylSum V k β‖ ^ (4 * s ^ 2)
        = (‖bilinearWeylSum V k β‖ ^ (2 * s)) ^ (2 * s) := by rw [← pow_mul]; ring_nf
    _ ≤ ((V : ℝ) ^ (2 * s - 1) * ∑ h ∈ diffBox s k V, (diffCount1 s k V h : ℝ) * A h) ^ (2 * s) :=
          pow_le_pow_left₀ (by positivity) hstep1 _
    _ = ((V : ℝ) ^ (2 * s - 1)) ^ (2 * s) *
          (∑ h ∈ diffBox s k V, (diffCount1 s k V h : ℝ) * A h) ^ (2 * s) := mul_pow _ _ _
    _ ≤ ((V : ℝ) ^ (2 * s - 1)) ^ (2 * s) *
          (((V : ℝ) ^ (2 * s)) ^ (2 * s - 1) * (J s k V : ℝ) *
            ∑ h ∈ diffBox s k V, (A h) ^ (2 * s)) := by gcongr
    _ ≤ ((V : ℝ) ^ (2 * s - 1)) ^ (2 * s) *
          (((V : ℝ) ^ (2 * s)) ^ (2 * s - 1) * (J s k V : ℝ) *
            ((J s k V : ℝ) *
              ∏ r : Fin k,
                ∑ ur ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
                  ‖∑ hr ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
                    eChar (β r * (ur : ℝ) * (hr : ℝ))‖)) := by gcongr
    _ = (((V : ℝ) ^ (2 * s - 1)) ^ (2 * s) * ((V : ℝ) ^ (2 * s)) ^ (2 * s - 1)) *
          (J s k V : ℝ) ^ 2 *
          ∏ r : Fin k,
            ∑ ur ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
              ‖∑ hr ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
                eChar (β r * (ur : ℝ) * (hr : ℝ))‖ := by ring
    _ = (V : ℝ) ^ (8 * s ^ 2 - 4 * s) * (J s k V : ℝ) ^ 2 *
          ∏ r : Fin k,
            ∑ ur ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
              ‖∑ hr ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
                eChar (β r * (ur : ℝ) * (hr : ℝ))‖ := by rw [hexp_V]

/-! ## Section 3: Exact Discrete Triangle Saving Lower Bound -/

/-- Exact arithmetic series identity:
`2 * ∑_{r=A}^B (r - c) = (B + 1/2 - c)^2 - (A - 1/2 - c)^2`. -/
lemma two_mul_sum_Icc_sub {A B : ℕ} (hAB : A ≤ B) (c : ℝ) :
    2 * ∑ r ∈ Finset.Icc A B, ((r : ℝ) - c) =
      ((B : ℝ) + 1 / 2 - c) ^ 2 - ((A : ℝ) - 1 / 2 - c) ^ 2 := by
  induction B with
  | zero =>
    have hA0 : A = 0 := by omega
    subst hA0; simp; ring
  | succ b ih =>
    rcases eq_or_lt_of_le hAB with rfl | hlt
    · simp; ring
    · have hle : A ≤ b := Nat.lt_succ_iff.mp hlt
      have hIcc : Finset.Icc A (b + 1) = insert (b + 1) (Finset.Icc A b) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), mul_add, ih hle]
      push_cast; ring

/-- The triangular saving exponent per coordinate `r` for ratio `L = log F / log X`. -/
def phiSaving (L : ℝ) (r : ℕ) : ℝ :=
  min ((r : ℝ) - (101 : ℝ) / 100 * L) ((99 : ℝ) / 100 * L - (r : ℝ) / 2)

lemma phiSaving_le_quarter (L : ℝ) (hL : 0 ≤ L) (r : ℕ) : phiSaving L r ≤ (r : ℝ) / 4 := by
  unfold phiSaving
  rw [min_le_iff]
  by_cases h : (3 : ℝ) / 4 * (r : ℝ) ≤ (101 : ℝ) / 100 * L
  · left; linarith
  · right; linarith

/-- Exact discrete lower bound on the aggregate triangle saving over `r ∈ [⌈1.02 L⌉, ⌊1.96 L⌋]`
for all `L ≥ 4`: `∑ r ∈ Icc ⌈1.02 L⌉₊ ⌊1.96 L⌋₊, phiSaving L r ≥ 0.14 * L^2`. -/
lemma sum_phiSaving_ge {L : ℝ} (hL : 4 ≤ L) :
    (14 : ℝ) / 100 * L ^ 2 ≤
      ∑ r ∈ Finset.Icc ⌈(102 : ℝ) / 100 * L⌉₊ ⌊(196 : ℝ) / 100 * L⌋₊, phiSaving L r := by
  set r₁ := ⌈(102 : ℝ) / 100 * L⌉₊
  set r_mid := ⌊(4 : ℝ) / 3 * L⌋₊
  set r₂ := ⌊(196 : ℝ) / 100 * L⌋₊
  have hr₁_ge : (102 : ℝ) / 100 * L ≤ (r₁ : ℝ) := Nat.le_ceil _
  have hr₁_lt : (r₁ : ℝ) < (102 : ℝ) / 100 * L + 1 := Nat.ceil_lt_add_one (by linarith)
  have hrm_le : (r_mid : ℝ) ≤ (4 : ℝ) / 3 * L := Nat.floor_le (by linarith)
  have hrm_gt : (4 : ℝ) / 3 * L - 1 < (r_mid : ℝ) := by
    have := Nat.lt_floor_add_one ((4 : ℝ) / 3 * L); linarith
  have hr₂_le : (r₂ : ℝ) ≤ (196 : ℝ) / 100 * L := Nat.floor_le (by linarith)
  have hr₂_gt : (196 : ℝ) / 100 * L - 1 < (r₂ : ℝ) := by
    have : (196 : ℝ) / 100 * L < (r₂ : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hr₁_le_rm : r₁ ≤ r_mid := by
    have : (r₁ : ℝ) ≤ (4 : ℝ) / 3 * L := by linarith
    exact Nat.le_floor this
  have hrm1_le_r₂ : r_mid + 1 ≤ r₂ := by
    have : ((r_mid + 1 : ℕ) : ℝ) ≤ (196 : ℝ) / 100 * L := by push_cast; linarith
    exact Nat.le_floor this
  -- Split Icc r₁ r₂ into Icc r₁ r_mid ∪ Icc (r_mid + 1) r₂
  have hsplit :
      Finset.Icc r₁ r₂ = Finset.Icc r₁ r_mid ∪ Finset.Icc (r_mid + 1) r₂ := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc r₁ r_mid) (Finset.Icc (r_mid + 1) r₂) := by
    rw [Finset.disjoint_left]; intro r h1 h2
    rcases Finset.mem_Icc.mp h1 with ⟨_, _⟩
    rcases Finset.mem_Icc.mp h2 with ⟨_, _⟩; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hleft_eq :
      ∑ r ∈ Finset.Icc r₁ r_mid, phiSaving L r =
        ∑ r ∈ Finset.Icc r₁ r_mid, ((r : ℝ) - (101 : ℝ) / 100 * L) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_le : (r : ℝ) ≤ (4 : ℝ) / 3 * L :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hr).2) hrm_le
    unfold phiSaving
    exact min_eq_left (by linarith)
  have hright_eq :
      ∑ r ∈ Finset.Icc (r_mid + 1) r₂, phiSaving L r =
        (1 / 2) * ∑ r ∈ Finset.Icc (r_mid + 1) r₂, ((198 : ℝ) / 100 * L - (r : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_ge : (4 : ℝ) / 3 * L < (r : ℝ) := by
      have : ((r_mid + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
      push_cast at this; linarith
    unfold phiSaving
    rw [min_eq_right (by linarith)]
    ring
  rw [hleft_eq, hright_eq]
  have hL_id := two_mul_sum_Icc_sub hr₁_le_rm ((101 : ℝ) / 100 * L)
  have hR_id :
      2 * ∑ r ∈ Finset.Icc (r_mid + 1) r₂, ((198 : ℝ) / 100 * L - (r : ℝ)) =
        ((198 : ℝ) / 100 * L - ((r_mid : ℝ) + 1 / 2)) ^ 2 -
          ((198 : ℝ) / 100 * L - (r₂ : ℝ) - 1 / 2) ^ 2 := by
    have h := two_mul_sum_Icc_sub hrm1_le_r₂ ((198 : ℝ) / 100 * L)
    have hneg :
        ∑ r ∈ Finset.Icc (r_mid + 1) r₂, ((198 : ℝ) / 100 * L - (r : ℝ)) =
          -∑ r ∈ Finset.Icc (r_mid + 1) r₂, ((r : ℝ) - (198 : ℝ) / 100 * L) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hneg]
    push_cast at h
    linarith
  set M : ℝ := (r_mid : ℝ) + 1 / 2
  have hquad :
      (1 / 2) * (M - (101 : ℝ) / 100 * L) ^ 2 + (1 / 4) * ((198 : ℝ) / 100 * L - M) ^ 2 =
        (3 / 4) * (M - (4 : ℝ) / 3 * L) ^ 2 + (1 / 6) * ((97 : ℝ) / 100 * L) ^ 2 := by ring
  have hsq1 : ((r₁ : ℝ) - 1 / 2 - (101 : ℝ) / 100 * L) ^ 2 ≤ ((135 : ℝ) / 1000 * L) ^ 2 := by
    have hlo : -((135 : ℝ) / 1000 * L) ≤ (r₁ : ℝ) - 1 / 2 - (101 : ℝ) / 100 * L := by linarith
    have hhi : (r₁ : ℝ) - 1 / 2 - (101 : ℝ) / 100 * L ≤ (135 : ℝ) / 1000 * L := by linarith
    nlinarith
  have hsq2 : ((198 : ℝ) / 100 * L - (r₂ : ℝ) - 1 / 2) ^ 2 ≤ ((145 : ℝ) / 1000 * L) ^ 2 := by
    have hlo : -((145 : ℝ) / 1000 * L) ≤ (198 : ℝ) / 100 * L - (r₂ : ℝ) - 1 / 2 := by linarith
    have hhi : (198 : ℝ) / 100 * L - (r₂ : ℝ) - 1 / 2 ≤ (145 : ℝ) / 1000 * L := by linarith
    nlinarith
  nlinarith [sq_nonneg (M - (4 : ℝ) / 3 * L)]

/-! ## Section 4: Bilinear Weyl Sum Estimate for Fixed `n` -/

lemma exp_neg_four_le : Real.exp (-4) ≤ 1 / 54 := by
  have he : (2718 : ℝ) / 1000 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h4 : (54 : ℝ) ≤ Real.exp 4 := by
    have hpow : ((2718 : ℝ) / 1000) ^ 4 ≤ (Real.exp 1) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) he.le 4
    have hexp4 : (Real.exp 1) ^ 4 = Real.exp 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hexp4] at hpow
    have hnum : (54 : ℝ) ≤ ((2718 : ℝ) / 1000) ^ 4 := by norm_num
    linarith
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h4

lemma sum_fin_succ_eq (k : ℕ) :
    2 * ∑ r : Fin k, (r.val + 1) = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

/-- Size and spacing bounds on `|β_r|` for a good index `m ∈ [1.02 L, 1.96 L]`. -/
private lemma bilinear_weyl_good_beta_bounds {X F α L β_r : ℝ} {m : ℕ}
    (hX_pos : 0 < X) (hF_pos : 0 < F) (hα : 1 ≤ α)
    (hL_ge4 : 4 ≤ L) (hlogX_ge32 : 32 ≤ Real.log X)
    (hlogF_eq : Real.log F = L * Real.log X)
    (hlogα_lt : Real.log α < (1 : ℝ) / 1000 * (Real.log X / L ^ 2))
    (hm_ge : (102 : ℝ) / 100 * L ≤ (m : ℝ)) (hm_le : (m : ℝ) ≤ (196 : ℝ) / 100 * L)
    (hβ_lo : α ^ (-(m ^ 3 : ℤ)) * F / (2 * X) ^ m ≤ |β_r|)
    (hβ_hi : |β_r| ≤ α ^ (m ^ 3 : ℕ) * F / X ^ m) :
    0 < |β_r| ∧
      |β_r| ≤ X ^ ((101 : ℝ) / 100 * L - (m : ℝ)) ∧
      (2 : ℝ) ^ (-(m : ℤ)) * X ^ ((99 : ℝ) / 100 * L - (m : ℝ)) ≤ |β_r| ∧
      |β_r| ≤ 1 / 2 ∧
      1 / |β_r| ≤ (2 : ℝ) ^ m * X ^ ((m : ℝ) - (99 : ℝ) / 100 * L) ∧
      1 + Real.log (1 / |β_r|) ≤ 3 * Real.log F := by
  have hlogX_pos : 0 < Real.log X := by linarith only [hlogX_ge32]
  have hlogα_nn : 0 ≤ Real.log α := Real.log_nonneg hα
  have hα_m3 : (m : ℝ) ^ 3 * Real.log α ≤ (1 : ℝ) / 100 * L * Real.log X := by
    have hm3 : (m : ℝ) ^ 3 ≤ 10 * L ^ 3 := by
      have h1 : (m : ℝ) ^ 3 ≤ ((196 : ℝ) / 100 * L) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le 3
      have h2 : ((196 : ℝ) / 100) ^ 3 ≤ (10 : ℝ) := by norm_num
      rw [mul_pow] at h1
      have hL3 : 0 ≤ L ^ 3 := by positivity
      nlinarith only [h1, h2, hL3]
    calc
      (m : ℝ) ^ 3 * Real.log α ≤ (10 * L ^ 3) * ((1 : ℝ) / 1000 * (Real.log X / L ^ 2)) :=
        mul_le_mul hm3 hlogα_lt.le hlogα_nn (by positivity)
      _ = (1 : ℝ) / 100 * L * Real.log X := by field_simp; ring
  have hα_pow_le : α ^ (m ^ 3 : ℕ) ≤ X ^ ((1 : ℝ) / 100 * L) := by
    rw [← Real.exp_log (pow_pos (by linarith only [hα]) _), Real.log_pow,
      Real.rpow_def_of_pos hX_pos]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith only [hα_m3]
  have hα_zpow_ge : X ^ (-((1 : ℝ) / 100 * L)) ≤ α ^ (-(m ^ 3 : ℤ)) := by
    rw [zpow_neg, ← Int.natCast_pow, zpow_natCast, Real.rpow_neg hX_pos.le]
    exact inv_anti₀ (by positivity) hα_pow_le
  have hF_eq_pow : F = X ^ L := by
    rw [Real.rpow_def_of_pos hX_pos, mul_comm, ← hlogF_eq, Real.exp_log hF_pos]
  have hβ_pos : 0 < |β_r| :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < α ^ (-(m ^ 3 : ℤ)) * F / (2 * X) ^ m) hβ_lo
  have hβ_ub : |β_r| ≤ X ^ ((101 : ℝ) / 100 * L - (m : ℝ)) := by
    calc
      |β_r| ≤ α ^ (m ^ 3 : ℕ) * F / X ^ m := hβ_hi
      _ ≤ X ^ ((1 : ℝ) / 100 * L) * X ^ L / X ^ (m : ℝ) := by
            rw [hF_eq_pow, Real.rpow_natCast]
            gcongr
      _ = X ^ ((101 : ℝ) / 100 * L - (m : ℝ)) := by
            rw [← Real.rpow_add hX_pos, ← Real.rpow_sub hX_pos]
            congr 1; ring
  have hβ_lb : (2 : ℝ) ^ (-(m : ℤ)) * X ^ ((99 : ℝ) / 100 * L - (m : ℝ)) ≤ |β_r| := by
    calc
      (2 : ℝ) ^ (-(m : ℤ)) * X ^ ((99 : ℝ) / 100 * L - (m : ℝ))
          = X ^ (-((1 : ℝ) / 100 * L)) * X ^ L / (2 * X) ^ m := by
            rw [← Real.rpow_add hX_pos, zpow_neg, zpow_natCast, mul_pow,
              ← Real.rpow_natCast X m, Real.rpow_sub hX_pos]
            field_simp
            congr 2; ring
      _ ≤ α ^ (-(m ^ 3 : ℤ)) * F / (2 * X) ^ m := by
            rw [hF_eq_pow]
            gcongr
      _ ≤ |β_r| := hβ_lo
  have hβ_half : |β_r| ≤ 1 / 2 := by
    have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hexp_le : ((101 : ℝ) / 100 * L - (m : ℝ)) * Real.log X ≤ -Real.log 2 := by
      nlinarith only [hm_ge, hL_ge4, hlogX_ge32, hlog2]
    calc
      |β_r| ≤ X ^ ((101 : ℝ) / 100 * L - (m : ℝ)) := hβ_ub
      _ = Real.exp (Real.log X * ((101 : ℝ) / 100 * L - (m : ℝ))) := Real.rpow_def_of_pos hX_pos _
      _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith only [hexp_le])
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hinv_β : 1 / |β_r| ≤ (2 : ℝ) ^ m * X ^ ((m : ℝ) - (99 : ℝ) / 100 * L) := by
    rw [div_le_iff₀ hβ_pos]
    have hmul := mul_le_mul_of_nonneg_left hβ_lb
      (by positivity : 0 ≤ (2 : ℝ) ^ m * X ^ ((m : ℝ) - (99 : ℝ) / 100 * L))
    have hcancel :
        (2 : ℝ) ^ m * X ^ ((m : ℝ) - (99 : ℝ) / 100 * L) *
          ((2 : ℝ) ^ (-(m : ℤ)) * X ^ ((99 : ℝ) / 100 * L - (m : ℝ))) = 1 := by
      rw [zpow_neg, zpow_natCast]
      have h2 : (2 : ℝ) ^ m * ((2 : ℝ) ^ m)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
      have hX1 :
          X ^ ((m : ℝ) - (99 : ℝ) / 100 * L) * X ^ ((99 : ℝ) / 100 * L - (m : ℝ)) = 1 := by
        rw [← Real.rpow_add hX_pos]; ring_nf; exact Real.rpow_zero X
      calc
        (2 : ℝ) ^ m * X ^ ((m : ℝ) - (99 : ℝ) / 100 * L) *
            (((2 : ℝ) ^ m)⁻¹ * X ^ ((99 : ℝ) / 100 * L - (m : ℝ)))
            = ((2 : ℝ) ^ m * ((2 : ℝ) ^ m)⁻¹) *
              (X ^ ((m : ℝ) - (99 : ℝ) / 100 * L) * X ^ ((99 : ℝ) / 100 * L - (m : ℝ))) := by
              ring
        _ = 1 := by rw [h2, hX1, mul_one]
    linarith only [hmul, hcancel]
  have hlog_inv_β : 1 + Real.log (1 / |β_r|) ≤ 3 * Real.log F := by
    have hlog_le :
        Real.log (1 / |β_r|) ≤
          (m : ℝ) * Real.log 2 + ((m : ℝ) - (99 : ℝ) / 100 * L) * Real.log X := by
      calc
        Real.log (1 / |β_r|)
            ≤ Real.log ((2 : ℝ) ^ m * X ^ ((m : ℝ) - (99 : ℝ) / 100 * L)) :=
              Real.log_le_log (by positivity) hinv_β
        _ = (m : ℝ) * Real.log 2 + ((m : ℝ) - (99 : ℝ) / 100 * L) * Real.log X := by
              rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
                Real.log_rpow hX_pos]
    have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    rw [hlogF_eq]
    nlinarith only [hlog_le, hlog2, hlog2_nn, hm_ge, hm_le, hL_ge4, hlogX_ge32]
  exact ⟨hβ_pos, hβ_ub, hβ_lb, hβ_half, hinv_β, hlog_inv_β⟩

/-- Per-coordinate bound for a "good" index `m = r + 1 ∈ [⌈1.02 L⌉, ⌊1.96 L⌋]`,
where `0 < |β_r| ≤ 1/2` and the 1D Weyl sum saves `X ^ (-phiSaving L m)`. -/
private lemma bilinear_weyl_good_coord_bound {X F α L β_r : ℝ} {V s m : ℕ}
    (hX : 2 ≤ X) (hX_pos : 0 < X) (hF_pos : 0 < F) (hα : 1 ≤ α)
    (hL_ge4 : 4 ≤ L) (hlogX_ge32 : 32 ≤ Real.log X)
    (hlogF_eq : Real.log F = L * Real.log X)
    (hlogα_lt : Real.log α < (1 : ℝ) / 1000 * (Real.log X / L ^ 2))
    (hV_ge1 : 1 ≤ V) (hV_ge : (1 / 2) * X ^ ((1 : ℝ) / 4) ≤ (V : ℝ)) (hs_ge1 : 1 ≤ s)
    (hm_ge : (102 : ℝ) / 100 * L ≤ (m : ℝ)) (hm_le : (m : ℝ) ≤ (196 : ℝ) / 100 * L)
    (hβ_lo : α ^ (-(m ^ 3 : ℤ)) * F / (2 * X) ^ m ≤ |β_r|)
    (hβ_hi : |β_r| ≤ α ^ (m ^ 3 : ℕ) * F / X ^ m) :
    ∑ u ∈ Finset.Icc (-(s * V ^ m : ℤ)) (s * V ^ m : ℤ),
      ‖∑ h ∈ Finset.Icc (-(s * V ^ m : ℤ)) (s * V ^ m : ℤ),
        eChar (β_r * (u : ℝ) * (h : ℝ))‖ ≤
      270 * Real.log F * (s : ℝ) ^ 2 * (8 : ℝ) ^ m *
        (V : ℝ) ^ (2 * m) * X ^ (-phiSaving L m) := by
  obtain ⟨hβ_pos, hβ_ub, _, hβ_half, hinv_β, hlog_inv_β⟩ :=
    bilinear_weyl_good_beta_bounds hX_pos hF_pos hα hL_ge4 hlogX_ge32 hlogF_eq hlogα_lt
      hm_ge hm_le hβ_lo hβ_hi
  have hV_pos : (0 : ℝ) < V := by exact_mod_cast hV_ge1
  set H : ℕ := s * V ^ m
  have hH_ge1 : 1 ≤ H := Nat.mul_pos hs_ge1 (pow_pos (by omega) _)
  have h1d := sum_norm_sum_eChar_le hH_ge1 hβ_pos hβ_half
  have hV_inv : (1 : ℝ) / (V : ℝ) ^ m ≤ (2 : ℝ) ^ m * X ^ (-(m : ℝ) / 4) := by
    have hVm : (2 : ℝ) ^ (-(m : ℤ)) * X ^ ((m : ℝ) / 4) ≤ (V : ℝ) ^ m := by
      calc
        (2 : ℝ) ^ (-(m : ℤ)) * X ^ ((m : ℝ) / 4)
            = ((1 / 2) * X ^ ((1 : ℝ) / 4)) ^ m := by
              rw [mul_pow, zpow_neg, zpow_natCast, one_div, inv_pow,
                ← Real.rpow_natCast (X ^ ((1 : ℝ) / 4)) m, ← Real.rpow_mul hX_pos.le]
              congr 2; ring
        _ ≤ (V : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hV_ge m
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hVm
      (by positivity : 0 ≤ (2 : ℝ) ^ m * X ^ (-(m : ℝ) / 4))
    have hcancel :
        (2 : ℝ) ^ m * X ^ (-(m : ℝ) / 4) *
          ((2 : ℝ) ^ (-(m : ℤ)) * X ^ ((m : ℝ) / 4)) = 1 := by
      rw [zpow_neg, zpow_natCast]
      have h2 : (2 : ℝ) ^ m * ((2 : ℝ) ^ m)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
      have hX1 : X ^ (-(m : ℝ) / 4) * X ^ ((m : ℝ) / 4) = 1 := by
        rw [← Real.rpow_add hX_pos]; ring_nf; exact Real.rpow_zero X
      calc
        (2 : ℝ) ^ m * X ^ (-(m : ℝ) / 4) * (((2 : ℝ) ^ m)⁻¹ * X ^ ((m : ℝ) / 4))
            = ((2 : ℝ) ^ m * ((2 : ℝ) ^ m)⁻¹) *
              (X ^ (-(m : ℝ) / 4) * X ^ ((m : ℝ) / 4)) := by ring
        _ = 1 := by rw [h2, hX1, mul_one]
    linarith only [hmul, hcancel]
  have hV2_inv : (1 : ℝ) / (V : ℝ) ^ (2 * m) ≤ (4 : ℝ) ^ m * X ^ (-(m : ℝ) / 2) := by
    have hsq := pow_le_pow_left₀ (by positivity) hV_inv 2
    rw [div_pow, one_pow, ← pow_mul, mul_comm m 2, mul_pow, ← pow_mul,
      ← Real.rpow_natCast (X ^ (-(m : ℝ) / 4)) 2, ← Real.rpow_mul hX_pos.le] at hsq
    have h4 : (2 : ℝ) ^ (m * 2) = (4 : ℝ) ^ m := by
      rw [mul_comm, pow_mul]; norm_num
    have h2 : (-(m : ℝ) / 4) * (2 : ℕ) = -(m : ℝ) / 2 := by push_cast; ring
    rwa [h4, h2] at hsq
  have hX_ge1 : 1 ≤ X := by linarith only [hX]
  have hterm1 : |β_r| * (H : ℝ) ^ 2 ≤
      (s : ℝ) ^ 2 * (8 : ℝ) ^ m * (V : ℝ) ^ (2 * m) * X ^ (-phiSaving L m) := by
    have hH2 : (H : ℝ) ^ 2 = (s : ℝ) ^ 2 * (V : ℝ) ^ (2 * m) := by
      dsimp only [H]; push_cast; rw [mul_pow, ← pow_mul, mul_comm m 2]
    have hphi1 : (101 : ℝ) / 100 * L - (m : ℝ) ≤ -phiSaving L m := by
      have hmin : phiSaving L m ≤ (m : ℝ) - (101 : ℝ) / 100 * L := min_le_left _ _
      linarith only [hmin]
    have h8_ge1 : (1 : ℝ) ≤ (8 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    calc
      |β_r| * (H : ℝ) ^ 2 ≤ X ^ ((101 : ℝ) / 100 * L - (m : ℝ)) * (H : ℝ) ^ 2 := by gcongr
      _ ≤ X ^ (-phiSaving L m) * (H : ℝ) ^ 2 := by gcongr
      _ = (s : ℝ) ^ 2 * 1 * (V : ℝ) ^ (2 * m) * X ^ (-phiSaving L m) := by rw [hH2]; ring
      _ ≤ (s : ℝ) ^ 2 * (8 : ℝ) ^ m * (V : ℝ) ^ (2 * m) * X ^ (-phiSaving L m) := by gcongr
  have hterm2 : (H : ℝ) ≤
      (s : ℝ) ^ 2 * (8 : ℝ) ^ m * (V : ℝ) ^ (2 * m) * X ^ (-phiSaving L m) := by
    have hphi2 : -(m : ℝ) / 4 ≤ -phiSaving L m := by
      have hq := phiSaving_le_quarter L (by linarith only [hL_ge4]) m
      linarith only [hq]
    have hH_rew : (H : ℝ) = (s : ℝ) * (V : ℝ) ^ (2 * m) * (1 / (V : ℝ) ^ m) := by
      dsimp only [H]; push_cast
      have : (V : ℝ) ^ (2 * m) = (V : ℝ) ^ m * (V : ℝ) ^ m := by rw [← pow_add, two_mul]
      rw [this]; field_simp [hV_pos.ne']
    have hs_le_s2 : (s : ℝ) ≤ (s : ℝ) ^ 2 := by
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge1
      nlinarith only [hs1]
    have h2_le_8 : (2 : ℝ) ^ m ≤ (8 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
    calc
      (H : ℝ) = (s : ℝ) * (V : ℝ) ^ (2 * m) * (1 / (V : ℝ) ^ m) := hH_rew
      _ ≤ (s : ℝ) ^ 2 * (V : ℝ) ^ (2 * m) * ((2 : ℝ) ^ m * X ^ (-(m : ℝ) / 4)) := by gcongr
      _ ≤ (s : ℝ) ^ 2 * (V : ℝ) ^ (2 * m) * ((8 : ℝ) ^ m * X ^ (-phiSaving L m)) := by gcongr
      _ = (s : ℝ) ^ 2 * (8 : ℝ) ^ m * (V : ℝ) ^ (2 * m) * X ^ (-phiSaving L m) := by ring
  have hterm3 : 1 / |β_r| ≤
      (s : ℝ) ^ 2 * (8 : ℝ) ^ m * (V : ℝ) ^ (2 * m) * X ^ (-phiSaving L m) := by
    have hphi3 : (m : ℝ) / 2 - (99 : ℝ) / 100 * L ≤ -phiSaving L m := by
      have hmin : phiSaving L m ≤ (99 : ℝ) / 100 * L - (m : ℝ) / 2 := min_le_right _ _
      linarith only [hmin]
    have hs2_ge1 : (1 : ℝ) ≤ (s : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hs_ge1)
    have hrew : 1 / |β_r| = 1 * (V : ℝ) ^ (2 * m) * ((1 / |β_r|) * (1 / (V : ℝ) ^ (2 * m))) := by
      field_simp [hV_pos.ne', hβ_pos.ne']
    calc
      1 / |β_r| = 1 * (V : ℝ) ^ (2 * m) * ((1 / |β_r|) * (1 / (V : ℝ) ^ (2 * m))) := hrew
      _ ≤ (s : ℝ) ^ 2 * (V : ℝ) ^ (2 * m) *
            (((2 : ℝ) ^ m * X ^ ((m : ℝ) - (99 : ℝ) / 100 * L)) *
              ((4 : ℝ) ^ m * X ^ (-(m : ℝ) / 2))) := by gcongr
      _ = (s : ℝ) ^ 2 * ((2 : ℝ) ^ m * (4 : ℝ) ^ m) * (V : ℝ) ^ (2 * m) *
            (X ^ ((m : ℝ) - (99 : ℝ) / 100 * L) * X ^ (-(m : ℝ) / 2)) := by ring
      _ = (s : ℝ) ^ 2 * (8 : ℝ) ^ m * (V : ℝ) ^ (2 * m) *
            X ^ ((m : ℝ) / 2 - (99 : ℝ) / 100 * L) := by
            rw [← mul_pow, show (2 : ℝ) * 4 = 8 by norm_num, ← Real.rpow_add hX_pos]
            congr 2; ring
      _ ≤ (s : ℝ) ^ 2 * (8 : ℝ) ^ m * (V : ℝ) ^ (2 * m) * X ^ (-phiSaving L m) := by gcongr
  calc
    ∑ u ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
        ‖∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), eChar (β_r * (u : ℝ) * (h : ℝ))‖
        ≤ 30 * (1 + Real.log (1 / |β_r|)) * (|β_r| * (H : ℝ) ^ 2 + (H : ℝ) + 1 / |β_r|) := h1d
    _ ≤ 30 * (3 * Real.log F) *
          (3 * ((s : ℝ) ^ 2 * (8 : ℝ) ^ m * (V : ℝ) ^ (2 * m) * X ^ (-phiSaving L m))) := by
          have hlogF_pos : 0 < Real.log F := by
            rw [hlogF_eq]; nlinarith only [hL_ge4, hlogX_ge32]
          have hsum3 :
              |β_r| * (H : ℝ) ^ 2 + (H : ℝ) + 1 / |β_r| ≤
                3 * ((s : ℝ) ^ 2 * (8 : ℝ) ^ m * (V : ℝ) ^ (2 * m) * X ^ (-phiSaving L m)) := by
            linarith only [hterm1, hterm2, hterm3]
          gcongr
    _ = 270 * Real.log F * (s : ℝ) ^ 2 * (8 : ℝ) ^ m * (V : ℝ) ^ (2 * m) *
          X ^ (-phiSaving L m) := by ring

/-- Aggregate product bound over all `r : Fin k` combining trivial and good-coordinate bounds. -/
private lemma bilinear_weyl_prod_E_bound {X F α L : ℝ} {k V s : ℕ}
    (hX : 2 ≤ X) (hX_pos : 0 < X) (hF_pos : 0 < F) (hα : 1 ≤ α)
    (hL_ge4 : 4 ≤ L) (hlogX_ge32 : 32 ≤ Real.log X)
    (hlogF_eq : Real.log F = L * Real.log X) (hlogF_ge128 : 128 ≤ Real.log F)
    (hlogα_lt : Real.log α < (1 : ℝ) / 1000 * (Real.log X / L ^ 2))
    (hk_ge_L : (22 : ℝ) / 10 * L ≤ (k : ℝ))
    (hV_ge1 : 1 ≤ V) (hV_ge : (1 / 2) * X ^ ((1 : ℝ) / 4) ≤ (V : ℝ)) (hs_ge1 : 1 ≤ s)
    (β : Fin k → ℝ)
    (hβ : ∀ r : Fin k,
      α ^ (-((r.val + 1) ^ 3 : ℤ)) * F / (2 * X) ^ (r.val + 1) ≤ |β r| ∧
      |β r| ≤ α ^ ((r.val + 1) ^ 3 : ℕ) * F / X ^ (r.val + 1)) :
    ∏ r : Fin k,
        ∑ u ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
          ‖∑ h ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
            eChar (β r * (u : ℝ) * (h : ℝ))‖ ≤
      (270 * Real.log F * (s : ℝ) ^ 2) ^ k * (8 : ℝ) ^ (k * (k + 1) / 2) *
        (V : ℝ) ^ (k * (k + 1)) * X ^ (-((14 : ℝ) / 100 * L ^ 2)) := by
  set r₁ := ⌈(102 : ℝ) / 100 * L⌉₊
  set r₂ := ⌊(196 : ℝ) / 100 * L⌋₊
  set E : Fin k → ℝ := fun r =>
    ∑ u ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
      ‖∑ h ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
        eChar (β r * (u : ℝ) * (h : ℝ))‖
  have hE_triv : ∀ r : Fin k,
      E r ≤ 270 * Real.log F * (s : ℝ) ^ 2 * (8 : ℝ) ^ (r.val + 1) *
        (V : ℝ) ^ (2 * (r.val + 1)) := by
    intro r
    set H : ℕ := s * V ^ (r.val + 1)
    have hH_ge1 : 1 ≤ H := Nat.mul_pos hs_ge1 (pow_pos (by omega) _)
    have hcard : (Finset.Icc (-(H : ℤ)) (H : ℤ)).card = 2 * H + 1 := by rw [Int.card_Icc]; omega
    have htriv : E r ≤ (2 * (H : ℝ) + 1) ^ 2 := by
      calc
        E r ≤ ∑ _u ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), (2 * (H : ℝ) + 1) :=
              Finset.sum_le_sum fun u _ => norm_sum_eChar_Icc_le_card H (β r * (u : ℝ))
        _ = (2 * (H : ℝ) + 1) ^ 2 := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring
    have h2H : 2 * (H : ℝ) + 1 ≤ 3 * (H : ℝ) := by
      have : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_ge1
      linarith
    have hHsq : (3 * (H : ℝ)) ^ 2 = 9 * (s : ℝ) ^ 2 * (V : ℝ) ^ (2 * (r.val + 1)) := by
      dsimp only [H]; push_cast; rw [mul_pow, mul_pow, ← pow_mul, mul_comm (r.val + 1) 2]; ring
    have h8_ge1 : (1 : ℝ) ≤ (8 : ℝ) ^ (r.val + 1) := one_le_pow₀ (by norm_num)
    have h9_le : 9 ≤ 270 * Real.log F * (8 : ℝ) ^ (r.val + 1) := by nlinarith
    calc
      E r ≤ (2 * (H : ℝ) + 1) ^ 2 := htriv
      _ ≤ (3 * (H : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h2H 2
      _ = 9 * ((s : ℝ) ^ 2 * (V : ℝ) ^ (2 * (r.val + 1))) := by rw [hHsq]; ring
      _ ≤ (270 * Real.log F * (8 : ℝ) ^ (r.val + 1)) *
            ((s : ℝ) ^ 2 * (V : ℝ) ^ (2 * (r.val + 1))) := by gcongr
      _ = 270 * Real.log F * (s : ℝ) ^ 2 * (8 : ℝ) ^ (r.val + 1) *
            (V : ℝ) ^ (2 * (r.val + 1)) := by ring
  let sav : Fin k → ℝ := fun r =>
    if r.val + 1 ∈ Finset.Icc r₁ r₂ then phiSaving L (r.val + 1) else 0
  have hE_all : ∀ r : Fin k,
      E r ≤ 270 * Real.log F * (s : ℝ) ^ 2 * (8 : ℝ) ^ (r.val + 1) *
        (V : ℝ) ^ (2 * (r.val + 1)) * X ^ (-sav r) := by
    intro r
    dsimp only [sav]
    split_ifs with hr
    · have hm_ge : (102 : ℝ) / 100 * L ≤ ((r.val + 1 : ℕ) : ℝ) :=
        le_trans (Nat.le_ceil ((102 : ℝ) / 100 * L)) (by exact_mod_cast (Finset.mem_Icc.mp hr).1)
      have hm_le : ((r.val + 1 : ℕ) : ℝ) ≤ (196 : ℝ) / 100 * L :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp hr).2) (Nat.floor_le (by linarith))
      exact bilinear_weyl_good_coord_bound hX hX_pos hF_pos hα hL_ge4 hlogX_ge32
        hlogF_eq hlogα_lt hV_ge1 hV_ge hs_ge1 hm_ge hm_le (hβ r).1 (hβ r).2
    · rw [neg_zero, Real.rpow_zero, mul_one]; exact hE_triv r
  have hsum_r : ∑ r : Fin k, (r.val + 1) = k * (k + 1) / 2 := by
    have h := sum_fin_succ_eq k; omega
  have hsum_2r : ∑ r : Fin k, 2 * (r.val + 1) = k * (k + 1) := by
    rw [← Finset.mul_sum]; exact sum_fin_succ_eq k
  have hsum_sav : (14 : ℝ) / 100 * L ^ 2 ≤ ∑ r : Fin k, sav r := by
    have hsub : Finset.Icc r₁ r₂ ⊆ Finset.Icc 1 k := by
      intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · have h1 : (1 : ℝ) ≤ (m : ℝ) :=
          le_trans (by linarith)
            (le_trans (Nat.le_ceil ((102 : ℝ) / 100 * L)) (by exact_mod_cast hm1))
        exact_mod_cast h1
      · have h2 : (m : ℝ) ≤ (k : ℝ) :=
          le_trans (le_trans (by exact_mod_cast hm2) (Nat.floor_le (by linarith)))
            (by linarith)
        exact_mod_cast h2
    have heq_sav : ∑ r : Fin k, sav r = ∑ m ∈ Finset.Icc r₁ r₂, phiSaving L m := by
      dsimp only [sav]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun r _ => r.val + 1) ?_ ?_ ?_ ?_
      · intro r hr; exact (Finset.mem_filter.mp hr).2
      · intro r₁' _ r₂' _ heq; exact Fin.ext (by omega)
      · intro m hm
        have hmk := Finset.mem_Icc.mp (hsub hm)
        refine ⟨⟨m - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          by dsimp only; omega⟩
        have hsucc : m - 1 + 1 = m := by omega
        simpa [hsucc] using hm
      · intro _ _; rfl
    rw [heq_sav]
    exact sum_phiSaving_ge hL_ge4
  calc
    ∏ r : Fin k, E r
        ≤ ∏ r : Fin k, (270 * Real.log F * (s : ℝ) ^ 2 * (8 : ℝ) ^ (r.val + 1) *
            (V : ℝ) ^ (2 * (r.val + 1)) * X ^ (-sav r)) := by
          refine Finset.prod_le_prod (fun r _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
            (fun r _ => hE_all r)
    _ = (∏ _r : Fin k, (270 * Real.log F * (s : ℝ) ^ 2)) *
          (∏ r : Fin k, (8 : ℝ) ^ (r.val + 1)) *
          (∏ r : Fin k, (V : ℝ) ^ (2 * (r.val + 1))) *
          (∏ r : Fin k, X ^ (-sav r)) := by
          simp only [Finset.prod_mul_distrib]
    _ = (270 * Real.log F * (s : ℝ) ^ 2) ^ k * (8 : ℝ) ^ (k * (k + 1) / 2) *
          (V : ℝ) ^ (k * (k + 1)) * X ^ (-∑ r : Fin k, sav r) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Finset.prod_pow_eq_pow_sum, hsum_r,
            Finset.prod_pow_eq_pow_sum, hsum_2r,
            ← Real.rpow_sum_of_pos hX_pos, Finset.sum_neg_distrib]
    _ ≤ (270 * Real.log F * (s : ℝ) ^ 2) ^ k * (8 : ℝ) ^ (k * (k + 1) / 2) *
          (V : ℝ) ^ (k * (k + 1)) * X ^ (-((14 : ℝ) / 100 * L ^ 2)) := by
          gcongr
          linarith

/-- Logarithmic comparison bounding the product of VMVT and Weyl prefactors times the net
`X ^ (-0.109 L^2)` saving by `exp ((4 s^2) * (10 - 2^(-18) W))`. -/
private lemma bilinear_weyl_log_prefactor_le {X F L W : ℝ} {k l s : ℕ}
    (hX_pos : 0 < X) (hlogF_pos : 0 < Real.log F)
    (hL_ge4 : 4 ≤ L) (hW : 2 ≤ W)
    (hlogF_eq : Real.log F = L * Real.log X) (hlogX_eq : Real.log X = W * L ^ 2)
    (hk_ge_L : (22 : ℝ) / 10 * L ≤ (k : ℝ)) (hk_le_L : (k : ℝ) ≤ (245 : ℝ) / 100 * L)
    (hk_ge9 : 9 ≤ k) (hl_def : l = 4 * k) (hs_def : s = 5 * k ^ 2) :
    ((vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3)) ^ 2 *
      (270 * Real.log F * (s : ℝ) ^ 2) ^ k *
      (8 : ℝ) ^ (k * (k + 1) / 2) *
      X ^ (-((109 : ℝ) / 1000 * L ^ 2)) ≤
      Real.exp ((4 * (s : ℝ) ^ 2) * (10 - (2 : ℝ) ^ (-18 : ℤ) * W)) := by
  have hk_ge2 : 2 ≤ k := by omega
  have hs_ge1 : 1 ≤ s := by rw [hs_def]; nlinarith
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk9 : (9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge9
  have hs_pos' : (0 : ℝ) < s := by exact_mod_cast hs_ge1
  have hB_pos : 0 < vmvConst s k := lt_of_lt_of_le zero_lt_one (vmvConst_ge_one hk_ge2 hs_ge1)
  set P : ℝ :=
    ((vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3)) ^ 2 *
    (270 * Real.log F * (s : ℝ) ^ 2) ^ k *
    (8 : ℝ) ^ (k * (k + 1) / 2) *
    X ^ (-((109 : ℝ) / 1000 * L ^ 2))
  have hP_pos : 0 < P := by dsimp only [P]; positivity
  rw [← Real.exp_log hP_pos]
  apply Real.exp_le_exp.mpr
  have hlog_eq : Real.log P =
      2 * ((l : ℝ) * Real.log (vmvConst s k) + (k : ℝ) ^ 3 * Real.log (k : ℝ)) +
      (k : ℝ) * (Real.log 270 + Real.log (Real.log F) + 2 * Real.log (s : ℝ)) +
      ((k * (k + 1) / 2 : ℕ) : ℝ) * Real.log 8 -
      (109 : ℝ) / 1000 * L ^ 2 * Real.log X := by
    dsimp only [P]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_rpow hX_pos]
    push_cast; ring
  rw [hlog_eq]
  have hlog_le : ∀ x : ℝ, 0 < x → Real.log x ≤ x := fun x hx =>
    (Real.log_le_sub_one_of_pos hx).trans (by linarith)
  have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
  have hlog8 : Real.log 8 ≤ 3 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; linarith
  have hlog128 : Real.log 128 ≤ 7 := by
    rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]; push_cast; linarith
  have hlog270 : Real.log 270 ≤ 9 := by
    calc
      Real.log 270 ≤ Real.log (2 ^ 9) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 9 * Real.log 2 := by rw [Real.log_pow]; push_cast; rfl
      _ ≤ 9 := by linarith
  have hk2_ge : 9 * (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hk3_ge : 9 * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith
  have hk4_ge : 9 * (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := by nlinarith
  have hlog_s : Real.log (s : ℝ) ≤ 3 + 2 * (k : ℝ) := by
    have hs_eq_r : (s : ℝ) = 5 * (k : ℝ) ^ 2 := by rw [hs_def]; push_cast; ring
    rw [hs_eq_r, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have hlog5 : Real.log 5 ≤ 3 := by
      calc
        Real.log 5 ≤ Real.log (2 ^ 3) := Real.log_le_log (by norm_num) (by norm_num)
        _ = 3 * Real.log 2 := by rw [Real.log_pow]; push_cast; rfl
        _ ≤ 3 := by linarith
    push_cast; linarith [hlog_le k hk_pos]
  have hlog_B : Real.log (vmvConst s k) ≤
      2 + 2 * (s : ℝ) * (7 + (k : ℝ)) + 2 * (k : ℝ) * (3 + 2 * (k : ℝ)) := by
    unfold vmvConst
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_mul (by norm_num) hk_pos.ne', Real.log_pow]
    push_cast
    have := hlog_le k hk_pos
    nlinarith
  have hterm_B :
      2 * ((l : ℝ) * Real.log (vmvConst s k) + (k : ℝ) ^ 3 * Real.log (k : ℝ)) ≤
        400 * (k : ℝ) ^ 4 := by
    have hl_r : (l : ℝ) = 4 * (k : ℝ) := by rw [hl_def]; push_cast; ring
    have hs_r : (s : ℝ) = 5 * (k : ℝ) ^ 2 := by rw [hs_def]; push_cast; ring
    have hk_log := hlog_le k hk_pos
    have h1 : (l : ℝ) * Real.log (vmvConst s k) ≤
        4 * (k : ℝ) *
          (2 + 10 * (k : ℝ) ^ 2 * (7 + (k : ℝ)) + 2 * (k : ℝ) * (3 + 2 * (k : ℝ))) := by
      have hlog_B' :
          Real.log (vmvConst s k) ≤
            2 + 10 * (k : ℝ) ^ 2 * (7 + (k : ℝ)) + 2 * (k : ℝ) * (3 + 2 * (k : ℝ)) := by
        rw [hs_r] at hlog_B
        linarith only [hlog_B]
      rw [hl_r]
      exact mul_le_mul_of_nonneg_left hlog_B' (by positivity)
    have h1' :
        4 * (k : ℝ) *
            (2 + 10 * (k : ℝ) ^ 2 * (7 + (k : ℝ)) + 2 * (k : ℝ) * (3 + 2 * (k : ℝ))) =
          40 * (k : ℝ) ^ 4 + 296 * (k : ℝ) ^ 3 + 24 * (k : ℝ) ^ 2 + 8 * (k : ℝ) := by ring
    have h2 : (k : ℝ) ^ 3 * Real.log (k : ℝ) ≤ (k : ℝ) ^ 4 := by
      have hmul := mul_le_mul_of_nonneg_left hk_log (by positivity : 0 ≤ (k : ℝ) ^ 3)
      have hpow : (k : ℝ) ^ 3 * (k : ℝ) = (k : ℝ) ^ 4 := by ring
      linarith only [hmul, hpow]
    linarith only [h1, h1', h2, hk2_ge, hk3_ge, hk4_ge]
  have hterm_8 : ((k * (k + 1) / 2 : ℕ) : ℝ) * Real.log 8 ≤ 10 * (k : ℝ) ^ 4 := by
    have hdiv : ((k * (k + 1) / 2 : ℕ) : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) := by
      have : k * (k + 1) / 2 ≤ k * (k + 1) := Nat.div_le_self _ 2
      exact_mod_cast this
    have h1 : ((k * (k + 1) / 2 : ℕ) : ℝ) * Real.log 8 ≤ (k : ℝ) * ((k : ℝ) + 1) * 3 :=
      mul_le_mul hdiv hlog8 (Real.log_nonneg (by norm_num)) (by positivity)
    have h2 : (k : ℝ) * ((k : ℝ) + 1) * 3 = 3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) := by ring
    linarith only [h1, h2, hk2_ge, hk3_ge, hk4_ge]
  have hterm_logF : (k : ℝ) * Real.log (Real.log F) ≤
      3 * (k : ℝ) ^ 2 + (k : ℝ) * W := by
    have hlogF_W : Real.log F = L ^ 3 * W := by rw [hlogF_eq, hlogX_eq]; ring
    rw [hlogF_W, Real.log_mul (by positivity) (by linarith only [hW]), Real.log_pow]
    have hlogL : Real.log L ≤ (k : ℝ) :=
      (hlog_le L (by linarith only [hL_ge4])).trans (by linarith only [hk_ge_L, hL_ge4])
    have hlogW : Real.log W ≤ W := hlog_le W (by linarith only [hW])
    push_cast
    have h1 : (k : ℝ) * (3 * Real.log L + Real.log W) ≤ (k : ℝ) * (3 * (k : ℝ) + W) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlogL, hlogW]) hk_pos.le
    linarith only [h1]
  have hterm_270 :
      (k : ℝ) * (Real.log 270 + Real.log (Real.log F) + 2 * Real.log (s : ℝ)) ≤
        100 * (k : ℝ) ^ 4 + (k : ℝ) * W := by
    have h1 : (k : ℝ) * Real.log 270 ≤ 9 * (k : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hlog270 hk_pos.le; linarith only [h]
    have h2 : (k : ℝ) * (2 * Real.log (s : ℝ)) ≤ 6 * (k : ℝ) + 4 * (k : ℝ) ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hlog_s hk_pos.le; linarith only [h]
    linarith only [h1, h2, hterm_logF, hk2_ge, hk3_ge, hk4_ge]
  have h4s2 : 4 * (s : ℝ) ^ 2 = 100 * (k : ℝ) ^ 4 := by rw [hs_def]; push_cast; ring
  have h4s2_le_L4 : 4 * (s : ℝ) ^ 2 ≤ 3604 * L ^ 4 := by
    rw [h4s2]
    have hk4 : (k : ℝ) ^ 4 ≤ ((245 : ℝ) / 100 * L) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le_L 4
    rw [mul_pow] at hk4
    have hnum : 100 * ((245 : ℝ) / 100) ^ 4 ≤ 3604 := by norm_num
    have hL4 : 0 ≤ L ^ 4 := by positivity
    nlinarith only [hk4, hnum, hL4]
  have hkW_le : (k : ℝ) * W ≤ (1 : ℝ) / 72900 * (4 * (s : ℝ) ^ 2) * W := by
    rw [h4s2]
    have hk3 : 729 ≤ (k : ℝ) ^ 3 := by nlinarith only [hk9, hk2_ge, hk3_ge]
    have hk_le_4 : (k : ℝ) ≤ (1 : ℝ) / 72900 * (100 * (k : ℝ) ^ 4) := by
      have hmul := mul_le_mul_of_nonneg_left hk3 hk_pos.le
      have hpow : (k : ℝ) * (k : ℝ) ^ 3 = (k : ℝ) ^ 4 := by ring
      linarith only [hmul, hpow]
    have hmul := mul_le_mul_of_nonneg_right hk_le_4 (by linarith only [hW] : 0 ≤ W)
    linarith only [hmul]
  have hsaving :
      (109 : ℝ) / 1000 * L ^ 2 * Real.log X ≥
        ((1 : ℝ) / 72900 + (2 : ℝ) ^ (-18 : ℤ)) * (4 * (s : ℝ) ^ 2) * W := by
    have hcoeff : ((1 : ℝ) / 72900 + (2 : ℝ) ^ (-18 : ℤ)) * 3604 ≤ (109 : ℝ) / 1000 := by
      norm_num
    have hW_nn : 0 ≤ W := by linarith only [hW]
    have hrew : (109 : ℝ) / 1000 * L ^ 2 * Real.log X = (109 : ℝ) / 1000 * L ^ 4 * W := by
      rw [hlogX_eq]; ring
    rw [hrew]
    have h1 : ((1 : ℝ) / 72900 + (2 : ℝ) ^ (-18 : ℤ)) * (4 * (s : ℝ) ^ 2) ≤
        (109 : ℝ) / 1000 * L ^ 4 := by
      have ha : ((1 : ℝ) / 72900 + (2 : ℝ) ^ (-18 : ℤ)) * (4 * (s : ℝ) ^ 2) ≤
          ((1 : ℝ) / 72900 + (2 : ℝ) ^ (-18 : ℤ)) * (3604 * L ^ 4) :=
        mul_le_mul_of_nonneg_left h4s2_le_L4 (by positivity)
      have hb : ((1 : ℝ) / 72900 + (2 : ℝ) ^ (-18 : ℤ)) * (3604 * L ^ 4) ≤
          (109 : ℝ) / 1000 * L ^ 4 := by
        have hL4 : 0 ≤ L ^ 4 := by positivity
        nlinarith only [hcoeff, hL4]
      exact ha.trans hb
    have h2 := mul_le_mul_of_nonneg_right h1 hW_nn
    linarith only [h2]
  rw [h4s2] at hkW_le hsaving ⊢
  have hdist1 :
      ((1 : ℝ) / 72900 + (2 : ℝ) ^ (-18 : ℤ)) * (100 * (k : ℝ) ^ 4) * W =
        (1 : ℝ) / 72900 * (100 * (k : ℝ) ^ 4) * W +
          100 * (k : ℝ) ^ 4 * ((2 : ℝ) ^ (-18 : ℤ) * W) := by ring
  have hdist2 :
      100 * (k : ℝ) ^ 4 * (10 - (2 : ℝ) ^ (-18 : ℤ) * W) =
        1000 * (k : ℝ) ^ 4 - 100 * (k : ℝ) ^ 4 * ((2 : ℝ) ^ (-18 : ℤ) * W) := by ring
  have hk4_nn : 0 ≤ (k : ℝ) ^ 4 := by positivity
  linarith only [hterm_B, hterm_8, hterm_270, hkW_le, hsaving, hdist1, hdist2, hk4_nn]

/-- Fixed-`n` bilinear Weyl exponential sum estimate when `W = (log X)^3 / (log F)^2 ≥ 2`. -/
lemma bilinear_weyl_sum_bound {X F α : ℝ}
    (hX : 2 ≤ X) (hF : X ^ (4 : ℕ) ≤ F) (hα : 1 ≤ α)
    (hW : 2 ≤ (Real.log X) ^ 3 / (Real.log F) ^ 2)
    (hα_small : Real.log α * (Real.log F) ^ 2 / (Real.log X) ^ 3 < (10 : ℝ) ^ (-3 : ℤ))
    (β : Fin ⌈(22 : ℝ) / 10 * (Real.log F / Real.log X)⌉₊ → ℝ)
    (hβ : ∀ r : Fin ⌈(22 : ℝ) / 10 * (Real.log F / Real.log X)⌉₊,
      α ^ (-((r.val + 1) ^ 3 : ℤ)) * F / (2 * X) ^ (r.val + 1) ≤ |β r| ∧
      |β r| ≤ α ^ ((r.val + 1) ^ 3 : ℕ) * F / X ^ (r.val + 1)) :
    let k := ⌈(22 : ℝ) / 10 * (Real.log F / Real.log X)⌉₊
    let V := ⌊X ^ ((1 : ℝ) / 4)⌋₊
    ‖bilinearWeylSum V k β‖ ≤
      Real.exp 10 * (V : ℝ) ^ 2 *
        Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * ((Real.log X) ^ 3 / (Real.log F) ^ 2)) := by
  intro k V
  have hX_pos : 0 < X := by linarith only [hX]
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith only [hX])
  have hF_pos : 0 < F := lt_of_lt_of_le (by positivity) hF
  let L : ℝ := Real.log F / Real.log X
  let W : ℝ := (Real.log X) ^ 3 / (Real.log F) ^ 2
  have hL_ge4 : 4 ≤ L := by
    dsimp only [L]
    rw [le_div_iff₀ hlogX_pos]
    have hlogF : Real.log (X ^ (4 : ℕ)) ≤ Real.log F := Real.log_le_log (by positivity) hF
    rw [Real.log_pow] at hlogF; push_cast at hlogF; linarith only [hlogF]
  have hlogF_eq : Real.log F = L * Real.log X := by
    dsimp only [L]; field_simp [hlogX_pos.ne']
  have hlogF_pos : 0 < Real.log F := by rw [hlogF_eq]; positivity
  have hlogX_eq : Real.log X = W * L ^ 2 := by
    dsimp only [W, L]; field_simp [hlogX_pos.ne', hlogF_pos.ne']
  have hlogX_ge32 : 32 ≤ Real.log X := by
    rw [hlogX_eq]; nlinarith only [hW, hL_ge4]
  have hlogF_ge128 : 128 ≤ Real.log F := by
    rw [hlogF_eq]; nlinarith only [hL_ge4, hlogX_ge32]
  have hlogα_lt : Real.log α < (1 : ℝ) / 1000 * (Real.log X / L ^ 2) := by
    have h1 : (10 : ℝ) ^ (-3 : ℤ) = 1 / 1000 := by norm_num
    rw [h1] at hα_small
    have hrew : Real.log α * (Real.log F) ^ 2 / (Real.log X) ^ 3 =
        Real.log α / (Real.log X / L ^ 2) := by
      rw [hlogF_eq]; field_simp [hlogX_pos.ne']
    rw [hrew, div_lt_iff₀ (by positivity)] at hα_small
    linarith only [hα_small]
  have hk_ge_L : (22 : ℝ) / 10 * L ≤ (k : ℝ) := Nat.le_ceil _
  have hk_lt_L : (k : ℝ) < (22 : ℝ) / 10 * L + 1 := Nat.ceil_lt_add_one (by linarith only [hL_ge4])
  have hk_le_L : (k : ℝ) ≤ (245 : ℝ) / 100 * L := by linarith only [hk_lt_L, hL_ge4]
  have hk_ge9 : 9 ≤ k := by
    have h8 : (8 : ℝ) < (k : ℝ) := by linarith only [hk_ge_L, hL_ge4]
    have : 8 < k := by exact_mod_cast h8
    omega
  have hk_ge2 : 2 ≤ k := by omega
  have hX14_ge2 : ((2 : ℕ) : ℝ) ≤ X ^ ((1 : ℝ) / 4) := by
    push_cast
    rw [Real.rpow_def_of_pos hX_pos]
    have hexp := Real.add_one_le_exp (Real.log X * (1 / 4))
    linarith only [hlogX_ge32, hexp]
  have hV_ge2 : 2 ≤ V := Nat.le_floor hX14_ge2
  have hV_ge1 : 1 ≤ V := by omega
  have hV_pos : (0 : ℝ) < V := by exact_mod_cast hV_ge1
  have hV_le : (V : ℝ) ≤ X ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
  have hV_ge : (1 / 2) * X ^ ((1 : ℝ) / 4) ≤ (V : ℝ) := by
    have hlt : X ^ ((1 : ℝ) / 4) < (V : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2V : (2 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV_ge2
    linarith only [hlt, h2V]
  set l : ℕ := 4 * k
  set s : ℕ := 5 * k ^ 2
  have hs_eq : k * l + k ^ 2 = s := by dsimp only [l, s]; ring
  have hs_ge1 : 1 ≤ s := by dsimp only [s]; nlinarith
  -- Combine double-Hölder, Vinogradov MVT, product E bound, and log-prefactor bound
  have hprod_E := bilinear_weyl_prod_E_bound hX hX_pos hF_pos hα hL_ge4 hlogX_ge32
    hlogF_eq hlogF_ge128 hlogα_lt hk_ge_L hV_ge1 hV_ge hs_ge1 β hβ
  have hmvt := vinogradov_mvt k l s V hk_ge2 hs_eq.le hV_ge1
  have hdh := bilinear_weyl_double_holder hV_ge1 hs_ge1 β
  have hV_delta :
      (V : ℝ) ^ (8 * s ^ 2 - 4 * s) * ((V : ℝ) ^ ((2 * s : ℝ) - vmvDelta k l)) ^ 2 *
        (V : ℝ) ^ (k * (k + 1)) =
      (V : ℝ) ^ (8 * s ^ 2) *
        (V : ℝ) ^ (((k * (k + 1) : ℝ)) * (1 - 1 / (k : ℝ)) ^ l) := by
    rw [← Real.rpow_natCast (V : ℝ) (8 * s ^ 2 - 4 * s),
      ← Real.rpow_natCast ((V : ℝ) ^ ((2 * s : ℝ) - vmvDelta k l)) 2,
      ← Real.rpow_mul hV_pos.le,
      ← Real.rpow_natCast (V : ℝ) (k * (k + 1)),
      ← Real.rpow_natCast (V : ℝ) (8 * s ^ 2),
      ← Real.rpow_add hV_pos, ← Real.rpow_add hV_pos, ← Real.rpow_add hV_pos]
    congr 1
    have h4s_le : 4 * s ≤ 8 * s ^ 2 := by nlinarith only [hs_ge1]
    rw [Nat.cast_sub h4s_le]
    unfold vmvDelta
    push_cast; ring
  have hV_tail_le :
      (V : ℝ) ^ (((k * (k + 1) : ℝ)) * (1 - 1 / (k : ℝ)) ^ l) ≤
        X ^ ((31 : ℝ) / 1000 * L ^ 2) := by
    have h1_sub : 1 - 1 / (k : ℝ) ≤ Real.exp (-(1 / (k : ℝ))) := by
      have := Real.add_one_le_exp (-(1 / (k : ℝ)))
      linarith only [this]
    have h1_nn : 0 ≤ 1 - 1 / (k : ℝ) := by
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      rw [sub_nonneg, div_le_one hk_pos]; exact_mod_cast (by omega : 1 ≤ k)
    have hpow_le : (1 - 1 / (k : ℝ)) ^ l ≤ 1 / 54 := by
      calc
        (1 - 1 / (k : ℝ)) ^ l ≤ (Real.exp (-(1 / (k : ℝ)))) ^ l := pow_le_pow_left₀ h1_nn h1_sub l
        _ = Real.exp (-4) := by
              rw [← Real.exp_nat_mul]
              congr 1
              have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
              dsimp only [l]; push_cast; field_simp [hk_ne]
        _ ≤ 1 / 54 := exp_neg_four_le
    have hkk_le : (k : ℝ) * ((k : ℝ) + 1) ≤ (667 : ℝ) / 100 * L ^ 2 := by
      have hk9 : (9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge9
      have h1 : (k : ℝ) * ((k : ℝ) + 1) ≤ (10 : ℝ) / 9 * (k : ℝ) ^ 2 := by nlinarith only [hk9]
      have h2 : (k : ℝ) ^ 2 ≤ ((245 : ℝ) / 100 * L) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le_L 2
      have h3 : (10 : ℝ) / 9 * ((245 : ℝ) / 100) ^ 2 ≤ (667 : ℝ) / 100 := by norm_num
      rw [mul_pow] at h2
      have hL2 : 0 ≤ L ^ 2 := by positivity
      nlinarith only [h1, h2, h3, hL2]
    have hexp_le : (1 / 4) * ((k : ℝ) * ((k : ℝ) + 1) * (1 - 1 / (k : ℝ)) ^ l) ≤
        (31 : ℝ) / 1000 * L ^ 2 := by
      have h1 : (k : ℝ) * ((k : ℝ) + 1) * (1 - 1 / (k : ℝ)) ^ l ≤
          ((667 : ℝ) / 100 * L ^ 2) * (1 / 54) :=
        mul_le_mul hkk_le hpow_le (pow_nonneg h1_nn l) (by positivity)
      have hL2 : 0 ≤ L ^ 2 := by positivity
      linarith only [h1, hL2]
    have htail_nn : 0 ≤ (k : ℝ) * ((k : ℝ) + 1) * (1 - 1 / (k : ℝ)) ^ l :=
      mul_nonneg (by positivity) (pow_nonneg h1_nn l)
    calc
      (V : ℝ) ^ (((k * (k + 1) : ℝ)) * (1 - 1 / (k : ℝ)) ^ l)
          ≤ (X ^ ((1 : ℝ) / 4)) ^ (((k * (k + 1) : ℝ)) * (1 - 1 / (k : ℝ)) ^ l) :=
            Real.rpow_le_rpow hV_pos.le hV_le htail_nn
      _ = X ^ ((1 / 4) * (((k * (k + 1) : ℝ)) * (1 - 1 / (k : ℝ)) ^ l)) := by
            rw [← Real.rpow_mul hX_pos.le]
      _ ≤ X ^ ((31 : ℝ) / 1000 * L ^ 2) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hX]) hexp_le
  have hP_le_exp := bilinear_weyl_log_prefactor_le hX_pos hlogF_pos hL_ge4 hW
    hlogF_eq hlogX_eq hk_ge_L hk_le_L hk_ge9 rfl rfl
  -- Assemble the (4 * s^2)-th power inequality and take roots
  have h4s2_pow :
      ‖bilinearWeylSum V k β‖ ^ (4 * s ^ 2) ≤
        (Real.exp 10 * (V : ℝ) ^ 2 * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W)) ^ (4 * s ^ 2) := by
    have hB_nn : 0 ≤ vmvConst s k := le_trans zero_le_one (vmvConst_ge_one hk_ge2 hs_ge1)
    have hJ2 :
        (J s k V : ℝ) ^ 2 ≤
          ((vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3)) ^ 2 *
            ((V : ℝ) ^ ((2 * s : ℝ) - vmvDelta k l)) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hmvt 2
    have hX_comb :
        X ^ ((31 : ℝ) / 1000 * L ^ 2) * X ^ (-((14 : ℝ) / 100 * L ^ 2)) =
          X ^ (-((109 : ℝ) / 1000 * L ^ 2)) := by
      rw [← Real.rpow_add hX_pos]; congr 1; ring
    have hrhs_rew :
        (Real.exp 10 * (V : ℝ) ^ 2 * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W)) ^ (4 * s ^ 2) =
          (V : ℝ) ^ (8 * s ^ 2) *
            Real.exp ((4 * (s : ℝ) ^ 2) * (10 - (2 : ℝ) ^ (-18 : ℤ) * W)) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      have hexp_mul :
          Real.exp ((4 * s ^ 2 : ℕ) * 10) *
              Real.exp ((4 * s ^ 2 : ℕ) * (-(2 : ℝ) ^ (-18 : ℤ) * W)) =
            Real.exp ((4 * (s : ℝ) ^ 2) * (10 - (2 : ℝ) ^ (-18 : ℤ) * W)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have h2_4 : 2 * (4 * s ^ 2) = 8 * s ^ 2 := by ring
      rw [h2_4, mul_right_comm, hexp_mul]
      ring
    rw [hrhs_rew]
    calc
      ‖bilinearWeylSum V k β‖ ^ (4 * s ^ 2)
          ≤ (V : ℝ) ^ (8 * s ^ 2 - 4 * s) * (J s k V : ℝ) ^ 2 *
              ∏ r : Fin k,
                ∑ u ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
                  ‖∑ h ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
                    eChar (β r * (u : ℝ) * (h : ℝ))‖ := hdh
      _ ≤ (V : ℝ) ^ (8 * s ^ 2 - 4 * s) *
            (((vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3)) ^ 2 *
              ((V : ℝ) ^ ((2 * s : ℝ) - vmvDelta k l)) ^ 2) *
            ((270 * Real.log F * (s : ℝ) ^ 2) ^ k * (8 : ℝ) ^ (k * (k + 1) / 2) *
              (V : ℝ) ^ (k * (k + 1)) * X ^ (-((14 : ℝ) / 100 * L ^ 2))) := by
            have hprod_nn :
                0 ≤ ∏ r : Fin k,
                  ∑ u ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
                    ‖∑ h ∈ Finset.Icc (-(s * V ^ (r.val + 1) : ℤ)) (s * V ^ (r.val + 1) : ℤ),
                      eChar (β r * (u : ℝ) * (h : ℝ))‖ :=
              Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
            gcongr
      _ = ((V : ℝ) ^ (8 * s ^ 2 - 4 * s) * ((V : ℝ) ^ ((2 * s : ℝ) - vmvDelta k l)) ^ 2 *
              (V : ℝ) ^ (k * (k + 1))) *
            (((vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3)) ^ 2 *
              (270 * Real.log F * (s : ℝ) ^ 2) ^ k * (8 : ℝ) ^ (k * (k + 1) / 2) *
              X ^ (-((14 : ℝ) / 100 * L ^ 2))) := by ring
      _ = (V : ℝ) ^ (8 * s ^ 2) *
            (V : ℝ) ^ (((k * (k + 1) : ℝ)) * (1 - 1 / (k : ℝ)) ^ l) *
            (((vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3)) ^ 2 *
              (270 * Real.log F * (s : ℝ) ^ 2) ^ k * (8 : ℝ) ^ (k * (k + 1) / 2) *
              X ^ (-((14 : ℝ) / 100 * L ^ 2))) := by rw [hV_delta]
      _ ≤ (V : ℝ) ^ (8 * s ^ 2) *
            X ^ ((31 : ℝ) / 1000 * L ^ 2) *
            (((vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3)) ^ 2 *
              (270 * Real.log F * (s : ℝ) ^ 2) ^ k * (8 : ℝ) ^ (k * (k + 1) / 2) *
              X ^ (-((14 : ℝ) / 100 * L ^ 2))) := by gcongr
      _ = (V : ℝ) ^ (8 * s ^ 2) *
            (((vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3)) ^ 2 *
              (270 * Real.log F * (s : ℝ) ^ 2) ^ k * (8 : ℝ) ^ (k * (k + 1) / 2) *
              (X ^ ((31 : ℝ) / 1000 * L ^ 2) * X ^ (-((14 : ℝ) / 100 * L ^ 2)))) := by ring
      _ = (V : ℝ) ^ (8 * s ^ 2) *
            (((vmvConst s k) ^ l * (k : ℝ) ^ (k ^ 3)) ^ 2 *
              (270 * Real.log F * (s : ℝ) ^ 2) ^ k * (8 : ℝ) ^ (k * (k + 1) / 2) *
              X ^ (-((109 : ℝ) / 1000 * L ^ 2))) := by rw [hX_comb]
      _ ≤ (V : ℝ) ^ (8 * s ^ 2) *
            Real.exp ((4 * (s : ℝ) ^ 2) * (10 - (2 : ℝ) ^ (-18 : ℤ) * W)) := by gcongr
  exact le_of_pow_le_pow_left₀ (by positivity) (by positivity) h4s2_pow

/-! ## Section 5: Taylor Approximation, Bilinear Shift, and Main Theorem -/

/-- Taylor polynomial approximation on an interior subinterval `[n, n + q] ⊂ (a, b)`:
`‖eChar (f (n + q)) - eChar (f n) * eChar (∑_{r=1}^k (f^(r)(n)/r!) q^r)‖ ≤ 2π X^(-1/2)`. -/
lemma taylor_eChar_approx {X F α a b : ℝ} {f : ℝ → ℝ}
    (hX : 2 ≤ X) (hF : X ^ (4 : ℕ) ≤ F) (hα : 1 ≤ α)
    (hXa : X ≤ a)
    (hα_small : Real.log α * (Real.log F) ^ 2 / (Real.log X) ^ 3 < (10 : ℝ) ^ (-3 : ℤ))
    {k : ℕ} (hk_def : k = ⌈(22 : ℝ) / 10 * (Real.log F / Real.log X)⌉₊)
    (hderiv : ∀ r : ℕ, 1 ≤ r → r ≤ 10 * ⌈Real.log F / Real.log X⌉₊ + 1 →
      ∀ t ∈ Set.Icc a b,
        α ^ (-(r ^ 3 : ℤ)) * F ≤ (t ^ r / (r.factorial : ℝ)) * |iteratedDeriv r f t| ∧
        (t ^ r / (r.factorial : ℝ)) * |iteratedDeriv r f t| ≤ α ^ (r ^ 3 : ℕ) * F)
    (hf : ContDiffOn ℝ (10 * ⌈Real.log F / Real.log X⌉₊ + 1) f (Set.Icc a b))
    {n q : ℕ} (hn_gt : a < (n : ℝ)) (hnq_lt : ((n + q : ℕ) : ℝ) < b)
    (hq1 : 1 ≤ q) (hq_le : (q : ℝ) ≤ X ^ ((1 : ℝ) / 2)) :
    ‖eChar (f ((n + q : ℕ) : ℝ)) -
        eChar (f (n : ℝ)) *
          eChar (∑ r : Fin k,
            (iteratedDeriv (r.val + 1) f (n : ℝ) / ((r.val + 1).factorial : ℝ)) *
              (q : ℝ) ^ (r.val + 1))‖ ≤
      2 * Real.pi * X ^ (-(1 : ℝ) / 2) := by
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hF_pos : 0 < F := lt_of_lt_of_le (by positivity) hF
  set L : ℝ := Real.log F / Real.log X
  have hL_ge4 : 4 ≤ L := by
    dsimp only [L]
    rw [le_div_iff₀ hlogX_pos]
    have hlogF : Real.log (X ^ (4 : ℕ)) ≤ Real.log F := Real.log_le_log (by positivity) hF
    rw [Real.log_pow] at hlogF; push_cast at hlogF; linarith
  have hlogF_eq : Real.log F = L * Real.log X := by
    dsimp only [L]; field_simp [hlogX_pos.ne']
  have hlogα_nn : 0 ≤ Real.log α := Real.log_nonneg hα
  have hlogα_lt : Real.log α < (1 : ℝ) / 1000 * (Real.log X / L ^ 2) := by
    have h1 : (10 : ℝ) ^ (-3 : ℤ) = 1 / 1000 := by norm_num
    rw [h1] at hα_small
    have hrew : Real.log α * (Real.log F) ^ 2 / (Real.log X) ^ 3 =
        Real.log α / (Real.log X / L ^ 2) := by
      rw [hlogF_eq]; field_simp [hlogX_pos.ne']
    rw [hrew, div_lt_iff₀ (by positivity)] at hα_small
    linarith
  have hk_ge : (22 : ℝ) / 10 * L ≤ (k : ℝ) := hk_def ▸ Nat.le_ceil _
  have hk_lt : (k : ℝ) < (22 : ℝ) / 10 * L + 1 := hk_def ▸ Nat.ceil_lt_add_one (by linarith)
  have hk_le_R : k + 1 ≤ 10 * ⌈L⌉₊ + 1 := by
    have h1 : (k : ℝ) ≤ 10 * L := by linarith
    have h2 : (k : ℝ) ≤ (10 * ⌈L⌉₊ : ℕ) := by
      push_cast; linarith [Nat.le_ceil L]
    have h3 : k ≤ 10 * ⌈L⌉₊ := by exact_mod_cast h2
    omega
  have hlt_nq : (n : ℝ) < ((n + q : ℕ) : ℝ) := by
    push_cast; linarith [(by exact_mod_cast hq1 : (1 : ℝ) ≤ q)]
  have huIcc_sub : Set.uIcc (n : ℝ) ((n + q : ℕ) : ℝ) ⊆ Set.Icc a b := by
    rw [Set.uIcc_of_le hlt_nq.le]
    intro t ht
    exact ⟨le_trans hn_gt.le ht.1, le_trans ht.2 hnq_lt.le⟩
  have hf_sub : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f (Set.uIcc (n : ℝ) ((n + q : ℕ) : ℝ)) := by
    have hle : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ ((10 * ⌈L⌉₊ + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast hk_le_R
    have hf' : ContDiffOn ℝ ((10 * ⌈L⌉₊ + 1 : ℕ) : WithTop ℕ∞) f (Set.Icc a b) := by
      simpa using hf
    exact (hf'.of_le hle).mono huIcc_sub
  obtain ⟨ξ, hξ_uIoo, hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (f := f) (n := k) hlt_nq.ne hf_sub
  -- Identify taylorWithinEval with f n + ∑_{r=1}^k (f^(r)(n)/r!) q^r
  have hIcc_nhds : Set.Icc a b ∈ nhds (n : ℝ) :=
    Icc_mem_nhds hn_gt (lt_trans hlt_nq hnq_lt)
  have hf_at : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f (n : ℝ) := by
    have hle : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ ((10 * ⌈L⌉₊ + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast hk_le_R
    have hf' : ContDiffOn ℝ ((10 * ⌈L⌉₊ + 1 : ℕ) : WithTop ℕ∞) f (Set.Icc a b) := by
      simpa using hf
    exact (hf'.of_le hle).contDiffAt hIcc_nhds
  have htaylor_eq :
      taylorWithinEval f k (Set.uIcc (n : ℝ) ((n + q : ℕ) : ℝ)) (n : ℝ) ((n + q : ℕ) : ℝ) =
        f (n : ℝ) + ∑ r : Fin k,
          (iteratedDeriv (r.val + 1) f (n : ℝ) / ((r.val + 1).factorial : ℝ)) *
            (q : ℝ) ^ (r.val + 1) := by
    rw [taylor_within_apply]
    have hterm : ∀ j ∈ Finset.range (k + 1),
        (((j.factorial : ℝ)⁻¹ * (((n + q : ℕ) : ℝ) - (n : ℝ)) ^ j) •
            iteratedDerivWithin j f (Set.uIcc (n : ℝ) ((n + q : ℕ) : ℝ)) (n : ℝ)) =
          (iteratedDeriv j f (n : ℝ) / (j.factorial : ℝ)) * (q : ℝ) ^ j := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hderiv_eq :
          iteratedDerivWithin j f (Set.uIcc (n : ℝ) ((n + q : ℕ) : ℝ)) (n : ℝ) =
            iteratedDeriv j f (n : ℝ) :=
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hlt_nq.ne)
          (hf_at.of_le (by exact_mod_cast (by omega : j ≤ k + 1))) Set.left_mem_uIcc
      rw [hderiv_eq, smul_eq_mul]
      have hsub : ((n + q : ℕ) : ℝ) - (n : ℝ) = (q : ℝ) := by push_cast; ring
      rw [hsub]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ']
    simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    exact (Fin.sum_univ_eq_sum_range (fun j =>
      iteratedDeriv (j + 1) f (n : ℝ) / ((j + 1).factorial : ℝ) * (q : ℝ) ^ (j + 1)) k).symm
  -- Bound the Lagrange remainder
  have hξ_Icc : ξ ∈ Set.Icc a b := by
    rw [Set.uIoo_of_le hlt_nq.le] at hξ_uIoo
    exact ⟨le_trans hn_gt.le hξ_uIoo.1.le, le_trans hξ_uIoo.2.le hnq_lt.le⟩
  have hξ_ge_X : X ≤ ξ := le_trans hXa hξ_Icc.1
  have hξ_pos : 0 < ξ := lt_of_lt_of_le hX_pos hξ_ge_X
  have hderiv_k1 := (hderiv (k + 1) (Nat.succ_pos k) hk_le_R ξ hξ_Icc).2
  have hrem_abs : |f ((n + q : ℕ) : ℝ) -
      (f (n : ℝ) + ∑ r : Fin k,
        (iteratedDeriv (r.val + 1) f (n : ℝ) / ((r.val + 1).factorial : ℝ)) *
          (q : ℝ) ^ (r.val + 1))| ≤ X ^ (-(1 : ℝ) / 2) := by
    rw [← htaylor_eq, hrem]
    have hsub : ((n + q : ℕ) : ℝ) - (n : ℝ) = (q : ℝ) := by push_cast; ring
    rw [hsub, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((k + 1).factorial : ℝ)),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ (k + 1))]
    have hfk1 : |iteratedDeriv (k + 1) f ξ| / ((k + 1).factorial : ℝ) ≤
        α ^ ((k + 1) ^ 3 : ℕ) * F / X ^ (k + 1) := by
      have h1 : |iteratedDeriv (k + 1) f ξ| / ((k + 1).factorial : ℝ) ≤
          α ^ ((k + 1) ^ 3 : ℕ) * F / ξ ^ (k + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h2 : (ξ ^ (k + 1) / ((k + 1).factorial : ℝ)) * |iteratedDeriv (k + 1) f ξ| ≤
            α ^ ((k + 1) ^ 3 : ℕ) * F := hderiv_k1
        have hfact_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := by positivity
        have h3 := mul_le_mul_of_nonneg_right h2 hfact_pos.le
        have hrew : (ξ ^ (k + 1) / ((k + 1).factorial : ℝ)) * |iteratedDeriv (k + 1) f ξ| *
            ((k + 1).factorial : ℝ) = |iteratedDeriv (k + 1) f ξ| * ξ ^ (k + 1) := by
          field_simp [hfact_pos.ne']
        linarith
      exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hX_pos.le hξ_ge_X _))
    have hq_pow : (q : ℝ) ^ (k + 1) ≤ X ^ (((k + 1 : ℕ) : ℝ) / 2) := by
      calc
        (q : ℝ) ^ (k + 1) ≤ (X ^ ((1 : ℝ) / 2)) ^ (k + 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hq_le _
        _ = X ^ (((k + 1 : ℕ) : ℝ) / 2) := by
          rw [← Real.rpow_natCast (X ^ ((1 : ℝ) / 2)) (k + 1), ← Real.rpow_mul hX_pos.le]
          congr 1; ring
    have hα_k1 : α ^ ((k + 1) ^ 3 : ℕ) ≤ X ^ ((2 : ℝ) / 100 * L) := by
      have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (27 : ℝ) / 10 * L := by push_cast; linarith
      have hk1_3 : ((k + 1 : ℕ) : ℝ) ^ 3 ≤ 20 * L ^ 3 := by
        have h1 : ((k + 1 : ℕ) : ℝ) ^ 3 ≤ ((27 : ℝ) / 10 * L) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hk1_le 3
        have h2 : ((27 : ℝ) / 10) ^ 3 ≤ (20 : ℝ) := by norm_num
        rw [mul_pow] at h1
        have hL3 : 0 ≤ L ^ 3 := by positivity
        nlinarith
      rw [← Real.exp_log (pow_pos (by linarith) _), Real.log_pow, Real.rpow_def_of_pos hX_pos]
      apply Real.exp_le_exp.mpr
      have hmul : ((k + 1 : ℕ) : ℝ) ^ 3 * Real.log α ≤
          (20 * L ^ 3) * ((1 : ℝ) / 1000 * (Real.log X / L ^ 2)) :=
        mul_le_mul hk1_3 hlogα_lt.le hlogα_nn (by positivity)
      have hsimpl : (20 * L ^ 3) * ((1 : ℝ) / 1000 * (Real.log X / L ^ 2)) =
          Real.log X * ((2 : ℝ) / 100 * L) := by field_simp; ring
      push_cast at hmul ⊢
      linarith
    have hF_eq : F = X ^ L := by
      rw [Real.rpow_def_of_pos hX_pos, mul_comm, ← hlogF_eq, Real.exp_log hF_pos]
    have hexp_le : (2 : ℝ) / 100 * L + L - ((k + 1 : ℕ) : ℝ) / 2 ≤ -(1 : ℝ) / 2 := by
      push_cast; linarith
    calc
      |iteratedDeriv (k + 1) f ξ| * (q : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)
          = (|iteratedDeriv (k + 1) f ξ| / ((k + 1).factorial : ℝ)) * (q : ℝ) ^ (k + 1) := by ring
      _ ≤ (α ^ ((k + 1) ^ 3 : ℕ) * F / X ^ (k + 1)) * X ^ (((k + 1 : ℕ) : ℝ) / 2) := by gcongr
      _ ≤ (X ^ ((2 : ℝ) / 100 * L) * X ^ L / X ^ ((k + 1 : ℕ) : ℝ)) *
            X ^ (((k + 1 : ℕ) : ℝ) / 2) := by
            rw [hF_eq, Real.rpow_natCast]; gcongr
      _ = X ^ ((2 : ℝ) / 100 * L + L - ((k + 1 : ℕ) : ℝ) / 2) := by
            rw [← Real.rpow_add hX_pos, ← Real.rpow_sub hX_pos, ← Real.rpow_add hX_pos]
            congr 1; ring
      _ ≤ X ^ (-(1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
  rw [← eChar_add]
  exact (norm_eChar_sub_le _ _).trans (mul_le_mul_of_nonneg_left hrem_abs (by positivity))

/-- Long-interval core of Vinogradov's exponential sum estimate (`2 < W` and
`⌈a⌉₊ + Q + 2 < ⌊b⌋₊`): bilinear shift, Taylor approximation, and fixed-`n` Weyl bound. -/
private lemma vinogradov_exp_sum_long_interval {X F α a b : ℝ} {f : ℝ → ℝ}
    (hX : 2 ≤ X) (hF : X ^ (4 : ℕ) ≤ F) (hα : 1 ≤ α)
    (hXa : X ≤ a) (hab : a ≤ b) (hb2X : b ≤ 2 * X)
    (hderiv : ∀ r : ℕ, 1 ≤ r → r ≤ 10 * ⌈Real.log F / Real.log X⌉₊ + 1 →
      ∀ t ∈ Set.Icc a b,
        α ^ (-(r ^ 3 : ℤ)) * F ≤ (t ^ r / (r.factorial : ℝ)) * |iteratedDeriv r f t| ∧
        (t ^ r / (r.factorial : ℝ)) * |iteratedDeriv r f t| ≤ α ^ (r ^ 3 : ℕ) * F)
    (hf : ContDiffOn ℝ (10 * ⌈Real.log F / Real.log X⌉₊ + 1) f (Set.Icc a b))
    (hα_small : Real.log α * (Real.log F) ^ 2 / (Real.log X) ^ 3 < (10 : ℝ) ^ (-3 : ℤ))
    (hW_gt2 : 2 < (Real.log X) ^ 3 / (Real.log F) ^ 2)
    (hXhalf_le : X ^ ((1 : ℝ) / 2) ≤
      X * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * ((Real.log X) ^ 3 / (Real.log F) ^ 2)))
    (hshort : ⌈a⌉₊ + (⌊X ^ ((1 : ℝ) / 4)⌋₊) ^ 2 + 2 < ⌊b⌋₊) :
    ‖∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, eChar (f (n : ℝ))‖ ≤
      (Real.exp 10 + 10) * α * X *
        Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * ((Real.log X) ^ 3 / (Real.log F) ^ 2)) := by
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hF_pos : 0 < F := lt_of_lt_of_le (by positivity) hF
  set L : ℝ := Real.log F / Real.log X
  set W : ℝ := (Real.log X) ^ 3 / (Real.log F) ^ 2
  have hL_ge4 : 4 ≤ L := by
    dsimp only [L]
    rw [le_div_iff₀ hlogX_pos]
    have hlogF : Real.log (X ^ (4 : ℕ)) ≤ Real.log F := Real.log_le_log (by positivity) hF
    rw [Real.log_pow] at hlogF; push_cast at hlogF; linarith
  have hlogF_eq : Real.log F = L * Real.log X := by
    dsimp only [L]; field_simp [hlogX_pos.ne']
  have hW_eq : W = Real.log X / L ^ 2 := by
    dsimp only [W]; rw [hlogF_eq]; field_simp [hlogX_pos.ne']
  set k := ⌈(22 : ℝ) / 10 * L⌉₊
  set V := ⌊X ^ ((1 : ℝ) / 4)⌋₊
  set Q := V ^ 2
  have hV_le : (V : ℝ) ≤ X ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
  have hQ_le : (Q : ℝ) ≤ X ^ ((1 : ℝ) / 2) := by
    calc
      (Q : ℝ) = (V : ℝ) ^ 2 := by dsimp only [Q]; push_cast; rfl
      _ ≤ (X ^ ((1 : ℝ) / 4)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hV_le 2
      _ = X ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_natCast (X ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hX_pos.le]
            congr 1; norm_num
  have hlogX_ge32 : 32 ≤ Real.log X := by
    have : Real.log X = W * L ^ 2 := by rw [hW_eq]; field_simp
    nlinarith
  have hV_ge1 : 1 ≤ V := by
    apply Nat.le_floor
    push_cast
    rw [Real.rpow_def_of_pos hX_pos]
    have := Real.add_one_le_exp (Real.log X * (1 / 4))
    linarith
  have hQ_pos : (0 : ℝ) < Q := by dsimp only [Q]; positivity
  set I_full := Finset.Icc ⌈a⌉₊ ⌊b⌋₊
  set I_int := Finset.Icc (⌈a⌉₊ + 1) (⌊b⌋₊ - Q - 1)
  have hIint_card_le_X : (I_int.card : ℝ) ≤ X := by
    dsimp only [I_int]
    rw [Nat.card_Icc]
    have hceil : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
    have hfloor : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le (by linarith)
    have hsub : ((⌊b⌋₊ - Q - 1 + 1 - (⌈a⌉₊ + 1) : ℕ) : ℝ) ≤ (⌊b⌋₊ : ℝ) - (⌈a⌉₊ : ℝ) := by
      have : ⌊b⌋₊ - Q - 1 + 1 - (⌈a⌉₊ + 1) ≤ ⌊b⌋₊ - ⌈a⌉₊ := by omega
      have h2 : ((⌊b⌋₊ - ⌈a⌉₊ : ℕ) : ℝ) = (⌊b⌋₊ : ℝ) - (⌈a⌉₊ : ℝ) := Nat.cast_sub (by omega)
      exact le_trans (by exact_mod_cast this) h2.le
    linarith
  -- For every q ∈ Icc 1 Q, shifting S_full to ∑ n ∈ I_int, eChar (f (n + q)) has error ≤ Q + 2
  have hshift_err : ∀ q : ℕ, 1 ≤ q → q ≤ Q →
      ‖(∑ n ∈ I_full, eChar (f (n : ℝ))) -
          ∑ n ∈ I_int, eChar (f ((n + q : ℕ) : ℝ))‖ ≤ (Q : ℝ) + 2 := by
    intro q hq1 hqQ
    let J_q := I_int.image (fun n => n + q)
    have hJq_sub : J_q ⊆ I_full := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
      rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsum_Jq : ∑ n ∈ I_int, eChar (f ((n + q : ℕ) : ℝ)) =
        ∑ m ∈ J_q, eChar (f (m : ℝ)) := by
      rw [Finset.sum_image (fun n₁ _ n₂ _ h => by omega)]
    rw [hsum_Jq, ← Finset.sum_sdiff hJq_sub, add_sub_cancel_right]
    calc
      ‖∑ m ∈ I_full \ J_q, eChar (f (m : ℝ))‖
          ≤ ∑ m ∈ I_full \ J_q, ‖eChar (f (m : ℝ))‖ := norm_sum_le _ _
      _ = ((I_full \ J_q).card : ℝ) := by simp [norm_eChar]
      _ ≤ (Q : ℝ) + 2 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hJq_sub,
              Finset.card_image_of_injective _ (fun _ _ h => by omega)]
            have hc1 : I_full.card = ⌊b⌋₊ + 1 - ⌈a⌉₊ := Nat.card_Icc _ _
            have hc2 : I_int.card = (⌊b⌋₊ - Q - 1) + 1 - (⌈a⌉₊ + 1) := Nat.card_Icc _ _
            have hdiff : I_full.card - I_int.card = Q + 2 := by rw [hc1, hc2]; omega
            rw [hdiff]; push_cast; linarith
  let β_of : ℕ → Fin k → ℝ := fun n r =>
    iteratedDeriv (r.val + 1) f (n : ℝ) / ((r.val + 1).factorial : ℝ)
  have hpair_err : ∀ x ∈ Finset.Icc 1 V, ∀ y ∈ Finset.Icc 1 V,
      ‖(∑ n ∈ I_full, eChar (f (n : ℝ))) -
          ∑ n ∈ I_int, eChar (f (n : ℝ)) *
            eChar (∑ r : Fin k, β_of n r * ((x : ℝ) * (y : ℝ)) ^ (r.val + 1))‖ ≤
        (Q : ℝ) + 2 + 2 * Real.pi * X ^ ((1 : ℝ) / 2) := by
    intro x hx y hy
    have hx' := Finset.mem_Icc.mp hx
    have hy' := Finset.mem_Icc.mp hy
    set q : ℕ := x * y
    have hq1 : 1 ≤ q := Nat.mul_pos hx'.1 hy'.1
    have hqQ : q ≤ Q := by
      dsimp only [q, Q]; rw [sq]; exact Nat.mul_le_mul hx'.2 hy'.2
    have hq_le : (q : ℝ) ≤ X ^ ((1 : ℝ) / 2) := le_trans (by exact_mod_cast hqQ) hQ_le
    have h1 := hshift_err q hq1 hqQ
    have h2 :
        ‖(∑ n ∈ I_int, eChar (f ((n + q : ℕ) : ℝ))) -
            ∑ n ∈ I_int, eChar (f (n : ℝ)) *
              eChar (∑ r : Fin k, β_of n r * ((x : ℝ) * (y : ℝ)) ^ (r.val + 1))‖ ≤
          2 * Real.pi * X ^ ((1 : ℝ) / 2) := by
      rw [← Finset.sum_sub_distrib]
      calc
        ‖∑ n ∈ I_int, (eChar (f ((n + q : ℕ) : ℝ)) -
            eChar (f (n : ℝ)) *
              eChar (∑ r : Fin k, β_of n r * ((x : ℝ) * (y : ℝ)) ^ (r.val + 1)))‖
            ≤ ∑ n ∈ I_int, ‖eChar (f ((n + q : ℕ) : ℝ)) -
                eChar (f (n : ℝ)) *
                  eChar (∑ r : Fin k, β_of n r * ((x : ℝ) * (y : ℝ)) ^ (r.val + 1))‖ :=
              norm_sum_le _ _
        _ ≤ ∑ _n ∈ I_int, (2 * Real.pi * X ^ (-(1 : ℝ) / 2)) := by
              refine Finset.sum_le_sum fun n hn => ?_
              rcases Finset.mem_Icc.mp hn with ⟨hn1, hn2⟩
              have hn_gt : a < (n : ℝ) := by
                have hceil : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
                have hle : ((⌈a⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
                push_cast at hle; linarith
              have hnq_lt : ((n + q : ℕ) : ℝ) < b := by
                have hfloor : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le (by linarith)
                have hlt : n + q < ⌊b⌋₊ := by omega
                exact lt_of_lt_of_le (by exact_mod_cast hlt) hfloor
              have hq_cast : (q : ℝ) = (x : ℝ) * (y : ℝ) := by dsimp only [q]; push_cast; rfl
              simpa [β_of, hq_cast] using
                taylor_eChar_approx hX hF hα hXa hα_small rfl hderiv hf hn_gt hnq_lt hq1 hq_le
        _ = (I_int.card : ℝ) * (2 * Real.pi * X ^ (-(1 : ℝ) / 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ X * (2 * Real.pi * X ^ (-(1 : ℝ) / 2)) := by gcongr
        _ = 2 * Real.pi * X ^ ((1 : ℝ) / 2) := by
              have hX_mul : X * X ^ (-(1 : ℝ) / 2) = X ^ ((1 : ℝ) / 2) := by
                conv_lhs => arg 1; rw [← Real.rpow_one X]
                rw [← Real.rpow_add hX_pos]; congr 1; norm_num
              calc
                X * (2 * Real.pi * X ^ (-(1 : ℝ) / 2))
                    = 2 * Real.pi * (X * X ^ (-(1 : ℝ) / 2)) := by ring
                _ = 2 * Real.pi * X ^ ((1 : ℝ) / 2) := by rw [hX_mul]
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (∑ n ∈ I_full, eChar (f (n : ℝ)))
      (∑ n ∈ I_int, eChar (f ((n + q : ℕ) : ℝ)))
      (∑ n ∈ I_int, eChar (f (n : ℝ)) *
        eChar (∑ r : Fin k, β_of n r * ((x : ℝ) * (y : ℝ)) ^ (r.val + 1)))
    linarith
  -- Average over (x, y) ∈ Icc 1 V × Icc 1 V
  have havg :
      (Q : ℝ) * ‖∑ n ∈ I_full, eChar (f (n : ℝ))‖ ≤
        (Q : ℝ) * ((Q : ℝ) + 2 + 2 * Real.pi * X ^ ((1 : ℝ) / 2)) +
          ∑ n ∈ I_int, ‖bilinearWeylSum V k (β_of n)‖ := by
    set S_full : ℂ := ∑ n ∈ I_full, eChar (f (n : ℝ))
    set B_sum : ℂ := ∑ x ∈ Finset.Icc 1 V, ∑ y ∈ Finset.Icc 1 V,
      ∑ n ∈ I_int, eChar (f (n : ℝ)) *
        eChar (∑ r : Fin k, β_of n r * ((x : ℝ) * (y : ℝ)) ^ (r.val + 1))
    have hQS :
        ((Q : ℝ) : ℂ) * S_full =
          ∑ _x ∈ Finset.Icc 1 V, ∑ _y ∈ Finset.Icc 1 V, S_full := by
      simp [Q, sq, mul_assoc]
    have hdiff_le : ‖((Q : ℝ) : ℂ) * S_full - B_sum‖ ≤
        (Q : ℝ) * ((Q : ℝ) + 2 + 2 * Real.pi * X ^ ((1 : ℝ) / 2)) := by
      rw [hQS]
      dsimp only [B_sum]
      simp_rw [← Finset.sum_sub_distrib]
      calc
        ‖∑ x ∈ Finset.Icc 1 V, ∑ y ∈ Finset.Icc 1 V,
            (S_full - ∑ n ∈ I_int, eChar (f (n : ℝ)) *
              eChar (∑ r : Fin k, β_of n r * ((x : ℝ) * (y : ℝ)) ^ (r.val + 1)))‖
            ≤ ∑ x ∈ Finset.Icc 1 V, ∑ y ∈ Finset.Icc 1 V,
                ‖S_full - ∑ n ∈ I_int, eChar (f (n : ℝ)) *
                  eChar (∑ r : Fin k, β_of n r * ((x : ℝ) * (y : ℝ)) ^ (r.val + 1))‖ := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => norm_sum_le _ _)
        _ ≤ ∑ _x ∈ Finset.Icc 1 V, ∑ _y ∈ Finset.Icc 1 V,
              ((Q : ℝ) + 2 + 2 * Real.pi * X ^ ((1 : ℝ) / 2)) :=
              Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hpair_err x hx y hy
        _ = (Q : ℝ) * ((Q : ℝ) + 2 + 2 * Real.pi * X ^ ((1 : ℝ) / 2)) := by
              simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Q, sq]
              push_cast; ring
    have hB_le : ‖B_sum‖ ≤ ∑ n ∈ I_int, ‖bilinearWeylSum V k (β_of n)‖ := by
      have hB_eq : B_sum = ∑ n ∈ I_int, eChar (f (n : ℝ)) * bilinearWeylSum V k (β_of n) := by
        dsimp only [B_sum, bilinearWeylSum]
        rw [Finset.sum_comm]
        have h1 :
            (∑ y ∈ Finset.Icc 1 V, ∑ x ∈ Finset.Icc 1 V,
                ∑ n ∈ I_int, eChar (f (n : ℝ)) *
                  eChar (∑ r : Fin k, β_of n r * ((x : ℝ) * (y : ℝ)) ^ (r.val + 1))) =
              ∑ y ∈ Finset.Icc 1 V, ∑ n ∈ I_int, ∑ x ∈ Finset.Icc 1 V,
                eChar (f (n : ℝ)) *
                  eChar (∑ r : Fin k, β_of n r * ((x : ℝ) * (y : ℝ)) ^ (r.val + 1)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      rw [hB_eq]
      calc
        ‖∑ n ∈ I_int, eChar (f (n : ℝ)) * bilinearWeylSum V k (β_of n)‖
            ≤ ∑ n ∈ I_int, ‖eChar (f (n : ℝ)) * bilinearWeylSum V k (β_of n)‖ :=
              norm_sum_le _ _
        _ = ∑ n ∈ I_int, ‖bilinearWeylSum V k (β_of n)‖ := by
              refine Finset.sum_congr rfl fun n _ => by rw [norm_mul, norm_eChar, one_mul]
    have htri : ‖((Q : ℝ) : ℂ) * S_full‖ ≤ ‖((Q : ℝ) : ℂ) * S_full - B_sum‖ + ‖B_sum‖ := by
      simpa [sub_add_cancel] using norm_add_le (((Q : ℝ) : ℂ) * S_full - B_sum) B_sum
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hQ_pos.le] at htri
    linarith
  -- Apply bilinear_weyl_sum_bound to each n ∈ I_int
  have hbilin_each : ∀ n ∈ I_int,
      ‖bilinearWeylSum V k (β_of n)‖ ≤
        Real.exp 10 * (Q : ℝ) * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W) := by
    intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hn2⟩
    have hn_Icc : (n : ℝ) ∈ Set.Icc a b := by
      have hceil : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
      have hfloor : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le (by linarith)
      have h1 : (⌈a⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : ⌈a⌉₊ ≤ n)
      have h2 : (n : ℝ) ≤ (⌊b⌋₊ : ℝ) := by exact_mod_cast (by omega : n ≤ ⌊b⌋₊)
      exact ⟨le_trans hceil h1, le_trans h2 hfloor⟩
    have hn_ge_X : X ≤ (n : ℝ) := le_trans hXa hn_Icc.1
    have hn_le_2X : (n : ℝ) ≤ 2 * X := le_trans hn_Icc.2 hb2X
    have hβ_n : ∀ r : Fin k,
        α ^ (-((r.val + 1) ^ 3 : ℤ)) * F / (2 * X) ^ (r.val + 1) ≤ |β_of n r| ∧
        |β_of n r| ≤ α ^ ((r.val + 1) ^ 3 : ℕ) * F / X ^ (r.val + 1) := by
      intro r
      have hk_le_R : r.val + 1 ≤ 10 * ⌈L⌉₊ + 1 := by
        have h1 : (k : ℝ) < (22 : ℝ) / 10 * L + 1 := Nat.ceil_lt_add_one (by linarith)
        have h2 : (k : ℝ) ≤ (10 * ⌈L⌉₊ : ℕ) := by push_cast; linarith [Nat.le_ceil L]
        have h3 : k ≤ 10 * ⌈L⌉₊ := by exact_mod_cast h2
        omega
      have hd := hderiv (r.val + 1) (Nat.succ_pos _) hk_le_R (n : ℝ) hn_Icc
      have hβ_abs : |β_of n r| =
          |iteratedDeriv (r.val + 1) f (n : ℝ)| / ((r.val + 1).factorial : ℝ) := by
        dsimp only [β_of]
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((r.val + 1).factorial : ℝ))]
      rw [hβ_abs]
      have hrew : ((n : ℝ) ^ (r.val + 1) / ((r.val + 1).factorial : ℝ)) *
          |iteratedDeriv (r.val + 1) f (n : ℝ)| =
          (|iteratedDeriv (r.val + 1) f (n : ℝ)| / ((r.val + 1).factorial : ℝ)) *
            (n : ℝ) ^ (r.val + 1) := by ring
      rw [hrew] at hd
      have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ (r.val + 1) := pow_pos (by linarith) _
      constructor
      · calc
          α ^ (-((r.val + 1) ^ 3 : ℤ)) * F / (2 * X) ^ (r.val + 1)
              ≤ α ^ (-((r.val + 1) ^ 3 : ℤ)) * F / (n : ℝ) ^ (r.val + 1) :=
                div_le_div_of_nonneg_left (by positivity) hn_pow_pos
                  (pow_le_pow_left₀ (by linarith) hn_le_2X _)
          _ ≤ |iteratedDeriv (r.val + 1) f (n : ℝ)| / ((r.val + 1).factorial : ℝ) := by
                rw [div_le_iff₀ hn_pow_pos]
                simpa [Int.natCast_pow] using hd.1
      · calc
          |iteratedDeriv (r.val + 1) f (n : ℝ)| / ((r.val + 1).factorial : ℝ)
              ≤ α ^ ((r.val + 1) ^ 3 : ℕ) * F / (n : ℝ) ^ (r.val + 1) := by
                rw [le_div_iff₀ hn_pow_pos]; exact hd.2
          _ ≤ α ^ ((r.val + 1) ^ 3 : ℕ) * F / X ^ (r.val + 1) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (pow_le_pow_left₀ hX_pos.le hn_ge_X _)
    have hres := bilinear_weyl_sum_bound hX hF hα hW_gt2.le hα_small (β_of n) hβ_n
    dsimp only [Q]
    push_cast
    exact hres
  have hsum_bilin :
      ∑ n ∈ I_int, ‖bilinearWeylSum V k (β_of n)‖ ≤
        (Q : ℝ) * (Real.exp 10 * X * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W)) := by
    calc
      ∑ n ∈ I_int, ‖bilinearWeylSum V k (β_of n)‖
          ≤ ∑ _n ∈ I_int, (Real.exp 10 * (Q : ℝ) * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W)) :=
            Finset.sum_le_sum hbilin_each
      _ = (I_int.card : ℝ) * (Real.exp 10 * (Q : ℝ) * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ X * (Real.exp 10 * (Q : ℝ) * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W)) := by gcongr
      _ = (Q : ℝ) * (Real.exp 10 * X * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W)) := by ring
  have hpi_le : Real.pi < (315 : ℝ) / 100 := lt_of_lt_of_eq Real.pi_lt_d2 (by norm_num)
  have hX12_ge1 : 1 ≤ X ^ ((1 : ℝ) / 2) := Real.one_le_rpow (by linarith) (by norm_num)
  have herr_le : (Q : ℝ) + 2 + 2 * Real.pi * X ^ ((1 : ℝ) / 2) ≤
      10 * X * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W) := by
    have h1 : (Q : ℝ) + 2 + 2 * Real.pi * X ^ ((1 : ℝ) / 2) ≤ 10 * X ^ ((1 : ℝ) / 2) := by
      have h2pi : 2 * Real.pi * X ^ ((1 : ℝ) / 2) ≤ (630 : ℝ) / 100 * X ^ ((1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right (by linarith only [hpi_le]) (by positivity)
      linarith only [hQ_le, hX12_ge1, h2pi]
    linarith only [h1, hXhalf_le]
  have hQ_final :
      (Q : ℝ) * ‖∑ n ∈ I_full, eChar (f (n : ℝ))‖ ≤
        (Q : ℝ) * ((Real.exp 10 + 10) * α * X * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W)) := by
    have hC_ge : (Real.exp 10 + 10) * X * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W) ≤
        (Real.exp 10 + 10) * α * X * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W) := by
      calc
        (Real.exp 10 + 10) * X * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W)
            = (Real.exp 10 + 10) * 1 * X * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W) := by ring
        _ ≤ (Real.exp 10 + 10) * α * X * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W) := by gcongr
    calc
      (Q : ℝ) * ‖∑ n ∈ I_full, eChar (f (n : ℝ))‖
          ≤ (Q : ℝ) * ((Q : ℝ) + 2 + 2 * Real.pi * X ^ ((1 : ℝ) / 2)) +
              (Q : ℝ) * (Real.exp 10 * X * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W)) :=
            havg.trans (add_le_add le_rfl hsum_bilin)
      _ ≤ (Q : ℝ) * (10 * X * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W)) +
            (Q : ℝ) * (Real.exp 10 * X * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W)) := by gcongr
      _ = (Q : ℝ) * ((Real.exp 10 + 10) * X * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W)) := by ring
      _ ≤ (Q : ℝ) * ((Real.exp 10 + 10) * α * X * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W)) := by gcongr
  exact le_of_mul_le_mul_left hQ_final hQ_pos

/-- **Vinogradov's Exponential Sum Estimate** (Lemma 4.1 of arXiv:2106.03335;
Iwaniec–Kowalski, Theorem 8.25): unconditional proof of `SingmastersConjecture.VinogradovExpSum`. -/
theorem vinogradov_exp_sum : SingmastersConjecture.VinogradovExpSum := by
  refine ⟨Real.exp 10 + 10, by positivity, ?_⟩
  intro X F α a b f hX hF hα hXa hab hb2X hderiv hf hα_small
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hF_pos : 0 < F := lt_of_lt_of_le (by positivity) hF
  set L : ℝ := Real.log F / Real.log X
  set W : ℝ := (Real.log X) ^ 3 / (Real.log F) ^ 2
  have htarget_exp :
      -(2 : ℝ) ^ (-18 : ℤ) * (Real.log X) ^ 3 / (Real.log F) ^ 2 =
        -(2 : ℝ) ^ (-18 : ℤ) * W := by dsimp only [W]; ring
  rw [htarget_exp]
  have hL_ge4 : 4 ≤ L := by
    dsimp only [L]
    rw [le_div_iff₀ hlogX_pos]
    have hlogF : Real.log (X ^ (4 : ℕ)) ≤ Real.log F := Real.log_le_log (by positivity) hF
    rw [Real.log_pow] at hlogF; push_cast at hlogF; linarith
  have hlogF_eq : Real.log F = L * Real.log X := by
    dsimp only [L]; field_simp [hlogX_pos.ne']
  have hlogF_pos : 0 < Real.log F := by rw [hlogF_eq]; positivity
  have hW_eq : W = Real.log X / L ^ 2 := by
    dsimp only [W]; rw [hlogF_eq]; field_simp [hlogX_pos.ne']
  have hW_pos : 0 < W := by rw [hW_eq]; positivity
  have hXhalf_le : X ^ ((1 : ℝ) / 2) ≤ X * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W) := by
    have h1 : (2 : ℝ) ^ (-18 : ℤ) * W ≤ (1 / 2) * Real.log X := by
      rw [hW_eq]
      have hL2 : 16 ≤ L ^ 2 := by nlinarith
      have hdiv : Real.log X / L ^ 2 ≤ Real.log X / 16 :=
        div_le_div_of_nonneg_left hlogX_pos.le (by norm_num) hL2
      have h218 : (2 : ℝ) ^ (-18 : ℤ) ≤ 1 := by norm_num
      nlinarith
    calc
      X ^ ((1 : ℝ) / 2) = X * Real.exp (-(1 / 2) * Real.log X) := by
            rw [Real.rpow_def_of_pos hX_pos]
            conv_rhs => arg 1; rw [← Real.exp_log hX_pos]
            rw [← Real.exp_add]; congr 1; ring
      _ ≤ X * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hX_pos.le
  -- Case 1: W ≤ 2 (trivial triangle inequality bound)
  by_cases hW_small : W ≤ 2
  · have htriv : ‖∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, eChar (f (n : ℝ))‖ ≤ 2 * X := by
      calc
        ‖∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, eChar (f (n : ℝ))‖
            ≤ ∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, ‖eChar (f (n : ℝ))‖ := norm_sum_le _ _
        _ = ((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card : ℝ) := by simp [norm_eChar]
        _ ≤ 2 * X := by
              by_cases hle : ⌈a⌉₊ ≤ ⌊b⌋₊
              · rw [Nat.card_Icc]
                have hceil : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
                have hfloor : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le (by linarith)
                have hsub : ((⌊b⌋₊ + 1 - ⌈a⌉₊ : ℕ) : ℝ) = (⌊b⌋₊ : ℝ) + 1 - (⌈a⌉₊ : ℝ) := by
                  rw [Nat.cast_sub (by omega)]; push_cast; ring
                rw [hsub]; linarith
              · push Not at hle
                have hempty : Finset.Icc ⌈a⌉₊ ⌊b⌋₊ = ∅ := Finset.Icc_eq_empty (by omega)
                rw [hempty, Finset.card_empty, Nat.cast_zero]; linarith
    have hexp_ge : Real.exp (-1) ≤ Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W) := by
      apply Real.exp_le_exp.mpr
      have h218 : (2 : ℝ) ^ (-18 : ℤ) ≤ 1 / 2 := by norm_num
      have h1 : (2 : ℝ) ^ (-18 : ℤ) * W ≤ 1 :=
        (mul_le_mul h218 hW_small hW_pos.le (by norm_num)).trans_eq (by norm_num)
      rw [neg_mul]
      exact neg_le_neg h1
    have h2e : 2 ≤ (Real.exp 10 + 10) * Real.exp (-1) := by
      have h1 : Real.exp 10 * Real.exp (-1) = Real.exp 9 := by rw [← Real.exp_add]; norm_num
      have h2 : (10 : ℝ) ≤ Real.exp 9 := by
        have := Real.add_one_le_exp (9 : ℝ); linarith
      have h3 : 0 ≤ 10 * Real.exp (-1) := by positivity
      linarith
    calc
      ‖∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, eChar (f (n : ℝ))‖ ≤ 2 * X := htriv
      _ ≤ ((Real.exp 10 + 10) * Real.exp (-1)) * X :=
            mul_le_mul_of_nonneg_right h2e hX_pos.le
      _ = (Real.exp 10 + 10) * 1 * X * Real.exp (-1) := by ring
      _ ≤ (Real.exp 10 + 10) * α * X * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W) := by gcongr
  -- Case 2: 2 < W
  · push Not at hW_small
    set V := ⌊X ^ ((1 : ℝ) / 4)⌋₊
    set Q := V ^ 2
    have hV_le : (V : ℝ) ≤ X ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
    have hQ_le : (Q : ℝ) ≤ X ^ ((1 : ℝ) / 2) := by
      calc
        (Q : ℝ) = (V : ℝ) ^ 2 := by dsimp only [Q]; push_cast; rfl
        _ ≤ (X ^ ((1 : ℝ) / 4)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hV_le 2
        _ = X ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_natCast (X ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hX_pos.le]
              congr 1; norm_num
    by_cases hshort : ⌊b⌋₊ ≤ ⌈a⌉₊ + Q + 2
    · have hcard_le : ((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card : ℝ) ≤ (Q : ℝ) + 3 := by
        rw [Nat.card_Icc]
        have : ⌊b⌋₊ + 1 - ⌈a⌉₊ ≤ Q + 3 := by omega
        exact_mod_cast this
      have hX12_ge1 : 1 ≤ X ^ ((1 : ℝ) / 2) := Real.one_le_rpow (by linarith) (by norm_num)
      have h4_le_C : (4 : ℝ) ≤ (Real.exp 10 + 10) * α := by
        have h1 : (4 : ℝ) ≤ Real.exp 10 + 10 := by linarith [Real.exp_pos (10 : ℝ)]
        calc
          (4 : ℝ) ≤ (Real.exp 10 + 10) * 1 := by linarith
          _ ≤ (Real.exp 10 + 10) * α := by gcongr
      calc
        ‖∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, eChar (f (n : ℝ))‖
            ≤ ∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, ‖eChar (f (n : ℝ))‖ := norm_sum_le _ _
        _ = ((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card : ℝ) := by simp [norm_eChar]
        _ ≤ (Q : ℝ) + 3 := hcard_le
        _ ≤ 4 * X ^ ((1 : ℝ) / 2) := by linarith
        _ ≤ 4 * (X * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W)) := by linarith
        _ ≤ ((Real.exp 10 + 10) * α) * (X * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W)) := by gcongr
        _ = (Real.exp 10 + 10) * α * X * Real.exp (-(2 : ℝ) ^ (-18 : ℤ) * W) := by ring
    · push Not at hshort
      exact vinogradov_exp_sum_long_interval hX hF hα hXa hab hb2X hderiv hf hα_small
        hW_small hXhalf_le hshort

end SingmastersConjecture.Prerequisites
