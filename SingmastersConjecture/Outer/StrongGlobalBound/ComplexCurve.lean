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

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import SingmastersConjecture.Analytic.ImplicitCurve
public import SingmastersConjecture.Analytic.KaneEstimate
public import SingmastersConjecture.Outer.Basic

/-!
# Complex Holomorphic Continuation and Higher Derivatives of `curve t m`

This module constructs a local holomorphic continuation of the implicit binomial curve
`m ↦ curve t m` (`binomLog (curve t m) m = log t`) on a disk of radius `r = m^2 / (4 * log t)`
around any real `m ≥ 100` with `log t / m ≥ 100` via Picard iteration on `w = log n`, and deduces
exact strict-sign and sharp upper bounds on `iteratedDeriv k (curve t) m` for all
`1 ≤ k ≤ (log t) / (400 * m)` satisfying `k * log (4 * k) + 10 ≤ log t / m`.
-/

@[expose] public section

open Real Filter Topology Metric
open scoped BigOperators

namespace SingmastersConjecture.Outer

/-! ## Section 1: Exact Higher Derivatives of `x ↦ exp (L / x)` -/

/-- One symbolic differentiation step `-d/dx [c / x^b * exp(L/x)]` represented on `(c, b)` terms. -/
def stepInvPoly (L : ℝ) (ps : List (ℝ × ℕ)) : List (ℝ × ℕ) :=
  ps.flatMap fun p => [(p.1 * L, p.2 + 2), (p.1 * (p.2 : ℝ), p.2 + 1)]

/-- `k`-th symbolic polynomial `P_k(x)` such that `(-1)^k (d^k/dx^k) exp(L/x) = P_k(x) exp(L/x)`. -/
def invPoly (L : ℝ) : ℕ → List (ℝ × ℕ)
  | 0 => [(1, 0)]
  | k + 1 => stepInvPoly L (invPoly L k)

/-- Evaluates a symbolic inverse-power sum `∑ c / x^b`. -/
noncomputable def evalInvPoly (ps : List (ℝ × ℕ)) (x : ℝ) : ℝ :=
  (ps.map fun p => p.1 / x ^ p.2).sum

private lemma evalInvPoly_append (ps qs : List (ℝ × ℕ)) (x : ℝ) :
    evalInvPoly (ps ++ qs) x = evalInvPoly ps x + evalInvPoly qs x := by
  simp [evalInvPoly, List.map_append, List.sum_append]

private lemma invPoly_props {L : ℝ} (hL : 0 < L) :
    ∀ k : ℕ, ∀ p ∈ invPoly L k, 0 ≤ p.1 ∧ p.2 ≤ 2 * k
  | 0, p, hp => by
    simp only [invPoly, List.mem_singleton] at hp
    subst hp; exact ⟨by norm_num, by omega⟩
  | k + 1, p, hp => by
    simp only [invPoly, stepInvPoly, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    obtain ⟨q, hq, rfl | rfl⟩ := hp
    · obtain ⟨h1, h2⟩ := invPoly_props hL k q hq
      exact ⟨mul_nonneg h1 hL.le, by omega⟩
    · obtain ⟨h1, h2⟩ := invPoly_props hL k q hq
      exact ⟨mul_nonneg h1 (Nat.cast_nonneg _), by omega⟩

private lemma evalInvPoly_nonneg {ps : List (ℝ × ℕ)} {x : ℝ} (hx : 0 < x)
    (hnn : ∀ p ∈ ps, 0 ≤ p.1) : 0 ≤ evalInvPoly ps x := by
  induction ps with
  | nil => simp [evalInvPoly]
  | cons p rest ih =>
    simp only [evalInvPoly, List.map_cons, List.sum_cons]
    have hp := hnn p List.mem_cons_self
    have hrest := ih (fun q hq => hnn q (List.mem_cons_of_mem _ hq))
    have hterm : 0 ≤ p.1 / x ^ p.2 := div_nonneg hp (pow_pos hx _).le
    exact add_nonneg hterm hrest

private lemma evalInvPoly_step_bounds {L x : ℝ} {B : ℕ} (hL : 0 < L) (hx : 0 < x)
    {ps : List (ℝ × ℕ)} (hps : ∀ p ∈ ps, 0 ≤ p.1 ∧ p.2 ≤ B) :
    (L / x ^ 2) * evalInvPoly ps x ≤ evalInvPoly (stepInvPoly L ps) x ∧
    evalInvPoly (stepInvPoly L ps) x ≤ (L / x ^ 2 + (B : ℝ) / x) * evalInvPoly ps x := by
  induction ps with
  | nil => simp [evalInvPoly, stepInvPoly]
  | cons p rest ih =>
    obtain ⟨hp1, hp2⟩ := hps p List.mem_cons_self
    obtain ⟨ih1, ih2⟩ := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
    simp only [evalInvPoly, stepInvPoly, List.flatMap_cons, List.map_append, List.map_cons,
      List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at ih1 ih2 ⊢
    have hterm1 : p.1 * L / x ^ (p.2 + 2) = (L / x ^ 2) * (p.1 / x ^ p.2) := by
      rw [pow_add]; field_simp [hx.ne']
    have hterm2 : p.1 * (p.2 : ℝ) / x ^ (p.2 + 1) = ((p.2 : ℝ) / x) * (p.1 / x ^ p.2) := by
      rw [pow_succ]; field_simp [hx.ne']
    have hp_div_nn : 0 ≤ p.1 / x ^ p.2 := div_nonneg hp1 (pow_pos hx _).le
    have hterm2_nn : 0 ≤ p.1 * (p.2 : ℝ) / x ^ (p.2 + 1) := by
      rw [hterm2]; exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) hx.le) hp_div_nn
    have hterm2_le : p.1 * (p.2 : ℝ) / x ^ (p.2 + 1) ≤ ((B : ℝ) / x) * (p.1 / x ^ p.2) := by
      rw [hterm2]
      have hB : (p.2 : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr hp2
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hB hx.le) hp_div_nn
    constructor <;> nlinarith

private lemma hasDerivAt_evalInvPoly_mul_exp {L x : ℝ} (hx : 0 < x) (ps : List (ℝ × ℕ)) :
    HasDerivAt (fun u => evalInvPoly ps u * Real.exp (L / u))
      (-(evalInvPoly (stepInvPoly L ps) x * Real.exp (L / x))) x := by
  induction ps with
  | nil =>
    simpa [evalInvPoly, stepInvPoly] using hasDerivAt_const x (0 : ℝ)
  | cons p rest ih =>
    have hterm : HasDerivAt (fun u => (p.1 / u ^ p.2) * Real.exp (L / u))
        (-((p.1 * L / x ^ (p.2 + 2) + p.1 * (p.2 : ℝ) / x ^ (p.2 + 1)) * Real.exp (L / x))) x := by
      have h1 : HasDerivAt (fun u => p.1 / u ^ p.2) (-(p.1 * (p.2 : ℝ) / x ^ (p.2 + 1))) x := by
        have hpow : HasDerivAt (fun u : ℝ => u ^ p.2) ((p.2 : ℝ) * x ^ (p.2 - 1)) x :=
          hasDerivAt_pow p.2 x
        have hdiv := (hasDerivAt_const x p.1).div hpow (pow_ne_zero p.2 hx.ne')
        refine hdiv.congr_deriv ?_
        cases hb : p.2 with
        | zero => simp
        | succ b =>
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          rw [pow_succ, pow_succ]
          field_simp [hx.ne']
          ring
      have h2 : HasDerivAt (fun u => Real.exp (L / u)) (-(L / x ^ 2) * Real.exp (L / x)) x := by
        have hdiv : HasDerivAt (fun u : ℝ => L / u) (-(L / x ^ 2)) x := by
          have h := (hasDerivAt_const x L).div (hasDerivAt_id x) hx.ne'
          refine h.congr_deriv ?_
          simp only [id_eq]
          field_simp [hx.ne']
          ring
        simpa [mul_comm] using hdiv.exp
      refine (h1.mul h2).congr_deriv ?_
      rw [pow_add]
      field_simp [hx.ne']
      ring
    have hadd := hterm.add ih
    have hfun : (fun u => evalInvPoly (p :: rest) u * Real.exp (L / u)) =
        fun u => (p.1 / u ^ p.2) * Real.exp (L / u) + evalInvPoly rest u * Real.exp (L / u) := by
      ext u; simp [evalInvPoly, add_mul]
    rw [hfun]
    refine hadd.congr_deriv ?_
    simp only [evalInvPoly, stepInvPoly, List.flatMap_cons, List.map_append, List.map_cons,
      List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    ring

/-- Exact closed form `(-1)^k * iteratedDeriv k (fun u => exp (L / u)) x =
evalInvPoly (invPoly L k) x * exp (L / x)` for all `x > 0`. -/
lemma iteratedDeriv_exp_div (L : ℝ) :
    ∀ k : ℕ, ∀ x : ℝ, 0 < x →
      iteratedDeriv k (fun u => Real.exp (L / u)) x =
        (-1 : ℝ) ^ k * (evalInvPoly (invPoly L k) x * Real.exp (L / x))
  | 0, x, _ => by simp [invPoly, evalInvPoly]
  | k + 1, x, hx => by
    rw [iteratedDeriv_succ]
    have hev : (fun u => iteratedDeriv k (fun v => Real.exp (L / v)) u) =ᶠ[𝓝 x]
        fun u => (-1 : ℝ) ^ k * (evalInvPoly (invPoly L k) u * Real.exp (L / u)) := by
      filter_upwards [eventually_gt_nhds hx] with u hu
      exact iteratedDeriv_exp_div L k u hu
    rw [hev.deriv_eq]
    have hd := (hasDerivAt_evalInvPoly_mul_exp (L := L) hx (invPoly L k)).const_mul ((-1 : ℝ) ^ k)
    rw [hd.deriv, pow_succ]
    simp only [invPoly]
    ring

/-- Exact sign, step ratio, lower, and upper bounds for
`iteratedDeriv k (fun u => exp (L / u)) x`. -/
lemma iteratedDeriv_exp_div_bounds {L x : ℝ} (hL : 0 < L) (hx : 0 < x) :
    (∀ k : ℕ, (L / x ^ 2) ^ k * Real.exp (L / x) ≤
      (-1 : ℝ) ^ k * iteratedDeriv k (fun u => Real.exp (L / u)) x) ∧
    (∀ k j : ℕ, j ≤ k →
      (-1 : ℝ) ^ (k - j) * iteratedDeriv (k - j) (fun u => Real.exp (L / u)) x ≤
        (x ^ 2 / L) ^ j * ((-1 : ℝ) ^ k * iteratedDeriv k (fun u => Real.exp (L / u)) x)) ∧
    (∀ k : ℕ, 4 * (k : ℝ) * x ≤ L →
      (-1 : ℝ) ^ k * iteratedDeriv k (fun u => Real.exp (L / u)) x ≤
        ((3 / 2 : ℝ) * L / x ^ 2) ^ k * Real.exp (L / x)) := by
  have hsign : ∀ k : ℕ,
      (-1 : ℝ) ^ k * iteratedDeriv k (fun u => Real.exp (L / u)) x =
        evalInvPoly (invPoly L k) x * Real.exp (L / x) := fun k => by
    rw [iteratedDeriv_exp_div L k x hx, ← mul_assoc, ← mul_pow]
    simp
  have hstep_lo : ∀ k : ℕ, (L / x ^ 2) * evalInvPoly (invPoly L k) x ≤
      evalInvPoly (invPoly L (k + 1)) x := fun k =>
    (evalInvPoly_step_bounds hL hx (invPoly_props hL k)).1
  have hlo_poly : ∀ k : ℕ, (L / x ^ 2) ^ k ≤ evalInvPoly (invPoly L k) x := by
    intro k
    induction k with
    | zero => simp [invPoly, evalInvPoly]
    | succ k ih =>
      calc (L / x ^ 2) ^ (k + 1) = (L / x ^ 2) * (L / x ^ 2) ^ k := by rw [pow_succ']
        _ ≤ (L / x ^ 2) * evalInvPoly (invPoly L k) x := by gcongr
        _ ≤ evalInvPoly (invPoly L (k + 1)) x := hstep_lo k
  refine ⟨fun k => ?_, fun k j hjk => ?_, fun k hk => ?_⟩
  · rw [hsign k]
    exact mul_le_mul_of_nonneg_right (hlo_poly k) (Real.exp_pos _).le
  · rw [hsign (k - j), hsign k]
    have hpoly : evalInvPoly (invPoly L (k - j)) x ≤
        (x ^ 2 / L) ^ j * evalInvPoly (invPoly L k) x := by
      induction j generalizing k with
      | zero => simp
      | succ j ih =>
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hsub : k' + 1 - (j + 1) = k' - j := by omega
        rw [hsub]
        have h1 := ih k' (by omega)
        have h2 : evalInvPoly (invPoly L k') x ≤
            (x ^ 2 / L) * evalInvPoly (invPoly L (k' + 1)) x := by
          have hst := hstep_lo k'
          have hpos : 0 < L / x ^ 2 := by positivity
          have hmul := mul_le_mul_of_nonneg_left hst (by positivity : 0 ≤ x ^ 2 / L)
          have hcan : (x ^ 2 / L) * ((L / x ^ 2) * evalInvPoly (invPoly L k') x) =
              evalInvPoly (invPoly L k') x := by field_simp [hL.ne', hx.ne']
          linarith
        calc evalInvPoly (invPoly L (k' - j)) x
            ≤ (x ^ 2 / L) ^ j * evalInvPoly (invPoly L k') x := h1
          _ ≤ (x ^ 2 / L) ^ j * ((x ^ 2 / L) * evalInvPoly (invPoly L (k' + 1)) x) := by gcongr
          _ = (x ^ 2 / L) ^ (j + 1) * evalInvPoly (invPoly L (k' + 1)) x := by rw [pow_succ]; ring
    calc evalInvPoly (invPoly L (k - j)) x * Real.exp (L / x)
        ≤ ((x ^ 2 / L) ^ j * evalInvPoly (invPoly L k) x) * Real.exp (L / x) :=
          mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ = (x ^ 2 / L) ^ j * (evalInvPoly (invPoly L k) x * Real.exp (L / x)) := by ring
  · rw [hsign k]
    have hhi_poly : ∀ j : ℕ, j ≤ k →
        evalInvPoly (invPoly L j) x ≤ ((3 / 2 : ℝ) * L / x ^ 2) ^ j := by
      intro j
      induction j with
      | zero => intro _; simp [invPoly, evalInvPoly]
      | succ j ih =>
        intro hj
        have hst := (evalInvPoly_step_bounds hL hx (invPoly_props hL j)).2
        have hdeg : ((2 * j : ℕ) : ℝ) / x ≤ (1 / 2 : ℝ) * (L / x ^ 2) := by
          have hj_le : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : j ≤ k)
          rw [div_le_iff₀ hx]
          have heq : (1 / 2 : ℝ) * (L / x ^ 2) * x = L / (2 * x) := by field_simp [hx.ne']
          rw [heq, le_div_iff₀ (by positivity)]
          push_cast
          nlinarith
        have hnn : 0 ≤ evalInvPoly (invPoly L j) x :=
          evalInvPoly_nonneg hx (fun p hp => (invPoly_props hL j p hp).1)
        have hstep : evalInvPoly (invPoly L (j + 1)) x ≤
            ((3 / 2 : ℝ) * L / x ^ 2) * evalInvPoly (invPoly L j) x := by
          have hcoef : L / x ^ 2 + ((2 * j : ℕ) : ℝ) / x ≤ (3 / 2 : ℝ) * L / x ^ 2 := by
            linarith [show (3 / 2 : ℝ) * L / x ^ 2 = L / x ^ 2 + (1 / 2 : ℝ) * (L / x ^ 2) by ring]
          exact hst.trans (mul_le_mul_of_nonneg_right hcoef hnn)
        calc evalInvPoly (invPoly L (j + 1)) x
            ≤ ((3 / 2 : ℝ) * L / x ^ 2) * evalInvPoly (invPoly L j) x := hstep
          _ ≤ ((3 / 2 : ℝ) * L / x ^ 2) * ((3 / 2 : ℝ) * L / x ^ 2) ^ j :=
              mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)
          _ = ((3 / 2 : ℝ) * L / x ^ 2) ^ (j + 1) := by rw [← pow_succ']
    exact mul_le_mul_of_nonneg_right (hhi_poly k le_rfl) (Real.exp_pos _).le

/-! ## Section 2: Complex Gudermann Log-Factorial `logFactC` on `{z : ℂ | 2 < z.re}` -/

/-- Complex Gudermann term `(u + 1/2) * log (1 + 1 / u) - 1`. -/
noncomputable def gudermannTermC (u : ℂ) : ℂ :=
  (u + 1 / 2) * Complex.log (1 + 1 / u) - 1

/-- Complex Binet–Gudermann series `∑' k, gudermannTermC (u + k)`. -/
noncomputable def binetJC (u : ℂ) : ℂ :=
  ∑' k : ℕ, gudermannTermC (u + (k : ℂ))

/-- Complex smooth log-factorial `logFactC z`, matching `Analytic.logFact` on `(0, ∞)`. -/
noncomputable def logFactC (z : ℂ) : ℂ :=
  (z + 1 / 2) * Complex.log (z + 1) - (z + 1) + binetJC (z + 1) +
    ((1 - Analytic.binetJ 1 : ℝ) : ℂ)

private lemma mem_slitPlane_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ∈ Complex.slitPlane :=
  Or.inl hz

private lemma norm_gudermannTermC_le {u : ℂ} (hu : 2 ≤ u.re) :
    ‖gudermannTermC u‖ ≤ 2 / u.re ^ 2 := by
  have hure_pos : 0 < u.re := by linarith
  have hnorm_ge : u.re ≤ ‖u‖ := Complex.re_le_norm u
  have hnorm_ge2 : 2 ≤ ‖u‖ := le_trans hu hnorm_ge
  have hnorm_pos : 0 < ‖u‖ := by linarith
  have hu_ne : u ≠ 0 := norm_pos_iff.mp hnorm_pos
  set v : ℂ := 1 / u
  have hv_norm : ‖v‖ = 1 / ‖u‖ := by simp [v]
  have hv_le_half : ‖v‖ ≤ 1 / 2 := by
    rw [hv_norm, div_le_iff₀ hnorm_pos]; linarith
  have hv_lt1 : ‖v‖ < 1 := by linarith
  have htay := Complex.norm_log_sub_logTaylor_le 2 hv_lt1
  have htay_eq : Complex.logTaylor 3 v = v - v ^ 2 / 2 := by
    simp [Complex.logTaylor_succ, Complex.logTaylor_zero]
    ring
  rw [htay_eq] at htay
  have hinv_le : (1 - ‖v‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
  have hR_le : ‖Complex.log (1 + v) - (v - v ^ 2 / 2)‖ ≤ 2 / (3 * ‖u‖ ^ 3) := by
    refine htay.trans ?_
    have hpow : ‖v‖ ^ (2 + 1) = 1 / ‖u‖ ^ 3 := by rw [hv_norm, one_div_pow]
    have hden : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
    rw [hpow, hden]
    have h1 : (1 / ‖u‖ ^ 3) * (1 - ‖v‖)⁻¹ / 3 ≤ (1 / ‖u‖ ^ 3) * 2 / 3 := by
      have hnn : 0 ≤ 1 / ‖u‖ ^ 3 := by positivity
      have h2 := mul_le_mul_of_nonneg_left hinv_le hnn
      linarith
    have heq : (1 / ‖u‖ ^ 3) * 2 / 3 = 2 / (3 * ‖u‖ ^ 3) := by ring
    linarith
  have hsplit : gudermannTermC u = -(1 / (4 * u ^ 2)) +
      (u + 1 / 2) * (Complex.log (1 + v) - (v - v ^ 2 / 2)) := by
    unfold gudermannTermC
    change (u + 1 / 2) * Complex.log (1 + v) - 1 = _
    have hmain : (u + 1 / 2) * (v - v ^ 2 / 2) - 1 = -(1 / (4 * u ^ 2)) := by
      simp only [v]; field_simp [hu_ne]; ring
    linear_combination hmain
  rw [hsplit]
  have h1 : ‖-(1 / (4 * u ^ 2))‖ = 1 / (4 * ‖u‖ ^ 2) := by
    rw [norm_neg, norm_div, norm_one, norm_mul, Complex.norm_ofNat, norm_pow]
  have hu_half : ‖u + 1 / 2‖ ≤ (5 / 4 : ℝ) * ‖u‖ := by
    calc ‖u + 1 / 2‖ ≤ ‖u‖ + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
      _ = ‖u‖ + 1 / 2 := by norm_num
      _ ≤ (5 / 4 : ℝ) * ‖u‖ := by linarith
  have h2 : ‖(u + 1 / 2) * (Complex.log (1 + v) - (v - v ^ 2 / 2))‖ ≤ 5 / (6 * ‖u‖ ^ 2) := by
    rw [norm_mul]
    calc ‖u + 1 / 2‖ * ‖Complex.log (1 + v) - (v - v ^ 2 / 2)‖
        ≤ ((5 / 4 : ℝ) * ‖u‖) * (2 / (3 * ‖u‖ ^ 3)) :=
          mul_le_mul hu_half hR_le (norm_nonneg _) (by positivity)
      _ = 5 / (6 * ‖u‖ ^ 2) := by field_simp [hnorm_pos.ne']; ring
  have h3 : ‖-(1 / (4 * u ^ 2)) + (u + 1 / 2) * (Complex.log (1 + v) - (v - v ^ 2 / 2))‖ ≤
      2 / ‖u‖ ^ 2 := by
    calc _ ≤ 1 / (4 * ‖u‖ ^ 2) + 5 / (6 * ‖u‖ ^ 2) := by
          have := norm_add_le (-(1 / (4 * u ^ 2)))
            ((u + 1 / 2) * (Complex.log (1 + v) - (v - v ^ 2 / 2)))
          linarith
      _ = 13 / (12 * ‖u‖ ^ 2) := by ring
      _ ≤ 2 / ‖u‖ ^ 2 := by
          have : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hnorm_pos
          rw [div_le_div_iff₀ (by positivity) this]; linarith
  exact h3.trans (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hure_pos)
    (pow_le_pow_left₀ hure_pos.le hnorm_ge 2))

private lemma hasSum_two_div_add_sq {y : ℝ} (hy : 1 < y) :
    Summable (fun k : ℕ => 2 / (y + (k : ℝ)) ^ 2) ∧
    (∑' k : ℕ, 2 / (y + (k : ℝ)) ^ 2) ≤ 4 / y := by
  have hy0 : 0 < y := by linarith
  have h1 : Summable (fun k : ℕ => 1 / (y + (k : ℝ)) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (Analytic.summable_one_div_succ_pow (p := 2) (by norm_num))
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  have h2 : Summable (fun k : ℕ => 2 / (y + (k : ℝ)) ^ 2) := by
    have : (fun k : ℕ => 2 / (y + (k : ℝ)) ^ 2) = fun k : ℕ => 2 * (1 / (y + (k : ℝ)) ^ 2) := by
      ext k; ring
    rw [this]; exact h1.mul_left 2
  refine ⟨h2, ?_⟩
  have htri : (∑' k : ℕ, 1 / (y + (k : ℝ)) ^ 2) = Analytic.trigamma y := rfl
  have hlt : Analytic.trigamma y < 1 / y + 1 / y ^ 2 := Analytic.trigamma_lt hy0
  have hle2 : 1 / y + 1 / y ^ 2 ≤ 2 / y := by
    have hsq : 1 / y ^ 2 ≤ 1 / y := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hy0) hy0]; nlinarith
    linarith [show 1 / y + 1 / y = 2 / y by ring]
  have hmul : (∑' k : ℕ, 2 / (y + (k : ℝ)) ^ 2) = 2 * (∑' k : ℕ, 1 / (y + (k : ℝ)) ^ 2) := by
    rw [← tsum_mul_left]; congr 1; ext k; ring
  rw [hmul, htri]; linarith [show 2 * (2 / y) = 4 / y by ring]

private lemma norm_binetJC_le {u : ℂ} (hu : 2 ≤ u.re) : ‖binetJC u‖ ≤ 4 / u.re := by
  obtain ⟨hsumm, htsum⟩ := hasSum_two_div_add_sq (by linarith : 1 < u.re)
  have hbound : ∀ k : ℕ, ‖gudermannTermC (u + (k : ℂ))‖ ≤ 2 / (u.re + (k : ℝ)) ^ 2 := fun k => by
    have hre : (u + (k : ℂ)).re = u.re + (k : ℝ) := by simp
    have hge2 : 2 ≤ (u + (k : ℂ)).re := by rw [hre]; linarith [Nat.cast_nonneg (α := ℝ) k]
    simpa only [hre] using norm_gudermannTermC_le hge2
  have hsn : Summable (fun k : ℕ => ‖gudermannTermC (u + (k : ℂ))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hsumm
  calc ‖binetJC u‖ ≤ ∑' k : ℕ, ‖gudermannTermC (u + (k : ℂ))‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' k : ℕ, 2 / (u.re + (k : ℝ)) ^ 2 := hsn.tsum_le_tsum hbound hsumm
    _ ≤ 4 / u.re := htsum

private lemma differentiableOn_gudermannTermC (k : ℕ) :
    DifferentiableOn ℂ (fun u => gudermannTermC (u + (k : ℂ))) {u : ℂ | 2 < u.re} := by
  intro u hu
  have hre : 2 < (u + (k : ℂ)).re := by
    have : 2 < u.re := hu
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hu_ne : u + (k : ℂ) ≠ 0 := by
    intro h0; rw [h0] at hre; simp at hre; linarith
  have h1re : 0 < (1 + 1 / (u + (k : ℂ))).re := by
    simp only [Complex.add_re, Complex.one_re, one_div, Complex.inv_re]
    have hpos : 0 < (u + (k : ℂ)).re := by linarith
    have hns : 0 < Complex.normSq (u + (k : ℂ)) := Complex.normSq_pos.mpr hu_ne
    positivity
  have hshift : DifferentiableAt ℂ (fun w : ℂ => w + (k : ℂ)) u :=
    differentiableAt_id.add (differentiableAt_const _)
  have hlin : DifferentiableAt ℂ (fun w : ℂ => w + (k : ℂ) + 1 / 2) u :=
    hshift.add (differentiableAt_const _)
  have harg : DifferentiableAt ℂ (fun w : ℂ => 1 + 1 / (w + (k : ℂ))) u :=
    (differentiableAt_const _).add ((differentiableAt_const _).div hshift hu_ne)
  have hlog : DifferentiableAt ℂ (fun w : ℂ => Complex.log (1 + 1 / (w + (k : ℂ)))) u :=
    DifferentiableAt.comp (g := Complex.log) u
      (Complex.differentiableAt_log (mem_slitPlane_of_re_pos h1re)) harg
  exact ((hlin.mul hlog).sub (differentiableAt_const _)).differentiableWithinAt

private lemma differentiableOn_binetJC :
    DifferentiableOn ℂ binetJC {u : ℂ | 2 < u.re} := by
  set U : Set ℂ := {u : ℂ | 2 < u.re}
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let F : ℕ → ℂ → ℂ := fun N u => ∑ k ∈ Finset.range N, gudermannTermC (u + (k : ℂ))
  have hFdiff : ∀ N : ℕ, DifferentiableOn ℂ (F N) U := fun N =>
    DifferentiableOn.fun_sum (fun k _ => differentiableOn_gudermannTermC k)
  obtain ⟨hsumm, _⟩ := hasSum_two_div_add_sq (y := 2) (by norm_num)
  have hunif : TendstoUniformlyOn F binetJC atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have htail : Tendsto (fun N : ℕ => ∑' k : ℕ, 2 / (2 + ((k + N : ℕ) : ℝ)) ^ 2) atTop (𝓝 0) :=
      tendsto_sum_nat_add (fun k => 2 / (2 + (k : ℝ)) ^ 2)
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htail ε hε
    refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN u hu => ?_⟩
    have hre2 : 2 ≤ u.re := le_of_lt hu
    have hbound : ∀ k : ℕ, ‖gudermannTermC (u + (k : ℂ))‖ ≤ 2 / (2 + (k : ℝ)) ^ 2 := fun k => by
      have hre : (u + (k : ℂ)).re = u.re + (k : ℝ) := by simp
      have h1 := norm_gudermannTermC_le (u := u + (k : ℂ))
        (by rw [hre]; linarith [Nat.cast_nonneg (α := ℝ) k])
      rw [hre] at h1
      exact h1.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith) 2))
    have hsn : Summable (fun k : ℕ => ‖gudermannTermC (u + (k : ℂ))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hsumm
    have hdiff : binetJC u - F N u = ∑' k : ℕ, gudermannTermC (u + ((k + N : ℕ) : ℂ)) := by
      unfold binetJC F
      rw [← hsn.of_norm.sum_add_tsum_nat_add N]
      ring
    rw [dist_eq_norm, hdiff]
    have hsnN : Summable (fun k : ℕ => ‖gudermannTermC (u + ((k + N : ℕ) : ℂ))‖) :=
      (summable_nat_add_iff N).mpr hsn
    have hsummN : Summable (fun k : ℕ => 2 / (2 + ((k + N : ℕ) : ℝ)) ^ 2) :=
      (summable_nat_add_iff N).mpr hsumm
    have hle : ‖∑' k : ℕ, gudermannTermC (u + ((k + N : ℕ) : ℂ))‖ ≤
        ∑' k : ℕ, 2 / (2 + ((k + N : ℕ) : ℝ)) ^ 2 :=
      (norm_tsum_le_tsum_norm hsnN).trans (hsnN.tsum_le_tsum (fun k => hbound (k + N)) hsummN)
    have hlt := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => by positivity)] at hlt
    exact lt_of_le_of_lt hle hlt
  exact hunif.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hFdiff) hUopen

private lemma differentiableOn_logFactC :
    DifferentiableOn ℂ logFactC {z : ℂ | 2 < z.re} := by
  intro z hz
  have hz1 : 2 < (z + 1).re := by
    have : 2 < z.re := hz
    simp only [Complex.add_re, Complex.one_re]; linarith
  have hshift : DifferentiableAt ℂ (fun w : ℂ => w + 1) z :=
    differentiableAt_id.add (differentiableAt_const _)
  have h1 : DifferentiableAt ℂ (fun w : ℂ => (w + 1 / 2) * Complex.log (w + 1)) z :=
    (differentiableAt_id.add (differentiableAt_const _)).mul
      (DifferentiableAt.comp (g := Complex.log) z
        (Complex.differentiableAt_log (mem_slitPlane_of_re_pos (by linarith))) hshift)
  have hJ : DifferentiableAt ℂ (fun w : ℂ => binetJC (w + 1)) z :=
    DifferentiableAt.comp (g := binetJC) z
      (differentiableOn_binetJC.differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (show 2 < (z + 1).re from hz1))) hshift
  exact (((h1.sub hshift).add hJ).add (differentiableAt_const _)).differentiableWithinAt

private lemma logFactC_ofReal {x : ℝ} (hx : 2 < x) :
    logFactC (x : ℂ) = (Analytic.logFact x : ℂ) := by
  have hx1 : 0 < x + 1 := by linarith
  have hJ : binetJC ((x : ℂ) + 1) = (Analytic.binetJ (x + 1) : ℂ) := by
    unfold binetJC Analytic.binetJ
    have hterm : ∀ k : ℕ, gudermannTermC (((x : ℂ) + 1) + (k : ℂ)) =
        ((Analytic.gudermannTerm (x + 1 + (k : ℝ)) : ℝ) : ℂ) := fun k => by
      unfold gudermannTermC Analytic.gudermannTerm
      have hpos : 0 < 1 + 1 / (x + 1 + (k : ℝ)) := by positivity
      have hcast : (1 + 1 / (((x : ℂ) + 1) + (k : ℂ))) =
          ((1 + 1 / (x + 1 + (k : ℝ)) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, ← Complex.ofReal_log hpos.le]
      push_cast; ring
    simp_rw [hterm]
    exact (Complex.ofReal_tsum _).symm
  unfold logFactC Analytic.logFact Analytic.logGamma Analytic.stirlingMain
  rw [hJ, show ((x : ℂ) + 1) = ((x + 1 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log hx1.le]
  simp only [Real.log_one]
  push_cast
  ring

private lemma norm_deriv_binetJC_le {u : ℂ} (hu : 6 ≤ u.re) :
    ‖deriv binetJC u‖ ≤ 16 / u.re ^ 2 := by
  let R : ℝ := u.re / 2
  have hR : 0 < R := by dsimp only [R]; linarith
  have hsub : closedBall u R ⊆ {w : ℂ | 2 < w.re} := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have h1 : |w.re - u.re| ≤ ‖w - u‖ := by
      simpa only [Complex.sub_re] using Complex.abs_re_le_norm (w - u)
    have h2 := (abs_le.mp (h1.trans hw)).1
    change 2 < w.re
    dsimp only [R] at h2
    linarith
  have hd : DiffContOnCl ℂ binetJC (ball u R) := by
    refine ⟨differentiableOn_binetJC.mono (ball_subset_closedBall.trans hsub),
      (differentiableOn_binetJC.mono ?_).continuousOn⟩
    rw [closure_ball u hR.ne']
    exact hsub
  have hC : ∀ w ∈ sphere u R, ‖binetJC w‖ ≤ 8 / u.re := by
    intro w hw
    have hcl : w ∈ closedBall u R := sphere_subset_closedBall hw
    have hwre : u.re / 2 ≤ w.re := by
      rw [mem_closedBall, dist_eq_norm] at hcl
      have h1 : |w.re - u.re| ≤ ‖w - u‖ := by
        simpa only [Complex.sub_re] using Complex.abs_re_le_norm (w - u)
      have h2 := (abs_le.mp (h1.trans hcl)).1
      dsimp only [R] at h2
      linarith
    calc ‖binetJC w‖ ≤ 4 / w.re := norm_binetJC_le (by linarith)
      _ ≤ 4 / (u.re / 2) := div_le_div_of_nonneg_left (by norm_num) (by linarith) hwre
      _ = 8 / u.re := by ring
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hd hC
  have heq : 8 / u.re / R = 16 / u.re ^ 2 := by
    dsimp only [R]; field_simp [show u.re ≠ 0 by linarith]; ring
  linarith

private lemma norm_deriv_logFactC_sub_log_le {z : ℂ} (hz : 6 ≤ z.re) :
    ‖deriv logFactC z - Complex.log (z + 1)‖ ≤ 20 / z.re := by
  have hz1_re : 6 ≤ (z + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have hz1_ne : z + 1 ≠ 0 := by
    intro h0; rw [h0] at hz1_re; simp at hz1_re; linarith
  have hshift : HasDerivAt (fun w : ℂ => w + 1) 1 z := (hasDerivAt_id z).add_const 1
  have hlog : HasDerivAt (fun w : ℂ => Complex.log (w + 1)) (1 / (z + 1)) z := by
    have h := HasDerivAt.comp (h₂ := Complex.log) z
      (Complex.hasDerivAt_log (mem_slitPlane_of_re_pos (by linarith))) hshift
    exact h.congr_deriv (by simp [one_div])
  have hprod : HasDerivAt (fun w : ℂ => (w + 1 / 2) * Complex.log (w + 1))
      (1 * Complex.log (z + 1) + (z + 1 / 2) * (1 / (z + 1))) z :=
    ((hasDerivAt_id z).add_const (1 / 2)).mul hlog
  have hJ : HasDerivAt (fun w : ℂ => binetJC (w + 1)) (deriv binetJC (z + 1)) z := by
    have hJd : DifferentiableAt ℂ binetJC (z + 1) :=
      differentiableOn_binetJC.differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (show 2 < (z + 1).re by linarith))
    have h := HasDerivAt.comp (h₂ := binetJC) z hJd.hasDerivAt hshift
    exact h.congr_deriv (by ring)
  have hfull : HasDerivAt logFactC
      (Complex.log (z + 1) - 1 / (2 * (z + 1)) + deriv binetJC (z + 1)) z := by
    have h := ((hprod.sub hshift).add hJ).add_const ((1 - Analytic.binetJ 1 : ℝ) : ℂ)
    refine h.congr_deriv ?_
    field_simp [hz1_ne]; ring
  rw [hfull.deriv]
  have hsub : Complex.log (z + 1) - 1 / (2 * (z + 1)) + deriv binetJC (z + 1) -
      Complex.log (z + 1) = -(1 / (2 * (z + 1))) + deriv binetJC (z + 1) := by ring
  rw [hsub]
  have h1 : ‖-(1 / (2 * (z + 1)))‖ ≤ 1 / z.re := by
    rw [norm_neg, norm_div, norm_one, norm_mul, Complex.norm_ofNat]
    have hge : z.re ≤ ‖z + 1‖ := by
      have := Complex.re_le_norm (z + 1)
      simp only [Complex.add_re, Complex.one_re] at this
      linarith
    exact div_le_div₀ (by norm_num) (by norm_num) (by linarith) (by linarith)
  have h2 : ‖deriv binetJC (z + 1)‖ ≤ 16 / z.re ^ 2 := by
    have h := norm_deriv_binetJC_le hz1_re
    simp only [Complex.add_re, Complex.one_re] at h
    exact h.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (by linarith) (by linarith) 2))
  have h3 : 16 / z.re ^ 2 ≤ 19 / z.re := by
    rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
  calc ‖-(1 / (2 * (z + 1))) + deriv binetJC (z + 1)‖
      ≤ ‖-(1 / (2 * (z + 1)))‖ + ‖deriv binetJC (z + 1)‖ := norm_add_le _ _
    _ ≤ 1 / z.re + 19 / z.re := by linarith
    _ = 20 / z.re := by ring

/-! ## Section 3: Complex Argument / Log Bounds and Contraction Mapping `T_z(w)` -/

private lemma abs_arg_le_two_mul_im_div_re {z : ℂ} (hre : 0 < z.re) :
    |Complex.arg z| ≤ 2 * |z.im| / z.re := by
  have hz_ne : z ≠ 0 := by intro h0; rw [h0] at hre; simp at hre
  have habs_le : |Complex.arg z| ≤ Real.pi / 2 :=
    Complex.abs_arg_le_pi_div_two_iff.mpr hre.le
  have hsin : (2 / Real.pi) * |Complex.arg z| ≤ |Real.sin (Complex.arg z)| := by
    have h0 := Real.mul_le_sin (abs_nonneg (Complex.arg z)) habs_le
    rcases le_or_gt 0 (Complex.arg z) with hge | hlt
    · rw [abs_of_nonneg hge] at h0 ⊢
      have hsn : 0 ≤ Real.sin (Complex.arg z) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hge (by linarith [(abs_le.mp habs_le).2, Real.pi_pos])
      rw [abs_of_nonneg hsn]; exact h0
    · rw [abs_of_neg hlt] at h0 ⊢
      have hsn : 0 ≤ Real.sin (-Complex.arg z) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
          (by linarith [(abs_le.mp habs_le).1, Real.pi_pos])
      rw [← abs_neg (Real.sin _), ← Real.sin_neg, abs_of_nonneg hsn]; exact h0
  have hsin_eq : |Real.sin (Complex.arg z)| = |z.im| / ‖z‖ := by
    rw [Complex.sin_arg, abs_div, abs_of_pos (norm_pos_iff.mpr hz_ne)]
  have hdiv_le : |z.im| / ‖z‖ ≤ |z.im| / z.re :=
    div_le_div_of_nonneg_left (abs_nonneg _) hre (Complex.re_le_norm z)
  have hpi4 : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
  have h1 : |Complex.arg z| ≤ (Real.pi / 2) * (|z.im| / z.re) := by
    have hmul := mul_le_mul_of_nonneg_left (hsin.trans (hsin_eq ▸ hdiv_le))
      (by positivity : 0 ≤ Real.pi / 2)
    have hcan : (Real.pi / 2) * ((2 / Real.pi) * |Complex.arg z|) = |Complex.arg z| := by
      field_simp [Real.pi_pos.ne']
    linarith
  calc |Complex.arg z| ≤ (Real.pi / 2) * (|z.im| / z.re) := h1
    _ ≤ 2 * (|z.im| / z.re) := mul_le_mul_of_nonneg_right hpi4 (by positivity)
    _ = 2 * |z.im| / z.re := by ring

private lemma real_cos_ge_half_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : (1 / 2 : ℝ) ≤ Real.cos x := by
  have h1 : |x| ≤ Real.pi / 3 := by linarith [Real.pi_gt_three]
  rw [← Real.cos_abs, ← Real.cos_pi_div_three]
  exact Real.strictAntiOn_cos.antitoneOn
    ⟨abs_nonneg x, by linarith [Real.pi_pos]⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ h1

/-- Leading complex approximation `w₀(z) = (L + logFactC z) / z`. -/
noncomputable def w0C (L : ℝ) (z : ℂ) : ℂ :=
  ((L : ℂ) + logFactC z) / z

/-- Nonlinear remainder `H(z, w) = logFactC (exp w) - logFactC (exp w - z) - z * w`. -/
noncomputable def remHC (z w : ℂ) : ℂ :=
  logFactC (Complex.exp w) - logFactC (Complex.exp w - z) - z * w

/-- Picard contraction operator `T_z(w) = w₀(z) - H(z, w) / z`. -/
noncomputable def picardTC (L : ℝ) (z w : ℂ) : ℂ :=
  w0C L z - remHC z w / z

/-- `n`-th Picard iterate `w_n(z) = (T_z)^[n] (w₀(z))`. -/
noncomputable def picardIterC (L : ℝ) : ℕ → ℂ → ℂ
  | 0, z => w0C L z
  | n + 1, z => picardTC L z (picardIterC L n z)

private lemma w0C_bounds {L m : ℝ} (hm : 100 ≤ m) (hLm : 100 ≤ L / m)
    {z : ℂ} (hz : z ∈ closedBall (m : ℂ) (m ^ 2 / (2 * L))) :
    (99 / 100 : ℝ) * m ≤ z.re ∧ ‖z‖ ≤ (101 / 100 : ℝ) * m ∧
    (8 / 10 : ℝ) * (L / m) + Real.log m ≤ (w0C L z).re ∧
    |(w0C L z).im| ≤ 7 / 10 := by
  have hmpos : 0 < m := by linarith
  have hLpos : 0 < L := by
    have := (le_div_iff₀ hmpos).mp hLm; linarith
  have hr_le : m ^ 2 / (2 * L) ≤ m / 200 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := (le_div_iff₀ hmpos).mp hLm
    nlinarith
  rw [mem_closedBall, dist_eq_norm] at hz
  have hz_re_diff : |z.re - m| ≤ m / 200 := by
    calc |z.re - m| = |(z - (m : ℂ)).re| := by simp
      _ ≤ ‖z - (m : ℂ)‖ := Complex.abs_re_le_norm _
      _ ≤ m / 200 := hz.trans hr_le
  have hz_im : |z.im| ≤ m ^ 2 / (2 * L) := by
    calc |z.im| = |(z - (m : ℂ)).im| := by simp
      _ ≤ ‖z - (m : ℂ)‖ := Complex.abs_im_le_norm _
      _ ≤ m ^ 2 / (2 * L) := hz
  have hz_re_ge : (199 / 200 : ℝ) * m ≤ z.re := by linarith [(abs_le.mp hz_re_diff).1]
  have hz_norm_ge : (199 / 200 : ℝ) * m ≤ ‖z‖ := hz_re_ge.trans (Complex.re_le_norm z)
  have hz_norm_le : ‖z‖ ≤ (201 / 200 : ℝ) * m := by
    calc ‖z‖ = ‖(m : ℂ) + (z - (m : ℂ))‖ := by ring_nf
      _ ≤ ‖(m : ℂ)‖ + ‖z - (m : ℂ)‖ := norm_add_le _ _
      _ = m + ‖z - (m : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hmpos.le]
      _ ≤ m + m / 200 := by linarith [hz.trans hr_le]
      _ = (201 / 200 : ℝ) * m := by ring
  have hz_ne : z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hz_norm_ge; linarith
  -- Real and imaginary parts of `L / z`
  have hLz_re : (9 / 10 : ℝ) * (L / m) ≤ ((L : ℂ) / z).re := by
    rw [div_eq_mul_inv (L : ℂ) z, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.inv_re, Complex.normSq_eq_norm_sq]
    have hnsq_le : ‖z‖ ^ 2 ≤ ((201 / 200 : ℝ) * m) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hz_norm_le 2
    have h1 : L * ((199 / 200 : ℝ) * m) / ((201 / 200 : ℝ) * m) ^ 2 ≤ L * z.re / ‖z‖ ^ 2 := by
      have hnum : L * ((199 / 200 : ℝ) * m) ≤ L * z.re := by gcongr
      exact div_le_div₀ (by nlinarith : 0 ≤ L * z.re) hnum (sq_pos_of_pos (by linarith)) hnsq_le
    have h2 : (9 / 10 : ℝ) * (L / m) ≤ L * ((199 / 200 : ℝ) * m) / ((201 / 200 : ℝ) * m) ^ 2 := by
      field_simp [hmpos.ne']; nlinarith
    linarith [show L * (z.re / ‖z‖ ^ 2) = L * z.re / ‖z‖ ^ 2 by ring]
  have hLz_im : |((L : ℂ) / z).im| ≤ 55 / 100 := by
    have him_eq : ((L : ℂ) / z).im = -(L * z.im / ‖z‖ ^ 2) := by
      rw [div_eq_mul_inv (L : ℂ) z, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.inv_im, Complex.normSq_eq_norm_sq]
      ring
    rw [him_eq, abs_neg, abs_div, abs_mul, abs_of_pos hLpos,
      abs_of_pos (sq_pos_of_pos (by linarith : 0 < ‖z‖))]
    have hnsq_ge : ((199 / 200 : ℝ) * m) ^ 2 ≤ ‖z‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hz_norm_ge 2
    calc L * |z.im| / ‖z‖ ^ 2
        ≤ L * (m ^ 2 / (2 * L)) / ((199 / 200 : ℝ) * m) ^ 2 :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hz_im hLpos.le)
            (by positivity) hnsq_ge
      _ ≤ 55 / 100 := by field_simp [hLpos.ne', hmpos.ne']; nlinarith
  -- Bounds on `logFactC z / z`
  have hz1_re : (199 / 200 : ℝ) * m + 1 ≤ (z + 1).re := by
    simp only [Complex.add_re, Complex.one_re]; linarith
  have hz1_im : |(z + 1).im| ≤ m / 200 := by
    simp only [Complex.add_im, Complex.one_im, add_zero]; exact hz_im.trans hr_le
  have harg_le : |(Complex.log (z + 1)).im| ≤ 1 / 50 := by
    rw [Complex.log_im]
    calc |Complex.arg (z + 1)| ≤ 2 * |(z + 1).im| / (z + 1).re :=
          abs_arg_le_two_mul_im_div_re (by linarith)
      _ ≤ 2 * (m / 200) / ((199 / 200 : ℝ) * m) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)
      _ ≤ 1 / 50 := by field_simp [hmpos.ne']; linarith
  have hz1_norm_le : ‖z + 1‖ ≤ 2 * m := by
    calc ‖z + 1‖ ≤ ‖z‖ + 1 := by simpa using norm_add_le z 1
      _ ≤ (201 / 200 : ℝ) * m + 1 := by linarith
      _ ≤ 2 * m := by linarith
  have hz1_norm_ge : (199 / 200 : ℝ) * m ≤ ‖z + 1‖ :=
    le_trans (by linarith) (Complex.re_le_norm (z + 1))
  have hlogz1_re_ge : Real.log m - 1 ≤ (Complex.log (z + 1)).re := by
    rw [Complex.log_re]
    have h1 : Real.log ((199 / 200 : ℝ) * m) ≤ Real.log ‖z + 1‖ :=
      Real.log_le_log (by positivity) hz1_norm_ge
    rw [Real.log_mul (by norm_num) hmpos.ne'] at h1
    have h2 : -1 ≤ Real.log (199 / 200 : ℝ) := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 199 / 200)
      linarith
    linarith
  have hlogz1_norm : ‖Complex.log (z + 1)‖ ≤ Real.log (2 * m) + 1 := by
    have hre_nn : 0 ≤ (Complex.log (z + 1)).re := by
      rw [Complex.log_re]
      exact Real.log_nonneg (by linarith)
    have hre_le : (Complex.log (z + 1)).re ≤ Real.log (2 * m) := by
      rw [Complex.log_re]
      exact Real.log_le_log (by linarith : 0 < ‖z + 1‖) hz1_norm_le
    calc ‖Complex.log (z + 1)‖ ≤ |(Complex.log (z + 1)).re| + |(Complex.log (z + 1)).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ ≤ Real.log (2 * m) + 1 / 50 := by rw [abs_of_nonneg hre_nn]; linarith
      _ ≤ Real.log (2 * m) + 1 := by linarith
  have hlog2m_div : (Real.log (2 * m) + 1) / (2 * ‖z‖) ≤ 1 / 20 := by
    have hlog200 : Real.log 200 ≤ 6 := by
      have h25 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h200 : (200 : ℝ) ≤ Real.exp 6 := by
        calc (200 : ℝ) ≤ (5 / 2 : ℝ) ^ 6 := by norm_num
          _ ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) h25 6
          _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
      have := Real.log_le_log (by norm_num) h200
      rwa [Real.log_exp] at this
    have hlog2m_le : Real.log (2 * m) ≤ 6 + (m / 100 - 1) := by
      have hsplit : 2 * m = 200 * (m / 100) := by ring
      rw [hsplit, Real.log_mul (by norm_num) (by positivity)]
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < m / 100)]
    rw [div_le_iff₀ (by linarith)]
    linarith [hz_norm_ge]
  have hJ_le : ‖binetJC (z + 1)‖ ≤ 4 / ((199 / 200 : ℝ) * m) :=
    (norm_binetJC_le (by linarith)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))
  have hJ1_bd : |1 - Analytic.binetJ 1| ≤ 1 := by
    have hpos : 0 < Analytic.binetJ 1 := Analytic.binetJ_pos zero_lt_one
    have hlt : Analytic.binetJ 1 < 1 / 12 := by simpa using Analytic.binetJ_lt zero_lt_one
    rw [abs_le]; constructor <;> linarith
  set rem : ℂ := (1 / (2 * z)) * Complex.log (z + 1) +
      (-1 + binetJC (z + 1) + ((1 - Analytic.binetJ 1 : ℝ) : ℂ)) / z
  have hrem_div : ‖rem‖ ≤ 1 / 10 := by
    have h1 : ‖(1 / (2 * z)) * Complex.log (z + 1)‖ ≤ 1 / 20 := by
      rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, one_div_mul_eq_div]
      exact (div_le_div_of_nonneg_right hlogz1_norm (by linarith)).trans hlog2m_div
    have h2 : ‖(-1 + binetJC (z + 1) + ((1 - Analytic.binetJ 1 : ℝ) : ℂ)) / z‖ ≤ 1 / 20 := by
      rw [norm_div]
      have hnum : ‖-1 + binetJC (z + 1) + ((1 - Analytic.binetJ 1 : ℝ) : ℂ)‖ ≤ 3 := by
        have hJ_le1 : ‖binetJC (z + 1)‖ ≤ 1 := by
          refine hJ_le.trans ?_
          rw [div_le_one (by positivity)]; linarith
        calc _ ≤ ‖(-1 : ℂ) + binetJC (z + 1)‖ + ‖((1 - Analytic.binetJ 1 : ℝ) : ℂ)‖ :=
              norm_add_le _ _
          _ ≤ (‖(-1 : ℂ)‖ + ‖binetJC (z + 1)‖) + |1 - Analytic.binetJ 1| := by
              rw [Complex.norm_real, Real.norm_eq_abs]; gcongr; exact norm_add_le _ _
          _ ≤ 1 + 1 + 1 := by simp only [norm_neg, norm_one]; linarith
          _ = 3 := by norm_num
      rw [div_le_iff₀ (by linarith)]
      linarith
    calc ‖rem‖ ≤ _ + _ := norm_add_le _ _
      _ ≤ 1 / 20 + 1 / 20 := add_le_add h1 h2
      _ = 1 / 10 := by norm_num
  have hlf_split : logFactC z / z = Complex.log (z + 1) - 1 + rem := by
    unfold logFactC; simp only [rem]; field_simp [hz_ne]; ring
  have hlf_re : Real.log m - 3 ≤ (logFactC z / z).re := by
    rw [hlf_split, Complex.add_re, Complex.sub_re, Complex.one_re]
    have hr := (abs_le.mp ((Complex.abs_re_le_norm rem).trans hrem_div)).1
    linarith
  have hlf_im : |(logFactC z / z).im| ≤ 15 / 100 := by
    rw [hlf_split, Complex.add_im, Complex.sub_im, Complex.one_im, sub_zero]
    have hi := (Complex.abs_im_le_norm rem).trans hrem_div
    calc _ ≤ |(Complex.log (z + 1)).im| + |rem.im| := abs_add_le _ _
      _ ≤ 1 / 50 + 1 / 10 := add_le_add harg_le hi
      _ ≤ 15 / 100 := by norm_num
  have hw0_eq : w0C L z = (L : ℂ) / z + logFactC z / z := by unfold w0C; rw [add_div]
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · rw [hw0_eq, Complex.add_re]
    have hL10 : (3 : ℝ) ≤ (1 / 10 : ℝ) * (L / m) := by linarith
    linarith
  · rw [hw0_eq, Complex.add_im]
    exact (abs_add_le _ _).trans (by linarith)

private lemma exp_one_fourth_le_two : Real.exp (1 / 4 : ℝ) ≤ 2 := by
  have h2 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have h4 : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  by_contra hgt
  push Not at hgt
  have hpow : (2 : ℝ) ^ 4 < (Real.exp (1 / 4 : ℝ)) ^ 4 :=
    pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
  linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]

private lemma exp_ge_large_of_ge {x : ℝ} (hx : 40 ≤ x) : (100000 : ℝ) ≤ Real.exp x := by
  have h1 : (2 : ℝ) ^ 20 ≤ Real.exp 20 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (2 : ℝ) ^ 20 ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) h2 20
      _ = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : (100000 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
  exact le_trans (le_trans h2 h1) (Real.exp_le_exp.mpr (by linarith))

private lemma norm_picardTC_sub_w0C_le {L m : ℝ} (hm : 100 ≤ m) (hLm : 100 ≤ L / m)
    {z w : ℂ} (hz : z ∈ closedBall (m : ℂ) (m ^ 2 / (2 * L)))
    (hw : w ∈ closedBall (w0C L z) (1 / 4)) :
    ‖picardTC L z w - w0C L z‖ ≤ 10 * ‖z‖ / Real.exp (w0C L z).re ∧
    10 * ‖z‖ / Real.exp (w0C L z).re ≤ 1 / 1000 := by
  obtain ⟨hz_re, hz_norm, hw0_re, hw0_im⟩ := w0C_bounds hm hLm hz
  have hz_norm_ge : (99 / 100 : ℝ) * m ≤ ‖z‖ := hz_re.trans (Complex.re_le_norm z)
  have hz_pos : 0 < ‖z‖ := by linarith
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  rw [mem_closedBall, dist_eq_norm] at hw
  have hw_re_diff : |w.re - (w0C L z).re| ≤ 1 / 4 := by
    simpa only [Complex.sub_re] using (Complex.abs_re_le_norm (w - w0C L z)).trans hw
  have hw_im_diff : |w.im - (w0C L z).im| ≤ 1 / 4 := by
    simpa only [Complex.sub_im] using (Complex.abs_im_le_norm (w - w0C L z)).trans hw
  have hw_re_ge : (w0C L z).re - 1 / 4 ≤ w.re := by linarith [(abs_le.mp hw_re_diff).1]
  have hw_im_abs : |w.im| ≤ 1 := by
    have := abs_le.mp hw_im_diff
    have := abs_le.mp hw0_im
    rw [abs_le]; constructor <;> linarith
  have hexp_w0_ge : 100000 * m ≤ Real.exp (w0C L z).re := by
    have hsplit : Real.exp (w0C L z).re ≥ Real.exp (80 + Real.log m) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_add, Real.exp_log (by linarith : 0 < m)] at hsplit
    have h1 := exp_ge_large_of_ge (x := 80) (by norm_num)
    nlinarith
  have hexp_w_ge : 50000 * m ≤ Real.exp w.re := by
    have h1 : Real.exp ((w0C L z).re - 1 / 4) ≤ Real.exp w.re := Real.exp_le_exp.mpr hw_re_ge
    rw [Real.exp_sub] at h1
    have h2 : Real.exp (w0C L z).re / 2 ≤ Real.exp (w0C L z).re / Real.exp (1 / 4 : ℝ) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) exp_one_fourth_le_two
    linarith
  have hcos : (1 / 2 : ℝ) ≤ Real.cos w.im := real_cos_ge_half_of_abs_le_one hw_im_abs
  have hexp_re : (1 / 2 : ℝ) * Real.exp w.re ≤ (Complex.exp w).re := by
    rw [Complex.exp_re]
    linarith [mul_le_mul_of_nonneg_left hcos (Real.exp_pos w.re).le]
  -- Bound `‖remHC z w‖` via MVT on `φ(s) = logFactC (exp w - s * z) + s * z * w` for `s ∈ [0, 1]`
  let φ : ℝ → ℂ := fun s => logFactC (Complex.exp w - (s : ℂ) * z) + (s : ℂ) * z * w
  have hseg_re : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (1 / 3 : ℝ) * Real.exp w.re ≤ (Complex.exp w - (s : ℂ) * z).re := by
    intro s hs
    have hsz : |((s : ℂ) * z).re| ≤ ‖z‖ := by
      calc |((s : ℂ) * z).re| ≤ ‖(s : ℂ) * z‖ := Complex.abs_re_le_norm _
        _ = |s| * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 1 * ‖z‖ :=
          mul_le_mul_of_nonneg_right (by rw [abs_of_nonneg hs.1]; exact hs.2) (norm_nonneg _)
        _ = ‖z‖ := one_mul _
    rw [Complex.sub_re]
    linarith [(abs_le.mp hsz).2]
  have hderiv_φ : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ (-z * (deriv logFactC (Complex.exp w - (s : ℂ) * z) - w)) s := by
    intro s hs
    set u : ℂ := Complex.exp w - (s : ℂ) * z
    have hure : 6 ≤ u.re := by linarith [hseg_re s hs]
    let ψ : ℂ → ℂ := fun ζ => logFactC (Complex.exp w - ζ * z) + ζ * z * w
    have hlf_diff : DifferentiableAt ℂ logFactC u :=
      differentiableOn_logFactC.differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (show 2 < u.re by linarith))
    have hlin : HasDerivAt (fun ζ : ℂ => Complex.exp w - ζ * z) (-z) (s : ℂ) := by
      have h2 := (hasDerivAt_const (s : ℂ) (Complex.exp w)).sub
        ((hasDerivAt_id (s : ℂ)).mul_const z)
      refine h2.congr_deriv ?_; ring
    have hcomp : HasDerivAt (fun ζ : ℂ => logFactC (Complex.exp w - ζ * z))
        (deriv logFactC u * (-z)) (s : ℂ) :=
      HasDerivAt.comp (h₂ := logFactC) (s : ℂ) hlf_diff.hasDerivAt hlin
    have hlin2 : HasDerivAt (fun ζ : ℂ => ζ * z * w) (z * w) (s : ℂ) := by
      have h := ((hasDerivAt_id (s : ℂ)).mul_const z).mul_const w
      refine h.congr_deriv ?_; ring
    have hψ : HasDerivAt ψ (-z * (deriv logFactC u - w)) (s : ℂ) := by
      refine (hcomp.add hlin2).congr_deriv ?_; ring
    exact hψ.comp_ofReal
  have hφ'_le : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖-z * (deriv logFactC (Complex.exp w - (s : ℂ) * z) - w)‖ ≤
        5 * ‖z‖ ^ 2 / Real.exp w.re := by
    intro s hs
    set u : ℂ := Complex.exp w - (s : ℂ) * z
    have hure : (1 / 3 : ℝ) * Real.exp w.re ≤ u.re := hseg_re s hs
    have h1 := norm_deriv_logFactC_sub_log_le (z := u) (by linarith)
    set v : ℂ := (1 - (s : ℂ) * z) * Complex.exp (-w)
    have hv_norm : ‖v‖ ≤ 2 * ‖z‖ / Real.exp w.re := by
      rw [norm_mul, Complex.norm_exp, Complex.neg_re, Real.exp_neg, ← div_eq_mul_inv]
      refine div_le_div_of_nonneg_right ?_ (Real.exp_pos _).le
      calc ‖1 - (s : ℂ) * z‖ ≤ ‖(1 : ℂ)‖ + ‖(s : ℂ) * z‖ := norm_sub_le _ _
        _ = 1 + |s| * ‖z‖ := by rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 1 + 1 * ‖z‖ := by
            gcongr; rw [abs_of_nonneg hs.1]; exact hs.2
        _ ≤ 2 * ‖z‖ := by linarith
    have hv_half : ‖v‖ ≤ 1 / 2 := by
      refine hv_norm.trans ?_
      rw [div_le_iff₀ (Real.exp_pos _)]; linarith
    have hlogv : ‖Complex.log (1 + v)‖ ≤ 3 * ‖z‖ / Real.exp w.re := by
      calc ‖Complex.log (1 + v)‖
          ≤ (3 / 2 : ℝ) * ‖v‖ := Complex.norm_log_one_add_half_le_self hv_half
        _ ≤ (3 / 2 : ℝ) * (2 * ‖z‖ / Real.exp w.re) := by gcongr
        _ = 3 * ‖z‖ / Real.exp w.re := by ring
    have hu1_eq : u + 1 = Complex.exp (w + Complex.log (1 + v)) := by
      have h1v_ne : 1 + v ≠ 0 := by
        intro h0
        have hv1 : v = -1 := by linear_combination h0
        rw [hv1, norm_neg, norm_one] at hv_half
        linarith
      rw [Complex.exp_add, Complex.exp_log h1v_ne]
      simp only [u, v]
      rw [mul_add, mul_one, ← mul_assoc, mul_comm (Complex.exp w), mul_assoc,
        ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      ring
    have hlog_eq : Complex.log (u + 1) = w + Complex.log (1 + v) := by
      rw [hu1_eq]
      refine Complex.log_exp ?_ ?_
      · have hi := (abs_le.mp ((Complex.abs_im_le_norm _).trans hlogv)).1
        have hsmall : 3 * ‖z‖ / Real.exp w.re ≤ 1 := by
          rw [div_le_one (Real.exp_pos _)]; linarith
        simp only [Complex.add_im]
        linarith [(abs_le.mp hw_im_abs).1, Real.pi_gt_three]
      · have hi := (abs_le.mp ((Complex.abs_im_le_norm _).trans hlogv)).2
        have hsmall : 3 * ‖z‖ / Real.exp w.re ≤ 1 := by
          rw [div_le_one (Real.exp_pos _)]; linarith
        simp only [Complex.add_im]
        linarith [(abs_le.mp hw_im_abs).2, Real.pi_gt_three]
    have hdiff_le : ‖deriv logFactC u - w‖ ≤ 5 * ‖z‖ / Real.exp w.re := by
      have hsp : deriv logFactC u - w =
          (deriv logFactC u - Complex.log (u + 1)) + Complex.log (1 + v) := by
        rw [hlog_eq]; ring
      rw [hsp]
      have h1' : 20 / u.re ≤ 60 / Real.exp w.re := by
        calc 20 / u.re ≤ 20 / ((1 / 3 : ℝ) * Real.exp w.re) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) hure
          _ = 60 / Real.exp w.re := by ring
      have h60 : 60 / Real.exp w.re ≤ 2 * ‖z‖ / Real.exp w.re :=
        div_le_div_of_nonneg_right (by linarith) (Real.exp_pos _).le
      calc ‖(deriv logFactC u - Complex.log (u + 1)) + Complex.log (1 + v)‖
          ≤ ‖deriv logFactC u - Complex.log (u + 1)‖ + ‖Complex.log (1 + v)‖ := norm_add_le _ _
        _ ≤ 2 * ‖z‖ / Real.exp w.re + 3 * ‖z‖ / Real.exp w.re := by linarith
        _ = 5 * ‖z‖ / Real.exp w.re := by ring
    rw [norm_mul, norm_neg]
    calc ‖z‖ * ‖deriv logFactC u - w‖
        ≤ ‖z‖ * (5 * ‖z‖ / Real.exp w.re) := mul_le_mul_of_nonneg_left hdiff_le (norm_nonneg _)
      _ = 5 * ‖z‖ ^ 2 / Real.exp w.re := by ring
  have hH_le : ‖remHC z w‖ ≤ 5 * ‖z‖ ^ 2 / Real.exp w.re := by
    have hsub_eq : remHC z w = φ 0 - φ 1 := by
      simp only [remHC, φ, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, sub_zero, one_mul,
        add_zero]
      ring
    rw [hsub_eq]
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (hderiv_φ s hs).hasDerivWithinAt) hφ'_le
      (Set.right_mem_Icc.mpr zero_le_one) (Set.left_mem_Icc.mpr zero_le_one)
    simpa [Real.norm_eq_abs] using hmvt
  have hexp_cmp : Real.exp (w0C L z).re / 2 ≤ Real.exp w.re := by
    have h1 := Real.exp_le_exp.mpr hw_re_ge
    rw [Real.exp_sub] at h1
    exact (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _)
      exp_one_fourth_le_two).trans h1
  have hT_le : ‖picardTC L z w - w0C L z‖ ≤ 10 * ‖z‖ / Real.exp (w0C L z).re := by
    have heq : picardTC L z w - w0C L z = -(remHC z w / z) := by unfold picardTC; ring
    rw [heq, norm_neg, norm_div]
    calc ‖remHC z w‖ / ‖z‖ ≤ (5 * ‖z‖ ^ 2 / Real.exp w.re) / ‖z‖ :=
          div_le_div_of_nonneg_right hH_le hz_pos.le
      _ = 5 * ‖z‖ / Real.exp w.re := by field_simp [hz_pos.ne']
      _ ≤ 5 * ‖z‖ / (Real.exp (w0C L z).re / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hexp_cmp
      _ = 10 * ‖z‖ / Real.exp (w0C L z).re := by ring
  refine ⟨hT_le, ?_⟩
  rw [div_le_iff₀ (Real.exp_pos _)]
  linarith

private lemma differentiableOn_picardTC_snd {L m : ℝ} (hm : 100 ≤ m) (hLm : 100 ≤ L / m)
    {z : ℂ} (hz : z ∈ closedBall (m : ℂ) (m ^ 2 / (2 * L))) :
    DifferentiableOn ℂ (picardTC L z) (closedBall (w0C L z) (1 / 4)) := by
  intro w hw
  obtain ⟨hz_re, hz_norm, hw0_re, hw0_im⟩ := w0C_bounds hm hLm hz
  rw [mem_closedBall, dist_eq_norm] at hw
  have hw_re_diff : |w.re - (w0C L z).re| ≤ 1 / 4 := by
    simpa only [Complex.sub_re] using (Complex.abs_re_le_norm (w - w0C L z)).trans hw
  have hw_im_diff : |w.im - (w0C L z).im| ≤ 1 / 4 := by
    simpa only [Complex.sub_im] using (Complex.abs_im_le_norm (w - w0C L z)).trans hw
  have hw_im_abs : |w.im| ≤ 1 := by
    have := abs_le.mp hw_im_diff
    have := abs_le.mp hw0_im
    rw [abs_le]; constructor <;> linarith
  have hexp_w_ge : 50000 * m ≤ Real.exp w.re := by
    have hsplit : Real.exp (w0C L z).re ≥ Real.exp (80 + Real.log m) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_add, Real.exp_log (by linarith : 0 < m)] at hsplit
    have h1 := exp_ge_large_of_ge (x := 80) (by norm_num)
    have h2 : Real.exp ((w0C L z).re - 1 / 4) ≤ Real.exp w.re :=
      Real.exp_le_exp.mpr (by linarith [(abs_le.mp hw_re_diff).1])
    rw [Real.exp_sub] at h2
    have h3 : Real.exp (w0C L z).re / 2 ≤ Real.exp (w0C L z).re / Real.exp (1 / 4 : ℝ) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) exp_one_fourth_le_two
    nlinarith
  have hexp_re : (1 / 2 : ℝ) * Real.exp w.re ≤ (Complex.exp w).re := by
    rw [Complex.exp_re]
    linarith [mul_le_mul_of_nonneg_left
      (real_cos_ge_half_of_abs_le_one hw_im_abs) (Real.exp_pos w.re).le]
  have h1re : 2 < (Complex.exp w).re := by linarith
  have h2re : 2 < (Complex.exp w - z).re := by
    rw [Complex.sub_re]
    linarith [Complex.re_le_norm z]
  have hd1 : DifferentiableAt ℂ (fun u => logFactC (Complex.exp u)) w :=
    DifferentiableAt.comp (g := logFactC) w
      (differentiableOn_logFactC.differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (show 2 < (Complex.exp w).re from h1re))) Complex.differentiableAt_exp
  have hd2 : DifferentiableAt ℂ (fun u => logFactC (Complex.exp u - z)) w :=
    DifferentiableAt.comp (g := logFactC) w
      (differentiableOn_logFactC.differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (show 2 < (Complex.exp w - z).re from h2re)))
      (Complex.differentiableAt_exp.sub (differentiableAt_const _))
  have hdH : DifferentiableAt ℂ (remHC z) w :=
    (hd1.sub hd2).sub ((differentiableAt_const _).mul differentiableAt_id)
  exact ((differentiableAt_const _).sub (hdH.div_const z)).differentiableWithinAt

private lemma picardTC_lipschitz {L m : ℝ} (hm : 100 ≤ m) (hLm : 100 ≤ L / m)
    {z w₁ w₂ : ℂ} (hz : z ∈ closedBall (m : ℂ) (m ^ 2 / (2 * L)))
    (hw₁ : w₁ ∈ closedBall (w0C L z) (1 / 8)) (hw₂ : w₂ ∈ closedBall (w0C L z) (1 / 8)) :
    ‖picardTC L z w₁ - picardTC L z w₂‖ ≤ (1 / 10 : ℝ) * ‖w₁ - w₂‖ := by
  have hd_all := differentiableOn_picardTC_snd hm hLm hz
  have hderiv_le : ∀ w ∈ closedBall (w0C L z) (1 / 8), ‖deriv (picardTC L z) w‖ ≤ 1 / 10 := by
    intro w hw
    have hsub : closedBall w (1 / 8) ⊆ closedBall (w0C L z) (1 / 4) := by
      intro u hu
      rw [mem_closedBall, dist_eq_norm] at hu hw ⊢
      calc ‖u - w0C L z‖ = ‖(u - w) + (w - w0C L z)‖ := by ring_nf
        _ ≤ ‖u - w‖ + ‖w - w0C L z‖ := norm_add_le _ _
        _ ≤ 1 / 8 + 1 / 8 := add_le_add hu hw
        _ = 1 / 4 := by norm_num
    have hdiff : DiffContOnCl ℂ (fun u => picardTC L z u - w0C L z) (ball w (1 / 8)) := by
      have hd' : DifferentiableOn ℂ (fun u => picardTC L z u - w0C L z) (closedBall w (1 / 8)) :=
        (hd_all.mono hsub).sub (differentiableOn_const _)
      refine ⟨hd'.mono ball_subset_closedBall, ?_⟩
      rw [closure_ball w (by norm_num)]
      exact hd'.continuousOn
    have hC : ∀ u ∈ sphere w (1 / 8), ‖picardTC L z u - w0C L z‖ ≤ 1 / 1000 := fun u hu =>
      (norm_picardTC_sub_w0C_le hm hLm hz (hsub (sphere_subset_closedBall hu))).1.trans
        (norm_picardTC_sub_w0C_le hm hLm hz (hsub (sphere_subset_closedBall hu))).2
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 8)
      hdiff hC
    have hdeq : deriv (fun u => picardTC L z u - w0C L z) w = deriv (picardTC L z) w := by
      have hsub_open : ball w (1 / 8) ⊆ closedBall (w0C L z) (1 / 4) :=
        ball_subset_closedBall.trans hsub
      have hda : DifferentiableAt ℂ (picardTC L z) w :=
        (hd_all.mono hsub_open).differentiableAt (ball_mem_nhds w (by norm_num))
      exact (hda.hasDerivAt.sub_const (w0C L z)).deriv
    rw [hdeq] at hc
    linarith
  have hhas : ∀ w ∈ closedBall (w0C L z) (1 / 8),
      HasDerivWithinAt (picardTC L z) (deriv (picardTC L z) w)
        (closedBall (w0C L z) (1 / 8)) w := by
    intro w hw
    have hsub : ball w (1 / 8) ⊆ closedBall (w0C L z) (1 / 4) := by
      intro u hu
      rw [mem_ball, dist_eq_norm] at hu
      rw [mem_closedBall, dist_eq_norm] at hw ⊢
      calc ‖u - w0C L z‖ = ‖(u - w) + (w - w0C L z)‖ := by ring_nf
        _ ≤ ‖u - w‖ + ‖w - w0C L z‖ := norm_add_le _ _
        _ ≤ 1 / 8 + 1 / 8 := by linarith
        _ = 1 / 4 := by norm_num
    exact ((hd_all.mono hsub).differentiableAt
      (ball_mem_nhds w (by norm_num))).hasDerivAt.hasDerivWithinAt
  exact (convex_closedBall (w0C L z) (1 / 8)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hhas hderiv_le hw₂ hw₁

private lemma picardIterC_in_and_step {L m : ℝ} (hm : 100 ≤ m) (hLm : 100 ≤ L / m) :
    (∀ n : ℕ, ∀ z ∈ closedBall (m : ℂ) (m ^ 2 / (2 * L)),
      picardIterC L n z ∈ closedBall (w0C L z) (1 / 8)) ∧
    (∀ n : ℕ, ∀ z ∈ closedBall (m : ℂ) (m ^ 2 / (2 * L)),
      ‖picardIterC L (n + 1) z - picardIterC L n z‖ ≤
        (1 / 10 : ℝ) ^ n * (10 * ‖z‖ / Real.exp (w0C L z).re)) := by
  have hiter_in : ∀ n : ℕ, ∀ z ∈ closedBall (m : ℂ) (m ^ 2 / (2 * L)),
      picardIterC L n z ∈ closedBall (w0C L z) (1 / 8) := by
    intro n
    induction n with
    | zero => intro z _; simp [picardIterC]
    | succ n ih =>
      intro z hz
      have hprev := ih z hz
      have hprev4 : picardIterC L n z ∈ closedBall (w0C L z) (1 / 4) :=
        closedBall_subset_closedBall (by norm_num) hprev
      obtain ⟨h1, h2⟩ := norm_picardTC_sub_w0C_le hm hLm hz hprev4
      rw [mem_closedBall, dist_eq_norm]
      exact (h1.trans h2).trans (by norm_num)
  refine ⟨hiter_in, ?_⟩
  intro n
  induction n with
  | zero =>
    intro z hz
    simpa [picardIterC] using
      (norm_picardTC_sub_w0C_le hm hLm hz (mem_closedBall_self (by norm_num))).1
  | succ n ih =>
    intro z hz
    calc ‖picardIterC L (n + 2) z - picardIterC L (n + 1) z‖
        = ‖picardTC L z (picardIterC L (n + 1) z) - picardTC L z (picardIterC L n z)‖ := rfl
      _ ≤ (1 / 10 : ℝ) * ‖picardIterC L (n + 1) z - picardIterC L n z‖ :=
          picardTC_lipschitz hm hLm hz (hiter_in (n + 1) z hz) (hiter_in n z hz)
      _ ≤ (1 / 10 : ℝ) * ((1 / 10 : ℝ) ^ n * (10 * ‖z‖ / Real.exp (w0C L z).re)) :=
          mul_le_mul_of_nonneg_left (ih z hz) (by norm_num)
      _ = (1 / 10 : ℝ) ^ (n + 1) * (10 * ‖z‖ / Real.exp (w0C L z).re) := by rw [pow_succ']; ring

private lemma picardIterC_differentiableOn {L m : ℝ} (hm : 100 ≤ m) (hLm : 100 ≤ L / m) :
    ∀ n : ℕ, DifferentiableOn ℂ (picardIterC L n) (ball (m : ℂ) (m ^ 2 / (2 * L))) := by
  have hmpos : 0 < m := by linarith
  have hiter_in := (picardIterC_in_and_step hm hLm).1
  have hw0_diff : DifferentiableOn ℂ (w0C L) (ball (m : ℂ) (m ^ 2 / (2 * L))) := by
    intro z hz
    obtain ⟨hz_re, _, _, _⟩ := w0C_bounds hm hLm (ball_subset_closedBall hz)
    have hlf := differentiableOn_logFactC.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show 2 < z.re by linarith))
    have hne : z ≠ 0 := by intro h0; rw [h0] at hz_re; simp at hz_re; linarith
    exact (((differentiableAt_const _).add hlf).div
      differentiableAt_id hne).differentiableWithinAt
  intro n
  induction n with
  | zero => exact hw0_diff
  | succ n ih =>
    intro z hz
    have hz_cl : z ∈ closedBall (m : ℂ) (m ^ 2 / (2 * L)) := ball_subset_closedBall hz
    obtain ⟨hz_re, _, hw0_re, hw0_im⟩ := w0C_bounds hm hLm hz_cl
    have hne : z ≠ 0 := by intro h0; rw [h0] at hz_re; simp at hz_re; linarith
    set w := picardIterC L n z
    have hw_cl : w ∈ closedBall (w0C L z) (1 / 8) := hiter_in n z hz_cl
    have hw_diff : DifferentiableAt ℂ (picardIterC L n) z :=
      ih.differentiableAt (isOpen_ball.mem_nhds hz)
    have hw_re_diff : |w.re - (w0C L z).re| ≤ 1 / 8 := by
      rw [mem_closedBall, dist_eq_norm] at hw_cl
      simpa only [Complex.sub_re] using (Complex.abs_re_le_norm (w - w0C L z)).trans hw_cl
    have hw_im_diff : |w.im - (w0C L z).im| ≤ 1 / 8 := by
      rw [mem_closedBall, dist_eq_norm] at hw_cl
      simpa only [Complex.sub_im] using (Complex.abs_im_le_norm (w - w0C L z)).trans hw_cl
    have hw_im_abs : |w.im| ≤ 1 := by
      have := abs_le.mp hw_im_diff; have := abs_le.mp hw0_im
      rw [abs_le]; constructor <;> linarith
    have hexp_w_ge : 50000 * m ≤ Real.exp w.re := by
      have hsplit : Real.exp (w0C L z).re ≥ Real.exp (80 + Real.log m) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_add, Real.exp_log hmpos] at hsplit
      have h1 := exp_ge_large_of_ge (x := 80) (by norm_num)
      have h2 : Real.exp ((w0C L z).re - 1 / 4) ≤ Real.exp w.re :=
        Real.exp_le_exp.mpr (by linarith [(abs_le.mp hw_re_diff).1])
      rw [Real.exp_sub] at h2
      have h3 : Real.exp (w0C L z).re / 2 ≤ Real.exp (w0C L z).re / Real.exp (1 / 4 : ℝ) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) exp_one_fourth_le_two
      nlinarith
    have hexp_re : (1 / 2 : ℝ) * Real.exp w.re ≤ (Complex.exp w).re := by
      rw [Complex.exp_re]
      linarith [mul_le_mul_of_nonneg_left
        (real_cos_ge_half_of_abs_le_one hw_im_abs) (Real.exp_pos w.re).le]
    have h1re : 2 < (Complex.exp w).re := by linarith
    have h2re : 2 < (Complex.exp w - z).re := by
      rw [Complex.sub_re]; linarith [Complex.re_le_norm z]
    have hexp_d : DifferentiableAt ℂ (fun u => Complex.exp (picardIterC L n u)) z :=
      DifferentiableAt.comp (g := Complex.exp) z Complex.differentiableAt_exp hw_diff
    have hlf1 : DifferentiableAt ℂ (fun u => logFactC (Complex.exp (picardIterC L n u))) z :=
      DifferentiableAt.comp (g := logFactC) z
        (differentiableOn_logFactC.differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
            (show 2 < (Complex.exp w).re from h1re))) hexp_d
    have hlf2 : DifferentiableAt ℂ
        (fun u => logFactC (Complex.exp (picardIterC L n u) - u)) z :=
      DifferentiableAt.comp (g := logFactC) z
        (differentiableOn_logFactC.differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
            (show 2 < (Complex.exp w - z).re from h2re)))
        (hexp_d.fun_sub differentiableAt_id)
    have hH_d : DifferentiableAt ℂ (fun u => remHC u (picardIterC L n u)) z :=
      (hlf1.sub hlf2).sub (differentiableAt_id.mul hw_diff)
    have hw0_d : DifferentiableAt ℂ (w0C L) z :=
      hw0_diff.differentiableAt (isOpen_ball.mem_nhds hz)
    exact (hw0_d.sub (hH_d.div differentiableAt_id hne)).differentiableWithinAt

private lemma picardIterC_real_im_zero {L m x : ℝ} (hm : 100 ≤ m) (hLm : 100 ≤ L / m)
    (hx : |x - m| < m ^ 2 / (2 * L)) :
    ∀ n : ℕ, (picardIterC L n (x : ℂ)).im = 0 := by
  have hmpos : 0 < m := by linarith
  have hLpos : 0 < L := by have := (le_div_iff₀ hmpos).mp hLm; linarith
  have hx_cl : (x : ℂ) ∈ closedBall (m : ℂ) (m ^ 2 / (2 * L)) := by
    rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hx.le
  obtain ⟨hx_re, _, hw0_re, _⟩ := w0C_bounds hm hLm hx_cl
  simp only [Complex.ofReal_re] at hx_re
  have hx_le : x ≤ 2 * m := by
    have h1 := (abs_le.mp hx.le).2
    have h2 : m ^ 2 / (2 * L) ≤ m / 200 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have := (le_div_iff₀ hmpos).mp hLm; nlinarith
    linarith
  have hiter_in := (picardIterC_in_and_step hm hLm).1
  intro n
  induction n with
  | zero =>
    simp only [picardIterC, w0C]
    rw [logFactC_ofReal (by linarith), show ((L : ℂ) + (Analytic.logFact x : ℂ)) / (x : ℂ) =
      (((L + Analytic.logFact x) / x : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im]
  | succ n ih =>
    set w := picardIterC L n (x : ℂ)
    have hw_eq : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by simp [ih])
    have hw_cl : w ∈ closedBall (w0C L (x : ℂ)) (1 / 8) := hiter_in n (x : ℂ) hx_cl
    have hw_re_diff : |w.re - (w0C L (x : ℂ)).re| ≤ 1 / 8 := by
      rw [mem_closedBall, dist_eq_norm] at hw_cl
      simpa only [Complex.sub_re] using (Complex.abs_re_le_norm (w - w0C L (x : ℂ))).trans hw_cl
    have hexp_ge : 50000 * m ≤ Real.exp w.re := by
      have hsplit : Real.exp (w0C L (x : ℂ)).re ≥ Real.exp (80 + Real.log m) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_add, Real.exp_log hmpos] at hsplit
      have h1 := exp_ge_large_of_ge (x := 80) (by norm_num)
      have h2 : Real.exp ((w0C L (x : ℂ)).re - 1 / 4) ≤ Real.exp w.re :=
        Real.exp_le_exp.mpr (by linarith [(abs_le.mp hw_re_diff).1])
      rw [Real.exp_sub] at h2
      have h3 : Real.exp (w0C L (x : ℂ)).re / 2 ≤
          Real.exp (w0C L (x : ℂ)).re / Real.exp (1 / 4 : ℝ) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) exp_one_fourth_le_two
      nlinarith
    have hstep_eq : picardIterC L (n + 1) (x : ℂ) = picardTC L (x : ℂ) w := rfl
    rw [hstep_eq]
    unfold picardTC w0C remHC
    rw [hw_eq, ← Complex.ofReal_exp, ← Complex.ofReal_sub,
      logFactC_ofReal (by linarith), logFactC_ofReal (by linarith),
      logFactC_ofReal (by linarith)]
    have hcast :
        (((L : ℂ) + (Analytic.logFact x : ℂ)) / (x : ℂ) -
          ((Analytic.logFact (Real.exp w.re) : ℂ) -
            (Analytic.logFact (Real.exp w.re - x) : ℂ) - (x : ℂ) * (w.re : ℂ)) / (x : ℂ)) =
        ((((L + Analytic.logFact x) / x -
          (Analytic.logFact (Real.exp w.re) -
            Analytic.logFact (Real.exp w.re - x) - x * w.re) / x : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hcast, Complex.ofReal_im]

/-- Existence of a holomorphic continuation `fC` of `curve t` on `ball m (m^2 / (2 * L))`
satisfying `‖fC z - exp (w0C L z)‖ ≤ 25 * m` on `closedBall m (m^2 / (4 * L))`. -/
theorem exists_holomorphic_curve_approx {t m : ℝ} (ht : 1 < t)
    (hm : 100 ≤ m) (hLm : 100 ≤ Real.log t / m) :
    let L := Real.log t
    let r := m ^ 2 / (4 * L)
    ∃ fC : ℂ → ℂ,
      DifferentiableOn ℂ fC (ball (m : ℂ) (2 * r)) ∧
      (∀ x : ℝ, |(x : ℝ) - m| < 2 * r → fC (x : ℂ) = (Analytic.curve t x : ℂ)) ∧
      (∀ z ∈ closedBall (m : ℂ) r, ‖fC z - Complex.exp (w0C L z)‖ ≤ 25 * m) := by
  intro L r
  have hmpos : 0 < m := by linarith
  have hLpos : 0 < L := by
    have := (le_div_iff₀ hmpos).mp hLm; linarith
  have h2r_eq : 2 * r = m ^ 2 / (2 * L) := by simp only [r]; ring
  set U : Set ℂ := ball (m : ℂ) (2 * r)
  have hU_sub : U ⊆ closedBall (m : ℂ) (m ^ 2 / (2 * L)) := by
    rw [← h2r_eq]; exact ball_subset_closedBall
  obtain ⟨hiter_in, hiter_step⟩ := picardIterC_in_and_step (L := L) hm hLm
  have hiter_diff : ∀ n : ℕ, DifferentiableOn ℂ (picardIterC L n) U := by
    intro n; simpa only [U, h2r_eq] using picardIterC_differentiableOn (L := L) hm hLm n
  -- Define limit `wLim z = w0C L z + ∑' n, (picardIterC L (n + 1) z - picardIterC L n z)`
  let wLim : ℂ → ℂ := fun z =>
    w0C L z + ∑' n : ℕ, (picardIterC L (n + 1) z - picardIterC L n z)
  have hgeom : Summable (fun n : ℕ => (1 / 10 : ℝ) ^ n * (1 / 1000 : ℝ)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have hwLim_tendsto : TendstoUniformlyOn (picardIterC L) wLim atTop
      (closedBall (m : ℂ) (m ^ 2 / (2 * L))) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have htail : Tendsto (fun N : ℕ => ∑' k : ℕ, (1 / 10 : ℝ) ^ (k + N) * (1 / 1000 : ℝ))
        atTop (𝓝 0) := tendsto_sum_nat_add (fun k => (1 / 10 : ℝ) ^ k * (1 / 1000 : ℝ))
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htail ε hε
    refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN z hz => ?_⟩
    have hbd : ∀ k : ℕ, ‖picardIterC L (k + 1) z - picardIterC L k z‖ ≤
        (1 / 10 : ℝ) ^ k * (1 / 1000 : ℝ) := fun k =>
      (hiter_step k z hz).trans (mul_le_mul_of_nonneg_left
        (norm_picardTC_sub_w0C_le hm hLm hz (mem_closedBall_self (by norm_num))).2 (by positivity))
    have hsn : Summable (fun k : ℕ => ‖picardIterC L (k + 1) z - picardIterC L k z‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd hgeom
    have hteles : ∀ M : ℕ, w0C L z + ∑ k ∈ Finset.range M,
        (picardIterC L (k + 1) z - picardIterC L k z) = picardIterC L M z := fun M => by
      induction M with
      | zero => simp [picardIterC]
      | succ M ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; ring
    have hdiff : wLim z - picardIterC L N z =
        ∑' k : ℕ, (picardIterC L (k + N + 1) z - picardIterC L (k + N) z) := by
      dsimp only [wLim]
      rw [← hteles N, ← hsn.of_norm.sum_add_tsum_nat_add N]
      ring
    rw [dist_eq_norm, hdiff]
    have hsnN : Summable (fun k : ℕ => ‖picardIterC L (k + N + 1) z - picardIterC L (k + N) z‖) :=
      (summable_nat_add_iff N).mpr hsn
    have hgeomN : Summable (fun k : ℕ => (1 / 10 : ℝ) ^ (k + N) * (1 / 1000 : ℝ)) :=
      (summable_nat_add_iff N).mpr hgeom
    have hle := (norm_tsum_le_tsum_norm hsnN).trans
      (hsnN.tsum_le_tsum (fun k => hbd (k + N)) hgeomN)
    have hlt := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => by positivity)] at hlt
    exact lt_of_le_of_lt hle hlt
  have hwLim_diff : DifferentiableOn ℂ wLim U :=
    (hwLim_tendsto.mono hU_sub).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall hiter_diff) isOpen_ball
  have hwLim_dist : ∀ z ∈ closedBall (m : ℂ) (m ^ 2 / (2 * L)),
      ‖wLim z - w0C L z‖ ≤ (10 / 9 : ℝ) * (10 * ‖z‖ / Real.exp (w0C L z).re) := by
    intro z hz
    have hbd : ∀ k : ℕ, ‖picardIterC L (k + 1) z - picardIterC L k z‖ ≤
        (1 / 10 : ℝ) ^ k * (10 * ‖z‖ / Real.exp (w0C L z).re) := fun k => hiter_step k z hz
    have hsum2 : Summable (fun k : ℕ => (1 / 10 : ℝ) ^ k * (10 * ‖z‖ / Real.exp (w0C L z).re)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
    have hsn : Summable (fun k : ℕ => ‖picardIterC L (k + 1) z - picardIterC L k z‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd hsum2
    have hsub : wLim z - w0C L z = ∑' n : ℕ, (picardIterC L (n + 1) z - picardIterC L n z) := by
      dsimp only [wLim]; ring
    rw [hsub]
    calc ‖∑' n : ℕ, (picardIterC L (n + 1) z - picardIterC L n z)‖
        ≤ ∑' n : ℕ, ‖picardIterC L (n + 1) z - picardIterC L n z‖ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' n : ℕ, (1 / 10 : ℝ) ^ n * (10 * ‖z‖ / Real.exp (w0C L z).re) :=
          hsn.tsum_le_tsum hbd hsum2
      _ = (∑' n : ℕ, (1 / 10 : ℝ) ^ n) * (10 * ‖z‖ / Real.exp (w0C L z).re) := tsum_mul_right
      _ = (10 / 9 : ℝ) * (10 * ‖z‖ / Real.exp (w0C L z).re) := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hwLim_in : ∀ z ∈ closedBall (m : ℂ) (m ^ 2 / (2 * L)),
      wLim z ∈ closedBall (w0C L z) (1 / 8) := fun z hz => by
    rw [mem_closedBall, dist_eq_norm]
    have h1 := hwLim_dist z hz
    have h2 := (norm_picardTC_sub_w0C_le hm hLm hz (mem_closedBall_self (by norm_num))).2
    linarith
  have hwLim_fix : ∀ z ∈ closedBall (m : ℂ) (m ^ 2 / (2 * L)),
      picardTC L z (wLim z) = wLim z := by
    intro z hz
    have ht1 : Tendsto (fun n => picardIterC L n z) atTop (𝓝 (wLim z)) :=
      hwLim_tendsto.tendsto_at hz
    have ht2 : Tendsto (fun n => picardIterC L (n + 1) z) atTop (𝓝 (wLim z)) :=
      ht1.comp (tendsto_add_atTop_nat 1)
    have hcont : ContinuousWithinAt (picardTC L z) (closedBall (w0C L z) (1 / 4)) (wLim z) :=
      (differentiableOn_picardTC_snd hm hLm hz).continuousOn (wLim z)
        (closedBall_subset_closedBall (by norm_num) (hwLim_in z hz))
    have ht3 : Tendsto (fun n => picardTC L z (picardIterC L n z)) atTop
        (𝓝 (picardTC L z (wLim z))) :=
      hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht1
        (Eventually.of_forall fun n =>
          closedBall_subset_closedBall (by norm_num) (hiter_in n z hz)))
    exact tendsto_nhds_unique ht3 ht2
  -- Define `fC z = Complex.exp (wLim z)`
  refine ⟨fun z => Complex.exp (wLim z),
    Complex.differentiable_exp.comp_differentiableOn hwLim_diff, ?_, ?_⟩
  · intro x hx
    have hx_cl : (x : ℂ) ∈ closedBall (m : ℂ) (m ^ 2 / (2 * L)) := by
      rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        ← h2r_eq]
      exact hx.le
    obtain ⟨hx_re, _, hw0_re, _⟩ := w0C_bounds hm hLm hx_cl
    simp only [Complex.ofReal_re] at hx_re
    have hiter_real : ∀ n : ℕ, (picardIterC L n (x : ℂ)).im = 0 :=
      picardIterC_real_im_zero hm hLm (h2r_eq ▸ hx)
    have hw_im0 : (wLim (x : ℂ)).im = 0 := by
      have ht : Tendsto (fun n => (picardIterC L n (x : ℂ)).im) atTop (𝓝 (wLim (x : ℂ)).im) :=
        Complex.continuous_im.continuousAt.tendsto.comp (hwLim_tendsto.tendsto_at hx_cl)
      have hconst : (fun n => (picardIterC L n (x : ℂ)).im) = fun _ => (0 : ℝ) :=
        funext hiter_real
      rw [hconst] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    have hw_real : wLim (x : ℂ) = (((wLim (x : ℂ)).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simp [hw_im0])
    set wr : ℝ := (wLim (x : ℂ)).re
    have hfix := hwLim_fix (x : ℂ) hx_cl
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hbinomC : logFactC (Complex.exp (wLim (x : ℂ))) - logFactC (x : ℂ) -
        logFactC (Complex.exp (wLim (x : ℂ)) - (x : ℂ)) = (L : ℂ) := by
      unfold picardTC w0C remHC at hfix
      have hmul := congr_arg (· * (x : ℂ)) hfix
      rw [sub_mul, div_mul_cancel₀ _ hx_ne, div_mul_cancel₀ _ hx_ne] at hmul
      linear_combination -hmul
    have hwr_ge : 50000 * m ≤ Real.exp wr := by
      have hw_cl := hwLim_in (x : ℂ) hx_cl
      rw [mem_closedBall, dist_eq_norm] at hw_cl
      have hw_re_diff : |wr - (w0C L (x : ℂ)).re| ≤ 1 / 8 := by
        simpa only [wr, Complex.sub_re] using
          (Complex.abs_re_le_norm (wLim (x : ℂ) - w0C L (x : ℂ))).trans hw_cl
      have hsplit : Real.exp (w0C L (x : ℂ)).re ≥ Real.exp (80 + Real.log m) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_add, Real.exp_log hmpos] at hsplit
      have h1 := exp_ge_large_of_ge (x := 80) (by norm_num)
      have h2 : Real.exp ((w0C L (x : ℂ)).re - 1 / 4) ≤ Real.exp wr :=
        Real.exp_le_exp.mpr (by linarith [(abs_le.mp hw_re_diff).1])
      rw [Real.exp_sub] at h2
      have h3 : Real.exp (w0C L (x : ℂ)).re / 2 ≤
          Real.exp (w0C L (x : ℂ)).re / Real.exp (1 / 4 : ℝ) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) exp_one_fourth_le_two
      nlinarith
    have hx_le : x ≤ 2 * m := by
      have h1 := (abs_le.mp hx.le).2
      have h2 : 2 * r ≤ m / 200 := by
        rw [h2r_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
        have := (le_div_iff₀ hmpos).mp hLm; nlinarith
      linarith
    rw [hw_real, ← Complex.ofReal_exp, ← Complex.ofReal_sub,
      logFactC_ofReal (by linarith), logFactC_ofReal (by linarith),
      logFactC_ofReal (by linarith)] at hbinomC
    have hbinomR : Analytic.binomLog (Real.exp wr) x = Real.log t := by
      unfold Analytic.binomLog
      have hre := congr_arg Complex.re hbinomC
      simpa [L] using hre
    have hcurve_eq : Real.exp wr = Analytic.curve t x :=
      (Analytic.exists_unique_curve ht (by linarith : 0 < x)).unique
        ⟨by linarith, hbinomR⟩
        ⟨Analytic.curve_ge ht (by linarith), Analytic.binomLog_curve ht (by linarith)⟩
    dsimp only
    rw [hw_real, ← Complex.ofReal_exp, hcurve_eq]
  · intro z hz
    have hz2 : z ∈ closedBall (m : ℂ) (m ^ 2 / (2 * L)) := by
      have hle : r ≤ m ^ 2 / (2 * L) := by rw [← h2r_eq]; linarith [show 0 < r by positivity]
      exact closedBall_subset_closedBall hle hz
    obtain ⟨_, hz_norm, _, _⟩ := w0C_bounds hm hLm hz2
    have hdist := hwLim_dist z hz2
    have hsmall : ‖wLim z - w0C L z‖ ≤ 1 := by
      have h2 := (norm_picardTC_sub_w0C_le hm hLm hz2 (mem_closedBall_self (by norm_num))).2
      linarith
    have hfac : Complex.exp (wLim z) - Complex.exp (w0C L z) =
        Complex.exp (w0C L z) * (Complex.exp (wLim z - w0C L z) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; ring_nf
    rw [hfac, norm_mul, Complex.norm_exp]
    calc Real.exp (w0C L z).re * ‖Complex.exp (wLim z - w0C L z) - 1‖
        ≤ Real.exp (w0C L z).re * (2 * ‖wLim z - w0C L z‖) :=
          mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le hsmall) (Real.exp_pos _).le
      _ ≤ Real.exp (w0C L z).re *
            (2 * ((10 / 9 : ℝ) * (10 * ‖z‖ / Real.exp (w0C L z).re))) := by gcongr
      _ = (200 / 9 : ℝ) * ‖z‖ := by field_simp [(Real.exp_pos _).ne']; ring
      _ ≤ (200 / 9 : ℝ) * ((101 / 100 : ℝ) * m) := by gcongr
      _ ≤ 25 * m := by linarith

/-! ## Section 4: Restriction of Complex Derivatives to `ℝ` and Main Higher-Derivative Theorem -/

private lemma differentiableOn_iteratedDeriv_complex {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) : ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k f) U
  | 0 => by simpa [iteratedDeriv_zero] using hf
  | k + 1 => by
    rw [iteratedDeriv_succ]
    exact (differentiableOn_iteratedDeriv_complex hU hf k).deriv hU

/-- If `f : ℂ → ℂ` is holomorphic on an open set `U` and agrees with `g : ℝ → ℝ` on real points
of `U`, then `iteratedDeriv k f (x : ℂ) = (iteratedDeriv k g x : ℂ)` and `g` is smooth on
`U ∩ ℝ`. -/
lemma iteratedDeriv_ofReal_eq {f : ℂ → ℂ} {g : ℝ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hfg : ∀ x : ℝ, (x : ℂ) ∈ U → f (x : ℂ) = (g x : ℂ)) :
    ∀ k : ℕ, ∀ x : ℝ, (x : ℂ) ∈ U →
      iteratedDeriv k f (x : ℂ) = ((iteratedDeriv k g x : ℝ) : ℂ) ∧
      HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) f (x : ℂ)).re x
  | 0, x, hx => by
    have hda : HasDerivAt f (deriv f (x : ℂ)) (x : ℂ) :=
      (hf.differentiableAt (hU.mem_nhds hx)).hasDerivAt
    have hre_d : HasDerivAt (fun r : ℝ => (f (r : ℂ)).re) (deriv f (x : ℂ)).re x :=
      hda.real_of_complex
    have hev : (fun r : ℝ => (f (r : ℂ)).re) =ᶠ[𝓝 x] g := by
      filter_upwards [Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (hU.mem_nhds hx)]
        with r hr
      rw [hfg r hr, Complex.ofReal_re]
    refine ⟨by simpa using hfg x hx, ?_⟩
    simpa [iteratedDeriv_zero, iteratedDeriv_one] using hre_d.congr_of_eventuallyEq hev.symm
  | k + 1, x, hx => by
    have hfk : DifferentiableOn ℂ (iteratedDeriv k f) U :=
      differentiableOn_iteratedDeriv_complex hU hf k
    have hfg_k : ∀ r : ℝ, (r : ℂ) ∈ U →
        iteratedDeriv k f (r : ℂ) = ((iteratedDeriv k g r : ℝ) : ℂ) :=
      fun r hr => (iteratedDeriv_ofReal_eq hU hf hfg k r hr).1
    have hda : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f (x : ℂ)) (x : ℂ) := by
      rw [iteratedDeriv_succ]
      exact (hfk.differentiableAt (hU.mem_nhds hx)).hasDerivAt
    have him0 : (iteratedDeriv (k + 1) f (x : ℂ)).im = 0 := by
      have him_d : HasDerivAt (fun r : ℝ => (iteratedDeriv k f (r : ℂ)).im)
          (iteratedDeriv (k + 1) f (x : ℂ)).im x := by
        have hmul := ((hasDerivAt_const (x : ℂ) (-Complex.I)).mul hda).real_of_complex
        simpa [Complex.mul_re, Complex.I_re, Complex.I_im] using hmul
      have hev0 : (fun r : ℝ => (iteratedDeriv k f (r : ℂ)).im) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (hU.mem_nhds hx)]
          with r hr
        rw [hfg_k r hr, Complex.ofReal_im]
      exact (him_d.congr_of_eventuallyEq hev0.symm).unique (hasDerivAt_const x 0)
    have hre_eq : (iteratedDeriv (k + 1) f (x : ℂ)).re = iteratedDeriv (k + 1) g x := by
      rw [iteratedDeriv_succ (n := k) (f := g)]
      exact (iteratedDeriv_ofReal_eq hU hf hfg k x hx).2.deriv.symm
    have hfk1 : DifferentiableOn ℂ (iteratedDeriv (k + 1) f) U :=
      differentiableOn_iteratedDeriv_complex hU hf (k + 1)
    have hda1 : HasDerivAt (iteratedDeriv (k + 1) f)
        (iteratedDeriv (k + 2) f (x : ℂ)) (x : ℂ) := by
      rw [iteratedDeriv_succ (n := k + 1) (f := f)]
      exact (hfk1.differentiableAt (hU.mem_nhds hx)).hasDerivAt
    have hre1 : HasDerivAt (fun r : ℝ => (iteratedDeriv (k + 1) f (r : ℂ)).re)
        (iteratedDeriv (k + 2) f (x : ℂ)).re x := hda1.real_of_complex
    have hev1 : (fun r : ℝ => (iteratedDeriv (k + 1) f (r : ℂ)).re) =ᶠ[𝓝 x]
        iteratedDeriv (k + 1) g := by
      filter_upwards [Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (hU.mem_nhds hx)]
        with r hr
      rw [iteratedDeriv_succ (n := k) (f := g)]
      exact (iteratedDeriv_ofReal_eq hU hf hfg k r hr).2.deriv.symm
    refine ⟨Complex.ext (by simpa using hre_eq) (by simpa using him0),
      hre1.congr_of_eventuallyEq hev1.symm⟩

private lemma hFactor_deriv_bound {m : ℝ} (hm : 100 ≤ m) (j : ℕ) :
    let hR : ℝ → ℝ := fun u => Real.exp (Analytic.logFact u / u)
    |iteratedDeriv j hR m| ≤ (j.factorial : ℝ) * (6 * m) / (m / 2) ^ j := by
  intro hR
  let hC : ℂ → ℂ := fun z => Complex.exp (logFactC z / z)
  have hmpos : 0 < m := by linarith
  have hR_pos : 0 < m / 2 := by linarith
  have hsub_open : ball (m : ℂ) (3 * m / 4) ⊆ {z : ℂ | 2 < z.re} := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have h1 : |z.re - m| ≤ ‖z - (m : ℂ)‖ := by simpa using Complex.abs_re_le_norm (z - (m : ℂ))
    change 2 < z.re
    linarith [(abs_le.mp (h1.trans hz.le)).1]
  have hdiff : DifferentiableOn ℂ hC (ball (m : ℂ) (3 * m / 4)) := by
    intro z hz
    have hz_re : 2 < z.re := hsub_open hz
    have hne : z ≠ 0 := by intro h0; rw [h0] at hz_re; simp at hz_re; linarith
    have hlf := differentiableOn_logFactC.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show 2 < z.re from hz_re))
    exact (DifferentiableAt.comp (g := Complex.exp) z Complex.differentiableAt_exp
      (hlf.div differentiableAt_id hne)).differentiableWithinAt
  have hcl : DiffContOnCl ℂ hC (ball (m : ℂ) (m / 2)) := by
    have hsub : closedBall (m : ℂ) (m / 2) ⊆ ball (m : ℂ) (3 * m / 4) :=
      closedBall_subset_ball (by linarith)
    refine ⟨hdiff.mono (ball_subset_closedBall.trans hsub), ?_⟩
    rw [closure_ball (m : ℂ) hR_pos.ne']
    exact (hdiff.mono hsub).continuousOn
  have hC_bd : ∀ z ∈ sphere (m : ℂ) (m / 2), ‖hC z‖ ≤ 6 * m := by
    intro z hz
    have hclz := sphere_subset_closedBall hz
    rw [mem_closedBall, dist_eq_norm] at hclz
    have hz_re : m / 2 ≤ z.re := by
      have h1 : |z.re - m| ≤ ‖z - (m : ℂ)‖ := by simpa using Complex.abs_re_le_norm (z - (m : ℂ))
      linarith [(abs_le.mp (h1.trans hclz)).1]
    have hz_norm_ge : m / 2 ≤ ‖z‖ := hz_re.trans (Complex.re_le_norm z)
    have hz_norm_le : ‖z‖ ≤ (3 / 2 : ℝ) * m := by
      calc ‖z‖ = ‖(m : ℂ) + (z - (m : ℂ))‖ := by ring_nf
        _ ≤ ‖(m : ℂ)‖ + ‖z - (m : ℂ)‖ := norm_add_le _ _
        _ = m + ‖z - (m : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hmpos.le]
        _ ≤ m + m / 2 := by linarith
        _ = (3 / 2 : ℝ) * m := by ring
    have hz_ne : z ≠ 0 := by intro h0; rw [h0] at hz_re; simp at hz_re; linarith
    have hz1_re : m / 2 + 1 ≤ (z + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
    have hz1_norm_le : ‖z + 1‖ ≤ 2 * m := by
      calc ‖z + 1‖ ≤ ‖z‖ + 1 := by simpa using norm_add_le z 1
        _ ≤ (3 / 2 : ℝ) * m + 1 := by linarith
        _ ≤ 2 * m := by linarith
    have hlogz1_re : (Complex.log (z + 1)).re ≤ Real.log (2 * m) := by
      rw [Complex.log_re]
      exact Real.log_le_log (by linarith [Complex.re_le_norm (z + 1)]) hz1_norm_le
    have hlogz1_norm : ‖Complex.log (z + 1)‖ ≤ Real.log (2 * m) + Real.pi := by
      have hre_nn : 0 ≤ (Complex.log (z + 1)).re := by
        rw [Complex.log_re]; exact Real.log_nonneg (by linarith [Complex.re_le_norm (z + 1)])
      calc ‖Complex.log (z + 1)‖ ≤ |(Complex.log (z + 1)).re| + |(Complex.log (z + 1)).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ ≤ Real.log (2 * m) + Real.pi := by
            rw [abs_of_nonneg hre_nn, Complex.log_im]; linarith [Complex.abs_arg_le_pi (z + 1)]
    have hJ1_bd : |1 - Analytic.binetJ 1| ≤ 1 := by
      have hpos : 0 < Analytic.binetJ 1 := Analytic.binetJ_pos zero_lt_one
      have hlt : Analytic.binetJ 1 < 1 / 12 := by simpa using Analytic.binetJ_lt zero_lt_one
      rw [abs_le]; constructor <;> linarith
    set rem : ℂ := (1 / (2 * z)) * Complex.log (z + 1) +
        (-1 + binetJC (z + 1) + ((1 - Analytic.binetJ 1 : ℝ) : ℂ)) / z
    have hsplit : logFactC z / z = Complex.log (z + 1) - 1 + rem := by
      unfold logFactC; simp only [rem]; field_simp [hz_ne]; ring
    have hrem : ‖rem‖ ≤ 2 := by
      have h1 : ‖(1 / (2 * z)) * Complex.log (z + 1)‖ ≤ 1 := by
        rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, one_div_mul_eq_div]
        rw [div_le_one (by linarith)]
        have hsqrt : Real.log (2 * m) ≤ 2 * (2 * m) ^ ((1 : ℝ) / 2) := by
          have h := log_le_rpow_div (by positivity : (0 : ℝ) < 2 * m)
            (by norm_num : (0 : ℝ) < 1 / 2)
          have heq : (2 * m) ^ ((1 : ℝ) / 2) / (1 / 2 : ℝ) = 2 * (2 * m) ^ ((1 : ℝ) / 2) := by ring
          linarith
        have hsq_le : (2 * m) ^ ((1 : ℝ) / 2) ≤ (2 / 10 : ℝ) * m := by
          have h1' : 2 * m ≤ ((2 / 10 : ℝ) * m) ^ 2 := by nlinarith
          have h2' := Real.rpow_le_rpow (by positivity) h1' (by norm_num : (0 : ℝ) ≤ 1 / 2)
          have h3' : (((2 / 10 : ℝ) * m) ^ 2) ^ ((1 : ℝ) / 2) = (2 / 10 : ℝ) * m := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          linarith
        linarith [Real.pi_lt_four]
      have h2 : ‖(-1 + binetJC (z + 1) + ((1 - Analytic.binetJ 1 : ℝ) : ℂ)) / z‖ ≤ 1 := by
        rw [norm_div, div_le_one (by linarith)]
        have hJle : ‖binetJC (z + 1)‖ ≤ 1 := by
          refine (norm_binetJC_le (by linarith)).trans ?_
          rw [div_le_one (by linarith)]; linarith
        calc ‖-1 + binetJC (z + 1) + ((1 - Analytic.binetJ 1 : ℝ) : ℂ)‖
            ≤ ‖(-1 : ℂ) + binetJC (z + 1)‖ + ‖((1 - Analytic.binetJ 1 : ℝ) : ℂ)‖ := norm_add_le _ _
          _ ≤ (‖(-1 : ℂ)‖ + ‖binetJC (z + 1)‖) + |1 - Analytic.binetJ 1| := by
              rw [Complex.norm_real, Real.norm_eq_abs]; gcongr; exact norm_add_le _ _
          _ ≤ 3 := by simp only [norm_neg, norm_one]; linarith
          _ ≤ ‖z‖ := by linarith
      calc ‖rem‖ ≤ _ + _ := norm_add_le _ _
        _ ≤ 1 + 1 := add_le_add h1 h2
        _ = 2 := by norm_num
    have hre_le : (logFactC z / z).re ≤ Real.log (2 * m) + 1 := by
      rw [hsplit, Complex.add_re, Complex.sub_re, Complex.one_re]
      linarith [(abs_le.mp ((Complex.abs_re_le_norm rem).trans hrem)).2]
    dsimp only [hC]
    rw [Complex.norm_exp]
    calc Real.exp (logFactC z / z).re
        ≤ Real.exp (Real.log (2 * m) + 1) := Real.exp_le_exp.mpr hre_le
      _ = (2 * m) * Real.exp 1 := by rw [Real.exp_add, Real.exp_log (by positivity)]
      _ ≤ (2 * m) * 3 := by nlinarith [Real.exp_one_lt_three]
      _ = 6 * m := by ring
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hR_pos hcl hC_bd
  have hagree : ∀ x : ℝ, (x : ℂ) ∈ ball (m : ℂ) (3 * m / 4) → hC (x : ℂ) = (hR x : ℂ) := by
    intro x hx
    have hx_re : 2 < x := by simpa using hsub_open hx
    dsimp only [hC, hR]
    rw [logFactC_ofReal hx_re, ← Complex.ofReal_div, ← Complex.ofReal_exp]
  have heq := (iteratedDeriv_ofReal_eq isOpen_ball hdiff hagree j m
    (mem_ball_self (by linarith))).1
  rw [heq, Complex.norm_real, Real.norm_eq_abs] at hcauchy
  exact hcauchy

/-- **Main Higher-Derivative Theorem for `Analytic.curve t`**:
For `t > 1` (`L = log t`), `m ≥ 100`, `L / m ≥ 100`, and any `k` with `400 * k * m ≤ L` and
`300 * 4^k * k! ≤ (1 / 2) * exp (L / m)`:
1. `Analytic.curve t` is smooth (`HasDerivAt` up to order `k`) at `m`,
2. `0 < (-1)^k * iteratedDeriv k (Analytic.curve t) m` (strict sign, never vanishes!),
3. `|iteratedDeriv k (Analytic.curve t) m| ≤ 2 * m * ((3 / 2) * L / m^2)^k * exp (L / m)`. -/
theorem curve_iteratedDeriv_bounds {t m : ℝ} {k : ℕ} (ht : 1 < t)
    (hm : 100 ≤ m) (hLm : 100 ≤ Real.log t / m)
    (hk_small : 400 * (k : ℝ) * m ≤ Real.log t)
    (hk_err : 300 * (4 : ℝ) ^ k * (k.factorial : ℝ) ≤
      (1 / 2 : ℝ) * Real.exp (Real.log t / m)) :
    (∀ j ≤ k, HasDerivAt (iteratedDeriv j (Analytic.curve t))
      (iteratedDeriv (j + 1) (Analytic.curve t) m) m) ∧
    0 < (-1 : ℝ) ^ k * iteratedDeriv k (Analytic.curve t) m ∧
    |iteratedDeriv k (Analytic.curve t) m| ≤
      2 * m * ((3 / 2 : ℝ) * Real.log t / m ^ 2) ^ k * Real.exp (Real.log t / m) := by
  set L : ℝ := Real.log t
  set r : ℝ := m ^ 2 / (4 * L)
  have hmpos : 0 < m := by linarith
  have hLpos : 0 < L := by have := (le_div_iff₀ hmpos).mp hLm; linarith
  have hrpos : 0 < r := by positivity
  obtain ⟨fC, hfC_diff, hfC_real, hfC_approx⟩ := exists_holomorphic_curve_approx ht hm hLm
  -- Step 1: Smoothness of `Analytic.curve t` at `m` via `iteratedDeriv_ofReal_eq`
  have hreal_ball : ∀ x : ℝ, (x : ℂ) ∈ ball (m : ℂ) (2 * r) →
      fC (x : ℂ) = (Analytic.curve t x : ℂ) := by
    intro x hx
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hx
    exact hfC_real x hx
  have hderiv_curve : ∀ j ≤ k, HasDerivAt (iteratedDeriv j (Analytic.curve t))
      (iteratedDeriv (j + 1) (Analytic.curve t) m) m := by
    intro j _
    have h1 := (iteratedDeriv_ofReal_eq isOpen_ball hfC_diff hreal_ball j m
      (mem_ball_self (by positivity))).2
    have h2 := (iteratedDeriv_ofReal_eq isOpen_ball hfC_diff hreal_ball (j + 1) m
      (mem_ball_self (by positivity))).1
    rw [h2, Complex.ofReal_re] at h1
    exact h1
  -- Step 2: Cauchy bound on `(fC - F0C)^{(k)}(m)`
  let F0C : ℂ → ℂ := fun z => Complex.exp (w0C L z)
  let F0R : ℝ → ℝ := fun u => Real.exp (L / u) * Real.exp (Analytic.logFact u / u)
  have hF0C_diff : DifferentiableOn ℂ F0C (ball (m : ℂ) (2 * r)) := by
    intro z hz
    have hz_cl : z ∈ closedBall (m : ℂ) (m ^ 2 / (2 * L)) := by
      have : 2 * r = m ^ 2 / (2 * L) := by simp only [r]; ring
      rw [← this]; exact ball_subset_closedBall hz
    obtain ⟨hz_re, _, _, _⟩ := w0C_bounds hm hLm hz_cl
    have hne : z ≠ 0 := by intro h0; rw [h0] at hz_re; simp at hz_re; linarith
    have hlf := differentiableOn_logFactC.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show 2 < z.re by linarith))
    have hw0d : DifferentiableAt ℂ (w0C L) z :=
      ((differentiableAt_const _).add hlf).div differentiableAt_id hne
    exact (DifferentiableAt.comp (g := Complex.exp) z
      Complex.differentiableAt_exp hw0d).differentiableWithinAt
  have hF0_real : ∀ x : ℝ, (x : ℂ) ∈ ball (m : ℂ) (2 * r) → F0C (x : ℂ) = (F0R x : ℂ) := by
    intro x hx
    have hz_cl : (x : ℂ) ∈ closedBall (m : ℂ) (m ^ 2 / (2 * L)) := by
      have : 2 * r = m ^ 2 / (2 * L) := by simp only [r]; ring
      rw [← this]; exact ball_subset_closedBall hx
    obtain ⟨hx_re, _, _, _⟩ := w0C_bounds hm hLm hz_cl
    simp only [Complex.ofReal_re] at hx_re
    dsimp only [F0C, F0R, w0C]
    rw [logFactC_ofReal (by linarith), add_div, Complex.exp_add,
      ← Complex.ofReal_div, ← Complex.ofReal_div, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
      ← Complex.ofReal_mul]
  have hdiff_cl : DiffContOnCl ℂ (fun z => fC z - F0C z) (ball (m : ℂ) r) := by
    have hsub : closedBall (m : ℂ) r ⊆ ball (m : ℂ) (2 * r) :=
      closedBall_subset_ball (by linarith)
    have hd : DifferentiableOn ℂ (fun z => fC z - F0C z) (ball (m : ℂ) (2 * r)) :=
      hfC_diff.sub hF0C_diff
    refine ⟨hd.mono (ball_subset_closedBall.trans hsub), ?_⟩
    rw [closure_ball (m : ℂ) hrpos.ne']
    exact (hd.mono hsub).continuousOn
  have herr_cauchy : |iteratedDeriv k (Analytic.curve t) m - iteratedDeriv k F0R m| ≤
      (k.factorial : ℝ) * (25 * m) * (4 * L / m ^ 2) ^ k := by
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hrpos hdiff_cl
      (fun z hz => hfC_approx z (sphere_subset_closedBall hz))
    have hagree : ∀ x : ℝ, (x : ℂ) ∈ ball (m : ℂ) (2 * r) →
        fC (x : ℂ) - F0C (x : ℂ) = ((Analytic.curve t x - F0R x : ℝ) : ℂ) := fun x hx => by
      rw [hreal_ball x hx, hF0_real x hx, Complex.ofReal_sub]
    have heq := (iteratedDeriv_ofReal_eq isOpen_ball (hfC_diff.fun_sub hF0C_diff) hagree k m
      (mem_ball_self (by positivity))).1
    rw [heq, Complex.norm_real, Real.norm_eq_abs] at hc
    have hsub_id : iteratedDeriv k (fun x => Analytic.curve t x - F0R x) m =
        iteratedDeriv k (Analytic.curve t) m - iteratedDeriv k F0R m := by
      have hcd1 : ContDiffAt ℝ k (Analytic.curve t) m := by
        have hcdC := (hfC_diff.contDiffOn isOpen_ball (n := (k : ℕ∞))).contDiffAt
          (isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < 2 * r)))
        have hcdR : ContDiffAt ℝ k (fun x : ℝ => (fC (x : ℂ)).re) m := hcdC.real_of_complex
        refine hcdR.congr_of_eventuallyEq ?_
        filter_upwards [Complex.continuous_ofReal.continuousAt.preimage_mem_nhds
          (isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < 2 * r)))] with x hx
        rw [hreal_ball x hx, Complex.ofReal_re]
      have hcd2 : ContDiffAt ℝ k F0R m := by
        have hcdC := (hF0C_diff.contDiffOn isOpen_ball (n := (k : ℕ∞))).contDiffAt
          (isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < 2 * r)))
        have hcdR : ContDiffAt ℝ k (fun x : ℝ => (F0C (x : ℂ)).re) m := hcdC.real_of_complex
        refine hcdR.congr_of_eventuallyEq ?_
        filter_upwards [Complex.continuous_ofReal.continuousAt.preimage_mem_nhds
          (isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < 2 * r)))] with x hx
        rw [hF0_real x hx, Complex.ofReal_re]
      exact iteratedDeriv_sub hcd1 hcd2
    rw [hsub_id] at hc
    have hreq : (k.factorial : ℝ) * (25 * m) / r ^ k =
        (k.factorial : ℝ) * (25 * m) * (4 * L / m ^ 2) ^ k := by
      simp only [r, div_pow]; field_simp [hLpos.ne', hmpos.ne']
    linarith
  -- Step 3: Leibniz decomposition of `F0R = g * hR`
  let g : ℝ → ℝ := fun u => Real.exp (L / u)
  let hR : ℝ → ℝ := fun u => Real.exp (Analytic.logFact u / u)
  have hg_cd : ContDiffAt ℝ k g m := by
    have hdiv : ContDiffAt ℝ k (fun u : ℝ => L / u) m :=
      contDiffAt_const.div contDiffAt_id hmpos.ne'
    exact hdiv.exp
  have hhR_cd : ContDiffAt ℝ k hR m := by
    let hC : ℂ → ℂ := fun z => Complex.exp (logFactC z / z)
    have hsub_open : ball (m : ℂ) (m / 2) ⊆ {z : ℂ | 2 < z.re} := by
      intro z hz; rw [mem_ball, dist_eq_norm] at hz
      have h1 : |z.re - m| ≤ ‖z - (m : ℂ)‖ := by simpa using Complex.abs_re_le_norm (z - (m : ℂ))
      change 2 < z.re; linarith [(abs_le.mp (h1.trans hz.le)).1]
    have hdiff : DifferentiableOn ℂ hC (ball (m : ℂ) (m / 2)) := by
      intro z hz
      have hz_re : 2 < z.re := hsub_open hz
      have hne : z ≠ 0 := by intro h0; rw [h0] at hz_re; simp at hz_re; linarith
      exact (DifferentiableAt.comp (g := Complex.exp) z Complex.differentiableAt_exp
        ((differentiableOn_logFactC.differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
            (show 2 < z.re from hz_re))).div
          differentiableAt_id hne)).differentiableWithinAt
    have hcdC := (hdiff.contDiffOn isOpen_ball (n := (k : ℕ∞))).contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < m / 2)))
    have hcdR : ContDiffAt ℝ k (fun x : ℝ => (hC (x : ℂ)).re) m := hcdC.real_of_complex
    refine hcdR.congr_of_eventuallyEq ?_
    filter_upwards [Complex.continuous_ofReal.continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < m / 2)))] with x hx
    have hx_ball : (x : ℂ) ∈ ball (m : ℂ) (m / 2) := hx
    have hx_re : 2 < x := by simpa using hsub_open hx_ball
    dsimp only [hC, hR]
    rw [logFactC_ofReal hx_re, ← Complex.ofReal_div, ← Complex.ofReal_exp, Complex.ofReal_re]
  have hleib : iteratedDeriv k F0R m =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * iteratedDeriv j hR m *
        iteratedDeriv (k - j) g m := by
    have hmul_eq : F0R = hR * g := by ext u; dsimp [F0R, hR, g, Pi.mul_apply]; ring
    rw [hmul_eq, iteratedDeriv_mul hhR_cd hg_cd]
  obtain ⟨hg_lo, hg_ratio, hg_hi⟩ := iteratedDeriv_exp_div_bounds hLpos hmpos
  set G : ℝ := (-1 : ℝ) ^ k * iteratedDeriv k g m
  have hG_lo : (L / m ^ 2) ^ k * Real.exp (L / m) ≤ G := hg_lo k
  have hG_pos : 0 < G := lt_of_lt_of_le (by positivity) hG_lo
  have hG_hi : G ≤ ((3 / 2 : ℝ) * L / m ^ 2) ^ k * Real.exp (L / m) := hg_hi k (by linarith)
  have hh_lo : m / 8 ≤ hR m := by
    have h1 := (Analytic.logFact_div_bounds (by linarith : (1 : ℝ) ≤ m)).1
    have h2 : Real.exp (Real.log m - 2) ≤ hR m := Real.exp_le_exp.mpr h1.le
    rw [Real.exp_sub, Real.exp_log hmpos] at h2
    have he2 : Real.exp 2 ≤ 8 := by
      have h := Real.exp_one_lt_d9
      have heq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    exact (div_le_div_of_nonneg_left hmpos.le (Real.exp_pos 2) he2).trans h2
  have hh_hi : hR m ≤ m := by
    have h1 := (Analytic.logFact_div_bounds (by linarith : (1 : ℝ) ≤ m)).2
    have h2 : Real.log m - 1 / 2 + 13 / (12 * m) ≤ Real.log m := by
      have : 13 / (12 * m) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    calc hR m ≤ Real.exp (Real.log m) := Real.exp_le_exp.mpr (h1.le.trans h2)
      _ = m := Real.exp_log hmpos
  -- Bound the `j ≥ 1` Leibniz tail by `(1 / 4) * G * hR m`
  have htail_le : |∑ j ∈ Finset.Icc 1 k, (k.choose j : ℝ) * iteratedDeriv j hR m *
      iteratedDeriv (k - j) g m| ≤ (1 / 4 : ℝ) * (G * hR m) := by
    have hterm : ∀ j ∈ Finset.Icc 1 k,
        |(k.choose j : ℝ) * iteratedDeriv j hR m * iteratedDeriv (k - j) g m| ≤
          (6 * m * G) * (1 / 200 : ℝ) ^ j := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hch_le : (k.choose j : ℝ) * (j.factorial : ℝ) ≤ (k : ℝ) ^ j := by
        exact_mod_cast (by
          rw [mul_comm]; exact factorial_mul_choose_le_pow k j)
      have hh_j := hFactor_deriv_bound hm j
      have hg_j : |iteratedDeriv (k - j) g m| ≤ (m ^ 2 / L) ^ j * G := by
        have hpos_j : 0 ≤ (-1 : ℝ) ^ (k - j) * iteratedDeriv (k - j) g m :=
          le_trans (by positivity) (hg_lo (k - j))
        have habs : |iteratedDeriv (k - j) g m| =
            (-1 : ℝ) ^ (k - j) * iteratedDeriv (k - j) g m := by
          calc |iteratedDeriv (k - j) g m|
              = |(-1 : ℝ) ^ (k - j) * iteratedDeriv (k - j) g m| := by
                rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            _ = (-1 : ℝ) ^ (k - j) * iteratedDeriv (k - j) g m := abs_of_nonneg hpos_j
        rw [habs]
        exact hg_ratio k j hjk
      have hratio_le : 2 * (k : ℝ) * m / L ≤ 1 / 200 := by
        rw [div_le_iff₀ hLpos]; linarith
      calc (k.choose j : ℝ) * |iteratedDeriv j hR m| * |iteratedDeriv (k - j) g m|
          ≤ (k.choose j : ℝ) * ((j.factorial : ℝ) * (6 * m) / (m / 2) ^ j) *
              ((m ^ 2 / L) ^ j * G) := by gcongr
        _ = ((k.choose j : ℝ) * (j.factorial : ℝ)) * (6 * m * G) *
              ((m ^ 2 / L) ^ j / (m / 2) ^ j) := by ring
        _ ≤ (k : ℝ) ^ j * (6 * m * G) * ((m ^ 2 / L) ^ j / (m / 2) ^ j) := by gcongr
        _ = (6 * m * G) * (2 * (k : ℝ) * m / L) ^ j := by
            rw [← div_pow, mul_comm ((k : ℝ) ^ j), mul_assoc, ← mul_pow]
            congr 2; field_simp [hmpos.ne', hLpos.ne']
        _ ≤ (6 * m * G) * (1 / 200 : ℝ) ^ j := by gcongr
    have hgeom_sum : ∑ j ∈ Finset.Icc 1 k, (1 / 200 : ℝ) ^ j ≤ 1 / 199 := by
      have hid : ∀ n : ℕ, ∑ j ∈ Finset.Icc 1 n, (1 / 200 : ℝ) ^ j +
          (1 / 200 : ℝ) ^ n / 199 = 1 / 199 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have hset : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hset, Finset.sum_insert (by simp), pow_succ]
          linarith
      linarith [hid k, show (0 : ℝ) ≤ (1 / 200 : ℝ) ^ k / 199 by positivity]
    calc |∑ j ∈ Finset.Icc 1 k, (k.choose j : ℝ) * iteratedDeriv j hR m *
            iteratedDeriv (k - j) g m|
        ≤ ∑ j ∈ Finset.Icc 1 k,
            |(k.choose j : ℝ) * iteratedDeriv j hR m * iteratedDeriv (k - j) g m| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Icc 1 k, (6 * m * G) * (1 / 200 : ℝ) ^ j := Finset.sum_le_sum hterm
      _ = (6 * m * G) * ∑ j ∈ Finset.Icc 1 k, (1 / 200 : ℝ) ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ (6 * m * G) * (1 / 199 : ℝ) := by gcongr
      _ ≤ (1 / 4 : ℝ) * (G * hR m) := by nlinarith
  have hF0_split : (-1 : ℝ) ^ k * iteratedDeriv k F0R m =
      G * hR m + (-1 : ℝ) ^ k * ∑ j ∈ Finset.Icc 1 k,
        (k.choose j : ℝ) * iteratedDeriv j hR m * iteratedDeriv (k - j) g m := by
    rw [hleib]
    have hsplit_sum : ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * iteratedDeriv j hR m * iteratedDeriv (k - j) g m =
        hR m * iteratedDeriv k g m + ∑ j ∈ Finset.Icc 1 k,
          (k.choose j : ℝ) * iteratedDeriv j hR m * iteratedDeriv (k - j) g m := by
      have hset : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert (by simp)]
      simp [iteratedDeriv_zero]
    rw [hsplit_sum, mul_add]
    dsimp only [G]; ring
  have htail_abs : |(-1 : ℝ) ^ k * ∑ j ∈ Finset.Icc 1 k,
      (k.choose j : ℝ) * iteratedDeriv j hR m * iteratedDeriv (k - j) g m| ≤
      (1 / 4 : ℝ) * (G * hR m) := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact htail_le
  have hF0_lo : (3 / 4 : ℝ) * (G * hR m) ≤ (-1 : ℝ) ^ k * iteratedDeriv k F0R m := by
    rw [hF0_split]; linarith [(abs_le.mp htail_abs).1]
  have hF0_hi : (-1 : ℝ) ^ k * iteratedDeriv k F0R m ≤ (5 / 4 : ℝ) * (G * hR m) := by
    rw [hF0_split]; linarith [(abs_le.mp htail_abs).2]
  have hF0_lo2 : (m / 12) * (L / m ^ 2) ^ k * Real.exp (L / m) ≤
      (-1 : ℝ) ^ k * iteratedDeriv k F0R m := by
    have h1 : (m / 12) * (L / m ^ 2) ^ k * Real.exp (L / m) ≤ (3 / 4 : ℝ) * (G * hR m) := by
      have h2 : (L / m ^ 2) ^ k * Real.exp (L / m) * (m / 8) ≤ G * hR m :=
        mul_le_mul hG_lo hh_lo (by positivity) hG_pos.le
      nlinarith
    linarith
  -- Step 4: Combine main term `F0R` with Cauchy error `herr_cauchy`
  have herr_half : |iteratedDeriv k (Analytic.curve t) m - iteratedDeriv k F0R m| ≤
      (1 / 2 : ℝ) * ((m / 12) * (L / m ^ 2) ^ k * Real.exp (L / m)) := by
    have h1 : (k.factorial : ℝ) * (25 * m) * (4 * L / m ^ 2) ^ k ≤
        (1 / 2 : ℝ) * ((m / 12) * (L / m ^ 2) ^ k * Real.exp (L / m)) := by
      have hpow : (4 * L / m ^ 2) ^ k = (4 : ℝ) ^ k * (L / m ^ 2) ^ k := by
        rw [← mul_pow]; congr 1; ring
      rw [hpow]
      have h3 : (k.factorial : ℝ) * (25 * m) * ((4 : ℝ) ^ k * (L / m ^ 2) ^ k) =
          (m / 12) * (L / m ^ 2) ^ k * (300 * (4 : ℝ) ^ k * (k.factorial : ℝ)) := by ring
      rw [h3]
      have hnn : 0 ≤ (m / 12) * (L / m ^ 2) ^ k := by positivity
      calc (m / 12) * (L / m ^ 2) ^ k * (300 * (4 : ℝ) ^ k * (k.factorial : ℝ))
          ≤ (m / 12) * (L / m ^ 2) ^ k * ((1 / 2 : ℝ) * Real.exp (L / m)) :=
            mul_le_mul_of_nonneg_left hk_err hnn
        _ = (1 / 2 : ℝ) * ((m / 12) * (L / m ^ 2) ^ k * Real.exp (L / m)) := by ring
    exact herr_cauchy.trans h1
  have herr_signed : |(-1 : ℝ) ^ k * iteratedDeriv k (Analytic.curve t) m -
      (-1 : ℝ) ^ k * iteratedDeriv k F0R m| ≤
      (1 / 2 : ℝ) * ((m / 12) * (L / m ^ 2) ^ k * Real.exp (L / m)) := by
    rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact herr_half
  have hmain_pos : 0 < (m / 12) * (L / m ^ 2) ^ k * Real.exp (L / m) := by positivity
  have hsign : 0 < (-1 : ℝ) ^ k * iteratedDeriv k (Analytic.curve t) m := by
    have hlow := (abs_le.mp herr_signed).1
    linarith
  have hupper : |iteratedDeriv k (Analytic.curve t) m| ≤
      2 * m * ((3 / 2 : ℝ) * L / m ^ 2) ^ k * Real.exp (L / m) := by
    have habs : |iteratedDeriv k (Analytic.curve t) m| =
        (-1 : ℝ) ^ k * iteratedDeriv k (Analytic.curve t) m := by
      calc |iteratedDeriv k (Analytic.curve t) m|
          = |(-1 : ℝ) ^ k * iteratedDeriv k (Analytic.curve t) m| := by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        _ = (-1 : ℝ) ^ k * iteratedDeriv k (Analytic.curve t) m := abs_of_pos hsign
    rw [habs]
    have hhi_err := (abs_le.mp herr_signed).2
    have hF0_hi2 : (-1 : ℝ) ^ k * iteratedDeriv k F0R m ≤
        (5 / 4 : ℝ) * m * ((3 / 2 : ℝ) * L / m ^ 2) ^ k * Real.exp (L / m) := by
      have h1 : G * hR m ≤ ((3 / 2 : ℝ) * L / m ^ 2) ^ k * Real.exp (L / m) * m :=
        mul_le_mul hG_hi hh_hi (by positivity) (by positivity)
      linarith
    have hpow_le : (L / m ^ 2) ^ k ≤ ((3 / 2 : ℝ) * L / m ^ 2) ^ k := by
      gcongr; linarith
    have herr_hi2 : (1 / 2 : ℝ) * ((m / 12) * (L / m ^ 2) ^ k * Real.exp (L / m)) ≤
        (1 / 24 : ℝ) * m * ((3 / 2 : ℝ) * L / m ^ 2) ^ k * Real.exp (L / m) := by
      have h1 : (m / 12) * (L / m ^ 2) ^ k * Real.exp (L / m) ≤
          (m / 12) * ((3 / 2 : ℝ) * L / m ^ 2) ^ k * Real.exp (L / m) := by gcongr
      linarith
    have hterm_nn : 0 ≤ m * ((3 / 2 : ℝ) * L / m ^ 2) ^ k * Real.exp (L / m) := by positivity
    linarith
  exact ⟨hderiv_curve, hsign, hupper⟩

end SingmastersConjecture.Outer
