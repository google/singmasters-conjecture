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

/-! # Complex Holomorphic Continuation and Higher Derivatives of `curve t m`
Local holomorphic continuation of `m ↦ curve t m` on `ball m (m^2 / (2 * log t))` via Picard
iteration on `w = log n`, giving strict sign and upper bounds on `iteratedDeriv k (curve t) m`. -/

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
noncomputable def evalInvPoly (ps : List (ℝ × ℕ)) (x : ℝ) : ℝ := (ps.map fun p => p.1 / x ^ p.2).sum
private lemma invPoly_props {L : ℝ} (hL : 0 < L) : ∀ k : ℕ, ∀ p ∈ invPoly L k, 0 ≤ p.1 ∧ p.2 ≤ 2 * k
  | 0, p, hp => by simp only [invPoly, List.mem_singleton] at hp; subst hp; norm_num
  | k + 1, p, hp => by
    simp only [invPoly, stepInvPoly, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      at hp
    rcases hp with ⟨q, hq, rfl | rfl⟩ <;> obtain ⟨h1, h2⟩ := invPoly_props hL k q hq
    exacts [⟨mul_nonneg h1 hL.le, by omega⟩, ⟨mul_nonneg h1 (Nat.cast_nonneg _), by omega⟩]
private lemma evalInvPoly_nonneg {ps : List (ℝ × ℕ)} {x : ℝ} (hx : 0 < x)
    (hnn : ∀ p ∈ ps, 0 ≤ p.1) : 0 ≤ evalInvPoly ps x := List.sum_nonneg <| by
    simp only [List.mem_map, forall_exists_index, and_imp]
    rintro _ p hp rfl; exact div_nonneg (hnn p hp) (pow_pos hx _).le
private lemma evalInvPoly_step_bounds {L x : ℝ} {B : ℕ} (hL : 0 < L) (hx : 0 < x)
    {ps : List (ℝ × ℕ)} (hps : ∀ p ∈ ps, 0 ≤ p.1 ∧ p.2 ≤ B) :
    (L / x ^ 2) * evalInvPoly ps x ≤ evalInvPoly (stepInvPoly L ps) x ∧
    evalInvPoly (stepInvPoly L ps) x ≤ (L / x ^ 2 + (B : ℝ) / x) * evalInvPoly ps x := by
  induction ps with
  | nil => simp [evalInvPoly, stepInvPoly]
  | cons p rest ih =>
    obtain ⟨hp1, hp2⟩ := hps p List.mem_cons_self
    obtain ⟨ih1, ih2⟩ := ih fun q hq => hps q (List.mem_cons_of_mem _ hq)
    simp only [evalInvPoly, stepInvPoly, List.flatMap_cons, List.map_append, List.map_cons,
      List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at ih1 ih2 ⊢
    have h1 : p.1 * L / x ^ (p.2 + 2) = (L / x ^ 2) * (p.1 / x ^ p.2) := by
      rw [pow_add]; field_simp [hx.ne']
    have h2 : p.1 * (p.2 : ℝ) / x ^ (p.2 + 1) = ((p.2 : ℝ) / x) * (p.1 / x ^ p.2) := by
      rw [pow_succ]; field_simp [hx.ne']
    have hp_nn : 0 ≤ p.1 / x ^ p.2 := div_nonneg hp1 (pow_pos hx _).le
    have ht2_nn : 0 ≤ p.1 * (p.2 : ℝ) / x ^ (p.2 + 1) :=
      h2 ▸ mul_nonneg (div_nonneg (Nat.cast_nonneg _) hx.le) hp_nn
    have ht2_le : p.1 * (p.2 : ℝ) / x ^ (p.2 + 1) ≤ ((B : ℝ) / x) * (p.1 / x ^ p.2) :=
      h2 ▸ mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr hp2) hx.le) hp_nn
    constructor <;> nlinarith
private lemma hasDerivAt_evalInvPoly_mul_exp {L x : ℝ} (hx : 0 < x) (ps : List (ℝ × ℕ)) :
    HasDerivAt (fun u => evalInvPoly ps u * Real.exp (L / u))
      (-(evalInvPoly (stepInvPoly L ps) x * Real.exp (L / x))) x := by induction ps with
  | nil => simpa [evalInvPoly, stepInvPoly] using hasDerivAt_const x (0 : ℝ)
  | cons p rest ih =>
    have h1 : HasDerivAt (fun u => p.1 / u ^ p.2) (-(p.1 * (p.2 : ℝ) / x ^ (p.2 + 1))) x :=
      ((hasDerivAt_const x p.1).div (hasDerivAt_pow p.2 x) (pow_ne_zero p.2 hx.ne')).congr_deriv
        (by cases hb : p.2 with | zero => simp | succ b =>
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; rw [pow_succ, pow_succ]
          field_simp [hx.ne']; ring)
    have h2 : HasDerivAt (fun u => Real.exp (L / u)) (-(L / x ^ 2) * Real.exp (L / x)) x := by
      have hd : HasDerivAt (fun u : ℝ => L / u) (-(L / x ^ 2)) x :=
        ((hasDerivAt_const x L).div (hasDerivAt_id x) hx.ne').congr_deriv
          (by simp only [id_eq]; field_simp [hx.ne']; ring)
      simpa [mul_comm] using hd.exp
    have hterm : HasDerivAt (fun u => (p.1 / u ^ p.2) * Real.exp (L / u))
        (-((p.1 * L / x ^ (p.2 + 2) + p.1 * (p.2 : ℝ) / x ^ (p.2 + 1)) * Real.exp (L / x))) x :=
      (h1.mul h2).congr_deriv (by rw [pow_add]; field_simp [hx.ne']; ring)
    rw [show (fun u => evalInvPoly (p :: rest) u * Real.exp (L / u)) = fun u =>
        (p.1 / u ^ p.2) * Real.exp (L / u) + evalInvPoly rest u * Real.exp (L / u) by
      ext u; simp [evalInvPoly, add_mul]]
    exact (hterm.add ih).congr_deriv (by
      simp only [evalInvPoly, stepInvPoly, List.flatMap_cons, List.map_append, List.map_cons,
        List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]; ring)
/-- Exact closed form `(-1)^k * iteratedDeriv k (fun u => exp (L / u)) x =
evalInvPoly (invPoly L k) x * exp (L / x)` for all `x > 0`. -/
lemma iteratedDeriv_exp_div (L : ℝ) :
    ∀ k : ℕ, ∀ x : ℝ, 0 < x → iteratedDeriv k (fun u => Real.exp (L / u)) x =
        (-1 : ℝ) ^ k * (evalInvPoly (invPoly L k) x * Real.exp (L / x))
  | 0, x, _ => by simp [invPoly, evalInvPoly]
  | k + 1, x, hx => by
    have hev : (fun u => iteratedDeriv k (fun v => Real.exp (L / v)) u) =ᶠ[𝓝 x]
        fun u => (-1 : ℝ) ^ k * (evalInvPoly (invPoly L k) u * Real.exp (L / u)) :=
      Eventually.mono (eventually_gt_nhds hx) fun u hu => iteratedDeriv_exp_div L k u hu
    rw [iteratedDeriv_succ, hev.deriv_eq,
      ((hasDerivAt_evalInvPoly_mul_exp (L := L) hx (invPoly L k)).const_mul ((-1 : ℝ) ^ k)).deriv,
      pow_succ]; simp only [invPoly]; ring
/-- Exact sign, step ratio, lower, and upper bounds for
`iteratedDeriv k (fun u => exp (L / u)) x`. -/
lemma iteratedDeriv_exp_div_bounds {L x : ℝ} (hL : 0 < L) (hx : 0 < x) :
    (∀ k : ℕ, (L / x ^ 2) ^ k * Real.exp (L / x) ≤
      (-1 : ℝ) ^ k * iteratedDeriv k (fun u => Real.exp (L / u)) x) ∧
    (∀ k j : ℕ, j ≤ k → (-1 : ℝ) ^ (k - j) * iteratedDeriv (k - j) (fun u => Real.exp (L / u)) x ≤
        (x ^ 2 / L) ^ j * ((-1 : ℝ) ^ k * iteratedDeriv k (fun u => Real.exp (L / u)) x)) ∧
    (∀ k : ℕ, 4 * (k : ℝ) * x ≤ L → (-1 : ℝ) ^ k * iteratedDeriv k (fun u => Real.exp (L / u)) x ≤
        ((3 / 2 : ℝ) * L / x ^ 2) ^ k * Real.exp (L / x)) := by
  have hsign : ∀ k : ℕ, (-1 : ℝ) ^ k * iteratedDeriv k (fun u => Real.exp (L / u)) x =
      evalInvPoly (invPoly L k) x * Real.exp (L / x) := fun k => by
    rw [iteratedDeriv_exp_div L k x hx, ← mul_assoc, ← mul_pow]; simp
  have hstep_lo : ∀ k : ℕ, (L / x ^ 2) * evalInvPoly (invPoly L k) x ≤
      evalInvPoly (invPoly L (k + 1)) x :=
    fun k => (evalInvPoly_step_bounds hL hx (invPoly_props hL k)).1
  have hlo : ∀ k : ℕ, (L / x ^ 2) ^ k ≤ evalInvPoly (invPoly L k) x := fun k => by
    induction k with | zero => simp [invPoly, evalInvPoly] | succ k ih =>
      exact (pow_succ' (L / x ^ 2) k ▸ mul_le_mul_of_nonneg_left ih (by positivity)).trans
        (hstep_lo k)
  refine ⟨fun k => hsign k ▸ mul_le_mul_of_nonneg_right (hlo k) (Real.exp_pos _).le,
    fun k j hjk => ?_, fun k hk => ?_⟩
  · rw [hsign (k - j), hsign k]
    have hpoly : evalInvPoly (invPoly L (k - j)) x ≤
        (x ^ 2 / L) ^ j * evalInvPoly (invPoly L k) x := by
      induction j generalizing k with | zero => simp | succ j ih =>
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have h2 : evalInvPoly (invPoly L k') x ≤
            (x ^ 2 / L) * evalInvPoly (invPoly L (k' + 1)) x := by
          have := mul_le_mul_of_nonneg_left (hstep_lo k') (by positivity : 0 ≤ x ^ 2 / L)
          rwa [← mul_assoc, show (x ^ 2 / L) * (L / x ^ 2) = 1 by field_simp [hL.ne', hx.ne'],
            one_mul] at this
        rw [show k' + 1 - (j + 1) = k' - j by omega, pow_succ, mul_assoc]
        exact (ih k' (by omega)).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    exact (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le).trans_eq (by ring)
  · rw [hsign k]
    have hhi : ∀ j ≤ k, evalInvPoly (invPoly L j) x ≤ ((3 / 2 : ℝ) * L / x ^ 2) ^ j := fun j => by
      induction j with | zero => intro _; simp [invPoly, evalInvPoly] | succ j ih =>
        intro hj; have hdeg : ((2 * j : ℕ) : ℝ) / x ≤ (1 / 2 : ℝ) * (L / x ^ 2) := by
          have : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : j ≤ k)
          rw [div_le_iff₀ hx, show (1 / 2 : ℝ) * (L / x ^ 2) * x = L / (2 * x) by
            field_simp [hx.ne'], le_div_iff₀ (by positivity)]; push_cast; nlinarith
        exact ((evalInvPoly_step_bounds hL hx (invPoly_props hL j)).2.trans
          (mul_le_mul_of_nonneg_right (by linarith [show (3 / 2 : ℝ) * L / x ^ 2 =
            L / x ^ 2 + (1 / 2 : ℝ) * (L / x ^ 2) by ring])
            (evalInvPoly_nonneg hx (fun p hp => (invPoly_props hL j p hp).1)))).trans
          ((mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)).trans_eq
            (pow_succ' _ j).symm)
    exact mul_le_mul_of_nonneg_right (hhi k le_rfl) (Real.exp_pos _).le

/-! ## Section 2: Complex Gudermann Log-Factorial `logFactC` on `{z : ℂ | 2 < z.re}` -/
/-- Complex Gudermann term `(u + 1/2) * log (1 + 1 / u) - 1`. -/
noncomputable def gudermannTermC (u : ℂ) : ℂ := (u + 1 / 2) * Complex.log (1 + 1 / u) - 1
/-- Complex Binet–Gudermann series `∑' k, gudermannTermC (u + k)`. -/
noncomputable def binetJC (u : ℂ) : ℂ := ∑' k : ℕ, gudermannTermC (u + (k : ℂ))
/-- Complex smooth log-factorial `logFactC z`, matching `Analytic.logFact` on `(0, ∞)`. -/
noncomputable def logFactC (z : ℂ) : ℂ :=
  (z + 1 / 2) * Complex.log (z + 1) - (z + 1) + binetJC (z + 1) +
    ((1 - Analytic.binetJ 1 : ℝ) : ℂ)
private lemma re_ge_of_mem_closedBall {u w : ℂ} {R : ℝ} (hw : w ∈ closedBall u R) :
    u.re - R ≤ w.re := by
  have h := (Complex.abs_re_le_norm (w - u)).trans
    (by simpa [dist_eq_norm] using mem_closedBall.mp hw)
  simp only [Complex.sub_re, abs_le] at h; linarith
private lemma re_gt_of_mem_ball {u w : ℂ} {R : ℝ} (hw : w ∈ ball u R) : u.re - R < w.re := by
  have h := (Complex.abs_re_le_norm (w - u)).trans_lt (by simpa [dist_eq_norm] using mem_ball.mp hw)
  simp only [Complex.sub_re, abs_lt] at h; linarith
private lemma diffContOnCl_of_closedBall {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall c r)) : DiffContOnCl ℂ f (ball c r) :=
  ⟨hf.mono ball_subset_closedBall, by rw [closure_ball c hr.ne']; exact hf.continuousOn⟩
private lemma norm_le_of_mem_closedBall_real {m r : ℝ} (hm : 0 ≤ m) {z : ℂ}
    (hz : z ∈ closedBall (m : ℂ) r) : ‖z‖ ≤ m + r := by
  rw [mem_closedBall, dist_eq_norm] at hz
  calc ‖z‖ = ‖(m : ℂ) + (z - m)‖ := by ring_nf
    _ ≤ ‖(m : ℂ)‖ + ‖z - m‖ := norm_add_le _ _
    _ ≤ m + r := by rw [Complex.norm_real, Real.norm_of_nonneg hm]; linarith
private lemma norm_log_add_one_le {z : ℂ} {M B : ℝ} (hz : 1 ≤ (z + 1).re) (hzn : ‖z + 1‖ ≤ M)
    (him : |(Complex.log (z + 1)).im| ≤ B) :
    (Complex.log (z + 1)).re ≤ Real.log M ∧ ‖Complex.log (z + 1)‖ ≤ Real.log M + B := by
  have h1 : 1 ≤ ‖z + 1‖ := hz.trans (Complex.re_le_norm _)
  have hre_nn : 0 ≤ (Complex.log (z + 1)).re := by rw [Complex.log_re]; exact Real.log_nonneg h1
  have hre_le : (Complex.log (z + 1)).re ≤ Real.log M := by
    rw [Complex.log_re]; exact Real.log_le_log (by linarith) hzn
  exact ⟨hre_le, (Complex.norm_le_abs_re_add_abs_im _).trans
    (by rw [abs_of_nonneg hre_nn]; linarith)⟩
private lemma tendstoUniformlyOn_add_tsum {α : Type*} {g₀ : α → ℂ} {t : ℕ → α → ℂ}
    {U : Set α} {b : ℕ → ℝ} (hb : Summable b) (hb_nn : ∀ k, 0 ≤ b k)
    (hbd : ∀ u ∈ U, ∀ k : ℕ, ‖t k u‖ ≤ b k) :
    TendstoUniformlyOn (fun N u => g₀ u + ∑ k ∈ Finset.range N, t k u)
      (fun u => g₀ u + ∑' k : ℕ, t k u) atTop U := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (tendsto_sum_nat_add b) ε hε
  refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN u hu => ?_⟩
  have hsn : Summable (fun k : ℕ => ‖t k u‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hbd u hu) hb
  have hsnN : Summable (fun k : ℕ => ‖t (k + N) u‖) := (summable_nat_add_iff N).mpr hsn
  have hle : ‖∑' k : ℕ, t (k + N) u‖ ≤ ∑' k : ℕ, b (k + N) :=
    (norm_tsum_le_tsum_norm hsnN).trans (hsnN.tsum_le_tsum (fun k => hbd u hu (k + N))
      ((summable_nat_add_iff N).mpr hb))
  have hlt := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => hb_nn _)] at hlt
  rw [dist_eq_norm, show (g₀ u + ∑' k : ℕ, t k u) - (g₀ u + ∑ k ∈ Finset.range N, t k u) =
    ∑' k : ℕ, t (k + N) u by rw [← hsn.of_norm.sum_add_tsum_nat_add N]; ring]
  exact hle.trans_lt hlt
private lemma norm_gudermannTermC_le {u : ℂ} (hu : 2 ≤ u.re) :
    ‖gudermannTermC u‖ ≤ 2 / u.re ^ 2 := by
  have hure : 0 < u.re := (by linarith); have hng : u.re ≤ ‖u‖ := Complex.re_le_norm u
  have hnp : 0 < ‖u‖ := (by linarith); have hu0 : u ≠ 0 := norm_pos_iff.mp hnp
  set v : ℂ := 1 / u; have hv : ‖v‖ = 1 / ‖u‖ := by simp [v]
  have hv2 : ‖v‖ ≤ 1 / 2 := by rw [hv, div_le_iff₀ hnp]; linarith
  have htay := Complex.norm_log_sub_logTaylor_le 2 (by linarith : ‖v‖ < 1)
  rw [show Complex.logTaylor 3 v = v - v ^ 2 / 2 by
    simp [Complex.logTaylor_succ, Complex.logTaylor_zero]; ring] at htay
  have hinv : (1 - ‖v‖)⁻¹ ≤ 2 := by rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
  have hR : ‖Complex.log (1 + v) - (v - v ^ 2 / 2)‖ ≤ 2 / (3 * ‖u‖ ^ 3) :=
    htay.trans ((by rw [hv, one_div_pow]; norm_num :
      ‖v‖ ^ (2 + 1) * (1 - ‖v‖)⁻¹ / ((2 : ℝ) + 1) = (1 / ‖u‖ ^ 3) * (1 - ‖v‖)⁻¹ / 3) ▸
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (by positivity))
        (by norm_num)).trans_eq (by ring))
  have hsp : gudermannTermC u = -(1 / (4 * u ^ 2)) +
      (u + 1 / 2) * (Complex.log (1 + v) - (v - v ^ 2 / 2)) := by
    unfold gudermannTermC; linear_combination
      (by simp only [v]; field_simp [hu0]; ring :
        (u + 1 / 2) * (v - v ^ 2 / 2) - 1 = -(1 / (4 * u ^ 2)))
  have h1 : ‖-(1 / (4 * u ^ 2))‖ = 1 / (4 * ‖u‖ ^ 2) := by
    rw [norm_neg, norm_div, norm_one, norm_mul, Complex.norm_ofNat, norm_pow]
  have h2 : ‖(u + 1 / 2) * (Complex.log (1 + v) - (v - v ^ 2 / 2))‖ ≤ 5 / (6 * ‖u‖ ^ 2) :=
    (norm_mul _ _).trans_le ((mul_le_mul (show ‖u + 1 / 2‖ ≤ (5 / 4 : ℝ) * ‖u‖ from
      (norm_add_le _ _).trans (by norm_num; linarith)) hR (norm_nonneg _)
      (by positivity)).trans_eq (by field_simp [hnp.ne']; ring))
  have h13 : 1 / (4 * ‖u‖ ^ 2) + 5 / (6 * ‖u‖ ^ 2) ≤ 2 / ‖u‖ ^ 2 := by
    rw [show 1 / (4 * ‖u‖ ^ 2) + 5 / (6 * ‖u‖ ^ 2) = 13 / (12 * ‖u‖ ^ 2) by ring,
      div_le_div_iff₀ (by positivity) (sq_pos_of_pos hnp)]; nlinarith [sq_pos_of_pos hnp]
  exact ((hsp ▸ (norm_add_le _ _).trans (add_le_add h1.le h2)).trans h13).trans
    (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hure) (pow_le_pow_left₀ hure.le hng 2))
private lemma hasSum_two_div_add_sq {y : ℝ} (hy : 1 < y) :
    Summable (fun k : ℕ => 2 / (y + (k : ℝ)) ^ 2) ∧ (∑' k : ℕ, 2 / (y + (k : ℝ)) ^ 2) ≤ 4 / y := by
  have hy0 : 0 < y := by linarith
  have h1 : Summable (fun k : ℕ => 1 / (y + (k : ℝ)) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun k => one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k]) 2))
      (Analytic.summable_one_div_succ_pow (p := 2) (by norm_num))
  have hlt := Analytic.trigamma_lt hy0
  have hsq : 1 / y ^ 2 ≤ 1 / y := by rw [div_le_div_iff₀ (sq_pos_of_pos hy0) hy0]; nlinarith
  have hmul : (∑' k : ℕ, 2 / (y + (k : ℝ)) ^ 2) = 2 * Analytic.trigamma y := by
    rw [Analytic.trigamma, ← tsum_mul_left]; congr 1; ext k; ring
  exact ⟨by simpa [div_eq_mul_inv] using h1.mul_left 2, by
    linarith [hmul, hlt, hsq, show (4 : ℝ) / y = 2 * (1 / y + 1 / y) by ring]⟩
private lemma norm_binetJC_le {u : ℂ} (hu : 2 ≤ u.re) : ‖binetJC u‖ ≤ 4 / u.re := by
  obtain ⟨hsumm, htsum⟩ := hasSum_two_div_add_sq (by linarith : 1 < u.re)
  have hbd : ∀ k : ℕ, ‖gudermannTermC (u + (k : ℂ))‖ ≤ 2 / (u.re + (k : ℝ)) ^ 2 := fun k => by
    have hre : (u + (k : ℂ)).re = u.re + (k : ℝ) := by simp
    have hge2 : 2 ≤ (u + (k : ℂ)).re := by rw [hre]; linarith [Nat.cast_nonneg (α := ℝ) k]
    simpa only [hre] using norm_gudermannTermC_le hge2
  have hsn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd hsumm
  exact (norm_tsum_le_tsum_norm hsn).trans ((hsn.tsum_le_tsum hbd hsumm).trans htsum)
private lemma differentiableOn_gudermannTermC (k : ℕ) :
    DifferentiableOn ℂ (fun u => gudermannTermC (u + (k : ℂ))) {u : ℂ | 2 < u.re} := fun u hu => by
  have hre : 2 < (u + (k : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [show 2 < u.re from hu, Nat.cast_nonneg (α := ℝ) k]
  have hu_ne : u + (k : ℂ) ≠ 0 := by intro h0; rw [h0] at hre; simp at hre; linarith
  have h1re : 0 < (1 + 1 / (u + (k : ℂ))).re := by
    simp only [Complex.add_re, Complex.one_re, one_div, Complex.inv_re]
    have : 0 < Complex.normSq (u + (k : ℂ)) := Complex.normSq_pos.mpr hu_ne; positivity
  have hsh : DifferentiableAt ℂ (fun w : ℂ => w + (k : ℂ)) u :=
    differentiableAt_id.add (differentiableAt_const _)
  exact (((hsh.add (differentiableAt_const _)).mul (DifferentiableAt.comp (g := Complex.log) u
    (Complex.differentiableAt_log (Or.inl h1re))
    ((differentiableAt_const _).add ((differentiableAt_const _).div hsh hu_ne)))).sub
    (differentiableAt_const _)).differentiableWithinAt
private lemma differentiableOn_binetJC : DifferentiableOn ℂ binetJC {u : ℂ | 2 < u.re} := by
  set U : Set ℂ := {u : ℂ | 2 < u.re}
  let F : ℕ → ℂ → ℂ := fun N u => 0 + ∑ k ∈ Finset.range N, gudermannTermC (u + (k : ℂ))
  obtain ⟨hsumm, _⟩ := hasSum_two_div_add_sq (y := 2) (by norm_num)
  have hunif : TendstoUniformlyOn F (fun u => 0 + binetJC u) atTop U :=
    tendstoUniformlyOn_add_tsum hsumm (fun _ => by positivity) fun u hu k => by
      have hre : (u + (k : ℂ)).re = u.re + (k : ℝ) := by simp
      have h1 := norm_gudermannTermC_le
        (by rw [hre]; linarith [show 2 < u.re from hu, Nat.cast_nonneg (α := ℝ) k])
      rw [hre] at h1; exact h1.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith [show 2 < u.re from hu]) 2))
  simpa using hunif.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall fun N =>
    (differentiableOn_const _).add
      (DifferentiableOn.fun_sum fun k _ => differentiableOn_gudermannTermC k))
    (isOpen_lt continuous_const Complex.continuous_re)
private lemma differentiableOn_logFactC :
    DifferentiableOn ℂ logFactC {z : ℂ | 2 < z.re} := fun z hz => by
  have hz1 : 2 < (z + 1).re := by
    simp only [Complex.add_re, Complex.one_re]; linarith [show 2 < z.re from hz]
  have hsh : DifferentiableAt ℂ (fun w : ℂ => w + 1) z :=
    differentiableAt_id.add (differentiableAt_const _)
  have h1 : DifferentiableAt ℂ (fun w : ℂ => (w + 1 / 2) * Complex.log (w + 1)) z :=
    (differentiableAt_id.add (differentiableAt_const _)).mul
      (DifferentiableAt.comp (g := Complex.log) z
        (Complex.differentiableAt_log (Or.inl (by linarith))) hsh)
  have hJ : DifferentiableAt ℂ (fun w : ℂ => binetJC (w + 1)) z :=
    DifferentiableAt.comp (g := binetJC) z (differentiableOn_binetJC.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz1)) hsh
  exact (((h1.sub hsh).add hJ).add (differentiableAt_const _)).differentiableWithinAt
private lemma diffAt_logFactC {z : ℂ} (hz : 2 < z.re) : DifferentiableAt ℂ logFactC z :=
  differentiableOn_logFactC.differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz)
private lemma logFactC_ofReal {x : ℝ} (hx : 2 < x) :
    logFactC (x : ℂ) = (Analytic.logFact x : ℂ) := by
  have hJ : binetJC ((x : ℂ) + 1) = (Analytic.binetJ (x + 1) : ℂ) := by
    unfold binetJC Analytic.binetJ
    simp_rw [show ∀ k : ℕ, gudermannTermC (((x : ℂ) + 1) + (k : ℂ)) =
        ((Analytic.gudermannTerm (x + 1 + (k : ℝ)) : ℝ) : ℂ) from fun k => by
      unfold gudermannTermC Analytic.gudermannTerm
      rw [show (1 + 1 / (((x : ℂ) + 1) + (k : ℂ))) = ((1 + 1 / (x + 1 + (k : ℝ)) : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_log (by positivity)]
      push_cast; ring]
    exact (Complex.ofReal_tsum _).symm
  unfold logFactC Analytic.logFact Analytic.logGamma Analytic.stirlingMain
  rw [hJ, show ((x : ℂ) + 1) = ((x + 1 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log (by linarith : (0 : ℝ) ≤ x + 1)]
  simp only [Real.log_one]; push_cast; ring
private lemma norm_deriv_binetJC_le {u : ℂ} (hu : 6 ≤ u.re) :
    ‖deriv binetJC u‖ ≤ 16 / u.re ^ 2 := by
  let R : ℝ := u.re / 2; have hR : 0 < R := by dsimp only [R]; linarith
  have hsub : closedBall u R ⊆ {w : ℂ | 2 < w.re} := fun w hw => by
    have := re_ge_of_mem_closedBall hw; change 2 < w.re; dsimp only [R] at this; linarith
  have hC : ∀ w ∈ sphere u R, ‖binetJC w‖ ≤ 8 / u.re := fun w hw => by
    have hwre := re_ge_of_mem_closedBall (sphere_subset_closedBall hw); dsimp only [R] at hwre
    calc ‖binetJC w‖ ≤ 4 / w.re := norm_binetJC_le (by linarith)
      _ ≤ 4 / (u.re / 2) := div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
      _ = 8 / u.re := by ring
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR
    (diffContOnCl_of_closedBall hR (differentiableOn_binetJC.mono hsub)) hC
  have heq : 8 / u.re / R = 16 / u.re ^ 2 := by
    dsimp only [R]; field_simp [show u.re ≠ 0 by linarith]; ring
  linarith
private lemma norm_deriv_logFactC_sub_log_le {z : ℂ} (hz : 6 ≤ z.re) :
    ‖deriv logFactC z - Complex.log (z + 1)‖ ≤ 20 / z.re := by
  have hz1_re : 6 ≤ (z + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have hz1_ne : z + 1 ≠ 0 := by intro h0; rw [h0] at hz1_re; simp at hz1_re; linarith
  have hsh : HasDerivAt (fun w : ℂ => w + 1) 1 z := (hasDerivAt_id z).add_const 1
  have hlog : HasDerivAt (fun w : ℂ => Complex.log (w + 1)) (1 / (z + 1)) z :=
    (HasDerivAt.comp (h₂ := Complex.log) z
      (Complex.hasDerivAt_log (Or.inl (by linarith))) hsh).congr_deriv (by simp [one_div])
  have hprod : HasDerivAt (fun w : ℂ => (w + 1 / 2) * Complex.log (w + 1))
      (1 * Complex.log (z + 1) + (z + 1 / 2) * (1 / (z + 1))) z :=
    ((hasDerivAt_id z).add_const (1 / 2)).mul hlog
  have hJ : HasDerivAt (fun w : ℂ => binetJC (w + 1)) (deriv binetJC (z + 1)) z :=
    (HasDerivAt.comp (h₂ := binetJC) z (differentiableOn_binetJC.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by linarith : 2 < (z + 1).re))).hasDerivAt hsh).congr_deriv (by ring)
  have hfull : HasDerivAt logFactC
      (Complex.log (z + 1) - 1 / (2 * (z + 1)) + deriv binetJC (z + 1)) z :=
    (((hprod.sub hsh).add hJ).add_const _).congr_deriv (by field_simp [hz1_ne]; ring)
  rw [hfull.deriv, show Complex.log (z + 1) - 1 / (2 * (z + 1)) + deriv binetJC (z + 1) -
      Complex.log (z + 1) = -(1 / (2 * (z + 1))) + deriv binetJC (z + 1) by ring]
  have hge : z.re ≤ ‖z + 1‖ := by
    have := Complex.re_le_norm (z + 1); simp only [Complex.add_re, Complex.one_re] at this; linarith
  have h1 : ‖-(1 / (2 * (z + 1)))‖ ≤ 1 / z.re := by
    rw [norm_neg, norm_div, norm_one, norm_mul, Complex.norm_ofNat]
    exact div_le_div₀ (by norm_num) (by norm_num) (by linarith) (by linarith)
  have h2 : ‖deriv binetJC (z + 1)‖ ≤ 16 / z.re ^ 2 := by
    have h := norm_deriv_binetJC_le hz1_re; simp only [Complex.add_re, Complex.one_re] at h
    exact h.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (by linarith) (by linarith) 2))
  have h3 : 16 / z.re ^ 2 ≤ 19 / z.re := by
    rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
  have htri := norm_add_le (-(1 / (2 * (z + 1)))) (deriv binetJC (z + 1))
  linarith [show 1 / z.re + 19 / z.re = 20 / z.re by ring]

/-! ## Section 3: Complex Argument / Log Bounds and Contraction Mapping `T_z(w)` -/
private lemma abs_arg_le_two_mul_im_div_re {z : ℂ} (hre : 0 < z.re) :
    |Complex.arg z| ≤ 2 * |z.im| / z.re := by
  have hz_ne : z ≠ 0 := by intro h0; rw [h0] at hre; simp at hre
  have habs := Complex.abs_arg_le_pi_div_two_iff.mpr hre.le
  have hsin0 : (2 / Real.pi) * |Complex.arg z| ≤ |Real.sin (Complex.arg z)| := by
    have h0 := Real.mul_le_sin (abs_nonneg (Complex.arg z)) habs
    rcases le_or_gt 0 (Complex.arg z) with h | h
    · rw [abs_of_nonneg h] at h0 ⊢; exact h0.trans_eq (abs_of_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [(abs_le.mp habs).2, Real.pi_pos]))).symm
    · rw [abs_of_neg h] at h0 ⊢; exact h0.trans_eq (by rw [← abs_neg (Real.sin _), ← Real.sin_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
          (by linarith [(abs_le.mp habs).1, Real.pi_pos]))])
  have hsin : (2 / Real.pi) * |Complex.arg z| ≤ |z.im| / z.re :=
    hsin0.trans ((by rw [Complex.sin_arg, abs_div, abs_of_pos (norm_pos_iff.mpr hz_ne)] :
      |Real.sin (Complex.arg z)| = |z.im| / ‖z‖) ▸
      div_le_div_of_nonneg_left (abs_nonneg _) hre (Complex.re_le_norm z))
  have h1 := (mul_le_mul_of_nonneg_left hsin (by positivity : 0 ≤ Real.pi / 2)).trans_eq' (by
    rw [← mul_assoc, show (Real.pi / 2) * (2 / Real.pi) = 1 by field_simp [Real.pi_pos.ne'],
      one_mul])
  exact (h1.trans (mul_le_mul_of_nonneg_right (show Real.pi / 2 ≤ 2 by linarith [Real.pi_lt_four])
    (by positivity))).trans_eq (by ring)
private lemma real_cos_ge_half_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : (1 / 2 : ℝ) ≤ Real.cos x := by
  have h1 : |x| ≤ Real.pi / 3 := by linarith [Real.pi_gt_three]
  rw [← Real.cos_abs, ← Real.cos_pi_div_three]
  exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg x, by linarith [Real.pi_pos]⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ h1
private lemma abs_one_sub_binetJ1_le : |1 - Analytic.binetJ 1| ≤ 1 := by
  have h0 := Analytic.binetJ_pos zero_lt_one
  have h1 : Analytic.binetJ 1 < 1 / 12 := by simpa using Analytic.binetJ_lt zero_lt_one
  rw [abs_le]; constructor <;> linarith
/-- Leading complex approximation `w₀(z) = (L + logFactC z) / z`. -/
noncomputable def w0C (L : ℝ) (z : ℂ) : ℂ := ((L : ℂ) + logFactC z) / z
/-- Nonlinear remainder `H(z, w) = logFactC (exp w) - logFactC (exp w - z) - z * w`. -/
noncomputable def remHC (z w : ℂ) : ℂ :=
  logFactC (Complex.exp w) - logFactC (Complex.exp w - z) - z * w
/-- Picard contraction operator `T_z(w) = w₀(z) - H(z, w) / z`. -/
noncomputable def picardTC (L : ℝ) (z w : ℂ) : ℂ := w0C L z - remHC z w / z
/-- `n`-th Picard iterate `w_n(z) = (T_z)^[n] (w₀(z))`. -/
noncomputable def picardIterC (L : ℝ) : ℕ → ℂ → ℂ
  | 0, z => w0C L z
  | n + 1, z => picardTC L z (picardIterC L n z)
private lemma logFactC_div_split {z : ℂ} (hz : 3 ≤ z.re) :
    logFactC z / z = Complex.log (z + 1) - 1 + ((1 / (2 * z)) * Complex.log (z + 1) +
      (-1 + binetJC (z + 1) + ((1 - Analytic.binetJ 1 : ℝ) : ℂ)) / z) ∧
    ‖(1 / (2 * z)) * Complex.log (z + 1) +
      (-1 + binetJC (z + 1) + ((1 - Analytic.binetJ 1 : ℝ) : ℂ)) / z‖ ≤
      ‖Complex.log (z + 1)‖ / (2 * ‖z‖) + 3 / ‖z‖ := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz; linarith
  have hz1 : 4 ≤ (z + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have hnp : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  refine ⟨by unfold logFactC; field_simp [hz0]; ring, (norm_add_le _ _).trans (add_le_add ?_ ?_)⟩
  · rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, one_div_mul_eq_div]
  · rw [norm_div]
    refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) hnp.le
    have hJ : ‖binetJC (z + 1)‖ ≤ 1 :=
      (norm_binetJC_le (by linarith)).trans ((div_le_one (by linarith)).mpr (by linarith))
    have hnum : ‖-1 + binetJC (z + 1)‖ ≤ 2 := by
      have := norm_add_le (-1 : ℂ) (binetJC (z + 1))
      simp only [norm_neg, norm_one] at this; linarith
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith [abs_one_sub_binetJ1_le]
private lemma w0C_bounds {L m : ℝ} (hm : 100 ≤ m) (hLm : 100 ≤ L / m)
    {z : ℂ} (hz : z ∈ closedBall (m : ℂ) (m ^ 2 / (2 * L))) :
    (99 / 100 : ℝ) * m ≤ z.re ∧ ‖z‖ ≤ (101 / 100 : ℝ) * m ∧
    (8 / 10 : ℝ) * (L / m) + Real.log m ≤ (w0C L z).re ∧ |(w0C L z).im| ≤ 7 / 10 := by
  have hmpos : 0 < m := (by linarith)
  have hLpos : 0 < L := by have := (le_div_iff₀ hmpos).mp hLm; linarith
  have hr_le : m ^ 2 / (2 * L) ≤ m / 200 :=
    (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
      (by have := (le_div_iff₀ hmpos).mp hLm; nlinarith)
  have hz_re_ge : (199 / 200 : ℝ) * m ≤ z.re := by
    have := re_ge_of_mem_closedBall hz; simp only [Complex.ofReal_re] at this; linarith
  have hz_im : |z.im| ≤ m ^ 2 / (2 * L) := by
    rw [mem_closedBall, dist_eq_norm] at hz
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
      (Complex.abs_im_le_norm (z - (m : ℂ))).trans hz
  have hz_norm_ge : (199 / 200 : ℝ) * m ≤ ‖z‖ := hz_re_ge.trans (Complex.re_le_norm z)
  have hz_pos : 0 < ‖z‖ := (by linarith); have hz_norm_le : ‖z‖ ≤ (201 / 200 : ℝ) * m :=
    (norm_le_of_mem_closedBall_real hmpos.le hz).trans (by linarith)
  have hLz_re : (9 / 10 : ℝ) * (L / m) ≤ ((L : ℂ) / z).re := by
    rw [div_eq_mul_inv (L : ℂ) z, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.inv_re, Complex.normSq_eq_norm_sq]
    have h1 := div_le_div₀ (by nlinarith) (mul_le_mul_of_nonneg_left hz_re_ge hLpos.le)
      (sq_pos_of_pos hz_pos) (pow_le_pow_left₀ (norm_nonneg _) hz_norm_le 2)
    have h2 : (9 / 10 : ℝ) * (L / m) ≤ L * ((199 / 200 : ℝ) * m) / ((201 / 200 : ℝ) * m) ^ 2 := by
      field_simp [hmpos.ne']; nlinarith
    linarith [show L * (z.re / ‖z‖ ^ 2) = L * z.re / ‖z‖ ^ 2 by ring]
  have hLz_im : |((L : ℂ) / z).im| ≤ 55 / 100 := by
    rw [show ((L : ℂ) / z).im = -(L * z.im / ‖z‖ ^ 2) by
      rw [div_eq_mul_inv (L : ℂ) z, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, Complex.inv_im, Complex.normSq_eq_norm_sq]; ring,
      abs_neg, abs_div, abs_mul, abs_of_pos hLpos, abs_of_pos (sq_pos_of_pos hz_pos)]
    exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hz_im hLpos.le) (by positivity)
      (pow_le_pow_left₀ (by positivity) hz_norm_ge 2)).trans
      (by field_simp [hLpos.ne', hmpos.ne']; nlinarith)
  have hz1_re : (199 / 200 : ℝ) * m + 1 ≤ (z + 1).re := by
    simp only [Complex.add_re, Complex.one_re]; linarith
  have harg_le : |(Complex.log (z + 1)).im| ≤ 1 / 50 := by
    rw [Complex.log_im]
    exact (abs_arg_le_two_mul_im_div_re (by linarith)).trans ((div_le_div₀ (by positivity)
      (by simp only [Complex.add_im, Complex.one_im, add_zero]; linarith :
        2 * |(z + 1).im| ≤ 2 * (m / 200)) (by positivity) (by linarith :
        (199 / 200 : ℝ) * m ≤ (z + 1).re)).trans (by field_simp [hmpos.ne']; linarith))
  have hlogz1_re_ge : Real.log m - 1 ≤ (Complex.log (z + 1)).re := by
    rw [Complex.log_re]; have h1 := Real.log_le_log (by positivity)
      (le_trans (by linarith) (Complex.re_le_norm (z + 1)) : (199 / 200 : ℝ) * m ≤ ‖z + 1‖)
    rw [Real.log_mul (by norm_num) hmpos.ne'] at h1
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 199 / 200)]
  have hlog2m_div : (Real.log (2 * m) + 1) / (2 * ‖z‖) ≤ 1 / 20 := by
    have h200 : (200 : ℝ) ≤ Real.exp 6 := (by norm_num : (200 : ℝ) ≤ (5 / 2 : ℝ) ^ 6).trans
      ((pow_le_pow_left₀ (by norm_num) (show (5 / 2 : ℝ) ≤ Real.exp 1 by
        linarith [Real.exp_one_gt_d9]) 6).trans_eq (by rw [← Real.exp_nat_mul]; norm_num))
    have hlog2m_le : Real.log (2 * m) ≤ 6 + (m / 100 - 1) := by
      rw [show 2 * m = 200 * (m / 100) by ring, Real.log_mul (by norm_num) (by positivity)]
      linarith [Real.log_le_log (by norm_num) h200, Real.log_exp 6,
        Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < m / 100)]
    rw [div_le_iff₀ (by linarith)]; linarith [hz_norm_ge]
  obtain ⟨hlf_split, _⟩ := logFactC_div_split (by linarith : 3 ≤ z.re)
  have hrem_div : ‖(1 / (2 * z)) * Complex.log (z + 1) +
      (-1 + binetJC (z + 1) + ((1 - Analytic.binetJ 1 : ℝ) : ℂ)) / z‖ ≤ 1 / 10 := by
    have := (div_le_div_of_nonneg_right (norm_log_add_one_le (by linarith)
      ((norm_add_le z 1).trans (by simp only [norm_one]; linarith)) (by linarith)).2
      (by linarith)).trans hlog2m_div
    have := (div_le_iff₀ (by linarith)).mpr (by linarith : (3 : ℝ) ≤ 1 / 20 * ‖z‖); linarith
  have hw0_eq : w0C L z = (L : ℂ) / z + logFactC z / z := by unfold w0C; rw [add_div]
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · have hlf_re := (abs_le.mp ((Complex.abs_re_le_norm _).trans hrem_div)).1
    rw [hw0_eq, Complex.add_re, hlf_split, Complex.add_re, Complex.sub_re, Complex.one_re]
    linarith [show (3 : ℝ) ≤ (1 / 10 : ℝ) * (L / m) by linarith]
  · have hlf_im : |(logFactC z / z).im| ≤ 15 / 100 := by
      rw [hlf_split, Complex.add_im, Complex.sub_im, Complex.one_im, sub_zero]
      exact (abs_add_le _ _).trans (by
        linarith [harg_le, (Complex.abs_im_le_norm _).trans hrem_div])
    rw [hw0_eq, Complex.add_im]; exact (abs_add_le _ _).trans (by linarith)
private lemma exp_one_fourth_le_two : Real.exp (1 / 4 : ℝ) ≤ 2 := by
  have h2 := Real.exp_one_lt_three
  have h4 : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  by_contra hgt; push Not at hgt; have := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 4 ≠ 0)
  linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
private lemma exp_ge_large_of_ge {x : ℝ} (hx : 40 ≤ x) : (100000 : ℝ) ≤ Real.exp x := by
  have h1 : (2 : ℝ) ^ 20 ≤ Real.exp 20 := by
    calc (2 : ℝ) ^ 20 ≤ (Real.exp 1) ^ 20 :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 20
      _ = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
  exact le_trans (by norm_num) (h1.trans (Real.exp_le_exp.mpr (by linarith)))
private lemma w_ball_exp_bounds {L m : ℝ} (hm : 100 ≤ m) (hLm : 100 ≤ L / m)
    {z w : ℂ} (hz : z ∈ closedBall (m : ℂ) (m ^ 2 / (2 * L)))
    (hw : w ∈ closedBall (w0C L z) (1 / 4)) :
    100000 * m ≤ Real.exp (w0C L z).re ∧ Real.exp (w0C L z).re / 2 ≤ Real.exp w.re ∧
    50000 * m ≤ Real.exp w.re ∧ |w.im| ≤ 1 ∧ (1 / 2 : ℝ) * Real.exp w.re ≤ (Complex.exp w).re ∧
    2 < (Complex.exp w).re ∧ 2 < (Complex.exp w - z).re := by
  obtain ⟨_, hz_norm, hw0_re, hw0_im⟩ := w0C_bounds hm hLm hz
  rw [mem_closedBall, dist_eq_norm] at hw; have hre : |w.re - (w0C L z).re| ≤ 1 / 4 := by
    simpa only [Complex.sub_re] using (Complex.abs_re_le_norm (w - w0C L z)).trans hw
  have him : |w.im - (w0C L z).im| ≤ 1 / 4 := by
    simpa only [Complex.sub_im] using (Complex.abs_im_le_norm (w - w0C L z)).trans hw
  have hw_im : |w.im| ≤ 1 := abs_le.mpr
    ⟨by linarith [(abs_le.mp him).1, (abs_le.mp hw0_im).1],
     by linarith [(abs_le.mp him).2, (abs_le.mp hw0_im).2]⟩
  have hexp_w0 : 100000 * m ≤ Real.exp (w0C L z).re := by
    have hs := Real.exp_le_exp.mpr (by linarith : 80 + Real.log m ≤ (w0C L z).re)
    rw [Real.exp_add, Real.exp_log (by linarith)] at hs
    nlinarith [exp_ge_large_of_ge (x := 80) (by norm_num)]
  have hexp_cmp : Real.exp (w0C L z).re / 2 ≤ Real.exp w.re :=
    (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) exp_one_fourth_le_two).trans
      ((Real.exp_sub _ _).symm ▸ Real.exp_le_exp.mpr (by linarith [(abs_le.mp hre).1]))
  have hexp_re : (1 / 2 : ℝ) * Real.exp w.re ≤ (Complex.exp w).re := by
    rw [Complex.exp_re]; linarith [mul_le_mul_of_nonneg_left (real_cos_ge_half_of_abs_le_one hw_im)
      (Real.exp_pos w.re).le]
  exact ⟨hexp_w0, hexp_cmp, by linarith, hw_im, hexp_re, by linarith,
    by rw [Complex.sub_re]; linarith [Complex.re_le_norm z]⟩
private lemma norm_picardTC_sub_w0C_le {L m : ℝ} (hm : 100 ≤ m) (hLm : 100 ≤ L / m)
    {z w : ℂ} (hz : z ∈ closedBall (m : ℂ) (m ^ 2 / (2 * L)))
    (hw : w ∈ closedBall (w0C L z) (1 / 4)) :
    ‖picardTC L z w - w0C L z‖ ≤ 10 * ‖z‖ / Real.exp (w0C L z).re ∧
    10 * ‖z‖ / Real.exp (w0C L z).re ≤ 1 / 1000 := by
  obtain ⟨hz_re, hz_norm, _, _⟩ := w0C_bounds hm hLm hz
  obtain ⟨hexp_w0, hexp_cmp, hexp_w, hw_im, hexp_re, _, _⟩ := w_ball_exp_bounds hm hLm hz hw
  have hz_norm_ge : (99 / 100 : ℝ) * m ≤ ‖z‖ := hz_re.trans (Complex.re_le_norm z)
  have hz_pos : 0 < ‖z‖ := (by linarith)
  let φ : ℝ → ℂ := fun s => logFactC (Complex.exp w - (s : ℂ) * z) + (s : ℂ) * z * w
  have hseg_re : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (1 / 3 : ℝ) * Real.exp w.re ≤ (Complex.exp w - (s : ℂ) * z).re := fun s hs => by
    have hsz : |((s : ℂ) * z).re| ≤ ‖z‖ := (Complex.abs_re_le_norm _).trans (by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2)
    rw [Complex.sub_re]; linarith [(abs_le.mp hsz).2]
  have hφ'_le : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖-z * (deriv logFactC (Complex.exp w - (s : ℂ) * z) - w)‖ ≤
        5 * ‖z‖ ^ 2 / Real.exp w.re := fun s hs => by
    set u : ℂ := Complex.exp w - (s : ℂ) * z; have hure := hseg_re s hs
    have h1 := norm_deriv_logFactC_sub_log_le (z := u) (by linarith)
    set v : ℂ := (1 - (s : ℂ) * z) * Complex.exp (-w)
    have hv_norm : ‖v‖ ≤ 2 * ‖z‖ / Real.exp w.re := by
      rw [norm_mul, Complex.norm_exp, Complex.neg_re, Real.exp_neg, ← div_eq_mul_inv]
      refine div_le_div_of_nonneg_right ((norm_sub_le 1 ((s : ℂ) * z)).trans (by
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
        nlinarith [hs.2])) (Real.exp_pos _).le
    have hv_half : ‖v‖ ≤ 1 / 2 := hv_norm.trans ((div_le_iff₀ (Real.exp_pos _)).mpr (by linarith))
    have hlogv : ‖Complex.log (1 + v)‖ ≤ 3 * ‖z‖ / Real.exp w.re :=
      (Complex.norm_log_one_add_half_le_self hv_half).trans
        ((mul_le_mul_of_nonneg_left hv_norm (by norm_num)).trans_eq (by ring))
    have hlog_eq : Complex.log (u + 1) = w + Complex.log (1 + v) := by
      have hu1_eq : u + 1 = Complex.exp (w + Complex.log (1 + v)) := by
        have h1v_ne : 1 + v ≠ 0 := fun h0 => by
          have hv1 : v = -1 := by linear_combination h0
          rw [hv1, norm_neg, norm_one] at hv_half; linarith
        rw [Complex.exp_add, Complex.exp_log h1v_ne]; simp only [u, v, mul_add, mul_one]
        rw [← mul_assoc, mul_comm (Complex.exp w), mul_assoc, ← Complex.exp_add,
          add_neg_cancel, Complex.exp_zero, mul_one]; ring
      have hsmall : 3 * ‖z‖ / Real.exp w.re ≤ 1 := (div_le_one (Real.exp_pos _)).mpr (by linarith)
      have him := abs_le.mp ((Complex.abs_im_le_norm _).trans hlogv)
      rw [hu1_eq]; refine Complex.log_exp ?_ ?_ <;> simp only [Complex.add_im] <;>
        linarith [(abs_le.mp hw_im).1, (abs_le.mp hw_im).2, Real.pi_gt_three]
    have hdiff_le : ‖deriv logFactC u - w‖ ≤ 5 * ‖z‖ / Real.exp w.re := by
      rw [show deriv logFactC u - w = (deriv logFactC u - Complex.log (u + 1)) +
        Complex.log (1 + v) by rw [hlog_eq]; ring]
      have h20 : 20 / u.re ≤ 2 * ‖z‖ / Real.exp w.re :=
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) hure).trans
          ((by ring : 20 / ((1 / 3 : ℝ) * Real.exp w.re) = 60 / Real.exp w.re) ▸
            div_le_div_of_nonneg_right (by linarith) (Real.exp_pos _).le)
      have htri := norm_add_le (deriv logFactC u - Complex.log (u + 1)) (Complex.log (1 + v))
      linarith [show 2 * ‖z‖ / Real.exp w.re + 3 * ‖z‖ / Real.exp w.re =
        5 * ‖z‖ / Real.exp w.re by ring]
    rw [norm_mul, norm_neg]
    exact (mul_le_mul_of_nonneg_left hdiff_le (norm_nonneg _)).trans_eq (by ring)
  have hH_le : ‖remHC z w‖ ≤ 5 * ‖z‖ ^ 2 / Real.exp w.re := by
    have hderiv_φ : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt φ (-z * (deriv logFactC (Complex.exp w - (s : ℂ) * z) - w)) s := fun s hs => by
      have hure := hseg_re s hs
      have hlin : HasDerivAt (fun ζ : ℂ => Complex.exp w - ζ * z) (-z) (s : ℂ) :=
        ((hasDerivAt_const (s : ℂ) (Complex.exp w)).sub
          ((hasDerivAt_id (s : ℂ)).mul_const z)).congr_deriv (by ring)
      have hlin2 : HasDerivAt (fun ζ : ℂ => ζ * z * w) (z * w) (s : ℂ) :=
        (((hasDerivAt_id (s : ℂ)).mul_const z).mul_const w).congr_deriv (by ring)
      exact ((((diffAt_logFactC (by linarith)).hasDerivAt.comp (s : ℂ) hlin).add
        hlin2).congr_deriv (by ring)).comp_ofReal
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (hderiv_φ s hs).hasDerivWithinAt) hφ'_le
      (Set.right_mem_Icc.mpr zero_le_one) (Set.left_mem_Icc.mpr zero_le_one)
    rw [show φ 0 - φ 1 = remHC z w by simp [remHC, φ]; ring] at hmvt
    simpa [Real.norm_eq_abs] using hmvt
  refine ⟨?_, (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)⟩
  rw [show picardTC L z w - w0C L z = -(remHC z w / z) by unfold picardTC; ring, norm_neg, norm_div]
  exact (div_le_div_of_nonneg_right hH_le hz_pos.le).trans ((by field_simp [hz_pos.ne'] :
    5 * ‖z‖ ^ 2 / Real.exp w.re / ‖z‖ = 5 * ‖z‖ / Real.exp w.re) ▸
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hexp_cmp).trans_eq (by ring))
private lemma differentiableOn_picardTC_snd {L m : ℝ} (hm : 100 ≤ m) (hLm : 100 ≤ L / m)
    {z : ℂ} (hz : z ∈ closedBall (m : ℂ) (m ^ 2 / (2 * L))) :
    DifferentiableOn ℂ (picardTC L z) (closedBall (w0C L z) (1 / 4)) := fun w hw => by
  obtain ⟨_, _, _, _, _, h1re, h2re⟩ := w_ball_exp_bounds hm hLm hz hw
  have hd1 := (diffAt_logFactC h1re).comp w Complex.differentiableAt_exp
  have hd2 := (diffAt_logFactC h2re).comp w
    (Complex.differentiableAt_exp.sub (differentiableAt_const _))
  exact ((differentiableAt_const _).sub (((hd1.sub hd2).sub
    ((differentiableAt_const _).mul differentiableAt_id)).div_const z)).differentiableWithinAt
private lemma picardTC_lipschitz {L m : ℝ} (hm : 100 ≤ m) (hLm : 100 ≤ L / m)
    {z w₁ w₂ : ℂ} (hz : z ∈ closedBall (m : ℂ) (m ^ 2 / (2 * L)))
    (hw₁ : w₁ ∈ closedBall (w0C L z) (1 / 8)) (hw₂ : w₂ ∈ closedBall (w0C L z) (1 / 8)) :
    ‖picardTC L z w₁ - picardTC L z w₂‖ ≤ (1 / 10 : ℝ) * ‖w₁ - w₂‖ := by
  have hd_all := differentiableOn_picardTC_snd hm hLm hz
  have hsub8 : ∀ {w : ℂ}, w ∈ closedBall (w0C L z) (1 / 8) →
      closedBall w (1 / 8) ⊆ closedBall (w0C L z) (1 / 4) := fun {w} hw u hu => by
    rw [mem_closedBall, dist_eq_norm] at hu hw ⊢
    exact ((norm_add_le (u - w) (w - w0C L z)).trans (by linarith)).trans_eq' (by ring_nf)
  have hderiv_le : ∀ w ∈ closedBall (w0C L z) (1 / 8), ‖deriv (picardTC L z) w‖ ≤ 1 / 10 :=
    fun w hw => by
    have hd' : DifferentiableOn ℂ (fun u => picardTC L z u - w0C L z) (closedBall w (1 / 8)) :=
      (hd_all.mono (hsub8 hw)).sub (differentiableOn_const _)
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 8)
      (diffContOnCl_of_closedBall (by norm_num) hd') fun u hu =>
        let h := norm_picardTC_sub_w0C_le hm hLm hz (hsub8 hw (sphere_subset_closedBall hu))
        h.1.trans h.2
    have hda := (hd_all.mono (ball_subset_closedBall.trans (hsub8 hw))).differentiableAt
      (ball_mem_nhds w (by norm_num))
    rw [(hda.hasDerivAt.sub_const (w0C L z)).deriv] at hc; linarith
  exact (convex_closedBall (w0C L z) (1 / 8)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => ((hd_all.mono (ball_subset_closedBall.trans (hsub8 hw))).differentiableAt
      (ball_mem_nhds w (by norm_num))).hasDerivAt.hasDerivWithinAt) hderiv_le hw₂ hw₁
private lemma picardIterC_in_and_step {L m : ℝ} (hm : 100 ≤ m) (hLm : 100 ≤ L / m) :
    (∀ n : ℕ, ∀ z ∈ closedBall (m : ℂ) (m ^ 2 / (2 * L)),
      picardIterC L n z ∈ closedBall (w0C L z) (1 / 8)) ∧
    (∀ n : ℕ, ∀ z ∈ closedBall (m : ℂ) (m ^ 2 / (2 * L)), ‖picardIterC L (n + 1) z -
      picardIterC L n z‖ ≤ (1 / 10 : ℝ) ^ n * (10 * ‖z‖ / Real.exp (w0C L z).re)) := by
  have hiter_in : ∀ n : ℕ, ∀ z ∈ closedBall (m : ℂ) (m ^ 2 / (2 * L)),
      picardIterC L n z ∈ closedBall (w0C L z) (1 / 8) := fun n => by
    induction n with | zero => intro z _; simp [picardIterC] | succ n ih =>
      intro z hz; obtain ⟨h1, h2⟩ := norm_picardTC_sub_w0C_le hm hLm hz
        (closedBall_subset_closedBall (by norm_num) (ih z hz))
      rw [mem_closedBall, dist_eq_norm]; exact (h1.trans h2).trans (by norm_num)
  refine ⟨hiter_in, fun n => ?_⟩; induction n with
  | zero => intro z hz; simpa [picardIterC] using
      (norm_picardTC_sub_w0C_le hm hLm hz (mem_closedBall_self (by norm_num))).1
  | succ n ih => intro z hz; exact ((picardTC_lipschitz hm hLm hz
      (hiter_in (n + 1) z hz) (hiter_in n z hz)).trans
      (mul_le_mul_of_nonneg_left (ih z hz) (by norm_num))).trans_eq (by rw [pow_succ']; ring)
private lemma picardIterC_differentiableOn {L m : ℝ} (hm : 100 ≤ m) (hLm : 100 ≤ L / m) :
    ∀ n : ℕ, DifferentiableOn ℂ (picardIterC L n) (ball (m : ℂ) (m ^ 2 / (2 * L))) := by
  have hiter_in := (picardIterC_in_and_step hm hLm).1
  have hw0_diff : DifferentiableOn ℂ (w0C L) (ball (m : ℂ) (m ^ 2 / (2 * L))) := fun z hz => by
    obtain ⟨hz_re, _, _, _⟩ := w0C_bounds hm hLm (ball_subset_closedBall hz)
    have hne : z ≠ 0 := by intro h0; rw [h0] at hz_re; simp at hz_re; linarith
    exact (((differentiableAt_const _).add (diffAt_logFactC (by linarith))).div
      differentiableAt_id hne).differentiableWithinAt
  intro n; induction n with | zero => exact hw0_diff | succ n ih =>
    intro z hz; have hz_cl := ball_subset_closedBall hz
    obtain ⟨hz_re, _, _, _⟩ := w0C_bounds hm hLm hz_cl
    have hne : z ≠ 0 := by intro h0; rw [h0] at hz_re; simp at hz_re; linarith
    obtain ⟨_, _, _, _, _, h1re, h2re⟩ := w_ball_exp_bounds hm hLm hz_cl
      (closedBall_subset_closedBall (by norm_num) (hiter_in n z hz_cl))
    have hw_diff := ih.differentiableAt (isOpen_ball.mem_nhds hz)
    have hexp_d : DifferentiableAt ℂ (fun u => Complex.exp (picardIterC L n u)) z :=
      DifferentiableAt.comp (g := Complex.exp) z Complex.differentiableAt_exp hw_diff
    have hlf1 : DifferentiableAt ℂ (fun u => logFactC (Complex.exp (picardIterC L n u))) z :=
      DifferentiableAt.comp (g := logFactC) z (diffAt_logFactC h1re) hexp_d
    have hlf2 : DifferentiableAt ℂ (fun u => logFactC (Complex.exp (picardIterC L n u) - u)) z :=
      DifferentiableAt.comp (g := logFactC) z (diffAt_logFactC h2re)
        (hexp_d.fun_sub differentiableAt_id)
    exact ((hw0_diff.differentiableAt (isOpen_ball.mem_nhds hz)).sub
      (((hlf1.sub hlf2).sub (differentiableAt_id.mul hw_diff)).div
        differentiableAt_id hne)).differentiableWithinAt
private lemma real_le_two_mul_of_mem_ball {L m x : ℝ} (hm : 100 ≤ m) (hLm : 100 ≤ L / m)
    (hx : |x - m| < m ^ 2 / (2 * L)) : x ≤ 2 * m := by
  have hmpos : 0 < m := by linarith
  have hLpos : 0 < L := by have := (le_div_iff₀ hmpos).mp hLm; linarith
  have h2 : m ^ 2 / (2 * L) ≤ m / 200 :=
    (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
      (by have := (le_div_iff₀ hmpos).mp hLm; nlinarith)
  linarith [(abs_le.mp hx.le).2]
private lemma picardIterC_real_im_zero {L m x : ℝ} (hm : 100 ≤ m) (hLm : 100 ≤ L / m)
    (hx : |x - m| < m ^ 2 / (2 * L)) : ∀ n : ℕ, (picardIterC L n (x : ℂ)).im = 0 := by
  have hx_cl : (x : ℂ) ∈ closedBall (m : ℂ) (m ^ 2 / (2 * L)) := by
    rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hx.le
  obtain ⟨hx_re, _, _, _⟩ := w0C_bounds hm hLm hx_cl; simp only [Complex.ofReal_re] at hx_re
  have hx_le := real_le_two_mul_of_mem_ball hm hLm hx; intro n; induction n with
  | zero => simp only [picardIterC, w0C]; rw [logFactC_ofReal (by linarith), show
      ((L : ℂ) + (Analytic.logFact x : ℂ)) / (x : ℂ) =
        (((L + Analytic.logFact x) / x : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im]
  | succ n ih =>
    set w := picardIterC L n (x : ℂ)
    have hw_eq : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by simp [ih])
    obtain ⟨_, _, hexp_ge, _, _, _, _⟩ := w_ball_exp_bounds hm hLm hx_cl
      (closedBall_subset_closedBall (by norm_num)
        ((picardIterC_in_and_step hm hLm).1 n (x : ℂ) hx_cl))
    change (picardTC L (x : ℂ) w).im = 0; unfold picardTC w0C remHC
    rw [hw_eq, ← Complex.ofReal_exp, ← Complex.ofReal_sub, logFactC_ofReal (by linarith),
      logFactC_ofReal (by linarith), logFactC_ofReal (by linarith),
      show ((L : ℂ) + (Analytic.logFact x : ℂ)) / (x : ℂ) -
        ((Analytic.logFact (Real.exp w.re) : ℂ) - (Analytic.logFact (Real.exp w.re - x) : ℂ) -
          (x : ℂ) * (w.re : ℂ)) / (x : ℂ) = (((L + Analytic.logFact x) / x -
        (Analytic.logFact (Real.exp w.re) - Analytic.logFact (Real.exp w.re - x) - x * w.re) / x :
        ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im]
/-- Existence of a holomorphic continuation `fC` of `curve t` on `ball m (m^2 / (2 * L))`
satisfying `‖fC z - exp (w0C L z)‖ ≤ 25 * m` on `closedBall m (m^2 / (4 * L))`. -/
theorem exists_holomorphic_curve_approx {t m : ℝ} (ht : 1 < t)
    (hm : 100 ≤ m) (hLm : 100 ≤ Real.log t / m) :
    let L := Real.log t; let r := m ^ 2 / (4 * L)
    ∃ fC : ℂ → ℂ, DifferentiableOn ℂ fC (ball (m : ℂ) (2 * r)) ∧
      (∀ x : ℝ, |(x : ℝ) - m| < 2 * r → fC (x : ℂ) = (Analytic.curve t x : ℂ)) ∧
      (∀ z ∈ closedBall (m : ℂ) r, ‖fC z - Complex.exp (w0C L z)‖ ≤ 25 * m) := by
  intro L r
  have hmpos : 0 < m := (by linarith); have h2r_eq : 2 * r = m ^ 2 / (2 * L) := by
    simp only [r]; ring
  have hLpos : 0 < L := by have := (le_div_iff₀ hmpos).mp hLm; linarith
  set U : Set ℂ := ball (m : ℂ) (2 * r)
  obtain ⟨hiter_in, hiter_step⟩ := picardIterC_in_and_step (L := L) hm hLm
  let wLim : ℂ → ℂ := fun z => w0C L z + ∑' n : ℕ, (picardIterC L (n + 1) z - picardIterC L n z)
  have hwLim_tendsto : TendstoUniformlyOn (picardIterC L) wLim atTop
      (closedBall (m : ℂ) (m ^ 2 / (2 * L))) := by
    rw [show picardIterC L = fun N z => w0C L z + ∑ k ∈ Finset.range N,
        (picardIterC L (k + 1) z - picardIterC L k z) by ext N z; induction N with
      | zero => simp [picardIterC] | succ M ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; ring]
    exact tendstoUniformlyOn_add_tsum ((summable_geometric_of_lt_one (by norm_num)
      (by norm_num)).mul_right _) (fun _ => by positivity) fun z hz k => (hiter_step k z hz).trans
        (mul_le_mul_of_nonneg_left (norm_picardTC_sub_w0C_le hm hLm hz
          (mem_closedBall_self (by norm_num))).2 (by positivity))
  have hwLim_dist : ∀ z ∈ closedBall (m : ℂ) (m ^ 2 / (2 * L)),
      ‖wLim z - w0C L z‖ ≤ (10 / 9 : ℝ) * (10 * ‖z‖ / Real.exp (w0C L z).re) := fun z hz => by
    have hsum2 : Summable (fun k : ℕ => (1 / 10 : ℝ) ^ k * (10 * ‖z‖ / Real.exp (w0C L z).re)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
    have hsn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hiter_step k z hz) hsum2
    rw [show wLim z - w0C L z = ∑' n : ℕ, (picardIterC L (n + 1) z - picardIterC L n z) by
      dsimp only [wLim]; ring]
    exact ((norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum (fun k => hiter_step k z hz)
      hsum2)).trans_eq (by
        rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)
  have hwLim_in : ∀ z ∈ closedBall (m : ℂ) (m ^ 2 / (2 * L)),
      wLim z ∈ closedBall (w0C L z) (1 / 8) := fun z hz => by
    rw [mem_closedBall, dist_eq_norm]; linarith [hwLim_dist z hz,
      (norm_picardTC_sub_w0C_le hm hLm hz (mem_closedBall_self (by norm_num))).2]
  refine ⟨fun z => Complex.exp (wLim z), Complex.differentiable_exp.comp_differentiableOn
    ((hwLim_tendsto.mono (h2r_eq ▸ ball_subset_closedBall)).tendstoLocallyUniformlyOn
      |>.differentiableOn (Eventually.of_forall fun n => by
        simpa only [U, h2r_eq] using picardIterC_differentiableOn (L := L) hm hLm n) isOpen_ball),
    fun x hx => ?_, fun z hz => ?_⟩
  · have hx_cl : (x : ℂ) ∈ closedBall (m : ℂ) (m ^ 2 / (2 * L)) := by
      rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        ← h2r_eq]; exact hx.le
    obtain ⟨hx_re, _, _, _⟩ := w0C_bounds hm hLm hx_cl; simp only [Complex.ofReal_re] at hx_re
    have hw_real : wLim (x : ℂ) = (((wLim (x : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl (by
      simpa using tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp
        (hwLim_tendsto.tendsto_at hx_cl)) ((tendsto_const_nhds (x := (0 : ℝ))).congr
          fun n => (picardIterC_real_im_zero hm hLm (h2r_eq ▸ hx) n).symm))
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hbinomC : logFactC (Complex.exp (wLim (x : ℂ))) - logFactC (x : ℂ) -
        logFactC (Complex.exp (wLim (x : ℂ)) - (x : ℂ)) = (L : ℂ) := by
      have ht1 := hwLim_tendsto.tendsto_at hx_cl
      have hcont := (differentiableOn_picardTC_snd hm hLm hx_cl).continuousOn (wLim (x : ℂ))
        (closedBall_subset_closedBall (by norm_num) (hwLim_in (x : ℂ) hx_cl))
      have hmul := congr_arg (· * (x : ℂ)) (tendsto_nhds_unique (hcont.tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht1
          (Eventually.of_forall fun n =>
            closedBall_subset_closedBall (by norm_num) (hiter_in n (x : ℂ) hx_cl))))
        (ht1.comp (tendsto_add_atTop_nat 1)))
      unfold picardTC w0C remHC at hmul
      rw [sub_mul, div_mul_cancel₀ _ hx_ne, div_mul_cancel₀ _ hx_ne] at hmul
      linear_combination -hmul
    obtain ⟨_, _, hwr_ge, _, _, _, _⟩ := w_ball_exp_bounds hm hLm hx_cl
      (closedBall_subset_closedBall (by norm_num) (hwLim_in (x : ℂ) hx_cl))
    have hx_le := real_le_two_mul_of_mem_ball hm hLm (h2r_eq ▸ hx)
    rw [hw_real, ← Complex.ofReal_exp, ← Complex.ofReal_sub, logFactC_ofReal (by linarith),
      logFactC_ofReal (by linarith), logFactC_ofReal (by linarith)] at hbinomC
    have hbinomR : Analytic.binomLog (Real.exp (wLim (x : ℂ)).re) x = Real.log t := by
      unfold Analytic.binomLog; simpa [L] using congr_arg Complex.re hbinomC
    have hcurve_eq := (Analytic.exists_unique_curve ht (by linarith : 0 < x)).unique
      ⟨by linarith, hbinomR⟩
      ⟨Analytic.curve_ge ht (by linarith), Analytic.binomLog_curve ht (by linarith)⟩
    dsimp only; rw [hw_real, ← Complex.ofReal_exp, hcurve_eq]
  · have hz2 : z ∈ closedBall (m : ℂ) (m ^ 2 / (2 * L)) :=
      closedBall_subset_closedBall (by rw [← h2r_eq]; linarith [show 0 < r by positivity]) hz
    obtain ⟨_, hz_norm, _, _⟩ := w0C_bounds hm hLm hz2; have hdist := hwLim_dist z hz2
    have hsmall : ‖wLim z - w0C L z‖ ≤ 1 := by
      linarith [(norm_picardTC_sub_w0C_le hm hLm hz2 (mem_closedBall_self (by norm_num))).2]
    rw [show Complex.exp (wLim z) - Complex.exp (w0C L z) = Complex.exp (w0C L z) *
        (Complex.exp (wLim z - w0C L z) - 1) by rw [mul_sub, mul_one, ← Complex.exp_add]; ring_nf,
      norm_mul, Complex.norm_exp]
    exact (mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le hsmall)
      (Real.exp_pos _).le).trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist
      (by norm_num)) (Real.exp_pos _).le).trans (by field_simp [(Real.exp_pos _).ne']; nlinarith))

/-! ## Section 4: Restriction of Complex Derivatives to `ℝ` and Main Higher-Derivative Theorem -/
private lemma differentiableOn_iteratedDeriv_complex {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) : ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k f) U
  | 0 => by simpa [iteratedDeriv_zero] using hf
  | k + 1 => iteratedDeriv_succ (n := k) (f := f) ▸
      (differentiableOn_iteratedDeriv_complex hU hf k).deriv hU
/-- If `f : ℂ → ℂ` is holomorphic on an open set `U` and agrees with `g : ℝ → ℝ` on real points
of `U`, then `iteratedDeriv k f (x : ℂ) = (iteratedDeriv k g x : ℂ)` and `g` is smooth on
`U ∩ ℝ`. -/
lemma iteratedDeriv_ofReal_eq {f : ℂ → ℂ} {g : ℝ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hfg : ∀ x : ℝ, (x : ℂ) ∈ U → f (x : ℂ) = (g x : ℂ)) :
    ∀ k : ℕ, ∀ x : ℝ, (x : ℂ) ∈ U →
      iteratedDeriv k f (x : ℂ) = ((iteratedDeriv k g x : ℝ) : ℂ) ∧
      HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) f (x : ℂ)).re x
  | 0, x, hx => by
    have hda := (hf.differentiableAt (hU.mem_nhds hx)).hasDerivAt.real_of_complex
    have hev : (fun r : ℝ => (f (r : ℂ)).re) =ᶠ[𝓝 x] g := by
      filter_upwards [Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (hU.mem_nhds hx)]
        with r hr using by rw [hfg r hr, Complex.ofReal_re]
    exact ⟨by simpa using hfg x hx,
      by simpa [iteratedDeriv_zero, iteratedDeriv_one] using hda.congr_of_eventuallyEq hev.symm⟩
  | k + 1, x, hx => by
    have hpre : ∀ᶠ r : ℝ in 𝓝 x, (r : ℂ) ∈ U :=
      Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (hU.mem_nhds hx)
    have hda : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f (x : ℂ)) (x : ℂ) :=
      iteratedDeriv_succ (n := k) (f := f) ▸
        ((differentiableOn_iteratedDeriv_complex hU hf k).differentiableAt
          (hU.mem_nhds hx)).hasDerivAt
    have him0 : (iteratedDeriv (k + 1) f (x : ℂ)).im = 0 := by
      have him_d : HasDerivAt (fun r : ℝ => (iteratedDeriv k f (r : ℂ)).im)
          (iteratedDeriv (k + 1) f (x : ℂ)).im x := by simpa [Complex.mul_re] using
          ((hasDerivAt_const (x : ℂ) (-Complex.I)).mul hda).real_of_complex
      have hev0 : (fun r : ℝ => (iteratedDeriv k f (r : ℂ)).im) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hpre] with r hr using by
          rw [(iteratedDeriv_ofReal_eq hU hf hfg k r hr).1, Complex.ofReal_im]
      exact (him_d.congr_of_eventuallyEq hev0.symm).unique (hasDerivAt_const x 0)
    have hre_eq : (iteratedDeriv (k + 1) f (x : ℂ)).re = iteratedDeriv (k + 1) g x :=
      iteratedDeriv_succ (n := k) (f := g) ▸ (iteratedDeriv_ofReal_eq hU hf hfg k x hx).2.deriv.symm
    have hda1 : HasDerivAt (iteratedDeriv (k + 1) f)
        (iteratedDeriv (k + 2) f (x : ℂ)) (x : ℂ) := iteratedDeriv_succ (n := k + 1) (f := f) ▸
      ((differentiableOn_iteratedDeriv_complex hU hf (k + 1)).differentiableAt
        (hU.mem_nhds hx)).hasDerivAt
    have hev1 : (fun r : ℝ => (iteratedDeriv (k + 1) f (r : ℂ)).re) =ᶠ[𝓝 x]
        iteratedDeriv (k + 1) g := by
      filter_upwards [hpre] with r hr using iteratedDeriv_succ (n := k) (f := g) ▸
        (iteratedDeriv_ofReal_eq hU hf hfg k r hr).2.deriv.symm
    exact ⟨Complex.ext (by simpa using hre_eq) (by simpa using him0),
      hda1.real_of_complex.congr_of_eventuallyEq hev1.symm⟩
private lemma contDiffAt_of_holomorphic_ofReal {F : ℂ → ℂ} {g : ℝ → ℝ} {m R : ℝ}
    (hR : 0 < R) (k : ℕ) (hF : DifferentiableOn ℂ F (ball (m : ℂ) R))
    (hagree : ∀ x : ℝ, (x : ℂ) ∈ ball (m : ℂ) R → F (x : ℂ) = (g x : ℂ)) :
    ContDiffAt ℝ k g m := by
  have hcd := ((hF.contDiffOn isOpen_ball (n := (k : ℕ∞))).contDiffAt
    (isOpen_ball.mem_nhds (mem_ball_self hR))).real_of_complex
  refine hcd.congr_of_eventuallyEq ?_
  filter_upwards [Complex.continuous_ofReal.continuousAt.preimage_mem_nhds
    (isOpen_ball.mem_nhds (mem_ball_self hR))] with x hx
  rw [hagree x hx, Complex.ofReal_re]
private lemma hFactor_holomorphic {m R : ℝ} (hm : 100 ≤ m) (hR : R ≤ 3 * m / 4) :
    DifferentiableOn ℂ (fun z => Complex.exp (logFactC z / z)) (ball (m : ℂ) R) ∧
    (∀ x : ℝ, (x : ℂ) ∈ ball (m : ℂ) R → Complex.exp (logFactC (x : ℂ) / (x : ℂ)) =
      ((Real.exp (Analytic.logFact x / x) : ℝ) : ℂ)) := by
  have hsub : ∀ z ∈ ball (m : ℂ) R, 2 < z.re := fun z hz => by
    have := re_gt_of_mem_ball hz; simp only [Complex.ofReal_re] at this; linarith
  refine ⟨fun z hz => ?_, fun x hx => ?_⟩
  · have hz_re := hsub z hz
    have hne : z ≠ 0 := by intro h0; rw [h0] at hz_re; simp at hz_re; linarith
    exact (DifferentiableAt.comp (g := Complex.exp) z Complex.differentiableAt_exp
      ((diffAt_logFactC hz_re).div differentiableAt_id hne)).differentiableWithinAt
  · rw [logFactC_ofReal (by simpa using hsub (x : ℂ) hx), ← Complex.ofReal_div,
      ← Complex.ofReal_exp]
private lemma hFactor_deriv_bound {m : ℝ} (hm : 100 ≤ m) (j : ℕ) :
    let hR : ℝ → ℝ := fun u => Real.exp (Analytic.logFact u / u)
    |iteratedDeriv j hR m| ≤ (j.factorial : ℝ) * (6 * m) / (m / 2) ^ j := by
  intro hR; let hC : ℂ → ℂ := fun z => Complex.exp (logFactC z / z)
  have hmpos : 0 < m := by linarith
  have hR_pos : 0 < m / 2 := by linarith
  obtain ⟨hdiff, hagree⟩ := hFactor_holomorphic (R := 3 * m / 4) hm le_rfl
  have hC_bd : ∀ z ∈ sphere (m : ℂ) (m / 2), ‖hC z‖ ≤ 6 * m := fun z hz => by
    have hclz := sphere_subset_closedBall hz; have hz_re : m / 2 ≤ z.re := by
      have := re_ge_of_mem_closedBall hclz; simp only [Complex.ofReal_re] at this; linarith
    have hz_norm_ge : m / 2 ≤ ‖z‖ := hz_re.trans (Complex.re_le_norm z)
    have hz_norm_le : ‖z‖ ≤ (3 / 2 : ℝ) * m :=
      (norm_le_of_mem_closedBall_real hmpos.le hclz).trans (by linarith)
    have hz1_re : m / 2 + 1 ≤ (z + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
    have hz1_norm_le : ‖z + 1‖ ≤ 2 * m :=
      (norm_add_le z 1).trans (by simp only [norm_one]; linarith)
    obtain ⟨hlogz1_re, hlogz1_norm⟩ := norm_log_add_one_le (by linarith) hz1_norm_le
      (Complex.log_im (z + 1) ▸ Complex.abs_arg_le_pi (z + 1))
    obtain ⟨hsplit, hrem_le⟩ := logFactC_div_split (by linarith : 3 ≤ z.re)
    have hrem : ‖(1 / (2 * z)) * Complex.log (z + 1) +
        (-1 + binetJC (z + 1) + ((1 - Analytic.binetJ 1 : ℝ) : ℂ)) / z‖ ≤ 2 := by
      have hsqrt : Real.log (2 * m) ≤ 2 * (2 * m) ^ ((1 : ℝ) / 2) := by
        linarith [log_le_rpow_div (by positivity : (0 : ℝ) < 2 * m) (by norm_num : (0 : ℝ) < 1 / 2)]
      have hsq_le : (2 * m) ^ ((1 : ℝ) / 2) ≤ (1 / 5 : ℝ) * m := by
        have h2 := Real.rpow_le_rpow (by positivity)
          (by nlinarith : 2 * m ≤ ((1 / 5 : ℝ) * m) ^ 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2; norm_num at h2; exact h2
      have h1 : ‖Complex.log (z + 1)‖ / (2 * ‖z‖) ≤ 1 :=
        (div_le_one (by linarith)).mpr (by linarith [Real.pi_lt_four])
      have h2 : (3 : ℝ) / ‖z‖ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith); linarith
    have hre_le : (logFactC z / z).re ≤ Real.log (2 * m) + 1 := by
      have hrem_re := (abs_le.mp ((Complex.abs_re_le_norm _).trans hrem)).2
      rw [hsplit, Complex.add_re, Complex.sub_re, Complex.one_re]; linarith
    dsimp only [hC]; rw [Complex.norm_exp]
    exact (Real.exp_le_exp.mpr hre_le).trans ((by rw [Real.exp_add, Real.exp_log (by positivity)] :
      Real.exp (Real.log (2 * m) + 1) = (2 * m) * Real.exp 1) ▸
      by nlinarith [Real.exp_one_lt_three])
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hR_pos
    (diffContOnCl_of_closedBall hR_pos (hdiff.mono (closedBall_subset_ball (by linarith)))) hC_bd
  rwa [(iteratedDeriv_ofReal_eq isOpen_ball hdiff hagree j m (mem_ball_self (by linarith))).1,
    Complex.norm_real, Real.norm_eq_abs] at hcauchy
private lemma abs_neg_one_pow_mul (k : ℕ) (a : ℝ) : |(-1 : ℝ) ^ k * a| = |a| := by
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
private lemma abs_eq_neg_one_pow_mul {k : ℕ} {a : ℝ} (h : 0 ≤ (-1 : ℝ) ^ k * a) :
    |a| = (-1 : ℝ) ^ k * a := by rw [← abs_of_nonneg h, abs_neg_one_pow_mul]
/-- **Main Higher-Derivative Theorem for `Analytic.curve t`**:
For `t > 1` (`L = log t`), `m ≥ 100`, `L / m ≥ 100`, and `400 * k * m ≤ L`,
`300 * 4^k * k! ≤ (1 / 2) * exp (L / m)`, gives smoothness, strict sign, and bound at `m`. -/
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
  set L : ℝ := Real.log t; set r : ℝ := m ^ 2 / (4 * L)
  have hmpos : 0 < m := (by linarith)
  have hLpos : 0 < L := by have := (le_div_iff₀ hmpos).mp hLm; linarith
  have hrpos : 0 < r := (by positivity)
  obtain ⟨fC, hfC_diff, hfC_real, hfC_approx⟩ := exists_holomorphic_curve_approx ht hm hLm
  have hreal_ball : ∀ x : ℝ, (x : ℂ) ∈ ball (m : ℂ) (2 * r) →
      fC (x : ℂ) = (Analytic.curve t x : ℂ) := fun x hx => hfC_real x (by
    rwa [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hx)
  have hderiv_curve : ∀ j ≤ k, HasDerivAt (iteratedDeriv j (Analytic.curve t))
      (iteratedDeriv (j + 1) (Analytic.curve t) m) m := fun j _ => by
    have h1 := (iteratedDeriv_ofReal_eq isOpen_ball hfC_diff hreal_ball j m
      (mem_ball_self (by positivity))).2
    rwa [(iteratedDeriv_ofReal_eq isOpen_ball hfC_diff hreal_ball (j + 1) m
      (mem_ball_self (by positivity))).1, Complex.ofReal_re] at h1
  let F0C : ℂ → ℂ := fun z => Complex.exp (w0C L z)
  let F0R : ℝ → ℝ := fun u => Real.exp (L / u) * Real.exp (Analytic.logFact u / u)
  have hz_ball_re : ∀ z ∈ ball (m : ℂ) (2 * r), (99 / 100 : ℝ) * m ≤ z.re := fun z hz =>
    (w0C_bounds hm hLm ((show m ^ 2 / (2 * L) = 2 * r by simp only [r]; ring) ▸
      ball_subset_closedBall hz)).1
  have hF0C_diff : DifferentiableOn ℂ F0C (ball (m : ℂ) (2 * r)) := fun z hz => by
    have hz_re := hz_ball_re z hz
    have hne : z ≠ 0 := by intro h0; rw [h0] at hz_re; simp at hz_re; linarith
    exact (Complex.differentiableAt_exp.comp z (((differentiableAt_const _).add
      (diffAt_logFactC (by linarith))).div differentiableAt_id hne)).differentiableWithinAt
  have hF0_real : ∀ x : ℝ, (x : ℂ) ∈ ball (m : ℂ) (2 * r) → F0C (x : ℂ) = (F0R x : ℂ) :=
    fun x hx => by
      have hx_re := hz_ball_re (x : ℂ) hx; simp only [Complex.ofReal_re] at hx_re
      dsimp only [F0C, F0R, w0C]
      rw [logFactC_ofReal (by linarith), add_div, Complex.exp_add, ← Complex.ofReal_div,
        ← Complex.ofReal_div, ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  have herr_cauchy : |iteratedDeriv k (Analytic.curve t) m - iteratedDeriv k F0R m| ≤
      (k.factorial : ℝ) * (25 * m) * (4 * L / m ^ 2) ^ k := by
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hrpos
      (diffContOnCl_of_closedBall hrpos
        ((hfC_diff.fun_sub hF0C_diff).mono (closedBall_subset_ball (by linarith))))
      (fun z hz => hfC_approx z (sphere_subset_closedBall hz))
    have hsub_id : iteratedDeriv k (fun x => Analytic.curve t x - F0R x) m =
        iteratedDeriv k (Analytic.curve t) m - iteratedDeriv k F0R m := iteratedDeriv_sub
      (contDiffAt_of_holomorphic_ofReal (by positivity) k hfC_diff hreal_ball)
      (contDiffAt_of_holomorphic_ofReal (by positivity) k hF0C_diff hF0_real)
    rw [(iteratedDeriv_ofReal_eq isOpen_ball (hfC_diff.fun_sub hF0C_diff) (fun x hx => by
      rw [hreal_ball x hx, hF0_real x hx, Complex.ofReal_sub]) k m
      (mem_ball_self (by positivity))).1, Complex.norm_real, Real.norm_eq_abs, hsub_id] at hc
    exact hc.trans_eq (by simp only [r, div_pow]; field_simp [hLpos.ne', hmpos.ne'])
  let g : ℝ → ℝ := fun u => Real.exp (L / u)
  let hR : ℝ → ℝ := fun u => Real.exp (Analytic.logFact u / u)
  have hg_cd : ContDiffAt ℝ k g m := (contDiffAt_const.div contDiffAt_id hmpos.ne').exp
  have hleib : iteratedDeriv k F0R m = ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * iteratedDeriv j hR m * iteratedDeriv (k - j) g m := by
    obtain ⟨hd, ha⟩ := hFactor_holomorphic (R := m / 2) hm (by linarith)
    rw [show F0R = hR * g from funext fun u => mul_comm _ _, iteratedDeriv_mul
      (contDiffAt_of_holomorphic_ofReal (by positivity) k hd ha) hg_cd]
  obtain ⟨hg_lo, hg_ratio, hg_hi⟩ := iteratedDeriv_exp_div_bounds hLpos hmpos
  set G : ℝ := (-1 : ℝ) ^ k * iteratedDeriv k g m
  have hG_lo : (L / m ^ 2) ^ k * Real.exp (L / m) ≤ G := hg_lo k
  have hG_pos : 0 < G := lt_of_lt_of_le (by positivity) hG_lo
  have hG_hi : G ≤ ((3 / 2 : ℝ) * L / m ^ 2) ^ k * Real.exp (L / m) := hg_hi k (by linarith)
  have hh_lo : m / 8 ≤ hR m := by
    have h2 := Real.exp_le_exp.mpr (Analytic.logFact_div_bounds (by linarith : (1 : ℝ) ≤ m)).1.le
    rw [Real.exp_sub, Real.exp_log hmpos] at h2; have he2 : Real.exp 2 ≤ 8 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    exact (div_le_div_of_nonneg_left hmpos.le (Real.exp_pos 2) he2).trans h2
  have hh_hi : hR m ≤ m := by
    have h1 := (Analytic.logFact_div_bounds (by linarith : (1 : ℝ) ≤ m)).2
    have : 13 / (12 * m) ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log hmpos)
  have htail_le : |∑ j ∈ Finset.Icc 1 k, (k.choose j : ℝ) * iteratedDeriv j hR m *
      iteratedDeriv (k - j) g m| ≤ (1 / 4 : ℝ) * (G * hR m) := by
    have hterm : ∀ j ∈ Finset.Icc 1 k, |(k.choose j : ℝ) * iteratedDeriv j hR m *
        iteratedDeriv (k - j) g m| ≤ (6 * m * G) * (1 / 200 : ℝ) ^ j := fun j hj => by
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hch_le : (k.choose j : ℝ) * (j.factorial : ℝ) ≤ (k : ℝ) ^ j := by
        exact_mod_cast (by rw [mul_comm]; exact factorial_mul_choose_le_pow k j)
      have hg_j : |iteratedDeriv (k - j) g m| ≤ (m ^ 2 / L) ^ j * G := by
        rw [abs_eq_neg_one_pow_mul (le_trans (by positivity) (hg_lo (k - j)))]
        exact hg_ratio k j (Finset.mem_Icc.mp hj).2
      have hratio_le : 2 * (k : ℝ) * m / L ≤ 1 / 200 := (div_le_iff₀ hLpos).mpr (by linarith)
      have hbd : (k.choose j : ℝ) * ((j.factorial : ℝ) * (6 * m) / (m / 2) ^ j) *
          ((m ^ 2 / L) ^ j * G) ≤ (6 * m * G) * (2 * (k : ℝ) * m / L) ^ j := by
        calc _ = ((k.choose j : ℝ) * (j.factorial : ℝ)) * (6 * m * G) *
            ((m ^ 2 / L) ^ j / (m / 2) ^ j) := by ring
          _ ≤ (k : ℝ) ^ j * (6 * m * G) * ((m ^ 2 / L) ^ j / (m / 2) ^ j) := by gcongr
          _ = (6 * m * G) * (2 * (k : ℝ) * m / L) ^ j := by
            rw [← div_pow, mul_comm ((k : ℝ) ^ j), mul_assoc, ← mul_pow]; congr 2
            field_simp [hmpos.ne', hLpos.ne']
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hFactor_deriv_bound hm j) (Nat.cast_nonneg _))
        hg_j (abs_nonneg _) (by positivity)).trans (hbd.trans (by gcongr))
    have hgeom_sum : ∑ j ∈ Finset.Icc 1 k, (1 / 200 : ℝ) ^ j ≤ 1 / 199 := by
      have hid : ∀ n : ℕ, ∑ j ∈ Finset.Icc 1 n, (1 / 200 : ℝ) ^ j + (1 / 200 : ℝ) ^ n / 199 =
          1 / 199 := fun n => by induction n with | zero => simp | succ n ih =>
          rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by ext j; simp; omega,
            Finset.sum_insert (by simp), pow_succ]; linarith
      linarith [hid k, show (0 : ℝ) ≤ (1 / 200 : ℝ) ^ k / 199 by positivity]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans
      ((by rw [← Finset.mul_sum]; gcongr : ∑ j ∈ Finset.Icc 1 k, (6 * m * G) * (1 / 200 : ℝ) ^ j ≤
        (6 * m * G) * (1 / 199 : ℝ)).trans (by nlinarith)))
  have hF0_split : (-1 : ℝ) ^ k * iteratedDeriv k F0R m = G * hR m + (-1 : ℝ) ^ k *
      ∑ j ∈ Finset.Icc 1 k, (k.choose j : ℝ) * iteratedDeriv j hR m *
        iteratedDeriv (k - j) g m := by
    rw [hleib, show Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) by ext j; simp; omega,
      Finset.sum_insert (by simp)]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero,
      mul_add]; dsimp only [G]; ring
  have htail_abs := (abs_neg_one_pow_mul k _).trans_le htail_le
  have hF0_hi : (-1 : ℝ) ^ k * iteratedDeriv k F0R m ≤ (5 / 4 : ℝ) * (G * hR m) := by
    rw [hF0_split]; linarith [(abs_le.mp htail_abs).2]
  have hF0_lo2 : (m / 12) * (L / m ^ 2) ^ k * Real.exp (L / m) ≤
      (-1 : ℝ) ^ k * iteratedDeriv k F0R m := by
    have := mul_le_mul hG_lo hh_lo (by positivity) hG_pos.le
    rw [hF0_split]; linarith [(abs_le.mp htail_abs).1]
  have herr_signed : |(-1 : ℝ) ^ k * iteratedDeriv k (Analytic.curve t) m -
      (-1 : ℝ) ^ k * iteratedDeriv k F0R m| ≤
      (1 / 2 : ℝ) * ((m / 12) * (L / m ^ 2) ^ k * Real.exp (L / m)) := by
    rw [← mul_sub, abs_neg_one_pow_mul]
    exact herr_cauchy.trans ((by rw [show (4 * L / m ^ 2) ^ k = (4 : ℝ) ^ k * (L / m ^ 2) ^ k by
      rw [← mul_pow]; congr 1; ring]; ring :
      (k.factorial : ℝ) * (25 * m) * (4 * L / m ^ 2) ^ k =
        (m / 12) * (L / m ^ 2) ^ k * (300 * (4 : ℝ) ^ k * (k.factorial : ℝ))) ▸
      (mul_le_mul_of_nonneg_left hk_err (by positivity)).trans_eq (by ring))
  have hmain_pos : 0 < (m / 12) * (L / m ^ 2) ^ k * Real.exp (L / m) := (by positivity)
  have hsign : 0 < (-1 : ℝ) ^ k * iteratedDeriv k (Analytic.curve t) m :=
    (by linarith [(abs_le.mp herr_signed).1])
  refine ⟨hderiv_curve, hsign, ?_⟩; rw [abs_eq_neg_one_pow_mul hsign.le]
  have h1 : G * hR m ≤ ((3 / 2 : ℝ) * L / m ^ 2) ^ k * Real.exp (L / m) * m :=
    mul_le_mul hG_hi hh_hi (by positivity) (by positivity)
  have hpow : (L / m ^ 2) ^ k ≤ ((3 / 2 : ℝ) * L / m ^ 2) ^ k :=
    pow_le_pow_left₀ (by positivity) (by gcongr; linarith) k
  have herr_hi2 : (1 / 2 : ℝ) * ((m / 12) * (L / m ^ 2) ^ k * Real.exp (L / m)) ≤
      (1 / 24 : ℝ) * m * ((3 / 2 : ℝ) * L / m ^ 2) ^ k * Real.exp (L / m) := by
    calc _ ≤ (1 / 2 : ℝ) * ((m / 12) * ((3 / 2 : ℝ) * L / m ^ 2) ^ k * Real.exp (L / m)) := by
          gcongr
      _ = _ := by ring
  have hterm_nn : 0 ≤ m * ((3 / 2 : ℝ) * L / m ^ 2) ^ k * Real.exp (L / m) := (by positivity)
  linarith [(abs_le.mp herr_signed).2]

end SingmastersConjecture.Outer
