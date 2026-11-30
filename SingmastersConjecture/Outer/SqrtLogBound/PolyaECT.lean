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

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Real Wronskians, confluent exponential Wronskians, and the quantitative Pólya ECT bound

This module (Leaf 1C of the `N(t) ≤ 30000 √(log t)` formalization) develops:

1. **Real Wronskian calculus** for `realWronskian n φ x = det (φ_s^{(r)}(x))_{r,s}`: locality
   (`realWronskian_congr`), constant column scaling (`realWronskian_smul_cols`), expansion along
   a constant column (`realWronskian_cons_const`), the Leibniz rule `W(g φ) = g^n W(φ)`
   (`realWronskian_mul_left`, `realWronskian_mul_exp`), affine changes of variables
   (`realWronskian_comp_affine`), and the bridge from complex Wronskians of holomorphic functions
   which are real on `ℝ` (`det_iteratedDeriv_eq_realWronskian`).
2. **Exact confluent exponential Wronskian** (`realWronskian_realExpSystem2`):
   `W(1, …, w^(a-1), e^w, …, w^(b-1) e^w, e^(2w), …, w^(c-1) e^(2w))(w)
     = (∏_{i<a} i!) (∏_{j<b} j!) (∏_{k<c} k!) 2^(ac) e^((b + 2c) w)`,
   by induction on the shape `(a, b, c)`, alternately expanding along the constant column and
   factoring `e^w` out of all columns; `realWronskian_realExpSystem1` is the case `c = 0`, and
   `prefixWronskian_realExpSystem2` identifies every leading principal Wronskian.
3. **Quantitative Pólya ECT box-integral lower bound (Lemma 2.5)** (`det_eval_ge_of_polya_ect`):
   from the one-step reduction `W(g_1, …, g_k) = g_1^k W((g_2/g_1)', …, (g_k/g_1)')`
   (`realWronskian_succ_eq_pow_mul`), row differences of the evaluation matrix, the fundamental
   theorem of calculus, and row-by-row integration of determinant inequalities, giving
   `det (φ_s(t_r)) ≥ (∏_k w_k^(n-k)) V(t) / ∏_k k!` for Pólya weights `w_k ≥ w_min k`.
4. **Noisy Cramer rule** (`cramer_mul_det_le`):
   `|c_j| |det M| ≤ n (n-1)! M_max^(n-1) δ` whenever `|M_ij| ≤ M_max` and `|(M c)_i| ≤ δ`.
-/

@[expose] public section

open scoped ContDiff
open Matrix Finset

namespace SingmastersConjecture.Outer.SqrtLogBound

/-- The real Wronskian `W(φ_0, …, φ_{n-1})(x) = det (φ_s^{(r)}(x))_{r,s}`
(`Matrix.of f` is definitionally `f`, so this is `Matrix.det (fun r s => …)`). -/
noncomputable def realWronskian (n : ℕ) (φ : Fin n → ℝ → ℝ) (x : ℝ) : ℝ :=
  Matrix.det (Matrix.of fun r s : Fin n => iteratedDeriv (r : ℕ) (φ s) x)

/-- The real system `{1, w, …, w^(a-1), G1, w G1, …, w^(b-1) G1, G2, w G2, …, w^(c-1) G2}`
(same ordering as `hpSystem2`). -/
noncomputable def realSystem2 (a b c : ℕ) (G1 G2 : ℝ → ℝ) (s : Fin (a + b + c)) (x : ℝ) : ℝ :=
  if (s : ℕ) < a then x ^ (s : ℕ)
  else if (s : ℕ) < a + b then x ^ ((s : ℕ) - a) * G1 x
  else x ^ ((s : ℕ) - (a + b)) * G2 x

/-- The real system `{1, w, …, w^(a-1), G1, w G1, …, w^(b-1) G1}` (same ordering as
`hpSystem1`). -/
noncomputable def realSystem1 (a b : ℕ) (G1 : ℝ → ℝ) (s : Fin (a + b)) (x : ℝ) : ℝ :=
  if (s : ℕ) < a then x ^ (s : ℕ) else x ^ ((s : ℕ) - a) * G1 x

/-- The confluent exponential system
`{1, …, w^(a-1), e^w, …, w^(b-1) e^w, e^{2w}, …, w^(c-1) e^{2w}}`. -/
noncomputable def realExpSystem2 (a b c : ℕ) : Fin (a + b + c) → ℝ → ℝ :=
  realSystem2 a b c Real.exp (fun w => Real.exp (2 * w))

/-- `realSystem2` in `Fin.addCases` form (the shape of `hpSystem2`). -/
theorem realSystem2_eq_addCases (a b c : ℕ) (G1 G2 : ℝ → ℝ) :
    realSystem2 a b c G1 G2 = Fin.addCases
      (Fin.addCases (fun i x => x ^ (i : ℕ)) (fun j x => x ^ (j : ℕ) * G1 x))
      (fun k x => x ^ (k : ℕ) * G2 x) := by
  funext s x
  induction s using Fin.addCases with
  | left st =>
    induction st using Fin.addCases with
    | left i =>
      have hi := i.isLt
      simp only [realSystem2, Fin.addCases_left, Fin.val_castAdd, if_pos hi]
    | right j =>
      have hj := j.isLt
      simp only [realSystem2, Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd,
        Fin.val_natAdd, if_neg (show ¬ a + (j : ℕ) < a by omega),
        if_pos (show a + (j : ℕ) < a + b by omega), Nat.add_sub_cancel_left]
  | right k =>
    simp only [realSystem2, Fin.addCases_right, Fin.val_natAdd,
      if_neg (show ¬ a + b + (k : ℕ) < a by omega),
      if_neg (show ¬ a + b + (k : ℕ) < a + b by omega), Nat.add_sub_cancel_left]

/-- `realSystem1` in `Fin.addCases` form (the shape of `hpSystem1`). -/
theorem realSystem1_eq_addCases (a b : ℕ) (G1 : ℝ → ℝ) :
    realSystem1 a b G1 =
      Fin.addCases (fun i x => x ^ (i : ℕ)) (fun j x => x ^ (j : ℕ) * G1 x) := by
  funext s x
  induction s using Fin.addCases with
  | left i =>
    have hi := i.isLt
    simp only [realSystem1, Fin.addCases_left, Fin.val_castAdd, if_pos hi]
  | right j =>
    simp only [realSystem1, Fin.addCases_right, Fin.val_natAdd,
      if_neg (show ¬ a + (j : ℕ) < a by omega), Nat.add_sub_cancel_left]

/-! ### Real Wronskian calculus -/

/-- Locality: the Wronskian at `x` only depends on the germs of the `φ s` at `x`. -/
theorem realWronskian_congr {n : ℕ} {φ ψ : Fin n → ℝ → ℝ} {x : ℝ}
    (h : ∀ s, φ s =ᶠ[nhds x] ψ s) : realWronskian n φ x = realWronskian n ψ x := by
  unfold realWronskian
  congr 1
  ext r s
  exact (h s).iteratedDeriv_eq r

/-- Constant column scaling: `W(c_0 φ_0, …) = (∏ c_s) W(φ)`. -/
theorem realWronskian_smul_cols {n : ℕ} (c : Fin n → ℝ) (φ : Fin n → ℝ → ℝ) (x : ℝ) :
    realWronskian n (fun s y => c s * φ s y) x = (∏ s, c s) * realWronskian n φ x := by
  unfold realWronskian
  rw [← Matrix.det_mul_row]
  congr 1
  ext r s
  simp

/-- Expansion along a constant first column: `W(c, φ_1, …, φ_n) = c · W(φ_1', …, φ_n')`. -/
theorem realWronskian_cons_const {n : ℕ} (φ : Fin (n + 1) → ℝ → ℝ) (c : ℝ)
    (hc : φ 0 = fun _ => c) (x : ℝ) :
    realWronskian (n + 1) φ x = c * realWronskian n (fun s => deriv (φ s.succ)) x := by
  unfold realWronskian
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have h0 : ∀ i : Fin n,
      (Matrix.of fun r s : Fin (n + 1) => iteratedDeriv (r : ℕ) (φ s) x) i.succ 0 = 0 := by
    intro i
    simp [hc, iteratedDeriv_const]
  have h00 : (Matrix.of fun r s : Fin (n + 1) => iteratedDeriv (r : ℕ) (φ s) x) 0 0 = c := by
    simp [hc]
  simp only [h0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, h00, Fin.val_zero,
    pow_zero, one_mul, Fin.succAbove_zero]
  congr 2
  ext r s
  simp [iteratedDeriv_succ']

/-- Leibniz rule: `W(g φ_0, …, g φ_{n-1})(x) = g(x)^n W(φ)(x)`. -/
theorem realWronskian_mul_left {n : ℕ} (g : ℝ → ℝ) (φ : Fin n → ℝ → ℝ) {x : ℝ}
    (hg : ContDiffAt ℝ n g x) (hφ : ∀ s, ContDiffAt ℝ n (φ s) x) :
    realWronskian n (fun s y => g y * φ s y) x = g x ^ n * realWronskian n φ x := by
  unfold realWronskian
  set A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r s => iteratedDeriv (r : ℕ) (φ s) x with hA
  set L : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun r q => ((r : ℕ).choose q : ℝ) * iteratedDeriv ((r : ℕ) - q) g x with hL
  have hB : (Matrix.of fun r s : Fin n => iteratedDeriv (r : ℕ) (fun y => g y * φ s y) x) =
      L * A := by
    ext r s
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, L, A]
    have hr : (r : ℕ) < n := r.isLt
    have hrn : ((r : ℕ) : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hr.le
    rw [show (fun y => g y * φ s y) = (fun y => φ s y * g y) from funext fun y => mul_comm _ _]
    rw [iteratedDeriv_fun_mul ((hφ s).of_le hrn) (hg.of_le hrn)]
    rw [Fin.sum_univ_eq_sum_range
      (fun q => ((r : ℕ).choose q : ℝ) * iteratedDeriv ((r : ℕ) - q) g x *
        iteratedDeriv q (φ s) x) n]
    rw [← Finset.sum_range_add_sum_Ico _ (show (r : ℕ) + 1 ≤ n by omega)]
    rw [Finset.sum_eq_zero (s := Finset.Ico ((r : ℕ) + 1) n), add_zero]
    · refine Finset.sum_congr rfl fun i _ => by ring
    · intro i hi
      rw [Finset.mem_Ico] at hi
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  rw [hB, Matrix.det_mul, Matrix.det_of_isLowerTriangular L]
  · simp [L]
  · intro i j hij
    have hij' : (i : ℕ) < j := Fin.lt_def.mp (by simpa using hij)
    simp [L, Nat.choose_eq_zero_of_lt hij']


/-- Multiplying all columns by `exp (lam * y)`: `W(e^{λy} φ_s) = e^{n λ x} W(φ)`. -/
theorem realWronskian_mul_exp {n : ℕ} (lam : ℝ) (φ : Fin n → ℝ → ℝ) {x : ℝ}
    (hφ : ∀ s, ContDiffAt ℝ n (φ s) x) :
    realWronskian n (fun s y => Real.exp (lam * y) * φ s y) x =
      Real.exp ((n : ℝ) * lam * x) * realWronskian n φ x := by
  have hg : ContDiff ℝ n (fun y => Real.exp (lam * y)) := by fun_prop
  rw [realWronskian_mul_left _ _ hg.contDiffAt hφ, ← Real.exp_nat_mul]
  ring_nf

/-- Reindexing a Wronskian along `Fin.cast`. -/
theorem realWronskian_cast {m n : ℕ} (h : m = n) (φ : Fin n → ℝ → ℝ) (x : ℝ) :
    realWronskian m (fun i => φ (Fin.cast h i)) x = realWronskian n φ x := by
  subst h
  rfl

/-! ### Affine change of variables and the complex-to-real bridge -/

/-! #### Affine change of variables -/

/-- Iterated derivatives of an affine reparametrization (no smoothness needed). -/
private theorem br_iteratedDeriv_comp_affine (f : ℝ → ℝ) (lam u0 : ℝ) (r : ℕ) :
    iteratedDeriv r (fun u => f (lam * u + u0)) =
      fun x => lam ^ r * iteratedDeriv r f (lam * x + u0) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ, ih, deriv_const_mul_field', iteratedDeriv_succ]
    funext x
    have h := deriv_comp_mul_left lam (fun y => iteratedDeriv r f (y + u0)) x
    rw [deriv_comp_add_const (iteratedDeriv r f) u0 (lam * x), smul_eq_mul] at h
    rw [h, pow_succ]
    ring

/-- Affine change of variables in the real Wronskian:
`W(φ_s(λ u + u₀))(x) = λ ^ (n (n - 1) / 2) · W(φ)(λ x + u₀)`. No smoothness is needed. -/
theorem realWronskian_comp_affine (n : ℕ) (φ : Fin n → ℝ → ℝ) (lam u0 x : ℝ) :
    realWronskian n (fun s u => φ s (lam * u + u0)) x =
      lam ^ (n * (n - 1) / 2) * realWronskian n φ (lam * x + u0) := by
  unfold realWronskian
  rw [← Finset.sum_range_id, ← Fin.sum_univ_eq_sum_range, ← Finset.prod_pow_eq_pow_sum,
    ← Matrix.det_mul_column]
  congr 1
  ext r s
  simp [br_iteratedDeriv_comp_affine]

/-! #### Complex-to-real bridge -/

/-- The real points of an open set `U ⊆ ℂ` form an open subset of `ℝ`. -/
private theorem br_isOpen_real {U : Set ℂ} (hU : IsOpen U) : IsOpen {x : ℝ | (x : ℂ) ∈ U} :=
  hU.preimage Complex.continuous_ofReal

/-- Iterated derivatives of a holomorphic function on an open set are holomorphic. -/
private theorem br_differentiableOn_iteratedDeriv {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (k : ℕ) : DifferentiableOn ℂ (iteratedDeriv k f) U := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv hU

/-- Iterated complex derivatives of a holomorphic function which is real on the real points of
`U` agree there with the iterated real derivatives of its restriction to `ℝ`. -/
theorem iteratedDeriv_ofReal_of_real {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hreal : ∀ x : ℝ, (x : ℂ) ∈ U → (f x).im = 0) (k : ℕ)
    {x : ℝ} (hx : (x : ℂ) ∈ U) :
    iteratedDeriv k f (x : ℂ) = ((iteratedDeriv k (fun t : ℝ => (f t).re) x : ℝ) : ℂ) := by
  induction k generalizing x with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact Complex.ext (by simp) (by simp [hreal x hx])
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    set g := iteratedDeriv k f
    set h := iteratedDeriv k (fun t : ℝ => (f t).re)
    have hgd : HasDerivAt g (deriv g x) x :=
      ((br_differentiableOn_iteratedDeriv hU hf k).differentiableAt
        (hU.mem_nhds hx)).hasDerivAt
    have hev : (fun t : ℝ => g t) =ᶠ[nhds x] fun t => ((h t : ℝ) : ℂ) :=
      Filter.eventually_of_mem ((br_isOpen_real hU).mem_nhds hx) fun t ht => ih ht
    have h1 : HasDerivAt (fun t : ℝ => ((h t : ℝ) : ℂ)) (deriv g x) x :=
      hgd.comp_ofReal.congr_of_eventuallyEq hev.symm
    have h2 : HasDerivAt h (deriv g x).re x := by
      refine hgd.real_of_complex.congr_of_eventuallyEq ?_
      filter_upwards [hev] with t ht
      rw [ht, Complex.ofReal_re]
    rw [h2.deriv]
    exact h1.unique h2.ofReal_comp

/-- The complex Wronskian matrix of holomorphic functions which are real on the real points of
`U` has determinant equal to the real Wronskian of their restrictions to `ℝ`. -/
theorem det_iteratedDeriv_eq_realWronskian {n : ℕ} (F : Fin n → ℂ → ℂ) {U : Set ℂ}
    (hU : IsOpen U) (hF : ∀ s, DifferentiableOn ℂ (F s) U)
    (hreal : ∀ s (x : ℝ), (x : ℂ) ∈ U → (F s x).im = 0) {x0 : ℝ} (hx0 : (x0 : ℂ) ∈ U) :
    Matrix.det (Matrix.of fun r s : Fin n => iteratedDeriv (r : ℕ) (F s) (x0 : ℂ)) =
      ((realWronskian n (fun s x => (F s x).re) x0 : ℝ) : ℂ) := by
  unfold realWronskian
  have hmap := RingHom.map_det Complex.ofRealHom
    (Matrix.of fun r s : Fin n => iteratedDeriv (r : ℕ) (fun x : ℝ => (F s x).re) x0)
  rw [Complex.ofRealHom_eq_coe] at hmap
  rw [hmap]
  congr 1
  ext r s
  simp [iteratedDeriv_ofReal_of_real hU (hF s) (hreal s) r hx0]

/-- The bridge at the origin: `det (F_s^{(r)}(0)) = W((F_s)|_ℝ)(0)` (as complex numbers). -/
theorem det_iteratedDeriv_zero_eq_realWronskian {n : ℕ} (F : Fin n → ℂ → ℂ) {U : Set ℂ}
    (hU : IsOpen U) (hF : ∀ s, DifferentiableOn ℂ (F s) U)
    (hreal : ∀ s (x : ℝ), (x : ℂ) ∈ U → (F s x).im = 0) (h0 : (0 : ℂ) ∈ U) :
    Matrix.det (Matrix.of fun r s : Fin n => iteratedDeriv (r : ℕ) (F s) 0) =
      ((realWronskian n (fun s x => (F s x).re) 0 : ℝ) : ℂ) := by
  simpa using det_iteratedDeriv_eq_realWronskian F hU hF hreal (x0 := 0) (by simpa using h0)

/-- The real part of the restriction to `ℝ` of a holomorphic function is smooth on the real
points of `U`. -/
theorem contDiffOn_re_comp_ofReal {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℝ ∞ (fun x : ℝ => (f x).re) {x : ℝ | (x : ℂ) ∈ U} := by
  have h1 : ContDiffOn ℝ ∞ f U := (hf.contDiffOn hU).restrict_scalars ℝ
  have h2 : ContDiffOn ℝ ∞ (fun x : ℝ => f x) {x : ℝ | (x : ℂ) ∈ U} :=
    h1.comp Complex.ofRealCLM.contDiff.contDiffOn fun _ hx => hx
  exact Complex.reCLM.contDiff.comp_contDiffOn h2


/-! ### Wronskians of the confluent exponential systems -/

/-- Exponent of column `v` for the shape `(a, b, ·)`: `0`, `1`, `2` on the three blocks. -/
private def ew_lam (a b v : ℕ) : ℕ := if v < a then 0 else if v < a + b then 1 else 2

/-- Polynomial degree of column `v` for the shape `(a, b, ·)`. -/
private def ew_deg (a b v : ℕ) : ℕ :=
  if v < a then v else if v < a + b then v - a else v - (a + b)

/-- Weight of column `v` for the shape `(a, b, ·)`. -/
private noncomputable def ew_w (a b v : ℕ) : ℝ :=
  ((ew_deg a b v).factorial : ℝ) * (if a + b ≤ v then 2 ^ a else 1)

/-- The Wronskian formula for the shape `(a, b, n - a - b)` with leading coefficients `α`. -/
private def ew_Stmt (n a b : ℕ) : Prop :=
  ∀ (P : Fin n → Polynomial ℝ) (α : Fin n → ℝ),
    (∀ s : Fin n, (P s).natDegree ≤ ew_deg a b s) →
    (∀ s : Fin n, (P s).coeff (ew_deg a b s) = α s) →
    ∀ x : ℝ, realWronskian n (fun s y => (P s).eval y * Real.exp ((ew_lam a b s : ℝ) * y)) x =
      (∏ s : Fin n, α s * ew_w a b s) * Real.exp ((∑ s : Fin n, (ew_lam a b s : ℝ)) * x)

private theorem ew_base (a b : ℕ) : ew_Stmt 0 a b := by
  intro P α _ _ x
  simp [realWronskian]

private theorem ew_lam_succ (a b v : ℕ) : ew_lam (a + 1) b (v + 1) = ew_lam a b v := by
  unfold ew_lam; split_ifs <;> omega

private theorem ew_deriv (p : Polynomial ℝ) (l : ℝ) :
    deriv (fun y => p.eval y * Real.exp (l * y)) =
      fun y => (Polynomial.derivative p + Polynomial.C l * p).eval y * Real.exp (l * y) := by
  funext y
  have h1 := p.hasDerivAt y
  have h2 : HasDerivAt (fun y => Real.exp (l * y)) (Real.exp (l * y) * l) y := by
    simpa using ((hasDerivAt_id y).const_mul l).exp
  rw [(h1.fun_mul h2).deriv]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  ring

private theorem ew_coeff_Q (p : Polynomial ℝ) (l : ℝ) (N : ℕ) :
    (Polynomial.derivative p + Polynomial.C l * p).coeff N =
      p.coeff (N + 1) * ((N : ℝ) + 1) + l * p.coeff N := by
  rw [Polynomial.coeff_add, Polynomial.coeff_derivative, Polynomial.coeff_C_mul]

private theorem ew_col (a b v : ℕ) (p : Polynomial ℝ)
    (hp : p.natDegree ≤ ew_deg (a + 1) b (v + 1)) :
    (Polynomial.derivative p + Polynomial.C (ew_lam a b v : ℝ) * p).natDegree ≤ ew_deg a b v ∧
    (Polynomial.derivative p + Polynomial.C (ew_lam a b v : ℝ) * p).coeff (ew_deg a b v) *
        ew_w a b v = p.coeff (ew_deg (a + 1) b (v + 1)) * ew_w (a + 1) b (v + 1) := by
  have hz : ∀ N, ew_deg (a + 1) b (v + 1) < N → p.coeff N = 0 := fun N hN =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hN)
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  simp only [ew_coeff_Q]
  rcases lt_or_ge v a with h1 | h1
  · have e1 : ew_deg a b v = v := by unfold ew_deg; split_ifs <;> omega
    have e2 : ew_deg (a + 1) b (v + 1) = v + 1 := by unfold ew_deg; split_ifs <;> omega
    have e3 : ew_lam a b v = 0 := by unfold ew_lam; split_ifs <;> omega
    have e4 : ew_w a b v = (v.factorial : ℝ) := by
      unfold ew_w; rw [e1, if_neg (by omega), mul_one]
    have e5 : ew_w (a + 1) b (v + 1) = ((v + 1).factorial : ℝ) := by
      unfold ew_w; rw [e2, if_neg (by omega), mul_one]
    rw [e2] at hz
    refine ⟨fun N hN => ?_, ?_⟩
    · rw [e1] at hN
      rw [e3, hz (N + 1) (by omega)]
      simp
    · rw [e1, e2, e3, e4, e5, Nat.factorial_succ]
      push_cast
      ring
  rcases lt_or_ge v (a + b) with h2 | h2
  · have e1 : ew_deg a b v = v - a := by unfold ew_deg; split_ifs <;> omega
    have e2 : ew_deg (a + 1) b (v + 1) = v - a := by unfold ew_deg; split_ifs <;> omega
    have e3 : ew_lam a b v = 1 := by unfold ew_lam; split_ifs <;> omega
    have e4 : ew_w a b v = ((v - a).factorial : ℝ) := by
      unfold ew_w; rw [e1, if_neg (by omega), mul_one]
    have e5 : ew_w (a + 1) b (v + 1) = ((v - a).factorial : ℝ) := by
      unfold ew_w; rw [e2, if_neg (by omega), mul_one]
    rw [e2] at hz
    refine ⟨fun N hN => ?_, ?_⟩
    · rw [e1] at hN
      rw [hz N hN, hz (N + 1) (by omega)]
      simp
    · rw [e1, e2, e3, e4, e5, hz (v - a + 1) (by omega)]
      push_cast
      ring
  · have e1 : ew_deg a b v = v - (a + b) := by unfold ew_deg; split_ifs <;> omega
    have e2 : ew_deg (a + 1) b (v + 1) = v - (a + b) := by unfold ew_deg; split_ifs <;> omega
    have e3 : ew_lam a b v = 2 := by unfold ew_lam; split_ifs <;> omega
    have e4 : ew_w a b v = ((v - (a + b)).factorial : ℝ) * 2 ^ a := by
      unfold ew_w; rw [e1, if_pos (by omega)]
    have e5 : ew_w (a + 1) b (v + 1) = ((v - (a + b)).factorial : ℝ) * 2 ^ (a + 1) := by
      unfold ew_w; rw [e2, if_pos (by omega)]
    rw [e2] at hz
    refine ⟨fun N hN => ?_, ?_⟩
    · rw [e1] at hN
      rw [hz N hN, hz (N + 1) (by omega)]
      simp
    · rw [e1, e2, e3, e4, e5, hz (v - (a + b) + 1) (by omega)]
      push_cast
      ring

private theorem ew_step_cons {n a b : ℕ} (ih : ew_Stmt n a b) : ew_Stmt (n + 1) (a + 1) b := by
  intro P α hdeg hcoeff x
  have hd0 : ew_deg (a + 1) b ((0 : Fin (n + 1)) : ℕ) = 0 := by simp [ew_deg]
  have hP0 : P 0 = Polynomial.C (α 0) := by
    have h := hdeg 0
    have h' := hcoeff 0
    rw [hd0] at h h'
    rw [Polynomial.eq_C_of_natDegree_le_zero h, h']
  have hc : (fun y => (P 0).eval y * Real.exp ((ew_lam (a + 1) b ((0 : Fin (n + 1)) : ℕ) : ℝ) * y))
      = fun _ => α 0 := by
    funext y
    simp [hP0, ew_lam]
  rw [realWronskian_cons_const
    (fun s y => (P s).eval y * Real.exp ((ew_lam (a + 1) b s : ℝ) * y)) (α 0) hc x]
  set Q : Fin n → Polynomial ℝ := fun s =>
    Polynomial.derivative (P s.succ) + Polynomial.C (ew_lam a b s : ℝ) * P s.succ with hQ
  have hcols : (fun s : Fin n => deriv
      ((fun s y => (P s).eval y * Real.exp ((ew_lam (a + 1) b s : ℝ) * y)) s.succ)) =
      fun s y => (Q s).eval y * Real.exp ((ew_lam a b s : ℝ) * y) := by
    funext s
    simp only [Fin.val_succ, ew_lam_succ, hQ]
    rw [ew_deriv]
  have hcol := fun s : Fin n => ew_col a b s (P s.succ) (by simpa using hdeg s.succ)
  rw [hcols, ih Q (fun s => (Q s).coeff (ew_deg a b s)) (fun s => (hcol s).1) (fun _ => rfl) x,
    Fin.prod_univ_succ, Fin.sum_univ_succ]
  have hw0 : ew_w (a + 1) b ((0 : Fin (n + 1)) : ℕ) = 1 := by simp [ew_w, ew_deg]
  have hl0 : ew_lam (a + 1) b ((0 : Fin (n + 1)) : ℕ) = 0 := by simp [ew_lam]
  have hprod : ∏ s : Fin n, (Q s).coeff (ew_deg a b s) * ew_w a b s =
      ∏ s : Fin n, α s.succ * ew_w (a + 1) b (s.succ : ℕ) := by
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [(hcol s).2, Fin.val_succ, ← hcoeff s.succ, Fin.val_succ]
  simp only [hw0, hl0, hprod, Fin.val_succ, ew_lam_succ, Nat.cast_zero, zero_add]
  ring

private theorem ew_contDiff_eval (p : Polynomial ℝ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (fun y : ℝ => p.eval y) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simpa using hf.add hg
  | monomial n a => simpa using contDiff_const.mul (contDiff_id.pow n)

private theorem ew_contDiff (p : Polynomial ℝ) (l : ℝ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (fun y => p.eval y * Real.exp (l * y)) :=
  (ew_contDiff_eval p k).mul (contDiff_const.mul contDiff_id).exp

private theorem ew_step_shift {n b c : ℕ} (hn : n ≤ b + c) (ih : ew_Stmt n b c) :
    ew_Stmt n 0 b := by
  intro P α hdeg hcoeff x
  have hdeg_eq : ∀ s : Fin n, ew_deg 0 b s = ew_deg b c s := by
    intro s
    have := s.isLt
    unfold ew_deg
    split_ifs <;> omega
  have hlam_eq : ∀ s : Fin n, (ew_lam 0 b s : ℝ) = (ew_lam b c s : ℝ) + 1 := by
    intro s
    have := s.isLt
    have h : ew_lam 0 b s = ew_lam b c s + 1 := by unfold ew_lam; split_ifs <;> omega
    rw [h]
    push_cast
    ring
  have hw_eq : ∀ s : Fin n, ew_w 0 b s = ew_w b c s := by
    intro s
    have := s.isLt
    unfold ew_w
    rw [hdeg_eq s]
    split_ifs <;> first | omega | simp
  have hfun : (fun s y => (P s).eval y * Real.exp ((ew_lam 0 b s : ℝ) * y)) =
      fun s y => Real.exp y * ((P s).eval y * Real.exp ((ew_lam b c s : ℝ) * y)) := by
    funext s y
    rw [hlam_eq s, add_mul, one_mul, Real.exp_add]
    ring
  rw [hfun, realWronskian_mul_left Real.exp _ Real.contDiff_exp.contDiffAt
    (fun s => (ew_contDiff _ _ _).contDiffAt)]
  rw [ih P α (fun s => (hdeg_eq s) ▸ hdeg s) (fun s => (hdeg_eq s) ▸ hcoeff s) x]
  simp only [hw_eq, hlam_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [← Real.exp_nat_mul, add_mul, Real.exp_add]
  ring

private theorem ew_main (n a b : ℕ) : ew_Stmt n a b := by
  induction n generalizing a b with
  | zero => exact ew_base a b
  | succ n ih =>
    have h1 : ∀ a b, ew_Stmt (n + 1) (a + 1) b := fun a b => ew_step_cons (ih a b)
    have h2 : ∀ b, ew_Stmt (n + 1) 0 (b + 1) := fun b =>
      ew_step_shift (c := n + 1) (by omega) (h1 b (n + 1))
    rcases a with _ | a
    · rcases b with _ | b
      · exact ew_step_shift (c := n + 1) (by omega) (h2 n)
      · exact h2 b
    · exact h1 a b

private theorem ew_prod_w (a b c : ℕ) :
    ∏ i ∈ Finset.range (a + b + c), ew_w a b i =
      (∏ i ∈ Finset.range a, (i.factorial : ℝ)) * (∏ j ∈ Finset.range b, (j.factorial : ℝ)) *
        (∏ k ∈ Finset.range c, (k.factorial : ℝ)) * 2 ^ (a * c) := by
  rw [Finset.prod_range_add, Finset.prod_range_add]
  have h1 : ∀ i ∈ Finset.range a, ew_w a b i = (i.factorial : ℝ) := by
    intro i hi
    rw [Finset.mem_range] at hi
    unfold ew_w ew_deg
    rw [if_pos hi, if_neg (by omega), mul_one]
  have h2 : ∀ j ∈ Finset.range b, ew_w a b (a + j) = (j.factorial : ℝ) := by
    intro j hj
    rw [Finset.mem_range] at hj
    unfold ew_w ew_deg
    rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), mul_one,
      Nat.add_sub_cancel_left]
  have h3 : ∀ k ∈ Finset.range c, ew_w a b (a + b + k) = (k.factorial : ℝ) * 2 ^ a := by
    intro k _
    unfold ew_w ew_deg
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  rw [Finset.prod_congr rfl h1, Finset.prod_congr rfl h2, Finset.prod_congr rfl h3,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm a c]
  ring

private theorem ew_sum_lam (a b c : ℕ) :
    ∑ i ∈ Finset.range (a + b + c), ew_lam a b i = b + 2 * c := by
  rw [Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∀ i ∈ Finset.range a, ew_lam a b i = 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    unfold ew_lam
    rw [if_pos hi]
  have h2 : ∀ j ∈ Finset.range b, ew_lam a b (a + j) = 1 := by
    intro j hj
    rw [Finset.mem_range] at hj
    unfold ew_lam
    rw [if_neg (by omega), if_pos (by omega)]
  have h3 : ∀ k ∈ Finset.range c, ew_lam a b (a + b + k) = 2 := by
    intro k _
    unfold ew_lam
    rw [if_neg (by omega), if_neg (by omega)]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_congr rfl h3]
  simp only [Finset.sum_const_zero, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-- Wronskian of the confluent exponential system with exponents `0, 1, 2` of multiplicities
`a, b, c`: `W = (∏_{i<a} i!) (∏_{j<b} j!) (∏_{k<c} k!) 2^{ac} e^{(b + 2c) w}`. -/
theorem realWronskian_realExpSystem2 (a b c : ℕ) (w : ℝ) :
    realWronskian (a + b + c) (realExpSystem2 a b c) w =
      ((∏ i ∈ Finset.range a, i.factorial : ℕ) : ℝ) *
        ((∏ j ∈ Finset.range b, j.factorial : ℕ) : ℝ) *
        ((∏ k ∈ Finset.range c, k.factorial : ℕ) : ℝ) * (2 : ℝ) ^ (a * c) *
        Real.exp (((b + 2 * c : ℕ) : ℝ) * w) := by
  have hsys : realExpSystem2 a b c = fun (s : Fin (a + b + c)) (y : ℝ) =>
      (Polynomial.X ^ ew_deg a b s : Polynomial ℝ).eval y *
        Real.exp ((ew_lam a b s : ℝ) * y) := by
    funext s y
    unfold realExpSystem2 realSystem2 ew_deg ew_lam
    split_ifs <;> simp
  have key := ew_main (a + b + c) a b (fun s => Polynomial.X ^ ew_deg a b s) (fun _ => 1)
    (fun _ => Polynomial.natDegree_X_pow_le _) (fun _ => Polynomial.coeff_X_pow_self _) w
  rw [hsys, key]
  simp only [one_mul]
  rw [Fin.prod_univ_eq_prod_range (ew_w a b), ← Nat.cast_sum,
    Fin.sum_univ_eq_sum_range (ew_lam a b), ew_prod_w, ew_sum_lam]
  push_cast
  ring

/-- Wronskian of the confluent exponential system with exponents `0, 1` of multiplicities
`a, b`: `W = (∏_{i<a} i!) (∏_{j<b} j!) e^{b w}`. -/
theorem realWronskian_realExpSystem1 (a b : ℕ) (w : ℝ) :
    realWronskian (a + b) (realSystem1 a b Real.exp) w =
      ((∏ i ∈ Finset.range a, i.factorial : ℕ) : ℝ) *
        ((∏ j ∈ Finset.range b, j.factorial : ℕ) : ℝ) * Real.exp ((b : ℝ) * w) := by
  have hsys : realSystem1 a b Real.exp = fun (s : Fin (a + b)) (y : ℝ) =>
      (Polynomial.X ^ ew_deg a b s : Polynomial ℝ).eval y *
        Real.exp ((ew_lam a b s : ℝ) * y) := by
    funext s y
    have := s.isLt
    unfold realSystem1 ew_deg ew_lam
    split_ifs <;> first | omega | simp
  have key := ew_main (a + b) a b (fun s => Polynomial.X ^ ew_deg a b s) (fun _ => 1)
    (fun _ => Polynomial.natDegree_X_pow_le _) (fun _ => Polynomial.coeff_X_pow_self _) w
  rw [hsys, key]
  simp only [one_mul]
  have hp := ew_prod_w a b 0
  have hs := ew_sum_lam a b 0
  simp only [add_zero, Finset.range_zero, Finset.prod_empty, mul_zero, pow_zero,
    mul_one] at hp hs
  rw [Fin.prod_univ_eq_prod_range (ew_w a b), ← Nat.cast_sum,
    Fin.sum_univ_eq_sum_range (ew_lam a b), hp, hs]
  push_cast
  ring

/-! ### Determinant tools for the Pólya ECT bound -/

/-- Row-difference reduction: if column `0` is all ones then
`det A = det (A_{r+1, j+1} - A_{r, j+1})_{r, j < n}`. -/
private lemma det_eq_det_rowDiff {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (h1 : ∀ r, A r 0 = 1) :
    A.det = (Matrix.of fun r j : Fin n => A r.succ j.succ - A (Fin.castSucc r) j.succ).det := by
  set B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun r j => Fin.cases (motive := fun _ => ℝ) (A 0 j)
      (fun i => A i.succ j - A (Fin.castSucc i) j) r with hB
  have hAB : A.det = B.det := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1) (fun j => ?_)
      (fun i j => ?_)
    · simp [hB]
    · simp [hB]
  rw [hAB, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have hB0 : ∀ i : Fin n, B i.succ 0 = 0 := by
    intro i
    simp [hB, h1]
  simp only [hB0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul, Fin.succAbove_zero]
  have hB00 : B 0 0 = 1 := by simp [hB, h1]
  rw [hB00, one_mul]
  congr 1

/-- Linearity of the determinant in row `k`. -/
private lemma det_updateRow_eq_sum {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (k : Fin m)
    (v : Fin m → ℝ) :
    (M.updateRow k v).det = ∑ j, v j * (M.updateRow k (Pi.single j 1)).det := by
  rw [Matrix.det_eq_sum_mul_adjugate_row _ k]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.adjugate_apply, Matrix.updateRow_idem, Matrix.updateRow_self]

/-- The determinant is a linear form in row `k`. -/
private lemma exists_det_updateRow_linear {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (k : Fin m) :
    ∃ c : Fin m → ℝ, ∀ v : Fin m → ℝ, (M.updateRow k v).det = ∑ j, v j * c j :=
  ⟨_, det_updateRow_eq_sum M k⟩

/-- Integrating one row of a determinant. -/
private lemma det_updateRow_integral {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (k : Fin m)
    (v : Fin m → ℝ → ℝ) (a b : ℝ)
    (hv : ∀ j, IntervalIntegrable (v j) MeasureTheory.volume a b) :
    (M.updateRow k (fun j => ∫ x in a..b, v j x)).det =
      ∫ x in a..b, (M.updateRow k (fun j => v j x)).det := by
  obtain ⟨c, hc⟩ := exists_det_updateRow_linear M k
  simp_rw [hc]
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hv j).mul_const _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_mul_const]

/-- The row-functional `τ ↦ det (updateRow M k (v · τ))` is continuous where the `v j` are. -/
private lemma continuousOn_det_updateRow {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (k : Fin m)
    (v : Fin m → ℝ → ℝ) {S : Set ℝ} (hv : ∀ j, ContinuousOn (v j) S) :
    ContinuousOn (fun x => (M.updateRow k (fun j => v j x)).det) S := by
  obtain ⟨c, hc⟩ := exists_det_updateRow_linear M k
  simp_rw [hc]
  exact continuousOn_finsetSum _ fun j _ => (hv j).mul continuousOn_const

/-- Multilinear integration inequality: a pointwise determinant inequality on a box of row
intervals integrates to the inequality between the row-integrated determinants. -/
private lemma det_integral_rows_ge {m : ℕ} (α β : Fin m → ℝ) (hαβ : ∀ r, α r ≤ β r)
    (H P : Fin m → ℝ → ℝ)
    (hH : ∀ j r, ContinuousOn (H j) (Set.Icc (α r) (β r)))
    (hP : ∀ j r, ContinuousOn (P j) (Set.Icc (α r) (β r))) (K : ℝ)
    (hbase : ∀ ξ : Fin m → ℝ, (∀ r, ξ r ∈ Set.Icc (α r) (β r)) →
      K * (Matrix.of fun r j => P j (ξ r)).det ≤ (Matrix.of fun r j => H j (ξ r)).det) :
    K * (Matrix.of fun r j => ∫ x in α r..β r, P j x).det ≤
      (Matrix.of fun r j => ∫ x in α r..β r, H j x).det := by
  classical
  let MX : (Fin m → ℝ → ℝ) → ℕ → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ := fun F k ξ =>
    Matrix.of fun r j => if (r : ℕ) < k then ∫ x in α r..β r, F j x else F j (ξ r)
  have e1 : ∀ F k ξ (hk : k < m), MX F (k + 1) ξ =
      (MX F k ξ).updateRow ⟨k, hk⟩ (fun j => ∫ x in α ⟨k, hk⟩..β ⟨k, hk⟩, F j x) := by
    intro F k ξ hk
    ext r j
    by_cases hr : r = ⟨k, hk⟩
    · subst hr
      simp [MX]
    · have hr' : (r : ℕ) ≠ k := fun h => hr (Fin.ext h)
      simp only [MX, Matrix.updateRow_apply, hr, if_false, Matrix.of_apply]
      by_cases h1 : (r : ℕ) < k
      · simp [h1, show (r : ℕ) < k + 1 by omega]
      · simp [h1, show ¬ (r : ℕ) < k + 1 by omega]
  have e2 : ∀ F k ξ (hk : k < m) (τ : ℝ),
      (MX F k ξ).updateRow ⟨k, hk⟩ (fun j => F j τ) = MX F k (Function.update ξ ⟨k, hk⟩ τ) := by
    intro F k ξ hk τ
    ext r j
    by_cases hr : r = ⟨k, hk⟩
    · subst hr
      simp [MX]
    · simp [MX, Matrix.updateRow_apply, hr]
  have key : ∀ k, ∀ ξ : Fin m → ℝ, (∀ r, ξ r ∈ Set.Icc (α r) (β r)) →
      K * (MX P k ξ).det ≤ (MX H k ξ).det := by
    intro k
    induction k with
    | zero =>
      intro ξ hξ
      simpa [MX] using hbase ξ hξ
    | succ k ih =>
      intro ξ hξ
      by_cases hk : k < m
      · rw [e1 P k ξ hk, e1 H k ξ hk, det_updateRow_integral, det_updateRow_integral,
          ← intervalIntegral.integral_const_mul]
        · refine intervalIntegral.integral_mono_on (hαβ _) ?_ ?_ fun τ hτ => ?_
          · refine ContinuousOn.intervalIntegrable ?_
            rw [Set.uIcc_of_le (hαβ _)]
            exact continuousOn_const.mul (continuousOn_det_updateRow _ _ _ fun j => hP j _)
          · refine ContinuousOn.intervalIntegrable ?_
            rw [Set.uIcc_of_le (hαβ _)]
            exact continuousOn_det_updateRow _ _ _ fun j => hH j _
          · rw [e2 P k ξ hk τ, e2 H k ξ hk τ]
            refine ih _ fun r => ?_
            by_cases hr : r = ⟨k, hk⟩
            · subst hr
              simpa using hτ
            · simpa [Function.update_of_ne hr] using hξ r
        · intro j
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le (hαβ _)]
          exact hH j _
        · intro j
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le (hαβ _)]
          exact hP j _
      · have hsame : ∀ F, MX F (k + 1) ξ = MX F k ξ := by
          intro F
          ext r j
          have hr : (r : ℕ) < m := r.isLt
          simp [MX, show (r : ℕ) < k + 1 by omega, show (r : ℕ) < k by omega]
        rw [hsame, hsame]
        exact ih ξ hξ
  have := key m α fun r => ⟨le_rfl, hαβ r⟩
  simpa [MX] using this

/-! ### Wronskian reduction and Pólya weights -/

/-- The empty Wronskian is `1`. -/
@[simp] theorem realWronskian_zero (φ : Fin 0 → ℝ → ℝ) (x : ℝ) : realWronskian 0 φ x = 1 := by
  simp [realWronskian]

/-- The `1 × 1` Wronskian is the function value. -/
@[simp] theorem realWronskian_one (φ : Fin 1 → ℝ → ℝ) (x : ℝ) : realWronskian 1 φ x = φ 0 x := by
  simp [realWronskian]

private lemma natCast_le_infty (k : ℕ) : ((k : ℕ) : WithTop ℕ∞) ≤ ∞ := by
  exact_mod_cast le_top

/-- One-step Wronskian reduction: on an open set where `F 0 ≠ 0`,
`W(F_0, …, F_k) = F_0^{k+1} · W((F_1/F_0)', …, (F_k/F_0)')`. -/
theorem realWronskian_succ_eq_pow_mul {k : ℕ} (F : Fin (k + 1) → ℝ → ℝ) {V : Set ℝ}
    (hV : IsOpen V) (hF : ∀ s, ContDiffOn ℝ ∞ (F s) V) (hF0 : ∀ y ∈ V, F 0 y ≠ 0) {x : ℝ}
    (hx : x ∈ V) :
    realWronskian (k + 1) F x =
      F 0 x ^ (k + 1) * realWronskian k (fun j => deriv (fun y => F j.succ y / F 0 y)) x := by
  have hnhds : V ∈ nhds x := hV.mem_nhds hx
  have hq : ∀ s, ContDiffOn ℝ ∞ (fun y => F s y / F 0 y) V := fun s => (hF s).div (hF 0) hF0
  let G : Fin (k + 1) → ℝ → ℝ :=
    Fin.cons (fun _ : ℝ => (1 : ℝ)) (fun j : Fin k => fun y => F j.succ y / F 0 y)
  calc realWronskian (k + 1) F x
      = realWronskian (k + 1) (fun s y => F 0 y * (F s y / F 0 y)) x := by
        refine realWronskian_congr fun s => ?_
        filter_upwards [hnhds] with y hy
        rw [mul_div_cancel₀ _ (hF0 y hy)]
    _ = F 0 x ^ (k + 1) * realWronskian (k + 1) (fun s y => F s y / F 0 y) x :=
        realWronskian_mul_left _ _ (((hF 0).contDiffAt hnhds).of_le (natCast_le_infty _))
          (fun s => ((hq s).contDiffAt hnhds).of_le (natCast_le_infty _))
    _ = F 0 x ^ (k + 1) * realWronskian (k + 1) G x := by
        congr 1
        refine realWronskian_congr fun s => ?_
        refine Fin.cases ?_ (fun j => ?_) s
        · filter_upwards [hnhds] with y hy
          simp [G, div_self (hF0 y hy)]
        · simp [G]
    _ = F 0 x ^ (k + 1) * realWronskian k (fun j => deriv (fun y => F j.succ y / F 0 y)) x := by
        rw [realWronskian_cons_const G 1 (by simp [G]), one_mul]
        simp [G]

/-- Prefix Wronskians `W_k(φ) = W(φ_0, …, φ_{k-1})` (so `W_0 = 1`; set to `0` for `k > n`). -/
noncomputable def prefixWronskian (n : ℕ) (φ : Fin n → ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if hk : k ≤ n then realWronskian k (fun i => φ (Fin.castLE hk i)) x else 0

/-- Pólya weights (0-indexed): `polyaWeight 0 = W_1`, `polyaWeight 1 = W_2 / W_1^2`, and
`polyaWeight k = W_{k+1} W_{k-1} / W_k^2` (with `W_0 = 1`). -/
noncomputable def polyaWeight (n : ℕ) (φ : Fin n → ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  prefixWronskian n φ (k + 1) x * prefixWronskian n φ (k - 1) x / prefixWronskian n φ k x ^ 2

@[simp] theorem prefixWronskian_zero (n : ℕ) (φ : Fin n → ℝ → ℝ) (x : ℝ) :
    prefixWronskian n φ 0 x = 1 := by
  simp [prefixWronskian]

theorem prefixWronskian_one (n : ℕ) (φ : Fin (n + 1) → ℝ → ℝ) (x : ℝ) :
    prefixWronskian (n + 1) φ 1 x = φ 0 x := by
  simp only [prefixWronskian, dif_pos (show 1 ≤ n + 1 by omega), realWronskian_one]
  rfl

theorem polyaWeight_zero (n : ℕ) (φ : Fin n → ℝ → ℝ) (x : ℝ) :
    polyaWeight n φ 0 x = prefixWronskian n φ 1 x := by
  simp [polyaWeight]

/-- Prefix version of the Wronskian reduction. -/
private lemma prefixWronskian_succ_eq {n : ℕ} (φ : Fin (n + 1) → ℝ → ℝ) {V : Set ℝ}
    (hV : IsOpen V) (hφ : ∀ s, ContDiffOn ℝ ∞ (φ s) V) (hφ0 : ∀ y ∈ V, φ 0 y ≠ 0) {k : ℕ}
    (hk : k ≤ n) {x : ℝ} (hx : x ∈ V) :
    prefixWronskian (n + 1) φ (k + 1) x =
      φ 0 x ^ (k + 1) * prefixWronskian n (fun j => deriv (fun y => φ j.succ y / φ 0 y)) k x := by
  have hk1 : k + 1 ≤ n + 1 := by omega
  have h0 : Fin.castLE hk1 (0 : Fin (k + 1)) = 0 := Fin.ext (by simp)
  have hs : ∀ j : Fin k, Fin.castLE hk1 j.succ = (Fin.castLE hk j).succ :=
    fun j => Fin.ext (by simp)
  simp only [prefixWronskian, dif_pos hk1, dif_pos hk]
  rw [realWronskian_succ_eq_pow_mul (fun i => φ (Fin.castLE hk1 i)) hV (fun s => hφ _)
    (by simpa [h0] using hφ0) hx]
  simp only [h0, hs]

/-! ### Quantitative Pólya ECT lower bound (Lemma 2.5) -/

/-- `det (t_r^s / s!) = V(t) / ∏ s!`. -/
private lemma det_pow_div_factorial {n : ℕ} (t : Fin n → ℝ) :
    (Matrix.of fun r s : Fin n => t r ^ (s : ℕ) / ((s : ℕ).factorial : ℝ)).det =
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (t j - t i)) /
        ∏ k : Fin n, ((k : ℕ).factorial : ℝ) := by
  have h : (Matrix.of fun r s : Fin n => t r ^ (s : ℕ) / ((s : ℕ).factorial : ℝ)) =
      Matrix.of fun r s : Fin n => ((s : ℕ).factorial : ℝ)⁻¹ * Matrix.vandermonde t r s := by
    ext r s
    simp [Matrix.vandermonde_apply, div_eq_inv_mul]
  rw [h, Matrix.det_mul_row, Matrix.det_vandermonde, Finset.prod_inv_distrib, div_eq_inv_mul]
  simp [Finset.filter_lt_eq_Ioi]

private lemma prod_sub_nonneg_of_monotone {n : ℕ} {t : Fin n → ℝ} (ht : Monotone t) :
    0 ≤ ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (t j - t i) :=
  Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ hj =>
    sub_nonneg.mpr (ht (Finset.mem_filter.mp hj).2.le)

private lemma det_pow_div_factorial_nonneg {n : ℕ} {t : Fin n → ℝ} (ht : Monotone t) :
    0 ≤ (Matrix.of fun r s : Fin n => t r ^ (s : ℕ) / ((s : ℕ).factorial : ℝ)).det := by
  rw [det_pow_div_factorial]
  exact div_nonneg (prod_sub_nonneg_of_monotone ht)
    (Finset.prod_nonneg fun k _ => by positivity)

/-- Row-difference form of `det (t_r^s / s!)` as row integrals of `ξ^j / j!`. -/
private lemma det_pow_div_factorial_eq_integral {n : ℕ} (t : Fin (n + 1) → ℝ) :
    (Matrix.of fun r s : Fin (n + 1) => t r ^ (s : ℕ) / ((s : ℕ).factorial : ℝ)).det =
      (Matrix.of fun r j : Fin n =>
        ∫ x in t (Fin.castSucc r)..t r.succ, x ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)).det := by
  rw [det_eq_det_rowDiff _ (fun r => by simp)]
  congr 1
  ext r j
  simp only [Matrix.of_apply, Fin.val_succ, intervalIntegral.integral_div, integral_pow,
    Nat.factorial_succ, Nat.cast_mul]
  have : ((j : ℕ).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

private theorem polya_aux (n : ℕ) : ∀ (φ : Fin n → ℝ → ℝ) (U : Set ℝ) (ua ub : ℝ)
    (w_min : Fin n → ℝ),
    IsOpen U → Set.Icc ua ub ⊆ U → (∀ s, ContDiffOn ℝ ∞ (φ s) U) →
    (∀ k ≤ n, ∀ x ∈ Set.Icc ua ub, 0 < prefixWronskian n φ k x) →
    (∀ k, 0 ≤ w_min k) →
    (∀ k : Fin n, ∀ x ∈ Set.Icc ua ub, w_min k ≤ polyaWeight n φ k x) →
    ∀ ts : Fin n → ℝ, Monotone ts → (∀ r, ts r ∈ Set.Icc ua ub) →
    (∏ k : Fin n, w_min k ^ (n - (k : ℕ))) *
        (Matrix.of fun r s : Fin n => ts r ^ (s : ℕ) / ((s : ℕ).factorial : ℝ)).det ≤
      (Matrix.of fun r s : Fin n => φ s (ts r)).det := by
  induction n with
  | zero =>
    intro φ U ua ub w_min _ _ _ _ _ _ ts _ _
    simp [Matrix.det_isEmpty]
  | succ n ih =>
    intro φ U ua ub w_min hU hIcc hφ hW hw0 hwmin ts hts htsI
    have hg_pos : ∀ x ∈ Set.Icc ua ub, 0 < φ 0 x := by
      intro x hx
      have := hW 1 (by omega) x hx
      rwa [prefixWronskian_one] at this
    set U' := U ∩ φ 0 ⁻¹' {0}ᶜ with hU'_def
    have hU' : IsOpen U' :=
      (hφ 0).continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
    have hIccU' : Set.Icc ua ub ⊆ U' := fun x hx => ⟨hIcc hx, (hg_pos x hx).ne'⟩
    have hgU' : ∀ y ∈ U', φ 0 y ≠ 0 := fun y hy => hy.2
    have hφU' : ∀ s, ContDiffOn ℝ ∞ (φ s) U' := fun s => (hφ s).mono Set.inter_subset_left
    set h : Fin n → ℝ → ℝ := fun j => deriv (fun y => φ j.succ y / φ 0 y) with hh_def
    have hq : ∀ j : Fin n, ContDiffOn ℝ ∞ (fun y => φ j.succ y / φ 0 y) U' :=
      fun j => (hφU' j.succ).div (hφU' 0) hgU'
    have hhU' : ∀ j, ContDiffOn ℝ ∞ (h j) U' := fun j =>
      ((contDiffOn_infty_iff_deriv_of_isOpen hU').mp (hq j)).2
    have hWR : ∀ k ≤ n, ∀ x ∈ U',
        prefixWronskian (n + 1) φ (k + 1) x = φ 0 x ^ (k + 1) * prefixWronskian n h k x :=
      fun k hk x hx => prefixWronskian_succ_eq φ hU' hφU' hgU' hk hx
    have hWh : ∀ k ≤ n, ∀ x ∈ Set.Icc ua ub, 0 < prefixWronskian n h k x := by
      intro k hk x hx
      have h1 := hW (k + 1) (by omega) x hx
      rw [hWR k hk x (hIccU' hx)] at h1
      exact pos_of_mul_pos_right h1 (pow_pos (hg_pos x hx) _).le
    have hpw : ∀ k : Fin n, ∀ x ∈ Set.Icc ua ub,
        polyaWeight n h k x = polyaWeight (n + 1) φ ((k : ℕ) + 1) x := by
      intro k x hx
      have hg := (hg_pos x hx).ne'
      have hk := k.isLt
      have e1 := hWR (k + 1) (by omega) x (hIccU' hx)
      have e2 := hWR k (by omega) x (hIccU' hx)
      have hP : prefixWronskian n h k x ≠ 0 := (hWh k (by omega) x hx).ne'
      unfold polyaWeight
      rw [show (k : ℕ) + 1 + 1 = (k : ℕ) + 1 + 1 from rfl, e1, Nat.add_sub_cancel, e2]
      rcases Nat.eq_zero_or_pos (k : ℕ) with hk0 | hk0
      · rw [hk0]
        simp only [Nat.zero_sub, prefixWronskian_zero]
        rw [hk0] at hP
        field_simp
        ring
      · obtain ⟨k', hk'⟩ : ∃ k', (k : ℕ) = k' + 1 := ⟨(k : ℕ) - 1, by omega⟩
        rw [hk', Nat.add_sub_cancel, hWR k' (by omega) x (hIccU' hx)]
        rw [hk'] at hP
        have hP' : prefixWronskian n h k' x ≠ 0 := (hWh k' (by omega) x hx).ne'
        field_simp
        ring
    have hIH := ih h U' ua ub (fun k => w_min k.succ) hU' hIccU' hhU' hWh (fun k => hw0 _)
      (fun k x hx => by rw [hpw k x hx]; exact hwmin k.succ x hx)
    -- evaluation determinant
    have hgt : ∀ r, 0 < φ 0 (ts r) := fun r => hg_pos _ (htsI r)
    have hsub : ∀ r : Fin n, Set.uIcc (ts (Fin.castSucc r)) (ts r.succ) ⊆ Set.Icc ua ub := by
      intro r
      rw [Set.uIcc_of_le (hts (Fin.castSucc_le_succ r))]
      exact Set.Icc_subset_Icc (htsI _).1 (htsI _).2
    have e7a : (Matrix.of fun r s : Fin (n + 1) => φ s (ts r)).det =
        (∏ r, φ 0 (ts r)) *
          (Matrix.of fun r s : Fin (n + 1) => φ s (ts r) / φ 0 (ts r)).det := by
      rw [← Matrix.det_mul_column]
      congr 1
      ext r s
      simp [mul_div_cancel₀ _ (hgt r).ne']
    have e7b : (Matrix.of fun r s : Fin (n + 1) => φ s (ts r) / φ 0 (ts r)).det =
        (Matrix.of fun r j : Fin n => ∫ x in ts (Fin.castSucc r)..ts r.succ, h j x).det := by
      rw [det_eq_det_rowDiff _ (fun r => by simp [div_self (hgt r).ne'])]
      congr 1
      ext r j
      simp only [Matrix.of_apply]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => φ j.succ y / φ 0 y)]
      · intro x hx
        have hxU : x ∈ U' := hIccU' (hsub r hx)
        exact (((hq j).differentiableOn (by simp) x hxU).differentiableAt
          (hU'.mem_nhds hxU)).hasDerivAt
      · exact ContinuousOn.intervalIntegrable
          ((hhU' j).continuousOn.mono ((hsub r).trans hIccU'))
    have hMI := det_integral_rows_ge (fun r : Fin n => ts (Fin.castSucc r)) (fun r => ts r.succ)
      (fun r => hts (Fin.castSucc_le_succ r)) h
      (fun j x => x ^ (j : ℕ) / ((j : ℕ).factorial : ℝ))
      (fun j r => (hhU' j).continuousOn.mono (by
        rw [← Set.uIcc_of_le (hts (Fin.castSucc_le_succ r))]
        exact (hsub r).trans hIccU'))
      (fun j r => by fun_prop)
      (∏ k : Fin n, w_min k.succ ^ (n - (k : ℕ)))
      (fun ξ hξ => hIH ξ (by
          intro r r' hrr'
          rcases eq_or_lt_of_le hrr' with h' | h'
          · rw [h']
          · exact (hξ r).2.trans ((hts (Fin.le_def.mpr (by simp; omega))).trans (hξ r').1))
        (fun r => ⟨(htsI _).1.trans (hξ r).1, (hξ r).2.trans (htsI _).2⟩))
    rw [← det_pow_div_factorial_eq_integral] at hMI
    have hQ := det_pow_div_factorial_nonneg hts
    have hK' : 0 ≤ ∏ k : Fin n, w_min k.succ ^ (n - (k : ℕ)) :=
      Finset.prod_nonneg fun k _ => pow_nonneg (hw0 _) _
    have hD : 0 ≤ (Matrix.of fun r j : Fin n => ∫ x in ts (Fin.castSucc r)..ts r.succ, h j x).det :=
      (mul_nonneg hK' hQ).trans hMI
    have hgprod : w_min 0 ^ (n + 1) ≤ ∏ r, φ 0 (ts r) := by
      have : ∏ _r : Fin (n + 1), w_min 0 = w_min 0 ^ (n + 1) := by simp
      rw [← this]
      refine Finset.prod_le_prod (fun _ _ => hw0 0) fun r _ => ?_
      have := hwmin 0 (ts r) (htsI r)
      rwa [Fin.val_zero, polyaWeight_zero, prefixWronskian_one] at this
    rw [e7a, e7b, Fin.prod_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.add_sub_add_right]
    calc w_min 0 ^ (n + 1) * (∏ k : Fin n, w_min k.succ ^ (n - (k : ℕ))) *
          (Matrix.of fun r s : Fin (n + 1) => ts r ^ (s : ℕ) / ((s : ℕ).factorial : ℝ)).det
        = w_min 0 ^ (n + 1) * ((∏ k : Fin n, w_min k.succ ^ (n - (k : ℕ))) *
          (Matrix.of fun r s : Fin (n + 1) => ts r ^ (s : ℕ) / ((s : ℕ).factorial : ℝ)).det) :=
          by ring
      _ ≤ (∏ r, φ 0 (ts r)) * ((∏ k : Fin n, w_min k.succ ^ (n - (k : ℕ))) *
          (Matrix.of fun r s : Fin (n + 1) => ts r ^ (s : ℕ) / ((s : ℕ).factorial : ℝ)).det) :=
          mul_le_mul_of_nonneg_right hgprod (mul_nonneg hK' hQ)
      _ ≤ _ := mul_le_mul_of_nonneg_left hMI (Finset.prod_nonneg fun r _ => (hgt r).le)

/-- **Quantitative Pólya ECT box-integral lower bound (Lemma 2.5).** Let `φ_0, …, φ_{n-1}` be
smooth on an open set `U ⊇ [ua, ub]` with all leading principal Wronskians
`W_k = W(φ_0, …, φ_{k-1})` (`1 ≤ k ≤ n`) positive on `[ua, ub]`, and let `0 ≤ w_min k` bound the
Pólya weights `polyaWeight n φ k` from below on `[ua, ub]`. Then for every monotone tuple
`ts` in `[ua, ub]`:
`det (φ_s (t_r)) ≥ (∏_k w_min k ^ (n - k)) · V(ts) / ∏_k k!`. -/
theorem det_eval_ge_of_polya_ect {n : ℕ} (φ : Fin n → ℝ → ℝ) {U : Set ℝ} (hU : IsOpen U)
    {ua ub : ℝ} (hIcc : Set.Icc ua ub ⊆ U) (hφ : ∀ s, ContDiffOn ℝ ∞ (φ s) U)
    (hW : ∀ (k : ℕ) (hk : k ≤ n), 1 ≤ k → ∀ x ∈ Set.Icc ua ub,
      0 < realWronskian k (fun i : Fin k => φ (Fin.castLE hk i)) x)
    (w_min : Fin n → ℝ) (hw0 : ∀ k, 0 ≤ w_min k)
    (hwmin : ∀ k : Fin n, ∀ x ∈ Set.Icc ua ub, w_min k ≤ polyaWeight n φ k x)
    (ts : Fin n → ℝ) (hts : Monotone ts) (htsI : ∀ r, ts r ∈ Set.Icc ua ub) :
    (∏ k : Fin n, w_min k ^ (n - (k : ℕ))) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (ts j - ts i)) /
          (∏ k : Fin n, ((k : ℕ).factorial : ℝ)) ≤
      Matrix.det (Matrix.of fun r s : Fin n => φ s (ts r)) := by
  have h := polya_aux n φ U ua ub w_min hU hIcc hφ (fun k hk x hx => ?_) hw0 hwmin ts hts htsI
  · rwa [det_pow_div_factorial, ← mul_div_assoc] at h
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    · simpa [prefixWronskian, hk] using hW k hk hk0 x hx

/-! ### Prefixes of the model systems -/

/-- The first `k` functions of the shape-`(a, b, c)` system `realSystem2 a b c G1 G2` form the
shape-`(min k a, min (k - a) b, k - a - b)` system. -/
theorem prefixWronskian_realSystem2 (a b c : ℕ) (G1 G2 : ℝ → ℝ) {k : ℕ} (hk : k ≤ a + b + c)
    (x : ℝ) :
    prefixWronskian (a + b + c) (realSystem2 a b c G1 G2) k x =
      realWronskian (min k a + min (k - a) b + (k - a - b))
        (realSystem2 (min k a) (min (k - a) b) (k - a - b) G1 G2) x := by
  have hk' : k = min k a + min (k - a) b + (k - a - b) := by omega
  rw [prefixWronskian, dif_pos hk, ← realWronskian_cast hk']
  congr 1
  funext i y
  have hi := i.isLt
  simp only [realSystem2, Fin.val_castLE, Fin.val_cast]
  split_ifs <;> first | rfl | omega | (congr 2; omega)

/-- Prefixes of the confluent exponential system (combine with
`realWronskian_realExpSystem2` for the closed form of every leading principal Wronskian). -/
theorem prefixWronskian_realExpSystem2 (a b c : ℕ) {k : ℕ} (hk : k ≤ a + b + c) (x : ℝ) :
    prefixWronskian (a + b + c) (realExpSystem2 a b c) k x =
      realWronskian (min k a + min (k - a) b + (k - a - b))
        (realExpSystem2 (min k a) (min (k - a) b) (k - a - b)) x :=
  prefixWronskian_realSystem2 a b c _ _ hk x

/-! ### Noisy Cramer rule -/

/-- Entrywise bound on the adjugate: `|adj(M) j i| ≤ m! · M_max ^ m` for `M` of size `m + 1`. -/
private theorem br_abs_adjugate_le {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    {M_max : ℝ} (hM : ∀ i j, |M i j| ≤ M_max) (j i : Fin (m + 1)) :
    |M.adjugate j i| ≤ (m.factorial : ℝ) * M_max ^ m := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul]
  have h := Matrix.det_le (abv := AbsoluteValue.abs) (x := M_max)
    (A := M.submatrix i.succAbove j.succAbove) fun a b => hM _ _
  simpa [Fintype.card_fin, nsmul_eq_mul] using h

/-- Cramer-type bound: if all entries of `M` are bounded by `M_max` and all entries of `M c`
are bounded by `δ`, then `|c j0| · |det M| ≤ n · (n - 1)! · M_max ^ (n - 1) · δ`.
(The hypothesis `0 ≤ δ` is redundant, as it follows from `hc`; it is kept for compatibility.) -/
theorem cramer_mul_det_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) {δ M_max : ℝ}
    (hM_max : 0 ≤ M_max) (_hδ : 0 ≤ δ) (hM : ∀ i j, |M i j| ≤ M_max)
    (hc : ∀ i, |∑ j, M i j * c j| ≤ δ) (j0 : Fin n) :
    |c j0| * |M.det| ≤ (n : ℝ) * ((n - 1).factorial : ℝ) * M_max ^ (n - 1) * δ := by
  cases n with
  | zero => exact j0.elim0
  | succ m =>
    have key : M.det * c j0 = ∑ i, M.adjugate j0 i * ∑ j, M i j * c j := by
      have h := congrFun (congrArg (fun A => A *ᵥ c) (Matrix.adjugate_mul M)) j0
      simp only [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
        smul_eq_mul] at h
      rw [← h]
      simp [Matrix.mulVec, dotProduct]
    calc |c j0| * |M.det| = |∑ i, M.adjugate j0 i * ∑ j, M i j * c j| := by
          rw [← key, abs_mul, mul_comm]
      _ ≤ ∑ i, |M.adjugate j0 i * ∑ j, M i j * c j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (m + 1), (m.factorial : ℝ) * M_max ^ m * δ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul (br_abs_adjugate_le M hM j0 i) (hc i) (abs_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hM_max _))
      _ = ((m + 1 : ℕ) : ℝ) * ((m + 1 - 1).factorial : ℝ) * M_max ^ (m + 1 - 1) * δ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.add_sub_cancel]
          push_cast
          ring

end SingmastersConjecture.Outer.SqrtLogBound
