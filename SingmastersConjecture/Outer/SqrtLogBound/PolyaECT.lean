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

/-! # Real Wronskians, confluent exponential Wronskians, and the quantitative Pólya ECT bound -/

@[expose] public section

open scoped ContDiff
open Matrix Finset Polynomial
open Real (exp)
open Set (Icc uIcc uIcc_of_le Icc_subset_Icc inter_subset_left)

namespace SingmastersConjecture.Outer.SqrtLogBound

/-- The real Wronskian `W(φ_0, …, φ_{n-1})(x) = det (φ_s^{(r)}(x))_{r,s}`. -/
noncomputable def realWronskian (n : ℕ) (φ : Fin n → ℝ → ℝ) (x : ℝ) : ℝ :=
  Matrix.det (Matrix.of fun r s : Fin n => iteratedDeriv (r : ℕ) (φ s) x)
/-- The real system `{1, …, w^(a-1), G1, …, w^(b-1) G1, G2, …, w^(c-1) G2}`. -/
noncomputable def realSystem2 (a b c : ℕ) (G1 G2 : ℝ → ℝ) (s : Fin (a + b + c)) (x : ℝ) : ℝ :=
  if (s : ℕ) < a then x ^ (s : ℕ) else if (s : ℕ) < a + b then x ^ ((s : ℕ) - a) * G1 x
  else x ^ ((s : ℕ) - (a + b)) * G2 x
/-- The real system `{1, …, w^(a-1), G1, …, w^(b-1) G1}`. -/
noncomputable def realSystem1 (a b : ℕ) (G1 : ℝ → ℝ) (s : Fin (a + b)) (x : ℝ) : ℝ :=
  if (s : ℕ) < a then x ^ (s : ℕ) else x ^ ((s : ℕ) - a) * G1 x
/-- The confluent exponential system `{1, …, w^(a-1), e^w, …, w^(b-1) e^w, e^{2w}, …}`. -/
noncomputable def realExpSystem2 (a b c : ℕ) : Fin (a + b + c) → ℝ → ℝ :=
  realSystem2 a b c Real.exp (fun w => Real.exp (2 * w))

/-- `realSystem2` in `Fin.addCases` form (the shape of `hpSystem2`). -/
theorem realSystem2_eq_addCases (a b c : ℕ) (G1 G2 : ℝ → ℝ) :
    realSystem2 a b c G1 G2 = Fin.addCases
      (Fin.addCases (fun i x => x ^ (i : ℕ)) (fun j x => x ^ (j : ℕ) * G1 x))
      (fun k x => x ^ (k : ℕ) * G2 x) := by
  funext s x; induction s using Fin.addCases with
  | left st => induction st using Fin.addCases with
    | left i => simp [realSystem2, i.isLt]
    | right j => simp [realSystem2, j.isLt, show ¬ a + (j : ℕ) < a by omega]
  | right k =>
    simp [realSystem2, show ¬ a + b + (k : ℕ) < a by omega, show ¬ a + b + (k : ℕ) < a + b by omega]
/-- `realSystem1` in `Fin.addCases` form (the shape of `hpSystem1`). -/
theorem realSystem1_eq_addCases (a b : ℕ) (G1 : ℝ → ℝ) :
    realSystem1 a b G1 =
      Fin.addCases (fun i x => x ^ (i : ℕ)) (fun j x => x ^ (j : ℕ) * G1 x) := by
  funext s x; induction s using Fin.addCases with
  | left i => simp [realSystem1, i.isLt]
  | right j => simp [realSystem1, show ¬ a + (j : ℕ) < a by omega]

/-! ### Real Wronskian calculus & complex-to-real bridge -/

private lemma realWronskian_congr {n : ℕ} {φ ψ : Fin n → ℝ → ℝ} {x : ℝ}
    (h : ∀ s, φ s =ᶠ[nhds x] ψ s) : realWronskian n φ x = realWronskian n ψ x := by
  unfold realWronskian; congr 1; ext r s; exact (h s).iteratedDeriv_eq r
/-- Constant column scaling: `W(c_0 φ_0, …) = (∏ c_s) W(φ)`. -/
theorem realWronskian_smul_cols {n : ℕ} (c : Fin n → ℝ) (φ : Fin n → ℝ → ℝ) (x : ℝ) :
    realWronskian n (fun s y => c s * φ s y) x = (∏ s, c s) * realWronskian n φ x := by
  rw [realWronskian, realWronskian, ← det_mul_row]; congr 1; ext r s; simp
private lemma realWronskian_cons_const {n : ℕ} (φ : Fin (n + 1) → ℝ → ℝ) (c : ℝ)
    (hc : φ 0 = fun _ => c) (x : ℝ) :
    realWronskian (n + 1) φ x = c * realWronskian n (fun s => deriv (φ s.succ)) x := by
  rw [realWronskian, det_succ_column_zero, Fin.sum_univ_succ]
  simp only [of_apply, hc, iteratedDeriv_const, Fin.val_succ, Nat.succ_ne_zero, if_false, mul_zero,
    zero_mul, sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
  congr 2; ext r s; simp [iteratedDeriv_succ']
private lemma realWronskian_mul_left {n : ℕ} (g : ℝ → ℝ) (φ : Fin n → ℝ → ℝ) {x : ℝ}
    (hg : ContDiffAt ℝ n g x) (hφ : ∀ s, ContDiffAt ℝ n (φ s) x) :
    realWronskian n (fun s y => g y * φ s y) x = g x ^ n * realWronskian n φ x := by
  unfold realWronskian; let L : Matrix (Fin n) (Fin n) ℝ :=
    of fun r q => (r.1.choose q : ℝ) * iteratedDeriv (r.1 - q) g x
  rw [show (of fun r s : Fin n => iteratedDeriv r.1 (fun y => g y * φ s y) x) =
      L * of fun r s : Fin n => iteratedDeriv r.1 (φ s) x by
    ext r s; have hr : (r.1 : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast r.2.le
    rw [mul_apply, of_apply,
      show (fun y => g y * φ s y) = fun y => φ s y * g y from funext fun _ => mul_comm _ _,
      iteratedDeriv_fun_mul ((hφ s).of_le hr) (hg.of_le hr)]
    simp only [of_apply, L]; rw [Fin.sum_univ_eq_sum_range (fun q => (r.1.choose q : ℝ) *
      iteratedDeriv (r.1 - q) g x * iteratedDeriv q (φ s) x) n,
      ← sum_subset (range_mono (show r.1 + 1 ≤ n by omega)) fun i _ hi => by
        rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hi; omega)]; simp]
    exact sum_congr rfl fun _ _ => by ring, det_mul, det_of_isLowerTriangular L fun _ _ hij => by
      simp [L, Nat.choose_eq_zero_of_lt (Fin.lt_def.mp (by simpa using hij))]]
  simp [L]
/-- Reindexing a Wronskian along `Fin.cast`. -/
theorem realWronskian_cast {m n : ℕ} (h : m = n) (φ : Fin n → ℝ → ℝ) (x : ℝ) :
    realWronskian m (fun i => φ (Fin.cast h i)) x = realWronskian n φ x := by subst h; rfl
/-- Affine change of variables: `W(φ_s(λ u + u₀))(x) = λ^(n(n-1)/2) W(φ)(λ x + u₀)`. -/
theorem realWronskian_comp_affine (n : ℕ) (φ : Fin n → ℝ → ℝ) (lam u0 x : ℝ) :
    realWronskian n (fun s u => φ s (lam * u + u0)) x =
      lam ^ (n * (n - 1) / 2) * realWronskian n φ (lam * x + u0) := by
  have hiter : ∀ (f : ℝ → ℝ) (r : ℕ), iteratedDeriv r (fun u => f (lam * u + u0)) =
      fun y => lam ^ r * iteratedDeriv r f (lam * y + u0) := fun f r => by
    induction r with | zero => simp | succ r ih =>
      rw [iteratedDeriv_succ, ih, deriv_const_mul_field', iteratedDeriv_succ]; funext y
      rw [show deriv (fun z => iteratedDeriv r f (lam * z + u0)) y =
        lam * deriv (iteratedDeriv r f) (lam * y + u0) by
          simpa [deriv_comp_add_const] using
            deriv_comp_mul_left lam (fun z => iteratedDeriv r f (z + u0)) y, pow_succ]; ring
  unfold realWronskian; rw [← sum_range_id, ← Fin.sum_univ_eq_sum_range, ← prod_pow_eq_pow_sum,
    ← det_mul_column]; congr 1; ext r s; simp [hiter]

/-- The bridge at the origin: `det (F_s^{(r)}(0)) = W((F_s)|_ℝ)(0)` (as complex numbers). -/
theorem det_iteratedDeriv_zero_eq_realWronskian {n : ℕ} (F : Fin n → ℂ → ℂ) {U : Set ℂ}
    (hU : IsOpen U) (hF : ∀ s, DifferentiableOn ℂ (F s) U)
    (hreal : ∀ s (x : ℝ), (x : ℂ) ∈ U → (F s x).im = 0) (h0 : (0 : ℂ) ∈ U) :
    Matrix.det (Matrix.of fun r s : Fin n => iteratedDeriv (r : ℕ) (F s) 0) =
      ((realWronskian n (fun s x => (F s x).re) 0 : ℝ) : ℂ) := by
  have hiter : ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f U → (∀ x : ℝ, (x : ℂ) ∈ U → (f x).im = 0) →
      ∀ (k : ℕ) {x : ℝ}, (x : ℂ) ∈ U →
        iteratedDeriv k f (x : ℂ) = ((iteratedDeriv k (fun t : ℝ => (f t).re) x : ℝ) : ℂ) :=
    fun {f} hf hrf k => by
      have hdiff : ∀ j, DifferentiableOn ℂ (iteratedDeriv j f) U := fun j => by
        induction j with | zero => simpa | succ _ ih => simpa [iteratedDeriv_succ] using ih.deriv hU
      induction k with
      | zero => intro x hx; exact Complex.ext (by simp) (by simp [hrf x hx])
      | succ k ih =>
        intro x hx; rw [iteratedDeriv_succ, iteratedDeriv_succ]
        have hgd := ((hdiff k).differentiableAt (hU.mem_nhds hx)).hasDerivAt
        have hev : (fun t : ℝ => iteratedDeriv k f t) =ᶠ[nhds x]
            fun t => ((iteratedDeriv k (fun u : ℝ => (f u).re) t : ℝ) : ℂ) :=
          Filter.eventually_of_mem ((hU.preimage Complex.continuous_ofReal).mem_nhds hx) fun _ => ih
        have h2 : HasDerivAt (iteratedDeriv k (fun u : ℝ => (f u).re))
            (deriv (iteratedDeriv k f) x).re x := hgd.real_of_complex.congr_of_eventuallyEq <| by
          filter_upwards [hev] with t ht; rw [ht, Complex.ofReal_re]
        rw [h2.deriv]; exact (hgd.comp_ofReal.congr_of_eventuallyEq hev.symm).unique h2.ofReal_comp
  rw [realWronskian, ← Complex.ofRealHom_eq_coe, RingHom.map_det]; congr 1; ext r s
  simpa using hiter (hF s) (hreal s) r (x := 0) (by simpa using h0)
/-- The real part of the restriction to `ℝ` of a holomorphic function is smooth. -/
theorem contDiffOn_re_comp_ofReal {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℝ ∞ (fun x : ℝ => (f x).re) {x : ℝ | (x : ℂ) ∈ U} :=
  Complex.reCLM.contDiff.comp_contDiffOn <|
    ((hf.contDiffOn hU).restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff.contDiffOn fun _ h => h

/-! ### Wronskians of the confluent exponential systems -/

private def ew_lam (a b v : ℕ) : ℕ := if v < a then 0 else if v < a + b then 1 else 2
private def ew_deg (a b v : ℕ) : ℕ := if v < a then v else if v < a + b then v - a else v - (a + b)
private noncomputable def ew_w (a b v : ℕ) : ℝ :=
  ((ew_deg a b v).factorial : ℝ) * (if a + b ≤ v then 2 ^ a else 1)
private def ew_Stmt (n a b : ℕ) : Prop :=
  ∀ (P : Fin n → Polynomial ℝ) (α : Fin n → ℝ), (∀ s, (P s).natDegree ≤ ew_deg a b s) →
    (∀ s, (P s).coeff (ew_deg a b s) = α s) → ∀ x : ℝ,
      realWronskian n (fun s y => (P s).eval y * exp ((ew_lam a b s : ℝ) * y)) x =
        (∏ s : Fin n, α s * ew_w a b s) * exp ((∑ s : Fin n, (ew_lam a b s : ℝ)) * x)

private lemma ew_step_cons {n a b : ℕ} (ih : ew_Stmt n a b) : ew_Stmt (n + 1) (a + 1) b :=
    fun P α hdeg hcoeff x => by
  have hlam_s v : ew_lam (a + 1) b (v + 1) = ew_lam a b v := by unfold ew_lam; split_ifs <;> omega
  have hP0 : P 0 = C (α 0) := by
    rw [eq_C_of_natDegree_eq_zero (p := P 0) (by simpa [ew_deg] using hdeg 0), ← hcoeff 0]
    simp [ew_deg]
  rw [realWronskian_cons_const _ (α 0) (funext fun _ => by simp [hP0, ew_lam]) x]
  let Q : Fin n → Polynomial ℝ := fun s => derivative (P s.succ) + C (ew_lam a b s : ℝ) * P s.succ
  have hcols : (fun s : Fin n => deriv (fun y => (P s.succ).eval y *
      exp ((ew_lam (a + 1) b s.succ : ℝ) * y))) =
      fun s y => (Q s).eval y * exp ((ew_lam a b s : ℝ) * y) := by
    funext s y; simp only [Fin.val_succ, hlam_s, Q]
    rw [(((P s.succ).hasDerivAt y).fun_mul (((hasDerivAt_id' y).const_mul _).exp)).deriv]
    simp only [eval_add, eval_mul, eval_C]; ring
  have hcol : ∀ s : Fin n, (Q s).natDegree ≤ ew_deg a b s ∧
      (Q s).coeff (ew_deg a b s) * ew_w a b s = α s.succ * ew_w (a + 1) b s.succ.1 := fun s => by
    have hz : ∀ N, ew_deg (a + 1) b (s.1 + 1) < N → (P s.succ).coeff N = 0 := fun N hN =>
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (by simpa using hdeg s.succ) hN)
    rw [natDegree_le_iff_coeff_eq_zero, ← hcoeff s.succ, Fin.val_succ]
    simp only [Q, coeff_add, coeff_derivative, coeff_C_mul]; rcases lt_or_ge s.1 a with h1 | h1
    · have ⟨e1, e2, e3⟩ : ew_deg a b s = s ∧ ew_deg (a + 1) b (s.1 + 1) = s.1 + 1 ∧
          ew_lam a b s = 0 := by unfold ew_deg ew_lam; refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega
      refine ⟨fun N hN => by rw [e3, hz (N + 1) (by omega)]; simp, ?_⟩
      simp only [ew_w, e1, e2, e3, if_neg (show ¬ a + b ≤ s by omega),
        if_neg (show ¬ a + 1 + b ≤ s.1 + 1 by omega), Nat.factorial_succ]; push_cast; ring
    · have hd : ew_deg (a + 1) b (s.1 + 1) = ew_deg a b s := by unfold ew_deg; split_ifs <;> omega
      have hw : ew_w (a + 1) b (s.1 + 1) = (ew_lam a b s : ℝ) * ew_w a b s := by
        unfold ew_w ew_lam; rw [hd]; split_ifs <;> first | omega | (push_cast; ring)
      refine ⟨fun N hN => by rw [hz N (by omega), hz (N + 1) (by omega)]; simp, ?_⟩
      rw [hd, hw, hz (ew_deg a b s + 1) (by omega)]; ring
  have hprod : ∏ s : Fin n, (Q s).coeff (ew_deg a b s) * ew_w a b s =
      ∏ s : Fin n, α s.succ * ew_w (a + 1) b (s.succ : ℕ) := prod_congr rfl fun s _ => (hcol s).2
  rw [hcols, ih Q (fun s => (Q s).coeff (ew_deg a b s)) (fun s => (hcol s).1) (fun _ => rfl) x,
    Fin.prod_univ_succ, Fin.sum_univ_succ, hprod]
  simp only [Fin.val_zero, show ew_w (a + 1) b 0 = 1 by simp [ew_w, ew_deg],
    show ew_lam (a + 1) b 0 = 0 by simp [ew_lam], Fin.val_succ, hlam_s, Nat.cast_zero, zero_add]
  ring
private lemma ew_step_shift {n b c : ℕ} (hn : n ≤ b + c) (ih : ew_Stmt n b c) : ew_Stmt n 0 b :=
    fun P α hdeg hcoeff x => by
  have hdeg_eq (s : Fin n) : ew_deg 0 b s = ew_deg b c s := by
    have := s.2; unfold ew_deg; split_ifs <;> omega
  have hlam_eq (s : Fin n) : (ew_lam 0 b s : ℝ) = (ew_lam b c s : ℝ) + 1 := by
    have := s.2; exact_mod_cast (show ew_lam 0 b s = ew_lam b c s + 1 by
      unfold ew_lam; split_ifs <;> omega)
  have hw_eq (s : Fin n) : ew_w 0 b s = ew_w b c s := by
    have := s.2; unfold ew_w; rw [hdeg_eq s]; split_ifs <;> first | omega | simp
  have hcd (p : Polynomial ℝ) (l : ℝ) : ContDiff ℝ n (fun y => p.eval y * exp (l * y)) :=
    (by induction p using Polynomial.induction_on' with
      | add _ _ hf hg => simpa using hf.add hg
      | monomial k a => simpa using contDiff_const.mul (contDiff_id.pow k) :
        ContDiff ℝ n (fun y : ℝ => p.eval y)).mul (by fun_prop)
  rw [show (fun s y => (P s).eval y * exp ((ew_lam 0 b s : ℝ) * y)) =
      fun s y => exp y * ((P s).eval y * exp ((ew_lam b c s : ℝ) * y)) by
        funext s y; rw [hlam_eq s, add_mul, one_mul, Real.exp_add]; ring,
    realWronskian_mul_left exp _ Real.contDiff_exp.contDiffAt fun _ => (hcd _ _).contDiffAt,
    ih P α (fun s => hdeg_eq s ▸ hdeg s) (fun s => hdeg_eq s ▸ hcoeff s) x]
  simp only [hw_eq, hlam_eq, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]; rw [← Real.exp_nat_mul, add_mul, Real.exp_add]; ring

/-- Wronskian of the confluent exponential system with exponents `0, 1, 2` (`a, b, c`). -/
theorem realWronskian_realExpSystem2 (a b c : ℕ) (w : ℝ) :
    realWronskian (a + b + c) (realExpSystem2 a b c) w =
      ((∏ i ∈ Finset.range a, i.factorial : ℕ) : ℝ) *
        ((∏ j ∈ Finset.range b, j.factorial : ℕ) : ℝ) *
        ((∏ k ∈ Finset.range c, k.factorial : ℕ) : ℝ) * (2 : ℝ) ^ (a * c) *
        Real.exp (((b + 2 * c : ℕ) : ℝ) * w) := by
  have hmain : ∀ n a b, ew_Stmt n a b := Nat.rec (fun _ _ _ _ _ _ _ => by simp [realWronskian])
    fun n ih a b => match a, b with
      | a + 1, b => ew_step_cons (ih a b)
      | 0, b + 1 => ew_step_shift (c := n + 1) (by omega) (ew_step_cons (ih b (n + 1)))
      | 0, 0 => ew_step_shift (c := n + 1) (by omega)
          (ew_step_shift (c := n + 1) (by omega) (ew_step_cons (ih n (n + 1))))
  rw [show realExpSystem2 a b c = fun (s : Fin (a + b + c)) (y : ℝ) =>
      (X ^ ew_deg a b s : Polynomial ℝ).eval y * exp ((ew_lam a b s : ℝ) * y) by
        funext s y; unfold realExpSystem2 realSystem2 ew_deg ew_lam; split_ifs <;> simp,
    hmain (a + b + c) a b (fun s => X ^ ew_deg a b s) (fun _ => 1)
      (fun _ => natDegree_X_pow_le _) (fun _ => coeff_X_pow_self _) w]
  have hprod : ∏ i ∈ range (a + b + c), ew_w a b i = (∏ i ∈ range a, (i.factorial : ℝ)) *
      (∏ j ∈ range b, (j.factorial : ℝ)) * (∏ k ∈ range c, (k.factorial : ℝ)) * 2 ^ (a * c) := by
    rw [prod_range_add, prod_range_add,
      prod_congr rfl fun i hi => show ew_w a b i = (i.factorial : ℝ) by
        have := mem_range.1 hi; unfold ew_w ew_deg; split_ifs <;> first | omega | simp,
      prod_congr rfl fun j hj => show ew_w a b (a + j) = (j.factorial : ℝ) by
        have := mem_range.1 hj; unfold ew_w ew_deg; split_ifs <;> first | omega | simp,
      prod_congr rfl fun k _ => show ew_w a b (a + b + k) = (k.factorial : ℝ) * 2 ^ a by
        unfold ew_w ew_deg; split_ifs <;> first | omega | simp,
      prod_mul_distrib, prod_const, card_range, ← pow_mul, mul_comm a c]; ring
  have hsum : ∑ i ∈ range (a + b + c), ew_lam a b i = b + 2 * c := by
    rw [sum_range_add, sum_range_add, sum_eq_zero fun i hi => by simp [ew_lam, mem_range.1 hi],
      sum_congr rfl fun j hj => show ew_lam a b (a + j) = 1 by
        have := mem_range.1 hj; unfold ew_lam; split_ifs <;> omega,
      sum_congr rfl fun k _ => show ew_lam a b (a + b + k) = 2 by
        unfold ew_lam; split_ifs <;> omega]; simp [smul_eq_mul]; ring
  simp only [one_mul]; rw [Fin.prod_univ_eq_prod_range (ew_w a b), ← Nat.cast_sum,
    Fin.sum_univ_eq_sum_range (ew_lam a b), hprod, hsum]; push_cast; ring

/-- Wronskian of the confluent exponential system with exponents `0, 1` (`a, b`). -/
theorem realWronskian_realExpSystem1 (a b : ℕ) (w : ℝ) :
    realWronskian (a + b) (realSystem1 a b Real.exp) w =
      ((∏ i ∈ Finset.range a, i.factorial : ℕ) : ℝ) *
        ((∏ j ∈ Finset.range b, j.factorial : ℕ) : ℝ) * Real.exp ((b : ℝ) * w) := by
  have h : realSystem1 a b exp = realExpSystem2 a b 0 := by
    funext s y; have := s.isLt; unfold realSystem1 realExpSystem2 realSystem2; split_ifs <;> rfl
  simpa [h] using realWronskian_realExpSystem2 a b 0 w

/-! ### Determinant tools, Wronskian reduction, and Pólya ECT bound -/

private lemma det_eq_det_rowDiff {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (h1 : ∀ r, A r 0 = 1) :
    A.det = (of fun r j : Fin n => A r.succ j.succ - A (Fin.castSucc r) j.succ).det := by
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := of fun r j =>
    Fin.cases (motive := fun _ => ℝ) (A 0 j) (fun i => A i.succ j - A (Fin.castSucc i) j) r
  rw [det_eq_of_forall_row_eq_smul_add_pred (B := B) (fun _ => 1) (fun _ => by simp [B])
    (fun _ _ => by simp [B]), det_succ_column_zero, Fin.sum_univ_succ]
  simp [B, h1, Fin.succAbove_zero]; congr 1
private lemma det_integral_rows_ge {m : ℕ} (α β : Fin m → ℝ) (hαβ : ∀ r, α r ≤ β r)
    (H P : Fin m → ℝ → ℝ) (hH : ∀ j r, ContinuousOn (H j) (Icc (α r) (β r)))
    (hP : ∀ j r, ContinuousOn (P j) (Icc (α r) (β r))) (K : ℝ)
    (hbase : ∀ ξ : Fin m → ℝ, (∀ r, ξ r ∈ Icc (α r) (β r)) →
      K * (of fun r j => P j (ξ r)).det ≤ (of fun r j => H j (ξ r)).det) :
    K * (of fun r j => ∫ x in α r..β r, P j x).det ≤
      (of fun r j => ∫ x in α r..β r, H j x).det := by
  classical
  let MX : (Fin m → ℝ → ℝ) → ℕ → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ := fun F k ξ =>
    of fun r j => if r.1 < k then ∫ x in α r..β r, F j x else F j (ξ r)
  have hint : ∀ (r : Fin m) {f : ℝ → ℝ}, ContinuousOn f (Icc (α r) (β r)) →
      IntervalIntegrable f MeasureTheory.volume (α r) (β r) := fun r _ hf =>
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le (hαβ r)])
  have key : ∀ k ≤ m, ∀ ξ : Fin m → ℝ, (∀ r, ξ r ∈ Icc (α r) (β r)) →
      K * (MX P k ξ).det ≤ (MX H k ξ).det := by
    intro k hk; induction k with
    | zero => intro ξ hξ; simpa [MX] using hbase ξ hξ
    | succ k ih =>
      intro ξ hξ; have hk' : k < m := by omega
      have hrow : ∀ F : Fin m → ℝ → ℝ, (∀ j, ContinuousOn (F j) (Icc (α ⟨k, hk'⟩) (β ⟨k, hk'⟩))) →
          (MX F (k + 1) ξ).det = ∫ τ in α ⟨k, hk'⟩..β ⟨k, hk'⟩,
            (MX F k (Function.update ξ ⟨k, hk'⟩ τ)).det ∧
          ContinuousOn (fun τ => (MX F k (Function.update ξ ⟨k, hk'⟩ τ)).det)
            (Icc (α ⟨k, hk'⟩) (β ⟨k, hk'⟩)) := fun F hF => by
        let M := MX F k ξ; let c : Fin m → ℝ := fun j => (M.updateRow ⟨k, hk'⟩ (Pi.single j 1)).det
        have hlin (v : Fin m → ℝ) : (M.updateRow ⟨k, hk'⟩ v).det = ∑ j, v j * c j := by
          rw [det_eq_sum_mul_adjugate_row _ ⟨k, hk'⟩]; exact sum_congr rfl fun _ _ => by
            rw [adjugate_apply, updateRow_idem, updateRow_self]
        have e1 : MX F (k + 1) ξ = M.updateRow ⟨k, hk'⟩
            (fun j => ∫ x in α ⟨k, hk'⟩..β ⟨k, hk'⟩, F j x) := by
          ext r j; by_cases hr : r = ⟨k, hk'⟩
          · subst hr; simp [MX, M]
          · have : r.1 ≠ k := fun h => hr (Fin.ext h)
            simp only [MX, M, updateRow_apply, hr, if_false, of_apply]
            split_ifs <;> first | rfl | omega
        have e2 τ : MX F k (Function.update ξ ⟨k, hk'⟩ τ) =
            M.updateRow ⟨k, hk'⟩ (fun j => F j τ) := by
          ext r j; simp only [MX, M, updateRow_apply, of_apply, Function.update_apply]
          split_ifs with h1 h2 <;> first | rfl | (subst h2; simp at h1)
        refine ⟨?_, ?_⟩
        · simp_rw [e1, e2, hlin, ← intervalIntegral.integral_mul_const]
          exact (intervalIntegral.integral_finsetSum fun j _ => (hint _ (hF j)).mul_const _).symm
        · simp_rw [e2, hlin]
          exact continuousOn_finsetSum _ fun j _ => (hF j).mul continuousOn_const
      obtain ⟨hPeq, hPcont⟩ := hrow P fun j => hP j _
      obtain ⟨hHeq, hHcont⟩ := hrow H fun j => hH j _
      rw [hPeq, hHeq, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (hαβ _) (hint _ (continuousOn_const.mul hPcont))
        (hint _ hHcont) fun τ hτ => ih (by omega) _ fun r => ?_
      simp only [Function.update_apply]; split_ifs with hr
      · exact hr ▸ hτ
      · exact hξ r
  simpa [MX] using key m le_rfl α fun r => ⟨le_rfl, hαβ r⟩

/-- The empty Wronskian is `1`. -/
@[simp] theorem realWronskian_zero (φ : Fin 0 → ℝ → ℝ) (x : ℝ) : realWronskian 0 φ x = 1 := by
  simp [realWronskian]
/-- Prefix Wronskians `W_k(φ) = W(φ_0, …, φ_{k-1})` (with `W_0 = 1`, `0` for `k > n`). -/
noncomputable def prefixWronskian (n : ℕ) (φ : Fin n → ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if hk : k ≤ n then realWronskian k (fun i => φ (Fin.castLE hk i)) x else 0
/-- Pólya weights `W_{k+1} W_{k-1} / W_k^2` (with `W_0 = 1`). -/
noncomputable def polyaWeight (n : ℕ) (φ : Fin n → ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  prefixWronskian n φ (k + 1) x * prefixWronskian n φ (k - 1) x / prefixWronskian n φ k x ^ 2
@[simp] theorem prefixWronskian_zero (n : ℕ) (φ : Fin n → ℝ → ℝ) (x : ℝ) :
    prefixWronskian n φ 0 x = 1 := by simp [prefixWronskian]
private lemma prefixWronskian_succ_eq {n : ℕ} (φ : Fin (n + 1) → ℝ → ℝ) {V : Set ℝ}
    (hV : IsOpen V) (hφ : ∀ s, ContDiffOn ℝ ∞ (φ s) V) (hφ0 : ∀ y ∈ V, φ 0 y ≠ 0) {k : ℕ}
    (hk : k ≤ n + 1) {x : ℝ} (hx : x ∈ V) : prefixWronskian (n + 1) φ k x =
      φ 0 x ^ k * prefixWronskian n (fun j => deriv (fun y => φ j.succ y / φ 0 y)) (k - 1) x := by
  rcases k with _ | k
  · simp
  · have hk' : k ≤ n := by omega
    have hnhds := hV.mem_nhds hx
    let G : Fin (k + 1) → ℝ → ℝ := Fin.cons (fun _ => 1)
      fun j y => φ (Fin.castLE hk' j).succ y / φ 0 y
    have hG : ∀ s, ContDiffOn ℝ ∞ (G s) V :=
      Fin.cases contDiffOn_const fun _ => (hφ _).div (hφ 0) hφ0
    simp only [prefixWronskian, dif_pos hk, dif_pos hk', Nat.add_sub_cancel]
    calc realWronskian (k + 1) (fun i => φ (Fin.castLE hk i)) x
        = realWronskian (k + 1) (fun s y => φ 0 y * G s y) x :=
          realWronskian_congr fun s => Fin.cases (by simp [G]) (fun j => by
            filter_upwards [hnhds] with y hy
            simp [G, show Fin.castLE hk j.succ = (Fin.castLE hk' j).succ from Fin.ext rfl,
              mul_div_cancel₀ _ (hφ0 y hy)]) s
      _ = φ 0 x ^ (k + 1) * realWronskian (k + 1) G x :=
          realWronskian_mul_left _ _ (((hφ 0).contDiffAt hnhds).of_le (by exact_mod_cast le_top))
            fun _ => (((hG _).contDiffAt hnhds).of_le (by exact_mod_cast le_top))
      _ = _ := by rw [realWronskian_cons_const G 1 (by simp [G]), one_mul]; simp [G]

private noncomputable def evalPowDet {n : ℕ} (t : Fin n → ℝ) : ℝ :=
  (of fun r s : Fin n => t r ^ (s : ℕ) / ((s : ℕ).factorial : ℝ)).det
private lemma evalPowDet_eq {n : ℕ} (t : Fin n → ℝ) :
    evalPowDet t = (∏ i : Fin n, ∏ j ∈ univ.filter (i < ·), (t j - t i)) /
      ∏ k : Fin n, ((k : ℕ).factorial : ℝ) := by
  unfold evalPowDet; rw [show (of fun r s : Fin n => t r ^ s.1 / (s.1.factorial : ℝ)) =
      of fun r s : Fin n => (s.1.factorial : ℝ)⁻¹ * vandermonde t r s by
        ext r s; simp [vandermonde_apply, div_eq_inv_mul],
    det_mul_row, det_vandermonde, prod_inv_distrib, div_eq_inv_mul]; simp [filter_lt_eq_Ioi]
/-- The Vandermonde product `∏_{i < j} (t j - t i)` is nonnegative for monotone `t`. -/
theorem prod_sub_nonneg_of_monotone {n : ℕ} {t : Fin n → ℝ} (ht : Monotone t) :
    0 ≤ ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (t j - t i) :=
  prod_nonneg fun _ _ => prod_nonneg fun _ hj => sub_nonneg.mpr (ht (mem_filter.mp hj).2.le)
private lemma polya_aux (n : ℕ) : ∀ (φ : Fin n → ℝ → ℝ) (U : Set ℝ) (ua ub : ℝ)
    (w_min : Fin n → ℝ), IsOpen U → Icc ua ub ⊆ U → (∀ s, ContDiffOn ℝ ∞ (φ s) U) →
    (∀ k ≤ n, ∀ x ∈ Icc ua ub, 0 < prefixWronskian n φ k x) → (∀ k, 0 ≤ w_min k) →
    (∀ k : Fin n, ∀ x ∈ Icc ua ub, w_min k ≤ polyaWeight n φ k x) →
    ∀ ts : Fin n → ℝ, Monotone ts → (∀ r, ts r ∈ Icc ua ub) →
    (∏ k : Fin n, w_min k ^ (n - (k : ℕ))) * evalPowDet ts ≤
      (of fun r s : Fin n => φ s (ts r)).det := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _; simp [evalPowDet, det_isEmpty]
  | succ n ih =>
    intro φ U ua ub w_min hU hIcc hφ hW hw0 hwmin ts hts htsI
    have hP1 x : prefixWronskian (n + 1) φ 1 x = φ 0 x := by simp [prefixWronskian, realWronskian]
    have hg_pos : ∀ x ∈ Icc ua ub, 0 < φ 0 x := fun x hx => hP1 x ▸ hW 1 (by omega) x hx
    let U' := U ∩ φ 0 ⁻¹' {0}ᶜ
    have hU' : IsOpen U' := (hφ 0).continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
    have hIccU' : Icc ua ub ⊆ U' := fun x hx => ⟨hIcc hx, (hg_pos x hx).ne'⟩
    let h : Fin n → ℝ → ℝ := fun j => deriv (fun y => φ j.succ y / φ 0 y)
    have hq (j : Fin n) : ContDiffOn ℝ ∞ (fun y => φ j.succ y / φ 0 y) U' :=
      ((hφ j.succ).mono inter_subset_left).div ((hφ 0).mono inter_subset_left) fun _ hy => hy.2
    have hhU' j := ((contDiffOn_infty_iff_deriv_of_isOpen hU').mp (hq j)).2
    have hWR : ∀ k ≤ n + 1, ∀ x ∈ U',
        prefixWronskian (n + 1) φ k x = φ 0 x ^ k * prefixWronskian n h (k - 1) x :=
      fun _ hk _ hx => prefixWronskian_succ_eq φ hU' (fun s => (hφ s).mono inter_subset_left)
        (fun _ hy => hy.2) hk hx
    have hWh : ∀ k ≤ n, ∀ x ∈ Icc ua ub, 0 < prefixWronskian n h k x := fun k hk x hx =>
      pos_of_mul_pos_right (by simpa [hWR (k + 1) (by omega) x (hIccU' hx)]
        using (hW (k + 1) (by omega) x hx)) (pow_pos (hg_pos x hx) _).le
    have hpw (k : Fin n) x (hx : x ∈ Icc ua ub) :
        polyaWeight n h k x = polyaWeight (n + 1) φ (k.1 + 1) x := by
      have := (hg_pos x hx).ne'; have hk := k.2; have := (hWh k (by omega) x hx).ne'
      simp only [polyaWeight, Nat.add_sub_cancel]
      rw [hWR (k.1 + 1 + 1) (by omega) x (hIccU' hx), hWR (k.1 + 1) (by omega) x (hIccU' hx),
        hWR k (by omega) x (hIccU' hx)]
      simp only [Nat.add_sub_cancel]; field_simp; ring
    have hsub (r : Fin n) : uIcc (ts (Fin.castSucc r)) (ts r.succ) ⊆ Icc ua ub :=
      (uIcc_of_le (hts (Fin.castSucc_le_succ r))) ▸ Icc_subset_Icc (htsI _).1 (htsI _).2
    have e7a : (of fun r s : Fin (n + 1) => φ s (ts r)).det = (∏ r, φ 0 (ts r)) *
        (of fun r j : Fin n => ∫ x in ts (Fin.castSucc r)..ts r.succ, h j x).det := by
      rw [show (of fun r s : Fin (n + 1) => φ s (ts r)).det = (∏ r, φ 0 (ts r)) *
        (of fun r s : Fin (n + 1) => φ s (ts r) / φ 0 (ts r)).det by
          rw [← det_mul_column]; congr 1; ext r s; simp [mul_div_cancel₀ _ (hg_pos _ (htsI r)).ne'],
        det_eq_det_rowDiff _ fun r => by simp [div_self (hg_pos _ (htsI r)).ne']]
      congr 2; ext r j; simp only [of_apply]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => φ j.succ y / φ 0 y)
        (fun x hx => (((hq j).differentiableOn (by simp) x (hIccU' (hsub r hx))).differentiableAt
          (hU'.mem_nhds (hIccU' (hsub r hx)))).hasDerivAt)
        (ContinuousOn.intervalIntegrable ((hhU' j).continuousOn.mono ((hsub r).trans hIccU')))]
    have hMI := det_integral_rows_ge (fun r : Fin n => ts (Fin.castSucc r)) (fun r => ts r.succ)
      (fun r => hts (Fin.castSucc_le_succ r)) h (fun j x => x ^ (j : ℕ) / ((j : ℕ).factorial : ℝ))
      (fun j r => (hhU' j).continuousOn.mono <| by
        rw [← uIcc_of_le (hts (Fin.castSucc_le_succ r))]; exact (hsub r).trans hIccU')
      (fun _ _ => by fun_prop) (∏ k : Fin n, w_min k.succ ^ (n - (k : ℕ)))
      (fun ξ hξ => ih h U' ua ub (fun k => w_min k.succ) hU' hIccU' hhU' hWh (fun _ => hw0 _)
        (fun k x hx => hpw k x hx ▸ hwmin k.succ x hx) ξ
        (fun r r' hrr' => hrr'.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h' =>
          (hξ r).2.trans ((hts (Fin.le_def.mpr (by simp; omega))).trans (hξ r').1))
        (fun r => ⟨(htsI _).1.trans (hξ r).1, (hξ r).2.trans (htsI _).2⟩))
    rw [show (of fun r j : Fin n =>
        ∫ x in ts (Fin.castSucc r)..ts r.succ, x ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)).det =
        evalPowDet ts by
      rw [evalPowDet, det_eq_det_rowDiff _ fun _ => by simp]; congr 1; ext r j
      simp only [of_apply, Fin.val_succ, intervalIntegral.integral_div, integral_pow,
        Nat.factorial_succ, Nat.cast_mul]
      have : (j.1.factorial : ℝ) ≠ 0 := (by positivity); field_simp; push_cast; ring] at hMI
    have hgprod : w_min 0 ^ (n + 1) ≤ ∏ r, φ 0 (ts r) := by
      simpa [Fintype.card_fin] using prod_le_prod (s := (univ : Finset (Fin (n + 1))))
        (fun _ _ => hw0 0) fun r _ => by simpa [polyaWeight, hP1] using hwmin 0 (ts r) (htsI r)
    rw [e7a, Fin.prod_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.add_sub_add_right, mul_assoc]
    exact (mul_le_mul_of_nonneg_right hgprod <| mul_nonneg
      (prod_nonneg fun _ _ => pow_nonneg (hw0 _) _) (evalPowDet_eq ts ▸ div_nonneg
        (prod_sub_nonneg_of_monotone hts) (prod_nonneg fun _ _ => by positivity))).trans
      (mul_le_mul_of_nonneg_left hMI (prod_nonneg fun r _ => (hg_pos _ (htsI r)).le))

/-- **Quantitative Pólya ECT box-integral lower bound (Lemma 2.5).** -/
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
  have h := polya_aux n φ U ua ub w_min hU hIcc hφ (fun k hk x hx =>
    (Nat.eq_zero_or_pos k).elim (fun h => by simp [h]) fun hk0 => by
      simpa [prefixWronskian, hk] using hW k hk hk0 x hx) hw0 hwmin ts hts htsI
  rwa [evalPowDet_eq, ← mul_div_assoc] at h

/-! ### Prefixes of model systems & noisy Cramer rule -/

/-- The first `k` functions of `realSystem2 a b c G1 G2` form the prefix shape system. -/
theorem prefixWronskian_realSystem2 (a b c : ℕ) (G1 G2 : ℝ → ℝ) {k : ℕ} (hk : k ≤ a + b + c)
    (x : ℝ) : prefixWronskian (a + b + c) (realSystem2 a b c G1 G2) k x =
      realWronskian (min k a + min (k - a) b + (k - a - b))
        (realSystem2 (min k a) (min (k - a) b) (k - a - b) G1 G2) x := by
  rw [prefixWronskian, dif_pos hk, ← realWronskian_cast (by omega :
    k = min k a + min (k - a) b + (k - a - b))]
  congr 1; funext i y; have hi := i.isLt; simp only [realSystem2, Fin.val_castLE, Fin.val_cast]
  split_ifs <;> first | rfl | omega | (congr 2; omega)
/-- Prefixes of the confluent exponential system. -/
theorem prefixWronskian_realExpSystem2 (a b c : ℕ) {k : ℕ} (hk : k ≤ a + b + c) (x : ℝ) :
    prefixWronskian (a + b + c) (realExpSystem2 a b c) k x =
      realWronskian (min k a + min (k - a) b + (k - a - b))
        (realExpSystem2 (min k a) (min (k - a) b) (k - a - b)) x :=
  prefixWronskian_realSystem2 a b c _ _ hk x

/-- Cramer-type bound: `|c j0| · |det M| ≤ n · (n - 1)! · M_max^(n - 1) · δ`. -/
theorem cramer_mul_det_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) {δ M_max : ℝ}
    (hM_max : 0 ≤ M_max) (_hδ : 0 ≤ δ) (hM : ∀ i j, |M i j| ≤ M_max)
    (hc : ∀ i, |∑ j, M i j * c j| ≤ δ) (j0 : Fin n) :
    |c j0| * |M.det| ≤ (n : ℝ) * ((n - 1).factorial : ℝ) * M_max ^ (n - 1) * δ := by
  cases n with
  | zero => exact j0.elim0
  | succ m =>
    calc |c j0| * |M.det| = |∑ i, M.adjugate j0 i * ∑ j, M i j * c j| := by
          have h := congrFun (congrArg (fun A => A *ᵥ c) (adjugate_mul M)) j0
          simp only [← mulVec_mulVec, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul] at h
          rw [mul_comm, ← abs_mul, ← h]; simp [mulVec, dotProduct]
      _ ≤ ∑ i, |M.adjugate j0 i * ∑ j, M i j * c j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin (m + 1), (m.factorial : ℝ) * M_max ^ m * δ := sum_le_sum fun i _ => by
          rw [abs_mul]; refine mul_le_mul ?_ (hc i) (abs_nonneg _) (by positivity)
          rw [adjugate_fin_succ_eq_det_submatrix, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
            one_mul]
          simpa [Fintype.card_fin, nsmul_eq_mul] using det_le (abv := AbsoluteValue.abs)
            (x := M_max) (A := M.submatrix i.succAbove j0.succAbove) fun _ _ => hM _ _
      _ = ((m + 1 : ℕ) : ℝ) * ((m + 1 - 1).factorial : ℝ) * M_max ^ (m + 1 - 1) * δ := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.add_sub_cancel]
          push_cast; ring

end SingmastersConjecture.Outer.SqrtLogBound
