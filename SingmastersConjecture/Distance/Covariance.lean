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
public import SingmastersConjecture.Distance.ScaleSelection
public import SingmastersConjecture.Distance.SawtoothFourier
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Section 3.3: Legendre's Formula and Covariance Estimates (Proposition 3.2) -/
@[expose] public section

open Real MeasureTheory Filter

namespace SingmastersConjecture.Distance
/-! ## Part 1: Legendre's Formula for Binomial Coefficients -/

private lemma nat_div_cast_eq_sub_fract (k d : ℕ) (hd : 0 < d) :
    ((k / d : ℕ) : ℝ) = (k : ℝ) / (d : ℝ) - Int.fract ((k : ℝ) / (d : ℝ)) := by
  rw [Int.fract_div_natCast_eq_div_natCast_mod]
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hdiv : (k : ℝ) = (d : ℝ) * ((k / d : ℕ) : ℝ) + ((k % d : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod k d).symm
  field_simp; linarith
/-- **Legendre's formula for binomial coefficients** (Eq. (1.17)). -/
theorem padicValNat_choose_eq_sum_fract {p n m J : ℕ} (hp : p.Prime) (hmn : m ≤ n)
    (hJ : n < p ^ J) :
    (padicValNat p (n.choose m) : ℝ) =
      ∑ j ∈ Finset.Icc 1 J,
        (Int.fract ((m : ℝ) / (p : ℝ) ^ j) +
         Int.fract (((n - m : ℕ) : ℝ) / (p : ℝ) ^ j) -
         Int.fract ((n : ℝ) / (p : ℝ) ^ j)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hlog_lt : ∀ k ≤ n, Nat.log p k < J + 1 := fun k hk =>
    (eq_or_ne k 0).elim (fun h => by simp [h])
      fun hk0 => Nat.lt_succ_of_lt (Nat.log_lt_of_lt_pow hk0 (lt_of_le_of_lt hk hJ))
  have h1 := congr_arg (padicValNat p) (Nat.choose_mul_factorial_mul_factorial hmn)
  rw [padicValNat.mul (mul_ne_zero (Nat.choose_pos hmn).ne' (Nat.factorial_ne_zero m))
      (Nat.factorial_ne_zero (n - m)),
    padicValNat.mul (Nat.choose_pos hmn).ne' (Nat.factorial_ne_zero m)] at h1
  have hvalR : (padicValNat p (n.choose m) : ℝ) = (padicValNat p n.factorial : ℝ) -
      (padicValNat p m.factorial : ℝ) - (padicValNat p (n - m).factorial : ℝ) := by
    have : (padicValNat p (n.choose m) : ℝ) + (padicValNat p m.factorial : ℝ) +
        (padicValNat p (n - m).factorial : ℝ) = (padicValNat p n.factorial : ℝ) := by
      exact_mod_cast h1
    linarith
  have hIco : Finset.Ico 1 (J + 1) = Finset.Icc 1 J := by ext; simp [Finset.mem_Ico]
  rw [hvalR, padicValNat_factorial (hlog_lt n le_rfl), padicValNat_factorial (hlog_lt m hmn),
    padicValNat_factorial (hlog_lt (n - m) (Nat.sub_le n m)), hIco, Nat.cast_sum, Nat.cast_sum,
    Nat.cast_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpd : 0 < p ^ j := pow_pos hp.pos j
  rw [nat_div_cast_eq_sub_fract n (p ^ j) hpd, nat_div_cast_eq_sub_fract m (p ^ j) hpd,
    nat_div_cast_eq_sub_fract (n - m) (p ^ j) hpd, Nat.cast_pow]
  have hsum_nm : (m : ℝ) + ((n - m : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.add_sub_of_le hmn
  linarith [show (n : ℝ) / (p : ℝ) ^ j - (m : ℝ) / (p : ℝ) ^ j -
    ((n - m : ℕ) : ℝ) / (p : ℝ) ^ j = 0 by rw [← sub_div, ← sub_div, ← hsum_nm]; ring]
/-! ## Part 2: Prime Window, Empirical Averages, and Covariance -/
/-- Upper endpoint `P + P / (log P)^100` of the short interval `I`. -/
noncomputable def scaleHi (P : ℝ) : ℝ := P + P / log P ^ (100 : ℕ)
/-- Length `|I| = P / (log P)^100` of the short interval `I`. -/
noncomputable def scaleLen (P : ℝ) : ℝ := P / log P ^ (100 : ℕ)
/-- The finite set of primes in `I = [P, P + P / (log P)^100]`. -/
noncomputable def primeWindow (P : ℝ) : Finset ℕ := (Finset.Icc ⌈P⌉₊ ⌊scaleHi P⌋₊).filter Nat.Prime
/-- Uniform empirical expectation over primes `p ∈ I` (complex-valued). -/
noncomputable def primeAvgC (P : ℝ) (f : ℕ → ℂ) : ℂ :=
  ((primeWindow P).card : ℂ)⁻¹ * ∑ p ∈ primeWindow P, f p
/-- Uniform empirical expectation over primes `p ∈ I` (real-valued). -/
noncomputable def primeAvg (P : ℝ) (f : ℕ → ℝ) : ℝ :=
  ((primeWindow P).card : ℝ)⁻¹ * ∑ p ∈ primeWindow P, f p
lemma primeAvgC_ofReal (P : ℝ) (f : ℕ → ℝ) :
    primeAvgC P (fun p => (f p : ℂ)) = (primeAvg P f : ℂ) := by
  unfold primeAvgC primeAvg; simp [Complex.ofReal_sum]
lemma primeAvg_const {P : ℝ} (hne : (primeWindow P).Nonempty) (c : ℝ) :
    primeAvg P (fun _ => c) = c := by
  unfold primeAvg; have hpos : ((primeWindow P).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hne).ne'
  simp [hpos]
lemma primeAvg_add (P : ℝ) (f g : ℕ → ℝ) :
    primeAvg P (fun p => f p + g p) = primeAvg P f + primeAvg P g := by
  unfold primeAvg; rw [Finset.sum_add_distrib, mul_add]
lemma primeAvg_sub (P : ℝ) (f g : ℕ → ℝ) :
    primeAvg P (fun p => f p - g p) = primeAvg P f - primeAvg P g := by
  unfold primeAvg; rw [Finset.sum_sub_distrib, mul_sub]
lemma primeAvg_sum {ι : Type*} (P : ℝ) (s : Finset ι) (f : ι → ℕ → ℝ) :
    primeAvg P (fun p => ∑ i ∈ s, f i p) = ∑ i ∈ s, primeAvg P (f i) := by
  unfold primeAvg; rw [Finset.sum_comm, Finset.mul_sum]
lemma primeAvg_le_primeAvg {P : ℝ} {f g : ℕ → ℝ} (h : ∀ p ∈ primeWindow P, f p ≤ g p) :
    primeAvg P f ≤ primeAvg P g := by
  unfold primeAvg; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)
lemma primeAvg_congr {P : ℝ} {f g : ℕ → ℝ} (h : ∀ p ∈ primeWindow P, f p = g p) :
    primeAvg P f = primeAvg P g := by
  unfold primeAvg; rw [Finset.sum_congr rfl h]
lemma abs_primeAvg_le {P : ℝ} (f : ℕ → ℝ) :
    |primeAvg P f| ≤ primeAvg P (fun p => |f p|) := by
  unfold primeAvg; rw [abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
private lemma primeAvg_smul (P c : ℝ) (f : ℕ → ℝ) :
    primeAvg P (fun p => c * f p) = c * primeAvg P f := by
  unfold primeAvg; rw [← Finset.mul_sum]; ring
/-- Empirical covariance `Cov(X, Y)` over `p ∈ primeWindow P`. -/
noncomputable def empCovFn (P : ℝ) (X Y : ℕ → ℝ) : ℝ :=
  primeAvg P (fun p => X p * Y p) - primeAvg P X * primeAvg P Y
lemma empCovFn_add_right (P : ℝ) (X Y₁ Y₂ : ℕ → ℝ) :
    empCovFn P X (fun p => Y₁ p + Y₂ p) = empCovFn P X Y₁ + empCovFn P X Y₂ := by
  unfold empCovFn; rw [primeAvg_congr (fun p _ => mul_add _ _ _), primeAvg_add, primeAvg_add]; ring
lemma empCovFn_sub_right (P : ℝ) (X Y₁ Y₂ : ℕ → ℝ) :
    empCovFn P X (fun p => Y₁ p - Y₂ p) = empCovFn P X Y₁ - empCovFn P X Y₂ := by
  unfold empCovFn; rw [primeAvg_congr (fun p _ => mul_sub _ _ _), primeAvg_sub, primeAvg_sub]; ring
lemma empCovFn_sum_right {ι : Type*} (P : ℝ) (X : ℕ → ℝ) (s : Finset ι) (Y : ι → ℕ → ℝ) :
    empCovFn P X (fun p => ∑ i ∈ s, Y i p) = ∑ i ∈ s, empCovFn P X (Y i) := by
  unfold empCovFn; rw [primeAvg_congr (fun p _ => Finset.mul_sum _ _ _), primeAvg_sum,
    primeAvg_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
lemma empCovFn_congr_right {P : ℝ} {X Y₁ Y₂ : ℕ → ℝ} (h : ∀ p ∈ primeWindow P, Y₁ p = Y₂ p) :
    empCovFn P X Y₁ = empCovFn P X Y₂ := by
  unfold empCovFn; rw [primeAvg_congr fun p hp => by rw [h p hp], primeAvg_congr h]
/-- Centered sawtooth random variable `1/2 - {M / p^j}`. -/
noncomputable def sawtoothAt (M : ℝ) (j : ℕ) (p : ℕ) : ℝ :=
  1 / 2 - Int.fract (M / (p : ℝ) ^ j)
/-- The covariance `c_j(N, M) = Cov({N/p}, {M/p^j})` from Section 3. -/
noncomputable def empCov (P : ℝ) (j : ℕ) (N M : ℝ) : ℝ :=
  empCovFn P (fun p => Int.fract (N / (p : ℝ))) (fun p => Int.fract (M / (p : ℝ) ^ j))
/-- Centered form of `c_j(N, M)` (Eq. (3.5)). -/
lemma empCov_eq_sawtooth {P : ℝ} (hne : (primeWindow P).Nonempty) (j : ℕ) (N M : ℝ) :
    empCov P j N M =
      primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M j p) -
        primeAvg P (sawtoothAt N 1) * primeAvg P (sawtoothAt M j) := by
  unfold empCov empCovFn sawtoothAt; simp_rw [pow_one]
  rw [primeAvg_congr (fun p _ => by ring : ∀ p ∈ primeWindow P,
      (1 / 2 - Int.fract (N / (p : ℝ))) * (1 / 2 - Int.fract (M / (p : ℝ) ^ j)) =
      ((1 / 4 - 1 / 2 * Int.fract (N / (p : ℝ))) - 1 / 2 * Int.fract (M / (p : ℝ) ^ j)) +
      Int.fract (N / (p : ℝ)) * Int.fract (M / (p : ℝ) ^ j)),
    primeAvg_add, primeAvg_sub, primeAvg_sub, primeAvg_const hne, primeAvg_smul, primeAvg_smul,
    primeAvg_sub, primeAvg_const hne, primeAvg_sub, primeAvg_const hne]; ring
/-- **Identity (3.4)**: if `n.choose m = n'.choose m'`, `m ≤ n`, `m' ≤ n'`, `n, n' < P ^ J`,
then the sums of covariances over `1 ≤ j ≤ J` agree. -/
theorem sum_empCov_eq_of_choose_eq {P N : ℝ} {n m n' m' J : ℕ}
    (hP : 0 ≤ P) (hchoose : n.choose m = n'.choose m')
    (hmn : m ≤ n) (hm'n' : m' ≤ n')
    (hnJ : (n : ℝ) < P ^ J) (hn'J : (n' : ℝ) < P ^ J) :
    ∑ j ∈ Finset.Icc 1 J,
      (empCov P j N m + empCov P j N ((n - m : ℕ) : ℝ) - empCov P j N n) =
    ∑ j ∈ Finset.Icc 1 J,
      (empCov P j N m' + empCov P j N ((n' - m' : ℕ) : ℝ) - empCov P j N n') := by
  have hlhs : ∀ a b c : ℕ, ∑ j ∈ Finset.Icc 1 J,
      (empCov P j N a + empCov P j N b - empCov P j N c) =
      empCovFn P (fun p => Int.fract (N / (p : ℝ))) (fun p => ∑ j ∈ Finset.Icc 1 J,
        (Int.fract ((a : ℝ) / (p : ℝ) ^ j) + Int.fract ((b : ℝ) / (p : ℝ) ^ j) -
         Int.fract ((c : ℝ) / (p : ℝ) ^ j))) := fun a b c => by
    rw [empCovFn_sum_right]
    exact Finset.sum_congr rfl fun j _ => by rw [empCovFn_sub_right, empCovFn_add_right]; rfl
  rw [hlhs m (n - m) n, hlhs m' (n' - m') n']
  refine empCovFn_congr_right fun p hp => ?_
  simp only [primeWindow, Finset.mem_filter, Finset.mem_Icc] at hp
  have hpP : P ≤ (p : ℝ) := le_trans (Nat.le_ceil P) (by exact_mod_cast hp.1.1)
  have hlt : ∀ k : ℕ, (k : ℝ) < P ^ J → k < p ^ J := fun k hk => by
    exact_mod_cast (by rw [Nat.cast_pow]; exact lt_of_lt_of_le hk (pow_le_pow_left₀ hP hpP J) :
      (k : ℝ) < ((p ^ J : ℕ) : ℝ))
  rw [← padicValNat_choose_eq_sum_fract hp.2 hmn (hlt n hnJ),
    ← padicValNat_choose_eq_sum_fract hp.2 hm'n' (hlt n' hn'J), hchoose]
/-! ## Part 3: Prime Window Count and Expectation-vs-Integral Transfer (Eqs. 3.8–3.9) -/
private lemma scaleHi_sub (P : ℝ) : scaleHi P - P = scaleLen P := by unfold scaleHi scaleLen; ring
private lemma P_le_scaleHi {P : ℝ} (hP : 0 ≤ P) (hlogP : 0 < log P) : P ≤ scaleHi P := by
  unfold scaleHi; linarith [div_nonneg hP (pow_nonneg hlogP.le 100)]
private lemma abs_scaleHi_sub {P : ℝ} (hP : 0 < P) (hlogP : 0 < log P) :
    |scaleHi P - P| = scaleLen P := by rw [scaleHi_sub, abs_of_pos (by unfold scaleLen; positivity)]
private lemma mul_inv_logP_pow_le {P C : ℝ} (hlogP : 2 ≤ log P) {a b : ℕ}
    (hC : C ≤ log P ^ (b - a)) (hab : a ≤ b) : C / log P ^ b ≤ 1 / log P ^ a := by
  have hp : 0 < log P := by linarith
  rw [show b = a + (b - a) by omega, pow_add, div_le_div_iff₀ (by positivity) (pow_pos hp a)]
  nlinarith only [hC, pow_pos hp a]
/-- On `t ∈ [P, scaleHi P]`, `0 ≤ 1 / log P - 1 / log t ≤ 1 / (log P)^102`. -/
lemma inv_log_sub_bound {P t : ℝ} (hP : 2 ≤ P) (hlogP : 2 ≤ log P)
    (ht1 : P ≤ t) (ht2 : t ≤ scaleHi P) :
    |1 / log t - 1 / log P| ≤ 1 / log P ^ (102 : ℕ) := by
  have hP_pos : 0 < P := zero_lt_two.trans_le hP
  have hlogP_pos : 0 < log P := zero_lt_two.trans_le hlogP
  have hlogP_le_logt := Real.log_le_log hP_pos ht1
  have hlogt_pos := lt_of_lt_of_le hlogP_pos hlogP_le_logt
  have hlogt_le : log t ≤ log P + 1 / log P ^ (100 : ℕ) := by
    have h1 := Real.log_le_log (lt_of_lt_of_le hP_pos ht1)
      ((show scaleHi P = P * (1 + 1 / log P ^ (100 : ℕ)) by unfold scaleHi; ring) ▸ ht2)
    rw [Real.log_mul hP_pos.ne' (by positivity)] at h1
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / log P ^ (100 : ℕ))]
  rw [abs_of_nonpos (sub_nonpos.mpr (one_div_le_one_div_of_le hlogP_pos hlogP_le_logt)),
    show -(1 / log t - 1 / log P) = (log t - log P) / (log P * log t) by field_simp; ring]
  calc _ ≤ (1 / log P ^ (100 : ℕ)) / (log P * log t) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ (1 / log P ^ (100 : ℕ)) / log P ^ (2 : ℕ) :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hlogP_pos 2)
          (by rw [sq]; exact mul_le_mul_of_nonneg_left hlogP_le_logt hlogP_pos.le)
    _ = 1 / log P ^ (102 : ℕ) := by rw [div_div, ← pow_add]
lemma scaleHi_le_two_mul {P : ℝ} (hP : 0 ≤ P) (hlogP : 2 ≤ log P) : scaleHi P ≤ 2 * P := by
  unfold scaleHi; linarith [div_le_self hP (one_le_pow₀ (by linarith : (1 : ℝ) ≤ log P) (n := 100))]
private lemma continuousOn_div_log {P : ℝ} (hP : 0 < P) (hlogP : 0 < log P) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc P (scaleHi P))) :
    ContinuousOn (fun t => f t / (log t : ℂ)) (Set.Icc P (scaleHi P)) :=
  hf.div (Complex.continuous_ofReal.comp_continuousOn
    (Real.continuousOn_log.mono fun _ ht => (lt_of_lt_of_le hP ht.1).ne')) fun _ ht =>
      Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hlogP (Real.log_le_log hP ht.1)).ne'
private lemma integral_div_log_sub_le {P B : ℝ} (hP : 2 ≤ P) (hlogP : 2 ≤ log P) (hB : 0 ≤ B)
    {f : ℝ → ℂ} (hf_cont : ContinuousOn f (Set.Icc P (scaleHi P)))
    (hf_ub : ∀ t ∈ Set.Icc P (scaleHi P), ‖f t‖ ≤ B) :
    ‖(∫ t in P..scaleHi P, f t / (log t : ℂ)) - (log P : ℂ)⁻¹ * ∫ t in P..scaleHi P, f t‖ ≤
      B * scaleLen P / log P ^ (102 : ℕ) := by
  have hP_pos : 0 < P := zero_lt_two.trans_le hP
  have hlogP_pos : 0 < log P := zero_lt_two.trans_le hlogP
  have hle := P_le_scaleHi hP_pos.le hlogP_pos
  have hcont2 : ContinuousOn (fun t => (log P : ℂ)⁻¹ * f t) (Set.Icc P (scaleHi P)) :=
    continuousOn_const.mul hf_cont
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    ((continuousOn_div_log hP_pos hlogP_pos hf_cont).intervalIntegrable_of_Icc hle)
    (hcont2.intervalIntegrable_of_Icc hle)]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := P) (b := scaleHi P)
    (C := B / log P ^ (102 : ℕ))
    (f := fun t => f t / (log t : ℂ) - (log P : ℂ)⁻¹ * f t) fun t ht => by
      rw [Set.uIoc_of_le hle] at ht
      rw [show f t / (log t : ℂ) - (log P : ℂ)⁻¹ * f t =
          f t * ((1 / log t - 1 / log P : ℝ) : ℂ) by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (hf_ub t ⟨ht.1.le, ht.2⟩) (inv_log_sub_bound hP hlogP ht.1.le ht.2)
        (abs_nonneg _) hB).trans_eq (by ring)
  rw [abs_scaleHi_sub hP_pos hlogP_pos] at hbd; exact hbd.trans_eq (by ring)
private lemma card_err_le_half {C₁ P : ℝ} (hP : 0 ≤ P) (hlogP : 0 < log P)
    (hP_large : 2 * (C₁ + 1) ≤ log P ^ (99 : ℕ)) :
    (C₁ + 1) * P / log P ^ (200 : ℕ) ≤ (scaleLen P / log P) / 2 := by
  have hM₀_eq : scaleLen P / log P = P / log P ^ (101 : ℕ) := by
    unfold scaleLen; rw [div_div, ← pow_succ]
  rw [hM₀_eq, show log P ^ (200 : ℕ) = log P ^ (101 : ℕ) * log P ^ (99 : ℕ) by rw [← pow_add],
    show (C₁ + 1) * P / (log P ^ (101 : ℕ) * log P ^ (99 : ℕ)) =
      (P / log P ^ (101 : ℕ)) * ((C₁ + 1) / log P ^ (99 : ℕ)) by ring]
  have h2 : (C₁ + 1) / log P ^ (99 : ℕ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (pow_pos hlogP 99) (by norm_num)]; linarith only [hP_large]
  nlinarith only [h2, show (0 : ℝ) ≤ P / log P ^ (101 : ℕ) by positivity]
/-- Prime count in `primeWindow P` deduced from `Proposition1_12_i` at `N = M = 0`. -/
lemma primeWindow_card_approx {C₁ P : ℝ} (hP : 2 ≤ P) (hlogP : 2 ≤ log P)
    (h12_0 : ‖(∑ _p ∈ primeWindow P, (1 : ℂ)) -
      ∫ t in P..scaleHi P, (1 : ℂ) / (log t : ℂ)‖ ≤ C₁ * P / log P ^ (200 : ℕ)) :
    |((primeWindow P).card : ℝ) - scaleLen P / log P| ≤ (C₁ + 1) * P / log P ^ (200 : ℕ) := by
  have hP_pos : 0 < P := zero_lt_two.trans_le hP
  have hlogP_pos : 0 < log P := zero_lt_two.trans_le hlogP
  have hint_diff := integral_div_log_sub_le (f := fun _ => (1 : ℂ)) hP hlogP zero_le_one
    continuousOn_const fun _ _ => by simp
  rw [intervalIntegral.integral_const, Complex.real_smul, scaleHi_sub, mul_one,
    show (log P : ℂ)⁻¹ * (scaleLen P : ℂ) = ((scaleLen P / log P : ℝ) : ℂ) by push_cast; ring,
    show (1 : ℝ) * scaleLen P / log P ^ (102 : ℕ) = P / log P ^ (202 : ℕ) by
      unfold scaleLen; rw [one_mul, div_div, ← pow_add]] at hint_diff
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h12_0
  have htri := (norm_add_le _ _).trans (add_le_add h12_0 hint_diff)
  rw [sub_add_sub_cancel, ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at htri
  have hpow202 : P / log P ^ (202 : ℕ) ≤ P / log P ^ (200 : ℕ) := div_le_div_of_nonneg_left
    hP_pos.le (pow_pos hlogP_pos 200) (pow_le_pow_right₀ (by linarith) (by omega))
  linarith only [htri, hpow202, show C₁ * P / log P ^ (200 : ℕ) + P / log P ^ (200 : ℕ) =
    (C₁ + 1) * P / log P ^ (200 : ℕ) by ring]
/-- Transfer from weighted prime sum estimate to empirical expectation vs average integral. -/
lemma primeAvgC_sub_integral_le {C₁ P B E : ℝ} {f : ℝ → ℂ}
    (hC₁ : 0 < C₁) (hP : 2 ≤ P) (hlogP : 2 ≤ log P) (hB : 0 ≤ B)
    (hP_large : 2 * (C₁ + 1) ≤ log P ^ (99 : ℕ))
    (hcard : |((primeWindow P).card : ℝ) - scaleLen P / log P| ≤ (C₁ + 1) * P / log P ^ (200 : ℕ))
    (hf_cont : ContinuousOn f (Set.Icc P (scaleHi P)))
    (hf_ub : ∀ t ∈ Set.Icc P (scaleHi P), ‖f t‖ ≤ B)
    (hsum : ‖(∑ p ∈ primeWindow P, f (p : ℝ)) -
      ∫ t in P..scaleHi P, f t / (log t : ℂ)‖ ≤ E) :
    ‖primeAvgC P (fun p => f (p : ℝ)) -
      (scaleLen P : ℂ)⁻¹ * ∫ t in P..scaleHi P, f t‖ ≤
      (2 * log P ^ (101 : ℕ) / P) * E + (2 * C₁ + 4) * B / log P ^ (99 : ℕ) := by
  have hP_pos : 0 < P := zero_lt_two.trans_le hP
  have hlogP_pos : 0 < log P := zero_lt_two.trans_le hlogP
  have hlen_pos : 0 < scaleLen P := by unfold scaleLen; positivity
  have hle := P_le_scaleHi hP_pos.le hlogP_pos
  set M₀ : ℝ := scaleLen P / log P
  have hM₀_eq : M₀ = P / log P ^ (101 : ℕ) := by
    dsimp [M₀]; unfold scaleLen; rw [div_div, ← pow_succ]
  have hM₀_pos : 0 < M₀ := div_pos hlen_pos hlogP_pos
  have hcard_lo : M₀ / 2 ≤ ((primeWindow P).card : ℝ) := by
    linarith only [(abs_le.mp hcard).1, card_err_le_half hP_pos.le hlogP_pos hP_large]
  have hcard_pos : (0 : ℝ) < ((primeWindow P).card : ℝ) := by linarith only [hM₀_pos, hcard_lo]
  set S : ℂ := ∑ p ∈ primeWindow P, f (p : ℝ); set Intf : ℂ := ∫ t in P..scaleHi P, f t
  have hS_approx : ‖S - (log P : ℂ)⁻¹ * Intf‖ ≤ E + B * scaleLen P / log P ^ (102 : ℕ) := by
    have h := norm_add_le (S - ∫ t in P..scaleHi P, f t / (log t : ℂ))
      ((∫ t in P..scaleHi P, f t / (log t : ℂ)) - (log P : ℂ)⁻¹ * Intf)
    rw [sub_add_sub_cancel] at h
    linarith only [h, hsum, integral_div_log_sub_le hP hlogP hB hf_cont hf_ub]
  have hIntf_norm : ‖Intf‖ ≤ B * scaleLen P := by
    simpa [abs_scaleHi_sub hP_pos hlogP_pos] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := P) (b := scaleHi P) (C := B)
        (f := f) fun t ht => hf_ub t <| by rw [Set.uIoc_of_le hle] at ht; exact ⟨ht.1.le, ht.2⟩
  have hM₀_C : (M₀ : ℂ)⁻¹ * (log P : ℂ)⁻¹ = (scaleLen P : ℂ)⁻¹ := by
    dsimp [M₀]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hlen_pos.ne', Complex.ofReal_ne_zero.mpr hlogP_pos.ne']
  have hinv_card_le : ((primeWindow P).card : ℝ)⁻¹ ≤ 2 * log P ^ (101 : ℕ) / P :=
    (inv_anti₀ (by positivity) hcard_lo).trans_eq (by rw [hM₀_eq]; field_simp)
  have hterm1 : ‖((primeWindow P).card : ℂ)⁻¹ * (S - (log P : ℂ)⁻¹ * Intf)‖ ≤
      (2 * log P ^ (101 : ℕ) / P) * E + 2 * B / log P ^ (101 : ℕ) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have h2 : (2 * log P ^ (101 : ℕ) / P) * (B * scaleLen P / log P ^ (102 : ℕ)) =
        2 * B / log P ^ (101 : ℕ) := by
      unfold scaleLen; field_simp [hP_pos.ne', (pow_pos hlogP_pos 100).ne',
        (pow_pos hlogP_pos 101).ne', (pow_pos hlogP_pos 102).ne']
    linarith only [mul_le_mul hinv_card_le hS_approx (norm_nonneg _) (by positivity), h2]
  have hterm2 : ‖(((primeWindow P).card : ℂ)⁻¹ - (M₀ : ℂ)⁻¹) * ((log P : ℂ)⁻¹ * Intf)‖ ≤
      (2 * C₁ + 2) * B / log P ^ (99 : ℕ) := by
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogP_pos,
      show ((primeWindow P).card : ℂ)⁻¹ - (M₀ : ℂ)⁻¹ =
        (((M₀ - ((primeWindow P).card : ℝ)) / (((primeWindow P).card : ℝ) * M₀) : ℝ) : ℂ) by
        rw [inv_sub_inv (by exact_mod_cast hcard_pos.ne') (by exact_mod_cast hM₀_pos.ne')]
        push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_sub_comm,
      abs_of_pos (mul_pos hcard_pos hM₀_pos)]
    calc _ ≤ (((C₁ + 1) * P / log P ^ (200 : ℕ)) / ((M₀ / 2) * M₀)) * (M₀ * B) :=
          mul_le_mul (div_le_div₀ (by positivity) hcard (by positivity)
              (mul_le_mul_of_nonneg_right hcard_lo hM₀_pos.le))
            ((mul_le_mul_of_nonneg_left hIntf_norm (by positivity)).trans_eq
              (by dsimp [M₀]; ring)) (by positivity) (by positivity)
      _ = (2 * C₁ + 2) * B / log P ^ (99 : ℕ) := by
          rw [hM₀_eq]; field_simp [hP_pos.ne', (pow_pos hlogP_pos 101).ne',
            (pow_pos hlogP_pos 200).ne', (pow_pos hlogP_pos 99).ne']
  have h2B : 2 * B / log P ^ (101 : ℕ) ≤ 2 * B / log P ^ (99 : ℕ) := div_le_div_of_nonneg_left
    (by positivity) (pow_pos hlogP_pos 99) (pow_le_pow_right₀ (by linarith) (by omega))
  rw [show primeAvgC P (fun p => f (p : ℝ)) - (scaleLen P : ℂ)⁻¹ * Intf =
      ((primeWindow P).card : ℂ)⁻¹ * (S - (log P : ℂ)⁻¹ * Intf) +
      (((primeWindow P).card : ℂ)⁻¹ - (M₀ : ℂ)⁻¹) * ((log P : ℂ)⁻¹ * Intf) by
    unfold primeAvgC; rw [← hM₀_C]; ring]
  linarith only [norm_add_le (((primeWindow P).card : ℂ)⁻¹ * (S - (log P : ℂ)⁻¹ * Intf))
    ((((primeWindow P).card : ℂ)⁻¹ - (M₀ : ℂ)⁻¹) * ((log P : ℂ)⁻¹ * Intf)), hterm1, hterm2, h2B,
    show 2 * B / log P ^ (99 : ℕ) + (2 * C₁ + 2) * B / log P ^ (99 : ℕ) =
      (2 * C₁ + 4) * B / log P ^ (99 : ℕ) by ring]
/-! ## Part 4: Bundled Setup, Small-Distance Probability, and Oscillatory Corollaries -/
/-- Bundled equidistribution and scale-largeness assumptions at scale `P` and parameter `ε`. -/
structure CovSetup (ε C₁ C₂ P : ℝ) : Prop where
  hε_pos : 0 < ε
  hε_lt : ε < 1
  hC₁_pos : 0 < C₁
  hC₂_pos : 0 < C₂
  hP_ge2 : 2 ≤ P
  hlogP_ge : 10 ≤ log P
  hcard_small : 2 * (C₁ + 1) ≤ log P ^ (99 : ℕ)
  hP_card_pos : 2 * log P ^ (101 : ℕ) ≤ P
  hEq1_absorb : 4 * C₁ + 4 ≤ log P ^ (49 : ℕ)
  hEq2_absorb : (2 * C₂ + 2 * C₁ + 4) * bumpConst ≤ log P ^ (59 : ℕ)
  hcoeff_absorb :
    20 * log (log P) + log P ^ ((3 : ℝ) / 2 - ε / 10) ≤ log P ^ ((3 : ℝ) / 2 - ε / 20)
  hN0_log : 2 * log P ^ ((1 : ℝ) / 500) ≤ log P ^ ((1 : ℝ) / 100)
  hN0_ge : 16 ≤ log P ^ ((1 : ℝ) / 1000)
  hequid_i : ∀ (N M : ℝ) (j : ℕ), 1 ≤ j →
    |N| ≤ exp (log P ^ ((3 : ℝ) / 2 - ε / 20)) →
    |M| ≤ exp (log P ^ ((3 : ℝ) / 2 - ε / 20)) →
    ‖(∑ p ∈ primeWindow P, eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)) -
      ∫ t in P..scaleHi P, eChar (N / t + M / t ^ j) / (log t : ℂ)‖ ≤
    C₁ * P / log P ^ (200 : ℕ)
  hequid_ii : ∀ (N M B : ℝ) (j : ℕ) (W : ℝ → ℝ → ℂ), 1 ≤ j →
    |N| ≤ exp (log P ^ ((3 : ℝ) / 2 - ε / 20)) →
    |M| ≤ exp (log P ^ ((3 : ℝ) / 2 - ε / 20)) →
    SmoothPeriodic2D W B →
    ‖(∑ p ∈ primeWindow P, W (N / (p : ℝ)) (M / (p : ℝ) ^ j)) -
      ∫ t in P..scaleHi P, W (N / t) (M / t ^ j) / (log t : ℂ)‖ ≤
    C₂ * B * P / log P ^ (200 : ℕ)
/-- Existence of a threshold `P₀` above which `CovSetup ε C₁ C₂ P` holds. -/
theorem exists_covSetup {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (h12i : Proposition1_12_i) (h12ii : Proposition1_12_ii) :
    ∃ C₁ C₂ P₀ : ℝ, ∀ P : ℝ, P₀ ≤ P → CovSetup ε C₁ C₂ P := by
  obtain ⟨C₁, hC₁, h1⟩ := h12i (ε / 20) 200 1 (by linarith) (by norm_num) one_pos
  obtain ⟨C₂, hC₂, h2⟩ := h12ii (ε / 20) 200 1 (by linarith) (by norm_num) one_pos
  obtain ⟨X₁, _, hX₁⟩ := mul_log_add_le_rpow_eventually
    (α := (3 : ℝ) / 2 - ε / 20) (C := 40) (D := 0) (by linarith)
  obtain ⟨X₂, _, hX₂⟩ := mul_rpow_le_rpow_eventually
    (a := (3 : ℝ) / 2 - ε / 10) (b := (3 : ℝ) / 2 - ε / 20) (C := 2) (by linarith)
  obtain ⟨X₃, _, hX₃⟩ :=
    mul_rpow_le_rpow_eventually (a := 1 / 500) (b := 1 / 100) (C := 2) (by norm_num)
  obtain ⟨X₄, _, hX₄⟩ :=
    mul_rpow_le_rpow_eventually (a := 0) (b := 1 / 1000) (C := 16) (by norm_num)
  obtain ⟨X₅, _, hX₅⟩ :=
    mul_log_add_le_rpow_eventually (α := 1 / 102) (C := 2) (D := 0) (by norm_num)
  set L₀ := max (max (max X₁ X₂) (max X₃ X₄))
    (max (max 10 (2 * (C₁ + 1))) (max (4 * C₁ + 4) ((2 * C₂ + 2 * C₁ + 4) * bumpConst)))
  refine ⟨C₁, C₂, max (max (exp L₀) X₅) 4, fun P hP => ?_⟩
  have hP2 : 2 ≤ P := by linarith [hP, le_max_right (max (exp L₀) X₅) 4]
  have hlogP_ge_L0 : L₀ ≤ log P := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _)
      (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hP)
  simp only [L₀, max_le_iff] at hlogP_ge_L0
  rcases hlogP_ge_L0 with
    ⟨⟨⟨hX₁_le, hX₂_le⟩, ⟨hX₃_le, hX₄_le⟩⟩, ⟨⟨hlogP10, h99⟩, ⟨h49, h59⟩⟩⟩
  have hlogP_pos : 0 < log P := lt_of_lt_of_le (by norm_num) hlogP10
  have hP_card_pos : 2 * log P ^ (101 : ℕ) ≤ P := by
    have h5 := hX₅ P (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hP)
    rw [add_zero] at h5
    have hpow := pow_le_pow_left₀ hlogP_pos.le (by linarith : log P ≤ P ^ ((1 : ℝ) / 102)) 101
    rw [← Real.rpow_natCast (P ^ ((1 : ℝ) / 102)) 101, ← Real.rpow_mul (by linarith),
      show ((1 : ℝ) / 102) * (101 : ℕ) = 101 / 102 by norm_num] at hpow
    have hP102 : 2 ≤ P ^ ((1 : ℝ) / 102) := le_trans (by linarith) h5
    have hsplit : P ^ ((101 : ℝ) / 102) * P ^ ((1 : ℝ) / 102) = P := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    nlinarith [Real.rpow_pos_of_pos (show 0 < P by linarith) ((101 : ℝ) / 102)]
  have hhi_le := scaleHi_le_two_mul (by linarith : 0 ≤ P) (by linarith)
  have hP_le_hi := P_le_scaleHi (by linarith : 0 ≤ P) hlogP_pos
  refine ⟨hε0, hε1, hC₁, hC₂, hP2, hlogP10,
    le_trans h99 (le_self_pow₀ (by linarith) (by omega)), hP_card_pos,
    le_trans h49 (le_self_pow₀ (by linarith) (by omega)),
    le_trans h59 (le_self_pow₀ (by linarith) (by omega)),
    by linarith only [hX₁ (log P) hX₁_le, hX₂ (log P) hX₂_le], hX₃ (log P) hX₃_le,
    by simpa using hX₄ (log P) hX₄_le,
    fun N M j hj hN hM => by
      simpa [primeWindow, Real.rpow_natCast] using h1 P P (scaleHi P) N M j hP2 le_rfl
        hP_le_hi hhi_le hj (by simpa using hN) (by simpa using hM),
    fun N M B j W hj hN hM hW => by
      simpa [primeWindow, Real.rpow_natCast] using h2 P P (scaleHi P) N M B j W hP2 le_rfl
        hP_le_hi hhi_le hj (by simpa using hN) (by simpa using hM) hW⟩
lemma CovSetup.card_approx {ε C₁ C₂ P : ℝ} (hs : CovSetup ε C₁ C₂ P) :
    |((primeWindow P).card : ℝ) - scaleLen P / log P| ≤ (C₁ + 1) * P / log P ^ (200 : ℕ) := by
  have h0 := hs.hequid_i 0 0 1 le_rfl (by simp only [abs_zero]; positivity)
    (by simp only [abs_zero]; positivity)
  simp only [zero_div, add_zero, eChar_zero] at h0
  exact primeWindow_card_approx hs.hP_ge2 (by linarith [hs.hlogP_ge]) h0
lemma CovSetup.primeWindow_nonempty {ε C₁ C₂ P : ℝ} (hs : CovSetup ε C₁ C₂ P) :
    (primeWindow P).Nonempty := by
  rw [← Finset.card_pos]
  have hlogP_pos : 0 < log P := lt_of_lt_of_le (by norm_num) hs.hlogP_ge
  have hM₀_ge2 : 2 ≤ scaleLen P / log P := by
    rw [show scaleLen P / log P = P / log P ^ (101 : ℕ) by
      unfold scaleLen; rw [div_div, ← pow_succ]]
    exact (le_div_iff₀ (pow_pos hlogP_pos 101)).mpr hs.hP_card_pos
  have herr := card_err_le_half (by linarith [hs.hP_ge2] : 0 ≤ P) hlogP_pos hs.hcard_small
  exact_mod_cast (by linarith only [(abs_le.mp hs.card_approx).1, herr, hM₀_ge2] :
    (0 : ℝ) < (primeWindow P).card)
/-- **Equation (3.9)**: expectation vs integral for `e(N'/p + M'/p^j)`. -/
lemma CovSetup.avg_eChar_approx {ε C₁ C₂ P N M : ℝ} {j : ℕ} (hs : CovSetup ε C₁ C₂ P)
    (hj : 1 ≤ j)
    (hN : |N| ≤ exp (log P ^ ((3 : ℝ) / 2 - ε / 20)))
    (hM : |M| ≤ exp (log P ^ ((3 : ℝ) / 2 - ε / 20))) :
    ‖primeAvgC P (fun p => eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)) -
      (scaleLen P : ℂ)⁻¹ * ∫ t in P..scaleHi P, eChar (N / t + M / t ^ j)‖ ≤
      1 / log P ^ (50 : ℕ) := by
  have hP_pos : 0 < P := by linarith [hs.hP_ge2]
  have hlogP_pos : 0 < log P := by linarith [hs.hlogP_ge]
  have hf_cont : ContinuousOn (fun t : ℝ => eChar (N / t + M / t ^ j)) (Set.Icc P (scaleHi P)) := by
    unfold eChar
    refine Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn ?_))
    exact (continuousOn_const.div continuousOn_id fun _ ht => (lt_of_lt_of_le hP_pos ht.1).ne').add
      (continuousOn_const.div (continuousOn_id.pow j)
        fun _ ht => pow_ne_zero j (lt_of_lt_of_le hP_pos ht.1).ne')
  have h := primeAvgC_sub_integral_le hs.hC₁_pos hs.hP_ge2 (by linarith [hs.hlogP_ge])
    zero_le_one hs.hcard_small hs.card_approx hf_cont
    (fun _ _ => by simp [norm_eChar]) (hs.hequid_i N M j hj hN hM)
  rw [show (2 * log P ^ (101 : ℕ) / P) * (C₁ * P / log P ^ (200 : ℕ)) +
      (2 * C₁ + 4) * 1 / log P ^ (99 : ℕ) = (4 * C₁ + 4) / log P ^ (99 : ℕ) by
    rw [show log P ^ (200 : ℕ) = log P ^ (101 : ℕ) * log P ^ (99 : ℕ) by rw [← pow_add]]
    field_simp [hP_pos.ne', (pow_pos hlogP_pos 99).ne', (pow_pos hlogP_pos 101).ne']; ring] at h
  exact h.trans (mul_inv_logP_pow_le (by linarith [hs.hlogP_ge]) hs.hEq1_absorb (by omega))
/-- **Equation (3.8)** applied to `periodicBump η` in the second coordinate. -/
lemma CovSetup.avg_periodicBump_approx {ε C₁ C₂ P M η : ℝ} {j : ℕ} (hs : CovSetup ε C₁ C₂ P)
    (hj : 1 ≤ j) (hη : 0 < η) (hη5 : η ≤ 1 / 5)
    (hM : |M| ≤ exp (log P ^ ((3 : ℝ) / 2 - ε / 20))) :
    |primeAvg P (fun p => periodicBump η (M / (p : ℝ) ^ j)) -
      (scaleLen P)⁻¹ * ∫ t in P..scaleHi P, periodicBump η (M / t ^ j)| ≤
      1 / (η ^ 3 * log P ^ (40 : ℕ)) := by
  have hP_pos : 0 < P := by linarith [hs.hP_ge2]
  have hlogP_pos : 0 < log P := by linarith [hs.hlogP_ge]
  let W : ℝ → ℝ → ℂ := fun _ y => (periodicBump η y : ℂ)
  have hW := smoothPeriodic2D_periodicBump_snd hη hη5
  let f : ℝ → ℂ := fun t => (periodicBump η (M / t ^ j) : ℂ)
  have hf_cont : ContinuousOn f (Set.Icc P (scaleHi P)) :=
    Complex.continuous_ofReal.comp_continuousOn
      ((contDiff_periodicBump hη hη5).continuous.comp_continuousOn
        (continuousOn_const.div (continuousOn_id.pow j)
          fun _ ht => pow_ne_zero j (lt_of_lt_of_le hP_pos ht.1).ne'))
  have h := primeAvgC_sub_integral_le hs.hC₁_pos hs.hP_ge2 (by linarith [hs.hlogP_ge])
    hW.nonneg_B hs.hcard_small hs.card_approx hf_cont
    (fun t _ => by simpa [W, f] using hW.bound_y 0 (by omega) 0 (M / t ^ j))
    (hs.hequid_ii 0 M (bumpConst / η ^ 3) j W hj (by simp only [abs_zero]; positivity) hM hW)
  rw [primeAvgC_ofReal P _, show (∫ t in P..scaleHi P, f t) =
      Complex.ofReal (∫ t in P..scaleHi P, periodicBump η (M / t ^ j)) from
      intervalIntegral.integral_ofReal,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs,
    show (2 * log P ^ (101 : ℕ) / P) * (C₂ * (bumpConst / η ^ 3) * P / log P ^ (200 : ℕ)) +
        (2 * C₁ + 4) * (bumpConst / η ^ 3) / log P ^ (99 : ℕ) =
        ((2 * C₂ + 2 * C₁ + 4) * bumpConst) / (η ^ 3 * log P ^ (99 : ℕ)) by
      rw [show log P ^ (200 : ℕ) = log P ^ (101 : ℕ) * log P ^ (99 : ℕ) by rw [← pow_add]]
      field_simp [hP_pos.ne', (pow_pos hη 3).ne', (pow_pos hlogP_pos 99).ne',
        (pow_pos hlogP_pos 101).ne']; ring] at h
  refine h.trans ?_
  rw [show log P ^ (99 : ℕ) = log P ^ (40 : ℕ) * log P ^ (59 : ℕ) by rw [← pow_add],
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hs.hEq2_absorb (by positivity : 0 ≤ η ^ 3 * log P ^ 40)]
/-- For `t ∈ [P, scaleHi P]` and `k ≤ 2 * √(log P)`, `(t / P)^k ≤ 2` (when `log P ≥ 10`). -/
lemma ratio_pow_le_two {P t : ℝ} {k : ℕ} (hP : 2 ≤ P) (hlogP : 10 ≤ log P)
    (ht1 : 0 ≤ t) (ht2 : t ≤ scaleHi P) (hk : (k : ℝ) ≤ 2 * Real.sqrt (log P)) :
    (t / P) ^ k ≤ 2 := by
  have hP_pos : 0 < P := by linarith
  have hlogP_pos : 0 < log P := by linarith
  have hratio : t / P ≤ 1 + 1 / log P ^ (100 : ℕ) := by
    rw [div_le_iff₀ hP_pos]; unfold scaleHi at ht2
    linarith only [ht2, show (1 + 1 / log P ^ (100 : ℕ)) * P = P + P / log P ^ (100 : ℕ) by ring]
  have hpow_le : (t / P) ^ k ≤ exp ((k : ℝ) / log P ^ (100 : ℕ)) :=
    calc (t / P) ^ k ≤ (exp (1 / log P ^ (100 : ℕ))) ^ k := pow_le_pow_left₀
          (div_nonneg ht1 hP_pos.le)
          (le_trans hratio (by linarith [Real.add_one_le_exp (1 / log P ^ (100 : ℕ))])) k
      _ = exp ((k : ℝ) / log P ^ (100 : ℕ)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hexp_le : (k : ℝ) / log P ^ (100 : ℕ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (pow_pos hlogP_pos 100) (by norm_num)]
    have hsqrt : Real.sqrt (log P) ≤ log P := by
      simpa [Real.sqrt_sq hlogP_pos.le] using Real.sqrt_le_sqrt (by nlinarith : log P ≤ log P ^ 2)
    nlinarith only [hk, hsqrt,
      pow_le_pow_right₀ (by linarith : 1 ≤ log P) (by omega : 2 ≤ 100), hlogP]
  have hexp_half : exp ((1 : ℝ) / 2) ≤ 2 := by
    have hsq : (exp ((1 : ℝ) / 2)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [sq, ← Real.exp_add, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num]
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
  exact hpow_le.trans ((Real.exp_le_exp.mpr hexp_le).trans hexp_half)
private lemma hasDerivAt_c_div_pow (C : ℝ) (k : ℕ) (hk : 1 ≤ k) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun x : ℝ => C / x ^ k) (-((k : ℝ) * C / t ^ (k + 1))) t := by
  refine ((hasDerivAt_const t C).div (hasDerivAt_pow k t) (pow_ne_zero k ht)).congr_deriv ?_
  have hsub : t ^ (k - 1) * t = t ^ k := by cases k with | zero => omega | succ m => simp [pow_succ]
  rw [zero_mul, zero_sub, neg_div, neg_inj,
    div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero k ht)) (pow_ne_zero (k + 1) ht), pow_succ, sq]
  calc C * ((k : ℝ) * t ^ (k - 1)) * (t ^ k * t) = (t ^ (k - 1) * t) * t ^ k * ((k : ℝ) * C) := by
        ring
    _ = (k : ℝ) * C * (t ^ k * t ^ k) := by rw [hsub]; ring
/-- Average integral of `periodicBump η (M / t^j)` over `[P, scaleHi P]` is at most `16 * η`. -/
lemma avg_integral_periodicBump_le {P M η : ℝ} {j : ℕ}
    (hP : 2 ≤ P) (hlogP : 10 ≤ log P) (hj1 : 1 ≤ j) (hj_hi : (j : ℝ) ≤ Real.sqrt (log P))
    (hη : 0 < η) (hη5 : η ≤ 1 / 5) (hM_lo : P ^ j * log P ^ (1000 : ℕ) ≤ M) :
    (scaleLen P)⁻¹ * ∫ t in P..scaleHi P, periodicBump η (M / t ^ j) ≤ 16 * η := by
  have hP_pos : 0 < P := zero_lt_two.trans_le hP
  have hlogP_pos : 0 < log P := lt_of_lt_of_le (by norm_num) hlogP
  have hlen_pos : 0 < scaleLen P := by unfold scaleLen; positivity
  have hle := P_le_scaleHi hP_pos.le hlogP_pos
  let h : ℝ → ℝ := fun t => M / t ^ j; let h' : ℝ → ℝ := fun t => -((j : ℝ) * M / t ^ (j + 1))
  have hh_deriv : ∀ t ∈ Set.uIcc P (scaleHi P), HasDerivAt h (h' t) t := fun t ht =>
    hasDerivAt_c_div_pow M j hj1 (lt_of_lt_of_le hP_pos ((Set.uIcc_of_le hle ▸ ht).1)).ne'
  have hh'_cont : ContinuousOn h' (Set.uIcc P (scaleHi P)) := (Set.uIcc_of_le hle).symm ▸
    (continuousOn_const.div (continuousOn_id.pow (j + 1))
      fun _ ht => pow_ne_zero (j + 1) (lt_of_lt_of_le hP_pos ht.1).ne').neg
  have hbump_cont : Continuous (periodicBump η) := (contDiff_periodicBump hη hη5).continuous
  set dLo : ℝ := (j : ℝ) * M / (2 * P ^ (j + 1)); set dHi : ℝ := (j : ℝ) * M / P ^ (j + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le (mul_pos (pow_pos hP_pos j) (pow_pos hlogP_pos 1000)) hM_lo
  have hderiv_bounds : ∀ t ∈ Set.Icc P (scaleHi P), dLo ≤ -h' t ∧ -h' t ≤ dHi := fun t ht => by
    have ht_pos : 0 < t := lt_of_lt_of_le hP_pos ht.1
    have hsqrt1 : 1 ≤ Real.sqrt (log P) := (Real.le_sqrt zero_le_one hlogP_pos.le).mpr (by linarith)
    have hr := ratio_pow_le_two (k := j + 1) hP hlogP ht_pos.le ht.2 (by push_cast; linarith)
    rw [div_pow, div_le_iff₀ (pow_pos hP_pos (j + 1))] at hr; dsimp [h', dLo, dHi]; rw [neg_neg]
    exact ⟨div_le_div_of_nonneg_left (by positivity) (pow_pos ht_pos (j + 1)) hr,
      div_le_div_of_nonneg_left (by positivity) (pow_pos hP_pos (j + 1))
        (pow_le_pow_left₀ hP_pos.le ht.1 (j + 1))⟩
  have hcomp_cont : ContinuousOn (fun t => periodicBump η (h t)) (Set.Icc P (scaleHi P)) :=
    hbump_cont.comp_continuousOn <| continuousOn_const.div (continuousOn_id.pow j)
      fun _ ht => pow_ne_zero j (lt_of_lt_of_le hP_pos ht.1).ne'
  have hneg_cont : ContinuousOn (fun t => -h' t) (Set.Icc P (scaleHi P)) :=
    (hh'_cont.mono (by rw [Set.uIcc_of_le hle])).neg
  have hstep1 : dLo * ∫ t in P..scaleHi P, periodicBump η (h t) ≤
      ∫ u in h (scaleHi P)..h P, periodicBump η u := by
    have hsub := intervalIntegral.integral_deriv_smul_comp hh_deriv hh'_cont hbump_cont
    simp only [smul_eq_mul, Function.comp_apply] at hsub
    rw [intervalIntegral.integral_symm (h P) (h (scaleHi P)), ← hsub,
      ← intervalIntegral.integral_neg,
      ← show ∫ t in P..scaleHi P, (-h' t) * periodicBump η (h t) =
          ∫ t in P..scaleHi P, -(h' t * periodicBump η (h t)) from
        intervalIntegral.integral_congr fun t _ => by ring,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hle
      ((hcomp_cont.const_mul dLo).intervalIntegrable_of_Icc hle)
      ((hneg_cont.mul hcomp_cont).intervalIntegrable_of_Icc hle)
      fun t ht => mul_le_mul_of_nonneg_right (hderiv_bounds t ht).1 (periodicBump_nonneg η _)
  have hdiff_eq : h P - h (scaleHi P) = ∫ t in P..scaleHi P, -h' t := by
    rw [intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hh_deriv hh'_cont.intervalIntegrable]; ring
  have hconst_int : ∀ c : ℝ, c * scaleLen P = ∫ _t in P..scaleHi P, c := fun c => by
    rw [intervalIntegral.integral_const, smul_eq_mul, scaleHi_sub, mul_comm]
  have hdiff_lo : dLo * scaleLen P ≤ h P - h (scaleHi P) := by
    rw [hdiff_eq, hconst_int]; exact intervalIntegral.integral_mono_on hle intervalIntegrable_const
      (hneg_cont.intervalIntegrable_of_Icc hle) fun t ht => (hderiv_bounds t ht).1
  have hdiff_hi : h P - h (scaleHi P) ≤ dHi * scaleLen P := by
    rw [hdiff_eq, hconst_int]; exact intervalIntegral.integral_mono_on hle
      (hneg_cont.intervalIntegrable_of_Icc hle) intervalIntegrable_const
      fun t ht => (hderiv_bounds t ht).2
  have hdiff_ge2 : 2 ≤ h P - h (scaleHi P) := by
    have hfrac : log P ^ (900 : ℕ) ≤ (M / P ^ j) / log P ^ (100 : ℕ) := by
      rw [le_div_iff₀ (pow_pos hlogP_pos 100), mul_comm, ← pow_add,
        show (100 : ℕ) + 900 = 1000 by norm_num, le_div_iff₀ (pow_pos hP_pos j)]; linarith
    have h1 : 2 ≤ dLo * scaleLen P := by
      dsimp [dLo]; unfold scaleLen
      rw [pow_succ, show (j : ℝ) * M / (2 * (P ^ j * P)) * (P / log P ^ (100 : ℕ)) =
        ((j : ℝ) / 2) * ((M / P ^ j) / log P ^ (100 : ℕ)) by
        field_simp [hP_pos.ne', (pow_pos hP_pos j).ne', (pow_pos hlogP_pos 100).ne']]
      nlinarith only [show (1 : ℝ) ≤ j by exact_mod_cast hj1, hfrac,
        (by linarith : (4 : ℝ) ≤ log P).trans (le_self_pow₀ (n := 900) (by linarith) (by omega))]
    linarith only [h1, hdiff_lo]
  have hcombine : ∫ u in h (scaleHi P)..h P, periodicBump η u ≤ (dLo * scaleLen P) * (16 * η) :=
    (integral_periodicBump_le hη hη5 (by linarith only [hdiff_ge2])).trans <| by
      have h2d : h P - h (scaleHi P) + 2 ≤ 2 * (dHi * scaleLen P) := by
        linarith only [hdiff_ge2, hdiff_hi]
      calc (h P - h (scaleHi P) + 2) * (4 * η) ≤ (2 * (dHi * scaleLen P)) * (4 * η) := by gcongr
        _ = (dLo * scaleLen P) * (16 * η) := by dsimp [dHi, dLo]; ring
  rw [inv_mul_le_iff₀ hlen_pos]
  exact le_of_mul_le_mul_left (show dLo * ∫ t in P..scaleHi P, periodicBump η (h t) ≤
    dLo * (scaleLen P * (16 * η)) by linarith only [hstep1, hcombine]) (by dsimp [dLo]; positivity)
/-- **Equations (3.10) and (3.11)**: small-distance probability bound
`ℙ(distZ(M / p^j) ≤ 1 / √N₀) ≤ 17 / √N₀` for `1 ≤ N₀ ≤ (log P)^20`. -/
lemma CovSetup.prob_distZ_small {ε C₁ C₂ P M : ℝ} {j N₀ : ℕ} (hs : CovSetup ε C₁ C₂ P)
    (hj1 : 1 ≤ j) (hj_hi : (j : ℝ) ≤ Real.sqrt (log P))
    (hN0_lo : 1 ≤ N₀) (hN0_hi : (N₀ : ℝ) ≤ log P ^ (20 : ℕ))
    (hM_lo : P ^ j * log P ^ (1000 : ℕ) ≤ M)
    (hM_hi : M ≤ exp (log P ^ ((3 : ℝ) / 2 - ε / 10))) :
    primeAvg P (fun p => if distZ (M / (p : ℝ) ^ j) ≤ (Real.sqrt N₀)⁻¹ then (1 : ℝ) else 0) ≤
      17 / Real.sqrt N₀ := by
  have hlogP_pos : 0 < log P := lt_of_lt_of_le (by norm_num) hs.hlogP_ge
  set η : ℝ := (Real.sqrt N₀)⁻¹
  have hN0_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (by omega : 0 < N₀)
  have hη_pos : 0 < η := inv_pos.mpr (Real.sqrt_pos.mpr hN0_pos)
  rw [show 17 / Real.sqrt N₀ = 17 * η by dsimp [η]; ring]
  by_cases hη5 : η ≤ 1 / 5
  · have hpt : primeAvg P (fun p => if distZ (M / (p : ℝ) ^ j) ≤ η then (1 : ℝ) else 0) ≤
        primeAvg P (fun p => periodicBump η (M / (p : ℝ) ^ j)) := primeAvg_le_primeAvg fun p _ => by
      split_ifs with h
      · rw [periodicBump_eq_one_of_distZ_le hη_pos h]
      · exact periodicBump_nonneg η _
    have hM_abs : |M| ≤ exp (log P ^ ((3 : ℝ) / 2 - ε / 20)) := by
      rw [abs_of_nonneg (le_trans (by have := hs.hP_ge2; positivity) hM_lo)]
      have hll : 0 ≤ 20 * log (log P) :=
        mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [hs.hlogP_ge]))
      exact hM_hi.trans (Real.exp_le_exp.mpr (by linarith only [hll, hs.hcoeff_absorb]))
    have herr_le : 1 / (η ^ 3 * log P ^ (40 : ℕ)) ≤ η := by
      rw [div_le_iff₀ (by positivity)]
      have hη4 : η ^ 4 = ((N₀ : ℝ) ^ 2)⁻¹ := by
        dsimp [η]
        rw [inv_pow, show Real.sqrt N₀ ^ 4 = (Real.sqrt N₀ ^ 2) ^ 2 by ring,
          Real.sq_sqrt hN0_pos.le]
      rw [show η * (η ^ 3 * log P ^ (40 : ℕ)) = η ^ 4 * log P ^ (40 : ℕ) by ring, hη4,
        inv_mul_eq_div, one_le_div (sq_pos_of_pos hN0_pos)]
      exact (pow_le_pow_left₀ hN0_pos.le hN0_hi 2).trans_eq (by rw [← pow_mul])
    linarith only [hpt, (abs_le.mp (hs.avg_periodicBump_approx hj1 hη_pos hη5 hM_abs)).2,
      avg_integral_periodicBump_le hs.hP_ge2 hs.hlogP_ge hj1 hj_hi hη_pos hη5 hM_lo, herr_le]
  · push Not at hη5
    have hle1 : primeAvg P (fun p => if distZ (M / (p : ℝ) ^ j) ≤ η then (1 : ℝ) else 0) ≤ 1 :=
      (primeAvg_le_primeAvg fun _ _ => by split_ifs <;> norm_num).trans_eq
        (primeAvg_const hs.primeWindow_nonempty 1)
    linarith only [hle1, hη5]
/-! ## Part 5: Oscillatory Integral Corollaries on `I = [P, scaleHi P]` -/
/-- First-derivative oscillatory integral bound on `[P, scaleHi P]` for `e(K / t)`. -/
lemma avg_integral_eChar_div_le {P K : ℝ} (hP : 2 ≤ P) (hlogP : 10 ≤ log P)
    (hK : P * log P ^ (1000 : ℕ) ≤ |K|) :
    ‖(scaleLen P : ℂ)⁻¹ * ∫ t in P..scaleHi P, eChar (K / t)‖ ≤ 3 / log P ^ (900 : ℕ) := by
  have hP_pos : 0 < P := zero_lt_two.trans_le hP
  have hlogP_pos : 0 < log P := lt_of_lt_of_le (by norm_num) hlogP
  have hlen_pos : 0 < scaleLen P := by unfold scaleLen; positivity
  have hle := P_le_scaleHi hP_pos.le hlogP_pos
  have hhi_le := scaleHi_le_two_mul hP_pos.le (by linarith)
  set lam : ℝ := log P ^ (1000 : ℕ) / (4 * P)
  let φ : ℝ → ℝ := fun t => K / t; let φ' : ℝ → ℝ := fun t => -K / t ^ 2
  let φ'' : ℝ → ℝ := fun t => 2 * K / t ^ 3
  have hφ : ∀ t ∈ Set.Icc P (scaleHi P), HasDerivAt φ (φ' t) t := fun t ht => by
    simpa only [pow_one] using (hasDerivAt_c_div_pow K 1 le_rfl
      (lt_of_lt_of_le hP_pos ht.1).ne').congr_deriv (by dsimp [φ']; ring)
  have hφ' : ∀ t ∈ Set.Icc P (scaleHi P), HasDerivAt φ' (φ'' t) t := fun t ht =>
    (hasDerivAt_c_div_pow (-K) 2 (by norm_num) (lt_of_lt_of_le hP_pos ht.1).ne').congr_deriv
      (by dsimp [φ'']; ring)
  have hφ''_sign : (∀ t ∈ Set.Icc P (scaleHi P), 0 ≤ φ'' t) ∨
      (∀ t ∈ Set.Icc P (scaleHi P), φ'' t ≤ 0) := by
    rcases le_or_gt 0 K with hK0 | hK0
    · exact Or.inl fun t ht => div_nonneg (by linarith) (pow_nonneg (le_trans hP_pos.le ht.1) 3)
    · exact Or.inr fun t ht =>
        div_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg (le_trans hP_pos.le ht.1) 3)
  have hφ'_lb : ∀ t ∈ Set.Icc P (scaleHi P), lam ≤ |φ' t| := fun t ht => by
    have ht_pos : 0 < t := lt_of_lt_of_le hP_pos ht.1
    dsimp [φ', lam]; rw [abs_div, abs_neg, abs_pow, abs_of_pos ht_pos]
    calc _ = (P * log P ^ (1000 : ℕ)) / (4 * P ^ 2) := by field_simp
      _ ≤ |K| / (4 * P ^ 2) := div_le_div_of_nonneg_right hK (by positivity)
      _ ≤ |K| / t ^ 2 := div_le_div_of_nonneg_left (abs_nonneg K) (sq_pos_of_pos ht_pos)
          (by nlinarith only [ht_pos, le_trans ht.2 hhi_le, hP_pos])
  have hosc := oscillatory_first_deriv hle (by dsimp [lam]; positivity) hφ hφ'
    (continuousOn_const.div (continuousOn_id.pow 3)
      fun _ ht => pow_ne_zero 3 (lt_of_lt_of_le hP_pos ht.1).ne') hφ''_sign hφ'_lb
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlen_pos]
  calc (scaleLen P)⁻¹ * ‖∫ t in P..scaleHi P, eChar (K / t)‖
      ≤ (scaleLen P)⁻¹ * (2 / (Real.pi * lam)) :=
        mul_le_mul_of_nonneg_left hosc (inv_nonneg.mpr hlen_pos.le)
    _ = (8 / Real.pi) / log P ^ (900 : ℕ) := by
        unfold scaleLen; dsimp [lam]
        rw [show log P ^ (1000 : ℕ) = log P ^ (100 : ℕ) * log P ^ (900 : ℕ) by rw [← pow_add]]
        field_simp [hP_pos.ne', Real.pi_ne_zero, (pow_pos hlogP_pos 100).ne',
          (pow_pos hlogP_pos 900).ne']; ring
    _ ≤ 3 / log P ^ (900 : ℕ) :=
        div_le_div_of_nonneg_right ((div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three]))
          (pow_nonneg hlogP_pos.le 900)
/-- Second-derivative oscillatory integral bound for `e(A_c / t + B_c / t^j)` on `I`. -/
lemma avg_integral_eChar_two_terms_le {P A_c B_c : ℝ} {j : ℕ}
    (hP : 2 ≤ P) (hlogP : 10 ≤ log P)
    (hj2 : 2 ≤ j) (hj_hi : (j : ℝ) ≤ Real.sqrt (log P))
    (hB : P ^ j * log P ^ (1000 : ℕ) ≤ |B_c|) :
    ‖(scaleLen P : ℂ)⁻¹ * ∫ t in P..scaleHi P, eChar (A_c / t + B_c / t ^ j)‖ ≤
      50 / log P ^ (400 : ℕ) := by
  have hP_pos : 0 < P := zero_lt_two.trans_le hP
  have hlogP_pos : 0 < log P := lt_of_lt_of_le (by norm_num) hlogP
  set Δ : ℝ := 1 / log P ^ (100 : ℕ); set c : ℝ := (1 + Δ)⁻¹
  have hc_pos : 0 < c := by dsimp [c, Δ]; positivity
  have hc_ge_half : 1 / 2 ≤ c := by
    have hΔ1 : Δ ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (pow_nonneg hlogP_pos.le 100)
    dsimp [c]; rw [one_div, inv_le_inv₀ (by norm_num) (by positivity)]; linarith
  have hc_le1 : c ≤ 1 := inv_le_one_of_one_le₀
    (by dsimp [Δ]; linarith [show (0 : ℝ) ≤ 1 / log P ^ (100 : ℕ) by positivity])
  set a : ℝ := A_c / P; set b : ℝ := B_c / P ^ j
  have hcov : (∫ t in P..scaleHi P, eChar (A_c / t + B_c / t ^ j)) =
      (P : ℂ) * ∫ s in c..1, ((1 / s ^ 2 : ℝ) : ℂ) * eChar (a * s + b * s ^ j) := by
    let u : ℝ → ℝ := fun s => P / s; let u' : ℝ → ℝ := fun s => -P / s ^ 2
    let F : ℝ → ℂ := fun t => eChar (A_c / t + B_c / t ^ j)
    have hpos_img : ∀ t ∈ u '' Set.uIcc c 1, t ≠ 0 := fun t ⟨s, hs, h⟩ =>
      h ▸ (div_pos hP_pos (lt_of_lt_of_le hc_pos (Set.uIcc_of_le hc_le1 ▸ hs).1)).ne'
    have hsub := intervalIntegral.integral_deriv_smul_comp' (a := c) (b := 1) (f := u) (f' := u')
      (g := F) (fun s hs => by
        rw [Set.uIcc_of_le hc_le1] at hs
        simpa only [pow_one] using (hasDerivAt_c_div_pow P 1 le_rfl
          (lt_of_lt_of_le hc_pos hs.1).ne').congr_deriv (by dsimp [u']; ring))
      (by rw [Set.uIcc_of_le hc_le1]
          exact continuousOn_const.div (continuousOn_id.pow 2)
            fun _ hs => pow_ne_zero 2 (lt_of_lt_of_le hc_pos hs.1).ne')
      (Complex.continuous_exp.comp_continuousOn <| continuousOn_const.mul <|
        Complex.continuous_ofReal.comp_continuousOn <| (continuousOn_const.div continuousOn_id
          hpos_img).add (continuousOn_const.div (continuousOn_id.pow j)
          fun t ht => pow_ne_zero j (hpos_img t ht)))
    rw [show u c = scaleHi P by dsimp [u, c, Δ]; unfold scaleHi; field_simp
        [hP_pos.ne', (pow_pos hlogP_pos 100).ne'],
      show u 1 = P by dsimp [u]; simp, intervalIntegral.integral_symm P (scaleHi P)] at hsub
    rw [show ∫ t in P..scaleHi P, F t = -(∫ s in c..1, u' s • (F ∘ u) s) by
        simpa using (congr_arg Neg.neg hsub).symm,
      ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs_ne := (lt_of_lt_of_le hc_pos (Set.uIcc_of_le hc_le1 ▸ hs).1).ne'
    simp only [Function.comp_apply, Complex.real_smul, F, u, u', a, b]
    rw [show A_c / (P / s) + B_c / (P / s) ^ j = A_c / P * s + B_c / P ^ j * s ^ j by
      rw [div_pow]; field_simp [hP_pos.ne', hs_ne, (pow_pos hP_pos j).ne', pow_ne_zero j hs_ne]]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hs_ne]
  let φ : ℝ → ℝ := fun s => a * s + b * s ^ j
  let φ' : ℝ → ℝ := fun s => a + (j : ℝ) * b * s ^ (j - 1)
  let φ'' : ℝ → ℝ := fun s => (j : ℝ) * ((j - 1 : ℕ) : ℝ) * b * s ^ (j - 2)
  let g : ℝ → ℝ := fun s => 1 / s ^ 2; let g' : ℝ → ℝ := fun s => -2 / s ^ 3
  have hφ''_sign : (∀ s ∈ Set.Icc c 1, 0 ≤ φ'' s) ∨ (∀ s ∈ Set.Icc c 1, φ'' s ≤ 0) :=
    (le_or_gt 0 b).elim
      (fun hb => Or.inl fun s hs => by have := le_trans hc_pos.le hs.1; dsimp [φ'']; positivity)
      (fun hb => Or.inr fun s hs => mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (by positivity) hb.le) (pow_nonneg (le_trans hc_pos.le hs.1) _))
  set mu : ℝ := log P ^ (1000 : ℕ); have hmu_pos : 0 < mu := pow_pos hlogP_pos 1000
  have hφ''_lb : ∀ s ∈ Set.Icc c 1, mu ≤ |φ'' s| := fun s hs => by
    have hs_pos : 0 < s := lt_of_lt_of_le hc_pos hs.1
    dsimp [φ'']; rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg j),
      abs_of_nonneg (Nat.cast_nonneg (j - 1)), abs_pow, abs_of_pos hs_pos]
    have hb_lb : mu ≤ |b| := by
      dsimp [b, mu]; rw [abs_div, abs_pow, abs_of_pos hP_pos, le_div_iff₀ (pow_pos hP_pos j)]
      linarith only [hB]
    have hinv_le : (1 + Δ) ^ (j - 2) ≤ 2 := by
      have h := ratio_pow_le_two (P := P) (t := scaleHi P) (k := j - 2) hP hlogP
        (by unfold scaleHi; positivity) le_rfl (by
          have : ((j - 2 : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le j 2
          linarith [Real.sqrt_nonneg (log P)])
      rwa [show scaleHi P / P = 1 + Δ by unfold scaleHi; dsimp [Δ]; field_simp [hP_pos.ne']] at h
    have hs_pow_ge : 1 / 2 ≤ s ^ (j - 2) := le_trans
      (by dsimp [c]; rw [inv_pow, one_div]; exact inv_anti₀ (by positivity) hinv_le)
      (pow_le_pow_left₀ hc_pos.le hs.1 (j - 2))
    rw [show (j : ℝ) * ((j - 1 : ℕ) : ℝ) * |b| * s ^ (j - 2) =
      |b| * ((j : ℝ) * ((j - 1 : ℕ) : ℝ) * s ^ (j - 2)) by ring]
    have hj_prod : 2 ≤ (j : ℝ) * ((j - 1 : ℕ) : ℝ) := by
      nlinarith only [show (2 : ℝ) ≤ j by exact_mod_cast hj2,
        show (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) by exact_mod_cast (by omega : 1 ≤ j - 1)]
    have hj_s : 1 ≤ (j : ℝ) * ((j - 1 : ℕ) : ℝ) * s ^ (j - 2) := by
      nlinarith only [hj_prod, hs_pow_ge]
    nlinarith only [hb_lb, hmu_pos, hj_s]
  have hosc := oscillatory_second_deriv_weighted (φ := φ) (φ' := φ') (φ'' := φ'') (g := g)
    (g' := g') hc_le1 (by linarith only [hc_ge_half]) hmu_pos (by norm_num : (0 : ℝ) ≤ 4)
    (by norm_num : (0 : ℝ) ≤ 16)
    (fun s _ => (((hasDerivAt_id s).const_mul a).fun_add
      ((hasDerivAt_pow j s).const_mul b)).congr_deriv (by dsimp [φ']; simp; ring))
    (fun s _ => ((hasDerivAt_const s a).fun_add
      ((hasDerivAt_pow (j - 1) s).const_mul ((j : ℝ) * b))).congr_deriv
      (by dsimp [φ'']; rw [show j - 1 - 1 = j - 2 by omega]; ring))
    (by unfold φ''; fun_prop) hφ''_sign hφ''_lb
    (fun s hs => (hasDerivAt_c_div_pow 1 2 (by norm_num)
      (lt_of_lt_of_le hc_pos hs.1).ne').congr_deriv (by dsimp [g']; ring))
    (continuousOn_const.div (continuousOn_id.pow 3)
      fun _ hs => pow_ne_zero 3 (lt_of_lt_of_le hc_pos hs.1).ne')
    (fun s hs => by
      have hs_pos := lt_of_lt_of_le hc_pos hs.1
      dsimp [g]; rw [abs_of_pos (div_pos one_pos (sq_pos_of_pos hs_pos)),
        div_le_iff₀ (sq_pos_of_pos hs_pos)]
      nlinarith only [le_trans hc_ge_half hs.1])
    (fun s hs => by
      have hs_pos := lt_of_lt_of_le hc_pos hs.1
      dsimp [g']; rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow,
        abs_of_pos hs_pos, div_le_iff₀ (pow_pos hs_pos 3)]
      nlinarith only [pow_le_pow_left₀ (by norm_num) (le_trans hc_ge_half hs.1) 3])
  rw [show Real.sqrt mu = log P ^ (500 : ℕ) by dsimp [mu]; rw [show log P ^ (1000 : ℕ) =
    (log P ^ (500 : ℕ)) ^ 2 by rw [← pow_mul], Real.sqrt_sq (pow_nonneg hlogP_pos.le 500)]] at hosc
  have hpi : (4 * 4 + 2 * 16 : ℝ) / Real.pi ≤ 34 :=
    (div_le_iff₀ Real.pi_pos).mpr (by linarith only [Real.pi_gt_three])
  have hosc50 := hosc.trans (div_le_div_of_nonneg_right (by linarith only [hpi] :
    4 * 4 + (4 * 4 + 2 * 16) / Real.pi ≤ 50) (pow_nonneg hlogP_pos.le 500))
  rw [hcov, norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hP_pos, abs_of_pos (by unfold scaleLen; positivity), ← mul_assoc,
    show (scaleLen P)⁻¹ * P = log P ^ (100 : ℕ) by
      unfold scaleLen; field_simp [hP_pos.ne', (pow_pos hlogP_pos 100).ne']]
  exact (mul_le_mul_of_nonneg_left hosc50 (pow_nonneg hlogP_pos.le 100)).trans_eq (by
    rw [mul_div_assoc',
      show log P ^ (500 : ℕ) = log P ^ (100 : ℕ) * log P ^ (400 : ℕ) by rw [← pow_add]]
    field_simp [(pow_pos hlogP_pos 100).ne', (pow_pos hlogP_pos 400).ne'])
/-! ## Part 6: Mean Bounds, Product Expansion, and Proposition 3.2 (i)–(iv) -/
private lemma one_le_abs_intCast {z : ℤ} (hz : z ≠ 0) : (1 : ℝ) ≤ |(z : ℝ)| := by
  exact_mod_cast Int.one_le_abs hz
private lemma norm_fourier_coeff1_le_one {r : ℤ} (hr : r ≠ 0) :
    ‖(1 : ℂ) / (2 * Real.pi * Complex.I * (r : ℂ))‖ ≤ 1 := by
  have hr1 := one_le_abs_intCast hr
  rw [norm_div, norm_one, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
    Complex.norm_intCast, div_le_one (by positivity)]
  nlinarith only [Real.pi_gt_three, hr1]
private lemma norm_fourier_coeff2_le_one {r s : ℤ} (hr : r ≠ 0) (hs : s ≠ 0) :
    ‖(1 : ℂ) / (4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ))‖ ≤ 1 := by
  have hr1 := one_le_abs_intCast hr; have hs1 := one_le_abs_intCast hs
  rw [norm_div, norm_one, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    Complex.norm_intCast, Complex.norm_intCast, div_le_one (by positivity)]
  nlinarith only [show 9 ≤ Real.pi ^ 2 by nlinarith only [Real.pi_gt_three],
    show 1 ≤ |(r : ℝ)| * |(s : ℝ)| by nlinarith only [hr1, hs1]]
private lemma norm_fourier_coeff_res_le_one {k : ℤ} {a b : ℕ}
    (hk : k ≠ 0) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ‖(1 : ℂ) / (4 * Real.pi ^ 2 * (k : ℂ) ^ 2 * (a : ℂ) * (b : ℂ))‖ ≤ 1 := by
  have hk1 := one_le_abs_intCast hk
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  rw [norm_div, norm_one, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
    norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    Complex.norm_intCast, Complex.norm_natCast, Complex.norm_natCast, div_le_one (by positivity)]
  have hpi2 : 9 ≤ Real.pi ^ 2 := by nlinarith only [Real.pi_gt_three]
  have hk2 : 1 ≤ |(k : ℝ)| ^ 2 := by nlinarith only [hk1]
  nlinarith only [hpi2, show 1 ≤ |(k : ℝ)| ^ 2 * ((a : ℝ) * (b : ℝ)) by
    nlinarith only [hk2, show 1 ≤ (a : ℝ) * (b : ℝ) by nlinarith only [ha1, hb1]]]
private lemma card_S_idx_le (N₀ : ℕ) {B : ℝ} (hN0 : (N₀ : ℝ) ≤ B) (hB1 : 1 ≤ B) :
    (((Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).filter (· ≠ 0)).card : ℝ) ≤ 3 * B := by
  have hsub := Finset.card_filter_le (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)) (· ≠ 0)
  have hcard : (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).card = 2 * N₀ + 1 := by
    simp [Int.card_Icc]; omega
  have hle' : (((Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).filter (· ≠ 0)).card : ℝ) ≤
      2 * (N₀ : ℝ) + 1 := by exact_mod_cast (hcard ▸ hsub)
  linarith only [hle', hN0, hB1]
private lemma norm_double_sum_le {ι : Type*} (S : Finset ι) (f : ι → ι → ℂ) {C : ℝ}
    (hf : ∀ r ∈ S, ∀ s ∈ S, ‖f r s‖ ≤ C) :
    ‖∑ r ∈ S, ∑ s ∈ S, f r s‖ ≤ (S.card : ℝ) * ((S.card : ℝ) * C) := by
  refine le_trans (norm_sum_le _ _) ?_
  calc ∑ r ∈ S, ‖∑ s ∈ S, f r s‖
      ≤ ∑ r ∈ S, ((S.card : ℝ) * C) := Finset.sum_le_sum fun r hr =>
        le_trans (norm_sum_le _ _) (by simpa using Finset.sum_le_sum fun s hs => hf r hr s hs)
    _ = (S.card : ℝ) * ((S.card : ℝ) * C) := by simp
/-- Helper: if `|k| ≤ (log P)^20` and `0 ≤ M ≤ exp((log P)^(3/2 - ε/10))`, then
`|k * M| ≤ exp((log P)^(3/2 - ε/20))`. -/
lemma CovSetup.mul_le_exp_target {ε C₁ C₂ P M : ℝ} {k : ℤ} (hs : CovSetup ε C₁ C₂ P)
    (hk : |(k : ℝ)| ≤ log P ^ (20 : ℕ))
    (hM0 : 0 ≤ M) (hM : M ≤ exp (log P ^ ((3 : ℝ) / 2 - ε / 10))) :
    |(k : ℝ) * M| ≤ exp (log P ^ ((3 : ℝ) / 2 - ε / 20)) := by
  have hlogP_pos : 0 < log P := by linarith [hs.hlogP_ge]
  rw [abs_mul, abs_of_nonneg hM0]
  have hk_exp : |(k : ℝ)| ≤ exp (20 * log (log P)) := by
    rwa [show log P ^ (20 : ℕ) = exp (20 * log (log P)) by
      rw [← Real.exp_log (pow_pos hlogP_pos 20), Real.log_pow]; norm_num] at hk
  calc |(k : ℝ)| * M
      ≤ exp (20 * log (log P)) * exp (log P ^ ((3 : ℝ) / 2 - ε / 10)) :=
        mul_le_mul hk_exp hM hM0 (Real.exp_pos _).le
    _ = exp (20 * log (log P) + log P ^ ((3 : ℝ) / 2 - ε / 10)) := (Real.exp_add _ _).symm
    _ ≤ exp (log P ^ ((3 : ℝ) / 2 - ε / 20)) := Real.exp_le_exp.mpr hs.hcoeff_absorb
private lemma floor_pow20_props {P : ℝ} (hlogP : 10 ≤ log P) :
    let N₀ := ⌊log P ^ (20 : ℕ)⌋₊
    (N₀ : ℝ) ≤ log P ^ (20 : ℕ) ∧ 1 ≤ N₀ ∧ (19 / 20 : ℝ) * log P ^ (10 : ℕ) ≤ Real.sqrt N₀ := by
  have hlogP_pos : 0 < log P := lt_of_lt_of_le (by norm_num) hlogP
  set N₀ : ℕ := ⌊log P ^ (20 : ℕ)⌋₊
  have hN0_hi : (N₀ : ℝ) ≤ log P ^ (20 : ℕ) := Nat.floor_le (pow_nonneg hlogP_pos.le 20)
  have hge100 : 100 ≤ log P ^ (20 : ℕ) :=
    (by nlinarith only [hlogP] : 100 ≤ log P ^ 2).trans (pow_le_pow_right₀ (by linarith) (by omega))
  have hN0_lo : log P ^ (20 : ℕ) - 1 < (N₀ : ℝ) := Nat.sub_one_lt_floor _
  have hN0_ge1 : 1 ≤ N₀ := by exact_mod_cast (by linarith only [hN0_lo, hge100] : (1 : ℝ) ≤ N₀)
  have hN0_pos : (0 : ℝ) < N₀ := by exact_mod_cast (by omega : 0 < N₀)
  have hsqrt19 : (19 / 20 : ℝ) * log P ^ (10 : ℕ) ≤ Real.sqrt N₀ := by
    have hsq : ((19 / 20 : ℝ) * log P ^ (10 : ℕ)) ^ 2 ≤ (Real.sqrt N₀) ^ 2 := by
      rw [mul_pow, ← pow_mul, Real.sq_sqrt hN0_pos.le]; norm_num; linarith only [hN0_lo, hge100]
    nlinarith only [hsq, pow_nonneg hlogP_pos.le 10, Real.sqrt_nonneg N₀]
  exact ⟨hN0_hi, hN0_ge1, hsqrt19⟩
private lemma sawtooth_err_split {N₀ : ℕ} (hN0 : 1 ≤ N₀) (x : ℝ) :
    ‖((1 / 2 - Int.fract x : ℝ) : ℂ) - sawtoothFourierSum N₀ x‖ ≤
      2 * (if distZ x ≤ (Real.sqrt N₀)⁻¹ then (1 : ℝ) else 0) + 2 / Real.sqrt N₀ := by
  have hN0_pos : (0 : ℝ) < N₀ := by exact_mod_cast (by omega : 0 < N₀)
  have hsqrt : 0 < Real.sqrt N₀ := Real.sqrt_pos.mpr hN0_pos
  have h := sawtooth_fourier_bound_split hN0 (inv_pos.mpr hsqrt) x
  rwa [show (N₀ : ℝ) * (Real.sqrt N₀)⁻¹ = Real.sqrt N₀ by
    field_simp [hsqrt.ne']; exact (Real.sq_sqrt hN0_pos.le).symm] at h
private noncomputable def nzIcc (N : ℕ) : Finset ℤ :=
  (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (· ≠ 0)
private lemma mem_nzIcc {N : ℕ} {k : ℤ} : k ∈ nzIcc N ↔ (-(N : ℤ) ≤ k ∧ k ≤ N) ∧ k ≠ 0 := by
  simp [nzIcc, Finset.mem_filter, Finset.mem_Icc]
private noncomputable def covAvgInt (P A B : ℝ) (j : ℕ) : ℂ :=
  (scaleLen P : ℂ)⁻¹ * ∫ t in P..scaleHi P, eChar (A / t + B / t ^ j)
private noncomputable def covTerm (P N M : ℝ) (j : ℕ) (r s : ℤ) : ℂ :=
  (1 / (4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ))) * covAvgInt P ((r : ℝ) * N) ((s : ℝ) * M) j
private noncomputable def covMain (P N M : ℝ) (j N₀ : ℕ) : ℂ :=
  -(∑ r ∈ nzIcc N₀, ∑ s ∈ nzIcc N₀, covTerm P N M j r s)
private lemma mul_inv_pow10_le (k : ℕ) {P C : ℝ} {a b : ℕ} (hlogP : 10 ≤ log P) (hab : a ≤ b)
    (hk : k ≤ b - a) (hC : C ≤ (10 : ℝ) ^ k) : C / log P ^ b ≤ 1 / log P ^ a :=
  mul_inv_logP_pow_le (by linarith)
    ((hC.trans (pow_le_pow_left₀ (by norm_num) hlogP k)).trans (pow_le_pow_right₀ (by linarith) hk))
    hab
private lemma abs_cast_le_of_mem_nzIcc {N : ℕ} {B : ℝ} {r : ℤ} (hr : r ∈ nzIcc N)
    (h : (N : ℝ) ≤ B) : |(r : ℝ)| ≤ B :=
  (abs_le.mpr ⟨by exact_mod_cast (mem_nzIcc.mp hr).1.1,
    by exact_mod_cast (mem_nzIcc.mp hr).1.2⟩).trans h
private lemma abs_le_norm_sub_add (x : ℝ) (z : ℂ) : |x| ≤ ‖(x : ℂ) - z‖ + ‖z‖ := by
  simpa [Complex.norm_real, Real.norm_eq_abs] using norm_add_le ((x : ℂ) - z) z
private lemma nzIcc_card_le_three_mul (N : ℕ) : (nzIcc N).card ≤ 3 * N := by
  have h1 : (nzIcc N).card ≤ (Finset.Icc (-(N : ℤ)) (N : ℤ)).card := Finset.card_filter_le _ _
  have h2 : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by simp [Int.card_Icc]; omega
  rw [h2] at h1; rcases eq_or_ne N 0 with rfl | hN
  · have : nzIcc 0 = ∅ := by ext x; simp [mem_nzIcc]; omega
    simp [this]
  · omega
/-- **Equations (3.12)–(3.13)**: `|𝔼[1/2 - {M / p^j}]| ≤ 40 / (log P)^10`. -/
lemma CovSetup.mean_sawtooth_bound {ε C₁ C₂ P M : ℝ} {j : ℕ} (hs : CovSetup ε C₁ C₂ P)
    (hj1 : 1 ≤ j) (hj_hi : (j : ℝ) ≤ Real.sqrt (log P))
    (hM_lo : P ^ j * log P ^ (1000 : ℕ) ≤ M)
    (hM_hi : M ≤ exp (log P ^ ((3 : ℝ) / 2 - ε / 10))) :
    |primeAvg P (sawtoothAt M j)| ≤ 40 / log P ^ (10 : ℕ) := by
  have hlogP_pos : 0 < log P := lt_of_lt_of_le (by norm_num) hs.hlogP_ge
  have hM_nn : 0 ≤ M := le_trans (by have := hs.hP_ge2; positivity) hM_lo
  set N₀ : ℕ := ⌊log P ^ (20 : ℕ)⌋₊
  obtain ⟨hN0_hi, hN0_ge1, hsqrt19⟩ := floor_pow20_props hs.hlogP_ge
  have hdiff : ‖(primeAvg P (sawtoothAt M j) : ℂ) -
      primeAvgC P (fun p => sawtoothFourierSum N₀ (M / (p : ℝ) ^ j))‖ ≤ 36 / Real.sqrt N₀ := by
    rw [← primeAvgC_ofReal]; unfold primeAvgC sawtoothAt
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
    have hmul := mul_le_mul_of_nonneg_left
      ((norm_sum_le (primeWindow P) _).trans (Finset.sum_le_sum fun p _ =>
        sawtooth_err_split hN0_ge1 (M / (p : ℝ) ^ j)))
      (by positivity : (0 : ℝ) ≤ ((primeWindow P).card : ℝ)⁻¹)
    have hconst := primeAvg_const hs.primeWindow_nonempty (2 / Real.sqrt N₀)
    unfold primeAvg at hconst
    rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, hconst, mul_left_comm _ 2] at hmul
    change _ ≤ 2 * primeAvg P (fun p => if distZ (M / (p : ℝ) ^ j) ≤ (Real.sqrt N₀)⁻¹ then 1
        else 0) + 2 / Real.sqrt N₀ at hmul
    linarith only [hmul, hs.prob_distZ_small hj1 hj_hi hN0_ge1 hN0_hi hM_lo hM_hi,
      show 2 * (17 / Real.sqrt N₀) + 2 / Real.sqrt N₀ = 36 / Real.sqrt N₀ by ring]
  have hmain : ‖primeAvgC P (fun p => sawtoothFourierSum N₀ (M / (p : ℝ) ^ j))‖ ≤
      1 / log P ^ (10 : ℕ) := by
    have hswap : primeAvgC P (fun p => sawtoothFourierSum N₀ (M / (p : ℝ) ^ j)) =
        ∑ r ∈ nzIcc N₀, (1 / (2 * Real.pi * Complex.I * (r : ℂ))) *
          primeAvgC P (fun p => eChar ((0 : ℝ) / (p : ℝ) + ((r : ℝ) * M) / (p : ℝ) ^ j)) := by
      unfold primeAvgC sawtoothFourierSum; rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => by
        rw [zero_div, zero_add]; ring
    rw [hswap]
    have hterm : ∀ r ∈ nzIcc N₀, ‖(1 / (2 * Real.pi * Complex.I * (r : ℂ))) *
        primeAvgC P (fun p => eChar ((0 : ℝ) / (p : ℝ) + ((r : ℝ) * M) / (p : ℝ) ^ j))‖ ≤
        2 / log P ^ (50 : ℕ) := fun r hr => by
      have hr0 := (mem_nzIcc.mp hr).2
      have heq := hs.avg_eChar_approx (N := 0) (M := (r : ℝ) * M) (j := j) hj1
        (by simp only [abs_zero]; positivity)
        (hs.mul_le_exp_target (abs_cast_le_of_mem_nzIcc hr hN0_hi) hM_nn hM_hi)
      have hrM_lo : P ^ j * log P ^ (1000 : ℕ) ≤ |(r : ℝ) * M| := by
        rw [abs_mul, abs_of_nonneg hM_nn]; nlinarith only [one_le_abs_intCast hr0, hM_lo, hM_nn]
      have hint_bd : ‖(scaleLen P : ℂ)⁻¹ * ∫ t in P..scaleHi P,
          eChar ((0 : ℝ) / t + ((r : ℝ) * M) / t ^ j)‖ ≤ 1 / log P ^ (50 : ℕ) := by
        rcases eq_or_lt_of_le hj1 with rfl | hj2
        · simp only [zero_div, zero_add, pow_one]
          exact (avg_integral_eChar_div_le hs.hP_ge2 hs.hlogP_ge (by simpa using hrM_lo)).trans
            (mul_inv_pow10_le 1 hs.hlogP_ge (by omega) (by omega) (by norm_num))
        · exact (avg_integral_eChar_two_terms_le (A_c := 0) (B_c := (r : ℝ) * M)
            hs.hP_ge2 hs.hlogP_ge (by omega) hj_hi hrM_lo).trans
            (mul_inv_pow10_le 2 hs.hlogP_ge (by omega) (by omega) (by norm_num))
      have htri := (norm_add_le (primeAvgC P (fun p => eChar ((0 : ℝ) / (p : ℝ) +
            ((r : ℝ) * M) / (p : ℝ) ^ j)) - (scaleLen P : ℂ)⁻¹ * ∫ t in P..scaleHi P,
            eChar ((0 : ℝ) / t + ((r : ℝ) * M) / t ^ j))
          ((scaleLen P : ℂ)⁻¹ * ∫ t in P..scaleHi P,
            eChar ((0 : ℝ) / t + ((r : ℝ) * M) / t ^ j))).trans (add_le_add heq hint_bd)
      rw [sub_add_cancel] at htri; rw [norm_mul]
      refine (mul_le_mul (norm_fourier_coeff1_le_one hr0) ?_ (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
      linarith only [htri,
        show 1 / log P ^ (50 : ℕ) + 1 / log P ^ (50 : ℕ) = 2 / log P ^ (50 : ℕ) by ring]
    have hcard_S : ((nzIcc N₀).card : ℝ) ≤ 3 * log P ^ (20 : ℕ) :=
      card_S_idx_le N₀ hN0_hi (one_le_pow₀ (by linarith [hs.hlogP_ge]))
    calc ‖∑ r ∈ nzIcc N₀, _‖ ≤ ∑ r ∈ nzIcc N₀, ‖_‖ := norm_sum_le _ _
      _ ≤ (nzIcc N₀).card * (2 / log P ^ (50 : ℕ)) := by
          simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
      _ ≤ (3 * log P ^ (20 : ℕ)) * (2 / log P ^ (50 : ℕ)) :=
          mul_le_mul_of_nonneg_right hcard_S (by positivity)
      _ = 6 / log P ^ (30 : ℕ) := by
          rw [show log P ^ (50 : ℕ) = log P ^ (20 : ℕ) * log P ^ (30 : ℕ) by rw [← pow_add]]
          field_simp [(pow_pos hlogP_pos 20).ne', (pow_pos hlogP_pos 30).ne']; ring
      _ ≤ 1 / log P ^ (10 : ℕ) := mul_inv_pow10_le 1 hs.hlogP_ge (by omega) (by omega) (by norm_num)
  have h36 : 36 / Real.sqrt N₀ ≤ 39 / log P ^ (10 : ℕ) :=
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt19).trans
      ((div_le_div_iff₀ (by positivity) (pow_pos hlogP_pos 10)).mpr
        (by nlinarith [pow_pos hlogP_pos 10]))
  linarith only [abs_le_norm_sub_add (primeAvg P (sawtoothAt M j))
      (primeAvgC P (fun p => sawtoothFourierSum N₀ (M / (p : ℝ) ^ j))), hdiff, hmain, h36,
    show 39 / log P ^ (10 : ℕ) + 1 / log P ^ (10 : ℕ) = 40 / log P ^ (10 : ℕ) by ring]
/-- **Equation (3.14)**: truncated Fourier expansion of `𝔼[(1/2 - {N/p})(1/2 - {M/p^j})]`. -/
lemma CovSetup.prod_sawtooth_approx {ε C₁ C₂ P N M : ℝ} {j N₀ : ℕ} (hs : CovSetup ε C₁ C₂ P)
    (hj1 : 1 ≤ j) (hj_hi : (j : ℝ) ≤ Real.sqrt (log P))
    (hN0_lo : 1 ≤ N₀) (hN0_hi : (N₀ : ℝ) ≤ log P ^ (20 : ℕ))
    (hN_lo : P * log P ^ (1000 : ℕ) ≤ N)
    (hN_hi : N ≤ exp (log P ^ ((3 : ℝ) / 2 - ε / 10)))
    (hM_lo : P ^ j * log P ^ (1000 : ℕ) ≤ M)
    (hM_hi : M ≤ exp (log P ^ ((3 : ℝ) / 2 - ε / 10))) :
    ‖(primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M j p) : ℂ) -
      (-(∑ r ∈ (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).filter (· ≠ 0),
        ∑ s ∈ (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).filter (· ≠ 0),
          (1 / (4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ))) *
            ((scaleLen P : ℂ)⁻¹ *
              ∫ t in P..scaleHi P, eChar ((r : ℝ) * N / t + (s : ℝ) * M / t ^ j))))‖ ≤
      120 / Real.sqrt N₀ := by
  change ‖(primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M j p) : ℂ) -
    covMain P N M j N₀‖ ≤ 120 / Real.sqrt N₀
  have hlogP_pos : 0 < log P := lt_of_lt_of_le (by norm_num) hs.hlogP_ge
  have hN_nn : 0 ≤ N := le_trans (by have := hs.hP_ge2; positivity) hN_lo
  have hM_nn : 0 ≤ M := le_trans (by have := hs.hP_ge2; positivity) hM_lo
  have hN0_pos : (0 : ℝ) < N₀ := by exact_mod_cast (by omega : 0 < N₀)
  have hsqrt_pos : 0 < Real.sqrt N₀ := Real.sqrt_pos.mpr hN0_pos
  set Fp := primeAvgC P fun p =>
    sawtoothFourierSum N₀ (N / (p : ℝ)) * sawtoothFourierSum N₀ (M / (p : ℝ) ^ j)
  have hstep1 : ‖(primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M j p) : ℂ) - Fp‖ ≤
      108 / Real.sqrt N₀ := by
    rw [← primeAvgC_ofReal]; dsimp [Fp]; unfold primeAvgC
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
    have hpt : ∀ p ∈ primeWindow P, ‖((sawtoothAt N 1 p * sawtoothAt M j p : ℝ) : ℂ) -
        sawtoothFourierSum N₀ (N / (p : ℝ)) * sawtoothFourierSum N₀ (M / (p : ℝ) ^ j)‖ ≤
        5 * (if distZ (M / (p : ℝ) ^ j) ≤ (Real.sqrt N₀)⁻¹ then (1 : ℝ) else 0) +
        (if distZ (N / (p : ℝ)) ≤ (Real.sqrt N₀)⁻¹ then (1 : ℝ) else 0) +
        6 / Real.sqrt N₀ := fun p _ => by
      set x := N / (p : ℝ); set y := M / (p : ℝ) ^ j
      have hfy : ‖((1 / 2 - Int.fract y : ℝ) : ℂ)‖ ≤ 1 / 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        have := Int.fract_nonneg y; have := Int.fract_lt_one y; constructor <;> linarith
      rw [show ((sawtoothAt N 1 p * sawtoothAt M j p : ℝ) : ℂ) -
          sawtoothFourierSum N₀ x * sawtoothFourierSum N₀ y =
          sawtoothFourierSum N₀ x * (((1 / 2 - Int.fract y : ℝ) : ℂ) - sawtoothFourierSum N₀ y) +
          (((1 / 2 - Int.fract x : ℝ) : ℂ) - sawtoothFourierSum N₀ x) *
            ((1 / 2 - Int.fract y : ℝ) : ℂ) by
        unfold sawtoothAt; simp only [pow_one, x, y]; push_cast; ring]
      have ht1 : ‖sawtoothFourierSum N₀ x * (((1 / 2 - Int.fract y : ℝ) : ℂ) -
          sawtoothFourierSum N₀ y)‖ ≤ 5 * (if distZ y ≤ (Real.sqrt N₀)⁻¹ then (1 : ℝ) else 0) +
          5 / Real.sqrt N₀ := by
        rw [norm_mul]
        exact (mul_le_mul (norm_sawtoothFourierSum_le hN0_lo x) (sawtooth_err_split hN0_lo y)
          (norm_nonneg _) (by norm_num)).trans_eq (by ring)
      have ht2 : ‖(((1 / 2 - Int.fract x : ℝ) : ℂ) - sawtoothFourierSum N₀ x) *
          ((1 / 2 - Int.fract y : ℝ) : ℂ)‖ ≤ (if distZ x ≤ (Real.sqrt N₀)⁻¹ then (1 : ℝ) else 0) +
          1 / Real.sqrt N₀ := by
        rw [norm_mul]
        exact (mul_le_mul (sawtooth_err_split hN0_lo x) hfy
          (norm_nonneg _) (by positivity)).trans_eq (by ring)
      exact ((norm_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq (by ring)
    have hmul := mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hpt))
      (by positivity : (0 : ℝ) ≤ ((primeWindow P).card : ℝ)⁻¹)
    have hprobN := hs.prob_distZ_small (j := 1) (N₀ := N₀) le_rfl
      (by rw [Nat.cast_one, Real.le_sqrt zero_le_one hlogP_pos.le]; linarith [hs.hlogP_ge])
      hN0_lo hN0_hi (by simpa using hN_lo) hN_hi
    have hprobM := hs.prob_distZ_small hj1 hj_hi hN0_lo hN0_hi hM_lo hM_hi
    simp only [pow_one] at hprobN
    have hconst := primeAvg_const hs.primeWindow_nonempty (6 / Real.sqrt N₀)
    unfold primeAvg at hconst
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, mul_add, hconst,
      ← Finset.mul_sum, mul_left_comm _ 5] at hmul
    change _ ≤ 5 * primeAvg P (fun p => if distZ (M / (p : ℝ) ^ j) ≤ (Real.sqrt N₀)⁻¹ then 1
        else 0) + primeAvg P (fun p => if distZ (N / (p : ℝ)) ≤ (Real.sqrt N₀)⁻¹ then 1
        else 0) + 6 / Real.sqrt N₀ at hmul
    linarith only [hmul, hprobN, hprobM, (by ring :
      5 * (17 / Real.sqrt N₀) + 17 / Real.sqrt N₀ + 6 / Real.sqrt N₀ = 108 / Real.sqrt N₀)]
  have hexpand : Fp = -(∑ r ∈ nzIcc N₀, ∑ s ∈ nzIcc N₀,
      (1 / (4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ))) *
        primeAvgC P (fun p => eChar ((r : ℝ) * N / (p : ℝ) + (s : ℝ) * M / (p : ℝ) ^ j))) := by
    dsimp [Fp]; unfold primeAvgC
    have hpt_eq : ∀ p, sawtoothFourierSum N₀ (N / (p : ℝ)) *
        sawtoothFourierSum N₀ (M / (p : ℝ) ^ j) = -(∑ r ∈ nzIcc N₀, ∑ s ∈ nzIcc N₀,
          (1 / (4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ))) *
            eChar ((r : ℝ) * N / (p : ℝ) + (s : ℝ) * M / (p : ℝ) ^ j)) := fun p => by
      change (∑ r ∈ nzIcc N₀, eChar ((r : ℝ) * (N / (p : ℝ))) /
          (2 * Real.pi * Complex.I * (r : ℂ))) *
        (∑ s ∈ nzIcc N₀, eChar ((s : ℝ) * (M / (p : ℝ) ^ j)) /
          (2 * Real.pi * Complex.I * (s : ℂ))) = _
      simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      rw [← mul_div_assoc (r : ℝ), ← mul_div_assoc (s : ℝ), eChar_add, div_mul_div_comm,
        show (2 * Real.pi * Complex.I * (r : ℂ)) * (2 * Real.pi * Complex.I * (s : ℂ)) =
          -(4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ)) by
          rw [show (2 * Real.pi * Complex.I * (r : ℂ)) * (2 * Real.pi * Complex.I * (s : ℂ)) =
            4 * Real.pi ^ 2 * (Complex.I * Complex.I) * (r : ℂ) * (s : ℂ) by ring,
            Complex.I_mul_I]; ring, div_neg]; ring
    simp_rw [hpt_eq, Finset.sum_neg_distrib, mul_neg]; congr 1
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum]; ring
  have hstep2 : ‖Fp - covMain P N M j N₀‖ ≤ 12 / Real.sqrt N₀ := by
    rw [hexpand]; unfold covMain covTerm
    rw [show ∀ x y : ℂ, -x - -y = -(x - y) from fun _ _ => by ring, norm_neg,
      ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
    have hsum_le := norm_double_sum_le (nzIcc N₀) (fun r s =>
      (1 / (4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ))) *
        (primeAvgC P (fun p => eChar ((r : ℝ) * N / (p : ℝ) + (s : ℝ) * M / (p : ℝ) ^ j)) -
          covAvgInt P ((r : ℝ) * N) ((s : ℝ) * M) j)) fun r hr s hs_mem => by
      rw [norm_mul]
      exact (mul_le_mul (norm_fourier_coeff2_le_one (mem_nzIcc.mp hr).2 (mem_nzIcc.mp hs_mem).2)
        (hs.avg_eChar_approx hj1
          (hs.mul_le_exp_target (abs_cast_le_of_mem_nzIcc hr hN0_hi) hN_nn hN_hi)
          (hs.mul_le_exp_target (abs_cast_le_of_mem_nzIcc hs_mem hN0_hi) hM_nn hM_hi))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hcard_S : ((nzIcc N₀).card : ℝ) ≤ 3 * log P ^ (20 : ℕ) :=
      card_S_idx_le N₀ hN0_hi (one_le_pow₀ (by linarith [hs.hlogP_ge]))
    have hsqrt_le : Real.sqrt N₀ ≤ log P ^ (10 : ℕ) := by
      have hsq : Real.sqrt N₀ ^ 2 ≤ (log P ^ (10 : ℕ)) ^ 2 := by
        rw [Real.sq_sqrt hN0_pos.le, ← pow_mul]; exact hN0_hi
      nlinarith only [hsq, Real.sqrt_nonneg N₀, pow_nonneg hlogP_pos.le 10]
    have h9 : 9 / log P ^ (10 : ℕ) ≤ 9 / Real.sqrt N₀ :=
      div_le_div_of_nonneg_left (by norm_num) hsqrt_pos hsqrt_le
    have h9' : ‖∑ r ∈ nzIcc N₀, ∑ s ∈ nzIcc N₀, (1 / (4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ))) *
        (primeAvgC P (fun p => eChar ((r : ℝ) * N / (p : ℝ) + (s : ℝ) * M / (p : ℝ) ^ j)) -
          covAvgInt P ((r : ℝ) * N) ((s : ℝ) * M) j)‖ ≤ 9 / log P ^ (10 : ℕ) :=
      hsum_le.trans <| (mul_le_mul hcard_S (mul_le_mul_of_nonneg_right hcard_S
        (by positivity)) (by positivity) (by positivity)).trans_eq (by
          rw [show log P ^ (50 : ℕ) = log P ^ (20 : ℕ) * log P ^ (20 : ℕ) * log P ^ (10 : ℕ) by
            rw [← pow_add, ← pow_add]]
          field_simp [(pow_pos hlogP_pos 10).ne', (pow_pos hlogP_pos 20).ne']; ring)
    linarith only [h9, h9', div_le_div_of_nonneg_right (by norm_num : (9 : ℝ) ≤ 12) hsqrt_pos.le]
  have htri := norm_add_le ((primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M j p) : ℂ) - Fp)
    (Fp - covMain P N M j N₀)
  rw [sub_add_sub_cancel] at htri
  linarith only [htri, hstep1, hstep2,
    show (108 : ℝ) / Real.sqrt N₀ + 12 / Real.sqrt N₀ = 120 / Real.sqrt N₀ by ring]
/-- **Proposition 3.2(ii)**: if `0 ≤ N ≤ P / (log P)^1000` or `0 ≤ M ≤ P^j / (log P)^1000`,
then `|c_j(N, M)| ≤ 2 / (log P)^1000`. -/
theorem empCov_small {P N M : ℝ} {j : ℕ} (hP : 2 ≤ P) (hlogP : 2 ≤ log P)
    (hne : (primeWindow P).Nonempty) (hN0 : 0 ≤ N) (hM0 : 0 ≤ M)
    (hsmall : N ≤ P / log P ^ (1000 : ℕ) ∨ M ≤ P ^ j / log P ^ (1000 : ℕ)) :
    |empCov P j N M| ≤ 2 / log P ^ (1000 : ℕ) := by
  have hP_pos : 0 < P := zero_lt_two.trans_le hP
  have hlogP_pos : 0 < log P := zero_lt_two.trans_le hlogP
  set δ := 1 / log P ^ (1000 : ℕ)
  set X : ℕ → ℝ := fun p => Int.fract (N / (p : ℝ))
  set Y : ℕ → ℝ := fun p => Int.fract (M / (p : ℝ) ^ j)
  have hδ : 0 ≤ δ := by positivity
  have hfract_le : ∀ (Z : ℝ) (k : ℕ), 0 ≤ Z → Z ≤ P ^ k / log P ^ (1000 : ℕ) →
      ∀ p ∈ primeWindow P, Int.fract (Z / (p : ℝ) ^ k) ≤ δ := fun Z k hZ0 hZ p hp => by
    simp only [primeWindow, Finset.mem_filter, Finset.mem_Icc] at hp
    have hpP : P ≤ (p : ℝ) := le_trans (Nat.le_ceil P) (by exact_mod_cast hp.1.1)
    have hdiv : Z / (p : ℝ) ^ k ≤ δ := (div_le_div_of_nonneg_right hZ
      (pow_nonneg (hP_pos.le.trans hpP) k)).trans ((div_le_div_of_nonneg_left (by positivity)
        (pow_pos hP_pos k) (pow_le_pow_left₀ hP_pos.le hpP k)).trans_eq
        (by dsimp [δ]; field_simp [(pow_pos hP_pos k).ne']))
    have hlt1 : Z / (p : ℝ) ^ k < 1 := hdiv.trans_lt
      ((div_lt_one (pow_pos hlogP_pos 1000)).mpr (one_lt_pow₀ (by linarith) (by omega)))
    rwa [Int.fract_eq_self.mpr ⟨div_nonneg hZ0 (pow_nonneg (hP_pos.le.trans hpP) k), hlt1⟩]
  have hle : (∀ p ∈ primeWindow P, X p ≤ δ) ∨ (∀ p ∈ primeWindow P, Y p ≤ δ) := hsmall.imp
    (fun hN p hp => by simpa using hfract_le N 1 hN0 (by simpa using hN) p hp)
    (fun hM p hp => hfract_le M j hM0 hM p hp)
  have hprod_le : primeAvg P (fun p => X p * Y p) ≤ δ :=
    (primeAvg_le_primeAvg fun p hp => by
      rcases hle with h | h
      · simpa using mul_le_mul (h p hp) (Int.fract_lt_one _).le (Int.fract_nonneg _) hδ
      · simpa using mul_le_mul (Int.fract_lt_one _).le (h p hp) (Int.fract_nonneg _)
          zero_le_one).trans_eq (primeAvg_const hne δ)
  have hprod_nn : 0 ≤ primeAvg P (fun p => X p * Y p) := (primeAvg_const hne 0).symm.trans_le
    (primeAvg_le_primeAvg fun p _ => mul_nonneg (Int.fract_nonneg _) (Int.fract_nonneg _))
  have hX0 : 0 ≤ primeAvg P X :=
    (primeAvg_const hne 0).symm.trans_le (primeAvg_le_primeAvg fun _ _ => Int.fract_nonneg _)
  have hX1 : primeAvg P X ≤ 1 :=
    (primeAvg_le_primeAvg fun _ _ => (Int.fract_lt_one _).le).trans_eq (primeAvg_const hne 1)
  have hY0 : 0 ≤ primeAvg P Y :=
    (primeAvg_const hne 0).symm.trans_le (primeAvg_le_primeAvg fun _ _ => Int.fract_nonneg _)
  have hY1 : primeAvg P Y ≤ 1 :=
    (primeAvg_le_primeAvg fun _ _ => (Int.fract_lt_one _).le).trans_eq (primeAvg_const hne 1)
  have hmul_le : primeAvg P X * primeAvg P Y ≤ δ := by
    rcases hle with h | h
    · simpa using mul_le_mul ((primeAvg_le_primeAvg h).trans_eq (primeAvg_const hne δ)) hY1 hY0 hδ
    · simpa using mul_le_mul hX1 ((primeAvg_le_primeAvg h).trans_eq (primeAvg_const hne δ))
        hY0 zero_le_one
  unfold empCov empCovFn; rw [show 2 / log P ^ (1000 : ℕ) = 2 * δ by ring, abs_le]
  constructor <;> linarith only [hprod_le, hprod_nn, hmul_le, mul_nonneg hX0 hY0, hδ]
private lemma CovSetup.means_prod_le {ε C₁ C₂ P N M : ℝ} {j : ℕ} (hs : CovSetup ε C₁ C₂ P)
    (hj1 : 1 ≤ j) (hj_hi : (j : ℝ) ≤ Real.sqrt (log P)) (hN_lo : P * log P ^ (1000 : ℕ) ≤ N)
    (hN_hi : N ≤ exp (log P ^ ((3 : ℝ) / 2 - ε / 10))) (hM_lo : P ^ j * log P ^ (1000 : ℕ) ≤ M)
    (hM_hi : M ≤ exp (log P ^ ((3 : ℝ) / 2 - ε / 10))) :
    |primeAvg P (sawtoothAt N 1) * primeAvg P (sawtoothAt M j)| ≤ 1 / log P ^ (10 : ℕ) := by
  have hlogP_pos : 0 < log P := lt_of_lt_of_le (by norm_num) hs.hlogP_ge
  have hN := hs.mean_sawtooth_bound (j := 1) le_rfl
    (by rw [Nat.cast_one, Real.le_sqrt zero_le_one hlogP_pos.le]; linarith [hs.hlogP_ge])
    (by simpa using hN_lo) hN_hi
  have hM := hs.mean_sawtooth_bound hj1 hj_hi hM_lo hM_hi
  rw [abs_mul]
  exact ((mul_le_mul hN hM (abs_nonneg _) (by positivity)).trans_eq
    (by rw [div_mul_div_comm, ← pow_add])).trans
    (mul_inv_pow10_le 4 hs.hlogP_ge (by omega) (by omega) (by norm_num))
/-- **Proposition 3.2(i)**: for `2 ≤ j ≤ √(log P)`, `|c_j(N, M)| ≤ 300 / (log P)^10`. -/
theorem CovSetup.empCov_ge_two {ε C₁ C₂ P N M : ℝ} {j : ℕ} (hs : CovSetup ε C₁ C₂ P)
    (hj2 : 2 ≤ j) (hj_hi : (j : ℝ) ≤ Real.sqrt (log P))
    (hN0 : 0 ≤ N) (hN_hi : N ≤ exp (log P ^ ((3 : ℝ) / 2 - ε / 10)))
    (hM0 : 0 ≤ M) (hM_hi : M ≤ exp (log P ^ ((3 : ℝ) / 2 - ε / 10)))
    (hdichN : N ≤ P / log P ^ (1000 : ℕ) ∨ P * log P ^ (1000 : ℕ) ≤ N)
    (hdichM : M ≤ P ^ j / log P ^ (1000 : ℕ) ∨ P ^ j * log P ^ (1000 : ℕ) ≤ M) :
    |empCov P j N M| ≤ 300 / log P ^ (10 : ℕ) := by
  have hlogP_pos : 0 < log P := lt_of_lt_of_le (by norm_num) hs.hlogP_ge
  have hsmall_bd : N ≤ P / log P ^ (1000 : ℕ) ∨ M ≤ P ^ j / log P ^ (1000 : ℕ) →
      |empCov P j N M| ≤ 300 / log P ^ (10 : ℕ) := fun hsmall =>
    (empCov_small hs.hP_ge2 (by linarith [hs.hlogP_ge]) hs.primeWindow_nonempty hN0 hM0
      hsmall).trans ((div_le_div_of_nonneg_left (by norm_num) (pow_pos hlogP_pos 10)
        (pow_le_pow_right₀ (by linarith [hs.hlogP_ge]) (by omega))).trans
        (div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hlogP_pos.le 10)))
  rcases hdichN with hN_sm | hN_lo
  · exact hsmall_bd (Or.inl hN_sm)
  · rcases hdichM with hM_sm | hM_lo
    · exact hsmall_bd (Or.inr hM_sm)
    · rw [empCov_eq_sawtooth hs.primeWindow_nonempty]
      set N₀ : ℕ := ⌊log P ^ (20 : ℕ)⌋₊
      obtain ⟨hN0_hi, hN0_ge1, hsqrt19⟩ := floor_pow20_props hs.hlogP_ge
      have hprod := hs.prod_sawtooth_approx (by omega) hj_hi hN0_ge1 hN0_hi hN_lo hN_hi hM_lo hM_hi
      change ‖(primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M j p) : ℂ) -
        covMain P N M j N₀‖ ≤ 120 / Real.sqrt N₀ at hprod
      have hcard_S : ((nzIcc N₀).card : ℝ) ≤ 3 * log P ^ (20 : ℕ) :=
        card_S_idx_le N₀ hN0_hi (one_le_pow₀ (by linarith [hs.hlogP_ge]))
      have hdouble_sum : ‖covMain P N M j N₀‖ ≤ 1 / log P ^ (10 : ℕ) := by
        unfold covMain; rw [norm_neg]
        have hsum_le := norm_double_sum_le (nzIcc N₀) (covTerm P N M j) fun r hr s hs_mem => by
          rw [mem_nzIcc] at hr hs_mem
          have hsM_lo : P ^ j * log P ^ (1000 : ℕ) ≤ |(s : ℝ) * M| := by
            rw [abs_mul, abs_of_nonneg hM0]
            nlinarith only [one_le_abs_intCast hs_mem.2, hM_lo, hM0]
          dsimp [covTerm, covAvgInt]; rw [norm_mul]
          exact (mul_le_mul (norm_fourier_coeff2_le_one hr.2 hs_mem.2)
            (avg_integral_eChar_two_terms_le hs.hP_ge2 hs.hlogP_ge hj2 hj_hi hsM_lo)
            (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        calc _ ≤ ((nzIcc N₀).card : ℝ) * (((nzIcc N₀).card : ℝ) *
              (50 / log P ^ (400 : ℕ))) := hsum_le
          _ ≤ (3 * log P ^ (20 : ℕ)) * ((3 * log P ^ (20 : ℕ)) *
              (50 / log P ^ (400 : ℕ))) := by gcongr
          _ = 450 / log P ^ (360 : ℕ) := by
              rw [show log P ^ (400 : ℕ) = log P ^ (20 : ℕ) * log P ^ (20 : ℕ) * log P ^ (360 : ℕ)
                by rw [← pow_add, ← pow_add]]
              field_simp [(pow_pos hlogP_pos 20).ne', (pow_pos hlogP_pos 360).ne']; ring
          _ ≤ 1 / log P ^ (10 : ℕ) :=
              mul_inv_pow10_le 3 hs.hlogP_ge (by omega) (by omega) (by norm_num)
      have h120 : 120 / Real.sqrt N₀ ≤ 240 / log P ^ (10 : ℕ) :=
        (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (by linarith only [hsqrt19, pow_nonneg hlogP_pos.le 10] :
            log P ^ (10 : ℕ) / 2 ≤ Real.sqrt N₀)).trans_eq (by ring)
      linarith only [abs_sub (primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M j p))
        (primeAvg P (sawtoothAt N 1) * primeAvg P (sawtoothAt M j)), abs_le_norm_sub_add
          (primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M j p)) (covMain P N M j N₀), hprod,
        hdouble_sum, h120, hs.means_prod_le (by omega) hj_hi hN_lo hN_hi hM_lo hM_hi,
        div_le_div_of_nonneg_right (by norm_num : (242 : ℝ) ≤ 300) (pow_nonneg hlogP_pos.le 10),
        show 240 / log P ^ (10 : ℕ) + 1 / log P ^ (10 : ℕ) + 1 / log P ^ (10 : ℕ) =
          242 / log P ^ (10 : ℕ) by ring]
/-! ### Basel Tail Bound for Proposition 3.2(iii) -/
/-- Tail of `∑ 1/k^2` via telescoping: for `K ≥ 1`, `π^2/6 - ∑_{k=1}^K 1/k^2 ≤ 1/K`. -/
lemma basel_partial_sum_diff (K : ℕ) :
    0 ≤ Real.pi ^ 2 / 6 - ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2 ∧
    Real.pi ^ 2 / 6 - ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 ∧
    (1 ≤ K → Real.pi ^ 2 / 6 - ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (K : ℝ)) := by
  have hz := hasSum_zeta_two
  have hrange : ∑ k ∈ Finset.range (K + 1), (1 : ℝ) / (k : ℝ) ^ 2 =
      ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2 := by
    rw [show Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) by ext k; simp; omega,
      Finset.sum_insert (by simp)]; simp
  have hdiff : Real.pi ^ 2 / 6 - ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2 =
      ∑' k : ℕ, (1 : ℝ) / ((k + (K + 1) : ℕ) : ℝ) ^ 2 := by
    linarith only [hz.summable.sum_add_tsum_nat_add (K + 1), hz.tsum_eq, hrange]
  refine ⟨by rw [hdiff]; exact tsum_nonneg fun _ => by positivity,
    by linarith only [Finset.sum_nonneg fun k (_ : k ∈ Finset.Icc 1 K) =>
      (by positivity : 0 ≤ (1 : ℝ) / (k : ℝ) ^ 2)], fun hK1 => ?_⟩
  rw [hdiff]
  let g : ℕ → ℝ := fun k => 1 / ((k + K : ℕ) : ℝ) - 1 / ((k + K + 1 : ℕ) : ℝ)
  have htel : ∀ N : ℕ, ∑ k ∈ Finset.range N, g k = 1 / (K : ℝ) - 1 / ((N + K : ℕ) : ℝ) :=
    fun N => by
      have h := Finset.sum_range_sub' (fun k : ℕ => (1 : ℝ) / ((k + K : ℕ) : ℝ)) N
      simp only [zero_add] at h; rw [← h]
      exact Finset.sum_congr rfl fun k _ => by dsimp [g]; congr 2; push_cast; ring
  have hg_nonneg : ∀ k : ℕ, 0 ≤ g k := fun k => sub_nonneg.mpr <| one_div_le_one_div_of_le
    (by exact_mod_cast (by omega : 0 < k + K)) (by exact_mod_cast (by omega : k + K ≤ k + K + 1))
  have hg_tendsto :
      Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, g k) atTop (nhds (1 / (K : ℝ))) := by
    simp_rw [htel]
    have h1 : Tendsto (fun N : ℕ => ((N : ℝ) + (K : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact by simpa [one_div, Nat.cast_add] using tendsto_const_nhds.sub h1
  have hg_hasSum := (hasSum_iff_tendsto_nat_of_nonneg hg_nonneg _).mpr hg_tendsto
  refine le_trans (((summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2)
    (K + 1)).mpr hz.summable).tsum_le_tsum (fun k => ?_) hg_hasSum.summable) hg_hasSum.tsum_eq.le
  dsimp [g]; have h1 : (0 : ℝ) < ((k + K : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + K by omega)
  rw [show ((k + (K + 1) : ℕ) : ℝ) = ((k + K : ℕ) : ℝ) + 1 by push_cast; ring,
    show ((k + K + 1 : ℕ) : ℝ) = ((k + K : ℕ) : ℝ) + 1 by push_cast; ring,
    show 1 / ((k + K : ℕ) : ℝ) - 1 / (((k + K : ℕ) : ℝ) + 1) =
      1 / (((k + K : ℕ) : ℝ) * (((k + K : ℕ) : ℝ) + 1)) by
      field_simp [h1.ne', (show ((k + K : ℕ) : ℝ) + 1 ≠ 0 by linarith)]; ring]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
/-! ### Target Values and Proposition 3.2 (iii)–(iv) -/
/-- `IsTargetVal n m n' m' X` means `0 ≤ X ≤ n'` and `X` is a `{-1, 0, 1}`-linear combination of
`m, m', n, n'`. -/
def IsTargetVal (n m n' m' : ℕ) (X : ℝ) : Prop :=
  0 ≤ X ∧ X ≤ (n' : ℝ) ∧
  ∃ c₁ c₂ c₃ c₄ : ℤ, |c₁| ≤ 1 ∧ |c₂| ≤ 1 ∧ |c₃| ≤ 1 ∧ |c₄| ≤ 1 ∧
    X = (c₁ : ℝ) * m + (c₂ : ℝ) * m' + (c₃ : ℝ) * n + (c₄ : ℝ) * n'
lemma GoodScale.dichotomy_target_pair {ε P N M : ℝ} {n m n' m' : ℕ} {r s : ℤ}
    (hgs : GoodScale ε n m n' m' P)
    (hN : IsTargetVal n m n' m' N) (hM : IsTargetVal n m n' m' M)
    (hrs : |(r : ℝ)| + |(s : ℝ)| ≤ log P ^ ((1 : ℝ) / 100)) :
    |(r : ℝ) * N + (s : ℝ) * M| ≤ P / log P ^ (1000 : ℕ) ∨
    P * log P ^ (1000 : ℕ) ≤ |(r : ℝ) * N + (s : ℝ) * M| := by
  obtain ⟨_, _, c₁, c₂, c₃, c₄, hc₁, hc₂, hc₃, hc₄, hNeq⟩ := hN
  obtain ⟨_, _, d₁, d₂, d₃, d₄, hd₁, hd₂, hd₃, hd₄, hMeq⟩ := hM
  have hcoeff : ∀ c d : ℤ, |c| ≤ 1 → |d| ≤ 1 →
      |((r * c + s * d : ℤ) : ℝ)| ≤ log P ^ ((1 : ℝ) / 100) := fun c d hc hd => by
    have hcr : |(c : ℝ)| ≤ 1 := by exact_mod_cast hc
    have hdr : |(d : ℝ)| ≤ 1 := by exact_mod_cast hd
    push_cast
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul]
      nlinarith [abs_nonneg (r : ℝ), abs_nonneg (s : ℝ), hcr, hdr, hrs])
  have hd := hgs.dichotomy (r * c₁ + s * d₁) (r * c₂ + s * d₂) (r * c₃ + s * d₃) (r * c₄ + s * d₄) 1
    (hcoeff c₁ d₁ hc₁ hd₁) (hcoeff c₂ d₂ hc₂ hd₂)
    (hcoeff c₃ d₃ hc₃ hd₃) (hcoeff c₄ d₄ hc₄ hd₄) le_rfl
  rwa [show ((r * c₁ + s * d₁ : ℤ) : ℝ) * m + ((r * c₂ + s * d₂ : ℤ) : ℝ) * m' +
      ((r * c₃ + s * d₃ : ℤ) : ℝ) * n + ((r * c₄ + s * d₄ : ℤ) : ℝ) * n' =
      (r : ℝ) * N + (s : ℝ) * M by rw [hNeq, hMeq]; push_cast; ring, pow_one] at hd
private lemma logP_rpow_le_self {P α : ℝ} (hlogP : 10 ≤ log P) (hα : α ≤ 1) :
    log P ^ α ≤ log P :=
  (Real.rpow_le_rpow_of_exponent_le (by linarith) hα).trans_eq (Real.rpow_one _)
private lemma inv_logP_le_inv_rpow {P α : ℝ} (hlogP : 10 ≤ log P) (hα : α ≤ 1) :
    1 / log P ^ (1 : ℕ) ≤ 1 / log P ^ α :=
  one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by linarith) _)
    (by simpa using logP_rpow_le_self hlogP hα)
private lemma floor_rpow500_props {ε C₁ C₂ P : ℝ} (hs : CovSetup ε C₁ C₂ P) :
    let N₀ := ⌊log P ^ ((1 : ℝ) / 500)⌋₊
    (N₀ : ℝ) ≤ log P ^ ((1 : ℝ) / 500) ∧ (N₀ : ℝ) ≤ log P ^ (20 : ℕ) ∧
    log P ^ ((1 : ℝ) / 500) / 2 ≤ (N₀ : ℝ) ∧ 1 ≤ N₀ ∧
    log P ^ ((1 : ℝ) / 1000) / 2 ≤ Real.sqrt N₀ ∧
    ((nzIcc N₀).card : ℝ) ≤ 3 * log P ^ ((1 : ℝ) / 500) := by
  have hlogP_pos : 0 < log P := by linarith [hs.hlogP_ge]
  set N₀ : ℕ := ⌊log P ^ ((1 : ℝ) / 500)⌋₊
  have hhi : (N₀ : ℝ) ≤ log P ^ ((1 : ℝ) / 500) := Nat.floor_le (by positivity)
  have hhi20 : (N₀ : ℝ) ≤ log P ^ (20 : ℕ) := le_trans hhi
    ((Real.rpow_le_rpow_of_exponent_le (by linarith [hs.hlogP_ge]) (by norm_num)).trans_eq
      (Real.rpow_natCast _ _))
  have hsq500 : log P ^ ((1 : ℝ) / 500) = (log P ^ ((1 : ℝ) / 1000)) ^ 2 := by
    rw [sq, ← Real.rpow_add hlogP_pos]; norm_num
  have hge256 : 256 ≤ log P ^ ((1 : ℝ) / 500) := by rw [hsq500]; nlinarith only [hs.hN0_ge]
  have hlo : log P ^ ((1 : ℝ) / 500) / 2 ≤ (N₀ : ℝ) := by
    linarith only [Nat.sub_one_lt_floor (log P ^ ((1 : ℝ) / 500)), hge256]
  have hN0_pos : (0 : ℝ) < (N₀ : ℝ) := by linarith only [hlo, hge256]
  have hsqrt : log P ^ ((1 : ℝ) / 1000) / 2 ≤ Real.sqrt N₀ := by
    rw [div_le_iff₀ (by norm_num)]
    have hsq : (log P ^ ((1 : ℝ) / 1000)) ^ 2 ≤ (2 * Real.sqrt N₀) ^ 2 := by
      rw [← hsq500, mul_pow, Real.sq_sqrt hN0_pos.le]; norm_num; linarith only [hlo]
    nlinarith only [hsq, Real.rpow_nonneg hlogP_pos.le ((1 : ℝ) / 1000), Real.sqrt_nonneg N₀]
  exact ⟨hhi, hhi20, hlo, by exact_mod_cast (by linarith only [hlo, hge256] : (1 : ℝ) ≤ (N₀ : ℝ)),
    hsqrt, card_S_idx_le N₀ hhi (Real.one_le_rpow (by linarith [hs.hlogP_ge]) (by norm_num))⟩
private lemma CovSetup.empCov_one_via_approx {ε C₁ C₂ P N M target : ℝ} {n m n' m' : ℕ}
    (hs : CovSetup ε C₁ C₂ P) (hgs : GoodScale ε n m n' m' P)
    (hN_tgt : IsTargetVal n m n' m' N) (hM_tgt : IsTargetVal n m n' m' M)
    (hN_lo : P * log P ^ (1000 : ℕ) ≤ N) (hM_lo : P * log P ^ (1000 : ℕ) ≤ M)
    (hmain : ‖covMain P N M 1 ⌊log P ^ ((1 : ℝ) / 500)⌋₊ - (target : ℂ)‖ ≤
      3 / log P ^ ((1 : ℝ) / 1000)) :
    |empCov P 1 N M - target| ≤ 250 / log P ^ ((1 : ℝ) / 1000) := by
  have hlogP_pos : 0 < log P := lt_of_lt_of_le (by norm_num) hs.hlogP_ge
  have hN_hi := le_trans hN_tgt.2.1 hgs.upper; have hM_hi := le_trans hM_tgt.2.1 hgs.upper
  obtain ⟨_, hN0_hi_20, _, hN0_ge1, hsqrt_lo, _⟩ := floor_rpow500_props hs
  rw [empCov_eq_sawtooth hs.primeWindow_nonempty]
  have hj1_hi : ((1 : ℕ) : ℝ) ≤ Real.sqrt (log P) := by
    rw [Nat.cast_one, Real.le_sqrt zero_le_one hlogP_pos.le]; linarith [hs.hlogP_ge]
  have hprod := hs.prod_sawtooth_approx (j := 1) le_rfl hj1_hi hN0_ge1 hN0_hi_20
    hN_lo hN_hi (by simpa using hM_lo) hM_hi
  have h120 : 120 / Real.sqrt ⌊log P ^ ((1 : ℝ) / 500)⌋₊ ≤ 240 / log P ^ ((1 : ℝ) / 1000) :=
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt_lo).trans_eq (by ring)
  have h10 : 1 / log P ^ (10 : ℕ) ≤ 1 / log P ^ (1 : ℕ) :=
    mul_inv_pow10_le 0 hs.hlogP_ge (by omega) (by omega) (by norm_num)
  have hmeans := (hs.means_prod_le le_rfl hj1_hi hN_lo hN_hi (by simpa using hM_lo) hM_hi).trans
    (h10.trans (inv_logP_le_inv_rpow (α := (1 : ℝ) / 1000) hs.hlogP_ge (by norm_num)))
  have hC := (norm_add_le ((primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M 1 p) : ℂ) -
      covMain P N M 1 ⌊log P ^ ((1 : ℝ) / 500)⌋₊)
    (covMain P N M 1 ⌊log P ^ ((1 : ℝ) / 500)⌋₊ - (target : ℂ))).trans (add_le_add hprod hmain)
  rw [sub_add_sub_cancel, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hC
  have habs := abs_sub (primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M 1 p) - target)
    (primeAvg P (sawtoothAt N 1) * primeAvg P (sawtoothAt M 1))
  rw [sub_right_comm] at habs
  linarith only [habs, hC, h120, hmeans,
    div_le_div_of_nonneg_right (by norm_num : (244 : ℝ) ≤ 250) (by positivity : 0 ≤
      log P ^ ((1 : ℝ) / 1000)), show 240 / log P ^ ((1 : ℝ) / 1000) +
      3 / log P ^ ((1 : ℝ) / 1000) + 1 / log P ^ ((1 : ℝ) / 1000) =
      244 / log P ^ ((1 : ℝ) / 1000) by ring]
private lemma CovSetup.norm_covTerm_sum_le {ε C₁ C₂ P N M : ℝ} {N₀ : ℕ}
    (hs : CovSetup ε C₁ C₂ P) (hN0_hi : (N₀ : ℝ) ≤ log P ^ ((1 : ℝ) / 500))
    (S : Finset (ℤ × ℤ)) (hS_sub : S ⊆ nzIcc N₀ ×ˢ nzIcc N₀)
    (hlarge : ∀ p ∈ S, P * log P ^ (1000 : ℕ) ≤ |(p.1 : ℝ) * N + (p.2 : ℝ) * M|) :
    ‖∑ p ∈ S, covTerm P N M 1 p.1 p.2‖ ≤ 1 / log P ^ ((1 : ℝ) / 1000) := by
  have hlogP_pos : 0 < log P := lt_of_lt_of_le (by norm_num) hs.hlogP_ge
  have hcard_S : ((nzIcc N₀).card : ℝ) ≤ 3 * log P :=
    (card_S_idx_le N₀ hN0_hi (Real.one_le_rpow (by linarith [hs.hlogP_ge]) (by norm_num))).trans
      (mul_le_mul_of_nonneg_left (logP_rpow_le_self hs.hlogP_ge (by norm_num)) (by norm_num))
  have hcard_sub : (S.card : ℝ) ≤ ((nzIcc N₀).card : ℝ) ^ 2 := by
    exact_mod_cast ((Finset.card_le_card hS_sub).trans_eq (Finset.card_product _ _)).trans_eq
      (sq _).symm
  have hterm : ∀ p ∈ S, ‖covTerm P N M 1 p.1 p.2‖ ≤ 3 / log P ^ (900 : ℕ) := fun p hp => by
    have hp_mem := Finset.mem_product.mp (hS_sub hp); rw [mem_nzIcc, mem_nzIcc] at hp_mem
    dsimp [covTerm, covAvgInt]
    rw [show (fun t : ℝ => eChar ((p.1 : ℝ) * N / t + (p.2 : ℝ) * M / t ^ (1 : ℕ))) =
        (fun t : ℝ => eChar (((p.1 : ℝ) * N + (p.2 : ℝ) * M) / t)) by ext t; simp [add_div],
      norm_mul]
    exact (mul_le_mul (norm_fourier_coeff2_le_one hp_mem.1.2 hp_mem.2.2)
      (avg_integral_eChar_div_le hs.hP_ge2 hs.hlogP_ge (hlarge p hp))
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  calc ‖∑ p ∈ S, covTerm P N M 1 p.1 p.2‖
      ≤ ∑ p ∈ S, ‖covTerm P N M 1 p.1 p.2‖ := norm_sum_le _ _
    _ ≤ (S.card : ℝ) * (3 / log P ^ (900 : ℕ)) := by
        simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
    _ ≤ ((nzIcc N₀).card : ℝ) ^ 2 * (3 / log P ^ (900 : ℕ)) :=
        mul_le_mul_of_nonneg_right hcard_sub (by positivity)
    _ ≤ (3 * log P) ^ 2 * (3 / log P ^ (900 : ℕ)) := by gcongr
    _ = 27 / log P ^ (898 : ℕ) := by
        rw [show log P ^ (900 : ℕ) = log P ^ (2 : ℕ) * log P ^ (898 : ℕ) by rw [← pow_add]]
        field_simp [(pow_pos hlogP_pos 2).ne', (pow_pos hlogP_pos 898).ne']; ring
    _ ≤ 1 / log P ^ ((1 : ℝ) / 1000) :=
        (mul_inv_pow10_le 2 hs.hlogP_ge (by omega) (by omega) (by norm_num)).trans
          (inv_logP_le_inv_rpow hs.hlogP_ge (by norm_num))
/-- **Proposition 3.2(iv)** (non-resonant case): `|c_1(N, M)| ≤ 250 / (log P)^(1/1000)`. -/
theorem CovSetup.empCov_nonresonant {ε C₁ C₂ P N M : ℝ} {n m n' m' : ℕ}
    (hs : CovSetup ε C₁ C₂ P) (hgs : GoodScale ε n m n' m' P)
    (hN_tgt : IsTargetVal n m n' m' N) (hM_tgt : IsTargetVal n m n' m' M)
    (hN_lo : P * log P ^ (1000 : ℕ) ≤ N) (hM_lo : P * log P ^ (1000 : ℕ) ≤ M)
    (hno : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b →
      (a : ℝ) ≤ log P ^ ((1 : ℝ) / 100) → (b : ℝ) ≤ log P ^ ((1 : ℝ) / 100) →
      P / log P ^ (1000 : ℕ) < |(a : ℝ) * N - (b : ℝ) * M|) :
    |empCov P 1 N M| ≤ 250 / log P ^ ((1 : ℝ) / 1000) := by
  have hP_pos : 0 < P := zero_lt_two.trans_le hs.hP_ge2
  set N₀ : ℕ := ⌊log P ^ ((1 : ℝ) / 500)⌋₊
  obtain ⟨hN0_hi_rpow, _, _, _, _, _⟩ := floor_rpow500_props hs
  have hpair_large : ∀ p ∈ nzIcc N₀ ×ˢ nzIcc N₀,
      P * log P ^ (1000 : ℕ) ≤ |(p.1 : ℝ) * N + (p.2 : ℝ) * M| := by
    rintro ⟨r, s⟩ hp; obtain ⟨hr, hs_mem⟩ := Finset.mem_product.mp hp; rw [mem_nzIcc] at hr hs_mem
    have hr_le : |(r : ℝ)| ≤ log P ^ ((1 : ℝ) / 500) :=
      (abs_le.mpr ⟨by exact_mod_cast hr.1.1, by exact_mod_cast hr.1.2⟩).trans hN0_hi_rpow
    have hs_le : |(s : ℝ)| ≤ log P ^ ((1 : ℝ) / 500) :=
      (abs_le.mpr ⟨by exact_mod_cast hs_mem.1.1, by exact_mod_cast hs_mem.1.2⟩).trans hN0_hi_rpow
    rcases hgs.dichotomy_target_pair (r := r) (s := s) hN_tgt hM_tgt
        (by linarith only [hr_le, hs_le, hs.hN0_log]) with hsm | hlg
    · exfalso
      have hgt1 : 1 < log P ^ (1000 : ℕ) := one_lt_pow₀ (by linarith [hs.hlogP_ge]) (by omega)
      have hPlarge_gt : P / log P ^ (1000 : ℕ) < P * log P ^ (1000 : ℕ) := by
        linarith only [div_lt_self hP_pos hgt1, lt_mul_of_one_lt_right hP_pos hgt1]
      have hPL0 : 0 ≤ P * log P ^ (1000 : ℕ) := by positivity
      have hopp : (0 < r ∧ s < 0) ∨ (r < 0 ∧ 0 < s) := by
        by_contra h
        have hge : P * log P ^ (1000 : ℕ) ≤ |(r : ℝ) * N + (s : ℝ) * M| := by
          rcases (by omega : (0 < r ∧ 0 < s) ∨ (r < 0 ∧ s < 0)) with
            ⟨hrp, hsp⟩ | ⟨hrn, hsn⟩
          · refine le_trans ?_ (le_abs_self _)
            nlinarith only [show (1 : ℝ) ≤ r by exact_mod_cast hrp,
              show (1 : ℝ) ≤ s by exact_mod_cast hsp, hN_lo, hM_tgt.1, hPL0]
          · rw [← abs_neg, neg_add]; refine le_trans ?_ (le_abs_self _)
            nlinarith only [show (1 : ℝ) ≤ -(r : ℝ) by exact_mod_cast (by omega : (1 : ℤ) ≤ -r),
              show (1 : ℝ) ≤ -(s : ℝ) by exact_mod_cast (by omega : (1 : ℤ) ≤ -s),
              hN_lo, hM_tgt.1, hPL0]
        linarith only [hsm, hge, hPlarge_gt]
      set u : ℕ := r.natAbs; set v : ℕ := s.natAbs
      have hu_abs : (u : ℝ) = |(r : ℝ)| := by
        rw [← Int.cast_natCast u, Int.natCast_natAbs, Int.cast_abs]
      have hv_abs : (v : ℝ) = |(s : ℝ)| := by
        rw [← Int.cast_natCast v, Int.natCast_natAbs, Int.cast_abs]
      have huv_eq : |(u : ℝ) * N - (v : ℝ) * M| = |(r : ℝ) * N + (s : ℝ) * M| := by
        rcases hopp with ⟨hrp, hsn⟩ | ⟨hrn, hsp⟩
        · rw [hu_abs, hv_abs, abs_of_pos (a := (r : ℝ)) (by exact_mod_cast hrp),
            abs_of_neg (a := (s : ℝ)) (by exact_mod_cast hsn)]; ring_nf
        · rw [hu_abs, hv_abs, abs_of_neg (a := (r : ℝ)) (by exact_mod_cast hrn),
            abs_of_pos (a := (s : ℝ)) (by exact_mod_cast hsp), ← abs_neg]; congr 1; ring
      set d : ℕ := Nat.gcd u v
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left v (Int.natAbs_pos.mpr hr.2)
      set a : ℕ := u / d; set b : ℕ := v / d
      have h3 : log P ^ ((1 : ℝ) / 500) ≤ log P ^ ((1 : ℝ) / 100) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [hs.hlogP_ge]) (by norm_num)
      have hab_eq : (d : ℝ) * |(a : ℝ) * N - (b : ℝ) * M| = |(u : ℝ) * N - (v : ℝ) * M| := by
        rw [← abs_of_pos (show (0 : ℝ) < d by exact_mod_cast hd_pos), ← abs_mul, mul_sub,
          ← mul_assoc, ← mul_assoc,
          show (d : ℝ) * a = u by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left u v),
          show (d : ℝ) * b = v by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)]
      linarith only [le_mul_of_one_le_left (abs_nonneg ((a : ℝ) * N - (b : ℝ) * M))
          (by exact_mod_cast hd_pos : (1 : ℝ) ≤ d), hab_eq, huv_eq, hsm,
        hno a b (Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hr.2) (Nat.gcd_dvd_left u v))
            hd_pos)
          (Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hs_mem.2) (Nat.gcd_dvd_right u v))
            hd_pos) (Nat.coprime_div_gcd_div_gcd hd_pos)
          (by linarith only [(by exact_mod_cast Nat.div_le_self u d : (a : ℝ) ≤ u),
            hu_abs, hr_le, h3])
          (by linarith only [(by exact_mod_cast Nat.div_le_self v d : (b : ℝ) ≤ v),
            hv_abs, hs_le, h3])]
    · exact hlg
  have hmain : ‖covMain P N M 1 N₀ - (0 : ℂ)‖ ≤ 3 / log P ^ ((1 : ℝ) / 1000) := by
    unfold covMain; rw [sub_zero, norm_neg, ← Finset.sum_product']
    exact (hs.norm_covTerm_sum_le hN0_hi_rpow (nzIcc N₀ ×ˢ nzIcc N₀) Finset.Subset.rfl
      hpair_large).trans (div_le_div_of_nonneg_right (by norm_num)
        (Real.rpow_nonneg (by linarith [hs.hlogP_ge]) _))
  simpa using hs.empCov_one_via_approx hgs hN_tgt hM_tgt hN_lo hM_lo (target := 0) hmain
private lemma CovSetup.empCov_resonant_nonres_bd {ε C₁ C₂ P N M : ℝ} {n m n' m' a b N₀ : ℕ}
    (hs : CovSetup ε C₁ C₂ P) (hgs : GoodScale ε n m n' m' P)
    (hN_tgt : IsTargetVal n m n' m' N) (hM_tgt : IsTargetVal n m n' m' M)
    (hM_lo : P * log P ^ (1000 : ℕ) ≤ M)
    (ha1 : 1 ≤ a) (ha_le : (a : ℝ) ≤ log P ^ ((1 : ℝ) / 100))
    (hrel : |(a : ℝ) * N - (b : ℝ) * M| ≤ P / log P ^ (1000 : ℕ))
    (hN0_hi_rpow : (N₀ : ℝ) ≤ log P ^ ((1 : ℝ) / 500)) :
    ‖∑ p ∈ (nzIcc N₀ ×ˢ nzIcc N₀).filter (fun p => (a : ℤ) * p.2 + (b : ℤ) * p.1 ≠ 0),
      covTerm P N M 1 p.1 p.2‖ ≤ 1 / log P ^ ((1 : ℝ) / 1000) := by
  have hP_pos : 0 < P := zero_lt_two.trans_le hs.hP_ge2
  have hlogP_pos : 0 < log P := lt_of_lt_of_le (by norm_num) hs.hlogP_ge
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  refine hs.norm_covTerm_sum_le hN0_hi_rpow _ (Finset.filter_subset _ _) fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_product, mem_nzIcc] at hp
  have hr_le : |(p.1 : ℝ)| ≤ log P ^ ((1 : ℝ) / 500) :=
    (abs_le.mpr ⟨by exact_mod_cast hp.1.1.1.1, by exact_mod_cast hp.1.1.1.2⟩).trans hN0_hi_rpow
  have hs_le : |(p.2 : ℝ)| ≤ log P ^ ((1 : ℝ) / 500) :=
    (abs_le.mpr ⟨by exact_mod_cast hp.1.2.1.1, by exact_mod_cast hp.1.2.1.2⟩).trans hN0_hi_rpow
  rcases hgs.dichotomy_target_pair (r := p.1) (s := p.2) hN_tgt hM_tgt
      (by linarith only [hr_le, hs_le, hs.hN0_log]) with hsm | hlg
  · exfalso
    have halg : ((a : ℤ) * p.2 + (b : ℤ) * p.1 : ℝ) * M =
        (a : ℝ) * ((p.1 : ℝ) * N + (p.2 : ℝ) * M) -
          (p.1 : ℝ) * ((a : ℝ) * N - (b : ℝ) * M) := by push_cast; ring
    have hint_ge1 : (1 : ℝ) ≤ |((a : ℤ) * p.2 + (b : ℤ) * p.1 : ℝ)| := by
      have h := one_le_abs_intCast hp.2; push_cast at h; exact h
    have hlhs_ge : P * log P ^ (1000 : ℕ) ≤ |((a : ℤ) * p.2 + (b : ℤ) * p.1 : ℝ) * M| := by
      rw [abs_mul, abs_of_nonneg hM_tgt.1]; nlinarith only [hint_ge1, hM_lo, hM_tgt.1]
    have htri := abs_sub ((a : ℝ) * ((p.1 : ℝ) * N + (p.2 : ℝ) * M))
      ((p.1 : ℝ) * ((a : ℝ) * N - (b : ℝ) * M))
    rw [abs_mul, abs_mul, abs_of_pos ha_pos] at htri
    have hr_100 : |(p.1 : ℝ)| ≤ log P ^ ((1 : ℝ) / 100) :=
      hr_le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith [hs.hlogP_ge]) (by norm_num))
    have hdiv1 : 2 * log P / log P ^ (1000 : ℕ) ≤ 1 := by
      rw [show 2 * log P / log P ^ (1000 : ℕ) = 2 / log P ^ (999 : ℕ) by
        rw [show log P ^ (1000 : ℕ) = log P * log P ^ (999 : ℕ) by rw [← pow_succ']]
        field_simp [hlogP_pos.ne']]
      have h2 : 2 / log P ^ (999 : ℕ) ≤ 1 / log P ^ (1 : ℕ) :=
        mul_inv_pow10_le 1 hs.hlogP_ge (by omega) (by omega) (by norm_num)
      rw [pow_one] at h2
      exact h2.trans (div_le_one_of_le₀ (by linarith [hs.hlogP_ge]) hlogP_pos.le)
    have hrhs_le : |(a : ℝ) * ((p.1 : ℝ) * N + (p.2 : ℝ) * M) -
        (p.1 : ℝ) * ((a : ℝ) * N - (b : ℝ) * M)| ≤ P := by
      calc _ ≤ (2 * log P ^ ((1 : ℝ) / 100)) * (P / log P ^ (1000 : ℕ)) := by
            linarith only [htri, mul_le_mul ha_le hsm (abs_nonneg _)
              (Real.rpow_nonneg hlogP_pos.le _),
              mul_le_mul hr_100 hrel (abs_nonneg _) (by positivity)]
        _ ≤ (2 * log P) * (P / log P ^ (1000 : ℕ)) := by
            have := logP_rpow_le_self (α := (1 : ℝ) / 100) hs.hlogP_ge (by norm_num); gcongr
        _ ≤ P := by
            rw [show (2 * log P) * (P / log P ^ (1000 : ℕ)) = P * (2 * log P / log P ^ (1000 : ℕ))
              by ring]
            exact (mul_le_mul_of_nonneg_left hdiv1 hP_pos.le).trans_eq (mul_one P)
    have hgt1 : P < P * log P ^ (1000 : ℕ) :=
      lt_mul_of_one_lt_right hP_pos (one_lt_pow₀ (by linarith [hs.hlogP_ge]) (by omega))
    rw [halg] at hlhs_ge; linarith only [hlhs_ge, hrhs_le, hgt1]
  · exact hlg
private lemma CovSetup.empCov_resonant_res_approx {ε C₁ C₂ P N M : ℝ} {a b N₀ : ℕ}
    (hs : CovSetup ε C₁ C₂ P) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hcop : Nat.Coprime a b)
    (hrel : |(a : ℝ) * N - (b : ℝ) * M| ≤ P / log P ^ (1000 : ℕ))
    (hN0_ge1 : 1 ≤ N₀) (hN0_hi_rpow : (N₀ : ℝ) ≤ log P ^ ((1 : ℝ) / 500)) :
    ‖(-(∑ p ∈ (nzIcc N₀ ×ˢ nzIcc N₀).filter (fun p => (a : ℤ) * p.2 + (b : ℤ) * p.1 = 0),
        covTerm P N M 1 p.1 p.2)) -
      (((1 / (2 * Real.pi ^ 2 * (a : ℝ) * (b : ℝ))) *
        ∑ k ∈ Finset.Icc 1 (N₀ / max a b), (1 : ℝ) / (k : ℝ) ^ 2 : ℝ) : ℂ)‖ ≤
      1 / log P ^ ((1 : ℝ) / 1000) := by
  have hP_pos : 0 < P := zero_lt_two.trans_le hs.hP_ge2
  have hlogP_pos : 0 < log P := lt_of_lt_of_le (by norm_num) hs.hlogP_ge
  set K : ℕ := N₀ / max a b; set Δab : ℝ := (a : ℝ) * N - (b : ℝ) * M
  let cf : ℤ → ℂ := fun k => 1 / (4 * Real.pi ^ 2 * (k : ℂ) ^ 2 * (a : ℂ) * (b : ℂ))
  set mainReal : ℝ := (1 / (2 * Real.pi ^ 2 * (a : ℝ) * (b : ℝ))) *
      ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2
  have hres_eq : (nzIcc N₀ ×ˢ nzIcc N₀).filter (fun p => (a : ℤ) * p.2 + (b : ℤ) * p.1 = 0) =
      (nzIcc K).image (fun k : ℤ => (k * (a : ℤ), -(k * (b : ℤ)))) := by
    ext ⟨r, s⟩
    simp only [Finset.mem_filter, Finset.mem_product, mem_nzIcc, Finset.mem_image]; constructor
    · rintro ⟨⟨⟨⟨hr1, hr2⟩, hr0⟩, ⟨⟨hs1, hs2⟩, hs0⟩⟩, hrel_int⟩
      obtain ⟨k, rfl⟩ := (Nat.isCoprime_iff_coprime.mpr hcop).dvd_of_dvd_mul_left ⟨-s, by linarith⟩
      have hk0 : k ≠ 0 := by rintro rfl; simp at hr0
      have hs_eq : s = -(k * (b : ℤ)) := by
        rcases mul_eq_zero.mp (by linarith : (a : ℤ) * (s + k * (b : ℤ)) = 0) with h | h <;>
          [exact absurd h (by omega); linarith]
      have ha_mul : k.natAbs * a ≤ N₀ := by
        simpa [Int.natAbs_mul, mul_comm] using (by omega : ((a : ℤ) * k).natAbs ≤ N₀)
      have hb_mul : k.natAbs * b ≤ N₀ := by
        simpa [Int.natAbs_neg, Int.natAbs_mul] using (by omega : (-(k * (b : ℤ))).natAbs ≤ N₀)
      have hk_abs : k.natAbs * max a b ≤ N₀ := by
        rcases le_total a b with hab | hba <;> [rwa [max_eq_right hab]; rwa [max_eq_left hba]]
      have hleK : k.natAbs ≤ K := (Nat.le_div_iff_mul_le (by omega)).mpr hk_abs
      exact ⟨k, ⟨⟨by omega, by omega⟩, hk0⟩, Prod.ext (by ring) hs_eq.symm⟩
    · rintro ⟨k, ⟨hk12, hk0⟩, hmk⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmk
      have hmul_max : k.natAbs * max a b ≤ N₀ :=
        (Nat.mul_le_mul_right _ (by omega : k.natAbs ≤ K)).trans (Nat.div_mul_le_self N₀ _)
      have ha_mul : (k * (a : ℤ)).natAbs ≤ N₀ := by
        simpa [Int.natAbs_mul] using (Nat.mul_le_mul_left _ (le_max_left a b)).trans hmul_max
      have hb_mul : (-(k * (b : ℤ))).natAbs ≤ N₀ := by
        simpa [Int.natAbs_neg, Int.natAbs_mul] using
          (Nat.mul_le_mul_left _ (le_max_right a b)).trans hmul_max
      exact ⟨⟨⟨⟨by omega, by omega⟩, mul_ne_zero hk0 (by omega)⟩,
        ⟨⟨by omega, by omega⟩, neg_ne_zero.mpr (mul_ne_zero hk0 (by omega))⟩⟩, by ring⟩
  have hres_sum : -(∑ p ∈ (nzIcc N₀ ×ˢ nzIcc N₀).filter
      (fun p => (a : ℤ) * p.2 + (b : ℤ) * p.1 = 0), covTerm P N M 1 p.1 p.2) =
      ∑ k ∈ nzIcc K, cf k * covAvgInt P ((k : ℝ) * Δab) 0 1 := by
    rw [hres_eq, Finset.sum_image (fun k₁ _ k₂ _ h =>
      mul_right_cancel₀ (by omega : (a : ℤ) ≠ 0) (Prod.mk.inj h).1), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_; dsimp [covTerm, covAvgInt, cf, Δab]
    rw [show (fun t : ℝ => eChar (((k * (a : ℤ) : ℤ) : ℝ) * N / t +
          ((-(k * (b : ℤ)) : ℤ) : ℝ) * M / t ^ (1 : ℕ))) =
        (fun t : ℝ => eChar ((k : ℝ) * ((a : ℝ) * N - (b : ℝ) * M) / t + (0 : ℝ) / t ^ (1 : ℕ)))
        by ext t; push_cast; simp [pow_one]; ring_nf]
    push_cast
    rw [show -(1 / (4 * Real.pi ^ 2 * ((k : ℂ) * (a : ℂ)) * -((k : ℂ) * (b : ℂ))) * _) =
        (1 / (4 * Real.pi ^ 2 * (k : ℂ) ^ 2 * (a : ℂ) * (b : ℂ))) * _ by
      rw [show 4 * Real.pi ^ 2 * ((k : ℂ) * (a : ℂ)) * -((k : ℂ) * (b : ℂ)) =
        -(4 * Real.pi ^ 2 * (k : ℂ) ^ 2 * (a : ℂ) * (b : ℂ)) by ring, div_neg, neg_mul, neg_neg]]
  have hmain_eq : (mainReal : ℂ) = ∑ k ∈ nzIcc K, cf k := by
    have hunion : nzIcc K = (Finset.Icc 1 K).image (fun k : ℕ => (k : ℤ)) ∪
        (Finset.Icc 1 K).image (fun k : ℕ => -(k : ℤ)) := by
      ext z; simp only [mem_nzIcc, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
      exact ⟨fun ⟨⟨_, _⟩, hne⟩ => (lt_or_gt_of_ne hne).elim
        (fun _ => Or.inr ⟨z.natAbs, ⟨by omega, by omega⟩, by omega⟩)
        (fun _ => Or.inl ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩),
        by rintro (⟨k, _, rfl⟩ | ⟨k, _, rfl⟩) <;> omega⟩
    rw [hunion, Finset.sum_union (Finset.disjoint_left.mpr fun z hz1 hz2 => by
          simp only [Finset.mem_image, Finset.mem_Icc] at hz1 hz2
          obtain ⟨u, _, rfl⟩ := hz1; obtain ⟨v, _, huv⟩ := hz2; omega),
      Finset.sum_image (fun u _ v _ h => by exact_mod_cast h),
      Finset.sum_image (fun u _ v _ h => by omega), ← Finset.sum_add_distrib]
    dsimp [mainReal, cf]; push_cast; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp only [neg_sq]; ring
  rw [hres_sum, hmain_eq, ← Finset.sum_sub_distrib]
  have hterm_err : ∀ k ∈ nzIcc K, ‖cf k * covAvgInt P ((k : ℝ) * Δab) 0 1 - cf k‖ ≤
      2 * Real.pi * (N₀ : ℝ) / log P ^ (1000 : ℕ) := fun k hk => by
    have hlen_pos : 0 < scaleLen P := by unfold scaleLen; positivity
    have hle := P_le_scaleHi hP_pos.le hlogP_pos
    rw [show ∀ c z : ℂ, c * z - c = c * (z - 1) from fun _ _ => by ring, norm_mul]
    have hk_le_N0 : |(k : ℝ)| ≤ (N₀ : ℝ) :=
      abs_cast_le_of_mem_nzIcc hk (by exact_mod_cast Nat.div_le_self N₀ (max a b))
    have hint_bd : ‖covAvgInt P ((k : ℝ) * Δab) 0 1 - 1‖ ≤
        2 * Real.pi * (N₀ : ℝ) / log P ^ (1000 : ℕ) := by
      dsimp [covAvgInt]
      have hcont : ContinuousOn (fun t : ℝ => eChar ((k : ℝ) * Δab / t)) (Set.Icc P (scaleHi P)) :=
        Complex.continuous_exp.comp_continuousOn <| continuousOn_const.mul <|
          Complex.continuous_ofReal.comp_continuousOn <| continuousOn_const.div continuousOn_id
            fun _ ht => (lt_of_lt_of_le hP_pos ht.1).ne'
      rw [show (scaleLen P : ℂ)⁻¹ * (∫ t in P..scaleHi P, _) - 1 = (scaleLen P : ℂ)⁻¹ *
          ∫ t in P..scaleHi P, (eChar ((k : ℝ) * Δab / t) - 1) by
        simp only [zero_div, add_zero]
        rw [intervalIntegral.integral_sub (hcont.intervalIntegrable_of_Icc hle)
          intervalIntegrable_const, intervalIntegral.integral_const, Complex.real_smul, scaleHi_sub,
          mul_one, mul_sub (scaleLen P : ℂ)⁻¹,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hlen_pos.ne')]]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlen_pos]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := P) (b := scaleHi P)
        (C := 2 * Real.pi * (N₀ : ℝ) / log P ^ (1000 : ℕ))
        (f := fun t => eChar ((k : ℝ) * Δab / t) - 1) fun t ht => by
          rw [Set.uIoc_of_le hle] at ht; have ht_pos : 0 < t := lt_of_lt_of_le hP_pos ht.1.le
          calc ‖eChar ((k : ℝ) * Δab / t) - 1‖ ≤ 2 * Real.pi * |(k : ℝ) * Δab / t| :=
                norm_eChar_sub_one_le _
            _ ≤ 2 * Real.pi * ((N₀ : ℝ) * (P / log P ^ (1000 : ℕ)) / P) := by
                rw [abs_div, abs_mul, abs_of_pos ht_pos]
                have := Real.two_pi_pos; have := ht.1.le; gcongr
            _ = 2 * Real.pi * (N₀ : ℝ) / log P ^ (1000 : ℕ) := by field_simp [hP_pos.ne']
      rw [abs_scaleHi_sub hP_pos hlogP_pos] at hbd
      exact (mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hlen_pos.le)).trans_eq
        (by rw [mul_comm _ (scaleLen P), ← mul_assoc, inv_mul_cancel₀ hlen_pos.ne', one_mul])
    exact (mul_le_mul (norm_fourier_coeff_res_le_one (mem_nzIcc.mp hk).2 ha1 hb1) hint_bd
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hcard_k : ((nzIcc K).card : ℝ) ≤ 3 * (N₀ : ℝ) := by
    exact_mod_cast (nzIcc_card_le_three_mul K).trans (Nat.mul_le_mul_left 3 (Nat.div_le_self N₀ _))
  have hN0_le := hN0_hi_rpow.trans (logP_rpow_le_self hs.hlogP_ge (by norm_num))
  calc ‖∑ k ∈ nzIcc K, _‖ ≤ ∑ k ∈ nzIcc K, ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ nzIcc K, (2 * Real.pi * (N₀ : ℝ) / log P ^ (1000 : ℕ)) := Finset.sum_le_sum hterm_err
    _ ≤ (3 * log P) * (2 * 4 * log P / log P ^ (1000 : ℕ)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        have hpi4 := Real.pi_lt_four.le
        have h3 : ((nzIcc K).card : ℝ) ≤ 3 * log P := hcard_k.trans (by linarith)
        gcongr
    _ = 24 / log P ^ (998 : ℕ) := by
        rw [show log P ^ (1000 : ℕ) = log P ^ (2 : ℕ) * log P ^ (998 : ℕ) by rw [← pow_add]]
        field_simp [(pow_pos hlogP_pos 2).ne', (pow_pos hlogP_pos 998).ne']; ring
    _ ≤ 1 / log P ^ ((1 : ℝ) / 1000) :=
        (mul_inv_pow10_le 2 hs.hlogP_ge (by omega) (by omega) (by norm_num)).trans
          (inv_logP_le_inv_rpow hs.hlogP_ge (by norm_num))
private lemma CovSetup.empCov_resonant_basel {ε C₁ C₂ P : ℝ} {a b N₀ : ℕ}
    (hs : CovSetup ε C₁ C₂ P) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hN0_lo_real : log P ^ ((1 : ℝ) / 500) / 2 ≤ (N₀ : ℝ)) :
    |((1 / (2 * Real.pi ^ 2 * (a : ℝ) * (b : ℝ))) *
        ∑ k ∈ Finset.Icc 1 (N₀ / max a b), (1 : ℝ) / (k : ℝ) ^ 2) -
      1 / (12 * (a : ℝ) * (b : ℝ))| ≤ 1 / log P ^ ((1 : ℝ) / 1000) := by
  have hlogP_pos : 0 < log P := lt_of_lt_of_le (by norm_num) hs.hlogP_ge
  have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
  have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
  set K : ℕ := N₀ / max a b
  set mainReal : ℝ := (1 / (2 * Real.pi ^ 2 * (a : ℝ) * (b : ℝ))) *
      ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2
  have hconst_eq : (1 / (2 * Real.pi ^ 2 * (a : ℝ) * (b : ℝ))) * (Real.pi ^ 2 / 6) =
      1 / (12 * (a : ℝ) * (b : ℝ)) := by
    field_simp [Real.pi_ne_zero, (by linarith : (0 : ℝ) < a).ne', (by linarith : (0 : ℝ) < b).ne']
    ring
  have hdiff_eq : 1 / (12 * (a : ℝ) * (b : ℝ)) - mainReal = (1 / (2 * Real.pi ^ 2 * (a : ℝ) *
      (b : ℝ))) * (Real.pi ^ 2 / 6 - ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2) := by
    dsimp [mainReal]; rw [mul_sub, hconst_eq]
  obtain ⟨hb_nn, hb_ub, hb_tail⟩ := basel_partial_sum_diff K
  rw [abs_sub_comm, abs_of_nonneg (by rw [hdiff_eq]; exact mul_nonneg (by positivity) hb_nn)]
  by_cases hab_lg : log P ^ ((1 : ℝ) / 1000) ≤ (a : ℝ) * (b : ℝ)
  · calc 1 / (12 * (a : ℝ) * (b : ℝ)) - mainReal
        ≤ (1 / (2 * Real.pi ^ 2 * (a : ℝ) * (b : ℝ))) * (Real.pi ^ 2 / 6) := by
          rw [hdiff_eq]; exact mul_le_mul_of_nonneg_left hb_ub (by positivity)
      _ = 1 / (12 * (a : ℝ) * (b : ℝ)) := hconst_eq
      _ ≤ 1 / log P ^ ((1 : ℝ) / 1000) := div_le_div_of_nonneg_left zero_le_one (by positivity)
          (by linarith only [hab_lg, show (0 : ℝ) ≤ (a : ℝ) * (b : ℝ) by positivity])
  · push Not at hab_lg
    have hmax_le : ((max a b : ℕ) : ℝ) < log P ^ ((1 : ℝ) / 1000) := by
      rw [Nat.cast_max]; exact (max_le (by nlinarith) (by nlinarith)).trans_lt hab_lg
    have hmax_pos : (0 : ℝ) < ((max a b : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < max a b)
    have hdiv_ge : log P ^ ((1 : ℝ) / 1000) / 2 ≤ (N₀ : ℝ) / ((max a b : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hmax_pos,
        show log P ^ ((1 : ℝ) / 500) = (log P ^ ((1 : ℝ) / 1000)) ^ 2 by
          rw [sq, ← Real.rpow_add hlogP_pos]; norm_num] at *
      have h1 : log P ^ ((1 : ℝ) / 1000) * ((max a b : ℕ) : ℝ) ≤
          (log P ^ ((1 : ℝ) / 1000)) ^ 2 :=
        (mul_le_mul_of_nonneg_left hmax_le.le (by positivity)).trans_eq (sq _).symm
      linarith only [h1, hN0_lo_real]
    have hfl : (N₀ : ℝ) / ((max a b : ℕ) : ℝ) - 1 < (K : ℝ) := by
      have hlt : (N₀ : ℝ) < (K : ℝ) * ((max a b : ℕ) : ℝ) + ((max a b : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_div_mul_add (a := N₀) (b := max a b) (by omega)
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hmax_pos]; linarith only [hlt]
    have hK_ge : log P ^ ((1 : ℝ) / 1000) / 4 ≤ (K : ℝ) := by
      linarith only [hfl, hdiv_ge, hs.hN0_ge]
    have hK1 : 1 ≤ K := by exact_mod_cast (by linarith only [hK_ge, hs.hN0_ge] : (1 : ℝ) ≤ K)
    calc 1 / (12 * (a : ℝ) * (b : ℝ)) - mainReal
        ≤ (1 / (2 * Real.pi ^ 2 * (a : ℝ) * (b : ℝ))) * (1 / (K : ℝ)) := by
          rw [hdiff_eq]; exact mul_le_mul_of_nonneg_left (hb_tail hK1) (by positivity)
      _ ≤ 1 / log P ^ ((1 : ℝ) / 1000) := by
          rw [one_div_mul_one_div]
          exact one_div_le_one_div_of_le (by positivity) (by
            have h18 : 18 ≤ 2 * Real.pi ^ 2 * ((a : ℝ) * (b : ℝ)) := by
              nlinarith only [show 9 ≤ Real.pi ^ 2 by nlinarith only [Real.pi_gt_three],
                show 1 ≤ (a : ℝ) * (b : ℝ) by nlinarith]
            nlinarith only [hK_ge, h18, show (0 : ℝ) < K by linarith only [hK_ge, hs.hN0_ge]])
/-- **Proposition 3.2(iii)** (resonant case):
`|c_1(N, M) - 1 / (12 * a * b)| ≤ 250 / (log P)^(1/1000)`. -/
theorem CovSetup.empCov_resonant {ε C₁ C₂ P N M : ℝ} {n m n' m' a b : ℕ}
    (hs : CovSetup ε C₁ C₂ P) (hgs : GoodScale ε n m n' m' P)
    (hN_tgt : IsTargetVal n m n' m' N) (hM_tgt : IsTargetVal n m n' m' M)
    (hN_lo : P * log P ^ (1000 : ℕ) ≤ N) (hM_lo : P * log P ^ (1000 : ℕ) ≤ M)
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hcop : Nat.Coprime a b)
    (ha_le : (a : ℝ) ≤ log P ^ ((1 : ℝ) / 100)) (_hb_le : (b : ℝ) ≤ log P ^ ((1 : ℝ) / 100))
    (hrel : |(a : ℝ) * N - (b : ℝ) * M| ≤ P / log P ^ (1000 : ℕ)) :
    |empCov P 1 N M - 1 / (12 * (a : ℝ) * (b : ℝ))| ≤ 250 / log P ^ ((1 : ℝ) / 1000) := by
  set N₀ : ℕ := ⌊log P ^ ((1 : ℝ) / 500)⌋₊
  obtain ⟨hN0_hi_rpow, _, hN0_lo_real, hN0_ge1, _, _⟩ := floor_rpow500_props hs
  set pairs := nzIcc N₀ ×ˢ nzIcc N₀
  set mainReal : ℝ := (1 / (2 * Real.pi ^ 2 * (a : ℝ) * (b : ℝ))) *
      ∑ k ∈ Finset.Icc 1 (N₀ / max a b), (1 : ℝ) / (k : ℝ) ^ 2
  have hnr : ‖-(∑ p ∈ pairs.filter fun p => (a : ℤ) * p.2 + (b : ℤ) * p.1 ≠ 0,
      covTerm P N M 1 p.1 p.2)‖ ≤ 1 / log P ^ ((1 : ℝ) / 1000) := by
    simpa only [norm_neg] using
      hs.empCov_resonant_nonres_bd hgs hN_tgt hM_tgt hM_lo ha1 ha_le hrel hN0_hi_rpow
  have hres := hs.empCov_resonant_res_approx ha1 hb1 hcop hrel hN0_ge1 hN0_hi_rpow
  have hbasel : ‖((mainReal - 1 / (12 * (a : ℝ) * (b : ℝ)) : ℝ) : ℂ)‖ ≤
      1 / log P ^ ((1 : ℝ) / 1000) := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hs.empCov_resonant_basel ha1 hb1 hN0_lo_real
  have hmain : ‖covMain P N M 1 N₀ - ((1 / (12 * (a : ℝ) * (b : ℝ)) : ℝ) : ℂ)‖ ≤
      3 / log P ^ ((1 : ℝ) / 1000) := by
    rw [show covMain P N M 1 N₀ - ((1 / (12 * (a : ℝ) * (b : ℝ)) : ℝ) : ℂ) =
        ((-(∑ p ∈ pairs.filter fun p => (a : ℤ) * p.2 + (b : ℤ) * p.1 = 0,
          covTerm P N M 1 p.1 p.2)) - (mainReal : ℂ)) +
          (-(∑ p ∈ pairs.filter fun p => (a : ℤ) * p.2 + (b : ℤ) * p.1 ≠ 0,
          covTerm P N M 1 p.1 p.2)) + ((mainReal - 1 / (12 * (a : ℝ) * (b : ℝ)) : ℝ) : ℂ) by
      unfold covMain; rw [← Finset.sum_product', ← Finset.sum_filter_add_sum_filter_not pairs
        (fun p => (a : ℤ) * p.2 + (b : ℤ) * p.1 = 0)]; push_cast; ring]
    have htri := (norm_add_le _ ((mainReal - 1 / (12 * (a : ℝ) * (b : ℝ)) : ℝ) : ℂ)).trans
      (add_le_add (norm_add_le ((-(∑ p ∈ pairs.filter fun p =>
          (a : ℤ) * p.2 + (b : ℤ) * p.1 = 0, covTerm P N M 1 p.1 p.2)) - (mainReal : ℂ))
        (-(∑ p ∈ pairs.filter fun p => (a : ℤ) * p.2 + (b : ℤ) * p.1 ≠ 0,
          covTerm P N M 1 p.1 p.2))) le_rfl)
    linarith only [htri, hres, hnr, hbasel, show 1 / log P ^ ((1 : ℝ) / 1000) +
      1 / log P ^ ((1 : ℝ) / 1000) + 1 / log P ^ ((1 : ℝ) / 1000) =
      3 / log P ^ ((1 : ℝ) / 1000) by ring]
  exact hs.empCov_one_via_approx hgs hN_tgt hM_tgt hN_lo hM_lo hmain
end SingmastersConjecture.Distance
