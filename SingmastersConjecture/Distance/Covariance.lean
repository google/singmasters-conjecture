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

/-!
# Section 3.3: Legendre's Formula and Covariance Estimates (Proposition 3.2)

This module proves:
1. Legendre's formula for `padicValNat p (n.choose m)` in terms of fractional parts (Eq. (1.17)).
2. Prime-window cardinality and expectation-vs-integral transfer (Eqs. (3.8)–(3.9)) from
   `Proposition1_12_i` and `Proposition1_12_ii`.
3. Empirical covariance `empCov`, the main identity (Eq. (3.4)), small-distance probability bounds
   (Eqs. (3.10)–(3.11)), mean bounds (Eqs. (3.12)–(3.13)), and **Proposition 3.2 (i)–(iv)**.
-/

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
  field_simp
  linarith

/-- **Legendre's formula for binomial coefficients** (Eq. (1.17)):
for any prime `p`, `m ≤ n`, and `J : ℕ` with `n < p ^ J`,
`(padicValNat p (n.choose m) : ℝ) = ∑ j ∈ Icc 1 J, ({m / p^j} + {(n - m) / p^j} - {n / p^j})`. -/
theorem padicValNat_choose_eq_sum_fract {p n m J : ℕ} (hp : p.Prime) (hmn : m ≤ n)
    (hJ : n < p ^ J) :
    (padicValNat p (n.choose m) : ℝ) =
      ∑ j ∈ Finset.Icc 1 J,
        (Int.fract ((m : ℝ) / (p : ℝ) ^ j) +
         Int.fract (((n - m : ℕ) : ℝ) / (p : ℝ) ^ j) -
         Int.fract ((n : ℝ) / (p : ℝ) ^ j)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hlog_lt : ∀ k ≤ n, Nat.log p k < J + 1 := by
    intro k hk
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hklt : k < p ^ J := lt_of_le_of_lt hk hJ
      have : Nat.log p k < J := Nat.log_lt_of_lt_pow hk0 hklt
      omega
  have hmul : n.choose m * m.factorial * (n - m).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hmn
  have hval : padicValNat p (n.choose m) + padicValNat p m.factorial +
      padicValNat p (n - m).factorial = padicValNat p n.factorial := by
    have h1 := congr_arg (padicValNat p) hmul
    rw [padicValNat.mul (mul_ne_zero (Nat.choose_pos hmn).ne' (Nat.factorial_ne_zero m))
        (Nat.factorial_ne_zero (n - m)),
      padicValNat.mul (Nat.choose_pos hmn).ne' (Nat.factorial_ne_zero m)] at h1
    exact h1
  have hfn := padicValNat_factorial (p := p) (n := n) (b := J + 1) (hlog_lt n le_rfl)
  have hfm := padicValNat_factorial (p := p) (n := m) (b := J + 1) (hlog_lt m hmn)
  have hfnm := padicValNat_factorial (p := p) (n := n - m) (b := J + 1)
    (hlog_lt (n - m) (Nat.sub_le n m))
  have hvalR : (padicValNat p (n.choose m) : ℝ) =
      (padicValNat p n.factorial : ℝ) - (padicValNat p m.factorial : ℝ) -
        (padicValNat p (n - m).factorial : ℝ) := by
    have : (padicValNat p (n.choose m) : ℝ) + (padicValNat p m.factorial : ℝ) +
        (padicValNat p (n - m).factorial : ℝ) = (padicValNat p n.factorial : ℝ) := by
      exact_mod_cast hval
    linarith
  rw [hvalR, hfn, hfm, hfnm]
  have hIco : Finset.Ico 1 (J + 1) = Finset.Icc 1 J := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hIco, Nat.cast_sum, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpd : 0 < p ^ j := pow_pos hp.pos j
  rw [nat_div_cast_eq_sub_fract n (p ^ j) hpd,
    nat_div_cast_eq_sub_fract m (p ^ j) hpd,
    nat_div_cast_eq_sub_fract (n - m) (p ^ j) hpd]
  have hcast : ((p ^ j : ℕ) : ℝ) = (p : ℝ) ^ j := Nat.cast_pow p j
  have hsum_nm : (m : ℝ) + ((n - m : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.add_sub_of_le hmn
  rw [hcast]
  have hfrac : (n : ℝ) / (p : ℝ) ^ j - (m : ℝ) / (p : ℝ) ^ j -
      ((n - m : ℕ) : ℝ) / (p : ℝ) ^ j = 0 := by
    rw [← sub_div, ← sub_div, ← hsum_nm]
    ring
  linarith

/-! ## Part 2: Prime Window, Empirical Averages, and Covariance -/

/-- Upper endpoint `P + P / (log P)^100` of the short interval `I`. -/
noncomputable def scaleHi (P : ℝ) : ℝ :=
  P + P / log P ^ (100 : ℕ)

/-- Length `|I| = P / (log P)^100` of the short interval `I`. -/
noncomputable def scaleLen (P : ℝ) : ℝ :=
  P / log P ^ (100 : ℕ)

/-- The finite set of primes in `I = [P, P + P / (log P)^100]`. -/
noncomputable def primeWindow (P : ℝ) : Finset ℕ :=
  (Finset.Icc ⌈P⌉₊ ⌊scaleHi P⌋₊).filter Nat.Prime

/-- Uniform empirical expectation over primes `p ∈ I` (complex-valued). -/
noncomputable def primeAvgC (P : ℝ) (f : ℕ → ℂ) : ℂ :=
  ((primeWindow P).card : ℂ)⁻¹ * ∑ p ∈ primeWindow P, f p

/-- Uniform empirical expectation over primes `p ∈ I` (real-valued). -/
noncomputable def primeAvg (P : ℝ) (f : ℕ → ℝ) : ℝ :=
  ((primeWindow P).card : ℝ)⁻¹ * ∑ p ∈ primeWindow P, f p

lemma primeAvgC_ofReal (P : ℝ) (f : ℕ → ℝ) :
    primeAvgC P (fun p => (f p : ℂ)) = (primeAvg P f : ℂ) := by
  unfold primeAvgC primeAvg
  simp [Complex.ofReal_sum]

lemma primeAvg_const {P : ℝ} (hne : (primeWindow P).Nonempty) (c : ℝ) :
    primeAvg P (fun _ => c) = c := by
  unfold primeAvg
  have hpos : ((primeWindow P).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hne).ne'
  simp [hpos]

lemma primeAvg_add (P : ℝ) (f g : ℕ → ℝ) :
    primeAvg P (fun p => f p + g p) = primeAvg P f + primeAvg P g := by
  unfold primeAvg
  rw [Finset.sum_add_distrib, mul_add]

lemma primeAvg_sub (P : ℝ) (f g : ℕ → ℝ) :
    primeAvg P (fun p => f p - g p) = primeAvg P f - primeAvg P g := by
  unfold primeAvg
  rw [Finset.sum_sub_distrib, mul_sub]

lemma primeAvg_sum {ι : Type*} (P : ℝ) (s : Finset ι) (f : ι → ℕ → ℝ) :
    primeAvg P (fun p => ∑ i ∈ s, f i p) = ∑ i ∈ s, primeAvg P (f i) := by
  unfold primeAvg
  rw [Finset.sum_comm, Finset.mul_sum]

lemma primeAvg_le_primeAvg {P : ℝ} {f g : ℕ → ℝ} (h : ∀ p ∈ primeWindow P, f p ≤ g p) :
    primeAvg P f ≤ primeAvg P g := by
  unfold primeAvg
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)

lemma primeAvg_congr {P : ℝ} {f g : ℕ → ℝ} (h : ∀ p ∈ primeWindow P, f p = g p) :
    primeAvg P f = primeAvg P g := by
  unfold primeAvg
  rw [Finset.sum_congr rfl h]

lemma abs_primeAvg_le {P : ℝ} (f : ℕ → ℝ) :
    |primeAvg P f| ≤ primeAvg P (fun p => |f p|) := by
  unfold primeAvg
  rw [abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

/-- Empirical covariance `Cov(X, Y)` over `p ∈ primeWindow P`. -/
noncomputable def empCovFn (P : ℝ) (X Y : ℕ → ℝ) : ℝ :=
  primeAvg P (fun p => X p * Y p) - primeAvg P X * primeAvg P Y

lemma empCovFn_add_right (P : ℝ) (X Y₁ Y₂ : ℕ → ℝ) :
    empCovFn P X (fun p => Y₁ p + Y₂ p) = empCovFn P X Y₁ + empCovFn P X Y₂ := by
  unfold empCovFn
  have h1 : primeAvg P (fun p => X p * (Y₁ p + Y₂ p)) =
      primeAvg P (fun p => X p * Y₁ p) + primeAvg P (fun p => X p * Y₂ p) := by
    rw [← primeAvg_add]
    exact primeAvg_congr fun p _ => mul_add _ _ _
  rw [h1, primeAvg_add]
  ring

lemma empCovFn_sub_right (P : ℝ) (X Y₁ Y₂ : ℕ → ℝ) :
    empCovFn P X (fun p => Y₁ p - Y₂ p) = empCovFn P X Y₁ - empCovFn P X Y₂ := by
  unfold empCovFn
  have h1 : primeAvg P (fun p => X p * (Y₁ p - Y₂ p)) =
      primeAvg P (fun p => X p * Y₁ p) - primeAvg P (fun p => X p * Y₂ p) := by
    rw [← primeAvg_sub]
    exact primeAvg_congr fun p _ => mul_sub _ _ _
  rw [h1, primeAvg_sub]
  ring

lemma empCovFn_sum_right {ι : Type*} (P : ℝ) (X : ℕ → ℝ) (s : Finset ι) (Y : ι → ℕ → ℝ) :
    empCovFn P X (fun p => ∑ i ∈ s, Y i p) = ∑ i ∈ s, empCovFn P X (Y i) := by
  unfold empCovFn
  have h1 : primeAvg P (fun p => X p * ∑ i ∈ s, Y i p) =
      ∑ i ∈ s, primeAvg P (fun p => X p * Y i p) := by
    rw [← primeAvg_sum]
    exact primeAvg_congr fun p _ => Finset.mul_sum _ _ _
  rw [h1, primeAvg_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]

lemma empCovFn_congr_right {P : ℝ} {X Y₁ Y₂ : ℕ → ℝ} (h : ∀ p ∈ primeWindow P, Y₁ p = Y₂ p) :
    empCovFn P X Y₁ = empCovFn P X Y₂ := by
  unfold empCovFn
  rw [primeAvg_congr fun p hp => by rw [h p hp], primeAvg_congr h]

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
  unfold empCov empCovFn sawtoothAt
  have h1 : primeAvg P (fun p => (1 / 2 - Int.fract (N / (p : ℝ) ^ 1)) *
      (1 / 2 - Int.fract (M / (p : ℝ) ^ j))) =
      1 / 4 - (1 / 2) * primeAvg P (fun p => Int.fract (N / (p : ℝ))) -
        (1 / 2) * primeAvg P (fun p => Int.fract (M / (p : ℝ) ^ j)) +
        primeAvg P (fun p => Int.fract (N / (p : ℝ)) * Int.fract (M / (p : ℝ) ^ j)) := by
    have hcongr : primeAvg P (fun p => (1 / 2 - Int.fract (N / (p : ℝ) ^ 1)) *
          (1 / 2 - Int.fract (M / (p : ℝ) ^ j))) =
        primeAvg P (fun p => ((1 / 4 - (1 / 2) * Int.fract (N / (p : ℝ))) -
          (1 / 2) * Int.fract (M / (p : ℝ) ^ j)) +
          Int.fract (N / (p : ℝ)) * Int.fract (M / (p : ℝ) ^ j)) := by
      refine primeAvg_congr fun p _ => ?_
      rw [pow_one]; ring
    rw [hcongr, primeAvg_add, primeAvg_sub, primeAvg_sub, primeAvg_const hne]
    have hmul1 : primeAvg P (fun p => (1 / 2) * Int.fract (N / (p : ℝ))) =
        (1 / 2) * primeAvg P (fun p => Int.fract (N / (p : ℝ))) := by
      unfold primeAvg; rw [← Finset.mul_sum]; ring
    have hmul2 : primeAvg P (fun p => (1 / 2) * Int.fract (M / (p : ℝ) ^ j)) =
        (1 / 2) * primeAvg P (fun p => Int.fract (M / (p : ℝ) ^ j)) := by
      unfold primeAvg; rw [← Finset.mul_sum]; ring
    rw [hmul1, hmul2]
  have h2 : primeAvg P (fun p => 1 / 2 - Int.fract (N / (p : ℝ) ^ 1)) =
      1 / 2 - primeAvg P (fun p => Int.fract (N / (p : ℝ))) := by
    have hcongr : primeAvg P (fun p => 1 / 2 - Int.fract (N / (p : ℝ) ^ 1)) =
        primeAvg P (fun p => 1 / 2 - Int.fract (N / (p : ℝ))) :=
      primeAvg_congr fun p _ => by rw [pow_one]
    rw [hcongr, primeAvg_sub, primeAvg_const hne]
  have h3 : primeAvg P (fun p => 1 / 2 - Int.fract (M / (p : ℝ) ^ j)) =
      1 / 2 - primeAvg P (fun p => Int.fract (M / (p : ℝ) ^ j)) := by
    rw [primeAvg_sub, primeAvg_const hne]
  rw [h1, h2, h3]
  ring

/-- **Identity (3.4)**: if `n.choose m = n'.choose m'` with `m ≤ n`, `m' ≤ n'`, and
`n, n' < P ^ J`, then the sums of covariances over `1 ≤ j ≤ J` agree. -/
theorem sum_empCov_eq_of_choose_eq {P N : ℝ} {n m n' m' J : ℕ}
    (hP : 0 ≤ P) (hchoose : n.choose m = n'.choose m')
    (hmn : m ≤ n) (hm'n' : m' ≤ n')
    (hnJ : (n : ℝ) < P ^ J) (hn'J : (n' : ℝ) < P ^ J) :
    ∑ j ∈ Finset.Icc 1 J,
      (empCov P j N m + empCov P j N ((n - m : ℕ) : ℝ) - empCov P j N n) =
    ∑ j ∈ Finset.Icc 1 J,
      (empCov P j N m' + empCov P j N ((n' - m' : ℕ) : ℝ) - empCov P j N n') := by
  let X : ℕ → ℝ := fun p => Int.fract (N / (p : ℝ))
  have hlhs : ∑ j ∈ Finset.Icc 1 J,
      (empCov P j N m + empCov P j N ((n - m : ℕ) : ℝ) - empCov P j N n) =
      empCovFn P X (fun p => ∑ j ∈ Finset.Icc 1 J,
        (Int.fract ((m : ℝ) / (p : ℝ) ^ j) +
         Int.fract (((n - m : ℕ) : ℝ) / (p : ℝ) ^ j) -
         Int.fract ((n : ℝ) / (p : ℝ) ^ j))) := by
    rw [empCovFn_sum_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [empCovFn_sub_right, empCovFn_add_right]
    rfl
  have hrhs : ∑ j ∈ Finset.Icc 1 J,
      (empCov P j N m' + empCov P j N ((n' - m' : ℕ) : ℝ) - empCov P j N n') =
      empCovFn P X (fun p => ∑ j ∈ Finset.Icc 1 J,
        (Int.fract ((m' : ℝ) / (p : ℝ) ^ j) +
         Int.fract (((n' - m' : ℕ) : ℝ) / (p : ℝ) ^ j) -
         Int.fract ((n' : ℝ) / (p : ℝ) ^ j))) := by
    rw [empCovFn_sum_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [empCovFn_sub_right, empCovFn_add_right]
    rfl
  rw [hlhs, hrhs]
  refine empCovFn_congr_right fun p hp => ?_
  simp only [primeWindow, Finset.mem_filter, Finset.mem_Icc] at hp
  have hpP : P ≤ (p : ℝ) := le_trans (Nat.le_ceil P) (by exact_mod_cast hp.1.1)
  have hnp : n < p ^ J := by
    have : (n : ℝ) < ((p ^ J : ℕ) : ℝ) := by
      rw [Nat.cast_pow]
      exact lt_of_lt_of_le hnJ (pow_le_pow_left₀ hP hpP J)
    exact_mod_cast this
  have hn'p : n' < p ^ J := by
    have : (n' : ℝ) < ((p ^ J : ℕ) : ℝ) := by
      rw [Nat.cast_pow]
      exact lt_of_lt_of_le hn'J (pow_le_pow_left₀ hP hpP J)
    exact_mod_cast this
  rw [← padicValNat_choose_eq_sum_fract hp.2 hmn hnp,
    ← padicValNat_choose_eq_sum_fract hp.2 hm'n' hn'p, hchoose]

/-! ## Part 3: Prime Window Count and Expectation-vs-Integral Transfer (Eqs. 3.8–3.9) -/

/-- On `t ∈ [P, scaleHi P]`, `0 ≤ 1 / log P - 1 / log t ≤ 1 / (log P)^102`. -/
lemma inv_log_sub_bound {P t : ℝ} (hP : 2 ≤ P) (hlogP : 2 ≤ log P)
    (ht1 : P ≤ t) (ht2 : t ≤ scaleHi P) :
    |1 / log t - 1 / log P| ≤ 1 / log P ^ (102 : ℕ) := by
  have hP_pos : 0 < P := by linarith
  have hlogP_pos : 0 < log P := by linarith
  have hlogP_le_logt : log P ≤ log t := Real.log_le_log hP_pos ht1
  have hlogt_pos : 0 < log t := lt_of_lt_of_le hlogP_pos hlogP_le_logt
  have hlogt_le : log t ≤ log P + 1 / log P ^ (100 : ℕ) := by
    have hΔ_pos : 0 < 1 / log P ^ (100 : ℕ) := by positivity
    have hhi_eq : scaleHi P = P * (1 + 1 / log P ^ (100 : ℕ)) := by
      unfold scaleHi; ring
    have h1 : log t ≤ log (P * (1 + 1 / log P ^ (100 : ℕ))) :=
      Real.log_le_log (lt_of_lt_of_le hP_pos ht1) (hhi_eq ▸ ht2)
    rw [Real.log_mul hP_pos.ne' (by positivity)] at h1
    have h2 : log (1 + 1 / log P ^ (100 : ℕ)) ≤ 1 / log P ^ (100 : ℕ) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / log P ^ (100 : ℕ))]
    linarith
  have hnonpos : 1 / log t - 1 / log P ≤ 0 := by
    have : 1 / log t ≤ 1 / log P := one_div_le_one_div_of_le hlogP_pos hlogP_le_logt
    linarith
  rw [abs_of_nonpos hnonpos]
  have hdiff : -(1 / log t - 1 / log P) = (log t - log P) / (log P * log t) := by
    field_simp
    ring
  rw [hdiff]
  have hden : log P ^ (2 : ℕ) ≤ log P * log t := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hlogP_le_logt hlogP_pos.le
  calc (log t - log P) / (log P * log t)
      ≤ (1 / log P ^ (100 : ℕ)) / (log P * log t) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ (1 / log P ^ (100 : ℕ)) / log P ^ (2 : ℕ) :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hlogP_pos 2) hden
    _ = 1 / log P ^ (102 : ℕ) := by
        rw [div_div, ← pow_add]

lemma scaleHi_le_two_mul {P : ℝ} (hP : 0 ≤ P) (hlogP : 2 ≤ log P) :
    scaleHi P ≤ 2 * P := by
  unfold scaleHi
  have hpow : (1 : ℝ) ≤ log P ^ (100 : ℕ) := one_le_pow₀ (by linarith)
  have hdiv : P / log P ^ (100 : ℕ) ≤ P := div_le_self hP hpow
  linarith

/-- Prime count in `primeWindow P` deduced from `Proposition1_12_i` at `N = M = 0`. -/
lemma primeWindow_card_approx {C₁ P : ℝ} (hP : 2 ≤ P) (hlogP : 2 ≤ log P)
    (h12_0 : ‖(∑ _p ∈ primeWindow P, (1 : ℂ)) -
      ∫ t in P..scaleHi P, (1 : ℂ) / (log t : ℂ)‖ ≤ C₁ * P / log P ^ (200 : ℕ)) :
    |((primeWindow P).card : ℝ) - scaleLen P / log P| ≤ (C₁ + 1) * P / log P ^ (200 : ℕ) := by
  have hP_pos : 0 < P := by linarith
  have hlogP_pos : 0 < log P := by linarith
  have hle : P ≤ scaleHi P := by
    unfold scaleHi; linarith [div_nonneg hP_pos.le (pow_nonneg hlogP_pos.le 100)]
  have hcont_inv : ContinuousOn (fun t : ℝ => (1 : ℂ) / (log t : ℂ)) (Set.Icc P (scaleHi P)) := by
    refine ContinuousOn.div continuousOn_const ?_ (fun t ht => ?_)
    · exact Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.mono fun t ht => (lt_of_lt_of_le hP_pos ht.1).ne')
    · exact Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hlogP_pos (Real.log_le_log hP_pos ht.1)).ne'
  have hint_diff : ‖(∫ t in P..scaleHi P, (1 : ℂ) / (log t : ℂ)) -
      ((scaleLen P / log P : ℝ) : ℂ)‖ ≤ P / log P ^ (202 : ℕ) := by
    have hconst : ((scaleLen P / log P : ℝ) : ℂ) =
        ∫ _t in P..scaleHi P, (1 : ℂ) / (log P : ℂ) := by
      rw [intervalIntegral.integral_const, Complex.real_smul]
      have hsub : scaleHi P - P = scaleLen P := by unfold scaleHi scaleLen; ring
      rw [hsub]
      push_cast
      ring
    rw [hconst, ← intervalIntegral.integral_sub (hcont_inv.intervalIntegrable_of_Icc hle)
      intervalIntegrable_const]
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := P) (b := scaleHi P)
      (C := 1 / log P ^ (102 : ℕ))
      (f := fun t => (1 : ℂ) / (log t : ℂ) - (1 : ℂ) / (log P : ℂ)) fun t ht => by
        rw [Set.uIoc_of_le hle] at ht
        have heq : (1 : ℂ) / (log t : ℂ) - (1 : ℂ) / (log P : ℂ) =
            ((1 / log t - 1 / log P : ℝ) : ℂ) := by push_cast; ring
        rw [heq, Complex.norm_real, Real.norm_eq_abs]
        exact inv_log_sub_bound hP hlogP ht.1.le ht.2
    have hsub : |scaleHi P - P| = scaleLen P := by
      have : scaleHi P - P = scaleLen P := by unfold scaleHi scaleLen; ring
      rw [this, abs_of_pos (by unfold scaleLen; positivity)]
    rw [hsub] at hbound
    calc ‖∫ t in P..scaleHi P, ((1 : ℂ) / (log t : ℂ) - (1 : ℂ) / (log P : ℂ))‖
        ≤ 1 / log P ^ (102 : ℕ) * scaleLen P := hbound
      _ = P / log P ^ (202 : ℕ) := by
          unfold scaleLen
          rw [one_div_mul_eq_div, div_div, mul_comm, ← pow_add]
  have hsum_card : (∑ _p ∈ primeWindow P, (1 : ℂ)) = ((primeWindow P).card : ℂ) := by simp
  rw [hsum_card] at h12_0
  have htri : ‖((primeWindow P).card : ℂ) - ((scaleLen P / log P : ℝ) : ℂ)‖ ≤
      C₁ * P / log P ^ (200 : ℕ) + P / log P ^ (202 : ℕ) := by
    have heq : ((primeWindow P).card : ℂ) - ((scaleLen P / log P : ℝ) : ℂ) =
        (((primeWindow P).card : ℂ) - ∫ t in P..scaleHi P, (1 : ℂ) / (log t : ℂ)) +
        ((∫ t in P..scaleHi P, (1 : ℂ) / (log t : ℂ)) - ((scaleLen P / log P : ℝ) : ℂ)) := by ring
    calc ‖((primeWindow P).card : ℂ) - ((scaleLen P / log P : ℝ) : ℂ)‖
        ≤ ‖((primeWindow P).card : ℂ) - ∫ t in P..scaleHi P, (1 : ℂ) / (log t : ℂ)‖ +
          ‖(∫ t in P..scaleHi P, (1 : ℂ) / (log t : ℂ)) - ((scaleLen P / log P : ℝ) : ℂ)‖ := by
            rw [heq]; exact norm_add_le _ _
      _ ≤ C₁ * P / log P ^ (200 : ℕ) + P / log P ^ (202 : ℕ) := add_le_add h12_0 hint_diff
  have hnorm_eq : ‖((primeWindow P).card : ℂ) - ((scaleLen P / log P : ℝ) : ℂ)‖ =
      |((primeWindow P).card : ℝ) - scaleLen P / log P| := by
    have : ((primeWindow P).card : ℂ) - ((scaleLen P / log P : ℝ) : ℂ) =
        ((((primeWindow P).card : ℝ) - scaleLen P / log P : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq] at htri
  have hpow202 : P / log P ^ (202 : ℕ) ≤ P / log P ^ (200 : ℕ) := by
    refine div_le_div_of_nonneg_left hP_pos.le (pow_pos hlogP_pos 200) ?_
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have hcombine : C₁ * P / log P ^ (200 : ℕ) + P / log P ^ (200 : ℕ) =
      (C₁ + 1) * P / log P ^ (200 : ℕ) := by ring
  linarith only [htri, hpow202, hcombine]

/-- Generic transfer from weighted prime sum estimate to empirical expectation vs average integral
(gives both Eq. (3.8) and Eq. (3.9)). -/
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
  have hP_pos : 0 < P := by linarith
  have hlogP_pos : 0 < log P := by linarith
  have hlen_pos : 0 < scaleLen P := by unfold scaleLen; positivity
  have hle : P ≤ scaleHi P := by
    unfold scaleHi
    have : 0 < P / log P ^ (100 : ℕ) := hlen_pos
    linarith only [this]
  set M₀ : ℝ := scaleLen P / log P
  have hM₀_eq : M₀ = P / log P ^ (101 : ℕ) := by
    dsimp only [M₀]; unfold scaleLen; rw [div_div, ← pow_succ]
  have hM₀_pos : 0 < M₀ := div_pos hlen_pos hlogP_pos
  have herr_card : (C₁ + 1) * P / log P ^ (200 : ℕ) ≤ M₀ / 2 := by
    rw [hM₀_eq]
    have hsplit : log P ^ (200 : ℕ) = log P ^ (101 : ℕ) * log P ^ (99 : ℕ) := by
      rw [← pow_add]
    rw [hsplit]
    have h1 : (C₁ + 1) * P / (log P ^ (101 : ℕ) * log P ^ (99 : ℕ)) =
        (P / log P ^ (101 : ℕ)) * ((C₁ + 1) / log P ^ (99 : ℕ)) := by ring
    rw [h1]
    have h2 : (C₁ + 1) / log P ^ (99 : ℕ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (pow_pos hlogP_pos 99) (by norm_num)]
      linarith only [hP_large]
    have h3 : 0 ≤ P / log P ^ (101 : ℕ) := by positivity
    nlinarith only [h2, h3]
  have hcard_lo : M₀ / 2 ≤ ((primeWindow P).card : ℝ) := by
    have := (abs_le.mp hcard).1
    linarith only [this, herr_card]
  have hcard_pos : (0 : ℝ) < ((primeWindow P).card : ℝ) := by linarith only [hM₀_pos, hcard_lo]
  -- Step 1: Replace `1 / log t` with `1 / log P` inside the integral.
  have hlog_inv_diff : ‖(∫ t in P..scaleHi P, f t / (log t : ℂ)) -
      (log P : ℂ)⁻¹ * ∫ t in P..scaleHi P, f t‖ ≤ B * scaleLen P / log P ^ (102 : ℕ) := by
    rw [← intervalIntegral.integral_const_mul]
    have hcont1 : ContinuousOn (fun t => f t / (log t : ℂ)) (Set.Icc P (scaleHi P)) := by
      refine hf_cont.div ?_ (fun t ht => Complex.ofReal_ne_zero.mpr
        (lt_of_lt_of_le hlogP_pos (Real.log_le_log hP_pos ht.1)).ne')
      exact Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.mono fun t ht => (lt_of_lt_of_le hP_pos ht.1).ne')
    have hcont2 : ContinuousOn (fun t => (log P : ℂ)⁻¹ * f t) (Set.Icc P (scaleHi P)) :=
      continuousOn_const.mul hf_cont
    rw [← intervalIntegral.integral_sub (hcont1.intervalIntegrable_of_Icc hle)
      (hcont2.intervalIntegrable_of_Icc hle)]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := P) (b := scaleHi P)
      (C := B / log P ^ (102 : ℕ))
      (f := fun t => f t / (log t : ℂ) - (log P : ℂ)⁻¹ * f t) fun t ht => by
        rw [Set.uIoc_of_le hle] at ht
        have heq : f t / (log t : ℂ) - (log P : ℂ)⁻¹ * f t =
            f t * ((1 / log t - 1 / log P : ℝ) : ℂ) := by push_cast; ring
        rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc ‖f t‖ * |1 / log t - 1 / log P|
            ≤ B * (1 / log P ^ (102 : ℕ)) :=
              mul_le_mul (hf_ub t ⟨ht.1.le, ht.2⟩)
                (inv_log_sub_bound hP hlogP ht.1.le ht.2) (abs_nonneg _) hB
          _ = B / log P ^ (102 : ℕ) := by ring
    have hsub : |scaleHi P - P| = scaleLen P := by
      have : scaleHi P - P = scaleLen P := by unfold scaleHi scaleLen; ring
      rw [this, abs_of_pos hlen_pos]
    rw [hsub] at hbd
    calc ‖∫ t in P..scaleHi P, (f t / (log t : ℂ) - (log P : ℂ)⁻¹ * f t)‖
        ≤ B / log P ^ (102 : ℕ) * scaleLen P := hbd
      _ = B * scaleLen P / log P ^ (102 : ℕ) := by ring
  -- Step 2: Combine with `hsum` and divide by `card`.
  set S : ℂ := ∑ p ∈ primeWindow P, f (p : ℝ)
  set Intf : ℂ := ∫ t in P..scaleHi P, f t
  have hS_approx : ‖S - (log P : ℂ)⁻¹ * Intf‖ ≤ E + B * scaleLen P / log P ^ (102 : ℕ) := by
    have heq : S - (log P : ℂ)⁻¹ * Intf =
        (S - ∫ t in P..scaleHi P, f t / (log t : ℂ)) +
        ((∫ t in P..scaleHi P, f t / (log t : ℂ)) - (log P : ℂ)⁻¹ * Intf) := by ring
    calc ‖S - (log P : ℂ)⁻¹ * Intf‖
        ≤ ‖S - ∫ t in P..scaleHi P, f t / (log t : ℂ)‖ +
          ‖(∫ t in P..scaleHi P, f t / (log t : ℂ)) - (log P : ℂ)⁻¹ * Intf‖ := by
            rw [heq]; exact norm_add_le _ _
      _ ≤ E + B * scaleLen P / log P ^ (102 : ℕ) := add_le_add hsum hlog_inv_diff
  have hIntf_norm : ‖Intf‖ ≤ B * scaleLen P := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := P) (b := scaleHi P)
      (C := B) (f := f) fun t ht => by
        rw [Set.uIoc_of_le hle] at ht
        exact hf_ub t ⟨ht.1.le, ht.2⟩
    have hsub : |scaleHi P - P| = scaleLen P := by
      have : scaleHi P - P = scaleLen P := by unfold scaleHi scaleLen; ring
      rw [this, abs_of_pos hlen_pos]
    rwa [hsub] at hbd
  -- Decompose `card⁻¹ * S - scaleLen⁻¹ * Intf` into sum-approximation + card-approximation errors.
  have hdecomp : primeAvgC P (fun p => f (p : ℝ)) - (scaleLen P : ℂ)⁻¹ * Intf =
      ((primeWindow P).card : ℂ)⁻¹ * (S - (log P : ℂ)⁻¹ * Intf) +
      (((primeWindow P).card : ℂ)⁻¹ - (M₀ : ℂ)⁻¹) * ((log P : ℂ)⁻¹ * Intf) := by
    unfold primeAvgC
    have hM₀_C : (M₀ : ℂ)⁻¹ * (log P : ℂ)⁻¹ = (scaleLen P : ℂ)⁻¹ := by
      dsimp only [M₀]
      push_cast
      have hne1 : (scaleLen P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlen_pos.ne'
      have hne2 : (log P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogP_pos.ne'
      field_simp
    calc ((primeWindow P).card : ℂ)⁻¹ * S - (scaleLen P : ℂ)⁻¹ * Intf
        = ((primeWindow P).card : ℂ)⁻¹ * S - (M₀ : ℂ)⁻¹ * (log P : ℂ)⁻¹ * Intf := by rw [hM₀_C]
      _ = _ := by ring
  rw [hdecomp]
  have hinv_card_le : ((primeWindow P).card : ℝ)⁻¹ ≤ 2 * log P ^ (101 : ℕ) / P := by
    have h1 : ((primeWindow P).card : ℝ)⁻¹ ≤ (M₀ / 2)⁻¹ :=
      inv_anti₀ (by positivity) hcard_lo
    have h2 : (M₀ / 2)⁻¹ = 2 * log P ^ (101 : ℕ) / P := by
      rw [hM₀_eq]; field_simp
    rwa [h2] at h1
  have hterm1 : ‖((primeWindow P).card : ℂ)⁻¹ * (S - (log P : ℂ)⁻¹ * Intf)‖ ≤
      (2 * log P ^ (101 : ℕ) / P) * E + 2 * B / log P ^ (101 : ℕ) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have h1 : ((primeWindow P).card : ℝ)⁻¹ * ‖S - (log P : ℂ)⁻¹ * Intf‖ ≤
        (2 * log P ^ (101 : ℕ) / P) * (E + B * scaleLen P / log P ^ (102 : ℕ)) :=
      mul_le_mul hinv_card_le hS_approx (norm_nonneg _) (by positivity)
    have h2 : (2 * log P ^ (101 : ℕ) / P) * (B * scaleLen P / log P ^ (102 : ℕ)) =
        2 * B / log P ^ (101 : ℕ) := by
      unfold scaleLen
      field_simp [hP_pos.ne', (pow_pos hlogP_pos 100).ne',
        (pow_pos hlogP_pos 101).ne', (pow_pos hlogP_pos 102).ne']
    linarith only [h1, h2]
  have hterm2 : ‖(((primeWindow P).card : ℂ)⁻¹ - (M₀ : ℂ)⁻¹) * ((log P : ℂ)⁻¹ * Intf)‖ ≤
      (2 * C₁ + 2) * B / log P ^ (99 : ℕ) := by
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogP_pos]
    have hinv_diff : ‖((primeWindow P).card : ℂ)⁻¹ - (M₀ : ℂ)⁻¹‖ =
        |((primeWindow P).card : ℝ) - M₀| / (((primeWindow P).card : ℝ) * M₀) := by
      have heq : ((primeWindow P).card : ℂ)⁻¹ - (M₀ : ℂ)⁻¹ =
          (((((primeWindow P).card : ℝ)⁻¹ - M₀⁻¹) : ℝ) : ℂ) := by push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs]
      have heq2 : ((primeWindow P).card : ℝ)⁻¹ - M₀⁻¹ =
          (M₀ - ((primeWindow P).card : ℝ)) / (((primeWindow P).card : ℝ) * M₀) := by
        field_simp [hcard_pos.ne', hM₀_pos.ne']
      rw [heq2, abs_div, abs_sub_comm, abs_of_pos (mul_pos hcard_pos hM₀_pos)]
    rw [hinv_diff]
    have hfrac1 : |((primeWindow P).card : ℝ) - M₀| / (((primeWindow P).card : ℝ) * M₀) ≤
        ((C₁ + 1) * P / log P ^ (200 : ℕ)) / ((M₀ / 2) * M₀) := by
      refine div_le_div₀ (by positivity) hcard (by positivity) ?_
      exact mul_le_mul_of_nonneg_right hcard_lo hM₀_pos.le
    have hfrac2 : (log P)⁻¹ * ‖Intf‖ ≤ M₀ * B := by
      have : (log P)⁻¹ * (B * scaleLen P) = M₀ * B := by
        dsimp only [M₀]; ring
      calc (log P)⁻¹ * ‖Intf‖ ≤ (log P)⁻¹ * (B * scaleLen P) :=
            mul_le_mul_of_nonneg_left hIntf_norm (by positivity)
        _ = M₀ * B := this
    calc |((primeWindow P).card : ℝ) - M₀| / (((primeWindow P).card : ℝ) * M₀) *
          ((log P)⁻¹ * ‖Intf‖)
        ≤ (((C₁ + 1) * P / log P ^ (200 : ℕ)) / ((M₀ / 2) * M₀)) * (M₀ * B) :=
          mul_le_mul hfrac1 hfrac2 (by positivity) (by positivity)
      _ = (2 * C₁ + 2) * B / log P ^ (99 : ℕ) := by
          rw [hM₀_eq]
          field_simp [hP_pos.ne', (pow_pos hlogP_pos 101).ne',
            (pow_pos hlogP_pos 200).ne', (pow_pos hlogP_pos 99).ne']
  have h2B : 2 * B / log P ^ (101 : ℕ) ≤ 2 * B / log P ^ (99 : ℕ) := by
    refine div_le_div_of_nonneg_left (by positivity) (pow_pos hlogP_pos 99) ?_
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have htri := norm_add_le
    (((primeWindow P).card : ℂ)⁻¹ * (S - (log P : ℂ)⁻¹ * Intf))
    ((((primeWindow P).card : ℂ)⁻¹ - (M₀ : ℂ)⁻¹) * ((log P : ℂ)⁻¹ * Intf))
  have hcombine : 2 * B / log P ^ (99 : ℕ) + (2 * C₁ + 2) * B / log P ^ (99 : ℕ) =
      (2 * C₁ + 4) * B / log P ^ (99 : ℕ) := by ring
  linarith only [htri, hterm1, hterm2, h2B, hcombine]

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

/-- Existence of a threshold `P₀` (depending on `ε`, `Proposition1_12_i`, `Proposition1_12_ii`)
above which `CovSetup ε C₁ C₂ P` holds. -/
theorem exists_covSetup {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (h12i : Proposition1_12_i) (h12ii : Proposition1_12_ii) :
    ∃ C₁ C₂ P₀ : ℝ, ∀ P : ℝ, P₀ ≤ P → CovSetup ε C₁ C₂ P := by
  obtain ⟨C₁, hC₁, h1⟩ := h12i (ε / 20) 200 1 (by linarith) (by norm_num) one_pos
  obtain ⟨C₂, hC₂, h2⟩ := h12ii (ε / 20) 200 1 (by linarith) (by norm_num) one_pos
  obtain ⟨X₁, _, hX₁⟩ := mul_log_add_le_rpow_eventually
    (α := (3 : ℝ) / 2 - ε / 20) (C := 40) (D := 0) (by linarith)
  obtain ⟨X₂, _, hX₂⟩ := mul_rpow_le_rpow_eventually
    (a := (3 : ℝ) / 2 - ε / 10) (b := (3 : ℝ) / 2 - ε / 20) (C := 2) (by linarith)
  obtain ⟨X₃, _, hX₃⟩ := mul_rpow_le_rpow_eventually
    (a := (1 : ℝ) / 500) (b := (1 : ℝ) / 100) (C := 2) (by norm_num)
  obtain ⟨X₄, _, hX₄⟩ := mul_rpow_le_rpow_eventually
    (a := (0 : ℝ)) (b := (1 : ℝ) / 1000) (C := 16) (by norm_num)
  obtain ⟨X₅, _, hX₅⟩ := mul_log_add_le_rpow_eventually
    (α := (1 : ℝ) / 102) (C := 2) (D := 0) (by norm_num)
  set L₀ : ℝ := max (max (max X₁ X₂) (max X₃ X₄))
    (max (max 10 (2 * (C₁ + 1))) (max (4 * C₁ + 4) ((2 * C₂ + 2 * C₁ + 4) * bumpConst)))
  set P₀ : ℝ := max (max (exp L₀) X₅) 4
  refine ⟨C₁, C₂, P₀, fun P hP => ?_⟩
  have hP4 : 4 ≤ P := le_trans (le_max_right _ _) hP
  have hP2 : 2 ≤ P := by linarith
  have hlogP_ge_L0 : L₀ ≤ log P := by
    have hexp : exp L₀ ≤ P := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hP
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp
  have hlogP10 : 10 ≤ log P :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))
      hlogP_ge_L0
  have hlogP1 : 1 ≤ log P := by linarith
  have hlogP_pos : 0 < log P := by linarith
  have hcard_small : 2 * (C₁ + 1) ≤ log P ^ (99 : ℕ) := by
    have hle : 2 * (C₁ + 1) ≤ log P :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
        hlogP_ge_L0
    exact le_trans hle (le_self_pow₀ hlogP1 (by omega))
  have hEq1 : 4 * C₁ + 4 ≤ log P ^ (49 : ℕ) := by
    have hle : 4 * C₁ + 4 ≤ log P :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
        hlogP_ge_L0
    exact le_trans hle (le_self_pow₀ hlogP1 (by omega))
  have hEq2 : (2 * C₂ + 2 * C₁ + 4) * bumpConst ≤ log P ^ (59 : ℕ) := by
    have hle : (2 * C₂ + 2 * C₁ + 4) * bumpConst ≤ log P :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
        hlogP_ge_L0
    exact le_trans hle (le_self_pow₀ hlogP1 (by omega))
  have hP_card_pos : 2 * log P ^ (101 : ℕ) ≤ P := by
    have hP_X5 : X₅ ≤ P := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hP
    have h5 := hX₅ P hP_X5
    rw [add_zero] at h5
    have hlog_le : log P ≤ P ^ ((1 : ℝ) / 102) := by linarith
    have hpow := pow_le_pow_left₀ hlogP_pos.le hlog_le 101
    have hrpow : (P ^ ((1 : ℝ) / 102)) ^ (101 : ℕ) = P ^ ((101 : ℝ) / 102) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    rw [hrpow] at hpow
    have h2log : 2 * log P ^ (101 : ℕ) ≤ 2 * P ^ ((101 : ℝ) / 102) := by linarith
    have hP102 : 2 ≤ P ^ ((1 : ℝ) / 102) := by
      have hlog2 : 2 ≤ 2 * log P := by linarith
      exact le_trans hlog2 h5
    have hsplit : P ^ ((101 : ℝ) / 102) * P ^ ((1 : ℝ) / 102) = P := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    nlinarith [Real.rpow_pos_of_pos (show 0 < P by linarith) ((101 : ℝ) / 102)]
  have hcoeff_absorb :
      20 * log (log P) + log P ^ ((3 : ℝ) / 2 - ε / 10) ≤ log P ^ ((3 : ℝ) / 2 - ε / 20) := by
    have hL_X1 : X₁ ≤ log P :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
        hlogP_ge_L0
    have hL_X2 : X₂ ≤ log P :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _))
        hlogP_ge_L0
    have ha := hX₁ (log P) hL_X1
    have hb := hX₂ (log P) hL_X2
    linarith only [ha, hb]
  have hN0_log : 2 * log P ^ ((1 : ℝ) / 500) ≤ log P ^ ((1 : ℝ) / 100) := by
    have hL_X3 : X₃ ≤ log P :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))
        hlogP_ge_L0
    exact hX₃ (log P) hL_X3
  have hN0_ge : 16 ≤ log P ^ ((1 : ℝ) / 1000) := by
    have hL_X4 : X₄ ≤ log P :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _))
        hlogP_ge_L0
    simpa using hX₄ (log P) hL_X4
  have hhi_le : scaleHi P ≤ 2 * P := scaleHi_le_two_mul (by linarith) (by linarith)
  have hP_le_hi : P ≤ scaleHi P := by
    unfold scaleHi; linarith [div_nonneg (show 0 ≤ P by linarith) (pow_nonneg hlogP_pos.le 100)]
  refine ⟨hε0, hε1, hC₁, hC₂, hP2, hlogP10, hcard_small, hP_card_pos, hEq1, hEq2,
    hcoeff_absorb, hN0_log, hN0_ge, ?_, ?_⟩
  · intro N M j hj hN hM
    have h := h1 P P (scaleHi P) N M j hP2 le_rfl hP_le_hi hhi_le hj (by simpa using hN)
      (by simpa using hM)
    simpa [primeWindow, Real.rpow_natCast] using h
  · intro N M B j W hj hN hM hW
    have h := h2 P P (scaleHi P) N M B j W hP2 le_rfl hP_le_hi hhi_le hj (by simpa using hN)
      (by simpa using hM) hW
    simpa [primeWindow, Real.rpow_natCast] using h

lemma CovSetup.card_approx {ε C₁ C₂ P : ℝ} (hs : CovSetup ε C₁ C₂ P) :
    |((primeWindow P).card : ℝ) - scaleLen P / log P| ≤ (C₁ + 1) * P / log P ^ (200 : ℕ) := by
  have h0 := hs.hequid_i 0 0 1 le_rfl (by simp only [abs_zero]; positivity)
    (by simp only [abs_zero]; positivity)
  simp only [zero_div, add_zero, eChar_zero] at h0
  exact primeWindow_card_approx hs.hP_ge2 (by linarith [hs.hlogP_ge]) h0

lemma CovSetup.primeWindow_nonempty {ε C₁ C₂ P : ℝ} (hs : CovSetup ε C₁ C₂ P) :
    (primeWindow P).Nonempty := by
  rw [← Finset.card_pos]
  have hlogP_pos : 0 < log P := by linarith [hs.hlogP_ge]
  have hP_pos : 0 < P := by linarith [hs.hP_ge2]
  have hM₀_eq : scaleLen P / log P = P / log P ^ (101 : ℕ) := by
    unfold scaleLen; rw [div_div, ← pow_succ]
  have hM₀_ge1 : 2 ≤ scaleLen P / log P := by
    rw [hM₀_eq, le_div_iff₀ (pow_pos hlogP_pos 101)]
    exact hs.hP_card_pos
  have herr : (C₁ + 1) * P / log P ^ (200 : ℕ) ≤ (scaleLen P / log P) / 2 := by
    rw [hM₀_eq]
    have hsplit : log P ^ (200 : ℕ) = log P ^ (101 : ℕ) * log P ^ (99 : ℕ) := by rw [← pow_add]
    rw [hsplit]
    have h1 : (C₁ + 1) * P / (log P ^ (101 : ℕ) * log P ^ (99 : ℕ)) =
        (P / log P ^ (101 : ℕ)) * ((C₁ + 1) / log P ^ (99 : ℕ)) := by ring
    rw [h1]
    have h2 : (C₁ + 1) / log P ^ (99 : ℕ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (pow_pos hlogP_pos 99) (by norm_num)]
      linarith only [hs.hcard_small]
    have h3 : 0 ≤ P / log P ^ (101 : ℕ) := by positivity
    nlinarith only [h2, h3]
  have hlo : 1 ≤ ((primeWindow P).card : ℝ) := by
    have := (abs_le.mp hs.card_approx).1
    linarith only [this, herr, hM₀_ge1]
  exact_mod_cast (by linarith only [hlo] : (0 : ℝ) < ((primeWindow P).card : ℝ))

/-- **Equation (3.9)**: expectation vs integral for `e(N'/p + M'/p^j)` with absorbed error
`1 / (log P)^50`. -/
lemma CovSetup.avg_eChar_approx {ε C₁ C₂ P N M : ℝ} {j : ℕ} (hs : CovSetup ε C₁ C₂ P)
    (hj : 1 ≤ j)
    (hN : |N| ≤ exp (log P ^ ((3 : ℝ) / 2 - ε / 20)))
    (hM : |M| ≤ exp (log P ^ ((3 : ℝ) / 2 - ε / 20))) :
    ‖primeAvgC P (fun p => eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)) -
      (scaleLen P : ℂ)⁻¹ * ∫ t in P..scaleHi P, eChar (N / t + M / t ^ j)‖ ≤
      1 / log P ^ (50 : ℕ) := by
  have hP_pos : 0 < P := by linarith [hs.hP_ge2]
  have hlogP_pos : 0 < log P := by linarith [hs.hlogP_ge]
  let f : ℝ → ℂ := fun t => eChar (N / t + M / t ^ j)
  have hf_cont : ContinuousOn f (Set.Icc P (scaleHi P)) := by
    unfold f eChar
    refine Complex.continuous_exp.comp_continuousOn ?_
    refine continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ?_)
    exact (continuousOn_const.div continuousOn_id fun t ht => (lt_of_lt_of_le hP_pos ht.1).ne').add
      (continuousOn_const.div (continuousOn_id.pow j) fun t ht =>
        pow_ne_zero j (lt_of_lt_of_le hP_pos ht.1).ne')
  have h := primeAvgC_sub_integral_le hs.hC₁_pos hs.hP_ge2 (by linarith [hs.hlogP_ge])
    zero_le_one hs.hcard_small hs.card_approx hf_cont
    (fun t _ => by simp [f, norm_eChar]) (hs.hequid_i N M j hj hN hM)
  have hsimp : (2 * log P ^ (101 : ℕ) / P) * (C₁ * P / log P ^ (200 : ℕ)) +
      (2 * C₁ + 4) * 1 / log P ^ (99 : ℕ) = (4 * C₁ + 4) / log P ^ (99 : ℕ) := by
    have hsplit : log P ^ (200 : ℕ) = log P ^ (101 : ℕ) * log P ^ (99 : ℕ) := by rw [← pow_add]
    rw [hsplit]
    field_simp [hP_pos.ne', (pow_pos hlogP_pos 99).ne', (pow_pos hlogP_pos 101).ne']
    ring
  rw [hsimp] at h
  have hbound : (4 * C₁ + 4) / log P ^ (99 : ℕ) ≤ 1 / log P ^ (50 : ℕ) := by
    have hsplit : log P ^ (99 : ℕ) = log P ^ (50 : ℕ) * log P ^ (49 : ℕ) := by rw [← pow_add]
    rw [hsplit, div_le_div_iff₀ (mul_pos (pow_pos hlogP_pos 50) (pow_pos hlogP_pos 49))
      (pow_pos hlogP_pos 50)]
    have hpos50 : 0 < log P ^ (50 : ℕ) := pow_pos hlogP_pos 50
    have hmul := mul_le_mul_of_nonneg_left hs.hEq1_absorb hpos50.le
    linarith only [hmul]
  exact le_trans h hbound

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
  have hW : SmoothPeriodic2D W (bumpConst / η ^ 3) := smoothPeriodic2D_periodicBump_snd hη hη5
  have hsum := hs.hequid_ii 0 M (bumpConst / η ^ 3) j W hj
    (by simp only [abs_zero]; positivity) hM hW
  let f : ℝ → ℂ := fun t => (periodicBump η (M / t ^ j) : ℂ)
  have hf_cont : ContinuousOn f (Set.Icc P (scaleHi P)) := by
    have hc : Continuous (periodicBump η) := (contDiff_periodicBump hη hη5).continuous
    exact Complex.continuous_ofReal.comp_continuousOn
      (hc.comp_continuousOn (continuousOn_const.div (continuousOn_id.pow j)
        fun t ht => pow_ne_zero j (lt_of_lt_of_le hP_pos ht.1).ne'))
  have hf_ub : ∀ t ∈ Set.Icc P (scaleHi P), ‖f t‖ ≤ bumpConst / η ^ 3 := fun t _ => by
    have := hW.bound_y 0 (by omega) 0 (M / t ^ j)
    simpa [W, f] using this
  have h := primeAvgC_sub_integral_le hs.hC₁_pos hs.hP_ge2 (by linarith [hs.hlogP_ge])
    hW.nonneg_B hs.hcard_small hs.card_approx hf_cont hf_ub hsum
  have hlhs_eq : ‖primeAvgC P (fun p => f (p : ℝ)) -
      (scaleLen P : ℂ)⁻¹ * ∫ t in P..scaleHi P, f t‖ =
      |primeAvg P (fun p => periodicBump η (M / (p : ℝ) ^ j)) -
        (scaleLen P)⁻¹ * ∫ t in P..scaleHi P, periodicBump η (M / t ^ j)| := by
    have h1 : primeAvgC P (fun p => f (p : ℝ)) =
        (primeAvg P (fun p => periodicBump η (M / (p : ℝ) ^ j)) : ℂ) :=
      primeAvgC_ofReal P _
    have h2 : (∫ t in P..scaleHi P, f t) =
        Complex.ofReal (∫ t in P..scaleHi P, periodicBump η (M / t ^ j)) := by
      dsimp only [f]
      exact intervalIntegral.integral_ofReal
    rw [h1, h2]
    have h3 : ((primeAvg P (fun p => periodicBump η (M / (p : ℝ) ^ j)) : ℝ) : ℂ) -
        (scaleLen P : ℂ)⁻¹ * Complex.ofReal (∫ t in P..scaleHi P, periodicBump η (M / t ^ j)) =
        Complex.ofReal (primeAvg P (fun p => periodicBump η (M / (p : ℝ) ^ j)) -
          (scaleLen P)⁻¹ * ∫ t in P..scaleHi P, periodicBump η (M / t ^ j)) := by
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv]
    rw [h3, Complex.norm_real, Real.norm_eq_abs]
  rw [hlhs_eq] at h
  have hsimp : (2 * log P ^ (101 : ℕ) / P) * (C₂ * (bumpConst / η ^ 3) * P / log P ^ (200 : ℕ)) +
      (2 * C₁ + 4) * (bumpConst / η ^ 3) / log P ^ (99 : ℕ) =
      ((2 * C₂ + 2 * C₁ + 4) * bumpConst) / (η ^ 3 * log P ^ (99 : ℕ)) := by
    have hsplit : log P ^ (200 : ℕ) = log P ^ (101 : ℕ) * log P ^ (99 : ℕ) := by rw [← pow_add]
    rw [hsplit]
    field_simp [hP_pos.ne', (pow_pos hη 3).ne', (pow_pos hlogP_pos 99).ne',
      (pow_pos hlogP_pos 101).ne']
    ring
  rw [hsimp] at h
  have hbound : ((2 * C₂ + 2 * C₁ + 4) * bumpConst) / (η ^ 3 * log P ^ (99 : ℕ)) ≤
      1 / (η ^ 3 * log P ^ (40 : ℕ)) := by
    have hsplit : log P ^ (99 : ℕ) = log P ^ (40 : ℕ) * log P ^ (59 : ℕ) := by rw [← pow_add]
    rw [hsplit, div_le_div_iff₀ (by positivity) (by positivity)]
    have hpos : 0 < η ^ 3 * log P ^ (40 : ℕ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hs.hEq2_absorb hpos.le
    linarith only [hmul]
  exact le_trans h hbound

/-- For `t ∈ [P, scaleHi P]` and `k ≤ 2 * √(log P)`, `(t / P)^k ≤ 2` (when `log P ≥ 10`). -/
lemma ratio_pow_le_two {P t : ℝ} {k : ℕ} (hP : 2 ≤ P) (hlogP : 10 ≤ log P)
    (ht1 : 0 ≤ t) (ht2 : t ≤ scaleHi P) (hk : (k : ℝ) ≤ 2 * Real.sqrt (log P)) :
    (t / P) ^ k ≤ 2 := by
  have hP_pos : 0 < P := by linarith
  have hlogP_pos : 0 < log P := by linarith
  have hratio : t / P ≤ 1 + 1 / log P ^ (100 : ℕ) := by
    rw [div_le_iff₀ hP_pos]
    unfold scaleHi at ht2
    have heq : (1 + 1 / log P ^ (100 : ℕ)) * P = P + P / log P ^ (100 : ℕ) := by ring
    linarith only [ht2, heq]
  have hratio_exp : t / P ≤ exp (1 / log P ^ (100 : ℕ)) :=
    le_trans hratio (by linarith [Real.add_one_le_exp (1 / log P ^ (100 : ℕ))])
  have hpow_le : (t / P) ^ k ≤ exp ((k : ℝ) / log P ^ (100 : ℕ)) := by
    calc (t / P) ^ k ≤ (exp (1 / log P ^ (100 : ℕ))) ^ k :=
          pow_le_pow_left₀ (div_nonneg ht1 hP_pos.le) hratio_exp k
      _ = exp ((k : ℝ) * (1 / log P ^ (100 : ℕ))) := (Real.exp_nat_mul _ k).symm
      _ = exp ((k : ℝ) / log P ^ (100 : ℕ)) := by ring_nf
  have hexp_le : (k : ℝ) / log P ^ (100 : ℕ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (pow_pos hlogP_pos 100) (by norm_num)]
    have hsqrt : Real.sqrt (log P) ≤ log P := by
      have : Real.sqrt (log P) ≤ Real.sqrt ((log P) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_sq hlogP_pos.le] at this
    have hpow2 : log P ^ (2 : ℕ) ≤ log P ^ (100 : ℕ) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    nlinarith only [hk, hsqrt, hpow2, hlogP]
  have hexp_half : exp ((1 : ℝ) / 2) ≤ 2 := by
    have hsq : (exp ((1 : ℝ) / 2)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      have h : (exp ((1 : ℝ) / 2)) ^ 2 = exp 1 := by rw [sq, ← Real.exp_add]; norm_num
      rw [h]
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
  exact le_trans hpow_le (le_trans (Real.exp_le_exp.mpr hexp_le) hexp_half)

/-- Average integral of `periodicBump η (M / t^j)` over `[P, scaleHi P]` is at most `16 * η`. -/
lemma avg_integral_periodicBump_le {P M η : ℝ} {j : ℕ}
    (hP : 2 ≤ P) (hlogP : 10 ≤ log P)
    (hj1 : 1 ≤ j) (hj_hi : (j : ℝ) ≤ Real.sqrt (log P))
    (hη : 0 < η) (hη5 : η ≤ 1 / 5)
    (hM_lo : P ^ j * log P ^ (1000 : ℕ) ≤ M) :
    (scaleLen P)⁻¹ * ∫ t in P..scaleHi P, periodicBump η (M / t ^ j) ≤ 16 * η := by
  have hP_pos : 0 < P := by linarith
  have hlogP_pos : 0 < log P := by linarith
  have hlen_pos : 0 < scaleLen P := by unfold scaleLen; positivity
  have hle : P ≤ scaleHi P := by
    unfold scaleHi
    have : 0 < P / log P ^ (100 : ℕ) := hlen_pos
    linarith only [this]
  have hM_pos : 0 < M := lt_of_lt_of_le (mul_pos (pow_pos hP_pos j) (pow_pos hlogP_pos 1000)) hM_lo
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  let h : ℝ → ℝ := fun t => M / t ^ j
  let h' : ℝ → ℝ := fun t => -((j : ℝ) * M / t ^ (j + 1))
  have hh_deriv : ∀ t ∈ Set.uIcc P (scaleHi P), HasDerivAt h (h' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hle] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le hP_pos ht.1
    have hpow := hasDerivAt_pow j t
    have hdiv := (hasDerivAt_const t M).div hpow (pow_ne_zero j ht_pos.ne')
    refine hdiv.congr_deriv ?_
    dsimp only [h']
    have hne : t ≠ 0 := ht_pos.ne'
    have hj_sub : t ^ (j - 1) * t = t ^ j := by
      cases j with
      | zero => omega
      | succ k => simp [pow_succ]
    have hpow_j1 : t ^ (j + 1) = t ^ j * t := pow_succ t j
    have hpow_2j : (t ^ j) ^ 2 = t ^ j * t ^ j := sq _
    rw [zero_mul, zero_sub, neg_div, neg_inj,
      div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero j hne)) (pow_ne_zero (j + 1) hne),
      hpow_j1, hpow_2j]
    calc M * ((j : ℝ) * t ^ (j - 1)) * (t ^ j * t)
        = (t ^ (j - 1) * t) * t ^ j * ((j : ℝ) * M) := by ring
      _ = (j : ℝ) * M * (t ^ j * t ^ j) := by rw [hj_sub]; ring
  have hh'_cont : ContinuousOn h' (Set.uIcc P (scaleHi P)) := by
    rw [Set.uIcc_of_le hle]
    exact (continuousOn_const.div (continuousOn_id.pow (j + 1))
      fun t ht => pow_ne_zero (j + 1) (lt_of_lt_of_le hP_pos ht.1).ne').neg
  have hbump_cont : Continuous (periodicBump η) := (contDiff_periodicBump hη hη5).continuous
  -- Derivative bounds on `I`: `j*M / (2 * P^(j+1)) ≤ -h'(t) ≤ j*M / P^(j+1)`.
  set dLo : ℝ := (j : ℝ) * M / (2 * P ^ (j + 1))
  set dHi : ℝ := (j : ℝ) * M / P ^ (j + 1)
  have hdLo_pos : 0 < dLo := by dsimp only [dLo]; positivity
  have hderiv_bounds : ∀ t ∈ Set.Icc P (scaleHi P), dLo ≤ -h' t ∧ -h' t ≤ dHi := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hP_pos ht.1
    have hr : (t / P) ^ (j + 1) ≤ 2 := by
      apply ratio_pow_le_two hP hlogP ht_pos.le ht.2
      have hsqrt1 : 1 ≤ Real.sqrt (log P) := by
        rw [Real.le_sqrt zero_le_one hlogP_pos.le]; linarith
      push_cast; linarith
    have ht_pow_le : t ^ (j + 1) ≤ 2 * P ^ (j + 1) := by
      rw [div_pow, div_le_iff₀ (pow_pos hP_pos (j + 1))] at hr
      exact hr
    have hP_pow_le : P ^ (j + 1) ≤ t ^ (j + 1) := pow_le_pow_left₀ hP_pos.le ht.1 (j + 1)
    dsimp only [h', dLo, dHi]
    rw [neg_neg]
    exact ⟨div_le_div_of_nonneg_left (by positivity) (pow_pos ht_pos (j + 1)) ht_pow_le,
      div_le_div_of_nonneg_left (by positivity) (pow_pos hP_pos (j + 1)) hP_pow_le⟩
  -- Change of variables:
  -- `∫_P^{scaleHi P} (-h' t) * periodicBump η (h t) = ∫_{h(scaleHi P)}^{h(P)} periodicBump η`.
  have hcov : ∫ t in P..scaleHi P, (-h' t) * periodicBump η (h t) =
      ∫ u in h (scaleHi P)..h P, periodicBump η u := by
    have hsub := intervalIntegral.integral_deriv_smul_comp hh_deriv hh'_cont hbump_cont
    simp only [smul_eq_mul, Function.comp_apply] at hsub
    rw [intervalIntegral.integral_symm (h P) (h (scaleHi P)), ← hsub,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => by ring
  -- Bound `∫ periodicBump (h t)` by `dLo⁻¹ * ∫ (-h' t) * periodicBump (h t)`.
  have hcomp_cont : ContinuousOn (fun t => periodicBump η (h t)) (Set.Icc P (scaleHi P)) :=
    hbump_cont.comp_continuousOn (continuousOn_const.div (continuousOn_id.pow j)
      fun t ht => pow_ne_zero j (lt_of_lt_of_le hP_pos ht.1).ne')
  have hstep1 : dLo * ∫ t in P..scaleHi P, periodicBump η (h t) ≤
      ∫ u in h (scaleHi P)..h P, periodicBump η u := by
    rw [← hcov, ← intervalIntegral.integral_const_mul]
    have hneg_cont : ContinuousOn (fun t => -h' t) (Set.Icc P (scaleHi P)) :=
      (hh'_cont.mono (by rw [Set.uIcc_of_le hle])).neg
    refine intervalIntegral.integral_mono_on hle
      (hcomp_cont.const_mul dLo |>.intervalIntegrable_of_Icc hle)
      ((hneg_cont.mul hcomp_cont).intervalIntegrable_of_Icc hle)
      fun t ht => mul_le_mul_of_nonneg_right (hderiv_bounds t ht).1 (periodicBump_nonneg η _)
  -- Compare `h P - h (scaleHi P)` with `dLo * scaleLen P` and `dHi * scaleLen P`.
  have hdiff_eq : h P - h (scaleHi P) = ∫ t in P..scaleHi P, -h' t := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hh_deriv hh'_cont.intervalIntegrable
    rw [intervalIntegral.integral_neg, hftc]; ring
  have hdiff_lo : dLo * scaleLen P ≤ h P - h (scaleHi P) := by
    rw [hdiff_eq]
    calc dLo * scaleLen P = ∫ _t in P..scaleHi P, dLo := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          have : scaleHi P - P = scaleLen P := by unfold scaleHi scaleLen; ring
          rw [this, mul_comm]
      _ ≤ ∫ t in P..scaleHi P, -h' t :=
          intervalIntegral.integral_mono_on hle intervalIntegrable_const
            ((hh'_cont.mono (by rw [Set.uIcc_of_le hle])).neg.intervalIntegrable_of_Icc hle)
            fun t ht => (hderiv_bounds t ht).1
  have hdiff_hi : h P - h (scaleHi P) ≤ dHi * scaleLen P := by
    rw [hdiff_eq]
    calc ∫ t in P..scaleHi P, -h' t
        ≤ ∫ _t in P..scaleHi P, dHi :=
          intervalIntegral.integral_mono_on hle
            ((hh'_cont.mono (by rw [Set.uIcc_of_le hle])).neg.intervalIntegrable_of_Icc hle)
            intervalIntegrable_const fun t ht => (hderiv_bounds t ht).2
      _ = dHi * scaleLen P := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          have : scaleHi P - P = scaleLen P := by unfold scaleHi scaleLen; ring
          rw [this, mul_comm]
  have hdiff_ge2 : 2 ≤ h P - h (scaleHi P) := by
    have h1 : 2 ≤ dLo * scaleLen P := by
      dsimp only [dLo]; unfold scaleLen
      have hpow_j1 : P ^ (j + 1) = P ^ j * P := pow_succ P j
      rw [hpow_j1]
      have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      have hM_div : log P ^ (1000 : ℕ) ≤ M / P ^ j :=
        (le_div_iff₀ (pow_pos hP_pos j)).mpr (by linarith only [hM_lo])
      have hsimp : (j : ℝ) * M / (2 * (P ^ j * P)) * (P / log P ^ (100 : ℕ)) =
          ((j : ℝ) / 2) * ((M / P ^ j) / log P ^ (100 : ℕ)) := by
        field_simp [hP_pos.ne', (pow_pos hP_pos j).ne', (pow_pos hlogP_pos 100).ne']
      rw [hsimp]
      have hsplit : log P ^ (1000 : ℕ) = log P ^ (100 : ℕ) * log P ^ (900 : ℕ) := by rw [← pow_add]
      have hfrac : log P ^ (900 : ℕ) ≤ (M / P ^ j) / log P ^ (100 : ℕ) := by
        rw [le_div_iff₀ (pow_pos hlogP_pos 100), mul_comm, ← hsplit]
        exact hM_div
      have h900 : 4 ≤ log P ^ (900 : ℕ) :=
        le_trans (by linarith only [hlogP]) (le_self_pow₀ (by linarith only [hlogP]) (by omega))
      nlinarith only [hj_ge1, hfrac, h900]
    linarith only [h1, hdiff_lo]
  have hu_le : h (scaleHi P) ≤ h P := by linarith only [hdiff_ge2]
  have hint_u := integral_periodicBump_le hη hη5 hu_le
  have hdHi_eq : dHi = 2 * dLo := by dsimp only [dHi, dLo]; ring
  have hcombine : ∫ u in h (scaleHi P)..h P, periodicBump η u ≤
      (dLo * scaleLen P) * (16 * η) := by
    calc ∫ u in h (scaleHi P)..h P, periodicBump η u
        ≤ (h P - h (scaleHi P) + 2) * (4 * η) := hint_u
      _ ≤ (2 * (h P - h (scaleHi P))) * (4 * η) := by gcongr; linarith only [hdiff_ge2]
      _ ≤ (2 * (dHi * scaleLen P)) * (4 * η) := by gcongr
      _ = (dLo * scaleLen P) * (16 * η) := by rw [hdHi_eq]; ring
  have hfinal : dLo * (∫ t in P..scaleHi P, periodicBump η (h t)) ≤
      (dLo * scaleLen P) * (16 * η) := le_trans hstep1 hcombine
  rw [inv_mul_le_iff₀ hlen_pos]
  have hdiv := le_of_mul_le_mul_left (show dLo * ∫ t in P..scaleHi P, periodicBump η (h t) ≤
      dLo * (scaleLen P * (16 * η)) by linarith only [hfinal]) hdLo_pos
  exact hdiv

/-- **Equations (3.10) and (3.11)**: small-distance probability bound
`ℙ(distZ(M / p^j) ≤ 1 / √N₀) ≤ 17 / √N₀` for `1 ≤ N₀ ≤ (log P)^20`. -/
lemma CovSetup.prob_distZ_small {ε C₁ C₂ P M : ℝ} {j N₀ : ℕ} (hs : CovSetup ε C₁ C₂ P)
    (hj1 : 1 ≤ j) (hj_hi : (j : ℝ) ≤ Real.sqrt (log P))
    (hN0_lo : 1 ≤ N₀) (hN0_hi : (N₀ : ℝ) ≤ log P ^ (20 : ℕ))
    (hM_lo : P ^ j * log P ^ (1000 : ℕ) ≤ M)
    (hM_hi : M ≤ exp (log P ^ ((3 : ℝ) / 2 - ε / 10))) :
    primeAvg P (fun p => if distZ (M / (p : ℝ) ^ j) ≤ (Real.sqrt N₀)⁻¹ then (1 : ℝ) else 0) ≤
      17 / Real.sqrt N₀ := by
  set η : ℝ := (Real.sqrt N₀)⁻¹
  have hN0_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (show 0 < N₀ by omega)
  have hsqrt_pos : 0 < Real.sqrt N₀ := Real.sqrt_pos.mpr hN0_pos
  have hη_pos : 0 < η := inv_pos.mpr hsqrt_pos
  have h17_eq : 17 / Real.sqrt N₀ = 17 * η := by dsimp only [η]; ring
  rw [h17_eq]
  by_cases hη5 : η ≤ 1 / 5
  · -- Upper bound indicator by `periodicBump η`.
    have hpt : primeAvg P (fun p => if distZ (M / (p : ℝ) ^ j) ≤ η then (1 : ℝ) else 0) ≤
        primeAvg P (fun p => periodicBump η (M / (p : ℝ) ^ j)) := by
      refine primeAvg_le_primeAvg fun p _ => ?_
      split_ifs with h
      · rw [periodicBump_eq_one_of_distZ_le hη_pos h]
      · exact periodicBump_nonneg η _
    have hM_abs : |M| ≤ exp (log P ^ ((3 : ℝ) / 2 - ε / 20)) := by
      have hM_nn : 0 ≤ M := le_trans (by have := hs.hP_ge2; have := hs.hlogP_ge; positivity) hM_lo
      rw [abs_of_nonneg hM_nn]
      have hloglog : 0 ≤ 20 * log (log P) := by
        have : 1 ≤ log P := by linarith [hs.hlogP_ge]
        exact mul_nonneg (by norm_num) (Real.log_nonneg this)
      exact le_trans hM_hi (Real.exp_le_exp.mpr (by linarith only [hloglog, hs.hcoeff_absorb]))
    have happrox := hs.avg_periodicBump_approx hj1 hη_pos hη5 hM_abs
    have hint := avg_integral_periodicBump_le hs.hP_ge2 hs.hlogP_ge hj1 hj_hi hη_pos hη5 hM_lo
    -- Show error `1 / (η^3 * (log P)^40) ≤ η`.
    have herr_le : 1 / (η ^ 3 * log P ^ (40 : ℕ)) ≤ η := by
      have hlogP_pos : 0 < log P := by linarith [hs.hlogP_ge]
      rw [div_le_iff₀ (by positivity)]
      have hη4 : η ^ 4 = ((N₀ : ℝ) ^ 2)⁻¹ := by
        dsimp only [η]
        rw [inv_pow]
        have hsq : Real.sqrt N₀ ^ 4 = (N₀ : ℝ) ^ 2 := by
          have : Real.sqrt N₀ ^ 2 = (N₀ : ℝ) := Real.sq_sqrt hN0_pos.le
          calc Real.sqrt N₀ ^ 4 = (Real.sqrt N₀ ^ 2) ^ 2 := by ring
            _ = (N₀ : ℝ) ^ 2 := by rw [this]
        rw [hsq]
      have hprod : η * (η ^ 3 * log P ^ (40 : ℕ)) = η ^ 4 * log P ^ (40 : ℕ) := by ring
      rw [hprod, hη4, inv_mul_eq_div, one_le_div (sq_pos_of_pos hN0_pos)]
      calc (N₀ : ℝ) ^ 2 ≤ (log P ^ (20 : ℕ)) ^ 2 := pow_le_pow_left₀ hN0_pos.le hN0_hi 2
        _ = log P ^ (40 : ℕ) := by rw [← pow_mul]
    have habs_hi := (abs_le.mp happrox).2
    linarith only [hpt, habs_hi, hint, herr_le]
  · push Not at hη5
    have hle1 : primeAvg P (fun p => if distZ (M / (p : ℝ) ^ j) ≤ η then (1 : ℝ) else 0) ≤ 1 := by
      calc primeAvg P (fun p => if distZ (M / (p : ℝ) ^ j) ≤ η then (1 : ℝ) else 0)
          ≤ primeAvg P (fun _ => (1 : ℝ)) :=
            primeAvg_le_primeAvg fun _ _ => by split_ifs <;> norm_num
        _ = 1 := primeAvg_const hs.primeWindow_nonempty 1
    linarith only [hle1, hη5]

/-! ## Part 5: Oscillatory Integral Corollaries on `I = [P, scaleHi P]` -/

/-- First-derivative oscillatory integral bound on `[P, scaleHi P]` for `e(K / t)` when
`|K| ≥ P * (log P)^1000`. -/
lemma avg_integral_eChar_div_le {P K : ℝ} (hP : 2 ≤ P) (hlogP : 10 ≤ log P)
    (hK : P * log P ^ (1000 : ℕ) ≤ |K|) :
    ‖(scaleLen P : ℂ)⁻¹ * ∫ t in P..scaleHi P, eChar (K / t)‖ ≤ 3 / log P ^ (900 : ℕ) := by
  have hP_pos : 0 < P := by linarith
  have hlogP_pos : 0 < log P := by linarith
  have hlen_pos : 0 < scaleLen P := by unfold scaleLen; positivity
  have hle : P ≤ scaleHi P := by
    unfold scaleHi
    have : 0 < P / log P ^ (100 : ℕ) := hlen_pos
    linarith only [this]
  have hhi_le : scaleHi P ≤ 2 * P := scaleHi_le_two_mul hP_pos.le (by linarith)
  set lam : ℝ := log P ^ (1000 : ℕ) / (4 * P)
  have hlam : 0 < lam := by dsimp only [lam]; positivity
  let φ : ℝ → ℝ := fun t => K / t
  let φ' : ℝ → ℝ := fun t => -K / t ^ 2
  let φ'' : ℝ → ℝ := fun t => 2 * K / t ^ 3
  have hφ : ∀ t ∈ Set.Icc P (scaleHi P), HasDerivAt φ (φ' t) t := by
    intro t ht
    have ht_ne : t ≠ 0 := (lt_of_lt_of_le hP_pos ht.1).ne'
    exact ((hasDerivAt_const t K).div (hasDerivAt_id t) ht_ne).congr_deriv (by
      simp only [φ', id_eq, zero_mul, zero_sub, mul_one])
  have hφ' : ∀ t ∈ Set.Icc P (scaleHi P), HasDerivAt φ' (φ'' t) t := by
    intro t ht
    have ht_ne : t ≠ 0 := (lt_of_lt_of_le hP_pos ht.1).ne'
    have hdiv := (hasDerivAt_const t (-K)).div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht_ne)
    refine hdiv.congr_deriv ?_
    dsimp only [φ'']
    field_simp
    ring
  have hφ''_cont : ContinuousOn φ'' (Set.Icc P (scaleHi P)) :=
    continuousOn_const.div (continuousOn_id.pow 3)
      fun t ht => pow_ne_zero 3 (lt_of_lt_of_le hP_pos ht.1).ne'
  have hφ''_sign : (∀ t ∈ Set.Icc P (scaleHi P), 0 ≤ φ'' t) ∨
      (∀ t ∈ Set.Icc P (scaleHi P), φ'' t ≤ 0) := by
    rcases le_or_gt 0 K with hK0 | hK0
    · left; intro t ht; dsimp only [φ'']
      exact div_nonneg (by linarith) (pow_nonneg (le_trans hP_pos.le ht.1) 3)
    · right; intro t ht; dsimp only [φ'']
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg (le_trans hP_pos.le ht.1) 3)
  have hφ'_lb : ∀ t ∈ Set.Icc P (scaleHi P), lam ≤ |φ' t| := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hP_pos ht.1
    have ht_le : t ≤ 2 * P := le_trans ht.2 hhi_le
    dsimp only [φ', lam]
    rw [abs_div, abs_neg, abs_pow, abs_of_pos ht_pos]
    have ht2 : t ^ 2 ≤ 4 * P ^ 2 := by nlinarith only [ht_pos, ht_le, hP_pos]
    calc log P ^ (1000 : ℕ) / (4 * P)
        = (P * log P ^ (1000 : ℕ)) / (4 * P ^ 2) := by field_simp
      _ ≤ |K| / (4 * P ^ 2) := div_le_div_of_nonneg_right hK (by positivity)
      _ ≤ |K| / t ^ 2 := div_le_div_of_nonneg_left (abs_nonneg K) (sq_pos_of_pos ht_pos) ht2
  have hosc := oscillatory_first_deriv hle hlam hφ hφ' hφ''_cont hφ''_sign hφ'_lb
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlen_pos]
  calc (scaleLen P)⁻¹ * ‖∫ t in P..scaleHi P, eChar (K / t)‖
      ≤ (scaleLen P)⁻¹ * (2 / (Real.pi * lam)) :=
        mul_le_mul_of_nonneg_left hosc (inv_nonneg.mpr hlen_pos.le)
    _ = (8 / Real.pi) / log P ^ (900 : ℕ) := by
        unfold scaleLen; dsimp only [lam]
        have hsplit : log P ^ (1000 : ℕ) = log P ^ (100 : ℕ) * log P ^ (900 : ℕ) := by
          rw [← pow_add]
        rw [hsplit]
        field_simp [hP_pos.ne', Real.pi_ne_zero, (pow_pos hlogP_pos 100).ne',
          (pow_pos hlogP_pos 900).ne']
        ring
    _ ≤ 3 / log P ^ (900 : ℕ) := by
        refine div_le_div_of_nonneg_right ?_ (pow_nonneg hlogP_pos.le 900)
        rw [div_le_iff₀ Real.pi_pos]
        linarith [Real.pi_gt_three]

/-- Second-derivative oscillatory integral bound on `[P, scaleHi P]` for `e(A_c / t + B_c / t^j)`
when `2 ≤ j ≤ √(log P)` and `|B_c| ≥ P^j * (log P)^1000`. -/
lemma avg_integral_eChar_two_terms_le {P A_c B_c : ℝ} {j : ℕ}
    (hP : 2 ≤ P) (hlogP : 10 ≤ log P)
    (hj2 : 2 ≤ j) (hj_hi : (j : ℝ) ≤ Real.sqrt (log P))
    (hB : P ^ j * log P ^ (1000 : ℕ) ≤ |B_c|) :
    ‖(scaleLen P : ℂ)⁻¹ * ∫ t in P..scaleHi P, eChar (A_c / t + B_c / t ^ j)‖ ≤
      50 / log P ^ (400 : ℕ) := by
  have hP_pos : 0 < P := by linarith
  have hlogP_pos : 0 < log P := by linarith
  set Δ : ℝ := 1 / log P ^ (100 : ℕ)
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  have hΔ_le1 : Δ ≤ 1 := by
    dsimp only [Δ]
    exact div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (pow_nonneg hlogP_pos.le 100)
  set c : ℝ := (1 + Δ)⁻¹
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hc_ge_half : 1 / 2 ≤ c := by
    dsimp only [c]
    rw [one_div, inv_le_inv₀ (by norm_num) (by linarith)]
    linarith
  have hc_le1 : c ≤ 1 := by
    dsimp only [c]; exact inv_le_one_of_one_le₀ (by linarith)
  set a : ℝ := A_c / P
  set b : ℝ := B_c / P ^ j
  -- Change of variables `t = P / s` on `s ∈ [c, 1]`.
  have hcov : (∫ t in P..scaleHi P, eChar (A_c / t + B_c / t ^ j)) =
      (P : ℂ) * ∫ s in c..1, ((1 / s ^ 2 : ℝ) : ℂ) * eChar (a * s + b * s ^ j) := by
    let u : ℝ → ℝ := fun s => P / s
    let u' : ℝ → ℝ := fun s => -P / s ^ 2
    let F : ℝ → ℂ := fun t => eChar (A_c / t + B_c / t ^ j)
    have hu_deriv : ∀ s ∈ Set.uIcc c 1, HasDerivAt u (u' s) s := by
      intro s hs
      rw [Set.uIcc_of_le hc_le1] at hs
      have hs_ne : s ≠ 0 := (lt_of_lt_of_le hc_pos hs.1).ne'
      exact ((hasDerivAt_const s P).div (hasDerivAt_id s) hs_ne).congr_deriv (by
        simp only [u', id_eq, zero_mul, zero_sub, mul_one])
    have hu'_cont : ContinuousOn u' (Set.uIcc c 1) := by
      rw [Set.uIcc_of_le hc_le1]
      exact continuousOn_const.div (continuousOn_id.pow 2)
        fun s hs => pow_ne_zero 2 (lt_of_lt_of_le hc_pos hs.1).ne'
    have hF_cont : ContinuousOn F (u '' Set.uIcc c 1) := by
      unfold F eChar
      have hpos_img : ∀ t ∈ u '' Set.uIcc c 1, t ≠ 0 := by
        rintro t ⟨s, hs, rfl⟩
        rw [Set.uIcc_of_le hc_le1] at hs
        exact (div_pos hP_pos (lt_of_lt_of_le hc_pos hs.1)).ne'
      refine Complex.continuous_exp.comp_continuousOn ?_
      refine continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ?_)
      exact (continuousOn_const.div continuousOn_id hpos_img).add
        (continuousOn_const.div (continuousOn_id.pow j) fun t ht => pow_ne_zero j (hpos_img t ht))
    have hsub := intervalIntegral.integral_deriv_smul_comp' hu_deriv hu'_cont hF_cont
    have hu_c : u c = scaleHi P := by
      dsimp only [u, c, Δ]; unfold scaleHi
      field_simp [hP_pos.ne', (pow_pos hlogP_pos 100).ne']
    have hu_1 : u 1 = P := by dsimp only [u]; simp
    rw [hu_c, hu_1, intervalIntegral.integral_symm P (scaleHi P)] at hsub
    have hlhs : ∫ t in P..scaleHi P, F t =
        -(∫ s in c..1, u' s • (F ∘ u) s) := by
      have : -(∫ s in c..1, u' s • (F ∘ u) s) = - -(∫ t in P..scaleHi P, F t) :=
        congr_arg Neg.neg hsub
      simpa using this.symm
    rw [hlhs, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hc_le1] at hs
    have hs_ne : s ≠ 0 := (lt_of_lt_of_le hc_pos hs.1).ne'
    simp only [Function.comp_apply, Complex.real_smul, F, u, u', a, b]
    have harg : A_c / (P / s) + B_c / (P / s) ^ j = A_c / P * s + B_c / P ^ j * s ^ j := by
      rw [div_pow]; field_simp [hP_pos.ne', hs_ne, (pow_pos hP_pos j).ne', pow_ne_zero j hs_ne]
    rw [harg]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hs_ne]
  -- Apply `oscillatory_second_deriv_weighted` on `[c, 1]`.
  let φ : ℝ → ℝ := fun s => a * s + b * s ^ j
  let φ' : ℝ → ℝ := fun s => a + (j : ℝ) * b * s ^ (j - 1)
  let φ'' : ℝ → ℝ := fun s => (j : ℝ) * ((j - 1 : ℕ) : ℝ) * b * s ^ (j - 2)
  let g : ℝ → ℝ := fun s => 1 / s ^ 2
  let g' : ℝ → ℝ := fun s => -2 / s ^ 3
  have hφ : ∀ s ∈ Set.Icc c 1, HasDerivAt φ (φ' s) s := by
    intro s _
    have h1 : HasDerivAt (fun x => a * x) a s := by simpa using (hasDerivAt_id s).const_mul a
    have h2 : HasDerivAt (fun x => b * x ^ j) (b * ((j : ℝ) * s ^ (j - 1))) s :=
      (hasDerivAt_pow j s).const_mul b
    exact (h1.fun_add h2).congr_deriv (by dsimp only [φ']; ring)
  have hφ' : ∀ s ∈ Set.Icc c 1, HasDerivAt φ' (φ'' s) s := by
    intro s _
    have h1 := hasDerivAt_const s a
    have h2 := (hasDerivAt_pow (j - 1) s).const_mul ((j : ℝ) * b)
    refine (h1.fun_add h2).congr_deriv ?_
    dsimp only [φ'']
    have hsub : j - 1 - 1 = j - 2 := by omega
    rw [hsub]; ring
  have hφ''_cont : ContinuousOn φ'' (Set.Icc c 1) := by
    unfold φ''; fun_prop
  have hφ''_sign : (∀ s ∈ Set.Icc c 1, 0 ≤ φ'' s) ∨ (∀ s ∈ Set.Icc c 1, φ'' s ≤ 0) := by
    rcases le_or_gt 0 b with hb0 | hb0
    · left; intro s hs; dsimp only [φ'']
      have hs_nn : 0 ≤ s := le_trans hc_pos.le hs.1
      positivity
    · right; intro s hs; dsimp only [φ'']
      have hs_nn : 0 ≤ s := le_trans hc_pos.le hs.1
      have hpos : 0 ≤ (j : ℝ) * ((j - 1 : ℕ) : ℝ) * s ^ (j - 2) := by positivity
      have heq : (j : ℝ) * ((j - 1 : ℕ) : ℝ) * b * s ^ (j - 2) =
          b * ((j : ℝ) * ((j - 1 : ℕ) : ℝ) * s ^ (j - 2)) := by ring
      rw [heq]
      exact mul_nonpos_of_nonpos_of_nonneg hb0.le hpos
  set mu : ℝ := log P ^ (1000 : ℕ)
  have hmu_pos : 0 < mu := pow_pos hlogP_pos 1000
  have hφ''_lb : ∀ s ∈ Set.Icc c 1, mu ≤ |φ'' s| := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hc_pos hs.1
    dsimp only [φ'']
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg j),
      abs_of_nonneg (Nat.cast_nonneg (j - 1)), abs_pow, abs_of_pos hs_pos]
    have hb_lb : mu ≤ |b| := by
      dsimp only [b, mu]
      rw [abs_div, abs_pow, abs_of_pos hP_pos, le_div_iff₀ (pow_pos hP_pos j)]
      linarith only [hB]
    have hjj : (2 : ℝ) ≤ (j : ℝ) * ((j - 1 : ℕ) : ℝ) := by
      have h1 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
      have h2 : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j - 1 by omega)
      nlinarith only [h1, h2]
    have hs_pow_ge : 1 / 2 ≤ s ^ (j - 2) := by
      have hinv_le : (1 + Δ) ^ (j - 2) ≤ 2 := by
        have h := ratio_pow_le_two (P := P) (t := scaleHi P) (k := j - 2) hP hlogP
          (by unfold scaleHi; positivity) le_rfl (by
            have : ((j - 2 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j 2
            linarith [Real.sqrt_nonneg (log P)])
        have heq : scaleHi P / P = 1 + Δ := by
          unfold scaleHi; dsimp only [Δ]; field_simp [hP_pos.ne']
        rwa [heq] at h
      have hc_pow : (1 / 2 : ℝ) ≤ c ^ (j - 2) := by
        dsimp only [c]
        rw [inv_pow, one_div]
        exact inv_anti₀ (by positivity) hinv_le
      exact le_trans hc_pow (pow_le_pow_left₀ hc_pos.le hs.1 (j - 2))
    have hprod_ge1 : 1 ≤ (j : ℝ) * ((j - 1 : ℕ) : ℝ) * s ^ (j - 2) := by
      nlinarith only [hjj, hs_pow_ge]
    have heq : (j : ℝ) * ((j - 1 : ℕ) : ℝ) * |b| * s ^ (j - 2) =
        |b| * ((j : ℝ) * ((j - 1 : ℕ) : ℝ) * s ^ (j - 2)) := by ring
    rw [heq]
    nlinarith only [hb_lb, hprod_ge1, hmu_pos]
  have hg : ∀ s ∈ Set.Icc c 1, HasDerivAt g (g' s) s := by
    intro s hs
    have hs_ne : s ≠ 0 := (lt_of_lt_of_le hc_pos hs.1).ne'
    exact ((hasDerivAt_const s (1 : ℝ)).div (hasDerivAt_pow 2 s) (pow_ne_zero 2 hs_ne)).congr_deriv
      (by dsimp only [g']; field_simp; ring)
  have hg'_cont : ContinuousOn g' (Set.Icc c 1) :=
    continuousOn_const.div (continuousOn_id.pow 3)
      fun s hs => pow_ne_zero 3 (lt_of_lt_of_le hc_pos hs.1).ne'
  have hg_ub : ∀ s ∈ Set.Icc c 1, |g s| ≤ 4 := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hc_pos hs.1
    dsimp only [g]
    rw [abs_of_pos (by positivity), div_le_iff₀ (sq_pos_of_pos hs_pos)]
    have : 1 / 2 ≤ s := le_trans hc_ge_half hs.1
    nlinarith only [this]
  have hg'_ub : ∀ s ∈ Set.Icc c 1, |g' s| ≤ 16 := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hc_pos hs.1
    dsimp only [g']
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, abs_of_pos hs_pos,
      div_le_iff₀ (pow_pos hs_pos 3)]
    have h1 : 1 / 2 ≤ s := le_trans hc_ge_half hs.1
    have h2 : (1 / 2 : ℝ) ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
    nlinarith only [h2]
  have hosc := oscillatory_second_deriv_weighted hc_le1 (by linarith only [hc_ge_half]) hmu_pos
    (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) ≤ 16)
    hφ hφ' hφ''_cont hφ''_sign hφ''_lb hg hg'_cont hg_ub hg'_ub
  have hsqrt_mu : Real.sqrt mu = log P ^ (500 : ℕ) := by
    dsimp only [mu]
    have heq : log P ^ (1000 : ℕ) = (log P ^ (500 : ℕ)) ^ 2 := by rw [← pow_mul]
    rw [heq, Real.sqrt_sq (pow_nonneg hlogP_pos.le 500)]
  rw [hsqrt_mu] at hosc
  have hconst_le : (4 * 4 + (4 * 4 + 2 * 16) / Real.pi : ℝ) ≤ 50 := by
    have hdiv : (48 : ℝ) / Real.pi ≤ 16 := by
      rw [div_le_iff₀ Real.pi_pos]; linarith only [Real.pi_gt_three]
    linarith only [hdiv]
  have hosc50 : ‖∫ s in c..1, ((1 / s ^ 2 : ℝ) : ℂ) * eChar (a * s + b * s ^ j)‖ ≤
      50 / log P ^ (500 : ℕ) :=
    le_trans hosc (div_le_div_of_nonneg_right hconst_le (pow_nonneg hlogP_pos.le 500))
  rw [hcov, norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hP_pos,
    abs_of_pos (by unfold scaleLen; positivity)]
  have hfactor : (scaleLen P)⁻¹ * P = log P ^ (100 : ℕ) := by
    unfold scaleLen; field_simp [hP_pos.ne', (pow_pos hlogP_pos 100).ne']
  rw [← mul_assoc, hfactor]
  calc log P ^ (100 : ℕ) * ‖∫ s in c..1, ((1 / s ^ 2 : ℝ) : ℂ) * eChar (a * s + b * s ^ j)‖
      ≤ log P ^ (100 : ℕ) * (50 / log P ^ (500 : ℕ)) :=
        mul_le_mul_of_nonneg_left hosc50 (pow_nonneg hlogP_pos.le 100)
    _ = 50 / log P ^ (400 : ℕ) := by
        field_simp [(pow_pos hlogP_pos 100).ne', (pow_pos hlogP_pos 400).ne',
          (pow_pos hlogP_pos 500).ne']

/-! ## Part 6: Mean Bounds, Product Expansion, and Proposition 3.2 (i)–(iv) -/

private lemma one_le_abs_intCast {z : ℤ} (hz : z ≠ 0) : (1 : ℝ) ≤ |(z : ℝ)| := by
  have h : (1 : ℤ) ≤ |z| := Int.one_le_abs hz
  exact_mod_cast h

private lemma norm_fourier_coeff1_le_one {r : ℤ} (hr : r ≠ 0) :
    ‖(1 : ℂ) / (2 * Real.pi * Complex.I * (r : ℂ))‖ ≤ 1 := by
  have hr1 : (1 : ℝ) ≤ |(r : ℝ)| := one_le_abs_intCast hr
  rw [norm_div, norm_one, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
    Complex.norm_intCast, div_le_one (by positivity)]
  nlinarith only [Real.pi_gt_three, hr1]

private lemma norm_fourier_coeff2_le_one {r s : ℤ} (hr : r ≠ 0) (hs : s ≠ 0) :
    ‖(1 : ℂ) / (4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ))‖ ≤ 1 := by
  have hr1 : (1 : ℝ) ≤ |(r : ℝ)| := one_le_abs_intCast hr
  have hs1 : (1 : ℝ) ≤ |(s : ℝ)| := one_le_abs_intCast hs
  rw [norm_div, norm_one, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    Complex.norm_intCast, Complex.norm_intCast, div_le_one (by positivity)]
  have hpi2 : 9 ≤ Real.pi ^ 2 := by nlinarith only [Real.pi_gt_three]
  have hrs : 1 ≤ |(r : ℝ)| * |(s : ℝ)| := by nlinarith only [hr1, hs1]
  nlinarith only [hpi2, hrs]

private lemma norm_fourier_coeff_res_le_one {k : ℤ} {a b : ℕ}
    (hk : k ≠ 0) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ‖(1 : ℂ) / (4 * Real.pi ^ 2 * (k : ℂ) ^ 2 * (a : ℂ) * (b : ℂ))‖ ≤ 1 := by
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := one_le_abs_intCast hk
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  rw [norm_div, norm_one, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
    norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    Complex.norm_intCast, Complex.norm_natCast, Complex.norm_natCast,
    div_le_one (by positivity)]
  have hpi2 : 9 ≤ Real.pi ^ 2 := by nlinarith only [Real.pi_gt_three]
  have hk2 : 1 ≤ |(k : ℝ)| ^ 2 := by nlinarith only [hk1]
  have hab : 1 ≤ (a : ℝ) * (b : ℝ) := by nlinarith only [ha1, hb1]
  have hprod : 1 ≤ |(k : ℝ)| ^ 2 * ((a : ℝ) * (b : ℝ)) := by nlinarith only [hk2, hab]
  nlinarith only [hpi2, hprod]

/-- Helper: if `|k| ≤ (log P)^20` and `0 ≤ M ≤ exp((log P)^(3/2 - ε/10))`, then
`|k * M| ≤ exp((log P)^(3/2 - ε/20))`. -/
lemma CovSetup.mul_le_exp_target {ε C₁ C₂ P M : ℝ} {k : ℤ} (hs : CovSetup ε C₁ C₂ P)
    (hk : |(k : ℝ)| ≤ log P ^ (20 : ℕ))
    (hM0 : 0 ≤ M) (hM : M ≤ exp (log P ^ ((3 : ℝ) / 2 - ε / 10))) :
    |(k : ℝ) * M| ≤ exp (log P ^ ((3 : ℝ) / 2 - ε / 20)) := by
  have hlogP_pos : 0 < log P := by linarith [hs.hlogP_ge]
  rw [abs_mul, abs_of_nonneg hM0]
  have hk_exp : |(k : ℝ)| ≤ exp (20 * log (log P)) := by
    have heq : log P ^ (20 : ℕ) = exp (20 * log (log P)) := by
      rw [← Real.exp_log (pow_pos hlogP_pos 20), Real.log_pow]
      norm_num
    rwa [heq] at hk
  calc |(k : ℝ)| * M
      ≤ exp (20 * log (log P)) * exp (log P ^ ((3 : ℝ) / 2 - ε / 10)) :=
        mul_le_mul hk_exp hM hM0 (Real.exp_pos _).le
    _ = exp (20 * log (log P) + log P ^ ((3 : ℝ) / 2 - ε / 10)) := (Real.exp_add _ _).symm
    _ ≤ exp (log P ^ ((3 : ℝ) / 2 - ε / 20)) := Real.exp_le_exp.mpr hs.hcoeff_absorb

/-- **Equations (3.12)–(3.13)**: `|𝔼[1/2 - {M / p^j}]| ≤ 40 / (log P)^10`. -/
lemma CovSetup.mean_sawtooth_bound {ε C₁ C₂ P M : ℝ} {j : ℕ} (hs : CovSetup ε C₁ C₂ P)
    (hj1 : 1 ≤ j) (hj_hi : (j : ℝ) ≤ Real.sqrt (log P))
    (hM_lo : P ^ j * log P ^ (1000 : ℕ) ≤ M)
    (hM_hi : M ≤ exp (log P ^ ((3 : ℝ) / 2 - ε / 10))) :
    |primeAvg P (sawtoothAt M j)| ≤ 40 / log P ^ (10 : ℕ) := by
  have hP_pos : 0 < P := by linarith [hs.hP_ge2]
  have hlogP_pos : 0 < log P := by linarith [hs.hlogP_ge]
  have hM_nn : 0 ≤ M := le_trans (by positivity) hM_lo
  set N₀ : ℕ := ⌊log P ^ (20 : ℕ)⌋₊
  have hN0_hi : (N₀ : ℝ) ≤ log P ^ (20 : ℕ) := Nat.floor_le (pow_nonneg hlogP_pos.le 20)
  have hN0_lo_real : log P ^ (20 : ℕ) / 2 ≤ (N₀ : ℝ) := by
    have hgt : log P ^ (20 : ℕ) - 1 < (N₀ : ℝ) := Nat.sub_one_lt_floor _
    have hge2 : 2 ≤ log P ^ (20 : ℕ) :=
      le_trans (by linarith [hs.hlogP_ge]) (le_self_pow₀ (by linarith [hs.hlogP_ge]) (by omega))
    linarith only [hgt, hge2]
  have hN0_ge1 : 1 ≤ N₀ := by
    have hge2 : 2 ≤ log P ^ (20 : ℕ) :=
      le_trans (by linarith [hs.hlogP_ge]) (le_self_pow₀ (by linarith [hs.hlogP_ge]) (by omega))
    have : (1 : ℝ) ≤ (N₀ : ℝ) := by linarith only [hN0_lo_real, hge2]
    exact_mod_cast this
  have hN0_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (show 0 < N₀ by omega)
  -- Split `sawtoothAt M j p = sawtoothFourierSum N₀ (M / p^j) + err p`.
  set S_idx : Finset ℤ := (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).filter (· ≠ 0)
  have hdiff : ‖(primeAvg P (sawtoothAt M j) : ℂ) -
      primeAvgC P (fun p => sawtoothFourierSum N₀ (M / (p : ℝ) ^ j))‖ ≤
      36 / Real.sqrt N₀ := by
    rw [← primeAvgC_ofReal]
    unfold primeAvgC
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
    have htri : ‖∑ p ∈ primeWindow P,
        ((sawtoothAt M j p : ℂ) - sawtoothFourierSum N₀ (M / (p : ℝ) ^ j))‖ ≤
        ∑ p ∈ primeWindow P,
          (2 * (if distZ (M / (p : ℝ) ^ j) ≤ (Real.sqrt N₀)⁻¹ then (1 : ℝ) else 0) +
            2 / Real.sqrt N₀) := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun p _ => ?_)
      have hsp := sawtooth_fourier_bound_split hN0_ge1 (inv_pos.mpr (Real.sqrt_pos.mpr hN0_pos))
        (M / (p : ℝ) ^ j)
      have hsimp : (N₀ : ℝ) * (Real.sqrt N₀)⁻¹ = Real.sqrt N₀ := by
        field_simp [(Real.sqrt_pos.mpr hN0_pos).ne']
        exact (Real.sq_sqrt hN0_pos.le).symm
      rwa [hsimp] at hsp
    have hmul := mul_le_mul_of_nonneg_left htri
      (by positivity : (0 : ℝ) ≤ ((primeWindow P).card : ℝ)⁻¹)
    have havg : ((primeWindow P).card : ℝ)⁻¹ * ∑ p ∈ primeWindow P,
        (2 * (if distZ (M / (p : ℝ) ^ j) ≤ (Real.sqrt N₀)⁻¹ then (1 : ℝ) else 0) +
          2 / Real.sqrt N₀) =
        2 * primeAvg P (fun p => if distZ (M / (p : ℝ) ^ j) ≤ (Real.sqrt N₀)⁻¹ then 1 else 0) +
          2 / Real.sqrt N₀ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
      have hconst : ((primeWindow P).card : ℝ)⁻¹ * ∑ _p ∈ primeWindow P, (2 / Real.sqrt N₀) =
          2 / Real.sqrt N₀ := by
        exact primeAvg_const hs.primeWindow_nonempty _
      rw [hconst]
      unfold primeAvg; ring
    have hprob := hs.prob_distZ_small hj1 hj_hi hN0_ge1 hN0_hi hM_lo hM_hi
    have h36 : 2 * (17 / Real.sqrt N₀) + 2 / Real.sqrt N₀ = 36 / Real.sqrt N₀ := by ring
    linarith only [hmul, havg, hprob, h36]
  -- Bound `‖primeAvgC P (fun p => sawtoothFourierSum N₀ (M / p^j))‖`.
  have hmain : ‖primeAvgC P (fun p => sawtoothFourierSum N₀ (M / (p : ℝ) ^ j))‖ ≤
      1 / log P ^ (10 : ℕ) := by
    have hswap : primeAvgC P (fun p => sawtoothFourierSum N₀ (M / (p : ℝ) ^ j)) =
        ∑ r ∈ S_idx, (1 / (2 * Real.pi * Complex.I * (r : ℂ))) *
          primeAvgC P (fun p => eChar ((0 : ℝ) / (p : ℝ) + ((r : ℝ) * M) / (p : ℝ) ^ j)) := by
      unfold primeAvgC sawtoothFourierSum
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hinner : ∑ p ∈ primeWindow P,
          eChar ((r : ℝ) * (M / (p : ℝ) ^ j)) / (2 * Real.pi * Complex.I * (r : ℂ)) =
          (1 / (2 * Real.pi * Complex.I * (r : ℂ))) *
            ∑ p ∈ primeWindow P, eChar ((0 : ℝ) / (p : ℝ) + ((r : ℝ) * M) / (p : ℝ) ^ j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [zero_div, zero_add, mul_div_assoc]; ring
      rw [hinner]; ring
    rw [hswap]
    have hterm : ∀ r ∈ S_idx,
        ‖(1 / (2 * Real.pi * Complex.I * (r : ℂ))) *
          primeAvgC P (fun p => eChar ((0 : ℝ) / (p : ℝ) + ((r : ℝ) * M) / (p : ℝ) ^ j))‖ ≤
          2 / log P ^ (50 : ℕ) := by
      intro r hr
      simp only [S_idx, Finset.mem_filter, Finset.mem_Icc] at hr
      have hr_ge1 : (1 : ℝ) ≤ |(r : ℝ)| := one_le_abs_intCast hr.2
      have hr_le : |(r : ℝ)| ≤ log P ^ (20 : ℕ) := by
        have h1 : |(r : ℝ)| ≤ (N₀ : ℝ) := by
          rw [abs_le]; constructor <;> exact_mod_cast (by omega)
        exact le_trans h1 hN0_hi
      have hcoeff : ‖(1 : ℂ) / (2 * Real.pi * Complex.I * (r : ℂ))‖ ≤ 1 :=
        norm_fourier_coeff1_le_one hr.2
      have hM_target := hs.mul_le_exp_target hr_le hM_nn hM_hi
      have heq := hs.avg_eChar_approx (N := 0) (M := (r : ℝ) * M) (j := j) hj1
        (by simp only [abs_zero]; positivity) hM_target
      have hrM_lo : P ^ j * log P ^ (1000 : ℕ) ≤ |(r : ℝ) * M| := by
        rw [abs_mul, abs_of_nonneg hM_nn]
        nlinarith only [hr_ge1, hM_lo, hM_nn]
      have hint_bd : ‖(scaleLen P : ℂ)⁻¹ *
          ∫ t in P..scaleHi P, eChar ((0 : ℝ) / t + ((r : ℝ) * M) / t ^ j)‖ ≤
          1 / log P ^ (50 : ℕ) := by
        rcases eq_or_lt_of_le hj1 with rfl | hj2
        · simp only [zero_div, zero_add, pow_one]
          have h1 := avg_integral_eChar_div_le hs.hP_ge2 hs.hlogP_ge
            (by simpa only [pow_one] using hrM_lo)
          have h2 : 3 / log P ^ (900 : ℕ) ≤ 1 / log P ^ (50 : ℕ) := by
            have hsplit : log P ^ (900 : ℕ) = log P ^ (50 : ℕ) * log P ^ (850 : ℕ) := by
              rw [← pow_add]
            rw [hsplit, div_le_div_iff₀ (by positivity) (by positivity)]
            have h850 : 3 ≤ log P ^ (850 : ℕ) :=
              le_trans (by linarith [hs.hlogP_ge])
                (le_self_pow₀ (by linarith [hs.hlogP_ge]) (by omega))
            nlinarith only [h850, pow_pos hlogP_pos 50]
          exact le_trans h1 h2
        · have h1 := avg_integral_eChar_two_terms_le (A_c := 0) (B_c := (r : ℝ) * M)
            hs.hP_ge2 hs.hlogP_ge (by omega) hj_hi hrM_lo
          have h2 : 50 / log P ^ (400 : ℕ) ≤ 1 / log P ^ (50 : ℕ) := by
            have hsplit : log P ^ (400 : ℕ) = log P ^ (50 : ℕ) * log P ^ (350 : ℕ) := by
              rw [← pow_add]
            rw [hsplit, div_le_div_iff₀ (by positivity) (by positivity)]
            have h350 : 50 ≤ log P ^ (350 : ℕ) := by
              have hsq : 100 ≤ log P ^ (2 : ℕ) := by nlinarith only [hs.hlogP_ge]
              exact le_trans (by norm_num) (le_trans hsq
                (pow_le_pow_right₀ (by linarith [hs.hlogP_ge]) (by omega)))
            nlinarith only [h350, pow_pos hlogP_pos 50]
          exact le_trans h1 h2
      have havg_bd : ‖primeAvgC P (fun p => eChar ((0 : ℝ) / (p : ℝ) +
          ((r : ℝ) * M) / (p : ℝ) ^ j))‖ ≤ 2 / log P ^ (50 : ℕ) := by
        have htri2 : ‖primeAvgC P (fun p => eChar ((0 : ℝ) / (p : ℝ) +
              ((r : ℝ) * M) / (p : ℝ) ^ j))‖ ≤
            ‖primeAvgC P (fun p => eChar ((0 : ℝ) / (p : ℝ) + ((r : ℝ) * M) / (p : ℝ) ^ j)) -
              (scaleLen P : ℂ)⁻¹ *
                ∫ t in P..scaleHi P, eChar ((0 : ℝ) / t + ((r : ℝ) * M) / t ^ j)‖ +
            ‖(scaleLen P : ℂ)⁻¹ *
              ∫ t in P..scaleHi P, eChar ((0 : ℝ) / t + ((r : ℝ) * M) / t ^ j)‖ := by
          have := norm_add_le
            (primeAvgC P (fun p => eChar ((0 : ℝ) / (p : ℝ) + ((r : ℝ) * M) / (p : ℝ) ^ j)) -
              (scaleLen P : ℂ)⁻¹ * ∫ t in P..scaleHi P, eChar ((0 : ℝ) / t + ((r : ℝ) * M) / t ^ j))
            ((scaleLen P : ℂ)⁻¹ * ∫ t in P..scaleHi P, eChar ((0 : ℝ) / t + ((r : ℝ) * M) / t ^ j))
          simpa using this
        have hsum2 : 1 / log P ^ (50 : ℕ) + 1 / log P ^ (50 : ℕ) = 2 / log P ^ (50 : ℕ) := by ring
        linarith only [htri2, heq, hint_bd, hsum2]
      rw [norm_mul]
      calc ‖(1 : ℂ) / (2 * Real.pi * Complex.I * (r : ℂ))‖ *
            ‖primeAvgC P (fun p => eChar ((0 : ℝ) / (p : ℝ) + ((r : ℝ) * M) / (p : ℝ) ^ j))‖
          ≤ 1 * (2 / log P ^ (50 : ℕ)) := mul_le_mul hcoeff havg_bd (norm_nonneg _) zero_le_one
        _ = 2 / log P ^ (50 : ℕ) := one_mul _
    have hcard_S : (S_idx.card : ℝ) ≤ 2 * log P ^ (20 : ℕ) + 1 := by
      have hsub : S_idx.card ≤ (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).card := Finset.card_filter_le _ _
      have hcard_Icc : (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).card = 2 * N₀ + 1 := by
        simp [Int.card_Icc]; omega
      have hle' : (S_idx.card : ℝ) ≤ 2 * (N₀ : ℝ) + 1 := by
        have : S_idx.card ≤ 2 * N₀ + 1 := hcard_Icc ▸ hsub
        exact_mod_cast this
      linarith only [hle', hN0_hi]
    calc ‖∑ r ∈ S_idx, (1 / (2 * Real.pi * Complex.I * (r : ℂ))) *
            primeAvgC P (fun p => eChar ((0 : ℝ) / (p : ℝ) + ((r : ℝ) * M) / (p : ℝ) ^ j))‖
        ≤ ∑ r ∈ S_idx, ‖(1 / (2 * Real.pi * Complex.I * (r : ℂ))) *
            primeAvgC P (fun p => eChar ((0 : ℝ) / (p : ℝ) + ((r : ℝ) * M) / (p : ℝ) ^ j))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _r ∈ S_idx, (2 / log P ^ (50 : ℕ)) := Finset.sum_le_sum hterm
      _ = (S_idx.card : ℝ) * (2 / log P ^ (50 : ℕ)) := by simp
      _ ≤ (3 * log P ^ (20 : ℕ)) * (2 / log P ^ (50 : ℕ)) := by
          have h1 : 1 ≤ log P ^ (20 : ℕ) := one_le_pow₀ (by linarith [hs.hlogP_ge])
          exact mul_le_mul_of_nonneg_right (by linarith only [hcard_S, h1]) (by positivity)
      _ = 6 / log P ^ (30 : ℕ) := by
          have hsplit : log P ^ (50 : ℕ) = log P ^ (20 : ℕ) * log P ^ (30 : ℕ) := by rw [← pow_add]
          rw [hsplit]
          calc (3 * log P ^ (20 : ℕ)) * (2 / (log P ^ (20 : ℕ) * log P ^ (30 : ℕ)))
              = (log P ^ (20 : ℕ) * 6) / (log P ^ (20 : ℕ) * log P ^ (30 : ℕ)) := by ring
            _ = 6 / log P ^ (30 : ℕ) := mul_div_mul_left 6 _ (pow_pos hlogP_pos 20).ne'
      _ ≤ 1 / log P ^ (10 : ℕ) := by
          have hsplit : log P ^ (30 : ℕ) = log P ^ (10 : ℕ) * log P ^ (20 : ℕ) := by rw [← pow_add]
          rw [hsplit, div_le_div_iff₀ (by positivity) (by positivity)]
          have h20 : 6 ≤ log P ^ (20 : ℕ) :=
            le_trans (by linarith [hs.hlogP_ge])
              (le_self_pow₀ (by linarith [hs.hlogP_ge]) (by omega))
          nlinarith only [h20, pow_pos hlogP_pos 10]
  -- Combine `hdiff` and `hmain` using `√N₀ ≥ (19/20) * (log P)^10`.
  have h36 : 36 / Real.sqrt N₀ ≤ 40 / log P ^ (10 : ℕ) - 1 / log P ^ (10 : ℕ) := by
    have hgt : log P ^ (20 : ℕ) - 1 < (N₀ : ℝ) := Nat.sub_one_lt_floor _
    have hge100 : 100 ≤ log P ^ (20 : ℕ) := by
      have hsq : 100 ≤ log P ^ (2 : ℕ) := by nlinarith only [hs.hlogP_ge]
      exact le_trans hsq (pow_le_pow_right₀ (by linarith [hs.hlogP_ge]) (by omega))
    have hsqrt19 : (19 / 20 : ℝ) * log P ^ (10 : ℕ) ≤ Real.sqrt N₀ := by
      have hsq : ((19 / 20 : ℝ) * log P ^ (10 : ℕ)) ^ 2 ≤ (Real.sqrt N₀) ^ 2 := by
        rw [mul_pow, ← pow_mul, Real.sq_sqrt hN0_pos.le]
        norm_num
        linarith only [hgt, hge100]
      nlinarith only [hsq, pow_nonneg hlogP_pos.le 10, Real.sqrt_nonneg N₀]
    have hdiv : 36 / Real.sqrt N₀ ≤ 36 / ((19 / 20 : ℝ) * log P ^ (10 : ℕ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt19
    have hnum : 36 / ((19 / 20 : ℝ) * log P ^ (10 : ℕ)) ≤ 39 / log P ^ (10 : ℕ) := by
      rw [div_le_div_iff₀ (by positivity) (pow_pos hlogP_pos 10)]
      nlinarith only [pow_pos hlogP_pos 10]
    have hsub : 40 / log P ^ (10 : ℕ) - 1 / log P ^ (10 : ℕ) = 39 / log P ^ (10 : ℕ) := by ring
    linarith only [hdiv, hnum, hsub]
  have htri : |(primeAvg P (sawtoothAt M j))| ≤
      ‖(primeAvg P (sawtoothAt M j) : ℂ) -
        primeAvgC P (fun p => sawtoothFourierSum N₀ (M / (p : ℝ) ^ j))‖ +
      ‖primeAvgC P (fun p => sawtoothFourierSum N₀ (M / (p : ℝ) ^ j))‖ := by
    have := norm_add_le
      ((primeAvg P (sawtoothAt M j) : ℂ) -
        primeAvgC P (fun p => sawtoothFourierSum N₀ (M / (p : ℝ) ^ j)))
      (primeAvgC P (fun p => sawtoothFourierSum N₀ (M / (p : ℝ) ^ j)))
    simpa [Complex.norm_real, Real.norm_eq_abs] using this
  linarith only [htri, hdiff, hmain, h36]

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
  have hP_pos : 0 < P := by linarith [hs.hP_ge2]
  have hlogP_pos : 0 < log P := by linarith [hs.hlogP_ge]
  have hN_nn : 0 ≤ N := le_trans (by positivity) hN_lo
  have hM_nn : 0 ≤ M := le_trans (by positivity) hM_lo
  have hN0_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (show 0 < N₀ by omega)
  have hsqrt_pos : 0 < Real.sqrt N₀ := Real.sqrt_pos.mpr hN0_pos
  set S_idx : Finset ℤ := (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).filter (· ≠ 0)
  -- Step 1: Replace `sawtoothAt N 1 p * sawtoothAt M j p` by `S(N/p) * S(M/p^j)`.
  have hstep1 : ‖(primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M j p) : ℂ) -
      primeAvgC P (fun p => sawtoothFourierSum N₀ (N / (p : ℝ)) *
        sawtoothFourierSum N₀ (M / (p : ℝ) ^ j))‖ ≤ 108 / Real.sqrt N₀ := by
    rw [← primeAvgC_ofReal]
    unfold primeAvgC
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
    have hpt : ∀ p ∈ primeWindow P,
        ‖((sawtoothAt N 1 p * sawtoothAt M j p : ℝ) : ℂ) -
          sawtoothFourierSum N₀ (N / (p : ℝ)) * sawtoothFourierSum N₀ (M / (p : ℝ) ^ j)‖ ≤
          (5 / 2) * (2 * (if distZ (M / (p : ℝ) ^ j) ≤ (Real.sqrt N₀)⁻¹ then (1 : ℝ) else 0) +
            2 / Real.sqrt N₀) +
          (1 / 2) * (2 * (if distZ (N / (p : ℝ)) ≤ (Real.sqrt N₀)⁻¹ then (1 : ℝ) else 0) +
            2 / Real.sqrt N₀) := by
      intro p _
      set x := N / (p : ℝ)
      set y := M / (p : ℝ) ^ j
      have hdecomp : ((sawtoothAt N 1 p * sawtoothAt M j p : ℝ) : ℂ) -
          sawtoothFourierSum N₀ x * sawtoothFourierSum N₀ y =
          sawtoothFourierSum N₀ x * (((1 / 2 - Int.fract y : ℝ) : ℂ) - sawtoothFourierSum N₀ y) +
          (((1 / 2 - Int.fract x : ℝ) : ℂ) - sawtoothFourierSum N₀ x) *
            ((1 / 2 - Int.fract y : ℝ) : ℂ) := by
        unfold sawtoothAt; simp only [pow_one, x, y]; push_cast; ring
      rw [hdecomp]
      have hSx : ‖sawtoothFourierSum N₀ x‖ ≤ 5 / 2 := norm_sawtoothFourierSum_le hN0_lo x
      have hfy : ‖((1 / 2 - Int.fract y : ℝ) : ℂ)‖ ≤ 1 / 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        have := Int.fract_nonneg y; have := Int.fract_lt_one y; constructor <;> linarith
      have hsimp : (N₀ : ℝ) * (Real.sqrt N₀)⁻¹ = Real.sqrt N₀ := by
        field_simp [hsqrt_pos.ne']; exact (Real.sq_sqrt hN0_pos.le).symm
      have hEx := sawtooth_fourier_bound_split hN0_lo (inv_pos.mpr hsqrt_pos) x
      have hEy := sawtooth_fourier_bound_split hN0_lo (inv_pos.mpr hsqrt_pos) y
      rw [hsimp] at hEx hEy
      calc ‖sawtoothFourierSum N₀ x *
              (((1 / 2 - Int.fract y : ℝ) : ℂ) - sawtoothFourierSum N₀ y) +
              (((1 / 2 - Int.fract x : ℝ) : ℂ) - sawtoothFourierSum N₀ x) *
                ((1 / 2 - Int.fract y : ℝ) : ℂ)‖
          ≤ ‖sawtoothFourierSum N₀ x‖ *
              ‖((1 / 2 - Int.fract y : ℝ) : ℂ) - sawtoothFourierSum N₀ y‖ +
            ‖((1 / 2 - Int.fract x : ℝ) : ℂ) - sawtoothFourierSum N₀ x‖ *
              ‖((1 / 2 - Int.fract y : ℝ) : ℂ)‖ := by
            have := norm_add_le
              (sawtoothFourierSum N₀ x *
                (((1 / 2 - Int.fract y : ℝ) : ℂ) - sawtoothFourierSum N₀ y))
              ((((1 / 2 - Int.fract x : ℝ) : ℂ) - sawtoothFourierSum N₀ x) *
                ((1 / 2 - Int.fract y : ℝ) : ℂ))
            simpa only [norm_mul] using this
        _ ≤ (5 / 2) * _ + _ * (1 / 2) := by
            refine add_le_add (mul_le_mul hSx hEy (norm_nonneg _) (by norm_num))
              (mul_le_mul hEx hfy (norm_nonneg _) (by positivity))
        _ = _ := by ring
    have hsum_le := le_trans (norm_sum_le _ _) (Finset.sum_le_sum hpt)
    have hmul := mul_le_mul_of_nonneg_left hsum_le
      (by positivity : (0 : ℝ) ≤ ((primeWindow P).card : ℝ)⁻¹)
    have hprobN := hs.prob_distZ_small (j := 1) (N₀ := N₀) le_rfl
      (by rw [Nat.cast_one, Real.le_sqrt zero_le_one hlogP_pos.le]; linarith [hs.hlogP_ge])
      hN0_lo hN0_hi (by simpa using hN_lo) hN_hi
    have hprobM := hs.prob_distZ_small hj1 hj_hi hN0_lo hN0_hi hM_lo hM_hi
    simp only [pow_one] at hprobN
    have havg_eq : ((primeWindow P).card : ℝ)⁻¹ * ∑ p ∈ primeWindow P,
        ((5 / 2) * (2 * (if distZ (M / (p : ℝ) ^ j) ≤ (Real.sqrt N₀)⁻¹ then (1 : ℝ) else 0) +
          2 / Real.sqrt N₀) +
         (1 / 2) * (2 * (if distZ (N / (p : ℝ)) ≤ (Real.sqrt N₀)⁻¹ then (1 : ℝ) else 0) +
          2 / Real.sqrt N₀)) =
        5 * primeAvg P (fun p => if distZ (M / (p : ℝ) ^ j) ≤ (Real.sqrt N₀)⁻¹ then 1 else 0) +
        primeAvg P (fun p => if distZ (N / (p : ℝ)) ≤ (Real.sqrt N₀)⁻¹ then 1 else 0) +
        6 / Real.sqrt N₀ := by
      have hcongr : ∑ p ∈ primeWindow P,
          ((5 / 2) * (2 * (if distZ (M / (p : ℝ) ^ j) ≤ (Real.sqrt N₀)⁻¹ then (1 : ℝ) else 0) +
            2 / Real.sqrt N₀) +
           (1 / 2) * (2 * (if distZ (N / (p : ℝ)) ≤ (Real.sqrt N₀)⁻¹ then (1 : ℝ) else 0) +
            2 / Real.sqrt N₀)) =
          5 * (∑ p ∈ primeWindow P,
            if distZ (M / (p : ℝ) ^ j) ≤ (Real.sqrt N₀)⁻¹ then (1 : ℝ) else 0) +
          (∑ p ∈ primeWindow P, if distZ (N / (p : ℝ)) ≤ (Real.sqrt N₀)⁻¹ then (1 : ℝ) else 0) +
          ∑ _p ∈ primeWindow P, (6 / Real.sqrt N₀) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [hcongr, mul_add, mul_add]
      have hconst := primeAvg_const hs.primeWindow_nonempty (6 / Real.sqrt N₀)
      unfold primeAvg at hconst ⊢
      rw [hconst]; ring
    rw [havg_eq] at hmul
    have hnum : 5 * (17 / Real.sqrt N₀) + 17 / Real.sqrt N₀ + 6 / Real.sqrt N₀ =
        108 / Real.sqrt N₀ := by ring
    linarith only [hmul, hprobN, hprobM, hnum]
  -- Step 2: Expand `primeAvgC (S(N/p) * S(M/p^j))` and apply Eq. (3.9) to each pair `(r, s)`.
  have hexpand : primeAvgC P (fun p => sawtoothFourierSum N₀ (N / (p : ℝ)) *
      sawtoothFourierSum N₀ (M / (p : ℝ) ^ j)) =
      -(∑ r ∈ S_idx, ∑ s ∈ S_idx,
        (1 / (4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ))) *
          primeAvgC P (fun p => eChar ((r : ℝ) * N / (p : ℝ) + (s : ℝ) * M / (p : ℝ) ^ j))) := by
    unfold primeAvgC sawtoothFourierSum
    have hpt : ∀ p ∈ primeWindow P,
        (∑ r ∈ S_idx, eChar ((r : ℝ) * (N / (p : ℝ))) / (2 * Real.pi * Complex.I * (r : ℂ))) *
        (∑ s ∈ S_idx, eChar ((s : ℝ) * (M / (p : ℝ) ^ j)) / (2 * Real.pi * Complex.I * (s : ℂ))) =
        -(∑ r ∈ S_idx, ∑ s ∈ S_idx,
          (1 / (4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ))) *
            eChar ((r : ℝ) * N / (p : ℝ) + (s : ℝ) * M / (p : ℝ) ^ j)) := by
      intro p _
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hr_arg : (r : ℝ) * (N / (p : ℝ)) = (r : ℝ) * N / (p : ℝ) := (mul_div_assoc _ _ _).symm
      have hs_arg : (s : ℝ) * (M / (p : ℝ) ^ j) = (s : ℝ) * M / (p : ℝ) ^ j :=
        (mul_div_assoc _ _ _).symm
      rw [hr_arg, hs_arg, eChar_add]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      have hden : (2 * Real.pi * Complex.I * (r : ℂ)) * (2 * Real.pi * Complex.I * (s : ℂ)) =
          -(4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ)) := by
        calc (2 * Real.pi * Complex.I * (r : ℂ)) * (2 * Real.pi * Complex.I * (s : ℂ))
            = 4 * Real.pi ^ 2 * (Complex.I * Complex.I) * (r : ℂ) * (s : ℂ) := by ring
          _ = -(4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ)) := by rw [hI2]; ring
      rw [div_mul_div_comm, hden, div_neg]
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_neg_distrib, mul_neg]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_sum]
    ring
  have hstep2 : ‖primeAvgC P (fun p => sawtoothFourierSum N₀ (N / (p : ℝ)) *
        sawtoothFourierSum N₀ (M / (p : ℝ) ^ j)) -
      (-(∑ r ∈ S_idx, ∑ s ∈ S_idx,
        (1 / (4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ))) *
          ((scaleLen P : ℂ)⁻¹ *
            ∫ t in P..scaleHi P, eChar ((r : ℝ) * N / t + (s : ℝ) * M / t ^ j))))‖ ≤
      12 / Real.sqrt N₀ := by
    rw [hexpand]
    have hneg_sub : (-(∑ r ∈ S_idx, ∑ s ∈ S_idx,
          (1 / (4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ))) *
            primeAvgC P (fun p => eChar ((r : ℝ) * N / (p : ℝ) + (s : ℝ) * M / (p : ℝ) ^ j)))) -
        (-(∑ r ∈ S_idx, ∑ s ∈ S_idx,
          (1 / (4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ))) *
            ((scaleLen P : ℂ)⁻¹ *
              ∫ t in P..scaleHi P, eChar ((r : ℝ) * N / t + (s : ℝ) * M / t ^ j)))) =
        -(∑ r ∈ S_idx, ∑ s ∈ S_idx,
          (1 / (4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ))) *
            (primeAvgC P (fun p => eChar ((r : ℝ) * N / (p : ℝ) + (s : ℝ) * M / (p : ℝ) ^ j)) -
              (scaleLen P : ℂ)⁻¹ *
                ∫ t in P..scaleHi P, eChar ((r : ℝ) * N / t + (s : ℝ) * M / t ^ j))) := by
      have hneg : ∀ x y : ℂ, -x - -y = -(x - y) := fun x y => by ring
      rw [hneg, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hneg_sub, norm_neg]
    have hterm : ∀ r ∈ S_idx, ∀ s ∈ S_idx,
        ‖(1 / (4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ))) *
          (primeAvgC P (fun p => eChar ((r : ℝ) * N / (p : ℝ) + (s : ℝ) * M / (p : ℝ) ^ j)) -
            (scaleLen P : ℂ)⁻¹ *
              ∫ t in P..scaleHi P, eChar ((r : ℝ) * N / t + (s : ℝ) * M / t ^ j))‖ ≤
          1 / log P ^ (50 : ℕ) := by
      intro r hr s hs_mem
      simp only [S_idx, Finset.mem_filter, Finset.mem_Icc] at hr hs_mem
      have hr_le : |(r : ℝ)| ≤ log P ^ (20 : ℕ) :=
        le_trans (abs_le.mpr ⟨by exact_mod_cast hr.1.1, by exact_mod_cast hr.1.2⟩) hN0_hi
      have hs_le : |(s : ℝ)| ≤ log P ^ (20 : ℕ) :=
        le_trans (abs_le.mpr ⟨by exact_mod_cast hs_mem.1.1, by exact_mod_cast hs_mem.1.2⟩) hN0_hi
      have hcoeff : ‖(1 : ℂ) / (4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ))‖ ≤ 1 :=
        norm_fourier_coeff2_le_one hr.2 hs_mem.2
      have heq := hs.avg_eChar_approx hj1 (hs.mul_le_exp_target hr_le hN_nn hN_hi)
        (hs.mul_le_exp_target hs_le hM_nn hM_hi)
      rw [norm_mul]
      calc ‖(1 : ℂ) / (4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ))‖ * _
          ≤ 1 * (1 / log P ^ (50 : ℕ)) := mul_le_mul hcoeff heq (norm_nonneg _) zero_le_one
        _ = 1 / log P ^ (50 : ℕ) := one_mul _
    have hcard_S : (S_idx.card : ℝ) ≤ 3 * log P ^ (20 : ℕ) := by
      have hsub : S_idx.card ≤ (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).card := Finset.card_filter_le _ _
      have hcard_Icc : (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).card = 2 * N₀ + 1 := by
        simp [Int.card_Icc]; omega
      have hle' : (S_idx.card : ℝ) ≤ 2 * (N₀ : ℝ) + 1 := by
        exact_mod_cast (show S_idx.card ≤ 2 * N₀ + 1 from hcard_Icc ▸ hsub)
      have h1 : 1 ≤ log P ^ (20 : ℕ) := one_le_pow₀ (by linarith [hs.hlogP_ge])
      linarith only [hle', hN0_hi, h1]
    have hsum_le : ‖∑ r ∈ S_idx, ∑ s ∈ S_idx,
          (1 / (4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ))) *
            (primeAvgC P (fun p => eChar ((r : ℝ) * N / (p : ℝ) + (s : ℝ) * M / (p : ℝ) ^ j)) -
              (scaleLen P : ℂ)⁻¹ *
                ∫ t in P..scaleHi P, eChar ((r : ℝ) * N / t + (s : ℝ) * M / t ^ j))‖ ≤
        (S_idx.card : ℝ) * ((S_idx.card : ℝ) * (1 / log P ^ (50 : ℕ))) := by
      refine le_trans (norm_sum_le _ _) ?_
      calc ∑ r ∈ S_idx, ‖∑ s ∈ S_idx, _‖
          ≤ ∑ r ∈ S_idx, ((S_idx.card : ℝ) * (1 / log P ^ (50 : ℕ))) := by
            refine Finset.sum_le_sum fun r hr => ?_
            refine le_trans (norm_sum_le _ _) ?_
            calc ∑ s ∈ S_idx, ‖_‖ ≤ ∑ _s ∈ S_idx, (1 / log P ^ (50 : ℕ)) :=
                  Finset.sum_le_sum fun s hs_mem => hterm r hr s hs_mem
              _ = (S_idx.card : ℝ) * (1 / log P ^ (50 : ℕ)) := by simp
        _ = (S_idx.card : ℝ) * ((S_idx.card : ℝ) * (1 / log P ^ (50 : ℕ))) := by simp
    have hsqrt_le : Real.sqrt N₀ ≤ log P ^ (10 : ℕ) := by
      have hsq : Real.sqrt N₀ ^ 2 ≤ (log P ^ (10 : ℕ)) ^ 2 := by
        rw [Real.sq_sqrt hN0_pos.le, ← pow_mul]
        exact hN0_hi
      nlinarith only [hsq, Real.sqrt_nonneg N₀, pow_nonneg hlogP_pos.le 10]
    calc ‖∑ r ∈ S_idx, ∑ s ∈ S_idx, _‖
        ≤ (S_idx.card : ℝ) * ((S_idx.card : ℝ) * (1 / log P ^ (50 : ℕ))) := hsum_le
      _ ≤ (3 * log P ^ (20 : ℕ)) * ((3 * log P ^ (20 : ℕ)) * (1 / log P ^ (50 : ℕ))) := by gcongr
      _ = 9 / log P ^ (10 : ℕ) := by
          have hsplit : log P ^ (50 : ℕ) = log P ^ (40 : ℕ) * log P ^ (10 : ℕ) := by rw [← pow_add]
          have h40 : log P ^ (20 : ℕ) * log P ^ (20 : ℕ) = log P ^ (40 : ℕ) := by rw [← pow_add]
          rw [hsplit]
          calc (3 * log P ^ (20 : ℕ)) *
                ((3 * log P ^ (20 : ℕ)) * (1 / (log P ^ (40 : ℕ) * log P ^ (10 : ℕ))))
              = ((log P ^ (20 : ℕ) * log P ^ (20 : ℕ)) * 9) /
                  (log P ^ (40 : ℕ) * log P ^ (10 : ℕ)) := by ring
            _ = (log P ^ (40 : ℕ) * 9) / (log P ^ (40 : ℕ) * log P ^ (10 : ℕ)) := by rw [h40]
            _ = 9 / log P ^ (10 : ℕ) := mul_div_mul_left 9 _ (pow_pos hlogP_pos 40).ne'
      _ ≤ 9 / Real.sqrt N₀ := div_le_div_of_nonneg_left (by norm_num) hsqrt_pos hsqrt_le
      _ ≤ 12 / Real.sqrt N₀ := div_le_div_of_nonneg_right (by norm_num) hsqrt_pos.le
  -- Combine Step 1 and Step 2.
  have htri : ‖(primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M j p) : ℂ) -
        (-(∑ r ∈ S_idx, ∑ s ∈ S_idx,
          (1 / (4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ))) *
            ((scaleLen P : ℂ)⁻¹ *
              ∫ t in P..scaleHi P, eChar ((r : ℝ) * N / t + (s : ℝ) * M / t ^ j))))‖ ≤
      108 / Real.sqrt N₀ + 12 / Real.sqrt N₀ := by
    have heq := norm_add_le
      ((primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M j p) : ℂ) -
        primeAvgC P (fun p => sawtoothFourierSum N₀ (N / (p : ℝ)) *
          sawtoothFourierSum N₀ (M / (p : ℝ) ^ j)))
      (primeAvgC P (fun p => sawtoothFourierSum N₀ (N / (p : ℝ)) *
          sawtoothFourierSum N₀ (M / (p : ℝ) ^ j)) -
        (-(∑ r ∈ S_idx, ∑ s ∈ S_idx,
          (1 / (4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ))) *
            ((scaleLen P : ℂ)⁻¹ *
              ∫ t in P..scaleHi P, eChar ((r : ℝ) * N / t + (s : ℝ) * M / t ^ j)))))
    have hcancel : ((primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M j p) : ℂ) -
          primeAvgC P (fun p => sawtoothFourierSum N₀ (N / (p : ℝ)) *
            sawtoothFourierSum N₀ (M / (p : ℝ) ^ j))) +
        (primeAvgC P (fun p => sawtoothFourierSum N₀ (N / (p : ℝ)) *
            sawtoothFourierSum N₀ (M / (p : ℝ) ^ j)) -
          (-(∑ r ∈ S_idx, ∑ s ∈ S_idx,
            (1 / (4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ))) *
              ((scaleLen P : ℂ)⁻¹ *
                ∫ t in P..scaleHi P, eChar ((r : ℝ) * N / t + (s : ℝ) * M / t ^ j))))) =
        (primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M j p) : ℂ) -
          (-(∑ r ∈ S_idx, ∑ s ∈ S_idx,
            (1 / (4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ))) *
              ((scaleLen P : ℂ)⁻¹ *
                ∫ t in P..scaleHi P, eChar ((r : ℝ) * N / t + (s : ℝ) * M / t ^ j)))) := by ring
    rw [hcancel] at heq
    exact le_trans heq (add_le_add hstep1 hstep2)
  have h120 : 108 / Real.sqrt N₀ + 12 / Real.sqrt N₀ = 120 / Real.sqrt N₀ := by ring
  linarith only [htri, h120]

/-- **Proposition 3.2(ii)**: if `0 ≤ N ≤ P / (log P)^1000` or `0 ≤ M ≤ P^j / (log P)^1000`,
then `|c_j(N, M)| ≤ 2 / (log P)^1000`. -/
theorem empCov_small {P N M : ℝ} {j : ℕ} (hP : 2 ≤ P) (hlogP : 2 ≤ log P)
    (hne : (primeWindow P).Nonempty) (hN0 : 0 ≤ N) (hM0 : 0 ≤ M)
    (hsmall : N ≤ P / log P ^ (1000 : ℕ) ∨ M ≤ P ^ j / log P ^ (1000 : ℕ)) :
    |empCov P j N M| ≤ 2 / log P ^ (1000 : ℕ) := by
  have hP_pos : 0 < P := by linarith
  have hlogP_pos : 0 < log P := by linarith
  have hfract_le : ∀ (X : ℝ) (k : ℕ), 0 ≤ X → X ≤ P ^ k / log P ^ (1000 : ℕ) →
      ∀ p ∈ primeWindow P, Int.fract (X / (p : ℝ) ^ k) ≤ 1 / log P ^ (1000 : ℕ) := by
    intro X k hX0 hX p hp
    simp only [primeWindow, Finset.mem_filter, Finset.mem_Icc] at hp
    have hpP : P ≤ (p : ℝ) := le_trans (Nat.le_ceil P) (by exact_mod_cast hp.1.1)
    have hp_pow : P ^ k ≤ (p : ℝ) ^ k := pow_le_pow_left₀ hP_pos.le hpP k
    have hdiv_le : X / (p : ℝ) ^ k ≤ 1 / log P ^ (1000 : ℕ) := by
      calc X / (p : ℝ) ^ k
          ≤ (P ^ k / log P ^ (1000 : ℕ)) / (p : ℝ) ^ k :=
            div_le_div_of_nonneg_right hX (pow_nonneg (le_trans hP_pos.le hpP) k)
        _ ≤ (P ^ k / log P ^ (1000 : ℕ)) / P ^ k :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos hP_pos k) hp_pow
        _ = 1 / log P ^ (1000 : ℕ) := by
            rw [div_div, mul_comm, ← div_div, div_self (pow_pos hP_pos k).ne']
    have hlt1 : X / (p : ℝ) ^ k < 1 := by
      have hgt1 : 1 < log P ^ (1000 : ℕ) := one_lt_pow₀ (by linarith) (by omega)
      have : 1 / log P ^ (1000 : ℕ) < 1 := (div_lt_one (pow_pos hlogP_pos 1000)).mpr hgt1
      linarith only [hdiv_le, this]
    rw [Int.fract_eq_self.mpr ⟨div_nonneg hX0 (pow_nonneg (le_trans hP_pos.le hpP) k), hlt1⟩]
    exact hdiv_le
  -- Bound `|empCovFn P X Y| ≤ 2 * δ` when `0 ≤ X, Y ≤ 1` and one of them is `≤ δ`.
  have hcov_bound : ∀ (X Y : ℕ → ℝ) (δ : ℝ), 0 ≤ δ →
      (∀ p ∈ primeWindow P, 0 ≤ X p ∧ X p ≤ 1) →
      (∀ p ∈ primeWindow P, 0 ≤ Y p ∧ Y p ≤ 1) →
      ((∀ p ∈ primeWindow P, X p ≤ δ) ∨ (∀ p ∈ primeWindow P, Y p ≤ δ)) →
      |empCovFn P X Y| ≤ 2 * δ := by
    intro X Y δ hδ hX hY hle
    have hprod_le : primeAvg P (fun p => X p * Y p) ≤ δ := by
      calc primeAvg P (fun p => X p * Y p)
          ≤ primeAvg P (fun _ => δ) := by
            refine primeAvg_le_primeAvg fun p hp => ?_
            rcases hle with hXd | hYd
            · calc X p * Y p ≤ δ * 1 := mul_le_mul (hXd p hp) (hY p hp).2 (hY p hp).1 hδ
                _ = δ := mul_one δ
            · calc X p * Y p ≤ 1 * δ := mul_le_mul (hX p hp).2 (hYd p hp) (hY p hp).1 zero_le_one
                _ = δ := one_mul δ
        _ = δ := primeAvg_const hne δ
    have hprod_nn : 0 ≤ primeAvg P (fun p => X p * Y p) := by
      calc (0 : ℝ) = primeAvg P (fun _ => 0) := (primeAvg_const hne 0).symm
        _ ≤ primeAvg P (fun p => X p * Y p) :=
          primeAvg_le_primeAvg fun p hp => mul_nonneg (hX p hp).1 (hY p hp).1
    have hX_nn : 0 ≤ primeAvg P X := by
      calc (0 : ℝ) = primeAvg P (fun _ => 0) := (primeAvg_const hne 0).symm
        _ ≤ primeAvg P X := primeAvg_le_primeAvg fun p hp => (hX p hp).1
    have hY_nn : 0 ≤ primeAvg P Y := by
      calc (0 : ℝ) = primeAvg P (fun _ => 0) := (primeAvg_const hne 0).symm
        _ ≤ primeAvg P Y := primeAvg_le_primeAvg fun p hp => (hY p hp).1
    have hX_le1 : primeAvg P X ≤ 1 := by
      calc primeAvg P X ≤ primeAvg P (fun _ => 1) := primeAvg_le_primeAvg fun p hp => (hX p hp).2
        _ = 1 := primeAvg_const hne 1
    have hY_le1 : primeAvg P Y ≤ 1 := by
      calc primeAvg P Y ≤ primeAvg P (fun _ => 1) := primeAvg_le_primeAvg fun p hp => (hY p hp).2
        _ = 1 := primeAvg_const hne 1
    have hmul_le : primeAvg P X * primeAvg P Y ≤ δ := by
      rcases hle with hXd | hYd
      · have hX_le : primeAvg P X ≤ δ := by
          calc primeAvg P X ≤ primeAvg P (fun _ => δ) := primeAvg_le_primeAvg hXd
            _ = δ := primeAvg_const hne δ
        calc primeAvg P X * primeAvg P Y ≤ δ * 1 := mul_le_mul hX_le hY_le1 hY_nn hδ
          _ = δ := mul_one δ
      · have hY_le : primeAvg P Y ≤ δ := by
          calc primeAvg P Y ≤ primeAvg P (fun _ => δ) := primeAvg_le_primeAvg hYd
            _ = δ := primeAvg_const hne δ
        calc primeAvg P X * primeAvg P Y ≤ 1 * δ := mul_le_mul hX_le1 hY_le hY_nn zero_le_one
          _ = δ := one_mul δ
    have hmul_nn : 0 ≤ primeAvg P X * primeAvg P Y := mul_nonneg hX_nn hY_nn
    unfold empCovFn
    rw [abs_le]
    constructor <;> linarith only [hprod_le, hprod_nn, hmul_le, hmul_nn, hδ]
  have h := hcov_bound (fun p => Int.fract (N / (p : ℝ)))
    (fun p => Int.fract (M / (p : ℝ) ^ j)) (1 / log P ^ (1000 : ℕ)) (by positivity)
    (fun p _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
    (fun p _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
    (hsmall.imp (fun hN p hp => by simpa using hfract_le N 1 hN0 (by simpa using hN) p hp)
      (fun hM p hp => hfract_le M j hM0 hM p hp))
  have hrw : 2 * (1 / log P ^ (1000 : ℕ)) = 2 / log P ^ (1000 : ℕ) := by ring
  rw [hrw] at h
  exact h

/-- **Proposition 3.2(i)**: for `2 ≤ j ≤ √(log P)`, if `N, M` satisfy dichotomy and are bounded
by `exp((log P)^(3/2 - ε/10))`, then `|c_j(N, M)| ≤ 300 / (log P)^10`. -/
theorem CovSetup.empCov_ge_two {ε C₁ C₂ P N M : ℝ} {j : ℕ} (hs : CovSetup ε C₁ C₂ P)
    (hj2 : 2 ≤ j) (hj_hi : (j : ℝ) ≤ Real.sqrt (log P))
    (hN0 : 0 ≤ N) (hN_hi : N ≤ exp (log P ^ ((3 : ℝ) / 2 - ε / 10)))
    (hM0 : 0 ≤ M) (hM_hi : M ≤ exp (log P ^ ((3 : ℝ) / 2 - ε / 10)))
    (hdichN : N ≤ P / log P ^ (1000 : ℕ) ∨ P * log P ^ (1000 : ℕ) ≤ N)
    (hdichM : M ≤ P ^ j / log P ^ (1000 : ℕ) ∨ P ^ j * log P ^ (1000 : ℕ) ≤ M) :
    |empCov P j N M| ≤ 300 / log P ^ (10 : ℕ) := by
  have hlogP_pos : 0 < log P := by linarith [hs.hlogP_ge]
  rcases hdichN with hN_sm | hN_lo
  · have h := empCov_small (j := j) hs.hP_ge2 (by linarith [hs.hlogP_ge]) hs.primeWindow_nonempty
      hN0 hM0 (Or.inl hN_sm)
    have hpow : log P ^ (10 : ℕ) ≤ log P ^ (1000 : ℕ) :=
      pow_le_pow_right₀ (by linarith [hs.hlogP_ge]) (by omega)
    calc |empCov P j N M| ≤ 2 / log P ^ (1000 : ℕ) := h
      _ ≤ 2 / log P ^ (10 : ℕ) :=
          div_le_div_of_nonneg_left (by norm_num) (pow_pos hlogP_pos 10) hpow
      _ ≤ 300 / log P ^ (10 : ℕ) :=
          div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hlogP_pos.le 10)
  · rcases hdichM with hM_sm | hM_lo
    · have h := empCov_small (j := j) hs.hP_ge2 (by linarith [hs.hlogP_ge]) hs.primeWindow_nonempty
        hN0 hM0 (Or.inr hM_sm)
      have hpow : log P ^ (10 : ℕ) ≤ log P ^ (1000 : ℕ) :=
        pow_le_pow_right₀ (by linarith [hs.hlogP_ge]) (by omega)
      calc |empCov P j N M| ≤ 2 / log P ^ (1000 : ℕ) := h
        _ ≤ 2 / log P ^ (10 : ℕ) :=
            div_le_div_of_nonneg_left (by norm_num) (pow_pos hlogP_pos 10) hpow
        _ ≤ 300 / log P ^ (10 : ℕ) :=
            div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hlogP_pos.le 10)
    · rw [empCov_eq_sawtooth hs.primeWindow_nonempty]
      have hmeanN := hs.mean_sawtooth_bound (j := 1) le_rfl
        (by rw [Nat.cast_one, Real.le_sqrt zero_le_one hlogP_pos.le]; linarith [hs.hlogP_ge])
        (by simpa using hN_lo) hN_hi
      have hmeanM := hs.mean_sawtooth_bound (by omega) hj_hi hM_lo hM_hi
      set N₀ : ℕ := ⌊log P ^ (20 : ℕ)⌋₊
      have hN0_hi : (N₀ : ℝ) ≤ log P ^ (20 : ℕ) := Nat.floor_le (pow_nonneg hlogP_pos.le 20)
      have hN0_lo_real : log P ^ (20 : ℕ) / 2 ≤ (N₀ : ℝ) := by
        have hgt : log P ^ (20 : ℕ) - 1 < (N₀ : ℝ) := Nat.sub_one_lt_floor _
        have hge2 : 2 ≤ log P ^ (20 : ℕ) :=
          le_trans (by linarith [hs.hlogP_ge]) (le_self_pow₀ (by linarith [hs.hlogP_ge]) (by omega))
        linarith only [hgt, hge2]
      have hN0_ge1 : 1 ≤ N₀ := by
        have hge2 : 2 ≤ log P ^ (20 : ℕ) :=
          le_trans (by linarith [hs.hlogP_ge]) (le_self_pow₀ (by linarith [hs.hlogP_ge]) (by omega))
        exact_mod_cast (by linarith only [hN0_lo_real, hge2] : (1 : ℝ) ≤ (N₀ : ℝ))
      have hN0_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (show 0 < N₀ by omega)
      have hsqrt_lo : log P ^ (10 : ℕ) / 2 ≤ Real.sqrt N₀ := by
        rw [div_le_iff₀ (by norm_num)]
        have hsq : (log P ^ (10 : ℕ)) ^ 2 ≤ (2 * Real.sqrt N₀) ^ 2 := by
          rw [← pow_mul, mul_pow, Real.sq_sqrt hN0_pos.le]; norm_num; linarith only [hN0_lo_real]
        nlinarith only [hsq, pow_nonneg hlogP_pos.le 10, Real.sqrt_nonneg N₀]
      have hprod := hs.prod_sawtooth_approx (by omega) hj_hi hN0_ge1 hN0_hi hN_lo hN_hi hM_lo hM_hi
      set S_idx : Finset ℤ := (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).filter (· ≠ 0)
      have hcard_S : (S_idx.card : ℝ) ≤ 3 * log P ^ (20 : ℕ) := by
        have hsub : S_idx.card ≤ (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).card := Finset.card_filter_le _ _
        have hcard_Icc : (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).card = 2 * N₀ + 1 := by
          simp [Int.card_Icc]; omega
        have hle' : (S_idx.card : ℝ) ≤ 2 * (N₀ : ℝ) + 1 :=
          by exact_mod_cast (show S_idx.card ≤ 2 * N₀ + 1 from hcard_Icc ▸ hsub)
        have h1 : 1 ≤ log P ^ (20 : ℕ) := one_le_pow₀ (by linarith [hs.hlogP_ge])
        linarith only [hle', hN0_hi, h1]
      have hdouble_sum : ‖-(∑ r ∈ S_idx, ∑ s ∈ S_idx,
            (1 / (4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ))) *
              ((scaleLen P : ℂ)⁻¹ *
                ∫ t in P..scaleHi P, eChar ((r : ℝ) * N / t + (s : ℝ) * M / t ^ j)))‖ ≤
          1 / log P ^ (10 : ℕ) := by
        rw [norm_neg]
        have hterm : ∀ r ∈ S_idx, ∀ s ∈ S_idx,
            ‖(1 / (4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ))) *
              ((scaleLen P : ℂ)⁻¹ *
                ∫ t in P..scaleHi P, eChar ((r : ℝ) * N / t + (s : ℝ) * M / t ^ j))‖ ≤
              50 / log P ^ (400 : ℕ) := by
          intro r hr s hs_mem
          simp only [S_idx, Finset.mem_filter, Finset.mem_Icc] at hr hs_mem
          have hs1 : (1 : ℝ) ≤ |(s : ℝ)| := one_le_abs_intCast hs_mem.2
          have hcoeff : ‖(1 : ℂ) / (4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ))‖ ≤ 1 :=
            norm_fourier_coeff2_le_one hr.2 hs_mem.2
          have hsM_lo : P ^ j * log P ^ (1000 : ℕ) ≤ |(s : ℝ) * M| := by
            rw [abs_mul, abs_of_nonneg hM0]; nlinarith only [hs1, hM_lo, hM0]
          have hint := avg_integral_eChar_two_terms_le (A_c := (r : ℝ) * N)
            hs.hP_ge2 hs.hlogP_ge hj2 hj_hi hsM_lo
          rw [norm_mul]
          calc ‖(1 : ℂ) / (4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ))‖ * _
              ≤ 1 * (50 / log P ^ (400 : ℕ)) := mul_le_mul hcoeff hint (norm_nonneg _) zero_le_one
            _ = 50 / log P ^ (400 : ℕ) := one_mul _
        calc ‖∑ r ∈ S_idx, ∑ s ∈ S_idx, _‖
            ≤ (S_idx.card : ℝ) * ((S_idx.card : ℝ) * (50 / log P ^ (400 : ℕ))) := by
              refine le_trans (norm_sum_le _ _) ?_
              calc ∑ r ∈ S_idx, ‖∑ s ∈ S_idx, _‖
                  ≤ ∑ r ∈ S_idx, ((S_idx.card : ℝ) * (50 / log P ^ (400 : ℕ))) := by
                    refine Finset.sum_le_sum fun r hr => le_trans (norm_sum_le _ _) ?_
                    calc ∑ s ∈ S_idx, ‖_‖ ≤ ∑ _s ∈ S_idx, (50 / log P ^ (400 : ℕ)) :=
                          Finset.sum_le_sum fun s hs_mem => hterm r hr s hs_mem
                      _ = (S_idx.card : ℝ) * (50 / log P ^ (400 : ℕ)) := by simp
                _ = (S_idx.card : ℝ) * ((S_idx.card : ℝ) * (50 / log P ^ (400 : ℕ))) := by simp
          _ ≤ (3 * log P ^ (20 : ℕ)) *
                ((3 * log P ^ (20 : ℕ)) * (50 / log P ^ (400 : ℕ))) := by gcongr
          _ = 450 / log P ^ (360 : ℕ) := by
              have hsplit : log P ^ (400 : ℕ) = log P ^ (40 : ℕ) * log P ^ (360 : ℕ) := by
                rw [← pow_add]
              have h40 : log P ^ (20 : ℕ) * log P ^ (20 : ℕ) = log P ^ (40 : ℕ) := by
                rw [← pow_add]
              rw [hsplit]
              calc (3 * log P ^ (20 : ℕ)) *
                    ((3 * log P ^ (20 : ℕ)) * (50 / (log P ^ (40 : ℕ) * log P ^ (360 : ℕ))))
                  = ((log P ^ (20 : ℕ) * log P ^ (20 : ℕ)) * 450) /
                      (log P ^ (40 : ℕ) * log P ^ (360 : ℕ)) := by ring
                _ = (log P ^ (40 : ℕ) * 450) / (log P ^ (40 : ℕ) * log P ^ (360 : ℕ)) := by
                    rw [h40]
                _ = 450 / log P ^ (360 : ℕ) := mul_div_mul_left 450 _ (pow_pos hlogP_pos 40).ne'
          _ ≤ 1 / log P ^ (10 : ℕ) := by
              have hsplit : log P ^ (360 : ℕ) = log P ^ (10 : ℕ) * log P ^ (350 : ℕ) := by
                rw [← pow_add]
              rw [hsplit, div_le_div_iff₀ (by positivity) (by positivity)]
              have h350 : 450 ≤ log P ^ (350 : ℕ) := by
                have hcube : 1000 ≤ log P ^ (3 : ℕ) := by
                  have h10 : (10 : ℝ) ^ 3 ≤ log P ^ (3 : ℕ) :=
                    pow_le_pow_left₀ (by norm_num) hs.hlogP_ge 3
                  norm_num at h10
                  linarith only [h10]
                exact le_trans (by norm_num) (le_trans hcube
                  (pow_le_pow_right₀ (by linarith [hs.hlogP_ge]) (by omega)))
              nlinarith only [h350, pow_pos hlogP_pos 10]
      have hprod_bd : |primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M j p)| ≤
          241 / log P ^ (10 : ℕ) := by
        have htri : |primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M j p)| ≤
            120 / Real.sqrt N₀ + 1 / log P ^ (10 : ℕ) := by
          set mainSum : ℂ := -(∑ r ∈ S_idx, ∑ s ∈ S_idx,
            (1 / (4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ))) *
              ((scaleLen P : ℂ)⁻¹ *
                ∫ t in P..scaleHi P, eChar ((r : ℝ) * N / t + (s : ℝ) * M / t ^ j)))
          have := norm_add_le
            ((primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M j p) : ℂ) - mainSum) mainSum
          have h1 : |primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M j p)| ≤
              ‖(primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M j p) : ℂ) - mainSum‖ +
                ‖mainSum‖ := by
            simpa [Complex.norm_real, Real.norm_eq_abs] using this
          linarith only [h1, hprod, hdouble_sum]
        have h120 : 120 / Real.sqrt N₀ ≤ 240 / log P ^ (10 : ℕ) := by
          calc 120 / Real.sqrt N₀ ≤ 120 / (log P ^ (10 : ℕ) / 2) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt_lo
            _ = 240 / log P ^ (10 : ℕ) := by ring
        have hsum241 : 240 / log P ^ (10 : ℕ) + 1 / log P ^ (10 : ℕ) = 241 / log P ^ (10 : ℕ) := by
          ring
        linarith only [htri, h120, hsum241]
      have hmeans_mul : |primeAvg P (sawtoothAt N 1) * primeAvg P (sawtoothAt M j)| ≤
          1 / log P ^ (10 : ℕ) := by
        rw [abs_mul]
        calc |primeAvg P (sawtoothAt N 1)| * |primeAvg P (sawtoothAt M j)|
            ≤ (40 / log P ^ (10 : ℕ)) * (40 / log P ^ (10 : ℕ)) :=
              mul_le_mul hmeanN hmeanM (abs_nonneg _) (by positivity)
          _ = 1600 / (log P ^ (10 : ℕ) * log P ^ (10 : ℕ)) := by ring
          _ ≤ 1 / log P ^ (10 : ℕ) := by
              rw [div_le_div_iff₀ (by positivity) (pow_pos hlogP_pos 10)]
              have h10 : 1600 ≤ log P ^ (10 : ℕ) := by
                have h4 : (10 : ℝ) ^ 4 ≤ log P ^ (4 : ℕ) :=
                  pow_le_pow_left₀ (by norm_num) hs.hlogP_ge 4
                exact le_trans (by norm_num) (le_trans h4
                  (pow_le_pow_right₀ (by linarith [hs.hlogP_ge]) (by omega)))
              nlinarith only [h10, pow_pos hlogP_pos 10]
      have habs_sub := abs_sub (primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M j p))
        (primeAvg P (sawtoothAt N 1) * primeAvg P (sawtoothAt M j))
      have hcomb : 241 / log P ^ (10 : ℕ) + 1 / log P ^ (10 : ℕ) ≤ 300 / log P ^ (10 : ℕ) := by
        have : 241 / log P ^ (10 : ℕ) + 1 / log P ^ (10 : ℕ) = 242 / log P ^ (10 : ℕ) := by ring
        rw [this]
        exact div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hlogP_pos.le 10)
      linarith only [habs_sub, hprod_bd, hmeans_mul, hcomb]

/-! ### Basel Tail Bound for Proposition 3.2(iii) -/

/-- Tail of `∑ 1/k^2` via telescoping: for `K ≥ 1`, `π^2/6 - ∑_{k=1}^K 1/k^2 ≤ 1/K`. -/
lemma basel_partial_sum_diff (K : ℕ) :
    0 ≤ Real.pi ^ 2 / 6 - ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2 ∧
    Real.pi ^ 2 / 6 - ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 ∧
    (1 ≤ K → Real.pi ^ 2 / 6 - ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (K : ℝ)) := by
  have hz := hasSum_zeta_two
  have htsum : ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 = Real.pi ^ 2 / 6 := hz.tsum_eq
  have hsplit := hz.summable.sum_add_tsum_nat_add (K + 1)
  rw [htsum] at hsplit
  have hrange : ∑ k ∈ Finset.range (K + 1), (1 : ℝ) / (k : ℝ) ^ 2 =
      ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2 := by
    have hset : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert (by simp)]
    simp
  rw [hrange] at hsplit
  have hdiff : Real.pi ^ 2 / 6 - ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2 =
      ∑' k : ℕ, (1 : ℝ) / ((k + (K + 1) : ℕ) : ℝ) ^ 2 := by
    linarith only [hsplit]
  refine ⟨?_, ?_, ?_⟩
  · rw [hdiff]; exact tsum_nonneg fun _ => by positivity
  · have hnn : 0 ≤ ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2 :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith only [hnn]
  · intro hK1
    rw [hdiff]
    let g : ℕ → ℝ := fun k => 1 / ((k + K : ℕ) : ℝ) - 1 / ((k + K + 1 : ℕ) : ℝ)
    have hg_nonneg : ∀ k : ℕ, 0 ≤ g k := by
      intro k
      dsimp only [g]
      have hpos : (0 : ℝ) < ((k + K : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + K by omega)
      have hle : ((k + K : ℕ) : ℝ) ≤ ((k + K + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k + K ≤ k + K + 1)
      linarith [one_div_le_one_div_of_le hpos hle]
    have hg_tendsto :
        Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, g k) atTop (nhds (1 / (K : ℝ))) := by
      have htel : ∀ N : ℕ, ∑ k ∈ Finset.range N, g k =
          1 / (K : ℝ) - 1 / ((N + K : ℕ) : ℝ) := by
        intro N
        have h := Finset.sum_range_sub' (fun k : ℕ => (1 : ℝ) / ((k + K : ℕ) : ℝ)) N
        simp only [zero_add] at h
        rw [← h]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [g]
        congr 2
        push_cast; ring
      simp_rw [htel]
      have hlim : Tendsto (fun N : ℕ => (1 : ℝ) / ((N + K : ℕ) : ℝ)) atTop (nhds 0) := by
        have h1 : Tendsto (fun N : ℕ => ((N : ℝ) + (K : ℝ))⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [one_div, Nat.cast_add] using h1
      simpa using tendsto_const_nhds.sub hlim
    have hg_hasSum : HasSum g (1 / (K : ℝ)) :=
      (hasSum_iff_tendsto_nat_of_nonneg hg_nonneg _).mpr hg_tendsto
    have hle_term : ∀ k : ℕ, (1 : ℝ) / ((k + (K + 1) : ℕ) : ℝ) ^ 2 ≤ g k := by
      intro k
      dsimp only [g]
      have h1 : (0 : ℝ) < ((k + K : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + K by omega)
      have h2 : ((k + (K + 1) : ℕ) : ℝ) = ((k + K : ℕ) : ℝ) + 1 := by push_cast; ring
      have h3 : ((k + K + 1 : ℕ) : ℝ) = ((k + K : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [h2, h3]
      have h4 : 1 / ((k + K : ℕ) : ℝ) - 1 / (((k + K : ℕ) : ℝ) + 1) =
          1 / (((k + K : ℕ) : ℝ) * (((k + K : ℕ) : ℝ) + 1)) := by
        field_simp [h1.ne', (show ((k + K : ℕ) : ℝ) + 1 ≠ 0 by linarith)]
        ring
      rw [h4]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hsumm : Summable (fun k : ℕ => (1 : ℝ) / ((k + (K + 1) : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (K + 1)).mpr hz.summable
    exact le_trans (hsumm.tsum_le_tsum hle_term hg_hasSum.summable) hg_hasSum.tsum_eq.le

/-! ### Target Values and Proposition 3.2 (iii)–(iv) -/

/-- `IsTargetVal n m n' m' X` means `0 ≤ X ≤ n'` and `X` is a `{-1, 0, 1}`-linear combination of
`m, m', n, n'`. This covers `{m, n, n - m, m', n', n' - m'}`. -/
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
      |((r * c + s * d : ℤ) : ℝ)| ≤ log P ^ ((1 : ℝ) / 100) := by
    intro c d hc hd
    have hcr : |(c : ℝ)| ≤ 1 := by exact_mod_cast hc
    have hdr : |(d : ℝ)| ≤ 1 := by exact_mod_cast hd
    push_cast
    calc |(r : ℝ) * (c : ℝ) + (s : ℝ) * (d : ℝ)|
        ≤ |(r : ℝ) * (c : ℝ)| + |(s : ℝ) * (d : ℝ)| := abs_add_le _ _
      _ = |(r : ℝ)| * |(c : ℝ)| + |(s : ℝ)| * |(d : ℝ)| := by rw [abs_mul, abs_mul]
      _ ≤ |(r : ℝ)| * 1 + |(s : ℝ)| * 1 := by gcongr
      _ = |(r : ℝ)| + |(s : ℝ)| := by ring
      _ ≤ log P ^ ((1 : ℝ) / 100) := hrs
  have hd := hgs.dichotomy (r * c₁ + s * d₁) (r * c₂ + s * d₂) (r * c₃ + s * d₃) (r * c₄ + s * d₄) 1
    (hcoeff c₁ d₁ hc₁ hd₁) (hcoeff c₂ d₂ hc₂ hd₂)
    (hcoeff c₃ d₃ hc₃ hd₃) (hcoeff c₄ d₄ hc₄ hd₄) le_rfl
  have heq : ((r * c₁ + s * d₁ : ℤ) : ℝ) * m + ((r * c₂ + s * d₂ : ℤ) : ℝ) * m' +
      ((r * c₃ + s * d₃ : ℤ) : ℝ) * n + ((r * c₄ + s * d₄ : ℤ) : ℝ) * n' =
      (r : ℝ) * N + (s : ℝ) * M := by
    rw [hNeq, hMeq]; push_cast; ring
  rw [heq, pow_one] at hd
  exact hd

/-- **Proposition 3.2(iv)** (non-resonant case): if `j = 1`, `N, M ≥ P * (log P)^1000`, and
there are no coprime positive integers `1 ≤ a, b ≤ (log P)^(1/100)` with
`|a * N - b * M| ≤ P / (log P)^1000`, then `|c_1(N, M)| ≤ 250 / (log P)^(1/1000)`. -/
theorem CovSetup.empCov_nonresonant {ε C₁ C₂ P N M : ℝ} {n m n' m' : ℕ}
    (hs : CovSetup ε C₁ C₂ P) (hgs : GoodScale ε n m n' m' P)
    (hN_tgt : IsTargetVal n m n' m' N) (hM_tgt : IsTargetVal n m n' m' M)
    (hN_lo : P * log P ^ (1000 : ℕ) ≤ N) (hM_lo : P * log P ^ (1000 : ℕ) ≤ M)
    (hno : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b →
      (a : ℝ) ≤ log P ^ ((1 : ℝ) / 100) → (b : ℝ) ≤ log P ^ ((1 : ℝ) / 100) →
      P / log P ^ (1000 : ℕ) < |(a : ℝ) * N - (b : ℝ) * M|) :
    |empCov P 1 N M| ≤ 250 / log P ^ ((1 : ℝ) / 1000) := by
  have hP_pos : 0 < P := by linarith [hs.hP_ge2]
  have hlogP_pos : 0 < log P := by linarith [hs.hlogP_ge]
  have hN_hi : N ≤ exp (log P ^ ((3 : ℝ) / 2 - ε / 10)) := le_trans hN_tgt.2.1 hgs.upper
  have hM_hi : M ≤ exp (log P ^ ((3 : ℝ) / 2 - ε / 10)) := le_trans hM_tgt.2.1 hgs.upper
  set N₀ : ℕ := ⌊log P ^ ((1 : ℝ) / 500)⌋₊
  have hN0_hi_rpow : (N₀ : ℝ) ≤ log P ^ ((1 : ℝ) / 500) := Nat.floor_le (by positivity)
  have hN0_hi_20 : (N₀ : ℝ) ≤ log P ^ (20 : ℕ) := by
    refine le_trans hN0_hi_rpow ?_
    calc log P ^ ((1 : ℝ) / 500) ≤ log P ^ ((20 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [hs.hlogP_ge]) (by norm_num)
      _ = log P ^ (20 : ℕ) := Real.rpow_natCast _ _
  have hsq500 : log P ^ ((1 : ℝ) / 500) = (log P ^ ((1 : ℝ) / 1000)) ^ 2 := by
    rw [sq, ← Real.rpow_add hlogP_pos]; norm_num
  have hN0_lo_real : log P ^ ((1 : ℝ) / 500) / 2 ≤ (N₀ : ℝ) := by
    have hgt : log P ^ ((1 : ℝ) / 500) - 1 < (N₀ : ℝ) := Nat.sub_one_lt_floor _
    have hge256 : 256 ≤ log P ^ ((1 : ℝ) / 500) := by
      rw [hsq500]; nlinarith only [hs.hN0_ge]
    linarith only [hgt, hge256]
  have hN0_ge1 : 1 ≤ N₀ := by
    have hge256 : 256 ≤ log P ^ ((1 : ℝ) / 500) := by rw [hsq500]; nlinarith only [hs.hN0_ge]
    exact_mod_cast (by linarith only [hN0_lo_real, hge256] : (1 : ℝ) ≤ (N₀ : ℝ))
  have hN0_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (show 0 < N₀ by omega)
  have hsqrt_lo : log P ^ ((1 : ℝ) / 1000) / 2 ≤ Real.sqrt N₀ := by
    rw [div_le_iff₀ (by norm_num)]
    have hsq : (log P ^ ((1 : ℝ) / 1000)) ^ 2 ≤ (2 * Real.sqrt N₀) ^ 2 := by
      rw [← hsq500, mul_pow, Real.sq_sqrt hN0_pos.le]; norm_num; linarith only [hN0_lo_real]
    nlinarith only [hsq, Real.rpow_nonneg hlogP_pos.le ((1 : ℝ) / 1000), Real.sqrt_nonneg N₀]
  -- Apply Eq. (3.14) and mean bounds.
  rw [empCov_eq_sawtooth hs.primeWindow_nonempty]
  have hj1_hi : ((1 : ℕ) : ℝ) ≤ Real.sqrt (log P) := by
    rw [Nat.cast_one, Real.le_sqrt zero_le_one hlogP_pos.le]; linarith [hs.hlogP_ge]
  have hmeanN := hs.mean_sawtooth_bound (j := 1) le_rfl hj1_hi (by simpa using hN_lo) hN_hi
  have hmeanM := hs.mean_sawtooth_bound (j := 1) le_rfl hj1_hi (by simpa using hM_lo) hM_hi
  have hprod := hs.prod_sawtooth_approx (j := 1) le_rfl hj1_hi hN0_ge1 hN0_hi_20
    hN_lo hN_hi (by simpa using hM_lo) hM_hi
  set S_idx : Finset ℤ := (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).filter (· ≠ 0)
  -- For EVERY `(r, s) ∈ S_idx × S_idx`, `|r * N + s * M| ≥ P * (log P)^1000`.
  have hpair_large : ∀ r ∈ S_idx, ∀ s ∈ S_idx,
      P * log P ^ (1000 : ℕ) ≤ |(r : ℝ) * N + (s : ℝ) * M| := by
    intro r hr s hs_mem
    simp only [S_idx, Finset.mem_filter, Finset.mem_Icc] at hr hs_mem
    have hr_le : |(r : ℝ)| ≤ log P ^ ((1 : ℝ) / 500) :=
      le_trans (abs_le.mpr ⟨by exact_mod_cast hr.1.1, by exact_mod_cast hr.1.2⟩) hN0_hi_rpow
    have hs_le : |(s : ℝ)| ≤ log P ^ ((1 : ℝ) / 500) :=
      le_trans (abs_le.mpr ⟨by exact_mod_cast hs_mem.1.1, by exact_mod_cast hs_mem.1.2⟩) hN0_hi_rpow
    have hdich := hgs.dichotomy_target_pair (r := r) (s := s) hN_tgt hM_tgt
      (by linarith only [hr_le, hs_le, hs.hN0_log])
    rcases hdich with hsm | hlg
    · exfalso
      have hPlarge_gt : P / log P ^ (1000 : ℕ) < P * log P ^ (1000 : ℕ) := by
        have hgt1 : 1 < log P ^ (1000 : ℕ) := one_lt_pow₀ (by linarith [hs.hlogP_ge]) (by omega)
        have h1 : P / log P ^ (1000 : ℕ) < P := div_lt_self hP_pos hgt1
        have h2 : P < P * log P ^ (1000 : ℕ) := lt_mul_of_one_lt_right hP_pos hgt1
        linarith only [h1, h2]
      -- `r` and `s` must have opposite signs.
      have hopp : (0 < r ∧ s < 0) ∨ (r < 0 ∧ 0 < s) := by
        rcases lt_or_gt_of_ne hr.2 with hrn | hrp <;>
        rcases lt_or_gt_of_ne hs_mem.2 with hsn | hsp
        · exfalso
          have h1 : (1 : ℝ) ≤ -(r : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ -r by omega)
          have h2 : (1 : ℝ) ≤ -(s : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ -s by omega)
          have hneg : (r : ℝ) * N + (s : ℝ) * M ≤ -(P * log P ^ (1000 : ℕ)) := by
            nlinarith only [h1, h2, hN_lo, hM_lo, hN_tgt.1, hM_tgt.1]
          have hprod_pos : 0 < P * log P ^ (1000 : ℕ) := by positivity
          have habs : P * log P ^ (1000 : ℕ) ≤ |(r : ℝ) * N + (s : ℝ) * M| := by
            rw [abs_of_nonpos (by linarith only [hneg, hprod_pos])]
            linarith only [hneg]
          linarith only [hsm, habs, hPlarge_gt]
        · exact Or.inr ⟨hrn, hsp⟩
        · exact Or.inl ⟨hrp, hsn⟩
        · exfalso
          have h1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ r by omega)
          have h2 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ s by omega)
          have hpos : P * log P ^ (1000 : ℕ) ≤ (r : ℝ) * N + (s : ℝ) * M := by
            nlinarith only [h1, h2, hN_lo, hM_lo, hN_tgt.1, hM_tgt.1]
          have habs : P * log P ^ (1000 : ℕ) ≤ |(r : ℝ) * N + (s : ℝ) * M| :=
            le_trans hpos (le_abs_self _)
          linarith only [hsm, habs, hPlarge_gt]
      -- Extract positive `u = |r|`, `v = |s|` with `|u * N - v * M| ≤ P / (log P)^1000`.
      set u : ℕ := r.natAbs
      set v : ℕ := s.natAbs
      have hu1 : 1 ≤ u := Int.natAbs_pos.mpr hr.2
      have hv1 : 1 ≤ v := Int.natAbs_pos.mpr hs_mem.2
      have hu_abs : (u : ℝ) = |(r : ℝ)| := by
        rw [← Int.cast_natCast u, show (u : ℤ) = |r| from Int.natCast_natAbs r, Int.cast_abs]
      have hv_abs : (v : ℝ) = |(s : ℝ)| := by
        rw [← Int.cast_natCast v, show (v : ℤ) = |s| from Int.natCast_natAbs s, Int.cast_abs]
      have huv_eq : |(u : ℝ) * N - (v : ℝ) * M| = |(r : ℝ) * N + (s : ℝ) * M| := by
        rcases hopp with ⟨hrp, hsn⟩ | ⟨hrn, hsp⟩
        · have hu' : (u : ℝ) = (r : ℝ) := by
            rw [hu_abs, abs_of_pos (by exact_mod_cast hrp)]
          have hv' : (v : ℝ) = -(s : ℝ) := by
            rw [hv_abs, abs_of_neg (by exact_mod_cast hsn)]
          rw [hu', hv']; ring_nf
        · have hu' : (u : ℝ) = -(r : ℝ) := by
            rw [hu_abs, abs_of_neg (by exact_mod_cast hrn)]
          have hv' : (v : ℝ) = (s : ℝ) := by
            rw [hv_abs, abs_of_pos (by exact_mod_cast hsp)]
          rw [hu', hv', ← abs_neg]; congr 1; ring
      set d : ℕ := Nat.gcd u v
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left v (by omega)
      set a : ℕ := u / d
      set b : ℕ := v / d
      have ha1 : 1 ≤ a := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left u v)) hd_pos
      have hb1 : 1 ≤ b := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right u v)) hd_pos
      have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hd_pos
      have ha_le : (a : ℝ) ≤ log P ^ ((1 : ℝ) / 100) := by
        have h1 : (a : ℝ) ≤ (u : ℝ) := by exact_mod_cast Nat.div_le_self u d
        have h3 : log P ^ ((1 : ℝ) / 500) ≤ log P ^ ((1 : ℝ) / 100) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [hs.hlogP_ge]) (by norm_num)
        linarith only [h1, hu_abs, hr_le, h3]
      have hb_le : (b : ℝ) ≤ log P ^ ((1 : ℝ) / 100) := by
        have h1 : (b : ℝ) ≤ (v : ℝ) := by exact_mod_cast Nat.div_le_self v d
        have h3 : log P ^ ((1 : ℝ) / 500) ≤ log P ^ ((1 : ℝ) / 100) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [hs.hlogP_ge]) (by norm_num)
        linarith only [h1, hv_abs, hs_le, h3]
      have hab_eq : (d : ℝ) * |(a : ℝ) * N - (b : ℝ) * M| = |(u : ℝ) * N - (v : ℝ) * M| := by
        have hu_eq : (d : ℝ) * (a : ℝ) = (u : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)
        have hv_eq : (d : ℝ) * (b : ℝ) = (v : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)
        rw [← abs_of_pos (show (0 : ℝ) < (d : ℝ) by exact_mod_cast hd_pos), ← abs_mul, mul_sub,
          ← mul_assoc, ← mul_assoc, hu_eq, hv_eq]
      have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
      have hab_le : |(a : ℝ) * N - (b : ℝ) * M| ≤ P / log P ^ (1000 : ℕ) := by
        have hle1 : |(a : ℝ) * N - (b : ℝ) * M| ≤ (d : ℝ) * |(a : ℝ) * N - (b : ℝ) * M| := by
          nlinarith only [hd_ge1, abs_nonneg ((a : ℝ) * N - (b : ℝ) * M)]
        linarith only [hle1, hab_eq, huv_eq, hsm]
      linarith only [hab_le, hno a b ha1 hb1 hcop ha_le hb_le]
    · exact hlg
  -- Bound the double integral sum using `avg_integral_eChar_div_le`.
  have hdouble : ‖-(∑ r ∈ S_idx, ∑ s ∈ S_idx,
        (1 / (4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ))) *
          ((scaleLen P : ℂ)⁻¹ *
            ∫ t in P..scaleHi P, eChar ((r : ℝ) * N / t + (s : ℝ) * M / t ^ (1 : ℕ))))‖ ≤
      1 / log P ^ ((1 : ℝ) / 1000) := by
    rw [norm_neg]
    have hcard_S : (S_idx.card : ℝ) ≤ 3 * log P ^ ((1 : ℝ) / 500) := by
      have hsub : S_idx.card ≤ (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).card := Finset.card_filter_le _ _
      have hcard_Icc : (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).card = 2 * N₀ + 1 := by
        simp [Int.card_Icc]; omega
      have hle' : (S_idx.card : ℝ) ≤ 2 * (N₀ : ℝ) + 1 :=
        by exact_mod_cast (show S_idx.card ≤ 2 * N₀ + 1 from hcard_Icc ▸ hsub)
      have h1 : 1 ≤ log P ^ ((1 : ℝ) / 500) :=
        Real.one_le_rpow (by linarith [hs.hlogP_ge]) (by norm_num)
      linarith only [hle', hN0_hi_rpow, h1]
    have hterm : ∀ r ∈ S_idx, ∀ s ∈ S_idx,
        ‖(1 / (4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ))) *
          ((scaleLen P : ℂ)⁻¹ *
            ∫ t in P..scaleHi P, eChar ((r : ℝ) * N / t + (s : ℝ) * M / t ^ (1 : ℕ)))‖ ≤
          3 / log P ^ (900 : ℕ) := by
      intro r hr s hs_mem
      have hcoeff : ‖(1 : ℂ) / (4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ))‖ ≤ 1 :=
        norm_fourier_coeff2_le_one (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp hs_mem).2
      have harg_eq : (fun t : ℝ => eChar ((r : ℝ) * N / t + (s : ℝ) * M / t ^ (1 : ℕ))) =
          (fun t : ℝ => eChar (((r : ℝ) * N + (s : ℝ) * M) / t)) := by
        ext t; simp [pow_one, add_div]
      rw [harg_eq, norm_mul]
      have hint := avg_integral_eChar_div_le hs.hP_ge2 hs.hlogP_ge (hpair_large r hr s hs_mem)
      calc ‖(1 : ℂ) / (4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ))‖ * _
          ≤ 1 * (3 / log P ^ (900 : ℕ)) := mul_le_mul hcoeff hint (norm_nonneg _) zero_le_one
        _ = 3 / log P ^ (900 : ℕ) := one_mul _
    calc ‖∑ r ∈ S_idx, ∑ s ∈ S_idx, _‖
        ≤ (S_idx.card : ℝ) * ((S_idx.card : ℝ) * (3 / log P ^ (900 : ℕ))) := by
          refine le_trans (norm_sum_le _ _) ?_
          calc ∑ r ∈ S_idx, ‖∑ s ∈ S_idx, _‖
              ≤ ∑ r ∈ S_idx, ((S_idx.card : ℝ) * (3 / log P ^ (900 : ℕ))) := by
                refine Finset.sum_le_sum fun r hr => le_trans (norm_sum_le _ _) ?_
                calc ∑ s ∈ S_idx, ‖_‖ ≤ ∑ _s ∈ S_idx, (3 / log P ^ (900 : ℕ)) :=
                      Finset.sum_le_sum fun s hs_mem => hterm r hr s hs_mem
                  _ = (S_idx.card : ℝ) * (3 / log P ^ (900 : ℕ)) := by simp
            _ = (S_idx.card : ℝ) * ((S_idx.card : ℝ) * (3 / log P ^ (900 : ℕ))) := by simp
      _ ≤ (3 * log P ^ ((1 : ℝ) / 500)) *
            ((3 * log P ^ ((1 : ℝ) / 500)) * (3 / log P ^ (900 : ℕ))) := by gcongr
      _ ≤ 1 / log P ^ ((1 : ℝ) / 1000) := by
          have hle1 : log P ^ ((1 : ℝ) / 500) ≤ log P := by
            calc log P ^ ((1 : ℝ) / 500) ≤ log P ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith [hs.hlogP_ge]) (by norm_num)
              _ = log P := Real.rpow_one _
          have hle2 : log P ^ ((1 : ℝ) / 1000) ≤ log P := by
            calc log P ^ ((1 : ℝ) / 1000) ≤ log P ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith [hs.hlogP_ge]) (by norm_num)
              _ = log P := Real.rpow_one _
          have hpow900 : 27 * log P ^ (3 : ℕ) ≤ log P ^ (900 : ℕ) := by
            have hcube : 27 ≤ log P ^ (2 : ℕ) := by nlinarith only [hs.hlogP_ge]
            have h5 : log P ^ (5 : ℕ) ≤ log P ^ (900 : ℕ) :=
              pow_le_pow_right₀ (by linarith [hs.hlogP_ge]) (by omega)
            have hsplit : log P ^ (5 : ℕ) = log P ^ (2 : ℕ) * log P ^ (3 : ℕ) := by rw [← pow_add]
            nlinarith only [hcube, h5, hsplit, pow_pos hlogP_pos 3]
          have hnum_le : (3 * log P ^ ((1 : ℝ) / 500)) *
              ((3 * log P ^ ((1 : ℝ) / 500)) * 3) * log P ^ ((1 : ℝ) / 1000) ≤
              27 * log P ^ (3 : ℕ) := by
            have h1 : (3 * log P ^ ((1 : ℝ) / 500)) * (3 * log P ^ ((1 : ℝ) / 500)) * 3 *
                log P ^ ((1 : ℝ) / 1000) ≤ (3 * log P) * (3 * log P) * 3 * log P := by
              have hnn1 : 0 ≤ log P ^ ((1 : ℝ) / 500) := by positivity
              have hnn2 : 0 ≤ log P ^ ((1 : ℝ) / 1000) := by positivity
              gcongr
            have h2 : (3 * log P) * (3 * log P) * 3 * log P = 27 * log P ^ (3 : ℕ) := by ring
            linarith only [h1, h2]
          rw [mul_div_assoc', mul_div_assoc',
            div_le_div_iff₀ (pow_pos hlogP_pos 900) (by positivity)]
          linarith only [hnum_le, hpow900]
  -- Combine `hprod`, `hdouble`, and `hmeanN * hmeanM`.
  have h120 : 120 / Real.sqrt N₀ ≤ 240 / log P ^ ((1 : ℝ) / 1000) := by
    calc 120 / Real.sqrt N₀ ≤ 120 / (log P ^ ((1 : ℝ) / 1000) / 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt_lo
      _ = 240 / log P ^ ((1 : ℝ) / 1000) := by ring
  have hmeans : |primeAvg P (sawtoothAt N 1) * primeAvg P (sawtoothAt M 1)| ≤
      1 / log P ^ ((1 : ℝ) / 1000) := by
    rw [abs_mul]
    have h1 : |primeAvg P (sawtoothAt N 1)| * |primeAvg P (sawtoothAt M 1)| ≤
        1600 / log P ^ (20 : ℕ) := by
      calc |primeAvg P (sawtoothAt N 1)| * |primeAvg P (sawtoothAt M 1)|
          ≤ (40 / log P ^ (10 : ℕ)) * (40 / log P ^ (10 : ℕ)) :=
            mul_le_mul hmeanN hmeanM (abs_nonneg _) (by positivity)
        _ = 1600 / log P ^ (20 : ℕ) := by rw [div_mul_div_comm, ← pow_add]; norm_num
    have h2 : 1600 / log P ^ (20 : ℕ) ≤ 1 / log P ^ ((1 : ℝ) / 1000) := by
      rw [div_le_div_iff₀ (pow_pos hlogP_pos 20) (by positivity)]
      have hle1 : log P ^ ((1 : ℝ) / 1000) ≤ log P := by
        calc log P ^ ((1 : ℝ) / 1000) ≤ log P ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [hs.hlogP_ge]) (by norm_num)
          _ = log P := Real.rpow_one _
      have h19 : 1600 ≤ log P ^ (19 : ℕ) := by
        have h4 : (10 : ℝ) ^ 4 ≤ log P ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) hs.hlogP_ge 4
        exact le_trans (by norm_num) (le_trans h4
          (pow_le_pow_right₀ (by linarith [hs.hlogP_ge]) (by omega)))
      have hsplit : log P ^ (20 : ℕ) = log P ^ (19 : ℕ) * log P := by rw [← pow_succ]
      rw [hsplit]
      nlinarith only [hle1, h19, hlogP_pos]
    exact le_trans h1 h2
  have hprod_bd : |primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M 1 p)| ≤
      241 / log P ^ ((1 : ℝ) / 1000) := by
    set mainSum : ℂ := -(∑ r ∈ S_idx, ∑ s ∈ S_idx,
      (1 / (4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ))) *
        ((scaleLen P : ℂ)⁻¹ *
          ∫ t in P..scaleHi P, eChar ((r : ℝ) * N / t + (s : ℝ) * M / t ^ (1 : ℕ))))
    have htri := norm_add_le
      ((primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M 1 p) : ℂ) - mainSum) mainSum
    have h1 : |primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M 1 p)| ≤
        120 / Real.sqrt N₀ + 1 / log P ^ ((1 : ℝ) / 1000) := by
      have h2 : |primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M 1 p)| ≤
          ‖(primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M 1 p) : ℂ) - mainSum‖ +
            ‖mainSum‖ := by
        simpa [Complex.norm_real, Real.norm_eq_abs] using htri
      linarith only [h2, hprod, hdouble]
    have hsum : 240 / log P ^ ((1 : ℝ) / 1000) + 1 / log P ^ ((1 : ℝ) / 1000) =
        241 / log P ^ ((1 : ℝ) / 1000) := by ring
    linarith only [h1, h120, hsum]
  have habs := abs_sub (primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M 1 p))
    (primeAvg P (sawtoothAt N 1) * primeAvg P (sawtoothAt M 1))
  have hsum2 : 241 / log P ^ ((1 : ℝ) / 1000) + 1 / log P ^ ((1 : ℝ) / 1000) ≤
      250 / log P ^ ((1 : ℝ) / 1000) := by
    have : 241 / log P ^ ((1 : ℝ) / 1000) + 1 / log P ^ ((1 : ℝ) / 1000) =
        242 / log P ^ ((1 : ℝ) / 1000) := by ring
    rw [this]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  linarith only [habs, hprod_bd, hmeans, hsum2]

private lemma CovSetup.empCov_resonant_nonres_bd {ε C₁ C₂ P N M : ℝ} {n m n' m' a b N₀ : ℕ}
    (hs : CovSetup ε C₁ C₂ P) (hgs : GoodScale ε n m n' m' P)
    (hN_tgt : IsTargetVal n m n' m' N) (hM_tgt : IsTargetVal n m n' m' M)
    (hM_lo : P * log P ^ (1000 : ℕ) ≤ M)
    (ha1 : 1 ≤ a) (ha_le : (a : ℝ) ≤ log P ^ ((1 : ℝ) / 100))
    (hrel : |(a : ℝ) * N - (b : ℝ) * M| ≤ P / log P ^ (1000 : ℕ))
    (hN0_hi_rpow : (N₀ : ℝ) ≤ log P ^ ((1 : ℝ) / 500)) :
    ‖∑ p ∈ (((Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).filter (· ≠ 0)) ×ˢ
        ((Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).filter (· ≠ 0))).filter
        (fun p => (a : ℤ) * p.2 + (b : ℤ) * p.1 ≠ 0),
      -(1 / (4 * Real.pi ^ 2 * (p.1 : ℂ) * (p.2 : ℂ))) *
        ((scaleLen P : ℂ)⁻¹ *
          ∫ t in P..scaleHi P,
            eChar ((p.1 : ℝ) * N / t + (p.2 : ℝ) * M / t ^ (1 : ℕ)))‖ ≤
      1 / log P ^ ((1 : ℝ) / 1000) := by
  have hP_pos : 0 < P := by linarith [hs.hP_ge2]
  have hlogP_pos : 0 < log P := by linarith [hs.hlogP_ge]
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  set S_idx : Finset ℤ := (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).filter (· ≠ 0)
  set pairs := S_idx ×ˢ S_idx
  set nonResPairs := pairs.filter fun p => (a : ℤ) * p.2 + (b : ℤ) * p.1 ≠ 0
  let term : ℤ × ℤ → ℂ := fun p =>
    -(1 / (4 * Real.pi ^ 2 * (p.1 : ℂ) * (p.2 : ℂ))) *
      ((scaleLen P : ℂ)⁻¹ *
        ∫ t in P..scaleHi P, eChar ((p.1 : ℝ) * N / t + (p.2 : ℝ) * M / t ^ (1 : ℕ)))
  change ‖∑ p ∈ nonResPairs, term p‖ ≤ 1 / log P ^ ((1 : ℝ) / 1000)
  have hnonres_large : ∀ p ∈ nonResPairs,
      P * log P ^ (1000 : ℕ) ≤ |(p.1 : ℝ) * N + (p.2 : ℝ) * M| := by
    intro p hp
    simp only [nonResPairs, pairs, S_idx, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at hp
    have hr_le : |(p.1 : ℝ)| ≤ log P ^ ((1 : ℝ) / 500) :=
      le_trans (abs_le.mpr ⟨by exact_mod_cast hp.1.1.1.1, by exact_mod_cast hp.1.1.1.2⟩) hN0_hi_rpow
    have hs_le : |(p.2 : ℝ)| ≤ log P ^ ((1 : ℝ) / 500) :=
      le_trans (abs_le.mpr ⟨by exact_mod_cast hp.1.2.1.1, by exact_mod_cast hp.1.2.1.2⟩) hN0_hi_rpow
    rcases hgs.dichotomy_target_pair (r := p.1) (s := p.2) hN_tgt hM_tgt
        (by linarith only [hr_le, hs_le, hs.hN0_log]) with hsm | hlg
    · exfalso
      have halg : ((a : ℤ) * p.2 + (b : ℤ) * p.1 : ℝ) * M =
          (a : ℝ) * ((p.1 : ℝ) * N + (p.2 : ℝ) * M) -
            (p.1 : ℝ) * ((a : ℝ) * N - (b : ℝ) * M) := by push_cast; ring
      have hint_ge1 : (1 : ℝ) ≤ |((a : ℤ) * p.2 + (b : ℤ) * p.1 : ℝ)| := by
        have h := one_le_abs_intCast hp.2
        push_cast at h
        exact h
      have hlhs_ge : P * log P ^ (1000 : ℕ) ≤ |((a : ℤ) * p.2 + (b : ℤ) * p.1 : ℝ) * M| := by
        rw [abs_mul, abs_of_nonneg hM_tgt.1]
        nlinarith only [hint_ge1, hM_lo, hM_tgt.1]
      have hrhs_le : |(a : ℝ) * ((p.1 : ℝ) * N + (p.2 : ℝ) * M) -
          (p.1 : ℝ) * ((a : ℝ) * N - (b : ℝ) * M)| ≤
          (2 * log P ^ ((1 : ℝ) / 100)) * (P / log P ^ (1000 : ℕ)) := by
        have htri := abs_sub ((a : ℝ) * ((p.1 : ℝ) * N + (p.2 : ℝ) * M))
          ((p.1 : ℝ) * ((a : ℝ) * N - (b : ℝ) * M))
        rw [abs_mul, abs_mul, abs_of_pos ha_pos] at htri
        have h1 : (a : ℝ) * |(p.1 : ℝ) * N + (p.2 : ℝ) * M| ≤
            log P ^ ((1 : ℝ) / 100) * (P / log P ^ (1000 : ℕ)) :=
          mul_le_mul ha_le hsm (abs_nonneg _) (by positivity)
        have hr_100 : |(p.1 : ℝ)| ≤ log P ^ ((1 : ℝ) / 100) :=
          le_trans hr_le
            (Real.rpow_le_rpow_of_exponent_le (by linarith [hs.hlogP_ge]) (by norm_num))
        have h2 : |(p.1 : ℝ)| * |(a : ℝ) * N - (b : ℝ) * M| ≤
            log P ^ ((1 : ℝ) / 100) * (P / log P ^ (1000 : ℕ)) :=
          mul_le_mul hr_100 hrel (abs_nonneg _) (by positivity)
        linarith only [htri, h1, h2]
      have hcontra : (2 * log P ^ ((1 : ℝ) / 100)) * (P / log P ^ (1000 : ℕ)) <
          P * log P ^ (1000 : ℕ) := by
        have hle1 : log P ^ ((1 : ℝ) / 100) ≤ log P := by
          calc log P ^ ((1 : ℝ) / 100) ≤ log P ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [hs.hlogP_ge]) (by norm_num)
            _ = log P := Real.rpow_one _
        have h1 : (2 * log P ^ ((1 : ℝ) / 100)) * (P / log P ^ (1000 : ℕ)) ≤
            2 * P * log P / log P ^ (1000 : ℕ) := by
          have hnn : 0 ≤ P / log P ^ (1000 : ℕ) := by positivity
          have hmul := mul_le_mul_of_nonneg_right
            (show 2 * log P ^ ((1 : ℝ) / 100) ≤ 2 * log P by linarith only [hle1]) hnn
          have heq : 2 * log P * (P / log P ^ (1000 : ℕ)) =
              2 * P * log P / log P ^ (1000 : ℕ) := by ring
          linarith only [hmul, heq]
        have h2 : 2 * P * log P / log P ^ (1000 : ℕ) < P := by
          rw [div_lt_iff₀ (pow_pos hlogP_pos 1000)]
          have hpow : 2 * log P < log P ^ (1000 : ℕ) := by
            have hsq : 2 * log P < log P ^ (2 : ℕ) := by nlinarith only [hs.hlogP_ge]
            exact lt_of_lt_of_le hsq (pow_le_pow_right₀ (by linarith [hs.hlogP_ge]) (by omega))
          nlinarith only [hpow, hP_pos]
        have h3 : P < P * log P ^ (1000 : ℕ) :=
          lt_mul_of_one_lt_right hP_pos (one_lt_pow₀ (by linarith [hs.hlogP_ge]) (by omega))
        linarith only [h1, h2, h3]
      rw [halg] at hlhs_ge
      linarith only [hlhs_ge, hrhs_le, hcontra]
    · exact hlg
  have hcard_S : (S_idx.card : ℝ) ≤ 3 * log P ^ ((1 : ℝ) / 500) := by
    have hsub : S_idx.card ≤ (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).card := Finset.card_filter_le _ _
    have hcard_Icc : (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).card = 2 * N₀ + 1 := by
      simp [Int.card_Icc]; omega
    have hle' : (S_idx.card : ℝ) ≤ 2 * (N₀ : ℝ) + 1 := by
      exact_mod_cast (show S_idx.card ≤ 2 * N₀ + 1 from hcard_Icc ▸ hsub)
    have h1 : 1 ≤ log P ^ ((1 : ℝ) / 500) :=
      Real.one_le_rpow (by linarith [hs.hlogP_ge]) (by norm_num)
    linarith only [hle', hN0_hi_rpow, h1]
  have hcard_nr : (nonResPairs.card : ℝ) ≤ (3 * log P ^ ((1 : ℝ) / 500)) ^ 2 := by
    have h1 : nonResPairs.card ≤ pairs.card := Finset.card_filter_le _ _
    have h2 : (nonResPairs.card : ℝ) ≤ (S_idx.card : ℝ) ^ 2 := by
      have : pairs.card = S_idx.card * S_idx.card := Finset.card_product S_idx S_idx
      rw [this] at h1
      have h3 : (nonResPairs.card : ℝ) ≤ ((S_idx.card * S_idx.card : ℕ) : ℝ) := by
        exact_mod_cast h1
      push_cast at h3; rw [sq]; exact h3
    exact le_trans h2 (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_S 2)
  have hterm_bd : ∀ p ∈ nonResPairs, ‖term p‖ ≤ 3 / log P ^ (900 : ℕ) := by
    intro p hp
    have hp_mem := (Finset.mem_filter.mp hp).1
    rw [Finset.mem_product] at hp_mem
    dsimp only [term]
    rw [norm_mul, norm_neg]
    have hcoeff : ‖(1 : ℂ) / (4 * Real.pi ^ 2 * (p.1 : ℂ) * (p.2 : ℂ))‖ ≤ 1 :=
      norm_fourier_coeff2_le_one (Finset.mem_filter.mp hp_mem.1).2
        (Finset.mem_filter.mp hp_mem.2).2
    have harg_eq : (fun t : ℝ => eChar ((p.1 : ℝ) * N / t + (p.2 : ℝ) * M / t ^ (1 : ℕ))) =
        (fun t : ℝ => eChar (((p.1 : ℝ) * N + (p.2 : ℝ) * M) / t)) := by
      ext t; simp [pow_one, add_div]
    rw [harg_eq]
    have hint := avg_integral_eChar_div_le hs.hP_ge2 hs.hlogP_ge (hnonres_large p hp)
    calc ‖(1 : ℂ) / (4 * Real.pi ^ 2 * (p.1 : ℂ) * (p.2 : ℂ))‖ * _
        ≤ 1 * (3 / log P ^ (900 : ℕ)) := mul_le_mul hcoeff hint (norm_nonneg _) zero_le_one
      _ = 3 / log P ^ (900 : ℕ) := one_mul _
  calc ‖∑ p ∈ nonResPairs, term p‖
      ≤ ∑ p ∈ nonResPairs, ‖term p‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ nonResPairs, (3 / log P ^ (900 : ℕ)) := Finset.sum_le_sum hterm_bd
    _ = (nonResPairs.card : ℝ) * (3 / log P ^ (900 : ℕ)) := by simp
    _ ≤ (3 * log P ^ ((1 : ℝ) / 500)) ^ 2 * (3 / log P ^ (900 : ℕ)) :=
        mul_le_mul_of_nonneg_right hcard_nr (by positivity)
    _ ≤ 1 / log P ^ ((1 : ℝ) / 1000) := by
        have hle1 : log P ^ ((1 : ℝ) / 500) ≤ log P := by
          calc log P ^ ((1 : ℝ) / 500) ≤ log P ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [hs.hlogP_ge]) (by norm_num)
            _ = log P := Real.rpow_one _
        have hle2 : log P ^ ((1 : ℝ) / 1000) ≤ log P := by
          calc log P ^ ((1 : ℝ) / 1000) ≤ log P ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [hs.hlogP_ge]) (by norm_num)
            _ = log P := Real.rpow_one _
        have hpow900 : 27 * log P ^ (3 : ℕ) ≤ log P ^ (900 : ℕ) := by
          have hcube : 27 ≤ log P ^ (2 : ℕ) := by nlinarith only [hs.hlogP_ge]
          have h5 : log P ^ (5 : ℕ) ≤ log P ^ (900 : ℕ) :=
            pow_le_pow_right₀ (by linarith [hs.hlogP_ge]) (by omega)
          have hsplit : log P ^ (5 : ℕ) = log P ^ (2 : ℕ) * log P ^ (3 : ℕ) := by rw [← pow_add]
          nlinarith only [hcube, h5, hsplit, pow_pos hlogP_pos 3]
        rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hlogP_pos 900) (by positivity)]
        have h1 : (3 * log P ^ ((1 : ℝ) / 500)) ^ 2 * 3 * log P ^ ((1 : ℝ) / 1000) ≤
            (3 * log P) ^ 2 * 3 * log P := by
          have hnn1 : 0 ≤ log P ^ ((1 : ℝ) / 500) := by positivity
          have hnn2 : 0 ≤ log P ^ ((1 : ℝ) / 1000) := by positivity
          gcongr
        have h2 : (3 * log P) ^ 2 * 3 * log P = 27 * log P ^ (3 : ℕ) := by ring
        linarith only [h1, h2, hpow900]

private lemma CovSetup.empCov_resonant_res_approx {ε C₁ C₂ P N M : ℝ} {a b N₀ : ℕ}
    (hs : CovSetup ε C₁ C₂ P) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hcop : Nat.Coprime a b)
    (hrel : |(a : ℝ) * N - (b : ℝ) * M| ≤ P / log P ^ (1000 : ℕ))
    (hN0_ge1 : 1 ≤ N₀) (hN0_hi_rpow : (N₀ : ℝ) ≤ log P ^ ((1 : ℝ) / 500)) :
    ‖(∑ p ∈ (((Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).filter (· ≠ 0)) ×ˢ
        ((Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).filter (· ≠ 0))).filter
        (fun p => (a : ℤ) * p.2 + (b : ℤ) * p.1 = 0),
      -(1 / (4 * Real.pi ^ 2 * (p.1 : ℂ) * (p.2 : ℂ))) *
        ((scaleLen P : ℂ)⁻¹ *
          ∫ t in P..scaleHi P,
            eChar ((p.1 : ℝ) * N / t + (p.2 : ℝ) * M / t ^ (1 : ℕ)))) -
      (((1 / (2 * Real.pi ^ 2 * (a : ℝ) * (b : ℝ))) *
        ∑ k ∈ Finset.Icc 1 (N₀ / max a b), (1 : ℝ) / (k : ℝ) ^ 2 : ℝ) : ℂ)‖ ≤
      1 / log P ^ ((1 : ℝ) / 1000) := by
  have hP_pos : 0 < P := by linarith [hs.hP_ge2]
  have hlogP_pos : 0 < log P := by linarith [hs.hlogP_ge]
  set S_idx : Finset ℤ := (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).filter (· ≠ 0)
  set pairs := S_idx ×ˢ S_idx
  set resPairs := pairs.filter fun p => (a : ℤ) * p.2 + (b : ℤ) * p.1 = 0
  let term : ℤ × ℤ → ℂ := fun p =>
    -(1 / (4 * Real.pi ^ 2 * (p.1 : ℂ) * (p.2 : ℂ))) *
      ((scaleLen P : ℂ)⁻¹ *
        ∫ t in P..scaleHi P, eChar ((p.1 : ℝ) * N / t + (p.2 : ℝ) * M / t ^ (1 : ℕ)))
  set K : ℕ := N₀ / max a b
  set kSet : Finset ℤ := (Finset.Icc (-(K : ℤ)) (K : ℤ)).filter (· ≠ 0)
  set mainReal : ℝ := (1 / (2 * Real.pi ^ 2 * (a : ℝ) * (b : ℝ))) *
      ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2
  change ‖(∑ p ∈ resPairs, term p) - (mainReal : ℂ)‖ ≤ 1 / log P ^ ((1 : ℝ) / 1000)
  have hres_eq : resPairs = kSet.image (fun k : ℤ => (k * (a : ℤ), -(k * (b : ℤ)))) := by
    ext ⟨r, s⟩
    simp only [resPairs, pairs, S_idx, kSet, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨⟨hr1, hr2⟩, hr0⟩, ⟨⟨hs1, hs2⟩, hs0⟩⟩, hrel_int⟩
      have hdvd : (a : ℤ) ∣ r := by
        have h1 : (a : ℤ) ∣ (b : ℤ) * r := ⟨-s, by linarith⟩
        have hcopZ : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
        exact hcopZ.dvd_of_dvd_mul_left h1
      obtain ⟨k, rfl⟩ := hdvd
      have hk0 : k ≠ 0 := by rintro rfl; simp at hr0
      have hs_eq : s = -(k * (b : ℤ)) := by
        have ha_ne : (a : ℤ) ≠ 0 := by omega
        have h1 : (a : ℤ) * (s + k * (b : ℤ)) = 0 := by linarith
        rcases mul_eq_zero.mp h1 with h | h
        · exact absurd h ha_ne
        · linarith
      have hk_abs : k.natAbs * max a b ≤ N₀ := by
        have ha_mul : k.natAbs * a ≤ N₀ := by
          have : ((a : ℤ) * k).natAbs ≤ N₀ := by omega
          rwa [Int.natAbs_mul, Int.natAbs_natCast, mul_comm] at this
        have hb_mul : k.natAbs * b ≤ N₀ := by
          have : (-(k * (b : ℤ))).natAbs ≤ N₀ := by omega
          rwa [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] at this
        rcases le_total a b with hab | hba
        · rwa [max_eq_right hab]
        · rwa [max_eq_left hba]
      have hleK : k.natAbs ≤ K := (Nat.le_div_iff_mul_le (by omega)).mpr hk_abs
      exact ⟨k, ⟨⟨by omega, by omega⟩, hk0⟩, Prod.ext (by ring) hs_eq.symm⟩
    · rintro ⟨k, ⟨⟨hk1, hk2⟩, hk0⟩, hmk⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmk
      have hk_le : k.natAbs ≤ K := by omega
      have hmul_max : k.natAbs * max a b ≤ N₀ :=
        le_trans (Nat.mul_le_mul_right _ hk_le) (Nat.div_mul_le_self N₀ (max a b))
      have ha_mul : k.natAbs * a ≤ N₀ :=
        le_trans (Nat.mul_le_mul_left _ (le_max_left a b)) hmul_max
      have hb_mul : k.natAbs * b ≤ N₀ :=
        le_trans (Nat.mul_le_mul_left _ (le_max_right a b)) hmul_max
      have hr_abs : (k * (a : ℤ)).natAbs ≤ N₀ := by
        rwa [Int.natAbs_mul, Int.natAbs_natCast]
      have hs_abs : (-(k * (b : ℤ))).natAbs ≤ N₀ := by
        rwa [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
      refine ⟨⟨⟨⟨by omega, by omega⟩, mul_ne_zero hk0 (by omega)⟩,
        ⟨⟨by omega, by omega⟩, neg_ne_zero.mpr (mul_ne_zero hk0 (by omega))⟩⟩, by ring⟩
  have hres_sum : ∑ p ∈ resPairs, term p =
      ∑ k ∈ kSet, (1 / (4 * Real.pi ^ 2 * (k : ℂ) ^ 2 * (a : ℂ) * (b : ℂ))) *
        ((scaleLen P : ℂ)⁻¹ *
          ∫ t in P..scaleHi P, eChar ((k : ℝ) * ((a : ℝ) * N - (b : ℝ) * M) / t)) := by
    rw [hres_eq, Finset.sum_image]
    · refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [term]
      have harg : (fun t : ℝ => eChar (((k * (a : ℤ) : ℤ) : ℝ) * N / t +
            ((-(k * (b : ℤ)) : ℤ) : ℝ) * M / t ^ (1 : ℕ))) =
          (fun t : ℝ => eChar ((k : ℝ) * ((a : ℝ) * N - (b : ℝ) * M) / t)) := by
        ext t; push_cast; rw [pow_one]; congr 1; ring
      rw [harg]
      push_cast
      have hden : -(1 / (4 * Real.pi ^ 2 * ((k : ℂ) * (a : ℂ)) * -((k : ℂ) * (b : ℂ)))) =
          1 / (4 * Real.pi ^ 2 * (k : ℂ) ^ 2 * (a : ℂ) * (b : ℂ)) := by
        have h1 : 4 * Real.pi ^ 2 * ((k : ℂ) * (a : ℂ)) * -((k : ℂ) * (b : ℂ)) =
            -(4 * Real.pi ^ 2 * (k : ℂ) ^ 2 * (a : ℂ) * (b : ℂ)) := by ring
        rw [h1, div_neg, neg_neg]
      rw [hden]
    · intro k₁ _ k₂ _ h
      have h1 : k₁ * (a : ℤ) = k₂ * (a : ℤ) := (Prod.mk.inj h).1
      exact mul_right_cancel₀ (by omega : (a : ℤ) ≠ 0) h1
  have hmain_eq : (mainReal : ℂ) =
      ∑ k ∈ kSet, (1 : ℂ) / (4 * Real.pi ^ 2 * (k : ℂ) ^ 2 * (a : ℂ) * (b : ℂ)) := by
    set posK : Finset ℤ := (Finset.Icc 1 K).image (fun k : ℕ => (k : ℤ))
    set negK : Finset ℤ := (Finset.Icc 1 K).image (fun k : ℕ => -(k : ℤ))
    have hdisj : Disjoint posK negK := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [posK, negK, Finset.mem_image, Finset.mem_Icc] at hz1 hz2
      obtain ⟨u, ⟨hu, _⟩, rfl⟩ := hz1
      obtain ⟨v, ⟨hv, _⟩, huv⟩ := hz2
      omega
    have hunion : kSet = posK ∪ negK := by
      ext z
      simp only [kSet, posK, negK, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union,
        Finset.mem_image]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · right; exact ⟨z.natAbs, ⟨by omega, by omega⟩, by omega⟩
        · left; exact ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩
      · rintro (⟨k, ⟨hk1, hk2⟩, rfl⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩) <;> omega
    rw [hunion, Finset.sum_union hdisj,
      Finset.sum_image (fun u _ v _ h => by exact_mod_cast h),
      Finset.sum_image (fun u _ v _ h => by omega), ← Finset.sum_add_distrib]
    dsimp only [mainReal]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [neg_sq]
    ring
  rw [hres_sum, hmain_eq, ← Finset.sum_sub_distrib]
  have hterm_err : ∀ k ∈ kSet,
      ‖(1 / (4 * Real.pi ^ 2 * (k : ℂ) ^ 2 * (a : ℂ) * (b : ℂ))) *
          ((scaleLen P : ℂ)⁻¹ *
            ∫ t in P..scaleHi P, eChar ((k : ℝ) * ((a : ℝ) * N - (b : ℝ) * M) / t)) -
        1 / (4 * Real.pi ^ 2 * (k : ℂ) ^ 2 * (a : ℂ) * (b : ℂ))‖ ≤
        2 * Real.pi * (N₀ : ℝ) / log P ^ (1000 : ℕ) := by
    intro k hk
    have hlen_pos : 0 < scaleLen P := by unfold scaleLen; positivity
    have hle : P ≤ scaleHi P := by
      unfold scaleHi
      have : 0 < P / log P ^ (100 : ℕ) := hlen_pos
      linarith only [this]
    have hfact : (1 / (4 * Real.pi ^ 2 * (k : ℂ) ^ 2 * (a : ℂ) * (b : ℂ))) *
          ((scaleLen P : ℂ)⁻¹ *
            ∫ t in P..scaleHi P, eChar ((k : ℝ) * ((a : ℝ) * N - (b : ℝ) * M) / t)) -
        1 / (4 * Real.pi ^ 2 * (k : ℂ) ^ 2 * (a : ℂ) * (b : ℂ)) =
        (1 / (4 * Real.pi ^ 2 * (k : ℂ) ^ 2 * (a : ℂ) * (b : ℂ))) *
          ((scaleLen P : ℂ)⁻¹ *
            ∫ t in P..scaleHi P, (eChar ((k : ℝ) * ((a : ℝ) * N - (b : ℝ) * M) / t) - 1)) := by
      have hcont : ContinuousOn
          (fun t : ℝ => eChar ((k : ℝ) * ((a : ℝ) * N - (b : ℝ) * M) / t))
          (Set.Icc P (scaleHi P)) := by
        unfold eChar
        refine Complex.continuous_exp.comp_continuousOn ?_
        exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_const.div continuousOn_id fun t ht => (lt_of_lt_of_le hP_pos ht.1).ne'))
      rw [intervalIntegral.integral_sub (hcont.intervalIntegrable_of_Icc hle)
        intervalIntegrable_const, intervalIntegral.integral_const, Complex.real_smul]
      have hsub : scaleHi P - P = scaleLen P := by unfold scaleHi scaleLen; ring
      rw [hsub, mul_one, mul_sub (scaleLen P : ℂ)⁻¹,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hlen_pos.ne')]
      ring
    rw [hfact, norm_mul]
    have hk_mem := Finset.mem_filter.mp hk
    have hcoeff : ‖(1 : ℂ) / (4 * Real.pi ^ 2 * (k : ℂ) ^ 2 * (a : ℂ) * (b : ℂ))‖ ≤ 1 :=
      norm_fourier_coeff_res_le_one hk_mem.2 ha1 hb1
    have hk_le_N0 : |(k : ℝ)| ≤ (N₀ : ℝ) := by
      have hK_le : K ≤ N₀ := Nat.div_le_self N₀ _
      have h1 : |(k : ℝ)| ≤ (K : ℝ) := by
        rw [abs_le]
        have := Finset.mem_Icc.mp hk_mem.1
        exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
      exact le_trans h1 (by exact_mod_cast hK_le)
    have hint_bd : ‖(scaleLen P : ℂ)⁻¹ *
        ∫ t in P..scaleHi P, (eChar ((k : ℝ) * ((a : ℝ) * N - (b : ℝ) * M) / t) - 1)‖ ≤
        2 * Real.pi * (N₀ : ℝ) / log P ^ (1000 : ℕ) := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlen_pos]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := P) (b := scaleHi P)
        (C := 2 * Real.pi * (N₀ : ℝ) / log P ^ (1000 : ℕ))
        (f := fun t => eChar ((k : ℝ) * ((a : ℝ) * N - (b : ℝ) * M) / t) - 1) fun t ht => by
          rw [Set.uIoc_of_le hle] at ht
          have ht_pos : 0 < t := lt_of_lt_of_le hP_pos ht.1.le
          refine le_trans (norm_eChar_sub_one_le _) ?_
          rw [abs_div, abs_mul, abs_of_pos ht_pos]
          have h1 : |(k : ℝ)| * |(a : ℝ) * N - (b : ℝ) * M| / t ≤
              (N₀ : ℝ) * (P / log P ^ (1000 : ℕ)) / P := by
            calc |(k : ℝ)| * |(a : ℝ) * N - (b : ℝ) * M| / t
                ≤ ((N₀ : ℝ) * (P / log P ^ (1000 : ℕ))) / t :=
                  div_le_div_of_nonneg_right
                    (mul_le_mul hk_le_N0 hrel (abs_nonneg _) (Nat.cast_nonneg N₀)) ht_pos.le
              _ ≤ ((N₀ : ℝ) * (P / log P ^ (1000 : ℕ))) / P :=
                  div_le_div_of_nonneg_left (by positivity) hP_pos ht.1.le
          have h2 : (N₀ : ℝ) * (P / log P ^ (1000 : ℕ)) / P = (N₀ : ℝ) / log P ^ (1000 : ℕ) := by
            rw [div_eq_iff hP_pos.ne']; ring
          rw [h2] at h1
          calc 2 * Real.pi * (|(k : ℝ)| * |(a : ℝ) * N - (b : ℝ) * M| / t)
              ≤ 2 * Real.pi * ((N₀ : ℝ) / log P ^ (1000 : ℕ)) :=
                mul_le_mul_of_nonneg_left h1 Real.two_pi_pos.le
            _ = 2 * Real.pi * (N₀ : ℝ) / log P ^ (1000 : ℕ) := by ring
      have hsub : |scaleHi P - P| = scaleLen P := by
        have : scaleHi P - P = scaleLen P := by unfold scaleHi scaleLen; ring
        rw [this, abs_of_pos hlen_pos]
      rw [hsub] at hbd
      calc (scaleLen P)⁻¹ * ‖∫ t in P..scaleHi P, _‖
          ≤ (scaleLen P)⁻¹ * (2 * Real.pi * (N₀ : ℝ) / log P ^ (1000 : ℕ) * scaleLen P) :=
            mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hlen_pos.le)
        _ = 2 * Real.pi * (N₀ : ℝ) / log P ^ (1000 : ℕ) := by
            rw [mul_comm _ (scaleLen P), ← mul_assoc, inv_mul_cancel₀ hlen_pos.ne', one_mul]
    calc ‖(1 : ℂ) / (4 * Real.pi ^ 2 * (k : ℂ) ^ 2 * (a : ℂ) * (b : ℂ))‖ * _
        ≤ 1 * (2 * Real.pi * (N₀ : ℝ) / log P ^ (1000 : ℕ)) :=
          mul_le_mul hcoeff hint_bd (norm_nonneg _) zero_le_one
      _ = 2 * Real.pi * (N₀ : ℝ) / log P ^ (1000 : ℕ) := one_mul _
  have hcard_k : (kSet.card : ℝ) ≤ 3 * (N₀ : ℝ) := by
    have h1 : kSet.card ≤ (Finset.Icc (-(K : ℤ)) (K : ℤ)).card := Finset.card_filter_le _ _
    have h2 : (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2 * K + 1 := by simp [Int.card_Icc]; omega
    have h3 : K ≤ N₀ := Nat.div_le_self N₀ _
    have h4 : kSet.card ≤ 3 * N₀ := by omega
    exact_mod_cast h4
  calc ‖∑ k ∈ kSet, _‖
      ≤ ∑ k ∈ kSet, ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ kSet, (2 * Real.pi * (N₀ : ℝ) / log P ^ (1000 : ℕ)) :=
        Finset.sum_le_sum hterm_err
    _ = (kSet.card : ℝ) * (2 * Real.pi * (N₀ : ℝ) / log P ^ (1000 : ℕ)) := by simp
    _ ≤ (3 * (N₀ : ℝ)) * (2 * Real.pi * (N₀ : ℝ) / log P ^ (1000 : ℕ)) :=
        mul_le_mul_of_nonneg_right hcard_k (by positivity)
    _ ≤ 1 / log P ^ ((1 : ℝ) / 1000) := by
        have hN0_le : (N₀ : ℝ) ≤ log P := by
          refine le_trans hN0_hi_rpow ?_
          calc log P ^ ((1 : ℝ) / 500) ≤ log P ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [hs.hlogP_ge]) (by norm_num)
            _ = log P := Real.rpow_one _
        have hle2 : log P ^ ((1 : ℝ) / 1000) ≤ log P := by
          calc log P ^ ((1 : ℝ) / 1000) ≤ log P ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [hs.hlogP_ge]) (by norm_num)
            _ = log P := Real.rpow_one _
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        have hpow1000 : 24 * log P ^ (3 : ℕ) ≤ log P ^ (1000 : ℕ) := by
          have hsq : 24 ≤ log P ^ (2 : ℕ) := by nlinarith only [hs.hlogP_ge]
          have h5 : log P ^ (5 : ℕ) ≤ log P ^ (1000 : ℕ) :=
            pow_le_pow_right₀ (by linarith [hs.hlogP_ge]) (by omega)
          have hsplit : log P ^ (5 : ℕ) = log P ^ (2 : ℕ) * log P ^ (3 : ℕ) := by rw [← pow_add]
          nlinarith only [hsq, h5, hsplit, pow_pos hlogP_pos 3]
        rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hlogP_pos 1000) (by positivity)]
        have h1 : 3 * (N₀ : ℝ) * (2 * Real.pi * (N₀ : ℝ)) * log P ^ ((1 : ℝ) / 1000) ≤
            3 * log P * (2 * 4 * log P) * log P := by
          have hnn2 : 0 ≤ log P ^ ((1 : ℝ) / 1000) := by positivity
          gcongr
        have h2 : 3 * log P * (2 * 4 * log P) * log P = 24 * log P ^ (3 : ℕ) := by ring
        linarith only [h1, h2, hpow1000]

private lemma CovSetup.empCov_resonant_basel {ε C₁ C₂ P : ℝ} {a b N₀ : ℕ}
    (hs : CovSetup ε C₁ C₂ P) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hN0_lo_real : log P ^ ((1 : ℝ) / 500) / 2 ≤ (N₀ : ℝ)) :
    |((1 / (2 * Real.pi ^ 2 * (a : ℝ) * (b : ℝ))) *
        ∑ k ∈ Finset.Icc 1 (N₀ / max a b), (1 : ℝ) / (k : ℝ) ^ 2) -
      1 / (12 * (a : ℝ) * (b : ℝ))| ≤ 1 / log P ^ ((1 : ℝ) / 1000) := by
  have hlogP_pos : 0 < log P := by linarith [hs.hlogP_ge]
  have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
  have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
  set K : ℕ := N₀ / max a b
  set mainReal : ℝ := (1 / (2 * Real.pi ^ 2 * (a : ℝ) * (b : ℝ))) *
      ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2
  have hpi2_ne : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have hconst_eq : (1 / (2 * Real.pi ^ 2 * (a : ℝ) * (b : ℝ))) * (Real.pi ^ 2 / 6) =
      1 / (12 * (a : ℝ) * (b : ℝ)) := by
    calc (1 / (2 * Real.pi ^ 2 * (a : ℝ) * (b : ℝ))) * (Real.pi ^ 2 / 6)
        = (Real.pi ^ 2 * 1) / (Real.pi ^ 2 * (12 * (a : ℝ) * (b : ℝ))) := by ring
      _ = 1 / (12 * (a : ℝ) * (b : ℝ)) := mul_div_mul_left 1 _ hpi2_ne
  have hdiff_eq : 1 / (12 * (a : ℝ) * (b : ℝ)) - mainReal =
      (1 / (2 * Real.pi ^ 2 * (a : ℝ) * (b : ℝ))) *
        (Real.pi ^ 2 / 6 - ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2) := by
    dsimp only [mainReal]
    rw [mul_sub, hconst_eq]
  obtain ⟨hb_nn, hb_ub, hb_tail⟩ := basel_partial_sum_diff K
  have hnn : 0 ≤ 1 / (12 * (a : ℝ) * (b : ℝ)) - mainReal := by
    rw [hdiff_eq]; exact mul_nonneg (by positivity) hb_nn
  rw [abs_sub_comm, abs_of_nonneg hnn]
  have hsq500 : log P ^ ((1 : ℝ) / 500) = (log P ^ ((1 : ℝ) / 1000)) ^ 2 := by
    rw [sq, ← Real.rpow_add hlogP_pos]; norm_num
  by_cases hab_lg : log P ^ ((1 : ℝ) / 1000) ≤ (a : ℝ) * (b : ℝ)
  · calc 1 / (12 * (a : ℝ) * (b : ℝ)) - mainReal
        ≤ (1 / (2 * Real.pi ^ 2 * (a : ℝ) * (b : ℝ))) * (Real.pi ^ 2 / 6) := by
          rw [hdiff_eq]; exact mul_le_mul_of_nonneg_left hb_ub (by positivity)
      _ = 1 / (12 * (a : ℝ) * (b : ℝ)) := hconst_eq
      _ ≤ 1 / log P ^ ((1 : ℝ) / 1000) := by
          refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
          have hpos_ab : 0 ≤ (a : ℝ) * (b : ℝ) := by positivity
          linarith only [hab_lg, hpos_ab]
  · push Not at hab_lg
    have hmax_le : ((max a b : ℕ) : ℝ) < log P ^ ((1 : ℝ) / 1000) := by
      have hle_prod : ((max a b : ℕ) : ℝ) ≤ (a : ℝ) * (b : ℝ) := by
        rw [Nat.cast_max]
        exact max_le (by nlinarith only [ha_ge1, hb_ge1]) (by nlinarith only [ha_ge1, hb_ge1])
      linarith only [hle_prod, hab_lg]
    have hmax_pos : (0 : ℝ) < ((max a b : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < max a b by omega)
    have hdiv_ge : log P ^ ((1 : ℝ) / 1000) / 2 ≤ (N₀ : ℝ) / ((max a b : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hmax_pos]
      have h1 : log P ^ ((1 : ℝ) / 1000) * ((max a b : ℕ) : ℝ) ≤ log P ^ ((1 : ℝ) / 500) := by
        rw [hsq500, sq]
        exact mul_le_mul_of_nonneg_left hmax_le.le (by positivity)
      linarith only [h1, hN0_lo_real]
    have hK_ge : log P ^ ((1 : ℝ) / 1000) / 4 ≤ (K : ℝ) := by
      have hfl : (N₀ : ℝ) / ((max a b : ℕ) : ℝ) - 1 < (K : ℝ) := by
        have h := Nat.lt_div_mul_add (a := N₀) (b := max a b) (by omega)
        have hR : (N₀ : ℝ) < (K : ℝ) * ((max a b : ℕ) : ℝ) + ((max a b : ℕ) : ℝ) := by
          exact_mod_cast h
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hmax_pos]
        linarith only [hR]
      linarith only [hfl, hdiv_ge, hs.hN0_ge]
    have hK1 : 1 ≤ K := by
      exact_mod_cast (by linarith only [hK_ge, hs.hN0_ge] : (1 : ℝ) ≤ (K : ℝ))
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    calc 1 / (12 * (a : ℝ) * (b : ℝ)) - mainReal
        ≤ (1 / (2 * Real.pi ^ 2 * (a : ℝ) * (b : ℝ))) * (1 / (K : ℝ)) := by
          rw [hdiff_eq]; exact mul_le_mul_of_nonneg_left (hb_tail hK1) (by positivity)
      _ = 1 / (2 * Real.pi ^ 2 * (a : ℝ) * (b : ℝ) * (K : ℝ)) := by ring
      _ ≤ 1 / log P ^ ((1 : ℝ) / 1000) := by
          refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
          have hpi2 : 9 ≤ Real.pi ^ 2 := by nlinarith only [Real.pi_gt_three]
          have hab1 : 1 ≤ (a : ℝ) * (b : ℝ) := by nlinarith only [ha_ge1, hb_ge1]
          have h4K : log P ^ ((1 : ℝ) / 1000) ≤ 4 * (K : ℝ) := by linarith only [hK_ge]
          have h18K : 4 * (K : ℝ) ≤ 2 * Real.pi ^ 2 * ((a : ℝ) * (b : ℝ)) * (K : ℝ) := by
            have h18 : 18 ≤ 2 * Real.pi ^ 2 * ((a : ℝ) * (b : ℝ)) := by
              nlinarith only [hpi2, hab1]
            nlinarith only [h18, hK_pos]
          linarith only [h4K, h18K]

/-- **Proposition 3.2(iii)** (resonant case): if `j = 1`, `N, M ≥ P * (log P)^1000`, and
there exist coprime `1 ≤ a, b ≤ (log P)^(1/100)` with `|a * N - b * M| ≤ P / (log P)^1000`, then
`|c_1(N, M) - 1 / (12 * a * b)| ≤ 250 / (log P)^(1/1000)`. -/
theorem CovSetup.empCov_resonant {ε C₁ C₂ P N M : ℝ} {n m n' m' a b : ℕ}
    (hs : CovSetup ε C₁ C₂ P) (hgs : GoodScale ε n m n' m' P)
    (hN_tgt : IsTargetVal n m n' m' N) (hM_tgt : IsTargetVal n m n' m' M)
    (hN_lo : P * log P ^ (1000 : ℕ) ≤ N) (hM_lo : P * log P ^ (1000 : ℕ) ≤ M)
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hcop : Nat.Coprime a b)
    (ha_le : (a : ℝ) ≤ log P ^ ((1 : ℝ) / 100))
    (_hb_le : (b : ℝ) ≤ log P ^ ((1 : ℝ) / 100))
    (hrel : |(a : ℝ) * N - (b : ℝ) * M| ≤ P / log P ^ (1000 : ℕ)) :
    |empCov P 1 N M - 1 / (12 * (a : ℝ) * (b : ℝ))| ≤ 250 / log P ^ ((1 : ℝ) / 1000) := by
  have hlogP_pos : 0 < log P := by linarith [hs.hlogP_ge]
  have hN_hi : N ≤ exp (log P ^ ((3 : ℝ) / 2 - ε / 10)) := le_trans hN_tgt.2.1 hgs.upper
  have hM_hi : M ≤ exp (log P ^ ((3 : ℝ) / 2 - ε / 10)) := le_trans hM_tgt.2.1 hgs.upper
  set N₀ : ℕ := ⌊log P ^ ((1 : ℝ) / 500)⌋₊
  have hN0_hi_rpow : (N₀ : ℝ) ≤ log P ^ ((1 : ℝ) / 500) := Nat.floor_le (by positivity)
  have hN0_hi_20 : (N₀ : ℝ) ≤ log P ^ (20 : ℕ) := by
    refine le_trans hN0_hi_rpow ?_
    calc log P ^ ((1 : ℝ) / 500) ≤ log P ^ ((20 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [hs.hlogP_ge]) (by norm_num)
      _ = log P ^ (20 : ℕ) := Real.rpow_natCast _ _
  have hsq500 : log P ^ ((1 : ℝ) / 500) = (log P ^ ((1 : ℝ) / 1000)) ^ 2 := by
    rw [sq, ← Real.rpow_add hlogP_pos]; norm_num
  have hN0_lo_real : log P ^ ((1 : ℝ) / 500) / 2 ≤ (N₀ : ℝ) := by
    have hgt : log P ^ ((1 : ℝ) / 500) - 1 < (N₀ : ℝ) := Nat.sub_one_lt_floor _
    have hge256 : 256 ≤ log P ^ ((1 : ℝ) / 500) := by rw [hsq500]; nlinarith only [hs.hN0_ge]
    linarith only [hgt, hge256]
  have hN0_ge1 : 1 ≤ N₀ := by
    have hge256 : 256 ≤ log P ^ ((1 : ℝ) / 500) := by rw [hsq500]; nlinarith only [hs.hN0_ge]
    exact_mod_cast (by linarith only [hN0_lo_real, hge256] : (1 : ℝ) ≤ (N₀ : ℝ))
  have hN0_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (show 0 < N₀ by omega)
  have hsqrt_lo : log P ^ ((1 : ℝ) / 1000) / 2 ≤ Real.sqrt N₀ := by
    rw [div_le_iff₀ (by norm_num)]
    have hsq : (log P ^ ((1 : ℝ) / 1000)) ^ 2 ≤ (2 * Real.sqrt N₀) ^ 2 := by
      rw [← hsq500, mul_pow, Real.sq_sqrt hN0_pos.le]; norm_num; linarith only [hN0_lo_real]
    nlinarith only [hsq, Real.rpow_nonneg hlogP_pos.le ((1 : ℝ) / 1000), Real.sqrt_nonneg N₀]
  rw [empCov_eq_sawtooth hs.primeWindow_nonempty]
  have hj1_hi : ((1 : ℕ) : ℝ) ≤ Real.sqrt (log P) := by
    rw [Nat.cast_one, Real.le_sqrt zero_le_one hlogP_pos.le]; linarith [hs.hlogP_ge]
  have hmeanN := hs.mean_sawtooth_bound (j := 1) le_rfl hj1_hi (by simpa using hN_lo) hN_hi
  have hmeanM := hs.mean_sawtooth_bound (j := 1) le_rfl hj1_hi (by simpa using hM_lo) hM_hi
  have hprod := hs.prod_sawtooth_approx (j := 1) le_rfl hj1_hi hN0_ge1 hN0_hi_20
    hN_lo hN_hi (by simpa using hM_lo) hM_hi
  set S_idx : Finset ℤ := (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).filter (· ≠ 0)
  let term : ℤ × ℤ → ℂ := fun p =>
    -(1 / (4 * Real.pi ^ 2 * (p.1 : ℂ) * (p.2 : ℂ))) *
      ((scaleLen P : ℂ)⁻¹ *
        ∫ t in P..scaleHi P, eChar ((p.1 : ℝ) * N / t + (p.2 : ℝ) * M / t ^ (1 : ℕ)))
  set pairs := S_idx ×ˢ S_idx
  set resPairs := pairs.filter fun p => (a : ℤ) * p.2 + (b : ℤ) * p.1 = 0
  set nonResPairs := pairs.filter fun p => (a : ℤ) * p.2 + (b : ℤ) * p.1 ≠ 0
  have hsum_split : (-(∑ r ∈ S_idx, ∑ s ∈ S_idx,
        (1 / (4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ))) *
          ((scaleLen P : ℂ)⁻¹ *
            ∫ t in P..scaleHi P, eChar ((r : ℝ) * N / t + (s : ℝ) * M / t ^ (1 : ℕ))))) =
      (∑ p ∈ resPairs, term p) + (∑ p ∈ nonResPairs, term p) := by
    have hprod_sum : (-(∑ r ∈ S_idx, ∑ s ∈ S_idx,
          (1 / (4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ))) *
            ((scaleLen P : ℂ)⁻¹ *
              ∫ t in P..scaleHi P, eChar ((r : ℝ) * N / t + (s : ℝ) * M / t ^ (1 : ℕ))))) =
        ∑ p ∈ pairs, term p := by
      rw [Finset.sum_product, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => by dsimp only [term]; ring
    rw [hprod_sum, ← Finset.sum_filter_add_sum_filter_not pairs
      (fun p => (a : ℤ) * p.2 + (b : ℤ) * p.1 = 0)]
  set mainReal : ℝ := (1 / (2 * Real.pi ^ 2 * (a : ℝ) * (b : ℝ))) *
      ∑ k ∈ Finset.Icc 1 (N₀ / max a b), (1 : ℝ) / (k : ℝ) ^ 2
  have hnonres_bd : ‖∑ p ∈ nonResPairs, term p‖ ≤ 1 / log P ^ ((1 : ℝ) / 1000) :=
    hs.empCov_resonant_nonres_bd hgs hN_tgt hM_tgt hM_lo ha1 ha_le hrel hN0_hi_rpow
  have hres_approx : ‖(∑ p ∈ resPairs, term p) - (mainReal : ℂ)‖ ≤
      1 / log P ^ ((1 : ℝ) / 1000) :=
    hs.empCov_resonant_res_approx ha1 hb1 hcop hrel hN0_ge1 hN0_hi_rpow
  have hbasel : |mainReal - 1 / (12 * (a : ℝ) * (b : ℝ))| ≤ 1 / log P ^ ((1 : ℝ) / 1000) :=
    hs.empCov_resonant_basel ha1 hb1 hN0_lo_real
  have h120 : 120 / Real.sqrt N₀ ≤ 240 / log P ^ ((1 : ℝ) / 1000) := by
    calc 120 / Real.sqrt N₀ ≤ 120 / (log P ^ ((1 : ℝ) / 1000) / 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt_lo
      _ = 240 / log P ^ ((1 : ℝ) / 1000) := by ring
  have hmeans : |primeAvg P (sawtoothAt N 1) * primeAvg P (sawtoothAt M 1)| ≤
      1 / log P ^ ((1 : ℝ) / 1000) := by
    rw [abs_mul]
    have h1 : |primeAvg P (sawtoothAt N 1)| * |primeAvg P (sawtoothAt M 1)| ≤
        1600 / log P ^ (20 : ℕ) := by
      calc |primeAvg P (sawtoothAt N 1)| * |primeAvg P (sawtoothAt M 1)|
          ≤ (40 / log P ^ (10 : ℕ)) * (40 / log P ^ (10 : ℕ)) :=
            mul_le_mul hmeanN hmeanM (abs_nonneg _) (by positivity)
        _ = 1600 / log P ^ (20 : ℕ) := by rw [div_mul_div_comm, ← pow_add]; norm_num
    have h2 : 1600 / log P ^ (20 : ℕ) ≤ 1 / log P ^ ((1 : ℝ) / 1000) := by
      rw [div_le_div_iff₀ (pow_pos hlogP_pos 20) (by positivity)]
      have hle1 : log P ^ ((1 : ℝ) / 1000) ≤ log P := by
        calc log P ^ ((1 : ℝ) / 1000) ≤ log P ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [hs.hlogP_ge]) (by norm_num)
          _ = log P := Real.rpow_one _
      have h19 : 1600 ≤ log P ^ (19 : ℕ) := by
        have h4 : (10 : ℝ) ^ 4 ≤ log P ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) hs.hlogP_ge 4
        exact le_trans (by norm_num) (le_trans h4
          (pow_le_pow_right₀ (by linarith [hs.hlogP_ge]) (by omega)))
      have hsplit : log P ^ (20 : ℕ) = log P ^ (19 : ℕ) * log P := by rw [← pow_succ]
      rw [hsplit]; nlinarith only [hle1, h19, hlogP_pos]
    exact le_trans h1 h2
  have hprod_main : |primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M 1 p) - mainReal| ≤
      242 / log P ^ ((1 : ℝ) / 1000) := by
    rw [hsum_split] at hprod
    have hC : ‖((primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M 1 p) - mainReal : ℝ) : ℂ)‖ ≤
        120 / Real.sqrt N₀ + 1 / log P ^ ((1 : ℝ) / 1000) + 1 / log P ^ ((1 : ℝ) / 1000) := by
      have heq : ((primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M 1 p) - mainReal : ℝ) : ℂ) =
          ((primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M 1 p) : ℂ) -
            ((∑ p ∈ resPairs, term p) + (∑ p ∈ nonResPairs, term p))) +
          ((∑ p ∈ resPairs, term p) - (mainReal : ℂ)) +
          (∑ p ∈ nonResPairs, term p) := by push_cast; ring
      rw [heq]
      have htri : ‖((primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M 1 p) : ℂ) -
            ((∑ p ∈ resPairs, term p) + (∑ p ∈ nonResPairs, term p))) +
          ((∑ p ∈ resPairs, term p) - (mainReal : ℂ)) +
          (∑ p ∈ nonResPairs, term p)‖ ≤
          ‖(primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M 1 p) : ℂ) -
            ((∑ p ∈ resPairs, term p) + (∑ p ∈ nonResPairs, term p))‖ +
          ‖(∑ p ∈ resPairs, term p) - (mainReal : ℂ)‖ +
          ‖∑ p ∈ nonResPairs, term p‖ :=
        le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
      linarith only [htri, hprod, hres_approx, hnonres_bd]
    rw [Complex.norm_real, Real.norm_eq_abs] at hC
    have hsum : 240 / log P ^ ((1 : ℝ) / 1000) + 1 / log P ^ ((1 : ℝ) / 1000) +
        1 / log P ^ ((1 : ℝ) / 1000) = 242 / log P ^ ((1 : ℝ) / 1000) := by ring
    linarith only [hC, h120, hsum]
  have hfinal_tri : |primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M 1 p) -
        primeAvg P (sawtoothAt N 1) * primeAvg P (sawtoothAt M 1) -
        1 / (12 * (a : ℝ) * (b : ℝ))| ≤
      |primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M 1 p) - mainReal| +
      |mainReal - 1 / (12 * (a : ℝ) * (b : ℝ))| +
      |primeAvg P (sawtoothAt N 1) * primeAvg P (sawtoothAt M 1)| := by
    have heq : primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M 1 p) -
          primeAvg P (sawtoothAt N 1) * primeAvg P (sawtoothAt M 1) -
          1 / (12 * (a : ℝ) * (b : ℝ)) =
        (primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M 1 p) - mainReal) +
        (mainReal - 1 / (12 * (a : ℝ) * (b : ℝ))) -
        primeAvg P (sawtoothAt N 1) * primeAvg P (sawtoothAt M 1) := by ring
    rw [heq]
    have h1 := abs_sub ((primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M 1 p) - mainReal) +
        (mainReal - 1 / (12 * (a : ℝ) * (b : ℝ))))
        (primeAvg P (sawtoothAt N 1) * primeAvg P (sawtoothAt M 1))
    have h2 := abs_add_le (primeAvg P (fun p => sawtoothAt N 1 p * sawtoothAt M 1 p) - mainReal)
        (mainReal - 1 / (12 * (a : ℝ) * (b : ℝ)))
    linarith only [h1, h2]
  have hcomb : 242 / log P ^ ((1 : ℝ) / 1000) + 1 / log P ^ ((1 : ℝ) / 1000) +
      1 / log P ^ ((1 : ℝ) / 1000) ≤ 250 / log P ^ ((1 : ℝ) / 1000) := by
    have : 242 / log P ^ ((1 : ℝ) / 1000) + 1 / log P ^ ((1 : ℝ) / 1000) +
        1 / log P ^ ((1 : ℝ) / 1000) = 244 / log P ^ ((1 : ℝ) / 1000) := by ring
    rw [this]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  linarith only [hfinal_tri, hprod_main, hbasel, hmeans, hcomb]

end SingmastersConjecture.Distance

