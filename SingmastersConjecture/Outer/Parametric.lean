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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import SingmastersConjecture.Outer.Basic
public import SingmastersConjecture.Equidistribution.Fourier2D

/-! # Parameterized Interior Framework for Singmaster's Conjecture (H4) -/

@[expose] public section

open Real Filter MeasureTheory intervalIntegral
open scoped BigOperators

namespace SingmastersConjecture

/-- Parameterized Vinogradov exponential-sum hypothesis with ratio exponent `γ`. -/
def VinogradovExpSumParam (γ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (X F α a b : ℝ) (f : ℝ → ℝ),
    2 ≤ X → X ^ (4 : ℕ) ≤ F → 1 ≤ α → X ≤ a → a ≤ b → b ≤ 2 * X →
    (∀ r : ℕ, 1 ≤ r → r ≤ 10 * ⌈log F / log X⌉₊ + 1 → ∀ t ∈ Set.Icc a b,
      α ^ (-(r ^ 3 : ℤ)) * F ≤ (t ^ r / (r.factorial : ℝ)) * |iteratedDeriv r f t| ∧
      (t ^ r / (r.factorial : ℝ)) * |iteratedDeriv r f t| ≤ α ^ (r ^ 3 : ℕ) * F) →
    ContDiffOn ℝ (10 * ⌈log F / log X⌉₊ + 1) f (Set.Icc a b) →
    log α * (log F) ^ 2 / (log X) ^ (2 * γ) < (10 : ℝ) ^ (-3 : ℤ) →
    ‖∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, eChar (f n)‖ ≤
      C * α * X * exp (- (2 : ℝ) ^ (-18 : ℤ) * (log X) ^ (2 * γ) / (log F) ^ 2)
/-- Parameterized Proposition 1.12(i): prime exponential-sum equidistribution at exponent `γ`. -/
def Proposition1_12_i_param (γ : ℝ) : Prop :=
  ∀ (ε A K : ℝ), 0 < ε → 0 < A → 0 < K → ∃ C : ℝ, 0 < C ∧
    ∀ (P a b N M : ℝ) (j : ℕ), 2 ≤ P → P ≤ a → a ≤ b → b ≤ 2 * P → 1 ≤ j →
      |N| ≤ K * exp (log P ^ (γ - ε)) → |M| ≤ K * exp (log P ^ (γ - ε)) →
      ‖(∑ p ∈ (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter Nat.Prime, eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)) -
        ∫ t in a..b, eChar (N / t + M / t ^ j) / (log t : ℂ)‖ ≤ C * P / (log P) ^ A
/-- Parameterized Proposition 1.12(ii): smooth `ℤ²`-periodic equidistribution at exponent `γ`. -/
def Proposition1_12_ii_param (γ : ℝ) : Prop :=
  ∀ (ε A K : ℝ), 0 < ε → 0 < A → 0 < K → ∃ C : ℝ, 0 < C ∧
    ∀ (P a b N M B : ℝ) (j : ℕ) (W : ℝ → ℝ → ℂ),
      2 ≤ P → P ≤ a → a ≤ b → b ≤ 2 * P → 1 ≤ j →
      |N| ≤ K * exp (log P ^ (γ - ε)) → |M| ≤ K * exp (log P ^ (γ - ε)) → SmoothPeriodic2D W B →
      ‖(∑ p ∈ (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter Nat.Prime, W (N / (p : ℝ)) (M / (p : ℝ) ^ j)) -
        ∫ t in a..b, W (N / t) (M / t ^ j) / (log t : ℂ)‖ ≤ C * B * P / (log P) ^ A
/-- Parameterized Proposition 1.9: left-half solution distance bound at exponent `β`. -/
def Proposition1_9_param (β : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (t n m n' m' : ℕ),
    2 ≤ t → n.choose m = t → n'.choose m' = t → 1 ≤ m → 2 * m ≤ n → 1 ≤ m' → 2 * m' ≤ n' →
    (|(m' : ℝ) - m| ≤ C * exp (log ((n + n' : ℕ) : ℝ) ^ (β + ε))) ∧
    (exp (log ((n + n' : ℕ) : ℝ) ^ (β + ε)) ≤ (m : ℝ) →
     exp (log ((n + n' : ℕ) : ℝ) ^ (β + ε)) ≤ (m' : ℝ) →
     |(n' : ℝ) - n| ≤ C * exp (log ((n + n' : ℕ) : ℝ) ^ (β + ε)))
/-- Parameterized Proposition 1.10 (ratio bound) at threshold `exp((log n)^(β + ε))`. -/
def Proposition1_10_ratio_param (β : ℝ) : Prop :=
  ∀ (ε ε' ε'' C₁ : ℝ), 0 < ε → ε < 1 → 0 < ε' → ε' < ε'' → ε'' < 1 → 0 < C₁ →
    ∃ t₁ : ℕ, ∀ (t n m n' m' : ℕ), t₁ ≤ t → n.choose m = t → n'.choose m' = t →
      exp (log n ^ (β + ε)) ≤ (m : ℝ) → 2 * m ≤ n → exp (log n' ^ (β + ε)) ≤ (m' : ℝ) →
      2 * m' ≤ n' → m' < m → n < n' → (n' : ℝ) - n ≤ exp (C₁ * (log (log t)) ^ (1 - ε'')) →
      (n : ℝ) / exp (log n ^ (1 - ε')) < (m : ℝ)
/-- Parameterized Proposition 1.10 (Kane-type local estimate) at exponent `β`. -/
def Proposition1_10_param (β : ℝ) : Prop :=
  ∀ (ε ε' C₁ : ℝ), 0 < ε → ε < 1 → 0 < ε' → ε' < 1 → 0 < C₁ →
    ∃ t₁ : ℕ, ∀ (t n m : ℕ), t₁ ≤ t → n.choose m = t → exp (log n ^ (β + ε)) ≤ (m : ℝ) →
      2 * m ≤ n → {p : ℕ × ℕ | p.1.choose p.2 = t ∧ p.2 < m ∧ n < p.1 ∧ 2 * p.2 ≤ p.1 ∧
        ((m : ℝ) - p.2) + ((p.1 : ℝ) - n) ≤ exp (C₁ * (log (log t)) ^ (1 - ε'))}.ncard ≤ 1
/-- Parameterized `MRSTT` (left-half interior bound `≤ 2`) at exponent `β`. -/
def MRSTT_param (β : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ t₁ : ℕ, ∀ t : ℕ, t₁ ≤ t →
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧ exp (log p.1 ^ (β + ε)) ≤ p.2 ∧ 2 * p.2 ≤ p.1}.ncard ≤ 2
/-- Parameterized `Theorem1_3_interior` (full-interior bound `≤ 4`) at exponent `β`. -/
def Theorem1_3_interior_param (β : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ t₁ : ℕ, ∀ t : ℕ, t₁ ≤ t →
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧ exp (log p.1 ^ (β + ε)) ≤ p.2 ∧
      (p.2 : ℝ) ≤ (p.1 : ℝ) - exp (log p.1 ^ (β + ε))}.ncard ≤ 4
/-- Parameterized `Theorem1_3_smaller` (smaller-interior bound `≤ 1`) at exponent `β`. -/
def Theorem1_3_smaller_param (β : ℝ) : Prop :=
  ∀ ε ε' : ℝ, 0 < ε → ε < 1 → 0 < ε' → ε' < ε / (β + ε) → ∃ t₁ : ℕ, ∀ t : ℕ, t₁ ≤ t →
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧ exp (log p.1 ^ (β + ε)) ≤ p.2 ∧
      (p.2 : ℝ) ≤ (p.1 : ℝ) / exp (log p.1 ^ (1 - ε'))}.ncard ≤ 1
/-- Polylogarithmic interior bound `MRSTT_polylog A` for `(log n)^A ≤ m ≤ n / 2`. -/
def MRSTT_polylog (A : ℝ) : Prop :=
  ∃ t₁ : ℕ, ∀ t : ℕ, t₁ ≤ t →
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧ (log (p.1 : ℝ)) ^ A ≤ (p.2 : ℝ) ∧ 2 * p.2 ≤ p.1}.ncard ≤ 2
/-- Parameterized outer left-half solution set at sub-exponential threshold `β + ε`. -/
def outerLeftSetParam (β ε : ℝ) (t : ℕ) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ | p.1.choose p.2 = t ∧ 2 ≤ p.2 ∧
    (p.2 : ℝ) < exp (log (p.1 : ℝ) ^ (β + ε)) ∧ 2 * p.2 ≤ p.1}
/-- Polylogarithmic outer left-half solution set `2 ≤ m < (log n)^A`. -/
def outerLeftSetPolylog (A : ℝ) (t : ℕ) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ | p.1.choose p.2 = t ∧ 2 ≤ p.2 ∧ (p.2 : ℝ) < (log (p.1 : ℝ)) ^ A ∧ 2 * p.2 ≤ p.1}

private lemma log_rpow_two_mul_three_halves {X : ℝ} :
    (log X) ^ (2 * ((3 : ℝ) / 2)) = (log X) ^ (3 : ℕ) := by
  rw [show (2 : ℝ) * ((3 : ℝ) / 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
/-- Exact recovery of `VinogradovExpSum` from `VinogradovExpSumParam (3 / 2)`. -/
theorem vinogradovExpSumParam_three_halves_iff :
    VinogradovExpSumParam ((3 : ℝ) / 2) ↔ VinogradovExpSum := by
  unfold VinogradovExpSumParam VinogradovExpSum; simp_rw [log_rpow_two_mul_three_halves]
/-- Exact recovery of `Proposition1_12_i` from `Proposition1_12_i_param (3 / 2)`. -/
theorem proposition1_12_i_param_three_halves_iff :
    Proposition1_12_i_param ((3 : ℝ) / 2) ↔ Proposition1_12_i := Iff.rfl
/-- Exact recovery of `Proposition1_12_ii` from `Proposition1_12_ii_param (3 / 2)`. -/
theorem proposition1_12_ii_param_three_halves_iff :
    Proposition1_12_ii_param ((3 : ℝ) / 2) ↔ Proposition1_12_ii := Iff.rfl
/-- Exact recovery of `Proposition1_9` from `Proposition1_9_param (2 / 3)`. -/
theorem proposition1_9_param_two_thirds_iff :
    Proposition1_9_param ((2 : ℝ) / 3) ↔ Proposition1_9 := Iff.rfl
/-- Exact recovery of `Proposition1_10_ratio` from `Proposition1_10_ratio_param (2 / 3)`. -/
theorem proposition1_10_ratio_param_two_thirds_iff :
    Proposition1_10_ratio_param ((2 : ℝ) / 3) ↔ Proposition1_10_ratio := Iff.rfl
/-- Exact recovery of `Proposition1_10` from `Proposition1_10_param (2 / 3)`. -/
theorem proposition1_10_param_two_thirds_iff :
    Proposition1_10_param ((2 : ℝ) / 3) ↔ Proposition1_10 := Iff.rfl
/-- Exact recovery of `MRSTT` from `MRSTT_param (2 / 3)`. -/
theorem mrstt_param_two_thirds_iff : MRSTT_param ((2 : ℝ) / 3) ↔ MRSTT := Iff.rfl
/-- Exact recovery of `Theorem1_3_interior` from `Theorem1_3_interior_param (2 / 3)`. -/
theorem theorem1_3_interior_param_two_thirds_iff :
    Theorem1_3_interior_param ((2 : ℝ) / 3) ↔ Theorem1_3_interior := Iff.rfl
/-- Exact recovery of `Theorem1_3_smaller` from `Theorem1_3_smaller_param (2 / 3)`. -/
theorem theorem1_3_smaller_param_two_thirds_iff :
    Theorem1_3_smaller_param ((2 : ℝ) / 3) ↔ Theorem1_3_smaller := Iff.rfl
/-- Unconditional baseline instantiation of `VinogradovExpSumParam (3 / 2)`. -/
theorem vinogradovExpSumParam_three_halves : VinogradovExpSumParam ((3 : ℝ) / 2) :=
  vinogradovExpSumParam_three_halves_iff.mpr Prerequisites.vinogradov_exp_sum
/-- Unconditional baseline instantiation of `MRSTT_param (2 / 3)`. -/
theorem mrstt_param_two_thirds : MRSTT_param ((2 : ℝ) / 3) :=
  mrstt_param_two_thirds_iff.mpr mrstt_base

private lemma card_Icc_cast_le {u v : ℕ} {X : ℝ} (hX : 0 ≤ X) (h : (v : ℝ) - u + 1 ≤ X) :
    ((Finset.Icc u v).card : ℝ) ≤ X := by
  by_cases huv : u ≤ v
  · rw [Nat.card_Icc, show v + 1 - u = v - u + 1 by omega, Nat.cast_add, Nat.cast_sub huv,
      Nat.cast_one]; exact h
  · simp [Finset.Icc_eq_empty huv, hX]

/-- Parameterized Proposition 1.12(ii) deduced from Proposition 1.12(i) for `γ > 1`. -/
theorem proposition1_12_ii_param_of_i (γ : ℝ) (hγ : 1 < γ)
    (h1 : Proposition1_12_i_param γ) : Proposition1_12_ii_param γ := by
  intro ε A K hε hA hK
  set ε' : ℝ := min ε ((γ - 1) / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by linarith)
  obtain ⟨C₁, hC₁_pos, hprop1⟩ := h1 (ε' / 2) A K (by positivity) hA hK
  obtain ⟨P₁, _, hP₁⟩ := Equidistribution.exists_log_pow_le_exp_rpow (C := 1) (p := 2 * A)
    (q := γ - ε' / 2) (c := 1 / 2) (by linarith [min_le_right ε ((γ - 1) / 2)]) (by norm_num)
  have hlog2_pos : 0 < log 2 := log_pos one_lt_two
  set U₀ : ℝ := max (2 ^ (2 / ε')) 3; set P₀ : ℝ := max P₁ (exp U₀)
  set C_small : ℝ := (3 + 1 / log 2) * (log P₀) ^ A; set C : ℝ := max (25 * C₁ + 150) C_small
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun P a b N M B j W hP2 hPa hab hb2P hj hN hM hW => ?_⟩
  have hB : 0 ≤ B := hW.nonneg_B; have hP_pos : 0 < P := by linarith
  have hlogP_pos : 0 < log P := log_pos (by linarith)
  have hW_bd : ∀ x y, ‖W x y‖ ≤ B := fun x y => by simpa using hW.bound_x 0 (by norm_num) x y
  set primes := (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter Nat.Prime
  have hprimes_card : (primes.card : ℝ) ≤ 3 * P :=
    (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans <| card_Icc_cast_le (by positivity) <| by
      linarith [Nat.floor_le (by linarith : 0 ≤ b), Nat.le_ceil a]
  have sum_bd {g : ℕ → ℂ} {K₀ : ℝ} (hK₀ : 0 ≤ K₀) (hg : ∀ p ∈ primes, ‖g p‖ ≤ K₀) :
      ‖∑ p ∈ primes, g p‖ ≤ 3 * P * K₀ :=
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum hg).trans <| by
      simp only [Finset.sum_const, nsmul_eq_mul]; nlinarith
  have int_bd {f : ℝ → ℂ} (K₀ : ℝ) (hK₀ : 0 ≤ K₀) (hf : ∀ t ∈ Set.Ioc a b, ‖f t‖ ≤ K₀) :
      ‖∫ t in a..b, f t‖ ≤ K₀ * P :=
    (norm_integral_le_of_norm_le_const (C := K₀) fun t ht =>
      hf t (Set.uIoc_of_le hab ▸ ht)).trans <| by
        rw [abs_of_nonneg (sub_nonneg.mpr hab)]; nlinarith
  let S_W := ∑ p ∈ primes, W (N / (p : ℝ)) (M / (p : ℝ) ^ j)
  let I_W := ∫ t in a..b, W (N / t) (M / t ^ j) / (log t : ℂ)
  by_cases hP_small : P < P₀
  · have hsum_bd : ‖S_W‖ ≤ 3 * P * B := sum_bd hB fun _ _ => hW_bd _ _
    have hint_bd : ‖I_W‖ ≤ B / log 2 * P := int_bd (B / log 2) (div_nonneg hB hlog2_pos.le)
      fun t ht => by
        have hlt := log_le_log two_pos (by linarith [ht.1] : 2 ≤ t)
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hlog2_pos.le.trans hlt)]
        exact div_le_div₀ hB (hW_bd _ _) hlog2_pos hlt
    calc ‖S_W - I_W‖ ≤ (3 + 1 / log 2) * B * P := by
          linarith [norm_sub_le S_W I_W,
            show 3 * P * B + B / log 2 * P = (3 + 1 / log 2) * B * P by ring]
      _ ≤ (3 + 1 / log 2) * B * P * ((log P₀) ^ A / (log P) ^ A) :=
        le_mul_of_one_le_right (by positivity) <| (one_le_div (rpow_pos_of_pos hlogP_pos A)).mpr <|
          rpow_le_rpow hlogP_pos.le (log_le_log hP_pos hP_small.le) hA.le
      _ = C_small * B * P / (log P) ^ A := by simp only [C_small]; ring
      _ ≤ C * B * P / (log P) ^ A := by gcongr; exact le_max_right _ _
  push Not at hP_small
  have hlogP_geU : U₀ ≤ log P := by
    simpa [log_exp] using log_le_log (exp_pos U₀) ((le_max_right _ _).trans hP_small)
  have hlogP_ge3 : 3 ≤ log P := (le_max_right _ _).trans hlogP_geU
  set L : ℕ := ⌊(log P) ^ (2 * A)⌋₊
  have hL1 : 1 ≤ L := Nat.le_floor <| by exact_mod_cast one_le_rpow (by linarith) (by positivity)
  have hL_le : (L : ℝ) ≤ (log P) ^ (2 * A) := Nat.floor_le (by positivity)
  have hL_ge : (log P) ^ (2 * A) / 2 ≤ L := by
    linarith [Nat.lt_floor_add_one ((log P) ^ (2 * A)), show (1 : ℝ) ≤ L by exact_mod_cast hL1]
  set S_L : Finset (ℤ × ℤ) := Finset.Icc (-(L : ℤ)) L ×ˢ Finset.Icc (-(L : ℤ)) L
  let W_L : ℝ → ℝ → ℂ := fun x y =>
    ∑ nm ∈ S_L, Equidistribution.fourierCoeff2D W nm * eChar ((nm.1 : ℝ) * x + (nm.2 : ℝ) * y)
  let S_WL := ∑ p ∈ primes, W_L (N / (p : ℝ)) (M / (p : ℝ) ^ j)
  let I_WL := ∫ t in a..b, W_L (N / t) (M / t ^ j) / (log t : ℂ)
  have htrunc : ∀ x y, ‖W x y - W_L x y‖ ≤ 24 * B / (log P) ^ A := fun x y =>
    (Equidistribution.norm_sub_fourierTrunc2D_le hW hL1 x y).trans <|
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hL_ge).trans <|
        (show 12 * B / ((log P) ^ (2 * A) / 2) = 24 * B / (log P) ^ (2 * A) by ring).le.trans <|
          div_le_div_of_nonneg_left (by positivity) (rpow_pos_of_pos hlogP_pos A)
            (rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hc1 : ∀ c : ℝ, ContinuousOn (fun t => c / t) (Set.Icc a b) :=
    fun _ => continuousOn_const.div continuousOn_id fun _ ht => by linarith [ht.1]
  have hc2 : ∀ c : ℝ, ContinuousOn (fun t => c / t ^ j) (Set.Icc a b) := fun _ =>
    continuousOn_const.div (continuousOn_id.pow j) fun _ ht => pow_ne_zero j (by linarith [ht.1])
  have hcont_log : ContinuousOn (fun t : ℝ => (log t : ℂ)) (Set.Icc a b) :=
    Complex.continuous_ofReal.comp_continuousOn
      (Real.continuousOn_log.mono fun _ ht => by simp; linarith [ht.1])
  have hlog_ne : ∀ t ∈ Set.Icc a b, (log t : ℂ) ≠ 0 :=
    fun _ ht => Complex.ofReal_ne_zero.mpr (log_pos (by linarith [ht.1])).ne'
  have hint_W : IntervalIntegrable (fun t => W (N / t) (M / t ^ j) / (log t : ℂ)) volume a b :=
    ((hW.continuous_W.comp_continuousOn ((hc1 N).prodMk (hc2 M))).div
      hcont_log hlog_ne).intervalIntegrable_of_Icc hab
  have hcont_term (nm : ℤ × ℤ) : ContinuousOn (fun t =>
      eChar (((nm.1 : ℝ) * N) / t + ((nm.2 : ℝ) * M) / t ^ j) / (log t : ℂ)) (Set.Icc a b) :=
    (Equidistribution.continuous_eChar.comp_continuousOn ((hc1 _).add (hc2 _))).div
      hcont_log hlog_ne
  have hWL_div : (fun t => W_L (N / t) (M / t ^ j) / (log t : ℂ)) = fun t =>
      ∑ nm ∈ S_L, Equidistribution.fourierCoeff2D W nm *
        (eChar (((nm.1 : ℝ) * N) / t + ((nm.2 : ℝ) * M) / t ^ j) / (log t : ℂ)) := by
    ext t; simp only [W_L, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by rw [mul_div_assoc]; congr 3; ring
  have hint_WL : IntervalIntegrable (fun t => W_L (N / t) (M / t ^ j) / (log t : ℂ)) volume a b :=
    hWL_div ▸ (continuousOn_finsetSum S_L fun nm _ =>
      continuousOn_const.mul (hcont_term nm)).intervalIntegrable_of_Icc hab
  have herr_sum : ‖S_W - S_WL‖ ≤ 72 * B * P / (log P) ^ A := by
    dsimp only [S_W, S_WL]; rw [← Finset.sum_sub_distrib]
    exact (sum_bd (by positivity) fun _ _ => htrunc _ _).trans_eq (by ring)
  have herr_int : ‖I_W - I_WL‖ ≤ 24 * B * P / (log P) ^ A := by
    dsimp only [I_W, I_WL]; rw [← intervalIntegral.integral_sub hint_W hint_WL]
    refine (int_bd (24 * B / (log P) ^ A) (by positivity) fun t ht => ?_).trans_eq (by ring)
    have hlt : 1 ≤ log t := by linarith [log_le_log hP_pos (hPa.trans ht.1.le)]
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact (div_le_self (norm_nonneg _) hlt).trans (htrunc _ _)
  have hfreq {n : ℤ} {X : ℝ} (hn : n ∈ Finset.Icc (-(L : ℤ)) L)
      (hX : |X| ≤ K * exp ((log P) ^ (γ - ε))) :
      |(n : ℝ) * X| ≤ K * exp ((log P) ^ (γ - ε' / 2)) := by
    have hn_le : |(n : ℝ)| ≤ exp ((1 / 2) * (log P) ^ (γ - ε' / 2)) :=
      ((abs_le.mpr ⟨by exact_mod_cast (Finset.mem_Icc.mp hn).1,
        by exact_mod_cast (Finset.mem_Icc.mp hn).2⟩).trans hL_le).trans
        (by simpa using hP₁ P ((le_max_left _ _).trans hP_small))
    have h2_le : (2 : ℝ) ≤ (log P) ^ (ε' / 2) := by
      refine le_trans ?_ (rpow_le_rpow (by positivity) ((le_max_left _ _).trans hlogP_geU)
        (by positivity))
      rw [← rpow_mul zero_le_two, show (2 / ε') * (ε' / 2) = 1 by field_simp [hε'_pos.ne'],
        rpow_one]
    have hratio : 2 * (log P) ^ (γ - ε') ≤ (log P) ^ (γ - ε' / 2) :=
      (mul_le_mul_of_nonneg_right h2_le (by positivity)).trans_eq <| by
        rw [← rpow_add hlogP_pos]; congr 1; ring
    have hexp_le : exp ((log P) ^ (γ - ε)) ≤ exp ((log P) ^ (γ - ε')) :=
      exp_le_exp.mpr (rpow_le_rpow_of_exponent_le (by linarith)
        (by linarith [min_le_left ε ((γ - 1) / 2)]))
    rw [abs_mul]
    calc |(n : ℝ)| * |X|
        ≤ exp ((1 / 2) * (log P) ^ (γ - ε' / 2)) * (K * exp ((log P) ^ (γ - ε'))) :=
          mul_le_mul hn_le (hX.trans (mul_le_mul_of_nonneg_left hexp_le hK.le))
            (abs_nonneg _) (by positivity)
      _ = K * exp ((log P) ^ (γ - ε') + (1 / 2) * (log P) ^ (γ - ε' / 2)) := by rw [exp_add]; ring
      _ ≤ K * exp ((log P) ^ (γ - ε' / 2)) := by gcongr; linarith
  have hmain_WL : ‖S_WL - I_WL‖ ≤ 25 * C₁ * B * P / (log P) ^ A := by
    have hsum_swap : S_WL = ∑ nm ∈ S_L, Equidistribution.fourierCoeff2D W nm *
        ∑ p ∈ primes, eChar (((nm.1 : ℝ) * N) / (p : ℝ) + ((nm.2 : ℝ) * M) / (p : ℝ) ^ j) := by
      dsimp only [S_WL, W_L]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by congr 2; ring
    have hint_swap : I_WL = ∑ nm ∈ S_L, Equidistribution.fourierCoeff2D W nm *
        ∫ t in a..b, eChar (((nm.1 : ℝ) * N) / t + ((nm.2 : ℝ) * M) / t ^ j) / (log t : ℂ) := by
      dsimp only [I_WL]; rw [hWL_div, intervalIntegral.integral_finsetSum
        fun nm _ => ((hcont_term nm).intervalIntegrable_of_Icc hab).const_mul _]
      exact Finset.sum_congr rfl fun _ _ => intervalIntegral.integral_const_mul _ _
    calc ‖S_WL - I_WL‖
        ≤ ∑ nm ∈ S_L, ‖Equidistribution.fourierCoeff2D W nm‖ * (C₁ * P / (log P) ^ A) := by
          rw [hsum_swap, hint_swap, ← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun nm hnm => ?_)
          rw [← mul_sub, norm_mul]
          exact mul_le_mul_of_nonneg_left (hprop1 P a b ((nm.1 : ℝ) * N) ((nm.2 : ℝ) * M) j
            hP2 hPa hab hb2P hj (hfreq (Finset.mem_product.mp hnm).1 hN)
            (hfreq (Finset.mem_product.mp hnm).2 hM)) (norm_nonneg _)
      _ ≤ 25 * C₁ * B * P / (log P) ^ A := by
          rw [← Finset.sum_mul]
          exact (mul_le_mul_of_nonneg_right ((Equidistribution.summable_fourierCoeff2D hW).2.1 S_L)
            (by positivity)).trans_eq (by ring)
  calc ‖S_W - I_W‖ = ‖(S_W - S_WL) + (S_WL - I_WL) - (I_W - I_WL)‖ := by congr 1; ring
    _ ≤ ‖S_W - S_WL‖ + ‖S_WL - I_WL‖ + ‖I_W - I_WL‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (25 * C₁ + 96) * B * P / (log P) ^ A := by
        linarith [herr_sum, herr_int, hmain_WL, show 72 * B * P / (log P) ^ A +
          25 * C₁ * B * P / (log P) ^ A + 24 * B * P / (log P) ^ A =
          (25 * C₁ + 96) * B * P / (log P) ^ A by ring]
    _ ≤ C * B * P / (log P) ^ A := by gcongr; linarith [le_max_left (25 * C₁ + 150) C_small]

/-- Resonant set `{u ∈ [W, 2W] | ∃ j ≥ 1, |j * u - y| < δ}` in continuous log-scale `[W, 2W]`. -/
def continuousBadScaleSet (W δ y : ℝ) : Set ℝ :=
  {u ∈ Set.Icc W (2 * W) | ∃ j : ℕ, 1 ≤ j ∧ |(j : ℝ) * u - y| < δ}
/-- Dyadic active-`j` measure bound `volume (continuousBadScaleSet W δ y) ≤ 10 * δ`. -/
theorem volume_continuousBadScaleSet_le {W δ y : ℝ}
    (hW : 0 < W) (hδ0 : 0 < δ) (hδW : δ ≤ W / 4) (hy : 0 ≤ y) :
    volume (continuousBadScaleSet W δ y) ≤ ENNReal.ofReal (10 * δ) := by
  have hsub_band (j : ℕ) (hj : 1 ≤ j) {u : ℝ} (hu : |(j : ℝ) * u - y| < δ) :
      u ∈ Set.Ioo ((y - δ) / (j : ℝ)) ((y + δ) / (j : ℝ)) := by
    have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
    exact ⟨(div_lt_iff₀ hjpos).mpr (by linarith [(abs_lt.mp hu).1]),
      (lt_div_iff₀ hjpos).mpr (by linarith [(abs_lt.mp hu).2])⟩
  by_cases hyW : y < W
  · have hsub1 : continuousBadScaleSet W δ y ⊆ Set.Ioo (y - δ) (y + δ) := by
      rintro u ⟨⟨huW, _⟩, j, hj1, hju⟩
      have hj1' : j = 1 := by
        by_contra hne
        nlinarith [(abs_lt.mp hju).2, show (2 : ℝ) ≤ j by exact_mod_cast (show 2 ≤ j by omega)]
      simpa [hj1'] using hsub_band j hj1 hju
    refine (measure_mono hsub1).trans ?_
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_le_ofReal (by linarith)
  push Not at hyW
  set r : ℝ := y / W; have hr1 : 1 ≤ r := (one_le_div hW).mpr hyW
  have hrW : r * W = y := div_mul_cancel₀ y hW.ne'; set a : ℕ := ⌊r / 2 - 1 / 8⌋₊ + 1
  have ha_gt : r / 2 - 1 / 8 < a := by simpa [a] using Nat.lt_floor_add_one (r / 2 - 1 / 8)
  set J : Finset ℕ := Finset.Icc a ⌊r + 1 / 4⌋₊
  have hsubU : continuousBadScaleSet W δ y ⊆
      ⋃ j ∈ J, Set.Ioo ((y - δ) / (j : ℝ)) ((y + δ) / (j : ℝ)) := by
    rintro u ⟨⟨huW, hu2W⟩, j, hj1, hju⟩
    have hj_gt : r / 2 - 1 / 8 < (j : ℝ) := lt_of_mul_lt_mul_right
      (by nlinarith [(abs_lt.mp hju).1, Nat.cast_nonneg (α := ℝ) j] :
        (r / 2 - 1 / 8) * (2 * W) < (j : ℝ) * (2 * W)) (by positivity)
    have hj_lt : (j : ℝ) < r + 1 / 4 := lt_of_mul_lt_mul_right
      (by nlinarith [(abs_lt.mp hju).2, Nat.cast_nonneg (α := ℝ) j] :
        (j : ℝ) * W < (r + 1 / 4) * W) hW.le
    have hlt_nat : ⌊r / 2 - 1 / 8⌋₊ < j := by
      exact_mod_cast (Nat.floor_le (by linarith : 0 ≤ r / 2 - 1 / 8)).trans_lt hj_gt
    exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hj_lt.le⟩)
      (hsub_band j hj1 hju)
  have hJ_card : (J.card : ℝ) ≤ (15 / 8 : ℝ) * r := card_Icc_cast_le (by positivity) <| by
    linarith [Nat.floor_le (add_nonneg (div_nonneg hy hW.le) (by norm_num) : 0 ≤ r + 1 / 4)]
  have hterm : ∀ j ∈ J, volume (Set.Ioo ((y - δ) / (j : ℝ)) ((y + δ) / (j : ℝ))) ≤
      ENNReal.ofReal (2 * δ / ((3 / 8 : ℝ) * r)) := fun j hj => by
    have hjge : (3 / 8 : ℝ) * r ≤ j := by
      linarith [show (a : ℝ) ≤ j by exact_mod_cast (Finset.mem_Icc.mp hj).1]
    have hjpos : (0 : ℝ) < j := by linarith
    rw [Real.volume_Ioo, show (y + δ) / (j : ℝ) - (y - δ) / j = 2 * δ / j by
      field_simp [hjpos.ne']; ring]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity) (by positivity) hjge)
  refine (measure_mono hsubU).trans <| (measure_biUnion_finset_le J _).trans <|
    (Finset.sum_le_sum hterm).trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal <| (mul_le_mul_of_nonneg_right hJ_card (by positivity)).trans_eq
    (by field_simp [show r ≠ 0 by linarith]; ring)

/-- Continuous-scale selection theorem avoiding all resonances `|j * u - y| < δ` on `[W, 2W]`. -/
theorem exists_good_continuous_scale {W δ : ℝ} (Y : Finset ℝ) (hW : 0 < W) (hδ0 : 0 < δ)
    (hδW : δ ≤ W / 4) (hYnn : ∀ y ∈ Y, 0 ≤ y) (hsmall : (Y.card : ℝ) * (10 * δ) < W) :
    ∃ u ∈ Set.Icc W (2 * W), ∀ y ∈ Y, ∀ j : ℕ, 1 ≤ j → δ ≤ |(j : ℝ) * u - y| := by
  set B : Set ℝ := ⋃ y ∈ Y, continuousBadScaleSet W δ y
  have hlt : volume B < volume (Set.Icc W (2 * W)) := by
    refine lt_of_le_of_lt (b := ENNReal.ofReal ((Y.card : ℝ) * (10 * δ)))
      ((measure_biUnion_finset_le Y _).trans ?_) ?_
    · refine (Finset.sum_le_sum fun y hy =>
        volume_continuousBadScaleSet_le hW hδ0 hδW (hYnn y hy)).trans_eq ?_
      simp [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    · rw [Real.volume_Icc, show 2 * W - W = W by ring]
      exact (ENNReal.ofReal_lt_ofReal_iff hW).mpr hsmall
  obtain ⟨u, huIcc, huNotB⟩ := Set.nonempty_iff_ne_empty.mpr fun h =>
    not_lt_of_ge (measure_mono (Set.sdiff_eq_empty.mp h)) hlt
  exact ⟨u, huIcc, fun y hy j hj =>
    le_of_not_gt fun h => huNotB (Set.mem_biUnion hy ⟨huIcc, j, hj, h⟩)⟩

private lemma exp_le_log_and_le_log_log {L₀ : ℝ} {t : ℕ} (ht : ⌈exp (exp L₀)⌉₊ ≤ t) :
    exp L₀ ≤ log t ∧ L₀ ≤ log (log t) := by
  have h1 : exp (exp L₀) ≤ (t : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr ht)
  have h2 : exp L₀ ≤ log t := by simpa [log_exp] using log_le_log (exp_pos _) h1
  exact ⟨h2, by simpa [log_exp] using log_le_log (exp_pos _) h2⟩
private lemma log_log_le_log_n {L₀ : ℝ} {t n m : ℕ} (ht2 : 2 ≤ t) (ht : exp L₀ ≤ log t)
    (hch : n.choose m = t) : log (log t) ≤ log n :=
  log_le_log (lt_of_lt_of_le (exp_pos _) ht) (log_t_le_n ht2 hch)

/-- Parameterized ratio bound (extending `ratio_bound_of_close_solution` to every `β > 0`). -/
lemma ratio_bound_of_close_solution_param {β ε ε' ε'' C₁ : ℝ} (hβ : 0 < β) (hε : 0 < ε)
    (_hε1 : ε < 1) (hε' : 0 < ε') (hε'ε'' : ε' < ε'') (hε''1 : ε'' < 1) (hC₁ : 0 < C₁) :
    ∃ t₁ : ℕ, ∀ (t n m n' m' : ℕ), t₁ ≤ t → n.choose m = t → n'.choose m' = t →
      exp (log n ^ (β + ε)) ≤ (m : ℝ) → 2 * m ≤ n → m' < m → n < n' →
      (n' : ℝ) - n ≤ exp (C₁ * (log (log t)) ^ (1 - ε'')) →
      (n : ℝ) / exp (log n ^ (1 - ε')) < (m : ℝ) := by
  have h1e''_nn : 0 ≤ 1 - ε'' := (by linarith); have hα_pos : 0 < β + ε := by linarith
  set K : ℝ := log 146 + C₁ + 1
  obtain ⟨X₁, _, hX₁⟩ :=
    mul_rpow_le_rpow_eventually (a := 1 - ε'') (b := 1 - ε') (C := K) (by linarith)
  set L₀ : ℝ := max (max X₁ 2) (log 10 ^ ((β + ε)⁻¹ : ℝ))
  have hL₀_ge2 : 2 ≤ L₀ := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨max 2 ⌈exp (exp L₀)⌉₊, fun t n m n' m' ht hch hch' hm_lo h2m hm'_lt _ hclose => ?_⟩
  have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
  have ht1 : (1 : ℝ) < t := by exact_mod_cast (show 1 < t by omega)
  obtain ⟨hlogt_ge, hllt_ge⟩ := exp_le_log_and_le_log_log ((le_max_right _ _).trans ht)
  have hllt_le := log_log_le_log_n ht2 hlogt_ge hch; have hlogn_ge_L₀ := hllt_ge.trans hllt_le
  have hm_ge10 : (10 : ℝ) ≤ m := by
    have h1 := rpow_le_rpow (by positivity) ((le_max_right _ _).trans hlogn_ge_L₀) hα_pos.le
    rw [← rpow_mul (log_nonneg (by norm_num)), inv_mul_cancel₀ hα_pos.ne', rpow_one] at h1
    exact (exp_log (by norm_num : (0 : ℝ) < 10)).symm.le.trans ((exp_le_exp.mpr h1).trans hm_lo)
  have hm_pos : (0 : ℝ) < m := by linarith
  obtain ⟨hm_ge1, hmn_lt, _⟩ := solution_bounds ht2 hch
  obtain ⟨hm'_ge1, hm'n'_lt, _⟩ := solution_bounds ht2 hch'
  have hn_eq := Analytic.curve_nat_eq ht2 hm_ge1 hmn_lt.le hch
  have hn'_eq := Analytic.curve_nat_eq ht2 hm'_ge1 hm'n'_lt.le hch'
  have h2m_c : 2 * (m : ℝ) ≤ Analytic.curve (t : ℝ) m := by rw [hn_eq]; exact_mod_cast h2m
  have hconv := Analytic.curve_sub_gt_neg_deriv_mul ht1
    (by exact_mod_cast (show 0 < m' by omega) : (0 : ℝ) < m') (by exact_mod_cast hm'_lt) h2m_c
  have hprop1 := (Analytic.prop2_1_deriv1 ht1 hm_ge10 h2m_c).1
  rw [hn_eq, hn'_eq] at hconv; rw [hn_eq] at hprop1
  have hstep1 : -Analytic.curveDeriv (t : ℝ) m ≤ (n' : ℝ) - n := by
    linarith [le_mul_of_one_le_right (neg_nonneg.mpr (Analytic.curveDeriv_nonpos ht1 hm_pos h2m_c))
      (show (1 : ℝ) ≤ (m : ℝ) - m' by linarith [show (m' : ℝ) + 1 ≤ m by exact_mod_cast hm'_lt])]
  have hlogt_div_m : (1 / 2 : ℝ) < log t / m := (lt_div_iff₀ hm_pos).mpr <| by
    nlinarith [(le_div_iff₀ (log_pos one_lt_two)).mp (le_log_div_log_two_of_choose_eq ht2 hch h2m),
      Real.log_two_gt_d9]
  have hratio_sub : (1 / 144 : ℝ) * ((n : ℝ) / m - 2) ≤ (n' : ℝ) - n := by
    have hn2m_nn : 0 ≤ (n : ℝ) - 2 * m := by exact_mod_cast (show 0 ≤ n - 2 * m by omega)
    have h1 : (1 / 144 : ℝ) * ((n : ℝ) / m - 2) ≤
        (1 / 72 : ℝ) * ((n : ℝ) - 2 * m) * (log t / (m : ℝ) ^ 2) := by
      rw [show (1 / 144 : ℝ) * ((n : ℝ) / m - 2) =
          (1 / 72 : ℝ) * (((n : ℝ) - 2 * m) / m) * (1 / 2) by field_simp [hm_pos.ne']; ring,
        show (1 / 72 : ℝ) * ((n : ℝ) - 2 * m) * (log t / (m : ℝ) ^ 2) =
          (1 / 72 : ℝ) * (((n : ℝ) - 2 * m) / m) * (log t / m) by field_simp [hm_pos.ne']]
      gcongr
    linarith
  have hpow_le := rpow_le_rpow (by linarith) hllt_le h1e''_nn
  have hpow_ge1 : (1 : ℝ) ≤ (log n) ^ (1 - ε'') := one_le_rpow (by linarith) h1e''_nn
  have hsum_lt : log 146 + C₁ * (log (log t)) ^ (1 - ε'') < log n ^ (1 - ε') :=
    lt_of_lt_of_le (by dsimp only [K]; nlinarith [log_nonneg (by norm_num : (1 : ℝ) ≤ 146)])
      (hX₁ (log n) ((le_max_left _ _).trans ((le_max_left _ _).trans hlogn_ge_L₀)))
  have hexp_ge1 : (1 : ℝ) ≤ exp (C₁ * (log (log t)) ^ (1 - ε'')) :=
    one_le_exp (mul_nonneg hC₁.le (rpow_nonneg (by linarith) _))
  have hnm_lt : (n : ℝ) / m < exp (log n ^ (1 - ε')) :=
    (by linarith : (n : ℝ) / m ≤ 146 * exp (C₁ * (log (log t)) ^ (1 - ε''))).trans_lt <| by
      rw [← exp_log (by norm_num : (0 : ℝ) < 146), ← exp_add]; exact exp_lt_exp.mpr hsum_lt
  exact (div_lt_iff₀ (exp_pos _)).mpr (by linarith [(div_lt_iff₀ hm_pos).mp hnm_lt])
/-- Unconditional parameterized Proposition 1.10 (ratio bound) for every `β > 0`. -/
theorem proposition1_10_ratio_param (β : ℝ) (hβ : 0 < β) : Proposition1_10_ratio_param β := by
  intro ε ε' ε'' C₁ hε hε1 hε' hε'ε'' hε''1 hC₁
  obtain ⟨t₁, ht₁⟩ := ratio_bound_of_close_solution_param hβ hε hε1 hε' hε'ε'' hε''1 hC₁
  exact ⟨t₁, fun t n m n' m' ht hch hch' hm h2m _ _ hm' hn' hclose =>
    ht₁ t n m n' m' ht hch hch' hm h2m hm' hn' hclose⟩
/-- Unconditional parameterized Proposition 1.10 (Kane-type local estimate) for every `β > 0`. -/
theorem proposition1_10_param (β : ℝ) (hβ : 0 < β) : Proposition1_10_param β := by
  intro ε ε' C₁ hε hε1 hε' hε'1 hC₁
  set ε₀ : ℝ := ε' / 2; have hε₀_pos : 0 < ε₀ := by positivity
  obtain ⟨t₁, ht₁⟩ := ratio_bound_of_close_solution_param hβ hε hε1 hε₀_pos
    (by dsimp [ε₀]; linarith) hε'1 hC₁
  obtain ⟨t₂, ht₂⟩ := corollary2_3 (ε := (2 : ℝ) / 5) (by norm_num) (by norm_num)
  obtain ⟨X₁, _, hX₁⟩ := mul_rpow_le_rpow_eventually (a := 1 - ε₀) (b := 1) (C := 10) (by linarith)
  obtain ⟨X₂, _, hX₂⟩ :=
    mul_rpow_le_rpow_eventually (a := 1 - ε') (b := 1) (C := (250 / 9) * C₁) (by linarith)
  set L₀ : ℝ := max (max X₁ X₂) 2
  refine ⟨max (max 2 ⌈exp (exp L₀)⌉₊) (max t₁ t₂), fun t n m ht hch hm_lo h2m => ?_⟩
  have ht2 : 2 ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  set S : Set (ℕ × ℕ) := {p : ℕ × ℕ | p.1.choose p.2 = t ∧ p.2 < m ∧ n < p.1 ∧ 2 * p.2 ≤ p.1 ∧
    ((m : ℝ) - p.2) + ((p.1 : ℝ) - n) ≤ exp (C₁ * (log (log t)) ^ (1 - ε'))}
  rcases S.eq_empty_or_nonempty with hSempty | ⟨⟨n₀, m₀⟩, hp₀⟩
  · simp [hSempty]
  have hclose₀ : (n₀ : ℝ) - n ≤ exp (C₁ * (log (log t)) ^ (1 - ε')) := by
    linarith [hp₀.2.2.2.2, show (m₀ : ℝ) ≤ m by exact_mod_cast hp₀.2.1.le]
  have hratio := ht₁ t n m n₀ m₀ ((le_max_left _ _).trans ((le_max_right _ _).trans ht))
    hch hp₀.1 hm_lo h2m hp₀.2.1 hp₀.2.2.1 hclose₀
  obtain ⟨hlogt_ge, hllt_ge⟩ := exp_le_log_and_le_log_log
    ((le_max_right _ _).trans ((le_max_left _ _).trans ht))
  have hllt_le := log_log_le_log_n ht2 hlogt_ge hch; have hlogn_ge_L₀ := hllt_ge.trans hllt_le
  have hllt_ge2 : 2 ≤ log (log t) := (le_max_right _ _).trans hllt_ge
  obtain ⟨hm_ge1, hmn_lt, _⟩ := solution_bounds ht2 hch
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hexp_le_n10 : exp (log n ^ (1 - ε₀)) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := by
    rw [rpow_def_of_pos hn_pos, mul_comm]
    have h1 := hX₁ (log n) ((le_max_left _ _).trans ((le_max_left _ _).trans hlogn_ge_L₀))
    rw [rpow_one] at h1; exact exp_le_exp.mpr (by linarith)
  have hm_ge_n910 : (n : ℝ) ^ ((1 : ℝ) / 2 + (2 : ℝ) / 5) ≤ m := by
    rw [show (n : ℝ) ^ ((1 : ℝ) / 2 + (2 : ℝ) / 5) = n / (n : ℝ) ^ ((1 : ℝ) / 10) by
      rw [eq_div_iff (rpow_pos_of_pos hn_pos _).ne', ← rpow_add hn_pos]; norm_num]
    exact (div_le_div_of_nonneg_left hn_pos.le (exp_pos _) hexp_le_n10).trans hratio.le
  refine (Set.ncard_le_ncard (fun ⟨n', m'⟩ ⟨hch', hm'_lt, hn'_gt, _, hclose'⟩ =>
    ⟨hch', hm'_lt, ?_⟩) ((finite_solutions ht2).subset fun _ hp => hp.1)).trans
    (ht₂ t n m ((le_max_right _ _).trans ((le_max_right _ _).trans ht)) hch h2m hm_ge_n910)
  have hlogm_ge : (9 / 10 : ℝ) * log n ≤ log m := by
    have h1 := log_le_log (rpow_pos_of_pos hn_pos _) hm_ge_n910
    rw [log_rpow hn_pos] at h1; linarith
  have hX2_le := hX₂ (log n) ((le_max_right _ _).trans ((le_max_left _ _).trans hlogn_ge_L₀))
  rw [rpow_one] at hX2_le
  have hpow_le := rpow_le_rpow (by linarith) hllt_le (by linarith : 0 ≤ 1 - ε')
  have hexp_le_m : exp (C₁ * (log (log t)) ^ (1 - ε')) ≤ (m : ℝ) ^ (((2 : ℝ) / 5) / 10) := by
    rw [rpow_def_of_pos hm_pos, mul_comm]; exact exp_le_exp.mpr (by nlinarith)
  linarith [show (n : ℝ) ≤ n' by exact_mod_cast hn'_gt.le]

/-- Parameterized upper bound on `log n` from `exp((log n)^(β + ε)) ≤ m ≤ log t / log 2`. -/
theorem log_n_le_of_interior_param {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) {t n m : ℕ}
    (ht : 2 ≤ t) (hlogt : (log 2)⁻¹ ≤ log t) (h : n.choose m = t)
    (hm_lo : exp (log n ^ (β + ε)) ≤ (m : ℝ)) (h2m : 2 * m ≤ n) :
    log n ≤ (2 * log (log t)) ^ ((β + ε)⁻¹ : ℝ) := by
  have hlogt_pos : 0 < log t := lt_of_lt_of_le (inv_pos.mpr (log_pos one_lt_two)) hlogt
  have hdiv : log t / log 2 ≤ (log t) ^ 2 := by
    rw [div_eq_mul_inv, sq]; exact mul_le_mul_of_nonneg_left hlogt hlogt_pos.le
  have hpow : log n ^ (β + ε) ≤ 2 * log (log t) := by
    have h1 : log n ^ (β + ε) ≤ log m := by simpa [log_exp] using log_le_log (exp_pos _) hm_lo
    exact h1.trans <| (log_le_log (lt_of_lt_of_le (exp_pos _) hm_lo)
      ((le_log_div_log_two_of_choose_eq ht h h2m).trans hdiv)).trans_eq (by rw [log_pow]; norm_num)
  have hlogn_nn : 0 ≤ log n :=
    log_nonneg (by exact_mod_cast (show 1 ≤ n by have := (solution_bounds ht h).2.1; omega))
  have hα : 0 < β + ε := by linarith
  simpa [← rpow_mul hlogn_nn, mul_inv_cancel₀ hα.ne'] using
    rpow_le_rpow (rpow_nonneg hlogn_nn _) hpow (inv_nonneg.mpr hα.le)

/-- Parameterized interior localization from `Proposition1_9_param β` (for all `β > 0`). -/
theorem interior_solutions_close_param {β : ℝ} (hβ : 0 < β) (hDist : Proposition1_9_param β)
    {ε ε' : ℝ} (hε : 0 < ε) (_hε1 : ε < 1) (_hε' : 0 < ε') (hε'_lt : ε' < ε / (β + ε)) :
    ∃ t₁ : ℕ, ∀ (t n m n' m' : ℕ), t₁ ≤ t → n.choose m = t → n'.choose m' = t →
      exp (log n ^ (β + ε)) ≤ (m : ℝ) → 2 * m ≤ n → exp (log n' ^ (β + ε)) ≤ (m' : ℝ) →
      2 * m' ≤ n' → m' < m →
      ((m : ℝ) - m') + ((n' : ℝ) - n) ≤ exp ((log (log t)) ^ (1 - ε')) := by
  have hden : 0 < β + ε := by linarith
  have hgt : β < (1 - ε') * (β + ε) := (div_lt_iff₀ hden).mp <| by
    linarith [show 1 - ε / (β + ε) = β / (β + ε) by field_simp [hden.ne']; ring]
  set δ : ℝ := min (ε / 2) (((1 - ε') * (β + ε) - β) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (by linarith); set θ : ℝ := (β + δ) / (β + ε)
  have hθ_lt : θ < 1 - ε' := (div_lt_iff₀ hden).mpr
    (by linarith [min_le_right (ε / 2) (((1 - ε') * (β + ε) - β) / 2)])
  obtain ⟨C, hC_pos, hC⟩ := hDist δ hδ_pos
  obtain ⟨X₁, _, hX₁⟩ := mul_rpow_le_rpow_eventually
    (a := β + δ) (b := β + ε) (C := (2 : ℝ) ^ (β + δ)) (by linarith)
  set K : ℝ := (3 : ℝ) ^ (β + δ) * (2 : ℝ) ^ θ + |log (2 * C)| + 1
  obtain ⟨X₂, _, hX₂⟩ := mul_rpow_le_rpow_eventually (a := θ) (b := 1 - ε') (C := K) hθ_lt
  set L₀ : ℝ := max (max X₁ X₂) 2
  refine ⟨max 2 ⌈exp (exp L₀)⌉₊, fun t n m n' m' ht hn hn' _ h2m hm' h2m' hlt => ?_⟩
  have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
  obtain ⟨hlogt_ge_exp, hllt_ge⟩ := exp_le_log_and_le_log_log ((le_max_right _ _).trans ht)
  have hL₀_ge2 : (2 : ℝ) ≤ L₀ := le_max_right _ _; have hllt_ge2 := hL₀_ge2.trans hllt_ge
  have hlogt_ge : (log 2)⁻¹ ≤ log t := by
    have : (log 2)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ (log_pos one_lt_two)).mpr
      (by linarith [Real.log_two_gt_d9])
    linarith [add_one_le_exp L₀]
  have hm'_ge1 := (solution_bounds ht2 hn').1; have hm_ge1 := (solution_bounds ht2 hn).1
  have hlog_n'_ge : L₀ ≤ log n' := hllt_ge.trans (log_log_le_log_n ht2 hlogt_ge_exp hn')
  have hnn' := lt_of_choose_eq_of_lt hn hn' h2m hlt; have hlog_n'_ge2 := hL₀_ge2.trans hlog_n'_ge
  have hlog_sum_le : log ((n + n' : ℕ) : ℝ) ≤ 2 * log n' := by
    have hn'pos : (0 : ℝ) < n' := by exact_mod_cast (show 0 < n' by omega)
    refine (log_le_log (by exact_mod_cast (show 0 < n + n' by omega))
      (by exact_mod_cast (show n + n' ≤ 2 * n' by omega) : _ ≤ 2 * (n' : ℝ))).trans ?_
    rw [log_mul (by norm_num) hn'pos.ne']; linarith [Real.log_two_lt_d9]
  have hlog_sum_nn : 0 ≤ log ((n + n' : ℕ) : ℝ) :=
    log_nonneg (by exact_mod_cast (show 1 ≤ n + n' by omega))
  have hpow_le : log ((n + n' : ℕ) : ℝ) ^ (β + δ) ≤ log n' ^ (β + ε) := by
    refine (rpow_le_rpow hlog_sum_nn hlog_sum_le (by linarith)).trans ?_
    rw [mul_rpow (by norm_num) (by linarith)]
    exact hX₁ (log n') ((le_max_left _ _).trans ((le_max_left _ _).trans hlog_n'_ge))
  have hm'_big : exp (log ((n + n' : ℕ) : ℝ) ^ (β + δ)) ≤ m' := (exp_le_exp.mpr hpow_le).trans hm'
  obtain ⟨hdist_m, hdist_n⟩ := hC t n m n' m' ht2 hn hn' hm_ge1 h2m hm'_ge1 h2m'
  have hdist_n' := hdist_n (hm'_big.trans (by exact_mod_cast hlt.le)) hm'_big
  have hlog_sum_hi : log ((n + n' : ℕ) : ℝ) ≤ 3 * (2 * log (log t)) ^ ((β + ε)⁻¹ : ℝ) := by
    linarith [log_n_le_of_interior_param hβ hε ht2 hlogt_ge hn' hm' h2m',
      rpow_nonneg (by linarith : (0 : ℝ) ≤ 2 * log (log t)) ((β + ε)⁻¹ : ℝ)]
  have hpow_hi : log ((n + n' : ℕ) : ℝ) ^ (β + δ) ≤
      (3 : ℝ) ^ (β + δ) * (2 : ℝ) ^ θ * (log (log t)) ^ θ := by
    have h1 := rpow_le_rpow hlog_sum_nn hlog_sum_hi (by linarith : 0 ≤ β + δ)
    rw [mul_rpow (by norm_num) (rpow_nonneg (by linarith) _),
      ← rpow_mul (by linarith : (0 : ℝ) ≤ 2 * log (log t)),
      mul_rpow (by norm_num) (by linarith),
      show (β + ε)⁻¹ * (β + δ) = θ by simp [θ, div_eq_mul_inv, mul_comm]] at h1
    linarith
  have hllt_pow_ge1 : (1 : ℝ) ≤ (log (log t)) ^ θ :=
    one_le_rpow (by linarith) (div_nonneg (by linarith) hden.le)
  have hlog_2C : log (2 * C) + log ((n + n' : ℕ) : ℝ) ^ (β + δ) ≤ (log (log t)) ^ (1 - ε') := by
    refine le_trans ?_
      (hX₂ (log (log t)) ((le_max_right _ _).trans ((le_max_left _ _).trans hllt_ge)))
    have h1 : log (2 * C) ≤ (|log (2 * C)| + 1) * (log (log t)) ^ θ :=
      (by linarith [le_abs_self (log (2 * C))] : log (2 * C) ≤ |log (2 * C)| + 1).trans
        (le_mul_of_one_le_right (by positivity) hllt_pow_ge1)
    dsimp only [K]; linarith
  refine (by linarith [(abs_le.mp hdist_m).1, (abs_le.mp hdist_n').2] :
    ((m : ℝ) - m') + ((n' : ℝ) - n) ≤ 2 * C * exp (log ((n + n' : ℕ) : ℝ) ^ (β + δ))).trans ?_
  rw [← exp_log (by positivity : 0 < 2 * C), ← exp_add]; exact exp_le_exp.mpr hlog_2C

/-- Unconditional deduction of `MRSTT_param β` from `Proposition1_9_param β` for `β ∈ (0, 1)`. -/
theorem mrstt_param_of_proposition1_9_param (β : ℝ) (hβ0 : 0 < β) (_hβ1 : β < 1)
    (hDist : Proposition1_9_param β) : MRSTT_param β := by
  intro ε hε hε1
  have hden : 0 < β + ε := by linarith
  set ε' : ℝ := (ε / (β + ε)) / 2
  have hε'_pos : 0 < ε' := by positivity
  have hε'_lt : ε' < ε / (β + ε) := by dsimp only [ε']; linarith [div_pos hε hden]
  have hε'_lt1 : ε' < 1 := hε'_lt.trans ((div_lt_one hden).mpr (by linarith))
  obtain ⟨t₁, ht₁⟩ := interior_solutions_close_param hβ0 hDist hε hε1 hε'_pos hε'_lt
  obtain ⟨t₂, ht₂⟩ := proposition1_10_param β hβ0 ε ε' 1 hε hε1 hε'_pos hε'_lt1 zero_lt_one
  refine ⟨max 2 (max t₁ t₂), fun t ht => ?_⟩
  have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
  set S := {p : ℕ × ℕ | p.1.choose p.2 = t ∧ exp (log p.1 ^ (β + ε)) ≤ p.2 ∧ 2 * p.2 ≤ p.1}
  have hSfin : S.Finite := (finite_solutions ht2).subset fun _ hp => hp.1
  rcases S.eq_empty_or_nonempty with hSempty | hSne
  · simp [hSempty]
  obtain ⟨⟨n, m⟩, hp₀_mem, hp₀_max⟩ :=
    Finset.exists_max_image hSfin.toFinset Prod.snd (hSfin.toFinset_nonempty.mpr hSne)
  have hp₀ : (n, m) ∈ S := hSfin.mem_toFinset.mp hp₀_mem
  set K := {p : ℕ × ℕ | p.1.choose p.2 = t ∧ p.2 < m ∧ n < p.1 ∧ 2 * p.2 ≤ p.1 ∧
    ((m : ℝ) - p.2) + ((p.1 : ℝ) - n) ≤ exp (1 * (log (log t)) ^ (1 - ε'))}
  have hKfin : K.Finite := (finite_solutions ht2).subset fun _ hp => hp.1
  have hsub : S ⊆ insert (n, m) K := fun ⟨n', m'⟩ hp => by
    by_cases hmeq : m' = m
    · subst hmeq; exact Or.inl (Prod.ext (choose_eq_imp_left_eq ht2 hp.1 hp₀.1) rfl)
    · have hlt : m' < m := lt_of_le_of_ne (hp₀_max _ (hSfin.mem_toFinset.mpr hp)) hmeq
      exact Or.inr ⟨hp.1, hlt, lt_of_choose_eq_of_lt hp₀.1 hp.1 hp₀.2.2 hlt, hp.2.2, by
        simpa [one_mul] using ht₁ t n m n' m'
          (((le_max_left _ _).trans (le_max_right _ _)).trans ht)
          hp₀.1 hp.1 hp₀.2.1 hp₀.2.2 hp.2.1 hp.2.2 hlt⟩
  have h1 := (Set.ncard_le_ncard hsub (hKfin.insert _)).trans (Set.ncard_insert_le _ _)
  have h2 : K.ncard ≤ 1 := ht₂ t n m (((le_max_right _ _).trans (le_max_right _ _)).trans ht)
    hp₀.1 hp₀.2.1 hp₀.2.2
  omega

/-- Deduction of `Theorem1_3_interior_param β` from `MRSTT_param β` via reflection symmetry. -/
theorem theorem1_3_interior_param_of_mrstt_param (β : ℝ) (hM : MRSTT_param β) :
    Theorem1_3_interior_param β := by
  intro ε hε hε1
  obtain ⟨t₁, ht₁⟩ := hM ε hε hε1
  refine ⟨max 2 t₁, fun t ht => ?_⟩
  have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
  set L := {p : ℕ × ℕ | p.1.choose p.2 = t ∧ exp (log p.1 ^ (β + ε)) ≤ p.2 ∧ 2 * p.2 ≤ p.1}
  have hLfin : L.Finite := (finite_solutions ht2).subset fun _ hp => hp.1
  have hsub : {p : ℕ × ℕ | p.1.choose p.2 = t ∧ exp (log p.1 ^ (β + ε)) ≤ p.2 ∧
      (p.2 : ℝ) ≤ (p.1 : ℝ) - exp (log p.1 ^ (β + ε))} ⊆ L ∪ swapCoord '' L := by
    rintro ⟨n, m⟩ ⟨hch, hm_lo, hm_hi⟩
    by_cases h2m : 2 * m ≤ n
    · exact Or.inl ⟨hch, hm_lo, h2m⟩
    · have hmn : m ≤ n := (solution_bounds ht2 hch).2.1.le
      exact Or.inr ⟨(n, n - m), ⟨by dsimp; rwa [Nat.choose_symm hmn],
        by dsimp; rw [Nat.cast_sub hmn]; linarith, by omega⟩, by simp [swapCoord]; omega⟩
  have h1 := (Set.ncard_le_ncard hsub (hLfin.union (hLfin.image _))).trans (Set.ncard_union_le _ _)
  have h2 := Set.ncard_image_le (f := swapCoord) hLfin
  have h3 : L.ncard ≤ 2 := ht₁ t ((le_max_right _ _).trans ht)
  omega

/-- Deduction of `Theorem1_3_smaller_param β` from `Proposition1_9_param β` for every `β > 0`. -/
theorem theorem1_3_smaller_param_of_proposition1_9_param (β : ℝ) (hβ0 : 0 < β)
    (hDist : Proposition1_9_param β) : Theorem1_3_smaller_param β := by
  intro ε ε' hε hε1 hε' hε'_lt
  have hden : 0 < β + ε := by linarith
  set ε'' : ℝ := (ε' + ε / (β + ε)) / 2
  have hε'_lt_ε'' : ε' < ε'' := by dsimp only [ε'']; linarith
  have hε''_lt : ε'' < ε / (β + ε) := by dsimp only [ε'']; linarith
  have hε''_lt1 : ε'' < 1 := hε''_lt.trans ((div_lt_one hden).mpr (by linarith))
  obtain ⟨t₁, ht₁⟩ :=
    interior_solutions_close_param hβ0 hDist hε hε1 (hε'.trans hε'_lt_ε'') hε''_lt
  obtain ⟨t₂, ht₂⟩ :=
    proposition1_10_ratio_param β hβ0 ε ε' ε'' 1 hε hε1 hε' hε'_lt_ε'' hε''_lt1 zero_lt_one
  set L₀ : ℝ := max 2 (log 2 ^ (1 - ε')⁻¹)
  refine ⟨max 2 (max (max t₁ t₂) ⌈exp (exp L₀)⌉₊), fun t ht => ?_⟩
  have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
  obtain ⟨hlogt_ge, hllt_ge⟩ :=
    exp_le_log_and_le_log_log (((le_max_right _ _).trans (le_max_right _ _)).trans ht)
  set S := {p : ℕ × ℕ | p.1.choose p.2 = t ∧ exp (log p.1 ^ (β + ε)) ≤ p.2 ∧
    (p.2 : ℝ) ≤ (p.1 : ℝ) / exp (log p.1 ^ (1 - ε'))}
  have hSfin : S.Finite := (finite_solutions ht2).subset fun _ hp => hp.1
  have h2m_of_mem : ∀ p ∈ S, 2 * p.2 ≤ p.1 := fun ⟨n, m⟩ ⟨hch, _, hm_hi⟩ => by
    have hlogn_ge : L₀ ≤ log n := hllt_ge.trans (log_log_le_log_n ht2 hlogt_ge hch)
    have h1e : 0 < 1 - ε' := by linarith
    have hr := rpow_le_rpow (by positivity) ((le_max_right _ _).trans hlogn_ge) h1e.le
    rw [← rpow_mul (log_nonneg (by norm_num)), inv_mul_cancel₀ h1e.ne', rpow_one] at hr
    have hexp_ge2 : (2 : ℝ) ≤ exp (log n ^ (1 - ε')) :=
      (exp_log (by norm_num : (0 : ℝ) < 2)).symm.le.trans (exp_le_exp.mpr hr)
    have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by norm_num) hexp_ge2
    exact_mod_cast (by linarith : (2 : ℝ) * m ≤ n)
  have hno_lt {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : (a₁, b₁) ∈ S) (ha₂ : (a₂, b₂) ∈ S) (h : b₁ < b₂) :
      False := by
    have h2a₁ := h2m_of_mem _ ha₁; have h2a₂ := h2m_of_mem _ ha₂
    have hcl := ht₁ t a₂ b₂ a₁ b₁
      (((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans ht)
      ha₂.1 ha₁.1 ha₂.2.1 h2a₂ ha₁.2.1 h2a₁ h
    have hsub_n : (a₁ : ℝ) - a₂ ≤ exp (1 * (log (log t)) ^ (1 - ε'')) := by
      simpa [one_mul] using le_trans
        (le_add_of_nonneg_left (by linarith [show (b₁ : ℝ) ≤ b₂ by exact_mod_cast h.le])) hcl
    linarith [ha₂.2.2, ht₂ t a₂ b₂ a₁ b₁
      (((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans ht)
      ha₂.1 ha₁.1 ha₂.2.1 h2a₂ ha₁.2.1 h2a₁ h (lt_of_choose_eq_of_lt ha₂.1 ha₁.1 h2a₂ h) hsub_n]
  refine (Set.ncard_le_one hSfin).mpr fun ⟨n₁, m₁⟩ hp₁ ⟨n₂, m₂⟩ hp₂ => ?_
  obtain hlt | rfl | hgt := lt_trichotomy m₁ m₂
  exacts [(hno_lt hp₁ hp₂ hlt).elim, Prod.ext (choose_eq_imp_left_eq ht2 hp₁.1 hp₂.1) rfl,
    (hno_lt hp₂ hp₁ hgt).elim]

private lemma multiplicity_le_six_add_two_mul_of_cutoff (cut : ℕ → ℝ) {t : ℕ} (ht2 : 2 ≤ t)
    (hI : {p : ℕ × ℕ | p.1.choose p.2 = t ∧ cut p.1 ≤ (p.2 : ℝ) ∧ 2 * p.2 ≤ p.1}.ncard ≤ 2) :
    N t ≤ 6 + 2 * {p : ℕ × ℕ | p.1.choose p.2 = t ∧ 2 ≤ p.2 ∧
      (p.2 : ℝ) < cut p.1 ∧ 2 * p.2 ≤ p.1}.ncard := by
  set I := {p : ℕ × ℕ | p.1.choose p.2 = t ∧ cut p.1 ≤ (p.2 : ℝ) ∧ 2 * p.2 ≤ p.1}
  set O := {p : ℕ × ℕ | p.1.choose p.2 = t ∧ 2 ≤ p.2 ∧ (p.2 : ℝ) < cut p.1 ∧ 2 * p.2 ≤ p.1}
  have hIfin : I.Finite := (finite_solutions ht2).subset fun _ hp => hp.1
  have hOfin : O.Finite := (finite_solutions ht2).subset fun _ hp => hp.1
  have hsub : leftHalfSet t ⊆ ({(t, 1)} ∪ O) ∪ I := fun ⟨n, m⟩ ⟨hch, h2m⟩ => by
    rcases eq_or_lt_of_le (solution_bounds ht2 hch).1 with rfl | hm2
    · exact Or.inl (Or.inl (by simpa using hch))
    · exact if hlt : (m : ℝ) < cut n then Or.inl (Or.inr ⟨hch, hm2, hlt, h2m⟩)
        else Or.inr ⟨hch, le_of_not_gt hlt, h2m⟩
  have hle1 := Set.ncard_le_ncard hsub (((Set.finite_singleton _).union hOfin).union hIfin)
  have hle2 := Set.ncard_union_le ({(t, 1)} ∪ O) I; have hle3 := Set.ncard_union_le {(t, 1)} O
  have hsing := Set.ncard_singleton (t, 1); have hmult := multiplicity_le_two_mul_leftHalf t ht2
  omega
/-- Master outer-region multiplicity reduction from `MRSTT_param β`. -/
theorem multiplicity_le_six_add_two_mul_outerParam {β : ℝ} (hM : MRSTT_param β)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ T : ℕ, ∀ t ≥ T, N t ≤ 6 + 2 * (outerLeftSetParam β ε t).ncard := by
  obtain ⟨t₁, ht₁⟩ := hM ε hε0 hε1
  exact ⟨max 2 t₁, fun t ht => multiplicity_le_six_add_two_mul_of_cutoff
    (fun n => exp (log (n : ℝ) ^ (β + ε))) ((le_max_left _ _).trans ht)
    (ht₁ t ((le_max_right _ _).trans ht))⟩
/-- Master outer-region multiplicity reduction from `MRSTT_polylog A`. -/
theorem multiplicity_le_six_add_two_mul_outerPolylog {A : ℝ} (hM : MRSTT_polylog A) :
    ∃ T : ℕ, ∀ t ≥ T, N t ≤ 6 + 2 * (outerLeftSetPolylog A t).ncard := by
  obtain ⟨t₁, ht₁⟩ := hM
  exact ⟨max 2 t₁, fun t ht => multiplicity_le_six_add_two_mul_of_cutoff
    (fun n => (log (n : ℝ)) ^ A) ((le_max_left _ _).trans ht)
    (ht₁ t ((le_max_right _ _).trans ht))⟩
private lemma mul_log_le_two_mul_log_of_choose {t n m : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (hch : n.choose m = t) (hlogm : log (m : ℝ) ≤ log (n : ℝ) / 2) :
    (m : ℝ) * log (n : ℝ) ≤ 2 * log (t : ℝ) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (hm.trans_le hmn)
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hdiv : log (n : ℝ) / 2 ≤ log ((n : ℝ) / m) := by rw [log_div hnR.ne' hmR.ne']; linarith
  have hch_log : (m : ℝ) * log ((n : ℝ) / m) ≤ log (t : ℝ) := by
    rw [← log_pow]
    exact log_le_log (pow_pos (div_pos hnR hmR) m) (hch ▸ div_pow_le_choose hmn)
  linarith [mul_le_mul_of_nonneg_left hdiv hmR.le]
private lemma natCast_N_le_of_outer_snd_le {t : ℕ} {O : Set (ℕ × ℕ)} {M : ℝ} (ht2 : 2 ≤ t)
    (hM : 0 ≤ M) (hN : N t ≤ 6 + 2 * O.ncard) (hsub : O ⊆ leftHalfSet t)
    (hsnd : ∀ p ∈ O, (p.2 : ℝ) ≤ M) : (N t : ℝ) ≤ 6 + 2 * M := by
  have hcard : O.ncard ≤ ⌊M⌋₊ :=
    ncard_le_of_subset_leftHalfSet_of_snd_le ht2 hsub fun p hp => Nat.le_floor (hsnd p hp)
  have h1 : (N t : ℝ) ≤ 6 + 2 * (⌊M⌋₊ : ℝ) := by exact_mod_cast hN.trans (by omega)
  linarith [Nat.floor_le hM]

/-- Explicit conditional global bound from `MRSTT_param β` (`β ∈ (0, 1)`). -/
theorem multiplicity_le_of_mrstt_param (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hM : MRSTT_param β) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, 3 ≤ T ∧ ∀ t : ℕ, T ≤ t →
      (N t : ℝ) ≤ C * (log (t : ℝ) / (log (log (t : ℝ))) ^ (1 / β - δ)) := by
  set γ₀ : ℝ := max 1 (1 / β - δ)
  have hγ₀_pos : 0 < γ₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hβ_lt_inv : β < γ₀⁻¹ := by
    have h1 : γ₀ * β < 1 := (lt_div_iff₀ hβ0).mp (max_lt ((one_lt_div hβ0).mpr hβ1) (by linarith))
    rw [inv_eq_one_div, lt_div_iff₀ hγ₀_pos]; linarith
  set ε : ℝ := min ((1 - β) / 2) ((γ₀⁻¹ - β) / 2)
  have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
  have hβε_lt1 : β + ε < 1 := by linarith [min_le_left ((1 - β) / 2) ((γ₀⁻¹ - β) / 2)]
  have hβε_pos : 0 < β + ε := by linarith
  set α : ℝ := (β + ε)⁻¹; have hα_pos : 0 < α := inv_pos.mpr hβε_pos
  have hα_ge_target : 1 / β - δ ≤ α := (le_max_right 1 _).trans <| by
    rw [show α = 1 / (β + ε) by simp [α, one_div], le_div_iff₀ hβε_pos]
    exact (mul_le_mul_of_nonneg_left (by linarith [min_le_right ((1 - β) / 2) ((γ₀⁻¹ - β) / 2)])
      hγ₀_pos.le).trans_eq (mul_inv_cancel₀ hγ₀_pos.ne')
  obtain ⟨T₁, hT₁⟩ := multiplicity_le_six_add_two_mul_outerParam hM ε hε0 (by linarith)
  obtain ⟨X₁, _, hX₁⟩ := mul_rpow_le_rpow_eventually (a := β + ε) (b := 1) (C := 2) hβε_lt1
  set C₁ : ℝ := (2 * α) ^ α
  have hC₁_pos : 0 < C₁ := rpow_pos_of_pos (by positivity) α
  set K₀ : ℝ := max (2 ^ (α + 1)) C₁; set L₀ : ℝ := max X₁ 2
  refine ⟨2 * K₀ + 6 * C₁, by positivity, max (max 3 T₁) ⌈exp (exp L₀)⌉₊,
    (le_max_left _ _).trans (le_max_left _ _), fun t ht => ?_⟩
  have ht2 : 2 ≤ t := by have := ((le_max_left _ _).trans (le_max_left _ _)).trans ht; omega
  obtain ⟨hlogt_ge, hllt_ge⟩ := exp_le_log_and_le_log_log ((le_max_right _ _).trans ht)
  have hllt_ge2 : (2 : ℝ) ≤ log (log t) := (le_max_right _ _).trans hllt_ge
  have hlogt_pos : 0 < log (t : ℝ) := lt_of_lt_of_le (exp_pos _) hlogt_ge
  have hlogt_ge1 : (1 : ℝ) ≤ log (t : ℝ) :=
    (one_le_exp (by linarith [le_max_right X₁ 2])).trans hlogt_ge
  have hllt_pos : 0 < log (log (t : ℝ)) := by linarith
  have hllt_rpow_le : (log (log (t : ℝ))) ^ α ≤ C₁ * (log (t : ℝ)) ^ ((1 : ℝ) / 2) := by
    have hlog := log_le_rpow_div hlogt_pos (by positivity : 0 < 1 / (2 * α))
    rw [div_div_eq_mul_div, div_one, mul_comm] at hlog
    have hpow := rpow_le_rpow hllt_pos.le hlog hα_pos.le
    rwa [mul_rpow (by positivity) (rpow_nonneg hlogt_pos.le _), ← rpow_mul hlogt_pos.le,
      show 1 / (2 * α) * α = (1 : ℝ) / 2 by field_simp [hα_pos.ne']] at hpow
  set M_bd : ℝ := K₀ * (log (t : ℝ) / (log (log (t : ℝ))) ^ α)
  have hN_leR : (N t : ℝ) ≤ 6 + 2 * M_bd :=
    natCast_N_le_of_outer_snd_le ht2 (by positivity)
      (hT₁ t (((le_max_right _ _).trans (le_max_left _ _)).trans ht))
      (fun _ hp => ⟨hp.1, hp.2.2.2⟩) fun ⟨n, m⟩ ⟨hch, hm2, hlt_exp, h2m⟩ => by
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
        have hlogn_ge : L₀ ≤ log (n : ℝ) := hllt_ge.trans (log_log_le_log_n ht2 hlogt_ge hch)
        have hlogn_pos : 0 < log (n : ℝ) := by linarith [le_max_right X₁ 2]
        have hlogm_lt : log (m : ℝ) < log (n : ℝ) ^ (β + ε) :=
          exp_lt_exp.mp (by rwa [exp_log hm_pos])
        have h1 := hX₁ (log (n : ℝ)) ((le_max_left _ _).trans hlogn_ge)
        rw [rpow_one] at h1
        have hlogm_pos : 0 < log (m : ℝ) := log_pos (by exact_mod_cast (show 1 < m by omega))
        have hlogm_rpow : (log (m : ℝ)) ^ α ≤ log (n : ℝ) := by
          have hr := rpow_le_rpow hlogm_pos.le hlogm_lt.le hα_pos.le
          rwa [← rpow_mul hlogn_pos.le, show (β + ε) * α = 1 from mul_inv_cancel₀ hβε_pos.ne',
            rpow_one] at hr
        have htrade : (m : ℝ) * (log (m : ℝ)) ^ α ≤ 2 * log (t : ℝ) :=
          (mul_le_mul_of_nonneg_left hlogm_rpow hm_pos.le).trans <|
            mul_log_le_two_mul_log_of_choose (by omega) (by omega) hch (by linarith)
        by_cases hmsq : (m : ℝ) ≤ (log (t : ℝ)) ^ ((1 : ℝ) / 2)
        · refine hmsq.trans <| le_trans ?_
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
          rw [mul_div_assoc', le_div_iff₀ (rpow_pos_of_pos hllt_pos α)]
          refine (mul_le_mul_of_nonneg_left hllt_rpow_le (by positivity)).trans_eq ?_
          rw [mul_left_comm, ← rpow_add hlogt_pos]; norm_num
        · push Not at hmsq
          have hlogm_ge : log (log (t : ℝ)) / 2 ≤ log (m : ℝ) := by
            have hlt := log_lt_log (rpow_pos_of_pos hlogt_pos _) hmsq
            rw [log_rpow hlogt_pos] at hlt; linarith
          have hrpow_ge : (log (log (t : ℝ))) ^ α ≤ (2 : ℝ) ^ α * (log (m : ℝ)) ^ α := by
            have h2 := rpow_le_rpow (by positivity) hlogm_ge hα_pos.le
            rwa [div_rpow hllt_pos.le zero_le_two, div_le_iff₀ (rpow_pos_of_pos two_pos α),
              mul_comm] at h2
          refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
          rw [mul_div_assoc', le_div_iff₀ (rpow_pos_of_pos hllt_pos α),
            rpow_add two_pos, rpow_one]
          nlinarith [mul_le_mul_of_nonneg_left hrpow_ge hm_pos.le,
            mul_le_mul_of_nonneg_left htrade (rpow_pos_of_pos two_pos α).le]
  have hone_le_ratio : (1 : ℝ) ≤ C₁ * (log (t : ℝ) / (log (log (t : ℝ))) ^ α) := by
    rw [mul_div_assoc', le_div_iff₀ (rpow_pos_of_pos hllt_pos α), one_mul]
    exact hllt_rpow_le.trans <| mul_le_mul_of_nonneg_left
      ((rpow_le_rpow_of_exponent_le hlogt_ge1 (by norm_num)).trans_eq (rpow_one _)) hC₁_pos.le
  refine (by dsimp only [M_bd] at hN_leR; linarith :
    (N t : ℝ) ≤ (2 * K₀ + 6 * C₁) * (log (t : ℝ) / (log (log (t : ℝ))) ^ α)).trans ?_
  gcongr; linarith

/-- Conditional `Asymptotics.IsBigO` global bound from `MRSTT_param β` (`β ∈ (0, 1)`). -/
theorem multiplicity_isBigO_of_mrstt_param (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hM : MRSTT_param β) (δ : ℝ) (hδ : 0 < δ) :
    (fun t : ℕ => (N t : ℝ)) =O[atTop]
      (fun t : ℕ => log (t : ℝ) / (log (log (t : ℝ))) ^ (1 / β - δ)) := by
  obtain ⟨C, _, T, _, hT⟩ := multiplicity_le_of_mrstt_param β hβ0 hβ1 hM δ hδ
  refine Asymptotics.isBigO_iff.mpr ⟨C, eventually_atTop.mpr ⟨max T 16, fun t ht => ?_⟩⟩
  have hlogt : 1 < log (t : ℝ) :=
    one_lt_log_of_three_le (by have := (le_max_right T 16).trans ht; omega)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (div_nonneg (by linarith) (rpow_pos_of_pos (log_pos hlogt) _).le)]
  exact hT t ((le_max_left _ _).trans ht)

/-- Explicit conditional global bound from `MRSTT_polylog A` (`A > 0`). -/
theorem multiplicity_le_of_mrstt_polylog (A : ℝ) (hA : 0 < A) (hM : MRSTT_polylog A) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, 2 ≤ T ∧ ∀ t : ℕ, T ≤ t →
      (N t : ℝ) ≤ C * (log (t : ℝ)) ^ (A / (A + 1)) := by
  obtain ⟨T₁, hT₁⟩ := multiplicity_le_six_add_two_mul_outerPolylog hM
  set L₀ : ℝ := max ((4 * A) ^ 2 + 1) 2
  refine ⟨2 * (2 : ℝ) ^ (A / (A + 1)) + 6, by positivity, max (max 2 T₁) ⌈exp (exp L₀)⌉₊,
    (le_max_left _ _).trans (le_max_left _ _), fun t ht => ?_⟩
  have ht2 : 2 ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans ht
  obtain ⟨hlogt_ge, hllt_ge⟩ := exp_le_log_and_le_log_log ((le_max_right _ _).trans ht)
  have hlogt_ge1 : (1 : ℝ) ≤ log (t : ℝ) :=
    (one_le_exp (by linarith [le_max_right ((4 * A) ^ 2 + 1) 2])).trans hlogt_ge
  have hlogt_pos : 0 < log (t : ℝ) := by linarith
  set M_bd : ℝ := (2 * log (t : ℝ)) ^ (A / (A + 1))
  have hN_leR : (N t : ℝ) ≤ 6 + 2 * M_bd :=
    natCast_N_le_of_outer_snd_le ht2 (rpow_nonneg (by linarith) _)
      (hT₁ t (((le_max_right _ _).trans (le_max_left _ _)).trans ht))
      (fun _ hp => ⟨hp.1, hp.2.2.2⟩) fun ⟨n, m⟩ ⟨hch, hm2, hlt_poly, h2m⟩ => by
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
        have hlogn_ge : L₀ ≤ log (n : ℝ) := hllt_ge.trans (log_log_le_log_n ht2 hlogt_ge hch)
        have hlogn_pos : 0 < log (n : ℝ) := by linarith [le_max_right ((4 * A) ^ 2 + 1) 2]
        have hlogm_le_half : log (m : ℝ) ≤ log (n : ℝ) / 2 := by
          have h1 : log (m : ℝ) < A * log (log (n : ℝ)) := by
            simpa [log_rpow hlogn_pos] using log_lt_log hm_pos hlt_poly
          have h2 : log (log (n : ℝ)) ≤ 2 * (log (n : ℝ)) ^ ((1 : ℝ) / 2) := by
            linarith [log_le_rpow_div hlogn_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          have h3 : 4 * A ≤ (log (n : ℝ)) ^ ((1 : ℝ) / 2) := by
            have hr := rpow_le_rpow (sq_nonneg (4 * A))
              (by linarith [le_max_left ((4 * A) ^ 2 + 1) 2] : (4 * A) ^ 2 ≤ log (n : ℝ))
              (by norm_num : (0 : ℝ) ≤ 1 / 2)
            rwa [← rpow_natCast, ← rpow_mul (by positivity),
              show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, rpow_one] at hr
          have hmul := mul_le_mul_of_nonneg_right h3 (rpow_nonneg hlogn_pos.le ((1 : ℝ) / 2))
          rw [← rpow_add hlogn_pos, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, rpow_one] at hmul
          nlinarith
        have hm_rpow_le : (m : ℝ) ^ (1 / A) ≤ log (n : ℝ) := by
          have hr := rpow_le_rpow hm_pos.le hlt_poly.le (by positivity : 0 ≤ 1 / A)
          rwa [← rpow_mul hlogn_pos.le, mul_one_div_cancel hA.ne', rpow_one] at hr
        have hpow_trade : (m : ℝ) ^ ((A + 1) / A) ≤ 2 * log (t : ℝ) := by
          rw [show (A + 1) / A = 1 + 1 / A by field_simp [hA.ne'], rpow_add hm_pos, rpow_one]
          exact (mul_le_mul_of_nonneg_left hm_rpow_le hm_pos.le).trans
            (mul_log_le_two_mul_log_of_choose (by omega) (by omega) hch hlogm_le_half)
        simpa [← rpow_mul hm_pos.le,
          show (A + 1) / A * (A / (A + 1)) = 1 by field_simp [hA.ne', (by linarith : A + 1 ≠ 0)]]
          using rpow_le_rpow (rpow_nonneg hm_pos.le _) hpow_trade (by positivity : 0 ≤ A / (A + 1))
  rw [show M_bd = (2 : ℝ) ^ (A / (A + 1)) * (log (t : ℝ)) ^ (A / (A + 1)) from
    mul_rpow zero_le_two hlogt_pos.le] at hN_leR
  nlinarith [one_le_rpow hlogt_ge1 (by positivity : 0 ≤ A / (A + 1))]

/-- Conditional `Asymptotics.IsBigO` global bound from `MRSTT_polylog A` (`A > 0`). -/
theorem multiplicity_isBigO_of_mrstt_polylog (A : ℝ) (hA : 0 < A) (hM : MRSTT_polylog A) :
    (fun t : ℕ => (N t : ℝ)) =O[atTop] (fun t : ℕ => (log (t : ℝ)) ^ (A / (A + 1))) := by
  obtain ⟨C, _, T, _, hT⟩ := multiplicity_le_of_mrstt_polylog A hA hM
  refine Asymptotics.isBigO_iff.mpr ⟨C, eventually_atTop.mpr ⟨max T 3, fun t ht => ?_⟩⟩
  have hlogt : 1 < log (t : ℝ) := one_lt_log_of_three_le ((le_max_right _ _).trans ht)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (rpow_nonneg (by linarith) _)]
  exact hT t ((le_max_left _ _).trans ht)

end SingmastersConjecture
