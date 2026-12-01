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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Section 1.2: Deduction of Theorem 1.3 from Propositions 1.9 and 1.10

Deduces full **Theorem 1.3** of Matomäki–Radziwiłł–Shao–Tao–Teräväinen (arXiv:2106.03335),
including the exact `MRSTT` bound matching `benwh1/singmaster-bound`, from Propositions 1.9 and
1.10 (`Proposition1_10` and `Proposition1_10_ratio`).
-/

@[expose] public section

open Real Filter

namespace SingmastersConjecture

/-- For every `m : ℕ`, `2 ^ m ≤ (2 * m).choose m`. -/
theorem two_pow_le_centralBinom (m : ℕ) : 2 ^ m ≤ (2 * m).choose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := Nat.add_one_mul_choose_eq (2 * m + 1) m
    have h2 := Nat.add_one_mul_choose_eq (2 * m) m
    have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
      simpa [show 2 * m + 1 - m = m + 1 by omega] using
        Nat.choose_symm (n := 2 * m + 1) (k := m) (by omega)
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
    have hge : 2 * (m + 1) * (2 * m).choose m ≤ 2 * (2 * m + 1) * (2 * m).choose m := by
      gcongr; omega
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    nlinarith

/-- For any solution `C(n, m) = t` in the left half `2 * m ≤ n`, `2 ^ m ≤ t`. -/
theorem two_pow_le_of_choose_eq {t n m : ℕ} (h : n.choose m = t) (hle : 2 * m ≤ n) :
    2 ^ m ≤ t :=
  (two_pow_le_centralBinom m).trans ((Nat.choose_le_choose m hle).trans_eq h)

/-- Elementary upper bound `m ≤ log t / log 2` for left-half solutions. -/
theorem le_log_div_log_two_of_choose_eq {t n m : ℕ} (ht : 2 ≤ t)
    (h : n.choose m = t) (hle : 2 * m ≤ n) :
    (m : ℝ) ≤ log t / log 2 := by
  have h2 : (2 : ℝ) ^ m ≤ (t : ℝ) := by exact_mod_cast two_pow_le_of_choose_eq h hle
  have htpos : (0 : ℝ) < (t : ℝ) := by positivity
  exact (le_div_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))).mpr
    ((log_pow 2 m).symm.trans_le (log_le_log (by positivity) h2))

/-- For fixed `1 ≤ m`, `n ↦ n.choose m` is strictly increasing for `n ≥ m`. -/
theorem choose_strictMono_left {m n₁ n₂ : ℕ} (hm : 1 ≤ m) (hn₁ : m ≤ n₁) (h : n₁ < n₂) :
    n₁.choose m < n₂.choose m := by
  obtain ⟨k, rfl⟩ : ∃ k, n₂ = n₁ + k + 1 := ⟨n₂ - n₁ - 1, by omega⟩
  induction k with
  | zero =>
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have hpos : 0 < n₁.choose j := Nat.choose_pos (by omega)
    simp only [add_zero, Nat.choose_succ_succ']; omega
  | succ k ih =>
    exact (ih (by omega)).trans_le (Nat.choose_le_choose m (by omega))

/-- For fixed `n`, `k ↦ n.choose k` is strictly increasing on `0 ≤ k ≤ n / 2`. -/
theorem choose_strictMono_right_half {n a b : ℕ} (hab : a < b) (h2b : 2 * b ≤ n) :
    n.choose a < n.choose b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hstep : n.choose b < n.choose (b + 1) := by
      have hmul := Nat.choose_succ_right_eq n b
      have hpos : 0 < n.choose b := Nat.choose_pos (by omega)
      nlinarith [show b + 1 < n - b by omega]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hab) with hlt | rfl
    · exact (ih hlt (by omega)).trans hstep
    · exact hstep

/-- In the left half `2 * m ≤ n`, if `m' < m` and `n'.choose m' = n.choose m`, then `n < n'`. -/
theorem lt_of_choose_eq_of_lt {t n m n' m' : ℕ}
    (hn : n.choose m = t) (hn' : n'.choose m' = t) (h2m : 2 * m ≤ n) (hlt : m' < m) :
    n < n' := by
  by_contra! hle
  have h1 := Nat.choose_le_choose m' hle
  have h2 := choose_strictMono_right_half hlt h2m
  omega

/-- For `1 ≤ m < n`, `n ≤ n.choose m`. -/
theorem le_choose_of_one_le_of_lt {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    n ≤ n.choose m := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [Nat.choose_succ_succ']
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [Nat.choose_one_right]
    · have h1 := ih hj (by omega)
      have h2 : 0 < n.choose (j + 1) := Nat.choose_pos (by omega)
      omega

/-- Every solution of `n.choose m = t` with `t ≥ 2` satisfies `1 ≤ m`, `m < n`, and `n ≤ t`. -/
theorem solution_bounds {t n m : ℕ} (ht : 2 ≤ t) (h : n.choose m = t) :
    1 ≤ m ∧ m < n ∧ n ≤ t := by
  have hmn : m ≤ n := by
    by_contra hc; rw [Nat.choose_eq_zero_of_lt (by omega)] at h; omega
  have hm0 : m ≠ 0 := by rintro rfl; simp at h; omega
  have hmn' : m ≠ n := by rintro rfl; simp at h; omega
  have hle := le_choose_of_one_le_of_lt (n := n) (m := m) (by omega) (by omega)
  exact ⟨by omega, by omega, by omega⟩

/-- The set of all solutions `(n, m)` to `C(n, m) = t` is finite for `t ≥ 2`. -/
theorem finite_solutions {t : ℕ} (ht : 2 ≤ t) :
    {p : ℕ × ℕ | p.1.choose p.2 = t}.Finite := by
  refine ((Finset.range (t + 1) ×ˢ Finset.range (t + 1)).finite_toSet).subset ?_
  rintro ⟨n, m⟩ h
  obtain ⟨_, h2, h3⟩ := solution_bounds ht h
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
  exact ⟨by omega, by omega⟩

/-- Elementary bound `log 2 ≤ 1` (since `2 ≤ exp 1`). -/
lemma log_two_le_one : log 2 ≤ 1 := by
  simpa [Real.log_exp] using
    Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ exp 1)

/-- From `t = n.choose m` with `t ≥ 2`, we have `log t ≤ n`. -/
lemma log_t_le_n {t n m : ℕ} (ht : 2 ≤ t) (h : n.choose m = t) : log t ≤ (n : ℝ) := by
  have hmn : m ≤ n := (solution_bounds ht h).2.1.le
  have hbin : n.choose m ≤ 2 ^ n :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))).trans_eq
      (Nat.sum_range_choose n)
  have ht_le_pow : (t : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast h ▸ hbin
  have h1 : log t ≤ (n : ℝ) * log 2 :=
    (log_le_log (by positivity) ht_le_pow).trans_eq (log_pow 2 n)
  nlinarith [log_two_le_one, Nat.cast_nonneg (α := ℝ) n]

/-- From `exp((log n)^(2/3 + ε)) ≤ m ≤ log t / log 2`, we obtain an explicit upper bound on
`log n` in terms of `log (log t)` whenever `1 / log 2 ≤ log t`. -/
theorem log_n_le_of_interior {ε : ℝ} (hε : 0 < ε) {t n m : ℕ} (ht : 2 ≤ t)
    (hlogt : (log 2)⁻¹ ≤ log t)
    (h : n.choose m = t) (hm_lo : exp (log n ^ ((2 : ℝ) / 3 + ε)) ≤ (m : ℝ))
    (h2m : 2 * m ≤ n) :
    log n ≤ (2 * log (log t)) ^ ((2 / 3 + ε)⁻¹ : ℝ) := by
  have hlogt_pos : 0 < log t :=
    lt_of_lt_of_le (inv_pos.mpr (log_pos (by norm_num : (1 : ℝ) < 2))) hlogt
  have hmpos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (exp_pos _) hm_lo
  have hle1 : (m : ℝ) ≤ (log t) ^ 2 :=
    (le_log_div_log_two_of_choose_eq ht h h2m).trans
      (by rw [div_eq_mul_inv, sq]; exact mul_le_mul_of_nonneg_left hlogt hlogt_pos.le)
  have hpow : log n ^ ((2 : ℝ) / 3 + ε) ≤ 2 * log (log t) := by
    have hexp_le : log n ^ ((2 : ℝ) / 3 + ε) ≤ log m := by
      simpa [log_exp] using log_le_log (exp_pos _) hm_lo
    exact hexp_le.trans ((log_le_log hmpos hle1).trans_eq (by rw [log_pow]; norm_num))
  have hlogn_nn : 0 ≤ log n := by
    obtain ⟨_, hlt, _⟩ := solution_bounds ht h
    exact log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hα : (0 : ℝ) < 2 / 3 + ε := by linarith
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg hlogn_nn _) hpow (inv_nonneg.mpr hα.le)
  rwa [← Real.rpow_mul hlogn_nn, mul_inv_cancel₀ hα.ne', Real.rpow_one] at hr

/-- Asymptotic domination helper: for any `a < b` and `C`, `C * x ^ a ≤ x ^ b` for all
sufficiently large `x ≥ 1`. -/
lemma mul_rpow_le_rpow_eventually {a b C : ℝ} (hab : a < b) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → C * x ^ a ≤ x ^ b := by
  have hd : 0 < b - a := sub_pos.mpr hab
  refine ⟨max 1 (max C 1 ^ (b - a)⁻¹), le_max_left _ _, fun x hx => ?_⟩
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hx)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _)
    ((le_max_right _ _).trans hx) hd.le
  rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hd.ne', Real.rpow_one] at hpow
  have hC : C ≤ x ^ (b - a) := (le_max_left _ _).trans hpow
  calc C * x ^ a ≤ x ^ (b - a) * x ^ a := by gcongr
    _ = x ^ b := by rw [← Real.rpow_add hxpos]; congr 1; ring

/-- Key distance localization in the interior region (Eq. (1.13) of arXiv:2106.03335):
given `Proposition1_9`, any two solutions `(n, m)` and `(n', m')` in the interior left half with
`m' < m` and `t ≥ t₁` satisfy `(m - m') + (n' - n) ≤ exp((log log t)^(1 - ε'))`. -/
theorem interior_solutions_close (hDist : Proposition1_9)
    {ε ε' : ℝ} (hε : 0 < ε) (_hε1 : ε < 1) (_hε' : 0 < ε')
    (hε'_lt : ε' < ε / ((2 : ℝ) / 3 + ε)) :
    ∃ t₁ : ℕ, ∀ (t n m n' m' : ℕ), t₁ ≤ t →
      n.choose m = t → n'.choose m' = t →
      exp (log n ^ ((2 : ℝ) / 3 + ε)) ≤ (m : ℝ) → 2 * m ≤ n →
      exp (log n' ^ ((2 : ℝ) / 3 + ε)) ≤ (m' : ℝ) → 2 * m' ≤ n' →
      m' < m →
      ((m : ℝ) - m') + ((n' : ℝ) - n) ≤ exp ((log (log t)) ^ (1 - ε')) := by
  have hden : (0 : ℝ) < 2 / 3 + ε := by linarith
  have hfrac : (2 / 3 : ℝ) / (2 / 3 + ε) < 1 - ε' := by
    have : 1 - ε / (2 / 3 + ε) = (2 / 3) / (2 / 3 + ε) := by field_simp; ring
    linarith
  have hgt : (2 / 3 : ℝ) < (1 - ε') * (2 / 3 + ε) := (div_lt_iff₀ hden).mp hfrac
  set δ : ℝ := min (ε / 2) (((1 - ε') * (2 / 3 + ε) - 2 / 3) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  have hθ_lt : (2 / 3 + δ) / (2 / 3 + ε) < 1 - ε' := by
    rw [div_lt_iff₀ hden]; linarith [min_le_right (ε / 2) (((1 - ε') * (2 / 3 + ε) - 2 / 3) / 2)]
  obtain ⟨C, hC_pos, hC⟩ := hDist δ hδ_pos
  obtain ⟨X₁, _, hX₁⟩ := mul_rpow_le_rpow_eventually
    (a := (2 : ℝ) / 3 + δ) (b := (2 : ℝ) / 3 + ε) (C := (2 : ℝ) ^ ((2 : ℝ) / 3 + δ)) (by linarith)
  set θ : ℝ := (2 / 3 + δ) / (2 / 3 + ε)
  set K : ℝ := (3 : ℝ) ^ ((2 : ℝ) / 3 + δ) * (2 : ℝ) ^ θ + |log (2 * C)| + 1
  obtain ⟨X₂, _, hX₂⟩ := mul_rpow_le_rpow_eventually (a := θ) (b := 1 - ε') (C := K) hθ_lt
  set L₀ : ℝ := max (max X₁ (log 2)) 2
  set T₀ : ℝ := max (max (exp (exp (max X₂ 2))) (exp (exp L₀))) (exp (log 2)⁻¹)
  refine ⟨max 2 (⌈T₀⌉₊ + 1), fun t n m n' m' ht hn hn' hm h2m hm' h2m' hlt => ?_⟩
  have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
  have hT₀_le : T₀ ≤ (t : ℝ) :=
    (Nat.le_ceil T₀).trans (by exact_mod_cast (show ⌈T₀⌉₊ ≤ t by
      have := (le_max_right _ _).trans ht; omega))
  have hlogt_ge : (log 2)⁻¹ ≤ log t := by
    simpa [log_exp] using log_le_log (exp_pos _) ((le_max_right _ _).trans hT₀_le)
  have hllt_ge : max X₂ 2 ≤ log (log t) := by
    have h2 : exp (max X₂ 2) ≤ log t := by
      simpa [log_exp] using
        log_le_log (exp_pos _) (((le_max_left _ _).trans (le_max_left _ _)).trans hT₀_le)
    simpa [log_exp] using log_le_log (exp_pos _) h2
  have hllt_ge2 : (2 : ℝ) ≤ log (log t) := (le_max_right _ _).trans hllt_ge
  obtain ⟨hm'_ge1, _, _⟩ := solution_bounds ht2 hn'
  obtain ⟨hm_ge1, _, _⟩ := solution_bounds ht2 hn
  have hnn' : n < n' := lt_of_choose_eq_of_lt hn hn' h2m hlt
  have hlog_n'_ge : L₀ ≤ log n' := by
    have h2 : exp L₀ ≤ log t := by
      simpa [log_exp] using
        log_le_log (exp_pos _) (((le_max_right _ _).trans (le_max_left _ _)).trans hT₀_le)
    simpa [log_exp] using log_le_log (exp_pos _) (h2.trans (log_t_le_n ht2 hn'))
  have hlog_n'_pos : 0 < log n' :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) ((le_max_right _ _).trans hlog_n'_ge)
  have hlog_sum_le : log ((n + n' : ℕ) : ℝ) ≤ 2 * log n' := by
    have hn'pos : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast (show 0 < n' by omega)
    have hsum_pos : (0 : ℝ) < ((n + n' : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + n' by omega)
    have hsum_le : ((n + n' : ℕ) : ℝ) ≤ 2 * (n' : ℝ) := by push_cast; norm_cast; omega
    have hlog2_le : log 2 ≤ log n' :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hlog_n'_ge
    linarith [log_le_log hsum_pos hsum_le, log_mul (by norm_num : (2 : ℝ) ≠ 0) hn'pos.ne']
  have hlog_sum_nn : 0 ≤ log ((n + n' : ℕ) : ℝ) :=
    log_nonneg (by exact_mod_cast (show 1 ≤ n + n' by omega))
  have hpow_le : log ((n + n' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + δ) ≤ log n' ^ ((2 : ℝ) / 3 + ε) := by
    have h1 := Real.rpow_le_rpow hlog_sum_nn hlog_sum_le (by linarith : (0 : ℝ) ≤ 2 / 3 + δ)
    rw [Real.mul_rpow (by norm_num) hlog_n'_pos.le] at h1
    exact h1.trans (hX₁ (log n') (((le_max_left _ _).trans (le_max_left _ _)).trans hlog_n'_ge))
  have hm'_big : exp (log ((n + n' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + δ)) ≤ (m' : ℝ) :=
    (exp_le_exp.mpr hpow_le).trans hm'
  have hm_big : exp (log ((n + n' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + δ)) ≤ (m : ℝ) :=
    hm'_big.trans (by exact_mod_cast hlt.le)
  obtain ⟨hdist_m, hdist_n⟩ := hC t n m n' m' ht2 hn hn' hm_ge1 h2m hm'_ge1 h2m'
  have hdist_n' := hdist_n hm_big hm'_big
  have hm_sub : (m : ℝ) - m' ≤ C * exp (log ((n + n' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + δ)) := by
    have : |(m' : ℝ) - m| = (m : ℝ) - m' := by
      rw [abs_of_nonpos (by linarith [show (m' : ℝ) ≤ m by exact_mod_cast hlt.le])]; ring
    linarith
  have hn_sub : (n' : ℝ) - n ≤ C * exp (log ((n + n' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + δ)) := by
    have : |(n' : ℝ) - n| = (n' : ℝ) - n :=
      abs_of_nonneg (by linarith [show (n : ℝ) ≤ n' by exact_mod_cast hnn'.le])
    linarith
  have hlog_n'_hi := log_n_le_of_interior hε ht2 hlogt_ge hn' hm' h2m'
  have hlog_sum_hi : log ((n + n' : ℕ) : ℝ) ≤ 3 * (2 * log (log t)) ^ ((2 / 3 + ε)⁻¹ : ℝ) := by
    linarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 2 * log (log t)) ((2 / 3 + ε)⁻¹ : ℝ)]
  have hpow_hi : log ((n + n' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + δ) ≤
      (3 : ℝ) ^ ((2 : ℝ) / 3 + δ) * (2 : ℝ) ^ θ * (log (log t)) ^ θ := by
    have h1 := Real.rpow_le_rpow hlog_sum_nn hlog_sum_hi (by linarith : (0 : ℝ) ≤ 2 / 3 + δ)
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by linarith) _),
      ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 2 * log (log t)),
      Real.mul_rpow (by norm_num) (by linarith),
      show (2 / 3 + ε)⁻¹ * (2 / 3 + δ) = θ by simp only [θ, div_eq_mul_inv, mul_comm]] at h1
    linarith
  have hllt_pow_ge1 : (1 : ℝ) ≤ (log (log t)) ^ θ :=
    Real.one_le_rpow (by linarith) (div_nonneg (by linarith) hden.le)
  have hlog_2C : log (2 * C) + log ((n + n' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + δ) ≤
      (log (log t)) ^ (1 - ε') := by
    refine (?_ : _ ≤ K * (log (log t)) ^ θ).trans (hX₂ _ ((le_max_left _ _).trans hllt_ge))
    have h2 : log (2 * C) ≤ (|log (2 * C)| + 1) * (log (log t)) ^ θ :=
      (by linarith only [le_abs_self (log (2 * C))] : log (2 * C) ≤ |log (2 * C)| + 1).trans
        (le_mul_of_one_le_right (by positivity) hllt_pow_ge1)
    have h3 : ((3 : ℝ) ^ ((2 : ℝ) / 3 + δ) * (2 : ℝ) ^ θ + (|log (2 * C)| + 1)) *
        (log (log t)) ^ θ = K * (log (log t)) ^ θ := by simp only [K]; ring
    rw [← h3, add_mul]; linarith only [h2, hpow_hi]
  calc ((m : ℝ) - m') + ((n' : ℝ) - n)
      ≤ 2 * C * exp (log ((n + n' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + δ)) := by linarith
    _ = exp (log (2 * C) + log ((n + n' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + δ)) := by
      rw [Real.exp_add, Real.exp_log (by positivity)]
    _ ≤ exp ((log (log t)) ^ (1 - ε')) := exp_le_exp.mpr hlog_2C

/-- Deduction of `MRSTT` (Theorem 1.3, left half) from `Proposition1_9` and `Proposition1_10`. -/
theorem mrstt_of_propositions (hDist : Proposition1_9) (hKane : Proposition1_10) : MRSTT := by
  intro ε hε hε1
  set ε' : ℝ := ε / (2 * ((2 : ℝ) / 3 + ε))
  have hden : (0 : ℝ) < 2 / 3 + ε := by linarith
  have hε'_pos : 0 < ε' := by positivity
  have hε'_lt : ε' < ε / ((2 : ℝ) / 3 + ε) := by
    simp only [ε']
    have hpos : 0 < ε / ((2 : ℝ) / 3 + ε) := div_pos hε hden
    have heq : ε / (2 * (2 / 3 + ε)) = (ε / (2 / 3 + ε)) / 2 := by field_simp
    linarith
  have hε'_lt1 : ε' < 1 := by
    linarith [(div_lt_one hden).mpr (by linarith : ε < 2 / 3 + ε)]
  obtain ⟨t₁, ht₁⟩ := interior_solutions_close hDist hε hε1 hε'_pos hε'_lt
  obtain ⟨t₂, ht₂⟩ := hKane ε ε' 1 hε hε1 hε'_pos hε'_lt1 zero_lt_one
  refine ⟨max 2 (max t₁ t₂), fun t ht => ?_⟩
  have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
  have htt₁ : t₁ ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have htt₂ : t₂ ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
  set S : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧ exp (log p.1 ^ ((2 : ℝ) / 3 + ε)) ≤ p.2 ∧ 2 * p.2 ≤ p.1}
  have hSfin : S.Finite := (finite_solutions ht2).subset (fun p hp => hp.1)
  rcases S.eq_empty_or_nonempty with hSempty | hSne
  · simp [hSempty]
  · obtain ⟨⟨n, m⟩, hp₀_mem, hp₀_max⟩ :=
      Finset.exists_max_image hSfin.toFinset Prod.snd (by rwa [Set.Finite.toFinset_nonempty])
    have hp₀ : (n, m) ∈ S := (Set.Finite.mem_toFinset hSfin).mp hp₀_mem
    dsimp [S] at hp₀
    set K : Set (ℕ × ℕ) :=
      {p : ℕ × ℕ | p.1.choose p.2 = t ∧ p.2 < m ∧ n < p.1 ∧ 2 * p.2 ≤ p.1 ∧
        ((m : ℝ) - p.2) + ((p.1 : ℝ) - n) ≤ exp (1 * (log (log t)) ^ (1 - ε'))}
    have hKcard : K.ncard ≤ 1 := ht₂ t n m htt₂ hp₀.1 hp₀.2.1 hp₀.2.2
    have hKfin : K.Finite := (finite_solutions ht2).subset (fun p hp => hp.1)
    have hsub : S ⊆ insert (n, m) K := by
      rintro ⟨n', m'⟩ hp; dsimp [S] at hp
      by_cases hmeq : m' = m
      · subst m'; left
        have hm1 : 1 ≤ m := (solution_bounds ht2 hp₀.1).1
        rcases lt_trichotomy n' n with hlt | rfl | hgt
        · exact absurd (choose_strictMono_left hm1 (by omega) hlt) (by omega)
        · rfl
        · exact absurd (choose_strictMono_left hm1 (by omega) hgt) (by omega)
      · right
        have hlt : m' < m :=
          lt_of_le_of_ne (hp₀_max (n', m') ((Set.Finite.mem_toFinset hSfin).mpr hp)) hmeq
        exact ⟨hp.1, hlt, lt_of_choose_eq_of_lt hp₀.1 hp.1 hp₀.2.2 hlt, hp.2.2, by
          simpa [one_mul] using ht₁ t n m n' m' htt₁ hp₀.1 hp.1 hp₀.2.1 hp₀.2.2 hp.2.1 hp.2.2 hlt⟩
    calc S.ncard ≤ (insert (n, m) K).ncard := Set.ncard_le_ncard hsub (hKfin.insert _)
      _ ≤ K.ncard + 1 := Set.ncard_insert_le _ _
      _ ≤ 2 := by omega

/-- Deduction of `Theorem1_3_interior` (at most 4 solutions in the full interior) from `MRSTT`
via Pascal's triangle symmetry `C(n, m) = C(n, n - m)`. -/
theorem theorem1_3_interior_of_mrstt (hM : MRSTT) : Theorem1_3_interior := by
  intro ε hε hε1
  obtain ⟨t₁, ht₁⟩ := hM ε hε hε1
  refine ⟨max 2 t₁, fun t ht => ?_⟩
  have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
  set L : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧ exp (log p.1 ^ ((2 : ℝ) / 3 + ε)) ≤ p.2 ∧ 2 * p.2 ≤ p.1}
  set S : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧ exp (log p.1 ^ ((2 : ℝ) / 3 + ε)) ≤ p.2 ∧
      (p.2 : ℝ) ≤ (p.1 : ℝ) - exp (log p.1 ^ ((2 : ℝ) / 3 + ε))}
  set swap : ℕ × ℕ → ℕ × ℕ := fun p => (p.1, p.1 - p.2)
  have hLfin : L.Finite := (finite_solutions ht2).subset (fun p hp => hp.1)
  have hLcard : L.ncard ≤ 2 := ht₁ t ((le_max_right _ _).trans ht)
  have hsub : S ⊆ L ∪ swap '' L := by
    rintro ⟨n, m⟩ ⟨hch, hm_lo, hm_hi⟩; dsimp at hch hm_lo hm_hi
    by_cases h2m : 2 * m ≤ n
    · exact Or.inl ⟨hch, hm_lo, h2m⟩
    · have hmn : m ≤ n := (solution_bounds ht2 hch).2.1.le
      exact Or.inr ⟨(n, n - m),
        ⟨by dsimp; rwa [Nat.choose_symm hmn],
         by dsimp; rw [Nat.cast_sub hmn]; linarith,
         by dsimp; omega⟩,
        by simp only [swap, Prod.mk.injEq, true_and]; omega⟩
  calc S.ncard ≤ (L ∪ swap '' L).ncard :=
        Set.ncard_le_ncard hsub (hLfin.union (hLfin.image swap))
    _ ≤ L.ncard + (swap '' L).ncard := Set.ncard_union_le L (swap '' L)
    _ ≤ L.ncard + L.ncard := Nat.add_le_add_left (Set.ncard_image_le hLfin) _
    _ ≤ 4 := by omega

/-- Deduction of `Theorem1_3_smaller` (at most 1 solution in the smaller interior region) from
`Proposition1_9` and `Proposition1_10_ratio`. -/
theorem theorem1_3_smaller_of_propositions (hDist : Proposition1_9)
    (hRatio : Proposition1_10_ratio) : Theorem1_3_smaller := by
  intro ε ε' hε hε1 hε' hε'_lt
  set ε'' : ℝ := (ε' + ε / ((2 : ℝ) / 3 + ε)) / 2
  have hden : (0 : ℝ) < 2 / 3 + ε := by linarith
  have hε'_lt_ε'' : ε' < ε'' := by simp only [ε'']; linarith
  have hε''_pos : 0 < ε'' := hε'.trans hε'_lt_ε''
  have hε''_lt : ε'' < ε / ((2 : ℝ) / 3 + ε) := by simp only [ε'']; linarith
  have hε''_lt1 : ε'' < 1 := by
    linarith [(div_lt_one hden).mpr (by linarith : ε < 2 / 3 + ε)]
  obtain ⟨t₁, ht₁⟩ := interior_solutions_close hDist hε hε1 hε''_pos hε''_lt
  obtain ⟨t₂, ht₂⟩ := hRatio ε ε' ε'' 1 hε hε1 hε' hε'_lt_ε'' hε''_lt1 zero_lt_one
  set T₂ : ℝ := exp (exp (max 2 (log 2 ^ (1 - ε')⁻¹)))
  refine ⟨max 2 (max (max t₁ t₂) (⌈T₂⌉₊ + 1)), fun t ht => ?_⟩
  have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
  have htt₁ : t₁ ≤ t :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans ht
  have htt₂ : t₂ ≤ t :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans ht
  have hT₂_le : T₂ ≤ (t : ℝ) := (Nat.le_ceil T₂).trans (by exact_mod_cast (show ⌈T₂⌉₊ ≤ t by
    have := ((le_max_right _ _).trans (le_max_right _ _)).trans ht; omega))
  set S : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧ exp (log p.1 ^ ((2 : ℝ) / 3 + ε)) ≤ p.2 ∧
      (p.2 : ℝ) ≤ (p.1 : ℝ) / exp (log p.1 ^ (1 - ε'))}
  have hSfin : S.Finite := (finite_solutions ht2).subset (fun p hp => hp.1)
  have h2m_of_mem : ∀ p ∈ S, 2 * p.2 ≤ p.1 := by
    rintro ⟨n, m⟩ ⟨hch, _, hm_hi⟩; dsimp at hch hm_hi
    have h1 : exp (max 2 (log 2 ^ (1 - ε')⁻¹)) ≤ log t := by
      simpa [log_exp] using log_le_log (exp_pos _) hT₂_le
    have hlogn_ge : max 2 (log 2 ^ (1 - ε')⁻¹) ≤ log n := by
      simpa [log_exp] using log_le_log (exp_pos _) (h1.trans (log_t_le_n ht2 hch))
    have h1e : 0 < 1 - ε' := by linarith
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg (log_nonneg (by norm_num)) _)
      ((le_max_right _ _).trans hlogn_ge) h1e.le
    rw [← Real.rpow_mul (log_nonneg (by norm_num)), inv_mul_cancel₀ h1e.ne', Real.rpow_one] at hr
    have hexp_ge2 : (2 : ℝ) ≤ exp (log n ^ (1 - ε')) :=
      (exp_log (by norm_num : (0 : ℝ) < 2)).symm.trans_le (exp_le_exp.mpr hr)
    have hdiv : (n : ℝ) / exp (log n ^ (1 - ε')) ≤ (n : ℝ) / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hexp_ge2
    exact_mod_cast (show (2 : ℝ) * m ≤ n by linarith)
  have hlt_absurd : ∀ {n₁ m₁ n₂ m₂ : ℕ}, (n₁, m₁) ∈ S → (n₂, m₂) ∈ S → m₁ < m₂ → False := by
    intro n₁ m₁ n₂ m₂ hp₁ hp₂ hlt
    have h2m₁ := h2m_of_mem (n₁, m₁) hp₁; have h2m₂ := h2m_of_mem (n₂, m₂) hp₂
    dsimp [S] at hp₁ hp₂ h2m₁ h2m₂
    have hn₂n₁ := lt_of_choose_eq_of_lt hp₂.1 hp₁.1 h2m₂ hlt
    have hclose := ht₁ t n₂ m₂ n₁ m₁ htt₁ hp₂.1 hp₁.1 hp₂.2.1 h2m₂ hp₁.2.1 h2m₁ hlt
    have hn_sub : (n₁ : ℝ) - n₂ ≤ exp (1 * (log (log t)) ^ (1 - ε'')) := by
      have hm_nn : (0 : ℝ) ≤ (m₂ : ℝ) - m₁ := by
        linarith [show (m₁ : ℝ) ≤ m₂ by exact_mod_cast hlt.le]
      simpa [one_mul] using (le_add_of_nonneg_left hm_nn).trans hclose
    linarith [ht₂ t n₂ m₂ n₁ m₁ htt₂ hp₂.1 hp₁.1 hp₂.2.1 h2m₂ hp₁.2.1 h2m₁ hlt hn₂n₁ hn_sub,
      hp₂.2.2]
  refine (Set.ncard_le_one hSfin).mpr fun ⟨n₁, m₁⟩ hp₁ ⟨n₂, m₂⟩ hp₂ => ?_
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · exact (hlt_absurd hp₁ hp₂ hlt).elim
  · have hm₁1 : 1 ≤ m₁ := (solution_bounds ht2 hp₁.1).1
    have h2m₁ := h2m_of_mem (n₁, m₁) hp₁; have h2m₂ := h2m_of_mem (n₂, m₁) hp₂
    dsimp [S] at hp₁ hp₂ h2m₁ h2m₂
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    · exact absurd (choose_strictMono_left hm₁1 (by omega) hlt) (by omega)
    · rfl
    · exact absurd (choose_strictMono_left hm₁1 (by omega) hgt) (by omega)
  · exact (hlt_absurd hp₂ hp₁ hgt).elim

/-- Deduction of full **Theorem 1.3** from Propositions 1.9 and 1.10. -/
theorem theorem1_3_of_propositions (hDist : Proposition1_9) (hKane : Proposition1_10)
    (hRatio : Proposition1_10_ratio) : Theorem1_3 :=
  let hM := mrstt_of_propositions hDist hKane
  ⟨hM, theorem1_3_interior_of_mrstt hM, theorem1_3_smaller_of_propositions hDist hRatio⟩

end SingmastersConjecture
