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

This module proves that Propositions 1.9 and 1.10 (together with `Proposition1_10_ratio`, all
proved in Sections 2–4) imply full **Theorem 1.3** of Matomäki–Radziwiłł–Shao–Tao–Teräväinen
(arXiv:2106.03335), including the exact `MRSTT` bound matching `benwh1/singmaster-bound`.
-/

@[expose] public section

open Real Filter

namespace SingmastersConjecture

/-! ## Elementary Binomial Bounds -/

/-- For every `m : ℕ`, `2 ^ m ≤ (2 * m).choose m`. -/
theorem two_pow_le_centralBinom (m : ℕ) : 2 ^ m ≤ (2 * m).choose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmul : (m + 1) * (2 * (m + 1)).choose (m + 1) =
        2 * (2 * m + 1) * (2 * m).choose m := by
      have h1 := Nat.add_one_mul_choose_eq (2 * m + 1) m
      have h2 := Nat.add_one_mul_choose_eq (2 * m) m
      have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
        have h := Nat.choose_symm (n := 2 * m + 1) (k := m) (by omega)
        have hsub : 2 * m + 1 - m = m + 1 := by omega
        rwa [hsub] at h
      have h3 : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
      rw [h3]
      nlinarith
    have hge : 2 * (m + 1) * (2 * m).choose m ≤ 2 * (2 * m + 1) * (2 * m).choose m := by
      gcongr
      omega
    have hstep : 2 * (2 * m).choose m ≤ (2 * (m + 1)).choose (m + 1) := by
      nlinarith
    calc 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      _ ≤ 2 * (2 * m).choose m := by omega
      _ ≤ (2 * (m + 1)).choose (m + 1) := hstep

/-- For any solution `C(n, m) = t` in the left half `2 * m ≤ n`, `2 ^ m ≤ t`. -/
theorem two_pow_le_of_choose_eq {t n m : ℕ} (h : n.choose m = t) (hle : 2 * m ≤ n) :
    2 ^ m ≤ t := by
  calc 2 ^ m ≤ (2 * m).choose m := two_pow_le_centralBinom m
    _ ≤ n.choose m := Nat.choose_le_choose m hle
    _ = t := h

/-- Elementary upper bound `m ≤ log t / log 2` for left-half solutions. -/
theorem le_log_div_log_two_of_choose_eq {t n m : ℕ} (ht : 2 ≤ t)
    (h : n.choose m = t) (hle : 2 * m ≤ n) :
    (m : ℝ) ≤ log t / log 2 := by
  have h2 : (2 : ℝ) ^ m ≤ (t : ℝ) := by exact_mod_cast two_pow_le_of_choose_eq h hle
  have htpos : (0 : ℝ) < (t : ℝ) := by positivity
  have hlog : (m : ℝ) * log 2 ≤ log t := by
    calc (m : ℝ) * log 2 = log ((2 : ℝ) ^ m) := by rw [log_pow]
      _ ≤ log t := log_le_log (by positivity) h2
  exact (le_div_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))).mpr hlog

/-- For fixed `1 ≤ m`, `n ↦ n.choose m` is strictly increasing for `n ≥ m`. -/
theorem choose_strictMono_left {m n₁ n₂ : ℕ} (hm : 1 ≤ m) (hn₁ : m ≤ n₁) (h : n₁ < n₂) :
    n₁.choose m < n₂.choose m := by
  obtain ⟨k, rfl⟩ : ∃ k, n₂ = n₁ + k + 1 := ⟨n₂ - n₁ - 1, by omega⟩
  induction k with
  | zero =>
    simp only [add_zero]
    have hstep : (n₁ + 1).choose m = n₁.choose (m - 1) + n₁.choose m := by
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      simp [Nat.choose_succ_succ']
    have hpos : 0 < n₁.choose (m - 1) := Nat.choose_pos (by omega)
    omega
  | succ k ih =>
    have h1 : n₁.choose m < (n₁ + k + 1).choose m := ih (by omega)
    have h2 : (n₁ + k + 1).choose m ≤ (n₁ + (k + 1) + 1).choose m :=
      Nat.choose_le_choose m (by omega)
    omega

/-- For fixed `n`, `k ↦ n.choose k` is strictly increasing on `0 ≤ k ≤ n / 2`. -/
theorem choose_strictMono_right_half {n a b : ℕ} (hab : a < b) (h2b : 2 * b ≤ n) :
    n.choose a < n.choose b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hstep : n.choose b < n.choose (b + 1) := by
      have hmul := Nat.choose_succ_right_eq n b
      have hpos : 0 < n.choose b := Nat.choose_pos (by omega)
      have hlt2 : b + 1 < n - b := by omega
      nlinarith
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hab) with hlt | rfl
    · exact lt_trans (ih hlt (by omega)) hstep
    · exact hstep

/-- In the left half `2 * m ≤ n`, if `m' < m` and `n'.choose m' = n.choose m`, then `n < n'`. -/
theorem lt_of_choose_eq_of_lt {t n m n' m' : ℕ}
    (hn : n.choose m = t) (hn' : n'.choose m' = t)
    (h2m : 2 * m ≤ n) (hlt : m' < m) :
    n < n' := by
  by_contra hle
  push Not at hle
  have h1 : n'.choose m' ≤ n.choose m' := Nat.choose_le_choose m' hle
  have h2 : n.choose m' < n.choose m := choose_strictMono_right_half hlt h2m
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
    · have h1 : n ≤ n.choose j := ih hj (by omega)
      have h2 : 0 < n.choose (j + 1) := Nat.choose_pos (by omega)
      omega

/-- Every solution of `n.choose m = t` with `t ≥ 2` satisfies `1 ≤ m`, `m < n`, and `n ≤ t`. -/
theorem solution_bounds {t n m : ℕ} (ht : 2 ≤ t) (h : n.choose m = t) :
    1 ≤ m ∧ m < n ∧ n ≤ t := by
  have hmn : m ≤ n := by
    by_contra hc
    rw [Nat.choose_eq_zero_of_lt (by omega)] at h
    omega
  have hm0 : m ≠ 0 := by rintro rfl; simp at h; omega
  have hmn' : m ≠ n := by rintro rfl; simp at h; omega
  have hle : n ≤ n.choose m := le_choose_of_one_le_of_lt (by omega) (by omega)
  exact ⟨by omega, by omega, by omega⟩

/-- The set of all solutions `(n, m)` to `C(n, m) = t` is finite for `t ≥ 2`. -/
theorem finite_solutions {t : ℕ} (ht : 2 ≤ t) :
    {p : ℕ × ℕ | p.1.choose p.2 = t}.Finite := by
  refine ((Finset.range (t + 1) ×ˢ Finset.range (t + 1)).finite_toSet).subset ?_
  rintro ⟨n, m⟩ h
  simp only [Set.mem_ofPred_eq] at h
  obtain ⟨_, h2, h3⟩ := solution_bounds ht h
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
  exact ⟨by omega, by omega⟩

/-- Elementary bound `log 2 ≤ 1` (since `2 ≤ exp 1`). -/
lemma log_two_le_one : log 2 ≤ 1 := by
  have h : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  simpa [Real.log_exp] using Real.log_le_log (by norm_num) h

/-- From `t = n.choose m` with `t ≥ 2`, we have `log t ≤ n`. -/
lemma log_t_le_n {t n m : ℕ} (ht : 2 ≤ t) (h : n.choose m = t) : log t ≤ (n : ℝ) := by
  have hmn : m ≤ n := (solution_bounds ht h).2.1.le
  have ht_le_pow : (t : ℝ) ≤ (2 : ℝ) ^ n := by
    have hbin : n.choose m ≤ 2 ^ n := by
      have hmem : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      calc n.choose m ≤ ∑ k ∈ Finset.range (n + 1), n.choose k :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
        _ = 2 ^ n := Nat.sum_range_choose n
    exact_mod_cast h ▸ hbin
  have h1 : log t ≤ (n : ℝ) * log 2 := by
    calc log t ≤ log ((2 : ℝ) ^ n) := log_le_log (by positivity) ht_le_pow
      _ = (n : ℝ) * log 2 := by rw [log_pow]
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith [log_two_le_one]

/-- From `exp((log n)^(2/3 + ε)) ≤ m ≤ log t / log 2`, we obtain an explicit upper bound on
`log n` in terms of `log (log t)` whenever `1 / log 2 ≤ log t`. -/
theorem log_n_le_of_interior {ε : ℝ} (hε : 0 < ε) {t n m : ℕ} (ht : 2 ≤ t)
    (hlogt : (log 2)⁻¹ ≤ log t)
    (h : n.choose m = t) (hm_lo : exp (log n ^ ((2 : ℝ) / 3 + ε)) ≤ (m : ℝ))
    (h2m : 2 * m ≤ n) :
    log n ≤ (2 * log (log t)) ^ ((2 / 3 + ε)⁻¹ : ℝ) := by
  have hm_hi : (m : ℝ) ≤ log t / log 2 := le_log_div_log_two_of_choose_eq ht h h2m
  have hlog2_pos : 0 < log 2 := log_pos (by norm_num : (1 : ℝ) < 2)
  have hlogt_pos : 0 < log t := lt_of_lt_of_le (inv_pos.mpr hlog2_pos) hlogt
  have hlogm_le : log m ≤ 2 * log (log t) := by
    have hmpos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (exp_pos _) hm_lo
    have hdiv : log t / log 2 ≤ (log t) ^ 2 := by
      rw [div_eq_mul_inv, sq]
      exact mul_le_mul_of_nonneg_left hlogt hlogt_pos.le
    have hle1 : (m : ℝ) ≤ (log t) ^ 2 := le_trans hm_hi hdiv
    calc log m ≤ log ((log t) ^ 2) := log_le_log hmpos hle1
      _ = 2 * log (log t) := by rw [log_pow]; norm_num
  have hexp_le : log n ^ ((2 : ℝ) / 3 + ε) ≤ log m := by
    have := log_le_log (exp_pos _) hm_lo
    rwa [log_exp] at this
  have hpow : log n ^ ((2 : ℝ) / 3 + ε) ≤ 2 * log (log t) := le_trans hexp_le hlogm_le
  have hlogn_nn : 0 ≤ log n := by
    obtain ⟨_, hlt, _⟩ := solution_bounds ht h
    exact log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hα : (0 : ℝ) < 2 / 3 + ε := by linarith
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg hlogn_nn _) hpow (inv_nonneg.mpr hα.le)
  rw [← Real.rpow_mul hlogn_nn, mul_inv_cancel₀ hα.ne', Real.rpow_one] at hr
  exact hr

/-- Asymptotic domination helper: for any `a < b` and `C`, `C * x ^ a ≤ x ^ b` for all
sufficiently large `x ≥ 1`. -/
lemma mul_rpow_le_rpow_eventually {a b C : ℝ} (hab : a < b) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → C * x ^ a ≤ x ^ b := by
  have hd : 0 < b - a := sub_pos.mpr hab
  refine ⟨max 1 (max C 1 ^ (b - a)⁻¹), le_max_left _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hxpos : 0 < x := by linarith
  have h1 : max C 1 ^ (b - a)⁻¹ ≤ x := le_trans (le_max_right _ _) hx
  have h2 : max C 1 ≤ x ^ (b - a) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h1 hd.le
    rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hd.ne', Real.rpow_one] at hpow
  have hC : C ≤ x ^ (b - a) := le_trans (le_max_left _ _) h2
  calc C * x ^ a ≤ x ^ (b - a) * x ^ a := by gcongr
    _ = x ^ ((b - a) + a) := (Real.rpow_add hxpos _ _).symm
    _ = x ^ b := by congr 1; ring

/-- Key distance localization in the interior region (Eq. (1.13) of arXiv:2106.03335):
given `Proposition1_9`, for any `0 < ε < 1` and `0 < ε' < ε / (2/3 + ε)`, there exists `t₁`
such that any two solutions `(n, m)` and `(n', m')` in the interior left half with `m' < m`
and `t ≥ t₁` satisfy `(m - m') + (n' - n) ≤ exp((log log t)^(1 - ε'))`. -/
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
  set δ : ℝ := min (ε / 2) (((1 - ε') * (2 / 3 + ε) - 2 / 3) / 2)
  have hδ_pos : 0 < δ := by
    apply lt_min (by linarith)
    have : (2 / 3 : ℝ) < (1 - ε') * (2 / 3 + ε) := (div_lt_iff₀ hden).mp hfrac
    linarith
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hθ_lt : (2 / 3 + δ) / (2 / 3 + ε) < 1 - ε' := by
    rw [div_lt_iff₀ hden]
    have hle : δ ≤ ((1 - ε') * (2 / 3 + ε) - 2 / 3) / 2 := min_le_right _ _
    have hgt : (2 / 3 : ℝ) < (1 - ε') * (2 / 3 + ε) := (div_lt_iff₀ hden).mp hfrac
    linarith
  obtain ⟨C, hC_pos, hC⟩ := hDist δ hδ_pos
  obtain ⟨X₁, _, hX₁⟩ := mul_rpow_le_rpow_eventually
    (a := (2 : ℝ) / 3 + δ) (b := (2 : ℝ) / 3 + ε) (C := (2 : ℝ) ^ ((2 : ℝ) / 3 + δ))
    (by linarith)
  set θ : ℝ := (2 / 3 + δ) / (2 / 3 + ε)
  set K : ℝ := (3 : ℝ) ^ ((2 : ℝ) / 3 + δ) * (2 : ℝ) ^ θ + |log (2 * C)| + 1
  obtain ⟨X₂, _, hX₂⟩ := mul_rpow_le_rpow_eventually (a := θ) (b := 1 - ε') (C := K) hθ_lt
  set L₀ : ℝ := max (max X₁ (log 2)) 2
  set T₀ : ℝ := max (max (exp (exp (max X₂ 2))) (exp (exp L₀))) (exp (log 2)⁻¹)
  refine ⟨max 2 (⌈T₀⌉₊ + 1), fun t n m n' m' ht hn hn' hm h2m hm' h2m' hlt => ?_⟩
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
  have hT₀_le : T₀ ≤ (t : ℝ) := by
    have : (⌈T₀⌉₊ : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast (show ⌈T₀⌉₊ ≤ t by have := le_trans (le_max_right _ _) ht; omega)
    exact le_trans (Nat.le_ceil T₀) this
  have hlogt_ge : (log 2)⁻¹ ≤ log t := by
    have h1 : exp (log 2)⁻¹ ≤ (t : ℝ) := le_trans (le_max_right _ _) hT₀_le
    simpa [log_exp] using log_le_log (exp_pos _) h1
  have hllt_ge : max X₂ 2 ≤ log (log t) := by
    have h1 : exp (exp (max X₂ 2)) ≤ (t : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT₀_le
    have h2 : exp (max X₂ 2) ≤ log t := by
      simpa [log_exp] using log_le_log (exp_pos _) h1
    simpa [log_exp] using log_le_log (exp_pos _) h2
  have hllt_ge2 : (2 : ℝ) ≤ log (log t) := le_trans (le_max_right _ _) hllt_ge
  have hllt_geX₂ : X₂ ≤ log (log t) := le_trans (le_max_left _ _) hllt_ge
  obtain ⟨hm'_ge1, _, _⟩ := solution_bounds ht2 hn'
  obtain ⟨hm_ge1, _, _⟩ := solution_bounds ht2 hn
  have hnn' : n < n' := lt_of_choose_eq_of_lt hn hn' h2m hlt
  have hlog_n'_ge : L₀ ≤ log n' := by
    have h1 : exp (exp L₀) ≤ (t : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT₀_le
    have h2 : exp L₀ ≤ log t := by
      simpa [log_exp] using log_le_log (exp_pos _) h1
    have h3 : exp L₀ ≤ (n' : ℝ) := le_trans h2 (log_t_le_n ht2 hn')
    simpa [log_exp] using log_le_log (exp_pos _) h3
  have hlog_n'_pos : 0 < log n' :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_trans (le_max_right _ _) hlog_n'_ge)
  have hsum_le : ((n + n' : ℕ) : ℝ) ≤ 2 * (n' : ℝ) := by
    push_cast; norm_cast; omega
  have hlog_sum_le : log ((n + n' : ℕ) : ℝ) ≤ 2 * log n' := by
    have hn'pos : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast (show 0 < n' by omega)
    have hsum_pos : (0 : ℝ) < ((n + n' : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + n' by omega)
    calc log ((n + n' : ℕ) : ℝ) ≤ log (2 * (n' : ℝ)) := log_le_log hsum_pos hsum_le
      _ = log 2 + log n' := log_mul (by norm_num) hn'pos.ne'
      _ ≤ log n' + log n' := by
        have : log 2 ≤ log n' :=
          le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlog_n'_ge
        linarith
      _ = 2 * log n' := by ring
  have hlog_sum_nn : 0 ≤ log ((n + n' : ℕ) : ℝ) :=
    log_nonneg (by exact_mod_cast (show 1 ≤ n + n' by omega))
  have hpow_le : log ((n + n' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + δ) ≤
      log n' ^ ((2 : ℝ) / 3 + ε) := by
    have h1 : log ((n + n' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + δ) ≤
        (2 * log n') ^ ((2 : ℝ) / 3 + δ) :=
      Real.rpow_le_rpow hlog_sum_nn hlog_sum_le (by linarith)
    rw [Real.mul_rpow (by norm_num) hlog_n'_pos.le] at h1
    have hX1_le : X₁ ≤ log n' :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlog_n'_ge
    exact le_trans h1 (hX₁ (log n') hX1_le)
  have hm'_big : exp (log ((n + n' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + δ)) ≤ (m' : ℝ) :=
    le_trans (exp_le_exp.mpr hpow_le) hm'
  have hm_big : exp (log ((n + n' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + δ)) ≤ (m : ℝ) :=
    le_trans hm'_big (by exact_mod_cast hlt.le)
  obtain ⟨hdist_m, hdist_n⟩ := hC t n m n' m' ht2 hn hn' hm_ge1 h2m hm'_ge1 h2m'
  have hdist_n' := hdist_n hm_big hm'_big
  have hm_sub : (m : ℝ) - m' ≤ C * exp (log ((n + n' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + δ)) := by
    have : |(m' : ℝ) - m| = (m : ℝ) - m' := by
      rw [abs_of_nonpos]
      · ring
      · have : (m' : ℝ) ≤ (m : ℝ) := by exact_mod_cast hlt.le
        linarith
    linarith
  have hn_sub : (n' : ℝ) - n ≤ C * exp (log ((n + n' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + δ)) := by
    have : |(n' : ℝ) - n| = (n' : ℝ) - n := by
      rw [abs_of_nonneg]
      have : (n : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hnn'.le
      linarith
    linarith
  have hlog_n'_hi : log n' ≤ (2 * log (log t)) ^ ((2 / 3 + ε)⁻¹ : ℝ) :=
    log_n_le_of_interior hε ht2 hlogt_ge hn' hm' h2m'
  have hlog_sum_hi : log ((n + n' : ℕ) : ℝ) ≤ 3 * (2 * log (log t)) ^ ((2 / 3 + ε)⁻¹ : ℝ) := by
    linarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 2 * log (log t)) ((2 / 3 + ε)⁻¹ : ℝ)]
  have hpow_hi : log ((n + n' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + δ) ≤
      (3 : ℝ) ^ ((2 : ℝ) / 3 + δ) * (2 : ℝ) ^ θ * (log (log t)) ^ θ := by
    have h1 := Real.rpow_le_rpow hlog_sum_nn hlog_sum_hi (by linarith : (0 : ℝ) ≤ 2 / 3 + δ)
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by linarith) _),
      ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 2 * log (log t)),
      Real.mul_rpow (by norm_num) (by linarith)] at h1
    have hexp : (2 / 3 + ε)⁻¹ * (2 / 3 + δ) = θ := by
      simp only [θ, div_eq_mul_inv, mul_comm]
    rw [hexp] at h1
    linarith
  have hllt_pow_ge1 : (1 : ℝ) ≤ (log (log t)) ^ θ := by
    have hθ_nn : 0 ≤ θ := div_nonneg (by linarith) hden.le
    exact Real.one_le_rpow (by linarith) hθ_nn
  have hlog_2C : log (2 * C) + log ((n + n' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + δ) ≤
      (log (log t)) ^ (1 - ε') := by
    have hK_le : log (2 * C) + log ((n + n' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + δ) ≤
        K * (log (log t)) ^ θ := by
      have h1 : log (2 * C) ≤ |log (2 * C)| + 1 := by linarith only [le_abs_self (log (2 * C))]
      have h2 : log (2 * C) ≤ (|log (2 * C)| + 1) * (log (log t)) ^ θ :=
        le_trans h1 (le_mul_of_one_le_right (by positivity) hllt_pow_ge1)
      have h3 : ((3 : ℝ) ^ ((2 : ℝ) / 3 + δ) * (2 : ℝ) ^ θ + (|log (2 * C)| + 1)) *
          (log (log t)) ^ θ = K * (log (log t)) ^ θ := by simp only [K]; ring
      rw [← h3, add_mul]
      linarith only [h2, hpow_hi]
    exact le_trans hK_le (hX₂ (log (log t)) hllt_geX₂)
  calc ((m : ℝ) - m') + ((n' : ℝ) - n)
      ≤ 2 * C * exp (log ((n + n' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + δ)) := by linarith
    _ = exp (log (2 * C) + log ((n + n' : ℕ) : ℝ) ^ ((2 : ℝ) / 3 + δ)) := by
      rw [Real.exp_add, Real.exp_log (by positivity)]
    _ ≤ exp ((log (log t)) ^ (1 - ε')) := exp_le_exp.mpr hlog_2C

/-! ## Deduction of Theorem 1.3 -/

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
    have : ε / ((2 : ℝ) / 3 + ε) < 1 := (div_lt_one hden).mpr (by linarith)
    linarith
  obtain ⟨t₁, ht₁⟩ := interior_solutions_close hDist hε hε1 hε'_pos hε'_lt
  obtain ⟨t₂, ht₂⟩ := hKane ε ε' 1 hε hε1 hε'_pos hε'_lt1 zero_lt_one
  refine ⟨max 2 (max t₁ t₂), fun t ht => ?_⟩
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
  have htt₁ : t₁ ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have htt₂ : t₂ ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
  set S : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧ exp (log p.1 ^ ((2 : ℝ) / 3 + ε)) ≤ p.2 ∧ 2 * p.2 ≤ p.1}
  have hSfin : S.Finite := (finite_solutions ht2).subset (fun p hp => hp.1)
  rcases S.eq_empty_or_nonempty with hSempty | hSne
  · simp [hSempty]
  · have hne_fin : hSfin.toFinset.Nonempty := by
      rwa [Set.Finite.toFinset_nonempty]
    obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := Finset.exists_max_image hSfin.toFinset Prod.snd hne_fin
    have hp₀ : p₀ ∈ S := (Set.Finite.mem_toFinset hSfin).mp hp₀_mem
    rcases p₀ with ⟨n, m⟩
    dsimp [S] at hp₀
    set K : Set (ℕ × ℕ) :=
      {p : ℕ × ℕ | p.1.choose p.2 = t ∧ p.2 < m ∧ n < p.1 ∧ 2 * p.2 ≤ p.1 ∧
        ((m : ℝ) - p.2) + ((p.1 : ℝ) - n) ≤ exp (1 * (log (log t)) ^ (1 - ε'))}
    have hKcard : K.ncard ≤ 1 := ht₂ t n m htt₂ hp₀.1 hp₀.2.1 hp₀.2.2
    have hKfin : K.Finite := (finite_solutions ht2).subset (fun p hp => hp.1)
    have hsub : S ⊆ insert (n, m) K := by
      intro p hp
      rcases p with ⟨n', m'⟩
      dsimp [S] at hp
      by_cases hmeq : m' = m
      · subst m'
        left
        have hm1 : 1 ≤ m := (solution_bounds ht2 hp₀.1).1
        have hneq : n' = n := by
          rcases lt_trichotomy n' n with hlt | heq | hgt
          · have := choose_strictMono_left hm1 (by omega) hlt
            omega
          · exact heq
          · have := choose_strictMono_left hm1 (by omega) hgt
            omega
        subst hneq
        rfl
      · right
        have hle : m' ≤ m := hp₀_max (n', m') ((Set.Finite.mem_toFinset hSfin).mpr hp)
        have hlt : m' < m := lt_of_le_of_ne hle hmeq
        have hnn' : n < n' := lt_of_choose_eq_of_lt hp₀.1 hp.1 hp₀.2.2 hlt
        have hclose := ht₁ t n m n' m' htt₁ hp₀.1 hp.1 hp₀.2.1 hp₀.2.2 hp.2.1 hp.2.2 hlt
        refine ⟨hp.1, hlt, hnn', hp.2.2, ?_⟩
        simpa [one_mul] using hclose
    calc S.ncard ≤ (insert (n, m) K).ncard := Set.ncard_le_ncard hsub (hKfin.insert _)
      _ ≤ K.ncard + 1 := Set.ncard_insert_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add_right hKcard 1
      _ = 2 := by norm_num

/-- Deduction of `Theorem1_3_interior` (at most 4 solutions in the full interior) from `MRSTT`
via Pascal's triangle symmetry `C(n, m) = C(n, n - m)`. -/
theorem theorem1_3_interior_of_mrstt (hM : MRSTT) : Theorem1_3_interior := by
  intro ε hε hε1
  obtain ⟨t₁, ht₁⟩ := hM ε hε hε1
  refine ⟨max 2 t₁, fun t ht => ?_⟩
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
  have htt₁ : t₁ ≤ t := le_trans (le_max_right _ _) ht
  set L : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧ exp (log p.1 ^ ((2 : ℝ) / 3 + ε)) ≤ p.2 ∧ 2 * p.2 ≤ p.1}
  set S : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧ exp (log p.1 ^ ((2 : ℝ) / 3 + ε)) ≤ p.2 ∧
      (p.2 : ℝ) ≤ (p.1 : ℝ) - exp (log p.1 ^ ((2 : ℝ) / 3 + ε))}
  set swap : ℕ × ℕ → ℕ × ℕ := fun p => (p.1, p.1 - p.2)
  have hLfin : L.Finite := (finite_solutions ht2).subset (fun p hp => hp.1)
  have hLcard : L.ncard ≤ 2 := ht₁ t htt₁
  have hsub : S ⊆ L ∪ swap '' L := by
    rintro ⟨n, m⟩ ⟨hch, hm_lo, hm_hi⟩
    dsimp at hch hm_lo hm_hi
    by_cases h2m : 2 * m ≤ n
    · left
      exact ⟨hch, hm_lo, h2m⟩
    · right
      have hmn : m ≤ n := (solution_bounds ht2 hch).2.1.le
      refine ⟨(n, n - m), ?_, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · dsimp; rwa [Nat.choose_symm hmn]
        · dsimp
          have hsub_cast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hmn
          rw [hsub_cast]
          linarith
        · dsimp; omega
      · simp only [swap, Prod.mk.injEq, true_and]
        omega
  calc S.ncard ≤ (L ∪ swap '' L).ncard :=
        Set.ncard_le_ncard hsub (hLfin.union (hLfin.image swap))
    _ ≤ L.ncard + (swap '' L).ncard := Set.ncard_union_le L (swap '' L)
    _ ≤ L.ncard + L.ncard := Nat.add_le_add_left (Set.ncard_image_le hLfin) _
    _ ≤ 2 + 2 := Nat.add_le_add hLcard hLcard
    _ = 4 := by norm_num

/-- Deduction of `Theorem1_3_smaller` (at most 1 solution in the smaller interior region) from
`Proposition1_9` and `Proposition1_10_ratio`. -/
theorem theorem1_3_smaller_of_propositions (hDist : Proposition1_9)
    (hRatio : Proposition1_10_ratio) : Theorem1_3_smaller := by
  intro ε ε' hε hε1 hε' hε'_lt
  set ε'' : ℝ := (ε' + ε / ((2 : ℝ) / 3 + ε)) / 2
  have hden : (0 : ℝ) < 2 / 3 + ε := by linarith
  have hε'_lt_ε'' : ε' < ε'' := by simp only [ε'']; linarith
  have hε''_pos : 0 < ε'' := lt_trans hε' hε'_lt_ε''
  have hε''_lt : ε'' < ε / ((2 : ℝ) / 3 + ε) := by simp only [ε'']; linarith
  have hε''_lt1 : ε'' < 1 := by
    have : ε / ((2 : ℝ) / 3 + ε) < 1 := (div_lt_one hden).mpr (by linarith)
    linarith
  obtain ⟨t₁, ht₁⟩ := interior_solutions_close hDist hε hε1 hε''_pos hε''_lt
  obtain ⟨t₂, ht₂⟩ := hRatio ε ε' ε'' 1 hε hε1 hε' hε'_lt_ε'' hε''_lt1 zero_lt_one
  set T₂ : ℝ := exp (exp (max 2 (log 2 ^ (1 - ε')⁻¹)))
  refine ⟨max 2 (max (max t₁ t₂) (⌈T₂⌉₊ + 1)), fun t ht => ?_⟩
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
  have htt₁ : t₁ ≤ t :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)) |>.trans ht
  have htt₂ : t₂ ≤ t :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)) |>.trans ht
  have hT₂_le : T₂ ≤ (t : ℝ) := by
    have : (⌈T₂⌉₊ : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast (show ⌈T₂⌉₊ ≤ t by
        have := le_trans (le_max_right _ _) (le_max_right _ _) |>.trans ht; omega)
    exact le_trans (Nat.le_ceil T₂) this
  set S : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧ exp (log p.1 ^ ((2 : ℝ) / 3 + ε)) ≤ p.2 ∧
      (p.2 : ℝ) ≤ (p.1 : ℝ) / exp (log p.1 ^ (1 - ε'))}
  have hSfin : S.Finite := (finite_solutions ht2).subset (fun p hp => hp.1)
  have h2m_of_mem : ∀ p ∈ S, 2 * p.2 ≤ p.1 := by
    rintro ⟨n, m⟩ ⟨hch, _, hm_hi⟩
    dsimp at hch hm_hi
    have hlogn_ge : max 2 (log 2 ^ (1 - ε')⁻¹) ≤ log n := by
      have h1 : exp (max 2 (log 2 ^ (1 - ε')⁻¹)) ≤ log t := by
        simpa [log_exp] using log_le_log (exp_pos _) hT₂_le
      simpa [log_exp] using log_le_log (exp_pos _) (le_trans h1 (log_t_le_n ht2 hch))
    have hexp_ge2 : (2 : ℝ) ≤ exp (log n ^ (1 - ε')) := by
      have h1e : 0 < 1 - ε' := by linarith
      have hpow : log 2 ≤ log n ^ (1 - ε') := by
        have hle : log 2 ^ (1 - ε')⁻¹ ≤ log n := le_trans (le_max_right _ _) hlogn_ge
        have hr := Real.rpow_le_rpow (Real.rpow_nonneg (log_nonneg (by norm_num)) _) hle h1e.le
        rwa [← Real.rpow_mul (log_nonneg (by norm_num)), inv_mul_cancel₀ h1e.ne',
          Real.rpow_one] at hr
      calc (2 : ℝ) = exp (log 2) := (exp_log (by norm_num)).symm
        _ ≤ exp (log n ^ (1 - ε')) := exp_le_exp.mpr hpow
    have hdiv : (n : ℝ) / exp (log n ^ (1 - ε')) ≤ (n : ℝ) / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hexp_ge2
    have : (2 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hsub : S.Subsingleton := by
    intro p₁ hp₁ p₂ hp₂
    rcases p₁ with ⟨n₁, m₁⟩
    rcases p₂ with ⟨n₂, m₂⟩
    have h2m₁ := h2m_of_mem (n₁, m₁) hp₁
    have h2m₂ := h2m_of_mem (n₂, m₂) hp₂
    dsimp [S] at hp₁ hp₂ h2m₁ h2m₂
    rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
    · have hn₂n₁ : n₂ < n₁ := lt_of_choose_eq_of_lt hp₂.1 hp₁.1 h2m₂ hlt
      have hclose := ht₁ t n₂ m₂ n₁ m₁ htt₁ hp₂.1 hp₁.1 hp₂.2.1 h2m₂ hp₁.2.1 h2m₁ hlt
      have hn_sub : (n₁ : ℝ) - n₂ ≤ exp (1 * (log (log t)) ^ (1 - ε'')) := by
        have hm_nn : (0 : ℝ) ≤ (m₂ : ℝ) - m₁ := by
          have : (m₁ : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hlt.le
          linarith
        simpa [one_mul] using le_trans (le_add_of_nonneg_left hm_nn) hclose
      have hcontra := ht₂ t n₂ m₂ n₁ m₁ htt₂ hp₂.1 hp₁.1 hp₂.2.1 h2m₂ hp₁.2.1 h2m₁ hlt hn₂n₁ hn_sub
      linarith [hp₂.2.2]
    · subst heq
      have hm₁1 : 1 ≤ m₁ := (solution_bounds ht2 hp₁.1).1
      have hneq : n₁ = n₂ := by
        rcases lt_trichotomy n₁ n₂ with hlt | heq | hgt
        · have := choose_strictMono_left hm₁1 (by omega) hlt; omega
        · exact heq
        · have := choose_strictMono_left hm₁1 (by omega) hgt; omega
      subst hneq
      rfl
    · have hn₁n₂ : n₁ < n₂ := lt_of_choose_eq_of_lt hp₁.1 hp₂.1 h2m₁ hgt
      have hclose := ht₁ t n₁ m₁ n₂ m₂ htt₁ hp₁.1 hp₂.1 hp₁.2.1 h2m₁ hp₂.2.1 h2m₂ hgt
      have hn_sub : (n₂ : ℝ) - n₁ ≤ exp (1 * (log (log t)) ^ (1 - ε'')) := by
        have hm_nn : (0 : ℝ) ≤ (m₁ : ℝ) - m₂ := by
          have : (m₂ : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hgt.le
          linarith
        simpa [one_mul] using le_trans (le_add_of_nonneg_left hm_nn) hclose
      have hcontra := ht₂ t n₁ m₁ n₂ m₂ htt₂ hp₁.1 hp₂.1 hp₁.2.1 h2m₁ hp₂.2.1 h2m₂ hgt hn₁n₂ hn_sub
      linarith [hp₁.2.2]
  exact (Set.ncard_le_one hSfin).mpr hsub

/-- Deduction of full **Theorem 1.3** from Propositions 1.9 and 1.10. -/
theorem theorem1_3_of_propositions (hDist : Proposition1_9) (hKane : Proposition1_10)
    (hRatio : Proposition1_10_ratio) : Theorem1_3 := by
  have hM := mrstt_of_propositions hDist hKane
  exact ⟨hM, theorem1_3_interior_of_mrstt hM, theorem1_3_smaller_of_propositions hDist hRatio⟩

end SingmastersConjecture
