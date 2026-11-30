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

public import SingmastersConjecture.Analytic.ImplicitCurve
public import SingmastersConjecture.MainTheorem
public import SingmastersConjecture.Statements

/-!
# Section 2: Kane-Type Estimate and Proof of Proposition 1.10

This module completes the formalization of Section 2 of
Matomäki–Radziwiłł–Shao–Tao–Teräväinen (arXiv:2106.03335):
- **Lemma 2.2 (`k = 2`)** (`ncard_int_points_le_two`): a `C²` function on `[a, b]` with
  `0 < |f''(x)| < 2 / (b - a)^3` takes integer values at most twice at integer inputs in `[a, b]`.
- **Corollary 2.3** (`corollary2_3`): when `m ≥ n^(1/2 + ε)`, there is at most one other solution
  `(n', m')` with `m' ∈ [m - m^(ε/10), m)`.
- **Proposition 1.10 (ratio bound)** (`proposition1_10_ratio`): two close solutions force
  `n / exp((log n)^(1 - ε')) < m`.
- **Proposition 1.10** (`proposition1_10`): full Kane-type local multiplicity bound.
-/

@[expose] public section

open Real SingmastersConjecture.Analytic

namespace SingmastersConjecture

/-! ## Elementary Power/Logarithm Helper -/

/-- For any `x > 0` and `α > 0`, `log x ≤ x ^ α / α`. -/
lemma log_le_rpow_div {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hα]
  linarith

/-! ## Lemma 2.2 (`k = 2`): Small Non-Zero Second Derivative Implies Few Integer Points -/

/-- No three distinct integers in `[a, b]` can map to integers under a `C²` function whose second
derivative satisfies `0 < |f'' x| < 2 / (b - a)^3` on `[a, b]`. -/
lemma not_three_int_points {a b : ℝ} {f f' f'' : ℝ → ℝ} (hab : a < b)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x ∈ Set.Icc a b, 0 < |f'' x| ∧ |f'' x| < 2 / (b - a) ^ 3)
    {m₁ m₂ m₃ n₁ n₂ n₃ : ℤ}
    (hm₁_ge : a ≤ (m₁ : ℝ)) (hm₁₂ : m₁ < m₂) (hm₂₃ : m₂ < m₃) (hm₃_le : (m₃ : ℝ) ≤ b)
    (h1 : f (m₁ : ℝ) = (n₁ : ℝ)) (h2 : f (m₂ : ℝ) = (n₂ : ℝ)) (h3 : f (m₃ : ℝ) = (n₃ : ℝ)) :
    False := by
  have hm₁₂R : (m₁ : ℝ) < (m₂ : ℝ) := by exact_mod_cast hm₁₂
  have hm₂₃R : (m₂ : ℝ) < (m₃ : ℝ) := by exact_mod_cast hm₂₃
  have hcont₁₂ : ContinuousOn f (Set.Icc (m₁ : ℝ) (m₂ : ℝ)) := fun x hx =>
    (hf x ⟨by linarith [hx.1], by linarith [hx.2]⟩).continuousAt.continuousWithinAt
  have hdiff₁₂ : ∀ x ∈ Set.Ioo (m₁ : ℝ) (m₂ : ℝ), HasDerivAt f (f' x) x := fun x hx =>
    hf x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope f f' hm₁₂R hcont₁₂ hdiff₁₂
  have hcont₂₃ : ContinuousOn f (Set.Icc (m₂ : ℝ) (m₃ : ℝ)) := fun x hx =>
    (hf x ⟨by linarith [hx.1], by linarith [hx.2]⟩).continuousAt.continuousWithinAt
  have hdiff₂₃ : ∀ x ∈ Set.Ioo (m₂ : ℝ) (m₃ : ℝ), HasDerivAt f (f' x) x := fun x hx =>
    hf x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope f f' hm₂₃R hcont₂₃ hdiff₂₃
  have hc₁₂ : c₁ < c₂ := lt_trans hc₁.2 hc₂.1
  have hcont' : ContinuousOn f' (Set.Icc c₁ c₂) := fun x hx =>
    (hf' x ⟨by linarith [hx.1, hc₁.1], by linarith [hx.2, hc₂.2]⟩).continuousAt.continuousWithinAt
  have hdiff' : ∀ x ∈ Set.Ioo c₁ c₂, HasDerivAt f' (f'' x) x := fun x hx =>
    hf' x ⟨by linarith [hx.1, hc₁.1], by linarith [hx.2, hc₂.2]⟩
  obtain ⟨ξ, hξ, hslope'⟩ := exists_hasDerivAt_eq_slope f' f'' hc₁₂ hcont' hdiff'
  have hξ_mem : ξ ∈ Set.Icc a b := ⟨by linarith [hξ.1, hc₁.1], by linarith [hξ.2, hc₂.2]⟩
  obtain ⟨hpos_f'', hlt_f''⟩ := hf'' ξ hξ_mem
  let K : ℤ := (n₃ - n₂) * (m₂ - m₁) - (n₂ - n₁) * (m₃ - m₂)
  have hd1 : (m₂ : ℝ) - (m₁ : ℝ) ≠ 0 := sub_ne_zero.mpr hm₁₂R.ne'
  have hd2 : (m₃ : ℝ) - (m₂ : ℝ) ≠ 0 := sub_ne_zero.mpr hm₂₃R.ne'
  have hdc : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr hc₁₂.ne'
  have hK_eq : (K : ℝ) = f'' ξ * (((m₃ : ℝ) - m₂) * ((m₂ : ℝ) - m₁) * (c₂ - c₁)) := by
    rw [hslope', hslope₁, hslope₂, h1, h2, h3]
    simp only [K]
    push_cast
    field_simp [hd1, hd2, hdc]
  have hprod_pos : 0 < ((m₃ : ℝ) - m₂) * ((m₂ : ℝ) - m₁) * (c₂ - c₁) := by
    have h1' : (0 : ℝ) < (m₃ : ℝ) - m₂ := by linarith
    have h2' : (0 : ℝ) < (m₂ : ℝ) - m₁ := by linarith
    have h3' : 0 < c₂ - c₁ := by linarith
    positivity
  have hK_ne : K ≠ 0 := by
    intro hK0
    have h0 : (K : ℝ) = 0 := by exact_mod_cast hK0
    rw [h0] at hK_eq
    have hzero : f'' ξ = 0 := by
      rcases mul_eq_zero.mp hK_eq.symm with hf0 | hp0
      · exact hf0
      · linarith
    rw [hzero, abs_zero] at hpos_f''
    exact lt_irrefl 0 hpos_f''
  have hK_ge1 : (1 : ℝ) ≤ |(K : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |K| := Int.one_le_abs hK_ne
    exact_mod_cast h1
  have hamgm : 4 * (((m₃ : ℝ) - m₂) * ((m₂ : ℝ) - m₁)) ≤ (b - a) ^ 2 := by
    have hgap : (m₃ : ℝ) - m₁ ≤ b - a := by linarith
    have hsq1 : 4 * (((m₃ : ℝ) - m₂) * ((m₂ : ℝ) - m₁)) ≤ ((m₃ : ℝ) - m₁) ^ 2 := by
      nlinarith [sq_nonneg (((m₃ : ℝ) - m₂) - ((m₂ : ℝ) - m₁))]
    have hsq2 : ((m₃ : ℝ) - m₁) ^ 2 ≤ (b - a) ^ 2 := by nlinarith
    linarith
  have hc_lt : c₂ - c₁ < b - a := by linarith [hc₁.1, hc₂.2]
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hprod_lt : ((m₃ : ℝ) - m₂) * ((m₂ : ℝ) - m₁) * (c₂ - c₁) < (b - a) ^ 3 / 4 := by
    have h1 : 4 * (((m₃ : ℝ) - m₂) * ((m₂ : ℝ) - m₁)) * (c₂ - c₁) < (b - a) ^ 2 * (b - a) := by
      have hnn : 0 < ((m₃ : ℝ) - m₂) * ((m₂ : ℝ) - m₁) := by
        have : (0 : ℝ) < (m₃ : ℝ) - m₂ := by linarith
        have : (0 : ℝ) < (m₂ : ℝ) - m₁ := by linarith
        positivity
      nlinarith
    linarith
  have hK_lt : |(K : ℝ)| < 1 := by
    rw [hK_eq, abs_mul, abs_of_pos hprod_pos]
    have hmul : |f'' ξ| * (((m₃ : ℝ) - m₂) * ((m₂ : ℝ) - m₁) * (c₂ - c₁)) <
        (2 / (b - a) ^ 3) * ((b - a) ^ 3 / 4) :=
      mul_lt_mul'' hlt_f'' hprod_lt hpos_f''.le hprod_pos.le
    have hhalf : (2 / (b - a) ^ 3) * ((b - a) ^ 3 / 4) = 1 / 2 := by
      field_simp [hba_pos.ne']
      norm_num
    linarith
  linarith

/-- **Lemma 2.2 (`k = 2`)**: if `f` is `C²` on `[a, b]` (`a < b`) with
`0 < |f'' x| < 2 / (b - a)^3` for all `x ∈ [a, b]`, then there are at most `2` integers
`k ∈ [a, b]` with `f(k) ∈ ℤ`. -/
lemma ncard_int_points_le_two {a b : ℝ} {f f' f'' : ℝ → ℝ} (hab : a < b)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x ∈ Set.Icc a b, 0 < |f'' x| ∧ |f'' x| < 2 / (b - a) ^ 3) :
    {k : ℤ | a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b ∧ ∃ q : ℤ, f (k : ℝ) = (q : ℝ)}.ncard ≤ 2 := by
  set Z : Set ℤ := {k : ℤ | a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b ∧ ∃ q : ℤ, f (k : ℝ) = (q : ℝ)}
  have hZfin : Z.Finite := by
    refine ((Finset.Icc ⌈a⌉ ⌊b⌋).finite_toSet).subset ?_
    intro k hk
    simp only [Finset.coe_Icc, Set.mem_Icc]
    exact ⟨Int.ceil_le.mpr hk.1, Int.le_floor.mpr hk.2.1⟩
  rw [← Set.Finite.coe_toFinset hZfin, Set.ncard_coe_finset]
  by_contra hgt
  push Not at hgt
  set s : Finset ℤ := hZfin.toFinset
  have hne1 : s.Nonempty := Finset.card_pos.mp (by omega)
  let m₁ : ℤ := s.min' hne1
  have hm₁_mem : m₁ ∈ s := Finset.min'_mem s hne1
  set s₁ : Finset ℤ := s.erase m₁
  have hs₁_card : 2 ≤ s₁.card := by
    have hcard : s₁.card = s.card - 1 := Finset.card_erase_of_mem hm₁_mem
    omega
  have hne2 : s₁.Nonempty := Finset.card_pos.mp (by omega)
  let m₂ : ℤ := s₁.min' hne2
  have hm₂_mem₁ : m₂ ∈ s₁ := Finset.min'_mem s₁ hne2
  have hm₂_mem : m₂ ∈ s := Finset.mem_of_mem_erase hm₂_mem₁
  have hm₁₂ : m₁ < m₂ := lt_of_le_of_ne (Finset.min'_le s m₂ hm₂_mem)
    (Ne.symm (Finset.ne_of_mem_erase hm₂_mem₁))
  set s₂ : Finset ℤ := s₁.erase m₂
  have hs₂_card : 1 ≤ s₂.card := by
    have hcard : s₂.card = s₁.card - 1 := Finset.card_erase_of_mem hm₂_mem₁
    omega
  obtain ⟨m₃, hm₃_mem₂⟩ := Finset.card_pos.mp (by omega : 0 < s₂.card)
  have hm₃_mem₁ : m₃ ∈ s₁ := Finset.mem_of_mem_erase hm₃_mem₂
  have hm₃_mem : m₃ ∈ s := Finset.mem_of_mem_erase hm₃_mem₁
  have hm₂₃ : m₂ < m₃ := lt_of_le_of_ne (Finset.min'_le s₁ m₃ hm₃_mem₁)
    (Ne.symm (Finset.ne_of_mem_erase hm₃_mem₂))
  have hZ1 : m₁ ∈ Z := (Set.Finite.mem_toFinset hZfin).mp hm₁_mem
  have hZ2 : m₂ ∈ Z := (Set.Finite.mem_toFinset hZfin).mp hm₂_mem
  have hZ3 : m₃ ∈ Z := (Set.Finite.mem_toFinset hZfin).mp hm₃_mem
  obtain ⟨n₁, hn₁⟩ := hZ1.2.2
  obtain ⟨n₂, hn₂⟩ := hZ2.2.2
  obtain ⟨n₃, hn₃⟩ := hZ3.2.2
  exact not_three_int_points hab hf hf' hf'' hZ1.1 hm₁₂ hm₂₃ hZ3.2.1 hn₁ hn₂ hn₃

/-! ## Corollary 2.3: Local Multiplicity Bound When `m ≥ n^(1/2 + ε)` -/

/-- **Corollary 2.3** of Matomäki–Radziwiłł–Shao–Tao–Teräväinen (arXiv:2106.03335):
for `0 < ε < 1` and `t` sufficiently large depending on `ε`, if `n.choose m = t` with
`2 * m ≤ n` and `n^(1/2 + ε) ≤ m`, then there is at most one other solution `(n', m')` with
`m - m^(ε/10) ≤ m' < m`. -/
theorem corollary2_3 {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ t₀ : ℕ, ∀ (t n m : ℕ), t₀ ≤ t →
      n.choose m = t → 2 * m ≤ n → (n : ℝ) ^ ((1 : ℝ) / 2 + ε) ≤ (m : ℝ) →
      {p : ℕ × ℕ | p.1.choose p.2 = t ∧ p.2 < m ∧
        (m : ℝ) - (m : ℝ) ^ (ε / 10) ≤ (p.2 : ℝ)}.ncard ≤ 1 := by
  set C₀ : ℝ := 17920 * Real.exp 5 * 2304
  have hC₀_pos : 0 < C₀ := by positivity
  set M₀ : ℝ :=
    max (max 20 ((48 : ℝ) ^ ((5 : ℝ) / 2))) ((16 * C₀ / ε ^ 2) ^ (2 / ε) + 1)
  have hM₀_ge20 : 20 ≤ M₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM₀_pos : 0 < M₀ := by linarith
  have hα_pos : (0 : ℝ) < 1 / 2 + ε := by linarith
  set T₀ : ℝ := Real.exp (M₀ ^ ((1 / 2 + ε)⁻¹ : ℝ))
  refine ⟨max 2 (⌈T₀⌉₊ + 1), fun t n m ht hch h2m hm_big => ?_⟩
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
  have ht1 : (1 : ℝ) < (t : ℝ) := by exact_mod_cast (show 1 < t by omega)
  have hT₀_le : T₀ ≤ (t : ℝ) := by
    have : (⌈T₀⌉₊ : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast (show ⌈T₀⌉₊ ≤ t by have := le_trans (le_max_right _ _) ht; omega)
    exact le_trans (Nat.le_ceil T₀) this
  have hlogt_ge : M₀ ^ ((1 / 2 + ε)⁻¹ : ℝ) ≤ Real.log t := by
    simpa [T₀, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT₀_le
  have hM₀_le_m : M₀ ≤ (m : ℝ) := by
    have hlogt_le_n : Real.log t ≤ (n : ℝ) := log_t_le_n ht2 hch
    have h1 : M₀ ^ ((1 / 2 + ε)⁻¹ : ℝ) ≤ (n : ℝ) := le_trans hlogt_ge hlogt_le_n
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hM₀_pos.le _) h1 hα_pos.le
    rw [← Real.rpow_mul hM₀_pos.le, inv_mul_cancel₀ hα_pos.ne', Real.rpow_one] at h2
    exact le_trans h2 hm_big
  have hm_ge20 : (20 : ℝ) ≤ (m : ℝ) := le_trans hM₀_ge20 hM₀_le_m
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by linarith
  obtain ⟨hm_ge1N, hmn_lt, _⟩ := solution_bounds ht2 hch
  have hn_eq : curve (t : ℝ) (m : ℝ) = (n : ℝ) := curve_nat_eq ht2 hm_ge1N hmn_lt.le hch
  have h2m_curve : 2 * (m : ℝ) ≤ curve (t : ℝ) (m : ℝ) := by
    rw [hn_eq]; exact_mod_cast h2m
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  -- Step 1: `(log t) / m < 12 * log m`
  have hlogt_div_m : Real.log t / (m : ℝ) < 12 * Real.log m := by
    obtain ⟨_, hhi, _, _⟩ := prop2_1_size ht1 (by linarith) h2m_curve
    rw [hn_eq] at hhi
    have hlog_div : Real.log ((n : ℝ) / (m : ℝ)) < Real.log n := by
      rw [Real.log_div hn_pos.ne' hm_pos.ne']
      have : 0 < Real.log m := Real.log_pos (by linarith)
      linarith
    have hlogn_le : Real.log n ≤ 2 * Real.log m := by
      have h1 : Real.log ((n : ℝ) ^ ((1 : ℝ) / 2 + ε)) ≤ Real.log m :=
        Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hm_big
      rw [Real.log_rpow hn_pos] at h1
      have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
      nlinarith
    linarith
  -- Step 2: Set up interval `[a, b] = [m - m^(ε/10), m]`
  let a : ℝ := (m : ℝ) - (m : ℝ) ^ (ε / 10)
  let b : ℝ := (m : ℝ)
  have hba_eq : b - a = (m : ℝ) ^ (ε / 10) := by simp [a, b]
  have hab : a < b := by
    have : 0 < (m : ℝ) ^ (ε / 10) := Real.rpow_pos_of_pos hm_pos _
    linarith
  have ha_ge_half : (m : ℝ) / 2 ≤ a := by
    have hpow1 : (m : ℝ) ^ (ε / 10) ≤ (m : ℝ) ^ ((1 : ℝ) / 10) :=
      Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
    have hpow2 : (m : ℝ) ^ ((1 : ℝ) / 10) ≤ (m : ℝ) / 2 := by
      refine le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) (by positivity) ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
      norm_num
      have h1024 : (1024 : ℝ) ≤ (m : ℝ) ^ 9 := by
        have h20 : (20 : ℝ) ^ 9 ≤ (m : ℝ) ^ 9 := pow_le_pow_left₀ (by norm_num) hm_ge20 9
        linarith [show (1024 : ℝ) ≤ (20 : ℝ) ^ 9 by norm_num]
      have hdiv : ((m : ℝ) / 2) ^ 10 = (m : ℝ) * ((m : ℝ) ^ 9 / 1024) := by ring
      rw [hdiv]
      have hge1 : (1 : ℝ) ≤ (m : ℝ) ^ 9 / 1024 := by
        rw [le_div_iff₀ (by norm_num)]; linarith
      nlinarith
    linarith
  -- Step 3: Derivative bounds on `[a, b]`
  have hf : ∀ x ∈ Set.Icc a b, HasDerivAt (curve (t : ℝ)) (curveDeriv (t : ℝ) x) x :=
    fun x hx => hasDerivAt_curve ht1 (by linarith [hx.1])
  have hf' : ∀ x ∈ Set.Icc a b, HasDerivAt (curveDeriv (t : ℝ)) (curveDeriv2 (t : ℝ) x) x :=
    fun x hx => hasDerivAt_curveDeriv ht1 (by linarith [hx.1])
  have hf'' : ∀ x ∈ Set.Icc a b,
      0 < |curveDeriv2 (t : ℝ) x| ∧ |curveDeriv2 (t : ℝ) x| < 2 / (b - a) ^ 3 := by
    intro x hx
    have hx_ge_half : (m : ℝ) / 2 ≤ x := le_trans ha_ge_half hx.1
    have hx_ge10 : 10 ≤ x := by linarith
    have hx_pos : 0 < x := by linarith
    have hx_le_m : x ≤ (m : ℝ) := hx.2
    have h2x : 2 * x ≤ curve (t : ℝ) x := two_mul_le_curve_of_le ht1 hx_pos hx_le_m h2m_curve
    have hc2_pos : 0 < curveDeriv2 (t : ℝ) x := curveDeriv2_pos ht1 hx_pos h2x
    rw [abs_of_pos hc2_pos]
    refine ⟨hc2_pos, ?_⟩
    -- Bound `curve t x < exp 5 * n`
    have hcurve_x_lt : curve (t : ℝ) x < Real.exp 5 * (n : ℝ) := by
      obtain ⟨_, _, _, hx_hi⟩ := prop2_1_size ht1 hx_ge10 h2x
      obtain ⟨_, _, hm_lo, _⟩ := prop2_1_size ht1 (by linarith) h2m_curve
      rw [hn_eq] at hm_lo
      have htpow_x : (t : ℝ) ^ (1 / x) = Real.exp (Real.log t / x) := by
        rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < t)]; congr 1; ring
      have htpow_m : (t : ℝ) ^ (1 / (m : ℝ)) = Real.exp (Real.log t / (m : ℝ)) := by
        rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < t)]; congr 1; ring
      rw [htpow_x] at hx_hi
      rw [htpow_m] at hm_lo
      have hdiff_le : Real.log t / x - Real.log t / (m : ℝ) ≤ 1 := by
        have heq : Real.log t / x - Real.log t / (m : ℝ) =
            (Real.log t / (m : ℝ)) * (((m : ℝ) - x) / x) := by
          field_simp [hx_pos.ne', hm_pos.ne']
        rw [heq]
        have hmx_le : (m : ℝ) - x ≤ (m : ℝ) ^ (ε / 10) := by linarith [hx.1]
        have hfrac_le : ((m : ℝ) - x) / x ≤ 2 * (m : ℝ) ^ (ε / 10 - 1) := by
          have h1 : ((m : ℝ) - x) / x ≤ (m : ℝ) ^ (ε / 10) / ((m : ℝ) / 2) :=
            div_le_div₀ (Real.rpow_nonneg hm_pos.le _) hmx_le (by positivity) hx_ge_half
          have h2 : (m : ℝ) ^ (ε / 10) / ((m : ℝ) / 2) = 2 * (m : ℝ) ^ (ε / 10 - 1) := by
            rw [Real.rpow_sub hm_pos, Real.rpow_one]
            field_simp [hm_pos.ne']
          linarith
        have hlogm_le : Real.log m ≤ 2 * (m : ℝ) ^ ((1 : ℝ) / 2) := by
          have := log_le_rpow_div hm_pos (by norm_num : (0 : ℝ) < 1 / 2)
          linarith
        have hprod1 : (Real.log t / (m : ℝ)) * (((m : ℝ) - x) / x) ≤
            48 * (m : ℝ) ^ (ε / 10 - 1 / 2) := by
          have hlogt_nn : 0 ≤ Real.log t / (m : ℝ) :=
            div_nonneg (Real.log_nonneg (by linarith)) hm_pos.le
          have hmx_nn : 0 ≤ ((m : ℝ) - x) / x := div_nonneg (by linarith) hx_pos.le
          calc (Real.log t / (m : ℝ)) * (((m : ℝ) - x) / x)
              ≤ (12 * Real.log m) * (2 * (m : ℝ) ^ (ε / 10 - 1)) :=
                mul_le_mul hlogt_div_m.le hfrac_le hmx_nn (by positivity)
            _ ≤ (12 * (2 * (m : ℝ) ^ ((1 : ℝ) / 2))) * (2 * (m : ℝ) ^ (ε / 10 - 1)) := by
                gcongr
            _ = 48 * ((m : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ (ε / 10 - 1)) := by ring
            _ = 48 * (m : ℝ) ^ (ε / 10 - 1 / 2) := by
                rw [← Real.rpow_add hm_pos]; congr 2; ring
        have hexp_le : (m : ℝ) ^ (ε / 10 - 1 / 2) ≤ (m : ℝ) ^ (-(2 : ℝ) / 5) :=
          Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
        have h48_le : (48 : ℝ) ≤ (m : ℝ) ^ ((2 : ℝ) / 5) := by
          have h1 : (48 : ℝ) ^ ((5 : ℝ) / 2) ≤ (m : ℝ) :=
            le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM₀_le_m
          have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h1
            (by norm_num : (0 : ℝ) ≤ 2 / 5)
          rw [← Real.rpow_mul (by norm_num)] at h2
          norm_num at h2
          exact h2
        have h48_mul : 48 * (m : ℝ) ^ (-(2 : ℝ) / 5) ≤ 1 := by
          calc 48 * (m : ℝ) ^ (-(2 : ℝ) / 5)
              ≤ (m : ℝ) ^ ((2 : ℝ) / 5) * (m : ℝ) ^ (-(2 : ℝ) / 5) := by gcongr
            _ = (m : ℝ) ^ ((2 : ℝ) / 5 + (-(2 : ℝ) / 5)) := (Real.rpow_add hm_pos _ _).symm
            _ = 1 := by norm_num
        linarith
      have hexp_x : Real.exp (Real.log t / x) ≤ Real.exp 1 * Real.exp (Real.log t / (m : ℝ)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      have h1 : Real.exp 1 * x * Real.exp (Real.log t / x) ≤
          Real.exp 5 * (Real.exp (-3) * (m : ℝ) * Real.exp (Real.log t / (m : ℝ))) := by
        have h5 : Real.exp 5 * Real.exp (-3) = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add, ← Real.exp_add]; norm_num
        calc Real.exp 1 * x * Real.exp (Real.log t / x)
            ≤ Real.exp 1 * (m : ℝ) * (Real.exp 1 * Real.exp (Real.log t / (m : ℝ))) := by
              gcongr
          _ = (Real.exp 1 * Real.exp 1) * (m : ℝ) * Real.exp (Real.log t / (m : ℝ)) := by ring
          _ = Real.exp 5 * (Real.exp (-3) * (m : ℝ) * Real.exp (Real.log t / (m : ℝ))) := by
              rw [← h5]; ring
      have h2 : Real.exp 5 * (Real.exp (-3) * (m : ℝ) * Real.exp (Real.log t / (m : ℝ))) <
          Real.exp 5 * (n : ℝ) := mul_lt_mul_of_pos_left hm_lo (Real.exp_pos 5)
      linarith
    -- Apply Proposition 2.1(c) at `x`
    have hc2_hi := (prop2_1_deriv2 ht1 hx_ge10 h2x).2
    have hlogt_x2 : Real.log t / x ^ 2 < 48 * Real.log m / (m : ℝ) := by
      have hlogt_pos : 0 < Real.log t := Real.log_pos ht1
      have h1 : Real.log t / x ^ 2 ≤ Real.log t / ((m : ℝ) / 2) ^ 2 :=
        div_le_div_of_nonneg_left hlogt_pos.le (by positivity)
          (pow_le_pow_left₀ (by positivity) hx_ge_half 2)
      have h2 : Real.log t / ((m : ℝ) / 2) ^ 2 = (4 / (m : ℝ)) * (Real.log t / (m : ℝ)) := by
        field_simp [hm_pos.ne']; ring
      have h3 : (4 / (m : ℝ)) * (Real.log t / (m : ℝ)) < (4 / (m : ℝ)) * (12 * Real.log m) :=
        mul_lt_mul_of_pos_left hlogt_div_m (by positivity)
      have h4 : (4 / (m : ℝ)) * (12 * Real.log m) = 48 * Real.log m / (m : ℝ) := by ring
      linarith
    have hc2_m : curveDeriv2 (t : ℝ) x < C₀ * ((n : ℝ) / (m : ℝ) ^ 2) * (Real.log m) ^ 2 := by
      have hsq : (Real.log t / x ^ 2) ^ 2 < (48 * Real.log m / (m : ℝ)) ^ 2 :=
        pow_lt_pow_left₀ hlogt_x2 (div_nonneg (Real.log_nonneg (by linarith)) (sq_nonneg x))
          (by norm_num : 2 ≠ 0)
      have h1 : 17920 * curve (t : ℝ) x * (Real.log t / x ^ 2) ^ 2 <
          17920 * (Real.exp 5 * (n : ℝ)) * (48 * Real.log m / (m : ℝ)) ^ 2 := by
        have hpos_cx : 0 < 17920 * curve (t : ℝ) x := by linarith
        have h1' : 17920 * curve (t : ℝ) x < 17920 * (Real.exp 5 * (n : ℝ)) := by linarith
        exact mul_lt_mul'' h1' hsq hpos_cx.le (sq_nonneg _)
      have h2 : 17920 * (Real.exp 5 * (n : ℝ)) * (48 * Real.log m / (m : ℝ)) ^ 2 =
          C₀ * ((n : ℝ) / (m : ℝ) ^ 2) * (Real.log m) ^ 2 := by
        dsimp only [C₀]; ring
      linarith
    -- Compare with `2 / (b - a)^3 = 2 / m^(3ε/10)`
    have hba3_eq : (b - a) ^ 3 = (m : ℝ) ^ (3 * ε / 10) := by
      rw [hba_eq, ← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
      congr 1; ring
    rw [hba3_eq, lt_div_iff₀ (Real.rpow_pos_of_pos hm_pos _)]
    have hn_le_rpow : (n : ℝ) ≤ (m : ℝ) ^ ((1 / 2 + ε)⁻¹ : ℝ) := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) hm_big (inv_nonneg.mpr hα_pos.le)
      rwa [← Real.rpow_mul hn_pos.le, mul_inv_cancel₀ hα_pos.ne', Real.rpow_one] at h
    have hexp_bound : ((1 / 2 + ε)⁻¹ : ℝ) - 2 + 3 * ε / 10 ≤ -ε := by
      have hprod : (1 / 2 + ε) * (((1 / 2 + ε)⁻¹ : ℝ) - 2 + 3 * ε / 10 + ε) ≤ 0 := by
        have heq : (1 / 2 + ε) * (((1 / 2 + ε)⁻¹ : ℝ) - 2 + 3 * ε / 10 + ε) =
            ε * (13 / 10 * ε - 27 / 20) := by
          field_simp [hα_pos.ne']
          ring
        rw [heq]
        nlinarith only [hε, hε1]
      nlinarith only [hprod, hα_pos]
    have hratio_le : ((n : ℝ) / (m : ℝ) ^ 2) * (m : ℝ) ^ (3 * ε / 10) ≤ (m : ℝ) ^ (-ε) := by
      calc ((n : ℝ) / (m : ℝ) ^ 2) * (m : ℝ) ^ (3 * ε / 10)
          ≤ ((m : ℝ) ^ ((1 / 2 + ε)⁻¹ : ℝ) / (m : ℝ) ^ 2) * (m : ℝ) ^ (3 * ε / 10) := by
            gcongr
        _ = (m : ℝ) ^ ((1 / 2 + ε)⁻¹ : ℝ) * (m : ℝ) ^ (-(2 : ℝ)) * (m : ℝ) ^ (3 * ε / 10) := by
            rw [div_eq_mul_inv ((m : ℝ) ^ _), ← Real.rpow_natCast (m : ℝ) 2,
              ← Real.rpow_neg hm_pos.le]
            norm_num
        _ = (m : ℝ) ^ (((1 / 2 + ε)⁻¹ : ℝ) - 2 + 3 * ε / 10) := by
            rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos, sub_eq_add_neg]
        _ ≤ (m : ℝ) ^ (-ε) := Real.rpow_le_rpow_of_exponent_le hm_ge1 hexp_bound
    have hlogm_sq : (Real.log m) ^ 2 ≤ (16 / ε ^ 2) * (m : ℝ) ^ (ε / 2) := by
      have h1 : Real.log m ≤ (m : ℝ) ^ (ε / 4) / (ε / 4) :=
        log_le_rpow_div hm_pos (by positivity)
      have hlogm_nn : 0 ≤ Real.log m := Real.log_nonneg hm_ge1
      have hsq := pow_le_pow_left₀ hlogm_nn h1 2
      have heq : ((m : ℝ) ^ (ε / 4) / (ε / 4)) ^ 2 = (16 / ε ^ 2) * (m : ℝ) ^ (ε / 2) := by
        rw [div_pow, ← Real.rpow_natCast ((m : ℝ) ^ (ε / 4)) 2, ← Real.rpow_mul hm_pos.le]
        have hmul : ε / 4 * (2 : ℕ) = ε / 2 := by push_cast; ring
        rw [hmul]
        field_simp [hε.ne']
        ring
      linarith only [hsq, heq]
    have hfinal_lt : C₀ * ((n : ℝ) / (m : ℝ) ^ 2) * (Real.log m) ^ 2 * (m : ℝ) ^ (3 * ε / 10) <
        1 := by
      have h1 : C₀ * ((n : ℝ) / (m : ℝ) ^ 2) * (Real.log m) ^ 2 * (m : ℝ) ^ (3 * ε / 10) ≤
          (16 * C₀ / ε ^ 2) * (m : ℝ) ^ (-(ε / 2)) := by
        calc C₀ * ((n : ℝ) / (m : ℝ) ^ 2) * (Real.log m) ^ 2 * (m : ℝ) ^ (3 * ε / 10)
            = C₀ * (((n : ℝ) / (m : ℝ) ^ 2) * (m : ℝ) ^ (3 * ε / 10)) * (Real.log m) ^ 2 := by
              ring
          _ ≤ C₀ * (m : ℝ) ^ (-ε) * ((16 / ε ^ 2) * (m : ℝ) ^ (ε / 2)) := by gcongr
          _ = (16 * C₀ / ε ^ 2) * ((m : ℝ) ^ (-ε) * (m : ℝ) ^ (ε / 2)) := by ring
          _ = (16 * C₀ / ε ^ 2) * (m : ℝ) ^ (-(ε / 2)) := by
              rw [← Real.rpow_add hm_pos]; congr 2; ring
      have h2 : 16 * C₀ / ε ^ 2 < (m : ℝ) ^ (ε / 2) := by
        have hlt_m : (16 * C₀ / ε ^ 2) ^ (2 / ε) < (m : ℝ) := by
          have : (16 * C₀ / ε ^ 2) ^ (2 / ε) + 1 ≤ M₀ := le_max_right _ _
          linarith
        have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hlt_m
          (by positivity : 0 < ε / 2)
        rw [← Real.rpow_mul (by positivity)] at hpow
        have hcan : (2 / ε) * (ε / 2) = 1 := by field_simp [hε.ne']
        rwa [hcan, Real.rpow_one] at hpow
      have h3 : (16 * C₀ / ε ^ 2) * (m : ℝ) ^ (-(ε / 2)) < 1 := by
        calc (16 * C₀ / ε ^ 2) * (m : ℝ) ^ (-(ε / 2))
            < (m : ℝ) ^ (ε / 2) * (m : ℝ) ^ (-(ε / 2)) :=
              mul_lt_mul_of_pos_right h2 (Real.rpow_pos_of_pos hm_pos _)
          _ = (m : ℝ) ^ (ε / 2 + -(ε / 2)) := (Real.rpow_add hm_pos _ _).symm
          _ = 1 := by simp
      linarith
    have hmul_c2 : curveDeriv2 (t : ℝ) x * (m : ℝ) ^ (3 * ε / 10) <
        C₀ * ((n : ℝ) / (m : ℝ) ^ 2) * (Real.log m) ^ 2 * (m : ℝ) ^ (3 * ε / 10) :=
      mul_lt_mul_of_pos_right hc2_m (Real.rpow_pos_of_pos hm_pos _)
    linarith
  -- Step 4: Apply Lemma 2.2 on `[a, b]` and inject solutions into `Z \ {m}`
  set Z : Set ℤ :=
    {k : ℤ | a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b ∧ ∃ q : ℤ, curve (t : ℝ) (k : ℝ) = (q : ℝ)}
  have hZcard : Z.ncard ≤ 2 := ncard_int_points_le_two hab hf hf' hf''
  have hZfin : Z.Finite := by
    refine ((Finset.Icc ⌈a⌉ ⌊b⌋).finite_toSet).subset ?_
    intro k hk
    simp only [Finset.coe_Icc, Set.mem_Icc]
    exact ⟨Int.ceil_le.mpr hk.1, Int.le_floor.mpr hk.2.1⟩
  have hm_memZ : (m : ℤ) ∈ Z := by
    refine ⟨hab.le, le_rfl, (n : ℤ), ?_⟩
    simpa using hn_eq
  have hZdiff_card : (Z \ {(m : ℤ)}).ncard ≤ 1 := by
    rw [Set.ncard_sdiff_singleton_of_mem hm_memZ]
    omega
  set S : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧ p.2 < m ∧ (m : ℝ) - (m : ℝ) ^ (ε / 10) ≤ (p.2 : ℝ)}
  have hS_le : S.ncard ≤ (Z \ {(m : ℤ)}).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun p : ℕ × ℕ => (p.2 : ℤ)) ?_ ?_ hZfin.sdiff
    · rintro ⟨n', m'⟩ ⟨hch', hm'_lt, ha_le⟩
      dsimp at hch' hm'_lt ha_le
      obtain ⟨hm'_ge1, hm'n'_lt, _⟩ := solution_bounds ht2 hch'
      refine ⟨⟨?_, ?_, (n' : ℤ), ?_⟩, ?_⟩
      · exact_mod_cast ha_le
      · dsimp [b]
        exact_mod_cast hm'_lt.le
      · simpa using curve_nat_eq ht2 hm'_ge1 hm'n'_lt.le hch'
      · simp only [Set.mem_singleton_iff, Int.natCast_inj]
        omega
    · rintro ⟨n₁, m₁⟩ hp₁ ⟨n₂, m₂⟩ hp₂ hEq
      dsimp [S] at hp₁ hp₂
      have hmEq : m₁ = m₂ := Int.ofNat.inj hEq
      subst hmEq
      obtain ⟨hm₁_ge1, hm₁n₁, _⟩ := solution_bounds ht2 hp₁.1
      obtain ⟨_, hm₁n₂, _⟩ := solution_bounds ht2 hp₂.1
      have h1 := curve_nat_eq ht2 hm₁_ge1 hm₁n₁.le hp₁.1
      have h2 := curve_nat_eq ht2 hm₁_ge1 hm₁n₂.le hp₂.1
      have hnEq : n₁ = n₂ := by exact_mod_cast h1.symm.trans h2
      subst hnEq
      rfl
  exact le_trans hS_le hZdiff_card

/-! ## Proposition 1.10 (Ratio Bound) and Full Proposition 1.10 -/

/-- Strengthened ratio bound (without requiring the interior lower bound on `m'`):
if `(n, m)` lies in the interior left half and there exists another solution `(n', m')` with
`m' < m`, `n < n'`, and `n' - n ≤ exp(C₁ (log log t)^(1 - ε''))`, then
`n / exp((log n)^(1 - ε')) < m`. -/
lemma ratio_bound_of_close_solution {ε ε' ε'' C₁ : ℝ}
    (hε : 0 < ε) (_hε1 : ε < 1) (hε' : 0 < ε') (hε'ε'' : ε' < ε'') (hε''1 : ε'' < 1)
    (hC₁ : 0 < C₁) :
    ∃ t₁ : ℕ, ∀ (t n m n' m' : ℕ), t₁ ≤ t →
      n.choose m = t → n'.choose m' = t →
      Real.exp (Real.log n ^ ((2 : ℝ) / 3 + ε)) ≤ (m : ℝ) → 2 * m ≤ n →
      m' < m → n < n' →
      (n' : ℝ) - n ≤ Real.exp (C₁ * (Real.log (Real.log t)) ^ (1 - ε'')) →
      (n : ℝ) / Real.exp (Real.log n ^ (1 - ε')) < (m : ℝ) := by
  have h1e''_lt : 1 - ε'' < 1 - ε' := by linarith
  have h1e''_nn : 0 ≤ 1 - ε'' := by linarith
  have hα_pos : (0 : ℝ) < 2 / 3 + ε := by linarith
  set K : ℝ := Real.log 146 + C₁ + 1
  obtain ⟨X₁, hX₁_ge1, hX₁⟩ :=
    mul_rpow_le_rpow_eventually (a := 1 - ε'') (b := 1 - ε') (C := K) h1e''_lt
  set L₀ : ℝ := max (max X₁ 2) (Real.log 10 ^ ((2 / 3 + ε)⁻¹ : ℝ))
  have hL₀_ge2 : 2 ≤ L₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  set T₀ : ℝ := Real.exp (Real.exp L₀)
  refine ⟨max 2 (⌈T₀⌉₊ + 1), fun t n m n' m' ht hch hch' hm_lo h2m hm'_lt _ hclose => ?_⟩
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
  have ht1 : (1 : ℝ) < (t : ℝ) := by exact_mod_cast (show 1 < t by omega)
  have hT₀_le : T₀ ≤ (t : ℝ) := by
    have : (⌈T₀⌉₊ : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast (show ⌈T₀⌉₊ ≤ t by have := le_trans (le_max_right _ _) ht; omega)
    exact le_trans (Nat.le_ceil T₀) this
  have hlogt_ge : Real.exp L₀ ≤ Real.log t := by
    simpa [T₀, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT₀_le
  have hllt_ge : L₀ ≤ Real.log (Real.log t) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlogt_ge
  have hlogt_pos : 0 < Real.log t := lt_of_lt_of_le (Real.exp_pos _) hlogt_ge
  have hllt_ge2 : 2 ≤ Real.log (Real.log t) := le_trans hL₀_ge2 hllt_ge
  have hllt_le_logn : Real.log (Real.log t) ≤ Real.log n :=
    Real.log_le_log hlogt_pos (log_t_le_n ht2 hch)
  have hlogn_ge_L₀ : L₀ ≤ Real.log n := le_trans hllt_ge hllt_le_logn
  have hlogn_ge2 : 2 ≤ Real.log n := le_trans hL₀_ge2 hlogn_ge_L₀
  have hlogn_ge_X₁ : X₁ ≤ Real.log n :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogn_ge_L₀
  -- Lower bound `10 ≤ m`
  have hm_ge10 : (10 : ℝ) ≤ (m : ℝ) := by
    have hlog10_pos : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
    have h1 : Real.log 10 ^ ((2 / 3 + ε)⁻¹ : ℝ) ≤ Real.log n :=
      le_trans (le_max_right _ _) hlogn_ge_L₀
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hlog10_pos _) h1 hα_pos.le
    rw [← Real.rpow_mul hlog10_pos, inv_mul_cancel₀ hα_pos.ne', Real.rpow_one] at h2
    calc (10 : ℝ) = Real.exp (Real.log 10) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (Real.log n ^ ((2 : ℝ) / 3 + ε)) := Real.exp_le_exp.mpr h2
      _ ≤ (m : ℝ) := hm_lo
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  -- Apply convexity and Proposition 2.1(b)
  obtain ⟨hm_ge1, hmn_lt, _⟩ := solution_bounds ht2 hch
  obtain ⟨hm'_ge1, hm'n'_lt, _⟩ := solution_bounds ht2 hch'
  have hn_eq : curve (t : ℝ) (m : ℝ) = (n : ℝ) := curve_nat_eq ht2 hm_ge1 hmn_lt.le hch
  have hn'_eq : curve (t : ℝ) (m' : ℝ) = (n' : ℝ) := curve_nat_eq ht2 hm'_ge1 hm'n'_lt.le hch'
  have h2m_curve : 2 * (m : ℝ) ≤ curve (t : ℝ) (m : ℝ) := by
    rw [hn_eq]; exact_mod_cast h2m
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast (show 0 < m' by omega)
  have hm'_ltR : (m' : ℝ) < (m : ℝ) := by exact_mod_cast hm'_lt
  have hconv := curve_sub_gt_neg_deriv_mul ht1 hm'_pos hm'_ltR h2m_curve
  rw [hn_eq, hn'_eq] at hconv
  have hdiff_ge1 : (1 : ℝ) ≤ (m : ℝ) - (m' : ℝ) := by
    have : m' + 1 ≤ m := hm'_lt
    have hcast : (m' : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast this
    linarith
  have hderiv_nn : 0 ≤ -curveDeriv (t : ℝ) (m : ℝ) :=
    neg_nonneg.mpr (curveDeriv_nonpos ht1 hm_pos h2m_curve)
  have hstep1 : -curveDeriv (t : ℝ) (m : ℝ) ≤ (n' : ℝ) - (n : ℝ) := by
    have hmul : -curveDeriv (t : ℝ) (m : ℝ) ≤ -curveDeriv (t : ℝ) (m : ℝ) * ((m : ℝ) - m') :=
      le_mul_of_one_le_right hderiv_nn hdiff_ge1
    linarith
  have hprop1 := (prop2_1_deriv1 ht1 hm_ge10 h2m_curve).1
  rw [hn_eq] at hprop1
  have hlogt_div_m : (1 / 2 : ℝ) < Real.log t / (m : ℝ) := by
    have hm_le := le_log_div_log_two_of_choose_eq ht2 hch h2m
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    rw [le_div_iff₀ hlog2_pos] at hm_le
    rw [lt_div_iff₀ hm_pos]
    nlinarith
  have hratio_sub : (1 / 144 : ℝ) * ((n : ℝ) / (m : ℝ) - 2) ≤ (n' : ℝ) - (n : ℝ) := by
    have hn2m_nn : 0 ≤ (n : ℝ) - 2 * (m : ℝ) := by exact_mod_cast (by omega : 0 ≤ n - 2 * m)
    have h1 : (1 / 144 : ℝ) * ((n : ℝ) / (m : ℝ) - 2) ≤
        (1 / 72 : ℝ) * ((n : ℝ) - 2 * (m : ℝ)) * (Real.log t / (m : ℝ) ^ 2) := by
      have heq1 : (1 / 144 : ℝ) * ((n : ℝ) / (m : ℝ) - 2) =
          (1 / 72 : ℝ) * (((n : ℝ) - 2 * (m : ℝ)) / (m : ℝ)) * (1 / 2) := by
        field_simp [hm_pos.ne']; ring
      have heq2 : (1 / 72 : ℝ) * ((n : ℝ) - 2 * (m : ℝ)) * (Real.log t / (m : ℝ) ^ 2) =
          (1 / 72 : ℝ) * (((n : ℝ) - 2 * (m : ℝ)) / (m : ℝ)) * (Real.log t / (m : ℝ)) := by
        field_simp [hm_pos.ne']
      rw [heq1, heq2]
      gcongr
    linarith
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (C₁ * (Real.log (Real.log t)) ^ (1 - ε'')) := by
    rw [Real.one_le_exp_iff]
    exact mul_nonneg hC₁.le (Real.rpow_nonneg (by linarith) _)
  have hratio_hi : (n : ℝ) / (m : ℝ) ≤ 146 * Real.exp (C₁ * (Real.log (Real.log t)) ^ (1 - ε'')) :=
    by linarith
  have hpow_le : (Real.log (Real.log t)) ^ (1 - ε'') ≤ (Real.log n) ^ (1 - ε'') :=
    Real.rpow_le_rpow (by linarith) hllt_le_logn h1e''_nn
  have hlogn_pow_ge1 : (1 : ℝ) ≤ (Real.log n) ^ (1 - ε'') :=
    Real.one_le_rpow (by linarith) h1e''_nn
  have hexp_lt : 146 * Real.exp (C₁ * (Real.log (Real.log t)) ^ (1 - ε'')) <
      Real.exp (Real.log n ^ (1 - ε')) := by
    have hlog146_nn : 0 ≤ Real.log 146 := Real.log_nonneg (by norm_num)
    have hsum_lt : Real.log 146 + C₁ * (Real.log (Real.log t)) ^ (1 - ε'') <
        Real.log n ^ (1 - ε') := by
      have h1 : Real.log 146 + C₁ * (Real.log (Real.log t)) ^ (1 - ε'') <
          K * (Real.log n) ^ (1 - ε'') := by
        have h1a : Real.log 146 ≤ Real.log 146 * (Real.log n) ^ (1 - ε'') :=
          le_mul_of_one_le_right hlog146_nn hlogn_pow_ge1
        have h1b : C₁ * (Real.log (Real.log t)) ^ (1 - ε'') ≤
            C₁ * (Real.log n) ^ (1 - ε'') := mul_le_mul_of_nonneg_left hpow_le hC₁.le
        have h1c : (Real.log 146 + C₁) * (Real.log n) ^ (1 - ε'') + 1 ≤
            K * (Real.log n) ^ (1 - ε'') := by
          have : K * (Real.log n) ^ (1 - ε'') =
              (Real.log 146 + C₁) * (Real.log n) ^ (1 - ε'') + (Real.log n) ^ (1 - ε'') := by
            dsimp only [K]; ring
          linarith
        linarith
      exact lt_of_lt_of_le h1 (hX₁ (Real.log n) hlogn_ge_X₁)
    calc 146 * Real.exp (C₁ * (Real.log (Real.log t)) ^ (1 - ε''))
        = Real.exp (Real.log 146 + C₁ * (Real.log (Real.log t)) ^ (1 - ε'')) := by
          rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ < Real.exp (Real.log n ^ (1 - ε')) := Real.exp_lt_exp.mpr hsum_lt
  have hnm_lt : (n : ℝ) / (m : ℝ) < Real.exp (Real.log n ^ (1 - ε')) :=
    lt_of_le_of_lt hratio_hi hexp_lt
  rw [div_lt_iff₀ (Real.exp_pos _)]
  rw [div_lt_iff₀ hm_pos] at hnm_lt
  linarith

/-- **Proposition 1.10 (ratio bound)** of Matomäki–Radziwiłł–Shao–Tao–Teräväinen
(arXiv:2106.03335). -/
theorem proposition1_10_ratio : Proposition1_10_ratio := by
  intro ε ε' ε'' C₁ hε hε1 hε' hε'ε'' hε''1 hC₁
  obtain ⟨t₁, ht₁⟩ := ratio_bound_of_close_solution hε hε1 hε' hε'ε'' hε''1 hC₁
  exact ⟨t₁, fun t n m n' m' ht hch hch' hm h2m _ _ hm' hn' hclose =>
    ht₁ t n m n' m' ht hch hch' hm h2m hm' hn' hclose⟩

/-- **Proposition 1.10** (Kane-type estimate) of Matomäki–Radziwiłł–Shao–Tao–Teräväinen
(arXiv:2106.03335). -/
theorem proposition1_10 : Proposition1_10 := by
  intro ε ε' C₁ hε hε1 hε' hε'1 hC₁
  set ε₀ : ℝ := ε' / 2
  have hε₀_pos : 0 < ε₀ := by positivity
  have hε₀_lt : ε₀ < ε' := by dsimp only [ε₀]; linarith
  obtain ⟨t₁, ht₁⟩ := ratio_bound_of_close_solution hε hε1 hε₀_pos hε₀_lt hε'1 hC₁
  obtain ⟨t₂, ht₂⟩ := corollary2_3 (ε := (2 : ℝ) / 5) (by norm_num) (by norm_num)
  obtain ⟨X₁, _, hX₁⟩ :=
    mul_rpow_le_rpow_eventually (a := 1 - ε₀) (b := 1) (C := 10) (by linarith)
  obtain ⟨X₂, _, hX₂⟩ :=
    mul_rpow_le_rpow_eventually (a := 1 - ε') (b := 1) (C := (250 / 9) * C₁) (by linarith)
  set L₀ : ℝ := max (max X₁ X₂) 2
  set T₀ : ℝ := Real.exp (Real.exp L₀)
  refine ⟨max (max 2 (⌈T₀⌉₊ + 1)) (max t₁ t₂), fun t n m ht hch hm_lo h2m => ?_⟩
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) ht)
  have htt₁ : t₁ ≤ t := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ht)
  have htt₂ : t₂ ≤ t := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ht)
  have hT₀_le : T₀ ≤ (t : ℝ) := by
    have : (⌈T₀⌉₊ : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast (show ⌈T₀⌉₊ ≤ t by
        have := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) ht); omega)
    exact le_trans (Nat.le_ceil T₀) this
  set S : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧ p.2 < m ∧ n < p.1 ∧ 2 * p.2 ≤ p.1 ∧
      ((m : ℝ) - p.2) + ((p.1 : ℝ) - n) ≤ Real.exp (C₁ * (Real.log (Real.log t)) ^ (1 - ε'))}
  rcases S.eq_empty_or_nonempty with hSempty | ⟨⟨n₀, m₀⟩, hp₀⟩
  · simp [hSempty]
  -- Extract the ratio bound from the witness `(n₀, m₀) ∈ S`
  dsimp [S] at hp₀
  have hclose₀ : (n₀ : ℝ) - n ≤ Real.exp (C₁ * (Real.log (Real.log t)) ^ (1 - ε')) := by
    have hm₀_nn : (0 : ℝ) ≤ (m : ℝ) - m₀ := by
      have : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hp₀.2.1.le
      linarith
    linarith [hp₀.2.2.2.2]
  have hratio : (n : ℝ) / Real.exp (Real.log n ^ (1 - ε₀)) < (m : ℝ) :=
    ht₁ t n m n₀ m₀ htt₁ hch hp₀.1 hm_lo h2m hp₀.2.1 hp₀.2.2.1 hclose₀
  -- Deduce `n^(9/10) ≤ m`
  have hlogt_ge : Real.exp L₀ ≤ Real.log t := by
    simpa [T₀, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT₀_le
  have hllt_ge : L₀ ≤ Real.log (Real.log t) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlogt_ge
  have hlogt_pos : 0 < Real.log t := lt_of_lt_of_le (Real.exp_pos _) hlogt_ge
  have hllt_le_logn : Real.log (Real.log t) ≤ Real.log n :=
    Real.log_le_log hlogt_pos (log_t_le_n ht2 hch)
  have hlogn_ge_L₀ : L₀ ≤ Real.log n := le_trans hllt_ge hllt_le_logn
  have hlogn_ge_X₁ : X₁ ≤ Real.log n :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogn_ge_L₀
  have hlogn_ge_X₂ : X₂ ≤ Real.log n :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlogn_ge_L₀
  have hllt_ge2 : 2 ≤ Real.log (Real.log t) := le_trans (le_max_right _ _) hllt_ge
  have hlogn_ge2 : 2 ≤ Real.log n := le_trans (le_max_right _ _) hlogn_ge_L₀
  obtain ⟨hm_ge1, hmn_lt, _⟩ := solution_bounds ht2 hch
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hexp_le_n10 : Real.exp (Real.log n ^ (1 - ε₀)) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := by
    have h1 := hX₁ (Real.log n) hlogn_ge_X₁
    rw [Real.rpow_one] at h1
    have h2 : Real.log n ^ (1 - ε₀) ≤ (1 / 10 : ℝ) * Real.log n := by linarith
    calc Real.exp (Real.log n ^ (1 - ε₀))
        ≤ Real.exp ((1 / 10 : ℝ) * Real.log n) := Real.exp_le_exp.mpr h2
      _ = (n : ℝ) ^ ((1 : ℝ) / 10) := by
          rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
  have hm_ge_n910 : (n : ℝ) ^ ((1 : ℝ) / 2 + (2 : ℝ) / 5) ≤ (m : ℝ) := by
    have h910 : (n : ℝ) ^ ((1 : ℝ) / 2 + (2 : ℝ) / 5) = (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 10) := by
      rw [eq_div_iff (Real.rpow_pos_of_pos hn_pos _).ne', ← Real.rpow_add hn_pos]
      norm_num
    rw [h910]
    have hdiv : (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 10) ≤
        (n : ℝ) / Real.exp (Real.log n ^ (1 - ε₀)) :=
      div_le_div_of_nonneg_left hn_pos.le (Real.exp_pos _) hexp_le_n10
    exact le_trans hdiv hratio.le
  -- Apply Corollary 2.3 with `ε = 2/5`
  have hcor := ht₂ t n m htt₂ hch h2m hm_ge_n910
  set CSet : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧ p.2 < m ∧
      (m : ℝ) - (m : ℝ) ^ (((2 : ℝ) / 5) / 10) ≤ (p.2 : ℝ)}
  have hCfin : CSet.Finite := (finite_solutions ht2).subset (fun p hp => hp.1)
  have hsub : S ⊆ CSet := by
    rintro ⟨n', m'⟩ ⟨hch', hm'_lt, hn'_gt, _, hclose'⟩
    refine ⟨hch', hm'_lt, ?_⟩
    have hm_sub : (m : ℝ) - (m' : ℝ) ≤ Real.exp (C₁ * (Real.log (Real.log t)) ^ (1 - ε')) := by
      have hn'_nn : (0 : ℝ) ≤ (n' : ℝ) - n := by
        have : (n : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hn'_gt.le
        linarith
      linarith
    have hexp_le_m : Real.exp (C₁ * (Real.log (Real.log t)) ^ (1 - ε')) ≤
        (m : ℝ) ^ (((2 : ℝ) / 5) / 10) := by
      have hlogm_ge : (9 / 10 : ℝ) * Real.log n ≤ Real.log m := by
        have h1 := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hm_ge_n910
        rw [Real.log_rpow hn_pos] at h1
        linarith
      have hpow_le : (Real.log (Real.log t)) ^ (1 - ε') ≤ (Real.log n) ^ (1 - ε') :=
        Real.rpow_le_rpow (by linarith) hllt_le_logn (by linarith)
      have hX2_le := hX₂ (Real.log n) hlogn_ge_X₂
      rw [Real.rpow_one] at hX2_le
      have hcoeff : C₁ * (Real.log (Real.log t)) ^ (1 - ε') ≤
          (((2 : ℝ) / 5) / 10) * Real.log m := by
        have h1 : C₁ * (Real.log (Real.log t)) ^ (1 - ε') ≤
            C₁ * (Real.log n) ^ (1 - ε') := mul_le_mul_of_nonneg_left hpow_le hC₁.le
        linarith
      calc Real.exp (C₁ * (Real.log (Real.log t)) ^ (1 - ε'))
          ≤ Real.exp ((((2 : ℝ) / 5) / 10) * Real.log m) := Real.exp_le_exp.mpr hcoeff
        _ = (m : ℝ) ^ (((2 : ℝ) / 5) / 10) := by
            rw [Real.rpow_def_of_pos hm_pos]; congr 1; ring
    linarith
  exact le_trans (Set.ncard_le_ncard hsub hCfin) hcor

end SingmastersConjecture
