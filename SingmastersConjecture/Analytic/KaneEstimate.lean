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
@[expose] public section
open Real SingmastersConjecture.Analytic
namespace SingmastersConjecture
lemma log_le_rpow_div {x α : ℝ} (hx : 0 < x) (hα : 0 < α) : Real.log x ≤ x ^ α / α := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1; rw [le_div_iff₀ hα]; linarith
private lemma mvt_sub {a b u v : ℝ} {f f' : ℝ → ℝ} (ha : a ≤ u) (huv : u < v) (hb : v ≤ b)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) :
    ∃ c ∈ Set.Ioo u v, f' c = (f v - f u) / (v - u) :=
  exists_hasDerivAt_eq_slope f f' huv
    (fun x hx => (hf x ⟨ha.trans hx.1, hx.2.trans hb⟩).continuousAt.continuousWithinAt)
    (fun x hx => hf x ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩)
lemma not_three_int_points {a b : ℝ} {f f' f'' : ℝ → ℝ} (hab : a < b)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x ∈ Set.Icc a b, 0 < |f'' x| ∧ |f'' x| < 2 / (b - a) ^ 3)
    {m₁ m₂ m₃ n₁ n₂ n₃ : ℤ}
    (hm₁_ge : a ≤ (m₁ : ℝ)) (hm₁₂ : m₁ < m₂) (hm₂₃ : m₂ < m₃) (hm₃_le : (m₃ : ℝ) ≤ b)
    (h1 : f (m₁ : ℝ) = (n₁ : ℝ)) (h2 : f (m₂ : ℝ) = (n₂ : ℝ)) (h3 : f (m₃ : ℝ) = (n₃ : ℝ)) :
    False := by
  have hm₁₂R : (m₁ : ℝ) < m₂ := by exact_mod_cast hm₁₂
  have hm₂₃R : (m₂ : ℝ) < m₃ := by exact_mod_cast hm₂₃
  obtain ⟨c₁, hc₁, hslope₁⟩ := mvt_sub hm₁_ge hm₁₂R (hm₂₃R.le.trans hm₃_le) hf
  obtain ⟨c₂, hc₂, hslope₂⟩ := mvt_sub (hm₁_ge.trans hm₁₂R.le) hm₂₃R hm₃_le hf
  have hc₁₂ : c₁ < c₂ := hc₁.2.trans hc₂.1
  obtain ⟨ξ, hξ, hslope'⟩ := mvt_sub (hm₁_ge.trans hc₁.1.le) hc₁₂ (hc₂.2.le.trans hm₃_le) hf'
  obtain ⟨hpos_f'', hlt_f''⟩ :=
    hf'' ξ ⟨hm₁_ge.trans (hc₁.1.trans hξ.1).le, (hξ.2.trans hc₂.2).le.trans hm₃_le⟩
  let K : ℤ := (n₃ - n₂) * (m₂ - m₁) - (n₂ - n₁) * (m₃ - m₂)
  have hd1 := sub_pos.mpr hm₁₂R; have hd2 := sub_pos.mpr hm₂₃R; have hdc := sub_pos.mpr hc₁₂
  have hprod_pos : 0 < ((m₃ : ℝ) - m₂) * ((m₂ : ℝ) - m₁) * (c₂ - c₁) := by positivity
  have hK_eq : (K : ℝ) = f'' ξ * (((m₃ : ℝ) - m₂) * ((m₂ : ℝ) - m₁) * (c₂ - c₁)) := by
    rw [hslope', hslope₁, hslope₂, h1, h2, h3]; simp only [K]; push_cast
    field_simp [hd1.ne', hd2.ne', hdc.ne']
  have hK_ne : K ≠ 0 := fun hK0 => by
    have h0 : (K : ℝ) = 0 := by exact_mod_cast hK0
    rw [h0] at hK_eq; rcases mul_eq_zero.mp hK_eq.symm with hf0 | hp0
    · exact hpos_f''.ne' (by simp [hf0])
    · linarith
  have hK_ge1 : (1 : ℝ) ≤ |(K : ℝ)| := by exact_mod_cast Int.one_le_abs hK_ne
  have hamgm : 4 * (((m₃ : ℝ) - m₂) * ((m₂ : ℝ) - m₁)) ≤ (b - a) ^ 2 := by
    have hsq : ((m₃ : ℝ) - m₁) ^ 2 ≤ (b - a) ^ 2 := by
      nlinarith [show (m₃ : ℝ) - m₁ ≤ b - a by linarith]
    nlinarith [sq_nonneg (((m₃ : ℝ) - m₂) - ((m₂ : ℝ) - m₁))]
  have hprod_lt : ((m₃ : ℝ) - m₂) * ((m₂ : ℝ) - m₁) * (c₂ - c₁) < (b - a) ^ 3 / 4 := by
    have : 4 * (((m₃ : ℝ) - m₂) * ((m₂ : ℝ) - m₁)) * (c₂ - c₁) < (b - a) ^ 2 * (b - a) := by
      nlinarith [mul_pos hd2 hd1, show c₂ - c₁ < b - a by linarith [hc₁.1, hc₂.2]]
    linarith
  rw [hK_eq, abs_mul, abs_of_pos hprod_pos] at hK_ge1
  have hmul := mul_lt_mul'' hlt_f'' hprod_lt hpos_f''.le hprod_pos.le
  have hba_ne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  linarith [show (2 / (b - a) ^ 3) * ((b - a) ^ 3 / 4) = 1 / 2 by field_simp [hba_ne]; norm_num]
private lemma int_pts_finite (a b : ℝ) (f : ℝ → ℝ) :
    {k : ℤ | a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b ∧ ∃ q : ℤ, f (k : ℝ) = (q : ℝ)}.Finite :=
  (Finset.Icc ⌈a⌉ ⌊b⌋).finite_toSet.subset fun _ hk =>
    Finset.mem_coe.mpr <| Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hk.1, Int.le_floor.mpr hk.2.1⟩
lemma ncard_int_points_le_two {a b : ℝ} {f f' f'' : ℝ → ℝ} (hab : a < b)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x ∈ Set.Icc a b, 0 < |f'' x| ∧ |f'' x| < 2 / (b - a) ^ 3) :
    {k : ℤ | a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b ∧ ∃ q : ℤ, f (k : ℝ) = (q : ℝ)}.ncard ≤ 2 := by
  have hZfin := int_pts_finite a b f
  rw [← hZfin.coe_toFinset, Set.ncard_coe_finset]; by_contra! hgt
  set s := hZfin.toFinset
  let m₁ := s.min' (Finset.card_pos.mp (by omega))
  have hm₁ : m₁ ∈ s := s.min'_mem _
  have hs₁ : 2 ≤ (s.erase m₁).card := by rw [Finset.card_erase_of_mem hm₁]; omega
  let m₂ := (s.erase m₁).min' (Finset.card_pos.mp (by omega))
  have hm₂₁ : m₂ ∈ s.erase m₁ := (s.erase m₁).min'_mem _
  have hm₂ : m₂ ∈ s := Finset.mem_of_mem_erase hm₂₁
  obtain ⟨m₃, hm₃₂⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hm₂₁]; omega : 0 < ((s.erase m₁).erase m₂).card)
  have hm₃₁ : m₃ ∈ s.erase m₁ := Finset.mem_of_mem_erase hm₃₂
  obtain ⟨h1a, _, n₁, hn₁⟩ := hZfin.mem_toFinset.mp hm₁
  obtain ⟨_, _, n₂, hn₂⟩ := hZfin.mem_toFinset.mp hm₂
  obtain ⟨_, h3b, n₃, hn₃⟩ := hZfin.mem_toFinset.mp (Finset.mem_of_mem_erase hm₃₁)
  exact not_three_int_points hab hf hf' hf'' h1a
    ((s.min'_le m₂ hm₂).lt_of_ne (Finset.ne_of_mem_erase hm₂₁).symm)
    (((s.erase m₁).min'_le m₃ hm₃₁).lt_of_ne (Finset.ne_of_mem_erase hm₃₂).symm) h3b hn₁ hn₂ hn₃
theorem corollary2_3 {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ t₀ : ℕ, ∀ (t n m : ℕ), t₀ ≤ t →
      n.choose m = t → 2 * m ≤ n → (n : ℝ) ^ ((1 : ℝ) / 2 + ε) ≤ (m : ℝ) →
      {p : ℕ × ℕ | p.1.choose p.2 = t ∧ p.2 < m ∧
        (m : ℝ) - (m : ℝ) ^ (ε / 10) ≤ (p.2 : ℝ)}.ncard ≤ 1 := by
  set C₀ : ℝ := 17920 * Real.exp 5 * 2304; have hC₀_pos : 0 < C₀ := by positivity
  set M₀ : ℝ := max (max 20 ((48 : ℝ) ^ ((5 : ℝ) / 2))) ((16 * C₀ / ε ^ 2) ^ (2 / ε) + 1)
  have hM₀_ge20 : 20 ≤ M₀ := (le_max_left _ _).trans (le_max_left _ _)
  have ⟨hM₀_pos, hα_pos⟩ : 0 < M₀ ∧ (0 : ℝ) < 1 / 2 + ε := ⟨by linarith, by linarith⟩
  set T₀ : ℝ := Real.exp (M₀ ^ ((1 / 2 + ε)⁻¹ : ℝ))
  refine ⟨max 2 (⌈T₀⌉₊ + 1), fun t n m ht hch h2m hm_big => ?_⟩
  have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
  have ht1 : (1 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 1 < t)
  have hT₀_le : T₀ ≤ (t : ℝ) := (Nat.le_ceil T₀).trans
    (by exact_mod_cast (by have := (le_max_right _ _).trans ht; omega : ⌈T₀⌉₊ ≤ t))
  have hM₀_le_m : M₀ ≤ (m : ℝ) := by
    have h1 : M₀ ^ ((1 / 2 + ε)⁻¹ : ℝ) ≤ (n : ℝ) := le_trans
      (by simpa [T₀, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT₀_le)
      (log_t_le_n ht2 hch)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hM₀_pos.le _) h1 hα_pos.le
    rw [← Real.rpow_mul hM₀_pos.le, inv_mul_cancel₀ hα_pos.ne', Real.rpow_one] at h2
    exact h2.trans hm_big
  have hm_ge20 : (20 : ℝ) ≤ (m : ℝ) := hM₀_ge20.trans hM₀_le_m
  have ⟨hm_pos, hm_ge1⟩ : (0 : ℝ) < m ∧ (1 : ℝ) ≤ m := ⟨by linarith, by linarith⟩
  obtain ⟨hm_ge1N, hmn_lt, _⟩ := solution_bounds ht2 hch
  have hn_eq : curve (t : ℝ) (m : ℝ) = (n : ℝ) := curve_nat_eq ht2 hm_ge1N hmn_lt.le hch
  have h2m_curve : 2 * (m : ℝ) ≤ curve (t : ℝ) (m : ℝ) := by rw [hn_eq]; exact_mod_cast h2m
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogt_div_m : Real.log t / (m : ℝ) < 12 * Real.log m := by
    have hhi := (prop2_1_size ht1 (by linarith) h2m_curve).2.1
    rw [hn_eq, Real.log_div hn_pos.ne' hm_pos.ne'] at hhi
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hm_big
    rw [Real.log_rpow hn_pos] at h1
    nlinarith [Real.log_pos (by linarith : (1 : ℝ) < m),
      Real.log_nonneg (by linarith : (1 : ℝ) ≤ n)]
  let a : ℝ := (m : ℝ) - (m : ℝ) ^ (ε / 10); let b : ℝ := (m : ℝ)
  have hba_eq : b - a = (m : ℝ) ^ (ε / 10) := by simp [a, b]
  have hab : a < b := by linarith [Real.rpow_pos_of_pos hm_pos (ε / 10)]
  have ha_ge_half : (m : ℝ) / 2 ≤ a := by
    have hp1 : (m : ℝ) ^ (ε / 10) ≤ (m : ℝ) ^ ((1 : ℝ) / 10) :=
      Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
    have hp2 : (m : ℝ) ^ ((1 : ℝ) / 10) ≤ (m : ℝ) / 2 := by
      refine le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) (by positivity) ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
      have h9 : (1024 : ℝ) ≤ (m : ℝ) ^ 9 :=
        (by norm_num : (1024 : ℝ) ≤ 20 ^ 9).trans (pow_le_pow_left₀ (by norm_num) hm_ge20 9)
      nlinarith [show ((m : ℝ) / 2) ^ 10 = (m : ℝ) * (m : ℝ) ^ 9 / 1024 by ring]
    linarith
  have hf : ∀ x ∈ Set.Icc a b, HasDerivAt (curve (t : ℝ)) (curveDeriv (t : ℝ) x) x :=
    fun x hx => hasDerivAt_curve ht1 (by linarith [hx.1])
  have hf' : ∀ x ∈ Set.Icc a b, HasDerivAt (curveDeriv (t : ℝ)) (curveDeriv2 (t : ℝ) x) x :=
    fun x hx => hasDerivAt_curveDeriv ht1 (by linarith [hx.1])
  have hf'' : ∀ x ∈ Set.Icc a b,
      0 < |curveDeriv2 (t : ℝ) x| ∧ |curveDeriv2 (t : ℝ) x| < 2 / (b - a) ^ 3 := by
    intro x hx
    have hx_ge_half : (m : ℝ) / 2 ≤ x := ha_ge_half.trans hx.1
    have ⟨hx_ge10, hx_pos⟩ : 10 ≤ x ∧ 0 < x := ⟨by linarith, by linarith⟩
    have h2x : 2 * x ≤ curve (t : ℝ) x := two_mul_le_curve_of_le ht1 hx_pos hx.2 h2m_curve
    have hc2_pos : 0 < curveDeriv2 (t : ℝ) x := curveDeriv2_pos ht1 hx_pos h2x
    rw [abs_of_pos hc2_pos]; refine ⟨hc2_pos, ?_⟩
    have hcurve_x_lt : curve (t : ℝ) x < Real.exp 5 * (n : ℝ) := by
      have hx_hi := (prop2_1_size ht1 hx_ge10 h2x).2.2.2
      have hm_lo := (prop2_1_size ht1 (by linarith) h2m_curve).2.2.1
      rw [hn_eq, Real.rpow_def_of_pos (by positivity), mul_one_div] at hm_lo
      rw [Real.rpow_def_of_pos (by positivity), mul_one_div] at hx_hi
      have hdiff_le : Real.log t / x - Real.log t / (m : ℝ) ≤ 1 := by
        rw [show Real.log t / x - Real.log t / (m : ℝ) =
          (Real.log t / (m : ℝ)) * (((m : ℝ) - x) / x) by field_simp]
        have hfr : ((m : ℝ) - x) / x ≤ 2 * (m : ℝ) ^ (ε / 10 - 1) := by
          refine (div_le_div₀ (Real.rpow_nonneg hm_pos.le _) (by linarith [hx.1])
            (by positivity) hx_ge_half).trans_eq ?_
          rw [Real.rpow_sub hm_pos, Real.rpow_one]; field_simp
        have hlm : Real.log m ≤ 2 * (m : ℝ) ^ ((1 : ℝ) / 2) := by
          linarith [log_le_rpow_div hm_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hp1 : (Real.log t / (m : ℝ)) * (((m : ℝ) - x) / x) ≤
            48 * (m : ℝ) ^ (ε / 10 - 1 / 2) := by
          calc (Real.log t / (m : ℝ)) * (((m : ℝ) - x) / x)
              ≤ (12 * Real.log m) * (2 * (m : ℝ) ^ (ε / 10 - 1)) :=
                mul_le_mul hlogt_div_m.le hfr (div_nonneg (by linarith [hx.2]) hx_pos.le)
                  (by positivity)
            _ ≤ (12 * (2 * (m : ℝ) ^ ((1 : ℝ) / 2))) * (2 * (m : ℝ) ^ (ε / 10 - 1)) := by gcongr
            _ = 48 * (m : ℝ) ^ (ε / 10 - 1 / 2) := by
                rw [show (12 * (2 * (m : ℝ) ^ ((1 : ℝ) / 2))) * (2 * (m : ℝ) ^ (ε / 10 - 1)) =
                  48 * ((m : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ (ε / 10 - 1)) by ring,
                  ← Real.rpow_add hm_pos]; congr 2; ring
        have h48 : (48 : ℝ) ≤ (m : ℝ) ^ ((2 : ℝ) / 5) := by
          have h1 : (48 : ℝ) ^ ((5 : ℝ) / 2) ≤ (m : ℝ) :=
            ((le_max_right _ _).trans (le_max_left _ _)).trans hM₀_le_m
          have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 2 / 5)
          rwa [← Real.rpow_mul (by norm_num), show (5 : ℝ) / 2 * (2 / 5) = 1 by norm_num,
            Real.rpow_one] at h2
        calc (Real.log t / (m : ℝ)) * (((m : ℝ) - x) / x)
            ≤ 48 * (m : ℝ) ^ (-(2 : ℝ) / 5) :=
              hp1.trans (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)) (by norm_num))
          _ ≤ (m : ℝ) ^ ((2 : ℝ) / 5) * (m : ℝ) ^ (-(2 : ℝ) / 5) := by gcongr
          _ = 1 := by rw [← Real.rpow_add hm_pos]; norm_num
      have hexp_x : Real.exp (Real.log t / x) ≤ Real.exp 1 * Real.exp (Real.log t / (m : ℝ)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      have h5 : Real.exp 5 * Real.exp (-3) = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      have h1 : Real.exp 1 * x * Real.exp (Real.log t / x) ≤
          Real.exp 5 * (Real.exp (-3) * (m : ℝ) * Real.exp (Real.log t / (m : ℝ))) := by
        calc Real.exp 1 * x * Real.exp (Real.log t / x)
            ≤ Real.exp 1 * (m : ℝ) * (Real.exp 1 * Real.exp (Real.log t / (m : ℝ))) := by
              have := hx.2; gcongr
          _ = Real.exp 5 * (Real.exp (-3) * (m : ℝ) * Real.exp (Real.log t / (m : ℝ))) := by
              linear_combination -(m : ℝ) * Real.exp (Real.log t / (m : ℝ)) * h5
      linarith [mul_lt_mul_of_pos_left hm_lo (Real.exp_pos 5)]
    have hc2_hi := (prop2_1_deriv2 ht1 hx_ge10 h2x).2
    have hlogt_x2 : Real.log t / x ^ 2 < 48 * Real.log m / (m : ℝ) := by
      have h1 : Real.log t / x ^ 2 ≤ Real.log t / ((m : ℝ) / 2) ^ 2 :=
        div_le_div_of_nonneg_left (Real.log_pos ht1).le (by positivity)
          (pow_le_pow_left₀ (by positivity) hx_ge_half 2)
      have h2 := mul_lt_mul_of_pos_left hlogt_div_m (by positivity : (0 : ℝ) < 4 / m)
      linarith [show Real.log t / ((m : ℝ) / 2) ^ 2 =
        (4 / (m : ℝ)) * (Real.log t / (m : ℝ)) by field_simp; ring,
        show (4 / (m : ℝ)) * (12 * Real.log m) = 48 * Real.log m / (m : ℝ) by ring]
    have hc2_m : curveDeriv2 (t : ℝ) x < C₀ * ((n : ℝ) / (m : ℝ) ^ 2) * (Real.log m) ^ 2 := by
      have hsq := pow_lt_pow_left₀ hlogt_x2
        (div_nonneg (Real.log_pos ht1).le (sq_nonneg x)) (by norm_num : 2 ≠ 0)
      have h1 := mul_lt_mul''
        (by linarith : 17920 * curve (t : ℝ) x < 17920 * (Real.exp 5 * (n : ℝ))) hsq
        (by linarith) (sq_nonneg _)
      have h2 : 17920 * (Real.exp 5 * (n : ℝ)) * (48 * Real.log m / (m : ℝ)) ^ 2 =
          C₀ * ((n : ℝ) / (m : ℝ) ^ 2) * (Real.log m) ^ 2 := by dsimp only [C₀]; ring
      linarith
    rw [show (b - a) ^ 3 = (m : ℝ) ^ (3 * ε / 10) by
        rw [hba_eq, ← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; congr 1; ring,
      lt_div_iff₀ (Real.rpow_pos_of_pos hm_pos _)]
    have hn_le_rpow : (n : ℝ) ≤ (m : ℝ) ^ ((1 / 2 + ε)⁻¹ : ℝ) := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) hm_big (inv_nonneg.mpr hα_pos.le)
      rwa [← Real.rpow_mul hn_pos.le, mul_inv_cancel₀ hα_pos.ne', Real.rpow_one] at h
    have hexp_bound : ((1 / 2 + ε)⁻¹ : ℝ) - 2 + 3 * ε / 10 ≤ -ε := by
      have hprod : (1 / 2 + ε) * (((1 / 2 + ε)⁻¹ : ℝ) - 2 + 3 * ε / 10 + ε) ≤ 0 := by
        rw [show (1 / 2 + ε) * (((1 / 2 + ε)⁻¹ : ℝ) - 2 + 3 * ε / 10 + ε) =
          ε * (13 / 10 * ε - 27 / 20) by field_simp [hα_pos.ne']; ring]
        nlinarith only [hε, hε1]
      nlinarith only [hprod, hα_pos]
    have hratio_le : ((n : ℝ) / (m : ℝ) ^ 2) * (m : ℝ) ^ (3 * ε / 10) ≤ (m : ℝ) ^ (-ε) := by
      calc ((n : ℝ) / (m : ℝ) ^ 2) * (m : ℝ) ^ (3 * ε / 10)
          ≤ ((m : ℝ) ^ ((1 / 2 + ε)⁻¹ : ℝ) / (m : ℝ) ^ 2) * (m : ℝ) ^ (3 * ε / 10) := by gcongr
        _ = (m : ℝ) ^ (((1 / 2 + ε)⁻¹ : ℝ) - 2 + 3 * ε / 10) := by
            rw [div_eq_mul_inv ((m : ℝ) ^ _), ← Real.rpow_natCast (m : ℝ) 2,
              ← Real.rpow_neg hm_pos.le, ← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]; congr 1
        _ ≤ (m : ℝ) ^ (-ε) := Real.rpow_le_rpow_of_exponent_le hm_ge1 hexp_bound
    have hlogm_sq : (Real.log m) ^ 2 ≤ (16 / ε ^ 2) * (m : ℝ) ^ (ε / 2) := by
      have hsq := pow_le_pow_left₀ (Real.log_nonneg hm_ge1)
        (log_le_rpow_div hm_pos (by positivity : 0 < ε / 4)) 2
      have heq : ((m : ℝ) ^ (ε / 4) / (ε / 4)) ^ 2 = (16 / ε ^ 2) * (m : ℝ) ^ (ε / 2) := by
        rw [div_pow, ← Real.rpow_natCast ((m : ℝ) ^ (ε / 4)) 2, ← Real.rpow_mul hm_pos.le,
          show ε / 4 * (2 : ℕ) = ε / 2 by push_cast; ring]
        field_simp [hε.ne']; ring
      linarith only [hsq, heq]
    have h2 : 16 * C₀ / ε ^ 2 < (m : ℝ) ^ (ε / 2) := by
      have hlt_m : (16 * C₀ / ε ^ 2) ^ (2 / ε) < (m : ℝ) := by
        linarith [le_max_right (max 20 ((48 : ℝ) ^ ((5 : ℝ) / 2)))
          ((16 * C₀ / ε ^ 2) ^ (2 / ε) + 1)]
      have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hlt_m
        (by positivity : 0 < ε / 2)
      rwa [← Real.rpow_mul (by positivity), show (2 / ε) * (ε / 2) = 1 by field_simp [hε.ne'],
        Real.rpow_one] at hpow
    have hfinal_lt :=
      calc C₀ * ((n : ℝ) / (m : ℝ) ^ 2) * (Real.log m) ^ 2 * (m : ℝ) ^ (3 * ε / 10)
          = C₀ * (((n : ℝ) / (m : ℝ) ^ 2) * (m : ℝ) ^ (3 * ε / 10)) * (Real.log m) ^ 2 := by ring
        _ ≤ C₀ * (m : ℝ) ^ (-ε) * ((16 / ε ^ 2) * (m : ℝ) ^ (ε / 2)) := by gcongr
        _ = (16 * C₀ / ε ^ 2) * (m : ℝ) ^ (-(ε / 2)) := by
            rw [show C₀ * (m : ℝ) ^ (-ε) * ((16 / ε ^ 2) * (m : ℝ) ^ (ε / 2)) =
              (16 * C₀ / ε ^ 2) * ((m : ℝ) ^ (-ε) * (m : ℝ) ^ (ε / 2)) by ring,
              ← Real.rpow_add hm_pos]; congr 2; ring
        _ < (m : ℝ) ^ (ε / 2) * (m : ℝ) ^ (-(ε / 2)) :=
            mul_lt_mul_of_pos_right h2 (Real.rpow_pos_of_pos hm_pos _)
        _ = 1 := by rw [← Real.rpow_add hm_pos]; simp
    linarith [mul_lt_mul_of_pos_right hc2_m (Real.rpow_pos_of_pos hm_pos (3 * ε / 10))]
  set Z : Set ℤ :=
    {k : ℤ | a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b ∧ ∃ q : ℤ, curve (t : ℝ) (k : ℝ) = (q : ℝ)}
  have hZdiff_card : (Z \ {(m : ℤ)}).ncard ≤ 1 := by
    have hZcard : Z.ncard ≤ 2 := ncard_int_points_le_two hab hf hf' hf''
    have hmZ : (m : ℤ) ∈ Z := ⟨hab.le, le_rfl, (n : ℤ), by simpa using hn_eq⟩
    rw [Set.ncard_sdiff_singleton_of_mem hmZ]; omega
  refine (Set.ncard_le_ncard_of_injOn (fun p : ℕ × ℕ => (p.2 : ℤ)) ?_ ?_
    (int_pts_finite a b _).sdiff).trans hZdiff_card
  · rintro ⟨n', m'⟩ ⟨hch', hm'_lt, ha_le⟩
    obtain ⟨hm'_ge1, hm'n'_lt, _⟩ := solution_bounds ht2 hch'
    exact ⟨⟨by exact_mod_cast ha_le, (by exact_mod_cast hm'_lt.le : (m' : ℝ) ≤ m), (n' : ℤ),
      by simpa using curve_nat_eq ht2 hm'_ge1 hm'n'_lt.le hch'⟩,
      by simp only [Set.mem_singleton_iff, Int.natCast_inj]; omega⟩
  · rintro ⟨n₁, m₁⟩ hp₁ ⟨n₂, m₂⟩ hp₂ hEq
    rcases Int.ofNat.inj hEq with rfl
    obtain ⟨hm₁_ge1, hm₁n₁, _⟩ := solution_bounds ht2 hp₁.1
    have h := (curve_nat_eq ht2 hm₁_ge1 hm₁n₁.le hp₁.1).symm.trans
      (curve_nat_eq ht2 hm₁_ge1 (solution_bounds ht2 hp₂.1).2.1.le hp₂.1)
    rw [show n₁ = n₂ by exact_mod_cast h]
private lemma log_log_bounds {L₀ : ℝ} {t n m : ℕ} (ht2 : 2 ≤ t) (hch : n.choose m = t)
    (hT₀ : ⌈Real.exp (Real.exp L₀)⌉₊ + 1 ≤ t) :
    0 < Real.log t ∧ L₀ ≤ Real.log (Real.log t) ∧ Real.log (Real.log t) ≤ Real.log n := by
  have hle : Real.exp (Real.exp L₀) ≤ (t : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.exp (Real.exp L₀)⌉₊ ≤ t))
  have hlt : Real.exp L₀ ≤ Real.log t := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hle
  have hpos : 0 < Real.log t := (Real.exp_pos _).trans_le hlt
  exact ⟨hpos, by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlt,
    Real.log_le_log hpos (log_t_le_n ht2 hch)⟩
lemma ratio_bound_of_close_solution {ε ε' ε'' C₁ : ℝ}
    (hε : 0 < ε) (_hε1 : ε < 1) (hε' : 0 < ε') (hε'ε'' : ε' < ε'') (hε''1 : ε'' < 1)
    (hC₁ : 0 < C₁) :
    ∃ t₁ : ℕ, ∀ (t n m n' m' : ℕ), t₁ ≤ t →
      n.choose m = t → n'.choose m' = t →
      Real.exp (Real.log n ^ ((2 : ℝ) / 3 + ε)) ≤ (m : ℝ) → 2 * m ≤ n →
      m' < m → n < n' →
      (n' : ℝ) - n ≤ Real.exp (C₁ * (Real.log (Real.log t)) ^ (1 - ε'')) →
      (n : ℝ) / Real.exp (Real.log n ^ (1 - ε')) < (m : ℝ) := by
  have ⟨h1e''_nn, hα_pos⟩ : 0 ≤ 1 - ε'' ∧ (0 : ℝ) < 2 / 3 + ε := ⟨by linarith, by linarith⟩
  set K : ℝ := Real.log 146 + C₁ + 1
  obtain ⟨X₁, _, hX₁⟩ :=
    mul_rpow_le_rpow_eventually (a := 1 - ε'') (b := 1 - ε') (C := K) (by linarith)
  set L₀ : ℝ := max (max X₁ 2) (Real.log 10 ^ ((2 / 3 + ε)⁻¹ : ℝ))
  have hL₀_ge2 : 2 ≤ L₀ := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨max 2 (⌈Real.exp (Real.exp L₀)⌉₊ + 1),
    fun t n m n' m' ht hch hch' hm_lo h2m hm'_lt _ hclose => ?_⟩
  have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
  have ht1 : (1 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 1 < t)
  obtain ⟨_, hllt_ge, hllt_le_logn⟩ := log_log_bounds ht2 hch ((le_max_right _ _).trans ht)
  have hlogn_ge_L₀ : L₀ ≤ Real.log n := hllt_ge.trans hllt_le_logn
  have hm_ge10 : (10 : ℝ) ≤ (m : ℝ) := by
    have hlog10_pos : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hlog10_pos _)
      ((le_max_right _ _).trans hlogn_ge_L₀) hα_pos.le
    rw [← Real.rpow_mul hlog10_pos, inv_mul_cancel₀ hα_pos.ne', Real.rpow_one] at h2
    exact (Real.exp_log (by norm_num : (0 : ℝ) < 10)).symm.trans_le
      ((Real.exp_le_exp.mpr h2).trans hm_lo)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  obtain ⟨hm_ge1, hmn_lt, _⟩ := solution_bounds ht2 hch
  obtain ⟨hm'_ge1, hm'n'_lt, _⟩ := solution_bounds ht2 hch'
  have hn_eq : curve (t : ℝ) (m : ℝ) = (n : ℝ) := curve_nat_eq ht2 hm_ge1 hmn_lt.le hch
  have h2m_curve : 2 * (m : ℝ) ≤ curve (t : ℝ) (m : ℝ) := by rw [hn_eq]; exact_mod_cast h2m
  have hconv := curve_sub_gt_neg_deriv_mul (m' := (m' : ℝ)) ht1
    (by exact_mod_cast (by omega : 0 < m')) (by exact_mod_cast hm'_lt) h2m_curve
  rw [hn_eq, curve_nat_eq ht2 hm'_ge1 hm'n'_lt.le hch'] at hconv
  have hdiff_ge1 : (1 : ℝ) ≤ (m : ℝ) - m' := by
    linarith [show (m' : ℝ) + 1 ≤ m by exact_mod_cast (hm'_lt : m' + 1 ≤ m)]
  have hstep1 : -curveDeriv (t : ℝ) (m : ℝ) ≤ (n' : ℝ) - n := by
    linarith [le_mul_of_one_le_right (neg_nonneg.mpr (curveDeriv_nonpos ht1 hm_pos h2m_curve))
      hdiff_ge1]
  have hprop1 := (prop2_1_deriv1 ht1 hm_ge10 h2m_curve).1; rw [hn_eq] at hprop1
  have hlogt_div_m : (1 / 2 : ℝ) < Real.log t / (m : ℝ) := by
    have hm_le := le_log_div_log_two_of_choose_eq ht2 hch h2m
    rw [le_div_iff₀ (Real.log_pos (by norm_num))] at hm_le; rw [lt_div_iff₀ hm_pos]
    nlinarith [lt_trans (by norm_num : (1 / 2 : ℝ) < 0.6931471803) Real.log_two_gt_d9]
  have hratio_sub : (1 / 144 : ℝ) * ((n : ℝ) / (m : ℝ) - 2) ≤ (n' : ℝ) - n := by
    have hn2m_nn : 0 ≤ (n : ℝ) - 2 * (m : ℝ) := by exact_mod_cast (by omega : 0 ≤ n - 2 * m)
    have h1 : (1 / 144 : ℝ) * ((n : ℝ) / (m : ℝ) - 2) ≤
        (1 / 72 : ℝ) * ((n : ℝ) - 2 * (m : ℝ)) * (Real.log t / (m : ℝ) ^ 2) := by
      rw [show (1 / 144 : ℝ) * ((n : ℝ) / (m : ℝ) - 2) =
          (1 / 72 : ℝ) * (((n : ℝ) - 2 * (m : ℝ)) / (m : ℝ)) * (1 / 2) by field_simp; ring,
        show (1 / 72 : ℝ) * ((n : ℝ) - 2 * (m : ℝ)) * (Real.log t / (m : ℝ) ^ 2) =
          (1 / 72 : ℝ) * (((n : ℝ) - 2 * (m : ℝ)) / (m : ℝ)) * (Real.log t / (m : ℝ)) by field_simp]
      gcongr
    linarith
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (C₁ * (Real.log (Real.log t)) ^ (1 - ε'')) :=
    Real.one_le_exp_iff.mpr (mul_nonneg hC₁.le (Real.rpow_nonneg (by linarith) _))
  have h01 : (0 : ℝ) < 1 := hε'.trans (hε'ε''.trans hε''1)
  have hpow_le : (Real.log (Real.log t)) ^ (1 - ε'') ≤ (Real.log n) ^ (1 - ε'') :=
    Real.rpow_le_rpow (h01.le.trans (by linarith)) hllt_le_logn h1e''_nn
  have hlogn_pow_ge1 : (1 : ℝ) ≤ (Real.log n) ^ (1 - ε'') :=
    Real.one_le_rpow (by linarith) h1e''_nn
  have hexp_lt : 146 * Real.exp (C₁ * (Real.log (Real.log t)) ^ (1 - ε'')) <
      Real.exp (Real.log n ^ (1 - ε')) := by
    rw [show 146 * Real.exp (C₁ * (Real.log (Real.log t)) ^ (1 - ε'')) =
      Real.exp (Real.log 146 + C₁ * (Real.log (Real.log t)) ^ (1 - ε'')) by
      rw [Real.exp_add, Real.exp_log (by norm_num)]]
    refine Real.exp_lt_exp.mpr (lt_of_lt_of_le ?_ (hX₁ (Real.log n)
      (((le_max_left _ _).trans (le_max_left _ _)).trans hlogn_ge_L₀)))
    have h1a := le_mul_of_one_le_right (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 146)) hlogn_pow_ge1
    have h1b := mul_le_mul_of_nonneg_left hpow_le hC₁.le
    have h1c : K * (Real.log n) ^ (1 - ε'') =
        (Real.log 146 + C₁) * (Real.log n) ^ (1 - ε'') + (Real.log n) ^ (1 - ε'') := by
      dsimp only [K]; ring
    linarith
  have hnm_lt : (n : ℝ) / (m : ℝ) < Real.exp (Real.log n ^ (1 - ε')) :=
    (by linarith : (n : ℝ) / (m : ℝ) ≤
      146 * Real.exp (C₁ * (Real.log (Real.log t)) ^ (1 - ε''))).trans_lt hexp_lt
  rw [div_lt_iff₀ (Real.exp_pos _)]; rw [div_lt_iff₀ hm_pos] at hnm_lt; linarith
theorem proposition1_10_ratio : Proposition1_10_ratio := fun _ _ _ _ hε hε1 hε' hε'ε'' hε''1 hC₁ =>
  let ⟨t₁, ht₁⟩ := ratio_bound_of_close_solution hε hε1 hε' hε'ε'' hε''1 hC₁
  ⟨t₁, fun t n m n' m' ht hch hch' hm h2m _ _ hm' hn' hclose =>
    ht₁ t n m n' m' ht hch hch' hm h2m hm' hn' hclose⟩
theorem proposition1_10 : Proposition1_10 := by
  intro ε ε' C₁ hε hε1 hε' hε'1 hC₁
  set ε₀ : ℝ := ε' / 2
  obtain ⟨t₁, ht₁⟩ := ratio_bound_of_close_solution hε hε1 (by positivity : 0 < ε₀)
    (by dsimp only [ε₀]; linarith) hε'1 hC₁
  obtain ⟨t₂, ht₂⟩ := corollary2_3 (ε := (2 : ℝ) / 5) (by norm_num) (by norm_num)
  obtain ⟨X₁, _, hX₁⟩ :=
    mul_rpow_le_rpow_eventually (a := 1 - ε₀) (b := 1) (C := 10) (by dsimp only [ε₀]; linarith)
  obtain ⟨X₂, _, hX₂⟩ :=
    mul_rpow_le_rpow_eventually (a := 1 - ε') (b := 1) (C := (250 / 9) * C₁) (by linarith)
  set L₀ : ℝ := max (max X₁ X₂) 2
  refine ⟨max (max 2 (⌈Real.exp (Real.exp L₀)⌉₊ + 1)) (max t₁ t₂),
    fun t n m ht hch hm_lo h2m => ?_⟩
  have ht2 : 2 ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have htt₁ : t₁ ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  set S : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧ p.2 < m ∧ n < p.1 ∧ 2 * p.2 ≤ p.1 ∧
      ((m : ℝ) - p.2) + ((p.1 : ℝ) - n) ≤ Real.exp (C₁ * (Real.log (Real.log t)) ^ (1 - ε'))}
  rcases S.eq_empty_or_nonempty with hSempty | ⟨⟨n₀, m₀⟩, hp₀⟩
  · simp [hSempty]
  have hm₀_le : (m₀ : ℝ) ≤ m := by exact_mod_cast hp₀.2.1.le
  have hratio : (n : ℝ) / Real.exp (Real.log n ^ (1 - ε₀)) < (m : ℝ) :=
    ht₁ t n m n₀ m₀ htt₁ hch hp₀.1 hm_lo h2m hp₀.2.1 hp₀.2.2.1 (by linarith [hp₀.2.2.2.2])
  obtain ⟨_, hllt_ge, hllt_le_logn⟩ :=
    log_log_bounds ht2 hch ((le_max_right _ _).trans ((le_max_left _ _).trans ht))
  have hlogn_ge_L₀ : L₀ ≤ Real.log n := hllt_ge.trans hllt_le_logn
  have hllt_ge2 : 2 ≤ Real.log (Real.log t) := (le_max_right _ _).trans hllt_ge
  obtain ⟨hm_ge1, hmn_lt, _⟩ := solution_bounds ht2 hch
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hexp_le_n10 : Real.exp (Real.log n ^ (1 - ε₀)) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := by
    have h1 := hX₁ (Real.log n) (((le_max_left _ _).trans (le_max_left _ _)).trans hlogn_ge_L₀)
    rw [Real.rpow_one] at h1; rw [Real.rpow_def_of_pos hn_pos, mul_one_div]
    exact Real.exp_le_exp.mpr (by linarith)
  have hm_ge_n910 : (n : ℝ) ^ ((1 : ℝ) / 2 + (2 : ℝ) / 5) ≤ (m : ℝ) := by
    rw [show (n : ℝ) ^ ((1 : ℝ) / 2 + (2 : ℝ) / 5) = (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 10) by
      rw [eq_div_iff (Real.rpow_pos_of_pos hn_pos _).ne', ← Real.rpow_add hn_pos]; norm_num]
    exact (div_le_div_of_nonneg_left hn_pos.le (Real.exp_pos _) hexp_le_n10).trans hratio.le
  refine (Set.ncard_le_ncard (fun ⟨n', m'⟩ ⟨hch', hm'_lt, hn'_gt, _, hclose'⟩ =>
    ⟨hch', hm'_lt, ?_⟩) ((finite_solutions ht2).subset fun _ hp => hp.1)).trans
    (ht₂ t n m ((le_max_right _ _).trans ((le_max_right _ _).trans ht)) hch h2m hm_ge_n910)
  have hn'_ge : (n : ℝ) ≤ n' := by exact_mod_cast hn'_gt.le
  have hlogm_ge : (9 / 10 : ℝ) * Real.log n ≤ Real.log m := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hm_ge_n910
    rw [Real.log_rpow hn_pos] at h1; linarith
  have hpow_le : (Real.log (Real.log t)) ^ (1 - ε') ≤ (Real.log n) ^ (1 - ε') :=
    Real.rpow_le_rpow (by linarith) hllt_le_logn (by linarith)
  have hX2_le := hX₂ (Real.log n) (((le_max_right _ _).trans (le_max_left _ _)).trans hlogn_ge_L₀)
  rw [Real.rpow_one] at hX2_le
  have hexp_le_m : Real.exp (C₁ * (Real.log (Real.log t)) ^ (1 - ε')) ≤
      (m : ℝ) ^ (((2 : ℝ) / 5) / 10) := by
    rw [Real.rpow_def_of_pos hm_pos]
    exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hpow_le hC₁.le])
  linarith
end SingmastersConjecture
