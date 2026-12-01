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

public import SingmastersConjecture.Outer.Basic
public import SingmastersConjecture.Outer.StrongGlobalBound
public import SingmastersConjecture.Outer.BulkSmoothness
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Global geometric-shell summation for `N(t) = O(√(log t))`

Provides a unified geometric-shell summation engine (`geomTailCoeff`, `geom_tail_bound`) covering
both the dyadic (`q = 2`) and sharp (`q = 33 / 32`) tail bounds, together with
`SubintervalBoundProp`, `tailCoeff`, `leftHalf_tail_bound_of_subinterval`, and the global
`O(√(log t))` / `o(√(log t))` reductions.
-/

@[expose] public section

open Real Filter Topology Asymptotics

namespace SingmastersConjecture.Outer.SqrtLogBound

/-- **Subinterval bound hypothesis** (Steps A–D on one subinterval). -/
def SubintervalBoundProp : Prop :=
  ∃ L3_min : ℝ, ∀ {t : ℕ}, 16 ≤ t →
    L3_min ≤ Real.log (Real.log (Real.log (t : ℝ))) →
    ∀ {M m0 : ℝ},
      3550 * Real.sqrt (Real.log (t : ℝ)) ≤ M →
      M ≤ m0 → m0 ≤ 2 * M →
      m0 ≤ 32 * Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ ((4 : ℝ) / 3) →
      ({p ∈ leftHalfSet t | m0 ≤ (p.2 : ℝ) ∧
        (p.2 : ℝ) ≤ m0 + (63 / 10000000 : ℝ) * M ^ ((1 : ℝ) / 3) *
          (Real.log (t : ℝ)) ^ ((1 : ℝ) / 3)}.ncard : ℝ) ≤
        3 * (Nat.floor ((190 / 2701 : ℝ) * Real.log (t : ℝ) / m0) : ℝ) + 2

/-- Parameterized geometric-shell tail coefficient for shell ratio `q > 1`, degree ratio `ε`,
width constant `γ`, and lower threshold `C`. -/
noncomputable def geomTailCoeff (q ε γ C : ℝ) : ℝ :=
  3 * ε * (q - 1) / γ / (1 - q ^ (-(1 : ℝ) / 3)) * C ^ (-(1 : ℝ) / 3) +
    3 * ε * (q / (q - 1)) / C

/-- The dyadic tail coefficient `K(C)`. -/
noncomputable def tailCoeff (C : ℝ) : ℝ :=
  3 * (190 / 2701 : ℝ) / (63 / 10000000 : ℝ) / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 3)) *
      C ^ (-(1 : ℝ) / 3) +
    6 * (190 / 2701 : ℝ) / C

lemma tailCoeff_eq_geom (C : ℝ) :
    tailCoeff C = geomTailCoeff 2 (190 / 2701) (63 / 10000000) C := by
  unfold tailCoeff geomTailCoeff; ring

/-! ## Logarithmic facts, the `M₀` cutoff, and `tailCoeff` -/

lemma tendsto_log3 :
    Tendsto (fun t : ℕ => Real.log (Real.log (Real.log (t : ℝ)))) atTop atTop :=
  Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

private lemma dyf_pow_le_exp {x : ℝ} (hx : 10 ^ 8 ≤ x) : x ^ 10 ≤ Real.exp x := by
  have h1 := Real.pow_div_factorial_le_exp x (by linarith) 11
  have h11 : ((11 : ℕ).factorial : ℝ) = 39916800 := by norm_num [Nat.factorial]
  have h2 : x ^ 10 ≤ x ^ 11 / ((11 : ℕ).factorial : ℝ) := by
    rw [h11, le_div_iff₀ (by norm_num), pow_succ]
    exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) 10)
  exact h2.trans h1

private lemma dyf_large_t_log_facts {t : ℕ} (ht16 : 16 ≤ t)
    (hL3 : (10 ^ 8 : ℝ) ≤ Real.log (Real.log (Real.log (t : ℝ)))) :
    let L := Real.log (t : ℝ)
    let L₂ := Real.log L
    let L₃ := Real.log L₂
    0 < L ∧ 0 < L₂ ∧ 0 < L₃ ∧ L₃ ^ 10 ≤ L₂ ∧ (10 ^ 8 : ℝ) ≤ L₂ ∧ L₂ ^ 10 ≤ L ∧
      L₃ ^ 2 ≤ L₂ := by
  intro L L₂ L₃
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
  have hL2_pos : 0 < L₂ := by
    have h2 : Real.exp 2 < 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
    have htR : (16 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht16
    have hL_gt2 : 2 < L := by dsimp [L]; rw [Real.lt_log_iff_exp_lt (by positivity)]; linarith
    exact Real.log_pos (by linarith)
  have hL3_pos : 0 < L₃ := by linarith
  have hL2_ge : L₃ ^ 10 ≤ L₂ := by have h := dyf_pow_le_exp hL3; rwa [Real.exp_log hL2_pos] at h
  have hL2_large : (10 ^ 8 : ℝ) ≤ L₂ :=
    hL3.trans ((by rw [pow_one] : L₃ = L₃ ^ 1).le.trans
      ((pow_le_pow_right₀ (by linarith) (by norm_num : 1 ≤ 10)).trans hL2_ge))
  have hL_ge : L₂ ^ 10 ≤ L := by have h := dyf_pow_le_exp hL2_large; rwa [Real.exp_log hL_pos] at h
  exact ⟨hL_pos, hL2_pos, hL3_pos, hL2_ge, hL2_large, hL_ge,
    (pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 10)).trans hL2_ge⟩

/-- Positivity and size facts for `L = log t` and `L₂ = log L` once `log L₂ ≥ 10^8`. -/
theorem dyadic_log_facts {t : ℕ} (ht16 : 16 ≤ t)
    (hL3 : (10 ^ 8 : ℝ) ≤ Real.log (Real.log (Real.log (t : ℝ)))) :
    0 < Real.log (t : ℝ) ∧ 0 < Real.log (Real.log (t : ℝ)) ∧
      (10 ^ 8 : ℝ) ≤ Real.log (Real.log (t : ℝ)) ∧
      Real.log (Real.log (t : ℝ)) ^ 10 ≤ Real.log (t : ℝ) := by
  obtain ⟨h1, h2, -, -, h3, h4, -⟩ := dyf_large_t_log_facts ht16 hL3
  exact ⟨h1, h2, h3, h4⟩

/-- Upper bound `m ≤ 32 * L / L₂^(4/3)` for every `(n, m) ∈ outerLeftSet (1/12) t` at large `t`. -/
theorem snd_le_M0_of_mem_outerLeftSet {t n m : ℕ} (ht16 : 16 ≤ t)
    (hL3 : (10 ^ 8 : ℝ) ≤ Real.log (Real.log (Real.log (t : ℝ))))
    (hp : (n, m) ∈ outerLeftSet (1 / 12) t) :
    (m : ℝ) ≤ 32 * Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ ((4 : ℝ) / 3) := by
  let L : ℝ := Real.log (t : ℝ)
  let L₂ : ℝ := Real.log L
  let L₃ : ℝ := Real.log L₂
  obtain ⟨hL_pos, hL2_pos, -, -, hL2_large, -, hL3_sq⟩ := dyf_large_t_log_facts ht16 hL3
  change (10 ^ 8 : ℝ) ≤ L₃ at hL3
  change (m : ℝ) ≤ 32 * L / L₂ ^ ((4 : ℝ) / 3)
  obtain ⟨hch, hm2, hm_lt, h2m⟩ := hp
  have ht2 : 2 ≤ t := by omega
  have hmn : m ≤ n := by omega
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  by_contra hgt; push Not at hgt
  have hlogm_ge : (1 / 2 : ℝ) * L₂ ≤ Real.log (m : ℝ) := by
    have h1 := Real.log_le_log (by positivity : 0 < 32 * L / L₂ ^ ((4 : ℝ) / 3)) hgt.le
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hL_pos.ne',
      Real.log_rpow hL2_pos] at h1
    nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 32 by norm_num)]
  have hlog_div : Real.log ((n : ℝ) / m) ≤ L₂ ^ ((4 : ℝ) / 3) / 32 := by
    have hpow : ((n : ℝ) / m) ^ m ≤ (t : ℝ) := by simpa [hch] using div_pow_le_choose hmn
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have hle1 : Real.log ((n : ℝ) / m) ≤ L / m := (le_div_iff₀ hmpos).mpr (by linarith)
    have hmul := (div_lt_iff₀ (by positivity : 0 < L₂ ^ ((4 : ℝ) / 3))).mp hgt
    exact hle1.trans ((div_le_div_iff₀ hmpos (by norm_num)).mpr (by linarith))
  have hlogm_le : Real.log (m : ℝ) ≤ L₂ + 1 := by
    have hm_hi := le_log_div_log_two_of_choose_eq ht2 hch h2m
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hm_le2L : (m : ℝ) ≤ 2 * L := hm_hi.trans ((div_le_iff₀ (by linarith)).mpr (by nlinarith))
    have hlog := Real.log_le_log hmpos hm_le2L
    rw [Real.log_mul (by norm_num) hL_pos.ne'] at hlog
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogn_le : Real.log (n : ℝ) ≤ L₂ ^ ((4 : ℝ) / 3) / 16 := by
    have hsplit : Real.log (n : ℝ) = Real.log (m : ℝ) + Real.log ((n : ℝ) / m) := by
      rw [Real.log_div hnpos.ne' hmpos.ne']; ring
    have hcube : (32 * (L₂ + 1)) ^ 3 ≤ (L₂ ^ ((4 : ℝ) / 3)) ^ 3 := by
      rw [← Real.rpow_natCast (L₂ ^ ((4 : ℝ) / 3)) 3, ← Real.rpow_mul (show 0 ≤ L₂ from hL2_pos.le),
        show ((4 : ℝ) / 3) * (3 : ℕ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have : L₂ ^ 4 = L₂ * L₂ ^ 3 := by ring
      nlinarith [sq_nonneg L₂, pow_pos (show 0 < L₂ from hL2_pos) 3]
    have hL2_sub : 32 * (L₂ + 1) ≤ L₂ ^ ((4 : ℝ) / 3) :=
      le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) hcube
    linarith
  have hlogm_lt : Real.log (m : ℝ) < Real.log (n : ℝ) ^ ((3 : ℝ) / 4) := by
    have h := Real.log_lt_log hmpos hm_lt
    rwa [Real.log_exp, show (2 : ℝ) / 3 + 1 / 12 = 3 / 4 by norm_num] at h
  have hrpow_le : Real.log (n : ℝ) ^ ((3 : ℝ) / 4) ≤ L₂ / 8 := by
    have h16 : (16 : ℝ) ^ ((3 : ℝ) / 4) = 8 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
    calc Real.log (n : ℝ) ^ ((3 : ℝ) / 4)
        ≤ (L₂ ^ ((4 : ℝ) / 3) / 16) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) hlogn_le
            (by norm_num)
      _ = (L₂ ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) / (16 : ℝ) ^ ((3 : ℝ) / 4) :=
          Real.div_rpow (by positivity) (by norm_num) _
      _ = L₂ / 8 := by rw [← Real.rpow_mul (show 0 ≤ L₂ from hL2_pos.le), h16]; norm_num
  linarith

/-- The tail coefficient is positive for positive `C`. -/
theorem tailCoeff_pos {C : ℝ} (hC : 0 < C) : 0 < tailCoeff C := by
  have hs : 0 < 1 - (2 : ℝ) ^ (-(1 : ℝ) / 3) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  unfold tailCoeff; positivity

/-- Numerical bound `K(3550) ≤ 10644`. -/
theorem tailCoeff_3550_le : tailCoeff 3550 ≤ 10644 := by
  have hx : (2 : ℝ) ^ (-(1 : ℝ) / 3) < 793701 / 1000000 := by
    refine lt_of_pow_lt_pow_left₀ 3 (by norm_num) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show -(1 : ℝ) / 3 * (3 : ℕ) = -1 by norm_num, Real.rpow_neg_one]; norm_num
  have hy : (152549 / 10000 : ℝ) < (3550 : ℝ) ^ ((1 : ℝ) / 3) := by
    refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
    rw [← Real.rpow_natCast ((3550 : ℝ) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hneg : (3550 : ℝ) ^ (-(1 : ℝ) / 3) = ((3550 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ := by
    rw [neg_div, Real.rpow_neg (by norm_num)]
  have hinv := inv_anti₀ (by norm_num) hy.le
  have hA : 3 * (190 / 2701 : ℝ) / (63 / 10000000 : ℝ) / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 3)) ≤
      3 * (190 / 2701 : ℝ) / (63 / 10000000 : ℝ) / (1 - 793701 / 1000000) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hprod : 3 * (190 / 2701 : ℝ) / (63 / 10000000 : ℝ) / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 3)) *
        (3550 : ℝ) ^ (-(1 : ℝ) / 3) ≤
      3 * (190 / 2701 : ℝ) / (63 / 10000000 : ℝ) / (1 - 793701 / 1000000) *
        (152549 / 10000 : ℝ)⁻¹ := by
    rw [hneg]; exact mul_le_mul hA hinv (by positivity) (by norm_num)
  unfold tailCoeff; linarith

/-- `K(C) → 0` as `C → ∞`. -/
theorem tendsto_tailCoeff_atTop : Filter.Tendsto tailCoeff Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun C : ℝ => C ^ (-(1 : ℝ) / 3)) Filter.atTop (nhds 0) := by
    simpa only [neg_div] using tendsto_rpow_neg_atTop (y := (1 : ℝ) / 3) (by norm_num)
  have h2 : Filter.Tendsto (fun C : ℝ => 6 * (190 / 2701 : ℝ) / C) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  unfold tailCoeff
  simpa using (h1.const_mul (3 * (190 / 2701 : ℝ) / (63 / 10000000 : ℝ) /
    (1 - (2 : ℝ) ^ (-(1 : ℝ) / 3)))).add h2

/-! ## Unified geometric-shell tiling and tail bound -/

/-- Tiling `[a, top]` by subintervals of width `Δ`. -/
lemma geom_tiling {t : ℕ} (ht : 2 ≤ t) {a top Δ K : ℝ} (hΔ : 0 < Δ) (hK : 0 ≤ K) (hat : a ≤ top)
    (hpiece : ∀ m0 : ℝ, a ≤ m0 → m0 ≤ top →
      ({p ∈ leftHalfSet t | m0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ m0 + Δ}.ncard : ℝ) ≤ K) :
    ({p ∈ leftHalfSet t | a ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ top}.ncard : ℝ) ≤
      ((top - a) / Δ + 1) * K := by
  have hnn : 0 ≤ (top - a) / Δ := div_nonneg (sub_nonneg.mpr hat) hΔ.le
  set q : ℕ := Nat.floor ((top - a) / Δ) + 1
  have hq_le : (q : ℝ) ≤ (top - a) / Δ + 1 := by push_cast [q]; linarith [Nat.floor_le hnn]
  let piece : ℕ → Set (ℕ × ℕ) := fun i =>
    {p ∈ leftHalfSet t | a + (i : ℝ) * Δ ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ a + (i : ℝ) * Δ + Δ}
  have hcover : {p ∈ leftHalfSet t | a ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ top} ⊆
      ⋃ i ∈ Finset.range q, piece i := by
    rintro p ⟨hp, hpa, hpt⟩
    have hpnn : 0 ≤ ((p.2 : ℝ) - a) / Δ := div_nonneg (by linarith) hΔ.le
    have hi_lt : Nat.floor (((p.2 : ℝ) - a) / Δ) < q := by
      have := Nat.floor_mono
        (div_le_div_of_nonneg_right (by linarith : (p.2 : ℝ) - a ≤ top - a) hΔ.le)
      omega
    refine Set.mem_iUnion₂.mpr ⟨_, Finset.mem_range.mpr hi_lt, hp, ?_, ?_⟩
    · linarith [(le_div_iff₀ hΔ).mp (Nat.floor_le hpnn)]
    · linarith [(div_lt_iff₀ hΔ).mp (Nat.lt_floor_add_one (((p.2 : ℝ) - a) / Δ))]
  have hpiece_le : ∀ i ∈ Finset.range q, ((piece i).ncard : ℝ) ≤ K := fun i hi => by
    have hi' : i ≤ Nat.floor ((top - a) / Δ) := by have := Finset.mem_range.mp hi; omega
    refine hpiece _ (by nlinarith [Nat.cast_nonneg (α := ℝ) i]) ?_
    have h1 : (i : ℝ) ≤ (top - a) / Δ := (Nat.cast_le.mpr hi').trans (Nat.floor_le hnn)
    linarith [(le_div_iff₀ hΔ).mp h1]
  have hfinU : (⋃ i ∈ Finset.range q, piece i).Finite :=
    (leftHalfSet_finite ht).subset (Set.iUnion₂_subset fun _ _ _ hp => hp.1)
  have h3 : ({p ∈ leftHalfSet t | a ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ top}.ncard : ℝ) ≤
      ∑ i ∈ Finset.range q, ((piece i).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_le_ncard hcover hfinU).trans (Finset.set_ncard_biUnion_le _ _)
  have h4 := (Finset.sum_le_sum hpiece_le).trans_eq
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  exact h3.trans (h4.trans (mul_le_mul_of_nonneg_right hq_le hK))

/-- Covering `[A, B]` by geometric shells `[A q^j, min (q A q^j) B]` for any `q > 1` with
`2 ≤ q ^ kq`. -/
lemma geom_shells {t kq : ℕ} (ht : 2 ≤ t) {q A B : ℝ} (hq : 1 < q) (hkq : 2 ≤ q ^ kq)
    (hA : 0 < A) (hAB : A ≤ B) (F : ℝ → ℝ)
    (hblock : ∀ M : ℝ, A ≤ M → M ≤ B →
      ({p ∈ leftHalfSet t | M ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ min (q * M) B}.ncard : ℝ) ≤ F M) :
    ∃ J : ℕ, J ≤ kq * (Nat.log 2 (Nat.floor (B / A)) + 1) ∧
      (∀ j < J, A * q ^ j ≤ B) ∧
      ({p ∈ leftHalfSet t | A ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ B}.ncard : ℝ) ≤
        ∑ j ∈ Finset.range J, F (A * q ^ j) := by
  classical
  set k : ℕ := Nat.log 2 (Nat.floor (B / A)) + 1
  have hW : B / A < q ^ (kq * k) := by
    have h1 : B / A < ((Nat.floor (B / A) + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have h2 : ((Nat.floor (B / A) + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _)
    have h3 : (2 : ℝ) ^ k ≤ q ^ (kq * k) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hkq k
    exact h1.trans_le (h2.trans h3)
  have hex : ∃ n : ℕ, B / A < q ^ n := ⟨kq * k, hW⟩
  let J : ℕ := Nat.find hex
  have hJ_spec : B / A < q ^ J := Nat.find_spec hex
  have hJ_le : J ≤ kq * k := Nat.find_min' hex hW
  have hJ_pos : 0 < J := by
    by_contra h0
    have hJ0 : J = 0 := by omega
    rw [hJ0, pow_zero] at hJ_spec
    linarith [(one_le_div hA).mpr hAB]
  have hbound : ∀ j < J, A * q ^ j ≤ B := fun j hj => by
    have hle : q ^ j ≤ B / A := not_lt.mp (Nat.find_min hex hj)
    linarith [(le_div_iff₀ hA).mp hle]
  let blk : ℕ → Set (ℕ × ℕ) := fun j =>
    {p ∈ leftHalfSet t | A * q ^ j ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ min (q * (A * q ^ j)) B}
  have hcover : {p ∈ leftHalfSet t | A ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ B} ⊆
      ⋃ j ∈ Finset.range J, blk j := by
    rintro p ⟨hp, hpA, hpB⟩
    let Sp : Finset ℕ := (Finset.range J).filter (fun j => A * q ^ j ≤ (p.2 : ℝ))
    have h0_mem : 0 ∈ Sp := by
      rw [Finset.mem_filter, Finset.mem_range]; exact ⟨hJ_pos, by simpa using hpA⟩
    let j : ℕ := Sp.max' ⟨0, h0_mem⟩
    have hj_mem := Sp.max'_mem ⟨0, h0_mem⟩
    rw [Finset.mem_filter, Finset.mem_range] at hj_mem
    refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_mem.1, hp, hj_mem.2, le_min ?_ hpB⟩
    by_cases hj1 : j + 1 < J
    · have hnot : j + 1 ∉ Sp := fun hm => by have := Sp.le_max' (j + 1) hm; omega
      rw [Finset.mem_filter, Finset.mem_range, not_and] at hnot
      have hlt : (p.2 : ℝ) < A * q ^ (j + 1) := not_le.mp (hnot hj1)
      have heq : q * (A * q ^ j) = A * q ^ (j + 1) := by rw [pow_succ]; ring
      linarith
    · have hj_eq : j + 1 = J := by omega
      have hB_lt : B < A * q ^ J := ((div_lt_iff₀ hA).mp hJ_spec).trans_eq (mul_comm _ _)
      have heq : q * (A * q ^ j) = A * q ^ J := by rw [← hj_eq, pow_succ]; ring
      linarith
  have hfinU : (⋃ j ∈ Finset.range J, blk j).Finite :=
    (leftHalfSet_finite ht).subset (Set.iUnion₂_subset fun _ _ _ hp => hp.1)
  have hcardR : ({p ∈ leftHalfSet t | A ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ B}.ncard : ℝ) ≤
      ∑ j ∈ Finset.range J, ((blk j).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_le_ncard hcover hfinU).trans (Finset.set_ncard_biUnion_le _ _)
  refine ⟨J, hJ_le, hbound, hcardR.trans (Finset.sum_le_sum fun j hj => ?_)⟩
  have hMj_ge : A ≤ A * q ^ j := le_mul_of_one_le_right hA.le (one_le_pow₀ hq.le)
  exact hblock (A * q ^ j) hMj_ge (hbound j (Finset.mem_range.mp hj))

private lemma rpow_third_mul_sqrt {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) :
    (C * Real.sqrt L) ^ ((1 : ℝ) / 3) * L ^ ((1 : ℝ) / 3) = C ^ ((1 : ℝ) / 3) * Real.sqrt L := by
  rw [Real.mul_rpow hC (Real.sqrt_nonneg L), mul_assoc, ← Real.mul_rpow (Real.sqrt_nonneg L) hL]
  congr 1
  rw [show Real.sqrt L * L = Real.sqrt L ^ (3 : ℕ) by rw [pow_succ, Real.sq_sqrt hL]; ring,
    ← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg L)]
  norm_num

/-- Unified geometric-shell tail bound for any ratio `1 < q ≤ 2` (`2 ≤ q ^ kq`), degree ratio `ε`,
width constant `γ`, and lower threshold `Cmin ≤ C`. -/
theorem geom_tail_bound {kq : ℕ} {q ε γ Cmin C δ : ℝ} (hkq1 : 1 ≤ kq) (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hkq : 2 ≤ q ^ kq) (hε : 0 < ε) (hγ : 0 < γ) (hCmin : 32 ≤ Cmin) (hC : Cmin ≤ C) (hδ : 0 < δ)
    (h_sub : ∃ L3_min : ℝ, ∀ {t : ℕ}, 16 ≤ t →
      L3_min ≤ Real.log (Real.log (Real.log (t : ℝ))) →
      ∀ {M m0 : ℝ}, Cmin * Real.sqrt (Real.log (t : ℝ)) ≤ M → M ≤ m0 → m0 ≤ 2 * M →
        m0 ≤ 32 * Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ ((4 : ℝ) / 3) →
        ({p ∈ leftHalfSet t | m0 ≤ (p.2 : ℝ) ∧
          (p.2 : ℝ) ≤ m0 + γ * M ^ ((1 : ℝ) / 3) * (Real.log (t : ℝ)) ^ ((1 : ℝ) / 3)}.ncard : ℝ) ≤
          3 * (Nat.floor (ε * Real.log (t : ℝ) / m0) : ℝ) + 2) :
    ∃ T : ℕ, ∀ t ≥ T,
      ({p ∈ leftHalfSet t | C * Real.sqrt (Real.log (t : ℝ)) ≤ (p.2 : ℝ) ∧
          (p.2 : ℝ) ≤ 32 * Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ ((4 : ℝ) / 3)}.ncard
        : ℝ) ≤ (geomTailCoeff q ε γ C + δ) * Real.sqrt (Real.log (t : ℝ)) := by
  obtain ⟨L3min, hsub⟩ := h_sub
  have htend2 : Tendsto (fun t : ℕ => Real.log (Real.log (t : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  set Kq : ℝ := 3 * (kq : ℝ)
  have hKq_pos : 0 < Kq := by
    have : (1 : ℝ) ≤ kq := by exact_mod_cast hkq1
    positivity
  obtain ⟨T1, hT1⟩ := eventually_atTop.mp (tendsto_log3.eventually_ge_atTop (max L3min (10 ^ 8)))
  obtain ⟨T2, hT2⟩ := eventually_atTop.mp (htend2.eventually_ge_atTop
    (max ((128 * (q - 1) * Kq / (γ * δ)) ^ 3) (max (4 * Kq / δ) 1)))
  refine ⟨max 16 (max T1 T2), fun t ht => ?_⟩
  have ht16 : 16 ≤ t := le_trans (le_max_left _ _) ht
  have ht2 : 2 ≤ t := by omega
  have hL3 := hT1 t (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht)
  have hL2X := hT2 t (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht)
  have hsub' := @hsub t ht16 (le_trans (le_max_left _ _) hL3)
  obtain ⟨hL_pos, hL2_pos, -, hL_ge⟩ := dyadic_log_facts ht16 (le_trans (le_max_right _ _) hL3)
  set L := Real.log (t : ℝ); set L2 := Real.log L; set s := Real.sqrt L
  set B := 32 * L / L2 ^ ((4 : ℝ) / 3)
  have hX1 : (128 * (q - 1) * Kq / (γ * δ)) ^ 3 ≤ L2 := le_trans (le_max_left _ _) hL2X
  have hX2 : 4 * Kq / δ ≤ L2 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL2X
  have hX3 : 1 ≤ L2 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL2X
  have hs0 : 0 < s := Real.sqrt_pos.mpr hL_pos
  have hLs : L = s * s := (Real.mul_self_sqrt hL_pos.le).symm
  have hs1 : 1 ≤ s := by
    have := Real.sqrt_le_sqrt ((one_le_pow₀ hX3).trans hL_ge); rwa [Real.sqrt_one] at this
  have hC0 : 0 < C := by linarith
  have hA0 : 0 < C * s := mul_pos hC0 hs0
  have hq0 : 0 < q := by linarith
  have hqm1 : 0 < q - 1 := by linarith
  have hq_inv3_lt : q ^ (-(1 : ℝ) / 3) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hq1 (by norm_num)
  have htail_nn : 0 ≤ geomTailCoeff q ε γ C := by
    have : 0 < 1 - q ^ (-(1 : ℝ) / 3) := sub_pos.mpr hq_inv3_lt
    unfold geomTailCoeff; positivity
  rcases lt_or_ge B (C * s) with hBA | hAB
  · have hempty : {p ∈ leftHalfSet t | C * s ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ B} = ∅ := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, h1, h2⟩; linarith
    rw [hempty, Set.ncard_empty, Nat.cast_zero]; positivity
  have hblock : ∀ M : ℝ, C * s ≤ M → M ≤ B →
      ({p ∈ leftHalfSet t | M ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ min (q * M) B}.ncard : ℝ) ≤
        ((q - 1) * M / (γ * M ^ ((1 : ℝ) / 3) * L ^ ((1 : ℝ) / 3)) + 1) *
          (3 * ε * L / M + 2) := fun M hAM hMB => by
    have hM0 : 0 < M := lt_of_lt_of_le hA0 hAM
    have hW0 : 0 < γ * M ^ ((1 : ℝ) / 3) * L ^ ((1 : ℝ) / 3) := by positivity
    have hK0 : 0 ≤ 3 * ε * L / M + 2 := by positivity
    have htop : M ≤ min (q * M) B := le_min (by nlinarith) hMB
    refine (geom_tiling ht2 hW0 hK0 htop fun m0 hm0 hm0t => ?_).trans
      (mul_le_mul_of_nonneg_right ?_ hK0)
    · have hp := hsub' (by nlinarith) hm0 ((hm0t.trans (min_le_left _ _)).trans (by nlinarith))
        (hm0t.trans (min_le_right _ _))
      have hm0pos : 0 < m0 := lt_of_lt_of_le hM0 hm0
      have hfl : (Nat.floor (ε * L / m0) : ℝ) ≤ ε * L / m0 := Nat.floor_le (by positivity)
      have hdiv : ε * L / m0 ≤ ε * L / M := div_le_div_of_nonneg_left (by positivity) hM0 hm0
      have h3eq : 3 * (ε * L / M) = 3 * ε * L / M := by ring
      linarith only [hp, hfl, hdiv, h3eq]
    · have h1 : min (q * M) B - M ≤ (q - 1) * M := by linarith only [min_le_left (q * M) B]
      linarith only [div_le_div_of_nonneg_right h1 hW0.le]
  obtain ⟨J, hJ_le, hJ_bd, hdy⟩ := geom_shells ht2 hq1 hkq hA0 hAB _ hblock
  have hBA_le : B / (C * s) ≤ L := by
    rw [div_le_iff₀ hA0]; dsimp [B]; rw [div_le_iff₀ (by positivity)]
    have h1 : 32 ≤ C * s := by nlinarith only [hCmin, hC, hs1]
    have h2 : 1 ≤ L2 ^ ((4 : ℝ) / 3) := Real.one_le_rpow hX3 (by norm_num)
    have h3 := mul_le_mul (mul_le_mul_of_nonneg_left h1 hL_pos.le) h2 (by norm_num) (by positivity)
    nlinarith only [h3, hL_pos]
  have hJ_L2 : (J : ℝ) ≤ Kq * L2 := by
    have hq_ge1 : 1 ≤ Nat.floor (B / (C * s)) :=
      Nat.le_floor (by rw [Nat.cast_one, one_le_div hA0]; exact hAB)
    have h1 : (2 : ℝ) ^ Nat.log 2 (Nat.floor (B / (C * s))) ≤ L :=
      ((by exact_mod_cast Nat.pow_log_le_self 2 (by omega) :
        (2 : ℝ) ^ Nat.log 2 (Nat.floor (B / (C * s))) ≤ (Nat.floor (B / (C * s)) : ℝ)).trans
        (Nat.floor_le (div_nonneg (by positivity) hA0.le))).trans hBA_le
    have h2 : ((Nat.log 2 (Nat.floor (B / (C * s))) : ℕ) : ℝ) * Real.log 2 ≤ L2 := by
      have := Real.log_le_log (by positivity) h1; rwa [Real.log_pow] at this
    have h3 : ((Nat.log 2 (Nat.floor (B / (C * s))) : ℕ) : ℝ) ≤ 2 * L2 := by
      nlinarith only [h2, Real.log_two_gt_d9,
        Nat.cast_nonneg (α := ℝ) (Nat.log 2 (Nat.floor (B / (C * s))))]
    have hJR : (J : ℝ) ≤ (kq : ℝ) * (((Nat.log 2 (Nat.floor (B / (C * s))) : ℕ) : ℝ) + 1) := by
      exact_mod_cast hJ_le
    dsimp [Kq]; nlinarith only [hJR, h3, hX3, Nat.cast_nonneg (α := ℝ) kq]
  have hterm : ∀ j ∈ Finset.range J,
      ((q - 1) * (C * s * q ^ j) /
          (γ * (C * s * q ^ j) ^ ((1 : ℝ) / 3) * L ^ ((1 : ℝ) / 3)) + 1) *
          (3 * ε * L / (C * s * q ^ j) + 2) ≤
        3 * ε * (q - 1) / γ * C ^ (-(1 : ℝ) / 3) * s * (q ^ (-(1 : ℝ) / 3)) ^ j +
          3 * ε * s / C * q⁻¹ ^ j + (2 * (q - 1) * B / (γ * s) + 2) := fun j hj => by
    have hMB := hJ_bd j (Finset.mem_range.mp hj)
    set c := C ^ ((1 : ℝ) / 3); set ρ := q ^ ((1 : ℝ) / 3)
    have hρj_eq : (q ^ j) ^ ((1 : ℝ) / 3) = ρ ^ j := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le,
        ← Real.rpow_mul hq0.le, mul_comm]
    have hW_eq : γ * (C * s * q ^ j) ^ ((1 : ℝ) / 3) * L ^ ((1 : ℝ) / 3) = γ * c * s * ρ ^ j := by
      rw [Real.mul_rpow (by positivity) (by positivity), hρj_eq]
      have h := rpow_third_mul_sqrt hC0.le hL_pos.le
      calc γ * ((C * s) ^ ((1 : ℝ) / 3) * ρ ^ j) * L ^ ((1 : ℝ) / 3)
          = γ * ((C * s) ^ ((1 : ℝ) / 3) * L ^ ((1 : ℝ) / 3)) * ρ ^ j := by ring
        _ = γ * c * s * ρ ^ j := by rw [h]; ring
    have hc1 : 1 ≤ c := Real.one_le_rpow (by linarith only [hCmin, hC]) (by norm_num)
    have hρ1 : 1 ≤ ρ ^ j := one_le_pow₀ (Real.one_le_rpow hq1.le (by norm_num))
    have hWs : γ * s ≤ γ * c * s * ρ ^ j := by
      have : 1 ≤ c * ρ ^ j := one_le_mul_of_one_le_of_one_le hc1 hρ1
      nlinarith only [this, mul_pos hγ hs0]
    have hCneg : C ^ (-(1 : ℝ) / 3) = c⁻¹ := by rw [neg_div, Real.rpow_neg hC0.le]
    have hqneg : q ^ (-(1 : ℝ) / 3) = ρ⁻¹ := by rw [neg_div, Real.rpow_neg hq0.le]
    have e1 : (q - 1) * (C * s * q ^ j) / (γ * c * s * ρ ^ j) * (3 * ε * L / (C * s * q ^ j)) =
        3 * ε * (q - 1) / γ * C ^ (-(1 : ℝ) / 3) * s * (q ^ (-(1 : ℝ) / 3)) ^ j := by
      rw [hCneg, hqneg, inv_pow, hLs]
      have : 0 < c := by positivity
      have : 0 < ρ := by positivity
      field_simp
    have eb : (q - 1) * (C * s * q ^ j) / (γ * c * s * ρ ^ j) ≤ (q - 1) * B / (γ * s) :=
      div_le_div₀ (by nlinarith only [hqm1, hA0, hAB]) (by nlinarith only [hqm1, hMB])
        (by positivity) hWs
    have ec : 3 * ε * L / (C * s * q ^ j) = 3 * ε * s / C * q⁻¹ ^ j := by
      rw [hLs, inv_pow]; field_simp
    rw [hW_eq]
    have hexpand : ((q - 1) * (C * s * q ^ j) / (γ * c * s * ρ ^ j) + 1) *
        (3 * ε * L / (C * s * q ^ j) + 2) =
        (q - 1) * (C * s * q ^ j) / (γ * c * s * ρ ^ j) * (3 * ε * L / (C * s * q ^ j)) +
        2 * ((q - 1) * (C * s * q ^ j) / (γ * c * s * ρ ^ j)) +
        3 * ε * L / (C * s * q ^ j) + 2 := by ring
    have h2eb : 2 * ((q - 1) * B / (γ * s)) = 2 * (q - 1) * B / (γ * s) := by ring
    linarith only [hexpand, e1, eb, ec, h2eb]
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hg1 : ∑ j ∈ Finset.range J, (q ^ (-(1 : ℝ) / 3)) ^ j ≤ (1 - q ^ (-(1 : ℝ) / 3))⁻¹ := by
    rw [Finset.range_eq_Ico]
    simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := J) (by positivity) hq_inv3_lt
  have hg2 : ∑ j ∈ Finset.range J, q⁻¹ ^ j ≤ q / (q - 1) := by
    have h1 : ∑ j ∈ Finset.range J, q⁻¹ ^ j ≤ (1 - q⁻¹)⁻¹ := by
      rw [Finset.range_eq_Ico]
      simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := J) (by positivity)
        (inv_lt_one_of_one_lt₀ hq1)
    exact h1.trans_eq (by field_simp)
  have hmain : 3 * ε * (q - 1) / γ * C ^ (-(1 : ℝ) / 3) * s *
        ∑ j ∈ Finset.range J, (q ^ (-(1 : ℝ) / 3)) ^ j +
      3 * ε * s / C * ∑ j ∈ Finset.range J, q⁻¹ ^ j ≤ geomTailCoeff q ε γ C * s := by
    have e1 : geomTailCoeff q ε γ C * s =
        3 * ε * (q - 1) / γ * C ^ (-(1 : ℝ) / 3) * s * (1 - q ^ (-(1 : ℝ) / 3))⁻¹ +
        3 * ε * s / C * (q / (q - 1)) := by
      unfold geomTailCoeff; ring
    rw [e1]
    have m1 := mul_le_mul_of_nonneg_left hg1
      (show 0 ≤ 3 * ε * (q - 1) / γ * C ^ (-(1 : ℝ) / 3) * s by positivity)
    have m2 := mul_le_mul_of_nonneg_left hg2 (show 0 ≤ 3 * ε * s / C by positivity)
    linarith only [m1, m2]
  have herr : (J : ℝ) * (2 * (q - 1) * B / (γ * s) + 2) ≤ δ * s := by
    set c3 := L2 ^ ((1 : ℝ) / 3)
    have hL2c : 0 < c3 := by positivity
    have hsplit : L2 ^ ((4 : ℝ) / 3) = L2 * c3 := by
      rw [show (4 : ℝ) / 3 = 1 + 1 / 3 by norm_num, Real.rpow_add hL2_pos, Real.rpow_one]
    have hB2 : 2 * (q - 1) * B / (γ * s) = 64 * (q - 1) * s / (γ * (L2 * c3)) := by
      dsimp [B]; rw [hsplit, hLs]; field_simp; ring
    have hcube : 128 * (q - 1) * Kq / (γ * δ) ≤ c3 := by
      have h1 := Real.rpow_le_rpow (by positivity) hX1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (3 : ℕ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at h1
    have hT1' : (J : ℝ) * (2 * (q - 1) * B / (γ * s)) ≤ δ / 2 * s := by
      rw [hB2]
      have h1 : 128 * (q - 1) * Kq ≤ γ * δ * c3 := by
        linarith only [(div_le_iff₀ (by positivity : 0 < γ * δ)).mp hcube]
      calc (J : ℝ) * (64 * (q - 1) * s / (γ * (L2 * c3)))
          ≤ Kq * L2 * (64 * (q - 1) * s / (γ * (L2 * c3))) :=
            mul_le_mul_of_nonneg_right hJ_L2 (by positivity)
        _ = 64 * (q - 1) * Kq * s / (γ * c3) := by field_simp
        _ ≤ δ / 2 * s := by rw [div_le_iff₀ (by positivity)]; nlinarith only [h1, hs0]
    have hT2' : 2 * (J : ℝ) ≤ δ / 2 * s := by
      have hsL2 : L2 ^ 5 ≤ s := by
        have h1 := Real.sqrt_le_sqrt hL_ge
        rwa [show L2 ^ 10 = (L2 ^ 5) ^ 2 by ring, Real.sqrt_sq (by positivity)] at h1
      have h4 : 4 * Kq ≤ δ * L2 ^ 4 := by
        linarith only [(div_le_iff₀ hδ).mp (hX2.trans (le_self_pow₀ hX3 (by norm_num : 4 ≠ 0)))]
      have h5 : 2 * Kq * L2 ≤ δ / 2 * L2 ^ 5 := by
        have : δ / 2 * L2 ^ 5 = L2 / 2 * (δ * L2 ^ 4) := by ring
        nlinarith only [h4, this, hL2_pos]
      nlinarith only [hJ_L2, h5, mul_le_mul_of_nonneg_left hsL2 (by positivity : (0 : ℝ) ≤ δ / 2)]
    linarith only [hT1', hT2', show (J : ℝ) * (2 * (q - 1) * B / (γ * s) + 2) =
      (J : ℝ) * (2 * (q - 1) * B / (γ * s)) + 2 * (J : ℝ) by ring]
  have hcomb : ({p ∈ leftHalfSet t | C * s ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ B}.ncard : ℝ) ≤
      geomTailCoeff q ε γ C * s + (J : ℝ) * (2 * (q - 1) * B / (γ * s) + 2) := by
    linarith only [hdy.trans hsum, hmain]
  linarith only [hcomb, herr]

/-- **Tail bound above `C √(log t)`** for `C ≥ 3550`, conditional on `SubintervalBoundProp`. -/
theorem leftHalf_tail_bound_of_subinterval (h_sub : SubintervalBoundProp) {C : ℝ}
    (hC : 3550 ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℕ, ∀ t ≥ T,
      ({p ∈ leftHalfSet t | C * Real.sqrt (Real.log (t : ℝ)) ≤ (p.2 : ℝ) ∧
          (p.2 : ℝ) ≤ 32 * Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ ((4 : ℝ) / 3)}.ncard
        : ℝ) ≤ (tailCoeff C + δ) * Real.sqrt (Real.log (t : ℝ)) := by
  rw [tailCoeff_eq_geom]
  exact geom_tail_bound (kq := 1) (q := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hC hδ h_sub

/-! ## Global assembly — `N(t) ≤ 28400 √(log t)`, Big-O and little-o under `BS` -/

/-- Outer solutions (`ε = 1/12`) split into `[2, C √L]` and `[C √L, M₀]`. -/
theorem outerLeftCount_le_smallWindow_add_tail {t : ℕ} (ht16 : 16 ≤ t)
    (hL3 : (10 ^ 8 : ℝ) ≤ Real.log (Real.log (Real.log (t : ℝ)))) (C : ℝ) :
    (outerLeftCount (1 / 12) t : ℝ) ≤ ((smallWindowSet C t).ncard : ℝ) +
      ({p ∈ leftHalfSet t | C * Real.sqrt (Real.log (t : ℝ)) ≤ (p.2 : ℝ) ∧
          (p.2 : ℝ) ≤ 32 * Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ ((4 : ℝ) / 3)}.ncard
        : ℝ) := by
  have ht2 : 2 ≤ t := by omega
  set S2 := {p ∈ leftHalfSet t | C * Real.sqrt (Real.log (t : ℝ)) ≤ (p.2 : ℝ) ∧
    (p.2 : ℝ) ≤ 32 * Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ ((4 : ℝ) / 3)}
  have hsub : outerLeftSet (1 / 12) t ⊆ smallWindowSet C t ∪ S2 := by
    rintro ⟨n, m⟩ hp
    have hlh := outerLeftSet_subset_leftHalfSet (1 / 12) t hp
    have hM0 := snd_le_M0_of_mem_outerLeftSet ht16 hL3 hp
    rcases le_total (m : ℝ) (C * Real.sqrt (Real.log (t : ℝ))) with h | h
    · exact Or.inl ⟨hlh, hp.2.1, h⟩
    · exact Or.inr ⟨hlh, h, hM0⟩
  have hfin1 := (leftHalfSet_finite ht2).subset (fun _ hp => hp.1 : smallWindowSet C t ⊆ _)
  have hfin2 := (leftHalfSet_finite ht2).subset (fun _ hp => hp.1 : S2 ⊆ _)
  have h3 : outerLeftCount (1 / 12) t ≤ (smallWindowSet C t).ncard + S2.ncard :=
    (Set.ncard_le_ncard hsub (hfin1.union hfin2)).trans (Set.ncard_union_le _ _)
  exact_mod_cast h3

/-- The small-window count is at most `C √L` (column injectivity). -/
theorem smallWindowSet_ncard_le {t : ℕ} (ht : 2 ≤ t) {C : ℝ} (hC : 0 ≤ C) :
    ((smallWindowSet C t).ncard : ℝ) ≤ C * Real.sqrt (Real.log (t : ℝ)) := by
  have hnat : (smallWindowSet C t).ncard ≤ Nat.floor (C * Real.sqrt (Real.log (t : ℝ))) :=
    ncard_le_of_subset_leftHalfSet_of_snd_le ht (fun _ hp => hp.1) (fun _ hp => Nat.le_floor hp.2.2)
  exact (by exact_mod_cast hnat : ((smallWindowSet C t).ncard : ℝ) ≤
    (Nat.floor (C * Real.sqrt (Real.log (t : ℝ))) : ℝ)).trans (Nat.floor_le (by positivity))

/-- Helper: turn a tail bound at threshold `C` into an asymptotic `N(t) ≤ C_tot * √(log t)`. -/
lemma multiplicity_le_of_tail_bound {C K C_tot : ℝ} (hC : 0 ≤ C)
    (hslack : 2 * (C + K) + 1 / 10 ≤ C_tot)
    (htail : ∃ T : ℕ, ∀ t ≥ T,
      ({p ∈ leftHalfSet t | C * Real.sqrt (Real.log (t : ℝ)) ≤ (p.2 : ℝ) ∧
          (p.2 : ℝ) ≤ 32 * Real.log (t : ℝ) / (Real.log (Real.log (t : ℝ))) ^ ((4 : ℝ) / 3)}.ncard
        : ℝ) ≤ K * Real.sqrt (Real.log (t : ℝ))) :
    ∃ T : ℕ, ∀ t ≥ T, (N t : ℝ) ≤ C_tot * Real.sqrt (Real.log (t : ℝ)) := by
  obtain ⟨T1, hT1⟩ := multiplicity_le_six_add_two_mul_outer (1 / 12) (by norm_num) (by norm_num)
  obtain ⟨T2, hT2⟩ := htail
  obtain ⟨T3, hT3⟩ := eventually_atTop.mp (tendsto_log3.eventually_ge_atTop (10 ^ 8 : ℝ))
  refine ⟨max 16 (max T1 (max T2 T3)), fun t ht => ?_⟩
  have ht16 : 16 ≤ t := le_trans (le_max_left _ _) ht
  have htT1 : T1 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have htT2 : T2 ≤ t :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) ht
  have htT3 : T3 ≤ t :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) ht
  have hL3 := hT3 t htT3
  obtain ⟨_, _, hL2_large, hL_ge⟩ := dyadic_log_facts ht16 hL3
  have hs60 : 60 ≤ Real.sqrt (Real.log (t : ℝ)) := by
    have hL3600 : 3600 ≤ Real.log (t : ℝ) := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 ^ 8) hL2_large 10; linarith
    have h := Real.sqrt_le_sqrt hL3600
    rwa [show (3600 : ℝ) = 60 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  have hmaster : (N t : ℝ) ≤ 6 + 2 * (outerLeftCount (1 / 12) t : ℝ) := by
    exact_mod_cast hT1 t htT1
  have hsplit := outerLeftCount_le_smallWindow_add_tail ht16 hL3 C
  have hsmall := smallWindowSet_ncard_le (by omega : 2 ≤ t) hC
  have htail' := hT2 t htT2
  nlinarith

/-- **`N(t) ≤ 28400 √(log t)`**, conditional on `SubintervalBoundProp`. -/
theorem multiplicity_le_28400_sqrt_log_of_subinterval (h_sub : SubintervalBoundProp) :
    ∃ T : ℕ, ∀ t ≥ T, (N t : ℝ) ≤ 28400 * Real.sqrt (Real.log (t : ℝ)) := by
  obtain ⟨T, hT⟩ := leftHalf_tail_bound_of_subinterval h_sub (le_refl (3550 : ℝ)) one_pos
  exact multiplicity_le_of_tail_bound (C := 3550) (K := 10645) (by norm_num) (by norm_num)
    ⟨T, fun t ht => (hT t ht).trans (mul_le_mul_of_nonneg_right
      (by linarith [tailCoeff_3550_le]) (Real.sqrt_nonneg _))⟩

/-- **`N(t) ≤ 30000 √(log t)`**, conditional on `SubintervalBoundProp`. -/
theorem multiplicity_le_30000_sqrt_log_of_subinterval (h_sub : SubintervalBoundProp) :
    ∃ T : ℕ, ∀ t ≥ T, (N t : ℝ) ≤ 30000 * Real.sqrt (Real.log (t : ℝ)) := by
  obtain ⟨T, hT⟩ := multiplicity_le_28400_sqrt_log_of_subinterval h_sub
  exact ⟨T, fun t ht => (hT t ht).trans (by nlinarith [Real.sqrt_nonneg (Real.log (t : ℝ))])⟩

/-- **`N(t) = O(√(log t))`**, conditional on `SubintervalBoundProp`. -/
theorem multiplicity_isBigO_sqrt_log_of_subinterval (h_sub : SubintervalBoundProp) :
    (fun t : ℕ => (N t : ℝ)) =O[atTop] (fun t : ℕ => Real.sqrt (Real.log (t : ℝ))) := by
  obtain ⟨T, hT⟩ := multiplicity_le_28400_sqrt_log_of_subinterval h_sub
  refine IsBigO.of_bound 28400 (eventually_atTop.mpr ⟨T, fun t ht => ?_⟩)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact hT t ht

/-- **`N(t) = o(√(log t))` under `BS(A)`**, conditional on `SubintervalBoundProp`. -/
theorem multiplicity_isLittleO_sqrt_log_of_BS_of_subinterval (h_sub : SubintervalBoundProp)
    (hBS : BulkSmoothnessHypothesis) :
    (fun t : ℕ => (N t : ℝ)) =o[atTop] (fun t : ℕ => Real.sqrt (Real.log (t : ℝ))) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨C, hCε, hC3550⟩ := ((tendsto_tailCoeff_atTop.eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 8))).and (eventually_ge_atTop (3550 : ℝ))).exists
  have hsmallO := Asymptotics.isLittleO_iff.mp
    (smallWindowCount_isLittleO_sqrt_log_of_BS hBS (C := C) (by linarith))
    (by positivity : (0 : ℝ) < ε / 8)
  obtain ⟨T1, hT1⟩ := multiplicity_le_six_add_two_mul_outer (1 / 12) (by norm_num) (by norm_num)
  obtain ⟨T2, hT2⟩ := leftHalf_tail_bound_of_subinterval h_sub hC3550
    (by positivity : (0 : ℝ) < ε / 16)
  have hsqrt : Tendsto (fun t : ℕ => Real.sqrt (Real.log (t : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hsmallO, tendsto_log3.eventually_ge_atTop (10 ^ 8 : ℝ),
    hsqrt.eventually_ge_atTop (48 / ε), eventually_ge_atTop T1, eventually_ge_atTop T2,
    eventually_ge_atTop 16] with t hsmall hL3 hs htT1 htT2 ht16
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hsmall ⊢
  have hmaster : (N t : ℝ) ≤ 6 + 2 * (outerLeftCount (1 / 12) t : ℝ) := by
    exact_mod_cast hT1 t htT1
  have hsplit := outerLeftCount_le_smallWindow_add_tail ht16 hL3 C
  have htail := hT2 t htT2
  have h6 : 6 ≤ ε / 8 * Real.sqrt (Real.log (t : ℝ)) := by linarith [(div_le_iff₀ hε).mp hs]
  have htailC := mul_le_mul_of_nonneg_right (by linarith : tailCoeff C + ε / 16 ≤ ε / 8 + ε / 16)
    (Real.sqrt_nonneg (Real.log (t : ℝ)))
  nlinarith

end SingmastersConjecture.Outer.SqrtLogBound
