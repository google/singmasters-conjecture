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

public import SingmastersConjecture.Equidistribution.OscillatoryIntegral
public import SingmastersConjecture.Equidistribution.Vaughan
public import SingmastersConjecture.Equidistribution.IntegerExpSum
public import SingmastersConjecture.Equidistribution.Fourier2D
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Section 4: Equidistribution Over Primes (Propositions 1.12(i) and 1.12(ii))

This module proves **Proposition 1.12(i)** of Matomäki–Radziwiłł–Shao–Tao–Teräväinen
(arXiv:2106.03335) from `StrongPNT` and `VinogradovExpSum`, combining:
- `OscillatoryIntegral` (van der Corput integral estimate for large `F`),
- `Vaughan` (exact Vaughan's identity, shorter-than-dyadic partition, and Abel summation),
- `IntegerExpSum` (Proposition 4.2, proved from `VinogradovExpSum` and our Lean proof of
  `WeylBound.weyl_fifth_deriv`),

and re-exports **Proposition 1.12(ii)** (proved in `Fourier2D`) in both
`SingmastersConjecture.Equidistribution` and `SingmastersConjecture`.
-/

@[expose] public section

open Real Finset ArithmeticFunction MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Chebyshev

namespace SingmastersConjecture.Equidistribution

/-! ## Part 1: Elementary Analytic and Combinatorial Helpers -/

/-- Elementary lower bound: if `4096 ≤ P`, then `2 ≤ log P`. -/
private lemma two_le_log_of_ge_4096 {P : ℝ} (hP : 4096 ≤ P) : 2 ≤ Real.log P := by
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith
  have hpow : (2 : ℝ) ^ (12 : ℕ) ≤ P := by norm_num; linarith
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- For `0 < ε' ≤ 1/4`, once `P` is large enough, any `X ≥ P^(1/4)` satisfies
`(log P)^(3/2 - ε') ≤ (log X)^(3/2 - ε'/2)`. -/
private lemma exists_rpow_log_shift_le {ε' : ℝ} (hε' : 0 < ε') (hε'4 : ε' ≤ 1 / 4) :
    ∃ P₀ : ℝ, 4096 ≤ P₀ ∧
      ∀ P X : ℝ, P₀ ≤ P → P ^ ((1 : ℝ) / 4) ≤ X →
        (Real.log P) ^ ((3 : ℝ) / 2 - ε') ≤ (Real.log X) ^ ((3 : ℝ) / 2 - ε' / 2) := by
  set U : ℝ := max 4096 ((4 : ℝ) ^ (3 / ε'))
  refine ⟨Real.exp U, ?_, fun P X hP hX => ?_⟩
  · have hU : (4096 : ℝ) ≤ U := le_max_left _ _
    linarith [Real.add_one_le_exp U]
  · have hlogP_geU : U ≤ Real.log P := by
      have h := Real.log_le_log (Real.exp_pos U) hP
      rwa [Real.log_exp] at h
    have hlogP_pos : 0 < Real.log P := by
      have : (4096 : ℝ) ≤ U := le_max_left _ _
      linarith
    have hP_pos : 0 < P := lt_of_lt_of_le (Real.exp_pos U) hP
    have hlogX_ge : Real.log P / 4 ≤ Real.log X := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hP_pos _) hX
      rw [Real.log_rpow hP_pos] at h1
      linarith
    have hpow4 : (4 : ℝ) ^ ((3 : ℝ) / 2 - ε' / 2) ≤ (Real.log P) ^ (ε' / 2) := by
      have h4_le : (4 : ℝ) ^ ((3 : ℝ) / 2 - ε' / 2) ≤ (4 : ℝ) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hU4 : (4 : ℝ) ^ (3 / ε') ≤ Real.log P := (le_max_right _ _).trans hlogP_geU
      have h4_pow : (4 : ℝ) ^ ((3 : ℝ) / 2) ≤ (Real.log P) ^ (ε' / 2) := by
        calc (4 : ℝ) ^ ((3 : ℝ) / 2)
            = ((4 : ℝ) ^ (3 / ε')) ^ (ε' / 2) := by
              rw [← Real.rpow_mul (by norm_num)]
              congr 1; field_simp [hε'.ne']
          _ ≤ (Real.log P) ^ (ε' / 2) :=
              Real.rpow_le_rpow (by positivity) hU4 (by positivity)
      exact h4_le.trans h4_pow
    have hstep : (Real.log P) ^ ((3 : ℝ) / 2 - ε') ≤
        (Real.log P / 4) ^ ((3 : ℝ) / 2 - ε' / 2) := by
      rw [Real.div_rpow hlogP_pos.le (by norm_num),
        le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
      calc (Real.log P) ^ ((3 : ℝ) / 2 - ε') * (4 : ℝ) ^ ((3 : ℝ) / 2 - ε' / 2)
          ≤ (Real.log P) ^ ((3 : ℝ) / 2 - ε') * (Real.log P) ^ (ε' / 2) :=
            mul_le_mul_of_nonneg_left hpow4 (by positivity)
        _ = (Real.log P) ^ ((3 : ℝ) / 2 - ε' / 2) := by
            rw [← Real.rpow_add hlogP_pos]; congr 1; ring
    exact hstep.trans (Real.rpow_le_rpow (by positivity) hlogX_ge (by linarith))

/-- Difference between `∑_{n ∈ Ioc ⌊P⌋₊ ⌊x⌋₊} Λ(n) g(n)` and
`∑_{p ∈ (Ioc ⌊P⌋₊ ⌊x⌋₊).filter Prime} (log p) g(p)` is at most `2 * √x * log x`
for unit-bounded `g`. -/
private lemma norm_sum_Ioc_vonMangoldt_sub_prime_log_le {P x : ℝ} {g : ℕ → ℂ}
    (hP : 1 ≤ P) (hPx : P ≤ x) (hg : ∀ n, ‖g n‖ ≤ 1) :
    ‖(∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊x⌋₊, (Λ n : ℂ) * g n) -
        ∑ p ∈ (Finset.Ioc ⌊P⌋₊ ⌊x⌋₊).filter Nat.Prime, (Real.log p : ℂ) * g p‖ ≤
      2 * Real.sqrt x * Real.log x := by
  have hx1 : 1 ≤ x := hP.trans hPx
  have hsplit : (∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊x⌋₊, (Λ n : ℂ) * g n) -
        ∑ p ∈ (Finset.Ioc ⌊P⌋₊ ⌊x⌋₊).filter Nat.Prime, (Real.log p : ℂ) * g p =
      ∑ n ∈ (Finset.Ioc ⌊P⌋₊ ⌊x⌋₊).filter (fun n => ¬n.Prime), (Λ n : ℂ) * g n := by
    have hprime_eq : ∑ p ∈ (Finset.Ioc ⌊P⌋₊ ⌊x⌋₊).filter Nat.Prime, (Real.log p : ℂ) * g p =
        ∑ p ∈ (Finset.Ioc ⌊P⌋₊ ⌊x⌋₊).filter Nat.Prime, (Λ p : ℂ) * g p := by
      refine Finset.sum_congr rfl (fun p hp => ?_)
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
    rw [hprime_eq, ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc ⌊P⌋₊ ⌊x⌋₊) Nat.Prime,
      add_sub_cancel_left]
  rw [hsplit]
  have hnonprime_le :
      ∑ n ∈ (Finset.Ioc ⌊P⌋₊ ⌊x⌋₊).filter (fun n => ¬n.Prime), Λ n ≤ ψ x - θ x := by
    have hsub : (Finset.Ioc ⌊P⌋₊ ⌊x⌋₊).filter (fun n => ¬n.Prime) ⊆
        (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬n.Prime) :=
      Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc (Nat.zero_le _) le_rfl)
    have h1 : ∑ n ∈ (Finset.Ioc ⌊P⌋₊ ⌊x⌋₊).filter (fun n => ¬n.Prime), Λ n ≤
        ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬n.Prime), Λ n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)
    have h2 : ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬n.Prime), Λ n = ψ x - θ x := by
      unfold Chebyshev.psi Chebyshev.theta
      have hpr : ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, Real.log p =
          ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, Λ p :=
        Finset.sum_congr rfl (fun p hp =>
          (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2).symm)
      rw [hpr, ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊x⌋₊) Nat.Prime,
        add_sub_cancel_left]
    linarith
  calc ‖∑ n ∈ (Finset.Ioc ⌊P⌋₊ ⌊x⌋₊).filter (fun n => ¬n.Prime), (Λ n : ℂ) * g n‖
      ≤ ∑ n ∈ (Finset.Ioc ⌊P⌋₊ ⌊x⌋₊).filter (fun n => ¬n.Prime), ‖(Λ n : ℂ) * g n‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ (Finset.Ioc ⌊P⌋₊ ⌊x⌋₊).filter (fun n => ¬n.Prime), Λ n := by
        refine Finset.sum_le_sum (fun n _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
        exact mul_le_of_le_one_right vonMangoldt_nonneg (hg n)
    _ ≤ ψ x - θ x := hnonprime_le
    _ ≤ |ψ x - θ x| := le_abs_self _
    _ ≤ 2 * Real.sqrt x * Real.log x := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx1

/-- Elementary inequality `(v - u) * u ^ (j - 1) ≤ v ^ j - u ^ j` for `0 ≤ u ≤ v`, `1 ≤ j`. -/
private lemma pow_sub_pow_ge {u v : ℝ} {j : ℕ} (hu : 0 ≤ u) (huv : u ≤ v) (hj : 1 ≤ j) :
    (v - u) * u ^ (j - 1) ≤ v ^ j - u ^ j := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hpow : u ^ m ≤ v ^ m := pow_le_pow_left₀ hu huv m
  have h1 : (v - u) * u ^ m ≤ (v - u) * v ^ m :=
    mul_le_mul_of_nonneg_left hpow (sub_nonneg.mpr huv)
  have h2 : v ^ (m + 1) - u ^ (m + 1) - (v - u) * v ^ m = u * (v ^ m - u ^ m) := by
    rw [pow_succ, pow_succ]; ring
  have h3 : 0 ≤ u * (v ^ m - u ^ m) := mul_nonneg hu (sub_nonneg.mpr hpow)
  linarith

/-- Norm squared of a finite complex sum as the real part of the expanded double sum. -/
private lemma norm_sq_sum_eq_re_double_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 = (∑ i ∈ s, ∑ j ∈ s, f i * star (f j)).re := by
  have hmul : (∑ i ∈ s, f i) * star (∑ i ∈ s, f i) =
      ∑ i ∈ s, ∑ j ∈ s, f i * star (f j) := by
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
  rw [← hmul, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

/-- Symmetric distance on `ℕ`: `natDist a b = |a - b|`. -/
private def natDist (a b : ℕ) : ℕ := (a - b) + (b - a)

/-- Sum of `(natDist k k') ^ (-c)` over `k' ∈ s \ {k}` when `s ⊆ [0, D]` and `k ≤ D`. -/
private lemma sum_dist_rpow_neg_le {s : Finset ℕ} {D k : ℕ} {c : ℝ}
    (hs : ∀ n ∈ s, n ≤ D) (hk : k ≤ D) (hc0 : 0 < c) (hc1 : c < 1) :
    ∑ k' ∈ s.filter (fun k' => k' ≠ k), ((natDist k k' : ℝ) ^ (-c)) ≤
      2 * (D : ℝ) ^ (1 - c) / (1 - c) := by
  have hmaps : ∀ k' ∈ s.filter (fun k' => k' ≠ k), natDist k k' ∈ Finset.Icc 1 D := by
    intro k' hk'
    rw [Finset.mem_filter] at hk'
    have hk'D := hs k' hk'.1
    have hne : k' ≠ k := hk'.2
    rw [Finset.mem_Icc]
    simp only [natDist]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ d ∈ Finset.Icc 1 D,
      ∑ k' ∈ (s.filter (fun k' => k' ≠ k)).filter (fun k' => natDist k k' = d),
        ((natDist k k' : ℝ) ^ (-c)) ≤ 2 * ((d : ℝ) ^ (-c)) := by
    intro d _
    set F_d := (s.filter (fun k' => k' ≠ k)).filter (fun k' => natDist k k' = d)
    have hsub : F_d ⊆ {k + d, k - d} := by
      intro k' hk'
      have hd := (Finset.mem_filter.mp hk').2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      simp only [natDist] at hd
      omega
    have hcard : (F_d.card : ℝ) ≤ 2 := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_le_two
    calc ∑ k' ∈ F_d, ((natDist k k' : ℝ) ^ (-c))
        = ∑ _k' ∈ F_d, ((d : ℝ) ^ (-c)) := by
          refine Finset.sum_congr rfl (fun k' hk' => ?_)
          rw [(Finset.mem_filter.mp hk').2]
      _ = (F_d.card : ℝ) * ((d : ℝ) ^ (-c)) := by simp
      _ ≤ 2 * ((d : ℝ) ^ (-c)) :=
          mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  calc ∑ d ∈ Finset.Icc 1 D,
          ∑ k' ∈ (s.filter (fun k' => k' ≠ k)).filter (fun k' => natDist k k' = d),
            ((natDist k k' : ℝ) ^ (-c))
      ≤ ∑ d ∈ Finset.Icc 1 D, 2 * ((d : ℝ) ^ (-c)) := Finset.sum_le_sum hfib
    _ = 2 * ∑ d ∈ Finset.Icc 1 D, ((d : ℝ) ^ (-c)) := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * ((D : ℝ) ^ (1 - c) / (1 - c)) :=
        mul_le_mul_of_nonneg_left (sum_rpow_neg_Icc_le hc0 hc1 D) zero_le_two
    _ = 2 * (D : ℝ) ^ (1 - c) / (1 - c) := by ring

/-! ## Part 2: Small-`F` Regime via Strong PNT -/

private lemma prop1_12_i_small_F {C_pnt A_sub B_thresh P x N M : ℝ} {j : ℕ}
    (hC_pnt : 0 < C_pnt)
    (hPNT_bd : ∀ t : ℝ, 2 ≤ t → |ψ t - t| ≤ C_pnt * t / (Real.log t) ^ (B_thresh + A_sub + 2))
    (hA_sub : 1 ≤ A_sub) (hB_nn : 0 ≤ B_thresh)
    (hP2 : 2 ≤ P) (hlogP1 : 1 ≤ Real.log P)
    (hPx : P ≤ x) (hx2P : x ≤ 2 * P)
    (hj2 : 2 ≤ j) (hj_bd : (j : ℝ) ≤ 2 * Real.sqrt (Real.log P))
    (hF_small : |N| / P + |M| / P ^ j ≤ (Real.log P) ^ B_thresh) :
    ‖(∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊x⌋₊, (Λ n : ℂ) * eChar (N / (n : ℝ) + M / (n : ℝ) ^ j)) -
        ∫ t in P..x, eChar (N / t + M / t ^ j)‖ ≤
      (4 + 8 * Real.pi) * C_pnt * P / (Real.log P) ^ A_sub := by
  set F : ℝ := |N| / P + |M| / P ^ j
  set A_pnt : ℝ := B_thresh + A_sub + 2
  have hP_pos : 0 < P := by linarith
  have hlogP_pos : 0 < Real.log P := by linarith
  let φ : ℝ → ℝ := fun t => N / t + M / t ^ j
  let φ' : ℝ → ℝ := fun t => -(N / t ^ 2) - (j : ℝ) * M / t ^ (j + 1)
  let g : ℝ → ℂ := fun t => eChar (φ t)
  let g' : ℝ → ℂ := fun t => 2 * Real.pi * Complex.I * (φ' t : ℂ) * eChar (φ t)
  have hφ_deriv : ∀ t ∈ Set.Icc P x, HasDerivAt φ (φ' t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hP_pos ht.1
    have h1 : HasDerivAt (fun s : ℝ => N / s) (-(N / t ^ 2)) t := by
      refine ((hasDerivAt_const t N).div (hasDerivAt_id t) ht_pos.ne').congr_deriv ?_
      simp only [id_eq]; ring
    have h2 : HasDerivAt (fun s : ℝ => M / s ^ j) (-((j : ℝ) * M / t ^ (j + 1))) t := by
      refine ((hasDerivAt_const t M).div (hasDerivAt_pow j t)
        (pow_ne_zero j ht_pos.ne')).congr_deriv ?_
      have hpow : t ^ j * t ^ j = t ^ (j - 1) * t ^ (j + 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      field_simp [ht_pos.ne']
      simp only [zero_mul, zero_sub]
      calc -(M * (j : ℝ) * t ^ (j - 1)) * t ^ (j + 1)
          = -(M * (j : ℝ)) * (t ^ (j - 1) * t ^ (j + 1)) := by ring
        _ = -(M * (j : ℝ)) * (t ^ j * t ^ j) := by rw [hpow]
        _ = -((t ^ j) ^ 2 * M * (j : ℝ)) := by ring
    exact (h1.add h2).congr_deriv (by simp only [φ']; ring)
  have hg_deriv : ∀ t ∈ Set.Icc P x, HasDerivAt g (g' t) t :=
    fun t ht => hasDerivAt_eChar_comp (hφ_deriv t ht)
  have hg'_cont : ContinuousOn g' (Set.Icc P x) := by
    have hφ_cont : ContinuousOn φ (Set.Icc P x) :=
      fun t ht => (hφ_deriv t ht).continuousAt.continuousWithinAt
    have hφ'_cont : ContinuousOn φ' (Set.Icc P x) := by
      refine ContinuousOn.sub ?_ ?_
      · exact ContinuousOn.neg (continuousOn_const.div (continuousOn_id.pow 2)
          (fun t ht => pow_ne_zero 2 (lt_of_lt_of_le hP_pos ht.1).ne'))
      · exact continuousOn_const.div (continuousOn_id.pow (j + 1))
          (fun t ht => pow_ne_zero (j + 1) (lt_of_lt_of_le hP_pos ht.1).ne')
    exact ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφ'_cont)).mul
      (continuous_eChar.comp_continuousOn hφ_cont))
  rw [sum_Ioc_vonMangoldt_mul_sub_integral_eq hP_pos.le hPx hg_deriv hg'_cont]
  have hpsi_t : ∀ t ∈ Set.Icc P x, |ψ t - t| ≤ 2 * C_pnt * P / (Real.log P) ^ A_pnt := by
    intro t ht
    have ht2 : 2 ≤ t := hP2.trans ht.1
    have h1 := hPNT_bd t ht2
    have hlog_le : (Real.log P) ^ A_pnt ≤ (Real.log t) ^ A_pnt :=
      Real.rpow_le_rpow hlogP_pos.le (Real.log_le_log hP_pos ht.1) (by positivity)
    calc |ψ t - t| ≤ C_pnt * t / (Real.log t) ^ A_pnt := h1
      _ ≤ C_pnt * (2 * P) / (Real.log P) ^ A_pnt := by
          refine div_le_div₀ (by positivity) (by gcongr; exact ht.2.trans hx2P)
            (Real.rpow_pos_of_pos hlogP_pos _) hlog_le
      _ = 2 * C_pnt * P / (Real.log P) ^ A_pnt := by ring
  have hpow_pnt_ge : (Real.log P) ^ A_sub ≤ (Real.log P) ^ A_pnt :=
    Real.rpow_le_rpow_of_exponent_le hlogP1 (by linarith)
  have hb_end : ∀ t ∈ Set.Icc P x, ‖g t * ((ψ t - t : ℝ) : ℂ)‖ ≤
      2 * C_pnt * P / (Real.log P) ^ A_sub := by
    intro t ht
    rw [norm_mul, norm_eChar, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (hpsi_t t ht).trans (div_le_div_of_nonneg_left (by positivity)
      (Real.rpow_pos_of_pos hlogP_pos _) hpow_pnt_ge)
  have hj_le_2log : (j : ℝ) ≤ 2 * Real.log P := by
    have hsqrt : Real.sqrt (Real.log P) ≤ Real.log P := by
      have hsq : Real.sqrt (Real.log P) * Real.sqrt (Real.log P) = Real.log P :=
        Real.mul_self_sqrt hlogP_pos.le
      have h1 : 1 ≤ Real.sqrt (Real.log P) := Real.one_le_sqrt.mpr hlogP1
      nlinarith
    linarith
  have hg'_bd : ∀ t ∈ Set.Icc P x, ‖g' t‖ ≤ 4 * Real.pi * Real.log P * F / P := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hP_pos ht.1
    have hnorm_eq : ‖g' t‖ = 2 * Real.pi * |φ' t| := by
      simp only [g', norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, Real.norm_eq_abs, norm_eChar, mul_one]
    rw [hnorm_eq]
    have hφ'_le : |φ' t| ≤ (j : ℝ) * F / P := by
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
      have h1 : |-(N / t ^ 2)| ≤ |N| / P ^ 2 := by
        rw [abs_neg, abs_div, abs_of_pos (pow_pos ht_pos 2)]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hP_pos 2)
          (pow_le_pow_left₀ hP_pos.le ht.1 2)
      have h2 : |(j : ℝ) * M / t ^ (j + 1)| ≤ (j : ℝ) * |M| / P ^ (j + 1) := by
        rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j),
          abs_of_pos (pow_pos ht_pos (j + 1))]
        exact div_le_div_of_nonneg_left (by positivity) (pow_pos hP_pos (j + 1))
          (pow_le_pow_left₀ hP_pos.le ht.1 (j + 1))
      have hN_le : |N| / P ^ 2 ≤ (j : ℝ) * (|N| / P) / P := by
        have heq : |N| / P ^ 2 = (|N| / P) / P := by ring
        rw [heq]
        exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) hj1) hP_pos.le
      have hM_eq : (j : ℝ) * |M| / P ^ (j + 1) = (j : ℝ) * (|M| / P ^ j) / P := by
        rw [pow_succ]; ring
      calc |φ' t| ≤ |-(N / t ^ 2)| + |(j : ℝ) * M / t ^ (j + 1)| := abs_sub _ _
        _ ≤ |N| / P ^ 2 + (j : ℝ) * |M| / P ^ (j + 1) := add_le_add h1 h2
        _ ≤ (j : ℝ) * (|N| / P) / P + (j : ℝ) * (|M| / P ^ j) / P := by rw [hM_eq]; linarith
        _ = (j : ℝ) * F / P := by simp only [F]; ring
    calc 2 * Real.pi * |φ' t| ≤ 2 * Real.pi * ((j : ℝ) * F / P) :=
          mul_le_mul_of_nonneg_left hφ'_le (by positivity)
      _ ≤ 2 * Real.pi * ((2 * Real.log P) * F / P) := by
          gcongr
      _ = 4 * Real.pi * Real.log P * F / P := by ring
  have hint_bd : ‖∫ t in P..x, g' t * ((ψ t - t : ℝ) : ℂ)‖ ≤
      8 * Real.pi * C_pnt * P / (Real.log P) ^ A_sub := by
    have hconst : ∀ t ∈ Set.uIoc P x,
        ‖g' t * ((ψ t - t : ℝ) : ℂ)‖ ≤ 8 * Real.pi * C_pnt / (Real.log P) ^ A_sub := by
      intro t ht
      rw [Set.uIoc_of_le hPx] at ht
      have ht_Icc : t ∈ Set.Icc P x := Set.Ioc_subset_Icc_self ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hpow_add : Real.log P * (Real.log P) ^ B_thresh / (Real.log P) ^ A_pnt ≤
          1 / (Real.log P) ^ A_sub := by
        have h1 : Real.log P * (Real.log P) ^ B_thresh = (Real.log P) ^ (B_thresh + 1) := by
          rw [Real.rpow_add_one hlogP_pos.ne', mul_comm]
        rw [h1, div_le_div_iff₀ (Real.rpow_pos_of_pos hlogP_pos _)
          (Real.rpow_pos_of_pos hlogP_pos _), one_mul, ← Real.rpow_add hlogP_pos]
        exact Real.rpow_le_rpow_of_exponent_le hlogP1 (by simp only [A_pnt]; linarith)
      calc ‖g' t‖ * |ψ t - t|
          ≤ (4 * Real.pi * Real.log P * F / P) * (2 * C_pnt * P / (Real.log P) ^ A_pnt) :=
            mul_le_mul (hg'_bd t ht_Icc) (hpsi_t t ht_Icc) (abs_nonneg _) (by positivity)
        _ = 8 * Real.pi * C_pnt * (Real.log P * F / (Real.log P) ^ A_pnt) := by
            field_simp [hP_pos.ne']; ring
        _ ≤ 8 * Real.pi * C_pnt *
              (Real.log P * (Real.log P) ^ B_thresh / (Real.log P) ^ A_pnt) := by
            gcongr
        _ ≤ 8 * Real.pi * C_pnt * (1 / (Real.log P) ^ A_sub) := by gcongr
        _ = 8 * Real.pi * C_pnt / (Real.log P) ^ A_sub := by ring
    calc ‖∫ t in P..x, g' t * ((ψ t - t : ℝ) : ℂ)‖
        ≤ (8 * Real.pi * C_pnt / (Real.log P) ^ A_sub) * |x - P| :=
          norm_integral_le_of_norm_le_const hconst
      _ = (8 * Real.pi * C_pnt / (Real.log P) ^ A_sub) * (x - P) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hPx)]
      _ ≤ (8 * Real.pi * C_pnt / (Real.log P) ^ A_sub) * P := by gcongr; linarith
      _ = 8 * Real.pi * C_pnt * P / (Real.log P) ^ A_sub := by ring
  calc ‖g x * ((ψ x - x : ℝ) : ℂ) - g P * ((ψ P - P : ℝ) : ℂ) -
          ∫ t in P..x, g' t * ((ψ t - t : ℝ) : ℂ)‖
      ≤ ‖g x * ((ψ x - x : ℝ) : ℂ) - g P * ((ψ P - P : ℝ) : ℂ)‖ +
          ‖∫ t in P..x, g' t * ((ψ t - t : ℝ) : ℂ)‖ := norm_sub_le _ _
    _ ≤ ‖g x * ((ψ x - x : ℝ) : ℂ)‖ + ‖g P * ((ψ P - P : ℝ) : ℂ)‖ +
          ‖∫ t in P..x, g' t * ((ψ t - t : ℝ) : ℂ)‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ 2 * C_pnt * P / (Real.log P) ^ A_sub + 2 * C_pnt * P / (Real.log P) ^ A_sub +
          8 * Real.pi * C_pnt * P / (Real.log P) ^ A_sub := by
        have h1 := hb_end x ⟨hPx, le_rfl⟩
        have h2 := hb_end P ⟨le_rfl, hPx⟩
        linarith only [h1, h2, hint_bd]
    _ = (4 + 8 * Real.pi) * C_pnt * P / (Real.log P) ^ A_sub := by ring

/-! ## Part 3: Type I and Type I' Estimates -/

/-- Shared inner sum bound for Type I and Type I': for `1 ≤ m ≤ P^(2/3)`,
bounds `‖∑_{k ∈ Ioc ⌊P/m⌋₊ ⌊t⌋₊} eChar (N/(mk) + M/(mk)^j)‖` uniformly for `t ∈ [P/m, x/m]`. -/
private lemma prop1_12_i_type_I_inner
    {C_I ε' A_I K₁ P x N M : ℝ} {j m : ℕ}
    (hProp42 : ∀ (X a b N' M' : ℝ) (j : ℕ),
      2 ≤ X → X ≤ a → a ≤ b → b ≤ X + X / (Real.log X) ^ (100 : ℕ) →
      2 ≤ j → (j : ℝ) ≤ 4 * Real.sqrt (Real.log X) →
      |N'| ≤ K₁ * Real.exp (Real.log X ^ ((3 : ℝ) / 2 - ε' / 2)) →
      |M'| ≤ K₁ * Real.exp (Real.log X ^ ((3 : ℝ) / 2 - ε' / 2)) →
      ‖∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, eChar (N' / (n : ℝ) + M' / (n : ℝ) ^ j)‖ ≤
        C_I * X * ((1 + (|N'| / X + |M'| / X ^ j)) ^ (-(1 : ℝ) / 40) *
          (Real.log X) ^ (150 * A_I + 1) + (Real.log X) ^ (-A_I)))
    (hC_I : 0 < C_I) (hA_I : 1 ≤ A_I) (hK₁ : 0 < K₁)
    (hP_ge : 4096 ≤ P) (_hPx : P ≤ x) (hx_short : x ≤ P + P / (Real.log P) ^ (100 : ℕ))
    (hj2 : 2 ≤ j) (hj_bd : (j : ℝ) ≤ 2 * Real.sqrt (Real.log P))
    (hN : |N| ≤ K₁ * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')))
    (hM : |M| ≤ K₁ * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')))
    (hshift : ∀ X : ℝ, P ^ ((1 : ℝ) / 4) ≤ X →
      (Real.log P) ^ ((3 : ℝ) / 2 - ε') ≤ (Real.log X) ^ ((3 : ℝ) / 2 - ε' / 2))
    (hm1 : 1 ≤ m) (hm_le : (m : ℝ) ≤ P ^ ((2 : ℝ) / 3))
    {t : ℝ} (ht : t ∈ Set.Icc (P / (m : ℝ)) (x / (m : ℝ))) :
    let F := |N| / P + |M| / P ^ j
    ‖∑ k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊t⌋₊,
        eChar (N / ((m * k : ℕ) : ℝ) + M / ((m * k : ℕ) : ℝ) ^ j)‖ ≤
      C_I * (P / (m : ℝ)) * ((1 + F) ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_I + 1) +
        (4 : ℝ) ^ A_I * (Real.log P) ^ (-A_I)) := by
  intro F
  have hP_pos : 0 < P := by linarith
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  set X : ℝ := P / (m : ℝ)
  have hX_ge_P13 : P ^ ((1 : ℝ) / 3) ≤ X := by
    simp only [X]
    rw [le_div_iff₀ hm_pos]
    calc P ^ ((1 : ℝ) / 3) * (m : ℝ) ≤ P ^ ((1 : ℝ) / 3) * P ^ ((2 : ℝ) / 3) := by gcongr
      _ = P ^ ((1 : ℝ) / 3 + (2 : ℝ) / 3) := (Real.rpow_add hP_pos _ _).symm
      _ = P := by norm_num
  have hX_ge_P14 : P ^ ((1 : ℝ) / 4) ≤ X :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans hX_ge_P13
  have hX2 : 2 ≤ X := by
    have h1 : (2 : ℝ) ≤ P ^ ((1 : ℝ) / 4) := by
      have : (2 : ℝ) ^ (4 : ℝ) ≤ P := by norm_num; linarith
      calc (2 : ℝ) = ((2 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ P ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) this (by norm_num)
    exact h1.trans hX_ge_P14
  have hX_le_P : X ≤ P := div_le_self hP_pos.le hm_ge1
  have hlogP_pos : 0 < Real.log P := Real.log_pos (by linarith)
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogX_le : Real.log X ≤ Real.log P := Real.log_le_log (by linarith) hX_le_P
  have hlogX_ge : Real.log P / 4 ≤ Real.log X := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hP_pos _) hX_ge_P14
    rw [Real.log_rpow hP_pos] at h1
    linarith
  have ht_short : t ≤ X + X / (Real.log X) ^ (100 : ℕ) := by
    calc t ≤ x / (m : ℝ) := ht.2
      _ ≤ (P + P / (Real.log P) ^ (100 : ℕ)) / (m : ℝ) :=
          div_le_div_of_nonneg_right hx_short hm_pos.le
      _ = X + X / (Real.log P) ^ (100 : ℕ) := by simp only [X]; ring
      _ ≤ X + X / (Real.log X) ^ (100 : ℕ) := by gcongr
  have hj_X : (j : ℝ) ≤ 4 * Real.sqrt (Real.log X) := by
    have hsq : Real.sqrt (Real.log P) ≤ 2 * Real.sqrt (Real.log X) := by
      have h1 : Real.sqrt (Real.log P) = 2 * Real.sqrt (Real.log P / 4) := by
        rw [Real.sqrt_div hlogP_pos.le, show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
        ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlogX_ge) zero_le_two
    linarith
  set N' : ℝ := N / (m : ℝ)
  set M' : ℝ := M / (m : ℝ) ^ j
  have hN' : |N'| ≤ K₁ * Real.exp (Real.log X ^ ((3 : ℝ) / 2 - ε' / 2)) := by
    have h1 : |N'| ≤ |N| := by
      simp only [N', abs_div, abs_of_pos hm_pos]
      exact div_le_self (abs_nonneg _) hm_ge1
    exact h1.trans (hN.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (hshift X hX_ge_P14)) hK₁.le))
  have hM' : |M'| ≤ K₁ * Real.exp (Real.log X ^ ((3 : ℝ) / 2 - ε' / 2)) := by
    have hm_pow_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ j := one_le_pow₀ hm_ge1
    have h1 : |M'| ≤ |M| := by
      simp only [M', abs_div, abs_of_pos (pow_pos hm_pos j)]
      exact div_le_self (abs_nonneg _) hm_pow_ge1
    exact h1.trans (hM.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (hshift X hX_ge_P14)) hK₁.le))
  have hF_eq : |N'| / X + |M'| / X ^ j = F := by
    simp only [N', M', X, F, abs_div, abs_of_pos hm_pos, abs_of_pos (pow_pos hm_pos j), div_pow]
    field_simp [hP_pos.ne', hm_pos.ne']
  have hrew : ∑ k ∈ Finset.Ioc ⌊X⌋₊ ⌊t⌋₊,
        eChar (N / ((m * k : ℕ) : ℝ) + M / ((m * k : ℕ) : ℝ) ^ j) =
      ∑ k ∈ Finset.Ioc ⌊X⌋₊ ⌊t⌋₊, eChar (N' / (k : ℝ) + M' / (k : ℝ) ^ j) := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    congr 1
    simp only [N', M', Nat.cast_mul, mul_pow, div_div]
  rw [hrew]
  have h42 := hProp42 X X t N' M' j hX2 le_rfl ht.1 ht_short hj2 hj_X hN' hM'
  rw [hF_eq] at h42
  refine h42.trans ?_
  have h1 : (Real.log X) ^ (150 * A_I + 1) ≤ (Real.log P) ^ (150 * A_I + 1) :=
    Real.rpow_le_rpow hlogX_pos.le hlogX_le (by positivity)
  have h2 : (Real.log X) ^ (-A_I) ≤ (4 : ℝ) ^ A_I * (Real.log P) ^ (-A_I) := by
    calc (Real.log X) ^ (-A_I)
        ≤ (Real.log P / 4) ^ (-A_I) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hlogX_ge (by linarith)
      _ = (Real.log P) ^ (-A_I) / (4 : ℝ) ^ (-A_I) :=
          Real.div_rpow hlogP_pos.le (by norm_num) (-A_I)
      _ = (4 : ℝ) ^ A_I * (Real.log P) ^ (-A_I) := by
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), div_inv_eq_mul, mul_comm]
  have hX_nn : 0 ≤ C_I * X := by positivity
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ h2) hX_nn
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Type I estimate: bounds `∑_{n ∈ Ioc ⌊P⌋₊ ⌊x⌋₊} (a * ζ)(n) e(φ n)` where
`supp(a) ⊆ [1, M_max]` with `M_max ≤ P^(2/3)` and `|a m| ≤ B_a`. -/
private lemma prop1_12_i_type_I
    {C_I ε' A_I K₁ P x N M B_a : ℝ} {j M_max : ℕ}
    (hProp42 : ∀ (X a b N' M' : ℝ) (j : ℕ),
      2 ≤ X → X ≤ a → a ≤ b → b ≤ X + X / (Real.log X) ^ (100 : ℕ) →
      2 ≤ j → (j : ℝ) ≤ 4 * Real.sqrt (Real.log X) →
      |N'| ≤ K₁ * Real.exp (Real.log X ^ ((3 : ℝ) / 2 - ε' / 2)) →
      |M'| ≤ K₁ * Real.exp (Real.log X ^ ((3 : ℝ) / 2 - ε' / 2)) →
      ‖∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, eChar (N' / (n : ℝ) + M' / (n : ℝ) ^ j)‖ ≤
        C_I * X * ((1 + (|N'| / X + |M'| / X ^ j)) ^ (-(1 : ℝ) / 40) *
          (Real.log X) ^ (150 * A_I + 1) + (Real.log X) ^ (-A_I)))
    (hC_I : 0 < C_I) (hA_I : 1 ≤ A_I) (hK₁ : 0 < K₁) (hBa : 0 ≤ B_a)
    (hP_ge : 4096 ≤ P) (hPx : P ≤ x) (hx_short : x ≤ P + P / (Real.log P) ^ (100 : ℕ))
    (hj2 : 2 ≤ j) (hj_bd : (j : ℝ) ≤ 2 * Real.sqrt (Real.log P))
    (hN : |N| ≤ K₁ * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')))
    (hM : |M| ≤ K₁ * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')))
    (hshift : ∀ X : ℝ, P ^ ((1 : ℝ) / 4) ≤ X →
      (Real.log P) ^ ((3 : ℝ) / 2 - ε') ≤ (Real.log X) ^ ((3 : ℝ) / 2 - ε' / 2))
    (a : ArithmeticFunction ℝ)
    (ha_supp : ∀ m : ℕ, M_max < m → a m = 0)
    (ha_bd : ∀ m ∈ Finset.Icc 1 M_max, |a m| ≤ B_a)
    (hM_max : (M_max : ℝ) ≤ P ^ ((2 : ℝ) / 3)) :
    let F := |N| / P + |M| / P ^ j
    ‖∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊x⌋₊,
        (((a * (ζ : ArithmeticFunction ℝ)) n : ℝ) : ℂ) *
          eChar (N / (n : ℝ) + M / (n : ℝ) ^ j)‖ ≤
      2 * B_a * C_I * P * Real.log P *
        ((1 + F) ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_I + 1) +
          (4 : ℝ) ^ A_I * (Real.log P) ^ (-A_I)) := by
  intro F
  have hP_pos : 0 < P := by linarith
  have hlogP_ge2 : 2 ≤ Real.log P := two_le_log_of_ge_4096 (by linarith)
  rw [sum_Ioc_dirichlet_mul_zeta hP_pos.le hPx a
    (fun n => eChar (N / (n : ℝ) + M / (n : ℝ) ^ j)) ha_supp]
  set E : ℝ := (1 + F) ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_I + 1) +
    (4 : ℝ) ^ A_I * (Real.log P) ^ (-A_I)
  have hE_nn : 0 ≤ E := by positivity
  have hharm : ∑ m ∈ Finset.Icc 1 M_max, (1 : ℝ) / (m : ℝ) ≤ 2 * Real.log P := by
    refine (sum_inv_Icc_le_one_add_log M_max).trans ?_
    have hmax_le : max (M_max : ℝ) 1 ≤ P := by
      refine max_le (hM_max.trans ?_) (by linarith)
      calc P ^ ((2 : ℝ) / 3) ≤ P ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = P := Real.rpow_one P
    have hlog : Real.log (max (M_max : ℝ) 1) ≤ Real.log P :=
      Real.log_le_log (by positivity) hmax_le
    linarith
  calc ‖∑ m ∈ Finset.Icc 1 M_max, (a m : ℂ) *
          ∑ k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊,
            eChar (N / ((m * k : ℕ) : ℝ) + M / ((m * k : ℕ) : ℝ) ^ j)‖
      ≤ ∑ m ∈ Finset.Icc 1 M_max, ‖(a m : ℂ) *
          ∑ k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊,
            eChar (N / ((m * k : ℕ) : ℝ) + M / ((m * k : ℕ) : ℝ) ^ j)‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.Icc 1 M_max, (B_a * C_I * P * E) * ((1 : ℝ) / (m : ℝ)) := by
        refine Finset.sum_le_sum (fun m hm => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hm_le : (m : ℝ) ≤ P ^ ((2 : ℝ) / 3) :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans hM_max
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hinner := prop1_12_i_type_I_inner hProp42 hC_I hA_I hK₁ hP_ge hPx hx_short hj2 hj_bd
          hN hM hshift hm1 hm_le (t := x / (m : ℝ))
          ⟨div_le_div_of_nonneg_right hPx hm_pos.le, le_rfl⟩
        calc |a m| * ‖∑ k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊,
                eChar (N / ((m * k : ℕ) : ℝ) + M / ((m * k : ℕ) : ℝ) ^ j)‖
            ≤ B_a * (C_I * (P / (m : ℝ)) * E) :=
              mul_le_mul (ha_bd m hm) hinner (norm_nonneg _) hBa
          _ = (B_a * C_I * P * E) * ((1 : ℝ) / (m : ℝ)) := by ring
    _ = (B_a * C_I * P * E) * ∑ m ∈ Finset.Icc 1 M_max, (1 : ℝ) / (m : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (B_a * C_I * P * E) * (2 * Real.log P) :=
        mul_le_mul_of_nonneg_left hharm (by positivity)
    _ = 2 * B_a * C_I * P * Real.log P * E := by ring

/-- Type I' estimate: bounds `∑_{n ∈ Ioc ⌊P⌋₊ ⌊x⌋₊} (moebiusLe y * log)(n) e(φ n)`
by applying Abel summation `norm_sum_Ioc_mul_log_le` to `prop1_12_i_type_I_inner`. -/
private lemma prop1_12_i_type_I_log
    {C_I ε' A_I K₁ P x N M : ℝ} {j y : ℕ}
    (hProp42 : ∀ (X a b N' M' : ℝ) (j : ℕ),
      2 ≤ X → X ≤ a → a ≤ b → b ≤ X + X / (Real.log X) ^ (100 : ℕ) →
      2 ≤ j → (j : ℝ) ≤ 4 * Real.sqrt (Real.log X) →
      |N'| ≤ K₁ * Real.exp (Real.log X ^ ((3 : ℝ) / 2 - ε' / 2)) →
      |M'| ≤ K₁ * Real.exp (Real.log X ^ ((3 : ℝ) / 2 - ε' / 2)) →
      ‖∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, eChar (N' / (n : ℝ) + M' / (n : ℝ) ^ j)‖ ≤
        C_I * X * ((1 + (|N'| / X + |M'| / X ^ j)) ^ (-(1 : ℝ) / 40) *
          (Real.log X) ^ (150 * A_I + 1) + (Real.log X) ^ (-A_I)))
    (hC_I : 0 < C_I) (hA_I : 1 ≤ A_I) (hK₁ : 0 < K₁)
    (hP_ge : 4096 ≤ P) (hPx : P ≤ x) (hx_short : x ≤ P + P / (Real.log P) ^ (100 : ℕ))
    (hx2P : x ≤ 2 * P)
    (hj2 : 2 ≤ j) (hj_bd : (j : ℝ) ≤ 2 * Real.sqrt (Real.log P))
    (hN : |N| ≤ K₁ * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')))
    (hM : |M| ≤ K₁ * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')))
    (hshift : ∀ X : ℝ, P ^ ((1 : ℝ) / 4) ≤ X →
      (Real.log P) ^ ((3 : ℝ) / 2 - ε') ≤ (Real.log X) ^ ((3 : ℝ) / 2 - ε' / 2))
    (hy_le : (y : ℝ) ≤ P ^ ((2 : ℝ) / 3)) :
    let F := |N| / P + |M| / P ^ j
    ‖∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊x⌋₊,
        (((moebiusLe y * ArithmeticFunction.log) n : ℝ) : ℂ) *
          eChar (N / (n : ℝ) + M / (n : ℝ) ^ j)‖ ≤
      8 * C_I * P * (Real.log P) ^ 2 *
        ((1 + F) ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_I + 1) +
          (4 : ℝ) ^ A_I * (Real.log P) ^ (-A_I)) := by
  intro F
  have hP_pos : 0 < P := by linarith
  have hlogP_ge2 : 2 ≤ Real.log P := two_le_log_of_ge_4096 (by linarith)
  rw [sum_Ioc_dirichlet_mul_log hP_pos.le hPx (moebiusLe y)
    (fun n => eChar (N / (n : ℝ) + M / (n : ℝ) ^ j)) (fun m hm => moebiusLe_eq_zero_of_gt hm)]
  set E : ℝ := (1 + F) ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_I + 1) +
    (4 : ℝ) ^ A_I * (Real.log P) ^ (-A_I)
  have hE_nn : 0 ≤ E := by positivity
  have hharm : ∑ m ∈ Finset.Icc 1 y, (1 : ℝ) / (m : ℝ) ≤ 2 * Real.log P := by
    refine (sum_inv_Icc_le_one_add_log y).trans ?_
    have hmax_le : max (y : ℝ) 1 ≤ P := by
      refine max_le (hy_le.trans ?_) (by linarith)
      calc P ^ ((2 : ℝ) / 3) ≤ P ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = P := Real.rpow_one P
    linarith [Real.log_le_log (by positivity) hmax_le]
  have hlog2P_le : Real.log (2 * P) ≤ 2 * Real.log P := by
    rw [Real.log_mul two_ne_zero hP_pos.ne']
    have hlog2 : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      simpa [Real.log_exp] using Real.log_le_log two_pos this
    linarith
  calc ‖∑ m ∈ Finset.Icc 1 y, (moebiusLe y m : ℂ) *
          ∑ k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊,
            (Real.log k : ℂ) * eChar (N / ((m * k : ℕ) : ℝ) + M / ((m * k : ℕ) : ℝ) ^ j)‖
      ≤ ∑ m ∈ Finset.Icc 1 y, ‖(moebiusLe y m : ℂ) *
          ∑ k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊,
            (Real.log k : ℂ) * eChar (N / ((m * k : ℕ) : ℝ) + M / ((m * k : ℕ) : ℝ) ^ j)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.Icc 1 y, (4 * Real.log P * C_I * P * E) * ((1 : ℝ) / (m : ℝ)) := by
        refine Finset.sum_le_sum (fun m hm => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
        have hm_le : (m : ℝ) ≤ P ^ ((2 : ℝ) / 3) :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans hy_le
        have hPm_ge1 : 1 ≤ P / (m : ℝ) := by
          rw [one_le_div hm_pos]
          calc (m : ℝ) ≤ P ^ ((2 : ℝ) / 3) := hm_le
            _ ≤ P ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = P := Real.rpow_one P
        have habel := norm_sum_Ioc_mul_log_le hPm_ge1
          (div_le_div_of_nonneg_right hPx hm_pos.le) (M := C_I * (P / (m : ℝ)) * E)
          (by positivity)
          (fun t ht => prop1_12_i_type_I_inner hProp42 hC_I hA_I hK₁ hP_ge hPx hx_short
            hj2 hj_bd hN hM hshift hm1 hm_le ht)
        have hlog_xm : Real.log (x / (m : ℝ)) ≤ 2 * Real.log P := by
          refine (Real.log_le_log (div_pos (by linarith) hm_pos) ?_).trans hlog2P_le
          exact (div_le_self (by linarith) hm_ge1).trans hx2P
        calc |moebiusLe y m| * ‖∑ k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊,
                (Real.log k : ℂ) * eChar (N / ((m * k : ℕ) : ℝ) + M / ((m * k : ℕ) : ℝ) ^ j)‖
            ≤ 1 * (2 * Real.log (x / (m : ℝ)) * (C_I * (P / (m : ℝ)) * E)) :=
              mul_le_mul (abs_moebiusLe_le_one y m) habel (norm_nonneg _) zero_le_one
          _ ≤ 1 * (2 * (2 * Real.log P) * (C_I * (P / (m : ℝ)) * E)) := by gcongr
          _ = (4 * Real.log P * C_I * P * E) * ((1 : ℝ) / (m : ℝ)) := by ring
    _ = (4 * Real.log P * C_I * P * E) * ∑ m ∈ Finset.Icc 1 y, (1 : ℝ) / (m : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (4 * Real.log P * C_I * P * E) * (2 * Real.log P) :=
        mul_le_mul_of_nonneg_left hharm (by positivity)
    _ = 8 * C_I * P * (Real.log P) ^ 2 * E := by ring

/-! ## Part 4: Type II Estimates via Cauchy–Schwarz and Shorter-than-Dyadic Partition -/

/-- Off-diagonal Type II correlation sum bound for `k ≠ k'` in `(N_s, (1 + δ) N_s]`. -/
private lemma prop1_12_i_type_II_offdiag
    {C_II ε' A_II K₁ P x N M M_r N_s δ : ℝ} {j k k' : ℕ}
    (hProp42 : ∀ (X a b N' M' : ℝ) (j : ℕ),
      2 ≤ X → X ≤ a → a ≤ b → b ≤ X + X / (Real.log X) ^ (100 : ℕ) →
      2 ≤ j → (j : ℝ) ≤ 4 * Real.sqrt (Real.log X) →
      |N'| ≤ K₁ * Real.exp (Real.log X ^ ((3 : ℝ) / 2 - ε' / 2)) →
      |M'| ≤ K₁ * Real.exp (Real.log X ^ ((3 : ℝ) / 2 - ε' / 2)) →
      ‖∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, eChar (N' / (n : ℝ) + M' / (n : ℝ) ^ j)‖ ≤
        C_II * X * ((1 + (|N'| / X + |M'| / X ^ j)) ^ (-(1 : ℝ) / 40) *
          (Real.log X) ^ (150 * A_II + 1) + (Real.log X) ^ (-A_II)))
    (hC_II : 0 < C_II) (hA_II : 1 ≤ A_II) (hK₁ : 0 < K₁)
    (hP_ge : 4096 ≤ P) (hPx : P ≤ x)
    (hδ0 : 0 < δ) (hδ_eq : δ = ((Real.log P) ^ (100 : ℕ))⁻¹) (hδ1 : δ ≤ 1)
    (hpow2 : (1 + δ) ^ (2 * j) ≤ 2)
    (hj2 : 2 ≤ j) (hj_bd : (j : ℝ) ≤ 2 * Real.sqrt (Real.log P))
    (hN : |N| ≤ K₁ * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')))
    (hM : |M| ≤ K₁ * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')))
    (hshift : ∀ X : ℝ, P ^ ((1 : ℝ) / 4) ≤ X →
      (Real.log P) ^ ((3 : ℝ) / 2 - ε') ≤ (Real.log X) ^ ((3 : ℝ) / 2 - ε' / 2))
    (hMr_lo : P ^ ((1 : ℝ) / 4) ≤ M_r) (hMr_hi : M_r ≤ P)
    (hNs_pos : 0 < N_s) (hMN_hi : M_r * N_s ≤ (1 + δ) * P)
    (hF_pos : 0 < |N| / P + |M| / P ^ j)
    (hk : k ∈ Finset.Ioc ⌊N_s⌋₊ ⌊(1 + δ) * N_s⌋₊)
    (hk' : k' ∈ Finset.Ioc ⌊N_s⌋₊ ⌊(1 + δ) * N_s⌋₊) (hne : k ≠ k') :
    let F := |N| / P + |M| / P ^ j
    ‖∑ m ∈ (Finset.Ioc ⌊M_r⌋₊ ⌊(1 + δ) * M_r⌋₊).filter
        (fun m => (⌊P⌋₊ < m * k ∧ m * k ≤ ⌊x⌋₊) ∧ (⌊P⌋₊ < m * k' ∧ m * k' ≤ ⌊x⌋₊)),
        eChar ((N / ((m * k : ℕ) : ℝ) + M / ((m * k : ℕ) : ℝ) ^ j) -
          (N / ((m * k' : ℕ) : ℝ) + M / ((m * k' : ℕ) : ℝ) ^ j))‖ ≤
      C_II * M_r * (2 * N_s ^ ((1 : ℝ) / 40) * F ^ (-(1 : ℝ) / 40) *
          (natDist k k' : ℝ) ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_II + 1) +
        (4 : ℝ) ^ A_II * (Real.log P) ^ (-A_II)) := by
  intro F
  have hP_pos : 0 < P := by linarith
  have hx_nn : 0 ≤ x := by linarith
  have hMr_ge2 : 2 ≤ M_r := by
    have h1 : (2 : ℝ) ≤ P ^ ((1 : ℝ) / 4) := by
      have : (2 : ℝ) ^ (4 : ℝ) ≤ P := by norm_num; linarith
      calc (2 : ℝ) = ((2 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ P ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) this (by norm_num)
    exact h1.trans hMr_lo
  have hMr_pos : 0 < M_r := by linarith
  have hlogP_pos : 0 < Real.log P := Real.log_pos (by linarith)
  have hlogM_pos : 0 < Real.log M_r := Real.log_pos (by linarith)
  have hlogM_le : Real.log M_r ≤ Real.log P := Real.log_le_log hMr_pos hMr_hi
  have hlogM_ge : Real.log P / 4 ≤ Real.log M_r := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hP_pos _) hMr_lo
    rw [Real.log_rpow hP_pos] at h1; linarith
  have hk_pos : 0 < k := by have := (Finset.mem_Ioc.mp hk).1; omega
  have hk'_pos : 0 < k' := by have := (Finset.mem_Ioc.mp hk').1; omega
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
  have hk'_ge1 : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'_pos
  have hk_le : (k : ℝ) ≤ (1 + δ) * N_s :=
    (Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2).trans (Nat.floor_le (by positivity))
  have hk'_le : (k' : ℝ) ≤ (1 + δ) * N_s :=
    (Nat.cast_le.mpr (Finset.mem_Ioc.mp hk').2).trans (Nat.floor_le (by positivity))
  -- Identify the filtered range of `m` as `Finset.Ioc ⌊α⌋₊ ⌊β⌋₊`.
  set α : ℝ := max M_r (max (P / (k : ℝ)) (P / (k' : ℝ)))
  set β : ℝ := min ((1 + δ) * M_r) (min (x / (k : ℝ)) (x / (k' : ℝ)))
  have hset_eq : (Finset.Ioc ⌊M_r⌋₊ ⌊(1 + δ) * M_r⌋₊).filter
      (fun m => (⌊P⌋₊ < m * k ∧ m * k ≤ ⌊x⌋₊) ∧ (⌊P⌋₊ < m * k' ∧ m * k' ≤ ⌊x⌋₊)) =
      Finset.Ioc ⌊α⌋₊ ⌊β⌋₊ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    have hfloor_max : ⌊α⌋₊ = max ⌊M_r⌋₊ (max ⌊P / (k : ℝ)⌋₊ ⌊P / (k' : ℝ)⌋₊) := by
      simp only [α, Nat.floor_mono.map_max]
    have hfloor_min : ⌊β⌋₊ = min ⌊(1 + δ) * M_r⌋₊ (min ⌊x / (k : ℝ)⌋₊ ⌊x / (k' : ℝ)⌋₊) := by
      simp only [β, Nat.floor_mono.map_min]
    rw [hfloor_max, hfloor_min, max_lt_iff, max_lt_iff, le_min_iff, le_min_iff]
    have h1 : ⌊P⌋₊ < m * k ↔ ⌊P / (k : ℝ)⌋₊ < m := by
      rw [mul_comm, floor_lt_mul_iff_floor_div_lt hP_pos.le hk_pos]
    have h2 : m * k ≤ ⌊x⌋₊ ↔ m ≤ ⌊x / (k : ℝ)⌋₊ := by
      rw [mul_comm, mul_le_floor_iff_le_floor_div hx_nn hk_pos]
    have h3 : ⌊P⌋₊ < m * k' ↔ ⌊P / (k' : ℝ)⌋₊ < m := by
      rw [mul_comm, floor_lt_mul_iff_floor_div_lt hP_pos.le hk'_pos]
    have h4 : m * k' ≤ ⌊x⌋₊ ↔ m ≤ ⌊x / (k' : ℝ)⌋₊ := by
      rw [mul_comm, mul_le_floor_iff_le_floor_div hx_nn hk'_pos]
    rw [h1, h2, h3, h4]
    tauto
  rw [hset_eq]
  -- If `β < α`, the interval `Ioc ⌊α⌋₊ ⌊β⌋₊` is empty.
  by_cases hαβ : α ≤ β
  swap
  · push Not at hαβ
    have hemp : Finset.Ioc ⌊α⌋₊ ⌊β⌋₊ = ∅ := Finset.Ioc_eq_empty_of_le (Nat.floor_mono hαβ.le)
    rw [hemp, Finset.sum_empty, norm_zero]
    positivity
  -- Apply `proposition4_2_Ioc` on `[α, β] ⊆ [M_r, (1 + δ) M_r]`.
  set N' : ℝ := N * (1 / (k : ℝ) - 1 / (k' : ℝ))
  set M' : ℝ := M * (1 / (k : ℝ) ^ j - 1 / (k' : ℝ) ^ j)
  have hsum_eq : ∑ m ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊,
        eChar ((N / ((m * k : ℕ) : ℝ) + M / ((m * k : ℕ) : ℝ) ^ j) -
          (N / ((m * k' : ℕ) : ℝ) + M / ((m * k' : ℕ) : ℝ) ^ j)) =
      ∑ m ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, eChar (N' / (m : ℝ) + M' / (m : ℝ) ^ j) := by
    refine Finset.sum_congr rfl (fun m _ => ?_)
    congr 1
    simp only [N', M', Nat.cast_mul, mul_pow]
    ring
  rw [hsum_eq]
  have hβ_short : β ≤ M_r + M_r / (Real.log M_r) ^ (100 : ℕ) := by
    calc β ≤ (1 + δ) * M_r := min_le_left _ _
      _ = M_r + M_r / (Real.log P) ^ (100 : ℕ) := by rw [hδ_eq]; ring
      _ ≤ M_r + M_r / (Real.log M_r) ^ (100 : ℕ) := by gcongr
  have hj_M : (j : ℝ) ≤ 4 * Real.sqrt (Real.log M_r) := by
    have hsq : Real.sqrt (Real.log P) ≤ 2 * Real.sqrt (Real.log M_r) := by
      have h1 : Real.sqrt (Real.log P) = 2 * Real.sqrt (Real.log P / 4) := by
        rw [Real.sqrt_div hlogP_pos.le, show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]; ring
      rw [h1]; exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlogM_ge) zero_le_two
    linarith
  have hN'_le : |N'| ≤ K₁ * Real.exp (Real.log M_r ^ ((3 : ℝ) / 2 - ε' / 2)) := by
    have hdiff : |1 / (k : ℝ) - 1 / (k' : ℝ)| ≤ 1 := by
      have h1 : 0 ≤ 1 / (k : ℝ) := by positivity
      have h2 : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ hk_ge1 (by positivity)
      have h3 : 0 ≤ 1 / (k' : ℝ) := by positivity
      have h4 : 1 / (k' : ℝ) ≤ 1 := div_le_one_of_le₀ hk'_ge1 (by positivity)
      rw [abs_le]; constructor <;> linarith
    have h1 : |N'| ≤ |N| := by
      simp only [N', abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hdiff
    exact h1.trans (hN.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (hshift M_r hMr_lo)) hK₁.le))
  have hM'_le : |M'| ≤ K₁ * Real.exp (Real.log M_r ^ ((3 : ℝ) / 2 - ε' / 2)) := by
    have hdiff : |1 / (k : ℝ) ^ j - 1 / (k' : ℝ) ^ j| ≤ 1 := by
      have h1 : 0 ≤ 1 / (k : ℝ) ^ j := by positivity
      have h2 : 1 / (k : ℝ) ^ j ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hk_ge1) (by positivity)
      have h3 : 0 ≤ 1 / (k' : ℝ) ^ j := by positivity
      have h4 : 1 / (k' : ℝ) ^ j ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hk'_ge1) (by positivity)
      rw [abs_le]; constructor <;> linarith
    have h1 : |M'| ≤ |M| := by
      simp only [M', abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hdiff
    exact h1.trans (hM.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (hshift M_r hMr_lo)) hK₁.le))
  have h42 := hProp42 M_r α β N' M' j hMr_ge2 (le_max_left _ _) hαβ hβ_short hj2 hj_M hN'_le hM'_le
  -- Lower bound `F' = |N'| / M_r + |M'| / M_r^j ≥ (1 / 8) * (dist k k' / N_s) * F`.
  set d : ℝ := (natDist k k' : ℝ)
  have hd_eq : |(k' : ℝ) - (k : ℝ)| = d := by
    simp only [d, natDist]
    rcases le_or_gt k k' with hle | hlt
    · have h0 : k - k' = 0 := Nat.sub_eq_zero_of_le hle
      rw [h0, zero_add, Nat.cast_sub hle, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
    · have h0 : k' - k = 0 := Nat.sub_eq_zero_of_le hlt.le
      rw [h0, add_zero, Nat.cast_sub hlt.le,
        abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr hlt))]; ring
  have hd_pos : 0 < d := by
    have : 0 < natDist k k' := by simp only [natDist]; omega
    dsimp only [d]; exact_mod_cast this
  have hMk_le : M_r * (k : ℝ) ≤ (1 + δ) ^ 2 * P := by
    calc M_r * (k : ℝ) ≤ M_r * ((1 + δ) * N_s) := mul_le_mul_of_nonneg_left hk_le hMr_pos.le
      _ = (1 + δ) * (M_r * N_s) := by ring
      _ ≤ (1 + δ) * ((1 + δ) * P) := mul_le_mul_of_nonneg_left hMN_hi (by linarith)
      _ = (1 + δ) ^ 2 * P := by ring
  have hMk'_le : M_r * (k' : ℝ) ≤ (1 + δ) ^ 2 * P := by
    calc M_r * (k' : ℝ) ≤ M_r * ((1 + δ) * N_s) := mul_le_mul_of_nonneg_left hk'_le hMr_pos.le
      _ = (1 + δ) * (M_r * N_s) := by ring
      _ ≤ (1 + δ) * ((1 + δ) * P) := mul_le_mul_of_nonneg_left hMN_hi (by linarith)
      _ = (1 + δ) ^ 2 * P := by ring
  have hN'_lb : (1 / 8) * (d / N_s) * (|N| / P) ≤ |N'| / M_r := by
    have hrew_N : |N'| / M_r = |N| * d / (M_r * (k : ℝ) * (k' : ℝ)) := by
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      have hk'0 : (k' : ℝ) ≠ 0 := by positivity
      have hsub : 1 / (k : ℝ) - 1 / (k' : ℝ) = ((k' : ℝ) - (k : ℝ)) / ((k : ℝ) * (k' : ℝ)) := by
        field_simp [hk0, hk'0]
      simp only [N', hsub, abs_mul, abs_div, hd_eq,
        abs_of_pos (mul_pos (by positivity : (0 : ℝ) < k) (by positivity : (0 : ℝ) < k'))]
      ring
    rw [hrew_N]
    have hden : M_r * (k : ℝ) * (k' : ℝ) ≤ 8 * P * N_s := by
      have h1δ : 1 + δ ≤ 2 := by linarith
      calc M_r * (k : ℝ) * (k' : ℝ)
          ≤ ((1 + δ) ^ 2 * P) * ((1 + δ) * N_s) :=
            mul_le_mul hMk_le hk'_le (by positivity) (by positivity)
        _ ≤ (2 ^ 2 * P) * (2 * N_s) := by gcongr
        _ = 8 * P * N_s := by ring
    calc (1 / 8) * (d / N_s) * (|N| / P)
        = |N| * d / (8 * P * N_s) := by ring
      _ ≤ |N| * d / (M_r * (k : ℝ) * (k' : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hM'_lb : (1 / 8) * (d / N_s) * (|M| / P ^ j) ≤ |M'| / M_r ^ j := by
    set u : ℝ := min (k : ℝ) (k' : ℝ)
    set v : ℝ := max (k : ℝ) (k' : ℝ)
    have hu_pos : 0 < u := lt_min (by positivity) (by positivity)
    have huv : u ≤ v := min_le_max
    have hvu : v - u = d := by
      rw [← hd_eq]
      rcases le_or_gt (k : ℝ) (k' : ℝ) with hle | hlt
      · simp only [u, v, min_eq_left hle, max_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
      · simp only [u, v, min_eq_right hlt.le, max_eq_left hlt.le,
          abs_of_neg (sub_neg.mpr hlt)]; ring
    have hpow_diff : d * u ^ (j - 1) ≤ |(k' : ℝ) ^ j - (k : ℝ) ^ j| := by
      have habs : |(k' : ℝ) ^ j - (k : ℝ) ^ j| = v ^ j - u ^ j := by
        rcases le_or_gt (k : ℝ) (k' : ℝ) with hle | hlt
        · simp only [u, v, min_eq_left hle, max_eq_right hle,
            abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) hle j))]
        · simp only [u, v, min_eq_right hlt.le, max_eq_left hlt.le]
          rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ (by positivity) hlt.le j))]; ring
      rw [habs, ← hvu]
      exact pow_sub_pow_ge hu_pos.le huv (by omega)
    have huv_prod : (k : ℝ) * (k' : ℝ) = u * v := by
      rcases le_or_gt (k : ℝ) (k' : ℝ) with hle | hlt
      · simp [u, v, min_eq_left hle, max_eq_right hle]
      · simp [u, v, min_eq_right hlt.le, max_eq_left hlt.le, mul_comm]
    have hrew_M :
        |M'| / M_r ^ j = |M| * |(k' : ℝ) ^ j - (k : ℝ) ^ j| / (u ^ j * (M_r * v) ^ j) := by
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      have hk'0 : (k' : ℝ) ≠ 0 := by positivity
      have hsub : 1 / (k : ℝ) ^ j - 1 / (k' : ℝ) ^ j =
          ((k' : ℝ) ^ j - (k : ℝ) ^ j) / ((k : ℝ) * (k' : ℝ)) ^ j := by
        rw [mul_pow]; field_simp [hk0, hk'0]
      simp only [M', hsub, huv_prod, mul_pow, abs_mul, abs_div,
        abs_of_pos (pow_pos hu_pos j), abs_of_pos (pow_pos (hu_pos.trans_le huv) j)]
      ring
    rw [hrew_M]
    have hu_le : u ≤ 2 * N_s := by
      have hu_k : u ≤ (k : ℝ) := min_le_left _ _
      have h1δ : 1 + δ ≤ 2 := by linarith only [hδ1]
      nlinarith only [hu_k, hk_le, h1δ, hNs_pos]
    have hMv_pow : (M_r * v) ^ j ≤ 2 * P ^ j := by
      have hMv : M_r * v ≤ (1 + δ) ^ 2 * P := by
        rcases max_choice (k : ℝ) (k' : ℝ) with hv | hv <;> simp only [v, hv]
        · exact hMk_le
        · exact hMk'_le
      calc (M_r * v) ^ j ≤ ((1 + δ) ^ 2 * P) ^ j := pow_le_pow_left₀ (by positivity) hMv j
        _ = (1 + δ) ^ (2 * j) * P ^ j := by rw [mul_pow, ← pow_mul]
        _ ≤ 2 * P ^ j := mul_le_mul_of_nonneg_right hpow2 (by positivity)
    have hden : u * (M_r * v) ^ j ≤ 8 * N_s * P ^ j := by
      calc u * (M_r * v) ^ j ≤ (2 * N_s) * (2 * P ^ j) :=
            mul_le_mul hu_le hMv_pow (by positivity) (by positivity)
        _ = 4 * N_s * P ^ j := by ring
        _ ≤ 8 * N_s * P ^ j := by
            have hPj := pow_pos hP_pos j
            nlinarith only [hPj, hNs_pos]
    have hcancel : |M| * (d * u ^ (j - 1)) / (u ^ j * (M_r * v) ^ j) =
        |M| * d / (u * (M_r * v) ^ j) := by
      have hj_eq : u ^ j = u * u ^ (j - 1) := by
        have : j = (j - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ, mul_comm]
      rw [hj_eq]
      field_simp [hu_pos.ne']
    calc (1 / 8) * (d / N_s) * (|M| / P ^ j)
        = |M| * d / (8 * N_s * P ^ j) := by ring
      _ ≤ |M| * d / (u * (M_r * v) ^ j) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = |M| * (d * u ^ (j - 1)) / (u ^ j * (M_r * v) ^ j) := hcancel.symm
      _ ≤ |M| * |(k' : ℝ) ^ j - (k : ℝ) ^ j| / (u ^ j * (M_r * v) ^ j) := by gcongr
  have hF'_lb : (1 / 8) * (d / N_s) * F ≤ 1 + (|N'| / M_r + |M'| / M_r ^ j) := by
    simp only [F]; linarith
  have hrpow_F' : (1 + (|N'| / M_r + |M'| / M_r ^ j)) ^ (-(1 : ℝ) / 40) ≤
      2 * N_s ^ ((1 : ℝ) / 40) * F ^ (-(1 : ℝ) / 40) * d ^ (-(1 : ℝ) / 40) := by
    have h8 : ((1 : ℝ) / 8) ^ (-(1 : ℝ) / 40) ≤ 2 := by
      rw [show -(1 : ℝ) / 40 = -((1 : ℝ) / 40) by ring, Real.rpow_neg (by norm_num),
        one_div, Real.inv_rpow (by norm_num), inv_inv]
      calc (8 : ℝ) ^ ((1 : ℝ) / 40) ≤ (8 : ℝ) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := by
            rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
            norm_num
    calc (1 + (|N'| / M_r + |M'| / M_r ^ j)) ^ (-(1 : ℝ) / 40)
        ≤ ((1 / 8) * (d / N_s) * F) ^ (-(1 : ℝ) / 40) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hF'_lb (by norm_num)
      _ = ((1 : ℝ) / 8) ^ (-(1 : ℝ) / 40) * (d / N_s) ^ (-(1 : ℝ) / 40) * F ^ (-(1 : ℝ) / 40) := by
          rw [Real.mul_rpow (by positivity) hF_pos.le,
            Real.mul_rpow (by norm_num) (by positivity)]
      _ = ((1 : ℝ) / 8) ^ (-(1 : ℝ) / 40) * N_s ^ ((1 : ℝ) / 40) *
            F ^ (-(1 : ℝ) / 40) * d ^ (-(1 : ℝ) / 40) := by
          rw [Real.div_rpow hd_pos.le hNs_pos.le,
            show -(1 : ℝ) / 40 = -((1 : ℝ) / 40) by ring,
            Real.rpow_neg hNs_pos.le, div_inv_eq_mul]
          ring
      _ ≤ 2 * N_s ^ ((1 : ℝ) / 40) * F ^ (-(1 : ℝ) / 40) * d ^ (-(1 : ℝ) / 40) := by gcongr
  refine h42.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
  · exact mul_le_mul hrpow_F'
      (Real.rpow_le_rpow hlogM_pos.le hlogM_le (by positivity)) (by positivity) (by positivity)
  · calc (Real.log M_r) ^ (-A_II)
        ≤ (Real.log P / 4) ^ (-A_II) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hlogM_ge (by linarith)
      _ = (Real.log P) ^ (-A_II) / (4 : ℝ) ^ (-A_II) :=
          Real.div_rpow hlogP_pos.le (by norm_num) (-A_II)
      _ = (4 : ℝ) ^ A_II * (Real.log P) ^ (-A_II) := by
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), div_inv_eq_mul, mul_comm]

/-- Single shorter-than-dyadic Type II block bound via Cauchy–Schwarz and
`prop1_12_i_type_II_offdiag`. -/
private lemma prop1_12_i_type_II_block
    {C_II ε' A_II K₁ P x N M M_r N_s δ : ℝ} {j : ℕ}
    (hProp42 : ∀ (X a b N' M' : ℝ) (j : ℕ),
      2 ≤ X → X ≤ a → a ≤ b → b ≤ X + X / (Real.log X) ^ (100 : ℕ) →
      2 ≤ j → (j : ℝ) ≤ 4 * Real.sqrt (Real.log X) →
      |N'| ≤ K₁ * Real.exp (Real.log X ^ ((3 : ℝ) / 2 - ε' / 2)) →
      |M'| ≤ K₁ * Real.exp (Real.log X ^ ((3 : ℝ) / 2 - ε' / 2)) →
      ‖∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, eChar (N' / (n : ℝ) + M' / (n : ℝ) ^ j)‖ ≤
        C_II * X * ((1 + (|N'| / X + |M'| / X ^ j)) ^ (-(1 : ℝ) / 40) *
          (Real.log X) ^ (150 * A_II + 1) + (Real.log X) ^ (-A_II)))
    (hC_II : 0 < C_II) (hA_II : 1 ≤ A_II) (hK₁ : 0 < K₁)
    (hP_ge : 4096 ≤ P) (hPx : P ≤ x) (hx_short : x ≤ P + P / (Real.log P) ^ (100 : ℕ))
    (_hx2P : x ≤ 2 * P)
    (hδ0 : 0 < δ) (hδ_eq : δ = ((Real.log P) ^ (100 : ℕ))⁻¹) (hδ1 : δ ≤ 1)
    (hpow2 : (1 + δ) ^ (2 * j) ≤ 2)
    (hj2 : 2 ≤ j) (hj_bd : (j : ℝ) ≤ 2 * Real.sqrt (Real.log P))
    (hN : |N| ≤ K₁ * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')))
    (hM : |M| ≤ K₁ * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')))
    (hshift : ∀ X : ℝ, P ^ ((1 : ℝ) / 4) ≤ X →
      (Real.log P) ^ ((3 : ℝ) / 2 - ε') ≤ (Real.log X) ^ ((3 : ℝ) / 2 - ε' / 2))
    (hMr_lo : P ^ ((1 : ℝ) / 4) ≤ M_r) (hNs_lo : P ^ ((1 : ℝ) / 4) ≤ N_s)
    (hF_pos : 0 < |N| / P + |M| / P ^ j)
    (a b : ArithmeticFunction ℝ)
    (ha_bd : ∀ m, |a m| ≤ 1)
    (hb_bd : ∀ k, k ≤ ⌊x⌋₊ → |b k| ≤ Real.log (2 * P)) :
    let F := |N| / P + |M| / P ^ j
    let I_m := Finset.Ioc ⌊M_r⌋₊ ⌊(1 + δ) * M_r⌋₊
    let I_k := Finset.Ioc ⌊N_s⌋₊ ⌊(1 + δ) * N_s⌋₊
    ‖∑ m ∈ I_m, (a m : ℂ) *
        ∑ k ∈ I_k.filter (fun k => k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊),
          (b k : ℂ) * eChar (N / ((m * k : ℕ) : ℝ) + M / ((m * k : ℕ) : ℝ) ^ j)‖ ^ 2 ≤
      32 * P ^ 2 * (Real.log P) ^ 2 *
        (4 / P ^ ((1 : ℝ) / 4) +
          32 * C_II * F ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_II + 1) +
          4 * C_II * (4 : ℝ) ^ A_II * (Real.log P) ^ (-A_II)) := by
  intro F I_m I_k
  have hP_pos : 0 < P := by linarith
  have hP14_ge2 : (2 : ℝ) ≤ P ^ ((1 : ℝ) / 4) := by
    have : (2 : ℝ) ^ (4 : ℝ) ≤ P := by norm_num; linarith
    calc (2 : ℝ) = ((2 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ P ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) this (by norm_num)
  have hMr_pos : 0 < M_r := by linarith
  have hNs_pos : 0 < N_s := by linarith
  have hlogP_ge2 : 2 ≤ Real.log P := two_le_log_of_ge_4096 (by linarith)
  -- Empty-block check: if `M_r * N_s > (1 + δ) * P`, the filtered sum vanishes identically.
  by_cases hMN_hi : M_r * N_s ≤ (1 + δ) * P
  swap
  · push Not at hMN_hi
    have hzero : ∀ m ∈ I_m,
        I_k.filter (fun k => k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊) = ∅ := by
      intro m hm
      rw [Finset.filter_eq_empty_iff]
      intro k hk hmem
      have hm_gt : M_r < (m : ℝ) := (Nat.lt_floor_add_one M_r).trans_le
        (by exact_mod_cast (Finset.mem_Ioc.mp hm).1)
      have hk_gt : N_s < (k : ℝ) := (Nat.lt_floor_add_one N_s).trans_le
        (by exact_mod_cast (Finset.mem_Ioc.mp hk).1)
      have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
      have hmk_le : m * k ≤ ⌊x⌋₊ :=
        (mul_le_floor_iff_le_floor_div (by linarith) hm_pos).mpr (Finset.mem_Ioc.mp hmem).2
      have hmk_r : (m : ℝ) * (k : ℝ) ≤ x := by
        have h1 : ((m * k : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := Nat.cast_le.mpr hmk_le
        rw [Nat.cast_mul] at h1
        exact h1.trans (Nat.floor_le (by linarith))
      have hx_le : x ≤ (1 + δ) * P := by
        calc x ≤ P + P / (Real.log P) ^ (100 : ℕ) := hx_short
          _ = (1 + δ) * P := by rw [hδ_eq]; ring
      have hprod : M_r * N_s < (m : ℝ) * (k : ℝ) := mul_lt_mul'' hm_gt hk_gt hMr_pos.le hNs_pos.le
      linarith
    have hS0 : ∑ m ∈ I_m, (a m : ℂ) *
        ∑ k ∈ I_k.filter (fun k => k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊),
          (b k : ℂ) * eChar (N / ((m * k : ℕ) : ℝ) + M / ((m * k : ℕ) : ℝ) ^ j) = 0 :=
      Finset.sum_eq_zero (fun m hm => by rw [hzero m hm, Finset.sum_empty, mul_zero])
    rw [hS0, norm_zero, sq, mul_zero]
    positivity
  -- Nonempty regime: `M_r ≤ P` and `M_r * N_s ≤ (1 + δ) * P ≤ 2 * P`.
  have hMr_hi : M_r ≤ P := by
    have h1 : M_r * 2 ≤ M_r * N_s := mul_le_mul_of_nonneg_left (by linarith) hMr_pos.le
    have h2 : (1 + δ) * P ≤ 2 * P := mul_le_mul_of_nonneg_right (by linarith) hP_pos.le
    linarith
  let φ : ℕ → ℝ := fun n => N / (n : ℝ) + M / (n : ℝ) ^ j
  let ind : ℕ → ℕ → Prop := fun m k => ⌊P⌋₊ < m * k ∧ m * k ≤ ⌊x⌋₊
  have hind_iff : ∀ m ∈ I_m, ∀ k,
      k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊ ↔ ind m k := by
    intro m hm k
    have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
    have hx_nn : 0 ≤ x := by linarith only [hP_pos, hPx]
    rw [Finset.mem_Ioc]
    simp only [ind]
    rw [floor_lt_mul_iff_floor_div_lt hP_pos.le hm_pos,
      mul_le_floor_iff_le_floor_div hx_nn hm_pos]
  let g : ℕ → ℕ → ℂ := fun m k =>
    if ind m k then (b k : ℂ) * eChar (φ (m * k)) else 0
  have hIm_card : (I_m.card : ℝ) ≤ 2 * M_r := by
    have h1 : I_m.card ≤ ⌊(1 + δ) * M_r⌋₊ := by
      simp only [I_m, Nat.card_Ioc]; omega
    exact (Nat.cast_le.mpr h1).trans
      ((Nat.floor_le (by positivity)).trans (by nlinarith only [hδ1, hMr_pos]))
  have hIk_card : (I_k.card : ℝ) ≤ 2 * N_s := by
    have h1 : I_k.card ≤ ⌊(1 + δ) * N_s⌋₊ := by
      simp only [I_k, Nat.card_Ioc]; omega
    exact (Nat.cast_le.mpr h1).trans
      ((Nat.floor_le (by positivity)).trans (by nlinarith only [hδ1, hNs_pos]))
  -- Step 1: Triangle inequality + Cauchy–Schwarz in `m`.
  have hCS : ‖∑ m ∈ I_m, (a m : ℂ) *
        ∑ k ∈ I_k.filter (fun k => k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊),
          (b k : ℂ) * eChar (φ (m * k))‖ ^ 2 ≤
      (I_m.card : ℝ) * ∑ m ∈ I_m, ‖∑ k ∈ I_k, g m k‖ ^ 2 := by
    have htri : ‖∑ m ∈ I_m, (a m : ℂ) *
          ∑ k ∈ I_k.filter (fun k => k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊),
            (b k : ℂ) * eChar (φ (m * k))‖ ≤
        ∑ m ∈ I_m, ‖∑ k ∈ I_k, g m k‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun m hm => ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have heq : ∑ k ∈ I_k.filter (fun k => k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊),
            (b k : ℂ) * eChar (φ (m * k)) = ∑ k ∈ I_k, g m k := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        simp only [g, hind_iff m hm k]
      rw [heq]
      exact mul_le_of_le_one_left (norm_nonneg _) (ha_bd m)
    have hsq := sq_sum_le_card_mul_sum_sq (s := I_m) (f := fun m => ‖∑ k ∈ I_k, g m k‖)
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    exact h1.trans hsq
  -- Step 2: Expand `∑ m ∈ I_m, ‖∑ k ∈ I_k, g m k‖ ^ 2` and swap sums.
  have hlog2P_le : Real.log (2 * P) ≤ 2 * Real.log P := by
    rw [Real.log_mul two_ne_zero hP_pos.ne']
    have hlog2 : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      simpa [Real.log_exp] using Real.log_le_log two_pos this
    linarith
  let X_sum : ℕ → ℕ → ℂ := fun k k' =>
    ∑ m ∈ I_m.filter (fun m => ind m k ∧ ind m k'), eChar (φ (m * k) - φ (m * k'))
  have hexpand : ∑ m ∈ I_m, ‖∑ k ∈ I_k, g m k‖ ^ 2 ≤
      4 * (Real.log P) ^ 2 * ∑ k ∈ I_k, ∑ k' ∈ I_k, ‖X_sum k k'‖ := by
    have heq_re : ∑ m ∈ I_m, ‖∑ k ∈ I_k, g m k‖ ^ 2 =
        (∑ k ∈ I_k, ∑ k' ∈ I_k, (b k : ℂ) * (b k' : ℂ) * X_sum k k').re := by
      have h1 : ∀ m ∈ I_m, ‖∑ k ∈ I_k, g m k‖ ^ 2 =
          (∑ k ∈ I_k, ∑ k' ∈ I_k, g m k * star (g m k')).re :=
        fun m _ => norm_sq_sum_eq_re_double_sum I_k (g m)
      rw [Finset.sum_congr rfl h1, ← Complex.re_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k' _ => ?_)
      simp only [X_sum, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      simp only [g]
      by_cases h1 : ind m k <;> by_cases h2 : ind m k'
      · have h12 : ind m k ∧ ind m k' := ⟨h1, h2⟩
        rw [if_pos h1, if_pos h2, if_pos h12, star_mul', star_eChar, Complex.star_def,
          Complex.conj_ofReal, sub_eq_add_neg, eChar_add (φ (m * k)) (-φ (m * k'))]
        ring
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [heq_re]
    have hre_le : (∑ k ∈ I_k, ∑ k' ∈ I_k, (b k : ℂ) * (b k' : ℂ) * X_sum k k').re ≤
        ‖∑ k ∈ I_k, ∑ k' ∈ I_k, (b k : ℂ) * (b k' : ℂ) * X_sum k k'‖ := Complex.re_le_norm _
    refine hre_le.trans ?_
    calc ‖∑ k ∈ I_k, ∑ k' ∈ I_k, (b k : ℂ) * (b k' : ℂ) * X_sum k k'‖
        ≤ ∑ k ∈ I_k, ∑ k' ∈ I_k, ‖(b k : ℂ) * (b k' : ℂ) * X_sum k k'‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
      _ ≤ ∑ k ∈ I_k, ∑ k' ∈ I_k, (4 * (Real.log P) ^ 2) * ‖X_sum k k'‖ := by
          refine Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun k' _ => ?_))
          by_cases hne : (I_m.filter (fun m => ind m k ∧ ind m k')).Nonempty
          · obtain ⟨m₀, hm₀⟩ := hne
            have hm₀_mem := Finset.mem_filter.mp hm₀
            have hm₀_pos : 0 < m₀ := by have := (Finset.mem_Ioc.mp hm₀_mem.1).1; omega
            have hk_le_x : k ≤ ⌊x⌋₊ :=
              le_trans (Nat.le_mul_of_pos_left k hm₀_pos) hm₀_mem.2.1.2
            have hk'_le_x : k' ≤ ⌊x⌋₊ :=
              le_trans (Nat.le_mul_of_pos_left k' hm₀_pos) hm₀_mem.2.2.2
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
            have hbk : |b k| ≤ 2 * Real.log P := (hb_bd k hk_le_x).trans hlog2P_le
            have hbk' : |b k'| ≤ 2 * Real.log P := (hb_bd k' hk'_le_x).trans hlog2P_le
            have hprod : |b k| * |b k'| ≤ 4 * (Real.log P) ^ 2 := by
              nlinarith only [hbk, hbk', abs_nonneg (b k), abs_nonneg (b k')]
            exact mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            simp only [X_sum, hne, Finset.sum_empty, mul_zero, norm_zero, le_rfl]
      _ = 4 * (Real.log P) ^ 2 * ∑ k ∈ I_k, ∑ k' ∈ I_k, ‖X_sum k k'‖ := by
          simp_rw [← Finset.mul_sum]
  -- Step 3: Split `∑_{k, k'}` into diagonal `k = k'` and off-diagonal `k ≠ k'`.
  have hinner_k : ∀ k ∈ I_k, ∑ k' ∈ I_k, ‖X_sum k k'‖ ≤
      2 * M_r + C_II * M_r *
        (16 * N_s * F ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_II + 1) +
          2 * N_s * (4 : ℝ) ^ A_II * (Real.log P) ^ (-A_II)) := by
    intro k hk
    have hsplit : ∑ k' ∈ I_k, ‖X_sum k k'‖ =
        ‖X_sum k k‖ + ∑ k' ∈ I_k.filter (fun k' => k' ≠ k), ‖X_sum k k'‖ := by
      have hpart := (Finset.sum_filter_add_sum_filter_not I_k (fun k' => k' = k)
        (fun k' => ‖X_sum k k'‖)).symm
      rw [hpart, Finset.filter_eq' I_k k, if_pos hk, Finset.sum_singleton]
    rw [hsplit]
    have hdiag : ‖X_sum k k‖ ≤ 2 * M_r := by
      calc ‖X_sum k k‖
          ≤ ∑ _m ∈ I_m.filter (fun m => ind m k ∧ ind m k), (1 : ℝ) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => (norm_eChar _).le))
        _ = ((I_m.filter (fun m => ind m k ∧ ind m k)).card : ℝ) := by simp
        _ ≤ (I_m.card : ℝ) := Nat.cast_le.mpr (Finset.card_filter_le _ _)
        _ ≤ 2 * M_r := hIm_card
    have hoff : ∑ k' ∈ I_k.filter (fun k' => k' ≠ k), ‖X_sum k k'‖ ≤
        C_II * M_r *
          (16 * N_s * F ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_II + 1) +
            2 * N_s * (4 : ℝ) ^ A_II * (Real.log P) ^ (-A_II)) := by
      set D : ℕ := ⌊(1 + δ) * N_s⌋₊
      have hD_le : (D : ℝ) ≤ 2 * N_s :=
        (Nat.floor_le (by positivity)).trans (by nlinarith only [hδ1, hNs_pos])
      have hdist_sum : ∑ k' ∈ I_k.filter (fun k' => k' ≠ k),
          ((natDist k k' : ℝ) ^ (-(1 : ℝ) / 40)) ≤ 8 * N_s ^ ((39 : ℝ) / 40) := by
        have h1 := sum_dist_rpow_neg_le (s := I_k) (D := D) (k := k) (c := (1 : ℝ) / 40)
          (fun n hn => (Finset.mem_Ioc.mp hn).2) (Finset.mem_Ioc.mp hk).2
          (by norm_num) (by norm_num)
        have h1sub : (1 : ℝ) - (1 : ℝ) / 40 = 39 / 40 := by norm_num
        rw [show -(1 : ℝ) / 40 = -((1 : ℝ) / 40) by ring]
        refine h1.trans ?_
        rw [h1sub]
        have hpow_D : (D : ℝ) ^ ((39 : ℝ) / 40) ≤ 2 * N_s ^ ((39 : ℝ) / 40) := by
          calc (D : ℝ) ^ ((39 : ℝ) / 40)
              ≤ (2 * N_s) ^ ((39 : ℝ) / 40) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hD_le (by norm_num)
            _ = (2 : ℝ) ^ ((39 : ℝ) / 40) * N_s ^ ((39 : ℝ) / 40) :=
                Real.mul_rpow zero_le_two hNs_pos.le
            _ ≤ (2 : ℝ) ^ (1 : ℝ) * N_s ^ ((39 : ℝ) / 40) :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) (by positivity)
            _ = 2 * N_s ^ ((39 : ℝ) / 40) := by rw [Real.rpow_one]
        have hcoef : (2 : ℝ) / (39 / 40) ≤ 4 := by norm_num
        calc 2 * (D : ℝ) ^ ((39 : ℝ) / 40) / ((39 : ℝ) / 40)
            = (2 / (39 / 40)) * (D : ℝ) ^ ((39 : ℝ) / 40) := by ring
          _ ≤ 4 * (2 * N_s ^ ((39 : ℝ) / 40)) :=
              mul_le_mul hcoef hpow_D (by positivity) (by norm_num)
          _ = 8 * N_s ^ ((39 : ℝ) / 40) := by ring
      set K_f : ℝ := C_II * M_r * (2 * N_s ^ ((1 : ℝ) / 40) * F ^ (-(1 : ℝ) / 40) *
        (Real.log P) ^ (150 * A_II + 1))
      set K_l : ℝ := C_II * M_r * ((4 : ℝ) ^ A_II * (Real.log P) ^ (-A_II))
      have hterm : ∀ k' ∈ I_k.filter (fun k' => k' ≠ k),
          ‖X_sum k k'‖ ≤ K_f * ((natDist k k' : ℝ) ^ (-(1 : ℝ) / 40)) + K_l := by
        intro k' hk'
        rw [Finset.mem_filter] at hk'
        have hbd := prop1_12_i_type_II_offdiag hProp42 hC_II hA_II hK₁ hP_ge hPx
          hδ0 hδ_eq hδ1 hpow2 hj2 hj_bd hN hM hshift hMr_lo hMr_hi hNs_pos hMN_hi hF_pos
          hk hk'.1 hk'.2.symm
        refine hbd.trans_eq ?_
        simp only [K_f, K_l]; ring
      calc ∑ k' ∈ I_k.filter (fun k' => k' ≠ k), ‖X_sum k k'‖
          ≤ ∑ k' ∈ I_k.filter (fun k' => k' ≠ k),
              (K_f * ((natDist k k' : ℝ) ^ (-(1 : ℝ) / 40)) + K_l) := Finset.sum_le_sum hterm
        _ = K_f * (∑ k' ∈ I_k.filter (fun k' => k' ≠ k), ((natDist k k' : ℝ) ^ (-(1 : ℝ) / 40))) +
              ((I_k.filter (fun k' => k' ≠ k)).card : ℝ) * K_l := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        _ ≤ K_f * (8 * N_s ^ ((39 : ℝ) / 40)) + (2 * N_s) * K_l := by
            refine add_le_add (mul_le_mul_of_nonneg_left hdist_sum (by positivity)) ?_
            have hcf : ((I_k.filter (fun k' => k' ≠ k)).card : ℝ) ≤ 2 * N_s :=
              (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hIk_card
            exact mul_le_mul_of_nonneg_right hcf (by positivity)
        _ = C_II * M_r *
              (16 * N_s * F ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_II + 1) +
                2 * N_s * (4 : ℝ) ^ A_II * (Real.log P) ^ (-A_II)) := by
            have hNs_pow : N_s ^ ((1 : ℝ) / 40) * N_s ^ ((39 : ℝ) / 40) = N_s := by
              rw [← Real.rpow_add hNs_pos]; norm_num
            simp only [K_f, K_l]
            calc C_II * M_r * (2 * N_s ^ ((1 : ℝ) / 40) * F ^ (-(1 : ℝ) / 40) *
                    (Real.log P) ^ (150 * A_II + 1)) * (8 * N_s ^ ((39 : ℝ) / 40)) +
                  2 * N_s * (C_II * M_r * ((4 : ℝ) ^ A_II * (Real.log P) ^ (-A_II)))
                = C_II * M_r * (16 * (N_s ^ ((1 : ℝ) / 40) * N_s ^ ((39 : ℝ) / 40)) *
                    F ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_II + 1) +
                    2 * N_s * (4 : ℝ) ^ A_II * (Real.log P) ^ (-A_II)) := by ring
              _ = _ := by rw [hNs_pow]
    linarith only [hdiag, hoff]
  -- Step 4: Sum over `k ∈ I_k` and multiply by `I_m.card * 4 * (log P)^2`.
  have hdouble : ∑ k ∈ I_k, ∑ k' ∈ I_k, ‖X_sum k k'‖ ≤
      M_r * N_s ^ 2 *
        (4 / P ^ ((1 : ℝ) / 4) +
          32 * C_II * F ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_II + 1) +
          4 * C_II * (4 : ℝ) ^ A_II * (Real.log P) ^ (-A_II)) := by
    have h1 : ∑ k ∈ I_k, ∑ k' ∈ I_k, ‖X_sum k k'‖ ≤
        (I_k.card : ℝ) * (2 * M_r + C_II * M_r *
          (16 * N_s * F ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_II + 1) +
            2 * N_s * (4 : ℝ) ^ A_II * (Real.log P) ^ (-A_II))) := by
      calc _ ≤ ∑ _k ∈ I_k, (2 * M_r + C_II * M_r *
              (16 * N_s * F ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_II + 1) +
                2 * N_s * (4 : ℝ) ^ A_II * (Real.log P) ^ (-A_II))) :=
            Finset.sum_le_sum hinner_k
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hdiag_Ns : 4 * M_r * N_s ≤ M_r * N_s ^ 2 * (4 / P ^ ((1 : ℝ) / 4)) := by
      have hinv : 1 / N_s ≤ 1 / P ^ ((1 : ℝ) / 4) :=
        one_div_le_one_div_of_le (by positivity) hNs_lo
      calc 4 * M_r * N_s = M_r * N_s ^ 2 * (4 * (1 / N_s)) := by field_simp [hNs_pos.ne']
        _ ≤ M_r * N_s ^ 2 * (4 * (1 / P ^ ((1 : ℝ) / 4))) := by gcongr
        _ = M_r * N_s ^ 2 * (4 / P ^ ((1 : ℝ) / 4)) := by ring
    refine h1.trans ?_
    calc (I_k.card : ℝ) * (2 * M_r + C_II * M_r *
            (16 * N_s * F ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_II + 1) +
              2 * N_s * (4 : ℝ) ^ A_II * (Real.log P) ^ (-A_II)))
        ≤ (2 * N_s) * (2 * M_r + C_II * M_r *
            (16 * N_s * F ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_II + 1) +
              2 * N_s * (4 : ℝ) ^ A_II * (Real.log P) ^ (-A_II))) :=
          mul_le_mul_of_nonneg_right hIk_card (by positivity)
      _ = 4 * M_r * N_s + M_r * N_s ^ 2 *
            (32 * C_II * F ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_II + 1) +
              4 * C_II * (4 : ℝ) ^ A_II * (Real.log P) ^ (-A_II)) := by ring
      _ ≤ M_r * N_s ^ 2 * (4 / P ^ ((1 : ℝ) / 4)) + M_r * N_s ^ 2 *
            (32 * C_II * F ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_II + 1) +
              4 * C_II * (4 : ℝ) ^ A_II * (Real.log P) ^ (-A_II)) := by linarith only [hdiag_Ns]
      _ = _ := by ring
  have hMN_sq : M_r ^ 2 * N_s ^ 2 ≤ 4 * P ^ 2 := by
    have h1 : M_r * N_s ≤ 2 * P := hMN_hi.trans (by nlinarith only [hδ1, hP_pos])
    have h2 : (M_r * N_s) ^ 2 ≤ (2 * P) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    linarith only [h2, show (M_r * N_s) ^ 2 = M_r ^ 2 * N_s ^ 2 by ring,
      show (2 * P) ^ 2 = 4 * P ^ 2 by ring]
  set Q : ℝ := 4 / P ^ ((1 : ℝ) / 4) +
    32 * C_II * F ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_II + 1) +
    4 * C_II * (4 : ℝ) ^ A_II * (Real.log P) ^ (-A_II)
  have hQ_nn : 0 ≤ Q := by positivity
  calc ‖∑ m ∈ I_m, (a m : ℂ) *
          ∑ k ∈ I_k.filter (fun k => k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊),
            (b k : ℂ) * eChar (φ (m * k))‖ ^ 2
      ≤ (I_m.card : ℝ) * ∑ m ∈ I_m, ‖∑ k ∈ I_k, g m k‖ ^ 2 := hCS
    _ ≤ (2 * M_r) * (4 * (Real.log P) ^ 2 * (M_r * N_s ^ 2 * Q)) := by
        refine mul_le_mul hIm_card
          (hexpand.trans (mul_le_mul_of_nonneg_left hdouble (by positivity)))
          (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
    _ = 8 * (M_r ^ 2 * N_s ^ 2) * (Real.log P) ^ 2 * Q := by ring
    _ ≤ 8 * (4 * P ^ 2) * (Real.log P) ^ 2 * Q := by gcongr
    _ = 32 * P ^ 2 * (Real.log P) ^ 2 * Q := by ring

/-- Full Type II estimate over `Ioc ⌊P⌋₊ ⌊x⌋₊` via shorter-than-dyadic partition. -/
private lemma prop1_12_i_type_II
    {C_II ε' A_sub K₁ P x N M : ℝ} {j y : ℕ}
    (hProp42 : ∀ (X a b N' M' : ℝ) (j : ℕ),
      2 ≤ X → X ≤ a → a ≤ b → b ≤ X + X / (Real.log X) ^ (100 : ℕ) →
      2 ≤ j → (j : ℝ) ≤ 4 * Real.sqrt (Real.log X) →
      |N'| ≤ K₁ * Real.exp (Real.log X ^ ((3 : ℝ) / 2 - ε' / 2)) →
      |M'| ≤ K₁ * Real.exp (Real.log X ^ ((3 : ℝ) / 2 - ε' / 2)) →
      ‖∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, eChar (N' / (n : ℝ) + M' / (n : ℝ) ^ j)‖ ≤
        C_II * X * ((1 + (|N'| / X + |M'| / X ^ j)) ^ (-(1 : ℝ) / 40) *
          (Real.log X) ^ (150 * (2 * A_sub + 406) + 1) +
          (Real.log X) ^ (-(2 * A_sub + 406))))
    (hC_II : 0 < C_II) (hA_sub : 1 ≤ A_sub) (hK₁ : 0 < K₁)
    (hP_ge : 4096 ≤ P) (hPx : P ≤ x) (hx_short : x ≤ P + P / (Real.log P) ^ (100 : ℕ))
    (hx2P : x ≤ 2 * P)
    (hpow2 : (1 + ((Real.log P) ^ (100 : ℕ))⁻¹) ^ (2 * j) ≤ 2)
    (hP_diag : (Real.log P) ^ (2 * A_sub + 406) ≤ P ^ ((1 : ℝ) / 4))
    (hj2 : 2 ≤ j) (hj_bd : (j : ℝ) ≤ 2 * Real.sqrt (Real.log P))
    (hN : |N| ≤ K₁ * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')))
    (hM : |M| ≤ K₁ * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')))
    (hshift : ∀ X : ℝ, P ^ ((1 : ℝ) / 4) ≤ X →
      (Real.log P) ^ ((3 : ℝ) / 2 - ε') ≤ (Real.log X) ^ ((3 : ℝ) / 2 - ε' / 2))
    (hy_eq : y = ⌊P ^ ((1 : ℝ) / 3)⌋₊)
    (hF_large : (Real.log P) ^ (12100 * A_sub + 2500000) < |N| / P + |M| / P ^ j) :
    ‖∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊x⌋₊,
        (((moebiusGt y * (vonMangoldtGt y * (ζ : ArithmeticFunction ℝ))) n : ℝ) : ℂ) *
          eChar (N / (n : ℝ) + M / (n : ℝ) ^ j)‖ ≤
      250 * (4 + (36 * (4 : ℝ) ^ (2 * A_sub + 406) * C_II) + 1) * P / (Real.log P) ^ A_sub := by
  set A_II : ℝ := 2 * A_sub + 406
  set F : ℝ := |N| / P + |M| / P ^ j
  set δ : ℝ := ((Real.log P) ^ (100 : ℕ))⁻¹
  have hP_pos : 0 < P := by linarith
  have hlogP_ge2 : 2 ≤ Real.log P := two_le_log_of_ge_4096 (by linarith)
  have hlogP_pos : 0 < Real.log P := by linarith
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hF_pos : 0 < F := lt_trans (by positivity) hF_large
  -- Show `y ≥ P^(1/4)` (hence `y ≥ 1`).
  have hy_ge_P14 : P ^ ((1 : ℝ) / 4) ≤ (y : ℝ) := by
    have hP13 : (16 : ℝ) ≤ P ^ ((1 : ℝ) / 3) := by
      have h1 : (16 : ℝ) ^ (3 : ℝ) ≤ P := by norm_num; linarith
      calc (16 : ℝ) = ((16 : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ P ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have hP112 : (2 : ℝ) ≤ P ^ ((1 : ℝ) / 12) := by
      have h1 : (2 : ℝ) ^ (12 : ℝ) ≤ P := by norm_num; linarith
      calc (2 : ℝ) = ((2 : ℝ) ^ (12 : ℝ)) ^ ((1 : ℝ) / 12) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ P ^ ((1 : ℝ) / 12) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have hratio : 2 * P ^ ((1 : ℝ) / 4) ≤ P ^ ((1 : ℝ) / 3) := by
      calc 2 * P ^ ((1 : ℝ) / 4) ≤ P ^ ((1 : ℝ) / 12) * P ^ ((1 : ℝ) / 4) := by gcongr
        _ = P ^ ((1 : ℝ) / 12 + (1 : ℝ) / 4) := (Real.rpow_add hP_pos _ _).symm
        _ = P ^ ((1 : ℝ) / 3) := by norm_num
    have hlt : P ^ ((1 : ℝ) / 3) - 1 < (y : ℝ) := by
      rw [hy_eq]; linarith [Nat.lt_floor_add_one (P ^ ((1 : ℝ) / 3))]
    have hP14_ge2 : (2 : ℝ) ≤ P ^ ((1 : ℝ) / 4) := by
      have h1 : (2 : ℝ) ^ (4 : ℝ) ≤ P := by norm_num; linarith only [hP_ge]
      calc (2 : ℝ) = ((2 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ P ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    linarith only [hratio, hlt, hP14_ge2]
  have hy1 : 1 ≤ y := by
    have : (1 : ℝ) ≤ (y : ℝ) :=
      (Real.one_le_rpow (by linarith) (by norm_num)).trans hy_ge_P14
    exact_mod_cast this
  -- Rewrite via `sum_Ioc_type_ii`.
  let a : ArithmeticFunction ℝ := moebiusGt y
  let b : ArithmeticFunction ℝ := vonMangoldtGt y * (ζ : ArithmeticFunction ℝ)
  let φ : ℕ → ℝ := fun n => N / (n : ℝ) + M / (n : ℝ) ^ j
  rw [sum_Ioc_type_ii hP_pos.le hPx a b (fun n => eChar (φ n))
    (fun m hm => moebiusGt_eq_zero_of_le hm)
    (fun k hk => vonMangoldtGt_mul_zeta_eq_zero_of_le hk)]
  -- Set up shorter-than-dyadic grid `u r = y * (1 + δ) ^ r` for `0 ≤ r ≤ R`.
  set R : ℕ := ⌈2 * Real.log (2 * P + 1) / δ⌉₊ + 1
  let u : ℕ → ℝ := fun r => (y : ℝ) * (1 + δ) ^ r
  have hu0 : ⌊u 0⌋₊ = y := by simp [u]
  have huR : 2 * P ≤ u R := shorter_than_dyadic_cover hy1 (by linarith) hδ0 hδ1
  have hx_le_uR : ⌊x⌋₊ ≤ ⌊u R⌋₊ := Nat.floor_mono (hx2P.trans huR)
  have hu_mono : ∀ r < R, 0 ≤ u r ∧ u r ≤ u (r + 1) := by
    intro r _
    refine ⟨by positivity, ?_⟩
    simp only [u, pow_succ]
    have h1 : (y : ℝ) * (1 + δ) ^ r * 1 ≤ (y : ℝ) * (1 + δ) ^ r * (1 + δ) :=
      mul_le_mul_of_nonneg_left (by linarith only [hδ0]) (by positivity)
    linarith only [h1, show (y : ℝ) * ((1 + δ) ^ r * (1 + δ)) =
      (y : ℝ) * (1 + δ) ^ r * (1 + δ) by ring]
  -- Extend outer `m` and inner `k` upper bounds from `⌊x⌋₊` to `⌊u R⌋₊` without changing the sum.
  have houter_ext :
      ∑ m ∈ Finset.Ioc y ⌊x⌋₊, (a m : ℂ) *
        ∑ k ∈ (Finset.Ioc y ⌊x⌋₊).filter
          (fun k => k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊), (b k : ℂ) * eChar (φ (m * k)) =
      ∑ m ∈ Finset.Ioc ⌊u 0⌋₊ ⌊u R⌋₊, (a m : ℂ) *
        ∑ k ∈ (Finset.Ioc ⌊u 0⌋₊ ⌊u R⌋₊).filter
          (fun k => k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊),
            (b k : ℂ) * eChar (φ (m * k)) := by
    rw [hu0]
    have hinner_eq : ∀ m ∈ Finset.Ioc y ⌊x⌋₊,
        (Finset.Ioc y ⌊x⌋₊).filter (fun k => k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊) =
        (Finset.Ioc y ⌊u R⌋₊).filter (fun k => k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊) := by
      intro m hm
      have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
      ext k
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2.trans hx_le_uR⟩, h3⟩
      · rintro ⟨⟨h1, _⟩, h3⟩
        have hkx : k ≤ ⌊x⌋₊ :=
          le_trans (Nat.le_mul_of_pos_left k hm_pos)
            ((mul_le_floor_iff_le_floor_div (by linarith) hm_pos).mpr h3.2)
        exact ⟨⟨h1, hkx⟩, h3⟩
    have hsub : Finset.Ioc y ⌊x⌋₊ ⊆ Finset.Ioc y ⌊u R⌋₊ := Finset.Ioc_subset_Ioc_right hx_le_uR
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl (fun m hm => ?_); rw [hinner_eq m hm]
    · intro m hm hm_not
      rw [Finset.mem_Ioc] at hm hm_not
      have hm_gt : ⌊x⌋₊ < m := by omega
      have hxm_lt1 : x / (m : ℝ) < 1 := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        rw [div_lt_one hm_pos]
        exact (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hm_gt)
      have hfl0 : ⌊x / (m : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr hxm_lt1
      have hemp : (Finset.Ioc y ⌊u R⌋₊).filter
          (fun k => k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊) = ∅ := by
        rw [hfl0, Finset.Ioc_eq_empty_of_le (Nat.zero_le _)]; simp
      rw [hemp, Finset.sum_empty, mul_zero]
  rw [houter_ext]
  -- Partition `m` and `k` into `R × R` shorter-than-dyadic blocks.
  have hpart_all :
      ∑ m ∈ Finset.Ioc ⌊u 0⌋₊ ⌊u R⌋₊, (a m : ℂ) *
        ∑ k ∈ (Finset.Ioc ⌊u 0⌋₊ ⌊u R⌋₊).filter
          (fun k => k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊), (b k : ℂ) * eChar (φ (m * k)) =
      ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R,
        ∑ m ∈ Finset.Ioc ⌊u r⌋₊ ⌊(1 + δ) * u r⌋₊, (a m : ℂ) *
          ∑ k ∈ (Finset.Ioc ⌊u s⌋₊ ⌊(1 + δ) * u s⌋₊).filter
            (fun k => k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊),
              (b k : ℂ) * eChar (φ (m * k)) := by
    rw [sum_Ioc_partition_mono u R hu_mono]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    have hinner_part : ∀ m, (a m : ℂ) *
        ∑ k ∈ (Finset.Ioc ⌊u 0⌋₊ ⌊u R⌋₊).filter
          (fun k => k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊), (b k : ℂ) * eChar (φ (m * k)) =
        ∑ s ∈ Finset.range R, (a m : ℂ) *
          ∑ k ∈ (Finset.Ioc ⌊u s⌋₊ ⌊u (s + 1)⌋₊).filter
            (fun k => k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊),
              (b k : ℂ) * eChar (φ (m * k)) := by
      intro m
      rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_filter, sum_Ioc_partition_mono u R hu_mono]
      refine Finset.sum_congr rfl (fun s _ => (Finset.sum_filter _ _).symm)
    simp_rw [hinner_part]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    have hu_step : ∀ t, u (t + 1) = (1 + δ) * u t := fun t => by simp only [u, pow_succ]; ring
    rw [hu_step r, hu_step s]
  rw [hpart_all]
  -- Bound `R ≤ 5 * (Real.log P)^101`.
  have hR_le : (R : ℝ) ≤ 5 * (Real.log P) ^ (101 : ℕ) := by
    have hlog_2P1 : Real.log (2 * P + 1) ≤ 2 * Real.log P := by
      have h1 : 2 * P + 1 ≤ P ^ (2 : ℕ) := by nlinarith only [hP_ge]
      calc Real.log (2 * P + 1) ≤ Real.log (P ^ (2 : ℕ)) := Real.log_le_log (by linarith) h1
        _ = 2 * Real.log P := by rw [Real.log_pow]; norm_num
    have hceil : (⌈2 * Real.log (2 * P + 1) / δ⌉₊ : ℝ) ≤ 4 * (Real.log P) ^ (101 : ℕ) + 1 := by
      have hnn : 0 ≤ 2 * Real.log (2 * P + 1) / δ :=
        div_nonneg (mul_nonneg zero_le_two (Real.log_nonneg (by linarith only [hP_ge]))) hδ0.le
      have h1 : (⌈2 * Real.log (2 * P + 1) / δ⌉₊ : ℝ) < 2 * Real.log (2 * P + 1) / δ + 1 :=
        Nat.ceil_lt_add_one hnn
      have h2 : 2 * Real.log (2 * P + 1) / δ ≤ 4 * (Real.log P) ^ (101 : ℕ) := by
        simp only [δ]
        rw [div_inv_eq_mul]
        calc 2 * Real.log (2 * P + 1) * (Real.log P) ^ (100 : ℕ)
            ≤ 2 * (2 * Real.log P) * (Real.log P) ^ (100 : ℕ) := by gcongr
          _ = 4 * (Real.log P) ^ (101 : ℕ) := by ring
      linarith only [h1, h2]
    have h101 : (2 : ℝ) ≤ (Real.log P) ^ (101 : ℕ) := by
      calc (2 : ℝ) ≤ Real.log P := hlogP_ge2
        _ = (Real.log P) ^ (1 : ℕ) := (pow_one _).symm
        _ ≤ (Real.log P) ^ (101 : ℕ) := pow_le_pow_right₀ (by linarith) (by norm_num)
    simp only [R, Nat.cast_add, Nat.cast_one]
    linarith only [hceil, h101]
  -- Bound each single block `(r, s)`.
  set B_const : ℝ := 4 + 36 * (4 : ℝ) ^ A_II * C_II + 1
  have hB_ge1 : 1 ≤ B_const := by
    have hnn : 0 ≤ 4 + 36 * (4 : ℝ) ^ A_II * C_II := by positivity
    simp only [B_const]; linarith only [hnn]
  have hblk_bd : ∀ r ∈ Finset.range R, ∀ s ∈ Finset.range R,
      ‖∑ m ∈ Finset.Ioc ⌊u r⌋₊ ⌊(1 + δ) * u r⌋₊, (a m : ℂ) *
          ∑ k ∈ (Finset.Ioc ⌊u s⌋₊ ⌊(1 + δ) * u s⌋₊).filter
            (fun k => k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊),
              (b k : ℂ) * eChar (φ (m * k))‖ ≤
        10 * B_const * P / (Real.log P) ^ (A_sub + 202) := by
    intro r _ s _
    have hur_lo : P ^ ((1 : ℝ) / 4) ≤ u r := by
      calc P ^ ((1 : ℝ) / 4) ≤ (y : ℝ) := hy_ge_P14
        _ ≤ (y : ℝ) * (1 + δ) ^ r := le_mul_of_one_le_right (Nat.cast_nonneg _)
            (one_le_pow₀ (by linarith))
    have hus_lo : P ^ ((1 : ℝ) / 4) ≤ u s := by
      calc P ^ ((1 : ℝ) / 4) ≤ (y : ℝ) := hy_ge_P14
        _ ≤ (y : ℝ) * (1 + δ) ^ s := le_mul_of_one_le_right (Nat.cast_nonneg _)
            (one_le_pow₀ (by linarith))
    have hsq := prop1_12_i_type_II_block hProp42 hC_II (by simp only [A_II]; linarith) hK₁
      hP_ge hPx hx_short hx2P hδ0 rfl hδ1 hpow2 hj2 hj_bd hN hM hshift hur_lo hus_lo hF_pos
      a b (fun m => abs_moebiusGt_le_one y m)
      (fun k hk => by
        refine (abs_vonMangoldtGt_mul_zeta_le_log y k).trans ?_
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · simp only [Nat.cast_zero, Real.log_zero]; exact Real.log_nonneg (by linarith)
        · exact Real.log_le_log (by exact_mod_cast hk_pos)
            ((Nat.cast_le.mpr hk).trans ((Nat.floor_le (by linarith)).trans hx2P)))
    -- Bound the three terms inside `Q` by `B_const * (Real.log P)^(-A_II)`.
    have hterm1 : 4 / P ^ ((1 : ℝ) / 4) ≤ 4 * (Real.log P) ^ (-A_II) := by
      rw [Real.rpow_neg hlogP_pos.le, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hlogP_pos _) hP_diag
    have hterm2 : 32 * C_II * F ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_II + 1) ≤
        32 * C_II * (Real.log P) ^ (-A_II) := by
      have hF_rpow : F ^ (-(1 : ℝ) / 40) ≤
          (Real.log P) ^ (-(12100 * A_sub + 2500000) / 40) := by
        calc F ^ (-(1 : ℝ) / 40)
            ≤ ((Real.log P) ^ (12100 * A_sub + 2500000)) ^ (-(1 : ℝ) / 40) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hF_large.le (by norm_num)
          _ = (Real.log P) ^ (-(12100 * A_sub + 2500000) / 40) := by
              rw [← Real.rpow_mul hlogP_pos.le]; congr 1; ring
      have hprod : F ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_II + 1) ≤
          (Real.log P) ^ (-A_II) := by
        calc F ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_II + 1)
            ≤ (Real.log P) ^ (-(12100 * A_sub + 2500000) / 40) *
                (Real.log P) ^ (150 * A_II + 1) :=
              mul_le_mul_of_nonneg_right hF_rpow (by positivity)
          _ = (Real.log P) ^ (-(12100 * A_sub + 2500000) / 40 + (150 * A_II + 1)) :=
              (Real.rpow_add hlogP_pos _ _).symm
          _ ≤ (Real.log P) ^ (-A_II) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by simp only [A_II]; linarith)
      calc 32 * C_II * F ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_II + 1)
          = 32 * C_II * (F ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_II + 1)) := by ring
        _ ≤ 32 * C_II * (Real.log P) ^ (-A_II) := mul_le_mul_of_nonneg_left hprod (by positivity)
    have h4pow_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ A_II :=
      Real.one_le_rpow (by norm_num) (by simp only [A_II]; linarith)
    have hQ_le : 4 / P ^ ((1 : ℝ) / 4) +
        32 * C_II * F ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_II + 1) +
        4 * C_II * (4 : ℝ) ^ A_II * (Real.log P) ^ (-A_II) ≤
        B_const * (Real.log P) ^ (-A_II) := by
      have h32 : 32 * C_II ≤ 32 * (4 : ℝ) ^ A_II * C_II := by
        nlinarith only [h4pow_ge1, hC_II]
      have hpos_lp : 0 ≤ (Real.log P) ^ (-A_II) := by positivity
      have hcomb : 4 * (Real.log P) ^ (-A_II) + 32 * C_II * (Real.log P) ^ (-A_II) +
          4 * C_II * (4 : ℝ) ^ A_II * (Real.log P) ^ (-A_II) ≤
          B_const * (Real.log P) ^ (-A_II) := by
        have hcoef : 4 + 32 * C_II + 4 * C_II * (4 : ℝ) ^ A_II ≤ B_const := by
          simp only [B_const]; linarith
        calc _ = (4 + 32 * C_II + 4 * C_II * (4 : ℝ) ^ A_II) * (Real.log P) ^ (-A_II) := by ring
          _ ≤ B_const * (Real.log P) ^ (-A_II) := mul_le_mul_of_nonneg_right hcoef hpos_lp
      linarith only [hterm1, hterm2, hcomb]
    have hsq_le : ‖∑ m ∈ Finset.Ioc ⌊u r⌋₊ ⌊(1 + δ) * u r⌋₊, (a m : ℂ) *
          ∑ k ∈ (Finset.Ioc ⌊u s⌋₊ ⌊(1 + δ) * u s⌋₊).filter
            (fun k => k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊),
              (b k : ℂ) * eChar (φ (m * k))‖ ^ 2 ≤
        (10 * B_const * P / (Real.log P) ^ (A_sub + 202)) ^ 2 := by
      have hlog_comb : (Real.log P) ^ 2 * (Real.log P) ^ (-A_II) =
          1 / ((Real.log P) ^ (A_sub + 202)) ^ 2 := by
        rw [show (Real.log P) ^ (2 : ℕ) = (Real.log P) ^ (2 : ℝ) by norm_cast,
          ← Real.rpow_add hlogP_pos,
          show ((Real.log P) ^ (A_sub + 202)) ^ (2 : ℕ) =
            (Real.log P) ^ (2 * (A_sub + 202)) by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hlogP_pos.le]; congr 1; norm_num; ring,
          one_div, ← Real.rpow_neg hlogP_pos.le]
        congr 1; simp only [A_II]; ring
      refine hsq.trans ?_
      calc 32 * P ^ 2 * (Real.log P) ^ 2 *
            (4 / P ^ ((1 : ℝ) / 4) +
              32 * C_II * F ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_II + 1) +
              4 * C_II * (4 : ℝ) ^ A_II * (Real.log P) ^ (-A_II))
          ≤ 32 * P ^ 2 * (Real.log P) ^ 2 * (B_const * (Real.log P) ^ (-A_II)) :=
            mul_le_mul_of_nonneg_left hQ_le (by positivity)
        _ = 32 * B_const * P ^ 2 * ((Real.log P) ^ 2 * (Real.log P) ^ (-A_II)) := by ring
        _ = 32 * B_const * P ^ 2 / ((Real.log P) ^ (A_sub + 202)) ^ 2 := by
            rw [hlog_comb]; ring
        _ ≤ 100 * B_const ^ 2 * P ^ 2 / ((Real.log P) ^ (A_sub + 202)) ^ 2 := by
            have h32B : 32 * B_const ≤ 100 * B_const ^ 2 := by nlinarith only [hB_ge1]
            gcongr
        _ = (10 * B_const * P / (Real.log P) ^ (A_sub + 202)) ^ 2 := by ring
    have hRHS_nn : 0 ≤ 10 * B_const * P / (Real.log P) ^ (A_sub + 202) := by positivity
    have hnorm_nn : 0 ≤ ‖∑ m ∈ Finset.Ioc ⌊u r⌋₊ ⌊(1 + δ) * u r⌋₊, (a m : ℂ) *
      ∑ k ∈ (Finset.Ioc ⌊u s⌋₊ ⌊(1 + δ) * u s⌋₊).filter
        (fun k => k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊),
          (b k : ℂ) * eChar (φ (m * k))‖ := norm_nonneg _
    nlinarith only [hsq_le, hRHS_nn, hnorm_nn]
  -- Sum over `(r, s) ∈ range R × range R`.
  calc ‖∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R,
          ∑ m ∈ Finset.Ioc ⌊u r⌋₊ ⌊(1 + δ) * u r⌋₊, (a m : ℂ) *
            ∑ k ∈ (Finset.Ioc ⌊u s⌋₊ ⌊(1 + δ) * u s⌋₊).filter
              (fun k => k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊),
                (b k : ℂ) * eChar (φ (m * k))‖
      ≤ ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R,
          ‖∑ m ∈ Finset.Ioc ⌊u r⌋₊ ⌊(1 + δ) * u r⌋₊, (a m : ℂ) *
            ∑ k ∈ (Finset.Ioc ⌊u s⌋₊ ⌊(1 + δ) * u s⌋₊).filter
              (fun k => k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊),
                (b k : ℂ) * eChar (φ (m * k))‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ ≤ ∑ _r ∈ Finset.range R, ∑ _s ∈ Finset.range R,
          (10 * B_const * P / (Real.log P) ^ (A_sub + 202)) :=
        Finset.sum_le_sum (fun r hr => Finset.sum_le_sum (fun s hs => hblk_bd r hr s hs))
    _ = ((R : ℝ) ^ 2) * (10 * B_const * P / (Real.log P) ^ (A_sub + 202)) := by
        simp [sq]; ring
    _ ≤ (5 * (Real.log P) ^ (101 : ℕ)) ^ 2 *
          (10 * B_const * P / (Real.log P) ^ (A_sub + 202)) := by
        gcongr
    _ = 250 * B_const * P / (Real.log P) ^ A_sub := by
        have hpow_202 : (Real.log P) ^ (202 : ℕ) = (Real.log P) ^ (202 : ℝ) := by norm_cast
        have hsplit : (Real.log P) ^ (A_sub + 202) =
            (Real.log P) ^ A_sub * (Real.log P) ^ (202 : ℝ) := Real.rpow_add hlogP_pos _ _
        have h202_ne : (Real.log P) ^ (202 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlogP_pos _).ne'
        rw [hsplit, show (5 * (Real.log P) ^ (101 : ℕ)) ^ 2 = 25 * (Real.log P) ^ (202 : ℕ) by ring,
          hpow_202]
        field_simp [h202_ne]
        ring

/-! ## Part 5: Large-`F` Regime and Short-Interval Equidistribution -/

private lemma prop1_12_i_large_F
    {C_I C_II ε' A_sub K₁ P x N M : ℝ} {j : ℕ}
    (hProp42_I : ∀ (X a b N' M' : ℝ) (j : ℕ),
      2 ≤ X → X ≤ a → a ≤ b → b ≤ X + X / (Real.log X) ^ (100 : ℕ) →
      2 ≤ j → (j : ℝ) ≤ 4 * Real.sqrt (Real.log X) →
      |N'| ≤ K₁ * Real.exp (Real.log X ^ ((3 : ℝ) / 2 - ε' / 2)) →
      |M'| ≤ K₁ * Real.exp (Real.log X ^ ((3 : ℝ) / 2 - ε' / 2)) →
      ‖∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, eChar (N' / (n : ℝ) + M' / (n : ℝ) ^ j)‖ ≤
        C_I * X * ((1 + (|N'| / X + |M'| / X ^ j)) ^ (-(1 : ℝ) / 40) *
          (Real.log X) ^ (150 * (A_sub + 3) + 1) + (Real.log X) ^ (-(A_sub + 3))))
    (hProp42_II : ∀ (X a b N' M' : ℝ) (j : ℕ),
      2 ≤ X → X ≤ a → a ≤ b → b ≤ X + X / (Real.log X) ^ (100 : ℕ) →
      2 ≤ j → (j : ℝ) ≤ 4 * Real.sqrt (Real.log X) →
      |N'| ≤ K₁ * Real.exp (Real.log X ^ ((3 : ℝ) / 2 - ε' / 2)) →
      |M'| ≤ K₁ * Real.exp (Real.log X ^ ((3 : ℝ) / 2 - ε' / 2)) →
      ‖∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, eChar (N' / (n : ℝ) + M' / (n : ℝ) ^ j)‖ ≤
        C_II * X * ((1 + (|N'| / X + |M'| / X ^ j)) ^ (-(1 : ℝ) / 40) *
          (Real.log X) ^ (150 * (2 * A_sub + 406) + 1) +
          (Real.log X) ^ (-(2 * A_sub + 406))))
    (hC_I : 0 < C_I) (hC_II : 0 < C_II) (hA_sub : 1 ≤ A_sub) (hK₁ : 0 < K₁)
    (hP_ge : 4096 ≤ P) (hPx : P ≤ x) (hx_short : x ≤ P + P / (Real.log P) ^ (100 : ℕ))
    (hx2P : x ≤ 2 * P)
    (hpow2 : (1 + ((Real.log P) ^ (100 : ℕ))⁻¹) ^ (2 * j) ≤ 2)
    (hP_diag : (Real.log P) ^ (2 * A_sub + 406) ≤ P ^ ((1 : ℝ) / 4))
    (hj2 : 2 ≤ j) (hj_bd : (j : ℝ) ≤ 2 * Real.sqrt (Real.log P))
    (hN : |N| ≤ K₁ * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')))
    (hM : |M| ≤ K₁ * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')))
    (hshift : ∀ X : ℝ, P ^ ((1 : ℝ) / 4) ≤ X →
      (Real.log P) ^ ((3 : ℝ) / 2 - ε') ≤ (Real.log X) ^ ((3 : ℝ) / 2 - ε' / 2))
    (hF_large : (Real.log P) ^ (12100 * A_sub + 2500000) < |N| / P + |M| / P ^ j) :
    ‖(∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊x⌋₊, (Λ n : ℂ) * eChar (N / (n : ℝ) + M / (n : ℝ) ^ j)) -
        ∫ t in P..x, eChar (N / t + M / t ^ j)‖ ≤
      (40 + 12 * C_I * (1 + (4 : ℝ) ^ (A_sub + 3)) +
        250 * (4 + 36 * (4 : ℝ) ^ (2 * A_sub + 406) * C_II + 1)) * P / (Real.log P) ^ A_sub := by
  set F : ℝ := |N| / P + |M| / P ^ j
  set A_I : ℝ := A_sub + 3
  have hP_pos : 0 < P := by linarith
  have hlogP_ge2 : 2 ≤ Real.log P := two_le_log_of_ge_4096 (by linarith)
  have hlogP_pos : 0 < Real.log P := by linarith
  have hF_ge1 : 1 ≤ F :=
    (Real.one_le_rpow (by linarith) (by positivity)).trans hF_large.le
  -- Part A: Oscillatory integral bound (`40 * P / √F ≤ 40 * P / (log P)^A_sub`).
  have hint_bd : ‖∫ t in P..x, eChar (N / t + M / t ^ j)‖ ≤ 40 * P / (Real.log P) ^ A_sub := by
    have hpow_half : (1 : ℝ) / 2 ≤ (P / x) ^ (j - 1) := by
      have hx_pos : 0 < x := by linarith
      have hx_le : x / P ≤ 1 + ((Real.log P) ^ (100 : ℕ))⁻¹ := by
        rw [div_le_iff₀ hP_pos]
        linarith [show (1 + ((Real.log P) ^ (100 : ℕ))⁻¹) * P =
          P + P / (Real.log P) ^ (100 : ℕ) by ring]
      have hxp : (x / P) ^ (j - 1) ≤ 2 := by
        calc (x / P) ^ (j - 1)
            ≤ (1 + ((Real.log P) ^ (100 : ℕ))⁻¹) ^ (j - 1) :=
              pow_le_pow_left₀ (by positivity) hx_le _
          _ ≤ (1 + ((Real.log P) ^ (100 : ℕ))⁻¹) ^ (2 * j) :=
              pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (by omega)
          _ ≤ 2 := hpow2
      have hinv : (P / x) ^ (j - 1) = ((x / P) ^ (j - 1))⁻¹ := by
        rw [← inv_pow, inv_div]
      rw [hinv, one_div]
      exact inv_anti₀ (by positivity) hxp
    have hosc := norm_integral_eChar_phase_le hP_pos le_rfl hPx hx2P hj2 hpow_half hF_ge1
    have hsqrt_ge : (Real.log P) ^ A_sub ≤ Real.sqrt F := by
      rw [Real.le_sqrt (by positivity) (by linarith)]
      have hsq : (Real.log P) ^ A_sub * (Real.log P) ^ A_sub = (Real.log P) ^ (2 * A_sub) := by
        rw [← Real.rpow_add hlogP_pos]; congr 1; ring
      rw [sq, hsq]
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans hF_large.le
    exact hosc.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_ge)
  -- Part B: Vaughan's identity with `y = z = ⌊P^(1/3)⌋₊`.
  set y : ℕ := ⌊P ^ ((1 : ℝ) / 3)⌋₊
  have hy_le_P13 : (y : ℝ) ≤ P ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
  have hy2_le_P23 : ((y * y : ℕ) : ℝ) ≤ P ^ ((2 : ℝ) / 3) := by
    rw [Nat.cast_mul]
    calc (y : ℝ) * (y : ℝ) ≤ P ^ ((1 : ℝ) / 3) * P ^ ((1 : ℝ) / 3) :=
          mul_le_mul hy_le_P13 hy_le_P13 (Nat.cast_nonneg _) (by positivity)
      _ = P ^ ((2 : ℝ) / 3) := by rw [← Real.rpow_add hP_pos]; norm_num
  have hy_le_P23 : (y : ℝ) ≤ P ^ ((2 : ℝ) / 3) :=
    hy_le_P13.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  let φ : ℕ → ℝ := fun n => N / (n : ℝ) + M / (n : ℝ) ^ j
  have hvaughan : ∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊x⌋₊, (Λ n : ℂ) * eChar (φ n) =
      (∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊x⌋₊,
          (((moebiusLe y * ArithmeticFunction.log) n : ℝ) : ℂ) * eChar (φ n)) -
      (∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊x⌋₊,
          ((((moebiusLe y * vonMangoldtLe y) * (ζ : ArithmeticFunction ℝ)) n : ℝ) : ℂ) *
            eChar (φ n)) +
      (∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊x⌋₊,
          (((moebiusGt y * (vonMangoldtGt y * (ζ : ArithmeticFunction ℝ))) n : ℝ) : ℂ) *
            eChar (φ n)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn_gt_y : y < n := by
      have h1 : (y : ℝ) < P := by
        calc (y : ℝ) ≤ P ^ ((1 : ℝ) / 3) := hy_le_P13
          _ < P ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
          _ = P := Real.rpow_one P
      have h2 : P < (n : ℝ) := (Nat.lt_floor_add_one P).trans_le
        (by exact_mod_cast (Finset.mem_Ioc.mp hn).1)
      exact_mod_cast h1.trans h2
    rw [vaughan_identity_apply (y := y) (z := y) hn_gt_y]
    push_cast; ring
  -- Absorb `(log P)^2 * ((1 + F)^(-1/40) * (log P)^(150 * A_I + 1) + 4^A_I * (log P)^(-A_I))`.
  have hlog2P_le : Real.log (2 * P) ≤ 2 * Real.log P := by
    rw [Real.log_mul two_ne_zero hP_pos.ne']
    have hlog2 : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      simpa [Real.log_exp] using Real.log_le_log two_pos this
    linarith
  have hTypeI_factor : (Real.log P) ^ 2 *
      ((1 + F) ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_I + 1) +
        (4 : ℝ) ^ A_I * (Real.log P) ^ (-A_I)) ≤
      (1 + (4 : ℝ) ^ A_I) / (Real.log P) ^ A_sub := by
    have h1F : (1 + F) ^ (-(1 : ℝ) / 40) ≤ (Real.log P) ^ (-(12100 * A_sub + 2500000) / 40) := by
      calc (1 + F) ^ (-(1 : ℝ) / 40)
          ≤ ((Real.log P) ^ (12100 * A_sub + 2500000)) ^ (-(1 : ℝ) / 40) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
        _ = (Real.log P) ^ (-(12100 * A_sub + 2500000) / 40) := by
            rw [← Real.rpow_mul hlogP_pos.le]; congr 1; ring
    have ht1 : (Real.log P) ^ 2 * ((1 + F) ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_I + 1)) ≤
        1 / (Real.log P) ^ A_sub := by
      rw [one_div, ← Real.rpow_neg hlogP_pos.le]
      calc (Real.log P) ^ 2 * ((1 + F) ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_I + 1))
          ≤ (Real.log P) ^ (2 : ℝ) *
              ((Real.log P) ^ (-(12100 * A_sub + 2500000) / 40) *
                (Real.log P) ^ (150 * A_I + 1)) := by
            rw [show (Real.log P) ^ (2 : ℕ) = (Real.log P) ^ (2 : ℝ) by norm_cast]
            gcongr
        _ = (Real.log P) ^ (2 + -(12100 * A_sub + 2500000) / 40 + (150 * A_I + 1)) := by
            rw [← Real.rpow_add hlogP_pos, ← Real.rpow_add hlogP_pos]; congr 1; ring
        _ ≤ (Real.log P) ^ (-A_sub) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by simp only [A_I]; linarith)
    have ht2 : (Real.log P) ^ 2 * ((4 : ℝ) ^ A_I * (Real.log P) ^ (-A_I)) ≤
        (4 : ℝ) ^ A_I / (Real.log P) ^ A_sub := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hlogP_pos.le]
      have hpow : (Real.log P) ^ (2 : ℕ) * (Real.log P) ^ (-A_I) ≤ (Real.log P) ^ (-A_sub) := by
        rw [show (Real.log P) ^ (2 : ℕ) = (Real.log P) ^ (2 : ℝ) by norm_cast,
          ← Real.rpow_add hlogP_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by simp only [A_I]; linarith)
      calc (Real.log P) ^ 2 * ((4 : ℝ) ^ A_I * (Real.log P) ^ (-A_I))
          = (4 : ℝ) ^ A_I * ((Real.log P) ^ 2 * (Real.log P) ^ (-A_I)) := by ring
        _ ≤ (4 : ℝ) ^ A_I * (Real.log P) ^ (-A_sub) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
    rw [mul_add, add_div]
    exact add_le_add ht1 ht2
  -- Type I' bound.
  have hTI_log : ‖∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊x⌋₊,
        (((moebiusLe y * ArithmeticFunction.log) n : ℝ) : ℂ) * eChar (φ n)‖ ≤
      8 * C_I * (1 + (4 : ℝ) ^ A_I) * P / (Real.log P) ^ A_sub := by
    have h1 := prop1_12_i_type_I_log hProp42_I hC_I (by simp only [A_I]; linarith) hK₁
      hP_ge hPx hx_short hx2P hj2 hj_bd hN hM hshift hy_le_P23
    calc _ ≤ 8 * C_I * P * ((Real.log P) ^ 2 *
            ((1 + F) ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_I + 1) +
              (4 : ℝ) ^ A_I * (Real.log P) ^ (-A_I))) := by
          refine h1.trans_eq ?_; ring
      _ ≤ 8 * C_I * P * ((1 + (4 : ℝ) ^ A_I) / (Real.log P) ^ A_sub) :=
          mul_le_mul_of_nonneg_left hTypeI_factor (by positivity)
      _ = 8 * C_I * (1 + (4 : ℝ) ^ A_I) * P / (Real.log P) ^ A_sub := by ring
  -- Type I bound.
  have hTI : ‖∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊x⌋₊,
        ((((moebiusLe y * vonMangoldtLe y) * (ζ : ArithmeticFunction ℝ)) n : ℝ) : ℂ) *
          eChar (φ n)‖ ≤
      4 * C_I * (1 + (4 : ℝ) ^ A_I) * P / (Real.log P) ^ A_sub := by
    have h1 := prop1_12_i_type_I hProp42_I hC_I (by simp only [A_I]; linarith) hK₁
      (B_a := 2 * Real.log P) (by positivity) hP_ge hPx hx_short hj2 hj_bd hN hM hshift
      (moebiusLe y * vonMangoldtLe y) (M_max := y * y)
      (fun m hm => moebiusLe_mul_vonMangoldtLe_eq_zero_of_gt hm)
      (fun m hm => by
        refine (abs_moebiusLe_mul_vonMangoldtLe_le y y m).trans ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hm_le : (m : ℝ) ≤ 2 * P := by
          have h2 := (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans hy2_le_P23
          have h3 : P ^ ((2 : ℝ) / 3) ≤ P := by
            calc P ^ ((2 : ℝ) / 3) ≤ P ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
              _ = P := Real.rpow_one P
          linarith
        exact (Real.log_le_log (by exact_mod_cast hm1) hm_le).trans hlog2P_le)
      hy2_le_P23
    calc _ ≤ 4 * C_I * P * ((Real.log P) ^ 2 *
            ((1 + F) ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_I + 1) +
              (4 : ℝ) ^ A_I * (Real.log P) ^ (-A_I))) := by
          refine h1.trans_eq ?_; ring
      _ ≤ 4 * C_I * P * ((1 + (4 : ℝ) ^ A_I) / (Real.log P) ^ A_sub) :=
          mul_le_mul_of_nonneg_left hTypeI_factor (by positivity)
      _ = 4 * C_I * (1 + (4 : ℝ) ^ A_I) * P / (Real.log P) ^ A_sub := by ring
  -- Type II bound.
  have hTII := prop1_12_i_type_II hProp42_II hC_II hA_sub hK₁ hP_ge hPx hx_short hx2P
    hpow2 hP_diag hj2 hj_bd hN hM hshift rfl hF_large
  -- Combine all four bounds by the triangle inequality.
  have hsum_bd : ‖∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊x⌋₊, (Λ n : ℂ) * eChar (φ n)‖ ≤
      (12 * C_I * (1 + (4 : ℝ) ^ A_I) +
        250 * (4 + 36 * (4 : ℝ) ^ (2 * A_sub + 406) * C_II + 1)) * P / (Real.log P) ^ A_sub := by
    rw [hvaughan]
    have h1 := norm_add_le
      ((∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊x⌋₊,
          (((moebiusLe y * ArithmeticFunction.log) n : ℝ) : ℂ) * eChar (φ n)) -
        ∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊x⌋₊,
          ((((moebiusLe y * vonMangoldtLe y) * (ζ : ArithmeticFunction ℝ)) n : ℝ) : ℂ) *
            eChar (φ n))
      (∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊x⌋₊,
          (((moebiusGt y * (vonMangoldtGt y * (ζ : ArithmeticFunction ℝ))) n : ℝ) : ℂ) *
            eChar (φ n))
    have h2 := norm_sub_le
      (∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊x⌋₊,
          (((moebiusLe y * ArithmeticFunction.log) n : ℝ) : ℂ) * eChar (φ n))
      (∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊x⌋₊,
          ((((moebiusLe y * vonMangoldtLe y) * (ζ : ArithmeticFunction ℝ)) n : ℝ) : ℂ) *
            eChar (φ n))
    have hadd : 8 * C_I * (1 + (4 : ℝ) ^ A_I) * P / (Real.log P) ^ A_sub +
        4 * C_I * (1 + (4 : ℝ) ^ A_I) * P / (Real.log P) ^ A_sub +
        250 * (4 + 36 * (4 : ℝ) ^ (2 * A_sub + 406) * C_II + 1) * P / (Real.log P) ^ A_sub =
        (12 * C_I * (1 + (4 : ℝ) ^ A_I) +
          250 * (4 + 36 * (4 : ℝ) ^ (2 * A_sub + 406) * C_II + 1)) * P / (Real.log P) ^ A_sub := by
      ring
    linarith only [h1, h2, hTI_log, hTI, hTII, hadd]
  have hcomb := norm_sub_le (∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊x⌋₊, (Λ n : ℂ) * eChar (φ n))
    (∫ t in P..x, eChar (N / t + M / t ^ j))
  have hadd : (12 * C_I * (1 + (4 : ℝ) ^ A_I) +
        250 * (4 + 36 * (4 : ℝ) ^ (2 * A_sub + 406) * C_II + 1)) * P / (Real.log P) ^ A_sub +
      40 * P / (Real.log P) ^ A_sub =
      (40 + 12 * C_I * (1 + (4 : ℝ) ^ A_I) +
        250 * (4 + 36 * (4 : ℝ) ^ (2 * A_sub + 406) * C_II + 1)) * P / (Real.log P) ^ A_sub := by
    ring
  linarith only [hcomb, hsum_bd, hint_bd, hadd]

/-- Short-interval version of Proposition 1.12(i) on `Ioc ⌊P⌋₊ ⌊b⌋₊` for
`b ≤ P + P / (log P)^100` and `2 ≤ j ≤ 2 √(log P)`. -/
private lemma prop1_12_i_short_interval (hPNT : StrongPNT) (hVin : VinogradovExpSum) :
    ∀ (ε' A_sub K₁ : ℝ), 0 < ε' → ε' ≤ 1 / 4 → 1 ≤ A_sub → 0 < K₁ →
      ∃ C_s P_s : ℝ, 0 < C_s ∧ 4096 ≤ P_s ∧
        ∀ (P b N M : ℝ) (j : ℕ),
          P_s ≤ P → P ≤ b → b ≤ P + P / (Real.log P) ^ (100 : ℕ) →
          2 ≤ j → (j : ℝ) ≤ 2 * Real.sqrt (Real.log P) →
          |N| ≤ K₁ * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')) →
          |M| ≤ K₁ * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')) →
          ‖(∑ p ∈ (Finset.Ioc ⌊P⌋₊ ⌊b⌋₊).filter Nat.Prime,
              eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)) -
            ∫ t in P..b, eChar (N / t + M / t ^ j) / (Real.log t : ℂ)‖ ≤
          C_s * P / (Real.log P) ^ A_sub := by
  intro ε' A_sub K₁ hε' hε'4 hA_sub hK₁
  set B_thresh : ℝ := 12100 * A_sub + 2500000
  obtain ⟨C_pnt, hC_pnt, hPNT_bd⟩ := hPNT (B_thresh + A_sub + 2) (by positivity)
  obtain ⟨C_I, hC_I, hProp42_I⟩ :=
    proposition4_2_Ioc hVin (ε' / 2) (A_sub + 3) K₁ 4
      (by positivity) (by linarith) hK₁ (by norm_num)
  obtain ⟨C_II, hC_II, hProp42_II⟩ :=
    proposition4_2_Ioc hVin (ε' / 2) (2 * A_sub + 406) K₁ 4
      (by positivity) (by linarith) hK₁ (by norm_num)
  obtain ⟨P_sh, hP_sh4096, hshift⟩ := exists_rpow_log_shift_le hε' hε'4
  obtain ⟨P_pow, _, hpow_bd⟩ := exists_short_interval_pow_le_two (C_j := 4) (by norm_num)
  obtain ⟨P_diag, _, hP_diag_bd⟩ := exists_const_mul_log_rpow_le_rpow
    (C := 1) (p := 2 * A_sub + 406) (q := (1 : ℝ) / 4) (by norm_num)
  obtain ⟨P_pr, _, hP_pr_bd⟩ := exists_const_mul_log_rpow_le_rpow
    (C := 8) (p := A_sub + 1) (q := (1 : ℝ) / 2) (by norm_num)
  set P_s : ℝ := max (max P_sh P_pow) (max P_diag P_pr)
  have hP_s4096 : 4096 ≤ P_s := hP_sh4096.trans ((le_max_left _ _).trans (le_max_left _ _))
  set C_main : ℝ := max ((4 + 8 * Real.pi) * C_pnt)
    (40 + 12 * C_I * (1 + (4 : ℝ) ^ (A_sub + 3)) +
      250 * (4 + 36 * (4 : ℝ) ^ (2 * A_sub + 406) * C_II + 1)) + 1
  refine ⟨2 * C_main, P_s, by positivity, hP_s4096,
    fun P b N M j hPs hPb hb_short hj2 hj_bd hN hM => ?_⟩
  have hP4096 : 4096 ≤ P := hP_s4096.trans hPs
  have hP_pos : 0 < P := by linarith
  have hlogP_ge2 : 2 ≤ Real.log P := two_le_log_of_ge_4096 (by linarith)
  have hlogP_pos : 0 < Real.log P := by linarith
  have hb2P : b ≤ 2 * P := by
    have h1 : P / (Real.log P) ^ (100 : ℕ) ≤ P :=
      div_le_self hP_pos.le (one_le_pow₀ (by linarith))
    linarith
  have hpow2 : (1 + ((Real.log P) ^ (100 : ℕ))⁻¹) ^ (2 * j) ≤ 2 := by
    have hP_pow : P_pow ≤ P := ((le_max_right _ _).trans (le_max_left _ _)).trans hPs
    have h2j : ((2 * j : ℕ) : ℝ) ≤ 4 * Real.sqrt (Real.log P) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]; linarith
    have h1 := hpow_bd P hP_pow (2 * j) h2j
    rwa [show (-100 : ℤ) = -((100 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast] at h1
  have hP_diag_le : (Real.log P) ^ (2 * A_sub + 406) ≤ P ^ ((1 : ℝ) / 4) := by
    have h1 := hP_diag_bd P (((le_max_left _ _).trans (le_max_right _ _)).trans hPs)
    simpa [one_mul] using h1
  -- For every `x ∈ [P, b]`, bound the `log p`-weighted prime sum minus `∫ e(φ(t)) dt`.
  let c : ℕ → ℂ := fun n =>
    if n.Prime then (Real.log n : ℂ) * eChar (N / (n : ℝ) + M / (n : ℝ) ^ j) else 0
  have hprime_x : ∀ x ∈ Set.Icc P b,
      ‖(∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊x⌋₊, c n) - ∫ t in P..x, eChar (N / t + M / t ^ j)‖ ≤
        C_main * P / (Real.log P) ^ A_sub := by
    intro x hx
    have hx_short : x ≤ P + P / (Real.log P) ^ (100 : ℕ) := hx.2.trans hb_short
    have hx2P : x ≤ 2 * P := hx.2.trans hb2P
    have hsum_c : ∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊x⌋₊, c n =
        ∑ p ∈ (Finset.Ioc ⌊P⌋₊ ⌊x⌋₊).filter Nat.Prime,
          (Real.log p : ℂ) * eChar (N / (p : ℝ) + M / (p : ℝ) ^ j) := by
      simp only [c, Finset.sum_filter]
    rw [hsum_c]
    have hΛ_bd : ‖(∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊x⌋₊,
          (Λ n : ℂ) * eChar (N / (n : ℝ) + M / (n : ℝ) ^ j)) -
          ∫ t in P..x, eChar (N / t + M / t ^ j)‖ ≤
        (C_main - 1) * P / (Real.log P) ^ A_sub := by
      by_cases hF : |N| / P + |M| / P ^ j ≤ (Real.log P) ^ B_thresh
      · refine (prop1_12_i_small_F hC_pnt hPNT_bd hA_sub (by positivity)
          (by linarith) (by linarith) hx.1 hx2P hj2 hj_bd hF).trans ?_
        have hle : (4 + 8 * Real.pi) * C_pnt ≤ C_main - 1 := by
          simp only [C_main]; linarith [le_max_left ((4 + 8 * Real.pi) * C_pnt)
            (40 + 12 * C_I * (1 + (4 : ℝ) ^ (A_sub + 3)) +
              250 * (4 + 36 * (4 : ℝ) ^ (2 * A_sub + 406) * C_II + 1))]
        gcongr
      · push Not at hF
        refine (prop1_12_i_large_F hProp42_I hProp42_II hC_I hC_II hA_sub hK₁
          hP4096 hx.1 hx_short hx2P hpow2 hP_diag_le hj2 hj_bd hN hM
          (fun X hX => hshift P X (((le_max_left _ _).trans (le_max_left _ _)).trans hPs) hX)
          hF).trans ?_
        have hle : 40 + 12 * C_I * (1 + (4 : ℝ) ^ (A_sub + 3)) +
            250 * (4 + 36 * (4 : ℝ) ^ (2 * A_sub + 406) * C_II + 1) ≤ C_main - 1 := by
          simp only [C_main]; linarith [le_max_right ((4 + 8 * Real.pi) * C_pnt)
            (40 + 12 * C_I * (1 + (4 : ℝ) ^ (A_sub + 3)) +
              250 * (4 + 36 * (4 : ℝ) ^ (2 * A_sub + 406) * C_II + 1))]
        gcongr
    have hpp_bd : ‖(∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊x⌋₊,
          (Λ n : ℂ) * eChar (N / (n : ℝ) + M / (n : ℝ) ^ j)) -
          ∑ p ∈ (Finset.Ioc ⌊P⌋₊ ⌊x⌋₊).filter Nat.Prime,
            (Real.log p : ℂ) * eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)‖ ≤
        P / (Real.log P) ^ A_sub := by
      have h1 := norm_sum_Ioc_vonMangoldt_sub_prime_log_le
        (g := fun n => eChar (N / (n : ℝ) + M / (n : ℝ) ^ j))
        (by linarith) hx.1 (fun _ => (norm_eChar _).le)
      have hlogx : Real.log x ≤ 2 * Real.log P := by
        have hlog2 : Real.log 2 ≤ 1 := by
          have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          simpa [Real.log_exp] using Real.log_le_log two_pos this
        calc Real.log x ≤ Real.log (2 * P) := Real.log_le_log (by linarith [hx.1]) hx2P
          _ = Real.log 2 + Real.log P := Real.log_mul two_ne_zero hP_pos.ne'
          _ ≤ 2 * Real.log P := by linarith
      have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith [hx.1])
      have hsqrtx : Real.sqrt x ≤ 2 * Real.sqrt P := by
        calc Real.sqrt x ≤ Real.sqrt (2 * P) := Real.sqrt_le_sqrt hx2P
          _ = Real.sqrt 2 * Real.sqrt P := Real.sqrt_mul zero_le_two P
          _ ≤ 2 * Real.sqrt P := by
              gcongr
              rw [Real.sqrt_le_left zero_le_two]; norm_num
      have hpr := hP_pr_bd P (((le_max_right _ _).trans (le_max_right _ _)).trans hPs)
      calc _ ≤ 2 * Real.sqrt x * Real.log x := h1
        _ ≤ 2 * (2 * Real.sqrt P) * (2 * Real.log P) := by gcongr
        _ = 8 * Real.sqrt P * Real.log P := by ring
        _ ≤ P / (Real.log P) ^ A_sub := by
            rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogP_pos _)]
            have hP_sqrt : Real.sqrt P * P ^ ((1 : ℝ) / 2) = P := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_add hP_pos]; norm_num
            have hlog_pow : Real.log P * (Real.log P) ^ A_sub = (Real.log P) ^ (A_sub + 1) := by
              rw [Real.rpow_add_one hlogP_pos.ne', mul_comm]
            calc 8 * Real.sqrt P * Real.log P * (Real.log P) ^ A_sub
                = Real.sqrt P * (8 * (Real.log P) ^ (A_sub + 1)) := by
                  rw [← hlog_pow]; ring
              _ ≤ Real.sqrt P * P ^ ((1 : ℝ) / 2) :=
                  mul_le_mul_of_nonneg_left hpr (Real.sqrt_nonneg _)
              _ = P := hP_sqrt
    have hrew : (∑ p ∈ (Finset.Ioc ⌊P⌋₊ ⌊x⌋₊).filter Nat.Prime,
          (Real.log p : ℂ) * eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)) -
          ∫ t in P..x, eChar (N / t + M / t ^ j) =
        ((∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊x⌋₊, (Λ n : ℂ) * eChar (N / (n : ℝ) + M / (n : ℝ) ^ j)) -
          ∫ t in P..x, eChar (N / t + M / t ^ j)) -
        ((∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊x⌋₊, (Λ n : ℂ) * eChar (N / (n : ℝ) + M / (n : ℝ) ^ j)) -
          ∑ p ∈ (Finset.Ioc ⌊P⌋₊ ⌊x⌋₊).filter Nat.Prime,
            (Real.log p : ℂ) * eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)) := by ring
    rw [hrew]
    refine (norm_sub_le _ _).trans ?_
    have hadd : (C_main - 1) * P / (Real.log P) ^ A_sub + P / (Real.log P) ^ A_sub =
        C_main * P / (Real.log P) ^ A_sub := by ring
    linarith only [hΛ_bd, hpp_bd, hadd]
  -- Apply Abel summation `norm_sum_Ioc_sub_integral_div_log_le` to divide by `log t`.
  have hφ_cont : ContinuousOn (fun t : ℝ => eChar (N / t + M / t ^ j)) (Set.Icc P b) := by
    refine continuous_eChar.comp_continuousOn ?_
    exact (continuousOn_const.div continuousOn_id
        (fun t ht => by simp only [id_eq]; linarith [ht.1])).add
      (continuousOn_const.div (continuousOn_id.pow j)
        (fun t ht => pow_ne_zero j (by linarith [ht.1])))
  have habel := norm_sum_Ioc_sub_integral_div_log_le (c := c)
    (φ := fun t => eChar (N / t + M / t ^ j)) (E := C_main * P / (Real.log P) ^ A_sub)
    (by linarith) hPb (by positivity) hφ_cont hprime_x
  have hsum_div : ∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊b⌋₊, c n / (Real.log n : ℂ) =
      ∑ p ∈ (Finset.Ioc ⌊P⌋₊ ⌊b⌋₊).filter Nat.Prime,
        eChar (N / (p : ℝ) + M / (p : ℝ) ^ j) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    simp only [c]
    split_ifs with hp
    · have hlog_ne : (Real.log (n : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      rw [mul_div_cancel_left₀ _ hlog_ne]
    · simp
  rw [hsum_div] at habel
  have hfac : 1 / Real.log b + (b - P) / (P * Real.log P ^ 2) ≤ 2 := by
    have hlogb_ge1 : 1 ≤ Real.log b :=
      (by linarith : (1 : ℝ) ≤ Real.log P).trans (Real.log_le_log hP_pos hPb)
    have h1 : 1 / Real.log b ≤ 1 := div_le_one_of_le₀ hlogb_ge1 (by linarith)
    have h2 : (b - P) / (P * Real.log P ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hsub : b - P ≤ P := by linarith only [hb2P]
      have hsq : 1 ≤ Real.log P ^ 2 := by nlinarith only [hlogP_ge2]
      nlinarith only [hsub, hsq, hP_pos]
    linarith
  calc ‖(∑ p ∈ (Finset.Ioc ⌊P⌋₊ ⌊b⌋₊).filter Nat.Prime,
          eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)) -
        ∫ t in P..b, eChar (N / t + M / t ^ j) / (Real.log t : ℂ)‖
      ≤ (C_main * P / (Real.log P) ^ A_sub) *
          (1 / Real.log b + (b - P) / (P * Real.log P ^ 2)) := habel
    _ ≤ (C_main * P / (Real.log P) ^ A_sub) * 2 :=
        mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = 2 * C_main * P / (Real.log P) ^ A_sub := by ring

/-! ## Part 6: Deduction of Full Proposition 1.12(i) -/

/-- Helper reducing `Ioc ⌊a⌋₊ ⌊b⌋₊` with `2 ≤ j ≤ 2 √(log P)` to short intervals via uniform
subdivision into `m = ⌈(2 * log P)^100⌉₊` pieces. -/
private lemma prop1_12_i_long_interval_j_bd
    {C_s P_s ε' A₁ K₁ P a b N M : ℝ} {j : ℕ}
    (hshort : ∀ (P' b' N' M' : ℝ) (j : ℕ),
      P_s ≤ P' → P' ≤ b' → b' ≤ P' + P' / (Real.log P') ^ (100 : ℕ) →
      2 ≤ j → (j : ℝ) ≤ 2 * Real.sqrt (Real.log P') →
      |N'| ≤ K₁ * Real.exp (Real.log P' ^ ((3 : ℝ) / 2 - ε')) →
      |M'| ≤ K₁ * Real.exp (Real.log P' ^ ((3 : ℝ) / 2 - ε')) →
      ‖(∑ p ∈ (Finset.Ioc ⌊P'⌋₊ ⌊b'⌋₊).filter Nat.Prime,
          eChar (N' / (p : ℝ) + M' / (p : ℝ) ^ j)) -
        ∫ t in P'..b', eChar (N' / t + M' / t ^ j) / (Real.log t : ℂ)‖ ≤
      C_s * P' / (Real.log P') ^ (A₁ + 100))
    (hC_s : 0 < C_s) (hε'4 : ε' ≤ 1 / 4) (hA₁ : 1 ≤ A₁) (hK₁ : 0 < K₁)
    (hP_s4096 : 4096 ≤ P_s) (hPs : P_s ≤ P) (hPa : P ≤ a) (hab : a ≤ b) (hb2P : b ≤ 2 * P)
    (hj2 : 2 ≤ j) (hj_bd : (j : ℝ) ≤ 2 * Real.sqrt (Real.log P))
    (hN : |N| ≤ K₁ * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')))
    (hM : |M| ≤ K₁ * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε'))) :
    ‖(∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime,
        eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)) -
      ∫ t in a..b, eChar (N / t + M / t ^ j) / (Real.log t : ℂ)‖ ≤
    (2 : ℝ) ^ (102 : ℕ) * C_s * P / (Real.log P) ^ A₁ := by
  have hP_pos : 0 < P := by linarith
  have hlogP_ge2 : 2 ≤ Real.log P := two_le_log_of_ge_4096 (by linarith)
  have hlogP_pos : 0 < Real.log P := by linarith
  set m : ℕ := ⌈(2 * Real.log P) ^ (100 : ℕ)⌉₊
  have hm_ge : (2 * Real.log P) ^ (100 : ℕ) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_pos : 0 < m := by
    have : (1 : ℝ) ≤ (m : ℝ) := (one_le_pow₀ (by linarith)).trans hm_ge
    exact_mod_cast (by linarith : (0 : ℝ) < (m : ℝ))
  have hm_r_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ (101 : ℕ) * (Real.log P) ^ (100 : ℕ) := by
    have hlt : (m : ℝ) < (2 * Real.log P) ^ (100 : ℕ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ (2 * Real.log P) ^ (100 : ℕ) := one_le_pow₀ (by linarith)
    have heq : 2 * (2 * Real.log P) ^ (100 : ℕ) =
        (2 : ℝ) ^ (101 : ℕ) * (Real.log P) ^ (100 : ℕ) := by ring
    linarith
  let pts : ℕ → ℝ := fun k => a + (k : ℝ) * ((b - a) / (m : ℝ))
  have hpts0 : pts 0 = a := by simp [pts]
  have hptsm : pts m = b := by
    simp only [pts]; field_simp [hm_r_pos.ne']; ring
  have hpts_mono : ∀ k < m, 0 ≤ pts k ∧ pts k ≤ pts (k + 1) := by
    intro k _
    have ha_pos : 0 < a := lt_of_lt_of_le hP_pos hPa
    have hstep_nn : 0 ≤ (b - a) / (m : ℝ) := div_nonneg (sub_nonneg.mpr hab) hm_r_pos.le
    refine ⟨by simp only [pts]; positivity, ?_⟩
    simp only [pts, Nat.cast_add, Nat.cast_one]
    linarith
  have hpts_bounds : ∀ k ≤ m, a ≤ pts k ∧ pts k ≤ b := by
    intro k hk
    have hk_le : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hk
    have hstep_nn : 0 ≤ (b - a) / (m : ℝ) := div_nonneg (sub_nonneg.mpr hab) hm_r_pos.le
    refine ⟨by simp only [pts]; nlinarith, ?_⟩
    simp only [pts]
    calc a + (k : ℝ) * ((b - a) / (m : ℝ))
        ≤ a + (m : ℝ) * ((b - a) / (m : ℝ)) := by gcongr
      _ = b := by field_simp [hm_r_pos.ne']; ring
  -- Telescope both the prime sum and the integral across `pts 0, ..., pts m`.
  have hsum_tele :
      ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, eChar (N / (p : ℝ) + M / (p : ℝ) ^ j) =
      ∑ k ∈ Finset.range m,
        ∑ p ∈ (Finset.Ioc ⌊pts k⌋₊ ⌊pts (k + 1)⌋₊).filter Nat.Prime,
          eChar (N / (p : ℝ) + M / (p : ℝ) ^ j) := by
    rw [← hpts0, ← hptsm, Finset.sum_filter, sum_Ioc_partition_mono pts m hpts_mono]
    refine Finset.sum_congr rfl (fun k _ => (Finset.sum_filter _ _).symm)
  have hcont_int :
      ContinuousOn (fun t : ℝ => eChar (N / t + M / t ^ j) / (Real.log t : ℂ)) (Set.Icc a b) := by
    have h1 : ContinuousOn (fun t : ℝ => eChar (N / t + M / t ^ j)) (Set.Icc a b) := by
      refine continuous_eChar.comp_continuousOn ?_
      exact (continuousOn_const.div continuousOn_id
          (fun t ht => by simp only [id_eq]; linarith [ht.1])).add
        (continuousOn_const.div (continuousOn_id.pow j)
          (fun t ht => pow_ne_zero j (by linarith [ht.1])))
    have h2 : ContinuousOn (fun t : ℝ => (Real.log t : ℂ)) (Set.Icc a b) :=
      Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.mono (fun t ht => by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.1]))
    exact h1.div h2 (fun t ht => Complex.ofReal_ne_zero.mpr (Real.log_pos (by linarith [ht.1])).ne')
  have hint_tele :
      ∫ t in a..b, eChar (N / t + M / t ^ j) / (Real.log t : ℂ) =
      ∑ k ∈ Finset.range m,
        ∫ t in (pts k)..(pts (k + 1)), eChar (N / t + M / t ^ j) / (Real.log t : ℂ) := by
    rw [← hpts0, ← hptsm]
    refine (intervalIntegral.sum_integral_adjacent_intervals (fun k hk => ?_)).symm
    have hsub : Set.Icc (pts k) (pts (k + 1)) ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc (hpts_bounds k (by omega)).1 (hpts_bounds (k + 1) (by omega)).2
    exact (hcont_int.mono hsub).intervalIntegrable_of_Icc (hpts_mono k hk).2
  rw [hsum_tele, hint_tele, ← Finset.sum_sub_distrib]
  -- Apply `hshort` to each subinterval `[pts k, pts (k + 1)]`.
  have hpiece : ∀ k ∈ Finset.range m,
      ‖(∑ p ∈ (Finset.Ioc ⌊pts k⌋₊ ⌊pts (k + 1)⌋₊).filter Nat.Prime,
          eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)) -
        ∫ t in (pts k)..(pts (k + 1)), eChar (N / t + M / t ^ j) / (Real.log t : ℂ)‖ ≤
      2 * C_s * P / (Real.log P) ^ (A₁ + 100) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hpk_geP : P ≤ pts k := hPa.trans (hpts_bounds k (by omega)).1
    have hpk_le2P : pts k ≤ 2 * P := (hpts_bounds k (by omega)).2.trans hb2P
    have hlog_ge : Real.log P ≤ Real.log (pts k) := Real.log_le_log hP_pos hpk_geP
    have hlog_le : Real.log (pts k) ≤ 2 * Real.log P := by
      have hlog2 : Real.log 2 ≤ 1 := by
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        simpa [Real.log_exp] using Real.log_le_log two_pos this
      calc Real.log (pts k) ≤ Real.log (2 * P) := Real.log_le_log (by linarith) hpk_le2P
        _ = Real.log 2 + Real.log P := Real.log_mul two_ne_zero hP_pos.ne'
        _ ≤ 2 * Real.log P := by linarith
    have hstep_short : pts (k + 1) ≤ pts k + pts k / (Real.log (pts k)) ^ (100 : ℕ) := by
      have hdiff : pts (k + 1) - pts k = (b - a) / (m : ℝ) := by
        simp only [pts, Nat.cast_add, Nat.cast_one]; ring
      have hstep_le : (b - a) / (m : ℝ) ≤ pts k / (Real.log (pts k)) ^ (100 : ℕ) := by
        have hpk_pos : 0 < pts k := lt_of_lt_of_le hP_pos hpk_geP
        have hlog_pk_pos : 0 < Real.log (pts k) := lt_of_lt_of_le hlogP_pos hlog_ge
        calc (b - a) / (m : ℝ)
            ≤ P / (2 * Real.log P) ^ (100 : ℕ) :=
              div_le_div₀ hP_pos.le (by linarith only [hPa, hb2P]) (by positivity) hm_ge
          _ ≤ pts k / (Real.log (pts k)) ^ (100 : ℕ) :=
              div_le_div₀ hpk_pos.le hpk_geP (pow_pos hlog_pk_pos 100)
                (pow_le_pow_left₀ hlog_pk_pos.le hlog_le 100)
      linarith
    have hj_k : (j : ℝ) ≤ 2 * Real.sqrt (Real.log (pts k)) :=
      hj_bd.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog_ge) zero_le_two)
    have hexp_mono : Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')) ≤
        Real.exp (Real.log (pts k) ^ ((3 : ℝ) / 2 - ε')) :=
      Real.exp_le_exp.mpr (Real.rpow_le_rpow hlogP_pos.le hlog_ge (by linarith))
    have hbd := hshort (pts k) (pts (k + 1)) N M j (hPs.trans hpk_geP)
      (hpts_mono k hk).2 hstep_short hj2 hj_k
      (hN.trans (mul_le_mul_of_nonneg_left hexp_mono hK₁.le))
      (hM.trans (mul_le_mul_of_nonneg_left hexp_mono hK₁.le))
    refine hbd.trans ?_
    have hpow_ge : (Real.log P) ^ (A₁ + 100) ≤ (Real.log (pts k)) ^ (A₁ + 100) :=
      Real.rpow_le_rpow hlogP_pos.le hlog_ge (by positivity)
    calc C_s * pts k / (Real.log (pts k)) ^ (A₁ + 100)
        ≤ C_s * (2 * P) / (Real.log P) ^ (A₁ + 100) :=
          div_le_div₀ (by positivity) (by gcongr) (Real.rpow_pos_of_pos hlogP_pos _) hpow_ge
      _ = 2 * C_s * P / (Real.log P) ^ (A₁ + 100) := by ring
  calc ‖∑ k ∈ Finset.range m,
          ((∑ p ∈ (Finset.Ioc ⌊pts k⌋₊ ⌊pts (k + 1)⌋₊).filter Nat.Prime,
              eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)) -
            ∫ t in (pts k)..(pts (k + 1)), eChar (N / t + M / t ^ j) / (Real.log t : ℂ))‖
      ≤ ∑ k ∈ Finset.range m,
          ‖(∑ p ∈ (Finset.Ioc ⌊pts k⌋₊ ⌊pts (k + 1)⌋₊).filter Nat.Prime,
              eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)) -
            ∫ t in (pts k)..(pts (k + 1)), eChar (N / t + M / t ^ j) / (Real.log t : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range m, (2 * C_s * P / (Real.log P) ^ (A₁ + 100)) :=
        Finset.sum_le_sum hpiece
    _ = (m : ℝ) * (2 * C_s * P / (Real.log P) ^ (A₁ + 100)) := by simp
    _ ≤ ((2 : ℝ) ^ (101 : ℕ) * (Real.log P) ^ (100 : ℕ)) *
          (2 * C_s * P / (Real.log P) ^ (A₁ + 100)) := by gcongr
    _ = (2 : ℝ) ^ (102 : ℕ) * C_s * P / (Real.log P) ^ A₁ := by
        have hsplit : (Real.log P) ^ (A₁ + 100) =
            (Real.log P) ^ A₁ * (Real.log P) ^ (100 : ℝ) := Real.rpow_add hlogP_pos _ _
        have h100_eq : (Real.log P) ^ (100 : ℕ) = (Real.log P) ^ (100 : ℝ) := by norm_cast
        have h100_ne : (Real.log P) ^ (100 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlogP_pos _).ne'
        rw [hsplit, h100_eq]
        field_simp [h100_ne]

/-- Error from dropping `M / t ^ j` when `|M| / P ^ j ≤ (log P) ^ (-A₁)`. -/
private lemma prop1_12_i_drop_M_err {P a b N M A₁ : ℝ} {j : ℕ}
    (hP_pos : 0 < P) (hlogP_ge2 : 2 ≤ Real.log P)
    (hPa : P ≤ a) (hab : a ≤ b) (hb2P : b ≤ 2 * P)
    (hM_small : |M| / P ^ j ≤ (Real.log P) ^ (-A₁)) :
    ‖((∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime,
        eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)) -
      ∫ t in a..b, eChar (N / t + M / t ^ j) / (Real.log t : ℂ)) -
     ((∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, eChar (N / (p : ℝ))) -
      ∫ t in a..b, eChar (N / t) / (Real.log t : ℂ))‖ ≤
    8 * Real.pi * P / (Real.log P) ^ A₁ := by
  have hlogP_pos : 0 < Real.log P := by linarith
  have hpt_err : ∀ t : ℝ, P ≤ t →
      ‖eChar (N / t + M / t ^ j) - eChar (N / t)‖ ≤ 2 * Real.pi / (Real.log P) ^ A₁ := by
    intro t ht
    have ht_pos : 0 < t := by linarith
    have heq : eChar (N / t + M / t ^ j) - eChar (N / t) =
        eChar (N / t) * (eChar (M / t ^ j) - 1) := by rw [eChar_add]; ring
    rw [heq, norm_mul, norm_eChar, one_mul]
    refine (norm_eChar_sub_one_le _).trans ?_
    rw [abs_div, abs_of_pos (pow_pos ht_pos j)]
    have h1 : |M| / t ^ j ≤ |M| / P ^ j :=
      div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hP_pos j)
        (pow_le_pow_left₀ hP_pos.le ht j)
    rw [show 2 * Real.pi / (Real.log P) ^ A₁ = 2 * Real.pi * (Real.log P) ^ (-A₁) by
      rw [Real.rpow_neg hlogP_pos.le, div_eq_mul_inv]]
    exact mul_le_mul_of_nonneg_left (h1.trans hM_small) (by positivity)
  have hsum_err : ‖(∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime,
        eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)) -
      ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, eChar (N / (p : ℝ))‖ ≤
      6 * Real.pi * P / (Real.log P) ^ A₁ := by
    rw [← Finset.sum_sub_distrib]
    have hcard : (((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ) ≤ 3 * P := by
      have h1 : ((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card ≤
          (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).card := Finset.card_filter_le _ _
      have h2 : (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).card ≤ ⌊b⌋₊ := by simp only [Nat.card_Ioc]; omega
      exact (Nat.cast_le.mpr (h1.trans h2)).trans
        ((Nat.floor_le (by linarith)).trans (by linarith))
    calc _ ≤ ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime,
          ‖eChar (N / (p : ℝ) + M / (p : ℝ) ^ j) - eChar (N / (p : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime,
          (2 * Real.pi / (Real.log P) ^ A₁) := by
          refine Finset.sum_le_sum (fun p hp => hpt_err p ?_)
          have hp_gt : ⌊P⌋₊ < p :=
            (Nat.floor_mono hPa).trans_lt
              (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
          have hgt : P < (p : ℝ) := (Nat.lt_floor_add_one P).trans_le (by
            exact_mod_cast Nat.succ_le_of_lt hp_gt)
          linarith
      _ = (((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ) *
          (2 * Real.pi / (Real.log P) ^ A₁) := by simp
      _ ≤ (3 * P) * (2 * Real.pi / (Real.log P) ^ A₁) := by gcongr
      _ = 6 * Real.pi * P / (Real.log P) ^ A₁ := by ring
  have hint_err : ‖(∫ t in a..b, eChar (N / t + M / t ^ j) / (Real.log t : ℂ)) -
      ∫ t in a..b, eChar (N / t) / (Real.log t : ℂ)‖ ≤
      2 * Real.pi * P / (Real.log P) ^ A₁ := by
    have hcont_inv : ContinuousOn (fun t : ℝ => (Real.log t : ℂ)) (Set.Icc a b) :=
      Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.mono (fun t ht => by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.1]))
    have hlog_ne : ∀ t ∈ Set.Icc a b, (Real.log t : ℂ) ≠ 0 := fun t ht =>
      Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hlogP_pos
        (Real.log_le_log hP_pos (hPa.trans ht.1))).ne'
    have hint1 : IntervalIntegrable
        (fun t : ℝ => eChar (N / t + M / t ^ j) / (Real.log t : ℂ)) volume a b := by
      refine ((continuous_eChar.comp_continuousOn
        ((continuousOn_const.div continuousOn_id
          (fun t ht => by simp only [id_eq]; linarith [ht.1])).add
        (continuousOn_const.div (continuousOn_id.pow j)
          (fun t ht => pow_ne_zero j (by simp only [id_eq]; linarith [ht.1]))))).div
        hcont_inv hlog_ne).intervalIntegrable_of_Icc hab
    have hint2 : IntervalIntegrable
        (fun t : ℝ => eChar (N / t) / (Real.log t : ℂ)) volume a b := by
      refine ((continuous_eChar.comp_continuousOn
        (continuousOn_const.div continuousOn_id
          (fun t ht => by simp only [id_eq]; linarith [ht.1]))).div
        hcont_inv hlog_ne).intervalIntegrable_of_Icc hab
    rw [← intervalIntegral.integral_sub hint1 hint2]
    calc _ ≤ (2 * Real.pi / (Real.log P) ^ A₁) * |b - a| := by
          refine norm_integral_le_of_norm_le_const (fun t ht => ?_)
          rw [Set.uIoc_of_le hab] at ht
          rw [← sub_div, norm_div, Complex.norm_real]
          have hlt : 1 ≤ Real.log t :=
            (by linarith : (1 : ℝ) ≤ Real.log P).trans
              (Real.log_le_log hP_pos (hPa.trans ht.1.le))
          rw [Real.norm_of_nonneg (by linarith)]
          exact (div_le_self (norm_nonneg _) hlt).trans (hpt_err t (hPa.trans ht.1.le))
      _ = (2 * Real.pi / (Real.log P) ^ A₁) * (b - a) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      _ ≤ (2 * Real.pi / (Real.log P) ^ A₁) * P := by gcongr; linarith
      _ = 2 * Real.pi * P / (Real.log P) ^ A₁ := by ring
  have hrew : ((∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime,
        eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)) -
      ∫ t in a..b, eChar (N / t + M / t ^ j) / (Real.log t : ℂ)) -
    ((∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, eChar (N / (p : ℝ))) -
      ∫ t in a..b, eChar (N / t) / (Real.log t : ℂ)) =
    ((∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime,
        eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)) -
      ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, eChar (N / (p : ℝ))) -
    ((∫ t in a..b, eChar (N / t + M / t ^ j) / (Real.log t : ℂ)) -
      ∫ t in a..b, eChar (N / t) / (Real.log t : ℂ)) := by ring
  rw [hrew]
  refine (norm_sub_le _ _).trans ?_
  have hadd : 6 * Real.pi * P / (Real.log P) ^ A₁ + 2 * Real.pi * P / (Real.log P) ^ A₁ =
      8 * Real.pi * P / (Real.log P) ^ A₁ := by ring
  linarith only [hsum_err, hint_err, hadd]

/-- **Proposition 1.12(i)** (Exponential-sum equidistribution over primes) from
`StrongPNT` and `VinogradovExpSum`. -/
theorem proposition1_12_i (hPNT : StrongPNT) (hVin : VinogradovExpSum) : Proposition1_12_i := by
  intro ε A K hε hA hK
  set ε' : ℝ := min ε (1 / 4)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'4 : ε' ≤ 1 / 4 := min_le_right _ _
  set A₁ : ℝ := max A 1
  have hA₁ : 1 ≤ A₁ := le_max_right _ _
  have hA_le : A ≤ A₁ := le_max_left _ _
  set K₁ : ℝ := 2 * K
  have hK₁ : 0 < K₁ := by positivity
  obtain ⟨C_s, P_s, hC_s, hP_s4096, hshort⟩ :=
    prop1_12_i_short_interval hPNT hVin ε' (A₁ + 100) K₁ hε' hε'4 (by linarith) hK₁
  -- Thresholds for `K₁ * (log P)^(A₁ + 1) ≤ exp((log P)^(3/2 - ε'))` and `(log P)^A₁ ≤ P`.
  obtain ⟨P_m, _, hP_m⟩ := exists_log_pow_le_exp_rpow (C := K₁) (p := A₁ + 1)
    (q := (3 : ℝ) / 2 - ε') (c := 1) (by linarith) one_pos
  obtain ⟨P_1, _, hP_1⟩ := exists_const_mul_log_rpow_le_rpow (C := 1) (p := A₁) (q := 1) one_pos
  set P₀ : ℝ := max P_s (max P_m P_1)
  have hP₀4096 : 4096 ≤ P₀ := hP_s4096.trans (le_max_left _ _)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C_main : ℝ := (2 : ℝ) ^ (102 : ℕ) * C_s + 8 * Real.pi + 1
  set C_small : ℝ := (3 + 1 / Real.log 2) * (Real.log P₀) ^ A
  set C : ℝ := max C_main C_small
  refine ⟨C, by positivity, fun P a b N M j hP2 hPa hab hb2P hj hN hM => ?_⟩
  have hP_pos : 0 < P := by linarith
  have hlogP_pos : 0 < Real.log P := Real.log_pos (by linarith)
  -- Case 1: small `P < P₀` (trivial bound).
  by_cases hP_small : P < P₀
  · have hsum_bd : ‖∑ p ∈ (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter Nat.Prime,
        eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)‖ ≤ 3 * P := by
      have hcard : (((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ) ≤ 3 * P := by
        have h1 : ((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter Nat.Prime).card ≤ (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card :=
          Finset.card_filter_le _ _
        have h2 : ((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card : ℝ) ≤ 3 * P := by
          by_cases hne : ⌈a⌉₊ ≤ ⌊b⌋₊
          · have hc : ((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card : ℝ) = (⌊b⌋₊ : ℝ) - (⌈a⌉₊ : ℝ) + 1 := by
              rw [Nat.card_Icc]
              have : ⌊b⌋₊ + 1 - ⌈a⌉₊ = (⌊b⌋₊ - ⌈a⌉₊) + 1 := by omega
              rw [this, Nat.cast_add, Nat.cast_sub hne, Nat.cast_one]
            rw [hc]
            have hfl : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le (by linarith)
            have hcl : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
            linarith
          · rw [Finset.Icc_eq_empty hne, Finset.card_empty, Nat.cast_zero]; positivity
        exact (Nat.cast_le.mpr h1).trans h2
      calc _ ≤ ∑ _p ∈ (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => (norm_eChar _).le))
        _ = (((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ) := by simp
        _ ≤ 3 * P := hcard
    have hint_bd : ‖∫ t in a..b, eChar (N / t + M / t ^ j) / (Real.log t : ℂ)‖ ≤
        (1 / Real.log 2) * P := by
      calc ‖∫ t in a..b, eChar (N / t + M / t ^ j) / (Real.log t : ℂ)‖
          ≤ (1 / Real.log 2) * |b - a| := by
            refine norm_integral_le_of_norm_le_const (fun t ht => ?_)
            rw [Set.uIoc_of_le hab] at ht
            have ht2 : 2 ≤ t := by linarith [ht.1]
            have hlt : Real.log 2 ≤ Real.log t := Real.log_le_log two_pos ht2
            rw [norm_div, norm_eChar, Complex.norm_real,
              Real.norm_of_nonneg (hlog2_pos.le.trans hlt)]
            exact one_div_le_one_div_of_le hlog2_pos hlt
        _ = (1 / Real.log 2) * (b - a) := by rw [abs_of_nonneg (sub_nonneg.mpr hab)]
        _ ≤ (1 / Real.log 2) * P := by gcongr; linarith
    have hlog_le : (Real.log P) ^ A ≤ (Real.log P₀) ^ A :=
      Real.rpow_le_rpow hlogP_pos.le (Real.log_le_log hP_pos hP_small.le) hA.le
    calc ‖(∑ p ∈ (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter Nat.Prime,
            eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)) -
          ∫ t in a..b, eChar (N / t + M / t ^ j) / (Real.log t : ℂ)‖
        ≤ 3 * P + (1 / Real.log 2) * P := (norm_sub_le _ _).trans (add_le_add hsum_bd hint_bd)
      _ = (3 + 1 / Real.log 2) * P := by ring
      _ ≤ (3 + 1 / Real.log 2) * P * ((Real.log P₀) ^ A / (Real.log P) ^ A) := by
          refine le_mul_of_one_le_right (by positivity) ?_
          exact (one_le_div (Real.rpow_pos_of_pos hlogP_pos A)).mpr hlog_le
      _ = C_small * P / (Real.log P) ^ A := by simp only [C_small]; ring
      _ ≤ C * P / (Real.log P) ^ A := by
          have : C_small ≤ C := le_max_right _ _
          gcongr
  -- Case 2: large `P₀ ≤ P`.
  push Not at hP_small
  have hP_gePs : P_s ≤ P := (le_max_left _ _).trans hP_small
  have hP4096 : 4096 ≤ P := hP₀4096.trans hP_small
  have hlogP_ge2 : 2 ≤ Real.log P := two_le_log_of_ge_4096 (by linarith)
  have hexp_ε' : Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε)) ≤
      Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')) :=
    Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hN_ε' : |N| ≤ K * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')) :=
    hN.trans (mul_le_mul_of_nonneg_left hexp_ε' hK.le)
  have hM_ε' : |M| ≤ K * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')) :=
    hM.trans (mul_le_mul_of_nonneg_left hexp_ε' hK.le)
  -- Convert `Icc ⌈a⌉₊ ⌊b⌋₊` to `Ioc ⌊a⌋₊ ⌊b⌋₊` at cost `1 ≤ P / (log P)^A₁`.
  have hIcc_Ioc : ‖(∑ p ∈ (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter Nat.Prime,
        eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)) -
      ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime,
        eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)‖ ≤ P / (Real.log P) ^ A₁ := by
    have h1 := norm_sum_Ioc_sub_Icc_le_one (a := a) (b := b) (by linarith)
      (fun n => if n.Prime then eChar (N / (n : ℝ) + M / (n : ℝ) ^ j) else 0)
      (fun n => by
        split_ifs
        · exact (norm_eChar _).le
        · simp)
    rw [norm_sub_rev] at h1
    simp_rw [← Finset.sum_filter] at h1
    have hP1 : (Real.log P) ^ A₁ ≤ P := by
      have h := hP_1 P (((le_max_right _ _).trans (le_max_right _ _)).trans hP_small)
      simpa [one_mul, Real.rpow_one] using h
    exact h1.trans ((one_le_div (Real.rpow_pos_of_pos hlogP_pos _)).mpr hP1)
  -- Show the `Ioc` bound `≤ ((2:ℝ)^102 * C_s + 8 * π) * P / (log P)^A₁`.
  have hIoc_bd : ‖(∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime,
        eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)) -
      ∫ t in a..b, eChar (N / t + M / t ^ j) / (Real.log t : ℂ)‖ ≤
      ((2 : ℝ) ^ (102 : ℕ) * C_s + 8 * Real.pi) * P / (Real.log P) ^ A₁ := by
    have h2_le_sqrt : (2 : ℝ) ≤ 2 * Real.sqrt (Real.log P) := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (Real.log P) := Real.one_le_sqrt.mpr (by linarith)
      linarith
    by_cases hj1 : j = 1
    · subst hj1
      have hphase : ∀ t : ℝ, N / t + M / t ^ (1 : ℕ) = (N + M) / t + 0 / t ^ (2 : ℕ) :=
        fun t => by simp [add_div]
      simp_rw [hphase]
      have hNM : |N + M| ≤ K₁ * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')) := by
        calc |N + M| ≤ |N| + |M| := abs_add_le N M
          _ ≤ K * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')) +
                K * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')) := add_le_add hN_ε' hM_ε'
          _ = K₁ * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')) := by simp only [K₁]; ring
      have h0 : |(0 : ℝ)| ≤ K₁ * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')) := by
        rw [abs_zero]; positivity
      have hbd := prop1_12_i_long_interval_j_bd hshort hC_s hε'4 hA₁ hK₁ hP_s4096 hP_gePs
        hPa hab hb2P le_rfl h2_le_sqrt hNM h0
      have hpi_nn : 0 ≤ 8 * Real.pi * P / (Real.log P) ^ A₁ := by positivity
      linarith [show ((2 : ℝ) ^ (102 : ℕ) * C_s + 8 * Real.pi) * P / (Real.log P) ^ A₁ =
        (2 : ℝ) ^ (102 : ℕ) * C_s * P / (Real.log P) ^ A₁ +
          8 * Real.pi * P / (Real.log P) ^ A₁ by ring]
    · have hj2 : 2 ≤ j := by omega
      by_cases hM_small : |M| / P ^ j ≤ (Real.log P) ^ (-A₁)
      · -- Drop `M / t ^ j` (error `≤ 8 * π * P / (log P)^A₁`), then apply with `M' = 0, j' = 2`.
        have hN_K1 : |N| ≤ K₁ * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')) :=
          hN_ε'.trans (by
            simp only [K₁]
            have hexp_pos := Real.exp_pos (Real.log P ^ ((3 : ℝ) / 2 - ε'))
            nlinarith only [hK, hexp_pos])
        have h0 : |(0 : ℝ)| ≤ K₁ * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')) := by
          rw [abs_zero]; positivity
        have hmain0 := prop1_12_i_long_interval_j_bd hshort hC_s hε'4 hA₁ hK₁ hP_s4096 hP_gePs
          hPa hab hb2P (N := N) (M := 0) (j := 2) le_rfl h2_le_sqrt hN_K1 h0
        simp only [zero_div, add_zero] at hmain0
        have hdrop := prop1_12_i_drop_M_err (N := N) hP_pos hlogP_ge2 hPa hab hb2P hM_small
        have hrew : (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime,
              eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)) -
            ∫ t in a..b, eChar (N / t + M / t ^ j) / (Real.log t : ℂ) =
          (((∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime,
              eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)) -
            ∫ t in a..b, eChar (N / t + M / t ^ j) / (Real.log t : ℂ)) -
           ((∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, eChar (N / (p : ℝ))) -
            ∫ t in a..b, eChar (N / t) / (Real.log t : ℂ))) +
          ((∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, eChar (N / (p : ℝ))) -
            ∫ t in a..b, eChar (N / t) / (Real.log t : ℂ)) := by ring
        rw [hrew]
        refine (norm_add_le _ _).trans ?_
        have hadd : 8 * Real.pi * P / (Real.log P) ^ A₁ +
            (2 : ℝ) ^ (102 : ℕ) * C_s * P / (Real.log P) ^ A₁ =
            ((2 : ℝ) ^ (102 : ℕ) * C_s + 8 * Real.pi) * P / (Real.log P) ^ A₁ := by ring
        linarith only [hdrop, hmain0, hadd]
      · -- Main regime: `|M| / P^j > (log P)^(-A₁)` forces `j ≤ 2 * √(log P)`.
        push Not at hM_small
        have hj_bd : (j : ℝ) ≤ 2 * Real.sqrt (Real.log P) := by
          have hPm := hP_m P (((le_max_left _ _).trans (le_max_right _ _)).trans hP_small)
          rw [one_mul] at hPm
          have hPj_lt : P ^ j < Real.exp (2 * Real.log P ^ ((3 : ℝ) / 2 - ε')) := by
            have h1 : P ^ j < |M| * (Real.log P) ^ A₁ := by
              rw [Real.rpow_neg hlogP_pos.le, ← one_div,
                div_lt_div_iff₀ (Real.rpow_pos_of_pos hlogP_pos _) (pow_pos hP_pos j),
                one_mul] at hM_small
              exact hM_small
            have hlog_pow : (Real.log P) ^ A₁ ≤ (Real.log P) ^ (A₁ + 1) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
            have h2 : |M| * (Real.log P) ^ A₁ ≤
                Real.exp (2 * Real.log P ^ ((3 : ℝ) / 2 - ε')) := by
              calc |M| * (Real.log P) ^ A₁
                  ≤ (K * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε'))) *
                      (Real.log P) ^ (A₁ + 1) :=
                    mul_le_mul hM_ε' hlog_pow (by positivity) (by positivity)
                _ ≤ (K₁ * (Real.log P) ^ (A₁ + 1)) *
                      Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')) := by
                    have hKK1 : K ≤ K₁ := by simp only [K₁]; linarith
                    have : (K * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε'))) *
                          (Real.log P) ^ (A₁ + 1) =
                        (K * (Real.log P) ^ (A₁ + 1)) *
                          Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')) := by ring
                    rw [this]; gcongr
                _ ≤ Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')) *
                      Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')) :=
                    mul_le_mul_of_nonneg_right hPm (Real.exp_pos _).le
                _ = Real.exp (2 * Real.log P ^ ((3 : ℝ) / 2 - ε')) := by
                    rw [← Real.exp_add]; congr 1; ring
            exact h1.trans_le h2
          have hlog_j : (j : ℝ) * Real.log P ≤ 2 * Real.log P ^ ((3 : ℝ) / 2 - ε') := by
            have h1 := Real.log_le_log (pow_pos hP_pos j) hPj_lt.le
            rwa [Real.log_pow, Real.log_exp] at h1
          have hpow32 : Real.log P ^ ((3 : ℝ) / 2 - ε') ≤ Real.log P * Real.sqrt (Real.log P) := by
            calc Real.log P ^ ((3 : ℝ) / 2 - ε')
                ≤ Real.log P ^ ((3 : ℝ) / 2) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
              _ = Real.log P ^ ((1 : ℝ) + (1 : ℝ) / 2) := by norm_num
              _ = Real.log P * Real.sqrt (Real.log P) := by
                  rw [Real.rpow_add hlogP_pos, Real.rpow_one, Real.sqrt_eq_rpow]
          have hmul : (j : ℝ) * Real.log P ≤ (2 * Real.sqrt (Real.log P)) * Real.log P := by
            nlinarith only [hlog_j, hpow32]
          exact le_of_mul_le_mul_right hmul hlogP_pos
        have hN_K1 : |N| ≤ K₁ * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')) :=
          hN_ε'.trans (by
            simp only [K₁]
            have hexp_pos := Real.exp_pos (Real.log P ^ ((3 : ℝ) / 2 - ε'))
            nlinarith only [hK, hexp_pos])
        have hM_K1 : |M| ≤ K₁ * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')) :=
          hM_ε'.trans (by
            simp only [K₁]
            have hexp_pos := Real.exp_pos (Real.log P ^ ((3 : ℝ) / 2 - ε'))
            nlinarith only [hK, hexp_pos])
        have hbd := prop1_12_i_long_interval_j_bd hshort hC_s hε'4 hA₁ hK₁ hP_s4096 hP_gePs
          hPa hab hb2P hj2 hj_bd hN_K1 hM_K1
        have hpi_nn : 0 ≤ 8 * Real.pi * P / (Real.log P) ^ A₁ := by positivity
        linarith [show ((2 : ℝ) ^ (102 : ℕ) * C_s + 8 * Real.pi) * P / (Real.log P) ^ A₁ =
          (2 : ℝ) ^ (102 : ℕ) * C_s * P / (Real.log P) ^ A₁ +
            8 * Real.pi * P / (Real.log P) ^ A₁ by ring]
  -- Combine `hIcc_Ioc` and `hIoc_bd`, then relax `(log P)^A₁` to `(log P)^A`.
  have hlogA_le : (Real.log P) ^ A ≤ (Real.log P) ^ A₁ :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hA_le
  have hC_ge : C_main ≤ C := le_max_left _ _
  have hsplit : (∑ p ∈ (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter Nat.Prime,
        eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)) -
      ∫ t in a..b, eChar (N / t + M / t ^ j) / (Real.log t : ℂ) =
    ((∑ p ∈ (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter Nat.Prime,
        eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)) -
      ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime,
        eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)) +
    ((∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime,
        eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)) -
      ∫ t in a..b, eChar (N / t + M / t ^ j) / (Real.log t : ℂ)) := by ring
  calc ‖(∑ p ∈ (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter Nat.Prime,
          eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)) -
        ∫ t in a..b, eChar (N / t + M / t ^ j) / (Real.log t : ℂ)‖
      ≤ P / (Real.log P) ^ A₁ +
          ((2 : ℝ) ^ (102 : ℕ) * C_s + 8 * Real.pi) * P / (Real.log P) ^ A₁ := by
        rw [hsplit]
        exact (norm_add_le _ _).trans (add_le_add hIcc_Ioc hIoc_bd)
    _ = C_main * P / (Real.log P) ^ A₁ := by simp only [C_main]; ring
    _ ≤ C * P / (Real.log P) ^ A :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hC_ge hP_pos.le)
          (Real.rpow_pos_of_pos hlogP_pos _) hlogA_le

end SingmastersConjecture.Equidistribution

namespace SingmastersConjecture

/-- **Proposition 1.12(i)** (Exponential-sum equidistribution over primes), proved from
`StrongPNT` and `VinogradovExpSum`. -/
theorem proposition1_12_i (hPNT : StrongPNT) (hVin : VinogradovExpSum) : Proposition1_12_i :=
  Equidistribution.proposition1_12_i hPNT hVin

/-- **Proposition 1.12(ii)** (Smooth `ℤ²`-periodic equidistribution over primes), proved from
`Proposition1_12_i`. -/
theorem proposition1_12_ii (h1 : Proposition1_12_i) : Proposition1_12_ii :=
  Equidistribution.proposition1_12_ii h1

end SingmastersConjecture
