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

Proves Proposition 1.12(i) from `StrongPNT` and `VinogradovExpSum`, and re-exports 1.12(ii).
-/

@[expose] public section

open Real Finset ArithmeticFunction MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Chebyshev
namespace SingmastersConjecture.Equidistribution
private lemma two_le_log_of_ge_4096 {P : ℝ} (hP : 4096 ≤ P) : 2 ≤ Real.log P := by
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  have hlog := Real.log_le_log (by positivity) (by norm_num; linarith : (2 : ℝ) ^ (12 : ℕ) ≤ P)
  rw [Real.log_inv] at h2; rw [Real.log_pow] at hlog; push_cast at hlog; linarith
private lemma log_le_two_log {P x : ℝ} (hP : 3 ≤ P) (hx0 : 0 < x) (hx : x ≤ 2 * P + 1) :
    Real.log x ≤ 2 * Real.log P :=
  calc Real.log x ≤ Real.log (P ^ (2 : ℕ)) := Real.log_le_log hx0 (by nlinarith)
    _ = 2 * Real.log P := by rw [Real.log_pow]; norm_num
private lemma sum_inv_Icc_le_two_log {P : ℝ} {M : ℕ} (hP : 4096 ≤ P) (hM : (M : ℝ) ≤ P) :
    ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ≤ 2 * Real.log P := by
  have hlog := Real.log_le_log (by positivity) (max_le hM (by linarith) : max (M : ℝ) 1 ≤ P)
  linarith [sum_inv_Icc_le_one_add_log M, two_le_log_of_ge_4096 hP]
private lemma continuousOn_eChar_phase {a b N M : ℝ} {j : ℕ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ => eChar (N / t + M / t ^ j)) (Set.Icc a b) :=
  continuous_eChar.comp_continuousOn <|
    (continuousOn_const.div continuousOn_id fun _ ht => (ha.trans_le ht.1).ne').add
      (continuousOn_const.div (continuousOn_id.pow j) fun _ ht =>
        pow_ne_zero j (ha.trans_le ht.1).ne')
private lemma continuousOn_eChar_phase_div_log {a b N M : ℝ} {j : ℕ} (ha : 1 < a) :
    ContinuousOn (fun t : ℝ => eChar (N / t + M / t ^ j) / (Real.log t : ℂ)) (Set.Icc a b) :=
  (continuousOn_eChar_phase (by linarith)).div (Complex.continuous_ofReal.comp_continuousOn <|
    Real.continuousOn_log.mono fun _ ht => ne_of_gt (by linarith [ht.1]))
    fun _ ht => Complex.ofReal_ne_zero.mpr (Real.log_pos (ha.trans_le ht.1)).ne'
private noncomputable def primeIntErr (a b N M : ℝ) (j : ℕ) : ℂ :=
  (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)) -
    ∫ t in a..b, eChar (N / t + M / t ^ j) / (Real.log t : ℂ)
private noncomputable def prop42Rhs (A P F : ℝ) : ℝ :=
  (1 + F) ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A + 1) + (4 : ℝ) ^ A * (Real.log P) ^ (-A)
private noncomputable def largeC (C_I C_II A_sub : ℝ) : ℝ :=
  40 + 12 * C_I * (1 + (4 : ℝ) ^ (A_sub + 3)) +
    250 * (4 + 36 * (4 : ℝ) ^ (2 * A_sub + 406) * C_II + 1)
private lemma exists_rpow_log_shift_le {ε' : ℝ} (hε' : 0 < ε') (hε'4 : ε' ≤ 1 / 4) :
    ∃ P₀ : ℝ, 4096 ≤ P₀ ∧ ∀ P X : ℝ, P₀ ≤ P → P ^ ((1 : ℝ) / 4) ≤ X →
      (Real.log P) ^ ((3 : ℝ) / 2 - ε') ≤ (Real.log X) ^ ((3 : ℝ) / 2 - ε' / 2) := by
  set U : ℝ := max 4096 ((4 : ℝ) ^ (3 / ε'))
  refine ⟨Real.exp U, by linarith [le_max_left 4096 ((4 : ℝ) ^ (3 / ε')), Real.add_one_le_exp U],
    fun P X hP hX => ?_⟩
  have hlogP_geU : U ≤ Real.log P := by simpa using Real.log_le_log (Real.exp_pos U) hP
  have hP_pos : 0 < P := lt_of_lt_of_le (Real.exp_pos U) hP
  have hlogP_pos : 0 < Real.log P := (by linarith [le_max_left (4096 : ℝ) ((4 : ℝ) ^ (3 / ε'))])
  have hlogX_ge : Real.log P / 4 ≤ Real.log X := by
    linarith [Real.log_le_log (Real.rpow_pos_of_pos hP_pos _) hX,
      Real.log_rpow hP_pos ((1 : ℝ) / 4)]
  have hpow4 : (4 : ℝ) ^ ((3 : ℝ) / 2 - ε' / 2) ≤ (Real.log P) ^ (ε' / 2) :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
      (by linarith : (3 : ℝ) / 2 - ε' / 2 ≤ 3 / 2)).trans <| by
      rw [show (4 : ℝ) ^ ((3 : ℝ) / 2) = ((4 : ℝ) ^ (3 / ε')) ^ (ε' / 2) by
        rw [← Real.rpow_mul (by norm_num)]; congr 1; field_simp [hε'.ne']]
      exact Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hlogP_geU) (by positivity)
  refine (?_ : _ ≤ (Real.log P / 4) ^ ((3 : ℝ) / 2 - ε' / 2)).trans
    (Real.rpow_le_rpow (by positivity) hlogX_ge (by linarith))
  rw [Real.div_rpow hlogP_pos.le (by norm_num), le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
  exact (mul_le_mul_of_nonneg_left hpow4 (by positivity)).trans_eq
    (by rw [← Real.rpow_add hlogP_pos]; congr 1; ring)
private lemma norm_sum_Ioc_vonMangoldt_sub_prime_log_le {P x : ℝ} {g : ℕ → ℂ}
    (hP : 1 ≤ P) (hPx : P ≤ x) (hg : ∀ n, ‖g n‖ ≤ 1) :
    ‖(∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊x⌋₊, (Λ n : ℂ) * g n) -
        ∑ p ∈ (Finset.Ioc ⌊P⌋₊ ⌊x⌋₊).filter Nat.Prime, (Real.log p : ℂ) * g p‖ ≤
      2 * Real.sqrt x * Real.log x := by
  rw [show ∑ p ∈ (Finset.Ioc ⌊P⌋₊ ⌊x⌋₊).filter Nat.Prime, (Real.log p : ℂ) * g p =
      ∑ p ∈ (Finset.Ioc ⌊P⌋₊ ⌊x⌋₊).filter Nat.Prime, (Λ p : ℂ) * g p from Finset.sum_congr rfl
    fun p hp => by rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2],
    ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc ⌊P⌋₊ ⌊x⌋₊) Nat.Prime, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum (g := fun n => Λ n) fun n _ => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_right vonMangoldt_nonneg (hg n)).trans <|
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _
      (Finset.Ioc_subset_Ioc (Nat.zero_le _) le_rfl)) fun _ _ _ => vonMangoldt_nonneg).trans ?_
  refine le_trans ?_ ((le_abs_self _).trans
      (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (hP.trans hPx)))
  unfold Chebyshev.psi Chebyshev.theta
  rw [show ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, Real.log p =
      ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, Λ p from Finset.sum_congr rfl fun p hp =>
    (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2).symm,
    ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊x⌋₊) Nat.Prime, add_sub_cancel_left]
private lemma pow_sub_pow_ge {u v : ℝ} {j : ℕ} (hu : 0 ≤ u) (huv : u ≤ v) (hj : 1 ≤ j) :
    (v - u) * u ^ (j - 1) ≤ v ^ j - u ^ j := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hpow := pow_le_pow_left₀ hu huv m; simp only [Nat.add_sub_cancel]
  linarith [mul_le_mul_of_nonneg_left hpow (sub_nonneg.mpr huv),
    mul_nonneg hu (sub_nonneg.mpr hpow), show v ^ (m + 1) - u ^ (m + 1) - (v - u) * v ^ m =
      u * (v ^ m - u ^ m) by rw [pow_succ, pow_succ]; ring]
private lemma norm_sq_sum_eq_re_double_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 = (∑ i ∈ s, ∑ j ∈ s, f i * star (f j)).re := by
  rw [← show (∑ i ∈ s, f i) * star (∑ i ∈ s, f i) = ∑ i ∈ s, ∑ j ∈ s, f i * star (f j) by
    simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum], Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.sq_norm]
private def natDist (a b : ℕ) : ℕ := (a - b) + (b - a)
private lemma abs_inv_pow_sub_inv_pow_le_one {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (p : ℕ) :
    |1 / (a : ℝ) ^ p - 1 / (b : ℝ) ^ p| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith
    [div_le_one_of_le₀ (one_le_pow₀ (n := p) (by exact_mod_cast ha : (1 : ℝ) ≤ a)) (by positivity),
     div_le_one_of_le₀ (one_le_pow₀ (n := p) (by exact_mod_cast hb : (1 : ℝ) ≤ b)) (by positivity),
     show (0 : ℝ) ≤ 1 / (a : ℝ) ^ p by positivity, show (0 : ℝ) ≤ 1 / (b : ℝ) ^ p by positivity]
private lemma sum_dist_rpow_neg_le {s : Finset ℕ} {D k : ℕ} {c : ℝ}
    (hs : ∀ n ∈ s, n ≤ D) (hk : k ≤ D) (hc0 : 0 < c) (hc1 : c < 1) :
    ∑ k' ∈ s.filter (fun k' => k' ≠ k), ((natDist k k' : ℝ) ^ (-c)) ≤
      2 * (D : ℝ) ^ (1 - c) / (1 - c) := by
  have hmaps : ∀ k' ∈ s.filter (fun k' => k' ≠ k), natDist k k' ∈ Finset.Icc 1 D := fun k' hk' => by
    have := hs k' (Finset.mem_filter.mp hk').1; have hne := (Finset.mem_filter.mp hk').2
    simp only [Finset.mem_Icc, natDist]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ d ∈ Finset.Icc 1 D,
      ∑ k' ∈ (s.filter (fun k' => k' ≠ k)).filter (fun k' => natDist k k' = d),
        ((natDist k k' : ℝ) ^ (-c)) ≤ 2 * (d : ℝ) ^ (-c) := fun d _ => by
    have hsub : (s.filter (fun k' => k' ≠ k)).filter (fun k' => natDist k k' = d) ⊆
        {k + d, k - d} := fun k' hk' => by
      have hd := (Finset.mem_filter.mp hk').2
      simp only [Finset.mem_insert, Finset.mem_singleton, natDist] at hd ⊢; omega
    rw [Finset.sum_congr rfl fun k' hk' => by rw [(Finset.mem_filter.mp hk').2],
      Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_le_two) (by positivity)
  refine (Finset.sum_le_sum hfib).trans ?_; rw [← Finset.mul_sum, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (sum_rpow_neg_Icc_le hc0 hc1 D) zero_le_two
private def Prop42Bound (C ε' A K₁ : ℝ) : Prop :=
  ∀ (X a b N' M' : ℝ) (j : ℕ), 2 ≤ X → X ≤ a → a ≤ b → b ≤ X + X / (Real.log X) ^ (100 : ℕ) →
    2 ≤ j → (j : ℝ) ≤ 4 * Real.sqrt (Real.log X) →
    |N'| ≤ K₁ * Real.exp (Real.log X ^ ((3 : ℝ) / 2 - ε' / 2)) →
    |M'| ≤ K₁ * Real.exp (Real.log X ^ ((3 : ℝ) / 2 - ε' / 2)) →
    ‖∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, eChar (N' / (n : ℝ) + M' / (n : ℝ) ^ j)‖ ≤
      C * X * ((1 + (|N'| / X + |M'| / X ^ j)) ^ (-(1 : ℝ) / 40) *
        (Real.log X) ^ (150 * A + 1) + (Real.log X) ^ (-A))
private structure ShortParams (ε' K₁ P x N M : ℝ) (j : ℕ) : Prop where
  hK₁ : 0 < K₁
  hP : 4096 ≤ P
  hPx : P ≤ x
  hx_short : x ≤ P + P / (Real.log P) ^ (100 : ℕ)
  hj2 : 2 ≤ j
  hj_bd : (j : ℝ) ≤ 2 * Real.sqrt (Real.log P)
  hN : |N| ≤ K₁ * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε'))
  hM : |M| ≤ K₁ * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε'))
  hshift : ∀ X : ℝ, P ^ ((1 : ℝ) / 4) ≤ X →
    (Real.log P) ^ ((3 : ℝ) / 2 - ε') ≤ (Real.log X) ^ ((3 : ℝ) / 2 - ε' / 2)
private lemma ShortParams.P_pos {ε' K₁ P x N M : ℝ} {j : ℕ}
    (S : ShortParams ε' K₁ P x N M j) : 0 < P := by linarith [S.hP]
private lemma ShortParams.logP_ge2 {ε' K₁ P x N M : ℝ} {j : ℕ}
    (S : ShortParams ε' K₁ P x N M j) : 2 ≤ Real.log P := two_le_log_of_ge_4096 S.hP
private lemma ShortParams.logP_pos {ε' K₁ P x N M : ℝ} {j : ℕ}
    (S : ShortParams ε' K₁ P x N M j) : 0 < Real.log P := lt_of_lt_of_le two_pos S.logP_ge2
private lemma ShortParams.x_le_two_P {ε' K₁ P x N M : ℝ} {j : ℕ}
    (S : ShortParams ε' K₁ P x N M j) : x ≤ 2 * P := S.hx_short.trans <| by
  linarith [div_le_self S.P_pos.le (one_le_pow₀ (by linarith [S.logP_ge2]) :
    (1 : ℝ) ≤ (Real.log P) ^ (100 : ℕ))]
private lemma ShortParams.rpow_quarter_ge2 {ε' K₁ P x N M : ℝ} {j : ℕ}
    (S : ShortParams ε' K₁ P x N M j) : (2 : ℝ) ≤ P ^ ((1 : ℝ) / 4) :=
  (by rw [← Real.rpow_mul zero_le_two]; norm_num : (2 : ℝ) = ((2 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4)
    ).trans_le (Real.rpow_le_rpow (by positivity) (by norm_num; linarith [S.hP]) (by norm_num))
private lemma ShortParams.prop42_at_scale {ε' K₁ P x N M C A X α β N' M' : ℝ} {j : ℕ}
    (S : ShortParams ε' K₁ P x N M j) (h42 : Prop42Bound C ε' A K₁)
    (hC : 0 < C) (hA : 1 ≤ A) (hX_lo : P ^ ((1 : ℝ) / 4) ≤ X) (hX_hi : X ≤ P)
    (hα : X ≤ α) (hβ : β ≤ X + X / (Real.log P) ^ (100 : ℕ)) (hN' : |N'| ≤ |N|) (hM' : |M'| ≤ |M|) :
    ‖∑ n ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, eChar (N' / (n : ℝ) + M' / (n : ℝ) ^ j)‖ ≤
      C * X * prop42Rhs A P (|N'| / X + |M'| / X ^ j) := by
  have hX2 := S.rpow_quarter_ge2.trans hX_lo; have hX_pos : 0 < X := (by linarith)
  have hP_pos := S.P_pos; have hlogP_pos := S.logP_pos; by_cases hαβ : α ≤ β
  swap
  · rw [Finset.Ioc_eq_empty_of_le (Nat.floor_mono (le_of_not_ge hαβ)), Finset.sum_empty, norm_zero]
    dsimp only [prop42Rhs]; positivity
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogX_le := Real.log_le_log hX_pos hX_hi
  have hlogX_ge : Real.log P / 4 ≤ Real.log X := by
    linarith [Real.log_le_log (Real.rpow_pos_of_pos hP_pos _) hX_lo,
      Real.log_rpow hP_pos ((1 : ℝ) / 4)]
  have hj_X : (j : ℝ) ≤ 4 * Real.sqrt (Real.log X) := by
    have hsq : Real.sqrt (Real.log P) = 2 * Real.sqrt (Real.log P / 4) := by
      rw [Real.sqrt_div hlogP_pos.le, show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]; ring
    linarith [S.hj_bd, mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlogX_ge) zero_le_two]
  have hexp := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (S.hshift X hX_lo)) S.hK₁.le
  refine (h42 X α β N' M' j hX2 hα hαβ (hβ.trans (by gcongr)) S.hj2 hj_X
    (hN'.trans (S.hN.trans hexp)) (hM'.trans (S.hM.trans hexp))).trans ?_
  dsimp only [prop42Rhs]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hlogX_pos.le hlogX_le (by positivity)) (by positivity))
    ((Real.rpow_le_rpow_of_nonpos (by positivity) hlogX_ge (by linarith)).trans_eq <| by
      rw [Real.div_rpow hlogP_pos.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
        div_inv_eq_mul, mul_comm])) (by positivity)
/-! ## Small-`F` Regime via Strong PNT -/
private lemma prop1_12_i_small_F {C_pnt A_sub B_thresh P x N M : ℝ} {j : ℕ} (hC_pnt : 0 < C_pnt)
    (hPNT_bd : ∀ t : ℝ, 2 ≤ t → |ψ t - t| ≤ C_pnt * t / (Real.log t) ^ (B_thresh + A_sub + 2))
    (hA_sub : 1 ≤ A_sub) (hB_nn : 0 ≤ B_thresh) (hP2 : 2 ≤ P) (hlogP1 : 1 ≤ Real.log P)
    (hPx : P ≤ x) (hx2P : x ≤ 2 * P) (hj2 : 2 ≤ j) (hj_bd : (j : ℝ) ≤ 2 * Real.sqrt (Real.log P))
    (hF_small : |N| / P + |M| / P ^ j ≤ (Real.log P) ^ B_thresh) :
    ‖(∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊x⌋₊, (Λ n : ℂ) * eChar (N / (n : ℝ) + M / (n : ℝ) ^ j)) -
        ∫ t in P..x, eChar (N / t + M / t ^ j)‖ ≤
      (4 + 8 * Real.pi) * C_pnt * P / (Real.log P) ^ A_sub := by
  set F : ℝ := |N| / P + |M| / P ^ j; set A_pnt : ℝ := B_thresh + A_sub + 2
  have hP_pos : 0 < P := (by linarith); have hlogP_pos : 0 < Real.log P := (by linarith)
  let φ : ℝ → ℝ := fun t => N / t + M / t ^ j
  let φ' : ℝ → ℝ := fun t => -(N / t ^ 2) - (j : ℝ) * M / t ^ (j + 1)
  let g : ℝ → ℂ := fun t => eChar (φ t)
  let g' : ℝ → ℂ := fun t => 2 * Real.pi * Complex.I * (φ' t : ℂ) * eChar (φ t)
  have hφ_deriv : ∀ t ∈ Set.Icc P x, HasDerivAt φ (φ' t) t := fun t ht => by
    have ht_pos : 0 < t := hP_pos.trans_le ht.1
    exact (((hasDerivAt_const t N).div (hasDerivAt_id t) ht_pos.ne').congr_deriv
      (by simp only [id_eq]; ring : _ = -(N / t ^ 2))).add
      (((hasDerivAt_const t M).div (hasDerivAt_pow j t)
        (pow_ne_zero j ht_pos.ne')).congr_deriv (by
        have hpow : t ^ j * t ^ j = t ^ (j - 1) * t ^ (j + 1) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        field_simp [ht_pos.ne']; linear_combination -(M * (j : ℝ)) * hpow.symm) :
        HasDerivAt (fun s : ℝ => M / s ^ j) (-((j : ℝ) * M / t ^ (j + 1))) t) |>.congr_deriv
      (by simp only [φ']; ring)
  rw [sum_Ioc_vonMangoldt_mul_sub_integral_eq hP_pos.le hPx (fun t ht => hasDerivAt_eChar_comp
    (hφ_deriv t ht)) ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_const.div (continuousOn_id.pow 2) fun _ ht => pow_ne_zero 2
        (hP_pos.trans_le ht.1).ne').neg.sub (continuousOn_const.div (continuousOn_id.pow (j + 1))
        fun _ ht => pow_ne_zero (j + 1) (hP_pos.trans_le ht.1).ne')))).mul
      (continuousOn_eChar_phase hP_pos))]
  have hpsi_t : ∀ t ∈ Set.Icc P x, |ψ t - t| ≤ 2 * C_pnt * P / (Real.log P) ^ A_pnt := fun t ht =>
    (hPNT_bd t (hP2.trans ht.1)).trans ((div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
      (ht.2.trans hx2P) hC_pnt.le) (Real.rpow_pos_of_pos hlogP_pos _) (Real.rpow_le_rpow
        hlogP_pos.le (Real.log_le_log hP_pos ht.1) (by positivity))).trans_eq (by ring))
  have hb_end : ∀ t ∈ Set.Icc P x,
      ‖g t * ((ψ t - t : ℝ) : ℂ)‖ ≤ 2 * C_pnt * P / (Real.log P) ^ A_sub := fun t ht => by
    rw [norm_mul, norm_eChar, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (hpsi_t t ht).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hlogP1 (by simp only [A_pnt]; linarith)))
  have hj_le_2log : (j : ℝ) ≤ 2 * Real.log P :=
    (by nlinarith [Real.one_le_sqrt.mpr hlogP1, Real.mul_self_sqrt hlogP_pos.le])
  have hg'_bd : ∀ t ∈ Set.Icc P x, ‖g' t‖ ≤ 4 * Real.pi * Real.log P * F / P := fun t ht => by
    have ht_pos : 0 < t := hP_pos.trans_le ht.1
    have h1 : |-(N / t ^ 2)| ≤ (j : ℝ) * (|N| / P) / P := by
      rw [abs_neg, abs_div, abs_of_pos (pow_pos ht_pos 2)]
      exact ((div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hP_pos 2) (pow_le_pow_left₀
        hP_pos.le ht.1 2)).trans_eq (by rw [sq, ← div_div])).trans (div_le_div_of_nonneg_right
          (le_mul_of_one_le_left (by positivity) (by exact_mod_cast (by omega : 1 ≤ j))) hP_pos.le)
    have h2 : |(j : ℝ) * M / t ^ (j + 1)| ≤ (j : ℝ) * (|M| / P ^ j) / P := by
      rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (pow_pos ht_pos (j + 1))]
      exact (div_le_div_of_nonneg_left (by positivity) (pow_pos hP_pos (j + 1))
        (pow_le_pow_left₀ hP_pos.le ht.1 (j + 1))).trans_eq (by rw [pow_succ]; ring)
    have hφ' : |φ' t| ≤ (2 * Real.log P) * F / P := ((abs_sub _ _).trans (add_le_add h1 h2)).trans
      ((by simp only [F]; ring : (j : ℝ) * (|N| / P) / P + (j : ℝ) * (|M| / P ^ j) / P =
        (j : ℝ) * F / P) ▸ by gcongr)
    exact (by simp [g', abs_of_pos Real.pi_pos, norm_eChar] : ‖g' t‖ = 2 * Real.pi * |φ' t|).symm ▸
      (mul_le_mul_of_nonneg_left hφ' (by positivity)).trans_eq (by ring)
  have hint_bd : ‖∫ t in P..x, g' t * ((ψ t - t : ℝ) : ℂ)‖ ≤
      8 * Real.pi * C_pnt * P / (Real.log P) ^ A_sub :=
    (norm_integral_le_of_norm_le_const (C := 8 * Real.pi * C_pnt / (Real.log P) ^ A_sub)
      fun t ht => by
      rw [Set.uIoc_of_le hPx] at ht; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hpow_add : Real.log P * (Real.log P) ^ B_thresh / (Real.log P) ^ A_pnt ≤
          1 / (Real.log P) ^ A_sub := by
        rw [mul_comm, ← Real.rpow_add_one hlogP_pos.ne', div_le_div_iff₀ (by positivity)
          (by positivity), one_mul, ← Real.rpow_add hlogP_pos]
        exact Real.rpow_le_rpow_of_exponent_le hlogP1 (by simp only [A_pnt]; linarith)
      exact ((mul_le_mul (hg'_bd t (Set.Ioc_subset_Icc_self ht)) (hpsi_t t
        (Set.Ioc_subset_Icc_self ht)) (abs_nonneg _) (by positivity)).trans_eq (by
          field_simp [hP_pos.ne']; ring :
          _ = 8 * Real.pi * C_pnt * (Real.log P * F / (Real.log P) ^ A_pnt))
        ).trans <| ((by gcongr : _ ≤ 8 * Real.pi * C_pnt * (Real.log P * (Real.log P) ^ B_thresh /
          (Real.log P) ^ A_pnt)).trans (by
            simpa [div_eq_mul_inv, mul_assoc] using
              mul_le_mul_of_nonneg_left hpow_add (by positivity : 0 ≤ 8 * Real.pi * C_pnt)))).trans
      (by rw [abs_of_nonneg (sub_nonneg.mpr hPx)]; exact (mul_le_mul_of_nonneg_left
        (by linarith : x - P ≤ P) (by positivity)).trans_eq (by ring))
  linarith [(norm_sub_le _ _).trans (add_le_add (norm_sub_le (g x * ((ψ x - x : ℝ) : ℂ))
      (g P * ((ψ P - P : ℝ) : ℂ))) (le_refl ‖∫ t in P..x, g' t * ((ψ t - t : ℝ) : ℂ)‖)),
    hb_end x ⟨hPx, le_rfl⟩, hb_end P ⟨le_rfl, hPx⟩,
    show 2 * C_pnt * P / (Real.log P) ^ A_sub + 2 * C_pnt * P / (Real.log P) ^ A_sub +
      8 * Real.pi * C_pnt * P / (Real.log P) ^ A_sub =
      (4 + 8 * Real.pi) * C_pnt * P / (Real.log P) ^ A_sub by ring]
private lemma prop1_12_i_type_I_inner {ε' K₁ P x N M C_I A_I : ℝ} {j m : ℕ}
    (S : ShortParams ε' K₁ P x N M j) (h42 : Prop42Bound C_I ε' A_I K₁) (hC_I : 0 < C_I)
    (hA_I : 1 ≤ A_I) (hm1 : 1 ≤ m) (hm_le : (m : ℝ) ≤ P ^ ((2 : ℝ) / 3))
    {t : ℝ} (ht : t ∈ Set.Icc (P / (m : ℝ)) (x / (m : ℝ))) :
    ‖∑ k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊t⌋₊,
        eChar (N / ((m * k : ℕ) : ℝ) + M / ((m * k : ℕ) : ℝ) ^ j)‖ ≤
      C_I * (P / (m : ℝ)) * prop42Rhs A_I P (|N| / P + |M| / P ^ j) := by
  have hP_pos := S.P_pos; have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := (by exact_mod_cast hm1)
  have hm_pos : (0 : ℝ) < (m : ℝ) := (by linarith)
  have hX_lo : P ^ ((1 : ℝ) / 4) ≤ P / (m : ℝ) := (Real.rpow_le_rpow_of_exponent_le
    (by linarith [S.hP]) (by norm_num : (1 : ℝ) / 4 ≤ 1 / 3)).trans ((le_div_iff₀ hm_pos).mpr <|
      (mul_le_mul_of_nonneg_left hm_le (by positivity)).trans_eq
        (by rw [← Real.rpow_add hP_pos]; norm_num))
  rw [show (∑ k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊t⌋₊,
      eChar (N / ((m * k : ℕ) : ℝ) + M / ((m * k : ℕ) : ℝ) ^ j)) =
      ∑ k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊t⌋₊, eChar ((N / m) / k + (M / (m : ℝ) ^ j) / k ^ j) from
      Finset.sum_congr rfl fun k _ => by congr 1; simp [Nat.cast_mul, mul_pow, div_div],
    ← show |N / (m : ℝ)| / (P / m) + |M / (m : ℝ) ^ j| / (P / m) ^ j = |N| / P + |M| / P ^ j by
      simp only [abs_div, abs_of_pos hm_pos, abs_of_pos (pow_pos hm_pos j), div_pow]
      field_simp [hP_pos.ne', hm_pos.ne']]
  exact S.prop42_at_scale h42 hC_I hA_I hX_lo (div_le_self hP_pos.le hm_ge1) le_rfl
    (ht.2.trans ((div_le_div_of_nonneg_right S.hx_short hm_pos.le).trans_eq (by ring)))
    (by rw [abs_div, abs_of_pos hm_pos]; exact div_le_self (abs_nonneg _) hm_ge1)
    (by rw [abs_div, abs_of_pos (pow_pos hm_pos j)]
        exact div_le_self (abs_nonneg _) (one_le_pow₀ hm_ge1))
/-! ## Type II Estimates via Cauchy–Schwarz and Shorter-than-Dyadic Partition -/
private lemma type_II_M_lb {P M M_r N_s δ : ℝ} {j k k' : ℕ} (hP_pos : 0 < P) (hMr_pos : 0 < M_r)
    (hNs_pos : 0 < N_s) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hpow2 : (1 + δ) ^ (2 * j) ≤ 2)
    (hj1 : 1 ≤ j) (hMN_hi : M_r * N_s ≤ (1 + δ) * P) (hk_pos : 0 < k) (hk'_pos : 0 < k')
    (hk_le : (k : ℝ) ≤ (1 + δ) * N_s) (hk'_le : (k' : ℝ) ≤ (1 + δ) * N_s) :
    (1 / 8) * ((natDist k k' : ℝ) / N_s) * (|M| / P ^ j) ≤
      |M * (1 / (k : ℝ) ^ j - 1 / (k' : ℝ) ^ j)| / M_r ^ j := by
  wlog hkk' : k ≤ k' generalizing k k'
  · rw [show natDist k k' = natDist k' k by simp only [natDist]; omega,
      abs_mul, abs_sub_comm (1 / (k : ℝ) ^ j), ← abs_mul]
    exact this hk'_pos hk_pos hk'_le hk_le (by omega)
  have hd : (natDist k k' : ℝ) = (k' : ℝ) - (k : ℝ) := by
    simp [natDist, Nat.sub_eq_zero_of_le hkk', Nat.cast_sub hkk']
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk_pos
  have hk'0 : (0 : ℝ) < k' := by exact_mod_cast hk'_pos
  have hkk'_r : (k : ℝ) ≤ k' := Nat.cast_le.mpr hkk'
  have hMk'_pow : (M_r * (k' : ℝ)) ^ j ≤ 2 * P ^ j :=
    (pow_le_pow_left₀ (by positivity) (by nlinarith) j).trans <|
      (by rw [mul_pow, ← pow_mul] : ((1 + δ) ^ 2 * P) ^ j = (1 + δ) ^ (2 * j) * P ^ j).trans_le
        (mul_le_mul_of_nonneg_right hpow2 (by positivity))
  have hden : (k : ℝ) * (M_r * (k' : ℝ)) ^ j ≤ 8 * N_s * P ^ j := by
    have := mul_le_mul (hk_le.trans (by nlinarith) : (k : ℝ) ≤ 2 * N_s) hMk'_pow (by positivity)
      (by positivity)
    nlinarith [pow_pos hP_pos j]
  have hpow_diff := hd ▸ pow_sub_pow_ge hk0.le hkk'_r hj1
  rw [show |M * (1 / (k : ℝ) ^ j - 1 / (k' : ℝ) ^ j)| / M_r ^ j =
      |M| * ((k' : ℝ) ^ j - (k : ℝ) ^ j) / ((k : ℝ) ^ j * (M_r * (k' : ℝ)) ^ j) by
    rw [show 1 / (k : ℝ) ^ j - 1 / (k' : ℝ) ^ j =
        ((k' : ℝ) ^ j - (k : ℝ) ^ j) / ((k : ℝ) ^ j * (k' : ℝ) ^ j) by
      field_simp [hk0.ne', hk'0.ne'], abs_mul, abs_div,
      abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hk0.le hkk'_r j)),
      abs_of_pos (mul_pos (pow_pos hk0 j) (pow_pos hk'0 j)), mul_pow]; ring]
  calc (1 / 8) * ((natDist k k' : ℝ) / N_s) * (|M| / P ^ j)
      = |M| * (natDist k k' : ℝ) / (8 * N_s * P ^ j) := by ring
    _ ≤ |M| * (natDist k k' : ℝ) / ((k : ℝ) * (M_r * (k' : ℝ)) ^ j) := by gcongr
    _ = |M| * ((natDist k k' : ℝ) * (k : ℝ) ^ (j - 1)) / ((k : ℝ) ^ j * (M_r * (k' : ℝ)) ^ j) := by
        rw [show (k : ℝ) ^ j = (k : ℝ) * (k : ℝ) ^ (j - 1) by
          rw [← pow_succ', show (j - 1) + 1 = j by omega]]; field_simp [hk0.ne']
    _ ≤ _ := by gcongr
private lemma prop1_12_i_type_II_offdiag {ε' K₁ P x N M C_II A_II M_r N_s δ : ℝ} {j k k' : ℕ}
    (S : ShortParams ε' K₁ P x N M j) (h42 : Prop42Bound C_II ε' A_II K₁)
    (hC_II : 0 < C_II) (hA_II : 1 ≤ A_II) (hδ0 : 0 < δ) (hδ_eq : δ = ((Real.log P) ^ (100 : ℕ))⁻¹)
    (hδ1 : δ ≤ 1) (hpow2 : (1 + δ) ^ (2 * j) ≤ 2) (hMr_lo : P ^ ((1 : ℝ) / 4) ≤ M_r)
    (hMr_hi : M_r ≤ P) (hNs_pos : 0 < N_s) (hMN_hi : M_r * N_s ≤ (1 + δ) * P)
    (hF_pos : 0 < |N| / P + |M| / P ^ j) (hk : k ∈ Finset.Ioc ⌊N_s⌋₊ ⌊(1 + δ) * N_s⌋₊)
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
  have hP_pos := S.P_pos; have hlogP_pos := S.logP_pos; have hx_nn : 0 ≤ x := (by linarith [S.hPx])
  have hMr_pos : 0 < M_r := (by norm_num : (0 : ℝ) < 2).trans_le (S.rpow_quarter_ge2.trans hMr_lo)
  have hk_pos : 0 < k := (by have := (Finset.mem_Ioc.mp hk).1; omega)
  have hk'_pos : 0 < k' := (by have := (Finset.mem_Ioc.mp hk').1; omega)
  have hk_le : (k : ℝ) ≤ (1 + δ) * N_s :=
    (Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2).trans (Nat.floor_le (by positivity))
  have hk'_le : (k' : ℝ) ≤ (1 + δ) * N_s :=
    (Nat.cast_le.mpr (Finset.mem_Ioc.mp hk').2).trans (Nat.floor_le (by positivity))
  set α : ℝ := max M_r (max (P / k) (P / k'))
  set β : ℝ := min ((1 + δ) * M_r) (min (x / k) (x / k'))
  set N' : ℝ := N * (1 / k - 1 / k'); set M' : ℝ := M * (1 / (k : ℝ) ^ j - 1 / (k' : ℝ) ^ j)
  rw [show (Finset.Ioc ⌊M_r⌋₊ ⌊(1 + δ) * M_r⌋₊).filter
        (fun m => (⌊P⌋₊ < m * k ∧ m * k ≤ ⌊x⌋₊) ∧ (⌊P⌋₊ < m * k' ∧ m * k' ≤ ⌊x⌋₊)) =
      Finset.Ioc ⌊α⌋₊ ⌊β⌋₊ by
    ext m; simp only [Finset.mem_filter, Finset.mem_Ioc, α, β, Nat.floor_mono.map_max,
      Nat.floor_mono.map_min, max_lt_iff, le_min_iff]
    rw [mul_comm m k, floor_lt_mul_iff_floor_div_lt hP_pos.le hk_pos,
      mul_le_floor_iff_le_floor_div hx_nn hk_pos, mul_comm m k',
      floor_lt_mul_iff_floor_div_lt hP_pos.le hk'_pos,
      mul_le_floor_iff_le_floor_div hx_nn hk'_pos]; tauto,
    show (∑ m ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, eChar ((N / ((m * k : ℕ) : ℝ) + M / ((m * k : ℕ) : ℝ) ^ j) -
        (N / ((m * k' : ℕ) : ℝ) + M / ((m * k' : ℕ) : ℝ) ^ j))) =
      ∑ m ∈ Finset.Ioc ⌊α⌋₊ ⌊β⌋₊, eChar (N' / m + M' / (m : ℝ) ^ j) from
      Finset.sum_congr rfl fun m _ => by congr 1; simp only [N', M', Nat.cast_mul, mul_pow]; ring]
  have h42_bd := S.prop42_at_scale h42 hC_II hA_II hMr_lo hMr_hi (α := α) (β := β) (le_max_left _ _)
    ((min_le_left _ _).trans_eq (by rw [hδ_eq]; ring))
    ((abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg N)
      (by simpa [pow_one] using abs_inv_pow_sub_inv_pow_le_one hk_pos hk'_pos 1)))
    ((abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg M)
      (abs_inv_pow_sub_inv_pow_le_one hk_pos hk'_pos j)))
  dsimp only [prop42Rhs] at h42_bd; simp only [← one_div] at h42_bd
  set d : ℝ := (natDist k k' : ℝ)
  have hd_pos : 0 < d := by
    dsimp only [d]; exact_mod_cast (by simp only [natDist]; omega : 0 < natDist k k')
  have hF'_lb : (1 / 8) * (d / N_s) * F ≤ 1 + (|N'| / M_r + |M'| / M_r ^ j) := by
    have hN'_lb : (1 / 8) * (d / N_s) * (|N| / P) ≤ |N'| / M_r := by
      dsimp only [d, N']
      simpa [pow_one, one_div] using type_II_M_lb (M := N) (j := 1) hP_pos hMr_pos hNs_pos
        hδ0.le hδ1 ((pow_le_pow_right₀ (by linarith [hδ0]) (by have := S.hj2; omega)).trans hpow2)
        le_rfl hMN_hi hk_pos hk'_pos hk_le hk'_le
    have hM'_lb := type_II_M_lb (M := M) hP_pos hMr_pos hNs_pos hδ0.le hδ1 hpow2
      (by have := S.hj2; omega) hMN_hi hk_pos hk'_pos hk_le hk'_le
    linarith [show (1 / 8) * (d / N_s) * F = (1 / 8) * (d / N_s) * (|N| / P) +
      (1 / 8) * (d / N_s) * (|M| / P ^ j) by simp only [F]; ring, hN'_lb, hM'_lb]
  have h8 : ((1 : ℝ) / 8) ^ (-((1 : ℝ) / 40)) ≤ 2 := by
    rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 : ℝ) / 40 ≤ 1 / 3)
      ).trans_eq (by rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num)]; norm_num)
  have hbase : ((1 / 8) * (d / N_s) * F) ^ (-(1 : ℝ) / 40) ≤
      2 * N_s ^ ((1 : ℝ) / 40) * F ^ (-(1 : ℝ) / 40) * d ^ (-(1 : ℝ) / 40) := by
    rw [Real.mul_rpow (by positivity) hF_pos.le, Real.mul_rpow (by norm_num) (by positivity),
      Real.div_rpow hd_pos.le hNs_pos.le, show -(1 : ℝ) / 40 = -((1 : ℝ) / 40) by ring,
      Real.rpow_neg hNs_pos.le, div_inv_eq_mul]
    calc ((1 : ℝ) / 8) ^ (-((1 : ℝ) / 40)) *
          (d ^ (-((1 : ℝ) / 40)) * N_s ^ ((1 : ℝ) / 40)) * F ^ (-((1 : ℝ) / 40))
        ≤ 2 * (d ^ (-((1 : ℝ) / 40)) * N_s ^ ((1 : ℝ) / 40)) * F ^ (-((1 : ℝ) / 40)) := by gcongr
      _ = 2 * N_s ^ ((1 : ℝ) / 40) * F ^ (-((1 : ℝ) / 40)) * d ^ (-((1 : ℝ) / 40)) := by ring
  dsimp only [N', M'] at hF'_lb
  refine h42_bd.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_nonpos (by positivity) hF'_lb (by norm_num : -(1 : ℝ) / 40 ≤ 0)).trans
      hbase) (by positivity)) le_rfl) (by positivity))
private lemma card_Ioc_short_le {X δ : ℝ} (hX : 0 ≤ X) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ((Finset.Ioc ⌊X⌋₊ ⌊(1 + δ) * X⌋₊).card : ℝ) ≤ 2 * X :=
  (Nat.cast_le.mpr (by rw [Nat.card_Ioc]; omega :
    (Finset.Ioc ⌊X⌋₊ ⌊(1 + δ) * X⌋₊).card ≤ ⌊(1 + δ) * X⌋₊)).trans
    ((Nat.floor_le (by positivity)).trans (by nlinarith))
private lemma prop1_12_i_type_II_block {ε' K₁ P x N M C_II A_II M_r N_s δ : ℝ} {j : ℕ}
    (S : ShortParams ε' K₁ P x N M j) (h42 : Prop42Bound C_II ε' A_II K₁) (hC_II : 0 < C_II)
    (hA_II : 1 ≤ A_II) (hδ0 : 0 < δ) (hδ_eq : δ = ((Real.log P) ^ (100 : ℕ))⁻¹) (hδ1 : δ ≤ 1)
    (hpow2 : (1 + δ) ^ (2 * j) ≤ 2) (hMr_lo : P ^ ((1 : ℝ) / 4) ≤ M_r)
    (hNs_lo : P ^ ((1 : ℝ) / 4) ≤ N_s) (hF_pos : 0 < |N| / P + |M| / P ^ j)
    (a b : ArithmeticFunction ℝ) (ha_bd : ∀ m, |a m| ≤ 1)
    (hb_bd : ∀ k, k ≤ ⌊x⌋₊ → |b k| ≤ Real.log (2 * P)) :
    let F := |N| / P + |M| / P ^ j; let I_m := Finset.Ioc ⌊M_r⌋₊ ⌊(1 + δ) * M_r⌋₊
    let I_k := Finset.Ioc ⌊N_s⌋₊ ⌊(1 + δ) * N_s⌋₊
    ‖∑ m ∈ I_m, (a m : ℂ) *
        ∑ k ∈ I_k.filter (fun k => k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊),
          (b k : ℂ) * eChar (N / ((m * k : ℕ) : ℝ) + M / ((m * k : ℕ) : ℝ) ^ j)‖ ^ 2 ≤
      32 * P ^ 2 * (Real.log P) ^ 2 * (4 / P ^ ((1 : ℝ) / 4) +
        32 * C_II * F ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_II + 1) +
        4 * C_II * (4 : ℝ) ^ A_II * (Real.log P) ^ (-A_II)) := by
  intro F I_m I_k
  have hP_pos := S.P_pos; have hlogP_pos := S.logP_pos; have hx_nn : 0 ≤ x := (by linarith [S.hPx])
  have hP14_ge2 := S.rpow_quarter_ge2; have hMr_pos : 0 < M_r := (by linarith)
  have hNs_pos : 0 < N_s := (by linarith); by_cases hMN_hi : M_r * N_s ≤ (1 + δ) * P
  swap
  · push Not at hMN_hi
    rw [Finset.sum_eq_zero fun m hm => by
      have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
      have hzero : I_k.filter (fun k => k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro k hk hmem
        have hmk_r : (m : ℝ) * k ≤ x := by
          simpa [Nat.cast_mul] using (Nat.cast_le.mpr
            ((mul_le_floor_iff_le_floor_div hx_nn hm_pos).mpr
              (Finset.mem_Ioc.mp hmem).2)).trans (Nat.floor_le hx_nn)
        linarith [mul_lt_mul'' ((Nat.lt_floor_add_one M_r).trans_le (by
          exact_mod_cast (Finset.mem_Ioc.mp hm).1 : (⌊M_r⌋₊ + 1 : ℝ) ≤ m)) ((Nat.lt_floor_add_one
          N_s).trans_le (by exact_mod_cast (Finset.mem_Ioc.mp hk).1 : (⌊N_s⌋₊ + 1 : ℝ) ≤ k))
          hMr_pos.le hNs_pos.le, (S.hx_short.trans_eq (by rw [hδ_eq]; ring) : x ≤ (1 + δ) * P)]
      rw [hzero, Finset.sum_empty, mul_zero], norm_zero, sq, mul_zero]
    positivity
  have hMr_hi : M_r ≤ P := (by nlinarith); let φ : ℕ → ℝ := fun n => N / n + M / (n : ℝ) ^ j
  let ind : ℕ → ℕ → Prop := fun m k => ⌊P⌋₊ < m * k ∧ m * k ≤ ⌊x⌋₊
  have hind_iff : ∀ m ∈ I_m, ∀ k,
      k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊ ↔ ind m k := fun m hm k => by
    have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
    simp only [Finset.mem_Ioc, ind, floor_lt_mul_iff_floor_div_lt hP_pos.le hm_pos,
      mul_le_floor_iff_le_floor_div hx_nn hm_pos]
  let g : ℕ → ℕ → ℂ := fun m k => if ind m k then (b k : ℂ) * eChar (φ (m * k)) else 0
  have hIm_card := card_Ioc_short_le hMr_pos.le hδ0.le hδ1
  have hIk_card := card_Ioc_short_le hNs_pos.le hδ0.le hδ1
  have hCS : ‖∑ m ∈ I_m, (a m : ℂ) * ∑ k ∈ I_k.filter (fun k => k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊
        ⌊x / (m : ℝ)⌋₊), (b k : ℂ) * eChar (φ (m * k))‖ ^ 2 ≤
      (I_m.card : ℝ) * ∑ m ∈ I_m, ‖∑ k ∈ I_k, g m k‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum
      (g := fun m => ‖∑ k ∈ I_k, g m k‖) fun m hm => by
        rw [Finset.sum_filter, show (∑ k ∈ I_k, if k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊
          then (b k : ℂ) * eChar (φ (m * k)) else 0) = ∑ k ∈ I_k, g m k from Finset.sum_congr rfl
          fun k _ => by simp only [g, hind_iff m hm k], norm_mul, Complex.norm_real,
          Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (ha_bd m))) 2).trans
      (sq_sum_le_card_mul_sum_sq (s := I_m) (f := fun m => ‖∑ k ∈ I_k, g m k‖))
  have hlog2P_le := log_le_two_log (P := P) (x := 2 * P) (by linarith [S.hP]) (by positivity)
    (by linarith)
  let X_sum : ℕ → ℕ → ℂ := fun k k' =>
    ∑ m ∈ I_m.filter (fun m => ind m k ∧ ind m k'), eChar (φ (m * k) - φ (m * k'))
  have hexpand : ∑ m ∈ I_m, ‖∑ k ∈ I_k, g m k‖ ^ 2 ≤
      4 * (Real.log P) ^ 2 * ∑ k ∈ I_k, ∑ k' ∈ I_k, ‖X_sum k k'‖ := by
    have heq_re : ∑ m ∈ I_m, ‖∑ k ∈ I_k, g m k‖ ^ 2 =
        (∑ k ∈ I_k, ∑ k' ∈ I_k, (b k : ℂ) * (b k' : ℂ) * X_sum k k').re := by
      rw [Finset.sum_congr rfl fun m _ => norm_sq_sum_eq_re_double_sum I_k (g m), ← Complex.re_sum]
      congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k' _ => ?_
      simp only [X_sum, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases h1 : ind m k <;> by_cases h2 : ind m k' <;>
        (simp [g, h1, h2, star_mul', star_eChar, Complex.conj_ofReal, sub_eq_add_neg, eChar_add];
          try ring)
    rw [heq_re]; refine (Complex.re_le_norm _).trans <|
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)).trans ?_
    refine (Finset.sum_le_sum (g := fun k => (4 * (Real.log P) ^ 2) * ∑ k' ∈ I_k, ‖X_sum k k'‖)
      fun k _ => (Finset.sum_le_sum fun k' _ => ?_).trans_eq (Finset.mul_sum ..).symm).trans_eq
      (Finset.mul_sum ..).symm
    by_cases hne : (I_m.filter (fun m => ind m k ∧ ind m k')).Nonempty
    · obtain ⟨m₀, hm₀⟩ := hne; have hm₀_m := Finset.mem_filter.mp hm₀
      have hpos : 0 < m₀ := by have := (Finset.mem_Ioc.mp hm₀_m.1).1; omega
      have hbk := (hb_bd k (le_trans (Nat.le_mul_of_pos_left k hpos) hm₀_m.2.1.2)).trans hlog2P_le
      have hbk' := (hb_bd k' (le_trans (Nat.le_mul_of_pos_left k' hpos) hm₀_m.2.2.2)).trans
        hlog2P_le
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg (b k), abs_nonneg (b k')])
        (norm_nonneg _)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [X_sum, hne]
  have hinner_k : ∀ k ∈ I_k, ∑ k' ∈ I_k, ‖X_sum k k'‖ ≤ 2 * M_r + C_II * M_r *
      (16 * N_s * F ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_II + 1) +
        2 * N_s * (4 : ℝ) ^ A_II * (Real.log P) ^ (-A_II)) := fun k hk => by
    have hdiag : ‖X_sum k k‖ ≤ 2 * M_r := by
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_eChar _).le)).trans ?_
      simpa using (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hIm_card
    have hdist_sum : ∑ k' ∈ I_k.filter (fun k' => k' ≠ k),
        ((natDist k k' : ℝ) ^ (-(1 : ℝ) / 40)) ≤ 8 * N_s ^ ((39 : ℝ) / 40) := by
      rw [show -(1 : ℝ) / 40 = -((1 : ℝ) / 40) by ring]
      refine (sum_dist_rpow_neg_le (s := I_k) (D := ⌊(1 + δ) * N_s⌋₊) (k := k) (c := (1 : ℝ) / 40)
        (fun _ hn => (Finset.mem_Ioc.mp hn).2) (Finset.mem_Ioc.mp hk).2
        (by norm_num) (by norm_num)).trans ?_
      have hpow_D : ((⌊(1 + δ) * N_s⌋₊ : ℝ)) ^ ((39 : ℝ) / 40) ≤ 2 * N_s ^ ((39 : ℝ) / 40) :=
        (Real.rpow_le_rpow (Nat.cast_nonneg _) ((Nat.floor_le (by positivity)).trans
          (by nlinarith) : (⌊(1 + δ) * N_s⌋₊ : ℝ) ≤ 2 * N_s) (by norm_num)).trans <| by
          rw [Real.mul_rpow zero_le_two hNs_pos.le]
          exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (by norm_num)).trans_eq (Real.rpow_one 2)) (by positivity)
      rw [show (1 : ℝ) - 1 / 40 = 39 / 40 by norm_num]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_D zero_le_two)
        (by norm_num)).trans (by linarith [show 0 ≤ N_s ^ ((39 : ℝ) / 40) by positivity])
    have hoff : ∑ k' ∈ I_k.filter (fun k' => k' ≠ k), ‖X_sum k k'‖ ≤ C_II * M_r *
        (16 * N_s * F ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_II + 1) +
          2 * N_s * (4 : ℝ) ^ A_II * (Real.log P) ^ (-A_II)) :=
      (Finset.sum_le_sum (g := fun k' => (C_II * M_r * (2 * N_s ^ ((1 : ℝ) / 40) *
          F ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_II + 1))) *
          ((natDist k k' : ℝ) ^ (-(1 : ℝ) / 40)) + C_II * M_r * ((4 : ℝ) ^ A_II *
          (Real.log P) ^ (-A_II))) fun k' hk' => (prop1_12_i_type_II_offdiag S h42 hC_II hA_II hδ0
        hδ_eq hδ1 hpow2 hMr_lo hMr_hi hNs_pos hMN_hi hF_pos hk (Finset.mem_filter.mp hk').1
        (Finset.mem_filter.mp hk').2.symm).trans_eq (by dsimp only [F]; ring)).trans <| by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        refine (add_le_add (mul_le_mul_of_nonneg_left hdist_sum (by positivity))
          (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans
            hIk_card) (by positivity))).trans_eq ?_
        have hNs_pow : N_s ^ ((1 : ℝ) / 40) * N_s ^ ((39 : ℝ) / 40) = N_s := by
          rw [← Real.rpow_add hNs_pos]; norm_num
        linear_combination (16 * C_II * M_r * F ^ (-(1 : ℝ) / 40) *
          (Real.log P) ^ (150 * A_II + 1)) * hNs_pow
    rw [← Finset.sum_filter_add_sum_filter_not I_k (fun k' => k' = k), Finset.filter_eq' I_k k,
      if_pos hk, Finset.sum_singleton]; exact add_le_add hdiag hoff
  set Q : ℝ := 4 / P ^ ((1 : ℝ) / 4) + 32 * C_II * F ^ (-(1 : ℝ) / 40) *
    (Real.log P) ^ (150 * A_II + 1) + 4 * C_II * (4 : ℝ) ^ A_II * (Real.log P) ^ (-A_II)
  have hdouble : ∑ k ∈ I_k, ∑ k' ∈ I_k, ‖X_sum k k'‖ ≤ M_r * N_s ^ 2 * Q := by
    have hinv := one_div_le_one_div_of_le (by positivity) hNs_lo
    have hdiag_Ns : 4 * M_r * N_s ≤ M_r * N_s ^ 2 * (4 / P ^ ((1 : ℝ) / 4)) :=
      (by field_simp [hNs_pos.ne'] : 4 * M_r * N_s = M_r * N_s ^ 2 * (4 * (1 / N_s))).symm ▸
        ((by gcongr : M_r * N_s ^ 2 * (4 * (1 / N_s)) ≤
          M_r * N_s ^ 2 * (4 * (1 / P ^ ((1 : ℝ) / 4))))).trans_eq (by ring)
    linarith only [(Finset.sum_le_sum hinner_k).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]),
      mul_le_mul_of_nonneg_right hIk_card (by positivity : 0 ≤ 2 * M_r + C_II * M_r *
        (16 * N_s * F ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_II + 1) +
          2 * N_s * (4 : ℝ) ^ A_II * (Real.log P) ^ (-A_II))),
      (by simp only [Q]; ring : (2 * N_s) * (2 * M_r + C_II * M_r * (16 * N_s *
        F ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_II + 1) + 2 * N_s * (4 : ℝ) ^ A_II *
        (Real.log P) ^ (-A_II))) = 4 * M_r * N_s + M_r * N_s ^ 2 * Q -
        M_r * N_s ^ 2 * (4 / P ^ ((1 : ℝ) / 4))), hdiag_Ns]
  have hMN_sq : M_r ^ 2 * N_s ^ 2 ≤ 4 * P ^ 2 := by
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) (hMN_hi.trans
      (by nlinarith only [hδ1, hP_pos] : (1 + δ) * P ≤ 2 * P)) 2).trans_eq (by ring)
  have hQ_nn : 0 ≤ Q := (by positivity)
  exact hCS.trans ((mul_le_mul hIm_card (hexpand.trans (mul_le_mul_of_nonneg_left hdouble
    (by positivity))) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans <|
    ((by rw [show (2 * M_r) * (4 * (Real.log P) ^ 2 * (M_r * N_s ^ 2 * Q)) =
        8 * (M_r ^ 2 * N_s ^ 2) * (Real.log P) ^ 2 * Q by ring]; gcongr :
      (2 * M_r) * (4 * (Real.log P) ^ 2 * (M_r * N_s ^ 2 * Q)) ≤
        8 * (4 * P ^ 2) * (Real.log P) ^ 2 * Q).trans_eq (by ring)))
private lemma prop1_12_i_type_II {ε' K₁ P x N M C_II A_sub : ℝ} {j y : ℕ}
    (S : ShortParams ε' K₁ P x N M j) (h42 : Prop42Bound C_II ε' (2 * A_sub + 406) K₁)
    (hC_II : 0 < C_II) (hA_sub : 1 ≤ A_sub)
    (hpow2 : (1 + ((Real.log P) ^ (100 : ℕ))⁻¹) ^ (2 * j) ≤ 2)
    (hP_diag : (Real.log P) ^ (2 * A_sub + 406) ≤ P ^ ((1 : ℝ) / 4))
    (hy_eq : y = ⌊P ^ ((1 : ℝ) / 3)⌋₊)
    (hF_large : (Real.log P) ^ (12100 * A_sub + 2500000) < |N| / P + |M| / P ^ j) :
    ‖∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊x⌋₊,
        (((moebiusGt y * (vonMangoldtGt y * (ζ : ArithmeticFunction ℝ))) n : ℝ) : ℂ) *
          eChar (N / (n : ℝ) + M / (n : ℝ) ^ j)‖ ≤
      250 * (4 + (36 * (4 : ℝ) ^ (2 * A_sub + 406) * C_II) + 1) * P / (Real.log P) ^ A_sub := by
  set A_II : ℝ := 2 * A_sub + 406; set F : ℝ := |N| / P + |M| / P ^ j
  set δ : ℝ := ((Real.log P) ^ (100 : ℕ))⁻¹
  have hP_pos := S.P_pos; have hlogP_ge2 := S.logP_ge2; have hlogP_pos := S.logP_pos
  have hx2P := S.x_le_two_P; have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hF_pos : 0 < F := lt_trans (by positivity) hF_large
  have hy_ge_P14 : P ^ ((1 : ℝ) / 4) ≤ (y : ℝ) := by
    have hP112 : (2 : ℝ) ≤ P ^ ((1 : ℝ) / 12) := (by rw [← Real.rpow_mul zero_le_two]; norm_num :
      (2 : ℝ) = ((2 : ℝ) ^ (12 : ℝ)) ^ ((1 : ℝ) / 12)).trans_le
      (Real.rpow_le_rpow (by positivity) (by norm_num; linarith [S.hP]) (by norm_num))
    have := (mul_le_mul_of_nonneg_right hP112 (by positivity : 0 ≤ P ^ ((1 : ℝ) / 4))).trans_eq
      (by rw [← Real.rpow_add hP_pos]; norm_num : _ = P ^ ((1 : ℝ) / 3))
    rw [hy_eq]; linarith [Nat.lt_floor_add_one (P ^ ((1 : ℝ) / 3)), S.rpow_quarter_ge2]
  have hy1 : 1 ≤ y :=
    (by exact_mod_cast (Real.one_le_rpow (by linarith [S.hP]) (by norm_num)).trans hy_ge_P14)
  let a := moebiusGt y; let b := vonMangoldtGt y * (ζ : ArithmeticFunction ℝ)
  let φ : ℕ → ℝ := fun n => N / (n : ℝ) + M / (n : ℝ) ^ j
  rw [sum_Ioc_type_ii hP_pos.le S.hPx a b (fun n => eChar (φ n))
    (fun _ hm => moebiusGt_eq_zero_of_le hm) (fun _ hk => vonMangoldtGt_mul_zeta_eq_zero_of_le hk)]
  set R : ℕ := ⌈2 * Real.log (2 * P + 1) / δ⌉₊ + 1; let u : ℕ → ℝ := fun r => (y : ℝ) * (1 + δ) ^ r
  have hx_le_uR := Nat.floor_mono
    (hx2P.trans (shorter_than_dyadic_cover hy1 (by linarith [S.hP]) hδ0 hδ1))
  have hu_mono : ∀ r < R, 0 ≤ u r ∧ u r ≤ u (r + 1) := fun r _ => ⟨by positivity, by
    simp only [u, pow_succ]; nlinarith [show 0 ≤ (y : ℝ) * (1 + δ) ^ r by positivity]⟩
  let blk : ℕ → ℕ → ℂ := fun r s => ∑ m ∈ Finset.Ioc ⌊u r⌋₊ ⌊(1 + δ) * u r⌋₊, (a m : ℂ) *
    ∑ k ∈ (Finset.Ioc ⌊u s⌋₊ ⌊(1 + δ) * u s⌋₊).filter
      (fun k => k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊), (b k : ℂ) * eChar (φ (m * k))
  rw [show (∑ m ∈ Finset.Ioc y ⌊x⌋₊, (a m : ℂ) * ∑ k ∈ (Finset.Ioc y ⌊x⌋₊).filter (fun k =>
        k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊), (b k : ℂ) * eChar (φ (m * k))) =
      ∑ m ∈ Finset.Ioc ⌊u 0⌋₊ ⌊u R⌋₊, (a m : ℂ) * ∑ k ∈ (Finset.Ioc ⌊u 0⌋₊ ⌊u R⌋₊).filter
        (fun k => k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊), (b k : ℂ) * eChar (φ (m * k)) by
      rw [show ⌊u 0⌋₊ = y by simp [u], ← Finset.sum_subset (Finset.Ioc_subset_Ioc_right hx_le_uR)]
      · refine Finset.sum_congr rfl fun m hm => ?_; congr 2; ext k
        have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
        simp only [Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h2.trans hx_le_uR⟩, h3⟩, fun ⟨⟨h1, _⟩, h3⟩ => ⟨⟨h1,
          le_trans (Nat.le_mul_of_pos_left k hm_pos) ((mul_le_floor_iff_le_floor_div
            (by linarith [S.P_pos, S.hPx]) hm_pos).mpr h3.2)⟩, h3⟩⟩
      · intro m hm hm_not; rw [Finset.mem_Ioc] at hm hm_not
        have hm_pos : (0 : ℝ) < m := (by exact_mod_cast (by omega : 0 < m))
        have hx_lt_m : x < m :=
          (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast (by omega : ⌊x⌋₊ < m))
        simp [(Nat.floor_eq_zero (R := ℝ)).mpr ((div_lt_one hm_pos).mpr hx_lt_m)],
    sum_Ioc_partition_mono u R hu_mono,
    Finset.sum_congr (g := fun r => ∑ s ∈ Finset.range R, blk r s) rfl fun r _ => by
      simp_rw [show ∀ m, (a m : ℂ) * ∑ k ∈ (Finset.Ioc ⌊u 0⌋₊ ⌊u R⌋₊).filter (fun k => k ∈
          Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊), (b k : ℂ) * eChar (φ (m * k)) =
        ∑ s ∈ Finset.range R, (a m : ℂ) * ∑ k ∈ (Finset.Ioc ⌊u s⌋₊ ⌊u (s + 1)⌋₊).filter
          (fun k => k ∈ Finset.Ioc ⌊P / (m : ℝ)⌋₊ ⌊x / (m : ℝ)⌋₊), (b k : ℂ) * eChar (φ (m * k))
        from fun m => by rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_filter,
          sum_Ioc_partition_mono u R hu_mono]; exact Finset.sum_congr rfl fun s _ =>
            (Finset.sum_filter _ _).symm]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ => by simp only [blk,
        show ∀ t, u (t + 1) = (1 + δ) * u t by intro t; simp only [u, pow_succ]; ring]]
  have hR_le : (R : ℝ) ≤ 5 * (Real.log P) ^ (101 : ℕ) := by
    have hceil : (⌈2 * Real.log (2 * P + 1) / δ⌉₊ : ℝ) < 4 * (Real.log P) ^ (101 : ℕ) + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg zero_le_two
        (Real.log_nonneg (by linarith [S.hP]))) hδ0.le)).trans_le <| by
        rw [show δ = ((Real.log P) ^ (100 : ℕ))⁻¹ from rfl, div_inv_eq_mul]
        nlinarith [log_le_two_log (P := P) (x := 2 * P + 1) (by linarith [S.hP]) (by linarith)
          le_rfl, show 0 ≤ (Real.log P) ^ (100 : ℕ) by positivity, show (2 : ℝ) * (2 * Real.log P)
          * (Real.log P) ^ (100 : ℕ) = 4 * (Real.log P) ^ (101 : ℕ) by ring]
    have h101 := hlogP_ge2.trans ((pow_one _).symm.trans_le (pow_le_pow_right₀ (by linarith)
      (by norm_num : 1 ≤ 101)))
    simp only [R, Nat.cast_add, Nat.cast_one]; linarith
  set B_const : ℝ := 4 + 36 * (4 : ℝ) ^ A_II * C_II + 1
  have hB_ge1 : 1 ≤ B_const :=
    (by simp only [B_const]; linarith [show 0 ≤ 4 + 36 * (4 : ℝ) ^ A_II * C_II by positivity])
  have hblk_bd : ∀ r ∈ Finset.range R, ∀ s ∈ Finset.range R,
      ‖blk r s‖ ≤ 10 * B_const * P / (Real.log P) ^ (A_sub + 202) := fun r _ s _ => by
    have hur : ∀ t, P ^ ((1 : ℝ) / 4) ≤ u t := fun t => hy_ge_P14.trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by linarith [hδ0])))
    have hsq := prop1_12_i_type_II_block S h42 hC_II (by simp only [A_II]; linarith) hδ0 rfl hδ1
      hpow2 (hur r) (hur s) hF_pos a b (fun m => abs_moebiusGt_le_one y m) fun k hk =>
        (abs_vonMangoldtGt_mul_zeta_le_log y k).trans <| by
          rcases Nat.eq_zero_or_pos k with rfl | hk_pos
          · simpa using Real.log_nonneg (by linarith [S.hP])
          · exact Real.log_le_log (by exact_mod_cast hk_pos)
              ((Nat.cast_le.mpr hk).trans ((Nat.floor_le (by linarith [S.hPx])).trans hx2P))
    have hterm1 : 4 / P ^ ((1 : ℝ) / 4) ≤ 4 * (Real.log P) ^ (-A_II) := by
      rw [Real.rpow_neg hlogP_pos.le, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hP_diag
    have hterm2 : 32 * C_II * F ^ (-(1 : ℝ) / 40) * (Real.log P) ^ (150 * A_II + 1) ≤
        32 * C_II * (Real.log P) ^ (-A_II) := by
      have hF_rpow : F ^ (-(1 : ℝ) / 40) ≤ (Real.log P) ^ (-(12100 * A_sub + 2500000) / 40) :=
        (Real.rpow_le_rpow_of_nonpos (by positivity) hF_large.le (by norm_num)).trans_eq
          (by rw [← Real.rpow_mul hlogP_pos.le]; congr 1; ring)
      rw [mul_assoc (32 * C_II)]; refine mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hF_rpow (by positivity)).trans ?_) (by positivity)
      rw [← Real.rpow_add hlogP_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by simp only [A_II]; linarith)
    have h4pow := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 4) (by linarith : 0 ≤ A_II)
    have hQ_le : 4 / P ^ ((1 : ℝ) / 4) + 32 * C_II * F ^ (-(1 : ℝ) / 40) * (Real.log P) ^
        (150 * A_II + 1) + 4 * C_II * (4 : ℝ) ^ A_II * (Real.log P) ^ (-A_II) ≤
        B_const * (Real.log P) ^ (-A_II) := by
      have : 32 * C_II ≤ 32 * (4 : ℝ) ^ A_II * C_II := by nlinarith
      nlinarith [show 0 ≤ (Real.log P) ^ (-A_II) by positivity, show B_const =
        4 + 36 * (4 : ℝ) ^ A_II * C_II + 1 from rfl]
    have hlog_comb : (Real.log P) ^ 2 * (Real.log P) ^ (-A_II) =
        1 / ((Real.log P) ^ (A_sub + 202)) ^ 2 := by
      rw [(by norm_cast : (Real.log P) ^ (2 : ℕ) = (Real.log P) ^ (2 : ℝ)), ← Real.rpow_add
        hlogP_pos, show ((Real.log P) ^ (A_sub + 202)) ^ (2 : ℕ) = (Real.log P) ^ (2 * (A_sub +
        202)) by rw [← Real.rpow_natCast, ← Real.rpow_mul hlogP_pos.le]; congr 1; norm_num; ring,
        one_div, ← Real.rpow_neg hlogP_pos.le]; congr 1; simp only [A_II]; ring
    have hsq_le : ‖blk r s‖ ^ 2 ≤ (10 * B_const * P / (Real.log P) ^ (A_sub + 202)) ^ 2 := by
      refine hsq.trans <| (mul_le_mul_of_nonneg_left hQ_le (by positivity)).trans ?_
      rw [show 32 * P ^ 2 * (Real.log P) ^ 2 * (B_const * (Real.log P) ^ (-A_II)) =
        32 * B_const * P ^ 2 * ((Real.log P) ^ 2 * (Real.log P) ^ (-A_II)) by ring, hlog_comb]
      have : 32 * B_const ≤ 100 * B_const ^ 2 := by nlinarith
      exact (by gcongr : 32 * B_const * P ^ 2 * (1 / ((Real.log P) ^ (A_sub + 202)) ^ 2) ≤
        100 * B_const ^ 2 * P ^ 2 * (1 / ((Real.log P) ^ (A_sub + 202)) ^ 2)).trans_eq (by ring)
    nlinarith only [hsq_le, norm_nonneg (blk r s),
      show 0 ≤ 10 * B_const * P / (Real.log P) ^ (A_sub + 202) by positivity]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)).trans <|
    ((Finset.sum_le_sum (g := fun _ => (R : ℝ) * (10 * B_const * P /
      (Real.log P) ^ (A_sub + 202))) fun r hr => (Finset.sum_le_sum fun s hs =>
        hblk_bd r hr s hs).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      ).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)).trans <|
    ((by gcongr : (R : ℝ) ^ 2 * (10 * B_const * P / (Real.log P) ^ (A_sub + 202)) ≤
      (5 * (Real.log P) ^ (101 : ℕ)) ^ 2 * (10 * B_const * P / (Real.log P) ^ (A_sub + 202)))
      ).trans_eq <| by
        have h202_ne : (Real.log P) ^ (202 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlogP_pos _).ne'
        rw [Real.rpow_add hlogP_pos, show (5 * (Real.log P) ^ (101 : ℕ)) ^ 2 =
            25 * (Real.log P) ^ (202 : ℕ) by ring,
          show (Real.log P) ^ (202 : ℕ) = (Real.log P) ^ (202 : ℝ) by norm_cast]
        field_simp [h202_ne]; ring
/-! ## Large-`F` Regime and Short-Interval Equidistribution -/
private lemma prop1_12_i_large_F {ε' K₁ P x N M C_I C_II A_sub : ℝ} {j : ℕ}
    (S : ShortParams ε' K₁ P x N M j) (h42_I : Prop42Bound C_I ε' (A_sub + 3) K₁)
    (h42_II : Prop42Bound C_II ε' (2 * A_sub + 406) K₁) (hC_I : 0 < C_I) (hC_II : 0 < C_II)
    (hA_sub : 1 ≤ A_sub) (hpow2 : (1 + ((Real.log P) ^ (100 : ℕ))⁻¹) ^ (2 * j) ≤ 2)
    (hP_diag : (Real.log P) ^ (2 * A_sub + 406) ≤ P ^ ((1 : ℝ) / 4))
    (hF_large : (Real.log P) ^ (12100 * A_sub + 2500000) < |N| / P + |M| / P ^ j) :
    ‖(∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊x⌋₊, (Λ n : ℂ) * eChar (N / (n : ℝ) + M / (n : ℝ) ^ j)) -
        ∫ t in P..x, eChar (N / t + M / t ^ j)‖ ≤
      largeC C_I C_II A_sub * P / (Real.log P) ^ A_sub := by
  set F : ℝ := |N| / P + |M| / P ^ j; set A_I : ℝ := A_sub + 3
  have hP_pos := S.P_pos; have hlogP_ge2 := S.logP_ge2; have hlogP_pos := S.logP_pos
  have hx2P := S.x_le_two_P; have hx_pos : 0 < x := hP_pos.trans_le S.hPx
  have hF_ge1 : 1 ≤ F := (Real.one_le_rpow (by linarith) (by positivity)).trans hF_large.le
  have hint_bd : ‖∫ t in P..x, eChar (N / t + M / t ^ j)‖ ≤ 40 * P / (Real.log P) ^ A_sub :=
    (norm_integral_eChar_phase_le hP_pos le_rfl S.hPx hx2P S.hj2 (by
      rw [show (P / x) ^ (j - 1) = ((x / P) ^ (j - 1))⁻¹ by rw [← inv_pow, inv_div], one_div]
      exact inv_anti₀ (by positivity) (((pow_le_pow_left₀ (by positivity)
        ((div_le_iff₀ hP_pos).mpr (S.hx_short.trans_eq (by ring))) (j - 1)).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (by omega))).trans hpow2))
      hF_ge1).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by
        rw [Real.le_sqrt (by positivity) (by linarith), sq, ← Real.rpow_add hlogP_pos]
        exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans hF_large.le))
  set y : ℕ := ⌊P ^ ((1 : ℝ) / 3)⌋₊
  have hy_le_P13 : (y : ℝ) ≤ P ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
  have hy2_le_P23 : ((y * y : ℕ) : ℝ) ≤ P ^ ((2 : ℝ) / 3) := by
    rw [Nat.cast_mul, show (2 : ℝ) / 3 = 1 / 3 + 1 / 3 by norm_num, Real.rpow_add hP_pos]
    exact mul_le_mul hy_le_P13 hy_le_P13 (Nat.cast_nonneg _) (by positivity)
  have hy_le_P23 := hy_le_P13.trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith [S.hP]) (by norm_num : (1 : ℝ) / 3 ≤ 2 / 3))
  let φ : ℕ → ℝ := fun n => N / n + M / (n : ℝ) ^ j
  let T : ArithmeticFunction ℝ → ℂ := fun f => ∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊x⌋₊, (f n : ℂ) * eChar (φ n)
  have hvaughan : T Λ = T (moebiusLe y * ArithmeticFunction.log) -
      T ((moebiusLe y * vonMangoldtLe y) * (ζ : ArithmeticFunction ℝ)) +
      T (moebiusGt y * (vonMangoldtGt y * (ζ : ArithmeticFunction ℝ))) := by
    simp only [T, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have h1 := hy_le_P13.trans_lt ((Real.rpow_lt_rpow_of_exponent_lt (by linarith [S.hP])
      (by norm_num : (1 : ℝ) / 3 < 1)).trans_eq (Real.rpow_one P))
    have h2 : P < n := (Nat.lt_floor_add_one P).trans_le
      (by exact_mod_cast (Finset.mem_Ioc.mp hn).1)
    rw [vaughan_identity_apply (y := y) (z := y) (by exact_mod_cast h1.trans h2)]; push_cast; ring
  have hTypeI_fac : (Real.log P) ^ 2 * prop42Rhs A_I P F ≤
      (1 + (4 : ℝ) ^ A_I) / (Real.log P) ^ A_sub := by
    dsimp only [prop42Rhs]
    have h1F : (1 + F) ^ (-(1 : ℝ) / 40) ≤ (Real.log P) ^ (-(12100 * A_sub + 2500000) / 40) :=
      (Real.rpow_le_rpow_of_nonpos (by positivity) (hF_large.le.trans (by linarith))
        (by norm_num)).trans_eq (by rw [← Real.rpow_mul hlogP_pos.le]; congr 1; ring)
    have h2eq : (Real.log P) ^ (2 : ℕ) = (Real.log P) ^ (2 : ℝ) := by norm_cast
    rw [mul_add, add_div]; refine add_le_add ?_ ?_
    · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1F (by positivity))
        (by positivity)).trans ?_
      rw [h2eq, ← mul_assoc, ← Real.rpow_add hlogP_pos, ← Real.rpow_add hlogP_pos,
        one_div, ← Real.rpow_neg hlogP_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by simp only [A_I]; linarith)
    · rw [h2eq, div_eq_mul_inv, ← Real.rpow_neg hlogP_pos.le, mul_left_comm,
        ← Real.rpow_add hlogP_pos]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith)
        (by simp only [A_I]; linarith)) (by positivity)
  have hP23_le : P ^ ((2 : ℝ) / 3) ≤ P := (Real.rpow_le_rpow_of_exponent_le (by linarith [S.hP])
    (by norm_num)).trans_eq (Real.rpow_one P)
  have hTI_log : ‖T (moebiusLe y * ArithmeticFunction.log)‖ ≤
      8 * C_I * (1 + (4 : ℝ) ^ A_I) * P / (Real.log P) ^ A_sub := by
    have hE_nn : 0 ≤ prop42Rhs A_I P F := by dsimp only [prop42Rhs, F]; positivity
    have h1 : ‖T (moebiusLe y * ArithmeticFunction.log)‖ ≤
        8 * C_I * P * (Real.log P) ^ 2 * prop42Rhs A_I P F := by
      dsimp only [T, φ]
      rw [sum_Ioc_dirichlet_mul_log (M_max := y) hP_pos.le S.hPx (moebiusLe y) _
        fun _ hm => moebiusLe_eq_zero_of_gt hm]
      refine (norm_sum_le _ _).trans <| ((Finset.sum_le_sum (s := Finset.Icc 1 y)
        (g := fun (m : ℕ) =>
          (4 * Real.log P * C_I * P * prop42Rhs A_I P F) * ((1 : ℝ) / (m : ℝ))) fun m hm => by
        obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
        have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := (by exact_mod_cast hm1)
        have hm_pos : (0 : ℝ) < (m : ℝ) := (by linarith)
        have hmP23 := (Nat.cast_le.mpr hm2).trans hy_le_P23
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hlog_xm := log_le_two_log (P := P) (x := x / (m : ℝ)) (by linarith [S.hP])
          (div_pos (by linarith [S.hPx]) hm_pos)
          ((div_le_self (by linarith [S.hPx]) hm_ge1).trans (by linarith [hx2P]))
        exact (mul_le_mul (abs_moebiusLe_le_one y m) (norm_sum_Ioc_mul_log_le ((one_le_div
          hm_pos).mpr (hmP23.trans hP23_le)) (div_le_div_of_nonneg_right S.hPx hm_pos.le)
          (M := C_I * (P / (m : ℝ)) * prop42Rhs A_I P F) (by dsimp only [prop42Rhs]; positivity)
          fun t ht => prop1_12_i_type_I_inner S h42_I hC_I (by simp only [A_I]; linarith) hm1
            hmP23 ht) (norm_nonneg _) zero_le_one).trans
          ((by gcongr : _ ≤ 1 * (2 * (2 * Real.log P) *
            (C_I * (P / (m : ℝ)) * prop42Rhs A_I P F))).trans_eq (by ring))).trans ?_)
      rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left (sum_inv_Icc_le_two_log S.hP
        (hy_le_P23.trans hP23_le)) (by dsimp only [prop42Rhs]; positivity)).trans_eq (by ring)
    exact (h1.trans_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hTypeI_fac
      (by positivity : 0 ≤ 8 * C_I * P)).trans_eq (by ring))
  have hTI : ‖T ((moebiusLe y * vonMangoldtLe y) * (ζ : ArithmeticFunction ℝ))‖ ≤
      4 * C_I * (1 + (4 : ℝ) ^ A_I) * P / (Real.log P) ^ A_sub := by
    have h1 : ‖T ((moebiusLe y * vonMangoldtLe y) * (ζ : ArithmeticFunction ℝ))‖ ≤
        4 * Real.log P * C_I * P * Real.log P * prop42Rhs A_I P F := by
      dsimp only [T, φ]
      rw [sum_Ioc_dirichlet_mul_zeta (M_max := y * y) hP_pos.le S.hPx
        (moebiusLe y * vonMangoldtLe y) _ fun _ hm => moebiusLe_mul_vonMangoldtLe_eq_zero_of_gt hm]
      refine (norm_sum_le _ _).trans <| ((Finset.sum_le_sum (s := Finset.Icc 1 (y * y))
        (g := fun (m : ℕ) => (2 * Real.log P * C_I * P * prop42Rhs A_I P F) * ((1 : ℝ) / (m : ℝ)))
        fun m hm => by
        obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := (by exact_mod_cast (by omega : 0 < m))
        have hmP23 := (Nat.cast_le.mpr hm2).trans hy2_le_P23
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul ((abs_moebiusLe_mul_vonMangoldtLe_le y y m).trans <|
            log_le_two_log (P := P) (x := m) (by linarith [S.hP]) (by exact_mod_cast hm1)
              (hmP23.trans (hP23_le.trans (by linarith))))
          (prop1_12_i_type_I_inner S h42_I hC_I (by simp only [A_I]; linarith) hm1 hmP23
            ⟨div_le_div_of_nonneg_right S.hPx hm_pos.le, le_rfl⟩)
          (norm_nonneg _) (by positivity)).trans_eq (by ring)).trans ?_)
      rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left (sum_inv_Icc_le_two_log S.hP
        (hy2_le_P23.trans hP23_le)) (by dsimp only [prop42Rhs]; positivity)).trans_eq (by ring)
    exact (h1.trans_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hTypeI_fac
      (by positivity : 0 ≤ 4 * C_I * P)).trans_eq (by ring))
  have hTII := prop1_12_i_type_II S h42_II hC_II hA_sub hpow2 hP_diag (y := y) rfl hF_large
  have htri : ‖T Λ‖ ≤ ‖T (moebiusLe y * ArithmeticFunction.log)‖ +
      ‖T ((moebiusLe y * vonMangoldtLe y) * (ζ : ArithmeticFunction ℝ))‖ +
      ‖T (moebiusGt y * (vonMangoldtGt y * (ζ : ArithmeticFunction ℝ)))‖ := by
    rw [hvaughan]
    exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  dsimp only [T, φ] at htri hTI_log hTI
  exact (norm_sub_le _ _).trans ((add_le_add (htri.trans (add_le_add (add_le_add hTI_log hTI)
    hTII)) hint_bd).trans_eq (by simp only [largeC, A_I]; ring))
private lemma prop1_12_i_short_interval (hPNT : StrongPNT) (hVin : VinogradovExpSum) :
    ∀ (ε' A_sub K₁ : ℝ), 0 < ε' → ε' ≤ 1 / 4 → 1 ≤ A_sub → 0 < K₁ →
      ∃ C_s P_s : ℝ, 0 < C_s ∧ 4096 ≤ P_s ∧ ∀ (P b N M : ℝ) (j : ℕ),
        P_s ≤ P → P ≤ b → b ≤ P + P / (Real.log P) ^ (100 : ℕ) →
        2 ≤ j → (j : ℝ) ≤ 2 * Real.sqrt (Real.log P) →
        |N| ≤ K₁ * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')) →
        |M| ≤ K₁ * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')) →
        ‖primeIntErr P b N M j‖ ≤ C_s * P / (Real.log P) ^ A_sub := by
  intro ε' A_sub K₁ hε' hε'4 hA_sub hK₁; set B_thresh : ℝ := 12100 * A_sub + 2500000
  obtain ⟨C_pnt, hC_pnt, hPNT_bd⟩ := hPNT (B_thresh + A_sub + 2) (by positivity)
  obtain ⟨C_I, hC_I, h42_I⟩ := proposition4_2_Ioc hVin (ε' / 2) (A_sub + 3) K₁ 4
    (by positivity) (by linarith) hK₁ (by norm_num)
  obtain ⟨C_II, hC_II, h42_II⟩ := proposition4_2_Ioc hVin (ε' / 2) (2 * A_sub + 406) K₁ 4
    (by positivity) (by linarith) hK₁ (by norm_num)
  obtain ⟨P_sh, hP_sh4096, hshift⟩ := exists_rpow_log_shift_le hε' hε'4
  obtain ⟨P_pow, _, hpow_bd⟩ := exists_short_interval_pow_le_two (C_j := 4) (by norm_num)
  obtain ⟨P_diag, _, hP_diag_bd⟩ :=
    exists_const_mul_log_rpow_le_rpow (C := 1) (p := 2 * A_sub + 406) (q := 1 / 4) (by norm_num)
  obtain ⟨P_pr, _, hP_pr_bd⟩ :=
    exists_const_mul_log_rpow_le_rpow (C := 8) (p := A_sub + 1) (q := 1 / 2) (by norm_num)
  set P_s : ℝ := max (max P_sh P_pow) (max P_diag P_pr)
  have hP_s4096 : 4096 ≤ P_s := hP_sh4096.trans ((le_max_left _ _).trans (le_max_left _ _))
  set C_main : ℝ := max ((4 + 8 * Real.pi) * C_pnt) (largeC C_I C_II A_sub) + 1
  refine ⟨2 * C_main, P_s, by positivity, hP_s4096, fun P b N M j hPs hPb hb hj2 hj_bd hN hM => ?_⟩
  have hP4096 : 4096 ≤ P := hP_s4096.trans hPs; have hP_pos : 0 < P := (by linarith)
  have hlogP_ge2 := two_le_log_of_ge_4096 hP4096; have hlogP_pos : 0 < Real.log P := (by linarith)
  have hpow2 : (1 + ((Real.log P) ^ (100 : ℕ))⁻¹) ^ (2 * j) ≤ 2 := by
    simpa [show (-100 : ℤ) = -((100 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast] using hpow_bd P
      (((le_max_right _ _).trans (le_max_left _ _)).trans hPs) (2 * j) (by push_cast; linarith)
  have hP_diag_le : (Real.log P) ^ (2 * A_sub + 406) ≤ P ^ ((1 : ℝ) / 4) := by
    simpa [one_mul] using hP_diag_bd P (((le_max_left _ _).trans (le_max_right _ _)).trans hPs)
  let c : ℕ → ℂ := fun n =>
    if n.Prime then (Real.log n : ℂ) * eChar (N / (n : ℝ) + M / (n : ℝ) ^ j) else 0
  have hprime_x : ∀ x ∈ Set.Icc P b,
      ‖(∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊x⌋₊, c n) - ∫ t in P..x, eChar (N / t + M / t ^ j)‖ ≤
        C_main * P / (Real.log P) ^ A_sub := fun x hx => by
    have S : ShortParams ε' K₁ P x N M j := ⟨hK₁, hP4096, hx.1, hx.2.trans hb, hj2, hj_bd,
      hN, hM, fun X hX => hshift P X (((le_max_left _ _).trans (le_max_left _ _)).trans hPs) hX⟩
    let S_Λ := ∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊x⌋₊, (Λ n : ℂ) * eChar (N / (n : ℝ) + M / (n : ℝ) ^ j)
    let S_p := ∑ p ∈ (Finset.Ioc ⌊P⌋₊ ⌊x⌋₊).filter Nat.Prime,
      (Real.log p : ℂ) * eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)
    let I_p := ∫ t in P..x, eChar (N / t + M / t ^ j)
    have hΛ_bd : ‖S_Λ - I_p‖ ≤ (C_main - 1) * P / (Real.log P) ^ A_sub := by
      by_cases hF : |N| / P + |M| / P ^ j ≤ (Real.log P) ^ B_thresh
      · exact (prop1_12_i_small_F hC_pnt hPNT_bd hA_sub (by positivity) (by linarith) (by linarith)
          hx.1 S.x_le_two_P hj2 hj_bd hF).trans (by
            gcongr; simp only [C_main]
            linarith [le_max_left ((4 + 8 * Real.pi) * C_pnt) (largeC C_I C_II A_sub)])
      · push Not at hF
        exact (prop1_12_i_large_F S h42_I h42_II hC_I hC_II hA_sub hpow2 hP_diag_le hF).trans (by
          gcongr; simp only [C_main]
          linarith [le_max_right ((4 + 8 * Real.pi) * C_pnt) (largeC C_I C_II A_sub)])
    have hpp_bd : ‖S_Λ - S_p‖ ≤ P / (Real.log P) ^ A_sub := by
      have hsqrtx : Real.sqrt x ≤ 2 * Real.sqrt P := (Real.sqrt_le_sqrt S.x_le_two_P).trans <|
        (Real.sqrt_mul zero_le_two P).le.trans <| mul_le_mul_of_nonneg_right
          ((Real.sqrt_le_left zero_le_two).mpr (by norm_num)) (Real.sqrt_nonneg _)
      have hpr := hP_pr_bd P (((le_max_right _ _).trans (le_max_right _ _)).trans hPs)
      refine (norm_sum_Ioc_vonMangoldt_sub_prime_log_le
        (g := fun n => eChar (N / (n : ℝ) + M / (n : ℝ) ^ j)) (by linarith) hx.1
        fun _ => (norm_eChar _).le).trans <| (mul_le_mul (mul_le_mul_of_nonneg_left hsqrtx
        zero_le_two) (log_le_two_log (P := P) (x := x) (by linarith) (by linarith [hx.1])
        (by linarith [S.x_le_two_P])) (Real.log_nonneg (by linarith [hx.1])) (by positivity)
        ).trans ?_
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogP_pos _)]
      exact (by rw [Real.rpow_add_one hlogP_pos.ne']; ring :
        2 * (2 * Real.sqrt P) * (2 * Real.log P) * (Real.log P) ^ A_sub =
          Real.sqrt P * (8 * (Real.log P) ^ (A_sub + 1))).symm ▸ ((mul_le_mul_of_nonneg_left hpr
        (Real.sqrt_nonneg _)).trans_eq
        (by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hP_pos]; norm_num))
    rw [show ∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊x⌋₊, c n = S_p by simp only [c, S_p, Finset.sum_filter],
      show S_p - I_p = (S_Λ - I_p) - (S_Λ - S_p) by ring]
    exact (norm_sub_le (S_Λ - I_p) (S_Λ - S_p)).trans ((add_le_add hΛ_bd hpp_bd).trans_eq (by ring))
  have habel := norm_sum_Ioc_sub_integral_div_log_le (c := c)
    (φ := fun t => eChar (N / t + M / t ^ j)) (E := C_main * P / (Real.log P) ^ A_sub)
    (by linarith) hPb (by positivity) (continuousOn_eChar_phase hP_pos) hprime_x
  rw [show ∑ n ∈ Finset.Ioc ⌊P⌋₊ ⌊b⌋₊, c n / (Real.log n : ℂ) =
      ∑ p ∈ (Finset.Ioc ⌊P⌋₊ ⌊b⌋₊).filter Nat.Prime, eChar (N / (p : ℝ) + M / (p : ℝ) ^ j) by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ => ?_; simp only [c]
    split_ifs with hp
    · rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr
        (Real.log_pos (by exact_mod_cast hp.one_lt)).ne')]
    · simp] at habel
  have hlogb := (by linarith : (1 : ℝ) ≤ Real.log P).trans (Real.log_le_log hP_pos hPb)
  have hsub : b - P ≤ P * Real.log P ^ 2 := by
    have hpow : (1 : ℝ) ≤ (Real.log P) ^ (100 : ℕ) := one_le_pow₀ (by linarith)
    nlinarith [div_le_self hP_pos.le hpow, show (1 : ℝ) ≤ Real.log P ^ 2 by nlinarith]
  have hfac : 1 / Real.log b + (b - P) / (P * Real.log P ^ 2) ≤ 2 :=
    by linarith [div_le_one_of_le₀ hlogb (by linarith), (div_le_one (by positivity)).mpr hsub]
  exact (habel.trans (mul_le_mul_of_nonneg_left hfac (by positivity))).trans_eq (by ring)
/-! ## Deduction of Full Proposition 1.12(i) -/
private lemma prop1_12_i_long_interval_j_bd {C_s P_s ε' A₁ K₁ P a b N M : ℝ} {j : ℕ}
    (hshort : ∀ (P' b' N' M' : ℝ) (j : ℕ), P_s ≤ P' → P' ≤ b' →
      b' ≤ P' + P' / (Real.log P') ^ (100 : ℕ) → 2 ≤ j → (j : ℝ) ≤ 2 * Real.sqrt (Real.log P') →
      |N'| ≤ K₁ * Real.exp (Real.log P' ^ ((3 : ℝ) / 2 - ε')) →
      |M'| ≤ K₁ * Real.exp (Real.log P' ^ ((3 : ℝ) / 2 - ε')) →
      ‖primeIntErr P' b' N' M' j‖ ≤ C_s * P' / (Real.log P') ^ (A₁ + 100))
    (hC_s : 0 < C_s) (hε'4 : ε' ≤ 1 / 4) (hA₁ : 1 ≤ A₁) (hK₁ : 0 < K₁) (hP_s4096 : 4096 ≤ P_s)
    (hPs : P_s ≤ P) (hPa : P ≤ a) (hab : a ≤ b) (hb2P : b ≤ 2 * P) (hj2 : 2 ≤ j)
    (hj_bd : (j : ℝ) ≤ 2 * Real.sqrt (Real.log P))
    (hN : |N| ≤ K₁ * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')))
    (hM : |M| ≤ K₁ * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε'))) :
    ‖primeIntErr a b N M j‖ ≤ (2 : ℝ) ^ (102 : ℕ) * C_s * P / (Real.log P) ^ A₁ := by
  have hP_pos : 0 < P := (by linarith); have ha_nn : 0 ≤ a := (by linarith)
  have hlogP_ge2 := two_le_log_of_ge_4096 (hP_s4096.trans hPs)
  have hlogP_pos : 0 < Real.log P := (by linarith); set m : ℕ := ⌈(2 * Real.log P) ^ (100 : ℕ)⌉₊
  have hm_ge : (2 * Real.log P) ^ (100 : ℕ) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_r_pos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm_ge
  have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ (101 : ℕ) * (Real.log P) ^ (100 : ℕ) := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (2 * Real.log P) ^ (100 : ℕ)),
      (one_le_pow₀ (by linarith) : (1 : ℝ) ≤ (2 * Real.log P) ^ (100 : ℕ)), (by ring :
      (2 : ℝ) * (2 * Real.log P) ^ (100 : ℕ) = (2 : ℝ) ^ (101 : ℕ) * (Real.log P) ^ (100 : ℕ))]
  let pts : ℕ → ℝ := fun k => a + (k : ℝ) * ((b - a) / (m : ℝ))
  have hpts0 : pts 0 = a := (by simp [pts])
  have hptsm : pts m = b := by simp only [pts]; field_simp [hm_r_pos.ne']; ring
  have hpts_mono : ∀ k < m, 0 ≤ pts k ∧ pts k ≤ pts (k + 1) := fun k _ =>
    ⟨by simp only [pts]; positivity, by
      simp only [pts, Nat.cast_add, Nat.cast_one]
      linarith [div_nonneg (sub_nonneg.mpr hab) hm_r_pos.le]⟩
  have hpts_bounds : ∀ k ≤ m, a ≤ pts k ∧ pts k ≤ b := fun k hk =>
    ⟨by simp only [pts]; nlinarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k,
        div_nonneg (sub_nonneg.mpr hab) hm_r_pos.le],
      (by simp only [pts]; gcongr : pts k ≤ pts m).trans_eq hptsm⟩
  unfold primeIntErr
  rw [show (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)) =
      ∑ k ∈ Finset.range m, ∑ p ∈ (Finset.Ioc ⌊pts k⌋₊ ⌊pts (k + 1)⌋₊).filter Nat.Prime,
        eChar (N / (p : ℝ) + M / (p : ℝ) ^ j) by
      rw [← hpts0, ← hptsm, Finset.sum_filter, sum_Ioc_partition_mono pts m hpts_mono]
      exact Finset.sum_congr rfl fun k _ => (Finset.sum_filter _ _).symm,
    show (∫ t in a..b, eChar (N / t + M / t ^ j) / (Real.log t : ℂ)) = ∑ k ∈ Finset.range m,
        ∫ t in (pts k)..(pts (k + 1)), eChar (N / t + M / t ^ j) / (Real.log t : ℂ) by
      rw [← hpts0, ← hptsm]; exact (intervalIntegral.sum_integral_adjacent_intervals fun k hk =>
        ((continuousOn_eChar_phase_div_log (by linarith [hP_s4096, hPs, hPa])).mono
          (Set.Icc_subset_Icc (hpts_bounds k hk.le).1 (hpts_bounds (k + 1) hk).2)
          ).intervalIntegrable_of_Icc (hpts_mono k hk).2).symm, ← Finset.sum_sub_distrib]
  have hpiece : ∀ k ∈ Finset.range m, ‖primeIntErr (pts k) (pts (k + 1)) N M j‖ ≤
      2 * C_s * P / (Real.log P) ^ (A₁ + 100) := fun k hk => by
    rw [Finset.mem_range] at hk; have hpk_geP : P ≤ pts k := hPa.trans (hpts_bounds k (by omega)).1
    have hlog_ge := Real.log_le_log hP_pos hpk_geP
    have hstep_short : pts (k + 1) ≤ pts k + pts k / (Real.log (pts k)) ^ (100 : ℕ) := by
      have : pts (k + 1) - pts k = (b - a) / (m : ℝ) := by
        simp only [pts, Nat.cast_add, Nat.cast_one]; ring
      linarith [(div_le_div₀ hP_pos.le (by linarith : b - a ≤ P) (by positivity) hm_ge).trans
        (div_le_div₀ (by linarith) hpk_geP (pow_pos (by linarith) 100) (pow_le_pow_left₀
          (by linarith) (log_le_two_log (P := P) (x := pts k) (by linarith)
            (by linarith [hpk_geP]) (((hpts_bounds k (by omega)).2.trans hb2P).trans
              (by linarith))) 100))]
    have hexp_mono := Real.exp_le_exp.mpr
      (Real.rpow_le_rpow (z := (3 : ℝ) / 2 - ε') hlogP_pos.le hlog_ge (by linarith [hε'4]))
    exact (hshort (pts k) (pts (k + 1)) N M j (hPs.trans hpk_geP) (hpts_mono k hk).2 hstep_short
      hj2 (hj_bd.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog_ge) zero_le_two))
      (hN.trans (mul_le_mul_of_nonneg_left hexp_mono hK₁.le)) (hM.trans (mul_le_mul_of_nonneg_left
        hexp_mono hK₁.le))).trans ((div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
      ((hpts_bounds k (by omega)).2.trans hb2P) hC_s.le) (Real.rpow_pos_of_pos hlogP_pos _)
      (Real.rpow_le_rpow hlogP_pos.le hlog_ge (by positivity))).trans_eq (by ring))
  refine (norm_sum_le _ _).trans (((Finset.sum_le_sum hpiece).trans_eq (by simp)).trans <|
    ((by gcongr : (m : ℝ) * (2 * C_s * P / (Real.log P) ^ (A₁ + 100)) ≤
      ((2 : ℝ) ^ (101 : ℕ) * (Real.log P) ^ (100 : ℕ)) *
        (2 * C_s * P / (Real.log P) ^ (A₁ + 100)))).trans_eq <| by
      have h100_ne : (Real.log P) ^ (100 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlogP_pos _).ne'
      rw [Real.rpow_add hlogP_pos,
        (by norm_cast : (Real.log P) ^ (100 : ℕ) = (Real.log P) ^ (100 : ℝ))]
      field_simp [h100_ne])
/-- **Proposition 1.12(i)** (Exponential-sum equidistribution over primes) from
`StrongPNT` and `VinogradovExpSum`. -/
theorem proposition1_12_i (hPNT : StrongPNT) (hVin : VinogradovExpSum) : Proposition1_12_i := by
  intro ε A K hε hA hK; set ε' : ℝ := min ε (1 / 4); set A₁ : ℝ := max A 1; set K₁ : ℝ := 2 * K
  have hε' : 0 < ε' := lt_min hε (by norm_num); have hK₁ : 0 < K₁ := (by positivity)
  have hε'4 : ε' ≤ 1 / 4 := min_le_right _ _; have hA₁ : 1 ≤ A₁ := le_max_right _ _
  obtain ⟨C_s, P_s, hC_s, hP_s4096, hshort⟩ :=
    prop1_12_i_short_interval hPNT hVin ε' (A₁ + 100) K₁ hε' hε'4 (by linarith) hK₁
  obtain ⟨P_m, _, hP_m⟩ := exists_log_pow_le_exp_rpow (C := K₁) (p := A₁ + 1)
    (q := (3 : ℝ) / 2 - ε') (c := 1) (by linarith) one_pos
  obtain ⟨P_1, _, hP_1⟩ := exists_const_mul_log_rpow_le_rpow (C := 1) (p := A₁) (q := 1) one_pos
  set P₀ : ℝ := max P_s (max P_m P_1); have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hP₀4096 : 4096 ≤ P₀ := hP_s4096.trans (le_max_left _ _)
  set C_main : ℝ := (2 : ℝ) ^ (102 : ℕ) * C_s + 8 * Real.pi + 1
  set C_small : ℝ := (3 + 1 / Real.log 2) * (Real.log P₀) ^ A; set C : ℝ := max C_main C_small
  refine ⟨C, by positivity, fun P a b N M j hP2 hPa hab hb2P hj hN hM => ?_⟩
  have hP_pos : 0 < P := (by linarith)
  have hlogP_pos : 0 < Real.log P := Real.log_pos (by linarith); by_cases hP_small : P < P₀
  · have hsum_bd : ‖∑ p ∈ (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter Nat.Prime,
        eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)‖ ≤ 3 * P :=
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_eChar _).le)).trans <| by
        have h : ((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter Nat.Prime).card ≤ ⌊b⌋₊ + 1 :=
          (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; exact Nat.sub_le _ _)
        simpa using ((Nat.cast_le (α := ℝ)).mpr h).trans <| by
          push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ b)]
    have hint_bd : ‖∫ t in a..b, eChar (N / t + M / t ^ j) / (Real.log t : ℂ)‖ ≤
        (1 / Real.log 2) * P := (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
      rw [Set.uIoc_of_le hab] at ht
      have hlt := Real.log_le_log two_pos (by linarith [ht.1] : 2 ≤ t)
      rw [norm_div, norm_eChar, Complex.norm_real, Real.norm_of_nonneg (hlog2_pos.le.trans hlt)]
      exact one_div_le_one_div_of_le hlog2_pos hlt).trans <| by
      rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact (((((norm_sub_le _ _).trans (by linarith [hsum_bd, hint_bd]) :
      _ ≤ (3 + 1 / Real.log 2) * P)).trans (le_mul_of_one_le_right (by positivity)
      ((one_le_div (Real.rpow_pos_of_pos hlogP_pos A)).mpr (Real.rpow_le_rpow hlogP_pos.le
        (Real.log_le_log hP_pos hP_small.le) hA.le)))).trans_eq (by simp only [C_small]; ring :
      _ = C_small * P / (Real.log P) ^ A)).trans (by gcongr; exact le_max_right _ _)
  push Not at hP_small; have hP_gePs : P_s ≤ P := (le_max_left _ _).trans hP_small
  have hlogP_ge2 := two_le_log_of_ge_4096 (hP₀4096.trans hP_small)
  have hexp_ε' := Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le (by linarith)
    (by linarith [min_le_left ε (1 / 4)]) :
    Real.log P ^ ((3 : ℝ) / 2 - ε) ≤ Real.log P ^ ((3 : ℝ) / 2 - ε'))
  have hN_ε' := hN.trans (mul_le_mul_of_nonneg_left hexp_ε' hK.le)
  have hM_ε' := hM.trans (mul_le_mul_of_nonneg_left hexp_ε' hK.le)
  have hK_K1 : K ≤ K₁ := by simp only [K₁]; linarith
  have hN_K1 := hN_ε'.trans (mul_le_mul_of_nonneg_right hK_K1 (Real.exp_pos _).le)
  have hM_K1 := hM_ε'.trans (mul_le_mul_of_nonneg_right hK_K1 (Real.exp_pos _).le)
  have hIcc_Ioc : ‖(∑ p ∈ (Finset.Icc ⌈a⌉₊ ⌊b⌋₊).filter Nat.Prime,
        eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)) -
      ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)‖ ≤
      P / (Real.log P) ^ A₁ := by
    have h1 := norm_sum_Ioc_sub_Icc_le_one (a := a) (b := b) (by linarith)
      (fun n => if n.Prime then eChar (N / (n : ℝ) + M / (n : ℝ) ^ j) else 0)
      fun n => by split_ifs <;> simp [(norm_eChar _).le]
    rw [norm_sub_rev] at h1; simp_rw [← Finset.sum_filter] at h1
    exact h1.trans ((one_le_div (Real.rpow_pos_of_pos hlogP_pos _)).mpr <| by
      simpa [one_mul, Real.rpow_one] using
        hP_1 P (((le_max_right _ _).trans (le_max_right _ _)).trans hP_small))
  have hIoc_bd : ‖primeIntErr a b N M j‖ ≤
      ((2 : ℝ) ^ (102 : ℕ) * C_s + 8 * Real.pi) * P / (Real.log P) ^ A₁ := by
    have h2_le_sqrt : (2 : ℝ) ≤ 2 * Real.sqrt (Real.log P) :=
      (by linarith [Real.one_le_sqrt.mpr (by linarith : (1 : ℝ) ≤ Real.log P)])
    have h0 : |(0 : ℝ)| ≤ K₁ * Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')) :=
      (by rw [abs_zero]; positivity)
    have hadd_main : (2 : ℝ) ^ (102 : ℕ) * C_s * P / (Real.log P) ^ A₁ +
        8 * Real.pi * P / (Real.log P) ^ A₁ =
        ((2 : ℝ) ^ (102 : ℕ) * C_s + 8 * Real.pi) * P / (Real.log P) ^ A₁ := by ring
    by_cases hj1 : j = 1
    · subst hj1
      rw [show primeIntErr a b N M 1 = primeIntErr a b (N + M) 0 2 by
        simp only [primeIntErr, pow_one, zero_div, add_zero, add_div]]
      linarith only [prop1_12_i_long_interval_j_bd hshort hC_s hε'4 hA₁ hK₁ hP_s4096 hP_gePs hPa
        hab hb2P le_rfl h2_le_sqrt ((abs_add_le N M).trans ((add_le_add hN_ε' hM_ε').trans_eq
          (by simp only [K₁]; ring))) h0,
        (by positivity : 0 ≤ 8 * Real.pi * P / (Real.log P) ^ A₁), hadd_main]
    · have hj2 : 2 ≤ j := by omega
      by_cases hM_small : |M| / P ^ j ≤ (Real.log P) ^ (-A₁)
      · have hmain0 := prop1_12_i_long_interval_j_bd hshort hC_s hε'4 hA₁ hK₁ hP_s4096 hP_gePs
          hPa hab hb2P (N := N) (M := 0) (j := 2) le_rfl h2_le_sqrt hN_K1 h0
        rw [show primeIntErr a b N 0 2 = primeIntErr a b N 0 1 by simp only [primeIntErr, zero_div]]
          at hmain0
        have hP1 : 1 < P := by by_contra h; push Not at h; linarith [Real.log_nonpos hP_pos.le h]
        have hpt_err : ∀ t : ℝ, P ≤ t → ‖eChar (N / t + M / t ^ j) - eChar (N / t)‖ ≤
            2 * Real.pi / (Real.log P) ^ A₁ := fun t ht => by
          rw [show eChar (N / t + M / t ^ j) - eChar (N / t) =
              eChar (N / t) * (eChar (M / t ^ j) - 1) by rw [eChar_add]; ring, norm_mul,
            norm_eChar, one_mul, show 2 * Real.pi / (Real.log P) ^ A₁ =
              2 * Real.pi * (Real.log P) ^ (-A₁) by rw [Real.rpow_neg hlogP_pos.le, div_eq_mul_inv]]
          refine (norm_eChar_sub_one_le _).trans ?_
          rw [abs_div, abs_of_pos (pow_pos (hP_pos.trans_le ht) j)]
          exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_left (abs_nonneg _)
            (pow_pos hP_pos j) (pow_le_pow_left₀ hP_pos.le ht j)).trans hM_small) (by positivity)
        have hsum_err : ‖(∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime,
              eChar (N / (p : ℝ) + M / (p : ℝ) ^ j)) -
            ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, eChar (N / (p : ℝ))‖ ≤
            6 * Real.pi * P / (Real.log P) ^ A₁ := by
          have hcard : (((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ) ≤ 3 * P :=
            (Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans
              (by rw [Nat.card_Ioc]; exact Nat.sub_le _ _))).trans
              ((Nat.floor_le (by linarith)).trans (by linarith))
          rw [← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans (((Finset.sum_le_sum
            (s := (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime)
            (g := fun _ => 2 * Real.pi / (Real.log P) ^ A₁) fun (p : ℕ) hp => hpt_err (p : ℝ)
              (by have : (⌊P⌋₊ + 1 : ℝ) ≤ (p : ℝ) := by
                    exact_mod_cast (Nat.succ_le_of_lt ((Nat.floor_mono hPa).trans_lt
                      (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1))
                  linarith [Nat.lt_floor_add_one P])).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul])).trans
            ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)))
        have hint_err : ‖(∫ t in a..b, eChar (N / t + M / t ^ j) / (Real.log t : ℂ)) -
            ∫ t in a..b, eChar (N / t) / (Real.log t : ℂ)‖ ≤
            2 * Real.pi * P / (Real.log P) ^ A₁ := by
          have ha1 : 1 < a := hP1.trans_le hPa
          rw [← intervalIntegral.integral_sub
            ((continuousOn_eChar_phase_div_log ha1).intervalIntegrable_of_Icc hab)
            (by simpa using (continuousOn_eChar_phase_div_log (N := N) (M := 0) (j := 1)
                  (b := b) ha1).intervalIntegrable_of_Icc hab)]
          refine (norm_integral_le_of_norm_le_const (C := 2 * Real.pi / (Real.log P) ^ A₁)
            fun t ht => ?_).trans ((mul_le_mul_of_nonneg_left (abs_of_nonneg
              (sub_nonneg.mpr hab) ▸ (by linarith : b - a ≤ P)) (by positivity)).trans_eq
            (by ring))
          rw [Set.uIoc_of_le hab] at ht; rw [← sub_div, norm_div, Complex.norm_real]
          have hlt := (by linarith : (1 : ℝ) ≤ Real.log P).trans
            (Real.log_le_log hP_pos (hPa.trans ht.1.le))
          rw [Real.norm_of_nonneg (by linarith)]
          exact (div_le_self (norm_nonneg _) hlt).trans (hpt_err t (hPa.trans ht.1.le))
        rw [← sub_add_cancel (primeIntErr a b N M j) (primeIntErr a b N 0 1)]
        refine (norm_add_le _ _).trans (by
          have hdrop : ‖primeIntErr a b N M j - primeIntErr a b N 0 1‖ ≤
              8 * Real.pi * P / (Real.log P) ^ A₁ := by
            unfold primeIntErr; simp only [zero_div, add_zero]; rw [sub_sub_sub_comm]
            exact (norm_sub_le _ _).trans ((add_le_add hsum_err hint_err).trans_eq (by ring))
          linarith only [hdrop, hmain0, hadd_main])
      · push Not at hM_small
        have hj_bd : (j : ℝ) ≤ 2 * Real.sqrt (Real.log P) := by
          have hPm : K₁ * Real.log P ^ (A₁ + 1) ≤ Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')) := by
            simpa [one_mul] using
              hP_m P (((le_max_left _ _).trans (le_max_right _ _)).trans hP_small)
          have h1 : P ^ j < |M| * (Real.log P) ^ A₁ := by rwa [Real.rpow_neg hlogP_pos.le,
            ← one_div, div_lt_div_iff₀ (Real.rpow_pos_of_pos hlogP_pos _) (pow_pos hP_pos j),
            one_mul] at hM_small
          have h2 : |M| * (Real.log P) ^ A₁ ≤ Real.exp (2 * Real.log P ^ ((3 : ℝ) / 2 - ε')) :=
            ((mul_le_mul hM_ε' (Real.rpow_le_rpow_of_exponent_le (by linarith)
              (by linarith : A₁ ≤ A₁ + 1)) (by positivity) (by positivity)).trans (by
                simp only [K₁]; nlinarith [show 0 ≤ (Real.log P) ^ (A₁ + 1) *
                  Real.exp (Real.log P ^ ((3 : ℝ) / 2 - ε')) by positivity] :
                _ ≤ (K₁ * (Real.log P) ^ (A₁ + 1)) * Real.exp (Real.log P ^
                  ((3 : ℝ) / 2 - ε')))).trans ((mul_le_mul_of_nonneg_right hPm
              (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; congr 1; ring))
          have hlog_j : (j : ℝ) * Real.log P ≤ 2 * Real.log P ^ ((3 : ℝ) / 2 - ε') := by
            simpa [Real.log_pow, Real.log_exp] using
              Real.log_le_log (pow_pos hP_pos j) (h1.le.trans h2)
          have hpow32 : Real.log P ^ ((3 : ℝ) / 2 - ε') ≤ Real.log P * Real.sqrt (Real.log P) :=
            (Real.rpow_le_rpow_of_exponent_le (by linarith [hlogP_ge2]) (by linarith :
              (3 : ℝ) / 2 - ε' ≤ 3 / 2)).trans_eq (by rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
                Real.rpow_add hlogP_pos, Real.rpow_one, Real.sqrt_eq_rpow])
          exact le_of_mul_le_mul_right (by nlinarith) hlogP_pos
        exact (prop1_12_i_long_interval_j_bd hshort hC_s hε'4 hA₁ hK₁ hP_s4096 hP_gePs hPa hab hb2P
          hj2 hj_bd hN_K1 hM_K1).trans (by linarith only [hadd_main,
          (by positivity : 0 ≤ 8 * Real.pi * P / (Real.log P) ^ A₁)])
  exact (((sub_add_sub_cancel (_ : ℂ) _ _ ▸ (norm_add_le _ _).trans
      (add_le_add hIcc_Ioc hIoc_bd)).trans_eq (by simp only [C_main]; ring :
      _ = C_main * P / (Real.log P) ^ A₁)).trans <| div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hP_pos.le) (Real.rpow_pos_of_pos hlogP_pos _)
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)))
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
