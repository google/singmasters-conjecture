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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import SingmastersConjecture.Outer.Basic
public import SingmastersConjecture.Outer.SmoothBlock
public import SingmastersConjecture.Outer.BulkSmoothness
public import SingmastersConjecture.Outer.PrimeAnatomyBounds
public import SingmastersConjecture.Outer.SqrtLogBound
public import SingmastersConjecture.Outer.SqrtLogBound.DyadicSum

/-!
# Universal All-Primes Carry Duality, Two-Prime-Power Rigidity, and `BS_all(A)`

Thin public facade re-exporting `allPrimePows`, all-primes carry duality, two-prime-power
rigidity, All-Primes Theorem D (`allPrimes_bulk_smoothness_dichotomy`), `BS ⟹ BS_all`,
and `BS_all ⟹ N(t) = o(√(log t))`, delegating shared heavy proofs to `PrimeAnatomyBounds`
and `BulkSmoothness`.
-/

@[expose] public section

open Real Filter Asymptotics
open scoped BigOperators

namespace SingmastersConjecture.Outer

/-! ## Section 1: All-Primes Prime-Power Family `allPrimePows` -/

/-- The finite set of exact prime-power divisors `q = p ^ padicValNat p t ≥ M` across **all**
primes `p ∣ t` (without requiring `M < p`). -/
def allPrimePows (M t : ℕ) : Finset ℕ :=
  (t.primeFactors.image (fun p => p ^ padicValNat p t)).filter (fun q => M ≤ q)

/-- Membership characterization for `allPrimePows M t` when `t ≠ 0`. -/
theorem mem_allPrimePows {M t q : ℕ} (ht : t ≠ 0) :
    q ∈ allPrimePows M t ↔
      ∃ p : ℕ, p.Prime ∧ p ∣ t ∧ q = p ^ padicValNat p t ∧ M ≤ q := by
  simp only [allPrimePows, Finset.mem_filter, Finset.mem_image, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨p, ⟨hp, hdvd, _⟩, rfl⟩, hMq⟩
    exact ⟨p, hp, hdvd, rfl, hMq⟩
  · rintro ⟨p, hp, hdvd, rfl, hMq⟩
    exact ⟨⟨p, ⟨hp, hdvd, ht⟩, rfl⟩, hMq⟩

/-- Distinct prime powers in `allPrimePows M t` are pairwise coprime. -/
theorem allPrimePows_pairwise_coprime {M t : ℕ} (ht : t ≠ 0) :
    ∀ q₁ ∈ allPrimePows M t, ∀ q₂ ∈ allPrimePows M t, q₁ ≠ q₂ → Nat.Coprime q₁ q₂ := by
  intro q₁ hq₁ q₂ hq₂ hne
  obtain ⟨p₁, hp₁, _, rfl, _⟩ := (mem_allPrimePows ht).mp hq₁
  obtain ⟨p₂, hp₂, _, rfl, _⟩ := (mem_allPrimePows ht).mp hq₂
  have hpne : p₁ ≠ p₂ := by rintro rfl; exact hne rfl
  exact ((Nat.coprime_primes hp₁ hp₂).mpr hpne).pow _ _

/-- Every `q ∈ allPrimePows M t` satisfies `1 ≤ q`. -/
theorem pos_of_mem_allPrimePows {M t q : ℕ} (hq : q ∈ allPrimePows M t) : 1 ≤ q := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hq).1
  exact Nat.succ_le_of_lt (pow_pos (Nat.pos_of_mem_primeFactors hp) _)

/-- Monotonicity of `allPrimePows M t` as `M` decreases. -/
theorem allPrimePows_subset_of_le {M₁ M₂ t : ℕ} (hM : M₁ ≤ M₂) :
    allPrimePows M₂ t ⊆ allPrimePows M₁ t := by
  intro q hq
  rw [allPrimePows, Finset.mem_filter] at hq ⊢
  exact ⟨hq.1, le_trans hM hq.2⟩

/-- Every large-prime power `q ∈ largePrimePows M t` (`p > M`) belongs to
`allPrimePows (M + 1) t`. -/
theorem largePrimePows_subset_allPrimePows (M t : ℕ) :
    largePrimePows M t ⊆ allPrimePows (M + 1) t := by
  by_cases ht : t = 0
  · subst ht; simp [largePrimePows, allPrimePows]
  · intro q hq
    obtain ⟨p, hp, hdvd, _, rfl⟩ := (mem_largePrimePows ht).mp hq
    have : Fact p.Prime := ⟨hp⟩
    have hv : 1 ≤ padicValNat p t := one_le_padicValNat_of_dvd ht hdvd
    have hp_le : p ≤ p ^ padicValNat p t :=
      (pow_one p).symm.trans_le (Nat.pow_le_pow_right hp.pos hv)
    exact (mem_allPrimePows ht).mpr ⟨p, hp, hdvd, rfl, by omega⟩

/-! ## Section 2: Universal All-Primes Lemma P & Boundary Carry-Duality -/

/-- **Universal All-Primes Lemma P & Exact Carry-Duality Valuation Identity**. -/
theorem allPrimes_residue_and_bonus_valuation {n m t p : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hchoose : n.choose m = t)
    (hp : p.Prime) (hdvd : p ∣ t) (hmq : m ≤ p ^ padicValNat p t) :
    let q := p ^ padicValNat p t
    n % q < m ∧
    1 ≤ n / q ∧
    q ∣ (n - n % q) ∧
    n = q * (n / q) + n % q ∧
    padicValNat p (n - n % q) =
      padicValNat p t + padicValNat p m + padicValNat p ((m - 1).choose (n % q)) :=
  SingmastersConjecture.Outer.allPrimes_residue_and_bonus_valuation_core
    hm hmn hchoose hp hdvd hmq

/-- **Boundary Carry-Duality Exactness**: when `m = p ^ padicValNat p t`, the unique multiple of
`q = p ^ padicValNat p t` in `(n - m, n]` carries exact valuation `2 * padicValNat p t`. -/
theorem allPrimes_boundary_eq_two_mul_val {n m t p : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hchoose : n.choose m = t)
    (hp : p.Prime) (hdvd : p ∣ t) (heq : m = p ^ padicValNat p t) :
    let q := p ^ padicValNat p t
    padicValNat p (n - n % q) = 2 * padicValNat p t := by
  dsimp only
  have ht_pos : 0 < t := hchoose ▸ Nat.choose_pos hmn
  have : Fact p.Prime := ⟨hp⟩
  have ha : 1 ≤ padicValNat p t := one_le_padicValNat_of_dvd ht_pos.ne' hdvd
  have hP := allPrimes_residue_and_bonus_valuation hm hmn hchoose hp hdvd (le_of_eq heq)
  dsimp only at hP
  have hch_zero : padicValNat p ((m - 1).choose (n % p ^ padicValNat p t)) = 0 := by
    rw [heq, ← Nat.factorization_def _ hp]
    exact SingmastersConjecture.Outer.choose_pow_sub_one_factorization_eq_zero hp ha
      (n % p ^ padicValNat p t) (heq ▸ hP.1)
  have hm_val : padicValNat p m = padicValNat p t := by rw [heq, padicValNat.prime_pow]
  rw [hP.2.2.2.2, hm_val, hch_zero]; omega

/-! ## Section 3: Hypothesis-Free Two-Prime-Power Linear Bound (`c4-smoothblock` Theorem 3(2)) -/

/-- **Hypothesis-Free Two-Prime-Power Linear Bound**. -/
theorem two_allPrimePows_linear_bound {t n₁ m₁ n₂ m₂ q₁ q₂ : ℕ}
    (hm₁ : 2 ≤ m₁) (hm₁₂ : m₁ ≤ m₂)
    (h2m₁ : 2 * m₁ ≤ n₁) (h2m₂ : 2 * m₂ ≤ n₂)
    (h₁ : n₁.choose m₁ = t) (h₂ : n₂.choose m₂ = t)
    (hq₁ : q₁ ∈ allPrimePows m₂ t) (hq₂ : q₂ ∈ allPrimePows m₂ t) (hqne : q₁ ≠ q₂)
    (hprod : 2 * (m₂ - 1) * n₁ ≤ q₁ * q₂) :
    n₁ < m₁ * n₂ ∧
    ((m₂ : ℝ) - (m₁ : ℝ)) * Real.log (t : ℝ) <
      (m₁ : ℝ) * (m₂ : ℝ) * Real.log ((m₁ * m₂ : ℕ) : ℝ) := by
  have ht_ge2 : 2 ≤ t := by
    have hle : n₁ ≤ n₁.choose m₁ := le_choose_of_one_le_of_lt (by omega) (by omega)
    omega
  have hn_lt : n₁ < m₁ * n₂ := by
    rcases eq_or_lt_of_le hm₁₂ with rfl | hm_lt
    · have hn_eq := choose_eq_imp_left_eq ht_ge2 h₁ h₂
      rw [hn_eq]; nlinarith
    · have ht_ne : t ≠ 0 := by omega
      obtain ⟨p₁, hp₁, hdvd₁, rfl, hm₂_q₁⟩ := (mem_allPrimePows ht_ne).mp hq₁
      obtain ⟨p₂, hp₂, hdvd₂, rfl, hm₂_q₂⟩ := (mem_allPrimePows ht_ne).mp hq₂
      have hP1 := allPrimes_residue_and_bonus_valuation (by omega : 1 ≤ m₁) (by omega : m₁ ≤ n₁)
        h₁ hp₁ hdvd₁ (le_trans hm₁₂ hm₂_q₁)
      have hP2 := allPrimes_residue_and_bonus_valuation (by omega : 1 ≤ m₂) (by omega : m₂ ≤ n₂)
        h₂ hp₁ hdvd₁ hm₂_q₁
      have hP1' := allPrimes_residue_and_bonus_valuation (by omega : 1 ≤ m₁) (by omega : m₁ ≤ n₁)
        h₁ hp₂ hdvd₂ (le_trans hm₁₂ hm₂_q₂)
      have hP2' := allPrimes_residue_and_bonus_valuation (by omega : 1 ≤ m₂) (by omega : m₂ ≤ n₂)
        h₂ hp₂ hdvd₂ hm₂_q₂
      exact SingmastersConjecture.Outer.two_coprime_moduli_ratio_lt hm₁ hm₁₂ h2m₁ h2m₂ h₁ h₂
        (allPrimePows_pairwise_coprime ht_ne _ hq₁ _ hq₂ hqne)
        (by omega) (pos_of_mem_allPrimePows hq₂)
        hP1.1 hP2.1 hP1'.1 hP2'.1 hP1.2.1 hP2.2.1 hprod
  exact ⟨hn_lt, SingmastersConjecture.Outer.log_diff_lt_of_ratio_lt hm₁ hm₁₂ h2m₁ h₁ h₂ hn_lt⟩

/-! ## Section 4: All-Primes Theorem D & `AllPrimesBulkSmoothnessHypothesis` (`BS_all`) -/

open Classical in
/-- **All-Primes Theorem D (`allPrimes_bulk_smoothness_dichotomy`)**: Upgrades Theorem D
(`bulk_smoothness_dichotomy`) from `largePrimePows m_r t` to `allRoughPart Y t` across **all**
primes `p ∣ t` (including small primes with `p ^ padicValNat p t > Y`). -/
theorem allPrimes_bulk_smoothness_dichotomy {t r : ℕ} (hr : 2 ≤ r)
    (ns ms : Fin r → ℕ)
    (hms_mono : StrictMono ms)
    (hms_ge2 : ∀ i : Fin r, 2 ≤ ms i)
    (h2m : ∀ i : Fin r, 2 * ms i ≤ ns i)
    (hchoose : ∀ i : Fin r, (ns i).choose (ms i) = t)
    {η Y : ℝ} (hη : 0 < η)
    (hsep_log : ∀ (i : ℕ) (hi : i + 1 < r),
      η ≤ Real.log ((ns ⟨i, by omega⟩ : ℝ) / (ns ⟨i + 1, hi⟩ : ℝ)))
    (hY : Real.sqrt (r : ℝ) * (ms ⟨r - 1, by omega⟩ : ℝ) < Y) :
    let m_r := ms ⟨r - 1, by omega⟩
    let n_1 := ns ⟨0, by omega⟩
    allRoughPart Y t ≤ 2 * r * m_r * n_1 ∨
    (r : ℝ) ≤
      (Nat.ceil (Real.log ((r * m_r : ℕ) : ℝ) / η) : ℝ) *
        max 3 (1 + 2 * Real.log ((n_1 : ℝ) / ((m_r - 1 : ℕ) : ℝ)) /
          Real.log (Y / (Real.sqrt (r : ℝ) * (m_r : ℝ)))) :=
  SingmastersConjecture.Outer.allPrimePows_bulk_smoothness_dichotomy
    hr ns ms hms_mono hms_ge2 h2m hchoose hη hsep_log hY

/-- **All-Primes Bulk Smoothness Hypothesis (`BS_all`)**: strictly weaker than
`BulkSmoothnessHypothesis` because `allRoughPart` retains small primes `p ≤ 2*C*√(log t)` whose
prime power `p ^ padicValNat p t` exceeds `(log t)^A`. -/
def AllPrimesBulkSmoothnessHypothesis : Prop :=
  ∀ (c C A : ℝ), 0 < c → c < C → 1 ≤ A →
    ∃ T : ℕ, ∀ t ≥ T, ∀ n m : ℕ,
      (n, m) ∈ leftHalfSet t →
      c * Real.sqrt (Real.log (t : ℝ)) ≤ (m : ℝ) →
      (m : ℝ) ≤ C * Real.sqrt (Real.log (t : ℝ)) →
      2 * C ^ 2 * Real.log (t : ℝ) * (n : ℝ) <
        (allRoughPart (Real.log (t : ℝ) ^ A) t : ℝ)

/-- `BulkSmoothnessHypothesis` implies the weaker `AllPrimesBulkSmoothnessHypothesis`. -/
theorem bsa_implies_allPrimes_bsa (hBS : BulkSmoothnessHypothesis) :
    AllPrimesBulkSmoothnessHypothesis := by
  classical
  intro c C A hc hcC hA
  obtain ⟨T, hT⟩ := hBS c C A hc hcC hA
  refine ⟨max 2 T, fun t ht n m hmem hlo hhi => ?_⟩
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
  have hlt := hT t (le_trans (le_max_right _ _) ht) n m hmem hlo hhi
  set M := ⌊2 * C * Real.sqrt (Real.log (t : ℝ))⌋₊
  set Y := Real.log (t : ℝ) ^ A
  have hsub : (largePrimePows M t).filter (fun q : ℕ => Y < (q : ℝ)) ⊆
      (t.primeFactors.image (fun p => p ^ padicValNat p t)).filter
        (fun q : ℕ => Y < (q : ℝ)) :=
    Finset.filter_subset_filter _ fun q hq => by
      obtain ⟨p, hp, hdvd, _, rfl⟩ := (mem_largePrimePows (by omega)).mp hq
      exact Finset.mem_image.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩, rfl⟩
  have hprod_le :
      ∏ q ∈ (largePrimePows M t).filter (fun q : ℕ => Y < (q : ℝ)), q ≤ allRoughPart Y t := by
    unfold allRoughPart
    refine Finset.prod_le_prod_of_subset_of_one_le' hsub fun q hq _ => ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hq).1
    exact Nat.succ_le_of_lt (pow_pos (Nat.pos_of_mem_primeFactors hp) _)
  exact lt_of_lt_of_le hlt (by exact_mod_cast hprod_le)

/-- **Conditional `o(√(log t))` bound under `AllPrimesBulkSmoothnessHypothesis` (`BS_all`)**. -/
theorem multiplicity_isLittleO_sqrt_log_of_allPrimes_bsa
    (hBS : AllPrimesBulkSmoothnessHypothesis) :
    (fun t : ℕ => (N t : ℝ)) =o[atTop] (fun t : ℕ => Real.sqrt (Real.log (t : ℝ))) := by
  refine SingmastersConjecture.Outer.multiplicity_isLittleO_of_smallWindow tendsto_id
    fun {C} hC => ?_
  refine SingmastersConjecture.Outer.smallWindow_isLittleO_of_meso tendsto_id hC
    fun {c} hc hcC => ?_
  rw [Asymptotics.isLittleO_iff]; intro ε hε
  set A := max 2 (1 + 12 * C ^ 2 / (c * ε))
  have hA2 : 2 ≤ A := le_max_left _ _
  have hA_sub : 12 * C ^ 2 / (c * ε) ≤ A - 1 := by
    linarith [le_max_right 2 (1 + 12 * C ^ 2 / (c * ε))]
  obtain ⟨T_BS, hT_BS⟩ := hBS c C A hc hcC (by linarith)
  obtain ⟨L_req, hL16, hred⟩ :=
    SingmastersConjecture.Outer.mesoWindow_card_le_of_e2 hc hcC hε hA2 hA_sub
  have hlog_tend : Tendsto (fun t : ℕ => Real.log (t : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (max 16 T_BS), hlog_tend.eventually_ge_atTop L_req]
    with t ht hL_req
  have ht16 : 16 ≤ t := le_trans (le_max_left _ _) ht
  have htBS : T_BS ≤ t := le_trans (le_max_right _ _) ht
  have hL_pos : 0 < Real.log (t : ℝ) := lt_of_lt_of_le (by norm_num) (le_trans hL16 hL_req)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine hred t ht16 hL_req fun hr ns ms hms_mono hmem hms_ge2 hsep_log hr_mr hmr_le hY => ?_
  have hD := allPrimes_bulk_smoothness_dichotomy hr ns ms hms_mono hms_ge2
    (fun i => (hmem i).1.2) (fun i => (hmem i).1.1) (by positivity : 0 < 1 / (2 * C ^ 2))
    hsep_log hY
  refine hD.resolve_left fun hE1 => ?_
  let m_r := ms ⟨(mesoWindowSet c C t).ncard - 1, by omega⟩; let n_1 := ns ⟨0, by omega⟩
  have hBS_1 := hT_BS t htBS n_1 (ms ⟨0, by omega⟩)
    (hmem ⟨0, by omega⟩).1 (hmem ⟨0, by omega⟩).2.1 (hmem ⟨0, by omega⟩).2.2
  have hr_le_C : ((mesoWindowSet c C t).ncard : ℝ) ≤ C * Real.sqrt (Real.log (t : ℝ)) :=
    (by exact_mod_cast hr_mr : ((mesoWindowSet c C t).ncard : ℝ) ≤ (m_r : ℝ)).trans hmr_le
  have h2rm : 2 * ((mesoWindowSet c C t).ncard : ℝ) * (m_r : ℝ) ≤
      2 * C ^ 2 * Real.log (t : ℝ) := by
    have hmul := mul_le_mul hr_le_C hmr_le (Nat.cast_nonneg _) (by positivity)
    nlinarith [Real.mul_self_sqrt hL_pos.le]
  have hE1R : (allRoughPart (Real.log (t : ℝ) ^ A) t : ℝ) ≤
      2 * ((mesoWindowSet c C t).ncard : ℝ) * (m_r : ℝ) * (n_1 : ℝ) := by exact_mod_cast hE1
  have h3 := mul_le_mul_of_nonneg_right h2rm (Nat.cast_nonneg (α := ℝ) n_1)
  change 2 * C ^ 2 * Real.log (t : ℝ) * (n_1 : ℝ) <
    (allRoughPart (Real.log (t : ℝ) ^ A) t : ℝ) at hBS_1
  linarith only [hBS_1, hE1R, h3]

end SingmastersConjecture.Outer
