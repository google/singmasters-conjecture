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

This module removes the small-prime restriction `p > M` from the multi-block prime-power incidence
machinery of `BulkSmoothness.lean`, formalizing the Campaign 3 & 4 Kummer carry-coupling theorems:

1. **All-Primes Prime-Power Family `allPrimePows`**:
   Exact prime-power divisors `q = p ^ padicValNat p t ≥ M` across **all** primes `p ∣ t`
   (including small primes `p ≤ M` with large prime power `p ^ padicValNat p t ≥ M`).
2. **Universal All-Primes Lemma P & Exact Carry-Duality Identity
   (`allPrimes_residue_and_bonus_valuation`)**:
   For **any** prime `p ∣ t` and **any** `1 ≤ m ≤ n` with `n.choose m = t` and
   `m ≤ q := p ^ padicValNat p t`, we have `n % q < m`, `1 ≤ n / q`, `q ∣ (n - n % q)`, and the
   exact carry-duality valuation identity
   `padicValNat p (n - n % q) =`
   `  padicValNat p t + padicValNat p m + padicValNat p ((m - 1).choose (n % q))`
   (in particular `padicValNat p (n - n % q) = 2 * padicValNat p t` at the boundary `m = q`).
3. **Hypothesis-Free Two-Prime-Power Bound (`two_allPrimePows_linear_bound`)**:
   Any two distinct `q₁, q₂ ∈ allPrimePows m₂ t` with `2 * (m₂ - 1) * n₁ ≤ q₁ * q₂` force
   `n₁ < m₁ * n₂` and `(m₂ - m₁) * log t < m₁ * m₂ * log (m₁ * m₂)`.
4. **All-Primes Theorem D (`allPrimes_bulk_smoothness_dichotomy`) and
   `AllPrimesBulkSmoothnessHypothesis` (`BS_all`)**:
   Upgrades `BulkSmoothnessHypothesis` to `allRoughPart`, proving `BS ⟹ BS_all` and
   `BS_all ⟹ N(t) = o(√(log t))`.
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
  have hpne : p₁ ≠ p₂ := by
    rintro rfl
    exact hne rfl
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
  · subst ht
    simp [largePrimePows, allPrimePows]
  · intro q hq
    obtain ⟨p, hp, hdvd, hMp, rfl⟩ := (mem_largePrimePows ht).mp hq
    have : Fact p.Prime := ⟨hp⟩
    have hv : 1 ≤ padicValNat p t := one_le_padicValNat_of_dvd ht hdvd
    have hp_le : p ≤ p ^ padicValNat p t := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ padicValNat p t := Nat.pow_le_pow_right hp.pos hv
    exact (mem_allPrimePows ht).mpr ⟨p, hp, hdvd, rfl, by omega⟩

/-! ## Section 2: Universal All-Primes Lemma P & Exact Carry-Duality Valuation Identity -/

private lemma factorization_lt_of_lt_pow {p a k : ℕ} (_hp : p.Prime) (hk0 : 0 < k)
    (hk : k < p ^ a) : k.factorization p < a := by
  by_contra hge
  have ha_le : a ≤ k.factorization p := by omega
  have hdvd : p ^ a ∣ k := dvd_trans (Nat.pow_dvd_pow p ha_le) (Nat.ordProj_dvd k p)
  have hle := Nat.le_of_dvd hk0 hdvd
  omega

private lemma factorization_sub_eq_of_lt_pow {p a k : ℕ} (hp : p.Prime) (hk0 : 0 < k)
    (hk : k < p ^ a) : (p ^ a - k).factorization p = k.factorization p := by
  have hk_lt : k.factorization p < a := factorization_lt_of_lt_pow hp hk0 hk
  have hsub_lt : (p ^ a - k).factorization p < a :=
    factorization_lt_of_lt_pow hp (by omega) (by omega)
  have hle1 : k.factorization p ≤ (p ^ a - k).factorization p := by
    have h1 : p ^ k.factorization p ∣ p ^ a := Nat.pow_dvd_pow p (by omega)
    have h2 : p ^ k.factorization p ∣ k := Nat.ordProj_dvd k p
    exact (hp.pow_dvd_iff_le_factorization (by omega)).mp (Nat.dvd_sub h1 h2)
  have hle2 : (p ^ a - k).factorization p ≤ k.factorization p := by
    have h1 : p ^ (p ^ a - k).factorization p ∣ p ^ a := Nat.pow_dvd_pow p (by omega)
    have h2 : p ^ (p ^ a - k).factorization p ∣ p ^ a - k := Nat.ordProj_dvd (p ^ a - k) p
    have hsub : p ^ a - (p ^ a - k) = k := by omega
    have hd : p ^ (p ^ a - k).factorization p ∣ k := by
      have hd0 := Nat.dvd_sub h1 h2
      rwa [hsub] at hd0
    exact (hp.pow_dvd_iff_le_factorization (by omega)).mp hd
  exact le_antisymm hle2 hle1

private lemma factorization_add_eq_of_pow_dvd {p a x k : ℕ} (hp : p.Prime)
    (hdvd : p ^ a ∣ x) (hk0 : 0 < k) (hk : k < p ^ a) :
    (x + k).factorization p = k.factorization p := by
  have hk_lt : k.factorization p < a := factorization_lt_of_lt_pow hp hk0 hk
  have hle1 : k.factorization p ≤ (x + k).factorization p := by
    have h1 : p ^ k.factorization p ∣ x := dvd_trans (Nat.pow_dvd_pow p (by omega)) hdvd
    have h2 : p ^ k.factorization p ∣ k := Nat.ordProj_dvd k p
    exact (hp.pow_dvd_iff_le_factorization (by omega)).mp (Nat.dvd_add h1 h2)
  have hlt_add : (x + k).factorization p < a := by
    by_contra hge
    have ha_le : a ≤ (x + k).factorization p := by omega
    have h1 : p ^ a ∣ x + k := dvd_trans (Nat.pow_dvd_pow p ha_le) (Nat.ordProj_dvd (x + k) p)
    have h2 : p ^ a ∣ k := by
      have hsub : (x + k) - x = k := by omega
      have hd0 := Nat.dvd_sub h1 hdvd
      rwa [hsub] at hd0
    have := Nat.le_of_dvd hk0 h2
    omega
  have hle2 : (x + k).factorization p ≤ k.factorization p := by
    have h1 : p ^ (x + k).factorization p ∣ x + k := Nat.ordProj_dvd (x + k) p
    have h2 : p ^ (x + k).factorization p ∣ x := dvd_trans (Nat.pow_dvd_pow p (by omega)) hdvd
    have hsub : (x + k) - x = k := by omega
    have hd : p ^ (x + k).factorization p ∣ k := by
      have hd0 := Nat.dvd_sub h1 h2
      rwa [hsub] at hd0
    exact (hp.pow_dvd_iff_le_factorization (by omega)).mp hd
  exact le_antisymm hle2 hle1

private lemma factorization_sub_eq_of_pow_dvd {p a x k : ℕ} (hp : p.Prime)
    (hdvd : p ^ a ∣ x) (hk0 : 0 < k) (hk : k < p ^ a) (hkx : k < x) :
    (x - k).factorization p = k.factorization p := by
  have hk_lt : k.factorization p < a := factorization_lt_of_lt_pow hp hk0 hk
  have hle1 : k.factorization p ≤ (x - k).factorization p := by
    have h1 : p ^ k.factorization p ∣ x := dvd_trans (Nat.pow_dvd_pow p (by omega)) hdvd
    have h2 : p ^ k.factorization p ∣ k := Nat.ordProj_dvd k p
    exact (hp.pow_dvd_iff_le_factorization (by omega)).mp (Nat.dvd_sub h1 h2)
  have hlt_sub : (x - k).factorization p < a := by
    by_contra hge
    have ha_le : a ≤ (x - k).factorization p := by omega
    have h1 : p ^ a ∣ x - k := dvd_trans (Nat.pow_dvd_pow p ha_le) (Nat.ordProj_dvd (x - k) p)
    have h2 : p ^ a ∣ k := by
      have hsub : x - (x - k) = k := by omega
      have hd0 := Nat.dvd_sub hdvd h1
      rwa [hsub] at hd0
    have := Nat.le_of_dvd hk0 h2
    omega
  have hle2 : (x - k).factorization p ≤ k.factorization p := by
    have h1 : p ^ (x - k).factorization p ∣ x := dvd_trans (Nat.pow_dvd_pow p (by omega)) hdvd
    have h2 : p ^ (x - k).factorization p ∣ x - k := Nat.ordProj_dvd (x - k) p
    have hsub : x - (x - k) = k := by omega
    have hd : p ^ (x - k).factorization p ∣ k := by
      have hd0 := Nat.dvd_sub h1 h2
      rwa [hsub] at hd0
    exact (hp.pow_dvd_iff_le_factorization (by omega)).mp hd
  exact le_antisymm hle2 hle1

private lemma choose_pow_sub_one_factorization_eq_zero {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    ∀ j : ℕ, j < p ^ a → ((p ^ a - 1).choose j).factorization p = 0
  | 0, _ => by simp
  | j + 1, hj1 => by
    have ih := choose_pow_sub_one_factorization_eq_zero hp ha j (by omega)
    have hrel : (p ^ a - 1).choose (j + 1) * (j + 1) = (p ^ a - 1).choose j * (p ^ a - 1 - j) :=
      Nat.choose_succ_right_eq (p ^ a - 1) j
    have hpos1 : 0 < (p ^ a - 1).choose (j + 1) := Nat.choose_pos (by omega)
    have hpos0 : 0 < (p ^ a - 1).choose j := Nat.choose_pos (by omega)
    have hfac := congrArg (fun x => x.factorization p) hrel
    rw [Nat.factorization_mul hpos1.ne' (by omega),
      Nat.factorization_mul hpos0.ne' (by omega),
      Finsupp.add_apply, Finsupp.add_apply] at hfac
    have hsub : p ^ a - 1 - j = p ^ a - (j + 1) := by omega
    rw [hsub, factorization_sub_eq_of_lt_pow hp (by omega) hj1, ih] at hfac
    omega

/-- **Universal All-Primes Lemma P & Exact Carry-Duality Valuation Identity**:
For **any** prime `p ∣ t` and **any** `1 ≤ m ≤ n` with `n.choose m = t`, letting
`q := p ^ padicValNat p t`, if `m ≤ q`, then:
1. `n % q < m`,
2. `1 ≤ n / q`,
3. `q ∣ (n - n % q)` and `n = q * (n / q) + n % q`,
4. `padicValNat p (n - n % q) =`
   `padicValNat p t + padicValNat p m + padicValNat p ((m - 1).choose (n % q))`. -/
theorem allPrimes_residue_and_bonus_valuation {n m t p : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hchoose : n.choose m = t)
    (hp : p.Prime) (hdvd : p ∣ t) (hmq : m ≤ p ^ padicValNat p t) :
    let q := p ^ padicValNat p t
    n % q < m ∧
    1 ≤ n / q ∧
    q ∣ (n - n % q) ∧
    n = q * (n / q) + n % q ∧
    padicValNat p (n - n % q) =
      padicValNat p t + padicValNat p m + padicValNat p ((m - 1).choose (n % q)) := by
  intro q
  change m ≤ q at hmq
  have hq_pos : 0 < q := pow_pos hp.pos _
  have ht_pos : 0 < t := hchoose ▸ Nat.choose_pos hmn
  have ht_ne1 : t ≠ 1 := fun h1 => hp.not_dvd_one (h1 ▸ hdvd)
  have hm_lt_n : m < n := by
    by_contra hge
    have hmn_eq : n = m := by omega
    rw [hmn_eq, Nat.choose_self] at hchoose
    exact ht_ne1 hchoose.symm
  have hq_le_n : q ≤ n := pow_padicValNat_le_of_choose_eq hp (by omega) hchoose
  have hdiv_pos : 1 ≤ n / q := Nat.div_pos hq_le_n hq_pos
  have hdvd_mod : q ∣ (n - n % q) := ⟨n / q, by have := Nat.div_add_mod n q; omega⟩
  have hdm_eq : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
  have hdesc_eq : ∏ j ∈ Finset.range m, (n - j) = m.factorial * t := by
    rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose, hchoose]
  have hfac_eq :
      ∑ j ∈ Finset.range m, (n - j).factorization p =
        m.factorial.factorization p + t.factorization p := by
    have hne : ∀ j ∈ Finset.range m, n - j ≠ 0 := fun j hj => by
      have := Finset.mem_range.mp hj; omega
    rw [← Nat.factorization_prod_apply hne, hdesc_eq,
      Nat.factorization_mul (Nat.factorial_ne_zero m) ht_pos.ne', Finsupp.add_apply]
  obtain ⟨j₀, hj₀_mem, hj₀_max⟩ :=
    Finset.exists_max_image (Finset.range m) (fun j => (n - j).factorization p)
      (Finset.nonempty_range_iff.mpr (by omega))
  have hj₀_lt : j₀ < m := Finset.mem_range.mp hj₀_mem
  have hsplit :
      ∑ j ∈ Finset.range m, (n - j).factorization p =
        (n - j₀).factorization p +
          ∑ j ∈ (Finset.range m).erase j₀, (n - j).factorization p := by
    rw [← Finset.add_sum_erase _ _ hj₀_mem]
  have herase_eq :
      (Finset.range m).erase j₀ = Finset.range j₀ ∪ Finset.Ico (j₀ + 1) m := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range j₀) (Finset.Ico (j₀ + 1) m) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_range] at hj1
    rw [Finset.mem_Ico] at hj2
    omega
  have hle_left :
      ∑ j ∈ Finset.range j₀, (n - j).factorization p ≤ j₀.factorial.factorization p := by
    have hterm : ∀ j ∈ Finset.range j₀, (n - j).factorization p ≤ (j₀ - j).factorization p := by
      intro j hj
      have hj_lt : j < j₀ := Finset.mem_range.mp hj
      have hmax := hj₀_max j (Finset.mem_range.mpr (by omega))
      have h1 : p ^ (n - j).factorization p ∣ n - j := Nat.ordProj_dvd _ _
      have h2 : p ^ (n - j).factorization p ∣ n - j₀ :=
        dvd_trans (Nat.pow_dvd_pow p hmax) (Nat.ordProj_dvd _ _)
      have hsub : (n - j) - (n - j₀) = j₀ - j := by omega
      exact (hp.pow_dvd_iff_le_factorization (by omega)).mp (hsub ▸ Nat.dvd_sub h1 h2)
    have hprod_eq : ∏ j ∈ Finset.range j₀, (j₀ - j) = j₀.factorial := by
      rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
    have hne : ∀ j ∈ Finset.range j₀, j₀ - j ≠ 0 := fun j hj => by
      have := Finset.mem_range.mp hj; omega
    calc ∑ j ∈ Finset.range j₀, (n - j).factorization p
        ≤ ∑ j ∈ Finset.range j₀, (j₀ - j).factorization p := Finset.sum_le_sum hterm
      _ = (∏ j ∈ Finset.range j₀, (j₀ - j)).factorization p :=
          (Nat.factorization_prod_apply hne).symm
      _ = j₀.factorial.factorization p := by rw [hprod_eq]
  have hle_right :
      ∑ j ∈ Finset.Ico (j₀ + 1) m, (n - j).factorization p ≤
        (m - 1 - j₀).factorial.factorization p := by
    have hterm : ∀ j ∈ Finset.Ico (j₀ + 1) m,
        (n - j).factorization p ≤ (j - j₀).factorization p := by
      intro j hj
      have hj_ico := Finset.mem_Ico.mp hj
      have hmax := hj₀_max j (Finset.mem_range.mpr hj_ico.2)
      have h1 : p ^ (n - j).factorization p ∣ n - j := Nat.ordProj_dvd _ _
      have h2 : p ^ (n - j).factorization p ∣ n - j₀ :=
        dvd_trans (Nat.pow_dvd_pow p hmax) (Nat.ordProj_dvd _ _)
      have hsub : (n - j₀) - (n - j) = j - j₀ := by omega
      exact (hp.pow_dvd_iff_le_factorization (by omega)).mp (hsub ▸ Nat.dvd_sub h2 h1)
    have hreindex :
        ∑ j ∈ Finset.Ico (j₀ + 1) m, (j - j₀).factorization p =
          ∑ k ∈ Finset.range (m - 1 - j₀), (k + 1).factorization p := by
      refine Finset.sum_bij (fun j _ => j - j₀ - 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Ico] at hj₁ hj₂; omega
      · intro k hk
        rw [Finset.mem_range] at hk
        exact ⟨k + j₀ + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rw [Finset.mem_Ico] at hj
        rw [show j - j₀ - 1 + 1 = j - j₀ by omega]
    have hprod_fac : ∏ k ∈ Finset.range (m - 1 - j₀), (k + 1) = (m - 1 - j₀).factorial :=
      Finset.prod_range_add_one_eq_factorial _
    have hne : ∀ k ∈ Finset.range (m - 1 - j₀), k + 1 ≠ 0 := fun _ _ => Nat.succ_ne_zero _
    calc ∑ j ∈ Finset.Ico (j₀ + 1) m, (n - j).factorization p
        ≤ ∑ j ∈ Finset.Ico (j₀ + 1) m, (j - j₀).factorization p := Finset.sum_le_sum hterm
      _ = ∑ k ∈ Finset.range (m - 1 - j₀), (k + 1).factorization p := hreindex
      _ = (∏ k ∈ Finset.range (m - 1 - j₀), (k + 1)).factorization p :=
          (Nat.factorization_prod_apply hne).symm
      _ = (m - 1 - j₀).factorial.factorization p := by rw [hprod_fac]
  have hfac_m_decomp :
      m.factorial.factorization p =
        m.factorization p + ((m - 1).choose j₀).factorization p +
          j₀.factorial.factorization p + (m - 1 - j₀).factorial.factorization p := by
    have hm_fac : m.factorial = m * (m - 1).factorial :=
      (Nat.mul_factorial_pred (by omega : m ≠ 0)).symm
    have hch_fac :
        (m - 1).choose j₀ * j₀.factorial * (m - 1 - j₀).factorial = (m - 1).factorial :=
      Nat.choose_mul_factorial_mul_factorial (by omega)
    have hch_pos : 0 < (m - 1).choose j₀ := Nat.choose_pos (by omega)
    rw [hm_fac, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _), Finsupp.add_apply,
      ← hch_fac,
      Nat.factorization_mul (mul_ne_zero hch_pos.ne' (Nat.factorial_ne_zero _))
        (Nat.factorial_ne_zero _),
      Nat.factorization_mul hch_pos.ne' (Nat.factorial_ne_zero _),
      Finsupp.add_apply, Finsupp.add_apply]
    omega
  have herase_le :
      ∑ j ∈ (Finset.range m).erase j₀, (n - j).factorization p ≤ m.factorial.factorization p := by
    rw [herase_eq, Finset.sum_union hdisj, hfac_m_decomp]
    omega
  have ht_le_j₀ : padicValNat p t ≤ (n - j₀).factorization p := by
    have : t.factorization p = padicValNat p t := Nat.factorization_def t hp
    omega
  have hq_dvd_sub : p ^ padicValNat p t ∣ n - j₀ :=
    dvd_trans (Nat.pow_dvd_pow p ht_le_j₀) (Nat.ordProj_dvd (n - j₀) p)
  obtain ⟨u, hu⟩ : ∃ u, n - j₀ = q * u := id hq_dvd_sub
  have hn_eq : n = q * u + j₀ := by omega
  have hj₀_lt_q : j₀ < q := lt_of_lt_of_le hj₀_lt hmq
  have hmod : n % q = j₀ := by
    rw [hn_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hj₀_lt_q]
  have heq_left :
      ∑ j ∈ Finset.range j₀, (n - j).factorization p = j₀.factorial.factorization p := by
    have hterm_eq : ∀ j ∈ Finset.range j₀,
        (n - j).factorization p = (j₀ - j).factorization p := by
      intro j hj
      have hj_lt : j < j₀ := Finset.mem_range.mp hj
      have hadd : n - j = (n - j₀) + (j₀ - j) := by omega
      rw [hadd]
      exact factorization_add_eq_of_pow_dvd hp hq_dvd_sub (by omega)
        (show j₀ - j < q by omega)
    have hprod_eq : ∏ j ∈ Finset.range j₀, (j₀ - j) = j₀.factorial := by
      rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
    have hne : ∀ j ∈ Finset.range j₀, j₀ - j ≠ 0 := fun j hj => by
      have := Finset.mem_range.mp hj; omega
    calc ∑ j ∈ Finset.range j₀, (n - j).factorization p
        = ∑ j ∈ Finset.range j₀, (j₀ - j).factorization p := Finset.sum_congr rfl hterm_eq
      _ = (∏ j ∈ Finset.range j₀, (j₀ - j)).factorization p :=
          (Nat.factorization_prod_apply hne).symm
      _ = j₀.factorial.factorization p := by rw [hprod_eq]
  have heq_right :
      ∑ j ∈ Finset.Ico (j₀ + 1) m, (n - j).factorization p =
        (m - 1 - j₀).factorial.factorization p := by
    have hterm_eq : ∀ j ∈ Finset.Ico (j₀ + 1) m,
        (n - j).factorization p = (j - j₀).factorization p := by
      intro j hj
      have hj_ico := Finset.mem_Ico.mp hj
      have hsub : n - j = (n - j₀) - (j - j₀) := by omega
      rw [hsub]
      exact factorization_sub_eq_of_pow_dvd hp hq_dvd_sub (by omega)
        (show j - j₀ < q by omega) (by omega)
    have hreindex :
        ∑ j ∈ Finset.Ico (j₀ + 1) m, (j - j₀).factorization p =
          ∑ k ∈ Finset.range (m - 1 - j₀), (k + 1).factorization p := by
      refine Finset.sum_bij (fun j _ => j - j₀ - 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Ico] at hj₁ hj₂; omega
      · intro k hk
        rw [Finset.mem_range] at hk
        exact ⟨k + j₀ + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rw [Finset.mem_Ico] at hj
        rw [show j - j₀ - 1 + 1 = j - j₀ by omega]
    have hprod_fac : ∏ k ∈ Finset.range (m - 1 - j₀), (k + 1) = (m - 1 - j₀).factorial :=
      Finset.prod_range_add_one_eq_factorial _
    have hne : ∀ k ∈ Finset.range (m - 1 - j₀), k + 1 ≠ 0 := fun _ _ => Nat.succ_ne_zero _
    calc ∑ j ∈ Finset.Ico (j₀ + 1) m, (n - j).factorization p
        = ∑ j ∈ Finset.Ico (j₀ + 1) m, (j - j₀).factorization p := Finset.sum_congr rfl hterm_eq
      _ = ∑ k ∈ Finset.range (m - 1 - j₀), (k + 1).factorization p := hreindex
      _ = (∏ k ∈ Finset.range (m - 1 - j₀), (k + 1)).factorization p :=
          (Nat.factorization_prod_apply hne).symm
      _ = (m - 1 - j₀).factorial.factorization p := by rw [hprod_fac]
  refine ⟨by omega, hdiv_pos, hdvd_mod, hdm_eq, ?_⟩
  rw [hmod]
  rw [← Nat.factorization_def (n - j₀) hp, ← Nat.factorization_def t hp,
    ← Nat.factorization_def m hp, ← Nat.factorization_def ((m - 1).choose j₀) hp]
  rw [herase_eq, Finset.sum_union hdisj, heq_left, heq_right] at hsplit
  omega

/-- **Boundary Carry-Duality Exactness**: when `m = p ^ padicValNat p t`, the unique multiple of
`q = p ^ padicValNat p t` in `(n - m, n]` carries exact valuation `2 * padicValNat p t`! -/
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
  have hmod_lt : n % p ^ padicValNat p t < p ^ padicValNat p t := heq ▸ hP.1
  have hch_zero : padicValNat p ((m - 1).choose (n % p ^ padicValNat p t)) = 0 := by
    rw [heq, ← Nat.factorization_def _ hp]
    exact choose_pow_sub_one_factorization_eq_zero hp ha (n % p ^ padicValNat p t) hmod_lt
  have hm_val : padicValNat p m = padicValNat p t := by
    rw [heq, padicValNat.prime_pow]
  rw [hP.2.2.2.2, hm_val, hch_zero]
  omega

/-! ## Section 3: Hypothesis-Free Two-Prime-Power Linear Bound (`c4-smoothblock` Theorem 3(2)) -/

private lemma int_le_abs_of_dvd' {a b : ℤ} (hb : b ≠ 0) (h : a ∣ b) : a ≤ |b| :=
  Int.le_of_dvd (abs_pos.mpr hb) (by
    rcases abs_choice b with h' | h'
    · rwa [h']
    · rw [h']; exact h.neg_right)

private lemma log_diff_lt_of_ratio_lt' {t n₁ m₁ n₂ m₂ : ℕ}
    (hm₁ : 2 ≤ m₁) (hm₁₂ : m₁ ≤ m₂) (h2m₁ : 2 * m₁ ≤ n₁)
    (h₁ : n₁.choose m₁ = t) (h₂ : n₂.choose m₂ = t)
    (hlt_n : n₁ < m₁ * n₂) :
    ((m₂ : ℝ) - (m₁ : ℝ)) * Real.log (t : ℝ) <
      (m₁ : ℝ) * (m₂ : ℝ) * Real.log ((m₁ * m₂ : ℕ) : ℝ) := by
  have ht_ge2 : 2 ≤ t := by
    have hle : n₁ ≤ n₁.choose m₁ := le_choose_of_one_le_of_lt (by omega) (by omega)
    omega
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := by positivity
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := by exact_mod_cast (show 0 < m₂ by omega)
  have hm₁₂_gt1 : (1 : ℝ) < ((m₁ * m₂ : ℕ) : ℝ) := by
    have : 4 ≤ m₁ * m₂ := by nlinarith
    exact_mod_cast (show 1 < m₁ * m₂ by omega)
  have hlog_m₁₂_pos : 0 < Real.log ((m₁ * m₂ : ℕ) : ℝ) := Real.log_pos hm₁₂_gt1
  rcases eq_or_lt_of_le hm₁₂ with rfl | hm_lt
  · simp only [sub_self, zero_mul]
    positivity
  · have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast (show 0 < n₁ by omega)
    have hdiv_lt : (n₁ : ℝ) / ((m₁ * m₂ : ℕ) : ℝ) < (n₂ : ℝ) / (m₂ : ℝ) := by
      have hltR : (n₁ : ℝ) < (m₁ : ℝ) * (n₂ : ℝ) := by exact_mod_cast hlt_n
      push_cast
      rw [div_lt_div_iff₀ (by positivity) hm₂_pos]
      nlinarith
    have hpow_lt :
        ((n₁ : ℝ) / ((m₁ * m₂ : ℕ) : ℝ)) ^ m₂ < ((n₂ : ℝ) / (m₂ : ℝ)) ^ m₂ :=
      pow_lt_pow_left₀ hdiv_lt (by positivity) (by omega)
    have hpow_le : ((n₂ : ℝ) / (m₂ : ℝ)) ^ m₂ ≤ (n₁ : ℝ) ^ m₁ := by
      have h1 := (choose_eq_scale_pow_bounds h₁ h₂ (by omega)).1
      have hfac : (1 : ℝ) ≤ (m₁.factorial : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos m₁)
      exact h1.trans (div_le_self (by positivity) hfac)
    have hpow_strict : ((n₁ : ℝ) / ((m₁ * m₂ : ℕ) : ℝ)) ^ m₂ < (n₁ : ℝ) ^ m₁ :=
      lt_of_lt_of_le hpow_lt hpow_le
    have hm₁₂_pos : (0 : ℝ) < ((m₁ * m₂ : ℕ) : ℝ) := by
      exact_mod_cast (by nlinarith : 0 < m₁ * m₂)
    have hlog_strict := Real.log_lt_log (by positivity) hpow_strict
    rw [Real.log_pow, Real.log_pow, Real.log_div hn₁_pos.ne' hm₁₂_pos.ne'] at hlog_strict
    have hdiff_n₁ :
        ((m₂ : ℝ) - (m₁ : ℝ)) * Real.log (n₁ : ℝ) <
          (m₂ : ℝ) * Real.log ((m₁ * m₂ : ℕ) : ℝ) := by
      linarith
    have hlog_t_le : Real.log (t : ℝ) ≤ (m₁ : ℝ) * Real.log (n₁ : ℝ) := by
      have ht_le : (t : ℝ) ≤ (n₁ : ℝ) ^ m₁ := by
        have h1 : t ≤ m₁.factorial * t :=
          Nat.le_mul_of_pos_left t (Nat.factorial_pos m₁)
        have h2 : m₁.factorial * t ≤ n₁ ^ m₁ := by
          rw [← h₁]; exact factorial_mul_choose_le_pow n₁ m₁
        exact_mod_cast h1.trans h2
      calc Real.log (t : ℝ) ≤ Real.log ((n₁ : ℝ) ^ m₁) :=
            Real.log_le_log (by positivity) ht_le
        _ = (m₁ : ℝ) * Real.log (n₁ : ℝ) := Real.log_pow _ _
    have hm_diff_pos : (0 : ℝ) < (m₂ : ℝ) - (m₁ : ℝ) := by
      have : (m₁ : ℝ) < (m₂ : ℝ) := by exact_mod_cast hm_lt
      linarith
    calc ((m₂ : ℝ) - (m₁ : ℝ)) * Real.log (t : ℝ)
        ≤ ((m₂ : ℝ) - (m₁ : ℝ)) * ((m₁ : ℝ) * Real.log (n₁ : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_t_le hm_diff_pos.le
      _ = (m₁ : ℝ) * (((m₂ : ℝ) - (m₁ : ℝ)) * Real.log (n₁ : ℝ)) := by ring
      _ < (m₁ : ℝ) * ((m₂ : ℝ) * Real.log ((m₁ * m₂ : ℕ) : ℝ)) :=
          mul_lt_mul_of_pos_left hdiff_n₁ hm₁_pos
      _ = (m₁ : ℝ) * (m₂ : ℝ) * Real.log ((m₁ * m₂ : ℕ) : ℝ) := by ring

/-- **Hypothesis-Free Two-Prime-Power Linear Bound (`c4-smoothblock` Theorem 3(2))**:
If `(n₁, m₁)` and `(n₂, m₂)` are left-half solutions to `C(n, m) = t` with `2 ≤ m₁ ≤ m₂`, and
`q₁ ≠ q₂` are any two distinct prime powers in `allPrimePows m₂ t` (including small primes with
`p ^ padicValNat p t ≥ m₂`) satisfying `2 * (m₂ - 1) * n₁ ≤ q₁ * q₂`, then:
1. `n₁ < m₁ * n₂`, and
2. `(m₂ - m₁) * log t < m₁ * m₂ * log (m₁ * m₂)`. -/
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
    · have hn_eq : n₁ = n₂ := choose_eq_imp_left_eq ht_ge2 h₁ h₂
      rw [hn_eq]
      nlinarith
    · have hn₂_lt_n₁ : n₂ < n₁ := lt_of_choose_eq_of_lt h₂ h₁ h2m₂ hm_lt
      have ht_ne : t ≠ 0 := by omega
      obtain ⟨p₁, hp₁, hdvd₁, hq₁_eq, hm₂_q₁⟩ := (mem_allPrimePows ht_ne).mp hq₁
      obtain ⟨p₂, hp₂, hdvd₂, hq₂_eq, hm₂_q₂⟩ := (mem_allPrimePows ht_ne).mp hq₂
      have hcop_qq' : Nat.Coprime q₁ q₂ :=
        allPrimePows_pairwise_coprime ht_ne q₁ hq₁ q₂ hq₂ hqne
      have hP1 := allPrimes_residue_and_bonus_valuation (by omega : 1 ≤ m₁) (by omega : m₁ ≤ n₁)
        h₁ hp₁ hdvd₁ (hq₁_eq ▸ le_trans hm₁₂ hm₂_q₁)
      have hP2 := allPrimes_residue_and_bonus_valuation (by omega : 1 ≤ m₂) (by omega : m₂ ≤ n₂)
        h₂ hp₁ hdvd₁ (hq₁_eq ▸ hm₂_q₁)
      have hP1' := allPrimes_residue_and_bonus_valuation (by omega : 1 ≤ m₁) (by omega : m₁ ≤ n₁)
        h₁ hp₂ hdvd₂ (hq₂_eq ▸ le_trans hm₁₂ hm₂_q₂)
      have hP2' := allPrimes_residue_and_bonus_valuation (by omega : 1 ≤ m₂) (by omega : m₂ ≤ n₂)
        h₂ hp₂ hdvd₂ (hq₂_eq ▸ hm₂_q₂)
      rw [← hq₁_eq] at hP1 hP2
      rw [← hq₂_eq] at hP1' hP2'
      set j₁ := n₁ % q₁
      set j₂ := n₂ % q₁
      set j₁' := n₁ % q₂
      set j₂' := n₂ % q₂
      set u₁ := n₁ / q₁
      set u₂ := n₂ / q₁
      set u₁' := n₁ / q₂
      set u₂' := n₂ / q₂
      have hq_u₁ : q₁ * u₁ + j₁ = n₁ := Nat.div_add_mod n₁ q₁
      have hq_u₂ : q₁ * u₂ + j₂ = n₂ := Nat.div_add_mod n₂ q₁
      have hq'_u₁ : q₂ * u₁' + j₁' = n₁ := Nat.div_add_mod n₁ q₂
      have hq'_u₂ : q₂ * u₂' + j₂' = n₂ := Nat.div_add_mod n₂ q₂
      set a₁ : ℤ := ((q₁ * u₁ : ℕ) : ℤ)
      set a₂ : ℤ := ((q₁ * u₂ : ℕ) : ℤ)
      set b₁ : ℤ := ((q₂ * u₁' : ℕ) : ℤ)
      set b₂ : ℤ := ((q₂ * u₂' : ℕ) : ℤ)
      set d₁ : ℤ := (j₁ : ℤ) - (j₁' : ℤ)
      set d₂ : ℤ := (j₂ : ℤ) - (j₂' : ℤ)
      have ha₁ : a₁ = (n₁ : ℤ) - (j₁ : ℤ) := by
        have : ((q₁ * u₁ + j₁ : ℕ) : ℤ) = (n₁ : ℤ) := by exact_mod_cast hq_u₁
        push_cast at this; dsimp only [a₁]; push_cast; linarith
      have ha₂ : a₂ = (n₂ : ℤ) - (j₂ : ℤ) := by
        have : ((q₁ * u₂ + j₂ : ℕ) : ℤ) = (n₂ : ℤ) := by exact_mod_cast hq_u₂
        push_cast at this; dsimp only [a₂]; push_cast; linarith
      have hb₁ : b₁ = (n₁ : ℤ) - (j₁' : ℤ) := by
        have : ((q₂ * u₁' + j₁' : ℕ) : ℤ) = (n₁ : ℤ) := by exact_mod_cast hq'_u₁
        push_cast at this; dsimp only [b₁]; push_cast; linarith
      have hb₂ : b₂ = (n₂ : ℤ) - (j₂' : ℤ) := by
        have : ((q₂ * u₂' + j₂' : ℕ) : ℤ) = (n₂ : ℤ) := by exact_mod_cast hq'_u₂
        push_cast at this; dsimp only [b₂]; push_cast; linarith
      have hminor_eq : a₁ * b₂ - a₂ * b₁ = a₁ * d₂ - a₂ * d₁ := by
        have hba₁ : b₁ = a₁ + d₁ := by linarith
        have hba₂ : b₂ = a₂ + d₂ := by linarith
        rw [hba₁, hba₂]; ring
      have hminor_dvd : ((q₁ * q₂ : ℕ) : ℤ) ∣ a₁ * b₂ - a₂ * b₁ := by
        refine ⟨(u₁ : ℤ) * (u₂' : ℤ) - (u₂ : ℤ) * (u₁' : ℤ), ?_⟩
        dsimp only [a₁, a₂, b₁, b₂]; push_cast; ring
      have hd₁_abs : |d₁| ≤ ((m₂ - 1 : ℕ) : ℤ) := by
        have h1 : j₁ < m₁ := hP1.1
        have h2 : j₁' < m₁ := hP1'.1
        rw [abs_le]; dsimp only [d₁]; omega
      have hd₂_abs : |d₂| ≤ ((m₂ - 1 : ℕ) : ℤ) := by
        have h1 : j₂ < m₂ := hP2.1
        have h2 : j₂' < m₂ := hP2'.1
        rw [abs_le]; dsimp only [d₂]; omega
      have hminor_lt : |a₁ * b₂ - a₂ * b₁| < ((q₁ * q₂ : ℕ) : ℤ) := by
        rw [hminor_eq]
        have ha₁_nn : 0 ≤ a₁ := Nat.cast_nonneg _
        have ha₂_nn : 0 ≤ a₂ := Nat.cast_nonneg _
        have ha₁_le : a₁ ≤ (n₁ : ℤ) := by linarith [Nat.cast_nonneg (α := ℤ) j₁]
        have ha₂_lt : a₂ < (n₁ : ℤ) := by
          have : (n₂ : ℤ) < (n₁ : ℤ) := by exact_mod_cast hn₂_lt_n₁
          linarith [Nat.cast_nonneg (α := ℤ) j₂]
        have h1 : |a₁ * d₂ - a₂ * d₁| ≤ a₁ * |d₂| + a₂ * |d₁| := by
          calc |a₁ * d₂ - a₂ * d₁| ≤ |a₁ * d₂| + |a₂ * d₁| := abs_sub _ _
            _ = a₁ * |d₂| + a₂ * |d₁| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha₁_nn, abs_of_nonneg ha₂_nn]
        have h2 : a₁ * |d₂| + a₂ * |d₁| ≤ (a₁ + a₂) * ((m₂ - 1 : ℕ) : ℤ) := by
          nlinarith only [ha₁_nn, ha₂_nn, hd₁_abs, hd₂_abs]
        have hm₂_pos : (0 : ℤ) < ((m₂ - 1 : ℕ) : ℤ) := by omega
        have h3 : (a₁ + a₂) * ((m₂ - 1 : ℕ) : ℤ) < (2 * (n₁ : ℤ)) * ((m₂ - 1 : ℕ) : ℤ) := by
          nlinarith only [ha₁_le, ha₂_lt, hm₂_pos]
        have h4 : (2 * (n₁ : ℤ)) * ((m₂ - 1 : ℕ) : ℤ) ≤ ((q₁ * q₂ : ℕ) : ℤ) := by
          have hcast : ((2 * (m₂ - 1) * n₁ : ℕ) : ℤ) ≤ ((q₁ * q₂ : ℕ) : ℤ) := by
            exact_mod_cast hprod
          push_cast at hcast ⊢; linarith
        linarith
      have hminor_zero : a₁ * b₂ - a₂ * b₁ = 0 := by
        by_contra hne
        have hle := int_le_abs_of_dvd' hne hminor_dvd
        linarith
      have hq₁_pos : 0 < q₁ := pos_of_mem_allPrimePows hq₁
      have hq₂_pos : 0 < q₂ := pos_of_mem_allPrimePows hq₂
      have hu_prop : u₁ * u₂' = u₂ * u₁' := by
        have hZ : (q₁ * q₂ : ℤ) * ((u₁ : ℤ) * (u₂' : ℤ) - (u₂ : ℤ) * (u₁' : ℤ)) = 0 := by
          have : (q₁ * q₂ : ℤ) * ((u₁ : ℤ) * (u₂' : ℤ) - (u₂ : ℤ) * (u₁' : ℤ)) =
              a₁ * b₂ - a₂ * b₁ := by
            dsimp only [a₁, a₂, b₁, b₂]; push_cast; ring
          rw [this, hminor_zero]
        have hqq' : (q₁ * q₂ : ℤ) ≠ 0 := by positivity
        have hdiff0 := (mul_eq_zero.mp hZ).resolve_left hqq'
        exact_mod_cast sub_eq_zero.mp hdiff0
      set g := Nat.gcd u₁ u₂
      have hu₁_pos : 1 ≤ u₁ := hP1.2.1
      have hu₂_pos : 1 ≤ u₂ := hP2.2.1
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left u₂ (by omega)
      set w₁ := u₁ / g
      set w₂ := u₂ / g
      have hw₁_mul : g * w₁ = u₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left u₁ u₂)
      have hw₂_mul : g * w₂ = u₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right u₁ u₂)
      have hw₁_pos : 1 ≤ w₁ := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, mul_zero] at hw₁_mul; omega
      have hw₂_pos : 1 ≤ w₂ := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, mul_zero] at hw₂_mul; omega
      have hw_cop : Nat.Coprime w₁ w₂ := Nat.coprime_div_gcd_div_gcd hg_pos
      have hw_eq : w₁ * u₂' = w₂ * u₁' := by
        have h1 : g * (w₁ * u₂') = g * (w₂ * u₁') := by
          calc g * (w₁ * u₂') = (g * w₁) * u₂' := by ring
            _ = u₁ * u₂' := by rw [hw₁_mul]
            _ = u₂ * u₁' := hu_prop
            _ = (g * w₂) * u₁' := by rw [hw₂_mul]
            _ = g * (w₂ * u₁') := by ring
        exact Nat.eq_of_mul_eq_mul_left hg_pos h1
      obtain ⟨g', hg'⟩ := hw_cop.dvd_of_dvd_mul_left ⟨u₂', hw_eq.symm⟩
      have hqg_ne : q₁ * g ≠ q₂ * g' := by
        intro heq
        have hq₂_dvd_g : q₂ ∣ g := hcop_qq'.symm.dvd_of_dvd_mul_left ⟨g', heq⟩
        have hq₂_le_g : q₂ ≤ g := Nat.le_of_dvd hg_pos hq₂_dvd_g
        have hle1 : q₁ * q₂ ≤ q₁ * u₁ := by
          calc q₁ * q₂ ≤ q₁ * g := Nat.mul_le_mul_left q₁ hq₂_le_g
            _ = q₁ * (g * 1) := by ring
            _ ≤ q₁ * (g * w₁) := Nat.mul_le_mul_left q₁ (Nat.mul_le_mul_left g hw₁_pos)
            _ = q₁ * u₁ := by rw [hw₁_mul]
        have hle2 : q₁ * u₁ ≤ n₁ := by linarith [hq_u₁]
        have hm21 : 1 ≤ m₂ - 1 := by omega
        have hge : 2 * n₁ ≤ q₁ * q₂ := by
          calc 2 * n₁ = 2 * 1 * n₁ := by ring
            _ ≤ 2 * (m₂ - 1) * n₁ := Nat.mul_le_mul_right n₁ (Nat.mul_le_mul_left 2 hm21)
            _ ≤ q₁ * q₂ := hprod
        nlinarith only [hle1, hle2, hge, hm₁, h2m₁]
      have hdiff_w₁ : ((q₁ * g : ℕ) : ℤ) * (w₁ : ℤ) - ((q₂ * g' : ℕ) : ℤ) * (w₁ : ℤ) = -d₁ := by
        have h1 : ((q₁ * g : ℕ) : ℤ) * (w₁ : ℤ) = a₁ := by
          dsimp only [a₁]; rw [← hw₁_mul]; push_cast; ring
        have h2 : ((q₂ * g' : ℕ) : ℤ) * (w₁ : ℤ) = b₁ := by
          dsimp only [b₁]; rw [hg']; push_cast; ring
        rw [h1, h2, ha₁, hb₁]; dsimp only [d₁]; ring
      have hw₁_le : w₁ ≤ m₁ - 1 := by
        have h1 : |((q₁ * g : ℕ) : ℤ) - ((q₂ * g' : ℕ) : ℤ)| * (w₁ : ℤ) = |d₁| := by
          rw [← Nat.abs_cast w₁, ← abs_mul]
          have : (((q₁ * g : ℕ) : ℤ) - ((q₂ * g' : ℕ) : ℤ)) * (w₁ : ℤ) = -d₁ := by
            linarith only [hdiff_w₁]
          rw [this, abs_neg]
        have hge1 : (1 : ℤ) ≤ |((q₁ * g : ℕ) : ℤ) - ((q₂ * g' : ℕ) : ℤ)| := by
          have hneZ : ((q₁ * g : ℕ) : ℤ) - ((q₂ * g' : ℕ) : ℤ) ≠ 0 := by
            intro h0; exact hqg_ne (by exact_mod_cast sub_eq_zero.mp h0)
          exact Int.one_le_abs hneZ
        have hd₁_m₁ : |d₁| ≤ ((m₁ - 1 : ℕ) : ℤ) := by
          have h1' : j₁ < m₁ := hP1.1
          have h2' : j₁' < m₁ := hP1'.1
          rw [abs_le]; dsimp only [d₁]; omega
        have hZ : (w₁ : ℤ) ≤ ((m₁ - 1 : ℕ) : ℤ) := by
          nlinarith only [h1, hge1, hd₁_m₁, Nat.cast_nonneg (α := ℤ) w₁]
        exact_mod_cast hZ
      set A := q₁ * g
      have hA_gt_m₁ : m₁ < A := by
        have : q₁ ≤ A := Nat.le_mul_of_pos_right q₁ hg_pos
        omega
      have hn₁_eq : n₁ = A * w₁ + j₁ := by
        calc n₁ = q₁ * u₁ + j₁ := hq_u₁.symm
          _ = q₁ * (g * w₁) + j₁ := by rw [hw₁_mul]
          _ = A * w₁ + j₁ := by dsimp only [A]; ring
      have hn₂_ge_A : A ≤ n₂ := by
        have : A * w₂ ≤ n₂ := by
          calc A * w₂ = q₁ * (g * w₂) := by dsimp only [A]; ring
            _ = q₁ * u₂ := by rw [hw₂_mul]
            _ ≤ q₁ * u₂ + j₂ := Nat.le_add_right _ _
            _ = n₂ := hq_u₂
        calc A = A * 1 := (mul_one A).symm
          _ ≤ A * w₂ := Nat.mul_le_mul_left A hw₂_pos
          _ ≤ n₂ := this
      have hj₁_lt : j₁ < m₁ := hP1.1
      have hn₁_lt_Am₁ : n₁ < A * m₁ := by
        have hmul : A * w₁ ≤ A * (m₁ - 1) := Nat.mul_le_mul_left A hw₁_le
        have hdecomp : A * (m₁ - 1) + A = A * m₁ := by
          have hm1 : (m₁ - 1) + 1 = m₁ := by omega
          calc A * (m₁ - 1) + A = A * ((m₁ - 1) + 1) := by ring
            _ = A * m₁ := by rw [hm1]
        linarith only [hn₁_eq, hmul, hj₁_lt, hA_gt_m₁, hdecomp]
      calc n₁ < A * m₁ := hn₁_lt_Am₁
        _ = m₁ * A := Nat.mul_comm A m₁
        _ ≤ m₁ * n₂ := Nat.mul_le_mul_left m₁ hn₂_ge_A
  exact ⟨hn_lt, log_diff_lt_of_ratio_lt' hm₁ hm₁₂ h2m₁ h₁ h₂ hn_lt⟩

/-! ## Section 4: All-Primes Theorem D and `AllPrimesBulkSmoothnessHypothesis` (`BS_all`) -/

private lemma log_ratio_ge_mul_of_step' {r : ℕ} (ns : Fin r → ℕ)
    (hpos : ∀ i : Fin r, 1 ≤ ns i) {η : ℝ}
    (hsep : ∀ (i : ℕ) (hi : i + 1 < r),
      η ≤ Real.log ((ns ⟨i, by omega⟩ : ℝ) / (ns ⟨i + 1, hi⟩ : ℝ))) :
    ∀ (d a : ℕ) (had : a + d < r),
      (d : ℝ) * η ≤ Real.log ((ns ⟨a, by omega⟩ : ℝ) / (ns ⟨a + d, had⟩ : ℝ))
  | 0, a, had => by
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have h0 : (ns ⟨a, had⟩ : ℝ) ≠ 0 := by
      exact_mod_cast (show ns ⟨a, had⟩ ≠ 0 by have := hpos ⟨a, had⟩; omega)
    rw [div_self h0, Real.log_one]
  | d + 1, a, had => by
    have ih := log_ratio_ge_mul_of_step' ns hpos hsep d a (by omega)
    have hstep := hsep (a + d) had
    have hna : (0 : ℝ) < (ns ⟨a, by omega⟩ : ℝ) := by
      exact_mod_cast (show 0 < ns ⟨a, by omega⟩ by have := hpos ⟨a, by omega⟩; omega)
    have hnad : (0 : ℝ) < (ns ⟨a + d, by omega⟩ : ℝ) := by
      exact_mod_cast (show 0 < ns ⟨a + d, by omega⟩ by have := hpos ⟨a + d, by omega⟩; omega)
    have hnad1 : (0 : ℝ) < (ns ⟨a + d + 1, had⟩ : ℝ) := by
      exact_mod_cast (show 0 < ns ⟨a + d + 1, had⟩ by have := hpos ⟨a + d + 1, had⟩; omega)
    have hdiv_eq :
        (ns ⟨a, by omega⟩ : ℝ) / (ns ⟨a + (d + 1), had⟩ : ℝ) =
          ((ns ⟨a, by omega⟩ : ℝ) / (ns ⟨a + d, by omega⟩ : ℝ)) *
            ((ns ⟨a + d, by omega⟩ : ℝ) / (ns ⟨a + d + 1, had⟩ : ℝ)) := by
      have hidx : (⟨a + (d + 1), had⟩ : Fin r) = ⟨a + d + 1, had⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx]
      field_simp [hnad.ne', hnad1.ne']
    rw [hdiv_eq, Real.log_mul (div_pos hna hnad).ne' (div_pos hnad hnad1).ne']
    push_cast
    linarith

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
          Real.log (Y / (Real.sqrt (r : ℝ) * (m_r : ℝ)))) := by
  intro m_r n_1
  have hm_r_ge2 : 2 ≤ m_r := hms_ge2 ⟨r - 1, by omega⟩
  have hn_pos : ∀ i : Fin r, 1 ≤ ns i := fun i => by
    have := hms_ge2 i; have := h2m i; omega
  have ht_ne : t ≠ 0 := by
    have h0 := hchoose ⟨0, by omega⟩
    have := h2m ⟨0, by omega⟩
    have hpos : 0 < (ns ⟨0, by omega⟩).choose (ms ⟨0, by omega⟩) := Nat.choose_pos (by omega)
    omega
  set g : ℕ := Nat.ceil (Real.log ((r * m_r : ℕ) : ℝ) / η)
  have hrm_gt_e : Real.exp 1 < ((r * m_r : ℕ) : ℝ) := by
    have hge4 : 4 ≤ r * m_r := by nlinarith
    exact lt_of_lt_of_le Real.exp_one_lt_three (by exact_mod_cast (show 3 ≤ r * m_r by omega))
  have hlog_rm_pos : 0 < Real.log ((r * m_r : ℕ) : ℝ) :=
    Real.log_pos (lt_trans (by linarith [Real.add_one_le_exp 1]) hrm_gt_e)
  have hg_ge1 : 1 ≤ g := Nat.ceil_pos.mpr (div_pos hlog_rm_pos hη)
  set k : ℕ := (r + g - 1) / g
  have hk_le_r : k ≤ r := by
    have hrg : r + g ≤ r * g + 1 := by nlinarith
    have hcomm : g * r = r * g := mul_comm g r
    exact (Nat.div_le_iff_le_mul_add_pred hg_ge1).mpr (by omega)
  have hr_le_gk : r ≤ g * k := by
    have hmod := Nat.div_add_mod (r + g - 1) g
    have hrem_lt : (r + g - 1) % g < g := Nat.mod_lt _ hg_ge1
    change g * k + (r + g - 1) % g = r + g - 1 at hmod
    omega
  have hidx_lt : ∀ j : Fin k, j.1 * g < r := by
    intro j
    have h1 : (j.1 + 1) * g ≤ k * g := Nat.mul_le_mul_right g (Nat.succ_le_of_lt j.2)
    have h2 : k * g ≤ r + g - 1 := Nat.div_mul_le_self (r + g - 1) g
    have h3 : j.1 * g + g = (j.1 + 1) * g := by ring
    omega
  by_cases hk3 : k ≤ 3
  · right
    have hrR : (r : ℝ) ≤ (g : ℝ) * (k : ℝ) := by exact_mod_cast hr_le_gk
    have hkR : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
    calc (r : ℝ) ≤ (g : ℝ) * (k : ℝ) := hrR
      _ ≤ (g : ℝ) * 3 := mul_le_mul_of_nonneg_left hkR (Nat.cast_nonneg g)
      _ ≤ (g : ℝ) * max 3 _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg g)
  · have hk4 : 4 ≤ k := by omega
    by_cases hE1 : allRoughPart Y t ≤ 2 * r * m_r * n_1
    · exact Or.inl hE1
    · right
      have hgt_r : 2 * r * m_r * n_1 < allRoughPart Y t := Nat.lt_of_not_le hE1
      let ns' : Fin k → ℕ := fun j => ns ⟨j.1 * g, hidx_lt j⟩
      have hns'_0 : ns' ⟨0, by omega⟩ = n_1 := by
        dsimp only [ns', n_1]
        congr 1; exact Fin.ext (by simp only [zero_mul])
      have hns'_pos : ∀ j : Fin k, 1 ≤ ns' j := fun j => hn_pos _
      have hH_ge : k * (m_r - 1) + 2 ≤ r * m_r := by
        have h1 : k * (m_r - 1) ≤ r * (m_r - 1) := Nat.mul_le_mul_right _ hk_le_r
        have h2 : r * (m_r - 1) + r = r * m_r := by
          have : (m_r - 1) + 1 = m_r := by omega
          calc r * (m_r - 1) + r = r * ((m_r - 1) + 1) := by ring
            _ = r * m_r := by rw [this]
        omega
      have hsep' : ∀ (j : ℕ) (hj : j + 1 < k),
          (r * m_r) * ns' ⟨j + 1, hj⟩ ≤ ns' ⟨j, by omega⟩ := by
        intro j hj
        have hlt_r : j * g + g < r := by
          have h1 := hidx_lt ⟨j + 1, hj⟩
          dsimp only at h1
          have h2 : (j + 1) * g = j * g + g := by ring
          omega
        have hlog_step := log_ratio_ge_mul_of_step' ns hn_pos hsep_log g (j * g) hlt_r
        have hg_eta : Real.log ((r * m_r : ℕ) : ℝ) ≤ (g : ℝ) * η :=
          (div_le_iff₀ hη).mp (Nat.le_ceil _)
        have hlog_le : Real.log ((r * m_r : ℕ) : ℝ) ≤
            Real.log ((ns ⟨j * g, by omega⟩ : ℝ) / (ns ⟨j * g + g, hlt_r⟩ : ℝ)) :=
          hg_eta.trans hlog_step
        have hrm_pos : (0 : ℝ) < ((r * m_r : ℕ) : ℝ) := by
          exact_mod_cast (by nlinarith : 0 < r * m_r)
        have hnum_pos : (0 : ℝ) < (ns ⟨j * g, by omega⟩ : ℝ) := by
          exact_mod_cast (show 0 < ns ⟨j * g, by omega⟩ by have := hn_pos ⟨j * g, by omega⟩; omega)
        have hden_pos : (0 : ℝ) < (ns ⟨j * g + g, hlt_r⟩ : ℝ) := by
          exact_mod_cast
            (show 0 < ns ⟨j * g + g, hlt_r⟩ by have := hn_pos ⟨j * g + g, hlt_r⟩; omega)
        have hexp := Real.exp_le_exp.mpr hlog_le
        rw [Real.exp_log hrm_pos, Real.exp_log (div_pos hnum_pos hden_pos),
          le_div_iff₀ hden_pos] at hexp
        have hidx_eq : (⟨j * g + g, hlt_r⟩ : Fin r) = ⟨(j + 1) * g, hidx_lt ⟨j + 1, hj⟩⟩ :=
          Fin.ext (by ring)
        rw [hidx_eq] at hexp
        exact_mod_cast hexp
      have hrem_Q : ∀ q ∈ allPrimePows m_r t, ∀ j : Fin k, ns' j % q ≤ m_r - 1 := by
        intro q hq j
        obtain ⟨p, hp, hdvd, rfl, hmr_q⟩ := (mem_allPrimePows ht_ne).mp hq
        let idx : Fin r := ⟨j.1 * g, hidx_lt j⟩
        have hms_le : ms idx ≤ m_r :=
          hms_mono.monotone (by change idx.1 ≤ r - 1; have := idx.2; omega)
        have hP := allPrimes_residue_and_bonus_valuation (by have := hms_ge2 idx; omega)
          (by have := h2m idx; omega) (hchoose idx) hp hdvd (le_trans hms_le hmr_q)
        have : ns' j % p ^ padicValNat p t < ms idx := hP.1
        omega
      have hmr_lt_Y : (m_r : ℝ) < Y := by
        have hr1 : (1 : ℝ) ≤ Real.sqrt (r : ℝ) := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ r by omega))
        have hmr_pos : (0 : ℝ) < (m_r : ℝ) := by positivity
        exact lt_of_le_of_lt (by nlinarith) hY
      have hallRough_eq :
          ∏ q ∈ (allPrimePows m_r t).filter (fun q : ℕ => Y < (q : ℝ)), q = allRoughPart Y t := by
        unfold allPrimePows allRoughPart
        congr 1
        ext q
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hq, _⟩, hYq⟩
          exact ⟨hq, hYq⟩
        · rintro ⟨hq, hYq⟩
          have hmr_q : m_r ≤ q := by
            have : (m_r : ℝ) < (q : ℝ) := lt_trans hmr_lt_Y hYq
            exact le_of_lt (by exact_mod_cast this)
          exact ⟨⟨hq, hmr_q⟩, hYq⟩
      have hgt_k : 2 * k * (m_r - 1) * ns' ⟨0, by omega⟩ <
          ∏ q ∈ (allPrimePows m_r t).filter (fun q : ℕ => Y < (q : ℝ)), q := by
        rw [hns'_0, hallRough_eq]
        have hle : 2 * k * (m_r - 1) * n_1 ≤ 2 * r * m_r * n_1 := by
          have h1 : k * (m_r - 1) ≤ r * m_r := Nat.mul_le_mul hk_le_r (Nat.sub_le m_r 1)
          nlinarith
        exact lt_of_le_of_lt hle hgt_r
      have hY_pos : 0 < Y := lt_trans (by positivity) hY
      have hS := bulk_power_smoothness_threshold (by omega : 2 ≤ k) (by omega : 1 ≤ m_r - 1)
        hH_ge ns' hns'_pos hsep' (allPrimePows m_r t)
        (allPrimePows_pairwise_coprime ht_ne) hrem_Q hY_pos.le hgt_k
      rw [hns'_0] at hS
      have hM_pos : (0 : ℝ) < ((m_r - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < m_r - 1 by omega)
      have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hskM_pos : 0 < Real.sqrt (k : ℝ) * ((m_r - 1 : ℕ) : ℝ) := mul_pos hsk_pos hM_pos
      have hdiv_pow :
          (Y / (Real.sqrt (k : ℝ) * ((m_r - 1 : ℕ) : ℝ))) ^ (k / 2) <
            (n_1 : ℝ) / ((m_r - 1 : ℕ) : ℝ) := by
        rw [div_pow, div_lt_iff₀ (pow_pos hskM_pos (k / 2))]
        have hsplit : k / 2 = (k / 2 - 1) + 1 := by omega
        have hrhs :
            (n_1 : ℝ) / ((m_r - 1 : ℕ) : ℝ) *
                (Real.sqrt (k : ℝ) * ((m_r - 1 : ℕ) : ℝ)) ^ (k / 2) =
              Real.sqrt (k : ℝ) * (n_1 : ℝ) *
                (Real.sqrt (k : ℝ) * ((m_r - 1 : ℕ) : ℝ)) ^ (k / 2 - 1) := by
          conv_lhs => rw [hsplit, pow_succ]
          field_simp [hM_pos.ne']
        linarith
      have hlog_lt := Real.log_lt_log (pow_pos (div_pos hY_pos hskM_pos) (k / 2)) hdiv_pow
      rw [Real.log_pow] at hlog_lt
      have hsr_pos : 0 < Real.sqrt (r : ℝ) * (m_r : ℝ) := by positivity
      have hskM_le_sr :
          Real.sqrt (k : ℝ) * ((m_r - 1 : ℕ) : ℝ) ≤ Real.sqrt (r : ℝ) * (m_r : ℝ) :=
        mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast hk_le_r))
          (by exact_mod_cast Nat.sub_le m_r 1) hM_pos.le (Real.sqrt_nonneg _)
      have hlog_denom_pos : 0 < Real.log (Y / (Real.sqrt (r : ℝ) * (m_r : ℝ))) :=
        Real.log_pos ((one_lt_div hsr_pos).mpr hY)
      have hlog_denom_le :
          Real.log (Y / (Real.sqrt (r : ℝ) * (m_r : ℝ))) ≤
            Real.log (Y / (Real.sqrt (k : ℝ) * ((m_r - 1 : ℕ) : ℝ))) :=
        Real.log_le_log (div_pos hY_pos hsr_pos)
          (div_le_div_of_nonneg_left hY_pos.le hskM_pos hskM_le_sr)
      have hk2_lt :
          ((k / 2 : ℕ) : ℝ) <
            Real.log ((n_1 : ℝ) / ((m_r - 1 : ℕ) : ℝ)) /
              Real.log (Y / (Real.sqrt (r : ℝ) * (m_r : ℝ))) := by
        rw [lt_div_iff₀ hlog_denom_pos]
        have h1 : ((k / 2 : ℕ) : ℝ) * Real.log (Y / (Real.sqrt (r : ℝ) * (m_r : ℝ))) ≤
            ((k / 2 : ℕ) : ℝ) * Real.log (Y / (Real.sqrt (k : ℝ) * ((m_r - 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hlog_denom_le (Nat.cast_nonneg _)
        exact lt_of_le_of_lt h1 hlog_lt
      have hk_le_bound :
          (k : ℝ) ≤ 1 + 2 * Real.log ((n_1 : ℝ) / ((m_r - 1 : ℕ) : ℝ)) /
            Real.log (Y / (Real.sqrt (r : ℝ) * (m_r : ℝ))) := by
        have hk_nat : (k : ℝ) ≤ 1 + 2 * ((k / 2 : ℕ) : ℝ) := by
          exact_mod_cast (show k ≤ 1 + 2 * (k / 2) by omega)
        rw [mul_div_assoc]
        linarith only [hk_nat, hk2_lt]
      have hrR : (r : ℝ) ≤ (g : ℝ) * (k : ℝ) := by exact_mod_cast hr_le_gk
      calc (r : ℝ) ≤ (g : ℝ) * (k : ℝ) := hrR
        _ ≤ (g : ℝ) * (1 + 2 * Real.log ((n_1 : ℝ) / ((m_r - 1 : ℕ) : ℝ)) /
              Real.log (Y / (Real.sqrt (r : ℝ) * (m_r : ℝ)))) :=
            mul_le_mul_of_nonneg_left hk_le_bound (Nat.cast_nonneg g)
        _ ≤ (g : ℝ) * max 3 _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg g)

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
  have htT : T ≤ t := le_trans (le_max_right _ _) ht
  have hlt := hT t htT n m hmem hlo hhi
  set M := ⌊2 * C * Real.sqrt (Real.log (t : ℝ))⌋₊
  set Y := Real.log (t : ℝ) ^ A
  have hsub :
      (largePrimePows M t).filter (fun q : ℕ => Y < (q : ℝ)) ⊆
        (t.primeFactors.image (fun p => p ^ padicValNat p t)).filter
          (fun q : ℕ => Y < (q : ℝ)) := by
    refine Finset.filter_subset_filter _ ?_
    intro q hq
    obtain ⟨p, hp, hdvd, _, rfl⟩ := (mem_largePrimePows (by omega)).mp hq
    exact Finset.mem_image.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩, rfl⟩
  have hprod_le :
      ∏ q ∈ (largePrimePows M t).filter (fun q : ℕ => Y < (q : ℝ)), q ≤ allRoughPart Y t := by
    unfold allRoughPart
    refine Finset.prod_le_prod_of_subset_of_one_le' hsub fun q hq _ => ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hq).1
    exact Nat.succ_le_of_lt (pow_pos (Nat.pos_of_mem_primeFactors hp) _)
  exact lt_of_lt_of_le hlt (by exact_mod_cast hprod_le)

private lemma exists_ordered_solutions_of_subset_leftHalf' {t : ℕ} (ht : 2 ≤ t)
    {S : Set (ℕ × ℕ)} (hS : S ⊆ leftHalfSet t) :
    ∃ (ns ms : Fin S.ncard → ℕ), StrictMono ms ∧ ∀ i : Fin S.ncard, (ns i, ms i) ∈ S := by
  have hfin : S.Finite := (leftHalfSet_finite ht).subset hS
  let msFin : Finset ℕ := hfin.toFinset.image Prod.snd
  have hinj : Set.InjOn Prod.snd (hfin.toFinset : Set (ℕ × ℕ)) := by
    intro a ha b hb hab
    exact injOn_snd_leftHalfSet ht (hS (hfin.mem_toFinset.mp ha))
      (hS (hfin.mem_toFinset.mp hb)) hab
  have hcard : msFin.card = S.ncard := by
    rw [Finset.card_image_of_injOn hinj, Set.ncard_eq_toFinset_card S hfin]
  let emb : Fin S.ncard ↪o ℕ := msFin.orderEmbOfFin hcard
  have hex : ∀ i : Fin S.ncard, ∃ n : ℕ, (n, emb i) ∈ S := by
    intro i
    have hmem : emb i ∈ msFin := msFin.orderEmbOfFin_mem hcard i
    obtain ⟨p, hp, hpm⟩ := Finset.mem_image.mp hmem
    refine ⟨p.1, ?_⟩
    have hpS : p ∈ S := hfin.mem_toFinset.mp hp
    rwa [← hpm]
  choose ns hns using hex
  exact ⟨ns, fun i => emb i, emb.strictMono, hns⟩

private lemma mesoCount_isLittleO_sqrt_log_of_allPrimes_BS (hBS : AllPrimesBulkSmoothnessHypothesis)
    {c C : ℝ} (hc : 0 < c) (hcC : c < C) :
    (fun t : ℕ => ((mesoWindowSet c C t).ncard : ℝ)) =o[atTop]
      (fun t : ℕ => Real.sqrt (Real.log (t : ℝ))) := by
  classical
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hC : 0 < C := lt_trans hc hcC
  set A : ℝ := max 2 (1 + 12 * C ^ 2 / (c * ε))
  have hA_ge2 : 2 ≤ A := le_max_left _ _
  have hA_ge1 : 1 ≤ A := by linarith
  have hA_sub : 12 * C ^ 2 / (c * ε) ≤ A - 1 := by
    have := le_max_right 2 (1 + 12 * C ^ 2 / (c * ε))
    linarith
  obtain ⟨T_BS, hT_BS⟩ := hBS c C A hc hcC hA_ge1
  set M_C : ℝ := max 1 C
  have hMC_ge1 : 1 ≤ M_C := le_max_left _ _
  have hC_le_MC : C ≤ M_C := le_max_right _ _
  set L_req : ℝ :=
    max (max 16 ((2 / c) ^ 2))
      (max (max ((4 * C ^ 2 / c) ^ 2) ((max C (8 * C ^ 3)) ^ 2))
        (max (max ((1 / ε) ^ 2) ((72 * C ^ 2 / ε) ^ 4))
          (Real.exp (max (max 1 (2 / C ^ 2)) (8 * Real.log (M_C ^ 2))))))
  have htend_log : Tendsto (fun t : ℕ => Real.log (t : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨T_L, hT_L⟩ := Filter.eventually_atTop.mp (htend_log.eventually_ge_atTop L_req)
  refine Filter.eventually_atTop.mpr ⟨max (max 16 T_BS) T_L, fun t ht => ?_⟩
  have ht16 : 16 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have ht_BS : T_BS ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have ht_L : T_L ≤ t := le_trans (le_max_right _ _) ht
  set L : ℝ := Real.log (t : ℝ)
  have hL_ge : L_req ≤ L := hT_L t ht_L
  have hL_ge16 : 16 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL_ge
  have hL_pos : 0 < L := by linarith
  have hsqL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hsqL_pos.le]
  set r : ℕ := (mesoWindowSet c C t).ncard
  by_cases hr2 : r < 2
  · have hsq_ge : 1 / ε ≤ Real.sqrt L := by
      have h1 : (1 / ε) ^ 2 ≤ L :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))) hL_ge
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by positivity)] at h2
    have h1_le : 1 ≤ ε * Real.sqrt L := (div_le_iff₀' hε).mp hsq_ge
    have hr_le1 : (r : ℝ) ≤ 1 := by exact_mod_cast (show r ≤ 1 by omega)
    exact hr_le1.trans h1_le
  · have hr : 2 ≤ r := by omega
    have hsub : mesoWindowSet c C t ⊆ leftHalfSet t := fun _ hp => hp.1
    obtain ⟨ns, ms, hms_mono, hmem⟩ :=
      exists_ordered_solutions_of_subset_leftHalf' (by omega : 2 ≤ t) hsub
    have hms_ge2 : ∀ i : Fin r, 2 ≤ ms i := by
      intro i
      have hsq_ge : 2 / c ≤ Real.sqrt L := by
        have h1 : (2 / c) ^ 2 ≤ L :=
          le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL_ge
        have h2 := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq (by positivity)] at h2
      have h2_le : 2 ≤ c * Real.sqrt L := (div_le_iff₀' hc).mp hsq_ge
      have : (2 : ℝ) ≤ (ms i : ℝ) := h2_le.trans (hmem i).2.1
      exact_mod_cast this
    have h2m : ∀ i : Fin r, 2 * ms i ≤ ns i := fun i => (hmem i).1.2
    have hch : ∀ i : Fin r, (ns i).choose (ms i) = t := fun i => (hmem i).1.1
    have hη_pos : (0 : ℝ) < 1 / (2 * C ^ 2) := by positivity
    have hsep_log : ∀ (i : ℕ) (hi : i + 1 < r),
        1 / (2 * C ^ 2) ≤ Real.log ((ns ⟨i, by omega⟩ : ℝ) / (ns ⟨i + 1, hi⟩ : ℝ)) := by
      intro i hi
      let i1 : Fin r := ⟨i, by omega⟩
      let i2 : Fin r := ⟨i + 1, hi⟩
      have hlt_m : ms i1 < ms i2 := hms_mono (show i1 < i2 by change i < i + 1; omega)
      have hconsec := (consecutive_solution_log_ratio_ge (hms_ge2 i1) hlt_m
        (h2m i1) (h2m i2) (hch i1) (hch i2)).2
      have hm1_hi : (ms i1 : ℝ) ≤ C * Real.sqrt L := (hmem i1).2.2
      have hm2_hi : (ms i2 : ℝ) ≤ C * Real.sqrt L := (hmem i2).2.2
      have hm1_lo : c * Real.sqrt L ≤ (ms i1 : ℝ) := (hmem i1).2.1
      have hm1_pos : (0 : ℝ) < (ms i1 : ℝ) := by
        exact_mod_cast (show 0 < ms i1 by have := hms_ge2 i1; omega)
      have hm2_pos : (0 : ℝ) < (ms i2 : ℝ) := by
        exact_mod_cast (show 0 < ms i2 by have := hms_ge2 i2; omega)
      have hterm1 : 1 / C ^ 2 ≤ L / ((ms i1 : ℝ) * (ms i2 : ℝ)) := by
        have hprod : (ms i1 : ℝ) * (ms i2 : ℝ) ≤ C ^ 2 * L := by
          calc (ms i1 : ℝ) * (ms i2 : ℝ)
              ≤ (C * Real.sqrt L) * (C * Real.sqrt L) :=
                mul_le_mul hm1_hi hm2_hi hm2_pos.le (by positivity)
            _ = C ^ 2 * (Real.sqrt L * Real.sqrt L) := by ring
            _ = C ^ 2 * L := by rw [Real.mul_self_sqrt hL_pos.le]
        rw [div_le_div_iff₀ (by positivity) (mul_pos hm1_pos hm2_pos)]
        nlinarith only [hprod, hL_pos]
      have hterm2 : 1 / (ms i1 : ℝ) ≤ 1 / (4 * C ^ 2) := by
        have hsq_ge : 4 * C ^ 2 / c ≤ Real.sqrt L := by
          have h1 : (4 * C ^ 2 / c) ^ 2 ≤ L :=
            le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
              (le_max_right _ _))) hL_ge
          have h2 := Real.sqrt_le_sqrt h1
          rwa [Real.sqrt_sq (by positivity)] at h2
        have h4 : 4 * C ^ 2 ≤ (ms i1 : ℝ) := ((div_le_iff₀' hc).mp hsq_ge).trans hm1_lo
        exact one_div_le_one_div_of_le (by positivity) h4
      have hterm3 : 2 * Real.exp (1 - L / (ms i2 : ℝ)) ≤ 1 / (4 * C ^ 2) := by
        have hsq_ge : max C (8 * C ^ 3) ≤ Real.sqrt L := by
          have h1 : (max C (8 * C ^ 3)) ^ 2 ≤ L :=
            le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
              (le_max_right _ _))) hL_ge
          have h2 := Real.sqrt_le_sqrt h1
          rwa [Real.sqrt_sq (by positivity)] at h2
        have hLm : Real.sqrt L / C ≤ L / (ms i2 : ℝ) := by
          rw [div_le_div_iff₀ hC hm2_pos]
          calc Real.sqrt L * (ms i2 : ℝ)
              ≤ Real.sqrt L * (C * Real.sqrt L) := mul_le_mul_of_nonneg_left hm2_hi hsqL_pos.le
            _ = C * (Real.sqrt L * Real.sqrt L) := by ring
            _ = C * L := by rw [Real.mul_self_sqrt hL_pos.le]
            _ = L * C := mul_comm C L
        have hexp_ge : Real.sqrt L / C ≤ Real.exp (L / (ms i2 : ℝ) - 1) := by
          have h1 : Real.sqrt L / C ≤ (L / (ms i2 : ℝ) - 1) + 1 := by linarith only [hLm]
          exact h1.trans (Real.add_one_le_exp _)
        have hexp_le : Real.exp (1 - L / (ms i2 : ℝ)) ≤ C / Real.sqrt L := by
          have heq : 1 - L / (ms i2 : ℝ) = -(L / (ms i2 : ℝ) - 1) := by ring
          rw [heq, Real.exp_neg, ← one_div]
          calc 1 / Real.exp (L / (ms i2 : ℝ) - 1)
              ≤ 1 / (Real.sqrt L / C) := one_div_le_one_div_of_le (by positivity) hexp_ge
            _ = C / Real.sqrt L := by rw [one_div_div]
        have h8C : 8 * C ^ 3 ≤ Real.sqrt L := le_trans (le_max_right _ _) hsq_ge
        calc 2 * Real.exp (1 - L / (ms i2 : ℝ))
            ≤ 2 * (C / Real.sqrt L) := mul_le_mul_of_nonneg_left hexp_le (by norm_num)
          _ ≤ 1 / (4 * C ^ 2) := by
              rw [mul_div_assoc', div_le_div_iff₀ hsqL_pos (by positivity)]
              nlinarith only [h8C, hC]
      change L / ((ms i1 : ℝ) * (ms i2 : ℝ)) - 1 / (ms i1 : ℝ) -
        2 * Real.exp (1 - L / (ms i2 : ℝ)) ≤ Real.log ((ns i1 : ℝ) / (ns i2 : ℝ)) at hconsec
      change 1 / (2 * C ^ 2) ≤ Real.log ((ns i1 : ℝ) / (ns i2 : ℝ))
      have hhalf : 1 / (2 * C ^ 2) = 1 / C ^ 2 - 1 / (4 * C ^ 2) - 1 / (4 * C ^ 2) := by
        field_simp [hC.ne']; ring
      linarith only [hconsec, hterm1, hterm2, hterm3, hhalf]
    let m_r := ms ⟨r - 1, by omega⟩
    let n_1 := ns ⟨0, by omega⟩
    have hm_r_le : (m_r : ℝ) ≤ C * Real.sqrt L := (hmem ⟨r - 1, by omega⟩).2.2
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hmr_pos : (0 : ℝ) < (m_r : ℝ) := by
      exact_mod_cast (show 0 < m_r by have := hms_ge2 ⟨r - 1, by omega⟩; omega)
    have hsr_mr_pos : 0 < Real.sqrt (r : ℝ) * (m_r : ℝ) :=
      mul_pos (Real.sqrt_pos.mpr hr_pos) hmr_pos
    have hr_le_mr : r ≤ m_r := by
      have hmaps : ∀ p ∈ mesoWindowSet c C t, p.2 ≤ m_r := by
        intro p hp
        have hfin : (mesoWindowSet c C t).Finite :=
          (leftHalfSet_finite (by omega)).subset hsub
        have hsurj : ∃ i : Fin r, ms i = p.2 := by
          by_contra hno
          simp only [not_exists] at hno
          have himg_sub : Finset.univ.image ms ⊆
              (hfin.toFinset.image Prod.snd).erase p.2 := by
            intro x hx
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
            exact Finset.mem_erase.mpr ⟨hno i,
              Finset.mem_image.mpr ⟨(ns i, ms i), hfin.mem_toFinset.mpr (hmem i), rfl⟩⟩
          have hc1 : (Finset.univ.image ms).card = r := by
            rw [Finset.card_image_of_injective _ hms_mono.injective, Finset.card_fin]
          have hc2 : (hfin.toFinset.image Prod.snd).card ≤ r := by
            calc (hfin.toFinset.image Prod.snd).card
                ≤ hfin.toFinset.card := Finset.card_image_le
              _ = r := (Set.ncard_eq_toFinset_card _ hfin).symm
          have hp_in : p.2 ∈ hfin.toFinset.image Prod.snd :=
            Finset.mem_image.mpr ⟨p, hfin.mem_toFinset.mpr hp, rfl⟩
          have hc3 := Finset.card_le_card himg_sub
          rw [hc1, Finset.card_erase_of_mem hp_in] at hc3
          have hpos_card : 1 ≤ (hfin.toFinset.image Prod.snd).card :=
            Finset.card_pos.mpr ⟨p.2, hp_in⟩
          omega
        obtain ⟨i, hmi⟩ := hsurj
        rw [← hmi]
        exact hms_mono.monotone (by change i.1 ≤ r - 1; have := i.2; omega)
      exact ncard_le_of_subset_leftHalfSet_of_snd_le (by omega : 2 ≤ t) hsub hmaps
    have hsr_mr_le : Real.sqrt (r : ℝ) * (m_r : ℝ) ≤ M_C ^ 2 * L ^ ((3 : ℝ) / 4) := by
      have hrR : (r : ℝ) ≤ C * Real.sqrt L :=
        (by exact_mod_cast hr_le_mr : (r : ℝ) ≤ (m_r : ℝ)).trans hm_r_le
      have hsq_sqL : Real.sqrt (Real.sqrt L) = L ^ ((1 : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hL_pos.le]
        congr 1; norm_num
      have hsq_r : Real.sqrt (r : ℝ) ≤ Real.sqrt C * L ^ ((1 : ℝ) / 4) := by
        calc Real.sqrt (r : ℝ)
            ≤ Real.sqrt (C * Real.sqrt L) := Real.sqrt_le_sqrt hrR
          _ = Real.sqrt C * Real.sqrt (Real.sqrt L) := Real.sqrt_mul hC.le _
          _ = Real.sqrt C * L ^ ((1 : ℝ) / 4) := by rw [hsq_sqL]
      have hsqC_le : Real.sqrt C ≤ M_C := by
        calc Real.sqrt C ≤ Real.sqrt M_C := Real.sqrt_le_sqrt hC_le_MC
          _ ≤ M_C := by
              have h1 : M_C ≤ M_C ^ 2 := by nlinarith only [hMC_ge1]
              calc Real.sqrt M_C ≤ Real.sqrt (M_C ^ 2) := Real.sqrt_le_sqrt h1
                _ = M_C := Real.sqrt_sq (by linarith only [hMC_ge1])
      have hL34 : L ^ ((1 : ℝ) / 4) * Real.sqrt L = L ^ ((3 : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL_pos]
        congr 1; norm_num
      calc Real.sqrt (r : ℝ) * (m_r : ℝ)
          ≤ (Real.sqrt C * L ^ ((1 : ℝ) / 4)) * (C * Real.sqrt L) :=
            mul_le_mul hsq_r hm_r_le (Nat.cast_nonneg _) (by positivity)
        _ = (Real.sqrt C * C) * (L ^ ((1 : ℝ) / 4) * Real.sqrt L) := by ring
        _ = (Real.sqrt C * C) * L ^ ((3 : ℝ) / 4) := by rw [hL34]
        _ ≤ M_C ^ 2 * L ^ ((3 : ℝ) / 4) := by
            have h1 : Real.sqrt C * C ≤ M_C ^ 2 := by
              calc Real.sqrt C * C ≤ M_C * M_C :=
                    mul_le_mul hsqC_le hC_le_MC hC.le (by linarith only [hMC_ge1])
                _ = M_C ^ 2 := (sq M_C).symm
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hlogL_ge : max (max 1 (2 / C ^ 2)) (8 * Real.log (M_C ^ 2)) ≤ Real.log L := by
      have hexp_le :
          Real.exp (max (max 1 (2 / C ^ 2)) (8 * Real.log (M_C ^ 2))) ≤ L :=
        le_trans
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL_ge
      have h := Real.log_le_log (Real.exp_pos _) hexp_le
      rwa [Real.log_exp] at h
    have hlogL_ge1 : 1 ≤ Real.log L :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogL_ge
    have hlogL_pos : 0 < Real.log L := by linarith only [hlogL_ge1]
    have hlog_Y_denom :
        (A - 1) * Real.log L ≤ Real.log (L ^ A / (Real.sqrt (r : ℝ) * (m_r : ℝ))) := by
      have hdiv_ge : L ^ (A - 3 / 4) / M_C ^ 2 ≤ L ^ A / (Real.sqrt (r : ℝ) * (m_r : ℝ)) := by
        calc L ^ (A - 3 / 4) / M_C ^ 2
            = L ^ A / (M_C ^ 2 * L ^ ((3 : ℝ) / 4)) := by
              rw [Real.rpow_sub hL_pos, div_div, mul_comm (L ^ ((3 : ℝ) / 4))]
          _ ≤ L ^ A / (Real.sqrt (r : ℝ) * (m_r : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) hsr_mr_pos hsr_mr_le
      have hlog1 := Real.log_le_log (by positivity) hdiv_ge
      rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hL_pos] at hlog1
      have h8 : 8 * Real.log (M_C ^ 2) ≤ Real.log L := le_trans (le_max_right _ _) hlogL_ge
      have hdist : (A - 3 / 4) * Real.log L - (A - 1) * Real.log L = (1 / 4) * Real.log L := by
        ring
      linarith only [hlog1, h8, hdist, hlogL_pos]
    have hsr_lt_Y : Real.sqrt (r : ℝ) * (m_r : ℝ) < L ^ A := by
      have hpos_log : 0 < Real.log (L ^ A / (Real.sqrt (r : ℝ) * (m_r : ℝ))) :=
        lt_of_lt_of_le (mul_pos (by linarith only [hA_ge2]) hlogL_pos) hlog_Y_denom
      have hgt1 : 1 < L ^ A / (Real.sqrt (r : ℝ) * (m_r : ℝ)) :=
        (Real.log_pos_iff (div_pos (by positivity) hsr_mr_pos).le).mp hpos_log
      exact (one_lt_div hsr_mr_pos).mp hgt1
    have hD := allPrimes_bulk_smoothness_dichotomy hr ns ms hms_mono hms_ge2 h2m hch
      hη_pos hsep_log hsr_lt_Y
    have hnotE1 : ¬ (allRoughPart (L ^ A) t ≤ 2 * r * m_r * n_1) := by
      intro hE1
      have hBS_n1 := hT_BS t ht_BS n_1 (ms ⟨0, by omega⟩)
        (hmem ⟨0, by omega⟩).1 (hmem ⟨0, by omega⟩).2.1 (hmem ⟨0, by omega⟩).2.2
      have h1 : (allRoughPart (L ^ A) t : ℝ) ≤ ((2 * r * m_r * n_1 : ℕ) : ℝ) := by
        exact_mod_cast hE1
      have h2 : (r : ℝ) * (m_r : ℝ) ≤ C ^ 2 * L := by
        have hrR : (r : ℝ) ≤ C * Real.sqrt L :=
          (by exact_mod_cast hr_le_mr : (r : ℝ) ≤ (m_r : ℝ)).trans hm_r_le
        calc (r : ℝ) * (m_r : ℝ)
            ≤ (C * Real.sqrt L) * (C * Real.sqrt L) :=
              mul_le_mul hrR hm_r_le (Nat.cast_nonneg _) (by positivity)
          _ = C ^ 2 * (Real.sqrt L * Real.sqrt L) := by ring
          _ = C ^ 2 * L := by rw [Real.mul_self_sqrt hL_pos.le]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at h1
      have h3 : 2 * (r : ℝ) * (m_r : ℝ) * (n_1 : ℝ) ≤ 2 * C ^ 2 * L * (n_1 : ℝ) := by
        nlinarith only [h2, Nat.cast_nonneg (α := ℝ) n_1]
      change 2 * C ^ 2 * L * (n_1 : ℝ) < (allRoughPart (L ^ A) t : ℝ) at hBS_n1
      linarith only [hBS_n1, h1, h3]
    have hE2 := hD.resolve_left hnotE1
    set g : ℕ := Nat.ceil (Real.log ((r * m_r : ℕ) : ℝ) / (1 / (2 * C ^ 2)))
    have hg_le : (g : ℝ) ≤ 3 * C ^ 2 * Real.log L := by
      have hrm_le : ((r * m_r : ℕ) : ℝ) ≤ M_C ^ 2 * L := by
        have hrR : (r : ℝ) ≤ C * Real.sqrt L :=
          (by exact_mod_cast hr_le_mr : (r : ℝ) ≤ (m_r : ℝ)).trans hm_r_le
        push_cast
        calc (r : ℝ) * (m_r : ℝ)
            ≤ (C * Real.sqrt L) * (C * Real.sqrt L) :=
              mul_le_mul hrR hm_r_le (Nat.cast_nonneg _) (by positivity)
          _ = C ^ 2 * (Real.sqrt L * Real.sqrt L) := by ring
          _ = C ^ 2 * L := by rw [Real.mul_self_sqrt hL_pos.le]
          _ ≤ M_C ^ 2 * L := by
              have : C ^ 2 ≤ M_C ^ 2 := by nlinarith only [hC, hC_le_MC]
              exact mul_le_mul_of_nonneg_right this hL_pos.le
      have hrm_pos : (0 : ℝ) < ((r * m_r : ℕ) : ℝ) := by
        have hm2 := hms_ge2 ⟨r - 1, by omega⟩
        exact_mod_cast (by nlinarith : 0 < r * m_r)
      have hlog_rm : Real.log ((r * m_r : ℕ) : ℝ) ≤ (5 / 4 : ℝ) * Real.log L := by
        have h1 := Real.log_le_log hrm_pos hrm_le
        rw [Real.log_mul (by positivity) hL_pos.ne'] at h1
        have h8 : 8 * Real.log (M_C ^ 2) ≤ Real.log L := le_trans (le_max_right _ _) hlogL_ge
        linarith only [h1, h8, hlogL_pos]
      have hdiv_eq :
          Real.log ((r * m_r : ℕ) : ℝ) / (1 / (2 * C ^ 2)) =
            2 * C ^ 2 * Real.log ((r * m_r : ℕ) : ℝ) := by
        field_simp [hC.ne']
      have hceil_lt : (g : ℝ) < 2 * C ^ 2 * Real.log ((r * m_r : ℕ) : ℝ) + 1 := by
        have h : (g : ℝ) < Real.log ((r * m_r : ℕ) : ℝ) / (1 / (2 * C ^ 2)) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        linarith [hdiv_eq]
      have h2_le : 2 ≤ C ^ 2 * Real.log L := by
        have h := le_trans (le_max_right _ _) (le_max_left _ _ |>.trans hlogL_ge)
        have h' := (div_le_iff₀ (by positivity : 0 < C ^ 2)).mp h
        linarith only [h']
      nlinarith only [hceil_lt, hlog_rm, h2_le, hC]
    let m_1 := ms ⟨0, by omega⟩
    have hm1_pos : (0 : ℝ) < (m_1 : ℝ) := by
      exact_mod_cast (show 0 < m_1 by have := hms_ge2 ⟨0, by omega⟩; omega)
    have hn1_pos : (0 : ℝ) < (n_1 : ℝ) := by
      exact_mod_cast (show 0 < n_1 by
        have := hms_ge2 ⟨0, by omega⟩; have := h2m ⟨0, by omega⟩; omega)
    have hm1_le : (m_1 : ℝ) ≤ ((m_r - 1 : ℕ) : ℝ) := by
      have hlt0 : ms ⟨0, by omega⟩ < ms ⟨r - 1, by omega⟩ :=
        hms_mono (by change 0 < r - 1; omega)
      exact_mod_cast (show m_1 ≤ m_r - 1 by omega)
    have hlog_n1_le : Real.log ((n_1 : ℝ) / ((m_r - 1 : ℕ) : ℝ)) ≤ Real.sqrt L / c := by
      have hdiv_le : (n_1 : ℝ) / ((m_r - 1 : ℕ) : ℝ) ≤ (n_1 : ℝ) / (m_1 : ℝ) :=
        div_le_div_of_nonneg_left hn1_pos.le hm1_pos hm1_le
      have hpow_le : ((n_1 : ℝ) / (m_1 : ℝ)) ^ m_1 ≤ (t : ℝ) := by
        have hmn : m_1 ≤ n_1 := by have := h2m ⟨0, by omega⟩; omega
        have hch0 : n_1.choose m_1 = t := hch ⟨0, by omega⟩
        simpa only [hch0] using div_pow_le_choose hmn
      have hlog1 : (m_1 : ℝ) * Real.log ((n_1 : ℝ) / (m_1 : ℝ)) ≤ L := by
        have h := Real.log_le_log (pow_pos (div_pos hn1_pos hm1_pos) m_1) hpow_le
        rwa [Real.log_pow] at h
      have hlog2 : Real.log ((n_1 : ℝ) / (m_1 : ℝ)) ≤ L / (m_1 : ℝ) :=
        (le_div_iff₀' hm1_pos).mpr hlog1
      have hlog3 : L / (m_1 : ℝ) ≤ Real.sqrt L / c := by
        have hm1_ge : c * Real.sqrt L ≤ (m_1 : ℝ) := (hmem ⟨0, by omega⟩).2.1
        calc L / (m_1 : ℝ)
            ≤ L / (c * Real.sqrt L) := div_le_div_of_nonneg_left hL_pos.le (by positivity) hm1_ge
          _ = Real.sqrt L / c := by
              rw [div_eq_div_iff (by positivity) hc.ne']
              calc L * c = c * (Real.sqrt L * Real.sqrt L) := by
                    rw [Real.mul_self_sqrt hL_pos.le, mul_comm]
                _ = Real.sqrt L * (c * Real.sqrt L) := by ring
      have hlog0 : Real.log ((n_1 : ℝ) / ((m_r - 1 : ℕ) : ℝ)) ≤ Real.log ((n_1 : ℝ) / (m_1 : ℝ)) :=
        Real.log_le_log (div_pos hn1_pos (lt_of_lt_of_le hm1_pos hm1_le)) hdiv_le
      exact hlog0.trans (hlog2.trans hlog3)
    have h3g_le : 3 * (g : ℝ) ≤ (ε / 2) * Real.sqrt L := by
      have hlogL_rpow : Real.log L ≤ 4 * L ^ ((1 : ℝ) / 4) := by
        have h := Real.log_le_rpow_div hL_pos.le (by norm_num : (0 : ℝ) < 1 / 4)
        linarith only [h]
      have hL14_ge : 72 * C ^ 2 / ε ≤ L ^ ((1 : ℝ) / 4) := by
        have h1 : (72 * C ^ 2 / ε) ^ 4 ≤ L :=
          le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _)))) hL_ge
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
        have h4 : ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 := by norm_num
        rw [h4, Real.rpow_one] at h2
        exact h2
      have hsq_eq : Real.sqrt L = L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL_pos]
        congr 1; norm_num
      have h9C : 9 * C ^ 2 * Real.log L ≤ (ε / 2) * Real.sqrt L := by
        have hL14_pos : 0 < L ^ ((1 : ℝ) / 4) := by positivity
        have hmul : 36 * C ^ 2 ≤ (ε / 2) * L ^ ((1 : ℝ) / 4) := by
          have h := (div_le_iff₀ hε).mp hL14_ge
          linarith only [h]
        calc 9 * C ^ 2 * Real.log L
            ≤ 9 * C ^ 2 * (4 * L ^ ((1 : ℝ) / 4)) :=
              mul_le_mul_of_nonneg_left hlogL_rpow (by positivity)
          _ = (36 * C ^ 2) * L ^ ((1 : ℝ) / 4) := by ring
          _ ≤ ((ε / 2) * L ^ ((1 : ℝ) / 4)) * L ^ ((1 : ℝ) / 4) :=
              mul_le_mul_of_nonneg_right hmul hL14_pos.le
          _ = (ε / 2) * Real.sqrt L := by rw [hsq_eq]; ring
      linarith only [hg_le, h9C]
    have hmain_term :
        (g : ℝ) * (2 * Real.log ((n_1 : ℝ) / ((m_r - 1 : ℕ) : ℝ)) /
          Real.log (L ^ A / (Real.sqrt (r : ℝ) * (m_r : ℝ)))) ≤ (ε / 2) * Real.sqrt L := by
      have hA1_pos : 0 < A - 1 := by linarith only [hA_ge2]
      have hden_pos : 0 < (A - 1) * Real.log L := mul_pos hA1_pos hlogL_pos
      have hfrac_le :
          2 * Real.log ((n_1 : ℝ) / ((m_r - 1 : ℕ) : ℝ)) /
              Real.log (L ^ A / (Real.sqrt (r : ℝ) * (m_r : ℝ))) ≤
            (2 * (Real.sqrt L / c)) / ((A - 1) * Real.log L) := by
        by_cases hlog_nn : 0 ≤ Real.log ((n_1 : ℝ) / ((m_r - 1 : ℕ) : ℝ))
        · exact div_le_div₀ (by positivity) (by linarith only [hlog_n1_le]) hden_pos hlog_Y_denom
        · have hneg : 2 * Real.log ((n_1 : ℝ) / ((m_r - 1 : ℕ) : ℝ)) /
              Real.log (L ^ A / (Real.sqrt (r : ℝ) * (m_r : ℝ))) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith only [hlog_nn])
              (hden_pos.le.trans hlog_Y_denom)
          exact hneg.trans (by positivity)
      calc (g : ℝ) * (2 * Real.log ((n_1 : ℝ) / ((m_r - 1 : ℕ) : ℝ)) /
              Real.log (L ^ A / (Real.sqrt (r : ℝ) * (m_r : ℝ))))
          ≤ (3 * C ^ 2 * Real.log L) * ((2 * (Real.sqrt L / c)) / ((A - 1) * Real.log L)) := by
            have h1 := mul_le_mul_of_nonneg_left hfrac_le (Nat.cast_nonneg g)
            have h2 := mul_le_mul_of_nonneg_right hg_le
              (by positivity : 0 ≤ (2 * (Real.sqrt L / c)) / ((A - 1) * Real.log L))
            exact h1.trans h2
        _ = (6 * C ^ 2 / (c * (A - 1))) * Real.sqrt L := by
            field_simp [hlogL_pos.ne', hc.ne', hA1_pos.ne']
            ring
        _ ≤ (ε / 2) * Real.sqrt L := by
            have hcoeff : 6 * C ^ 2 / (c * (A - 1)) ≤ ε / 2 := by
              rw [div_le_iff₀ (mul_pos hc hA1_pos)]
              have h := (div_le_iff₀ (mul_pos hc hε)).mp hA_sub
              nlinarith only [h]
            exact mul_le_mul_of_nonneg_right hcoeff hsqL_pos.le
    change (r : ℝ) ≤ (g : ℝ) * max 3 (1 + 2 * Real.log ((n_1 : ℝ) / ((m_r - 1 : ℕ) : ℝ)) /
      Real.log (L ^ A / (Real.sqrt (r : ℝ) * (m_r : ℝ)))) at hE2
    have hmax_le :
        (g : ℝ) * max 3 (1 + 2 * Real.log ((n_1 : ℝ) / ((m_r - 1 : ℕ) : ℝ)) /
          Real.log (L ^ A / (Real.sqrt (r : ℝ) * (m_r : ℝ)))) ≤ ε * Real.sqrt L := by
      rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg g), max_le_iff]
      constructor
      · linarith only [h3g_le, mul_pos hε hsqL_pos]
      · rw [mul_add, mul_one]
        linarith only [h3g_le, hmain_term, Nat.cast_nonneg (α := ℝ) g]
    exact hE2.trans hmax_le

private lemma smallWindowCount_isLittleO_sqrt_log_of_allPrimes_BS
    (hBS : AllPrimesBulkSmoothnessHypothesis) {C : ℝ} (hC : 0 < C) :
    (fun t : ℕ => ((smallWindowSet C t).ncard : ℝ)) =o[atTop]
      (fun t : ℕ => Real.sqrt (Real.log (t : ℝ))) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  set c : ℝ := min (ε / 2) (C / 2)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hcC : c < C := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hc_eps : c ≤ ε / 2 := min_le_left _ _
  have hmeso :=
    (Asymptotics.isLittleO_iff.mp (mesoCount_isLittleO_sqrt_log_of_allPrimes_BS hBS hc hcC))
      (by positivity : 0 < ε / 2)
  filter_upwards [hmeso, Filter.eventually_ge_atTop 2] with t ht_meso ht2
  have hsqL_nn : 0 ≤ Real.sqrt (Real.log (t : ℝ)) := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hsqL_nn] at ht_meso ⊢
  let S_lo : Set (ℕ × ℕ) :=
    {p ∈ leftHalfSet t | (p.2 : ℝ) ≤ c * Real.sqrt (Real.log (t : ℝ))}
  have hsub : smallWindowSet C t ⊆ S_lo ∪ mesoWindowSet c C t := by
    intro p hp
    rcases le_or_gt (p.2 : ℝ) (c * Real.sqrt (Real.log (t : ℝ))) with hle | hgt
    · exact Or.inl ⟨hp.1, hle⟩
    · exact Or.inr ⟨hp.1, hgt.le, hp.2.2⟩
  have hfin_lo : S_lo.Finite := (leftHalfSet_finite ht2).subset (fun _ hp => hp.1)
  have hfin_hi : (mesoWindowSet c C t).Finite := (leftHalfSet_finite ht2).subset (fun _ hp => hp.1)
  have hcard_le : (smallWindowSet C t).ncard ≤ S_lo.ncard + (mesoWindowSet c C t).ncard :=
    (Set.ncard_le_ncard hsub (hfin_lo.union hfin_hi)).trans (Set.ncard_union_le _ _)
  have hlo_le : (S_lo.ncard : ℝ) ≤ c * Real.sqrt (Real.log (t : ℝ)) := by
    have hnat : S_lo.ncard ≤ ⌊c * Real.sqrt (Real.log (t : ℝ))⌋₊ :=
      ncard_le_of_subset_leftHalfSet_of_snd_le ht2 (fun _ hp => hp.1)
        (fun p hp => Nat.le_floor hp.2)
    exact (by exact_mod_cast hnat : (S_lo.ncard : ℝ) ≤ _).trans
      (Nat.floor_le (by positivity))
  have hcardR :
      ((smallWindowSet C t).ncard : ℝ) ≤
        (S_lo.ncard : ℝ) + ((mesoWindowSet c C t).ncard : ℝ) := by exact_mod_cast hcard_le
  nlinarith

/-- **Conditional `o(√(log t))` bound under `AllPrimesBulkSmoothnessHypothesis` (`BS_all`)**:
combines the unconditional `√(log t)` tail bound on `[C * √(log t), M_0]` with `BS_all` on
`[2, C * √(log t)]` to yield `N(t) = o(√(log t))`. -/
theorem multiplicity_isLittleO_sqrt_log_of_allPrimes_bsa
    (hBS : AllPrimesBulkSmoothnessHypothesis) :
    (fun t : ℕ => (N t : ℝ)) =o[atTop] (fun t : ℕ => Real.sqrt (Real.log (t : ℝ))) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨C, hCε, hC3550⟩ := ((SqrtLogBound.tendsto_tailCoeff_atTop.eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 8))).and (eventually_ge_atTop (3550 : ℝ))).exists
  have hsmallO := Asymptotics.isLittleO_iff.mp
    (smallWindowCount_isLittleO_sqrt_log_of_allPrimes_BS hBS (C := C) (by linarith))
    (by positivity : (0 : ℝ) < ε / 8)
  obtain ⟨T1, hT1⟩ := multiplicity_le_six_add_two_mul_outer (1 / 12) (by norm_num) (by norm_num)
  obtain ⟨T2, hT2⟩ := SqrtLogBound.leftHalf_tail_bound_of_subinterval
    SqrtLogBound.subintervalBoundProp_holds hC3550 (by positivity : (0 : ℝ) < ε / 16)
  have hsqrt : Tendsto (fun t : ℕ => Real.sqrt (Real.log (t : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlog3 :
      Tendsto (fun t : ℕ => Real.log (Real.log (Real.log (t : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [hsmallO, hlog3.eventually_ge_atTop (10 ^ 8 : ℝ),
    hsqrt.eventually_ge_atTop (48 / ε), eventually_ge_atTop T1, eventually_ge_atTop T2,
    eventually_ge_atTop 16] with t hsmall hL3 hs htT1 htT2 ht16
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hsmall
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hmaster : (N t : ℝ) ≤ 6 + 2 * (outerLeftCount (1 / 12) t : ℝ) := by
    exact_mod_cast hT1 t htT1
  have hsplit := SqrtLogBound.outerLeftCount_le_smallWindow_add_tail ht16 hL3 C
  have htail := hT2 t htT2
  have h6 : 6 ≤ ε / 8 * Real.sqrt (Real.log (t : ℝ)) := by
    have := (div_le_iff₀ hε).mp hs
    linarith
  have htailC : (SqrtLogBound.tailCoeff C + ε / 16) * Real.sqrt (Real.log (t : ℝ)) ≤
      (ε / 8 + ε / 16) * Real.sqrt (Real.log (t : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  nlinarith

end SingmastersConjecture.Outer
