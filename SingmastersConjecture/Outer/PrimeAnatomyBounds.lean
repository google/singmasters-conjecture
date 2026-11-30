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
public import SingmastersConjecture.Outer.SqrtLogBound
public import SingmastersConjecture.Outer.SqrtLogBound.DyadicSum

/-!
# Prime-Anatomy Unconditional Multiplicity Bounds for Singmaster's Conjecture

This module establishes unconditional multiplicity bounds for Pascal's triangle entries
`t = C(n, m)` governed by the prime-factorization anatomy of `t`:

1. **Arithmetic Invariants**:
   - `maxPrimePow t` (`Q⁺(t) = max_{p ∣ t} p ^ v_p(t)`),
   - `omegaNat t` (`ω(t)`),
   - `bigOmegaNat t` (`Ω(t)`),
   - `radical t` (`rad(t)`), and
   - `allRoughPart Y t` (`R_all(t; Y) = ∏_{p ∣ t, p ^ v_p(t) > Y} p ^ v_p(t)`).
2. **Theorem 1 (Largest Prime-Power `Q⁺(t)` Bounds)**:
   Universal non-asymptotic bound `multiplicity_le_of_maxPrimePow` and asymptotic
   `o(√(log t))` corollary `multiplicity_isLittleO_sqrt_log_of_maxPrimePow`.
3. **Theorem 2 (Mahler Small-`ω(t)` Cap & Normal-Order `O(√(log log t))` Bound)**:
   `snd_le_five_fourths_omega_of_choose_eq` (`4 * m ≤ 5 * ω(t)`) and
   `multiplicity_isBigO_sqrt_loglog_of_omega_isBigO_loglog`
   (`ω(a_k) = O(log log a_k) ⟹ N(a_k) = O(√(log log a_k))`).
4. **Theorem 3 (Global Rough-Tail, Sub-Primorial `ω(t)`, and Sub-Exponential `rad(t)` Suite)**:
   `multiplicity_isLittleO_sqrt_log_of_allRoughPart`,
   `multiplicity_isLittleO_sqrt_log_of_omega_littleO`, and
   `multiplicity_isLittleO_sqrt_log_of_log_radical_littleO`.
5. **Theorem 4 (Large-`Ω(t)` Power-Saving Pinch)**:
   `multiplicity_pow_saving_of_bigOmega_ge`
   (`Ω(a_k) ≥ (K + ε) log a_k / log log a_k ⟹ N(a_k) ≤ 3 (log a_k) ^ (1 / K - β)`).
-/

@[expose] public section

open Real Filter Asymptotics
open scoped BigOperators

namespace SingmastersConjecture.Outer

/-! ## Section 1: Arithmetic Invariants of `t` -/

/-- The largest exact prime-power divisor `Q⁺(t) = max_{p ∣ t} p ^ v_p(t)` of `t`
(returning `0` when `t.primeFactors` is empty). -/
def maxPrimePow (t : ℕ) : ℕ :=
  t.primeFactors.sup (fun p => p ^ padicValNat p t)

/-- The number `ω(t)` of distinct prime divisors of `t`. -/
def omegaNat (t : ℕ) : ℕ :=
  t.primeFactors.card

/-- The number `Ω(t) = ∑_{p ∣ t} v_p(t)` of prime divisors of `t` counted with multiplicity. -/
def bigOmegaNat (t : ℕ) : ℕ :=
  ∑ p ∈ t.primeFactors, padicValNat p t

/-- The squarefree radical `rad(t) = ∏_{p ∣ t} p` of `t`. -/
def radical (t : ℕ) : ℕ :=
  ∏ p ∈ t.primeFactors, p

open Classical in
/-- The `Y`-rough prime-power product `R_all(t; Y) = ∏_{q ∈ Q_all(t), q > Y} q` over all exact
prime-power divisors `q = p ^ v_p(t)` of `t` exceeding `Y`. -/
noncomputable def allRoughPart (Y : ℝ) (t : ℕ) : ℕ :=
  ∏ q ∈ (t.primeFactors.image (fun p => p ^ padicValNat p t)).filter (fun q : ℕ => Y < (q : ℝ)), q

/-! ## Section 2: Self-Contained All-Primes Lemma P and All-Primes Theorem D -/

private def allPrimePows (t : ℕ) : Finset ℕ :=
  t.primeFactors.image (fun p => p ^ padicValNat p t)

private lemma mem_allPrimePows {t q : ℕ} (ht : t ≠ 0) :
    q ∈ allPrimePows t ↔ ∃ p : ℕ, p.Prime ∧ p ∣ t ∧ q = p ^ padicValNat p t := by
  simp only [allPrimePows, Finset.mem_image, Nat.mem_primeFactors]
  constructor
  · rintro ⟨p, ⟨hp, hdvd, _⟩, rfl⟩
    exact ⟨p, hp, hdvd, rfl⟩
  · rintro ⟨p, hp, hdvd, rfl⟩
    exact ⟨p, ⟨hp, hdvd, ht⟩, rfl⟩

private lemma allPrimePows_pairwise_coprime {t : ℕ} (ht : t ≠ 0) :
    ∀ q₁ ∈ allPrimePows t, ∀ q₂ ∈ allPrimePows t, q₁ ≠ q₂ → Nat.Coprime q₁ q₂ := by
  intro q₁ hq₁ q₂ hq₂ hne
  obtain ⟨p₁, hp₁, _, rfl⟩ := (mem_allPrimePows ht).mp hq₁
  obtain ⟨p₂, hp₂, _, rfl⟩ := (mem_allPrimePows ht).mp hq₂
  have hpne : p₁ ≠ p₂ := by
    rintro rfl
    exact hne rfl
  exact ((Nat.coprime_primes hp₁ hp₂).mpr hpne).pow _ _

private lemma prod_allPrimePows_eq {t : ℕ} (ht : t ≠ 0) :
    ∏ q ∈ allPrimePows t, q = t := by
  unfold allPrimePows
  rw [Finset.prod_image]
  · have hcongr :
        ∏ p ∈ t.primeFactors, p ^ padicValNat p t =
          ∏ p ∈ t.primeFactors, p ^ t.factorization p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Nat.factorization_def t (Nat.prime_of_mem_primeFactors hp)]
    rw [hcongr, ← Nat.prod_factorization_eq_prod_primeFactors,
      Nat.prod_factorization_pow_eq_self ht]
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := Nat.mem_primeFactors.mp hp₁
    have h2 := Nat.mem_primeFactors.mp hp₂
    have hv1 : 1 ≤ padicValNat p₁ t := by
      have : Fact p₁.Prime := ⟨h1.1⟩
      exact one_le_padicValNat_of_dvd ht h1.2.1
    have hdvd : p₁ ∣ p₂ ^ padicValNat p₂ t := by
      dsimp only at heq
      rw [← heq]
      exact dvd_pow_self p₁ (by omega)
    exact (Nat.prime_dvd_prime_iff_eq h1.1 h2.1).mp (h1.1.dvd_of_dvd_pow hdvd)

private lemma allRoughPart_pos (Y : ℝ) (t : ℕ) : 0 < allRoughPart Y t := by
  classical
  unfold allRoughPart
  refine Finset.prod_pos fun q hq => ?_
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hq).1
  exact pow_pos (Nat.pos_of_mem_primeFactors hp) _

private lemma log_allRoughPart_ge {t : ℕ} (ht : 1 ≤ t) {Y : ℝ} (hY : 1 ≤ Y) :
    Real.log (t : ℝ) - (omegaNat t : ℝ) * Real.log Y ≤ Real.log (allRoughPart Y t : ℝ) := by
  classical
  have ht_ne : t ≠ 0 := by omega
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hY_pos : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hprod_split :
      allRoughPart Y t *
        ∏ q ∈ (allPrimePows t).filter (fun q : ℕ => ¬ Y < (q : ℝ)), q = t := by
    unfold allRoughPart allPrimePows
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact prod_allPrimePows_eq ht_ne
  set S_sm := (allPrimePows t).filter (fun q : ℕ => ¬ Y < (q : ℝ))
  have hsm_le : ((∏ q ∈ S_sm, q : ℕ) : ℝ) ≤ Y ^ omegaNat t := by
    rw [Nat.cast_prod]
    calc ∏ q ∈ S_sm, (q : ℝ)
        ≤ ∏ _q ∈ S_sm, Y := by
          refine Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun q hq => ?_
          exact not_lt.mp (Finset.mem_filter.mp hq).2
      _ = Y ^ S_sm.card := Finset.prod_const Y
      _ ≤ Y ^ omegaNat t := by
          refine pow_le_pow_right₀ hY ?_
          exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  have ht_le : (t : ℝ) ≤ (allRoughPart Y t : ℝ) * Y ^ omegaNat t := by
    have hcast : (t : ℝ) = (allRoughPart Y t : ℝ) * ((∏ q ∈ S_sm, q : ℕ) : ℝ) := by
      exact_mod_cast hprod_split.symm
    rw [hcast]
    exact mul_le_mul_of_nonneg_left hsm_le (Nat.cast_nonneg _)
  have hR_pos : (0 : ℝ) < (allRoughPart Y t : ℝ) := Nat.cast_pos.mpr (allRoughPart_pos Y t)
  have hlog := Real.log_le_log ht_pos ht_le
  rw [Real.log_mul hR_pos.ne' (pow_pos hY_pos _).ne', Real.log_pow] at hlog
  linarith

/-- Self-contained All-Primes Lemma P via Erdős's max-valuation argument on `n.descFactorial m`:
for any `1 ≤ m ≤ n`, `n.choose m = t`, and prime `p`, letting `q = p ^ padicValNat p t`, we have
`n % q < m` and `q ∣ (n - n % q)` (in particular when `q ≥ m`). -/
private lemma all_primes_residue_lt_and_dvd {n m t p : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hchoose : n.choose m = t) (hp : p.Prime) :
    let q := p ^ padicValNat p t
    n % q < m ∧ q ∣ (n - n % q) := by
  intro q
  have hq_pos : 0 < q := pow_pos hp.pos _
  have hdvd_mod : q ∣ (n - n % q) := ⟨n / q, by have := Nat.div_add_mod n q; omega⟩
  refine ⟨?_, hdvd_mod⟩
  by_cases hqm : q ≤ m
  · exact lt_of_lt_of_le (Nat.mod_lt n hq_pos) hqm
  · have ht_pos : 0 < t := hchoose ▸ Nat.choose_pos hmn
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
    have hfac_dvd : j₀.factorial * (m - 1 - j₀).factorial ∣ m.factorial := by
      have h1 : j₀.factorial * (m - 1 - j₀).factorial ∣ (m - 1).factorial :=
        ⟨(m - 1).choose j₀, by
          rw [mul_comm, ← mul_assoc, Nat.choose_mul_factorial_mul_factorial (by omega)]⟩
      exact dvd_trans h1 (Nat.factorial_dvd_factorial (by omega))
    have hfac_le :
        j₀.factorial.factorization p + (m - 1 - j₀).factorial.factorization p ≤
          m.factorial.factorization p := by
      have hmul_ne : j₀.factorial * (m - 1 - j₀).factorial ≠ 0 :=
        mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
      have hle := (Nat.factorization_le_iff_dvd hmul_ne (Nat.factorial_ne_zero m)).mpr hfac_dvd p
      simpa only [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
        Finsupp.add_apply] using hle
    have herase_le :
        ∑ j ∈ (Finset.range m).erase j₀, (n - j).factorization p ≤ m.factorial.factorization p := by
      rw [herase_eq, Finset.sum_union hdisj]
      omega
    have ht_le_j₀ : padicValNat p t ≤ (n - j₀).factorization p := by
      rw [← Nat.factorization_def t hp]
      omega
    have hq_dvd_sub : q ∣ n - j₀ :=
      dvd_trans (Nat.pow_dvd_pow p ht_le_j₀) (Nat.ordProj_dvd (n - j₀) p)
    obtain ⟨u, hu⟩ := hq_dvd_sub
    have hn_eq : n = q * u + j₀ := by omega
    have hj₀_lt_q : j₀ < q := by omega
    have hmod : n % q = j₀ := by
      rw [hn_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hj₀_lt_q]
    omega

private lemma log_ratio_ge_mul_of_step {r : ℕ} (ns : Fin r → ℕ)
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
    have ih := log_ratio_ge_mul_of_step ns hpos hsep d a (by omega)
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
/-- Self-contained All-Primes Theorem D (`bulk_smoothness_dichotomy` over `allPrimePows t`). -/
private lemma allPrimePows_bulk_smoothness_dichotomy {t r : ℕ} (hr : 2 ≤ r)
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
  have hk_ge1 : 1 ≤ k := Nat.div_pos (by omega) hg_ge1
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
        have hlog_step := log_ratio_ge_mul_of_step ns hn_pos hsep_log g (j * g) hlt_r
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
      have hrem_Q : ∀ q ∈ allPrimePows t, ∀ j : Fin k, ns' j % q ≤ m_r - 1 := by
        intro q hq j
        obtain ⟨p, hp, _, rfl⟩ := (mem_allPrimePows ht_ne).mp hq
        let idx : Fin r := ⟨j.1 * g, hidx_lt j⟩
        have hms_le : ms idx ≤ m_r :=
          hms_mono.monotone (by change idx.1 ≤ r - 1; have := idx.2; omega)
        have hms1 : 1 ≤ ms idx := by have := hms_ge2 idx; omega
        have hmn : ms idx ≤ ns idx := by have := h2m idx; omega
        have hP := all_primes_residue_lt_and_dvd hms1 hmn (hchoose idx) hp
        have : ns' j % p ^ padicValNat p t < ms idx := hP.1
        omega
      have hgt_k : 2 * k * (m_r - 1) * ns' ⟨0, by omega⟩ <
          ∏ q ∈ (allPrimePows t).filter (fun q : ℕ => Y < (q : ℝ)), q := by
        rw [hns'_0]
        have hle : 2 * k * (m_r - 1) * n_1 ≤ 2 * r * m_r * n_1 := by
          have h1 : k * (m_r - 1) ≤ r * m_r := Nat.mul_le_mul hk_le_r (Nat.sub_le m_r 1)
          nlinarith
        exact lt_of_le_of_lt hle hgt_r
      have hY_pos : 0 < Y := lt_trans (by positivity) hY
      have hS := bulk_power_smoothness_threshold (by omega : 2 ≤ k) (by omega : 1 ≤ m_r - 1)
        hH_ge ns' hns'_pos hsep' (allPrimePows t)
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

private lemma exists_ordered_solutions_of_subset_leftHalf {t : ℕ} (ht : 2 ≤ t)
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

private lemma card_le_last_col {t : ℕ} (ht : 2 ≤ t) {S : Set (ℕ × ℕ)} (hS : S ⊆ leftHalfSet t)
    (ns ms : Fin S.ncard → ℕ) (hms_mono : StrictMono ms)
    (hmem : ∀ i : Fin S.ncard, (ns i, ms i) ∈ S) (hpos : 0 < S.ncard) :
    S.ncard ≤ ms ⟨S.ncard - 1, by omega⟩ := by
  have hfin : S.Finite := (leftHalfSet_finite ht).subset hS
  have hmaps : ∀ p ∈ S, p.2 ≤ ms ⟨S.ncard - 1, by omega⟩ := by
    intro p hp
    have hinj_i : Function.Injective (fun i : Fin S.ncard => (ns i, ms i)) := fun a b hab =>
      hms_mono.injective (congr_arg Prod.snd hab)
    have himg_sub : Finset.univ.image (fun i : Fin S.ncard => (ns i, ms i)) ⊆ hfin.toFinset := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hfin.mem_toFinset.mpr (hmem i)
    have hcard_eq : (Finset.univ.image (fun i : Fin S.ncard => (ns i, ms i))).card =
        hfin.toFinset.card := by
      rw [Finset.card_image_of_injective _ hinj_i, Finset.card_univ, Fintype.card_fin,
        ← Set.ncard_eq_toFinset_card _ hfin]
    have hEq := Finset.eq_of_subset_of_card_le himg_sub hcard_eq.ge
    have hp_mem : p ∈ Finset.univ.image (fun i : Fin S.ncard => (ns i, ms i)) :=
      hEq ▸ hfin.mem_toFinset.mpr hp
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hp_mem
    rw [← hi]
    exact hms_mono.monotone (by change i.1 ≤ S.ncard - 1; have := i.2; omega)
  exact ncard_le_of_subset_leftHalfSet_of_snd_le ht hS hmaps

/-! ## Section 3: Theorem 1 — Largest Prime-Power `Q⁺(t)` Bounds -/

private lemma maxPrimePow_le_of_choose_eq {n m t : ℕ} (hn : 1 ≤ n) (h : n.choose m = t) :
    maxPrimePow t ≤ n :=
  Finset.sup_le fun _p hp =>
    pow_padicValNat_le_of_choose_eq (Nat.prime_of_mem_primeFactors hp) hn h

private lemma two_le_maxPrimePow {t : ℕ} (ht : 2 ≤ t) : 2 ≤ maxPrimePow t := by
  have hp_mem : t.minFac ∈ t.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd t, by omega⟩
  have hp_prime : t.minFac.Prime := Nat.minFac_prime (by omega)
  have : Fact t.minFac.Prime := ⟨hp_prime⟩
  have hv : 1 ≤ padicValNat t.minFac t :=
    one_le_padicValNat_of_dvd (by omega) (Nat.minFac_dvd t)
  calc 2 ≤ t.minFac := hp_prime.two_le
    _ = t.minFac ^ 1 := (pow_one _).symm
    _ ≤ t.minFac ^ padicValNat t.minFac t := Nat.pow_le_pow_right hp_prime.pos hv
    _ ≤ maxPrimePow t := Finset.le_sup (f := fun p => p ^ padicValNat p t) hp_mem

private lemma three_mul_centralBinom_le (m : ℕ) (hm : 1 ≤ m) :
    3 * (2 * m).choose m ≤ (2 * (m + 1)).choose (m + 1) := by
  have h1 : (2 * m + 2) * (2 * m + 1).choose m = (2 * m + 2).choose (m + 1) * (m + 1) :=
    Nat.add_one_mul_choose_eq (2 * m + 1) m
  have h2 : (2 * m + 1).choose m * (m + 1) = (2 * m).choose m * (2 * m + 1) := by
    have hsub : 2 * m + 1 - m = m + 1 := by omega
    have hsym1 : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
      rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1), hsub]
    have hstep := Nat.add_one_mul_choose_eq (2 * m) m
    rw [hsym1] at hstep
    rw [mul_comm (2 * m + 1) ((2 * m).choose m)] at hstep
    exact hstep.symm
  have hid :
      (m + 1) * (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
    have h22 : 2 * (m + 1) = 2 * m + 2 := by ring
    rw [h22]
    have h3 : (2 * m + 2) * ((2 * m + 1).choose m * (m + 1)) =
        (2 * m + 2) * ((2 * m).choose m * (2 * m + 1)) := by rw [h2]
    have h4 : (2 * m + 2) * ((2 * m + 1).choose m * (m + 1)) =
        ((m + 1) * (2 * m + 2).choose (m + 1)) * (m + 1) := by
      calc (2 * m + 2) * ((2 * m + 1).choose m * (m + 1))
          = ((2 * m + 2) * (2 * m + 1).choose m) * (m + 1) := by ring
        _ = ((2 * m + 2).choose (m + 1) * (m + 1)) * (m + 1) := by rw [h1]
        _ = ((m + 1) * (2 * m + 2).choose (m + 1)) * (m + 1) := by ring
    have h5 : (2 * m + 2) * ((2 * m).choose m * (2 * m + 1)) =
        (2 * (2 * m + 1) * (2 * m).choose m) * (m + 1) := by ring
    rw [h4, h5] at h3
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m) h3
  have hle : (m + 1) * (3 * (2 * m).choose m) ≤ (m + 1) * (2 * (m + 1)).choose (m + 1) := by
    rw [hid]
    have h3m : (m + 1) * 3 ≤ 2 * (2 * m + 1) := by omega
    calc (m + 1) * (3 * (2 * m).choose m) = ((m + 1) * 3) * (2 * m).choose m := by ring
      _ ≤ (2 * (2 * m + 1)) * (2 * m).choose m := Nat.mul_le_mul_right _ h3m
  exact Nat.le_of_mul_le_mul_left hle (Nat.succ_pos m)

private lemma three_pow_lt_centralBinom {m : ℕ} (hm : 5 ≤ m) :
    3 ^ m < (2 * m).choose m := by
  induction m, hm using Nat.le_induction with
  | base =>
    have h10 : Nat.choose 10 5 = 252 := by
      rw [Nat.choose_eq_descFactorial_div_factorial]
      decide
    rw [show 2 * 5 = 10 by rfl, h10]
    norm_num
  | succ k hk ih =>
    have hstep := three_mul_centralBinom_le k (by omega)
    rw [pow_succ']
    omega

private lemma exp_lt_centralBinom {m : ℕ} (hm : 4 ≤ m) :
    Real.exp (m : ℝ) < ((2 * m).choose m : ℝ) := by
  rcases eq_or_lt_of_le hm with rfl | hgt
  · have h8 : Nat.choose 8 4 = 70 := by
      rw [Nat.choose_eq_descFactorial_div_factorial]
      decide
    rw [show (2 * 4 : ℕ) = 8 by norm_num, h8]
    have he : Real.exp 1 < 11 / 4 := by linarith [Real.exp_one_lt_d9]
    have hpow : Real.exp 1 ^ 4 < (11 / 4 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    have hexp4 : Real.exp ((4 : ℕ) : ℝ) = Real.exp 1 ^ 4 := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [hexp4]
    norm_num at hpow ⊢
    linarith
  · have h3 := three_pow_lt_centralBinom (by omega : 5 ≤ m)
    have hexpm : Real.exp (m : ℝ) = Real.exp 1 ^ m := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [hexpm]
    have hlt1 : Real.exp 1 ^ m < (3 : ℝ) ^ m :=
      pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by omega)
    have hlt2 : (3 : ℝ) ^ m < ((2 * m).choose m : ℝ) := by exact_mod_cast h3
    exact lt_trans hlt1 hlt2

/-- **Theorem 1 (Universal Non-Asymptotic Largest Prime-Power `Q⁺(t)` Bound)**: for every integer
`t ≥ 16` with `log t < maxPrimePow t`,
`N(t) ≤ max 6 (2 * log t / (log (maxPrimePow t) - log (log t)) + 2)`. -/
theorem multiplicity_le_of_maxPrimePow {t : ℕ} (ht : 16 ≤ t)
    (hQ : Real.log (t : ℝ) < (maxPrimePow t : ℝ)) :
    (N t : ℝ) ≤ max 6
      (2 * Real.log (t : ℝ) /
        (Real.log (maxPrimePow t : ℝ) - Real.log (Real.log (t : ℝ))) + 2) := by
  have ht2 : 2 ≤ t := by omega
  set L : ℝ := Real.log (t : ℝ)
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
  by_cases hall : ∀ p ∈ leftHalfSet t, p.2 ≤ 3
  · have hcard : (leftHalfSet t).ncard ≤ 3 :=
      ncard_le_of_subset_leftHalfSet_of_snd_le ht2 Set.Subset.rfl hall
    have hN : N t ≤ 6 := (multiplicity_le_two_mul_leftHalf t ht2).trans (by omega)
    have hNR : (N t : ℝ) ≤ 6 := by exact_mod_cast hN
    exact hNR.trans (le_max_left _ _)
  · push Not at hall
    obtain ⟨p₀, hp₀_mem, hp₀_gt⟩ := hall
    have hfin : (leftHalfSet t).Finite := leftHalfSet_finite ht2
    have hne : hfin.toFinset.Nonempty := ⟨p₀, hfin.mem_toFinset.mpr hp₀_mem⟩
    obtain ⟨⟨n, m⟩, hnm_mem, hnm_max⟩ := Finset.exists_max_image hfin.toFinset Prod.snd hne
    have hnm_lh : (n, m) ∈ leftHalfSet t := hfin.mem_toFinset.mp hnm_mem
    have hm4 : 4 ≤ m := by
      have hle := hnm_max p₀ (hfin.mem_toFinset.mpr hp₀_mem)
      dsimp only at hle
      omega
    have hbound_all : ∀ p ∈ leftHalfSet t, p.2 ≤ m := fun p hp =>
      hnm_max p (hfin.mem_toFinset.mpr hp)
    have hcard : (leftHalfSet t).ncard ≤ m :=
      ncard_le_of_subset_leftHalfSet_of_snd_le ht2 Set.Subset.rfl hbound_all
    have hN_le : N t ≤ 2 * m := (multiplicity_le_two_mul_leftHalf t ht2).trans (by omega)
    have hch : n.choose m = t := hnm_lh.1
    have h2m : 2 * m ≤ n := hnm_lh.2
    have hm_lt_L : (m : ℝ) < L := by
      have hexp_lt : Real.exp (m : ℝ) < (t : ℝ) := by
        have h1 := exp_lt_centralBinom hm4
        have h2 : ((2 * m).choose m : ℝ) ≤ (t : ℝ) := by
          rw [← hch]
          exact_mod_cast Nat.choose_le_choose m h2m
        exact lt_of_lt_of_le h1 h2
      have h := Real.log_lt_log (Real.exp_pos _) hexp_lt
      rwa [Real.log_exp] at h
    have hQ_le_n : (maxPrimePow t : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast maxPrimePow_le_of_choose_eq (by omega : 1 ≤ n) hch
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hdiv_le : (maxPrimePow t : ℝ) / L ≤ (n : ℝ) / (m : ℝ) :=
      div_le_div₀ (by linarith) hQ_le_n hm_pos hm_lt_L.le
    have hpow_le : ((maxPrimePow t : ℝ) / L) ^ m ≤ (t : ℝ) := by
      have h1 : ((maxPrimePow t : ℝ) / L) ^ m ≤ ((n : ℝ) / (m : ℝ)) ^ m :=
        pow_le_pow_left₀ (by positivity) hdiv_le m
      have h2 : ((n : ℝ) / (m : ℝ)) ^ m ≤ (t : ℝ) := by
        rw [← hch]
        exact div_pow_le_choose (by omega)
      exact h1.trans h2
    have hQ_pos : (0 : ℝ) < (maxPrimePow t : ℝ) := lt_trans hL_pos hQ
    have hlog_pow := Real.log_le_log (pow_pos (div_pos hQ_pos hL_pos) m) hpow_le
    rw [Real.log_pow, Real.log_div hQ_pos.ne' hL_pos.ne'] at hlog_pow
    have hden_pos : 0 < Real.log (maxPrimePow t : ℝ) - Real.log L :=
      sub_pos.mpr (Real.log_lt_log hL_pos hQ)
    have hm_le : (m : ℝ) ≤ L / (Real.log (maxPrimePow t : ℝ) - Real.log L) :=
      (le_div_iff₀ hden_pos).mpr hlog_pow
    have hNR : (N t : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hN_le
    have hstep : (N t : ℝ) ≤ 2 * L / (Real.log (maxPrimePow t : ℝ) - Real.log L) + 2 := by
      rw [mul_div_assoc]
      linarith
    exact hstep.trans (le_max_right _ _)

/-- **Theorem 1 (Asymptotic `Q⁺(t)` Corollary)**: along any sequence `a k → ∞` with
`√(log (a k)) = o(log (maxPrimePow (a k)))`, we have `N(a k) = o(√(log (a k)))`. -/
theorem multiplicity_isLittleO_sqrt_log_of_maxPrimePow {a : ℕ → ℕ}
    (ha : Tendsto a atTop atTop)
    (hQ : (fun k => Real.sqrt (Real.log (a k : ℝ))) =o[atTop]
      (fun k => Real.log (maxPrimePow (a k) : ℝ))) :
    (fun k => (N (a k) : ℝ)) =o[atTop]
      (fun k => Real.sqrt (Real.log (a k : ℝ))) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  set c : ℝ := min (1 / 2) (ε / 8)
  have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
  have hQc := (Asymptotics.isLittleO_iff.mp hQ) hc_pos
  have hlog_tend : Tendsto (fun k => Real.log (a k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ha)
  set L_req : ℝ := max 4096 ((6 / ε) ^ 2)
  filter_upwards [hQc, ha.eventually_ge_atTop 16,
    hlog_tend.eventually_ge_atTop L_req] with k hQk ha16 hL_ge
  set L : ℝ := Real.log (a k : ℝ)
  have hL_4096 : 4096 ≤ L := le_trans (le_max_left _ _) hL_ge
  have hL_pos : 0 < L := by linarith
  have hsqL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hQ2 : (2 : ℝ) ≤ (maxPrimePow (a k) : ℝ) := by
    exact_mod_cast two_le_maxPrimePow (by omega : 2 ≤ a k)
  have hlogQ_pos : 0 < Real.log (maxPrimePow (a k) : ℝ) := Real.log_pos (by linarith)
  rw [Real.norm_of_nonneg hsqL_pos.le, Real.norm_of_nonneg hlogQ_pos.le] at hQk
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hsqL_pos.le]
  have hlogL_le_sq : Real.log L ≤ Real.sqrt L := by
    have h1 : Real.log L ≤ 4 * L ^ ((1 : ℝ) / 4) := by
      have h := Real.log_le_rpow_div hL_pos.le (by norm_num : (0 : ℝ) < 1 / 4)
      linarith
    have hL14 : 8 ≤ L ^ ((1 : ℝ) / 4) := by
      have hpow : (8 : ℝ) ^ (4 : ℕ) ≤ L := by norm_num; linarith
      have hr := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hr
      norm_num at hr
      exact hr
    have hsq_eq : Real.sqrt L = L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL_pos]
      congr 1; norm_num
    nlinarith [Real.rpow_pos_of_pos hL_pos (1 / 4 : ℝ)]
  have hlogQ_ge_2sq : 2 * Real.sqrt L ≤ Real.log (maxPrimePow (a k) : ℝ) := by
    have hc_half : c ≤ 1 / 2 := min_le_left _ _
    have h1 : c * Real.log (maxPrimePow (a k) : ℝ) ≤ (1 / 2) * Real.log (maxPrimePow (a k) : ℝ) :=
      mul_le_mul_of_nonneg_right hc_half hlogQ_pos.le
    linarith
  have hlogQ_ge_eps : (8 / ε) * Real.sqrt L ≤ Real.log (maxPrimePow (a k) : ℝ) := by
    have hc_eps : c ≤ ε / 8 := min_le_right _ _
    have h1 : Real.sqrt L ≤ (ε / 8) * Real.log (maxPrimePow (a k) : ℝ) :=
      hQk.trans (mul_le_mul_of_nonneg_right hc_eps hlogQ_pos.le)
    rw [div_mul_eq_mul_div, div_le_iff₀ hε]
    linarith
  have hQ_gt_L : L < (maxPrimePow (a k) : ℝ) := by
    have hlt : Real.log L < Real.log (maxPrimePow (a k) : ℝ) := by linarith
    have hexp := Real.exp_lt_exp.mpr hlt
    rwa [Real.exp_log hL_pos, Real.exp_log (by linarith)] at hexp
  have hbound := multiplicity_le_of_maxPrimePow ha16 hQ_gt_L
  have hsq_ge_eps : 6 / ε ≤ Real.sqrt L := by
    have h1 : (6 / ε) ^ 2 ≤ L := le_trans (le_max_right _ _) hL_ge
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  have h6_le : 6 ≤ ε * Real.sqrt L := (div_le_iff₀' hε).mp hsq_ge_eps
  have hden_ge : (4 / ε) * Real.sqrt L ≤ Real.log (maxPrimePow (a k) : ℝ) - Real.log L := by
    have hhalf : Real.log L ≤ (1 / 2) * Real.log (maxPrimePow (a k) : ℝ) := by linarith
    have heq : (4 / ε) * Real.sqrt L = (1 / 2) * ((8 / ε) * Real.sqrt L) := by ring
    linarith
  have hfrac_le :
      2 * L / (Real.log (maxPrimePow (a k) : ℝ) - Real.log L) ≤ (ε / 2) * Real.sqrt L := by
    have hden_pos : 0 < (4 / ε) * Real.sqrt L := by positivity
    calc 2 * L / (Real.log (maxPrimePow (a k) : ℝ) - Real.log L)
        ≤ 2 * L / ((4 / ε) * Real.sqrt L) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
      _ = (ε / 2) * Real.sqrt L := by
          rw [div_eq_iff hden_pos.ne']
          have hLs : L = Real.sqrt L * Real.sqrt L := (Real.mul_self_sqrt hL_pos.le).symm
          calc 2 * L = 2 * (Real.sqrt L * Real.sqrt L) := by rw [← hLs]
            _ = (ε / 2) * Real.sqrt L * ((4 / ε) * Real.sqrt L) := by
                field_simp [hε.ne']; ring
  refine hbound.trans (max_le h6_le ?_)
  linarith

/-! ## Section 4: Theorem 2 — Mahler Small-`ω(t)` Cap & Normal-Order `O(√(log log t))` Bound -/

/-- **Theorem 2 (Mahler Small-`ω(t)` Column Cap)**: for every `t ≥ 16` with `16 ≤ log t` and
`10 * ω(t) * log (log t) ≤ log t`, every left-half solution `(n, m) ∈ leftHalfSet t` satisfies
`4 * m ≤ 5 * ω(t)`. -/
theorem snd_le_five_fourths_omega_of_choose_eq {t n m : ℕ} (ht : 16 ≤ t)
    (hL : 16 ≤ Real.log (t : ℝ))
    (hW : 10 * (omegaNat t : ℝ) * Real.log (Real.log (t : ℝ)) ≤ Real.log (t : ℝ))
    (hmem : (n, m) ∈ leftHalfSet t) :
    4 * m ≤ 5 * omegaNat t := by
  have ht2 : 2 ≤ t := by omega
  have ht_ne : t ≠ 0 := by omega
  set L : ℝ := Real.log (t : ℝ)
  set W : ℕ := omegaNat t
  have hch : n.choose m = t := hmem.1
  have h2m : 2 * m ≤ n := hmem.2
  have hm1 : 1 ≤ m := (solution_bounds ht2 hch).1
  have hn1 : 1 ≤ n := by omega
  have hW_pos : 0 < W := by
    have hmin : t.minFac ∈ t.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd t, ht_ne⟩
    exact Finset.card_pos.mpr ⟨t.minFac, hmin⟩
  have hWR_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW_pos
  have ht_le_pow : t ≤ n ^ W := by
    have hprod : ∏ p ∈ t.primeFactors, p ^ t.factorization p = t := by
      rw [← Nat.prod_factorization_eq_prod_primeFactors, Nat.prod_factorization_pow_eq_self ht_ne]
    rw [← hprod]
    calc ∏ p ∈ t.primeFactors, p ^ t.factorization p
        ≤ ∏ _p ∈ t.primeFactors, n := by
          refine Finset.prod_le_prod' fun p hp => ?_
          have hprime := Nat.prime_of_mem_primeFactors hp
          rw [Nat.factorization_def t hprime]
          exact pow_padicValNat_le_of_choose_eq hprime hn1 hch
      _ = n ^ W := Finset.prod_const n
  have hL_le_Wlogn : L ≤ (W : ℝ) * Real.log (n : ℝ) := by
    have hcast : (t : ℝ) ≤ (n : ℝ) ^ W := by exact_mod_cast ht_le_pow
    have hlog := Real.log_le_log (by exact_mod_cast (show 0 < t by omega)) hcast
    rwa [Real.log_pow] at hlog
  have h10_logL : 10 * Real.log L ≤ Real.log (n : ℝ) := by
    have hmul : (W : ℝ) * (10 * Real.log L) ≤ (W : ℝ) * Real.log (n : ℝ) := by linarith
    exact le_of_mul_le_mul_left hmul hWR_pos
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hm_le_2L : (m : ℝ) ≤ 2 * L := by
    have h2pow : (2 : ℝ) ^ m ≤ (t : ℝ) := by
      have h1 : (((2 * m : ℕ) : ℝ) / (m : ℝ)) ^ m ≤ ((2 * m).choose m : ℝ) :=
        div_pow_le_choose (by omega)
      have h2 : (((2 * m : ℕ) : ℝ) / (m : ℝ)) = 2 := by
        push_cast
        have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hmR]
      rw [h2] at h1
      have h3 : ((2 * m).choose m : ℝ) ≤ (t : ℝ) := by
        rw [← hch]
        exact_mod_cast Nat.choose_le_choose m h2m
      exact h1.trans h3
    have hlog2p := Real.log_le_log (by positivity) h2pow
    rw [Real.log_pow] at hlog2p
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hlogm_le : Real.log (m : ℝ) ≤ (1 / 5 : ℝ) * Real.log (n : ℝ) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have h1 : Real.log (m : ℝ) ≤ Real.log (2 * L) := Real.log_le_log hm_pos hm_le_2L
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have hlog2_lt : Real.log 2 ≤ Real.log L := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hdiv_pow : ((n : ℝ) / (m : ℝ)) ^ m ≤ (t : ℝ) := by
    rw [← hch]
    exact div_pow_le_choose (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hlog_div := Real.log_le_log (pow_pos (div_pos hn_pos hm_pos) m) hdiv_pow
  rw [Real.log_pow, Real.log_div hn_pos.ne' hm_pos.ne'] at hlog_div
  have h45 : (m : ℝ) * ((4 / 5 : ℝ) * Real.log (n : ℝ)) ≤ (W : ℝ) * Real.log (n : ℝ) := by
    have h1 : (4 / 5 : ℝ) * Real.log (n : ℝ) ≤ Real.log (n : ℝ) - Real.log (m : ℝ) := by linarith
    have h2 : (m : ℝ) * ((4 / 5 : ℝ) * Real.log (n : ℝ)) ≤
        (m : ℝ) * (Real.log (n : ℝ) - Real.log (m : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 hm_pos.le
    linarith
  have h45' : ((4 / 5 : ℝ) * (m : ℝ)) * Real.log (n : ℝ) ≤ (W : ℝ) * Real.log (n : ℝ) := by
    linarith
  have hcancel : (4 / 5 : ℝ) * (m : ℝ) ≤ (W : ℝ) := le_of_mul_le_mul_right h45' hlogn_pos
  have hR : (4 : ℝ) * (m : ℝ) ≤ 5 * (W : ℝ) := by linarith
  exact_mod_cast hR

/-- **Theorem 2 (Normal-Order `O(√(log log t))` Bound)**: along any sequence `a k → ∞` with
`ω(a k) = O(log log (a k))` (which holds for almost all integers by Hardy–Ramanujan), we have
unconditionally `N(a k) = O(√(log log (a k)))`. -/
theorem multiplicity_isBigO_sqrt_loglog_of_omega_isBigO_loglog {a : ℕ → ℕ}
    (ha : Tendsto a atTop atTop)
    (hW : (fun k => (omegaNat (a k) : ℝ)) =O[atTop]
      (fun k => Real.log (Real.log (a k : ℝ)))) :
    (fun k => (N (a k) : ℝ)) =O[atTop]
      (fun k => Real.sqrt (Real.log (Real.log (a k : ℝ)))) := by
  obtain ⟨C_W, hC_W⟩ := Asymptotics.isBigO_iff.mp hW
  set B : ℝ := max 1 C_W
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := by linarith
  have hlog_tend : Tendsto (fun k => Real.log (a k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ha)
  have hloglog_tend : Tendsto (fun k => Real.log (Real.log (a k : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_tend
  set L_req : ℝ := max 16 ((512 * B ^ 2) ^ 4)
  refine IsBigO.of_bound (40 * Real.sqrt B) ?_
  filter_upwards [hC_W, ha.eventually_ge_atTop 16, hlog_tend.eventually_ge_atTop L_req,
    hloglog_tend.eventually_ge_atTop 1] with k hWk ha16 hL_ge hLL1
  set t : ℕ := a k
  set L : ℝ := Real.log (t : ℝ)
  set LL : ℝ := Real.log L
  set W : ℕ := omegaNat t
  have hL16 : 16 ≤ L := le_trans (le_max_left _ _) hL_ge
  have hL_pos : 0 < L := by linarith
  have hLL_pos : 0 < LL := by linarith
  have hsqLL_pos : 0 < Real.sqrt LL := Real.sqrt_pos.mpr hLL_pos
  have hsqLL1 : 1 ≤ Real.sqrt LL := by
    have := Real.sqrt_le_sqrt hLL1
    rwa [Real.sqrt_one] at this
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hLL_pos.le] at hWk
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hsqLL_pos.le]
  have hW_le_BLL : (W : ℝ) ≤ B * LL :=
    hWk.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C_W) hLL_pos.le)
  set u : ℝ := L ^ ((1 : ℝ) / 4)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hL_pos _
  have hu_ge : 512 * B ^ 2 ≤ u := by
    have h1 : (512 * B ^ 2) ^ (4 : ℕ) ≤ L := le_trans (le_max_right _ _) hL_ge
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    exact h2
  have hu4 : u ^ 4 = L := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]
    norm_num
  have hLL_le_4u : LL ≤ 4 * u := by
    have h := Real.log_le_rpow_div hL_pos.le (by norm_num : (0 : ℝ) < 1 / 4)
    linarith
  have hMahler_hyp : 10 * (W : ℝ) * LL ≤ L := by
    have h1 : 10 * (W : ℝ) * LL ≤ 10 * B * LL ^ 2 := by nlinarith only [hW_le_BLL, hLL_pos]
    have h2 : LL ^ 2 ≤ 16 * u ^ 2 := by nlinarith only [hLL_le_4u, hLL_pos, hu_pos]
    have h2' : 10 * B * LL ^ 2 ≤ 160 * B * u ^ 2 := by nlinarith only [h2, hB_pos]
    have hu1 : 1 ≤ u := by nlinarith only [hu_ge, hB1]
    have h3 : 160 * B ≤ u ^ 2 := by nlinarith only [hu_ge, hB1, hu1]
    have h4 : 160 * B * u ^ 2 ≤ u ^ 4 := by nlinarith only [h3, hu_pos]
    linarith only [h1, h2', h4, hu4]
  have hMahler : ∀ p ∈ leftHalfSet t, 4 * p.2 ≤ 5 * W := fun p hp =>
    snd_le_five_fourths_omega_of_choose_eq ha16 hL16 hMahler_hyp hp
  by_cases hW16 : W < 16
  · have hbound : ∀ p ∈ leftHalfSet t, p.2 ≤ 18 := fun p hp => by
      have := hMahler p hp; omega
    have hcard := ncard_le_of_subset_leftHalfSet_of_snd_le (by omega : 2 ≤ t) Set.Subset.rfl hbound
    have hN := (multiplicity_le_two_mul_leftHalf t (by omega : 2 ≤ t)).trans (by omega : 2 * _ ≤ 36)
    have hNR : (N t : ℝ) ≤ 36 := by exact_mod_cast hN
    have hsqB1 : 1 ≤ Real.sqrt B := by
      have := Real.sqrt_le_sqrt hB1
      rwa [Real.sqrt_one] at this
    nlinarith only [hNR, hsqB1, hsqLL1]
  · have hW_ge16 : 16 ≤ W := by omega
    have hWR_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (show 0 < W by omega)
    have hW_le_4Bu : (W : ℝ) ≤ 4 * B * u := by
      have h1 : B * LL ≤ B * (4 * u) := mul_le_mul_of_nonneg_left hLL_le_4u hB_pos.le
      linarith only [hW_le_BLL, h1]
    have hW2_le : 4 * (W : ℝ) ^ 2 ≤ 64 * B ^ 2 * u ^ 2 := by
      have hsq : (W : ℝ) ^ 2 ≤ (4 * B * u) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hW_le_4Bu 2
      have heq : (4 * B * u) ^ 2 = 16 * B ^ 2 * u ^ 2 := by ring
      linarith only [hsq, heq]
    have hsqW_ge4 : 4 ≤ Real.sqrt (W : ℝ) := by
      have h1 : (4 : ℝ) ^ 2 ≤ (W : ℝ) := by exact_mod_cast (show 16 ≤ W by omega)
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by norm_num)] at h2
    set m_cut : ℕ := Nat.ceil (8 * Real.sqrt (W : ℝ))
    let S_lo : Set (ℕ × ℕ) := {p ∈ leftHalfSet t | p.2 ≤ m_cut}
    let S_hi : Set (ℕ × ℕ) := {p ∈ leftHalfSet t | m_cut < p.2}
    have hsub_union : leftHalfSet t ⊆ S_lo ∪ S_hi := fun p hp => by
      rcases le_or_gt p.2 m_cut with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    have hfin_lo : S_lo.Finite := (leftHalfSet_finite (by omega)).subset (fun _ hp => hp.1)
    have hfin_hi : S_hi.Finite := (leftHalfSet_finite (by omega)).subset (fun _ hp => hp.1)
    have hcard_split : (leftHalfSet t).ncard ≤ S_lo.ncard + S_hi.ncard :=
      (Set.ncard_le_ncard hsub_union (hfin_lo.union hfin_hi)).trans (Set.ncard_union_le _ _)
    have hlo_le : (S_lo.ncard : ℝ) ≤ 8 * Real.sqrt (W : ℝ) + 1 := by
      have hnat : S_lo.ncard ≤ m_cut :=
        ncard_le_of_subset_leftHalfSet_of_snd_le (by omega : 2 ≤ t) (fun _ hp => hp.1)
          (fun _ hp => hp.2)
      have hceil : (m_cut : ℝ) < 8 * Real.sqrt (W : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      exact (by exact_mod_cast hnat : (S_lo.ncard : ℝ) ≤ (m_cut : ℝ)).trans hceil.le
    set r : ℕ := S_hi.ncard
    have hr_le_bound : (r : ℝ) ≤ 3 + 2 * Real.sqrt (W : ℝ) := by
      by_cases hr4 : r < 4
      · have : (r : ℝ) ≤ 3 := by exact_mod_cast (show r ≤ 3 by omega)
        linarith only [this, Real.sqrt_nonneg (W : ℝ)]
      · have hr_ge4 : 4 ≤ r := by omega
        obtain ⟨ns, ms, hms_mono, hmem⟩ :=
          exists_ordered_solutions_of_subset_leftHalf (by omega : 2 ≤ t)
            (show S_hi ⊆ leftHalfSet t from fun _ hp => hp.1)
        have hms_gt_cut : ∀ i : Fin r, 8 * Real.sqrt (W : ℝ) < (ms i : ℝ) := fun i => by
          have h1 : m_cut < ms i := (hmem i).2
          have h2 : 8 * Real.sqrt (W : ℝ) ≤ (m_cut : ℝ) := Nat.le_ceil _
          exact lt_of_le_of_lt h2 (by exact_mod_cast h1)
        have hms_ge2 : ∀ i : Fin r, 2 ≤ ms i := fun i => by
          have h1 := hms_gt_cut i
          have h2 : (2 : ℝ) < (ms i : ℝ) := by linarith only [h1, hsqW_ge4]
          exact_mod_cast h2.le
        have h2m : ∀ i : Fin r, 2 * ms i ≤ ns i := fun i => (hmem i).1.2
        have hch : ∀ i : Fin r, (ns i).choose (ms i) = t := fun i => (hmem i).1.1
        have hms_le_2W : ∀ i : Fin r, ms i ≤ 2 * W := fun i => by
          have := hMahler _ (hmem i).1; omega
        let m_r := ms ⟨r - 1, by omega⟩
        let n_1 := ns ⟨0, by omega⟩
        have hmr_ge2 : 2 ≤ m_r := hms_ge2 ⟨r - 1, by omega⟩
        have hr_le_mr : r ≤ m_r :=
          card_le_last_col (by omega : 2 ≤ t) (fun _ hp => hp.1) ns ms hms_mono hmem (by omega)
        have hmr_le_2W : m_r ≤ 2 * W := hms_le_2W ⟨r - 1, by omega⟩
        have hrm_le : ((r * m_r : ℕ) : ℝ) ≤ 64 * B ^ 2 * u ^ 2 := by
          have h1 : r * m_r ≤ 4 * W ^ 2 := by
            have hr2W : r ≤ 2 * W := le_trans hr_le_mr hmr_le_2W
            have hmul := Nat.mul_le_mul hr2W hmr_le_2W
            calc r * m_r ≤ (2 * W) * (2 * W) := hmul
              _ = 4 * W ^ 2 := by ring
          have h1R : ((r * m_r : ℕ) : ℝ) ≤ 4 * (W : ℝ) ^ 2 := by exact_mod_cast h1
          exact h1R.trans hW2_le
        have hrm_pos_nat : 0 < r * m_r := Nat.mul_pos (by omega) (by omega)
        have hlog_rm_le : Real.log ((r * m_r : ℕ) : ℝ) ≤ 64 * B ^ 2 + 2 * u := by
          have hrm_pos : (0 : ℝ) < ((r * m_r : ℕ) : ℝ) := Nat.cast_pos.mpr hrm_pos_nat
          have h1 := Real.log_le_log hrm_pos hrm_le
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat] at h1
          have hlog1 : Real.log (64 * B ^ 2) ≤ 64 * B ^ 2 :=
            (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
          have hlog2 : Real.log u ≤ u :=
            (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
          linarith only [h1, hlog1, hlog2]
        set η : ℝ := L / (4 * (W : ℝ) ^ 2) - 3
        have hL_4W2_ge : 8 * u ≤ L / (4 * (W : ℝ) ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          calc 8 * u * (4 * (W : ℝ) ^ 2)
              ≤ 8 * u * (64 * B ^ 2 * u ^ 2) :=
                mul_le_mul_of_nonneg_left hW2_le (by positivity)
            _ = (512 * B ^ 2) * u ^ 3 := by ring
            _ ≤ u * u ^ 3 := mul_le_mul_of_nonneg_right hu_ge (by positivity)
            _ = u ^ 4 := by ring
            _ = L := hu4
        have hlog_rm_le_η : Real.log ((r * m_r : ℕ) : ℝ) ≤ η := by
          dsimp only [η]
          have hB2_ge1 : 1 ≤ B ^ 2 := by nlinarith only [hB1]
          linarith only [hlog_rm_le, hL_4W2_ge, hu_ge, hB2_ge1]
        have hrm_gt1 : (1 : ℝ) < ((r * m_r : ℕ) : ℝ) := by
          have hge2 : 1 < r * m_r := by
            have := Nat.mul_le_mul hr_ge4 hmr_ge2
            omega
          exact_mod_cast hge2
        have hη_pos : 0 < η := lt_of_lt_of_le (Real.log_pos hrm_gt1) hlog_rm_le_η
        have hsep_log : ∀ (i : ℕ) (hi : i + 1 < r),
            η ≤ Real.log ((ns ⟨i, by omega⟩ : ℝ) / (ns ⟨i + 1, hi⟩ : ℝ)) := by
          intro i hi
          let i1 : Fin r := ⟨i, by omega⟩
          let i2 : Fin r := ⟨i + 1, hi⟩
          have hlt_m : ms i1 < ms i2 := hms_mono (show i1 < i2 by change i < i + 1; omega)
          have hconsec := (consecutive_solution_log_ratio_ge (hms_ge2 i1) hlt_m
            (h2m i1) (h2m i2) (hch i1) (hch i2)).2
          have hm1_pos : (0 : ℝ) < (ms i1 : ℝ) := by
            have := hms_ge2 i1; exact_mod_cast (show 0 < ms i1 by omega)
          have hm2_pos : (0 : ℝ) < (ms i2 : ℝ) := by
            have := hms_ge2 i2; exact_mod_cast (show 0 < ms i2 by omega)
          have hprod_le : (ms i1 : ℝ) * (ms i2 : ℝ) ≤ 4 * (W : ℝ) ^ 2 := by
            have h1 : (ms i1 : ℝ) ≤ 2 * (W : ℝ) := by exact_mod_cast hms_le_2W i1
            have h2 : (ms i2 : ℝ) ≤ 2 * (W : ℝ) := by exact_mod_cast hms_le_2W i2
            have hmul := mul_le_mul h1 h2 hm2_pos.le (by positivity)
            linarith only [hmul]
          have hterm1 : L / (4 * (W : ℝ) ^ 2) ≤ L / ((ms i1 : ℝ) * (ms i2 : ℝ)) :=
            div_le_div_of_nonneg_left hL_pos.le (mul_pos hm1_pos hm2_pos) hprod_le
          have hterm2 : 1 / (ms i1 : ℝ) ≤ 1 := by
            rw [div_le_one hm1_pos]
            have := hms_ge2 i1
            exact_mod_cast (show 1 ≤ ms i1 by omega)
          have hterm3 : 2 * Real.exp (1 - L / (ms i2 : ℝ)) ≤ 2 := by
            have hLm2 : 1 ≤ L / (ms i2 : ℝ) := by
              rw [le_div_iff₀ hm2_pos]
              have h1 : (ms i2 : ℝ) ≤ 2 * (W : ℝ) := by exact_mod_cast hms_le_2W i2
              have h2 : (ms i2 : ℝ) ≤ 8 * B * u := by linarith only [h1, hW_le_4Bu]
              have hu1 : 1 ≤ u := by nlinarith only [hu_ge, hB1]
              have h3 : 8 * B * u ≤ u ^ 4 := by
                have hB_le : 8 * B ≤ u := by nlinarith only [hu_ge, hB1]
                have hu2 : u ^ 2 ≤ u ^ 4 := by
                  have hq : u ^ 4 = u ^ 2 * u ^ 2 := by ring
                  have hu21 : 1 ≤ u ^ 2 := by nlinarith only [hu1]
                  nlinarith only [hu21, hq]
                nlinarith only [hB_le, hu_pos, hu2]
              linarith only [h2, h3, hu4]
            have hexp1 : Real.exp (1 - L / (ms i2 : ℝ)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by linarith only [hLm2])
            linarith only [hexp1]
          dsimp only [η]
          linarith only [hconsec, hterm1, hterm2, hterm3]
        set Y : ℝ := Real.exp (L / (4 * (W : ℝ)))
        have hY_pos : 0 < Y := Real.exp_pos _
        have hsr_mr_pos : 0 < Real.sqrt (r : ℝ) * (m_r : ℝ) := by
          have : 0 < r := by omega
          have : 0 < m_r := by omega
          positivity
        have hsr_mr_le_rm : Real.sqrt (r : ℝ) * (m_r : ℝ) ≤ ((r * m_r : ℕ) : ℝ) := by
          have hsq : Real.sqrt (r : ℝ) ≤ (r : ℝ) := by
            have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
            calc Real.sqrt (r : ℝ) ≤ Real.sqrt ((r : ℝ) ^ 2) :=
                  Real.sqrt_le_sqrt (by nlinarith only [hr1])
              _ = (r : ℝ) := Real.sqrt_sq (by linarith only [hr1])
          push_cast
          exact mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _)
        have hlog_sr_mr : Real.log (Real.sqrt (r : ℝ) * (m_r : ℝ)) ≤ L / (8 * (W : ℝ)) := by
          have h1 : Real.log (Real.sqrt (r : ℝ) * (m_r : ℝ)) ≤
              Real.log ((r * m_r : ℕ) : ℝ) := Real.log_le_log hsr_mr_pos hsr_mr_le_rm
          have hL_8W : 16 * u ≤ L / (8 * (W : ℝ)) := by
            rw [le_div_iff₀ (by positivity)]
            have hprod : 16 * u * (8 * (W : ℝ)) ≤ 512 * B * u ^ 2 := by
              have hmul := mul_le_mul_of_nonneg_left hW_le_4Bu (by positivity : 0 ≤ 128 * u)
              linarith only [hmul]
            have hB_le : 512 * B ≤ u := by nlinarith only [hu_ge, hB1]
            have hu1 : 1 ≤ u := by nlinarith only [hu_ge, hB1]
            have hstep : 512 * B * u ^ 2 ≤ u ^ 4 := by
              have h3 : 512 * B * u ^ 2 ≤ u * u ^ 2 :=
                mul_le_mul_of_nonneg_right hB_le (sq_nonneg u)
              have hu34 : u * u ^ 2 ≤ u ^ 4 := by
                have hu12 : u ≤ u ^ 2 := by nlinarith only [hu1]
                have hq : u ^ 4 = u ^ 2 * u ^ 2 := by ring
                exact (mul_le_mul_of_nonneg_right hu12 (sq_nonneg u)).trans_eq hq.symm
              linarith only [h3, hu34]
            linarith only [hprod, hstep, hu4]
          have hB2_ge1 : 1 ≤ B ^ 2 := by nlinarith only [hB1]
          linarith only [h1, hlog_rm_le, hL_8W, hu_ge, hB2_ge1]
        have hlog_Y_denom :
            L / (8 * (W : ℝ)) ≤ Real.log (Y / (Real.sqrt (r : ℝ) * (m_r : ℝ))) := by
          rw [Real.log_div hY_pos.ne' hsr_mr_pos.ne', Real.log_exp]
          have hhalf : L / (4 * (W : ℝ)) = L / (8 * (W : ℝ)) + L / (8 * (W : ℝ)) := by ring
          linarith only [hlog_sr_mr, hhalf]
        have hY_gt : Real.sqrt (r : ℝ) * (m_r : ℝ) < Y := by
          have hpos_log : 0 < Real.log (Y / (Real.sqrt (r : ℝ) * (m_r : ℝ))) :=
            lt_of_lt_of_le (by positivity) hlog_Y_denom
          have hgt1 : 1 < Y / (Real.sqrt (r : ℝ) * (m_r : ℝ)) :=
            (Real.log_pos_iff (div_pos hY_pos hsr_mr_pos).le).mp hpos_log
          exact (one_lt_div hsr_mr_pos).mp hgt1
        have hD := allPrimePows_bulk_smoothness_dichotomy (by omega : 2 ≤ r) ns ms hms_mono
          hms_ge2 h2m hch hη_pos hsep_log hY_gt
        have hnotE1 : ¬ (allRoughPart Y t ≤ 2 * r * m_r * n_1) := by
          intro hE1
          have hY1 : 1 ≤ Y := Real.one_le_exp (by positivity)
          have hlogR : (3 / 4 : ℝ) * L ≤ Real.log (allRoughPart Y t : ℝ) := by
            have h := log_allRoughPart_ge (by omega : 1 ≤ t) hY1
            rw [Real.log_exp] at h
            have hcancel : (W : ℝ) * (L / (4 * (W : ℝ))) = L / 4 := by
              field_simp [hWR_pos.ne']
            linarith only [h, hcancel]
          let m_1 := ms ⟨0, by omega⟩
          have hm1_ge2 : 2 ≤ m_1 := hms_ge2 ⟨0, by omega⟩
          have hm1_pos : (0 : ℝ) < (m_1 : ℝ) := by exact_mod_cast (show 0 < m_1 by omega)
          have hn1_pos : (0 : ℝ) < (n_1 : ℝ) := by
            have := h2m ⟨0, by omega⟩
            exact_mod_cast (show 0 < n_1 by omega)
          have hlog_n1m1 : Real.log ((n_1 : ℝ) / (m_1 : ℝ)) ≤ L / 32 := by
            have hpow : ((n_1 : ℝ) / (m_1 : ℝ)) ^ m_1 ≤ (t : ℝ) := by
              have hch0 : n_1.choose m_1 = t := hch ⟨0, by omega⟩
              have h2m0 : 2 * m_1 ≤ n_1 := h2m ⟨0, by omega⟩
              rw [← hch0]
              exact div_pow_le_choose (by omega)
            have hlog1 := Real.log_le_log (pow_pos (div_pos hn1_pos hm1_pos) m_1) hpow
            rw [Real.log_pow] at hlog1
            have hlog2 : Real.log ((n_1 : ℝ) / (m_1 : ℝ)) ≤ L / (m_1 : ℝ) :=
              (le_div_iff₀' hm1_pos).mpr hlog1
            have hm1_ge32 : 32 ≤ (m_1 : ℝ) := by
              have hgt := hms_gt_cut ⟨0, by omega⟩
              linarith only [hgt, hsqW_ge4]
            exact hlog2.trans (div_le_div_of_nonneg_left hL_pos.le (by norm_num) hm1_ge32)
          have h2rm_le : ((2 * r * m_r * m_1 : ℕ) : ℝ) ≤ 1024 * B ^ 3 * u ^ 3 := by
            have hm1_le : m_1 ≤ 2 * W := hms_le_2W ⟨0, by omega⟩
            have hr2W : r ≤ 2 * W := le_trans hr_le_mr hmr_le_2W
            have hnat : 2 * r * m_r * m_1 ≤ 16 * W ^ 3 := by
              have h1 := Nat.mul_le_mul (Nat.mul_le_mul hr2W hmr_le_2W) hm1_le
              calc 2 * r * m_r * m_1 = 2 * (r * m_r * m_1) := by ring
                _ ≤ 2 * (2 * W * (2 * W) * (2 * W)) := Nat.mul_le_mul_left 2 h1
                _ = 16 * W ^ 3 := by ring
            have hcast : ((2 * r * m_r * m_1 : ℕ) : ℝ) ≤ 16 * (W : ℝ) ^ 3 := by exact_mod_cast hnat
            have hW3 : (W : ℝ) ^ 3 ≤ (4 * B * u) ^ 3 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hW_le_4Bu 3
            have heq : (4 * B * u) ^ 3 = 64 * B ^ 3 * u ^ 3 := by ring
            linarith only [hcast, hW3, heq]
          have h2rm_pos : (0 : ℝ) < ((2 * r * m_r * m_1 : ℕ) : ℝ) :=
            Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
              (by omega)) (by omega))
          have hlog_2rm : Real.log ((2 * r * m_r * m_1 : ℕ) : ℝ) ≤ L / 4 := by
            have h1 := Real.log_le_log h2rm_pos h2rm_le
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat] at h1
            have hlog1 : Real.log (1024 * B ^ 3) ≤ 1024 * B ^ 3 :=
              (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
            have hlog2 : Real.log u ≤ u :=
              (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
            have hu2 : 4096 * B ^ 3 + 12 ≤ u ^ 2 := by
              have hB34 : B ^ 3 ≤ B ^ 4 := pow_le_pow_right₀ hB1 (by decide : 3 ≤ 4)
              have hu2_ge : (512 * B ^ 2) ^ 2 ≤ u ^ 2 :=
                pow_le_pow_left₀ (by positivity) hu_ge 2
              have hB4_ge1 : 1 ≤ B ^ 4 := one_le_pow₀ hB1
              have hpow_eq : (512 * B ^ 2) ^ 2 = 262144 * B ^ 4 := by ring
              linarith only [hB34, hu2_ge, hB4_ge1, hpow_eq]
            have hstep : 4 * (1024 * B ^ 3 + 3 * u) ≤ u ^ 4 := by
              have hu1 : 1 ≤ u := by nlinarith only [hu_ge, hB1]
              have h3u : 4 * (1024 * B ^ 3 + 3 * u) ≤ (4096 * B ^ 3 + 12) * u := by
                have hB3_nn : 0 ≤ B ^ 3 := by positivity
                nlinarith only [hu1, hB3_nn]
              have hmul : (4096 * B ^ 3 + 12) * u ≤ u ^ 2 * u ^ 2 := by
                have hu_sq : u ≤ u ^ 2 := by nlinarith only [hu1]
                exact mul_le_mul hu2 hu_sq hu_pos.le (sq_nonneg u)
              have hu4_eq : u ^ 2 * u ^ 2 = u ^ 4 := by ring
              linarith only [h3u, hmul, hu4_eq]
            linarith only [h1, hlog1, hlog2, hstep, hu4]
          have hprod_eq :
              ((2 * r * m_r * n_1 : ℕ) : ℝ) =
                ((2 * r * m_r * m_1 : ℕ) : ℝ) * ((n_1 : ℝ) / (m_1 : ℝ)) := by
            push_cast
            field_simp [hm1_pos.ne']
          have hlog_rhs : Real.log ((2 * r * m_r * n_1 : ℕ) : ℝ) ≤ L / 4 + L / 32 := by
            rw [hprod_eq, Real.log_mul h2rm_pos.ne' (div_pos hn1_pos hm1_pos).ne']
            linarith only [hlog_2rm, hlog_n1m1]
          have hlog_E1 : Real.log (allRoughPart Y t : ℝ) ≤
              Real.log ((2 * r * m_r * n_1 : ℕ) : ℝ) :=
            Real.log_le_log (Nat.cast_pos.mpr (allRoughPart_pos Y t)) (by exact_mod_cast hE1)
          linarith only [hlogR, hlog_rhs, hlog_E1, hL_pos]
        have hE2 := hD.resolve_left hnotE1
        have hg_eq1 : Nat.ceil (Real.log ((r * m_r : ℕ) : ℝ) / η) = 1 := by
          have hpos : 0 < Real.log ((r * m_r : ℕ) : ℝ) / η :=
            div_pos (Real.log_pos hrm_gt1) hη_pos
          have hle1 : Real.log ((r * m_r : ℕ) : ℝ) / η ≤ 1 :=
            (div_le_one hη_pos).mpr hlog_rm_le_η
          have hge1 : 1 ≤ Nat.ceil (Real.log ((r * m_r : ℕ) : ℝ) / η) := Nat.ceil_pos.mpr hpos
          have hle1' : Nat.ceil (Real.log ((r * m_r : ℕ) : ℝ) / η) ≤ 1 :=
            Nat.ceil_le.mpr (by simpa using hle1)
          omega
        rw [hg_eq1, Nat.cast_one, one_mul] at hE2
        have hlog_n1_le : Real.log ((n_1 : ℝ) / ((m_r - 1 : ℕ) : ℝ)) ≤
            L / (8 * Real.sqrt (W : ℝ)) := by
          let m_1 := ms ⟨0, by omega⟩
          have hm1_lt_mr : m_1 < m_r :=
            hms_mono (show (⟨0, by omega⟩ : Fin r) < ⟨r - 1, by omega⟩ by change 0 < r - 1; omega)
          have hm1_le : (m_1 : ℝ) ≤ ((m_r - 1 : ℕ) : ℝ) := by
            exact_mod_cast (show m_1 ≤ m_r - 1 by omega)
          have hm1_pos : (0 : ℝ) < (m_1 : ℝ) := by
            have := hms_ge2 ⟨0, by omega⟩; exact_mod_cast (show 0 < m_1 by omega)
          have hn1_pos : (0 : ℝ) < (n_1 : ℝ) := by
            have := hms_ge2 ⟨0, by omega⟩; have := h2m ⟨0, by omega⟩
            exact_mod_cast (show 0 < n_1 by omega)
          have hdiv_le : (n_1 : ℝ) / ((m_r - 1 : ℕ) : ℝ) ≤ (n_1 : ℝ) / (m_1 : ℝ) :=
            div_le_div_of_nonneg_left hn1_pos.le hm1_pos hm1_le
          have hpow : ((n_1 : ℝ) / (m_1 : ℝ)) ^ m_1 ≤ (t : ℝ) := by
            have hch0 : n_1.choose m_1 = t := hch ⟨0, by omega⟩
            have h2m0 : 2 * m_1 ≤ n_1 := h2m ⟨0, by omega⟩
            rw [← hch0]
            exact div_pow_le_choose (by omega)
          have hlog1 := Real.log_le_log (pow_pos (div_pos hn1_pos hm1_pos) m_1) hpow
          rw [Real.log_pow] at hlog1
          have hlog2 : Real.log ((n_1 : ℝ) / (m_1 : ℝ)) ≤ L / (m_1 : ℝ) :=
            (le_div_iff₀' hm1_pos).mpr hlog1
          have hlog0 :
              Real.log ((n_1 : ℝ) / ((m_r - 1 : ℕ) : ℝ)) ≤ Real.log ((n_1 : ℝ) / (m_1 : ℝ)) :=
            Real.log_le_log (div_pos hn1_pos (lt_of_lt_of_le hm1_pos hm1_le)) hdiv_le
          exact hlog0.trans (hlog2.trans
            (div_le_div_of_nonneg_left hL_pos.le (by positivity) (hms_gt_cut ⟨0, by omega⟩).le))
        have hfrac_le :
            2 * Real.log ((n_1 : ℝ) / ((m_r - 1 : ℕ) : ℝ)) /
                Real.log (Y / (Real.sqrt (r : ℝ) * (m_r : ℝ))) ≤
              2 * Real.sqrt (W : ℝ) := by
          have hden_pos : 0 < L / (8 * (W : ℝ)) := by positivity
          have hratio : (2 * (L / (8 * Real.sqrt (W : ℝ)))) / (L / (8 * (W : ℝ))) =
              2 * Real.sqrt (W : ℝ) := by
            have hsq : Real.sqrt (W : ℝ) * Real.sqrt (W : ℝ) = (W : ℝ) :=
              Real.mul_self_sqrt (Nat.cast_nonneg _)
            have hsq_ne : Real.sqrt (W : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hWR_pos).ne'
            field_simp [hL_pos.ne', hWR_pos.ne', hsq_ne]
            linarith only [hsq]
          by_cases hnn : 0 ≤ Real.log ((n_1 : ℝ) / ((m_r - 1 : ℕ) : ℝ))
          · calc 2 * Real.log ((n_1 : ℝ) / ((m_r - 1 : ℕ) : ℝ)) /
                  Real.log (Y / (Real.sqrt (r : ℝ) * (m_r : ℝ)))
                ≤ (2 * (L / (8 * Real.sqrt (W : ℝ)))) / (L / (8 * (W : ℝ))) :=
                  div_le_div₀ (by positivity) (by linarith only [hlog_n1_le]) hden_pos hlog_Y_denom
              _ = 2 * Real.sqrt (W : ℝ) := hratio
          · have hneg :
                2 * Real.log ((n_1 : ℝ) / ((m_r - 1 : ℕ) : ℝ)) /
                  Real.log (Y / (Real.sqrt (r : ℝ) * (m_r : ℝ))) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith only [hnn])
                (hden_pos.le.trans hlog_Y_denom)
            exact hneg.trans (by positivity)
        have hmax_le :
            max 3 (1 + 2 * Real.log ((n_1 : ℝ) / ((m_r - 1 : ℕ) : ℝ)) /
              Real.log (Y / (Real.sqrt (r : ℝ) * (m_r : ℝ)))) ≤ 3 + 2 * Real.sqrt (W : ℝ) :=
          max_le (by linarith only [Real.sqrt_nonneg (W : ℝ)]) (by linarith only [hfrac_le])
        exact hE2.trans hmax_le
    have hN_le : N t ≤ 2 * (leftHalfSet t).ncard := multiplicity_le_two_mul_leftHalf t (by omega)
    have hNR : (N t : ℝ) ≤ 2 * ((S_lo.ncard : ℝ) + (r : ℝ)) := by
      have h1 : N t ≤ 2 * (S_lo.ncard + r) := hN_le.trans (Nat.mul_le_mul_left 2 hcard_split)
      have h2 : (N t : ℝ) ≤ ((2 * (S_lo.ncard + r) : ℕ) : ℝ) := Nat.cast_le.mpr h1
      push_cast at h2
      exact h2
    have hsqW_le : Real.sqrt (W : ℝ) ≤ Real.sqrt B * Real.sqrt LL := by
      calc Real.sqrt (W : ℝ) ≤ Real.sqrt (B * LL) := Real.sqrt_le_sqrt hW_le_BLL
        _ = Real.sqrt B * Real.sqrt LL := Real.sqrt_mul hB_pos.le LL
    linarith only [hNR, hlo_le, hr_le_bound, hsqW_ge4, hsqW_le]

/-! ## Section 5: Theorem 3 — Rough-Tail, Sub-Primorial `ω(t)`, and Sub-Exponential `rad(t)` -/

private lemma mesoCount_isLittleO_sqrt_log_of_allRoughPart {a : ℕ → ℕ}
    (ha : Tendsto a atTop atTop)
    (hR : ∀ A : ℝ, 2 ≤ A →
      (fun k => Real.sqrt (Real.log (a k : ℝ))) =o[atTop]
        (fun k => Real.log (allRoughPart (Real.log (a k : ℝ) ^ A) (a k) : ℝ)))
    {c C : ℝ} (hc : 0 < c) (hcC : c < C) :
    (fun k => ((mesoWindowSet c C (a k)).ncard : ℝ)) =o[atTop]
      (fun k => Real.sqrt (Real.log (a k : ℝ))) := by
  classical
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hC : 0 < C := lt_trans hc hcC
  set A : ℝ := max 2 (1 + 12 * C ^ 2 / (c * ε))
  have hA_ge2 : 2 ≤ A := le_max_left _ _
  have hA_sub : 12 * C ^ 2 / (c * ε) ≤ A - 1 := by
    have := le_max_right 2 (1 + 12 * C ^ 2 / (c * ε))
    linarith
  have hRA := (Asymptotics.isLittleO_iff.mp (hR A hA_ge2)) (by positivity : (0 : ℝ) < c / 4)
  set M_C : ℝ := max 1 C
  have hMC_ge1 : 1 ≤ M_C := le_max_left _ _
  have hC_le_MC : C ≤ M_C := le_max_right _ _
  set L_req : ℝ :=
    max (max 16 ((2 / c) ^ 2))
      (max (max ((4 * C ^ 2 / c) ^ 2) ((max C (8 * C ^ 3)) ^ 2))
        (max (max ((1 / ε) ^ 2) ((72 * C ^ 2 / ε) ^ 4))
          (max (Real.exp (max (max 1 (2 / C ^ 2)) (8 * Real.log (M_C ^ 2))))
            ((max 1 (c * (2 * M_C ^ 3 + 6))) ^ 4))))
  have hlog_tend : Tendsto (fun k => Real.log (a k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ha)
  filter_upwards [hRA, ha.eventually_ge_atTop 16,
    hlog_tend.eventually_ge_atTop L_req] with k hRk ha16 hL_ge
  set t : ℕ := a k
  set L : ℝ := Real.log (t : ℝ)
  have hL_ge16 : 16 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL_ge
  have hL_pos : 0 < L := by linarith
  have hsqL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hR_ge1 : (1 : ℝ) ≤ (allRoughPart (L ^ A) t : ℝ) := by
    exact_mod_cast allRoughPart_pos (L ^ A) t
  have hlogR_nn : 0 ≤ Real.log (allRoughPart (L ^ A) t : ℝ) := Real.log_nonneg hR_ge1
  rw [Real.norm_of_nonneg hsqL_pos.le, Real.norm_of_nonneg hlogR_nn] at hRk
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
      exists_ordered_solutions_of_subset_leftHalf (by omega : 2 ≤ t) hsub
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
    have hr_le_mr : r ≤ m_r :=
      card_le_last_col (by omega : 2 ≤ t) hsub ns ms hms_mono hmem (by omega)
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
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))) hL_ge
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
    have hD := allPrimePows_bulk_smoothness_dichotomy hr ns ms hms_mono hms_ge2 h2m hch hη_pos
      hsep_log hsr_lt_Y
    have hnotE1 : ¬ (allRoughPart (L ^ A) t ≤ 2 * r * m_r * n_1) := by
      intro hE1
      let m_1 := ms ⟨0, by omega⟩
      have hm1_pos : (0 : ℝ) < (m_1 : ℝ) := by
        have := hms_ge2 ⟨0, by omega⟩; exact_mod_cast (show 0 < m_1 by omega)
      have hn1_pos : (0 : ℝ) < (n_1 : ℝ) := by
        have := hms_ge2 ⟨0, by omega⟩; have := h2m ⟨0, by omega⟩
        exact_mod_cast (show 0 < n_1 by omega)
      have hlog_n1m1 : Real.log ((n_1 : ℝ) / (m_1 : ℝ)) ≤ Real.sqrt L / c := by
        have hpow : ((n_1 : ℝ) / (m_1 : ℝ)) ^ m_1 ≤ (t : ℝ) := by
          have hch0 : n_1.choose m_1 = t := hch ⟨0, by omega⟩
          have h2m0 : 2 * m_1 ≤ n_1 := h2m ⟨0, by omega⟩
          rw [← hch0]
          exact div_pow_le_choose (by omega)
        have hlog1 := Real.log_le_log (pow_pos (div_pos hn1_pos hm1_pos) m_1) hpow
        rw [Real.log_pow] at hlog1
        have hlog2 : Real.log ((n_1 : ℝ) / (m_1 : ℝ)) ≤ L / (m_1 : ℝ) :=
          (le_div_iff₀' hm1_pos).mpr hlog1
        have hm1_ge : c * Real.sqrt L ≤ (m_1 : ℝ) := (hmem ⟨0, by omega⟩).2.1
        calc Real.log ((n_1 : ℝ) / (m_1 : ℝ))
            ≤ L / (m_1 : ℝ) := hlog2
          _ ≤ L / (c * Real.sqrt L) := div_le_div_of_nonneg_left hL_pos.le (by positivity) hm1_ge
          _ = Real.sqrt L / c := by
              rw [div_eq_div_iff (by positivity) hc.ne']
              calc L * c = c * (Real.sqrt L * Real.sqrt L) := by
                    rw [Real.mul_self_sqrt hL_pos.le, mul_comm]
                _ = Real.sqrt L * (c * Real.sqrt L) := by ring
      have h2rm_pos : (0 : ℝ) < ((2 * r * m_r * m_1 : ℕ) : ℝ) := by
        have hm1_2 : 2 ≤ m_1 := hms_ge2 ⟨0, by omega⟩
        have hmr_2 : 2 ≤ m_r := hms_ge2 ⟨r - 1, by omega⟩
        exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
          (by omega)) (by omega))
      have h2rm_le : ((2 * r * m_r * m_1 : ℕ) : ℝ) ≤ 2 * M_C ^ 3 * L ^ ((3 : ℝ) / 2) := by
        have hrR : (r : ℝ) ≤ M_C * Real.sqrt L :=
          ((by exact_mod_cast hr_le_mr : (r : ℝ) ≤ (m_r : ℝ)).trans hm_r_le).trans
            (mul_le_mul_of_nonneg_right hC_le_MC hsqL_pos.le)
        have hmrR : (m_r : ℝ) ≤ M_C * Real.sqrt L :=
          hm_r_le.trans (mul_le_mul_of_nonneg_right hC_le_MC hsqL_pos.le)
        have hm1R : (m_1 : ℝ) ≤ M_C * Real.sqrt L :=
          ((hmem ⟨0, by omega⟩).2.2).trans (mul_le_mul_of_nonneg_right hC_le_MC hsqL_pos.le)
        have hsq3 : Real.sqrt L * Real.sqrt L * Real.sqrt L = L ^ ((3 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
          congr 1; norm_num
        push_cast
        calc 2 * (r : ℝ) * (m_r : ℝ) * (m_1 : ℝ)
            ≤ 2 * (M_C * Real.sqrt L) * (M_C * Real.sqrt L) * (M_C * Real.sqrt L) := by
              have h12 : (r : ℝ) * (m_r : ℝ) ≤ (M_C * Real.sqrt L) * (M_C * Real.sqrt L) :=
                mul_le_mul hrR hmrR (Nat.cast_nonneg _) (by positivity)
              have h123 := mul_le_mul h12 hm1R (Nat.cast_nonneg _) (by positivity)
              linarith only [h123]
          _ = 2 * M_C ^ 3 * (Real.sqrt L * Real.sqrt L * Real.sqrt L) := by ring
          _ = 2 * M_C ^ 3 * L ^ ((3 : ℝ) / 2) := by rw [hsq3]
      have hlog_2rm : Real.log ((2 * r * m_r * m_1 : ℕ) : ℝ) ≤ Real.sqrt L / c := by
        have h1 := Real.log_le_log h2rm_pos h2rm_le
        rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hL_pos] at h1
        have hlogM : Real.log (2 * M_C ^ 3) ≤ 2 * M_C ^ 3 :=
          (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
        have hlogL4 : Real.log L ≤ 4 * L ^ ((1 : ℝ) / 4) := by
          have h := Real.log_le_rpow_div hL_pos.le (by norm_num : (0 : ℝ) < 1 / 4)
          linarith only [h]
        have hL14_ge : max 1 (c * (2 * M_C ^ 3 + 6)) ≤ L ^ ((1 : ℝ) / 4) := by
          have hpow : (max 1 (c * (2 * M_C ^ 3 + 6))) ^ (4 : ℕ) ≤ L :=
            le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _) (le_max_right _ _)))) hL_ge
          have hr := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            show ((4 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one] at hr
          exact hr
        have h1_le : 1 ≤ L ^ ((1 : ℝ) / 4) := le_trans (le_max_left _ _) hL14_ge
        have hc_le : c * (2 * M_C ^ 3 + 6) ≤ L ^ ((1 : ℝ) / 4) :=
          le_trans (le_max_right _ _) hL14_ge
        have hsq_eq : Real.sqrt L = L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL_pos]
          congr 1; norm_num
        have hbound : 2 * M_C ^ 3 + 6 * L ^ ((1 : ℝ) / 4) ≤ Real.sqrt L / c := by
          rw [le_div_iff₀ hc, hsq_eq]
          have hM3_le : 2 * M_C ^ 3 ≤ 2 * M_C ^ 3 * L ^ ((1 : ℝ) / 4) :=
            le_mul_of_one_le_right (by positivity) h1_le
          have hA : (2 * M_C ^ 3 + 6 * L ^ ((1 : ℝ) / 4)) * c ≤
              (c * (2 * M_C ^ 3 + 6)) * L ^ ((1 : ℝ) / 4) := by
            nlinarith only [hM3_le, hc]
          have hB : (c * (2 * M_C ^ 3 + 6)) * L ^ ((1 : ℝ) / 4) ≤
              L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right hc_le (by positivity)
          exact hA.trans hB
        linarith only [h1, hlogM, hlogL4, hbound]
      have hprod_eq :
          ((2 * r * m_r * n_1 : ℕ) : ℝ) =
            ((2 * r * m_r * m_1 : ℕ) : ℝ) * ((n_1 : ℝ) / (m_1 : ℝ)) := by
        push_cast
        field_simp [hm1_pos.ne']
      have hlog_rhs : Real.log ((2 * r * m_r * n_1 : ℕ) : ℝ) ≤ 2 * (Real.sqrt L / c) := by
        rw [hprod_eq, Real.log_mul h2rm_pos.ne' (div_pos hn1_pos hm1_pos).ne']
        linarith only [hlog_2rm, hlog_n1m1]
      have hlog_E1 : Real.log (allRoughPart (L ^ A) t : ℝ) ≤
          Real.log ((2 * r * m_r * n_1 : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (allRoughPart_pos (L ^ A) t)) (by exact_mod_cast hE1)
      have hlogR_gt : 4 * (Real.sqrt L / c) ≤ Real.log (allRoughPart (L ^ A) t : ℝ) := by
        rw [mul_div_assoc', div_le_iff₀ hc]
        linarith only [hRk]
      have hsq_c_pos : 0 < Real.sqrt L / c := div_pos hsqL_pos hc
      linarith only [hlog_rhs, hlog_E1, hlogR_gt, hsq_c_pos]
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
      have hmr_2 : 2 ≤ m_r := hms_ge2 ⟨r - 1, by omega⟩
      have hrm_pos : (0 : ℝ) < ((r * m_r : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
      have hlog_rm : Real.log ((r * m_r : ℕ) : ℝ) ≤ (5 / 4 : ℝ) * Real.log L := by
        have h1 := Real.log_le_log hrm_pos hrm_le
        rw [Real.log_mul (by positivity) hL_pos.ne'] at h1
        have h8 : 8 * Real.log (M_C ^ 2) ≤ Real.log L := le_trans (le_max_right _ _) hlogL_ge
        linarith only [h1, h8, hlogL_pos]
      have hdiv_eq :
          Real.log ((r * m_r : ℕ) : ℝ) / (1 / (2 * C ^ 2)) =
            2 * C ^ 2 * Real.log ((r * m_r : ℕ) : ℝ) := by
        rw [one_div, div_inv_eq_mul, mul_comm]
      have hceil_lt : (g : ℝ) < 2 * C ^ 2 * Real.log ((r * m_r : ℕ) : ℝ) + 1 := by
        have h0 : 0 ≤ Real.log ((r * m_r : ℕ) : ℝ) / (1 / (2 * C ^ 2)) := by
          have h1 : (1 : ℝ) ≤ ((r * m_r : ℕ) : ℝ) :=
            Nat.one_le_cast.mpr (Nat.mul_pos (by omega) (by omega))
          exact div_nonneg (Real.log_nonneg h1) hη_pos.le
        have hlt := Nat.ceil_lt_add_one h0
        change (g : ℝ) < Real.log ((r * m_r : ℕ) : ℝ) / (1 / (2 * C ^ 2)) + 1 at hlt
        linarith only [hlt, hdiv_eq]
      have h1_le : 1 ≤ (1 / 2 : ℝ) * C ^ 2 * Real.log L := by
        have h2C : 2 / C ^ 2 ≤ Real.log L :=
          le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlogL_ge
        have hmul := (div_le_iff₀' (by positivity : (0 : ℝ) < C ^ 2)).mp h2C
        linarith only [hmul]
      have h2C_nn : 0 ≤ 2 * C ^ 2 := by positivity
      have hmul_rm : 2 * C ^ 2 * Real.log ((r * m_r : ℕ) : ℝ) ≤
          2 * C ^ 2 * ((5 / 4 : ℝ) * Real.log L) :=
        mul_le_mul_of_nonneg_left hlog_rm h2C_nn
      linarith only [hceil_lt, hmul_rm, h1_le]
    have hlog_n1_le : Real.log ((n_1 : ℝ) / ((m_r - 1 : ℕ) : ℝ)) ≤ Real.sqrt L / c := by
      let m_1 := ms ⟨0, by omega⟩
      have hm1_lt_mr : m_1 < m_r := hms_mono (show (⟨0, by omega⟩ : Fin r) < ⟨r - 1, by omega⟩ by
        change 0 < r - 1; omega)
      have hm1_le : (m_1 : ℝ) ≤ ((m_r - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show m_1 ≤ m_r - 1 by omega)
      have hm1_pos : (0 : ℝ) < (m_1 : ℝ) := by
        have := hms_ge2 ⟨0, by omega⟩; exact_mod_cast (show 0 < m_1 by omega)
      have hn1_pos : (0 : ℝ) < (n_1 : ℝ) := by
        have := hms_ge2 ⟨0, by omega⟩; have := h2m ⟨0, by omega⟩
        exact_mod_cast (show 0 < n_1 by omega)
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

private lemma smallWindowCount_isLittleO_sqrt_log_of_allRoughPart {a : ℕ → ℕ}
    (ha : Tendsto a atTop atTop)
    (hR : ∀ A : ℝ, 2 ≤ A →
      (fun k => Real.sqrt (Real.log (a k : ℝ))) =o[atTop]
        (fun k => Real.log (allRoughPart (Real.log (a k : ℝ) ^ A) (a k) : ℝ)))
    {C : ℝ} (hC : 0 < C) :
    (fun k => ((smallWindowSet C (a k)).ncard : ℝ)) =o[atTop]
      (fun k => Real.sqrt (Real.log (a k : ℝ))) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  set c : ℝ := min (ε / 2) (C / 2)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hcC : c < C := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hc_eps : c ≤ ε / 2 := min_le_left _ _
  have hmeso := (Asymptotics.isLittleO_iff.mp
    (mesoCount_isLittleO_sqrt_log_of_allRoughPart ha hR hc hcC)) (by positivity : 0 < ε / 2)
  filter_upwards [hmeso, ha.eventually_ge_atTop 2] with k hk_meso ha2
  set t : ℕ := a k
  have hL_nn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ t by omega))
  have hsqL_nn : 0 ≤ Real.sqrt (Real.log (t : ℝ)) := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hsqL_nn] at hk_meso ⊢
  let S_lo : Set (ℕ × ℕ) := {p ∈ leftHalfSet t | (p.2 : ℝ) ≤ c * Real.sqrt (Real.log (t : ℝ))}
  have hsub : smallWindowSet C t ⊆ S_lo ∪ mesoWindowSet c C t := by
    intro p hp
    rcases le_or_gt (p.2 : ℝ) (c * Real.sqrt (Real.log (t : ℝ))) with hle | hgt
    · exact Or.inl ⟨hp.1, hle⟩
    · exact Or.inr ⟨hp.1, hgt.le, hp.2.2⟩
  have hfin_lo : S_lo.Finite := (leftHalfSet_finite ha2).subset (fun _ hp => hp.1)
  have hfin_hi : (mesoWindowSet c C t).Finite := (leftHalfSet_finite ha2).subset (fun _ hp => hp.1)
  have hcard_le : (smallWindowSet C t).ncard ≤ S_lo.ncard + (mesoWindowSet c C t).ncard :=
    (Set.ncard_le_ncard hsub (hfin_lo.union hfin_hi)).trans (Set.ncard_union_le _ _)
  have hlo_le : (S_lo.ncard : ℝ) ≤ c * Real.sqrt (Real.log (t : ℝ)) := by
    have hnat : S_lo.ncard ≤ ⌊c * Real.sqrt (Real.log (t : ℝ))⌋₊ :=
      ncard_le_of_subset_leftHalfSet_of_snd_le ha2 (fun _ hp => hp.1)
        (fun p hp => Nat.le_floor hp.2)
    exact (by exact_mod_cast hnat : (S_lo.ncard : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
  have hcardR : ((smallWindowSet C t).ncard : ℝ) ≤
      (S_lo.ncard : ℝ) + ((mesoWindowSet c C t).ncard : ℝ) := by exact_mod_cast hcard_le
  have hceps : c * Real.sqrt (Real.log (t : ℝ)) ≤ (ε / 2) * Real.sqrt (Real.log (t : ℝ)) :=
    mul_le_mul_of_nonneg_right hc_eps hsqL_nn
  linarith

/-- **Theorem 3A (Global Unconditional Rough-Tail `o(√(log t))` Bound)**: along any sequence
`a k → ∞` such that `√(log (a k)) = o(log (allRoughPart ((log (a k)) ^ A) (a k)))` for every
`A ≥ 2`, we have `N(a k) = o(√(log (a k)))` across all of Pascal's triangle. -/
theorem multiplicity_isLittleO_sqrt_log_of_allRoughPart {a : ℕ → ℕ}
    (ha : Tendsto a atTop atTop)
    (hR : ∀ A : ℝ, 2 ≤ A →
      (fun k => Real.sqrt (Real.log (a k : ℝ))) =o[atTop]
        (fun k => Real.log (allRoughPart (Real.log (a k : ℝ) ^ A) (a k) : ℝ))) :
    (fun k => (N (a k) : ℝ)) =o[atTop]
      (fun k => Real.sqrt (Real.log (a k : ℝ))) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨C, hCε, hC3550⟩ := ((SqrtLogBound.tendsto_tailCoeff_atTop.eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 8))).and (eventually_ge_atTop (3550 : ℝ))).exists
  have hsmallO := Asymptotics.isLittleO_iff.mp
    (smallWindowCount_isLittleO_sqrt_log_of_allRoughPart ha hR (C := C) (by linarith))
    (by positivity : (0 : ℝ) < ε / 8)
  obtain ⟨T1, hT1⟩ := multiplicity_le_six_add_two_mul_outer (1 / 12) (by norm_num) (by norm_num)
  obtain ⟨T2, hT2⟩ := SqrtLogBound.leftHalf_tail_bound_of_subinterval
    SqrtLogBound.subintervalBoundProp_holds hC3550 (by positivity : (0 : ℝ) < ε / 16)
  have hlog_tend : Tendsto (fun k => Real.log (a k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ha)
  have hlog3_tend : Tendsto (fun k => Real.log (Real.log (Real.log (a k : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hlog_tend)
  have hsqrt_tend : Tendsto (fun k => Real.sqrt (Real.log (a k : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlog_tend
  filter_upwards [hsmallO, hlog3_tend.eventually_ge_atTop (10 ^ 8 : ℝ),
    hsqrt_tend.eventually_ge_atTop (48 / ε), ha.eventually_ge_atTop T1, ha.eventually_ge_atTop T2,
    ha.eventually_ge_atTop 16] with k hsmall hL3 hs htT1 htT2 ht16
  set t : ℕ := a k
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

/-- **Theorem 3B (Sub-Primorial `ω(t)` Global `o(√(log t))` Bound)**: along any sequence
`a k → ∞` with `ω(a k) = o(log (a k) / log log (a k))`, we have unconditionally
`N(a k) = o(√(log (a k)))`. -/
theorem multiplicity_isLittleO_sqrt_log_of_omega_littleO {a : ℕ → ℕ}
    (ha : Tendsto a atTop atTop)
    (hW : (fun k => (omegaNat (a k) : ℝ)) =o[atTop]
      (fun k => Real.log (a k : ℝ) / Real.log (Real.log (a k : ℝ)))) :
    (fun k => (N (a k) : ℝ)) =o[atTop]
      (fun k => Real.sqrt (Real.log (a k : ℝ))) := by
  refine multiplicity_isLittleO_sqrt_log_of_allRoughPart ha fun A hA => ?_
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hA_pos : 0 < A := by linarith
  have hWA := (Asymptotics.isLittleO_iff.mp hW) (by positivity : (0 : ℝ) < 1 / (2 * A))
  have hlog_tend : Tendsto (fun k => Real.log (a k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ha)
  have hlog2_tend : Tendsto (fun k => Real.log (Real.log (a k : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_tend
  filter_upwards [hWA, ha.eventually_ge_atTop 2,
    hlog_tend.eventually_ge_atTop (max 4 ((2 / ε) ^ 2)),
    hlog2_tend.eventually_ge_atTop 1] with k hWk ha2 hL_ge hLL1
  set t : ℕ := a k
  set L : ℝ := Real.log (t : ℝ)
  have hL4 : 4 ≤ L := le_trans (le_max_left _ _) hL_ge
  have hL_pos : 0 < L := by linarith
  have hLL_pos : 0 < Real.log L := by linarith
  have hsqL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hR_ge1 : (1 : ℝ) ≤ (allRoughPart (L ^ A) t : ℝ) := by
    exact_mod_cast allRoughPart_pos (L ^ A) t
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (div_nonneg hL_pos.le hLL_pos.le)] at hWk
  rw [Real.norm_of_nonneg hsqL_pos.le, Real.norm_of_nonneg (Real.log_nonneg hR_ge1)]
  have hLA_ge1 : 1 ≤ L ^ A := Real.one_le_rpow (by linarith) hA_pos.le
  have hlogR := log_allRoughPart_ge (by omega : 1 ≤ t) hLA_ge1
  rw [Real.log_rpow hL_pos] at hlogR
  have hWA_mul : (omegaNat t : ℝ) * (A * Real.log L) ≤ L / 2 := by
    calc (omegaNat t : ℝ) * (A * Real.log L)
        ≤ (1 / (2 * A) * (L / Real.log L)) * (A * Real.log L) :=
          mul_le_mul_of_nonneg_right hWk (by positivity)
      _ = L / 2 := by field_simp [hA_pos.ne', hLL_pos.ne']
  have hlogR_half : L / 2 ≤ Real.log (allRoughPart (L ^ A) t : ℝ) := by linarith
  have hsq_ge : 2 / ε ≤ Real.sqrt L := by
    have h1 : (2 / ε) ^ 2 ≤ L := le_trans (le_max_right _ _) hL_ge
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  have h2_le : 2 ≤ ε * Real.sqrt L := (div_le_iff₀' hε).mp hsq_ge
  have hsq_le_epsL : Real.sqrt L ≤ ε * (L / 2) := by
    have hLs : L = Real.sqrt L * Real.sqrt L := (Real.mul_self_sqrt hL_pos.le).symm
    conv_rhs => rw [hLs]
    nlinarith only [h2_le, hsqL_pos]
  exact hsq_le_epsL.trans (mul_le_mul_of_nonneg_left hlogR_half hε.le)

private lemma factorial_omegaNat_le_radical (t : ℕ) : (omegaNat t).factorial ≤ radical t := by
  unfold omegaNat radical
  set s := t.primeFactors
  let e : Fin s.card ↪o ℕ := s.orderEmbOfFin rfl
  have hstep : ∀ (i : ℕ) (hi : i < s.card), i + 1 ≤ e ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero =>
      intro hi
      have hmem : e ⟨0, hi⟩ ∈ s := Finset.orderEmbOfFin_mem s rfl ⟨0, hi⟩
      exact Nat.pos_of_mem_primeFactors hmem
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hlt : e ⟨i, by omega⟩ < e ⟨i + 1, hi⟩ :=
        e.strictMono (show (⟨i, by omega⟩ : Fin s.card) < ⟨i + 1, hi⟩ by change i < i + 1; omega)
      omega
  have hprod_eq : ∏ i : Fin s.card, e i = ∏ p ∈ s, p := by
    have hinj : Function.Injective e := e.injective
    have himg : Finset.univ.image e = s := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact Finset.orderEmbOfFin_mem s rfl i
      · intro hx
        have hmem_range : x ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin s rfl]
          exact hx
        exact hmem_range
    conv_rhs => rw [← himg]
    rw [Finset.prod_image (fun a _ b _ h => hinj h)]
  have hfac_eq : ∏ i : Fin s.card, (i.1 + 1) = s.card.factorial := by
    rw [← Finset.prod_range_add_one_eq_factorial s.card, Fin.prod_univ_eq_prod_range (· + 1) s.card]
  rw [← hprod_eq, ← hfac_eq]
  exact Finset.prod_le_prod' fun i _ => hstep i.1 i.2

/-- **Theorem 3C (Sub-Exponential `rad(t)` Global `o(√(log t))` Bound)**: along any sequence
`a k → ∞` with `log (rad (a k)) = o(log (a k))`, we have unconditionally
`N(a k) = o(√(log (a k)))`. -/
theorem multiplicity_isLittleO_sqrt_log_of_log_radical_littleO {a : ℕ → ℕ}
    (ha : Tendsto a atTop atTop)
    (hrad : (fun k => Real.log (radical (a k) : ℝ)) =o[atTop]
      (fun k => Real.log (a k : ℝ))) :
    (fun k => (N (a k) : ℝ)) =o[atTop]
      (fun k => Real.sqrt (Real.log (a k : ℝ))) := by
  refine multiplicity_isLittleO_sqrt_log_of_omega_littleO ha ?_
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hrad_eps := (Asymptotics.isLittleO_iff.mp hrad) (by positivity : (0 : ℝ) < ε / 4)
  have hlog_tend : Tendsto (fun k => Real.log (a k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ha)
  have hlog2_tend : Tendsto (fun k => Real.log (Real.log (a k : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_tend
  filter_upwards [hrad_eps, ha.eventually_ge_atTop 2,
    hlog_tend.eventually_ge_atTop (max 16 ((8 / ε) ^ 4)),
    hlog2_tend.eventually_ge_atTop 4] with k hradk ha2 hL_ge hLL4
  set t : ℕ := a k
  set L : ℝ := Real.log (t : ℝ)
  set W : ℕ := omegaNat t
  have hL16 : 16 ≤ L := le_trans (le_max_left _ _) hL_ge
  have hL_pos : 0 < L := by linarith
  have hLL_pos : 0 < Real.log L := by linarith
  have hrad_pos : 0 < radical t :=
    Finset.prod_pos fun p hp => Nat.pos_of_mem_primeFactors hp
  have hrad_ge1 : (1 : ℝ) ≤ (radical t : ℝ) := by exact_mod_cast hrad_pos
  rw [Real.norm_of_nonneg (Real.log_nonneg hrad_ge1), Real.norm_of_nonneg hL_pos.le] at hradk
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (div_nonneg hL_pos.le hLL_pos.le)]
  by_cases hW_sq : (W : ℝ) ≤ Real.sqrt L
  · have hlogL_le : Real.log L ≤ 4 * L ^ ((1 : ℝ) / 4) := by
      have h := Real.log_le_rpow_div hL_pos.le (by norm_num : (0 : ℝ) < 1 / 4)
      linarith
    have hL14_ge : 8 / ε ≤ L ^ ((1 : ℝ) / 4) := by
      have h1 : (8 / ε) ^ (4 : ℕ) ≤ L := le_trans (le_max_right _ _) hL_ge
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
      norm_num at h2
      exact h2
    have hsq_eq : Real.sqrt L = L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL_pos]
      congr 1; norm_num
    have hLs : L = Real.sqrt L * Real.sqrt L := (Real.mul_self_sqrt hL_pos.le).symm
    have hsq_le : Real.sqrt L ≤ ε * (L / Real.log L) := by
      rw [mul_div_assoc', le_div_iff₀ hLL_pos]
      have h8 : 8 ≤ ε * L ^ ((1 : ℝ) / 4) := (div_le_iff₀' hε).mp hL14_ge
      have hL14_pos : 0 < L ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hL_pos _
      calc Real.sqrt L * Real.log L
          ≤ Real.sqrt L * (4 * L ^ ((1 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left hlogL_le (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt L * ((ε * L ^ ((1 : ℝ) / 4)) * L ^ ((1 : ℝ) / 4)) := by
            have h4 : 4 * L ^ ((1 : ℝ) / 4) ≤ (ε * L ^ ((1 : ℝ) / 4)) * L ^ ((1 : ℝ) / 4) := by
              have hL14_ge1 : 1 ≤ L ^ ((1 : ℝ) / 4) := by
                have h1 : (1 : ℝ) ≤ L := by linarith
                exact Real.one_le_rpow h1 (by norm_num)
              nlinarith
            exact mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _)
        _ = ε * (Real.sqrt L * Real.sqrt L) := by rw [hsq_eq]; ring
        _ = ε * L := by rw [← hLs]
    exact hW_sq.trans hsq_le
  · push Not at hW_sq
    have hW_pos : (0 : ℝ) < (W : ℝ) := lt_trans (Real.sqrt_pos.mpr hL_pos) hW_sq
    have hlogW_ge : (1 / 2 : ℝ) * Real.log L ≤ Real.log (W : ℝ) := by
      have h1 := Real.log_le_log (Real.sqrt_pos.mpr hL_pos) hW_sq.le
      rw [Real.log_sqrt hL_pos.le] at h1
      linarith
    have hpow_fac : (W : ℝ) ^ W / (W.factorial : ℝ) ≤ Real.exp (W : ℝ) :=
      Real.pow_div_factorial_le_exp (W : ℝ) (Nat.cast_nonneg W) W
    have hW_fac_le_rad : (W.factorial : ℝ) ≤ (radical t : ℝ) := by
      exact_mod_cast factorial_omegaNat_le_radical t
    have hWpow_le : (W : ℝ) ^ W ≤ Real.exp (W : ℝ) * (radical t : ℝ) := by
      have h1 : (W : ℝ) ^ W ≤ Real.exp (W : ℝ) * (W.factorial : ℝ) :=
        (div_le_iff₀ (by positivity)).mp hpow_fac
      exact h1.trans (mul_le_mul_of_nonneg_left hW_fac_le_rad (Real.exp_pos _).le)
    have hlog_ineq := Real.log_le_log (pow_pos hW_pos W) hWpow_le
    rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' (by exact_mod_cast hrad_pos.ne'),
      Real.log_exp] at hlog_ineq
    have hlogW_sub : (1 / 4 : ℝ) * Real.log L ≤ Real.log (W : ℝ) - 1 := by linarith
    have hmul_le : (W : ℝ) * ((1 / 4 : ℝ) * Real.log L) ≤ (ε / 4) * L := by
      have h1 : (W : ℝ) * ((1 / 4 : ℝ) * Real.log L) ≤ (W : ℝ) * (Real.log (W : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hlogW_sub hW_pos.le
      linarith
    rw [mul_div_assoc', le_div_iff₀ hLL_pos]
    linarith

/-! ## Section 6: Theorem 4 — Large-`Ω(t)` Unconditional Power-Saving Pinch -/

private lemma sum_padicValNat_mul_log_eq {t : ℕ} (ht : 1 ≤ t) :
    ∑ p ∈ t.primeFactors, (padicValNat p t : ℝ) * Real.log (p : ℝ) = Real.log (t : ℝ) := by
  have ht_ne : t ≠ 0 := by omega
  have hprod : ∏ p ∈ t.primeFactors, p ^ padicValNat p t = t := by
    have hcongr :
        ∏ p ∈ t.primeFactors, p ^ padicValNat p t =
          ∏ p ∈ t.primeFactors, p ^ t.factorization p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Nat.factorization_def t (Nat.prime_of_mem_primeFactors hp)]
    rw [hcongr, ← Nat.prod_factorization_eq_prod_primeFactors,
      Nat.prod_factorization_pow_eq_self ht_ne]
  have hcast : ∏ p ∈ t.primeFactors, (p : ℝ) ^ padicValNat p t = (t : ℝ) := by
    exact_mod_cast hprod
  rw [← hcast, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => (Real.log_pow (p : ℝ) (padicValNat p t)).symm
  · intro p hp
    exact (pow_pos (Nat.cast_pos.mpr (Nat.pos_of_mem_primeFactors hp)) _).ne'

/-- **Theorem 4 (Large-`Ω(t)` Unconditional Power-Saving Pinch)**: fix `K ≥ 2` and `ε > 0`, and
set `β := ε / (2 * K * (2 * K + ε))`. Along any sequence `a k → ∞` eventually satisfying
`(K + ε) * log (a k) / log log (a k) ≤ Ω(a k)`, we have eventually
`N(a k) ≤ 3 * (log (a k)) ^ (1 / K - β)`. -/
theorem multiplicity_pow_saving_of_bigOmega_ge {K ε : ℝ} (hK : 2 ≤ K) (hε : 0 < ε)
    {a : ℕ → ℕ} (ha : Tendsto a atTop atTop)
    (hOm : ∀ᶠ k in atTop,
      (K + ε) * Real.log (a k : ℝ) / Real.log (Real.log (a k : ℝ)) ≤ (bigOmegaNat (a k) : ℝ)) :
    ∀ᶠ k in atTop,
      (N (a k) : ℝ) ≤ 3 * (Real.log (a k : ℝ)) ^ (1 / K - ε / (2 * K * (2 * K + ε))) := by
  classical
  set β : ℝ := ε / (2 * K * (2 * K + ε))
  have hK_pos : 0 < K := by linarith
  have h2Ke_pos : 0 < 2 * K + ε := by linarith
  have hβ_pos : 0 < β := by positivity
  have hα_eq : 1 / K - 2 * β = 1 / (K + ε / 2) := by
    dsimp only [β]
    field_simp [hK_pos.ne', h2Ke_pos.ne']
    ring
  have hα_pos : 0 < 1 / K - 2 * β := by
    rw [hα_eq]; positivity
  have hγ_pos : 0 < 1 / K - β := by linarith
  have hδ_gt_half : (1 / 2 : ℝ) < 1 - 1 / K + β := by
    have h1K : 1 / K ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hK
    linarith
  have hlog_tend : Tendsto (fun k => Real.log (a k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ha)
  have hrpow_β2 : Tendsto (fun k => Real.log (a k : ℝ) ^ (β / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < β / 2)).comp hlog_tend
  have hrpow_γ : Tendsto (fun k => Real.log (a k : ℝ) ^ (1 / K - β)) atTop atTop :=
    (tendsto_rpow_atTop hγ_pos).comp hlog_tend
  filter_upwards [hOm, ha.eventually_ge_atTop 16,
    hlog_tend.eventually_ge_atTop (max 16 (24 ^ 4)),
    hrpow_β2.eventually_gt_atTop (8 / (ε * β)),
    hrpow_γ.eventually_ge_atTop 4] with k hOmk ha16 hL_ge hLβ2 hLγ
  set t : ℕ := a k
  set L : ℝ := Real.log (t : ℝ)
  have hL16 : 16 ≤ L := le_trans (le_max_left _ _) hL_ge
  have hL_pos : 0 < L := by linarith
  have hLL_pos : 0 < Real.log L := Real.log_pos (by linarith)
  set Z : ℝ := L ^ (1 / K - 2 * β)
  set Y : ℝ := Real.exp (L ^ (1 - 1 / K + β))
  have hZ_pos : 0 < Z := Real.rpow_pos_of_pos hL_pos _
  have hY_pos : 0 < Y := Real.exp_pos _
  let A1 := t.primeFactors.filter (fun p : ℕ => Z < (p : ℝ))
  let A2 := t.primeFactors.filter
    (fun p : ℕ => (p : ℝ) ≤ Z ∧ ((p ^ padicValNat p t : ℕ) : ℝ) ≤ Y)
  let A3 := t.primeFactors.filter
    (fun p : ℕ => (p : ℝ) ≤ Z ∧ Y < ((p ^ padicValNat p t : ℕ) : ℝ))
  have hA1_bound : ∑ p ∈ A1, (padicValNat p t : ℝ) ≤ (K + ε / 2) * L / Real.log L := by
    have hlogZ_eq : Real.log Z = (1 / (K + ε / 2)) * Real.log L := by
      dsimp only [Z]
      rw [Real.log_rpow hL_pos, hα_eq]
    have hlogZ_pos : 0 < Real.log Z := by rw [hlogZ_eq]; positivity
    have hsum_le : (∑ p ∈ A1, (padicValNat p t : ℝ)) * Real.log Z ≤ L := by
      rw [Finset.sum_mul]
      calc ∑ p ∈ A1, (padicValNat p t : ℝ) * Real.log Z
          ≤ ∑ p ∈ A1, (padicValNat p t : ℝ) * Real.log (p : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpZ : Z < (p : ℝ) := (Finset.mem_filter.mp hp).2
            exact mul_le_mul_of_nonneg_left (Real.log_le_log hZ_pos hpZ.le) (Nat.cast_nonneg _)
        _ ≤ ∑ p ∈ t.primeFactors, (padicValNat p t : ℝ) * Real.log (p : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ => ?_
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
            exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
        _ = L := sum_padicValNat_mul_log_eq (by omega)
    have hdiv := (le_div_iff₀ hlogZ_pos).mpr hsum_le
    rw [hlogZ_eq] at hdiv
    have heq : L / (1 / (K + ε / 2) * Real.log L) = (K + ε / 2) * L / Real.log L := by
      field_simp [hLL_pos.ne', (show K + ε / 2 ≠ 0 by linarith)]
    linarith [hdiv, heq]
  have hA2_bound : ∑ p ∈ A2, (padicValNat p t : ℝ) < (ε / 2) * L / Real.log L := by
    have hcard_le : (A2.card : ℝ) ≤ Z := by
      have hsub : A2 ⊆ Finset.Icc 1 (Nat.floor Z) := by
        intro p hp
        have hpf := (Finset.mem_filter.mp hp).1
        have hpZ := (Finset.mem_filter.mp hp).2.1
        rw [Finset.mem_Icc]
        exact ⟨Nat.pos_of_mem_primeFactors hpf, Nat.le_floor hpZ⟩
      have hnat : A2.card ≤ Nat.floor Z := by
        have h := Finset.card_le_card hsub
        rwa [Nat.card_Icc, Nat.add_sub_cancel] at h
      exact (by exact_mod_cast hnat : (A2.card : ℝ) ≤ (Nat.floor Z : ℝ)).trans
        (Nat.floor_le hZ_pos.le)
    have hterm_le : ∀ p ∈ A2, (padicValNat p t : ℝ) ≤ 2 * L ^ (1 - 1 / K + β) := by
      intro p hp
      have hpf := (Finset.mem_filter.mp hp).1
      have hpY := (Finset.mem_filter.mp hp).2.2
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hpf).two_le
      have hlogp : (1 / 2 : ℝ) ≤ Real.log (p : ℝ) := by
        have h1 : Real.log 2 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hp2
        linarith [Real.log_two_gt_d9]
      have hpow_le : (p : ℝ) ^ padicValNat p t ≤ Y := by exact_mod_cast hpY
      have hlog_pow := Real.log_le_log (pow_pos (by linarith) _) hpow_le
      rw [Real.log_pow, Real.log_exp] at hlog_pow
      nlinarith [Nat.cast_nonneg (α := ℝ) (padicValNat p t)]
    have hsum_le : ∑ p ∈ A2, (padicValNat p t : ℝ) ≤ 2 * L ^ (1 - β) := by
      calc ∑ p ∈ A2, (padicValNat p t : ℝ)
          ≤ ∑ _p ∈ A2, (2 * L ^ (1 - 1 / K + β)) := Finset.sum_le_sum hterm_le
        _ = (A2.card : ℝ) * (2 * L ^ (1 - 1 / K + β)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ Z * (2 * L ^ (1 - 1 / K + β)) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 2 * (L ^ (1 / K - 2 * β) * L ^ (1 - 1 / K + β)) := by dsimp only [Z]; ring
        _ = 2 * L ^ (1 - β) := by
            rw [← Real.rpow_add hL_pos]
            congr 2; ring
    have hlogL_lt : Real.log L < (ε / 4) * L ^ β := by
      have h1 : Real.log L ≤ (2 / β) * L ^ (β / 2) := by
        have h := Real.log_le_rpow_div hL_pos.le (by positivity : 0 < β / 2)
        have heq : L ^ (β / 2) / (β / 2) = (2 / β) * L ^ (β / 2) := by ring
        linarith
      have h2 : 2 / β < (ε / 4) * L ^ (β / 2) := by
        have h := (div_lt_iff₀ (mul_pos hε hβ_pos)).mp hLβ2
        rw [div_lt_iff₀ hβ_pos]
        linarith
      have hpow_eq : L ^ β = L ^ (β / 2) * L ^ (β / 2) := by
        rw [← Real.rpow_add hL_pos]; congr 1; ring
      have hLβ2_pos : 0 < L ^ (β / 2) := Real.rpow_pos_of_pos hL_pos _
      calc Real.log L ≤ (2 / β) * L ^ (β / 2) := h1
        _ < ((ε / 4) * L ^ (β / 2)) * L ^ (β / 2) := mul_lt_mul_of_pos_right h2 hLβ2_pos
        _ = (ε / 4) * L ^ β := by rw [hpow_eq]; ring
    have hlt_main : 2 * L ^ (1 - β) < (ε / 2) * L / Real.log L := by
      rw [lt_div_iff₀ hLL_pos]
      have hL_split : L ^ (1 - β) * L ^ β = L := by
        rw [← Real.rpow_add hL_pos]; simp
      have h1 : (2 * L ^ (1 - β)) * Real.log L < (2 * L ^ (1 - β)) * ((ε / 4) * L ^ β) :=
        mul_lt_mul_of_pos_left hlogL_lt (by positivity)
      have h2 : (2 * L ^ (1 - β)) * ((ε / 4) * L ^ β) = (ε / 2) * (L ^ (1 - β) * L ^ β) := by
        ring
      rw [h2, hL_split] at h1
      exact h1
    exact lt_of_le_of_lt hsum_le hlt_main
  have hA3_ne : A3.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsub : t.primeFactors ⊆ A1 ∪ A2 := by
      intro p hp
      rw [Finset.mem_union]
      by_cases h1 : Z < (p : ℝ)
      · exact Or.inl (Finset.mem_filter.mpr ⟨hp, h1⟩)
      · push Not at h1
        by_cases h2 : ((p ^ padicValNat p t : ℕ) : ℝ) ≤ Y
        · exact Or.inr (Finset.mem_filter.mpr ⟨hp, h1, h2⟩)
        · push Not at h2
          have hp3 : p ∈ A3 := Finset.mem_filter.mpr ⟨hp, h1, h2⟩
          rw [hempty] at hp3
          exact False.elim (Finset.notMem_empty p hp3)
    have hOm_le : (bigOmegaNat t : ℝ) ≤
        ∑ p ∈ A1, (padicValNat p t : ℝ) + ∑ p ∈ A2, (padicValNat p t : ℝ) := by
      unfold bigOmegaNat
      push_cast
      have h1 : ∑ p ∈ t.primeFactors, (padicValNat p t : ℝ) ≤
          ∑ p ∈ A1 ∪ A2, (padicValNat p t : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
      have hdisj : Disjoint A1 A2 := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have hgt := (Finset.mem_filter.mp hp1).2
        have hle := (Finset.mem_filter.mp hp2).2.1
        linarith
      rwa [Finset.sum_union hdisj] at h1
    have hsum_eq : (K + ε / 2) * L / Real.log L + (ε / 2) * L / Real.log L =
        (K + ε) * L / Real.log L := by ring
    linarith
  obtain ⟨p, hp3⟩ := hA3_ne
  have hpf : p ∈ t.primeFactors := (Finset.mem_filter.mp hp3).1
  have hpY : Y < ((p ^ padicValNat p t : ℕ) : ℝ) := (Finset.mem_filter.mp hp3).2.2
  have hQ_gt_Y : Y < (maxPrimePow t : ℝ) := by
    have hle : p ^ padicValNat p t ≤ maxPrimePow t :=
      Finset.le_sup (f := fun q => q ^ padicValNat q t) hpf
    exact lt_of_lt_of_le hpY (by exact_mod_cast hle)
  have hlogQ_gt : L ^ (1 - 1 / K + β) < Real.log (maxPrimePow t : ℝ) := by
    have h := Real.log_lt_log hY_pos hQ_gt_Y
    rwa [Real.log_exp] at h
  have hlogL_le : Real.log L ≤ (1 / 6 : ℝ) * L ^ (1 - 1 / K + β) := by
    have h1 : Real.log L ≤ 4 * L ^ ((1 : ℝ) / 4) := by
      have h := Real.log_le_rpow_div hL_pos.le (by norm_num : (0 : ℝ) < 1 / 4)
      linarith
    have hL14_ge : 24 ≤ L ^ ((1 : ℝ) / 4) := by
      have hpow : (24 : ℝ) ^ (4 : ℕ) ≤ L := le_trans (le_max_right _ _) hL_ge
      have hr := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hr
      norm_num at hr
      exact hr
    have h12_eq : L ^ ((1 : ℝ) / 2) = L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hL_pos]; congr 1; norm_num
    have h12_le : L ^ ((1 : ℝ) / 2) ≤ L ^ (1 - 1 / K + β) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hδ_gt_half.le
    have hL14_pos : 0 < L ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hL_pos _
    have h4_le : 4 * L ^ ((1 : ℝ) / 4) ≤ (1 / 6 : ℝ) * L ^ ((1 : ℝ) / 2) := by
      rw [h12_eq]; nlinarith
    linarith
  have hQ_gt_L : L < (maxPrimePow t : ℝ) := by
    have hlt : Real.log L < Real.log (maxPrimePow t : ℝ) := by
      have : 0 < L ^ (1 - 1 / K + β) := Real.rpow_pos_of_pos hL_pos _
      linarith
    have hexp := Real.exp_lt_exp.mpr hlt
    rwa [Real.exp_log hL_pos, Real.exp_log (lt_trans hY_pos hQ_gt_Y)] at hexp
  have hbound := multiplicity_le_of_maxPrimePow ha16 hQ_gt_L
  have hden_ge : (5 / 6 : ℝ) * L ^ (1 - 1 / K + β) ≤ Real.log (maxPrimePow t : ℝ) - Real.log L := by
    linarith
  have hfrac_le :
      2 * L / (Real.log (maxPrimePow t : ℝ) - Real.log L) ≤
        (12 / 5 : ℝ) * L ^ (1 / K - β) := by
    have hden_pos : 0 < (5 / 6 : ℝ) * L ^ (1 - 1 / K + β) := by positivity
    calc 2 * L / (Real.log (maxPrimePow t : ℝ) - Real.log L)
        ≤ 2 * L / ((5 / 6 : ℝ) * L ^ (1 - 1 / K + β)) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
      _ = (12 / 5 : ℝ) * (L / L ^ (1 - 1 / K + β)) := by ring
      _ = (12 / 5 : ℝ) * L ^ (1 / K - β) := by
          congr 1
          conv_lhs => arg 1; rw [← Real.rpow_one L]
          rw [← Real.rpow_sub hL_pos]
          congr 1; ring
  refine hbound.trans (max_le ?_ ?_)
  · linarith
  · linarith

end SingmastersConjecture.Outer
