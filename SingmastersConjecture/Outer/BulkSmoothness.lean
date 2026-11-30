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
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import SingmastersConjecture.Outer.Basic
public import SingmastersConjecture.Outer.SmoothBlock

/-!
# Arithmetic Compression, Multi-Block Incidence, Relation Lattices, and `BS(A)` Dichotomy

This module formalizes the multi-block prime-power incidence and bulk-smoothness suite for
binomial collisions `C(n_i, m_i) = t` in the outer / mesoscopic region:

1. **Lemma P (`residue_of_large_prime_pow`)**: For `(n, m)` with `2 ≤ m ≤ M`, `2 * m ≤ n`,
   `n.choose m = t`, and prime `p > M` dividing `t`, letting `q = p ^ padicValNat p t`, we have
   `n % q < m`, `1 ≤ n / q`, `q ∣ (n - n % q)`, and `n = q * (n / q) + n % q`.
2. **Lemma A (`prod_dvd_dot_of_orthog`)**: Pairwise coprime CRT divisibility
   `(∏ q ∈ Q', (q : ℤ)) ∣ ∑ i, c i * (ns i : ℤ)` from residue orthogonality
   `∑ i, c i * ((ns i % q : ℕ) : ℤ) = 0`, yielding exact vanishing when
   `(∑ i, |c i|) * n_max < ∏ q ∈ Q', q`.
3. **Proposition GP (`gap_principle_linear_form`)**: Gap principle for linear forms in block
   positions `J_q` and exact vanishing `c · n = 0 ⟹ ∀ q > w(c), c · J_q = 0`.
4. **Corollary T (`two_large_prime_powers_crammed`)**: Two distinct large prime powers
   `q ≠ q'` of primes `> m_r` with `q * q' ≥ 2 * (m_r - 1) * n_1` force `n_1 < m_1 * n_r`,
   `(m_r - m_1) * log t < 2 * m_1 * m_r * log (m_1 * m_r)`, and an `O(log log t)` window bound.
5. **Lemma V (`prod_prime_pow_le_gram_hadamard`)**: Integer Gram determinant integrality
   (`1 ≤ det (Uᵀ * U)`) and real Gram Hadamard inequality
   `det (Mᵀ * M) ≤ ∏ j, ∑ i, (M i j) ^ 2`, giving the prime-power product volume bound.
6. **Lemma S (`rank_ge_half_of_separated`)**: Elementary pigeonhole Siegel lemma plus geometric
   decay contradiction on `H`-separated sub-families, yielding `finrank ≥ k / 2 + 1`.
7. **Theorem S & Theorem D (`bulk_smoothness_dichotomy`)** and **`BulkSmoothnessHypothesis`**:
   Consecutive solution separation, the `(E1) / (E2)` bulk-smoothness dichotomy, and the
   conditional `o(√(log t))` bound on `[c * √(log t), C * √(log t)]` and `[2, C * √(log t)]`.
8. **Theorem R (`relation_lattice_gcd_divisibility`) & Theorem R'
   (`relation_lattice_successive_minima`)**: Joint `r`-block relation-lattice divisibility and
   unconditional lower bound on at least `k / 2` successive minima.
-/

@[expose] public section

open Real Filter Asymptotics
open scoped BigOperators Matrix

namespace SingmastersConjecture.Outer

/-! ## Section 1: Prime-Power Family `largePrimePows` and Lemma P -/

/-- The finite set of exact prime powers `q = p ^ padicValNat p t` for primes `p > M`
dividing `t`. -/
def largePrimePows (M t : ℕ) : Finset ℕ :=
  (t.primeFactors.filter (fun p => M < p)).image (fun p => p ^ padicValNat p t)

/-- Membership characterization for `largePrimePows M t` when `t ≠ 0`. -/
theorem mem_largePrimePows {M t q : ℕ} (ht : t ≠ 0) :
    q ∈ largePrimePows M t ↔
      ∃ p : ℕ, p.Prime ∧ p ∣ t ∧ M < p ∧ q = p ^ padicValNat p t := by
  simp only [largePrimePows, Finset.mem_image, Finset.mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨p, ⟨⟨hp, hdvd, _⟩, hMp⟩, rfl⟩
    exact ⟨p, hp, hdvd, hMp, rfl⟩
  · rintro ⟨p, hp, hdvd, hMp, rfl⟩
    exact ⟨p, ⟨⟨hp, hdvd, ht⟩, hMp⟩, rfl⟩

/-- Distinct prime powers in `largePrimePows M t` are pairwise coprime. -/
theorem largePrimePows_pairwise_coprime {M t : ℕ} (ht : t ≠ 0) :
    ∀ q₁ ∈ largePrimePows M t, ∀ q₂ ∈ largePrimePows M t, q₁ ≠ q₂ → Nat.Coprime q₁ q₂ := by
  intro q₁ hq₁ q₂ hq₂ hne
  obtain ⟨p₁, hp₁, hd₁, _, rfl⟩ := (mem_largePrimePows ht).mp hq₁
  obtain ⟨p₂, hp₂, hd₂, _, rfl⟩ := (mem_largePrimePows ht).mp hq₂
  have hpne : p₁ ≠ p₂ := by
    rintro rfl
    exact hne rfl
  exact ((Nat.coprime_primes hp₁ hp₂).mpr hpne).pow _ _

/-- Every element of `largePrimePows M t` is positive. -/
theorem pos_of_mem_largePrimePows {M t q : ℕ} (ht : t ≠ 0) (hq : q ∈ largePrimePows M t) :
    0 < q := by
  obtain ⟨p, hp, _, _, rfl⟩ := (mem_largePrimePows ht).mp hq
  exact pow_pos hp.pos _

/-- Monotonicity of `largePrimePows` in the cutoff `M`: larger cutoffs yield subsets. -/
theorem largePrimePows_subset_of_le {M₁ M₂ t : ℕ} (hM : M₁ ≤ M₂) :
    largePrimePows M₂ t ⊆ largePrimePows M₁ t := by
  intro q hq
  simp only [largePrimePows, Finset.mem_image, Finset.mem_filter] at hq ⊢
  obtain ⟨p, ⟨hp, hM₂p⟩, rfl⟩ := hq
  exact ⟨p, ⟨hp, lt_of_le_of_lt hM hM₂p⟩, rfl⟩

/-- The product of `largePrimePows M t` equals `roughPart M t`. -/
theorem prod_largePrimePows_eq_roughPart {M t : ℕ} (ht : t ≠ 0) :
    ∏ q ∈ largePrimePows M t, q = roughPart M t := by
  unfold largePrimePows roughPart
  rw [Finset.prod_image]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    rw [Nat.factorization_def t hprime]
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp₁).1
    have h2 := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp₂).1
    have hv1 : 1 ≤ padicValNat p₁ t := by
      have : Fact p₁.Prime := ⟨h1.1⟩
      exact one_le_padicValNat_of_dvd ht h1.2.1
    have hv2 : 1 ≤ padicValNat p₂ t := by
      have : Fact p₂.Prime := ⟨h2.1⟩
      exact one_le_padicValNat_of_dvd ht h2.2.1
    have hdvd : p₁ ∣ p₂ ^ padicValNat p₂ t := by
      dsimp only at heq
      rw [← heq]
      exact dvd_pow_self p₁ (by omega)
    exact (Nat.prime_dvd_prime_iff_eq h1.1 h2.1).mp (h1.1.dvd_of_dvd_pow hdvd)

/-- **Lemma P (`residue_of_large_prime_pow`)**: For a binomial solution `n.choose m = t` with
`2 ≤ m ≤ M` and `2 * m ≤ n`, and any prime `p > M` dividing `t`, letting `q = p ^ padicValNat p t`,
the residue `n % q` satisfies `n % q < m`, the quotient satisfies `1 ≤ n / q`, `q ∣ (n - n % q)`,
and `n = q * (n / q) + n % q`. -/
theorem residue_of_large_prime_pow {n m M t p : ℕ}
    (hm : 2 ≤ m) (hmM : m ≤ M) (h2m : 2 * m ≤ n) (hchoose : n.choose m = t)
    (hp : p.Prime) (hMp : M < p) (hdvd : p ∣ t) :
    let q := p ^ padicValNat p t
    n % q < m ∧ 1 ≤ n / q ∧ q ∣ (n - n % q) ∧ n = q * (n / q) + n % q := by
  intro q
  have ht_pos : 0 < t := hchoose ▸ Nat.choose_pos (by omega)
  have ht_ne : t ≠ 0 := ht_pos.ne'
  have : Fact p.Prime := ⟨hp⟩
  have hval_pos : 1 ≤ padicValNat p t := one_le_padicValNat_of_dvd ht_ne hdvd
  have hq_pos : 0 < q := pow_pos hp.pos _
  have hq_ge_p : p ≤ q := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ padicValNat p t := Nat.pow_le_pow_right hp.pos hval_pos
  have hq_dvd_t : q ∣ t := pow_padicValNat_dvd
  have hq_dvd_desc : q ∣ n.descFactorial m := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, hchoose]
    exact dvd_mul_of_dvd_right hq_dvd_t m.factorial
  rw [Nat.descFactorial_eq_prod_range] at hq_dvd_desc
  have hp_dvd_prod : p ∣ ∏ j ∈ Finset.range m, (n - j) :=
    dvd_trans (dvd_pow_self p (by omega)) hq_dvd_desc
  obtain ⟨j, hj_mem, hp_dvd_j⟩ := (hp.prime.dvd_finsetProd_iff (fun j => n - j)).mp hp_dvd_prod
  have hj_lt : j < m := Finset.mem_range.mp hj_mem
  have hcop_other :
      Nat.Coprime q (∏ j' ∈ (Finset.range m).erase j, (n - j')) := by
    refine Nat.Coprime.prod_right fun j' hj' => ?_
    have hj'_ne : j' ≠ j := (Finset.mem_erase.mp hj').1
    have hj'_lt : j' < m := Finset.mem_range.mp (Finset.mem_erase.mp hj').2
    have hndvd : ¬ p ∣ (n - j') := by
      intro hp_dvd_j'
      rcases lt_or_gt_of_ne hj'_ne with hlt | hgt
      · have hsub : (n - j') - (n - j) = j - j' := by omega
        have hpd : p ∣ j - j' := hsub ▸ Nat.dvd_sub hp_dvd_j' hp_dvd_j
        have hle : p ≤ j - j' := Nat.le_of_dvd (by omega) hpd
        omega
      · have hsub : (n - j) - (n - j') = j' - j := by omega
        have hpd : p ∣ j' - j := hsub ▸ Nat.dvd_sub hp_dvd_j hp_dvd_j'
        have hle : p ≤ j' - j := Nat.le_of_dvd (by omega) hpd
        omega
    exact (hp.coprime_iff_not_dvd.mpr hndvd).pow_left _
  have hprod_split :
      ∏ j' ∈ Finset.range m, (n - j') =
        (n - j) * ∏ j' ∈ (Finset.range m).erase j, (n - j') :=
    (Finset.mul_prod_erase (Finset.range m) (fun j' => n - j') hj_mem).symm
  rw [hprod_split] at hq_dvd_desc
  have hq_dvd_sub : q ∣ n - j := hcop_other.dvd_of_dvd_mul_right hq_dvd_desc
  obtain ⟨u, hu⟩ := hq_dvd_sub
  have hn_eq : n = q * u + j := by omega
  have hj_lt_q : j < q := by omega
  have hmod : n % q = j := by
    rw [hn_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt_q]
  have hq_le_n : q ≤ n := pow_padicValNat_le_of_choose_eq hp (by omega) hchoose
  have hdiv_ge : 1 ≤ n / q := Nat.div_pos hq_le_n hq_pos
  have hdiv_add : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
  have hq_dvd_nmod : q ∣ n - n % q := ⟨n / q, by omega⟩
  exact ⟨hmod ▸ hj_lt, hdiv_ge, hq_dvd_nmod, hdiv_add⟩

/-! ## Section 2: Lemma A — Pairwise Coprime CRT Divisibility -/

private lemma prod_dvd_of_pairwise_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ) (x : ℕ)
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b))
    (hdvd : ∀ a ∈ s, f a ∣ x) :
    (∏ a ∈ s, f a) ∣ x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, one_dvd]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_sub : ∀ b ∈ s, ∀ c ∈ s, b ≠ c → Nat.Coprime (f b) (f c) :=
      fun b hb c hc hne =>
        hcop b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc) hne
    have hdvd_s : (∏ b ∈ s, f b) ∣ x :=
      ih hcop_sub fun b hb => hdvd b (Finset.mem_insert_of_mem hb)
    have hcop_as : Nat.Coprime (f a) (∏ b ∈ s, f b) :=
      Nat.Coprime.prod_right fun b hb =>
        hcop a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
          (fun heq => ha (heq ▸ hb))
    exact hcop_as.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s)) hdvd_s

/-- **Lemma A (`prod_dvd_dot_of_orthog`)**: If `Q'` is a pairwise coprime set of moduli and
`∑ i, c i * (ns i % q) = 0` for all `q ∈ Q'`, then `(∏ q ∈ Q', (q : ℤ))` divides
`∑ i, c i * (ns i : ℤ)`. -/
theorem prod_dvd_dot_of_orthog {k : ℕ} (ns : Fin k → ℕ) (c : Fin k → ℤ) (Q' : Finset ℕ)
    (hcop : ∀ q₁ ∈ Q', ∀ q₂ ∈ Q', q₁ ≠ q₂ → Nat.Coprime q₁ q₂)
    (horth : ∀ q ∈ Q', ∑ i : Fin k, c i * ((ns i % q : ℕ) : ℤ) = 0) :
    (∏ q ∈ Q', (q : ℤ)) ∣ ∑ i : Fin k, c i * (ns i : ℤ) := by
  rw [← Nat.cast_prod, Int.natCast_dvd]
  refine prod_dvd_of_pairwise_coprime Q' id _ hcop fun q hq => ?_
  rw [← Int.natCast_dvd]
  have hdecomp :
      ∑ i : Fin k, c i * (ns i : ℤ) =
        (q : ℤ) * (∑ i : Fin k, c i * ((ns i / q : ℕ) : ℤ)) +
          ∑ i : Fin k, c i * ((ns i % q : ℕ) : ℤ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdm : (ns i : ℤ) = (q : ℤ) * ((ns i / q : ℕ) : ℤ) + ((ns i % q : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod (ns i) q).symm
    rw [hdm]
    ring
  rw [hdecomp, horth q hq, add_zero]
  exact dvd_mul_right _ _

private lemma int_le_abs_of_dvd {a b : ℤ} (hb : b ≠ 0) (h : a ∣ b) : a ≤ |b| :=
  Int.le_of_dvd (abs_pos.mpr hb) (by
    rcases abs_choice b with h' | h'
    · rwa [h']
    · rw [h']; exact h.neg_right)

/-- CRT exactness corollary of Lemma A: if `∑ i, c i * (ns i % q) = 0` for all `q ∈ Q'` and
`(∑ i, |c i|) * n_max < ∏ q ∈ Q', q`, then `∑ i, c i * (ns i : ℤ) = 0`. -/
theorem dot_eq_zero_of_orthog_of_lt_prod {k : ℕ} (ns : Fin k → ℕ) (c : Fin k → ℤ)
    (Q' : Finset ℕ) (n_max : ℕ)
    (hcop : ∀ q₁ ∈ Q', ∀ q₂ ∈ Q', q₁ ≠ q₂ → Nat.Coprime q₁ q₂)
    (horth : ∀ q ∈ Q', ∑ i : Fin k, c i * ((ns i % q : ℕ) : ℤ) = 0)
    (hmax : ∀ i : Fin k, ns i ≤ n_max)
    (hlt : (∑ i : Fin k, |c i|) * (n_max : ℤ) < ∏ q ∈ Q', (q : ℤ)) :
    ∑ i : Fin k, c i * (ns i : ℤ) = 0 := by
  set S : ℤ := ∑ i : Fin k, c i * (ns i : ℤ)
  have hdvd : (∏ q ∈ Q', (q : ℤ)) ∣ S := prod_dvd_dot_of_orthog ns c Q' hcop horth
  have hS_abs : |S| ≤ (∑ i : Fin k, |c i|) * (n_max : ℤ) := by
    calc |S| ≤ ∑ i : Fin k, |c i * (ns i : ℤ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin k, |c i| * (ns i : ℤ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, Nat.abs_cast]
      _ ≤ ∑ i : Fin k, |c i| * (n_max : ℤ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hmax i)) (abs_nonneg _)
      _ = (∑ i : Fin k, |c i|) * (n_max : ℤ) := (Finset.sum_mul _ _ _).symm
  have hS_lt : |S| < ∏ q ∈ Q', (q : ℤ) := lt_of_le_of_lt hS_abs hlt
  by_contra hne
  have hle : (∏ q ∈ Q', (q : ℤ)) ≤ |S| := int_le_abs_of_dvd hne hdvd
  omega

/-! ## Section 3: Proposition GP — Gap Principle for Linear Forms -/

/-- The `L¹`-weighted norm `w(c) = ∑ i, |c i| * (ms i - 1)` of an integer linear form `c`
relative to block lengths `ms`. -/
def linFormWeight {r : ℕ} (ms : Fin r → ℕ) (c : Fin r → ℤ) : ℕ :=
  ∑ i : Fin r, (c i).natAbs * (ms i - 1)

private lemma abs_dot_rem_le_linFormWeight {r : ℕ} (ns ms : Fin r → ℕ) (c : Fin r → ℤ) (q : ℕ)
    (hrem : ∀ i : Fin r, ns i % q < ms i) :
    |∑ i : Fin r, c i * ((ns i % q : ℕ) : ℤ)| ≤ (linFormWeight ms c : ℤ) := by
  unfold linFormWeight
  push_cast
  calc |∑ i : Fin r, c i * ((ns i % q : ℕ) : ℤ)|
      ≤ ∑ i : Fin r, |c i * ((ns i % q : ℕ) : ℤ)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin r, |c i| * ((ns i % q : ℕ) : ℤ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [abs_mul, Nat.abs_cast]
    _ ≤ ∑ i : Fin r, |c i| * ((ms i - 1 : ℕ) : ℤ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hle : ns i % q ≤ ms i - 1 := by
        have := hrem i
        omega
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) (abs_nonneg _)

private lemma dvd_dot_sub_dot_rem {r : ℕ} (ns : Fin r → ℕ) (c : Fin r → ℤ) (q : ℕ) :
    (q : ℤ) ∣ (∑ i : Fin r, c i * (ns i : ℤ)) - ∑ i : Fin r, c i * ((ns i % q : ℕ) : ℤ) := by
  have hsub :
      (∑ i : Fin r, c i * (ns i : ℤ)) - ∑ i : Fin r, c i * ((ns i % q : ℕ) : ℤ) =
        (q : ℤ) * ∑ i : Fin r, c i * ((ns i / q : ℕ) : ℤ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdm : (ns i : ℤ) = (q : ℤ) * ((ns i / q : ℕ) : ℤ) + ((ns i % q : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod (ns i) q).symm
    rw [hdm]
    ring
  rw [hsub]
  exact dvd_mul_right _ _

/-- **Proposition GP (`gap_principle_linear_form`)**: For pairwise coprime moduli `Q` with
`ns i % q < ms i` and any integer vector `c : Fin r → ℤ`, setting `w = linFormWeight ms c`,
`S = ∑ i, c i * ns i`, and `vals = Q.image (fun q => ∑ i, c i * (ns i % q))`:
1. `vals.card ≤ min Q.card (2 * w + 1)`,
2. Either `|S| ≤ w` or `∏ q ∈ Q, (q : ℤ) ≤ (|S| + w) ^ vals.card`, and
3. If `S = 0`, then `∑ i, c i * (ns i % q) = 0` for every `q ∈ Q` with `w < q`. -/
theorem gap_principle_linear_form {r : ℕ} (ns ms : Fin r → ℕ) (c : Fin r → ℤ) (Q : Finset ℕ)
    (hcop : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → Nat.Coprime q₁ q₂)
    (hrem : ∀ q ∈ Q, ∀ i : Fin r, ns i % q < ms i) :
    let w : ℕ := linFormWeight ms c
    let S : ℤ := ∑ i : Fin r, c i * (ns i : ℤ)
    let vals : Finset ℤ := Q.image (fun q => ∑ i : Fin r, c i * ((ns i % q : ℕ) : ℤ))
    vals.card ≤ min Q.card (2 * w + 1) ∧
    (|S| ≤ (w : ℤ) ∨ ∏ q ∈ Q, (q : ℤ) ≤ (|S| + (w : ℤ)) ^ vals.card) ∧
    (S = 0 → ∀ q ∈ Q, w < q → ∑ i : Fin r, c i * ((ns i % q : ℕ) : ℤ) = 0) := by
  intro w S vals
  have hval_le : ∀ v ∈ vals, |v| ≤ (w : ℤ) := by
    intro v hv
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
    exact abs_dot_rem_le_linFormWeight ns ms c q (hrem q hq)
  refine ⟨?_, ?_, ?_⟩
  · refine le_min Finset.card_image_le ?_
    have hsub : vals ⊆ Finset.Icc (-(w : ℤ)) (w : ℤ) := by
      intro v hv
      rw [Finset.mem_Icc]
      exact abs_le.mp (hval_le v hv)
    calc vals.card ≤ (Finset.Icc (-(w : ℤ)) (w : ℤ)).card := Finset.card_le_card hsub
      _ = 2 * w + 1 := by
        rw [Int.card_Icc]
        omega
  · by_cases hSw : |S| ≤ (w : ℤ)
    · exact Or.inl hSw
    · right
      have hw_lt : (w : ℤ) < |S| := not_le.mp hSw
      have hmaps : ∀ q ∈ Q, (∑ i : Fin r, c i * ((ns i % q : ℕ) : ℤ)) ∈ vals :=
        fun q hq => Finset.mem_image_of_mem _ hq
      rw [← Finset.prod_fiberwise_of_maps_to hmaps]
      calc ∏ v ∈ vals, ∏ q ∈ Q.filter (fun q => ∑ i : Fin r, c i * ((ns i % q : ℕ) : ℤ) = v),
              (q : ℤ)
          ≤ ∏ _v ∈ vals, (|S| + (w : ℤ)) := by
            refine Finset.prod_le_prod
              (fun v _ => Finset.prod_nonneg fun q _ => Nat.cast_nonneg q) fun v hv => ?_
            set Qv := Q.filter (fun q => ∑ i : Fin r, c i * ((ns i % q : ℕ) : ℤ) = v)
            have hv_le : |v| ≤ (w : ℤ) := hval_le v hv
            have hSv_ne : S - v ≠ 0 := by
              intro h0
              have hEq : S = v := sub_eq_zero.mp h0
              rw [hEq] at hw_lt
              omega
            have hprod_dvd : (∏ q ∈ Qv, (q : ℤ)) ∣ (S - v) := by
              rw [← Nat.cast_prod, Int.natCast_dvd]
              refine prod_dvd_of_pairwise_coprime Qv id _ ?_ ?_
              · intro q₁ hq₁ q₂ hq₂ hne
                exact hcop q₁ (Finset.mem_filter.mp hq₁).1 q₂ (Finset.mem_filter.mp hq₂).1 hne
              · intro q hq
                rw [← Int.natCast_dvd]
                have hfq := (Finset.mem_filter.mp hq).2
                rw [← hfq]
                exact dvd_dot_sub_dot_rem ns c q
            have hle_abs : (∏ q ∈ Qv, (q : ℤ)) ≤ |S - v| :=
              int_le_abs_of_dvd hSv_ne hprod_dvd
            have habs_sub : |S - v| ≤ |S| + (w : ℤ) := by
              linarith [abs_sub S v]
            exact hle_abs.trans habs_sub
        _ = (|S| + (w : ℤ)) ^ vals.card := by rw [Finset.prod_const]
  · intro hS0 q hq hwq
    set v : ℤ := ∑ i : Fin r, c i * ((ns i % q : ℕ) : ℤ)
    have hdvd : (q : ℤ) ∣ v := by
      have h := dvd_dot_sub_dot_rem ns c q
      change (q : ℤ) ∣ S - v at h
      rw [hS0, zero_sub] at h
      exact dvd_neg.mp h
    have hv_abs : |v| ≤ (w : ℤ) := abs_dot_rem_le_linFormWeight ns ms c q (hrem q hq)
    by_contra hv0
    have hq_le : (q : ℤ) ≤ |v| := int_le_abs_of_dvd hv0 hdvd
    omega

/-! ## Section 4: Corollary T — Two Large Prime Powers Cram All Solutions -/

private lemma two_large_prime_powers_ratio_lt {t n₁ m₁ n₂ m₂ p p' : ℕ}
    (hm₁ : 2 ≤ m₁) (hm₁₂ : m₁ ≤ m₂)
    (h2m₁ : 2 * m₁ ≤ n₁) (h2m₂ : 2 * m₂ ≤ n₂)
    (h₁ : n₁.choose m₁ = t) (h₂ : n₂.choose m₂ = t)
    (hp : p.Prime) (hp' : p'.Prime) (hpp' : p ≠ p')
    (hm₂p : m₂ < p) (hm₂p' : m₂ < p')
    (hdvd : p ∣ t) (hdvd' : p' ∣ t)
    (hprod : 2 * (m₂ - 1) * n₁ ≤ p ^ padicValNat p t * p' ^ padicValNat p' t) :
    n₁ < m₁ * n₂ := by
  have ht_ge2 : 2 ≤ t := by
    have hle : n₁ ≤ n₁.choose m₁ := le_choose_of_one_le_of_lt (by omega) (by omega)
    omega
  rcases eq_or_lt_of_le hm₁₂ with rfl | hm_lt
  · have hn_eq : n₁ = n₂ := choose_eq_imp_left_eq ht_ge2 h₁ h₂
    rw [hn_eq]
    nlinarith
  · have hn₂_lt_n₁ : n₂ < n₁ := lt_of_choose_eq_of_lt h₂ h₁ h2m₂ hm_lt
    set q := p ^ padicValNat p t
    set q' := p' ^ padicValNat p' t
    have hP1 := residue_of_large_prime_pow hm₁ hm₁₂ h2m₁ h₁ hp hm₂p hdvd
    have hP2 := residue_of_large_prime_pow (by omega : 2 ≤ m₂) le_rfl h2m₂ h₂ hp hm₂p hdvd
    have hP1' := residue_of_large_prime_pow hm₁ hm₁₂ h2m₁ h₁ hp' hm₂p' hdvd'
    have hP2' := residue_of_large_prime_pow (by omega : 2 ≤ m₂) le_rfl h2m₂ h₂ hp' hm₂p' hdvd'
    set j₁ := n₁ % q
    set j₂ := n₂ % q
    set j₁' := n₁ % q'
    set j₂' := n₂ % q'
    set u₁ := n₁ / q
    set u₂ := n₂ / q
    set u₁' := n₁ / q'
    set u₂' := n₂ / q'
    have hq_u₁ : q * u₁ + j₁ = n₁ := Nat.div_add_mod n₁ q
    have hq_u₂ : q * u₂ + j₂ = n₂ := Nat.div_add_mod n₂ q
    have hq'_u₁ : q' * u₁' + j₁' = n₁ := Nat.div_add_mod n₁ q'
    have hq'_u₂ : q' * u₂' + j₂' = n₂ := Nat.div_add_mod n₂ q'
    set a₁ : ℤ := ((q * u₁ : ℕ) : ℤ)
    set a₂ : ℤ := ((q * u₂ : ℕ) : ℤ)
    set b₁ : ℤ := ((q' * u₁' : ℕ) : ℤ)
    set b₂ : ℤ := ((q' * u₂' : ℕ) : ℤ)
    set d₁ : ℤ := (j₁ : ℤ) - (j₁' : ℤ)
    set d₂ : ℤ := (j₂ : ℤ) - (j₂' : ℤ)
    have ha₁ : a₁ = (n₁ : ℤ) - (j₁ : ℤ) := by
      have : ((q * u₁ + j₁ : ℕ) : ℤ) = (n₁ : ℤ) := by exact_mod_cast hq_u₁
      push_cast at this; dsimp only [a₁]; push_cast; linarith
    have ha₂ : a₂ = (n₂ : ℤ) - (j₂ : ℤ) := by
      have : ((q * u₂ + j₂ : ℕ) : ℤ) = (n₂ : ℤ) := by exact_mod_cast hq_u₂
      push_cast at this; dsimp only [a₂]; push_cast; linarith
    have hb₁ : b₁ = (n₁ : ℤ) - (j₁' : ℤ) := by
      have : ((q' * u₁' + j₁' : ℕ) : ℤ) = (n₁ : ℤ) := by exact_mod_cast hq'_u₁
      push_cast at this; dsimp only [b₁]; push_cast; linarith
    have hb₂ : b₂ = (n₂ : ℤ) - (j₂' : ℤ) := by
      have : ((q' * u₂' + j₂' : ℕ) : ℤ) = (n₂ : ℤ) := by exact_mod_cast hq'_u₂
      push_cast at this; dsimp only [b₂]; push_cast; linarith
    have hminor_eq : a₁ * b₂ - a₂ * b₁ = a₁ * d₂ - a₂ * d₁ := by
      have hba₁ : b₁ = a₁ + d₁ := by linarith
      have hba₂ : b₂ = a₂ + d₂ := by linarith
      rw [hba₁, hba₂]
      ring
    have hminor_dvd : ((q * q' : ℕ) : ℤ) ∣ a₁ * b₂ - a₂ * b₁ := by
      refine ⟨(u₁ : ℤ) * (u₂' : ℤ) - (u₂ : ℤ) * (u₁' : ℤ), ?_⟩
      dsimp only [a₁, a₂, b₁, b₂]
      push_cast
      ring
    have hd₁_abs : |d₁| ≤ ((m₂ - 1 : ℕ) : ℤ) := by
      have h1 : j₁ < m₁ := hP1.1
      have h2 : j₁' < m₁ := hP1'.1
      rw [abs_le]; dsimp only [d₁]; omega
    have hd₂_abs : |d₂| ≤ ((m₂ - 1 : ℕ) : ℤ) := by
      have h1 : j₂ < m₂ := hP2.1
      have h2 : j₂' < m₂ := hP2'.1
      rw [abs_le]; dsimp only [d₂]; omega
    have hminor_lt : |a₁ * b₂ - a₂ * b₁| < ((q * q' : ℕ) : ℤ) := by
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
      have h4 : (2 * (n₁ : ℤ)) * ((m₂ - 1 : ℕ) : ℤ) ≤ ((q * q' : ℕ) : ℤ) := by
        have hcast : ((2 * (m₂ - 1) * n₁ : ℕ) : ℤ) ≤ ((q * q' : ℕ) : ℤ) := by
          exact_mod_cast hprod
        push_cast at hcast ⊢
        linarith
      linarith
    have hminor_zero : a₁ * b₂ - a₂ * b₁ = 0 := by
      by_contra hne
      have hle : ((q * q' : ℕ) : ℤ) ≤ |a₁ * b₂ - a₂ * b₁| := int_le_abs_of_dvd hne hminor_dvd
      linarith
    have hq_pos : 0 < q := pow_pos hp.pos _
    have hq'_pos : 0 < q' := pow_pos hp'.pos _
    have hu_prop : u₁ * u₂' = u₂ * u₁' := by
      have hZ : (q * q' : ℤ) * ((u₁ : ℤ) * (u₂' : ℤ) - (u₂ : ℤ) * (u₁' : ℤ)) = 0 := by
        have : (q * q' : ℤ) * ((u₁ : ℤ) * (u₂' : ℤ) - (u₂ : ℤ) * (u₁' : ℤ)) =
            a₁ * b₂ - a₂ * b₁ := by
          dsimp only [a₁, a₂, b₁, b₂]; push_cast; ring
        rw [this, hminor_zero]
      have hqq' : (q * q' : ℤ) ≠ 0 := by positivity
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
    have hw₁_dvd : w₁ ∣ u₁' := hw_cop.dvd_of_dvd_mul_left ⟨u₂', hw_eq.symm⟩
    obtain ⟨g', hg'⟩ := hw₁_dvd
    have hqg_ne : q * g ≠ q' * g' := by
      intro heq
      have hcop_qq' : Nat.Coprime q q' := ((Nat.coprime_primes hp hp').mpr hpp').pow _ _
      have hq'_dvd_g : q' ∣ g := hcop_qq'.symm.dvd_of_dvd_mul_left ⟨g', heq⟩
      have hq'_le_g : q' ≤ g := Nat.le_of_dvd hg_pos hq'_dvd_g
      have hle1 : q * q' ≤ q * u₁ := by
        calc q * q' ≤ q * g := Nat.mul_le_mul_left q hq'_le_g
          _ = q * (g * 1) := by ring
          _ ≤ q * (g * w₁) := Nat.mul_le_mul_left q (Nat.mul_le_mul_left g hw₁_pos)
          _ = q * u₁ := by rw [hw₁_mul]
      have hle2 : q * u₁ ≤ n₁ := by linarith [hq_u₁]
      have hm21 : 1 ≤ m₂ - 1 := by omega
      have hge : 2 * n₁ ≤ q * q' := by
        calc 2 * n₁ = 2 * 1 * n₁ := by ring
          _ ≤ 2 * (m₂ - 1) * n₁ := Nat.mul_le_mul_right n₁ (Nat.mul_le_mul_left 2 hm21)
          _ ≤ q * q' := hprod
      nlinarith only [hle1, hle2, hge, hm₁, h2m₁]
    have hdiff_w₁ : ((q * g : ℕ) : ℤ) * (w₁ : ℤ) - ((q' * g' : ℕ) : ℤ) * (w₁ : ℤ) = -d₁ := by
      have h1 : ((q * g : ℕ) : ℤ) * (w₁ : ℤ) = a₁ := by
        dsimp only [a₁]; rw [← hw₁_mul]; push_cast; ring
      have h2 : ((q' * g' : ℕ) : ℤ) * (w₁ : ℤ) = b₁ := by
        dsimp only [b₁]; rw [hg']; push_cast; ring
      rw [h1, h2, ha₁, hb₁]
      dsimp only [d₁]
      ring
    have hw₁_le : w₁ ≤ m₁ - 1 := by
      have h1 : |((q * g : ℕ) : ℤ) - ((q' * g' : ℕ) : ℤ)| * (w₁ : ℤ) = |d₁| := by
        rw [← Nat.abs_cast w₁, ← abs_mul]
        have : (((q * g : ℕ) : ℤ) - ((q' * g' : ℕ) : ℤ)) * (w₁ : ℤ) = -d₁ := by
          linarith only [hdiff_w₁]
        rw [this, abs_neg]
      have hge1 : (1 : ℤ) ≤ |((q * g : ℕ) : ℤ) - ((q' * g' : ℕ) : ℤ)| := by
        have hneZ : ((q * g : ℕ) : ℤ) - ((q' * g' : ℕ) : ℤ) ≠ 0 := by
          intro h0; exact hqg_ne (by exact_mod_cast sub_eq_zero.mp h0)
        exact Int.one_le_abs hneZ
      have hd₁_m₁ : |d₁| ≤ ((m₁ - 1 : ℕ) : ℤ) := by
        have h1' : j₁ < m₁ := hP1.1
        have h2' : j₁' < m₁ := hP1'.1
        rw [abs_le]; dsimp only [d₁]; omega
      have hZ : (w₁ : ℤ) ≤ ((m₁ - 1 : ℕ) : ℤ) := by
        nlinarith only [h1, hge1, hd₁_m₁, Nat.cast_nonneg (α := ℤ) w₁]
      exact_mod_cast hZ
    set A := q * g
    have : Fact p.Prime := ⟨hp⟩
    have hv_pos : 1 ≤ padicValNat p t := one_le_padicValNat_of_dvd (by omega) hdvd
    have hq_ge_p : p ≤ q := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ padicValNat p t := Nat.pow_le_pow_right hp.pos hv_pos
    have hA_gt_m₁ : m₁ < A := by
      have : q ≤ A := Nat.le_mul_of_pos_right q hg_pos
      omega
    have hn₁_eq : n₁ = A * w₁ + j₁ := by
      calc n₁ = q * u₁ + j₁ := hq_u₁.symm
        _ = q * (g * w₁) + j₁ := by rw [hw₁_mul]
        _ = A * w₁ + j₁ := by dsimp only [A]; ring
    have hn₂_ge_A : A ≤ n₂ := by
      have : A * w₂ ≤ n₂ := by
        calc A * w₂ = q * (g * w₂) := by dsimp only [A]; ring
          _ = q * u₂ := by rw [hw₂_mul]
          _ ≤ q * u₂ + j₂ := Nat.le_add_right _ _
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

private lemma log_diff_lt_of_ratio_lt {t n₁ m₁ n₂ m₂ : ℕ}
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
    rw [Real.log_pow, Real.log_pow,
      Real.log_div hn₁_pos.ne' hm₁₂_pos.ne'] at hlog_strict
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

/-- **Corollary T (`two_large_prime_powers_crammed`)**: If `(n₁, m₁)` and `(n₂, m₂)` are left-half
solutions to `C(n, m) = t` with `2 ≤ m₁ ≤ m₂`, and two distinct primes `p ≠ p'` exceeding `m₂`
divide `t` with `q * q' ≥ 2 * (m₂ - 1) * n₁` (`q = p ^ padicValNat p t`,
`q' = p' ^ padicValNat p' t`), then:
1. `n₁ < m₁ * n₂`,
2. `(m₂ - m₁ : ℝ) * Real.log (t : ℝ) < (m₁ : ℝ) * (m₂ : ℝ) * Real.log ((m₁ * m₂ : ℕ) : ℝ)`,
3. `(m₂ - m₁ : ℝ) * Real.log (t : ℝ) < 2 * (m₁ : ℝ) * (m₂ : ℝ) * Real.log ((m₁ * m₂ : ℕ) : ℝ)`. -/
theorem two_large_prime_powers_crammed {t n₁ m₁ n₂ m₂ p p' : ℕ}
    (hm₁ : 2 ≤ m₁) (hm₁₂ : m₁ ≤ m₂)
    (h2m₁ : 2 * m₁ ≤ n₁) (h2m₂ : 2 * m₂ ≤ n₂)
    (h₁ : n₁.choose m₁ = t) (h₂ : n₂.choose m₂ = t)
    (hp : p.Prime) (hp' : p'.Prime) (hpp' : p ≠ p')
    (hm₂p : m₂ < p) (hm₂p' : m₂ < p')
    (hdvd : p ∣ t) (hdvd' : p' ∣ t)
    (hprod : 2 * (m₂ - 1) * n₁ ≤ p ^ padicValNat p t * p' ^ padicValNat p' t) :
    n₁ < m₁ * n₂ ∧
    ((m₂ : ℝ) - (m₁ : ℝ)) * Real.log (t : ℝ) <
      (m₁ : ℝ) * (m₂ : ℝ) * Real.log ((m₁ * m₂ : ℕ) : ℝ) ∧
    ((m₂ : ℝ) - (m₁ : ℝ)) * Real.log (t : ℝ) <
      2 * (m₁ : ℝ) * (m₂ : ℝ) * Real.log ((m₁ * m₂ : ℕ) : ℝ) := by
  have hlt_n := two_large_prime_powers_ratio_lt hm₁ hm₁₂ h2m₁ h2m₂ h₁ h₂ hp hp' hpp'
    hm₂p hm₂p' hdvd hdvd' hprod
  have hlog_main := log_diff_lt_of_ratio_lt hm₁ hm₁₂ h2m₁ h₁ h₂ hlt_n
  have hlog_pos : 0 < (m₁ : ℝ) * (m₂ : ℝ) * Real.log ((m₁ * m₂ : ℕ) : ℝ) := by
    have : 4 ≤ m₁ * m₂ := by nlinarith
    have hgt1 : (1 : ℝ) < ((m₁ * m₂ : ℕ) : ℝ) := by exact_mod_cast (show 1 < m₁ * m₂ by omega)
    have hlp : 0 < Real.log ((m₁ * m₂ : ℕ) : ℝ) := Real.log_pos hgt1
    have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := by positivity
    have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := by exact_mod_cast (show 0 < m₂ by omega)
    positivity
  exact ⟨hlt_n, hlog_main, by linarith⟩

/-- Explicit `O(log log t)` window cardinality bound from Corollary T: if `S` is a set of left-half
solutions to `C(n, m) = t` with `2 ≤ m ≤ C * √(log t)`, and two distinct primes `p ≠ p'` dividing
`t` exceed `C * √(log t)` with `q * q' ≥ 2 * (m_max - 1) * n_max` for all `(n, m) ∈ S`, then
`(S.ncard : ℝ) ≤ 1 + C ^ 2 * Real.log (C ^ 2 * Real.log (t : ℝ))` (when `1 ≤ C ^ 2 * log t`). -/
theorem window_ncard_le_of_two_large_prime_powers {t p p' : ℕ} {C : ℝ} {S : Set (ℕ × ℕ)}
    (ht : 2 ≤ t) (hC : 0 < C) (hCL : 1 ≤ C ^ 2 * Real.log (t : ℝ))
    (hS_sub : S ⊆ leftHalfSet t)
    (hS_m : ∀ x ∈ S, 2 ≤ x.2 ∧ (x.2 : ℝ) ≤ C * Real.sqrt (Real.log (t : ℝ)))
    (hp : p.Prime) (hp' : p'.Prime) (hpp' : p ≠ p')
    (hdvd : p ∣ t) (hdvd' : p' ∣ t)
    (hCp : C * Real.sqrt (Real.log (t : ℝ)) < (p : ℝ))
    (hCp' : C * Real.sqrt (Real.log (t : ℝ)) < (p' : ℝ))
    (hprod : ∀ x₁ ∈ S, ∀ x₂ ∈ S,
      2 * (x₂.2 - 1) * x₁.1 ≤ p ^ padicValNat p t * p' ^ padicValNat p' t) :
    (S.ncard : ℝ) ≤ 1 + C ^ 2 * Real.log (C ^ 2 * Real.log (t : ℝ)) := by
  have hL_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
  have hlogCL_nn : 0 ≤ Real.log (C ^ 2 * Real.log (t : ℝ)) := Real.log_nonneg hCL
  have hS_fin : S.Finite := (leftHalfSet_finite ht).subset hS_sub
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [Set.ncard_empty, Nat.cast_zero]
    positivity
  · let ms : Finset ℕ := hS_fin.toFinset.image Prod.snd
    have hms_ne : ms.Nonempty := by
      obtain ⟨x, hx⟩ := hne
      exact ⟨x.2, Finset.mem_image_of_mem Prod.snd (hS_fin.mem_toFinset.mpr hx)⟩
    set m₁ := ms.min' hms_ne
    set m₂ := ms.max' hms_ne
    obtain ⟨x₁, hx₁_fin, hx₁_m⟩ := Finset.mem_image.mp (Finset.min'_mem ms hms_ne)
    obtain ⟨x₂, hx₂_fin, hx₂_m⟩ := Finset.mem_image.mp (Finset.max'_mem ms hms_ne)
    change x₁.2 = m₁ at hx₁_m
    change x₂.2 = m₂ at hx₂_m
    have hx₁ : x₁ ∈ S := hS_fin.mem_toFinset.mp hx₁_fin
    have hx₂ : x₂ ∈ S := hS_fin.mem_toFinset.mp hx₂_fin
    have hm₁₂ : m₁ ≤ m₂ := Finset.min'_le ms m₂ (Finset.max'_mem ms hms_ne)
    have hcard_le : S.ncard ≤ m₂ - m₁ + 1 := by
      have hmaps : ∀ x ∈ S, x.2 ∈ (Finset.Icc m₁ m₂ : Set ℕ) := by
        intro x hx
        rw [Finset.mem_coe, Finset.mem_Icc]
        have hx_ms : x.2 ∈ ms := Finset.mem_image_of_mem Prod.snd (hS_fin.mem_toFinset.mpr hx)
        exact ⟨Finset.min'_le ms x.2 hx_ms, Finset.le_max' ms x.2 hx_ms⟩
      have hle := Set.ncard_le_ncard_of_injOn Prod.snd hmaps
        (Set.InjOn.mono hS_sub (injOn_snd_leftHalfSet ht)) (Finset.finite_toSet _)
      rw [Set.ncard_coe_finset, Nat.card_Icc] at hle
      omega
    have hm₁_ge2 : 2 ≤ m₁ := by rw [← hx₁_m]; exact (hS_m x₁ hx₁).1
    have hm₂_le : (m₂ : ℝ) ≤ C * Real.sqrt (Real.log (t : ℝ)) := by
      rw [← hx₂_m]; exact (hS_m x₂ hx₂).2
    have hm₁_le : (m₁ : ℝ) ≤ C * Real.sqrt (Real.log (t : ℝ)) := by
      rw [← hx₁_m]; exact (hS_m x₁ hx₁).2
    have hm₂p : m₂ < p := by
      have : (m₂ : ℝ) < (p : ℝ) := lt_of_le_of_lt hm₂_le hCp
      exact_mod_cast this
    have hm₂p' : m₂ < p' := by
      have : (m₂ : ℝ) < (p' : ℝ) := lt_of_le_of_lt hm₂_le hCp'
      exact_mod_cast this
    have hcr := two_large_prime_powers_crammed (n₁ := x₁.1) (n₂ := x₂.1) hm₁_ge2 hm₁₂
      (by rw [← hx₁_m]; exact (hS_sub hx₁).2) (by rw [← hx₂_m]; exact (hS_sub hx₂).2)
      (by rw [← hx₁_m]; exact (hS_sub hx₁).1) (by rw [← hx₂_m]; exact (hS_sub hx₂).1)
      hp hp' hpp' hm₂p hm₂p' hdvd hdvd'
      (by rw [← hx₂_m]; exact hprod x₁ hx₁ x₂ hx₂)
    have hprod_le : ((m₁ * m₂ : ℕ) : ℝ) ≤ C ^ 2 * Real.log (t : ℝ) := by
      push_cast
      calc (m₁ : ℝ) * (m₂ : ℝ)
          ≤ (C * Real.sqrt (Real.log (t : ℝ))) * (C * Real.sqrt (Real.log (t : ℝ))) :=
            mul_le_mul hm₁_le hm₂_le (Nat.cast_nonneg _) (by positivity)
        _ = C ^ 2 * (Real.sqrt (Real.log (t : ℝ)) * Real.sqrt (Real.log (t : ℝ))) := by ring
        _ = C ^ 2 * Real.log (t : ℝ) := by rw [Real.mul_self_sqrt hL_pos.le]
    have hm₁₂_pos : (0 : ℝ) < ((m₁ * m₂ : ℕ) : ℝ) := by
      exact_mod_cast (by nlinarith : 0 < m₁ * m₂)
    have hlog_le : Real.log ((m₁ * m₂ : ℕ) : ℝ) ≤ Real.log (C ^ 2 * Real.log (t : ℝ)) :=
      Real.log_le_log hm₁₂_pos hprod_le
    have hdiff_lt : ((m₂ : ℝ) - (m₁ : ℝ)) * Real.log (t : ℝ) <
        (C ^ 2 * Real.log (t : ℝ)) * Real.log (C ^ 2 * Real.log (t : ℝ)) := by
      calc ((m₂ : ℝ) - (m₁ : ℝ)) * Real.log (t : ℝ)
          < (m₁ : ℝ) * (m₂ : ℝ) * Real.log ((m₁ * m₂ : ℕ) : ℝ) := hcr.2.1
        _ ≤ (C ^ 2 * Real.log (t : ℝ)) * Real.log (C ^ 2 * Real.log (t : ℝ)) := by
          have h1 : (m₁ : ℝ) * (m₂ : ℝ) ≤ C ^ 2 * Real.log (t : ℝ) := by
            simpa only [Nat.cast_mul] using hprod_le
          exact mul_le_mul h1 hlog_le (Real.log_nonneg (by
            have : 4 ≤ m₁ * m₂ := by nlinarith
            exact_mod_cast (show 1 ≤ m₁ * m₂ by omega))) (by positivity)
    have hdiff_bound : (m₂ : ℝ) - (m₁ : ℝ) ≤ C ^ 2 * Real.log (C ^ 2 * Real.log (t : ℝ)) := by
      have : ((m₂ : ℝ) - (m₁ : ℝ)) * Real.log (t : ℝ) ≤
          (C ^ 2 * Real.log (C ^ 2 * Real.log (t : ℝ))) * Real.log (t : ℝ) := by linarith
      exact le_of_mul_le_mul_right this hL_pos
    have hcardR : (S.ncard : ℝ) ≤ ((m₂ - m₁ + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hm₁₂] at hcardR
    linarith

/-! ## Section 5: Gram Hadamard Inequality and Lemma V -/

/-- Positive semidefiniteness and Hadamard determinant inequality for real Gram matrices:
for any `M : Matrix (Fin k) (Fin h) ℝ`,
`0 ≤ (Mᵀ * M).det` and `(Mᵀ * M).det ≤ ∏ j : Fin h, ∑ i : Fin k, (M i j) ^ 2`. -/
theorem gram_det_nonneg_and_hadamard {k : ℕ} :
    ∀ {h : ℕ} (M : Matrix (Fin k) (Fin h) ℝ),
      0 ≤ (Mᵀ * M).det ∧ (Mᵀ * M).det ≤ ∏ j : Fin h, ∑ i : Fin k, (M i j) ^ 2
  | 0, M => by
    simp only [Matrix.det_isEmpty, Finset.univ_eq_empty, Finset.prod_empty, zero_le_one,
      le_refl, and_self]
  | h + 1, M => by
    let A : Matrix (Fin k) (Fin h) ℝ := fun i j => M i j.castSucc
    let v : Fin k → ℝ := fun i => M i (Fin.last h)
    have hprod_split :
        ∏ j : Fin (h + 1), ∑ i : Fin k, (M i j) ^ 2 =
          (∏ j : Fin h, ∑ i : Fin k, (A i j) ^ 2) * ∑ i : Fin k, (v i) ^ 2 :=
      Fin.prod_univ_castSucc (fun j => ∑ i : Fin k, (M i j) ^ 2)
    by_cases hG : (Aᵀ * A).det = 0
    · obtain ⟨x, hx_ne, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hG
      have hAx_sq : ∑ i : Fin k, (A.mulVec x i) ^ 2 = 0 := by
        have h1 : ∑ i : Fin k, (A.mulVec x i) ^ 2 = (A.mulVec x) ⬝ᵥ (A.mulVec x) := by
          simp only [dotProduct, sq]
        rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.mulVec_mulVec, hx0, zero_dotProduct]
      have hAx : A.mulVec x = 0 := by
        ext i
        have hi : (A.mulVec x i) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i' _ => sq_nonneg _).mp hAx_sq i (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp hi
      let x' : Fin (h + 1) → ℝ := Fin.snoc x 0
      have hx'_ne : x' ≠ 0 := by
        intro h0
        apply hx_ne
        ext j
        have := congr_fun h0 j.castSucc
        simpa only [x', Fin.snoc_castSucc, Pi.zero_apply] using this
      have hMx' : M.mulVec x' = 0 := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        rw [Fin.sum_univ_castSucc]
        simp only [x', Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]
        exact congr_fun hAx i
      have hMMx' : (Mᵀ * M).mulVec x' = 0 := by
        rw [← Matrix.mulVec_mulVec, hMx', Matrix.mulVec_zero]
      have hdet0 : (Mᵀ * M).det = 0 :=
        Matrix.exists_mulVec_eq_zero_iff.mp ⟨x', hx'_ne, hMMx'⟩
      rw [hdet0]
      exact ⟨le_rfl, Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _⟩
    · have hIH := gram_det_nonneg_and_hadamard A
      let G : Matrix (Fin h) (Fin h) ℝ := Aᵀ * A
      have hG_unit : IsUnit G.det := isUnit_iff_ne_zero.mpr hG
      have hG_inv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hG_unit
      let w : Fin h → ℝ := G⁻¹.mulVec (Aᵀ.mulVec v)
      let r : Fin k → ℝ := v - A.mulVec w
      have hAr : Aᵀ.mulVec r = 0 := by
        simp only [r, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
        change Aᵀ.mulVec v - G.mulVec (G⁻¹.mulVec (Aᵀ.mulVec v)) = 0
        rw [Matrix.mulVec_mulVec, hG_inv, Matrix.one_mulVec, sub_self]
      let E : Matrix (Fin (h + 1)) (Fin (h + 1)) ℝ := fun a b =>
        if a = b then 1
        else if hlt : a.1 < h ∧ b = Fin.last h then -w ⟨a.1, hlt.1⟩
        else 0
      have hE_tri : E.BlockTriangular id := by
        intro a b hab
        change b < a at hab
        have hne : a ≠ b := hab.ne'
        have hbl : b ≠ Fin.last h := by
          intro hb
          rw [hb] at hab
          exact not_lt_of_ge (Fin.le_last a) hab
        simp only [E, hne, hbl, and_false, ↓reduceIte, ↓reduceDIte]
      have hE_det : E.det = 1 := by
        rw [Matrix.det_of_isUpperTriangular hE_tri]
        have hdiag : ∀ i : Fin (h + 1), E i i = 1 := fun i => by simp only [E, ↓reduceIte]
        simp only [hdiag, Finset.prod_const_one]
      let M' : Matrix (Fin k) (Fin (h + 1)) ℝ := M * E
      have hM'_cast : ∀ (i : Fin k) (j : Fin h), M' i j.castSucc = A i j := by
        intro i j
        simp only [M', Matrix.mul_apply]
        rw [Finset.sum_eq_single j.castSucc]
        · simp only [E, ↓reduceIte, mul_one]; rfl
        · intro a _ hne
          have hjl : j.castSucc ≠ Fin.last h := Fin.castSucc_ne_last j
          simp only [E, hne, hjl, and_false, ↓reduceIte, ↓reduceDIte, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hM'_last : ∀ i : Fin k, M' i (Fin.last h) = r i := by
        intro i
        simp only [M', Matrix.mul_apply]
        rw [Fin.sum_univ_castSucc]
        have hlast : E (Fin.last h) (Fin.last h) = 1 := by simp only [E, ↓reduceIte]
        have hcast : ∀ j : Fin h, E j.castSucc (Fin.last h) = -w j := by
          intro j
          have hne : j.castSucc ≠ Fin.last h := Fin.castSucc_ne_last j
          dsimp only [E]
          rw [if_neg hne, dif_pos ⟨j.2, rfl⟩]
          congr 1
        simp only [hlast, hcast, mul_one, mul_neg, Finset.sum_neg_distrib]
        change -(∑ j : Fin h, A i j * w j) + v i = v i - ∑ j : Fin h, A i j * w j
        ring
      let H : Matrix (Fin (h + 1)) (Fin (h + 1)) ℝ := M'ᵀ * M'
      have hH_det : H.det = (Mᵀ * M).det := by
        have hH_eq : H = Eᵀ * (Mᵀ * M) * E := by
          simp only [H, M', Matrix.transpose_mul, Matrix.mul_assoc]
        rw [hH_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hE_det, one_mul, mul_one]
      have hH_last_row : ∀ j : Fin h, H (Fin.last h) j.castSucc = 0 := by
        intro j
        simp only [H, Matrix.mul_apply, Matrix.transpose_apply, hM'_last, hM'_cast]
        have h0 := congr_fun hAr j
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at h0
        simpa only [mul_comm] using h0
      have hH_last_diag : H (Fin.last h) (Fin.last h) = ∑ i : Fin k, (r i) ^ 2 := by
        simp only [H, Matrix.mul_apply, Matrix.transpose_apply, hM'_last, sq]
      have hH_sub : H.submatrix (Fin.last h).succAbove (Fin.last h).succAbove = Aᵀ * A := by
        ext j₁ j₂
        simp only [Matrix.submatrix_apply, Fin.succAbove_last, H, Matrix.mul_apply,
          Matrix.transpose_apply, hM'_cast]
      have hH_det_eq : H.det = (∑ i : Fin k, (r i) ^ 2) * (Aᵀ * A).det := by
        rw [Matrix.det_succ_row H (Fin.last h), Fin.sum_univ_castSucc]
        have hzeros : ∑ j : Fin h,
            (-1 : ℝ) ^ ((Fin.last h : ℕ) + (j.castSucc : ℕ)) * H (Fin.last h) j.castSucc *
              (H.submatrix (Fin.last h).succAbove j.castSucc.succAbove).det = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [hH_last_row j, mul_zero, zero_mul]
        rw [hzeros, zero_add, hH_last_diag, hH_sub]
        have hsign : (-1 : ℝ) ^ ((Fin.last h : ℕ) + (Fin.last h : ℕ)) = 1 := by
          rw [← two_mul, pow_mul]
          norm_num
        rw [hsign, one_mul]
      have hr_sq_nn : 0 ≤ ∑ i : Fin k, (r i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hr_le_v : ∑ i : Fin k, (r i) ^ 2 ≤ ∑ i : Fin k, (v i) ^ 2 := by
        have hcross : ∑ i : Fin k, r i * (A.mulVec w i) = 0 := by
          have h1 : ∑ i : Fin k, r i * (A.mulVec w i) = r ⬝ᵥ (A.mulVec w) := rfl
          rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAr, zero_dotProduct]
        have hpyth :
            ∑ i : Fin k, (v i) ^ 2 =
              (∑ i : Fin k, (r i) ^ 2) + 2 * (∑ i : Fin k, r i * (A.mulVec w i)) +
                ∑ i : Fin k, (A.mulVec w i) ^ 2 := by
          have hv_eq : ∀ i : Fin k, (v i) ^ 2 =
              (r i) ^ 2 + 2 * (r i * (A.mulVec w i)) + (A.mulVec w i) ^ 2 := by
            intro i
            have : v i = r i + A.mulVec w i := by simp only [r, Pi.sub_apply]; ring
            rw [this]; ring
          simp_rw [hv_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hAw_nn : 0 ≤ ∑ i : Fin k, (A.mulVec w i) ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith
      rw [← hH_det, hH_det_eq, hprod_split]
      refine ⟨mul_nonneg hr_sq_nn hIH.1, ?_⟩
      calc (∑ i : Fin k, (r i) ^ 2) * (Aᵀ * A).det
          = (Aᵀ * A).det * ∑ i : Fin k, (r i) ^ 2 := mul_comm _ _
        _ ≤ (∏ j : Fin h, ∑ i : Fin k, (A i j) ^ 2) * ∑ i : Fin k, (v i) ^ 2 :=
            mul_le_mul hIH.2 hr_le_v hr_sq_nn
              (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Positive integrality of the Gram determinant for linearly independent integer columns:
if the columns of `U : Matrix (Fin k) (Fin h) ℤ` are `ℚ`-linearly independent, then
`1 ≤ (Uᵀ * U).det`. -/
theorem one_le_gram_det_of_linearIndependent {k h : ℕ} (U : Matrix (Fin k) (Fin h) ℤ)
    (hli : LinearIndependent ℚ (fun l : Fin h => fun i : Fin k => (U i l : ℚ))) :
    1 ≤ (Uᵀ * U).det := by
  have hdet_ne : (Uᵀ * U).det ≠ 0 := by
    intro h0
    let UQ : Matrix (Fin k) (Fin h) ℚ := U.map (Int.cast : ℤ → ℚ)
    have hQ0 : (UQᵀ * UQ).det = 0 := by
      have hmap : UQᵀ * UQ = (Int.castRingHom ℚ).mapMatrix (Uᵀ * U) := by
        ext a b
        simp only [UQ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
          RingHom.mapMatrix_apply, eq_intCast, Int.cast_sum, Int.cast_mul]
      rw [hmap, ← RingHom.map_det (Int.castRingHom ℚ) (Uᵀ * U), h0, map_zero]
    obtain ⟨x, hx_ne, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hQ0
    have hsq : ∑ i : Fin k, (UQ.mulVec x i) ^ 2 = 0 := by
      have h1 : ∑ i : Fin k, (UQ.mulVec x i) ^ 2 = (UQ.mulVec x) ⬝ᵥ (UQ.mulVec x) := by
        simp only [dotProduct, sq]
      rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, hx0, zero_dotProduct]
    have hUx : UQ.mulVec x = 0 := by
      ext i
      have hi : (UQ.mulVec x i) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i' _ => sq_nonneg _).mp hsq i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hi
    have hlin : ∑ l : Fin h, x l • (fun i : Fin k => (U i l : ℚ)) = 0 := by
      ext i
      have hi := congr_fun hUx i
      simp only [Matrix.mulVec, dotProduct, UQ, Matrix.map_apply, Pi.zero_apply] at hi
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm, Pi.zero_apply] using hi
    have hx_zero := (Fintype.linearIndependent_iff.mp hli) x hlin
    exact hx_ne (funext hx_zero)
  have hdet_nn : (0 : ℤ) ≤ (Uᵀ * U).det := by
    let UR : Matrix (Fin k) (Fin h) ℝ := U.map (Int.cast : ℤ → ℝ)
    have hR : ((Uᵀ * U).det : ℝ) = (URᵀ * UR).det := by
      have hmap : URᵀ * UR = (Int.castRingHom ℝ).mapMatrix (Uᵀ * U) := by
        ext a b
        simp only [UR, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
          RingHom.mapMatrix_apply, eq_intCast, Int.cast_sum, Int.cast_mul]
      rw [hmap, ← RingHom.map_det (Int.castRingHom ℝ) (Uᵀ * U)]
      rfl
    have hR_nn : (0 : ℝ) ≤ ((Uᵀ * U).det : ℝ) := hR ▸ (gram_det_nonneg_and_hadamard UR).1
    exact_mod_cast hR_nn
  omega

/-- **Lemma V (`prod_prime_pow_le_gram_hadamard`)**: If `qs : Fin h → ℕ` (`1 ≤ h`, `qs l > 0`)
satisfy `ns i ≤ n_max` and `ns i % qs l ≤ M_rem` for all `i : Fin k` and `l : Fin h`, and the
quotient vectors `u_l i = ns i / qs l` are `ℚ`-linearly independent, then
`∏ l : Fin h, (qs l : ℝ) ≤ √k * n_max * (√k * M_rem) ^ (h - 1)`. -/
theorem prod_prime_pow_le_gram_hadamard {k h : ℕ} (hh : 1 ≤ h)
    (ns : Fin k → ℕ) (qs : Fin h → ℕ) (n_max M_rem : ℕ)
    (hmax : ∀ i : Fin k, ns i ≤ n_max)
    (hrem : ∀ l : Fin h, ∀ i : Fin k, ns i % qs l ≤ M_rem)
    (hli : LinearIndependent ℚ (fun l : Fin h => fun i : Fin k => ((ns i / qs l : ℕ) : ℚ))) :
    ∏ l : Fin h, (qs l : ℝ) ≤
      Real.sqrt (k : ℝ) * (n_max : ℝ) * (Real.sqrt (k : ℝ) * (M_rem : ℝ)) ^ (h - 1) := by
  let U : Matrix (Fin k) (Fin h) ℤ := fun i l => ((ns i / qs l : ℕ) : ℤ)
  have hU_ge1 : (1 : ℝ) ≤ ((Uᵀ * U).det : ℝ) := by
    exact_mod_cast one_le_gram_det_of_linearIndependent U hli
  let UR : Matrix (Fin k) (Fin h) ℝ := U.map (Int.cast : ℤ → ℝ)
  have hUR_det : (URᵀ * UR).det = ((Uᵀ * U).det : ℝ) := by
    have hmap : URᵀ * UR = (Int.castRingHom ℝ).mapMatrix (Uᵀ * U) := by
      ext a b
      simp only [UR, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
        RingHom.mapMatrix_apply, eq_intCast, Int.cast_sum, Int.cast_mul]
    rw [hmap, ← RingHom.map_det (Int.castRingHom ℝ) (Uᵀ * U)]
    rfl
  let D : Matrix (Fin h) (Fin h) ℝ := Matrix.diagonal (fun l => (qs l : ℝ))
  let V : Matrix (Fin k) (Fin h) ℝ := UR * D
  have hV_entry : ∀ i l, V i l = (ns i : ℝ) - ((ns i % qs l : ℕ) : ℝ) := by
    intro i l
    simp only [V, D, Matrix.mul_diagonal]
    change ((ns i / qs l : ℕ) : ℝ) * (qs l : ℝ) = (ns i : ℝ) - ((ns i % qs l : ℕ) : ℝ)
    have hdm : ((ns i / qs l : ℕ) : ℝ) * (qs l : ℝ) + ((ns i % qs l : ℕ) : ℝ) = (ns i : ℝ) := by
      have hnat : (ns i / qs l) * qs l + ns i % qs l = ns i := by
        rw [mul_comm]; exact Nat.div_add_mod (ns i) (qs l)
      exact_mod_cast hnat
    linarith
  let l0 : Fin h := ⟨0, hh⟩
  let E : Matrix (Fin h) (Fin h) ℝ := fun a b =>
    if a = b then 1 else if a = l0 then -1 else 0
  have hE_tri : E.BlockTriangular id := by
    intro a b hab
    change b < a at hab
    have hne : a ≠ b := hab.ne'
    have ha0 : a ≠ l0 := by
      intro ha
      rw [ha] at hab
      exact Nat.not_lt_zero b.1 hab
    simp only [E, hne, ha0, ↓reduceIte]
  have hE_det : E.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hE_tri]
    have hdiag : ∀ i : Fin h, E i i = 1 := fun i => by simp only [E, ↓reduceIte]
    simp only [hdiag, Finset.prod_const_one]
  let W : Matrix (Fin k) (Fin h) ℝ := V * E
  have hW_det : (Wᵀ * W).det = (∏ l : Fin h, (qs l : ℝ)) ^ 2 * (URᵀ * UR).det := by
    have hWeq : Wᵀ * W = Eᵀ * (Dᵀ * (URᵀ * UR) * D) * E := by
      simp only [W, V, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hWeq, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, Matrix.det_transpose, hE_det, one_mul, mul_one,
      Matrix.det_diagonal]
    ring
  have hW_l0 : ∀ i : Fin k, W i l0 = V i l0 := by
    intro i
    simp only [W, Matrix.mul_apply]
    rw [Finset.sum_eq_single l0]
    · simp only [E, ↓reduceIte, mul_one]
    · intro a _ hne
      simp only [E, hne, ↓reduceIte, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hW_ne : ∀ (i : Fin k) (l : Fin h), l ≠ l0 → W i l = V i l - V i l0 := by
    intro i l hne
    simp only [W, Matrix.mul_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ l⟩)]
    have hrest :
        ∑ a ∈ (Finset.univ.erase l0).erase l, V i a * E a l = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have hal : a ≠ l := (Finset.mem_erase.mp ha).1
      have ha0 : a ≠ l0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
      simp only [E, hal, ha0, ↓reduceIte, mul_zero]
    have hEl0 : E l0 l = -1 := by simp only [E, hne.symm, ↓reduceIte]
    have hEll : E l l = 1 := by simp only [E, ↓reduceIte]
    rw [hrest, hEl0, hEll]
    ring
  have hcol0 : ∑ i : Fin k, (W i l0) ^ 2 ≤ (k : ℝ) * (n_max : ℝ) ^ 2 := by
    calc ∑ i : Fin k, (W i l0) ^ 2
        ≤ ∑ _i : Fin k, (n_max : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hW_l0 i, hV_entry i l0]
          have hnn : 0 ≤ (ns i : ℝ) - ((ns i % qs l0 : ℕ) : ℝ) := by
            have : ns i % qs l0 ≤ ns i := Nat.mod_le _ _
            have hcast : ((ns i % qs l0 : ℕ) : ℝ) ≤ (ns i : ℝ) := by exact_mod_cast this
            linarith
          have hle : (ns i : ℝ) - ((ns i % qs l0 : ℕ) : ℝ) ≤ (n_max : ℝ) := by
            have h1 : (ns i : ℝ) ≤ (n_max : ℝ) := by exact_mod_cast hmax i
            linarith [Nat.cast_nonneg (α := ℝ) (ns i % qs l0)]
          nlinarith
      _ = (k : ℝ) * (n_max : ℝ) ^ 2 := by simp only [Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
  have hcol_ne : ∀ l : Fin h, l ≠ l0 → ∑ i : Fin k, (W i l) ^ 2 ≤ (k : ℝ) * (M_rem : ℝ) ^ 2 := by
    intro l hne
    calc ∑ i : Fin k, (W i l) ^ 2
        ≤ ∑ _i : Fin k, (M_rem : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hW_ne i l hne, hV_entry i l, hV_entry i l0]
          have h1 : ((ns i % qs l0 : ℕ) : ℝ) ≤ (M_rem : ℝ) := by exact_mod_cast hrem l0 i
          have h2 : ((ns i % qs l : ℕ) : ℝ) ≤ (M_rem : ℝ) := by exact_mod_cast hrem l i
          have h3 : (0 : ℝ) ≤ ((ns i % qs l0 : ℕ) : ℝ) := Nat.cast_nonneg _
          have h4 : (0 : ℝ) ≤ ((ns i % qs l : ℕ) : ℝ) := Nat.cast_nonneg _
          have habs : |((ns i : ℝ) - ((ns i % qs l : ℕ) : ℝ)) -
              ((ns i : ℝ) - ((ns i % qs l0 : ℕ) : ℝ))| ≤ (M_rem : ℝ) := by
            rw [abs_le]
            constructor <;> linarith
          nlinarith [sq_abs (((ns i : ℝ) - ((ns i % qs l : ℕ) : ℝ)) -
            ((ns i : ℝ) - ((ns i % qs l0 : ℕ) : ℝ)))]
      _ = (k : ℝ) * (M_rem : ℝ) ^ 2 := by simp only [Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
  have hprod_le :
      ∏ l : Fin h, ∑ i : Fin k, (W i l) ^ 2 ≤
        ((k : ℝ) * (n_max : ℝ) ^ 2) * ((k : ℝ) * (M_rem : ℝ) ^ 2) ^ (h - 1) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l0)]
    refine mul_le_mul hcol0 ?_
      (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    calc ∏ l ∈ Finset.univ.erase l0, ∑ i : Fin k, (W i l) ^ 2
        ≤ ∏ _l ∈ Finset.univ.erase l0, ((k : ℝ) * (M_rem : ℝ) ^ 2) := by
          refine Finset.prod_le_prod
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) fun l hl => ?_
          exact hcol_ne l (Finset.mem_erase.mp hl).1
      _ = ((k : ℝ) * (M_rem : ℝ) ^ 2) ^ (h - 1) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ l0),
            Finset.card_univ, Fintype.card_fin]
  have hsq_le :
      (∏ l : Fin h, (qs l : ℝ)) ^ 2 ≤
        (Real.sqrt (k : ℝ) * (n_max : ℝ) * (Real.sqrt (k : ℝ) * (M_rem : ℝ)) ^ (h - 1)) ^ 2 := by
    have hrhs :
        (Real.sqrt (k : ℝ) * (n_max : ℝ) * (Real.sqrt (k : ℝ) * (M_rem : ℝ)) ^ (h - 1)) ^ 2 =
          ((k : ℝ) * (n_max : ℝ) ^ 2) * ((k : ℝ) * (M_rem : ℝ) ^ 2) ^ (h - 1) := by
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm (h - 1) 2, pow_mul, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg k)]
    rw [hrhs]
    calc (∏ l : Fin h, (qs l : ℝ)) ^ 2
        = (∏ l : Fin h, (qs l : ℝ)) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (∏ l : Fin h, (qs l : ℝ)) ^ 2 * (URᵀ * UR).det :=
          mul_le_mul_of_nonneg_left (hUR_det ▸ hU_ge1) (sq_nonneg _)
      _ = (Wᵀ * W).det := hW_det.symm
      _ ≤ ∏ l : Fin h, ∑ i : Fin k, (W i l) ^ 2 := (gram_det_nonneg_and_hadamard W).2
      _ ≤ ((k : ℝ) * (n_max : ℝ) ^ 2) * ((k : ℝ) * (M_rem : ℝ) ^ 2) ^ (h - 1) := hprod_le
  have h1 := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _),
    Real.sqrt_sq (by positivity)] at h1

/-! ## Section 6: Elementary Pigeonhole Siegel Lemma and Lemma S -/

private lemma siegel_orthog_of_finrank_le_half {k ρ M_rem : ℕ}
    (hk : 1 ≤ k) (hM : 1 ≤ M_rem) (hρ : 2 * ρ ≤ k)
    (vs : Fin ρ → Fin k → ℕ) (hvs : ∀ j i, vs j i ≤ M_rem) :
    ∃ c : Fin k → ℤ,
      c ≠ 0 ∧
      (∀ i : Fin k, |c i| ≤ ((k * M_rem : ℕ) : ℤ)) ∧
      (∀ j : Fin ρ, ∑ i : Fin k, c i * (vs j i : ℤ) = 0) := by
  set B := k * M_rem
  have hB : 1 ≤ B := Nat.mul_pos hk hM
  let Φ : (Fin k → Fin (B + 1)) → (Fin ρ → Fin (k * M_rem * B + 1)) := fun x j =>
    ⟨∑ i : Fin k, (x i : ℕ) * vs j i, by
      have hle : ∑ i : Fin k, (x i : ℕ) * vs j i ≤ ∑ _i : Fin k, B * M_rem := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact Nat.mul_le_mul (Nat.lt_succ_iff.mp (x i).2) (hvs j i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
      have heq : k * (B * M_rem) = k * M_rem * B := by ring
      omega⟩
  have hcard_lt :
      Fintype.card (Fin ρ → Fin (k * M_rem * B + 1)) <
        Fintype.card (Fin k → Fin (B + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    change (B * B + 1) ^ ρ < (B + 1) ^ k
    rcases Nat.eq_zero_or_pos ρ with rfl | hρ_pos
    · rw [pow_zero]
      calc 1 < 2 := by omega
        _ ≤ B + 1 := by omega
        _ = (B + 1) ^ 1 := (pow_one _).symm
        _ ≤ (B + 1) ^ k := Nat.pow_le_pow_right (by omega) hk
    · have hbase : B * B + 1 < (B + 1) ^ 2 := by nlinarith
      calc (B * B + 1) ^ ρ
          < ((B + 1) ^ 2) ^ ρ := Nat.pow_lt_pow_left hbase hρ_pos.ne'
        _ = (B + 1) ^ (2 * ρ) := (pow_mul (B + 1) 2 ρ).symm
        _ ≤ (B + 1) ^ k := Nat.pow_le_pow_right (by omega) hρ
  obtain ⟨x, y, hxy_ne, hΦ_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt Φ hcard_lt
  refine ⟨fun i => ((x i : ℕ) : ℤ) - ((y i : ℕ) : ℤ), ?_, ?_, ?_⟩
  · intro hc0
    apply hxy_ne
    ext i
    have hi : ((x i : ℕ) : ℤ) - ((y i : ℕ) : ℤ) = 0 := congr_fun hc0 i
    exact_mod_cast sub_eq_zero.mp hi
  · intro i
    dsimp only
    rw [abs_le]
    have hx := Nat.lt_succ_iff.mp (x i).2
    have hy := Nat.lt_succ_iff.mp (y i).2
    omega
  · intro j
    have hval : ∑ i : Fin k, (x i : ℕ) * vs j i = ∑ i : Fin k, (y i : ℕ) * vs j i :=
      congr_arg Fin.val (congr_fun hΦ_eq j)
    have hZ : (∑ i : Fin k, ((x i : ℕ) : ℤ) * (vs j i : ℤ)) =
        ∑ i : Fin k, ((y i : ℕ) : ℤ) * (vs j i : ℤ) := by exact_mod_cast hval
    have hsub :
        ∑ i : Fin k, (((x i : ℕ) : ℤ) - ((y i : ℕ) : ℤ)) * (vs j i : ℤ) =
          (∑ i : Fin k, ((x i : ℕ) : ℤ) * (vs j i : ℤ)) -
            ∑ i : Fin k, ((y i : ℕ) : ℤ) * (vs j i : ℤ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsub, hZ, sub_self]

private lemma tail_sum_le_of_separated {k H : ℕ} (ns : Fin k → ℕ)
    (hsep : ∀ (i : ℕ) (hi : i + 1 < k), H * ns ⟨i + 1, hi⟩ ≤ ns ⟨i, by omega⟩)
    (i₀ : Fin k) :
    (H - 1) * (∑ i ∈ Finset.univ.filter (i₀ < ·), ns i) ≤ ns i₀ := by
  set T := Finset.univ.filter (i₀ < ·)
  set S := Finset.univ.filter (i₀ ≤ ·)
  have hH_mul : H * ∑ i ∈ T, ns i ≤ ∑ j ∈ S, ns j := by
    rw [Finset.mul_sum]
    let f : Fin k → Fin k := fun i => ⟨i.1 - 1, by omega⟩
    have hmaps : ∀ i ∈ T, f i ∈ S := by
      intro i hi
      simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      change i₀.1 ≤ i.1 - 1
      change i₀.1 < i.1 at hi
      omega
    have hinj : Set.InjOn f T := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have ha' : i₀.1 < a.1 := ha
      have hb' : i₀.1 < b.1 := hb
      have hval : a.1 - 1 = b.1 - 1 := congr_arg Fin.val hab
      exact Fin.ext (by omega)
    calc ∑ i ∈ T, H * ns i
        ≤ ∑ i ∈ T, ns (f i) := by
          refine Finset.sum_le_sum fun i hi => ?_
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hi' : i₀.1 < i.1 := hi
          have hlt : (i.1 - 1) + 1 < k := by omega
          have hstep := hsep (i.1 - 1) hlt
          have h1 : (⟨(i.1 - 1) + 1, hlt⟩ : Fin k) = i := Fin.ext (by dsimp only; omega)
          have h2 : (⟨i.1 - 1, by omega⟩ : Fin k) = f i := rfl
          rw [h1, h2] at hstep
          exact hstep
      _ = ∑ j ∈ T.image f, ns j := (Finset.sum_image hinj).symm
      _ ≤ ∑ j ∈ S, ns j := by
          refine Finset.sum_le_sum_of_subset fun j hj => ?_
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
          exact hmaps i hi
  have hS_split : ∑ j ∈ S, ns j = ns i₀ + ∑ i ∈ T, ns i := by
    have hEq : S = insert i₀ T := by
      ext j
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact le_iff_eq_or_lt.trans (or_congr eq_comm Iff.rfl)
    have hnot : i₀ ∉ T := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl, not_false_eq_true]
    rw [hEq, Finset.sum_insert hnot]
  rw [hS_split] at hH_mul
  rcases Nat.eq_zero_or_pos H with rfl | hH_pos
  · simp only [Nat.zero_sub, zero_mul, Nat.zero_le]
  · have hsub : (H - 1) * (∑ i ∈ T, ns i) + ∑ i ∈ T, ns i = H * (∑ i ∈ T, ns i) := by
      have : (H - 1) + 1 = H := by omega
      calc (H - 1) * (∑ i ∈ T, ns i) + ∑ i ∈ T, ns i
          = ((H - 1) + 1) * (∑ i ∈ T, ns i) := by ring
        _ = H * (∑ i ∈ T, ns i) := by rw [this]
    omega

private lemma total_sum_le_two_mul_head_of_separated {k H : ℕ} (hk : 1 ≤ k) (hH : 2 ≤ H)
    (ns : Fin k → ℕ)
    (hsep : ∀ (i : ℕ) (hi : i + 1 < k), H * ns ⟨i + 1, hi⟩ ≤ ns ⟨i, by omega⟩) :
    ∑ i : Fin k, ns i ≤ 2 * ns ⟨0, hk⟩ := by
  let i0 : Fin k := ⟨0, hk⟩
  have htail := tail_sum_le_of_separated ns hsep i0
  have hsplit : ∑ i : Fin k, ns i = ns i0 + ∑ i ∈ Finset.univ.filter (i0 < ·), ns i := by
    have hEq : (Finset.univ : Finset (Fin k)) = insert i0 (Finset.univ.filter (i0 < ·)) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · exact Or.inl (Fin.ext hj0)
      · exact Or.inr hjpos
    have hnot : i0 ∉ Finset.univ.filter (i0 < ·) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl, not_false_eq_true]
    conv_lhs => rw [hEq, Finset.sum_insert hnot]
  have htail_le : ∑ i ∈ Finset.univ.filter (i0 < ·), ns i ≤ ns i0 := by
    have h1 : 1 ≤ H - 1 := by omega
    calc ∑ i ∈ Finset.univ.filter (i0 < ·), ns i
        = 1 * ∑ i ∈ Finset.univ.filter (i0 < ·), ns i := (one_mul _).symm
      _ ≤ (H - 1) * ∑ i ∈ Finset.univ.filter (i0 < ·), ns i :=
          Nat.mul_le_mul_right _ h1
      _ ≤ ns i0 := htail
  linarith only [hsplit, htail_le]

/-- **Lemma S (`rank_ge_half_of_separated`)**: For an `H`-separated family `ns : Fin k → ℕ`
(`1 ≤ k`, `∀ i, 1 ≤ ns i`, `H ≥ k * M_rem + 2`, `1 ≤ M_rem`) and pairwise coprime moduli `Q'`
with `ns i % q ≤ M_rem` and `2 * k * M_rem * ns 0 < ∏ q ∈ Q', q`, the `ℚ`-linear span of the
residue vectors `{J_q : q ∈ Q'}` has `Module.finrank ≥ k / 2 + 1`. -/
theorem rank_ge_half_of_separated {k M_rem H : ℕ}
    (hk : 1 ≤ k) (hM : 1 ≤ M_rem) (hH : k * M_rem + 2 ≤ H)
    (ns : Fin k → ℕ) (hns_pos : ∀ i : Fin k, 1 ≤ ns i)
    (hsep : ∀ (i : ℕ) (hi : i + 1 < k), H * ns ⟨i + 1, hi⟩ ≤ ns ⟨i, by omega⟩)
    (Q' : Finset ℕ)
    (hcop : ∀ q₁ ∈ Q', ∀ q₂ ∈ Q', q₁ ≠ q₂ → Nat.Coprime q₁ q₂)
    (hrem : ∀ q ∈ Q', ∀ i : Fin k, ns i % q ≤ M_rem)
    (hprod : 2 * k * M_rem * ns ⟨0, hk⟩ < ∏ q ∈ Q', q) :
    k / 2 + 1 ≤
      Module.finrank ℚ
        (Submodule.span ℚ
          ((Q' : Set ℕ).image (fun q => fun i : Fin k => ((ns i % q : ℕ) : ℚ)))) := by
  let S : Set (Fin k → ℚ) :=
    (Q' : Set ℕ).image (fun q => fun i : Fin k => ((ns i % q : ℕ) : ℚ))
  let W : Submodule ℚ (Fin k → ℚ) := Submodule.span ℚ S
  by_contra hlt
  change ¬ (k / 2 + 1 ≤ Module.finrank ℚ W) at hlt
  have hρ : 2 * Module.finrank ℚ W ≤ k := by omega
  set ρ := Module.finrank ℚ W
  obtain ⟨T, hTS, hspanT, hliT⟩ := exists_linearIndependent ℚ S
  have hS_fin : S.Finite := Q'.finite_toSet.image _
  have hT_fin : T.Finite := hS_fin.subset hTS
  let _ : Fintype T := hT_fin.fintype
  have hcardT : Fintype.card T = ρ := by
    have h1 := finrank_span_eq_card hliT
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hspanT] at h1
    exact h1.symm
  let e : Fin ρ ≃ T := (Fintype.equivFinOfCardEq hcardT).symm
  have hq_ex : ∀ j : Fin ρ, ∃ q ∈ Q',
      (e j : Fin k → ℚ) = fun i : Fin k => ((ns i % q : ℕ) : ℚ) := by
    intro j
    have hmem : (e j : Fin k → ℚ) ∈ S := hTS (e j).2
    obtain ⟨q, hq, hEq⟩ := hmem
    exact ⟨q, hq, hEq.symm⟩
  choose qs hqs_mem hqs_eq using hq_ex
  obtain ⟨c, hc_ne, hc_bd, hc_orth⟩ :=
    siegel_orthog_of_finrank_le_half hk hM hρ (fun j i => ns i % qs j)
      (fun j i => hrem (qs j) (hqs_mem j) i)
  let φ : (Fin k → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun v => ∑ i : Fin k, (c i : ℚ) * v i
      map_add' := fun u v => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring }
  have hT_ker : T ⊆ (LinearMap.ker φ : Set (Fin k → ℚ)) := by
    intro v hv
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    let j : Fin ρ := e.symm ⟨v, hv⟩
    have hv_eq : v = (e j : Fin k → ℚ) := by
      simp only [j, Equiv.apply_symm_apply]
    rw [hv_eq, hqs_eq j]
    change ∑ i : Fin k, (c i : ℚ) * ((ns i % qs j : ℕ) : ℚ) = 0
    have hcast : ((∑ i : Fin k, c i * ((ns i % qs j : ℕ) : ℤ) : ℤ) : ℚ) = 0 := by
      exact_mod_cast hc_orth j
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hcast
  have hW_ker : W ≤ LinearMap.ker φ := by
    dsimp only [W]
    rw [← hspanT]
    exact Submodule.span_le.mpr hT_ker
  have horth_all : ∀ q ∈ Q', ∑ i : Fin k, c i * ((ns i % q : ℕ) : ℤ) = 0 := by
    intro q hq
    have hmemW : (fun i : Fin k => ((ns i % q : ℕ) : ℚ)) ∈ W :=
      Submodule.subset_span ⟨q, hq, rfl⟩
    have h0 : φ (fun i : Fin k => ((ns i % q : ℕ) : ℚ)) = 0 := hW_ker hmemW
    change ∑ i : Fin k, (c i : ℚ) * ((ns i % q : ℕ) : ℚ) = 0 at h0
    have hcast : ((∑ i : Fin k, c i * ((ns i % q : ℕ) : ℤ) : ℤ) : ℚ) = (0 : ℤ) := by
      simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_zero] using h0
    exact Int.cast_injective hcast
  have hdvd : (∏ q ∈ Q', (q : ℤ)) ∣ ∑ i : Fin k, c i * (ns i : ℤ) :=
    prod_dvd_dot_of_orthog ns c Q' hcop horth_all
  have hsum_le : ∑ i : Fin k, ns i ≤ 2 * ns ⟨0, hk⟩ :=
    total_sum_le_two_mul_head_of_separated hk (by omega) ns hsep
  have hdot_abs :
      |∑ i : Fin k, c i * (ns i : ℤ)| ≤ ((2 * k * M_rem * ns ⟨0, hk⟩ : ℕ) : ℤ) := by
    calc |∑ i : Fin k, c i * (ns i : ℤ)|
        ≤ ∑ i : Fin k, |c i * (ns i : ℤ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin k, |c i| * (ns i : ℤ) := by
          refine Finset.sum_congr rfl fun i _ => by rw [abs_mul, Nat.abs_cast]
      _ ≤ ∑ i : Fin k, ((k * M_rem : ℕ) : ℤ) * (ns i : ℤ) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc_bd i) (Nat.cast_nonneg _)
      _ = ((k * M_rem : ℕ) : ℤ) * ∑ i : Fin k, (ns i : ℤ) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((k * M_rem : ℕ) : ℤ) * ((2 * ns ⟨0, hk⟩ : ℕ) : ℤ) := by
          have hcast : (∑ i : Fin k, (ns i : ℤ)) ≤ ((2 * ns ⟨0, hk⟩ : ℕ) : ℤ) := by
            exact_mod_cast hsum_le
          exact mul_le_mul_of_nonneg_left hcast (Nat.cast_nonneg _)
      _ = ((2 * k * M_rem * ns ⟨0, hk⟩ : ℕ) : ℤ) := by push_cast; ring
  have hdot_zero : ∑ i : Fin k, c i * (ns i : ℤ) = 0 := by
    by_contra hne
    have hle : (∏ q ∈ Q', (q : ℤ)) ≤ |∑ i : Fin k, c i * (ns i : ℤ)| :=
      int_le_abs_of_dvd hne hdvd
    have hltZ : ((2 * k * M_rem * ns ⟨0, hk⟩ : ℕ) : ℤ) < ∏ q ∈ Q', (q : ℤ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast hprod
    linarith
  have hex_nz : ∃ i : ℕ, ∃ hi : i < k, c ⟨i, hi⟩ ≠ 0 := by
    by_contra hall
    apply hc_ne
    ext ⟨i, hi⟩
    by_contra hci
    exact hall ⟨i, hi, hci⟩
  let i₀_nat : ℕ := Nat.find hex_nz
  obtain ⟨hi₀_lt, hci₀_ne⟩ := Nat.find_spec hex_nz
  let i₀ : Fin k := ⟨i₀_nat, hi₀_lt⟩
  have hbefore : ∀ i : Fin k, i < i₀ → c i = 0 := by
    intro i hi
    by_contra hci
    exact Nat.find_min hex_nz hi ⟨i.2, hci⟩
  have hsplit_dot :
      c i₀ * (ns i₀ : ℤ) + ∑ i ∈ Finset.univ.filter (i₀ < ·), c i * (ns i : ℤ) = 0 := by
    rw [← hdot_zero]
    symm
    calc ∑ i : Fin k, c i * (ns i : ℤ)
        = ∑ i ∈ Finset.univ.filter (i₀ ≤ ·), c i * (ns i : ℤ) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hnot => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
          rw [hbefore i hnot, zero_mul]
      _ = c i₀ * (ns i₀ : ℤ) + ∑ i ∈ Finset.univ.filter (i₀ < ·), c i * (ns i : ℤ) := by
          have hEq : Finset.univ.filter (i₀ ≤ ·) = insert i₀ (Finset.univ.filter (i₀ < ·)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            exact le_iff_eq_or_lt.trans (or_congr eq_comm Iff.rfl)
          have hnot : i₀ ∉ Finset.univ.filter (i₀ < ·) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl, not_false_eq_true]
          rw [hEq, Finset.sum_insert hnot]
  have hns_le_tail :
      (ns i₀ : ℤ) ≤ ((k * M_rem : ℕ) : ℤ) * ∑ i ∈ Finset.univ.filter (i₀ < ·), (ns i : ℤ) := by
    have hci₀_ge1 : (1 : ℤ) ≤ |c i₀| := Int.one_le_abs hci₀_ne
    have hlead : (ns i₀ : ℤ) ≤ |c i₀ * (ns i₀ : ℤ)| := by
      rw [abs_mul, Nat.abs_cast]
      nlinarith [Nat.cast_nonneg (α := ℤ) (ns i₀)]
    have heq_neg : c i₀ * (ns i₀ : ℤ) = -∑ i ∈ Finset.univ.filter (i₀ < ·), c i * (ns i : ℤ) := by
      linarith
    calc (ns i₀ : ℤ)
        ≤ |c i₀ * (ns i₀ : ℤ)| := hlead
      _ = |∑ i ∈ Finset.univ.filter (i₀ < ·), c i * (ns i : ℤ)| := by rw [heq_neg, abs_neg]
      _ ≤ ∑ i ∈ Finset.univ.filter (i₀ < ·), |c i * (ns i : ℤ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.univ.filter (i₀ < ·), |c i| * (ns i : ℤ) := by
          refine Finset.sum_congr rfl fun i _ => by rw [abs_mul, Nat.abs_cast]
      _ ≤ ∑ i ∈ Finset.univ.filter (i₀ < ·), ((k * M_rem : ℕ) : ℤ) * (ns i : ℤ) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc_bd i) (Nat.cast_nonneg _)
      _ = ((k * M_rem : ℕ) : ℤ) * ∑ i ∈ Finset.univ.filter (i₀ < ·), (ns i : ℤ) :=
          (Finset.mul_sum _ _ _).symm
  have htail_nat : ns i₀ ≤ (k * M_rem) * ∑ i ∈ Finset.univ.filter (i₀ < ·), ns i := by
    exact_mod_cast hns_le_tail
  have hsep_tail := tail_sum_le_of_separated ns hsep i₀
  have hcontra : (H - 1) * ns i₀ ≤ (k * M_rem) * ns i₀ := by
    calc (H - 1) * ns i₀
        ≤ (H - 1) * ((k * M_rem) * ∑ i ∈ Finset.univ.filter (i₀ < ·), ns i) :=
          Nat.mul_le_mul_left (H - 1) htail_nat
      _ = (k * M_rem) * ((H - 1) * ∑ i ∈ Finset.univ.filter (i₀ < ·), ns i) := by ring
      _ ≤ (k * M_rem) * ns i₀ := Nat.mul_le_mul_left (k * M_rem) hsep_tail
  have hH_le : H - 1 ≤ k * M_rem := Nat.le_of_mul_le_mul_right hcontra (hns_pos i₀)
  omega

/-! ## Section 7: Theorem S, Consecutive Separation, and Theorem D -/

private lemma le_head_of_separated {k H : ℕ} (hk : 1 ≤ k) (hH : 1 ≤ H) (ns : Fin k → ℕ)
    (hsep : ∀ (i : ℕ) (hi : i + 1 < k), H * ns ⟨i + 1, hi⟩ ≤ ns ⟨i, by omega⟩) :
    ∀ i : Fin k, ns i ≤ ns ⟨0, hk⟩ := by
  intro ⟨i, hi⟩
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    have hstep := hsep i hi
    have h1 : ns ⟨i + 1, hi⟩ ≤ H * ns ⟨i + 1, hi⟩ := Nat.le_mul_of_pos_left _ hH
    exact (h1.trans hstep).trans (ih (by omega))

private lemma exists_linIndep_quot_of_separated {k M_rem H : ℕ}
    (hk : 2 ≤ k) (hM : 1 ≤ M_rem) (hH : k * M_rem + 2 ≤ H)
    (ns : Fin k → ℕ) (hns_pos : ∀ i : Fin k, 1 ≤ ns i)
    (hsep : ∀ (i : ℕ) (hi : i + 1 < k), H * ns ⟨i + 1, hi⟩ ≤ ns ⟨i, by omega⟩)
    (Q' : Finset ℕ)
    (hcop : ∀ q₁ ∈ Q', ∀ q₂ ∈ Q', q₁ ≠ q₂ → Nat.Coprime q₁ q₂)
    (hrem : ∀ q ∈ Q', ∀ i : Fin k, ns i % q ≤ M_rem)
    (hprod : 2 * k * M_rem * ns ⟨0, by omega⟩ < ∏ q ∈ Q', q) :
    ∃ qs : Fin (k / 2) → ℕ,
      (∀ l : Fin (k / 2), qs l ∈ Q') ∧
      LinearIndependent ℚ (fun l : Fin (k / 2) => fun i : Fin k => ((ns i / qs l : ℕ) : ℚ)) := by
  have hk1 : 1 ≤ k := by omega
  have hrankJ := rank_ge_half_of_separated hk1 hM hH ns hns_pos hsep Q' hcop hrem hprod
  let S_J : Set (Fin k → ℚ) :=
    (Q' : Set ℕ).image (fun q => fun i : Fin k => ((ns i % q : ℕ) : ℚ))
  let S_U : Set (Fin k → ℚ) :=
    (Q' : Set ℕ).image (fun q => fun i : Fin k => ((ns i / q : ℕ) : ℚ))
  let W_J : Submodule ℚ (Fin k → ℚ) := Submodule.span ℚ S_J
  let W_U : Submodule ℚ (Fin k → ℚ) := Submodule.span ℚ S_U
  let n_vec : Fin k → ℚ := fun i => (ns i : ℚ)
  have hle_sup : W_J ≤ (Submodule.span ℚ ({n_vec} : Set (Fin k → ℚ))) ⊔ W_U := by
    refine Submodule.span_le.mpr ?_
    rintro v ⟨q, hq, rfl⟩
    have hv_eq :
        (fun i : Fin k => ((ns i % q : ℕ) : ℚ)) =
          n_vec + (-(q : ℚ)) • (fun i : Fin k => ((ns i / q : ℕ) : ℚ)) := by
      ext i
      simp only [n_vec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hdm : (q : ℚ) * ((ns i / q : ℕ) : ℚ) + ((ns i % q : ℕ) : ℚ) = (ns i : ℚ) := by
        exact_mod_cast Nat.div_add_mod (ns i) q
      linarith
    rw [SetLike.mem_coe]
    dsimp only
    rw [hv_eq]
    refine Submodule.add_mem_sup (Submodule.mem_span_singleton_self n_vec) ?_
    exact Submodule.smul_mem W_U (-(q : ℚ)) (Submodule.subset_span ⟨q, hq, rfl⟩)
  have hn_ne : n_vec ≠ 0 := by
    intro h0
    have h1 := congr_fun h0 ⟨0, hk1⟩
    simp only [n_vec, Pi.zero_apply, Nat.cast_eq_zero] at h1
    have := hns_pos ⟨0, hk1⟩
    omega
  have hfin_sup :
      Module.finrank ℚ W_J ≤ 1 + Module.finrank ℚ W_U := by
    have h1 := Submodule.finrank_mono hle_sup
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span ℚ ({n_vec} : Set (Fin k → ℚ))) W_U
    have h3 : Module.finrank ℚ (Submodule.span ℚ ({n_vec} : Set (Fin k → ℚ))) = 1 :=
      finrank_span_singleton hn_ne
    omega
  have hrankU : k / 2 ≤ Module.finrank ℚ W_U := by
    change k / 2 + 1 ≤ Module.finrank ℚ W_J at hrankJ
    omega
  obtain ⟨T, hTS, hspanT, hliT⟩ := exists_linearIndependent ℚ S_U
  have hT_fin : T.Finite := (Q'.finite_toSet.image _).subset hTS
  let _ : Fintype T := hT_fin.fintype
  have hcardT : Module.finrank ℚ W_U = Fintype.card T := by
    have h1 := finrank_span_eq_card hliT
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hspanT] at h1
    exact h1
  have hcard_ge : k / 2 ≤ Fintype.card T := hcardT ▸ hrankU
  let e : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  let f : Fin (k / 2) → T := fun l => e (Fin.castLE hcard_ge l)
  have hf_inj : Function.Injective f := e.injective.comp (Fin.castLE_injective hcard_ge)
  have hq_ex : ∀ l : Fin (k / 2), ∃ q ∈ Q',
      (f l : Fin k → ℚ) = fun i : Fin k => ((ns i / q : ℕ) : ℚ) := by
    intro l
    obtain ⟨q, hq, hEq⟩ := hTS (f l).2
    exact ⟨q, hq, hEq.symm⟩
  choose qs hqs_mem hqs_eq using hq_ex
  refine ⟨qs, hqs_mem, ?_⟩
  have hli_f : LinearIndependent ℚ (fun l : Fin (k / 2) => (f l : Fin k → ℚ)) :=
    hliT.comp f hf_inj
  have hfun_eq : (fun l : Fin (k / 2) => fun i : Fin k => ((ns i / qs l : ℕ) : ℚ)) =
      (fun l : Fin (k / 2) => (f l : Fin k → ℚ)) := by
    ext l i
    exact (congr_fun (hqs_eq l) i).symm
  rw [hfun_eq]
  exact hli_f

open Classical in
/-- Threshold form of **Theorem S**: if an `H`-separated family (`2 ≤ k`, `H ≥ k * M_rem + 2`)
violates `∏_{q ∈ Q, q > Y} q ≤ 2 * k * M_rem * ns 0`, then
`Y ^ (k / 2) < √k * ns 0 * (√k * M_rem) ^ (k / 2 - 1)`. -/
theorem bulk_power_smoothness_threshold {k M_rem H : ℕ}
    (hk : 2 ≤ k) (hM : 1 ≤ M_rem) (hH : k * M_rem + 2 ≤ H)
    (ns : Fin k → ℕ) (hns_pos : ∀ i : Fin k, 1 ≤ ns i)
    (hsep : ∀ (i : ℕ) (hi : i + 1 < k), H * ns ⟨i + 1, hi⟩ ≤ ns ⟨i, by omega⟩)
    (Q : Finset ℕ)
    (hcop : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → Nat.Coprime q₁ q₂)
    (hrem : ∀ q ∈ Q, ∀ i : Fin k, ns i % q ≤ M_rem)
    {Y : ℝ} (hY0 : 0 ≤ Y)
    (hgt : 2 * k * M_rem * ns ⟨0, by omega⟩ < ∏ q ∈ Q.filter (fun q : ℕ => Y < (q : ℝ)), q) :
    Y ^ (k / 2) <
      Real.sqrt (k : ℝ) * (ns ⟨0, by omega⟩ : ℝ) *
        (Real.sqrt (k : ℝ) * (M_rem : ℝ)) ^ (k / 2 - 1) := by
  set Q' := Q.filter (fun q : ℕ => Y < (q : ℝ))
  have hcop' : ∀ q₁ ∈ Q', ∀ q₂ ∈ Q', q₁ ≠ q₂ → Nat.Coprime q₁ q₂ := fun q₁ hq₁ q₂ hq₂ hne =>
    hcop q₁ (Finset.mem_filter.mp hq₁).1 q₂ (Finset.mem_filter.mp hq₂).1 hne
  have hrem' : ∀ q ∈ Q', ∀ i : Fin k, ns i % q ≤ M_rem := fun q hq i =>
    hrem q (Finset.mem_filter.mp hq).1 i
  obtain ⟨qs, hqs_mem, hli⟩ :=
    exists_linIndep_quot_of_separated hk hM hH ns hns_pos hsep Q' hcop' hrem' hgt
  have hh : 1 ≤ k / 2 := by omega
  have hY_lt_prod : Y ^ (k / 2) < ∏ l : Fin (k / 2), (qs l : ℝ) := by
    rcases eq_or_lt_of_le hY0 with rfl | hY_pos
    · rw [zero_pow (by omega)]
      refine Finset.prod_pos fun l _ => ?_
      exact (Finset.mem_filter.mp (hqs_mem l)).2
    · have hpow : Y ^ (k / 2) = ∏ _l : Fin (k / 2), Y := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hpow]
      have hne : (Finset.univ : Finset (Fin (k / 2))).Nonempty :=
        ⟨⟨0, hh⟩, Finset.mem_univ _⟩
      refine Finset.prod_lt_prod_of_nonempty (fun _ _ => hY_pos) (fun l _ => ?_) hne
      exact (Finset.mem_filter.mp (hqs_mem l)).2
  have hmax : ∀ i : Fin k, ns i ≤ ns ⟨0, by omega⟩ :=
    le_head_of_separated (by omega) (by omega) ns hsep
  have hV := prod_prime_pow_le_gram_hadamard hh ns qs (ns ⟨0, by omega⟩) M_rem hmax
    (fun l i => hrem' (qs l) (hqs_mem l) i) hli
  exact lt_of_lt_of_le hY_lt_prod hV

open Classical in
/-- **Theorem S (`bulk_power_smoothness`)**: For an `H`-separated family `ns : Fin k → ℕ`
(`2 ≤ k`, `1 ≤ M_rem`, `H ≥ k * M_rem + 2`) and pairwise coprime `Q` with `ns i % q ≤ M_rem`,
setting `Y* := √k * M_rem * (ns 0 / M_rem) ^ (1 / ⌊k / 2⌋)`, we have
`∏_{q ∈ Q, q > Y*} q ≤ 2 * k * M_rem * ns 0`. -/
theorem bulk_power_smoothness {k M_rem H : ℕ}
    (hk : 2 ≤ k) (hM : 1 ≤ M_rem) (hH : k * M_rem + 2 ≤ H)
    (ns : Fin k → ℕ) (hns_pos : ∀ i : Fin k, 1 ≤ ns i)
    (hsep : ∀ (i : ℕ) (hi : i + 1 < k), H * ns ⟨i + 1, hi⟩ ≤ ns ⟨i, by omega⟩)
    (Q : Finset ℕ)
    (hcop : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → Nat.Coprime q₁ q₂)
    (hrem : ∀ q ∈ Q, ∀ i : Fin k, ns i % q ≤ M_rem) :
    let Ystar : ℝ :=
      Real.sqrt (k : ℝ) * (M_rem : ℝ) *
        ((ns ⟨0, by omega⟩ : ℝ) / (M_rem : ℝ)) ^ (((k / 2 : ℕ) : ℝ)⁻¹)
    ∏ q ∈ Q.filter (fun q : ℕ => Ystar < (q : ℝ)), q ≤ 2 * k * M_rem * ns ⟨0, by omega⟩ := by
  intro Ystar
  by_contra hnot
  have hgt : 2 * k * M_rem * ns ⟨0, by omega⟩ <
      ∏ q ∈ Q.filter (fun q : ℕ => Ystar < (q : ℝ)), q := Nat.lt_of_not_le hnot
  have hY0 : 0 ≤ Ystar := by positivity
  have hlt := bulk_power_smoothness_threshold hk hM hH ns hns_pos hsep Q hcop hrem hY0 hgt
  have hh_pos : (0 : ℝ) < ((k / 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k / 2 by omega)
  have hM_pos : (0 : ℝ) < (M_rem : ℝ) := by positivity
  have hYpow :
      Ystar ^ (k / 2) =
        Real.sqrt (k : ℝ) * (ns ⟨0, by omega⟩ : ℝ) *
          (Real.sqrt (k : ℝ) * (M_rem : ℝ)) ^ (k / 2 - 1) := by
    dsimp only [Ystar]
    rw [mul_pow]
    have hrpow_cancel :
        (((ns ⟨0, by omega⟩ : ℝ) / (M_rem : ℝ)) ^ (((k / 2 : ℕ) : ℝ)⁻¹)) ^ (k / 2) =
          (ns ⟨0, by omega⟩ : ℝ) / (M_rem : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        inv_mul_cancel₀ hh_pos.ne', Real.rpow_one]
    rw [hrpow_cancel]
    have hsplit : k / 2 = (k / 2 - 1) + 1 := by omega
    conv_lhs => rw [hsplit, pow_succ]
    field_simp [hM_pos.ne']
  linarith

private lemma pow_div_factorial_le_exp (m : ℕ) :
    (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m) (m + 1)
  have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
  exact (Finset.single_le_sum (fun _ _ => by positivity) hmem).trans hsum

/-- Elementary upper-tail log bound from `C(n, m) = t ≤ (e * n / m) ^ m`:
`log t / m - 1 ≤ log (n / m)`. -/
theorem log_div_ge_log_choose_div_sub_one {n m t : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hchoose : n.choose m = t) :
    Real.log (t : ℝ) / (m : ℝ) - 1 ≤ Real.log ((n : ℝ) / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by
    exact_mod_cast (hchoose ▸ Nat.choose_pos hmn : 0 < t)
  have hfac_bound := pow_div_factorial_le_exp m
  have ht_le : (t : ℝ) ≤ (Real.exp 1 * ((n : ℝ) / (m : ℝ))) ^ m := by
    have h1 : (t : ℝ) ≤ (n : ℝ) ^ m / (m.factorial : ℝ) :=
      hchoose ▸ choose_le_pow_div_factorial n m
    have h2 : (n : ℝ) ^ m / (m.factorial : ℝ) ≤
        ((n : ℝ) / (m : ℝ)) ^ m * Real.exp (m : ℝ) := by
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hm_pos m)]
      calc (n : ℝ) ^ m / (m.factorial : ℝ) * (m : ℝ) ^ m
          = (n : ℝ) ^ m * ((m : ℝ) ^ m / (m.factorial : ℝ)) := by ring
        _ ≤ (n : ℝ) ^ m * Real.exp (m : ℝ) :=
            mul_le_mul_of_nonneg_left hfac_bound (by positivity)
    have h3 : ((n : ℝ) / (m : ℝ)) ^ m * Real.exp (m : ℝ) =
        (Real.exp 1 * ((n : ℝ) / (m : ℝ))) ^ m := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_one, mul_comm]
    exact (h1.trans h2).trans h3.le
  have hlog := Real.log_le_log ht_pos ht_le
  rw [Real.log_pow, Real.log_mul (Real.exp_pos 1).ne' (div_pos hn_pos hm_pos).ne',
    Real.log_exp] at hlog
  rw [sub_le_iff_le_add, div_le_iff₀ hm_pos]
  linarith

private lemma neg_two_mul_le_log_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -2 * x ≤ Real.log (1 - x) := by
  have h1x : 0 < 1 - x := by linarith
  have hinv_le : 1 / (1 - x) ≤ Real.exp (2 * x) := by
    have h1 : 1 / (1 - x) ≤ 1 + 2 * x := by
      rw [div_le_iff₀ h1x]
      nlinarith
    have h2 : 1 + 2 * x ≤ Real.exp (2 * x) := by
      linarith [Real.add_one_le_exp (2 * x)]
    exact h1.trans h2
  have hlog := Real.log_le_log (by positivity) hinv_le
  rw [one_div, Real.log_inv, Real.log_exp] at hlog
  linarith

/-- Consecutive left-half solution separation: for two left-half solutions `(n, m)` and `(n', m')`
to `C(n, m) = t = C(n', m')` with `2 ≤ m < m'`, we have
`log (n / n') ≥ log t / (m * m') - 1 / m - 2 * (m + 1) / n'`
and `log (n / n') ≥ log t / (m * m') - 1 / m - 2 * exp (1 - log t / m')`. -/
theorem consecutive_solution_log_ratio_ge {t n m n' m' : ℕ}
    (hm : 2 ≤ m) (hmm' : m < m')
    (h2m : 2 * m ≤ n) (h2m' : 2 * m' ≤ n')
    (h1 : n.choose m = t) (h2 : n'.choose m' = t) :
    Real.log (t : ℝ) / ((m : ℝ) * (m' : ℝ)) - 1 / (m : ℝ) -
        2 * ((m + 1 : ℕ) : ℝ) / (n' : ℝ) ≤ Real.log ((n : ℝ) / (n' : ℝ)) ∧
    Real.log (t : ℝ) / ((m : ℝ) * (m' : ℝ)) - 1 / (m : ℝ) -
        2 * Real.exp (1 - Real.log (t : ℝ) / (m' : ℝ)) ≤ Real.log ((n : ℝ) / (n' : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast (show 0 < m' by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn'_pos : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast (show 0 < n' by omega)
  have hnm'_pos : (0 : ℝ) < ((n' - m : ℕ) : ℝ) := by exact_mod_cast (show 0 < n' - m by omega)
  have hchoose_le : n'.choose (m + 1) ≤ n.choose m := by
    rw [h1, ← h2]
    rcases eq_or_lt_of_le (show m + 1 ≤ m' by omega) with heq | hlt
    · rw [heq]
    · exact (choose_strictMono_right_half hlt h2m').le
  have hstep1 : ((n' - m : ℕ) : ℝ) * (n'.choose m : ℝ) ≤
      ((m + 1 : ℕ) : ℝ) * (n.choose m : ℝ) := by
    have hnat : n'.choose m * (n' - m) ≤ n.choose m * (m + 1) := by
      rw [← Nat.choose_succ_right_eq n' m]
      exact Nat.mul_le_mul_right (m + 1) hchoose_le
    have hcast : ((n'.choose m * (n' - m) : ℕ) : ℝ) ≤ ((n.choose m * (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast ⊢
    linarith
  have hch'_pos : (0 : ℝ) < (n'.choose m : ℝ) := by
    exact_mod_cast Nat.choose_pos (show m ≤ n' by omega)
  have hratio_ch : (n.choose m : ℝ) / (n'.choose m : ℝ) ≤
      ((n : ℝ) / ((n' - m : ℕ) : ℝ)) ^ m := by
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    have hdesc1 : (m.factorial : ℝ) * (n.choose m : ℝ) =
        ∏ j ∈ Finset.range m, ((n - j : ℕ) : ℝ) := by
      have h := Nat.descFactorial_eq_factorial_mul_choose n m
      rw [Nat.descFactorial_eq_prod_range] at h
      exact_mod_cast h.symm
    have hdesc2 : (m.factorial : ℝ) * (n'.choose m : ℝ) =
        ∏ j ∈ Finset.range m, ((n' - j : ℕ) : ℝ) := by
      have h := Nat.descFactorial_eq_factorial_mul_choose n' m
      rw [Nat.descFactorial_eq_prod_range] at h
      exact_mod_cast h.symm
    calc (n.choose m : ℝ) / (n'.choose m : ℝ)
        = ((m.factorial : ℝ) * (n.choose m : ℝ)) / ((m.factorial : ℝ) * (n'.choose m : ℝ)) := by
            rw [mul_div_mul_left _ _ hfac_pos.ne']
      _ = (∏ j ∈ Finset.range m, ((n - j : ℕ) : ℝ)) /
            (∏ j ∈ Finset.range m, ((n' - j : ℕ) : ℝ)) := by rw [hdesc1, hdesc2]
      _ = ∏ j ∈ Finset.range m, (((n - j : ℕ) : ℝ) / ((n' - j : ℕ) : ℝ)) := by
            rw [Finset.prod_div_distrib]
      _ ≤ ∏ _j ∈ Finset.range m, ((n : ℝ) / ((n' - m : ℕ) : ℝ)) := by
            refine Finset.prod_le_prod (fun _ _ => by positivity) fun j hj => ?_
            have hj_lt : j < m := Finset.mem_range.mp hj
            have hnum : ((n - j : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n j
            have hden : ((n' - m : ℕ) : ℝ) ≤ ((n' - j : ℕ) : ℝ) := by
              exact_mod_cast (show n' - m ≤ n' - j by omega)
            exact div_le_div₀ (Nat.cast_nonneg n) hnum hnm'_pos hden
      _ = ((n : ℝ) / ((n' - m : ℕ) : ℝ)) ^ m := by
            rw [Finset.prod_const, Finset.card_range]
  have hchain :
      ((n' - m : ℕ) : ℝ) / (m' : ℝ) ≤ ((n : ℝ) / ((n' - m : ℕ) : ℝ)) ^ m := by
    have h1' : ((n' - m : ℕ) : ℝ) / (m' : ℝ) ≤ ((n' - m : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ (m' : ℝ) := by exact_mod_cast (show m + 1 ≤ m' by omega)
      exact div_le_div_of_nonneg_left hnm'_pos.le hm1_pos hm1_le
    have h2' : ((n' - m : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ (n.choose m : ℝ) / (n'.choose m : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hch'_pos]
      linarith
    exact h1'.trans (h2'.trans hratio_ch)
  have hsub_eq : ((n' - m : ℕ) : ℝ) = (n' : ℝ) * (1 - (m : ℝ) / (n' : ℝ)) := by
    rw [Nat.cast_sub (show m ≤ n' by omega)]
    field_simp [hn'_pos.ne']
  have h1mx_pos : 0 < 1 - (m : ℝ) / (n' : ℝ) := by
    have : (m : ℝ) / (n' : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hn'_pos]
      have : 2 * (m : ℝ) ≤ (n' : ℝ) := by exact_mod_cast (show 2 * m ≤ n' by omega)
      linarith
    linarith
  have hpow_ineq :
      ((n' : ℝ) / (m' : ℝ)) * (1 - (m : ℝ) / (n' : ℝ)) ^ (m + 1) ≤
        ((n : ℝ) / (n' : ℝ)) ^ m := by
    rw [hsub_eq] at hchain
    have hrhs_eq :
        ((n : ℝ) / ((n' : ℝ) * (1 - (m : ℝ) / (n' : ℝ)))) ^ m =
          ((n : ℝ) / (n' : ℝ)) ^ m / (1 - (m : ℝ) / (n' : ℝ)) ^ m := by
      rw [div_mul_eq_div_div, div_pow]
    rw [hrhs_eq, le_div_iff₀ (pow_pos h1mx_pos m)] at hchain
    calc ((n' : ℝ) / (m' : ℝ)) * (1 - (m : ℝ) / (n' : ℝ)) ^ (m + 1)
        = (n' : ℝ) * (1 - (m : ℝ) / (n' : ℝ)) / (m' : ℝ) *
            (1 - (m : ℝ) / (n' : ℝ)) ^ m := by rw [pow_succ]; ring
      _ ≤ ((n : ℝ) / (n' : ℝ)) ^ m := hchain
  have hlog_ineq := Real.log_le_log (by positivity) hpow_ineq
  rw [Real.log_mul (div_pos hn'_pos hm'_pos).ne' (pow_pos h1mx_pos (m + 1)).ne',
    Real.log_pow, Real.log_pow] at hlog_ineq
  have hlog_n'm' := log_div_ge_log_choose_div_sub_one (by omega : 1 ≤ m') (by omega : m' ≤ n') h2
  have hlog_1mx : -2 * ((m : ℝ) / (n' : ℝ)) ≤ Real.log (1 - (m : ℝ) / (n' : ℝ)) := by
    refine neg_two_mul_le_log_one_sub (by positivity) ?_
    rw [div_le_iff₀ hn'_pos]
    have : 2 * (m : ℝ) ≤ (n' : ℝ) := by exact_mod_cast (show 2 * m ≤ n' by omega)
    linarith
  have hm_mul_log :
      Real.log (t : ℝ) / (m' : ℝ) - 1 - 2 * ((m + 1 : ℕ) : ℝ) * ((m : ℝ) / (n' : ℝ)) ≤
        (m : ℝ) * Real.log ((n : ℝ) / (n' : ℝ)) := by
    have hmul :
        ((m + 1 : ℕ) : ℝ) * (-2 * ((m : ℝ) / (n' : ℝ))) ≤
          ((m + 1 : ℕ) : ℝ) * Real.log (1 - (m : ℝ) / (n' : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_1mx (Nat.cast_nonneg _)
    linarith
  have hpart1 :
      Real.log (t : ℝ) / ((m : ℝ) * (m' : ℝ)) - 1 / (m : ℝ) -
        2 * ((m + 1 : ℕ) : ℝ) / (n' : ℝ) ≤ Real.log ((n : ℝ) / (n' : ℝ)) := by
    have hdiv := div_le_div_of_nonneg_right hm_mul_log hm_pos.le
    rw [mul_div_cancel_left₀ _ hm_pos.ne'] at hdiv
    have hlhs :
        (Real.log (t : ℝ) / (m' : ℝ) - 1 - 2 * ((m + 1 : ℕ) : ℝ) * ((m : ℝ) / (n' : ℝ))) /
            (m : ℝ) =
          Real.log (t : ℝ) / ((m : ℝ) * (m' : ℝ)) - 1 / (m : ℝ) -
            2 * ((m + 1 : ℕ) : ℝ) / (n' : ℝ) := by
      field_simp [hm_pos.ne', hm'_pos.ne', hn'_pos.ne']
    linarith
  have hpart2 :
      Real.log (t : ℝ) / ((m : ℝ) * (m' : ℝ)) - 1 / (m : ℝ) -
        2 * Real.exp (1 - Real.log (t : ℝ) / (m' : ℝ)) ≤ Real.log ((n : ℝ) / (n' : ℝ)) := by
    have hexp_n' : (m' : ℝ) * Real.exp (Real.log (t : ℝ) / (m' : ℝ) - 1) ≤ (n' : ℝ) := by
      have h := Real.exp_le_exp.mpr hlog_n'm'
      rw [Real.exp_log (div_pos hn'_pos hm'_pos), le_div_iff₀ hm'_pos] at h
      linarith
    have hterm :
        2 * ((m + 1 : ℕ) : ℝ) / (n' : ℝ) ≤ 2 * Real.exp (1 - Real.log (t : ℝ) / (m' : ℝ)) := by
      have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ (m' : ℝ) := by exact_mod_cast (show m + 1 ≤ m' by omega)
      calc 2 * ((m + 1 : ℕ) : ℝ) / (n' : ℝ)
          ≤ 2 * (m' : ℝ) / (n' : ℝ) := by gcongr
        _ ≤ 2 * (m' : ℝ) / ((m' : ℝ) * Real.exp (Real.log (t : ℝ) / (m' : ℝ) - 1)) := by
            gcongr
        _ = 2 / Real.exp (Real.log (t : ℝ) / (m' : ℝ) - 1) := by
            rw [mul_comm (2 : ℝ) (m' : ℝ), mul_div_mul_left _ _ hm'_pos.ne']
        _ = 2 * Real.exp (1 - Real.log (t : ℝ) / (m' : ℝ)) := by
            rw [div_eq_mul_inv, ← Real.exp_neg]
            congr 2; ring
    linarith
  exact ⟨hpart1, hpart2⟩

private lemma log_ratio_ge_mul_of_step {r : ℕ} (ns : Fin r → ℕ)
    (hpos : ∀ i : Fin r, 1 ≤ ns i) {η : ℝ}
    (hsep : ∀ (i : ℕ) (hi : i + 1 < r),
      η ≤ Real.log ((ns ⟨i, by omega⟩ : ℝ) / (ns ⟨i + 1, hi⟩ : ℝ))) :
    ∀ (d a : ℕ) (had : a + d < r),
      (d : ℝ) * η ≤ Real.log ((ns ⟨a, by omega⟩ : ℝ) / (ns ⟨a + d, had⟩ : ℝ))
  | 0, a, had => by
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have h0 : (ns ⟨a, had⟩ : ℝ) ≠ 0 := by exact_mod_cast (show ns ⟨a, had⟩ ≠ 0 by
      have := hpos ⟨a, had⟩; omega)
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
/-- **Theorem D (`bulk_smoothness_dichotomy`)**: For any family of `r ≥ 2` left-half solutions
`(ns, ms)` to `C(n, m) = t` with strictly increasing columns `2 ≤ ms i`, consecutive log-ratio
gap `≥ η > 0`, and threshold `Y > √r * m_r`, at least one of the following holds:
- **(E1)** `∏_{q ∈ Q, q > Y} q ≤ 2 * r * m_r * n_1` (bulk `Y`-power-smoothness), or
- **(E2)** `r ≤ ⌈log(r * m_r) / η⌉ * max(3, 1 + 2 * log(n_1 / (m_r - 1)) / log(Y / (√r * m_r)))`. -/
theorem bulk_smoothness_dichotomy {t r : ℕ} (hr : 2 ≤ r)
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
    ∏ q ∈ (largePrimePows m_r t).filter (fun q : ℕ => Y < (q : ℝ)), q ≤ 2 * r * m_r * n_1 ∨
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
  have hlog_rm_pos : 0 < Real.log ((r * m_r : ℕ) : ℝ) := by
    have hgt1 : (1 : ℝ) < ((r * m_r : ℕ) : ℝ) :=
      lt_trans (by linarith [Real.add_one_le_exp 1]) hrm_gt_e
    exact Real.log_pos hgt1
  have hg_ge1 : 1 ≤ g := by
    have hpos : 0 < Real.log ((r * m_r : ℕ) : ℝ) / η := div_pos hlog_rm_pos hη
    exact Nat.ceil_pos.mpr hpos
  set k : ℕ := (r + g - 1) / g
  have hk_ge1 : 1 ≤ k := by
    have : g ≤ r + g - 1 := by omega
    exact Nat.div_pos this hg_ge1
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
    by_cases hE1 :
        ∏ q ∈ (largePrimePows m_r t).filter (fun q : ℕ => Y < (q : ℝ)), q ≤ 2 * r * m_r * n_1
    · exact Or.inl hE1
    · right
      have hgt_r :
          2 * r * m_r * n_1 <
            ∏ q ∈ (largePrimePows m_r t).filter (fun q : ℕ => Y < (q : ℝ)), q :=
        Nat.lt_of_not_le hE1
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
        have hg_eta : Real.log ((r * m_r : ℕ) : ℝ) ≤ (g : ℝ) * η := by
          have hceil : Real.log ((r * m_r : ℕ) : ℝ) / η ≤ (g : ℝ) := Nat.le_ceil _
          exact (div_le_iff₀ hη).mp hceil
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
      have hrem_Q : ∀ q ∈ largePrimePows m_r t, ∀ j : Fin k, ns' j % q ≤ m_r - 1 := by
        intro q hq j
        obtain ⟨p, hp, hdvd, hmp, rfl⟩ := (mem_largePrimePows ht_ne).mp hq
        let idx : Fin r := ⟨j.1 * g, hidx_lt j⟩
        have hms_le : ms idx ≤ m_r := hms_mono.monotone (by
          change idx.1 ≤ r - 1; have := idx.2; omega)
        have hP := residue_of_large_prime_pow (hms_ge2 idx) hms_le (h2m idx) (hchoose idx)
          hp hmp hdvd
        have : ns' j % p ^ padicValNat p t < ms idx := hP.1
        omega
      have hgt_k : 2 * k * (m_r - 1) * ns' ⟨0, by omega⟩ <
          ∏ q ∈ (largePrimePows m_r t).filter (fun q : ℕ => Y < (q : ℝ)), q := by
        rw [hns'_0]
        have hle : 2 * k * (m_r - 1) * n_1 ≤ 2 * r * m_r * n_1 := by
          have h1 : k * (m_r - 1) ≤ r * m_r := Nat.mul_le_mul hk_le_r (Nat.sub_le m_r 1)
          nlinarith
        exact lt_of_le_of_lt hle hgt_r
      have hY_pos : 0 < Y := lt_trans (by positivity) hY
      have hS := bulk_power_smoothness_threshold (by omega : 2 ≤ k) (by omega : 1 ≤ m_r - 1)
        hH_ge ns' hns'_pos hsep' (largePrimePows m_r t)
        (largePrimePows_pairwise_coprime ht_ne) hrem_Q hY_pos.le hgt_k
      rw [hns'_0] at hS
      have hM_pos : (0 : ℝ) < ((m_r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m_r - 1 by omega)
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
          Real.sqrt (k : ℝ) * ((m_r - 1 : ℕ) : ℝ) ≤ Real.sqrt (r : ℝ) * (m_r : ℝ) := by
        refine mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast hk_le_r))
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

/-! ## Section 8: `BulkSmoothnessHypothesis` (`BS(A)`) and `o(√(log t))` Window Reduction -/

/-- Left-half solutions `(n, m)` to `C(n, m) = t` in the mesoscopic window
`c * √(log t) ≤ m ≤ C * √(log t)`. -/
def mesoWindowSet (c C : ℝ) (t : ℕ) : Set (ℕ × ℕ) :=
  {p ∈ leftHalfSet t |
    c * Real.sqrt (Real.log (t : ℝ)) ≤ (p.2 : ℝ) ∧
    (p.2 : ℝ) ≤ C * Real.sqrt (Real.log (t : ℝ))}

/-- Left-half solutions `(n, m)` to `C(n, m) = t` in the full sub-mesoscopic window
`2 ≤ m ≤ C * √(log t)`. -/
def smallWindowSet (C : ℝ) (t : ℕ) : Set (ℕ × ℕ) :=
  {p ∈ leftHalfSet t | 2 ≤ p.2 ∧ (p.2 : ℝ) ≤ C * Real.sqrt (Real.log (t : ℝ))}

open Classical in
/-- **Bulk Smoothness Hypothesis (`BS`)**: for all `0 < c < C` and `A ≥ 1`, for all sufficiently
large `t`, no left-half solution `(n, m)` to `C(n, m) = t` with
`c * √(log t) ≤ m ≤ C * √(log t)` has
`∏_{p > 2*C*√(log t), p^a ‖ t, p^a > (log t)^A} p^a ≤ 2 * C^2 * (log t) * n`. -/
def BulkSmoothnessHypothesis : Prop :=
  ∀ (c C A : ℝ), 0 < c → c < C → 1 ≤ A →
    ∃ T : ℕ, ∀ t ≥ T, ∀ n m : ℕ,
      (n, m) ∈ leftHalfSet t →
      c * Real.sqrt (Real.log (t : ℝ)) ≤ (m : ℝ) →
      (m : ℝ) ≤ C * Real.sqrt (Real.log (t : ℝ)) →
      2 * C ^ 2 * Real.log (t : ℝ) * (n : ℝ) <
        ((∏ q ∈ (largePrimePows ⌊2 * C * Real.sqrt (Real.log (t : ℝ))⌋₊ t).filter
            (fun q : ℕ => Real.log (t : ℝ) ^ A < (q : ℝ)), q : ℕ) : ℝ)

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

/-- Under `BulkSmoothnessHypothesis`, for every `0 < c < C`, the number of left-half solutions
in `[c * √(log t), C * √(log t)]` is `o(√(log t))` as `t → ∞`. -/
theorem mesoCount_isLittleO_sqrt_log_of_BS (hBS : BulkSmoothnessHypothesis)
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
      exists_ordered_solutions_of_subset_leftHalf (by omega : 2 ≤ t) hsub
    have hms_ge2 : ∀ i : Fin r, 2 ≤ ms i := by
      intro i
      have hsq_ge : 2 / c ≤ Real.sqrt L := by
        have h1 : (2 / c) ^ 2 ≤ L :=
          le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL_ge
        have h2 := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq (by positivity)] at h2
      have h2_le : 2 ≤ c * Real.sqrt L := (div_le_iff₀' hc).mp hsq_ge
      have hm_ge := (hmem i).2.1
      have : (2 : ℝ) ≤ (ms i : ℝ) := h2_le.trans hm_ge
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
        have hfin : (mesoWindowSet c C t).Finite := (leftHalfSet_finite (by omega)).subset hsub
        have hsurj : ∃ i : Fin r, (ns i, ms i) = p := by
          have hinj_i : Function.Injective (fun i : Fin r => (ns i, ms i)) := by
            intro a b hab
            exact hms_mono.injective (congr_arg Prod.snd hab)
          have himg_sub : Finset.univ.image (fun i : Fin r => (ns i, ms i)) ⊆ hfin.toFinset := by
            intro x hx
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
            exact hfin.mem_toFinset.mpr (hmem i)
          have hcard_eq : (Finset.univ.image (fun i : Fin r => (ns i, ms i))).card =
              hfin.toFinset.card := by
            rw [Finset.card_image_of_injective _ hinj_i, Finset.card_univ, Fintype.card_fin,
              ← Set.ncard_eq_toFinset_card _ hfin]
          have hEq := Finset.eq_of_subset_of_card_le himg_sub hcard_eq.ge
          have hp_mem : p ∈ Finset.univ.image (fun i : Fin r => (ns i, ms i)) :=
            hEq ▸ hfin.mem_toFinset.mpr hp
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hp_mem
          exact ⟨i, hi⟩
        obtain ⟨i, rfl⟩ := hsurj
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
    have hD := bulk_smoothness_dichotomy hr ns ms hms_mono hms_ge2 h2m hch hη_pos hsep_log hsr_lt_Y
    have hnotE1 :
        ¬ (∏ q ∈ (largePrimePows m_r t).filter (fun q : ℕ => L ^ A < (q : ℝ)), q ≤
            2 * r * m_r * n_1) := by
      intro hE1
      have hBS_n1 := hT_BS t ht_BS n_1 (ms ⟨0, by omega⟩)
        (hmem ⟨0, by omega⟩).1 (hmem ⟨0, by omega⟩).2.1 (hmem ⟨0, by omega⟩).2.2
      have hsub_Q :
          (largePrimePows ⌊2 * C * Real.sqrt L⌋₊ t).filter (fun q : ℕ => L ^ A < (q : ℝ)) ⊆
            (largePrimePows m_r t).filter (fun q : ℕ => L ^ A < (q : ℝ)) := by
        refine Finset.filter_subset_filter _ (largePrimePows_subset_of_le ?_)
        have hm_le_2C : (m_r : ℝ) ≤ 2 * C * Real.sqrt L := by
          linarith only [hm_r_le, mul_pos hC hsqL_pos]
        exact Nat.le_floor hm_le_2C
      have hprod_mono :
          ∏ q ∈ (largePrimePows ⌊2 * C * Real.sqrt L⌋₊ t).filter
              (fun q : ℕ => L ^ A < (q : ℝ)), q ≤
            ∏ q ∈ (largePrimePows m_r t).filter (fun q : ℕ => L ^ A < (q : ℝ)), q := by
        refine Finset.prod_le_prod_of_subset_of_one_le' hsub_Q fun q hq _ => ?_
        exact pos_of_mem_largePrimePows (by omega) (Finset.mem_filter.mp hq).1
      have hprod_le_R :
          ((∏ q ∈ (largePrimePows ⌊2 * C * Real.sqrt L⌋₊ t).filter
              (fun q : ℕ => L ^ A < (q : ℝ)), q : ℕ) : ℝ) ≤
            2 * C ^ 2 * L * (n_1 : ℝ) := by
        have h1 : ((∏ q ∈ (largePrimePows ⌊2 * C * Real.sqrt L⌋₊ t).filter
            (fun q : ℕ => L ^ A < (q : ℝ)), q : ℕ) : ℝ) ≤ ((2 * r * m_r * n_1 : ℕ) : ℝ) := by
          exact_mod_cast hprod_mono.trans hE1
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
        linarith only [h1, h3]
      change 2 * C ^ 2 * L * (n_1 : ℝ) <
        ((∏ q ∈ (largePrimePows ⌊2 * C * Real.sqrt L⌋₊ t).filter
          (fun q : ℕ => L ^ A < (q : ℝ)), q : ℕ) : ℝ) at hBS_n1
      linarith only [hBS_n1, hprod_le_R]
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
        rw [one_div, div_inv_eq_mul, mul_comm]
      have hceil_lt : (g : ℝ) < 2 * C ^ 2 * Real.log ((r * m_r : ℕ) : ℝ) + 1 := by
        have h0 : 0 ≤ Real.log ((r * m_r : ℕ) : ℝ) / (1 / (2 * C ^ 2)) := by
          have h1 : (1 : ℝ) ≤ ((r * m_r : ℕ) : ℝ) := by
            have hm2 := hms_ge2 ⟨r - 1, by omega⟩
            exact_mod_cast (by nlinarith : 1 ≤ r * m_r)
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

/-- Under `BulkSmoothnessHypothesis`, for every `C > 0`, the number of left-half solutions in the
entire range `2 ≤ m ≤ C * √(log t)` is `o(√(log t))` as `t → ∞`. -/
theorem smallWindowCount_isLittleO_sqrt_log_of_BS (hBS : BulkSmoothnessHypothesis)
    {C : ℝ} (hC : 0 < C) :
    (fun t : ℕ => ((smallWindowSet C t).ncard : ℝ)) =o[atTop]
      (fun t : ℕ => Real.sqrt (Real.log (t : ℝ))) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  set c : ℝ := min (ε / 2) (C / 2)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hcC : c < C := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hc_eps : c ≤ ε / 2 := min_le_left _ _
  have hmeso := (Asymptotics.isLittleO_iff.mp (mesoCount_isLittleO_sqrt_log_of_BS hBS hc hcC))
    (by positivity : 0 < ε / 2)
  filter_upwards [hmeso, Filter.eventually_ge_atTop 2] with t ht_meso ht2
  have hL_nn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ t by omega))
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
  have hcardR : ((smallWindowSet C t).ncard : ℝ) ≤
      (S_lo.ncard : ℝ) + ((mesoWindowSet c C t).ncard : ℝ) := by exact_mod_cast hcard_le
  have hceps : c * Real.sqrt (Real.log (t : ℝ)) ≤ (ε / 2) * Real.sqrt (Real.log (t : ℝ)) :=
    mul_le_mul_of_nonneg_right hc_eps hsqL_nn
  linarith

/-! ## Section 9: Relation Lattice Theorems — Theorem R and Theorem R' -/

private lemma finrank_ker_mulVecLin_of_linearIndependent_rows {r d : ℕ}
    (cs : Fin d → Fin r → ℤ)
    (hli : LinearIndependent ℚ (fun l : Fin d => fun i : Fin r => (cs l i : ℚ))) :
    let M : Matrix (Fin d) (Fin r) ℚ := fun l i => (cs l i : ℚ)
    d + Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin M)) = r := by
  intro M
  have hMT_inj : Function.Injective (Matrix.mulVecLin Mᵀ) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    rw [LinearMap.mem_ker] at hy
    have hlin : ∑ l : Fin d, y l • (fun i : Fin r => (cs l i : ℚ)) = 0 := by
      ext i
      have hi := congr_fun hy i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
      change ∑ x : Fin d, M x i * y x = 0 at hi
      simp only [M] at hi
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm, Pi.zero_apply] using hi
    exact funext ((Fintype.linearIndependent_iff.mp hli) y hlin)
  have hrank_MT : Mᵀ.rank = d := by
    unfold Matrix.rank
    rw [LinearMap.finrank_range_of_inj hMT_inj, Module.finrank_fin_fun]
  have hrank_M : Module.finrank ℚ (LinearMap.range (Matrix.mulVecLin M)) = d := by
    change M.rank = d
    rw [← Matrix.rank_transpose, hrank_MT]
  have hnull := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin M)
  rw [hrank_M, Module.finrank_fin_fun] at hnull
  exact hnull

/-- **Theorem R (`relation_lattice_gcd_divisibility`)**: Suppose `r ≥ 2`, `ns ms : Fin r → ℕ`
satisfy `1 ≤ ns i`, `1 ≤ ms i`, and `ms i₀ * ns i₁ ≤ ns i₀` for some indices `i₀, i₁ : Fin r`
(e.g. `m₁ * nᵣ ≤ n₁`), and `Q` is a pairwise coprime family of moduli with `ns i % q < ms i`.
If `cs : Fin (r - 1) → Fin r → ℤ` are `r - 1` linearly independent relations in `n^⊥ ∩ ℤ^r` with
`linFormWeight ms (cs l) < Y`, then every `q ∈ Q` with `Y ≤ q` divides every `ns i`, and hence
`∏_{q ∈ Q, q ≥ Y} q` divides `Finset.univ.gcd ns` (and every `ns i`). -/
theorem relation_lattice_gcd_divisibility {r Y : ℕ} (hr : 2 ≤ r)
    (ns ms : Fin r → ℕ)
    (hns_pos : ∀ i : Fin r, 1 ≤ ns i)
    (i₀ i₁ : Fin r) (hratio : ms i₀ * ns i₁ ≤ ns i₀)
    (Q : Finset ℕ)
    (hcop : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → Nat.Coprime q₁ q₂)
    (hrem : ∀ q ∈ Q, ∀ i : Fin r, ns i % q < ms i)
    (cs : Fin (r - 1) → Fin r → ℤ)
    (hli : LinearIndependent ℚ (fun l : Fin (r - 1) => fun i : Fin r => (cs l i : ℚ)))
    (horth : ∀ l : Fin (r - 1), ∑ i : Fin r, cs l i * (ns i : ℤ) = 0)
    (hwt : ∀ l : Fin (r - 1), linFormWeight ms (cs l) < Y) :
    (∀ q ∈ Q, Y ≤ q → ∀ i : Fin r, q ∣ ns i) ∧
    (∏ q ∈ Q.filter (fun q => Y ≤ q), q) ∣ Finset.univ.gcd ns ∧
    (∀ i : Fin r, (∏ q ∈ Q.filter (fun q => Y ≤ q), q) ∣ ns i) := by
  let M : Matrix (Fin (r - 1)) (Fin r) ℚ := fun l i => (cs l i : ℚ)
  let L : (Fin r → ℚ) →ₗ[ℚ] (Fin (r - 1) → ℚ) := Matrix.mulVecLin M
  have hker_dim : Module.finrank ℚ (LinearMap.ker L) = 1 := by
    have h := finrank_ker_mulVecLin_of_linearIndependent_rows cs hli
    change (r - 1) + Module.finrank ℚ (LinearMap.ker L) = r at h
    omega
  let n_vec : Fin r → ℚ := fun i => (ns i : ℚ)
  have hn_ker : n_vec ∈ LinearMap.ker L := by
    rw [LinearMap.mem_ker]
    ext l
    change (M.mulVec n_vec) l = 0
    simp only [Matrix.mulVec, dotProduct, M, n_vec]
    have hcast : ((∑ i : Fin r, cs l i * (ns i : ℤ) : ℤ) : ℚ) = 0 := by
      exact_mod_cast horth l
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hcast
  have hn_ne : n_vec ≠ 0 := by
    intro h0
    have h1 := congr_fun h0 i₁
    simp only [n_vec, Pi.zero_apply, Nat.cast_eq_zero] at h1
    have := hns_pos i₁
    omega
  have hker_eq : Submodule.span ℚ ({n_vec} : Set (Fin r → ℚ)) = LinearMap.ker L := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hn_ker)) ?_
    rw [finrank_span_singleton hn_ne, hker_dim]
  have hdvd_each : ∀ q ∈ Q, Y ≤ q → ∀ i : Fin r, q ∣ ns i := by
    intro q hq hYq
    let J_vec : Fin r → ℚ := fun i => ((ns i % q : ℕ) : ℚ)
    have hJ_ker : J_vec ∈ LinearMap.ker L := by
      rw [LinearMap.mem_ker]
      ext l
      change (M.mulVec J_vec) l = 0
      simp only [Matrix.mulVec, dotProduct, M, J_vec]
      have hGP := (gap_principle_linear_form ns ms (cs l) Q hcop hrem).2.2
        (horth l) q hq (lt_of_lt_of_le (hwt l) hYq)
      have hcast : ((∑ i : Fin r, cs l i * ((ns i % q : ℕ) : ℤ) : ℤ) : ℚ) = 0 := by
        exact_mod_cast hGP
      simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hcast
    rw [← hker_eq, Submodule.mem_span_singleton] at hJ_ker
    obtain ⟨lam, hlam⟩ := hJ_ker
    have hlam0 : lam = 0 := by
      by_contra hlam_ne
      have hJ_i0 : ((ns i₀ % q : ℕ) : ℚ) = lam * (ns i₀ : ℚ) := by
        have := congr_fun hlam i₀
        simpa only [J_vec, n_vec, Pi.smul_apply, smul_eq_mul] using this.symm
      have hJ_i1 : ((ns i₁ % q : ℕ) : ℚ) = lam * (ns i₁ : ℚ) := by
        have := congr_fun hlam i₁
        simpa only [J_vec, n_vec, Pi.smul_apply, smul_eq_mul] using this.symm
      have hns1_pos : (0 : ℚ) < (ns i₁ : ℚ) := by
        exact_mod_cast (show 0 < ns i₁ by have := hns_pos i₁; omega)
      have hlam_nn : 0 ≤ lam := by
        have : 0 ≤ lam * (ns i₁ : ℚ) := hJ_i1 ▸ Nat.cast_nonneg _
        exact nonneg_of_mul_nonneg_left this hns1_pos
      have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nn (Ne.symm hlam_ne)
      have hrem1_pos : 1 ≤ ns i₁ % q := by
        have : (0 : ℚ) < ((ns i₁ % q : ℕ) : ℚ) := hJ_i1 ▸ mul_pos hlam_pos hns1_pos
        exact_mod_cast this
      have hcross_Q :
          ((ns i₀ % q : ℕ) : ℚ) * (ns i₁ : ℚ) = (ns i₀ : ℚ) * ((ns i₁ % q : ℕ) : ℚ) := by
        rw [hJ_i0, hJ_i1]; ring
      have hcross : (ns i₀ % q) * ns i₁ = ns i₀ * (ns i₁ % q) := by exact_mod_cast hcross_Q
      have hrem0_lt : ns i₀ % q < ms i₀ := hrem q hq i₀
      have h1 : ns i₀ ≤ ns i₀ * (ns i₁ % q) := Nat.le_mul_of_pos_right _ hrem1_pos
      have h2 : (ns i₀ % q) * ns i₁ < ms i₀ * ns i₁ :=
        Nat.mul_lt_mul_of_pos_right hrem0_lt (hns_pos i₁)
      omega
    intro i
    have hi := congr_fun hlam i
    simp only [hlam0, zero_smul, Pi.zero_apply, J_vec] at hi
    exact Nat.dvd_of_mod_eq_zero (Nat.cast_eq_zero.mp hi.symm)
  have hdvd_prod_each : ∀ i : Fin r, (∏ q ∈ Q.filter (fun q => Y ≤ q), q) ∣ ns i := by
    intro i
    refine prod_dvd_of_pairwise_coprime (Q.filter (fun q => Y ≤ q)) id (ns i) ?_ ?_
    · intro q₁ hq₁ q₂ hq₂ hne
      exact hcop q₁ (Finset.mem_filter.mp hq₁).1 q₂ (Finset.mem_filter.mp hq₂).1 hne
    · intro q hq
      exact hdvd_each q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2 i
  have hdvd_gcd : (∏ q ∈ Q.filter (fun q => Y ≤ q), q) ∣ Finset.univ.gcd ns :=
    Finset.dvd_gcd fun i _ => hdvd_prod_each i
  exact ⟨hdvd_each, hdvd_gcd, hdvd_prod_each⟩

/-- Binomial-solution specialization of **Theorem R**: for `r ≥ 2` left-half solutions to
`C(ns i, ms i) = t` with `StrictMono ms` and `ms 0 * ns (r - 1) ≤ ns 0`, any `r - 1` linearly
independent relations in `n^⊥ ∩ ℤ^r` with weight `< Y` force every prime power `q ∈ Q` with
`q ≥ Y` (and their product) to divide `Finset.univ.gcd ns`. -/
theorem relation_lattice_gcd_divisibility_of_choose {t r Y : ℕ} (hr : 2 ≤ r)
    (ns ms : Fin r → ℕ)
    (hms_mono : StrictMono ms)
    (hms_ge2 : ∀ i : Fin r, 2 ≤ ms i)
    (h2m : ∀ i : Fin r, 2 * ms i ≤ ns i)
    (hchoose : ∀ i : Fin r, (ns i).choose (ms i) = t)
    (hratio : ms ⟨0, by omega⟩ * ns ⟨r - 1, by omega⟩ ≤ ns ⟨0, by omega⟩)
    (cs : Fin (r - 1) → Fin r → ℤ)
    (hli : LinearIndependent ℚ (fun l : Fin (r - 1) => fun i : Fin r => (cs l i : ℚ)))
    (horth : ∀ l : Fin (r - 1), ∑ i : Fin r, cs l i * (ns i : ℤ) = 0)
    (hwt : ∀ l : Fin (r - 1), linFormWeight ms (cs l) < Y) :
    let m_r := ms ⟨r - 1, by omega⟩
    (∀ q ∈ largePrimePows m_r t, Y ≤ q → ∀ i : Fin r, q ∣ ns i) ∧
    (∏ q ∈ (largePrimePows m_r t).filter (fun q => Y ≤ q), q) ∣ Finset.univ.gcd ns := by
  intro m_r
  have ht_ne : t ≠ 0 := by
    have h0 := hchoose ⟨0, by omega⟩
    have := h2m ⟨0, by omega⟩
    have hpos : 0 < (ns ⟨0, by omega⟩).choose (ms ⟨0, by omega⟩) := Nat.choose_pos (by omega)
    omega
  have hns_pos : ∀ i : Fin r, 1 ≤ ns i := fun i => by
    have := hms_ge2 i; have := h2m i; omega
  have hrem : ∀ q ∈ largePrimePows m_r t, ∀ i : Fin r, ns i % q < ms i := by
    intro q hq i
    obtain ⟨p, hp, hdvd, hmp, rfl⟩ := (mem_largePrimePows ht_ne).mp hq
    have hms_le : ms i ≤ m_r := hms_mono.monotone (by change i.1 ≤ r - 1; have := i.2; omega)
    exact (residue_of_large_prime_pow (hms_ge2 i) hms_le (h2m i) (hchoose i) hp hmp hdvd).1
  have hR := relation_lattice_gcd_divisibility hr ns ms hns_pos ⟨0, by omega⟩ ⟨r - 1, by omega⟩
    hratio (largePrimePows m_r t) (largePrimePows_pairwise_coprime ht_ne) hrem cs hli horth hwt
  exact ⟨hR.1, hR.2.1⟩

/-- **Theorem R' (`relation_lattice_successive_minima`)**: Given an `H`-separated sub-family
`idx : Fin k → Fin r` (`1 ≤ k`, `1 ≤ M_rem`, `H ≥ k * M_rem + 2`) with `ms i - 1 ≤ M_rem` and
`2 * k * M_rem * ns (idx 0) < ∏_{q ∈ Q, q ≥ Y} q`, any linearly independent family
`cs : Fin d → Fin r → ℤ` in `n^⊥ ∩ ℤ^r` with `linFormWeight ms (cs l) < Y` satisfies
`d + k / 2 + 1 ≤ r` (equivalently `d ≤ r - 1 - k / 2`, so at least `⌊k / 2⌋` successive minima
of the relation lattice are `≥ Y`). -/
theorem relation_lattice_successive_minima {r k M_rem H Y d : ℕ}
    (hk : 1 ≤ k) (hM : 1 ≤ M_rem) (hH : k * M_rem + 2 ≤ H)
    (ns ms : Fin r → ℕ)
    (hns_pos : ∀ i : Fin r, 1 ≤ ns i)
    (hms_le : ∀ i : Fin r, ms i - 1 ≤ M_rem)
    (idx : Fin k → Fin r)
    (hsep : ∀ (j : ℕ) (hj : j + 1 < k),
      H * ns (idx ⟨j + 1, hj⟩) ≤ ns (idx ⟨j, by omega⟩))
    (Q : Finset ℕ)
    (hcop : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → Nat.Coprime q₁ q₂)
    (hrem : ∀ q ∈ Q, ∀ i : Fin r, ns i % q < ms i)
    (hprod : 2 * k * M_rem * ns (idx ⟨0, hk⟩) < ∏ q ∈ Q.filter (fun q => Y ≤ q), q)
    (cs : Fin d → Fin r → ℤ)
    (hli : LinearIndependent ℚ (fun l : Fin d => fun i : Fin r => (cs l i : ℚ)))
    (horth : ∀ l : Fin d, ∑ i : Fin r, cs l i * (ns i : ℤ) = 0)
    (hwt : ∀ l : Fin d, linFormWeight ms (cs l) < Y) :
    d + (k / 2 + 1) ≤ r ∧ d ≤ r - 1 - k / 2 := by
  set Q' := Q.filter (fun q => Y ≤ q)
  let M : Matrix (Fin d) (Fin r) ℚ := fun l i => (cs l i : ℚ)
  let L : (Fin r → ℚ) →ₗ[ℚ] (Fin d → ℚ) := Matrix.mulVecLin M
  have hker_dim := finrank_ker_mulVecLin_of_linearIndependent_rows cs hli
  change d + Module.finrank ℚ (LinearMap.ker L) = r at hker_dim
  let W : Submodule ℚ (Fin r → ℚ) :=
    Submodule.span ℚ ((Q' : Set ℕ).image (fun q => fun i : Fin r => ((ns i % q : ℕ) : ℚ)))
  have hW_le_ker : W ≤ LinearMap.ker L := by
    refine Submodule.span_le.mpr ?_
    rintro v ⟨q, hq, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    ext l
    change (M.mulVec (fun i : Fin r => ((ns i % q : ℕ) : ℚ))) l = 0
    simp only [Matrix.mulVec, dotProduct, M]
    have hqQ : q ∈ Q := (Finset.mem_filter.mp hq).1
    have hYq : Y ≤ q := (Finset.mem_filter.mp hq).2
    have hGP := (gap_principle_linear_form ns ms (cs l) Q hcop hrem).2.2
      (horth l) q hqQ (lt_of_lt_of_le (hwt l) hYq)
    have hcast : ((∑ i : Fin r, cs l i * ((ns i % q : ℕ) : ℤ) : ℤ) : ℚ) = 0 := by
      exact_mod_cast hGP
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hcast
  let proj : (Fin r → ℚ) →ₗ[ℚ] (Fin k → ℚ) :=
    { toFun := fun x j => x (idx j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hmap_eq :
      W.map proj = Submodule.span ℚ
        ((Q' : Set ℕ).image (fun q => fun j : Fin k => ((ns (idx j) % q : ℕ) : ℚ))) := by
    dsimp only [W]
    rw [Submodule.map_span, ← Set.image_comp]
    rfl
  have hrank_map : k / 2 + 1 ≤ Module.finrank ℚ (W.map proj) := by
    rw [hmap_eq]
    refine rank_ge_half_of_separated hk hM hH (fun j => ns (idx j)) (fun j => hns_pos (idx j))
      hsep Q' (fun q₁ hq₁ q₂ hq₂ hne =>
        hcop q₁ (Finset.mem_filter.mp hq₁).1 q₂ (Finset.mem_filter.mp hq₂).1 hne)
      (fun q hq j => by
        have h1 := hrem q (Finset.mem_filter.mp hq).1 (idx j)
        have h2 := hms_le (idx j)
        omega) hprod
  have hfin_map_le : Module.finrank ℚ (W.map proj) ≤ Module.finrank ℚ W := by
    have hnull := LinearMap.finrank_range_add_finrank_ker (proj.domRestrict W)
    rw [LinearMap.range_domRestrict] at hnull
    omega
  have hfin_W_le : Module.finrank ℚ W ≤ Module.finrank ℚ (LinearMap.ker L) :=
    Submodule.finrank_mono hW_le_ker
  have hsum_le : d + (k / 2 + 1) ≤ r := by omega
  exact ⟨hsum_le, by omega⟩

/-- Binomial-solution specialization of **Theorem R'**: for `r ≥ 2` left-half solutions to
`C(ns i, ms i) = t` with `StrictMono ms` and an `H`-separated sub-family `idx : Fin k → Fin r`
with `H ≥ k * (m_r - 1) + 2` and `2 * k * (m_r - 1) * ns (idx 0) < ∏_{q ∈ Q, q ≥ Y} q`,
any `d` linearly independent relations in `n^⊥ ∩ ℤ^r` with weight `< Y` satisfy
`d + k / 2 + 1 ≤ r` (and `d ≤ r - 1 - k / 2`). -/
theorem relation_lattice_successive_minima_of_choose {t r k H Y d : ℕ}
    (hr : 2 ≤ r) (hk : 1 ≤ k)
    (ns ms : Fin r → ℕ)
    (hms_mono : StrictMono ms)
    (hms_ge2 : ∀ i : Fin r, 2 ≤ ms i)
    (h2m : ∀ i : Fin r, 2 * ms i ≤ ns i)
    (hchoose : ∀ i : Fin r, (ns i).choose (ms i) = t)
    (hH : k * (ms ⟨r - 1, by omega⟩ - 1) + 2 ≤ H)
    (idx : Fin k → Fin r)
    (hsep : ∀ (j : ℕ) (hj : j + 1 < k),
      H * ns (idx ⟨j + 1, hj⟩) ≤ ns (idx ⟨j, by omega⟩))
    (hprod : 2 * k * (ms ⟨r - 1, by omega⟩ - 1) * ns (idx ⟨0, hk⟩) <
      ∏ q ∈ (largePrimePows (ms ⟨r - 1, by omega⟩) t).filter (fun q => Y ≤ q), q)
    (cs : Fin d → Fin r → ℤ)
    (hli : LinearIndependent ℚ (fun l : Fin d => fun i : Fin r => (cs l i : ℚ)))
    (horth : ∀ l : Fin d, ∑ i : Fin r, cs l i * (ns i : ℤ) = 0)
    (hwt : ∀ l : Fin d, linFormWeight ms (cs l) < Y) :
    d + (k / 2 + 1) ≤ r ∧ d ≤ r - 1 - k / 2 := by
  let m_r := ms ⟨r - 1, by omega⟩
  have ht_ne : t ≠ 0 := by
    have h0 := hchoose ⟨0, by omega⟩
    have := h2m ⟨0, by omega⟩
    have hpos : 0 < (ns ⟨0, by omega⟩).choose (ms ⟨0, by omega⟩) := Nat.choose_pos (by omega)
    omega
  have hm_r_ge2 : 2 ≤ m_r := hms_ge2 ⟨r - 1, by omega⟩
  have hns_pos : ∀ i : Fin r, 1 ≤ ns i := fun i => by
    have := hms_ge2 i; have := h2m i; omega
  have hms_le : ∀ i : Fin r, ms i - 1 ≤ m_r - 1 := fun i => by
    have := hms_mono.monotone (show i ≤ ⟨r - 1, by omega⟩ by change i.1 ≤ r - 1; have := i.2; omega)
    omega
  have hrem : ∀ q ∈ largePrimePows m_r t, ∀ i : Fin r, ns i % q < ms i := by
    intro q hq i
    obtain ⟨p, hp, hdvd, hmp, rfl⟩ := (mem_largePrimePows ht_ne).mp hq
    have hle : ms i ≤ m_r := hms_mono.monotone (by change i.1 ≤ r - 1; have := i.2; omega)
    exact (residue_of_large_prime_pow (hms_ge2 i) hle (h2m i) (hchoose i) hp hmp hdvd).1
  exact relation_lattice_successive_minima hk (by omega : 1 ≤ m_r - 1) hH ns ms hns_pos hms_le
    idx hsep (largePrimePows m_r t) (largePrimePows_pairwise_coprime ht_ne) hrem hprod
    cs hli horth hwt

end SingmastersConjecture.Outer
