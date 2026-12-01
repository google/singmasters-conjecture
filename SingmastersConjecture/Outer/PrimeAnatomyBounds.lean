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

Unconditional bounds on `N(t)` governed by prime-factorization invariants `Q⁺(t)`, `ω(t)`,
`Ω(t)`, `rad(t)`, and `R_all(t; Y)` (Theorems 1–4), plus the shared all-primes Lemma P and
Theorem D used by `AllPrimesSmoothness.lean`.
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

/-! ## Section 2: All-Primes Lemma P, Carry Duality, and All-Primes Theorem D -/

private def allPrimePows' (t : ℕ) : Finset ℕ :=
  t.primeFactors.image (fun p => p ^ padicValNat p t)

private lemma mem_allPrimePows' {t q : ℕ} (ht : t ≠ 0) :
    q ∈ allPrimePows' t ↔ ∃ p : ℕ, p.Prime ∧ p ∣ t ∧ q = p ^ padicValNat p t := by
  simp only [allPrimePows', Finset.mem_image, Nat.mem_primeFactors]
  exact ⟨fun ⟨p, ⟨hp, hd, _⟩, hq⟩ => ⟨p, hp, hd, hq.symm⟩,
    fun ⟨p, hp, hd, hq⟩ => ⟨p, ⟨hp, hd, ht⟩, hq.symm⟩⟩

private lemma allPrimePows'_coprime {t : ℕ} (ht : t ≠ 0) :
    ∀ q₁ ∈ allPrimePows' t, ∀ q₂ ∈ allPrimePows' t, q₁ ≠ q₂ → Nat.Coprime q₁ q₂ := by
  intro q₁ hq₁ q₂ hq₂ hne
  obtain ⟨p₁, hp₁, _, rfl⟩ := (mem_allPrimePows' ht).mp hq₁
  obtain ⟨p₂, hp₂, _, rfl⟩ := (mem_allPrimePows' ht).mp hq₂
  exact ((Nat.coprime_primes hp₁ hp₂).mpr fun h => hne (by subst h; rfl)).pow _ _

private lemma prod_allPrimePows'_eq {t : ℕ} (ht : t ≠ 0) : ∏ q ∈ allPrimePows' t, q = t := by
  unfold allPrimePows'
  rw [Finset.prod_image]
  · calc ∏ p ∈ t.primeFactors, p ^ padicValNat p t
        = ∏ p ∈ t.primeFactors, p ^ t.factorization p :=
          Finset.prod_congr rfl fun p hp =>
            by rw [Nat.factorization_def t (Nat.prime_of_mem_primeFactors hp)]
      _ = t := by
          rw [← Nat.prod_factorization_eq_prod_primeFactors, Nat.prod_factorization_pow_eq_self ht]
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := Nat.mem_primeFactors.mp hp₁; have h2 := Nat.mem_primeFactors.mp hp₂
    have : Fact p₁.Prime := ⟨h1.1⟩
    have hv1 : 1 ≤ padicValNat p₁ t := one_le_padicValNat_of_dvd ht h1.2.1
    have hdvd : p₁ ∣ p₂ ^ padicValNat p₂ t := by
      dsimp only at heq; rw [← heq]; exact dvd_pow_self p₁ (by omega)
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
  have hprod_split : allRoughPart Y t *
      ∏ q ∈ (allPrimePows' t).filter (fun q : ℕ => ¬ Y < (q : ℝ)), q = t := by
    unfold allRoughPart allPrimePows'
    rw [Finset.prod_filter_mul_prod_filter_not]; exact prod_allPrimePows'_eq ht_ne
  set S_sm := (allPrimePows' t).filter (fun q : ℕ => ¬ Y < (q : ℝ))
  have hsm_le : ((∏ q ∈ S_sm, q : ℕ) : ℝ) ≤ Y ^ omegaNat t := by
    rw [Nat.cast_prod]
    calc ∏ q ∈ S_sm, (q : ℝ) ≤ ∏ _q ∈ S_sm, Y :=
          Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
            fun q hq => not_lt.mp (Finset.mem_filter.mp hq).2
      _ = Y ^ S_sm.card := Finset.prod_const Y
      _ ≤ Y ^ omegaNat t := pow_le_pow_right₀ hY
          ((Finset.card_filter_le _ _).trans Finset.card_image_le)
  have ht_le : (t : ℝ) ≤ (allRoughPart Y t : ℝ) * Y ^ omegaNat t := by
    have hcast : (t : ℝ) = (allRoughPart Y t : ℝ) * ((∏ q ∈ S_sm, q : ℕ) : ℝ) := by
      exact_mod_cast hprod_split.symm
    exact hcast ▸ mul_le_mul_of_nonneg_left hsm_le (Nat.cast_nonneg _)
  have hlog := Real.log_le_log ht_pos ht_le
  rw [Real.log_mul (Nat.cast_pos.mpr (allRoughPart_pos Y t)).ne' (pow_pos hY_pos _).ne',
    Real.log_pow] at hlog
  linarith

private lemma factorization_lt_of_lt_pow {p a k : ℕ} (hk0 : 0 < k) (hk : k < p ^ a) :
    k.factorization p < a := by
  by_contra hge
  have ha : a ≤ k.factorization p := by omega
  have hle := Nat.le_of_dvd hk0 (dvd_trans (Nat.pow_dvd_pow p ha) (Nat.ordProj_dvd k p))
  omega

private lemma factorization_sub_eq_of_pow_dvd {p a x k : ℕ} (hp : p.Prime)
    (hdvd : p ^ a ∣ x) (hk0 : 0 < k) (hk : k < p ^ a) (hkx : k < x) :
    (x - k).factorization p = k.factorization p := by
  have hk_lt := factorization_lt_of_lt_pow hk0 hk
  have h1 : k.factorization p ≤ a := hk_lt.le
  have hle1 : k.factorization p ≤ (x - k).factorization p :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mp
      (Nat.dvd_sub (dvd_trans (Nat.pow_dvd_pow p h1) hdvd) (Nat.ordProj_dvd k p))
  have hlt_sub : (x - k).factorization p < a := by
    by_contra hge
    have ha : a ≤ (x - k).factorization p := by omega
    have h2 := Nat.dvd_sub hdvd (dvd_trans (Nat.pow_dvd_pow p ha) (Nat.ordProj_dvd (x - k) p))
    rw [show x - (x - k) = k by omega] at h2
    have := Nat.le_of_dvd hk0 h2; omega
  have h2le : (x - k).factorization p ≤ a := hlt_sub.le
  have hd2 := Nat.dvd_sub (dvd_trans (Nat.pow_dvd_pow p h2le) hdvd) (Nat.ordProj_dvd (x - k) p)
  rw [show x - (x - k) = k by omega] at hd2
  have hle2 : (x - k).factorization p ≤ k.factorization p :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mp hd2
  exact le_antisymm hle2 hle1

private lemma factorization_add_eq_of_pow_dvd {p a x k : ℕ} (hp : p.Prime)
    (hdvd : p ^ a ∣ x) (hk0 : 0 < k) (hk : k < p ^ a) :
    (x + k).factorization p = k.factorization p := by
  have hk_lt := factorization_lt_of_lt_pow hk0 hk
  have h1 : k.factorization p ≤ a := hk_lt.le
  have hle1 : k.factorization p ≤ (x + k).factorization p :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mp
      (Nat.dvd_add (dvd_trans (Nat.pow_dvd_pow p h1) hdvd) (Nat.ordProj_dvd k p))
  have hlt_add : (x + k).factorization p < a := by
    by_contra hge
    have ha : a ≤ (x + k).factorization p := by omega
    have h2 := Nat.dvd_sub (dvd_trans (Nat.pow_dvd_pow p ha) (Nat.ordProj_dvd (x + k) p)) hdvd
    rw [show (x + k) - x = k by omega] at h2
    have := Nat.le_of_dvd hk0 h2; omega
  have h2le : (x + k).factorization p ≤ a := hlt_add.le
  have hd2 := Nat.dvd_sub (Nat.ordProj_dvd (x + k) p) (dvd_trans (Nat.pow_dvd_pow p h2le) hdvd)
  rw [show (x + k) - x = k by omega] at hd2
  have hle2 : (x + k).factorization p ≤ k.factorization p :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mp hd2
  exact le_antisymm hle2 hle1

protected lemma choose_pow_sub_one_factorization_eq_zero {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    ∀ j : ℕ, j < p ^ a → ((p ^ a - 1).choose j).factorization p = 0
  | 0, _ => by simp
  | j + 1, hj1 => by
    have ih := SingmastersConjecture.Outer.choose_pow_sub_one_factorization_eq_zero hp ha j
      (by omega)
    have hrel := Nat.choose_succ_right_eq (p ^ a - 1) j
    have hpos1 := Nat.choose_pos (by omega : j + 1 ≤ p ^ a - 1)
    have hpos0 := Nat.choose_pos (by omega : j ≤ p ^ a - 1)
    have hfac := congrArg (fun x => x.factorization p) hrel
    rw [Nat.factorization_mul hpos1.ne' (by omega), Nat.factorization_mul hpos0.ne' (by omega),
      Finsupp.add_apply, Finsupp.add_apply, show p ^ a - 1 - j = p ^ a - (j + 1) by omega,
      factorization_sub_eq_of_pow_dvd hp dvd_rfl (by omega) hj1 (by omega), ih] at hfac
    omega

/-- **Universal All-Primes Lemma P & Exact Carry-Duality Valuation Identity**. -/
protected theorem allPrimes_residue_and_bonus_valuation_core {n m t p : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hchoose : n.choose m = t)
    (hp : p.Prime) (hdvd : p ∣ t) (hmq : m ≤ p ^ padicValNat p t) :
    let q := p ^ padicValNat p t
    n % q < m ∧ 1 ≤ n / q ∧ q ∣ (n - n % q) ∧ n = q * (n / q) + n % q ∧
    padicValNat p (n - n % q) =
      padicValNat p t + padicValNat p m + padicValNat p ((m - 1).choose (n % q)) := by
  intro q; change m ≤ q at hmq
  have hq_pos : 0 < q := pow_pos hp.pos _
  have ht_pos : 0 < t := hchoose ▸ Nat.choose_pos hmn
  have hm_lt_n : m < n := by
    by_contra hge
    have hmn_eq : n = m := by omega
    rw [hmn_eq, Nat.choose_self] at hchoose
    exact hp.not_dvd_one (hchoose.symm ▸ hdvd)
  have hq_le_n : q ≤ n := pow_padicValNat_le_of_choose_eq hp (by omega) hchoose
  have hdesc_eq : ∏ j ∈ Finset.range m, (n - j) = m.factorial * t := by
    rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose, hchoose]
  have hfac_eq : ∑ j ∈ Finset.range m, (n - j).factorization p =
      m.factorial.factorization p + t.factorization p := by
    rw [← Nat.factorization_prod_apply (fun j hj => by have := Finset.mem_range.mp hj; omega),
      hdesc_eq, Nat.factorization_mul (Nat.factorial_ne_zero m) ht_pos.ne', Finsupp.add_apply]
  obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := Finset.exists_max_image (Finset.range m)
    (fun j => (n - j).factorization p) (Finset.nonempty_range_iff.mpr (by omega))
  have hj₀_lt : j₀ < m := Finset.mem_range.mp hj₀_mem
  have hsplit : ∑ j ∈ Finset.range m, (n - j).factorization p = (n - j₀).factorization p +
      ∑ j ∈ (Finset.range m).erase j₀, (n - j).factorization p :=
    (Finset.add_sum_erase _ _ hj₀_mem).symm
  have herase_eq : (Finset.range m).erase j₀ = Finset.range j₀ ∪ Finset.Ico (j₀ + 1) m := by
    ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range j₀) (Finset.Ico (j₀ + 1) m) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 => by
      rw [Finset.mem_range] at hj1; rw [Finset.mem_Ico] at hj2; omega
  have hfac_left : ∑ j ∈ Finset.range j₀,
    (j₀ - j).factorization p = j₀.factorial.factorization p := by
    rw [← Nat.factorization_prod_apply (fun j hj => by have := Finset.mem_range.mp hj; omega),
      ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
  have hfac_right : ∑ j ∈ Finset.Ico (j₀ + 1) m, (j - j₀).factorization p =
      (m - 1 - j₀).factorial.factorization p := by
    have hre : ∑ j ∈ Finset.Ico (j₀ + 1) m, (j - j₀).factorization p =
        ∑ k ∈ Finset.range (m - 1 - j₀), (k + 1).factorization p :=
      Finset.sum_bij (fun j _ => j - j₀ - 1)
        (fun j hj => by rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega)
        (fun j₁ hj₁ j₂ hj₂ h => by rw [Finset.mem_Ico] at hj₁ hj₂; omega)
        (fun k hk => by rw [Finset.mem_range] at hk; exact ⟨k + j₀ + 1,
          Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun j hj => by rw [Finset.mem_Ico] at hj; rw [show j - j₀ - 1 + 1 = j - j₀ by omega])
    rw [hre, ← Nat.factorization_prod_apply (fun _ _ => Nat.succ_ne_zero _),
      Finset.prod_range_add_one_eq_factorial]
  have hle_left : ∑ j ∈ Finset.range j₀, (n - j).factorization p ≤
      j₀.factorial.factorization p := hfac_left ▸ Finset.sum_le_sum fun j hj => by
    have hj_lt := Finset.mem_range.mp hj
    have hmax := hj₀_max j (Finset.mem_range.mpr (by omega))
    exact (hp.pow_dvd_iff_le_factorization (by omega)).mp
      ((by omega : (n - j) - (n - j₀) = j₀ - j) ▸
        Nat.dvd_sub (Nat.ordProj_dvd _ _) (dvd_trans (Nat.pow_dvd_pow p hmax)
          (Nat.ordProj_dvd _ _)))
  have hle_right : ∑ j ∈ Finset.Ico (j₀ + 1) m, (n - j).factorization p ≤
      (m - 1 - j₀).factorial.factorization p := hfac_right ▸ Finset.sum_le_sum fun j hj => by
    have hmax := hj₀_max j (Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
    have hj_ico := Finset.mem_Ico.mp hj
    exact (hp.pow_dvd_iff_le_factorization (by omega)).mp ((by omega : (n - j₀) - (n - j) = j -
      j₀) ▸
      Nat.dvd_sub (dvd_trans (Nat.pow_dvd_pow p hmax) (Nat.ordProj_dvd _ _)) (Nat.ordProj_dvd _ _))
  have hfac_m_decomp : m.factorial.factorization p = m.factorization p +
      ((m - 1).choose j₀).factorization p + j₀.factorial.factorization p +
      (m - 1 - j₀).factorial.factorization p := by
    have hch_pos := Nat.choose_pos (by omega : j₀ ≤ m - 1)
    rw [(Nat.mul_factorial_pred (by omega : m ≠ 0)).symm,
      Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _), Finsupp.add_apply,
      ← Nat.choose_mul_factorial_mul_factorial (by omega : j₀ ≤ m - 1),
      Nat.factorization_mul (mul_ne_zero hch_pos.ne' (Nat.factorial_ne_zero _))
        (Nat.factorial_ne_zero _), Nat.factorization_mul hch_pos.ne' (Nat.factorial_ne_zero _),
      Finsupp.add_apply, Finsupp.add_apply]
    omega
  have herase_le : ∑ j ∈ (Finset.range m).erase j₀, (n - j).factorization p ≤
      m.factorial.factorization p := by
    rw [herase_eq, Finset.sum_union hdisj, hfac_m_decomp]; omega
  have ht_le_j₀ : padicValNat p t ≤ (n - j₀).factorization p := by
    have := Nat.factorization_def t hp; omega
  have hq_dvd_sub : q ∣ n - j₀ :=
    dvd_trans (Nat.pow_dvd_pow p ht_le_j₀) (Nat.ordProj_dvd (n - j₀) p)
  obtain ⟨u, hu⟩ : ∃ u, n - j₀ = q * u := id hq_dvd_sub
  have hn_eq : n = q * u + j₀ := by omega
  have hmod : n % q = j₀ := by
    rw [hn_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_of_lt_of_le hj₀_lt hmq)]
  have heq_left : ∑ j ∈ Finset.range j₀,
    (n - j).factorization p = j₀.factorial.factorization p := by
    rw [← hfac_left]; exact Finset.sum_congr rfl fun j hj => by
      have hj_lt := Finset.mem_range.mp hj
      rw [show n - j = (n - j₀) + (j₀ - j) by omega]
      exact factorization_add_eq_of_pow_dvd hp hq_dvd_sub (by omega) (by omega)
  have heq_right : ∑ j ∈ Finset.Ico (j₀ + 1) m, (n - j).factorization p =
      (m - 1 - j₀).factorial.factorization p := by
    rw [← hfac_right]; exact Finset.sum_congr rfl fun j hj => by
      have hj_ico := Finset.mem_Ico.mp hj
      rw [show n - j = (n - j₀) - (j - j₀) by omega]
      exact factorization_sub_eq_of_pow_dvd hp hq_dvd_sub (by omega) (by omega) (by omega)
  refine ⟨by omega, Nat.div_pos hq_le_n hq_pos, ⟨n / q, by have := Nat.div_add_mod n q; omega⟩,
    (Nat.div_add_mod n q).symm, ?_⟩
  rw [hmod, ← Nat.factorization_def (n - j₀) hp, ← Nat.factorization_def t hp,
    ← Nat.factorization_def m hp, ← Nat.factorization_def ((m - 1).choose j₀) hp]
  rw [herase_eq, Finset.sum_union hdisj, heq_left, heq_right] at hsplit
  omega

private lemma all_primes_residue_lt_and_dvd {n m t p : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hchoose : n.choose m = t) (hp : p.Prime) :
    n % p ^ padicValNat p t < m ∧ p ^ padicValNat p t ∣ (n - n % p ^ padicValNat p t) := by
  set q := p ^ padicValNat p t
  have hq_pos : 0 < q := pow_pos hp.pos _
  refine ⟨?_, ⟨n / q, by have := Nat.div_add_mod n q; omega⟩⟩
  by_cases hqm : q ≤ m
  · exact (Nat.mod_lt n hq_pos).trans_le hqm
  · have hdvd : p ∣ t := by
      by_contra hndvd
      have hv0 : padicValNat p t = 0 := padicValNat.eq_zero_of_not_dvd hndvd
      dsimp only [q] at hqm; rw [hv0, pow_zero] at hqm; omega
    exact (SingmastersConjecture.Outer.allPrimes_residue_and_bonus_valuation_core hm hmn hchoose hp
      hdvd (by omega)).1

open Classical in
/-- Shared All-Primes Theorem D (`allRoughPart Y t ≤ 2 * r * m_r * n_1 ∨ E2`). -/
protected theorem allPrimePows_bulk_smoothness_dichotomy {t r : ℕ} (hr : 2 ≤ r)
    (ns ms : Fin r → ℕ) (hms_mono : StrictMono ms) (hms_ge2 : ∀ i : Fin r, 2 ≤ ms i)
    (h2m : ∀ i : Fin r, 2 * ms i ≤ ns i) (hchoose : ∀ i : Fin r, (ns i).choose (ms i) = t)
    {η Y : ℝ} (hη : 0 < η)
    (hsep_log : ∀ (i : ℕ) (hi : i + 1 < r),
      η ≤ Real.log ((ns ⟨i, by omega⟩ : ℝ) / (ns ⟨i + 1, hi⟩ : ℝ)))
    (hY : Real.sqrt (r : ℝ) * (ms ⟨r - 1, by omega⟩ : ℝ) < Y) :
    let m_r := ms ⟨r - 1, by omega⟩; let n_1 := ns ⟨0, by omega⟩
    allRoughPart Y t ≤ 2 * r * m_r * n_1 ∨
    (r : ℝ) ≤ (Nat.ceil (Real.log ((r * m_r : ℕ) : ℝ) / η) : ℝ) *
      max 3 (1 + 2 * Real.log ((n_1 : ℝ) / ((m_r - 1 : ℕ) : ℝ)) /
        Real.log (Y / (Real.sqrt (r : ℝ) * (m_r : ℝ)))) := by
  intro m_r n_1
  have ht_ne : t ≠ 0 := by
    have h0 := hchoose ⟨0, by omega⟩; have := h2m ⟨0, by omega⟩
    have := Nat.choose_pos (show ms ⟨0, by omega⟩ ≤ ns ⟨0, by omega⟩ by omega); omega
  simpa only [allRoughPart, allPrimePows'] using
    SingmastersConjecture.Outer.dichotomy_of_coprime_moduli hr ns ms hms_ge2
      (fun i => by have := hms_ge2 i; have := h2m i; omega) hη hsep_log (allPrimePows' t)
      (allPrimePows'_coprime ht_ne) (fun q hq i => by
        obtain ⟨p, hp, _, rfl⟩ := (mem_allPrimePows' ht_ne).mp hq
        have hP := all_primes_residue_lt_and_dvd (by have := hms_ge2 i; omega)
          (by have := h2m i; omega) (hchoose i) hp
        have hle := hms_mono.monotone
          (show i ≤ ⟨r - 1, by omega⟩ by change i.1 ≤ r - 1; have := i.2; omega)
        omega) hY

/-! ## Section 3: Theorem 1 — Largest Prime-Power `Q⁺(t)` Bounds -/

private lemma maxPrimePow_le_of_choose_eq {n m t : ℕ} (hn : 1 ≤ n) (h : n.choose m = t) :
    maxPrimePow t ≤ n := Finset.sup_le fun _p hp =>
  pow_padicValNat_le_of_choose_eq (Nat.prime_of_mem_primeFactors hp) hn h

private lemma exp_lt_centralBinom {m : ℕ} (hm : 4 ≤ m) :
    Real.exp (m : ℝ) < ((2 * m).choose m : ℝ) := by
  have three_pow_lt : ∀ k : ℕ, 5 ≤ k → 3 ^ k < (2 * k).choose k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have h10 : Nat.choose 10 5 = 252 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide
      rw [show 2 * 5 = 10 by rfl, h10]; norm_num
    | succ j hj ih =>
      have h1 := Nat.add_one_mul_choose_eq (2 * j + 1) j
      have h2 : (2 * j + 1).choose j * (j + 1) = (2 * j).choose j * (2 * j + 1) := by
        have hsym : (2 * j + 1).choose (j + 1) = (2 * j + 1).choose j := by
          rw [← Nat.choose_symm (by omega : j ≤ 2 * j + 1),
            show 2 * j + 1 - j = j + 1 by omega]
        have hstep := Nat.add_one_mul_choose_eq (2 * j) j
        rw [hsym, mul_comm (2 * j + 1)] at hstep; exact hstep.symm
      have h22 : 2 * (j + 1) = 2 * j + 1 + 1 := by ring
      have hid : (j + 1) * (2 * (j + 1)).choose (j + 1) = 2 * (2 * j + 1) * (2 * j).choose j := by
        refine Nat.eq_of_mul_eq_mul_right (Nat.succ_pos j) ?_
        calc (j + 1) * (2 * (j + 1)).choose (j + 1) * (j + 1)
            = (j + 1) * ((2 * j + 1 + 1).choose (j + 1) * (j + 1)) := by rw [h22]; ring
          _ = (j + 1) * ((2 * j + 1 + 1) * (2 * j + 1).choose j) := by rw [← h1]
          _ = (2 * j + 1 + 1) * ((2 * j + 1).choose j * (j + 1)) := by ring
          _ = (2 * j + 1 + 1) * ((2 * j).choose j * (2 * j + 1)) := by rw [h2]
          _ = 2 * (2 * j + 1) * (2 * j).choose j * (j + 1) := by ring
      have h3m : (j + 1) * (3 * (2 * j).choose j) ≤ (j + 1) * (2 * (j + 1)).choose (j + 1) := by
        rw [hid]
        calc (j + 1) * (3 * (2 * j).choose j) = (3 * (j + 1)) * (2 * j).choose j := by ring
          _ ≤ (2 * (2 * j + 1)) * (2 * j).choose j := Nat.mul_le_mul_right _ (by omega)
      have hstep := Nat.le_of_mul_le_mul_left h3m (Nat.succ_pos j)
      rw [pow_succ']; omega
  rcases eq_or_lt_of_le hm with rfl | hgt
  · have h8 : Nat.choose 8 4 = 70 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide
    rw [show (2 * 4 : ℕ) = 8 by norm_num, h8, show Real.exp ((4 : ℕ) : ℝ) = Real.exp 1 ^ 4 by
      rw [← Real.exp_nat_mul, mul_one]]
    have hpow := pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 11 / 4)
      (Real.exp_pos 1).le (by norm_num : 4 ≠ 0)
    norm_num at hpow ⊢; linarith
  · rw [show Real.exp (m : ℝ) = Real.exp 1 ^ m by rw [← Real.exp_nat_mul, mul_one]]
    exact (pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by omega)).trans
      (by exact_mod_cast three_pow_lt m (by omega : 5 ≤ m))

/-- **Theorem 1 (Universal Non-Asymptotic Largest Prime-Power `Q⁺(t)` Bound)**. -/
theorem multiplicity_le_of_maxPrimePow {t : ℕ} (ht : 16 ≤ t)
    (hQ : Real.log (t : ℝ) < (maxPrimePow t : ℝ)) :
    (N t : ℝ) ≤ max 6
      (2 * Real.log (t : ℝ) /
        (Real.log (maxPrimePow t : ℝ) - Real.log (Real.log (t : ℝ))) + 2) := by
  have ht2 : 2 ≤ t := by omega
  set L : ℝ := Real.log (t : ℝ)
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
  by_cases hall : ∀ p ∈ leftHalfSet t, p.2 ≤ 3
  · have hcard := ncard_le_of_subset_leftHalfSet_of_snd_le ht2 Set.Subset.rfl hall
    have hN : N t ≤ 6 := (multiplicity_le_two_mul_leftHalf t ht2).trans (by omega)
    exact ((by exact_mod_cast hN : (N t : ℝ) ≤ 6)).trans (le_max_left _ _)
  · push Not at hall; obtain ⟨p₀, hp₀_mem, hp₀_gt⟩ := hall
    have hfin := leftHalfSet_finite ht2
    obtain ⟨⟨n, m⟩, hnm_mem, hnm_max⟩ := Finset.exists_max_image hfin.toFinset Prod.snd
      ⟨p₀, hfin.mem_toFinset.mpr hp₀_mem⟩
    have hnm_lh := hfin.mem_toFinset.mp hnm_mem
    have hchoose : n.choose m = t := hnm_lh.1
    have h2m : 2 * m ≤ n := hnm_lh.2
    have hm4 : 4 ≤ m := by
      have := hnm_max p₀ (hfin.mem_toFinset.mpr hp₀_mem); dsimp only at this; omega
    have hcard := ncard_le_of_subset_leftHalfSet_of_snd_le ht2 Set.Subset.rfl
      fun p hp => hnm_max p (hfin.mem_toFinset.mpr hp)
    have hN_le : N t ≤ 2 * m := (multiplicity_le_two_mul_leftHalf t ht2).trans (by omega)
    have hm_lt_L : (m : ℝ) < L := by
      have hexp : Real.exp (m : ℝ) < (t : ℝ) := (exp_lt_centralBinom hm4).trans_le
        (by rw [← hchoose]; exact_mod_cast Nat.choose_le_choose m h2m)
      exact (Real.log_exp _).symm.trans_lt (Real.log_lt_log (Real.exp_pos _) hexp)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hpow_le : ((maxPrimePow t : ℝ) / L) ^ m ≤ (t : ℝ) :=
      (pow_le_pow_left₀ (by positivity)
        (div_le_div₀ (by positivity)
          (by exact_mod_cast maxPrimePow_le_of_choose_eq (by omega : 1 ≤ n) hchoose)
          hm_pos hm_lt_L.le : (maxPrimePow t : ℝ) / L ≤ (n : ℝ) / m)
        m).trans (by rw [← hchoose]; exact div_pow_le_choose (by omega : m ≤ n))
    have hQ_pos := lt_trans hL_pos hQ
    have hlog_pow := Real.log_le_log (pow_pos (div_pos hQ_pos hL_pos) m) hpow_le
    rw [Real.log_pow, Real.log_div hQ_pos.ne' hL_pos.ne'] at hlog_pow
    have hden_pos : 0 < Real.log (maxPrimePow t : ℝ) - Real.log L :=
      sub_pos.mpr (Real.log_lt_log hL_pos hQ)
    have hm_le := (le_div_iff₀ hden_pos).mpr hlog_pow
    have hNR : (N t : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hN_le
    exact ((by rw [mul_div_assoc]; linarith : (N t : ℝ) ≤
      2 * L / (Real.log (maxPrimePow t : ℝ) - Real.log L) + 2)).trans (le_max_right _ _)

/-- **Theorem 1 (Asymptotic `Q⁺(t)` Corollary)**. -/
theorem multiplicity_isLittleO_sqrt_log_of_maxPrimePow {a : ℕ → ℕ} (ha : Tendsto a atTop atTop)
    (hQ : (fun k => Real.sqrt (Real.log (a k : ℝ))) =o[atTop]
      (fun k => Real.log (maxPrimePow (a k) : ℝ))) :
    (fun k => (N (a k) : ℝ)) =o[atTop] (fun k => Real.sqrt (Real.log (a k : ℝ))) := by
  rw [Asymptotics.isLittleO_iff]; intro ε hε
  have hQc := (Asymptotics.isLittleO_iff.mp hQ) (lt_min (by norm_num : (0 : ℝ) < 1 / 2)
    (by positivity : 0 < ε / 8))
  have hlog_tend : Tendsto (fun k => Real.log (a k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ha)
  filter_upwards [hQc, ha.eventually_ge_atTop 16,
    hlog_tend.eventually_ge_atTop (max 4096 ((6 / ε) ^ 2))] with k hQk ha16 hL_ge
  set L : ℝ := Real.log (a k : ℝ)
  have hL_4096 : 4096 ≤ L := le_trans (le_max_left _ _) hL_ge
  have hL_pos : 0 < L := by linarith
  have hsqL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hQ2 : (2 : ℝ) ≤ (maxPrimePow (a k) : ℝ) := by
    have hp_mem : (a k).minFac ∈ (a k).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩
    have : Fact (a k).minFac.Prime := ⟨Nat.minFac_prime (by omega)⟩
    have h2 : 2 ≤ maxPrimePow (a k) := (Nat.minFac_prime (by omega)).two_le.trans
      (((pow_one _).symm.trans_le (Nat.pow_le_pow_right (Nat.minFac_prime (by omega)).pos
        (one_le_padicValNat_of_dvd (by omega) (Nat.minFac_dvd _)))).trans
        (Finset.le_sup (f := fun p => p ^ padicValNat p (a k)) hp_mem))
    exact_mod_cast h2
  have hlogQ_pos : 0 < Real.log (maxPrimePow (a k) : ℝ) := Real.log_pos (by linarith)
  rw [Real.norm_of_nonneg hsqL_pos.le, Real.norm_of_nonneg hlogQ_pos.le] at hQk
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hsqL_pos.le]
  have hlogL_le_sq : Real.log L ≤ Real.sqrt L := by
    have h1 := Real.log_le_rpow_div hL_pos.le (by norm_num : (0 : ℝ) < 1 / 4)
    have hr := Real.rpow_le_rpow (by positivity) (by norm_num; linarith : (8 : ℝ) ^ (4 : ℕ) ≤ L)
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hr; norm_num at hr
    have hsq_eq : Real.sqrt L = L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL_pos]; congr 1; norm_num
    nlinarith [Real.rpow_pos_of_pos hL_pos (1 / 4 : ℝ)]
  have hlogQ_ge_2sq : 2 * Real.sqrt L ≤ Real.log (maxPrimePow (a k) : ℝ) := by
    linarith [hQk.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hlogQ_pos.le)]
  have hlogQ_ge_eps : (8 / ε) * Real.sqrt L ≤ Real.log (maxPrimePow (a k) : ℝ) := by
    have h1 := hQk.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hlogQ_pos.le)
    rw [div_mul_eq_mul_div, div_le_iff₀ hε]; linarith
  have hQ_gt_L : L < (maxPrimePow (a k) : ℝ) := by
    have hexp := Real.exp_lt_exp.mpr (by linarith : Real.log L < Real.log (maxPrimePow (a k) : ℝ))
    rwa [Real.exp_log hL_pos, Real.exp_log (by linarith)] at hexp
  have hsq_ge_eps : 6 / ε ≤ Real.sqrt L := by
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ 6 / ε)] using
      Real.sqrt_le_sqrt (le_trans (le_max_right _ _) hL_ge)
  have hden_ge : (4 / ε) * Real.sqrt L ≤ Real.log (maxPrimePow (a k) : ℝ) - Real.log L := by
    have hhalf : (4 / ε) * Real.sqrt L = (1 / 2) * ((8 / ε) * Real.sqrt L) := by ring
    linarith [hlogL_le_sq, hlogQ_ge_2sq, hlogQ_ge_eps, hhalf]
  have hfrac_le :
      2 * L / (Real.log (maxPrimePow (a k) : ℝ) - Real.log L) ≤ (ε / 2) * Real.sqrt L :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < (4 / ε) * Real.sqrt L)
      hden_ge).trans_eq (by
        have hL_sq : L = Real.sqrt L * Real.sqrt L := (Real.mul_self_sqrt hL_pos.le).symm
        rw [div_eq_iff (by positivity : ((4 / ε) * Real.sqrt L) ≠ 0)]
        conv_lhs => rw [hL_sq]
        field_simp [hε.ne']; ring)
  have hgoal2 : 2 * L / (Real.log (maxPrimePow (a k) : ℝ) - Real.log L) + 2 ≤ ε * Real.sqrt L := by
    have h6 := (div_le_iff₀' hε).mp hsq_ge_eps
    linarith
  exact (multiplicity_le_of_maxPrimePow ha16 hQ_gt_L).trans
    (max_le ((div_le_iff₀' hε).mp hsq_ge_eps) hgoal2)

/-! ## Section 4: Theorem 2 — Mahler Small-`ω(t)` Cap & Normal-Order `O(√(log log t))` Bound -/

/-- **Theorem 2 (Mahler Small-`ω(t)` Column Cap)**. -/
theorem snd_le_five_fourths_omega_of_choose_eq {t n m : ℕ} (ht : 16 ≤ t)
    (hL : 16 ≤ Real.log (t : ℝ))
    (hW : 10 * (omegaNat t : ℝ) * Real.log (Real.log (t : ℝ)) ≤ Real.log (t : ℝ))
    (hmem : (n, m) ∈ leftHalfSet t) : 4 * m ≤ 5 * omegaNat t := by
  have ht2 : 2 ≤ t := by omega
  have ht_ne : t ≠ 0 := by omega
  set L := Real.log (t : ℝ); set W := omegaNat t
  have hm1 := (solution_bounds ht2 hmem.1).1
  have h2m := hmem.2; have hn1 : 1 ≤ n := by omega
  have hW_pos : 0 < W := Finset.card_pos.mpr ⟨t.minFac,
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd t, ht_ne⟩⟩
  have ht_le_pow : t ≤ n ^ W := by
    have hprod : ∏ p ∈ t.primeFactors, p ^ t.factorization p = t := by
      rw [← Nat.prod_factorization_eq_prod_primeFactors, Nat.prod_factorization_pow_eq_self ht_ne]
    calc t = ∏ p ∈ t.primeFactors, p ^ t.factorization p := hprod.symm
      _ ≤ ∏ _p ∈ t.primeFactors, n := Finset.prod_le_prod' fun p hp => by
          rw [Nat.factorization_def t (Nat.prime_of_mem_primeFactors hp)]
          exact pow_padicValNat_le_of_choose_eq (Nat.prime_of_mem_primeFactors hp) hn1 hmem.1
      _ = n ^ W := Finset.prod_const n
  have hL_le_Wlogn : L ≤ (W : ℝ) * Real.log (n : ℝ) := by
    have hlog := Real.log_le_log (by exact_mod_cast (show 0 < t by omega) : (0 : ℝ) < (t : ℝ))
      (by exact_mod_cast ht_le_pow : (t : ℝ) ≤ (n : ℝ) ^ W)
    rwa [Real.log_pow] at hlog
  have h10_logL : 10 * Real.log L ≤ Real.log (n : ℝ) :=
    le_of_mul_le_mul_left (by linarith) (Nat.cast_pos.mpr hW_pos : (0 : ℝ) < W)
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith [Real.log_pos (by linarith : 1 < L)]
  have hm_le_2L : (m : ℝ) ≤ 2 * L := by
    have h2pow : (2 : ℝ) ^ m ≤ (t : ℝ) := by
      have h1 : (((2 * m : ℕ) : ℝ) / (m : ℝ)) ^ m ≤ ((2 * m).choose m : ℝ) :=
        div_pow_le_choose (by omega)
      rw [show (((2 * m : ℕ) : ℝ) / (m : ℝ)) = 2 by
        push_cast; field_simp [(Nat.cast_ne_zero.mpr (by omega : m ≠ 0))]] at h1
      exact h1.trans (by rw [← hmem.1]; exact_mod_cast Nat.choose_le_choose m h2m)
    have hlog2p := Real.log_le_log (by positivity) h2pow
    rw [Real.log_pow] at hlog2p
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) m]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hlogm_le : Real.log (m : ℝ) ≤ (1 / 5 : ℝ) * Real.log (n : ℝ) := by
    have h1 := Real.log_le_log hm_pos hm_le_2L
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ L)]
  have hlog_div := Real.log_le_log (pow_pos (div_pos hn_pos hm_pos) m)
    (hmem.1 ▸ div_pow_le_choose (by omega : m ≤ n))
  rw [Real.log_pow, Real.log_div hn_pos.ne' hm_pos.ne'] at hlog_div
  have h45 : ((4 / 5 : ℝ) * (m : ℝ)) * Real.log (n : ℝ) ≤ (W : ℝ) * Real.log (n : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : (4 / 5 : ℝ) * Real.log (n : ℝ) ≤
      Real.log (n : ℝ) - Real.log (m : ℝ)) hm_pos.le]
  exact_mod_cast (by linarith [le_of_mul_le_mul_right h45 hlogn_pos] : (4 : ℝ) * m ≤ 5 * W)

/-- **Theorem 2 (Normal-Order `O(√(log log t))` Bound)**. -/
theorem multiplicity_isBigO_sqrt_loglog_of_omega_isBigO_loglog {a : ℕ → ℕ}
    (ha : Tendsto a atTop atTop)
    (hW : (fun k => (omegaNat (a k) : ℝ)) =O[atTop] (fun k => Real.log (Real.log (a k : ℝ)))) :
    (fun k => (N (a k) : ℝ)) =O[atTop] (fun k => Real.sqrt (Real.log (Real.log (a k : ℝ)))) := by
  obtain ⟨C_W, hC_W⟩ := Asymptotics.isBigO_iff.mp hW
  set B : ℝ := max 1 C_W
  have hB1 : 1 ≤ B := le_max_left _ _; have hB_pos : 0 < B := by linarith
  have hlog_tend : Tendsto (fun k => Real.log (a k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ha)
  have hloglog_tend : Tendsto (fun k => Real.log (Real.log (a k : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_tend
  refine IsBigO.of_bound (40 * Real.sqrt B) ?_
  filter_upwards [hC_W, ha.eventually_ge_atTop 16,
    hlog_tend.eventually_ge_atTop (max 16 ((512 * B ^ 2) ^ 4)),
    hloglog_tend.eventually_ge_atTop 1] with k hWk ha16 hL_ge hLL1
  set t := a k; set L := Real.log (t : ℝ); set LL := Real.log L; set W := omegaNat t
  have hL16 : 16 ≤ L := le_trans (le_max_left _ _) hL_ge
  have hL_pos : 0 < L := by linarith
  have hLL_pos : 0 < LL := by linarith
  have hsqLL1 : 1 ≤ Real.sqrt LL := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hLL1
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hLL_pos.le] at hWk
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hW_le_BLL : (W : ℝ) ≤ B * LL :=
    hWk.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C_W) hLL_pos.le)
  set u := L ^ ((1 : ℝ) / 4)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hL_pos _
  have hu_ge : 512 * B ^ 2 ≤ u := by
    have hr := Real.rpow_le_rpow (by positivity) (le_trans (le_max_right _ _) hL_ge)
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hr; norm_num at hr; exact hr
  have hu4 : u ^ 4 = L := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
  have hLL_le_4u : LL ≤ 4 * u := by
    linarith [Real.log_le_rpow_div hL_pos.le (by norm_num : (0 : ℝ) < 1 / 4)]
  have hMahler_hyp : 10 * (W : ℝ) * LL ≤ L := by
    have h1 : 10 * (W : ℝ) * LL ≤ 10 * B * LL ^ 2 := by nlinarith only [hW_le_BLL, hLL_pos]
    have h2 : LL ^ 2 ≤ 16 * u ^ 2 := by nlinarith only [hLL_le_4u, hLL_pos, hu_pos]
    have hu1 : 1 ≤ u := by nlinarith only [hu_ge, hB1]
    have h3 : 160 * B ≤ u ^ 2 := by nlinarith only [hu_ge, hB1, hu1]
    nlinarith only [h1, h2, h3, hu_pos, hB_pos, hu4]
  have hMahler : ∀ p ∈ leftHalfSet t, 4 * p.2 ≤ 5 * W := fun p hp =>
    snd_le_five_fourths_omega_of_choose_eq ha16 hL16 hMahler_hyp hp
  by_cases hW16 : W < 16
  · have hcard := ncard_le_of_subset_leftHalfSet_of_snd_le (by omega : 2 ≤ t) Set.Subset.rfl
      (M := 18) fun p hp => by have := hMahler p hp; omega
    have hN := (multiplicity_le_two_mul_leftHalf t (by omega : 2 ≤ t)).trans (by omega : 2 * _ ≤ 36)
    have hsq1 : 1 ≤ Real.sqrt B * Real.sqrt LL :=
      one_le_mul_of_one_le_of_one_le
        (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hB1) hsqLL1
    have h40 : (40 : ℝ) ≤ 40 * Real.sqrt B * Real.sqrt LL := by nlinarith only [hsq1]
    exact ((by exact_mod_cast hN : (N t : ℝ) ≤ 36).trans (by norm_num : (36 : ℝ) ≤ 40)).trans h40
  · have hW_ge16 : 16 ≤ W := by omega
    have hWR_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (show 0 < W by omega)
    have hW_le_4Bu : (W : ℝ) ≤ 4 * B * u := by
      nlinarith only [hW_le_BLL, hLL_le_4u, hB_pos]
    have hW2_le : 4 * (W : ℝ) ^ 2 ≤ 64 * B ^ 2 * u ^ 2 := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hW_le_4Bu 2
      nlinarith only [hsq]
    have hsqW_ge4 : 4 ≤ Real.sqrt (W : ℝ) := by
      simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)] using
        Real.sqrt_le_sqrt (by exact_mod_cast (show 16 ≤ W by omega) : (4 : ℝ) ^ 2 ≤ W)
    set m_cut := Nat.ceil (8 * Real.sqrt (W : ℝ))
    let S_lo : Set (ℕ × ℕ) := {p ∈ leftHalfSet t | p.2 ≤ m_cut}
    let S_hi : Set (ℕ × ℕ) := {p ∈ leftHalfSet t | m_cut < p.2}
    have hcard_split : (leftHalfSet t).ncard ≤ S_lo.ncard + S_hi.ncard :=
      (Set.ncard_le_ncard (fun p hp => (le_or_gt p.2 m_cut).elim (fun h => Or.inl ⟨hp, h⟩)
        (fun h => Or.inr ⟨hp, h⟩)) (((leftHalfSet_finite (by omega)).subset fun _ h => h.1).union
        ((leftHalfSet_finite (by omega)).subset fun _ h => h.1))).trans (Set.ncard_union_le _ _)
    have hlo_nat := ncard_le_of_subset_leftHalfSet_of_snd_le (by omega : 2 ≤ t)
      (S := S_lo) (M := m_cut) (fun _ h => h.1) (fun _ h => h.2)
    have hlo_le : (S_lo.ncard : ℝ) ≤ 8 * Real.sqrt (W : ℝ) + 1 :=
      (by exact_mod_cast hlo_nat : (S_lo.ncard : ℝ) ≤ m_cut).trans
        (Nat.ceil_lt_add_one (by positivity)).le
    set r := S_hi.ncard
    have hr_le_bound : (r : ℝ) ≤ 3 + 2 * Real.sqrt (W : ℝ) := by
      by_cases hr4 : r < 4
      · exact (by exact_mod_cast (by omega : r ≤ 3) : (r : ℝ) ≤ 3).trans
          (le_add_of_nonneg_right (by positivity))
      · have hr_ge4 : 4 ≤ r := by omega
        obtain ⟨ns, ms, hms_mono, hmem⟩ :=
          SingmastersConjecture.Outer.exists_ordered_solutions_of_subset_leftHalf (by omega : 2 ≤ t)
            (show S_hi ⊆ leftHalfSet t from fun _ hp => hp.1)
        have hms_gt_cut : ∀ i : Fin r, 8 * Real.sqrt (W : ℝ) < (ms i : ℝ) := fun i =>
          (Nat.le_ceil _).trans_lt (by exact_mod_cast (hmem i).2)
        have hms_ge2 : ∀ i : Fin r, 2 ≤ ms i := fun i => by
          exact_mod_cast (by linarith only [hms_gt_cut i, hsqW_ge4] : (2 : ℝ) ≤ ms i)
        have hms_le_2W : ∀ i : Fin r, ms i ≤ 2 * W := fun i => by
          have := hMahler _ (hmem i).1; omega
        let m_r := ms ⟨r - 1, by omega⟩; let n_1 := ns ⟨0, by omega⟩
        have hmr_ge2 : 2 ≤ m_r := hms_ge2 ⟨r - 1, by omega⟩
        have hr_le_mr := SingmastersConjecture.Outer.card_le_last_col (by omega : 2 ≤ t)
          (fun _ h => h.1) ns ms hms_mono hmem (by omega)
        have hmr_le_2W := hms_le_2W ⟨r - 1, by omega⟩
        have hrm_le : ((r * m_r : ℕ) : ℝ) ≤ 64 * B ^ 2 * u ^ 2 := by
          have hr2W := hr_le_mr.trans hmr_le_2W
          exact ((by exact_mod_cast (Nat.mul_le_mul hr2W hmr_le_2W |>.trans_eq (by ring) :
            r * m_r ≤ 4 * W ^ 2) : ((r * m_r : ℕ) : ℝ) ≤ 4 * W ^ 2)).trans hW2_le
        have hrm_pos : (0 : ℝ) < ((r * m_r : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
        have hlog_rm_le : Real.log ((r * m_r : ℕ) : ℝ) ≤ 64 * B ^ 2 + 2 * u := by
          have h1 := Real.log_le_log hrm_pos hrm_le
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat] at h1
          have hlog1 : Real.log (64 * B ^ 2) ≤ 64 * B ^ 2 :=
            (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
          have hlog2 : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
          linarith only [h1, hlog1, hlog2]
        set η : ℝ := L / (4 * (W : ℝ) ^ 2) - 3
        have hL_4W2_ge : 8 * u ≤ L / (4 * (W : ℝ) ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          calc 8 * u * (4 * (W : ℝ) ^ 2) ≤ 8 * u * (64 * B ^ 2 * u ^ 2) :=
                mul_le_mul_of_nonneg_left hW2_le (by positivity)
            _ = (512 * B ^ 2) * u ^ 3 := by ring
            _ ≤ u * u ^ 3 := mul_le_mul_of_nonneg_right hu_ge (by positivity)
            _ = L := by rw [← hu4]; ring
        have hB2_ge1 : 1 ≤ B ^ 2 := by nlinarith only [hB1]
        have hlog_rm_le_η : Real.log ((r * m_r : ℕ) : ℝ) ≤ η := by
          dsimp only [η]; linarith only [hlog_rm_le, hL_4W2_ge, hu_ge, hB2_ge1]
        have hrm_gt1 : (1 : ℝ) < ((r * m_r : ℕ) : ℝ) := by
          exact_mod_cast (by have := Nat.mul_le_mul hr_ge4 hmr_ge2; omega : 1 < r * m_r)
        have hη_pos : 0 < η := lt_of_lt_of_le (Real.log_pos hrm_gt1) hlog_rm_le_η
        have hsep_log : ∀ (i : ℕ) (hi : i + 1 < r),
            η ≤ Real.log ((ns ⟨i, by omega⟩ : ℝ) / (ns ⟨i + 1, hi⟩ : ℝ)) := fun i hi => by
          let i1 : Fin r := ⟨i, by omega⟩; let i2 : Fin r := ⟨i + 1, hi⟩
          have hconsec := (consecutive_solution_log_ratio_ge (hms_ge2 i1)
            (hms_mono (show i1 < i2 by change i < i + 1; omega)) (hmem i1).1.2 (hmem i2).1.2
            (hmem i1).1.1 (hmem i2).1.1).2
          have hm1_pos : (0 : ℝ) < (ms i1 : ℝ) := by
            have := hms_ge2 i1; exact_mod_cast (show 0 < ms i1 by omega)
          have hm2_pos : (0 : ℝ) < (ms i2 : ℝ) := by
            have := hms_ge2 i2; exact_mod_cast (show 0 < ms i2 by omega)
          have hterm1 : L / (4 * (W : ℝ) ^ 2) ≤ L / ((ms i1 : ℝ) * (ms i2 : ℝ)) := by
            have hmul : (ms i1 : ℝ) * (ms i2 : ℝ) ≤ 4 * (W : ℝ) ^ 2 :=
              (mul_le_mul (by exact_mod_cast hms_le_2W i1 : (ms i1 : ℝ) ≤ 2 * (W : ℝ))
                (by exact_mod_cast hms_le_2W i2 : (ms i2 : ℝ) ≤ 2 * (W : ℝ))
                (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
            exact div_le_div_of_nonneg_left hL_pos.le (mul_pos hm1_pos hm2_pos) hmul
          have hterm2 : 1 / (ms i1 : ℝ) ≤ 1 :=
            (div_le_one hm1_pos).mpr (by
              have := hms_ge2 i1; exact_mod_cast (show 1 ≤ ms i1 by omega))
          have hLm2 : 1 ≤ L / (ms i2 : ℝ) := by
            rw [le_div_iff₀ hm2_pos]
            have hu1 : 1 ≤ u := by nlinarith only [hu_ge, hB1]
            have h3 : 8 * B * u ≤ u ^ 4 := by
              have hB_le : 8 * B ≤ u := by nlinarith only [hu_ge, hB1]
              have hu13 : u ≤ u ^ 3 := le_self_pow₀ hu1 (by decide)
              nlinarith only [hB_le, hu13, hu_pos]
            have hms2_le : (ms i2 : ℝ) ≤ 2 * (W : ℝ) := by exact_mod_cast hms_le_2W i2
            linarith only [hms2_le, hW_le_4Bu, h3, hu4]
          have hterm3 : 2 * Real.exp (1 - L / (ms i2 : ℝ)) ≤ 2 := by
            linarith only [Real.exp_le_one_iff.mpr (by linarith only [hLm2] : 1 - L / (ms i2 :
              ℝ) ≤ 0)]
          dsimp only [η]; linarith only [hconsec, hterm1, hterm2, hterm3]
        set Y := Real.exp (L / (4 * (W : ℝ)))
        have hY_pos : 0 < Y := Real.exp_pos _
        have hsr_mr_pos : 0 < Real.sqrt (r : ℝ) * (m_r : ℝ) := by
          have : 0 < r := by omega
          have : 0 < m_r := by omega
          positivity
        have hsr_mr_le_rm : Real.sqrt (r : ℝ) * (m_r : ℝ) ≤ ((r * m_r : ℕ) : ℝ) := by
          have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
          have hsq : Real.sqrt (r : ℝ) ≤ (r : ℝ) :=
            (Real.sqrt_le_sqrt (by nlinarith only [hr1])).trans_eq (Real.sqrt_sq (by linarith
              only [hr1]))
          push_cast; exact mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _)
        have hL_8W : 16 * u ≤ L / (8 * (W : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          have hu1 : 1 ≤ u := by nlinarith only [hu_ge, hB1]
          have hB_le : 512 * B ≤ u := by nlinarith only [hu_ge, hB1]
          have hstep : 512 * B * u ^ 2 ≤ u ^ 4 := by
            have hu12 : u ≤ u ^ 2 := by nlinarith only [hu1]
            nlinarith only [hB_le, sq_nonneg u, hu12]
          nlinarith only [mul_le_mul_of_nonneg_left hW_le_4Bu (by positivity : 0 ≤ 128 * u),
            hstep, hu4]
        have hlog_sr_mr : Real.log (Real.sqrt (r : ℝ) * (m_r : ℝ)) ≤ L / (8 * (W : ℝ)) := by
          have h1 := Real.log_le_log hsr_mr_pos hsr_mr_le_rm
          linarith only [h1, hlog_rm_le, hL_8W, hu_ge, hB2_ge1]
        have hlog_Y_denom :
            L / (8 * (W : ℝ)) ≤ Real.log (Y / (Real.sqrt (r : ℝ) * (m_r : ℝ))) := by
          have hhalf : L / (4 * (W : ℝ)) - L / (8 * (W : ℝ)) = L / (8 * (W : ℝ)) := by ring
          rw [Real.log_div hY_pos.ne' hsr_mr_pos.ne', Real.log_exp]
          linarith only [hlog_sr_mr, hhalf]
        have hY_gt : Real.sqrt (r : ℝ) * (m_r : ℝ) < Y := (one_lt_div hsr_mr_pos).mp
          ((Real.log_pos_iff (div_pos hY_pos hsr_mr_pos).le).mp
            (lt_of_lt_of_le (by positivity) hlog_Y_denom))
        have hD := SingmastersConjecture.Outer.allPrimePows_bulk_smoothness_dichotomy
          (by omega : 2 ≤ r) ns ms hms_mono hms_ge2 (fun i => (hmem i).1.2)
          (fun i => (hmem i).1.1) hη_pos hsep_log hY_gt
        have hnotE1 : ¬ (allRoughPart Y t ≤ 2 * r * m_r * n_1) := fun hE1 => by
          have hlogR : (3 / 4 : ℝ) * L ≤ Real.log (allRoughPart Y t : ℝ) := by
            have h := log_allRoughPart_ge (by omega : 1 ≤ t) (Y := Y) (Real.one_le_exp (by
              positivity))
            dsimp only [Y] at h
            rw [Real.log_exp, show (W : ℝ) * (L / (4 * (W : ℝ))) = L / 4 by
              field_simp [hWR_pos.ne']] at h
            linarith only [h]
          let m_1 := ms ⟨0, by omega⟩
          have hm1_pos : (0 : ℝ) < (m_1 : ℝ) := by
            have := hms_ge2 ⟨0, by omega⟩; exact_mod_cast (show 0 < m_1 by omega)
          have hn1_pos : (0 : ℝ) < (n_1 : ℝ) := by
            have := (hmem ⟨0, by omega⟩).1.2; have := hms_ge2 ⟨0, by omega⟩
            exact_mod_cast (show 0 < n_1 by omega)
          have hlog_n1m1 : Real.log ((n_1 : ℝ) / (m_1 : ℝ)) ≤ L / 32 := by
            have hm1_le_n1 : m_1 ≤ n_1 := by have := (hmem ⟨0, by omega⟩).1.2; omega
            have hlog1 := Real.log_le_log (pow_pos (div_pos hn1_pos hm1_pos) m_1)
              ((hmem ⟨0, by omega⟩).1.1 ▸ div_pow_le_choose hm1_le_n1)
            rw [Real.log_pow] at hlog1
            exact ((le_div_iff₀' hm1_pos).mpr hlog1).trans (div_le_div_of_nonneg_left hL_pos.le
              (by norm_num) (by linarith only [hms_gt_cut ⟨0, by omega⟩,
                hsqW_ge4] : 32 ≤ (m_1 : ℝ)))
          have h2rm_pos : (0 : ℝ) < ((2 * r * m_r * m_1 : ℕ) : ℝ) := by
            have := hms_ge2 ⟨0, by omega⟩
            exact Nat.cast_pos.mpr
              (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega))
          have h2rm_le : ((2 * r * m_r * m_1 : ℕ) : ℝ) ≤ 1024 * B ^ 3 * u ^ 3 := by
            have hr2W := hr_le_mr.trans hmr_le_2W
            have hm1_le := hms_le_2W ⟨0, by omega⟩
            have hnat : 2 * r * m_r * m_1 ≤ 16 * W ^ 3 := by
              have h1 := Nat.mul_le_mul (Nat.mul_le_mul hr2W hmr_le_2W) hm1_le
              calc 2 * r * m_r * m_1 = 2 * (r * m_r * m_1) := by ring
                _ ≤ 2 * (2 * W * (2 * W) * (2 * W)) := Nat.mul_le_mul_left 2 h1
                _ = 16 * W ^ 3 := by ring
            have hW3 : (W : ℝ) ^ 3 ≤ 64 * B ^ 3 * u ^ 3 :=
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hW_le_4Bu 3).trans_eq (by ring)
            have hnatR : ((2 * r * m_r * m_1 : ℕ) : ℝ) ≤ 16 * (W : ℝ) ^ 3 := by exact_mod_cast hnat
            linarith only [hnatR, hW3]
          have hlog_2rm : Real.log ((2 * r * m_r * m_1 : ℕ) : ℝ) ≤ L / 4 := by
            have h1 := Real.log_le_log h2rm_pos h2rm_le
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat] at h1
            have hlog1 : Real.log (1024 * B ^ 3) ≤ 1024 * B ^ 3 :=
              (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
            have hlog2 : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
            have hu2 : 4096 * B ^ 3 + 12 ≤ u ^ 2 := by
              have hB34 := pow_le_pow_right₀ hB1 (by decide : 3 ≤ 4)
              have hu2_ge := pow_le_pow_left₀ (by positivity) hu_ge 2
              have hB4_ge1 : 1 ≤ B ^ 4 := one_le_pow₀ hB1
              linarith only [hB34, hu2_ge, hB4_ge1]
            have hstep : 4 * (1024 * B ^ 3 + 3 * u) ≤ u ^ 4 := by
              have hu1 : 1 ≤ u := by nlinarith only [hu_ge, hB1]
              have hB3_nn : 0 ≤ B ^ 3 := by positivity
              have h3u : 4 * (1024 * B ^ 3 + 3 * u) ≤ (4096 * B ^ 3 + 12) * u := by
                nlinarith only [hu1, hB3_nn]
              have hmul := mul_le_mul hu2 (by nlinarith only [hu1] : u ≤ u ^ 2) hu_pos.le
                (sq_nonneg u)
              linarith only [h3u, hmul]
            linarith only [h1, hlog1, hlog2, hstep, hu4]
          have hprod_eq : ((2 * r * m_r * n_1 : ℕ) : ℝ) =
              ((2 * r * m_r * m_1 : ℕ) : ℝ) * ((n_1 : ℝ) / (m_1 : ℝ)) := by
            push_cast; field_simp [hm1_pos.ne']
          have hlog_rhs : Real.log ((2 * r * m_r * n_1 : ℕ) : ℝ) ≤ L / 4 + L / 32 := by
            rw [hprod_eq, Real.log_mul h2rm_pos.ne' (div_pos hn1_pos hm1_pos).ne']
            linarith only [hlog_2rm, hlog_n1m1]
          have hlog_E1 := Real.log_le_log (Nat.cast_pos.mpr (allRoughPart_pos Y t))
            (by exact_mod_cast hE1 : (allRoughPart Y t : ℝ) ≤ ((2 * r * m_r * n_1 : ℕ) : ℝ))
          linarith only [hlogR, hlog_rhs, hlog_E1, hL_pos]
        have hE2 := hD.resolve_left hnotE1
        have hg_eq1 : Nat.ceil (Real.log ((r * m_r : ℕ) : ℝ) / η) = 1 := by
          have hge1 := Nat.ceil_pos.mpr (div_pos (Real.log_pos hrm_gt1) hη_pos)
          have hle1 : Nat.ceil (Real.log ((r * m_r : ℕ) : ℝ) / η) ≤ 1 :=
            Nat.ceil_le.mpr (by simpa using (div_le_one hη_pos).mpr hlog_rm_le_η)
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
            have := (hmem ⟨0, by omega⟩).1.2; have := hms_ge2 ⟨0, by omega⟩
            exact_mod_cast (show 0 < n_1 by omega)
          have hm1_le_n1 : m_1 ≤ n_1 := by have := (hmem ⟨0, by omega⟩).1.2; omega
          have hlog1 := Real.log_le_log (pow_pos (div_pos hn1_pos hm1_pos) m_1)
            ((hmem ⟨0, by omega⟩).1.1 ▸ div_pow_le_choose hm1_le_n1)
          rw [Real.log_pow] at hlog1
          exact (Real.log_le_log (div_pos hn1_pos (lt_of_lt_of_le hm1_pos hm1_le))
            (div_le_div_of_nonneg_left hn1_pos.le hm1_pos hm1_le)).trans
            (((le_div_iff₀' hm1_pos).mpr hlog1).trans
              (div_le_div_of_nonneg_left hL_pos.le (by positivity) (hms_gt_cut ⟨0, by omega⟩).le))
        have hfrac_le : 2 * Real.log ((n_1 : ℝ) / ((m_r - 1 : ℕ) : ℝ)) /
            Real.log (Y / (Real.sqrt (r : ℝ) * (m_r : ℝ))) ≤ 2 * Real.sqrt (W : ℝ) := by
          have hden_pos : 0 < L / (8 * (W : ℝ)) := by positivity
          have hratio : (2 * (L / (8 * Real.sqrt (W : ℝ)))) / (L / (8 * (W : ℝ))) =
              2 * Real.sqrt (W : ℝ) := by
            have hsq := Real.mul_self_sqrt (Nat.cast_nonneg W)
            field_simp [hL_pos.ne', hWR_pos.ne', (Real.sqrt_pos.mpr hWR_pos).ne']
            linarith only [hsq]
          by_cases hnn : 0 ≤ Real.log ((n_1 : ℝ) / ((m_r - 1 : ℕ) : ℝ))
          · exact (div_le_div₀ (by positivity) (by linarith only [hlog_n1_le]) hden_pos
              hlog_Y_denom).trans_eq hratio
          · exact (div_nonpos_of_nonpos_of_nonneg (by linarith only [hnn])
              (hden_pos.le.trans hlog_Y_denom)).trans (by positivity)
        exact hE2.trans (max_le (by linarith only [Real.sqrt_nonneg (W : ℝ)])
          (by linarith only [hfrac_le]))
    have hNR : (N t : ℝ) ≤ 2 * ((S_lo.ncard : ℝ) + (r : ℝ)) := by
      have h1 := (multiplicity_le_two_mul_leftHalf t (by omega)).trans
        (Nat.mul_le_mul_left 2 hcard_split)
      have h2 : (N t : ℝ) ≤ ((2 * (S_lo.ncard + r) : ℕ) : ℝ) := Nat.cast_le.mpr h1
      push_cast at h2; exact h2
    have hsqW_le : Real.sqrt (W : ℝ) ≤ Real.sqrt B * Real.sqrt LL :=
      (Real.sqrt_le_sqrt hW_le_BLL).trans_eq (Real.sqrt_mul hB_pos.le LL)
    linarith only [hNR, hlo_le, hr_le_bound, hsqW_ge4, hsqW_le]

/-! ## Section 5: Theorem 3 — Rough-Tail, Sub-Primorial `ω(t)`, and Sub-Exponential `rad(t)` -/

protected lemma multiplicity_isLittleO_of_smallWindow {a : ℕ → ℕ} (ha : Tendsto a atTop atTop)
    (hsmall : ∀ {C : ℝ}, 0 < C →
      (fun k => ((smallWindowSet C (a k)).ncard : ℝ)) =o[atTop]
        (fun k => Real.sqrt (Real.log (a k : ℝ)))) :
    (fun k => (N (a k) : ℝ)) =o[atTop] (fun k => Real.sqrt (Real.log (a k : ℝ))) := by
  rw [Asymptotics.isLittleO_iff]; intro ε hε
  obtain ⟨C, hCε, hC3550⟩ := ((SqrtLogBound.tendsto_tailCoeff_atTop.eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 8))).and (eventually_ge_atTop (3550 : ℝ))).exists
  have hsmallO := Asymptotics.isLittleO_iff.mp (hsmall (by linarith : 0 < C))
    (by positivity : (0 : ℝ) < ε / 8)
  obtain ⟨T1, hT1⟩ := multiplicity_le_six_add_two_mul_outer (1 / 12) (by norm_num) (by norm_num)
  obtain ⟨T2, hT2⟩ := SqrtLogBound.leftHalf_tail_bound_of_subinterval
    SqrtLogBound.subintervalBoundProp_holds hC3550 (by positivity : (0 : ℝ) < ε / 16)
  have hlog_tend := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ha)
  have hlog3_tend := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hlog_tend)
  have hsqrt_tend := Real.tendsto_sqrt_atTop.comp hlog_tend
  filter_upwards [hsmallO, hlog3_tend.eventually_ge_atTop (10 ^ 8 : ℝ),
    hsqrt_tend.eventually_ge_atTop (48 / ε), ha.eventually_ge_atTop T1, ha.eventually_ge_atTop T2,
    ha.eventually_ge_atTop 16] with k hsmall hL3 hs htT1 htT2 ht16
  set t := a k
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hsmall
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hmaster : (N t : ℝ) ≤ 6 + 2 * (outerLeftCount (1 / 12) t : ℝ) := by exact_mod_cast hT1 t htT1
  have hsplit := SqrtLogBound.outerLeftCount_le_smallWindow_add_tail ht16 hL3 C
  have htail := hT2 t htT2
  dsimp only [Function.comp_apply] at hs
  have h6 : 6 ≤ ε / 8 * Real.sqrt (Real.log (t : ℝ)) := by linarith [(div_le_iff₀ hε).mp hs]
  have htailC := mul_le_mul_of_nonneg_right
    (by linarith : SqrtLogBound.tailCoeff C + ε / 16 ≤ ε / 8 + ε / 16)
    (Real.sqrt_nonneg (Real.log (t : ℝ)))
  linarith [Real.sqrt_nonneg (Real.log (t : ℝ))]

/-- **Theorem 3A (Global Unconditional Rough-Tail `o(√(log t))` Bound)**. -/
theorem multiplicity_isLittleO_sqrt_log_of_allRoughPart {a : ℕ → ℕ} (ha : Tendsto a atTop atTop)
    (hR : ∀ A : ℝ, 2 ≤ A →
      (fun k => Real.sqrt (Real.log (a k : ℝ))) =o[atTop]
        (fun k => Real.log (allRoughPart (Real.log (a k : ℝ) ^ A) (a k) : ℝ))) :
    (fun k => (N (a k) : ℝ)) =o[atTop] (fun k => Real.sqrt (Real.log (a k : ℝ))) := by
  refine SingmastersConjecture.Outer.multiplicity_isLittleO_of_smallWindow ha fun {C} hC => ?_
  refine SingmastersConjecture.Outer.smallWindow_isLittleO_of_meso ha hC fun {c} hc hcC => ?_
  classical
  rw [Asymptotics.isLittleO_iff]; intro ε hε
  set A := max 2 (1 + 12 * C ^ 2 / (c * ε))
  have hA_ge2 : 2 ≤ A := le_max_left _ _
  have hRA := (Asymptotics.isLittleO_iff.mp (hR A hA_ge2)) (by positivity : (0 : ℝ) < c / 4)
  obtain ⟨L_req, _, hred⟩ := SingmastersConjecture.Outer.mesoWindow_card_le_of_e2 hc hcC hε hA_ge2
    (by linarith [le_max_right 2 (1 + 12 * C ^ 2 / (c * ε))])
  set M_C := max 1 C
  have hMC_ge1 : 1 ≤ M_C := le_max_left _ _; have hC_le_MC : C ≤ M_C := le_max_right _ _
  have hlog_tend := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ha)
  filter_upwards [hRA, ha.eventually_ge_atTop 16, hlog_tend.eventually_ge_atTop
    (max L_req ((max 1 (c * (2 * M_C ^ 3 + 6))) ^ 4))] with k hRk ha16 hL_ge
  set t := a k; set L := Real.log (t : ℝ)
  dsimp only [Function.comp_apply] at hL_ge
  have hL_req := le_trans (le_max_left _ _) hL_ge
  have hL_ge16 : 16 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  have hsqL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hR_ge1 : (1 : ℝ) ≤ (allRoughPart (L ^ A) t : ℝ) := by
    exact_mod_cast allRoughPart_pos (L ^ A) t
  rw [Real.norm_of_nonneg hsqL_pos.le, Real.norm_of_nonneg (Real.log_nonneg hR_ge1)] at hRk
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hsqL_pos.le]
  refine hred t ha16 hL_req fun hr ns ms hms_mono hmem hms_ge2 hsep_log hr_mr hmr_le hY => ?_
  have hD := SingmastersConjecture.Outer.allPrimePows_bulk_smoothness_dichotomy hr ns ms hms_mono
    hms_ge2 (fun i => (hmem i).1.2) (fun i => (hmem i).1.1) (by positivity : 0 < 1 / (2 * C ^ 2))
    hsep_log hY
  refine hD.resolve_left fun hE1 => ?_
  set m_r := ms ⟨(mesoWindowSet c C t).ncard - 1, by omega⟩
  set n_1 := ns ⟨0, by omega⟩; set m_1 := ms ⟨0, by omega⟩
  have hm1_pos : (0 : ℝ) < (m_1 : ℝ) := by
    have := hms_ge2 ⟨0, by omega⟩; exact_mod_cast (show 0 < m_1 by omega)
  have hn1_pos : (0 : ℝ) < (n_1 : ℝ) := by
    have := (hmem ⟨0, by omega⟩).1.2; have := hms_ge2 ⟨0, by omega⟩
    exact_mod_cast (show 0 < n_1 by omega)
  have hlog_n1m1 : Real.log ((n_1 : ℝ) / (m_1 : ℝ)) ≤ Real.sqrt L / c := by
    have hlog1 := Real.log_le_log (pow_pos (div_pos hn1_pos hm1_pos) m_1)
      ((hmem ⟨0, by omega⟩).1.1 ▸ div_pow_le_choose (by have := (hmem ⟨0, by omega⟩).1.2; omega))
    rw [Real.log_pow] at hlog1
    calc Real.log ((n_1 : ℝ) / (m_1 : ℝ)) ≤ L / (m_1 : ℝ) := (le_div_iff₀' hm1_pos).mpr hlog1
      _ ≤ L / (c * Real.sqrt L) := div_le_div_of_nonneg_left hL_pos.le (by positivity)
          (hmem ⟨0, by omega⟩).2.1
      _ = Real.sqrt L / c := by
          have hL_sq : L = Real.sqrt L * Real.sqrt L := (Real.mul_self_sqrt hL_pos.le).symm
          rw [div_eq_div_iff (by positivity) hc.ne']
          conv_lhs => rw [hL_sq]
          ring
  have h2rm_pos : (0 : ℝ) < ((2 * (mesoWindowSet c C t).ncard * m_r * m_1 : ℕ) : ℝ) := by
    have := hms_ge2 ⟨0, by omega⟩; have := hms_ge2 ⟨(mesoWindowSet c C t).ncard - 1, by omega⟩
    exact Nat.cast_pos.mpr
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega))
  have h2rm_le : ((2 * (mesoWindowSet c C t).ncard * m_r * m_1 : ℕ) : ℝ) ≤
      2 * M_C ^ 3 * L ^ ((3 : ℝ) / 2) := by
    have h1 := ((by exact_mod_cast hr_mr : ((mesoWindowSet c C t).ncard : ℝ) ≤ m_r).trans
      hmr_le).trans
      (mul_le_mul_of_nonneg_right hC_le_MC hsqL_pos.le)
    have h2 := hmr_le.trans (mul_le_mul_of_nonneg_right hC_le_MC hsqL_pos.le)
    have h3 := (hmem ⟨0, by omega⟩).2.2.trans (mul_le_mul_of_nonneg_right hC_le_MC hsqL_pos.le)
    have hsq3 : Real.sqrt L * Real.sqrt L * Real.sqrt L = L ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; congr 1; norm_num
    push_cast
    calc 2 * ((mesoWindowSet c C t).ncard : ℝ) * (m_r : ℝ) * (m_1 : ℝ)
        ≤ 2 * (M_C * Real.sqrt L) * (M_C * Real.sqrt L) * (M_C * Real.sqrt L) := by
          have h12 := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
          nlinarith only [mul_le_mul h12 h3 (Nat.cast_nonneg _) (by positivity)]
      _ = 2 * M_C ^ 3 * L ^ ((3 : ℝ) / 2) := by rw [← hsq3]; ring
  have hlog_2rm : Real.log ((2 * (mesoWindowSet c C t).ncard * m_r * m_1 : ℕ) : ℝ) ≤
      Real.sqrt L / c := by
    have h1 := Real.log_le_log h2rm_pos h2rm_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hL_pos] at h1
    have hlogM : Real.log (2 * M_C ^ 3) ≤ 2 * M_C ^ 3 :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hlogL4 : Real.log L ≤ 4 * L ^ ((1 : ℝ) / 4) := by
      linarith only [Real.log_le_rpow_div hL_pos.le (by norm_num : (0 : ℝ) < 1 / 4)]
    have hL14_ge : max 1 (c * (2 * M_C ^ 3 + 6)) ≤ L ^ ((1 : ℝ) / 4) := by
      have hr := Real.rpow_le_rpow (by positivity) (le_trans (le_max_right _ _) hL_ge)
        (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((4 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one] at hr
      exact hr
    have hsq_eq : Real.sqrt L = L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL_pos]; congr 1; norm_num
    have hbound : 2 * M_C ^ 3 + 6 * L ^ ((1 : ℝ) / 4) ≤ Real.sqrt L / c := by
      rw [le_div_iff₀ hc, hsq_eq]
      have hM3_le := le_mul_of_one_le_right (by positivity : 0 ≤ 2 * M_C ^ 3)
        (le_trans (le_max_left _ _) hL14_ge)
      have hA : (2 * M_C ^ 3 + 6 * L ^ ((1 : ℝ) / 4)) * c ≤
          (c * (2 * M_C ^ 3 + 6)) * L ^ ((1 : ℝ) / 4) := by nlinarith only [hM3_le, hc]
      exact hA.trans (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) hL14_ge) (by
        positivity))
    linarith only [h1, hlogM, hlogL4, hbound]
  have hprod_eq : ((2 * (mesoWindowSet c C t).ncard * m_r * n_1 : ℕ) : ℝ) =
      ((2 * (mesoWindowSet c C t).ncard * m_r * m_1 : ℕ) : ℝ) * ((n_1 : ℝ) / (m_1 : ℝ)) := by
    push_cast; field_simp [hm1_pos.ne']
  have hlog_rhs : Real.log ((2 * (mesoWindowSet c C t).ncard * m_r * n_1 : ℕ) : ℝ) ≤
      2 * (Real.sqrt L / c) := by
    rw [hprod_eq, Real.log_mul h2rm_pos.ne' (div_pos hn1_pos hm1_pos).ne']
    linarith only [hlog_2rm, hlog_n1m1]
  have hlog_E1 := Real.log_le_log (Nat.cast_pos.mpr (allRoughPart_pos (L ^ A) t))
    (by exact_mod_cast hE1 : (allRoughPart (L ^ A) t : ℝ) ≤
      ((2 * (mesoWindowSet c C t).ncard * m_r * n_1 : ℕ) : ℝ))
  have hlogR_gt : 4 * (Real.sqrt L / c) ≤ Real.log (allRoughPart (L ^ A) t : ℝ) := by
    rw [mul_div_assoc', div_le_iff₀ hc]; linarith only [hRk]
  linarith only [hlog_rhs, hlog_E1, hlogR_gt, div_pos hsqL_pos hc]

/-- **Theorem 3B (Sub-Primorial `ω(t)` Global `o(√(log t))` Bound)**. -/
theorem multiplicity_isLittleO_sqrt_log_of_omega_littleO {a : ℕ → ℕ} (ha : Tendsto a atTop atTop)
    (hW : (fun k => (omegaNat (a k) : ℝ)) =o[atTop]
      (fun k => Real.log (a k : ℝ) / Real.log (Real.log (a k : ℝ)))) :
    (fun k => (N (a k) : ℝ)) =o[atTop] (fun k => Real.sqrt (Real.log (a k : ℝ))) := by
  refine multiplicity_isLittleO_sqrt_log_of_allRoughPart ha fun A hA => ?_
  rw [Asymptotics.isLittleO_iff]; intro ε hε
  have hA_pos : 0 < A := by linarith
  have hWA := (Asymptotics.isLittleO_iff.mp hW) (by positivity : (0 : ℝ) < 1 / (2 * A))
  have hlog_tend := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ha)
  have hlog2_tend := Real.tendsto_log_atTop.comp hlog_tend
  filter_upwards [hWA, ha.eventually_ge_atTop 2,
    hlog_tend.eventually_ge_atTop (max 4 ((2 / ε) ^ 2)), hlog2_tend.eventually_ge_atTop 1]
    with k hWk ha2 hL_ge hLL1
  set t := a k; set L := Real.log (t : ℝ)
  dsimp only [Function.comp_apply] at hLL1 hL_ge
  have hL4 : 4 ≤ L := le_trans (le_max_left _ _) hL_ge
  have hL_pos : 0 < L := by linarith
  have hLL_pos : 0 < Real.log L := by linarith
  have hsqL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hR_ge1 : (1 : ℝ) ≤ (allRoughPart (L ^ A) t : ℝ) := by
    exact_mod_cast allRoughPart_pos (L ^ A) t
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (div_nonneg hL_pos.le hLL_pos.le)]
    at hWk
  rw [Real.norm_of_nonneg hsqL_pos.le, Real.norm_of_nonneg (Real.log_nonneg hR_ge1)]
  have hlogR := log_allRoughPart_ge (by omega : 1 ≤ t)
    (Real.one_le_rpow (by linarith : 1 ≤ L) hA_pos.le)
  rw [Real.log_rpow hL_pos] at hlogR
  have hWA_mul : (omegaNat t : ℝ) * (A * Real.log L) ≤ L / 2 :=
    (mul_le_mul_of_nonneg_right hWk (by positivity)).trans_eq
      (by field_simp [hA_pos.ne', hLL_pos.ne'])
  have hsq_ge : 2 / ε ≤ Real.sqrt L := by
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ 2 / ε)] using
      Real.sqrt_le_sqrt (le_trans (le_max_right _ _) hL_ge)
  have h2_le : 2 ≤ ε * Real.sqrt L := (div_le_iff₀' hε).mp hsq_ge
  have hsq_le_epsL : Real.sqrt L ≤ ε * (L / 2) := by
    have hL_sq : L = Real.sqrt L * Real.sqrt L := (Real.mul_self_sqrt hL_pos.le).symm
    calc Real.sqrt L = (1 : ℝ) * Real.sqrt L := (one_mul _).symm
      _ ≤ (ε * Real.sqrt L / 2) * Real.sqrt L := mul_le_mul_of_nonneg_right (by linarith)
          hsqL_pos.le
      _ = ε * (Real.sqrt L * Real.sqrt L / 2) := by ring
      _ = ε * (L / 2) := by rw [← hL_sq]
  exact hsq_le_epsL.trans (mul_le_mul_of_nonneg_left (by linarith) hε.le)

private lemma factorial_omegaNat_le_radical (t : ℕ) : (omegaNat t).factorial ≤ radical t := by
  unfold omegaNat radical; set s := t.primeFactors; let e := s.orderEmbOfFin rfl
  have hstep : ∀ (i : ℕ) (hi : i < s.card), i + 1 ≤ e ⟨i, hi⟩ := fun i => by
    induction i with
    | zero => exact fun hi => Nat.pos_of_mem_primeFactors (Finset.orderEmbOfFin_mem s rfl ⟨0, hi⟩)
    | succ i ih =>
      intro hi; have hprev := ih (by omega)
      have hlt := e.strictMono (show (⟨i, by omega⟩ : Fin s.card) < ⟨i + 1, hi⟩ by
        change i < i + 1; omega)
      omega
  have himg : Finset.univ.image e = s := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi⟩ => hi ▸ Finset.orderEmbOfFin_mem s rfl i, fun hx => ?_⟩
    exact Set.mem_range.mp (by rw [Finset.range_orderEmbOfFin]; exact hx)
  conv_rhs => rw [← himg, Finset.prod_image (fun _ _ _ _ h => e.injective h)]
  rw [← Finset.prod_range_add_one_eq_factorial s.card,
    ← Fin.prod_univ_eq_prod_range (fun i : ℕ => i + 1) s.card]
  exact Finset.prod_le_prod' fun i _ => hstep i.1 i.2

/-- **Theorem 3C (Sub-Exponential `rad(t)` Global `o(√(log t))` Bound)**. -/
theorem multiplicity_isLittleO_sqrt_log_of_log_radical_littleO {a : ℕ → ℕ}
    (ha : Tendsto a atTop atTop)
    (hrad : (fun k => Real.log (radical (a k) : ℝ)) =o[atTop] (fun k => Real.log (a k : ℝ))) :
    (fun k => (N (a k) : ℝ)) =o[atTop] (fun k => Real.sqrt (Real.log (a k : ℝ))) := by
  refine multiplicity_isLittleO_sqrt_log_of_omega_littleO ha ?_
  rw [Asymptotics.isLittleO_iff]; intro ε hε
  have hrad_eps := (Asymptotics.isLittleO_iff.mp hrad) (by positivity : (0 : ℝ) < ε / 4)
  have hlog_tend := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ha)
  filter_upwards [hrad_eps, ha.eventually_ge_atTop 2,
    hlog_tend.eventually_ge_atTop (max 16 ((8 / ε) ^ 4)),
    (Real.tendsto_log_atTop.comp hlog_tend).eventually_ge_atTop 4] with k hradk ha2 hL_ge hLL4
  set t := a k; set L := Real.log (t : ℝ); set W := omegaNat t
  dsimp only [Function.comp_apply] at hLL4
  have hL16 : 16 ≤ L := le_trans (le_max_left _ _) hL_ge
  have hL_pos : 0 < L := by linarith
  have hLL_pos : 0 < Real.log L := by linarith
  have hrad_pos : 0 < radical t := Finset.prod_pos fun p hp => Nat.pos_of_mem_primeFactors hp
  rw [Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hrad_pos)),
    Real.norm_of_nonneg hL_pos.le] at hradk
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (div_nonneg hL_pos.le hLL_pos.le)]
  by_cases hW_sq : (W : ℝ) ≤ Real.sqrt L
  · have hlogL_le : Real.log L ≤ 4 * L ^ ((1 : ℝ) / 4) := by
      linarith [Real.log_le_rpow_div hL_pos.le (by norm_num : (0 : ℝ) < 1 / 4)]
    have hL14_ge : 8 / ε ≤ L ^ ((1 : ℝ) / 4) := by
      have hr := Real.rpow_le_rpow (by positivity) (le_trans (le_max_right _ _) hL_ge)
        (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hr; norm_num at hr; exact hr
    have hsq_eq : Real.sqrt L = L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL_pos]; congr 1; norm_num
    have h8 : 8 ≤ ε * L ^ ((1 : ℝ) / 4) := (div_le_iff₀' hε).mp hL14_ge
    have hL14_ge1 : 1 ≤ L ^ ((1 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
    have hsq_le : Real.sqrt L ≤ ε * (L / Real.log L) := by
      rw [mul_div_assoc', le_div_iff₀ hLL_pos]
      calc Real.sqrt L * Real.log L ≤ Real.sqrt L * (4 * L ^ ((1 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left hlogL_le (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt L * ((ε * L ^ ((1 : ℝ) / 4)) * L ^ ((1 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (Real.sqrt_nonneg _)
        _ = Real.sqrt L * (ε * (L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 4))) := by ring
        _ = ε * (Real.sqrt L * Real.sqrt L) := by rw [← hsq_eq]; ring
        _ = ε * L := by rw [Real.mul_self_sqrt hL_pos.le]
    exact hW_sq.trans hsq_le
  · push Not at hW_sq
    have hW_pos : (0 : ℝ) < (W : ℝ) := lt_trans (Real.sqrt_pos.mpr hL_pos) hW_sq
    have hlogW_ge : (1 / 2 : ℝ) * Real.log L ≤ Real.log (W : ℝ) := by
      have h1 := Real.log_le_log (Real.sqrt_pos.mpr hL_pos) hW_sq.le
      rw [Real.log_sqrt hL_pos.le] at h1; linarith
    have hWpow_le : (W : ℝ) ^ W ≤ Real.exp (W : ℝ) * (radical t : ℝ) :=
      ((div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp (W : ℝ)
        (Nat.cast_nonneg W) W)).trans (mul_le_mul_of_nonneg_left
          (by exact_mod_cast factorial_omegaNat_le_radical t) (Real.exp_pos _).le)
    have hlog_ineq := Real.log_le_log (pow_pos hW_pos W) hWpow_le
    rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' (by exact_mod_cast hrad_pos.ne'),
      Real.log_exp] at hlog_ineq
    have hLL4' : 4 ≤ Real.log L := hLL4
    have hmul_le : (W : ℝ) * ((1 / 4 : ℝ) * Real.log L) ≤ (ε / 4) * L := by
      linarith [mul_le_mul_of_nonneg_left (by linarith : (1 / 4 : ℝ) * Real.log L ≤
        Real.log (W : ℝ) - 1) hW_pos.le]
    rw [mul_div_assoc', le_div_iff₀ hLL_pos]; linarith

/-! ## Section 6: Theorem 4 — Large-`Ω(t)` Unconditional Power-Saving Pinch -/

private lemma sum_padicValNat_mul_log_eq {t : ℕ} (ht : 1 ≤ t) :
    ∑ p ∈ t.primeFactors, (padicValNat p t : ℝ) * Real.log (p : ℝ) = Real.log (t : ℝ) := by
  have hprod : ∏ p ∈ t.primeFactors, p ^ padicValNat p t = t := by
    calc ∏ p ∈ t.primeFactors, p ^ padicValNat p t
        = ∏ p ∈ t.primeFactors, p ^ t.factorization p :=
          Finset.prod_congr rfl fun p hp =>
            by rw [Nat.factorization_def t (Nat.prime_of_mem_primeFactors hp)]
      _ = t := by rw [← Nat.prod_factorization_eq_prod_primeFactors,
          Nat.prod_factorization_pow_eq_self (by omega)]
  rw [← (by exact_mod_cast hprod : ∏ p ∈ t.primeFactors, (p : ℝ) ^ padicValNat p t = (t : ℝ)),
    Real.log_prod fun p hp =>
      (pow_pos (Nat.cast_pos.mpr (Nat.pos_of_mem_primeFactors hp)) _).ne']
  exact Finset.sum_congr rfl fun p _ => (Real.log_pow (p : ℝ) (padicValNat p t)).symm

/-- **Theorem 4 (Large-`Ω(t)` Unconditional Power-Saving Pinch)**. -/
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
    dsimp only [β]; field_simp [hK_pos.ne', h2Ke_pos.ne']; ring
  have hα_pos : 0 < 1 / K - 2 * β := by rw [hα_eq]; positivity
  have hγ_pos : 0 < 1 / K - β := by linarith
  have hδ_gt_half : (1 / 2 : ℝ) < 1 - 1 / K + β := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hK]
  have hlog_tend := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ha)
  filter_upwards [hOm, ha.eventually_ge_atTop 16, hlog_tend.eventually_ge_atTop (max 16 (24 ^ 4)),
    ((tendsto_rpow_atTop (by positivity : 0 < β / 2)).comp hlog_tend).eventually_gt_atTop
      (8 / (ε * β)),
    ((tendsto_rpow_atTop hγ_pos).comp hlog_tend).eventually_ge_atTop 4] with
    k hOmk ha16 hL_ge hLβ2 hLγ
  set t := a k; set L := Real.log (t : ℝ)
  have hL16 : 16 ≤ L := le_trans (le_max_left _ _) hL_ge
  have hL_pos : 0 < L := by linarith
  have hLL_pos : 0 < Real.log L := Real.log_pos (by linarith)
  set Z := L ^ (1 / K - 2 * β); set Y := Real.exp (L ^ (1 - 1 / K + β))
  have hZ_pos : 0 < Z := Real.rpow_pos_of_pos hL_pos _
  have hY_pos : 0 < Y := Real.exp_pos _
  let A1 := t.primeFactors.filter (fun p : ℕ => Z < (p : ℝ))
  let A2 := t.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z ∧ ((p ^ padicValNat p t : ℕ) : ℝ) ≤ Y)
  let A3 := t.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z ∧ Y < ((p ^ padicValNat p t : ℕ) : ℝ))
  have hA1_bound : ∑ p ∈ A1, (padicValNat p t : ℝ) ≤ (K + ε / 2) * L / Real.log L := by
    have hlogZ_eq : Real.log Z = (1 / (K + ε / 2)) * Real.log L := by
      dsimp only [Z]; rw [Real.log_rpow hL_pos, hα_eq]
    have hlogZ_pos : 0 < Real.log Z := by rw [hlogZ_eq]; positivity
    have hsum_le : (∑ p ∈ A1, (padicValNat p t : ℝ)) * Real.log Z ≤ L := by
      rw [Finset.sum_mul]
      calc ∑ p ∈ A1, (padicValNat p t : ℝ) * Real.log Z
          ≤ ∑ p ∈ A1, (padicValNat p t : ℝ) * Real.log (p : ℝ) := Finset.sum_le_sum fun p hp =>
            mul_le_mul_of_nonneg_left (Real.log_le_log hZ_pos (Finset.mem_filter.mp hp).2.le)
              (Nat.cast_nonneg _)
        _ ≤ ∑ p ∈ t.primeFactors, (padicValNat p t : ℝ) * Real.log (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ =>
              mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
                exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))
        _ = L := sum_padicValNat_mul_log_eq (by omega)
    have hdiv := (le_div_iff₀ hlogZ_pos).mpr hsum_le
    rw [hlogZ_eq] at hdiv
    have heq : L / (1 / (K + ε / 2) * Real.log L) = (K + ε / 2) * L / Real.log L := by
      field_simp [hLL_pos.ne', (show K + ε / 2 ≠ 0 by linarith)]
    linarith [hdiv, heq]
  have hA2_bound : ∑ p ∈ A2, (padicValNat p t : ℝ) < (ε / 2) * L / Real.log L := by
    have hcard_le : (A2.card : ℝ) ≤ Z := by
      have hsub : A2 ⊆ Finset.Icc 1 (Nat.floor Z) := fun p hp => Finset.mem_Icc.mpr
        ⟨Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1,
          Nat.le_floor (Finset.mem_filter.mp hp).2.1⟩
      have hnat := Finset.card_le_card hsub; rw [Nat.card_Icc, Nat.add_sub_cancel] at hnat
      exact ((by exact_mod_cast hnat : (A2.card : ℝ) ≤ Nat.floor Z)).trans (Nat.floor_le hZ_pos.le)
    have hterm_le : ∀ p ∈ A2, (padicValNat p t : ℝ) ≤ 2 * L ^ (1 - 1 / K + β) := fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
      have hlogp : (1 / 2 : ℝ) ≤ Real.log (p : ℝ) := by
        linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hp2, Real.log_two_gt_d9]
      have hlog_pow := Real.log_le_log (pow_pos (by linarith) _)
        (by exact_mod_cast (Finset.mem_filter.mp hp).2.2 : (p : ℝ) ^ padicValNat p t ≤ Y)
      rw [Real.log_pow, Real.log_exp] at hlog_pow
      nlinarith [Nat.cast_nonneg (α := ℝ) (padicValNat p t)]
    have hsum_le : ∑ p ∈ A2, (padicValNat p t : ℝ) ≤ 2 * L ^ (1 - β) :=
      calc ∑ p ∈ A2, (padicValNat p t : ℝ)
          ≤ (A2.card : ℝ) * (2 * L ^ (1 - 1 / K + β)) :=
            (Finset.sum_le_sum hterm_le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
        _ ≤ Z * (2 * L ^ (1 - 1 / K + β)) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 2 * L ^ (1 - β) := by
            dsimp only [Z]
            rw [mul_left_comm, ← Real.rpow_add hL_pos, show 1 / K - 2 * β + (1 - 1 / K + β) = 1 - β
              by ring]
    have hlogL_lt : Real.log L < (ε / 4) * L ^ β := by
      have h1 : Real.log L ≤ (2 / β) * L ^ (β / 2) := by
        linarith [Real.log_le_rpow_div hL_pos.le (by positivity : 0 < β / 2),
          show L ^ (β / 2) / (β / 2) = (2 / β) * L ^ (β / 2) by ring]
      have h2 : 2 / β < (ε / 4) * L ^ (β / 2) := by
        dsimp only [Function.comp_apply] at hLβ2
        have := (div_lt_iff₀ (mul_pos hε hβ_pos)).mp hLβ2; rw [div_lt_iff₀ hβ_pos]; linarith
      calc Real.log L < ((ε / 4) * L ^ (β / 2)) * L ^ (β / 2) :=
            h1.trans_lt (mul_lt_mul_of_pos_right h2 (Real.rpow_pos_of_pos hL_pos _))
        _ = (ε / 4) * L ^ β := by rw [mul_assoc, ← Real.rpow_add hL_pos, add_halves]
    refine hsum_le.trans_lt ((lt_div_iff₀ hLL_pos).mpr ?_)
    have h1 := mul_lt_mul_of_pos_left hlogL_lt (by positivity : 0 < 2 * L ^ (1 - β))
    have hL_split : L ^ (1 - β) * L ^ β = L := by rw [← Real.rpow_add hL_pos]; simp
    linarith [h1, show (2 * L ^ (1 - β)) * ((ε / 4) * L ^ β) = (ε / 2) * L by
      calc _ = (ε / 2) * (L ^ (1 - β) * L ^ β) := by ring
        _ = (ε / 2) * L := by rw [hL_split]]
  have hA3_ne : A3.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsub : t.primeFactors ⊆ A1 ∪ A2 := fun p hp => Finset.mem_union.mpr (by
      by_cases h1 : Z < (p : ℝ)
      · exact Or.inl (Finset.mem_filter.mpr ⟨hp, h1⟩)
      · by_cases h2 : ((p ^ padicValNat p t : ℕ) : ℝ) ≤ Y
        · exact Or.inr (Finset.mem_filter.mpr ⟨hp, not_lt.mp h1, h2⟩)
        · exact False.elim (Finset.notMem_empty p
            (hempty ▸ Finset.mem_filter.mpr ⟨hp, not_lt.mp h1, not_le.mp h2⟩)))
    have hdisj : Disjoint A1 A2 := Finset.disjoint_left.mpr fun p h1 h2 => by
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2.1]
    have hOm_le : (bigOmegaNat t : ℝ) ≤
        ∑ p ∈ A1, (padicValNat p t : ℝ) + ∑ p ∈ A2, (padicValNat p t : ℝ) := by
      unfold bigOmegaNat; push_cast
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _).trans_eq
        (Finset.sum_union hdisj)
    have hsum_eq : (K + ε / 2) * L / Real.log L + (ε / 2) * L / Real.log L =
        (K + ε) * L / Real.log L := by ring
    linarith
  obtain ⟨p, hp3⟩ := hA3_ne
  have hQ_gt_Y : Y < (maxPrimePow t : ℝ) := lt_of_lt_of_le (Finset.mem_filter.mp hp3).2.2
    (by exact_mod_cast (Finset.le_sup (f := fun q => q ^ padicValNat q t)
      (Finset.mem_filter.mp hp3).1 : p ^ padicValNat p t ≤ maxPrimePow t))
  have hlogQ_gt : L ^ (1 - 1 / K + β) < Real.log (maxPrimePow t : ℝ) :=
    (Real.log_exp _).symm.trans_lt (Real.log_lt_log hY_pos hQ_gt_Y)
  have hlogL_le : Real.log L ≤ (1 / 6 : ℝ) * L ^ (1 - 1 / K + β) := by
    have h1 := Real.log_le_rpow_div hL_pos.le (by norm_num : (0 : ℝ) < 1 / 4)
    have hr := Real.rpow_le_rpow (by positivity) (le_trans (le_max_right _ _) hL_ge)
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hr; norm_num at hr
    have h12_eq : L ^ ((1 : ℝ) / 2) = L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hL_pos]; congr 1; norm_num
    have h12_le := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L) hδ_gt_half.le
    have hL14_pos : 0 < L ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hL_pos _
    nlinarith
  have hQ_gt_L : L < (maxPrimePow t : ℝ) := by
    have hlt : Real.log L < Real.log (maxPrimePow t : ℝ) := by
      linarith [Real.rpow_pos_of_pos hL_pos (1 - 1 / K + β)]
    have hexp := Real.exp_lt_exp.mpr hlt
    rwa [Real.exp_log hL_pos, Real.exp_log (lt_trans hY_pos hQ_gt_Y)] at hexp
  have hfrac_le : 2 * L / (Real.log (maxPrimePow t : ℝ) - Real.log L) ≤
      (12 / 5 : ℝ) * L ^ (1 / K - β) :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < (5 / 6 : ℝ) * L ^ (1 - 1 /
      K + β))
      (by linarith)).trans_eq (by
        rw [show 2 * L / ((5 / 6 : ℝ) * L ^ (1 - 1 / K + β)) =
          (12 / 5 : ℝ) * (L / L ^ (1 - 1 / K + β)) by ring]
        congr 1; conv_lhs => arg 1; rw [← Real.rpow_one L]
        rw [← Real.rpow_sub hL_pos]; congr 1; ring)
  dsimp only [Function.comp_apply] at hLγ
  have h6_le : (6 : ℝ) ≤ 3 * L ^ (1 / K - β) := by linarith
  exact (multiplicity_le_of_maxPrimePow ha16 hQ_gt_L).trans (max_le h6_le (by linarith))

end SingmastersConjecture.Outer
