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

public import Mathlib
public import SingmastersConjecture.FourFive.Defs
public import SingmastersConjecture.FourFive.Jacobian.Defs

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Ported monolithic proof from LEMMA proof graph.
theorem j45_even_val_outside_five [Fact (Irreducible (polyF45 ℚ))]
    (h_ok : integralClosure ℤ K45 = ZTheta45)
    (h_norm_deg2 : ∀ s₁ s₂ : ℚ,
      Algebra.norm ℚ (theta45 ^ 2 - (s₁ : K45) * theta45 + (s₂ : K45)) =
        s₂ ^ 5 + 10 * s₂ ^ 4 + 33 * s₂ ^ 3 + 40 * s₂ ^ 2 + 16 * s₂ + 25 -
        5 * s₁ ^ 2 * s₂ ^ 3 + 5 * s₁ ^ 5 + 4 * s₁ ^ 4 * s₂ -
        25 * s₁ ^ 3 * s₂ - 25 * s₁ ^ 3 - 16 * s₁ ^ 2 * s₂ ^ 2 -
        20 * s₁ ^ 2 * s₂ + 25 * s₁ * s₂ ^ 2 + 75 * s₁ * s₂ + 20 * s₁)
    (h_norm_sq : ∀ a b : Polynomial ℚ, IsReducedMumford45 a b →
      ∃ r : ℚ, r ≠ 0 ∧
        Algebra.norm ℚ ((-5 : K45) ^ a.natDegree * Polynomial.aeval theta45 a) = r ^ 2)
    (a b : Polynomial ℚ) (hred : IsReducedMumford45 a b)
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K45))
    (hv5 : (5 : NumberField.RingOfIntegers K45) ∉ v.asIdeal) :
    IsSquare (v.valuation K45 ((-5 : K45) ^ a.natDegree * Polynomial.aeval theta45 a)) :=
by
  have h_s2 :
      (∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K45),
        ∃ (p : ℕ) (vp : IsDedekindDomain.HeightOneSpectrum ℤ) (e : ℕ),
          p.Prime ∧
          vp.asIdeal = Ideal.span {(p : ℤ)} ∧
          Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)} ∧
          1 ≤ e ∧
          (∀ c : ℚ, v.valuation K45 (c : K45) = (vp.valuation ℚ c) ^ e) ∧
          vp.valuation ℚ (p : ℚ) = WithZero.exp (-1)) ∧
      (∀ (p : ℕ), p.Prime →
        ∀ (vp : IsDedekindDomain.HeightOneSpectrum ℤ), vp.asIdeal = Ideal.span {(p : ℤ)} →
        ∀ (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K45))),
          (∀ w, w ∈ S ↔ (p : NumberField.RingOfIntegers K45) ∈ w.asIdeal) →
        ∀ α : K45, α ≠ 0 →
          vp.valuation ℚ (Algebra.norm ℚ α) =
            ∏ w ∈ S, (w.valuation K45 α) ^ (padicValNat p (Ideal.absNorm w.asIdeal))) := by
    clear h_ok h_norm_deg2 h_norm_sq a b hred v hv5
    classical
    have hPrimeUnder : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K45),
        ∃ (p : ℕ) (vp : IsDedekindDomain.HeightOneSpectrum ℤ),
          p.Prime ∧
          vp.asIdeal = Ideal.span {(p : ℤ)} ∧
          Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)} ∧
          vp.valuation ℚ (p : ℚ) = WithZero.exp (-1) := by
      intro v
      set J : Ideal ℤ := Ideal.under ℤ v.asIdeal
      have hJ_prime : J.IsPrime := v.isPrime.under ℤ
      have hJ_ne : J ≠ ⊥ := by
        have h1 : 1 < Ideal.absNorm v.asIdeal :=
          NumberField.HeightOneSpectrum.one_lt_absNorm v
        have hmem : ((Ideal.absNorm v.asIdeal : ℤ) : NumberField.RingOfIntegers K45) ∈ v.asIdeal :=
            by
          simpa using Ideal.absNorm_mem v.asIdeal
        have hmemJ : (Ideal.absNorm v.asIdeal : ℤ) ∈ J := hmem
        intro hbot
        rw [hbot, Ideal.mem_bot] at hmemJ
        omega
      set p : ℕ := Ideal.absNorm J
      have hJ_eq : J = Ideal.span {(p : ℤ)} := (Int.ideal_span_absNorm_eq_self J).symm
      have hp_ne0 : (p : ℤ) ≠ 0 := by
        intro hp0
        apply hJ_ne
        rw [hJ_eq, hp0, Ideal.span_singleton_zero]
      have hp_int_prime : Prime (p : ℤ) :=
        (Ideal.span_singleton_prime hp_ne0).mp (hJ_eq ▸ hJ_prime)
      have hp_prime : p.Prime := by
        simpa using Int.prime_iff_natAbs_prime.mp hp_int_prime
      let vp : IsDedekindDomain.HeightOneSpectrum ℤ :=
        ⟨Ideal.span {(p : ℤ)}, hJ_eq ▸ hJ_prime, hJ_eq ▸ hJ_ne⟩
      have hvp_p : vp.valuation ℚ (p : ℚ) = WithZero.exp (-1) := by
        have hcast : (p : ℚ) = algebraMap ℤ ℚ (p : ℤ) := by simp
        rw [hcast, vp.valuation_of_algebraMap]
        exact vp.intValuation_singleton hp_ne0 rfl
      exact ⟨p, vp, hp_prime, rfl, hJ_eq, hvp_p⟩
    have hIntVal_Z : ∀ (p : ℕ), p.Prime →
        ∀ (vp : IsDedekindDomain.HeightOneSpectrum ℤ), vp.asIdeal = Ideal.span {(p : ℤ)} →
        ∀ (n : ℤ), n ≠ 0 →
          vp.intValuation n = WithZero.exp (-(padicValNat p n.natAbs : ℤ)) := by
      intro p hp vp hvp n hn
      have : Fact p.Prime := ⟨hp⟩
      have hp_ne0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      set k : ℕ := n.natAbs.factorization p
      set m : ℕ := n.natAbs / p ^ k
      have hk_eq : k = padicValNat p n.natAbs := Nat.factorization_def n.natAbs hp
      have hfac : p ^ k * m = n.natAbs := Nat.ordProj_mul_ordCompl_eq_self n.natAbs p
      have hm_ndvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp (Int.natAbs_ne_zero.mpr hn)
      have hm_nmem : (m : ℤ) ∉ vp.asIdeal := by
        rw [hvp, Ideal.mem_span_singleton]
        intro hdvd
        exact hm_ndvd (Int.natCast_dvd_natCast.mp hdvd)
      have hvm : vp.intValuation (m : ℤ) = 1 :=
        (IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff).mpr hm_nmem
      have hvp_p : vp.intValuation (p : ℤ) = WithZero.exp (-1) :=
        vp.intValuation_singleton hp_ne0 hvp
      have hn_val : vp.intValuation n = vp.intValuation (n.natAbs : ℤ) := by
        rcases Int.natAbs_eq n with h | h
        · conv_lhs => rw [h]
        · conv_lhs => rw [h]
          exact Valuation.map_neg _ _
      have hnat_eq : (n.natAbs : ℤ) = (p : ℤ) ^ k * (m : ℤ) := by exact_mod_cast hfac.symm
      rw [hn_val, hnat_eq, map_mul, map_pow, hvp_p, hvm, mul_one, ← WithZero.exp_nsmul, hk_eq]
      simp
    have hexp_prod : ∀ {ι : Type} (s : Finset ι) (g : ι → ℤ),
        (∏ i ∈ s, WithZero.exp (g i)) = WithZero.exp (∑ i ∈ s, g i) := by
      intro ι s g
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, WithZero.exp_add]
    constructor
    · intro v
      rcases hPrimeUnder v with ⟨p, vp, hp, hvp, hunder, hvp_p⟩
      have hp_mem : (p : NumberField.RingOfIntegers K45) ∈ v.asIdeal := by
        have : (p : ℤ) ∈ Ideal.under ℤ v.asIdeal := by
          rw [hunder]; exact Ideal.subset_span rfl
        simpa using this
      have hp_ne0 : (p : NumberField.RingOfIntegers K45) ≠ 0 :=
        Nat.cast_ne_zero.mpr hp.ne_zero
      set e : ℕ :=
        (Associates.mk v.asIdeal).count
          (Associates.mk (Ideal.span {(p : NumberField.RingOfIntegers K45)})).factors
      have hv_p : v.intValuation (p : NumberField.RingOfIntegers K45) = WithZero.exp (-(e : ℤ)) :=
        v.intValuation_if_neg hp_ne0
      have he_pos : 1 ≤ e := by
        have hlt : v.intValuation (p : NumberField.RingOfIntegers K45) < 1 :=
          (v.intValuation_lt_one_iff_mem _).mpr hp_mem
        rw [hv_p, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
        omega
      have hZ_pow : ∀ n : ℤ,
          v.intValuation (n : NumberField.RingOfIntegers K45) = (vp.intValuation n) ^ e := by
        intro n
        by_cases hn : n = 0
        · subst hn
          simp [zero_pow (by omega : e ≠ 0)]
        · set k : ℕ := n.natAbs.factorization p
          set m : ℕ := n.natAbs / p ^ k
          have hk_eq : k = padicValNat p n.natAbs := Nat.factorization_def n.natAbs hp
          have hfac : p ^ k * m = n.natAbs := Nat.ordProj_mul_ordCompl_eq_self n.natAbs p
          have hm_ndvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp (Int.natAbs_ne_zero.mpr hn)
          have hm_nmem : (m : NumberField.RingOfIntegers K45) ∉ v.asIdeal := by
            intro hmem
            have hmemZ : (m : ℤ) ∈ Ideal.under ℤ v.asIdeal := by simpa using hmem
            rw [hunder, Ideal.mem_span_singleton] at hmemZ
            exact hm_ndvd (Int.natCast_dvd_natCast.mp hmemZ)
          have hvm : v.intValuation (m : NumberField.RingOfIntegers K45) = 1 :=
            (IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff).mpr hm_nmem
          have hn_val : v.intValuation (n : NumberField.RingOfIntegers K45) =
              v.intValuation (n.natAbs : NumberField.RingOfIntegers K45) := by
            rcases Int.natAbs_eq n with h | h
            · conv_lhs => rw [h]
              simp
            · conv_lhs => rw [h]
              rw [Int.cast_neg, Valuation.map_neg v.intValuation, Int.cast_natCast]
          have hnat_eq : (n.natAbs : NumberField.RingOfIntegers K45) =
              (p : NumberField.RingOfIntegers K45) ^ k * (m : NumberField.RingOfIntegers K45) := by
            exact_mod_cast hfac.symm
          rw [hn_val, hnat_eq, map_mul, map_pow, hv_p, hvm, mul_one,
            hIntVal_Z p hp vp hvp n hn, ← hk_eq, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul]
          congr 1
          simp [mul_comm]
      refine ⟨p, vp, e, hp, hvp, hunder, he_pos, ?_, hvp_p⟩
      intro c
      have hc_eq : (c : K45) =
          algebraMap (NumberField.RingOfIntegers K45) K45 (c.num : NumberField.RingOfIntegers K45) /
          algebraMap (NumberField.RingOfIntegers K45) K45 (c.den : NumberField.RingOfIntegers K45)
            := by
        have h1 : (c.num : ℚ) / (c.den : ℚ) = c := Rat.num_div_den c
        have h2 := congrArg (algebraMap ℚ K45) h1.symm
        rw [map_div₀] at h2
        simpa using h2
      have hcq_eq : c = algebraMap ℤ ℚ c.num / algebraMap ℤ ℚ (c.den : ℤ) := by
        simpa using (Rat.num_div_den c).symm
      rw [hc_eq, map_div₀, v.valuation_of_algebraMap, v.valuation_of_algebraMap,
        hZ_pow c.num, show ((c.den : NumberField.RingOfIntegers K45)) =
          ((c.den : ℤ) : NumberField.RingOfIntegers K45) by norm_cast,
        hZ_pow (c.den : ℤ), ← div_pow]
      conv_rhs => rw [hcq_eq, map_div₀, vp.valuation_of_algebraMap, vp.valuation_of_algebraMap]
    · intro p hp vp hvp S hS α hα
      have : Fact p.Prime := ⟨hp⟩
      have hIntNorm : ∀ x : NumberField.RingOfIntegers K45, x ≠ 0 →
          vp.intValuation (Algebra.norm ℤ x) =
            ∏ w ∈ S, (w.intValuation x) ^ (padicValNat p (Ideal.absNorm w.asIdeal)) := by
        intro x hx
        have hnx_ne : Algebra.norm ℤ x ≠ 0 := by
          intro h0
          have hq : Algebra.norm ℚ (x : K45) = 0 := by
            rw [← Algebra.coe_norm_int x, h0, Int.cast_zero]
          have hxK : (x : K45) ≠ 0 := by
            intro hK; exact hx (Subtype.ext hK)
          exact hxK (Algebra.norm_eq_zero_iff.mp hq)
        have hspan_ne : Ideal.span ({x} : Set (NumberField.RingOfIntegers K45)) ≠ ⊥ := by
          intro hbot
          exact hx (Ideal.span_singleton_eq_bot.mp hbot)
        obtain ⟨M, hM_def⟩ : ∃ M : Multiset (Ideal (NumberField.RingOfIntegers K45)),
            M = UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x}) := ⟨_, rfl⟩
        have hM_prime : ∀ Q ∈ M, Prime Q := by
          intro Q hQ; rw [hM_def] at hQ
          exact UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ
        have hM_prod : M.prod = Ideal.span {x} := by
          rw [hM_def]
          rcases UniqueFactorizationMonoid.prod_normalizedFactors hspan_ne with ⟨u, hu⟩
          have hu1 : (u : Ideal (NumberField.RingOfIntegers K45)) = 1 := by
            rw [Ideal.one_eq_top]; exact Ideal.isUnit_iff.mp u.isUnit
          rw [hu1, mul_one] at hu
          exact hu
        have hInd : ∀ N : Multiset (Ideal (NumberField.RingOfIntegers K45)),
            (∀ Q ∈ N, Prime Q) →
            N.prod ≠ ⊥ ∧
            (∀ w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K45),
              (Associates.mk w.asIdeal).count (Associates.mk N.prod).factors = N.count w.asIdeal) ∧
            padicValNat p (Ideal.absNorm N.prod) =
              ∑ w ∈ S, padicValNat p (Ideal.absNorm w.asIdeal) * N.count w.asIdeal := by
          intro N
          induction N using Multiset.induction_on with
          | empty =>
            intro _
            refine ⟨by simp, fun w => by
              rw [Multiset.prod_zero, Associates.mk_one, Associates.factors_one,
                  Multiset.count_zero]
              simp only [Associates.count]
              split_ifs <;> simp [Associates.bcount], by simp⟩
          | @cons Q N ih =>
            intro hQN
            have hQ : Prime Q := hQN Q (Multiset.mem_cons_self Q N)
            have hN : ∀ R ∈ N, Prime R := fun R hR => hQN R (Multiset.mem_cons_of_mem hR)
            rcases ih hN with ⟨hN_ne, hN_cnt, hN_val⟩
            have hQ_ne : Q ≠ ⊥ := hQ.ne_zero
            have hQN_ne : (Q ::ₘ N).prod ≠ ⊥ := by
              rw [Multiset.prod_cons]
              exact mul_ne_zero hQ_ne hN_ne
            refine ⟨hQN_ne, ?_, ?_⟩
            · intro w
              rw [Multiset.prod_cons, ← Associates.mk_mul_mk]
              have hw_irr : Irreducible (Associates.mk w.asIdeal) :=
                Associates.irreducible_mk.mpr (w.prime.irreducible)
              have hQ_irr : Irreducible (Associates.mk Q) :=
                Associates.irreducible_mk.mpr hQ.irreducible
              rw [Associates.count_mul (Associates.mk_ne_zero.mpr hQ_ne)
                (Associates.mk_ne_zero.mpr hN_ne) hw_irr, hN_cnt w]
              by_cases hEq : w.asIdeal = Q
              · rw [hEq, Associates.count_self hQ_irr, Multiset.count_cons_self]
                omega
              · have hMkNe : Associates.mk w.asIdeal ≠ Associates.mk Q := by
                  intro hmk
                  rcases Associates.mk_eq_mk_iff_associated.mp hmk with ⟨u, hu⟩
                  have hu1 : (u : Ideal (NumberField.RingOfIntegers K45)) = 1 := by
                    rw [Ideal.one_eq_top]; exact Ideal.isUnit_iff.mp u.isUnit
                  rw [hu1, mul_one] at hu
                  exact hEq hu
                rw [Associates.count_eq_zero_of_ne hw_irr hQ_irr hMkNe,
                  Multiset.count_cons_of_ne hEq, zero_add]
            · rw [Multiset.prod_cons, map_mul]
              have hNQ_ne0 : Ideal.absNorm Q ≠ 0 := by
                rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact hQ_ne
              have hNN_ne0 : Ideal.absNorm N.prod ≠ 0 := by
                rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact hN_ne
              rw [padicValNat.mul hNQ_ne0 hNN_ne0, hN_val]
              let w₀ : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K45) :=
                ⟨Q, Ideal.isPrime_of_prime hQ, hQ_ne⟩
              by_cases hpQ : (p : NumberField.RingOfIntegers K45) ∈ Q
              · have hw₀S : w₀ ∈ S := (hS w₀).mpr hpQ
                have hsum : ∑ w ∈ S, padicValNat p (Ideal.absNorm w.asIdeal) *
                      (Q ::ₘ N).count w.asIdeal =
                    padicValNat p (Ideal.absNorm Q) +
                      ∑ w ∈ S, padicValNat p (Ideal.absNorm w.asIdeal) * N.count w.asIdeal := by
                  have hterm : ∀ w ∈ S,
                      padicValNat p (Ideal.absNorm w.asIdeal) * (Q ::ₘ N).count w.asIdeal =
                        (if w = w₀ then padicValNat p (Ideal.absNorm w.asIdeal) else 0) +
                        padicValNat p (Ideal.absNorm w.asIdeal) * N.count w.asIdeal := by
                    intro w _
                    by_cases hww : w = w₀
                    · subst hww
                      simp [w₀, Multiset.count_cons_self, mul_add]
                      omega
                    · have hne : w.asIdeal ≠ Q :=
                        fun h => hww (IsDedekindDomain.HeightOneSpectrum.ext h)
                      simp [hww, Multiset.count_cons_of_ne hne]
                  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' S w₀]
                  simp [hw₀S, w₀]
                exact hsum.symm
              · have hq_zero : padicValNat p (Ideal.absNorm Q) = 0 := by
                  rcases hPrimeUnder w₀ with ⟨q, _, hq_prime, _, hunder_q, _⟩
                  have : Fact q.Prime := ⟨hq_prime⟩
                  have hqp : p ≠ q := by
                    rintro rfl
                    have : (p : ℤ) ∈ Ideal.under ℤ Q := by
                      rw [show Ideal.under ℤ Q = Ideal.span {(p : ℤ)} from hunder_q]
                      exact Ideal.subset_span rfl
                    exact hpQ (by simpa using this)
                  have hQ_under : Ideal.under ℤ Q = Ideal.span {(q : ℤ)} := hunder_q
                  have : Q.LiesOver (Ideal.span {(q : ℤ)}) := ⟨hQ_under.symm⟩
                  have hq_int : Prime (q : ℤ) :=
                    Int.prime_iff_natAbs_prime.mpr (by simpa using hq_prime)
                  rw [Ideal.absNorm_eq_pow_inertiaDeg Q hq_int, Int.natAbs_natCast,
                    padicValNat.pow q, padicValNat_primes hqp, mul_zero]
                rw [hq_zero, zero_add]
                refine Finset.sum_congr rfl fun w hw => ?_
                have hne : w.asIdeal ≠ Q := by
                  intro h
                  exact hpQ (h ▸ (hS w).mp hw)
                rw [Multiset.count_cons_of_ne hne]
        rcases hInd M hM_prime with ⟨_, hM_cnt, hM_val⟩
        rw [hIntVal_Z p hp vp hvp (Algebra.norm ℤ x) hnx_ne, ← Ideal.absNorm_span_singleton x,
          ← hM_prod, hM_val]
        have hRHS : ∏ w ∈ S, (w.intValuation x) ^ (padicValNat p (Ideal.absNorm w.asIdeal)) =
            ∏ w ∈ S, WithZero.exp (-((padicValNat p (Ideal.absNorm w.asIdeal) *
              M.count w.asIdeal : ℕ) : ℤ)) := by
          refine Finset.prod_congr rfl fun w _ => ?_
          rw [w.intValuation_if_neg hx, ← hM_prod, hM_cnt w, ← WithZero.exp_nsmul]
          congr 1
          simp [mul_comm]
        rw [hRHS, hexp_prod S (fun w =>
          -((padicValNat p (Ideal.absNorm w.asIdeal) * M.count w.asIdeal : ℕ) : ℤ))]
        congr 1
        push_cast
        rw [Finset.sum_neg_distrib]
      rcases IsFractionRing.div_surjective (A := NumberField.RingOfIntegers K45) α with ⟨x, y, hy,
          hxy⟩
      have hy_ne : y ≠ 0 := nonZeroDivisors.ne_zero hy
      have hx_ne : x ≠ 0 := by
        intro hx0
        apply hα
        rw [← hxy, hx0, map_zero, zero_div]
      have hyK_ne : algebraMap (NumberField.RingOfIntegers K45) K45 y ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hy_ne
      have hny_ne : Algebra.norm ℚ (algebraMap (NumberField.RingOfIntegers K45) K45 y) ≠ 0 := by
        intro h0; exact hyK_ne (Algebra.norm_eq_zero_iff.mp h0)
      have hnorm_eq : Algebra.norm ℚ α = (Algebra.norm ℤ x : ℚ) / (Algebra.norm ℤ y : ℚ) := by
        rw [Algebra.coe_norm_int x, Algebra.coe_norm_int y]
        exact (eq_div_iff hny_ne).mpr (by rw [← map_mul, ← hxy, div_mul_cancel₀ _ hyK_ne])
      rw [hnorm_eq]
      have hnorm_div : vp.valuation ℚ ((Algebra.norm ℤ x : ℚ) / (Algebra.norm ℤ y : ℚ)) =
          vp.intValuation (Algebra.norm ℤ x) / vp.intValuation (Algebra.norm ℤ y) := by
        rw [map_div₀]
        congr 1
        · exact vp.valuation_of_algebraMap (Algebra.norm ℤ x)
        · exact vp.valuation_of_algebraMap (Algebra.norm ℤ y)
      rw [hnorm_div, hIntNorm x hx_ne, hIntNorm y hy_ne, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [← div_pow, ← hxy, map_div₀, w.valuation_of_algebraMap, w.valuation_of_algebraMap]
  have h_s3 :
      (∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K45),
        (29 : NumberField.RingOfIntegers K45) ∉ v.asIdeal →
        (1009 : NumberField.RingOfIntegers K45) ∉ v.asIdeal →
        v.valuation K45 (5 * theta45 ^ 4 - 15 * theta45 ^ 2 + 4) = 1) ∧
      (∃ v₂ : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K45),
        (∀ w, (2 : NumberField.RingOfIntegers K45) ∈ w.asIdeal ↔ w = v₂) ∧
        Ideal.absNorm v₂.asIdeal = 32) ∧
      (∃ v₂₉₁ v₂₉₂ : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K45),
        v₂₉₁ ≠ v₂₉₂ ∧
        (∀ w, (29 : NumberField.RingOfIntegers K45) ∈ w.asIdeal ↔ w = v₂₉₁ ∨ w = v₂₉₂) ∧
        Ideal.absNorm v₂₉₁.asIdeal = 29 ∧
        Ideal.absNorm v₂₉₂.asIdeal = 29 ^ 2 ∧
        v₂₉₂.valuation K45 (5 * theta45 ^ 4 - 15 * theta45 ^ 2 + 4) = 1) ∧
      (∃ v₁ v₂ v₃ : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K45),
        v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
        (∀ w, (1009 : NumberField.RingOfIntegers K45) ∈ w.asIdeal ↔ w = v₁ ∨ w = v₂ ∨ w = v₃) ∧
        Ideal.absNorm v₁.asIdeal = 1009 ∧
        Ideal.absNorm v₂.asIdeal = 1009 ∧
        Ideal.absNorm v₃.asIdeal = 1009 ^ 2 ∧
        v₁.valuation K45 (5 * theta45 ^ 4 - 15 * theta45 ^ 2 + 4) = 1 ∧
        v₃.valuation K45 (5 * theta45 ^ 4 - 15 * theta45 ^ 2 + 4) = 1) := by
    clear h_norm_deg2 h_norm_sq a b hred v hv5 h_s2
    have hfZ_monic : (polyF45 ℤ).Monic := by
      have h1 : polyF45 ℤ = Polynomial.X ^ 5 + (-5 * Polynomial.X ^ 3 + 4 * Polynomial.X + 5) := by
        simp only [polyF45]; ring
      rw [h1]
      exact Polynomial.monic_X_pow_add (by compute_degree!)
    have hfQ_monic : (polyF45 ℚ).Monic := by
      have h1 : polyF45 ℚ = Polynomial.X ^ 5 + (-5 * Polynomial.X ^ 3 + 4 * Polynomial.X + 5) := by
        simp only [polyF45]; ring
      rw [h1]
      exact Polynomial.monic_X_pow_add (by compute_degree!)
    have hf_root : Polynomial.aeval theta45 (polyF45 ℚ) = 0 := by
      rw [theta45, Polynomial.aeval_def]
      exact AdjoinRoot.eval₂_root (polyF45 ℚ)
    have hfZ_root : Polynomial.aeval theta45 (polyF45 ℤ) = 0 := by
      have hmap : (polyF45 ℤ).map (algebraMap ℤ ℚ) = polyF45 ℚ := by
        simp [polyF45]
      rw [← Polynomial.aeval_map_algebraMap ℚ, hmap, hf_root]
    have h_int : IsIntegral ℤ theta45 := ⟨polyF45 ℤ, hfZ_monic, hfZ_root⟩
    let θO : NumberField.RingOfIntegers K45 := ⟨theta45, h_int⟩
    have hθ_eq : theta45 ^ 5 - 5 * theta45 ^ 3 + 4 * theta45 + 5 = 0 := by
      simpa [polyF45, map_ofNat] using hfZ_root
    have hθO_root : θO ^ 5 - 5 * θO ^ 3 + 4 * θO + 5 = 0 := by
      apply Subtype.ext
      push_cast [θO]
      exact hθ_eq
    have hθO_aeval_f : Polynomial.aeval θO (polyF45 ℤ) = 0 := by
      simpa [polyF45, map_ofNat] using hθO_root
    have hminQ : minpoly ℚ theta45 = polyF45 ℚ :=
      (minpoly.eq_of_irreducible_of_monic Fact.out hf_root hfQ_monic).symm
    have hminZ : minpoly ℤ theta45 = polyF45 ℤ := by
      apply Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
      rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h_int, hminQ]
      simp [polyF45]
    let e : NumberField.RingOfIntegers K45 ≃ₐ[ℤ] AdjoinRoot (minpoly ℤ theta45) :=
      (Subalgebra.equivOfEq (integralClosure ℤ K45) ZTheta45 h_ok).trans
        (minpoly.equivAdjoin h_int).symm
    have he_θO : e θO = AdjoinRoot.root (minpoly ℤ theta45) := by
      apply e.symm.injective
      rw [AlgEquiv.symm_apply_apply]
      apply Subtype.ext
      symm
      change ((AdjoinRoot.Minpoly.toAdjoin ℤ theta45 (AdjoinRoot.root (minpoly ℤ theta45)) :
          ZTheta45) : K45) = theta45
      simp [AdjoinRoot.Minpoly.toAdjoin]
    have he_aeval : ∀ h : Polynomial ℤ, e (Polynomial.aeval θO h) =
        AdjoinRoot.mk (minpoly ℤ theta45) h := by
      intro h
      rw [← Polynomial.aeval_algHom_apply, he_θO, AdjoinRoot.aeval_eq]
    have hKD : ∀ (p : ℕ) [Fact p.Prime] (g : Polynomial ℤ),
        g.Monic →
        let gbar := g.map (Int.castRingHom (ZMod p))
        Irreducible gbar →
        gbar ∣ polyF45 (ZMod p) →
        ∃ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K45),
          v.asIdeal = Ideal.span {(p : NumberField.RingOfIntegers K45), Polynomial.aeval θO g} ∧
          v.asIdeal.IsMaximal ∧
          Ideal.absNorm v.asIdeal = p ^ g.natDegree := by
      intro p hp g hg_monic gbar hg_irr hg_dvd
      have : Fact (Irreducible gbar) := ⟨hg_irr⟩
      have hg_bar_monic : gbar.Monic := hg_monic.map _
      have hg_bar_ne : gbar ≠ 0 := hg_bar_monic.ne_zero
      have hg_bar_deg : gbar.natDegree = g.natDegree := hg_monic.natDegree_map _
      have heval0 : Polynomial.eval₂ ((AdjoinRoot.of gbar).comp (Int.castRingHom (ZMod p)))
          (AdjoinRoot.root gbar) (minpoly ℤ theta45) = 0 := by
        rw [hminZ, ← Polynomial.eval₂_map]
        have hfmap : (polyF45 ℤ).map (Int.castRingHom (ZMod p)) = polyF45 (ZMod p) := by
          simp [polyF45]
        rw [hfmap]
        change Polynomial.aeval (AdjoinRoot.root gbar) (polyF45 (ZMod p)) = 0
        rw [AdjoinRoot.aeval_eq]
        exact (AdjoinRoot.mk_eq_zero).mpr hg_dvd
      let φ : AdjoinRoot (minpoly ℤ theta45) →+* AdjoinRoot gbar :=
        AdjoinRoot.lift ((AdjoinRoot.of gbar).comp (Int.castRingHom (ZMod p)))
          (AdjoinRoot.root gbar) heval0
      let ψ : NumberField.RingOfIntegers K45 →+* AdjoinRoot gbar := φ.comp e.toRingHom
      have hψ_aeval : ∀ h : Polynomial ℤ,
          ψ (Polynomial.aeval θO h) = AdjoinRoot.mk gbar (h.map (Int.castRingHom (ZMod p))) := by
        intro h
        change φ (e (Polynomial.aeval θO h)) = _
        rw [he_aeval h]
        change AdjoinRoot.lift _ _ heval0 (AdjoinRoot.mk (minpoly ℤ theta45) h) = _
        rw [AdjoinRoot.lift_mk, ← Polynomial.eval₂_map]
        change Polynomial.aeval (AdjoinRoot.root gbar) _ = _
        rw [AdjoinRoot.aeval_eq]
      have hψ_surj : Function.Surjective ψ := by
        intro y
        rcases AdjoinRoot.mk_surjective y with ⟨hbar, rfl⟩
        rcases Polynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective hbar
          with ⟨h, rfl⟩
        exact ⟨Polynomial.aeval θO h, hψ_aeval h⟩
      have hker : RingHom.ker ψ =
          Ideal.span {(p : NumberField.RingOfIntegers K45), Polynomial.aeval θO g} := by
        apply le_antisymm
        · intro x hx
          rw [RingHom.mem_ker] at hx
          rcases AdjoinRoot.mk_surjective (e x) with ⟨h, hh⟩
          have hx_eq : x = Polynomial.aeval θO h := by
            apply e.injective
            rw [he_aeval h, hh]
          rw [hx_eq, hψ_aeval h, AdjoinRoot.mk_eq_zero] at hx
          rcases hx with ⟨qbar, hqbar⟩
          rcases Polynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective qbar
            with ⟨q, rfl⟩
          have hzero : (h - g * q).map (Int.castRingHom (ZMod p)) = 0 := by
            rw [Polynomial.map_sub, Polynomial.map_mul, hqbar, sub_self]
          have hdvd_p : Polynomial.C (p : ℤ) ∣ h - g * q := by
            rw [Polynomial.C_dvd_iff_dvd_coeff]
            intro i
            have hi : ((h - g * q).coeff i : ZMod p) = 0 := by
              change (Int.castRingHom (ZMod p)) ((h - g * q).coeff i) = 0
              rw [← Polynomial.coeff_map, hzero, Polynomial.coeff_zero]
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hi
          rcases hdvd_p with ⟨r, hr⟩
          have hh_eq : h = Polynomial.C (p : ℤ) * r + g * q := eq_add_of_sub_eq hr
          rw [hx_eq, hh_eq, map_add, map_mul, map_mul, Polynomial.aeval_C]
          apply Ideal.add_mem
          · refine Ideal.mul_mem_right _ _ (Ideal.subset_span ?_)
            simp
          · refine Ideal.mul_mem_right _ _ (Ideal.subset_span ?_)
            simp
        · rw [Ideal.span_le]
          rintro x (rfl | rfl)
          · rw [SetLike.mem_coe, RingHom.mem_ker]
            have : (p : NumberField.RingOfIntegers K45) =
                Polynomial.aeval θO (Polynomial.C (p : ℤ)) := by
              simp
            rw [this, hψ_aeval, Polynomial.map_C]
            simp
          · rw [SetLike.mem_coe, RingHom.mem_ker, hψ_aeval]
            exact AdjoinRoot.mk_self
      let eqv := RingHom.quotientKerEquivOfSurjective hψ_surj
      have hmax : (RingHom.ker ψ).IsMaximal := by
        rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
        exact eqv.toMulEquiv.isField (Field.toIsField (AdjoinRoot gbar))
      have hne : RingHom.ker ψ ≠ ⊥ := by
        intro hbot
        have hpm : (p : NumberField.RingOfIntegers K45) ∈ RingHom.ker ψ := by
          rw [hker]; exact Ideal.subset_span (Set.mem_insert _ _)
        rw [hbot, Ideal.mem_bot] at hpm
        exact hp.out.ne_zero (Nat.cast_eq_zero.mp hpm)
      let v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K45) :=
        ⟨RingHom.ker ψ, hmax.isPrime, hne⟩
      have hnorm : Ideal.absNorm v.asIdeal = p ^ g.natDegree := by
        rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
        change Nat.card (NumberField.RingOfIntegers K45 ⧸ RingHom.ker ψ) = _
        rw [Nat.card_congr eqv.toEquiv]
        let pb := AdjoinRoot.powerBasis hg_bar_ne
        rw [Nat.card_congr pb.basis.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod,
          Nat.card_eq_fintype_card, Fintype.card_fin]
        have hdim : pb.dim = gbar.natDegree := AdjoinRoot.powerBasis_dim hg_bar_ne
        rw [hdim, hg_bar_deg]
      exact ⟨v, hker, hmax, hnorm⟩
    have hQuadIrr : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (b c : ZMod p),
        (b ^ 2 - 4 * c) ^ ((p - 1) / 2) = -1 →
        Irreducible (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
          Polynomial.C c : Polynomial (ZMod p)) := by
      intro p hp hp2 b c hΔ
      set P : Polynomial (ZMod p) := Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
          Polynomial.C c
      have hP_deg : P.natDegree = 2 := by
        have h1 : P = Polynomial.X ^ 2 + (Polynomial.C b * Polynomial.X + Polynomial.C c) := by
          simp only [P]; ring
        rw [h1, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow 2
        · compute_degree!
      have hno_root : ∀ r : ZMod p, P.eval r ≠ 0 := by
        intro r hr
        have hsq : (2 * r + b) ^ 2 = b ^ 2 - 4 * c := by
          have hP : r ^ 2 + b * r + c = 0 := by
            simpa [P] using hr
          linear_combination 4 * hP
        have hodd : 2 * ((p - 1) / 2) = p - 1 := by
          have h2p := hp.out.eq_two_or_odd
          omega
        by_cases h2rb : 2 * r + b = 0
        · have hΔ0 : b ^ 2 - 4 * c = 0 := by rw [← hsq, h2rb]; ring
          rw [hΔ0, zero_pow (by have := hp.out.two_le; omega : (p - 1) / 2 ≠ 0)] at hΔ
          have h10 : (1 : ZMod p) = 0 := by linear_combination hΔ
          exact one_ne_zero h10
        · have h1 : (2 * r + b) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2rb
          rw [← hodd, pow_mul, hsq, hΔ] at h1
          have h2eq0 : (2 : ZMod p) = 0 := by linear_combination -h1
          have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2eq0
          have := Nat.le_of_dvd (by norm_num) hdvd
          have := hp.out.two_le
          omega
      refine ⟨?_, ?_⟩
      · intro hu
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      · intro u v huv
        by_contra hnu
        push Not at hnu
        have hu_ne : u ≠ 0 := fun h0 => by
          rw [h0, zero_mul] at huv; rw [huv, Polynomial.natDegree_zero] at hP_deg; omega
        have hv_ne : v ≠ 0 := fun h0 => by
          rw [h0, mul_zero] at huv; rw [huv, Polynomial.natDegree_zero] at hP_deg; omega
        have hu_pos : 1 ≤ u.natDegree := by
          by_contra hlt
          have h0 : u.natDegree = 0 := by omega
          apply hnu.1
          rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
          exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun hc =>
            hu_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero])))
        have hv_pos : 1 ≤ v.natDegree := by
          by_contra hlt
          have h0 : v.natDegree = 0 := by omega
          apply hnu.2
          rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
          exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun hc =>
            hv_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero])))
        have hdeg_add : u.natDegree + v.natDegree = 2 := by
          rw [← Polynomial.natDegree_mul hu_ne hv_ne, ← huv, hP_deg]
        have hu1 : u.natDegree = 1 := by omega
        let r : ZMod p := -(u.coeff 0) * (u.coeff 1)⁻¹
        have hu_lc : u.coeff 1 ≠ 0 := by
          have := Polynomial.leadingCoeff_ne_zero.mpr hu_ne
          rwa [Polynomial.leadingCoeff, hu1] at this
        have hu_eq : u = Polynomial.C (u.coeff 1) * Polynomial.X + Polynomial.C (u.coeff 0) := by
          ext k
          match k with
          | 0 => simp
          | 1 => simp
          | k + 2 =>
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : u.natDegree < k + 2)]
        have hur : u.eval r = 0 := by
          rw [hu_eq]
          simp only [r, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X]
          field_simp [hu_lc]
          ring
        exact hno_root r (by rw [huv, Polynomial.eval_mul, hur, zero_mul])
    let f'O : NumberField.RingOfIntegers K45 := 5 * θO ^ 4 - 15 * θO ^ 2 + 4
    have hf'_val : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K45),
        f'O ∉ v.asIdeal → v.valuation K45 (5 * theta45 ^ 4 - 15 * theta45 ^ 2 + 4) = 1 := by
      intro v hnm
      have hcoe : (5 * theta45 ^ 4 - 15 * theta45 ^ 2 + 4 : K45) =
          algebraMap (NumberField.RingOfIntegers K45) K45 f'O := by
        change _ = (f'O : K45)
        push_cast [f'O, θO]
        rfl
      rw [hcoe, v.valuation_of_algebraMap]
      exact (IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff).mpr hnm
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v h29 h1009
      apply hf'_val
      intro hf'mem
      have hbez : (-730 * θO ^ 4 - 500 * θO ^ 3 + 2340 * θO ^ 2 - 125 * θO + 284) * f'O =
          (29 : NumberField.RingOfIntegers K45) * 1009 := by
        linear_combination -(3650 * θO ^ 3 + 2500 * θO ^ 2 - 4400 * θO + 5625) * hθO_root
      have hprod_mem : (29 : NumberField.RingOfIntegers K45) * 1009 ∈ v.asIdeal := by
        rw [← hbez]; exact Ideal.mul_mem_left _ _ hf'mem
      rcases v.isPrime.mem_or_mem hprod_mem with h | h
      · exact h29 h
      · exact h1009 h
    · have h2z_val : (2 : ZMod 2) = 0 := by decide
      have h11_val : (1 : ZMod 2) + 1 = 0 := by decide
      have h111_val : ¬ ((1 : ZMod 2) + 1 + 1 = 0) := by decide
      have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
      have hf2_irr : Irreducible (polyF45 (ZMod 2)) := by
        have h2z : (2 : Polynomial (ZMod 2)) = 0 := by
          rw [show (2 : Polynomial (ZMod 2)) = Polynomial.C (2 : ZMod 2) from rfl, h2z_val,
              map_zero]
        have hf2_eq : polyF45 (ZMod 2) = Polynomial.X ^ 5 + Polynomial.X ^ 3 + 1 := by
          calc polyF45 (ZMod 2)
              = Polynomial.X ^ 5 + Polynomial.X ^ 3 + 1 +
                  2 * (-3 * Polynomial.X ^ 3 + 2 * Polynomial.X + 2) := by
                simp only [polyF45]; ring
            _ = Polynomial.X ^ 5 + Polynomial.X ^ 3 + 1 := by rw [h2z, zero_mul, add_zero]
        have hf2_deg : (polyF45 (ZMod 2)).natDegree = 5 := by
          rw [hf2_eq]; compute_degree!
        have hf2_no_root : ∀ r : ZMod 2, (polyF45 (ZMod 2)).eval r ≠ 0 := by
          intro r; rw [hf2_eq]
          match r with
          | ⟨0, _⟩ =>
            change (Polynomial.X ^ 5 + Polynomial.X ^ 3 + 1 : Polynomial (ZMod 2)).eval 0 ≠ 0
            simp
          | ⟨1, _⟩ =>
            change (Polynomial.X ^ 5 + Polynomial.X ^ 3 + 1 : Polynomial (ZMod 2)).eval 1 ≠ 0
            simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
              Polynomial.eval_one, one_pow]
            exact h111_val
        have hno_small : ∀ d : Polynomial (ZMod 2), d ∣ polyF45 (ZMod 2) →
            1 ≤ d.natDegree → d.natDegree ≤ 2 → False := by
          intro d hd h1 h2
          have hd_ne : d ≠ 0 := fun h0 => by
            rw [h0, Polynomial.natDegree_zero] at h1; omega
          have hlc : d.leadingCoeff = 1 := by
            have hne := Polynomial.leadingCoeff_ne_zero.mpr hd_ne
            generalize d.leadingCoeff = c at hne
            fin_cases c
            · exact absurd rfl hne
            · rfl
          by_cases hd1 : d.natDegree = 1
          · have hd_eq : d = Polynomial.X + Polynomial.C (d.coeff 0) := by
              ext k
              match k with
              | 0 => simp
              | 1 =>
                have hc1 : d.coeff 1 = 1 := by
                  calc d.coeff 1 = d.coeff d.natDegree := by rw [hd1]
                    _ = d.leadingCoeff := rfl
                    _ = 1 := hlc
                simp [hc1]
              | k + 2 =>
                simp [Polynomial.coeff_X,
                  Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : d.natDegree < k + 2)]
            have hr : d.eval (d.coeff 0) = 0 := by
              rw [hd_eq]
              simp only [Polynomial.coeff_add, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
                zero_add, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
              generalize d.coeff 0 = c
              match c with
              | ⟨0, _⟩ => rfl
              | ⟨1, _⟩ => exact h11_val
            rcases hd with ⟨q, hq⟩
            exact hf2_no_root (d.coeff 0) (by rw [hq, Polynomial.eval_mul, hr, zero_mul])
          · have hd2 : d.natDegree = 2 := by omega
            have hd_eq : d = Polynomial.X ^ 2 + Polynomial.C (d.coeff 1) * Polynomial.X +
                Polynomial.C (d.coeff 0) := by
              ext k
              match k with
              | 0 => simp
              | 1 => simp
              | 2 =>
                have hc2 : d.coeff 2 = 1 := by
                  calc d.coeff 2 = d.coeff d.natDegree := by rw [hd2]
                    _ = d.leadingCoeff := rfl
                    _ = 1 := hlc
                simp [hc2]
              | k + 3 =>
                simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : d.natDegree < k + 3)]
            generalize h0 : d.coeff 0 = c0
            generalize h1c : d.coeff 1 = c1
            rw [h0, h1c] at hd_eq
            match c0, c1 with
            | ⟨0, _⟩, ⟨0, _⟩ =>
              rcases hd with ⟨q, hq⟩
              have hd0 : d = Polynomial.X ^ 2 := by
                rw [hd_eq]
                change Polynomial.X ^ 2 + Polynomial.C (0 : ZMod 2) * Polynomial.X +
                    Polynomial.C (0 : ZMod 2) = _
                simp
              exact hf2_no_root 0 (by rw [hq, hd0]; simp)
            | ⟨0, _⟩, ⟨1, _⟩ =>
              rcases hd with ⟨q, hq⟩
              have hd0 : d = Polynomial.X ^ 2 + Polynomial.X := by
                rw [hd_eq]
                change Polynomial.X ^ 2 + Polynomial.C (1 : ZMod 2) * Polynomial.X +
                    Polynomial.C (0 : ZMod 2) = _
                simp
              exact hf2_no_root 0 (by rw [hq, hd0]; simp)
            | ⟨1, _⟩, ⟨0, _⟩ =>
              rcases hd with ⟨q, hq⟩
              have hd0 : d = Polynomial.X ^ 2 + 1 := by
                rw [hd_eq]
                change Polynomial.X ^ 2 + Polynomial.C (0 : ZMod 2) * Polynomial.X +
                    Polynomial.C (1 : ZMod 2) = _
                simp
              exact hf2_no_root 1 (by
                rw [hq, hd0, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
                  Polynomial.eval_X, Polynomial.eval_one, one_pow, h11_val, zero_mul])
            | ⟨1, _⟩, ⟨1, _⟩ =>
              have hdiv_eq : polyF45 (ZMod 2) =
                  (Polynomial.X ^ 2 + Polynomial.X + 1) * (Polynomial.X ^ 3 + Polynomial.X ^ 2 +
                    Polynomial.X) +
                  (Polynomial.X + 1) := by
                rw [hf2_eq]
                calc Polynomial.X ^ 5 + Polynomial.X ^ 3 + 1
                    = (Polynomial.X ^ 2 + Polynomial.X + 1) * (Polynomial.X ^ 3 +
                      Polynomial.X ^ 2 + Polynomial.X) +
                        (Polynomial.X + 1) - 2 * (Polynomial.X ^ 4 + Polynomial.X ^ 3 +
                          Polynomial.X ^ 2 + Polynomial.X) := by ring
                  _ = (Polynomial.X ^ 2 + Polynomial.X + 1) * (Polynomial.X ^ 3 +
                    Polynomial.X ^ 2 + Polynomial.X) +
                        (Polynomial.X + 1) := by rw [h2z, zero_mul, sub_zero]
              have hd_eq' : d = Polynomial.X ^ 2 + Polynomial.X + 1 := by
                rw [hd_eq]
                change Polynomial.X ^ 2 + Polynomial.C (1 : ZMod 2) * Polynomial.X +
                    Polynomial.C (1 : ZMod 2) = _
                simp only [map_one, one_mul]
              rw [hd_eq'] at hd
              have hd_rem : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) ∣
                  Polynomial.X + 1 := by
                have h1' : Polynomial.X + 1 = polyF45 (ZMod 2) -
                    (Polynomial.X ^ 2 + Polynomial.X + 1) * (Polynomial.X ^ 3 + Polynomial.X ^ 2 +
                      Polynomial.X) := by
                  rw [hdiv_eq]; ring
                rw [h1']
                exact dvd_sub hd (dvd_mul_right _ _)
              have hX1_ne : (Polynomial.X + 1 : Polynomial (ZMod 2)) ≠ 0 := by
                intro h0
                have := congrArg (fun P => P.coeff 1) h0
                simp [Polynomial.coeff_one] at this
              have hle := Polynomial.natDegree_le_of_dvd hd_rem hX1_ne
              have hd_deg2 : (Polynomial.X ^ 2 + Polynomial.X +
                  1 : Polynomial (ZMod 2)).natDegree = 2 := by
                compute_degree!
              have hX1_deg1 : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 1 := by
                compute_degree!
              omega
        refine ⟨?_, ?_⟩
        · intro hu; have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
        · intro u v huv
          by_contra hnu; push Not at hnu
          have hu_ne : u ≠ 0 := fun h0 => by
            rw [h0, zero_mul] at huv; rw [huv, Polynomial.natDegree_zero] at hf2_deg; omega
          have hv_ne : v ≠ 0 := fun h0 => by
            rw [h0, mul_zero] at huv; rw [huv, Polynomial.natDegree_zero] at hf2_deg; omega
          have hu_pos : 1 ≤ u.natDegree := by
            by_contra hlt
            have h0 : u.natDegree = 0 := by omega
            apply hnu.1
            rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
            exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun hc =>
              hu_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero])))
          have hv_pos : 1 ≤ v.natDegree := by
            by_contra hlt
            have h0 : v.natDegree = 0 := by omega
            apply hnu.2
            rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
            exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun hc =>
              hv_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero])))
          have hdeg_add : u.natDegree + v.natDegree = 5 := by
            rw [← Polynomial.natDegree_mul hu_ne hv_ne, ← huv, hf2_deg]
          by_cases hle : u.natDegree ≤ 2
          · exact hno_small u ⟨v, huv⟩ hu_pos hle
          · exact hno_small v ⟨u, by rw [huv, mul_comm]⟩ hv_pos (by omega)
      have hf2_map : (polyF45 ℤ).map (Int.castRingHom (ZMod 2)) = polyF45 (ZMod 2) := by
        simp [polyF45]
      rcases hKD 2 (polyF45 ℤ) hfZ_monic (hf2_map ▸ hf2_irr) (hf2_map ▸ dvd_refl _)
        with ⟨v₂, hv₂_eq, hv₂_max, hv₂_norm⟩
      have hv₂_span : v₂.asIdeal = Ideal.span {(2 : NumberField.RingOfIntegers K45)} := by
        rw [hv₂_eq, hθO_aeval_f]
        apply le_antisymm <;> rw [Ideal.span_le]
        · rintro x (rfl | rfl)
          · exact Ideal.subset_span rfl
          · exact Ideal.zero_mem _
        · rintro x rfl; exact Ideal.subset_span (Set.mem_insert _ _)
      refine ⟨v₂, ?_, ?_⟩
      · intro w
        constructor
        · intro h2w
          have hle : v₂.asIdeal ≤ w.asIdeal := by
            rw [hv₂_span, Ideal.span_singleton_le_iff_mem]; exact h2w
          exact IsDedekindDomain.HeightOneSpectrum.ext (hv₂_max.eq_of_le w.isPrime.ne_top hle).symm
        · rintro rfl
          rw [hv₂_span]; exact Ideal.subset_span rfl
      · have hfZ_deg : (polyF45 ℤ).natDegree = 5 := by
          simp only [polyF45]; compute_degree!
        rw [hv₂_norm, hfZ_deg]; norm_num
    · have heuler29 : ((12 : ZMod 29) ^ 2 - 4 * 4) ^ ((29 - 1) / 2) = -1 := by decide
      have : Fact (Nat.Prime 29) := ⟨by norm_num⟩
      let g₁ : Polynomial ℤ := Polynomial.X - 4
      let g₂ : Polynomial ℤ := Polynomial.X ^ 2 + 12 * Polynomial.X + 4
      let h₂₉ : Polynomial ℤ := 3 * Polynomial.X ^ 3 - 16 * Polynomial.X ^ 2 + 20 * Polynomial.X + 9
      have hfac29 : polyF45 ℤ = g₁ ^ 3 * g₂ + 29 * h₂₉ := by
        simp only [polyF45, g₁, g₂, h₂₉]; ring
      have hg1_monic : g₁.Monic := by
        simpa [g₁, map_ofNat] using Polynomial.monic_X_sub_C (4 : ℤ)
      have hg2_monic : g₂.Monic := by
        have : g₂ = Polynomial.X ^ 2 + (12 * Polynomial.X + 4) := by simp only [g₂]; ring
        rw [this]; exact Polynomial.monic_X_pow_add (by compute_degree!)
      have hg1_deg : g₁.natDegree = 1 := by simp only [g₁]; compute_degree!
      have hg2_deg : g₂.natDegree = 2 := by simp only [g₂]; compute_degree!
      have hfac29_bar : polyF45 (ZMod 29) =
          (g₁.map (Int.castRingHom (ZMod 29))) ^ 3 * (g₂.map (Int.castRingHom (ZMod 29))) := by
        have := congrArg (Polynomial.map (Int.castRingHom (ZMod 29))) hfac29
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
          show (29 : Polynomial ℤ) = Polynomial.C 29 from rfl, Polynomial.map_C] at this
        have h29z : (Int.castRingHom (ZMod 29)) 29 = 0 := by
          exact_mod_cast ZMod.natCast_self 29
        rw [h29z, map_zero, zero_mul, add_zero] at this
        simpa [polyF45] using this
      have hg1_irr : Irreducible (g₁.map (Int.castRingHom (ZMod 29))) := by
        apply Polynomial.irreducible_of_degree_eq_one
        rw [Polynomial.degree_eq_natDegree (hg1_monic.map _).ne_zero, hg1_monic.natDegree_map,
            hg1_deg]
        rfl
      have hg2_irr : Irreducible (g₂.map (Int.castRingHom (ZMod 29))) := by
        have hmap : g₂.map (Int.castRingHom (ZMod 29)) =
            Polynomial.X ^ 2 + Polynomial.C (12 : ZMod 29) * Polynomial.X +
              Polynomial.C (4 : ZMod 29) := by
          simp [g₂]; rfl
        rw [hmap]
        exact hQuadIrr 29 (by norm_num) 12 4 heuler29
      rcases hKD 29 g₁ hg1_monic hg1_irr
          ⟨(g₁.map (Int.castRingHom (ZMod 29))) ^ 2 * (g₂.map (Int.castRingHom (ZMod 29))),
            by rw [hfac29_bar]; ring⟩
        with ⟨v₁, hv₁_eq, hv₁_max, hv₁_norm⟩
      rcases hKD 29 g₂ hg2_monic hg2_irr
          ⟨(g₁.map (Int.castRingHom (ZMod 29))) ^ 3, by rw [hfac29_bar]; ring⟩
        with ⟨v₂, hv₂_eq, hv₂_max, hv₂_norm⟩
      rw [hg1_deg, pow_one] at hv₁_norm
      rw [hg2_deg] at hv₂_norm
      have hne : v₁ ≠ v₂ := by
        intro h; rw [h, hv₂_norm] at hv₁_norm; omega
      refine ⟨v₁, v₂, hne, ?_, hv₁_norm, hv₂_norm, ?_⟩
      · intro w
        constructor
        · intro h29w
          have heval : Polynomial.aeval θO g₁ ^ 3 * Polynomial.aeval θO g₂ =
              -(29 : NumberField.RingOfIntegers K45) * Polynomial.aeval θO h₂₉ := by
            have h0 := hθO_aeval_f
            rw [hfac29, map_add, map_mul, map_pow, map_mul] at h0
            simp only [map_ofNat] at h0
            linear_combination h0
          have hmem : Polynomial.aeval θO g₁ ^ 3 * Polynomial.aeval θO g₂ ∈ w.asIdeal := by
            rw [heval, neg_mul]
            exact Submodule.neg_mem _ (Ideal.mul_mem_right _ _ h29w)
          rcases w.isPrime.mem_or_mem hmem with h1 | h2
          · have hg1w : Polynomial.aeval θO g₁ ∈ w.asIdeal := w.isPrime.mem_of_pow_mem 3 h1
            have hle : v₁.asIdeal ≤ w.asIdeal := by
              rw [hv₁_eq, Ideal.span_le]; rintro x (rfl | rfl) <;> assumption
            exact Or.inl (IsDedekindDomain.HeightOneSpectrum.ext (hv₁_max.eq_of_le w.isPrime.ne_top
                hle).symm)
          · have hle : v₂.asIdeal ≤ w.asIdeal := by
              rw [hv₂_eq, Ideal.span_le]; rintro x (rfl | rfl) <;> assumption
            exact Or.inr (IsDedekindDomain.HeightOneSpectrum.ext (hv₂_max.eq_of_le w.isPrime.ne_top
                hle).symm)
        · rintro (rfl | rfl)
          · rw [hv₁_eq]; exact Ideal.subset_span (Set.mem_insert _ _)
          · rw [hv₂_eq]; exact Ideal.subset_span (Set.mem_insert _ _)
      · apply hf'_val
        intro hf'mem
        have hg2_mem : Polynomial.aeval θO g₂ ∈ v₂.asIdeal := by
          rw [hv₂_eq]; exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        have h29_mem : (29 : NumberField.RingOfIntegers K45) ∈ v₂.asIdeal := by
          rw [hv₂_eq]; exact Ideal.subset_span (Set.mem_insert _ _)
        have hbez : (-9 * θO ^ 3 - 11 * θO ^ 2 - 8 * θO + 4) * Polynomial.aeval θO g₂ +
            (-4 * θO - 11) * f'O - 29 * (-θO ^ 5 - 6 * θO ^ 4 - 4 * θO ^ 3 + θO ^ 2 - 1) = 1 := by
          simp only [g₂, f'O, map_add, map_mul, map_pow, Polynomial.aeval_X, map_ofNat]
          ring
        have h1mem : (1 : NumberField.RingOfIntegers K45) ∈ v₂.asIdeal := by
          rw [← hbez]
          exact Ideal.sub_mem _
            (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hg2_mem) (Ideal.mul_mem_left _ _ hf'mem))
            (Ideal.mul_mem_right _ _ h29_mem)
        exact v₂.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1mem isUnit_one)
    · have heuler1009 : ((571 : ZMod 1009) ^ 2 - 4 * 997) ^ ((1009 - 1) / 2) = -1 := by
        have h0 : (571 : ZMod 1009) ^ 2 - 4 * 997 = 182 := by decide
        have h2 : (182 : ZMod 1009) ^ 2 = 836 := by decide
        have h4 : (182 : ZMod 1009) ^ 4 = 668 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2]; decide
        have h8 : (182 : ZMod 1009) ^ 8 = 246 := by
          rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, h4]; decide
        have h16 : (182 : ZMod 1009) ^ 16 = 985 := by
          rw [show (16 : ℕ) = 8 * 2 by rfl, pow_mul, h8]; decide
        have h32 : (182 : ZMod 1009) ^ 32 = 576 := by
          rw [show (32 : ℕ) = 16 * 2 by rfl, pow_mul, h16]; decide
        have h64 : (182 : ZMod 1009) ^ 64 = 824 := by
          rw [show (64 : ℕ) = 32 * 2 by rfl, pow_mul, h32]; decide
        have h128 : (182 : ZMod 1009) ^ 128 = 928 := by
          rw [show (128 : ℕ) = 64 * 2 by rfl, pow_mul, h64]; decide
        have h256 : (182 : ZMod 1009) ^ 256 = 507 := by
          rw [show (256 : ℕ) = 128 * 2 by rfl, pow_mul, h128]; decide
        rw [h0, show (1009 - 1) / 2 = 256 + 128 + 64 + 32 + 16 + 8 by rfl,
          pow_add, pow_add, pow_add, pow_add, pow_add,
          h256, h128, h64, h32, h16, h8]
        decide
      have : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
      let g₁ : Polynomial ℤ := Polynomial.X + 80
      let g₂ : Polynomial ℤ := Polynomial.X + 179
      let g₃ : Polynomial ℤ := Polynomial.X ^ 2 + 571 * Polynomial.X + 997
      let h₁₀₀₉ : Polynomial ℤ :=
        -Polynomial.X ^ 4 - 309 * Polynomial.X ^ 3 - 37313 * Polynomial.X ^ 2 -
        1510537 * Polynomial.X - 2532795
      have hfac1009 : polyF45 ℤ = g₁ * g₂ ^ 2 * g₃ + 1009 * h₁₀₀₉ := by
        simp only [polyF45, g₁, g₂, g₃, h₁₀₀₉]; ring
      have hg1_monic : g₁.Monic := by
        simpa [g₁, map_ofNat] using Polynomial.monic_X_add_C (80 : ℤ)
      have hg2_monic : g₂.Monic := by
        simpa [g₂, map_ofNat] using Polynomial.monic_X_add_C (179 : ℤ)
      have hg3_monic : g₃.Monic := by
        have : g₃ = Polynomial.X ^ 2 + (571 * Polynomial.X + 997) := by simp only [g₃]; ring
        rw [this]; exact Polynomial.monic_X_pow_add (by compute_degree!)
      have hg1_deg : g₁.natDegree = 1 := by simp only [g₁]; compute_degree!
      have hg2_deg : g₂.natDegree = 1 := by simp only [g₂]; compute_degree!
      have hg3_deg : g₃.natDegree = 2 := by simp only [g₃]; compute_degree!
      have hfac1009_bar : polyF45 (ZMod 1009) =
          (g₁.map (Int.castRingHom (ZMod 1009))) *
          (g₂.map (Int.castRingHom (ZMod 1009))) ^ 2 *
          (g₃.map (Int.castRingHom (ZMod 1009))) := by
        have := congrArg (Polynomial.map (Int.castRingHom (ZMod 1009))) hfac1009
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
          show (1009 : Polynomial ℤ) = Polynomial.C 1009 from rfl, Polynomial.map_C] at this
        have h1009z : (Int.castRingHom (ZMod 1009)) 1009 = 0 := by
          exact_mod_cast ZMod.natCast_self 1009
        rw [h1009z, map_zero, zero_mul, add_zero] at this
        simpa [polyF45] using this
      have hg1_irr : Irreducible (g₁.map (Int.castRingHom (ZMod 1009))) := by
        apply Polynomial.irreducible_of_degree_eq_one
        rw [Polynomial.degree_eq_natDegree (hg1_monic.map _).ne_zero, hg1_monic.natDegree_map,
            hg1_deg]
        rfl
      have hg2_irr : Irreducible (g₂.map (Int.castRingHom (ZMod 1009))) := by
        apply Polynomial.irreducible_of_degree_eq_one
        rw [Polynomial.degree_eq_natDegree (hg2_monic.map _).ne_zero, hg2_monic.natDegree_map,
            hg2_deg]
        rfl
      have hg3_irr : Irreducible (g₃.map (Int.castRingHom (ZMod 1009))) := by
        have hmap : g₃.map (Int.castRingHom (ZMod 1009)) =
            Polynomial.X ^ 2 + Polynomial.C (571 : ZMod 1009) * Polynomial.X +
            Polynomial.C (997 : ZMod 1009) := by
          simp [g₃]; rfl
        rw [hmap]
        exact hQuadIrr 1009 (by norm_num) 571 997 heuler1009
      rcases hKD 1009 g₁ hg1_monic hg1_irr
          ⟨(g₂.map (Int.castRingHom (ZMod 1009))) ^ 2 * (g₃.map (Int.castRingHom (ZMod 1009))),
            by rw [hfac1009_bar]; ring⟩
        with ⟨v₁, hv₁_eq, hv₁_max, hv₁_norm⟩
      rcases hKD 1009 g₂ hg2_monic hg2_irr
          ⟨(g₁.map (Int.castRingHom (ZMod 1009))) * (g₂.map (Int.castRingHom (ZMod 1009))) *
            (g₃.map (Int.castRingHom (ZMod 1009))), by rw [hfac1009_bar]; ring⟩
        with ⟨v₂, hv₂_eq, hv₂_max, hv₂_norm⟩
      rcases hKD 1009 g₃ hg3_monic hg3_irr
          ⟨(g₁.map (Int.castRingHom (ZMod 1009))) * (g₂.map (Int.castRingHom (ZMod 1009))) ^ 2,
            by rw [hfac1009_bar]; ring⟩
        with ⟨v₃, hv₃_eq, hv₃_max, hv₃_norm⟩
      rw [hg1_deg, pow_one] at hv₁_norm
      rw [hg2_deg, pow_one] at hv₂_norm
      rw [hg3_deg] at hv₃_norm
      have hne13 : v₁ ≠ v₃ := by intro h; rw [h, hv₃_norm] at hv₁_norm; omega
      have hne23 : v₂ ≠ v₃ := by intro h; rw [h, hv₃_norm] at hv₂_norm; omega
      have hne12 : v₁ ≠ v₂ := by
        intro h
        have h1009_mem : (1009 : NumberField.RingOfIntegers K45) ∈ v₁.asIdeal := by
          rw [hv₁_eq]; exact Ideal.subset_span (Set.mem_insert _ _)
        have hg1_mem : Polynomial.aeval θO g₁ ∈ v₁.asIdeal := by
          rw [hv₁_eq]; exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        have hg2_mem : Polynomial.aeval θO g₂ ∈ v₁.asIdeal := by
          rw [h, hv₂_eq]; exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        have h1eq : 265 * (Polynomial.aeval θO g₂ - Polynomial.aeval θO g₁) -
            26 * (1009 : NumberField.RingOfIntegers K45) = 1 := by
          simp only [g₁, g₂, map_add, Polynomial.aeval_X, map_ofNat]
          ring
        have h1mem : (1 : NumberField.RingOfIntegers K45) ∈ v₁.asIdeal := by
          rw [← h1eq]
          exact Ideal.sub_mem _
            (Ideal.mul_mem_left _ _ (Ideal.sub_mem _ hg2_mem hg1_mem))
            (Ideal.mul_mem_left _ _ h1009_mem)
        exact v₁.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1mem isUnit_one)
      refine ⟨v₁, v₂, v₃, hne12, hne13, hne23, ?_, hv₁_norm, hv₂_norm, hv₃_norm, ?_, ?_⟩
      · intro w
        constructor
        · intro h1009w
          have heval : Polynomial.aeval θO g₁ * Polynomial.aeval θO g₂ ^ 2 *
              Polynomial.aeval θO g₃ =
              -(1009 : NumberField.RingOfIntegers K45) * Polynomial.aeval θO h₁₀₀₉ := by
            have h0 := hθO_aeval_f
            rw [hfac1009, map_add, map_mul, map_mul, map_pow, map_mul] at h0
            simp only [map_ofNat] at h0
            linear_combination h0
          have hmem : Polynomial.aeval θO g₁ * Polynomial.aeval θO g₂ ^ 2 *
              Polynomial.aeval θO g₃ ∈ w.asIdeal := by
            rw [heval, neg_mul]
            exact Submodule.neg_mem _ (Ideal.mul_mem_right _ _ h1009w)
          rcases w.isPrime.mem_or_mem hmem with h12 | h3
          · rcases w.isPrime.mem_or_mem h12 with h1 | h2
            · have hle : v₁.asIdeal ≤ w.asIdeal := by
                rw [hv₁_eq, Ideal.span_le]; rintro x (rfl | rfl) <;> assumption
              exact Or.inl (IsDedekindDomain.HeightOneSpectrum.ext (hv₁_max.eq_of_le
                  w.isPrime.ne_top hle).symm)
            · have hg2w : Polynomial.aeval θO g₂ ∈ w.asIdeal := w.isPrime.mem_of_pow_mem 2 h2
              have hle : v₂.asIdeal ≤ w.asIdeal := by
                rw [hv₂_eq, Ideal.span_le]; rintro x (rfl | rfl) <;> assumption
              exact Or.inr (Or.inl (IsDedekindDomain.HeightOneSpectrum.ext (hv₂_max.eq_of_le
                  w.isPrime.ne_top hle).symm))
          · have hle : v₃.asIdeal ≤ w.asIdeal := by
              rw [hv₃_eq, Ideal.span_le]; rintro x (rfl | rfl) <;> assumption
            exact Or.inr (Or.inr (IsDedekindDomain.HeightOneSpectrum.ext (hv₃_max.eq_of_le
                w.isPrime.ne_top hle).symm))
        · rintro (rfl | rfl | rfl)
          · rw [hv₁_eq]; exact Ideal.subset_span (Set.mem_insert _ _)
          · rw [hv₂_eq]; exact Ideal.subset_span (Set.mem_insert _ _)
          · rw [hv₃_eq]; exact Ideal.subset_span (Set.mem_insert _ _)
      · apply hf'_val
        intro hf'mem
        have hg1_mem : Polynomial.aeval θO g₁ ∈ v₁.asIdeal := by
          rw [hv₁_eq]; exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        have h1009_mem : (1009 : NumberField.RingOfIntegers K45) ∈ v₁.asIdeal := by
          rw [hv₁_eq]; exact Ideal.subset_span (Set.mem_insert _ _)
        have hbez : 643 * f'O -
            643 * Polynomial.aeval θO g₁ * (5 * θO ^ 3 - 400 * θO ^ 2 + 31985 * θO - 2558800) -
            (1009 : NumberField.RingOfIntegers K45) * 130450619 = 1 := by
          simp only [g₁, f'O, map_add, Polynomial.aeval_X, map_ofNat]
          ring
        have h1mem : (1 : NumberField.RingOfIntegers K45) ∈ v₁.asIdeal := by
          rw [← hbez]
          exact Ideal.sub_mem _
            (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hf'mem)
              (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hg1_mem)))
            (Ideal.mul_mem_right _ _ h1009_mem)
        exact v₁.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1mem isUnit_one)
      · apply hf'_val
        intro hf'mem
        have hg3_mem : Polynomial.aeval θO g₃ ∈ v₃.asIdeal := by
          rw [hv₃_eq]; exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        have h1009_mem : (1009 : NumberField.RingOfIntegers K45) ∈ v₃.asIdeal := by
          rw [hv₃_eq]; exact Ideal.subset_span (Set.mem_insert _ _)
        have hbez : (72 * θO ^ 3 + 84 * θO ^ 2 + 107 * θO - 39) * Polynomial.aeval θO g₃ +
            (-418 * θO - 369) * f'O -
            1009 * (-2 * θO ^ 5 + 39 * θO ^ 4 + 125 * θO ^ 3 + 149 * θO ^ 2 + 82 * θO - 40) = 1 :=
              by
          simp only [g₃, f'O, map_add, map_mul, map_pow, Polynomial.aeval_X, map_ofNat]
          ring
        have h1mem : (1 : NumberField.RingOfIntegers K45) ∈ v₃.asIdeal := by
          rw [← hbez]
          exact Ideal.sub_mem _
            (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hg3_mem) (Ideal.mul_mem_left _ _ hf'mem))
            (Ideal.mul_mem_right _ _ h1009_mem)
        exact v₃.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1mem isUnit_one)
  have h_s4 :
      ∀ (p : ℕ), p.Prime → p ≠ 2 → p ≠ 5 →
        ∀ (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K45))
          (vp : IsDedekindDomain.HeightOneSpectrum ℤ),
        vp.asIdeal = Ideal.span {(p : ℤ)} →
        ∀ (e : ℕ), 1 ≤ e →
        (∀ c : ℚ, v.valuation K45 (c : K45) = (vp.valuation ℚ c) ^ e) →
        v.valuation K45 (5 * theta45 ^ 4 - 15 * theta45 ^ 2 + 4) = 1 →
        ∀ (a b : Polynomial ℚ), IsReducedMumford45 a b →
        ¬ (a.natDegree = 2 ∧ 1 < vp.valuation ℚ (-a.coeff 1) ∧
          vp.valuation ℚ (a.coeff 0) ≤ vp.valuation ℚ (-a.coeff 1)) →
        IsSquare (v.valuation K45 (Polynomial.aeval theta45 a)) := by
    clear h_ok a b hred v hv5 h_s2 h_s3
    intro p hp hp2 hp5 v vp hvp e he hpow hf' a b hred h_not_s1dom
    let vK := v.valuation K45
    let vP := vp.valuation ℚ
    have he0 : e ≠ 0 := by omega
    have hvp_int : ∀ n : ℤ, vP (n : ℚ) ≤ 1 := by
      intro n
      have h1 : (n : ℚ) = algebraMap ℤ ℚ n := by simp
      change vp.valuation ℚ (n : ℚ) ≤ 1
      rw [h1, vp.valuation_of_algebraMap]
      exact vp.intValuation_le_one n
    have hvK_int : ∀ n : ℤ, vK (n : K45) ≤ 1 := by
      intro n
      have h1 : (n : K45) = ((n : ℚ) : K45) := by norm_cast
      change v.valuation K45 (n : K45) ≤ 1
      rw [h1, hpow (n : ℚ)]
      calc (vP (n : ℚ)) ^ e ≤ 1 ^ e := pow_le_pow_left₀ zero_le (hvp_int n) e
        _ = 1 := one_pow e
    have hvp_unit_nat : ∀ k : ℕ, ¬ p ∣ k → vP (k : ℚ) = 1 := by
      intro k hk
      have h1 : (k : ℚ) = algebraMap ℤ ℚ (k : ℤ) := by simp
      change vp.valuation ℚ (k : ℚ) = 1
      rw [h1, vp.valuation_of_algebraMap,
          IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff,
        hvp, Ideal.mem_span_singleton]
      intro hdvd
      exact hk (Int.natCast_dvd_natCast.mp hdvd)
    have hvp2 : vP (2 : ℚ) = 1 :=
        hvp_unit_nat 2 (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
    have hvp5 : vP (5 : ℚ) = 1 :=
        hvp_unit_nat 5 (fun h => hp5 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h))
    have hvK2 : vK (2 : K45) = 1 := by
      have : (2 : K45) = ((2 : ℚ) : K45) := by norm_cast
      change v.valuation K45 (2 : K45) = 1
      rw [this, hpow 2]; change (vP 2) ^ e = 1; rw [hvp2, one_pow]
    have hvK5 : vK (5 : K45) = 1 := by
      have : (5 : K45) = ((5 : ℚ) : K45) := by norm_cast
      change v.valuation K45 (5 : K45) = 1
      rw [this, hpow 5]; change (vP 5) ^ e = 1; rw [hvp5, one_pow]
    have hf_root : theta45 ^ 5 - 5 * theta45 ^ 3 + 4 * theta45 + 5 = 0 := by
      have h : Polynomial.aeval theta45 (polyF45 ℚ) = 0 := by
        rw [theta45, Polynomial.aeval_def]
        exact AdjoinRoot.eval₂_root (polyF45 ℚ)
      simp only [polyF45, map_add, map_sub, map_mul, map_pow, map_ofNat, Polynomial.aeval_X] at h
      exact h
    have hvK_theta : vK theta45 ≤ 1 := by
      have hfZ_monic : (polyF45 ℤ).Monic := by
        have h1 : polyF45 ℤ = Polynomial.X ^ 5 + (-5 * Polynomial.X ^ 3 + 4 * Polynomial.X + 5) :=
            by
          simp only [polyF45]; ring
        rw [h1]; exact Polynomial.monic_X_pow_add (by compute_degree!)
      have hfZ_root : Polynomial.aeval theta45 (polyF45 ℤ) = 0 := by
        simpa [polyF45, map_ofNat] using hf_root
      have h_int : IsIntegral ℤ theta45 := ⟨polyF45 ℤ, hfZ_monic, hfZ_root⟩
      let θO : NumberField.RingOfIntegers K45 := ⟨theta45, h_int⟩
      have hcoe : theta45 = algebraMap (NumberField.RingOfIntegers K45) K45 θO := rfl
      change v.valuation K45 theta45 ≤ 1
      rw [hcoe, v.valuation_of_algebraMap]
      exact v.intValuation_le_one θO
    have hvK_le_of_vP : ∀ c d : ℚ, vP c ≤ vP d → vK (c : K45) ≤ vK (d : K45) := by
      intro c d hcd
      change v.valuation K45 (c : K45) ≤ v.valuation K45 (d : K45)
      rw [hpow c, hpow d]
      exact pow_le_pow_left₀ zero_le hcd e
    have hvK_lt_of_vP : ∀ c d : ℚ, vP c < vP d → vK (c : K45) < vK (d : K45) := by
      intro c d hcd
      change v.valuation K45 (c : K45) < v.valuation K45 (d : K45)
      rw [hpow c, hpow d]
      exact pow_lt_pow_left₀ hcd zero_le he0
    have hvK_le_one_of_vP : ∀ c : ℚ, vP c ≤ 1 → vK (c : K45) ≤ 1 := by
      intro c hc
      simpa using hvK_le_of_vP c 1 (by simpa using hc)
    have hvK_lt_one_gt : ∀ c : ℚ, 1 < vP c → 1 < vK (c : K45) := by
      intro c hc
      simpa using hvK_lt_of_vP 1 c (by simpa using hc)
    have hsq_K_of_P : ∀ c : ℚ, IsSquare (vP c) → IsSquare (vK (c : K45)) := by
      rintro c ⟨y, hy⟩
      refine ⟨y ^ e, ?_⟩
      change v.valuation K45 (c : K45) = y ^ e * y ^ e
      rw [hpow c]; change (vP c) ^ e = _; rw [hy, mul_pow]
    have hodd5_sq : ∀ x y : WithZero (Multiplicative ℤ), x ≠ 0 → x ^ 5 = y ^ 2 → IsSquare x := by
      intro x y hx hxy
      refine ⟨y * (x ^ 2)⁻¹, ?_⟩
      have hx4 : x ^ 4 ≠ 0 := pow_ne_zero 4 hx
      calc x = x ^ 5 * (x ^ 4)⁻¹ := by
            rw [pow_succ' x 4, mul_assoc, mul_inv_cancel₀ hx4, mul_one]
        _ = y ^ 2 * ((x ^ 2)⁻¹) ^ 2 := by
            rw [hxy, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, inv_pow]
        _ = (y * (x ^ 2)⁻¹) * (y * (x ^ 2)⁻¹) := by
            rw [← mul_pow, sq]
    have hadd_le_one : ∀ x y : K45, vK x ≤ 1 → vK y ≤ 1 → vK (x + y) ≤ 1 :=
      fun x y hx hy => le_trans (vK.map_add x y) (max_le hx hy)
    have hsub_le_one : ∀ x y : K45, vK x ≤ 1 → vK y ≤ 1 → vK (x - y) ≤ 1 :=
      fun x y hx hy => le_trans (vK.map_sub x y) (max_le hx hy)
    have hmul_le_one : ∀ x y : K45, vK x ≤ 1 → vK y ≤ 1 → vK (x * y) ≤ 1 := fun x y hx hy => by
      rw [map_mul]; exact le_trans (mul_le_mul' hx hy) (by simp)
    have hpow_le_one : ∀ (x : K45) (k : ℕ), vK x ≤ 1 → vK (x ^ k) ≤ 1 := fun x k hx => by
      rw [map_pow]; exact le_trans (pow_le_pow_left₀ zero_le hx k) (by simp)
    rcases hred with ⟨ha_monic, ha_deg_le, hb_deg_lt, ha_dvd⟩
    have ha_cases : a.natDegree = 0 ∨ a.natDegree = 1 ∨ a.natDegree = 2 := by omega
    rcases ha_cases with hdeg0 | hdeg1 | hdeg2
    · have ha1 : a = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
        have hlc : a.coeff 0 = 1 := by rw [← hdeg0]; exact ha_monic
        rw [hlc, map_one]
      rw [ha1, map_one, map_one]
      exact ⟨1, (mul_one 1).symm⟩
    · let u : ℚ := -a.coeff 0
      let y₀ : ℚ := b.coeff 0
      have ha_eq : a = Polynomial.X - Polynomial.C u := by
        ext k
        match k with
        | 0 => simp [u]
        | 1 =>
          have hlc : a.coeff 1 = 1 := by rw [← hdeg1]; exact ha_monic
          simp [hlc]
        | k + 2 =>
          simp [Polynomial.coeff_X,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < k + 2)]
      have hb_eq : b = Polynomial.C y₀ := by
        have ha_deg : a.degree = 1 := by
          rw [Polynomial.degree_eq_natDegree ha_monic.ne_zero, hdeg1]; rfl
        rw [ha_deg] at hb_deg_lt
        have hle0 : b.degree ≤ 0 := by
          rcases eq_or_ne b 0 with rfl | hb0
          · simp
          · rw [Polynomial.degree_eq_natDegree hb0] at hb_deg_lt ⊢
            have hlt1 : b.natDegree < 1 := WithBot.coe_lt_coe.mp hb_deg_lt
            have hb0' : b.natDegree = 0 := by omega
            rw [hb0']
            exact le_rfl
        exact Polynomial.eq_C_of_degree_le_zero hle0
      have hy0_sq : y₀ ^ 2 = 5 * (u ^ 5 - 5 * u ^ 3 + 4 * u + 5) := by
        rcases ha_dvd with ⟨Q, hQ⟩
        have hev := congrArg (Polynomial.eval u) hQ
        rw [ha_eq, hb_eq] at hev
        simp only [curvePoly45, polyF45, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_add,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat,
          sub_self, zero_mul] at hev
        linarith only [hev]
      have haeval : Polynomial.aeval theta45 a = theta45 - (u : K45) := by
        rw [ha_eq, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
        simp
      change IsSquare (vK (Polynomial.aeval theta45 a))
      rw [haeval]
      by_cases hu : 1 < vP u
      · have hV5 : vP (u ^ 5) = (vP u) ^ 5 := map_pow vP u 5
        have ht3 : vP (-5 * u ^ 3) < (vP u) ^ 5 := by
          rw [map_mul, Valuation.map_neg, hvp5, one_mul, map_pow]
          exact pow_lt_pow_right₀ hu (by norm_num)
        have ht1 : vP (4 * u) < (vP u) ^ 5 := by
          rw [map_mul]
          calc vP 4 * vP u ≤ 1 * vP u := mul_le_mul_left (hvp_int 4) (vP u)
            _ = (vP u) ^ 1 := by simp
            _ < (vP u) ^ 5 := pow_lt_pow_right₀ hu (by norm_num)
        have ht0 : vP (5 : ℚ) < (vP u) ^ 5 := by
          rw [hvp5]
          simpa using pow_lt_pow_right₀ hu (by norm_num : 0 < 5)
        have hrest : vP (-5 * u ^ 3 + 4 * u + 5) < vP (u ^ 5) := by
          rw [hV5]
          exact lt_of_le_of_lt (vP.map_add _ _) (max_lt (lt_of_le_of_lt (vP.map_add _ _) (max_lt ht3
              ht1)) ht0)
        have hfu : vP (u ^ 5 - 5 * u ^ 3 + 4 * u + 5) = (vP u) ^ 5 := by
          have hrew : u ^ 5 - 5 * u ^ 3 + 4 * u + 5 = u ^ 5 + (-5 * u ^ 3 + 4 * u + 5) := by ring
          rw [hrew, Valuation.map_add_eq_of_lt_left vP hrest, hV5]
        have hy5 : (vP u) ^ 5 = (vP y₀) ^ 2 := by
          have := congrArg vP hy0_sq
          rw [map_pow, map_mul, hvp5, one_mul, hfu] at this
          exact this.symm
        have hu_ne : vP u ≠ 0 := ne_of_gt (lt_trans zero_lt_one hu)
        have hsq_u : IsSquare (vK (u : K45)) := hsq_K_of_P u (hodd5_sq (vP u) (vP y₀) hu_ne hy5)
        have hlt_u : vK theta45 < vK (u : K45) := lt_of_le_of_lt hvK_theta (hvK_lt_one_gt u hu)
        rw [Valuation.map_sub_eq_of_lt_right vK hlt_u]
        exact hsq_u
      · push Not at hu
        have hvKu : vK (u : K45) ≤ 1 := hvK_le_one_of_vP u hu
        have hdiff_neg : vK (theta45 - (u : K45)) = vK ((u : K45) - theta45) := by
          rw [← neg_sub (u : K45) theta45, Valuation.map_neg]
        rw [hdiff_neg]
        have hle1 : vK ((u : K45) - theta45) ≤ 1 := hsub_le_one (u : K45) theta45 hvKu hvK_theta
        rcases eq_or_lt_of_le hle1 with h1 | hlt1
        · rw [h1]; exact ⟨1, (mul_one 1).symm⟩
        · let G : K45 := (u : K45) ^ 3 + 2 * (u : K45) ^ 2 * theta45 + 3 * (u : K45) * theta45 ^ 2 +
            4 * theta45 ^ 3 - 5 * (u : K45) - 10 * theta45
          have htaylor : (u : K45) ^ 5 - 5 * (u : K45) ^ 3 + 4 * (u : K45) + 5 =
              ((u : K45) - theta45) *
                ((5 * theta45 ^ 4 - 15 * theta45 ^ 2 + 4) + ((u : K45) - theta45) * G) := by
            dsimp only [G]
            linear_combination hf_root
          have hG_le : vK G ≤ 1 := by
            dsimp only [G]
            refine hsub_le_one _ _ (hsub_le_one _ _ (hadd_le_one _ _ (hadd_le_one _ _ (hadd_le_one _
                _ ?_ ?_) ?_) ?_) ?_) ?_
            · exact hpow_le_one _ 3 hvKu
            · exact hmul_le_one _ _ (hmul_le_one _ _ (hvK_int 2) (hpow_le_one _ 2 hvKu)) hvK_theta
            · exact hmul_le_one _ _ (hmul_le_one _ _ (hvK_int 3) hvKu) (hpow_le_one _ 2 hvK_theta)
            · exact hmul_le_one _ _ (hvK_int 4) (hpow_le_one _ 3 hvK_theta)
            · exact hmul_le_one _ _ (hvK_int 5) hvKu
            · exact hmul_le_one _ _ (hvK_int 10) hvK_theta
          have hterm_lt : vK (((u : K45) - theta45) * G) < vK (5 * theta45 ^ 4 - 15 * theta45 ^ 2 +
              4) := by
            rw [map_mul, show vK (5 * theta45 ^ 4 - 15 * theta45 ^ 2 + 4) = 1 from hf']
            calc vK ((u : K45) - theta45) * vK G ≤ vK ((u : K45) - theta45) * 1 :=
                  mul_le_mul_right hG_le _
              _ = vK ((u : K45) - theta45) := mul_one _
              _ < 1 := hlt1
          have hsum1 : vK ((5 * theta45 ^ 4 - 15 * theta45 ^ 2 + 4) + ((u : K45) - theta45) * G) =
              1 := by
            rw [Valuation.map_add_eq_of_lt_left vK hterm_lt]; exact hf'
          have hy0_K : (y₀ : K45) ^ 2 = 5 * ((u : K45) ^ 5 - 5 * (u : K45) ^ 3 + 4 * (u : K45) +
              5) := by
            exact_mod_cast hy0_sq
          refine ⟨vK (y₀ : K45), ?_⟩
          calc vK ((u : K45) - theta45)
              = vK ((u : K45) - theta45) * 1 := (mul_one _).symm
            _ = vK ((u : K45) - theta45) *
                  vK ((5 * theta45 ^ 4 - 15 * theta45 ^ 2 + 4) + ((u : K45) - theta45) * G) := by
                rw [hsum1]
            _ = vK ((u : K45) ^ 5 - 5 * (u : K45) ^ 3 + 4 * (u : K45) + 5) := by
                rw [← map_mul, ← htaylor]
            _ = vK 5 * vK ((u : K45) ^ 5 - 5 * (u : K45) ^ 3 + 4 * (u : K45) + 5) := by
                rw [hvK5, one_mul]
            _ = vK ((y₀ : K45) ^ 2) := by rw [← map_mul, ← hy0_K]
            _ = vK (y₀ : K45) * vK (y₀ : K45) := by rw [sq, map_mul]
    · let s₁ : ℚ := -a.coeff 1
      let s₂ : ℚ := a.coeff 0
      let b₁ : ℚ := b.coeff 1
      let b₀ : ℚ := b.coeff 0
      have ha_eq : a = Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ := by
        ext k
        match k with
        | 0 => simp [s₂]
        | 1 => simp [s₁]
        | 2 =>
          have hlc : a.coeff 2 = 1 := by rw [← hdeg2]; exact ha_monic
          simp [hlc]
        | k + 3 =>
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < k + 3)]
      have hb_eq : b = Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀ := by
        have ha_deg : a.degree = 2 := by
          rw [Polynomial.degree_eq_natDegree ha_monic.ne_zero, hdeg2]; rfl
        rw [ha_deg] at hb_deg_lt
        ext k
        match k with
        | 0 => simp [b₀]
        | 1 => simp [b₁]
        | k + 2 =>
          have hk : b.degree < (k + 2 : ℕ) := lt_of_lt_of_le hb_deg_lt (by norm_cast; omega)
          simp [Polynomial.coeff_eq_zero_of_degree_lt hk]
      let q₂ : ℚ := 5 * s₁
      let q₁ : ℚ := 5 * s₁ ^ 2 - 5 * s₂ - 25
      let q₀ : ℚ := -b₁ ^ 2 + 5 * s₁ ^ 3 - 10 * s₁ * s₂ - 25 * s₁
      let q : Polynomial ℚ := 5 * Polynomial.X ^ 3 + Polynomial.C q₂ * Polynomial.X ^ 2 +
        Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀
      let rem₁ : ℚ := 20 + s₁ * q₀ - s₂ * q₁ - 2 * b₁ * b₀
      let rem₀ : ℚ := 25 - s₂ * q₀ - b₀ ^ 2
      have hdiv_id : curvePoly45 ℚ - b ^ 2 = a * q + (Polynomial.C rem₁ * Polynomial.X +
          Polynomial.C rem₀) := by
        rw [ha_eq, hb_eq]
        simp only [curvePoly45, polyF45, q, q₂, q₁, q₀, rem₁, rem₀, map_add, map_sub, map_mul,
          map_neg, map_pow, map_ofNat]
        ring
      have hrem_zero : Polynomial.C rem₁ * Polynomial.X + Polynomial.C rem₀ = 0 := by
        have hdvd_rem : a ∣ Polynomial.C rem₁ * Polynomial.X + Polynomial.C rem₀ := by
          have h1 : Polynomial.C rem₁ * Polynomial.X + Polynomial.C rem₀ =
              (curvePoly45 ℚ - b ^ 2) - a * q := by rw [hdiv_id]; ring
          rw [h1]
          exact dvd_sub ha_dvd (dvd_mul_right a q)
        by_contra hne
        have hle := Polynomial.natDegree_le_of_dvd hdvd_rem hne
        have hrem_deg : (Polynomial.C rem₁ * Polynomial.X + Polynomial.C rem₀).natDegree ≤ 1 := by
          compute_degree!
        omega
      have hrem1 : rem₁ = 0 := by
        have := congrArg (fun P => P.coeff 1) hrem_zero
        simpa using this
      have hrem0 : rem₀ = 0 := by
        have := congrArg (fun P => P.coeff 0) hrem_zero
        simpa using this
      have haeval : Polynomial.aeval theta45 a =
          theta45 ^ 2 - (s₁ : K45) * theta45 + (s₂ : K45) := by
        rw [ha_eq]; simp
      have hbeval : Polynomial.aeval theta45 b = (b₁ : K45) * theta45 + (b₀ : K45) := by
        rw [hb_eq]; simp
      have hqeval : Polynomial.aeval theta45 q =
          5 * theta45 ^ 3 + (q₂ : K45) * theta45 ^ 2 + (q₁ : K45) * theta45 + (q₀ : K45) := by
        simp [q, map_ofNat]
      have haq_eq_b2 : Polynomial.aeval theta45 a * (-Polynomial.aeval theta45 q) =
          (Polynomial.aeval theta45 b) ^ 2 := by
        rw [hrem_zero, add_zero] at hdiv_id
        have h0 := congrArg (Polynomial.aeval theta45) hdiv_id
        have hF0 : Polynomial.aeval theta45 (curvePoly45 ℚ) = 0 := by
          simp only [curvePoly45, polyF45, map_mul, map_add, map_sub, map_pow, map_ofNat,
            Polynomial.aeval_X]
          linear_combination 5 * hf_root
        rw [map_sub, map_pow, map_mul, hF0, zero_sub] at h0
        linear_combination h0
      have hderiv_id : 5 * (5 * theta45 ^ 4 - 15 * theta45 ^ 2 + 4) =
          2 * Polynomial.aeval theta45 b * (b₁ : K45) +
          (2 * theta45 - (s₁ : K45)) * Polynomial.aeval theta45 q +
          Polynomial.aeval theta45 a * (15 * theta45 ^ 2 + 2 * (q₂ : K45) * theta45 +
            (q₁ : K45)) := by
        have hrem1_K : (20 : K45) + (s₁ : K45) * (q₀ : K45) - (s₂ : K45) * (q₁ : K45) -
            2 * (b₁ : K45) * (b₀ : K45) = 0 := by
          exact_mod_cast hrem1
        have hq2K : (q₂ : K45) = 5 * (s₁ : K45) := by exact_mod_cast (rfl : q₂ = 5 * s₁)
        have hq1K : (q₁ : K45) = 5 * (s₁ : K45) ^ 2 - 5 * (s₂ : K45) - 25 := by
          exact_mod_cast (rfl : q₁ = 5 * s₁ ^ 2 - 5 * s₂ - 25)
        have hq0K : (q₀ : K45) = -(b₁ : K45) ^ 2 + 5 * (s₁ : K45) ^ 3 -
            10 * (s₁ : K45) * (s₂ : K45) - 25 * (s₁ : K45) := by
          exact_mod_cast (rfl : q₀ = -b₁ ^ 2 + 5 * s₁ ^ 3 - 10 * s₁ * s₂ - 25 * s₁)
        rw [haeval, hbeval, hqeval, hq2K, hq1K, hq0K]
        rw [hq1K, hq0K] at hrem1_K
        linear_combination hrem1_K
      change IsSquare (vK (Polynomial.aeval theta45 a))
      by_cases hs : vP s₁ ≤ 1 ∧ vP s₂ ≤ 1
      · rcases hs with ⟨hs1, hs2⟩
        have hvKs1 : vK (s₁ : K45) ≤ 1 := hvK_le_one_of_vP s₁ hs1
        have hvKs2 : vK (s₂ : K45) ≤ 1 := hvK_le_one_of_vP s₂ hs2
        by_cases hb_int : vP b₁ ≤ 1 ∧ vP b₀ ≤ 1
        · rcases hb_int with ⟨hb1, hb0⟩
          have hvKb1 : vK (b₁ : K45) ≤ 1 := hvK_le_one_of_vP b₁ hb1
          have hvKb0 : vK (b₀ : K45) ≤ 1 := hvK_le_one_of_vP b₀ hb0
          have hvKq2 : vK (q₂ : K45) ≤ 1 := by
            have : (q₂ : K45) = 5 * (s₁ : K45) := by exact_mod_cast (rfl : q₂ = 5 * s₁)
            rw [this]; exact hmul_le_one _ _ (hvK_int 5) hvKs1
          have hvKq1 : vK (q₁ : K45) ≤ 1 := by
            have : (q₁ : K45) = 5 * (s₁ : K45) ^ 2 - 5 * (s₂ : K45) - 25 := by
              exact_mod_cast (rfl : q₁ = 5 * s₁ ^ 2 - 5 * s₂ - 25)
            rw [this]
            exact hsub_le_one _ _ (hsub_le_one _ _
              (hmul_le_one _ _ (hvK_int 5) (hpow_le_one _ 2 hvKs1))
              (hmul_le_one _ _ (hvK_int 5) hvKs2)) (hvK_int 25)
          have hvKq0 : vK (q₀ : K45) ≤ 1 := by
            have : (q₀ : K45) = -(b₁ : K45) ^ 2 + 5 * (s₁ : K45) ^ 3 -
                10 * (s₁ : K45) * (s₂ : K45) - 25 * (s₁ : K45) := by
              exact_mod_cast (rfl : q₀ = -b₁ ^ 2 + 5 * s₁ ^ 3 - 10 * s₁ * s₂ - 25 * s₁)
            rw [this]
            refine hsub_le_one _ _ (hsub_le_one _ _ (hadd_le_one _ _ ?_ ?_) ?_) ?_
            · rw [Valuation.map_neg]; exact hpow_le_one _ 2 hvKb1
            · exact hmul_le_one _ _ (hvK_int 5) (hpow_le_one _ 3 hvKs1)
            · exact hmul_le_one _ _ (hmul_le_one _ _ (hvK_int 10) hvKs1) hvKs2
            · exact hmul_le_one _ _ (hvK_int 25) hvKs1
          have hvKa : vK (Polynomial.aeval theta45 a) ≤ 1 := by
            rw [haeval]
            exact hadd_le_one _ _ (hsub_le_one _ _ (hpow_le_one _ 2 hvK_theta)
              (hmul_le_one _ _ hvKs1 hvK_theta)) hvKs2
          have hvKq : vK (Polynomial.aeval theta45 q) ≤ 1 := by
            rw [hqeval]
            exact hadd_le_one _ _ (hadd_le_one _ _ (hadd_le_one _ _
              (hmul_le_one _ _ (hvK_int 5) (hpow_le_one _ 3 hvK_theta))
              (hmul_le_one _ _ hvKq2 (hpow_le_one _ 2 hvK_theta)))
              (hmul_le_one _ _ hvKq1 hvK_theta)) hvKq0
          rcases eq_or_lt_of_le hvKa with h1 | hlt1
          · rw [h1]; exact ⟨1, (mul_one 1).symm⟩
          · have hvKq1_eq : vK (Polynomial.aeval theta45 q) = 1 := by
              rcases eq_or_lt_of_le hvKq with hq1 | hqlt
              · exact hq1
              · exfalso
                have hb2_lt : vK (Polynomial.aeval theta45 b) ^ 2 < 1 := by
                  rw [← map_pow, ← haq_eq_b2, map_mul, Valuation.map_neg]
                  calc vK (Polynomial.aeval theta45 a) * vK (Polynomial.aeval theta45 q)
                      ≤ vK (Polynomial.aeval theta45 a) * 1 := mul_le_mul_right hvKq _
                    _ = vK (Polynomial.aeval theta45 a) := mul_one _
                    _ < 1 := hlt1
                have hb_lt : vK (Polynomial.aeval theta45 b) < 1 := by
                  by_contra hge; push Not at hge
                  have h1le : (1 : WithZero (Multiplicative ℤ)) ≤
                      vK (Polynomial.aeval theta45 b) ^ 2 := by
                    simpa using pow_le_pow_left₀ zero_le hge 2
                  exact not_lt_of_ge h1le hb2_lt
                have ht1 : vK (2 * Polynomial.aeval theta45 b * (b₁ : K45)) < 1 := by
                  rw [map_mul, map_mul, hvK2, one_mul]
                  calc vK (Polynomial.aeval theta45 b) * vK (b₁ : K45)
                      ≤ vK (Polynomial.aeval theta45 b) * 1 := mul_le_mul_right hvKb1 _
                    _ = vK (Polynomial.aeval theta45 b) := mul_one _
                    _ < 1 := hb_lt
                have ht2 : vK ((2 * theta45 - (s₁ : K45)) * Polynomial.aeval theta45 q) < 1 := by
                  rw [map_mul]
                  have ha' : vK (2 * theta45 - (s₁ : K45)) ≤ 1 :=
                    hsub_le_one _ _ (hmul_le_one _ _ (hvK_int 2) hvK_theta) hvKs1
                  calc vK (2 * theta45 - (s₁ : K45)) * vK (Polynomial.aeval theta45 q)
                      ≤ 1 * vK (Polynomial.aeval theta45 q) := mul_le_mul_left ha' _
                    _ = vK (Polynomial.aeval theta45 q) := one_mul _
                    _ < 1 := hqlt
                have ht3 : vK (Polynomial.aeval theta45 a *
                    (15 * theta45 ^ 2 + 2 * (q₂ : K45) * theta45 + (q₁ : K45))) < 1 := by
                  rw [map_mul]
                  have hq' : vK (15 * theta45 ^ 2 + 2 * (q₂ : K45) * theta45 + (q₁ : K45)) ≤ 1 :=
                    hadd_le_one _ _ (hadd_le_one _ _
                      (hmul_le_one _ _ (hvK_int 15) (hpow_le_one _ 2 hvK_theta))
                      (hmul_le_one _ _ (hmul_le_one _ _ (hvK_int 2) hvKq2) hvK_theta)) hvKq1
                  calc vK (Polynomial.aeval theta45 a) *
                        vK (15 * theta45 ^ 2 + 2 * (q₂ : K45) * theta45 + (q₁ : K45))
                      ≤ vK (Polynomial.aeval theta45 a) * 1 := mul_le_mul_right hq' _
                    _ = vK (Polynomial.aeval theta45 a) := mul_one _
                    _ < 1 := hlt1
                have hsum_lt : vK (5 * (5 * theta45 ^ 4 - 15 * theta45 ^ 2 + 4)) < 1 := by
                  rw [hderiv_id]
                  exact lt_of_le_of_lt (vK.map_add _ _) (max_lt (lt_of_le_of_lt (vK.map_add _ _)
                      (max_lt ht1 ht2)) ht3)
                have hsum_eq : vK (5 * (5 * theta45 ^ 4 - 15 * theta45 ^ 2 + 4)) = 1 := by
                  rw [map_mul, hvK5, one_mul]; exact hf'
                exact (ne_of_lt hsum_lt) hsum_eq
            refine ⟨vK (Polynomial.aeval theta45 b), ?_⟩
            calc vK (Polynomial.aeval theta45 a)
                = vK (Polynomial.aeval theta45 a) * vK (-Polynomial.aeval theta45 q) := by
                  rw [Valuation.map_neg, hvKq1_eq, mul_one]
              _ = vK ((Polynomial.aeval theta45 b) ^ 2) := by rw [← map_mul, haq_eq_b2]
              _ = vK (Polynomial.aeval theta45 b) * vK (Polynomial.aeval theta45 b) := by
                  rw [sq, map_mul]
        · have hb0_le_b1 : vP b₀ ≤ vP b₁ := by
            by_contra hlt; push Not at hlt
            have hb0_gt1 : 1 < vP b₀ := by
              by_contra hle; push Not at hle
              exact hb_int ⟨le_trans (le_of_lt hlt) hle, hle⟩
            have hb0_eq : b₀ ^ 2 = b₁ ^ 2 * s₂ + (-5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 +
                25 * s₁ * s₂ + 25) := by
              dsimp only [rem₀, q₀] at hrem0
              linarith only [hrem0]
            have hP_le1 : vP (-5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25) ≤ 1 := by
              have hmP : ∀ x y : ℚ, vP x ≤ 1 → vP y ≤ 1 → vP (x * y) ≤ 1 := fun x y hx hy => by
                rw [map_mul]; exact le_trans (mul_le_mul' hx hy) (by simp)
              have haP : ∀ x y : ℚ, vP x ≤ 1 → vP y ≤ 1 → vP (x + y) ≤ 1 :=
                fun x y hx hy => le_trans (vP.map_add x y) (max_le hx hy)
              have hpP : ∀ (x : ℚ) (k : ℕ), vP x ≤ 1 → vP (x ^ k) ≤ 1 := fun x k hx => by
                rw [map_pow]; exact le_trans (pow_le_pow_left₀ zero_le hx k) (by simp)
              exact haP _ _ (haP _ _ (haP _ _
                (hmP _ _ (hmP _ _ (hvp_int (-5)) (hpP _ 3 hs1)) hs2)
                (hmP _ _ (hmP _ _ (hvp_int 10) hs1) (hpP _ 2 hs2)))
                (hmP _ _ (hmP _ _ (hvp_int 25) hs1) hs2)) (hvp_int 25)
            have h1 : vP (b₁ ^ 2 * s₂) < vP (b₀ ^ 2) := by
              rw [map_mul, map_pow, map_pow]
              calc (vP b₁) ^ 2 * vP s₂ ≤ (vP b₁) ^ 2 * 1 := mul_le_mul_right hs2 _
                _ = (vP b₁) ^ 2 := mul_one _
                _ < (vP b₀) ^ 2 := pow_lt_pow_left₀ hlt zero_le (by norm_num)
            have h2 : vP (-5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25) < vP (b₀ ^ 2) :=
                by
              rw [map_pow]
              exact lt_of_le_of_lt hP_le1 (by simpa using pow_lt_pow_right₀ hb0_gt1 (by norm_num : 0
                  < 2))
            have hlt_sq : vP (b₀ ^ 2) < vP (b₀ ^ 2) := by
              conv_lhs => rw [hb0_eq]
              exact lt_of_le_of_lt (vP.map_add _ _) (max_lt h1 h2)
            exact lt_irrefl _ hlt_sq
          have hb1_gt1 : 1 < vP b₁ := by
            by_contra hle; push Not at hle
            exact hb_int ⟨hle, le_trans hb0_le_b1 hle⟩
          have hvKb1_gt1 : 1 < vK (b₁ : K45) := hvK_lt_one_gt b₁ hb1_gt1
          have hvKb1_sq_gt1 : 1 < vK (b₁ : K45) ^ 2 := by
            simpa using pow_lt_pow_right₀ hvKb1_gt1 (by norm_num : 0 < 2)
          have hq_split : Polynomial.aeval theta45 q = -((b₁ : K45) ^ 2) +
              (5 * theta45 ^ 3 + 5 * (s₁ : K45) * theta45 ^ 2 +
                (5 * (s₁ : K45) ^ 2 - 5 * (s₂ : K45) - 25) * theta45 +
                (5 * (s₁ : K45) ^ 3 - 10 * (s₁ : K45) * (s₂ : K45) - 25 * (s₁ : K45))) := by
            rw [hqeval]
            have hq2K : (q₂ : K45) = 5 * (s₁ : K45) := by exact_mod_cast (rfl : q₂ = 5 * s₁)
            have hq1K : (q₁ : K45) = 5 * (s₁ : K45) ^ 2 - 5 * (s₂ : K45) - 25 := by
              exact_mod_cast (rfl : q₁ = 5 * s₁ ^ 2 - 5 * s₂ - 25)
            have hq0K : (q₀ : K45) = -(b₁ : K45) ^ 2 + 5 * (s₁ : K45) ^ 3 -
                10 * (s₁ : K45) * (s₂ : K45) - 25 * (s₁ : K45) := by
              exact_mod_cast (rfl : q₀ = -b₁ ^ 2 + 5 * s₁ ^ 3 - 10 * s₁ * s₂ - 25 * s₁)
            rw [hq2K, hq1K, hq0K]; ring
          have hrest_le1 : vK (5 * theta45 ^ 3 + 5 * (s₁ : K45) * theta45 ^ 2 +
              (5 * (s₁ : K45) ^ 2 - 5 * (s₂ : K45) - 25) * theta45 +
              (5 * (s₁ : K45) ^ 3 - 10 * (s₁ : K45) * (s₂ : K45) - 25 * (s₁ : K45))) ≤ 1 := by
            refine hadd_le_one _ _ (hadd_le_one _ _ (hadd_le_one _ _ ?_ ?_) ?_) ?_
            · exact hmul_le_one _ _ (hvK_int 5) (hpow_le_one _ 3 hvK_theta)
            · exact hmul_le_one _ _ (hmul_le_one _ _ (hvK_int 5) hvKs1) (hpow_le_one _ 2 hvK_theta)
            · exact hmul_le_one _ _ (hsub_le_one _ _ (hsub_le_one _ _
                (hmul_le_one _ _ (hvK_int 5) (hpow_le_one _ 2 hvKs1))
                (hmul_le_one _ _ (hvK_int 5) hvKs2)) (hvK_int 25)) hvK_theta
            · exact hsub_le_one _ _ (hsub_le_one _ _
                (hmul_le_one _ _ (hvK_int 5) (hpow_le_one _ 3 hvKs1))
                (hmul_le_one _ _ (hmul_le_one _ _ (hvK_int 10) hvKs1) hvKs2))
                (hmul_le_one _ _ (hvK_int 25) hvKs1)
          have hvKq_eq : vK (Polynomial.aeval theta45 q) = vK (b₁ : K45) ^ 2 := by
            rw [hq_split, Valuation.map_add_eq_of_lt_left vK]
            · rw [Valuation.map_neg, map_pow]
            · rw [Valuation.map_neg, map_pow]
              exact lt_of_le_of_lt hrest_le1 hvKb1_sq_gt1
          have hvb1_ne : vK (b₁ : K45) ≠ 0 := ne_of_gt (lt_trans zero_lt_one hvKb1_gt1)
          refine ⟨vK (Polynomial.aeval theta45 b) * (vK (b₁ : K45))⁻¹, ?_⟩
          have hmul_eq : vK (Polynomial.aeval theta45 a) * vK (b₁ : K45) ^ 2 =
              vK (Polynomial.aeval theta45 b) ^ 2 := by
            rw [← hvKq_eq, ← Valuation.map_neg vK (Polynomial.aeval theta45 q), ← map_mul,
              haq_eq_b2, map_pow]
          calc vK (Polynomial.aeval theta45 a)
              = (vK (Polynomial.aeval theta45 a) * vK (b₁ : K45) ^ 2) * (vK (b₁ : K45) ^ 2)⁻¹ := by
                rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hvb1_ne), mul_one]
            _ = vK (Polynomial.aeval theta45 b) ^ 2 * ((vK (b₁ : K45))⁻¹) ^ 2 := by
                rw [hmul_eq, inv_pow]
            _ = (vK (Polynomial.aeval theta45 b) * (vK (b₁ : K45))⁻¹) *
                  (vK (Polynomial.aeval theta45 b) * (vK (b₁ : K45))⁻¹) := by
                rw [← mul_pow, sq]
      · have hs2_gt1 : 1 < vP s₂ := by
          by_contra hle; push Not at hle
          have hs1_gt1 : 1 < vP s₁ := by
            by_contra h1; push Not at h1; exact hs ⟨h1, hle⟩
          exact h_not_s1dom ⟨hdeg2, hs1_gt1, le_trans hle (le_of_lt hs1_gt1)⟩
        have hs1_lt_s2 : vP s₁ < vP s₂ := by
          by_contra hle; push Not at hle
          exact h_not_s1dom ⟨hdeg2, lt_of_lt_of_le hs2_gt1 hle, hle⟩
        set V := vP s₂
        have hV_gt1 : 1 < V := hs2_gt1
        have hV_pos : 0 < V := lt_trans zero_lt_one hV_gt1
        have hterm : ∀ (c : ℤ) (i j : ℕ), i + j ≤ 5 → (i ≠ 0 ∨ j < 5) →
            vP ((c : ℚ) * s₁ ^ i * s₂ ^ j) < V ^ 5 := by
          intro c i j hij hne
          rw [map_mul, map_mul, map_pow, map_pow]
          calc vP (c : ℚ) * (vP s₁) ^ i * V ^ j
              ≤ 1 * (vP s₁) ^ i * V ^ j :=
                mul_le_mul_left (mul_le_mul_left (hvp_int c) _) _
            _ = (vP s₁) ^ i * V ^ j := by rw [one_mul]
            _ < V ^ 5 := by
              rcases hne with hi | hj
              · have hi_lt : (vP s₁) ^ i < V ^ i := pow_lt_pow_left₀ hs1_lt_s2 zero_le hi
                have hVj_pos : 0 < V ^ j := pow_pos hV_pos j
                calc (vP s₁) ^ i * V ^ j < V ^ i * V ^ j := mul_lt_mul_of_pos_right hi_lt hVj_pos
                  _ = V ^ (i + j) := (pow_add V i j).symm
                  _ ≤ V ^ 5 := pow_le_pow_right₀ (le_of_lt hV_gt1) hij
              · by_cases hi0 : i = 0
                · subst hi0; rw [pow_zero, one_mul]; exact pow_lt_pow_right₀ hV_gt1 hj
                · have hi_lt : (vP s₁) ^ i < V ^ i := pow_lt_pow_left₀ hs1_lt_s2 zero_le hi0
                  have hVj_pos : 0 < V ^ j := pow_pos hV_pos j
                  calc (vP s₁) ^ i * V ^ j < V ^ i * V ^ j := mul_lt_mul_of_pos_right hi_lt hVj_pos
                    _ = V ^ (i + j) := (pow_add V i j).symm
                    _ ≤ V ^ 5 := pow_le_pow_right₀ (le_of_lt hV_gt1) hij
        have hadd_lt : ∀ x y : ℚ, vP x < V ^ 5 → vP y < V ^ 5 → vP (x + y) < V ^ 5 :=
          fun x y hx hy => lt_of_le_of_lt (vP.map_add x y) (max_lt hx hy)
        have hnorm_split : Algebra.norm ℚ (theta45 ^ 2 - (s₁ : K45) * theta45 + (s₂ : K45)) =
            s₂ ^ 5 +
            (((10 : ℤ) : ℚ) * s₁ ^ 0 * s₂ ^ 4 + ((33 : ℤ) : ℚ) * s₁ ^ 0 * s₂ ^ 3 +
             ((40 : ℤ) : ℚ) * s₁ ^ 0 * s₂ ^ 2 + ((16 : ℤ) : ℚ) * s₁ ^ 0 * s₂ ^ 1 +
             ((25 : ℤ) : ℚ) * s₁ ^ 0 * s₂ ^ 0 + ((-5 : ℤ) : ℚ) * s₁ ^ 2 * s₂ ^ 3 +
             ((5 : ℤ) : ℚ) * s₁ ^ 5 * s₂ ^ 0 + ((4 : ℤ) : ℚ) * s₁ ^ 4 * s₂ ^ 1 +
             ((-25 : ℤ) : ℚ) * s₁ ^ 3 * s₂ ^ 1 + ((-25 : ℤ) : ℚ) * s₁ ^ 3 * s₂ ^ 0 +
             ((-16 : ℤ) : ℚ) * s₁ ^ 2 * s₂ ^ 2 + ((-20 : ℤ) : ℚ) * s₁ ^ 2 * s₂ ^ 1 +
             ((25 : ℤ) : ℚ) * s₁ ^ 1 * s₂ ^ 2 + ((75 : ℤ) : ℚ) * s₁ ^ 1 * s₂ ^ 1 +
             ((20 : ℤ) : ℚ) * s₁ ^ 1 * s₂ ^ 0) := by
          rw [h_norm_deg2 s₁ s₂]; push_cast; ring
        have hR_lt : vP (((10 : ℤ) : ℚ) * s₁ ^ 0 * s₂ ^ 4 + ((33 : ℤ) : ℚ) * s₁ ^ 0 * s₂ ^ 3 +
             ((40 : ℤ) : ℚ) * s₁ ^ 0 * s₂ ^ 2 + ((16 : ℤ) : ℚ) * s₁ ^ 0 * s₂ ^ 1 +
             ((25 : ℤ) : ℚ) * s₁ ^ 0 * s₂ ^ 0 + ((-5 : ℤ) : ℚ) * s₁ ^ 2 * s₂ ^ 3 +
             ((5 : ℤ) : ℚ) * s₁ ^ 5 * s₂ ^ 0 + ((4 : ℤ) : ℚ) * s₁ ^ 4 * s₂ ^ 1 +
             ((-25 : ℤ) : ℚ) * s₁ ^ 3 * s₂ ^ 1 + ((-25 : ℤ) : ℚ) * s₁ ^ 3 * s₂ ^ 0 +
             ((-16 : ℤ) : ℚ) * s₁ ^ 2 * s₂ ^ 2 + ((-20 : ℤ) : ℚ) * s₁ ^ 2 * s₂ ^ 1 +
             ((25 : ℤ) : ℚ) * s₁ ^ 1 * s₂ ^ 2 + ((75 : ℤ) : ℚ) * s₁ ^ 1 * s₂ ^ 1 +
             ((20 : ℤ) : ℚ) * s₁ ^ 1 * s₂ ^ 0) < V ^ 5 := by
          refine hadd_lt _ _ (hadd_lt _ _ (hadd_lt _ _ (hadd_lt _ _ (hadd_lt _ _ (hadd_lt _ _
            (hadd_lt _ _ (hadd_lt _ _ (hadd_lt _ _ (hadd_lt _ _ (hadd_lt _ _ (hadd_lt _ _
            (hadd_lt _ _ (hadd_lt _ _ ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
          · exact hterm 10 0 4 (by norm_num) (Or.inr (by norm_num))
          · exact hterm 33 0 3 (by norm_num) (Or.inr (by norm_num))
          · exact hterm 40 0 2 (by norm_num) (Or.inr (by norm_num))
          · exact hterm 16 0 1 (by norm_num) (Or.inr (by norm_num))
          · exact hterm 25 0 0 (by norm_num) (Or.inr (by norm_num))
          · exact hterm (-5) 2 3 (by norm_num) (Or.inl (by norm_num))
          · exact hterm 5 5 0 (by norm_num) (Or.inl (by norm_num))
          · exact hterm 4 4 1 (by norm_num) (Or.inl (by norm_num))
          · exact hterm (-25) 3 1 (by norm_num) (Or.inl (by norm_num))
          · exact hterm (-25) 3 0 (by norm_num) (Or.inl (by norm_num))
          · exact hterm (-16) 2 2 (by norm_num) (Or.inl (by norm_num))
          · exact hterm (-20) 2 1 (by norm_num) (Or.inl (by norm_num))
          · exact hterm 25 1 2 (by norm_num) (Or.inl (by norm_num))
          · exact hterm 75 1 1 (by norm_num) (Or.inl (by norm_num))
          · exact hterm 20 1 0 (by norm_num) (Or.inl (by norm_num))
        have hvP_norm : vP (Algebra.norm ℚ (Polynomial.aeval theta45 a)) = V ^ 5 := by
          rw [haeval, hnorm_split, Valuation.map_add_eq_of_lt_left vP]
          · exact map_pow vP s₂ 5
          · rw [map_pow]; exact hR_lt
        rcases h_norm_sq a b ⟨ha_monic, ha_deg_le, hb_deg_lt, ha_dvd⟩ with ⟨r, _, hr_sq⟩
        rw [hdeg2] at hr_sq
        have h25_eq : (-5 : K45) ^ 2 = algebraMap ℚ K45 (25 : ℚ) := by
          norm_num
        rw [h25_eq, map_mul, Algebra.norm_algebraMap] at hr_sq
        have hV5_sq : V ^ 5 = (vP r) ^ 2 := by
          have h := congrArg vP hr_sq
          rw [map_mul, map_pow, show vP (25 : ℚ) = 1 from by
            rw [show (25 : ℚ) = 5 ^ 2 by norm_num, map_pow, hvp5, one_pow],
            one_pow, one_mul, hvP_norm, map_pow] at h
          exact h
        have hsq_s2 : IsSquare (vK (s₂ : K45)) :=
          hsq_K_of_P s₂ (hodd5_sq V (vP r) (ne_of_gt hV_pos) hV5_sq)
        have hvK_s2_gt : 1 < vK (s₂ : K45) := hvK_lt_one_gt s₂ hs2_gt1
        have hvK_s1_lt : vK (s₁ : K45) < vK (s₂ : K45) := hvK_lt_of_vP s₁ s₂ hs1_lt_s2
        have hlt_s2 : vK (theta45 ^ 2 - (s₁ : K45) * theta45) < vK (s₂ : K45) := by
          refine lt_of_le_of_lt (vK.map_sub _ _) (max_lt ?_ ?_)
          · exact lt_of_le_of_lt (hpow_le_one _ 2 hvK_theta) hvK_s2_gt
          · rw [map_mul]
            calc vK (s₁ : K45) * vK theta45 ≤ vK (s₁ : K45) * 1 := mul_le_mul_right hvK_theta _
              _ = vK (s₁ : K45) := mul_one _
              _ < vK (s₂ : K45) := hvK_s1_lt
        rw [haeval, Valuation.map_add_eq_of_lt_right vK hlt_s2]
        exact hsq_s2
  have h_s5 :
      ∀ (p : ℕ), p.Prime → p ≠ 2 → p ≠ 5 →
        ∀ (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K45))
          (vp : IsDedekindDomain.HeightOneSpectrum ℤ),
        vp.asIdeal = Ideal.span {(p : ℤ)} →
        ∀ (e : ℕ), 1 ≤ e →
        (∀ c : ℚ, v.valuation K45 (c : K45) = (vp.valuation ℚ c) ^ e) →
        v.valuation K45 (5 * theta45 ^ 4 - 15 * theta45 ^ 2 + 4) = 1 →
        ∀ (a b : Polynomial ℚ), IsReducedMumford45 a b →
        a.natDegree = 2 →
        1 < vp.valuation ℚ (-a.coeff 1) →
        vp.valuation ℚ (a.coeff 0) ≤ vp.valuation ℚ (-a.coeff 1) →
        IsSquare (v.valuation K45 (Polynomial.aeval theta45 a)) := by
    clear h_ok h_norm_deg2 h_norm_sq a b hred v hv5 h_s2 h_s3 h_s4
    intro p hp hp2 hp5 v vp hvp e he hpow hf' a b hred hdeg2 hs1_gt hs2_le
    let vK := v.valuation K45
    let vP := vp.valuation ℚ
    have he0 : e ≠ 0 := by omega
    have hvp_int : ∀ n : ℤ, vP (n : ℚ) ≤ 1 := by
      intro n
      have h1 : (n : ℚ) = algebraMap ℤ ℚ n := by simp
      change vp.valuation ℚ (n : ℚ) ≤ 1
      rw [h1, vp.valuation_of_algebraMap]
      exact vp.intValuation_le_one n
    have hvK_int : ∀ n : ℤ, vK (n : K45) ≤ 1 := by
      intro n
      have h1 : (n : K45) = ((n : ℚ) : K45) := by norm_cast
      change v.valuation K45 (n : K45) ≤ 1
      rw [h1, hpow (n : ℚ)]
      calc (vP (n : ℚ)) ^ e ≤ 1 ^ e := pow_le_pow_left₀ zero_le (hvp_int n) e
        _ = 1 := one_pow e
    have hvp_unit_nat : ∀ k : ℕ, ¬ p ∣ k → vP (k : ℚ) = 1 := by
      intro k hk
      have h1 : (k : ℚ) = algebraMap ℤ ℚ (k : ℤ) := by simp
      change vp.valuation ℚ (k : ℚ) = 1
      rw [h1, vp.valuation_of_algebraMap,
          IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff,
        hvp, Ideal.mem_span_singleton]
      intro hdvd
      exact hk (Int.natCast_dvd_natCast.mp hdvd)
    have hvp2 : vP (2 : ℚ) = 1 :=
        hvp_unit_nat 2 (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
    have hvp5 : vP (5 : ℚ) = 1 :=
        hvp_unit_nat 5 (fun h => hp5 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h))
    have hvK5 : vK (5 : K45) = 1 := by
      have : (5 : K45) = ((5 : ℚ) : K45) := by norm_cast
      change v.valuation K45 (5 : K45) = 1
      rw [this, hpow 5]; change (vP 5) ^ e = 1; rw [hvp5, one_pow]
    have hvp_p : vP (p : ℚ) = WithZero.exp (-1) := by
      have h1 : (p : ℚ) = algebraMap ℤ ℚ (p : ℤ) := by simp
      change vp.valuation ℚ (p : ℚ) = WithZero.exp (-1)
      rw [h1, vp.valuation_of_algebraMap]
      exact vp.intValuation_singleton (Nat.cast_ne_zero.mpr hp.ne_zero) hvp
    have hf_root : theta45 ^ 5 - 5 * theta45 ^ 3 + 4 * theta45 + 5 = 0 := by
      have h : Polynomial.aeval theta45 (polyF45 ℚ) = 0 := by
        rw [theta45, Polynomial.aeval_def]
        exact AdjoinRoot.eval₂_root (polyF45 ℚ)
      simp only [polyF45, map_add, map_sub, map_mul, map_pow, map_ofNat, Polynomial.aeval_X] at h
      exact h
    have hvK_theta : vK theta45 ≤ 1 := by
      have hfZ_monic : (polyF45 ℤ).Monic := by
        have h1 : polyF45 ℤ = Polynomial.X ^ 5 + (-5 * Polynomial.X ^ 3 + 4 * Polynomial.X + 5) :=
            by
          simp only [polyF45]; ring
        rw [h1]; exact Polynomial.monic_X_pow_add (by compute_degree!)
      have hfZ_root : Polynomial.aeval theta45 (polyF45 ℤ) = 0 := by
        simpa [polyF45, map_ofNat] using hf_root
      have h_int : IsIntegral ℤ theta45 := ⟨polyF45 ℤ, hfZ_monic, hfZ_root⟩
      let θO : NumberField.RingOfIntegers K45 := ⟨theta45, h_int⟩
      have hcoe : theta45 = algebraMap (NumberField.RingOfIntegers K45) K45 θO := rfl
      change v.valuation K45 theta45 ≤ 1
      rw [hcoe, v.valuation_of_algebraMap]
      exact v.intValuation_le_one θO
    have hadd_le_one : ∀ x y : K45, vK x ≤ 1 → vK y ≤ 1 → vK (x + y) ≤ 1 :=
      fun x y hx hy => le_trans (vK.map_add x y) (max_le hx hy)
    have hsub_le_one : ∀ x y : K45, vK x ≤ 1 → vK y ≤ 1 → vK (x - y) ≤ 1 :=
      fun x y hx hy => le_trans (vK.map_sub x y) (max_le hx hy)
    have hmul_le_one : ∀ x y : K45, vK x ≤ 1 → vK y ≤ 1 → vK (x * y) ≤ 1 := fun x y hx hy => by
      rw [map_mul]; exact le_trans (mul_le_mul' hx hy) (by simp)
    have hpow_le_one : ∀ (x : K45) (k : ℕ), vK x ≤ 1 → vK (x ^ k) ≤ 1 := fun x k hx => by
      rw [map_pow]; exact le_trans (pow_le_pow_left₀ zero_le hx k) (by simp)
    rcases hred with ⟨ha_monic, _, hb_deg_lt, ha_dvd⟩
    let s₁ : ℚ := -a.coeff 1
    let s₂ : ℚ := a.coeff 0
    let b₁ : ℚ := b.coeff 1
    let b₀ : ℚ := b.coeff 0
    set V : WithZero (Multiplicative ℤ) := vP s₁
    have hV_gt1 : 1 < V := hs1_gt
    have hV_pos : 0 < V := lt_trans zero_lt_one hV_gt1
    have hs2_leV : vP s₂ ≤ V := hs2_le
    have ha_eq : a = Polynomial.X ^ 2 - Polynomial.C s₁ * Polynomial.X + Polynomial.C s₂ := by
      ext k
      match k with
      | 0 => simp [s₂]
      | 1 => simp [s₁]
      | 2 =>
        have hlc : a.coeff 2 = 1 := by rw [← hdeg2]; exact ha_monic
        simp [hlc]
      | k + 3 =>
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < k + 3)]
    have hb_eq : b = Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀ := by
      have ha_deg : a.degree = 2 := by
        rw [Polynomial.degree_eq_natDegree ha_monic.ne_zero, hdeg2]; rfl
      rw [ha_deg] at hb_deg_lt
      ext k
      match k with
      | 0 => simp [b₀]
      | 1 => simp [b₁]
      | k + 2 =>
        have hk : b.degree < (k + 2 : ℕ) := lt_of_lt_of_le hb_deg_lt (by norm_cast; omega)
        simp [Polynomial.coeff_eq_zero_of_degree_lt hk]
    let q₂ : ℚ := 5 * s₁
    let q₁ : ℚ := 5 * s₁ ^ 2 - 5 * s₂ - 25
    let q₀ : ℚ := -b₁ ^ 2 + 5 * s₁ ^ 3 - 10 * s₁ * s₂ - 25 * s₁
    let q : Polynomial ℚ := 5 * Polynomial.X ^ 3 + Polynomial.C q₂ * Polynomial.X ^ 2 +
      Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀
    let rem₁ : ℚ := 20 + s₁ * q₀ - s₂ * q₁ - 2 * b₁ * b₀
    let rem₀ : ℚ := 25 - s₂ * q₀ - b₀ ^ 2
    have hdiv_id : curvePoly45 ℚ - b ^ 2 = a * q + (Polynomial.C rem₁ * Polynomial.X +
        Polynomial.C rem₀) := by
      rw [ha_eq, hb_eq]
      simp only [curvePoly45, polyF45, q, q₂, q₁, q₀, rem₁, rem₀, map_add, map_sub, map_mul,
        map_neg, map_pow, map_ofNat]
      ring
    have hrem_zero : Polynomial.C rem₁ * Polynomial.X + Polynomial.C rem₀ = 0 := by
      have hdvd_rem : a ∣ Polynomial.C rem₁ * Polynomial.X + Polynomial.C rem₀ := by
        have h1 : Polynomial.C rem₁ * Polynomial.X + Polynomial.C rem₀ =
            (curvePoly45 ℚ - b ^ 2) - a * q := by rw [hdiv_id]; ring
        rw [h1]
        exact dvd_sub ha_dvd (dvd_mul_right a q)
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hdvd_rem hne
      have hrem_deg : (Polynomial.C rem₁ * Polynomial.X + Polynomial.C rem₀).natDegree ≤ 1 := by
        compute_degree!
      omega
    have hrem1 : 2 * b₁ * b₀ = 20 + s₁ * q₀ - s₂ * q₁ := by
      have h1 : rem₁ = 0 := by have := congrArg (fun P => P.coeff 1) hrem_zero; simpa using this
      dsimp only [rem₁] at h1; linarith only [h1]
    have hrem0 : b₀ ^ 2 = 25 - s₂ * q₀ := by
      have h0 : rem₀ = 0 := by have := congrArg (fun P => P.coeff 0) hrem_zero; simpa using this
      dsimp only [rem₀] at h0; linarith only [h0]
    have hdiv_exact : curvePoly45 ℚ - b ^ 2 = a * q := by
      rw [hdiv_id, hrem_zero, add_zero]
    have hvq2 : vP q₂ = V := by
      dsimp only [q₂]; rw [map_mul, hvp5, one_mul]
    have hvq1 : vP q₁ = V ^ 2 := by
      have hrew : q₁ = 5 * s₁ ^ 2 + (-5 * s₂ - 25) := by dsimp only [q₁]; ring
      have hlt : vP (-5 * s₂ - 25) < vP (5 * s₁ ^ 2) := by
        rw [map_mul, hvp5, one_mul, map_pow]
        refine lt_of_le_of_lt (vP.map_sub _ _) (max_lt ?_ ?_)
        · rw [map_mul, Valuation.map_neg, hvp5, one_mul]
          calc vP s₂ ≤ V ^ 1 := by simpa using hs2_leV
            _ < V ^ 2 := pow_lt_pow_right₀ hV_gt1 (by norm_num)
        · exact lt_of_le_of_lt (hvp_int 25) (by simpa using pow_lt_pow_right₀ hV_gt1 (by norm_num :
            0 < 2))
      rw [hrew, Valuation.map_add_eq_of_lt_left vP hlt, map_mul, hvp5, one_mul, map_pow]
    have hvb1q0 : vP (b₁ ^ 2 + q₀) = V ^ 3 := by
      have hrew : b₁ ^ 2 + q₀ = 5 * s₁ ^ 3 + (-10 * s₁ * s₂ - 25 * s₁) := by dsimp only [q₀]; ring
      have hlt : vP (-10 * s₁ * s₂ - 25 * s₁) < vP (5 * s₁ ^ 3) := by
        rw [map_mul, hvp5, one_mul, map_pow]
        refine lt_of_le_of_lt (vP.map_sub _ _) (max_lt ?_ ?_)
        · rw [map_mul, map_mul]
          calc vP (-10 : ℚ) * V * vP s₂ ≤ 1 * V * V :=
                mul_le_mul' (mul_le_mul_left (hvp_int (-10)) V) hs2_leV
            _ = V ^ 2 := by rw [one_mul, ← sq]
            _ < V ^ 3 := pow_lt_pow_right₀ hV_gt1 (by norm_num)
        · rw [map_mul]
          calc vP (25 : ℚ) * V ≤ 1 * V := mul_le_mul_left (hvp_int 25) V
            _ = V ^ 1 := by simp
            _ < V ^ 3 := pow_lt_pow_right₀ hV_gt1 (by norm_num)
      rw [hrew, Valuation.map_add_eq_of_lt_left vP hlt, map_mul, hvp5, one_mul, map_pow]
    have hvb1_sq : vP b₁ ^ 2 = V ^ 3 := by
      rcases lt_trichotomy (vP b₁ ^ 2) (V ^ 3) with hlt | heq | hgt
      · exfalso
        have hvq0 : vP q₀ = V ^ 3 := by
          have hrew : q₀ = (b₁ ^ 2 + q₀) - b₁ ^ 2 := by ring
          rw [hrew, Valuation.map_sub_eq_of_lt_left vP (by rw [map_pow, hvb1q0]; exact hlt), hvb1q0]
        have hdom : vP (20 - s₂ * q₁) < vP (s₁ * q₀) := by
          rw [map_mul, hvq0]; change vP (20 - s₂ * q₁) < V * V ^ 3
          rw [← pow_succ' V 3]
          refine lt_of_le_of_lt (vP.map_sub _ _) (max_lt ?_ ?_)
          · exact lt_of_le_of_lt (hvp_int 20) (by simpa using pow_lt_pow_right₀ hV_gt1 (by norm_num
              : 0 < 4))
          · rw [map_mul, hvq1]
            calc vP s₂ * V ^ 2 ≤ V * V ^ 2 := mul_le_mul_left hs2_leV _
              _ = V ^ 3 := (pow_succ' V 2).symm
              _ < V ^ 4 := pow_lt_pow_right₀ hV_gt1 (by norm_num)
        have hb1b0 : vP b₁ * vP b₀ = V ^ 4 := by
          have hrew : 2 * b₁ * b₀ = s₁ * q₀ + (20 - s₂ * q₁) := by linarith only [hrem1]
          have h := congrArg vP hrew
          rw [map_mul, map_mul, hvp2, one_mul, Valuation.map_add_eq_of_lt_left vP hdom,
            map_mul, hvq0] at h
          change vP b₁ * vP b₀ = V * V ^ 3 at h
          rwa [← pow_succ' V 3] at h
        have hb0_le : vP b₀ ^ 2 ≤ V ^ 4 := by
          rw [← map_pow, hrem0]
          refine le_trans (vP.map_sub _ _) (max_le ?_ ?_)
          · exact le_trans (hvp_int 25) (by simpa using pow_le_pow_right₀ (le_of_lt hV_gt1) (by
              norm_num : 0 ≤ 4))
          · rw [map_mul, hvq0]
            calc vP s₂ * V ^ 3 ≤ V * V ^ 3 := mul_le_mul_left hs2_leV _
              _ = V ^ 4 := (pow_succ' V 3).symm
        have hV8 : V ^ 8 = vP b₁ ^ 2 * vP b₀ ^ 2 := by
          calc V ^ 8 = (V ^ 4) ^ 2 := by rw [← pow_mul]
            _ = (vP b₁ * vP b₀) ^ 2 := by rw [hb1b0]
            _ = vP b₁ ^ 2 * vP b₀ ^ 2 := mul_pow _ _ 2
        have hcontra : V ^ 8 < V ^ 8 :=
          calc V ^ 8 = vP b₁ ^ 2 * vP b₀ ^ 2 := hV8
            _ ≤ vP b₁ ^ 2 * V ^ 4 := mul_le_mul_right hb0_le _
            _ < V ^ 3 * V ^ 4 := mul_lt_mul_of_pos_right hlt (pow_pos hV_pos 4)
            _ = V ^ 7 := (pow_add V 3 4).symm
            _ < V ^ 8 := pow_lt_pow_right₀ hV_gt1 (by norm_num)
        exact lt_irrefl _ hcontra
      · exact heq
      · exfalso
        have hvq0 : vP q₀ = vP b₁ ^ 2 := by
          have hrew : q₀ = (b₁ ^ 2 + q₀) - b₁ ^ 2 := by ring
          rw [hrew, Valuation.map_sub_eq_of_lt_right vP (by rw [map_pow, hvb1q0]; exact hgt),
              map_pow]
        have hvb1_gt1 : 1 < vP b₁ ^ 2 :=
          lt_trans (by simpa using pow_lt_pow_right₀ hV_gt1 (by norm_num : 0 < 3)) hgt
        have hb0_le : vP b₀ ^ 2 ≤ V * vP b₁ ^ 2 := by
          rw [← map_pow, hrem0]
          refine le_trans (vP.map_sub _ _) (max_le ?_ ?_)
          · exact le_trans (hvp_int 25) (le_trans (le_of_lt hvb1_gt1)
              (by simpa using mul_le_mul_left (le_of_lt hV_gt1) (vP b₁ ^ 2)))
          · rw [map_mul, hvq0]; exact mul_le_mul_left hs2_leV _
        have hb1_4_pos : 0 < vP b₁ ^ 4 := by
          have hpos2 : 0 < vP b₁ ^ 2 := lt_trans zero_lt_one hvb1_gt1
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
          exact pow_pos hpos2 2
        have ht1_sq : vP (2 * b₁ * b₀) ^ 2 < vP (s₁ * q₀) ^ 2 := by
          rw [map_mul, map_mul, hvp2, one_mul, map_mul, hvq0]
          change (vP b₁ * vP b₀) ^ 2 < (V * vP b₁ ^ 2) ^ 2
          calc (vP b₁ * vP b₀) ^ 2 = vP b₁ ^ 2 * vP b₀ ^ 2 := mul_pow _ _ 2
            _ ≤ vP b₁ ^ 2 * (V * vP b₁ ^ 2) := mul_le_mul_right hb0_le _
            _ = V * vP b₁ ^ 4 := by rw [mul_left_comm, ← pow_add]
            _ < V ^ 2 * vP b₁ ^ 4 :=
                mul_lt_mul_of_pos_right (by simpa using pow_lt_pow_right₀ hV_gt1 (by norm_num : 1 <
                  2)) hb1_4_pos
            _ = (V * vP b₁ ^ 2) ^ 2 := by rw [mul_pow, ← pow_mul]
        have ht1 : vP (2 * b₁ * b₀) < vP (s₁ * q₀) := by
          by_contra hge; push Not at hge
          exact not_lt_of_ge (pow_le_pow_left₀ zero_le hge 2) ht1_sq
        have ht2 : vP (s₂ * q₁) < vP (s₁ * q₀) := by
          rw [map_mul, hvq1, map_mul, hvq0]
          change vP s₂ * V ^ 2 < V * vP b₁ ^ 2
          calc vP s₂ * V ^ 2 ≤ V * V ^ 2 := mul_le_mul_left hs2_leV _
            _ = V ^ 3 := (pow_succ' V 2).symm
            _ < V ^ 4 := pow_lt_pow_right₀ hV_gt1 (by norm_num)
            _ = V * V ^ 3 := pow_succ' V 3
            _ < V * vP b₁ ^ 2 := mul_lt_mul_of_pos_left hgt hV_pos
        have ht3 : vP (20 : ℚ) < vP (s₁ * q₀) := by
          rw [map_mul, hvq0]; change vP 20 < V * vP b₁ ^ 2
          exact lt_of_le_of_lt (hvp_int 20)
            (lt_of_lt_of_le hvb1_gt1 (by simpa using mul_le_mul_left (le_of_lt hV_gt1) (vP b₁ ^ 2)))
        have hsq0_eq : s₁ * q₀ = 2 * b₁ * b₀ + s₂ * q₁ - 20 := by linarith only [hrem1]
        have hcontra : vP (s₁ * q₀) < vP (s₁ * q₀) := by
          conv_lhs => rw [hsq0_eq]
          exact lt_of_le_of_lt (vP.map_sub _ _)
            (max_lt (lt_of_le_of_lt (vP.map_add _ _) (max_lt ht1 ht2)) ht3)
        exact lt_irrefl _ hcontra
    have hV_ne : V ≠ 0 := ne_of_gt hV_pos
    have hvb1_ne : vP b₁ ≠ 0 := by
      intro h0; rw [h0, zero_pow (by norm_num)] at hvb1_sq
      exact pow_ne_zero 3 hV_ne hvb1_sq.symm
    set m₀ : ℤ := V.log
    set n₀ : ℤ := (vP b₁).log
    have hV_exp : V = WithZero.exp m₀ := (WithZero.exp_log hV_ne).symm
    have hvb1_exp : vP b₁ = WithZero.exp n₀ := (WithZero.exp_log hvb1_ne).symm
    have hm0_pos : 0 < m₀ := by
      rw [hV_exp, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hV_gt1; exact hV_gt1
    have h2n3m : 2 * n₀ = 3 * m₀ := by
      rw [hvb1_exp, hV_exp, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul] at hvb1_sq
      have := WithZero.exp_injective hvb1_sq
      simpa [nsmul_eq_mul] using this
    set t : ℕ := (n₀ - m₀).toNat
    have ht_pos : 1 ≤ t := by omega
    have hm0_eq : m₀ = (2 * t : ℕ) := by omega
    have hV_2t : V = WithZero.exp ((2 * t : ℕ) : ℤ) := by rw [hV_exp, hm0_eq]
    have hvq0_le : vP q₀ ≤ V ^ 2 := by
      by_contra hgt; push Not at hgt
      have hvq0_pos : 0 < vP q₀ := lt_trans (pow_pos hV_pos 2) hgt
      have hV3_lt : V ^ 3 < V * vP q₀ := by
        rw [pow_succ' V 2]
        exact mul_lt_mul_of_pos_left hgt hV_pos
      have hdom : vP (20 - s₂ * q₁) < vP (s₁ * q₀) := by
        rw [map_mul]; change vP (20 - s₂ * q₁) < V * vP q₀
        refine lt_of_le_of_lt (vP.map_sub _ _) (max_lt ?_ ?_)
        · exact lt_of_le_of_lt (hvp_int 20)
            (lt_trans (by simpa using pow_lt_pow_right₀ hV_gt1 (by norm_num : 0 < 3)) hV3_lt)
        · rw [map_mul, hvq1]
          exact lt_of_le_of_lt
            (by calc vP s₂ * V ^ 2 ≤ V * V ^ 2 := mul_le_mul_left hs2_leV _
                  _ = V ^ 3 := (pow_succ' V 2).symm) hV3_lt
      have hb1b0 : vP b₁ * vP b₀ = V * vP q₀ := by
        have hrew : 2 * b₁ * b₀ = s₁ * q₀ + (20 - s₂ * q₁) := by linarith only [hrem1]
        have h := congrArg vP hrew
        rw [map_mul, map_mul, hvp2, one_mul, Valuation.map_add_eq_of_lt_left vP hdom, map_mul] at h
        exact h
      have hb0_le : vP b₀ ^ 2 ≤ V * vP q₀ := by
        rw [← map_pow, hrem0]
        refine le_trans (vP.map_sub _ _) (max_le ?_ ?_)
        · exact le_trans (hvp_int 25)
            (le_of_lt (lt_trans (by simpa using pow_lt_pow_right₀ hV_gt1 (by norm_num : 0 <
              3)) hV3_lt))
        · rw [map_mul]; exact mul_le_mul_left hs2_leV _
      have hsq_eq : V ^ 2 * vP q₀ ^ 2 = V ^ 3 * vP b₀ ^ 2 := by
        calc V ^ 2 * vP q₀ ^ 2 = (V * vP q₀) ^ 2 := (mul_pow V (vP q₀) 2).symm
          _ = (vP b₁ * vP b₀) ^ 2 := by rw [hb1b0]
          _ = vP b₁ ^ 2 * vP b₀ ^ 2 := mul_pow _ _ 2
          _ = V ^ 3 * vP b₀ ^ 2 := by rw [hvb1_sq]
      have hle_mul : (V ^ 2 * vP q₀) * vP q₀ ≤ (V ^ 2 * vP q₀) * V ^ 2 := by
        calc (V ^ 2 * vP q₀) * vP q₀ = V ^ 2 * vP q₀ ^ 2 := by rw [mul_assoc, ← sq]
          _ = V ^ 3 * vP b₀ ^ 2 := hsq_eq
          _ ≤ V ^ 3 * (V * vP q₀) := mul_le_mul_right hb0_le _
          _ = (V ^ 2 * vP q₀) * V ^ 2 := by
              rw [← mul_assoc, ← pow_succ V 3, show (3 + 1 : ℕ) =
                  2 + 2 by rfl, pow_add, mul_right_comm]
      have hpos_fac : 0 < V ^ 2 * vP q₀ := mul_pos (pow_pos hV_pos 2) hvq0_pos
      exact not_lt_of_ge (le_of_mul_le_mul_left hle_mul hpos_fac) hgt
    let P : ℚ := (p : ℚ) ^ (2 * t)
    have hP_ne : P ≠ 0 := pow_ne_zero (2 * t) (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hvP_P : vP P = WithZero.exp (-((2 * t : ℕ) : ℤ)) := by
      dsimp only [P]
      rw [map_pow, hvp_p, ← WithZero.exp_nsmul]
      congr 1; simp
    let c₁ : ℚ := P * s₁
    let c₂ : ℚ := P * s₂
    have hvc1 : vP c₁ = 1 := by
      dsimp only [c₁]
      rw [map_mul, hvP_P]; change WithZero.exp (-((2 * t : ℕ) : ℤ)) * V = 1
      rw [hV_2t, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
    have hc1_ne : c₁ ≠ 0 := by
      intro h0; rw [h0, map_zero] at hvc1; exact zero_ne_one hvc1
    have hvc2 : vP c₂ ≤ 1 := by
      dsimp only [c₂]
      rw [map_mul, hvP_P]
      calc WithZero.exp (-((2 * t : ℕ) : ℤ)) * vP s₂
          ≤ WithZero.exp (-((2 * t : ℕ) : ℤ)) * V := mul_le_mul_right hs2_leV _
        _ = 1 := by rw [hV_2t, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
    let A : ℚ → ℚ := fun x => P * x ^ 2 - c₁ * x + c₂
    let A' : ℚ → ℚ := fun x => 2 * P * x - c₁
    have hA'_one : ∀ x : ℚ, vP x ≤ 1 → vP (A' x) = 1 := by
      intro x hx
      have hlt : vP (2 * P * x) < vP c₁ := by
        rw [hvc1, map_mul, map_mul, hvp2, one_mul, hvP_P]
        calc WithZero.exp (-((2 * t : ℕ) : ℤ)) * vP x
            ≤ WithZero.exp (-((2 * t : ℕ) : ℤ)) * 1 := mul_le_mul_right hx _
          _ = WithZero.exp (-((2 * t : ℕ) : ℤ)) := mul_one _
          _ < WithZero.exp 0 := WithZero.exp_lt_exp.mpr (by omega)
          _ = 1 := WithZero.exp_zero
      dsimp only [A']
      rw [Valuation.map_sub_eq_of_lt_right vP hlt, hvc1]
    have hNewton : ∀ n : ℕ, ∃ r : ℚ,
        vP r ≤ 1 ∧
        vP (A' r) = 1 ∧
        vP (A r) ≤ WithZero.exp (-((2 ^ (n + 1) : ℕ) : ℤ)) := by
      intro n
      induction n with
      | zero =>
        have hr0 : vP (c₂ / c₁) ≤ 1 := by
          rw [map_div₀, hvc1, div_one]; exact hvc2
        refine ⟨c₂ / c₁, hr0, hA'_one _ hr0, ?_⟩
        have hAr0 : A (c₂ / c₁) = P * (c₂ / c₁) ^ 2 := by
          dsimp only [A]
          field_simp [hc1_ne]
          ring
        rw [hAr0, map_mul, hvP_P, map_pow]
        calc WithZero.exp (-((2 * t : ℕ) : ℤ)) * vP (c₂ / c₁) ^ 2
            ≤ WithZero.exp (-((2 * t : ℕ) : ℤ)) * 1 ^ 2 :=
              mul_le_mul_right (pow_le_pow_left₀ zero_le hr0 2) _
          _ = WithZero.exp (-((2 * t : ℕ) : ℤ)) := by rw [one_pow, mul_one]
          _ ≤ WithZero.exp (-((2 ^ (0 + 1) : ℕ) : ℤ)) :=
            WithZero.exp_le_exp.mpr (by norm_num; omega)
      | succ n ih =>
        rcases ih with ⟨rn, hrn, hA'n, hAn⟩
        have hA'n_ne : A' rn ≠ 0 := by
          intro h0; rw [h0, map_zero] at hA'n; exact zero_ne_one hA'n
        let wn : ℚ := A rn / A' rn
        have hvn : vP wn ≤ WithZero.exp (-((2 ^ (n + 1) : ℕ) : ℤ)) := by
          dsimp only [wn]; rw [map_div₀, hA'n, div_one]; exact hAn
        have hvn_le1 : vP wn ≤ 1 :=
          le_trans hvn (by rw [← WithZero.exp_zero,
            WithZero.exp_le_exp]; exact neg_nonpos.mpr (Nat.cast_nonneg _))
        have hr_succ : vP (rn - wn) ≤ 1 :=
          le_trans (vP.map_sub _ _) (max_le hrn hvn_le1)
        refine ⟨rn - wn, hr_succ, hA'_one _ hr_succ, ?_⟩
        have hA_step : A (rn - wn) = P * wn ^ 2 := by
          dsimp only [A]
          have hwn_mul : A' rn * wn = A rn := mul_div_cancel₀ _ hA'n_ne
          dsimp only [A, A'] at hwn_mul
          linear_combination -hwn_mul
        rw [hA_step, map_mul, hvP_P, map_pow]
        calc WithZero.exp (-((2 * t : ℕ) : ℤ)) * vP wn ^ 2
            ≤ WithZero.exp (-((2 * t : ℕ) : ℤ)) *
                (WithZero.exp (-((2 ^ (n + 1) : ℕ) : ℤ))) ^ 2 :=
              mul_le_mul_right (pow_le_pow_left₀ zero_le hvn 2) _
          _ = WithZero.exp (-((2 * t : ℕ) : ℤ) + -(2 * ((2 ^ (n + 1) : ℕ) : ℤ))) := by
              rw [← WithZero.exp_nsmul, ← WithZero.exp_add]
              congr 1; simp only [nsmul_eq_mul, Nat.cast_ofNat, mul_neg]
          _ ≤ WithZero.exp (-((2 ^ (n + 1 + 1) : ℕ) : ℤ)) := by
              rw [WithZero.exp_le_exp]
              have : (2 ^ (n + 1 + 1) : ℕ) = 2 * 2 ^ (n + 1) := by ring
              rw [this]; push_cast; omega
    have ha_theta_ne : Polynomial.aeval theta45 a ≠ 0 := by
      intro h0
      have hmk0 : AdjoinRoot.mk (polyF45 ℚ) a = 0 := by rwa [← AdjoinRoot.aeval_eq]
      have hdvd : polyF45 ℚ ∣ a := (AdjoinRoot.mk_eq_zero).mp hmk0
      have hle := Polynomial.natDegree_le_of_dvd hdvd ha_monic.ne_zero
      have hfdeg : (polyF45 ℚ).natDegree = 5 := by
        simp only [polyF45]; compute_degree!
      omega
    have hvKa_ne : vK (Polynomial.aeval theta45 a) ≠ 0 := by
      intro h0; exact ha_theta_ne ((Valuation.zero_iff vK).mp h0)
    set d : ℤ := -((vK (Polynomial.aeval theta45 a)).log)
    have hvKa_exp : vK (Polynomial.aeval theta45 a) = WithZero.exp (-d) := by
      simp only [d, neg_neg]; exact (WithZero.exp_log hvKa_ne).symm
    let n : ℕ := d.toNat + 8 * t
    rcases hNewton n with ⟨r, hr_le1, _, hAr_le⟩
    have h2pow_gt : (d.toNat : ℤ) + 8 * (t : ℤ) + 1 < ((2 ^ (n + 1) : ℕ) : ℤ) := by
      have hlt : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
      have hlt' : d.toNat + 8 * t + 1 < 2 ^ (n + 1) := hlt
      exact_mod_cast hlt'
    have hd_le_toNat : d ≤ (d.toNat : ℤ) := Int.self_le_toNat d
    have hgap : d < (e : ℤ) * (((2 ^ (n + 1) : ℕ) : ℤ) - 8 * (t : ℤ)) := by
      have h1 : d + 1 ≤ ((2 ^ (n + 1) : ℕ) : ℤ) - 8 * (t : ℤ) := by
        linarith only [h2pow_gt, hd_le_toNat]
      have h2 : (1 : ℤ) ≤ ((2 ^ (n + 1) : ℕ) : ℤ) - 8 * (t : ℤ) := by omega
      have heZ : (1 : ℤ) ≤ (e : ℤ) := by exact_mod_cast he
      nlinarith only [h1, h2, heZ]
    have ha_eval_r : a.eval r = P⁻¹ * A r := by
      rw [ha_eq]
      simp only [A, c₁, c₂, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      field_simp [hP_ne]
    have hvP_ar : vP (a.eval r) ≤ WithZero.exp (((2 * t : ℕ) : ℤ) - ((2 ^ (n + 1) : ℕ) : ℤ)) := by
      rw [ha_eval_r, map_mul, map_inv₀, hvP_P]
      have hinv : (WithZero.exp (-((2 * t : ℕ) : ℤ)))⁻¹ = WithZero.exp ((2 * t : ℕ) : ℤ) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
      rw [hinv]
      calc WithZero.exp ((2 * t : ℕ) : ℤ) * vP (A r)
          ≤ WithZero.exp ((2 * t : ℕ) : ℤ) * WithZero.exp (-((2 ^ (n + 1) : ℕ) : ℤ)) :=
            mul_le_mul_right hAr_le _
        _ = WithZero.exp (((2 * t : ℕ) : ℤ) - ((2 ^ (n + 1) : ℕ) : ℤ)) := by
            rw [← WithZero.exp_add]; rfl
    have hvK_ar_le : vK ((a.eval r : ℚ) : K45) ≤
        WithZero.exp ((e : ℤ) * (((2 * t : ℕ) : ℤ) - ((2 ^ (n + 1) : ℕ) : ℤ))) := by
      change v.valuation K45 ((a.eval r : ℚ) : K45) ≤ _
      rw [hpow (a.eval r)]
      calc (vP (a.eval r)) ^ e
          ≤ (WithZero.exp (((2 * t : ℕ) : ℤ) - ((2 ^ (n + 1) : ℕ) : ℤ))) ^ e :=
            pow_le_pow_left₀ zero_le hvP_ar e
        _ = WithZero.exp ((e : ℤ) * (((2 * t : ℕ) : ℤ) - ((2 ^ (n + 1) : ℕ) : ℤ))) := by
            rw [← WithZero.exp_nsmul]; rfl
    have hvK_ar_lt : vK ((a.eval r : ℚ) : K45) < vK (Polynomial.aeval theta45 a) := by
      rw [hvKa_exp]
      refine lt_of_le_of_lt hvK_ar_le (WithZero.exp_lt_exp.mpr ?_)
      have htZ : (1 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht_pos
      have heZ : (1 : ℤ) ≤ (e : ℤ) := by exact_mod_cast he
      have hgap' : d < (e : ℤ) * ((2 : ℤ) ^ (n + 1) - 8 * (t : ℤ)) := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hgap
      push_cast
      nlinarith only [hgap', htZ, heZ]
    have haeval : Polynomial.aeval theta45 a =
        theta45 ^ 2 - (s₁ : K45) * theta45 + (s₂ : K45) := by
      rw [ha_eq]
      simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
          eq_ratCast]
    have har_Q : a.eval r = r ^ 2 - s₁ * r + s₂ := by
      rw [ha_eq]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]
    have hsub_fac : Polynomial.aeval theta45 a - ((a.eval r : ℚ) : K45) =
        (theta45 - (r : K45)) * (theta45 + (r : K45) - (s₁ : K45)) := by
      rw [haeval, har_Q]; push_cast; ring
    have hvK_r : vK (r : K45) ≤ 1 := by
      change v.valuation K45 (r : K45) ≤ 1
      rw [hpow r]
      calc (vP r) ^ e ≤ 1 ^ e := pow_le_pow_left₀ zero_le hr_le1 e
        _ = 1 := one_pow e
    have hvK_s1 : vK (s₁ : K45) = WithZero.exp ((2 * t * e : ℕ) : ℤ) := by
      change v.valuation K45 (s₁ : K45) = _
      rw [hpow s₁]; change V ^ e = _
      rw [hV_2t, ← WithZero.exp_nsmul]
      congr 1; simp only [nsmul_eq_mul]; push_cast; ring
    have hvK_fac2 : vK (theta45 + (r : K45) - (s₁ : K45)) = WithZero.exp ((2 * t * e : ℕ) : ℤ) := by
      have hlt : vK (theta45 + (r : K45)) < vK (s₁ : K45) := by
        rw [hvK_s1]
        refine lt_of_le_of_lt (hadd_le_one _ _ hvK_theta hvK_r) ?_
        rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
        have : 0 < 2 * t * e := by positivity
        omega
      rw [Valuation.map_sub_eq_of_lt_right vK hlt, hvK_s1]
    have hvKa_factor : vK (Polynomial.aeval theta45 a) =
        WithZero.exp ((2 * t * e : ℕ) : ℤ) * vK (theta45 - (r : K45)) := by
      rw [← Valuation.map_sub_eq_of_lt_left vK hvK_ar_lt, hsub_fac, map_mul, hvK_fac2, mul_comm]
    change IsSquare (vK (Polynomial.aeval theta45 a))
    have hdiff_le1 : vK (theta45 - (r : K45)) ≤ 1 := hsub_le_one _ _ hvK_theta hvK_r
    rcases eq_or_lt_of_le hdiff_le1 with h1 | hlt1
    · rw [hvKa_factor, h1, mul_one]
      refine ⟨WithZero.exp ((t * e : ℕ) : ℤ), ?_⟩
      rw [← WithZero.exp_add]
      congr 1; push_cast; ring
    · have hdiff_neg : vK ((r : K45) - theta45) = vK (theta45 - (r : K45)) := by
        rw [← neg_sub theta45 (r : K45), Valuation.map_neg]
      let G : K45 := (r : K45) ^ 3 + 2 * (r : K45) ^ 2 * theta45 + 3 * (r : K45) * theta45 ^ 2 +
        4 * theta45 ^ 3 - 5 * (r : K45) - 10 * theta45
      have htaylor : (r : K45) ^ 5 - 5 * (r : K45) ^ 3 + 4 * (r : K45) + 5 =
          ((r : K45) - theta45) *
            ((5 * theta45 ^ 4 - 15 * theta45 ^ 2 + 4) + ((r : K45) - theta45) * G) := by
        dsimp only [G]; linear_combination hf_root
      have hG_le : vK G ≤ 1 := by
        dsimp only [G]
        refine hsub_le_one _ _ (hsub_le_one _ _ (hadd_le_one _ _ (hadd_le_one _ _ (hadd_le_one _ _
            ?_ ?_) ?_) ?_) ?_) ?_
        · exact hpow_le_one _ 3 hvK_r
        · exact hmul_le_one _ _ (hmul_le_one _ _ (hvK_int 2) (hpow_le_one _ 2 hvK_r)) hvK_theta
        · exact hmul_le_one _ _ (hmul_le_one _ _ (hvK_int 3) hvK_r) (hpow_le_one _ 2 hvK_theta)
        · exact hmul_le_one _ _ (hvK_int 4) (hpow_le_one _ 3 hvK_theta)
        · exact hmul_le_one _ _ (hvK_int 5) hvK_r
        · exact hmul_le_one _ _ (hvK_int 10) hvK_theta
      have hterm_lt : vK (((r : K45) - theta45) * G) < vK (5 * theta45 ^ 4 - 15 * theta45 ^ 2 +
          4) := by
        rw [map_mul, hdiff_neg, show vK (5 * theta45 ^ 4 - 15 * theta45 ^ 2 + 4) = 1 from hf']
        calc vK (theta45 - (r : K45)) * vK G ≤ vK (theta45 - (r : K45)) * 1 :=
            mul_le_mul_right hG_le _
          _ = vK (theta45 - (r : K45)) := mul_one _
          _ < 1 := hlt1
      have h5fr : vK (5 * ((r : K45) ^ 5 - 5 * (r : K45) ^ 3 + 4 * (r : K45) + 5)) =
          vK (theta45 - (r : K45)) := by
        rw [map_mul, hvK5, one_mul, htaylor, map_mul, hdiff_neg,
          Valuation.map_add_eq_of_lt_left vK hterm_lt, show vK (5 * theta45 ^ 4 -
            15 * theta45 ^ 2 + 4) = 1 from hf',
          mul_one]
      have hdiff_exp : vK (theta45 - (r : K45)) = WithZero.exp (-d - ((2 * t * e : ℕ) : ℤ)) := by
        have h1 : WithZero.exp ((2 * t * e : ℕ) : ℤ) * vK (theta45 - (r : K45)) =
            WithZero.exp (-d) := by
          rw [← hvKa_factor, hvKa_exp]
        have h2 : WithZero.exp (-((2 * t * e : ℕ) : ℤ)) *
            (WithZero.exp ((2 * t * e : ℕ) : ℤ) * vK (theta45 - (r : K45))) =
            WithZero.exp (-((2 * t * e : ℕ) : ℤ)) * WithZero.exp (-d) :=
          congrArg (WithZero.exp (-((2 * t * e : ℕ) : ℤ)) * ·) h1
        rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul,
          ← WithZero.exp_add] at h2
        rw [h2]; congr 1; ring
      have hvP_qr : vP (q.eval r) ≤ V ^ 2 := by
        have hqev : q.eval r = 5 * r ^ 3 + q₂ * r ^ 2 + q₁ * r + q₀ := by
          simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat]
        rw [hqev]
        have hle_V2 : ∀ x y : ℚ, vP x ≤ V ^ 2 → vP y ≤ V ^ 2 → vP (x + y) ≤ V ^ 2 :=
          fun x y hx hy => le_trans (vP.map_add x y) (max_le hx hy)
        refine hle_V2 _ _ (hle_V2 _ _ (hle_V2 _ _ ?_ ?_) ?_) hvq0_le
        · rw [map_mul, hvp5, one_mul, map_pow]
          calc vP r ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ zero_le hr_le1 3
            _ = 1 := one_pow 3
            _ = V ^ 0 := (pow_zero V).symm
            _ ≤ V ^ 2 := pow_le_pow_right₀ (le_of_lt hV_gt1) (by norm_num)
        · rw [map_mul, hvq2, map_pow]
          calc V * vP r ^ 2 ≤ V * 1 ^ 2 := mul_le_mul_right (pow_le_pow_left₀ zero_le hr_le1 2) _
            _ = V ^ 1 := by rw [one_pow, mul_one, pow_one]
            _ ≤ V ^ 2 := pow_le_pow_right₀ (le_of_lt hV_gt1) (by norm_num)
        · rw [map_mul, hvq1]
          calc V ^ 2 * vP r ≤ V ^ 2 * 1 := mul_le_mul_right hr_le1 _
            _ = V ^ 2 := mul_one _
      have hvK_qr : vK ((q.eval r : ℚ) : K45) ≤ WithZero.exp ((4 * t * e : ℕ) : ℤ) := by
        change v.valuation K45 ((q.eval r : ℚ) : K45) ≤ _
        rw [hpow (q.eval r)]
        calc (vP (q.eval r)) ^ e ≤ (V ^ 2) ^ e := pow_le_pow_left₀ zero_le hvP_qr e
          _ = WithZero.exp ((4 * t * e : ℕ) : ℤ) := by
            rw [hV_2t, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul]
            congr 1; simp only [nsmul_eq_mul]; push_cast; ring
      have hvK_arqr_lt : vK (((a.eval r : ℚ) : K45) * ((q.eval r : ℚ) : K45)) <
          vK (5 * ((r : K45) ^ 5 - 5 * (r : K45) ^ 3 + 4 * (r : K45) + 5)) := by
        rw [map_mul, h5fr, hdiff_exp]
        calc vK ((a.eval r : ℚ) : K45) * vK ((q.eval r : ℚ) : K45)
            ≤ WithZero.exp ((e : ℤ) * (((2 * t : ℕ) : ℤ) - ((2 ^ (n + 1) : ℕ) : ℤ))) *
                WithZero.exp ((4 * t * e : ℕ) : ℤ) := mul_le_mul' hvK_ar_le hvK_qr
          _ = WithZero.exp ((e : ℤ) * (((2 * t : ℕ) : ℤ) - ((2 ^ (n + 1) : ℕ) : ℤ)) +
                ((4 * t * e : ℕ) : ℤ)) := (WithZero.exp_add _ _).symm
          _ < WithZero.exp (-d - ((2 * t * e : ℕ) : ℤ)) := by
              rw [WithZero.exp_lt_exp]
              have hgap' : d < (e : ℤ) * ((2 : ℤ) ^ (n + 1) - 8 * (t : ℤ)) := by
                simpa only [Nat.cast_pow, Nat.cast_ofNat] using hgap
              push_cast
              linarith only [hgap']
      have hbr_sq : ((b.eval r : ℚ) : K45) ^ 2 =
          5 * ((r : K45) ^ 5 - 5 * (r : K45) ^ 3 + 4 * (r : K45) + 5) -
          ((a.eval r : ℚ) : K45) * ((q.eval r : ℚ) : K45) := by
        have hev := congrArg (Polynomial.eval r) hdiv_exact
        simp only [curvePoly45, polyF45, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_add,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat] at hev
        have hQ : b.eval r ^ 2 = 5 * (r ^ 5 - 5 * r ^ 3 + 4 * r + 5) - a.eval r * q.eval r := by
          linarith only [hev]
        have hK := congrArg (fun x : ℚ => (x : K45)) hQ
        simpa only [Rat.cast_pow, Rat.cast_sub, Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat] using hK
      have hvK_br : vK ((b.eval r : ℚ) : K45) ^ 2 = vK (theta45 - (r : K45)) := by
        rw [← map_pow, hbr_sq, Valuation.map_sub_eq_of_lt_left vK hvK_arqr_lt, h5fr]
      rw [hvKa_factor, ← hvK_br]
      refine ⟨WithZero.exp ((t * e : ℕ) : ℤ) * vK ((b.eval r : ℚ) : K45), ?_⟩
      have hexp2 : WithZero.exp ((2 * t * e : ℕ) : ℤ) =
          WithZero.exp ((t * e : ℕ) : ℤ) ^ 2 := by
        rw [← WithZero.exp_nsmul]; congr 1; simp only [nsmul_eq_mul]; push_cast; ring
      rw [hexp2, ← mul_pow, sq]
  classical
  let α : K45 := (-5 : K45) ^ a.natDegree * Polynomial.aeval theta45 a
  change IsSquare (v.valuation K45 α)
  rcases h_norm_sq a b hred with ⟨r, hr_ne, hnorm_α⟩
  change Algebra.norm ℚ α = r ^ 2 at hnorm_α
  have hα_ne : α ≠ 0 := by
    intro h0
    rw [h0, Algebra.norm_zero] at hnorm_α
    exact pow_ne_zero 2 hr_ne hnorm_α.symm
  have hval_α_ne : ∀ w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K45),
      w.valuation K45 α ≠ 0 :=
    fun w h0 => hα_ne ((Valuation.zero_iff (w.valuation K45)).mp h0)
  have hval_α_eq : ∀ w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K45),
      (5 : NumberField.RingOfIntegers K45) ∉ w.asIdeal →
      w.valuation K45 α = w.valuation K45 (Polynomial.aeval theta45 a) := by
    intro w hw5
    have hw_neg5 : w.valuation K45 (-5 : K45) = 1 := by
      rw [Valuation.map_neg]
      have h5coe : (5 : K45) =
          algebraMap (NumberField.RingOfIntegers K45) K45 (5 : NumberField.RingOfIntegers K45) :=
        (map_ofNat _ 5).symm
      rw [h5coe, w.valuation_of_algebraMap]
      exact (IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff).mpr hw5
    dsimp only [α]
    rw [map_mul, map_pow, hw_neg5, one_pow, one_mul]
  have h_unram : ∀ (p : ℕ), p.Prime → p ≠ 2 → p ≠ 5 →
      ∀ (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K45))
        (wp : IsDedekindDomain.HeightOneSpectrum ℤ),
      wp.asIdeal = Ideal.span {(p : ℤ)} →
      ∀ (e : ℕ), 1 ≤ e →
      (∀ c : ℚ, w.valuation K45 (c : K45) = (wp.valuation ℚ c) ^ e) →
      w.valuation K45 (5 * theta45 ^ 4 - 15 * theta45 ^ 2 + 4) = 1 →
      (5 : NumberField.RingOfIntegers K45) ∉ w.asIdeal →
      IsSquare (w.valuation K45 α) := by
    intro p hp hp2 hp5 w wp hwp e he hpow hf' hw5
    rw [hval_α_eq w hw5]
    by_cases hs1dom : a.natDegree = 2 ∧ 1 < wp.valuation ℚ (-a.coeff 1) ∧
        wp.valuation ℚ (a.coeff 0) ≤ wp.valuation ℚ (-a.coeff 1)
    · exact h_s5 p hp hp2 hp5 w wp hwp e he hpow hf' a b hred hs1dom.1 hs1dom.2.1 hs1dom.2.2
    · exact h_s4 p hp hp2 hp5 w wp hwp e he hpow hf' a b hred hs1dom
  have hprime_eq_of_mem : ∀ (p : ℕ), p.Prime →
      ∀ (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K45)),
      (p : NumberField.RingOfIntegers K45) ∈ w.asIdeal →
      ∃ (wp : IsDedekindDomain.HeightOneSpectrum ℤ) (ew : ℕ),
        wp.asIdeal = Ideal.span {(p : ℤ)} ∧
        1 ≤ ew ∧
        (∀ c : ℚ, w.valuation K45 (c : K45) = (wp.valuation ℚ c) ^ ew) := by
    intro p hp w hpw
    rcases h_s2.1 w with ⟨q, wq, ew, hq, hwq, hunder_q, hew, hpow_q, _⟩
    have hpq : p = q := by
      have hmem : (p : ℤ) ∈ Ideal.under ℤ w.asIdeal := by simpa using hpw
      rw [hunder_q, Ideal.mem_span_singleton] at hmem
      exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp (Int.natCast_dvd_natCast.mp hmem)).symm
    subst hpq
    exact ⟨wq, ew, hwq, hew, hpow_q⟩
  have hnot5_of_mem : ∀ (p : ℕ), p.Prime → p ≠ 5 →
      ∀ (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K45)),
      (p : NumberField.RingOfIntegers K45) ∈ w.asIdeal →
      (5 : NumberField.RingOfIntegers K45) ∉ w.asIdeal := by
    intro p hp hp5 w hpw h5w
    rcases h_s2.1 w with ⟨q, _, _, hq, _, hunder_q, _, _, _⟩
    have hpq : q = p := by
      have hmem : (p : ℤ) ∈ Ideal.under ℤ w.asIdeal := by simpa using hpw
      rw [hunder_q, Ideal.mem_span_singleton] at hmem
      exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (Int.natCast_dvd_natCast.mp hmem)
    have h5q : q = 5 := by
      have hmem : (5 : ℤ) ∈ Ideal.under ℤ w.asIdeal := by simpa using h5w
      rw [hunder_q, Ideal.mem_span_singleton] at hmem
      exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Int.natCast_dvd_natCast.mp hmem)
    exact hp5 (hpq.symm.trans h5q)
  rcases h_s2.1 v with ⟨p, vp, e, hp, hvp, hunder, he, hpow, _⟩
  have hp_mem : (p : NumberField.RingOfIntegers K45) ∈ v.asIdeal := by
    have : (p : ℤ) ∈ Ideal.under ℤ v.asIdeal := by rw [hunder]; exact Ideal.subset_span rfl
    simpa using this
  have hp5 : p ≠ 5 := by
    rintro rfl
    exact hv5 (by simpa using hp_mem)
  have hvp_norm_sq : vp.valuation ℚ (Algebra.norm ℚ α) = (vp.valuation ℚ r) ^ 2 := by
    rw [hnorm_α, map_pow]
  by_cases hp2 : p = 2
  · subst hp2
    rcases h_s3.2.1 with ⟨v₂, hv₂_iff, hv₂_norm⟩
    have hv_eq : v = v₂ := (hv₂_iff v).mp hp_mem
    subst hv_eq
    have hprod := h_s2.2 2 hp vp hvp {v} (fun w => by simp [hv₂_iff w]) α hα_ne
    rw [hvp_norm_sq, Finset.prod_singleton, hv₂_norm] at hprod
    have : Fact (Nat.Prime 2) := ⟨hp⟩
    have hpadic : padicValNat 2 32 = 5 := by
      rw [show (32 : ℕ) = 2 ^ 5 by norm_num, padicValNat.prime_pow]
    rw [hpadic] at hprod
    refine ⟨vp.valuation ℚ r * ((v.valuation K45 α) ^ 2)⁻¹, ?_⟩
    rw [← sq, mul_pow, inv_pow, ← pow_mul, hprod, show (5 : ℕ) = 1 + 2 * 2 by rfl, pow_add,
      pow_one, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (hval_α_ne v)), mul_one]
  · by_cases hp29 : p = 29
    · subst hp29
      rcases h_s3.2.2.1 with ⟨v₂₉₁, v₂₉₂, hne29, hiff29, hnorm1, hnorm2, hf'2⟩
      rcases (hiff29 v).mp hp_mem with rfl | rfl
      · have hprod := h_s2.2 29 hp vp hvp {v, v₂₉₂} (fun w => by simp [hiff29 w]) α hα_ne
        rw [hvp_norm_sq, Finset.prod_pair hne29, hnorm1, hnorm2] at hprod
        have : Fact (Nat.Prime 29) := ⟨hp⟩
        have hpad1 : padicValNat 29 29 = 1 := padicValNat.self hp.one_lt
        have hpad2 : padicValNat 29 (29 ^ 2) = 2 := padicValNat.prime_pow 2
        rw [hpad1, hpad2, pow_one] at hprod
        refine ⟨vp.valuation ℚ r * (v₂₉₂.valuation K45 α)⁻¹, ?_⟩
        rw [← sq, mul_pow, inv_pow, hprod, mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero 2 (hval_α_ne v₂₉₂)), mul_one]
      · exact h_unram 29 hp hp2 hp5 v vp hvp e he hpow hf'2 hv5
    · by_cases hp1009 : p = 1009
      · subst hp1009
        rcases h_s3.2.2.2 with ⟨v₁, v₂, v₃, h12, h13, h23, hiff1009, hnorm1, hnorm2, hnorm3, hf'1,
            hf'3⟩
        rcases (hiff1009 v).mp hp_mem with rfl | rfl | rfl
        · exact h_unram 1009 hp hp2 hp5 v vp hvp e he hpow hf'1 hv5
        · rcases hprime_eq_of_mem 1009 hp v₁ ((hiff1009 v₁).mpr (Or.inl rfl)) with ⟨wp1, e1, hwp1,
            he1, hpow1⟩
          have hv1_sq : IsSquare (v₁.valuation K45 α) :=
            h_unram 1009 hp hp2 hp5 v₁ wp1 hwp1 e1 he1 hpow1 hf'1
              (hnot5_of_mem 1009 hp hp5 v₁ ((hiff1009 v₁).mpr (Or.inl rfl)))
          rcases hv1_sq with ⟨u₁, hu₁⟩
          have hu1_ne : u₁ ≠ 0 := fun h0 => hval_α_ne v₁ (by rw [hu₁, h0, mul_zero])
          have hprod := h_s2.2 1009 hp vp hvp {v₁, v, v₃} (fun w => by simp [hiff1009 w]) α hα_ne
          have hv1_nmem : v₁ ∉ ({v, v₃} : Finset _) := by simp [h12, h13]
          rw [hvp_norm_sq, Finset.prod_insert hv1_nmem, Finset.prod_pair h23, hnorm1, hnorm2,
              hnorm3] at hprod
          have : Fact (Nat.Prime 1009) := ⟨hp⟩
          have hpad1 : padicValNat 1009 1009 = 1 := padicValNat.self hp.one_lt
          have hpad2 : padicValNat 1009 (1009 ^ 2) = 2 := padicValNat.prime_pow 2
          rw [hpad1, hpad2, pow_one, pow_one, hu₁, ← sq] at hprod
          refine ⟨vp.valuation ℚ r * u₁⁻¹ * (v₃.valuation K45 α)⁻¹, ?_⟩
          rw [← sq, mul_pow, mul_pow, inv_pow, inv_pow, hprod]
          symm
          calc u₁ ^ 2 * (v.valuation K45 α * v₃.valuation K45 α ^ 2) * (u₁ ^ 2)⁻¹ *
              (v₃.valuation K45 α ^ 2)⁻¹
              = v.valuation K45 α * (u₁ ^ 2 * (u₁ ^ 2)⁻¹) * (v₃.valuation K45 α ^ 2 *
                (v₃.valuation K45 α ^ 2)⁻¹) := by
                ac_rfl
            _ = v.valuation K45 α := by
                rw [mul_inv_cancel₀ (pow_ne_zero 2 hu1_ne),
                    mul_inv_cancel₀ (pow_ne_zero 2 (hval_α_ne v₃)),
                  mul_one, mul_one]
        · exact h_unram 1009 hp hp2 hp5 v vp hvp e he hpow hf'3 hv5
      · have hv29 : (29 : NumberField.RingOfIntegers K45) ∉ v.asIdeal := by
          intro h29
          have hmem : (29 : ℤ) ∈ Ideal.under ℤ v.asIdeal := by simpa using h29
          rw [hunder, Ideal.mem_span_singleton] at hmem
          exact hp29 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (Int.natCast_dvd_natCast.mp
              hmem))
        have hv1009 : (1009 : NumberField.RingOfIntegers K45) ∉ v.asIdeal := by
          intro h1009
          have hmem : (1009 : ℤ) ∈ Ideal.under ℤ v.asIdeal := by simpa using h1009
          rw [hunder, Ideal.mem_span_singleton] at hmem
          exact hp1009 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (Int.natCast_dvd_natCast.mp
              hmem))
        exact h_unram p hp hp2 hp5 v vp hvp e he hpow (h_s3.1 v hv29 hv1009) hv5

end SingmastersConjecture
