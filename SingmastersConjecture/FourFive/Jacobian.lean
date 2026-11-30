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
public import SingmastersConjecture.FourFive.Quintic
public import SingmastersConjecture.FourFive.Jacobian.Defs
public import SingmastersConjecture.FourFive.Jacobian.Mumford
public import SingmastersConjecture.FourFive.Jacobian.TwoDescent
public import SingmastersConjecture.FourFive.Jacobian.Kummer
public import SingmastersConjecture.FourFive.Jacobian.FiniteCerts
public import SingmastersConjecture.FourFive.Jacobian.ThreeSaturation
public import SingmastersConjecture.FourFive.Jacobian.IndexBound

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 2000000 in
-- Ported proof from LEMMA proof graph.
theorem jacobian_mw_basis : ∀ D : J45 ℚ, ∃! m : Fin 4 → ℤ, D = j45LinComb m := by
  rcases quintic_ring_pid_and_units with ⟨hirred, hquint⟩
  have : Fact (Irreducible (polyF45 ℚ)) := ⟨hirred⟩
  rcases hquint with ⟨h_ok, h_discr, _, _, h_pid, h_units⟩
  have h_sf_of_29261 : ∀ (k : Type) [Field k], (29261 : k) ≠ 0 → Squarefree (polyF45 k) := by
    intro k _ h29
    let U : Polynomial k :=
      3650 * Polynomial.X ^ 3 + 2500 * Polynomial.X ^ 2 - 4400 * Polynomial.X + 5625
    let V : Polynomial k :=
      (-730) * Polynomial.X ^ 4 - 500 * Polynomial.X ^ 3 + 2340 * Polynomial.X ^ 2 -
        125 * Polynomial.X + 284
    have hderiv : (polyF45 k).derivative =
        5 * Polynomial.X ^ 4 - 15 * Polynomial.X ^ 2 + 4 := by
      simp only [polyF45, Polynomial.derivative_add, Polynomial.derivative_sub,
        Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
        Polynomial.derivative_ofNat, Nat.cast_ofNat, map_ofNat]
      ring
    have hbez : U * polyF45 k + V * (polyF45 k).derivative = Polynomial.C (29261 : k) := by
      rw [hderiv]
      simp only [U, V, polyF45, map_ofNat]
      ring
    intro g hg
    rcases hg with ⟨r, hr⟩
    have hgd1 : g ∣ polyF45 k := ⟨g * r, by rw [hr]; ring⟩
    have hgd2 : g ∣ (polyF45 k).derivative := by
      have hd := congrArg Polynomial.derivative hr
      rw [Polynomial.derivative_mul, Polynomial.derivative_mul] at hd
      refine ⟨g.derivative * r + g.derivative * r + g * r.derivative, ?_⟩
      rw [hd]; ring
    have hgd3 : g ∣ Polynomial.C (29261 : k) := by
      rw [← hbez]
      exact dvd_add (dvd_mul_of_dvd_right hgd1 U) (dvd_mul_of_dvd_right hgd2 V)
    have hgd4 : g ∣ 1 := by
      rcases hgd3 with ⟨w, hw⟩
      refine ⟨w * Polynomial.C (29261 : k)⁻¹, ?_⟩
      have hc : Polynomial.C (29261 : k) * Polynomial.C (29261 : k)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ h29, map_one]
      calc (1 : Polynomial k) = Polynomial.C (29261 : k) * Polynomial.C (29261 : k)⁻¹ := hc.symm
        _ = g * w * Polynomial.C (29261 : k)⁻¹ := by rw [hw]
        _ = g * (w * Polynomial.C (29261 : k)⁻¹) := by ring
    exact isUnit_of_dvd_one hgd4
  have h_mumQ : J45MumfordRep ℚ :=
    j45_mumford_representation ℚ (by norm_num) hirred.squarefree
  have h_zmod_ne : ∀ (q n : ℕ), ¬ (q ∣ n) → (n : ZMod q) ≠ 0 := by
    intro q n hndvd h0
    exact hndvd ((ZMod.natCast_eq_zero_iff n q).mp h0)
  have h_mumF : ∀ (q : ℕ) [Fact q.Prime] [Fact ((5 : ZMod q) ≠ 0)],
      q ∈ ({3, 13, 17, 23} : Finset ℕ) → J45MumfordRep (ZMod q) := by
    intro q _ _ hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact j45_mumford_representation (ZMod 3)
        (by exact_mod_cast h_zmod_ne 3 2 (by norm_num))
        (h_sf_of_29261 (ZMod 3) (by exact_mod_cast h_zmod_ne 3 29261 (by norm_num)))
    · exact j45_mumford_representation (ZMod 13)
        (by exact_mod_cast h_zmod_ne 13 2 (by norm_num))
        (h_sf_of_29261 (ZMod 13) (by exact_mod_cast h_zmod_ne 13 29261 (by norm_num)))
    · exact j45_mumford_representation (ZMod 17)
        (by exact_mod_cast h_zmod_ne 17 2 (by norm_num))
        (h_sf_of_29261 (ZMod 17) (by exact_mod_cast h_zmod_ne 17 29261 (by norm_num)))
    · exact j45_mumford_representation (ZMod 23)
        (by exact_mod_cast h_zmod_ne 23 2 (by norm_num))
        (h_sf_of_29261 (ZMod 23) (by exact_mod_cast h_zmod_ne 23 29261 (by norm_num)))
  rcases j45_exact_two_descent h_mumQ h_ok h_discr h_pid h_units with ⟨h2_cover, h2_indep⟩
  rcases j45_kummer_map_and_height_bounds h_mumQ with
    ⟨κ, hκ_prim, hκ_quartic, hκ_zero, hκ_fiber, hκ_double, hκ_basis, hκ_pair,
      hκ_dup_bound, hκ_para⟩
  rcases j45_kummer_finite_certificates with ⟨h_box26, h_lam1_calc, h_det_cert⟩
  have h3_sat := j45_three_saturation h_mumQ h_mumF
  let h : J45 ℚ → ℝ := fun D => rkummerTupleHeight45 (κ D)
  have hinf_pos : ∀ k : Fin 4 → ℤ, IsPrimTuple45 k → 1 ≤ rkummerInfNorm45 k := by
    intro k hk
    by_contra hlt
    have h0 : rkummerInfNorm45 k = 0 := by omega
    have hk0 : (k 0).natAbs = 0 ∧ (k 1).natAbs = 0 ∧ (k 2).natAbs = 0 ∧ (k 3).natAbs = 0 := by
      simp only [rkummerInfNorm45] at h0
      omega
    simp only [IsPrimTuple45, rkummerGcd45, hk0.1, hk0.2.1, hk0.2.2.1, hk0.2.2.2,
      Nat.gcd_zero_left] at hk
    exact absurd hk (by decide)
  have hh_nonneg : ∀ D : J45 ℚ, 0 ≤ h D := by
    intro D
    have h1 : (1 : ℝ) ≤ (rkummerInfNorm45 (κ D) : ℝ) := by
      exact_mod_cast hinf_pos (κ D) (hκ_prim D)
    exact Real.log_nonneg h1
  have hh_finite : ∀ B : ℝ, {D : J45 ℚ | h D ≤ B}.Finite := by
    intro B
    set N : ℕ := Nat.floor (Real.exp B)
    let box : Finset (Fin 4 → ℤ) :=
      Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (-(N : ℤ)) (N : ℤ))
    have hmaps : ∀ D ∈ {D : J45 ℚ | h D ≤ B}, κ D ∈ box := by
      intro D hD
      simp only [Set.mem_ofPred_eq, h, rkummerTupleHeight45] at hD
      have hpos : (0 : ℝ) < (rkummerInfNorm45 (κ D) : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hinf_pos (κ D) (hκ_prim D)))
      have hle_exp : (rkummerInfNorm45 (κ D) : ℝ) ≤ Real.exp B :=
        (Real.log_le_iff_le_exp hpos).mp hD
      have hle_N : rkummerInfNorm45 (κ D) ≤ N := Nat.le_floor hle_exp
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hi : (κ D i).natAbs ≤ rkummerInfNorm45 (κ D) := by
        match i with
        | 0 => simp only [rkummerInfNorm45]; omega
        | 1 => simp only [rkummerInfNorm45]; omega
        | 2 => simp only [rkummerInfNorm45]; omega
        | 3 => simp only [rkummerInfNorm45]; omega
      have hiN : (κ D i).natAbs ≤ N := hi.trans hle_N
      constructor <;> omega
    have hsub : {D : J45 ℚ | h D ≤ B} ⊆
        ⋃ t ∈ (box : Set (Fin 4 → ℤ)), {D : J45 ℚ | κ D = t} := by
      intro D hD
      exact Set.mem_biUnion (hmaps D hD) rfl
    refine (box.finite_toSet.biUnion fun t _ => ?_).subset hsub
    by_cases hne : ({D : J45 ℚ | κ D = t}).Nonempty
    · rcases hne with ⟨D₀, hD₀⟩
      have hfib : {D : J45 ℚ | κ D = t} ⊆ ({D₀, -D₀} : Set (J45 ℚ)) := by
        intro D hD
        have heq : κ D = κ D₀ := hD.trans hD₀.symm
        rcases hκ_fiber D D₀ (Or.inl heq) with rfl | rfl
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      exact (Set.toFinite ({D₀, -D₀} : Set (J45 ℚ))).subset hfib
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact Set.finite_empty
  have hdelta_neg : ∀ k : Fin 4 → ℤ, rkummerDelta45 (-k) = rkummerDelta45 k := by
    intro k
    have h1 : rkummerDelta1_45 (-k) = rkummerDelta1_45 k := by
      simp only [rkummerDelta1_45, Pi.neg_apply]; ring
    have h2 : rkummerDelta2_45 (-k) = rkummerDelta2_45 k := by
      simp only [rkummerDelta2_45, Pi.neg_apply]; ring
    have h3 : rkummerDelta3_45 (-k) = rkummerDelta3_45 k := by
      simp only [rkummerDelta3_45, Pi.neg_apply]; ring
    have h4 : rkummerDelta4_45 (-k) = rkummerDelta4_45 k := by
      simp only [rkummerDelta4_45, Pi.neg_apply]; ring
    simp only [rkummerDelta45, h1, h2, h3, h4]
  have hprim_double_neg : ∀ k : Fin 4 → ℤ, rkummerPrimDouble45 (-k) = rkummerPrimDouble45 k := by
    intro k
    simp only [rkummerPrimDouble45, hdelta_neg]
  have hht_neg : ∀ k : Fin 4 → ℤ, rkummerTupleHeight45 (-k) = rkummerTupleHeight45 k := by
    intro k
    simp [rkummerTupleHeight45, rkummerInfNorm45, Pi.neg_apply]
  have hκ_iter : ∀ (m : ℕ) (D : J45 ℚ) (t : Fin 4 → ℤ),
      (κ D = t ∨ κ D = -t) →
      (κ ((2 ^ m : ℕ) • D) = rkummerPrimDouble45^[m] t ∨
       κ ((2 ^ m : ℕ) • D) = -(rkummerPrimDouble45^[m] t)) := by
    intro m
    induction m with
    | zero =>
      intro D t ht
      simpa using ht
    | succ m ih =>
      intro D t ht
      have hpow : (2 ^ (m + 1) : ℕ) • D = (2 : ℕ) • ((2 ^ m : ℕ) • D) := by
        rw [pow_succ, mul_nsmul]
      rw [hpow, Function.iterate_succ_apply']
      rcases ih D t ht with h1 | h1
      · rcases hκ_double ((2 ^ m : ℕ) • D) with h2 | h2
        · left; rw [h2, h1]
        · right; rw [h2, h1]
      · rcases hκ_double ((2 ^ m : ℕ) • D) with h2 | h2
        · left; rw [h2, h1, hprim_double_neg]
        · right; rw [h2, h1, hprim_double_neg]
  have hh_iter : ∀ (m : ℕ) (D : J45 ℚ) (t : Fin 4 → ℤ),
      (κ D = t ∨ κ D = -t) →
      h ((2 ^ m : ℕ) • D) = rkummerTupleHeight45 (rkummerPrimDouble45^[m] t) := by
    intro m D t ht
    rcases hκ_iter m D t ht with h1 | h1
    · simp only [h, h1]
    · simp only [h, h1, hht_neg]
  have hlog96_nn : (0 : ℝ) ≤ Real.log 96 := Real.log_nonneg (by norm_num)
  have hlog9788_nn : (0 : ℝ) ≤ Real.log 9788 := Real.log_nonneg (by norm_num)
  have hlog29364_nn : (0 : ℝ) ≤ Real.log 29364 := Real.log_nonneg (by norm_num)
  have hlog96_le : Real.log 96 ≤ Real.log 9788 :=
    Real.log_le_log (by norm_num) (by norm_num)
  have htate_tendsto : ∀ D : J45 ℚ,
      Filter.Tendsto (fun n : ℕ => h ((2 ^ n : ℕ) • D) / (4 : ℝ) ^ n)
        Filter.atTop (nhds (tateHeight h D)) := by
    intro D
    let u : ℕ → ℝ := fun n => h ((2 ^ n : ℕ) • D) / (4 : ℝ) ^ n
    let d : ℕ → ℝ := fun n => u (n + 1) - u n
    have hd_bound : ∀ n : ℕ, ‖d n‖ ≤ (Real.log 9788 / 4) * (1 / 4 : ℝ) ^ n := by
      intro n
      have hpow : (2 ^ (n + 1) : ℕ) • D = (2 : ℕ) • ((2 ^ n : ℕ) • D) := by
        rw [pow_succ, mul_nsmul]
      rcases hκ_dup_bound ((2 ^ n : ℕ) • D) with ⟨hlo, hhi⟩
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ (n + 1) := by positivity
      have hd_eq : d n = (h ((2 : ℕ) • ((2 ^ n : ℕ) • D)) - 4 * h ((2 ^ n : ℕ) • D)) /
          (4 : ℝ) ^ (n + 1) := by
        dsimp only [d, u]
        rw [hpow, pow_succ]
        field_simp
      rw [Real.norm_eq_abs, hd_eq, abs_div, abs_of_pos h4pos]
      have habs : |h ((2 : ℕ) • ((2 ^ n : ℕ) • D)) - 4 * h ((2 ^ n : ℕ) • D)| ≤
          Real.log 9788 := by
        rw [abs_le]
        constructor <;> linarith only [hlo, hhi, hlog96_le]
      calc |h ((2 : ℕ) • ((2 ^ n : ℕ) • D)) - 4 * h ((2 ^ n : ℕ) • D)| / (4 : ℝ) ^ (n + 1)
          ≤ Real.log 9788 / (4 : ℝ) ^ (n + 1) :=
            div_le_div_of_nonneg_right habs h4pos.le
        _ = (Real.log 9788 / 4) * (1 / 4 : ℝ) ^ n := by
            rw [one_div_pow, pow_succ']
            ring
    have hcauchy_sum : CauchySeq (fun n : ℕ => ∑ k ∈ Finset.range n, d k) :=
      cauchy_series_of_le_geometric (by norm_num : (1 / 4 : ℝ) < 1) hd_bound
    have hcauchy_u : CauchySeq u := by
      have hshift : u = fun n => (∑ k ∈ Finset.range n, d k) + u 0 := by
        funext n
        rw [Finset.sum_range_sub u n]
        ring
      rw [hshift]
      exact hcauchy_sum.add (cauchySeq_const (u 0))
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hcauchy_u)
  have htate_bounds : ∀ D : J45 ℚ,
      h D - Real.log 96 / 3 ≤ tateHeight h D ∧
      tateHeight h D ≤ h D + Real.log 9788 / 3 := by
    intro D
    let u : ℕ → ℝ := fun n => h ((2 ^ n : ℕ) • D) / (4 : ℝ) ^ n
    have hgeom : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / (4 : ℝ) ^ (k + 1)) ≤ 1 / 3 := by
      intro n
      have heq : ∑ k ∈ Finset.range n, (1 / (4 : ℝ) ^ (k + 1)) =
          (1 / 4 : ℝ) * ∑ k ∈ Finset.range n, (1 / 4 : ℝ) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [one_div_pow, pow_succ']
        ring
      rw [heq, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
      have hsimp : (1 / 4 : ℝ) * (((1 / 4 : ℝ) ^ n - 1) / ((1 / 4 : ℝ) - 1)) =
          (1 - (1 / 4 : ℝ) ^ n) / 3 := by ring
      have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ n := by positivity
      linarith only [hsimp, hnn]
    have hun_bounds : ∀ n : ℕ, h D - Real.log 96 / 3 ≤ u n ∧ u n ≤ h D + Real.log 9788 / 3 := by
      intro n
      have htel : u n - h D = ∑ k ∈ Finset.range n, (u (k + 1) - u k) := by
        rw [Finset.sum_range_sub u n]
        simp [u]
      have hstep : ∀ k : ℕ,
          -Real.log 96 * (1 / (4 : ℝ) ^ (k + 1)) ≤ u (k + 1) - u k ∧
          u (k + 1) - u k ≤ Real.log 9788 * (1 / (4 : ℝ) ^ (k + 1)) := by
        intro k
        have hpow : (2 ^ (k + 1) : ℕ) • D = (2 : ℕ) • ((2 ^ k : ℕ) • D) := by
          rw [pow_succ, mul_nsmul]
        rcases hκ_dup_bound ((2 ^ k : ℕ) • D) with ⟨hlo, hhi⟩
        have h4pos : (0 : ℝ) < (4 : ℝ) ^ (k + 1) := by positivity
        have hdiff : u (k + 1) - u k =
            (h ((2 : ℕ) • ((2 ^ k : ℕ) • D)) - 4 * h ((2 ^ k : ℕ) • D)) / (4 : ℝ) ^ (k + 1) := by
          dsimp only [u]
          rw [hpow, pow_succ]
          field_simp
        rw [hdiff]
        constructor
        · calc -Real.log 96 * (1 / (4 : ℝ) ^ (k + 1))
              = (-Real.log 96) / (4 : ℝ) ^ (k + 1) := by ring
            _ ≤ (h ((2 : ℕ) • ((2 ^ k : ℕ) • D)) - 4 * h ((2 ^ k : ℕ) • D)) / (4 : ℝ) ^ (k + 1) :=
                div_le_div_of_nonneg_right (by linarith only [hlo]) h4pos.le
        · calc (h ((2 : ℕ) • ((2 ^ k : ℕ) • D)) - 4 * h ((2 ^ k : ℕ) • D)) / (4 : ℝ) ^ (k + 1)
              ≤ Real.log 9788 / (4 : ℝ) ^ (k + 1) :=
                div_le_div_of_nonneg_right (by linarith only [hhi]) h4pos.le
            _ = Real.log 9788 * (1 / (4 : ℝ) ^ (k + 1)) := by ring
      have hsum_lo : -Real.log 96 / 3 ≤ ∑ k ∈ Finset.range n, (u (k + 1) - u k) := by
        calc -Real.log 96 / 3
            = -Real.log 96 * (1 / 3) := by ring
          _ ≤ -Real.log 96 * ∑ k ∈ Finset.range n, (1 / (4 : ℝ) ^ (k + 1)) := by
              nlinarith only [hgeom n, hlog96_nn]
          _ = ∑ k ∈ Finset.range n, (-Real.log 96 * (1 / (4 : ℝ) ^ (k + 1))) := by
              rw [Finset.mul_sum]
          _ ≤ ∑ k ∈ Finset.range n, (u (k + 1) - u k) :=
              Finset.sum_le_sum fun k _ => (hstep k).1
      have hsum_hi : ∑ k ∈ Finset.range n, (u (k + 1) - u k) ≤ Real.log 9788 / 3 := by
        calc ∑ k ∈ Finset.range n, (u (k + 1) - u k)
            ≤ ∑ k ∈ Finset.range n, (Real.log 9788 * (1 / (4 : ℝ) ^ (k + 1))) :=
              Finset.sum_le_sum fun k _ => (hstep k).2
          _ = Real.log 9788 * ∑ k ∈ Finset.range n, (1 / (4 : ℝ) ^ (k + 1)) := by
              rw [Finset.mul_sum]
          _ ≤ Real.log 9788 * (1 / 3) := by nlinarith only [hgeom n, hlog9788_nn]
          _ = Real.log 9788 / 3 := by ring
      constructor <;> linarith only [htel, hsum_lo, hsum_hi]
    constructor
    · exact ge_of_tendsto (htate_tendsto D) (Filter.Eventually.of_forall fun n => (hun_bounds n).1)
    · exact le_of_tendsto (htate_tendsto D) (Filter.Eventually.of_forall fun n => (hun_bounds n).2)
  have htate_pow : ∀ (m : ℕ) (D : J45 ℚ),
      tateHeight h ((2 ^ m : ℕ) • D) = (4 : ℝ) ^ m * tateHeight h D := by
    intro m D
    have h1 := htate_tendsto ((2 ^ m : ℕ) • D)
    have h2 : Filter.Tendsto (fun n : ℕ => (4 : ℝ) ^ m * (h ((2 ^ (n +
        m) : ℕ) • D) / (4 : ℝ) ^ (n + m)))
        Filter.atTop (nhds ((4 : ℝ) ^ m * tateHeight h D)) :=
      ((htate_tendsto D).comp (Filter.tendsto_add_atTop_nat m)).const_mul ((4 : ℝ) ^ m)
    have heq : (fun n : ℕ => h ((2 ^ n : ℕ) • ((2 ^ m : ℕ) • D)) / (4 : ℝ) ^ n) =
        (fun n : ℕ => (4 : ℝ) ^ m * (h ((2 ^ (n + m) : ℕ) • D) / (4 : ℝ) ^ (n + m))) := by
      funext n
      rw [← mul_nsmul, mul_comm (2 ^ m) (2 ^ n), ← pow_add, pow_add (4 : ℝ) n m]
      have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
      have h4n : (4 : ℝ) ^ n ≠ 0 := by positivity
      field_simp
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hbox_ineq : (13 : ℝ) / 20 + Real.log 96 / 3 < Real.log 9 := by
    have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hexp_lt : Real.exp ((39 : ℝ) / 20) < (729 : ℝ) / 96 := by
      have hlt2 : Real.exp ((39 : ℝ) / 20) < Real.exp (2 : ℝ) :=
        Real.exp_lt_exp.mpr (by norm_num)
      have he2 : Real.exp (2 : ℝ) = (Real.exp 1) ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have hsq : (Real.exp 1) ^ 2 < (2.72 : ℝ) ^ 2 :=
        sq_lt_sq' (by linarith [Real.exp_pos 1]) he1
      linarith only [hlt2, he2, hsq, show (2.72 : ℝ) ^ 2 < (729 : ℝ) / 96 by norm_num]
    have hlog_lt : (39 : ℝ) / 20 < Real.log ((729 : ℝ) / 96) := by
      rw [← Real.log_exp ((39 : ℝ) / 20)]
      exact Real.log_lt_log (Real.exp_pos _) hexp_lt
    have hlog729 : Real.log ((729 : ℝ) / 96) = 3 * Real.log 9 - Real.log 96 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (729 : ℝ) = (9 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
      ring
    linarith only [hlog_lt, hlog729]
  have h_min : ∀ D : J45 ℚ, D ≠ 0 → (13 : ℝ) / 20 ≤ tateHeight h D := by
    intro D hDne
    by_contra hlt
    push Not at hlt
    have hD_lt : h D < Real.log 9 := by
      have hlo := (htate_bounds D).1
      linarith only [hlo, hlt, hbox_ineq]
    have hpos : (0 : ℝ) < (rkummerInfNorm45 (κ D) : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hinf_pos (κ D) (hκ_prim D)))
    have hnorm_lt : (rkummerInfNorm45 (κ D) : ℝ) < 9 :=
      (Real.log_lt_log_iff hpos (by norm_num)).mp hD_lt
    have hnorm_le8 : rkummerInfNorm45 (κ D) ≤ 8 := by
      have : rkummerInfNorm45 (κ D) < 9 := by exact_mod_cast hnorm_lt
      omega
    have hk_ne : κ D ≠ ![0, 0, 0, 1] ∧ κ D ≠ -![0, 0, 0, 1] := by
      have hnot := (hκ_zero D).not.mpr hDne
      push Not at hnot
      exact hnot
    have h162 := h_box26 (κ D) (hκ_prim D) hnorm_le8 (hκ_quartic D) hk_ne.1 hk_ne.2
    have hh4_ge : Real.log 162789 ≤ h ((2 ^ 2 : ℕ) • D) := by
      rw [hh_iter 2 D (κ D) (Or.inl rfl)]
      exact Real.log_le_log (by norm_num) (by exact_mod_cast h162)
    have h4D := (htate_bounds ((2 ^ 2 : ℕ) • D)).1
    have hpow2 := htate_pow 2 D
    rw [show (4 : ℝ) ^ (2 : ℕ) = 16 by norm_num] at hpow2
    rw [hpow2] at h4D
    have hlam16 : ((13 : ℝ) / 20) * 16 ≤ Real.log 162789 - Real.log 96 / 3 :=
      (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).mp h_lam1_calc
    have hcontra : ((13 : ℝ) / 20) * 16 ≤ 16 * tateHeight h D :=
      calc ((13 : ℝ) / 20) * 16
          ≤ Real.log 162789 - Real.log 96 / 3 := hlam16
        _ ≤ h ((2 ^ 2 : ℕ) • D) - Real.log 96 / 3 := sub_le_sub_right hh4_ge _
        _ ≤ 16 * tateHeight h D := h4D
    linarith only [hcontra, hlt]
  have h_det : (tateHeightMatrix h j45Basis).det ≤ (17 : ℝ) / 50 := by
    let M := tateHeightMatrix h j45Basis
    have hMsymm : M.IsSymm := by
      ext i j
      simp only [Matrix.transpose_apply, M, tateHeightMatrix, Matrix.of_apply, add_comm]
      ring
    have hMdiag : ∀ i : Fin 4, M i i = tateHeight h (j45Basis i) := by
      intro i
      simp only [M, tateHeightMatrix, Matrix.of_apply]
      have h2 : j45Basis i + j45Basis i = (2 ^ 1 : ℕ) • j45Basis i := by
        rw [pow_one, two_nsmul]
      rw [h2, htate_pow 1 (j45Basis i)]
      ring
    have hMsum : ∀ i j : Fin 4,
        M i i + 2 * M i j + M j j = tateHeight h (j45Basis i + j45Basis j) := by
      intro i j
      rw [hMdiag i, hMdiag j]
      simp only [M, tateHeightMatrix, Matrix.of_apply]
      ring
    refine h_det_cert M hMsymm ?_ ?_
    · intro i
      rw [hMdiag i]
      have hpow4 := htate_pow 4 (j45Basis i)
      have hb4 := htate_bounds ((2 ^ 4 : ℕ) • j45Basis i)
      have hhi := hh_iter 4 (j45Basis i) (rkummerBasisTuple45 i) (hκ_basis i)
      rw [hhi] at hb4
      rw [show (4 : ℝ) ^ (4 : ℕ) = 256 by norm_num] at hpow4
      rw [hpow4] at hb4
      constructor
      · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 256)]
        linarith only [hb4.1]
      · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 256)]
        linarith only [hb4.2]
    · intro i j hij
      rw [hMsum i j]
      have hpow4 := htate_pow 4 (j45Basis i + j45Basis j)
      have hb4 := htate_bounds ((2 ^ 4 : ℕ) • (j45Basis i + j45Basis j))
      have hhi := hh_iter 4 (j45Basis i + j45Basis j) (rkummerPairTuple45 i j) (hκ_pair i j hij)
      rw [hhi] at hb4
      rw [show (4 : ℝ) ^ (4 : ℕ) = 256 by norm_num] at hpow4
      rw [hpow4] at hb4
      constructor
      · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 256)]
        linarith only [hb4.1]
      · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 256)]
        linarith only [hb4.2]
  have hlin_eq : ∀ m : Fin 4 → ℤ, linComb4 j45Basis m = j45LinComb m := by
    intro m
    simp [linComb4, Fin.sum_univ_four, j45Basis, j45LinComb]
  have h2_cover' : ∀ D : J45 ℚ, ∃ (m : Fin 4 → ℤ) (E : J45 ℚ),
      D = linComb4 j45Basis m + (2 : ℤ) • E := by
    intro D
    rcases h2_cover D with ⟨m, E, hDE⟩
    exact ⟨m, E, by rw [hlin_eq]; exact hDE⟩
  have h2_indep' : ∀ m : Fin 4 → ℤ, (∃ E : J45 ℚ, linComb4 j45Basis m = (2 : ℤ) • E) →
      ∀ i : Fin 4, (2 : ℤ) ∣ m i := by
    intro m hm
    apply h2_indep m
    simpa [hlin_eq] using hm
  rcases abstract_mordell_weil_index_bound j45Basis h
      (Real.log 96) (Real.log 9788) (Real.log 29364) ((13 : ℝ) / 20) ((17 : ℝ) / 50)
      hlog96_nn hlog9788_nn hlog29364_nn (by norm_num) (by norm_num)
      hh_nonneg h2_cover' h2_indep' hh_finite hκ_dup_bound hκ_para h_min h_det with
    ⟨htors, hinj, hI_pos, hI_odd, hI_le⟩
  set G : AddSubgroup (J45 ℚ) := (linComb4 j45Basis).range
  have hI_lt5 : G.index < 5 := by
    have hsqrt_lt : 32 * Real.sqrt ((17 : ℝ) / 50) < 20 := by
      have hsq : (32 * Real.sqrt ((17 : ℝ) / 50)) ^ 2 < (20 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith only [hsq, Real.sqrt_nonneg ((17 : ℝ) / 50)]
    have hden_pos : (0 : ℝ) < Real.pi ^ 2 * ((13 : ℝ) / 20) ^ 2 := by positivity
    have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have h5den : (20 : ℝ) < 5 * (Real.pi ^ 2 * ((13 : ℝ) / 20) ^ 2) := by
      nlinarith only [hpi]
    have hreal_lt : (G.index : ℝ) < 5 := by
      calc (G.index : ℝ)
          ≤ 32 * Real.sqrt ((17 : ℝ) / 50) / (Real.pi ^ 2 * ((13 : ℝ) / 20) ^ 2) := hI_le
        _ < 5 := (div_lt_iff₀ hden_pos).mpr (lt_trans hsqrt_lt h5den)
    exact_mod_cast hreal_lt
  have hI_1_or_3 : G.index = 1 ∨ G.index = 3 := by
    omega
  have hI_eq1 : G.index = 1 := by
    rcases hI_1_or_3 with h1 | h3
    · exact h1
    · exfalso
      have hG_ne_top : G ≠ ⊤ := by
        intro htop
        have := AddSubgroup.index_eq_one.mpr htop
        omega
      have hex : ∃ D : J45 ℚ, D ∉ G := by
        by_contra hall
        push Not at hall
        apply hG_ne_top
        ext D
        simp [hall D]
      rcases hex with ⟨D, hD_not⟩
      have h3D_mem : (3 : ℕ) • D ∈ G := by
        have := AddSubgroup.nsmul_index_mem G D
        rwa [h3] at this
      rcases h3D_mem with ⟨m, hm⟩
      have hm' : j45LinComb m = (3 : ℤ) • D := by
        rw [← hlin_eq m, hm]
        norm_cast
      have hdvd3 := h3_sat m ⟨D, hm'⟩
      let m' : Fin 4 → ℤ := fun i => m i / 3
      have hm_eq : ∀ i : Fin 4, m i = 3 * m' i := fun i =>
        (Int.mul_ediv_cancel' (hdvd3 i)).symm
      have h3sub : (3 : ℕ) • (D - j45LinComb m') = 0 := by
        have hcomb3 : j45LinComb m = (3 : ℤ) • j45LinComb m' := by
          simp only [j45LinComb, hm_eq 0, hm_eq 1, hm_eq 2, hm_eq 3, smul_add, mul_smul]
        have h3eq : (3 : ℤ) • D = (3 : ℤ) • j45LinComb m' := by
          rw [← hm', hcomb3]
        have h3z : (3 : ℤ) • (D - j45LinComb m') = 0 := by
          rw [smul_sub, h3eq, sub_self]
        rwa [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, natCast_zsmul] at h3z
      have hD_eq : D = j45LinComb m' := sub_eq_zero.mp (htors 3 (D - j45LinComb m')
          (by norm_num) h3sub)
      exact hD_not ⟨m', by rw [hlin_eq, hD_eq]⟩
  have hG_top : G = ⊤ := AddSubgroup.index_eq_one.mp hI_eq1
  intro D
  have hD_mem : D ∈ G := by rw [hG_top]; trivial
  rcases hD_mem with ⟨m, hm⟩
  refine ⟨m, by dsimp only; rw [← hlin_eq, hm], ?_⟩
  intro m₁ hm₁
  apply hinj
  rw [hlin_eq, ← hm₁, ← hm]

end SingmastersConjecture
