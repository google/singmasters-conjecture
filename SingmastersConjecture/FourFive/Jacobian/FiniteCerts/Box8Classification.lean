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
public import SingmastersConjecture.FourFive.KummerFastDefs
public import SingmastersConjecture.FourFive.Jacobian.Defs
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Defs
public import SingmastersConjecture.FourFive.Jacobian.FiniteCerts.Defs
public import SingmastersConjecture.FourFive.Jacobian.FiniteCerts.Box8K1OddVal
public import SingmastersConjecture.FourFive.Jacobian.FiniteCerts.Box8K1One
public import SingmastersConjecture.FourFive.Jacobian.FiniteCerts.Box8K1Four
public import SingmastersConjecture.FourFive.Jacobian.FiniteCerts.Box8K1Five

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 1000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_kummer_box8_classification :
    ∀ k : Fin 4 → ℤ, IsPrimTuple45 k → rkummerInfNorm45 k ≤ 8 →
      rkummerQuartic45 k = 0 → k ≠ ![0, 0, 0, 1] → k ≠ -![0, 0, 0, 1] →
      ∃ t ∈ box8Sols45, k = t ∨ k = -t :=
by
  have hunpack : ∀ v : Fin 4 → ℤ, v = ![v 0, v 1, v 2, v 3] := by
    intro v
    funext i
    fin_cases i <;> rfl
  have hneg_prim : ∀ v : Fin 4 → ℤ, IsPrimTuple45 (-v) ↔ IsPrimTuple45 v := by
    intro v
    simp [IsPrimTuple45, rkummerGcd45, Pi.neg_apply, Int.natAbs_neg]
  have hneg_norm : ∀ v : Fin 4 → ℤ, rkummerInfNorm45 (-v) = rkummerInfNorm45 v := by
    intro v
    simp [rkummerInfNorm45, Pi.neg_apply, Int.natAbs_neg]
  have hneg_quartic : ∀ v : Fin 4 → ℤ, rkummerQuartic45 (-v) = rkummerQuartic45 v := by
    intro v
    simp only [rkummerQuartic45, Pi.neg_apply]
    ring
  have hprim_contra : ∀ (p : ℕ) (a b c d : ℤ), 1 < p →
      IsPrimTuple45 ![a, b, c, d] →
      (p : ℤ) ∣ a → (p : ℤ) ∣ b → (p : ℤ) ∣ c → (p : ℤ) ∣ d → False := by
    intro p a b c d hp hprim ha hb hc hd
    have hpa : p ∣ a.natAbs := Int.natCast_dvd.mp ha
    have hpb : p ∣ b.natAbs := Int.natCast_dvd.mp hb
    have hpc : p ∣ c.natAbs := Int.natCast_dvd.mp hc
    have hpd : p ∣ d.natAbs := Int.natCast_dvd.mp hd
    have hpg : p ∣ rkummerGcd45 ![a, b, c, d] := by
      change p ∣ Nat.gcd (Nat.gcd a.natAbs b.natAbs) (Nat.gcd c.natAbs d.natAbs)
      exact Nat.dvd_gcd (Nat.dvd_gcd hpa hpb) (Nat.dvd_gcd hpc hpd)
    rw [show rkummerGcd45 ![a, b, c, d] = 1 from hprim] at hpg
    have := Nat.dvd_one.mp hpg
    omega
  have hdvd2_sq : ∀ x : ℤ, (2 : ℤ) ∣ x ^ 2 → (2 : ℤ) ∣ x := fun x h => by
    exact_mod_cast Int.Prime.dvd_pow' (n := x) (k := 2) (p := 2) (by norm_num) (by exact_mod_cast h)
  have hdvd3_sq : ∀ x : ℤ, (3 : ℤ) ∣ x ^ 2 → (3 : ℤ) ∣ x := fun x h => by
    exact_mod_cast Int.Prime.dvd_pow' (n := x) (k := 2) (p := 3) (by norm_num) (by exact_mod_cast h)
  have hdvd5_sq : ∀ x : ℤ, (5 : ℤ) ∣ x ^ 2 → (5 : ℤ) ∣ x := fun x h => by
    exact_mod_cast Int.Prime.dvd_pow' (n := x) (k := 2) (p := 5) (by norm_num) (by exact_mod_cast h)
  have hdvd7_sq : ∀ x : ℤ, (7 : ℤ) ∣ x ^ 2 → (7 : ℤ) ∣ x := fun x h => by
    exact_mod_cast Int.Prime.dvd_pow' (n := x) (k := 2) (p := 7) (by norm_num) (by exact_mod_cast h)
  have hzero_nonneg : ∀ k2 k3 k4 : ℤ,
      IsPrimTuple45 ![0, k2, k3, k4] →
      0 ≤ k2 → k2 ≤ 8 → -8 ≤ k3 → k3 ≤ 8 → -8 ≤ k4 → k4 ≤ 8 →
      rkummerQuartic45 ![0, k2, k3, k4] = 0 →
      ![0, k2, k3, k4] ≠ ![0, 0, 0, 1] → ![0, k2, k3, k4] ≠ -![0, 0, 0, 1] →
      ∃ t ∈ box8Sols45, ![0, k2, k3, k4] = t ∨ ![0, k2, k3, k4] = -t := by
    intro k2 k3 k4 hprim hk2_lo hk2_hi hk3_lo hk3_hi hk4_lo hk4_hi hq hne1 hne2
    have hq_id : rkummerQuartic45 ![0, k2, k3, k4] = (k2 * k4 - k3 ^ 2) ^ 2 := by
      simp only [rkummerQuartic45, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hmul_eq : k2 * k4 = k3 ^ 2 := by
      rw [hq_id] at hq
      nlinarith only [hq]
    interval_cases k2
    · have hk3z : k3 = 0 := by nlinarith only [hmul_eq]
      subst hk3z
      have hg : k4.natAbs = 1 := by
        change Nat.gcd (Nat.gcd (0 : ℤ).natAbs (0 : ℤ).natAbs)
          (Nat.gcd (0 : ℤ).natAbs k4.natAbs) = 1 at hprim
        simpa using hprim
      rcases Int.natAbs_eq k4 with h4 | h4 <;> rw [hg] at h4
      · have h4' : k4 = 1 := by omega
        exact absurd (by rw [h4']) hne1
      · have h4' : k4 = -1 := by omega
        exfalso; apply hne2; rw [h4']; funext i; fin_cases i <;> rfl
    · have hk3_lo' : -2 ≤ k3 := by nlinarith only [hmul_eq, hk4_hi]
      have hk3_hi' : k3 ≤ 2 := by nlinarith only [hmul_eq, hk4_hi]
      clear hk3_lo hk3_hi
      interval_cases k3
      · have hk4_eq : k4 = 4 := by linarith only [hmul_eq]
        rw [hk4_eq]; exact ⟨![0, 1, -2, 4], by simp only [box8Sols45, Finset.mem_insert,
            Finset.mem_singleton, true_or, or_true], Or.inl rfl⟩
      · have hk4_eq : k4 = 1 := by linarith only [hmul_eq]
        rw [hk4_eq]; exact ⟨![0, 1, -1, 1], by simp only [box8Sols45, Finset.mem_insert,
            Finset.mem_singleton, true_or, or_true], Or.inl rfl⟩
      · have hk4_eq : k4 = 0 := by linarith only [hmul_eq]
        rw [hk4_eq]; exact ⟨![0, 1, 0, 0], by simp only [box8Sols45, Finset.mem_insert,
            Finset.mem_singleton, true_or], Or.inl rfl⟩
      · have hk4_eq : k4 = 1 := by linarith only [hmul_eq]
        rw [hk4_eq]; exact ⟨![0, 1, 1, 1], by simp only [box8Sols45, Finset.mem_insert,
            Finset.mem_singleton, true_or, or_true], Or.inl rfl⟩
      · have hk4_eq : k4 = 4 := by linarith only [hmul_eq]
        rw [hk4_eq]; exact ⟨![0, 1, 2, 4], by simp only [box8Sols45, Finset.mem_insert,
            Finset.mem_singleton, true_or, or_true], Or.inl rfl⟩
    · rcases hdvd2_sq k3 ⟨k4, by linarith only [hmul_eq]⟩ with ⟨t, rfl⟩
      exact False.elim (hprim_contra 2 0 2 (2 * t) k4 (by norm_num) hprim
        (dvd_zero _) ⟨1, rfl⟩ ⟨t, rfl⟩ ⟨t ^ 2, by push_cast; linarith only [hmul_eq]⟩)
    · rcases hdvd3_sq k3 ⟨k4, by linarith only [hmul_eq]⟩ with ⟨t, rfl⟩
      exact False.elim (hprim_contra 3 0 3 (3 * t) k4 (by norm_num) hprim
        (dvd_zero _) ⟨1, rfl⟩ ⟨t, rfl⟩ ⟨t ^ 2, by push_cast; linarith only [hmul_eq]⟩)
    · rcases hdvd2_sq k3 ⟨2 * k4, by linarith only [hmul_eq]⟩ with ⟨t, rfl⟩
      have hkt : k4 = t ^ 2 := by linarith only [hmul_eq]
      have ht_lo : -2 ≤ t := by nlinarith only [hkt, hk4_hi]
      have ht_hi : t ≤ 2 := by nlinarith only [hkt, hk4_hi]
      interval_cases t
      · exact False.elim (hprim_contra 2 0 4 (2 * (-2)) k4 (by norm_num) hprim
          (dvd_zero _) ⟨2, rfl⟩ ⟨-2, rfl⟩ ⟨2, by push_cast; linarith only [hkt]⟩)
      · have hk4_eq : k4 = 1 := by linarith only [hkt]
        rw [hk4_eq]; exact ⟨![0, 4, -2, 1], by simp only [box8Sols45, Finset.mem_insert,
            Finset.mem_singleton, true_or, or_true], Or.inl rfl⟩
      · exact False.elim (hprim_contra 2 0 4 (2 * 0) k4 (by norm_num) hprim
          (dvd_zero _) ⟨2, rfl⟩ ⟨0, rfl⟩ ⟨0, by push_cast; linarith only [hkt]⟩)
      · have hk4_eq : k4 = 1 := by linarith only [hkt]
        rw [hk4_eq]; exact ⟨![0, 4, 2, 1], by simp only [box8Sols45, Finset.mem_insert,
            Finset.mem_singleton, true_or, or_true], Or.inl rfl⟩
      · exact False.elim (hprim_contra 2 0 4 (2 * 2) k4 (by norm_num) hprim
          (dvd_zero _) ⟨2, rfl⟩ ⟨2, rfl⟩ ⟨2, by push_cast; linarith only [hkt]⟩)
    · rcases hdvd5_sq k3 ⟨k4, by linarith only [hmul_eq]⟩ with ⟨t, rfl⟩
      exact False.elim (hprim_contra 5 0 5 (5 * t) k4 (by norm_num) hprim
        (dvd_zero _) ⟨1, rfl⟩ ⟨t, rfl⟩ ⟨t ^ 2, by push_cast; linarith only [hmul_eq]⟩)
    · rcases hdvd2_sq k3 ⟨3 * k4, by linarith only [hmul_eq]⟩ with ⟨t, rfl⟩
      have hk4_2 : (2 : ℤ) ∣ k4 := ⟨t ^ 2 - k4, by linarith only [hmul_eq]⟩
      exact False.elim (hprim_contra 2 0 6 (2 * t) k4 (by norm_num) hprim
        (dvd_zero _) ⟨3, rfl⟩ ⟨t, rfl⟩ hk4_2)
    · rcases hdvd7_sq k3 ⟨k4, by linarith only [hmul_eq]⟩ with ⟨t, rfl⟩
      exact False.elim (hprim_contra 7 0 7 (7 * t) k4 (by norm_num) hprim
        (dvd_zero _) ⟨1, rfl⟩ ⟨t, rfl⟩ ⟨t ^ 2, by push_cast; linarith only [hmul_eq]⟩)
    · rcases hdvd2_sq k3 ⟨4 * k4, by linarith only [hmul_eq]⟩ with ⟨t, rfl⟩
      rcases hdvd2_sq t ⟨k4, by linarith only [hmul_eq]⟩ with ⟨s, rfl⟩
      exact False.elim (hprim_contra 2 0 8 (2 * (2 * s)) k4 (by norm_num) hprim
        (dvd_zero _) ⟨4, rfl⟩ ⟨2 * s, rfl⟩ ⟨s ^ 2, by push_cast; linarith only [hmul_eq]⟩)
  have hreduce : ∀ v : Fin 4 → ℤ,
      IsPrimTuple45 v → rkummerInfNorm45 v ≤ 8 → rkummerQuartic45 v = 0 →
      v ≠ ![0, 0, 0, 1] → v ≠ -![0, 0, 0, 1] → 0 ≤ v 0 →
      ∃ t ∈ box8Sols45, v = t ∨ v = -t := by
    intro v hv_prim hv_norm hv_q hv_ne1 hv_ne2 hv0
    have hv_bnds : (v 0).natAbs ≤ 8 ∧ (v 1).natAbs ≤ 8 ∧ (v 2).natAbs ≤ 8 ∧ (v 3).natAbs ≤ 8 := by
      simp only [rkummerInfNorm45] at hv_norm
      omega
    have hv0_hi : v 0 ≤ 8 := by omega
    have hv1_bnd : -8 ≤ v 1 ∧ v 1 ≤ 8 := by omega
    have hv2_bnd : -8 ≤ v 2 ∧ v 2 ≤ 8 := by omega
    have hv3_bnd : -8 ≤ v 3 ∧ v 3 ≤ 8 := by omega
    have hveq : v = ![v 0, v 1, v 2, v 3] := hunpack v
    rw [hveq] at hv_prim hv_q hv_ne1 hv_ne2 ⊢
    set k1 := v 0
    set k2 := v 1
    set k3 := v 2
    set k4 := v 3
    interval_cases k1
    · by_cases hk2 : 0 ≤ k2
      · exact hzero_nonneg k2 k3 k4 hv_prim hk2 hv1_bnd.2 hv2_bnd.1 hv2_bnd.2
          hv3_bnd.1 hv3_bnd.2 hv_q hv_ne1 hv_ne2
      · have hneg_eq : -(![0, k2, k3, k4] : Fin 4 → ℤ) = ![0, -k2, -k3, -k4] := by
          funext i; fin_cases i <;> simp
        have hprim_n : IsPrimTuple45 ![0, -k2, -k3, -k4] := by
          rw [← hneg_eq]; exact (hneg_prim _).mpr hv_prim
        have hq_n : rkummerQuartic45 ![0, -k2, -k3, -k4] = 0 := by
          rw [← hneg_eq, hneg_quartic]; exact hv_q
        have hne1_n : ![0, -k2, -k3, -k4] ≠ ![0, 0, 0, 1] := by
          rw [← hneg_eq]; exact fun h => hv_ne2 (by rw [← neg_neg ![0, k2, k3, k4], h])
        have hne2_n : ![0, -k2, -k3, -k4] ≠ -![0, 0, 0, 1] := by
          rw [← hneg_eq]; exact fun h => hv_ne1 (neg_inj.mp h)
        rcases hzero_nonneg (-k2) (-k3) (-k4) hprim_n (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) hq_n hne1_n hne2_n with ⟨t, ht, hst | hst⟩
        · exact ⟨t, ht, Or.inr (by rw [← hst, ← hneg_eq, neg_neg])⟩
        · exact ⟨t, ht, Or.inl (neg_inj.mp (by rw [hneg_eq]; exact hst))⟩
    · exact ⟨![1, k2, k3, k4],
        j45_kummer_box8_k1_one k2 k3 k4 hv1_bnd.1 hv1_bnd.2 hv2_bnd.1 hv2_bnd.2
        hv3_bnd.1 hv3_bnd.2 hv_q, Or.inl rfl⟩
    · exact False.elim (j45_kummer_box8_k1_odd_val 2 k2 k3 k4 (Or.inl rfl) hv_prim hv1_bnd.1
        hv1_bnd.2
        hv2_bnd.1 hv2_bnd.2 hv3_bnd.1 hv3_bnd.2 hv_q)
    · exact False.elim (j45_kummer_box8_k1_odd_val 3 k2 k3 k4 (Or.inr (Or.inl rfl)) hv_prim
        hv1_bnd.1 hv1_bnd.2
        hv2_bnd.1 hv2_bnd.2 hv3_bnd.1 hv3_bnd.2 hv_q)
    · have h4 := j45_kummer_box8_k1_four k2 k3 k4 hv_prim hv1_bnd.1 hv1_bnd.2 hv2_bnd.1 hv2_bnd.2
        hv3_bnd.1 hv3_bnd.2 hv_q
      rw [h4]
      exact ⟨![4, -7, 5, -7], by simp only [box8Sols45, Finset.mem_insert, Finset.mem_singleton,
          true_or, or_true], Or.inl rfl⟩
    · rcases j45_kummer_box8_k1_five k2 k3 k4 hv_prim hv1_bnd.1 hv1_bnd.2 hv2_bnd.1 hv2_bnd.2
          hv3_bnd.1 hv3_bnd.2 hv_q with h5 | h5 | h5
      · rw [h5]; exact ⟨![5, 1, -8, 4], by simp only [box8Sols45, Finset.mem_insert,
          Finset.mem_singleton, true_or, or_true], Or.inl rfl⟩
      · rw [h5]; exact ⟨![5, 0, 0, 4], by simp only [box8Sols45, Finset.mem_insert,
          Finset.mem_singleton, true_or, or_true], Or.inl rfl⟩
      · rw [h5]; exact ⟨![5, -1, -3, -4], by simp only [box8Sols45, Finset.mem_insert,
          Finset.mem_singleton, or_true], Or.inl rfl⟩
    · exact False.elim (j45_kummer_box8_k1_odd_val 6 k2 k3 k4 (Or.inr (Or.inr (Or.inl rfl))) hv_prim
        hv1_bnd.1 hv1_bnd.2 hv2_bnd.1 hv2_bnd.2 hv3_bnd.1 hv3_bnd.2 hv_q)
    · exact False.elim (j45_kummer_box8_k1_odd_val 7 k2 k3 k4 (Or.inr (Or.inr (Or.inr (Or.inl
        rfl)))) hv_prim
        hv1_bnd.1 hv1_bnd.2 hv2_bnd.1 hv2_bnd.2 hv3_bnd.1 hv3_bnd.2 hv_q)
    · exact False.elim (j45_kummer_box8_k1_odd_val 8 k2 k3 k4 (Or.inr (Or.inr (Or.inr (Or.inr
        rfl)))) hv_prim
        hv1_bnd.1 hv1_bnd.2 hv2_bnd.1 hv2_bnd.2 hv3_bnd.1 hv3_bnd.2 hv_q)
  intro k hk_prim hk_norm hk_q hk_ne1 hk_ne2
  by_cases hk0 : 0 ≤ k 0
  · exact hreduce k hk_prim hk_norm hk_q hk_ne1 hk_ne2 hk0
  · have hnk0 : 0 ≤ (-k) 0 := by simp only [Pi.neg_apply]; omega
    have hnk_ne1 : -k ≠ ![0, 0, 0, 1] := fun h => hk_ne2 (by rw [← neg_neg k, h])
    have hnk_ne2 : -k ≠ -![0, 0, 0, 1] := fun h => hk_ne1 (neg_inj.mp h)
    rcases hreduce (-k) ((hneg_prim k).mpr hk_prim) (by rw [hneg_norm]; exact hk_norm)
        (by rw [hneg_quartic]; exact hk_q) hnk_ne1 hnk_ne2 hnk0 with ⟨t, ht, hkt | hkt⟩
    · exact ⟨t, ht, Or.inr (by rw [← hkt, neg_neg])⟩
    · exact ⟨t, ht, Or.inl (neg_inj.mp hkt)⟩

end SingmastersConjecture
