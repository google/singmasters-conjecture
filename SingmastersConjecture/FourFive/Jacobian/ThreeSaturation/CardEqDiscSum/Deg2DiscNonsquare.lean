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
public import SingmastersConjecture.FourFive.Jacobian.LocDefs

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 1000000 in
-- Ported proof from LEMMA proof graph.
theorem j45_deg2_disc_nonsquare_card (q : ℕ) [Fact q.Prime] (h2 : (2 : ZMod q) ≠ 0)
    (d : ZMod q) (hd : ¬ IsSquare d) :
    Fintype.card { t : ZMod q × ZMod q × ZMod q × ZMod q //
      t.1 ^ 2 - 4 * t.2.1 ≠ 0 ∧ ¬ IsSquare (t.1 ^ 2 - 4 * t.2.1) ∧
      t.2.2.1 ^ 2 * t.1 + 2 * t.2.2.1 * t.2.2.2 =
        5 * t.1 ^ 4 - 15 * t.1 ^ 2 * t.2.1 - 25 * t.1 ^ 2 + 5 * t.2.1 ^ 2 + 25 * t.2.1 + 20 ∧
      t.2.2.2 ^ 2 - t.2.2.1 ^ 2 * t.2.1 =
        -5 * t.1 ^ 3 * t.2.1 + 10 * t.1 * t.2.1 ^ 2 + 25 * t.1 * t.2.1 + 25 } =
      ∑ u : ZMod q, ∑ v ∈ Finset.Icc 1 (q / 2),
        Fintype.card { c : ZMod q × ZMod q //
          c.1 ^ 2 + d * c.2 ^ 2 = (evalF45QuadMod q d u (v : ZMod q)).1 ∧
          2 * c.1 * c.2 = (evalF45QuadMod q d u (v : ZMod q)).2 } :=
by
  have hq : q.Prime := Fact.out
  have hq_ne2 : q ≠ 2 := by
    intro hq2
    apply h2
    have h0 : ((2 : ℕ) : ZMod q) = 0 := by rw [← hq2]; exact ZMod.natCast_self q
    simpa using h0
  have hq_odd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h
    · exact absurd h hq_ne2
    · exact h
  have h2half : 2 * (q / 2) = q - 1 := by omega
  have hhalf_lt : q / 2 < q := by omega
  have hrc : ringChar (ZMod q) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hq_ne2
  have hcard : Fintype.card (ZMod q) = q := ZMod.card q
  have h4 : (4 : ZMod q) ≠ 0 := by
    have h4eq : (4 : ZMod q) = 2 * 2 := by norm_num
    rw [h4eq]
    exact mul_ne_zero h2 h2
  have hd0 : d ≠ 0 := by
    intro h0
    apply hd
    rw [h0]
    exact ⟨0, by simp⟩
  have hpow_neg1 : ∀ x : ZMod q, x ≠ 0 → ¬ IsSquare x → x ^ (q / 2) = -1 := by
    intro x hx hnsq
    have hsq1 : (x ^ (q / 2)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, h2half]
      exact ZMod.pow_card_sub_one_eq_one hx
    rcases sq_eq_one_iff.mp hsq1 with h1 | hm1
    · exfalso
      apply hnsq
      rw [FiniteField.isSquare_iff hrc hx, hcard]
      exact h1
    · exact hm1
  have hd_pow : d ^ (q / 2) = -1 := hpow_neg1 d hd0 hd
  have h4_pow : (4 : ZMod q) ^ (q / 2) = 1 := by
    have h4eq : (4 : ZMod q) = 2 ^ 2 := by norm_num
    rw [h4eq, ← pow_mul, h2half]
    exact ZMod.pow_card_sub_one_eq_one h2
  have hv_ne0 : ∀ v : ℕ, v ∈ Finset.Icc 1 (q / 2) → (v : ZMod q) ≠ 0 := by
    intro v hv h0
    rw [Finset.mem_Icc] at hv
    have hdvd : q ∣ v := (ZMod.natCast_eq_zero_iff v q).mp h0
    have hle : q ≤ v := Nat.le_of_dvd (by omega) hdvd
    omega
  have hfind_v : ∀ Δ : ZMod q, Δ ≠ 0 → ¬ IsSquare Δ →
      ∃ v : ℕ, v ∈ Finset.Icc 1 (q / 2) ∧ 4 * d * (v : ZMod q) ^ 2 = Δ := by
    intro Δ hΔ hnsq
    have h4d : 4 * d ≠ 0 := mul_ne_zero h4 hd0
    have hq_ne : Δ / (4 * d) ≠ 0 := div_ne_zero hΔ h4d
    have hq_pow : (Δ / (4 * d)) ^ (q / 2) = 1 := by
      rw [div_pow, mul_pow, hpow_neg1 Δ hΔ hnsq, h4_pow, hd_pow]
      ring
    have hq_sq : IsSquare (Δ / (4 * d)) := by
      rw [FiniteField.isSquare_iff hrc hq_ne, hcard]
      exact hq_pow
    rcases hq_sq with ⟨w, hw⟩
    have hw_sq : w ^ 2 = Δ / (4 * d) := by rw [sq, ← hw]
    have hw_ne0 : w ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num)] at hw_sq
      exact hq_ne hw_sq.symm
    by_cases hle : w.val ≤ q / 2
    · refine ⟨w.val, ?_, ?_⟩
      · rw [Finset.mem_Icc]
        have hpos : 0 < w.val := by
          by_contra h0
          have hv0 : w.val = 0 := by omega
          apply hw_ne0
          exact ZMod.val_injective q (by rw [hv0, ZMod.val_zero])
        exact ⟨hpos, hle⟩
      · rw [ZMod.natCast_zmod_val, hw_sq, mul_div_cancel₀ _ h4d]
    · refine ⟨(-w).val, ?_, ?_⟩
      · rw [Finset.mem_Icc]
        have hwlt : w.val < q := ZMod.val_lt w
        have hneg : (-w).val = q - w.val := by
          rw [ZMod.neg_val]
          simp [hw_ne0]
        rw [hneg]
        omega
      · rw [ZMod.natCast_zmod_val, neg_sq, hw_sq, mul_div_cancel₀ _ h4d]
  have hv_uniq : ∀ v₁ v₂ : ℕ, v₁ ∈ Finset.Icc 1 (q / 2) → v₂ ∈ Finset.Icc 1 (q / 2) →
      (v₁ : ZMod q) ^ 2 = (v₂ : ZMod q) ^ 2 → v₁ = v₂ := by
    intro v₁ v₂ hv₁ hv₂ hsq
    rw [Finset.mem_Icc] at hv₁ hv₂
    have hfac : ((v₁ : ZMod q) - (v₂ : ZMod q)) * ((v₁ : ZMod q) + (v₂ : ZMod q)) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.mp hfac with hsub | hadd
    · have heq : (v₁ : ZMod q) = (v₂ : ZMod q) := sub_eq_zero.mp hsub
      have h1 : ((v₁ : ZMod q)).val = v₁ := ZMod.val_cast_of_lt (by omega)
      have h2' : ((v₂ : ZMod q)).val = v₂ := ZMod.val_cast_of_lt (by omega)
      rw [← h1, ← h2', heq]
    · exfalso
      have h0 : ((v₁ + v₂ : ℕ) : ZMod q) = 0 := by push_cast; exact hadd
      have hdvd : q ∣ v₁ + v₂ := (ZMod.natCast_eq_zero_iff (v₁ + v₂) q).mp h0
      have hle : q ≤ v₁ + v₂ := Nat.le_of_dvd (by omega) hdvd
      omega
  let BaseL := { p : ZMod q × ZMod q // p.1 ^ 2 - 4 * p.2 ≠ 0 ∧ ¬ IsSquare (p.1 ^ 2 - 4 * p.2) }
  let BaseR := ZMod q × { v : ℕ // v ∈ Finset.Icc 1 (q / 2) }
  have hbase_inv_ok : ∀ p : BaseR,
      let s₁ := 2 * p.1
      let s₂ := p.1 ^ 2 - d * (p.2.1 : ZMod q) ^ 2
      s₁ ^ 2 - 4 * s₂ ≠ 0 ∧ ¬ IsSquare (s₁ ^ 2 - 4 * s₂) := by
    rintro ⟨u, ⟨v, hv⟩⟩
    dsimp only
    have hvz : (v : ZMod q) ≠ 0 := hv_ne0 v hv
    have hΔeq : (2 * u) ^ 2 - 4 * (u ^ 2 - d * (v : ZMod q) ^ 2) = 4 * d * (v : ZMod q) ^ 2 := by
      ring
    rw [hΔeq]
    refine ⟨mul_ne_zero (mul_ne_zero h4 hd0) (pow_ne_zero 2 hvz), ?_⟩
    rintro ⟨r, hr⟩
    apply hd
    refine ⟨r / (2 * (v : ZMod q)), ?_⟩
    have h2vz : 2 * (v : ZMod q) ≠ 0 := mul_ne_zero h2 hvz
    field_simp [h2vz]
    linear_combination hr
  let e_base : BaseL ≃ BaseR :=
    { toFun := fun p =>
        (p.1.1 / 2, ⟨Classical.choose (hfind_v (p.1.1 ^ 2 - 4 * p.1.2) p.2.1 p.2.2),
          (Classical.choose_spec (hfind_v (p.1.1 ^ 2 - 4 * p.1.2) p.2.1 p.2.2)).1⟩)
      invFun := fun p => ⟨(2 * p.1, p.1 ^ 2 - d * (p.2.1 : ZMod q) ^ 2), hbase_inv_ok p⟩
      left_inv := fun ⟨⟨s₁, s₂⟩, hΔ, hnsq⟩ => by
        apply Subtype.ext
        set v : ℕ := Classical.choose (hfind_v (s₁ ^ 2 - 4 * s₂) hΔ hnsq)
        have hv2 : 4 * d * (v : ZMod q) ^ 2 = s₁ ^ 2 - 4 * s₂ :=
          (Classical.choose_spec (hfind_v (s₁ ^ 2 - 4 * s₂) hΔ hnsq)).2
        apply Prod.ext
        · exact mul_div_cancel₀ s₁ h2
        · change (s₁ / 2) ^ 2 - d * (v : ZMod q) ^ 2 = s₂
          field_simp [h2]
          linear_combination -hv2
      right_inv := fun ⟨u, ⟨v, hv⟩⟩ => by
        have hΔeq : (2 * u) ^ 2 - 4 * (u ^ 2 - d * (v : ZMod q) ^ 2) = 4 * d * (v : ZMod q) ^ 2 :=
            by ring
        have hok := hbase_inv_ok (u, ⟨v, hv⟩)
        dsimp only at hok
        have hspec := Classical.choose_spec (hfind_v _ hok.1 hok.2)
        have hv'_sq : ((Classical.choose (hfind_v _ hok.1 hok.2) : ℕ) : ZMod q) ^ 2 =
            (v : ZMod q) ^ 2 := by
          apply mul_left_cancel₀ (mul_ne_zero h4 hd0)
          exact hspec.2.trans hΔeq
        have hv'_eq := hv_uniq _ v hspec.1 hv hv'_sq
        exact Prod.ext (mul_div_cancel_left₀ u h2) (Subtype.ext hv'_eq) }
  have hring1 : ∀ (u v b₁ b₀ : ZMod q),
      (evalF45QuadMod q d u v).1 - ((b₁ * u + b₀) ^ 2 + d * (b₁ * v) ^ 2) =
        ((5 * (2 * u) ^ 4 - 15 * (2 * u) ^ 2 * (u ^ 2 - d * v ^ 2) - 25 * (2 * u) ^ 2 +
            5 * (u ^ 2 - d * v ^ 2) ^ 2 + 25 * (u ^ 2 - d * v ^ 2) + 20) -
          (b₁ ^ 2 * (2 * u) + 2 * b₁ * b₀)) * u +
        ((-5 * (2 * u) ^ 3 * (u ^ 2 - d * v ^ 2) + 10 * (2 * u) * (u ^ 2 - d * v ^ 2) ^ 2 +
            25 * (2 * u) * (u ^ 2 - d * v ^ 2) + 25) -
          (b₀ ^ 2 - b₁ ^ 2 * (u ^ 2 - d * v ^ 2))) := by
    intro u v b₁ b₀; simp only [evalF45QuadMod, quadMul45]; ring
  have hring2 : ∀ (u v b₁ b₀ : ZMod q),
      (evalF45QuadMod q d u v).2 - 2 * (b₁ * u + b₀) * (b₁ * v) =
        ((5 * (2 * u) ^ 4 - 15 * (2 * u) ^ 2 * (u ^ 2 - d * v ^ 2) - 25 * (2 * u) ^ 2 +
            5 * (u ^ 2 - d * v ^ 2) ^ 2 + 25 * (u ^ 2 - d * v ^ 2) + 20) -
          (b₁ ^ 2 * (2 * u) + 2 * b₁ * b₀)) * v := by
    intro u v b₁ b₀; simp only [evalF45QuadMod, quadMul45]; ring
  let FibL (s₁ s₂ : ZMod q) := { b : ZMod q × ZMod q //
    b.1 ^ 2 * s₁ + 2 * b.1 * b.2 =
      5 * s₁ ^ 4 - 15 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ + 20 ∧
    b.2 ^ 2 - b.1 ^ 2 * s₂ =
      -5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25 }
  let FibR (u v : ZMod q) := { c : ZMod q × ZMod q //
    c.1 ^ 2 + d * c.2 ^ 2 = (evalF45QuadMod q d u v).1 ∧
    2 * c.1 * c.2 = (evalF45QuadMod q d u v).2 }
  have e_fib : ∀ (u v : ZMod q), v ≠ 0 → FibL (2 * u) (u ^ 2 - d * v ^ 2) ≃ FibR u v := by
    intro u v hv
    refine
      { toFun := fun ⟨⟨b₁, b₀⟩, h1, h2'⟩ => ⟨(b₁ * u + b₀, b₁ * v), ?_, ?_⟩
        invFun := fun ⟨⟨c₀, c₁⟩, h1, h2'⟩ => ⟨(c₁ / v, c₀ - u * (c₁ / v)), ?_, ?_⟩
        left_inv := fun ⟨⟨b₁, b₀⟩, _,
          _⟩ => Subtype.ext (Prod.ext (by dsimp only; exact mul_div_cancel_right₀ b₁ hv)
          (by dsimp only; rw [mul_div_cancel_right₀ b₁ hv]; ring))
        right_inv := fun ⟨⟨c₀, c₁⟩, _, _⟩ =>
          Subtype.ext (Prod.ext (by dsimp only; ring)
            (by dsimp only; exact div_mul_cancel₀ c₁ hv)) }
    · have hr1 := hring1 u v b₁ b₀
      dsimp only at h1 h2'
      linear_combination -hr1 + u * h1 + h2'
    · have hr2 := hring2 u v b₁ b₀
      dsimp only at h1
      linear_combination -hr2 + v * h1
    · have hr2 := hring2 u v (c₁ / v) (c₀ - u * (c₁ / v))
      have hc0 : (c₁ / v) * u + (c₀ - u * (c₁ / v)) = c₀ := by ring
      have hc1 : (c₁ / v) * v = c₁ := div_mul_cancel₀ c₁ hv
      dsimp only at h2'
      rw [hc0, hc1, h2', sub_self] at hr2
      have h0 := (mul_eq_zero.mp hr2.symm).resolve_right hv
      exact (sub_eq_zero.mp h0).symm
    · have hr2 := hring2 u v (c₁ / v) (c₀ - u * (c₁ / v))
      have hr1 := hring1 u v (c₁ / v) (c₀ - u * (c₁ / v))
      have hc0 : (c₁ / v) * u + (c₀ - u * (c₁ / v)) = c₀ := by ring
      have hc1 : (c₁ / v) * v = c₁ := div_mul_cancel₀ c₁ hv
      dsimp only at h1 h2'
      rw [hc0, hc1, h2', sub_self] at hr2
      have h0 := (mul_eq_zero.mp hr2.symm).resolve_right hv
      rw [hc0, hc1, h1, sub_self, h0, zero_mul, zero_add] at hr1
      exact (sub_eq_zero.mp hr1.symm).symm
  let LHS := { t : ZMod q × ZMod q × ZMod q × ZMod q //
    t.1 ^ 2 - 4 * t.2.1 ≠ 0 ∧ ¬ IsSquare (t.1 ^ 2 - 4 * t.2.1) ∧
    t.2.2.1 ^ 2 * t.1 + 2 * t.2.2.1 * t.2.2.2 =
      5 * t.1 ^ 4 - 15 * t.1 ^ 2 * t.2.1 - 25 * t.1 ^ 2 + 5 * t.2.1 ^ 2 + 25 * t.2.1 + 20 ∧
    t.2.2.2 ^ 2 - t.2.2.1 ^ 2 * t.2.1 =
      -5 * t.1 ^ 3 * t.2.1 + 10 * t.1 * t.2.1 ^ 2 + 25 * t.1 * t.2.1 + 25 }
  have e_split : LHS ≃ Σ p : BaseL, FibL p.1.1 p.1.2 :=
    { toFun := fun ⟨⟨s₁, s₂, b₁, b₀⟩, h1, h2', h3, h4'⟩ => ⟨⟨(s₁, s₂), h1, h2'⟩, ⟨(b₁, b₀), h3,
      h4'⟩⟩
      invFun := fun ⟨⟨⟨s₁, s₂⟩, h1, h2'⟩, ⟨⟨b₁, b₀⟩, h3, h4'⟩⟩ => ⟨(s₁, s₂, b₁, b₀), h1, h2', h3,
        h4'⟩
      left_inv := fun ⟨⟨_, _, _, _⟩, _, _, _, _⟩ => rfl
      right_inv := fun ⟨⟨⟨_, _⟩, _, _⟩, ⟨⟨_, _⟩, _, _⟩⟩ => rfl }
  have e_sigma : (Σ p : BaseR, FibL (e_base.symm p).1.1 (e_base.symm p).1.2) ≃
      (Σ p : BaseL, FibL p.1.1 p.1.2) :=
    @Equiv.sigmaCongrLeft BaseR BaseL (fun p => FibL p.1.1 p.1.2) e_base.symm
  have e_fibs : (Σ p : BaseR, FibL (e_base.symm p).1.1 (e_base.symm p).1.2) ≃
      (Σ p : BaseR, FibR p.1 (p.2.1 : ZMod q)) :=
    Equiv.sigmaCongrRight (fun p => e_fib p.1 (p.2.1 : ZMod q) (hv_ne0 p.2.1 p.2.2))
  have e_all : LHS ≃ Σ p : BaseR, FibR p.1 (p.2.1 : ZMod q) :=
    (e_split.trans e_sigma.symm).trans e_fibs
  have hcard1 : Fintype.card LHS = Fintype.card (Σ p : BaseR, FibR p.1 (p.2.1 : ZMod q)) :=
    Fintype.card_congr e_all
  have hcard2 : Fintype.card (Σ p : BaseR, FibR p.1 (p.2.1 : ZMod q)) =
      ∑ p : BaseR, Fintype.card (FibR p.1 (p.2.1 : ZMod q)) := Fintype.card_sigma
  have hcard3 : (∑ p : BaseR, Fintype.card (FibR p.1 (p.2.1 : ZMod q))) =
      ∑ u : ZMod q, ∑ v ∈ Finset.Icc 1 (q / 2), Fintype.card (FibR u (v : ZMod q)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact Finset.sum_attach (Finset.Icc 1 (q / 2)) (fun v => Fintype.card (FibR u (v : ZMod q)))
  exact hcard1.trans (hcard2.trans hcard3)

end SingmastersConjecture
