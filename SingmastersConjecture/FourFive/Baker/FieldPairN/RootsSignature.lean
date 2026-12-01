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
public import SingmastersConjecture.FourFive.Baker.FieldPairN.Defs

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 2000000 in
-- Ported quintic root isolation and complex enclosure proof require >200k heartbeats
theorem f45_roots_signature_and_enclosures [Fact (Irreducible (polyGs45 ℚ))] :
    NumberField.InfinitePlace.nrRealPlaces F45 = 2 ∧
    NumberField.InfinitePlace.nrComplexPlaces F45 = 4 ∧
    (∃ s₁ s₂ : ℝ,
      (polyGs45 ℝ).IsRoot s₁ ∧
      (polyGs45 ℝ).IsRoot s₂ ∧
      (3359 : ℝ) / 1000 < s₁ ∧ s₁ < (3360 : ℝ) / 1000 ∧
      -(1207 : ℝ) / 1000 < s₂ ∧ s₂ < -(1206 : ℝ) / 1000 ∧
      (∀ s : ℝ, (polyGs45 ℝ).IsRoot s → s = s₁ ∨ s = s₂) ∧
      (634 : ℝ) / 10000 < Polynomial.aeval s₁ p45Poly - s₁ ^ 2 / 4 ∧
      Polynomial.aeval s₁ p45Poly - s₁ ^ 2 / 4 < (646 : ℝ) / 10000 ∧
      (4316 : ℝ) / 10000 < Polynomial.aeval s₂ p45Poly - s₂ ^ 2 / 4 ∧
      Polynomial.aeval s₂ p45Poly - s₂ ^ 2 / 4 < (4432 : ℝ) / 10000 ∧
      s₂ ^ 3 + 2 * s₁ * s₂ ^ 2 +
        (2 * s₁ ^ 2 - Polynomial.aeval s₁ p45Poly - 5) * s₂ +
        s₁ * Polynomial.aeval s₁ p45Poly = 0) ∧
    (∀ τ : F45 →+* ℂ,
      ∃ ζ₁ ζ₂ : ℂ,
        (polyF45 ℂ).IsRoot ζ₁ ∧ (polyF45 ℂ).IsRoot ζ₂ ∧
        τ s45 = ζ₁ + ζ₂ ∧ τ p45 = ζ₁ * ζ₂ ∧
        ‖ζ₁‖ < (216 : ℝ) / 100 ∧ ‖ζ₂‖ < (216 : ℝ) / 100 ∧
        (1 : ℝ) / 4 < ‖ζ₁ - ζ₂‖ ^ 2 ∧ ‖ζ₁ - ζ₂‖ ^ 2 < 20) ∧
    (∀ r : ℤ, r ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) →
      Algebra.norm ℚ (alpha45 r) = 625) :=
by
  have hne_im : ∀ a b : ℂ, a.im ≠ b.im → a ≠ b := fun _ _ h he => h (congrArg Complex.im he)
  have hP1 : ∃ (ρ₀ : ℝ) (ρ₁ ρ₃ : ℂ), 0 < ρ₁.im ∧ 0 < ρ₃.im ∧ ρ₁ ≠ ρ₃ ∧ polyF45 ℂ =
      (Polynomial.X - Polynomial.C (ρ₀ : ℂ)) * (Polynomial.X - Polynomial.C ρ₁) *
      (Polynomial.X - Polynomial.C (starRingEnd ℂ ρ₁)) * (Polynomial.X - Polynomial.C ρ₃) *
      (Polynomial.X - Polynomial.C (starRingEnd ℂ ρ₃)) := by
    classical
    have hF_C_monic : (polyF45 ℂ).Monic :=
      (show polyF45 ℂ = Polynomial.X ^ 5 + (-5 * Polynomial.X ^ 3 + 4 * Polynomial.X + 5) by
        simp [polyF45]; ring) ▸ Polynomial.monic_X_pow_add (by compute_degree!)
    have hF_C_deg : (polyF45 ℂ).natDegree = 5 := by simp only [polyF45]; compute_degree!
    have hF_C_sep : (polyF45 ℂ).Separable := by
      have hderiv : Polynomial.derivative (polyF45 ℂ) =
          5 * Polynomial.X ^ 4 - 15 * Polynomial.X ^ 2 + 4 := by
        simp only [polyF45, Polynomial.derivative_add, Polynomial.derivative_sub,
          Polynomial.derivative_mul, Polynomial.derivative_X_pow, Polynomial.derivative_X,
          Polynomial.derivative_ofNat, Nat.cast_ofNat, map_ofNat]; ring
      let cInv : Polynomial ℂ := Polynomial.C ((2867578 : ℂ)⁻¹)
      let pA : Polynomial ℂ := (1022 * Polynomial.X - 1125) *
        (98 * (-5) - (70 * Polynomial.X + 125) * (-5 * Polynomial.X)) - 154541 * (-5 * Polynomial.X)
      let pB : Polynomial ℂ := (1022 * Polynomial.X - 1125) *
        (98 * Polynomial.X - (70 * Polynomial.X + 125) * (Polynomial.X ^ 2 - 2)) -
        154541 * (Polynomial.X ^ 2 - 2)
      refine ⟨cInv * pA, cInv * pB, ?_⟩
      have hpoly : pA * polyF45 ℂ + pB * Polynomial.derivative (polyF45 ℂ) =
          Polynomial.C 2867578 := by
        rw [hderiv]; dsimp [pA, pB, polyF45]; simp only [map_ofNat]; ring
      rw [show cInv * pA * polyF45 ℂ + cInv * pB * Polynomial.derivative (polyF45 ℂ) =
        cInv * (pA * polyF45 ℂ + pB * Polynomial.derivative (polyF45 ℂ)) by ring, hpoly,
        ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
    have hF_C_nodup : (polyF45 ℂ).roots.Nodup := Polynomial.nodup_roots hF_C_sep
    have hF_C_roots_card : (polyF45 ℂ).roots.card = 5 := by
      have := (IsAlgClosed.splits (polyF45 ℂ)).natDegree_eq_card_roots; omega
    let S : Finset ℂ := (polyF45 ℂ).roots.toFinset
    have hS_card : S.card = 5 := by
      dsimp [S]; rw [Multiset.toFinset_card_of_nodup hF_C_nodup, hF_C_roots_card]
    have hS_mem : ∀ z, z ∈ S ↔ (polyF45 ℂ).IsRoot z := fun z => by
      simp [S, Polynomial.mem_roots hF_C_monic.ne_zero]
    have hS_prod : ∏ a ∈ S, (Polynomial.X - Polynomial.C a) = polyF45 ℂ := by
      dsimp [S, Finset.prod]; rw [Multiset.dedup_eq_self.mpr hF_C_nodup]
      exact Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hF_C_monic (by omega)
    have hF_R_eval : ∀ x : ℝ, (polyF45 ℝ).eval x = x * (x ^ 2 - 1) * (x ^ 2 - 4) + 5 := fun _ => by
      simp [polyF45]; ring
    have hF_R_pos_ge_m2 : ∀ x : ℝ, -2 ≤ x → 0 < (polyF45 ℝ).eval x := fun x hx => by
      rw [hF_R_eval]
      by_cases h2 : 2 ≤ x
      · linarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ x) (by nlinarith : 0 ≤ x ^ 2 - 1))
          (by nlinarith : 0 ≤ x ^ 2 - 4)]
      · by_cases h1 : 1 ≤ x
        · linarith [sq_nonneg (x ^ 2 - 5 / 2), mul_nonneg (by linarith : 0 ≤ 2 - x)
            (mul_nonneg (by nlinarith : 0 ≤ x ^ 2 - 1) (by nlinarith : 0 ≤ 4 - x ^ 2))]
        · by_cases h0 : 0 ≤ x
          · linarith [mul_nonneg h0
              (mul_nonneg (by nlinarith : 0 ≤ 1 - x ^ 2) (by nlinarith : 0 ≤ 4 - x ^ 2))]
          · by_cases hm1 : -1 ≤ x
            · linarith [mul_nonneg (sq_nonneg x) (by nlinarith : 0 ≤ 5 - x ^ 2),
                mul_nonneg (by linarith : 0 ≤ 1 + x)
                  (mul_nonneg (by nlinarith : 0 ≤ 1 - x ^ 2) (by nlinarith : 0 ≤ 4 - x ^ 2))]
            · linarith [mul_nonneg (by linarith : 0 ≤ -x)
                (mul_nonneg (by nlinarith : 0 ≤ x ^ 2 - 1) (by nlinarith : 0 ≤ 4 - x ^ 2))]
    have hF_R_strictMono : ∀ a b : ℝ, a < b → b ≤ -2 →
        (polyF45 ℝ).eval a < (polyF45 ℝ).eval b := fun a b hab hb => by
      have ha2 : 4 ≤ a ^ 2 := by nlinarith
      have hb2 : 4 ≤ b ^ 2 := by nlinarith
      have hab4 : 4 ≤ b * a := by nlinarith
      rw [hF_R_eval, hF_R_eval]; linarith [mul_pos (sub_pos.mpr hab) (by nlinarith :
        0 < b ^ 2 * (b ^ 2 - 4) + a ^ 2 * (a ^ 2 - 4) +
          ((b ^ 2 - 1) * (a ^ 2 - 1) - 1) + b * a * (b ^ 2 + a ^ 2 - 5) + 4)]
    rcases intermediate_value_Icc (by norm_num : (-3 : ℝ) ≤ -2) (polyF45 ℝ).continuous.continuousOn
        (⟨by rw [hF_R_eval]; norm_num, by rw [hF_R_eval]; norm_num⟩ :
          (0 : ℝ) ∈ Set.Icc ((polyF45 ℝ).eval (-3)) ((polyF45 ℝ).eval (-2))) with ⟨ρ₀, _, hρ0_root⟩
    have hF_R_uniq : ∀ x : ℝ, (polyF45 ℝ).eval x = 0 → x = ρ₀ := fun x hx => by
      have hx_lt : x < -2 := by_contra fun hge => by linarith [hx, hF_R_pos_ge_m2 x (not_lt.mp hge)]
      have hρ0_lt : ρ₀ < -2 := by_contra fun hge => by
        linarith [hρ0_root, hF_R_pos_ge_m2 ρ₀ (not_lt.mp hge)]
      rcases lt_trichotomy x ρ₀ with hlt | rfl | hgt
      · linarith [hx, hρ0_root, hF_R_strictMono x ρ₀ hlt hρ0_lt.le]
      · rfl
      · linarith [hx, hρ0_root, hF_R_strictMono ρ₀ x hgt hx_lt.le]
    have hmapF_RC : (polyF45 ℝ).map (algebraMap ℝ ℂ) = polyF45 ℂ := by simp [polyF45]
    have hF_eval_ofReal : ∀ r : ℝ, (polyF45 ℂ).eval (r : ℂ) = (↑((polyF45 ℝ).eval r) : ℂ) :=
      fun r => by rw [hF_R_eval]; push_cast; simp [polyF45]; ring
    have hS_conj : ∀ z : ℂ, z ∈ S ↔ starRingEnd ℂ z ∈ S := fun z => by
      rw [hS_mem, hS_mem, Polynomial.IsRoot.def, Polynomial.IsRoot.def, ← hmapF_RC,
        Polynomial.eval_map, Polynomial.eval_map, ← Polynomial.aeval_def, ← Polynomial.aeval_def]
      exact ⟨fun h => by rw [Polynomial.aeval_conj, h, map_zero], fun h => by
        have h' := congrArg (starRingEnd ℂ) h
        rwa [Polynomial.aeval_conj, Complex.conj_conj, map_zero] at h'⟩
    let SR := S.filter fun z : ℂ => z.im = 0
    let SP := S.filter fun z : ℂ => 0 < z.im; let SM := S.filter fun z : ℂ => z.im < 0
    have hSR_eq : SR = {(ρ₀ : ℂ)} := by
      ext z; simp only [SR, Finset.mem_filter, Finset.mem_singleton, hS_mem, Polynomial.IsRoot.def]
      refine ⟨fun ⟨hz, him⟩ => ?_, by rintro rfl; exact ⟨by
        rw [hF_eval_ofReal, show (polyF45 ℝ).eval ρ₀ = 0 from hρ0_root, Complex.ofReal_zero], rfl⟩⟩
      have hz_re : (z.re : ℂ) = z := Complex.ext rfl (by simp [him])
      rw [← hz_re, hF_R_uniq z.re (Complex.ofReal_injective (by
        rw [← hF_eval_ofReal, hz_re, hz]; simp))]
    have hSM_eq : SM = SP.image (starRingEnd ℂ) := by
      ext z; simp only [SM, SP, Finset.mem_filter, Finset.mem_image]
      exact ⟨fun ⟨hz, _⟩ => ⟨starRingEnd ℂ z, ⟨(hS_conj z).mp hz, by simp; linarith⟩,
        Complex.conj_conj z⟩,
        by rintro ⟨w, ⟨hw, _⟩, rfl⟩; exact ⟨(hS_conj w).mp hw, by simp; linarith⟩⟩
    have hS_union : S = SR ∪ (SP ∪ SM) := by
      ext z; simp only [SR, SP, SM, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hz => by rcases lt_trichotomy z.im 0 with h | h | h <;> tauto,
        by rintro (⟨hz, _⟩ | ⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz⟩
    have hdisj1 : Disjoint SP SM := Finset.disjoint_left.mpr fun z h1 h2 => by
      simp only [SP, SM, Finset.mem_filter] at h1 h2; linarith [h1.2, h2.2]
    have hdisj2 : Disjoint SR (SP ∪ SM) := Finset.disjoint_left.mpr fun z h1 h2 => by
      simp only [SR, SP, SM, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith [h1.2, h]
    have hSP_card : SP.card = 2 := by
      have hc := hS_card
      rw [hS_union, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
        hSR_eq, Finset.card_singleton, hSM_eq,
        Finset.card_image_of_injective _ (RingHom.injective (starRingEnd ℂ))] at hc; omega
    rcases Finset.card_eq_two.mp hSP_card with ⟨ρ₁, ρ₃, hρ13, hSP_eq⟩
    have hρ1_im : 0 < ρ₁.im := (Finset.mem_filter.mp (by rw [hSP_eq]; simp : ρ₁ ∈ SP)).2
    have hρ3_im : 0 < ρ₃.im := (Finset.mem_filter.mp (by rw [hSP_eq]; simp : ρ₃ ∈ SP)).2
    have hS_five : S = {(ρ₀ : ℂ), ρ₁, starRingEnd ℂ ρ₁, ρ₃, starRingEnd ℂ ρ₃} := by
      rw [hS_union, hSR_eq, hSP_eq, hSM_eq, hSP_eq, Finset.image_insert, Finset.image_singleton]
      ext; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    refine ⟨ρ₀, ρ₁, ρ₃, hρ1_im, hρ3_im, hρ13, ?_⟩; rw [← hS_prod, hS_five]
    have hne {a b : ℂ} : a.im ≠ b.im → a ≠ b := hne_im a b
    rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact
        ⟨hne (by simp; linarith), hne (by simp; linarith), hne (by simp; linarith),
          hne (by simp; linarith)⟩),
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact
        ⟨hne (by simp; linarith), hρ13, hne (by simp; linarith)⟩),
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact
        ⟨hne (by simp; linarith), fun h => hρ13 ((starRingEnd ℂ).injective h)⟩),
      Finset.prod_pair (hne (by simp; linarith))]; simp only [mul_assoc]
  rcases hP1 with ⟨ρ₀, ρ₁, ρ₃, hρ1_im, hρ3_im, hρ13_ne, hF_fac⟩
  let ρ : Fin 5 → ℂ := ![(ρ₀ : ℂ), ρ₁, starRingEnd ℂ ρ₁, ρ₃, starRingEnd ℂ ρ₃]
  have hρ_inj : Function.Injective ρ := fun i j hij => by
    fin_cases i <;> fin_cases j <;> dsimp [ρ] at hij
    all_goals first | rfl | exact absurd hij hρ13_ne | exact absurd hij.symm hρ13_ne |
      exact absurd ((starRingEnd ℂ).injective hij) hρ13_ne |
      exact absurd ((starRingEnd ℂ).injective hij.symm) hρ13_ne |
      exact absurd (congrArg Complex.im hij) (by simp; linarith)
  have hF_prod : polyF45 ℂ = ∏ i : Fin 5, (Polynomial.X - Polynomial.C (ρ i)) := by
    rw [Fin.prod_univ_five]; simpa [ρ] using hF_fac
  have hρ_root (i : Fin 5) : (polyF45 ℂ).IsRoot (ρ i) := by
    rw [Polynomial.IsRoot.def, hF_prod, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hp45_eval {K : Type} [Field K] [CharZero K] (s : K) :
      Polynomial.aeval s p45Poly = (-1 / 25 : K) * s ^ 7 + (14 / 25 : K) * s ^ 5 -
        (49 / 25 : K) * s ^ 3 + (13 / 5 : K) * s ^ 2 + (36 / 25 : K) * s - 17 / 5 := by
    simp [p45Poly, Algebra.smul_def]
  have hmapGs_C : (polyGs45 ℚ).map (algebraMap ℚ ℂ) = polyGs45 ℂ := polyGs45_map _
  have hcard_embs : Fintype.card (F45 →+* ℂ) = 10 := by
    rw [NumberField.Embeddings.card F45 ℂ, finrank_F45]
  have hP2 : ∃ e : {p : Fin 5 × Fin 5 // p.1 < p.2} ≃ (F45 →+* ℂ),
      ∀ p, e p s45 = ρ p.1.1 + ρ p.1.2 ∧ e p p45 = ρ p.1.1 * ρ p.1.2 := by
    clear hF_fac hρ1_im hρ3_im hρ13_ne
    let Q1 : ℂ → ℂ → Polynomial ℂ := fun s p =>
      Polynomial.X ^ 3 + Polynomial.C s * Polynomial.X ^ 2 +
      Polynomial.C (s ^ 2 - p - 5) * Polynomial.X + Polynomial.C (s ^ 3 - (2 * p + 5) * s)
    let Ap : ℂ → ℂ → ℂ := fun s p => p ^ 2 + (5 - 3 * s ^ 2) * p + (s ^ 4 - 5 * s ^ 2 + 4)
    let Bp : ℂ → ℂ → ℂ := fun s p => 2 * s * p ^ 2 + (5 * s - s ^ 3) * p + 5
    let Dp : ℂ → ℂ := fun s => 5 * s * (s ^ 2 - 1)
    let Np : ℂ → ℂ := fun s => 2 * s ^ 5 - 10 * s ^ 3 + 8 * s - 5
    let Vp : ℂ → ℂ → ℂ := fun s p => -(Dp s * p + Np s + Dp s * (5 - 3 * s ^ 2))
    let Up : ℂ → ℂ → ℂ := fun s p => Dp s ^ 2 - 2 * s * Vp s p
    have hid1 : ∀ s p : ℂ, polyF45 ℂ = (Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X +
        Polynomial.C p) * Q1 s p + Polynomial.C (Ap s p) * Polynomial.X + Polynomial.C (Bp s p) :=
      fun _ _ => by
        simp only [polyF45, Q1, Ap, Bp, map_add, map_sub, map_mul, map_pow, map_ofNat]; ring
    have hid2 : ∀ s p : ℂ, 2 * s * Ap s p - Bp s p = Np s - Dp s * p := fun _ _ => by
      dsimp [Ap, Bp, Dp, Np]; ring
    have hgsC_eval : ∀ s : ℂ, (polyGs45 ℂ).eval s = s ^ 10 - 15 * s ^ 8 + 63 * s ^ 6 - 55 * s ^ 5 -
        85 * s ^ 4 + 100 * s ^ 3 + 36 * s ^ 2 - 45 * s - 25 := fun _ => by
      simp [polyGs45]
    have hid3 : ∀ s p : ℂ, Up s p * Ap s p + Vp s p * Bp s p = -(polyGs45 ℂ).eval s := fun _ _ => by
      rw [hgsC_eval]; dsimp only [Up, Vp, Ap, Bp, Dp, Np]; ring
    have hid4 : ∀ s : ℂ, Dp s * Polynomial.aeval s p45Poly - Np s =
        -(1 / 5 : ℂ) * (polyGs45 ℂ).eval s := fun s => by
      rw [hp45_eval, hgsC_eval]; dsimp only [Dp, Np]; ring
    have hD_ne : ∀ s : ℂ, (polyGs45 ℂ).eval s = 0 → Dp s ≠ 0 := fun s hs => by
      have hbad : ∀ c : ℂ, (polyGs45 ℂ).eval c ≠ 0 → s ≠ c := fun c hc h => hc (h ▸ hs)
      rw [show Dp s = 5 * s * (s - 1) * (s + 1) by dsimp [Dp]; ring]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (hbad 0 (by rw [hgsC_eval]; norm_num)))
        (sub_ne_zero.mpr (hbad 1 (by rw [hgsC_eval]; norm_num))))
        fun h0 => hbad (-1) (by rw [hgsC_eval]; norm_num) (by linear_combination h0)
    have hpair_props : ∀ p : {p : Fin 5 × Fin 5 // p.1 < p.2},
        (polyGs45 ℂ).eval (ρ p.1.1 + ρ p.1.2) = 0 ∧
        Polynomial.aeval (ρ p.1.1 + ρ p.1.2) p45Poly = ρ p.1.1 * ρ p.1.2 := by
      rintro ⟨⟨i, j⟩, hij⟩; set s := ρ i + ρ j; set pr := ρ i * ρ j
      have hev : ∀ k : Fin 5, ρ k ^ 2 - s * ρ k + pr = 0 → Ap s pr * ρ k + Bp s pr = 0 :=
        fun k hqk => by
          have h1 := congrArg (Polynomial.eval (ρ k)) (hid1 s pr); rw [(hρ_root k).eq_zero] at h1
          simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h1
          linear_combination -h1 - (Q1 s pr).eval (ρ k) * hqk
      have hev_i := hev i (by dsimp [s, pr]; ring); have hev_j := hev j (by dsimp [s, pr]; ring)
      have hA0 : Ap s pr = 0 := (mul_eq_zero.mp (by linear_combination hev_i - hev_j :
        Ap s pr * (ρ i - ρ j) = 0)).resolve_right (sub_ne_zero.mpr fun h => hij.ne (hρ_inj h))
      have hB0 : Bp s pr = 0 := by linear_combination hev_i - ρ i * hA0
      have hgs0 : (polyGs45 ℂ).eval s = 0 := by
        have h3 := hid3 s pr; rw [hA0, hB0] at h3; linear_combination h3
      have h2 := hid2 s pr; rw [hA0, hB0] at h2; have h4 := hid4 s; rw [hgs0] at h4
      exact ⟨hgs0, sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h4 - h2 :
        Dp s * (Polynomial.aeval s p45Poly - pr) = 0)).resolve_left (hD_ne s hgs0))⟩
    let Φ : {p : Fin 5 × Fin 5 // p.1 < p.2} → (F45 →+* ℂ) := fun p => AdjoinRoot.lift
      (algebraMap ℚ ℂ) (ρ p.1.1 + ρ p.1.2)
      (by rw [← Polynomial.eval_map, hmapGs_C]; exact (hpair_props p).1)
    have hΦ_s : ∀ p, Φ p s45 = ρ p.1.1 + ρ p.1.2 := fun _ => AdjoinRoot.lift_root _
    have hΦ_p : ∀ p, Φ p p45 = ρ p.1.1 * ρ p.1.2 := fun p => by
      simp only [p45, Polynomial.aeval_def, Polynomial.hom_eval₂, hΦ_s p]
      exact (congrArg (fun f => Polynomial.eval₂ f (ρ p.1.1 + ρ p.1.2) p45Poly)
        (RingHom.ext_rat _ _)).trans (hpair_props p).2
    have hΦ_surj : Function.Surjective Φ := fun τ => by
      set s := τ s45; set pr := τ p45
      have hpr_eq : pr = Polynomial.aeval s p45Poly := by
        simp only [pr, p45, Polynomial.aeval_def, Polynomial.hom_eval₂, s]
        exact congrArg (fun f => Polynomial.eval₂ f s p45Poly) (RingHom.ext_rat _ _)
      have hgs0 : (polyGs45 ℂ).eval s = 0 := by
        rw [← hmapGs_C, Polynomial.eval_map, ← RingHom.ext_rat (τ.comp (algebraMap ℚ F45))
          (algebraMap ℚ ℂ), ← Polynomial.hom_eval₂]
        exact (congrArg τ (AdjoinRoot.eval₂_root (polyGs45 ℚ))).trans (map_zero τ)
      have hDN : Dp s * pr = Np s := by
        have h4 := hid4 s; rw [← hpr_eq, hgs0] at h4; linear_combination h4
      have hBA : Bp s pr = 2 * s * Ap s pr := by have h2 := hid2 s pr; linear_combination -h2 + hDN
      have hA0 : Ap s pr = 0 := by
        have h3 := hid3 s pr; rw [hgs0, hBA] at h3
        exact (mul_eq_zero.mp (by dsimp [Up] at h3; linear_combination h3 :
          Dp s ^ 2 * Ap s pr = 0)).resolve_left (pow_ne_zero 2 (hD_ne s hgs0))
      have hB0 : Bp s pr = 0 := by rw [hBA, hA0, mul_zero]
      let q : Polynomial ℂ := Polynomial.X ^ 2 + (-Polynomial.C s * Polynomial.X + Polynomial.C pr)
      have hF_q : polyF45 ℂ = q * Q1 s pr := by
        have h1 := hid1 s pr; rw [hA0, hB0, map_zero, zero_mul, add_zero, add_zero] at h1
        simpa [q, sub_eq_add_neg, add_assoc] using h1
      have hq_monic : q.Monic := Polynomial.monic_X_pow_add (by compute_degree!)
      have hq_deg : q.natDegree = 2 := by dsimp [q]; compute_degree!
      rcases Multiset.card_eq_two.mp
          ((IsAlgClosed.splits q).natDegree_eq_card_roots.symm.trans hq_deg) with
        ⟨ζ₁, ζ₂, hq_roots⟩
      have hq_fac : q = (Polynomial.X - Polynomial.C ζ₁) * (Polynomial.X - Polynomial.C ζ₂) := by
        have hpm := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hq_monic
          (IsAlgClosed.splits q).natDegree_eq_card_roots.symm
        rw [hq_roots] at hpm; simpa using hpm.symm
      have h1 := congrArg (fun P : Polynomial ℂ => P.coeff 1) hq_fac
      rw [show (Polynomial.X - Polynomial.C ζ₁) * (Polynomial.X - Polynomial.C ζ₂) =
          Polynomial.X ^ 2 + Polynomial.C (-(ζ₁ + ζ₂)) * Polynomial.X +
            Polynomial.C (ζ₁ * ζ₂) by simp; ring] at h1
      simp only [q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h1; norm_num at h1
      have hζ_sum : ζ₁ + ζ₂ = s := by linear_combination h1
      have hF_fac2 : (Polynomial.X - Polynomial.C ζ₁) *
          ((Polynomial.X - Polynomial.C ζ₂) * Q1 s pr) =
          ∏ k : Fin 5, (Polynomial.X - Polynomial.C (ρ k)) := by
        rw [← hF_prod, hF_q, hq_fac, mul_assoc]
      have hmem {ζ : ℂ} {S : Finset (Fin 5)} {R : Polynomial ℂ}
          (h : (Polynomial.X - Polynomial.C ζ) * R = ∏ k ∈ S, (Polynomial.X - Polynomial.C (ρ k))) :
          ∃ i ∈ S, ζ = ρ i := by
        have h0 := congrArg (Polynomial.eval ζ) h
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          sub_self, zero_mul, Polynomial.eval_prod] at h0
        rcases Finset.prod_eq_zero_iff.mp h0.symm with ⟨i, hi, he⟩; exact ⟨i, hi, sub_eq_zero.mp he⟩
      rcases hmem hF_fac2 with ⟨i, _, rfl⟩
      rcases hmem (show (Polynomial.X - Polynomial.C ζ₂) * Q1 s pr =
          ∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (ρ k)) by
        rw [(Finset.mul_prod_erase Finset.univ (fun k => Polynomial.X - Polynomial.C (ρ k))
          (Finset.mem_univ i)).symm] at hF_fac2
        exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (ρ i)) hF_fac2) with ⟨j, hj, rfl⟩
      rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with h | h
      · exact ⟨⟨(j, i), h⟩, AdjoinRoot.ringHom_ext (RingHom.ext_rat _ _)
          (by change Φ ⟨(j, i), h⟩ s45 = τ s45; rw [hΦ_s, add_comm, hζ_sum])⟩
      · exact ⟨⟨(i, j), h⟩, AdjoinRoot.ringHom_ext (RingHom.ext_rat _ _)
          (by change Φ ⟨(i, j), h⟩ s45 = τ s45; rw [hΦ_s, hζ_sum])⟩
    have hcard_pairs : Fintype.card {p : Fin 5 × Fin 5 // p.1 < p.2} = 10 := by
      rw [Fintype.card_subtype]; decide
    exact ⟨Equiv.ofBijective Φ ((Fintype.bijective_iff_surjective_and_card Φ).mpr
      ⟨hΦ_surj, by rw [hcard_pairs, hcard_embs]⟩), fun p => ⟨hΦ_s p, hΦ_p p⟩⟩
  rcases hP2 with ⟨e, he_sp⟩
  have he_s : ∀ p, e p s45 = ρ p.1.1 + ρ p.1.2 := fun p => (he_sp p).1
  have he_p : ∀ p, e p p45 = ρ p.1.1 * ρ p.1.2 := fun p => (he_sp p).2
  have hisReal_iff_im (τ : F45 →+* ℂ) :
      NumberField.ComplexEmbedding.IsReal τ ↔ (τ s45).im = 0 := by
    rw [NumberField.ComplexEmbedding.isReal_iff]
    refine ⟨fun h => ?_, fun him => AdjoinRoot.ringHom_ext (RingHom.ext_rat _ _) ?_⟩
    · have h1 := congrArg (fun f : F45 →+* ℂ => f s45) h
      rw [NumberField.ComplexEmbedding.conjugate_coe_eq] at h1
      have := congrArg Complex.im h1; simp at this; linarith
    · change NumberField.ComplexEmbedding.conjugate τ s45 = τ s45
      rw [NumberField.ComplexEmbedding.conjugate_coe_eq]; exact Complex.ext rfl (by simp [him])
  let p12 : {p : Fin 5 × Fin 5 // p.1 < p.2} := ⟨(1, 2), by decide⟩
  let p34 : {p : Fin 5 × Fin 5 // p.1 < p.2} := ⟨(3, 4), by decide⟩
  have he_real_iff (p : {p : Fin 5 × Fin 5 // p.1 < p.2}) :
      NumberField.ComplexEmbedding.IsReal (e p) ↔ p = p12 ∨ p = p34 := by
    rw [hisReal_iff_im, he_s]
    have him (k : Fin 5) : (ρ k).im = if k.val = 0 then 0 else if k.val = 1 then ρ₁.im else
        if k.val = 2 then -ρ₁.im else if k.val = 3 then ρ₃.im else -ρ₃.im := by
      fin_cases k <;> simp [ρ]
    have him_neq : ρ₁.im ≠ ρ₃.im := fun heq_im => by
      have hsum : e ⟨(1, 4), by decide⟩ s45 = e ⟨(2, 3), by decide⟩ s45 := by
        rw [he_s, he_s]; change ρ 1 + ρ 4 = ρ 2 + ρ 3
        exact Complex.ext (by simp [ρ]) (by rw [Complex.add_im, Complex.add_im]; simp [ρ, heq_im])
      have := e.injective (AdjoinRoot.ringHom_ext (RingHom.ext_rat _ _) hsum); revert this; decide
    rcases p with ⟨⟨i, j⟩, hij⟩
    rw [show (⟨(i, j), hij⟩ = p12 ∨ ⟨(i, j), hij⟩ = p34) ↔ ((i, j) = (1, 2) ∨ (i, j) = (3, 4))
      by simp [p12, p34, Subtype.ext_iff]]
    constructor
    · intro him_zero; rw [Complex.add_im] at him_zero
      fin_cases i <;> fin_cases j
      all_goals try (exfalso; clear him_zero; revert hij; decide)
      all_goals first
        | exact Or.inl rfl | exact Or.inr rfl
        | (exfalso; simp_rw [him] at him_zero; norm_num at him_zero
           first | linarith | exact him_neq (by linarith))
    · rintro (h | h) <;> rw [Prod.ext_iff] at h <;> rcases h with ⟨rfl, rfl⟩ <;> simp [ρ]
  have hr1F : NumberField.InfinitePlace.nrRealPlaces F45 = 2 := by
    classical
    have hreal : Finset.univ.filter (fun τ : F45 →+* ℂ =>
        NumberField.ComplexEmbedding.IsReal τ) = {e p12, e p34} := by
      ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun h => ((he_real_iff (e.symm τ)).mp (by simpa)).imp (e.symm_apply_eq.mp)
        (e.symm_apply_eq.mp), by rintro (rfl | rfl) <;> exact (he_real_iff _).mpr (by simp)⟩
    rw [← NumberField.InfinitePlace.card_real_embeddings, Fintype.card_subtype, hreal,
      Finset.card_pair fun h => by have := e.injective h; revert this; decide]
  have hr2F : NumberField.InfinitePlace.nrComplexPlaces F45 = 4 := by
    classical
    have hc1 := NumberField.InfinitePlace.card_complex_embeddings F45
    have hc2 := Fintype.card_subtype_compl (fun τ : F45 →+* ℂ =>
      NumberField.ComplexEmbedding.IsReal τ)
    rw [NumberField.InfinitePlace.card_real_embeddings, hr1F, hcard_embs] at hc2; omega
  have hp_real_bridge (x : ℝ) :
      Polynomial.aeval (x : ℂ) p45Poly = (Polynomial.aeval x p45Poly : ℂ) := by
    rw [hp45_eval, hp45_eval]; push_cast; ring
  have hpair_real (z : ℂ) (p : {p : Fin 5 × Fin 5 // p.1 < p.2})
      (hp1 : ρ p.1.1 = z) (hp2 : ρ p.1.2 = starRingEnd ℂ z) :
      e p s45 = (2 * z.re : ℂ) ∧ Polynomial.aeval (2 * z.re) p45Poly = z.re ^ 2 + z.im ^ 2 := by
    have hs : e p s45 = (2 * z.re : ℂ) := by
      rw [he_s, hp1, hp2]; exact Complex.ext (by simp; ring) (by simp)
    refine ⟨hs, Complex.ofReal_injective ?_⟩
    rw [← hp_real_bridge, show ((2 * z.re : ℝ) : ℂ) = 2 * z.re by push_cast; rfl, ← hs]
    have hlhs : Polynomial.aeval (e p s45) p45Poly = e p p45 := by
      simp only [p45, Polynomial.aeval_def, Polynomial.hom_eval₂]
      exact congrArg (fun f => Polynomial.eval₂ f (e p s45) p45Poly) (RingHom.ext_rat _ _)
    rw [hlhs, he_p, hp1, hp2, Complex.mul_conj, Complex.normSq_apply]; push_cast; ring
  have ⟨he_p12_s, hp1_val⟩ := hpair_real ρ₁ p12 rfl rfl
  have ⟨he_p34_s, hp3_val⟩ := hpair_real ρ₃ p34 rfl rfl
  have hreal_all (s : ℝ) (hs : (polyGs45 ℝ).IsRoot s) : s = 2 * ρ₁.re ∨ s = 2 * ρ₃.re := by
    have hsC : (polyGs45 ℂ).eval (s : ℂ) = 0 := by
      rw [show (polyGs45 ℂ).eval (s : ℂ) = (↑((polyGs45 ℝ).eval s) : ℂ) by simp [polyGs45],
        hs.eq_zero, Complex.ofReal_zero]
    let τ : F45 →+* ℂ := AdjoinRoot.lift (algebraMap ℚ ℂ) (s : ℂ)
      (by rw [← Polynomial.eval_map, hmapGs_C]; exact hsC)
    have hτ_s : τ s45 = (s : ℂ) := AdjoinRoot.lift_root _
    rcases (he_real_iff (e.symm τ)).mp (by simp [hisReal_iff_im, hτ_s]) with h | h <;>
      [left; right] <;> exact Complex.ofReal_injective <| by
        rw [← hτ_s, e.symm_apply_eq.mp h]; first | (rw [he_p12_s]; push_cast; rfl) |
          (rw [he_p34_s]; push_cast; rfl)
  have hα_norm_all (r : ℤ) (hr : r ∈ ({-2, -1, 0, 1, 2} : Finset ℤ)) :
      Algebra.norm ℚ (alpha45 r) = 625 := by
    apply Rat.cast_injective (α := ℂ)
    rw [show (Algebra.norm ℚ (alpha45 r) : ℂ) = ∏ σ : F45 →ₐ[ℚ] ℂ, σ (alpha45 r) by
      simpa [eq_ratCast] using Algebra.norm_eq_prod_embeddings ℚ ℂ (alpha45 r)]
    let eAlg : {p : Fin 5 × Fin 5 // p.1 < p.2} ≃ (F45 →ₐ[ℚ] ℂ) :=
      { toFun := fun p => (e p).toRatAlgHom, invFun := fun σ => e.symm σ.toRingHom,
        left_inv := fun _ => by simp, right_inv := fun _ => by ext; simp }
    rw [← Fintype.prod_equiv eAlg (fun p => ((r : ℂ) - ρ p.1.1) * ((r : ℂ) - ρ p.1.2))
      (fun σ => σ (alpha45 r)) (fun p => by
        change _ = e p (alpha45 r); simp [alpha45, he_s, he_p]; ring)]
    let d : Fin 5 → ℂ := fun i => (r : ℂ) - ρ i
    have h12 : (∏ p : {p : Fin 5 × Fin 5 // p.1 < p.2}, d p.1.1 * d p.1.2) = (∏ i, d i) ^ 4 := by
      rw [show (∏ p : {p : Fin 5 × Fin 5 // p.1 < p.2}, d p.1.1 * d p.1.2) =
          ∏ p : Fin 5 × Fin 5, if p.1 < p.2 then d p.1 * d p.2 else 1 by
          rw [← Fintype.prod_subtype_mul_prod_subtype (fun p : Fin 5 × Fin 5 => p.1 < p.2)
            (fun p => if p.1 < p.2 then d p.1 * d p.2 else 1),
            Fintype.prod_congr _ _ (fun p => if_pos p.2),
            Fintype.prod_eq_one _ (fun p => if_neg p.2), mul_one],
        show (∏ p : Fin 5 × Fin 5, if p.1 < p.2 then d p.1 * d p.2 else 1) =
          (∏ p : Fin 5 × Fin 5, if p.1 < p.2 then d p.1 else 1) *
            (∏ p : Fin 5 × Fin 5, if p.1 < p.2 then d p.2 else 1) by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun _ _ => by split_ifs <;> simp,
        Fintype.prod_equiv (Equiv.prodComm (Fin 5) (Fin 5))
          (fun p => if p.1 < p.2 then d p.2 else 1) (fun p => if p.2 < p.1 then d p.1 else 1)
          (fun _ => rfl), ← Finset.prod_mul_distrib,
        Finset.prod_congr rfl (fun (p : Fin 5 × Fin 5) _ => show
          (if p.1 < p.2 then d p.1 else 1) * (if p.2 < p.1 then d p.1 else 1) =
            if p.1 ≠ p.2 then d p.1 else 1 by
          rcases lt_trichotomy p.1 p.2 with h | heq | h <;>
            first | simp [heq] | simp [h, h.ne, h.ne', lt_asymm h]),
        Fintype.prod_prod_type, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [show (∏ j : Fin 5, if i ≠ j then d i else 1) = ∏ _ ∈ Finset.univ.erase i, d i from by
          rw [← Finset.prod_filter]
          exact Finset.prod_congr (by ext j; simp [ne_comm]) fun _ _ => rfl,
        Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    have h3 : ∏ i, d i = (polyF45 ℂ).eval (r : ℂ) := by
      rw [hF_prod, Polynomial.eval_prod]; exact Finset.prod_congr rfl fun _ _ => by simp [d]
    have hfr : (polyF45 ℂ).eval (r : ℂ) = 5 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr; simp only [polyF45]
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num
    change (∏ p : {p : Fin 5 × Fin 5 // p.1 < p.2}, d p.1.1 * d p.1.2) = _
    rw [h12, h3, hfr]; norm_num
  have hP4 : ∃ s₁ s₂ : ℝ, (polyGs45 ℝ).IsRoot s₁ ∧ (polyGs45 ℝ).IsRoot s₂ ∧
      (3359 : ℝ) / 1000 < s₁ ∧ s₁ < (3360 : ℝ) / 1000 ∧
      -(1207 : ℝ) / 1000 < s₂ ∧ s₂ < -(1206 : ℝ) / 1000 ∧
      (634 : ℝ) / 10000 < Polynomial.aeval s₁ p45Poly - s₁ ^ 2 / 4 ∧
      Polynomial.aeval s₁ p45Poly - s₁ ^ 2 / 4 < (646 : ℝ) / 10000 ∧
      (4316 : ℝ) / 10000 < Polynomial.aeval s₂ p45Poly - s₂ ^ 2 / 4 ∧
      Polynomial.aeval s₂ p45Poly - s₂ ^ 2 / 4 < (4432 : ℝ) / 10000 := by
    clear * - hp45_eval
    have hgs_horner (x : ℝ) : (polyGs45 ℝ).eval x = (((((((((x * x - 15) * x) * x + 63) * x -
        55) * x - 85) * x + 100) * x + 36) * x - 45) * x - 25) := by simp [polyGs45]; ring
    have hgs_b1 : 0 < (polyGs45 ℝ).eval (84 / 25 : ℝ) := by rw [hgs_horner]; norm_num
    rcases intermediate_value_Icc (by norm_num : (215 : ℝ) / 64 ≤ 84 / 25)
        (polyGs45 ℝ).continuous.continuousOn
        ⟨(by rw [hgs_horner]; norm_num : (polyGs45 ℝ).eval (215 / 64) ≤ 0), hgs_b1.le⟩ with
      ⟨s₁, ⟨hs1_a, hs1_b⟩, hs1_root⟩
    have hs1_lt : s₁ < 84 / 25 := lt_of_le_of_ne hs1_b fun h => by linarith [h ▸ hs1_root, hgs_b1]
    rcases intermediate_value_Icc' (by norm_num : -(35 : ℝ) / 29 ≤ -117 / 97)
        (polyGs45 ℝ).continuous.continuousOn (⟨by rw [hgs_horner]; norm_num,
          by rw [hgs_horner]; norm_num⟩ : (0 : ℝ) ∈ Set.Icc ((polyGs45 ℝ).eval (-117 / 97))
            ((polyGs45 ℝ).eval (-(35 : ℝ) / 29))) with ⟨s₂, ⟨hs2_a, hs2_b⟩, hs2_root⟩
    have hI_formula (s : ℝ) (hs : (polyGs45 ℝ).eval s = 0) (hden : s * (s ^ 2 - 1) ≠ 0) :
        Polynomial.aeval s p45Poly - s ^ 2 / 4 =
          (3 / 20 : ℝ) * s ^ 2 - 8 / 5 - 1 / (s * (s ^ 2 - 1)) := by
      have hidR : 25 * s * (s ^ 2 - 1) * Polynomial.aeval s p45Poly -
          5 * (2 * s ^ 5 - 10 * s ^ 3 + 8 * s - 5) = -(polyGs45 ℝ).eval s := by
        rw [hp45_eval]; simp [polyGs45]; ring
      rw [hs, neg_zero] at hidR
      apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hden)
      linear_combination (4 / 25 : ℝ) * hidR + 4 * mul_one_div_cancel hden
    have hmono_inv (a x b : ℝ) (ha : 1 < a) (hax : a ≤ x) (hxb : x ≤ b) :
        a ^ 2 ≤ x ^ 2 ∧ x ^ 2 ≤ b ^ 2 ∧ 1 / (b * (b ^ 2 - 1)) ≤ 1 / (x * (x ^ 2 - 1)) ∧
        1 / (x * (x ^ 2 - 1)) ≤ 1 / (a * (a ^ 2 - 1)) := by
      have hmono3 (u v : ℝ) (hu : 1 < u) (huv : u ≤ v) : u * (u ^ 2 - 1) ≤ v * (v ^ 2 - 1) := by
        linarith [mul_nonneg (sub_nonneg.mpr huv) (by nlinarith : 0 ≤ v ^ 2 + v * u + u ^ 2 - 1)]
      exact ⟨by nlinarith, by nlinarith,
        one_div_le_one_div_of_le (by nlinarith) (hmono3 x b (by linarith) hxb),
        one_div_le_one_div_of_le (by nlinarith) (hmono3 a x ha hax)⟩
    have hI1 := hI_formula s₁ hs1_root (by nlinarith only [hs1_a])
    have ⟨hm1_1, hm1_2, hm1_3, hm1_4⟩ := hmono_inv (215 / 64) s₁ (84 / 25) (by norm_num) hs1_a hs1_b
    set t₂ := -s₂; have hI2 : Polynomial.aeval s₂ p45Poly - s₂ ^ 2 / 4 =
        (3 / 20 : ℝ) * t₂ ^ 2 - 8 / 5 + 1 / (t₂ * (t₂ ^ 2 - 1)) := by
      rw [hI_formula s₂ hs2_root (by nlinarith only [hs2_a, hs2_b]),
        show t₂ * (t₂ ^ 2 - 1) = -(s₂ * (s₂ ^ 2 - 1)) by dsimp [t₂]; ring, div_neg]
      dsimp [t₂]; ring
    have ⟨hm2_1, hm2_2, hm2_3, hm2_4⟩ := hmono_inv (117 / 97) t₂ (35 / 29) (by norm_num)
      (by dsimp [t₂]; linarith) (by dsimp [t₂]; linarith)
    refine ⟨s₁, s₂, hs1_root, hs2_root, by linarith, by linarith, by linarith, by linarith,
      by linarith only [hI1, hm1_1, hm1_4, show (634 : ℝ) / 10000 < (3 / 20 : ℝ) * (215 / 64) ^ 2 -
        8 / 5 - 1 / (215 / 64 * ((215 / 64) ^ 2 - 1)) by norm_num],
      by linarith only [hI1, hm1_2, hm1_3, show (3 / 20 : ℝ) * (84 / 25) ^ 2 - 8 / 5 -
        1 / (84 / 25 * ((84 / 25) ^ 2 - 1)) < (646 : ℝ) / 10000 by norm_num],
      by linarith only [hI2, hm2_1, hm2_3, show (4316 : ℝ) / 10000 < (3 / 20 : ℝ) * (117 / 97) ^ 2 -
        8 / 5 + 1 / (35 / 29 * ((35 / 29) ^ 2 - 1)) by norm_num],
      by linarith only [hI2, hm2_2, hm2_4, show (3 / 20 : ℝ) * (35 / 29) ^ 2 - 8 / 5 +
        1 / (117 / 97 * ((117 / 97) ^ 2 - 1)) < (4432 : ℝ) / 10000 by norm_num]⟩
  rcases hP4 with ⟨s₁, s₂, hs1_root, hs2_root, hs1_lo, hs1_hi, hs2_lo, hs2_hi,
    hI1_lo, hI1_hi, hI2_lo, hI2_hi⟩
  have hs12_match :
      (s₁ = 2 * ρ₁.re ∧ s₂ = 2 * ρ₃.re) ∨ (s₁ = 2 * ρ₃.re ∧ s₂ = 2 * ρ₁.re) := by
    rcases hreal_all s₁ hs1_root with h1 | h1 <;> rcases hreal_all s₂ hs2_root with h2 | h2 <;>
      first | (exfalso; linarith) | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
  have hs_all (s : ℝ) (hs : (polyGs45 ℝ).IsRoot s) : s = s₁ ∨ s = s₂ := by
    rcases hreal_all s hs with h | h <;> rcases hs12_match with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first | exact Or.inl (by linarith) | exact Or.inr (by linarith)
  have halign : ∃ z₁ z₃ : ℂ, polyF45 ℂ = (Polynomial.X - Polynomial.C (ρ₀ : ℂ)) *
      (Polynomial.X - Polynomial.C z₁) * (Polynomial.X - Polynomial.C (starRingEnd ℂ z₁)) *
      (Polynomial.X - Polynomial.C z₃) * (Polynomial.X - Polynomial.C (starRingEnd ℂ z₃)) ∧
      2 * z₁.re = s₁ ∧ 2 * z₃.re = s₂ ∧ z₁.re ^ 2 + z₁.im ^ 2 = Polynomial.aeval s₁ p45Poly ∧
      z₃.re ^ 2 + z₃.im ^ 2 = Polynomial.aeval s₂ p45Poly := by
    rcases hs12_match with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨ρ₁, ρ₃, hF_fac, h1.symm, h2.symm, h1 ▸ hp1_val.symm, h2 ▸ hp3_val.symm⟩
    · exact ⟨ρ₃, ρ₁, by rw [hF_fac]; ring, h1.symm, h2.symm, h1 ▸ hp3_val.symm, h2 ▸ hp1_val.symm⟩
  rcases halign with ⟨z₁, z₃, hF_zfac, hz1_re, hz3_re, hz1_norm, hz3_norm⟩
  have hz1_im_sq : z₁.im ^ 2 = Polynomial.aeval s₁ p45Poly - s₁ ^ 2 / 4 := by
    rw [← hz1_norm, ← hz1_re]; ring
  have hz3_im_sq : z₃.im ^ 2 = Polynomial.aeval s₂ p45Poly - s₂ ^ 2 / 4 := by
    rw [← hz3_norm, ← hz3_re]; ring
  have hquad_pair (z : ℂ) : (Polynomial.X - Polynomial.C z) *
      (Polynomial.X - Polynomial.C (starRingEnd ℂ z)) = Polynomial.X ^ 2 -
      Polynomial.C ((2 * z.re : ℝ) : ℂ) * Polynomial.X +
      Polynomial.C ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
    rw [show (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C (starRingEnd ℂ z)) =
        Polynomial.X ^ 2 - Polynomial.C (z + starRingEnd ℂ z) * Polynomial.X +
        Polynomial.C (z * starRingEnd ℂ z) by simp only [map_add, map_mul]; ring,
      show z + starRingEnd ℂ z = ((2 * z.re : ℝ) : ℂ) from Complex.ext (by simp; ring) (by simp),
      show z * starRingEnd ℂ z = ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) from by
        rw [Complex.mul_conj, Complex.normSq_apply]; push_cast; ring]
  set p₁ := Polynomial.aeval s₁ p45Poly; set p₂ := Polynomial.aeval s₂ p45Poly
  let P_exp : Polynomial ℂ := Polynomial.X ^ 5 +
      Polynomial.C ((-(ρ₀ + s₁ + s₂) : ℝ) : ℂ) * Polynomial.X ^ 4 +
      Polynomial.C ((p₁ + p₂ + ρ₀ * s₁ + ρ₀ * s₂ + s₁ * s₂ : ℝ) : ℂ) * Polynomial.X ^ 3 +
      Polynomial.C ((-p₁ * ρ₀ - p₁ * s₂ - p₂ * ρ₀ - p₂ * s₁ - ρ₀ * s₁ * s₂ : ℝ) : ℂ) *
        Polynomial.X ^ 2 + Polynomial.C ((p₁ * p₂ + ρ₀ * (s₁ * p₂ + s₂ * p₁) : ℝ) : ℂ) *
        Polynomial.X + Polynomial.C ((-ρ₀ * p₁ * p₂ : ℝ) : ℂ)
  have hF_exp : polyF45 ℂ = P_exp := by
    rw [show polyF45 ℂ = (Polynomial.X - Polynomial.C (ρ₀ : ℂ)) *
        ((Polynomial.X - Polynomial.C z₁) * (Polynomial.X - Polynomial.C (starRingEnd ℂ z₁))) *
        ((Polynomial.X - Polynomial.C z₃) * (Polynomial.X - Polynomial.C (starRingEnd ℂ z₃))) by
      rw [hF_zfac]; simp only [mul_assoc], hquad_pair z₁, hquad_pair z₃, hz1_re, hz3_re,
      hz1_norm, hz3_norm]
    dsimp only [P_exp]
    simp only [map_add, map_sub, map_neg, map_mul, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_neg, Complex.ofReal_mul]; ring
  have ⟨hc4, hc3, hc2⟩ : (-(ρ₀ + s₁ + s₂) = 0) ∧ (p₁ + p₂ + ρ₀ * s₁ + ρ₀ * s₂ + s₁ * s₂ = -5) ∧
      (-p₁ * ρ₀ - p₁ * s₂ - p₂ * ρ₀ - p₂ * s₁ - ρ₀ * s₁ * s₂ = 0) := by
    have hco (k : ℕ) := (congrArg (fun P : Polynomial ℂ => P.coeff k) hF_exp).symm
    have h4 := hco 4; have h3 := hco 3; have h2 := hco 2
    simp only [polyF45, P_exp, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C,
      show (5 : Polynomial ℂ) = Polynomial.C 5 from rfl,
      show (4 : Polynomial ℂ) = Polynomial.C 4 from rfl] at h4 h3 h2
    exact ⟨Complex.ofReal_injective (by simpa using h4),
      Complex.ofReal_injective (by simpa using h3), Complex.ofReal_injective (by simpa using h2)⟩
  have hρ0_eq : ρ₀ = -(s₁ + s₂) := by linarith
  have hcubic : s₂ ^ 3 + 2 * s₁ * s₂ ^ 2 + (2 * s₁ ^ 2 - p₁ - 5) * s₂ + s₁ * p₁ = 0 := by
    rw [hρ0_eq] at hc2 hc3; linear_combination hc2 - s₂ * hc3
  have hroot_cases (ζ : ℂ) (hζ : (polyF45 ℂ).IsRoot ζ) :
      ζ = (ρ₀ : ℂ) ∨ ζ = z₁ ∨ ζ = starRingEnd ℂ z₁ ∨ ζ = z₃ ∨ ζ = starRingEnd ℂ z₃ := by
    rw [Polynomial.IsRoot.def, hF_zfac] at hζ; simp only [Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hζ; tauto
  have hroot_norm (ζ : ℂ) (hζ : (polyF45 ℂ).IsRoot ζ) : ‖ζ‖ < (216 : ℝ) / 100 := by
    have hz1 : ‖z₁‖ < (216 : ℝ) / 100 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]; exact (Real.sqrt_lt' (by norm_num)).mpr
        (by nlinarith only [hz1_re, hs1_lo, hs1_hi, hz1_im_sq, hI1_hi])
    have hz3 : ‖z₃‖ < (216 : ℝ) / 100 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]; exact (Real.sqrt_lt' (by norm_num)).mpr
        (by nlinarith only [hz3_re, hs2_lo, hs2_hi, hz3_im_sq, hI2_hi])
    rcases hroot_cases ζ hζ with rfl | rfl | rfl | rfl | rfl
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith only [hρ0_eq, hs1_lo, hs1_hi, hs2_lo, hs2_hi]
    · exact hz1
    · rwa [Complex.norm_conj]
    · exact hz3
    · rwa [Complex.norm_conj]
  refine ⟨hr1F, hr2F, ⟨s₁, s₂, hs1_root, hs2_root, hs1_lo, hs1_hi, hs2_lo, hs2_hi, hs_all,
    hI1_lo, hI1_hi, hI2_lo, hI2_hi, hcubic⟩, ?_, hα_norm_all⟩
  intro τ; let p := e.symm τ
  have hne : ρ p.1.1 ≠ ρ p.1.2 := fun h => p.2.ne (hρ_inj h)
  have h1 := hρ_root p.1.1; have h2 := hρ_root p.1.2
  refine ⟨ρ p.1.1, ρ p.1.2, h1, h2, by rw [← e.apply_symm_apply τ, he_s],
    by rw [← e.apply_symm_apply τ, he_p], hroot_norm _ h1, hroot_norm _ h2, ?_, by
      nlinarith only [norm_sub_le (ρ p.1.1) (ρ p.1.2), hroot_norm _ h1, hroot_norm _ h2,
        norm_nonneg (ρ p.1.1 - ρ p.1.2)]⟩
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, ← sq, ← sq]
  have hρ0_hi : ρ₀ < -(215 : ℝ) / 100 := by linarith only [hρ0_eq, hs1_lo, hs2_lo]
  have hz1_re_lo : (167 : ℝ) / 100 < z₁.re := by linarith only [hz1_re, hs1_lo]
  have hz3_re_lo : -(61 : ℝ) / 100 < z₃.re := by linarith only [hz3_re, hs2_lo]
  have hz3_re_hi : z₃.re < -(60 : ℝ) / 100 := by linarith only [hz3_re, hs2_hi]
  have him1 : (1 : ℝ) / 16 < z₁.im ^ 2 := by nlinarith only [hz1_im_sq, hI1_lo]
  have him3 : (1 : ℝ) / 16 < z₃.im ^ 2 := by nlinarith only [hz3_im_sq, hI2_lo]
  clear * - hne hρ0_hi hz1_re_lo hz3_re_lo hz3_re_hi him1 him3 hroot_cases h1 h2
  rcases hroot_cases (ρ p.1.1) h1 with h1' | h1' | h1' | h1' | h1' <;>
    rcases hroot_cases (ρ p.1.2) h2 with h2' | h2' | h2' | h2' | h2' <;> rw [h1', h2'] at hne ⊢
  all_goals try simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  all_goals first
    | exact absurd rfl hne
    | exact lt_of_lt_of_le (by nlinarith only [him1]) (le_add_of_nonneg_left (sq_nonneg _))
    | exact lt_of_lt_of_le (by nlinarith only [him3]) (le_add_of_nonneg_left (sq_nonneg _))
    | exact lt_of_lt_of_le (by nlinarith only [hρ0_hi, hz1_re_lo, hz3_re_lo, hz3_re_hi])
        (le_add_of_nonneg_right (sq_nonneg _))

end SingmastersConjecture
