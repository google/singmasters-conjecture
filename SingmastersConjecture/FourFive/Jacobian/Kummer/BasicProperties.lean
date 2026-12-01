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
public import SingmastersConjecture.FourFive.Jacobian.Kummer.Defs

@[expose] public section

namespace SingmastersConjecture
open Polynomial
local notation "R45" => rkummerRat45
local notation "M45" => j45MumfordIdeal
local notation "P45" => j45MumfordPair45
local notation "Q45" => rkummerQuarticR45
local notation "S45" => rkummerScaleInt45

set_option maxHeartbeats 1200000 in
-- Monolithic Kummer-surface basic properties proof (quartic, fiber, negation, basis & pairs).
theorem j45_kummer_basic_properties (h_mum : J45MumfordRep ℚ) :
    let κ := rkummerMap45 h_mum
    (∀ D : J45 ℚ, IsPrimTuple45 (κ D)) ∧
    (∀ D : J45 ℚ, rkummerQuartic45 (κ D) = 0) ∧
    (∀ D : J45 ℚ, (κ D = ![0, 0, 0, 1] ∨ κ D = -![0, 0, 0, 1]) ↔ D = 0) ∧
    (∀ D₁ D₂ : J45 ℚ, (κ D₁ = κ D₂ ∨ κ D₁ = -κ D₂) → (D₁ = D₂ ∨ D₁ = -D₂)) ∧
    (∀ D : J45 ℚ, κ (-D) = κ D) ∧
    (∀ i : Fin 4,
      κ (j45Basis i) = rkummerBasisTuple45 i ∨
      κ (j45Basis i) = -rkummerBasisTuple45 i) ∧
    (∀ i j : Fin 4, i < j →
      κ (j45Basis i + j45Basis j) = rkummerPairTuple45 i j ∨
      κ (j45Basis i + j45Basis j) = -rkummerPairTuple45 i j) := by
  intro κ
  have hP (D : J45 ℚ) : IsReducedMumford45 (P45 h_mum D).1 (P45 h_mum D).2 ∧
      j45ClassOfIdeal D (M45 (P45 h_mum D).1 (P45 h_mum D).2) :=
    Classical.choose_spec (h_mum.2.2.2 D).exists
  let rem1 (s₁ s₂ b₁ b₀ : ℚ) :=
    (5 * s₁ ^ 4 - 15 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ + 20) -
      s₁ * b₁ ^ 2 - 2 * b₁ * b₀
  let rem0 (s₁ s₂ b₁ b₀ : ℚ) :=
    (-5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25) + s₂ * b₁ ^ 2 - b₀ ^ 2
  have hscale_prim (v : Fin 4 → ℚ) (hnz : ∃ i₀ : Fin 4, v i₀ ≠ 0) :
      IsPrimTuple45 (S45 v) ∧ ∃ c : ℚ, c ≠ 0 ∧ ∀ i : Fin 4, ((S45 v i : ℤ) : ℚ) = c * v i := by
    rcases hnz with ⟨i₀, hi₀⟩
    let L : ℕ := (v 0).den * (v 1).den * (v 2).den * (v 3).den
    let w : Fin 4 → ℤ := fun i => (v i).num * ((L / (v i).den : ℕ) : ℤ); let g := rkummerGcd45 w
    have hL_pos : 0 < L := by have := fun i => Rat.den_pos (v i); positivity
    have hden_dvd (i : Fin 4) : (v i).den ∣ L := by
      rw [show L = ∏ j : Fin 4, (v j).den by simp [L, Fin.prod_univ_four]]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hw_rat (i : Fin 4) : ((w i : ℤ) : ℚ) = (L : ℚ) * v i := by
      apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Rat.den_pos (v i)).ne')
      dsimp only [w]; rw [Int.cast_mul, Int.cast_natCast, mul_assoc,
        show ((L / (v i).den : ℕ) : ℚ) * (v i).den = L by
          exact_mod_cast Nat.div_mul_cancel (hden_dvd i), ← Rat.mul_den_eq_num]; ring
    have hg_dvd : ∀ i : Fin 4, (g : ℤ) ∣ w i
      | 0 => Int.ofNat_dvd_left.mpr ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
      | 1 => Int.ofNat_dvd_left.mpr ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
      | 2 => Int.ofNat_dvd_left.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
      | 3 => Int.ofNat_dvd_left.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
    have hg_ne : g ≠ 0 := fun hg0 => mul_ne_zero (Nat.cast_ne_zero.mpr hL_pos.ne') hi₀ <| by
      have hw0 : w i₀ = 0 := zero_dvd_iff.mp (by simpa [hg0] using hg_dvd i₀)
      rw [← hw_rat i₀, hw0, Int.cast_zero]
    have hg_mul (i : Fin 4) : (g : ℤ) * S45 v i = w i := by
      dsimp only [rkummerScaleInt45]; rw [if_neg hg_ne]; exact Int.mul_ediv_cancel' (hg_dvd i)
    refine ⟨Eq.symm <| Nat.mul_left_cancel (Nat.pos_of_ne_zero hg_ne) <| by
      have hnat (i : Fin 4) : g * (S45 v i).natAbs = (w i).natAbs := by
        rw [← Int.natAbs_natCast g, ← Int.natAbs_mul, hg_mul]
      rw [mul_one]; simp only [rkummerGcd45, ← Nat.gcd_mul_left, hnat]; rfl,
      (L : ℚ) / (g : ℚ),
      div_ne_zero (Nat.cast_ne_zero.mpr hL_pos.ne') (Nat.cast_ne_zero.mpr hg_ne), fun i => ?_⟩
    have h1 : (g : ℚ) * ((S45 v i : ℤ) : ℚ) = (L : ℚ) * v i := by
      rw [← hw_rat i, ← hg_mul i]; push_cast; rfl
    have hgq : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_ne; field_simp [hgq]; linarith
  have hscale_vec {v : Fin 4 → ℚ} (t : Fin 4 → ℤ) (hv : ∀ i, v i = (t i : ℚ))
      (h1 : t 0 = 1 ∨ t 1 = 1 ∨ t 3 = 1) : S45 v = t := by
    have hg : rkummerGcd45 t = 1 := by rcases h1 with h | h | h <;> simp [rkummerGcd45, h]
    ext i; dsimp only [rkummerScaleInt45]
    simp only [hv, Rat.den_intCast, Rat.num_intCast, mul_one, Nat.div_one, Nat.cast_one]
    change (if rkummerGcd45 t = 0 then 0 else fun j => t j / (rkummerGcd45 t : ℤ)) i = t i
    rw [hg, if_neg one_ne_zero]; simp
  have hmum_deg0 {a b : ℚ[X]} (hred : IsReducedMumford45 a b) (hd : a.natDegree = 0) :
      a = 1 ∧ b = 0 ∧ R45 a b = ![0, 0, 0, 1] := by
    have ha := eq_one_of_monic_natDegree_zero hred.1 hd
    exact ⟨ha, Polynomial.ext fun m => (degree_lt_iff_coeff_zero b 0).mp
      (by simpa [ha] using hred.2.2.1) m (Nat.zero_le m), by simp [rkummerRat45, hd]⟩
  have hmum_deg1 {a b : ℚ[X]} (hred : IsReducedMumford45 a b) (hd : a.natDegree = 1) :
      ∃ u y₀ : ℚ, a = X - C u ∧ b = C y₀ ∧ y₀ ^ 2 = (curvePoly45 ℚ).eval u ∧
        R45 a b = ![0, 1, u, u ^ 2] := by
    let u := -a.coeff 0; let y₀ := b.coeff 0
    have ha : a = X - C u := by rw [hred.1.eq_X_add_C hd]; simp [u]
    have hb : b = C y₀ := Polynomial.ext fun
      | 0 => by simp [y₀]
      | k + 1 => by
        simp [(degree_lt_iff_coeff_zero b 1).mp (by simpa [ha] using hred.2.2.1) (k + 1) (by omega)]
    exact ⟨u, y₀, ha, hb, (sub_eq_zero.mp (by
      have hr := dvd_iff_isRoot.mp (ha ▸ hb ▸ hred.2.2.2)
      rwa [IsRoot.def, eval_sub, eval_pow, eval_C] at hr)).symm, by simp [rkummerRat45, hd, u]⟩
  have hmum_deg2 {a b : ℚ[X]} (hred : IsReducedMumford45 a b) (hd : a.natDegree = 2) :
      ∃ s₁ s₂ b₁ b₀ : ℚ, a = X ^ 2 - C s₁ * X + C s₂ ∧ b = C b₁ * X + C b₀ ∧
        rem1 s₁ s₂ b₁ b₀ = 0 ∧ rem0 s₁ s₂ b₁ b₀ = 0 ∧
        R45 a b = ![1, s₁, s₂, (1 / 5 : ℚ) * b₁ ^ 2 - s₁ * (s₁ ^ 2 - s₂ - 5)] := by
    let s₁ := -a.coeff 1; let s₂ := a.coeff 0; let b₁ := b.coeff 1; let b₀ := b.coeff 0
    have ha_deg : a.degree = (2 : ℕ) := by rw [degree_eq_natDegree hred.1.ne_zero, hd]
    have ha_eq : a = X ^ 2 - C s₁ * X + C s₂ := Polynomial.ext fun
      | 0 => by simp [s₂]
      | 1 => by simp [s₁]
      | 2 => by simp [show a.coeff 2 = 1 from hd ▸ hred.1]
      | _ + 3 => by rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp [coeff_X_pow]
    have hb_eq : b = C b₁ * X + C b₀ := Polynomial.ext fun
      | 0 => by simp [b₀]
      | 1 => by simp [b₁]
      | _ + 2 => by rw [(degree_lt_iff_coeff_zero b 2).mp (ha_deg ▸ hred.2.2.1) _ (by omega)]; simp
    let q₀ : ℚ[X] := 5 * X ^ 3 + C (5 * s₁) * X ^ 2 +
      C (5 * s₁ ^ 2 - 5 * s₂ - 25) * X + C (5 * s₁ ^ 3 - 10 * s₁ * s₂ - 25 * s₁ - b₁ ^ 2)
    have hpoly : curvePoly45 ℚ - b ^ 2 - a * q₀ =
        C (rem1 s₁ s₂ b₁ b₀) * X + C (rem0 s₁ s₂ b₁ b₀) := by
      rw [ha_eq, hb_eq]
      simp only [curvePoly45, polyF45, q₀, rem1, rem0, map_add, map_sub, map_mul, map_pow,
        map_neg, map_ofNat]; ring
    have hrem0 : C (rem1 s₁ s₂ b₁ b₀) * X + C (rem0 s₁ s₂ b₁ b₀) = 0 :=
      eq_zero_of_dvd_of_degree_lt (hpoly ▸ dvd_sub hred.2.2.2 (dvd_mul_right a q₀)) <| by
        rw [ha_deg, degree_lt_iff_coeff_zero]; rintro (_ | _ | m) hm <;> simp at hm ⊢
    exact ⟨s₁, s₂, b₁, b₀, ha_eq, hb_eq,
      by have h := congrArg (·.coeff 1) hrem0; simpa using h,
      by have h := congrArg (·.coeff 0) hrem0; simpa using h,
      by simp [rkummerRat45, hd, s₁, s₂, b₁]⟩
  have hk_nz_quartic {a b : ℚ[X]} (hred : IsReducedMumford45 a b) :
      (∃ i₀ : Fin 4, R45 a b i₀ ≠ 0) ∧ Q45 (R45 a b) = 0 := by
    have := hred.2.1; interval_cases hd : a.natDegree
    · rcases hmum_deg0 hred hd with ⟨_, _, hk⟩
      exact ⟨⟨3, by simp [hk]⟩, by simp [hk, rkummerQuarticR45]⟩
    · rcases hmum_deg1 hred hd with ⟨u, _, _, _, _, hk⟩
      exact ⟨⟨1, by simp [hk]⟩, by simp [hk, rkummerQuarticR45]; ring⟩
    · rcases hmum_deg2 hred hd with ⟨s₁, s₂, b₁, b₀, _, _, hR1, hR0, hk⟩
      refine ⟨⟨0, by simp [hk]⟩, ?_⟩
      have hq25 : 25 * Q45 (R45 a b) = rem1 s₁ s₂ b₁ b₀ ^ 2 +
          4 * b₁ * b₀ * rem1 s₁ s₂ b₁ b₀ - 4 * b₁ ^ 2 * rem0 s₁ s₂ b₁ b₀ := by
        rw [hk]; simp [rkummerQuarticR45, rem1, rem0]; ring
      rw [hR1, hR0] at hq25; linarith
  have hκ_scale (D : J45 ℚ) : IsPrimTuple45 (κ D) ∧
      ∃ c : ℚ, c ≠ 0 ∧ ∀ i : Fin 4, ((κ D i : ℤ) : ℚ) = c * R45 (P45 h_mum D).1 (P45 h_mum D).2 i :=
    hscale_prim _ (hk_nz_quartic (hP D).1).1
  have hκ_quartic (D : J45 ℚ) : rkummerQuartic45 (κ D) = 0 := by
    rcases (hκ_scale D).2 with ⟨c, _, hc⟩; apply Int.cast_injective (α := ℚ)
    have hcast : ((rkummerQuartic45 (κ D) : ℤ) : ℚ) =
        c ^ 4 * Q45 (R45 (P45 h_mum D).1 (P45 h_mum D).2) := by
      simp only [rkummerQuartic45, rkummerQuarticR45]; push_cast; simp only [hc]; ring
    rw [hcast, (hk_nz_quartic (hP D).1).2, mul_zero, Int.cast_zero]
  have hpair_unique (D : J45 ℚ) (a b : ℚ[X])
      (hred : IsReducedMumford45 a b) (hcls : j45ClassOfIdeal D (M45 a b)) : P45 h_mum D = (a, b) :=
    (h_mum.2.2.2 D).unique (hP D) ⟨hred, hcls⟩
  have hpair_eq_class {D₁ D₂ : J45 ℚ} {I : Ideal (CoordRing45 ℚ)}
      (h₁ : j45ClassOfIdeal D₁ I) (h₂ : j45ClassOfIdeal D₂ I) : D₁ = D₂ := by
    rcases h₁ with ⟨_, hU₁, rfl⟩; rcases h₂ with ⟨_, hU₂, rfl⟩; rw [Units.ext (hU₁.trans hU₂.symm)]
  have hcls_zero : j45ClassOfIdeal (0 : J45 ℚ) (M45 1 0) :=
    ⟨1, by rw [show M45 (1 : ℚ[X]) 0 = ⊤ by
      rw [Ideal.eq_top_iff_one]; exact Ideal.subset_span (Set.mem_insert _ _),
      FractionalIdeal.coeIdeal_top]; rfl, by rw [map_one, ofMul_one]⟩
  have hpair_neg (D : J45 ℚ) :
      IsReducedMumford45 (P45 h_mum D).1 (-(P45 h_mum D).2) ∧
      j45ClassOfIdeal (-D) (M45 (P45 h_mum D).1 (-(P45 h_mum D).2)) ∧
      P45 h_mum (-D) = ((P45 h_mum D).1, -(P45 h_mum D).2) := by
    rcases hP D with ⟨hred, U, hU_coe, hD_eq⟩
    have hred_neg : IsReducedMumford45 (P45 h_mum D).1 (-(P45 h_mum D).2) :=
      ⟨hred.1, hred.2.1, by simpa using hred.2.2.1, by simpa using hred.2.2.2⟩
    let S := nonZeroDivisors (CoordRing45 ℚ); let K := FractionRing (CoordRing45 ℚ)
    have hxne : (⟨(P45 h_mum D).1, 0⟩ : CoordRing45 ℚ) ≠ 0 :=
      fun h0 => hred.1.ne_zero (congrArg QuadraticAlgebra.re h0)
    have hprod := h_mum.2.2.1 _ _ hred.1 hred.2.2.2
    let Uneg : (FractionalIdeal S K)ˣ :=
      Units.mkOfMulEqOne (M45 (P45 h_mum D).1 (-(P45 h_mum D).2) : FractionalIdeal S K)
        (FractionalIdeal.spanSingleton S (algebraMap (CoordRing45 ℚ) K ⟨(P45 h_mum D).1, 0⟩)⁻¹ *
          (M45 (P45 h_mum D).1 (P45 h_mum D).2 : FractionalIdeal S K)) <| by
        rw [mul_left_comm, ← FractionalIdeal.coeIdeal_mul, Ideal.mul_comm, hprod,
          FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_mul_spanSingleton,
          inv_mul_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hxne),
          FractionalIdeal.spanSingleton_one]
    have hcls_neg : j45ClassOfIdeal (-D) (M45 (P45 h_mum D).1 (-(P45 h_mum D).2)) :=
      ⟨Uneg, rfl, (add_eq_zero_iff_eq_neg.mp <| by
        have hmk1 : ClassGroup.mk K (U * Uneg) = 1 := (ClassGroup.mk_eq_one_of_coe_ideal (by
          rw [Units.val_mul, FractionalIdeal.coeIdeal_mul, hU_coe]; rfl)).mpr ⟨_, hxne, hprod⟩
        rw [hD_eq, ← ofMul_mul, ← map_mul, mul_comm Uneg U, hmk1, ofMul_one]).symm⟩
    exact ⟨hred_neg, hcls_neg, hpair_unique (-D) _ _ hred_neg hcls_neg⟩
  have hκ_neg (D : J45 ℚ) : κ (-D) = κ D := by
    simp only [κ, rkummerMap45, (hpair_neg D).2.2, rkummerRat45, coeff_neg, neg_sq]
  have hκ_zero (D : J45 ℚ) : (κ D = ![0, 0, 0, 1] ∨ κ D = -![0, 0, 0, 1]) ↔ D = 0 := by
    constructor
    · intro h; rcases (hκ_scale D).2 with ⟨c, hc_ne, hc⟩
      have hv {i : Fin 4} (hi : κ D i = 0) : R45 (P45 h_mum D).1 (P45 h_mum D).2 i = 0 :=
        (mul_eq_zero.mp (by simpa [hi] using (hc i).symm)).resolve_left hc_ne
      have := (hP D).1.2.1; interval_cases hd : (P45 h_mum D).1.natDegree
      · rcases hmum_deg0 (hP D).1 hd with ⟨ha1, hb0, _⟩
        exact hpair_eq_class (ha1 ▸ hb0 ▸ (hP D).2) hcls_zero
      · rcases hmum_deg1 (hP D).1 hd with ⟨_, _, _, _, _, hk⟩
        have hv1 := hv (i := 1) (by rcases h with h | h <;> simp [h]); simp [hk] at hv1
      · rcases hmum_deg2 (hP D).1 hd with ⟨_, _, _, _, _, _, _, _, hk⟩
        have hv0 := hv (i := 0) (by rcases h with h | h <;> simp [h]); simp [hk] at hv0
    · rintro rfl; left
      simp only [κ, rkummerMap45, hpair_unique 0 1 0 ⟨monic_one, by simp, by simp, one_dvd _⟩
        hcls_zero, rkummerRat45, natDegree_one, ↓reduceIte]
      exact hscale_vec ![0, 0, 0, 1] (fun r => by fin_cases r <;> rfl) (by decide)
  have hκ_fiber (D₁ D₂ : J45 ℚ) (hκeq : κ D₁ = κ D₂ ∨ κ D₁ = -κ D₂) : D₁ = D₂ ∨ D₁ = -D₂ := by
    rcases (hκ_scale D₁).2 with ⟨c₁, hc₁_ne, hc₁⟩; rcases (hκ_scale D₂).2 with ⟨c₂, hc₂_ne, hc₂⟩
    have ⟨s, hs, hsc⟩ : ∃ s : ℚ, s ≠ 0 ∧ ∀ i, ((κ D₁ i : ℤ) : ℚ) = s * ((κ D₂ i : ℤ) : ℚ) :=
      hκeq.elim (fun h => ⟨1, one_ne_zero, fun i => by simp [h]⟩)
        (fun h => ⟨-1, by norm_num, fun i => by simp [h]⟩)
    let c := s * c₂ / c₁; have hc_ne : c ≠ 0 := div_ne_zero (mul_ne_zero hs hc₂_ne) hc₁_ne
    have hvec (i : Fin 4) :
        R45 (P45 h_mum D₁).1 (P45 h_mum D₁).2 i = c * R45 (P45 h_mum D₂).1 (P45 h_mum D₂).2 i := by
      have hq := hsc i; rw [hc₁ i, hc₂ i] at hq; dsimp only [c]; field_simp [hc₁_ne]; linarith
    have hfinish (ha : (P45 h_mum D₁).1 = (P45 h_mum D₂).1)
        (hb : (P45 h_mum D₁).2 = (P45 h_mum D₂).2 ∨ (P45 h_mum D₁).2 = -(P45 h_mum D₂).2) :
        D₁ = D₂ ∨ D₁ = -D₂ :=
      hb.elim (fun hb => Or.inl (hpair_eq_class (ha ▸ hb ▸ (hP D₁).2) (hP D₂).2))
        (fun hb => Or.inr (hpair_eq_class (ha ▸ hb ▸ (hP D₁).2) (hpair_neg D₂).2.1))
    have hdeg_eq : (P45 h_mum D₁).1.natDegree = (P45 h_mum D₂).1.natDegree := by
      have h0 := hvec 0; have h1 := hvec 1; have := (hP D₁).1.2.1; have := (hP D₂).1.2.1
      interval_cases hd1 : (P45 h_mum D₁).1.natDegree <;>
        interval_cases hd2 : (P45 h_mum D₂).1.natDegree <;>
        simp [rkummerRat45, hd1, hd2, hc_ne.symm] at h0 h1 ⊢
    have := (hP D₁).1.2.1; interval_cases hd : (P45 h_mum D₁).1.natDegree
    · rcases hmum_deg0 (hP D₁).1 hd with ⟨ha1, hb1, _⟩
      rcases hmum_deg0 (hP D₂).1 hdeg_eq.symm with ⟨ha2, hb2, _⟩
      exact hfinish (ha1.trans ha2.symm) (Or.inl (hb1.trans hb2.symm))
    · rcases hmum_deg1 (hP D₁).1 hd with ⟨u₁, y₁, ha1, hb1, hy1, hk1⟩
      rcases hmum_deg1 (hP D₂).1 hdeg_eq.symm with ⟨u₂, y₂, ha2, hb2, hy2, hk2⟩
      have hc1 : c = 1 := by simpa [hk1, hk2] using (hvec 1).symm
      have hu : u₁ = u₂ := by simpa [hk1, hk2, hc1] using hvec 2
      exact hfinish (by rw [ha1, ha2, hu]) <| (sq_eq_sq_iff_eq_or_eq_neg.mp
        (hy1.trans (hu ▸ hy2.symm))).imp (fun hy => by rw [hb1, hb2, hy])
        (fun hy => by rw [hb1, hb2, hy, map_neg])
    · rcases hmum_deg2 (hP D₁).1 hd with ⟨s₁, s₂, β₁, β₀, ha1, hb1, hR1, hR0, hk1⟩
      rcases hmum_deg2 (hP D₂).1 hdeg_eq.symm with ⟨t₁, t₂, δ₁, δ₀, ha2, hb2, hS1, hS0, hk2⟩
      have hc1 : c = 1 := by simpa [hk1, hk2] using (hvec 0).symm
      have hs1 : s₁ = t₁ := by simpa [hk1, hk2, hc1] using hvec 1
      have hs2 : s₂ = t₂ := by simpa [hk1, hk2, hc1] using hvec 2
      have hβ1_sq : β₁ ^ 2 = δ₁ ^ 2 := by
        have h3 := hvec 3; simp [hk1, hk2, hc1, hs1, hs2] at h3; linarith
      refine hfinish (by rw [ha1, ha2, hs1, hs2]) ?_
      suffices h : (β₁ = δ₁ ∧ β₀ = δ₀) ∨ (β₁ = -δ₁ ∧ β₀ = -δ₀) from
        h.elim (fun ⟨h1, h2⟩ => Or.inl (by rw [hb1, hb2, h1, h2]))
          (fun ⟨h1, h2⟩ => Or.inr (by rw [hb1, hb2, h1, h2, map_neg, map_neg]; ring))
      by_cases hβ1 : β₁ = 0
      · have hδ1 : δ₁ = 0 := by simpa [hβ1] using hβ1_sq.symm
        have hβ0 : β₀ ^ 2 = δ₀ ^ 2 := by
          dsimp only [rem0] at hR0 hS0; rw [hs1, hs2, hβ1] at hR0; rw [hδ1] at hS0; linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hβ0 with h | h <;> [left; right] <;> simp [hβ1, hδ1, h]
      · have hmul : 2 * β₁ * β₀ = 2 * δ₁ * δ₀ := by
          dsimp only [rem1] at hR1 hS1; rw [hs1, hs2, hβ1_sq] at hR1; linarith
        have h2β : 2 * β₁ ≠ 0 := mul_ne_zero (by norm_num) hβ1
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hβ1_sq with h | h
        · exact Or.inl ⟨h, mul_left_cancel₀ h2β (by rw [← h] at hmul; exact hmul)⟩
        · exact Or.inr ⟨h, mul_left_cancel₀ h2β (by rw [h] at hmul ⊢; linarith)⟩
  let uB : Fin 4 → ℚ := ![-2, -1, 0, 1]
  have hbu (i : Fin 4) : (5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval (uB i) := by
    fin_cases i <;> simp [uB, curvePoly45, polyF45] <;> norm_num
  have hB (i : Fin 4) : j45Basis i = j45Point (uB i) 5 (hbu i) (Or.inl (by norm_num)) := by
    have h {u₁ u₂ : ℚ} (e : u₁ = u₂) {hy₁ hy₂ hs₁ hs₂} :
        j45Point u₁ 5 hy₁ hs₁ = j45Point u₂ 5 hy₂ hs₂ := by subst e; rfl
    fin_cases i <;> exact h rfl
  have hκ_basis (i : Fin 4) :
      κ (j45Basis i) = rkummerBasisTuple45 i ∨ κ (j45Basis i) = -rkummerBasisTuple45 i := by
    left; dsimp only [κ, rkummerMap45]; rw [hB i]
    let a := X - C (uB i); let b := C (5 : ℚ)
    rw [hpair_unique (j45Point (uB i) 5 (hbu i) (Or.inl (by norm_num))) a b
      ⟨monic_X_sub_C _, by simp [a], by
        rw [degree_X_sub_C, degree_C (by norm_num : (5 : ℚ) ≠ 0)]
        exact WithBot.coe_lt_coe.mpr (by norm_num),
        by rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_C, ← hbu i, sub_self]⟩
      ⟨j45PointUnit (uB i) 5 (hbu i) (Or.inl (by norm_num)), rfl, rfl⟩,
      show R45 a b = ![0, 1, uB i, uB i ^ 2] by simp [rkummerRat45, a]]
    fin_cases i <;> exact hscale_vec _
      (fun r => by fin_cases r <;> norm_num [uB, rkummerBasisTuple45]) (by decide)
  have hspan_coprime (a₁ a₂ h s t : ℚ[X]) (c : ℚ) (hc : c ≠ 0) (hst : s * a₁ + t * a₂ = C c) :
      M45 a₁ h * M45 a₂ h = M45 (a₁ * a₂) h := by
    have hm {a : ℚ[X]} : (⟨a, 0⟩ : CoordRing45 ℚ) ∈ M45 a h ∧
        (⟨-h, 1⟩ : CoordRing45 ℚ) ∈ M45 a h :=
      ⟨Ideal.subset_span (by simp), Ideal.subset_span (by simp)⟩
    apply le_antisymm
    · rw [j45MumfordIdeal, j45MumfordIdeal, Ideal.span_mul_span, Ideal.span_le]
      rintro _ ⟨_, (rfl | rfl), _, (rfl | rfl), rfl⟩ <;> dsimp only <;> rw [SetLike.mem_coe] <;>
        first
        | exact Ideal.mul_mem_left _ _ hm.2
        | exact Ideal.mul_mem_right _ _ hm.2
        | exact (show (⟨a₁, 0⟩ : CoordRing45 ℚ) * ⟨a₂, 0⟩ = ⟨a₁ * a₂, 0⟩ by
            apply QuadraticAlgebra.ext <;> simp) ▸ hm.1
    · rw [j45MumfordIdeal, Ideal.span_le]; rintro _ (rfl | rfl) <;> rw [SetLike.mem_coe]
      · convert Ideal.mul_mem_mul hm.1 hm.1 using 1; apply QuadraticAlgebra.ext <;> simp
      · have hcc : C c⁻¹ * C c = (1 : ℚ[X]) := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]
        convert Ideal.mul_mem_left _ (⟨C c⁻¹, 0⟩ : CoordRing45 ℚ) (Ideal.add_mem _
          (Ideal.mul_mem_left _ ⟨s, 0⟩ (Ideal.mul_mem_mul hm.1 hm.2))
          (Ideal.mul_mem_left _ ⟨t, 0⟩ (Ideal.mul_mem_mul hm.2 hm.1))) using 1
        apply QuadraticAlgebra.ext <;> simp
        · linear_combination h * hcc + C c⁻¹ * h * hst
        · linear_combination -hcc - C c⁻¹ * hst
  have hκ_pair (i j : Fin 4) (hij : i < j) :
      κ (j45Basis i + j45Basis j) = rkummerPairTuple45 i j ∨
      κ (j45Basis i + j45Basis j) = -rkummerPairTuple45 i j := by
    left; dsimp only [κ, rkummerMap45]; rw [hB i, hB j]
    have hne : uB i ≠ uB j := by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [uB]
    let a := (X - C (uB i)) * (X - C (uB j)); let b := C (5 : ℚ)
    have hmon : a.Monic := (monic_X_sub_C _).mul (monic_X_sub_C _)
    have hdeg : a.natDegree = 2 := by
      simp [a, natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)]
    have hdvd : a ∣ curvePoly45 ℚ - b ^ 2 := by
      rcases dvd_iff_isRoot.mpr (show (curvePoly45 ℚ - b ^ 2).IsRoot (uB i) by
        simp [IsRoot.def, b, ← hbu i]) with ⟨Q, hQ⟩
      rcases dvd_iff_isRoot.mpr (show Q.IsRoot (uB j) by
        simpa [b, ← hbu j, sub_ne_zero.mpr hne.symm] using congrArg (eval (uB j)) hQ) with ⟨R', hR'⟩
      exact ⟨R', by rw [hQ, hR', ← mul_assoc]⟩
    have hid : j45PointIdeal (uB i) 5 * j45PointIdeal (uB j) 5 = M45 a b :=
      hspan_coprime (X - C (uB i)) (X - C (uB j)) (C 5) 1 (-1) (uB j - uB i)
        (sub_ne_zero.mpr hne.symm) (by rw [map_sub]; ring)
    rw [hpair_unique _ a b ⟨hmon, by omega, by
        rw [degree_eq_natDegree hmon.ne_zero, hdeg, degree_C (by norm_num : (5 : ℚ) ≠ 0)]
        exact WithBot.coe_lt_coe.mpr (by norm_num), hdvd⟩
      ⟨j45PointUnit (uB i) 5 (hbu i) _ * j45PointUnit (uB j) 5 (hbu j) _,
        by rw [← hid, FractionalIdeal.coeIdeal_mul]; exact Units.val_mul _ _,
        by dsimp only [j45Point]; rw [map_mul, ofMul_mul]⟩,
      show R45 a b = ![1, uB i + uB j, uB i * uB j,
          -(uB i + uB j) * ((uB i + uB j) ^ 2 - uB i * uB j - 5)] by
        have ha_eq : a = X ^ 2 - C (uB i + uB j) * X + C (uB i * uB j) := by
          dsimp only [a]; rw [map_add, map_mul]; ring
        simp only [rkummerRat45, hdeg]; simp [ha_eq, b]; ring_nf]
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | exact hscale_vec _
          (fun r => by fin_cases r <;> norm_num [uB, rkummerPairTuple45]) (by decide)
  exact ⟨fun D => (hκ_scale D).1, hκ_quartic, hκ_zero, hκ_fiber, hκ_neg, hκ_basis, hκ_pair⟩

end SingmastersConjecture
