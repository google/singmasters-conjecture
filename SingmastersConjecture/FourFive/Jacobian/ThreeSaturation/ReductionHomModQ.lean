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
public import SingmastersConjecture.FourFive.Jacobian.ThreeSaturation.LocHelpers

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 1500000 in
-- Constructing the reduction homomorphism and evaluating on the 4 generators needs extra budget.
theorem j45_reduction_hom_mod_q (h_mumQ : J45MumfordRep ℚ)
    (q : ℕ) [Fact q.Prime] [Fact ((5 : ZMod q) ≠ 0)]
    (h_sat : ∀ a b : Polynomial ℚ, IsReducedMumford45 a b →
      ∃ a₀ : Polynomial (ZLoc45 q),
        a₀.map (redZLoc45 q) ≠ 0 ∧
        Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a b) *
          Ideal.comap (coordRing45LocToQ q) (j45MumfordIdeal a (-b)) =
        Ideal.span {⟨a₀, 0⟩}) :
    ∃ red : J45 ℚ →+ J45 (ZMod q),
      j45ClassOfIdeal (red P1_45)
        (j45MumfordIdeal (Polynomial.X - Polynomial.C (-2 : ZMod q)) (Polynomial.C 5)) ∧
      j45ClassOfIdeal (red P2_45)
        (j45MumfordIdeal (Polynomial.X - Polynomial.C (-1 : ZMod q)) (Polynomial.C 5)) ∧
      j45ClassOfIdeal (red P3_45)
        (j45MumfordIdeal (Polynomial.X - Polynomial.C (0 : ZMod q)) (Polynomial.C 5)) ∧
      j45ClassOfIdeal (red P4_45)
        (j45MumfordIdeal (Polynomial.X - Polynomial.C (1 : ZMod q)) (Polynomial.C 5)) := by
  have hqp : q.Prime := Fact.out
  have hq_ne : q ≠ 0 := hqp.ne_zero
  let ι_Z := (ZLoc45 q).subtype
  let π_Z := redZLoc45 q
  let ι_Q := coordRing45LocToQ q
  let π_q := coordRing45LocToMod q
  have : IsDomain (CoordRing45Loc q) := Function.Injective.isDomain ι_Q (locToQ_inj q)
  let qinv : CoordRing45 ℚ := ⟨Polynomial.C ((q : ℚ)⁻¹), 0⟩
  have hqinv : qinv * (q : CoordRing45 ℚ) = 1 := by
    apply QuadraticAlgebra.ext
    · simp only [qinv, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_natCast,
        QuadraticAlgebra.im_natCast, QuadraticAlgebra.re_one, mul_zero, add_zero,
        ← Polynomial.C_eq_natCast, ← Polynomial.C_mul,
        inv_mul_cancel₀ (show (q : ℚ) ≠ 0 from Nat.cast_ne_zero.mpr hq_ne), Polynomial.C_1]
    · simp [qinv, QuadraticAlgebra.im_one]
  have hqQ_ne : (q : CoordRing45 ℚ) ≠ 0 := fun h0 =>
    one_ne_zero (by rw [← hqinv, h0, mul_zero])
  have hqA_ne : (q : CoordRing45Loc q) ≠ 0 := loc_q_ne_zero q
  have hπ_q : π_q (q : CoordRing45Loc q) = 0 := loc_q_mod_zero q
  have hv_step : ∀ x y : ZLoc45 q, x ≠ 0 → x = (q : ZLoc45 q) * y →
      y.1.num.natAbs.factorization q + 1 = x.1.num.natAbs.factorization q := by
    intro x y hx hxy
    have hx1 : x.1 = (q : ℚ) * y.1 := by simpa using congrArg Subtype.val hxy
    have hxnum : x.1.num ≠ 0 := fun h0 => hx (Subtype.ext (by rw [← Rat.num_div_den x.1, h0]; simp))
    have hynum : y.1.num ≠ 0 := fun h0 =>
      hx (Subtype.ext (by rw [hx1, ← Rat.num_div_den y.1, h0]; simp))
    have hq_eq : (x.1.num : ℚ) * (y.1.den : ℚ) = (q : ℚ) * (y.1.num : ℚ) * (x.1.den : ℚ) := by
      have hdx : (x.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.1.den_nz
      have hdy : (y.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.1.den_nz
      have h := hx1; rw [← Rat.num_div_den x.1, ← Rat.num_div_den y.1] at h
      field_simp at h; linarith
    have hz_eq : x.1.num * (y.1.den : ℤ) = (q : ℤ) * y.1.num * (x.1.den : ℤ) := by
      exact_mod_cast hq_eq
    have habs : x.1.num.natAbs * y.1.den = q * y.1.num.natAbs * x.1.den := by
      simpa [Int.natAbs_mul] using congrArg Int.natAbs hz_eq
    have hfac := congrArg (fun n => n.factorization q) habs
    rw [Nat.factorization_mul (Int.natAbs_ne_zero.mpr hxnum) y.1.den_nz,
      Nat.factorization_mul (mul_ne_zero hq_ne (Int.natAbs_ne_zero.mpr hynum)) x.1.den_nz,
      Nat.factorization_mul hq_ne (Int.natAbs_ne_zero.mpr hynum)] at hfac
    simp only [Finsupp.coe_add, Pi.add_apply, hqp.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd x.2, Nat.factorization_eq_zero_of_not_dvd y.2,
      add_zero] at hfac
    omega
  have locA_strip : ∀ z : CoordRing45Loc q, z ≠ 0 →
      ∃ (k : ℕ) (z₀ : CoordRing45Loc q), π_q z₀ ≠ 0 ∧ z = (q : CoordRing45Loc q) ^ k * z₀ := by
    have hby : ∀ (isIm : Bool) (n N : ℕ) (z : CoordRing45Loc q),
        let c := (if isIm then z.im else z.re).coeff n
        c ≠ 0 → c.1.num.natAbs.factorization q = N →
        ∃ (k : ℕ) (z₀ : CoordRing45Loc q), π_q z₀ ≠ 0 ∧ z = (q : CoordRing45Loc q) ^ k * z₀ := by
      intro isIm n N
      induction N with
      | zero =>
        intro z c hc hv
        by_cases hπ : π_q z = 0
        · rcases loc_red_eq_zero hπ with ⟨z', hz'⟩
          have hc_eq : c = (q : ZLoc45 q) * (if isIm then z'.im else z'.re).coeff n := by
            dsimp only [c]; rw [hz', loc_q_eq_C]
            cases isIm <;> simp
          have := hv_step c _ hc hc_eq; omega
        · exact ⟨0, z, hπ, by simp⟩
      | succ N ih =>
        intro z c hc hv
        by_cases hπ : π_q z = 0
        · rcases loc_red_eq_zero hπ with ⟨z', hz'⟩
          have hc_eq : c = (q : ZLoc45 q) * (if isIm then z'.im else z'.re).coeff n := by
            dsimp only [c]; rw [hz', loc_q_eq_C]
            cases isIm <;> simp
          have hc' : (if isIm then z'.im else z'.re).coeff n ≠ 0 := fun h0 =>
            hc (by rw [hc_eq, h0, mul_zero])
          have hv' : ((if isIm then z'.im else z'.re).coeff n).1.num.natAbs.factorization q =
              N := by
            have := hv_step c _ hc hc_eq; omega
          rcases ih z' hc' hv' with ⟨k, z₀, hπ₀, hz₀⟩
          exact ⟨k + 1, z₀, hπ₀, by rw [hz', hz₀, pow_succ', mul_assoc]⟩
        · exact ⟨0, z, hπ, by simp⟩
    intro z hz
    by_cases hre : z.re ≠ 0
    · obtain ⟨n, hn⟩ := Polynomial.support_nonempty.mpr hre
      exact hby false n _ z (Polynomial.mem_support_iff.mp hn) rfl
    · have him : z.im ≠ 0 := fun h0 => hz (QuadraticAlgebra.ext (not_not.mp hre) h0)
      obtain ⟨n, hn⟩ := Polynomial.support_nonempty.mpr him
      exact hby true n _ z (Polynomial.mem_support_iff.mp hn) rfl
  have alpha_scale : ∀ α : CoordRing45 ℚ, α ≠ 0 →
      ∃ α₀ : CoordRing45Loc q, π_q α₀ ≠ 0 ∧ Ideal.span {α} = Ideal.span {ι_Q α₀} := by
    intro α hα
    rcases loc_clear_q q α with ⟨k₁, α₁, hα₁⟩
    have hα₁_ne : α₁ ≠ 0 := fun h0 =>
      mul_ne_zero (pow_ne_zero k₁ hqQ_ne) hα (by rw [hα₁, h0, map_zero])
    rcases locA_strip α₁ hα₁_ne with ⟨k₂, α₀, hπ₀, hα₀⟩
    have hrel : (q : CoordRing45 ℚ) ^ k₁ * α = (q : CoordRing45 ℚ) ^ k₂ * ι_Q α₀ := by
      rw [hα₁, hα₀, map_mul, map_pow, map_natCast]
    refine ⟨α₀, hπ₀, le_antisymm ?_ ?_⟩ <;>
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    · exact ⟨qinv ^ k₁ * (q : CoordRing45 ℚ) ^ k₂, by
        calc α = (qinv * (q : CoordRing45 ℚ)) ^ k₁ * α := by rw [hqinv, one_pow, one_mul]
          _ = qinv ^ k₁ * ((q : CoordRing45 ℚ) ^ k₂ * ι_Q α₀) := by rw [mul_pow, mul_assoc, hrel]
          _ = ι_Q α₀ * (qinv ^ k₁ * (q : CoordRing45 ℚ) ^ k₂) := by ring⟩
    · exact ⟨qinv ^ k₂ * (q : CoordRing45 ℚ) ^ k₁, by
        calc ι_Q α₀ = (qinv * (q : CoordRing45 ℚ)) ^ k₂ * ι_Q α₀ := by rw [hqinv, one_pow, one_mul]
          _ = qinv ^ k₂ * ((q : CoordRing45 ℚ) ^ k₁ * α) := by rw [mul_pow, mul_assoc, ← hrel]
          _ = α * (qinv ^ k₂ * (q : CoordRing45 ℚ) ^ k₁) := by ring⟩
  have ideal_clear : ∀ (W : Ideal (CoordRing45Loc q)) (x : CoordRing45 ℚ),
      x ∈ Ideal.map ι_Q W →
      ∃ (k : ℕ) (w : CoordRing45Loc q), w ∈ W ∧ (q : CoordRing45 ℚ) ^ k * x = ι_Q w := by
    intro W x hx
    induction hx using Submodule.span_induction with
    | mem y hy => rcases hy with ⟨w, hw, rfl⟩; exact ⟨0, w, hw, by simp⟩
    | zero => exact ⟨0, 0, W.zero_mem, by simp⟩
    | add y₁ y₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨k₁, w₁, hw₁, hy₁⟩; rcases ih₂ with ⟨k₂, w₂, hw₂, hy₂⟩
      refine ⟨k₁ + k₂, (q : CoordRing45Loc q) ^ k₂ * w₁ + (q : CoordRing45Loc q) ^ k₁ * w₂,
        W.add_mem (W.mul_mem_left _ hw₁) (W.mul_mem_left _ hw₂), ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, map_natCast, ← hy₁, ← hy₂, pow_add]; ring
    | smul r y _ ih =>
      rcases ih with ⟨k, w, hw, hy⟩; rcases loc_clear_q q r with ⟨m, r₀, hr₀⟩
      refine ⟨m + k, r₀ * w, W.mul_mem_left r₀ hw, ?_⟩
      rw [smul_eq_mul, map_mul, ← hr₀, ← hy, pow_add]; ring
  have ideal_map_comap : ∀ I : Ideal (CoordRing45 ℚ), Ideal.map ι_Q (Ideal.comap ι_Q I) = I := by
    intro I; apply le_antisymm Ideal.map_comap_le; intro x hx
    rcases loc_clear_q q x with ⟨k, x₀, hx₀⟩
    have hmem : (q : CoordRing45 ℚ) ^ k * x ∈ Ideal.map ι_Q (Ideal.comap ι_Q I) := by
      rw [hx₀]
      exact Ideal.mem_map_of_mem _ (by rw [Ideal.mem_comap, ← hx₀]; exact I.mul_mem_left _ hx)
    simpa [← mul_assoc, ← mul_pow, hqinv] using
      (Ideal.map ι_Q (Ideal.comap ι_Q I)).mul_mem_left (qinv ^ k) hmem
  let conjLoc : CoordRing45Loc q →+* CoordRing45Loc q := quadAlgConj
  have hσ_comm : ∀ w : CoordRing45Loc q, ι_Q (conjLoc w) = quadAlgConj (ι_Q w) :=
    fun w => QuadraticAlgebra.ext rfl (by simp [ι_Q, coordRing45LocToQ, conjLoc, quadAlgConj])
  have conj_comap : ∀ a b : Polynomial ℚ,
      Ideal.comap ι_Q (j45MumfordIdeal a (-b)) =
        Ideal.map conjLoc (Ideal.comap ι_Q (j45MumfordIdeal a b)) := by
    intro a b; ext z
    rw [← quadAlgConj_map_mumford, Ideal.mem_comap, quadAlgConj_mem_map, ← hσ_comm,
      quadAlgConj_mem_map, Ideal.mem_comap]
  have conj_sat : ∀ (W : Ideal (CoordRing45Loc q)) (c₀ : Polynomial (ZLoc45 q)),
      c₀.map π_Z ≠ 0 → W * Ideal.map conjLoc W = Ideal.span {⟨c₀, 0⟩} →
      ∀ z : CoordRing45Loc q, (q : CoordRing45Loc q) * z ∈ W → z ∈ W := by
    intro W c₀ hc₀ hprod z hqz
    let cA : CoordRing45Loc q := ⟨c₀, 0⟩
    have hcA_π : π_q cA ≠ 0 := fun h0 => hc₀ (congrArg QuadraticAlgebra.re h0)
    have hcA_ne : cA ≠ 0 := fun h0 => hcA_π (by rw [h0, map_zero])
    have hzu : ∀ u ∈ Ideal.map conjLoc W, z * u ∈ Ideal.span {cA} := by
      intro u hu
      have hmul : (q : CoordRing45Loc q) * (z * u) ∈ Ideal.span {cA} := by
        dsimp only [cA]; rw [← hprod, ← mul_assoc]; exact Ideal.mul_mem_mul hqz hu
      rcases Ideal.mem_span_singleton.mp hmul with ⟨t, ht⟩
      have hπ_eq : π_q cA * π_q t = 0 := by
        rw [← map_mul, ← ht, map_mul, hπ_q, zero_mul]
      rcases loc_red_eq_zero ((mul_eq_zero.mp hπ_eq).resolve_left hcA_π) with ⟨t', ht'⟩
      have hcancel := mul_left_cancel₀ hqA_ne (by rw [ht, ht', mul_left_comm cA] :
        (q : CoordRing45Loc q) * (z * u) = (q : CoordRing45Loc q) * (cA * t'))
      exact Ideal.mem_span_singleton.mpr ⟨t', hcancel⟩
    have hle1 : Ideal.span {z} * Ideal.map conjLoc W ≤ Ideal.span {cA} := by
      rw [Ideal.mul_le]; intro a ha u hu
      rcases Ideal.mem_span_singleton.mp ha with ⟨r, rfl⟩
      rw [mul_right_comm z r u, mul_comm (z * u) r]; exact Ideal.mul_mem_left _ r (hzu u hu)
    have hzcA : z * cA ∈ Ideal.span {cA} * W := by
      have hle2 : Ideal.span {z} * Ideal.span {cA} ≤ Ideal.span {cA} * W := calc
        Ideal.span {z} * Ideal.span {cA} = (Ideal.span {z} * Ideal.map conjLoc W) * W := by
          dsimp only [cA]; rw [← hprod, mul_comm W, mul_assoc]
        _ ≤ Ideal.span {cA} * W := Ideal.mul_mono hle1 le_rfl
      exact hle2 (Ideal.mul_mem_mul (Ideal.subset_span rfl) (Ideal.subset_span rfl))
    have hcW : ∀ x ∈ Ideal.span {cA} * W, ∃ w' ∈ W, x = cA * w' := fun x hx =>
      Submodule.mul_induction_on hx
        (fun a ha w hw => let ⟨r, hr⟩ := Ideal.mem_span_singleton.mp ha
          ⟨r * w, W.mul_mem_left r hw, by rw [hr]; ring⟩)
        (fun _ _ ⟨w₁, hw₁, h1⟩ ⟨w₂, hw₂, h2⟩ => ⟨w₁ + w₂, W.add_mem hw₁ hw₂, by rw [h1, h2]; ring⟩)
    rcases hcW (z * cA) hzcA with ⟨w', hw', hzw'⟩
    have hzw : z = w' := mul_left_cancel₀ hcA_ne (by rw [mul_comm cA z, hzw'])
    rwa [hzw]
  let rep : J45 ℚ → Polynomial ℚ × Polynomial ℚ := fun D => Classical.choose (h_mumQ.2.2.2 D).exists
  have hrep : ∀ D, IsReducedMumford45 (rep D).1 (rep D).2 ∧
      j45ClassOfIdeal D (j45MumfordIdeal (rep D).1 (rep D).2) :=
    fun D => Classical.choose_spec (h_mumQ.2.2.2 D).exists
  let I_Q : J45 ℚ → Ideal (CoordRing45 ℚ) := fun D => j45MumfordIdeal (rep D).1 (rep D).2
  let Ibar_Q : J45 ℚ → Ideal (CoordRing45 ℚ) := fun D => j45MumfordIdeal (rep D).1 (-(rep D).2)
  let W_D : J45 ℚ → Ideal (CoordRing45Loc q) := fun D => Ideal.comap ι_Q (I_Q D)
  let Wbar_D : J45 ℚ → Ideal (CoordRing45Loc q) := fun D => Ideal.comap ι_Q (Ibar_Q D)
  let a₀ : J45 ℚ → Polynomial (ZLoc45 q) :=
    fun D => Classical.choose (h_sat (rep D).1 (rep D).2 (hrep D).1)
  have ha₀_ne : ∀ D, (a₀ D).map π_Z ≠ 0 :=
    fun D => (Classical.choose_spec (h_sat (rep D).1 (rep D).2 (hrep D).1)).1
  have hW_prod : ∀ D, W_D D * Wbar_D D = Ideal.span {⟨a₀ D, 0⟩} :=
    fun D => (Classical.choose_spec (h_sat (rep D).1 (rep D).2 (hrep D).1)).2
  let I_q : J45 ℚ → Ideal (CoordRing45 (ZMod q)) := fun D => Ideal.map π_q (W_D D)
  let Ibar_q : J45 ℚ → Ideal (CoordRing45 (ZMod q)) := fun D => Ideal.map π_q (Wbar_D D)
  let x₀ : J45 ℚ → CoordRing45 (ZMod q) := fun D => ⟨(a₀ D).map π_Z, 0⟩
  have hx₀_ne : ∀ D, x₀ D ≠ 0 := fun D h0 => ha₀_ne D (congrArg QuadraticAlgebra.re h0)
  have hIq_prod : ∀ D, I_q D * Ibar_q D = Ideal.span {x₀ D} := fun D => by
    dsimp only [I_q, Ibar_q]; rw [← Ideal.map_mul, hW_prod D, Ideal.map_span, Set.image_singleton]
    rw [show π_q ⟨a₀ D, 0⟩ = x₀ D by
      apply QuadraticAlgebra.ext
      · rfl
      · simp [π_q, coordRing45LocToMod, x₀]]
  have hexU : ∀ D, ∃ U : (FractionalIdeal (nonZeroDivisors (CoordRing45 (ZMod q)))
      (FractionRing (CoordRing45 (ZMod q))))ˣ,
      (U : FractionalIdeal (nonZeroDivisors (CoordRing45 (ZMod q)))
        (FractionRing (CoordRing45 (ZMod q)))) = I_q D :=
    fun D => j45_mkUnit_of_mul (I_q D) (Ibar_q D) (hx₀_ne D) (hIq_prod D)
  choose U_q hU_q using hexU
  let redFun : J45 ℚ → J45 (ZMod q) :=
    fun D => Additive.ofMul (ClassGroup.mk (FractionRing (CoordRing45 (ZMod q))) (U_q D))
  have hred_zero : redFun 0 = 0 := by
    have huniq : rep 0 = (1, 0) := (h_mumQ.2.2.2 0).unique (hrep 0) (j45_zero_class ℚ)
    have h10_top : j45MumfordIdeal (1 : Polynomial ℚ) 0 = ⊤ :=
      (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span (Set.mem_insert _ _))
    have hU1 : U_q 0 = 1 := Units.ext <| by
      rw [hU_q 0]; dsimp only [I_q, W_D, I_Q]
      rw [huniq, h10_top, Ideal.comap_top, Ideal.map_top, FractionalIdeal.coeIdeal_top]; rfl
    dsimp only [redFun]; rw [hU1, map_one, ofMul_one]
  have hred_add : ∀ D₁ D₂ : J45 ℚ, redFun (D₁ + D₂) = redFun D₁ + redFun D₂ := by
    intro D₁ D₂; let D₃ := D₁ + D₂
    rcases (hrep D₁).2 with ⟨U₁, hU₁, hD₁⟩
    rcases (hrep D₂).2 with ⟨U₂, hU₂, hD₂⟩
    rcases (hrep D₃).2 with ⟨U₃, hU₃, hD₃⟩
    have ha₃_ne : (⟨(rep D₃).1, 0⟩ : CoordRing45 ℚ) ≠ 0 :=
      fun h0 => (hrep D₃).1.1.ne_zero (congrArg QuadraticAlgebra.re h0)
    have hI₃_prod : I_Q D₃ * Ibar_Q D₃ = Ideal.span {⟨(rep D₃).1, 0⟩} :=
      h_mumQ.2.2.1 (rep D₃).1 (rep D₃).2 (hrep D₃).1.1 (hrep D₃).1.2.2.2
    rcases (j45_class_mul_iff_ideal_mul (I_Q D₁) (I_Q D₂) (I_Q D₃) (Ibar_Q D₃) ha₃_ne hI₃_prod
      U₁ U₂ U₃ hU₁ hU₂ hU₃).mp (by rw [← hD₁, ← hD₂, ← hD₃]) with ⟨α, hα_ne, hI123⟩
    rcases alpha_scale α hα_ne with ⟨α₀, hα₀_π, hspan_α⟩; rw [hspan_α] at hI123
    let W := W_D D₁ * W_D D₂ * Wbar_D D₃
    have hWbar : ∀ D, Wbar_D D = Ideal.map conjLoc (W_D D) := fun D => conj_comap _ _
    have hσW : Ideal.map conjLoc W = Wbar_D D₁ * Wbar_D D₂ * W_D D₃ := by
      dsimp only [W]
      rw [Ideal.map_mul, Ideal.map_mul, ← hWbar D₁, ← hWbar D₂, hWbar D₃, Ideal.map_map,
        quadAlgConj_comp_self, Ideal.map_id]
    have hW_conj : W * Ideal.map conjLoc W = Ideal.span {⟨a₀ D₁ * a₀ D₂ * a₀ D₃, 0⟩} := by
      have hreord : W * Ideal.map conjLoc W =
          (W_D D₁ * Wbar_D D₁) * (W_D D₂ * Wbar_D D₂) * (W_D D₃ * Wbar_D D₃) := by
        dsimp only [W]; rw [hσW]; ac_rfl
      rw [hreord, hW_prod D₁, hW_prod D₂, hW_prod D₃, Ideal.span_singleton_mul_span_singleton,
        Ideal.span_singleton_mul_span_singleton,
        show (⟨a₀ D₁, 0⟩ : CoordRing45Loc q) * ⟨a₀ D₂, 0⟩ * ⟨a₀ D₃, 0⟩ =
          ⟨a₀ D₁ * a₀ D₂ * a₀ D₃, 0⟩ from QuadraticAlgebra.ext (by simp) (by simp)]
    have ha123_ne : (a₀ D₁ * a₀ D₂ * a₀ D₃).map π_Z ≠ 0 := by
      rw [Polynomial.map_mul, Polynomial.map_mul]
      exact mul_ne_zero (mul_ne_zero (ha₀_ne D₁) (ha₀_ne D₂)) (ha₀_ne D₃)
    have hW_sat := conj_sat W _ ha123_ne hW_conj
    have hW_eq : W = Ideal.span {α₀} := by
      apply le_antisymm
      · intro w hw
        rw [← loc_prin_sat q hα₀_π, Ideal.mem_comap, ← hI123]
        have hle : Ideal.map ι_Q W ≤ I_Q D₁ * I_Q D₂ * Ibar_Q D₃ := by
          dsimp only [W]; rw [Ideal.map_mul, Ideal.map_mul]
          exact Ideal.mul_mono
            (Ideal.mul_mono Ideal.map_comap_le Ideal.map_comap_le) Ideal.map_comap_le
        exact hle (Ideal.mem_map_of_mem ι_Q hw)
      · rw [Ideal.span_singleton_le_iff_mem]
        have hmap_eq : Ideal.map ι_Q W = Ideal.span {ι_Q α₀} := by
          dsimp only [W]; rw [Ideal.map_mul, Ideal.map_mul, ideal_map_comap, ideal_map_comap,
            ideal_map_comap, hI123]
        rcases ideal_clear W (ι_Q α₀) (hmap_eq ▸ Ideal.subset_span rfl) with ⟨k, w, hw, hkw⟩
        have hpow : (q : CoordRing45Loc q) ^ k * α₀ ∈ W := by
          have heq : (q : CoordRing45Loc q) ^ k * α₀ = w :=
            locToQ_inj q (by rw [map_mul, map_pow, map_natCast, hkw])
          rw [heq]; exact hw
        clear hkw hw w
        induction k with
        | zero => simpa using hpow
        | succ k ih => exact ih (hW_sat _ (by rwa [pow_succ', mul_assoc] at hpow))
    have hIq_123 : I_q D₁ * I_q D₂ * Ibar_q D₃ = Ideal.span {π_q α₀} := by
      dsimp only [I_q, Ibar_q]; rw [← Ideal.map_mul, ← Ideal.map_mul]
      change Ideal.map π_q W = _; rw [hW_eq, Ideal.map_span, Set.image_singleton]
    exact (j45_class_mul_iff_ideal_mul (I_q D₁) (I_q D₂) (I_q D₃) (Ibar_q D₃)
      (hx₀_ne D₃) (hIq_prod D₃) (U_q D₁) (U_q D₂) (U_q D₃) (hU_q D₁) (hU_q D₂) (hU_q D₃)).mpr
      ⟨π_q α₀, hα₀_π, hIq_123⟩
  let red : J45 ℚ →+ J45 (ZMod q) := ⟨⟨redFun, hred_zero⟩, hred_add⟩
  have hred_pt : ∀ (u : ℤ) (hy : (5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval (u : ℚ))
      (hs : 2 * (5 : ℚ) ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval (u : ℚ) ≠ 0),
      j45ClassOfIdeal (red (j45Point (u : ℚ) 5 hy hs))
        (j45MumfordIdeal (Polynomial.X - Polynomial.C (u : ZMod q)) (Polynomial.C 5)) := by
    intro u hy hs
    let a : Polynomial ℚ := Polynomial.X - Polynomial.C (u : ℚ)
    let b : Polynomial ℚ := Polynomial.C (5 : ℚ)
    have hred_ab : IsReducedMumford45 a b :=
      ⟨Polynomial.monic_X_sub_C _,
        by dsimp only [a]; rw [Polynomial.natDegree_X_sub_C]; norm_num,
        lt_of_le_of_lt Polynomial.degree_C_le (by rw [Polynomial.degree_X_sub_C]; decide),
        by rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_C, ← hy, sub_self]⟩
    have hcomap : Ideal.comap ι_Q (j45MumfordIdeal a b) =
        Ideal.span {(⟨Polynomial.X - Polynomial.C (u : ZLoc45 q), 0⟩ : CoordRing45Loc q),
          ⟨-Polynomial.C (5 : ZLoc45 q), 1⟩} := by
      have h5Q : ((5 : ZLoc45 q) : ℚ) = 5 := rfl
      apply le_antisymm
      · intro z hz
        let z' : CoordRing45Loc q := z - ⟨z.im, 0⟩ * ⟨-Polynomial.C (5 : ZLoc45 q), 1⟩
        have hz'_eq : z' = ⟨z.re + z.im * Polynomial.C (5 : ZLoc45 q), 0⟩ := by
          apply QuadraticAlgebra.ext <;> simp [z']
        have hgen2 : (⟨-Polynomial.C (5 : ZLoc45 q), 1⟩ : CoordRing45Loc q) ∈
            Ideal.comap ι_Q (j45MumfordIdeal a b) := by
          rw [Ideal.mem_comap, show ι_Q ⟨-Polynomial.C (5 : ZLoc45 q), 1⟩ = ⟨-b, 1⟩ by
            apply QuadraticAlgebra.ext <;> simp [ι_Q, coordRing45LocToQ, b, h5Q]]
          exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
        let ev : CoordRing45 ℚ →+* ℚ :=
          { toFun := fun w => w.re.eval (u : ℚ) + w.im.eval (u : ℚ) * 5
            map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
            map_mul' := fun w₁ w₂ => by
              simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Polynomial.eval_add,
                Polynomial.eval_mul, zero_mul, add_zero]
              linear_combination -(w₁.im.eval (u : ℚ) * w₂.im.eval (u : ℚ)) * hy
            map_zero' := by simp [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero]
            map_add' := fun w₁ w₂ => by
              simp [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; ring }
        have hker : j45MumfordIdeal a b ≤ RingHom.ker ev := by
          rw [j45MumfordIdeal, Ideal.span_le]; rintro w (rfl | rfl) <;> simp [ev, a, b]
        have hev0 : ev (ι_Q z') = 0 := hker (Ideal.sub_mem _ hz (Ideal.mul_mem_left _ _ hgen2))
        have hev_Z : (z.re + z.im * Polynomial.C (5 : ZLoc45 q)).eval (u : ZLoc45 q) = 0 := by
          apply Subring.subtype_injective (ZLoc45 q)
          rw [map_zero, ← Polynomial.eval_map_apply, map_intCast]
          have h1 : ι_Q z' = ⟨(z.re + z.im * Polynomial.C (5 : ZLoc45 q)).map ι_Z, 0⟩ := by
            rw [hz'_eq]; apply QuadraticAlgebra.ext
            · rfl
            · simp [ι_Q, coordRing45LocToQ]
          rw [h1] at hev0
          simpa [ev, ι_Z] using hev0
        rcases Polynomial.dvd_iff_isRoot.mpr hev_Z with ⟨t, ht⟩
        rw [show z = ⟨t, 0⟩ * ⟨Polynomial.X - Polynomial.C (u : ZLoc45 q), 0⟩ +
            ⟨z.im, 0⟩ * ⟨-Polynomial.C (5 : ZLoc45 q), 1⟩ by
          apply QuadraticAlgebra.ext
          · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, mul_zero,
              zero_mul, add_zero]
            linear_combination ht
          · simp]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
      · rw [Ideal.span_le]; rintro w (rfl | rfl) <;> rw [SetLike.mem_coe, Ideal.mem_comap]
        · rw [show ι_Q ⟨Polynomial.X - Polynomial.C (u : ZLoc45 q), 0⟩ = ⟨a, 0⟩ by
            apply QuadraticAlgebra.ext <;> simp [ι_Q, coordRing45LocToQ, a]]
          exact Ideal.subset_span (Set.mem_insert _ _)
        · rw [show ι_Q ⟨-Polynomial.C (5 : ZLoc45 q), 1⟩ = ⟨-b, 1⟩ by
            apply QuadraticAlgebra.ext <;> simp [ι_Q, coordRing45LocToQ, b, h5Q]]
          exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    have hmap : Ideal.map π_q (Ideal.comap ι_Q (j45MumfordIdeal a b)) =
        j45MumfordIdeal (Polynomial.X - Polynomial.C (u : ZMod q)) (Polynomial.C 5) := by
      have h5q : redZLoc45 q 5 = 5 := map_ofNat (redZLoc45 q) 5
      rw [hcomap, Ideal.map_span, Set.image_pair, j45MumfordIdeal,
        show π_q ⟨Polynomial.X - Polynomial.C (u : ZLoc45 q), 0⟩ =
          ⟨Polynomial.X - Polynomial.C (u : ZMod q), 0⟩ by
          apply QuadraticAlgebra.ext <;> simp [π_q, coordRing45LocToMod],
        show π_q ⟨-Polynomial.C (5 : ZLoc45 q), 1⟩ = ⟨-Polynomial.C (5 : ZMod q), 1⟩ by
          apply QuadraticAlgebra.ext <;> simp [π_q, coordRing45LocToMod, h5q]]
    have huniq : rep (j45Point (u : ℚ) 5 hy hs) = (a, b) :=
      (h_mumQ.2.2.2 _).unique (hrep _) ⟨hred_ab, ⟨j45PointUnit (u : ℚ) 5 hy hs, rfl, rfl⟩⟩
    refine ⟨U_q _, ?_, rfl⟩
    rw [hU_q _]; dsimp only [I_q, W_D, I_Q]; rw [huniq, hmap]
  have hP : ∀ (u : ℤ) (P : J45 ℚ) (hy : (5 : ℚ) ^ 2 = (curvePoly45 ℚ).eval (u : ℚ))
      (hs : 2 * (5 : ℚ) ≠ 0 ∨ (curvePoly45 ℚ).derivative.eval (u : ℚ) ≠ 0),
      P = j45Point (u : ℚ) 5 hy hs →
      j45ClassOfIdeal (red P)
        (j45MumfordIdeal (Polynomial.X - Polynomial.C (u : ZMod q)) (Polynomial.C 5)) :=
    fun u _ hy hs h => h ▸ hred_pt u hy hs
  have hEval : ∀ x : ℚ, (curvePoly45 ℚ).eval x = 5 * (x ^ 5 - 5 * x ^ 3 + 4 * x + 5) :=
    fun x => by simp [curvePoly45, polyF45]
  exact ⟨red,
    by simpa using hP (-2) P1_45 (by rw [hEval]; norm_num) (Or.inl (by norm_num)) (by simp [P1_45]),
    by simpa using hP (-1) P2_45 (by rw [hEval]; norm_num) (Or.inl (by norm_num)) (by simp [P2_45]),
    by simpa using hP 0 P3_45 (by rw [hEval]; norm_num) (Or.inl (by norm_num)) (by simp [P3_45]),
    by simpa using hP 1 P4_45 (by rw [hEval]; norm_num) (Or.inl (by norm_num)) (by simp [P4_45])⟩

end SingmastersConjecture
