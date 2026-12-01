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

def j45ForceNat {α : Type} : ℕ → (ℕ → α) → α
  | 0, k => k 0
  | n + 1, k => k (n + 1)

def j45SumRangeAux (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => j45ForceNat (acc + f n) (j45SumRangeAux f n)

def j45SumRange (n : ℕ) (f : ℕ → ℕ) : ℕ := j45SumRangeAux f n 0

def j45CountSqNat (q a : ℕ) : ℕ :=
  j45SumRange q fun y => if (y * y) % q == a then 1 else 0

def j45EvalFNat (q u : ℕ) : ℕ :=
  j45ForceNat (q - 5 % q) fun m5 =>
  j45ForceNat ((u * u) % q) fun u2 =>
  j45ForceNat ((u2 * u) % q) fun u3 =>
  j45ForceNat ((u3 * u2) % q) fun u5 =>
  (5 * (u5 + m5 * u3 + 4 * u + 5)) % q

def j45Deg2CountNat (q : ℕ) : ℕ :=
  j45ForceNat (q - 5 % q) fun m5 =>
  j45ForceNat (q - 15 % q) fun m15 =>
  j45ForceNat (q - 25 % q) fun m25 =>
  j45SumRange q fun s1 =>
    j45ForceNat ((s1 * s1) % q) fun s1_2 =>
    j45ForceNat ((s1_2 * s1) % q) fun s1_3 =>
    j45ForceNat ((s1_2 * s1_2) % q) fun s1_4 =>
    j45SumRange q fun s2 =>
      j45ForceNat ((s2 * s2) % q) fun s2_2 =>
      j45ForceNat ((5 * s1_4 + m15 * (s1_2 * s2 % q) + m25 * s1_2 +
        5 * s2_2 + 25 * s2 + 20) % q) fun r1 =>
      j45ForceNat ((m5 * (s1_3 * s2 % q) + 10 * (s1 * s2_2 % q) +
        25 * (s1 * s2 % q) + 25) % q) fun r0 =>
      j45ForceNat (if r1 == 0 then j45CountSqNat q r0 else 0) fun c0 =>
      c0 + j45SumRange (q - 1) fun b0 =>
        j45ForceNat (((b0 + 1) * (b0 + 1)) % q) fun w =>
        j45ForceNat ((r1 + (q - (w * s1) % q)) % q) fun d =>
        if (d * d) % q == (4 * w * (r0 + w * s2)) % q then 1 else 0

def j45CardCountNat (q : ℕ) : ℕ :=
  1 + (j45SumRange q fun u => j45CountSqNat q (j45EvalFNat q u)) + j45Deg2CountNat q

theorem j45ForceNat_eq {α : Type} (n : ℕ) (k : ℕ → α) : j45ForceNat n k = k n := by
  cases n <;> rfl

theorem j45SumRange_eq (n : ℕ) (f : ℕ → ℕ) :
    j45SumRange n f = ∑ i ∈ Finset.range n, f i := by
  have haux : ∀ m acc, j45SumRangeAux f m acc = acc + ∑ i ∈ Finset.range m, f i := by
    intro m; induction m with
    | zero => intro acc; simp [j45SumRangeAux]
    | succ m ih =>
      intro acc; simp only [j45SumRangeAux, j45ForceNat_eq, ih, Finset.sum_range_succ]; omega
  simpa [j45SumRange] using haux n 0

set_option maxHeartbeats 1500000 in
-- End-to-end cardinality bijection from J45 (ZMod q) to j45CardCountNat needs extra heartbeats.
theorem j45_card_eq_nat (q : ℕ) [Fact q.Prime] [Fact ((5 : ZMod q) ≠ 0)]
    (h2 : (2 : ZMod q) ≠ 0) (h_mum : J45MumfordRep (ZMod q)) :
    ∃ inst : Fintype (J45 (ZMod q)),
      @Fintype.card (J45 (ZMod q)) inst = j45CardCountNat q := by
  have hqp : q.Prime := Fact.out
  have : NeZero q := ⟨hqp.ne_zero⟩
  have hq_pos : 0 < q := hqp.pos
  let R₁ : ZMod q → ZMod q → ZMod q := fun s₁ s₂ =>
    5 * s₁ ^ 4 - 15 * s₁ ^ 2 * s₂ - 25 * s₁ ^ 2 + 5 * s₂ ^ 2 + 25 * s₂ + 20
  let R₀ : ZMod q → ZMod q → ZMod q := fun s₁ s₂ =>
    -5 * s₁ ^ 3 * s₂ + 10 * s₁ * s₂ ^ 2 + 25 * s₁ * s₂ + 25
  let Deg2 := { t : ZMod q × ZMod q × ZMod q × ZMod q //
    t.2.2.1 ^ 2 * t.1 + 2 * t.2.2.1 * t.2.2.2 = R₁ t.1 t.2.1 ∧
    t.2.2.2 ^ 2 - t.2.2.1 ^ 2 * t.2.1 = R₀ t.1 t.2.1 }
  let S := nonZeroDivisors (CoordRing45 (ZMod q))
  let mkU : ∀ (a b : Polynomial (ZMod q)), a.Monic → a ∣ curvePoly45 (ZMod q) - b ^ 2 →
      (FractionalIdeal S (FractionRing (CoordRing45 (ZMod q))))ˣ := fun a b hm hd =>
    Classical.choose (j45_mkUnit_of_mul (j45MumfordIdeal a b) (j45MumfordIdeal a (-b))
      (fun h0 => hm.ne_zero (congrArg QuadraticAlgebra.re h0)) (h_mum.2.2.1 a b hm hd))
  have hmkU : ∀ a b hm hd, (mkU a b hm hd : FractionalIdeal S
      (FractionRing (CoordRing45 (ZMod q)))) = j45MumfordIdeal a b :=
    fun a b hm hd => Classical.choose_spec (j45_mkUnit_of_mul (j45MumfordIdeal a b)
      (j45MumfordIdeal a (-b)) (fun h0 => hm.ne_zero (congrArg QuadraticAlgebra.re h0))
      (h_mum.2.2.1 a b hm hd))
  let e1 : J45 (ZMod q) ≃ { p : Polynomial (ZMod q) × Polynomial (ZMod q) //
      IsReducedMumford45 p.1 p.2 } :=
    { toFun := fun D => ⟨Classical.choose (h_mum.2.2.2 D).exists,
        (Classical.choose_spec (h_mum.2.2.2 D).exists).1⟩
      invFun := fun ⟨p, hr⟩ =>
        Additive.ofMul (ClassGroup.mk _ (mkU p.1 p.2 hr.1 hr.2.2.2))
      left_inv := fun D => by
        dsimp only
        have hs := Classical.choose_spec (h_mum.2.2.2 D).exists
        rcases hs.2 with ⟨U, hU, hD⟩
        have hmk : mkU _ _ hs.1.1 hs.1.2.2.2 = U :=
          Units.ext ((hmkU _ _ hs.1.1 hs.1.2.2.2).trans hU.symm)
        rw [hmk, ← hD]
      right_inv := fun ⟨p, hr⟩ => by
        apply Subtype.ext; dsimp only
        exact (h_mum.2.2.2 _).unique (Classical.choose_spec (h_mum.2.2.2 _).exists)
          ⟨hr, ⟨mkU p.1 p.2 hr.1 hr.2.2.2, hmkU _ _ hr.1 hr.2.2.2, rfl⟩⟩ }
  have hF_eval : ∀ u : ZMod q, (curvePoly45 (ZMod q)).eval u = evalF45Mod q u := fun u => by
    simp [curvePoly45, polyF45, evalF45Mod]
  have hdeg1_red : ∀ u y : ZMod q,
      IsReducedMumford45 (Polynomial.X - Polynomial.C u) (Polynomial.C y) ↔
        y ^ 2 = evalF45Mod q u := fun u y => by
    constructor
    · intro hr; have h := Polynomial.dvd_iff_isRoot.mp hr.2.2.2
      simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C,
        hF_eval] at h
      exact (sub_eq_zero.mp h).symm
    · intro hy
      refine ⟨Polynomial.monic_X_sub_C u, by simp,
        lt_of_le_of_lt Polynomial.degree_C_le (by rw [Polynomial.degree_X_sub_C]; decide), ?_⟩
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_C, hF_eval, hy, sub_self]
  have hdeg2_poly : ∀ s1 s2 : ZMod q,
      let a := Polynomial.X ^ 2 - Polynomial.C s1 * Polynomial.X + Polynomial.C s2
      a.Monic ∧ a.natDegree = 2 ∧ a.coeff 1 = -s1 ∧ a.coeff 0 = s2 := fun s1 s2 => by
    have hlow : (-Polynomial.C s1 * Polynomial.X + Polynomial.C s2).natDegree < 2 := by
      compute_degree!
    have hdeg : (Polynomial.X ^ 2 - Polynomial.C s1 * Polynomial.X + Polynomial.C s2).natDegree =
        2 := by
      rw [show Polynomial.X ^ 2 - Polynomial.C s1 * Polynomial.X + Polynomial.C s2 =
          Polynomial.X ^ 2 + (-Polynomial.C s1 * Polynomial.X + Polynomial.C s2) by ring,
        Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hlow),
        Polynomial.natDegree_X_pow]
    refine ⟨?_, hdeg, by simp [Polynomial.coeff_X_pow], by simp [Polynomial.coeff_X_pow]⟩
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]; simp [Polynomial.coeff_X_pow]
  have hdeg2_red : ∀ s1 s2 b1 b0 : ZMod q,
      IsReducedMumford45 (Polynomial.X ^ 2 - Polynomial.C s1 * Polynomial.X + Polynomial.C s2)
        (Polynomial.C b1 * Polynomial.X + Polynomial.C b0) ↔
        (b1 ^ 2 * s1 + 2 * b1 * b0 = R₁ s1 s2 ∧ b0 ^ 2 - b1 ^ 2 * s2 = R₀ s1 s2) := by
    intro s1 s2 b1 b0
    set a := Polynomial.X ^ 2 - Polynomial.C s1 * Polynomial.X + Polynomial.C s2
    set b := Polynomial.C b1 * Polynomial.X + Polynomial.C b0
    have ha := hdeg2_poly s1 s2
    have ha_deg : a.degree = (2 : ℕ) := by rw [Polynomial.degree_eq_natDegree ha.1.ne_zero, ha.2.1]
    have hlin_lt : ∀ r1 r0 : ZMod q,
        (Polynomial.C r1 * Polynomial.X + Polynomial.C r0).degree < a.degree := fun r1 r0 => by
      rw [ha_deg, Polynomial.degree_lt_iff_coeff_zero]; intro n hn
      rcases n with _ | _ | n <;> [omega; omega; simp]
    set rem1 := R₁ s1 s2 - (b1 ^ 2 * s1 + 2 * b1 * b0)
    set rem0 := R₀ s1 s2 - (b0 ^ 2 - b1 ^ 2 * s2)
    let Q : Polynomial (ZMod q) := Polynomial.C 5 * Polynomial.X ^ 3 +
      Polynomial.C (5 * s1) * Polynomial.X ^ 2 +
      Polynomial.C (5 * s1 ^ 2 - 5 * s2 - 25) * Polynomial.X +
      Polynomial.C (5 * s1 ^ 3 - 10 * s1 * s2 - 25 * s1 - b1 ^ 2)
    have hdiv : curvePoly45 (ZMod q) - b ^ 2 =
        a * Q + (Polynomial.C rem1 * Polynomial.X + Polynomial.C rem0) := by
      simp only [curvePoly45, polyF45, a, b, Q, rem1, rem0, R₁, R₀, map_add, map_sub, map_mul,
        map_pow, map_neg, map_ofNat]; ring
    constructor
    · intro hr
      have h0 : Polynomial.C rem1 * Polynomial.X + Polynomial.C rem0 = 0 :=
        Polynomial.eq_zero_of_dvd_of_degree_lt (by
          rw [show Polynomial.C rem1 * Polynomial.X + Polynomial.C rem0 =
            (curvePoly45 (ZMod q) - b ^ 2) - a * Q by linear_combination -hdiv]
          exact dvd_sub hr.2.2.2 (dvd_mul_right a Q)) (hlin_lt rem1 rem0)
      have h1 : rem1 = 0 := by
        simpa [Polynomial.coeff_X] using congrArg (fun p : Polynomial (ZMod q) => p.coeff 1) h0
      have h2' : rem0 = 0 := by
        simpa [Polynomial.coeff_X] using congrArg (fun p : Polynomial (ZMod q) => p.coeff 0) h0
      exact ⟨(sub_eq_zero.mp h1).symm, (sub_eq_zero.mp h2').symm⟩
    · rintro ⟨h1, h2'⟩
      refine ⟨ha.1, ha.2.1.le, hlin_lt b1 b0, ⟨Q, ?_⟩⟩
      rw [hdiv]; dsimp only [rem1, rem0]
      rw [sub_eq_zero.mpr h1.symm, sub_eq_zero.mpr h2'.symm]; simp
  let e2 : { p : Polynomial (ZMod q) × Polynomial (ZMod q) // IsReducedMumford45 p.1 p.2 } ≃
      (Unit ⊕ (Σ u : ZMod q, { y : ZMod q // y ^ 2 = evalF45Mod q u })) ⊕ Deg2 :=
    { toFun := fun ⟨(a, b), hr⟩ =>
        if h0 : a.natDegree = 0 then Sum.inl (Sum.inl ())
        else if h1 : a.natDegree = 1 then
          Sum.inl (Sum.inr ⟨-a.coeff 0, ⟨b.coeff 0, (hdeg1_red _ _).mp <| by
            have ha := poly_deg1_eq hr.1 h1
            have hda : a.degree = (1 : WithBot ℕ) := by
              rw [Polynomial.degree_eq_natDegree hr.1.ne_zero, h1]; rfl
            have hb := ts_poly_deg_lt1_eq (hda ▸ hr.2.2.1)
            rwa [← ha, ← hb]⟩⟩)
        else
          Sum.inr ⟨(-a.coeff 1, a.coeff 0, b.coeff 1, b.coeff 0), (hdeg2_red _ _ _ _).mp <| by
            have hle2 : a.natDegree ≤ 2 := hr.2.1
            have h2' : a.natDegree = 2 := by omega
            have ha := poly_deg2_eq hr.1 h2'
            have hda : a.degree = (2 : WithBot ℕ) := by
              rw [Polynomial.degree_eq_natDegree hr.1.ne_zero, h2']; rfl
            have hb := ts_poly_deg_lt2_eq (hda ▸ hr.2.2.1)
            rwa [← ha, ← hb]⟩
      invFun := fun s => match s with
        | Sum.inl (Sum.inl ()) => ⟨(1, 0), (j45_zero_class (ZMod q)).1⟩
        | Sum.inl (Sum.inr ⟨u, ⟨y, hy⟩⟩) =>
            ⟨(Polynomial.X - Polynomial.C u, Polynomial.C y), (hdeg1_red u y).mpr hy⟩
        | Sum.inr ⟨(s1, s2, b1, b0), h⟩ =>
            ⟨(Polynomial.X ^ 2 - Polynomial.C s1 * Polynomial.X + Polynomial.C s2,
              Polynomial.C b1 * Polynomial.X + Polynomial.C b0), (hdeg2_red s1 s2 b1 b0).mpr h⟩
      left_inv := fun ⟨⟨a, b⟩, hr⟩ => by
        dsimp only; split_ifs with h0 h1
        · apply Subtype.ext
          have ha1 : a = 1 := Polynomial.eq_one_of_monic_natDegree_zero hr.1 h0
          have hb0 : b = 0 := poly_deg_lt0_eq (by
            have hlt : b.degree < a.degree := hr.2.2.1
            rwa [ha1, Polynomial.degree_one] at hlt)
          exact Prod.ext ha1.symm hb0.symm
        · apply Subtype.ext
          have hda : a.degree = (1 : WithBot ℕ) := by
            rw [Polynomial.degree_eq_natDegree hr.1.ne_zero, h1]; rfl
          exact Prod.ext (poly_deg1_eq hr.1 h1).symm (ts_poly_deg_lt1_eq (hda ▸ hr.2.2.1)).symm
        · apply Subtype.ext
          have hle2 : a.natDegree ≤ 2 := hr.2.1
          have h2' : a.natDegree = 2 := by omega
          have hda : a.degree = (2 : WithBot ℕ) := by
            rw [Polynomial.degree_eq_natDegree hr.1.ne_zero, h2']; rfl
          exact Prod.ext (poly_deg2_eq hr.1 h2').symm (ts_poly_deg_lt2_eq (hda ▸ hr.2.2.1)).symm
      right_inv := by
        rintro ((⟨⟩ | ⟨u, ⟨y, hy⟩⟩) | ⟨⟨s1, s2, b1, b0⟩, h⟩)
        · simp
        · dsimp only
          simp only [Polynomial.natDegree_X_sub_C, one_ne_zero, ↓reduceDIte]
          apply congrArg Sum.inl; apply congrArg Sum.inr
          have hu : -(Polynomial.X - Polynomial.C u).coeff 0 = u := by simp
          refine Sigma.ext hu ((Subtype.heq_iff_coe_eq (fun z => by
            dsimp only; rw [hu])).mpr (by simp))
        · dsimp only; have ha := hdeg2_poly s1 s2
          simp only [ha.2.1, OfNat.ofNat_ne_zero, (by decide : (2 : ℕ) ≠ 1), ↓reduceDIte]
          apply congrArg Sum.inr; apply Subtype.ext
          have hb1 : (Polynomial.C b1 * Polynomial.X + Polynomial.C b0).coeff 1 = b1 := by simp
          have hb0 : (Polynomial.C b1 * Polynomial.X + Polynomial.C b0).coeff 0 = b0 := by simp
          simp only [ha.2.2.1, ha.2.2.2, hb1, hb0, neg_neg] }
  let e := e1.trans e2
  let inst : Fintype (J45 (ZMod q)) := Fintype.ofEquiv _ e.symm
  refine ⟨inst, ?_⟩
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum, Fintype.card_unique,
    Fintype.card_sigma]
  have hzsum : ∀ f : ZMod q → ℕ, (∑ u : ZMod q, f u) = j45SumRange q (fun i => f (i : ZMod q)) := by
    intro f; rw [j45SumRange_eq, ← Fin.sum_univ_eq_sum_range]
    refine Fintype.sum_equiv
      ⟨fun u : ZMod q => ⟨u.val, u.val_lt⟩, fun i : Fin q => (i.val : ZMod q),
        fun u => ZMod.natCast_zmod_val u, fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)⟩
      _ _ fun u => congrArg f (ZMod.natCast_zmod_val u).symm
  have hlt_eq : ∀ a b : ℕ, a < q → b < q → (((a : ZMod q) = (b : ZMod q)) ↔ a = b) := by
    intro a b ha hb; constructor
    · intro h; have hv := congrArg ZMod.val h
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
    · rintro rfl; rfl
  have hsub_cast : ∀ c : ℕ, ((q - c % q : ℕ) : ZMod q) = -(c : ZMod q) := fun c => by
    rw [Nat.cast_sub (le_of_lt (Nat.mod_lt c hq_pos)), ZMod.natCast_self,
      ZMod.natCast_mod, zero_sub]
  have hsq_card : ∀ aN : ℕ, aN < q →
      Fintype.card { y : ZMod q // y ^ 2 = (aN : ZMod q) } = j45CountSqNat q aN := by
    intro aN haN
    rw [Fintype.card_subtype, Finset.card_filter, hzsum, j45CountSqNat, j45SumRange_eq,
      j45SumRange_eq]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hsq : ((y : ZMod q) ^ 2 = (aN : ZMod q)) ↔ ((y * y) % q == aN) = true := by
      rw [beq_iff_eq, ← hlt_eq ((y * y) % q) aN (Nat.mod_lt _ hq_pos) haN,
        ZMod.natCast_mod, Nat.cast_mul, sq]
    by_cases h : (y : ZMod q) ^ 2 = (aN : ZMod q)
    · simp [h, hsq.mp h]
    · simp [h, show ((y * y) % q == aN) = false from Bool.eq_false_iff.mpr fun ht => h (hsq.mpr ht)]
  have hdeg1_eq : (∑ u : ZMod q, Fintype.card { y : ZMod q // y ^ 2 = evalF45Mod q u }) =
      j45SumRange q fun u => j45CountSqNat q (j45EvalFNat q u) := by
    rw [hzsum, j45SumRange_eq, j45SumRange_eq]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hev : ((j45EvalFNat q u : ℕ) : ZMod q) = evalF45Mod q (u : ZMod q) := by
      dsimp only [j45EvalFNat, evalF45Mod]; simp only [j45ForceNat_eq, ZMod.natCast_mod,
        Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, hsub_cast]; ring
    have hlt : j45EvalFNat q u < q := by
      dsimp only [j45EvalFNat]; simp only [j45ForceNat_eq]; exact Nat.mod_lt _ hq_pos
    rw [← hev, hsq_card _ hlt]
  have hdeg2_fib : ∀ s₁ s₂ : ZMod q,
      Fintype.card { b : ZMod q × ZMod q //
        b.1 ^ 2 * s₁ + 2 * b.1 * b.2 = R₁ s₁ s₂ ∧ b.2 ^ 2 - b.1 ^ 2 * s₂ = R₀ s₁ s₂ } =
      (if R₁ s₁ s₂ = 0 then Fintype.card { y : ZMod q // y ^ 2 = R₀ s₁ s₂ } else 0) +
      Fintype.card { b₁ : ZMod q // b₁ ≠ 0 ∧
        (R₁ s₁ s₂ - b₁ ^ 2 * s₁) ^ 2 = 4 * b₁ ^ 2 * (R₀ s₁ s₂ + b₁ ^ 2 * s₂) } := by
    intro s₁ s₂
    let Fib := { b : ZMod q × ZMod q //
      b.1 ^ 2 * s₁ + 2 * b.1 * b.2 = R₁ s₁ s₂ ∧ b.2 ^ 2 - b.1 ^ 2 * s₂ = R₀ s₁ s₂ }
    let F0 := { b₀ : ZMod q // 0 = R₁ s₁ s₂ ∧ b₀ ^ 2 = R₀ s₁ s₂ }
    let Fnz := { b₁ : ZMod q // b₁ ≠ 0 ∧
      (R₁ s₁ s₂ - b₁ ^ 2 * s₁) ^ 2 = 4 * b₁ ^ 2 * (R₀ s₁ s₂ + b₁ ^ 2 * s₂) }
    let ef : Fib ≃ F0 ⊕ Fnz :=
      { toFun := fun ⟨⟨b₁, b₀⟩, h1, h2'⟩ =>
          if hb : b₁ = 0 then
            Sum.inl ⟨b₀, by subst hb; exact ⟨by simpa using h1, by simpa using h2'⟩⟩
          else Sum.inr ⟨b₁, hb, by
            dsimp only at h1 h2'
            have h2b : 2 * b₁ * b₀ = R₁ s₁ s₂ - b₁ ^ 2 * s₁ := by linear_combination h1
            rw [← h2b]; linear_combination 4 * b₁ ^ 2 * h2'⟩
        invFun := fun s => match s with
          | Sum.inl ⟨b₀, h1, h2'⟩ => ⟨(0, b₀), by simp [← h1], by simp [h2']⟩
          | Sum.inr ⟨b₁, hb, hsq⟩ =>
              have h2b : 2 * b₁ ≠ 0 := mul_ne_zero h2 hb
              ⟨(b₁, (R₁ s₁ s₂ - b₁ ^ 2 * s₁) / (2 * b₁)),
                by field_simp [h2b]; ring, by field_simp [h2b]; linear_combination hsq⟩
        left_inv := fun ⟨⟨b₁, b₀⟩, h1, h2'⟩ => by
          dsimp only; split_ifs with hb
          · subst hb; rfl
          · apply Subtype.ext; dsimp only at h1 ⊢; refine Prod.ext rfl ?_
            have h2b : 2 * b₁ ≠ 0 := mul_ne_zero h2 hb
            field_simp [h2b]; linear_combination -h1
        right_inv := by
          rintro (⟨b₀, h1, h2'⟩ | ⟨b₁, hb, hsq⟩)
          · simp
          · simp [hb] }
    rw [Fintype.card_congr ef, Fintype.card_sum]
    congr 1
    by_cases hr1 : R₁ s₁ s₂ = 0
    · rw [if_pos hr1]
      exact Fintype.card_congr
        ⟨fun ⟨b₀, _, h⟩ => ⟨b₀, h⟩, fun ⟨b₀, h⟩ => ⟨b₀, hr1.symm, h⟩,
          fun ⟨_, _, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
    · rw [if_neg hr1]
      have : IsEmpty F0 := ⟨fun ⟨_, h, _⟩ => hr1 h.symm⟩
      exact Fintype.card_eq_zero
  have hdeg2_eq : Fintype.card Deg2 = j45Deg2CountNat q := by
    let es : Deg2 ≃ Σ p : ZMod q × ZMod q, { b : ZMod q × ZMod q //
        b.1 ^ 2 * p.1 + 2 * b.1 * b.2 = R₁ p.1 p.2 ∧ b.2 ^ 2 - b.1 ^ 2 * p.2 = R₀ p.1 p.2 } :=
      ⟨fun ⟨(s1, s2, b1, b0), h⟩ => ⟨(s1, s2), ⟨(b1, b0), h⟩⟩,
       fun ⟨(s1, s2), ⟨(b1, b0), h⟩⟩ => ⟨(s1, s2, b1, b0), h⟩,
       fun ⟨⟨_, _, _, _⟩, _⟩ => rfl, fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, _⟩⟩ => rfl⟩
    rw [Fintype.card_congr es, Fintype.card_sigma, Fintype.sum_prod_type]
    simp_rw [hdeg2_fib]
    dsimp only [j45Deg2CountNat]; simp only [j45ForceNat_eq]
    rw [hzsum, j45SumRange_eq, j45SumRange_eq]
    refine Finset.sum_congr rfl fun s1 _ => ?_
    rw [hzsum, j45SumRange_eq, j45SumRange_eq]
    refine Finset.sum_congr rfl fun s2 _ => ?_
    set r1N := (5 * ((s1 * s1 % q * (s1 * s1 % q)) % q) +
      (q - 15 % q) * (s1 * s1 % q * s2 % q) + (q - 25 % q) * (s1 * s1 % q) +
      5 * (s2 * s2 % q) + 25 * s2 + 20) % q
    set r0N := ((q - 5 % q) * (s1 * s1 % q * s1 % q * s2 % q) +
      10 * (s1 * (s2 * s2 % q) % q) + 25 * (s1 * s2 % q) + 25) % q
    have hr1_lt : r1N < q := Nat.mod_lt _ hq_pos
    have hr0_lt : r0N < q := Nat.mod_lt _ hq_pos
    have hr1_c : (r1N : ZMod q) = R₁ (s1 : ZMod q) (s2 : ZMod q) := by
      dsimp only [r1N, R₁]; simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, hsub_cast]; ring
    have hr0_c : (r0N : ZMod q) = R₀ (s1 : ZMod q) (s2 : ZMod q) := by
      dsimp only [r0N, R₀]; simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, hsub_cast]; ring
    congr 1
    · rw [← hr1_c, ← hr0_c, hsq_card r0N hr0_lt]
      have h0 : ((r1N : ZMod q) = 0) ↔ (r1N == 0) = true := by
        rw [beq_iff_eq]; simpa using hlt_eq r1N 0 hr1_lt hq_pos
      by_cases h : (r1N : ZMod q) = 0
      · simp [h, h0.mp h]
      · simp [h, show (r1N == 0) = false from Bool.eq_false_iff.mpr fun ht => h (h0.mpr ht)]
    · rw [Fintype.card_subtype, Finset.card_filter, hzsum, j45SumRange_eq, j45SumRange_eq]
      have hsplit : ∀ f : ℕ → ℕ,
          ∑ i ∈ Finset.range q, f i = f 0 + ∑ b0 ∈ Finset.range (q - 1), f (b0 + 1) := by
        intro f
        rw [show Finset.range q = Finset.range ((q - 1) + 1) by congr 1; omega,
          Finset.sum_range_succ', add_comm]
      rw [hsplit]
      simp only [Nat.cast_zero, ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun b0 hb0 => ?_
      rw [Finset.mem_range] at hb0
      have hb_ne : ((b0 + 1 : ℕ) : ZMod q) ≠ 0 := by
        intro h0
        have := (hlt_eq (b0 + 1) 0 (by omega) hq_pos).mp (by simpa using h0)
        omega
      set wN := ((b0 + 1) * (b0 + 1)) % q
      set dN := (r1N + (q - (wN * s1) % q)) % q
      have hw_c : (wN : ZMod q) = ((b0 + 1 : ℕ) : ZMod q) ^ 2 := by
        simp only [wN, ZMod.natCast_mod, Nat.cast_mul]; ring
      have hd_c : (dN : ZMod q) = R₁ (s1 : ZMod q) (s2 : ZMod q) -
          ((b0 + 1 : ℕ) : ZMod q) ^ 2 * (s1 : ZMod q) := by
        simp only [dN, ZMod.natCast_mod, Nat.cast_add, hsub_cast, hr1_c, Nat.cast_mul, hw_c]; ring
      have hlhs_c : (((dN * dN) % q : ℕ) : ZMod q) =
          (R₁ (s1 : ZMod q) (s2 : ZMod q) - ((b0 + 1 : ℕ) : ZMod q) ^ 2 * (s1 : ZMod q)) ^ 2 := by
        simp only [ZMod.natCast_mod, Nat.cast_mul, hd_c]; ring
      have hrhs_c : (((4 * wN * (r0N + wN * s2)) % q : ℕ) : ZMod q) =
          4 * ((b0 + 1 : ℕ) : ZMod q) ^ 2 *
            (R₀ (s1 : ZMod q) (s2 : ZMod q) + ((b0 + 1 : ℕ) : ZMod q) ^ 2 * (s2 : ZMod q)) := by
        simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, hw_c, hr0_c]
      have heq_iff : ((R₁ (s1 : ZMod q) (s2 : ZMod q) -
            ((b0 + 1 : ℕ) : ZMod q) ^ 2 * (s1 : ZMod q)) ^ 2 =
          4 * ((b0 + 1 : ℕ) : ZMod q) ^ 2 *
            (R₀ (s1 : ZMod q) (s2 : ZMod q) + ((b0 + 1 : ℕ) : ZMod q) ^ 2 * (s2 : ZMod q))) ↔
          ((dN * dN) % q == (4 * wN * (r0N + wN * s2)) % q) = true := by
        rw [beq_iff_eq, ← hlhs_c, ← hrhs_c,
          hlt_eq _ _ (Nat.mod_lt _ hq_pos) (Nat.mod_lt _ hq_pos)]
      by_cases h : (R₁ (s1 : ZMod q) (s2 : ZMod q) -
          ((b0 + 1 : ℕ) : ZMod q) ^ 2 * (s1 : ZMod q)) ^ 2 =
        4 * ((b0 + 1 : ℕ) : ZMod q) ^ 2 *
          (R₀ (s1 : ZMod q) (s2 : ZMod q) + ((b0 + 1 : ℕ) : ZMod q) ^ 2 * (s2 : ZMod q))
      · rw [if_pos ⟨hb_ne, h⟩, if_pos (heq_iff.mp h)]
      · rw [if_neg (fun ⟨_, h'⟩ => h h'), if_neg (fun ht => h (heq_iff.mpr ht))]
  rw [hdeg1_eq, hdeg2_eq]; rfl

theorem j45_card_3 : j45CardCountNat 3 = 27 := by decide +kernel
theorem j45_card_13 : j45CardCountNat 13 = 276 := by decide +kernel
theorem j45_card_17 : j45CardCountNat 17 = 342 := by decide +kernel
theorem j45_card_23 : j45CardCountNat 23 = 720 := by decide +kernel

end SingmastersConjecture
