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

def pForceNat {α : Type} : ℕ → (ℕ → α) → α
  | 0, k => k 0
  | n + 1, k => k (n + 1)

def pForceList {α : Type} : List ℕ → (List ℕ → α) → α
  | [], k => k []
  | c :: cs, k => pForceNat c fun c' => pForceList cs fun cs' => k (c' :: cs')

def pNorm (q : ℕ) : List ℕ → List ℕ
  | [] => []
  | c :: cs =>
    pForceList (pNorm q cs) fun cs' =>
    pForceNat (c % q) fun c' =>
    if cs'.isEmpty && c' == 0 then [] else c' :: cs'

def pAddAux (q : ℕ) : List ℕ → List ℕ → List ℕ
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => pForceNat ((a + b) % q) fun c => c :: pAddAux q as bs

def pAdd (q : ℕ) (a b : List ℕ) : List ℕ := pNorm q (pAddAux q a b)
def pNeg (q : ℕ) (a : List ℕ) : List ℕ := pNorm q (a.map fun c => (q - c % q) % q)
def pSub (q : ℕ) (a b : List ℕ) : List ℕ := pAdd q a (pNeg q b)
def pScale (q c : ℕ) (a : List ℕ) : List ℕ :=
  pForceNat (c % q) fun c' => pNorm q (a.map fun x => (c' * x) % q)

def pShift : ℕ → List ℕ → List ℕ
  | 0, a => a
  | n + 1, a => 0 :: pShift n a

def pMulAux (q : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | c :: cs, b => pAddAux q (b.map fun x => (c * x) % q) (0 :: pMulAux q cs b)

def pMul (q : ℕ) (a b : List ℕ) : List ℕ := pNorm q (pMulAux q a b)

def pLead : List ℕ → ℕ
  | [] => 0
  | [c] => c
  | _ :: cs => pLead cs

def pRemMonicAux (q : ℕ) : ℕ → List ℕ → List ℕ → List ℕ
  | 0, a, _ => a
  | fuel + 1, a, m =>
    if a.length < m.length then a
    else
      pForceNat (pLead a) fun c =>
      let sh := a.length - m.length
      pForceList (pSub q a (pShift sh (pScale q c m))) fun a' =>
      pRemMonicAux q fuel a' m

def pRemMonic (q : ℕ) (a m : List ℕ) : List ℕ :=
  pForceList (pNorm q a) fun a' => pRemMonicAux q (a'.length + 1) a' m

def pDvdMonic (q : ℕ) (m a : List ℕ) : Bool := (pRemMonic q a m).isEmpty

def pCurveF (q : ℕ) : List ℕ := pNorm q [25 % q, 20 % q, 0, (q - 25 % q) % q, 0, 5 % q]

def pIsMumford (q : ℕ) (p : List ℕ × List ℕ) : Bool :=
  pNorm q p.1 == p.1 && pLead p.1 == 1 &&
  pDvdMonic q p.1 (pSub q (pCurveF q) (pMul q p.2 p.2))

inductive J45StepCert where
  | comp (d : List ℕ)
  | red (p : List ℕ)

def pCheckStep (q : ℕ) (p₁ p₂ p₃ : List ℕ × List ℕ) (cert : J45StepCert) : Bool :=
  pIsMumford q p₃ &&
  let a₁ := p₁.1; let b₁ := p₁.2
  let a₂ := p₂.1; let b₂ := p₂.2
  let a₃ := p₃.1; let b₃ := p₃.2
  match cert with
  | .comp d =>
    pNorm q d == d && pLead d == 1 &&
    pForceList (pMul q d a₃) fun da₃ =>
    pMul q d da₃ == pMul q a₁ a₂ &&
    pDvdMonic q d a₁ && pDvdMonic q d a₂ && pDvdMonic q d (pAdd q b₁ b₂) &&
    pDvdMonic q da₃ (pMul q a₁ (pSub q b₃ b₂)) &&
    pDvdMonic q da₃ (pMul q a₂ (pSub q b₃ b₁)) &&
    pDvdMonic q da₃ (pSub q (pAdd q (pCurveF q) (pMul q b₁ b₂)) (pMul q (pAdd q b₁ b₂) b₃))
  | .red p =>
    pForceList (pSub q (pMul q p p) (pCurveF q)) fun lhs =>
    pForceNat (pLead lhs) fun c =>
    0 < c && c < q &&
    pScale q c (pMul q (pMul q a₁ a₂) a₃) == lhs &&
    pDvdMonic q a₁ (pAdd q p b₁) &&
    pDvdMonic q a₂ (pAdd q p b₂) &&
    pDvdMonic q a₃ (pSub q p b₃)

def pCheckChainStep (q : ℕ) (base : List ℕ × List ℕ)
    (st : Bool × ℕ × (List ℕ × List ℕ)) (s : Bool × (List ℕ × List ℕ) × J45StepCert) :
    Bool × ℕ × (List ℕ × List ℕ) :=
  if !st.1 then st
  else if s.1 then (pCheckStep q st.2.2 base s.2.1 s.2.2, st.2.1 + 1, s.2.1)
  else (pCheckStep q st.2.2 st.2.2 s.2.1 s.2.2, 2 * st.2.1, s.2.1)

def pCheckChain (q : ℕ) (base : List ℕ × List ℕ)
    (steps : List (Bool × (List ℕ × List ℕ) × J45StepCert)) : Bool × ℕ × (List ℕ × List ℕ) :=
  steps.foldl (pCheckChainStep q base) (true, 1, base)

def pBasisNat (q : ℕ) : Fin 4 → List ℕ × List ℕ :=
  ![([2 % q, 1], [5 % q]), ([1 % q, 1], [5 % q]),
    ([0, 1], [5 % q]), ([(q - 1 % q) % q, 1], [5 % q])]

def pTargetNat (g g2 : List ℕ × List ℕ) (r : ℕ) : List ℕ × List ℕ :=
  if r = 0 then ([1], []) else if r = 1 then g else g2

noncomputable def pToPoly (q : ℕ) (l : List ℕ) : Polynomial (ZMod q) :=
  l.foldr (fun (c : ℕ) acc => Polynomial.C (c : ZMod q) + Polynomial.X * acc) 0

private theorem pForceNat_eq {α : Type} (n : ℕ) (k : ℕ → α) : pForceNat n k = k n := by
  cases n <;> rfl

private theorem pForceList_eq {α : Type} (l : List ℕ) (k : List ℕ → α) : pForceList l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons _ _ ih => simp only [pForceList, pForceNat_eq, ih]

private theorem pToPoly_nil (q : ℕ) : pToPoly q [] = 0 := rfl
private theorem pToPoly_cons (q c : ℕ) (cs : List ℕ) :
    pToPoly q (c :: cs) = Polynomial.C (c : ZMod q) + Polynomial.X * pToPoly q cs := rfl

private theorem pToPoly_norm (q : ℕ) (l : List ℕ) : pToPoly q (pNorm q l) = pToPoly q l := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    simp only [pNorm, pForceList_eq, pForceNat_eq]
    split_ifs with h
    · simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
      have h0 : (c : ZMod q) = 0 := by rw [← ZMod.natCast_mod, h.2, Nat.cast_zero]
      have hcs : pToPoly q cs = 0 := by rw [← ih, h.1]; rfl
      rw [pToPoly_nil, pToPoly_cons, h0, hcs, map_zero, mul_zero, add_zero]
    · rw [pToPoly_cons, pToPoly_cons, ZMod.natCast_mod, ih]

private theorem pToPoly_addAux (q : ℕ) (a b : List ℕ) :
    pToPoly q (pAddAux q a b) = pToPoly q a + pToPoly q b := by
  induction a generalizing b with
  | nil => simp [pAddAux, pToPoly_nil]
  | cons x xs ih =>
    cases b with
    | nil => simp [pAddAux, pToPoly_nil]
    | cons y ys =>
      simp only [pAddAux, pForceNat_eq, pToPoly_cons, ZMod.natCast_mod, Nat.cast_add, map_add,
        ih ys]
      ring

private theorem pToPoly_add (q : ℕ) (a b : List ℕ) :
    pToPoly q (pAdd q a b) = pToPoly q a + pToPoly q b := by
  rw [pAdd, pToPoly_norm, pToPoly_addAux]

private theorem pToPoly_neg (q : ℕ) [NeZero q] (a : List ℕ) :
    pToPoly q (pNeg q a) = -pToPoly q a := by
  have hsub : ∀ c : ℕ, ((q - c % q : ℕ) : ZMod q) = -(c : ZMod q) := fun c => by
    rw [Nat.cast_sub (le_of_lt (Nat.mod_lt c (NeZero.pos q))), ZMod.natCast_self,
      ZMod.natCast_mod, zero_sub]
  rw [pNeg, pToPoly_norm]
  induction a with
  | nil => simp [pToPoly_nil]
  | cons c cs ih =>
    simp only [List.map_cons, pToPoly_cons, ZMod.natCast_mod, hsub, map_neg, ih]; ring

private theorem pToPoly_sub (q : ℕ) [NeZero q] (a b : List ℕ) :
    pToPoly q (pSub q a b) = pToPoly q a - pToPoly q b := by
  rw [pSub, pToPoly_add, pToPoly_neg, sub_eq_add_neg]

private theorem pToPoly_map_scale (q c : ℕ) (a : List ℕ) :
    pToPoly q (a.map fun x => (c * x) % q) = Polynomial.C (c : ZMod q) * pToPoly q a := by
  induction a with
  | nil => simp [pToPoly_nil]
  | cons x xs ih =>
    simp only [List.map_cons, pToPoly_cons, ZMod.natCast_mod, Nat.cast_mul, map_mul, ih]; ring

private theorem pToPoly_scale (q c : ℕ) (a : List ℕ) :
    pToPoly q (pScale q c a) = Polynomial.C (c : ZMod q) * pToPoly q a := by
  simp only [pScale, pForceNat_eq, pToPoly_norm, pToPoly_map_scale, ZMod.natCast_mod]

private theorem pToPoly_shift (q n : ℕ) (a : List ℕ) :
    pToPoly q (pShift n a) = Polynomial.X ^ n * pToPoly q a := by
  induction n with
  | zero => simp [pShift]
  | succ n ih =>
    simp only [pShift, pToPoly_cons, Nat.cast_zero, map_zero, zero_add, ih, pow_succ']; ring

private theorem pToPoly_mul (q : ℕ) (a b : List ℕ) :
    pToPoly q (pMul q a b) = pToPoly q a * pToPoly q b := by
  rw [pMul, pToPoly_norm]
  induction a with
  | nil => simp [pMulAux, pToPoly_nil]
  | cons c cs ih =>
    simp only [pMulAux, pToPoly_addAux, pToPoly_map_scale, pToPoly_cons, Nat.cast_zero, map_zero,
      zero_add, ih]
    ring

private theorem pToPoly_curveF (q : ℕ) [NeZero q] :
    pToPoly q (pCurveF q) = curvePoly45 (ZMod q) := by
  have hsub : ((q - 25 % q : ℕ) : ZMod q) = -(25 : ZMod q) := by
    rw [Nat.cast_sub (le_of_lt (Nat.mod_lt 25 (NeZero.pos q))), ZMod.natCast_self,
      ZMod.natCast_mod, zero_sub, Nat.cast_ofNat]
  rw [pCurveF, pToPoly_norm]
  simp only [pToPoly_cons, pToPoly_nil, ZMod.natCast_mod, hsub, curvePoly45,
    polyF45, Nat.cast_ofNat, Nat.cast_zero, map_ofNat, map_neg, map_zero]
  ring

private theorem pToPoly_monic (q : ℕ) [Fact q.Prime] {l : List ℕ}
    (hnorm : pNorm q l = l) (hlead : pLead l = 1) : (pToPoly q l).Monic := by
  induction l with
  | nil => simp [pLead] at hlead
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp only [pLead] at hlead; subst hlead
      simp [pToPoly_cons, pToPoly_nil]
    | cons d ds =>
      have hdnorm : pNorm q (d :: ds) = d :: ds := by
        conv_lhs at hnorm => unfold pNorm
        simp only [pForceList_eq, pForceNat_eq] at hnorm
        by_cases hcond : ((pNorm q (d :: ds)).isEmpty && (c % q == 0)) = true
        · rw [if_pos hcond] at hnorm; simp at hnorm
        · rw [if_neg hcond] at hnorm; exact (List.cons.inj hnorm).2
      have hmon : (pToPoly q (d :: ds)).Monic := ih hdnorm hlead
      have hXmon : (Polynomial.X * pToPoly q (d :: ds)).Monic := Polynomial.monic_X.mul hmon
      have hdeg : (Polynomial.C (c : ZMod q)).natDegree <
          (Polynomial.X * pToPoly q (d :: ds)).natDegree := by
        rw [Polynomial.natDegree_C, Polynomial.natDegree_X_mul hmon.ne_zero]; omega
      change (Polynomial.C (c : ZMod q) + Polynomial.X * pToPoly q (d :: ds)).Monic
      rw [Polynomial.Monic.def, Polynomial.leadingCoeff_add_of_degree_lt
        (Polynomial.degree_lt_degree hdeg), hXmon.leadingCoeff]

private theorem pDvdMonic_sound (q : ℕ) [NeZero q] {m a : List ℕ}
    (h : pDvdMonic q m a = true) : pToPoly q m ∣ pToPoly q a := by
  have haux : ∀ fuel x, pToPoly q m ∣ pToPoly q x - pToPoly q (pRemMonicAux q fuel x m) := by
    intro fuel; induction fuel with
    | zero => intro x; simp [pRemMonicAux]
    | succ fuel ih =>
      intro x; simp only [pRemMonicAux]
      split_ifs
      · simp
      · simp only [pForceNat_eq, pForceList_eq]
        set x' := pSub q x (pShift (x.length - m.length) (pScale q (pLead x) m))
        have hstep : pToPoly q x - pToPoly q x' =
            Polynomial.X ^ (x.length - m.length) * Polynomial.C (pLead x : ZMod q) *
              pToPoly q m := by
          simp only [x', pToPoly_sub, pToPoly_shift, pToPoly_scale]; ring
        have hsum : pToPoly q x - pToPoly q (pRemMonicAux q fuel x' m) =
            (pToPoly q x - pToPoly q x') +
              (pToPoly q x' - pToPoly q (pRemMonicAux q fuel x' m)) := by
          ring
        rw [hsum, hstep]
        exact dvd_add (dvd_mul_left _ _) (ih x')
  simp only [pDvdMonic, List.isEmpty_iff, pRemMonic, pForceList_eq] at h
  have hdvd := haux ((pNorm q a).length + 1) (pNorm q a)
  rw [h, pToPoly_norm] at hdvd
  simpa [pToPoly] using hdvd

set_option maxHeartbeats 400000 in
-- Checking principal-ideal reduction over CoordRing45 (ZMod q) uses extra algebraic heartbeats.
private theorem j45_red_principal (q : ℕ) [Fact q.Prime] [Fact ((5 : ZMod q) ≠ 0)]
    {A₁ B₁ A₂ B₂ A₃ B₃ P : Polynomial (ZMod q)} {c : ZMod q}
    (hc_ne : c ≠ 0) (hA123_ne : (⟨A₁ * A₂ * A₃, 0⟩ : CoordRing45 (ZMod q)) ≠ 0)
    (hprod_conj :
      (j45MumfordIdeal A₁ B₁ * j45MumfordIdeal A₂ B₂ * j45MumfordIdeal A₃ (-B₃)) *
        Ideal.map quadAlgConj
          (j45MumfordIdeal A₁ B₁ * j45MumfordIdeal A₂ B₂ * j45MumfordIdeal A₃ (-B₃)) =
        Ideal.span {(⟨A₁ * A₂ * A₃, 0⟩ : CoordRing45 (ZMod q))})
    (hnorm : P ^ 2 - curvePoly45 (ZMod q) = Polynomial.C c * (A₁ * A₂ * A₃))
    (hd1 : A₁ ∣ P + B₁) (hd2 : A₂ ∣ P + B₂) (hd3 : A₃ ∣ P - B₃) :
    j45MumfordIdeal A₁ B₁ * j45MumfordIdeal A₂ B₂ * j45MumfordIdeal A₃ (-B₃) =
      Ideal.span {(⟨P, 1⟩ : CoordRing45 (ZMod q))} := by
  set F := curvePoly45 (ZMod q)
  let φ : CoordRing45 (ZMod q) → Polynomial (ZMod q) := fun w => w.re - w.im * P
  have hφ_mul : ∀ x y : CoordRing45 (ZMod q),
      φ (x * y) = φ x * φ y - (P ^ 2 - F) * x.im * y.im := fun x y => by
    dsimp only [φ, F]; simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; ring
  let Jdiv : ∀ g : Polynomial (ZMod q), g ∣ P ^ 2 - F → Ideal (CoordRing45 (ZMod q)) :=
    fun g hg =>
    { carrier := { w | g ∣ φ w }
      zero_mem' := by simp [φ]
      add_mem' := fun {a b} ha hb => by
        change g ∣ φ (a + b)
        rw [show φ (a + b) = φ a + φ b by
          dsimp only [φ]; rw [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; ring]
        exact dvd_add ha hb
      smul_mem' := fun r x hx => by
        change g ∣ φ (r * x); rw [hφ_mul]
        exact dvd_sub (dvd_mul_of_dvd_right hx _)
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hg _) _) }
  have hJ_mul : ∀ g₁ g₂ (h12 : g₁ * g₂ ∣ P ^ 2 - F),
      Jdiv g₁ (dvd_trans (dvd_mul_right _ _) h12) *
        Jdiv g₂ (dvd_trans (dvd_mul_left _ _) h12) ≤ Jdiv (g₁ * g₂) h12 := by
    intro g₁ g₂ h12; rw [Ideal.mul_le]; intro x hx y hy
    change g₁ * g₂ ∣ φ (x * y); rw [hφ_mul]
    exact dvd_sub (mul_dvd_mul hx hy) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h12 _) _)
  have h123_dvd : A₁ * A₂ * A₃ ∣ P ^ 2 - F := ⟨Polynomial.C c, by rw [hnorm]; ring⟩
  have h12_dvd : A₁ * A₂ ∣ P ^ 2 - F := dvd_trans (dvd_mul_right _ _) h123_dvd
  have hI_le : ∀ A B (hA : A ∣ P ^ 2 - F), A ∣ P + B → j45MumfordIdeal A B ≤ Jdiv A hA := by
    intro A B hA hPB; rw [j45MumfordIdeal, Ideal.span_le]; rintro _ (rfl | rfl)
    · change A ∣ A - 0 * P; simp
    · change A ∣ -B - 1 * P; rw [show -B - 1 * P = -(P + B) by ring]; exact dvd_neg.mpr hPB
  have hI1_le := hI_le A₁ B₁ (dvd_trans (dvd_mul_right _ _) h12_dvd) hd1
  have hI2_le := hI_le A₂ B₂ (dvd_trans (dvd_mul_left _ _) h12_dvd) hd2
  have hI3_le := hI_le A₃ (-B₃) (dvd_trans (dvd_mul_left _ _) h123_dvd)
    (by simpa [sub_eq_add_neg] using hd3)
  have hle_span : j45MumfordIdeal A₁ B₁ * j45MumfordIdeal A₂ B₂ * j45MumfordIdeal A₃ (-B₃) ≤
      Ideal.span {(⟨P, 1⟩ : CoordRing45 (ZMod q))} := by
    intro w hw
    have h12_le : j45MumfordIdeal A₁ B₁ * j45MumfordIdeal A₂ B₂ ≤ Jdiv (A₁ * A₂) h12_dvd :=
      (Ideal.mul_mono hI1_le hI2_le).trans (hJ_mul A₁ A₂ h12_dvd)
    have hmem : w ∈ Jdiv (A₁ * A₂ * A₃) h123_dvd :=
      hJ_mul (A₁ * A₂) A₃ h123_dvd (Ideal.mul_mono h12_le hI3_le hw)
    rcases hmem with ⟨t, ht⟩
    rw [Ideal.mem_span_singleton]
    refine ⟨⟨Polynomial.C c⁻¹ * t, 0⟩ * ⟨P, -1⟩ + ⟨w.im, 0⟩, ?_⟩
    have hinv : Polynomial.C c * Polynomial.C c⁻¹ = 1 := by
      rw [← Polynomial.C_mul, mul_inv_cancel₀ hc_ne, Polynomial.C_1]
    apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.im_add, mul_zero, zero_mul, neg_zero, add_zero, mul_one, mul_neg]
      change w.re = P * (Polynomial.C c⁻¹ * t * P + w.im) + -(F * (Polynomial.C c⁻¹ * t))
      have h1 : w.re - w.im * P = A₁ * A₂ * A₃ * t := ht
      linear_combination h1 - Polynomial.C c⁻¹ * t * hnorm - (A₁ * A₂ * A₃ * t) * hinv
    · simp; ring
  have hspan_conj : Ideal.span {(⟨P, 1⟩ : CoordRing45 (ZMod q))} *
      Ideal.map quadAlgConj (Ideal.span {(⟨P, 1⟩ : CoordRing45 (ZMod q))}) =
      Ideal.span {(⟨A₁ * A₂ * A₃, 0⟩ : CoordRing45 (ZMod q))} := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_mul_span_singleton,
      show (⟨P, 1⟩ : CoordRing45 (ZMod q)) * quadAlgConj ⟨P, 1⟩ =
        ⟨Polynomial.C c, 0⟩ * ⟨A₁ * A₂ * A₃, 0⟩ from
        QuadraticAlgebra.ext (by
          simp only [quadAlgConj, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
            QuadraticAlgebra.re_mul, mul_zero, add_zero, mul_neg, mul_one]
          change P * P + -F = Polynomial.C c * (A₁ * A₂ * A₃)
          linear_combination hnorm) (by simp [quadAlgConj])]
    have hu : IsUnit (⟨Polynomial.C c, 0⟩ : CoordRing45 (ZMod q)) :=
      ⟨⟨⟨Polynomial.C c, 0⟩, ⟨Polynomial.C c⁻¹, 0⟩,
        QuadraticAlgebra.ext (by
          simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one, mul_zero, add_zero,
            ← Polynomial.C_mul, mul_inv_cancel₀ hc_ne, Polynomial.C_1])
          (by simp [QuadraticAlgebra.im_one]),
        QuadraticAlgebra.ext (by
          simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one, mul_zero, add_zero,
            ← Polynomial.C_mul, inv_mul_cancel₀ hc_ne, Polynomial.C_1])
          (by simp [QuadraticAlgebra.im_one])⟩,
        rfl⟩
    rcases hu with ⟨v, hv⟩; rw [← hv]
    apply le_antisymm <;> rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    · exact ⟨v.val, mul_comm _ _⟩
    · refine ⟨v.inv, ?_⟩
      have hv1 : (v : CoordRing45 (ZMod q)) * v.inv = 1 := v.val_inv
      linear_combination -(⟨A₁ * A₂ * A₃, 0⟩ : CoordRing45 (ZMod q)) * hv1
  exact j45_ideal_eq_of_le_conj (R := CoordRing45 (ZMod q)) quadAlgConj
    (c := ⟨A₁ * A₂ * A₃, 0⟩) hA123_ne hle_span hprod_conj hspan_conj

set_option maxHeartbeats 600000 in
-- Combines Mumford ideal composition/reduction verification with class group equality.
theorem j45_checkStep_sound (q : ℕ) [Fact q.Prime] [Fact ((5 : ZMod q) ≠ 0)]
    (h_mum : J45MumfordRep (ZMod q))
    {p₁ p₂ p₃ : List ℕ × List ℕ} {cert : J45StepCert} {D₁ D₂ : J45 (ZMod q)}
    (hm₁ : (pToPoly q p₁.1).Monic ∧ pToPoly q p₁.1 ∣ curvePoly45 (ZMod q) - pToPoly q p₁.2 ^ 2)
    (hm₂ : (pToPoly q p₂.1).Monic ∧ pToPoly q p₂.1 ∣ curvePoly45 (ZMod q) - pToPoly q p₂.2 ^ 2)
    (hc₁ : j45ClassOfIdeal D₁ (j45MumfordIdeal (pToPoly q p₁.1) (pToPoly q p₁.2)))
    (hc₂ : j45ClassOfIdeal D₂ (j45MumfordIdeal (pToPoly q p₂.1) (pToPoly q p₂.2)))
    (hchk : pCheckStep q p₁ p₂ p₃ cert = true) :
    ((pToPoly q p₃.1).Monic ∧ pToPoly q p₃.1 ∣ curvePoly45 (ZMod q) - pToPoly q p₃.2 ^ 2) ∧
    j45ClassOfIdeal (D₁ + D₂) (j45MumfordIdeal (pToPoly q p₃.1) (pToPoly q p₃.2)) := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  simp only [pCheckStep, Bool.and_eq_true] at hchk
  rcases hchk with ⟨hmum3, hcert⟩
  simp only [pIsMumford, Bool.and_eq_true, beq_iff_eq] at hmum3
  have hm₃_mon : (pToPoly q p₃.1).Monic := pToPoly_monic q hmum3.1.1 hmum3.1.2
  have hm₃_dvd : pToPoly q p₃.1 ∣ curvePoly45 (ZMod q) - pToPoly q p₃.2 ^ 2 := by
    have h := pDvdMonic_sound q hmum3.2
    rwa [pToPoly_sub, pToPoly_curveF, pToPoly_mul, ← sq] at h
  refine ⟨⟨hm₃_mon, hm₃_dvd⟩, ?_⟩
  set A₁ := pToPoly q p₁.1; set B₁ := pToPoly q p₁.2
  set A₂ := pToPoly q p₂.1; set B₂ := pToPoly q p₂.2
  set A₃ := pToPoly q p₃.1; set B₃ := pToPoly q p₃.2
  set F := curvePoly45 (ZMod q)
  set I₁ := j45MumfordIdeal A₁ B₁; set I₂ := j45MumfordIdeal A₂ B₂
  set I₃ := j45MumfordIdeal A₃ B₃; set Ibar₃ := j45MumfordIdeal A₃ (-B₃)
  rcases hc₁ with ⟨U₁, hU₁, hD₁⟩; rcases hc₂ with ⟨U₂, hU₂, hD₂⟩
  have hA₃_ne : (⟨A₃, 0⟩ : CoordRing45 (ZMod q)) ≠ 0 :=
    fun h0 => hm₃_mon.ne_zero (congrArg QuadraticAlgebra.re h0)
  have hI₃_prod : I₃ * Ibar₃ = Ideal.span {⟨A₃, 0⟩} := h_mum.2.2.1 A₃ B₃ hm₃_mon hm₃_dvd
  rcases j45_mkUnit_of_mul I₃ Ibar₃ hA₃_ne hI₃_prod with ⟨U₃, hU₃⟩
  have hprod_conj : (I₁ * I₂ * Ibar₃) * Ideal.map quadAlgConj (I₁ * I₂ * Ibar₃) =
      Ideal.span {(⟨A₁ * A₂ * A₃, 0⟩ : CoordRing45 (ZMod q))} := by
    have hreord : (I₁ * I₂ * Ibar₃) * Ideal.map quadAlgConj (I₁ * I₂ * Ibar₃) =
        (I₁ * Ideal.map quadAlgConj I₁) * (I₂ * Ideal.map quadAlgConj I₂) *
          (I₃ * Ideal.map quadAlgConj I₃) := by
      have hconj3 : Ideal.map quadAlgConj Ibar₃ = I₃ := by
        dsimp only [Ibar₃, I₃]; rw [quadAlgConj_map_mumford, neg_neg]
      have hconj3' : Ideal.map quadAlgConj I₃ = Ibar₃ := quadAlgConj_map_mumford A₃ B₃
      rw [Ideal.map_mul, Ideal.map_mul, hconj3, hconj3']; ac_rfl
    rw [hreord, quadAlgConj_map_mumford, quadAlgConj_map_mumford, quadAlgConj_map_mumford,
      h_mum.2.2.1 A₁ B₁ hm₁.1 hm₁.2, h_mum.2.2.1 A₂ B₂ hm₂.1 hm₂.2, hI₃_prod,
      Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton,
      show (⟨A₁, 0⟩ : CoordRing45 (ZMod q)) * ⟨A₂, 0⟩ * ⟨A₃, 0⟩ = ⟨A₁ * A₂ * A₃, 0⟩ from
        QuadraticAlgebra.ext (by simp) (by simp)]
  have hA123_ne : (⟨A₁ * A₂ * A₃, 0⟩ : CoordRing45 (ZMod q)) ≠ 0 := fun h0 =>
    mul_ne_zero (mul_ne_zero hm₁.1.ne_zero hm₂.1.ne_zero) hm₃_mon.ne_zero
      (congrArg QuadraticAlgebra.re h0)
  have hprin : ∃ α : CoordRing45 (ZMod q), α ≠ 0 ∧ I₁ * I₂ * Ibar₃ = Ideal.span {α} := by
    cases cert with
    | comp d =>
      simp only [pForceList_eq, Bool.and_eq_true, beq_iff_eq] at hcert
      rcases hcert with ⟨⟨hd_n, hd_l⟩, ⟨⟨⟨⟨⟨⟨hmul, hda1⟩, hda2⟩, hdb12⟩, hr1⟩, hr2⟩, hrf⟩⟩
      set D := pToPoly q d
      have hD_mon : D.Monic := pToPoly_monic q hd_n hd_l
      have hD2A3 : D * (D * A₃) = A₁ * A₂ := by
        have h := congrArg (pToPoly q) hmul; simpa [pToPoly_mul, D, A₁, A₂, A₃] using h
      have hmemJ : ∀ p r : Polynomial (ZMod q), D * A₃ ∣ p → D ∣ r →
          (⟨p, 0⟩ : CoordRing45 (ZMod q)) + ⟨r, 0⟩ * ⟨-B₃, 1⟩ ∈ Ideal.span {⟨D, 0⟩} * I₃ := by
        rintro p r ⟨u, hu⟩ ⟨v, hv⟩
        have h1 : (⟨p, 0⟩ : CoordRing45 (ZMod q)) = ⟨D, 0⟩ * (⟨u, 0⟩ * ⟨A₃, 0⟩) :=
          QuadraticAlgebra.ext (by
            simp only [QuadraticAlgebra.re_mul, mul_zero, add_zero]; linear_combination hu)
            (by simp)
        have h2 : (⟨r, 0⟩ : CoordRing45 (ZMod q)) * ⟨-B₃, 1⟩ = ⟨D, 0⟩ * (⟨v, 0⟩ * ⟨-B₃, 1⟩) :=
          QuadraticAlgebra.ext (by
            simp only [QuadraticAlgebra.re_mul, mul_zero]; linear_combination (-B₃) * hv)
            (by simp only [QuadraticAlgebra.im_mul, mul_zero, zero_mul, add_zero, mul_one]
                linear_combination hv)
        rw [h1, h2]
        exact Ideal.add_mem _
          (Ideal.mul_mem_mul (Ideal.subset_span rfl)
            (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))))
          (Ideal.mul_mem_mul (Ideal.subset_span rfl)
            (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))))
      have hle : I₁ * I₂ ≤ Ideal.span {⟨D, 0⟩} * I₃ := by
        dsimp only [I₁, I₂, j45MumfordIdeal]; rw [Ideal.span_mul_span, Ideal.span_le]
        rintro _ ⟨x, hx, y, hy, rfl⟩; dsimp only
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · rw [show (⟨A₁, 0⟩ : CoordRing45 (ZMod q)) * ⟨A₂, 0⟩ = ⟨D, 0⟩ * (⟨D, 0⟩ * ⟨A₃, 0⟩) from
            QuadraticAlgebra.ext (by
              simp only [QuadraticAlgebra.re_mul, mul_zero, add_zero]; linear_combination -hD2A3)
              (by simp)]
          exact Ideal.mul_mem_mul (Ideal.subset_span rfl)
            (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
        · rw [show (⟨A₁, 0⟩ : CoordRing45 (ZMod q)) * ⟨-B₂, 1⟩ =
              ⟨A₁ * (B₃ - B₂), 0⟩ + ⟨A₁, 0⟩ * ⟨-B₃, 1⟩ by
            apply QuadraticAlgebra.ext
            · simp; ring
            · simp]
          exact hmemJ _ _ (by
            simpa [pToPoly_mul, pToPoly_sub, D, A₁, A₃, B₂, B₃] using pDvdMonic_sound q hr1)
            (pDvdMonic_sound q hda1)
        · rw [show (⟨-B₁, 1⟩ : CoordRing45 (ZMod q)) * ⟨A₂, 0⟩ =
              ⟨A₂ * (B₃ - B₁), 0⟩ + ⟨A₂, 0⟩ * ⟨-B₃, 1⟩ by
            apply QuadraticAlgebra.ext
            · simp; ring
            · simp]
          exact hmemJ _ _ (by
            simpa [pToPoly_mul, pToPoly_sub, D, A₂, A₃, B₁, B₃] using pDvdMonic_sound q hr2)
            (pDvdMonic_sound q hda2)
        · rw [show (⟨-B₁, 1⟩ : CoordRing45 (ZMod q)) * ⟨-B₂, 1⟩ =
              ⟨F + B₁ * B₂ - (B₁ + B₂) * B₃, 0⟩ + ⟨-(B₁ + B₂), 0⟩ * ⟨-B₃, 1⟩ by
            apply QuadraticAlgebra.ext <;> simp [F] <;> ring]
          exact hmemJ _ _ (by
            simpa [pToPoly_mul, pToPoly_sub, pToPoly_add, pToPoly_curveF,
              D, A₃, B₁, B₂, B₃, F] using pDvdMonic_sound q hrf)
            (dvd_neg.mpr (by simpa [pToPoly_add, D, B₁, B₂] using pDvdMonic_sound q hdb12))
      have hI12_eq : I₁ * I₂ = Ideal.span {(⟨D, 0⟩ : CoordRing45 (ZMod q))} * I₃ := by
        refine j45_ideal_eq_of_le_conj quadAlgConj (c := ⟨A₁ * A₂, 0⟩)
          (fun h0 => mul_ne_zero hm₁.1.ne_zero hm₂.1.ne_zero (congrArg QuadraticAlgebra.re h0))
          hle ?_ ?_
        · have hreord : (I₁ * I₂) * Ideal.map quadAlgConj (I₁ * I₂) =
              (I₁ * Ideal.map quadAlgConj I₁) * (I₂ * Ideal.map quadAlgConj I₂) := by
            rw [Ideal.map_mul]; ac_rfl
          rw [hreord, quadAlgConj_map_mumford, quadAlgConj_map_mumford,
            h_mum.2.2.1 A₁ B₁ hm₁.1 hm₁.2, h_mum.2.2.1 A₂ B₂ hm₂.1 hm₂.2,
            Ideal.span_singleton_mul_span_singleton,
            show (⟨A₁, 0⟩ : CoordRing45 (ZMod q)) * ⟨A₂, 0⟩ = ⟨A₁ * A₂, 0⟩ from
              QuadraticAlgebra.ext (by simp) (by simp)]
        · have hreord : (Ideal.span {(⟨D, 0⟩ : CoordRing45 (ZMod q))} * I₃) *
              Ideal.map quadAlgConj (Ideal.span {⟨D, 0⟩} * I₃) =
              (Ideal.span {⟨D, 0⟩} * Ideal.map quadAlgConj (Ideal.span {⟨D, 0⟩})) *
                (I₃ * Ideal.map quadAlgConj I₃) := by rw [Ideal.map_mul]; ac_rfl
          rw [hreord, Ideal.map_span, Set.image_singleton,
            show quadAlgConj (⟨D, 0⟩ : CoordRing45 (ZMod q)) = ⟨D, 0⟩ from
              QuadraticAlgebra.ext rfl neg_zero,
            quadAlgConj_map_mumford, hI₃_prod, Ideal.span_singleton_mul_span_singleton,
            Ideal.span_singleton_mul_span_singleton,
            show (⟨D, 0⟩ : CoordRing45 (ZMod q)) * ⟨D, 0⟩ * ⟨A₃, 0⟩ = ⟨A₁ * A₂, 0⟩ from
              QuadraticAlgebra.ext (by
                simp only [QuadraticAlgebra.re_mul, mul_zero, add_zero]; linear_combination hD2A3)
                (by simp)]
      refine ⟨⟨D * A₃, 0⟩, fun h0 => mul_ne_zero hD_mon.ne_zero hm₃_mon.ne_zero
        (congrArg QuadraticAlgebra.re h0), ?_⟩
      rw [hI12_eq, mul_assoc, hI₃_prod, Ideal.span_singleton_mul_span_singleton,
        show (⟨D, 0⟩ : CoordRing45 (ZMod q)) * ⟨A₃, 0⟩ = ⟨D * A₃, 0⟩ from
          QuadraticAlgebra.ext (by simp) (by simp)]
    | red p =>
      simp only [pForceList_eq, pForceNat_eq, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at hcert
      rcases hcert with ⟨⟨⟨⟨⟨hc_pos, hc_lt⟩, hscale⟩, hd1⟩, hd2⟩, hd3⟩
      set P := pToPoly q p
      set c := pLead (pSub q (pMul q p p) (pCurveF q))
      have hc_ne : (c : ZMod q) ≠ 0 := fun h0 => by
        have hdvd := (ZMod.natCast_eq_zero_iff c q).mp h0
        have := Nat.le_of_dvd hc_pos hdvd; omega
      have hnorm : P ^ 2 - F = Polynomial.C (c : ZMod q) * (A₁ * A₂ * A₃) := by
        have h := congrArg (pToPoly q) hscale
        simp only [pToPoly_scale, pToPoly_mul, pToPoly_sub, pToPoly_curveF] at h
        rw [← sq] at h; exact h.symm
      refine ⟨⟨P, 1⟩, fun h0 => one_ne_zero (congrArg QuadraticAlgebra.im h0),
        j45_red_principal q hc_ne hA123_ne hprod_conj hnorm
          (by simpa [pToPoly_add, P, A₁, B₁] using pDvdMonic_sound q hd1)
          (by simpa [pToPoly_add, P, A₂, B₂] using pDvdMonic_sound q hd2)
          (by simpa [pToPoly_sub, P, A₃, B₃] using pDvdMonic_sound q hd3)⟩
  have hD_eq := (j45_class_mul_iff_ideal_mul I₁ I₂ I₃ Ibar₃ hA₃_ne hI₃_prod
    U₁ U₂ U₃ hU₁ hU₂ hU₃).mpr hprin
  exact ⟨U₃, hU₃, by rw [hD₁, hD₂, ← hD_eq]⟩

theorem j45_checkChain_sound (q : ℕ) [Fact q.Prime] [Fact ((5 : ZMod q) ≠ 0)]
    (h_mum : J45MumfordRep (ZMod q))
    (base : List ℕ × List ℕ) (D : J45 (ZMod q))
    (hb_m : (pToPoly q base.1).Monic ∧
      pToPoly q base.1 ∣ curvePoly45 (ZMod q) - pToPoly q base.2 ^ 2)
    (hb_c : j45ClassOfIdeal D (j45MumfordIdeal (pToPoly q base.1) (pToPoly q base.2)))
    (steps : List (Bool × (List ℕ × List ℕ) × J45StepCert))
    (k_out : ℕ) (p_out : List ℕ × List ℕ)
    (hval : pCheckChain q base steps = (true, k_out, p_out)) :
    ((pToPoly q p_out.1).Monic ∧ pToPoly q p_out.1 ∣ curvePoly45 (ZMod q) - pToPoly q p_out.2 ^ 2) ∧
    j45ClassOfIdeal (k_out • D) (j45MumfordIdeal (pToPoly q p_out.1) (pToPoly q p_out.2)) := by
  have hfalse : ∀ (ss : List (Bool × (List ℕ × List ℕ) × J45StepCert)) n cur,
      (ss.foldl (pCheckChainStep q base) (false, n, cur)).1 = false := by
    intro ss; induction ss with
    | nil => intro _ _; rfl
    | cons s ss ih => intro n cur; simpa [pCheckChainStep] using ih n cur
  have hgen : ∀ (ss : List (Bool × (List ℕ × List ℕ) × J45StepCert)) k cur,
      ((pToPoly q cur.1).Monic ∧ pToPoly q cur.1 ∣ curvePoly45 (ZMod q) - pToPoly q cur.2 ^ 2) →
      j45ClassOfIdeal (k • D) (j45MumfordIdeal (pToPoly q cur.1) (pToPoly q cur.2)) →
      ss.foldl (pCheckChainStep q base) (true, k, cur) = (true, k_out, p_out) →
      ((pToPoly q p_out.1).Monic ∧
        pToPoly q p_out.1 ∣ curvePoly45 (ZMod q) - pToPoly q p_out.2 ^ 2) ∧
      j45ClassOfIdeal (k_out • D) (j45MumfordIdeal (pToPoly q p_out.1) (pToPoly q p_out.2)) := by
    intro ss; induction ss with
    | nil =>
      intro k cur hm hc hEq
      simp only [List.foldl_nil, Prod.mk.injEq] at hEq
      rcases hEq with ⟨_, rfl, rfl⟩; exact ⟨hm, hc⟩
    | cons s ss ih =>
      intro k cur hm hc hEq
      rcases s with ⟨flg, nxt, cert⟩
      simp only [List.foldl_cons, pCheckChainStep, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte] at hEq
      have hstep : ∀ (p₂ : List ℕ × List ℕ) (D₂ : J45 (ZMod q)) (k' : ℕ),
          ((pToPoly q p₂.1).Monic ∧ pToPoly q p₂.1 ∣ curvePoly45 (ZMod q) - pToPoly q p₂.2 ^ 2) →
          j45ClassOfIdeal D₂ (j45MumfordIdeal (pToPoly q p₂.1) (pToPoly q p₂.2)) →
          k • D + D₂ = k' • D →
          ss.foldl (pCheckChainStep q base) (pCheckStep q cur p₂ nxt cert, k', nxt) =
            (true, k_out, p_out) → _ := fun p₂ D₂ k' hm₂ hc₂ hk' hE => by
        cases hchk : pCheckStep q cur p₂ nxt cert
        · rw [hchk] at hE
          exact False.elim (Bool.false_ne_true (hfalse ss _ _ ▸ congrArg Prod.fst hE))
        · rw [hchk] at hE
          have hn := j45_checkStep_sound q h_mum hm hm₂ hc hc₂ hchk
          rw [hk'] at hn; exact ih _ nxt hn.1 hn.2 hE
      cases flg
      · exact hstep cur (k • D) (2 * k) hm hc (by rw [two_mul, add_nsmul]) (by simpa using hEq)
      · exact hstep base D (k + 1) hb_m hb_c (by rw [add_nsmul, one_nsmul]) (by simpa using hEq)
  exact hgen steps 1 base hb_m (by rwa [one_nsmul]) hval

abbrev J45StepCert.cD (a b c : List ℕ) := (false, (a, b), J45StepCert.comp c)
abbrev J45StepCert.rD (a b c : List ℕ) := (false, (a, b), J45StepCert.red c)
abbrev J45StepCert.cA (a b c : List ℕ) := (true, (a, b), J45StepCert.comp c)
abbrev J45StepCert.rA (a b c : List ℕ) := (true, (a, b), J45StepCert.red c)

section
open J45StepCert

def j45Chains3 : Fin 4 → List (Bool × (List ℕ × List ℕ) × J45StepCert) :=
  ![[cD [1, 1, 1] [2] [1], rD [2, 0, 1] [1] [0, 1, 1, 2], rD [0, 1] [2] [2], cA [0, 2, 1] [2] [1]],
    [cD [1, 2, 1] [2] [1], rD [0, 2, 1] [2, 2] [2, 1, 2, 2], rD [0, 1, 1] [1, 2] [1, 1, 1, 2],
     rA [0, 2, 1] [2] [2, 2, 1]],
    [cD [0, 0, 1] [2, 2] [1], rD [1, 1] [1] [1, 1, 1], cD [1, 2, 1] [1] [1],
     rA [0, 2, 1] [1] [1, 1, 2]],
    [cD [1, 1, 1] [2] [1], rD [2, 0, 1] [1] [0, 1, 1, 2], rD [0, 1] [2] [2], cA [0, 2, 1] [2] [1]]]

def j45Chains13 : Fin 4 → List (Bool × (List ℕ × List ℕ) × J45StepCert) :=
  ![[cD [4, 4, 1] [3, 12] [1], rD [11, 1] [8] [9, 0, 3], cA [9, 0, 1] [0, 4] [1],
     rD [7, 5, 1] [4, 1] [1, 7, 3, 7], rA [10, 12, 1] [5, 7] [1, 10, 10],
     rD [0, 1, 1] [5] [5, 6, 10, 4], rA [2, 10, 1] [8] [8], rD [2, 10, 1] [5] [6, 10, 6, 9],
     rD [2, 10, 1] [8] [7, 3, 7, 4]],
    [cD [1, 2, 1] [2, 10] [1], rD [7, 5, 1] [9, 12] [1, 11, 7, 2], rA [6, 5, 1] [10, 1] [7, 5, 6],
     rD [6, 11, 1] [2, 4] [7, 0, 11, 9], rA [2, 9, 1] [5, 6] [2, 12, 5],
     rD [3, 4, 1] [9, 1] [0, 0, 3, 8], cA [3, 1] [6] [1, 1], cD [9, 6, 1] [4, 8] [1],
     rD [2, 10, 1] [5] [11, 12, 4, 4]],
    [cD [0, 0, 1] [5, 2] [1], rD [6, 1] [11] [8, 11, 3], cA [0, 6, 1] [5, 12] [1],
     rD [3, 9, 1] [7, 11] [8, 11, 0, 12], rA [11, 12, 1] [5] [8, 8, 5],
     rD [7, 12, 1] [0, 9] [12, 4, 12, 12], rA [12, 7, 1] [11, 6] [8, 1, 3],
     cD [9, 6, 1] [4, 8] [4, 1], rD [2, 10, 1] [5] [11, 12, 4, 4]],
    [cD [1, 11, 1] [8, 10] [1], rD [2, 8, 1] [0, 11] [6, 6, 4, 5], rA [5, 12, 1] [9, 1] [7, 4, 10],
     rD [2, 12, 1] [8, 5] [2, 12, 8, 2], rA [4, 4, 1] [10, 1] [0, 4, 4], rD [11, 1] [5] [4, 0, 10],
     cA [2, 10, 1] [5] [1], rD [2, 10, 1] [8] [7, 3, 7, 4], rD [2, 10, 1] [5] [6, 10, 6, 9]]]

def j45Chains17 : Fin 4 → List (Bool × (List ℕ × List ℕ) × J45StepCert) :=
  ![[cD [4, 4, 1] [12, 12] [1], rA [10, 0, 1] [10, 13] [13, 13, 2],
     rD [0, 16, 1] [12, 10] [12, 9, 9, 9], rA [10, 11, 1] [4, 16] [5, 12, 12],
     rD [6, 12, 1] [16, 3] [6, 16, 2, 14], rD [5, 14, 1] [8, 9] [7, 16, 15, 4],
     rD [12, 8, 1] [1, 3] [1, 13, 1, 15], cA [6, 1] [] [2, 1], cD [1] [] [6, 1]],
    [cD [1, 2, 1] [2, 14] [1], rA [2, 9, 1] [3, 4] [10, 10, 12], rD [16, 0, 1] [5] [3, 2, 2, 15],
     rA [0, 13, 1] [5, 11] [5, 0, 7], rD [10, 16, 1] [5, 4] [12, 15, 15, 1],
     rD [14, 8, 1] [1, 14] [9, 0, 8, 7], rD [13, 1] [15] [1, 9, 5], cA [13, 14, 1] [7, 2] [1],
     rD [13, 14, 1] [10, 15] [4, 9, 11, 11]],
    [cD [0, 0, 1] [5, 2] [1], rA [13, 5, 1] [0, 13] [12, 15, 14],
     rD [0, 1, 1] [12] [12, 10, 9, 16], cA [1, 1] [12] [0, 1], cD [1, 2, 1] [15, 3] [1],
     rD [16, 0, 1] [0, 12] [4, 15, 13, 14], rD [12, 14, 1] [16, 2] [10, 16, 7, 6],
     rA [13, 14, 1] [10, 15] [12, 8, 8], rD [13, 14, 1] [7, 2] [13, 8, 6, 6]],
    [cD [1, 15, 1] [8, 14] [1], rA [1, 3, 1] [9, 3] [9, 3], rD [4, 7, 1] [16, 3] [14, 6, 13, 8],
     rA [3, 1, 1] [5, 4] [0, 8, 4], rD [11, 16, 1] [4, 13] [1, 0, 14, 12],
     rD [7, 16, 1] [4, 1] [1, 15, 7, 12], rD [9, 16, 1] [4, 12] [2, 0, 11, 2],
     rA [13, 14, 1] [10, 15] [7, 0, 5], rD [13, 14, 1] [7, 2] [13, 8, 6, 6]]]

def j45Chains23 : Fin 4 → List (Bool × (List ℕ × List ℕ) × J45StepCert) :=
  ![[cD [4, 4, 1] [6, 12] [1], rA [17, 7, 1] [20, 17] [9, 3, 21],
     rD [5, 16, 1] [4, 11] [6, 10, 8, 16], rA [9, 18, 1] [4, 16] [9, 3, 21],
     rD [5, 18, 1] [19, 3] [19, 21, 5, 22], rA [3, 16, 1] [0, 16] [17, 7, 21],
     rD [5, 16, 1] [19, 12] [6, 20, 8, 9], rD [0, 0, 1] [18, 21] [18, 21, 0, 5],
     rD [0, 0, 1] [5, 2] [5, 2, 18, 11], rD [0, 0, 1] [18, 21] [18, 21, 5, 12]],
    [cD [1, 2, 1] [2, 20] [1], rA [14, 9, 1] [5, 5] [1, 9, 3],
     rD [13, 3, 1] [13, 14] [21, 18, 12, 15], rA [0, 4, 1] [5, 20] [5, 22, 12],
     rD [14, 5, 1] [21, 7] [18, 21, 2, 8], rA [17, 19, 1] [20, 8] [10, 9, 17],
     rD [5, 16, 1] [19, 12] [3, 3, 15, 2], rD [0, 0, 1] [18, 21] [18, 21, 0, 5],
     rD [0, 0, 1] [5, 2] [5, 2, 18, 11], rD [0, 0, 1] [18, 21] [18, 21, 5, 12]],
    [cD [0, 0, 1] [5, 2] [1], rA [22, 18, 1] [] [18, 21, 5], cD [1] [] [22, 18, 1],
     cA [0, 1] [5] [1], cD [0, 0, 1] [5, 2] [1], rA [22, 18, 1] [] [18, 21, 5],
     cD [1] [] [22, 18, 1], cD [1] [] [1], cD [1] [] [1], cD [1] [] [1]],
    [cD [1, 21, 1] [8, 20] [1], rA [18, 4, 1] [17, 1] [0, 10, 8],
     rD [11, 21, 1] [3, 3] [20, 0, 4, 4], rA [0, 7, 1] [5, 3] [5, 6, 7],
     rD [11, 21, 1] [17, 1] [18, 21, 16, 14], rA [0, 12, 1] [18, 13] [18, 1, 22],
     cD [0, 0, 1] [18, 21] [12, 1], rD [0, 0, 1] [5, 2] [5, 2, 18, 11],
     rD [0, 0, 1] [18, 21] [18, 21, 5, 12], rD [0, 0, 1] [5, 2] [5, 2, 18, 11]]]

end

theorem j45_cert_3 :
    pCheckStep 3 ([0, 2, 1], [2]) ([0, 2, 1], [2]) ([0, 2, 1], [1]) (.red [1, 1, 1, 1]) = true ∧
    pCheckStep 3 ([0, 2, 1], [1]) ([0, 2, 1], [2]) ([1], []) (.comp [0, 2, 1]) = true ∧
    ∀ i : Fin 4, pCheckChain 3 (pBasisNat 3 i) (j45Chains3 i) =
      (true, 9, pTargetNat ([0, 2, 1], [2]) ([0, 2, 1], [1]) (![1, 1, 2, 1] i)) := by
  decide +kernel

theorem j45_cert_13 :
    pCheckStep 13 ([2, 10, 1], [8]) ([2, 10, 1], [8])
      ([2, 10, 1], [5]) (.red [6, 10, 6, 9]) = true ∧
    pCheckStep 13 ([2, 10, 1], [5]) ([2, 10, 1], [8]) ([1], []) (.comp [2, 10, 1]) = true ∧
    ∀ i : Fin 4, pCheckChain 13 (pBasisNat 13 i) (j45Chains13 i) =
      (true, 92, pTargetNat ([2, 10, 1], [8]) ([2, 10, 1], [5]) (![1, 2, 2, 2] i)) := by
  decide +kernel

theorem j45_cert_17 :
    pCheckStep 17 ([13, 14, 1], [10, 15]) ([13, 14, 1], [10, 15])
      ([13, 14, 1], [7, 2]) (.red [13, 8, 6, 6]) = true ∧
    pCheckStep 17 ([13, 14, 1], [7, 2]) ([13, 14, 1], [10, 15])
      ([1], []) (.comp [13, 14, 1]) = true ∧
    ∀ i : Fin 4, pCheckChain 17 (pBasisNat 17 i) (j45Chains17 i) =
      (true, 114, pTargetNat ([13, 14, 1], [10, 15]) ([13, 14, 1], [7, 2]) (![0, 1, 2, 2] i)) := by
  decide +kernel

theorem j45_cert_23 :
    pCheckStep 23 ([0, 0, 1], [18, 21]) ([0, 0, 1], [18, 21])
      ([0, 0, 1], [5, 2]) (.red [5, 2, 18, 11]) = true ∧
    pCheckStep 23 ([0, 0, 1], [5, 2]) ([0, 0, 1], [18, 21])
      ([1], []) (.comp [0, 0, 1]) = true ∧
    ∀ i : Fin 4, pCheckChain 23 (pBasisNat 23 i) (j45Chains23 i) =
      (true, 240, pTargetNat ([0, 0, 1], [18, 21]) ([0, 0, 1], [5, 2]) (![1, 1, 0, 2] i)) := by
  decide +kernel

end SingmastersConjecture
