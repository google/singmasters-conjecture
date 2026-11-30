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

def ZLoc45 (q : ℕ) [hq : Fact q.Prime] : Subring ℚ where
  carrier := {x : ℚ | ¬ q ∣ x.den}
  zero_mem' := by simpa using hq.out.not_dvd_one
  one_mem' := by simpa using hq.out.not_dvd_one
  neg_mem' := fun {x} hx => by simpa [Rat.neg_den] using hx
  add_mem' := fun {x y} hx hy h =>
    (hq.out.dvd_mul.mp (dvd_trans h (Rat.add_den_dvd x y))).elim hx hy
  mul_mem' := fun {x y} hx hy h =>
    (hq.out.dvd_mul.mp (dvd_trans h (Rat.mul_den_dvd x y))).elim hx hy

noncomputable def redZLoc45 (q : ℕ) [hq : Fact q.Prime] : ZLoc45 q →+* ZMod q where
  toFun x := (x.1.num : ZMod q) * ((x.1.den : ZMod q))⁻¹
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by
    have hdx : (x.1.den : ZMod q) ≠ 0 :=
      fun h0 => x.2 ((ZMod.natCast_eq_zero_iff x.1.den q).mp h0)
    have hdy : (y.1.den : ZMod q) ≠ 0 :=
      fun h0 => y.2 ((ZMod.natCast_eq_zero_iff y.1.den q).mp h0)
    have hdxy : ((x.1 * y.1).den : ZMod q) ≠ 0 :=
      fun h0 => (x * y).2 ((ZMod.natCast_eq_zero_iff (x.1 * y.1).den q).mp h0)
    have hq_eq : ((x.1 * y.1).num : ℚ) * ((x.1.den : ℚ) * (y.1.den : ℚ)) =
        ((x.1.num : ℚ) * (y.1.num : ℚ)) * ((x.1 * y.1).den : ℚ) := by
      have hxy : ((x.1 * y.1).num : ℚ) / ((x.1 * y.1).den : ℚ) =
          ((x.1.num : ℚ) / (x.1.den : ℚ)) * ((y.1.num : ℚ) / (y.1.den : ℚ)) := by
        rw [Rat.num_div_den, Rat.num_div_den, Rat.num_div_den]
      have h1 : (x.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.1.den_nz
      have h2 : (y.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.1.den_nz
      have h3 : ((x.1 * y.1).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x.1 * y.1).den_nz
      field_simp at hxy
      linarith
    have hz_eq : (x.1 * y.1).num * ((x.1.den : ℤ) * (y.1.den : ℤ)) =
        (x.1.num * y.1.num) * ((x.1 * y.1).den : ℤ) := by exact_mod_cast hq_eq
    have hmod : (((x.1 * y.1).num : ZMod q)) * ((x.1.den : ZMod q) * (y.1.den : ZMod q)) =
        ((x.1.num : ZMod q) * (y.1.num : ZMod q)) * ((x.1 * y.1).den : ZMod q) := by
      simpa using congrArg (Int.cast : ℤ → ZMod q) hz_eq
    change ((x.1 * y.1).num : ZMod q) * ((x.1 * y.1).den : ZMod q)⁻¹ =
      ((x.1.num : ZMod q) * (x.1.den : ZMod q)⁻¹) * ((y.1.num : ZMod q) * (y.1.den : ZMod q)⁻¹)
    field_simp
    linear_combination hmod
  map_add' x y := by
    have hdx : (x.1.den : ZMod q) ≠ 0 :=
      fun h0 => x.2 ((ZMod.natCast_eq_zero_iff x.1.den q).mp h0)
    have hdy : (y.1.den : ZMod q) ≠ 0 :=
      fun h0 => y.2 ((ZMod.natCast_eq_zero_iff y.1.den q).mp h0)
    have hdxy : ((x.1 + y.1).den : ZMod q) ≠ 0 :=
      fun h0 => (x + y).2 ((ZMod.natCast_eq_zero_iff (x.1 + y.1).den q).mp h0)
    have hq_eq : ((x.1 + y.1).num : ℚ) * ((x.1.den : ℚ) * (y.1.den : ℚ)) =
        ((x.1.num : ℚ) * (y.1.den : ℚ) + (y.1.num : ℚ) * (x.1.den : ℚ)) * ((x.1 + y.1).den : ℚ) :=
          by
      have hxy : ((x.1 + y.1).num : ℚ) / ((x.1 + y.1).den : ℚ) =
          ((x.1.num : ℚ) / (x.1.den : ℚ)) + ((y.1.num : ℚ) / (y.1.den : ℚ)) := by
        rw [Rat.num_div_den, Rat.num_div_den, Rat.num_div_den]
      have h1 : (x.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.1.den_nz
      have h2 : (y.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.1.den_nz
      have h3 : ((x.1 + y.1).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x.1 + y.1).den_nz
      field_simp at hxy
      linarith
    have hz_eq : (x.1 + y.1).num * ((x.1.den : ℤ) * (y.1.den : ℤ)) =
        (x.1.num * (y.1.den : ℤ) + y.1.num * (x.1.den : ℤ)) * ((x.1 + y.1).den : ℤ) := by
      exact_mod_cast hq_eq
    have hmod : (((x.1 + y.1).num : ZMod q)) * ((x.1.den : ZMod q) * (y.1.den : ZMod q)) =
        ((x.1.num : ZMod q) * (y.1.den : ZMod q) + (y.1.num : ZMod q) * (x.1.den : ZMod q)) *
          ((x.1 + y.1).den : ZMod q) := by
      simpa using congrArg (Int.cast : ℤ → ZMod q) hz_eq
    change ((x.1 + y.1).num : ZMod q) * ((x.1 + y.1).den : ZMod q)⁻¹ =
      ((x.1.num : ZMod q) * (x.1.den : ZMod q)⁻¹) + ((y.1.num : ZMod q) * (y.1.den : ZMod q)⁻¹)
    field_simp
    linear_combination hmod

abbrev CoordRing45Loc (q : ℕ) [Fact q.Prime] : Type :=
  QuadraticAlgebra (Polynomial (ZLoc45 q)) (curvePoly45 (ZLoc45 q)) 0

noncomputable def coordRing45LocToQ (q : ℕ) [Fact q.Prime] :
    CoordRing45Loc q →+* CoordRing45 ℚ where
  toFun z := ⟨z.re.map (ZLoc45 q).subtype, z.im.map (ZLoc45 q).subtype⟩
  map_zero' := by apply QuadraticAlgebra.ext <;> simp
  map_one' := by
    apply QuadraticAlgebra.ext
    · change Polynomial.map (ZLoc45 q).subtype 1 = 1; simp
    · change Polynomial.map (ZLoc45 q).subtype 0 = 0; simp
  map_add' _ _ := by apply QuadraticAlgebra.ext <;> simp
  map_mul' x y := by
    apply QuadraticAlgebra.ext
    · change Polynomial.map (ZLoc45 q).subtype
          (x.re * y.re + curvePoly45 (ZLoc45 q) * x.im * y.im) =
        Polynomial.map (ZLoc45 q).subtype x.re * Polynomial.map (ZLoc45 q).subtype y.re +
          curvePoly45 ℚ * Polynomial.map (ZLoc45 q).subtype x.im *
            Polynomial.map (ZLoc45 q).subtype y.im
      simp [curvePoly45, polyF45]
    · simp

noncomputable def coordRing45LocToMod (q : ℕ) [Fact q.Prime] :
    CoordRing45Loc q →+* CoordRing45 (ZMod q) where
  toFun z := ⟨z.re.map (redZLoc45 q), z.im.map (redZLoc45 q)⟩
  map_zero' := by apply QuadraticAlgebra.ext <;> simp
  map_one' := by
    apply QuadraticAlgebra.ext
    · change Polynomial.map (redZLoc45 q) 1 = 1; simp
    · change Polynomial.map (redZLoc45 q) 0 = 0; simp
  map_add' _ _ := by apply QuadraticAlgebra.ext <;> simp
  map_mul' x y := by
    apply QuadraticAlgebra.ext
    · change Polynomial.map (redZLoc45 q)
          (x.re * y.re + curvePoly45 (ZLoc45 q) * x.im * y.im) =
        Polynomial.map (redZLoc45 q) x.re * Polynomial.map (redZLoc45 q) y.re +
          curvePoly45 (ZMod q) * Polynomial.map (redZLoc45 q) x.im *
            Polynomial.map (redZLoc45 q) y.im
      simp [curvePoly45, polyF45]
    · simp

def evalF45Mod (q : ℕ) (u : ZMod q) : ZMod q :=
  5 * (u ^ 5 - 5 * u ^ 3 + 4 * u + 5)

def quadMul45 {q : ℕ} (d : ZMod q) (x y : ZMod q × ZMod q) : ZMod q × ZMod q :=
  (x.1 * y.1 + d * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def evalF45QuadMod (q : ℕ) (d u v : ZMod q) : ZMod q × ZMod q :=
  let x := (u, v)
  let x2 := quadMul45 d x x
  let x3 := quadMul45 d x2 x
  let x5 := quadMul45 d x3 x2
  (5 * (x5.1 - 5 * x3.1 + 4 * u + 5), 5 * (x5.2 - 5 * x3.2 + 4 * v))

def mumfordN1_45 (q : ℕ) (u : ZMod q) : ℕ :=
  let fu := evalF45Mod q u
  if fu = 0 then 1
  else if fu ^ (q / 2) = 1 then 2
  else 0

def mumfordN1Nz_45 (q : ℕ) (u : ZMod q) : ℕ :=
  let fu := evalF45Mod q u
  if fu ≠ 0 ∧ fu ^ (q / 2) = 1 then 2 else 0

def mumfordN2_45 (q : ℕ) (d u v : ZMod q) : ℕ :=
  let α := evalF45QuadMod q d u v
  if α.1 = 0 ∧ α.2 = 0 then 1
  else if (α.1 ^ 2 - d * α.2 ^ 2) ^ (q / 2) = 1 then 2
  else 0

def discCardSum45 (q : ℕ) [NeZero q] (d : ZMod q) : ℕ :=
  1 + (∑ u : ZMod q, mumfordN1_45 q u) +
    (∑ u : ZMod q, mumfordN1Nz_45 q u) +
    (∑ u₁ : Fin q, ∑ u₂ : Fin q,
      if u₁ < u₂ then mumfordN1_45 q (u₁.val : ZMod q) * mumfordN1_45 q (u₂.val : ZMod q) else 0) +
    (∑ u : ZMod q, ∑ v ∈ Finset.Icc 1 (q / 2), mumfordN2_45 q d u (v : ZMod q))

noncomputable def lPoly45ToPoly {q : ℕ} (l : List (ZMod q)) : Polynomial (ZMod q) :=
  l.foldr (fun c acc => Polynomial.C c + Polynomial.X * acc) 0

def lPoly45Norm {q : ℕ} : List (ZMod q) → List (ZMod q)
  | [] => []
  | c :: cs =>
    let cs' := lPoly45Norm cs
    if cs' = [] ∧ c = 0 then [] else c :: cs'

def lPoly45AddAux {q : ℕ} : List (ZMod q) → List (ZMod q) → List (ZMod q)
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: lPoly45AddAux as bs

def lPoly45Add {q : ℕ} (a b : List (ZMod q)) : List (ZMod q) :=
  lPoly45Norm (lPoly45AddAux a b)

def lPoly45Neg {q : ℕ} (a : List (ZMod q)) : List (ZMod q) :=
  lPoly45Norm (a.map (- ·))

def lPoly45Sub {q : ℕ} (a b : List (ZMod q)) : List (ZMod q) :=
  lPoly45Add a (lPoly45Neg b)

def lPoly45Scale {q : ℕ} (c : ZMod q) (a : List (ZMod q)) : List (ZMod q) :=
  lPoly45Norm (a.map (c * ·))

def lPoly45Shift {q : ℕ} : ℕ → List (ZMod q) → List (ZMod q)
  | 0, a => lPoly45Norm a
  | n + 1, a => lPoly45Norm (0 :: lPoly45Shift n a)

def lPoly45MulAux {q : ℕ} : List (ZMod q) → List (ZMod q) → List (ZMod q)
  | [], _ => []
  | c :: cs, b => lPoly45AddAux (b.map (c * ·)) (0 :: lPoly45MulAux cs b)

def lPoly45Mul {q : ℕ} (a b : List (ZMod q)) : List (ZMod q) :=
  lPoly45Norm (lPoly45MulAux a b)

def lPoly45Lead {q : ℕ} : List (ZMod q) → ZMod q
  | [] => 0
  | [c] => c
  | _ :: cs => lPoly45Lead cs

def lPoly45Monic {q : ℕ} (a : List (ZMod q)) : List (ZMod q) :=
  let a' := lPoly45Norm a
  lPoly45Scale (lPoly45Lead a')⁻¹ a'

def lPoly45DivModAux {q : ℕ} :
    ℕ → List (ZMod q) → List (ZMod q) → List (ZMod q) × List (ZMod q)
  | 0, a, _ => ([], a)
  | fuel + 1, a, b =>
    if b = [] ∨ a.length < b.length then
      ([], a)
    else
      let c := lPoly45Lead a * (lPoly45Lead b)⁻¹
      let shift := a.length - b.length
      let term := lPoly45Shift shift [c]
      let aNext := lPoly45Sub a (lPoly45Mul term b)
      let res := lPoly45DivModAux fuel aNext b
      (lPoly45Add term res.1, res.2)

def lPoly45DivMod {q : ℕ} (a b : List (ZMod q)) : List (ZMod q) × List (ZMod q) :=
  let a' := lPoly45Norm a
  let b' := lPoly45Norm b
  lPoly45DivModAux (a'.length + 1) a' b'

def lPoly45XgcdAux {q : ℕ} :
    ℕ → List (ZMod q) → List (ZMod q) →
    List (ZMod q) → List (ZMod q) →
    List (ZMod q) → List (ZMod q) →
    List (ZMod q) × List (ZMod q) × List (ZMod q)
  | 0, r0, _, s0, _, t0, _ =>
    let inv := (lPoly45Lead r0)⁻¹
    (lPoly45Scale inv r0, lPoly45Scale inv s0, lPoly45Scale inv t0)
  | fuel + 1, r0, r1, s0, s1, t0, t1 =>
    if r1 = [] then
      let inv := (lPoly45Lead r0)⁻¹
      (lPoly45Scale inv r0, lPoly45Scale inv s0, lPoly45Scale inv t0)
    else
      let qr := lPoly45DivMod r0 r1
      lPoly45XgcdAux fuel r1 qr.2
        s1 (lPoly45Sub s0 (lPoly45Mul qr.1 s1))
        t1 (lPoly45Sub t0 (lPoly45Mul qr.1 t1))

def lPoly45Xgcd {q : ℕ} (a b : List (ZMod q)) :
    List (ZMod q) × List (ZMod q) × List (ZMod q) :=
  let a' := lPoly45Norm a
  let b' := lPoly45Norm b
  lPoly45XgcdAux (b'.length + 1) a' b' [1] [] [] [1]

def lPoly45CurveF (q : ℕ) : List (ZMod q) :=
  lPoly45Norm [25, 20, 0, -25, 0, 5]

def lPoly45CantorAdd (q : ℕ)
    (p₁ p₂ : List (ZMod q) × List (ZMod q)) : List (ZMod q) × List (ZMod q) :=
  let a₁ := lPoly45Norm p₁.1
  let b₁ := lPoly45Norm p₁.2
  let a₂ := lPoly45Norm p₂.1
  let b₂ := lPoly45Norm p₂.2
  let g₁ := lPoly45Xgcd a₁ a₂
  let d₁ := g₁.1
  let e₁ := g₁.2.1
  let e₂ := g₁.2.2
  let g₂ := lPoly45Xgcd d₁ (lPoly45Add b₁ b₂)
  let d := g₂.1
  let c₁ := g₂.2.1
  let c₂ := g₂.2.2
  let s₁ := lPoly45Mul c₁ e₁
  let s₂ := lPoly45Mul c₁ e₂
  let s₃ := c₂
  let a₃ := lPoly45Monic (lPoly45DivMod (lPoly45Mul a₁ a₂) (lPoly45Mul d d)).1
  let bNum :=
    lPoly45Add
      (lPoly45Add
        (lPoly45Mul (lPoly45Mul s₁ a₁) b₂)
        (lPoly45Mul (lPoly45Mul s₂ a₂) b₁))
      (lPoly45Mul s₃ (lPoly45Add (lPoly45Mul b₁ b₂) (lPoly45CurveF q)))
  let b₃ := (lPoly45DivMod (lPoly45DivMod bNum d).1 a₃).2
  if a₃.length ≤ 3 then
    (a₃, b₃)
  else
    let a' := lPoly45Monic (lPoly45DivMod (lPoly45Sub (lPoly45CurveF q) (lPoly45Mul b₃ b₃)) a₃).1
    let b' := (lPoly45DivMod (lPoly45Neg b₃) a').2
    (a', b')

def lPoly45Basis (q : ℕ) : Fin 4 → List (ZMod q) × List (ZMod q) :=
  ![([2, 1], [5]), ([1, 1], [5]), ([0, 1], [5]), ([-1, 1], [5])]

def lPoly45CantorChainStep (q : ℕ) (base : List (ZMod q) × List (ZMod q))
    (st : Bool × ℕ × (List (ZMod q) × List (ZMod q)))
    (step : Bool × (List (ZMod q) × List (ZMod q))) :
    Bool × ℕ × (List (ZMod q) × List (ZMod q)) :=
  if step.1 then
    (st.1 && decide (lPoly45CantorAdd q st.2.2 base = step.2), st.2.1 + 1, step.2)
  else
    (st.1 && decide (lPoly45CantorAdd q st.2.2 st.2.2 = step.2), 2 * st.2.1, step.2)

def lPoly45CantorChainValid (q : ℕ) (base : List (ZMod q) × List (ZMod q))
    (steps : List (Bool × (List (ZMod q) × List (ZMod q)))) :
    Bool × ℕ × (List (ZMod q) × List (ZMod q)) :=
  steps.foldl (lPoly45CantorChainStep q base) (true, 1, base)

def lPoly45Target {q : ℕ} (g g2 : List (ZMod q) × List (ZMod q)) (r : ℕ) :
    List (ZMod q) × List (ZMod q) :=
  if r = 0 then ([1], []) else if r = 1 then g else g2

end SingmastersConjecture
