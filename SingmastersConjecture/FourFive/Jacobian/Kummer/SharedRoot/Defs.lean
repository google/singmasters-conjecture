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

def j45Sr2Fr (r : ℚ) : ℚ :=
  5 * (r ^ 5 - 5 * r ^ 3 + 4 * r + 5)

def j45Sr2X4 (r h yr y₁ : ℚ) : ℚ :=
  let u : ℚ := r + h
  ((y₁ - yr) / h) ^ 2 / 5 - (r + u) * ((r + u) ^ 2 - r * u - 5)

def j45Sr2X (r h x₄ : ℚ) : Fin 4 → ℚ :=
  ![1, 2 * r + h, r * (r + h), x₄]

def j45Sr2G1 (r t : ℚ) : ℚ :=
  5 * (t ^ 4 + 5 * r * t ^ 3 + (10 * r ^ 2 - 5) * t ^ 2 +
    (10 * r ^ 3 - 15 * r) * t + (5 * r ^ 4 - 15 * r ^ 2 + 4))

def j45Sr2G2 (r t : ℚ) : ℚ :=
  5 * (t ^ 3 + 5 * r * t ^ 2 + (10 * r ^ 2 - 5) * t + (10 * r ^ 3 - 15 * r))

def j45Sr2C3 (r h₁ h₂ x₄ y₄ : ℚ) : ℚ :=
  5 * (h₁ * r ^ 2 - h₂ * r ^ 2 - x₄ + y₄)

def j45Sr2C2 (r h₁ h₂ x₄ y₄ : ℚ) : ℚ :=
  5 * (h₁ * r ^ 3 - 5 * h₁ * r - h₁ * y₄ - h₂ * r ^ 3 + 5 * h₂ * r + h₂ * x₄ +
    3 * r * x₄ - 3 * r * y₄)

def j45Sr2C1 (r h₁ h₂ x₄ y₄ : ℚ) : ℚ :=
  5 * (-5 * h₁ * r ^ 2 + 2 * h₁ * r * y₄ + 4 * h₁ + 5 * h₂ * r ^ 2 - 2 * h₂ * r * x₄ - 4 * h₂ -
    3 * r ^ 2 * x₄ + 3 * r ^ 2 * y₄)

def j45Sr2Wu (r h₁ h₂ x₄ y₄ : ℚ) : ℚ :=
  let t1 : ℚ := 5 * h₁ ^ 2 * h₂ * r ^ 4 + 20 * h₁ ^ 2 * r ^ 5 - 25 * h₁ ^ 2 * r ^ 3 -
      5 * h₁ ^ 2 * r ^ 2 * y₄ -
    5 * h₁ * h₂ ^ 2 * r ^ 4 - 5 * h₁ * h₂ * r ^ 2 * x₄ + 5 * h₁ * h₂ * r ^ 2 * y₄ +
      55 * h₁ * r ^ 6 - 125 * h₁ * r ^ 4
  let t2 : ℚ := -20 * h₁ * r ^ 3 * x₄ - 20 * h₁ * r ^ 3 * y₄ + 105 * h₁ * r ^ 2 + 25 * h₁ * r * x₄ +
    25 * h₁ * r * y₄ + 5 * h₁ * x₄ * y₄ - 20 * h₂ ^ 2 * r ^ 5 + 25 * h₂ ^ 2 * r ^ 3 +
      5 * h₂ ^ 2 * r ^ 2 * x₄
  let t3 : ℚ := -55 * h₂ * r ^ 6 + 125 * h₂ * r ^ 4 + 20 * h₂ * r ^ 3 * x₄ + 20 * h₂ * r ^ 3 * y₄ -
    105 * h₂ * r ^ 2 - 25 * h₂ * r * x₄ - 25 * h₂ * r * y₄ - 5 * h₂ * x₄ * y₄
  let t4 : ℚ := 25 * r ^ 4 * x₄ - 25 * r ^ 4 * y₄ - 75 * r ^ 2 * x₄ + 75 * r ^ 2 * y₄ +
      20 * x₄ - 20 * y₄
  5 * (t1 + t2 + t3 + t4)

def j45Sr2ZVecC (r h₁ h₂ x₄ y₄ : ℚ) : Fin 4 → ℚ :=
  let u₁ : ℚ := r + h₁
  let u₂ : ℚ := r + h₂
  let Fr : ℚ := j45Sr2Fr r
  let E₁ : ℚ := 2 * r + u₁ + u₂
  let E₂ : ℚ := r ^ 2 + 2 * r * (u₁ + u₂) + u₁ * u₂
  let D_cl_sq : ℚ := 4 * Fr * (h₁ - h₂) ^ 2
  let c₃ : ℚ := j45Sr2C3 r h₁ h₂ x₄ y₄
  let c₂ : ℚ := j45Sr2C2 r h₁ h₂ x₄ y₄
  let c₁ : ℚ := j45Sr2C1 r h₁ h₂ x₄ y₄
  let z₁ : ℚ := c₃ ^ 2
  let z₂ : ℚ := 5 * D_cl_sq - 2 * c₃ * c₂ - E₁ * c₃ ^ 2
  let z₃ : ℚ := c₂ ^ 2 + 2 * c₃ * c₁ - E₁ * z₂ - E₂ * c₃ ^ 2
  let W_u : ℚ := j45Sr2Wu r h₁ h₂ x₄ y₄
  let restc : ℚ :=
    -E₁ * E₂ * c₃ ^ 2 - E₁ * c₂ ^ 2 - 5 * E₁ * c₃ ^ 2 + 5 * E₂ * D_cl_sq -
      4 * E₂ * c₂ * c₃ + 25 * D_cl_sq + 2 * c₁ * c₂ - 10 * c₂ * c₃
  let z₄ : ℚ := W_u ^ 2 + 20 * Fr * restc
  ![z₁, z₂, z₃, z₄]

def j45Sr2WPoly (r h₁ h₂ x₄ y₄ : ℚ) : Fin 4 → ℚ :=
  let u₁ : ℚ := r + h₁
  let u₂ : ℚ := r + h₂
  let Fr : ℚ := j45Sr2Fr r
  let b1sq : ℚ := 5 * (x₄ + (r + u₁) * ((r + u₁) ^ 2 - r * u₁ - 5))
  let d1sq : ℚ := 5 * (y₄ + (r + u₂) * ((r + u₂) ^ 2 - r * u₂ - 5))
  let fourFr_b1d1 : ℚ := (j45Sr2G1 r h₁ - b1sq * h₁) * (j45Sr2G1 r h₂ - d1sq * h₂)
  let fourFr_y1py2_sq : ℚ :=
    4 * Fr * (4 * Fr + 2 * (j45Sr2G1 r h₁ - b1sq * h₁) * h₁ + 2 * (j45Sr2G1 r h₂ - d1sq * h₂) * h₂ +
      b1sq * h₁ ^ 2 + d1sq * h₂ ^ 2) + 2 * fourFr_b1d1 * h₁ * h₂
  let w_scale : ℚ := 4 * Fr * (h₁ - h₂) ^ 2
  ![w_scale, w_scale * (u₁ + u₂), w_scale * (u₁ * u₂),
    fourFr_y1py2_sq / 5 - (u₁ + u₂) * ((u₁ + u₂) ^ 2 - u₁ * u₂ - 5) * w_scale]

noncomputable def j45Sr2Hcl (r h₁ h₂ yr y₁ y₂ : ℚ) : Polynomial ℚ :=
  let u₁ : ℚ := r + h₁
  let u₂ : ℚ := r + h₂
  let Fr : ℚ := j45Sr2Fr r
  let Fpr : ℚ := (curvePoly45 ℚ).derivative.eval r
  let x₄ : ℚ := j45Sr2X4 r h₁ yr y₁
  let y₄ : ℚ := j45Sr2X4 r h₂ yr y₂
  let b1sq : ℚ := 5 * (x₄ + (r + u₁) * ((r + u₁) ^ 2 - r * u₁ - 5))
  let d1sq : ℚ := 5 * (y₄ + (r + u₂) * ((r + u₂) ^ 2 - r * u₂ - 5))
  Polynomial.C ((h₁ - h₂) * 2 * Fr) +
  Polynomial.C ((h₁ - h₂) * Fpr) * (Polynomial.X - Polynomial.C r) +
  (Polynomial.X - Polynomial.C r) ^ 2 *
    (Polynomial.C (j45Sr2G2 r h₁ - b1sq) * (Polynomial.X - Polynomial.C u₂) -
     Polynomial.C (j45Sr2G2 r h₂ - d1sq) * (Polynomial.X - Polynomial.C u₁))

noncomputable def j45Sr2Acl (r h₁ h₂ : ℚ) : Polynomial ℚ :=
  (Polynomial.X - Polynomial.C r) ^ 2 *
    (Polynomial.X - Polynomial.C (r + h₁)) * (Polynomial.X - Polynomial.C (r + h₂))

noncomputable def j45Sr2ZE1 (r h₁ h₂ yr y₁ y₂ : ℚ) : Fin 4 → ℚ :=
  let u₁ : ℚ := r + h₁
  let u₂ : ℚ := r + h₂
  let E₁ : ℚ := 2 * r + u₁ + u₂
  let E₂ : ℚ := r ^ 2 + 2 * r * (u₁ + u₂) + u₁ * u₂
  let D_cl : ℚ := 2 * yr * (h₁ - h₂)
  let H_cl : Polynomial ℚ := j45Sr2Hcl r h₁ h₂ yr y₁ y₂
  let c₃ : ℚ := H_cl.coeff 3
  let c₂ : ℚ := H_cl.coeff 2
  let c₁ : ℚ := H_cl.coeff 1
  let z₁ : ℚ := c₃ ^ 2
  let z₂ : ℚ := 5 * D_cl ^ 2 - 2 * c₃ * c₂ - E₁ * c₃ ^ 2
  let z₃ : ℚ := c₂ ^ 2 + 2 * c₃ * c₁ - E₁ * z₂ - E₂ * c₃ ^ 2
  let W : ℚ := E₁ * c₂ * c₃ + E₂ * c₃ ^ 2 - c₁ * c₃ + c₂ ^ 2
  let rest : ℚ :=
    -E₁ * E₂ * c₃ ^ 2 - E₁ * c₂ ^ 2 - 5 * E₁ * c₃ ^ 2 + 5 * E₂ * D_cl ^ 2 -
      4 * E₂ * c₂ * c₃ + 25 * D_cl ^ 2 + 2 * c₁ * c₂ - 10 * c₂ * c₃
  let z₄ : ℚ := W ^ 2 / (5 * D_cl ^ 2) + rest
  ![z₁, z₂, z₃, z₄]

noncomputable def j45Sr2WVec (r h₁ h₂ y₁ y₂ : ℚ) : Fin 4 → ℚ :=
  let u₁ : ℚ := r + h₁
  let u₂ : ℚ := r + h₂
  let Fr : ℚ := j45Sr2Fr r
  let H_diff : Polynomial ℚ :=
    Polynomial.C ((-y₂ - y₁) / (u₂ - u₁)) * (Polynomial.X - Polynomial.C u₁) + Polynomial.C y₁
  fun i => 4 * Fr * (h₁ - h₂) ^ 2 *
    rkummerRat45 ((Polynomial.X - Polynomial.C u₁) * (Polynomial.X - Polynomial.C u₂)) H_diff i

noncomputable def j45Sr2aDE2 (r u yr : ℚ) : ℚ :=
  8 * yr ^ 3 * (u - r) ^ 3

noncomputable def j45Sr2aHE2 (r u yr yu : ℚ) : Polynomial ℚ :=
  let Fr : ℚ := (curvePoly45 ℚ).eval r
  let Fpr : ℚ := (curvePoly45 ℚ).derivative.eval r
  let Fppr : ℚ := (curvePoly45 ℚ).derivative.derivative.eval r
  let L₂ : Polynomial ℚ :=
    Polynomial.C (8 * Fr ^ 2) +
    Polynomial.C (4 * Fr * Fpr) * (Polynomial.X - Polynomial.C r) +
    Polynomial.C (2 * Fr * Fppr - Fpr ^ 2) * (Polynomial.X - Polynomial.C r) ^ 2
  Polynomial.C ((u - r) ^ 3) * L₂ +
  Polynomial.C (8 * Fr * yr * yu - L₂.eval u) * (Polynomial.X - Polynomial.C r) ^ 3

noncomputable def j45Sr2aAE2 (r u : ℚ) : Polynomial ℚ :=
  (Polynomial.X - Polynomial.C r) ^ 3 * (Polynomial.X - Polynomial.C u)

noncomputable def j45Sr2aZE2 (r u yr yu : ℚ) : Fin 4 → ℚ :=
  let D_E2 : ℚ := j45Sr2aDE2 r u yr
  let H_E2 : Polynomial ℚ := j45Sr2aHE2 r u yr yu
  let c₃ : ℚ := H_E2.coeff 3
  let c₂ : ℚ := H_E2.coeff 2
  let c₁ : ℚ := H_E2.coeff 1
  let E₁ : ℚ := 3 * r + u
  let E₂ : ℚ := 3 * r ^ 2 + 3 * r * u
  let z₁ : ℚ := c₃ ^ 2
  let z₂ : ℚ := 5 * D_E2 ^ 2 - 2 * c₃ * c₂ - E₁ * c₃ ^ 2
  let z₃ : ℚ := c₂ ^ 2 + 2 * c₃ * c₁ - E₁ * z₂ - E₂ * c₃ ^ 2
  let W : ℚ := E₁ * c₂ * c₃ + E₂ * c₃ ^ 2 - c₁ * c₃ + c₂ ^ 2
  let rest : ℚ :=
    -E₁ * E₂ * c₃ ^ 2 - E₁ * c₂ ^ 2 - 5 * E₁ * c₃ ^ 2 + 5 * E₂ * D_E2 ^ 2 -
      4 * E₂ * c₂ * c₃ + 25 * D_E2 ^ 2 + 2 * c₁ * c₂ - 10 * c₂ * c₃
  let z₄ : ℚ := W ^ 2 / (5 * D_E2 ^ 2) + rest
  ![z₁, z₂, z₃, z₄]

noncomputable def j45Sr2aYUs (r u yr yu : ℚ) : Fin 4 → ℚ :=
  let H_RU : Polynomial ℚ :=
    Polynomial.C ((yu - yr) / (u - r)) * (Polynomial.X - Polynomial.C r) + Polynomial.C yr
  fun i => 5 * (u - r) ^ 2 * rkummerRat45 ((Polynomial.X - Polynomial.C r) * (Polynomial.X -
    Polynomial.C u)) H_RU i

end SingmastersConjecture
