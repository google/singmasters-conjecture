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
public import SingmastersConjecture.FourFive.Matveev

@[expose] public section

namespace SingmastersConjecture

noncomputable def polyGs45 (R : Type*) [CommRing R] : Polynomial R :=
  Polynomial.X ^ 10 - 15 * Polynomial.X ^ 8 + 63 * Polynomial.X ^ 6 -
  55 * Polynomial.X ^ 5 - 85 * Polynomial.X ^ 4 + 100 * Polynomial.X ^ 3 +
  36 * Polynomial.X ^ 2 - 45 * Polynomial.X - 25

abbrev F45 : Type := AdjoinRoot (polyGs45 ℚ)

noncomputable def s45 : F45 := AdjoinRoot.root (polyGs45 ℚ)

noncomputable def p45Poly : Polynomial ℚ :=
  (-1 / 25 : ℚ) • Polynomial.X ^ 7 + (14 / 25 : ℚ) • Polynomial.X ^ 5 -
  (49 / 25 : ℚ) • Polynomial.X ^ 3 + (13 / 5 : ℚ) • Polynomial.X ^ 2 +
  (36 / 25 : ℚ) • Polynomial.X - Polynomial.C (17 / 5 : ℚ)

noncomputable def p45 : F45 := Polynomial.aeval s45 p45Poly

noncomputable def alpha45 (r : ℤ) : F45 :=
  (r : F45) ^ 2 - (r : F45) * s45 + p45

noncomputable def delta45 : F45 :=
  s45 ^ 2 - 4 * p45

noncomputable def quadPoly45 (r : ℤ) : Polynomial F45 :=
  Polynomial.X ^ 2 - Polynomial.C (alpha45 r)

abbrev N45 (r : ℤ) : Type := AdjoinRoot (quadPoly45 r)

noncomputable def sqrtAlpha45 (r : ℤ) : N45 r := AdjoinRoot.root (quadPoly45 r)

end SingmastersConjecture
