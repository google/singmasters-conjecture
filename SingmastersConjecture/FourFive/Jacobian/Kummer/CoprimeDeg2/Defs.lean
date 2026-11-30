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

@[expose] public section

namespace SingmastersConjecture

def j45CoprimeU4 (s₁ s₂ b₁ b₀ t₁ t₂ d₁ d₀ eps : ℚ) : Fin 4 → ℚ :=
  let al₁ : ℚ := s₁ - t₁
  let al₀ : ℚ := t₂ - s₂
  let R : ℚ := al₁ ^ 2 * s₂ + al₁ * al₀ * s₁ + al₀ ^ 2
  let u₁ : ℚ := b₁ * al₀ - b₀ * al₁
  let u₀ : ℚ := b₁ * al₁ * s₂ + b₀ * (al₁ * s₁ + al₀)
  let v₁ : ℚ := -d₁ * al₀ + d₀ * al₁
  let v₀ : ℚ := -d₁ * al₁ * t₂ - d₀ * (al₁ * t₁ + al₀)
  let E₁ : ℚ := s₁ + t₁
  let E₂ : ℚ := s₂ + t₂ + s₁ * t₁
  let C₃ : ℚ := u₁ + eps * v₁
  let C₂ : ℚ := (u₀ - t₁ * u₁) + eps * (v₀ - s₁ * v₁)
  let C₁ : ℚ := (t₂ * u₁ - t₁ * u₀) + eps * (s₂ * v₁ - s₁ * v₀)
  let z₁ : ℚ := C₃ ^ 2
  let z₂ : ℚ := 5 * R ^ 2 - 2 * C₃ * C₂ - E₁ * C₃ ^ 2
  let z₃ : ℚ := C₂ ^ 2 + 2 * C₃ * C₁ - E₁ * z₂ - E₂ * C₃ ^ 2
  let W : ℚ := E₁ * C₂ * C₃ + E₂ * C₃ ^ 2 - C₁ * C₃ + C₂ ^ 2
  let rest : ℚ :=
    -E₁ * E₂ * C₃ ^ 2 - E₁ * C₂ ^ 2 - 5 * E₁ * C₃ ^ 2 + 5 * E₂ * R ^ 2 -
      4 * E₂ * C₂ * C₃ + 25 * R ^ 2 + 2 * C₁ * C₂ - 10 * C₂ * C₃
  let z₄ : ℚ := W ^ 2 / (5 * R ^ 2) + rest
  ![z₁, z₂, z₃, z₄]

end SingmastersConjecture
