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
public import SingmastersConjecture.FourFive.Sieve.Stage1.PrimeVerifierCert661

/-!
# Stage 1 x-Slice 1 ([416, 661)) Verification for Prime p=661
-/

@[expose] public section

namespace SingmastersConjecture

set_option maxHeartbeats 4000000 in
-- Kernel decide for x-slice [416, 661) on prime p=661
theorem chk_661_x1 :
    s1CheckXSlice cert_661 pksChunks_661 dgsChunks_661 nDgs_661 416 245 = true := by
  decide +kernel

end SingmastersConjecture
