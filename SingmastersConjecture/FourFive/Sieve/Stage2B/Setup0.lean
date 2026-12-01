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

public import SingmastersConjecture.FourFive.Sieve.Stage2B.Certs
@[expose] public section
namespace SingmastersConjecture.Stage2B
private def chk : Bool := [cert13, cert14, cert15, cert16].all sieve45CertSetup
private theorem hchk : chk = true := by decide +kernel
theorem setup13_ok : sieve45CertSetup cert13 = true :=
  List.all_eq_true.mp hchk cert13 (by simp)
theorem setup14_ok : sieve45CertSetup cert14 = true :=
  List.all_eq_true.mp hchk cert14 (by simp)
theorem setup15_ok : sieve45CertSetup cert15 = true :=
  List.all_eq_true.mp hchk cert15 (by simp)
theorem setup16_ok : sieve45CertSetup cert16 = true :=
  List.all_eq_true.mp hchk cert16 (by simp)
end SingmastersConjecture.Stage2B
