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
private def chk : Bool := [cert39, cert40, cert41, cert42].all sieve45CertSetup
private theorem hchk : chk = true := by decide +kernel
theorem setup39_ok : sieve45CertSetup cert39 = true :=
  List.all_eq_true.mp hchk cert39 (by simp)
theorem setup40_ok : sieve45CertSetup cert40 = true :=
  List.all_eq_true.mp hchk cert40 (by simp)
theorem setup41_ok : sieve45CertSetup cert41 = true :=
  List.all_eq_true.mp hchk cert41 (by simp)
theorem setup42_ok : sieve45CertSetup cert42 = true :=
  List.all_eq_true.mp hchk cert42 (by simp)
end SingmastersConjecture.Stage2B
