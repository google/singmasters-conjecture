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
private def chk : Bool := [cert22, cert23, cert24, cert25].all sieve45CertSetup
private theorem hchk : chk = true := by decide +kernel
theorem setup22_ok : sieve45CertSetup cert22 = true :=
  List.all_eq_true.mp hchk cert22 (by simp)
theorem setup23_ok : sieve45CertSetup cert23 = true :=
  List.all_eq_true.mp hchk cert23 (by simp)
theorem setup24_ok : sieve45CertSetup cert24 = true :=
  List.all_eq_true.mp hchk cert24 (by simp)
theorem setup25_ok : sieve45CertSetup cert25 = true :=
  List.all_eq_true.mp hchk cert25 (by simp)
end SingmastersConjecture.Stage2B
