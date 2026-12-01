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
private def chk : Bool := [cert18, cert19, cert20, cert21].all sieve45CertSetup
private theorem hchk : chk = true := by decide +kernel
theorem setup18_ok : sieve45CertSetup cert18 = true :=
  List.all_eq_true.mp hchk cert18 (by simp)
theorem setup19_ok : sieve45CertSetup cert19 = true :=
  List.all_eq_true.mp hchk cert19 (by simp)
theorem setup20_ok : sieve45CertSetup cert20 = true :=
  List.all_eq_true.mp hchk cert20 (by simp)
theorem setup21_ok : sieve45CertSetup cert21 = true :=
  List.all_eq_true.mp hchk cert21 (by simp)
end SingmastersConjecture.Stage2B
