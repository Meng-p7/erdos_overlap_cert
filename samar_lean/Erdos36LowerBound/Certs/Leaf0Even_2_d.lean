/-
Copyright 2026 J. P. Samar and The Erdos36LowerBound Authors.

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

import Erdos36LowerBound.Certs.Leaf0Even_2_c

public import Erdos36LowerBound.Certs.Leaf0Data

@[expose] public section

namespace Erdos36.Certs.Leaf0

open Erdos36.CertKernel

theorem h_gersh_e_22_k0 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 176 bRevGroups_e uSumGroups_e ((pF8_e_22.drop 0).take 2) ((uS8_e_22.drop 0).take 2) = true := by decide
theorem h_gersh_e_22_k2 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 178 bRevGroups_e uSumGroups_e ((pF8_e_22.drop 2).take 2) ((uS8_e_22.drop 2).take 2) = true := by decide
theorem h_gersh_e_22_k4 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 180 bRevGroups_e uSumGroups_e ((pF8_e_22.drop 4).take 2) ((uS8_e_22.drop 4).take 2) = true := by decide
theorem h_gersh_e_22_k6 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 182 bRevGroups_e uSumGroups_e ((pF8_e_22.drop 6).take 2) ((uS8_e_22.drop 6).take 2) = true := by decide
theorem h_gersh_e_23_k0 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 184 bRevGroups_e uSumGroups_e ((pF8_e_23.drop 0).take 2) ((uS8_e_23.drop 0).take 2) = true := by decide
theorem h_gersh_e_23_k2 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 186 bRevGroups_e uSumGroups_e ((pF8_e_23.drop 2).take 2) ((uS8_e_23.drop 2).take 2) = true := by decide
theorem h_gersh_e_23_k4 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 188 bRevGroups_e uSumGroups_e ((pF8_e_23.drop 4).take 2) ((uS8_e_23.drop 4).take 2) = true := by decide
theorem h_gersh_e_23_k6 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 190 bRevGroups_e uSumGroups_e ((pF8_e_23.drop 6).take 2) ((uS8_e_23.drop 6).take 2) = true := by decide

end Erdos36.Certs.Leaf0
