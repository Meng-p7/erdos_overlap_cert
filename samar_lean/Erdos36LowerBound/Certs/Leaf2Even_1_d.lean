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

import Erdos36LowerBound.Certs.Leaf2Even_1_c

public import Erdos36LowerBound.Certs.Leaf2Data

@[expose] public section

namespace Erdos36.Certs.Leaf2

open Erdos36.CertKernel

theorem h_gersh_e_14_k0 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 112 bRevGroups_e uSumGroups_e ((pF8_e_14.drop 0).take 2) ((uS8_e_14.drop 0).take 2) = true := by decide
theorem h_gersh_e_14_k2 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 114 bRevGroups_e uSumGroups_e ((pF8_e_14.drop 2).take 2) ((uS8_e_14.drop 2).take 2) = true := by decide
theorem h_gersh_e_14_k4 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 116 bRevGroups_e uSumGroups_e ((pF8_e_14.drop 4).take 2) ((uS8_e_14.drop 4).take 2) = true := by decide
theorem h_gersh_e_14_k6 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 118 bRevGroups_e uSumGroups_e ((pF8_e_14.drop 6).take 2) ((uS8_e_14.drop 6).take 2) = true := by decide
theorem h_gersh_e_15_k0 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 120 bRevGroups_e uSumGroups_e ((pF8_e_15.drop 0).take 2) ((uS8_e_15.drop 0).take 2) = true := by decide
theorem h_gersh_e_15_k2 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 122 bRevGroups_e uSumGroups_e ((pF8_e_15.drop 2).take 2) ((uS8_e_15.drop 2).take 2) = true := by decide
theorem h_gersh_e_15_k4 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 124 bRevGroups_e uSumGroups_e ((pF8_e_15.drop 4).take 2) ((uS8_e_15.drop 4).take 2) = true := by decide
theorem h_gersh_e_15_k6 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 126 bRevGroups_e uSumGroups_e ((pF8_e_15.drop 6).take 2) ((uS8_e_15.drop 6).take 2) = true := by decide

end Erdos36.Certs.Leaf2
