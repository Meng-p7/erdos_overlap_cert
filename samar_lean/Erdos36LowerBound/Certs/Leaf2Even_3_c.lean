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

import Erdos36LowerBound.Certs.Leaf2Even_3_b

public import Erdos36LowerBound.Certs.Leaf2Data

@[expose] public section

namespace Erdos36.Certs.Leaf2

open Erdos36.CertKernel

theorem h_gersh_e_28_k0 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 224 bRevGroups_e uSumGroups_e ((pF8_e_28.drop 0).take 2) ((uS8_e_28.drop 0).take 2) = true := by decide
theorem h_gersh_e_28_k2 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 226 bRevGroups_e uSumGroups_e ((pF8_e_28.drop 2).take 2) ((uS8_e_28.drop 2).take 2) = true := by decide
theorem h_gersh_e_28_k4 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 228 bRevGroups_e uSumGroups_e ((pF8_e_28.drop 4).take 2) ((uS8_e_28.drop 4).take 2) = true := by decide
theorem h_gersh_e_28_k6 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 230 bRevGroups_e uSumGroups_e ((pF8_e_28.drop 6).take 2) ((uS8_e_28.drop 6).take 2) = true := by decide
theorem h_gersh_e_29_k0 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 232 bRevGroups_e uSumGroups_e ((pF8_e_29.drop 0).take 2) ((uS8_e_29.drop 0).take 2) = true := by decide
theorem h_gersh_e_29_k2 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 234 bRevGroups_e uSumGroups_e ((pF8_e_29.drop 2).take 2) ((uS8_e_29.drop 2).take 2) = true := by decide
theorem h_gersh_e_29_k4 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 236 bRevGroups_e uSumGroups_e ((pF8_e_29.drop 4).take 2) ((uS8_e_29.drop 4).take 2) = true := by decide
theorem h_gersh_e_29_k6 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 238 bRevGroups_e uSumGroups_e ((pF8_e_29.drop 6).take 2) ((uS8_e_29.drop 6).take 2) = true := by decide

end Erdos36.Certs.Leaf2
