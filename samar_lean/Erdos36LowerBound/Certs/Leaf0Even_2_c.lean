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

import Erdos36LowerBound.Certs.Leaf0Even_2_b

public import Erdos36LowerBound.Certs.Leaf0Data

@[expose] public section

namespace Erdos36.Certs.Leaf0

open Erdos36.CertKernel

theorem h_gersh_e_20_k0 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 160 bRevGroups_e uSumGroups_e ((pF8_e_20.drop 0).take 2) ((uS8_e_20.drop 0).take 2) = true := by decide
theorem h_gersh_e_20_k2 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 162 bRevGroups_e uSumGroups_e ((pF8_e_20.drop 2).take 2) ((uS8_e_20.drop 2).take 2) = true := by decide
theorem h_gersh_e_20_k4 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 164 bRevGroups_e uSumGroups_e ((pF8_e_20.drop 4).take 2) ((uS8_e_20.drop 4).take 2) = true := by decide
theorem h_gersh_e_20_k6 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 166 bRevGroups_e uSumGroups_e ((pF8_e_20.drop 6).take 2) ((uS8_e_20.drop 6).take 2) = true := by decide
theorem h_gersh_e_21_k0 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 168 bRevGroups_e uSumGroups_e ((pF8_e_21.drop 0).take 2) ((uS8_e_21.drop 0).take 2) = true := by decide
theorem h_gersh_e_21_k2 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 170 bRevGroups_e uSumGroups_e ((pF8_e_21.drop 2).take 2) ((uS8_e_21.drop 2).take 2) = true := by decide
theorem h_gersh_e_21_k4 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 172 bRevGroups_e uSumGroups_e ((pF8_e_21.drop 4).take 2) ((uS8_e_21.drop 4).take 2) = true := by decide
theorem h_gersh_e_21_k6 : checkRowBand8 true spec orbitBatches S_nat dKB2_e shiftMid_e 174 bRevGroups_e uSumGroups_e ((pF8_e_21.drop 6).take 2) ((uS8_e_21.drop 6).take 2) = true := by decide

end Erdos36.Certs.Leaf0
