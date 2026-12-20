/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BaratNagyConj38K8RainbowFactor

/-!
# Axiom Verification (`BaratNagyConj38K8RainbowFactor.Verify`)

Queries `#print axioms` on all 9 explicitly listed public theorems of
`BaratNagyConj38K8RainbowFactor` (7 in `Arxiv1701_08220.SevenObstruction` and
2 in `BaratNagyConj38K8RainbowFactor`, excluding the 8 calibration checks in
`BaratNagyConj38K8RainbowFactor.Sanity`).
-/

#print axioms Arxiv1701_08220.SevenObstruction.factor_sum
#print axioms Arxiv1701_08220.SevenObstruction.factor_count
#print axioms Arxiv1701_08220.SevenObstruction.representatives
#print axioms Arxiv1701_08220.SevenObstruction.proper_colour
#print axioms Arxiv1701_08220.SevenObstruction.edge_weight
#print axioms Arxiv1701_08220.SevenObstruction.mismatch
#print axioms Arxiv1701_08220.SevenObstruction.impossible
#print axioms BaratNagyConj38K8RainbowFactor.obstruction
#print axioms BaratNagyConj38K8RainbowFactor.not_barat_nagy_factor
