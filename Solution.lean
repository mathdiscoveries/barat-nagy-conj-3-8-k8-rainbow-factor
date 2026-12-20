/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BaratNagyConj38K8RainbowFactor

/-!
# Palomar Solution: Refutation of Barát–Nagy Conjecture 3.8 at `n = 4` (`K₈`)

Discharges the two compared theorems in `Challenge.lean` directly from
`BaratNagyConj38K8RainbowFactor.obstruction` and
`BaratNagyConj38K8RainbowFactor.not_barat_nagy_factor` with zero `sorry`,
zero `native_decide`, and standard axioms only.
-/

@[expose] public section

namespace Arxiv1701_08220.SevenObstruction

/-- A proper seven-colouring of K₈ with no rainbow factor of either size. -/
theorem obstruction :
    ∃ c : Fin 8 → Fin 8 → Fin 7, Proper c ∧
      ¬ ∃ (V : Finset (Fin 8)) (E : Finset (Fin 8 × Fin 8)),
        (V.card = 7 ∨ V.card = 8) ∧ RainbowFactor c V E :=
  _root_.BaratNagyConj38K8RainbowFactor.obstruction

/-- Negation of the universal statement, witnessed at n = 4. -/
theorem not_barat_nagy_factor :
    ¬ ∀ (n : ℕ), 2 ≤ n →
      ∀ (c : Fin (2*n) → Fin (2*n) → Fin (2*n-1)), Proper c →
      ∃ (V : Finset (Fin (2*n))) (E : Finset (Fin (2*n) × Fin (2*n))),
        (V.card = 2*n - 1 ∨ V.card = 2*n) ∧ RainbowFactor c V E :=
  _root_.BaratNagyConj38K8RainbowFactor.not_barat_nagy_factor

end Arxiv1701_08220.SevenObstruction
