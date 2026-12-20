/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Function

/-!
# Palomar Challenge: Refutation of Barát–Nagy Conjecture 3.8 at `n = 4` (`K₈`)

Standalone Lean 4 + Mathlib (`v4.35.0`) specification targeting János Barát and
Zoltán Lóránt Nagy, *Transversals in generalized Latin squares*,
`arXiv:1701.08220v1`, §3, Conjecture 3.8.

Both specification definitions (`Proper` and `RainbowFactor`) and both
compared theorems (`obstruction` and `not_barat_nagy_factor`) were authored
in-house for this standalone package directly from the prose statement of
Barát–Nagy Conjecture 3.8 (`arXiv:1701.08220v1`, §3; published as
Conjecture 3.9 in *Ars Math. Contemp.* 16 (2019), 39–47), with no external
upstream Lean formalization. Both compared theorems are pure
existence/refutation statements; an explicit `Fin 8 → Fin 8 → Fin 7` witness
matrix is provided in `BaratNagyConj38K8RainbowFactor/Proof.lean`.

By design of the Palomar Comparator interface, the two compared theorems below
intentionally hold `sorry` placeholders; `Solution.lean` and
`BaratNagyConj38K8RainbowFactor` prove both with zero `sorry`, zero
`native_decide`, and standard axioms only.
-/

@[expose] public section

namespace Arxiv1701_08220

/-- The values on the diagonal are ignored. A colour occurs at most
once around each vertex, so the 2n−1 available colours are all used. -/
def Proper {m k : ℕ} (c : Fin m → Fin m → Fin k) : Prop :=
  (∀ i j, c i j = c j i) ∧
  ∀ i j l, i ≠ j → i ≠ l → c i j = c i l → j = l

/-- Use the smaller endpoint first so each edge appears just once. -/
def RainbowFactor {m k : ℕ} (c : Fin m → Fin m → Fin k)
    (V : Finset (Fin m)) (E : Finset (Fin m × Fin m)) : Prop :=
  (∀ e ∈ E, e.1 < e.2 ∧ e.1 ∈ V ∧ e.2 ∈ V) ∧
  (∀ i ∈ V, (E.filter (fun e => e.1 = i ∨ e.2 = i)).card = 2) ∧
  Set.InjOn (fun e : Fin m × Fin m => c e.1 e.2) (E : Set _)

namespace SevenObstruction

/-- A proper seven-colouring of K₈ with no rainbow factor of either size. -/
theorem obstruction :
    ∃ c : Fin 8 → Fin 8 → Fin 7, Proper c ∧
      ¬ ∃ (V : Finset (Fin 8)) (E : Finset (Fin 8 × Fin 8)),
        (V.card = 7 ∨ V.card = 8) ∧ RainbowFactor c V E := by
  sorry

/-- Negation of the universal statement, witnessed at n = 4. -/
theorem not_barat_nagy_factor :
    ¬ ∀ (n : ℕ), 2 ≤ n →
      ∀ (c : Fin (2*n) → Fin (2*n) → Fin (2*n-1)), Proper c →
      ∃ (V : Finset (Fin (2*n))) (E : Finset (Fin (2*n) × Fin (2*n))),
        (V.card = 2*n - 1 ∨ V.card = 2*n) ∧ RainbowFactor c V E := by
  sorry

end SevenObstruction
end Arxiv1701_08220
