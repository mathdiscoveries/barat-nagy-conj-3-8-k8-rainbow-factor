/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Function

/-!
# Specification Definitions (`BaratNagyConj38K8RainbowFactor.Defs`)

Defines `Arxiv1701_08220.Proper` and `Arxiv1701_08220.RainbowFactor` verbatim
as in `Challenge.lean`.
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

end Arxiv1701_08220
