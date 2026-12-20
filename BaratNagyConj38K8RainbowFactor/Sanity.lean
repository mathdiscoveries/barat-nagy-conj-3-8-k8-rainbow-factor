/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BaratNagyConj38K8RainbowFactor
public import Mathlib.Data.Fin.VecNotation

/-!
# Definition Calibration Checks (`BaratNagyConj38K8RainbowFactor.Sanity`)

Affirmative and negative tests for `Arxiv1701_08220.Proper` and
`Arxiv1701_08220.RainbowFactor` (including `sanity_proper_neg_const`, which
verifies that the constant colouring of `K₃` is not `Proper`). Both compared
theorems have zero outer binders.
-/

@[expose] public section

namespace BaratNagyConj38K8RainbowFactor.Sanity

open Arxiv1701_08220

/-- Proper 3-colouring of `K₃` (triangle with 3 distinct edge colours). -/
def k3Rainbow : Fin 3 → Fin 3 → Fin 3 :=
  ![![0, 0, 1],
    ![0, 0, 2],
    ![1, 2, 0]]

/-- Asymmetric 2-colouring of `K₂` (fails symmetry of `Proper`). -/
def k2Asym : Fin 2 → Fin 2 → Fin 2 :=
  ![![0, 0],
    ![1, 0]]

/-- The constant colour cannot give a proper colouring of a triangle. -/
theorem sanity_proper_neg_const :
    ¬ Proper (fun _ _ : Fin 3 => (0 : Fin 1)) := by
  intro h
  have e := h.2 0 1 2 (by decide) (by decide) rfl
  exact (by decide : (1 : Fin 3) ≠ 2) e

/-- An asymmetric colouring fails `Proper`. -/
theorem sanity_proper_neg_asym : ¬ Proper k2Asym := by
  intro h
  have e := h.1 0 1
  exact (by decide : (0 : Fin 2) ≠ 1) e

/-- `k3Rainbow` is a proper 3-colouring of `K₃`. -/
theorem sanity_proper_pos_k3 : Proper k3Rainbow := by
  unfold Proper k3Rainbow
  decide

/-- Proper 1-colouring of `K₂` (single edge `{0, 1}`). -/
theorem sanity_proper_pos_k2 :
    Proper (fun _ _ : Fin 2 => (0 : Fin 1)) := by
  unfold Proper
  decide

/-- `k3Rainbow` admits the full 3-cycle as a rainbow 2-factor on `K₃`. -/
theorem sanity_rainbow_pos_k3 :
    RainbowFactor k3Rainbow ({0, 1, 2} : Finset (Fin 3))
      ({(0, 1), (0, 2), (1, 2)} : Finset (Fin 3 × Fin 3)) := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · intro e1 he1 e2 he2 hcol
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he1 he2
    revert hcol
    rcases he1 with rfl | rfl | rfl <;> rcases he2 with rfl | rfl | rfl <;>
      decide

/-- Dropping one edge from `K₃` breaks the degree-2 requirement. -/
theorem sanity_rainbow_neg_deg1 :
    ¬ RainbowFactor k3Rainbow ({0, 1, 2} : Finset (Fin 3))
      ({(0, 1), (0, 2)} : Finset (Fin 3 × Fin 3)) := by
  intro h
  have hd := h.2.1 1 (by decide)
  revert hd
  decide

/-- Repeating a colour on `K₃` breaks `Set.InjOn`. -/
theorem sanity_rainbow_neg_monochrome :
    ¬ RainbowFactor (fun _ _ : Fin 3 => (0 : Fin 1))
      ({0, 1, 2} : Finset (Fin 3))
      ({(0, 1), (0, 2), (1, 2)} : Finset (Fin 3 × Fin 3)) := by
  intro h
  have hi := h.2.2 (by simp : ((0 : Fin 3), (1 : Fin 3)) ∈ _)
    (by simp : ((0 : Fin 3), (2 : Fin 3)) ∈ _) rfl
  exact (by decide : ((0 : Fin 3), (1 : Fin 3)) ≠ (0, 2)) hi

/-- Reversing an edge endpoint `(1, 0)` breaks `e.1 < e.2`. -/
theorem sanity_rainbow_neg_reversed :
    ¬ RainbowFactor k3Rainbow ({0, 1, 2} : Finset (Fin 3))
      ({(1, 0), (0, 2), (1, 2)} : Finset (Fin 3 × Fin 3)) := by
  intro h
  have ho := (h.1 (1, 0) (by decide)).1
  exact (by decide : ¬ ((1 : Fin 3) < 0)) ho

end BaratNagyConj38K8RainbowFactor.Sanity
