/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import BaratNagyConj38K8RainbowFactor.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Defs

import Mathlib.Tactic.Choose

/-!
# Endpoint-Sum Obstruction for `K₈` Rainbow 2-Factors

Standalone Lean 4.35.0 proof adapted from the archived certified disproof
(`Disproof.certified.lean`, `sha256: 796ec37cb9ca89eabe3ced298cf3fc8fd71cbd66d7f8a1883166de6f7bb24c2d`)
with zero `FormalConjectures` dependency.
-/

@[expose] public section

namespace Arxiv1701_08220.SevenObstruction

variable {m k : ℕ} {c : Fin m → Fin m → Fin k}
    {V : Finset (Fin m)} {E : Finset (Fin m × Fin m)}

open Finset

/-- Count the contribution of each endpoint once along each selected edge. -/
theorem factor_sum (h : RainbowFactor c V E) {G : Type} [AddCommMonoid G]
    (w : Fin m → G) :
    ∑ e ∈ E, (w e.1 + w e.2) = (∑ i ∈ V, w i) + ∑ i ∈ V, w i := by
  classical
  calc
    _ = ∑ e ∈ E, ∑ i ∈ V, if e.1 = i ∨ e.2 = i then w i else 0 := by
      refine sum_congr rfl fun e he => ?_
      obtain ⟨hlt, ha, hb⟩ := h.1 e he
      have split (i : Fin m) :
          (if e.1 = i ∨ e.2 = i then w i else 0) =
          (if e.1 = i then w i else 0) + (if e.2 = i then w i else 0) := by
        by_cases hi : e.1 = i
        · subst i
          simp [ne_of_gt hlt]
        · simp [hi]
      simp_rw [split]
      rw [sum_add_distrib]
      simp [ha, hb]
    _ = ∑ i ∈ V, (w i + w i) := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      rw [← sum_filter, sum_const, h.2.1 i hi, two_nsmul]
    _ = _ := sum_add_distrib

/-- Every 2-factor on `V` has exactly `|V|` edges. -/
theorem factor_count (h : RainbowFactor c V E) : E.card = V.card := by
  have he := factor_sum h (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at he
  omega

/-- If at least k vertices are used, there is exactly one edge per colour. -/
theorem representatives (h : RainbowFactor c V E) (hv : k ≤ V.card) :
    V.card = k ∧ ∃ g : Fin k → Fin m × Fin m,
      (∀ i, g i ∈ E ∧ c (g i).1 (g i).2 = i) ∧ univ.image g = E := by
  classical
  let col := fun e : Fin m × Fin m => c e.1 e.2
  have count : (E.image col).card = V.card :=
    (card_image_of_injOn h.2.2).trans (factor_count h)
  have ub := card_le_univ (E.image col)
  rw [Fintype.card_fin, count] at ub
  have eq := le_antisymm ub hv
  have full : E.image col = univ := eq_univ_of_card _ (by
    rw [count, eq, Fintype.card_fin])
  have ex (i : Fin k) : ∃ e ∈ E, col e = i :=
    mem_image.mp (by rw [full]; exact mem_univ i)
  choose g hg hg' using ex
  refine ⟨eq, g, fun i => ⟨hg i, hg' i⟩, ?_⟩
  ext e
  constructor
  · intro he
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    exact hg i
  · intro he
    exact mem_image.mpr ⟨col e, mem_univ _, h.2.2 (hg _) he (hg' _)⟩

open scoped Fin.CommRing

/-- Additive weight group `ℤ/3 × ℤ/2 × ℤ/2` separating twisted internal colours. -/
abbrev W := Fin 3 × Fin 2 × Fin 2

/-- The first coordinate records membership in the lower four vertices.
The last two give distinct labels within each half. -/
def w : Fin 8 → W :=
  ![(1,0,0), (1,1,0), (1,0,1), (1,1,1),
    (0,0,0), (0,1,0), (0,0,1), (0,1,1)]

/-- The second half cyclically permutes the three internal colours. -/
def colour : Fin 8 → Fin 8 → Fin 7 :=
  ![![0,0,1,2,3,4,5,6],
    ![0,0,2,1,4,3,6,5],
    ![1,2,0,0,5,6,3,4],
    ![2,1,0,0,6,5,4,3],
    ![3,4,5,6,0,2,0,1],
    ![4,3,6,5,2,0,1,0],
    ![5,6,3,4,0,1,0,2],
    ![6,5,4,3,1,0,2,0]]

set_option maxHeartbeats 2000000 in
/-- `colour` is a proper 7-edge-colouring of `K₈`. -/
theorem proper_colour : Proper colour := by
  unfold Proper
  decide +kernel

/-- Only the first three colours have a choice of endpoint sums. -/
def weight (a : Bool) : Fin 7 → W :=
  ![if a then (2,1,0) else (0,0,1),
    if a then (2,0,1) else (0,1,1),
    if a then (2,1,1) else (0,1,0),
    (1,0,0), (1,1,0), (1,0,1), (1,1,1)]

/-- Every ordered edge `(i, j)` (`i < j`) has weight determined by its colour
and (for colours 0, 1, 2) whether it lies in the lower or upper half. -/
theorem edge_weight : ∀ i j : Fin 8, i < j →
    w i + w j = weight (decide (i.val < 4)) (colour i j) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
/-- For any seven different colours, adding twice the omitted label
cannot give twice the sum of all eight labels. -/
theorem mismatch (a : Fin 7 → Bool) (j : Fin 8) :
    (∑ i : Fin 7, weight (a i) i) + (w j + w j) ≠
      (∑ v : Fin 8, w v) + ∑ v : Fin 8, w v := by
  have small : ∀ x y z : Bool, ∀ t : Fin 8,
      (weight x 0 + (weight y 1 + (weight z 2 +
        ((1,0,0) + ((1,1,0) + ((1,0,1) + ((1,1,1) + (0 : W)))))))) +
        (w t + w t) ≠ (1,0,0) + (1,0,0) := by
    decide +kernel
  have total : (∑ v : Fin 8, w v) = (1,0,0) := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    decide +kernel
  rw [total]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  exact small (a 0) (a 1) (a 2) j

/-- `colour` admits no rainbow 2-factor on 7 or more vertices. -/
theorem impossible (S : Finset (Fin 8)) (T : Finset (Fin 8 × Fin 8))
    (hs : 7 ≤ S.card) (hf : RainbowFactor colour S T) : False := by
  obtain ⟨hsize, g, hg, hT⟩ := representatives hf hs
  have hinj : Set.InjOn g (univ : Finset (Fin 7)) := by
    intro i _ j _ hij
    exact (hg i).2.symm.trans ((congrArg
      (fun e : Fin 8 × Fin 8 => colour e.1 e.2) hij).trans (hg j).2)
  have one : Sᶜ.card = 1 := by
    rw [card_compl, Fintype.card_fin, hsize]
  obtain ⟨j, hj⟩ := card_eq_one.mp one
  let a := fun i => decide ((g i).1.val < 4)
  have hsum : (∑ i : Fin 7, weight (a i) i) =
      (∑ v ∈ S, w v) + ∑ v ∈ S, w v := by
    rw [← factor_sum hf w, ← hT, sum_image hinj]
    refine sum_congr rfl fun i _ => ?_
    rw [edge_weight _ _ (hf.1 _ (hg i).1).1, (hg i).2]
  have hs' := sum_add_sum_compl S w
  rw [hj, sum_singleton] at hs'
  apply mismatch a j
  rw [hsum, ← hs']
  ac_rfl

end Arxiv1701_08220.SevenObstruction

namespace BaratNagyConj38K8RainbowFactor

open Arxiv1701_08220

/-- A proper seven-colouring of K₈ with no rainbow factor of either size. -/
theorem obstruction :
    ∃ c : Fin 8 → Fin 8 → Fin 7, Proper c ∧
      ¬ ∃ (V : Finset (Fin 8)) (E : Finset (Fin 8 × Fin 8)),
        (V.card = 7 ∨ V.card = 8) ∧ RainbowFactor c V E := by
  refine ⟨SevenObstruction.colour, SevenObstruction.proper_colour, ?_⟩
  rintro ⟨V, E, h, hf⟩
  exact SevenObstruction.impossible V E (by omega) hf

/-- Negation of the universal statement, witnessed at n = 4. -/
theorem not_barat_nagy_factor :
    ¬ ∀ (n : ℕ), 2 ≤ n →
      ∀ (c : Fin (2*n) → Fin (2*n) → Fin (2*n-1)), Proper c →
      ∃ (V : Finset (Fin (2*n))) (E : Finset (Fin (2*n) × Fin (2*n))),
        (V.card = 2*n - 1 ∨ V.card = 2*n) ∧ RainbowFactor c V E := by
  intro h
  obtain ⟨c, hc, hn⟩ := obstruction
  exact hn (h 4 (by decide) c hc)

end BaratNagyConj38K8RainbowFactor
