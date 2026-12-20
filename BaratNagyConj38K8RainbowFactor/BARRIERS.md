# Formalization Scope and Barriers (`BaratNagyConj38K8RainbowFactor`)

## Formalized Claims

- **2 of 2 compared theorems** in `Challenge.lean`, `Solution.lean`, and `comparator.json`:
  1. `Arxiv1701_08220.SevenObstruction.obstruction` — existence of a proper 7-edge-colouring `c : Fin 8 → Fin 8 → Fin 7` of `K₈` containing no rainbow 2-factor on 7 or 8 vertices (witnessed explicitly in `BaratNagyConj38K8RainbowFactor/Proof.lean` by the twisted two-block `𝔽₂²` colouring `colour`, proved proper in `proper_colour` and obstruction-certified in `impossible`).
  2. `Arxiv1701_08220.SevenObstruction.not_barat_nagy_factor` — negation of Barát–Nagy Conjecture 3.8 (`arXiv:1701.08220v1`, Section 3) over all `n ≥ 2`: it is false that every proper `(2n - 1)`-edge-colouring of `K_{2n}` contains a rainbow 2-factor on `2n - 1` or `2n` vertices.
- **Self-contained pure-kernel proof:** `Solution.lean` and `BaratNagyConj38K8RainbowFactor/*.lean` compile under Lean 4 + Mathlib (`v4.35.0`) with zero `sorry` outside `Challenge.lean` (which intentionally holds the Palomar Comparator `sorry` placeholders), zero `native_decide`, zero custom axioms, and standard axioms `[propext, Classical.choice, Quot.sound]` only across all 9 explicitly listed public theorems in `BaratNagyConj38K8RainbowFactor/Verify.lean` (`7` in `Arxiv1701_08220.SevenObstruction` and `2` in `BaratNagyConj38K8RainbowFactor`, excluding the `8` calibration checks in `BaratNagyConj38K8RainbowFactor/Sanity.lean` and the `2` term aliases in `Solution.lean`).
- **Exact statement preservation:** Both specification definitions (`Arxiv1701_08220.Proper`, `Arxiv1701_08220.RainbowFactor`) and both compared theorem statements match the archived intake target (`target.lean`, `sha256: ed32dd0ab26f678815e8e91c4dfa55702779bb805f81416b13694a8a9b4a9bf1`) and certified disproof (`Disproof.certified.lean`, `sha256: 796ec37cb9ca89eabe3ced298cf3fc8fd71cbd66d7f8a1883166de6f7bb24c2d`) verbatim, with zero `FormalConjectures` dependency.

## External Hypotheses and Unformalized Main Claims

- **External hypotheses in `Challenge.lean`:** 0.
- **Unformalized main claims:** 0 (every main theorem claimed by this Lean package is formalized and compared).

## Scope Notes

1. **Counterexample at `n = 4` (`K₈`) only:** The formal proof uses only this value. The companion paper checks the minimum palette for `n = 2, 3` by enumeration and leaves `n ≥ 5` open.
2. **Source edition boundary (`arXiv:1701.08220v1` and *Ars Math. Contemp.* 2019):** All claims target Conjecture 3.8 of J. Barát and Z. L. Nagy, *Transversals in generalized Latin squares*, `arXiv:1701.08220v1`, Section 3, p. 7 (also available in the ELTE institutional repository; published in *Ars Math. Contemp.* 16 (2019), 39–47, `doi:10.26493/1855-3974.1316.2d2`, Zbl 1416.05054). The typeset 2019 journal text (pp. 45–46, library PDF copy) was also checked: it numbers the statement Conjecture 3.9 for proper edge-colourings by at least `2n - 1` colours with no small-`n` exception, so the 7-colouring of `K₈` refutes both wordings.
3. **Retention of both disjuncts (`2n - 1` or `2n` vertices):** Any 2-factor on `2n` vertices has `2n` edges and therefore cannot be rainbow under `2n - 1` colours; both disjuncts from Conjecture 3.8 are retained verbatim so the refutation excludes both sizes without weakening the source statement.
4. **Prior-work triage:** Logged searches in the companion archive checked arXiv, zbMATH, CORE, OEIS, Math Stack Exchange, GitHub, Zenodo (via DataCite), and four full-text forward-citation papers (`arXiv:1805.07564`, `arXiv:1805.10911v1`, `arXiv:1912.11230v1`, `arXiv:2005.00526v2`) with zero mentions of Conjecture 3.8 or a `K₈` counterexample; OpenAlex was rate-limited and secondary forward-citation channels remain open.
5. **The underlying Latin square is not new.** Adding one to each off-diagonal value of `colour` and placing zero on the diagonal gives a symmetric unipotent Latin square of order 8. It belongs to the same main class as entry 3 of Ian M. Wanless's undated `LS8notrans` dataset. This is one of the 33 transversal-free main classes of order 8 enumerated in I. M. Wanless, *A Generalisation of Transversals for Latin Squares*, *Electron. J. Combin.* 9 (2002), R12 (`doi:10.37236/1629`). The package claims only the explicit refutation of Barát–Nagy Conjecture 3.8 and published Conjecture 3.9 at `n = 4` via `K_8`.
6. B. D. McKay and I. M. Wanless (2021), *Enumeration of Latin squares with conjugate symmetry*, arXiv:2104.07902v1, Table 5 and Theorem 2.4(ii), pp. 15–16, relate one-factorizations to symmetric unipotent Latin squares. At order eight there are six classes under simultaneous row and column relabelling with an independent symbol permutation. The companion paper enumerates rainbow factors and transversals separately from the Lean proof.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
