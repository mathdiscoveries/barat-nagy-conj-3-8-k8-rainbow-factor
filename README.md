# Refutation of Barát–Nagy Conjecture 3.8 at n = 4 (K₈)

Standalone Lean 4 + Mathlib (`v4.35.0`) formalization refuting Conjecture 3.8 of János Barát and Zoltán Lóránt Nagy (*Transversals in generalized Latin squares*, `arXiv:1701.08220v1`, Section 3, p. 7) at `n = 4` by exhibiting an explicit proper 7-edge-colouring of `K₈` that contains no rainbow 2-factor on 7 or 8 vertices.

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Summary of Formally Checked Results

`Challenge.lean` states the self-contained specification (with the two expected Palomar Comparator `sorry` placeholders). `Solution.lean` and the `BaratNagyConj38K8RainbowFactor` library prove both compared theorems unconditionally with zero `sorry`, zero `native_decide`, and standard Lean 4 axioms only (`propext`, `Classical.choice`, `Quot.sound`):

| Compared theorem | Module | Mathematical content |
|---|---|---|
| `Arxiv1701_08220.SevenObstruction.obstruction` | `Solution.lean` (via `BaratNagyConj38K8RainbowFactor/Proof.lean`) | Existence of a proper 7-edge-colouring `c : Fin 8 → Fin 8 → Fin 7` of `K₈` containing no rainbow 2-factor on `7` or `8` vertices (witnessed explicitly by the twisted two-block `𝔽₂²` colouring `colour`, proved proper in `proper_colour` and obstruction-certified in `impossible` via an endpoint-sum invariant in `ℤ/3 × 𝔽₂ × 𝔽₂`). |
| `Arxiv1701_08220.SevenObstruction.not_barat_nagy_factor` | `Solution.lean` (via `BaratNagyConj38K8RainbowFactor/Proof.lean`) | Negation of Barát–Nagy Conjecture 3.8 over all `n ≥ 2`: it is false that every proper `(2n - 1)`-edge-colouring of `K_{2n}` contains a rainbow 2-factor on `2n - 1` or `2n` vertices. |

## Package Layout

- `Challenge.lean` — Palomar Comparator specification (`Arxiv1701_08220.Proper`, `Arxiv1701_08220.RainbowFactor`, and the two compared theorems `obstruction` and `not_barat_nagy_factor`).
- `Solution.lean` — Palomar Comparator solution discharging both compared theorems directly from `BaratNagyConj38K8RainbowFactor`.
- `BaratNagyConj38K8RainbowFactor.lean` — Root library module importing `Defs` and `Proof`.
- `BaratNagyConj38K8RainbowFactor/Defs.lean` — Specification definitions verbatim as in `Challenge.lean`.
- `BaratNagyConj38K8RainbowFactor/Proof.lean` — Complete unconditional proof: endpoint-sum identity (`factor_sum`), edge count (`factor_count`), colour representatives (`representatives`), explicit twisted two-block `K₈` colouring (`colour`, `proper_colour`), weight identity (`edge_weight`), finite weight mismatch (`mismatch`), obstruction (`impossible`), and both compared theorems.
- `BaratNagyConj38K8RainbowFactor/Sanity.lean` — Eight calibration checks (`3` affirmative, `5` negative) testing symmetry, properness, degree-2 regularity, rainbow injectivity, and canonical edge orientation on `Proper` and `RainbowFactor`.
- `BaratNagyConj38K8RainbowFactor/Verify.lean` — `#print axioms` audit covering the `9` explicitly listed public theorems of `BaratNagyConj38K8RainbowFactor` (`7` in `Arxiv1701_08220.SevenObstruction` and `2` in `BaratNagyConj38K8RainbowFactor`, excluding the `8` calibration checks in `Sanity.lean` and the `2` term aliases in `Solution.lean`).
- `BaratNagyConj38K8RainbowFactor/BARRIERS.md` — Formalization scope, edition boundary (`arXiv:1701.08220v1`), and the scope of the finite checks.

## Prior Work and Related Work

- **J. Barát and Z. L. Nagy (2017/2019)**, *Transversals in generalized Latin squares*, `arXiv:1701.08220v1`, Section 3, Conjecture 3.8, p. 7 (published in *Ars Math. Contemp.* 16 (2019), 39–47, `doi:10.26493/1855-3974.1316.2d2`, Zbl 1416.05054, where it is Conjecture 3.9, p. 45, for proper edge-colourings by at least `2n - 1` colours; preprint text checked via `arXiv:1701.08220v1` and ELTE repository; typeset journal text of pp. 45–46 checked from a library PDF copy): poses Conjecture 3.8 refuted here at `n = 4`.
- **I. M. Wanless**, `LS8notrans` data (undated dataset file), entry 3, and **I. M. Wanless (2002)**, *Electronic Journal of Combinatorics* 9, R12 (`doi:10.37236/1629`) (counts `33` main classes of order-8 Latin squares without transversals): the order-8 Latin square read off `colour` (colours shifted by 1, diagonal set to a fresh symbol 0) is in the same main class as `LS8notrans` entry 3 (main-class map checked on all `64` cells; brute force over all `40320` permutations finds `0` transversals in either square). The underlying Latin square is this known transversal-free main class, not a new one; this package claims only the explicit refutation of Conjecture 3.8 at `n = 4` via `K₈`.
- B. D. McKay and I. M. Wanless (2021), *Enumeration of Latin squares with conjugate symmetry*, arXiv:2104.07902v1, Table 5 and Theorem 2.4(ii), pp. 15–16, relate one-factorizations to symmetric unipotent Latin squares. At order eight there are six classes under simultaneous row and column relabelling with an independent symbol permutation. The companion paper enumerates rainbow factors and transversals separately from the Lean proof.
- **R. Montgomery, A. Pokrovskiy, and B. Sudakov (2019)**, *Decompositions into spanning rainbow structures*, `arXiv:1805.07564`, *Proc. Lond. Math. Soc.* (`doi:10.1112/plms.12245`; full arXiv PDF read): cites Barát–Nagy for generalized Latin square decompositions (Conjecture 3.4), without mentioning Conjecture 3.8 or `K₈`.
- **P. Keevash and L. Yepremyan (2018)**, *On the number of symbols that forces a transversal*, `arXiv:1805.10911v1` (full arXiv PDF read): cites Barát–Nagy for the `3n²/4` upper bound on `l(n)`, without mentioning 2-factors or Conjecture 3.8.
- **D. Best and I. M. Wanless (2020)**, *Parity of transversals of Latin squares*, `arXiv:1912.11230v1`, *Algebr. Comb.* (`doi:10.5802/alco.103`; full arXiv PDF read): cites Barát–Nagy (2019), without mentioning 2-factors or Conjecture 3.8.
- **P. Keevash, A. Pokrovskiy, B. Sudakov, and L. Yepremyan (2022)**, *New bounds for Ryser's conjecture and related problems*, `arXiv:2005.00526v2`, *Trans. Amer. Math. Soc. Ser. B* (`doi:10.1090/btran/92`; full arXiv PDF read): cites Barát–Nagy for the `3n²/4` bound on `l(n)`, without mentioning 2-factors or Conjecture 3.8.

## Build and Verify

```bash
lake build BaratNagyConj38K8RainbowFactor Challenge Solution BaratNagyConj38K8RainbowFactor.Sanity BaratNagyConj38K8RainbowFactor.Verify
```

Axiom verification (`BaratNagyConj38K8RainbowFactor/Verify.lean`) and definition checks (`BaratNagyConj38K8RainbowFactor/Sanity.lean`) confirm zero `sorry` outside `Challenge.lean`, zero `native_decide`, and standard Lean 4 axioms only across the `9` explicitly listed public theorems of `BaratNagyConj38K8RainbowFactor` (excluding the `8` calibration checks in `Sanity.lean` and the `2` term aliases in `Solution.lean`).

## License

Apache-2.0 (`LICENSE`).

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
