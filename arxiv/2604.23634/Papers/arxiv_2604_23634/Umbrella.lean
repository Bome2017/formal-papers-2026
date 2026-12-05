module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laszlo Csirmaz, "On the Supremum of
   Singleton Ratios in Submodular Functions", arXiv:2604.23634,
   https://arxiv.org/abs/2604.23634. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23634.Defs
public import Papers.arxiv_2604_23634.UpperBound
public import Papers.arxiv_2604_23634.LowerBound

/-!
# On the Supremum of Singleton Ratios in Submodular Functions (`arXiv:2604.23634`)

Public export module for the Lean 4 formalization of Laszlo Csirmaz, *On the Supremum of
Singleton Ratios in Submodular Functions* (`arXiv:2604.23634`,
`sdsf.tex`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2604_23634.singletonRatio`, `Papers.arxiv_2604_23634.IndepOf`,
  `Papers.arxiv_2604_23634.IsReduced`, `Papers.arxiv_2604_23634.lambdaRatio`,
  `Papers.arxiv_2604_23634.baseBoundingBox`: core definitions (`Defs`).
- `Papers.arxiv_2604_23634.exists_isReduced_decomp`: maximal `a`-reduced decomposition
  (`Defs`).
- `Papers.arxiv_2604_23634.lambdaRatio_eq_max_extremalRayGen`,
  `Papers.arxiv_2604_23634.lambdaRatio_lt_two_pow_two_pow`: attainment at an extremal ray
  and doubly exponential upper bound $\lambda_n < 2^{2^n}$ (`UpperBound`).
- `Papers.arxiv_2604_23634.HasExtremalMargins`,
  `Papers.arxiv_2604_23634.hasExtremalMargins_of_decomp`,
  `Papers.arxiv_2604_23634.condMut_ge_of_hasExtremalMargins`,
  `Papers.arxiv_2604_23634.singletonRatio_ge_of_hasExtremalMargins`,
  `Papers.arxiv_2604_23634.exists_polymatroid_hasExtremalMargins`,
  `Papers.arxiv_2604_23634.div_two_mul_logb_le_lambdaRatio`: extremal-margin framework,
  entropic construction over $\mathbb{F}_2$, and lower bound
  $n / (2 \log_2 n) \le \lambda_n$ for all $n \ge 2$ (`LowerBound`).
- `Papers.arxiv_2604_23634.lambdaRatio_bounds`: combined upper and lower bounds of Theorem 1.

## Source correspondence

All references are to `sdsf.tex` (`arXiv:2604.23634`):
- Section 2: `PaperLib.Optimization.Combinatorial.PolymatroidCone`,
  `Papers.arxiv_2604_23634.Defs` (`basePolyhedron_subset_baseBoundingBox`).
- Section 3 (`\label{sec:main}`, Definitions 1–2):
  `Papers.arxiv_2604_23634.Defs`.
- Section 3 (`\label{thm:main}`, upper bound and `\label{lemma:red}`):
  `Papers.arxiv_2604_23634.Defs`, `Papers.arxiv_2604_23634.UpperBound`.
- Section 3 (`\label{thm:main}`, lower bound, Conditions `(i)`–`(ii)`,
  Properties `(a)`–`(c)`): `Papers.arxiv_2604_23634.LowerBound`.

## Formalization Notes

None. See `README.md`.
-/

public section

namespace Papers.arxiv_2604_23634

/-- Main supremum singleton-ratio bounds: for every ground-set cardinality `n ≥ 2`, the supremum
`lambdaRatio n` of singleton ratios of `a`-reduced polymatroid rank functions satisfies
`n / (2 * log₂ n) ≤ lambdaRatio n < 2 ^ (2 ^ n)`. -/
theorem lambdaRatio_bounds {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) / (2 * Real.logb 2 n) ≤ lambdaRatio n ∧ lambdaRatio n < (2 : ℝ) ^ (2 ^ n) :=
  ⟨div_two_mul_logb_le_lambdaRatio hn, lambdaRatio_lt_two_pow_two_pow n⟩

end Papers.arxiv_2604_23634

end
