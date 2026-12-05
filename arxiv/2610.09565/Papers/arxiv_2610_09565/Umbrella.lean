module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Gutierrez, Grover Ugarte, "Dynamic
   Coloring and Graph Squares of Regular Graphs", arXiv:2610.09565,
   https://arxiv.org/abs/2610.09565. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09565.CirculantDynamic
public import Papers.arxiv_2610_09565.DiamondStructure
public import Papers.arxiv_2610_09565.DiamondStructure.ClawFreeBound
public import Papers.arxiv_2610_09565.DiamondStructure.Lifting
public import Papers.arxiv_2610_09565.DiamondStructure.Oum
public import Papers.arxiv_2610_09565.DynamicColoring
public import Papers.arxiv_2610_09565.ExceptionalGraphs
public import Papers.arxiv_2610_09565.HamiltonianCubic
public import Papers.arxiv_2610_09565.IncidenceChoosability

/-!
# Dynamic Coloring and Graph Squares of Regular Graphs (`arXiv:2610.09565`)

Root module for the Lean 4 formalization of:

> Juan Gutierrez and Grover Ugarte, *"Dynamic Coloring and Graph Squares of Regular Graphs"*,
> `arXiv:2610.09565` (https://arxiv.org/abs/2610.09565), licensed under CC BY 4.0
> (https://creativecommons.org/licenses/by/4.0/).

All results of `arXiv:2610.09565` are proved in `namespace Papers.arxiv_2610_09565` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or
`megatheorem` dependencies.

## Module overview

- `Papers.arxiv_2610_09565.DynamicColoring`: $r$-dynamic colorings (`IsDynamicColoring`,
  `DynamicColorable`, `dynamicChromaticNumber`), the interpolation hierarchy
  $\chi(G) = \chi_1^d(G) \le \dots \le \chi_{\Delta(G)}^d(G) = \chi(G^2)$ (`eq:absolute-bounds`),
  regular square equivalence $\chi_r^d(G) = \chi(G^2)$ (`eq:regular-square`, with
  `README.md#formalization-notes`
  repair of the $d$-regular vs $r$-regular typo), claw-free cubic $r = 2$ identity
  $\chi_2^d(G) = \chi(G)$, and general $r$-regular bounds
  $r + 1 \le \chi_r^d(G) = \chi(G^2) \le r^2 + 1$ (`4 ≤ χ_3^d(G) ≤ 10` for cubic graphs).
- `Papers.arxiv_2610_09565.IncidenceChoosability`: multigraph incidence list coloring and a
  complete constructive proof under standard Lean axioms of Kang and Park's theorem (Theorem 4,
  `thm:kang-park`: every finite-edge loopless subcubic multigraph is incidence `6`-choosable).
- `Papers.arxiv_2610_09565.DiamondStructure` & `DiamondStructure.{Oum,Lifting,ClawFreeBound}`:
  rings and strings of diamonds, Observation 1 (`obs:ringX3leq5`), Proposition 2
  (`prop:chi3Gleqchi3F`), Proposition 3 (`prop:oum-extended`, extended Oum decomposition),
  Theorem 5 (`thm:clawfreeleq6`, sharp bound $\chi_3^d(G) \le 6$ for claw-free cubic graphs), and
  Corollary 6 (`cor:oum-bridgeless`, bridgeless specialization).
- `Papers.arxiv_2610_09565.ExceptionalGraphs`: the four exceptional Hamiltonian claw-free cubic
  graphs $C_3 \square K_2$, $X_{12}$, $X_{16}^1$, and $X_{16}^2$ ($\chi_3^d = 6$, pairwise
  non-isomorphic) and Lemma 7 (`lem:small-diamond-insertions`).
- `Papers.arxiv_2610_09565.HamiltonianCubic`: Theorem 8 (`thm:ham-clawfree`), proving that a
  finite Hamiltonian claw-free cubic graph satisfies $\chi_3^d(G) \le 5$ (equivalently
  $\chi(G^2) \le 5$) if and only if $G \notin \{C_3 \square K_2, X_{12}, X_{16}^1, X_{16}^2\}$.
- `Papers.arxiv_2610_09565.CirculantDynamic`: exact $r$-dynamic chromatic numbers of the
  $4$-regular circulant graphs $C_p(1, 3)$ for $r = 2$ (Theorem 9, `thm:circulant-r2`), $r = 3$
  (Theorem 10, `thm:circulant-r3`), and $r = 4$ / $\chi(C_p(1, 2, 3, 4, 6))$ (Theorem 11,
  `thm:circulant-r4`).
-/

public section

namespace Papers.arxiv_2610_09565

end Papers.arxiv_2610_09565
