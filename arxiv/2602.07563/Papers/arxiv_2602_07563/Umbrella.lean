module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Wästlund, "Moment generating
   functions in combinatorial optimization: Bipartite matching", arXiv:2602.07563 (v1),
   https://arxiv.org/abs/2602.07563. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07563.Combinatorics
public import Papers.arxiv_2602_07563.GhostCombinatorics
public import Papers.arxiv_2602_07563.ExponentialModel
public import Papers.arxiv_2602_07563.ExponentialBounds
public import Papers.arxiv_2602_07563.RationalRecursion
public import Papers.arxiv_2602_07563.RationalCumulants
public import Papers.arxiv_2602_07563.ExampleThree
public import Papers.arxiv_2602_07563.VarianceLimit
public import Papers.arxiv_2602_07563.Marcinkiewicz
public import Papers.arxiv_2602_07563.JansonCLT
public import Papers.arxiv_2602_07563.ZeroFreeAsymptotics
public import Papers.arxiv_2602_07563.ProbabilisticProof
public import Papers.arxiv_2602_07563.ForwardIndependence
public import Papers.arxiv_2602_07563.IndependenceRecursion
public import Papers.arxiv_2602_07563.PolynomialDegrees
public import Papers.arxiv_2602_07563.ConjecturesAndScaling

/-!
# Moment Generating Functions in Combinatorial Optimization: Bipartite Matching

Top-level umbrella module re-exporting all 16 submodules of the Lean 4 formalization of Johan
Wästlund, *Moment generating functions in combinatorial optimization: Bipartite matching*
(`arXiv:2602.07563v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero megatheorem axioms.

See `Papers/arxiv_2602_07563/README.md` for module architecture and the full TeX-to-Lean
correspondence table, and `README.md#formalization-notes` for source discrepancy notes.
-/

public section

namespace Papers.arxiv_2602_07563

end Papers.arxiv_2602_07563
