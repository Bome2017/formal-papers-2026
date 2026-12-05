module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Baker, "Zolotarev's Magical Proof
   of Quadratic Reciprocity", arXiv:2603.00278, https://arxiv.org/abs/2603.00278v1, DOI:
   https://doi.org/10.1090/noti3303. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00278.FirstSupplementalLaw
public import Papers.arxiv_2603_00278.SecondSupplementalLaw

/-!
# Supplemental Laws of Quadratic Reciprocity via Zigzag Deals (`arXiv:2603.00278v1`)

This module re-exports both halves of the "Director's Cut Bonus Footage" section (lines 366--477
of `Zolotarev_Short_Story_Director_s_Cut.tex`) in Matthew Baker's *Zolotarev's Magical Proof of
Quadratic Reciprocity* (`arXiv:2603.00278v1`), deriving both supplemental laws of quadratic
reciprocity for Zolotarev's permutation-sign homomorphism, the Jacobi symbol, and the Legendre
symbol purely from `2 × m` card deals:

1. **First supplemental law (`Papers.arxiv_2603_00278.FirstSupplementalLaw`)**: formalizes the
   zigzag deal `Papers.arxiv_2603_00278.zigzagDeal`, the permutations
   `Papers.arxiv_2603_00278.zigzagAlphaPerm` and `Papers.arxiv_2603_00278.zigzagBetaPerm` with
   `sign (zigzagAlphaPerm m) = (-1) ^ (m * (m + 1) / 2)`, the deck bijection
   `Papers.arxiv_2603_00278.finTwoMulHalfEquivNeZero`, and the non-circular evaluations
   `Papers.arxiv_2603_00278.zolotarevHom_two_eq_neg_one_pow`,
   `Papers.arxiv_2603_00278.jacobiSym_two_via_zolotarev`, and
   `Papers.arxiv_2603_00278.legendreSym_two_via_zolotarev` (lines 366--434).
2. **Second supplemental law and Erratum 3 (`Papers.arxiv_2603_00278.SecondSupplementalLaw`)**:
   formalizes the literal modified zigzag deal `Papers.arxiv_2603_00278.literalModifiedZigzagDeal`
   (line 442), the Erratum 3 disproofs at `n = 5` (`m = 2`)
   (`Papers.arxiv_2603_00278.permCongr_literalDeltaPerm_five_ne_mulLeftNeZeroPerm`,
   `Papers.arxiv_2603_00278.sign_literalDeltaPerm_two_ne_zolotarevHom_five`,
   `Papers.arxiv_2603_00278.literalModifiedZigzagDeal_two_ne_colRevRowSwapDeal`), the repaired
   column-reversal and column-entry-swap deal `Papers.arxiv_2603_00278.colRevRowSwapDeal` and
   permutation `Papers.arxiv_2603_00278.deltaPerm` with `sign (deltaPerm m) = (-1) ^ m`, the
   non-circular evaluations `Papers.arxiv_2603_00278.zolotarevHom_neg_one`,
   `Papers.arxiv_2603_00278.jacobiSym_neg_one_via_zolotarev`, and
   `Papers.arxiv_2603_00278.legendreSym_neg_one_via_zolotarev` (lines 437--477), and concrete
   benchmarks at `p = 5`, `p = 7`, and `n = 15`.
-/
