/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiwei Guo, Nanxi Pan, Li Li, Yangyang
   Chen, "Signless Laplacian spectral conditions for rainbow matchings in a collection of
   bipartite graphs", arXiv:2608.26712, https://arxiv.org/abs/2608.26712. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Papers.arxiv_2608_26712.Defs
public import Papers.arxiv_2608_26712.GraphHrDegrees
import Papers.arxiv_2608_26712.GraphHrRowSums

/-!
# Equitable Partition of $H_r$ (`arXiv:2608.26712`)

This module combines the cell-row sums from `GraphHrRowSums` into `isEquitablePartition_graphHr`
(`Main.tex:299-309`) under standard Lean axioms.
-/

namespace Papers.arxiv_2608_26712

open SimpleGraph Matrix

public section

/-- The four-part partition `partitionHr` is an equitable partition of `Q(H_r)` with quotient
matrix `quotientMatrixHr k a b r`. -/
theorem isEquitablePartition_graphHr {k a b r : ℕ} (hka : k ≤ a) (hkb : k ≤ b)
    (hr2 : r ≤ k - 1) :
    Matrix.IsEquitablePartition (partitionHr k a b r) (quotientMatrixHr k a b r)
      ((graphHr k a b r).signlessLapMatrix ℝ) := by
  rw [Matrix.isEquitablePartition_iff]
  rintro (u | v) c
  · exact equitable_row_inl hkb u c
  · exact equitable_row_inr hka hr2 v c

end

end Papers.arxiv_2608_26712
