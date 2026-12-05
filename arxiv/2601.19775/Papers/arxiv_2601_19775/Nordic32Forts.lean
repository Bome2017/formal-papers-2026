module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beth Bjorkman, Sean English, Johnathan
   Koch, "Cost-Benefit Analysis for PMU Placement in Power Grids", arXiv:2601.19775v1,
   https://arxiv.org/abs/2601.19775. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19775.Nordic32Forts1
public import Papers.arxiv_2601_19775.Nordic32Forts2
public import Papers.arxiv_2601_19775.Nordic32Forts3
public import Papers.arxiv_2601_19775.Nordic32Forts4
public import Papers.arxiv_2601_19775.Nordic32Forts5
public import Papers.arxiv_2601_19775.Nordic32Forts6
public import Papers.arxiv_2601_19775.Nordic32Forts7

/-!
# Combined Verified Fort Table for `nordic32Graph`

Assembles all `1,118` verified forts and fort closures into `nordic32FortMap` and
proves `nordic32FortMap_valid : fmValid nordic32FortMap = true`.
-/

public section

namespace Papers.arxiv_2601_19775

/-- Combined `FortMap` containing all `1,118` verified forts for `nordic32Graph`. -/
@[expose] def nordic32FortMap : FortMap :=
  (.node 480
    (.node 160 fmPart1 (.node 160 fmPart2 fmPart3))
    (.node 320 (.node 160 fmPart4 fmPart5) (.node 160 fmPart6 fmPart7)))

/-- Every entry in `nordic32FortMap` is a verified fort with valid fort closure and packed
base-`4096` closure bands. -/
theorem nordic32FortMap_valid : fmValid nordic32FortMap = true :=
  (fmValid_node
    (fmValid_node fmPart1_valid (fmValid_node fmPart2_valid fmPart3_valid))
    (fmValid_node
      (fmValid_node fmPart4_valid fmPart5_valid)
      (fmValid_node fmPart6_valid fmPart7_valid)))

end Papers.arxiv_2601_19775
