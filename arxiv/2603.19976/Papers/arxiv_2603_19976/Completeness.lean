module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshul Majumdar, "Constrained Nonnegative
   Gram Feasibility is $\exists\mathbb{R}$-Complete", arXiv:2603.19976,
   https://arxiv.org/abs/2603.19976v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19976.ETRAMIGramPolyTime
public import Papers.arxiv_2603_19976.ETRProgramPolyTime
public import Papers.arxiv_2603_19976.GramMembershipBridge

/-!
# $\exists\mathbb{R}$-Hardness and $\exists\mathbb{R}$-Completeness Theorems (`arXiv:2603.19976`)

Combines the membership proofs (`GramMembershipBridge`), normal-form compilation
(`NormalFormProofs`, `ETRCompilerPolyTime`), rank-2 reduction (`Reduction`, `ETRAMIGramPolyTime`),
and fixed-rank-$r \ge 2$ frame-anchor reduction (`Consequences`, `ETRAMIGramPolyTime`) to
establish all $\exists\mathbb{R}$-hardness and $\exists\mathbb{R}$-completeness results of
*Constrained Nonnegative Gram Feasibility is $\exists\mathbb{R}$-Complete* (`arXiv:2603.19976`).

## Main declarations

- `etrami_isERHard`, `etrami_isERComplete`
- `constrainedGramFeas2_isERHard`
- `constrainedGramFeas2_isERComplete`
- `constrainedGramFeasFixedR_isERHard`
- `constrainedGramFeasFixedR_isERComplete`
- `constrainedGramFeasAnyRank_isERComplete`
-/

@[expose] public section

namespace Papers.arxiv_2603_19976

open Computability

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

/-- $\exists\mathbb{R}$-hardness of $\textsc{ETR-AMI}$. -/
theorem etrami_isERHard : IsERHard encodeETRAMI etramiLanguage :=
  IsERHard.of_etr_reducible
    (polyTimeManyOneReducible_iff.mpr
      ⟨reduceETRToETRAMI, computableInPolyTime_reduceETRToETRAMI,
        fun E ↦ mem_etrLanguage_iff.trans
          ((reduceETRToETRAMI_isSatisfiable_iff E).symm.trans mem_etramiLanguage_iff.symm)⟩)

/-- $\exists\mathbb{R}$-completeness of $\textsc{ETR-AMI}$. -/
theorem etrami_isERComplete : IsERComplete encodeETRAMI etramiLanguage := by
  refine ⟨?_, etrami_isERHard⟩
  refine InER.of_manyOneReducible
    (polyTimeManyOneReducible_iff.mpr
      ⟨reduceETRAMIToGram2, computableInPolyTime_reduceETRAMIToGram2,
        fun I ↦ mem_etramiLanguage_iff.trans
          ((reduceETRAMIToGram2_isFeasible_iff I).symm.trans
            mem_constrainedGramFeasLanguage_iff.symm)⟩)
    (constrainedGramFeasLanguage_inER 2)

/-- Main hardness theorem: constrained rank-2 nonnegative Gram
feasibility is $\exists\mathbb{R}$-hard. -/
theorem constrainedGramFeas2_isERHard :
    IsERHard encodeConstrainedGram (constrainedGramFeasLanguage 2) :=
  etrami_isERHard.of_manyOneReducible
    (polyTimeManyOneReducible_iff.mpr
      ⟨reduceETRAMIToGram2, computableInPolyTime_reduceETRAMIToGram2,
        fun I ↦ mem_etramiLanguage_iff.trans
          ((reduceETRAMIToGram2_isFeasible_iff I).symm.trans
            mem_constrainedGramFeasLanguage_iff.symm)⟩)

/-- Main classification theorem (`\label{thm:classification-r2}` & `\label{thm:intro-main}`):
constrained rank-2 nonnegative Gram feasibility is $\exists\mathbb{R}$-complete. -/
theorem constrainedGramFeas2_isERComplete :
    IsERComplete encodeConstrainedGram (constrainedGramFeasLanguage 2) :=
  ⟨constrainedGramFeasLanguage_inER 2, constrainedGramFeas2_isERHard⟩

/-- Fixed-rank-$r \ge 2$ hardness theorem: for every fixed
integer $r \ge 2$, constrained rank-$r$ nonnegative Gram feasibility is
$\exists\mathbb{R}$-hard. -/
theorem constrainedGramFeasFixedR_isERHard (r : ℕ) (hr : 2 ≤ r) :
    IsERHard encodeConstrainedGram (constrainedGramFeasLanguage r) :=
  etrami_isERHard.of_manyOneReducible
    (polyTimeManyOneReducible_iff.mpr
      ⟨reduceETRAMIToGramFixedR r hr, computableInPolyTime_reduceETRAMIToGramFixedR r hr,
        fun I ↦ mem_etramiLanguage_iff.trans
          ((reduceETRAMIToGramFixedR_isFeasible_iff hr I).symm.trans
            mem_constrainedGramFeasLanguage_iff.symm)⟩)

/-- Fixed-rank-$r \ge 2$ classification theorem (`\label{thm:classification-fixed-r}` &
`\label{thm:classification-fixed}`): for every fixed integer $r \ge 2$, constrained rank-$r$
nonnegative Gram feasibility is $\exists\mathbb{R}$-complete. -/
theorem constrainedGramFeasFixedR_isERComplete (r : ℕ) (hr : 2 ≤ r) :
    IsERComplete encodeConstrainedGram (constrainedGramFeasLanguage r) :=
  ⟨constrainedGramFeasLanguage_inER r, constrainedGramFeasFixedR_isERHard r hr⟩

/-- General-rank classification theorem: constrained nonnegative Gram
feasibility with input rank parameter `r` is $\exists\mathbb{R}$-complete. -/
theorem constrainedGramFeasAnyRank_isERComplete :
    IsERComplete encodeRankedConstrainedGram constrainedGramFeasAnyRankLanguage := by
  refine ⟨constrainedGramFeasAnyRankLanguage_inER, ?_⟩
  refine constrainedGramFeas2_isERHard.of_manyOneReducible (polyTimeManyOneReducible_iff.mpr ?_)
  refine ⟨fun G ↦ ⟨2, G⟩, ?_,
    fun G ↦ mem_constrainedGramFeasLanguage_iff.trans
      (mem_constrainedGramFeasAnyRankLanguage_iff (P := ⟨2, G⟩)).symm⟩
  have hBits : ComputableInPolyTime BitsEnc BitsEnc (fun bs ↦ encodeUnaryNat 2 ++ bs) :=
    appendBits_computableInPolyTime (pconst (encodeUnaryNat 2))
      (computableInPolyTime_id BitsEnc)
  exact hBits.reencode fun _ ↦ rfl

end Papers.arxiv_2603_19976
