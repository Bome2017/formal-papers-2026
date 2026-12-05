module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Cheng, Amitabh Basu, "Theoretical
   Challenges in Learning for Branch-and-Cut", arXiv:2601.23249 (v1),
   https://arxiv.org/abs/2601.23249. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_23249.BlockValues

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exponential Tree-Size Instability Under Uniform Score Perturbations and Tie-Breaking

This module formalizes the exponential branch-and-bound tree-size instability results under
arbitrarily small uniform score perturbations and under tie-breaking among identical scores from
Section 4.1, Section 5.2.2, and Section 5.2.3 of Hongyu Cheng and Amitabh Basu, *Theoretical
Challenges in Learning for Branch-and-Cut* (`arXiv:2601.23249v1`), under standard Lean axioms:

- Objective-scaled $0$--$1$ packing MILP instances `imitationInstance ηSB n` ($\widetilde I_n$)
  with scaling factor $\alpha = \eta_{\mathrm{SB}} / (2(M + 27))$, on which every explored node and
  candidate branching variable attains constant finite strong branching score
  $\mathrm{Score}_{\mathrm{SB}}(N, j) = \eta_{\mathrm{SB}}^2$, strong branching achieves linear
  tree size $|\mathcal{T}_{\pi_{\mathrm{SB}}}(\widetilde I_n)| = 2n + 1$, and an
  $\varepsilon/2$-perturbed scoring rule `imitationScoreHat ηSB ε n` forces a full binary tree of
  depth $n$ with $|\mathcal{T}_{\hat\pi}(\widetilde I_n)| \ge 2^{n+1} - 1$.
- Capped strong branching scores `cappedSBScore ηSB κ` ($\min\{\mathrm{Score}_{\mathrm{SB}}(N, j),
  \kappa\}$ for $\kappa \in (0, 9]$) on $I_n$, under which both $b_i$ and $y_{i,1}$ tie as
  maximizers in every free block, smallest-index tie-breaking achieves tree size $2n + 1$, and
  $y_{i,1}$-preferring tie-breaking `y1PreferTieBreaker` generates at least $2^{n+1} - 1$ nodes.

## Main declarations

- `Papers.arxiv_2601_23249.bbTreeSize_ge_two_pow_of_selects_varY1_on_y1PrefixNode`: general
  exponential B&B tree-size lower bound $2^{n+1} - 1$ for any policy on `scaledPackingInstance n α`
  that selects `varY1 ⟨d, hlt⟩` along `y1PrefixNode` up to depth $n$.
- `Papers.arxiv_2601_23249.imitationScale`, `imitationInstance`, `imitationScoreHat`,
  `imitationPolicyHat`, `scoreSB_imitationInstance_eq_sq`, `bbTreeSize_policySB_imitationInstance`,
  `two_pow_succ_sub_one_le_bbTreeSize_imitationPolicyHat`, `imitationInstance_exp_gap`,
  `exp_gap_imitation`: arbitrarily small uniform score differences induce an exponential gap in
  best-bound B&B tree size under smallest-index tie-breaking.
- `Papers.arxiv_2601_23249.cappedSBScore`, `y1PreferTieBreaker`, `cappedPolicyMin`,
  `cappedPolicyY`, `bbTreeSize_cappedPolicyMin`, `two_pow_succ_sub_one_le_bbTreeSize_cappedPolicyY`,
  `tiebreak_instability_of_mem_Ioc`, `tiebreak_instability`: tie-breaking alone among identical
  maximizing scores induces a $2n + 1$ versus $2^{n+1} - 1$ tree-size separation.

## Source correspondence

- , : `imitationScale`,
  `imitationInstance`, `imitationScoreHat`, `imitationPolicyHat`,
  `scoreSB_imitationInstance_eq_sq`, `scoreSBReal_imitationInstance_eq_sq`,
  `bbTreeSize_policySB_imitationInstance`, `abs_imitationScoreHat_sub_scoreSBReal_le`,
  `two_pow_succ_sub_one_le_bbTreeSize_imitationPolicyHat`, `imitationInstance_exp_gap`,
  `exp_gap_imitation`.
- , : `cappedSBScore`,
  `coe_cappedSBScore`, `y1PreferTieBreaker`, `isValidTieBreaker_y1PreferTieBreaker`,
  `varB_and_varY1_mem_argmaxFinset_cappedSBScore_of_isFreeBlock`, `cappedPolicyMin`,
  `cappedPolicyY`, `bbTreeSize_cappedPolicyMin`,
  `two_pow_succ_sub_one_le_bbTreeSize_cappedPolicyY`, `tiebreak_instability_of_mem_Ioc`,
  `tiebreak_instability`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_23249

/-! ### 1. Full Binary Prefix Exploration Under $y_{i,1}$-Branching Policies -/

private lemma varY1_eq_of_roleOfVar_eq_two {n : ℕ} {j : Fin (5 * n)} (hRole : roleOfVar j = 2) :
    varY1 (blockOfVar j) = j := by
  rw [← blockVar_two, ← hRole, blockVar_blockOfVar_roleOfVar]

private lemma varY1_le_varY1_iff {n : ℕ} {i j : Fin n} : varY1 i ≤ varY1 j ↔ i ≤ j := by
  rw [← not_lt, varY1_lt_varY1_iff, not_lt]

/-- If `π` selects `varY1 ⟨d, hlt⟩` at every explored `y1PrefixNode hd σ` of depth `d < n` on
`scaledPackingInstance n α` (`1 ≤ n`, `0 < α`), then every `y1PrefixNode hd σ` (`d ≤ n`) belongs to
`bbTreeNodes π (scaledPackingInstance n α) ∅`. -/
theorem y1PrefixNode_mem_bbTreeNodes_of_selects_varY1 {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    {π : BranchingPolicy (5 * n)}
    (hSel : ∀ (d : ℕ) (hd : d ≤ n) (hlt : d < n) (σ : Fin d → Bool),
      y1PrefixNode hd σ ∈ bbTreeNodes π (scaledPackingInstance n α) ∅ →
        π (y1PrefixNode hd σ) = some (varY1 ⟨d, hlt⟩))
    {d : ℕ} (hd : d ≤ n) (σ : Fin d → Bool) :
    y1PrefixNode hd σ ∈ bbTreeNodes π (scaledPackingInstance n α) ∅ := by
  have hBdd : Bornology.IsBounded ((scaledPackingInstance n α).cutRegion ∅) :=
    (isBinaryMILP_scaledPackingInstance n α).isBounded_cutRegion ∅
  have hValid : ∀ cut ∈ (∅ : Finset (LinearCut (5 * n))),
      cut.IsValidFor (scaledPackingInstance n α) := by simp
  induction d with
  | zero =>
    rw [y1PrefixNode_zero]
    exact root_mem_bbTreeNodes π (scaledPackingInstance n α) ∅
  | succ d ih =>
    have hlt : d < n := Nat.lt_of_succ_le hd
    let σ₀ : Fin d → Bool := Fin.init σ
    have hMem₀ : y1PrefixNode hlt.le σ₀ ∈ bbTreeNodes π (scaledPackingInstance n α) ∅ :=
      ih hlt.le σ₀
    obtain ⟨_, hCh⟩ := mem_bbInternalNodes_and_children_of_gt_mipOptVal hBdd hValid hMem₀
      (nonempty_region_y1PrefixNode hlt.le σ₀ α)
      (not_hasIntegralLPOpt_y1PrefixNode hlt σ₀ hα)
      (mipOptVal_lt_lpVal_y1PrefixNode hn hlt.le σ₀ hα)
    obtain ⟨hc0, hc1⟩ := hCh (varY1 ⟨d, hlt⟩)
      (varY1_mem_candidateVars_y1PrefixNode hlt σ₀ hα)
      (hSel d hlt.le hlt σ₀ hMem₀)
    rw [splitBound_scaledPackingInstance] at hc0 hc1
    rw [← Fin.snoc_init_self σ]
    cases hdir : σ (Fin.last d)
    · rw [← y1PrefixNode_child0_eq (hd := hlt.le) hlt σ₀]
      exact hc0
    · rw [← y1PrefixNode_child1_eq (hd := hlt.le) hlt σ₀]
      exact hc1

/-- Under the hypotheses of `y1PrefixNode_mem_bbTreeNodes_of_selects_varY1`, every
`y1PrefixNode hd σ` of depth `d < n` is an internal (branched) node of the B&B tree. -/
theorem y1PrefixNode_mem_bbInternalNodes_of_selects_varY1 {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα : 0 < α) {π : BranchingPolicy (5 * n)}
    (hSel : ∀ (d : ℕ) (hd : d ≤ n) (hlt : d < n) (σ : Fin d → Bool),
      y1PrefixNode hd σ ∈ bbTreeNodes π (scaledPackingInstance n α) ∅ →
        π (y1PrefixNode hd σ) = some (varY1 ⟨d, hlt⟩))
    {d : ℕ} {hd : d ≤ n} (hlt : d < n) (σ : Fin d → Bool) :
    y1PrefixNode hd σ ∈ bbInternalNodes π (scaledPackingInstance n α) ∅ := by
  have hBdd : Bornology.IsBounded ((scaledPackingInstance n α).cutRegion ∅) :=
    (isBinaryMILP_scaledPackingInstance n α).isBounded_cutRegion ∅
  have hValid : ∀ cut ∈ (∅ : Finset (LinearCut (5 * n))),
      cut.IsValidFor (scaledPackingInstance n α) := by simp
  have hMem := y1PrefixNode_mem_bbTreeNodes_of_selects_varY1 hn hα hSel hd σ
  exact (mem_bbInternalNodes_and_children_of_gt_mipOptVal hBdd hValid hMem
    (nonempty_region_y1PrefixNode hd σ α)
    (not_hasIntegralLPOpt_y1PrefixNode hlt σ hα)
    (mipOptVal_lt_lpVal_y1PrefixNode hn hd σ hα)).1

/-- Under the hypotheses of `y1PrefixNode_mem_bbTreeNodes_of_selects_varY1`, every explored node
`N ∈ bbTreeNodes π (scaledPackingInstance n α) ∅` of depth `d ≤ n` is of the form
`y1PrefixNode hd σ` for some `σ : Fin d → Bool`. -/
theorem eq_y1PrefixNode_of_mem_bbTreeNodes_of_selects_varY1 {n : ℕ} {α : ℝ} (hα : 0 < α)
    {π : BranchingPolicy (5 * n)}
    (hSel : ∀ (d : ℕ) (hd : d ≤ n) (hlt : d < n) (σ : Fin d → Bool),
      y1PrefixNode hd σ ∈ bbTreeNodes π (scaledPackingInstance n α) ∅ →
        π (y1PrefixNode hd σ) = some (varY1 ⟨d, hlt⟩))
    {d : ℕ} (hd : d ≤ n) {N : BBNode (5 * n)}
    (hN : N ∈ bbTreeNodes π (scaledPackingInstance n α) ∅) (hDepth : N.depth = d) :
    ∃ σ : Fin d → Bool, N = y1PrefixNode hd σ := by
  have hBdd : Bornology.IsBounded ((scaledPackingInstance n α).cutRegion ∅) :=
    (isBinaryMILP_scaledPackingInstance n α).isBounded_cutRegion ∅
  have hValid : ∀ cut ∈ (∅ : Finset (LinearCut (5 * n))),
      cut.IsValidFor (scaledPackingInstance n α) := by simp
  induction d generalizing N with
  | zero =>
    rw [BBNode.depth_def, List.length_eq_zero_iff] at hDepth
    refine ⟨Fin.elim0, ?_⟩
    rw [y1PrefixNode_zero]
    exact BBNode.ext (hDepth.trans BBNode.root_history.symm)
  | succ d ih =>
    have hlt : d < n := Nat.lt_of_succ_le hd
    rcases mem_bbTreeNodes_cases hBdd hValid hN with rfl | ⟨P, hPint, hneP, hNotIntP, hChild⟩
    · simp at hDepth
    · have hPmem : P ∈ bbTreeNodes π (scaledPackingInstance n α) ∅ :=
        bbInternalNodes_subset_bbTreeNodes π hBdd hValid hPint
      have hPdepth : P.depth = d := by
        rcases hChild with rfl | rfl
        · rw [BBNode.depth_child0] at hDepth; omega
        · rw [BBNode.depth_child1] at hDepth; omega
      obtain ⟨σ₀, rfl⟩ := ih hlt.le hPmem hPdepth
      have hCandP := (y1PrefixNode hlt.le σ₀).nonempty_candidateVars hBdd hneP hNotIntP
      have hSelEq :
          selectBranchVar π (scaledPackingInstance n α) ∅ (y1PrefixNode hlt.le σ₀) hCandP =
            varY1 ⟨d, hlt⟩ :=
        selectBranchVar_eq_of_eq_some hCandP (hSel d hlt.le hlt σ₀ hPmem)
          (varY1_mem_candidateVars_y1PrefixNode hlt σ₀ hα)
      rcases hChild with hEq0 | hEq1
      · refine ⟨Fin.snoc σ₀ false, ?_⟩
        rw [hEq0, hSelEq, splitBound_scaledPackingInstance, y1PrefixNode_child0_eq hlt σ₀]
      · refine ⟨Fin.snoc σ₀ true, ?_⟩
        rw [hEq1, hSelEq, splitBound_scaledPackingInstance, y1PrefixNode_child1_eq hlt σ₀]

/-- General exponential B&B tree-size lower bound on `scaledPackingInstance n α`: if `1 ≤ n`,
`0 < α`, and `π` selects `varY1 ⟨d, hlt⟩` at every explored `y1PrefixNode hd σ` (`d < n`), then
`2 ^ (n + 1) - 1 ≤ bbTreeSize π (scaledPackingInstance n α) ∅`. -/
theorem bbTreeSize_ge_two_pow_of_selects_varY1_on_y1PrefixNode {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα : 0 < α) {π : BranchingPolicy (5 * n)}
    (hSel : ∀ (d : ℕ) (hd : d ≤ n) (hlt : d < n) (σ : Fin d → Bool),
      y1PrefixNode hd σ ∈ bbTreeNodes π (scaledPackingInstance n α) ∅ →
        π (y1PrefixNode hd σ) = some (varY1 ⟨d, hlt⟩)) :
    2 ^ (n + 1) - 1 ≤ bbTreeSize π (scaledPackingInstance n α) ∅ := by
  have hBdd : Bornology.IsBounded ((scaledPackingInstance n α).cutRegion ∅) :=
    (isBinaryMILP_scaledPackingInstance n α).isBounded_cutRegion ∅
  have hValid : ∀ cut ∈ (∅ : Finset (LinearCut (5 * n))),
      cut.IsValidFor (scaledPackingInstance n α) := by simp
  refine two_pow_succ_sub_one_le_bbTreeSize π hBdd hValid n fun N hN hlt ↦ ?_
  obtain ⟨σ, hEq⟩ :=
    eq_y1PrefixNode_of_mem_bbTreeNodes_of_selects_varY1 hα hSel hlt.le hN rfl
  rw [hEq]
  exact y1PrefixNode_mem_bbInternalNodes_of_selects_varY1 hn hα hSel hlt σ

/-! ### 2. Exponential Gap from Arbitrarily Small Uniform Score Perturbations -/

/-- Objective scaling factor $\alpha = \eta_{\mathrm{SB}} / (2 (M + 27))$ with $M = 7n + 8$ used to
define the scaled binary packing instance $\widetilde I_n$. -/
noncomputable def imitationScale (ηSB : ℝ) (n : ℕ) : ℝ :=
  ηSB / (2 * (packingParam n + 27))

lemma imitationScale_def (ηSB : ℝ) (n : ℕ) :
    imitationScale ηSB n = ηSB / (2 * (packingParam n + 27)) := rfl

theorem imitationScale_pos {ηSB : ℝ} (hη : 0 < ηSB) (n : ℕ) : 0 < imitationScale ηSB n := by
  rw [imitationScale_def]
  exact div_pos hη (by linarith [packingParam_add_twenty_seven_pos n])

theorem imitationScale_mul_packingParam_add_twenty_seven (ηSB : ℝ) (n : ℕ) :
    imitationScale ηSB n * (packingParam n + 27) = ηSB / 2 := by
  have hpos : packingParam n + 27 ≠ 0 := (packingParam_add_twenty_seven_pos n).ne'
  rw [imitationScale_def]
  field_simp

theorem imitationScale_mul_le {ηSB : ℝ} (hη : 0 < ηSB) (n : ℕ) :
    imitationScale ηSB n * (packingParam n + 27) ≤ ηSB := by
  rw [imitationScale_mul_packingParam_add_twenty_seven]
  linarith

/-- Objective-scaled $n$-block $0$--$1$ packing MILP instance $\widetilde I_n$ with $14n$ linear
constraints and $5n$ binary variables, obtained by scaling the objective of $I_n$ by
`imitationScale ηSB n`. This instance family depends only on $\eta_{\mathrm{SB}}$ and $n$, and is
independent of the score perturbation tolerance $\varepsilon$. -/
noncomputable def imitationInstance (ηSB : ℝ) (n : ℕ) : MILPInstance (14 * n) (5 * n) :=
  scaledPackingInstance n (imitationScale ηSB n)

lemma imitationInstance_def (ηSB : ℝ) (n : ℕ) :
    imitationInstance ηSB n = scaledPackingInstance n (imitationScale ηSB n) := rfl

theorem isBinaryMILP_imitationInstance (ηSB : ℝ) (n : ℕ) :
    (imitationInstance ηSB n).IsBinaryMILP :=
  isBinaryMILP_scaledPackingInstance n (imitationScale ηSB n)

theorem isZeroOneMILP_imitationInstance (ηSB : ℝ) (n : ℕ) :
    (imitationInstance ηSB n).IsZeroOneMILP :=
  isZeroOneMILP_scaledPackingInstance n (imitationScale ηSB n)

theorem isBinaryPackingInstance_imitationInstance {ηSB : ℝ} (hη : 0 < ηSB) (n : ℕ) :
    (imitationInstance ηSB n).IsBinaryPackingInstance :=
  isBinaryPackingInstance_scaledPackingInstance n (imitationScale_pos hη n).le

theorem mipOptVal_imitationInstance {ηSB : ℝ} (hη : 0 < ηSB) (n : ℕ) :
    (imitationInstance ηSB n).mipOptVal =
      imitationScale ηSB n * ((n : ℝ) * (packingParam n + 20)) :=
  mipOptVal_scaledPackingInstance n (imitationScale_pos hη n).le

/-- On `imitationInstance ηSB n` (`0 < ηSB`), every explored B&B node `N` under any branching policy
`π` and every candidate branching variable `j` at `N` has constant extended-real strong branching
score `((ηSB ^ 2 : ℝ) : EReal)`. -/
theorem scoreSB_imitationInstance_eq_sq {ηSB : ℝ} (hη : 0 < ηSB) {n : ℕ}
    (π : BranchingPolicy (5 * n)) {N : BBNode (5 * n)}
    (hN : N ∈ bbTreeNodes π (imitationInstance ηSB n) ∅) {j : Fin (5 * n)}
    (hj : j ∈ N.candidateVars (imitationInstance ηSB n) ∅) :
    scoreSB ηSB (imitationInstance ηSB n) ∅ N j = ((ηSB ^ 2 : ℝ) : EReal) :=
  scoreSB_eq_sq_of_mem_bbTreeNodes (imitationScale_pos hη n) hN hj (imitationScale_mul_le hη n)

/-- Real-valued strong branching score constancy `scoreSBReal = ηSB ^ 2` across all explored nodes
and candidate branching variables on `imitationInstance ηSB n` (`0 < ηSB`). -/
theorem scoreSBReal_imitationInstance_eq_sq {ηSB : ℝ} (hη : 0 < ηSB) {n : ℕ}
    (π : BranchingPolicy (5 * n)) {N : BBNode (5 * n)}
    (hN : N ∈ bbTreeNodes π (imitationInstance ηSB n) ∅) {j : Fin (5 * n)}
    (hj : j ∈ N.candidateVars (imitationInstance ηSB n) ∅) :
    scoreSBReal ηSB (imitationInstance ηSB n) ∅ N j = ηSB ^ 2 := by
  change (scoreSB ηSB (imitationInstance ηSB n) ∅ N j).toReal = ηSB ^ 2
  rw [scoreSB_imitationInstance_eq_sq hη π hN hj, EReal.toReal_coe]

/-- Non-totalization certificate: at every explored node `N` and candidate variable `j` on
`imitationInstance ηSB n` (`0 < ηSB`), `scoreSB` is finite and equals the coercion of
`scoreSBReal`. -/
theorem scoreSB_imitationInstance_eq_coe_scoreSBReal {ηSB : ℝ} (hη : 0 < ηSB) {n : ℕ}
    (π : BranchingPolicy (5 * n)) {N : BBNode (5 * n)}
    (hN : N ∈ bbTreeNodes π (imitationInstance ηSB n) ∅) {j : Fin (5 * n)}
    (hj : j ∈ N.candidateVars (imitationInstance ηSB n) ∅) :
    scoreSB ηSB (imitationInstance ηSB n) ∅ N j =
      ((scoreSBReal ηSB (imitationInstance ηSB n) ∅ N j : ℝ) : EReal) := by
  rw [scoreSB_imitationInstance_eq_sq hη π hN hj, scoreSBReal_imitationInstance_eq_sq hη π hN hj]

/-- On `imitationInstance ηSB n` (`0 < ηSB`), best-bound strong branching `policySB` generates a
tree of exact size `2 * n + 1`. -/
theorem bbTreeSize_policySB_imitationInstance {ηSB : ℝ} (hη : 0 < ηSB) (n : ℕ) :
    bbTreeSize (policySB ηSB (imitationInstance ηSB n) ∅) (imitationInstance ηSB n) ∅ =
      2 * n + 1 := by
  rw [imitationInstance_def]
  exact (bbTreeNodes_policySB_scaledPackingInstance n (imitationScale_pos hη n) hη).2

/-- Perturbed scoring function $\widehat{\mathrm{Score}}(N, j)$ on `imitationInstance ηSB n`, which
adds $\varepsilon / 2$ to `scoreSBReal` when $j$ indexes a candidate $y_{i,1}$ variable
(`roleOfVar j = 2`) at $N$ and equals `scoreSBReal` otherwise. -/
noncomputable def imitationScoreHat (ηSB ε : ℝ) (n : ℕ) (N : BBNode (5 * n))
    (j : Fin (5 * n)) : ℝ :=
  @ite _ (roleOfVar j = 2 ∧ j ∈ N.candidateVars (imitationInstance ηSB n) ∅)
    (Classical.propDecidable _)
    (scoreSBReal ηSB (imitationInstance ηSB n) ∅ N j + ε / 2)
    (scoreSBReal ηSB (imitationInstance ηSB n) ∅ N j)

lemma imitationScoreHat_def (ηSB ε : ℝ) (n : ℕ) (N : BBNode (5 * n)) (j : Fin (5 * n)) :
    imitationScoreHat ηSB ε n N j =
      @ite _ (roleOfVar j = 2 ∧ j ∈ N.candidateVars (imitationInstance ηSB n) ∅)
        (Classical.propDecidable _)
        (scoreSBReal ηSB (imitationInstance ηSB n) ∅ N j + ε / 2)
        (scoreSBReal ηSB (imitationInstance ηSB n) ∅ N j) := rfl

/-- Score-based branching policy $\hat\pi$ induced by `imitationScoreHat ηSB ε n` and
smallest-index tie-breaking on `imitationInstance ηSB n`. -/
noncomputable def imitationPolicyHat (ηSB ε : ℝ) (n : ℕ) : BranchingPolicy (5 * n) :=
  scoreBasedPolicy (imitationScoreHat ηSB ε n) minIndexTieBreaker (imitationInstance ηSB n) ∅

lemma imitationPolicyHat_def (ηSB ε : ℝ) (n : ℕ) :
    imitationPolicyHat ηSB ε n =
      scoreBasedPolicy (imitationScoreHat ηSB ε n) minIndexTieBreaker
        (imitationInstance ηSB n) ∅ := rfl

theorem isValidBranchingPolicy_imitationPolicyHat (ηSB ε : ℝ) (n : ℕ) :
    IsValidBranchingPolicy (imitationPolicyHat ηSB ε n) (imitationInstance ηSB n) ∅ :=
  isValidBranchingPolicy_scoreBasedPolicy _ isValidTieBreaker_minIndexTieBreaker _ ∅

/-- Sharp pointwise score deviation bound `|imitationScoreHat - scoreSBReal| ≤ ε / 2` across all
nodes `N` and variable indices `j` when `0 ≤ ε`. -/
theorem abs_imitationScoreHat_sub_scoreSBReal_le_half {ηSB ε : ℝ} (hε : 0 ≤ ε) (n : ℕ)
    (N : BBNode (5 * n)) (j : Fin (5 * n)) :
    |imitationScoreHat ηSB ε n N j - scoreSBReal ηSB (imitationInstance ηSB n) ∅ N j| ≤ ε / 2 := by
  rw [imitationScoreHat_def]
  split_ifs
  · have hsub : scoreSBReal ηSB (imitationInstance ηSB n) ∅ N j + ε / 2 -
        scoreSBReal ηSB (imitationInstance ηSB n) ∅ N j = ε / 2 := by ring
    rw [hsub, abs_of_nonneg (by linarith)]
  · rw [sub_self, abs_zero]
    linarith

/-- Uniform $\varepsilon$-closeness `|imitationScoreHat - scoreSBReal| ≤ ε` across all nodes `N` and
variable indices `j` when `0 < ε`. -/
theorem abs_imitationScoreHat_sub_scoreSBReal_le {ηSB ε : ℝ} (hε : 0 < ε) (n : ℕ)
    (N : BBNode (5 * n)) (j : Fin (5 * n)) :
    |imitationScoreHat ηSB ε n N j - scoreSBReal ηSB (imitationInstance ηSB n) ∅ N j| ≤ ε :=
  (abs_imitationScoreHat_sub_scoreSBReal_le_half hε.le n N j).trans (by linarith)

/-- At any explored `y1PrefixNode hd σ` of depth `d < n` (`0 < ηSB`, `0 < ε`),
`imitationPolicyHat ηSB ε n` selects `varY1 ⟨d, hlt⟩`. -/
theorem imitationPolicyHat_y1PrefixNode {n d : ℕ} {hd : d ≤ n} (hlt : d < n) (σ : Fin d → Bool)
    {ηSB ε : ℝ} (hη : 0 < ηSB) (hε : 0 < ε)
    (hMem : y1PrefixNode hd σ ∈
      bbTreeNodes (imitationPolicyHat ηSB ε n) (imitationInstance ηSB n) ∅) :
    imitationPolicyHat ηSB ε n (y1PrefixNode hd σ) = some (varY1 ⟨d, hlt⟩) := by
  have hα : 0 < imitationScale ηSB n := imitationScale_pos hη n
  set N := y1PrefixNode hd σ
  set I := imitationInstance ηSB n
  have hjStar : varY1 ⟨d, hlt⟩ ∈ N.candidateVars I ∅ :=
    varY1_mem_candidateVars_y1PrefixNode hlt σ hα
  have hCand : (N.candidateVars I ∅).Nonempty := ⟨varY1 ⟨d, hlt⟩, hjStar⟩
  have hStarVal : imitationScoreHat ηSB ε n N (varY1 ⟨d, hlt⟩) = ηSB ^ 2 + ε / 2 := by
    rw [imitationScoreHat_def, ite_eq_left ⟨roleOfVar_varY1 ⟨d, hlt⟩, hjStar⟩,
      scoreSBReal_imitationInstance_eq_sq hη (imitationPolicyHat ηSB ε n) hMem hjStar]
  have hCandLe : ∀ j ∈ N.candidateVars I ∅, imitationScoreHat ηSB ε n N j ≤ ηSB ^ 2 + ε / 2 := by
    intro j hj
    have hSB := scoreSBReal_imitationInstance_eq_sq hη (imitationPolicyHat ηSB ε n) hMem hj
    rw [imitationScoreHat_def, hSB]
    split_ifs <;> linarith
  have hStarArg : varY1 ⟨d, hlt⟩ ∈ argmaxFinset (N.candidateVars I ∅)
      (imitationScoreHat ηSB ε n N) :=
    mem_argmaxFinset_iff.mpr ⟨hjStar, fun j hj ↦ (hCandLe j hj).trans hStarVal.symm.le⟩
  rw [imitationPolicyHat_def, scoreBasedPolicy_eq_some_of_nonempty _ _ _ _ hCand]
  congr 1
  change (argmaxFinset (N.candidateVars I ∅) (imitationScoreHat ηSB ε n N)).min' _ =
    varY1 ⟨d, hlt⟩
  refine le_antisymm (Finset.min'_le _ _ hStarArg) ?_
  obtain ⟨hmCand, hmMax⟩ := mem_argmaxFinset_iff.mp
    (Finset.min'_mem (argmaxFinset (N.candidateVars I ∅) (imitationScoreHat ηSB ε n N))
      (nonempty_argmaxFinset hCand _))
  have hGe : ηSB ^ 2 + ε / 2 ≤ imitationScoreHat ηSB ε n N
      ((argmaxFinset (N.candidateVars I ∅) (imitationScoreHat ηSB ε n N)).min'
        (nonempty_argmaxFinset hCand _)) :=
    hStarVal ▸ hmMax (varY1 ⟨d, hlt⟩) hjStar
  set m := (argmaxFinset (N.candidateVars I ∅) (imitationScoreHat ηSB ε n N)).min'
    (nonempty_argmaxFinset hCand _)
  have hSBm := scoreSBReal_imitationInstance_eq_sq hη (imitationPolicyHat ηSB ε n) hMem hmCand
  have hRoleM : roleOfVar m = 2 := by
    by_contra hne2
    have hCond : ¬ (roleOfVar m = 2 ∧ m ∈ N.candidateVars I ∅) := fun h ↦ hne2 h.1
    rw [imitationScoreHat_def, ite_eq_right hCond, hSBm] at hGe
    linarith
  rw [← varY1_eq_of_roleOfVar_eq_two hRoleM, varY1_le_varY1_iff]
  exact (varY1_mem_candidateVars_y1PrefixNode_iff hd σ hα).mp
    ((varY1_eq_of_roleOfVar_eq_two hRoleM).symm ▸ hmCand)

/-- Every `y1PrefixNode hd σ` (`d ≤ n`) is explored by `imitationPolicyHat ηSB ε n` on
`imitationInstance ηSB n` whenever `1 ≤ n`, `0 < ηSB`, and `0 < ε`. -/
theorem y1PrefixNode_mem_bbTreeNodes_imitationPolicyHat {n d : ℕ} (hn : 1 ≤ n) (hd : d ≤ n)
    (σ : Fin d → Bool) {ηSB ε : ℝ} (hη : 0 < ηSB) (hε : 0 < ε) :
    y1PrefixNode hd σ ∈
      bbTreeNodes (imitationPolicyHat ηSB ε n) (imitationInstance ηSB n) ∅ :=
  y1PrefixNode_mem_bbTreeNodes_of_selects_varY1 hn (imitationScale_pos hη n)
    (fun _ hd' hlt' σ' hMem ↦ imitationPolicyHat_y1PrefixNode (hd := hd') hlt' σ' hη hε hMem)
    hd σ

/-- Every explored node of depth `d ≤ n` under `imitationPolicyHat ηSB ε n` on
`imitationInstance ηSB n` (`0 < ηSB`, `0 < ε`) equals `y1PrefixNode hd σ` for some
`σ : Fin d → Bool`. -/
theorem eq_y1PrefixNode_of_mem_bbTreeNodes_imitationPolicyHat {n d : ℕ} (hd : d ≤ n)
    {ηSB ε : ℝ} (hη : 0 < ηSB) (hε : 0 < ε) {N : BBNode (5 * n)}
    (hN : N ∈ bbTreeNodes (imitationPolicyHat ηSB ε n) (imitationInstance ηSB n) ∅)
    (hDepth : N.depth = d) :
    ∃ σ : Fin d → Bool, N = y1PrefixNode hd σ :=
  eq_y1PrefixNode_of_mem_bbTreeNodes_of_selects_varY1 (imitationScale_pos hη n)
    (fun _ hd' hlt' σ' hMem ↦ imitationPolicyHat_y1PrefixNode (hd := hd') hlt' σ' hη hε hMem)
    hd hN hDepth

/-- Exponential tree-size lower bound for `imitationPolicyHat ηSB ε n` on `imitationInstance ηSB n`:
whenever `1 ≤ n`, `0 < ηSB`, and `0 < ε`, the B&B tree contains at least `2 ^ (n + 1) - 1`
explored nodes. -/
theorem two_pow_succ_sub_one_le_bbTreeSize_imitationPolicyHat {n : ℕ} (hn : 1 ≤ n) {ηSB ε : ℝ}
    (hη : 0 < ηSB) (hε : 0 < ε) :
    2 ^ (n + 1) - 1 ≤
      bbTreeSize (imitationPolicyHat ηSB ε n) (imitationInstance ηSB n) ∅ :=
  bbTreeSize_ge_two_pow_of_selects_varY1_on_y1PrefixNode hn (imitationScale_pos hη n)
    fun _ hd hlt σ hMem ↦ imitationPolicyHat_y1PrefixNode (hd := hd) hlt σ hη hε hMem

/-- Concrete exponential tree-size separation on `imitationInstance ηSB n` for every `1 ≤ n`,
`0 < ηSB`, and `0 < ε`, giving exact strong-branching tree size `2 * n + 1` and exponential
perturbed-policy tree size `≥ 2 ^ (n + 1) - 1` on binary packing instances. -/
theorem imitationInstance_exp_gap {ηSB : ℝ} (hη : 0 < ηSB) {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε : 0 < ε) :
    let Ĩ := imitationInstance ηSB n
    let πHat := imitationPolicyHat ηSB ε n
    let πSB := policySB ηSB Ĩ ∅
    Ĩ.IsBinaryPackingInstance ∧
      IsValidBranchingPolicy πHat Ĩ ∅ ∧
      (∀ N ∈ bbTreeNodes πSB Ĩ ∅ ∪ bbTreeNodes πHat Ĩ ∅,
        ∀ j ∈ N.candidateVars Ĩ ∅,
          scoreSB ηSB Ĩ ∅ N j = ((scoreSBReal ηSB Ĩ ∅ N j : ℝ) : EReal) ∧
          |imitationScoreHat ηSB ε n N j - scoreSBReal ηSB Ĩ ∅ N j| ≤ ε) ∧
      bbTreeSize πSB Ĩ ∅ = 2 * n + 1 ∧
      2 ^ (n + 1) - 1 ≤ bbTreeSize πHat Ĩ ∅ := by
  refine ⟨isBinaryPackingInstance_imitationInstance hη n,
    isValidBranchingPolicy_imitationPolicyHat ηSB ε n, fun N hN j hj ↦ ?_,
    bbTreeSize_policySB_imitationInstance hη n,
    two_pow_succ_sub_one_le_bbTreeSize_imitationPolicyHat hn hη hε⟩
  refine ⟨?_, abs_imitationScoreHat_sub_scoreSBReal_le hε n N j⟩
  rcases Finset.mem_union.mp hN with hSB | hHat
  · exact scoreSB_imitationInstance_eq_coe_scoreSBReal hη _ hSB hj
  · exact scoreSB_imitationInstance_eq_coe_scoreSBReal hη _ hHat hj

/-- **Exponential Gap from Arbitrarily Small Score Differences.** For every strong branching floor
parameter `ηSB > 0`, there exists a family of $0$--$1$ MILP instances `Ĩ n` with `5 * n` binary
variables (`n : ℕ`) such that for every `n ≥ 3` and every `ε > 0`, there exists a scoring function
`scoreHat` whose smallest-index argmax policy `πHat` satisfies
`|scoreHat N j - scoreSBReal ηSB (Ĩ n) ∅ N j| ≤ ε` across all candidate variables `j` at all nodes
`N` explored by either `policySB` or `πHat` (with finite `scoreSB = scoreSBReal`), while
`bbTreeSize πSB (Ĩ n) ∅ ≤ 2 * n + 1` and `2 ^ (n + 1) - 1 ≤ bbTreeSize πHat (Ĩ n) ∅`. -/
theorem exp_gap_imitation {ηSB : ℝ} (hη : 0 < ηSB) :
    ∃ (Ĩ : (n : ℕ) → MILPInstance (14 * n) (5 * n)),
      (∀ n : ℕ, (Ĩ n).IsBinaryMILP) ∧
      ∀ {n : ℕ}, 3 ≤ n → ∀ {ε : ℝ}, 0 < ε →
        ∃ (scoreHat : BBNode (5 * n) → Fin (5 * n) → ℝ),
          let πHat := scoreBasedPolicy scoreHat minIndexTieBreaker (Ĩ n) ∅
          let πSB := policySB ηSB (Ĩ n) ∅
          IsValidBranchingPolicy πHat (Ĩ n) ∅ ∧
          (∀ N ∈ bbTreeNodes πSB (Ĩ n) ∅ ∪ bbTreeNodes πHat (Ĩ n) ∅,
            ∀ j ∈ N.candidateVars (Ĩ n) ∅,
              scoreSB ηSB (Ĩ n) ∅ N j = ((scoreSBReal ηSB (Ĩ n) ∅ N j : ℝ) : EReal) ∧
              |scoreHat N j - scoreSBReal ηSB (Ĩ n) ∅ N j| ≤ ε) ∧
          bbTreeSize πSB (Ĩ n) ∅ ≤ 2 * n + 1 ∧
          2 ^ (n + 1) - 1 ≤ bbTreeSize πHat (Ĩ n) ∅ := by
  refine ⟨imitationInstance ηSB, isBinaryMILP_imitationInstance ηSB, fun {n} hn {ε} hε ↦ ?_⟩
  obtain ⟨_, hValid, hClose, hSB, hHat⟩ :=
    imitationInstance_exp_gap hη (show 1 ≤ n by omega) hε
  exact ⟨imitationScoreHat ηSB ε n, hValid, hClose, hSB.le, hHat⟩

/-! ### 3. Exponential Gap from Tie-Breaking Under Identical Scores -/

/-- Capped strong branching scoring function
$\mathrm{Score}(N, j) = \min\{\mathrm{Score}_{\mathrm{SB}}(N, j), \kappa\}$ projected to `ℝ`. -/
noncomputable def cappedSBScore (ηSB κ : ℝ) {m v : ℕ} (I : MILPInstance m v)
    (𝒞 : Finset (LinearCut v)) (N : BBNode v) (j : Fin v) : ℝ :=
  (min (scoreSB ηSB I 𝒞 N j) (κ : EReal)).toReal

lemma cappedSBScore_def (ηSB κ : ℝ) {m v : ℕ} (I : MILPInstance m v)
    (𝒞 : Finset (LinearCut v)) (N : BBNode v) (j : Fin v) :
    cappedSBScore ηSB κ I 𝒞 N j = (min (scoreSB ηSB I 𝒞 N j) (κ : EReal)).toReal := rfl

/-- Whenever `0 ≤ ηSB`, strong branching scores are nonnegative in `EReal` (in particular never
`⊥`). -/
theorem zero_le_scoreSB_of_nonneg {m v : ℕ} {ηSB : ℝ} (hη : 0 ≤ ηSB) (I : MILPInstance m v)
    (𝒞 : Finset (LinearCut v)) (N : BBNode v) (j : Fin v) :
    (0 : EReal) ≤ scoreSB ηSB I 𝒞 N j := by
  rw [scoreSB_def]
  exact EReal.mul_nonneg ((EReal.coe_nonneg.mpr hη).trans (le_max_right _ _))
    ((EReal.coe_nonneg.mpr hη).trans (le_max_right _ _))

/-- Non-totalization identity for `cappedSBScore`: whenever `0 < ηSB` and `0 < κ`,
`min (scoreSB ηSB I 𝒞 N j) (κ : EReal)` is bounded between `0` and `κ` (hence neither `⊥` nor `⊤`),
so its `toReal` projection coerces back to `min (scoreSB ηSB I 𝒞 N j) (κ : EReal)` without loss. -/
theorem coe_cappedSBScore {m v : ℕ} {ηSB κ : ℝ} (hη : 0 < ηSB) (hκ : 0 < κ)
    (I : MILPInstance m v) (𝒞 : Finset (LinearCut v)) (N : BBNode v) (j : Fin v) :
    ((cappedSBScore ηSB κ I 𝒞 N j : ℝ) : EReal) = min (scoreSB ηSB I 𝒞 N j) (κ : EReal) := by
  have hNonneg : (0 : EReal) ≤ min (scoreSB ηSB I 𝒞 N j) (κ : EReal) :=
    le_min (zero_le_scoreSB_of_nonneg hη.le I 𝒞 N j) (EReal.coe_nonneg.mpr hκ.le)
  have hNeTop : min (scoreSB ηSB I 𝒞 N j) (κ : EReal) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top κ) (min_le_right _ _)
  have hNeBot : min (scoreSB ηSB I 𝒞 N j) (κ : EReal) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) hNonneg
  rw [cappedSBScore_def, EReal.coe_toReal hNeTop hNeBot]

theorem cappedSBScore_le {m v : ℕ} {ηSB κ : ℝ} (hη : 0 < ηSB) (hκ : 0 < κ)
    (I : MILPInstance m v) (𝒞 : Finset (LinearCut v)) (N : BBNode v) (j : Fin v) :
    cappedSBScore ηSB κ I 𝒞 N j ≤ κ := by
  rw [← EReal.coe_le_coe_iff, coe_cappedSBScore hη hκ]
  exact min_le_right _ _

theorem cappedSBScore_eq_of_le {m v : ℕ} {ηSB κ : ℝ} (hη : 0 < ηSB) (hκ : 0 < κ)
    {I : MILPInstance m v} {𝒞 : Finset (LinearCut v)} {N : BBNode v} {j : Fin v}
    (hle : (κ : EReal) ≤ scoreSB ηSB I 𝒞 N j) :
    cappedSBScore ηSB κ I 𝒞 N j = κ := by
  rw [← EReal.coe_eq_coe_iff, coe_cappedSBScore hη hκ, min_eq_right hle]

/-- Tie-breaking rule $\tau_y$ on $\mathrm{Fin}(5n)$ that selects the smallest-index variable of
role `2` ($y_{i,1}$) in `S` whenever such a variable exists, and falls back to the smallest-index
element of `S` otherwise. -/
def y1PreferTieBreaker {n : ℕ} : TieBreaker (Fin (5 * n)) :=
  fun S hS ↦
    if h : (S.filter fun j ↦ roleOfVar j = 2).Nonempty then
      (S.filter fun j ↦ roleOfVar j = 2).min' h
    else
      S.min' hS

lemma y1PreferTieBreaker_def {n : ℕ} (S : Finset (Fin (5 * n))) (hS : S.Nonempty) :
    y1PreferTieBreaker S hS =
      if h : (S.filter fun j ↦ roleOfVar j = 2).Nonempty then
        (S.filter fun j ↦ roleOfVar j = 2).min' h
      else
        S.min' hS := rfl

/-- `y1PreferTieBreaker` is a valid tie-breaking rule, always returning a member of `S`. -/
theorem isValidTieBreaker_y1PreferTieBreaker {n : ℕ} :
    IsValidTieBreaker (y1PreferTieBreaker (n := n)) := by
  intro S hS
  rw [y1PreferTieBreaker_def]
  split_ifs with h
  · exact Finset.filter_subset _ S (Finset.min'_mem _ h)
  · exact Finset.min'_mem S hS

/-- Whenever `jStar ∈ S` has `roleOfVar jStar = 2` and minimizes index among all `j ∈ S` with
`roleOfVar j = 2`, `y1PreferTieBreaker` selects `jStar`. -/
theorem y1PreferTieBreaker_eq_of_roleOfVar_two_min {n : ℕ} {S : Finset (Fin (5 * n))}
    (hS : S.Nonempty) {jStar : Fin (5 * n)} (hjS : jStar ∈ S) (hRole : roleOfVar jStar = 2)
    (hMin : ∀ j ∈ S, roleOfVar j = 2 → jStar ≤ j) :
    y1PreferTieBreaker S hS = jStar := by
  have hFiltMem : jStar ∈ S.filter fun j ↦ roleOfVar j = 2 :=
    Finset.mem_filter.mpr ⟨hjS, hRole⟩
  have hFiltNe : (S.filter fun j ↦ roleOfVar j = 2).Nonempty := ⟨jStar, hFiltMem⟩
  rw [y1PreferTieBreaker_def, dite_eq_left hFiltNe]
  refine le_antisymm (Finset.min'_le _ _ hFiltMem) ?_
  obtain ⟨hmS, hmRole⟩ := Finset.mem_filter.mp (Finset.min'_mem _ hFiltNe)
  exact hMin _ hmS hmRole

/-- In any free block `i` of a feasible node `N` on `packingInstance n` (`0 < ηSB`),
`scoreSB ηSB (packingInstance n) ∅ N (varY1 i) ≥ 9` and
`scoreSB ηSB (packingInstance n) ∅ N (varB i) > 9`. -/
theorem nine_le_scoreSB_varY1_and_lt_varB_of_isFreeBlock {n : ℕ} {ηSB : ℝ} (hη : 0 < ηSB)
    {N : BBNode (5 * n)} (hne : (N.region (packingInstance n) ∅).Nonempty) {i : Fin n}
    (hfree : IsFreeBlock N i) :
    ((9 : ℝ) : EReal) ≤ scoreSB ηSB (packingInstance n) ∅ N (varY1 i) ∧
      ((9 : ℝ) : EReal) < scoreSB ηSB (packingInstance n) ∅ N (varB i) := by
  have hM : 15 ≤ packingParam n := fifteen_le_packingParam (by have := i.isLt; omega)
  obtain ⟨hB, hY1, _, _, _, _, _⟩ := scoreSB_packingInstance_of_isFreeBlock hη hne hfree
  have h3 : (3 : ℝ) ≤ max 3 ηSB := le_max_left 3 ηSB
  have h7 : (7 : ℝ) ≤ max 7 ηSB := le_max_left 7 ηSB
  have h8 : (8 : ℝ) ≤ max (packingParam n - 7) ηSB :=
    (by linarith : (8 : ℝ) ≤ packingParam n - 7).trans (le_max_left _ ηSB)
  refine ⟨?_, ?_⟩
  · rw [hY1, EReal.coe_le_coe_iff]
    nlinarith
  · rw [hB, EReal.coe_lt_coe_iff]
    nlinarith

/-- Whenever `0 < ηSB`, `κ ∈ (0, 9]`, and block `i` is free at a feasible node `N` on
`packingInstance n`, both `varB i` and `varY1 i` achieve maximum `cappedSBScore = κ` and belong to
the maximizer set `argmaxFinset (N.candidateVars (packingInstance n) ∅)
(cappedSBScore ηSB κ (packingInstance n) ∅ N)`. -/
theorem varB_and_varY1_mem_argmaxFinset_cappedSBScore_of_isFreeBlock {n : ℕ} {ηSB κ : ℝ}
    (hη : 0 < ηSB) (hκ : κ ∈ Set.Ioc (0 : ℝ) 9) {N : BBNode (5 * n)}
    (hne : (N.region (packingInstance n) ∅).Nonempty) {i : Fin n} (hfree : IsFreeBlock N i) :
    cappedSBScore ηSB κ (packingInstance n) ∅ N (varB i) = κ ∧
      cappedSBScore ηSB κ (packingInstance n) ∅ N (varY1 i) = κ ∧
      varB i ∈ argmaxFinset (N.candidateVars (packingInstance n) ∅)
        (cappedSBScore ηSB κ (packingInstance n) ∅ N) ∧
      varY1 i ∈ argmaxFinset (N.candidateVars (packingInstance n) ∅)
        (cappedSBScore ηSB κ (packingInstance n) ∅ N) := by
  obtain ⟨hκ0, hκ9⟩ := hκ
  obtain ⟨hGeY1, hGtB⟩ := nine_le_scoreSB_varY1_and_lt_varB_of_isFreeBlock hη hne hfree
  have hκLe9 : (κ : EReal) ≤ ((9 : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr hκ9
  have hEqB : cappedSBScore ηSB κ (packingInstance n) ∅ N (varB i) = κ :=
    cappedSBScore_eq_of_le hη hκ0 (hκLe9.trans hGtB.le)
  have hEqY1 : cappedSBScore ηSB κ (packingInstance n) ∅ N (varY1 i) = κ :=
    cappedSBScore_eq_of_le hη hκ0 (hκLe9.trans hGeY1)
  have hneScaled : (N.region (scaledPackingInstance n 1) ∅).Nonempty := by
    rwa [← packingInstance_def]
  have hMemB : varB i ∈ N.candidateVars (packingInstance n) ∅ := by
    rw [packingInstance_def]
    exact varB_mem_candidateVars_of_isFreeBlock zero_lt_one hneScaled hfree
  have hMemY1 : varY1 i ∈ N.candidateVars (packingInstance n) ∅ := by
    rw [packingInstance_def]
    exact varY1_mem_candidateVars_of_isFreeBlock zero_lt_one hneScaled hfree
  refine ⟨hEqB, hEqY1, ?_, ?_⟩
  · exact mem_argmaxFinset_iff.mpr ⟨hMemB, fun j _ ↦
      (cappedSBScore_le hη hκ0 (packingInstance n) ∅ N j).trans hEqB.symm.le⟩
  · exact mem_argmaxFinset_iff.mpr ⟨hMemY1, fun j _ ↦
      (cappedSBScore_le hη hκ0 (packingInstance n) ∅ N j).trans hEqY1.symm.le⟩

/-- Score-based policy $\pi_{\min}$ on `packingInstance n` using `cappedSBScore ηSB κ` and
smallest-index tie-breaking. -/
noncomputable def cappedPolicyMin (ηSB κ : ℝ) (n : ℕ) : BranchingPolicy (5 * n) :=
  scoreBasedPolicy (cappedSBScore ηSB κ (packingInstance n) ∅) minIndexTieBreaker
    (packingInstance n) ∅

lemma cappedPolicyMin_def (ηSB κ : ℝ) (n : ℕ) :
    cappedPolicyMin ηSB κ n =
      scoreBasedPolicy (cappedSBScore ηSB κ (packingInstance n) ∅) minIndexTieBreaker
        (packingInstance n) ∅ := rfl

theorem isValidBranchingPolicy_cappedPolicyMin (ηSB κ : ℝ) (n : ℕ) :
    IsValidBranchingPolicy (cappedPolicyMin ηSB κ n) (packingInstance n) ∅ :=
  isValidBranchingPolicy_scoreBasedPolicy _ isValidTieBreaker_minIndexTieBreaker _ ∅

/-- Score-based policy $\pi_y$ on `packingInstance n` using the identical scoring function
`cappedSBScore ηSB κ` and $y_{i,1}$-preferring tie-breaking `y1PreferTieBreaker`. -/
noncomputable def cappedPolicyY (ηSB κ : ℝ) (n : ℕ) : BranchingPolicy (5 * n) :=
  scoreBasedPolicy (cappedSBScore ηSB κ (packingInstance n) ∅) y1PreferTieBreaker
    (packingInstance n) ∅

lemma cappedPolicyY_def (ηSB κ : ℝ) (n : ℕ) :
    cappedPolicyY ηSB κ n =
      scoreBasedPolicy (cappedSBScore ηSB κ (packingInstance n) ∅) y1PreferTieBreaker
        (packingInstance n) ∅ := rfl

theorem isValidBranchingPolicy_cappedPolicyY (ηSB κ : ℝ) (n : ℕ) :
    IsValidBranchingPolicy (cappedPolicyY ηSB κ n) (packingInstance n) ∅ :=
  isValidBranchingPolicy_scoreBasedPolicy _ isValidTieBreaker_y1PreferTieBreaker _ ∅

/-- Along `sbSpineNode n t.val` (`t : Fin n`), `cappedPolicyMin ηSB κ n` (`0 < ηSB`,
`κ ∈ (0, 9]`) selects `varB t`. -/
theorem cappedPolicyMin_sbSpineNode {n : ℕ} {ηSB κ : ℝ} (hη : 0 < ηSB)
    (hκ : κ ∈ Set.Ioc (0 : ℝ) 9) (t : Fin n) :
    cappedPolicyMin ηSB κ n (sbSpineNode n t.val) = some (varB t) := by
  have hne : ((sbSpineNode n t.val).region (packingInstance n) ∅).Nonempty := by
    rw [packingInstance_def]
    exact nonempty_region_sbSpineNode t.isLt.le 1
  have hfree : IsFreeBlock (sbSpineNode n t.val) t :=
    isFreeBlock_sbSpineNode_of_not_lt t.isLt.le (lt_irrefl t.val)
  have hArgB :=
    (varB_and_varY1_mem_argmaxFinset_cappedSBScore_of_isFreeBlock hη hκ hne hfree).2.2.1
  rw [cappedPolicyMin_def, packingInstance_def]
  rw [packingInstance_def] at hArgB
  exact scoreBasedPolicy_minIndex_sbSpineNode
    (cappedSBScore ηSB κ (scaledPackingInstance n 1) ∅) t.isLt zero_lt_one hArgB

/-- For every `n : ℕ`, `0 < ηSB`, and `κ ∈ (0, 9]`, `cappedPolicyMin ηSB κ n` generates a B&B tree
of exact size `2 * n + 1` on `packingInstance n`. -/
theorem bbTreeSize_cappedPolicyMin (n : ℕ) {ηSB κ : ℝ} (hη : 0 < ηSB)
    (hκ : κ ∈ Set.Ioc (0 : ℝ) 9) :
    bbTreeSize (cappedPolicyMin ηSB κ n) (packingInstance n) ∅ = 2 * n + 1 := by
  have hPol := fun t : Fin n ↦ cappedPolicyMin_sbSpineNode hη hκ t
  rw [packingInstance_def]
  exact (bbTreeNodes_eq_of_selects_varB_on_sbSpine n zero_lt_one hPol).2.2

/-- At every `y1PrefixNode hd σ` of depth `d < n` (`0 < ηSB`, `κ ∈ (0, 9]`),
`cappedPolicyY ηSB κ n` selects `varY1 ⟨d, hlt⟩`. -/
theorem cappedPolicyY_y1PrefixNode {n d : ℕ} {hd : d ≤ n} (hlt : d < n) (σ : Fin d → Bool)
    {ηSB κ : ℝ} (hη : 0 < ηSB) (hκ : κ ∈ Set.Ioc (0 : ℝ) 9) :
    cappedPolicyY ηSB κ n (y1PrefixNode hd σ) = some (varY1 ⟨d, hlt⟩) := by
  set N := y1PrefixNode hd σ
  have hne : (N.region (packingInstance n) ∅).Nonempty := by
    rw [packingInstance_def]
    exact nonempty_region_y1PrefixNode hd σ 1
  have hfree : IsFreeBlock N ⟨d, hlt⟩ :=
    isFreeBlock_y1PrefixNode_of_not_lt hd σ (lt_irrefl d)
  have hArgY1 :=
    (varB_and_varY1_mem_argmaxFinset_cappedSBScore_of_isFreeBlock hη hκ hne hfree).2.2.2
  have hCand : (N.candidateVars (packingInstance n) ∅).Nonempty :=
    ⟨varY1 ⟨d, hlt⟩, argmaxFinset_subset _ _ hArgY1⟩
  rw [cappedPolicyY_def, scoreBasedPolicy_eq_some_of_nonempty _ _ _ _ hCand]
  congr 1
  refine y1PreferTieBreaker_eq_of_roleOfVar_two_min (nonempty_argmaxFinset hCand _) hArgY1
    (roleOfVar_varY1 ⟨d, hlt⟩) fun j hjArg hRole ↦ ?_
  have hjCand : j ∈ N.candidateVars (scaledPackingInstance n 1) ∅ := by
    rw [← packingInstance_def]
    exact argmaxFinset_subset _ _ hjArg
  rw [← varY1_eq_of_roleOfVar_eq_two hRole, varY1_le_varY1_iff]
  exact (varY1_mem_candidateVars_y1PrefixNode_iff hd σ zero_lt_one).mp
    ((varY1_eq_of_roleOfVar_eq_two hRole).symm ▸ hjCand)

/-- Every `y1PrefixNode hd σ` (`d ≤ n`) is explored by `cappedPolicyY ηSB κ n` on
`packingInstance n` whenever `1 ≤ n`, `0 < ηSB`, and `κ ∈ (0, 9]`. -/
theorem y1PrefixNode_mem_bbTreeNodes_cappedPolicyY {n d : ℕ} (hn : 1 ≤ n) (hd : d ≤ n)
    (σ : Fin d → Bool) {ηSB κ : ℝ} (hη : 0 < ηSB) (hκ : κ ∈ Set.Ioc (0 : ℝ) 9) :
    y1PrefixNode hd σ ∈ bbTreeNodes (cappedPolicyY ηSB κ n) (packingInstance n) ∅ := by
  rw [packingInstance_def]
  exact y1PrefixNode_mem_bbTreeNodes_of_selects_varY1 hn zero_lt_one
    (fun _ hd' hlt' σ' _ ↦ cappedPolicyY_y1PrefixNode (hd := hd') hlt' σ' hη hκ) hd σ

/-- Every explored node of depth `d ≤ n` under `cappedPolicyY ηSB κ n` on `packingInstance n`
(`0 < ηSB`, `κ ∈ (0, 9]`) equals `y1PrefixNode hd σ` for some `σ : Fin d → Bool`. -/
theorem eq_y1PrefixNode_of_mem_bbTreeNodes_cappedPolicyY {n d : ℕ} (hd : d ≤ n)
    {ηSB κ : ℝ} (hη : 0 < ηSB) (hκ : κ ∈ Set.Ioc (0 : ℝ) 9) {N : BBNode (5 * n)}
    (hN : N ∈ bbTreeNodes (cappedPolicyY ηSB κ n) (packingInstance n) ∅)
    (hDepth : N.depth = d) :
    ∃ σ : Fin d → Bool, N = y1PrefixNode hd σ := by
  rw [packingInstance_def] at hN
  exact eq_y1PrefixNode_of_mem_bbTreeNodes_of_selects_varY1 zero_lt_one
    (fun _ hd' hlt' σ' _ ↦ cappedPolicyY_y1PrefixNode (hd := hd') hlt' σ' hη hκ) hd hN hDepth

/-- Exponential tree-size lower bound for `cappedPolicyY ηSB κ n` on `packingInstance n`:
whenever `1 ≤ n`, `0 < ηSB`, and `κ ∈ (0, 9]`, the B&B tree contains at least `2 ^ (n + 1) - 1`
explored nodes. -/
theorem two_pow_succ_sub_one_le_bbTreeSize_cappedPolicyY {n : ℕ} (hn : 1 ≤ n) {ηSB κ : ℝ}
    (hη : 0 < ηSB) (hκ : κ ∈ Set.Ioc (0 : ℝ) 9) :
    2 ^ (n + 1) - 1 ≤ bbTreeSize (cappedPolicyY ηSB κ n) (packingInstance n) ∅ := by
  rw [packingInstance_def]
  exact bbTreeSize_ge_two_pow_of_selects_varY1_on_y1PrefixNode hn zero_lt_one
    fun _ hd hlt σ _ ↦ cappedPolicyY_y1PrefixNode (hd := hd) hlt σ hη hκ

/-- Parametric tie-breaking instability theorem across the entire cap interval `κ ∈ (0, 9]` and all
`1 ≤ n`: on `packingInstance n`, the identical scoring function `cappedSBScore ηSB κ` yields exact
tree size `2 * n + 1` under `minIndexTieBreaker` and exponential tree size `≥ 2 ^ (n + 1) - 1`
under `y1PreferTieBreaker`. -/
theorem tiebreak_instability_of_mem_Ioc {ηSB κ : ℝ} (hη : 0 < ηSB)
    (hκ : κ ∈ Set.Ioc (0 : ℝ) 9) {n : ℕ} (hn : 1 ≤ n) :
    (packingInstance n).IsBinaryPackingInstance ∧
      IsValidTieBreaker (minIndexTieBreaker (n := 5 * n)) ∧
      IsValidTieBreaker (y1PreferTieBreaker (n := n)) ∧
      bbTreeSize
        (scoreBasedPolicy (cappedSBScore ηSB κ (packingInstance n) ∅) minIndexTieBreaker
          (packingInstance n) ∅)
        (packingInstance n) ∅ = 2 * n + 1 ∧
      2 ^ (n + 1) - 1 ≤ bbTreeSize
        (scoreBasedPolicy (cappedSBScore ηSB κ (packingInstance n) ∅) y1PreferTieBreaker
          (packingInstance n) ∅)
        (packingInstance n) ∅ :=
  ⟨isBinaryPackingInstance_packingInstance n, isValidTieBreaker_minIndexTieBreaker,
    isValidTieBreaker_y1PreferTieBreaker, bbTreeSize_cappedPolicyMin n hη hκ,
    two_pow_succ_sub_one_le_bbTreeSize_cappedPolicyY hn hη hκ⟩

/-- **Exponential Gap from Tie-Breaking Under Identical Scores.** There exist a family of $0$--$1$
MILP instances `I n` with `5 * n` binary variables, a scoring function `score n`, and two valid
tie-breaking rules `τ₁ n` and `τ₂ n` such that for every `n ≥ 3`, the two score-based policies
induced by `score n` with `τ₁ n` and `τ₂ n` satisfy
`bbTreeSize (scoreBasedPolicy (score n) (τ₁ n) (I n) ∅) (I n) ∅ = 2 * n + 1` and
`2 ^ (n + 1) - 1 ≤ bbTreeSize (scoreBasedPolicy (score n) (τ₂ n) (I n) ∅) (I n) ∅`. -/
theorem tiebreak_instability :
    ∃ (I : (n : ℕ) → MILPInstance (14 * n) (5 * n))
      (score : (n : ℕ) → BBNode (5 * n) → Fin (5 * n) → ℝ)
      (τ₁ τ₂ : (n : ℕ) → TieBreaker (Fin (5 * n))),
      (∀ n : ℕ, (I n).IsBinaryMILP) ∧
      (∀ n : ℕ, IsValidTieBreaker (τ₁ n) ∧ IsValidTieBreaker (τ₂ n)) ∧
      ∀ {n : ℕ}, 3 ≤ n →
        bbTreeSize (scoreBasedPolicy (score n) (τ₁ n) (I n) ∅) (I n) ∅ = 2 * n + 1 ∧
        2 ^ (n + 1) - 1 ≤ bbTreeSize (scoreBasedPolicy (score n) (τ₂ n) (I n) ∅) (I n) ∅ := by
  have h9 : (9 : ℝ) ∈ Set.Ioc (0 : ℝ) 9 := ⟨by norm_num, le_rfl⟩
  refine ⟨packingInstance, fun n ↦ cappedSBScore 1 9 (packingInstance n) ∅,
    fun n ↦ minIndexTieBreaker (n := 5 * n), fun n ↦ y1PreferTieBreaker (n := n),
    isBinaryMILP_packingInstance,
    fun _ ↦ ⟨isValidTieBreaker_minIndexTieBreaker, isValidTieBreaker_y1PreferTieBreaker⟩,
    fun {n} hn ↦ ?_⟩
  obtain ⟨_, _, _, hMin, hY⟩ :=
    tiebreak_instability_of_mem_Ioc zero_lt_one h9 (show 1 ≤ n by omega)
  exact ⟨hMin, hY⟩

end Papers.arxiv_2601_23249
