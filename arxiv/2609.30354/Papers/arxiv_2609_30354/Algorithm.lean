module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sogol Jahanbekam, "Spanning Trees with Many
   Leaves in Graphs of Minimum Degree at Least 7", arXiv:2609.30354 (v1),
   https://arxiv.org/abs/2609.30354. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30354.Extensions

import Mathlib.Tactic.Linarith

/-!
# Stage Execution `T_i`, Final Leaf Attachment, and Lemmas 3–5

This module formalizes the multi-stage tree construction `T_0, T_1, ..., T_{I_δ}` (applying
available extensions in any order, from any maximum-degree starting vertex `r`), the final
leaf-attachment step (for any valid leaf choice `π : Z_{I_δ} → Y_{I_δ}`), and Lemmas 3, 4, and 5
(`\label{lem:final}`, `\label{lem:struct}`, `\label{lem:ratio}`) of Sogol Jahanbekam,
*Spanning Trees with Many Leaves in Graphs of Minimum Degree at Least 7* (`arXiv:2609.30354v1`).

## Main declarations

- **Arbitrary-order stage execution (`StageStep`, `StageExec`, `ValidStageRun`)**:
  `Papers.«arxiv-2609.30354».HasStageStep`, `Papers.«arxiv-2609.30354».StageStep`,
  `Papers.«arxiv-2609.30354».StageExec`, `Papers.«arxiv-2609.30354».ValidStageRun`,
  `Papers.«arxiv-2609.30354».ValidStageRun.steps_le_card`,
  `Papers.«arxiv-2609.30354».ValidStageRun.totalSteps_le_card`.
- **Lemma 5 (`\label{lem:ratio}`) for any valid execution**:
  `Papers.«arxiv-2609.30354».kappa`,
  `Papers.«arxiv-2609.30354».ValidStageRun.lem_ratio_zero_nat`,
  `Papers.«arxiv-2609.30354».ValidStageRun.lem_ratio_zero`,
  `Papers.«arxiv-2609.30354».ValidStageRun.lem_ratio_step_nat`,
  `Papers.«arxiv-2609.30354».ValidStageRun.lem_ratio_step`.
- **Lemma 4 (`\label{lem:struct}`) for any valid execution**:
  `Papers.«arxiv-2609.30354».ValidStageRun.lem_struct`,
  `Papers.«arxiv-2609.30354».ValidStageRun.lem_struct_a`,
  `Papers.«arxiv-2609.30354».ValidStageRun.lem_struct_b_ext`,
  `Papers.«arxiv-2609.30354».ValidStageRun.lem_struct_b_leaves`.
- **Final attachment and Lemma 3 (`\label{lem:final}`) for any valid attachment map**:
  `Papers.«arxiv-2609.30354».IsValidAttachMap`,
  `Papers.«arxiv-2609.30354».finalSpanningTree`,
  `Papers.«arxiv-2609.30354».lem_final_of_validRun`.
- **Canonical deterministic schedule (`stageTree`, `algorithmOutput`)**:
  `Papers.«arxiv-2609.30354».canonicalStageRun`, `Papers.«arxiv-2609.30354».stageTree`,
  `Papers.«arxiv-2609.30354».algorithmOutput`, `Papers.«arxiv-2609.30354».lem_ratio_zero`,
  `Papers.«arxiv-2609.30354».lem_ratio_step`, `Papers.«arxiv-2609.30354».lem_struct_a`,
  `Papers.«arxiv-2609.30354».lem_struct_b_ext`, `Papers.«arxiv-2609.30354».lem_struct_b_leaves`,
  `Papers.«arxiv-2609.30354».lem_final`.

## Source correspondence

- `jahanbekam-delta7-general.tex`, Section 2 (`\label{sec:alg}`,
  lines 87–98): `HasStageStep`, `StageStep`, `StageExec`, `ValidStageRun`, `IsValidAttachMap`,
  `finalSpanningTree`, `stageTree`, `algorithmOutput`.
- `jahanbekam-delta7-general.tex`, Lemma 3 (`\label{lem:final}`,
  lines 99–105): `lem_final_leaves_eq_of_validRun`, `lem_final_card_leaves_eq_of_validRun`,
  `lem_final_of_validRun`, `lem_final`.
- `jahanbekam-delta7-general.tex`, Lemma 4 (`\label{lem:struct}`,
  lines 109–121): `ValidStageRun.lem_struct`, `ValidStageRun.lem_struct_a`,
  `ValidStageRun.lem_struct_b_ext`, `ValidStageRun.lem_struct_b_leaves`.
- `jahanbekam-delta7-general.tex`, Lemma 5 (`\label{lem:ratio}`,
  lines 123–142): `kappa`, `ValidStageRun.lem_ratio_zero`, `ValidStageRun.lem_ratio_step`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30354

open SimpleGraph

/-! ### 1. Arbitrary-Order Stage Execution (`StageStep`, `StageExec`, `ValidStageRun`) -/

section ArbitraryOrderExecution

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Availability of at least one extension in stage `i` (`(E1_i)`, `(E2_i)`, or `(E3)` when
`i = 0`). -/
def HasStageStep (δ i : ℕ) (T : G.Subgraph) : Prop :=
  (∃ l w, IsValidE1 δ i T l w) ∨ (∃ l, IsValidE2 δ i T l) ∨ (i = 0 ∧ ∃ l u w, IsValidE3 T l u w)

/-- One extension step in stage `i`: applying any available `(E1_i)`, `(E2_i)`, or (in stage `0`)
`(E3)` extension. -/
inductive StageStep (δ i : ℕ) : G.Subgraph → G.Subgraph → Prop
  | e1 {T : G.Subgraph} {l w : V} : IsValidE1 δ i T l w → StageStep δ i T (applyE1 T l w)
  | e2 {T : G.Subgraph} {l : V} : IsValidE2 δ i T l → StageStep δ i T (applyE2 T l)
  | e3 {T : G.Subgraph} {l u w : V} :
      i = 0 → IsValidE3 T l u w → StageStep δ i T (applyE3 T l u w)

/-- A `k`-step execution of stage `i`, applying available extensions in any order. -/
inductive StageExec (δ i : ℕ) : ℕ → G.Subgraph → G.Subgraph → Prop
  | refl (T : G.Subgraph) : StageExec δ i 0 T T
  | step {k : ℕ} {T T₁ T₂ : G.Subgraph} :
      StageStep δ i T T₁ → StageExec δ i k T₁ T₂ → StageExec δ i (k + 1) T T₂

theorem expandReachable_of_stageStep {r : V} {δ i : ℕ} {T T' : G.Subgraph}
    (hreach : ExpandReachable G r T) (hstep : StageStep δ i T T') :
    ExpandReachable G r T' := by
  classical
  cases hstep with
  | @e1 l w hE1 =>
    have hlV : l ∈ T.verts := (mem_treeLeaves_iff.mp hE1.1).1
    have hwV₁ : w ∈ (expandVertex T l).verts := by
      rw [← mem_vertFinset_iff, vertFinset_expandVertex hlV, Finset.mem_union]
      exact Or.inr hE1.2.1
    exact ExpandReachable.expand (ExpandReachable.expand hreach hlV) hwV₁
  | @e2 l hE2 =>
    have hlV : l ∈ T.verts := (mem_treeLeaves_iff.mp hE2.1).1
    exact ExpandReachable.expand hreach hlV
  | @e3 l u w _ hE3 =>
    rcases hE3 with ⟨hwZ, hnoT, hadj_wu, hadj_ul, hlV⟩
    have hu_notT : u ∉ T.verts := fun huT ↦ hnoT u huT hadj_wu
    have hu_nz_l : u ∈ nzNeighbors T l := mem_nzNeighbors_iff.mpr ⟨hadj_ul.symm, hu_notT⟩
    have hw_notT : w ∉ T.verts := mem_extVerts_iff.mp hwZ
    have hw_nz_u : w ∈ nzNeighbors T u := mem_nzNeighbors_iff.mpr ⟨hadj_wu.symm, hw_notT⟩
    have hw_not_nz_l : w ∉ nzNeighbors T l := fun h ↦
      hnoT l hlV (mem_nzNeighbors_iff.mp h).1.symm
    have huV₁ : u ∈ (expandVertex T l).verts := by
      rw [← mem_vertFinset_iff, vertFinset_expandVertex hlV, Finset.mem_union]
      exact Or.inr hu_nz_l
    have hwV₂ : w ∈ (expandVertex (expandVertex T l) u).verts := by
      rw [← mem_vertFinset_iff, vertFinset_expandVertex huV₁, Finset.mem_union,
        nzNeighbors_expandVertex hlV u, Finset.mem_sdiff]
      exact Or.inr ⟨hw_nz_u, hw_not_nz_l⟩
    exact ExpandReachable.expand
      (ExpandReachable.expand (ExpandReachable.expand hreach hlV) huV₁) hwV₂

theorem expandReachable_of_stageExec {r : V} {δ i k : ℕ} {T T' : G.Subgraph}
    (hreach : ExpandReachable G r T) (hexec : StageExec δ i k T T') :
    ExpandReachable G r T' := by
  induction hexec with
  | refl => exact hreach
  | step hstep _ ih => exact ih (expandReachable_of_stageStep hreach hstep)

theorem step_stageStep [DecidableRel G.Adj] {δ i : ℕ} (hδ : 3 ≤ δ) (hi : i ≤ iMax δ)
    (hmindeg : δ ≤ G.minDegree) {T T' : G.Subgraph} (hT : T.IsSubtree)
    (hcard : 2 ≤ (vertFinset T).card) (hinv : NoNonLeafExtNeighbor T)
    (hstep : StageStep δ i T T') :
    T'.IsSubtree ∧
      2 ≤ (vertFinset T').card ∧
      NoNonLeafExtNeighbor T' ∧
      T ≤ T' ∧
      zCount T' < zCount T ∧
      xCount T ≤ xCount T' ∧
      yCount T ≤ yCount T' ∧
      (i = 0 → (δ - 2) * (xCount T' - xCount T) ≤ 3 * (yCount T' - yCount T)) ∧
      (1 ≤ i → (aDelta δ - i - 1) * (xCount T' - xCount T) ≤ 2 * (yCount T' - yCount T)) := by
  have had_beta := aDelta_sub_sub_one_le_two_mul_beta hδ hi
  have had_zero := two_mul_sub_two_le_three_mul_aDelta_sub_one (by omega : 2 ≤ δ)
  cases hstep with
  | @e1 l w hE1 =>
    rcases step_applyE1 hδ hi hT hcard hinv hE1 with
      ⟨hT', hcard', hinv', hle', hz', hx_ge, hx_le, hy_le⟩
    have hdx : xCount (applyE1 T l w) - xCount T ≤ 2 := by omega
    have hdy : aDelta δ - i - 1 ≤ yCount (applyE1 T l w) - yCount T := by omega
    refine ⟨hT', hcard', hinv', hle', hz', hx_ge, by omega, fun hi0 ↦ ?_, fun _ ↦ ?_⟩
    · subst hi0
      simp only [Nat.sub_zero] at hdy
      nlinarith
    · nlinarith
  | @e2 l hE2 =>
    rcases step_applyE2 hT hcard hinv hE2 with
      ⟨hT', hcard', hinv', hle', hz', hx_eq, hy_le⟩
    have hdx : xCount (applyE2 T l) - xCount T = 1 := by omega
    have hdy : beta δ i ≤ yCount (applyE2 T l) - yCount T := by omega
    refine ⟨hT', hcard', hinv', hle', hz', by omega, by omega, fun hi0 ↦ ?_, fun _ ↦ ?_⟩
    · subst hi0
      have had0 := aDelta_sub_sub_one_le_two_mul_beta hδ (Nat.zero_le _)
      simp only [Nat.sub_zero] at had0
      nlinarith
    · nlinarith
  | @e3 l u w hi0 hE3 =>
    rcases step_applyE3 (by omega) hmindeg hT hcard hinv hE3 with
      ⟨hT', hcard', hinv', hle', hz', hx_ge, hx_le, hy_le⟩
    have hdx : xCount (applyE3 T l u w) - xCount T ≤ 3 := by omega
    have hdy : δ - 2 ≤ yCount (applyE3 T l u w) - yCount T := by omega
    refine ⟨hT', hcard', hinv', hle', hz', hx_ge, by omega, fun _ ↦ ?_, fun hi1 ↦ by omega⟩
    nlinarith

/-- Properties of any `k`-step execution of stage `i` (in any extension order), including the
extension-count bound `zCount T' + k ≤ zCount T` (so `k ≤ zCount T ≤ n`). -/
theorem stageExec_spec [DecidableRel G.Adj] {δ i k : ℕ} (hδ : 3 ≤ δ) (hi : i ≤ iMax δ)
    (hmindeg : δ ≤ G.minDegree) {T T' : G.Subgraph} (hT : T.IsSubtree)
    (hcard : 2 ≤ (vertFinset T).card) (hinv : NoNonLeafExtNeighbor T)
    (hexec : StageExec δ i k T T') :
    T'.IsSubtree ∧
      2 ≤ (vertFinset T').card ∧
      NoNonLeafExtNeighbor T' ∧
      T ≤ T' ∧
      zCount T' + k ≤ zCount T ∧
      xCount T ≤ xCount T' ∧
      yCount T ≤ yCount T' ∧
      (i = 0 → (δ - 2) * (xCount T' - xCount T) ≤ 3 * (yCount T' - yCount T)) ∧
      (1 ≤ i → (aDelta δ - i - 1) * (xCount T' - xCount T) ≤ 2 * (yCount T' - yCount T)) := by
  induction hexec with
  | refl T =>
    refine ⟨hT, hcard, hinv, le_rfl, by omega, le_rfl, le_rfl, ?_, ?_⟩ <;> simp
  | @step m T T₁ T₂ hstep _ ih =>
    obtain ⟨hT₁, hcard₁, hinv₁, hle₁, hz₁, hx₁, hy₁, h0₁, hi₁⟩ :=
      step_stageStep hδ hi hmindeg hT hcard hinv hstep
    obtain ⟨hT₂, hcard₂, hinv₂, hle₂, hz₂, hx₂, hy₂, h0₂, hi₂⟩ := ih hT₁ hcard₁ hinv₁
    have hdx_add :
        xCount T₂ - xCount T = (xCount T₁ - xCount T) + (xCount T₂ - xCount T₁) := by omega
    have hdy_add :
        yCount T₂ - yCount T = (yCount T₁ - yCount T) + (yCount T₂ - yCount T₁) := by omega
    refine ⟨hT₂, hcard₂, hinv₂, hle₁.trans hle₂, by omega, hx₁.trans hx₂, hy₁.trans hy₂,
      fun hi0 ↦ ?_, fun hi_pos ↦ ?_⟩
    · have h1 := h0₁ hi0
      have h2 := h0₂ hi0
      rw [hdx_add, hdy_add, Nat.mul_add, Nat.mul_add]
      omega
    · have h1 := hi₁ hi_pos
      have h2 := hi₂ hi_pos
      rw [hdx_add, hdy_add, Nat.mul_add, Nat.mul_add]
      omega

/-- A valid multi-stage execution `(T_0, T_1, ..., T_{I_δ})` of the algorithm of Section 2,
starting at any maximum-degree vertex `r` and applying available extensions in any order in each
stage `0 ≤ i ≤ I_δ` until no stage-`i` extension remains. -/
structure ValidStageRun (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℕ) where
  /-- Starting vertex `r` of maximum degree. -/
  root : V
  /-- `r` achieves the maximum degree of `G`. -/
  root_maxDegree : G.degree root = G.maxDegree
  /-- Subtree `T_i` at the end of stage `i` (`0 ≤ i ≤ I_δ`). -/
  tree : ℕ → G.Subgraph
  /-- Number of extensions executed during stage `i`. -/
  steps : ℕ → ℕ
  /-- Stage `0` executes `steps 0` extensions from `initialStar G root` to `tree 0`. -/
  stage0_exec : StageExec δ 0 (steps 0) (initialStar G root) (tree 0)
  /-- No stage-`0` extension remains at the end of stage `0`. -/
  stage0_done : ¬HasStageStep δ 0 (tree 0)
  /-- Each stage `i + 1 ≤ I_δ` executes `steps (i + 1)` extensions from `tree i` to
  `tree (i + 1)`. -/
  stageSucc_exec : ∀ i < iMax δ, StageExec δ (i + 1) (steps (i + 1)) (tree i) (tree (i + 1))
  /-- No stage-`(i + 1)` extension remains at the end of stage `i + 1`. -/
  stageSucc_done : ∀ i < iMax δ, ¬HasStageStep δ (i + 1) (tree (i + 1))

/-- The ratio parameter `κ_i = 2 / (a_δ - i - 1)` for `1 ≤ i ≤ I_δ` from Lemma 5
(`\label{lem:ratio}`). -/
def kappa (δ i : ℕ) : ℚ :=
  2 / ((aDelta δ : ℚ) - i - 1)

theorem kappa_def (δ i : ℕ) : kappa δ i = 2 / ((aDelta δ : ℚ) - i - 1) := rfl

namespace ValidStageRun

variable [DecidableRel G.Adj]

theorem expandReachable {δ : ℕ} (run : ValidStageRun G δ) :
    ∀ {i : ℕ}, i ≤ iMax δ → ExpandReachable G run.root (run.tree i)
  | 0, _ => expandReachable_of_stageExec ExpandReachable.init run.stage0_exec
  | i + 1, hi =>
    expandReachable_of_stageExec
      (run.expandReachable (Nat.le_of_succ_le hi)) (run.stageSucc_exec i (by omega))

theorem isSubtree {δ i : ℕ} (run : ValidStageRun G δ) (hδ : 3 ≤ δ) (hi : i ≤ iMax δ)
    (hmindeg : δ ≤ G.minDegree) : (run.tree i).IsSubtree := by
  have hdeg : 1 ≤ G.degree run.root := by
    have := hmindeg.trans (G.minDegree_le_degree run.root)
    omega
  exact (obs_inv_at_every_moment hdeg (run.expandReachable hi)).1

theorem two_le_card_vertFinset {δ i : ℕ} (run : ValidStageRun G δ) (hδ : 3 ≤ δ) (hi : i ≤ iMax δ)
    (hmindeg : δ ≤ G.minDegree) : 2 ≤ (vertFinset (run.tree i)).card := by
  have hdeg : 1 ≤ G.degree run.root := by
    have := hmindeg.trans (G.minDegree_le_degree run.root)
    omega
  exact (obs_inv_at_every_moment hdeg (run.expandReachable hi)).2.1

/-- Observation 2 (`\label{obs:inv}`) holds for `T_i` at the end of every stage `0 ≤ i ≤ I_δ` in
any valid execution. -/
theorem noNonLeafExtNeighbor {δ i : ℕ} (run : ValidStageRun G δ) (hδ : 3 ≤ δ) (hi : i ≤ iMax δ)
    (hmindeg : δ ≤ G.minDegree) : NoNonLeafExtNeighbor (run.tree i) := by
  have hdeg : 1 ≤ G.degree run.root := by
    have := hmindeg.trans (G.minDegree_le_degree run.root)
    omega
  exact (obs_inv_at_every_moment hdeg (run.expandReachable hi)).2.2.1

theorem not_hasStageStep {δ i : ℕ} (run : ValidStageRun G δ) (hi : i ≤ iMax δ) :
    ¬HasStageStep δ i (run.tree i) := by
  cases i with
  | zero => exact run.stage0_done
  | succ i => exact run.stageSucc_done i (by omega)

theorem initialStar_le_zero {δ : ℕ} (run : ValidStageRun G δ) (hδ : 3 ≤ δ)
    (hmindeg : δ ≤ G.minDegree) : initialStar G run.root ≤ run.tree 0 := by
  have hdeg : δ ≤ G.degree run.root := hmindeg.trans (G.minDegree_le_degree run.root)
  have hcard : 2 ≤ (vertFinset (initialStar G run.root)).card := by
    rw [card_vertFinset_initialStar]; omega
  exact (stageExec_spec hδ (Nat.zero_le _) hmindeg (isSubtree_initialStar G run.root)
    hcard (noNonLeafExtNeighbor_initialStar G run.root) run.stage0_exec).2.2.2.1

theorem tree_le_succ {δ i : ℕ} (run : ValidStageRun G δ) (hδ : 3 ≤ δ) (hi : i + 1 ≤ iMax δ)
    (hmindeg : δ ≤ G.minDegree) : run.tree i ≤ run.tree (i + 1) := by
  have hi' : i ≤ iMax δ := Nat.le_of_succ_le hi
  exact (stageExec_spec hδ hi hmindeg (run.isSubtree hδ hi' hmindeg)
    (run.two_le_card_vertFinset hδ hi' hmindeg)
    (run.noNonLeafExtNeighbor hδ hi' hmindeg) (run.stageSucc_exec i (by omega))).2.2.2.1

theorem tree_zero_le {δ i : ℕ} (run : ValidStageRun G δ) (hδ : 3 ≤ δ) (hi : i ≤ iMax δ)
    (hmindeg : δ ≤ G.minDegree) : run.tree 0 ≤ run.tree i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    exact (ih (Nat.le_of_succ_le hi)).trans (run.tree_le_succ hδ hi hmindeg)

/-- Section 2 (line 95) and Remark 11 (line 246): each stage `0 ≤ i ≤ I_δ` executes at most
`n = |V(G)|` extensions. -/
theorem steps_le_card {δ i : ℕ} (run : ValidStageRun G δ) (hδ : 3 ≤ δ) (hi : i ≤ iMax δ)
    (hmindeg : δ ≤ G.minDegree) : run.steps i ≤ Fintype.card V := by
  have hz_le : ∀ T : G.Subgraph, zCount T ≤ Fintype.card V := fun T ↦ by
    have := xCount_add_yCount_add_zCount T; omega
  cases i with
  | zero =>
    have hdeg : δ ≤ G.degree run.root := hmindeg.trans (G.minDegree_le_degree run.root)
    have hcard : 2 ≤ (vertFinset (initialStar G run.root)).card := by
      rw [card_vertFinset_initialStar]; omega
    have hz := (stageExec_spec hδ (Nat.zero_le _) hmindeg (isSubtree_initialStar G run.root)
      hcard (noNonLeafExtNeighbor_initialStar G run.root) run.stage0_exec).2.2.2.2.1
    exact le_trans (by omega) (hz_le (initialStar G run.root))
  | succ i =>
    have hi' : i ≤ iMax δ := Nat.le_of_succ_le hi
    have hz := (stageExec_spec hδ hi hmindeg (run.isSubtree hδ hi' hmindeg)
      (run.two_le_card_vertFinset hδ hi' hmindeg)
      (run.noNonLeafExtNeighbor hδ hi' hmindeg) (run.stageSucc_exec i (by omega))).2.2.2.2.1
    exact le_trans (by omega) (hz_le (run.tree i))

/-- Total number of extensions across all stages `0, 1, ..., i` is at most
`zCount (initialStar G root) - zCount (tree i) ≤ |V(G)|`. -/
theorem sum_steps_add_zCount_le {δ : ℕ} (run : ValidStageRun G δ) (hδ : 3 ≤ δ)
    (hmindeg : δ ≤ G.minDegree) :
    ∀ {i : ℕ}, i ≤ iMax δ →
      (∑ j ∈ Finset.range (i + 1), run.steps j) + zCount (run.tree i) ≤
        zCount (initialStar G run.root)
  | 0, _ => by
    have hdeg : δ ≤ G.degree run.root := hmindeg.trans (G.minDegree_le_degree run.root)
    have hcard : 2 ≤ (vertFinset (initialStar G run.root)).card := by
      rw [card_vertFinset_initialStar]; omega
    have hz := (stageExec_spec hδ (Nat.zero_le _) hmindeg (isSubtree_initialStar G run.root)
      hcard (noNonLeafExtNeighbor_initialStar G run.root) run.stage0_exec).2.2.2.2.1
    simpa [Nat.add_comm] using hz
  | i + 1, hi => by
    have hi' : i ≤ iMax δ := Nat.le_of_succ_le hi
    have ih := run.sum_steps_add_zCount_le hδ hmindeg hi'
    have hz := (stageExec_spec hδ hi hmindeg (run.isSubtree hδ hi' hmindeg)
      (run.two_le_card_vertFinset hδ hi' hmindeg)
      (run.noNonLeafExtNeighbor hδ hi' hmindeg) (run.stageSucc_exec i (by omega))).2.2.2.2.1
    rw [Finset.sum_range_succ]
    omega

/-- Across all stages `0, ..., I_δ` combined, any valid run performs at most `|V(G)|` extensions. -/
theorem totalSteps_le_card {δ : ℕ} (run : ValidStageRun G δ) (hδ : 3 ≤ δ)
    (hmindeg : δ ≤ G.minDegree) :
    (∑ j ∈ Finset.range (iMax δ + 1), run.steps j) ≤ Fintype.card V := by
  have h1 := run.sum_steps_add_zCount_le hδ hmindeg le_rfl
  have h2 := xCount_add_yCount_add_zCount (initialStar G run.root)
  omega

/-- First inequality of Lemma 5 (`\label{lem:ratio}`) in clearing-denominator integer form:
`(δ - 2) x_0 ≤ 3 y_0` for any valid execution. -/
theorem lem_ratio_zero_nat {δ : ℕ} (run : ValidStageRun G δ) (hδ : 3 ≤ δ)
    (hmindeg : δ ≤ G.minDegree) :
    (δ - 2) * xCount (run.tree 0) ≤ 3 * yCount (run.tree 0) := by
  have hdeg_r : δ ≤ G.degree run.root := hmindeg.trans (G.minDegree_le_degree run.root)
  have hdeg2 : 2 ≤ G.degree run.root := by omega
  have hcard_init : 2 ≤ (vertFinset (initialStar G run.root)).card := by
    rw [card_vertFinset_initialStar]; omega
  obtain ⟨-, -, -, -, -, hx_le, hy_le, h0, -⟩ :=
    stageExec_spec hδ (Nat.zero_le _) hmindeg (isSubtree_initialStar G run.root)
      hcard_init (noNonLeafExtNeighbor_initialStar G run.root) run.stage0_exec
  have hstep := h0 rfl
  have hx_init : xCount (initialStar G run.root) = 1 := xCount_initialStar G hdeg2
  have hy_init : yCount (initialStar G run.root) = G.degree run.root :=
    yCount_initialStar G hdeg2
  have hdx : xCount (run.tree 0) = 1 + (xCount (run.tree 0) - xCount (initialStar G run.root)) := by
    omega
  have hdy : yCount (run.tree 0) =
      G.degree run.root + (yCount (run.tree 0) - yCount (initialStar G run.root)) := by omega
  have hinit_le : (δ - 2) * 1 ≤ 3 * G.degree run.root := by omega
  rw [hdx, hdy, Nat.mul_add, Nat.mul_add]
  omega

/-- First inequality of Lemma 5 (`\label{lem:ratio}`): `x_0 ≤ (3 / (δ - 2)) y_0` for any valid
execution. -/
theorem lem_ratio_zero {δ : ℕ} (run : ValidStageRun G δ) (hδ : 3 ≤ δ)
    (hmindeg : δ ≤ G.minDegree) :
    (xCount (run.tree 0) : ℚ) ≤ (3 / ((δ : ℚ) - 2)) * yCount (run.tree 0) := by
  have hnat := run.lem_ratio_zero_nat hδ hmindeg
  have hq : (((δ - 2) * xCount (run.tree 0) : ℕ) : ℚ) ≤
      ((3 * yCount (run.tree 0) : ℕ) : ℚ) := by exact_mod_cast hnat
  rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat] at hq
  have hpos : (0 : ℚ) < (δ : ℚ) - 2 := by
    have : (3 : ℚ) ≤ (δ : ℚ) := by exact_mod_cast hδ
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  linarith

/-- Monotonicity and clearing-denominator integer form of the second inequality of Lemma 5
(`\label{lem:ratio}`) for any valid execution:
`(a_δ - i - 1)(x_i - x_{i-1}) ≤ 2(y_i - y_{i-1})`. -/
theorem lem_ratio_step_nat {δ i : ℕ} (run : ValidStageRun G δ) (hδ : 3 ≤ δ) (hi1 : 1 ≤ i)
    (hi : i ≤ iMax δ) (hmindeg : δ ≤ G.minDegree) :
    xCount (run.tree (i - 1)) ≤ xCount (run.tree i) ∧
      yCount (run.tree (i - 1)) ≤ yCount (run.tree i) ∧
      (aDelta δ - i - 1) * (xCount (run.tree i) - xCount (run.tree (i - 1))) ≤
        2 * (yCount (run.tree i) - yCount (run.tree (i - 1))) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have hj : j ≤ iMax δ := Nat.le_of_succ_le hi
  obtain ⟨-, -, -, -, -, hx_le, hy_le, -, hstep⟩ :=
    stageExec_spec hδ hi hmindeg (run.isSubtree hδ hj hmindeg)
      (run.two_le_card_vertFinset hδ hj hmindeg)
      (run.noNonLeafExtNeighbor hδ hj hmindeg) (run.stageSucc_exec j (by omega))
  exact ⟨hx_le, hy_le, hstep hi1⟩

/-- Second inequality of Lemma 5 (`\label{lem:ratio}`):
`x_i - x_{i-1} ≤ κ_i (y_i - y_{i-1})` for `1 ≤ i ≤ I_δ` and any valid execution. -/
theorem lem_ratio_step {δ i : ℕ} (run : ValidStageRun G δ) (hδ : 3 ≤ δ) (hi1 : 1 ≤ i)
    (hi : i ≤ iMax δ) (hmindeg : δ ≤ G.minDegree) :
    (xCount (run.tree i) : ℚ) - xCount (run.tree (i - 1)) ≤
      kappa δ i * ((yCount (run.tree i) : ℚ) - yCount (run.tree (i - 1))) := by
  obtain ⟨hx_le, hy_le, hnat⟩ := run.lem_ratio_step_nat hδ hi1 hi hmindeg
  have had_pos : 1 ≤ aDelta δ - i - 1 := one_le_aDelta_sub_sub_one hδ hi
  have hq : (((aDelta δ - i - 1) * (xCount (run.tree i) - xCount (run.tree (i - 1))) : ℕ) : ℚ) ≤
      ((2 * (yCount (run.tree i) - yCount (run.tree (i - 1))) : ℕ) : ℚ) := by
    exact_mod_cast hnat
  have hi_le_ad : i + 1 ≤ aDelta δ := by omega
  rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one,
    Nat.cast_sub hx_le, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hy_le] at hq
  have hden_pos : (0 : ℚ) < (aDelta δ : ℚ) - i - 1 := by
    have : (1 : ℚ) ≤ ((aDelta δ - i - 1 : ℕ) : ℚ) := by exact_mod_cast had_pos
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one] at this
    linarith
  rw [kappa, div_mul_eq_mul_div, le_div_iff₀ hden_pos]
  linarith

/-- First sentence of Lemma 4 (`\label{lem:struct}`): for `0 ≤ i ≤ I_δ`, every neighbor in `T_i`
of a vertex `w ∈ Z_i` is a leaf of `T_i`. -/
theorem lem_struct_neighbor_in_treeLeaves {δ i : ℕ} (run : ValidStageRun G δ) (hδ : 3 ≤ δ)
    (hi : i ≤ iMax δ) (hmindeg : δ ≤ G.minDegree) {w v : V}
    (hw : w ∈ extVerts (run.tree i)) (hv : v ∈ (run.tree i).verts) (hadj : G.Adj w v) :
    v ∈ treeLeaves (run.tree i) :=
  obs_inv_neighbor_is_leaf (run.noNonLeafExtNeighbor hδ hi hmindeg) hw hv hadj

/-- Existence of a leaf neighbor in `Y_i` for every `w ∈ Z_i` (Lemma 4, `\label{lem:struct}`). -/
theorem lem_struct_exists_neighbor_in_treeLeaves {δ i : ℕ} (run : ValidStageRun G δ)
    (hconn : G.Connected) (hδ : 3 ≤ δ) (hi : i ≤ iMax δ) (hmindeg : δ ≤ G.minDegree) {w : V}
    (hw : w ∈ extVerts (run.tree i)) :
    ∃ l ∈ treeLeaves (run.tree i), G.Adj w l := by
  let T₀ := run.tree 0
  let Tᵢ := run.tree i
  have hno0 : ¬HasStageStep δ 0 T₀ := run.stage0_done
  have hle0i : T₀ ≤ Tᵢ := run.tree_zero_le hδ hi hmindeg
  have hr₀ : run.root ∈ T₀.verts :=
    (run.initialStar_le_zero hδ hmindeg).1 (mem_verts_initialStar_self G run.root)
  have hstep_walk : ∀ {a b : V} (p : G.Walk a b),
      (a ∈ T₀.verts ∨ ∃ v ∈ T₀.verts, G.Adj a v) →
      (b ∈ T₀.verts ∨ ∃ v ∈ T₀.verts, G.Adj b v) := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      intro hx
      apply ih
      by_cases hy : y ∈ T₀.verts
      · exact Or.inl hy
      · right
        rcases hx with hxT | ⟨l, hlT, hxl⟩
        · exact ⟨x, hxT, hxy.symm⟩
        · by_contra hno_y
          push Not at hno_y
          apply hno0
          right; right
          refine ⟨rfl, l, x, y, mem_extVerts_iff.mpr hy, hno_y, hxy.symm, hxl, hlT⟩
  obtain ⟨p⟩ := hconn run.root w
  have hw_not_i : w ∉ Tᵢ.verts := mem_extVerts_iff.mp hw
  have hw_not_0 : w ∉ T₀.verts := fun h ↦ hw_not_i (hle0i.1 h)
  rcases hstep_walk p (Or.inl hr₀) with hw0 | ⟨v, hv0, hadj⟩
  · exact (hw_not_0 hw0).elim
  · exact ⟨v, run.lem_struct_neighbor_in_treeLeaves hδ hi hmindeg hw (hle0i.1 hv0) hadj, hadj⟩

/-- Lemma 4(a) (`\label{lem:struct}`): for `0 ≤ i ≤ I_δ`, every vertex `l ∈ Y_i` has at most `β_i`
neighbors in `Z_i`. -/
theorem lem_struct_a {δ i : ℕ} (run : ValidStageRun G δ) (hi : i ≤ iMax δ) {l : V}
    (hl : l ∈ treeLeaves (run.tree i)) :
    (nzNeighbors (run.tree i) l).card ≤ beta δ i := by
  by_contra hgt
  exact run.not_hasStageStep hi (Or.inr (Or.inl ⟨l, hl, by omega⟩))

/-- First assertion of Lemma 4(b) (`\label{lem:struct}`): for `0 ≤ i ≤ I_δ`, every vertex `w ∈ Z_i`
has at most `a_δ - i - 1` neighbors in `Z_i`. -/
theorem lem_struct_b_ext {δ i : ℕ} (run : ValidStageRun G δ) (hconn : G.Connected) (hδ : 3 ≤ δ)
    (hi : i ≤ iMax δ) (hmindeg : δ ≤ G.minDegree) {w : V} (hw : w ∈ extVerts (run.tree i)) :
    (nzNeighbors (run.tree i) w).card ≤ aDelta δ - i - 1 := by
  obtain ⟨l, hlY, hadj⟩ := run.lem_struct_exists_neighbor_in_treeLeaves hconn hδ hi hmindeg hw
  have hw_nzl : w ∈ nzNeighbors (run.tree i) l :=
    mem_nzNeighbors_iff.mpr ⟨hadj.symm, mem_extVerts_iff.mp hw⟩
  have had_pos := one_le_aDelta_sub_sub_one hδ hi
  by_contra hgt
  exact run.not_hasStageStep hi (Or.inl ⟨l, w, hlY, hw_nzl, by omega⟩)

/-- Second assertion of Lemma 4(b) (`\label{lem:struct}`): for `0 ≤ i ≤ I_δ`, every vertex
`w ∈ Z_i` has at least `δ - a_δ + i + 1` neighbors in `Y_i`. -/
theorem lem_struct_b_leaves [DecidableEq V] {δ i : ℕ} (run : ValidStageRun G δ)
    (hconn : G.Connected) (hδ : 3 ≤ δ) (hi : i ≤ iMax δ) (hmindeg : δ ≤ G.minDegree) {w : V}
    (hw : w ∈ extVerts (run.tree i)) :
    δ - aDelta δ + i + 1 ≤ (G.neighborFinset w ∩ treeLeaves (run.tree i)).card := by
  have hpart : G.neighborFinset w =
      (G.neighborFinset w ∩ treeLeaves (run.tree i)) ∪ nzNeighbors (run.tree i) w := by
    ext v
    rw [Finset.mem_union, Finset.mem_inter, mem_neighborFinset, mem_nzNeighbors_iff]
    refine ⟨fun hadj ↦ ?_, fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ h.1)⟩
    by_cases hv : v ∈ (run.tree i).verts
    · exact Or.inl ⟨hadj, run.lem_struct_neighbor_in_treeLeaves hδ hi hmindeg hw hv hadj⟩
    · exact Or.inr ⟨hadj, hv⟩
  have hdisj : Disjoint (G.neighborFinset w ∩ treeLeaves (run.tree i))
      (nzNeighbors (run.tree i) w) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (mem_nzNeighbors_iff.mp hv2).2 (mem_treeLeaves_iff.mp (Finset.mem_inter.mp hv1).2).1
  have hcard : G.degree w =
      (G.neighborFinset w ∩ treeLeaves (run.tree i)).card +
        (nzNeighbors (run.tree i) w).card := by
    have h1 := congrArg Finset.card hpart
    rwa [card_neighborFinset_eq_degree, Finset.card_union_of_disjoint hdisj] at h1
  have hdeg_w : δ ≤ G.degree w := hmindeg.trans (G.minDegree_le_degree w)
  have hext := run.lem_struct_b_ext hconn hδ hi hmindeg hw
  have had_le := aDelta_le_sub_one hδ
  have had_pos := one_le_aDelta_sub_sub_one hδ hi
  omega

/-- Combined statement of Lemma 4 (`\label{lem:struct}`) for any valid execution and any
`0 ≤ i ≤ I_δ`. -/
theorem lem_struct [DecidableEq V] {δ i : ℕ} (run : ValidStageRun G δ) (hconn : G.Connected)
    (hδ : 3 ≤ δ) (hi : i ≤ iMax δ) (hmindeg : δ ≤ G.minDegree) :
    (∀ w ∈ extVerts (run.tree i), ∃ l ∈ treeLeaves (run.tree i), G.Adj w l) ∧
      (∀ w ∈ extVerts (run.tree i), ∀ v ∈ (run.tree i).verts, G.Adj w v →
        v ∈ treeLeaves (run.tree i)) ∧
      (∀ l ∈ treeLeaves (run.tree i), (nzNeighbors (run.tree i) l).card ≤ beta δ i) ∧
      (∀ w ∈ extVerts (run.tree i), (nzNeighbors (run.tree i) w).card ≤ aDelta δ - i - 1 ∧
        δ - aDelta δ + i + 1 ≤ (G.neighborFinset w ∩ treeLeaves (run.tree i)).card) :=
  ⟨fun _ hw ↦ run.lem_struct_exists_neighbor_in_treeLeaves hconn hδ hi hmindeg hw,
    fun _ hw _ hv hadj ↦ run.lem_struct_neighbor_in_treeLeaves hδ hi hmindeg hw hv hadj,
    fun _ hl ↦ run.lem_struct_a hi hl,
    fun _ hw ↦ ⟨run.lem_struct_b_ext hconn hδ hi hmindeg hw,
      run.lem_struct_b_leaves hconn hδ hi hmindeg hw⟩⟩

end ValidStageRun

/-! ### 2. Final Attachment Step and Lemma 3 (`lem:final`) for Any Valid Attachment Map -/

/-- A valid final attachment map `π : V → V` chooses, for every `q ∈ Z(T)`, a leaf neighbor
`π(q) ∈ Y(T)` adjacent to `q` in `G`. -/
def IsValidAttachMap (G : SimpleGraph V) (T : G.Subgraph) (π : V → V) : Prop :=
  ∀ q ∈ extVerts T, π q ∈ treeLeaves T ∧ G.Adj (π q) q

theorem valid_of_isValidAttachMap {T : G.Subgraph} {π : V → V} (hπ : IsValidAttachMap G T π) :
    ∀ q ∈ extVerts T, q ∉ T.verts ∧ π q ∈ T.verts ∧ G.Adj (π q) q := by
  intro q hq
  rcases hπ q hq with ⟨hl, hadj⟩
  exact ⟨mem_extVerts_iff.mp hq, (mem_treeLeaves_iff.mp hl).1, hadj⟩

theorem isSpanning_attachPendant_extVerts {T : G.Subgraph} {π : V → V}
    (hπ : IsValidAttachMap G T π) :
    (attachPendant T (extVerts T) π).IsSpanning := by
  classical
  intro v
  rw [← mem_vertFinset_iff, vertFinset_attachPendant (valid_of_isValidAttachMap hπ),
    extVerts_def, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  exact Finset.mem_univ v

/-- Output spanning tree obtained by attaching every `q ∈ Z(T)` to `π(q) ∈ Y(T)` along `π`. -/
noncomputable def finalSpanningTree {T : G.Subgraph} (hT : T.IsSubtree) {π : V → V}
    (hπ : IsValidAttachMap G T π) : G.SpanningTree where
  toSimpleGraph := (attachPendant T (extVerts T) π).spanningCoe
  le := (attachPendant T (extVerts T) π).spanningCoe_le
  isTree :=
    ((attachPendant T (extVerts T) π).spanningCoeEquivCoeOfSpanning
      (isSpanning_attachPendant_extVerts hπ)).isTree_iff.mpr
      (isSubtree_attachPendant hT (extVerts T) π).isTree

/-- Exact leaf-set identity from the proof of Lemma 3 (`\label{lem:final}`) for any valid final
attachment map `π`. -/
theorem lem_final_leaves_eq_of_attachMap [DecidableEq V] {T : G.Subgraph} (hT : T.IsSubtree)
    (hcard : 2 ≤ (vertFinset T).card) {π : V → V} (hπ : IsValidAttachMap G T π)
    [DecidableRel (finalSpanningTree hT hπ).toSimpleGraph.Adj] :
    (finalSpanningTree hT hπ).toSimpleGraph.leaves =
      (treeLeaves T \ (extVerts T).image π) ∪ extVerts T := by
  have hspan := isSpanning_attachPendant_extVerts hπ
  have hleaves_eq : (finalSpanningTree hT hπ).toSimpleGraph.leaves =
      treeLeaves (attachPendant T (extVerts T) π) := by
    ext v
    rw [mem_leaves_iff, mem_treeLeaves_iff]
    simp only [hspan v, true_and]
    have hdeg_eq : (finalSpanningTree hT hπ).toSimpleGraph.degree v =
        subDegree (attachPendant T (extVerts T) π) v := by
      rw [← card_neighborFinset_eq_degree, subDegree_def]
      congr 1; ext w
      rw [mem_neighborFinset, mem_subNeighborFinset_iff]
      rfl
    rw [hdeg_eq]
  rw [hleaves_eq, treeLeaves_attachPendant hT.connected hcard (valid_of_isValidAttachMap hπ)]

/-- Exact leaf count formula from the proof of Lemma 3 (`\label{lem:final}`):
`|leaves(T_out)| = y - |π(Z)| + z`. -/
theorem lem_final_card_leaves_eq_of_attachMap [DecidableEq V] {T : G.Subgraph} (hT : T.IsSubtree)
    (hcard : 2 ≤ (vertFinset T).card) {π : V → V} (hπ : IsValidAttachMap G T π)
    [DecidableRel (finalSpanningTree hT hπ).toSimpleGraph.Adj] :
    (finalSpanningTree hT hπ).toSimpleGraph.leaves.card =
      yCount T - ((extVerts T).image π).card + zCount T := by
  have himg_sub : (extVerts T).image π ⊆ treeLeaves T := by
    intro l hl
    rcases Finset.mem_image.mp hl with ⟨q, hq, rfl⟩
    exact (hπ q hq).1
  have hdisj : Disjoint (treeLeaves T \ (extVerts T).image π) (extVerts T) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (mem_extVerts_iff.mp hv2) (mem_treeLeaves_iff.mp (Finset.mem_sdiff.mp hv1).1).1
  rw [lem_final_leaves_eq_of_attachMap hT hcard hπ, Finset.card_union_of_disjoint hdisj,
    Finset.card_sdiff_of_subset himg_sub, yCount_def, zCount_def]

/-- Lemma 3 (`\label{lem:final}`) for any valid execution `run` and any valid leaf attachment map
`π : Z_{I_δ} → Y_{I_δ}`: the output spanning tree has at least `y_{I_δ}` leaves. -/
theorem lem_final_of_validRun [DecidableRel G.Adj] {δ : ℕ} (run : ValidStageRun G δ)
    (hδ : 3 ≤ δ) (hmindeg : δ ≤ G.minDegree) {π : V → V}
    (hπ : IsValidAttachMap G (run.tree (iMax δ)) π)
    [DecidableRel (finalSpanningTree (run.isSubtree hδ le_rfl hmindeg) hπ).toSimpleGraph.Adj] :
    yCount (run.tree (iMax δ)) ≤
      (finalSpanningTree (run.isSubtree hδ le_rfl hmindeg) hπ).toSimpleGraph.leaves.card := by
  classical
  have himg_sub : (extVerts (run.tree (iMax δ))).image π ⊆ treeLeaves (run.tree (iMax δ)) := by
    intro l hl
    rcases Finset.mem_image.mp hl with ⟨q, hq, rfl⟩
    exact (hπ q hq).1
  have himg_le_y :
      ((extVerts (run.tree (iMax δ))).image π).card ≤ yCount (run.tree (iMax δ)) :=
    Finset.card_le_card himg_sub
  have himg_le_z :
      ((extVerts (run.tree (iMax δ))).image π).card ≤ zCount (run.tree (iMax δ)) :=
    Finset.card_image_le
  rw [lem_final_card_leaves_eq_of_attachMap (run.isSubtree hδ le_rfl hmindeg)
    (run.two_le_card_vertFinset hδ le_rfl hmindeg) hπ]
  omega

end ArbitraryOrderExecution

/-! ### 3. Canonical Deterministic Schedule (`stageTree`, `algorithmOutput`) -/

section CanonicalSchedule

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Select and apply one available extension in stage `i`. -/
noncomputable def chooseStageStep (δ i : ℕ) (T : G.Subgraph) (h : HasStageStep δ i T) :
    G.Subgraph := by
  classical
  exact
    if h1 : ∃ l w, IsValidE1 δ i T l w then
      applyE1 T (Classical.choose h1) (Classical.choose (Classical.choose_spec h1))
    else if h2 : ∃ l, IsValidE2 δ i T l then
      applyE2 T (Classical.choose h2)
    else
      have h3 : ∃ l u w, IsValidE3 T l u w := by
        rcases h with h1' | h2' | ⟨_, h3'⟩
        · exact (h1 h1').elim
        · exact (h2 h2').elim
        · exact h3'
      let l := Classical.choose h3
      let u := Classical.choose (Classical.choose_spec h3)
      let w := Classical.choose (Classical.choose_spec (Classical.choose_spec h3))
      applyE3 T l u w

theorem stageStep_chooseStageStep (δ i : ℕ) (T : G.Subgraph) (h : HasStageStep δ i T) :
    StageStep δ i T (chooseStageStep δ i T h) := by
  classical
  dsimp only [chooseStageStep]
  split_ifs with h1 h2
  · exact StageStep.e1 (Classical.choose_spec (Classical.choose_spec h1))
  · exact StageStep.e2 (Classical.choose_spec h2)
  · have h3_pair : i = 0 ∧ ∃ l u w, IsValidE3 T l u w := by
      rcases h with h1' | h2' | h3'
      · exact (h1 h1').elim
      · exact (h2 h2').elim
      · exact h3'
    exact StageStep.e3 h3_pair.1
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h3_pair.2)))

/-- Fuel-bounded loop executing extensions of stage `i` while available, returning `(steps, T')`. -/
noncomputable def stageLoopWithSteps (δ i : ℕ) : ℕ → G.Subgraph → ℕ × G.Subgraph
  | 0, T => (0, T)
  | k + 1, T => by
    classical
    exact
      if h : HasStageStep δ i T then
        let res := stageLoopWithSteps δ i k (chooseStageStep δ i T h)
        (res.1 + 1, res.2)
      else
        (0, T)

/-- Fuel-bounded loop executing extensions of stage `i` while available. -/
noncomputable def stageLoop (δ i : ℕ) (k : ℕ) (T : G.Subgraph) : G.Subgraph :=
  (stageLoopWithSteps δ i k T).2

theorem stageLoopWithSteps_spec [DecidableRel G.Adj] {δ i : ℕ} (hδ : 3 ≤ δ) (hi : i ≤ iMax δ)
    (hmindeg : δ ≤ G.minDegree) :
    ∀ (k : ℕ) {T : G.Subgraph},
      zCount T ≤ k → T.IsSubtree → 2 ≤ (vertFinset T).card → NoNonLeafExtNeighbor T →
      StageExec δ i (stageLoopWithSteps δ i k T).1 T (stageLoopWithSteps δ i k T).2 ∧
        ¬HasStageStep δ i (stageLoopWithSteps δ i k T).2
  | 0, T, hk, hT, hcard, hinv => by
    have hz0 : zCount T = 0 := Nat.eq_zero_of_le_zero hk
    have hnostep : ¬HasStageStep δ i T := by
      intro hstep
      have hlt := (step_stageStep hδ hi hmindeg hT hcard hinv
        (stageStep_chooseStageStep δ i T hstep)).2.2.2.2.1
      omega
    exact ⟨StageExec.refl T, hnostep⟩
  | k + 1, T, hk, hT, hcard, hinv => by
    classical
    dsimp only [stageLoopWithSteps]
    split_ifs with hstep
    · have hst := stageStep_chooseStageStep δ i T hstep
      obtain ⟨hT₁, hcard₁, hinv₁, _, hz₁, -⟩ := step_stageStep hδ hi hmindeg hT hcard hinv hst
      obtain ⟨hexec, hno⟩ :=
        stageLoopWithSteps_spec hδ hi hmindeg k (by omega) hT₁ hcard₁ hinv₁
      exact ⟨StageExec.step hst hexec, hno⟩
    · exact ⟨StageExec.refl T, hstep⟩

/-- Execute stage `i` starting from subtree `T` (taking at most `zCount T ≤ n` extensions). -/
noncomputable def stageRun (δ i : ℕ) (T : G.Subgraph) : G.Subgraph :=
  stageLoop δ i (zCount T) T

/-- The subtree `T_i` at the end of stage `i` (`0 ≤ i ≤ I_δ`) for the canonical schedule starting
at `maxDegreeVertex G`. -/
noncomputable def stageTree [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℕ) :
    ℕ → G.Subgraph
  | 0 => stageRun δ 0 (initialStar G (maxDegreeVertex G))
  | i + 1 => stageRun δ (i + 1) (stageTree G δ i)

/-- Number of extensions executed in stage `i` by the canonical schedule. -/
noncomputable def stageSteps [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (δ : ℕ) : ℕ → ℕ
  | 0 => (stageLoopWithSteps δ 0 (zCount (initialStar G (maxDegreeVertex G)))
      (initialStar G (maxDegreeVertex G))).1
  | i + 1 => (stageLoopWithSteps δ (i + 1) (zCount (stageTree G δ i)) (stageTree G δ i)).1

theorem stageTree_invariants [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {δ : ℕ} (hδ : 3 ≤ δ) (hmindeg : δ ≤ G.minDegree) :
    ∀ {i : ℕ}, i ≤ iMax δ →
      (stageTree G δ i).IsSubtree ∧ 2 ≤ (vertFinset (stageTree G δ i)).card ∧
        NoNonLeafExtNeighbor (stageTree G δ i) ∧
        (i = 0 → StageExec δ 0 (stageSteps G δ 0) (initialStar G (maxDegreeVertex G))
          (stageTree G δ 0) ∧ ¬HasStageStep δ 0 (stageTree G δ 0)) ∧
        (∀ j, i = j + 1 → StageExec δ (j + 1) (stageSteps G δ (j + 1)) (stageTree G δ j)
          (stageTree G δ (j + 1)) ∧ ¬HasStageStep δ (j + 1) (stageTree G δ (j + 1)))
  | 0, _ => by
    let r := maxDegreeVertex G
    have hdeg_r : δ ≤ G.degree r := hmindeg.trans (minDegree_le_degree_maxDegreeVertex G)
    have hcard_init : 2 ≤ (vertFinset (initialStar G r)).card := by
      rw [card_vertFinset_initialStar]; omega
    obtain ⟨hexec, hno⟩ := stageLoopWithSteps_spec hδ (Nat.zero_le _) hmindeg
      (zCount (initialStar G r)) le_rfl (isSubtree_initialStar G r) hcard_init
      (noNonLeafExtNeighbor_initialStar G r)
    obtain ⟨hT, hcard, hinv, -⟩ := stageExec_spec hδ (Nat.zero_le _) hmindeg
      (isSubtree_initialStar G r) hcard_init (noNonLeafExtNeighbor_initialStar G r) hexec
    exact ⟨hT, hcard, hinv, fun _ ↦ ⟨hexec, hno⟩, fun _ h ↦ by omega⟩
  | i + 1, hi => by
    obtain ⟨hT_prev, hcard_prev, hinv_prev, -⟩ :=
      stageTree_invariants G hδ hmindeg (Nat.le_of_succ_le hi)
    obtain ⟨hexec, hno⟩ := stageLoopWithSteps_spec hδ hi hmindeg (zCount (stageTree G δ i))
      le_rfl hT_prev hcard_prev hinv_prev
    obtain ⟨hT, hcard, hinv, -⟩ :=
      stageExec_spec hδ hi hmindeg hT_prev hcard_prev hinv_prev hexec
    refine ⟨hT, hcard, hinv, fun h ↦ by omega, fun j hj ↦ ?_⟩
    have hjeq : i = j := Nat.succ.inj hj
    subst hjeq
    exact ⟨hexec, hno⟩

/-- The canonical deterministic schedule packaged as a `ValidStageRun`. -/
noncomputable def canonicalStageRun [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {δ : ℕ} (hδ : 3 ≤ δ) (hmindeg : δ ≤ G.minDegree) : ValidStageRun G δ where
  root := maxDegreeVertex G
  root_maxDegree := degree_maxDegreeVertex G
  tree := stageTree G δ
  steps := stageSteps G δ
  stage0_exec := ((stageTree_invariants G hδ hmindeg (Nat.zero_le _)).2.2.2.1 rfl).1
  stage0_done := ((stageTree_invariants G hδ hmindeg (Nat.zero_le _)).2.2.2.1 rfl).2
  stageSucc_exec i hi := ((stageTree_invariants G hδ hmindeg hi).2.2.2.2 i rfl).1
  stageSucc_done i hi := ((stageTree_invariants G hδ hmindeg hi).2.2.2.2 i rfl).2

@[simp]
theorem canonicalStageRun_tree [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {δ : ℕ} (hδ : 3 ≤ δ) (hmindeg : δ ≤ G.minDegree) (i : ℕ) :
    (canonicalStageRun G hδ hmindeg).tree i = stageTree G δ i := by
  rfl

theorem isSubtree_stageTree [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {δ i : ℕ} (hδ : 3 ≤ δ) (hi : i ≤ iMax δ) (hmindeg : δ ≤ G.minDegree) :
    (stageTree G δ i).IsSubtree :=
  (canonicalStageRun G hδ hmindeg).isSubtree hδ hi hmindeg

theorem noNonLeafExtNeighbor_stageTree [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {δ i : ℕ} (hδ : 3 ≤ δ) (hi : i ≤ iMax δ) (hmindeg : δ ≤ G.minDegree) :
    NoNonLeafExtNeighbor (stageTree G δ i) :=
  (canonicalStageRun G hδ hmindeg).noNonLeafExtNeighbor hδ hi hmindeg

theorem not_hasStageStep_stageTree [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {δ i : ℕ} (hδ : 3 ≤ δ) (hi : i ≤ iMax δ) (hmindeg : δ ≤ G.minDegree) :
    ¬HasStageStep δ i (stageTree G δ i) :=
  (canonicalStageRun G hδ hmindeg).not_hasStageStep hi

theorem lem_ratio_zero [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {δ : ℕ} (hδ : 3 ≤ δ) (hmindeg : δ ≤ G.minDegree) :
    (xCount (stageTree G δ 0) : ℚ) ≤ (3 / ((δ : ℚ) - 2)) * yCount (stageTree G δ 0) :=
  (canonicalStageRun G hδ hmindeg).lem_ratio_zero hδ hmindeg

theorem lem_ratio_step [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {δ i : ℕ} (hδ : 3 ≤ δ) (hi1 : 1 ≤ i) (hi : i ≤ iMax δ) (hmindeg : δ ≤ G.minDegree) :
    (xCount (stageTree G δ i) : ℚ) - xCount (stageTree G δ (i - 1)) ≤
      kappa δ i * ((yCount (stageTree G δ i) : ℚ) - yCount (stageTree G δ (i - 1))) :=
  (canonicalStageRun G hδ hmindeg).lem_ratio_step hδ hi1 hi hmindeg

theorem lem_struct_a [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {δ i : ℕ} (hδ : 3 ≤ δ) (hi : i ≤ iMax δ) (hmindeg : δ ≤ G.minDegree)
    {l : V} (hl : l ∈ treeLeaves (stageTree G δ i)) :
    (nzNeighbors (stageTree G δ i) l).card ≤ beta δ i :=
  (canonicalStageRun G hδ hmindeg).lem_struct_a hi hl

theorem lem_struct_b_ext [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {δ i : ℕ} (hδ : 3 ≤ δ) (hi : i ≤ iMax δ)
    (hmindeg : δ ≤ G.minDegree) {w : V} (hw : w ∈ extVerts (stageTree G δ i)) :
    (nzNeighbors (stageTree G δ i) w).card ≤ aDelta δ - i - 1 :=
  (canonicalStageRun G hδ hmindeg).lem_struct_b_ext hconn hδ hi hmindeg hw

theorem lem_struct_b_leaves [Nonempty V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {δ i : ℕ} (hδ : 3 ≤ δ) (hi : i ≤ iMax δ)
    (hmindeg : δ ≤ G.minDegree) {w : V} (hw : w ∈ extVerts (stageTree G δ i)) :
    δ - aDelta δ + i + 1 ≤ (G.neighborFinset w ∩ treeLeaves (stageTree G δ i)).card :=
  (canonicalStageRun G hδ hmindeg).lem_struct_b_leaves hconn hδ hi hmindeg hw

/-- The final attachment map `π : V → V` choosing, for each `q ∈ Z_{I_δ}`, a neighbor
`π(q) ∈ Y_{I_δ}` in `T_{I_δ}`. -/
noncomputable def attachMap [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℕ)
    (q : V) : V := by
  classical
  exact
    if h : ∃ l ∈ treeLeaves (stageTree G δ (iMax δ)), G.Adj q l then
      Classical.choose h
    else
      Classical.arbitrary V

theorem isValidAttachMap_attachMap [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {δ : ℕ} (hδ : 3 ≤ δ) (hmindeg : δ ≤ G.minDegree) :
    IsValidAttachMap G (stageTree G δ (iMax δ)) (attachMap G δ) := by
  classical
  intro q hq
  have hex : ∃ l ∈ treeLeaves (stageTree G δ (iMax δ)), G.Adj q l :=
    (canonicalStageRun G hδ hmindeg).lem_struct_exists_neighbor_in_treeLeaves
      hconn hδ le_rfl hmindeg hq
  simp only [attachMap, hex, ↓reduceDIte]
  rcases Classical.choose_spec hex with ⟨hl, hadj⟩
  exact ⟨hl, hadj.symm⟩

/-- The output spanning tree `T_out : G.SpanningTree` produced by the canonical schedule of
Section 2. -/
noncomputable def algorithmOutput [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (δ : ℕ) (hδ : 3 ≤ δ) (hmindeg : δ ≤ G.minDegree) :
    G.SpanningTree :=
  finalSpanningTree (isSubtree_stageTree G hδ le_rfl hmindeg)
    (isValidAttachMap_attachMap hconn hδ hmindeg)

/-- Lemma 3 (`\label{lem:final}`): the output spanning tree of the canonical schedule has at least
`y_{I_δ}` leaves. -/
theorem lem_final [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {δ : ℕ} (hδ : 3 ≤ δ) (hmindeg : δ ≤ G.minDegree)
    [hdec : DecidableRel (algorithmOutput G hconn δ hδ hmindeg).toSimpleGraph.Adj] :
    yCount (stageTree G δ (iMax δ)) ≤
      (algorithmOutput G hconn δ hδ hmindeg).toSimpleGraph.leaves.card :=
  @lem_final_of_validRun V _ G _ δ (canonicalStageRun G hδ hmindeg) hδ hmindeg
    (attachMap G δ) (isValidAttachMap_attachMap hconn hδ hmindeg) hdec

end CanonicalSchedule

end Papers.arxiv_2609_30354
