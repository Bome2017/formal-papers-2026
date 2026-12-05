module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Ghannam, Ambros Gleixner, Gioni
   Mexi, Edward Lam, "A Numerically-safe Branch-Price-and-Cut Algorithm for the
   Length-Constrained Cycle Partition Problem", arXiv:2607.15837 (v1),
   https://arxiv.org/abs/2607.15837v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_15837.BidirectionalLabeling

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Pricing Examples on the 5-Node Instance (Examples 2–4)

Formalizes the three worked pricing examples on the motivating 5-node LCCP instance from Section 2.1
of Ghannam, Gleixner, Mexi, and Lam, `arXiv:2607.15837v1`, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
- Example 2 (`\label{ex:labeling}`, lines 303–320): label extension, feasibility pruning, and cycle
  completion to `C₁ = (a, b, c, a)` with reduced cost `-0.3 < 0`.
- Example 3 (`\label{ex:dominance}`, lines 358–367): non-dominance of `(a → b → c)` vs `(a → c)`
  under `π = (0.5, 0.4, 0.4, 0.6, 0.6)`, and dominance once `π_b = 0`.
- Example 4 (`\label{ex:bidir}`, lines 401–419) and Figure 2 (`\label{fig:merge}`, lines 422–445):
  bidirectional label generation with `t < q / 2`, merging `ℓ₃` and `ℓ₂` into `C₁ = (a, b, c, a)`,
  and pricing optimality of `C₁` among all length-feasible cycles of `exGraph`.

## Main declarations

- `Papers.arxiv_2607_15837.exDual`, `exLabel0`, `exLabel1`, `exLabel2`, `exLabel3`,
  `exLabel2_extend_e_feasible`, `exLabel2_extend_e_c_infeasible`, `exLabel3_close_to_exCycle1`.
- `Papers.arxiv_2607_15837.exDomLabelA`, `exDomLabelB`, `exDom_neither_dominates`,
  `exDualZeroB`, `exDomLabelBZeroB_dominates`.
- `Papers.arxiv_2607_15837.exBidirLabel1`, `exBidirLabel2`, `exBidirLabel3`, `exBidirLabel4`,
  `exBidir_halfway_flags`, `exBidir_canMerge`, `exBidir_merge_eq_exCycle1`,
  `exBidir_exCycle1_isPricingOptimal`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2607.15837v1`):
- Example 2 (`\label{ex:labeling}`, lines 303–320): Section 1 below.
- Example 3 (`\label{ex:dominance}`, lines 358–367): Section 2 below.
- Example 4 (`\label{ex:bidir}`, lines 401–419) and Figure 2 (`\label{fig:merge}`, lines 422–445):
  Section 3 below.
-/

public section

namespace Papers.arxiv_2607_15837

private lemma exCycle_eq_exCycle1_of_nodes {C : ElementaryCycle exGraph}
    (hnodes : C.nodes = {.a, .b, .c}) : C = exCycle1 := by
  obtain ⟨c, rfl⟩ := C.exists_rep
  have hlen : c.verts.length = 3 := by
    rw [← ElementaryCycle.card_nodes_mk, hnodes]; decide
  obtain ⟨v₀, v₁, v₂, hv⟩ : ∃ v₀ v₁ v₂, c.verts = [v₀, v₁, v₂] := by
    cases hl : c.verts with
    | nil => simp [hl] at hlen
    | cons x₀ t => cases t with
      | nil => simp [hl] at hlen
      | cons x₁ t' => cases t' with
        | nil => simp [hl] at hlen
        | cons x₂ t'' => cases t'' with
          | nil => exact ⟨x₀, x₁, x₂, rfl⟩
          | cons _ _ => simp [hl] at hlen
  have hnd : [v₀, v₁, v₂].Nodup := hv ▸ c.nodup
  have hset : ({v₀, v₁, v₂} : Finset ExNode) = {.a, .b, .c} := by
    rw [ElementaryCycle.nodes_mk, hv] at hnodes
    simpa [List.toFinset_cons] using hnodes
  rw [exCycle1_def, ElementaryCycle.mk_eq_mk_iff, PreCycle.dihedralEquiv_iff]
  change c.verts ~r [.a, .b, .c] ∨ c.verts.reverse ~r [.a, .b, .c]
  rw [hv]
  have hperm : [v₀, v₁, v₂] = [.a, .b, .c] ∨ [v₀, v₁, v₂] = [.b, .c, .a] ∨
      [v₀, v₁, v₂] = [.c, .a, .b] ∨ [v₀, v₁, v₂] = [.c, .b, .a] ∨
      [v₀, v₁, v₂] = [.b, .a, .c] ∨ [v₀, v₁, v₂] = [.a, .c, .b] := by
    cases v₀ <;> cases v₁ <;> cases v₂ <;> revert hnd hset <;> decide
  rcases hperm with h | h | h | h | h | h
  · exact Or.inl (h ▸ ⟨0, rfl⟩)
  · exact Or.inl (h ▸ ⟨2, rfl⟩)
  · exact Or.inl (h ▸ ⟨1, rfl⟩)
  · exact Or.inr (h ▸ ⟨0, rfl⟩)
  · exact Or.inr (h ▸ ⟨1, rfl⟩)
  · exact Or.inr (h ▸ ⟨2, rfl⟩)

/-! ### 1. Example 2: Label Extension and Feasibility Pruning -/

/-- Dual weights `π = (0.5, 0.4, 0.4, 0.6, 0.6)` for `(a, b, c, d, e)` in Examples 2–4. -/
def exDual : ExNode → ℝ
  | .a => 0.5
  | .b => 0.4
  | .c => 0.4
  | .d => 0.6
  | .e => 0.6

lemma exDual_def (u : ExNode) :
    exDual u = match u with | .a => 0.5 | .b => 0.4 | .c => 0.4 | .d => 0.6 | .e => 0.6 := by
  cases u <;> rfl

/-- Initial label `ℓ₀ = (∅, a, 1.0, 0, 5)` starting at `a`. -/
def exLabel0 : PathLabel ExNode := initialLabel exCritTime .a

/-- Label `ℓ₁ = ({b}, b, 0.6, 1, 4)` obtained by extending `ℓ₀` to `b`. -/
def exLabel1 : PathLabel ExNode := extendLabel exTravelTime exCritTime exDual exLabel0 .b

/-- Label `ℓ₂ = ({b, d}, d, 0.0, 3, 4)` obtained by extending `ℓ₁` to `d`. -/
def exLabel2 : PathLabel ExNode := extendLabel exTravelTime exCritTime exDual exLabel1 .d

/-- Label `ℓ₃ = ({b, c}, c, 0.2, 2, 4)` obtained by extending `ℓ₁` to `c`. -/
def exLabel3 : PathLabel ExNode := extendLabel exTravelTime exCritTime exDual exLabel1 .c

lemma exLabel0_valid : ValidLabel exGraph exTravelTime exCritTime exDual .a exLabel0 :=
  validLabel_initialLabel exGraph

lemma exLabel1_valid : ValidLabel exGraph exTravelTime exCritTime exDual .a exLabel1 :=
  validLabel_extendLabel exLabel0_valid (by simp [exLabel0]) (by simp [exLabel0, exAdj_def])
    (by simp [exLabel0])

lemma exLabel2_valid : ValidLabel exGraph exTravelTime exCritTime exDual .a exLabel2 :=
  validLabel_extendLabel exLabel1_valid (by simp [exLabel1, exLabel0])
    (by simp [exLabel1, exAdj_def]) (by simp [exLabel1, exLabel0])

lemma exLabel3_valid : ValidLabel exGraph exTravelTime exCritTime exDual .a exLabel3 :=
  validLabel_extendLabel exLabel1_valid (by simp [exLabel1, exLabel0])
    (by simp [exLabel1, exAdj_def]) (by simp [exLabel1, exLabel0])

/-- Exact field values of `ℓ₀, ℓ₁, ℓ₂, ℓ₃` in Example 2 (`main.tex:305–318`). -/
theorem exLabel_values :
    (exLabel0.nodes = ∅ ∧ exLabel0.last = .a ∧ exLabel0.redCost = 1 ∧
      exLabel0.time = 0 ∧ exLabel0.minCrit = 5) ∧
    (exLabel1.nodes = {.b} ∧ exLabel1.last = .b ∧ exLabel1.redCost = 0.6 ∧
      exLabel1.time = 1 ∧ exLabel1.minCrit = 4) ∧
    (exLabel2.nodes = {.b, .d} ∧ exLabel2.last = .d ∧ exLabel2.redCost = 0 ∧
      exLabel2.time = 3 ∧ exLabel2.minCrit = 4) ∧
    (exLabel3.nodes = {.b, .c} ∧ exLabel3.last = .c ∧ exLabel3.redCost = 0.2 ∧
      exLabel3.time = 2 ∧ exLabel3.minCrit = 4) := by
  refine ⟨⟨by simp [exLabel0], by simp [exLabel0], by simp [exLabel0],
      by simp [exLabel0], by norm_num [exLabel0, exCritTime_def]⟩,
    ⟨by simp [exLabel1, exLabel0], by simp [exLabel1],
      by norm_num [exLabel1, exLabel0, exDual],
      by norm_num [exLabel1, exLabel0, exTravelTime_def],
      by norm_num [exLabel1, exLabel0, exCritTime_def]⟩,
    ⟨by ext x; cases x <;> simp [exLabel2, exLabel1, exLabel0], by simp [exLabel2],
      by norm_num [exLabel2, exLabel1, exLabel0, exDual],
      by norm_num [exLabel2, exLabel1, exLabel0, exTravelTime_def],
      by norm_num [exLabel2, exLabel1, exLabel0, exCritTime_def]⟩,
    ⟨by ext x; cases x <;> simp [exLabel3, exLabel1, exLabel0], by simp [exLabel3],
      by norm_num [exLabel3, exLabel1, exLabel0, exDual],
      by norm_num [exLabel3, exLabel1, exLabel0, exTravelTime_def],
      by norm_num [exLabel3, exLabel1, exLabel0, exCritTime_def]⟩⟩

/-- Extending `ℓ₂` to `e` gives `t = 4 ≤ 4 = q`, hence remains feasible (`main.tex:312–313`). -/
theorem exLabel2_extend_e_feasible :
    let ℓ_e := extendLabel exTravelTime exCritTime exDual exLabel2 .e
    ValidLabel exGraph exTravelTime exCritTime exDual .a ℓ_e ∧
      ℓ_e.time = 4 ∧ ℓ_e.minCrit = 4 ∧ ℓ_e.time ≤ ℓ_e.minCrit := by
  have hv : ValidLabel exGraph exTravelTime exCritTime exDual .a
      (extendLabel exTravelTime exCritTime exDual exLabel2 .e) :=
    validLabel_extendLabel exLabel2_valid (by simp [exLabel2, exLabel1, exLabel0])
      (by simp [exLabel2, exAdj_def]) (by simp [exLabel2, exLabel1, exLabel0])
  refine ⟨hv, ?_, ?_, ?_⟩ <;>
    norm_num [exLabel2, exLabel1, exLabel0, exTravelTime_def, exCritTime_def]

/-- Extending further from `e` to `c` gives `t = 6 > 4 = q`, hence is pruned by feasibility
(`main.tex:314`). -/
theorem exLabel2_extend_e_c_infeasible :
    let ℓ_ec := extendWalk exTravelTime exCritTime exDual exLabel2 [.e, .c]
    ℓ_ec.time = 6 ∧ ℓ_ec.minCrit = 4 ∧ ℓ_ec.minCrit < ℓ_ec.time := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [exLabel2, exLabel1, exLabel0, exTravelTime_def, exCritTime_def]

/-- Closing `ℓ₃` back to `a` produces `C₁ = (a, b, c, a)` with reduced cost `-0.3 < 0`
(`main.tex:317–319`). -/
theorem exLabel3_close_to_exCycle1 :
    let ℓ_closed := extendLabel exTravelTime exCritTime exDual exLabel3 .a
    ∃ hv : ValidLabel exGraph exTravelTime exCritTime exDual .a ℓ_closed,
      hv.toElementaryCycle (by simp [ℓ_closed, exLabel3, exLabel1, exLabel0])
          (by simp [ℓ_closed]) = exCycle1 ∧
      ℓ_closed.redCost = -0.3 ∧ ℓ_closed.redCost < 0 ∧
      ℓ_closed.time = 3 ∧ ℓ_closed.time ≤ ℓ_closed.minCrit := by
  have hv : ValidLabel exGraph exTravelTime exCritTime exDual .a
      (extendLabel exTravelTime exCritTime exDual exLabel3 .a) :=
    validLabel_extendLabel exLabel3_valid (by simp [exLabel3, exLabel1, exLabel0])
      (by simp [exLabel3, exAdj_def]) (by simp [exLabel3, exLabel1, exLabel0])
  refine ⟨hv, ?_, ?_, ?_, ?_, ?_⟩
  · apply exCycle_eq_exCycle1_of_nodes
    rw [hv.nodes_toElementaryCycle]
    ext x; cases x <;> simp [exLabel3, exLabel1, exLabel0]
  · norm_num [exLabel3, exLabel1, exLabel0, exDual]
  · norm_num [exLabel3, exLabel1, exLabel0, exDual]
  · norm_num [exLabel3, exLabel1, exLabel0, exTravelTime_def]
  · norm_num [exLabel3, exLabel1, exLabel0, exTravelTime_def, exCritTime_def]

/-! ### 2. Example 3: Non-Dominance and Zero-Dual Dominance -/

/-- Label `ℓ_a = ({b, c}, c, 0.2, 2, 4)` via `a → b → c` in Example 3. -/
def exDomLabelA : PathLabel ExNode := exLabel3

/-- Label `ℓ_b = ({c}, c, 0.6, 1, 4)` via `a → c` in Example 3. -/
def exDomLabelB : PathLabel ExNode := extendLabel exTravelTime exCritTime exDual exLabel0 .c

lemma exDomLabelB_valid : ValidLabel exGraph exTravelTime exCritTime exDual .a exDomLabelB :=
  validLabel_extendLabel exLabel0_valid (by simp [exLabel0]) (by simp [exLabel0, exAdj_def])
    (by simp [exLabel0])

/-- Under `π = (0.5, 0.4, 0.4, 0.6, 0.6)`, neither `ℓ_a` nor `ℓ_b` dominates the other, and both
extend to the cycle `C₁ = (a, b, c, a)` of reduced cost `-0.3` (`main.tex:358–365`). -/
theorem exDom_neither_dominates :
    ¬ Dominates exDomLabelA exDomLabelB ∧ ¬ Dominates exDomLabelB exDomLabelA ∧
      (extendLabel exTravelTime exCritTime exDual exDomLabelA .a).redCost = -0.3 ∧
      (extendWalk exTravelTime exCritTime exDual exDomLabelB [.b, .a]).redCost = -0.3 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, ?_, ?_⟩
  · have ht := (dominates_iff.mp h).2.2.1
    norm_num [exDomLabelA, exDomLabelB, exLabel3, exLabel1, exLabel0, exTravelTime_def] at ht
  · have hrc := (dominates_iff.mp h).2.1
    norm_num [exDomLabelA, exDomLabelB, exLabel3, exLabel1, exLabel0, exDual] at hrc
  · norm_num [exDomLabelA, exLabel3, exLabel1, exLabel0, exDual]
  · norm_num [exDomLabelB, exLabel0, exDual]

/-- Modified dual weights with `π_b = 0` in Example 3 (`main.tex:366`). -/
def exDualZeroB : ExNode → ℝ
  | .a => 0.5
  | .b => 0
  | .c => 0.4
  | .d => 0.6
  | .e => 0.6

lemma exDualZeroB_def (u : ExNode) :
    exDualZeroB u = match u with | .a => 0.5 | .b => 0 | .c => 0.4 | .d => 0.6 | .e => 0.6 := by
  cases u <;> rfl

/-- Once `π_b = 0`, label `ℓ_b = ({c}, c, 0.6, 1, 4)` strictly dominates
`ℓ_a = ({b, c}, c, 0.6, 2, 4)` (`main.tex:366–367`). -/
theorem exDomLabelBZeroB_dominates :
    let ℓ_a0 := extendWalk exTravelTime exCritTime exDualZeroB exLabel0 [.b, .c]
    let ℓ_b0 := extendLabel exTravelTime exCritTime exDualZeroB exLabel0 .c
    ValidLabel exGraph exTravelTime exCritTime exDualZeroB .a ℓ_a0 ∧
      ValidLabel exGraph exTravelTime exCritTime exDualZeroB .a ℓ_b0 ∧
      ℓ_a0.redCost = 0.6 ∧ ℓ_b0.redCost = 0.6 ∧
      ℓ_b0.time < ℓ_a0.time ∧ Dominates ℓ_b0 ℓ_a0 := by
  have hv0 : ValidLabel exGraph exTravelTime exCritTime exDualZeroB .a exLabel0 :=
    validLabel_initialLabel exGraph
  have hv1 : ValidLabel exGraph exTravelTime exCritTime exDualZeroB .a
      (extendLabel exTravelTime exCritTime exDualZeroB exLabel0 .b) :=
    validLabel_extendLabel hv0 (by simp [exLabel0]) (by simp [exLabel0, exAdj_def])
      (by simp [exLabel0])
  have hva : ValidLabel exGraph exTravelTime exCritTime exDualZeroB .a
      (extendWalk exTravelTime exCritTime exDualZeroB exLabel0 [.b, .c]) := by
    simpa [extendWalk_cons, extendWalk_nil] using
      validLabel_extendLabel hv1 (by simp [exLabel0]) (by simp [exAdj_def]) (by simp [exLabel0])
  have hvb : ValidLabel exGraph exTravelTime exCritTime exDualZeroB .a
      (extendLabel exTravelTime exCritTime exDualZeroB exLabel0 .c) :=
    validLabel_extendLabel hv0 (by simp [exLabel0]) (by simp [exLabel0, exAdj_def])
      (by simp [exLabel0])
  refine ⟨hva, hvb, by norm_num [exLabel0, exDualZeroB], by norm_num [exLabel0, exDualZeroB],
    by norm_num [exLabel0, exTravelTime_def], ?_⟩
  rw [dominates_iff]
  refine ⟨by simp, by norm_num [exLabel0, exDualZeroB],
    by norm_num [exLabel0, exTravelTime_def], ?_⟩
  intro x hx
  simp only [extendWalk_cons, extendWalk_nil, extendLabel_nodes, Finset.mem_insert] at hx ⊢
  rcases hx with rfl | h0
  · exact Or.inl rfl
  · exact Or.inr (Or.inr h0)

/-! ### 3. Example 4 and Figure 2: Bidirectional -/

/-- Label `ℓ₁ = ({b}, b, 0.6, 1, 4)` in Example 4. -/
def exBidirLabel1 : PathLabel ExNode := exLabel1

/-- Label `ℓ₂ = ({c}, c, 0.6, 1, 4)` in Example 4. -/
def exBidirLabel2 : PathLabel ExNode := exDomLabelB

/-- Label `ℓ₃ = ({b, c}, c, 0.2, 2, 4)` in Example 4. -/
def exBidirLabel3 : PathLabel ExNode := exLabel3

/-- Label `ℓ₄ = ({b, c}, b, 0.2, 2, 4)` in Example 4. -/
def exBidirLabel4 : PathLabel ExNode :=
  extendLabel exTravelTime exCritTime exDual exBidirLabel2 .b

lemma exBidirLabel2_valid : ValidLabel exGraph exTravelTime exCritTime exDual .a exBidirLabel2 :=
  exDomLabelB_valid

lemma exBidirLabel3_valid : ValidLabel exGraph exTravelTime exCritTime exDual .a exBidirLabel3 :=
  exLabel3_valid

lemma exBidirLabel4_valid : ValidLabel exGraph exTravelTime exCritTime exDual .a exBidirLabel4 :=
  validLabel_extendLabel exBidirLabel2_valid (by simp [exBidirLabel2, exDomLabelB, exLabel0])
    (by simp [exBidirLabel2, exDomLabelB, exAdj_def])
    (by simp [exBidirLabel2, exDomLabelB, exLabel0])

/-- Halfway extension flags in Example 4 (`main.tex:406–409`): `ℓ₁, ℓ₂` satisfy `t < q / 2`
(continue), whereas `ℓ₃, ℓ₄` satisfy `t ≥ q / 2` (stop extending). -/
theorem exBidir_halfway_flags :
    exBidirLabel1.time < exBidirLabel1.minCrit / 2 ∧
    exBidirLabel2.time < exBidirLabel2.minCrit / 2 ∧
    exBidirLabel3.minCrit / 2 ≤ exBidirLabel3.time ∧
    exBidirLabel4.minCrit / 2 ≤ exBidirLabel4.time ∧
    exBidirLabel4.nodes = {.b, .c} ∧ exBidirLabel4.last = .b ∧
    exBidirLabel4.redCost = 0.2 ∧ exBidirLabel4.time = 2 ∧ exBidirLabel4.minCrit = 4 := by
  refine ⟨by norm_num [exBidirLabel1, exLabel1, exLabel0, exTravelTime_def, exCritTime_def],
    by norm_num [exBidirLabel2, exDomLabelB, exLabel0, exTravelTime_def, exCritTime_def],
    by norm_num [exBidirLabel3, exLabel3, exLabel1, exLabel0, exTravelTime_def, exCritTime_def],
    by norm_num [exBidirLabel4, exBidirLabel2, exDomLabelB, exLabel0,
      exTravelTime_def, exCritTime_def],
    by ext x; cases x <;> simp [exBidirLabel4, exBidirLabel2, exDomLabelB, exLabel0],
    by simp [exBidirLabel4],
    by norm_num [exBidirLabel4, exBidirLabel2, exDomLabelB, exLabel0, exDual],
    by norm_num [exBidirLabel4, exBidirLabel2, exDomLabelB, exLabel0, exTravelTime_def],
    by norm_num [exBidirLabel4, exBidirLabel2, exDomLabelB, exLabel0, exCritTime_def]⟩

/-- Labels `ℓ₃` and `ℓ₂` satisfy `CanMerge .a exBidirLabel3 exBidirLabel2`, sharing only `{c}`
(`main.tex:412–414`). -/
theorem exBidir_canMerge : CanMerge .a exBidirLabel3 exBidirLabel2 := by
  rw [canMerge_iff]
  refine ⟨by simp [exBidirLabel3, exBidirLabel2, exLabel3, exDomLabelB],
    by simp [exBidirLabel3, exLabel3], ?_, ?_⟩
  · ext x; cases x <;> simp [exBidirLabel3, exBidirLabel2, exLabel3, exLabel1, exDomLabelB,
      exLabel0]
  · norm_num [exBidirLabel3, exBidirLabel2, exLabel3, exLabel1, exDomLabelB, exLabel0,
      exTravelTime_def, exCritTime_def]

/-- Merging `ℓ₃` and `ℓ₂` yields `C₁ = (a, b, c, a)` with `t = 3 ≤ 4 = q` and reduced cost `-0.3`
(`main.tex:416–417`, Figure 2 `\label{fig:merge}`). -/
theorem exBidir_merge_eq_exCycle1 :
    let C := mergeLabels exBidirLabel3_valid exBidirLabel2_valid exBidir_canMerge
    C = exCycle1 ∧ C.travelTime exTravelTime = 3 ∧ C.critTime exCritTime = 4 ∧
      C.IsLengthFeasible exTravelTime exCritTime ∧ reducedCost exDual C = -0.3 := by
  have hnodes : (mergeLabels exBidirLabel3_valid exBidirLabel2_valid exBidir_canMerge).nodes =
      {.a, .b, .c} := by
    rw [nodes_mergeLabels]
    ext x; cases x <;> simp [exBidirLabel3, exBidirLabel2, exLabel3, exLabel1, exDomLabelB,
      exLabel0]
  have hC : mergeLabels exBidirLabel3_valid exBidirLabel2_valid exBidir_canMerge = exCycle1 :=
    exCycle_eq_exCycle1_of_nodes hnodes
  refine ⟨hC, by rw [hC, exCycle1_travelTime], by rw [hC, exCycle1_critTime],
    by rw [hC]; exact isLengthFeasible_exCycle1, ?_⟩
  rw [reducedCost_mergeLabels]
  norm_num [exBidirLabel3, exBidirLabel2, exLabel3, exLabel1, exDomLabelB, exLabel0, exDual]

private lemma exGraph_no_4cycle (v₀ v₁ v₂ v₃ : ExNode)
    (hnd : [v₀, v₁, v₂, v₃].Nodup)
    (h01 : exAdj v₀ v₁ = true) (h12 : exAdj v₁ v₂ = true)
    (h23 : exAdj v₂ v₃ = true) (h30 : exAdj v₃ v₀ = true) :
    exTravelTime v₀ v₁ + exTravelTime v₁ v₂ + exTravelTime v₂ v₃ + exTravelTime v₃ v₀ >
      min (min (exCritTime v₀) (exCritTime v₁)) (min (exCritTime v₂) (exCritTime v₃)) := by
  cases v₀ <;> cases v₁ <;> cases v₂ <;> cases v₃ <;>
    revert hnd h01 h12 h23 h30 <;>
    (try decide) <;>
    (intro _ _ _ _ _; norm_num [exTravelTime_def, exCritTime_def])

private lemma exGraph_3cycle_nodes (v₀ v₁ v₂ : ExNode)
    (hnd : [v₀, v₁, v₂].Nodup)
    (h01 : exAdj v₀ v₁ = true) (h12 : exAdj v₁ v₂ = true) (h20 : exAdj v₂ v₀ = true) :
    ({v₀, v₁, v₂} : Finset ExNode) = {.a, .b, .c} := by
  cases v₀ <;> cases v₁ <;> cases v₂ <;> revert hnd h01 h12 h20 <;> decide

/-- Global pricing optimality in Example 4 (`main.tex:418`): no length-feasible cycle of `exGraph`
has smaller reduced cost than `C₁ = (a, b, c, a)` (`-0.3`). -/
theorem exBidir_exCycle1_isPricingOptimal :
    IsPricingOptimal exGraph exTravelTime exCritTime exDual exFeasibleCycle1 := by
  rw [isPricingOptimal_iff]
  intro C
  have hrc1 : reducedCost exDual exFeasibleCycle1.1 = -0.3 := by
    rw [exFeasibleCycle1_val, reducedCost_apply, exCycle1_nodes]
    have hsum : ∑ i ∈ ({ExNode.a, .b, .c} : Finset ExNode), exDual i =
        exDual .a + exDual .b + exDual .c := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      ring
    rw [hsum]; norm_num [exDual]
  rw [hrc1]
  obtain ⟨c, hc⟩ := C.1.exists_rep
  have hcard_le : c.verts.length ≤ 5 := by
    have := Finset.card_le_univ C.1.nodes
    rw [← hc, ElementaryCycle.card_nodes_mk, ExNode.card_eq] at this
    exact this
  have hpos := c.length_pos
  match hlen : c.verts.length with
  | 0 => omega
  | 1 =>
    obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp hlen
    rw [reducedCost_apply, ← hc, ElementaryCycle.nodes_mk, hv]
    simp only [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty v),
      Finset.sum_empty, add_zero]
    cases v <;> norm_num [exDual]
  | 2 =>
    obtain ⟨u, v, hv⟩ : ∃ u v, c.verts = [u, v] := by
      cases hl : c.verts with
      | nil => simp [hl] at hlen
      | cons x₀ t => cases t with
        | nil => simp [hl] at hlen
        | cons x₁ t' => cases t' with
          | nil => exact ⟨x₀, x₁, rfl⟩
          | cons _ _ => simp [hl] at hlen
    have hne : u ≠ v := by simpa [hv] using c.nodup
    rw [reducedCost_apply, ← hc, ElementaryCycle.nodes_mk, hv]
    simp only [List.toFinset_cons, List.toFinset_nil]
    rw [Finset.sum_insert (by simp [hne]), Finset.sum_insert (Finset.notMem_empty v),
      Finset.sum_empty, add_zero]
    cases u <;> cases v <;> norm_num [exDual]
  | 3 =>
    obtain ⟨v₀, v₁, v₂, hv⟩ : ∃ v₀ v₁ v₂, c.verts = [v₀, v₁, v₂] := by
      cases hl : c.verts with
      | nil => simp [hl] at hlen
      | cons x₀ t => cases t with
        | nil => simp [hl] at hlen
        | cons x₁ t' => cases t' with
          | nil => simp [hl] at hlen
          | cons x₂ t'' => cases t'' with
            | nil => exact ⟨x₀, x₁, x₂, rfl⟩
            | cons _ _ => simp [hl] at hlen
    have h01 : exAdj v₀ v₁ = true := by
      have := c.adj_cyclic (by omega) ⟨0, by omega⟩; simpa [hv] using this
    have h12 : exAdj v₁ v₂ = true := by
      have := c.adj_cyclic (by omega) ⟨1, by omega⟩; simpa [hv] using this
    have h20 : exAdj v₂ v₀ = true := by
      have := c.adj_cyclic (by omega) ⟨2, by omega⟩; simpa [hv] using this
    have hnd : [v₀, v₁, v₂].Nodup := hv ▸ c.nodup
    have hset : ({v₀, v₁, v₂} : Finset ExNode) = {.a, .b, .c} :=
      exGraph_3cycle_nodes v₀ v₁ v₂ hnd h01 h12 h20
    have hnodes : C.1.nodes = {.a, .b, .c} := by
      rw [← hc, ElementaryCycle.nodes_mk, hv]
      simpa [List.toFinset_cons] using hset
    rw [reducedCost_apply, hnodes]
    have hsum : ∑ i ∈ ({ExNode.a, .b, .c} : Finset ExNode), exDual i =
        exDual .a + exDual .b + exDual .c := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      ring
    rw [hsum]; norm_num [exDual]
  | 4 =>
    exfalso
    obtain ⟨v₀, v₁, v₂, v₃, hv⟩ : ∃ v₀ v₁ v₂ v₃, c.verts = [v₀, v₁, v₂, v₃] := by
      cases hl : c.verts with
      | nil => simp [hl] at hlen
      | cons x₀ t => cases t with
        | nil => simp [hl] at hlen
        | cons x₁ t' => cases t' with
          | nil => simp [hl] at hlen
          | cons x₂ t'' => cases t'' with
            | nil => simp [hl] at hlen
            | cons x₃ t''' => cases t''' with
              | nil => exact ⟨x₀, x₁, x₂, x₃, rfl⟩
              | cons _ _ => simp [hl] at hlen
    have h01 : exAdj v₀ v₁ = true := by
      have := c.adj_cyclic (by omega) ⟨0, by omega⟩; simpa [hv] using this
    have h12 : exAdj v₁ v₂ = true := by
      have := c.adj_cyclic (by omega) ⟨1, by omega⟩; simpa [hv] using this
    have h23 : exAdj v₂ v₃ = true := by
      have := c.adj_cyclic (by omega) ⟨2, by omega⟩; simpa [hv] using this
    have h30 : exAdj v₃ v₀ = true := by
      have := c.adj_cyclic (by omega) ⟨3, by omega⟩; simpa [hv] using this
    have hgt := exGraph_no_4cycle v₀ v₁ v₂ v₃ (hv ▸ c.nodup) h01 h12 h23 h30
    have hfeas := ElementaryCycle.isLengthFeasible_iff.mp C.2
    have htime : C.1.travelTime exTravelTime =
        exTravelTime v₀ v₁ + exTravelTime v₁ v₂ + exTravelTime v₂ v₃ + exTravelTime v₃ v₀ := by
      rw [← hc, ElementaryCycle.travelTime_mk_of_symm exTravelTime_symm,
        ite_eq_right_iff.mpr (by omega)]
      have hge : ∀ (j : ℕ) (hj : j < c.verts.length) (hj4 : j < 4),
          c.verts[j]'hj = [v₀, v₁, v₂, v₃][j]'hj4 := fun j hj hj4 ↦ by simp [hv]
      have hsum : (∑ k : Fin c.verts.length, exTravelTime (c.verts[k.1])
          (c.verts[(k.1 + 1) % c.verts.length]'(Nat.mod_lt _ c.length_pos))) =
          ∑ k : Fin 4, exTravelTime ([v₀, v₁, v₂, v₃][k.1])
            ([v₀, v₁, v₂, v₃][(k.1 + 1) % 4]'(Nat.mod_lt _ (by decide))) := by
        refine Finset.sum_bij (fun k _ ↦ ⟨k.1, hlen ▸ k.2⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun x _ ↦ ⟨⟨x.1, hlen.symm ▸ x.2⟩, Finset.mem_univ _, rfl⟩) fun k _ ↦ ?_
        have h1 := hge k.1 k.2 (hlen ▸ k.2)
        have hmod : (k.1 + 1) % c.verts.length = (k.1 + 1) % 4 :=
          congrArg (fun n ↦ (k.1 + 1) % n) hlen
        have h2 := hge ((k.1 + 1) % c.verts.length) (Nat.mod_lt _ c.length_pos)
          (hmod ▸ Nat.mod_lt _ (by decide))
        rw [h1, h2]
        congr 2
      rw [hsum, Fin.sum_univ_four]
      simp [add_assoc]
    have hcrit : C.1.critTime exCritTime ≤
        min (min (exCritTime v₀) (exCritTime v₁)) (min (exCritTime v₂) (exCritTime v₃)) := by
      have hmem : ∀ x ∈ ([v₀, v₁, v₂, v₃] : List ExNode), x ∈ C.1.nodes := fun x hx ↦ by
        rw [← hc, ElementaryCycle.mem_nodes_mk, hv]; exact hx
      exact le_min
        (le_min (ElementaryCycle.critTime_le_of_mem exCritTime (hmem v₀ (by simp)))
          (ElementaryCycle.critTime_le_of_mem exCritTime (hmem v₁ (by simp))))
        (le_min (ElementaryCycle.critTime_le_of_mem exCritTime (hmem v₂ (by simp)))
          (ElementaryCycle.critTime_le_of_mem exCritTime (hmem v₃ (by simp))))
    linarith
  | 5 =>
    exfalso
    have hnodes : C.1.nodes = Finset.univ := Finset.eq_univ_of_card C.1.nodes (by
      rw [← hc, ElementaryCycle.card_nodes_mk, hlen, ExNode.card_eq])
    exact not_isLengthFeasible_exHamCycle (exHamCycle_unique.unique hnodes exHamCycle_nodes ▸ C.2)
  | n + 6 => omega

end Papers.arxiv_2607_15837
