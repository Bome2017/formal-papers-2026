module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Teplinsky, "Linear-fractional
   rotational interval exchange transformations", arXiv:2609.40261,
   https://arxiv.org/abs/2609.40261. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_40261.CommutingCollection
public import Papers.arxiv_2609_40261.PatchworkNodes

/-!
# Arrays of Nodal Functions and Constructive Dual-Cycle Algorithm

This module formalizes stationary patchwork nodes, Rules 1)--3) for the $8N$-element array of
algebraic linear-fractional nodal functions $\mathbf{\Phi} = (\Phi_{p\alpha})$, dual-cycle corner
adjacencies, and the constructive dual-cycle filling algorithm `nodalArray` together with its
explicit arc evaluation formulas under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_40261.IsStationaryNode`, `Papers.arxiv_2609_40261.IsNodalArray`,
  `Papers.arxiv_2609_40261.collectionOfNodalArray`,
  `Papers.arxiv_2609_40261.IsNodalArray.c3_eq`, `Papers.arxiv_2609_40261.IsNodalArray.c4_eq`
* `Papers.arxiv_2609_40261.nodalArray`,
  `Papers.arxiv_2609_40261.nodalArray_cycleTopArc_c1_of_lt`,
  `Papers.arxiv_2609_40261.nodalArray_cycleTopArc_c4_of_lt`,
  `Papers.arxiv_2609_40261.nodalArray_cycleTopArc_c1_of_le`,
  `Papers.arxiv_2609_40261.nodalArray_cycleTopArc_c4_of_le`,
  `Papers.arxiv_2609_40261.nodalArray_cycleBotArc_c2`,
  `Papers.arxiv_2609_40261.nodalArray_cycleBotArc_c3`

## Source correspondence

* `arXiv:2609.40261`, `LF_eng.tex`: Subsection 4.2
  (`\label{subsect:Phi}`, lines 686--792).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_40261

open Dynamics Matrix
open scoped MatrixGroups OnePoint

/-! ### 1. Stationary nodes and Nodal Array Rules 1)–3) -/

section NodalRules
variable {𝒜 : Type*}

/-- A rectangle corner `k = (α, p)` lies at a *stationary node* for `(σ, stat)` if its underlying
endpoint label `nodeOfCorner σ k` is a stationary beginning `(ω, .b)` with `ω ∈ stat`. -/
@[expose] def IsStationaryNode (σ : IRScheme 𝒜) (stat : Set 𝒜) (k : 𝒜 × RectCorner) : Prop :=
  ∃ ω ∈ stat, nodeOfCorner σ k = (ω, .b)

theorem isStationaryNode_def (σ : IRScheme 𝒜) (stat : Set 𝒜) (k : 𝒜 × RectCorner) :
    IsStationaryNode σ stat k = (∃ ω ∈ stat, nodeOfCorner σ k = (ω, .b)) := rfl
theorem isStationaryNode_iff (σ : IRScheme 𝒜) (stat : Set 𝒜) (k : 𝒜 × RectCorner) :
    IsStationaryNode σ stat k ↔ ∃ ω ∈ stat, nodeOfCorner σ k = (ω, .b) := Iff.rfl

@[simp] theorem isStationaryNode_c1 (σ : IRScheme 𝒜) (stat : Set 𝒜) (α : 𝒜) :
    IsStationaryNode σ stat (α, .c1) ↔ α ∈ stat := by
  simp only [isStationaryNode_iff, nodeOfCorner_c1, Prod.mk.injEq, and_true, exists_eq_right']

@[simp] theorem not_isStationaryNode_c3 (σ : IRScheme 𝒜) (stat : Set 𝒜) (α : 𝒜) :
    ¬ IsStationaryNode σ stat (α, .c3) := by rintro ⟨_, -, h⟩; cases congrArg Prod.snd h

@[simp] theorem isStationaryNode_adjCorner_iff (σ : IRScheme 𝒜) (stat : Set 𝒜)
    (k : 𝒜 × RectCorner) :
    IsStationaryNode σ stat (adjCorner σ k) ↔ IsStationaryNode σ stat k := by
  simp only [isStationaryNode_iff, nodeOfCorner_adjCorner]

@[simp] theorem isStationaryNode_dualIRScheme_iff (σ : IRScheme 𝒜) (stat : Set 𝒜) (α : 𝒜)
    (p : RectCorner) :
    IsStationaryNode (dualIRScheme σ) stat (α, p.dual) ↔ IsStationaryNode σ stat (α, p) := by
  simp only [isStationaryNode_iff, nodeOfCorner_dualIRScheme]

theorem isStationaryNode_dualIRScheme (σ : IRScheme 𝒜) (stat : Set 𝒜) (k : 𝒜 × RectCorner) :
    IsStationaryNode (dualIRScheme σ) stat k ↔ IsStationaryNode σ stat (k.1, k.2.dual) := by
  rcases k with ⟨α, p⟩; simpa using isStationaryNode_dualIRScheme_iff σ stat α p.dual

/-- A rectangle corner `k` lies at a stationary node if and only if `k = (ω, .c1)` or
`k = adjCorner σ (ω, .c1)` for some `ω ∈ stat`. -/
theorem isStationaryNode_iff_eq_or_eq_adjCorner (σ : IRScheme 𝒜) (stat : Set 𝒜)
    (k : 𝒜 × RectCorner) :
    IsStationaryNode σ stat k ↔ ∃ ω ∈ stat, k = (ω, .c1) ∨ k = adjCorner σ (ω, .c1) := by
  simp only [isStationaryNode_iff]
  exact exists_congr fun ω ↦ and_congr_right fun _ ↦ by
    rw [← nodeOfCorner_c1 σ ω, nodeOfCorner_eq_iff]

/-- Predicate asserting that `Φ : 𝒜 → RectCorner → PSL(2, ℝ)` is an array of nodal functions
associated with `(σ, stat, ν, F)` satisfying Nodal Rules 1)--3). -/
@[expose] def IsNodalArray (σ : IRScheme 𝒜) (stat : Set 𝒜) (ν : 𝒜 → ℝ) (F : 𝒜 → PSL(2, ℝ))
    (Φ : 𝒜 → RectCorner → PSL(2, ℝ)) : Prop :=
  IsPositiveBreakSizes stat ν ∧
  (∀ ω ∈ stat, ∀ hpos : 0 < ν ω, Φ ω .c1 = ProjectiveSpecialLinearGroup.scaleDiag (ν ω) hpos) ∧
  (∀ ω ∈ stat, Φ (adjCorner σ (ω, .c1)).1 (adjCorner σ (ω, .c1)).2 = 1) ∧
  (∀ k : 𝒜 × RectCorner, ¬ IsStationaryNode σ stat k →
    Φ (adjCorner σ k).1 (adjCorner σ k).2 = Φ k.1 k.2) ∧
  (∀ α : 𝒜, Φ α .c4 = F α * Φ α .c1 ∧ Φ α .c3 = F α * Φ α .c2)

theorem isNodalArray_def (σ : IRScheme 𝒜) (stat : Set 𝒜) (ν : 𝒜 → ℝ) (F : 𝒜 → PSL(2, ℝ))
    (Φ : 𝒜 → RectCorner → PSL(2, ℝ)) :
    IsNodalArray σ stat ν F Φ =
      (IsPositiveBreakSizes stat ν ∧
        (∀ ω ∈ stat, ∀ hpos : 0 < ν ω,
          Φ ω .c1 = ProjectiveSpecialLinearGroup.scaleDiag (ν ω) hpos) ∧
        (∀ ω ∈ stat, Φ (adjCorner σ (ω, .c1)).1 (adjCorner σ (ω, .c1)).2 = 1) ∧
        (∀ k : 𝒜 × RectCorner, ¬ IsStationaryNode σ stat k →
          Φ (adjCorner σ k).1 (adjCorner σ k).2 = Φ k.1 k.2) ∧
        (∀ α : 𝒜, Φ α .c4 = F α * Φ α .c1 ∧ Φ α .c3 = F α * Φ α .c2)) := rfl

theorem isNodalArray_iff (σ : IRScheme 𝒜) (stat : Set 𝒜) (ν : 𝒜 → ℝ) (F : 𝒜 → PSL(2, ℝ))
    (Φ : 𝒜 → RectCorner → PSL(2, ℝ)) :
    IsNodalArray σ stat ν F Φ ↔
      IsPositiveBreakSizes stat ν ∧
        (∀ ω ∈ stat, ∀ hpos : 0 < ν ω,
          Φ ω .c1 = ProjectiveSpecialLinearGroup.scaleDiag (ν ω) hpos) ∧
        (∀ ω ∈ stat, Φ (adjCorner σ (ω, .c1)).1 (adjCorner σ (ω, .c1)).2 = 1) ∧
        (∀ k : 𝒜 × RectCorner, ¬ IsStationaryNode σ stat k →
          Φ (adjCorner σ k).1 (adjCorner σ k).2 = Φ k.1 k.2) ∧
        (∀ α : 𝒜, Φ α .c4 = F α * Φ α .c1 ∧ Φ α .c3 = F α * Φ α .c2) := Iff.rfl

/-- Recover a `PSL(2, ℝ)` collection from a nodal array via `α ↦ Φ α .c4 * (Φ α .c1)⁻¹`. -/
@[expose] def collectionOfNodalArray (Φ : 𝒜 → RectCorner → PSL(2, ℝ)) (α : 𝒜) : PSL(2, ℝ) :=
  Φ α .c4 * (Φ α .c1)⁻¹

theorem collectionOfNodalArray_def (Φ : 𝒜 → RectCorner → PSL(2, ℝ)) :
    collectionOfNodalArray Φ = fun α ↦ Φ α .c4 * (Φ α .c1)⁻¹ := rfl
@[simp] theorem collectionOfNodalArray_apply (Φ : 𝒜 → RectCorner → PSL(2, ℝ)) (α : 𝒜) :
    collectionOfNodalArray Φ α = Φ α .c4 * (Φ α .c1)⁻¹ := rfl

section Projections
variable {σ : IRScheme 𝒜} {stat : Set 𝒜} {ν : 𝒜 → ℝ} {F : 𝒜 → PSL(2, ℝ)}
  {Φ : 𝒜 → RectCorner → PSL(2, ℝ)}

theorem IsNodalArray.positiveBreakSizes (hΦ : IsNodalArray σ stat ν F Φ) :
    IsPositiveBreakSizes stat ν := hΦ.1
theorem IsNodalArray.rule1_c1 (hΦ : IsNodalArray σ stat ν F Φ) {ω : 𝒜} (hω : ω ∈ stat) :
    Φ ω .c1 = ProjectiveSpecialLinearGroup.scaleDiag (ν ω) (hΦ.positiveBreakSizes ω hω) :=
  hΦ.2.1 ω hω (hΦ.positiveBreakSizes ω hω)
theorem IsNodalArray.rule1_adj (hΦ : IsNodalArray σ stat ν F Φ) {ω : 𝒜} (hω : ω ∈ stat) :
    Φ (adjCorner σ (ω, .c1)).1 (adjCorner σ (ω, .c1)).2 = 1 := hΦ.2.2.1 ω hω
theorem IsNodalArray.rule2 (hΦ : IsNodalArray σ stat ν F Φ) {k : 𝒜 × RectCorner}
    (hk : ¬ IsStationaryNode σ stat k) :
    Φ (adjCorner σ k).1 (adjCorner σ k).2 = Φ k.1 k.2 := hΦ.2.2.2.1 k hk
theorem IsNodalArray.rule3_c4 (hΦ : IsNodalArray σ stat ν F Φ) (α : 𝒜) :
    Φ α .c4 = F α * Φ α .c1 := (hΦ.2.2.2.2 α).1
theorem IsNodalArray.rule3_c3 (hΦ : IsNodalArray σ stat ν F Φ) (α : 𝒜) :
    Φ α .c3 = F α * Φ α .c2 := (hΦ.2.2.2.2 α).2

theorem IsNodalArray.collection_eq_c4_mul_inv_c1 (hΦ : IsNodalArray σ stat ν F Φ) (α : 𝒜) :
    F α = Φ α .c4 * (Φ α .c1)⁻¹ := by rw [hΦ.rule3_c4 α, mul_inv_cancel_right]
theorem IsNodalArray.collection_eq_c3_mul_inv_c2 (hΦ : IsNodalArray σ stat ν F Φ) (α : 𝒜) :
    F α = Φ α .c3 * (Φ α .c2)⁻¹ := by rw [hΦ.rule3_c3 α, mul_inv_cancel_right]

/-- Applying `collectionOfNodalArray` to any nodal array `Φ` for `F` recovers `F`. -/
theorem IsNodalArray.collectionOfNodalArray_eq (hΦ : IsNodalArray σ stat ν F Φ) :
    collectionOfNodalArray Φ = F := funext fun α ↦ (hΦ.collection_eq_c4_mul_inv_c1 α).symm

/-- Equality of left and right vertical transition ratios across each rectangle `R_α`. -/
theorem IsNodalArray.rect_ratio_eq (hΦ : IsNodalArray σ stat ν F Φ) (α : 𝒜) :
    Φ α .c4 * (Φ α .c1)⁻¹ = Φ α .c3 * (Φ α .c2)⁻¹ :=
  (hΦ.collection_eq_c4_mul_inv_c1 α).symm.trans (hΦ.collection_eq_c3_mul_inv_c2 α)

/-- Three-corner determination of `Φ α .c3` from `.c1`, `.c2`, and `.c4`. -/
theorem IsNodalArray.c3_eq (hΦ : IsNodalArray σ stat ν F Φ) (α : 𝒜) :
    Φ α .c3 = Φ α .c4 * (Φ α .c1)⁻¹ * Φ α .c2 := by
  rw [← hΦ.collection_eq_c4_mul_inv_c1 α, hΦ.rule3_c3 α]

/-- Three-corner determination of `Φ α .c4` from `.c1`, `.c2`, and `.c3`. -/
theorem IsNodalArray.c4_eq (hΦ : IsNodalArray σ stat ν F Φ) (α : 𝒜) :
    Φ α .c4 = Φ α .c3 * (Φ α .c2)⁻¹ * Φ α .c1 := by
  rw [← hΦ.collection_eq_c3_mul_inv_c2 α, hΦ.rule3_c4 α]

/-- Symmetry of corner equality across `adjCorner`. -/
theorem symm_rule2_of_adj {Ψ : 𝒜 → RectCorner → PSL(2, ℝ)} {k k' : 𝒜 × RectCorner}
    (hadj : adjCorner σ k = k') (h : Ψ (adjCorner σ k').1 (adjCorner σ k').2 = Ψ k'.1 k'.2) :
    Ψ (adjCorner σ k).1 (adjCorner σ k).2 = Ψ k.1 k.2 := by
  have hadj' : adjCorner σ k' = k := by rw [← hadj, adjCorner_adjCorner]
  rw [hadj'] at h; rw [hadj]; exact h.symm

end Projections
end NodalRules

/-! ### 2. Constructive dual-cycle nodal array algorithm and Proposition 3 -/

private lemma list_take_succ_eq {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  induction l generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => exact congrArg (a :: ·) (ih (Nat.lt_of_succ_lt_succ hi))

/-- Prefix step formula for `chainComp`. -/
theorem chainComp_take_succ {𝒜 : Type*} (F : 𝒜 → PSL(2, ℝ)) (l : List 𝒜) {i : ℕ}
    (hi : i < l.length) : chainComp F (l.take (i + 1)) = F l[i] * chainComp F (l.take i) := by
  rw [list_take_succ_eq l hi, chainComp_append, chainComp_singleton]

/-- Slice step formula for `chainComp`. -/
theorem chainComp_drop_take_succ {𝒜 : Type*} (F : 𝒜 → PSL(2, ℝ)) (as : List 𝒜)
    {k d : ℕ} (hd : k + d < as.length) :
    chainComp F ((as.drop k).take (d + 1)) =
      F (as[k + d]'hd) * chainComp F ((as.drop k).take d) := by
  have hdrop : d < (as.drop k).length := by rw [List.length_drop]; omega
  rw [chainComp_take_succ F _ hdrop]; congr 2; exact List.getElem_drop

/-- Inverse suffix step formula for `chainComp`. -/
theorem chainComp_take_drop_inv_step {𝒜 : Type*} (F : 𝒜 → PSL(2, ℝ)) (as : List 𝒜)
    {j k : ℕ} (hk : k < as.length) (hjk : j < k) :
    (chainComp F ((as.take k).drop (j + 1)))⁻¹ =
      F (as[j]'(lt_trans hjk hk)) * (chainComp F ((as.take k).drop j))⁻¹ := by
  have hj_take : j < (as.take k).length := by
    rw [List.length_take, Nat.min_eq_left hk.le]; exact hjk
  have hcons := (List.cons_getElem_drop_succ (l := as.take k) (n := j) (h := hj_take)).symm
  rw [List.getElem_take] at hcons
  rw [hcons, chainComp_cons, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]

private noncomputable def arcIdx {𝒜 : Type*} (l : List 𝒜) (α : 𝒜) : ℕ :=
  @dite _ (∃ i : ℕ, ∃ hi : i < l.length, l[i]'hi = α) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

private lemma arcIdx_getElem {𝒜 : Type*} {l : List 𝒜} (hnd : l.Nodup) {j : ℕ}
    (hj : j < l.length) : arcIdx l (l[j]'hj) = j := by
  have hex : ∃ i : ℕ, ∃ hi : i < l.length, l[i]'hi = l[j]'hj := ⟨j, hj, rfl⟩
  rw [arcIdx, dite_eq_left hex]
  exact (List.Nodup.getElem_inj_iff hnd).mp (Classical.choose_spec hex).2

section DualCycleAdjacency
variable {𝒜 : Type*} [Finite 𝒜] {σ : IRScheme 𝒜}
  {z : Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ))}

/-- Bottom-endpoint corner adjacency along a dual two-arc cycle. -/
theorem adjCorner_dualCycle_zero (hzc : IsTwoArcIRCycle (dualIRScheme σ) z) :
    adjCorner σ
      ((cycleTopArc (dualIRScheme σ) z)[0]'
        (List.length_pos_of_ne_nil (cycleTopArc_ne_nil hzc)), .c1) =
    ((cycleBotArc (dualIRScheme σ) z)[0]'
      (List.length_pos_of_ne_nil (cycleBotArc_ne_nil hzc)), .c2) := by
  have h1 : ((cycleTopArc (dualIRScheme σ) z)[0]'
      (List.length_pos_of_ne_nil (cycleTopArc_ne_nil hzc)), IRSide.b) =
      cycleFirstB (dualIRScheme σ) z :=
    Prod.ext (cycleTopArc_getElem_zero hzc) (cycleFirstB_snd hzc).symm
  have h2 : ((cycleBotArc (dualIRScheme σ) z)[0]'
      (List.length_pos_of_ne_nil (cycleBotArc_ne_nil hzc)), IRSide.e) =
      cycleLastE (dualIRScheme σ) z :=
    Prod.ext (cycleBotArc_getElem_zero hzc) (cycleLastE_snd hzc).symm
  refine adjCorner_c1_of_symm_eq_b (Equiv.Perm.inv_eq_iff_eq.mpr ?_)
  rw [← dualIRScheme_apply_e, h2, apply_cycleLastE, h1]

/-- Left-side consecutive corner adjacency along a dual cycle. -/
theorem adjCorner_dualCycle_top_step (hzc : IsTwoArcIRCycle (dualIRScheme σ) z) {i : ℕ}
    (hi : i + 1 < (cycleTopArc (dualIRScheme σ) z).length) :
    adjCorner σ ((cycleTopArc (dualIRScheme σ) z)[i + 1], .c1) =
      ((cycleTopArc (dualIRScheme σ) z)[i], .c4) :=
  adjCorner_c1_of_symm_eq_e (Equiv.Perm.inv_eq_iff_eq.mpr
    (by rw [← dualIRScheme_apply_b]; exact (cycleTopArc_step hzc hi).symm))

/-- Right-side consecutive corner adjacency along a dual cycle. -/
theorem adjCorner_dualCycle_bot_step (hzc : IsTwoArcIRCycle (dualIRScheme σ) z) {m : ℕ}
    (hm : m + 1 < (cycleBotArc (dualIRScheme σ) z).length) :
    adjCorner σ ((cycleBotArc (dualIRScheme σ) z)[m], .c3) =
      ((cycleBotArc (dualIRScheme σ) z)[m + 1], .c2) :=
  adjCorner_c3_of_symm_eq_b (Equiv.Perm.inv_eq_iff_eq.mpr
    (by rw [← dualIRScheme_apply_e]; exact (cycleBotArc_step hzc hm).symm))

/-- Top-endpoint corner adjacency along a dual two-arc cycle. -/
theorem adjCorner_dualCycle_last (hzc : IsTwoArcIRCycle (dualIRScheme σ) z) :
    adjCorner σ
      ((cycleBotArc (dualIRScheme σ) z)[(cycleBotArc (dualIRScheme σ) z).length - 1]'
        (Nat.sub_lt (List.length_pos_of_ne_nil (cycleBotArc_ne_nil hzc)) Nat.one_pos), .c3) =
    ((cycleTopArc (dualIRScheme σ) z)[(cycleTopArc (dualIRScheme σ) z).length - 1]'
      (Nat.sub_lt (List.length_pos_of_ne_nil (cycleTopArc_ne_nil hzc)) Nat.one_pos), .c4) := by
  have hlastB : ((cycleTopArc (dualIRScheme σ) z)[(cycleTopArc (dualIRScheme σ) z).length - 1]'
      (Nat.sub_lt (List.length_pos_of_ne_nil (cycleTopArc_ne_nil hzc)) Nat.one_pos), IRSide.b) =
      cycleLastB (dualIRScheme σ) z :=
    Prod.ext (cycleTopArc_getElem_last hzc) (cycleLastB_snd hzc).symm
  have hrightE : ((cycleBotArc (dualIRScheme σ) z)[(cycleBotArc (dualIRScheme σ) z).length - 1]'
      (Nat.sub_lt (List.length_pos_of_ne_nil (cycleBotArc_ne_nil hzc)) Nat.one_pos), IRSide.e) =
      cycleRightE (dualIRScheme σ) z :=
    Prod.ext (cycleBotArc_getElem_last hzc) (cycleRightE_snd hzc).symm
  refine adjCorner_c3_of_symm_eq_e (Equiv.Perm.inv_eq_iff_eq.mpr ?_)
  rw [← dualIRScheme_apply_b, hlastB, ← cycleRightE_def, hrightE]

end DualCycleAdjacency

section NodalArrayConstruction
variable {𝒜 : Type*} [Fintype 𝒜]

private noncomputable def nodalArrayTopVal {σ : IRScheme 𝒜} {stat : Set 𝒜} {ν : 𝒜 → ℝ}
    (hspec : IsSpecialRotationalScheme σ stat) (hν : IsPositiveBreakSizes stat ν)
    (F : 𝒜 → PSL(2, ℝ)) (z : Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ)))
    (j off : ℕ) : PSL(2, ℝ) :=
  let as := cycleTopArc (dualIRScheme σ) z
  let k := dualCycleStationaryIdx hspec z
  let ω := dualCycleStationary hspec z
  if j < k then (chainComp F ((as.take k).drop (j + off)))⁻¹
  else
    chainComp F ((as.drop k).take (j - k + off)) *
      ProjectiveSpecialLinearGroup.scaleDiag (ν ω) (hν ω (dualCycleStationary_mem hspec z))

private noncomputable def nodalArrayAux {σ : IRScheme 𝒜} {stat : Set 𝒜} {ν : 𝒜 → ℝ}
    (hspec : IsSpecialRotationalScheme σ stat) (hν : IsPositiveBreakSizes stat ν)
    (F : 𝒜 → PSL(2, ℝ)) (α : 𝒜) : RectCorner → PSL(2, ℝ)
  | .c1 =>
    nodalArrayTopVal hspec hν F ⟦(α, .b)⟧ (arcIdx (cycleTopArc (dualIRScheme σ) ⟦(α, .b)⟧) α) 0
  | .c4 =>
    nodalArrayTopVal hspec hν F ⟦(α, .b)⟧ (arcIdx (cycleTopArc (dualIRScheme σ) ⟦(α, .b)⟧) α) 1
  | .c2 =>
    let bs := cycleBotArc (dualIRScheme σ) ⟦(α, .e)⟧
    chainComp F (bs.take (arcIdx bs α)) *
      (chainComp F
        ((cycleTopArc (dualIRScheme σ) ⟦(α, .e)⟧).take (dualCycleStationaryIdx hspec ⟦(α, .e)⟧)))⁻¹
  | .c3 =>
    let bs := cycleBotArc (dualIRScheme σ) ⟦(α, .e)⟧
    chainComp F (bs.take (arcIdx bs α + 1)) *
      (chainComp F
        ((cycleTopArc (dualIRScheme σ) ⟦(α, .e)⟧).take (dualCycleStationaryIdx hspec ⟦(α, .e)⟧)))⁻¹

/-- Total constructive nodal array `nodalArray σ stat ν F : 𝒜 → RectCorner → PSL(2, ℝ)` computing
all $8N$ corner functions from `F` along the cycles of `dualIRScheme σ` when `σ` is a rotational
scheme of special type and `ν` has positive break sizes on `stat` (and returning `1` otherwise). -/
noncomputable def nodalArray (σ : IRScheme 𝒜) (stat : Set 𝒜) (ν : 𝒜 → ℝ)
    (F : 𝒜 → PSL(2, ℝ)) : 𝒜 → RectCorner → PSL(2, ℝ) :=
  @dite _ (IsSpecialRotationalScheme σ stat ∧ IsPositiveBreakSizes stat ν)
    (Classical.propDecidable _) (fun h ↦ nodalArrayAux h.1 h.2 F) (fun _ _ _ ↦ 1)

section Evaluation
variable {σ : IRScheme 𝒜} {stat : Set 𝒜} {ν : 𝒜 → ℝ}

private lemma nodalArray_c1_of_mk_eq (hspec : IsSpecialRotationalScheme σ stat)
    (hν : IsPositiveBreakSizes stat ν) (F : 𝒜 → PSL(2, ℝ)) {α : 𝒜}
    {z : Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ))}
    (hz : Quotient.mk (Equiv.Perm.SameCycle.setoid (dualIRScheme σ)) (α, .b) = z) :
    nodalArray σ stat ν F α .c1 =
      nodalArrayTopVal hspec hν F z (arcIdx (cycleTopArc (dualIRScheme σ) z) α) 0 := by
  subst hz; rw [nodalArray, dite_eq_left ⟨hspec, hν⟩]; rfl

private lemma nodalArray_c4_of_mk_eq (hspec : IsSpecialRotationalScheme σ stat)
    (hν : IsPositiveBreakSizes stat ν) (F : 𝒜 → PSL(2, ℝ)) {α : 𝒜}
    {z : Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ))}
    (hz : Quotient.mk (Equiv.Perm.SameCycle.setoid (dualIRScheme σ)) (α, .b) = z) :
    nodalArray σ stat ν F α .c4 =
      nodalArrayTopVal hspec hν F z (arcIdx (cycleTopArc (dualIRScheme σ) z) α) 1 := by
  subst hz; rw [nodalArray, dite_eq_left ⟨hspec, hν⟩]; rfl

theorem nodalArray_of_not (F : 𝒜 → PSL(2, ℝ))
    (h : ¬ (IsSpecialRotationalScheme σ stat ∧ IsPositiveBreakSizes stat ν)) :
    nodalArray σ stat ν F = fun _ _ ↦ 1 := dite_eq_right h

/-- Evaluation of `nodalArray` at `.c1` along `cycleTopArc (dualIRScheme σ) z` for `j < k`. -/
theorem nodalArray_cycleTopArc_c1_of_lt (hspec : IsSpecialRotationalScheme σ stat)
    (hν : IsPositiveBreakSizes stat ν) (F : 𝒜 → PSL(2, ℝ))
    (z : Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ))) {j : ℕ}
    (hj : j < (cycleTopArc (dualIRScheme σ) z).length)
    (hjk : j < dualCycleStationaryIdx hspec z) :
    nodalArray σ stat ν F ((cycleTopArc (dualIRScheme σ) z)[j]) .c1 =
      (chainComp F
        (((cycleTopArc (dualIRScheme σ) z).take (dualCycleStationaryIdx hspec z)).drop j))⁻¹ := by
  rw [nodalArray_c1_of_mk_eq hspec hν F
      ((mem_cycleTopArc_iff (hspec.isTwoArcIRScheme_dual z)).mp (List.getElem_mem hj)),
    arcIdx_getElem (nodup_cycleTopArc (hspec.isTwoArcIRScheme_dual z)) hj,
    nodalArrayTopVal, ite_eq_left hjk, Nat.add_zero]

/-- Evaluation of `nodalArray` at `.c4` along `cycleTopArc (dualIRScheme σ) z` for `j < k`. -/
theorem nodalArray_cycleTopArc_c4_of_lt (hspec : IsSpecialRotationalScheme σ stat)
    (hν : IsPositiveBreakSizes stat ν) (F : 𝒜 → PSL(2, ℝ))
    (z : Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ))) {j : ℕ}
    (hj : j < (cycleTopArc (dualIRScheme σ) z).length)
    (hjk : j < dualCycleStationaryIdx hspec z) :
    nodalArray σ stat ν F ((cycleTopArc (dualIRScheme σ) z)[j]) .c4 =
      (chainComp F (((cycleTopArc (dualIRScheme σ) z).take
        (dualCycleStationaryIdx hspec z)).drop (j + 1)))⁻¹ := by
  rw [nodalArray_c4_of_mk_eq hspec hν F
      ((mem_cycleTopArc_iff (hspec.isTwoArcIRScheme_dual z)).mp (List.getElem_mem hj)),
    arcIdx_getElem (nodup_cycleTopArc (hspec.isTwoArcIRScheme_dual z)) hj,
    nodalArrayTopVal, ite_eq_left hjk]

/-- Evaluation of `nodalArray` at `.c1` along `cycleTopArc (dualIRScheme σ) z` for `k ≤ j`. -/
theorem nodalArray_cycleTopArc_c1_of_le (hspec : IsSpecialRotationalScheme σ stat)
    (hν : IsPositiveBreakSizes stat ν) (F : 𝒜 → PSL(2, ℝ))
    (z : Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ))) {j : ℕ}
    (hj : j < (cycleTopArc (dualIRScheme σ) z).length)
    (hkj : dualCycleStationaryIdx hspec z ≤ j) :
    nodalArray σ stat ν F ((cycleTopArc (dualIRScheme σ) z)[j]) .c1 =
      chainComp F (((cycleTopArc (dualIRScheme σ) z).drop
        (dualCycleStationaryIdx hspec z)).take (j - dualCycleStationaryIdx hspec z)) *
      ProjectiveSpecialLinearGroup.scaleDiag (ν (dualCycleStationary hspec z))
        (hν _ (dualCycleStationary_mem hspec z)) := by
  rw [nodalArray_c1_of_mk_eq hspec hν F
      ((mem_cycleTopArc_iff (hspec.isTwoArcIRScheme_dual z)).mp (List.getElem_mem hj)),
    arcIdx_getElem (nodup_cycleTopArc (hspec.isTwoArcIRScheme_dual z)) hj,
    nodalArrayTopVal, ite_eq_right (not_lt_of_ge hkj), Nat.add_zero]

/-- Evaluation of `nodalArray` at `.c4` along `cycleTopArc (dualIRScheme σ) z` for `k ≤ j`. -/
theorem nodalArray_cycleTopArc_c4_of_le (hspec : IsSpecialRotationalScheme σ stat)
    (hν : IsPositiveBreakSizes stat ν) (F : 𝒜 → PSL(2, ℝ))
    (z : Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ))) {j : ℕ}
    (hj : j < (cycleTopArc (dualIRScheme σ) z).length)
    (hkj : dualCycleStationaryIdx hspec z ≤ j) :
    nodalArray σ stat ν F ((cycleTopArc (dualIRScheme σ) z)[j]) .c4 =
      chainComp F (((cycleTopArc (dualIRScheme σ) z).drop
        (dualCycleStationaryIdx hspec z)).take (j - dualCycleStationaryIdx hspec z + 1)) *
      ProjectiveSpecialLinearGroup.scaleDiag (ν (dualCycleStationary hspec z))
        (hν _ (dualCycleStationary_mem hspec z)) := by
  rw [nodalArray_c4_of_mk_eq hspec hν F
      ((mem_cycleTopArc_iff (hspec.isTwoArcIRScheme_dual z)).mp (List.getElem_mem hj)),
    arcIdx_getElem (nodup_cycleTopArc (hspec.isTwoArcIRScheme_dual z)) hj,
    nodalArrayTopVal, ite_eq_right (not_lt_of_ge hkj)]

/-- Evaluation of `nodalArray` at `.c2` along `cycleBotArc (dualIRScheme σ) z`. -/
theorem nodalArray_cycleBotArc_c2 (hspec : IsSpecialRotationalScheme σ stat)
    (hν : IsPositiveBreakSizes stat ν) (F : 𝒜 → PSL(2, ℝ))
    (z : Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ))) {m : ℕ}
    (hm : m < (cycleBotArc (dualIRScheme σ) z).length) :
    nodalArray σ stat ν F ((cycleBotArc (dualIRScheme σ) z)[m]) .c2 =
      chainComp F ((cycleBotArc (dualIRScheme σ) z).take m) *
        (chainComp F
          ((cycleTopArc (dualIRScheme σ) z).take (dualCycleStationaryIdx hspec z)))⁻¹ := by
  have hz := (mem_cycleBotArc_iff (hspec.isTwoArcIRScheme_dual z)).mp (List.getElem_mem hm)
  rw [nodalArray, dite_eq_left ⟨hspec, hν⟩]; dsimp only [nodalArrayAux]
  rw [hz, arcIdx_getElem (nodup_cycleBotArc (hspec.isTwoArcIRScheme_dual z)) hm]

/-- Evaluation of `nodalArray` at `.c3` along `cycleBotArc (dualIRScheme σ) z`. -/
theorem nodalArray_cycleBotArc_c3 (hspec : IsSpecialRotationalScheme σ stat)
    (hν : IsPositiveBreakSizes stat ν) (F : 𝒜 → PSL(2, ℝ))
    (z : Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ))) {m : ℕ}
    (hm : m < (cycleBotArc (dualIRScheme σ) z).length) :
    nodalArray σ stat ν F ((cycleBotArc (dualIRScheme σ) z)[m]) .c3 =
      chainComp F ((cycleBotArc (dualIRScheme σ) z).take (m + 1)) *
        (chainComp F
          ((cycleTopArc (dualIRScheme σ) z).take (dualCycleStationaryIdx hspec z)))⁻¹ := by
  have hz := (mem_cycleBotArc_iff (hspec.isTwoArcIRScheme_dual z)).mp (List.getElem_mem hm)
  rw [nodalArray, dite_eq_left ⟨hspec, hν⟩]; dsimp only [nodalArrayAux]
  rw [hz, arcIdx_getElem (nodup_cycleBotArc (hspec.isTwoArcIRScheme_dual z)) hm]

end Evaluation

end NodalArrayConstruction

end Papers.arxiv_2609_40261

end
