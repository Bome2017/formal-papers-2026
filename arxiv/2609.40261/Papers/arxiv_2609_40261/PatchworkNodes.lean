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

public import PaperLib.Dynamics.Interval.Rearrangement.TwoArc

/-!
# Endpoint Node Types and Rectangle Corner Adjacency for Patchwork Surfaces

This module formalizes the combinatorial classification of interval endpoints (nodes) of an
interval rearrangement ensemble (IRE) scheme $\sigma$ into four nodal types (`L`, `MB`, `R`, `ME`),
their behavior under scheme duality $\sigma^*$, their bijections with cycles of $\sigma$ and
$\sigma^*$ on two-arc and rotational schemes, the four corners (`c1`, `c2`, `c3`, `c4`) of each
rectangular patch $R_\alpha$, and the involutive corner-adjacency pairing `adjCorner` identifying
the two rectangle corners that meet at each node.

## Main declarations

- **Node types (`L`, `MB`, `R`, `ME`)**: `Papers.arxiv_2609_40261.IRNodeType`,
  `Papers.arxiv_2609_40261.IRNodeType.dual`, `Papers.arxiv_2609_40261.card_irNodeType`,
  `Papers.arxiv_2609_40261.irNodeType`, `Papers.arxiv_2609_40261.irNodeType_dualIRScheme`,
  `Papers.arxiv_2609_40261.irNodeType_b_eq_L_iff_eq_cycleFirstB`,
  `Papers.arxiv_2609_40261.irNodeType_b_eq_MB_iff_ne_cycleFirstB`,
  `Papers.arxiv_2609_40261.irNodeType_e_eq_R_iff_eq_cycleRightE`,
  `Papers.arxiv_2609_40261.irNodeType_e_eq_ME_iff_ne_cycleRightE`,
  `Papers.arxiv_2609_40261.irNodeLEquivCycle`, `Papers.arxiv_2609_40261.irNodeREquivCycle`,
  `Papers.arxiv_2609_40261.irNodeMBEquivDualCycle`,
  `Papers.arxiv_2609_40261.irNodeMEEquivDualCycle`,
  `Papers.arxiv_2609_40261.card_filter_irNodeType_eq_L`,
  `Papers.arxiv_2609_40261.card_filter_irNodeType_eq_R`,
  `Papers.arxiv_2609_40261.card_filter_irNodeType_eq_MB`,
  `Papers.arxiv_2609_40261.card_filter_irNodeType_eq_ME`,
  `Papers.arxiv_2609_40261.card_filter_irNodeType_eq_of_rotational`.
- **Rectangle corners and adjacency involution**: `Papers.arxiv_2609_40261.RectCorner`,
  `Papers.arxiv_2609_40261.RectCorner.dual`, `Papers.arxiv_2609_40261.card_rectCorner`,
  `Papers.arxiv_2609_40261.nodeOfCorner`, `Papers.arxiv_2609_40261.adjCorner`,
  `Papers.arxiv_2609_40261.adjCorner_adjCorner`, `Papers.arxiv_2609_40261.adjCorner_involutive`,
  `Papers.arxiv_2609_40261.adjCorner_ne_self`, `Papers.arxiv_2609_40261.nodeOfCorner_adjCorner`,
  `Papers.arxiv_2609_40261.adjCorner_dualIRScheme`,
  `Papers.arxiv_2609_40261.nodeOfCorner_eq_iff`,
  `Papers.arxiv_2609_40261.card_filter_nodeOfCorner_eq`.

## Source correspondence

Corresponds to Section 4.1 (`\label{subsect:patchwork_surface}`, `LF_eng.tex:644--685`), Section 4.2
(`LF_eng.tex:692--695`), and Section 4.3 (`\label{subsect:dual_surface}`, `LF_eng.tex:851--861`) of
`LF_eng.tex` (`arXiv:2609.40261`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_40261

open Dynamics

/-! ### 1. Endpoint and node types -/

section NodeTypes

/-- The four endpoint (node) types of an interval rearrangement scheme: left (`L`), middle
beginning (`MB`), right (`R`), and middle ending (`ME`). -/
inductive IRNodeType : Type
  | L | MB | R | ME
  deriving DecidableEq, Repr

/-- `Fintype` instance on `IRNodeType`. -/
instance instFintypeIRNodeType : Fintype IRNodeType where
  elems := {.L, .MB, .R, .ME}
  complete t := by cases t <;> simp

/-- There are exactly four endpoint node types. -/
@[simp] theorem card_irNodeType : Fintype.card IRNodeType = 4 := rfl

namespace IRNodeType

/-- Duality involution on node types, exchanging `L ↔ MB` and `R ↔ ME`. -/
@[expose] def dual : IRNodeType → IRNodeType
  | L => MB | MB => L | R => ME | ME => R

theorem dual_def (t : IRNodeType) :
    t.dual = match t with | L => MB | MB => L | R => ME | ME => R := rfl
@[simp] theorem dual_L : dual L = MB := rfl
@[simp] theorem dual_MB : dual MB = L := rfl
@[simp] theorem dual_R : dual R = ME := rfl
@[simp] theorem dual_ME : dual ME = R := rfl

/-- Applying `IRNodeType.dual` twice returns the original node type. -/
@[simp] theorem dual_dual (t : IRNodeType) : t.dual.dual = t := by cases t <;> rfl

/-- `IRNodeType.dual` is involutive. -/
theorem dual_involutive : Function.Involutive dual := dual_dual

@[simp] theorem dual_ne_self (t : IRNodeType) : t.dual ≠ t := by cases t <;> decide
@[simp] theorem dual_eq_iff {t₁ t₂ : IRNodeType} : t₁.dual = t₂.dual ↔ t₁ = t₂ :=
  dual_involutive.injective.eq_iff

end IRNodeType

/-- Node type of a label `l` under an IRE scheme `σ`: `(α, .b)` has type `L` when `σ⁻¹ (α, .b)` is
an ending label and `MB` when it is a beginning label; `(α, .e)` has type `R` when `σ⁻¹ (α, .e)` is
a beginning label and `ME` when it is an ending label. -/
@[expose] def irNodeType {𝒜 : Type*} (σ : IRScheme 𝒜) (l : IRLabel 𝒜) : IRNodeType :=
  match l with
  | (α, .b) => if (σ⁻¹ (α, .b)).2 = .e then .L else .MB
  | (α, .e) => if (σ⁻¹ (α, .e)).2 = .b then .R else .ME

theorem irNodeType_def {𝒜 : Type*} (σ : IRScheme 𝒜) (l : IRLabel 𝒜) :
    irNodeType σ l = match l with
      | (α, .b) => if (σ⁻¹ (α, .b)).2 = .e then .L else .MB
      | (α, .e) => if (σ⁻¹ (α, .e)).2 = .b then .R else .ME := rfl
theorem irNodeType_b {𝒜 : Type*} (σ : IRScheme 𝒜) (α : 𝒜) :
    irNodeType σ (α, .b) = if (σ⁻¹ (α, .b)).2 = .e then .L else .MB := rfl
theorem irNodeType_e {𝒜 : Type*} (σ : IRScheme 𝒜) (α : 𝒜) :
    irNodeType σ (α, .e) = if (σ⁻¹ (α, .e)).2 = .b then .R else .ME := rfl

/-- Duality of IRE schemes acts on node types via `IRNodeType.dual`. -/
@[simp] theorem irNodeType_dualIRScheme {𝒜 : Type*} (σ : IRScheme 𝒜) (l : IRLabel 𝒜) :
    irNodeType (dualIRScheme σ) l = (irNodeType σ l).dual := by
  rcases l with ⟨α, s⟩; cases s
  · rw [irNodeType_b, irNodeType_b, symm_dualIRScheme_apply]
    cases (σ⁻¹ (α, .b)).2 <;> simp
  · rw [irNodeType_e, irNodeType_e, symm_dualIRScheme_apply]
    cases (σ⁻¹ (α, .e)).2 <;> simp

@[simp] theorem irNodeType_b_eq_L_iff {𝒜 : Type*} (σ : IRScheme 𝒜) (α : 𝒜) :
    irNodeType σ (α, .b) = .L ↔ (σ⁻¹ (α, .b)).2 = .e := by
  rw [irNodeType_b]; cases (σ⁻¹ (α, .b)).2 <;> simp
@[simp] theorem irNodeType_b_eq_MB_iff {𝒜 : Type*} (σ : IRScheme 𝒜) (α : 𝒜) :
    irNodeType σ (α, .b) = .MB ↔ (σ⁻¹ (α, .b)).2 = .b := by
  rw [irNodeType_b]; cases (σ⁻¹ (α, .b)).2 <;> simp
@[simp] theorem irNodeType_e_eq_R_iff {𝒜 : Type*} (σ : IRScheme 𝒜) (α : 𝒜) :
    irNodeType σ (α, .e) = .R ↔ (σ⁻¹ (α, .e)).2 = .b := by
  rw [irNodeType_e]; cases (σ⁻¹ (α, .e)).2 <;> simp
@[simp] theorem irNodeType_e_eq_ME_iff {𝒜 : Type*} (σ : IRScheme 𝒜) (α : 𝒜) :
    irNodeType σ (α, .e) = .ME ↔ (σ⁻¹ (α, .e)).2 = .e := by
  rw [irNodeType_e]; cases (σ⁻¹ (α, .e)).2 <;> simp

/-- Beginning labels never have node type `R`. -/
theorem irNodeType_b_ne_R {𝒜 : Type*} (σ : IRScheme 𝒜) (α : 𝒜) :
    irNodeType σ (α, .b) ≠ .R := by rw [irNodeType_b]; split_ifs <;> decide
/-- Beginning labels never have node type `ME`. -/
theorem irNodeType_b_ne_ME {𝒜 : Type*} (σ : IRScheme 𝒜) (α : 𝒜) :
    irNodeType σ (α, .b) ≠ .ME := by rw [irNodeType_b]; split_ifs <;> decide
/-- Ending labels never have node type `L`. -/
theorem irNodeType_e_ne_L {𝒜 : Type*} (σ : IRScheme 𝒜) (α : 𝒜) :
    irNodeType σ (α, .e) ≠ .L := by rw [irNodeType_e]; split_ifs <;> decide
/-- Ending labels never have node type `MB`. -/
theorem irNodeType_e_ne_MB {𝒜 : Type*} (σ : IRScheme 𝒜) (α : 𝒜) :
    irNodeType σ (α, .e) ≠ .MB := by rw [irNodeType_e]; split_ifs <;> decide

/-- A beginning label `(α, .b)` has type `L` in a two-arc scheme over a finite alphabet if and only
if it is the canonical leftmost beginning label `cycleFirstB` of its cycle. -/
theorem irNodeType_b_eq_L_iff_eq_cycleFirstB {𝒜 : Type*} [Finite 𝒜] {σ : IRScheme 𝒜}
    (htwo : IsTwoArcIRScheme σ) (α : 𝒜) :
    irNodeType σ (α, .b) = .L ↔
      (α, .b) = cycleFirstB σ (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .b)) := by
  rw [irNodeType_b_eq_L_iff]
  set c := Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .b)
  have hc := htwo c
  exact ⟨fun he ↦ (cycleFirstB_eq hc rfl rfl he).symm,
    fun h ↦ by rw [h]; exact symm_cycleFirstB_snd hc⟩

/-- A beginning label `(α, .b)` has type `MB` in a two-arc scheme over a finite alphabet if and only
if it is an interior beginning label, i.e., distinct from `cycleFirstB` of its cycle. -/
theorem irNodeType_b_eq_MB_iff_ne_cycleFirstB {𝒜 : Type*} [Finite 𝒜] {σ : IRScheme 𝒜}
    (htwo : IsTwoArcIRScheme σ) (α : 𝒜) :
    irNodeType σ (α, .b) = .MB ↔
      (α, .b) ≠ cycleFirstB σ (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .b)) := by
  rw [ne_eq, ← irNodeType_b_eq_L_iff_eq_cycleFirstB htwo α, irNodeType_b]
  split_ifs <;> decide

/-- An ending label `(α, .e)` has type `R` in a two-arc scheme if and only if it is the canonical
rightmost ending label `cycleRightE` of its cycle. -/
theorem irNodeType_e_eq_R_iff_eq_cycleRightE {𝒜 : Type*} {σ : IRScheme 𝒜}
    (htwo : IsTwoArcIRScheme σ) (α : 𝒜) :
    irNodeType σ (α, .e) = .R ↔
      (α, .e) = cycleRightE σ (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .e)) := by
  rw [irNodeType_e_eq_R_iff]
  set c := Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .e)
  have hc := htwo c
  refine ⟨fun hb ↦ ?_, fun h ↦ by rw [h, symm_cycleRightE]; exact cycleLastB_snd hc⟩
  have humk : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (σ⁻¹ (α, .e)) = c :=
    Quotient.sound ⟨1, by simp⟩
  have hlast : cycleLastB σ c = σ⁻¹ (α, .e) := cycleLastB_eq hc humk hb (by simp)
  rw [cycleRightE_def, hlast]; exact (σ.apply_symm_apply (α, .e)).symm

/-- An ending label `(α, .e)` has type `ME` in a two-arc scheme if and only if it is an interior
ending label, i.e., distinct from `cycleRightE` of its cycle. -/
theorem irNodeType_e_eq_ME_iff_ne_cycleRightE {𝒜 : Type*} {σ : IRScheme 𝒜}
    (htwo : IsTwoArcIRScheme σ) (α : 𝒜) :
    irNodeType σ (α, .e) = .ME ↔
      (α, .e) ≠ cycleRightE σ (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .e)) := by
  rw [ne_eq, ← irNodeType_e_eq_R_iff_eq_cycleRightE htwo α, irNodeType_e]
  split_ifs <;> decide

/-- On any two-arc cycle over a finite alphabet, `cycleFirstB σ c` has node type `L`. -/
theorem irNodeType_cycleFirstB {𝒜 : Type*} [Finite 𝒜] {σ : IRScheme 𝒜}
    {c : Quotient (Equiv.Perm.SameCycle.setoid σ)} (hc : IsTwoArcIRCycle σ c) :
    irNodeType σ (cycleFirstB σ c) = .L := by
  have hpair : cycleFirstB σ c = ((cycleFirstB σ c).1, .b) := Prod.ext rfl (cycleFirstB_snd hc)
  rw [hpair, irNodeType_b_eq_L_iff]; simpa [← hpair] using symm_cycleFirstB_snd hc

/-- On any two-arc cycle, `cycleRightE σ c` has node type `R`. -/
theorem irNodeType_cycleRightE {𝒜 : Type*} {σ : IRScheme 𝒜}
    {c : Quotient (Equiv.Perm.SameCycle.setoid σ)} (hc : IsTwoArcIRCycle σ c) :
    irNodeType σ (cycleRightE σ c) = .R := by
  have hpair : cycleRightE σ c = ((cycleRightE σ c).1, .e) := Prod.ext rfl (cycleRightE_snd hc)
  rw [hpair, irNodeType_e_eq_R_iff]; simpa [← hpair, symm_cycleRightE] using cycleLastB_snd hc

/-- Bijection between nodes of type `L` and the cycles of a two-arc IRE scheme. -/
@[expose] noncomputable def irNodeLEquivCycle {𝒜 : Type*} [Finite 𝒜] {σ : IRScheme 𝒜}
    (htwo : IsTwoArcIRScheme σ) :
    { l : IRLabel 𝒜 // irNodeType σ l = .L } ≃ Quotient (Equiv.Perm.SameCycle.setoid σ) where
  toFun l := Quotient.mk (Equiv.Perm.SameCycle.setoid σ) l.1
  invFun c := ⟨cycleFirstB σ c, irNodeType_cycleFirstB (htwo c)⟩
  left_inv := by
    rintro ⟨⟨α, s⟩, hs⟩; cases s
    · exact Subtype.ext ((irNodeType_b_eq_L_iff_eq_cycleFirstB htwo α).mp hs).symm
    · exact absurd hs (irNodeType_e_ne_L σ α)
  right_inv c := cycleFirstB_mk (htwo c)

@[simp] theorem irNodeLEquivCycle_apply {𝒜 : Type*} [Finite 𝒜] {σ : IRScheme 𝒜}
    (htwo : IsTwoArcIRScheme σ) (l : { l : IRLabel 𝒜 // irNodeType σ l = .L }) :
    irNodeLEquivCycle htwo l = Quotient.mk (Equiv.Perm.SameCycle.setoid σ) l.1 := rfl
@[simp] theorem irNodeLEquivCycle_symm_apply {𝒜 : Type*} [Finite 𝒜] {σ : IRScheme 𝒜}
    (htwo : IsTwoArcIRScheme σ) (c : Quotient (Equiv.Perm.SameCycle.setoid σ)) :
    ((irNodeLEquivCycle htwo).symm c).1 = cycleFirstB σ c := rfl

/-- Bijection between nodes of type `R` and the cycles of a two-arc IRE scheme. -/
@[expose] noncomputable def irNodeREquivCycle {𝒜 : Type*} {σ : IRScheme 𝒜}
    (htwo : IsTwoArcIRScheme σ) :
    { l : IRLabel 𝒜 // irNodeType σ l = .R } ≃ Quotient (Equiv.Perm.SameCycle.setoid σ) where
  toFun l := Quotient.mk (Equiv.Perm.SameCycle.setoid σ) l.1
  invFun c := ⟨cycleRightE σ c, irNodeType_cycleRightE (htwo c)⟩
  left_inv := by
    rintro ⟨⟨α, s⟩, hs⟩; cases s
    · exact absurd hs (irNodeType_b_ne_R σ α)
    · exact Subtype.ext ((irNodeType_e_eq_R_iff_eq_cycleRightE htwo α).mp hs).symm
  right_inv c := cycleRightE_mk (htwo c)

@[simp] theorem irNodeREquivCycle_apply {𝒜 : Type*} {σ : IRScheme 𝒜}
    (htwo : IsTwoArcIRScheme σ) (l : { l : IRLabel 𝒜 // irNodeType σ l = .R }) :
    irNodeREquivCycle htwo l = Quotient.mk (Equiv.Perm.SameCycle.setoid σ) l.1 := rfl
@[simp] theorem irNodeREquivCycle_symm_apply {𝒜 : Type*} {σ : IRScheme 𝒜}
    (htwo : IsTwoArcIRScheme σ) (c : Quotient (Equiv.Perm.SameCycle.setoid σ)) :
    ((irNodeREquivCycle htwo).symm c).1 = cycleRightE σ c := rfl

/-- Bijection between nodes of type `MB` and the cycles of the dual scheme `dualIRScheme σ`. -/
@[expose] noncomputable def irNodeMBEquivDualCycle {𝒜 : Type*} [Finite 𝒜] {σ : IRScheme 𝒜}
    (htwoDual : IsTwoArcIRScheme (dualIRScheme σ)) :
    { l : IRLabel 𝒜 // irNodeType σ l = .MB } ≃
      Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ)) :=
  (Equiv.subtypeEquivRight fun l ↦ by
    rw [irNodeType_dualIRScheme]; cases irNodeType σ l <;> simp).trans (irNodeLEquivCycle htwoDual)

@[simp] theorem irNodeMBEquivDualCycle_apply {𝒜 : Type*} [Finite 𝒜] {σ : IRScheme 𝒜}
    (htwoDual : IsTwoArcIRScheme (dualIRScheme σ))
    (l : { l : IRLabel 𝒜 // irNodeType σ l = .MB }) :
    irNodeMBEquivDualCycle htwoDual l =
      Quotient.mk (Equiv.Perm.SameCycle.setoid (dualIRScheme σ)) l.1 := rfl

/-- Bijection between nodes of type `ME` and the cycles of the dual scheme `dualIRScheme σ`. -/
@[expose] noncomputable def irNodeMEEquivDualCycle {𝒜 : Type*} {σ : IRScheme 𝒜}
    (htwoDual : IsTwoArcIRScheme (dualIRScheme σ)) :
    { l : IRLabel 𝒜 // irNodeType σ l = .ME } ≃
      Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ)) :=
  (Equiv.subtypeEquivRight fun l ↦ by
    rw [irNodeType_dualIRScheme]; cases irNodeType σ l <;> simp).trans (irNodeREquivCycle htwoDual)

@[simp] theorem irNodeMEEquivDualCycle_apply {𝒜 : Type*} {σ : IRScheme 𝒜}
    (htwoDual : IsTwoArcIRScheme (dualIRScheme σ))
    (l : { l : IRLabel 𝒜 // irNodeType σ l = .ME }) :
    irNodeMEEquivDualCycle htwoDual l =
      Quotient.mk (Equiv.Perm.SameCycle.setoid (dualIRScheme σ)) l.1 := rfl

section NodeCounts
variable {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜]

/-- Number of nodes of type `L` equals the number of cycles of `σ`. -/
theorem card_filter_irNodeType_eq_L {σ : IRScheme 𝒜} (htwo : IsTwoArcIRScheme σ) :
    (Finset.univ.filter fun l : IRLabel 𝒜 ↦ irNodeType σ l = .L).card =
      Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) := by
  rw [← Fintype.card_subtype]; exact Fintype.card_congr (irNodeLEquivCycle htwo)
/-- Number of nodes of type `R` equals the number of cycles of `σ`. -/
theorem card_filter_irNodeType_eq_R {σ : IRScheme 𝒜} (htwo : IsTwoArcIRScheme σ) :
    (Finset.univ.filter fun l : IRLabel 𝒜 ↦ irNodeType σ l = .R).card =
      Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) := by
  rw [← Fintype.card_subtype]; exact Fintype.card_congr (irNodeREquivCycle htwo)
/-- Number of nodes of type `MB` equals the number of cycles of `dualIRScheme σ`. -/
theorem card_filter_irNodeType_eq_MB {σ : IRScheme 𝒜}
    (htwoDual : IsTwoArcIRScheme (dualIRScheme σ)) :
    (Finset.univ.filter fun l : IRLabel 𝒜 ↦ irNodeType σ l = .MB).card =
      Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ))) := by
  rw [← Fintype.card_subtype]; exact Fintype.card_congr (irNodeMBEquivDualCycle htwoDual)
/-- Number of nodes of type `ME` equals the number of cycles of `dualIRScheme σ`. -/
theorem card_filter_irNodeType_eq_ME {σ : IRScheme 𝒜}
    (htwoDual : IsTwoArcIRScheme (dualIRScheme σ)) :
    (Finset.univ.filter fun l : IRLabel 𝒜 ↦ irNodeType σ l = .ME).card =
      Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ))) := by
  rw [← Fintype.card_subtype]; exact Fintype.card_congr (irNodeMEEquivDualCycle htwoDual)

/-- When `σ` is rotational and both `σ` and `dualIRScheme σ` have `N` cycles, there are exactly `N`
nodes of each of the four types `L`, `MB`, `R`, `ME`. -/
theorem card_filter_irNodeType_eq_of_rotational {σ : IRScheme 𝒜}
    (hrot : IsRotationalIRScheme σ) {N : ℕ}
    (hc : Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) = N)
    (hcDual : Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme σ))) = N)
    (t : IRNodeType) :
    (Finset.univ.filter fun l : IRLabel 𝒜 ↦ irNodeType σ l = t).card = N := by
  rw [isRotationalIRScheme_iff, isIETScheme_iff, isIETScheme_iff] at hrot
  cases t <;> [rw [card_filter_irNodeType_eq_L hrot.1.2, hc];
    rw [card_filter_irNodeType_eq_MB hrot.2.2, hcDual];
    rw [card_filter_irNodeType_eq_R hrot.1.2, hc];
    rw [card_filter_irNodeType_eq_ME hrot.2.2, hcDual]]
end NodeCounts

end NodeTypes

/-! ### 2. Rectangle corners and adjacent corner involution -/

section Corners

/-- The four corners of a rectangular patch $R_\alpha$: `c1` (lower-left, $p = 1$), `c2`
(lower-right, $p = 2$), `c3` (upper-right, $p = 3$), and `c4` (upper-left, $p = 4$). -/
inductive RectCorner : Type
  | c1 | c2 | c3 | c4
  deriving DecidableEq, Repr

/-- `Fintype` instance on `RectCorner`. -/
instance instFintypeRectCorner : Fintype RectCorner where
  elems := {.c1, .c2, .c3, .c4}
  complete p := by cases p <;> simp

/-- Every rectangular patch has exactly four corners. -/
@[simp] theorem card_rectCorner : Fintype.card RectCorner = 4 := rfl

namespace RectCorner

/-- Reflection across the identity diagonal $y = u$ on rectangle corners, fixing `c1` and `c3` and
swapping `c2 ↔ c4`. -/
@[expose] def dual : RectCorner → RectCorner
  | c1 => c1 | c2 => c4 | c3 => c3 | c4 => c2

theorem dual_def (p : RectCorner) :
    p.dual = match p with | c1 => c1 | c2 => c4 | c3 => c3 | c4 => c2 := rfl
@[simp] theorem dual_c1 : dual c1 = c1 := rfl
@[simp] theorem dual_c2 : dual c2 = c4 := rfl
@[simp] theorem dual_c3 : dual c3 = c3 := rfl
@[simp] theorem dual_c4 : dual c4 = c2 := rfl

/-- Applying `RectCorner.dual` twice returns the original corner. -/
@[simp] theorem dual_dual (p : RectCorner) : p.dual.dual = p := by cases p <;> rfl

/-- `RectCorner.dual` is involutive. -/
theorem dual_involutive : Function.Involutive dual := dual_dual

@[simp] theorem dual_eq_iff {p₁ p₂ : RectCorner} : p₁.dual = p₂.dual ↔ p₁ = p₂ :=
  dual_involutive.injective.eq_iff

end RectCorner

/-- The node label in `IRLabel 𝒜` located at rectangle corner `k = (α, p)`. -/
@[expose] def nodeOfCorner {𝒜 : Type*} (σ : IRScheme 𝒜) (k : 𝒜 × RectCorner) : IRLabel 𝒜 :=
  match k with
  | (α, .c1) => (α, .b) | (α, .c2) => σ (α, .b) | (α, .c3) => (α, .e) | (α, .c4) => σ (α, .e)

theorem nodeOfCorner_def {𝒜 : Type*} (σ : IRScheme 𝒜) (k : 𝒜 × RectCorner) :
    nodeOfCorner σ k = match k with
      | (α, .c1) => (α, .b) | (α, .c2) => σ (α, .b)
      | (α, .c3) => (α, .e) | (α, .c4) => σ (α, .e) := rfl
@[simp] theorem nodeOfCorner_c1 {𝒜 : Type*} (σ : IRScheme 𝒜) (α : 𝒜) :
    nodeOfCorner σ (α, .c1) = (α, .b) := rfl
@[simp] theorem nodeOfCorner_c2 {𝒜 : Type*} (σ : IRScheme 𝒜) (α : 𝒜) :
    nodeOfCorner σ (α, .c2) = σ (α, .b) := rfl
@[simp] theorem nodeOfCorner_c3 {𝒜 : Type*} (σ : IRScheme 𝒜) (α : 𝒜) :
    nodeOfCorner σ (α, .c3) = (α, .e) := rfl
@[simp] theorem nodeOfCorner_c4 {𝒜 : Type*} (σ : IRScheme 𝒜) (α : 𝒜) :
    nodeOfCorner σ (α, .c4) = σ (α, .e) := rfl

/-- Passing to the dual scheme preserves node labels when corners are reflected via
`RectCorner.dual`. -/
@[simp] theorem nodeOfCorner_dualIRScheme {𝒜 : Type*} (σ : IRScheme 𝒜) (α : 𝒜)
    (p : RectCorner) :
    nodeOfCorner (dualIRScheme σ) (α, p.dual) = nodeOfCorner σ (α, p) := by
  cases p <;> simp

/-- The adjacent corner involution pairing the two rectangle corners that meet at each node:
at `(α, .b)` of type `L` (`σ⁻¹ (α, .b) = (β, .e)`), `(α, .c1)` meets `(β, .c4)`;
at `(α, .b)` of type `MB` (`σ⁻¹ (α, .b) = (β, .b)`), `(α, .c1)` meets `(β, .c2)`;
at `(α, .e)` of type `R` (`σ⁻¹ (α, .e) = (β, .b)`), `(α, .c3)` meets `(β, .c2)`;
at `(α, .e)` of type `ME` (`σ⁻¹ (α, .e) = (β, .e)`), `(α, .c3)` meets `(β, .c4)`. -/
@[expose] def adjCorner {𝒜 : Type*} (σ : IRScheme 𝒜) (k : 𝒜 × RectCorner) : 𝒜 × RectCorner :=
  match k with
  | (α, .c1) => match σ⁻¹ (α, .b) with | (β, .e) => (β, .c4) | (β, .b) => (β, .c2)
  | (α, .c3) => match σ⁻¹ (α, .e) with | (β, .b) => (β, .c2) | (β, .e) => (β, .c4)
  | (α, .c2) => match σ (α, .b) with | (γ, .b) => (γ, .c1) | (γ, .e) => (γ, .c3)
  | (α, .c4) => match σ (α, .e) with | (γ, .b) => (γ, .c1) | (γ, .e) => (γ, .c3)

theorem adjCorner_def {𝒜 : Type*} (σ : IRScheme 𝒜) (k : 𝒜 × RectCorner) :
    adjCorner σ k = match k with
      | (α, .c1) => match σ⁻¹ (α, .b) with | (β, .e) => (β, .c4) | (β, .b) => (β, .c2)
      | (α, .c3) => match σ⁻¹ (α, .e) with | (β, .b) => (β, .c2) | (β, .e) => (β, .c4)
      | (α, .c2) => match σ (α, .b) with | (γ, .b) => (γ, .c1) | (γ, .e) => (γ, .c3)
      | (α, .c4) => match σ (α, .e) with | (γ, .b) => (γ, .c1) | (γ, .e) => (γ, .c3) := rfl
theorem adjCorner_c1 {𝒜 : Type*} (σ : IRScheme 𝒜) (α : 𝒜) :
    adjCorner σ (α, .c1) =
      match σ⁻¹ (α, .b) with | (β, .e) => (β, .c4) | (β, .b) => (β, .c2) := rfl
theorem adjCorner_c2 {𝒜 : Type*} (σ : IRScheme 𝒜) (α : 𝒜) :
    adjCorner σ (α, .c2) =
      match σ (α, .b) with | (γ, .b) => (γ, .c1) | (γ, .e) => (γ, .c3) := rfl
theorem adjCorner_c3 {𝒜 : Type*} (σ : IRScheme 𝒜) (α : 𝒜) :
    adjCorner σ (α, .c3) =
      match σ⁻¹ (α, .e) with | (β, .b) => (β, .c2) | (β, .e) => (β, .c4) := rfl
theorem adjCorner_c4 {𝒜 : Type*} (σ : IRScheme 𝒜) (α : 𝒜) :
    adjCorner σ (α, .c4) =
      match σ (α, .e) with | (γ, .b) => (γ, .c1) | (γ, .e) => (γ, .c3) := rfl

/-- At a node `(α, .b)` of type `L` (`σ⁻¹ (α, .b) = (β, .e)`), `(α, .c1)` meets `(β, .c4)`. -/
theorem adjCorner_c1_of_symm_eq_e {𝒜 : Type*} {σ : IRScheme 𝒜} {α β : 𝒜}
    (h : σ⁻¹ (α, .b) = (β, .e)) : adjCorner σ (α, .c1) = (β, .c4) := by rw [adjCorner_c1, h]
/-- At a node `(α, .b)` of type `MB` (`σ⁻¹ (α, .b) = (β, .b)`), `(α, .c1)` meets `(β, .c2)`. -/
theorem adjCorner_c1_of_symm_eq_b {𝒜 : Type*} {σ : IRScheme 𝒜} {α β : 𝒜}
    (h : σ⁻¹ (α, .b) = (β, .b)) : adjCorner σ (α, .c1) = (β, .c2) := by rw [adjCorner_c1, h]
/-- When `σ (α, .b) = (γ, .b)`, the lower-right corner `(α, .c2)` meets `(γ, .c1)`. -/
theorem adjCorner_c2_of_apply_eq_b {𝒜 : Type*} {σ : IRScheme 𝒜} {α γ : 𝒜}
    (h : σ (α, .b) = (γ, .b)) : adjCorner σ (α, .c2) = (γ, .c1) := by rw [adjCorner_c2, h]
/-- When `σ (α, .b) = (γ, .e)`, the lower-right corner `(α, .c2)` meets `(γ, .c3)`. -/
theorem adjCorner_c2_of_apply_eq_e {𝒜 : Type*} {σ : IRScheme 𝒜} {α γ : 𝒜}
    (h : σ (α, .b) = (γ, .e)) : adjCorner σ (α, .c2) = (γ, .c3) := by rw [adjCorner_c2, h]
/-- At a node `(α, .e)` of type `R` (`σ⁻¹ (α, .e) = (β, .b)`), `(α, .c3)` meets `(β, .c2)`. -/
theorem adjCorner_c3_of_symm_eq_b {𝒜 : Type*} {σ : IRScheme 𝒜} {α β : 𝒜}
    (h : σ⁻¹ (α, .e) = (β, .b)) : adjCorner σ (α, .c3) = (β, .c2) := by rw [adjCorner_c3, h]
/-- At a node `(α, .e)` of type `ME` (`σ⁻¹ (α, .e) = (β, .e)`), `(α, .c3)` meets `(β, .c4)`. -/
theorem adjCorner_c3_of_symm_eq_e {𝒜 : Type*} {σ : IRScheme 𝒜} {α β : 𝒜}
    (h : σ⁻¹ (α, .e) = (β, .e)) : adjCorner σ (α, .c3) = (β, .c4) := by rw [adjCorner_c3, h]
/-- When `σ (α, .e) = (γ, .b)`, the upper-left corner `(α, .c4)` meets `(γ, .c1)`. -/
theorem adjCorner_c4_of_apply_eq_b {𝒜 : Type*} {σ : IRScheme 𝒜} {α γ : 𝒜}
    (h : σ (α, .e) = (γ, .b)) : adjCorner σ (α, .c4) = (γ, .c1) := by rw [adjCorner_c4, h]
/-- When `σ (α, .e) = (γ, .e)`, the upper-left corner `(α, .c4)` meets `(γ, .c3)`. -/
theorem adjCorner_c4_of_apply_eq_e {𝒜 : Type*} {σ : IRScheme 𝒜} {α γ : 𝒜}
    (h : σ (α, .e) = (γ, .e)) : adjCorner σ (α, .c4) = (γ, .c3) := by rw [adjCorner_c4, h]

/-- `adjCorner σ` is an involution on `𝒜 × RectCorner`. -/
@[simp] theorem adjCorner_adjCorner {𝒜 : Type*} (σ : IRScheme 𝒜) (k : 𝒜 × RectCorner) :
    adjCorner σ (adjCorner σ k) = k := by
  rcases k with ⟨α, p⟩; cases p
  · rcases h : σ⁻¹ (α, .b) with ⟨β, s⟩
    have h' : σ (β, s) = (α, .b) := (Equiv.Perm.inv_eq_iff_eq.mp h).symm
    rw [adjCorner_c1, h]; cases s <;> [rw [adjCorner_c2]; rw [adjCorner_c4]] <;> rw [h']
  · rcases h : σ (α, .b) with ⟨γ, s⟩
    have h' : σ⁻¹ (γ, s) = (α, .b) := Equiv.Perm.inv_eq_iff_eq.mpr h.symm
    rw [adjCorner_c2, h]; cases s <;> [rw [adjCorner_c1]; rw [adjCorner_c3]] <;> rw [h']
  · rcases h : σ⁻¹ (α, .e) with ⟨β, s⟩
    have h' : σ (β, s) = (α, .e) := (Equiv.Perm.inv_eq_iff_eq.mp h).symm
    rw [adjCorner_c3, h]; cases s <;> [rw [adjCorner_c2]; rw [adjCorner_c4]] <;> rw [h']
  · rcases h : σ (α, .e) with ⟨γ, s⟩
    have h' : σ⁻¹ (γ, s) = (α, .e) := Equiv.Perm.inv_eq_iff_eq.mpr h.symm
    rw [adjCorner_c4, h]; cases s <;> [rw [adjCorner_c1]; rw [adjCorner_c3]] <;> rw [h']

/-- `adjCorner σ` is involutive. -/
theorem adjCorner_involutive {𝒜 : Type*} (σ : IRScheme 𝒜) :
    Function.Involutive (adjCorner σ) := adjCorner_adjCorner σ

/-- No rectangle corner is adjacent to itself. -/
theorem adjCorner_ne_self {𝒜 : Type*} (σ : IRScheme 𝒜) (k : 𝒜 × RectCorner) :
    adjCorner σ k ≠ k := by
  rcases k with ⟨α, p⟩; intro heq
  have h2 : (adjCorner σ (α, p)).2 = p := congrArg Prod.snd heq
  cases p
  · rcases h : σ⁻¹ (α, .b) with ⟨β, s⟩; rw [adjCorner_c1, h] at h2; cases s <;> cases h2
  · rcases h : σ (α, .b) with ⟨γ, s⟩; rw [adjCorner_c2, h] at h2; cases s <;> cases h2
  · rcases h : σ⁻¹ (α, .e) with ⟨β, s⟩; rw [adjCorner_c3, h] at h2; cases s <;> cases h2
  · rcases h : σ (α, .e) with ⟨γ, s⟩; rw [adjCorner_c4, h] at h2; cases s <;> cases h2

/-- Adjacent corners lie at the exact same node label. -/
@[simp] theorem nodeOfCorner_adjCorner {𝒜 : Type*} (σ : IRScheme 𝒜) (k : 𝒜 × RectCorner) :
    nodeOfCorner σ (adjCorner σ k) = nodeOfCorner σ k := by
  rcases k with ⟨α, p⟩; cases p
  · rcases h : σ⁻¹ (α, .b) with ⟨β, s⟩
    have h' : σ (β, s) = (α, .b) := (Equiv.Perm.inv_eq_iff_eq.mp h).symm
    rw [adjCorner_c1, h]; cases s <;> simp [h']
  · rcases h : σ (α, .b) with ⟨γ, s⟩; rw [adjCorner_c2, h]; cases s <;> simp [h]
  · rcases h : σ⁻¹ (α, .e) with ⟨β, s⟩
    have h' : σ (β, s) = (α, .e) := (Equiv.Perm.inv_eq_iff_eq.mp h).symm
    rw [adjCorner_c3, h]; cases s <;> simp [h']
  · rcases h : σ (α, .e) with ⟨γ, s⟩; rw [adjCorner_c4, h]; cases s <;> simp [h]

/-- Duality commutes with the adjacent corner involution up to corner reflection. -/
theorem adjCorner_dualIRScheme {𝒜 : Type*} (σ : IRScheme 𝒜) (α : 𝒜) (p : RectCorner) :
    adjCorner (dualIRScheme σ) (α, p.dual) =
      ((adjCorner σ (α, p)).1, (adjCorner σ (α, p)).2.dual) := by
  cases p
  · rcases h : σ⁻¹ (α, .b) with ⟨β, s⟩
    rw [RectCorner.dual_c1, adjCorner_c1, adjCorner_c1, symm_dualIRScheme_apply, h]; cases s <;> rfl
  · rcases h : σ (α, .b) with ⟨γ, s⟩
    rw [RectCorner.dual_c2, adjCorner_c4, adjCorner_c2, dualIRScheme_apply_e, h]; cases s <;> rfl
  · rcases h : σ⁻¹ (α, .e) with ⟨β, s⟩
    rw [RectCorner.dual_c3, adjCorner_c3, adjCorner_c3, symm_dualIRScheme_apply, h]; cases s <;> rfl
  · rcases h : σ (α, .e) with ⟨γ, s⟩
    rw [RectCorner.dual_c4, adjCorner_c2, adjCorner_c4, dualIRScheme_apply_b, h]; cases s <;> rfl

/-- Two rectangle corners meet at the same node label if and only if they are equal or adjacent. -/
theorem nodeOfCorner_eq_iff {𝒜 : Type*} (σ : IRScheme 𝒜) (k₁ k₂ : 𝒜 × RectCorner) :
    nodeOfCorner σ k₁ = nodeOfCorner σ k₂ ↔ k₁ = k₂ ∨ k₁ = adjCorner σ k₂ := by
  refine ⟨fun heq ↦ ?_,
    fun h ↦ h.elim (fun h' ↦ h' ▸ rfl) (fun h' ↦ h' ▸ nodeOfCorner_adjCorner _ _)⟩
  rcases k₁ with ⟨α₁, p₁⟩; rcases k₂ with ⟨α₂, p₂⟩
  cases p₁ <;> cases p₂ <;>
    simp only [nodeOfCorner_c1, nodeOfCorner_c2, nodeOfCorner_c3, nodeOfCorner_c4] at heq
  · obtain ⟨rfl, -⟩ := Prod.mk.inj heq; exact Or.inl rfl
  · exact Or.inr (by rw [adjCorner_c2, ← heq])
  · cases (Prod.mk.inj heq).2
  · exact Or.inr (by rw [adjCorner_c4, ← heq])
  · exact Or.inr (by rw [adjCorner_c1, Equiv.Perm.inv_eq_iff_eq.mpr heq.symm])
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (σ.injective heq); exact Or.inl rfl
  · exact Or.inr (by rw [adjCorner_c3, Equiv.Perm.inv_eq_iff_eq.mpr heq.symm])
  · cases (Prod.mk.inj (σ.injective heq)).2
  · cases (Prod.mk.inj heq).2
  · exact Or.inr (by rw [adjCorner_c2, ← heq])
  · obtain ⟨rfl, -⟩ := Prod.mk.inj heq; exact Or.inl rfl
  · exact Or.inr (by rw [adjCorner_c4, ← heq])
  · exact Or.inr (by rw [adjCorner_c1, Equiv.Perm.inv_eq_iff_eq.mpr heq.symm])
  · cases (Prod.mk.inj (σ.injective heq)).2
  · exact Or.inr (by rw [adjCorner_c3, Equiv.Perm.inv_eq_iff_eq.mpr heq.symm])
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (σ.injective heq); exact Or.inl rfl

/-- At every node label `l : IRLabel 𝒜` of a finite alphabet, exactly two rectangle corners meet. -/
theorem card_filter_nodeOfCorner_eq {𝒜 : Type*} [Fintype 𝒜] [DecidableEq 𝒜]
    (σ : IRScheme 𝒜) (l : IRLabel 𝒜) :
    (Finset.univ.filter fun k : 𝒜 × RectCorner ↦ nodeOfCorner σ k = l).card = 2 := by
  have hex : ∃ k₀ : 𝒜 × RectCorner, nodeOfCorner σ k₀ = l := by
    rcases l with ⟨α, s⟩; cases s <;> [exact ⟨(α, .c1), rfl⟩; exact ⟨(α, .c3), rfl⟩]
  obtain ⟨k₀, rfl⟩ := hex
  have hset : (Finset.univ.filter fun k : 𝒜 × RectCorner ↦ nodeOfCorner σ k = nodeOfCorner σ k₀) =
      {k₀, adjCorner σ k₀} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, nodeOfCorner_eq_iff]
  rw [hset, Finset.card_pair (adjCorner_ne_self σ k₀).symm]

end Corners

end Papers.arxiv_2609_40261
