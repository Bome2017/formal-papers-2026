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

public import Papers.arxiv_2609_40261.PatchworkNodes
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.Topology.Homeomorph.Quotient

/-!
# Topological Patchwork Surface, Diagonal Reflection, and $N = 2$ Benchmark

This module formalizes the topological patchwork surface glued from rectangular patches
$R_\alpha = [0, v_\alpha] \times [0, w_\alpha]$ of a positive natural extension
$[(\sigma, u), (\sigma^*, y)]$ of an interval rearrangement ensemble, the gluing of adjacent
rectangle corners at nodes, the reflection homeomorphism across the identity line $y = u$ onto the
dual patchwork surface and its double-dual involutivity, the concrete $N = 2$ rotational benchmark
surface from the paper's TikZ figure, and the counterexample and repaired statement for the
vertical rectangle-height formula.

## Main declarations

- **Topological patchwork surface and corner gluing**:
  `Papers.arxiv_2609_40261.PatchworkRectPiece`, `Papers.arxiv_2609_40261.PatchworkHorizRel`,
  `Papers.arxiv_2609_40261.PatchworkVertRel`, `Papers.arxiv_2609_40261.patchworkSetoid`,
  `Papers.arxiv_2609_40261.PatchworkSurface`, `Papers.arxiv_2609_40261.patchworkCornerPiece`,
  `Papers.arxiv_2609_40261.patchworkCorner`,
  `Papers.arxiv_2609_40261.patchworkCorner_adjCorner`,
  `Papers.arxiv_2609_40261.patchworkCorner_eq_of_nodeOfCorner_eq`.
- **Diagonal reflection homeomorphism and double-dual involutivity**:
  `Papers.arxiv_2609_40261.dualPatchworkRectPieceHomeomorph`,
  `Papers.arxiv_2609_40261.patchworkRectPieceCongr`,
  `Papers.arxiv_2609_40261.dualPatchworkRectPieceHomeomorph_trans_dual`,
  `Papers.arxiv_2609_40261.dualPatchworkSurfaceHomeomorph`,
  `Papers.arxiv_2609_40261.patchworkSurfaceCongr`,
  `Papers.arxiv_2609_40261.dualPatchworkSurfaceHomeomorph_trans_dual`,
  `Papers.arxiv_2609_40261.dualPatchworkSurfaceHomeomorph_corner`.
- **Vertical rectangle-height repair, $N = 2$ TikZ figure benchmark, and Erratum 4 counterexample**:
  `Papers.arxiv_2609_40261.dual_ireLength_eq_and_pos`,
  `Papers.arxiv_2609_40261.n2PatchScheme`, `Papers.arxiv_2609_40261.n2PatchU`,
  `Papers.arxiv_2609_40261.n2PatchY`, `Papers.arxiv_2609_40261.isPositiveIRE_n2PatchScheme`,
  `Papers.arxiv_2609_40261.isPositiveIRE_dual_n2PatchScheme`,
  `Papers.arxiv_2609_40261.isRotationalIRScheme_n2PatchScheme`,
  `Papers.arxiv_2609_40261.card_filter_irNodeType_n2PatchScheme`,
  `Papers.arxiv_2609_40261.card_cycle_n2PatchScheme`,
  `Papers.arxiv_2609_40261.card_cycle_dual_n2PatchScheme`,
  `Papers.arxiv_2609_40261.n2PatchSurface_adjCorner`,
  `Papers.arxiv_2609_40261.dualPatchworkSurfaceHomeomorph_n2Patch_corner`,
  `Papers.arxiv_2609_40261.n2PatchY_printed_vertical_length_eq_neg_two`,
  `Papers.arxiv_2609_40261.n2Patch_erratum4_counterexample`.

## Source correspondence

Corresponds to Section 4.1 (`\label{subsect:patchwork_surface}`, `LF_eng.tex:478--640`) and
Section 4.3 (`\label{subsect:dual_surface}`, `LF_eng.tex:830--843`) of
`LF_eng.tex` (`arXiv:2609.40261`).

## Formalization Notes

In `LF_eng.tex:507--508` (`arXiv:2609.40261`), the vertical rectangle size $w_\alpha$ is printed
with $\sigma$ instead of $\sigma^*$ as
$w_\alpha = y_{\sigma(\alpha\mathrm{b})} - y_{\alpha\mathrm{b}} =
y_{\alpha\mathrm{e}} - y_{\sigma(\alpha\mathrm{e})}$, whereas `LF_eng.tex:511--516` identifies the
vertical sides with intervals of $(\sigma^*, y)$, so the vertical height is
$w_\alpha = y_{\sigma^*(\alpha\mathrm{b})} - y_{\alpha\mathrm{b}} =
y_{\alpha\mathrm{e}} - y_{\sigma^*(\alpha\mathrm{e})}$ (`dual_ireLength_eq_and_pos`). On the $N = 2$
benchmark `(n2PatchScheme, n2PatchU, n2PatchY)`, all vertical heights under $\sigma^*$ are strictly
positive, while $y_{\sigma(\alpha\mathrm{b})} - y_{\alpha\mathrm{b}} = -2 < 0$
(`n2Patch_erratum4_counterexample`).
-/

public section

namespace Papers.arxiv_2609_40261

open Dynamics

/-! ### 1. Topological patchwork surface and corner gluing -/

section PatchworkSurface

/-- Disjoint union of closed rectangles $\bigsqcup_{\alpha \in \mathcal{A}} [0, v_\alpha] \times
[0, w_\alpha]$ forming the building blocks of the patchwork surface, equipped with the canonical
sigma, product, and subtype topology. -/
abbrev PatchworkRectPiece {𝒜 : Type*} (σ : IRScheme 𝒜) (u y : IRLabel 𝒜 → ℝ) : Type _ :=
  Σ α : 𝒜, Set.Icc (0 : ℝ) (ireLength σ u α) × Set.Icc (0 : ℝ) (ireLength (dualIRScheme σ) y α)

/-- Horizontal boundary gluing relation: pairs a bottom-boundary point `(α, s, 0)` with a
top-boundary point `(β, s', w_β)` in the same `σ`-cycle at matching `u`-coordinates. -/
@[expose] def PatchworkHorizRel {𝒜 : Type*} (σ : IRScheme 𝒜) (u y : IRLabel 𝒜 → ℝ)
    (p q : PatchworkRectPiece σ u y) : Prop :=
  p.2.2.1 = 0 ∧ q.2.2.1 = ireLength (dualIRScheme σ) y q.1 ∧
    σ.SameCycle (p.1, .b) (q.1, .e) ∧ u (p.1, .b) + p.2.1.1 = u (σ (q.1, .e)) + q.2.1.1

theorem patchworkHorizRel_def {𝒜 : Type*} (σ : IRScheme 𝒜) (u y : IRLabel 𝒜 → ℝ)
    (p q : PatchworkRectPiece σ u y) :
    PatchworkHorizRel σ u y p q =
      (p.2.2.1 = 0 ∧ q.2.2.1 = ireLength (dualIRScheme σ) y q.1 ∧
        σ.SameCycle (p.1, .b) (q.1, .e) ∧ u (p.1, .b) + p.2.1.1 = u (σ (q.1, .e)) + q.2.1.1) := rfl
theorem patchworkHorizRel_iff {𝒜 : Type*} (σ : IRScheme 𝒜) (u y : IRLabel 𝒜 → ℝ)
    (p q : PatchworkRectPiece σ u y) :
    PatchworkHorizRel σ u y p q ↔
      p.2.2.1 = 0 ∧ q.2.2.1 = ireLength (dualIRScheme σ) y q.1 ∧
        σ.SameCycle (p.1, .b) (q.1, .e) ∧ u (p.1, .b) + p.2.1.1 = u (σ (q.1, .e)) + q.2.1.1 :=
  Iff.rfl

/-- Vertical boundary gluing relation: pairs a left-boundary point `(α, 0, t)` with a
right-boundary point `(β, v_β, t')` in the same `dualIRScheme σ`-cycle at matching
`y`-coordinates. -/
@[expose] def PatchworkVertRel {𝒜 : Type*} (σ : IRScheme 𝒜) (u y : IRLabel 𝒜 → ℝ)
    (p q : PatchworkRectPiece σ u y) : Prop :=
  p.2.1.1 = 0 ∧ q.2.1.1 = ireLength σ u q.1 ∧
    (dualIRScheme σ).SameCycle (p.1, .b) (q.1, .e) ∧
    y (p.1, .b) + p.2.2.1 = y (dualIRScheme σ (q.1, .e)) + q.2.2.1

theorem patchworkVertRel_def {𝒜 : Type*} (σ : IRScheme 𝒜) (u y : IRLabel 𝒜 → ℝ)
    (p q : PatchworkRectPiece σ u y) :
    PatchworkVertRel σ u y p q =
      (p.2.1.1 = 0 ∧ q.2.1.1 = ireLength σ u q.1 ∧
        (dualIRScheme σ).SameCycle (p.1, .b) (q.1, .e) ∧
        y (p.1, .b) + p.2.2.1 = y (dualIRScheme σ (q.1, .e)) + q.2.2.1) := rfl
theorem patchworkVertRel_iff {𝒜 : Type*} (σ : IRScheme 𝒜) (u y : IRLabel 𝒜 → ℝ)
    (p q : PatchworkRectPiece σ u y) :
    PatchworkVertRel σ u y p q ↔
      p.2.1.1 = 0 ∧ q.2.1.1 = ireLength σ u q.1 ∧
        (dualIRScheme σ).SameCycle (p.1, .b) (q.1, .e) ∧
        y (p.1, .b) + p.2.2.1 = y (dualIRScheme σ (q.1, .e)) + q.2.2.1 := Iff.rfl

/-- Equivalence relation on `PatchworkRectPiece σ u y` generated by the horizontal and vertical
boundary identifications. -/
@[expose] def patchworkSetoid {𝒜 : Type*} (σ : IRScheme 𝒜) (u y : IRLabel 𝒜 → ℝ) :
    Setoid (PatchworkRectPiece σ u y) where
  r := Relation.EqvGen fun p q ↦ PatchworkHorizRel σ u y p q ∨ PatchworkVertRel σ u y p q
  iseqv := Relation.EqvGen.is_equivalence _

/-- Topological patchwork surface obtained by gluing the horizontal and vertical rectangle sides
along `patchworkSetoid σ u y`. -/
@[expose] def PatchworkSurface {𝒜 : Type*} (σ : IRScheme 𝒜) (u y : IRLabel 𝒜 → ℝ) : Type _ :=
  Quotient (patchworkSetoid σ u y)

/-- Canonical quotient topology on `PatchworkSurface σ u y`. -/
instance instTopologicalSpacePatchworkSurface {𝒜 : Type*} (σ : IRScheme 𝒜)
    (u y : IRLabel 𝒜 → ℝ) : TopologicalSpace (PatchworkSurface σ u y) :=
  instTopologicalSpaceQuotient

/-- Point in `PatchworkRectPiece σ u y` corresponding to rectangle corner `k = (α, p)`. -/
@[expose] def patchworkCornerPiece {𝒜 : Type*} (σ : IRScheme 𝒜) (u y : IRLabel 𝒜 → ℝ)
    (hu : IsPositiveIRE σ u) (hy : IsPositiveIRE (dualIRScheme σ) y)
    (k : 𝒜 × RectCorner) : PatchworkRectPiece σ u y :=
  let α := k.1
  let v0 : Set.Icc (0 : ℝ) (ireLength σ u α) := ⟨0, le_rfl, (hu.2 α).le⟩
  let v1 : Set.Icc (0 : ℝ) (ireLength σ u α) := ⟨ireLength σ u α, (hu.2 α).le, le_rfl⟩
  let w0 : Set.Icc (0 : ℝ) (ireLength (dualIRScheme σ) y α) := ⟨0, le_rfl, (hy.2 α).le⟩
  let w1 : Set.Icc (0 : ℝ) (ireLength (dualIRScheme σ) y α) :=
    ⟨ireLength (dualIRScheme σ) y α, (hy.2 α).le, le_rfl⟩
  match k.2 with
  | .c1 => ⟨α, (v0, w0)⟩ | .c2 => ⟨α, (v1, w0)⟩ | .c3 => ⟨α, (v1, w1)⟩ | .c4 => ⟨α, (v0, w1)⟩

/-- Image in `PatchworkSurface σ u y` of rectangle corner `k = (α, p)`. -/
@[expose] def patchworkCorner {𝒜 : Type*} (σ : IRScheme 𝒜) (u y : IRLabel 𝒜 → ℝ)
    (hu : IsPositiveIRE σ u) (hy : IsPositiveIRE (dualIRScheme σ) y)
    (k : 𝒜 × RectCorner) : PatchworkSurface σ u y :=
  Quotient.mk (patchworkSetoid σ u y) (patchworkCornerPiece σ u y hu hy k)

theorem patchworkCorner_def {𝒜 : Type*} (σ : IRScheme 𝒜) (u y : IRLabel 𝒜 → ℝ)
    (hu : IsPositiveIRE σ u) (hy : IsPositiveIRE (dualIRScheme σ) y)
    (k : 𝒜 × RectCorner) :
    patchworkCorner σ u y hu hy k =
      Quotient.mk (patchworkSetoid σ u y) (patchworkCornerPiece σ u y hu hy k) := rfl

private theorem sameCycle_of_apply_eq_aux {α : Type*} {τ : Equiv.Perm α} {x y : α}
    (h : τ x = y) : τ.SameCycle x y := ⟨1, by simpa using h⟩

private theorem patchworkCorner_adjCorner_c1 {𝒜 : Type*} (σ : IRScheme 𝒜)
    (u y : IRLabel 𝒜 → ℝ) (hu : IsPositiveIRE σ u) (hy : IsPositiveIRE (dualIRScheme σ) y)
    (α : 𝒜) :
    patchworkCorner σ u y hu hy (adjCorner σ (α, .c1)) =
      patchworkCorner σ u y hu hy (α, .c1) := by
  rcases h : σ⁻¹ (α, .b) with ⟨β, s⟩
  have hσ : σ (β, s) = (α, .b) := (Equiv.Perm.inv_eq_iff_eq.mp h).symm
  rw [adjCorner_c1, h]; cases s <;> rw [patchworkCorner_def, patchworkCorner_def]
  · refine Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ?_)))
    have hd : dualIRScheme σ (β, .e) = (α, .b) := by simpa using hσ
    exact ⟨rfl, rfl, (sameCycle_of_apply_eq_aux hd).symm, by simp [patchworkCornerPiece, hd]⟩
  · refine Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl ?_)))
    exact ⟨rfl, rfl, (sameCycle_of_apply_eq_aux hσ).symm, by simp [patchworkCornerPiece, hσ]⟩

private theorem patchworkCorner_adjCorner_c3 {𝒜 : Type*} (σ : IRScheme 𝒜)
    (u y : IRLabel 𝒜 → ℝ) (hu : IsPositiveIRE σ u) (hy : IsPositiveIRE (dualIRScheme σ) y)
    (α : 𝒜) :
    patchworkCorner σ u y hu hy (adjCorner σ (α, .c3)) =
      patchworkCorner σ u y hu hy (α, .c3) := by
  rcases h : σ⁻¹ (α, .e) with ⟨β, s⟩
  have hσ : σ (β, s) = (α, .e) := (Equiv.Perm.inv_eq_iff_eq.mp h).symm
  rw [adjCorner_c3, h]; cases s <;> rw [patchworkCorner_def, patchworkCorner_def]
  · refine Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, rfl,
      sameCycle_of_apply_eq_aux hσ, ?_⟩))
    have hall := hu.1 α; dsimp [patchworkCornerPiece]; rw [ireLength_def, ireLength_def, hσ]
    linarith
  · have hd : dualIRScheme σ (β, .b) = (α, .e) := by simpa using hσ
    refine Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl,
      sameCycle_of_apply_eq_aux hd, ?_⟩))
    have hall := hy.1 α; rw [dualIRScheme_apply_e] at hall
    dsimp [patchworkCornerPiece]; rw [ireLength_def, ireLength_def, hd]; linarith

/-- Adjacent rectangle corners are glued to the exact same point in `PatchworkSurface σ u y`. -/
@[simp] theorem patchworkCorner_adjCorner {𝒜 : Type*} (σ : IRScheme 𝒜) (u y : IRLabel 𝒜 → ℝ)
    (hu : IsPositiveIRE σ u) (hy : IsPositiveIRE (dualIRScheme σ) y) (k : 𝒜 × RectCorner) :
    patchworkCorner σ u y hu hy (adjCorner σ k) = patchworkCorner σ u y hu hy k := by
  rcases k with ⟨α, p⟩; cases p
  · exact patchworkCorner_adjCorner_c1 σ u y hu hy α
  · rcases h : σ (α, .b) with ⟨γ, s⟩; cases s
    · have hc := patchworkCorner_adjCorner_c1 σ u y hu hy γ
      rwa [← adjCorner_c2_of_apply_eq_b h, adjCorner_adjCorner, eq_comm] at hc
    · have hc := patchworkCorner_adjCorner_c3 σ u y hu hy γ
      rwa [← adjCorner_c2_of_apply_eq_e h, adjCorner_adjCorner, eq_comm] at hc
  · exact patchworkCorner_adjCorner_c3 σ u y hu hy α
  · rcases h : σ (α, .e) with ⟨γ, s⟩; cases s
    · have hc := patchworkCorner_adjCorner_c1 σ u y hu hy γ
      rwa [← adjCorner_c4_of_apply_eq_b h, adjCorner_adjCorner, eq_comm] at hc
    · have hc := patchworkCorner_adjCorner_c3 σ u y hu hy γ
      rwa [← adjCorner_c4_of_apply_eq_e h, adjCorner_adjCorner, eq_comm] at hc

/-- Any two rectangle corners located at the same node label glue to the same point on
`PatchworkSurface σ u y`. -/
theorem patchworkCorner_eq_of_nodeOfCorner_eq {𝒜 : Type*} (σ : IRScheme 𝒜)
    (u y : IRLabel 𝒜 → ℝ) (hu : IsPositiveIRE σ u) (hy : IsPositiveIRE (dualIRScheme σ) y)
    {k₁ k₂ : 𝒜 × RectCorner} (hnode : nodeOfCorner σ k₁ = nodeOfCorner σ k₂) :
    patchworkCorner σ u y hu hy k₁ = patchworkCorner σ u y hu hy k₂ :=
  ((nodeOfCorner_eq_iff σ k₁ k₂).mp hnode).elim (fun h ↦ h ▸ rfl)
    (fun h ↦ h ▸ patchworkCorner_adjCorner σ u y hu hy k₂)
end PatchworkSurface

/-! ### 2. Diagonal reflection homeomorphism and double-dual involutivity -/

section DualityReflection
/-- Rectangle-wise coordinate reflection `(α, (s, t)) ↦ (α, (t, s))` across the identity line
$y = u$. -/
@[expose] def dualPatchworkRectPieceHomeomorph {𝒜 : Type*} (σ : IRScheme 𝒜)
    (u y : IRLabel 𝒜 → ℝ) :
    PatchworkRectPiece σ u y ≃ₜ PatchworkRectPiece (dualIRScheme σ) y u where
  toFun p := ⟨p.1, (p.2.2, ⟨p.2.1.1, by rw [dualIRScheme_dualIRScheme]; exact p.2.1.2⟩)⟩
  invFun q := ⟨q.1, (⟨q.2.2.1, Eq.mp (congrArg (fun r : ℝ ↦ q.2.2.1 ∈ Set.Icc 0 r)
    (congrFun (congrArg (fun τ ↦ ireLength τ u) (dualIRScheme_dualIRScheme σ)) q.1)) q.2.2.2⟩,
    q.2.1)⟩
  left_inv := by rintro ⟨α, ⟨⟨s, hs⟩, ⟨t, ht⟩⟩⟩; rfl
  right_inv := by rintro ⟨α, ⟨⟨t, ht⟩, ⟨s, hs⟩⟩⟩; rfl
  continuous_toFun := by
    rw [continuous_sigma_iff]; intro α; dsimp only
    exact continuous_sigmaMk.comp
      (Continuous.prodMk continuous_snd ((continuous_subtype_val.comp continuous_fst).subtype_mk _))
  continuous_invFun := by
    rw [continuous_sigma_iff]; intro α; dsimp only
    exact continuous_sigmaMk.comp
      (Continuous.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _) continuous_fst)

@[simp] theorem dualPatchworkRectPieceHomeomorph_apply {𝒜 : Type*} (σ : IRScheme 𝒜)
    (u y : IRLabel 𝒜 → ℝ) (α : 𝒜) (s : Set.Icc (0 : ℝ) (ireLength σ u α))
    (t : Set.Icc (0 : ℝ) (ireLength (dualIRScheme σ) y α)) :
    dualPatchworkRectPieceHomeomorph σ u y ⟨α, (s, t)⟩ =
      ⟨α, (t, ⟨s.1, by rw [dualIRScheme_dualIRScheme]; exact s.2⟩)⟩ := rfl

/-- Canonical homeomorphism of rectangle piece spaces induced by equality of IRE schemes. -/
@[expose] def patchworkRectPieceCongr {𝒜 : Type*} {σ₁ σ₂ : IRScheme 𝒜} (hσ : σ₁ = σ₂)
    (u y : IRLabel 𝒜 → ℝ) : PatchworkRectPiece σ₁ u y ≃ₜ PatchworkRectPiece σ₂ u y :=
  hσ ▸ Homeomorph.refl (PatchworkRectPiece σ₁ u y)

@[simp] theorem patchworkRectPieceCongr_apply {𝒜 : Type*} {σ₁ σ₂ : IRScheme 𝒜} (hσ : σ₁ = σ₂)
    (u y : IRLabel 𝒜 → ℝ) (α : 𝒜) (s : Set.Icc (0 : ℝ) (ireLength σ₁ u α))
    (t : Set.Icc (0 : ℝ) (ireLength (dualIRScheme σ₁) y α)) :
    patchworkRectPieceCongr hσ u y ⟨α, (s, t)⟩ =
      ⟨α, (⟨s.1, by rw [← hσ]; exact s.2⟩, ⟨t.1, by rw [← hσ]; exact t.2⟩)⟩ := by
  subst hσ; rfl

/-- Reflecting across the diagonal $y = u$ twice returns the identity homeomorphism on
`PatchworkRectPiece σ u y` up to `dualIRScheme_dualIRScheme σ`. -/
theorem dualPatchworkRectPieceHomeomorph_trans_dual {𝒜 : Type*} (σ : IRScheme 𝒜)
    (u y : IRLabel 𝒜 → ℝ) :
    ((dualPatchworkRectPieceHomeomorph σ u y).trans
      (dualPatchworkRectPieceHomeomorph (dualIRScheme σ) y u)).trans
      (patchworkRectPieceCongr (dualIRScheme_dualIRScheme σ) u y) =
      Homeomorph.refl (PatchworkRectPiece σ u y) := by
  refine Homeomorph.ext fun ⟨α, ⟨⟨s, hs⟩, ⟨t, ht⟩⟩⟩ ↦ ?_
  rw [Homeomorph.trans_apply, Homeomorph.trans_apply, dualPatchworkRectPieceHomeomorph_apply,
    dualPatchworkRectPieceHomeomorph_apply, patchworkRectPieceCongr_apply, Homeomorph.refl_apply]
  rfl

private theorem patchworkSetoid_iff_dual {𝒜 : Type*} (σ : IRScheme 𝒜)
    (u y : IRLabel 𝒜 → ℝ) (p q : PatchworkRectPiece σ u y) :
    patchworkSetoid σ u y p q ↔
      patchworkSetoid (dualIRScheme σ) y u
        (dualPatchworkRectPieceHomeomorph σ u y p)
        (dualPatchworkRectPieceHomeomorph σ u y q) := by
  let e := dualPatchworkRectPieceHomeomorph σ u y
  have hrel (a b : PatchworkRectPiece σ u y) :
      (PatchworkHorizRel σ u y a b ∨ PatchworkVertRel σ u y a b) ↔
        (PatchworkHorizRel (dualIRScheme σ) y u (e a) (e b) ∨
          PatchworkVertRel (dualIRScheme σ) y u (e a) (e b)) := by
    rcases a with ⟨α, ⟨⟨s, hs⟩, ⟨t, ht⟩⟩⟩; rcases b with ⟨β, ⟨⟨s', hs'⟩, ⟨t', ht'⟩⟩⟩
    simp [e, patchworkHorizRel_def, patchworkVertRel_def, dualIRScheme_dualIRScheme, or_comm]
  refine ⟨fun hpq ↦ ?_, fun hpq ↦ ?_⟩
  · induction hpq with
    | rel _ _ h => exact Relation.EqvGen.rel _ _ ((hrel _ _).mp h)
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  · change Relation.EqvGen _ (e p) (e q) at hpq
    have hback : ∀ x y' : PatchworkRectPiece (dualIRScheme σ) y u,
        Relation.EqvGen (fun a b ↦ PatchworkHorizRel (dualIRScheme σ) y u a b ∨
          PatchworkVertRel (dualIRScheme σ) y u a b) x y' →
        patchworkSetoid σ u y (e.symm x) (e.symm y') := fun x y' hxy ↦ by
      induction hxy with
      | rel a b h =>
        refine Relation.EqvGen.rel _ _ ((hrel (e.symm a) (e.symm b)).mpr ?_)
        rwa [e.apply_symm_apply a, e.apply_symm_apply b]
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    have hres := hback (e p) (e q) hpq
    rwa [e.symm_apply_apply p, e.symm_apply_apply q] at hres

/-- Reflection homeomorphism across the diagonal $y = u$ between the patchwork surface of
`(σ, u, y)` and that of the dual natural extension `(dualIRScheme σ, y, u)`. -/
def dualPatchworkSurfaceHomeomorph {𝒜 : Type*} (σ : IRScheme 𝒜) (u y : IRLabel 𝒜 → ℝ) :
    PatchworkSurface σ u y ≃ₜ PatchworkSurface (dualIRScheme σ) y u :=
  Homeomorph.Quotient.congr (dualPatchworkRectPieceHomeomorph σ u y)
    (patchworkSetoid_iff_dual σ u y)

@[simp] theorem dualPatchworkSurfaceHomeomorph_mk {𝒜 : Type*} (σ : IRScheme 𝒜)
    (u y : IRLabel 𝒜 → ℝ) (p : PatchworkRectPiece σ u y) :
    dualPatchworkSurfaceHomeomorph σ u y (Quotient.mk (patchworkSetoid σ u y) p) =
      Quotient.mk (patchworkSetoid (dualIRScheme σ) y u)
        (dualPatchworkRectPieceHomeomorph σ u y p) :=
  Homeomorph.Quotient.congr_mk _ _ p

/-- Canonical homeomorphism of patchwork surfaces induced by equality of IRE schemes. -/
@[expose] def patchworkSurfaceCongr {𝒜 : Type*} {σ₁ σ₂ : IRScheme 𝒜} (hσ : σ₁ = σ₂)
    (u y : IRLabel 𝒜 → ℝ) : PatchworkSurface σ₁ u y ≃ₜ PatchworkSurface σ₂ u y :=
  hσ ▸ Homeomorph.refl (PatchworkSurface σ₁ u y)

@[simp] theorem patchworkSurfaceCongr_mk {𝒜 : Type*} {σ₁ σ₂ : IRScheme 𝒜} (hσ : σ₁ = σ₂)
    (u y : IRLabel 𝒜 → ℝ) (α : 𝒜) (s : Set.Icc (0 : ℝ) (ireLength σ₁ u α))
    (t : Set.Icc (0 : ℝ) (ireLength (dualIRScheme σ₁) y α)) :
    patchworkSurfaceCongr hσ u y (Quotient.mk (patchworkSetoid σ₁ u y) ⟨α, (s, t)⟩) =
      Quotient.mk (patchworkSetoid σ₂ u y)
        ⟨α, (⟨s.1, by rw [← hσ]; exact s.2⟩, ⟨t.1, by rw [← hσ]; exact t.2⟩)⟩ := by
  subst hσ; rfl

/-- Reflecting across the diagonal $y = u$ twice returns the identity homeomorphism on
`PatchworkSurface σ u y` up to `dualIRScheme_dualIRScheme σ`. -/
theorem dualPatchworkSurfaceHomeomorph_trans_dual {𝒜 : Type*} (σ : IRScheme 𝒜)
    (u y : IRLabel 𝒜 → ℝ) :
    ((dualPatchworkSurfaceHomeomorph σ u y).trans
      (dualPatchworkSurfaceHomeomorph (dualIRScheme σ) y u)).trans
      (patchworkSurfaceCongr (dualIRScheme_dualIRScheme σ) u y) =
      Homeomorph.refl (PatchworkSurface σ u y) := by
  refine Homeomorph.ext fun z ↦ ?_
  rw [Homeomorph.trans_apply, Homeomorph.trans_apply, Homeomorph.refl_apply]
  obtain ⟨⟨α, ⟨⟨s, hs⟩, ⟨t, ht⟩⟩⟩, rfl⟩ := Quotient.exists_rep z
  rw [dualPatchworkSurfaceHomeomorph_mk, dualPatchworkRectPieceHomeomorph_apply,
    dualPatchworkSurfaceHomeomorph_mk, dualPatchworkRectPieceHomeomorph_apply,
    patchworkSurfaceCongr_mk]; rfl

/-- The reflection homeomorphism carries rectangle corners of `PatchworkSurface σ u y` to the
dual corners of `PatchworkSurface (dualIRScheme σ) y u`. -/
theorem dualPatchworkSurfaceHomeomorph_corner {𝒜 : Type*} (σ : IRScheme 𝒜)
    (u y : IRLabel 𝒜 → ℝ) (hu : IsPositiveIRE σ u) (hy : IsPositiveIRE (dualIRScheme σ) y)
    (α : 𝒜) (p : RectCorner) :
    dualPatchworkSurfaceHomeomorph σ u y (patchworkCorner σ u y hu hy (α, p)) =
      patchworkCorner (dualIRScheme σ) y u hy
        ((dualIRScheme_dualIRScheme σ).symm ▸ hu) (α, p.dual) := by
  rw [patchworkCorner_def, patchworkCorner_def, dualPatchworkSurfaceHomeomorph_mk]
  congr 1; cases p
  · rw [RectCorner.dual_c1]; dsimp only [patchworkCornerPiece]
    rw [dualPatchworkRectPieceHomeomorph_apply]
  · rw [RectCorner.dual_c2]; dsimp only [patchworkCornerPiece]
    rw [dualPatchworkRectPieceHomeomorph_apply]
    exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext rfl)
      (Subtype.ext (by simp [dualIRScheme_dualIRScheme]))))
  · rw [RectCorner.dual_c3]; dsimp only [patchworkCornerPiece]
    rw [dualPatchworkRectPieceHomeomorph_apply]
    exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext rfl)
      (Subtype.ext (by simp [dualIRScheme_dualIRScheme]))))
  · rw [RectCorner.dual_c4]; dsimp only [patchworkCornerPiece]
    rw [dualPatchworkRectPieceHomeomorph_apply]
end DualityReflection

/-! ### 3. Vertical height repair, $N = 2$ TikZ figure benchmark, and Erratum 4 counterexample -/

section BenchmarkN2
/-- Repaired vertical rectangle-height identities: for any positive vertical IRE
`IsPositiveIRE (dualIRScheme σ) y`, the vertical height `w_α = ireLength (dualIRScheme σ) y α`
satisfies $w_\alpha = y_{\sigma^*(\alpha\mathrm{b})} - y_{\alpha\mathrm{b}} =
y_{\alpha\mathrm{e}} - y_{\sigma^*(\alpha\mathrm{e})} > 0$. -/
theorem dual_ireLength_eq_and_pos {𝒜 : Type*} {σ : IRScheme 𝒜} {y : IRLabel 𝒜 → ℝ}
    (hy : IsPositiveIRE (dualIRScheme σ) y) (α : 𝒜) :
    ireLength (dualIRScheme σ) y α = y (dualIRScheme σ (α, .b)) - y (α, .b) ∧
      ireLength (dualIRScheme σ) y α = y (α, .e) - y (dualIRScheme σ (α, .e)) ∧
      0 < ireLength (dualIRScheme σ) y α :=
  ⟨ireLength_def (dualIRScheme σ) y α, hy.1.ireLength_eq_sub_e α, hy.2 α⟩

/-- Benchmark $N = 2$ special rotational scheme on `Fin 4` (`0 = ω₁`, `1 = ω₂`, `2 = α`,
`3 = β`) with cycles `(α\b, ω₁\b, β\e, ω₂\e)` and `(β\b, ω₂\b, α\e, ω₁\e)`. -/
@[expose] def n2PatchScheme : IRScheme (Fin 4) where
  toFun
    | (2, .b) => (0, .b) | (0, .b) => (3, .e) | (3, .e) => (1, .e) | (1, .e) => (2, .b)
    | (3, .b) => (1, .b) | (1, .b) => (2, .e) | (2, .e) => (0, .e) | (0, .e) => (3, .b)
  invFun
    | (0, .b) => (2, .b) | (3, .e) => (0, .b) | (1, .e) => (3, .e) | (2, .b) => (1, .e)
    | (1, .b) => (3, .b) | (2, .e) => (1, .b) | (0, .e) => (2, .e) | (3, .b) => (0, .e)
  left_inv l := by rcases l with ⟨i, s⟩; fin_cases i <;> cases s <;> rfl
  right_inv l := by rcases l with ⟨i, s⟩; fin_cases i <;> cases s <;> rfl

/-- Concrete positive horizontal endpoint vector for `n2PatchScheme` with stationary points at `0`
and rectangle widths `v_{ω₁} = 4`, `v_{ω₂} = 3`, `v_α = 1`, `v_β = 2`. -/
@[expose] def n2PatchU : IRLabel (Fin 4) → ℝ
  | (0, .b) => 0 | (1, .b) => 0 | (2, .b) => -1 | (3, .b) => -2
  | (0, .e) => 2 | (1, .e) => 2 | (2, .e) => 3 | (3, .e) => 4

/-- Concrete positive vertical endpoint vector for `dualIRScheme n2PatchScheme` with stationary
points at `0` and rectangle heights `w_{ω₁} = 1`, `w_{ω₂} = 2`, `w_α = 3`, `w_β = 4`. -/
@[expose] def n2PatchY : IRLabel (Fin 4) → ℝ
  | (0, .b) => 0 | (1, .b) => 0 | (2, .b) => 2 | (3, .b) => 1
  | (0, .e) => 5 | (1, .e) => 5 | (2, .e) => 3 | (3, .e) => 4

/-- `n2PatchU` is a positive endpoint vector for `n2PatchScheme`. -/
theorem isPositiveIRE_n2PatchScheme : IsPositiveIRE n2PatchScheme n2PatchU := by
  rw [isPositiveIRE_iff, isAllowedIREndpoints_iff]
  refine ⟨fun α ↦ ?_, fun α ↦ ?_⟩ <;>
    fin_cases α <;> norm_num [ireLength_def, n2PatchScheme, n2PatchU]

/-- `n2PatchY` is a positive endpoint vector for `dualIRScheme n2PatchScheme`. -/
theorem isPositiveIRE_dual_n2PatchScheme :
    IsPositiveIRE (dualIRScheme n2PatchScheme) n2PatchY := by
  rw [isPositiveIRE_iff, isAllowedIREndpoints_iff]
  refine ⟨fun α ↦ ?_, fun α ↦ ?_⟩ <;>
    fin_cases α <;> norm_num [ireLength_def, dualIRScheme_apply, n2PatchScheme, n2PatchY]

private theorem isTwoArcIRScheme_of_two_cycles {𝒜 : Type*} (σ : IRScheme 𝒜)
    (inv : IRLabel 𝒜 → Bool) (hinv : ∀ l, inv (σ l) = inv l) (r₀ r₁ : IRLabel 𝒜)
    (hcover : ∀ l : IRLabel 𝒜, σ.SameCycle r₀ l ∨ σ.SameCycle r₁ l)
    (u₀ u₁ : IRLabel 𝒜) (hu₀_sc : σ.SameCycle r₀ u₀) (hu₀_b : u₀.2 = .b) (hu₀_e : (σ u₀).2 = .e)
    (hu₀_uniq : ∀ u : IRLabel 𝒜, inv u = inv r₀ → u.2 = .b → (σ u).2 = .e → u = u₀)
    (hu₁_sc : σ.SameCycle r₁ u₁) (hu₁_b : u₁.2 = .b) (hu₁_e : (σ u₁).2 = .e)
    (hu₁_uniq : ∀ u : IRLabel 𝒜, inv u = inv r₁ → u.2 = .b → (σ u).2 = .e → u = u₁) :
    IsTwoArcIRScheme σ := by
  rw [isTwoArcIRScheme_iff]; intro c
  induction c using Quotient.inductionOn with
  | _ l =>
    rcases hcover l with hc | hc <;>
      rw [Quotient.sound hc.symm, isTwoArcIRCycle_iff_existsUnique_transition]
    · exact ⟨u₀, ⟨Quotient.sound hu₀_sc.symm, hu₀_b, hu₀_e⟩, fun u ⟨hu, hub, hue⟩ ↦
        hu₀_uniq u ((Quotient.exact hu).apply_eq_of_apply_eq hinv) hub hue⟩
    · exact ⟨u₁, ⟨Quotient.sound hu₁_sc.symm, hu₁_b, hu₁_e⟩, fun u ⟨hu, hub, hue⟩ ↦
        hu₁_uniq u ((Quotient.exact hu).apply_eq_of_apply_eq hinv) hub hue⟩

private def n2CycleInv : IRLabel (Fin 4) → Bool
  | (2, .b) | (0, .b) | (3, .e) | (1, .e) => true | _ => false
private theorem n2CycleInv_apply (l : IRLabel (Fin 4)) :
    n2CycleInv (n2PatchScheme l) = n2CycleInv l := by
  rcases l with ⟨i, s⟩; fin_cases i <;> cases s <;> rfl

/-- `n2PatchScheme` is a two-arc scheme. -/
theorem isTwoArcIRScheme_n2PatchScheme : IsTwoArcIRScheme n2PatchScheme := by
  have h2b : n2PatchScheme.SameCycle (2, .b) (0, .b) := sameCycle_of_apply_eq_aux rfl
  have h0b : n2PatchScheme.SameCycle (0, .b) (3, .e) := sameCycle_of_apply_eq_aux rfl
  have h3e : n2PatchScheme.SameCycle (3, .e) (1, .e) := sameCycle_of_apply_eq_aux rfl
  have h3b : n2PatchScheme.SameCycle (3, .b) (1, .b) := sameCycle_of_apply_eq_aux rfl
  have h1b : n2PatchScheme.SameCycle (1, .b) (2, .e) := sameCycle_of_apply_eq_aux rfl
  have h2e : n2PatchScheme.SameCycle (2, .e) (0, .e) := sameCycle_of_apply_eq_aux rfl
  refine isTwoArcIRScheme_of_two_cycles n2PatchScheme n2CycleInv n2CycleInv_apply
    (2, .b) (3, .b) (fun ⟨i, s⟩ ↦ ?_) (0, .b) (1, .b) h2b rfl rfl
    (fun ⟨i, s⟩ hu hub hue ↦ ?_) h3b rfl rfl (fun ⟨i, s⟩ hu hub hue ↦ ?_)
  · fin_cases i <;> cases s <;> [exact Or.inl h2b; exact Or.inr (h3b.trans (h1b.trans h2e));
      exact Or.inr h3b; exact Or.inl (h2b.trans (h0b.trans h3e)); exact Or.inl .rfl;
      exact Or.inr (h3b.trans h1b); exact Or.inr .rfl; exact Or.inl (h2b.trans h0b)]
  · fin_cases i <;> cases s <;> simp_all [n2PatchScheme, n2CycleInv]
  · fin_cases i <;> cases s <;> simp_all [n2PatchScheme, n2CycleInv]

private def n2DualCycleInv : IRLabel (Fin 4) → Bool
  | (0, .b) | (3, .b) | (1, .e) | (2, .e) => true | _ => false
private theorem n2DualCycleInv_apply (l : IRLabel (Fin 4)) :
    n2DualCycleInv (dualIRScheme n2PatchScheme l) = n2DualCycleInv l := by
  rcases l with ⟨i, s⟩; fin_cases i <;> cases s <;> rfl

/-- `dualIRScheme n2PatchScheme` is a two-arc scheme. -/
theorem isTwoArcIRScheme_dual_n2PatchScheme :
    IsTwoArcIRScheme (dualIRScheme n2PatchScheme) := by
  let τ := dualIRScheme n2PatchScheme
  have h0b : τ.SameCycle (0, .b) (3, .b) := sameCycle_of_apply_eq_aux rfl
  have h3b : τ.SameCycle (3, .b) (1, .e) := sameCycle_of_apply_eq_aux rfl
  have h1e : τ.SameCycle (1, .e) (2, .e) := sameCycle_of_apply_eq_aux rfl
  have h1b : τ.SameCycle (1, .b) (2, .b) := sameCycle_of_apply_eq_aux rfl
  have h2b : τ.SameCycle (2, .b) (0, .e) := sameCycle_of_apply_eq_aux rfl
  have h0e : τ.SameCycle (0, .e) (3, .e) := sameCycle_of_apply_eq_aux rfl
  refine isTwoArcIRScheme_of_two_cycles τ n2DualCycleInv
    n2DualCycleInv_apply (0, .b) (1, .b) (fun ⟨i, s⟩ ↦ ?_) (3, .b) (2, .b) h0b rfl rfl
    (fun ⟨i, s⟩ hu hub hue ↦ ?_) h1b rfl rfl (fun ⟨i, s⟩ hu hub hue ↦ ?_)
  · fin_cases i <;> cases s <;> [exact Or.inl .rfl; exact Or.inr (h1b.trans h2b);
      exact Or.inr .rfl; exact Or.inl (h0b.trans h3b); exact Or.inr h1b;
      exact Or.inl (h0b.trans (h3b.trans h1e)); exact Or.inl h0b;
      exact Or.inr (h1b.trans (h2b.trans h0e))]
  · fin_cases i <;> cases s <;> simp_all [τ, dualIRScheme_apply, n2PatchScheme, n2DualCycleInv]
  · fin_cases i <;> cases s <;> simp_all [τ, dualIRScheme_apply, n2PatchScheme, n2DualCycleInv]

/-- The benchmark $N = 2$ scheme `n2PatchScheme` is a rotational IRE scheme. -/
theorem isRotationalIRScheme_n2PatchScheme : IsRotationalIRScheme n2PatchScheme := by
  rw [isRotationalIRScheme_iff, isIETScheme_iff, isIETScheme_iff, isPositiveIRScheme_iff,
    isPositiveIRScheme_iff]
  exact ⟨⟨⟨n2PatchU, isPositiveIRE_n2PatchScheme⟩, isTwoArcIRScheme_n2PatchScheme⟩,
    ⟨⟨n2PatchY, isPositiveIRE_dual_n2PatchScheme⟩, isTwoArcIRScheme_dual_n2PatchScheme⟩⟩

/-- Each of the four node types `L`, `MB`, `R`, `ME` occurs exactly twice in `n2PatchScheme`. -/
theorem card_filter_irNodeType_n2PatchScheme (t : IRNodeType) :
    (Finset.univ.filter fun l : IRLabel (Fin 4) ↦ irNodeType n2PatchScheme l = t).card = 2 := by
  cases t <;> decide
/-- `n2PatchScheme` has exactly `2` cycles. -/
theorem card_cycle_n2PatchScheme :
    Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid n2PatchScheme)) = 2 :=
  (card_filter_irNodeType_eq_L isTwoArcIRScheme_n2PatchScheme).symm.trans
    (card_filter_irNodeType_n2PatchScheme .L)
/-- `dualIRScheme n2PatchScheme` has exactly `2` cycles. -/
theorem card_cycle_dual_n2PatchScheme :
    Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid (dualIRScheme n2PatchScheme))) = 2 :=
  (card_filter_irNodeType_eq_MB isTwoArcIRScheme_dual_n2PatchScheme).symm.trans
    (card_filter_irNodeType_n2PatchScheme .MB)
/-- Adjacent corner gluing on the $N = 2$ benchmark patchwork surface. -/
theorem n2PatchSurface_adjCorner (k : Fin 4 × RectCorner) :
    patchworkCorner n2PatchScheme n2PatchU n2PatchY
        isPositiveIRE_n2PatchScheme isPositiveIRE_dual_n2PatchScheme (adjCorner n2PatchScheme k) =
      patchworkCorner n2PatchScheme n2PatchU n2PatchY
        isPositiveIRE_n2PatchScheme isPositiveIRE_dual_n2PatchScheme k :=
  patchworkCorner_adjCorner _ _ _ _ _ k
/-- Corner reflection across the identity line $y = u$ on the $N = 2$ patchwork surface. -/
theorem dualPatchworkSurfaceHomeomorph_n2Patch_corner (α : Fin 4) (p : RectCorner) :
    dualPatchworkSurfaceHomeomorph n2PatchScheme n2PatchU n2PatchY
      (patchworkCorner n2PatchScheme n2PatchU n2PatchY
        isPositiveIRE_n2PatchScheme isPositiveIRE_dual_n2PatchScheme (α, p)) =
      patchworkCorner (dualIRScheme n2PatchScheme) n2PatchY n2PatchU
        isPositiveIRE_dual_n2PatchScheme
        ((dualIRScheme_dualIRScheme n2PatchScheme).symm ▸ isPositiveIRE_n2PatchScheme)
        (α, p.dual) :=
  dualPatchworkSurfaceHomeomorph_corner _ _ _ _ _ α p

/-- On the $N = 2$ benchmark `(n2PatchScheme, n2PatchU, n2PatchY)`, evaluating the unstarred
vertical difference $y_{\sigma(\alpha\mathrm{b})} - y_{\alpha\mathrm{b}}$ at letter `2` (`α`)
gives `-2`, while `ireLength (dualIRScheme n2PatchScheme) n2PatchY 2 = 3`. -/
theorem n2PatchY_printed_vertical_length_eq_neg_two :
    n2PatchY (n2PatchScheme (2, .b)) - n2PatchY (2, .b) = -2 ∧
      ireLength (dualIRScheme n2PatchScheme) n2PatchY 2 = 3 := by
  constructor <;> norm_num [ireLength_def, dualIRScheme_apply, n2PatchScheme, n2PatchY]

/-- **Erratum 4 counterexample**: `(n2PatchScheme, n2PatchU, n2PatchY)` is a genuine positive
natural extension of a rotational scheme in which every vertical rectangle height
`ireLength (dualIRScheme n2PatchScheme) n2PatchY α` is strictly positive, yet the unstarred
difference `n2PatchY (n2PatchScheme (2, .b)) - n2PatchY (2, .b)` evaluates to `-2 < 0`. -/
theorem n2Patch_erratum4_counterexample :
    IsRotationalIRScheme n2PatchScheme ∧ IsPositiveIRE n2PatchScheme n2PatchU ∧
      IsPositiveIRE (dualIRScheme n2PatchScheme) n2PatchY ∧
      (∀ α : Fin 4, 0 < ireLength (dualIRScheme n2PatchScheme) n2PatchY α) ∧
      n2PatchY (n2PatchScheme (2, .b)) - n2PatchY (2, .b) = -2 ∧
      n2PatchY (n2PatchScheme (2, .b)) - n2PatchY (2, .b) < 0 :=
  ⟨isRotationalIRScheme_n2PatchScheme, isPositiveIRE_n2PatchScheme,
    isPositiveIRE_dual_n2PatchScheme, isPositiveIRE_dual_n2PatchScheme.2,
    n2PatchY_printed_vertical_length_eq_neg_two.1,
    by linarith [n2PatchY_printed_vertical_length_eq_neg_two.1]⟩
end BenchmarkN2
end Papers.arxiv_2609_40261
