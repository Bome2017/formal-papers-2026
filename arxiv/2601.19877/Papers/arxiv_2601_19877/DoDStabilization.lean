module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gunnar Birke, Christian Engwer, Sandra May,
   Louis Petri, Hendrik Ranocha, "An Energy-Preserving Domain of Dependence Stabilization for
   the Linear Wave Equation on Cut-Cell Meshes", arXiv:2601.19877,
   https://arxiv.org/abs/2601.19877. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19877.BaseDiscretization

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Domain of Dependence Stabilization and Central Propagation Forms

Formalizes the Domain of Dependence (DoD) stabilization framework for the 2D linear acoustic wave
equation on polygonal cut-cell meshes from Section 3 of Birke, Engwer, May, Petri, and Ranocha
(`arXiv:2601.19877`): cell volume fractions $\alpha_E$, the small cut-cell set
$\mathcal{I}_\alpha$, the geometric mesh assumptions on $\mathcal{I}_\alpha$, the polynomial and
reflected extension operators $\mathcal{L}_E$, $\mathcal{L}_E^\gamma$, and
$\mathcal{L}_{\mathcal{E}}^{ij}$, abstract surface and volume propagation forms
$(p_{ij}^E, p_V^E, p_V^{E,*})$, the central propagation forms of Example 1, the cell capacity
$\kappa_E(\Delta t)$ and stabilization parameter $\eta_E(\Delta t)$, the pairwise and cellwise
stabilization forms $J_h^{0,E}$, $J_h^{1,E}$, $J_h^{s,E}$, the global stabilization operators
$J_h^a$ and $J_h^s$, and the stabilized semi-discrete DG scheme.

## Main declarations

* `Papers.arxiv_2601_19877.volFraction`, `smallCells`, `DoDMeshHypotheses`
* `Papers.arxiv_2601_19877.CutCellMesh.neighborCell`, `extOp`, `reflectedExtOp`,
  `StencilSlot`, `stencilWeight`, `unifiedExtOp`
* `Papers.arxiv_2601_19877.PropagationForms`, `centralSurfPropForm`, `centralVolPropForm`,
  `centralVolAdjPropForm`, `centralPropForms`
* `Papers.arxiv_2601_19877.CutCellMesh.maxFaceMeasure`, `cellCapacity`, `stabParam`
* `Papers.arxiv_2601_19877.dodPairSurfTerm`, `dodCellSurfTerm`, `dodPairVolTerm`,
  `dodCellVolTerm`, `dodPairDissTerm`, `dodCellDissTerm`, `dodCentralStab`, `dodDissStab`,
  `IsStabilizedSemiDiscreteSolution`

## Source correspondence

* `main.tex`:
  Definition 2 (`eq: set of stab cut cells`), assumptions `(i)`--`(iii)`,
  `eq: stabilized scheme`, `eq: cell wise stabilization`, Definition 3, Definition 4
  (`eq:mirroring-extension-op`, `eq: unified extension operator`), Definition 5
  (`def: propagation forms`, `eq: propagation balance`, `eq: propagation forms consistency`),
  Example 1 (`exam: central propagation forms`, `eq: central surface propagation form`,
  `eq: central volume propagation form`), Definition 6, and Definition 7
  (`def: cell stabilization terms`, `eq: dod cell terms`, `eq: dod volume term ij`,
  `eq: dod neighbor dissipation`).
-/

public section

noncomputable section

open Bornology Filter Matrix MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2601_19877

/-! ### 1. Cell Classification and DoD Mesh Hypotheses -/

section CellClassification

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- Volume fraction `α_E = |E| / |Ê|` of a cut cell `E` relative to its background cell `Ê`. -/
def volFraction (M : CutCellMesh Ω) (E : M.Cell) : ℝ :=
  M.cellMeasure E / M.bgMeasure E

theorem volFraction_def (M : CutCellMesh Ω) (E : M.Cell) :
    volFraction M E = M.cellMeasure E / M.bgMeasure E := by rfl

/-- Every cut cell has strictly positive volume fraction `0 < α_E`. -/
theorem volFraction_pos (M : CutCellMesh Ω) (E : M.Cell) : 0 < volFraction M E :=
  div_pos (M.cellMeasure_pos E) (M.bgMeasure_pos E)

/-- Since `E ⊆ Ê` and `Ê` is bounded, the volume fraction satisfies `α_E ≤ 1`. -/
theorem volFraction_le_one (M : CutCellMesh Ω) (E : M.Cell) : volFraction M E ≤ 1 := by
  rw [volFraction_def, div_le_one (M.bgMeasure_pos E), M.cellMeasure_def, M.bgMeasure_def]
  exact measureReal_mono (M.cell_subset_bgCell E) (M.bgCell_isBounded E).measure_lt_top.ne

/-- Set of stabilized small cut cells `I_α = {E ∈ M_h | α_E < α}` (`eq: set of stab cut cells`). -/
def smallCells (M : CutCellMesh Ω) (α : ℝ) : Finset M.Cell := by
  classical exact Finset.univ.filter fun E ↦ volFraction M E < α

theorem smallCells_def (M : CutCellMesh Ω) (α : ℝ) :
    smallCells M α = by classical exact Finset.univ.filter fun E ↦ volFraction M E < α := by
  rfl

@[simp, grind =]
theorem mem_smallCells (M : CutCellMesh Ω) (α : ℝ) (E : M.Cell) :
    E ∈ smallCells M α ↔ volFraction M E < α := by
  classical simp [smallCells_def]

/-- Geometric mesh assumptions on the set `I_α` of small cut cells (`main.tex` Section 3):
threshold `α ∈ (0, 1)`, no adjacent small cells across internal faces, at most one boundary face
per small cell (hyperplane containment of every polygonal face holds structurally via
`CutCellMesh.face_subset_hyperplane`), and uniform non-anisotropy `diam(E)^2 ≤ ρ |E|`. -/
structure DoDMeshHypotheses (M : CutCellMesh Ω) (α : ℝ) : Prop where
  /-- Volume-fraction threshold lies in `(0, 1)`. -/
  alpha_mem : α ∈ Set.Ioo (0 : ℝ) 1
  /-- Assumption (i): small cut cells do not have small neighbors across internal faces. -/
  no_small_neighbors :
    ∀ E ∈ smallCells M α, ∀ γ ∈ M.cellFaces E, γ ∈ M.intFaces →
      ∀ E' : M.Cell, E ≠ E' → γ ∈ M.cellFaces E' → E' ∉ smallCells M α
  /-- Assumption (ii) / single-boundary-face condition: each small cut cell has at most one
  reflecting boundary face in `M.extFaces`. -/
  at_most_one_extFace :
    ∀ E ∈ smallCells M α, ∀ γ₁ ∈ M.cellFaces E, ∀ γ₂ ∈ M.cellFaces E,
      γ₁ ∈ M.extFaces → γ₂ ∈ M.extFaces → γ₁ = γ₂
  /-- Assumption (iii): uniform non-anisotropy `diam(E)^2 ≤ ρ |E|` on small cut cells. -/
  non_anisotropic :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ E ∈ smallCells M α, Metric.diam (M.cell E) ^ 2 ≤ ρ * M.cellMeasure E

theorem DoDMeshHypotheses.alpha_pos {M : CutCellMesh Ω} {α : ℝ}
    (h : DoDMeshHypotheses M α) : 0 < α :=
  h.alpha_mem.1

theorem DoDMeshHypotheses.alpha_lt_one {M : CutCellMesh Ω} {α : ℝ}
    (h : DoDMeshHypotheses M α) : α < 1 :=
  h.alpha_mem.2

/-- Under `DoDMeshHypotheses`, no mesh face can belong to two distinct small cells. -/
theorem DoDMeshHypotheses.eq_of_mem_smallCells_of_mem_cellFaces {M : CutCellMesh Ω} {α : ℝ}
    (h : DoDMeshHypotheses M α) {E₁ E₂ : M.Cell} {γ : M.Face}
    (hE₁ : E₁ ∈ smallCells M α) (hE₂ : E₂ ∈ smallCells M α)
    (hγ₁ : γ ∈ M.cellFaces E₁) (hγ₂ : γ ∈ M.cellFaces E₂) : E₁ = E₂ := by
  by_contra hne
  rcases M.mem_intFaces_or_extFaces γ with hint | hext
  · exact h.no_small_neighbors E₁ hE₁ γ hγ₁ hint E₂ hne hγ₂ hE₂
  · obtain ⟨-, huniq⟩ := M.extCell_spec hext
    exact hne ((huniq E₁ hγ₁).trans (huniq E₂ hγ₂).symm)

/-- On a small cell `E`, if face `i` is a boundary face and `i ≠ j`, then face `j` is an
internal face. -/
theorem DoDMeshHypotheses.faceAt_mem_intFaces_of_ne_of_ext {M : CutCellMesh Ω} {α : ℝ}
    (h : DoDMeshHypotheses M α) {E : M.Cell} (hE : E ∈ smallCells M α)
    {i j : Fin (M.faceCount E)} (hij : i ≠ j) (hi : M.faceAt E i ∈ M.extFaces) :
    M.faceAt E j ∈ M.intFaces := by
  rcases M.mem_intFaces_or_extFaces (M.faceAt E j) with hj_int | hj_ext
  · exact hj_int
  · exfalso
    exact hij (M.faceAt_injective E
      (h.at_most_one_extFace E hE _ (M.faceAt_mem E i) _ (M.faceAt_mem E j) hi hj_ext))

/-- On a small cell `E`, any two distinct face indices `i ≠ j` fall into one of three cases:
both internal, `i` boundary and `j` internal, or `i` internal and `j` boundary. -/
theorem DoDMeshHypotheses.faceAt_pair_cases {M : CutCellMesh Ω} {α : ℝ}
    (h : DoDMeshHypotheses M α) {E : M.Cell} (hE : E ∈ smallCells M α)
    {i j : Fin (M.faceCount E)} (hij : i ≠ j) :
    (M.faceAt E i ∈ M.intFaces ∧ M.faceAt E j ∈ M.intFaces) ∨
      (M.faceAt E i ∈ M.extFaces ∧ M.faceAt E j ∈ M.intFaces) ∨
      (M.faceAt E i ∈ M.intFaces ∧ M.faceAt E j ∈ M.extFaces) := by
  rcases M.mem_intFaces_or_extFaces (M.faceAt E i) with hi_int | hi_ext
  · rcases M.mem_intFaces_or_extFaces (M.faceAt E j) with hj_int | hj_ext
    · exact Or.inl ⟨hi_int, hj_int⟩
    · exact Or.inr (Or.inr ⟨hi_int, hj_ext⟩)
  · exact Or.inr (Or.inl ⟨hi_ext, h.faceAt_mem_intFaces_of_ne_of_ext hE hij hi_ext⟩)

end CellClassification

/-! ### 2. Neighbor Cells, Extension Operators, and Unified Extension Operator -/

section ExtensionOperators

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- Neighbor cell `E_γ` of `E` across an internal face `γ`: returns `M.rightCell γ` when
`E = M.leftCell γ`, and `M.leftCell γ` otherwise. -/
def CutCellMesh.neighborCell (M : CutCellMesh Ω) (E : M.Cell) (γ : M.Face) : M.Cell := by
  classical exact if E = M.leftCell γ then M.rightCell γ else M.leftCell γ

theorem CutCellMesh.neighborCell_def (M : CutCellMesh Ω) (E : M.Cell) (γ : M.Face) :
    M.neighborCell E γ =
      by classical exact if E = M.leftCell γ then M.rightCell γ else M.leftCell γ := by
  rfl

@[simp, grind =]
theorem CutCellMesh.neighborCell_leftCell (M : CutCellMesh Ω) (γ : M.Face) :
    M.neighborCell (M.leftCell γ) γ = M.rightCell γ := by
  classical simp [CutCellMesh.neighborCell_def]

theorem CutCellMesh.neighborCell_rightCell (M : CutCellMesh Ω) {γ : M.Face}
    (hγ : γ ∈ M.intFaces) :
    M.neighborCell (M.rightCell γ) γ = M.leftCell γ := by
  classical
  rw [CutCellMesh.neighborCell_def, ite_eq_right_iff.mpr fun h ↦
    absurd h.symm (M.leftCell_ne_rightCell γ hγ)]

theorem CutCellMesh.neighborCell_ne (M : CutCellMesh Ω) {E : M.Cell} {γ : M.Face}
    (hγ : γ ∈ M.intFaces) (hE : γ ∈ M.cellFaces E) :
    M.neighborCell E γ ≠ E := by
  rcases M.eq_leftCell_or_rightCell hγ hE with rfl | rfl
  · simpa using (M.leftCell_ne_rightCell γ hγ).symm
  · rw [M.neighborCell_rightCell hγ]
    exact M.leftCell_ne_rightCell γ hγ

theorem CutCellMesh.neighborCell_mem_cellFaces (M : CutCellMesh Ω) {E : M.Cell} {γ : M.Face}
    (hγ : γ ∈ M.intFaces) (hE : γ ∈ M.cellFaces E) :
    γ ∈ M.cellFaces (M.neighborCell E γ) := by
  rcases M.eq_leftCell_or_rightCell hγ hE with rfl | rfl
  · simpa using M.rightCell_mem_cellFaces γ hγ
  · rw [M.neighborCell_rightCell hγ]
    exact M.leftCell_mem_cellFaces γ hγ

theorem CutCellMesh.neighborCell_symm (M : CutCellMesh Ω) {E : M.Cell} {γ : M.Face}
    (hγ : γ ∈ M.intFaces) (hE : γ ∈ M.cellFaces E) :
    M.neighborCell (M.neighborCell E γ) γ = E := by
  rcases M.eq_leftCell_or_rightCell hγ hE with rfl | rfl <;> simp [M.neighborCell_rightCell hγ]

theorem CutCellMesh.eq_neighborCell_of_ne (M : CutCellMesh Ω) {E E' : M.Cell} {γ : M.Face}
    (hγ : γ ∈ M.intFaces) (hE : γ ∈ M.cellFaces E) (hne : E ≠ E')
    (hE' : γ ∈ M.cellFaces E') :
    E' = M.neighborCell E γ := by
  rcases M.eq_leftCell_or_rightCell hγ hE with rfl | rfl
  · simp [(M.eq_leftCell_or_rightCell hγ hE').resolve_left hne.symm]
  · rw [M.neighborCell_rightCell hγ]
    exact (M.eq_leftCell_or_rightCell hγ hE').resolve_right hne.symm

theorem DoDMeshHypotheses.neighborCell_notMem_smallCells {M : CutCellMesh Ω} {α : ℝ}
    (h : DoDMeshHypotheses M α) {E : M.Cell} (hE : E ∈ smallCells M α) {γ : M.Face}
    (hγ : γ ∈ M.intFaces) (hγE : γ ∈ M.cellFaces E) :
    M.neighborCell E γ ∉ smallCells M α :=
  h.no_small_neighbors E hE γ hγE hγ (M.neighborCell E γ)
    (M.neighborCell_ne hγ hγE).symm (M.neighborCell_mem_cellFaces hγ hγE)

/-- Internal faces `Γ_h^i(E) = Γ_h(E) ∩ Γ_h^i` belonging to cell `E`. -/
def CutCellMesh.intCellFaces (M : CutCellMesh Ω) (E : M.Cell) : Finset M.Face := by
  classical exact (M.cellFaces E).filter (· ∈ M.intFaces)

/-- Boundary faces `Γ_h^b(E) = Γ_h(E) ∩ Γ_h^b` belonging to cell `E`. -/
def CutCellMesh.extCellFaces (M : CutCellMesh Ω) (E : M.Cell) : Finset M.Face := by
  classical exact (M.cellFaces E).filter (· ∈ M.extFaces)

theorem CutCellMesh.intCellFaces_def (M : CutCellMesh Ω) (E : M.Cell) :
    M.intCellFaces E = (by classical exact (M.cellFaces E).filter (· ∈ M.intFaces)) := by rfl

theorem CutCellMesh.extCellFaces_def (M : CutCellMesh Ω) (E : M.Cell) :
    M.extCellFaces E = (by classical exact (M.cellFaces E).filter (· ∈ M.extFaces)) := by rfl

@[simp, grind =]
theorem CutCellMesh.mem_intCellFaces (M : CutCellMesh Ω) (E : M.Cell) (γ : M.Face) :
    γ ∈ M.intCellFaces E ↔ γ ∈ M.cellFaces E ∧ γ ∈ M.intFaces := by
  classical simp [CutCellMesh.intCellFaces]

@[simp, grind =]
theorem CutCellMesh.mem_extCellFaces (M : CutCellMesh Ω) (E : M.Cell) (γ : M.Face) :
    γ ∈ M.extCellFaces E ↔ γ ∈ M.cellFaces E ∧ γ ∈ M.extFaces := by
  classical simp [CutCellMesh.extCellFaces]

/-- Enumeration of face sums filtered by a predicate `p` via `M.faceAt E`. -/
theorem CutCellMesh.sum_faceAt_filter {G : Type*} [AddCommMonoid G] (M : CutCellMesh Ω)
    (E : M.Cell) (p : M.Face → Prop) [DecidablePred p] (f : M.Face → G) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (M.faceCount E) ↦ p (M.faceAt E i)),
      f (M.faceAt E i) =
    ∑ γ ∈ (M.cellFaces E).filter p, f γ := by
  rw [Finset.sum_filter, Finset.sum_filter, ← M.sum_faceAt E (fun γ ↦ if p γ then f γ else 0)]

/-- Internal-face central flux jump integral written in terms of `M.neighborCell E γ`. -/
theorem intFace_flux_jump_eq_neighborCell (M : CutCellMesh Ω) {r : ℕ} (c : ℝ)
    {γ : M.Face} (hγ : γ ∈ M.intFaces) {E : M.Cell} (hE : γ ∈ M.cellFaces E)
    (u w : DGFunction M r) :
    ∫ y in M.face γ,
      ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (leftTrace M u γ y) +
          dirFlux c (M.faceNormal γ) (rightTrace M u γ y)),
        faceJump M w γ y⟫ ∂μHE[1] =
      cellSurfaceForm M c E γ (u E) (u (M.neighborCell E γ))
        (w E - w (M.neighborCell E γ)) :=
  intFace_flux_jump_eq_cellSurfaceForm M c hγ (M.neighborCell_ne hγ hE).symm hE
    (M.neighborCell_mem_cellFaces hγ hE) u w

/-- Polynomial extension operator `L_E : V_h^r → (P^r(Ω))³` selecting the polynomial
components of `w_h` on cell `E` and extending them globally (`Definition 3`). -/
def extOp (M : CutCellMesh Ω) {r : ℕ} (E : M.Cell) (w : DGFunction M r) : PolyVec r :=
  w E

theorem extOp_def (M : CutCellMesh Ω) {r : ℕ} (E : M.Cell) (w : DGFunction M r) :
    extOp M E w = w E := by rfl

@[simp, grind =]
theorem extOp_zero (M : CutCellMesh Ω) (r : ℕ) (E : M.Cell) :
    extOp M E (0 : DGFunction M r) = 0 := by rfl

@[simp, grind =]
theorem extOp_add (M : CutCellMesh Ω) {r : ℕ} (E : M.Cell) (u v : DGFunction M r) :
    extOp M E (u + v) = extOp M E u + extOp M E v := by rfl

@[simp, grind =]
theorem extOp_sub (M : CutCellMesh Ω) {r : ℕ} (E : M.Cell) (u v : DGFunction M r) :
    extOp M E (u - v) = extOp M E u - extOp M E v := by rfl

@[simp, grind =]
theorem extOp_neg (M : CutCellMesh Ω) {r : ℕ} (E : M.Cell) (u : DGFunction M r) :
    extOp M E (-u) = -extOp M E u := by rfl

@[simp, grind =]
theorem extOp_smul (M : CutCellMesh Ω) {r : ℕ} (E : M.Cell) (a : ℝ) (u : DGFunction M r) :
    extOp M E (a • u) = a • extOp M E u := by rfl

/-- On `x ∈ M.cell E`, evaluating `extOp M E w` agrees with `toL2Fun M w x`. -/
theorem evalPolyVec_extOp_of_mem_cell (M : CutCellMesh Ω) {r : ℕ} (E : M.Cell)
    (w : DGFunction M r) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ M.cell E) :
    evalPolyVec (extOp M E w) x = toL2Fun M w x :=
  (toL2Fun_of_mem_cell M w hx).symm

/-- Well-posedness / uniqueness of the polynomial extension operator `extOp M E w`: any
`p : PolyVec r` agreeing with `toL2Fun M w` on the open cell `M.cell E` equals `extOp M E w`. -/
theorem eq_extOp_of_eqOn_cell (M : CutCellMesh Ω) {r : ℕ} (E : M.Cell)
    (w : DGFunction M r) {p : PolyVec r}
    (hp : ∀ x ∈ M.cell E, evalPolyVec p x = toL2Fun M w x) :
    p = extOp M E w :=
  eq_of_evalPolyVec_eqOn_open (M.isOpen_cell E) (M.cell_nonempty E) fun x hx ↦
    (hp x hx).trans (toL2Fun_of_mem_cell M w hx)

/-- Reflected polynomial extension operator `L_E^γ(w_h) = M_{n_γ}(L_E(w_h))` across a
boundary face `γ` (`Definition 4`, `eq:mirroring-extension-op`). -/
def reflectedExtOp (M : CutCellMesh Ω) {r : ℕ} (E : M.Cell) (γ : M.Face)
    (w : DGFunction M r) : PolyVec r :=
  mirrorPolyVec (M.faceNormal γ) (M.faceOffset γ) (extOp M E w)

theorem reflectedExtOp_def (M : CutCellMesh Ω) {r : ℕ} (E : M.Cell) (γ : M.Face)
    (w : DGFunction M r) :
    reflectedExtOp M E γ w =
      mirrorPolyVec (M.faceNormal γ) (M.faceOffset γ) (extOp M E w) := by rfl

@[simp, grind =]
theorem reflectedExtOp_zero (M : CutCellMesh Ω) (r : ℕ) (E : M.Cell) (γ : M.Face) :
    reflectedExtOp M E γ (0 : DGFunction M r) = 0 := by
  simp [reflectedExtOp_def]

@[simp, grind =]
theorem reflectedExtOp_add (M : CutCellMesh Ω) {r : ℕ} (E : M.Cell) (γ : M.Face)
    (u v : DGFunction M r) :
    reflectedExtOp M E γ (u + v) = reflectedExtOp M E γ u + reflectedExtOp M E γ v := by
  simp [reflectedExtOp_def, map_add]

@[simp, grind =]
theorem reflectedExtOp_sub (M : CutCellMesh Ω) {r : ℕ} (E : M.Cell) (γ : M.Face)
    (u v : DGFunction M r) :
    reflectedExtOp M E γ (u - v) = reflectedExtOp M E γ u - reflectedExtOp M E γ v := by
  simp [reflectedExtOp_def, map_sub]

@[simp, grind =]
theorem reflectedExtOp_neg (M : CutCellMesh Ω) {r : ℕ} (E : M.Cell) (γ : M.Face)
    (u : DGFunction M r) :
    reflectedExtOp M E γ (-u) = -reflectedExtOp M E γ u := by
  simp [reflectedExtOp_def, map_neg]

@[simp, grind =]
theorem reflectedExtOp_smul (M : CutCellMesh Ω) {r : ℕ} (E : M.Cell) (γ : M.Face)
    (a : ℝ) (u : DGFunction M r) :
    reflectedExtOp M E γ (a • u) = a • reflectedExtOp M E γ u := by
  simp [reflectedExtOp_def, map_smul]

/-- On face `γ`, evaluating `reflectedExtOp M E γ w` agrees with pointwise `mirrorState`. -/
theorem evalPolyVec_reflectedExtOp_on_face (M : CutCellMesh Ω) {r : ℕ} (E : M.Cell)
    (γ : M.Face) (w : DGFunction M r) {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ M.face γ) :
    evalPolyVec (reflectedExtOp M E γ w) y =
      mirrorState (M.faceNormal γ) (evalPolyVec (extOp M E w) y) :=
  evalPolyVec_mirrorPolyVec_on_face M (extOp M E w) γ hy

/-- Mirroring `reflectedExtOp M E γ w` across `γ` again recovers `extOp M E w`. -/
@[simp]
theorem mirrorPolyVec_reflectedExtOp (M : CutCellMesh Ω) {r : ℕ} (E : M.Cell)
    (γ : M.Face) (w : DGFunction M r) :
    mirrorPolyVec (M.faceNormal γ) (M.faceOffset γ) (reflectedExtOp M E γ w) = extOp M E w :=
  mirrorPolyVec_involutive (M.faceNormal_norm γ) (M.faceOffset γ) (extOp M E w)

/-- Three-slot index `{E, E_i, E_j}` for the local DoD stencil (`eq: unified extension operator`,
`eq: dod volume term ij`). -/
inductive StencilSlot : Type
  | center
  | first
  | second
  deriving DecidableEq

instance instFintypeStencilSlot : Fintype StencilSlot where
  elems := {.center, .first, .second}
  complete x := by cases x <;> simp

theorem sum_stencilSlot {G : Type*} [AddCommMonoid G] (f : StencilSlot → G) :
    ∑ s : StencilSlot, f s = f .center + f .first + f .second := by
  change ({StencilSlot.center, .first, .second} : Finset StencilSlot).sum f = _
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc]

/-- Stencil weight `ω_ℰ = -1` if `ℰ = E` and `1 / 2` otherwise (`eq: dod volume term ij`). -/
def stencilWeight : StencilSlot → ℝ
  | .center => -1
  | .first => 1 / 2
  | .second => 1 / 2

theorem stencilWeight_def (s : StencilSlot) :
    stencilWeight s =
      match s with
      | .center => -1
      | .first => 1 / 2
      | .second => 1 / 2 := by rfl

@[simp, grind =]
theorem stencilWeight_center : stencilWeight .center = -1 := by rfl

@[simp, grind =]
theorem stencilWeight_first : stencilWeight .first = 1 / 2 := by rfl

@[simp, grind =]
theorem stencilWeight_second : stencilWeight .second = 1 / 2 := by rfl

/-- Unified extension operator `L_ℰ^{ij}` between faces `γ_i` and `γ_j` of cell `E`
(`eq: unified extension operator`). -/
def unifiedExtOp (M : CutCellMesh Ω) {r : ℕ} (E : M.Cell) (i j : Fin (M.faceCount E))
    (slot : StencilSlot) (w : DGFunction M r) : PolyVec r :=
  match slot with
  | .center => extOp M E w
  | .first => by
    classical exact
      if M.faceAt E i ∈ M.intFaces then extOp M (M.neighborCell E (M.faceAt E i)) w
      else reflectedExtOp M (M.neighborCell E (M.faceAt E j)) (M.faceAt E i) w
  | .second => by
    classical exact
      if M.faceAt E j ∈ M.intFaces then extOp M (M.neighborCell E (M.faceAt E j)) w
      else reflectedExtOp M (M.neighborCell E (M.faceAt E i)) (M.faceAt E j) w

theorem unifiedExtOp_def (M : CutCellMesh Ω) {r : ℕ} (E : M.Cell)
    (i j : Fin (M.faceCount E)) (slot : StencilSlot) (w : DGFunction M r) :
    unifiedExtOp M E i j slot w =
      match slot with
      | .center => extOp M E w
      | .first => by
        classical exact
          if M.faceAt E i ∈ M.intFaces then extOp M (M.neighborCell E (M.faceAt E i)) w
          else reflectedExtOp M (M.neighborCell E (M.faceAt E j)) (M.faceAt E i) w
      | .second => by
        classical exact
          if M.faceAt E j ∈ M.intFaces then extOp M (M.neighborCell E (M.faceAt E j)) w
          else reflectedExtOp M (M.neighborCell E (M.faceAt E i)) (M.faceAt E j) w := by rfl

@[simp, grind =]
theorem unifiedExtOp_center (M : CutCellMesh Ω) {r : ℕ} (E : M.Cell)
    (i j : Fin (M.faceCount E)) (w : DGFunction M r) :
    unifiedExtOp M E i j .center w = extOp M E w := by rfl

theorem unifiedExtOp_first_of_int (M : CutCellMesh Ω) {r : ℕ} (E : M.Cell)
    (i j : Fin (M.faceCount E)) (hi : M.faceAt E i ∈ M.intFaces) (w : DGFunction M r) :
    unifiedExtOp M E i j .first w = extOp M (M.neighborCell E (M.faceAt E i)) w := by
  classical rw [unifiedExtOp_def, ite_eq_left_iff.mpr fun h ↦ absurd hi h]

theorem unifiedExtOp_first_of_not_int (M : CutCellMesh Ω) {r : ℕ} (E : M.Cell)
    (i j : Fin (M.faceCount E)) (hi : M.faceAt E i ∉ M.intFaces) (w : DGFunction M r) :
    unifiedExtOp M E i j .first w =
      reflectedExtOp M (M.neighborCell E (M.faceAt E j)) (M.faceAt E i) w := by
  classical rw [unifiedExtOp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hi]

theorem unifiedExtOp_first_of_ext (M : CutCellMesh Ω) {r : ℕ} (E : M.Cell)
    (i j : Fin (M.faceCount E)) (hi : M.faceAt E i ∈ M.extFaces) (w : DGFunction M r) :
    unifiedExtOp M E i j .first w =
      reflectedExtOp M (M.neighborCell E (M.faceAt E j)) (M.faceAt E i) w :=
  unifiedExtOp_first_of_not_int M E i j (M.not_mem_intFaces_of_ext hi) w

theorem unifiedExtOp_second_of_int (M : CutCellMesh Ω) {r : ℕ} (E : M.Cell)
    (i j : Fin (M.faceCount E)) (hj : M.faceAt E j ∈ M.intFaces) (w : DGFunction M r) :
    unifiedExtOp M E i j .second w = extOp M (M.neighborCell E (M.faceAt E j)) w := by
  classical rw [unifiedExtOp_def, ite_eq_left_iff.mpr fun h ↦ absurd hj h]

theorem unifiedExtOp_second_of_not_int (M : CutCellMesh Ω) {r : ℕ} (E : M.Cell)
    (i j : Fin (M.faceCount E)) (hj : M.faceAt E j ∉ M.intFaces) (w : DGFunction M r) :
    unifiedExtOp M E i j .second w =
      reflectedExtOp M (M.neighborCell E (M.faceAt E i)) (M.faceAt E j) w := by
  classical rw [unifiedExtOp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hj]

theorem unifiedExtOp_second_of_ext (M : CutCellMesh Ω) {r : ℕ} (E : M.Cell)
    (i j : Fin (M.faceCount E)) (hj : M.faceAt E j ∈ M.extFaces) (w : DGFunction M r) :
    unifiedExtOp M E i j .second w =
      reflectedExtOp M (M.neighborCell E (M.faceAt E i)) (M.faceAt E j) w :=
  unifiedExtOp_second_of_not_int M E i j (M.not_mem_intFaces_of_ext hj) w

theorem unifiedExtOp_swap_first (M : CutCellMesh Ω) {r : ℕ} (E : M.Cell)
    (i j : Fin (M.faceCount E)) (w : DGFunction M r) :
    unifiedExtOp M E j i .first w = unifiedExtOp M E i j .second w := by rfl

theorem unifiedExtOp_swap_second (M : CutCellMesh Ω) {r : ℕ} (E : M.Cell)
    (i j : Fin (M.faceCount E)) (w : DGFunction M r) :
    unifiedExtOp M E j i .second w = unifiedExtOp M E i j .first w := by rfl

@[simp, grind =]
theorem unifiedExtOp_zero (M : CutCellMesh Ω) (r : ℕ) (E : M.Cell)
    (i j : Fin (M.faceCount E)) (slot : StencilSlot) :
    unifiedExtOp M E i j slot (0 : DGFunction M r) = 0 := by
  classical cases slot <;> simp [unifiedExtOp_def]

@[simp, grind =]
theorem unifiedExtOp_add (M : CutCellMesh Ω) {r : ℕ} (E : M.Cell)
    (i j : Fin (M.faceCount E)) (slot : StencilSlot) (u v : DGFunction M r) :
    unifiedExtOp M E i j slot (u + v) =
      unifiedExtOp M E i j slot u + unifiedExtOp M E i j slot v := by
  classical
  cases slot
  · rfl
  · simp only [unifiedExtOp_def]; split_ifs <;> simp
  · simp only [unifiedExtOp_def]; split_ifs <;> simp

@[simp, grind =]
theorem unifiedExtOp_sub (M : CutCellMesh Ω) {r : ℕ} (E : M.Cell)
    (i j : Fin (M.faceCount E)) (slot : StencilSlot) (u v : DGFunction M r) :
    unifiedExtOp M E i j slot (u - v) =
      unifiedExtOp M E i j slot u - unifiedExtOp M E i j slot v := by
  classical
  cases slot
  · rfl
  · simp only [unifiedExtOp_def]; split_ifs <;> simp
  · simp only [unifiedExtOp_def]; split_ifs <;> simp

@[simp, grind =]
theorem unifiedExtOp_neg (M : CutCellMesh Ω) {r : ℕ} (E : M.Cell)
    (i j : Fin (M.faceCount E)) (slot : StencilSlot) (u : DGFunction M r) :
    unifiedExtOp M E i j slot (-u) = -unifiedExtOp M E i j slot u := by
  classical
  cases slot
  · rfl
  · simp only [unifiedExtOp_def]; split_ifs <;> simp
  · simp only [unifiedExtOp_def]; split_ifs <;> simp

@[simp, grind =]
theorem unifiedExtOp_smul (M : CutCellMesh Ω) {r : ℕ} (E : M.Cell)
    (i j : Fin (M.faceCount E)) (slot : StencilSlot) (a : ℝ) (u : DGFunction M r) :
    unifiedExtOp M E i j slot (a • u) = a • unifiedExtOp M E i j slot u := by
  classical
  cases slot
  · rfl
  · simp only [unifiedExtOp_def]; split_ifs <;> simp
  · simp only [unifiedExtOp_def]; split_ifs <;> simp

end ExtensionOperators

/-! ### 3. Propagation Forms and Example 1 (Central Propagation Forms) -/

section PropagationForms

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- Abstract surface and volume propagation forms `(p_{ij}^E, p_V^E, p_V^{E,*})` on cell `E`
(`Definition 5`, `def: propagation forms`). -/
structure PropagationForms (M : CutCellMesh Ω) (r : ℕ) (c : ℝ) (E : M.Cell) where
  /-- Surface propagation form `p_{ij}^E(u^μ, u^ν, w)`. -/
  surf : Fin (M.faceCount E) → Fin (M.faceCount E) → PolyVec r → PolyVec r → PolyVec r → ℝ
  /-- Volume propagation form `p_V^E(u^μ, u^ν, w)`. -/
  vol : PolyVec r → PolyVec r → PolyVec r → ℝ
  /-- Adjoint volume propagation form `p_V^{E,*}(u^μ, u^ν, w)`. -/
  volAdj : PolyVec r → PolyVec r → PolyVec r → ℝ
  /-- Symmetry of `p_{ij}^E` in its first two arguments. -/
  surf_symm : ∀ i j uμ uν w, surf i j uμ uν w = surf i j uν uμ w
  /-- Symmetry of `p_V^E` in its first two arguments. -/
  vol_symm : ∀ uμ uν w, vol uμ uν w = vol uν uμ w
  /-- Symmetry of `p_V^{E,*}` in its first two arguments. -/
  volAdj_symm : ∀ uμ uν w, volAdj uμ uν w = volAdj uν uμ w
  /-- Additivity of `p_{ij}^E` in its third argument. -/
  surf_add_right : ∀ i j uμ uν w₁ w₂,
    surf i j uμ uν (w₁ + w₂) = surf i j uμ uν w₁ + surf i j uμ uν w₂
  /-- Scalar homogeneity of `p_{ij}^E` in its third argument. -/
  surf_smul_right : ∀ i j a uμ uν w,
    surf i j uμ uν (a • w) = a * surf i j uμ uν w
  /-- Additivity of `p_V^E` in its third argument. -/
  vol_add_right : ∀ uμ uν w₁ w₂,
    vol uμ uν (w₁ + w₂) = vol uμ uν w₁ + vol uμ uν w₂
  /-- Scalar homogeneity of `p_V^E` in its third argument. -/
  vol_smul_right : ∀ a uμ uν w,
    vol uμ uν (a • w) = a * vol uμ uν w
  /-- Additivity of `p_V^{E,*}` in its third argument. -/
  volAdj_add_right : ∀ uμ uν w₁ w₂,
    volAdj uμ uν (w₁ + w₂) = volAdj uμ uν w₁ + volAdj uμ uν w₂
  /-- Scalar homogeneity of `p_V^{E,*}` in its third argument. -/
  volAdj_smul_right : ∀ a uμ uν w,
    volAdj uμ uν (a • w) = a * volAdj uμ uν w
  /-- Property (i) (`eq: propagation balance`): pairwise surface-volume balance for `i ≠ j`. -/
  balance : ∀ i j : Fin (M.faceCount E), i ≠ j → ∀ uμ uν w,
    surf i j uμ uν w + surf j i uμ uν w = vol uμ uν w + volAdj uμ uν w
  /-- Property (ii) (`eq: propagation forms consistency`): incoming neighbor fluxes into face `j`
  sum to the cell-outward surface form `b_{γ_j}^E`. -/
  consistency : ∀ j : Fin (M.faceCount E), ∀ uμ uν w,
    (∑ i ∈ Finset.univ.erase j, surf i j uμ uν w) =
      cellSurfaceForm M c E (M.faceAt E j) uμ uν w

namespace PropagationForms

variable {M : CutCellMesh Ω} {r : ℕ} {c : ℝ} {E : M.Cell}
  (P : PropagationForms M r c E)

@[simp, grind =]
theorem surf_zero_right (i j : Fin (M.faceCount E)) (uμ uν : PolyVec r) :
    P.surf i j uμ uν 0 = 0 := by
  simpa using P.surf_smul_right i j 0 uμ uν 0

theorem surf_neg_right (i j : Fin (M.faceCount E)) (uμ uν w : PolyVec r) :
    P.surf i j uμ uν (-w) = -P.surf i j uμ uν w := by
  rw [← neg_one_smul ℝ w, P.surf_smul_right]; ring

theorem surf_sub_right (i j : Fin (M.faceCount E)) (uμ uν w₁ w₂ : PolyVec r) :
    P.surf i j uμ uν (w₁ - w₂) = P.surf i j uμ uν w₁ - P.surf i j uμ uν w₂ := by
  rw [sub_eq_add_neg, P.surf_add_right, P.surf_neg_right, sub_eq_add_neg]

@[simp, grind =]
theorem vol_zero_right (uμ uν : PolyVec r) : P.vol uμ uν 0 = 0 := by
  simpa using P.vol_smul_right 0 uμ uν 0

theorem vol_neg_right (uμ uν w : PolyVec r) :
    P.vol uμ uν (-w) = -P.vol uμ uν w := by
  rw [← neg_one_smul ℝ w, P.vol_smul_right]; ring

theorem vol_sub_right (uμ uν w₁ w₂ : PolyVec r) :
    P.vol uμ uν (w₁ - w₂) = P.vol uμ uν w₁ - P.vol uμ uν w₂ := by
  rw [sub_eq_add_neg, P.vol_add_right, P.vol_neg_right, sub_eq_add_neg]

@[simp, grind =]
theorem volAdj_zero_right (uμ uν : PolyVec r) : P.volAdj uμ uν 0 = 0 := by
  simpa using P.volAdj_smul_right 0 uμ uν 0

theorem volAdj_neg_right (uμ uν w : PolyVec r) :
    P.volAdj uμ uν (-w) = -P.volAdj uμ uν w := by
  rw [← neg_one_smul ℝ w, P.volAdj_smul_right]; ring

theorem volAdj_sub_right (uμ uν w₁ w₂ : PolyVec r) :
    P.volAdj uμ uν (w₁ - w₂) = P.volAdj uμ uν w₁ - P.volAdj uμ uν w₂ := by
  rw [sub_eq_add_neg, P.volAdj_add_right, P.volAdj_neg_right, sub_eq_add_neg]

end PropagationForms

@[simp, grind =]
theorem fluxDotGrad_zero_left (r : ℕ) (c : ℝ) (w : PolyVec r)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fluxDotGrad c (0 : PolyVec r) w x = 0 := by
  simp [fluxDotGrad_def]

@[simp, grind =]
theorem fluxDotGrad_zero_right (r : ℕ) (c : ℝ) (u : PolyVec r)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fluxDotGrad c u (0 : PolyVec r) x = 0 := by
  simp [fluxDotGrad_def]

theorem fluxDotGrad_add_left {r : ℕ} (c : ℝ) (u₁ u₂ w : PolyVec r)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fluxDotGrad c (u₁ + u₂) w x = fluxDotGrad c u₁ w x + fluxDotGrad c u₂ w x := by
  simp only [fluxDotGrad_def, evalPolyVec_add, map_add, inner_add_left, Finset.sum_add_distrib]

theorem fluxDotGrad_add_right {r : ℕ} (c : ℝ) (u w₁ w₂ : PolyVec r)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fluxDotGrad c u (w₁ + w₂) x = fluxDotGrad c u w₁ x + fluxDotGrad c u w₂ x := by
  simp only [fluxDotGrad_def, polyPartial_add, inner_add_right, Finset.sum_add_distrib]

theorem fluxDotGrad_sub_right {r : ℕ} (c : ℝ) (u w₁ w₂ : PolyVec r)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fluxDotGrad c u (w₁ - w₂) x = fluxDotGrad c u w₁ x - fluxDotGrad c u w₂ x := by
  simp only [fluxDotGrad_def, polyPartial_sub, inner_sub_right, Finset.sum_sub_distrib]

theorem fluxDotGrad_smul_left {r : ℕ} (c a : ℝ) (u w : PolyVec r)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fluxDotGrad c (a • u) w x = a * fluxDotGrad c u w x := by
  simp only [fluxDotGrad_def, evalPolyVec_smul, map_smul, real_inner_smul_left, Finset.mul_sum]

theorem fluxDotGrad_smul_right {r : ℕ} (c a : ℝ) (u w : PolyVec r)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fluxDotGrad c u (a • w) x = a * fluxDotGrad c u w x := by
  simp only [fluxDotGrad_def, polyPartial_smul, real_inner_smul_right, Finset.mul_sum]

@[simp, grind =]
theorem divFlux_zero (r : ℕ) (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    divFlux c (0 : PolyVec r) x = 0 := by
  simp [divFlux_eq_sum_physFlux_polyPartial]

theorem divFlux_add {r : ℕ} (c : ℝ) (u₁ u₂ : PolyVec r) (x : EuclideanSpace ℝ (Fin 2)) :
    divFlux c (u₁ + u₂) x = divFlux c u₁ x + divFlux c u₂ x := by
  simp [divFlux_eq_sum_physFlux_polyPartial, Finset.sum_add_distrib]

theorem divFlux_smul {r : ℕ} (c a : ℝ) (u : PolyVec r) (x : EuclideanSpace ℝ (Fin 2)) :
    divFlux c (a • u) x = a • divFlux c u x := by
  simp [divFlux_eq_sum_physFlux_polyPartial]

private lemma integrableOn_cell_of_continuous' (M : CutCellMesh Ω) (E : M.Cell)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) :
    IntegrableOn f (M.cell E) volume :=
  let ⟨_, hC⟩ := (M.isCompact_closure_cell E).exists_bound_of_continuousOn hf.continuousOn
  Measure.integrableOn_of_bounded
    ((M.isCompact_closure_cell E).measure_lt_top.trans_le' (measure_mono subset_closure)).ne
    hf.aestronglyMeasurable ((ae_restrict_mem (M.measurableSet_cell E)).mono
      fun x hx ↦ hC x (subset_closure hx))

private lemma integrableOn_face_of_continuous' (M : CutCellMesh Ω) (γ : M.Face)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) :
    IntegrableOn f (M.face γ) μHE[1] :=
  let ⟨_, hC⟩ := (M.isCompact_face γ).exists_bound_of_continuousOn hf.continuousOn
  Measure.integrableOn_of_bounded (M.euclideanHausdorffMeasure_face_lt_top γ).ne
    hf.aestronglyMeasurable ((ae_restrict_mem (M.measurableSet_face γ)).mono hC)

theorem cellSurfaceForm_add_pair (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (E : M.Cell)
    (γ : M.Face) (uμ₁ uμ₂ uν₁ uν₂ w : PolyVec r) :
    cellSurfaceForm M c E γ (uμ₁ + uμ₂) (uν₁ + uν₂) w =
      cellSurfaceForm M c E γ uμ₁ uν₁ w + cellSurfaceForm M c E γ uμ₂ uν₂ w := by
  let n := M.outNormal E γ
  have hint (u v : PolyVec r) : IntegrableOn (fun y ↦
      ⟪(1 / 2 : ℝ) • (dirFlux c n (evalPolyVec u y) + dirFlux c n (evalPolyVec v y)),
        evalPolyVec w y⟫) (M.face γ) μHE[1] := by
    refine integrableOn_face_of_continuous' M γ ?_
    exact ((((dirFlux c n).toContinuousLinearMap.continuous.comp (continuous_evalPolyVec u)).add
      ((dirFlux c n).toContinuousLinearMap.continuous.comp
        (continuous_evalPolyVec v))).const_smul (1 / 2 : ℝ)).inner (continuous_evalPolyVec w)
  simp only [cellSurfaceForm_def]
  have hpt : (fun y ↦
      ⟪(1 / 2 : ℝ) • (dirFlux c n (evalPolyVec (uμ₁ + uμ₂) y) +
          dirFlux c n (evalPolyVec (uν₁ + uν₂) y)), evalPolyVec w y⟫) =
      fun y ↦
        ⟪(1 / 2 : ℝ) • (dirFlux c n (evalPolyVec uμ₁ y) + dirFlux c n (evalPolyVec uν₁ y)),
          evalPolyVec w y⟫ +
        ⟪(1 / 2 : ℝ) • (dirFlux c n (evalPolyVec uμ₂ y) + dirFlux c n (evalPolyVec uν₂ y)),
          evalPolyVec w y⟫ := by
    funext y
    simp only [evalPolyVec_add, map_add, smul_add, inner_add_left]
    ring
  rw [hpt, integral_add (hint uμ₁ uν₁) (hint uμ₂ uν₂)]

theorem cellSurfaceForm_smul_pair (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (E : M.Cell)
    (γ : M.Face) (a : ℝ) (uμ uν w : PolyVec r) :
    cellSurfaceForm M c E γ (a • uμ) (a • uν) w =
      a * cellSurfaceForm M c E γ uμ uν w := by
  simp only [cellSurfaceForm_def, evalPolyVec_smul, map_smul, ← smul_add,
    smul_comm (1 / 2 : ℝ) a, real_inner_smul_left, integral_const_mul]

/-- Central surface propagation form `p_{ij}^{E,Z}(u^μ, u^ν, w)` on cell `E` (`Example 1`,
`eq: central surface propagation form`). -/
def centralSurfPropForm (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (E : M.Cell)
    (i j : Fin (M.faceCount E)) (uμ uν w : PolyVec r) : ℝ :=
  let K : ℝ := M.faceCount E
  (1 / (K - 1)) * cellSurfaceForm M c E (M.faceAt E j) uμ uν w
    - ((K - 2) / (K * (K - 1))) * cellSurfaceForm M c E (M.faceAt E i) uμ uν w
    + (1 / (K * (K - 1))) *
        ∑ k ∈ (Finset.univ.erase i).erase j,
          cellSurfaceForm M c E (M.faceAt E k) uμ uν w

/-- Central volume propagation form `p_V^{E,Z}(u^μ, u^ν, w)` on cell `E` (`Example 1`,
`eq: central volume propagation form`). -/
def centralVolPropForm (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (E : M.Cell)
    (uμ uν w : PolyVec r) : ℝ :=
  let K : ℝ := M.faceCount E
  (2 / (K * (K - 1))) *
    ∫ x in M.cell E, (1 / 2 : ℝ) * (fluxDotGrad c uμ w x + fluxDotGrad c uν w x)

/-- Central adjoint volume propagation form `p_V^{E,Z,*}(u^μ, u^ν, w)` on cell `E` (`Example 1`,
`eq: central volume propagation form`). -/
def centralVolAdjPropForm (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (E : M.Cell)
    (uμ uν w : PolyVec r) : ℝ :=
  let K : ℝ := M.faceCount E
  (2 / (K * (K - 1))) *
    ∫ x in M.cell E, (1 / 2 : ℝ) * ⟪divFlux c uμ x + divFlux c uν x, evalPolyVec w x⟫

theorem centralSurfPropForm_def (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (E : M.Cell)
    (i j : Fin (M.faceCount E)) (uμ uν w : PolyVec r) :
    centralSurfPropForm M c E i j uμ uν w =
      let K : ℝ := M.faceCount E
      (1 / (K - 1)) * cellSurfaceForm M c E (M.faceAt E j) uμ uν w
        - ((K - 2) / (K * (K - 1))) * cellSurfaceForm M c E (M.faceAt E i) uμ uν w
        + (1 / (K * (K - 1))) *
            ∑ k ∈ (Finset.univ.erase i).erase j,
              cellSurfaceForm M c E (M.faceAt E k) uμ uν w := by rfl

theorem centralVolPropForm_def (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (E : M.Cell)
    (uμ uν w : PolyVec r) :
    centralVolPropForm M c E uμ uν w =
      let K : ℝ := M.faceCount E
      (2 / (K * (K - 1))) *
        ∫ x in M.cell E, (1 / 2 : ℝ) * (fluxDotGrad c uμ w x + fluxDotGrad c uν w x) := by rfl

theorem centralVolAdjPropForm_def (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (E : M.Cell)
    (uμ uν w : PolyVec r) :
    centralVolAdjPropForm M c E uμ uν w =
      let K : ℝ := M.faceCount E
      (2 / (K * (K - 1))) *
        ∫ x in M.cell E, (1 / 2 : ℝ) * ⟪divFlux c uμ x + divFlux c uν x, evalPolyVec w x⟫ := by
  rfl

/-- Splitting identity (`eq: central propagation form splitting`):
`p_{ij}^{E,Z}(u^μ, u^ν, w) = (1/2) p_{ij}^{E,Z}(u^μ, u^μ, w) + (1/2) p_{ij}^{E,Z}(u^ν, u^ν, w)`. -/
theorem centralSurfPropForm_self_split (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (E : M.Cell)
    (i j : Fin (M.faceCount E)) (uμ uν w : PolyVec r) :
    centralSurfPropForm M c E i j uμ uν w =
      (1 / 2 : ℝ) * centralSurfPropForm M c E i j uμ uμ w +
        (1 / 2 : ℝ) * centralSurfPropForm M c E i j uν uν w := by
  simp only [centralSurfPropForm_def, cellSurfaceForm_self_split M c E _ uμ uν w,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Symmetry `p_{ij}^{E,Z}(u^μ, u^μ, u^ν) = p_{ij}^{E,Z}(u^ν, u^ν, u^μ)`
(`eq: central propagation form symmetry`). -/
theorem centralSurfPropForm_self_symm (M : CutCellMesh Ω) {r : ℕ} (c : ℝ) (E : M.Cell)
    (i j : Fin (M.faceCount E)) (uμ uν : PolyVec r) :
    centralSurfPropForm M c E i j uμ uμ uν = centralSurfPropForm M c E i j uν uν uμ := by
  simp only [centralSurfPropForm_def, cellSurfaceForm_self_symm M c E _ uμ uν]

/-- Example 1 (`exam: central propagation forms`): the central surface and volume propagation
forms satisfy Definition 5 on every polygonal cell `E`. -/
def centralPropForms (M : CutCellMesh Ω) (r : ℕ) (c : ℝ) (E : M.Cell) :
    PropagationForms M r c E where
  surf := centralSurfPropForm M c E
  vol := centralVolPropForm M c E
  volAdj := centralVolAdjPropForm M c E
  surf_symm i j uμ uν w := by
    simp only [centralSurfPropForm_def, cellSurfaceForm_comm M c E _ uμ uν w]
  vol_symm uμ uν w := by
    simp only [centralVolPropForm_def, add_comm (fluxDotGrad c uμ w _) (fluxDotGrad c uν w _)]
  volAdj_symm uμ uν w := by
    simp only [centralVolAdjPropForm_def, add_comm (divFlux c uμ _) (divFlux c uν _)]
  surf_add_right i j uμ uν w₁ w₂ := by
    simp only [centralSurfPropForm_def, cellSurfaceForm_add_right, Finset.sum_add_distrib]
    ring
  surf_smul_right i j a uμ uν w := by
    simp only [centralSurfPropForm_def, cellSurfaceForm_smul_right, ← Finset.mul_sum]
    ring
  vol_add_right uμ uν w₁ w₂ := by
    simp only [centralVolPropForm_def]
    have h1 : IntegrableOn (fun x ↦
        (1 / 2 : ℝ) * (fluxDotGrad c uμ w₁ x + fluxDotGrad c uν w₁ x)) (M.cell E) volume :=
      integrableOn_cell_of_continuous' M E
        (continuous_const.mul ((continuous_fluxDotGrad c uμ w₁).add
          (continuous_fluxDotGrad c uν w₁)))
    have h2 : IntegrableOn (fun x ↦
        (1 / 2 : ℝ) * (fluxDotGrad c uμ w₂ x + fluxDotGrad c uν w₂ x)) (M.cell E) volume :=
      integrableOn_cell_of_continuous' M E
        (continuous_const.mul ((continuous_fluxDotGrad c uμ w₂).add
          (continuous_fluxDotGrad c uν w₂)))
    have hpt : (fun x ↦ (1 / 2 : ℝ) *
        (fluxDotGrad c uμ (w₁ + w₂) x + fluxDotGrad c uν (w₁ + w₂) x)) =
        fun x ↦ (1 / 2 : ℝ) * (fluxDotGrad c uμ w₁ x + fluxDotGrad c uν w₁ x) +
          (1 / 2 : ℝ) * (fluxDotGrad c uμ w₂ x + fluxDotGrad c uν w₂ x) := by
      funext x; simp only [fluxDotGrad_add_right]; ring
    rw [hpt, integral_add h1 h2, mul_add]
  vol_smul_right a uμ uν w := by
    simp only [centralVolPropForm_def]
    have hpt : (fun x ↦ (1 / 2 : ℝ) *
        (fluxDotGrad c uμ (a • w) x + fluxDotGrad c uν (a • w) x)) =
        fun x ↦ a * ((1 / 2 : ℝ) * (fluxDotGrad c uμ w x + fluxDotGrad c uν w x)) := by
      funext x; simp only [fluxDotGrad_smul_right]; ring
    rw [hpt, integral_const_mul]
    ring
  volAdj_add_right uμ uν w₁ w₂ := by
    simp only [centralVolAdjPropForm_def]
    have hdiv : Continuous fun x ↦ divFlux c uμ x + divFlux c uν x :=
      (continuous_divFlux c uμ).add (continuous_divFlux c uν)
    have h1 : IntegrableOn (fun x ↦
        (1 / 2 : ℝ) * ⟪divFlux c uμ x + divFlux c uν x, evalPolyVec w₁ x⟫) (M.cell E) volume :=
      integrableOn_cell_of_continuous' M E
        (continuous_const.mul (hdiv.inner (continuous_evalPolyVec w₁)))
    have h2 : IntegrableOn (fun x ↦
        (1 / 2 : ℝ) * ⟪divFlux c uμ x + divFlux c uν x, evalPolyVec w₂ x⟫) (M.cell E) volume :=
      integrableOn_cell_of_continuous' M E
        (continuous_const.mul (hdiv.inner (continuous_evalPolyVec w₂)))
    have hpt : (fun x ↦ (1 / 2 : ℝ) *
        ⟪divFlux c uμ x + divFlux c uν x, evalPolyVec (w₁ + w₂) x⟫) =
        fun x ↦ (1 / 2 : ℝ) * ⟪divFlux c uμ x + divFlux c uν x, evalPolyVec w₁ x⟫ +
          (1 / 2 : ℝ) * ⟪divFlux c uμ x + divFlux c uν x, evalPolyVec w₂ x⟫ := by
      funext x; simp only [evalPolyVec_add, inner_add_right]; ring
    rw [hpt, integral_add h1 h2, mul_add]
  volAdj_smul_right a uμ uν w := by
    simp only [centralVolAdjPropForm_def]
    have hpt : (fun x ↦ (1 / 2 : ℝ) *
        ⟪divFlux c uμ x + divFlux c uν x, evalPolyVec (a • w) x⟫) =
        fun x ↦ a * ((1 / 2 : ℝ) * ⟪divFlux c uμ x + divFlux c uν x, evalPolyVec w x⟫) := by
      funext x; simp only [evalPolyVec_smul, real_inner_smul_right]; ring
    rw [hpt, integral_const_mul]
    ring
  balance i j hij uμ uν w := by
    have h3 : 3 ≤ M.faceCount E := M.three_le_faceCount E
    let K : ℝ := M.faceCount E
    have hK_ge3 : (3 : ℝ) ≤ K := by dsimp [K]; exact_mod_cast h3
    have hK_ne : K ≠ 0 := by linarith
    have hKm1_ne : K - 1 ≠ 0 := by linarith
    let b : Fin (M.faceCount E) → ℝ :=
      fun k ↦ cellSurfaceForm M c E (M.faceAt E k) uμ uν w
    have hcomm : (Finset.univ.erase j).erase i = (Finset.univ.erase i).erase j :=
      Finset.erase_right_comm
    have hdecomp : ∑ k : Fin (M.faceCount E), b k =
        b i + b j + ∑ k ∈ (Finset.univ.erase i).erase j, b k := by
      have hj_mem : j ∈ (Finset.univ : Finset (Fin (M.faceCount E))).erase i :=
        Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
      have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin (M.faceCount E))) b
        (Finset.mem_univ i)
      have h2 := Finset.add_sum_erase ((Finset.univ : Finset (Fin (M.faceCount E))).erase i) b
        hj_mem
      linarith
    have hlhs : centralSurfPropForm M c E i j uμ uν w +
        centralSurfPropForm M c E j i uμ uν w =
        (2 / (K * (K - 1))) * ∑ k : Fin (M.faceCount E), b k := by
      simp only [centralSurfPropForm_def]
      change (1 / (K - 1)) * b j - ((K - 2) / (K * (K - 1))) * b i +
          (1 / (K * (K - 1))) * (∑ k ∈ (Finset.univ.erase i).erase j, b k) +
          ((1 / (K - 1)) * b i - ((K - 2) / (K * (K - 1))) * b j +
          (1 / (K * (K - 1))) * (∑ k ∈ (Finset.univ.erase j).erase i, b k)) =
          (2 / (K * (K - 1))) * ∑ k : Fin (M.faceCount E), b k
      rw [hcomm, hdecomp]
      field_simp
      ring
    rw [hlhs]
    have hsum : ∑ k : Fin (M.faceCount E), b k =
        (∫ x in M.cell E, (1 / 2 : ℝ) * (fluxDotGrad c uμ w x + fluxDotGrad c uν w x)) +
          ∫ x in M.cell E,
            (1 / 2 : ℝ) * ⟪divFlux c uμ x + divFlux c uν x, evalPolyVec w x⟫ := by
      dsimp [b]
      rw [M.sum_faceAt E (fun γ ↦ cellSurfaceForm M c E γ uμ uν w),
        cellSurfaceForm_sum_eq_int_by_parts M c E uμ uν w]
    rw [hsum, mul_add]
    rfl
  consistency j uμ uν w := by
    have h3 : 3 ≤ M.faceCount E := M.three_le_faceCount E
    let K : ℝ := M.faceCount E
    have hK_ge3 : (3 : ℝ) ≤ K := by dsimp [K]; exact_mod_cast h3
    have hK_ne : K ≠ 0 := by linarith
    have hKm1_ne : K - 1 ≠ 0 := by linarith
    let S : Finset (Fin (M.faceCount E)) := Finset.univ.erase j
    let b : Fin (M.faceCount E) → ℝ :=
      fun k ↦ cellSurfaceForm M c E (M.faceAt E k) uμ uν w
    have hS_card : (S.card : ℝ) = K - 1 := by
      have hc : S.card = M.faceCount E - 1 := by
        simp [S, Finset.card_erase_of_mem]
      rw [hc, Nat.cast_sub (by omega)]
      simp [K]
    have hS_erase_card : ∀ k ∈ S, ((S.erase k).card : ℝ) = K - 2 := fun k hk ↦ by
      have hc : (S.erase k).card = M.faceCount E - 2 := by
        rw [Finset.card_erase_of_mem hk]
        simp [S, Finset.card_erase_of_mem]
        omega
      rw [hc, Nat.cast_sub (by omega)]
      norm_num [K]
    have hdouble :
        ∑ i ∈ S, ∑ k ∈ (Finset.univ.erase i).erase j, b k =
          (K - 2) * ∑ k ∈ S, b k := by
      have hinner : ∀ i ∈ S,
          ∑ k ∈ (Finset.univ.erase i).erase j, b k =
            ∑ k ∈ S, if k = i then 0 else b k := fun i hi ↦ by
        rw [Finset.erase_right_comm]
        have hsplit := Finset.add_sum_erase S (fun k ↦ if k = i then (0 : ℝ) else b k) hi
        simp only [ite_true, zero_add] at hsplit
        rw [← hsplit]
        exact Finset.sum_congr rfl fun k hk ↦
          (ite_eq_right_iff.mpr fun hki ↦ absurd hki (Finset.mem_erase.1 hk).1).symm
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      have houter : ∀ k ∈ S,
          (∑ i ∈ S, if k = i then 0 else b k) = (K - 2) * b k := fun k hk ↦ by
        have hsplit := Finset.add_sum_erase S (fun i ↦ if k = i then (0 : ℝ) else b k) hk
        simp only [ite_true, zero_add] at hsplit
        have heq : (∑ i ∈ S.erase k, if k = i then (0 : ℝ) else b k) =
            ∑ i ∈ S.erase k, b k :=
          Finset.sum_congr rfl fun i hi ↦
            ite_eq_right_iff.mpr fun hki ↦ absurd hki.symm (Finset.mem_erase.1 hi).1
        rw [← hsplit, heq, Finset.sum_const, nsmul_eq_mul, hS_erase_card k hk]
      rw [Finset.sum_congr rfl houter, ← Finset.mul_sum]
    change ∑ i ∈ S, centralSurfPropForm M c E i j uμ uν w = b j
    simp only [centralSurfPropForm_def]
    change ∑ i ∈ S, ((1 / (K - 1)) * b j - ((K - 2) / (K * (K - 1))) * b i +
        (1 / (K * (K - 1))) * ∑ k ∈ (Finset.univ.erase i).erase j, b k) = b j
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      hS_card, ← Finset.mul_sum, ← Finset.mul_sum, hdouble]
    field_simp
    ring

@[simp, grind =]
theorem centralPropForms_surf (M : CutCellMesh Ω) (r : ℕ) (c : ℝ) (E : M.Cell) :
    (centralPropForms M r c E).surf = centralSurfPropForm M c E := by rfl

@[simp, grind =]
theorem centralPropForms_vol (M : CutCellMesh Ω) (r : ℕ) (c : ℝ) (E : M.Cell) :
    (centralPropForms M r c E).vol = centralVolPropForm M c E := by rfl

@[simp, grind =]
theorem centralPropForms_volAdj (M : CutCellMesh Ω) (r : ℕ) (c : ℝ) (E : M.Cell) :
    (centralPropForms M r c E).volAdj = centralVolAdjPropForm M c E := by rfl

end PropagationForms

/-! ### 4. Cell Capacity, Stabilization Parameter, and DoD Stabilization Terms -/

section StabilizationTerms

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- Every cell `E` has a nonempty set of faces `M.cellFaces E`. -/
theorem CutCellMesh.cellFaces_nonempty (M : CutCellMesh Ω) (E : M.Cell) :
    (M.cellFaces E).Nonempty :=
  Finset.card_pos.1 (M.faceCount_def E ▸ lt_of_lt_of_le (by norm_num) (M.three_le_faceCount E))

/-- Maximum 1D length `max_{γ ∈ Γ_h(E)} |γ|` among the faces of cell `E`. -/
def CutCellMesh.maxFaceMeasure (M : CutCellMesh Ω) (E : M.Cell) : ℝ :=
  (M.cellFaces E).sup' (M.cellFaces_nonempty E) M.faceMeasure

theorem CutCellMesh.maxFaceMeasure_def (M : CutCellMesh Ω) (E : M.Cell) :
    M.maxFaceMeasure E = (M.cellFaces E).sup' (M.cellFaces_nonempty E) M.faceMeasure := by rfl

theorem CutCellMesh.faceMeasure_le_maxFaceMeasure (M : CutCellMesh Ω) {E : M.Cell}
    {γ : M.Face} (hγ : γ ∈ M.cellFaces E) :
    M.faceMeasure γ ≤ M.maxFaceMeasure E :=
  Finset.le_sup' M.faceMeasure hγ

theorem CutCellMesh.maxFaceMeasure_le_iff (M : CutCellMesh Ω) (E : M.Cell) (B : ℝ) :
    M.maxFaceMeasure E ≤ B ↔ ∀ γ ∈ M.cellFaces E, M.faceMeasure γ ≤ B :=
  Finset.sup'_le_iff (M.cellFaces_nonempty E) M.faceMeasure

theorem CutCellMesh.maxFaceMeasure_pos (M : CutCellMesh Ω) (E : M.Cell) :
    0 < M.maxFaceMeasure E := by
  obtain ⟨γ, hγ⟩ := M.cellFaces_nonempty E
  exact (M.faceMeasure_pos γ).trans_le (M.faceMeasure_le_maxFaceMeasure hγ)

/-- Cell capacity `κ_E(Δt) = (1 / (2r + 1)) * (|E| / (Δt c max_{i ∈ I(E)} |γ_i|))`
(`Definition 6`). -/
def cellCapacity (M : CutCellMesh Ω) (r : ℕ) (c dt : ℝ) (E : M.Cell) : ℝ :=
  (1 / (2 * (r : ℝ) + 1)) * (M.cellMeasure E / (dt * c * M.maxFaceMeasure E))

theorem cellCapacity_def (M : CutCellMesh Ω) (r : ℕ) (c dt : ℝ) (E : M.Cell) :
    cellCapacity M r c dt E =
      (1 / (2 * (r : ℝ) + 1)) * (M.cellMeasure E / (dt * c * M.maxFaceMeasure E)) := by rfl

theorem cellCapacity_pos (M : CutCellMesh Ω) (r : ℕ) {c dt : ℝ}
    (hc : 0 < c) (hdt : 0 < dt) (E : M.Cell) :
    0 < cellCapacity M r c dt E := by
  rw [cellCapacity_def]
  have hcell := M.cellMeasure_pos E
  have hface := M.maxFaceMeasure_pos E
  positivity

/-- Stabilization parameter `η_E(Δt) = 1 - κ_E(Δt)` (`Definition 6`). -/
def stabParam (M : CutCellMesh Ω) (r : ℕ) (c dt : ℝ) (E : M.Cell) : ℝ :=
  1 - cellCapacity M r c dt E

theorem stabParam_def (M : CutCellMesh Ω) (r : ℕ) (c dt : ℝ) (E : M.Cell) :
    stabParam M r c dt E = 1 - cellCapacity M r c dt E := by rfl

theorem stabParam_lt_one (M : CutCellMesh Ω) (r : ℕ) {c dt : ℝ}
    (hc : 0 < c) (hdt : 0 < dt) (E : M.Cell) :
    stabParam M r c dt E < 1 := by
  linarith [cellCapacity_pos M r hc hdt E, stabParam_def M r c dt E]

theorem stabParam_nonneg_iff (M : CutCellMesh Ω) (r : ℕ) (c dt : ℝ) (E : M.Cell) :
    0 ≤ stabParam M r c dt E ↔ cellCapacity M r c dt E ≤ 1 := by
  rw [stabParam_def, sub_nonneg]

theorem stabParam_mem_Icc_of_cellCapacity_le_one (M : CutCellMesh Ω) (r : ℕ) {c dt : ℝ}
    (hc : 0 < c) (hdt : 0 < dt) {E : M.Cell} (hcap : cellCapacity M r c dt E ≤ 1) :
    stabParam M r c dt E ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(stabParam_nonneg_iff M r c dt E).2 hcap, (stabParam_lt_one M r hc hdt E).le⟩

/-- Pairwise central surface DoD stabilization term `J_{h,ij}^{0,E}(u_h, w_h)` between face
indices `i` and `j` on cell `E` (`Definition 7`, inner-inner and boundary-inner formulas). -/
def dodPairSurfTerm (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} {E : M.Cell}
    (P : PropagationForms M r c E) (i j : Fin (M.faceCount E)) (u w : DGFunction M r) : ℝ :=
  let ui := unifiedExtOp M E i j .first u
  let uj := unifiedExtOp M E i j .second u
  let wj : PolyVec r := by
    classical exact
      (if M.faceAt E j ∈ M.intFaces then
        extOp M E w - extOp M (M.neighborCell E (M.faceAt E j)) w
      else extOp M E w)
  let wi : PolyVec r := by
    classical exact
      (if M.faceAt E i ∈ M.intFaces then
        extOp M E w - extOp M (M.neighborCell E (M.faceAt E i)) w
      else extOp M E w)
  P.surf i j ui uj wj + P.surf j i ui uj wi

theorem dodPairSurfTerm_def (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} {E : M.Cell}
    (P : PropagationForms M r c E) (i j : Fin (M.faceCount E)) (u w : DGFunction M r) :
    dodPairSurfTerm M P i j u w =
      let ui := unifiedExtOp M E i j .first u
      let uj := unifiedExtOp M E i j .second u
      let wj : PolyVec r := by
        classical exact
          (if M.faceAt E j ∈ M.intFaces then
            extOp M E w - extOp M (M.neighborCell E (M.faceAt E j)) w
          else extOp M E w)
      let wi : PolyVec r := by
        classical exact
          (if M.faceAt E i ∈ M.intFaces then
            extOp M E w - extOp M (M.neighborCell E (M.faceAt E i)) w
          else extOp M E w)
      P.surf i j ui uj wj + P.surf j i ui uj wi := by rfl

/-- Explicit formula for `dodPairSurfTerm` when both `γ_i` and `γ_j` are internal faces. -/
theorem dodPairSurfTerm_of_int_int (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} {E : M.Cell}
    (P : PropagationForms M r c E) {i j : Fin (M.faceCount E)}
    (hi : M.faceAt E i ∈ M.intFaces) (hj : M.faceAt E j ∈ M.intFaces) (u w : DGFunction M r) :
    dodPairSurfTerm M P i j u w =
      P.surf i j (extOp M (M.neighborCell E (M.faceAt E i)) u)
        (extOp M (M.neighborCell E (M.faceAt E j)) u)
        (extOp M E w - extOp M (M.neighborCell E (M.faceAt E j)) w) +
      P.surf j i (extOp M (M.neighborCell E (M.faceAt E i)) u)
        (extOp M (M.neighborCell E (M.faceAt E j)) u)
        (extOp M E w - extOp M (M.neighborCell E (M.faceAt E i)) w) := by
  classical
  rw [dodPairSurfTerm_def, unifiedExtOp_first_of_int M E i j hi,
    unifiedExtOp_second_of_int M E i j hj,
    ite_eq_left_iff.mpr fun h ↦ absurd hj h, ite_eq_left_iff.mpr fun h ↦ absurd hi h]

/-- Explicit formula for `dodPairSurfTerm` when `γ_i ∈ M.extFaces` and `γ_j ∈ M.intFaces`. -/
theorem dodPairSurfTerm_of_ext_int (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} {E : M.Cell}
    (P : PropagationForms M r c E) {i j : Fin (M.faceCount E)}
    (hi : M.faceAt E i ∈ M.extFaces) (hj : M.faceAt E j ∈ M.intFaces) (u w : DGFunction M r) :
    dodPairSurfTerm M P i j u w =
      P.surf i j (reflectedExtOp M (M.neighborCell E (M.faceAt E j)) (M.faceAt E i) u)
        (extOp M (M.neighborCell E (M.faceAt E j)) u)
        (extOp M E w - extOp M (M.neighborCell E (M.faceAt E j)) w) +
      P.surf j i (reflectedExtOp M (M.neighborCell E (M.faceAt E j)) (M.faceAt E i) u)
        (extOp M (M.neighborCell E (M.faceAt E j)) u) (extOp M E w) := by
  classical
  have hni := M.not_mem_intFaces_of_ext hi
  rw [dodPairSurfTerm_def, unifiedExtOp_first_of_ext M E i j hi,
    unifiedExtOp_second_of_int M E i j hj,
    ite_eq_left_iff.mpr fun h ↦ absurd hj h, ite_eq_right_iff.mpr fun h ↦ absurd h hni]

/-- Explicit formula for `dodPairSurfTerm` when `γ_i ∈ M.intFaces` and `γ_j ∈ M.extFaces`. -/
theorem dodPairSurfTerm_of_int_ext (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} {E : M.Cell}
    (P : PropagationForms M r c E) {i j : Fin (M.faceCount E)}
    (hi : M.faceAt E i ∈ M.intFaces) (hj : M.faceAt E j ∈ M.extFaces) (u w : DGFunction M r) :
    dodPairSurfTerm M P i j u w =
      P.surf i j (extOp M (M.neighborCell E (M.faceAt E i)) u)
        (reflectedExtOp M (M.neighborCell E (M.faceAt E i)) (M.faceAt E j) u) (extOp M E w) +
      P.surf j i (extOp M (M.neighborCell E (M.faceAt E i)) u)
        (reflectedExtOp M (M.neighborCell E (M.faceAt E i)) (M.faceAt E j) u)
        (extOp M E w - extOp M (M.neighborCell E (M.faceAt E i)) w) := by
  classical
  have hnj := M.not_mem_intFaces_of_ext hj
  rw [dodPairSurfTerm_def, unifiedExtOp_first_of_int M E i j hi,
    unifiedExtOp_second_of_ext M E i j hj,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnj, ite_eq_left_iff.mpr fun h ↦ absurd hi h]

/-- Symmetry `J_{h,ij}^{0,E}(u_h, w_h) = J_{h,ji}^{0,E}(u_h, w_h)` in the face pair `(i, j)`. -/
theorem dodPairSurfTerm_symm (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} {E : M.Cell}
    (P : PropagationForms M r c E) (i j : Fin (M.faceCount E)) (u w : DGFunction M r) :
    dodPairSurfTerm M P i j u w = dodPairSurfTerm M P j i u w := by
  by_cases hij : i = j
  · subst hij; rfl
  simp only [dodPairSurfTerm_def, unifiedExtOp_swap_first M E i j,
    unifiedExtOp_swap_second M E i j]
  let ui := unifiedExtOp M E i j .first u
  let uj := unifiedExtOp M E i j .second u
  let wi : PolyVec r := by
    classical exact
      (if M.faceAt E i ∈ M.intFaces then
        extOp M E w - extOp M (M.neighborCell E (M.faceAt E i)) w
      else extOp M E w)
  let wj : PolyVec r := by
    classical exact
      (if M.faceAt E j ∈ M.intFaces then
        extOp M E w - extOp M (M.neighborCell E (M.faceAt E j)) w
      else extOp M E w)
  linarith [P.surf_symm i j ui uj wj, P.surf_symm j i ui uj wi]

@[simp, grind =]
theorem dodPairSurfTerm_zero_right (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} {E : M.Cell}
    (P : PropagationForms M r c E) (i j : Fin (M.faceCount E)) (u : DGFunction M r) :
    dodPairSurfTerm M P i j u 0 = 0 := by
  classical simp [dodPairSurfTerm_def]

/-- Cellwise central surface DoD stabilization term `J_h^{0,E}(u_h, w_h)`
(`eq: dod cell term a0`). -/
def dodCellSurfTerm (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} (dt : ℝ) {E : M.Cell}
    (P : PropagationForms M r c E) (u w : DGFunction M r) : ℝ :=
  stabParam M r c dt E *
    (∑ p ∈ Finset.univ.filter (fun p : Fin (M.faceCount E) × Fin (M.faceCount E) ↦ p.1 < p.2),
      dodPairSurfTerm M P p.1 p.2 u w)
  - stabParam M r c dt E *
    (∑ γ ∈ M.intCellFaces E, ∫ y in M.face γ,
      ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (leftTrace M u γ y) +
          dirFlux c (M.faceNormal γ) (rightTrace M u γ y)), faceJump M w γ y⟫ ∂μHE[1])
  - stabParam M r c dt E *
    (∑ γ ∈ M.extCellFaces E, ∫ y in M.face γ,
      ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (evalPolyVec (u E) y) +
          dirFlux c (M.faceNormal γ) (mirrorState (M.faceNormal γ) (evalPolyVec (u E) y))),
        evalPolyVec (w E) y⟫ ∂μHE[1])

theorem dodCellSurfTerm_def (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} (dt : ℝ) {E : M.Cell}
    (P : PropagationForms M r c E) (u w : DGFunction M r) :
    dodCellSurfTerm M dt P u w =
      stabParam M r c dt E *
        (∑ p ∈ Finset.univ.filter (fun p : Fin (M.faceCount E) × Fin (M.faceCount E) ↦ p.1 < p.2),
          dodPairSurfTerm M P p.1 p.2 u w)
      - stabParam M r c dt E *
        (∑ γ ∈ M.intCellFaces E, ∫ y in M.face γ,
          ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (leftTrace M u γ y) +
              dirFlux c (M.faceNormal γ) (rightTrace M u γ y)), faceJump M w γ y⟫ ∂μHE[1])
      - stabParam M r c dt E *
        (∑ γ ∈ M.extCellFaces E, ∫ y in M.face γ,
          ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (evalPolyVec (u E) y) +
              dirFlux c (M.faceNormal γ) (mirrorState (M.faceNormal γ) (evalPolyVec (u E) y))),
            evalPolyVec (w E) y⟫ ∂μHE[1]) := by rfl

/-- Representation of `dodCellSurfTerm` expressing all subtracted face integrals via cell-outward
`cellSurfaceForm` indexed by `j : Fin (M.faceCount E)`. -/
theorem dodCellSurfTerm_eq_cellSurfaceForm (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} (dt : ℝ)
    {E : M.Cell} (P : PropagationForms M r c E) (u w : DGFunction M r) :
    dodCellSurfTerm M dt P u w =
      stabParam M r c dt E *
        (∑ p ∈ Finset.univ.filter (fun p : Fin (M.faceCount E) × Fin (M.faceCount E) ↦ p.1 < p.2),
          dodPairSurfTerm M P p.1 p.2 u w)
      - stabParam M r c dt E *
        (∑ j ∈ (by classical exact
            Finset.univ.filter (fun j : Fin (M.faceCount E) ↦ M.faceAt E j ∈ M.intFaces)),
          cellSurfaceForm M c E (M.faceAt E j) (extOp M E u)
            (extOp M (M.neighborCell E (M.faceAt E j)) u)
            (extOp M E w - extOp M (M.neighborCell E (M.faceAt E j)) w))
      - stabParam M r c dt E *
        (∑ j ∈ (by classical exact
            Finset.univ.filter (fun j : Fin (M.faceCount E) ↦ M.faceAt E j ∈ M.extFaces)),
          cellSurfaceForm M c E (M.faceAt E j) (extOp M E u)
            (reflectedExtOp M E (M.faceAt E j) u) (extOp M E w)) := by
  classical
  have hint_eq :
      (∑ γ ∈ M.intCellFaces E, ∫ y in M.face γ,
        ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (leftTrace M u γ y) +
            dirFlux c (M.faceNormal γ) (rightTrace M u γ y)), faceJump M w γ y⟫ ∂μHE[1]) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (M.faceCount E) ↦ M.faceAt E j ∈ M.intFaces),
        cellSurfaceForm M c E (M.faceAt E j) (extOp M E u)
          (extOp M (M.neighborCell E (M.faceAt E j)) u)
          (extOp M E w - extOp M (M.neighborCell E (M.faceAt E j)) w) := by
    change (∑ γ ∈ (M.cellFaces E).filter (· ∈ M.intFaces), _) = _
    rw [← M.sum_faceAt_filter E (· ∈ M.intFaces) fun γ ↦ ∫ y in M.face γ,
      ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (leftTrace M u γ y) +
          dirFlux c (M.faceNormal γ) (rightTrace M u γ y)), faceJump M w γ y⟫ ∂μHE[1]]
    exact Finset.sum_congr rfl fun j hj ↦
      intFace_flux_jump_eq_neighborCell M c (Finset.mem_filter.1 hj).2 (M.faceAt_mem E j) u w
  have hext_eq :
      (∑ γ ∈ M.extCellFaces E, ∫ y in M.face γ,
        ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (evalPolyVec (u E) y) +
            dirFlux c (M.faceNormal γ) (mirrorState (M.faceNormal γ) (evalPolyVec (u E) y))),
          evalPolyVec (w E) y⟫ ∂μHE[1]) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (M.faceCount E) ↦ M.faceAt E j ∈ M.extFaces),
        cellSurfaceForm M c E (M.faceAt E j) (extOp M E u)
          (reflectedExtOp M E (M.faceAt E j) u) (extOp M E w) := by
    change (∑ γ ∈ (M.cellFaces E).filter (· ∈ M.extFaces), _) = _
    rw [← M.sum_faceAt_filter E (· ∈ M.extFaces) fun γ ↦ ∫ y in M.face γ,
      ⟪(1 / 2 : ℝ) • (dirFlux c (M.faceNormal γ) (evalPolyVec (u E) y) +
          dirFlux c (M.faceNormal γ) (mirrorState (M.faceNormal γ) (evalPolyVec (u E) y))),
        evalPolyVec (w E) y⟫ ∂μHE[1]]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [cellSurfaceForm_eq_surfaceForm_of_mem_extFaces M c (Finset.mem_filter.1 hj).2
      (M.faceAt_mem E j), surfaceForm_def]
    exact setIntegral_congr_fun (M.measurableSet_face (M.faceAt E j)) fun y hy ↦ by
      rw [evalPolyVec_reflectedExtOp_on_face M E (M.faceAt E j) u hy, extOp_def, extOp_def]
  rw [dodCellSurfTerm_def, hint_eq, hext_eq]

/-- Pairwise central volume DoD stabilization term `J_{h,ij}^{1,E}(u_h, w_h)`
(`eq: dod volume term ij`). -/
def dodPairVolTerm (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} {E : M.Cell}
    (P : PropagationForms M r c E) (i j : Fin (M.faceCount E)) (u w : DGFunction M r) : ℝ :=
  let K : ℝ := M.faceCount E
  let ui := unifiedExtOp M E i j .first u
  let uj := unifiedExtOp M E i j .second u
  let wi := unifiedExtOp M E i j .first w
  let wj := unifiedExtOp M E i j .second w
  (∑ s : StencilSlot, stencilWeight s *
      (P.vol ui uj (unifiedExtOp M E i j s w) - (2 / (K * (K - 1))) *
        ∫ x in M.cell E, fluxDotGrad c (unifiedExtOp M E i j s u) (unifiedExtOp M E i j s w) x)) +
    ∑ s : StencilSlot, stencilWeight s * P.volAdj wi wj (unifiedExtOp M E i j s u)

theorem dodPairVolTerm_def (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} {E : M.Cell}
    (P : PropagationForms M r c E) (i j : Fin (M.faceCount E)) (u w : DGFunction M r) :
    dodPairVolTerm M P i j u w =
      let K : ℝ := M.faceCount E
      let ui := unifiedExtOp M E i j .first u
      let uj := unifiedExtOp M E i j .second u
      let wi := unifiedExtOp M E i j .first w
      let wj := unifiedExtOp M E i j .second w
      (∑ s : StencilSlot, stencilWeight s *
          (P.vol ui uj (unifiedExtOp M E i j s w) - (2 / (K * (K - 1))) *
            ∫ x in M.cell E,
              fluxDotGrad c (unifiedExtOp M E i j s u) (unifiedExtOp M E i j s w) x)) +
        ∑ s : StencilSlot, stencilWeight s * P.volAdj wi wj (unifiedExtOp M E i j s u) := by rfl

theorem dodPairVolTerm_symm (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} {E : M.Cell}
    (P : PropagationForms M r c E) (i j : Fin (M.faceCount E)) (u w : DGFunction M r) :
    dodPairVolTerm M P i j u w = dodPairVolTerm M P j i u w := by
  by_cases hij : i = j
  · subst hij; rfl
  simp only [dodPairVolTerm_def, sum_stencilSlot, stencilWeight_center, stencilWeight_first,
    stencilWeight_second, unifiedExtOp_center, unifiedExtOp_swap_first M E i j,
    unifiedExtOp_swap_second M E i j]
  let ui := unifiedExtOp M E i j .first u
  let uj := unifiedExtOp M E i j .second u
  let wi := unifiedExtOp M E i j .first w
  let wj := unifiedExtOp M E i j .second w
  linarith [P.vol_symm ui uj (extOp M E w), P.vol_symm ui uj wi, P.vol_symm ui uj wj,
    P.volAdj_symm wi wj (extOp M E u), P.volAdj_symm wi wj ui, P.volAdj_symm wi wj uj]

/-- Cellwise central volume DoD stabilization term `J_h^{1,E}(u_h, w_h)`
(`eq: dod cell term a1`). -/
def dodCellVolTerm (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} (dt : ℝ) {E : M.Cell}
    (P : PropagationForms M r c E) (u w : DGFunction M r) : ℝ :=
  stabParam M r c dt E *
    ∑ p ∈ Finset.univ.filter (fun p : Fin (M.faceCount E) × Fin (M.faceCount E) ↦ p.1 < p.2),
      dodPairVolTerm M P p.1 p.2 u w

theorem dodCellVolTerm_def (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} (dt : ℝ) {E : M.Cell}
    (P : PropagationForms M r c E) (u w : DGFunction M r) :
    dodCellVolTerm M dt P u w =
      stabParam M r c dt E *
        ∑ p ∈ Finset.univ.filter (fun p : Fin (M.faceCount E) × Fin (M.faceCount E) ↦ p.1 < p.2),
          dodPairVolTerm M P p.1 p.2 u w := by rfl

/-- Pairwise neighbor dissipative DoD stabilization term `J_{ij}^{s,E}(u_h, w_h)`
(`eq: dod neighbor dissipation`). -/
def dodPairDissTerm (M : CutCellMesh Ω) {r : ℕ} (S : DiffusiveOp) (E : M.Cell)
    (i j : Fin (M.faceCount E)) (u w : DGFunction M r) : ℝ :=
  let ui := unifiedExtOp M E i j .first u
  let uj := unifiedExtOp M E i j .second u
  let wi := unifiedExtOp M E i j .first w
  let wj := unifiedExtOp M E i j .second w
  (1 / 6 : ℝ) * (∑ γ ∈ M.cellFaces E, ∫ y in M.face γ,
      ⟪S.eval (M.faceNormal γ) (evalPolyVec ui y) (evalPolyVec uj y),
        evalPolyVec (wi - wj) y⟫ ∂μHE[1]) +
    (1 / 6 : ℝ) * ∑ γ ∈ M.cellFaces E, ∫ y in M.face γ,
      ⟪S.eval (M.faceNormal γ) (evalPolyVec uj y) (evalPolyVec ui y),
        evalPolyVec (wj - wi) y⟫ ∂μHE[1]

theorem dodPairDissTerm_def (M : CutCellMesh Ω) {r : ℕ} (S : DiffusiveOp) (E : M.Cell)
    (i j : Fin (M.faceCount E)) (u w : DGFunction M r) :
    dodPairDissTerm M S E i j u w =
      let ui := unifiedExtOp M E i j .first u
      let uj := unifiedExtOp M E i j .second u
      let wi := unifiedExtOp M E i j .first w
      let wj := unifiedExtOp M E i j .second w
      (1 / 6 : ℝ) * (∑ γ ∈ M.cellFaces E, ∫ y in M.face γ,
          ⟪S.eval (M.faceNormal γ) (evalPolyVec ui y) (evalPolyVec uj y),
            evalPolyVec (wi - wj) y⟫ ∂μHE[1]) +
        (1 / 6 : ℝ) * ∑ γ ∈ M.cellFaces E, ∫ y in M.face γ,
          ⟪S.eval (M.faceNormal γ) (evalPolyVec uj y) (evalPolyVec ui y),
            evalPolyVec (wj - wi) y⟫ ∂μHE[1] := by rfl

theorem dodPairDissTerm_symm (M : CutCellMesh Ω) {r : ℕ} (S : DiffusiveOp) (E : M.Cell)
    (i j : Fin (M.faceCount E)) (u w : DGFunction M r) :
    dodPairDissTerm M S E i j u w = dodPairDissTerm M S E j i u w := by
  by_cases hij : i = j
  · subst hij; rfl
  simp only [dodPairDissTerm_def, unifiedExtOp_swap_first M E i j,
    unifiedExtOp_swap_second M E i j]
  ring

/-- Nonnegativity `0 ≤ J_{ij}^{s,E}(w_h, w_h)` of the pairwise neighbor dissipation term. -/
theorem dodPairDissTerm_self_nonneg (M : CutCellMesh Ω) {r : ℕ} (S : DiffusiveOp)
    (E : M.Cell) (i j : Fin (M.faceCount E)) (w : DGFunction M r) :
    0 ≤ dodPairDissTerm M S E i j w w := by
  rw [dodPairDissTerm_def]
  have hterm (u₁ u₂ : PolyVec r) :
      0 ≤ ∑ γ ∈ M.cellFaces E, ∫ y in M.face γ,
        ⟪S.eval (M.faceNormal γ) (evalPolyVec u₁ y) (evalPolyVec u₂ y),
          evalPolyVec (u₁ - u₂) y⟫ ∂μHE[1] :=
    Finset.sum_nonneg fun γ _ ↦ setIntegral_nonneg (M.measurableSet_face γ) fun y _ ↦ by
      rw [evalPolyVec_sub]
      exact inner_diffusiveOp_eval_sub_nonneg S (M.faceNormal_norm γ) _ _
  have h1 := hterm (unifiedExtOp M E i j .first w) (unifiedExtOp M E i j .second w)
  have h2 := hterm (unifiedExtOp M E i j .second w) (unifiedExtOp M E i j .first w)
  linarith

@[simp, grind =]
theorem dodPairDissTerm_zeroDiffusiveOp (M : CutCellMesh Ω) {r : ℕ} (E : M.Cell)
    (i j : Fin (M.faceCount E)) (u w : DGFunction M r) :
    dodPairDissTerm M zeroDiffusiveOp E i j u w = 0 := by
  simp [dodPairDissTerm_def]

/-- Cellwise dissipative DoD stabilization term `J_h^{s,E}(u_h, w_h)` (`eq: dod cell term s`). -/
def dodCellDissTerm (M : CutCellMesh Ω) {r : ℕ} (c dt : ℝ) (S : DiffusiveOp)
    (E : M.Cell) (u w : DGFunction M r) : ℝ :=
  stabParam M r c dt E *
    (∑ p ∈ Finset.univ.filter (fun p : Fin (M.faceCount E) × Fin (M.faceCount E) ↦ p.1 < p.2),
      dodPairDissTerm M S E p.1 p.2 u w)
  - stabParam M r c dt E *
    (∑ γ ∈ M.intCellFaces E, ∫ y in M.face γ,
      ⟪S.eval (M.faceNormal γ) (leftTrace M u γ y) (rightTrace M u γ y),
        faceJump M w γ y⟫ ∂μHE[1])
  - stabParam M r c dt E *
    (∑ γ ∈ M.extCellFaces E, ∫ y in M.face γ,
      ⟪S.eval (M.faceNormal γ) (evalPolyVec (u E) y)
          (mirrorState (M.faceNormal γ) (evalPolyVec (u E) y)), evalPolyVec (w E) y⟫ ∂μHE[1])

theorem dodCellDissTerm_def (M : CutCellMesh Ω) {r : ℕ} (c dt : ℝ) (S : DiffusiveOp)
    (E : M.Cell) (u w : DGFunction M r) :
    dodCellDissTerm M c dt S E u w =
      stabParam M r c dt E *
        (∑ p ∈ Finset.univ.filter (fun p : Fin (M.faceCount E) × Fin (M.faceCount E) ↦ p.1 < p.2),
          dodPairDissTerm M S E p.1 p.2 u w)
      - stabParam M r c dt E *
        (∑ γ ∈ M.intCellFaces E, ∫ y in M.face γ,
          ⟪S.eval (M.faceNormal γ) (leftTrace M u γ y) (rightTrace M u γ y),
            faceJump M w γ y⟫ ∂μHE[1])
      - stabParam M r c dt E *
        (∑ γ ∈ M.extCellFaces E, ∫ y in M.face γ,
          ⟪S.eval (M.faceNormal γ) (evalPolyVec (u E) y)
              (mirrorState (M.faceNormal γ) (evalPolyVec (u E) y)),
            evalPolyVec (w E) y⟫ ∂μHE[1]) := by rfl

@[simp, grind =]
theorem dodCellDissTerm_zeroDiffusiveOp (M : CutCellMesh Ω) {r : ℕ} (c dt : ℝ)
    (E : M.Cell) (u w : DGFunction M r) :
    dodCellDissTerm M c dt zeroDiffusiveOp E u w = 0 := by
  simp [dodCellDissTerm_def]

/-- Global central DoD stabilization form
`J_h^a(u_h, w_h) = ∑_{E ∈ I_α} J_h^{0,E}(u_h, w_h) + ∑_{E ∈ I_α} J_h^{1,E}(u_h, w_h)`
(`eq: cell wise stabilization`). -/
def dodCentralStab (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} (dt α : ℝ)
    (P : ∀ E : M.Cell, PropagationForms M r c E) (u w : DGFunction M r) : ℝ :=
  (∑ E ∈ smallCells M α, dodCellSurfTerm M dt (P E) u w) +
    ∑ E ∈ smallCells M α, dodCellVolTerm M dt (P E) u w

theorem dodCentralStab_def (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} (dt α : ℝ)
    (P : ∀ E : M.Cell, PropagationForms M r c E) (u w : DGFunction M r) :
    dodCentralStab M dt α P u w =
      (∑ E ∈ smallCells M α, dodCellSurfTerm M dt (P E) u w) +
        ∑ E ∈ smallCells M α, dodCellVolTerm M dt (P E) u w := by rfl

theorem dodCentralStab_eq_sum (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} (dt α : ℝ)
    (P : ∀ E : M.Cell, PropagationForms M r c E) (u w : DGFunction M r) :
    dodCentralStab M dt α P u w =
      ∑ E ∈ smallCells M α, (dodCellSurfTerm M dt (P E) u w + dodCellVolTerm M dt (P E) u w) := by
  rw [dodCentralStab_def, Finset.sum_add_distrib]

theorem dodCentralStab_congr (M : CutCellMesh Ω) {r : ℕ} {c : ℝ} (dt α : ℝ)
    {P₁ P₂ : ∀ E : M.Cell, PropagationForms M r c E}
    (hP : ∀ E ∈ smallCells M α, P₁ E = P₂ E) (u w : DGFunction M r) :
    dodCentralStab M dt α P₁ u w = dodCentralStab M dt α P₂ u w := by
  rw [dodCentralStab_eq_sum, dodCentralStab_eq_sum]
  exact Finset.sum_congr rfl fun E hE ↦ by rw [hP E hE]

/-- Global dissipative DoD stabilization form
`J_h^s(u_h, w_h) = ∑_{E ∈ I_α} J_h^{s,E}(u_h, w_h)` (`eq: cell wise stabilization`). -/
def dodDissStab (M : CutCellMesh Ω) {r : ℕ} (c dt α : ℝ) (S : DiffusiveOp)
    (u w : DGFunction M r) : ℝ :=
  ∑ E ∈ smallCells M α, dodCellDissTerm M c dt S E u w

theorem dodDissStab_def (M : CutCellMesh Ω) {r : ℕ} (c dt α : ℝ) (S : DiffusiveOp)
    (u w : DGFunction M r) :
    dodDissStab M c dt α S u w = ∑ E ∈ smallCells M α, dodCellDissTerm M c dt S E u w := by rfl

@[simp, grind =]
theorem dodDissStab_zeroDiffusiveOp (M : CutCellMesh Ω) {r : ℕ} (c dt α : ℝ)
    (u w : DGFunction M r) :
    dodDissStab M c dt α zeroDiffusiveOp u w = 0 := by
  simp [dodDissStab_def]

/-- DoD-stabilized semi-discrete DG scheme (`eq: stabilized scheme`):
`⟨∂_t u_h(t), w_h⟩_{L²(Ω)} + a_h(u_h(t), w_h) + J_h^a(u_h(t), w_h)
  + s_h(u_h(t), w_h) + J_h^s(u_h(t), w_h) = 0` for all `w_h ∈ V_h^r`. -/
def IsStabilizedSemiDiscreteSolution (M : CutCellMesh Ω) {r : ℕ} (c dt α : ℝ)
    (P : ∀ E : M.Cell, PropagationForms M r c E) (S : DiffusiveOp)
    (u : ℝ → DGFunction M r) : Prop :=
  Differentiable ℝ u ∧ ∀ t : ℝ, ∀ w : DGFunction M r,
    l2Inner M (deriv u t) w + baseBilinearForm M c (u t) w + dodCentralStab M dt α P (u t) w +
      baseDissipationForm M S (u t) w + dodDissStab M c dt α S (u t) w = 0

theorem IsStabilizedSemiDiscreteSolution_def (M : CutCellMesh Ω) {r : ℕ} (c dt α : ℝ)
    (P : ∀ E : M.Cell, PropagationForms M r c E) (S : DiffusiveOp)
    (u : ℝ → DGFunction M r) :
    IsStabilizedSemiDiscreteSolution M c dt α P S u =
      (Differentiable ℝ u ∧ ∀ t : ℝ, ∀ w : DGFunction M r,
        l2Inner M (deriv u t) w + baseBilinearForm M c (u t) w + dodCentralStab M dt α P (u t) w +
          baseDissipationForm M S (u t) w + dodDissStab M c dt α S (u t) w = 0) := by rfl

@[simp]
theorem isStabilizedSemiDiscreteSolution_iff (M : CutCellMesh Ω) {r : ℕ} (c dt α : ℝ)
    (P : ∀ E : M.Cell, PropagationForms M r c E) (S : DiffusiveOp)
    (u : ℝ → DGFunction M r) :
    IsStabilizedSemiDiscreteSolution M c dt α P S u ↔
      Differentiable ℝ u ∧ ∀ t : ℝ, ∀ w : DGFunction M r,
        l2Inner M (deriv u t) w + baseBilinearForm M c (u t) w + dodCentralStab M dt α P (u t) w +
          baseDissipationForm M S (u t) w + dodDissStab M c dt α S (u t) w = 0 :=
  Iff.rfl

end StabilizationTerms

end Papers.arxiv_2601_19877
