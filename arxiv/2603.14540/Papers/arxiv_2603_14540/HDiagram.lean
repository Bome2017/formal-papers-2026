module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joan Claramunt, "Combinatorial
   approximations of dynamical systems: a separated graph approach", arXiv:2603.14540v1,
   https://arxiv.org/abs/2603.14540v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14540.ClopenPartitions
public import Papers.arxiv_2603_14540.SeparatedBratteli

/-!
# Two-Colored Separated Bratteli `h`-Diagrams: Construction and Degree Bounds

This module formalizes the construction of the two-colored separated Bratteli $h$-diagram
`(F, D)` associated to a homeomorphism `h : X ≃ₜ X` and an $h$-refined sequence of clopen
partitions `P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)`, together with its
separations, Bratteli grading, outgoing-edge uniqueness, and edge-level cardinalities
$|F^{1, n}| = 2 |F^{0, n + 1}|$, from Joan Claramunt, *Combinatorial approximations of dynamical
systems: a separated graph approach* (`arXiv:2603.14540v1`), Section 3 (lines 1165–1259).

## Main declarations

* `Papers.arxiv_2603_14540.EdgeColor`, `Papers.arxiv_2603_14540.HDiagramVertex`,
  `Papers.arxiv_2603_14540.hDiagramVertexLevelEquiv`, `Papers.arxiv_2603_14540.HDiagramHom`,
  `Papers.arxiv_2603_14540.instQuiverHDiagramVertex`, `Papers.arxiv_2603_14540.blueHom`,
  `Papers.arxiv_2603_14540.blueEdge`, `Papers.arxiv_2603_14540.redHom`,
  `Papers.arxiv_2603_14540.redEdge`,
  `Papers.arxiv_2603_14540.red_subset_image_of_even`,
  `Papers.arxiv_2603_14540.red_subset_symm_image_of_odd`,
  `Papers.arxiv_2603_14540.hDiagramEdgeColor`: edge colors, vertex/arrow carriers, and edge
  constructors.
* `Papers.arxiv_2603_14540.hDiagramVertexLevel`,
  `Papers.arxiv_2603_14540.hDiagramEdgeLevel`, `Papers.arxiv_2603_14540.blueIncomingAt`,
  `Papers.arxiv_2603_14540.redIncomingAt`, `Papers.arxiv_2603_14540.blueLevelEdges`,
  `Papers.arxiv_2603_14540.redLevelEdges`: vertex levels, edge levels, and blue/red edge sets
  $B_Z$, $R_Z$, $B^{(n)}$, $R^{(n)}$.
* `Papers.arxiv_2603_14540.hDiagramSeparation`,
  `Papers.arxiv_2603_14540.hDiagramBratteliGrading`,
  `Papers.arxiv_2603_14540.hDiagramSeparationOfIsRefined`,
  `Papers.arxiv_2603_14540.hDiagramBratteliGradingOfIsRefined`: two-color separation and
  separated Bratteli grading on `HDiagramVertex h P`.
* `Papers.arxiv_2603_14540.uniqueBlueOutgoing`,
  `Papers.arxiv_2603_14540.uniqueRedOutgoing`,
  `Papers.arxiv_2603_14540.existsUnique_blue_outgoing`,
  `Papers.arxiv_2603_14540.existsUnique_red_outgoing`,
  `Papers.arxiv_2603_14540.card_blueLevelEdges`,
  `Papers.arxiv_2603_14540.card_redLevelEdges`,
  `Papers.arxiv_2603_14540.card_hDiagramEdgeLevel`: unique monochromatic outgoing edges at
  levels $\ge 1$ and $|F^{1, n}| = 2 |F^{0, n + 1}|$.

## Source correspondence

* `sep_graphs_dynam_syst.tex`, Section 3:
  - `\label{construction-h.diagram}` (a)–(c): `EdgeColor`, `HDiagramVertex`, `HDiagramHom`,
    `instQuiverHDiagramVertex`, `blueHom`, `blueEdge`, `redHom`, `redEdge`,
    `red_subset_image_of_even`, `red_subset_symm_image_of_odd`, `blueIncomingAt`, `redIncomingAt`,
    `blueLevelEdges`, `redLevelEdges`, `hDiagramVertexLevel`, `hDiagramEdgeLevel`,
    `hDiagramSeparation`, `hDiagramBratteliGrading`.
  - `\label{observations-1}` (1): `uniqueBlueOutgoing`, `uniqueRedOutgoing`,
    `existsUnique_blue_outgoing`, `existsUnique_red_outgoing`, `card_blueLevelEdges`,
    `card_redLevelEdges`, `card_hDiagramEdgeLevel`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_14540

open Function Set TopologicalSpace
open scoped Finset

universe u

/-! ### 1. Edge colors, `h`-diagram vertices, directed edges, and levels -/

/-- Edge colors of a two-colored separated Bratteli $h$-diagram. -/
inductive EdgeColor : Type
  | /-- Blue edge representing block inclusion $Z' \subseteq Z$. -/ blue
  | /-- Red edge representing dynamical inclusion $Z' \subseteq h^{(-1)^n}(Z)$. -/ red
  deriving DecidableEq

namespace EdgeColor

/-- `EdgeColor` is finite with two elements `.blue` and `.red`. -/
instance instFintype : Fintype EdgeColor where
  elems := {.blue, .red}
  complete c := by cases c <;> simp

/-- `.blue` and `.red` are distinct edge colors. -/
theorem blue_ne_red : EdgeColor.blue ≠ EdgeColor.red := by decide

/-- `.red` and `.blue` are distinct edge colors. -/
theorem red_ne_blue : EdgeColor.red ≠ EdgeColor.blue := by decide

@[simp] theorem ne_blue_iff {c : EdgeColor} : c ≠ .blue ↔ c = .red := by cases c <;> simp

@[simp] theorem ne_red_iff {c : EdgeColor} : c ≠ .red ↔ c = .blue := by cases c <;> simp

/-- There are exactly two edge colors. -/
theorem card : Fintype.card EdgeColor = 2 := by rfl

/-- The natural cardinality of `EdgeColor` is `2`. -/
theorem natCard : Nat.card EdgeColor = 2 := by rw [Nat.card_eq_fintype_card, card]

end EdgeColor

section QuiverStructure
variable {X : Type u} [TopologicalSpace X]

/-- Vertex of the $h$-diagram associated to `h : X ≃ₜ X` and a clopen partition sequence
`P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)`, recording level $n \ge 0$ and block
$Z \in \mathcal{P}_n$. -/
@[ext, nolint unusedArguments]
structure HDiagramVertex (h : X ≃ₜ X)
    (P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)) : Type u where
  /-- Partition level $n \ge 0$ of the vertex. -/
  level : ℕ
  /-- Clopen block $Z \in \mathcal{P}_n$ represented by the vertex. -/
  part : TopologicalSpace.Clopens X
  /-- Proof that `part` belongs to `(P level).parts`. -/
  part_mem : part ∈ (P level).parts

/-- Canonical bijection between level-`n` vertices of the $h$-diagram and the blocks of `P n`.
-/
def hDiagramVertexLevelEquiv (h : X ≃ₜ X)
    (P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)) (n : ℕ) :
    { v : HDiagramVertex h P // v.level = n } ≃
      { Z : TopologicalSpace.Clopens X // Z ∈ (P n).parts } where
  toFun v := ⟨v.1.part, (congrArg (fun m ↦ v.1.part ∈ (P m).parts) v.2).mp v.1.part_mem⟩
  invFun Z := ⟨⟨n, Z.1, Z.2⟩, rfl⟩
  left_inv v := by obtain ⟨⟨_, _, _⟩, rfl⟩ := v; rfl
  right_inv Z := by obtain ⟨_, _⟩ := Z; rfl

@[simp] theorem hDiagramVertexLevelEquiv_apply_coe (h : X ≃ₜ X)
    (P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)) (n : ℕ)
    (v : { v : HDiagramVertex h P // v.level = n }) :
    (hDiagramVertexLevelEquiv h P n v : TopologicalSpace.Clopens X) = v.1.part := by rfl

@[simp] theorem hDiagramVertexLevelEquiv_symm_apply (h : X ≃ₜ X)
    (P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)) (n : ℕ)
    (Z : { Z : TopologicalSpace.Clopens X // Z ∈ (P n).parts }) :
    (hDiagramVertexLevelEquiv h P n).symm Z = ⟨⟨n, Z.1, Z.2⟩, rfl⟩ := by rfl

/-- Each level of `HDiagramVertex h P` is finite, inheriting `Fintype` from `(P n).parts`. -/
instance instFintypeHDiagramVertexLevelSubtype (h : X ≃ₜ X)
    (P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)) (n : ℕ) :
    Fintype { v : HDiagramVertex h P // v.level = n } :=
  Fintype.ofEquiv _ (hDiagramVertexLevelEquiv h P n).symm

/-- The number of level-`n` vertices in the $h$-diagram equals `#(P n).parts`. -/
theorem card_vertex_level_eq (h : X ≃ₜ X)
    (P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)) (n : ℕ) :
    Nat.card { v : HDiagramVertex h P // v.level = n } = #(P n).parts := by
  rw [Nat.card_congr (hDiagramVertexLevelEquiv h P n), Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- Directed edges of the $h$-diagram from level $n + 1$ (`w`) to level $n$ (`v`). -/
@[ext]
structure HDiagramHom {h : X ≃ₜ X} {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)}
    (w v : HDiagramVertex h P) : Type where
  /-- Color of the edge (`blue` for set inclusion, `red` for dynamical action). -/
  color : EdgeColor
  /-- Every edge goes from level $n + 1$ (`w.level`) to level $n$ (`v.level`). -/
  level_eq : w.level = v.level + 1
  /-- When `color = .blue`, $Z' \subseteq Z$. -/
  le_part_of_blue : color = .blue → w.part ≤ v.part
  /-- When `color = .red`, $Z' \subseteq h^{(-1)^n}(Z)$. -/
  le_target_of_red : color = .red → w.part ≤ clopensOrderIso (h ^ ((-1 : ℤ) ^ v.level)) v.part

/-- Quiver structure on `HDiagramVertex h P` with arrows given by `HDiagramHom`. -/
instance instQuiverHDiagramVertex (h : X ≃ₜ X)
    (P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)) :
    Quiver (HDiagramVertex h P) where
  Hom := HDiagramHom

section Edges
variable {h : X ≃ₜ X} {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)}

/-- Bundled edges in the $h$-diagram are uniquely determined by source, range, and color. -/
theorem total_ext {g₁ g₂ : Quiver.Total (HDiagramVertex h P)}
    (hl : g₁.left = g₂.left) (hr : g₁.right = g₂.right)
    (hc : g₁.hom.color = g₂.hom.color) : g₁ = g₂ := by
  obtain ⟨w₁, v₁, e₁⟩ := g₁; obtain ⟨w₂, v₂, e₂⟩ := g₂
  dsimp only at hl hr hc; subst hl; subst hr; congr 1; exact HDiagramHom.ext hc

/-- Construct the blue directed edge $e(Z', Z) : w \to v$. -/
def blueHom {w v : HDiagramVertex h P} (hlvl : w.level = v.level + 1)
    (hle : w.part ≤ v.part) : w ⟶ v where
  color := .blue; level_eq := hlvl; le_part_of_blue _ := hle
  le_target_of_red hred := (EdgeColor.blue_ne_red hred).elim

/-- Bundled blue edge $e(Z', Z)$ in `Quiver.Total (HDiagramVertex h P)`. -/
@[expose] def blueEdge {w v : HDiagramVertex h P} (hlvl : w.level = v.level + 1)
    (hle : w.part ≤ v.part) : Quiver.Total (HDiagramVertex h P) := ⟨w, v, blueHom hlvl hle⟩

@[simp, grind =] theorem blueHom_color {w v : HDiagramVertex h P} (hlvl : w.level = v.level + 1)
    (hle : w.part ≤ v.part) : (blueHom hlvl hle).color = .blue := by rfl

@[simp, grind =] theorem blueEdge_left {w v : HDiagramVertex h P} (hlvl : w.level = v.level + 1)
    (hle : w.part ≤ v.part) : (blueEdge hlvl hle).left = w := by rfl

@[simp, grind =] theorem blueEdge_right {w v : HDiagramVertex h P} (hlvl : w.level = v.level + 1)
    (hle : w.part ≤ v.part) : (blueEdge hlvl hle).right = v := by rfl

@[simp, grind =] theorem blueEdge_hom {w v : HDiagramVertex h P} (hlvl : w.level = v.level + 1)
    (hle : w.part ≤ v.part) : (blueEdge hlvl hle).hom = blueHom hlvl hle := by rfl

/-- Construct the red directed edge $f(Z', Z) : w \to v$. -/
def redHom {w v : HDiagramVertex h P} (hlvl : w.level = v.level + 1)
    (hle : w.part ≤ clopensOrderIso (h ^ ((-1 : ℤ) ^ v.level)) v.part) : w ⟶ v where
  color := .red; level_eq := hlvl; le_part_of_blue hblue := (EdgeColor.red_ne_blue hblue).elim
  le_target_of_red _ := hle

/-- Bundled red edge $f(Z', Z)$ in `Quiver.Total (HDiagramVertex h P)`. -/
@[expose] def redEdge {w v : HDiagramVertex h P} (hlvl : w.level = v.level + 1)
    (hle : w.part ≤ clopensOrderIso (h ^ ((-1 : ℤ) ^ v.level)) v.part) :
    Quiver.Total (HDiagramVertex h P) := ⟨w, v, redHom hlvl hle⟩

@[simp, grind =] theorem redHom_color {w v : HDiagramVertex h P} (hlvl : w.level = v.level + 1)
    (hle : w.part ≤ clopensOrderIso (h ^ ((-1 : ℤ) ^ v.level)) v.part) :
    (redHom hlvl hle).color = .red := by rfl

@[simp, grind =] theorem redEdge_left {w v : HDiagramVertex h P} (hlvl : w.level = v.level + 1)
    (hle : w.part ≤ clopensOrderIso (h ^ ((-1 : ℤ) ^ v.level)) v.part) :
    (redEdge hlvl hle).left = w := by rfl

@[simp, grind =] theorem redEdge_right {w v : HDiagramVertex h P} (hlvl : w.level = v.level + 1)
    (hle : w.part ≤ clopensOrderIso (h ^ ((-1 : ℤ) ^ v.level)) v.part) :
    (redEdge hlvl hle).right = v := by rfl

@[simp, grind =] theorem redEdge_hom {w v : HDiagramVertex h P} (hlvl : w.level = v.level + 1)
    (hle : w.part ≤ clopensOrderIso (h ^ ((-1 : ℤ) ^ v.level)) v.part) :
    (redEdge hlvl hle).hom = redHom hlvl hle := by rfl

private theorem zpow_neg_one_pow_of_even {h : X ≃ₜ X} {n : ℕ} (hn : Even n) :
    h ^ ((-1 : ℤ) ^ n) = h := by rw [hn.neg_one_pow, zpow_one]

private theorem zpow_neg_one_pow_of_odd {h : X ≃ₜ X} {n : ℕ} (hn : Odd n) :
    h ^ ((-1 : ℤ) ^ n) = h.symm := by rw [hn.neg_one_pow, zpow_neg_one]; rfl

/-- Along a red edge $f : w \to v$ whose target `v` lies at an even level, $Z' \subseteq h(Z)$.
-/
theorem red_subset_image_of_even {w v : HDiagramVertex h P} (f : w ⟶ v)
    (heven : Even v.level) (hc : f.color = .red) : (w.part : Set X) ⊆ h '' (v.part : Set X) := by
  have hle := f.le_target_of_red hc; rw [zpow_neg_one_pow_of_even heven] at hle
  exact (SetLike.coe_subset_coe.mpr hle).trans_eq (coe_clopensOrderIso h v.part)

/-- Along a red edge $f : w \to v$ whose target `v` lies at an odd level,
$Z' \subseteq h^{-1}(Z)$. -/
theorem red_subset_symm_image_of_odd {w v : HDiagramVertex h P} (f : w ⟶ v)
    (hodd : Odd v.level) (hc : f.color = .red) :
    (w.part : Set X) ⊆ h.symm '' (v.part : Set X) := by
  have hle := f.le_target_of_red hc; rw [zpow_neg_one_pow_of_odd hodd] at hle
  exact (SetLike.coe_subset_coe.mpr hle).trans_eq (coe_clopensOrderIso h.symm v.part)

/-- Equivalent form at even target level: along a red edge $f : w \to v$,
$h^{-1}(Z') \subseteq Z$. -/
theorem red_symm_image_le_of_even {w v : HDiagramVertex h P} (f : w ⟶ v)
    (heven : Even v.level) (hc : f.color = .red) : clopensOrderIso h.symm w.part ≤ v.part := by
  have hle := f.le_target_of_red hc; rw [zpow_neg_one_pow_of_even heven] at hle
  exact ((clopensOrderIso h.symm).monotone hle).trans_eq (clopensOrderIso_symm_apply h v.part)

/-- Equivalent form at odd target level: along a red edge $f : w \to v$, $h(Z') \subseteq Z$. -/
theorem red_image_le_of_odd {w v : HDiagramVertex h P} (f : w ⟶ v)
    (hodd : Odd v.level) (hc : f.color = .red) : clopensOrderIso h w.part ≤ v.part := by
  have hle := f.le_target_of_red hc; rw [zpow_neg_one_pow_of_odd hodd] at hle
  exact ((clopensOrderIso h).monotone hle).trans_eq (clopensOrderIso_apply_symm h v.part)

/-- Color (`blue` or `red`) of a bundled edge `g : Quiver.Total (HDiagramVertex h P)`. -/
def hDiagramEdgeColor (g : Quiver.Total (HDiagramVertex h P)) : EdgeColor := g.hom.color

theorem hDiagramEdgeColor_def (g : Quiver.Total (HDiagramVertex h P)) :
    hDiagramEdgeColor g = g.hom.color := by rfl

@[simp, grind =] theorem hDiagramEdgeColor_mk {w v : HDiagramVertex h P} (f : w ⟶ v) :
    hDiagramEdgeColor (⟨w, v, f⟩ : Quiver.Total (HDiagramVertex h P)) = f.color := by rfl

@[simp, grind =] theorem hDiagramEdgeColor_blueEdge {w v : HDiagramVertex h P}
    (hlvl : w.level = v.level + 1) (hle : w.part ≤ v.part) :
    hDiagramEdgeColor (blueEdge hlvl hle) = .blue := by rfl

@[simp, grind =] theorem hDiagramEdgeColor_redEdge {w v : HDiagramVertex h P}
    (hlvl : w.level = v.level + 1)
    (hle : w.part ≤ clopensOrderIso (h ^ ((-1 : ℤ) ^ v.level)) v.part) :
    hDiagramEdgeColor (redEdge hlvl hle) = .red := by rfl

/-- The set $B_Z$ of blue edges incoming at vertex `v`. -/
def blueIncomingAt (v : HDiagramVertex h P) : Set (Quiver.Total (HDiagramVertex h P)) :=
  { g | g ∈ incomingEdges v ∧ g.hom.color = .blue }

theorem blueIncomingAt_def (v : HDiagramVertex h P) :
    blueIncomingAt v = { g | g ∈ incomingEdges v ∧ g.hom.color = .blue } := by rfl

@[simp, grind =] theorem mem_blueIncomingAt_iff {v : HDiagramVertex h P}
    {g : Quiver.Total (HDiagramVertex h P)} :
    g ∈ blueIncomingAt v ↔ g.right = v ∧ g.hom.color = .blue := by
  rw [blueIncomingAt_def, mem_ofPred_eq, mem_incomingEdges_iff]

/-- The set $R_Z$ of red edges incoming at vertex `v`. -/
def redIncomingAt (v : HDiagramVertex h P) : Set (Quiver.Total (HDiagramVertex h P)) :=
  { g | g ∈ incomingEdges v ∧ g.hom.color = .red }

theorem redIncomingAt_def (v : HDiagramVertex h P) :
    redIncomingAt v = { g | g ∈ incomingEdges v ∧ g.hom.color = .red } := by rfl

@[simp, grind =] theorem mem_redIncomingAt_iff {v : HDiagramVertex h P}
    {g : Quiver.Total (HDiagramVertex h P)} :
    g ∈ redIncomingAt v ↔ g.right = v ∧ g.hom.color = .red := by
  rw [redIncomingAt_def, mem_ofPred_eq, mem_incomingEdges_iff]

/-- The blue and red incoming edge sets at `v` are disjoint. -/
theorem disjoint_blueIncomingAt_redIncomingAt (v : HDiagramVertex h P) :
    Disjoint (blueIncomingAt v) (redIncomingAt v) :=
  Set.disjoint_left.mpr fun _ hB hR ↦
    EdgeColor.blue_ne_red ((mem_blueIncomingAt_iff.mp hB).2.symm.trans
      (mem_redIncomingAt_iff.mp hR).2)

/-- The blue and red incoming edges at `v` partition `incomingEdges v`. -/
theorem blueIncomingAt_union_redIncomingAt (v : HDiagramVertex h P) :
    blueIncomingAt v ∪ redIncomingAt v = incomingEdges v := by
  ext g; simp only [mem_union, mem_blueIncomingAt_iff, mem_redIncomingAt_iff, mem_incomingEdges_iff]
  cases g.hom.color <;> simp

end Edges

section Levels
variable (h : X ≃ₜ X) (P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X))

/-- The level-`n` vertex set $F^{0, n}$ of the $h$-diagram. -/
def hDiagramVertexLevel (n : ℕ) : Set (HDiagramVertex h P) := { v | v.level = n }

theorem hDiagramVertexLevel_def (n : ℕ) :
    hDiagramVertexLevel h P n = { v | v.level = n } := by rfl

@[simp, grind =] theorem mem_hDiagramVertexLevel_iff {h : X ≃ₜ X}
    {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)} {n : ℕ} {v : HDiagramVertex h P} :
    v ∈ hDiagramVertexLevel h P n ↔ v.level = n := Iff.rfl

/-- Each vertex level $F^{0, n}$ of the $h$-diagram is finite. -/
theorem finite_hDiagramVertexLevel (n : ℕ) : (hDiagramVertexLevel h P n).Finite :=
  Finite.of_equiv { v : HDiagramVertex h P // v.level = n }
    ⟨fun v ↦ ⟨v.1, v.2⟩, fun v ↦ ⟨v.1, v.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The number of vertices in level $F^{0, n}$ equals `#(P n).parts`. -/
theorem card_hDiagramVertexLevel (n : ℕ) :
    Nat.card (hDiagramVertexLevel h P n) = #(P n).parts := by
  rw [← card_vertex_level_eq h P n]
  exact Nat.card_congr ⟨fun v ↦ ⟨v.1, v.2⟩, fun v ↦ ⟨v.1, v.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- On a non-empty space, every vertex level $F^{0, n}$ is non-empty. -/
theorem nonempty_hDiagramVertexLevel [Nonempty X] (n : ℕ) :
    (hDiagramVertexLevel h P n).Nonempty := by
  obtain ⟨Z, hZ⟩ := Clopens.parts_nonempty (P n); exact ⟨⟨n, Z, hZ⟩, rfl⟩

/-- The level-`n` edge set $F^{1, n}$ of the $h$-diagram (edges with range in level `n`). -/
def hDiagramEdgeLevel (n : ℕ) : Set (Quiver.Total (HDiagramVertex h P)) :=
  { g | g.right.level = n }

theorem hDiagramEdgeLevel_def (n : ℕ) :
    hDiagramEdgeLevel h P n = { g | g.right.level = n } := by rfl

@[simp, grind =] theorem mem_hDiagramEdgeLevel_iff {h : X ≃ₜ X}
    {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)} {n : ℕ}
    {g : Quiver.Total (HDiagramVertex h P)} :
    g ∈ hDiagramEdgeLevel h P n ↔ g.right.level = n := Iff.rfl

/-- The set $B^{(n)}$ of level-`n` blue edges. -/
def blueLevelEdges (n : ℕ) : Set (Quiver.Total (HDiagramVertex h P)) :=
  { g | g.right.level = n ∧ g.hom.color = .blue }

theorem blueLevelEdges_def (n : ℕ) :
    blueLevelEdges h P n = { g | g.right.level = n ∧ g.hom.color = .blue } := by rfl

@[simp, grind =] theorem mem_blueLevelEdges_iff {h : X ≃ₜ X}
    {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)} {n : ℕ}
    {g : Quiver.Total (HDiagramVertex h P)} :
    g ∈ blueLevelEdges h P n ↔ g.right.level = n ∧ g.hom.color = .blue := Iff.rfl

/-- The set $R^{(n)}$ of level-`n` red edges. -/
def redLevelEdges (n : ℕ) : Set (Quiver.Total (HDiagramVertex h P)) :=
  { g | g.right.level = n ∧ g.hom.color = .red }

theorem redLevelEdges_def (n : ℕ) :
    redLevelEdges h P n = { g | g.right.level = n ∧ g.hom.color = .red } := by rfl

@[simp, grind =] theorem mem_redLevelEdges_iff {h : X ≃ₜ X}
    {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)} {n : ℕ}
    {g : Quiver.Total (HDiagramVertex h P)} :
    g ∈ redLevelEdges h P n ↔ g.right.level = n ∧ g.hom.color = .red := Iff.rfl

/-- Level-`n` blue and red edge sets are disjoint. -/
theorem disjoint_blueLevelEdges_redLevelEdges (n : ℕ) :
    Disjoint (blueLevelEdges h P n) (redLevelEdges h P n) :=
  Set.disjoint_left.mpr fun _ hB hR ↦
    EdgeColor.blue_ne_red ((mem_blueLevelEdges_iff.mp hB).2.symm.trans
      (mem_redLevelEdges_iff.mp hR).2)

/-- Level-`n` blue and red edges partition $F^{1, n}$. -/
theorem blueLevelEdges_union_redLevelEdges (n : ℕ) :
    blueLevelEdges h P n ∪ redLevelEdges h P n = hDiagramEdgeLevel h P n := by
  ext g; simp only [mem_union, mem_blueLevelEdges_iff, mem_redLevelEdges_iff,
    mem_hDiagramEdgeLevel_iff]; cases g.hom.color <;> simp

/-- $B^{(n)} = \bigsqcup_{Z \in \mathcal{P}_n} B_Z$. -/
theorem biUnion_blueIncomingAt (n : ℕ) :
    (⋃ v ∈ hDiagramVertexLevel h P n, blueIncomingAt v) = blueLevelEdges h P n := by
  ext g; simp only [mem_iUnion, mem_hDiagramVertexLevel_iff, mem_blueIncomingAt_iff,
    mem_blueLevelEdges_iff, exists_prop]
  exact ⟨fun ⟨_, hv, hrv, hc⟩ ↦ ⟨hrv ▸ hv, hc⟩, fun ⟨hr, hc⟩ ↦ ⟨g.right, hr, rfl, hc⟩⟩

/-- $R^{(n)} = \bigsqcup_{Z \in \mathcal{P}_n} R_Z$. -/
theorem biUnion_redIncomingAt (n : ℕ) :
    (⋃ v ∈ hDiagramVertexLevel h P n, redIncomingAt v) = redLevelEdges h P n := by
  ext g; simp only [mem_iUnion, mem_hDiagramVertexLevel_iff, mem_redIncomingAt_iff,
    mem_redLevelEdges_iff, exists_prop]
  exact ⟨fun ⟨_, hv, hrv, hc⟩ ↦ ⟨hrv ▸ hv, hc⟩, fun ⟨hr, hc⟩ ↦ ⟨g.right, hr, rfl, hc⟩⟩

/-- Each edge level $F^{1, n}$ of the $h$-diagram is finite. -/
theorem finite_hDiagramEdgeLevel (n : ℕ) : (hDiagramEdgeLevel h P n).Finite := by
  refine Finite.of_injective (fun g : hDiagramEdgeLevel h P n ↦
    (⟨g.1.left, g.1.hom.level_eq.trans (congrArg (· + 1) (mem_hDiagramEdgeLevel_iff.mp g.2))⟩,
      ⟨g.1.right, mem_hDiagramEdgeLevel_iff.mp g.2⟩,
      g.1.hom.color) : _ → { w : HDiagramVertex h P // w.level = n + 1 } ×
        { v : HDiagramVertex h P // v.level = n } × EdgeColor)
    fun ⟨_, _⟩ ⟨_, _⟩ heq ↦ Subtype.ext (total_ext (congrArg (fun p ↦ p.1.1) heq)
      (congrArg (fun p ↦ p.2.1.1) heq) (congrArg (fun p ↦ p.2.2) heq))

end Levels
end QuiverStructure

/-! ### 2. Separations, outgoing uniqueness, Bratteli grading, and degree bounds -/

section StepAndDynObservations
variable {X : Type u} [TopologicalSpace X]
variable {h : X ≃ₜ X} {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)}

/-- Refinement against the wedge of $h(\mathcal{P}_n)$ and $h^{-1}(\mathcal{P}_n)$ implies
refinement against $(h^{(-1)^m})(\mathcal{P}_n)$ for all $m \ge 0$. -/
theorem le_map_zpow_neg_one_pow
    (hdyn : ∀ n : ℕ, P (n + 1) ≤ Clopens.wedge
      (mapClopenPartition h (P n)) (mapClopenPartition h.symm (P n)))
    (n m : ℕ) : P (n + 1) ≤ mapClopenPartition (h ^ ((-1 : ℤ) ^ m)) (P n) := by
  rcases neg_one_pow_eq_or ℤ m with hm | hm
  · rw [hm, zpow_one]; exact (hdyn n).trans (Clopens.wedge_le_left _ _)
  · rw [hm, zpow_neg_one]; exact (hdyn n).trans (Clopens.wedge_le_right _ _)

section StepOnly
variable (hstep : ∀ n : ℕ, P (n + 1) ≤ P n)
include hstep

/-- Every vertex `v` receives at least one blue incoming edge when `P` is stepwise refining. -/
theorem blueIncomingAt_nonempty (v : HDiagramVertex h P) : (blueIncomingAt v).Nonempty := by
  obtain ⟨x, hx⟩ := Clopens.nonempty_of_mem_parts v.part_mem
  let Z' := Clopens.partOf (P (v.level + 1)) x
  have hZ' : Z' ∈ (P (v.level + 1)).parts := Clopens.partOf_mem_parts (P (v.level + 1)) x
  obtain ⟨W, hW, hZ'W⟩ := hstep v.level hZ'
  have hWv : W = v.part :=
    Clopens.eq_of_mem_parts hW v.part_mem (hZ'W (Clopens.mem_partOf (P (v.level + 1)) x)) hx
  exact ⟨blueEdge (w := ⟨v.level + 1, Z', hZ'⟩) (v := v) rfl (hWv ▸ hZ'W),
    mem_blueIncomingAt_iff.mpr ⟨by simp, by simp⟩⟩

/-- The unique blue edge leaving a vertex `w` with `1 ≤ w.level`. -/
noncomputable def uniqueBlueOutgoing {w : HDiagramVertex h P} (hw : 1 ≤ w.level) :
    Quiver.Total (HDiagramVertex h P) :=
  let hmem : w.part ∈ (P (w.level - 1 + 1)).parts := by rw [Nat.sub_add_cancel hw]; exact w.part_mem
  blueEdge (w := w) (v := ⟨w.level - 1, Clopens.enclosingPart (hstep (w.level - 1)) hmem,
      Clopens.enclosingPart_mem_parts (hstep (w.level - 1)) hmem⟩)
    (Nat.sub_add_cancel hw).symm (Clopens.le_enclosingPart (hstep (w.level - 1)) hmem)

@[simp] theorem uniqueBlueOutgoing_left {w : HDiagramVertex h P} (hw : 1 ≤ w.level) :
    (uniqueBlueOutgoing hstep hw).left = w := by simp [uniqueBlueOutgoing]

@[simp] theorem uniqueBlueOutgoing_color {w : HDiagramVertex h P} (hw : 1 ≤ w.level) :
    (uniqueBlueOutgoing hstep hw).hom.color = .blue := by simp [uniqueBlueOutgoing]

@[simp] theorem uniqueBlueOutgoing_right_level {w : HDiagramVertex h P} (hw : 1 ≤ w.level) :
    (uniqueBlueOutgoing hstep hw).right.level = w.level - 1 := by simp [uniqueBlueOutgoing]

/-- The source block of `w` is contained in the range block of `uniqueBlueOutgoing hstep hw`. -/
theorem le_uniqueBlueOutgoing_right_part {w : HDiagramVertex h P} (hw : 1 ≤ w.level) :
    w.part ≤ (uniqueBlueOutgoing hstep hw).right.part := by
  dsimp only [uniqueBlueOutgoing]
  rw [blueEdge_right]
  exact Clopens.le_enclosingPart (hstep (w.level - 1))
    (by rw [Nat.sub_add_cancel hw]; exact w.part_mem)

/-- Any blue edge with source `w` equals `uniqueBlueOutgoing hstep hw`. -/
theorem eq_uniqueBlueOutgoing_of_blue {w : HDiagramVertex h P} (hw : 1 ≤ w.level)
    {g : Quiver.Total (HDiagramVertex h P)} (hl : g.left = w) (hc : g.hom.color = .blue) :
    g = uniqueBlueOutgoing hstep hw := by
  have hr_lvl : g.right.level = w.level - 1 := by
    have hlvl := g.hom.level_eq; rw [hl] at hlvl; omega
  have hr_mem : g.right.part ∈ (P (w.level - 1)).parts := by rw [← hr_lvl]; exact g.right.part_mem
  have hmem : w.part ∈ (P (w.level - 1 + 1)).parts := by
    rw [Nat.sub_add_cancel hw]; exact w.part_mem
  have hpart : g.right.part = (uniqueBlueOutgoing hstep hw).right.part := by
    dsimp only [uniqueBlueOutgoing]; rw [blueEdge_right]
    exact ((Clopens.enclosingPart_eq_iff (hstep (w.level - 1)) hmem hr_mem).mpr
      (hl ▸ g.hom.le_part_of_blue hc)).symm
  exact total_ext (hl.trans (uniqueBlueOutgoing_left hstep hw).symm)
    (HDiagramVertex.ext (hr_lvl.trans (uniqueBlueOutgoing_right_level hstep hw).symm) hpart)
    (hc.trans (uniqueBlueOutgoing_color hstep hw).symm)

/-- Every vertex `w` at level `≥ 1` has a unique outgoing blue edge. -/
theorem existsUnique_blue_outgoing {w : HDiagramVertex h P} (hw : 1 ≤ w.level) :
    ∃! g : Quiver.Total (HDiagramVertex h P), g.left = w ∧ g.hom.color = .blue :=
  ⟨uniqueBlueOutgoing hstep hw, ⟨uniqueBlueOutgoing_left hstep hw,
    uniqueBlueOutgoing_color hstep hw⟩,
    fun _ ⟨hl, hc⟩ ↦ eq_uniqueBlueOutgoing_of_blue hstep hw hl hc⟩

/-- Canonical `BratteliGrading` on `HDiagramVertex h P` for a non-empty space `X` and
stepwise-refining partition sequence `P`. -/
def hDiagramBratteliGrading [Nonempty X] : BratteliGrading (HDiagramVertex h P) where
  vertexLevel := hDiagramVertexLevel h P
  edgeLevel := hDiagramEdgeLevel h P
  vertexLevel_finite := finite_hDiagramVertexLevel h P
  vertexLevel_nonempty := nonempty_hDiagramVertexLevel h P
  vertexLevel_pairwiseDisjoint _ _ hne := Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((mem_hDiagramVertexLevel_iff.mp h₁).symm.trans (mem_hDiagramVertexLevel_iff.mp h₂))
  iUnion_vertexLevel := Set.eq_univ_iff_forall.mpr fun v ↦
    Set.mem_iUnion.mpr ⟨v.level, mem_hDiagramVertexLevel_iff.mpr rfl⟩
  edgeLevel_finite := finite_hDiagramEdgeLevel h P
  edgeLevel_nonempty j := by
    obtain ⟨v, hv⟩ := nonempty_hDiagramVertexLevel h P j
    obtain ⟨g, hg⟩ := blueIncomingAt_nonempty hstep v
    exact ⟨g, mem_hDiagramEdgeLevel_iff.mpr <| by
      rw [(mem_blueIncomingAt_iff.mp hg).1]; exact mem_hDiagramVertexLevel_iff.mp hv⟩
  edgeLevel_pairwiseDisjoint _ _ hne := Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((mem_hDiagramEdgeLevel_iff.mp h₁).symm.trans (mem_hDiagramEdgeLevel_iff.mp h₂))
  iUnion_edgeLevel := Set.eq_univ_iff_forall.mpr fun g ↦
    Set.mem_iUnion.mpr ⟨g.right.level, mem_hDiagramEdgeLevel_iff.mpr rfl⟩
  range_edgeLevel j := by
    ext v; refine ⟨fun ⟨_, hg, hr⟩ ↦ ?_, fun hv ↦ ?_⟩
    · rw [← hr, mem_hDiagramVertexLevel_iff]
      exact mem_hDiagramEdgeLevel_iff.mp hg
    · obtain ⟨g, hg⟩ := blueIncomingAt_nonempty hstep v
      refine ⟨g, mem_hDiagramEdgeLevel_iff.mpr ?_, (mem_blueIncomingAt_iff.mp hg).1⟩
      rw [(mem_blueIncomingAt_iff.mp hg).1]; exact mem_hDiagramVertexLevel_iff.mp hv
  source_edgeLevel j := by
    ext w; refine ⟨fun ⟨g, hg, hl⟩ ↦ ?_, fun hw ↦ ?_⟩
    · rw [← hl, mem_hDiagramVertexLevel_iff, g.hom.level_eq]
      exact congrArg (· + 1) (mem_hDiagramEdgeLevel_iff.mp hg)
    · have hw1 : 1 ≤ w.level := by rw [mem_hDiagramVertexLevel_iff.mp hw]; omega
      refine ⟨uniqueBlueOutgoing hstep hw1, mem_hDiagramEdgeLevel_iff.mpr ?_,
        uniqueBlueOutgoing_left hstep hw1⟩
      rw [uniqueBlueOutgoing_right_level, mem_hDiagramVertexLevel_iff.mp hw, Nat.add_sub_cancel]

@[simp] theorem hDiagramBratteliGrading_level [Nonempty X] (v : HDiagramVertex h P) :
    (hDiagramBratteliGrading hstep).level v = v.level := by
  refine (hDiagramBratteliGrading hstep).level_eq_of_mem_vertexLevel ?_
  change v ∈ hDiagramVertexLevel h P v.level
  exact mem_hDiagramVertexLevel_iff.mpr rfl

/-- Bijection between level-`n` blue edges $B^{(n)}$ and level-$(n + 1)$ vertices $F^{0, n + 1}$.
-/
noncomputable def blueLevelEdgesEquiv (n : ℕ) :
    blueLevelEdges h P n ≃ { w : HDiagramVertex h P // w.level = n + 1 } where
  toFun g := ⟨g.1.left, g.1.hom.level_eq.trans
    (congrArg (· + 1) (mem_blueLevelEdges_iff.mp g.2).1)⟩
  invFun w := ⟨uniqueBlueOutgoing hstep (by omega : 1 ≤ w.1.level),
    mem_blueLevelEdges_iff.mpr
      ⟨by rw [uniqueBlueOutgoing_right_level, w.2, Nat.add_sub_cancel],
        uniqueBlueOutgoing_color hstep _⟩⟩
  left_inv g := by
    obtain ⟨g, hg⟩ := g
    obtain ⟨hr, hc⟩ := mem_blueLevelEdges_iff.mp hg
    exact Subtype.ext (eq_uniqueBlueOutgoing_of_blue hstep
      (by have := g.hom.level_eq; rw [hr] at this; omega) rfl hc).symm
  right_inv w := Subtype.ext (uniqueBlueOutgoing_left hstep (by omega : 1 ≤ w.1.level))

/-- The number of level-`n` blue edges equals `#(P (n + 1)).parts`. -/
theorem card_blueLevelEdges (n : ℕ) :
    Nat.card (blueLevelEdges h P n) = #(P (n + 1)).parts := by
  rw [Nat.card_congr (blueLevelEdgesEquiv hstep n), card_vertex_level_eq]

/-- The number of level-`n` blue edges equals the number of level-$(n + 1)$ vertices. -/
theorem card_blueLevelEdges_eq_vertex (n : ℕ) :
    Nat.card (blueLevelEdges h P n) = Nat.card (hDiagramVertexLevel h P (n + 1)) := by
  rw [card_blueLevelEdges hstep n, card_hDiagramVertexLevel]

end StepOnly

section DynOnly
variable (hdyn : ∀ n : ℕ, P (n + 1) ≤ Clopens.wedge
  (mapClopenPartition h (P n)) (mapClopenPartition h.symm (P n)))
include hdyn

/-- Every vertex `v` receives at least one red incoming edge under the dynamical wedge refinement
condition. -/
theorem redIncomingAt_nonempty (v : HDiagramVertex h P) : (redIncomingAt v).Nonempty := by
  let h' := h ^ ((-1 : ℤ) ^ v.level)
  obtain ⟨x, hx⟩ := Clopens.nonempty_of_mem_parts v.part_mem
  let Z' := Clopens.partOf (P (v.level + 1)) (h' x)
  have hZ' : Z' ∈ (P (v.level + 1)).parts := Clopens.partOf_mem_parts (P (v.level + 1)) (h' x)
  obtain ⟨W, hW, hZ'W⟩ := le_map_zpow_neg_one_pow hdyn v.level v.level hZ'
  have hmem_iso : clopensOrderIso h' v.part ∈ (mapClopenPartition h' (P v.level)).parts :=
    mem_parts_mapClopenPartition_iff.mpr (by simpa using v.part_mem)
  have hx_iso : h' x ∈ clopensOrderIso h' v.part :=
    mem_clopensOrderIso_iff.mpr (by simpa using hx)
  have hW_eq : W = clopensOrderIso h' v.part :=
    Clopens.eq_of_mem_parts hW hmem_iso
      (hZ'W (Clopens.mem_partOf (P (v.level + 1)) (h' x))) hx_iso
  exact ⟨redEdge (w := ⟨v.level + 1, Z', hZ'⟩) (v := v) rfl (hW_eq ▸ hZ'W),
    mem_redIncomingAt_iff.mpr ⟨by simp, by simp⟩⟩

/-- The unique red edge leaving a vertex `w` with `1 ≤ w.level`. -/
noncomputable def uniqueRedOutgoing {w : HDiagramVertex h P} (hw : 1 ≤ w.level) :
    Quiver.Total (HDiagramVertex h P) :=
  let h' := h ^ ((-1 : ℤ) ^ (w.level - 1))
  let hle := le_map_zpow_neg_one_pow hdyn (w.level - 1) (w.level - 1)
  let hmem : w.part ∈ (P (w.level - 1 + 1)).parts := by rw [Nat.sub_add_cancel hw]; exact w.part_mem
  redEdge (w := w)
    (v := ⟨w.level - 1, clopensOrderIso h'.symm (Clopens.enclosingPart hle hmem),
      mem_parts_mapClopenPartition_iff.mp (Clopens.enclosingPart_mem_parts hle hmem)⟩)
    (Nat.sub_add_cancel hw).symm
    (by
      dsimp only; rw [clopensOrderIso_apply_symm]
      exact Clopens.le_enclosingPart hle hmem)

@[simp] theorem uniqueRedOutgoing_left {w : HDiagramVertex h P} (hw : 1 ≤ w.level) :
    (uniqueRedOutgoing hdyn hw).left = w := by simp [uniqueRedOutgoing]

@[simp] theorem uniqueRedOutgoing_color {w : HDiagramVertex h P} (hw : 1 ≤ w.level) :
    (uniqueRedOutgoing hdyn hw).hom.color = .red := by simp [uniqueRedOutgoing]

@[simp] theorem uniqueRedOutgoing_right_level {w : HDiagramVertex h P} (hw : 1 ≤ w.level) :
    (uniqueRedOutgoing hdyn hw).right.level = w.level - 1 := by simp [uniqueRedOutgoing]

/-- The source block of `w` lies inside $h^{(-1)^{w.\mathrm{level}-1}}$ of the range block of
`uniqueRedOutgoing hdyn hw`. -/
theorem le_uniqueRedOutgoing_target {w : HDiagramVertex h P} (hw : 1 ≤ w.level) :
    w.part ≤ clopensOrderIso (h ^ ((-1 : ℤ) ^ (w.level - 1)))
      (uniqueRedOutgoing hdyn hw).right.part := by
  have ht := (uniqueRedOutgoing hdyn hw).hom.le_target_of_red (uniqueRedOutgoing_color hdyn hw)
  rwa [uniqueRedOutgoing_left hdyn hw, uniqueRedOutgoing_right_level hdyn hw] at ht

/-- Any red edge with source `w` equals `uniqueRedOutgoing hdyn hw`. -/
theorem eq_uniqueRedOutgoing_of_red {w : HDiagramVertex h P} (hw : 1 ≤ w.level)
    {g : Quiver.Total (HDiagramVertex h P)} (hl : g.left = w) (hc : g.hom.color = .red) :
    g = uniqueRedOutgoing hdyn hw := by
  have hr_lvl : g.right.level = w.level - 1 := by
    have hlvl := g.hom.level_eq; rw [hl] at hlvl; omega
  have hr_mem : g.right.part ∈ (P (w.level - 1)).parts := by rw [← hr_lvl]; exact g.right.part_mem
  let h' := h ^ ((-1 : ℤ) ^ (w.level - 1))
  let hle := le_map_zpow_neg_one_pow hdyn (w.level - 1) (w.level - 1)
  have hmem : w.part ∈ (P (w.level - 1 + 1)).parts := by
    rw [Nat.sub_add_cancel hw]; exact w.part_mem
  have hmem_map :
      clopensOrderIso h' g.right.part ∈ (mapClopenPartition h' (P (w.level - 1))).parts :=
    mem_parts_mapClopenPartition_iff.mpr (by simpa using hr_mem)
  have hW_eq : clopensOrderIso h' g.right.part = Clopens.enclosingPart hle hmem :=
    ((Clopens.enclosingPart_eq_iff hle hmem hmem_map).mpr
      (by have ht := g.hom.le_target_of_red hc; rw [hl, hr_lvl] at ht; exact ht)).symm
  have hpart : g.right.part = (uniqueRedOutgoing hdyn hw).right.part := by
    have hcon := congrArg (clopensOrderIso h'.symm) hW_eq
    rw [clopensOrderIso_symm_apply] at hcon
    rw [hcon]; simp [uniqueRedOutgoing, h']
  exact total_ext (hl.trans (uniqueRedOutgoing_left hdyn hw).symm)
    (HDiagramVertex.ext (hr_lvl.trans (uniqueRedOutgoing_right_level hdyn hw).symm) hpart)
    (hc.trans (uniqueRedOutgoing_color hdyn hw).symm)

/-- Every vertex `w` at level `≥ 1` has a unique outgoing red edge. -/
theorem existsUnique_red_outgoing {w : HDiagramVertex h P} (hw : 1 ≤ w.level) :
    ∃! g : Quiver.Total (HDiagramVertex h P), g.left = w ∧ g.hom.color = .red :=
  ⟨uniqueRedOutgoing hdyn hw, ⟨uniqueRedOutgoing_left hdyn hw,
    uniqueRedOutgoing_color hdyn hw⟩,
    fun _ ⟨hl, hc⟩ ↦ eq_uniqueRedOutgoing_of_red hdyn hw hl hc⟩

/-- Bijection between level-`n` red edges $R^{(n)}$ and level-$(n + 1)$ vertices $F^{0, n + 1}$.
-/
noncomputable def redLevelEdgesEquiv (n : ℕ) :
    redLevelEdges h P n ≃ { w : HDiagramVertex h P // w.level = n + 1 } where
  toFun g := ⟨g.1.left, g.1.hom.level_eq.trans
    (congrArg (· + 1) (mem_redLevelEdges_iff.mp g.2).1)⟩
  invFun w := ⟨uniqueRedOutgoing hdyn (by omega : 1 ≤ w.1.level),
    mem_redLevelEdges_iff.mpr
      ⟨by rw [uniqueRedOutgoing_right_level, w.2, Nat.add_sub_cancel],
        uniqueRedOutgoing_color hdyn _⟩⟩
  left_inv g := by
    obtain ⟨g, hg⟩ := g
    obtain ⟨hr, hc⟩ := mem_redLevelEdges_iff.mp hg
    exact Subtype.ext (eq_uniqueRedOutgoing_of_red hdyn
      (by have := g.hom.level_eq; rw [hr] at this; omega) rfl hc).symm
  right_inv w := Subtype.ext (uniqueRedOutgoing_left hdyn (by omega : 1 ≤ w.1.level))

/-- The number of level-`n` red edges equals `#(P (n + 1)).parts`. -/
theorem card_redLevelEdges (n : ℕ) :
    Nat.card (redLevelEdges h P n) = #(P (n + 1)).parts := by
  rw [Nat.card_congr (redLevelEdgesEquiv hdyn n), card_vertex_level_eq]

/-- The number of level-`n` red edges equals the number of level-$(n + 1)$ vertices. -/
theorem card_redLevelEdges_eq_vertex (n : ℕ) :
    Nat.card (redLevelEdges h P n) = Nat.card (hDiagramVertexLevel h P (n + 1)) := by
  rw [card_redLevelEdges hdyn n, card_hDiagramVertexLevel]

end DynOnly

section SeparationAndCards
variable (hstep : ∀ n : ℕ, P (n + 1) ≤ P n)
variable (hdyn : ∀ n : ℕ, P (n + 1) ≤ Clopens.wedge
  (mapClopenPartition h (P n)) (mapClopenPartition h.symm (P n)))
include hstep hdyn

/-- The canonical two-color separation `D` on `HDiagramVertex h P` placing `{B_Z, R_Z}` at each
vertex `v`. -/
def hDiagramSeparation : Separation (HDiagramVertex h P) where
  atVertex v :=
    SetPartition.ofPair (blueIncomingAt_nonempty hstep v) (redIncomingAt_nonempty hdyn v)
      (disjoint_blueIncomingAt_redIncomingAt v) (blueIncomingAt_union_redIncomingAt v)

@[simp] theorem coe_hDiagramSeparation_atVertex (v : HDiagramVertex h P) :
    ((hDiagramSeparation hstep hdyn).atVertex v :
      Set (Set (Quiver.Total (HDiagramVertex h P)))) =
      {blueIncomingAt v, redIncomingAt v} := by
  dsimp only [hDiagramSeparation]; rw [SetPartition.coe_ofPair]

@[simp] theorem card_hDiagramSeparation_atVertex (v : HDiagramVertex h P) :
    Nat.card ((hDiagramSeparation hstep hdyn).atVertex v) = 2 := by
  dsimp only [hDiagramSeparation]
  exact SetPartition.card_ofPair (blueIncomingAt_nonempty hstep v) (redIncomingAt_nonempty hdyn v)
    (disjoint_blueIncomingAt_redIncomingAt v) (blueIncomingAt_union_redIncomingAt v)

/-- The total number of level-`n` edges satisfies $|F^{1, n}| = 2 |F^{0, n + 1}|$. -/
theorem card_hDiagramEdgeLevel (n : ℕ) :
    Nat.card (hDiagramEdgeLevel h P n) = 2 * Nat.card (hDiagramVertexLevel h P (n + 1)) := by
  classical
  have hunion : Nat.card (hDiagramEdgeLevel h P n) =
      Nat.card (blueLevelEdges h P n ⊕ redLevelEdges h P n) := by
    rw [← blueLevelEdges_union_redLevelEdges h P n]
    exact Nat.card_congr (Equiv.Set.union (disjoint_blueLevelEdges_redLevelEdges h P n))
  have _ : Finite (blueLevelEdges h P n) :=
    (finite_hDiagramEdgeLevel h P n).subset fun _ hg ↦ (mem_blueLevelEdges_iff.mp hg).1
  have _ : Finite (redLevelEdges h P n) :=
    (finite_hDiagramEdgeLevel h P n).subset fun _ hg ↦ (mem_redLevelEdges_iff.mp hg).1
  rw [hunion, Nat.card_sum, card_blueLevelEdges_eq_vertex hstep n,
    card_redLevelEdges_eq_vertex hdyn n, two_mul]

/-- The total number of level-`n` edges equals `2 * #(P (n + 1)).parts`. -/
theorem card_hDiagramEdgeLevel_eq_two_mul (n : ℕ) :
    Nat.card (hDiagramEdgeLevel h P n) = 2 * #(P (n + 1)).parts := by
  rw [card_hDiagramEdgeLevel hstep hdyn n, card_hDiagramVertexLevel]

end SeparationAndCards
end StepAndDynObservations

section RefinedSpecializations
variable {X : Type u} [MetricSpace X] [Nonempty X]
variable {h : X ≃ₜ X} {P : ℕ → Finpartition (⊤ : TopologicalSpace.Clopens X)}

/-- The separation on the $h$-diagram induced by an $h$-refined partition sequence `P`. -/
def hDiagramSeparationOfIsRefined (hP : IsHRefinedPartitionSeq h P) :
    Separation (HDiagramVertex h P) :=
  hDiagramSeparation hP.toIsRefinedPartitionSeq.step_le hP.le_wedge_map

theorem hDiagramSeparationOfIsRefined_def (hP : IsHRefinedPartitionSeq h P) :
    hDiagramSeparationOfIsRefined hP =
      hDiagramSeparation hP.toIsRefinedPartitionSeq.step_le hP.le_wedge_map := by rfl

@[simp] theorem coe_hDiagramSeparationOfIsRefined_atVertex (hP : IsHRefinedPartitionSeq h P)
    (v : HDiagramVertex h P) :
    ((hDiagramSeparationOfIsRefined hP).atVertex v :
      Set (Set (Quiver.Total (HDiagramVertex h P)))) =
      {blueIncomingAt v, redIncomingAt v} := by
  rw [hDiagramSeparationOfIsRefined_def, coe_hDiagramSeparation_atVertex]

@[simp] theorem card_hDiagramSeparationOfIsRefined_atVertex (hP : IsHRefinedPartitionSeq h P)
    (v : HDiagramVertex h P) :
    Nat.card ((hDiagramSeparationOfIsRefined hP).atVertex v) = 2 :=
  card_hDiagramSeparation_atVertex hP.toIsRefinedPartitionSeq.step_le hP.le_wedge_map v

/-- The Bratteli grading on the $h$-diagram induced by an $h$-refined partition sequence `P`. -/
def hDiagramBratteliGradingOfIsRefined (hP : IsHRefinedPartitionSeq h P) :
    BratteliGrading (HDiagramVertex h P) :=
  hDiagramBratteliGrading hP.toIsRefinedPartitionSeq.step_le

theorem hDiagramBratteliGradingOfIsRefined_def (hP : IsHRefinedPartitionSeq h P) :
    hDiagramBratteliGradingOfIsRefined hP =
      hDiagramBratteliGrading hP.toIsRefinedPartitionSeq.step_le := by rfl

@[simp] theorem hDiagramBratteliGradingOfIsRefined_level (hP : IsHRefinedPartitionSeq h P)
    (v : HDiagramVertex h P) : (hDiagramBratteliGradingOfIsRefined hP).level v = v.level :=
  hDiagramBratteliGrading_level hP.toIsRefinedPartitionSeq.step_le v

end RefinedSpecializations

end Papers.arxiv_2603_14540
