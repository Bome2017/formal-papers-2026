module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro M. Roch, "Signotopes Induce Unique
   Sink Orientations on Grids", arXiv:2604.04097 (v1), https://arxiv.org/abs/2604.04097v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04097.DoubleTwist
public import Papers.arxiv_2604_04097.FelsnerWeil
import Mathlib.Tactic.FinCases

/-!
# Grid Orientation Induced by a Block Signotope, Acyclicity (Lemma 2), and Restriction (Lemma 4)

This module formalizes the grid orientation $\mathcal{O}_\chi$ induced by a block signotope,
**Lemma 2** (acyclicity of $\mathcal{O}_\chi$), and
**Lemma 4** (inheritance of being induced by a block signotope on subgrids) from Section 3
(lines 197–246) of Sandro M. Roch,
*Signotopes Induce Unique Sink Orientations on Grids* (`arXiv:2604.04097v1`).

## Main declarations

* `Papers.arxiv_2604_04097.BlockPartition.toSubgrid`,
  `Papers.arxiv_2604_04097.BlockSignotope.toSubgrid`, `Papers.arxiv_2604_04097.vertexSet`:
  vertex subset representation.
* `Papers.arxiv_2604_04097.signotopeArc`, `Papers.arxiv_2604_04097.inducedOrientation`,
  `Papers.arxiv_2604_04097.BlockSignotope.inducedOrientation`: induced orientation
  $\mathcal{O}_\chi$.
* `Papers.arxiv_2604_04097.BlockSignotope.isAcyclicIn_inducedOrientation`: **Lemma 2**.
* `Papers.arxiv_2604_04097.BlockSignotope.restrict`,
  `Papers.arxiv_2604_04097.BlockSignotope.contractToGridDim`,
  `Papers.arxiv_2604_04097.BlockSignotope.gridIsoContractToGridDim`,
  `Papers.arxiv_2604_04097.BlockSignotope.exists_blockSignotope_isGridIso`: **Lemma 4**.

## Source correspondence

* Section 3, lines 202–246: all declarations in this module.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_04097

open Finset

/-! ### 1. Subgrid and vertex set bridge -/

/-- The grid $C_1 \times \cdots \times C_r$ associated with a block partition
$C_1 \dot{\cup} \cdots \dot{\cup} C_r$. -/
def BlockPartition.toSubgrid {r : ℕ} (P : BlockPartition r) : Subgrid r :=
  ⟨P.blocks, P.nonempty⟩

@[simp, grind =]
theorem BlockPartition.toSubgrid_blocks {r : ℕ} (P : BlockPartition r) :
    P.toSubgrid.blocks = P.blocks := rfl

/-- The grid $C_1 \times \cdots \times C_r$ associated with a block signotope. -/
def BlockSignotope.toSubgrid {r : ℕ} (B : BlockSignotope r) : Subgrid r :=
  B.toBlockPartition.toSubgrid

theorem BlockSignotope.toSubgrid_def {r : ℕ} (B : BlockSignotope r) :
    B.toSubgrid = B.toBlockPartition.toSubgrid := rfl

@[simp, grind =]
theorem BlockSignotope.toSubgrid_blocks {r : ℕ} (B : BlockSignotope r) :
    B.toSubgrid.blocks = B.blocks := rfl

/-- The finite set $\{v_1, \ldots, v_r\} \subseteq \mathbb{N}$ of coordinates of an $r$-tuple
$v : \mathrm{Fin}\ r \to \mathbb{N}$. -/
def vertexSet {r : ℕ} (v : Fin r → ℕ) : Finset ℕ :=
  Finset.univ.image v

theorem vertexSet_def {r : ℕ} (v : Fin r → ℕ) :
    vertexSet v = Finset.univ.image v := rfl

@[simp, grind =]
theorem mem_vertexSet {r : ℕ} {v : Fin r → ℕ} {x : ℕ} :
    x ∈ vertexSet v ↔ ∃ i : Fin r, v i = x := by
  simp [vertexSet]

theorem apply_mem_vertexSet {r : ℕ} (v : Fin r → ℕ) (i : Fin r) :
    v i ∈ vertexSet v :=
  mem_vertexSet.mpr ⟨i, rfl⟩

/-- Any vertex $v \in C_1 \times \cdots \times C_r$ of a block partition is strictly increasing
with respect to the coordinate index. -/
theorem BlockPartition.strictMono_of_mem_verts {r : ℕ} (P : BlockPartition r)
    {v : Fin r → ℕ} (hv : v ∈ P.toSubgrid.verts) : StrictMono v :=
  fun _ _ hij ↦ P.block_lt hij _ (Subgrid.mem_verts.mp hv _) _ (Subgrid.mem_verts.mp hv _)

/-- Any vertex $v \in C_1 \times \cdots \times C_r$ of a block partition has pairwise distinct
coordinates. -/
theorem BlockPartition.injective_of_mem_verts {r : ℕ} (P : BlockPartition r)
    {v : Fin r → ℕ} (hv : v ∈ P.toSubgrid.verts) : Function.Injective v :=
  (P.strictMono_of_mem_verts hv).injective

/-- For any vertex $v \in C_1 \times \cdots \times C_r$ of a block partition, its coordinate set
`vertexSet v` has cardinality $r$. -/
theorem BlockPartition.card_vertexSet_of_mem_verts {r : ℕ} (P : BlockPartition r)
    {v : Fin r → ℕ} (hv : v ∈ P.toSubgrid.verts) : #(vertexSet v) = r := by
  rw [vertexSet, Finset.card_image_of_injective _ (P.injective_of_mem_verts hv),
    Finset.card_univ, Fintype.card_fin]

/-- For any vertex $v \in C_1 \times \cdots \times C_r$ of a block partition, `vertexSet v` is a
subset of the ground set $C_1 \cup \cdots \cup C_r$. -/
theorem BlockPartition.vertexSet_subset_groundSet {r : ℕ} (P : BlockPartition r)
    {v : Fin r → ℕ} (hv : v ∈ P.toSubgrid.verts) : vertexSet v ⊆ P.groundSet := by
  intro x hx
  rcases mem_vertexSet.mp hx with ⟨i, rfl⟩
  exact P.subset_groundSet i (Subgrid.mem_verts.mp hv i)

/-- For two vertices $u, v \in C_1 \times \cdots \times C_r$ of a block partition, $u_i = v_j$
implies $i = j$. -/
theorem BlockPartition.eq_of_mem_verts_of_apply_eq {r : ℕ} (P : BlockPartition r)
    {u v : Fin r → ℕ} (hu : u ∈ P.toSubgrid.verts) (hv : v ∈ P.toSubgrid.verts)
    {i j : Fin r} (hEq : u i = v j) : i = j := by
  by_contra hij
  exact Finset.disjoint_left.mp (P.disjoint hij)
    (Subgrid.mem_verts.mp hu i) (hEq ▸ Subgrid.mem_verts.mp hv j)

/-- If $u$ and $v$ are adjacent in dimension $i$, then
$\mathrm{vertexSet}(u) \cup \mathrm{vertexSet}(v)$ equals
$\mathrm{insert}\ (v_i)\ (\mathrm{vertexSet}(u))$. -/
theorem AdjInDim.vertexSet_union_eq_insert_right {r : ℕ} {i : Fin r} {u v : Fin r → ℕ}
    (h : AdjInDim i u v) :
    vertexSet u ∪ vertexSet v = insert (v i) (vertexSet u) := by
  ext x
  simp only [Finset.mem_union, Finset.mem_insert, mem_vertexSet]
  refine ⟨?_, ?_⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact Or.inr ⟨j, rfl⟩
    · obtain rfl | hji := eq_or_ne j i
      · exact Or.inl rfl
      · exact Or.inr ⟨j, h.2 j hji⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact Or.inr ⟨i, rfl⟩
    · exact Or.inl ⟨j, rfl⟩

/-- If $u$ and $v$ are adjacent in dimension $i$, then
$\mathrm{vertexSet}(u) \cup \mathrm{vertexSet}(v)$ equals
$\mathrm{insert}\ (u_i)\ (\mathrm{vertexSet}(v))$. -/
theorem AdjInDim.vertexSet_union_eq_insert_left {r : ℕ} {i : Fin r} {u v : Fin r → ℕ}
    (h : AdjInDim i u v) :
    vertexSet u ∪ vertexSet v = insert (u i) (vertexSet v) := by
  rw [Finset.union_comm, h.symm.vertexSet_union_eq_insert_right]

/-- If $u, v \in C_1 \times \cdots \times C_r$ are adjacent in dimension $i$, then $v_i \notin
\mathrm{vertexSet}(u)$. -/
theorem BlockPartition.notMem_vertexSet_of_adjInDim_right {r : ℕ} (P : BlockPartition r)
    {i : Fin r} {u v : Fin r → ℕ} (hu : u ∈ P.toSubgrid.verts) (hv : v ∈ P.toSubgrid.verts)
    (hadj : AdjInDim i u v) : v i ∉ vertexSet u := by
  rw [mem_vertexSet]
  rintro ⟨j, hEq⟩
  have hji : j = i := P.eq_of_mem_verts_of_apply_eq hu hv hEq
  subst hji
  exact hadj.1 hEq

/-- If $u, v \in C_1 \times \cdots \times C_r$ are adjacent in dimension $i$, then $u_i \notin
\mathrm{vertexSet}(v)$. -/
theorem BlockPartition.notMem_vertexSet_of_adjInDim_left {r : ℕ} (P : BlockPartition r)
    {i : Fin r} {u v : Fin r → ℕ} (hu : u ∈ P.toSubgrid.verts) (hv : v ∈ P.toSubgrid.verts)
    (hadj : AdjInDim i u v) : u i ∉ vertexSet v :=
  P.notMem_vertexSet_of_adjInDim_right hv hu hadj.symm

/-- If $u, v \in C_1 \times \cdots \times C_r$ are adjacent in dimension $i$, then
$\mathrm{vertexSet}(u) \cap \mathrm{vertexSet}(v)$ equals
$(\mathrm{vertexSet}(u)).\mathrm{erase}\ (u_i)$. -/
theorem BlockPartition.vertexSet_inter_eq_erase {r : ℕ} (P : BlockPartition r)
    {i : Fin r} {u v : Fin r → ℕ} (hu : u ∈ P.toSubgrid.verts) (hv : v ∈ P.toSubgrid.verts)
    (hadj : AdjInDim i u v) :
    vertexSet u ∩ vertexSet v = (vertexSet u).erase (u i) := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_erase, mem_vertexSet]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨j, rfl⟩, ⟨k, hEq⟩⟩
    refine ⟨?_, ⟨j, rfl⟩⟩
    intro hji
    exact P.notMem_vertexSet_of_adjInDim_left hu hv hadj (hji ▸ mem_vertexSet.mpr ⟨k, hEq⟩)
  · rintro ⟨hne, ⟨j, rfl⟩⟩
    have hji : j ≠ i := fun h ↦ hne (congrArg u h)
    exact ⟨⟨j, rfl⟩, ⟨j, (hadj.2 j hji).symm⟩⟩

/-- If $u, v \in C_1 \times \cdots \times C_r$ are adjacent in dimension $i$, then
$|\mathrm{vertexSet}(u) \cap \mathrm{vertexSet}(v)| = r - 1$. -/
theorem BlockPartition.card_vertexSet_inter_of_adjInDim {r : ℕ} (P : BlockPartition r)
    {i : Fin r} {u v : Fin r → ℕ} (hu : u ∈ P.toSubgrid.verts) (hv : v ∈ P.toSubgrid.verts)
    (hadj : AdjInDim i u v) :
    #(vertexSet u ∩ vertexSet v) = r - 1 := by
  rw [P.vertexSet_inter_eq_erase hu hv hadj,
    Finset.card_erase_of_mem (apply_mem_vertexSet u i),
    P.card_vertexSet_of_mem_verts hu]

/-! ### 2. Induced grid orientation $\mathcal{O}_\chi$ -/

/-- The directed edge relation of the grid orientation $\mathcal{O}_\chi$ induced by a sign map
$\chi : \mathrm{Finset}\ \mathbb{N} \to \mathrm{Bool}$ (Section 3, line 204): if $u$ and $v$
differ only in coordinate $i$ with $u_i < v_i$, then $u \to v$ when
$\chi(\mathrm{vertexSet}(u) \cup \mathrm{vertexSet}(v)) = +$, and $v \to u$ when
$\chi(\mathrm{vertexSet}(u) \cup \mathrm{vertexSet}(v)) = -$. -/
def signotopeArc {r : ℕ} (χ : Finset ℕ → Bool) (u v : Fin r → ℕ) : Prop :=
  ∃ i : Fin r, AdjInDim i u v ∧
    ((u i < v i ∧ χ (vertexSet u ∪ vertexSet v) = true) ∨
      (v i < u i ∧ χ (vertexSet u ∪ vertexSet v) = false))

theorem signotopeArc_def {r : ℕ} (χ : Finset ℕ → Bool) (u v : Fin r → ℕ) :
    signotopeArc χ u v ↔
      ∃ i : Fin r, AdjInDim i u v ∧
        ((u i < v i ∧ χ (vertexSet u ∪ vertexSet v) = true) ∨
          (v i < u i ∧ χ (vertexSet u ∪ vertexSet v) = false)) := Iff.rfl

/-- The grid orientation $\mathcal{O}_\chi$ induced by a sign map $\chi$ (Section 3, line 204). -/
def inducedOrientation {r : ℕ} (χ : Finset ℕ → Bool) : GridOrientation r where
  arc := signotopeArc χ
  arc_gridAdj := fun ⟨i, hadj, _⟩ ↦ ⟨i, hadj⟩
  arc_asymm := by
    rintro u v ⟨i, hadj, hor₁⟩ ⟨j, hadj', hor₂⟩
    have hij : i = j := hadj.eq_of_adjInDim hadj'.symm
    subst hij
    rw [Finset.union_comm (vertexSet v) (vertexSet u)] at hor₂
    rcases hor₁ with ⟨hlt₁, hchi₁⟩ | ⟨hgt₁, hchi₁⟩ <;>
      rcases hor₂ with ⟨hlt₂, hchi₂⟩ | ⟨hgt₂, hchi₂⟩
    · exact lt_asymm hlt₁ hlt₂
    · exact Bool.false_ne_true (hchi₂.symm.trans hchi₁)
    · exact Bool.false_ne_true (hchi₁.symm.trans hchi₂)
    · exact lt_asymm hgt₁ hgt₂
  arc_total := by
    rintro u v ⟨i, hadj⟩
    rcases lt_or_gt_of_ne hadj.1 with hlt | hgt <;>
      cases hchi : χ (vertexSet u ∪ vertexSet v)
    · exact Or.inr ⟨i, hadj.symm, Or.inr ⟨hlt, by rwa [Finset.union_comm]⟩⟩
    · exact Or.inl ⟨i, hadj, Or.inl ⟨hlt, hchi⟩⟩
    · exact Or.inl ⟨i, hadj, Or.inr ⟨hgt, hchi⟩⟩
    · exact Or.inr ⟨i, hadj.symm, Or.inl ⟨hgt, by rwa [Finset.union_comm]⟩⟩

@[simp, grind =]
theorem inducedOrientation_arc {r : ℕ} (χ : Finset ℕ → Bool) (u v : Fin r → ℕ) :
    (inducedOrientation χ).arc u v ↔ signotopeArc χ u v := Iff.rfl

/-- The grid orientation $\mathcal{O}_\chi$ induced by a block signotope $B$ (Section 3,
line 204). -/
def BlockSignotope.inducedOrientation {r : ℕ} (B : BlockSignotope r) : GridOrientation r :=
  _root_.Papers.arxiv_2604_04097.inducedOrientation B.chi

theorem BlockSignotope.inducedOrientation_def {r : ℕ} (B : BlockSignotope r) :
    B.inducedOrientation = _root_.Papers.arxiv_2604_04097.inducedOrientation B.chi := rfl

@[simp, grind =]
theorem BlockSignotope.inducedOrientation_arc {r : ℕ} (B : BlockSignotope r) (u v : Fin r → ℕ) :
    B.inducedOrientation.arc u v ↔ signotopeArc B.chi u v := Iff.rfl

/-- Along a grid edge of dimension $i$, the orientation `(inducedOrientation χ).arc u v` is
determined by comparing $u_i$ and $v_i$ and evaluating $\chi$ on
$\mathrm{vertexSet}(u) \cup \mathrm{vertexSet}(v)$. -/
theorem AdjInDim.inducedOrientation_arc_iff_union {r : ℕ} (χ : Finset ℕ → Bool)
    {i : Fin r} {u v : Fin r → ℕ} (hadj : AdjInDim i u v) :
    (inducedOrientation χ).arc u v ↔
      (u i < v i ∧ χ (vertexSet u ∪ vertexSet v) = true) ∨
        (v i < u i ∧ χ (vertexSet u ∪ vertexSet v) = false) := by
  refine ⟨fun ⟨j, hadj', hor⟩ ↦ ?_, fun hor ↦ ⟨i, hadj, hor⟩⟩
  have hij : i = j := hadj.eq_of_adjInDim hadj'
  subst hij
  exact hor

/-- Characterization of `(inducedOrientation χ).arc u v` when `AdjInDim i u v`, expressed using
`insert (v i) (vertexSet u)` and `insert (u i) (vertexSet v)`. -/
theorem AdjInDim.inducedOrientation_arc_iff {r : ℕ} (χ : Finset ℕ → Bool)
    {i : Fin r} {u v : Fin r → ℕ} (hadj : AdjInDim i u v) :
    (inducedOrientation χ).arc u v ↔
      (u i < v i ∧ χ (insert (v i) (vertexSet u)) = true) ∨
        (v i < u i ∧ χ (insert (u i) (vertexSet v)) = false) := by
  rw [hadj.inducedOrientation_arc_iff_union]
  congr! 2
  · rw [hadj.vertexSet_union_eq_insert_right]
  · rw [hadj.vertexSet_union_eq_insert_left]

/-- Characterization of `(inducedOrientation χ).arc u v` when `AdjInDim i u v`, expressed
uniformly using `insert (v i) (vertexSet u)`. -/
theorem AdjInDim.inducedOrientation_arc_iff_insert_right {r : ℕ} (χ : Finset ℕ → Bool)
    {i : Fin r} {u v : Fin r → ℕ} (hadj : AdjInDim i u v) :
    (inducedOrientation χ).arc u v ↔
      (u i < v i ∧ χ (insert (v i) (vertexSet u)) = true) ∨
        (v i < u i ∧ χ (insert (v i) (vertexSet u)) = false) := by
  rw [hadj.inducedOrientation_arc_iff_union, hadj.vertexSet_union_eq_insert_right]

/-- When `AdjInDim i u v` and `u i < v i`, `(inducedOrientation χ).arc u v` holds if and only if
`χ (insert (v i) (vertexSet u)) = true`. -/
theorem AdjInDim.inducedOrientation_arc_iff_of_lt {r : ℕ} (χ : Finset ℕ → Bool)
    {i : Fin r} {u v : Fin r → ℕ} (hadj : AdjInDim i u v) (hlt : u i < v i) :
    (inducedOrientation χ).arc u v ↔ χ (insert (v i) (vertexSet u)) = true := by
  rw [hadj.inducedOrientation_arc_iff_insert_right]
  have hnot : ¬v i < u i := not_lt_of_gt hlt
  simp [hlt, hnot]

/-- When `AdjInDim i u v` and `u i < v i`, `(inducedOrientation χ).arc v u` holds if and only if
`χ (insert (v i) (vertexSet u)) = false`. -/
theorem AdjInDim.inducedOrientation_arc_symm_iff_of_lt {r : ℕ} (χ : Finset ℕ → Bool)
    {i : Fin r} {u v : Fin r → ℕ} (hadj : AdjInDim i u v) (hlt : u i < v i) :
    (inducedOrientation χ).arc v u ↔ χ (insert (v i) (vertexSet u)) = false := by
  rw [hadj.symm.inducedOrientation_arc_iff_union, Finset.union_comm,
    hadj.vertexSet_union_eq_insert_right]
  have hnot : ¬v i < u i := not_lt_of_gt hlt
  simp [hlt, hnot]

/-! ### 3. Lemma 2: Acyclicity of $\mathcal{O}_\chi$ -/

/-- Any directed edge $u \to v$ of $\mathcal{O}_\chi$ between vertices
$u, v \in C_1 \times \cdots \times C_r$ induces a directed edge
$\mathrm{vertexSet}(u) \to \mathrm{vertexSet}(v)$ in the Felsner–Weil graph $G_\chi$
(Section 3, line 219). -/
theorem BlockPartition.felsnerWeilArc_of_inducedOrientation_arc {r : ℕ}
    (P : BlockPartition r) (χ : Finset ℕ → Bool) {u v : Fin r → ℕ}
    (hu : u ∈ P.toSubgrid.verts) (hv : v ∈ P.toSubgrid.verts)
    (harc : (inducedOrientation χ).arc u v) :
    FelsnerWeilArc r χ (vertexSet u) (vertexSet v) := by
  rcases harc with ⟨i, hadj, hor⟩
  refine ⟨P.card_vertexSet_of_mem_verts hu, P.card_vertexSet_of_mem_verts hv,
    P.card_vertexSet_inter_of_adjInDim hu hv hadj, u i, ?_, v i, ?_, hor⟩
  · exact Finset.mem_sdiff.mpr
      ⟨apply_mem_vertexSet u i, P.notMem_vertexSet_of_adjInDim_left hu hv hadj⟩
  · exact Finset.mem_sdiff.mpr
      ⟨apply_mem_vertexSet v i, P.notMem_vertexSet_of_adjInDim_right hu hv hadj⟩

/-- Any directed edge $u \to v$ of $B.\mathrm{inducedOrientation}$ between vertices
$u, v \in B.\mathrm{toSubgrid}.\mathrm{verts}$ induces a directed edge in the Felsner–Weil graph
$G_\chi$. -/
theorem BlockSignotope.felsnerWeilArc_of_inducedOrientation_arc {r : ℕ}
    (B : BlockSignotope r) {u v : Fin r → ℕ}
    (hu : u ∈ B.toSubgrid.verts) (hv : v ∈ B.toSubgrid.verts)
    (harc : B.inducedOrientation.arc u v) :
    FelsnerWeilArc r B.chi (vertexSet u) (vertexSet v) :=
  B.toBlockPartition.felsnerWeilArc_of_inducedOrientation_arc B.chi hu hv harc

private lemma transGen_felsnerWeilArc_of_inducedOrientation {r : ℕ} (B : BlockSignotope r)
    {u v : Fin r → ℕ}
    (h : Relation.TransGen
      (fun x y ↦ x ∈ B.toSubgrid.verts ∧ y ∈ B.toSubgrid.verts ∧ B.inducedOrientation.arc x y)
      u v) :
    Relation.TransGen
      (fun A B' ↦ A ⊆ B.groundSet ∧ B' ⊆ B.groundSet ∧ FelsnerWeilArc r B.chi A B')
      (vertexSet u) (vertexSet v) := by
  induction h with
  | single h₁ =>
    exact Relation.TransGen.single
      ⟨B.vertexSet_subset_groundSet h₁.1, B.vertexSet_subset_groundSet h₁.2.1,
        B.felsnerWeilArc_of_inducedOrientation_arc h₁.1 h₁.2.1 h₁.2.2⟩
  | tail _ h₂ ih =>
    exact Relation.TransGen.tail ih
      ⟨B.vertexSet_subset_groundSet h₂.1, B.vertexSet_subset_groundSet h₂.2.1,
        B.felsnerWeilArc_of_inducedOrientation_arc h₂.1 h₂.2.1 h₂.2.2⟩

/-- **Lemma 2** (`\label{lemma:signotopes_are_acyclic}`, Section 3, line 221):
For every block signotope $B$, the induced grid orientation $\mathcal{O}_\chi$ is acyclic on
$B.\mathrm{toSubgrid}$. -/
theorem BlockSignotope.isAcyclicIn_inducedOrientation {r : ℕ} (B : BlockSignotope r) :
    IsAcyclicIn B.inducedOrientation B.toSubgrid := by
  intro v hv hcyc
  exact felsnerWeilArc_acyclic B.isSignotope (B.vertexSet_subset_groundSet hv)
    (transGen_felsnerWeilArc_of_inducedOrientation B hcyc)

/-- The grid orientation induced by a block signotope $B$ is acyclic on every subgrid
$S \le B.\mathrm{toSubgrid}$. -/
theorem BlockSignotope.isAcyclicIn_inducedOrientation_of_le {r : ℕ} (B : BlockSignotope r)
    {S : Subgrid r} (hS : S ≤ B.toSubgrid) :
    IsAcyclicIn B.inducedOrientation S :=
  B.isAcyclicIn_inducedOrientation.mono hS

/-! ### 4. Lemma 4: Subgrids inherit being induced by a block signotope -/

/-- Restriction of a block partition $P$ to a subgrid $S \le P.\mathrm{toSubgrid}$ of the same
arity $r$. -/
def BlockPartition.restrict {r : ℕ} (P : BlockPartition r) (S : Subgrid r)
    (hS : S ≤ P.toSubgrid) : BlockPartition r where
  blocks := S.blocks
  nonempty := S.nonempty
  block_lt hij c hc c' hc' := P.block_lt hij c (hS _ hc) c' (hS _ hc')

@[simp, grind =]
theorem BlockPartition.restrict_blocks {r : ℕ} (P : BlockPartition r) (S : Subgrid r)
    (hS : S ≤ P.toSubgrid) : (P.restrict S hS).blocks = S.blocks := rfl

@[simp, grind =]
theorem BlockPartition.restrict_toSubgrid {r : ℕ} (P : BlockPartition r) (S : Subgrid r)
    (hS : S ≤ P.toSubgrid) : (P.restrict S hS).toSubgrid = S := rfl

theorem BlockPartition.restrict_groundSet_subset {r : ℕ} (P : BlockPartition r) (S : Subgrid r)
    (hS : S ≤ P.toSubgrid) : (P.restrict S hS).groundSet ⊆ P.groundSet := by
  intro x hx
  rcases (P.restrict S hS).mem_groundSet.mp hx with ⟨i, hi⟩
  exact P.subset_groundSet i (hS i hi)

/-- Same-arity restriction of a block signotope $B$ to a subgrid $S \le B.\mathrm{toSubgrid}$
(Section 3, Lemma 4 proof, lines 239–240). -/
def BlockSignotope.restrict {r : ℕ} (B : BlockSignotope r) (S : Subgrid r)
    (hS : S ≤ B.toSubgrid) : BlockSignotope r where
  toBlockPartition := B.toBlockPartition.restrict S hS
  chi := B.chi
  isSignotope := B.isSignotope.mono (B.toBlockPartition.restrict_groundSet_subset S hS)

@[simp, grind =]
theorem BlockSignotope.restrict_blocks {r : ℕ} (B : BlockSignotope r) (S : Subgrid r)
    (hS : S ≤ B.toSubgrid) : (B.restrict S hS).blocks = S.blocks := rfl

@[simp, grind =]
theorem BlockSignotope.restrict_chi {r : ℕ} (B : BlockSignotope r) (S : Subgrid r)
    (hS : S ≤ B.toSubgrid) : (B.restrict S hS).chi = B.chi := rfl

@[simp, grind =]
theorem BlockSignotope.restrict_toSubgrid {r : ℕ} (B : BlockSignotope r) (S : Subgrid r)
    (hS : S ≤ B.toSubgrid) : (B.restrict S hS).toSubgrid = S := rfl

@[simp, grind =]
theorem BlockSignotope.restrict_inducedOrientation {r : ℕ} (B : BlockSignotope r)
    (S : Subgrid r) (hS : S ≤ B.toSubgrid) :
    (B.restrict S hS).inducedOrientation = B.inducedOrientation := rfl

/-- The set of active coordinates $\{i : \mathrm{Fin}\ r \mid 1 < |S_i|\}$ of a subgrid $S$. -/
def Subgrid.activeCoords {r : ℕ} (S : Subgrid r) : Finset (Fin r) :=
  {i : Fin r | 1 < #(S.blocks i)}

@[simp, grind =]
theorem Subgrid.mem_activeCoords {r : ℕ} (S : Subgrid r) {i : Fin r} :
    i ∈ S.activeCoords ↔ 1 < #(S.blocks i) := by
  simp [Subgrid.activeCoords]

@[simp, grind =]
theorem Subgrid.card_activeCoords {r : ℕ} (S : Subgrid r) :
    #S.activeCoords = S.gridDim := rfl

/-- The order isomorphism `Fin S.gridDim ≃o S.activeCoords` enumerating the active coordinates
of $S$ in increasing order. -/
noncomputable def Subgrid.activeOrderIso {r : ℕ} (S : Subgrid r) :
    Fin S.gridDim ≃o S.activeCoords :=
  S.activeCoords.orderIsoOfFin rfl

/-- The set of inactive (singleton) coordinates $\{i : \mathrm{Fin}\ r \mid |S_i| \le 1\}$ of a
subgrid $S$. -/
def Subgrid.inactiveCoords {r : ℕ} (S : Subgrid r) : Finset (Fin r) :=
  {i : Fin r | #(S.blocks i) ≤ 1}

@[simp, grind =]
theorem Subgrid.mem_inactiveCoords {r : ℕ} (S : Subgrid r) {i : Fin r} :
    i ∈ S.inactiveCoords ↔ #(S.blocks i) ≤ 1 := by
  simp [Subgrid.inactiveCoords]

theorem Subgrid.mem_inactiveCoords_iff_notMem_activeCoords {r : ℕ} (S : Subgrid r) {i : Fin r} :
    i ∈ S.inactiveCoords ↔ i ∉ S.activeCoords := by
  simp [not_lt]

theorem Subgrid.card_blocks_eq_one_of_mem_inactiveCoords {r : ℕ} (S : Subgrid r) {i : Fin r}
    (hi : i ∈ S.inactiveCoords) : #(S.blocks i) = 1 :=
  le_antisymm (S.mem_inactiveCoords.mp hi) (S.one_le_card_blocks i)

theorem Subgrid.inactiveCoords_eq_compl {r : ℕ} (S : Subgrid r) :
    S.inactiveCoords = S.activeCoordsᶜ := by
  ext i
  simp

@[simp]
theorem Subgrid.card_inactiveCoords {r : ℕ} (S : Subgrid r) :
    #S.inactiveCoords = r - S.gridDim := by
  rw [S.inactiveCoords_eq_compl, Finset.card_compl, Fintype.card_fin, S.card_activeCoords]

/-- The set $\{c_i \mid |S_i| = 1\}$ of fixed coordinate values in the singleton blocks of $S$
(Section 3, Lemma 4 proof, lines 241–244). -/
def Subgrid.fixedElements {r : ℕ} (S : Subgrid r) : Finset ℕ :=
  S.inactiveCoords.biUnion S.blocks

@[simp, grind =]
theorem Subgrid.mem_fixedElements {r : ℕ} (S : Subgrid r) {x : ℕ} :
    x ∈ S.fixedElements ↔ ∃ i ∈ S.inactiveCoords, x ∈ S.blocks i := by
  simp [Subgrid.fixedElements]

/-- For a subgrid $S \le P.\mathrm{toSubgrid}$ of a block partition, the cardinality of
`S.fixedElements` is $r - \dim S$. -/
theorem BlockPartition.card_fixedElements {r : ℕ} (P : BlockPartition r)
    (S : Subgrid r) (hS : S ≤ P.toSubgrid) :
    #S.fixedElements = r - S.gridDim := by
  rw [Subgrid.fixedElements, Finset.card_biUnion]
  · trans ∑ _i ∈ S.inactiveCoords, 1
    · exact Finset.sum_congr rfl fun i hi ↦ S.card_blocks_eq_one_of_mem_inactiveCoords hi
    · simp
  · intro i _ j _ hij
    exact Disjoint.mono (hS i) (hS j) (P.disjoint hij)

/-- For a subgrid $S \le P.\mathrm{toSubgrid}$ of a block partition, `S.fixedElements` is contained
in `P.groundSet`. -/
theorem BlockPartition.fixedElements_subset_groundSet {r : ℕ} (P : BlockPartition r)
    (S : Subgrid r) (hS : S ≤ P.toSubgrid) :
    S.fixedElements ⊆ P.groundSet := by
  intro x hx
  rcases S.mem_fixedElements.mp hx with ⟨i, _, hxi⟩
  exact P.subset_groundSet i (hS i hxi)

/-- The block partition of arity $\dim S$ obtained by keeping only the active blocks of
$S \le P.\mathrm{toSubgrid}$. -/
noncomputable def BlockPartition.contractToGridDim {r : ℕ} (P : BlockPartition r)
    (S : Subgrid r) (hS : S ≤ P.toSubgrid) : BlockPartition S.gridDim where
  blocks k := S.blocks (S.activeOrderIso k).1
  nonempty k := S.nonempty (S.activeOrderIso k).1
  block_lt {k₁ k₂} hlt c hc c' hc' := by
    have hlt' : (S.activeOrderIso k₁).1 < (S.activeOrderIso k₂).1 :=
      S.activeOrderIso.strictMono hlt
    exact P.block_lt hlt' c (hS _ hc) c' (hS _ hc')

@[simp, grind =]
theorem BlockPartition.contractToGridDim_blocks {r : ℕ} (P : BlockPartition r)
    (S : Subgrid r) (hS : S ≤ P.toSubgrid) (k : Fin S.gridDim) :
    (P.contractToGridDim S hS).blocks k = S.blocks (S.activeOrderIso k).1 := rfl

theorem BlockPartition.contractToGridDim_groundSet_subset {r : ℕ} (P : BlockPartition r)
    (S : Subgrid r) (hS : S ≤ P.toSubgrid) :
    (P.contractToGridDim S hS).groundSet ⊆ P.groundSet := by
  intro x hx
  rcases (P.contractToGridDim S hS).mem_groundSet.mp hx with ⟨k, hk⟩
  exact P.subset_groundSet (S.activeOrderIso k).1 (hS _ hk)

theorem BlockPartition.disjoint_contractToGridDim_groundSet_fixedElements {r : ℕ}
    (P : BlockPartition r) (S : Subgrid r) (hS : S ≤ P.toSubgrid) :
    Disjoint (P.contractToGridDim S hS).groundSet S.fixedElements := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases (P.contractToGridDim S hS).mem_groundSet.mp hx₁ with ⟨k, hk⟩
  rcases S.mem_fixedElements.mp hx₂ with ⟨j, hj, hxj⟩
  have hne : (S.activeOrderIso k).1 ≠ j := by
    intro hEq
    have hact : j ∈ S.activeCoords := hEq ▸ (S.activeOrderIso k).2
    exact (S.mem_inactiveCoords_iff_notMem_activeCoords.mp hj) hact
  exact Finset.disjoint_left.mp (P.disjoint hne) (hS _ hk) (hS _ hxj)

/-- Dimension-reducing contraction of a block signotope $B$ to a subgrid
$S \le B.\mathrm{toSubgrid}$, producing a block signotope of rank $\dim S + 1$
(Section 3, Lemma 4, lines 241–245). -/
noncomputable def BlockSignotope.contractToGridDim {r : ℕ} (B : BlockSignotope r)
    (S : Subgrid r) (hS : S ≤ B.toSubgrid) : BlockSignotope S.gridDim where
  toBlockPartition := B.toBlockPartition.contractToGridDim S hS
  chi := contractSignotope B.chi S.fixedElements
  isSignotope := by
    have hcard : (S.gridDim + 1) + #S.fixedElements = r + 1 := by
      rw [B.toBlockPartition.card_fixedElements S hS]
      have hle := S.gridDim_le
      omega
    have hχ : IsSignotope ((S.gridDim + 1) + #S.fixedElements) B.groundSet B.chi :=
      hcard.symm ▸ B.isSignotope
    exact hχ.contract
      (B.toBlockPartition.fixedElements_subset_groundSet S hS)
      (B.toBlockPartition.contractToGridDim_groundSet_subset S hS)
      (B.toBlockPartition.disjoint_contractToGridDim_groundSet_fixedElements S hS)

@[simp, grind =]
theorem BlockSignotope.contractToGridDim_blocks {r : ℕ} (B : BlockSignotope r)
    (S : Subgrid r) (hS : S ≤ B.toSubgrid) (k : Fin S.gridDim) :
    (B.contractToGridDim S hS).blocks k = S.blocks (S.activeOrderIso k).1 := rfl

@[simp, grind =]
theorem BlockSignotope.contractToGridDim_chi {r : ℕ} (B : BlockSignotope r)
    (S : Subgrid r) (hS : S ≤ B.toSubgrid) :
    (B.contractToGridDim S hS).chi = contractSignotope B.chi S.fixedElements := rfl

/-- Projection of a vertex $v \in S.\mathrm{verts}$ onto its active coordinates
$\mathrm{Fin}\ (\dim S) \to \mathbb{N}$. -/
noncomputable def Subgrid.projActive {r : ℕ} (S : Subgrid r) (v : Fin r → ℕ) :
    Fin S.gridDim → ℕ :=
  fun k ↦ v (S.activeOrderIso k).1

@[simp, grind =]
theorem Subgrid.projActive_apply {r : ℕ} (S : Subgrid r) (v : Fin r → ℕ) (k : Fin S.gridDim) :
    S.projActive v k = v (S.activeOrderIso k).1 := rfl

/-- Reconstruction of an $r$-tuple in $S.\mathrm{verts}$ from its active coordinates
$w : \mathrm{Fin}\ (\dim S) \to \mathbb{N}$. -/
noncomputable def Subgrid.embedActive {r : ℕ} (S : Subgrid r) (w : Fin S.gridDim → ℕ) :
    Fin r → ℕ :=
  fun i ↦
    if hi : i ∈ S.activeCoords then
      w (S.activeOrderIso.symm ⟨i, hi⟩)
    else
      (S.nonempty i).choose

theorem Subgrid.embedActive_def {r : ℕ} (S : Subgrid r) (w : Fin S.gridDim → ℕ) (i : Fin r) :
    S.embedActive w i =
      if hi : i ∈ S.activeCoords then w (S.activeOrderIso.symm ⟨i, hi⟩)
      else (S.nonempty i).choose := rfl

@[simp]
theorem Subgrid.embedActive_apply_of_mem {r : ℕ} (S : Subgrid r) (w : Fin S.gridDim → ℕ)
    {i : Fin r} (hi : i ∈ S.activeCoords) :
    S.embedActive w i = w (S.activeOrderIso.symm ⟨i, hi⟩) :=
  dite_eq_left hi

@[simp]
theorem Subgrid.embedActive_apply_of_notMem {r : ℕ} (S : Subgrid r) (w : Fin S.gridDim → ℕ)
    {i : Fin r} (hi : i ∉ S.activeCoords) :
    S.embedActive w i = (S.nonempty i).choose :=
  dite_eq_right hi

theorem Subgrid.eq_of_mem_blocks_of_mem_inactiveCoords {r : ℕ} (S : Subgrid r)
    {i : Fin r} (hi : i ∈ S.inactiveCoords) {a b : ℕ}
    (ha : a ∈ S.blocks i) (hb : b ∈ S.blocks i) : a = b :=
  Finset.card_le_one.mp (S.mem_inactiveCoords.mp hi) a ha b hb

theorem Subgrid.embedActive_projActive {r : ℕ} (S : Subgrid r)
    {v : Fin r → ℕ} (hv : v ∈ S.verts) :
    S.embedActive (S.projActive v) = v := by
  ext i
  rw [Subgrid.embedActive_def]; dsimp [Subgrid.projActive]
  split_ifs with hi
  · simp
  · have hinact : i ∈ S.inactiveCoords :=
      S.mem_inactiveCoords_iff_notMem_activeCoords.mpr hi
    exact S.eq_of_mem_blocks_of_mem_inactiveCoords hinact
      (S.nonempty i).choose_spec (Subgrid.mem_verts.mp hv i)

theorem Subgrid.projActive_embedActive {r : ℕ} (S : Subgrid r)
    (w : Fin S.gridDim → ℕ) :
    S.projActive (S.embedActive w) = w := by
  ext k
  dsimp [Subgrid.projActive]; rw [Subgrid.embedActive_def]
  split_ifs with hi
  · simp
  · exact False.elim (hi (S.activeOrderIso k).2)

theorem Subgrid.vertexSet_eq_projActive_union_fixedElements {r : ℕ} (S : Subgrid r)
    {v : Fin r → ℕ} (hv : v ∈ S.verts) :
    vertexSet v = vertexSet (S.projActive v) ∪ S.fixedElements := by
  ext x
  simp only [Finset.mem_union, mem_vertexSet, Subgrid.projActive_apply, Subgrid.mem_fixedElements]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, rfl⟩
    by_cases hi : i ∈ S.activeCoords
    · refine Or.inl ⟨S.activeOrderIso.symm ⟨i, hi⟩, ?_⟩
      simp
    · have hinact : i ∈ S.inactiveCoords :=
        S.mem_inactiveCoords_iff_notMem_activeCoords.mpr hi
      exact Or.inr ⟨i, hinact, Subgrid.mem_verts.mp hv i⟩
  · rintro (⟨k, rfl⟩ | ⟨i, hi, hxi⟩)
    · exact ⟨(S.activeOrderIso k).1, rfl⟩
    · refine ⟨i, ?_⟩
      exact S.eq_of_mem_blocks_of_mem_inactiveCoords hi (Subgrid.mem_verts.mp hv i) hxi

theorem Subgrid.adjInDim_projActive_iff {r : ℕ} (S : Subgrid r)
    {u v : Fin r → ℕ} (hu : u ∈ S.verts) (hv : v ∈ S.verts) (k : Fin S.gridDim) :
    AdjInDim k (S.projActive u) (S.projActive v) ↔ AdjInDim (S.activeOrderIso k).1 u v := by
  refine ⟨fun ⟨hne, hother⟩ ↦ ⟨hne, fun j hj ↦ ?_⟩,
    fun ⟨hne, hother⟩ ↦ ⟨hne, fun k' hk' ↦ ?_⟩⟩
  · by_cases hjact : j ∈ S.activeCoords
    · let k' : Fin S.gridDim := S.activeOrderIso.symm ⟨j, hjact⟩
      have hk' : k' ≠ k := by
        intro hEq
        apply hj
        have := congrArg (fun t ↦ (S.activeOrderIso t).1) hEq
        simpa [k'] using this
      simpa [Subgrid.projActive, k'] using hother k' hk'
    · have hjinact : j ∈ S.inactiveCoords :=
        S.mem_inactiveCoords_iff_notMem_activeCoords.mpr hjact
      exact S.eq_of_mem_blocks_of_mem_inactiveCoords hjinact
        (Subgrid.mem_verts.mp hu j) (Subgrid.mem_verts.mp hv j)
  · apply hother (S.activeOrderIso k').1
    intro hEq
    exact hk' (S.activeOrderIso.injective (Subtype.ext hEq))

theorem Subgrid.mem_activeCoords_of_adjInDim {r : ℕ} (S : Subgrid r)
    {u v : Fin r → ℕ} (hu : u ∈ S.verts) (hv : v ∈ S.verts) {i : Fin r}
    (hadj : AdjInDim i u v) : i ∈ S.activeCoords := by
  rw [Subgrid.mem_activeCoords]
  by_contra hnot
  have hinact : i ∈ S.inactiveCoords :=
    S.mem_inactiveCoords.mpr (not_lt.mp hnot)
  exact hadj.1 (S.eq_of_mem_blocks_of_mem_inactiveCoords hinact
    (Subgrid.mem_verts.mp hu i) (Subgrid.mem_verts.mp hv i))

/-- Dimension-preserving grid isomorphism between the orientation induced by $B$ on any subgrid
$S \le B.\mathrm{toSubgrid}$ and the orientation induced by the contracted block signotope
`B.contractToGridDim S hS` of rank $\dim S + 1$ (Section 3, Lemma 4, lines 233–246). -/
noncomputable def BlockSignotope.gridIsoContractToGridDim {r : ℕ} (B : BlockSignotope r)
    (S : Subgrid r) (hS : S ≤ B.toSubgrid) :
    GridIso B.inducedOrientation S
      (B.contractToGridDim S hS).inducedOrientation (B.contractToGridDim S hS).toSubgrid where
  toEquiv :=
    { toFun := fun u ↦ ⟨S.projActive u.1, Subgrid.mem_verts.mpr fun k ↦
        Subgrid.mem_verts.mp u.2 (S.activeOrderIso k).1⟩
      invFun := fun w ↦ ⟨S.embedActive w.1, Subgrid.mem_verts.mpr fun i ↦ by
        by_cases hi : i ∈ S.activeCoords
        · rw [Subgrid.embedActive_apply_of_mem S w.1 hi]
          simpa using Subgrid.mem_verts.mp w.2 (S.activeOrderIso.symm ⟨i, hi⟩)
        · rw [Subgrid.embedActive_apply_of_notMem S w.1 hi]
          exact (S.nonempty i).choose_spec⟩
      left_inv := fun u ↦ Subtype.ext (S.embedActive_projActive u.2)
      right_inv := fun w ↦ Subtype.ext (S.projActive_embedActive w.1) }
  arc_iff u v := by
    change B.inducedOrientation.arc u.1 v.1 ↔
      (B.contractToGridDim S hS).inducedOrientation.arc (S.projActive u.1) (S.projActive v.1)
    have hunion :
        vertexSet u.1 ∪ vertexSet v.1 =
          (vertexSet (S.projActive u.1) ∪ vertexSet (S.projActive v.1)) ∪ S.fixedElements := by
      rw [S.vertexSet_eq_projActive_union_fixedElements u.2,
        S.vertexSet_eq_projActive_union_fixedElements v.2]
      ext x
      simp only [Finset.mem_union]
      tauto
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hadj, hor⟩
      have hi : i ∈ S.activeCoords := S.mem_activeCoords_of_adjInDim u.2 v.2 hadj
      let k : Fin S.gridDim := S.activeOrderIso.symm ⟨i, hi⟩
      have hk : (S.activeOrderIso k).1 = i := by simp [k]
      refine ⟨k, (S.adjInDim_projActive_iff u.2 v.2 k).mpr (hk.symm ▸ hadj), ?_⟩
      simpa only [Subgrid.projActive_apply, hk, BlockSignotope.contractToGridDim_chi,
        contractSignotope_apply, ← hunion] using hor
    · rintro ⟨k, hadj, hor⟩
      refine ⟨(S.activeOrderIso k).1, (S.adjInDim_projActive_iff u.2 v.2 k).mp hadj, ?_⟩
      simpa only [Subgrid.projActive_apply, BlockSignotope.contractToGridDim_chi,
        contractSignotope_apply, ← hunion] using hor
  sameDim_iff u v u' v' := by
    change SameDim u.1 v.1 u'.1 v'.1 ↔
      SameDim (S.projActive u.1) (S.projActive v.1) (S.projActive u'.1) (S.projActive v'.1)
    refine ⟨?_, ?_⟩
    · rintro ⟨i, h₁, h₂⟩
      have hi : i ∈ S.activeCoords := S.mem_activeCoords_of_adjInDim u.2 v.2 h₁
      let k : Fin S.gridDim := S.activeOrderIso.symm ⟨i, hi⟩
      have hk : (S.activeOrderIso k).1 = i := by simp [k]
      exact ⟨k,
        (S.adjInDim_projActive_iff u.2 v.2 k).mpr (hk.symm ▸ h₁),
        (S.adjInDim_projActive_iff u'.2 v'.2 k).mpr (hk.symm ▸ h₂)⟩
    · rintro ⟨k, h₁, h₂⟩
      exact ⟨(S.activeOrderIso k).1,
        (S.adjInDim_projActive_iff u.2 v.2 k).mp h₁,
        (S.adjInDim_projActive_iff u'.2 v'.2 k).mp h₂⟩

/-- **Lemma 4** (`\label{lemma:subgrids_inherit_be_induced}`, Section 3, lines 233–235):
The grid orientation induced by a block signotope $B$ of rank $r + 1$ on any subgrid
$S \le B.\mathrm{toSubgrid}$ of grid dimension $r' = \dim S$ is isomorphic to the orientation
induced by a block signotope $B'$ of rank $r' + 1$. -/
theorem BlockSignotope.exists_blockSignotope_isGridIso {r : ℕ} (B : BlockSignotope r)
    (S : Subgrid r) (hS : S ≤ B.toSubgrid) :
    ∃ B' : BlockSignotope S.gridDim,
      IsGridIso B.inducedOrientation S B'.inducedOrientation B'.toSubgrid :=
  ⟨B.contractToGridDim S hS, ⟨B.gridIsoContractToGridDim S hS⟩⟩

end Papers.arxiv_2604_04097
