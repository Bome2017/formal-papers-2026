module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald Woukeng, "Graph Multivector
   Persistence: A Unified Framework for Dynamic Systems", arXiv:2603.00677,
   https://arxiv.org/abs/2603.00677v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00677.PosetTopology
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Order.Partition.Coarsening

/-!
# Combinatorial Multivector Fields, $M$-Graphs, and Morse Partitions

This module formalizes combinatorial multivector fields on finite posets, their $M$-graphs and
Conley--Morse digraphs, the resulting Morse partitions via strongly connected components, and
coarsening monotonicity:

1. Combinatorial multivector fields `Papers.arxiv_2603_00677.MultivectorField` as finite
   partitions of `Finset.univ` into nonempty locally closed blocks in `Topology.upperSet X`,
   equipped with the coarsening partial order and bounded order (`⊥` and `⊤`).
2. Pointwise multivectors `Papers.arxiv_2603_00677.multivectorOf`, bundled multivector vertices
   `Papers.arxiv_2603_00677.multivectorSubtype`, dynamical images
   `Papers.arxiv_2603_00677.multivectorImage` and
   `Papers.arxiv_2603_00677.multivectorSetImage`.
3. The $M$-graph `Papers.arxiv_2603_00677.mGraph` and Conley--Morse digraph
   `Papers.arxiv_2603_00677.conleyMorseGraph`, together with their reachability and SCC
   equivalence.
4. The combinatorial Morse partition `Papers.arxiv_2603_00677.morsePartition`, the canonical
   bijection `Papers.arxiv_2603_00677.sccEquivMorseSets` between SCCs and Morse sets, local
   closedness of Morse sets, and coarsening monotonicity
   `Papers.arxiv_2603_00677.morsePartition_mono`.

## Main declarations

- `Papers.arxiv_2603_00677.MultivectorField`,
  `Papers.arxiv_2603_00677.instPartialOrderMultivectorField`,
  `Papers.arxiv_2603_00677.MultivectorField.le_iff_forall_parts`,
  `Papers.arxiv_2603_00677.instBoundedOrderMultivectorField`,
  `Papers.arxiv_2603_00677.MultivectorField.ordConnected_of_mem_parts`: combinatorial
  multivector fields, coarsening order, trivial bounds, and order-convexity of blocks.
- `Papers.arxiv_2603_00677.multivectorOf`,
  `Papers.arxiv_2603_00677.multivectorSubtype`,
  `Papers.arxiv_2603_00677.multivectorImage`,
  `Papers.arxiv_2603_00677.multivectorImage_eq_posetClosure`,
  `Papers.arxiv_2603_00677.multivectorSetImage`,
  `Papers.arxiv_2603_00677.mem_multivectorSetImage_iff`: multivector blocks and dynamical
  images.
- `Papers.arxiv_2603_00677.mGraph`, `Papers.arxiv_2603_00677.mGraph_adj_iff`,
  `Papers.arxiv_2603_00677.mGraph_adj_self`,
  `Papers.arxiv_2603_00677.mGraph_adj_of_le`,
  `Papers.arxiv_2603_00677.mGraph_adj_part_of_le`,
  `Papers.arxiv_2603_00677.conleyMorseGraph`,
  `Papers.arxiv_2603_00677.conleyMorseGraph_adj_iff`,
  `Papers.arxiv_2603_00677.conleyMorseGraph_eq_loopless_mGraph`,
  `Papers.arxiv_2603_00677.reflTransGen_conleyMorseGraph_eq`,
  `Papers.arxiv_2603_00677.toSCC_conleyMorseGraph_eq_iff`: $M$-graph, Conley--Morse digraph, and
  coarsening edge transfer.
- `Papers.arxiv_2603_00677.morsePartition`,
  `Papers.arxiv_2603_00677.morsePartition_def`,
  `Papers.arxiv_2603_00677.mem_part_morsePartition_iff`,
  `Papers.arxiv_2603_00677.le_morsePartition`,
  `Papers.arxiv_2603_00677.sccEquivMorseSets`,
  `Papers.arxiv_2603_00677.mem_parts_morsePartition_iff`,
  `Papers.arxiv_2603_00677.toSCC_eq_symm_sccEquivMorseSets`,
  `Papers.arxiv_2603_00677.ordConnected_of_mem_morsePartition`,
  `Papers.arxiv_2603_00677.isLocallyClosed_of_mem_morsePartition`: Morse partition, SCC
  bijection, and order-convexity / local closedness of Morse sets.
- `Papers.arxiv_2603_00677.morsePartition_mono`,
  `Papers.arxiv_2603_00677.eq_biUnion_morsePartition_of_le`,
  `Papers.arxiv_2603_00677.card_parts_morsePartition_anti`: coarsening monotonicity of Morse
  decompositions.

## Source correspondence

- Source file: `main.tex` (`arXiv:2603.00677v1`).
- Definition (Combinatorial multivector field, lines 440--447) and image map
  $\Pi_{\mathcal{V}}$ / $M$-graph $G_{\mathcal{V}}$ (lines 449--458, 537--548):
  `Papers.arxiv_2603_00677.MultivectorField`, `Papers.arxiv_2603_00677.multivectorOf`,
  `Papers.arxiv_2603_00677.multivectorImage`, `Papers.arxiv_2603_00677.mGraph`,
  `Papers.arxiv_2603_00677.conleyMorseGraph`, `Papers.arxiv_2603_00677.morsePartition`,
  `Papers.arxiv_2603_00677.sccEquivMorseSets`.
- Coarsening relation $\mathcal{V}_1 \subseteq \mathcal{V}_2$ (lines 518--521) and
  `\label{prop:existence}` (lines 707--725):
  `Papers.arxiv_2603_00677.instPartialOrderMultivectorField`,
  `Papers.arxiv_2603_00677.MultivectorField.le_iff_forall_parts`,
  `Papers.arxiv_2603_00677.instBoundedOrderMultivectorField`.
- `\label{prop:morse-coarsening}` (Containment of Morse sets under coarsening, lines 768--797):
  `Papers.arxiv_2603_00677.mGraph_adj_of_le`,
  `Papers.arxiv_2603_00677.mGraph_adj_part_of_le`,
  `Papers.arxiv_2603_00677.morsePartition_mono`,
  `Papers.arxiv_2603_00677.eq_biUnion_morsePartition_of_le`,
  `Papers.arxiv_2603_00677.card_parts_morsePartition_anti`.
-/

public section

namespace Papers.arxiv_2603_00677

open Relation Set
open scoped Finset

section MultivectorFieldsAndMGraph

/-- A combinatorial multivector field on a finite poset `X`: a partition of `Finset.univ` into
nonempty subsets that are locally closed in `Topology.upperSet X`. -/
@[ext]
structure MultivectorField (X : Type*) [PartialOrder X] [Fintype X] [DecidableEq X] extends
    Finpartition (Finset.univ : Finset X) where
  /-- Every multivector in the partition is locally closed in `Topology.upperSet X`. -/
  isLocallyClosed_parts : ∀ V ∈ parts, @IsLocallyClosed X (Topology.upperSet X) (V : Set X)

variable {X : Type*} [PartialOrder X] [Fintype X] [DecidableEq X]

/-- Refinement/coarsening partial order on `MultivectorField X`. -/
@[instance_reducible]
instance instPartialOrderMultivectorField : PartialOrder (MultivectorField X) :=
  PartialOrder.lift MultivectorField.toFinpartition fun _ _ h ↦
    MultivectorField.ext (congrArg Finpartition.parts h)

/-- Definitional characterization of `≤` on `MultivectorField X` via `Finpartition`. -/
theorem MultivectorField.le_def {𝒱₁ 𝒱₂ : MultivectorField X} :
    𝒱₁ ≤ 𝒱₂ ↔ 𝒱₁.toFinpartition ≤ 𝒱₂.toFinpartition := .rfl

/-- Coercion of `MultivectorField` inequality to `Finpartition`. -/
@[simp, grind =] theorem MultivectorField.toFinpartition_le_toFinpartition_iff
    {𝒱₁ 𝒱₂ : MultivectorField X} :
    𝒱₁.toFinpartition ≤ 𝒱₂.toFinpartition ↔ 𝒱₁ ≤ 𝒱₂ := .rfl

/-- $\mathcal{V}_1 \le \mathcal{V}_2$ iff every multivector of $\mathcal{V}_1$ lies in a
multivector of $\mathcal{V}_2$. -/
theorem MultivectorField.le_iff_forall_parts {𝒱₁ 𝒱₂ : MultivectorField X} :
    𝒱₁ ≤ 𝒱₂ ↔ ∀ V ∈ 𝒱₁.parts, ∃ W ∈ 𝒱₂.parts, V ⊆ W := .rfl

/-- Discrete singleton (`⊥`) and whole-space (`⊤`) multivector fields on `X`. -/
instance instBoundedOrderMultivectorField : BoundedOrder (MultivectorField X) where
  bot := ⟨⊥, fun V hV ↦ by
    obtain ⟨x, -, rfl⟩ := Finpartition.mem_bot_iff.mp hV
    simpa using isLocallyClosed_upperSet_singleton x⟩
  bot_le _ := MultivectorField.le_def.mpr bot_le
  top := ⟨⊤, fun V hV ↦ by
    rw [Finset.mem_singleton.mp (Finpartition.parts_top_subset Finset.univ hV)]
    simpa using isLocallyClosed_upperSet_univ⟩
  le_top _ := MultivectorField.le_def.mpr le_top

/-- The underlying `Finpartition` of `⊥ : MultivectorField X` is `⊥`. -/
@[simp] theorem MultivectorField.toFinpartition_bot :
    (⊥ : MultivectorField X).toFinpartition = ⊥ := by rfl

/-- The underlying `Finpartition` of `⊤ : MultivectorField X` is `⊤`. -/
@[simp] theorem MultivectorField.toFinpartition_top :
    (⊤ : MultivectorField X).toFinpartition = ⊤ := by rfl

/-- Default multivector field `⊥` on `X`. -/
instance instInhabitedMultivectorField : Inhabited (MultivectorField X) := ⟨⊥⟩

/-- Every multivector of `𝒱` is order-convex (`OrdConnected`). -/
theorem MultivectorField.ordConnected_of_mem_parts (𝒱 : MultivectorField X) {V : Finset X}
    (hV : V ∈ 𝒱.parts) : OrdConnected (V : Set X) :=
  isLocallyClosed_upperSet_iff_ordConnected.mp (𝒱.isLocallyClosed_parts V hV)

/-- The multivector $[x]_{\mathcal{V}}$ containing $x \in X$. -/
def multivectorOf (𝒱 : MultivectorField X) (x : X) : Finset X := 𝒱.part x

/-- Definitional unfolding of `multivectorOf`. -/
theorem multivectorOf_def (𝒱 : MultivectorField X) (x : X) :
    multivectorOf 𝒱 x = 𝒱.part x := by rfl

/-- Every element $x \in X$ belongs to its own multivector $[x]_{\mathcal{V}}$. -/
@[simp, grind .] theorem mem_multivectorOf_self (𝒱 : MultivectorField X) (x : X) :
    x ∈ multivectorOf 𝒱 x := 𝒱.mem_part (Finset.mem_univ x)

/-- Every multivector $[x]_{\mathcal{V}}$ belongs to `𝒱.parts`. -/
@[simp, grind .] theorem multivectorOf_mem_parts (𝒱 : MultivectorField X) (x : X) :
    multivectorOf 𝒱 x ∈ 𝒱.parts := 𝒱.part_mem.mpr (Finset.mem_univ x)

/-- Any block $V \in \mathcal{V}$ containing $x$ coincides with $[x]_{\mathcal{V}}$. -/
theorem multivectorOf_eq_of_mem (𝒱 : MultivectorField X) {V : Finset X} (hV : V ∈ 𝒱.parts)
    {x : X} (hx : x ∈ V) : multivectorOf 𝒱 x = V := 𝒱.part_eq_of_mem hV hx

/-- Two points lie in the same multivector iff one belongs to the other's multivector. -/
theorem multivectorOf_eq_iff (𝒱 : MultivectorField X) {x y : X} :
    multivectorOf 𝒱 x = multivectorOf 𝒱 y ↔ y ∈ multivectorOf 𝒱 x :=
  ⟨fun h ↦ h ▸ mem_multivectorOf_self 𝒱 y,
    fun h ↦ (multivectorOf_eq_of_mem 𝒱 (multivectorOf_mem_parts 𝒱 x) h).symm⟩

/-- Bundled multivector vertex `[x]_𝒱` in `{V : Finset X // V ∈ 𝒱.parts}`. -/
def multivectorSubtype (𝒱 : MultivectorField X) (x : X) :
    {V : Finset X // V ∈ 𝒱.parts} :=
  ⟨multivectorOf 𝒱 x, multivectorOf_mem_parts 𝒱 x⟩

/-- Definitional unfolding of `multivectorSubtype`. -/
theorem multivectorSubtype_def (𝒱 : MultivectorField X) (x : X) :
    multivectorSubtype 𝒱 x = ⟨multivectorOf 𝒱 x, multivectorOf_mem_parts 𝒱 x⟩ := by rfl

/-- Coercion of `multivectorSubtype 𝒱 x` to `Finset X` equals `multivectorOf 𝒱 x`. -/
@[simp] theorem coe_multivectorSubtype (𝒱 : MultivectorField X) (x : X) :
    (multivectorSubtype 𝒱 x).1 = multivectorOf 𝒱 x := by rfl

/-- Any bundled multivector vertex `V` containing `x` equals `multivectorSubtype 𝒱 x`. -/
theorem multivectorSubtype_eq_of_mem (𝒱 : MultivectorField X)
    {V : {V : Finset X // V ∈ 𝒱.parts}} {x : X} (hx : x ∈ V.1) :
    multivectorSubtype 𝒱 x = V :=
  Subtype.ext (multivectorOf_eq_of_mem 𝒱 V.2 hx)

/-- Bundled multivectors of `x` and `y` agree iff `y ∈ multivectorOf 𝒱 x`. -/
theorem multivectorSubtype_eq_iff (𝒱 : MultivectorField X) {x y : X} :
    multivectorSubtype 𝒱 x = multivectorSubtype 𝒱 y ↔ y ∈ multivectorOf 𝒱 x :=
  Subtype.ext_iff.trans (multivectorOf_eq_iff 𝒱)

/-- Coarsening $\mathcal{V}_1 \le \mathcal{V}_2$ enlarges each multivector $[x]_{\mathcal{V}}$. -/
theorem multivectorOf_mono {𝒱₁ 𝒱₂ : MultivectorField X} (h : 𝒱₁ ≤ 𝒱₂) (x : X) :
    multivectorOf 𝒱₁ x ⊆ multivectorOf 𝒱₂ x := by
  obtain ⟨W, hW, hsub⟩ :=
    MultivectorField.le_iff_forall_parts.mp h _ (multivectorOf_mem_parts 𝒱₁ x)
  rwa [multivectorOf_eq_of_mem 𝒱₂ hW (hsub (mem_multivectorOf_self 𝒱₁ x))]

/-- Dynamical image $\Pi_{\mathcal{V}}(x) = [x]_{\mathcal{V}} \cup
\mathrm{cl}([x]_{\mathcal{V}})$. -/
def multivectorImage (𝒱 : MultivectorField X) (x : X) : Set X :=
  (multivectorOf 𝒱 x : Set X) ∪ posetClosure (multivectorOf 𝒱 x : Set X)

/-- Definitional unfolding of `multivectorImage`. -/
theorem multivectorImage_def (𝒱 : MultivectorField X) (x : X) :
    multivectorImage 𝒱 x =
      (multivectorOf 𝒱 x : Set X) ∪ posetClosure (multivectorOf 𝒱 x : Set X) := by rfl

/-- Identification $\Pi_{\mathcal{V}}(x) = \mathrm{cl}([x]_{\mathcal{V}})$. -/
@[simp, grind =] theorem multivectorImage_eq_posetClosure (𝒱 : MultivectorField X) (x : X) :
    multivectorImage 𝒱 x = posetClosure (multivectorOf 𝒱 x : Set X) :=
  union_eq_self_of_subset_left (subset_posetClosure _)

/-- Every multivector $[x]_{\mathcal{V}}$ is contained in $\Pi_{\mathcal{V}}(x)$. -/
theorem subset_multivectorImage (𝒱 : MultivectorField X) (x : X) :
    (multivectorOf 𝒱 x : Set X) ⊆ multivectorImage 𝒱 x := by
  rw [multivectorImage_def]
  exact subset_union_left

/-- Every point $x \in X$ belongs to $\Pi_{\mathcal{V}}(x)$. -/
theorem mem_multivectorImage_self (𝒱 : MultivectorField X) (x : X) :
    x ∈ multivectorImage 𝒱 x :=
  subset_multivectorImage 𝒱 x (mem_multivectorOf_self 𝒱 x)

/-- Coarsening $\mathcal{V}_1 \le \mathcal{V}_2$ enlarges $\Pi_{\mathcal{V}}(x)$. -/
theorem multivectorImage_mono {𝒱₁ 𝒱₂ : MultivectorField X} (h : 𝒱₁ ≤ 𝒱₂) (x : X) :
    multivectorImage 𝒱₁ x ⊆ multivectorImage 𝒱₂ x := by
  simpa using posetClosure_mono (Finset.coe_subset.mpr (multivectorOf_mono h x))

/-- Setwise image $\Pi_{\mathcal{V}}(A) = \bigcup_{x \in A} \Pi_{\mathcal{V}}(x)$. -/
def multivectorSetImage (𝒱 : MultivectorField X) (A : Set X) : Set X :=
  ⋃ x ∈ A, multivectorImage 𝒱 x

/-- Definitional unfolding of `multivectorSetImage`. -/
theorem multivectorSetImage_def (𝒱 : MultivectorField X) (A : Set X) :
    multivectorSetImage 𝒱 A = ⋃ x ∈ A, multivectorImage 𝒱 x := by rfl

/-- Membership characterization of `multivectorSetImage`. -/
@[simp, grind =] theorem mem_multivectorSetImage_iff {𝒱 : MultivectorField X} {A : Set X}
    {y : X} :
    y ∈ multivectorSetImage 𝒱 A ↔ ∃ x ∈ A, y ∈ posetClosure (multivectorOf 𝒱 x : Set X) := by
  simp [multivectorSetImage_def]

/-- Setwise image of a single multivector $V \in \mathcal{V}$ equals $\mathrm{cl}(V)$. -/
@[simp] theorem multivectorSetImage_part (𝒱 : MultivectorField X) {V : Finset X}
    (hV : V ∈ 𝒱.parts) : multivectorSetImage 𝒱 (V : Set X) = posetClosure (V : Set X) := by
  obtain ⟨x₀, hx₀⟩ := 𝒱.nonempty_of_mem_parts hV
  ext y
  simp only [mem_multivectorSetImage_iff, Finset.mem_coe]
  exact ⟨fun ⟨x, hx, hy⟩ ↦ by rwa [multivectorOf_eq_of_mem 𝒱 hV hx] at hy,
    fun hy ↦ ⟨x₀, hx₀, by rwa [multivectorOf_eq_of_mem 𝒱 hV hx₀]⟩⟩

/-- The $M$-graph $G_{\mathcal{V}}$ with edge $V \to W$ iff
$W \cap (V \cup \mathrm{cl}(V)) \neq \emptyset$. -/
def mGraph (𝒱 : MultivectorField X) : Digraph {V : Finset X // V ∈ 𝒱.parts} where
  Adj V W := ((W.1 : Set X) ∩ ((V.1 : Set X) ∪ posetClosure (V.1 : Set X))).Nonempty

/-- Definitional unfolding of `mGraph`. -/
theorem mGraph_def (𝒱 : MultivectorField X) :
    mGraph 𝒱 = ⟨fun V W ↦
      ((W.1 : Set X) ∩ ((V.1 : Set X) ∪ posetClosure (V.1 : Set X))).Nonempty⟩ := by rfl

/-- Adjacency characterization in the $M$-graph `mGraph 𝒱`. -/
@[simp, grind =] theorem mGraph_adj_iff {𝒱 : MultivectorField X}
    {V W : {V : Finset X // V ∈ 𝒱.parts}} :
    (mGraph 𝒱).Adj V W ↔ ((W.1 : Set X) ∩ posetClosure (V.1 : Set X)).Nonempty := by
  change ((W.1 : Set X) ∩ ((V.1 : Set X) ∪ posetClosure (V.1 : Set X))).Nonempty ↔ _
  rw [union_eq_self_of_subset_left (subset_posetClosure _)]

/-- Every multivector vertex has a self-loop in `mGraph 𝒱`. -/
theorem mGraph_adj_self (𝒱 : MultivectorField X) (V : {V : Finset X // V ∈ 𝒱.parts}) :
    (mGraph 𝒱).Adj V V :=
  let ⟨x, hx⟩ := 𝒱.nonempty_of_mem_parts V.2
  mGraph_adj_iff.mpr ⟨x, hx, subset_posetClosure _ hx⟩

/-- Blockwise containment $V_1 \subseteq V_2$ and $W_1 \subseteq W_2$ (in particular under a
coarsening $\mathcal{V}_1 \le \mathcal{V}_2$) transfers $M$-graph adjacency from `mGraph 𝒱₁` to
`mGraph 𝒱₂`. -/
theorem mGraph_adj_of_le {𝒱₁ 𝒱₂ : MultivectorField X}
    {V₁ W₁ : {V : Finset X // V ∈ 𝒱₁.parts}} {V₂ W₂ : {V : Finset X // V ∈ 𝒱₂.parts}}
    (hV : V₁.1 ⊆ V₂.1) (hW : W₁.1 ⊆ W₂.1) (hadj : (mGraph 𝒱₁).Adj V₁ W₁) :
    (mGraph 𝒱₂).Adj V₂ W₂ := by
  obtain ⟨z, hzW, hzcl⟩ := mGraph_adj_iff.mp hadj
  exact mGraph_adj_iff.mpr ⟨z, hW hzW, posetClosure_mono (Finset.coe_subset.mpr hV) hzcl⟩

/-- Coarsening $\mathcal{V}_1 \le \mathcal{V}_2$ preserves $M$-graph adjacency between point
representatives $[x]_{\mathcal{V}}$ and $[y]_{\mathcal{V}}$. -/
theorem mGraph_adj_part_of_le {𝒱₁ 𝒱₂ : MultivectorField X} (h : 𝒱₁ ≤ 𝒱₂) {x y : X}
    (hadj : (mGraph 𝒱₁).Adj (multivectorSubtype 𝒱₁ x) (multivectorSubtype 𝒱₁ y)) :
    (mGraph 𝒱₂).Adj (multivectorSubtype 𝒱₂ x) (multivectorSubtype 𝒱₂ y) :=
  mGraph_adj_of_le (by simpa using multivectorOf_mono h x)
    (by simpa using multivectorOf_mono h y) hadj

/-- Conley--Morse digraph of $\mathcal{V}$, with edge $V \to W$ iff
$\mathrm{mo}(V) \cap W \neq \emptyset$. -/
def conleyMorseGraph (𝒱 : MultivectorField X) :
    Digraph {V : Finset X // V ∈ 𝒱.parts} where
  Adj V W := (posetMouth (V.1 : Set X) ∩ (W.1 : Set X)).Nonempty

/-- Definitional unfolding of `conleyMorseGraph`. -/
theorem conleyMorseGraph_def (𝒱 : MultivectorField X) :
    conleyMorseGraph 𝒱 =
      ⟨fun V W ↦ (posetMouth (V.1 : Set X) ∩ (W.1 : Set X)).Nonempty⟩ := by rfl

/-- Adjacency characterization in `conleyMorseGraph 𝒱`. -/
@[simp, grind =] theorem conleyMorseGraph_adj_iff {𝒱 : MultivectorField X}
    {V W : {V : Finset X // V ∈ 𝒱.parts}} :
    (conleyMorseGraph 𝒱).Adj V W ↔
      (posetMouth (V.1 : Set X) ∩ (W.1 : Set X)).Nonempty := by rfl

/-- `conleyMorseGraph 𝒱` equals the loopless truncation `(mGraph 𝒱).loopless`. -/
theorem conleyMorseGraph_eq_loopless_mGraph (𝒱 : MultivectorField X) :
    conleyMorseGraph 𝒱 = (mGraph 𝒱).loopless := by
  ext V W
  simp only [conleyMorseGraph_adj_iff, Digraph.loopless_adj, mGraph_adj_iff]
  refine ⟨fun ⟨x, hxmo, hxW⟩ ↦ ?_, fun ⟨⟨x, hxW, hxcl⟩, hne⟩ ↦ ?_⟩
  · obtain ⟨hxcl, hxV⟩ := mem_posetMouth_iff.mp hxmo
    exact ⟨⟨x, hxW, hxcl⟩, fun hVW ↦ hxV (hVW ▸ hxW)⟩
  · exact ⟨x, mem_posetMouth_iff.mpr ⟨hxcl,
      Finset.disjoint_right.mp (𝒱.disjoint V.2 W.2 (Subtype.coe_ne_coe.mpr hne)) hxW⟩, hxW⟩

/-- Reachability in `conleyMorseGraph 𝒱` coincides with reachability in `mGraph 𝒱`. -/
@[simp] theorem reflTransGen_conleyMorseGraph_eq (𝒱 : MultivectorField X) :
    ReflTransGen (conleyMorseGraph 𝒱).Adj = ReflTransGen (mGraph 𝒱).Adj := by
  ext V W
  rw [conleyMorseGraph_eq_loopless_mGraph]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | refl => exact .refl
    | tail _ hadj ih => exact ih.tail hadj.1
  · induction h with
    | refl => exact .refl
    | @tail A B _ hAB ih =>
      exact (eq_or_ne A B).elim (fun h ↦ h ▸ ih) (fun hne ↦ ih.tail ⟨hAB, hne⟩)

/-- Strongly connected equivalence in `conleyMorseGraph 𝒱` coincides with that in `mGraph 𝒱`. -/
theorem toSCC_conleyMorseGraph_eq_iff (𝒱 : MultivectorField X)
    {V W : {V : Finset X // V ∈ 𝒱.parts}} :
    (conleyMorseGraph 𝒱).toSCC V = (conleyMorseGraph 𝒱).toSCC W ↔
      (mGraph 𝒱).toSCC V = (mGraph 𝒱).toSCC W := by
  rw [Digraph.toSCC_eq_iff, Digraph.toSCC_eq_iff, reflTransGen_conleyMorseGraph_eq]

/-- Combinatorial Morse partition of $X$ as the kernel partition of
$x \mapsto \mathrm{toSCC}([x]_{\mathcal{V}})$. -/
noncomputable def morsePartition (𝒱 : MultivectorField X) :
    Finpartition (Finset.univ : Finset X) :=
  @Finpartition.ker X (mGraph 𝒱).SCC _ _ (Classical.decEq _)
    fun x ↦ (mGraph 𝒱).toSCC (multivectorSubtype 𝒱 x)

/-- Definitional unfolding of `morsePartition`. -/
theorem morsePartition_def (𝒱 : MultivectorField X) :
    morsePartition 𝒱 = @Finpartition.ker X (mGraph 𝒱).SCC _ _ (Classical.decEq _)
      fun x ↦ (mGraph 𝒱).toSCC (multivectorSubtype 𝒱 x) := by rfl

/-- Membership in the block of `morsePartition 𝒱` containing `x`. -/
@[simp, grind =] theorem mem_part_morsePartition_iff {𝒱 : MultivectorField X} {x y : X} :
    y ∈ (morsePartition 𝒱).part x ↔
      (mGraph 𝒱).toSCC (multivectorSubtype 𝒱 x) =
        (mGraph 𝒱).toSCC (multivectorSubtype 𝒱 y) := by
  rw [morsePartition_def]
  exact @Finpartition.mem_part_ker_iff X (mGraph 𝒱).SCC _ _ (Classical.decEq _) _ x y

/-- Every multivector field refines its combinatorial Morse partition. -/
theorem le_morsePartition (𝒱 : MultivectorField X) :
    𝒱.toFinpartition ≤ morsePartition 𝒱 := by
  let _ : DecidableEq (mGraph 𝒱).SCC := Classical.decEq _
  rw [morsePartition_def, Finpartition.le_ker_iff]
  intro V hV x hx y hy
  exact congrArg (mGraph 𝒱).toSCC
    (Subtype.ext
      ((multivectorOf_eq_of_mem 𝒱 hV hx).trans (multivectorOf_eq_of_mem 𝒱 hV hy).symm))

/-- Canonical bijection between `(mGraph 𝒱).SCC` and `(morsePartition 𝒱).parts`. -/
noncomputable def sccEquivMorseSets (𝒱 : MultivectorField X) :
    (mGraph 𝒱).SCC ≃ {M : Finset X // M ∈ (morsePartition 𝒱).parts} := by
  let _ : DecidableEq (mGraph 𝒱).SCC := Classical.decEq _
  let s : X → (mGraph 𝒱).SCC := fun x ↦ (mGraph 𝒱).toSCC (multivectorSubtype 𝒱 x)
  have hmem : ∀ C : (mGraph 𝒱).SCC,
      (Finset.univ.filter fun y ↦ s y = C) ∈ (morsePartition 𝒱).parts := fun C ↦ by
    obtain ⟨V, rfl⟩ := (mGraph 𝒱).toSCC_surjective C
    obtain ⟨x, hx⟩ := 𝒱.nonempty_of_mem_parts V.2
    have hxV : multivectorSubtype 𝒱 x = V := Subtype.ext (multivectorOf_eq_of_mem 𝒱 V.2 hx)
    rw [morsePartition_def, Finpartition.mem_parts_ker_iff]
    exact ⟨x, by ext y; simp [s, hxV, eq_comm]⟩
  exact
    { toFun := fun C ↦ ⟨Finset.univ.filter fun y ↦ s y = C, hmem C⟩
      invFun := fun M ↦ s ((morsePartition 𝒱).partRep M.2)
      left_inv := fun C ↦ (Finset.mem_filter.mp ((morsePartition 𝒱).partRep_mem (hmem C))).2
      right_inv := fun M ↦ Subtype.ext <| by
        ext y
        have hker : y ∈ M.1 ↔ s ((morsePartition 𝒱).partRep M.2) = s y :=
          Finpartition.mem_of_mem_parts_ker_iff M.2 ((morsePartition 𝒱).partRep_mem M.2)
        simp [hker, eq_comm] }

/-- Membership characterization for the Morse set associated to `C : (mGraph 𝒱).SCC`. -/
@[simp, grind =] theorem mem_sccEquivMorseSets_iff {𝒱 : MultivectorField X}
    {C : (mGraph 𝒱).SCC} {x : X} :
    x ∈ (sccEquivMorseSets 𝒱 C).1 ↔ (mGraph 𝒱).toSCC (multivectorSubtype 𝒱 x) = C := by
  let _ : DecidableEq (mGraph 𝒱).SCC := Classical.decEq _
  simp [sccEquivMorseSets]

/-- Inverse evaluation of `sccEquivMorseSets 𝒱` at a Morse set `M`. -/
@[simp] theorem sccEquivMorseSets_symm_apply (𝒱 : MultivectorField X)
    (M : {M : Finset X // M ∈ (morsePartition 𝒱).parts}) :
    (sccEquivMorseSets 𝒱).symm M =
      (mGraph 𝒱).toSCC (multivectorSubtype 𝒱 ((morsePartition 𝒱).partRep M.2)) := by rfl

/-- A finset `M` is a part of `morsePartition 𝒱` iff it equals `(sccEquivMorseSets 𝒱 C).1`
for some SCC `C` of `mGraph 𝒱`. -/
theorem mem_parts_morsePartition_iff {𝒱 : MultivectorField X} {M : Finset X} :
    M ∈ (morsePartition 𝒱).parts ↔ ∃ C : (mGraph 𝒱).SCC, M = (sccEquivMorseSets 𝒱 C).1 :=
  ⟨fun hM ↦ ⟨(sccEquivMorseSets 𝒱).symm ⟨M, hM⟩,
      congrArg Subtype.val ((sccEquivMorseSets 𝒱).apply_symm_apply ⟨M, hM⟩).symm⟩,
    fun ⟨C, hC⟩ ↦ hC ▸ (sccEquivMorseSets 𝒱 C).2⟩

/-- Every point `x` in a Morse set `M ∈ (morsePartition 𝒱).parts` maps via `toSCC` to
`(sccEquivMorseSets 𝒱).symm ⟨M, hM⟩`. -/
theorem toSCC_eq_symm_sccEquivMorseSets {𝒱 : MultivectorField X} {M : Finset X}
    (hM : M ∈ (morsePartition 𝒱).parts) {x : X} (hx : x ∈ M) :
    (mGraph 𝒱).toSCC (multivectorSubtype 𝒱 x) = (sccEquivMorseSets 𝒱).symm ⟨M, hM⟩ := by
  rw [← mem_sccEquivMorseSets_iff, Equiv.apply_symm_apply]
  exact hx

/-- Canonical `Fintype` instance on `(mGraph 𝒱).SCC`. -/
noncomputable instance instFintypeMGraphSCC (𝒱 : MultivectorField X) :
    Fintype (mGraph 𝒱).SCC :=
  Fintype.ofEquiv _ (sccEquivMorseSets 𝒱).symm

/-- Every Morse set `M ∈ (morsePartition 𝒱).parts` is order-convex (`OrdConnected`). -/
theorem ordConnected_of_mem_morsePartition (𝒱 : MultivectorField X) {M : Finset X}
    (hM : M ∈ (morsePartition 𝒱).parts) : OrdConnected (M : Set X) := by
  obtain ⟨C, hC⟩ := (sccEquivMorseSets 𝒱).surjective ⟨M, hM⟩
  rw [show M = (sccEquivMorseSets 𝒱 C).1 from congrArg Subtype.val hC.symm]
  refine ⟨fun x hx z hz y ⟨hxy, hyz⟩ ↦ ?_⟩
  rw [Finset.mem_coe, mem_sccEquivMorseSets_iff] at hx hz ⊢
  exact Digraph.SCC.mem_carrier_of_reflTransGen_between hz hx
    (.single <| mGraph_adj_iff.mpr ⟨y, mem_multivectorOf_self 𝒱 y,
      mem_posetClosure_iff.mpr ⟨z, mem_multivectorOf_self 𝒱 z, hyz⟩⟩)
    (.single <| mGraph_adj_iff.mpr ⟨x, mem_multivectorOf_self 𝒱 x,
      mem_posetClosure_iff.mpr ⟨y, mem_multivectorOf_self 𝒱 y, hxy⟩⟩)

/-- Every combinatorial Morse set `M ∈ (morsePartition 𝒱).parts` is locally closed in
`Topology.upperSet X`. -/
theorem isLocallyClosed_of_mem_morsePartition (𝒱 : MultivectorField X) {M : Finset X}
    (hM : M ∈ (morsePartition 𝒱).parts) :
    @IsLocallyClosed X (Topology.upperSet X) (M : Set X) :=
  isLocallyClosed_upperSet_iff_ordConnected.mpr (ordConnected_of_mem_morsePartition 𝒱 hM)

private theorem reflTransGen_mGraph_mono {𝒱₁ 𝒱₂ : MultivectorField X} (h : 𝒱₁ ≤ 𝒱₂) {x y : X}
    (hpath : ReflTransGen (mGraph 𝒱₁).Adj
      (multivectorSubtype 𝒱₁ x) (multivectorSubtype 𝒱₁ y)) :
    ReflTransGen (mGraph 𝒱₂).Adj
      (multivectorSubtype 𝒱₂ x) (multivectorSubtype 𝒱₂ y) := by
  have haux {A B : {V : Finset X // V ∈ 𝒱₁.parts}} (hAB : ReflTransGen (mGraph 𝒱₁).Adj A B)
      (a : X) (ha : a ∈ A.1) (b : X) (hb : b ∈ B.1) :
      ReflTransGen (mGraph 𝒱₂).Adj
        (multivectorSubtype 𝒱₂ a) (multivectorSubtype 𝒱₂ b) := by
    induction hAB generalizing b with
    | refl =>
      obtain ⟨W, hW, hAW⟩ := MultivectorField.le_iff_forall_parts.mp h _ A.2
      rw [show multivectorSubtype 𝒱₂ a = multivectorSubtype 𝒱₂ b from Subtype.ext
        ((multivectorOf_eq_of_mem 𝒱₂ hW (hAW ha)).trans
          (multivectorOf_eq_of_mem 𝒱₂ hW (hAW hb)).symm)]
    | @tail D E _ hDE ih =>
      obtain ⟨z, hzE, hzcl⟩ := mGraph_adj_iff.mp hDE
      obtain ⟨w, hwD, hzw⟩ := mem_posetClosure_iff.mp hzcl
      obtain ⟨W, hW, hEW⟩ := MultivectorField.le_iff_forall_parts.mp h _ E.2
      refine (ih w hwD).tail ?_
      rw [← show multivectorSubtype 𝒱₂ z = multivectorSubtype 𝒱₂ b from Subtype.ext
        ((multivectorOf_eq_of_mem 𝒱₂ hW (hEW hzE)).trans
          (multivectorOf_eq_of_mem 𝒱₂ hW (hEW hb)).symm), mGraph_adj_iff]
      exact ⟨z, mem_multivectorOf_self 𝒱₂ z, mem_posetClosure_iff.mpr
        ⟨w, multivectorOf_mono h w (multivectorOf_eq_of_mem 𝒱₁ D.2 hwD ▸ hwD), hzw⟩⟩
  exact haux hpath x (mem_multivectorOf_self 𝒱₁ x) y (mem_multivectorOf_self 𝒱₁ y)

/-- **Coarsening monotonicity of Morse decompositions**: $\mathcal{V}_1 \le \mathcal{V}_2$
implies `morsePartition 𝒱₁ ≤ morsePartition 𝒱₂`. -/
@[gcongr] theorem morsePartition_mono {𝒱₁ 𝒱₂ : MultivectorField X} (h : 𝒱₁ ≤ 𝒱₂) :
    morsePartition 𝒱₁ ≤ morsePartition 𝒱₂ := by
  let _ : DecidableEq (mGraph 𝒱₁).SCC := Classical.decEq _
  let _ : DecidableEq (mGraph 𝒱₂).SCC := Classical.decEq _
  rw [morsePartition_def, morsePartition_def, Finpartition.le_ker_iff]
  intro M hM x hx y hy
  obtain ⟨hxy, hyx⟩ := Digraph.toSCC_eq_iff.mp (Finpartition.eq_of_mem_parts_ker hM hx hy)
  exact Digraph.toSCC_eq_iff.mpr
    ⟨reflTransGen_mGraph_mono h hxy, reflTransGen_mGraph_mono h hyx⟩

/-- Under coarsening $\mathcal{V}_1 \le \mathcal{V}_2$, each Morse set of $\mathcal{V}_2$ is the
union of the Morse sets of $\mathcal{V}_1$ contained in it. -/
theorem eq_biUnion_morsePartition_of_le {𝒱₁ 𝒱₂ : MultivectorField X} (h : 𝒱₁ ≤ 𝒱₂)
    {M₂ : Finset X} (hM₂ : M₂ ∈ (morsePartition 𝒱₂).parts) :
    ((morsePartition 𝒱₁).parts.filter (· ⊆ M₂)).biUnion id = M₂ :=
  Finpartition.le_iff_eq_biUnion.mp (morsePartition_mono h) M₂ hM₂

/-- Under coarsening $\mathcal{V}_1 \le \mathcal{V}_2$, the number of Morse sets cannot
increase. -/
theorem card_parts_morsePartition_anti {𝒱₁ 𝒱₂ : MultivectorField X} (h : 𝒱₁ ≤ 𝒱₂) :
    #(morsePartition 𝒱₂).parts ≤ #(morsePartition 𝒱₁).parts :=
  Finpartition.card_mono (morsePartition_mono h)

end MultivectorFieldsAndMGraph

end Papers.arxiv_2603_00677
