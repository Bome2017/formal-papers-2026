module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gyeongwon Jeong, Seonghun Park, Hongseok
   Yang, "An Introduction to Razborov's Flag Algebra as a Proof System for Extremal Graph
   Theory", arXiv:2601.12741 (v1), https://arxiv.org/abs/2601.12741. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FlagAlgebra.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Papers.arxiv_2601_12741.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Sequences

/-!
# The $\tau$-Labelled Variant of Flag Algebra

This module formalizes the $\tau$-labelled variant of Razborov's flag algebra for finite simple
graphs on subsets of $\mathbb{N}$: types $\tau$ on $[k]$, $\tau$-labelled graphs $\mathcal{G}^\tau$,
$\tau$-homomorphisms and $\tau$-isomorphisms, induced $\tau$-labelled subgraph densities
$p_\tau(H^\tau, G^\tau)$, $\tau$-labelled limiting graphs $\Phi^\tau$ (with closedness and
compactness in $[0, 1]^{\mathcal{G}^\tau}$), $\tau$-labelled density expressions
$\mathsf{Expr}^\tau$ and assertions $\mathsf{Assn}^\tau$, sum-of-squares validity, and
multiplication elimination.

## Main declarations

* `Papers.arxiv_2601_12741.GraphType`, `Papers.arxiv_2601_12741.LabelledGraph`,
  `Papers.arxiv_2601_12741.idLabelledGraph`, `Papers.arxiv_2601_12741.IsLabelledHom`,
  `Papers.arxiv_2601_12741.LabelledIso`: types $\tau$, $\tau$-labelled graphs $\mathcal{G}^\tau$,
  $(\tau, \mathrm{id}_{[k]})$, $\tau$-homomorphisms, and $\tau$-isomorphisms.
* `Papers.arxiv_2601_12741.labelledDensity`, `Papers.arxiv_2601_12741.LabelledGraph.induce`,
  `Papers.arxiv_2601_12741.labelledDensity_eq_subset_prob`: induced $\tau$-labelled subgraph
  density $p_\tau(H^\tau, G^\tau)$ bridged to `FlagAlgebra.subflagDensity` and its random-subset
  probability formula.
* `Papers.arxiv_2601_12741.LabelledLimitingGraph`,
  `Papers.arxiv_2601_12741.isLabelledLimitingGraph_iff_mem_iInter_closure`,
  `Papers.arxiv_2601_12741.isClosed_setOf_isLabelledLimitingGraph`,
  `Papers.arxiv_2601_12741.instCompactSpaceLabelledLimitingGraph`: $\Phi^\tau$ and its closedness
  and compactness in the product topology.
* `Papers.arxiv_2601_12741.LabelledExpr`, `Papers.arxiv_2601_12741.LabelledAssn`,
  `Papers.arxiv_2601_12741.continuous_eval_labelledExpr`: syntax, semantics, validity, and
  continuity of $\tau$-labelled expressions and assertions, plus labelled algebraic, Boolean,
  isomorphism, nonnegativity, partition-of-unity, and decomposition principles.
* `Papers.arxiv_2601_12741.valid_labelled_sum_of_squares`,
  `Papers.arxiv_2601_12741.valid_labelled_sum_of_squares_natIcc`: sum-of-squares validity.
* `Papers.arxiv_2601_12741.labelledDisjointPairDensity`,
  `Papers.arxiv_2601_12741.valid_labelled_one_eq_id`,
  `Papers.arxiv_2601_12741.valid_labelled_mul_elimination`: elimination of $1^\tau$ and
  multiplication in $\mathsf{Expr}^\tau$.

## Source correspondence

* `paper.tex`, lines 763–827 and line 870
  (, Corollary , and Lemma
  ) in `arXiv:2601.12741v1`, under standard Lean
  axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_12741

open Filter Topology

/-! ### 1. Types $\tau$ and $\tau$-labelled graphs $\mathcal{G}^\tau$ -/

/-- A type $\tau$ of size $k \in \mathbb{N}$, consisting of a simple graph on $[k]$. -/
@[ext]
structure GraphType : Type where
  /-- The size $k \in \mathbb{N}$ of the type $\tau$. -/
  size : ℕ
  /-- The simple undirected graph on $[k]$. -/
  graph : SimpleGraph ↥(natIcc size)

/-- Underlying unlabelled graph in $\mathcal{G}$ of a type $\tau$. -/
@[expose] def GraphType.toNatGraph (τ : GraphType) : NatGraph := ⟨natIcc τ.size, τ.graph⟩

@[simp] lemma GraphType.toNatGraph_verts (τ : GraphType) :
    τ.toNatGraph.verts = natIcc τ.size := by rfl
@[simp] lemma GraphType.toNatGraph_graph (τ : GraphType) : τ.toNatGraph.graph = τ.graph := by rfl
@[simp] lemma GraphType.toNatGraph_order (τ : GraphType) : τ.toNatGraph.order = τ.size := by
  simp [NatGraph.order_def]

/-- Canonical `SimpleGraph (Fin τ.size)` representation of a type $\tau$. -/
@[expose] def GraphType.finGraph (τ : GraphType) : SimpleGraph (Fin τ.size) :=
  τ.graph.comap (finEquivNatIcc τ.size)

@[simp] lemma GraphType.finGraph_adj (τ : GraphType) (i j : Fin τ.size) :
    τ.finGraph.Adj i j ↔ τ.graph.Adj (finEquivNatIcc τ.size i) (finEquivNatIcc τ.size j) := Iff.rfl

/-- A $\tau$-labelled graph $G^\tau = (G, \theta) \in \mathcal{G}^\tau$, consisting of an
unlabelled graph $G \in \mathcal{G}$ and an induced embedding $\theta : [k] \hookrightarrow V(G)$
of $\tau$ into $G$. -/
@[ext]
structure LabelledGraph (τ : GraphType) : Type where
  /-- The underlying unlabelled graph $|G^\tau| \in \mathcal{G}$. -/
  base : NatGraph
  /-- The injective labelling map $\theta : [k] \hookrightarrow V(G)$. -/
  theta : ↥(natIcc τ.size) ↪ ↥base.verts
  /-- Adjacency preservation making $\theta$ an induced embedding of $\tau$ into $G$. -/
  map_adj_iff : ∀ i j : ↥(natIcc τ.size), base.graph.Adj (theta i) (theta j) ↔ τ.graph.Adj i j

/-- Vertex set $V(G^\tau) = V(|G^\tau|)$ of a $\tau$-labelled graph. -/
def LabelledGraph.verts {τ : GraphType} (G : LabelledGraph τ) : Finset ℕ := G.base.verts
lemma LabelledGraph.verts_def {τ : GraphType} (G : LabelledGraph τ) : G.verts = G.base.verts := by
  rfl
@[simp] lemma LabelledGraph.verts_mk {τ : GraphType} (b : NatGraph)
    (θ : ↥(natIcc τ.size) ↪ ↥b.verts) (hθ) : (LabelledGraph.mk b θ hθ).verts = b.verts := by rfl

/-- Number of vertices $v(G^\tau) = v(|G^\tau|)$ of a $\tau$-labelled graph. -/
def LabelledGraph.order {τ : GraphType} (G : LabelledGraph τ) : ℕ := G.base.order
lemma LabelledGraph.order_def {τ : GraphType} (G : LabelledGraph τ) : G.order = G.base.order := by
  rfl
@[simp] lemma LabelledGraph.order_mk {τ : GraphType} (b : NatGraph)
    (θ : ↥(natIcc τ.size) ↪ ↥b.verts) (hθ) : (LabelledGraph.mk b θ hθ).order = b.order := by rfl

private lemma card_base_verts {τ : GraphType} (G : LabelledGraph τ) :
    Fintype.card ↥G.base.verts = G.order := by
  rw [Fintype.card_coe, ← NatGraph.order_def, ← LabelledGraph.order_def]

/-- Number of edges $e(G^\tau) = e(|G^\tau|)$ of a $\tau$-labelled graph. -/
noncomputable def LabelledGraph.edgeCount {τ : GraphType} (G : LabelledGraph τ) : ℕ :=
  G.base.edgeCount
lemma LabelledGraph.edgeCount_def {τ : GraphType} (G : LabelledGraph τ) :
    G.edgeCount = G.base.edgeCount := by rfl

/-- Every $\tau$-labelled graph has at least $k = \tau.\mathrm{size}$ vertices. -/
lemma LabelledGraph.le_order {τ : GraphType} (G : LabelledGraph τ) : τ.size ≤ G.order := by
  have h := Fintype.card_le_of_injective G.theta G.theta.injective
  rwa [Fintype.card_coe, card_natIcc, card_base_verts] at h

/-- The canonical $\tau$-labelled graph $(\tau, \mathrm{id}_{[k]})$ with underlying graph $\tau$. -/
@[expose] def idLabelledGraph (τ : GraphType) : LabelledGraph τ :=
  ⟨τ.toNatGraph, Function.Embedding.refl _, fun _ _ ↦ Iff.rfl⟩

@[simp] lemma idLabelledGraph_base (τ : GraphType) : (idLabelledGraph τ).base = τ.toNatGraph := rfl
@[simp] lemma idLabelledGraph_verts (τ : GraphType) :
    (idLabelledGraph τ).verts = natIcc τ.size := by rfl
@[simp] lemma idLabelledGraph_order (τ : GraphType) : (idLabelledGraph τ).order = τ.size := by
  simp [LabelledGraph.order_def]

/-- Canonical bridge viewing $G^\tau$ as a `FlagAlgebra.Flag` over `τ.finGraph`. -/
@[expose] def LabelledGraph.toFlag {τ : GraphType} (G : LabelledGraph τ) :
    FlagAlgebra.Flag τ.finGraph ↥G.base.verts :=
  ⟨G.base.graph, (finEquivNatIcc τ.size).toEmbedding.trans G.theta, fun _ _ ↦ G.map_adj_iff _ _⟩

/-- Equivalence between `LabelledGraph τ` and the subtype of valid embeddings over `NatGraph`. -/
def labelledGraphEquivSigmaSubtype (τ : GraphType) :
    LabelledGraph τ ≃
      { p : Σ b : NatGraph, ↥(natIcc τ.size) ↪ ↥b.verts //
        ∀ i j, p.1.graph.Adj (p.2 i) (p.2 j) ↔ τ.graph.Adj i j } :=
  ⟨fun G ↦ ⟨⟨G.base, G.theta⟩, G.map_adj_iff⟩, fun q ↦ ⟨q.1.1, q.1.2, q.2⟩,
    fun G ↦ by cases G; rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩

instance instCountableLabelledGraph (τ : GraphType) : Countable (LabelledGraph τ) := by
  have : ∀ b : NatGraph, Finite (↥(natIcc τ.size) ↪ ↥b.verts) := fun _ ↦ inferInstance
  exact Countable.of_equiv _ (labelledGraphEquivSigmaSubtype τ).symm

private def extendTypeWithIsolated (τ : GraphType) (n : ℕ) : LabelledGraph τ where
  base := ⟨natIcc (τ.size + n),
    { Adj := fun x y ↦ ∃ (hx : x.1 ∈ natIcc τ.size) (hy : y.1 ∈ natIcc τ.size),
        τ.graph.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩
      symm := ⟨fun _ _ ⟨hx, hy, hadj⟩ ↦ ⟨hy, hx, hadj.symm⟩⟩
      loopless := ⟨fun _ ⟨_, _, hadj⟩ ↦ τ.graph.ne_of_adj hadj rfl⟩ }⟩
  theta := ⟨fun i ↦ ⟨i.1, mem_natIcc.mpr ⟨(mem_natIcc.mp i.2).1,
      by have := (mem_natIcc.mp i.2).2; omega⟩⟩,
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥(natIcc (τ.size + n)) → ℕ) h)⟩
  map_adj_iff i j := ⟨fun ⟨_, _, hadj⟩ ↦ hadj, fun hadj ↦ ⟨i.2, j.2, hadj⟩⟩

private lemma extendTypeWithIsolated_order (τ : GraphType) (n : ℕ) :
    (extendTypeWithIsolated τ n).order = τ.size + n := by
  simp [extendTypeWithIsolated, LabelledGraph.order_def, NatGraph.order_def]

private theorem exists_injective_nat_labelledGraph (τ : GraphType) :
    ∃ f : ℕ → LabelledGraph τ, Function.Injective f :=
  ⟨extendTypeWithIsolated τ, fun m n h ↦ by
    have := congrArg LabelledGraph.order h
    rw [extendTypeWithIsolated_order, extendTypeWithIsolated_order] at this; omega⟩

instance instInfiniteLabelledGraph (τ : GraphType) : Infinite (LabelledGraph τ) := by
  obtain ⟨f, hf⟩ := exists_injective_nat_labelledGraph τ; exact Infinite.of_injective f hf

instance instMeasurableSpaceLabelledGraph (τ : GraphType) : MeasurableSpace (LabelledGraph τ) := ⊤
instance instDiscreteMeasurableSpaceLabelledGraph (τ : GraphType) :
    DiscreteMeasurableSpace (LabelledGraph τ) := ⟨fun _ ↦ trivial⟩

/-- A map $h : V(H^\tau) \to V(G^\tau)$ is a $\tau$-homomorphism if it preserves adjacency and
commutes with the labelling maps on $[k]$. -/
def IsLabelledHom {τ : GraphType} (H G : LabelledGraph τ)
    (h : ↥H.base.verts → ↥G.base.verts) : Prop :=
  (∀ u v, H.base.graph.Adj u v → G.base.graph.Adj (h u) (h v)) ∧
    ∀ i : ↥(natIcc τ.size), h (H.theta i) = G.theta i

lemma isLabelledHom_def {τ : GraphType} (H G : LabelledGraph τ)
    (h : ↥H.base.verts → ↥G.base.verts) :
    IsLabelledHom H G h ↔ (∀ u v, H.base.graph.Adj u v → G.base.graph.Adj (h u) (h v)) ∧
      ∀ i : ↥(natIcc τ.size), h (H.theta i) = G.theta i := by rfl

/-- A $\tau$-isomorphism between $\tau$-labelled graphs $H^\tau$ and $G^\tau$. -/
@[ext]
structure LabelledIso {τ : GraphType} (H G : LabelledGraph τ) : Type where
  /-- The underlying graph isomorphism between $|H^\tau|$ and $|G^\tau|$. -/
  toIso : H.base.graph ≃g G.base.graph
  /-- Compatibility with the distinguished $\tau$-labellings. -/
  map_theta : ∀ i : ↥(natIcc τ.size), toIso (H.theta i) = G.theta i

/-- Reflexive $\tau$-isomorphism. -/
def LabelledIso.refl {τ : GraphType} (G : LabelledGraph τ) : LabelledIso G G :=
  ⟨SimpleGraph.Iso.refl, fun _ ↦ rfl⟩
/-- Symmetric $\tau$-isomorphism. -/
def LabelledIso.symm {τ : GraphType} {H G : LabelledGraph τ} (e : LabelledIso H G) :
    LabelledIso G H :=
  ⟨e.toIso.symm, fun i ↦ by rw [← e.map_theta i]; exact e.toIso.symm_apply_apply _⟩
/-- Transitive composition of $\tau$-isomorphisms. -/
def LabelledIso.trans {τ : GraphType} {F H G : LabelledGraph τ}
    (e₁ : LabelledIso F H) (e₂ : LabelledIso H G) : LabelledIso F G :=
  ⟨e₁.toIso.trans e₂.toIso, fun i ↦ by
    change e₂.toIso (e₁.toIso (F.theta i)) = G.theta i; rw [e₁.map_theta i, e₂.map_theta i]⟩

/-- Bridge converting a `LabelledIso` to a `FlagAlgebra.Flag.Iso`. -/
def LabelledIso.toFlagIso {τ : GraphType} {H G : LabelledGraph τ} (e : LabelledIso H G) :
    FlagAlgebra.Flag.Iso H.toFlag G.toFlag :=
  ⟨e.toIso, fun i ↦ e.map_theta (finEquivNatIcc τ.size i)⟩

/-- Bridge converting a `FlagAlgebra.Flag.Iso` to a `LabelledIso`. -/
def LabelledIso.ofFlagIso {τ : GraphType} {H G : LabelledGraph τ}
    (e : FlagAlgebra.Flag.Iso H.toFlag G.toFlag) : LabelledIso H G :=
  ⟨e.toIso, fun i ↦ Subtype.ext <| by
    have h := congrArg (Subtype.val : ↥G.base.verts → ℕ)
      (e.map_embed ((finEquivNatIcc τ.size).symm i))
    change (e.toIso (H.theta (finEquivNatIcc τ.size ((finEquivNatIcc τ.size).symm i))) : ℕ) =
      (G.theta (finEquivNatIcc τ.size ((finEquivNatIcc τ.size).symm i)) : ℕ) at h
    rwa [Equiv.apply_symm_apply] at h⟩

/-- $\tau$-isomorphism relation $H^\tau \simeq_\tau G^\tau$ on $\mathcal{G}^\tau$. -/
def LabelledGraph.IsIso {τ : GraphType} (H G : LabelledGraph τ) : Prop := Nonempty (LabelledIso H G)
lemma LabelledGraph.isIso_def {τ : GraphType} (H G : LabelledGraph τ) :
    H.IsIso G ↔ Nonempty (LabelledIso H G) := by rfl
lemma LabelledGraph.IsIso.refl {τ : GraphType} (G : LabelledGraph τ) : G.IsIso G :=
  ⟨LabelledIso.refl G⟩
lemma LabelledGraph.IsIso.symm {τ : GraphType} {H G : LabelledGraph τ} (h : H.IsIso G) :
    G.IsIso H := h.map LabelledIso.symm
lemma LabelledGraph.IsIso.trans {τ : GraphType} {F H G : LabelledGraph τ}
    (h₁ : F.IsIso H) (h₂ : H.IsIso G) : F.IsIso G := h₁.elim fun e₁ ↦ h₂.map e₁.trans

lemma LabelledGraph.IsIso.order_eq {τ : GraphType} {H G : LabelledGraph τ} (h : H.IsIso G) :
    H.order = G.order := by
  rcases h with ⟨e⟩
  have hc := Fintype.card_congr e.toIso.toEquiv
  rwa [card_base_verts, card_base_verts] at hc

lemma LabelledGraph.IsIso.base_isIso {τ : GraphType} {H G : LabelledGraph τ} (h : H.IsIso G) :
    H.base.IsIso G.base := h.elim fun e ↦ (NatGraph.isIso_def _ _).mpr ⟨e.toIso⟩

/-- Equivalence between $H^\tau \simeq_\tau G^\tau$ and existence of a bijective $\tau$-homomorphism
whose inverse is also a $\tau$-homomorphism. -/
theorem LabelledGraph.isIso_iff_exists_bijective_hom {τ : GraphType} (H G : LabelledGraph τ) :
    H.IsIso G ↔ ∃ (h : ↥H.base.verts → ↥G.base.verts) (hh : Function.Bijective h),
      IsLabelledHom H G h ∧ IsLabelledHom G H (Equiv.ofBijective h hh).symm := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨h, hh, hFG, hGF⟩ ↦ ?_⟩
  · let eqv := Equiv.ofBijective (e.toIso : ↥H.base.verts → ↥G.base.verts) e.toIso.bijective
    have happ : ∀ y, e.toIso (eqv.symm y) = y := eqv.apply_symm_apply
    exact ⟨e.toIso, e.toIso.bijective,
      ⟨fun _ _ hadj ↦ e.toIso.map_rel_iff.mpr hadj, e.map_theta⟩,
      ⟨fun u v hadj ↦ e.toIso.map_rel_iff.mp (by rwa [happ u, happ v]),
       fun i ↦ e.toIso.injective (by rw [happ, e.map_theta])⟩⟩
  · let eqv := Equiv.ofBijective h hh
    exact ⟨⟨⟨eqv, fun {u v} ↦ ⟨fun hadj ↦ by simpa [eqv] using hGF.1 (eqv u) (eqv v) hadj,
      fun hadj ↦ hFG.1 u v hadj⟩⟩, hFG.2⟩⟩

theorem LabelledGraph.isIso_iff_toFlag_isIso {τ : GraphType} (H G : LabelledGraph τ) :
    H.IsIso G ↔ H.toFlag.IsIso G.toFlag :=
  ⟨fun ⟨e⟩ ↦ ⟨e.toFlagIso⟩, fun ⟨e⟩ ↦ ⟨LabelledIso.ofFlagIso e⟩⟩

/-! ### 2. Induced $\tau$-labelled subgraphs and density $p_\tau(H^\tau, G^\tau)$ -/

/-- The finite subset $\theta([k]) \subseteq V(G^\tau)$ of labelled vertices of $G^\tau$. -/
def LabelledGraph.labelledVerts {τ : GraphType} (G : LabelledGraph τ) : Finset ℕ :=
  (natIcc τ.size).attach.map (G.theta.trans (Function.Embedding.subtype _))

lemma LabelledGraph.mem_labelledVerts {τ : GraphType} {G : LabelledGraph τ} {v : ℕ} :
    v ∈ G.labelledVerts ↔ ∃ i : ↥(natIcc τ.size), (G.theta i : ℕ) = v := by
  simp only [LabelledGraph.labelledVerts, Finset.mem_map, Finset.mem_attach, true_and,
    Function.Embedding.trans_apply, Function.Embedding.coe_subtype]

lemma LabelledGraph.theta_mem_labelledVerts {τ : GraphType} (G : LabelledGraph τ)
    (i : ↥(natIcc τ.size)) : (G.theta i : ℕ) ∈ G.labelledVerts := G.mem_labelledVerts.mpr ⟨i, rfl⟩

lemma LabelledGraph.labelledVerts_subset {τ : GraphType} (G : LabelledGraph τ) :
    G.labelledVerts ⊆ G.verts := fun _ hv ↦ by
  rcases G.mem_labelledVerts.mp hv with ⟨i, rfl⟩; exact (G.theta i).2

@[simp] lemma LabelledGraph.card_labelledVerts {τ : GraphType} (G : LabelledGraph τ) :
    G.labelledVerts.card = τ.size := by simp [LabelledGraph.labelledVerts]

/-- The finite subset $V(G^\tau) \setminus \theta([k])$ of unlabelled vertices of $G^\tau$. -/
def LabelledGraph.unlabelledVerts {τ : GraphType} (G : LabelledGraph τ) : Finset ℕ :=
  G.verts \ G.labelledVerts

lemma LabelledGraph.unlabelledVerts_def {τ : GraphType} (G : LabelledGraph τ) :
    G.unlabelledVerts = G.verts \ G.labelledVerts := by rfl
lemma LabelledGraph.unlabelledVerts_subset {τ : GraphType} (G : LabelledGraph τ) :
    G.unlabelledVerts ⊆ G.verts := Finset.sdiff_subset

@[simp] lemma LabelledGraph.card_unlabelledVerts {τ : GraphType} (G : LabelledGraph τ) :
    G.unlabelledVerts.card = G.order - τ.size := by
  rw [LabelledGraph.unlabelledVerts_def, Finset.card_sdiff,
    Finset.inter_eq_left.mpr G.labelledVerts_subset, G.card_labelledVerts,
    LabelledGraph.order_def, NatGraph.order_def, LabelledGraph.verts_def]

/-- Induced $\tau$-labelled subgraph $(G[\theta([k]) \cup U], \theta)$ for
$U \subseteq V(G^\tau) \setminus \theta([k])$. -/
def LabelledGraph.induce {τ : GraphType} (G : LabelledGraph τ) (U : Finset ℕ)
    (hU : U ⊆ G.unlabelledVerts) : LabelledGraph τ where
  base := G.base.induce (G.labelledVerts ∪ U)
    (Finset.union_subset G.labelledVerts_subset (hU.trans G.unlabelledVerts_subset))
  theta := ⟨fun i ↦ ⟨(G.theta i : ℕ), Finset.mem_union_left U (G.theta_mem_labelledVerts i)⟩,
    fun _ _ h ↦ G.theta.injective <| Subtype.ext <|
      congrArg (Subtype.val : ↥(G.labelledVerts ∪ U) → ℕ) h⟩
  map_adj_iff i j := G.map_adj_iff i j

@[simp] lemma LabelledGraph.induce_verts {τ : GraphType} (G : LabelledGraph τ) (U : Finset ℕ)
    (hU : U ⊆ G.unlabelledVerts) : (G.induce U hU).verts = G.labelledVerts ∪ U := by rfl

@[simp] lemma LabelledGraph.induce_order {τ : GraphType} (G : LabelledGraph τ) (U : Finset ℕ)
    (hU : U ⊆ G.unlabelledVerts) : (G.induce U hU).order = τ.size + U.card := by
  rw [LabelledGraph.order_def, NatGraph.order_def, ← LabelledGraph.verts_def,
    LabelledGraph.induce_verts,
    Finset.card_union_of_disjoint (Disjoint.mono_right hU Finset.disjoint_sdiff),
    G.card_labelledVerts]

/-- Induced $\tau$-labelled subgraph density $p_\tau(H^\tau, G^\tau)$, defined on canonical
`FlagAlgebra.subflagDensity`. -/
noncomputable def labelledDensity {τ : GraphType} (H G : LabelledGraph τ) : ℝ :=
  FlagAlgebra.subflagDensity H.toFlag G.toFlag

lemma labelledDensity_def {τ : GraphType} (H G : LabelledGraph τ) :
    labelledDensity H G = FlagAlgebra.subflagDensity H.toFlag G.toFlag := by rfl
lemma labelledDensity_nonneg {τ : GraphType} (H G : LabelledGraph τ) : 0 ≤ labelledDensity H G :=
  FlagAlgebra.subflagDensity_nonneg H.toFlag G.toFlag
lemma labelledDensity_le_one {τ : GraphType} (H G : LabelledGraph τ) : labelledDensity H G ≤ 1 :=
  FlagAlgebra.subflagDensity_le_one H.toFlag G.toFlag
lemma labelledDensity_mem_Icc {τ : GraphType} (H G : LabelledGraph τ) :
    labelledDensity H G ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨labelledDensity_nonneg H G, labelledDensity_le_one H G⟩
lemma labelledDensity_eq_zero_of_lt {τ : GraphType} {H G : LabelledGraph τ}
    (h : G.order < H.order) : labelledDensity H G = 0 :=
  FlagAlgebra.subflagDensity_eq_zero_of_lt H.toFlag G.toFlag
    (by rwa [card_base_verts, card_base_verts])
lemma labelledDensity_congr {τ : GraphType} {H₁ H₂ G₁ G₂ : LabelledGraph τ}
    (hH : H₁.IsIso H₂) (hG : G₁.IsIso G₂) : labelledDensity H₁ G₁ = labelledDensity H₂ G₂ :=
  FlagAlgebra.subflagDensity_congr ((LabelledGraph.isIso_iff_toFlag_isIso _ _).mp hH)
    ((LabelledGraph.isIso_iff_toFlag_isIso _ _).mp hG)
lemma labelledDensity_self {τ : GraphType} (G : LabelledGraph τ) : labelledDensity G G = 1 :=
  FlagAlgebra.subflagDensity_self G.toFlag

private def typeFlagIsoIdLabelledGraph (τ : GraphType) :
    FlagAlgebra.Flag.Iso (FlagAlgebra.typeFlag τ.finGraph) (idLabelledGraph τ).toFlag :=
  ⟨⟨finEquivNatIcc τ.size, fun {_ _} ↦ Iff.rfl⟩, fun _ ↦ rfl⟩

@[simp] lemma labelledDensity_idLabelledGraph {τ : GraphType} (G : LabelledGraph τ) :
    labelledDensity (idLabelledGraph τ) G = 1 := by
  rw [labelledDensity_def,
    ← FlagAlgebra.subflagDensity_congr ⟨typeFlagIsoIdLabelledGraph τ⟩ (.refl G.toFlag),
    ← FlagAlgebra.pairDensity_typeFlag_left (FlagAlgebra.typeFlag τ.finGraph) G.toFlag]
  classical
  rw [FlagAlgebra.pairDensity_def, FlagAlgebra.pairCount_def]
  simp only [Fintype.card_fin, add_zero, tsub_self, Nat.choose_zero_right, mul_one,
    Nat.cast_one, div_one]
  norm_cast
  rw [Finset.card_eq_one]
  refine ⟨(∅, ∅), Finset.ext fun ⟨W₁, W₂⟩ ↦ ?_⟩
  simp only [Finset.mem_filter, FlagAlgebra.mem_disjointPairs, Finset.mem_singleton, Prod.mk.injEq]
  refine ⟨fun ⟨⟨_, hc₁, _, hc₂, _⟩, _⟩ ↦ ⟨Finset.card_eq_zero.mp hc₁, Finset.card_eq_zero.mp hc₂⟩,
    fun ⟨h₁, h₂⟩ ↦ ?_⟩
  subst h₁ h₂
  have hm : (FlagAlgebra.typeFlag τ.finGraph).Matches G.toFlag ∅ :=
    (FlagAlgebra.Flag.matches_def _ _ _).mpr ⟨by simp, ⟨G.toFlag.induceEmptyIso⟩⟩
  exact ⟨⟨Finset.empty_subset _, Finset.card_empty, Finset.empty_subset _, Finset.card_empty,
    Finset.disjoint_empty_left _⟩, hm, hm⟩

private lemma map_toFlag_unlabeled {τ : GraphType} (G : LabelledGraph τ) :
    G.toFlag.unlabeled.map (Function.Embedding.subtype _) = G.unlabelledVerts := by
  ext v
  simp only [Finset.mem_map, Function.Embedding.coe_subtype, FlagAlgebra.Flag.mem_unlabeled_iff,
    LabelledGraph.unlabelledVerts_def, Finset.mem_sdiff, LabelledGraph.verts_def,
    LabelledGraph.mem_labelledVerts]
  refine ⟨?_, fun ⟨hv, hnl⟩ ↦
    ⟨⟨v, hv⟩, fun ⟨i, hi⟩ ↦ hnl ⟨finEquivNatIcc τ.size i, congrArg Subtype.val hi⟩, rfl⟩⟩
  rintro ⟨⟨a, ha⟩, hnr, rfl⟩
  refine ⟨ha, fun ⟨i, hi⟩ ↦ hnr ⟨(finEquivNatIcc τ.size).symm i, Subtype.ext ?_⟩⟩
  change (G.theta (finEquivNatIcc τ.size ((finEquivNatIcc τ.size).symm i)) : ℕ) = a
  simpa only [Equiv.apply_symm_apply] using hi

private lemma map_subset_unlabelledVerts {τ : GraphType} {G : LabelledGraph τ}
    {W : Finset ↥G.base.verts} (hW : W ⊆ G.toFlag.unlabeled) :
    W.map (Function.Embedding.subtype _) ⊆ G.unlabelledVerts := by
  rw [← map_toFlag_unlabeled G]; exact Finset.map_subset_map.mpr hW

private def liftUnlabelled {τ : GraphType} (G : LabelledGraph τ) (U : Finset ℕ) :
    Finset ↥G.base.verts := G.base.verts.attach.filter fun y ↦ y.1 ∈ U

private lemma liftUnlabelled_map {τ : GraphType} {G : LabelledGraph τ} {U : Finset ℕ}
    (hU : U ⊆ G.unlabelledVerts) :
    (liftUnlabelled G U).map (Function.Embedding.subtype _) = U := by
  ext x
  simp only [liftUnlabelled, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
    Function.Embedding.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨_, _, ha, hax⟩ ↦ hax ▸ ha,
    fun hx ↦ ⟨x, G.unlabelledVerts_subset (hU hx), hx, rfl⟩⟩

private lemma liftUnlabelled_subset {τ : GraphType} {G : LabelledGraph τ} {U : Finset ℕ}
    (hU : U ⊆ G.unlabelledVerts) : liftUnlabelled G U ⊆ G.toFlag.unlabeled := by
  apply Finset.map_subset_map (f := Function.Embedding.subtype _).mp
  rw [liftUnlabelled_map hU, map_toFlag_unlabeled]; exact hU

private lemma liftUnlabelled_card {τ : GraphType} {G : LabelledGraph τ} {U : Finset ℕ}
    (hU : U ⊆ G.unlabelledVerts) : (liftUnlabelled G U).card = U.card := by
  simpa using congrArg Finset.card (liftUnlabelled_map hU)

private lemma matches_toFlag_iff_induce_isIso {τ : GraphType} (H G : LabelledGraph τ)
    {W : Finset ↥G.base.verts} (hW : W ⊆ G.toFlag.unlabeled) :
    H.toFlag.Matches G.toFlag W ↔
      (G.induce (W.map (Function.Embedding.subtype _))
        (map_subset_unlabelledVerts hW)).IsIso H := by
  let U := W.map (Function.Embedding.subtype _)
  have hU : U ⊆ G.unlabelledVerts := map_subset_unlabelledVerts hW
  have hWd := G.toFlag.subset_unlabeled_iff.mp hW
  rw [FlagAlgebra.Flag.matches_iff_of_subset hW, LabelledGraph.isIso_iff_toFlag_isIso]
  let g : Fin τ.size ⊕ ↥W → ↥G.base.verts := Sum.elim G.toFlag.embed Subtype.val
  let f : Fin τ.size ⊕ ↥W → ↥(G.labelledVerts ∪ U) := fun
    | Sum.inl i => ⟨(G.theta (finEquivNatIcc τ.size i) : ℕ),
        Finset.mem_union_left U (G.theta_mem_labelledVerts (finEquivNatIcc τ.size i))⟩
    | Sum.inr w => ⟨w.1.1,
        Finset.mem_union_right G.labelledVerts (Finset.mem_map.mpr ⟨w.1, w.2, rfl⟩)⟩
  have hf_val : ∀ x, (f x : ℕ) = (g x : ℕ) := by rintro (i | w) <;> rfl
  have hg_inj : Function.Injective g := by
    rintro (i | w₁) (j | w₂) hxy
    · exact congrArg Sum.inl (G.toFlag.embed.injective hxy)
    · have hw : G.toFlag.embed i = w₂.1 := hxy
      exact absurd (hw ▸ w₂.2) (Set.disjoint_left.mp hWd ⟨i, rfl⟩)
    · have hw : G.toFlag.embed j = w₁.1 := hxy.symm
      exact absurd (hw ▸ w₁.2) (Set.disjoint_left.mp hWd ⟨j, rfl⟩)
    · exact congrArg Sum.inr (Subtype.ext hxy)
  have hf_inj : Function.Injective f := fun x y hxy ↦
    hg_inj (Subtype.ext (by rw [← hf_val x, ← hf_val y]; exact congrArg Subtype.val hxy))
  have hf_surj : Function.Surjective f := by
    rintro ⟨v, hv⟩
    rcases Finset.mem_union.mp hv with hvl | hvr
    · rcases G.mem_labelledVerts.mp hvl with ⟨j, rfl⟩
      exact ⟨Sum.inl ((finEquivNatIcc τ.size).symm j), by ext; simp [f]⟩
    · rcases Finset.mem_map.mp hvr with ⟨y, hyW, rfl⟩
      exact ⟨Sum.inr ⟨y, hyW⟩, rfl⟩
  let iso : FlagAlgebra.Flag.Iso (G.toFlag.induce W hWd) (G.induce U hU).toFlag :=
    { toIso := ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, by
        intro x y
        rw [G.toFlag.induce_adj_iff hWd x y]
        rcases x with i | w₁ <;> rcases y with j | w₂ <;> exact Iff.rfl⟩
      map_embed := fun i ↦ by rw [G.toFlag.induce_embed hWd i]; rfl }
  exact ⟨fun h ↦ FlagAlgebra.Flag.IsIso.trans ⟨iso.symm⟩ h.symm,
    fun h ↦ FlagAlgebra.Flag.IsIso.trans h.symm ⟨iso.symm⟩⟩

/-- Random-subset probability formula for $p_\tau(H^\tau, G^\tau)$ over uniformly random subsets
$U \subseteq V(G^\tau) \setminus \theta([k])$ of size $v(H^\tau) - k$. -/
theorem labelledDensity_eq_subset_prob {τ : GraphType} (H G : LabelledGraph τ)
    [DecidablePred fun U : { U // U ∈ G.unlabelledVerts.powersetCard (H.order - τ.size) } ↦
      (G.induce U.1 (Finset.mem_powersetCard.mp U.2).1).IsIso H] :
    labelledDensity H G =
      ((((G.unlabelledVerts.powersetCard (H.order - τ.size)).attach.filter fun U ↦
          (G.induce U.1 (Finset.mem_powersetCard.mp U.2).1).IsIso H).card : ℝ) /
        ((G.order - τ.size).choose (H.order - τ.size) : ℝ)) := by
  classical
  rw [labelledDensity_def, FlagAlgebra.subflagDensity_def, card_base_verts H, card_base_verts G]
  congr 1; norm_cast
  refine Finset.card_bij
    (fun W hW ↦ ⟨W.map (Function.Embedding.subtype _), by
      rcases Finset.mem_powersetCard.mp (Finset.mem_filter.mp hW).1 with ⟨hsub, hcard⟩
      exact Finset.mem_powersetCard.mpr ⟨map_subset_unlabelledVerts hsub, by simp [hcard]⟩⟩)
    (fun W hW ↦ by
      rcases Finset.mem_filter.mp hW with ⟨hWp, hm⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
        (matches_toFlag_iff_induce_isIso H G (Finset.mem_powersetCard.mp hWp).1).mp
          ((FlagAlgebra.Flag.matches_def _ _ W).mpr hm)⟩)
    (fun _ _ _ _ hEq ↦
      Finset.map_injective (Function.Embedding.subtype _) (congrArg Subtype.val hEq))
    fun ⟨U, hU⟩ hUfilt ↦ by
      rcases Finset.mem_powersetCard.mp hU with ⟨hUsub, hUcard⟩
      refine ⟨liftUnlabelled G U, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨liftUnlabelled_subset hUsub, (liftUnlabelled_card hUsub).trans hUcard⟩, ?_⟩,
        Subtype.ext (liftUnlabelled_map hUsub)⟩
      rw [← FlagAlgebra.Flag.matches_def,
        matches_toFlag_iff_induce_isIso H G (liftUnlabelled_subset hUsub)]
      convert (Finset.mem_filter.mp hUfilt).2 using 2
      exact liftUnlabelled_map hUsub

/-! ### 3. $\tau$-labelled limiting graphs $\Phi^\tau$ and topological closedness -/

/-- Increasing sequence of $\tau$-labelled graphs: $v(G^\tau_n) < v(G^\tau_{n+1})$ for all $n$. -/
def IsIncreasingLabelledSeq {τ : GraphType} (G : ℕ → LabelledGraph τ) : Prop :=
  ∀ n : ℕ, (G n).order < (G (n + 1)).order

lemma isIncreasingLabelledSeq_def {τ : GraphType} (G : ℕ → LabelledGraph τ) :
    IsIncreasingLabelledSeq G ↔ ∀ n : ℕ, (G n).order < (G (n + 1)).order := by rfl
lemma IsIncreasingLabelledSeq.strictMono_order {τ : GraphType} {G : ℕ → LabelledGraph τ}
    (hG : IsIncreasingLabelledSeq G) : StrictMono (fun n ↦ (G n).order) :=
  strictMono_nat_of_lt_succ hG
lemma IsIncreasingLabelledSeq.id_le_order {τ : GraphType} {G : ℕ → LabelledGraph τ}
    (hG : IsIncreasingLabelledSeq G) (n : ℕ) : n ≤ (G n).order := hG.strictMono_order.id_le n
lemma IsIncreasingLabelledSeq.tendsto_order_atTop {τ : GraphType} {G : ℕ → LabelledGraph τ}
    (hG : IsIncreasingLabelledSeq G) : Tendsto (fun n ↦ (G n).order) atTop atTop :=
  tendsto_atTop_mono hG.id_le_order tendsto_id
lemma IsIncreasingLabelledSeq.comp_strictMono {τ : GraphType} {G : ℕ → LabelledGraph τ}
    (hG : IsIncreasingLabelledSeq G) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsIncreasingLabelledSeq (G ∘ φ) := fun n ↦ hG.strictMono_order (hφ (Nat.lt_succ_self n))

/-- Convergent sequence of $\tau$-labelled graphs: increasing and pointwise density-convergent on
every pattern $H^\tau \in \mathcal{G}^\tau$. -/
def IsConvergentLabelledSeq {τ : GraphType} (G : ℕ → LabelledGraph τ) : Prop :=
  IsIncreasingLabelledSeq G ∧
    ∀ H : LabelledGraph τ, ∃ l : ℝ, Tendsto (fun n ↦ labelledDensity H (G n)) atTop (𝓝 l)

lemma isConvergentLabelledSeq_def {τ : GraphType} (G : ℕ → LabelledGraph τ) :
    IsConvergentLabelledSeq G ↔ IsIncreasingLabelledSeq G ∧
      ∀ H : LabelledGraph τ, ∃ l : ℝ, Tendsto (fun n ↦ labelledDensity H (G n)) atTop (𝓝 l) := by
  rfl

/-- Sequential compactness of $[0, 1]^{\mathcal{G}^\tau}$: every increasing sequence of
$\tau$-labelled graphs admits a convergent subsequence. -/
theorem exists_convergent_labelledSubseq_of_increasing {τ : GraphType}
    {G : ℕ → LabelledGraph τ} (hG : IsIncreasingLabelledSeq G) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsConvergentLabelledSeq (G ∘ φ) := by
  obtain ⟨a, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq
    (fun n H ↦ (⟨labelledDensity H (G n), labelledDensity_mem_Icc H (G n)⟩ : Set.Icc (0 : ℝ) 1))
  exact ⟨φ, hφ, hG.comp_strictMono hφ, fun H ↦
    ⟨(a H : ℝ), continuous_subtype_val.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hlim) H)⟩⟩

/-- Predicate characterizing $\tau$-labelled limiting graphs $\phi \in [0, 1]^{\mathcal{G}^\tau}$.
-/
def IsLabelledLimitingGraph {τ : GraphType} (φ : LabelledGraph τ → Set.Icc (0 : ℝ) 1) : Prop :=
  ∃ G : ℕ → LabelledGraph τ, IsConvergentLabelledSeq G ∧
    ∀ H : LabelledGraph τ, Tendsto (fun n ↦ labelledDensity H (G n)) atTop (𝓝 (φ H : ℝ))

lemma isLabelledLimitingGraph_def {τ : GraphType} (φ : LabelledGraph τ → Set.Icc (0 : ℝ) 1) :
    IsLabelledLimitingGraph φ ↔ ∃ G : ℕ → LabelledGraph τ, IsConvergentLabelledSeq G ∧
      ∀ H : LabelledGraph τ, Tendsto (fun n ↦ labelledDensity H (G n)) atTop (𝓝 (φ H : ℝ)) := by
  rfl

/-- The space $\Phi^\tau$ of $\tau$-labelled limiting graphs $\phi : \mathcal{G}^\tau \to [0, 1]$.
-/
abbrev LabelledLimitingGraph (τ : GraphType) : Type :=
  { φ : LabelledGraph τ → Set.Icc (0 : ℝ) 1 // IsLabelledLimitingGraph φ }

/-- Evaluate a $\tau$-labelled limiting graph $\phi \in \Phi^\tau$ at $H^\tau \in \mathcal{G}^\tau$.
-/
def LabelledLimitingGraph.eval {τ : GraphType} (φ : LabelledLimitingGraph τ)
    (H : LabelledGraph τ) : ℝ := (φ.1 H : ℝ)

instance instCoeFunLabelledLimitingGraph (τ : GraphType) :
    CoeFun (LabelledLimitingGraph τ) (fun _ ↦ LabelledGraph τ → ℝ) := ⟨LabelledLimitingGraph.eval⟩

@[simp] lemma LabelledLimitingGraph.coe_mk {τ : GraphType}
    (φ : LabelledGraph τ → Set.Icc (0 : ℝ) 1) (hφ : IsLabelledLimitingGraph φ)
    (H : LabelledGraph τ) :
    ((⟨φ, hφ⟩ : LabelledLimitingGraph τ) : LabelledGraph τ → ℝ) H = (φ H : ℝ) := by rfl

@[ext] lemma LabelledLimitingGraph.ext {τ : GraphType} {φ₁ φ₂ : LabelledLimitingGraph τ}
    (h : ∀ H : LabelledGraph τ, φ₁ H = φ₂ H) : φ₁ = φ₂ :=
  Subtype.ext (funext fun H ↦ Subtype.ext (h H))

lemma LabelledLimitingGraph.nonneg {τ : GraphType} (φ : LabelledLimitingGraph τ)
    (H : LabelledGraph τ) : 0 ≤ φ H := (φ.1 H).2.1
lemma LabelledLimitingGraph.le_one {τ : GraphType} (φ : LabelledLimitingGraph τ)
    (H : LabelledGraph τ) : φ H ≤ 1 := (φ.1 H).2.2
lemma LabelledLimitingGraph.exists_convergent_seq {τ : GraphType} (φ : LabelledLimitingGraph τ) :
    ∃ G : ℕ → LabelledGraph τ, IsConvergentLabelledSeq G ∧
      ∀ H : LabelledGraph τ, Tendsto (fun n ↦ labelledDensity H (G n)) atTop (𝓝 (φ H)) := φ.2
lemma LabelledLimitingGraph.continuous_eval {τ : GraphType} (H : LabelledGraph τ) :
    Continuous (fun φ : LabelledLimitingGraph τ ↦ φ H) :=
  continuous_subtype_val.comp ((continuous_apply H).comp continuous_subtype_val)

lemma LabelledLimitingGraph.eval_congr {τ : GraphType} (φ : LabelledLimitingGraph τ)
    {H H' : LabelledGraph τ} (h : H.IsIso H') : φ H = φ H' := by
  obtain ⟨G, _, hlim⟩ := φ.exists_convergent_seq
  have heq : (fun n ↦ labelledDensity H (G n)) = (fun n ↦ labelledDensity H' (G n)) :=
    funext fun _ ↦ labelledDensity_congr h (.refl _)
  exact tendsto_nhds_unique (hlim H) (heq ▸ hlim H')

@[simp] lemma LabelledLimitingGraph.eval_idLabelledGraph {τ : GraphType}
    (φ : LabelledLimitingGraph τ) : φ (idLabelledGraph τ) = 1 := by
  obtain ⟨G, _, hlim⟩ := φ.exists_convergent_seq
  have h1 := hlim (idLabelledGraph τ)
  simp only [labelledDensity_idLabelledGraph] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

/-- Every convergent sequence of $\tau$-labelled graphs determines a unique limiting graph in
$\Phi^\tau$. -/
theorem existsUnique_labelledLimitingGraph_of_convergent {τ : GraphType}
    {G : ℕ → LabelledGraph τ} (hG : IsConvergentLabelledSeq G) :
    ∃! φ : LabelledLimitingGraph τ, ∀ H : LabelledGraph τ,
      Tendsto (fun n ↦ labelledDensity H (G n)) atTop (𝓝 (φ H)) := by
  choose l hl using hG.2
  have hl_mem : ∀ H, l H ∈ Set.Icc (0 : ℝ) 1 := fun H ↦
    ⟨ge_of_tendsto (hl H) (Eventually.of_forall fun n ↦ labelledDensity_nonneg H (G n)),
     le_of_tendsto (hl H) (Eventually.of_forall fun n ↦ labelledDensity_le_one H (G n))⟩
  exact ⟨⟨fun H ↦ ⟨l H, hl_mem H⟩, ⟨G, hG, hl⟩⟩, hl,
    fun _ hψ ↦ LabelledLimitingGraph.ext fun H ↦ tendsto_nhds_unique (hψ H) (hl H)⟩

theorem exists_labelledLimitingGraph_extending_increasing {τ : GraphType}
    {G : ℕ → LabelledGraph τ} (hG : IsIncreasingLabelledSeq G) :
    ∃ φ : LabelledLimitingGraph τ, ∀ (H : LabelledGraph τ) (c : ℝ),
      Tendsto (fun n ↦ labelledDensity H (G n)) atTop (𝓝 c) → φ H = c := by
  obtain ⟨ψ, hψ, hconv⟩ := exists_convergent_labelledSubseq_of_increasing hG
  obtain ⟨φ, hφ, -⟩ := existsUnique_labelledLimitingGraph_of_convergent hconv
  exact ⟨φ, fun H _ hc ↦ tendsto_nhds_unique (hφ H) (hc.comp hψ.tendsto_atTop)⟩

theorem nonempty_labelledLimitingGraph (τ : GraphType) : Nonempty (LabelledLimitingGraph τ) := by
  obtain ⟨φ, -⟩ := exists_labelledLimitingGraph_extending_increasing
    (G := fun n ↦ extendTypeWithIsolated τ (n + 1))
    (fun _ ↦ by simp only [extendTypeWithIsolated_order]; omega)
  exact ⟨φ⟩

noncomputable instance instInhabitedLabelledLimitingGraph (τ : GraphType) :
    Inhabited (LabelledLimitingGraph τ) :=
  Classical.inhabited_of_nonempty (nonempty_labelledLimitingGraph τ)

/-- Density profile $p_\tau(\_, G^\tau) \in [0, 1]^{\mathcal{G}^\tau}$ of a finite $G^\tau$. -/
noncomputable def labelledDensityProfile {τ : GraphType} (G : LabelledGraph τ) :
    LabelledGraph τ → Set.Icc (0 : ℝ) 1 :=
  fun H ↦ ⟨labelledDensity H G, labelledDensity_mem_Icc H G⟩

@[simp] lemma labelledDensityProfile_apply_coe {τ : GraphType} (G H : LabelledGraph τ) :
    (labelledDensityProfile G H : ℝ) = labelledDensity H G := by rfl

/-- Set of density profiles of finite $\tau$-labelled graphs of order at least $M$. -/
def approxLabelledSet (τ : GraphType) (M : ℕ) : Set (LabelledGraph τ → Set.Icc (0 : ℝ) 1) :=
  { x | ∃ G : LabelledGraph τ, M ≤ G.order ∧ x = labelledDensityProfile G }

lemma mem_approxLabelledSet_iff {τ : GraphType} {M : ℕ}
    {x : LabelledGraph τ → Set.Icc (0 : ℝ) 1} :
    x ∈ approxLabelledSet τ M ↔
      ∃ G : LabelledGraph τ, M ≤ G.order ∧ x = labelledDensityProfile G := Iff.rfl

/-- Characterization of $\Phi^\tau$ as the countable intersection of closures of finite-graph
density profiles of order $\geq M$ in $[0, 1]^{\mathcal{G}^\tau}$. -/
theorem isLabelledLimitingGraph_iff_mem_iInter_closure {τ : GraphType}
    (φ : LabelledGraph τ → Set.Icc (0 : ℝ) 1) :
    IsLabelledLimitingGraph φ ↔ φ ∈ ⋂ M : ℕ, closure (approxLabelledSet τ M) := by
  constructor
  · rintro ⟨G, hconv, hlim⟩
    have hprof : Tendsto (fun n ↦ labelledDensityProfile (G n)) atTop (𝓝 φ) :=
      tendsto_pi_nhds.mpr fun H ↦ tendsto_subtype_rng.mpr (hlim H)
    refine Set.mem_iInter.mpr fun M ↦ mem_closure_of_tendsto hprof ?_
    filter_upwards [Filter.eventually_ge_atTop M] with n hn
    exact ⟨G n, le_trans hn (hconv.1.id_le_order n), rfl⟩
  · intro hmem
    let ms : MetricSpace (LabelledGraph τ → Set.Icc (0 : ℝ) 1) :=
      TopologicalSpace.metrizableSpaceMetric (LabelledGraph τ → Set.Icc (0 : ℝ) 1)
    have hstep : ∀ M n : ℕ, ∃ G : LabelledGraph τ,
        M ≤ G.order ∧ dist (labelledDensityProfile G) φ < 1 / ((n : ℝ) + 1) := fun M n ↦ by
      obtain ⟨_, ⟨G, hMG, rfl⟩, hdist⟩ :=
        Metric.mem_closure_iff.mp (Set.mem_iInter.mp hmem M) (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨G, hMG, by rwa [dist_comm]⟩
    let G : ℕ → LabelledGraph τ := fun n ↦
      Nat.rec (hstep 0 0).choose (fun k prev ↦ (hstep (prev.order + 1) (k + 1)).choose) n
    have hinc : IsIncreasingLabelledSeq G := fun n ↦
      (hstep ((G n).order + 1) (n + 1)).choose_spec.1
    have hdist : ∀ n : ℕ, dist (labelledDensityProfile (G n)) φ < 1 / ((n : ℝ) + 1) := fun
      | 0 => (hstep 0 0).choose_spec.2
      | k + 1 => (hstep ((G k).order + 1) (k + 1)).choose_spec.2
    have hprof : Tendsto (fun n ↦ labelledDensityProfile (G n)) atTop (𝓝 φ) :=
      tendsto_iff_dist_tendsto_zero.mpr <|
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ dist_nonneg) fun n ↦ (hdist n).le
    have hcoord : ∀ H : LabelledGraph τ,
        Tendsto (fun n ↦ labelledDensity H (G n)) atTop (𝓝 (φ H : ℝ)) := fun H ↦
      continuous_subtype_val.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hprof) H)
    exact ⟨G, ⟨hinc, fun H ↦ ⟨(φ H : ℝ), hcoord H⟩⟩, hcoord⟩

/-- The set of $\tau$-labelled limiting graphs is closed in $[0, 1]^{\mathcal{G}^\tau}$. -/
theorem isClosed_setOf_isLabelledLimitingGraph (τ : GraphType) :
    IsClosed { φ : LabelledGraph τ → Set.Icc (0 : ℝ) 1 | IsLabelledLimitingGraph φ } := by
  have heq : { φ : LabelledGraph τ → Set.Icc (0 : ℝ) 1 | IsLabelledLimitingGraph φ } =
      ⋂ M : ℕ, closure (approxLabelledSet τ M) :=
    Set.ext fun φ ↦ isLabelledLimitingGraph_iff_mem_iInter_closure φ
  rw [heq]; exact isClosed_iInter fun _ ↦ isClosed_closure

instance instCompactSpaceLabelledLimitingGraph (τ : GraphType) :
    CompactSpace (LabelledLimitingGraph τ) :=
  isCompact_iff_compactSpace.mp (isClosed_setOf_isLabelledLimitingGraph τ).isCompact

theorem borelSpace_labelledLimitingGraph (τ : GraphType) :
    BorelSpace (LabelledLimitingGraph τ) := inferInstance

/-! ### 4. Syntax and semantics of $\tau$-labelled flag algebra -/

/-- Density expressions $\mathsf{Expr}^\tau$ in the $\tau$-labelled variant of flag algebra. -/
inductive LabelledExpr (τ : GraphType) : Type
  | graph (H : LabelledGraph τ) : LabelledExpr τ
  | smul (r : ℝ) (E : LabelledExpr τ) : LabelledExpr τ
  | zero : LabelledExpr τ
  | add (E₁ E₂ : LabelledExpr τ) : LabelledExpr τ
  | one : LabelledExpr τ
  | mul (E₁ E₂ : LabelledExpr τ) : LabelledExpr τ

/-- Negation $-E^\tau := (-1) \cdot E^\tau$. -/
def LabelledExpr.neg {τ : GraphType} (E : LabelledExpr τ) : LabelledExpr τ := .smul (-1) E
lemma LabelledExpr.neg_def {τ : GraphType} (E : LabelledExpr τ) : E.neg = .smul (-1) E := by rfl
/-- Subtraction $E_1^\tau - E_2^\tau := E_1^\tau + (-E_2^\tau)$. -/
def LabelledExpr.sub {τ : GraphType} (E₁ E₂ : LabelledExpr τ) : LabelledExpr τ := .add E₁ E₂.neg
lemma LabelledExpr.sub_def {τ : GraphType} (E₁ E₂ : LabelledExpr τ) :
    E₁.sub E₂ = .add E₁ E₂.neg := by rfl
/-- Real constant $r \cdot 1^\tau$. -/
def LabelledExpr.const {τ : GraphType} (r : ℝ) : LabelledExpr τ := .smul r .one
lemma LabelledExpr.const_def {τ : GraphType} (r : ℝ) :
    LabelledExpr.const (τ := τ) r = .smul r .one := by rfl
/-- Finite sum $\sum_{i \in s} f(i)$ in $\mathsf{Expr}^\tau$. -/
noncomputable def LabelledExpr.finsetSum {τ : GraphType} {ι : Type*} (s : Finset ι)
    (f : ι → LabelledExpr τ) : LabelledExpr τ :=
  (s.toList.map f).foldr LabelledExpr.add LabelledExpr.zero

/-- Assertions $\mathsf{Assn}^\tau$ in the $\tau$-labelled variant of flag algebra. -/
inductive LabelledAssn (τ : GraphType) : Type
  | false : LabelledAssn τ
  | true : LabelledAssn τ
  | ge (E₁ E₂ : LabelledExpr τ) : LabelledAssn τ
  | not (A : LabelledAssn τ) : LabelledAssn τ
  | or (A₁ A₂ : LabelledAssn τ) : LabelledAssn τ

/-- Conjunction $A_1^\tau \land A_2^\tau := \neg(\neg A_1^\tau \lor \neg A_2^\tau)$. -/
def LabelledAssn.and {τ : GraphType} (A₁ A₂ : LabelledAssn τ) : LabelledAssn τ :=
  .not (.or (.not A₁) (.not A₂))
lemma LabelledAssn.and_def {τ : GraphType} (A₁ A₂ : LabelledAssn τ) :
    A₁.and A₂ = .not (.or (.not A₁) (.not A₂)) := by rfl
/-- Implication $(A_1^\tau \implies A_2^\tau) := \neg A_1^\tau \lor A_2^\tau$. -/
def LabelledAssn.imp {τ : GraphType} (A₁ A₂ : LabelledAssn τ) : LabelledAssn τ := .or (.not A₁) A₂
lemma LabelledAssn.imp_def {τ : GraphType} (A₁ A₂ : LabelledAssn τ) :
    A₁.imp A₂ = .or (.not A₁) A₂ := by rfl
/-- Bi-implication $(A_1^\tau \iff A_2^\tau)$. -/
def LabelledAssn.iff {τ : GraphType} (A₁ A₂ : LabelledAssn τ) : LabelledAssn τ :=
  .and (.imp A₁ A₂) (.imp A₂ A₁)
lemma LabelledAssn.iff_def {τ : GraphType} (A₁ A₂ : LabelledAssn τ) :
    A₁.iff A₂ = .and (.imp A₁ A₂) (.imp A₂ A₁) := by rfl
/-- Equality comparison $(E_1^\tau = E_2^\tau)$. -/
def LabelledAssn.eq {τ : GraphType} (E₁ E₂ : LabelledExpr τ) : LabelledAssn τ :=
  .and (.ge E₁ E₂) (.ge E₂ E₁)
lemma LabelledAssn.eq_def {τ : GraphType} (E₁ E₂ : LabelledExpr τ) :
    LabelledAssn.eq E₁ E₂ = .and (.ge E₁ E₂) (.ge E₂ E₁) := by rfl
/-- Strict-less-than comparison $(E_1^\tau < E_2^\tau)$. -/
def LabelledAssn.lt {τ : GraphType} (E₁ E₂ : LabelledExpr τ) : LabelledAssn τ := .not (.ge E₁ E₂)
lemma LabelledAssn.lt_def {τ : GraphType} (E₁ E₂ : LabelledExpr τ) :
    LabelledAssn.lt E₁ E₂ = .not (.ge E₁ E₂) := by rfl
/-- Less-than-or-equal comparison $(E_1^\tau \leq E_2^\tau)$. -/
def LabelledAssn.le {τ : GraphType} (E₁ E₂ : LabelledExpr τ) : LabelledAssn τ := .ge E₂ E₁
lemma LabelledAssn.le_def {τ : GraphType} (E₁ E₂ : LabelledExpr τ) :
    LabelledAssn.le E₁ E₂ = .ge E₂ E₁ := by rfl
/-- Strict-greater-than comparison $(E_1^\tau > E_2^\tau)$. -/
def LabelledAssn.gt {τ : GraphType} (E₁ E₂ : LabelledExpr τ) : LabelledAssn τ := .lt E₂ E₁
lemma LabelledAssn.gt_def {τ : GraphType} (E₁ E₂ : LabelledExpr τ) :
    LabelledAssn.gt E₁ E₂ = .lt E₂ E₁ := by rfl

/-- Semantic evaluation $\llbracket E^\tau \rrbracket : \Phi^\tau \to \mathbb{R}$. -/
def LabelledExpr.eval {τ : GraphType} : LabelledExpr τ → LabelledLimitingGraph τ → ℝ
  | .graph H, φ => φ H
  | .smul r E, φ => r * E.eval φ
  | .zero, _ => 0
  | .add E₁ E₂, φ => E₁.eval φ + E₂.eval φ
  | .one, _ => 1
  | .mul E₁ E₂, φ => E₁.eval φ * E₂.eval φ

@[simp] lemma LabelledExpr.eval_graph {τ : GraphType} (H : LabelledGraph τ)
    (φ : LabelledLimitingGraph τ) : (LabelledExpr.graph H).eval φ = φ H := by rfl
@[simp] lemma LabelledExpr.eval_smul {τ : GraphType} (r : ℝ) (E : LabelledExpr τ)
    (φ : LabelledLimitingGraph τ) : (LabelledExpr.smul r E).eval φ = r * E.eval φ := by rfl
@[simp] lemma LabelledExpr.eval_zero {τ : GraphType} (φ : LabelledLimitingGraph τ) :
    (LabelledExpr.zero : LabelledExpr τ).eval φ = 0 := by rfl
@[simp] lemma LabelledExpr.eval_add {τ : GraphType} (E₁ E₂ : LabelledExpr τ)
    (φ : LabelledLimitingGraph τ) :
    (LabelledExpr.add E₁ E₂).eval φ = E₁.eval φ + E₂.eval φ := by rfl
@[simp] lemma LabelledExpr.eval_one {τ : GraphType} (φ : LabelledLimitingGraph τ) :
    (LabelledExpr.one : LabelledExpr τ).eval φ = 1 := by rfl
@[simp] lemma LabelledExpr.eval_mul {τ : GraphType} (E₁ E₂ : LabelledExpr τ)
    (φ : LabelledLimitingGraph τ) :
    (LabelledExpr.mul E₁ E₂).eval φ = E₁.eval φ * E₂.eval φ := by rfl
@[simp] lemma LabelledExpr.eval_neg {τ : GraphType} (E : LabelledExpr τ)
    (φ : LabelledLimitingGraph τ) : E.neg.eval φ = -E.eval φ := by simp [LabelledExpr.neg_def]
@[simp] lemma LabelledExpr.eval_sub {τ : GraphType} (E₁ E₂ : LabelledExpr τ)
    (φ : LabelledLimitingGraph τ) : (E₁.sub E₂).eval φ = E₁.eval φ - E₂.eval φ := by
  simp [LabelledExpr.sub_def, sub_eq_add_neg]
@[simp] lemma LabelledExpr.eval_const {τ : GraphType} (r : ℝ) (φ : LabelledLimitingGraph τ) :
    (LabelledExpr.const r).eval φ = r := by simp [LabelledExpr.const_def]

private lemma eval_foldr_add {τ : GraphType} (L : List (LabelledExpr τ))
    (φ : LabelledLimitingGraph τ) :
    (L.foldr LabelledExpr.add LabelledExpr.zero).eval φ = (L.map (fun E ↦ E.eval φ)).sum := by
  induction L with
  | nil => simp
  | cons _ _ ih => simp [ih]

@[simp] theorem LabelledExpr.eval_finsetSum {τ : GraphType} {ι : Type*} (s : Finset ι)
    (f : ι → LabelledExpr τ) (φ : LabelledLimitingGraph τ) :
    (LabelledExpr.finsetSum s f).eval φ = ∑ i ∈ s, (f i).eval φ := by
  rw [LabelledExpr.finsetSum, eval_foldr_add, List.map_map, ← Multiset.sum_coe,
    ← Multiset.map_coe, Finset.coe_toList]; rfl

/-- Evaluation of any $\tau$-labelled density expression is continuous on $\Phi^\tau$. -/
theorem continuous_eval_labelledExpr {τ : GraphType} (E : LabelledExpr τ) :
    Continuous (fun φ : LabelledLimitingGraph τ ↦ E.eval φ) := by
  induction E with
  | graph H => exact LabelledLimitingGraph.continuous_eval H
  | smul _ _ ih => exact continuous_const.mul ih
  | zero => exact continuous_const
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | one => exact continuous_const
  | mul _ _ ih₁ ih₂ => exact ih₁.mul ih₂

/-- Semantic evaluation $\llbracket A^\tau \rrbracket : \Phi^\tau \to \mathbb{B}$. -/
noncomputable def LabelledAssn.eval {τ : GraphType} :
    LabelledAssn τ → LabelledLimitingGraph τ → Bool
  | .false, _ => Bool.false
  | .true, _ => Bool.true
  | .ge E₁ E₂, φ => by classical exact decide (E₂.eval φ ≤ E₁.eval φ)
  | .not A, φ => !(A.eval φ)
  | .or A₁ A₂, φ => A₁.eval φ || A₂.eval φ

@[simp] lemma LabelledAssn.eval_false {τ : GraphType} (φ : LabelledLimitingGraph τ) :
    (LabelledAssn.false : LabelledAssn τ).eval φ = Bool.false := by rfl
@[simp] lemma LabelledAssn.eval_true {τ : GraphType} (φ : LabelledLimitingGraph τ) :
    (LabelledAssn.true : LabelledAssn τ).eval φ = Bool.true := by rfl
@[simp] lemma LabelledAssn.eval_ge_eq_true {τ : GraphType} (E₁ E₂ : LabelledExpr τ)
    (φ : LabelledLimitingGraph τ) :
    (LabelledAssn.ge E₁ E₂).eval φ = Bool.true ↔ E₂.eval φ ≤ E₁.eval φ := by
  classical simp [LabelledAssn.eval]
@[simp] lemma LabelledAssn.eval_not {τ : GraphType} (A : LabelledAssn τ)
    (φ : LabelledLimitingGraph τ) : (LabelledAssn.not A).eval φ = !(A.eval φ) := by rfl
@[simp] lemma LabelledAssn.eval_or {τ : GraphType} (A₁ A₂ : LabelledAssn τ)
    (φ : LabelledLimitingGraph τ) :
    (LabelledAssn.or A₁ A₂).eval φ = (A₁.eval φ || A₂.eval φ) := by rfl
@[simp] lemma LabelledAssn.eval_and {τ : GraphType} (A₁ A₂ : LabelledAssn τ)
    (φ : LabelledLimitingGraph τ) : (A₁.and A₂).eval φ = (A₁.eval φ && A₂.eval φ) := by
  rw [LabelledAssn.and_def, LabelledAssn.eval_not, LabelledAssn.eval_or,
    LabelledAssn.eval_not, LabelledAssn.eval_not]
  cases A₁.eval φ <;> cases A₂.eval φ <;> rfl
@[simp] lemma LabelledAssn.eval_imp_eq_true {τ : GraphType} (A₁ A₂ : LabelledAssn τ)
    (φ : LabelledLimitingGraph τ) :
    (A₁.imp A₂).eval φ = Bool.true ↔ (A₁.eval φ = Bool.true → A₂.eval φ = Bool.true) := by
  rw [LabelledAssn.imp_def, LabelledAssn.eval_or, LabelledAssn.eval_not]
  cases A₁.eval φ <;> cases A₂.eval φ <;> simp
@[simp] lemma LabelledAssn.eval_iff_eq_true {τ : GraphType} (A₁ A₂ : LabelledAssn τ)
    (φ : LabelledLimitingGraph τ) : (A₁.iff A₂).eval φ = Bool.true ↔ A₁.eval φ = A₂.eval φ := by
  rw [LabelledAssn.iff_def, LabelledAssn.eval_and, Bool.and_eq_true,
    LabelledAssn.eval_imp_eq_true, LabelledAssn.eval_imp_eq_true]
  cases A₁.eval φ <;> cases A₂.eval φ <;> simp
@[simp] lemma LabelledAssn.eval_eq_eq_true {τ : GraphType} (E₁ E₂ : LabelledExpr τ)
    (φ : LabelledLimitingGraph τ) :
    (LabelledAssn.eq E₁ E₂).eval φ = Bool.true ↔ E₁.eval φ = E₂.eval φ := by
  rw [LabelledAssn.eq_def, LabelledAssn.eval_and, Bool.and_eq_true, LabelledAssn.eval_ge_eq_true,
    LabelledAssn.eval_ge_eq_true, le_antisymm_iff, and_comm]
@[simp] lemma LabelledAssn.eval_lt_eq_true {τ : GraphType} (E₁ E₂ : LabelledExpr τ)
    (φ : LabelledLimitingGraph τ) :
    (LabelledAssn.lt E₁ E₂).eval φ = Bool.true ↔ E₁.eval φ < E₂.eval φ := by
  rw [LabelledAssn.lt_def, LabelledAssn.eval_not, Bool.not_eq_true',
    ← Bool.not_eq_true, LabelledAssn.eval_ge_eq_true, not_le]
@[simp] lemma LabelledAssn.eval_le_eq_true {τ : GraphType} (E₁ E₂ : LabelledExpr τ)
    (φ : LabelledLimitingGraph τ) :
    (LabelledAssn.le E₁ E₂).eval φ = Bool.true ↔ E₁.eval φ ≤ E₂.eval φ := by
  rw [LabelledAssn.le_def, LabelledAssn.eval_ge_eq_true]
@[simp] lemma LabelledAssn.eval_gt_eq_true {τ : GraphType} (E₁ E₂ : LabelledExpr τ)
    (φ : LabelledLimitingGraph τ) :
    (LabelledAssn.gt E₁ E₂).eval φ = Bool.true ↔ E₂.eval φ < E₁.eval φ := by
  rw [LabelledAssn.gt_def, LabelledAssn.eval_lt_eq_true]

/-- Validity of an assertion $A^\tau \in \mathsf{Assn}^\tau$ across all $\phi \in \Phi^\tau$. -/
def LabelledAssn.Valid {τ : GraphType} (A : LabelledAssn τ) : Prop :=
  ∀ φ : LabelledLimitingGraph τ, A.eval φ = Bool.true
lemma LabelledAssn.valid_def {τ : GraphType} (A : LabelledAssn τ) :
    A.Valid ↔ ∀ φ : LabelledLimitingGraph τ, A.eval φ = Bool.true := by rfl

@[simp] lemma LabelledAssn.valid_true (τ : GraphType) :
    (LabelledAssn.true : LabelledAssn τ).Valid := fun _ ↦ rfl
@[simp] lemma LabelledAssn.valid_ge_iff {τ : GraphType} (E₁ E₂ : LabelledExpr τ) :
    (LabelledAssn.ge E₁ E₂).Valid ↔ ∀ φ : LabelledLimitingGraph τ, E₂.eval φ ≤ E₁.eval φ := by
  simp [LabelledAssn.valid_def]
@[simp] lemma LabelledAssn.valid_le_iff {τ : GraphType} (E₁ E₂ : LabelledExpr τ) :
    (LabelledAssn.le E₁ E₂).Valid ↔ ∀ φ : LabelledLimitingGraph τ, E₁.eval φ ≤ E₂.eval φ := by
  simp [LabelledAssn.valid_def]
@[simp] lemma LabelledAssn.valid_eq_iff {τ : GraphType} (E₁ E₂ : LabelledExpr τ) :
    (LabelledAssn.eq E₁ E₂).Valid ↔ ∀ φ : LabelledLimitingGraph τ, E₁.eval φ = E₂.eval φ := by
  simp [LabelledAssn.valid_def]
@[simp] lemma LabelledAssn.valid_lt_iff {τ : GraphType} (E₁ E₂ : LabelledExpr τ) :
    (LabelledAssn.lt E₁ E₂).Valid ↔ ∀ φ : LabelledLimitingGraph τ, E₁.eval φ < E₂.eval φ := by
  simp [LabelledAssn.valid_def]
@[simp] lemma LabelledAssn.valid_gt_iff {τ : GraphType} (E₁ E₂ : LabelledExpr τ) :
    (LabelledAssn.gt E₁ E₂).Valid ↔ ∀ φ : LabelledLimitingGraph τ, E₂.eval φ < E₁.eval φ := by
  simp [LabelledAssn.valid_def]
@[simp] lemma LabelledAssn.valid_and_iff {τ : GraphType} (A₁ A₂ : LabelledAssn τ) :
    (A₁.and A₂).Valid ↔ A₁.Valid ∧ A₂.Valid := by simp [LabelledAssn.valid_def, forall_and]
@[simp] lemma LabelledAssn.valid_imp_iff {τ : GraphType} (A₁ A₂ : LabelledAssn τ) :
    (A₁.imp A₂).Valid ↔
      ∀ φ : LabelledLimitingGraph τ, A₁.eval φ = Bool.true → A₂.eval φ = Bool.true := by
  simp [LabelledAssn.valid_def]
@[simp] lemma LabelledAssn.valid_iff_iff {τ : GraphType} (A₁ A₂ : LabelledAssn τ) :
    (A₁.iff A₂).Valid ↔ ∀ φ : LabelledLimitingGraph τ, A₁.eval φ = A₂.eval φ := by
  simp [LabelledAssn.valid_def]

/-! ### 5. Labelled algebraic/Boolean laws, complete sets, Corollary 5.1, and Lemma 5.2 -/

theorem valid_labelled_add_comm {τ : GraphType} (E₁ E₂ : LabelledExpr τ) :
    (LabelledAssn.eq (E₁.add E₂) (E₂.add E₁)).Valid := by simp [add_comm]
theorem valid_labelled_add_assoc {τ : GraphType} (E₁ E₂ E₃ : LabelledExpr τ) :
    (LabelledAssn.eq ((E₁.add E₂).add E₃) (E₁.add (E₂.add E₃))).Valid := by simp [add_assoc]
theorem valid_labelled_zero_add {τ : GraphType} (E : LabelledExpr τ) :
    (LabelledAssn.eq (LabelledExpr.zero.add E) E).Valid := by simp
theorem valid_labelled_add_neg {τ : GraphType} (E : LabelledExpr τ) :
    (LabelledAssn.eq (E.add E.neg) LabelledExpr.zero).Valid := by simp
theorem valid_labelled_mul_comm {τ : GraphType} (E₁ E₂ : LabelledExpr τ) :
    (LabelledAssn.eq (E₁.mul E₂) (E₂.mul E₁)).Valid := by simp [mul_comm]
theorem valid_labelled_mul_assoc {τ : GraphType} (E₁ E₂ E₃ : LabelledExpr τ) :
    (LabelledAssn.eq ((E₁.mul E₂).mul E₃) (E₁.mul (E₂.mul E₃))).Valid := by simp [mul_assoc]
theorem valid_labelled_one_mul {τ : GraphType} (E : LabelledExpr τ) :
    (LabelledAssn.eq (LabelledExpr.one.mul E) E).Valid := by simp
theorem valid_labelled_left_distrib {τ : GraphType} (E₁ E₂ E₃ : LabelledExpr τ) :
    (LabelledAssn.eq (E₁.mul (E₂.add E₃)) ((E₁.mul E₂).add (E₁.mul E₃))).Valid := by simp [mul_add]
theorem valid_labelled_smul_add {τ : GraphType} (r : ℝ) (E₁ E₂ : LabelledExpr τ) :
    (LabelledAssn.eq (.smul r (E₁.add E₂))
      ((LabelledExpr.smul r E₁).add (.smul r E₂))).Valid := by simp [mul_add]
theorem valid_labelled_mul_smul {τ : GraphType} (r s : ℝ) (E : LabelledExpr τ) :
    (LabelledAssn.eq (.smul (r * s) E) (.smul r (.smul s E))).Valid := by simp [mul_assoc]
theorem valid_labelled_sub_sq {τ : GraphType} (E₁ E₂ : LabelledExpr τ) :
    (LabelledAssn.eq ((E₁.sub E₂).mul (E₁.sub E₂))
      (((E₁.mul E₁).sub (LabelledExpr.smul 2 (E₁.mul E₂))).add (E₂.mul E₂))).Valid := by
  rw [LabelledAssn.valid_eq_iff]; intro φ; simp; ring
theorem valid_labelled_ge_refl {τ : GraphType} (E : LabelledExpr τ) :
    (LabelledAssn.ge E E).Valid := by simp
theorem valid_labelled_ge_trans {τ : GraphType} (E₁ E₂ E₃ : LabelledExpr τ) :
    ((LabelledAssn.and (.ge E₁ E₂) (.ge E₂ E₃)).imp (.ge E₁ E₃)).Valid := by
  rw [LabelledAssn.valid_imp_iff]; intro φ h
  rw [LabelledAssn.eval_and, Bool.and_eq_true, LabelledAssn.eval_ge_eq_true,
    LabelledAssn.eval_ge_eq_true] at h
  exact (LabelledAssn.eval_ge_eq_true _ _ _).mpr (le_trans h.2 h.1)
theorem valid_labelled_add_ge_add {τ : GraphType} (E₁ E₂ E₃ : LabelledExpr τ) :
    ((LabelledAssn.ge E₁ E₂).imp (.ge (E₁.add E₃) (E₂.add E₃))).Valid := by
  rw [LabelledAssn.valid_imp_iff]; intro φ h
  rw [LabelledAssn.eval_ge_eq_true] at h ⊢; simp [h]
theorem valid_labelled_mul_self_ge_zero {τ : GraphType} (E : LabelledExpr τ) :
    (LabelledAssn.ge (E.mul E) LabelledExpr.zero).Valid := by simp [mul_self_nonneg]
theorem valid_labelled_bool_not_not {τ : GraphType} (A : LabelledAssn τ) :
    (A.not.not.iff A).Valid := by simp
theorem valid_labelled_bool_de_morgan_or {τ : GraphType} (A₁ A₂ : LabelledAssn τ) :
    ((A₁.or A₂).not.iff (A₁.not.and A₂.not)).Valid := by
  rw [LabelledAssn.valid_iff_iff]; intro φ
  simp only [LabelledAssn.eval_not, LabelledAssn.eval_or, LabelledAssn.eval_and]
  cases A₁.eval φ <;> cases A₂.eval φ <;> rfl
theorem valid_labelled_modus_ponens {τ : GraphType} {A₁ A₂ : LabelledAssn τ}
    (h₁ : A₁.Valid) (h₁₂ : (A₁.imp A₂).Valid) : A₂.Valid :=
  fun φ ↦ (LabelledAssn.valid_imp_iff A₁ A₂).mp h₁₂ φ (h₁ φ)

/-- Labelled isomorphism invariance: if $H^\tau \simeq_\tau H'^\tau$, then $H^\tau = H'^\tau$ is
valid. -/
theorem valid_labelled_eq_of_isIso {τ : GraphType} {H H' : LabelledGraph τ} (h : H.IsIso H') :
    (LabelledAssn.eq (.graph H) (.graph H')).Valid := by
  simp only [LabelledAssn.valid_eq_iff, LabelledExpr.eval_graph]; exact fun φ ↦ φ.eval_congr h

/-- Labelled density bounds: $1^\tau \geq H^\tau \land H^\tau \geq 0^\tau$ is valid for every
$H^\tau \in \mathcal{G}^\tau$. -/
theorem valid_labelled_one_ge_and_ge_zero {τ : GraphType} (H : LabelledGraph τ) :
    (LabelledAssn.and (.ge .one (.graph H)) (.ge (.graph H) .zero)).Valid := by
  simp [LabelledLimitingGraph.le_one, LabelledLimitingGraph.nonneg]

/-- A finite set $\mathcal{H}^\tau_V$ of $\tau$-labelled graphs on vertex set $V$ is complete if
every $\tau$-labelled graph on $V$ is $\tau$-isomorphic to a unique element of $\mathcal{H}^\tau_V$.
-/
def IsCompleteLabelledGraphSet (τ : GraphType) (V : Finset ℕ)
    (𝓗 : Finset (LabelledGraph τ)) : Prop :=
  (∀ H ∈ 𝓗, H.verts = V) ∧ ∀ G : LabelledGraph τ, G.verts = V → ∃! H, H ∈ 𝓗 ∧ G.IsIso H

private def labelledGraphOfFinFlag {τ : GraphType} {n : ℕ} {V : Finset ℕ}
    (e : Fin (τ.size + n) ≃ ↥V) (F : FlagAlgebra.Flag τ.finGraph (Fin (τ.size + n))) :
    LabelledGraph τ where
  base := ⟨V, F.graph.comap e.symm⟩
  theta := (finEquivNatIcc τ.size).symm.toEmbedding.trans (F.embed.trans e.toEmbedding)
  map_adj_iff i j := by
    change F.graph.Adj (e.symm (e (F.embed ((finEquivNatIcc τ.size).symm i))))
      (e.symm (e (F.embed ((finEquivNatIcc τ.size).symm j)))) ↔ τ.graph.Adj i j
    simp only [Equiv.symm_apply_apply, F.map_adj_iff, GraphType.finGraph_adj,
      Equiv.apply_symm_apply]

private lemma labelledGraphOfFinFlag_verts {τ : GraphType} {n : ℕ} {V : Finset ℕ}
    (e : Fin (τ.size + n) ≃ ↥V) (F : FlagAlgebra.Flag τ.finGraph (Fin (τ.size + n))) :
    (labelledGraphOfFinFlag e F).verts = V := rfl

private lemma labelledGraphOfFinFlag_toFlag_isIso {τ : GraphType} {n : ℕ} {V : Finset ℕ}
    (e : Fin (τ.size + n) ≃ ↥V) (F : FlagAlgebra.Flag τ.finGraph (Fin (τ.size + n))) :
    (labelledGraphOfFinFlag e F).toFlag.IsIso F :=
  ⟨⟨⟨e.symm, fun {_ _} ↦ Iff.rfl⟩, fun i ↦ by
    change e.symm (e (F.embed ((finEquivNatIcc τ.size).symm (finEquivNatIcc τ.size i)))) =
      F.embed i
    simp⟩⟩

/-- Existence of a complete finite set of $\tau$-labelled graphs on any finite $V \subseteq
\mathbb{N}$. -/
theorem exists_completeLabelledGraphSet (τ : GraphType) (V : Finset ℕ) :
    ∃ 𝓗 : Finset (LabelledGraph τ), IsCompleteLabelledGraphSet τ V 𝓗 := by
  classical
  by_cases hVk : τ.size ≤ V.card
  · let n := V.card - τ.size
    have hcard : Fintype.card ↥V = τ.size + n := by rw [Fintype.card_coe]; omega
    let e : Fin (τ.size + n) ≃ ↥V := (Fintype.equivFinOfCardEq hcard).symm
    let emb : FlagAlgebra.FlagClass τ.finGraph n ↪ LabelledGraph τ :=
      ⟨fun c ↦ labelledGraphOfFinFlag e c.out, fun c₁ c₂ h ↦ by
        have hEq : labelledGraphOfFinFlag e c₁.out = labelledGraphOfFinFlag e c₂.out := h
        have hiso1 := labelledGraphOfFinFlag_toFlag_isIso e c₁.out
        rw [hEq] at hiso1
        simpa using FlagAlgebra.FlagClass.sound
          (hiso1.symm.trans (labelledGraphOfFinFlag_toFlag_isIso e c₂.out))⟩
    refine ⟨Finset.univ.map emb, fun H hH ↦ ?_, fun G hGV ↦ ?_⟩
    · rcases Finset.mem_map.mp hH with ⟨c, _, rfl⟩; exact labelledGraphOfFinFlag_verts e c.out
    · have hGcard : Fintype.card ↥G.base.verts = τ.size + n := by
        rw [Fintype.card_coe, ← LabelledGraph.verts_def, hGV]; omega
      let cG : FlagAlgebra.FlagClass τ.finGraph n := G.toFlag.toFlagClass hGcard
      refine ⟨emb cG, ⟨Finset.mem_map_of_mem emb (Finset.mem_univ cG), ?_⟩, fun H ⟨hH, hGH⟩ ↦ ?_⟩
      · rw [LabelledGraph.isIso_iff_toFlag_isIso]
        exact ((G.toFlag.toFlagClass_eq_mk_iff hGcard cG.out).mp (by simp [cG])).trans
          (labelledGraphOfFinFlag_toFlag_isIso e cG.out).symm
      · rcases Finset.mem_map.mp hH with ⟨c, _, rfl⟩; congr 1
        have h1 := ((LabelledGraph.isIso_iff_toFlag_isIso _ _).mp hGH).trans
          (labelledGraphOfFinFlag_toFlag_isIso e c.out)
        simpa using ((G.toFlag.toFlagClass_eq_mk_iff hGcard c.out).mpr h1).symm
  · refine ⟨∅, fun _ h ↦ (Finset.notMem_empty _ h).elim, fun G hGV ↦ ?_⟩
    have := G.le_order
    rw [LabelledGraph.order_def, NatGraph.order_def, ← LabelledGraph.verts_def, hGV] at this
    exact absurd this hVk

private lemma completeSet_card_verts {τ : GraphType} {V : Finset ℕ} (hVk : τ.size ≤ V.card)
    {𝓗 : Finset (LabelledGraph τ)} (h𝓗 : IsCompleteLabelledGraphSet τ V 𝓗) (H : ↥𝓗) :
    Fintype.card ↥H.1.base.verts = τ.size + (V.card - τ.size) := by
  rw [Fintype.card_coe, ← LabelledGraph.verts_def, h𝓗.1 H.1 H.2]; omega

private noncomputable def completeSetEquivFlagClass {τ : GraphType} {V : Finset ℕ}
    (hVk : τ.size ≤ V.card) {𝓗 : Finset (LabelledGraph τ)}
    (h𝓗 : IsCompleteLabelledGraphSet τ V 𝓗) :
    ↥𝓗 ≃ FlagAlgebra.FlagClass τ.finGraph (V.card - τ.size) :=
  Equiv.ofBijective (fun H : ↥𝓗 ↦ H.1.toFlag.toFlagClass (completeSet_card_verts hVk h𝓗 H))
    ⟨fun H₁ H₂ hEq ↦ by
      have hc₁ := completeSet_card_verts hVk h𝓗 H₁
      have hc₂ := completeSet_card_verts hVk h𝓗 H₂
      let c := H₂.1.toFlag.toFlagClass hc₂
      have hiso : H₁.1.IsIso H₂.1 := (LabelledGraph.isIso_iff_toFlag_isIso _ _).mpr
        (((H₁.1.toFlag.toFlagClass_eq_mk_iff hc₁ c.out).mp (by simpa [c] using hEq)).trans
          ((H₂.1.toFlag.toFlagClass_eq_mk_iff hc₂ c.out).mp (by simp [c])).symm)
      obtain ⟨_, _, huniq⟩ := h𝓗.2 H₁.1 (h𝓗.1 H₁.1 H₁.2)
      exact Subtype.ext ((huniq H₁.1 ⟨H₁.2, .refl H₁.1⟩).trans (huniq H₂.1 ⟨H₂.2, hiso⟩).symm),
     fun c ↦ by
      have hcard : Fintype.card ↥V = τ.size + (V.card - τ.size) := by rw [Fintype.card_coe]; omega
      let e : Fin (τ.size + (V.card - τ.size)) ≃ ↥V := (Fintype.equivFinOfCardEq hcard).symm
      obtain ⟨H, ⟨hHmem, hGH⟩, -⟩ :=
        h𝓗.2 (labelledGraphOfFinFlag e c.out) (labelledGraphOfFinFlag_verts e c.out)
      refine ⟨⟨H, hHmem⟩, ?_⟩
      simpa using (H.toFlag.toFlagClass_eq_mk_iff (completeSet_card_verts hVk h𝓗 ⟨H, hHmem⟩)
        c.out).mpr (((LabelledGraph.isIso_iff_toFlag_isIso _ _).mp hGH.symm).trans
          (labelledGraphOfFinFlag_toFlag_isIso e c.out))⟩

private lemma completeSetEquivFlagClass_apply {τ : GraphType} {V : Finset ℕ}
    (hVk : τ.size ≤ V.card) {𝓗 : Finset (LabelledGraph τ)}
    (h𝓗 : IsCompleteLabelledGraphSet τ V 𝓗) (H : ↥𝓗) :
    completeSetEquivFlagClass hVk h𝓗 H =
      H.1.toFlag.toFlagClass (completeSet_card_verts hVk h𝓗 H) := Equiv.ofBijective_apply _ _ H

private lemma toFlagClass_density_eq_labelledDensity {τ : GraphType} {n₁ n₂ : ℕ}
    (F G : LabelledGraph τ) (hF : Fintype.card ↥F.base.verts = τ.size + n₁)
    (hG : Fintype.card ↥G.base.verts = τ.size + n₂) :
    (F.toFlag.toFlagClass hF).density (G.toFlag.toFlagClass hG) = labelledDensity F G := by
  rw [FlagAlgebra.Flag.toFlagClass_def, FlagAlgebra.Flag.toFlagClass_def,
    FlagAlgebra.FlagClass.density_mk, labelledDensity_def]
  exact FlagAlgebra.subflagDensity_congr (F.toFlag.isIso_mapEquiv _).symm
    (G.toFlag.isIso_mapEquiv _).symm

private lemma toFlagClass_pairDensity_eq_labelled {τ : GraphType} {n₁ n₂ m : ℕ}
    (F₁ F₂ G : LabelledGraph τ) (h₁ : Fintype.card ↥F₁.base.verts = τ.size + n₁)
    (h₂ : Fintype.card ↥F₂.base.verts = τ.size + n₂)
    (hG : Fintype.card ↥G.base.verts = τ.size + m) :
    (F₁.toFlag.toFlagClass h₁).pairDensity (F₂.toFlag.toFlagClass h₂)
        (G.toFlag.toFlagClass hG) = FlagAlgebra.pairDensity F₁.toFlag F₂.toFlag G.toFlag := by
  rw [FlagAlgebra.Flag.toFlagClass_def, FlagAlgebra.Flag.toFlagClass_def,
    FlagAlgebra.Flag.toFlagClass_def, FlagAlgebra.FlagClass.pairDensity_mk]
  exact FlagAlgebra.pairDensity_congr (F₁.toFlag.isIso_mapEquiv _).symm
    (F₂.toFlag.isIso_mapEquiv _).symm (G.toFlag.isIso_mapEquiv _).symm

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Labelled partition of unity: for $|V| \geq k$ and a complete set $\mathcal{H}^\tau_V$,
$\sum_{H^\tau \in \mathcal{H}^\tau_V} H^\tau = 1^\tau$ is valid. -/
theorem valid_labelled_sum_eq_one {τ : GraphType} {V : Finset ℕ} (hVk : τ.size ≤ V.card)
    {𝓗 : Finset (LabelledGraph τ)} (h𝓗 : IsCompleteLabelledGraphSet τ V 𝓗) :
    (LabelledAssn.eq (LabelledExpr.finsetSum 𝓗 LabelledExpr.graph) LabelledExpr.one).Valid := by
  rw [LabelledAssn.valid_eq_iff]; intro φ
  simp only [LabelledExpr.eval_finsetSum, LabelledExpr.eval_graph, LabelledExpr.eval_one]
  obtain ⟨G, hconv, hlim⟩ := φ.exists_convergent_seq
  have hev : (fun n ↦ ∑ H ∈ 𝓗, labelledDensity H (G n)) =ᶠ[atTop] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop V.card] with n hn
    have hGn : V.card ≤ (G n).order := le_trans hn (hconv.1.id_le_order n)
    have hcG : Fintype.card ↥(G n).base.verts = τ.size + ((G n).order - τ.size) := by
      rw [card_base_verts]; have := (G n).le_order; omega
    let gCls := (G n).toFlag.toFlagClass hcG
    let eqv := completeSetEquivFlagClass hVk h𝓗
    rw [← Finset.sum_attach 𝓗, ← Finset.univ_eq_attach]
    have hterm : ∀ H : ↥𝓗, labelledDensity H.1 (G n) = (eqv H).density gCls := fun H ↦ by
      rw [completeSetEquivFlagClass_apply hVk h𝓗 H]
      exact (toFlagClass_density_eq_labelledDensity H.1 (G n) _ hcG).symm
    simp_rw [hterm]
    rw [Equiv.sum_comp eqv (fun c ↦ c.density gCls)]
    exact FlagAlgebra.FlagClass.sum_density_eq_one gCls (by omega)
  exact tendsto_nhds_unique (tendsto_sum_finset 𝓗 fun H _ ↦ hlim H)
    (tendsto_const_nhds.congr' hev.symm)

/-- Labelled decomposition: for a complete set $\mathcal{H}^\tau_V$ and $v(H^\tau) \leq |V|$,
$H^\tau = \sum_{H'^\tau \in \mathcal{H}^\tau_V} p_\tau(H^\tau, H'^\tau) \cdot H'^\tau$ is valid. -/
theorem valid_labelled_decomposition {τ : GraphType} {V : Finset ℕ}
    {𝓗 : Finset (LabelledGraph τ)} (h𝓗 : IsCompleteLabelledGraphSet τ V 𝓗)
    {H : LabelledGraph τ} (hH : H.order ≤ V.card) :
    (LabelledAssn.eq (.graph H)
      (.finsetSum 𝓗 fun H' ↦ .smul (labelledDensity H H') (.graph H'))).Valid := by
  have hVk : τ.size ≤ V.card := le_trans H.le_order hH
  rw [LabelledAssn.valid_eq_iff]; intro φ
  simp only [LabelledExpr.eval_graph, LabelledExpr.eval_finsetSum, LabelledExpr.eval_smul]
  obtain ⟨G, hconv, hlim⟩ := φ.exists_convergent_seq
  have hrhs := tendsto_sum_finset 𝓗 fun H' _ ↦ (hlim H').const_mul (labelledDensity H H')
  have hev : (fun n ↦ labelledDensity H (G n)) =ᶠ[atTop]
      fun n ↦ ∑ H' ∈ 𝓗, labelledDensity H H' * labelledDensity H' (G n) := by
    filter_upwards [Filter.eventually_ge_atTop V.card] with n hn
    have hGn : V.card ≤ (G n).order := le_trans hn (hconv.1.id_le_order n)
    have hcH : Fintype.card ↥H.base.verts = τ.size + (H.order - τ.size) := by
      rw [card_base_verts]; have := H.le_order; omega
    have hcG : Fintype.card ↥(G n).base.verts = τ.size + ((G n).order - τ.size) := by
      rw [card_base_verts]; have := (G n).le_order; omega
    let hCls := H.toFlag.toFlagClass hcH
    let gCls := (G n).toFlag.toFlagClass hcG
    let eqv := completeSetEquivFlagClass hVk h𝓗
    rw [← toFlagClass_density_eq_labelledDensity H (G n) hcH hcG,
      FlagAlgebra.FlagClass.density_eq_sum_mul hCls gCls
        (n₂ := V.card - τ.size) (by omega) (by omega),
      ← Equiv.sum_comp eqv (fun c ↦ hCls.density c * c.density gCls),
      Finset.univ_eq_attach, ← Finset.sum_attach 𝓗]
    refine Finset.sum_congr rfl fun H' _ ↦ ?_
    change (H.toFlag.toFlagClass hcH).density (eqv H') *
      (eqv H').density ((G n).toFlag.toFlagClass hcG) = _
    rw [completeSetEquivFlagClass_apply hVk h𝓗 H',
      toFlagClass_density_eq_labelledDensity H H'.1 hcH _,
      toFlagClass_density_eq_labelledDensity H'.1 (G n) _ hcG]
  exact tendsto_nhds_unique (hlim H) (hrhs.congr' hev.symm)

/-- **Sum-of-squares validity in $\mathsf{Expr}^\tau$**: for any finite family $(E_i^\tau)_{i \in
s}$, $(\sum_{i \in s} E_i^\tau \cdot E_i^\tau) \geq 0^\tau$ is valid. -/
theorem valid_labelled_sum_of_squares {τ : GraphType} {ι : Type*} (s : Finset ι)
    (E : ι → LabelledExpr τ) :
    (LabelledAssn.ge (.finsetSum s fun i ↦ .mul (E i) (E i)) .zero).Valid := by
  simp only [LabelledAssn.valid_ge_iff, LabelledExpr.eval_zero, LabelledExpr.eval_finsetSum,
    LabelledExpr.eval_mul]
  exact fun φ ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((E i).eval φ)

theorem valid_labelled_sum_of_squares_natIcc {τ : GraphType} (m : ℕ) (E : ℕ → LabelledExpr τ) :
    (LabelledAssn.ge (.finsetSum (natIcc m) fun i ↦ .mul (E i) (E i)) .zero).Valid :=
  valid_labelled_sum_of_squares (natIcc m) E

/-- Disjoint-pair induced subgraph density $r_{(H, \theta)}$ of $(H_1^\tau, H_2^\tau)$ inside
$H^\tau$, defined on canonical `FlagAlgebra.pairDensity`. -/
noncomputable def labelledDisjointPairDensity {τ : GraphType} (H₁ H₂ H : LabelledGraph τ) : ℝ :=
  FlagAlgebra.pairDensity H₁.toFlag H₂.toFlag H.toFlag

lemma labelledDisjointPairDensity_def {τ : GraphType} (H₁ H₂ H : LabelledGraph τ) :
    labelledDisjointPairDensity H₁ H₂ H =
      FlagAlgebra.pairDensity H₁.toFlag H₂.toFlag H.toFlag := by rfl
lemma labelledDisjointPairDensity_nonneg {τ : GraphType} (H₁ H₂ H : LabelledGraph τ) :
    0 ≤ labelledDisjointPairDensity H₁ H₂ H :=
  FlagAlgebra.pairDensity_nonneg H₁.toFlag H₂.toFlag H.toFlag
lemma labelledDisjointPairDensity_le_one {τ : GraphType} (H₁ H₂ H : LabelledGraph τ) :
    labelledDisjointPairDensity H₁ H₂ H ≤ 1 :=
  FlagAlgebra.pairDensity_le_one H₁.toFlag H₂.toFlag H.toFlag
lemma labelledDisjointPairDensity_comm {τ : GraphType} (H₁ H₂ H : LabelledGraph τ) :
    labelledDisjointPairDensity H₁ H₂ H = labelledDisjointPairDensity H₂ H₁ H :=
  FlagAlgebra.pairDensity_comm H₁.toFlag H₂.toFlag H.toFlag
lemma labelledDisjointPairDensity_congr {τ : GraphType} {H₁ H₁' H₂ H₂' H H' : LabelledGraph τ}
    (h₁ : H₁.IsIso H₁') (h₂ : H₂.IsIso H₂') (hH : H.IsIso H') :
    labelledDisjointPairDensity H₁ H₂ H = labelledDisjointPairDensity H₁' H₂' H' :=
  FlagAlgebra.pairDensity_congr ((LabelledGraph.isIso_iff_toFlag_isIso _ _).mp h₁)
    ((LabelledGraph.isIso_iff_toFlag_isIso _ _).mp h₂)
    ((LabelledGraph.isIso_iff_toFlag_isIso _ _).mp hH)

/-- Explicit uniform probability formula for $r_{(H, \theta)}$ over uniformly random disjoint
subsets $(U_1, U_2)$ of $V(H^\tau) \setminus \theta([k])$ of sizes $v(H_1^\tau) - k$ and
$v(H_2^\tau) - k$. -/
theorem labelledDisjointPairDensity_eq_prob {τ : GraphType} (H₁ H₂ H : LabelledGraph τ)
    [DecidablePred fun p : { p // p ∈ FlagAlgebra.disjointPairs H.unlabelledVerts
          (H₁.order - τ.size) (H₂.order - τ.size) } ↦
      (H.induce p.1.1 (FlagAlgebra.mem_disjointPairs.mp p.2).1).IsIso H₁ ∧
        (H.induce p.1.2 (FlagAlgebra.mem_disjointPairs.mp p.2).2.2.1).IsIso H₂] :
    labelledDisjointPairDensity H₁ H₂ H =
      ((((FlagAlgebra.disjointPairs H.unlabelledVerts
            (H₁.order - τ.size) (H₂.order - τ.size)).attach.filter fun p ↦
          (H.induce p.1.1 (FlagAlgebra.mem_disjointPairs.mp p.2).1).IsIso H₁ ∧
            (H.induce p.1.2 (FlagAlgebra.mem_disjointPairs.mp p.2).2.2.1).IsIso H₂).card : ℝ) /
        ((FlagAlgebra.disjointPairs H.unlabelledVerts
          (H₁.order - τ.size) (H₂.order - τ.size)).card : ℝ)) := by
  classical
  rw [labelledDisjointPairDensity_def, FlagAlgebra.pairDensity_def,
    FlagAlgebra.card_disjointPairs, H.card_unlabelledVerts,
    card_base_verts H₁, card_base_verts H₂, card_base_verts H]
  congr 1; norm_cast
  rw [FlagAlgebra.pairCount_def, card_base_verts H₁, card_base_verts H₂]
  let emb : ↥H.base.verts ↪ ℕ := Function.Embedding.subtype _
  refine Finset.card_bij
    (fun p hp ↦ ⟨(p.1.map emb, p.2.map emb), by
      have hdp := FlagAlgebra.mem_disjointPairs.mp (Finset.mem_filter.mp hp).1
      exact FlagAlgebra.mem_disjointPairs.mpr
        ⟨map_subset_unlabelledVerts hdp.1, by simp [hdp.2.1],
         map_subset_unlabelledVerts hdp.2.2.1, by simp [hdp.2.2.2.1],
         FlagAlgebra.disjoint_map_embedding emb hdp.2.2.2.2⟩⟩)
    (fun ⟨W₁, W₂⟩ hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hdp, hm₁, hm₂⟩
      have hd := FlagAlgebra.mem_disjointPairs.mp hdp
      exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
        (matches_toFlag_iff_induce_isIso H₁ H hd.1).mp hm₁,
        (matches_toFlag_iff_induce_isIso H₂ H hd.2.2.1).mp hm₂⟩)
    (fun _ _ _ _ hEq ↦ by
      have hv := congrArg Subtype.val hEq
      exact Prod.ext (Finset.map_injective emb (congrArg Prod.fst hv))
        (Finset.map_injective emb (congrArg Prod.snd hv)))
    fun ⟨⟨U₁, U₂⟩, hp⟩ hpfilt ↦ by
      have hdp := FlagAlgebra.mem_disjointPairs.mp hp
      have hWdisj : Disjoint (liftUnlabelled H U₁) (liftUnlabelled H U₂) :=
        Finset.disjoint_left.mpr fun _ hy₁ hy₂ ↦ Finset.disjoint_left.mp hdp.2.2.2.2
          ((Finset.mem_filter.mp hy₁).2) ((Finset.mem_filter.mp hy₂).2)
      refine ⟨(liftUnlabelled H U₁, liftUnlabelled H U₂), Finset.mem_filter.mpr
        ⟨FlagAlgebra.mem_disjointPairs.mpr ⟨liftUnlabelled_subset hdp.1,
          (liftUnlabelled_card hdp.1).trans hdp.2.1, liftUnlabelled_subset hdp.2.2.1,
          (liftUnlabelled_card hdp.2.2.1).trans hdp.2.2.2.1, hWdisj⟩, ?_, ?_⟩,
        Subtype.ext (Prod.ext (liftUnlabelled_map hdp.1) (liftUnlabelled_map hdp.2.2.1))⟩
      · rw [matches_toFlag_iff_induce_isIso H₁ H (liftUnlabelled_subset hdp.1)]
        convert (Finset.mem_filter.mp hpfilt).2.1 using 2; exact liftUnlabelled_map hdp.1
      · rw [matches_toFlag_iff_induce_isIso H₂ H (liftUnlabelled_subset hdp.2.2.1)]
        convert (Finset.mem_filter.mp hpfilt).2.2 using 2; exact liftUnlabelled_map hdp.2.2.1

/-- Elimination of $1^\tau$: the equation $1^\tau = (\tau, \mathrm{id}_{[k]})$ is valid. -/
theorem valid_labelled_one_eq_id (τ : GraphType) :
    (LabelledAssn.eq .one (.graph (idLabelledGraph τ))).Valid := by simp

private lemma tendsto_choose_sub_div_choose (n₁ n₂ : ℕ) :
    Tendsto (fun m : ℕ ↦ ((m - n₁).choose n₂ : ℝ) / (m.choose n₂ : ℝ)) atTop (𝓝 1) := by
  induction n₂ with
  | zero => simp
  | succ k ih =>
    have hfac : Tendsto (fun m : ℕ ↦ 1 - (n₁ : ℝ) / ((m - k : ℕ) : ℝ)) atTop (𝓝 1) := by
      have hcast : Tendsto (fun m : ℕ ↦ ((m - k : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_atTop.mpr fun b ↦ by
          filter_upwards [Filter.eventually_ge_atTop (b + k)] with m hm; omega)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop hcast)
    have hprod : Tendsto (fun m : ℕ ↦
        (((m - n₁).choose k : ℝ) / (m.choose k : ℝ)) *
          (1 - (n₁ : ℝ) / ((m - k : ℕ) : ℝ))) atTop (𝓝 1) := by simpa using ih.mul hfac
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (n₁ + k + 1)] with m hm
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have hmk : ((m - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hck : (m.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hnum : (((m - n₁).choose (k + 1) : ℝ) * (k + 1 : ℝ)) =
        ((m - n₁).choose k : ℝ) * (((m - n₁ - k : ℕ) : ℝ)) := by
      exact_mod_cast Nat.choose_succ_right_eq (m - n₁) k
    have hden : ((m.choose (k + 1) : ℝ) * (k + 1 : ℝ)) =
        (m.choose k : ℝ) * (((m - k : ℕ) : ℝ)) := by exact_mod_cast Nat.choose_succ_right_eq m k
    have hsub_eq : ((m - n₁ - k : ℕ) : ℝ) = ((m - k : ℕ) : ℝ) - (n₁ : ℝ) := by
      rw [show m - n₁ - k = (m - k) - n₁ by omega, Nat.cast_sub (by omega)]
    calc (((m - n₁).choose k : ℝ) / (m.choose k : ℝ)) * (1 - (n₁ : ℝ) / ((m - k : ℕ) : ℝ))
        = (((m - n₁).choose k : ℝ) * (((m - k : ℕ) : ℝ) - (n₁ : ℝ))) /
            ((m.choose k : ℝ) * (((m - k : ℕ) : ℝ))) := by field_simp [hck, hmk]
      _ = (((m - n₁).choose (k + 1) : ℝ) * (k + 1 : ℝ)) /
            ((m.choose (k + 1) : ℝ) * (k + 1 : ℝ)) := by rw [← hsub_eq, ← hnum, ← hden]
      _ = ((m - n₁).choose (k + 1) : ℝ) / (m.choose (k + 1) : ℝ) := mul_div_mul_right _ _ hk1

private lemma tendsto_one_sub_choose_div_choose (n₁ n₂ : ℕ) :
    Tendsto (fun m : ℕ ↦ 1 - ((m - n₁).choose n₂ : ℝ) / (m.choose n₂ : ℝ)) atTop (𝓝 0) := by
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_choose_sub_div_choose n₁ n₂)

/-- **Multiplication elimination in $\mathsf{Expr}^\tau$**: for $|V| \geq k$, a complete set
$\mathcal{H}^\tau_V$ of $\tau$-labelled graphs on $V$, and $v(H_1^\tau) + v(H_2^\tau) - k \leq |V|$,
$H_1^\tau \cdot H_2^\tau = \sum_{H \in \mathcal{H}^\tau_V} r_H \cdot H$ is valid. -/
theorem valid_labelled_mul_elimination {τ : GraphType} {V : Finset ℕ}
    (hVk : τ.size ≤ V.card) {𝓗 : Finset (LabelledGraph τ)}
    (h𝓗 : IsCompleteLabelledGraphSet τ V 𝓗) {H₁ H₂ : LabelledGraph τ}
    (hord : H₁.order + H₂.order - τ.size ≤ V.card) :
    (LabelledAssn.eq (.mul (.graph H₁) (.graph H₂))
      (.finsetSum 𝓗 fun H ↦ .smul (labelledDisjointPairDensity H₁ H₂ H) (.graph H))).Valid := by
  rw [LabelledAssn.valid_eq_iff]; intro φ
  simp only [LabelledExpr.eval_mul, LabelledExpr.eval_graph, LabelledExpr.eval_finsetSum,
    LabelledExpr.eval_smul]
  obtain ⟨G, hconv, hlim⟩ := φ.exists_convergent_seq
  let n₁ := H₁.order - τ.size; let n₂ := H₂.order - τ.size
  have h1le := H₁.le_order; have h2le := H₂.le_order
  have hc₁ : Fintype.card ↥H₁.base.verts = τ.size + n₁ := by rw [card_base_verts]; omega
  have hc₂ : Fintype.card ↥H₂.base.verts = τ.size + n₂ := by rw [card_base_verts]; omega
  let f₁Cls := H₁.toFlag.toFlagClass hc₁; let f₂Cls := H₂.toFlag.toFlagClass hc₂
  let eqv := completeSetEquivFlagClass hVk h𝓗
  have hlhs := (hlim H₁).mul (hlim H₂)
  have hrhs := tendsto_sum_finset 𝓗 fun H _ ↦
    (hlim H).const_mul (labelledDisjointPairDensity H₁ H₂ H)
  have herr : Tendsto (fun n ↦ 1 - (((G n).order - τ.size - n₁).choose n₂ : ℝ) /
      (((G n).order - τ.size).choose n₂ : ℝ)) atTop (𝓝 0) :=
    (tendsto_one_sub_choose_div_choose n₁ n₂).comp <| tendsto_atTop.mpr fun b ↦ by
      filter_upwards [Filter.eventually_ge_atTop (b + τ.size)] with n hn
      have := hconv.1.id_le_order n; omega
  have hdiff_abs : ∀ᶠ n in atTop,
      |labelledDensity H₁ (G n) * labelledDensity H₂ (G n) -
        ∑ H ∈ 𝓗, labelledDisjointPairDensity H₁ H₂ H * labelledDensity H (G n)| ≤
        1 - (((G n).order - τ.size - n₁).choose n₂ : ℝ) /
          (((G n).order - τ.size).choose n₂ : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop V.card] with n hn
    have hGn : V.card ≤ (G n).order := le_trans hn (hconv.1.id_le_order n)
    have hcG : Fintype.card ↥(G n).base.verts = τ.size + ((G n).order - τ.size) := by
      rw [card_base_verts]; omega
    let gCls := (G n).toFlag.toFlagClass hcG
    have hchain : ∑ H ∈ 𝓗, labelledDisjointPairDensity H₁ H₂ H * labelledDensity H (G n) =
        f₁Cls.pairDensity f₂Cls gCls := by
      rw [FlagAlgebra.FlagClass.pairDensity_eq_sum_mul f₁Cls f₂Cls gCls
          (m₁ := V.card - τ.size) (by omega) (by omega),
        ← Equiv.sum_comp eqv (fun c ↦ f₁Cls.pairDensity f₂Cls c * c.density gCls),
        Finset.univ_eq_attach, ← Finset.sum_attach 𝓗]
      refine Finset.sum_congr rfl fun H _ ↦ ?_
      change labelledDisjointPairDensity H₁ H₂ H.1 * labelledDensity H.1 (G n) =
        (H₁.toFlag.toFlagClass hc₁).pairDensity (H₂.toFlag.toFlagClass hc₂) (eqv H) *
          (eqv H).density ((G n).toFlag.toFlagClass hcG)
      rw [completeSetEquivFlagClass_apply hVk h𝓗 H,
        toFlagClass_pairDensity_eq_labelled H₁ H₂ H.1 hc₁ hc₂ _,
        ← labelledDisjointPairDensity_def,
        toFlagClass_density_eq_labelledDensity H.1 (G n) _ hcG]
    rw [hchain, ← toFlagClass_density_eq_labelledDensity H₁ (G n) hc₁ hcG,
      ← toFlagClass_density_eq_labelledDensity H₂ (G n) hc₂ hcG]
    exact FlagAlgebra.FlagClass.abs_density_mul_sub_pairDensity_le f₁Cls f₂Cls gCls (by omega)
  have herr_neg : Tendsto (fun n ↦ -(1 - (((G n).order - τ.size - n₁).choose n₂ : ℝ) /
      (((G n).order - τ.size).choose n₂ : ℝ))) atTop (𝓝 0) := by simpa using herr.neg
  have hdiff0 := tendsto_of_tendsto_of_tendsto_of_le_of_le' herr_neg herr
    (by filter_upwards [hdiff_abs] with _ h; exact (abs_le.mp h).1)
    (by filter_upwards [hdiff_abs] with _ h; exact (abs_le.mp h).2)
  have heq := tendsto_nhds_unique (hlhs.sub hrhs) hdiff0
  linarith

end Papers.arxiv_2601_12741
