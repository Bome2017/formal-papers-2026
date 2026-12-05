module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kearney, "Information as
   Maximum-Caliber Deviation: A bridge between Integrated Information Theory and the Free Energy
   Principle", arXiv:2605.12536 (v1), https://arxiv.org/abs/2605.12536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12536.Basic
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.Statistics.Causal.DSeparation

/-!
# Bayesian Networks and Theorem 4.1 (Markov Entropy Decomposition)

Formalization of Section 4.1.1 (`4-info-dev/4_info_dev.tex`)
of `arXiv:2605.12536v1` (Dynamic Bayesian Networks are in
`Papers.arxiv_2605_12536.DynamicBayesianNetworks`, constrained MaxEnt/CMEP duality in
`Papers.arxiv_2605_12536.ConstrainedMaxEnt`, and deterministic IIT MaxCal foundations in
`Papers.arxiv_2605_12536.DeterministicMaxCal`):

1. **Primary and ancillary nodes (`4_info_dev.tex:36-40`)**:
   `IsPrimaryNode` and `IsAncillaryNode` via `Digraph.IsSource`, finite partitions
   `primaryNodes` and `ancillaryNodes`, and incoming/non-descendant parent finsets.
2. **Bayesian networks and $d$-separation**:
   `IsBayesianNetwork` via `Digraph.IsAcyclic` and conditional mutual information vanishing
   (`condMutualInfoRVReal = 0`) on non-descendants outside parents given parents, and bridge to
   Pearl's directed local Markov $d$-separation (`IsBayesianNetwork.isDSeparated_nonDescendant`).
3. **Theorem 4.1 (`\label{BNEnt}`, `4_info_dev.tex:89-112`) and witness**:
   complete proof of `bayesianNetwork_entropy_eq` decomposing $\mathcal{H}(\bm{V}) =
   \sum_{W \in \mathcal{W}} \mathcal{H}(W) + \sum_{A \in \mathcal{A}} \mathcal{H}(A \mid
   \mathcal{I}(A))$, and a nontrivial 3-node Markov chain witness
   `exists_fin_three_isBayesianNetwork` on `Fin 3 → Bool`.

## Main declarations

- `Papers.arxiv_2605_12536.IsPrimaryNode`, `Papers.arxiv_2605_12536.IsAncillaryNode`,
  `Papers.arxiv_2605_12536.primaryNodes`, `Papers.arxiv_2605_12536.ancillaryNodes`,
  `Papers.arxiv_2605_12536.parentFinset`,
  `Papers.arxiv_2605_12536.nonDescendantNonParentFinset`,
  `Papers.arxiv_2605_12536.nonDescendantOrParentFinset`.
- `Papers.arxiv_2605_12536.IsBayesianNetwork`,
  `Papers.arxiv_2605_12536.IsBayesianNetwork.isDSeparated_nonDescendant`,
  `Papers.arxiv_2605_12536.IsBayesianNetwork.condEntropyRVReal_nonDescendant_eq`,
  `Papers.arxiv_2605_12536.bayesianNetwork_entropy_eq`,
  `Papers.arxiv_2605_12536.exists_fin_three_isBayesianNetwork`.

## Source correspondence

Corresponds to Section 4.1.1 (`4-info-dev/4_info_dev.tex`)
of `arXiv:2605.12536v1`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Finset InformationTheory MeasureTheory ProbabilityTheory Relation Set

namespace Papers.arxiv_2605_12536

/-! ### 1. Section 4.1.1: Bayesian Networks, Theorem 4.1, and Dynamic Bayesian Networks -/

section BayesianNetworksSection

variable {V Ω : Type*}

/-- A node `v` in a directed graphical model `D` is *primary* if no directed edge enters `v`,
matching `Digraph.IsSource` (`4_info_dev.tex:36-40`). -/
def IsPrimaryNode (D : Digraph V) (v : V) : Prop :=
  D.IsSource v

/-- Unfolding lemma for `IsPrimaryNode`. -/
lemma isPrimaryNode_def (D : Digraph V) (v : V) :
    IsPrimaryNode D v = ∀ u : V, ¬ D.Adj u v := rfl

/-- Characterization of primary nodes via empty incoming neighborhood. -/
theorem isPrimaryNode_iff_inNeighborSet_eq_empty {D : Digraph V} {v : V} :
    IsPrimaryNode D v ↔ D.inNeighborSet v = ∅ :=
  Digraph.isSource_iff_inNeighborSet_eq_empty

/-- A node `v` in a directed graphical model `D` is *ancillary* if it is not primary, i.e., it
has at least one parent (`4_info_dev.tex:39`). -/
def IsAncillaryNode (D : Digraph V) (v : V) : Prop :=
  ¬ IsPrimaryNode D v

/-- Unfolding lemma for `IsAncillaryNode`. -/
lemma isAncillaryNode_def (D : Digraph V) (v : V) :
    IsAncillaryNode D v = ¬ D.IsSource v := rfl

/-- A node is ancillary iff it has at least one parent `u` with `D.Adj u v`. -/
theorem isAncillaryNode_iff_exists_adj {D : Digraph V} {v : V} :
    IsAncillaryNode D v ↔ ∃ u : V, D.Adj u v := by
  rw [isAncillaryNode_def, Digraph.isSource_def]
  push Not
  rfl

/-- Finite set of primary nodes $\mathcal{W} \subseteq V$ of a directed graphical model `D`. -/
def primaryNodes [Fintype V] (D : Digraph V) : Finset V :=
  by classical exact Finset.univ.filter (IsPrimaryNode D)

/-- Finite set of ancillary nodes $\mathcal{A} = V \setminus \mathcal{W}$ of a directed graphical
model `D`. -/
def ancillaryNodes [Fintype V] (D : Digraph V) : Finset V :=
  by classical exact Finset.univ.filter (IsAncillaryNode D)

@[simp]
lemma mem_primaryNodes_iff [Fintype V] {D : Digraph V} {v : V} :
    v ∈ primaryNodes D ↔ IsPrimaryNode D v := by
  classical simp [primaryNodes]

@[simp]
lemma mem_ancillaryNodes_iff [Fintype V] {D : Digraph V} {v : V} :
    v ∈ ancillaryNodes D ↔ IsAncillaryNode D v := by
  classical simp [ancillaryNodes]

theorem disjoint_primaryNodes_ancillaryNodes [Fintype V] (D : Digraph V) :
    Disjoint (primaryNodes D) (ancillaryNodes D) := by
  rw [Finset.disjoint_left]
  intro v hvW hvA
  exact (mem_ancillaryNodes_iff.mp hvA) (mem_primaryNodes_iff.mp hvW)

theorem primaryNodes_union_ancillaryNodes [Fintype V] [DecidableEq V] (D : Digraph V) :
    primaryNodes D ∪ ancillaryNodes D = Finset.univ := by
  ext v
  simp [IsAncillaryNode, em]

/-- Finite set of parents $\mathcal{I}(v) = \mathrm{inNeighborSet}(v)$ of node `v` in `D`. -/
def parentFinset [Fintype V] (D : Digraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter (· ∈ D.inNeighborSet v)

@[simp]
lemma mem_parentFinset_iff [Fintype V] {D : Digraph V} {v u : V} :
    u ∈ parentFinset D v ↔ u ∈ D.inNeighborSet v := by
  classical simp [parentFinset]

/-- Finite set of non-descendants outside parents of node `v` in `D`. -/
def nonDescendantNonParentFinset [Fintype V] (D : Digraph V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (· ∈ (Set.univ \ D.descendantSet {v}) \ D.inNeighborSet v)

@[simp]
lemma mem_nonDescendantNonParentFinset_iff [Fintype V] {D : Digraph V} {v u : V} :
    u ∈ nonDescendantNonParentFinset D v ↔
      u ∈ (Set.univ \ D.descendantSet {v}) \ D.inNeighborSet v := by
  classical simp [nonDescendantNonParentFinset]

/-- Finite set of non-descendants or parents of node `v` in `D`. -/
def nonDescendantOrParentFinset [Fintype V] (D : Digraph V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (· ∈ (Set.univ \ D.descendantSet {v}) ∪ D.inNeighborSet v)

@[simp]
lemma mem_nonDescendantOrParentFinset_iff [Fintype V] {D : Digraph V} {v u : V} :
    u ∈ nonDescendantOrParentFinset D v ↔
      u ∈ (Set.univ \ D.descendantSet {v}) ∪ D.inNeighborSet v := by
  classical simp [nonDescendantOrParentFinset]

section BayesianMarkov

/-- **Bayesian Network** (`\label{baysNet}`, `4_info_dev.tex:46-67`):
a directed acyclic graph `D` together with discrete random variables `(X v)_{v ∈ V}` on `(Ω, P)`
satisfying the directed local Markov condition: conditional on its parents `parentFinset D v`,
every variable `X v` has zero conditional mutual information with all of its non-descendants
outside its parent set (`nonDescendantNonParentFinset D v`). -/
structure IsBayesianNetwork [Fintype V] [DecidableEq V] [MeasurableSpace Ω] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, MeasurableSpace (α v)] [∀ v, MeasurableSingletonClass (α v)]
    (D : Digraph V) (X : ∀ v : V, Ω → α v) (P : Measure Ω) : Prop where
  /-- The underlying directed graph is acyclic. -/
  acyclic : D.IsAcyclic
  /-- Each coordinate random variable is a.e.-measurable. -/
  aemeasurable : ∀ v : V, AEMeasurable (X v) P
  /-- Directed local Markov conditional independence for every node `v`. -/
  localMarkov : ∀ v : V,
    condMutualInfoRVReal (X v)
      (fun ω (u : ↥(nonDescendantNonParentFinset D v)) ↦ X u.1 ω)
      (fun ω (p : ↥(parentFinset D v)) ↦ X p.1 ω) P = 0

/-- Graphical counterpart of the local Markov condition in any Bayesian network: every node `v` is
$d$-separated in `D` from its non-descendants outside `D.inNeighborSet v` given
`D.inNeighborSet v`. -/
theorem IsBayesianNetwork.isDSeparated_nonDescendant [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {α : V → Type*} [∀ v, Fintype (α v)] [∀ v, MeasurableSpace (α v)]
    [∀ v, MeasurableSingletonClass (α v)] {D : Digraph V} {X : ∀ v : V, Ω → α v} {P : Measure Ω}
    (hbn : IsBayesianNetwork D X P) (v : V) :
    D.IsDSeparated {v} ((Set.univ \ D.descendantSet {v}) \ D.inNeighborSet v)
      (D.inNeighborSet v) :=
  hbn.acyclic.isDSeparated_singleton_nonDescendant v

/-- In any Bayesian network, conditional entropy of `X v` given its full non-descendant/parent
context agrees with conditioning on parents `parentFinset D v` alone. -/
theorem IsBayesianNetwork.condEntropyRVReal_nonDescendant_eq [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {α : V → Type*} [∀ v, Fintype (α v)] [∀ v, MeasurableSpace (α v)]
    [∀ v, MeasurableSingletonClass (α v)] {D : Digraph V} {X : ∀ v : V, Ω → α v} {P : Measure Ω}
    [IsProbabilityMeasure P] (hbn : IsBayesianNetwork D X P) (v : V) :
    condEntropyRVReal (X v)
      (fun ω (u : ↥(nonDescendantOrParentFinset D v)) ↦ X u.1 ω) P =
      condEntropyRVReal (X v) (fun ω (p : ↥(parentFinset D v)) ↦ X p.1 ω) P := by
  let S : Finset V := nonDescendantNonParentFinset D v
  let Par : Finset V := parentFinset D v
  let USet : Finset V := nonDescendantOrParentFinset D v
  let hU : AEMeasurable (X v) P := hbn.aemeasurable v
  let hS : AEMeasurable (fun ω (u : ↥S) ↦ X u.1 ω) P :=
    AEMeasurable.of_eval fun u ↦ hbn.aemeasurable u.1
  let hP : AEMeasurable (fun ω (p : ↥Par) ↦ X p.1 ω) P :=
    AEMeasurable.of_eval fun p ↦ hbn.aemeasurable p.1
  let hU_union : AEMeasurable (fun ω (u : ↥USet) ↦ X u.1 ω) P :=
    AEMeasurable.of_eval fun u ↦ hbn.aemeasurable u.1
  have hmi := hbn.localMarkov v
  rw [condMutualInfoRVReal_eq_cond_sub hU hS hP] at hmi
  have hSP_eq :
      condEntropyRVReal (X v) (fun ω ↦ (fun u : ↥S ↦ X u.1 ω, fun p : ↥Par ↦ X p.1 ω)) P =
        condEntropyRVReal (X v) (fun ω (p : ↥Par) ↦ X p.1 ω) P := by
    linarith
  let toUnion : (∀ u : ↥S, α u.1) × (∀ p : ↥Par, α p.1) → (∀ u : ↥USet, α u.1) :=
    fun f u ↦ if hu : u.1 ∈ Par then f.2 ⟨u.1, hu⟩
      else f.1 ⟨u.1, mem_nonDescendantNonParentFinset_iff.mpr
        ⟨(mem_nonDescendantOrParentFinset_iff.mp u.2).elim id
          (fun hp ↦ absurd (mem_parentFinset_iff.mpr hp) hu),
         fun hp ↦ hu (mem_parentFinset_iff.mpr hp)⟩⟩
  let fromUnion : (∀ u : ↥USet, α u.1) → (∀ u : ↥S, α u.1) × (∀ p : ↥Par, α p.1) :=
    fun g ↦
      (fun u ↦ g ⟨u.1, mem_nonDescendantOrParentFinset_iff.mpr
        (Or.inl (mem_nonDescendantNonParentFinset_iff.mp u.2).1)⟩,
       fun p ↦ g ⟨p.1, mem_nonDescendantOrParentFinset_iff.mpr
        (Or.inr (mem_parentFinset_iff.mp p.2))⟩)
  have hle1 : condEntropyRVReal (X v) (fun ω (u : ↥USet) ↦ X u.1 ω) P ≤
      condEntropyRVReal (X v) (fun ω ↦ (fun u : ↥S ↦ X u.1 ω, fun p : ↥Par ↦ X p.1 ω)) P := by
    have hcomp :
        (fun ω ↦ (fun u : ↥S ↦ X u.1 ω, fun p : ↥Par ↦ X p.1 ω)) =
          fromUnion ∘ fun ω (u : ↥USet) ↦ X u.1 ω := rfl
    rw [hcomp]
    exact condEntropyRVReal_le_comp_right hU hU_union Measurable.of_discrete
  have hle2 :
      condEntropyRVReal (X v) (fun ω ↦ (fun u : ↥S ↦ X u.1 ω, fun p : ↥Par ↦ X p.1 ω)) P ≤
        condEntropyRVReal (X v) (fun ω (u : ↥USet) ↦ X u.1 ω) P := by
    have hcomp :
        (fun ω (u : ↥USet) ↦ X u.1 ω) =
          toUnion ∘ fun ω ↦ (fun u : ↥S ↦ X u.1 ω, fun p : ↥Par ↦ X p.1 ω) := by
      funext ω; funext u
      dsimp [toUnion]
      split_ifs <;> rfl
    rw [hcomp]
    exact condEntropyRVReal_le_comp_right hU (hS.prodMk hP) Measurable.of_discrete
  linarith

private lemma condEntropyRVReal_subset_eq_parents [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    {α : V → Type*} [∀ v, Fintype (α v)] [∀ v, MeasurableSpace (α v)]
    [∀ v, MeasurableSingletonClass (α v)] {D : Digraph V} {X : ∀ v : V, Ω → α v} {P : Measure Ω}
    [IsProbabilityMeasure P] (hbn : IsBayesianNetwork D X P) (v : V) (Pred : Finset V)
    (hPar : parentFinset D v ⊆ Pred)
    (hNonDesc : Pred \ parentFinset D v ⊆ nonDescendantNonParentFinset D v) :
    condEntropyRVReal (X v) (fun ω (u : ↥Pred) ↦ X u.1 ω) P =
      condEntropyRVReal (X v) (fun ω (p : ↥(parentFinset D v)) ↦ X p.1 ω) P := by
  let S : Finset V := nonDescendantNonParentFinset D v
  let T : Finset V := Pred \ parentFinset D v
  let Par : Finset V := parentFinset D v
  let hU : AEMeasurable (X v) P := hbn.aemeasurable v
  let hS : AEMeasurable (fun ω (u : ↥S) ↦ X u.1 ω) P :=
    AEMeasurable.of_eval fun u ↦ hbn.aemeasurable u.1
  let hT : AEMeasurable (fun ω (u : ↥T) ↦ X u.1 ω) P :=
    AEMeasurable.of_eval fun u ↦ hbn.aemeasurable u.1
  let hP : AEMeasurable (fun ω (p : ↥Par) ↦ X p.1 ω) P :=
    AEMeasurable.of_eval fun p ↦ hbn.aemeasurable p.1
  let ePred : (∀ u : ↥Pred, α u.1) ≃ᵐ (∀ u : ↥T, α u.1) × (∀ p : ↥Par, α p.1) :=
    { toFun := fun f ↦ (fun u ↦ f ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩, fun p ↦ f ⟨p.1, hPar p.2⟩)
      invFun := fun g u ↦
        if hu : u.1 ∈ Par then g.2 ⟨u.1, hu⟩
        else g.1 ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, hu⟩⟩
      left_inv := fun f ↦ by
        funext u; dsimp; split_ifs <;> rfl
      right_inv := fun ⟨g₁, g₂⟩ ↦ by
        refine Prod.ext (funext fun u ↦ ?_) (funext fun p ↦ ?_)
        · have hu : u.1 ∉ Par := (Finset.mem_sdiff.mp u.2).2
          dsimp; simp [hu]
        · dsimp; simp [p.2]
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have hPred_eq :
      condEntropyRVReal (X v) (fun ω (u : ↥Pred) ↦ X u.1 ω) P =
        condEntropyRVReal (X v) (fun ω ↦ (fun u : ↥T ↦ X u.1 ω, fun p : ↥Par ↦ X p.1 ω)) P := by
    rw [← condEntropyRVReal_comp_equiv_right ePred hU
      (AEMeasurable.of_eval fun u ↦ hbn.aemeasurable u.1)]
    rfl
  let proj : ((∀ u : ↥S, α u.1) × (∀ p : ↥Par, α p.1)) →
      ((∀ u : ↥T, α u.1) × (∀ p : ↥Par, α p.1)) :=
    fun ⟨f, g⟩ ↦ (fun u ↦ f ⟨u.1, hNonDesc u.2⟩, g)
  have hle1 :
      condEntropyRVReal (X v) (fun ω ↦ (fun u : ↥S ↦ X u.1 ω, fun p : ↥Par ↦ X p.1 ω)) P ≤
        condEntropyRVReal (X v) (fun ω ↦ (fun u : ↥T ↦ X u.1 ω, fun p : ↥Par ↦ X p.1 ω)) P := by
    have hcomp :
        (fun ω ↦ (fun u : ↥T ↦ X u.1 ω, fun p : ↥Par ↦ X p.1 ω)) =
          proj ∘ fun ω ↦ (fun u : ↥S ↦ X u.1 ω, fun p : ↥Par ↦ X p.1 ω) := rfl
    rw [hcomp]
    exact condEntropyRVReal_le_comp_right hU (hS.prodMk hP) Measurable.of_discrete
  have hle2 :
      condEntropyRVReal (X v) (fun ω ↦ (fun u : ↥T ↦ X u.1 ω, fun p : ↥Par ↦ X p.1 ω)) P ≤
        condEntropyRVReal (X v) (fun ω (p : ↥Par) ↦ X p.1 ω) P :=
    condEntropyRVReal_prod_right_le hU hT hP
  have hmi := hbn.localMarkov v
  rw [condMutualInfoRVReal_eq_cond_sub hU hS hP] at hmi
  have hEqSP :
      condEntropyRVReal (X v) (fun ω ↦ (fun u : ↥S ↦ X u.1 ω, fun p : ↥Par ↦ X p.1 ω)) P =
        condEntropyRVReal (X v) (fun ω (p : ↥Par) ↦ X p.1 ω) P := by
    linarith
  rw [hPred_eq]
  linarith

/-- **Theorem 4.1: Entropy of a Bayesian Network** (`\label{BNEnt}`, `4_info_dev.tex:89-112`):
$$\mathcal{H}(\bm{V}) = \sum_{W \in \mathcal{W}} \mathcal{H}(W) +
\sum_{A \in \mathcal{A}} \mathcal{H}(A \mid \mathcal{I}(A)),$$
where $\mathcal{W}$ is the set of primary (source) nodes and $\mathcal{A}$ is the set of
ancillary nodes with parents $\mathcal{I}(A) = \mathrm{parentFinset}(D, A)$. -/
theorem bayesianNetwork_entropy_eq [Fintype V] [DecidableEq V] [MeasurableSpace Ω] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, MeasurableSpace (α v)] [∀ v, MeasurableSingletonClass (α v)]
    {D : Digraph V} {X : ∀ v : V, Ω → α v} {P : Measure Ω} [IsProbabilityMeasure P]
    (hbn : IsBayesianNetwork D X P) :
    shannonEntropyRVReal (fun ω (v : V) ↦ X v ω) P =
      (∑ w ∈ primaryNodes D, shannonEntropyRVReal (X w) P) +
        ∑ a ∈ ancillaryNodes D,
          condEntropyRVReal (X a) (fun ω (p : ↥(parentFinset D a)) ↦ X p.1 ω) P := by
  classical
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hbn.acyclic
  let ePi : (∀ v : V, α v) ≃ᵐ (∀ k : Fin (Fintype.card V), α (σ.symm k)) :=
    { toEquiv := Equiv.piCongrLeft' α σ
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have hreorder :
      shannonEntropyRVReal (fun ω (v : V) ↦ X v ω) P =
        shannonEntropyRVReal (fun ω (k : Fin (Fintype.card V)) ↦ X (σ.symm k) ω) P := by
    rw [← shannonEntropyRVReal_comp_equiv ePi (AEMeasurable.of_eval hbn.aemeasurable)]
    rfl
  rw [hreorder, shannonEntropyRVReal_pi_fin fun k ↦ hbn.aemeasurable (σ.symm k)]
  have hstep : ∀ k : Fin (Fintype.card V),
      condEntropyRVReal (X (σ.symm k))
          (fun ω (j : Fin k.val) ↦ X (σ.symm ⟨j.val, j.isLt.trans k.isLt⟩) ω) P =
        condEntropyRVReal (X (σ.symm k))
          (fun ω (p : ↥(parentFinset D (σ.symm k))) ↦ X p.1 ω) P := by
    intro k
    let v := σ.symm k
    let Pred : Finset V := Finset.univ.filter (fun u : V ↦ σ u < k)
    have hPred_par : parentFinset D v ⊆ Pred := fun u hu ↦ by
      have hadj : D.Adj u v := Digraph.mem_inNeighborSet_iff.mp (mem_parentFinset_iff.mp hu)
      simp only [Pred, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [v] using hσ hadj
    have hPred_ndesc : Pred \ parentFinset D v ⊆ nonDescendantNonParentFinset D v := by
      intro u hu
      obtain ⟨huPred, huNotPar⟩ := Finset.mem_sdiff.mp hu
      simp only [Pred, Finset.mem_filter, Finset.mem_univ, true_and] at huPred
      rw [mem_nonDescendantNonParentFinset_iff]
      refine ⟨⟨Set.mem_univ u, fun hdesc ↦ ?_⟩, fun hp ↦ huNotPar (mem_parentFinset_iff.mpr hp)⟩
      rw [Digraph.mem_descendantSet_iff] at hdesc
      obtain ⟨w, hw, hwu⟩ := hdesc
      rw [Set.mem_singleton_iff] at hw; subst hw
      have hle_gen : ∀ {a b : V}, Relation.ReflTransGen D.Adj a b → σ a ≤ σ b := by
        intro a b hab
        induction hab with
        | refl => exact le_rfl
        | tail _ hxy ih => exact ih.trans (hσ hxy).le
      have hle : σ v ≤ σ u := hle_gen hwu
      rw [show σ v = k by simp [v]] at hle
      omega
    let g : Fin k.val ≃ ↥Pred :=
      { toFun := fun j ↦ ⟨σ.symm ⟨j.val, j.isLt.trans k.isLt⟩, by
          simp only [Pred, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
          exact j.isLt⟩
        invFun := fun u ↦ ⟨(σ u.1).val, (Finset.mem_filter.mp u.2).2⟩
        left_inv := fun j ↦ by ext; simp
        right_inv := fun u ↦ by ext; simp }
    let eIdx : (∀ u : ↥Pred, α u.1) ≃ᵐ (∀ j : Fin k.val, α (g j).1) :=
      { toFun := fun h j ↦ h (g j)
        invFun := fun f u ↦
          cast (congrArg (fun x : ↥Pred ↦ α x.1) (g.apply_symm_apply u)) (f (g.symm u))
        left_inv := fun h ↦ funext fun u ↦ by
          dsimp only; generalize g.apply_symm_apply u = he; revert he
          generalize g (g.symm u) = u'; intro he; cases he; rfl
        right_inv := fun f ↦ funext fun j ↦ by
          have h_eq : g.symm (g j) = j := g.symm_apply_apply j
          dsimp; generalize g.apply_symm_apply (g j) = he; revert he
          generalize g.symm (g j) = j' at h_eq ⊢; cases h_eq; intro he; rfl
        measurable_toFun := Measurable.of_discrete
        measurable_invFun := Measurable.of_discrete }
    have hbridge :
        condEntropyRVReal (X v)
            (fun ω (j : Fin k.val) ↦ X (σ.symm ⟨j.val, j.isLt.trans k.isLt⟩) ω) P =
          condEntropyRVReal (X v) (fun ω (u : ↥Pred) ↦ X u.1 ω) P := by
      have hfn :
          (fun ω (j : Fin k.val) ↦ X (σ.symm ⟨j.val, j.isLt.trans k.isLt⟩) ω) =
            eIdx ∘ fun ω (u : ↥Pred) ↦ X u.1 ω := rfl
      rw [hfn, condEntropyRVReal_comp_equiv_right eIdx (hbn.aemeasurable v)
        (AEMeasurable.of_eval fun u ↦ hbn.aemeasurable u.1)]
    rw [hbridge]
    convert condEntropyRVReal_subset_eq_parents hbn v Pred hPred_par hPred_ndesc
  simp_rw [hstep]
  rw [Equiv.sum_comp σ.symm
    (fun a ↦ condEntropyRVReal (X a) (fun ω (p : ↥(parentFinset D a)) ↦ X p.1 ω) P)]
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset V))
    (p := IsPrimaryNode D)
    (f := fun v ↦ condEntropyRVReal (X v) (fun ω (p : ↥(parentFinset D v)) ↦ X p.1 ω) P)
  rw [← hsplit]
  congr 1
  · refine Finset.sum_congr (by ext v; simp [primaryNodes]) fun w hw ↦ ?_
    have hemp : IsEmpty ↥(parentFinset D w) := by
      refine ⟨fun p ↦ ?_⟩
      have h0 : D.inNeighborSet w = ∅ :=
        isPrimaryNode_iff_inNeighborSet_eq_empty.mp (by simpa using hw)
      have hp := mem_parentFinset_iff.mp p.2
      rw [h0] at hp
      exact hp
    let f0 : ∀ p : ↥(parentFinset D w), α p.1 := fun p ↦ (hemp.false p).elim
    have hconst : (fun ω (p : ↥(parentFinset D w)) ↦ X p.1 ω) = fun _ ↦ f0 := by
      funext _ p; exact (hemp.false p).elim
    rw [hconst]
    exact condEntropyRVReal_const_right f0 (hbn.aemeasurable w)
  · exact Finset.sum_congr (by ext v; simp [ancillaryNodes, IsAncillaryNode]) fun _ _ ↦ rfl

/-- Conditional mutual information vanishes when the middle random variable takes values in a
subsingleton space. -/
lemma condMutualInfoRVReal_eq_zero_of_subsingleton_mid {Ω X Y Z : Type*}
    [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z] [Subsingleton Y]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfoRVReal U V W P = 0 := by
  rw [condMutualInfoRVReal_eq_cond_sub hU hV hW]
  have h1 : condEntropyRVReal U (fun ω ↦ (V ω, W ω)) P ≤ condEntropyRVReal U W P :=
    condEntropyRVReal_prod_right_le hU hV hW
  have hne : Nonempty Ω := by
    by_contra hemp
    have h0 : IsEmpty Ω := not_nonempty_iff.mp hemp
    have hp0 : (P Set.univ) = 0 := by simp [Set.eq_empty_of_isEmpty Set.univ]
    exact one_ne_zero (measure_univ (μ := P) ▸ hp0)
  obtain ⟨ω₀⟩ := hne
  let y₀ : Y := V ω₀
  have h2 : condEntropyRVReal U W P ≤ condEntropyRVReal U (fun ω ↦ (V ω, W ω)) P := by
    have hcomp : (fun ω ↦ (V ω, W ω)) = (fun w : Z ↦ (y₀, w)) ∘ W := by
      funext ω
      exact Prod.ext (Subsingleton.elim (V ω) y₀) rfl
    rw [hcomp]
    exact condEntropyRVReal_le_comp_right hU hW (Measurable.of_discrete (f := fun w : Z ↦ (y₀, w)))
  linarith

/-- Conditional mutual information remains zero when post-composing the middle variable by a
function `f : Y → Y'`. -/
lemma condMutualInfoRVReal_eq_zero_of_comp_mid {Ω X Y Y' Z : Type*}
    [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Y'] [MeasurableSpace Y'] [MeasurableSingletonClass Y']
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {U : Ω → X} {V : Ω → Y} {V' : Ω → Y'} {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hV' : AEMeasurable V' P)
    (hW : AEMeasurable W P) (f : Y → Y') (hf : V' = f ∘ V)
    (h0 : condMutualInfoRVReal U V W P = 0) :
    condMutualInfoRVReal U V' W P = 0 := by
  rw [condMutualInfoRVReal_eq_cond_sub hU hV hW] at h0
  have hle1 : condEntropyRVReal U (fun ω ↦ (V ω, W ω)) P ≤
      condEntropyRVReal U (fun ω ↦ (V' ω, W ω)) P := by
    have hcomp : (fun ω ↦ (V' ω, W ω)) = (fun p : Y × Z ↦ (f p.1, p.2)) ∘ fun ω ↦ (V ω, W ω) := by
      ext ω <;> simp [hf]
    rw [hcomp]
    exact condEntropyRVReal_le_comp_right hU (hV.prodMk hW)
      (Measurable.of_discrete (f := fun p : Y × Z ↦ (f p.1, p.2)))
  have hle2 := condEntropyRVReal_prod_right_le hU hV' hW
  rw [condMutualInfoRVReal_eq_cond_sub hU hV' hW]
  linarith

/-- **Intended-domain non-vacuity witness for `IsBayesianNetwork` and Theorem 4.1**:
on the directed 3-node Markov chain $0 \to 1 \to 2$ (`Fin 3`, $D \ne \bot$) with uniform initial bit
$X_0 \sim \mathrm{Unif}(\mathrm{Bool})$ and independent noisy bit flips ($3/4$ stay, $1/4$ flip),
`IsBayesianNetwork D X P` holds nontrivially with nonempty `primaryNodes D = {0}` and
`ancillaryNodes D = {1, 2}` and strictly positive total entropy. -/
theorem exists_fin_three_isBayesianNetwork :
    ∃ (D : Digraph (Fin 3)) (P : Measure (Fin 3 → Bool)),
      IsProbabilityMeasure P ∧ D ≠ ⊥ ∧
      (primaryNodes D).Nonempty ∧ (ancillaryNodes D).Nonempty ∧
      IsBayesianNetwork D (fun v ω ↦ ω v) P ∧
      0 < shannonEntropyRVReal (fun ω v ↦ ω v) P := by
  classical
  let D : Digraph (Fin 3) := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)⟩
  let qStep : Bool → Bool → ℝ := fun a b ↦ if a = b then (3 : ℝ) / 4 else (1 : ℝ) / 4
  let w : (Fin 3 → Bool) → ℝ := fun ω ↦ ((1 : ℝ) / 2) * qStep (ω 0) (ω 1) * qStep (ω 1) (ω 2)
  have hw_nn : ∀ ω, 0 ≤ w ω := fun ω ↦ by
    dsimp [w, qStep]; split_ifs <;> positivity
  let e3 : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
    { toFun := fun ω ↦ (ω 0, ω 1, ω 2)
      invFun := fun ⟨b₀, b₁, b₂⟩ i ↦ match i with | 0 => b₀ | 1 => b₁ | 2 => b₂
      left_inv := fun ω ↦ by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨b₀, b₁, b₂⟩ ↦ rfl }
  have hw_sum : ∑ ω : Fin 3 → Bool, ENNReal.ofReal (w ω) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ ↦ hw_nn ω, ← Equiv.sum_comp e3.symm]
    simp only [Fintype.sum_prod_type, e3, Equiv.coe_fn_symm_mk]
    have hcalc : (∑ x₀ : Bool, ∑ x₁ : Bool, ∑ x₂ : Bool,
        ((1 : ℝ) / 2) * qStep x₀ x₁ * qStep x₁ x₂) = 1 := by
      simp [qStep]
      norm_num
    rw [hcalc, ENNReal.ofReal_one]
  let P : Measure (Fin 3 → Bool) :=
    (PMF.ofFintype (fun ω ↦ ENNReal.ofReal (w ω)) hw_sum).toMeasure
  have hP_sing : ∀ ω : Fin 3 → Bool, P.real {ω} = w ω := fun ω ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw_nn ω)]
  have hD_acyc : D.IsAcyclic := by
    refine Digraph.isAcyclic_iff_exists_linearOrder.mpr
      ⟨inferInstance, fun u v huv ↦ ?_⟩
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hv_cases : ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2 := by decide
  have hbn : IsBayesianNetwork D (fun v ω ↦ ω v) P := by
    refine ⟨hD_acyc, fun v ↦ (measurable_pi_apply v).aemeasurable, fun v ↦ ?_⟩
    have hU : AEMeasurable (fun ω ↦ ω v) P := (measurable_pi_apply v).aemeasurable
    have hS : AEMeasurable (fun ω (u : ↥(nonDescendantNonParentFinset D v)) ↦ ω u.1) P :=
      AEMeasurable.of_eval fun u ↦ (measurable_pi_apply u.1).aemeasurable
    have hPar : AEMeasurable (fun ω (p : ↥(parentFinset D v)) ↦ ω p.1) P :=
      AEMeasurable.of_eval fun p ↦ (measurable_pi_apply p.1).aemeasurable
    rcases hv_cases v with rfl | rfl | rfl
    · have h0_ndesc : nonDescendantNonParentFinset D 0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro u hu
        apply (mem_nonDescendantNonParentFinset_iff.mp hu).1.2
        rw [Digraph.mem_descendantSet_iff]
        fin_cases u
        · exact ⟨0, rfl, Relation.ReflTransGen.refl⟩
        · exact ⟨0, rfl, Relation.ReflTransGen.single (.inl ⟨rfl, rfl⟩)⟩
        · exact ⟨0, rfl, (Relation.ReflTransGen.single (.inl ⟨rfl, rfl⟩)).tail (.inr ⟨rfl, rfl⟩)⟩
      have : Subsingleton (↥(nonDescendantNonParentFinset D 0) → Bool) :=
        ⟨fun _ _ ↦ funext fun u ↦ False.elim (Finset.notMem_empty u.1 (h0_ndesc ▸ u.2))⟩
      exact condMutualInfoRVReal_eq_zero_of_subsingleton_mid hU hS hPar
    · have h1_ndesc : nonDescendantNonParentFinset D 1 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro u hu
        rw [mem_nonDescendantNonParentFinset_iff] at hu
        fin_cases u
        · exact hu.2 (by simp [D])
        · exact hu.1.2 (Digraph.mem_descendantSet_iff.mpr ⟨1, rfl, Relation.ReflTransGen.refl⟩)
        · exact hu.1.2 (Digraph.mem_descendantSet_iff.mpr
            ⟨1, rfl, Relation.ReflTransGen.single (.inr ⟨rfl, rfl⟩)⟩)
      have : Subsingleton (↥(nonDescendantNonParentFinset D 1) → Bool) :=
        ⟨fun _ _ ↦ funext fun u ↦ False.elim (Finset.notMem_empty u.1 (h1_ndesc ▸ u.2))⟩
      exact condMutualInfoRVReal_eq_zero_of_subsingleton_mid hU hS hPar
    · rw [condMutualInfoRVReal_eq_zero_iff hU hS hPar]
      intro x y z
      have h0_mem : (0 : Fin 3) ∈ nonDescendantNonParentFinset D 2 := by
        rw [mem_nonDescendantNonParentFinset_iff]
        refine ⟨⟨Set.mem_univ 0, fun hdesc ↦ ?_⟩, by simp [D]⟩
        obtain ⟨a, ha, h20⟩ := Digraph.mem_descendantSet_iff.mp hdesc
        rw [Set.mem_singleton_iff] at ha; subst ha
        have hle_gen : ∀ {x y : Fin 3}, Relation.ReflTransGen D.Adj x y → x ≤ y := by
          intro a' b' hab; induction hab with
          | refl => exact le_rfl
          | tail _ h ih => rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ih.trans (by decide)
        exact absurd (hle_gen h20) (by decide)
      have h1_mem : (1 : Fin 3) ∈ parentFinset D 2 := by rw [mem_parentFinset_iff]; simp [D]
      have h2_nd : ∀ u : ↥(nonDescendantNonParentFinset D 2), u = ⟨0, h0_mem⟩ := fun ⟨u, hu'⟩ ↦ by
        have hu := mem_nonDescendantNonParentFinset_iff.mp hu'
        fin_cases u <;> [rfl; exact absurd (by simp [D]) hu.2;
          exact absurd (Digraph.subset_descendantSet D {2} rfl) hu.1.2]
      have h2_par : ∀ p : ↥(parentFinset D 2), p = ⟨1, h1_mem⟩ := fun ⟨p, hp'⟩ ↦ by
        have hp := mem_parentFinset_iff.mp hp'
        fin_cases p <;> [exact absurd hp (by simp [D]); rfl; exact absurd hp (by simp [D])]
      have hsum_eq : ∀ s : Set (Fin 3 → Bool),
          P.real s = ∑ ω : Fin 3 → Bool, if ω ∈ s then w ω else 0 := fun s ↦ by
        rw [Measure.real]
        have hpart : P s = ∑ ω ∈ Finset.univ.filter (· ∈ s), P {ω} := by
          conv_lhs => rw [show s = ⋃ ω ∈ Finset.univ.filter (· ∈ s), ({ω} : Set (Fin 3 → Bool))
            from by ext ω; simp]
          exact MeasureTheory.measure_biUnion_finset (fun a _ b _ hab ↦ by simp [hab])
            fun _ _ ↦ measurableSet_singleton _
        rw [hpart, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _, Finset.sum_filter]
        exact Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> [rw [← Measure.real, hP_sing]; simp]
      rw [hsum_eq, hsum_eq, hsum_eq, hsum_eq]
      let ω₀ : Fin 3 → Bool := fun | 0 => y ⟨0, h0_mem⟩ | 1 => z ⟨1, h1_mem⟩ | 2 => x
      have hy_iff : ∀ ω : Fin 3 → Bool,
          (fun u : ↥(nonDescendantNonParentFinset D 2) ↦ ω u.1) = y ↔ ω 0 = y ⟨0, h0_mem⟩ :=
        fun ω ↦ ⟨fun h ↦ congrFun h ⟨0, h0_mem⟩,
          fun h0 ↦ funext fun u ↦ by rw [h2_nd u]; exact h0⟩
      have hz_iff : ∀ ω : Fin 3 → Bool,
          (fun p : ↥(parentFinset D 2) ↦ ω p.1) = z ↔ ω 1 = z ⟨1, h1_mem⟩ :=
        fun ω ↦ ⟨fun h ↦ congrFun h ⟨1, h1_mem⟩,
          fun h1 ↦ funext fun p ↦ by rw [h2_par p]; exact h1⟩
      have hleft1 : ∀ ω : Fin 3 → Bool,
          (ω ∈ (fun ω ↦ ω (2 : Fin 3)) ⁻¹' {x} ∩
            ((fun ω (u : ↥(nonDescendantNonParentFinset D 2)) ↦ ω u.1) ⁻¹' {y} ∩
              (fun ω (p : ↥(parentFinset D 2)) ↦ ω p.1) ⁻¹' {z})) ↔ ω = ω₀ := fun ω ↦ by
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, hy_iff, hz_iff]
        refine ⟨fun ⟨hx, h0, h1⟩ ↦ funext fun i ↦ by fin_cases i <;> assumption,
          fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩⟩
      simp_rw [hleft1, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, hy_iff, hz_iff]
      rw [Finset.sum_ite_eq' Finset.univ ω₀ w,
        show (∑ ω : Fin 3 → Bool, if ω 1 = z ⟨1, h1_mem⟩ then w ω else 0) = (1 : ℝ) / 2 by
          rw [← Equiv.sum_comp e3.symm]; simp [Fintype.sum_prod_type, e3, w, qStep]
          cases z ⟨1, h1_mem⟩ <;> norm_num,
        show (∑ ω : Fin 3 → Bool, if ω 2 = x ∧ ω 1 = z ⟨1, h1_mem⟩ then w ω else 0) =
          ((1 : ℝ) / 2) * qStep (z ⟨1, h1_mem⟩) x by
          rw [← Equiv.sum_comp e3.symm]; simp [Fintype.sum_prod_type, e3, w, qStep]
          cases x <;> cases z ⟨1, h1_mem⟩ <;> norm_num,
        show (∑ ω : Fin 3 → Bool, if ω 0 = y ⟨0, h0_mem⟩ ∧ ω 1 = z ⟨1, h1_mem⟩ then w ω else 0) =
          ((1 : ℝ) / 2) * qStep (y ⟨0, h0_mem⟩) (z ⟨1, h1_mem⟩) by
          rw [← Equiv.sum_comp e3.symm]; simp [Fintype.sum_prod_type, e3, w, qStep]
          cases y ⟨0, h0_mem⟩ <;> cases z ⟨1, h1_mem⟩ <;> norm_num]
      simp [w, ω₀]; ring
  refine ⟨D, P, inferInstance, fun h ↦ by
      have : D.Adj 0 1 := .inl ⟨rfl, rfl⟩
      rw [h] at this
      exact this,
    ⟨0, ?_⟩, ⟨1, ?_⟩, hbn, ?_⟩
  · rw [mem_primaryNodes_iff, isPrimaryNode_def]; intro u hu
    rcases hu with ⟨_, h10⟩ | ⟨_, h10⟩ <;> exact absurd h10 (by decide)
  · rw [mem_ancillaryNodes_iff, isAncillaryNode_iff_exists_adj]; exact ⟨0, .inl ⟨rfl, rfl⟩⟩
  · refine lt_of_le_of_ne (shannonEntropyReal_nonneg _) fun h0 ↦ ?_
    rw [shannonEntropyRVReal_def] at h0
    obtain ⟨a, ha⟩ := (shannonEntropyReal_eq_zero_iff (P.map (fun ω (v : Fin 3) ↦ ω v))).1 h0.symm
    have heq : P = Measure.dirac a := by simpa [Measure.map_id] using ha
    have hpos : (0 : ℝ) < P.real {fun _ ↦ true} := by rw [hP_sing]; dsimp [w, qStep]; norm_num
    have hpos' : (0 : ℝ) < P.real {fun _ ↦ false} := by rw [hP_sing]; dsimp [w, qStep]; norm_num
    have hdir : ∀ c, (0 : ℝ) < P.real {c} → a = c := fun c hc ↦ by
      by_contra hne
      rw [heq, Measure.real, Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne)] at hc
      simp at hc
    exact absurd (congrFun ((hdir _ hpos).symm.trans (hdir _ hpos')) 0) (by decide)

end BayesianMarkov

end BayesianNetworksSection

end Papers.arxiv_2605_12536

end
