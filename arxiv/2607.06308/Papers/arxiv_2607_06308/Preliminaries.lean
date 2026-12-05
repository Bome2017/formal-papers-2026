module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoquan Xu, Xinpeng Wen, "On three
   problems about well-filteredness of $T_0$-spaces", arXiv:2607.06308,
   https://arxiv.org/abs/2607.06308v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.DomainTopology.CoSober
public import PaperLib.Topology.DomainTopology.HSober
public import PaperLib.Topology.DomainTopology.Rudin
public import PaperLib.Topology.Order.ScottLawson
public import Mathlib.Order.UpperLower.Closure
public import Mathlib.Order.WellFoundedSet
public import Mathlib.Tactic.TFAE
public import Mathlib.Topology.Order.LowerUpperTopology
public import Mathlib.Topology.Order.ScottTopology
public import Mathlib.Topology.Order.UpperLowerSetTopology
public import Mathlib.Topology.Sober
public import Mathlib.Topology.Specialization

/-!
# Preliminaries on Order-Compatible Topologies, Rudin/WD Sets, Noetherian Posets, and $H$-Sobriety

This module formalizes Section 1 of Xiaoquan Xu and Xinpeng Wen, *"On three problems about
well-filteredness of $T_0$-spaces"* (`arXiv:2607.06308`), under standard Lean axioms, building on
`PaperLib.Topology.DomainTopology` and `Mathlib.Topology.Order`.

## Main declarations

- `Papers.arxiv_2607_06308.finUpperSets`, `Papers.arxiv_2607_06308.singletonClosures`,
  `Papers.arxiv_2607_06308.directedClosures`: the family $\mathbf{Fin}\,P$ of upper closures of
  nonempty finite subsets of a preorder $P$, the family $\mathcal{S}_c(X)$ of singleton closures,
  and the family $\mathcal{D}_c(X)$ of closures of specialization-directed subsets.
- `Papers.arxiv_2607_06308.IsOrderCompatible`,
  `Papers.arxiv_2607_06308.orderIsoSpecializationOfIsOrderCompatible`,
  `Papers.arxiv_2607_06308.isOrderCompatible_iff_upperSet_le_and_le_upper`,
  `Papers.arxiv_2607_06308.IsOrderCompatibleDTopology`,
  `Papers.arxiv_2607_06308.isOrderCompatibleDTopology_iff_scott_and_upper`: order-compatible
  $T_0$ topologies ($\upsilon(P) \subseteq \tau \subseteq \alpha(P)$) and order-compatible
  $d$-topologies ($\upsilon(P) \subseteq \delta \subseteq \sigma(P)$ on a directed-complete poset).
- `Papers.arxiv_2607_06308.isDSpace_iff_directedClosures_eq_singletonClosures`: characterization
  of $d$-spaces via $\mathcal{D}_c(X) = \mathcal{S}_c(X)$.
- `Papers.arxiv_2607_06308.isWellFilteredSpace_iff_nonemptyCompactSaturateds`,
  `Papers.arxiv_2607_06308.exists_minimalHitCloseds_isIrreducible_subset`: well-filteredness via
  filtered subfamilies of $Q(X)$ and the filtered topological Rudin lemma.
- `Papers.arxiv_2607_06308.IsRudinSet`, `Papers.arxiv_2607_06308.rudinSets`,
  `Papers.arxiv_2607_06308.closedRudinSets`, `Papers.arxiv_2607_06308.IsWDSet`,
  `Papers.arxiv_2607_06308.wdSets`, `Papers.arxiv_2607_06308.closedWDSets`: Rudin sets,
  well-filtered determined ($\mathsf{WD}$) sets, their closed counterparts, both the closed and
  unclosed inclusion chains, and the Sierpiński space witness on `Topology.WithUpperSet Bool`.
- `Papers.arxiv_2607_06308.isWellFilteredSpace_tfae`,
  `Papers.arxiv_2607_06308.isWellFilteredSpace_of_quasiSober`,
  `Papers.arxiv_2607_06308.isDSpace_of_isWellFilteredSpace`: characterizations of well-filtered
  $T_0$ spaces via $\mathsf{WD}_c(X) = \mathcal{S}_c(X)$ and $\mathsf{RD}_c(X) = \mathcal{S}_c(X)$,
  and the sober $\implies$ well-filtered $\implies$ $d$-space hierarchy.
- `Papers.arxiv_2607_06308.IsNoetherianPoset`,
  `Papers.arxiv_2607_06308.isNoetherianPoset_iff_wellFoundedGT`,
  `Papers.arxiv_2607_06308.t0Space_withUpperSet`,
  `Papers.arxiv_2607_06308.isNoetherianPoset_tfae`: Noetherian posets and the seven-way
  equivalence characterizing Noetherianity via directed greatest elements, Scott openness of
  principal upper sets, coincidence of Scott and Alexandroff topologies, and sobriety,
  well-filteredness, and $d$-space structure of `(P, α(P))`.
- `Papers.arxiv_2607_06308.closedHSubsets`, `Papers.arxiv_2607_06308.singletonSystem`,
  `Papers.arxiv_2607_06308.chainSystem`, `Papers.arxiv_2607_06308.rudinSystem`,
  `Papers.arxiv_2607_06308.wdSystem`,
  `Papers.arxiv_2607_06308.isHSober_iff_closedHSubsets_eq_singletonClosures`,
  `Papers.arxiv_2607_06308.isHSober_irreducible_iff_quasiSober`,
  `Papers.arxiv_2607_06308.isHSober_directed_iff_isDSpace`,
  `Papers.arxiv_2607_06308.isHSober_rudinSystem_iff_isWellFilteredSpace`,
  `Papers.arxiv_2607_06308.isHSober_wdSystem_iff_isWellFilteredSpace`: $R$-subset systems
  $\mathcal{S}, \mathcal{C}, \mathcal{D}, \mathsf{RD}, \mathsf{WD}, \mathcal{R}$ and
  characterizations of $H$-sober spaces.

## Source correspondence

Cites `On_three_problems_about_well-filteredness_of_T0-spaces.tex`
(Section 1, lines 192–336):

- Section 1 poset and specialization preliminaries (lines 194–225): `finUpperSets`,
  `finUpperSets_def`, `mem_finUpperSets_iff`, `mem_finUpperSets_iff_biUnion_Ici`,
  `singletonClosures`, `singletonClosures_def`, `mem_singletonClosures_iff`,
  `closure_singleton_mem_singletonClosures`, `directedClosures`, `directedClosures_def`,
  `mem_directedClosures_iff`, `closure_mem_directedClosures`, `IsOrderCompatible`,
  `isOrderCompatible_def`, `isOrderCompatible_iff`, `orderIsoSpecializationOfIsOrderCompatible`,
  `isOrderCompatible_iff_upperSet_le_and_le_upper`, `isOrderCompatible_iff_isOpen_subset`,
  `isOrderCompatible_upper`, `isOrderCompatible_scott`, `isOrderCompatible_upperSet`,
  `IsOrderCompatibleDTopology`, `isOrderCompatibleDTopology_def`, `isOrderCompatibleDTopology_iff`,
  `isOrderCompatibleDTopology_iff_scott_and_upper`, `isOrderCompatibleDTopology_scott`.
- Proposition 1.1 (`\label{prop-d-space-charac}`, lines 227–233):
  `isDSpace_iff_directedClosures_eq_singletonClosures`.
- Definition 1.2 (`\label{def-WF-space}`, lines 242–243) and Lemma 1.3 (`\label{t Rudin}`,
  lines 252–255): `isWellFilteredSpace_iff_nonemptyCompactSaturateds`,
  `exists_minimalHitCloseds_isIrreducible_subset`.
- Definition 1.4 (`\label{rudinset}`, lines 260–268) and Lemma 1.5 (`\label{DRWIsetrelation}`,
  lines 270–272): `IsRudinSet`, `isRudinSet_def`, `isRudinSet_iff`, `isRudinSet_iff_isKFSet`,
  `rudinSets`, `rudinSets_def`, `mem_rudinSets_iff`, `closedRudinSets`, `closedRudinSets_def`,
  `mem_closedRudinSets_iff`, `closedRudinSets_eq_image_closure`, `IsWDSet`, `isWDSet_def`,
  `isWDSet_iff`, `IsWDSet.nonempty`, `isWDSet_closure_iff`, `IsWDSet.image`,
  `IsWDSet.isIrreducible`, `wdSets`, `wdSets_def`, `mem_wdSets_iff`, `closedWDSets`,
  `closedWDSets_def`, `mem_closedWDSets_iff`, `closedWDSets_eq_image_closure`,
  `singletonClosures_subset_directedClosures`, `directedClosures_subset_closedRudinSets`,
  `closedRudinSets_subset_closedWDSets`, `closedWDSets_subset_irreducibleCloseds`,
  `singletons_subset_isDirectedSet`, `isDirectedSet_subset_rudinSets`, `rudinSets_subset_wdSets`,
  `wdSets_subset_isIrreducible`, `singleton_true_mem_rudinSets_withUpperSet_bool`,
  `singleton_true_mem_wdSets_withUpperSet_bool`, `not_isClosed_singleton_true_withUpperSet_bool`,
  `singleton_true_notMem_irreducibleCloseds_withUpperSet_bool`,
  `not_wdSets_subset_irreducibleCloseds_withUpperSet_bool`.
- Proposition 1.6 (`\label{prop-well-filtered-charac}`, lines 277–283) and Proposition 1.7
  (`\label{prop-sober-WF-d-space}`, lines 290–291): `isWellFilteredSpace_tfae`,
  `isWellFilteredSpace_iff_closedWDSets_eq_singletonClosures`,
  `isWellFilteredSpace_iff_closedRudinSets_eq_singletonClosures`,
  `closedWDSets_eq_singletonClosures_iff_closedRudinSets_eq_singletonClosures`,
  `isWellFilteredSpace_of_quasiSober`, `isDSpace_of_isWellFilteredSpace`.
- Proposition 1.8 (`\label{prop-Noethrian-Alexandroff-topology}`, lines 293–305):
  `IsNoetherianPoset`, `isNoetherianPoset_def`, `isNoetherianPoset_iff`,
  `isNoetherianPoset_iff_wellFoundedGT`, `t0Space_withUpperSet`, `instT0SpaceWithUpperSet`,
  `isNoetherianPoset_tfae`, `IsNoetherianPoset.scott_eq_upperSet`,
  `IsNoetherianPoset.quasiSober_withUpperSet`.
- Definition 1.9 (`\label{def-R-subset-system}`, lines 310–329) and Definition 1.10
  (`\label{def-H-sober}`, lines 331–335): `closedHSubsets`, `closedHSubsets_def`,
  `mem_closedHSubsets_iff`, `isHSober_iff_closedHSubsets_eq_singletonClosures`, `singletonSystem`,
  `isIrreducible_singletonSystem`, `chainSystem`, `isIrreducible_chainSystem`, `rudinSystem`,
  `isIrreducible_rudinSystem`, `wdSystem`, `isIrreducible_wdSystem`,
  `singletonSystem_le_chainSystem`, `chainSystem_le_directed`, `directed_le_rudinSystem`,
  `rudinSystem_le_wdSystem`, `wdSystem_le_irreducible`, `isHSober_irreducible_iff_quasiSober`,
  `isHSober_directed_iff_isDSpace`, `isHSober_rudinSystem_iff_isWellFilteredSpace`,
  `isHSober_wdSystem_iff_isWellFilteredSpace`.

## Formalization Notes

In `arXiv:2607.06308` (`v1`, Section 1, Definition 1.4 and Lemma 1.5, lines 260–272):
- Definition 1.4 introduces `A` with "Let $X$ be a $T_0$-space and $A$ a nonempty closed set of
  $X$" while defining $\mathsf{RD}(X)$ and $\mathsf{WD}(X)$ via closures $\overline{A}$ and
  distinguishing them from $\mathsf{RD}_c(X) = \{\overline{A} : A \in \mathsf{RD}(X)\}$ and
  $\mathsf{WD}_c(X) = \{\overline{A} : A \in \mathsf{WD}(X)\}$; Definition 1.9(1),(4),(5) further
  requires $\mathcal{S}(X) \subseteq \mathsf{RD}(X)$ and $\mathcal{S}(X) \subseteq \mathsf{WD}(X)$
  for arbitrary singletons $\{x\}$. Accordingly, `IsRudinSet` and `IsWDSet` apply to general
  nonempty subsets $A \subseteq X$, while `closedRudinSets` and `closedWDSets` cut out the closed
  members.
- Lemma 1.5 writes $\mathcal{S}_c(X) \subseteq \mathcal{D}_c(X) \subseteq \mathsf{RD}(X) \subseteq
  \mathsf{WD}(X) \subseteq \mathsf{Irr}_c(X)$, omitting the subscript $c$ on $\mathsf{RD}_c(X)$ and
  $\mathsf{WD}_c(X)$ (cf. `[Xu-Shen-Xi-Zhao-2020-2, Proposition 6.2]`). On the $T_0$ Sierpiński
  space `Topology.WithUpperSet Bool`, `{toUpperSet true}` belongs to both `rudinSets` and `wdSets`
  but is not closed and hence does not lie in `irreducibleCloseds`
  (`singleton_true_notMem_irreducibleCloseds_withUpperSet_bool`). Both the repaired closed chain
  and the unclosed chain are proved below.
-/

@[expose] public section

open Filter Function Order Set TopologicalSpace Topology

universe u

namespace Papers.arxiv_2607_06308

/-! ### 1. Poset, Specialization, and Order-Compatible Topologies -/

section PosetAndSpecialization

/-- The family $\mathbf{Fin}\,P = \{\uparrow F : F \subseteq P \text{ nonempty finite}\}$ of upper
closures of nonempty finite subsets of a preorder $P$. -/
def finUpperSets (P : Type*) [Preorder P] : Set (Set P) :=
  {U : Set P | ∃ F : Set P, F.Nonempty ∧ F.Finite ∧ U = ↑(upperClosure F)}
theorem finUpperSets_def (P : Type*) [Preorder P] :
    finUpperSets P = {U : Set P | ∃ F : Set P, F.Nonempty ∧ F.Finite ∧ U = ↑(upperClosure F)} := rfl
@[simp, grind =] theorem mem_finUpperSets_iff {P : Type*} [Preorder P] {U : Set P} :
    U ∈ finUpperSets P ↔ ∃ F : Set P, F.Nonempty ∧ F.Finite ∧ U = ↑(upperClosure F) := Iff.rfl

/-- Characterization of `finUpperSets` via finite unions of principal upper sets `Set.Ici a`. -/
theorem mem_finUpperSets_iff_biUnion_Ici {P : Type*} [Preorder P] {U : Set P} :
    U ∈ finUpperSets P ↔ ∃ F : Set P, F.Nonempty ∧ F.Finite ∧ U = ⋃ a ∈ F, Set.Ici a := by
  rw [mem_finUpperSets_iff]
  refine exists_congr fun F ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have heq : (upperClosure F : Set P) = ⋃ a ∈ F, Set.Ici a := by
    ext x; simp only [SetLike.mem_coe, mem_upperClosure, Set.mem_iUnion, Set.mem_Ici, exists_prop]
  rw [heq]

/-- The family $\mathcal{S}_c(X) = \{\overline{\{x\}} : x \in X\}$ of closures of singletons in a
topological space $X$. -/
def singletonClosures (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {C : Set X | ∃ x : X, C = closure {x}}
theorem singletonClosures_def (X : Type*) [TopologicalSpace X] :
    singletonClosures X = {C : Set X | ∃ x : X, C = closure {x}} := rfl
@[simp, grind =] theorem mem_singletonClosures_iff {X : Type*} [TopologicalSpace X] {C : Set X} :
    C ∈ singletonClosures X ↔ ∃ x : X, C = closure {x} := Iff.rfl

/-- Every singleton closure `closure {x}` belongs to `singletonClosures X`. -/
theorem closure_singleton_mem_singletonClosures {X : Type*} [TopologicalSpace X] (x : X) :
    closure ({x} : Set X) ∈ singletonClosures X := ⟨x, rfl⟩

/-- The family $\mathcal{D}_c(X) = \{\overline{D} : D \in \mathcal{D}(X)\}$ of closures of
specialization-directed subsets of a topological space $X$. -/
def directedClosures (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {C : Set X | ∃ D : Set X, TopologicalSpace.IsDirectedSet D ∧ C = closure D}
theorem directedClosures_def (X : Type*) [TopologicalSpace X] :
    directedClosures X =
      {C : Set X | ∃ D : Set X, TopologicalSpace.IsDirectedSet D ∧ C = closure D} := rfl
@[simp, grind =] theorem mem_directedClosures_iff {X : Type*} [TopologicalSpace X] {C : Set X} :
    C ∈ directedClosures X ↔ ∃ D : Set X, TopologicalSpace.IsDirectedSet D ∧ C = closure D :=
  Iff.rfl

/-- The closure of every specialization-directed set belongs to `directedClosures X`. -/
theorem closure_mem_directedClosures {X : Type*} [TopologicalSpace X] {D : Set X}
    (hD : TopologicalSpace.IsDirectedSet D) : closure D ∈ directedClosures X := ⟨D, hD, rfl⟩

/-- A topology $\tau$ on a poset $P$ is *order-compatible* if $(P, \tau)$ is $T_0$ and its
specialization order $x \le_\tau y \iff x \in \overline{\{y\}}^\tau$ agrees with the given partial
order on $P$. -/
def IsOrderCompatible (P : Type*) [PartialOrder P] (τ : TopologicalSpace P) : Prop :=
  @T0Space P τ ∧ ∀ x y : P, x ∈ @closure P τ {y} ↔ x ≤ y
theorem isOrderCompatible_def (P : Type*) [PartialOrder P] (τ : TopologicalSpace P) :
    IsOrderCompatible P τ = (@T0Space P τ ∧ ∀ x y : P, x ∈ @closure P τ {y} ↔ x ≤ y) := rfl
@[simp, grind =] theorem isOrderCompatible_iff {P : Type*} [PartialOrder P]
    {τ : TopologicalSpace P} :
    IsOrderCompatible P τ ↔ @T0Space P τ ∧ ∀ x y : P, x ∈ @closure P τ {y} ↔ x ≤ y := Iff.rfl

/-- An order-compatible topology on a poset $P$ is $T_0$. -/
theorem IsOrderCompatible.t0Space {P : Type*} [PartialOrder P] {τ : TopologicalSpace P}
    (h : IsOrderCompatible P τ) : @T0Space P τ := h.1

/-- Under an order-compatible topology $\tau$ on $P$, the closure of `{y}` is `Set.Iic y`. -/
theorem IsOrderCompatible.closure_singleton_eq_Iic {P : Type*} [PartialOrder P]
    {τ : TopologicalSpace P} (h : IsOrderCompatible P τ) (y : P) :
    @closure P τ {y} = Set.Iic y := Set.ext fun x ↦ h.2 x y

/-- Order isomorphism between a poset $P$ and its specialization poset `Specialization P` when $P$
is equipped with an order-compatible topology $\tau$. -/
def orderIsoSpecializationOfIsOrderCompatible {P : Type*} [PartialOrder P] [τ : TopologicalSpace P]
    (h : IsOrderCompatible P τ) : P ≃o Specialization P where
  toEquiv := Specialization.toEquiv
  map_rel_iff' := by
    intro x y; rw [Specialization.toEquiv_le_toEquiv, specializes_iff_mem_closure]; exact h.2 x y
@[simp, grind =] theorem orderIsoSpecializationOfIsOrderCompatible_apply {P : Type*}
    [PartialOrder P] [τ : TopologicalSpace P] (h : IsOrderCompatible P τ) (x : P) :
    orderIsoSpecializationOfIsOrderCompatible h x = Specialization.toEquiv x := rfl
@[simp, grind =] theorem orderIsoSpecializationOfIsOrderCompatible_symm_apply {P : Type*}
    [PartialOrder P] [τ : TopologicalSpace P] (h : IsOrderCompatible P τ) (x : Specialization P) :
    (orderIsoSpecializationOfIsOrderCompatible h).symm x = Specialization.ofEquiv x := rfl

/-- A topology $\tau$ on a poset $P$ is order-compatible if and only if it lies between the upper
topology and the upper-set (Alexandroff) topology (`Topology.upperSet P ≤ τ ∧ τ ≤ Topology.upper P`,
corresponding to $\upsilon(P) \subseteq \tau \subseteq \alpha(P)$ on open sets). -/
theorem isOrderCompatible_iff_upperSet_le_and_le_upper {P : Type*} [PartialOrder P]
    {τ : TopologicalSpace P} :
    IsOrderCompatible P τ ↔ Topology.upperSet P ≤ τ ∧ τ ≤ Topology.upper P := by
  constructor
  · rintro ⟨_, hcl⟩
    refine ⟨fun U hU x y hxy hxU ↦ ?_, le_generateFrom_iff_subset_isOpen.mpr ?_⟩
    · have hxcl : x ∈ @closure P τ {y} := (hcl x y).mpr hxy
      obtain ⟨z, hzU, hzy⟩ := @mem_closure_iff P τ _ _ |>.mp hxcl U hU hxU
      exact (Set.mem_singleton_iff.mp hzy) ▸ hzU
    · rintro _ ⟨y, rfl⟩
      have heq : Set.Iic y = @closure P τ {y} := Set.ext fun x ↦ (hcl x y).symm
      rw [heq]
      exact @IsClosed.isOpen_compl P τ _ (@isClosed_closure P τ {y})
  · rintro ⟨h_upperSet, h_upper⟩
    have hcl : ∀ x y : P, x ∈ @closure P τ {y} ↔ x ≤ y := fun x y ↦ by
      constructor
      · intro hxcl
        have hIic_closed : @IsClosed P τ (Set.Iic y) :=
          (@isOpen_compl_iff P (Set.Iic y) τ).mp (h_upper _ (GenerateOpen.basic _ ⟨y, rfl⟩))
        exact (@closure_minimal P τ {y} (Set.Iic y) (Set.singleton_subset_iff.mpr le_rfl)
          hIic_closed) hxcl
      · intro hxy
        rw [@mem_closure_iff P τ]
        intro U hU hxU
        have hUup : IsUpperSet U := h_upperSet U hU
        exact ⟨y, hUup hxy hxU, Set.mem_singleton y⟩
    refine ⟨(@t0Space_iff_inseparable P τ).mpr fun x y hxy ↦ ?_, hcl⟩
    have heq : @closure P τ {x} = @closure P τ {y} :=
      (@inseparable_iff_closure_eq P τ x y).mp hxy
    have hIic : Set.Iic x = Set.Iic y := by
      ext z
      rw [Set.mem_Iic, ← hcl z x, heq, hcl z y, Set.mem_Iic]
    exact Iic_injective hIic

/-- Open-set inclusion form of `isOrderCompatible_iff_upperSet_le_and_le_upper`: $\tau$ is
order-compatible on $P$ iff every $\upsilon(P)$-open set is $\tau$-open and every $\tau$-open set
is an upper set. -/
theorem isOrderCompatible_iff_isOpen_subset {P : Type*} [PartialOrder P]
    {τ : TopologicalSpace P} :
    IsOrderCompatible P τ ↔
      {U : Set P | @IsOpen P (Topology.upper P) U} ⊆ {U : Set P | @IsOpen P τ U} ∧
        {U : Set P | @IsOpen P τ U} ⊆ {U : Set P | IsUpperSet U} := by
  rw [isOrderCompatible_iff_upperSet_le_and_le_upper, and_comm]
  rfl

/-- The upper topology $\upsilon(P)$ on any poset $P$ is order-compatible. -/
theorem isOrderCompatible_upper (P : Type*) [PartialOrder P] :
    IsOrderCompatible P (Topology.upper P) := by
  rw [isOrderCompatible_iff_upperSet_le_and_le_upper]
  refine ⟨?_, le_rfl⟩
  intro U hU
  exact Topology.IsUpper.isUpperSet_of_isOpen (α := Topology.WithUpper P) hU

private lemma isOpen_scott_univ_iff {Q : Type*} [Preorder Q] {U : Set Q} :
    @IsOpen Q (Topology.scott Q Set.univ) U ↔ IsUpperSet U ∧ DirSupInacc U := by
  change IsOpen (Topology.WithScott.ofScott ⁻¹' U) ↔ IsUpperSet U ∧ DirSupInacc U
  rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ),
    dirSupInaccOn_univ]
  rfl

/-- The Scott topology $\sigma(P)$ on any poset $P$ is order-compatible. -/
theorem isOrderCompatible_scott (P : Type*) [PartialOrder P] :
    IsOrderCompatible P (Topology.scott P Set.univ) := by
  rw [isOrderCompatible_iff_upperSet_le_and_le_upper]
  refine ⟨Topology.upperSet_le_scott, le_generateFrom_iff_subset_isOpen.mpr ?_⟩
  rintro _ ⟨y, rfl⟩
  change IsOpen ((Set.Iic (Topology.WithScott.toScott y))ᶜ : Set (Topology.WithScott P))
  exact isClosed_Iic.isOpen_compl

/-- The upper-set (Alexandroff) topology $\alpha(P)$ on any poset $P$ is order-compatible. -/
theorem isOrderCompatible_upperSet (P : Type*) [PartialOrder P] :
    IsOrderCompatible P (Topology.upperSet P) := by
  rw [isOrderCompatible_iff_upperSet_le_and_le_upper]
  exact ⟨le_rfl, (isOrderCompatible_iff_upperSet_le_and_le_upper.mp (isOrderCompatible_upper P)).1⟩

/-- A topology $\delta$ on a poset $P$ is an *order-compatible $d$-topology* if $\delta$ is
order-compatible on $P$ and $(P, \delta)$ is a $d$-space. -/
def IsOrderCompatibleDTopology (P : Type*) [PartialOrder P] (δ : TopologicalSpace P) : Prop :=
  IsOrderCompatible P δ ∧ @TopologicalSpace.IsDSpace P δ
theorem isOrderCompatibleDTopology_def (P : Type*) [PartialOrder P] (δ : TopologicalSpace P) :
    IsOrderCompatibleDTopology P δ = (IsOrderCompatible P δ ∧ @TopologicalSpace.IsDSpace P δ) := rfl
@[simp, grind =] theorem isOrderCompatibleDTopology_iff {P : Type*} [PartialOrder P]
    {δ : TopologicalSpace P} :
    IsOrderCompatibleDTopology P δ ↔ IsOrderCompatible P δ ∧ @TopologicalSpace.IsDSpace P δ :=
  Iff.rfl

private lemma isOpen_scott_specialization_iff_of_isOrderCompatible {P : Type*} [PartialOrder P]
    [δ : TopologicalSpace P] (hcompat : IsOrderCompatible P δ) (U : Set P) :
    @IsOpen (Specialization P) (Topology.scott (Specialization P) Set.univ)
        (Specialization.ofEquiv ⁻¹' U) ↔
      @IsOpen P (Topology.scott P Set.univ) U := by
  let e : P ≃o Specialization P := orderIsoSpecializationOfIsOrderCompatible hcompat
  rw [isOpen_scott_univ_iff, isOpen_scott_univ_iff]
  refine and_congr ⟨fun h _ _ hab ha ↦ h (e.map_rel_iff.mpr hab) ha,
    fun h _ _ hab ha ↦ h (e.symm.map_rel_iff.mpr hab) ha⟩
    ⟨fun hinacc D hDne hDdir u hu huU ↦ ?_, fun hinacc S hSne hSdir u hu huU ↦ ?_⟩
  · obtain ⟨_, ⟨d, hdD, rfl⟩, hdU⟩ := hinacc (hDne.image e)
      (directedOn_image.mpr (hDdir.mono fun _ _ h ↦ e.monotone h)) (e.isLUB_image.mpr hu) huU
    exact ⟨d, hdD, hdU⟩
  · obtain ⟨_, ⟨s, hsS, rfl⟩, hsU⟩ := hinacc (hSne.image e.symm)
      (directedOn_image.mpr (hSdir.mono fun _ _ h ↦ e.symm.monotone h))
      (e.symm.isLUB_image.mpr hu) huU
    exact ⟨s, hsS, hsU⟩

private lemma isOrderCompatibleDTopology_iff_scott_and_upper_aux {P : Type*} [PartialOrder P]
    [δ : TopologicalSpace P] :
    IsOrderCompatibleDTopology P δ ↔
      Order.IsDirectedComplete P ∧ Topology.scott P Set.univ ≤ δ ∧ δ ≤ Topology.upper P := by
  constructor
  · rintro ⟨hcompat, hd⟩
    obtain ⟨hdc_spec, hscott_spec⟩ :=
      TopologicalSpace.isDSpace_iff_isDirectedComplete_and_isOpen_scott.mp hd
    exact ⟨(Order.isDirectedComplete_iff_of_orderIso
      (orderIsoSpecializationOfIsOrderCompatible hcompat)).mpr hdc_spec,
      fun U hU ↦ (isOpen_scott_specialization_iff_of_isOrderCompatible hcompat U).mp
        (hscott_spec U hU),
      (isOrderCompatible_iff_upperSet_le_and_le_upper.mp hcompat).2⟩
  · rintro ⟨hdc, hscott, hup⟩
    have hcompat : IsOrderCompatible P δ := isOrderCompatible_iff_upperSet_le_and_le_upper.mpr
      ⟨Topology.upperSet_le_scott.trans hscott, hup⟩
    exact ⟨hcompat, TopologicalSpace.isDSpace_iff_isDirectedComplete_and_isOpen_scott.mpr
      ⟨(Order.isDirectedComplete_iff_of_orderIso
        (orderIsoSpecializationOfIsOrderCompatible hcompat)).mp hdc,
       fun U hU ↦ (isOpen_scott_specialization_iff_of_isOrderCompatible hcompat U).mpr
         (hscott U hU)⟩⟩

/-- A topology $\delta$ on a poset $P$ is an order-compatible $d$-topology if and only if $P$ is a
directed-complete poset and $\delta$ lies between the upper topology and the Scott topology
(`Topology.scott P Set.univ ≤ δ ∧ δ ≤ Topology.upper P`, corresponding to
$\upsilon(P) \subseteq \delta \subseteq \sigma(P)$ on open sets). -/
theorem isOrderCompatibleDTopology_iff_scott_and_upper {P : Type*} [PartialOrder P]
    {δ : TopologicalSpace P} :
    IsOrderCompatibleDTopology P δ ↔
      Order.IsDirectedComplete P ∧ Topology.scott P Set.univ ≤ δ ∧ δ ≤ Topology.upper P :=
  @isOrderCompatibleDTopology_iff_scott_and_upper_aux P _ δ

/-- On any directed-complete poset $P$, the Scott topology $\sigma(P)$ is an order-compatible
$d$-topology. -/
theorem isOrderCompatibleDTopology_scott (P : Type*) [PartialOrder P]
    [Order.IsDirectedComplete P] :
    IsOrderCompatibleDTopology P (Topology.scott P Set.univ) :=
  isOrderCompatibleDTopology_iff_scott_and_upper.mpr
    ⟨‹_›, le_rfl, (isOrderCompatible_iff_upperSet_le_and_le_upper.mp (isOrderCompatible_scott P)).2⟩

end PosetAndSpecialization

/-! ### 2. Directed-Closure Characterization of $d$-Spaces and Filtered Rudin Lemma -/

section DSpaceAndFilteredRudin

/-- Every singleton closure belongs to `directedClosures X`. -/
theorem singletonClosures_subset_directedClosures (X : Type*) [TopologicalSpace X] :
    singletonClosures X ⊆ directedClosures X := by
  rintro _ ⟨x, rfl⟩; exact ⟨{x}, TopologicalSpace.isDirectedSet_singleton x, rfl⟩

/-- A topological space $X$ is a $d$-space if and only if $\mathcal{D}_c(X) = \mathcal{S}_c(X)$. -/
theorem isDSpace_iff_directedClosures_eq_singletonClosures {X : Type*} [TopologicalSpace X] :
    TopologicalSpace.IsDSpace X ↔ directedClosures X = singletonClosures X := by
  rw [TopologicalSpace.isDSpace_iff]; constructor
  · intro hD; refine Set.Subset.antisymm ?_ (singletonClosures_subset_directedClosures X)
    rintro _ ⟨D, hDdir, rfl⟩; obtain ⟨x, hx⟩ := hD hDdir; exact ⟨x, hx.def.symm⟩
  · intro heq D hDdir
    obtain ⟨x, hx⟩ : closure D ∈ singletonClosures X := heq ▸ closure_mem_directedClosures hDdir
    exact ⟨x, hx.symm⟩

/-- Characterization of well-filteredness using filtered subfamilies of $Q(X)$
(`TopologicalSpace.nonemptyCompactSaturateds X`). -/
theorem isWellFilteredSpace_iff_nonemptyCompactSaturateds {X : Type*} [TopologicalSpace X] :
    TopologicalSpace.IsWellFilteredSpace X ↔
      ∀ ⦃U : Set X⦄, IsOpen U → ∀ ⦃𝒦 : Set (Set X)⦄, TopologicalSpace.IsFilteredFamily 𝒦 →
        𝒦 ⊆ TopologicalSpace.nonemptyCompactSaturateds X → ⋂₀ 𝒦 ⊆ U → ∃ K ∈ 𝒦, K ⊆ U := by
  rw [TopologicalSpace.isWellFilteredSpace_iff]
  refine ⟨fun hWF _ hU _ h𝒦 hsub hInter ↦ hWF h𝒦 (fun K hK ↦ (hsub hK).2) hU hInter,
    fun hWF ℱ hℱ hK U hU hInter ↦ ?_⟩
  by_cases hemp : (∅ : Set X) ∈ ℱ
  · exact ⟨∅, hemp, Set.empty_subset U⟩
  · exact hWF hU hℱ (fun K hKmem ↦
      ⟨Set.nonempty_iff_ne_empty.mpr fun hKe ↦ hemp (hKe ▸ hKmem), hK K hKmem⟩) hInter

/-- **Filtered Topological Rudin Lemma**: if $\mathcal{K} \subseteq Q(X)$ is a filtered family of
nonempty compact saturated subsets of $X$, then every closed set $C \in M(\mathcal{K})$ meeting all
members of $\mathcal{K}$ contains a minimal closed hitting set $A \in m(\mathcal{K})$, which is
moreover irreducible and closed. -/
theorem exists_minimalHitCloseds_isIrreducible_subset {X : Type*} [TopologicalSpace X]
    {𝒦 : Set (Set X)} (hfilt : TopologicalSpace.IsFilteredFamily 𝒦)
    (h𝒦 : 𝒦 ⊆ TopologicalSpace.nonemptyCompactSaturateds X)
    {C : Set X} (hC : C ∈ TopologicalSpace.hitCloseds 𝒦) :
    ∃ A ∈ TopologicalSpace.minimalHitCloseds 𝒦, IsIrreducible A ∧ IsClosed A ∧ A ⊆ C := by
  obtain ⟨A, hAmin, hAC⟩ :=
    TopologicalSpace.exists_minimalHitCloseds_subset (fun K hK ↦ (h𝒦 hK).2.isCompact) hC
  exact ⟨A, hAmin, TopologicalSpace.isIrreducible_of_mem_minimalHitCloseds hfilt hAmin,
    TopologicalSpace.isClosed_of_mem_minimalHitCloseds hAmin, hAC⟩

end DSpaceAndFilteredRudin

/-! ### 3. Rudin Sets, Well-Filtered Determined Sets, Inclusion Chains, and Sierpiński Witness -/

section RudinAndWDSets

/-- A subset $A \subseteq X$ is a *Rudin set* if $A$ is nonempty and there exists a filtered family
$\mathcal{K} \subseteq Q(X)$ of nonempty compact saturated sets such that
$\overline{A} \in m(\mathcal{K})$. -/
def IsRudinSet {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  A.Nonempty ∧ ∃ 𝒦 : Set (Set X), TopologicalSpace.IsFilteredFamily 𝒦 ∧
    𝒦 ⊆ TopologicalSpace.nonemptyCompactSaturateds X ∧
      closure A ∈ TopologicalSpace.minimalHitCloseds 𝒦
theorem isRudinSet_def {X : Type*} [TopologicalSpace X] (A : Set X) :
    IsRudinSet A = (A.Nonempty ∧ ∃ 𝒦 : Set (Set X), TopologicalSpace.IsFilteredFamily 𝒦 ∧
      𝒦 ⊆ TopologicalSpace.nonemptyCompactSaturateds X ∧
        closure A ∈ TopologicalSpace.minimalHitCloseds 𝒦) := rfl
@[simp, grind =] theorem isRudinSet_iff {X : Type*} [TopologicalSpace X] {A : Set X} :
    IsRudinSet A ↔ A.Nonempty ∧ ∃ 𝒦 : Set (Set X), TopologicalSpace.IsFilteredFamily 𝒦 ∧
      𝒦 ⊆ TopologicalSpace.nonemptyCompactSaturateds X ∧
        closure A ∈ TopologicalSpace.minimalHitCloseds 𝒦 := Iff.rfl

/-- `IsRudinSet` coincides with `TopologicalSpace.IsKFSet` because membership of $\overline{A}$ in
$m(\mathcal{F})$ forces every $K \in \mathcal{F}$ to meet $\overline{A}$ and hence be nonempty. -/
theorem isRudinSet_iff_isKFSet {X : Type*} [TopologicalSpace X] {A : Set X} :
    IsRudinSet A ↔ TopologicalSpace.IsKFSet A := by
  rw [isRudinSet_iff, TopologicalSpace.isKFSet_iff]
  refine and_congr_right fun _ ↦ exists_congr fun 𝒦 ↦ and_congr_right fun _ ↦
    ⟨fun ⟨hsub, hmin⟩ ↦ ⟨fun K hK ↦ (hsub hK).2, hmin⟩, fun ⟨hK, hmin⟩ ↦
      ⟨fun K hKmem ↦ ⟨(hmin.prop.2 K hKmem).mono Set.inter_subset_right, hK K hKmem⟩, hmin⟩⟩

/-- The family $\mathsf{RD}(X)$ of all Rudin subsets of $X$. -/
def rudinSets (X : Type*) [TopologicalSpace X] : Set (Set X) := {A : Set X | IsRudinSet A}
theorem rudinSets_def (X : Type*) [TopologicalSpace X] :
    rudinSets X = {A : Set X | IsRudinSet A} := rfl
@[simp, grind =] theorem mem_rudinSets_iff {X : Type*} [TopologicalSpace X] {A : Set X} :
    A ∈ rudinSets X ↔ IsRudinSet A := Iff.rfl

/-- The family $\mathsf{RD}_c(X)$ of all closed Rudin subsets of $X$. -/
def closedRudinSets (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {A : Set X | IsClosed A ∧ IsRudinSet A}
theorem closedRudinSets_def (X : Type*) [TopologicalSpace X] :
    closedRudinSets X = {A : Set X | IsClosed A ∧ IsRudinSet A} := rfl
@[simp, grind =] theorem mem_closedRudinSets_iff {X : Type*} [TopologicalSpace X] {A : Set X} :
    A ∈ closedRudinSets X ↔ IsClosed A ∧ IsRudinSet A := Iff.rfl

/-- A subset $A$ is a Rudin set if and only if its closure $\overline{A}$ is a Rudin set. -/
theorem isRudinSet_closure_iff {X : Type*} [TopologicalSpace X] {A : Set X} :
    IsRudinSet (closure A) ↔ IsRudinSet A := by
  rw [isRudinSet_iff_isKFSet, isRudinSet_iff_isKFSet, TopologicalSpace.isKFSet_closure_iff]

/-- Closed Rudin sets are precisely the closures of Rudin sets:
$\mathsf{RD}_c(X) = \{\overline{A} : A \in \mathsf{RD}(X)\}$. -/
theorem closedRudinSets_eq_image_closure (X : Type*) [TopologicalSpace X] :
    closedRudinSets X = closure '' rudinSets X := by
  ext C; simp only [mem_closedRudinSets_iff, Set.mem_image, mem_rudinSets_iff]
  exact ⟨fun ⟨hcl, hr⟩ ↦ ⟨C, hr, hcl.closure_eq⟩,
    fun ⟨_, hr, hEq⟩ ↦ hEq ▸ ⟨isClosed_closure, isRudinSet_closure_iff.mpr hr⟩⟩

/-- A subset $A \subseteq X$ is a *well-filtered determined set* ($\mathsf{WD}$ set) if for every
well-filtered $T_0$ space $Y$ in the same universe and every continuous map $f : X \to Y$, there is
a unique point $y \in Y$ such that $\overline{f(A)} = \overline{\{y\}}$. -/
def IsWDSet {X : Type u} [TopologicalSpace X] (A : Set X) : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [T0Space Y] [TopologicalSpace.IsWellFilteredSpace Y]
    (f : X → Y), Continuous f → ∃! y : Y, closure (f '' A) = closure {y}
theorem isWDSet_def {X : Type u} [TopologicalSpace X] (A : Set X) :
    IsWDSet A =
      (∀ (Y : Type u) [TopologicalSpace Y] [T0Space Y] [TopologicalSpace.IsWellFilteredSpace Y]
        (f : X → Y), Continuous f → ∃! y : Y, closure (f '' A) = closure {y}) := rfl
@[simp, grind =] theorem isWDSet_iff {X : Type u} [TopologicalSpace X] {A : Set X} :
    IsWDSet A ↔
      ∀ (Y : Type u) [TopologicalSpace Y] [T0Space Y] [TopologicalSpace.IsWellFilteredSpace Y]
        (f : X → Y), Continuous f → ∃! y : Y, closure (f '' A) = closure {y} := Iff.rfl

/-- Every well-filtered determined subset is nonempty. -/
theorem IsWDSet.nonempty {X : Type u} [TopologicalSpace X] {A : Set X} (hA : IsWDSet A) :
    A.Nonempty := by
  have : QuasiSober (ULift.{u} PUnit) := TopologicalSpace.quasiSober_of_finite
  have : TopologicalSpace.IsWellFilteredSpace (ULift.{u} PUnit) :=
    TopologicalSpace.IsWellFilteredSpace.of_quasiSober
  obtain ⟨y, hy, _⟩ := hA (ULift.{u} PUnit) (fun _ ↦ ULift.up PUnit.unit) continuous_const
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hy_mem : y ∈ closure ({y} : Set (ULift.{u} PUnit)) := subset_closure (Set.mem_singleton y)
  rw [← hy, hemp, Set.image_empty, closure_empty] at hy_mem; exact hy_mem

/-- Taking closure preserves and reflects `IsWDSet`. -/
theorem isWDSet_closure_iff {X : Type u} [TopologicalSpace X] {A : Set X} :
    IsWDSet (closure A) ↔ IsWDSet A := by
  constructor <;> intro hA Y _ _ _ f hf <;> simpa only [closure_image_closure hf] using hA Y f hf

/-- Continuous images preserve `IsWDSet`. -/
theorem IsWDSet.image {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : Continuous f) {A : Set X} (hA : IsWDSet A) : IsWDSet (f '' A) := by
  intro Z _ _ _ g hg; simpa only [← Set.image_comp] using hA Z (g ∘ f) (hg.comp hf)

/-- Every well-filtered determined subset is topologically irreducible. -/
theorem IsWDSet.isIrreducible {X : Type u} [TopologicalSpace X] {A : Set X} (hA : IsWDSet A) :
    IsIrreducible A := by
  refine TopologicalSpace.SubsetSelection.IsHDetermined.isIrreducible
    TopologicalSpace.SubsetSelection.isIrreducible_irreducible fun Y _ _ hY f hf ↦ ?_
  have : QuasiSober Y :=
    TopologicalSpace.SubsetSelection.isHSober_irreducible_iff_quasiSober.mp hY
  have : TopologicalSpace.IsWellFilteredSpace Y :=
    TopologicalSpace.IsWellFilteredSpace.of_quasiSober
  obtain ⟨y, hy, _⟩ := hA Y f hf; exact ⟨y, hy.symm⟩

/-- Every Rudin set is a well-filtered determined set. -/
theorem IsRudinSet.isWDSet {X : Type u} [TopologicalSpace X] {A : Set X} (hA : IsRudinSet A) :
    IsWDSet A := by
  intro Y _ _ hWF f hf
  obtain ⟨y, hy⟩ := (TopologicalSpace.isWellFilteredSpace_iff_forall_isKFSet.mp hWF)
    ((isRudinSet_iff_isKFSet.mp hA).image hf)
  exact ⟨y, hy.def.symm, fun _ hz ↦ (inseparable_iff_closure_eq.mpr (hz.symm.trans hy.def.symm)).eq⟩

/-- The family $\mathsf{WD}(X)$ of all well-filtered determined subsets of $X$. -/
def wdSets (X : Type u) [TopologicalSpace X] : Set (Set X) := {A : Set X | IsWDSet A}
theorem wdSets_def (X : Type u) [TopologicalSpace X] : wdSets X = {A : Set X | IsWDSet A} := rfl
@[simp, grind =] theorem mem_wdSets_iff {X : Type u} [TopologicalSpace X] {A : Set X} :
    A ∈ wdSets X ↔ IsWDSet A := Iff.rfl

/-- The family $\mathsf{WD}_c(X)$ of all closed well-filtered determined subsets of $X$. -/
def closedWDSets (X : Type u) [TopologicalSpace X] : Set (Set X) :=
  {A : Set X | IsClosed A ∧ IsWDSet A}
theorem closedWDSets_def (X : Type u) [TopologicalSpace X] :
    closedWDSets X = {A : Set X | IsClosed A ∧ IsWDSet A} := rfl
@[simp, grind =] theorem mem_closedWDSets_iff {X : Type u} [TopologicalSpace X] {A : Set X} :
    A ∈ closedWDSets X ↔ IsClosed A ∧ IsWDSet A := Iff.rfl

/-- Closed well-filtered determined sets are precisely the closures of well-filtered determined
sets: $\mathsf{WD}_c(X) = \{\overline{A} : A \in \mathsf{WD}(X)\}$. -/
theorem closedWDSets_eq_image_closure (X : Type u) [TopologicalSpace X] :
    closedWDSets X = closure '' wdSets X := by
  ext C; simp only [mem_closedWDSets_iff, Set.mem_image, mem_wdSets_iff]
  exact ⟨fun ⟨hcl, hw⟩ ↦ ⟨C, hw, hcl.closure_eq⟩,
    fun ⟨_, hw, hEq⟩ ↦ hEq ▸ ⟨isClosed_closure, isWDSet_closure_iff.mpr hw⟩⟩

/-- Unclosed inclusion: every singleton subset is specialization-directed. -/
theorem singletons_subset_isDirectedSet (X : Type*) [TopologicalSpace X] :
    {A : Set X | ∃ x : X, A = {x}} ⊆ {A : Set X | TopologicalSpace.IsDirectedSet A} := by
  rintro _ ⟨x, rfl⟩; exact TopologicalSpace.isDirectedSet_singleton x

/-- Unclosed inclusion: every specialization-directed subset is a Rudin set. -/
theorem isDirectedSet_subset_rudinSets (X : Type*) [TopologicalSpace X] :
    {A : Set X | TopologicalSpace.IsDirectedSet A} ⊆ rudinSets X :=
  fun _ hD ↦ isRudinSet_iff_isKFSet.mpr hD.isKFSet

/-- Unclosed inclusion: every Rudin set is a well-filtered determined set. -/
theorem rudinSets_subset_wdSets (X : Type u) [TopologicalSpace X] : rudinSets X ⊆ wdSets X :=
  fun _ hA ↦ hA.isWDSet

/-- Unclosed inclusion: every well-filtered determined set is irreducible. -/
theorem wdSets_subset_isIrreducible (X : Type u) [TopologicalSpace X] :
    wdSets X ⊆ {A : Set X | IsIrreducible A} := fun _ hA ↦ hA.isIrreducible

/-- Closed inclusion: $\mathcal{D}_c(X) \subseteq \mathsf{RD}_c(X)$. -/
theorem directedClosures_subset_closedRudinSets (X : Type*) [TopologicalSpace X] :
    directedClosures X ⊆ closedRudinSets X := by
  rintro _ ⟨D, hD, rfl⟩
  exact ⟨isClosed_closure, isRudinSet_closure_iff.mpr (isDirectedSet_subset_rudinSets X hD)⟩

/-- Closed inclusion: $\mathsf{RD}_c(X) \subseteq \mathsf{WD}_c(X)$. -/
theorem closedRudinSets_subset_closedWDSets (X : Type u) [TopologicalSpace X] :
    closedRudinSets X ⊆ closedWDSets X := fun _ ⟨hcl, hrud⟩ ↦ ⟨hcl, hrud.isWDSet⟩

/-- Closed inclusion: $\mathsf{WD}_c(X) \subseteq \mathsf{Irr}_c(X)$. -/
theorem closedWDSets_subset_irreducibleCloseds (X : Type u) [TopologicalSpace X] :
    closedWDSets X ⊆ TopologicalSpace.irreducibleCloseds X :=
  fun _ ⟨hcl, hwd⟩ ↦ ⟨hcl, hwd.isIrreducible⟩

/-- Concrete Sierpiński witness: `{toUpperSet true}` is a Rudin set in
`Topology.WithUpperSet Bool`. -/
theorem singleton_true_mem_rudinSets_withUpperSet_bool :
    ({Topology.WithUpperSet.toUpperSet true} : Set (Topology.WithUpperSet Bool)) ∈
      rudinSets (Topology.WithUpperSet Bool) :=
  isDirectedSet_subset_rudinSets _ (singletons_subset_isDirectedSet _ ⟨_, rfl⟩)

/-- Concrete Sierpiński witness: `{toUpperSet true}` is a $\mathsf{WD}$ set in
`Topology.WithUpperSet Bool`. -/
theorem singleton_true_mem_wdSets_withUpperSet_bool :
    ({Topology.WithUpperSet.toUpperSet true} : Set (Topology.WithUpperSet Bool)) ∈
      wdSets (Topology.WithUpperSet Bool) :=
  rudinSets_subset_wdSets _ singleton_true_mem_rudinSets_withUpperSet_bool

/-- Concrete Sierpiński witness: `{toUpperSet true}` is not closed in
`Topology.WithUpperSet Bool`. -/
theorem not_isClosed_singleton_true_withUpperSet_bool :
    ¬ IsClosed ({Topology.WithUpperSet.toUpperSet true} : Set (Topology.WithUpperSet Bool)) := by
  intro hcl
  have hmem : Topology.WithUpperSet.toUpperSet false ∈
      closure ({Topology.WithUpperSet.toUpperSet true} : Set (Topology.WithUpperSet Bool)) := by
    rw [Topology.IsUpperSet.closure_singleton, Set.mem_Iic]; exact Bool.false_le true
  rw [hcl.closure_eq, Set.mem_singleton_iff] at hmem
  exact Bool.false_ne_true (Topology.WithUpperSet.toUpperSet.injective hmem)

/-- Concrete Sierpiński witness: `{toUpperSet true}` does not belong to `irreducibleCloseds` of
`Topology.WithUpperSet Bool`, showing that the closedness subscript $c$ in
$\mathsf{RD}_c(X) \subseteq \mathsf{WD}_c(X) \subseteq \mathsf{Irr}_c(X)$ cannot be omitted. -/
theorem singleton_true_notMem_irreducibleCloseds_withUpperSet_bool :
    ({Topology.WithUpperSet.toUpperSet true} : Set (Topology.WithUpperSet Bool)) ∉
      TopologicalSpace.irreducibleCloseds (Topology.WithUpperSet Bool) :=
  fun h ↦ not_isClosed_singleton_true_withUpperSet_bool h.1

/-- Concrete Sierpiński witness: `wdSets (Topology.WithUpperSet Bool)` is not contained in
`irreducibleCloseds (Topology.WithUpperSet Bool)`. -/
theorem not_wdSets_subset_irreducibleCloseds_withUpperSet_bool :
    ¬ (wdSets (Topology.WithUpperSet Bool) ⊆
        TopologicalSpace.irreducibleCloseds (Topology.WithUpperSet Bool)) :=
  fun hsub ↦ singleton_true_notMem_irreducibleCloseds_withUpperSet_bool
    (hsub singleton_true_mem_wdSets_withUpperSet_bool)

end RudinAndWDSets

/-! ### 4. Characterizations of Well-Filtered Spaces and Hierarchy -/

section WellFilteredCharacterizations

/-- A topological space $X$ is well-filtered if and only if
$\mathsf{RD}_c(X) = \mathcal{S}_c(X)$. -/
theorem isWellFilteredSpace_iff_closedRudinSets_eq_singletonClosures {X : Type u}
    [TopologicalSpace X] :
    TopologicalSpace.IsWellFilteredSpace X ↔ closedRudinSets X = singletonClosures X := by
  rw [TopologicalSpace.isWellFilteredSpace_iff_forall_isKFSet]; constructor
  · intro hWF
    refine Set.Subset.antisymm ?_
      ((singletonClosures_subset_directedClosures X).trans
        (directedClosures_subset_closedRudinSets X))
    rintro C ⟨hCcl, hCrud⟩; obtain ⟨x, hx⟩ := hWF (isRudinSet_iff_isKFSet.mp hCrud)
    exact ⟨x, hCcl.closure_eq.symm.trans hx.def.symm⟩
  · intro heq A hAKF
    obtain ⟨x, hx⟩ : closure A ∈ singletonClosures X :=
      heq ▸ ⟨isClosed_closure, isRudinSet_closure_iff.mpr (isRudinSet_iff_isKFSet.mpr hAKF)⟩
    exact ⟨x, hx.symm⟩

/-- A $T_0$ space $X$ is well-filtered if and only if $\mathsf{WD}_c(X) = \mathcal{S}_c(X)$. -/
theorem isWellFilteredSpace_iff_closedWDSets_eq_singletonClosures {X : Type u}
    [TopologicalSpace X] [T0Space X] :
    TopologicalSpace.IsWellFilteredSpace X ↔ closedWDSets X = singletonClosures X := by
  constructor
  · intro hWF
    refine Set.Subset.antisymm ?_
      (((singletonClosures_subset_directedClosures X).trans
          (directedClosures_subset_closedRudinSets X)).trans
        (closedRudinSets_subset_closedWDSets X))
    rintro C ⟨hCcl, hCwd⟩; obtain ⟨x, hx, _⟩ := hCwd X id continuous_id
    rw [Set.image_id, hCcl.closure_eq] at hx; exact ⟨x, hx⟩
  · intro heq; rw [isWellFilteredSpace_iff_closedRudinSets_eq_singletonClosures]
    exact Set.Subset.antisymm ((closedRudinSets_subset_closedWDSets X).trans heq.subset)
      ((singletonClosures_subset_directedClosures X).trans
        (directedClosures_subset_closedRudinSets X))

/-- For a $T_0$ space $X$, $\mathsf{WD}_c(X) = \mathcal{S}_c(X)$ holds if and only if
$\mathsf{RD}_c(X) = \mathcal{S}_c(X)$. -/
theorem closedWDSets_eq_singletonClosures_iff_closedRudinSets_eq_singletonClosures {X : Type u}
    [TopologicalSpace X] [T0Space X] :
    closedWDSets X = singletonClosures X ↔ closedRudinSets X = singletonClosures X :=
  isWellFilteredSpace_iff_closedWDSets_eq_singletonClosures.symm.trans
    isWellFilteredSpace_iff_closedRudinSets_eq_singletonClosures

/-- Three-way characterization of well-filtered $T_0$ spaces:
(1) `IsWellFilteredSpace X`, (2) `closedWDSets X = singletonClosures X`, and
(3) `closedRudinSets X = singletonClosures X`. -/
theorem isWellFilteredSpace_tfae (X : Type u) [TopologicalSpace X] [T0Space X] :
    List.TFAE [TopologicalSpace.IsWellFilteredSpace X, closedWDSets X = singletonClosures X,
      closedRudinSets X = singletonClosures X] := by
  tfae_have 1 ↔ 2 := isWellFilteredSpace_iff_closedWDSets_eq_singletonClosures
  tfae_have 1 ↔ 3 := isWellFilteredSpace_iff_closedRudinSets_eq_singletonClosures
  tfae_finish

/-- Every quasi-sober space (in particular, every sober $T_0$ space) is well-filtered. -/
theorem isWellFilteredSpace_of_quasiSober {X : Type*} [TopologicalSpace X] [QuasiSober X] :
    TopologicalSpace.IsWellFilteredSpace X := TopologicalSpace.IsWellFilteredSpace.of_quasiSober

/-- Every well-filtered space is a $d$-space. -/
theorem isDSpace_of_isWellFilteredSpace {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.IsWellFilteredSpace X] : TopologicalSpace.IsDSpace X :=
  TopologicalSpace.IsDSpace.of_isWellFilteredSpace

end WellFilteredCharacterizations

/-! ### 5. Noetherian Posets and Alexandroff Topologies -/

section NoetherianPoset

/-- A poset $P$ is *Noetherian* (satisfies the ascending chain condition) if every nonempty chain
in $P$ has a greatest element. -/
def IsNoetherianPoset (P : Type*) [PartialOrder P] : Prop :=
  ∀ C : Set P, C.Nonempty → IsChain (· ≤ ·) C → ∃ m ∈ C, ∀ x ∈ C, x ≤ m
theorem isNoetherianPoset_def (P : Type*) [PartialOrder P] :
    IsNoetherianPoset P =
      (∀ C : Set P, C.Nonempty → IsChain (· ≤ ·) C → ∃ m ∈ C, ∀ x ∈ C, x ≤ m) := rfl
@[simp, grind =] theorem isNoetherianPoset_iff {P : Type*} [PartialOrder P] :
    IsNoetherianPoset P ↔
      ∀ C : Set P, C.Nonempty → IsChain (· ≤ ·) C → ∃ m ∈ C, ∀ x ∈ C, x ≤ m := Iff.rfl

/-- A poset $P$ is Noetherian if and only if its strict greater-than relation is well-founded
(`WellFoundedGT P`). -/
theorem isNoetherianPoset_iff_wellFoundedGT {P : Type*} [PartialOrder P] :
    IsNoetherianPoset P ↔ WellFoundedGT P := by
  constructor
  · intro hnoeth
    change WellFoundedLT Pᵒᵈ
    rw [← Set.isWF_univ_iff, Set.isWF_iff_no_descending_seq]
    intro f hf _
    have hg : StrictMono (fun n : ℕ ↦ OrderDual.ofDual (f n)) := fun _ _ hab ↦ hf hab
    let C : Set P := Set.range (fun n : ℕ ↦ OrderDual.ofDual (f n))
    have hCchain : IsChain (· ≤ ·) C := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
      exact (le_total i j).imp (fun h ↦ hg.monotone h) (fun h ↦ hg.monotone h)
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hnoeth C ⟨OrderDual.ofDual (f 0), 0, rfl⟩ hCchain
    exact lt_irrefl _ ((hg (Nat.lt_succ_self k)).trans_le (hk _ ⟨k + 1, rfl⟩))
  · intro hwf C hCne hCchain
    obtain ⟨m, hmC, hmax⟩ := hwf.has_min C hCne
    refine ⟨m, hmC, fun x hxC ↦ ?_⟩
    rcases hCchain.total hxC hmC with hxm | hmx
    · exact hxm
    · exact (eq_of_le_of_not_lt hmx (hmax x hxC)).symm.le

/-- For any poset $P$, `Topology.WithUpperSet P` ($(P, \alpha(P))$) is a $T_0$ space. -/
theorem t0Space_withUpperSet (P : Type*) [PartialOrder P] :
    T0Space (Topology.WithUpperSet P) := by
  refine (t0Space_iff_inseparable _).mpr fun x y hxy ↦ ?_
  have hyx : y ≤ x := Topology.IsUpperSet.specializes_iff_le.mp hxy.specializes
  have hxy' : x ≤ y := Topology.IsUpperSet.specializes_iff_le.mp hxy.symm.specializes
  exact Topology.WithUpperSet.ofUpperSet_inj.mp (le_antisymm hxy' hyx)

/-- Local `T0Space` instance on `Topology.WithUpperSet P` for a partial order $P$. -/
local instance instT0SpaceWithUpperSet (P : Type*) [PartialOrder P] :
    T0Space (Topology.WithUpperSet P) := t0Space_withUpperSet P

/-- Seven-way characterization of Noetherian posets via greatest elements of directed subsets,
Scott openness of principal upper sets, coincidence of the Scott and upper-set (Alexandroff)
topologies, and $d$-space, well-filtered, and sober properties of `(P, α(P))`. -/
theorem isNoetherianPoset_tfae (P : Type*) [PartialOrder P] :
    List.TFAE
      [IsNoetherianPoset P,
       ∀ D : Set P, D.Nonempty → DirectedOn (· ≤ ·) D → ∃ m ∈ D, ∀ x ∈ D, x ≤ m,
       Order.IsDirectedComplete P ∧ ∀ x : P, @IsOpen P (Topology.scott P Set.univ) (Set.Ici x),
       Order.IsDirectedComplete P ∧ Topology.scott P Set.univ = Topology.upperSet P,
       TopologicalSpace.IsDSpace (Topology.WithUpperSet P),
       TopologicalSpace.IsWellFilteredSpace (Topology.WithUpperSet P),
       QuasiSober (Topology.WithUpperSet P)] := by
  tfae_have 1 → 2 := by
    intro h1 D hDne hDdir
    obtain ⟨m, hmD, hmax⟩ := (isNoetherianPoset_iff_wellFoundedGT.mp h1).has_min D hDne
    refine ⟨m, hmD, fun x hxD ↦ ?_⟩
    obtain ⟨z, hzD, hmz, hxz⟩ := hDdir m hmD x hxD
    exact (eq_of_le_of_not_lt hmz (hmax z hzD)) ▸ hxz
  tfae_have 2 → 3 := by
    intro h2; refine ⟨⟨fun D hDne hDdir ↦ ?_⟩, fun x ↦ ?_⟩
    · obtain ⟨m, hmD, hm⟩ := h2 D hDne hDdir; exact ⟨m, hm, fun _ hb ↦ hb hmD⟩
    · rw [isOpen_scott_univ_iff]
      refine ⟨IsUpperSet.Ici x, fun D hDne hDdir u hu hxu ↦ ?_⟩
      obtain ⟨m, hmD, hm⟩ := h2 D hDne hDdir
      exact ⟨m, hmD, hu.unique ⟨hm, fun _ hb ↦ hb hmD⟩ ▸ hxu⟩
  tfae_have 3 → 4 := by
    rintro ⟨hdc, hIci⟩; refine ⟨hdc, le_antisymm (fun U hU ↦ ?_) Topology.upperSet_le_scott⟩
    have hUeq : U = ⋃ x ∈ U, Set.Ici x :=
      Set.Subset.antisymm (fun x hx ↦ Set.mem_biUnion hx Set.self_mem_Ici)
        (Set.iUnion₂_subset fun _ hx ↦ hU.Ici_subset hx)
    exact hUeq ▸ @isOpen_biUnion P _ (Topology.scott P Set.univ) U Set.Ici fun x _ ↦ hIci x
  tfae_have 4 → 7 := by
    rintro ⟨hdc, hscott_eq⟩; refine ⟨fun {S} hSirr hScl ↦ ?_⟩
    let D : Set P := Topology.WithUpperSet.ofUpperSet '' S
    have hDne : D.Nonempty := hSirr.nonempty.image _
    have hDdir : DirectedOn (· ≤ ·) D := by
      rintro _ ⟨a, haS, rfl⟩ _ ⟨b, hbS, rfl⟩
      obtain ⟨c, hcS, hac, hbc⟩ := hSirr.isPreirreducible (Set.Ici a) (Set.Ici b)
        (Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr (IsUpperSet.Ici a))
        (Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr (IsUpperSet.Ici b))
        ⟨a, haS, Set.self_mem_Ici⟩ ⟨b, hbS, Set.self_mem_Ici⟩
      exact ⟨Topology.WithUpperSet.ofUpperSet c, ⟨c, hcS, rfl⟩, hac, hbc⟩
    obtain ⟨m, hm⟩ := @Order.IsDirectedComplete.exists_isLUB P _ hdc D hDne hDdir
    have hIcim_scott : @IsOpen P (Topology.scott P Set.univ) (Set.Ici m) :=
      hscott_eq ▸ IsUpperSet.Ici m
    obtain ⟨_, ⟨x₀, hx₀S, rfl⟩, hmx₀⟩ :=
      (isOpen_scott_univ_iff.mp hIcim_scott).2 hDne hDdir hm (le_rfl : m ∈ Set.Ici m)
    have hmeq : Topology.WithUpperSet.ofUpperSet x₀ = m :=
      le_antisymm (hm.1 ⟨x₀, hx₀S, rfl⟩) hmx₀
    have hSlower : IsLowerSet S := Topology.IsUpperSet.isClosed_iff_isLower.mp hScl
    refine ⟨x₀, ?_⟩; rw [isGenericPoint_def, Topology.IsUpperSet.closure_singleton]
    refine Set.Subset.antisymm (fun y hy ↦ hSlower hy hx₀S) fun y hy ↦ ?_
    change Topology.WithUpperSet.ofUpperSet y ≤ Topology.WithUpperSet.ofUpperSet x₀
    exact hmeq ▸ hm.1 ⟨y, hy, rfl⟩
  tfae_have 7 → 6 := fun _ ↦ TopologicalSpace.IsWellFilteredSpace.of_quasiSober
  tfae_have 6 → 5 := fun _ ↦ TopologicalSpace.IsDSpace.of_isWellFilteredSpace
  tfae_have 5 → 1 := by
    intro h5 C hCne hCchain
    let D' : Set (Topology.WithUpperSet P) := Topology.WithUpperSet.toUpperSet '' C
    have hD'dir : TopologicalSpace.IsDirectedSet D' := by
      refine ⟨hCne.image _, ?_⟩
      rintro _ ⟨a, haC, rfl⟩ _ ⟨b, hbC, rfl⟩
      obtain ⟨c, hcC, hac, hbc⟩ := hCchain.directedOn a haC b hbC
      exact ⟨Topology.WithUpperSet.toUpperSet c, ⟨c, hcC, rfl⟩,
        Topology.WithUpperSet.toUpperSet_specializes_toUpperSet.mpr hac,
        Topology.WithUpperSet.toUpperSet_specializes_toUpperSet.mpr hbc⟩
    obtain ⟨x, hx⟩ := h5.exists_isGenericPoint_of_isDirectedSet hD'dir
    have hcl_eq : Set.Iic x = (lowerClosure D' : Set (Topology.WithUpperSet P)) := by
      rw [← Topology.IsUpperSet.closure_singleton, ← Topology.IsUpperSet.closure_eq_lowerClosure]
      exact hx.def
    obtain ⟨_, ⟨d, hdC, rfl⟩, hxd⟩ := mem_lowerClosure.mp (hcl_eq ▸ Set.self_mem_Iic)
    have hall : ∀ y ∈ C, y ≤ Topology.WithUpperSet.ofUpperSet x := fun y hyC ↦
      (hcl_eq.symm ▸ subset_lowerClosure ⟨y, hyC, rfl⟩ :
        Topology.WithUpperSet.toUpperSet y ∈ Set.Iic x)
    have hxeq : Topology.WithUpperSet.ofUpperSet x = d := le_antisymm hxd (hall d hdC)
    exact ⟨d, hdC, fun y hyC ↦ hxeq ▸ hall y hyC⟩
  tfae_finish

/-- On a Noetherian poset $P$, the Scott topology $\sigma(P)$ equals the upper-set (Alexandroff)
topology $\alpha(P)$. -/
theorem IsNoetherianPoset.scott_eq_upperSet {P : Type*} [PartialOrder P]
    (h : IsNoetherianPoset P) : Topology.scott P Set.univ = Topology.upperSet P :=
  And.right (((isNoetherianPoset_tfae P).out 1 4 (b := Order.IsDirectedComplete P ∧
    Topology.scott P Set.univ = Topology.upperSet P)).mp h)

/-- On a Noetherian poset $P$, `Topology.WithUpperSet P` ($(P, \alpha(P))$) is sober. -/
theorem IsNoetherianPoset.quasiSober_withUpperSet {P : Type*} [PartialOrder P]
    (h : IsNoetherianPoset P) : QuasiSober (Topology.WithUpperSet P) :=
  ((isNoetherianPoset_tfae P).out 1 7).mp h

end NoetherianPoset

/-! ### 6. $R$-Subset Systems and $H$-Sober Spaces -/

section SubsetSystemsAndHSober

/-- For a subset system $H$ on $\mathbf{Top}_0$ and a $T_0$ space $X$, `closedHSubsets H X` is the
family $H_c(X) = \{\overline{A} : A \in H(X)\}$ of closures of $H$-subsets of $X$. -/
def closedHSubsets (H : TopologicalSpace.SubsetSelection.{u}) (X : Type u)
    [TopologicalSpace X] [T0Space X] : Set (Set X) := closure '' H.sets X
theorem closedHSubsets_def (H : TopologicalSpace.SubsetSelection.{u}) (X : Type u)
    [TopologicalSpace X] [T0Space X] : closedHSubsets H X = closure '' H.sets X := rfl
@[simp, grind =] theorem mem_closedHSubsets_iff {H : TopologicalSpace.SubsetSelection.{u}}
    {X : Type u} [TopologicalSpace X] [T0Space X] {C : Set X} :
    C ∈ closedHSubsets H X ↔ ∃ A ∈ H.sets X, closure A = C := Iff.rfl

/-- A $T_0$ space $X$ is $H$-sober if and only if $H_c(X) = \mathcal{S}_c(X)$. -/
theorem isHSober_iff_closedHSubsets_eq_singletonClosures (H : TopologicalSpace.SubsetSelection.{u})
    (X : Type u) [TopologicalSpace X] [T0Space X] :
    H.IsHSober X ↔ closedHSubsets H X = singletonClosures X := by
  rw [TopologicalSpace.SubsetSelection.isHSober_iff]
  constructor
  · intro hH
    refine Set.Subset.antisymm ?_ (fun _ ⟨x, hEq⟩ ↦ hEq ▸ ⟨{x}, H.singleton_mem x, rfl⟩)
    rintro _ ⟨A, hA, rfl⟩; obtain ⟨x, hx⟩ := hH hA; exact ⟨x, hx.def.symm⟩
  · intro heq A hA
    obtain ⟨x, hx⟩ : closure A ∈ singletonClosures X := heq ▸ ⟨A, hA, rfl⟩
    exact ⟨x, hx.symm⟩

/-- The $R$-subset system $\mathcal{S}$ selecting all singleton subsets $\{x\}$ of a $T_0$ space. -/
def singletonSystem : TopologicalSpace.SubsetSelection.{u} where
  sets X _ _ := {A : Set X | ∃ x : X, A = {x}}
  singleton_mem x := by exact ⟨x, rfl⟩
  image_mem _ _ hA := by obtain ⟨x, rfl⟩ := hA; exact ⟨_, Set.image_singleton⟩
@[simp, grind =] theorem mem_singletonSystem_sets_iff {X : Type u} [TopologicalSpace X]
    [T0Space X] {A : Set X} : A ∈ singletonSystem.sets X ↔ ∃ x : X, A = {x} := Iff.rfl

/-- $\mathcal{S}$ is an $R$-subset system. -/
theorem isIrreducible_singletonSystem : singletonSystem.{u}.IsIrreducible := by
  rintro X _ _ _ ⟨x, rfl⟩; exact isIrreducible_singleton

/-- The $R$-subset system $\mathcal{C}$ selecting all nonempty specialization chains of a $T_0$
space. -/
def chainSystem : TopologicalSpace.SubsetSelection.{u} where
  sets X _ _ := {A : Set X | A.Nonempty ∧ IsChain (fun x y : X ↦ y ⤳ x) A}
  singleton_mem x := by exact ⟨Set.singleton_nonempty x, Set.subsingleton_singleton.isChain⟩
  image_mem hf _ hA := by
    refine ⟨hA.1.image _, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    exact (hA.2 ha hb fun h ↦ hne (congrArg _ h)).imp (·.map hf) (·.map hf)
@[simp, grind =] theorem mem_chainSystem_sets_iff {X : Type u} [TopologicalSpace X] [T0Space X]
    {A : Set X} :
    A ∈ chainSystem.sets X ↔ A.Nonempty ∧ IsChain (fun x y : X ↦ y ⤳ x) A := Iff.rfl

/-- Inclusion of subset systems: $\mathcal{S} \le \mathcal{C}$. -/
theorem singletonSystem_le_chainSystem : singletonSystem.{u} ≤ chainSystem.{u} := by
  rintro X _ _ _ ⟨x, rfl⟩; exact chainSystem.singleton_mem x

/-- Inclusion of subset systems: $\mathcal{C} \le \mathcal{D}$. -/
theorem chainSystem_le_directed :
    chainSystem.{u} ≤ TopologicalSpace.SubsetSelection.directed.{u} := by
  intro X _ _ A ⟨hne, hchain⟩; refine ⟨hne, fun a ha b hb ↦ ?_⟩
  exact (hchain.total ha hb).elim (fun hba ↦ ⟨b, hb, hba, specializes_rfl⟩)
    (fun hab ↦ ⟨a, ha, specializes_rfl, hab⟩)

/-- $\mathcal{C}$ is an $R$-subset system. -/
theorem isIrreducible_chainSystem : chainSystem.{u}.IsIrreducible :=
  fun X _ _ _ hA ↦
    TopologicalSpace.SubsetSelection.isIrreducible_directed X (chainSystem_le_directed X hA)

/-- The $R$-subset system $\mathsf{RD}$ selecting all Rudin subsets of a $T_0$ space. -/
def rudinSystem : TopologicalSpace.SubsetSelection.{u} where
  sets X _ _ := rudinSets X
  singleton_mem x := by
    exact isRudinSet_iff_isKFSet.mpr (TopologicalSpace.isDirectedSet_singleton x).isKFSet
  image_mem hf _ hA := by exact isRudinSet_iff_isKFSet.mpr ((isRudinSet_iff_isKFSet.mp hA).image hf)
@[simp, grind =] theorem mem_rudinSystem_sets_iff {X : Type u} [TopologicalSpace X] [T0Space X]
    {A : Set X} : A ∈ rudinSystem.sets X ↔ IsRudinSet A := Iff.rfl

/-- $\mathsf{RD}$ is an $R$-subset system. -/
theorem isIrreducible_rudinSystem : rudinSystem.{u}.IsIrreducible :=
  fun _ _ _ _ hA ↦ (isRudinSet_iff_isKFSet.mp hA).isIrreducible

/-- The $R$-subset system $\mathsf{WD}$ selecting all well-filtered determined subsets of a $T_0$
space. -/
def wdSystem : TopologicalSpace.SubsetSelection.{u} where
  sets X _ _ := wdSets X
  singleton_mem x := by exact (rudinSystem.singleton_mem x).isWDSet
  image_mem hf _ hA := by exact hA.image hf
@[simp, grind =] theorem mem_wdSystem_sets_iff {X : Type u} [TopologicalSpace X] [T0Space X]
    {A : Set X} : A ∈ wdSystem.sets X ↔ IsWDSet A := Iff.rfl

/-- $\mathsf{WD}$ is an $R$-subset system. -/
theorem isIrreducible_wdSystem : wdSystem.{u}.IsIrreducible :=
  fun _ _ _ _ hA ↦ hA.isIrreducible

/-- Inclusion of subset systems: $\mathcal{D} \le \mathsf{RD}$. -/
theorem directed_le_rudinSystem : TopologicalSpace.SubsetSelection.directed.{u} ≤ rudinSystem.{u} :=
  fun X _ _ _ hA ↦ isDirectedSet_subset_rudinSets X hA

/-- Inclusion of subset systems: $\mathsf{RD} \le \mathsf{WD}$. -/
theorem rudinSystem_le_wdSystem : rudinSystem.{u} ≤ wdSystem.{u} :=
  fun X _ _ _ hA ↦ rudinSets_subset_wdSets X hA

/-- Inclusion of subset systems: $\mathsf{WD} \le \mathcal{R}$. -/
theorem wdSystem_le_irreducible : wdSystem.{u} ≤ TopologicalSpace.SubsetSelection.irreducible.{u} :=
  fun X _ _ _ hA ↦ wdSets_subset_isIrreducible X hA

/-- A $T_0$ space $X$ is $\mathcal{R}$-sober if and only if $X$ is sober (`QuasiSober X`). -/
theorem isHSober_irreducible_iff_quasiSober (X : Type u) [TopologicalSpace X] [T0Space X] :
    TopologicalSpace.SubsetSelection.irreducible.IsHSober X ↔ QuasiSober X :=
  TopologicalSpace.SubsetSelection.isHSober_irreducible_iff_quasiSober

/-- A $T_0$ space $X$ is $\mathcal{D}$-sober if and only if $X$ is a $d$-space. -/
theorem isHSober_directed_iff_isDSpace (X : Type u) [TopologicalSpace X] [T0Space X] :
    TopologicalSpace.SubsetSelection.directed.IsHSober X ↔ TopologicalSpace.IsDSpace X := by
  rw [isHSober_iff_closedHSubsets_eq_singletonClosures,
    isDSpace_iff_directedClosures_eq_singletonClosures]
  have heq : closedHSubsets TopologicalSpace.SubsetSelection.directed X = directedClosures X := by
    ext C
    simp only [mem_closedHSubsets_iff, TopologicalSpace.SubsetSelection.mem_directed_sets_iff,
      mem_directedClosures_iff, TopologicalSpace.isDirectedSet_iff, eq_comm]
  rw [heq]

/-- A $T_0$ space $X$ is $\mathsf{RD}$-sober if and only if $X$ is well-filtered. -/
theorem isHSober_rudinSystem_iff_isWellFilteredSpace (X : Type u) [TopologicalSpace X]
    [T0Space X] : rudinSystem.IsHSober X ↔ TopologicalSpace.IsWellFilteredSpace X := by
  rw [isHSober_iff_closedHSubsets_eq_singletonClosures, closedHSubsets_def,
    isWellFilteredSpace_iff_closedRudinSets_eq_singletonClosures, closedRudinSets_eq_image_closure]
  rfl

/-- A $T_0$ space $X$ is $\mathsf{WD}$-sober if and only if $X$ is well-filtered. -/
theorem isHSober_wdSystem_iff_isWellFilteredSpace (X : Type u) [TopologicalSpace X] [T0Space X] :
    wdSystem.IsHSober X ↔ TopologicalSpace.IsWellFilteredSpace X := by
  rw [isHSober_iff_closedHSubsets_eq_singletonClosures, closedHSubsets_def,
    isWellFilteredSpace_iff_closedWDSets_eq_singletonClosures, closedWDSets_eq_image_closure]
  rfl

end SubsetSystemsAndHSober

end Papers.arxiv_2607_06308
