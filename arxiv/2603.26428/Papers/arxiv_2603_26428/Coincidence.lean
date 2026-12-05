module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. V. Semenov, A. A. Tuzhilin, "Classical
   and continuous Gromov-Hausdorff distances", arXiv:2603.26428,
   https://arxiv.org/abs/2603.26428. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2603.26428/README.md.
-/

public import Papers.arxiv_2603_26428.Preliminaries
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.MetricSpace.Completion

/-!
# Coincidence of Semicontinuous and Classical Gromov–Hausdorff Distances

This module formalizes Section 3 of K. V. Semenov and A. A. Tuzhilin, "Classical and continuous
Gromov–Hausdorff distances" (`arXiv:2603.26428`), establishing unconditional coincidence between
the lower semicontinuous Gromov–Hausdorff distance and the classical Gromov–Hausdorff distance on
all nonempty metric spaces, as well as coincidence for the upper semicontinuous Gromov–Hausdorff
distance on compact spaces, arbitrary nonempty subsets of compact metric spaces, totally bounded
metric spaces, and proper (boundedly compact) metric spaces, under standard Lean axioms.

## Main declarations

- `fullPreimage`, `lowerHemicontinuous_iff_isOpen_fullPreimage`, `isOpenMap_prod_fst`,
  `lowerHemicontinuous_relMap_of_isOpen`, `open_correspondence_mem_lsCorrespondences`,
  `ghEDist_eq_lsGHEDist`: full preimage $f_-^{-1}(D)$ of a set-valued map, open-preimage criterion
  for lower hemicontinuity, lower hemicontinuity of open correspondences, and unconditional
  coincidence $d_{\mathrm{GH}}(X, Y) = d_{\mathrm{GH}}^{\mathrm{ls}}(X, Y)$ on nonempty metric
  spaces.
- `smallPreimage`, `compl_smallPreimage_compl`, `upperHemicontinuous_iff_isOpen_smallPreimage`,
  `upperHemicontinuous_iff_isClosed_fullPreimage`: small preimage $f_+^{-1}(D)$, complement duality
  with `fullPreimage`, and open/closed preimage characterizations of upper hemicontinuity.
- `upperHemicontinuous_of_isClosed_graph`, `upperHemicontinuous_relMap_of_isClosed`,
  `closedCorrespondences_subset_usCorrespondences`, `usGHEDist_eq_ghEDist_of_compactSpace`: closed
  graph theorem on compact Hausdorff spaces and coincidence
  $d_{\mathrm{GH}}^{\mathrm{us}}(X, Y) = d_{\mathrm{GH}}(X, Y)$ on nonempty compact metric spaces.
- `mem_of_tendsto_closed_prod_subtypes`, `usGHEDist_closure_subtype_eq_zero`,
  `usGHEDist_subtype_eq_ghEDist`, `usGHEDist_eq_zero_of_dense`,
  `usGHEDist_eq_ghEDist_of_totallyBounded`: sequential closure in subspace products, unconditional
  coincidence $d_{\mathrm{GH}}^{\mathrm{us}}(X, Y) = d_{\mathrm{GH}}(X, Y)$ for nonempty subsets
  $Y \subseteq X$ of compact metric spaces, vanishing $d_{\mathrm{GH}}^{\mathrm{us}}(X, Y) = 0$ for
  dense subsets, and coincidence on totally bounded metric spaces via metric completions.
- `properSpace_iff_forall_isCompact_closedBall`,
  `closedCorrespondence_mem_usCorrespondences_of_properSpace`,
  `usGHEDist_eq_ghEDist_of_properSpace_of_lt_top`, `usGHEDist_eq_ghEDist_of_properSpace`:
  coincidence $d_{\mathrm{GH}}^{\mathrm{us}}(X, Y) = d_{\mathrm{GH}}(X, Y)$ on boundedly compact
  (proper) metric spaces.
- `intSubspace`, `usGHEDist_real_intSubspace_eq_ghEDist`,
  `rcCorrespondences_eq_singleton_univ_of_connected_discrete`,
  `rcGHEDist_Icc_zero_two_threePoint_eq_one`, `ghEDist_Icc_zero_two_threePoint_lt_rcGHEDist`:
  intended-domain non-compact proper witness $(\mathbb{R}, \mathbb{Z})$ and separation benchmark
  $d_{\mathrm{GH}} = d_{\mathrm{GH}}^{\mathrm{us}} = d_{\mathrm{GH}}^{\mathrm{ls}} <
  d_{\mathrm{GH}}^{\mathrm{rc}}$ on $[0, 2]$ versus $\{0, 1, 2\}$.

## Source correspondence

- Subsection 3.1 full preimage (lines 452–455): `fullPreimage`, `fullPreimage_def`,
  `mem_fullPreimage_iff`, `fullPreimage_eq_fst_image_graph`, `fullPreimage_relMap_eq_fst_image`
- `\label{thm:LowerSemicont}`: `lowerHemicontinuous_iff_isOpen_fullPreimage`
- `\label{lem:CartesProjOpen}`: `isOpenMap_prod_fst`, `isOpenMap_prod_snd`
- `\label{thm:SemiContOpenNeib}`: `lowerHemicontinuous_of_isOpen_graph`,
  `lowerHemicontinuous_relMap_of_isOpen`, `lowerHemicontinuous_relMap_relInv_of_isOpen`,
  `open_correspondence_mem_lsCorrespondences`, `thickening_mem_lsCorrespondences`
- `\label{cor:AllLsSemi}`: `ghEDist_eq_lsGHEDist`, `lsGHEDist_eq_ghEDist`
- Subsection 3.2 small preimage (lines 493–496): `smallPreimage`, `smallPreimage_def`,
  `mem_smallPreimage_iff`, `compl_smallPreimage_compl`, `compl_fullPreimage_compl`,
  `upperHemicontinuous_iff_isOpen_smallPreimage`, `lowerHemicontinuous_iff_isClosed_smallPreimage`
- `\label{thm:UpperSemicont}`: `upperHemicontinuous_iff_isClosed_fullPreimage`,
  `isContinuousSetValued_iff_fullPreimage`
- `\label{thm:CompHausd}`: `upperHemicontinuous_of_isClosed_graph`,
  `upperHemicontinuous_relMap_of_isClosed`
- `\label{cor:ClosedCorrespUpSemi}`: `closedCorrespondences_subset_usCorrespondences`
- `\label{cor:CompactUpSemi}`: `usGHEDist_eq_ghEDist_of_compactSpace`,
  `usGHEDist_eq_lsGHEDist_of_compactSpace`, `usGHEDist_eq_ofReal_ghDist_of_compactSpace`
- `\label{lem:ClosedInCartOfSubsets}`: `mem_of_tendsto_closed_prod_subtypes_nhds`,
  `mem_of_tendsto_closed_prod_subtypes`
- `\label{thm:SubsertOfCompactMetrSp}`: `upperHemicontinuous_relMap_of_isClosed_codomain_compact`,
  `exists_closedCorrespondence_subtype_not_mem_usCorrespondences`,
  `usGHEDist_closure_subtype_eq_zero`, `usGHEDist_subtype_eq_ghEDist`,
  `usGHEDist_subtype_left_eq_ghEDist`
- `\label{cor:DenseSubset}`: `usGHEDist_eq_zero_of_dense`, `ghEDist_eq_zero_of_dense`
- `\label{cor:TotalBound}`: `usGHEDist_eq_ghEDist_of_totallyBounded`,
  `usGHEDist_eq_lsGHEDist_of_totallyBounded`
- Boundedly compact Corollary (lines 581–591): `properSpace_iff_forall_isCompact_closedBall`,
  `upperHemicontinuous_relMap_of_properSpace`,
  `closedCorrespondence_mem_usCorrespondences_of_properSpace`,
  `usGHEDist_eq_ghEDist_of_properSpace_of_lt_top`, `usGHEDist_eq_ghEDist_of_properSpace`,
  `usGHEDist_eq_lsGHEDist_of_properSpace`
-/

@[expose] public section

open scoped ENNReal NNReal Topology

universe u v w

namespace Papers.arxiv_2603_26428

section LowerSemicontinuousGHDistance

/-- The full preimage $f_-^{-1}(D) = \{x \in X : f(x) \cap D \neq \emptyset\}$ of a set
$D \subseteq Y$ under a set-valued map $f : X \to \mathrm{Set}\,Y$. -/
def fullPreimage {X Y : Type*} (f : X → Set Y) (D : Set Y) : Set X :=
  {x | (f x ∩ D).Nonempty}

/-- Equational unfolding of `fullPreimage`. -/
theorem fullPreimage_def {X Y : Type*} (f : X → Set Y) (D : Set Y) :
    fullPreimage f D = {x | (f x ∩ D).Nonempty} := rfl

/-- Membership characterization for `fullPreimage`. -/
@[simp, grind =] theorem mem_fullPreimage_iff {X Y : Type*}
    {f : X → Set Y} {D : Set Y} {x : X} :
    x ∈ fullPreimage f D ↔ (f x ∩ D).Nonempty := Iff.rfl

/-- The full preimage of the empty set is empty. -/
@[simp] theorem fullPreimage_empty {X Y : Type*} (f : X → Set Y) :
    fullPreimage f ∅ = ∅ := by
  ext x
  simp [mem_fullPreimage_iff]

/-- The full preimage of `Set.univ` is the domain of nonemptiness `{x | (f x).Nonempty}`. -/
@[simp] theorem fullPreimage_univ {X Y : Type*} (f : X → Set Y) :
    fullPreimage f Set.univ = {x | (f x).Nonempty} := by
  ext x
  simp [mem_fullPreimage_iff]

/-- The full preimage of a singleton `{y}` is the fiber `{x | y ∈ f x}`. -/
@[simp] theorem fullPreimage_singleton {X Y : Type*} (f : X → Set Y) (y : Y) :
    fullPreimage f {y} = {x | y ∈ f x} := by
  ext x
  simp [mem_fullPreimage_iff]

/-- Monotonicity of `fullPreimage` with respect to set inclusion in the codomain. -/
theorem fullPreimage_mono {X Y : Type*} (f : X → Set Y) {D₁ D₂ : Set Y} (h : D₁ ⊆ D₂) :
    fullPreimage f D₁ ⊆ fullPreimage f D₂ := fun _ ⟨y, hyf, hyD₁⟩ ↦ ⟨y, hyf, h hyD₁⟩

/-- `fullPreimage` commutes with binary unions. -/
theorem fullPreimage_union {X Y : Type*} (f : X → Set Y) (D₁ D₂ : Set Y) :
    fullPreimage f (D₁ ∪ D₂) = fullPreimage f D₁ ∪ fullPreimage f D₂ := by
  ext x
  simp only [mem_fullPreimage_iff, Set.mem_union, Set.inter_union_distrib_left, Set.union_nonempty]

/-- `fullPreimage` commutes with arbitrary indexed unions. -/
theorem fullPreimage_iUnion {X Y ι : Type*} (f : X → Set Y) (D : ι → Set Y) :
    fullPreimage f (⋃ i, D i) = ⋃ i, fullPreimage f (D i) := by
  ext x
  simp only [mem_fullPreimage_iff, Set.Nonempty, Set.mem_inter_iff, Set.mem_iUnion]
  exact ⟨fun ⟨y, hyf, i, hyD⟩ ↦ ⟨i, y, hyf, hyD⟩, fun ⟨i, y, hyf, hyD⟩ ↦ ⟨y, hyf, i, hyD⟩⟩

/-- Compatibility of `fullPreimage` with set-valued composition `setValuedComp`. -/
theorem fullPreimage_setValuedComp {X Y Z : Type*} (g : Y → Set Z) (f : X → Set Y) (D : Set Z) :
    fullPreimage (setValuedComp g f) D = fullPreimage f (fullPreimage g D) := by
  ext x
  simp only [mem_fullPreimage_iff, Set.Nonempty, Set.mem_inter_iff, mem_setValuedComp_iff]
  exact ⟨fun ⟨z, ⟨y, hyf, hzg⟩, hzD⟩ ↦ ⟨y, hyf, z, hzg, hzD⟩,
    fun ⟨y, hyf, z, hzg, hzD⟩ ↦ ⟨z, ⟨y, hyf, hzg⟩, hzD⟩⟩

/-- Projection identity $f_-^{-1}(D) = \pi_X[(X \times D) \cap \Gamma_f]$ expressing the full
preimage via the graph $\Gamma_f = \{(x, y) \in X \times Y : y \in f(x)\}$. -/
theorem fullPreimage_eq_fst_image_graph {X Y : Type*} (f : X → Set Y) (D : Set Y) :
    fullPreimage f D = Prod.fst '' ((Set.univ ×ˢ D) ∩ {p : X × Y | p.2 ∈ f p.1}) := by
  ext x
  simp only [mem_fullPreimage_iff, Set.Nonempty, Set.mem_inter_iff, Set.mem_image, Set.mem_prod,
    Set.mem_univ, true_and, Set.mem_ofPred_eq, Prod.exists, exists_and_right, exists_eq_right]
  exact exists_congr fun _ ↦ and_comm

/-- Projection identity $R_-^{-1}(D) = \pi_X[(X \times D) \cap R]$ for the relational set-valued
map `relMap R`. -/
theorem fullPreimage_relMap_eq_fst_image {X Y : Type*} (R : Set (X × Y)) (D : Set Y) :
    fullPreimage (relMap R) D = Prod.fst '' ((Set.univ ×ˢ D) ∩ R) := by
  have hgraph : {p : X × Y | p.2 ∈ relMap R p.1} = R := by
    ext ⟨x, y⟩
    exact mem_relMap_iff
  rw [fullPreimage_eq_fst_image_graph, hgraph]

/-- A set-valued map between topological spaces is lower hemicontinuous if and only if the full
preimage of every open set in the codomain is open in the domain. -/
theorem lowerHemicontinuous_iff_isOpen_fullPreimage {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Set Y} :
    LowerHemicontinuous f ↔ ∀ U : Set Y, IsOpen U → IsOpen (fullPreimage f U) := by
  simp only [fullPreimage_def]
  exact lowerHemicontinuous_iff_isOpen_inter_nonempty

/-- The first Cartesian projection $\pi_X : X \times Y \to X$ is an open map. -/
theorem isOpenMap_prod_fst (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    IsOpenMap (Prod.fst : X × Y → X) :=
  isOpenMap_fst

/-- The second Cartesian projection $\pi_Y : X \times Y \to Y$ is an open map. -/
theorem isOpenMap_prod_snd (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    IsOpenMap (Prod.snd : X × Y → Y) :=
  isOpenMap_snd

/-- Any set-valued map $f : X \to \mathrm{Set}\,Y$ whose graph $\{(x, y) : y \in f(x)\}$ is open in
$X \times Y$ is lower hemicontinuous. -/
theorem lowerHemicontinuous_of_isOpen_graph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Set Y}
    (hopen : IsOpen {p : X × Y | p.2 ∈ f p.1}) :
    LowerHemicontinuous f := by
  rw [lowerHemicontinuous_iff_isOpen_fullPreimage]
  intro U hU
  rw [fullPreimage_eq_fst_image_graph]
  exact isOpenMap_prod_fst X Y _ ((isOpen_univ.prod hU).inter hopen)

/-- If $R \subseteq X \times Y$ is open in $X \times Y$, then `relMap R` is lower hemicontinuous. -/
theorem lowerHemicontinuous_relMap_of_isOpen {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {R : Set (X × Y)} (hopen : IsOpen R) :
    LowerHemicontinuous (relMap R) := by
  rw [lowerHemicontinuous_iff_isOpen_fullPreimage]
  intro U hU
  rw [fullPreimage_relMap_eq_fst_image]
  exact isOpenMap_prod_fst X Y _ ((isOpen_univ.prod hU).inter hopen)

/-- If $R \subseteq X \times Y$ is open in $X \times Y$, then the inverse set-valued map
`relMap (relInv R)` is lower hemicontinuous. -/
theorem lowerHemicontinuous_relMap_relInv_of_isOpen {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {R : Set (X × Y)} (hopen : IsOpen R) :
    LowerHemicontinuous (relMap (relInv R)) :=
  lowerHemicontinuous_relMap_of_isOpen (isOpen_relInv_iff.mpr hopen)

/-- Every open correspondence $R \in \mathcal{R}(X, Y)$ belongs to
$\mathcal{R}_{\mathrm{ls}}(X, Y)$, i.e., both $R$ and $R^{-1}$ are lower hemicontinuous. -/
theorem open_correspondence_mem_lsCorrespondences {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {R : Set (X × Y)}
    (hR : R ∈ correspondences X Y) (hopen : IsOpen R) :
    R ∈ lsCorrespondences X Y := by
  rw [mem_lsCorrespondences_iff]
  exact ⟨mem_correspondences_iff.mp hR, lowerHemicontinuous_relMap_of_isOpen hopen,
    lowerHemicontinuous_relMap_relInv_of_isOpen hopen⟩

/-- For every $\varepsilon > 0$ and correspondence $R \in \mathcal{R}(X, Y)$ between pseudometric
spaces, the open $\varepsilon$-thickening `Metric.thickening ε R` belongs to
$\mathcal{R}_{\mathrm{ls}}(X, Y)$. -/
theorem thickening_mem_lsCorrespondences {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {ε : ℝ} (hε : 0 < ε) {R : Set (X × Y)} (hR : R ∈ correspondences X Y) :
    Metric.thickening ε R ∈ lsCorrespondences X Y :=
  open_correspondence_mem_lsCorrespondences (thickening_mem_correspondences hε hR)
    Metric.isOpen_thickening

/-- Coincidence of classical and lower semicontinuous Gromov–Hausdorff distances: for all nonempty
metric spaces $X$ and $Y$, $d_{\mathrm{GH}}(X, Y) = d_{\mathrm{GH}}^{\mathrm{ls}}(X, Y)$. -/
theorem ghEDist_eq_lsGHEDist (X : Type u) (Y : Type v)
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y] :
    ghEDist X Y = lsGHEDist X Y := by
  refine le_antisymm ?_ ?_
  · simpa only [genGHEDist_lowerSemicontinuous] using
      ghEDist_le_genGHEDist .lowerSemicontinuous X Y
  · rw [lsGHEDist_def, ghEDist_eq_half_iInf_edistortion]
    refine ENNReal.div_le_div_right (le_iInf₂ fun R hR ↦ ?_) 2
    rw [edistortion_eq_iInf_thickening R]
    exact le_iInf₂ fun ε hε ↦
      iInf₂_le (Metric.thickening ε R) (thickening_mem_lsCorrespondences hε hR)

/-- Symmetric orientation of `ghEDist_eq_lsGHEDist`: on nonempty metric spaces,
$d_{\mathrm{GH}}^{\mathrm{ls}}(X, Y) = d_{\mathrm{GH}}(X, Y)$. -/
theorem lsGHEDist_eq_ghEDist (X : Type u) (Y : Type v)
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y] :
    lsGHEDist X Y = ghEDist X Y :=
  (ghEDist_eq_lsGHEDist X Y).symm

end LowerSemicontinuousGHDistance

section UpperSemicontinuousCompact

/-- The small preimage $f_+^{-1}(D) = \{x \in X : f(x) \subseteq D\}$ of a set $D \subseteq Y$
under a set-valued map $f : X \to \mathrm{Set}\,Y$. -/
def smallPreimage {X Y : Type*} (f : X → Set Y) (D : Set Y) : Set X :=
  {x | f x ⊆ D}

/-- Equational unfolding of `smallPreimage`. -/
theorem smallPreimage_def {X Y : Type*} (f : X → Set Y) (D : Set Y) :
    smallPreimage f D = {x | f x ⊆ D} := rfl

/-- Membership characterization for `smallPreimage`. -/
@[simp, grind =] theorem mem_smallPreimage_iff {X Y : Type*}
    {f : X → Set Y} {D : Set Y} {x : X} :
    x ∈ smallPreimage f D ↔ f x ⊆ D := Iff.rfl

/-- The small preimage of `Set.univ` is `Set.univ`. -/
@[simp] theorem smallPreimage_univ {X Y : Type*} (f : X → Set Y) :
    smallPreimage f Set.univ = Set.univ := by
  ext x
  simp [mem_smallPreimage_iff]

/-- Monotonicity of `smallPreimage` with respect to set inclusion in the codomain. -/
theorem smallPreimage_mono {X Y : Type*} (f : X → Set Y) {D₁ D₂ : Set Y} (h : D₁ ⊆ D₂) :
    smallPreimage f D₁ ⊆ smallPreimage f D₂ := fun _ hx ↦ hx.trans h

/-- `smallPreimage` commutes with binary intersections. -/
theorem smallPreimage_inter {X Y : Type*} (f : X → Set Y) (D₁ D₂ : Set Y) :
    smallPreimage f (D₁ ∩ D₂) = smallPreimage f D₁ ∩ smallPreimage f D₂ := by
  ext x
  simp [mem_smallPreimage_iff, Set.subset_inter_iff]

/-- `smallPreimage` commutes with arbitrary indexed intersections. -/
theorem smallPreimage_iInter {X Y ι : Type*} (f : X → Set Y) (D : ι → Set Y) :
    smallPreimage f (⋂ i, D i) = ⋂ i, smallPreimage f (D i) := by
  ext x
  simp [mem_smallPreimage_iff, Set.subset_iInter_iff]

/-- Complement duality $(f_+^{-1}(D^c))^c = f_-^{-1}(D)$ between `smallPreimage` and
`fullPreimage`. -/
theorem compl_smallPreimage_compl {X Y : Type*} (f : X → Set Y) (D : Set Y) :
    (smallPreimage f Dᶜ)ᶜ = fullPreimage f D := by
  ext x
  simp [mem_smallPreimage_iff, mem_fullPreimage_iff, Set.subset_compl_iff_disjoint_right,
    Set.not_disjoint_iff_nonempty_inter]

/-- Dual complement identity $(f_-^{-1}(D^c))^c = f_+^{-1}(D)$ between `fullPreimage` and
`smallPreimage`. -/
theorem compl_fullPreimage_compl {X Y : Type*} (f : X → Set Y) (D : Set Y) :
    (fullPreimage f Dᶜ)ᶜ = smallPreimage f D := by
  rw [← compl_smallPreimage_compl f Dᶜ, compl_compl, compl_compl]

/-- A set-valued map between topological spaces is upper hemicontinuous if and only if the small
preimage of every open set in the codomain is open in the domain. -/
theorem upperHemicontinuous_iff_isOpen_smallPreimage {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Set Y} :
    UpperHemicontinuous f ↔ ∀ U : Set Y, IsOpen U → IsOpen (smallPreimage f U) := by
  have heq : ∀ U : Set Y, smallPreimage f U = f ⁻¹' Set.Iic U := fun U ↦ by
    ext x
    simp [mem_smallPreimage_iff]
  simp_rw [heq]
  exact upperHemicontinuous_iff_isOpen_preimage_Iic

/-- A set-valued map between topological spaces is lower hemicontinuous if and only if the small
preimage of every closed set in the codomain is closed in the domain. -/
theorem lowerHemicontinuous_iff_isClosed_smallPreimage {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Set Y} :
    LowerHemicontinuous f ↔ ∀ W : Set Y, IsClosed W → IsClosed (smallPreimage f W) := by
  rw [lowerHemicontinuous_iff_isOpen_fullPreimage]
  refine ⟨fun h W hW ↦ ?_, fun h U hU ↦ ?_⟩
  · rw [← compl_fullPreimage_compl, isClosed_compl_iff]
    exact h Wᶜ hW.isOpen_compl
  · have hcl : IsClosed (smallPreimage f Uᶜ) := h Uᶜ hU.isClosed_compl
    rw [← compl_fullPreimage_compl, compl_compl, isClosed_compl_iff] at hcl
    exact hcl

/-- A set-valued map between topological spaces is upper hemicontinuous if and only if the full
preimage of every closed set in the codomain is closed in the domain. -/
theorem upperHemicontinuous_iff_isClosed_fullPreimage {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Set Y} :
    UpperHemicontinuous f ↔ ∀ W : Set Y, IsClosed W → IsClosed (fullPreimage f W) := by
  rw [upperHemicontinuous_iff_isOpen_smallPreimage]
  refine ⟨fun h W hW ↦ ?_, fun h U hU ↦ ?_⟩
  · rw [← compl_smallPreimage_compl, isClosed_compl_iff]
    exact h Wᶜ hW.isOpen_compl
  · have hcl : IsClosed (fullPreimage f Uᶜ) := h Uᶜ hU.isClosed_compl
    rw [← compl_smallPreimage_compl, compl_compl, isClosed_compl_iff] at hcl
    exact hcl

/-- Characterization of global set-valued continuity `IsContinuousSetValued` via `fullPreimage`:
full preimages of closed sets are closed and full preimages of open sets are open. -/
theorem isContinuousSetValued_iff_fullPreimage {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Set Y} :
    IsContinuousSetValued f ↔
      (∀ W : Set Y, IsClosed W → IsClosed (fullPreimage f W)) ∧
      (∀ U : Set Y, IsOpen U → IsOpen (fullPreimage f U)) := by
  rw [isContinuousSetValued_iff, upperHemicontinuous_iff_isClosed_fullPreimage,
    lowerHemicontinuous_iff_isOpen_fullPreimage]

/-- Closed graph theorem for set-valued maps on compact spaces: if $X$ is compact Hausdorff, $Y$ is
compact, and $f : X \to \mathrm{Set}\,Y$ has closed graph $\{(x, y) \in X \times Y : y \in f(x)\}$,
then $f$ is upper hemicontinuous. -/
theorem upperHemicontinuous_of_isClosed_graph {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] {f : X → Set Y}
    (hclosed : IsClosed {p : X × Y | p.2 ∈ f p.1}) :
    UpperHemicontinuous f := by
  rw [upperHemicontinuous_iff_isClosed_fullPreimage]
  intro W hW
  rw [fullPreimage_eq_fst_image_graph]
  exact (((isClosed_univ.prod hW).inter hclosed).isCompact.image continuous_fst).isClosed

/-- If $X$ is compact Hausdorff, $Y$ is compact, and $R \subseteq X \times Y$ is closed, then
`relMap R` is upper hemicontinuous. -/
theorem upperHemicontinuous_relMap_of_isClosed {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] {R : Set (X × Y)} (hclosed : IsClosed R) :
    UpperHemicontinuous (relMap R) := by
  have hgraph : {p : X × Y | p.2 ∈ relMap R p.1} = R := by
    ext ⟨x, y⟩
    exact mem_relMap_iff
  exact upperHemicontinuous_of_isClosed_graph (hgraph ▸ hclosed)

/-- On compact Hausdorff spaces $X$ and $Y$, every closed correspondence belongs to
$\mathcal{R}_{\mathrm{us}}(X, Y)$, i.e., $\overline{\mathcal{R}}(X, Y) \subseteq
\mathcal{R}_{\mathrm{us}}(X, Y)$. -/
theorem closedCorrespondences_subset_usCorrespondences (X Y : Type*)
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] :
    closedCorrespondences X Y ⊆ usCorrespondences X Y := by
  intro R hR
  rw [mem_closedCorrespondences_iff] at hR
  rw [mem_usCorrespondences_iff]
  exact ⟨hR.1, upperHemicontinuous_relMap_of_isClosed hR.2,
    upperHemicontinuous_relMap_of_isClosed (isClosed_relInv_iff.mpr hR.2)⟩

private lemma ghEDist_le_usGHEDist (X : Type u) (Y : Type v)
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y] :
    ghEDist X Y ≤ usGHEDist X Y := by
  simpa only [genGHEDist_upperSemicontinuous] using
    ghEDist_le_genGHEDist .upperSemicontinuous X Y

private lemma ghEDist_comm' (X : Type u) (Y : Type v)
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y] :
    ghEDist X Y = ghEDist Y X := by
  simpa only [genGHEDist_classical] using genGHEDist_comm .classical X Y

private lemma usGHEDist_comm' (X : Type u) (Y : Type v)
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y] :
    usGHEDist X Y = usGHEDist Y X := by
  simpa only [genGHEDist_upperSemicontinuous] using
    genGHEDist_comm .upperSemicontinuous X Y

private lemma ghEDist_triangle' (X : Type u) (Y : Type v) (Z : Type w)
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [Nonempty X] [Nonempty Y] [Nonempty Z] :
    ghEDist X Z ≤ ghEDist X Y + ghEDist Y Z := by
  simpa only [genGHEDist_classical] using genGHEDist_triangle .classical X Y Z

private lemma usGHEDist_triangle' (X : Type u) (Y : Type v) (Z : Type w)
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [Nonempty X] [Nonempty Y] [Nonempty Z] :
    usGHEDist X Z ≤ usGHEDist X Y + usGHEDist Y Z := by
  simpa only [genGHEDist_upperSemicontinuous] using
    genGHEDist_triangle .upperSemicontinuous X Y Z

/-- Coincidence of upper semicontinuous and classical Gromov–Hausdorff distances on nonempty
compact metric spaces: $d_{\mathrm{GH}}^{\mathrm{us}}(X, Y) = d_{\mathrm{GH}}(X, Y)$. -/
theorem usGHEDist_eq_ghEDist_of_compactSpace (X : Type u) (Y : Type v)
    [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    usGHEDist X Y = ghEDist X Y := by
  refine le_antisymm ?_ (ghEDist_le_usGHEDist X Y)
  rw [usGHEDist_def, ghEDist_eq_half_iInf_closedCorrespondences]
  exact ENNReal.div_le_div_right
    (le_iInf₂ fun R hR ↦ iInf₂_le R (closedCorrespondences_subset_usCorrespondences X Y hR)) 2

/-- On nonempty compact metric spaces, the upper and lower semicontinuous Gromov–Hausdorff
distances coincide: $d_{\mathrm{GH}}^{\mathrm{us}}(X, Y) = d_{\mathrm{GH}}^{\mathrm{ls}}(X, Y)$. -/
theorem usGHEDist_eq_lsGHEDist_of_compactSpace (X : Type u) (Y : Type v)
    [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    usGHEDist X Y = lsGHEDist X Y :=
  (usGHEDist_eq_ghEDist_of_compactSpace X Y).trans (ghEDist_eq_lsGHEDist X Y)

/-- On nonempty compact metric spaces, `usGHEDist X Y` coincides with
`ENNReal.ofReal (GromovHausdorff.ghDist X Y)`. -/
theorem usGHEDist_eq_ofReal_ghDist_of_compactSpace (X : Type u) (Y : Type v)
    [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    usGHEDist X Y = ENNReal.ofReal (GromovHausdorff.ghDist X Y) :=
  (usGHEDist_eq_ghEDist_of_compactSpace X Y).trans (ghEDist_eq_ofReal_ghDist X Y)

end UpperSemicontinuousCompact

section SubsetsOfCompactAndTotallyBounded

/-- Sequential closure in products of topological subspaces: if $R \subseteq A \times B$ is closed
in the product topology on $A \times B$ and a sequence `ab : ℕ → A × B` in $R$ has projections
converging to $a \in A$ and $b \in B$ in the subtype topologies, then $(a, b) \in R$. -/
theorem mem_of_tendsto_closed_prod_subtypes_nhds {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
    {R : Set (A × B)} (hR : IsClosed R) {ab : ℕ → A × B} (hab : ∀ n, ab n ∈ R)
    {a : A} {b : B}
    (ha : Filter.Tendsto (fun n ↦ (ab n).1) Filter.atTop (𝓝 a))
    (hb : Filter.Tendsto (fun n ↦ (ab n).2) Filter.atTop (𝓝 b)) :
    (a, b) ∈ R :=
  hR.mem_of_tendsto (ha.prodMk_nhds hb) (Filter.Eventually.of_forall hab)

/-- Sequential closure in products of metric subspaces: if $A \subseteq X$ and $B \subseteq Y$ are
subsets of metric spaces, $R \subseteq A \times B$ is closed in $A \times B$, and a sequence
`(a_n, b_n) ∈ R` converges in the ambient metric spaces $X$ and $Y$ to `a ∈ A` and `b ∈ B`, then
`(a, b) ∈ R`. -/
theorem mem_of_tendsto_closed_prod_subtypes {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] {A : Set X} {B : Set Y}
    {R : Set (A × B)} (hR : IsClosed R) {ab : ℕ → A × B} (hab : ∀ n, ab n ∈ R)
    {a : A} {b : B}
    (ha : Filter.Tendsto (fun n ↦ ((ab n).1 : X)) Filter.atTop (𝓝 (a : X)))
    (hb : Filter.Tendsto (fun n ↦ ((ab n).2 : Y)) Filter.atTop (𝓝 (b : Y))) :
    (a, b) ∈ R :=
  mem_of_tendsto_closed_prod_subtypes_nhds hR hab
    (tendsto_subtype_rng.mpr ha) (tendsto_subtype_rng.mpr hb)

/-- Whenever $Z$ is a metric space, $X$ is a compact metric space, and $R' \subseteq Z \times X$ is
closed in $Z \times X$, the forward set-valued map `relMap R' : Z → Set X` is upper
hemicontinuous (even when $Z$ is not compact). -/
theorem upperHemicontinuous_relMap_of_isClosed_codomain_compact {Z X : Type*}
    [MetricSpace Z] [MetricSpace X] [CompactSpace X]
    {R' : Set (Z × X)} (hclosed : IsClosed R') :
    UpperHemicontinuous (relMap R') := by
  rw [upperHemicontinuous_iff]
  intro z₀
  refine UpperHemicontinuousAt.of_sequences (K := Set.univ) isCompact_univ.isSeqCompact
    (Filter.Eventually.of_forall fun _ _ _ ↦ trivial) fun z hz x hx x₀ hx₀ ↦ ?_
  rw [mem_relMap_iff]
  exact hclosed.mem_of_tendsto (hz.prodMk_nhds hx₀)
    (Filter.Eventually.of_forall fun n ↦ mem_relMap_iff.mp (hx n))

/-- Counterexample on the compact metric space $X = [0, 1]$ and its nonempty dense subspace
$Y = (0, 1]$ showing that a closed correspondence $R' \in \overline{\mathcal{R}}(Y, X)$ need not
have upper hemicontinuous inverse $(R')^{-1} : X \to \mathrm{Set}\,Y$, and hence
$\overline{\mathcal{R}}(Y, X) \not\subseteq \mathcal{R}_{\mathrm{us}}(Y, X)$. -/
theorem exists_closedCorrespondence_subtype_not_mem_usCorrespondences :
    ∃ (Y : Set (Set.Icc (0 : ℝ) 1)) (R' : Set (Y × Set.Icc (0 : ℝ) 1)),
      Y.Nonempty ∧ Dense Y ∧
      R' ∈ closedCorrespondences Y (Set.Icc (0 : ℝ) 1) ∧
      UpperHemicontinuous (relMap R') ∧
      ¬ UpperHemicontinuous (relMap (relInv R')) ∧
      R' ∉ usCorrespondences Y (Set.Icc (0 : ℝ) 1) ∧
      ¬ (closedCorrespondences Y (Set.Icc (0 : ℝ) 1) ⊆
          usCorrespondences Y (Set.Icc (0 : ℝ) 1)) := by
  let p₀ : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  let p₁ : Set.Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  let Y : Set (Set.Icc (0 : ℝ) 1) := {x | 0 < (x : ℝ)}
  have hp₁Y : p₁ ∈ Y := by change (0 : ℝ) < 1; exact zero_lt_one
  let y₁ : Y := ⟨p₁, hp₁Y⟩
  let R' : Set (Y × Set.Icc (0 : ℝ) 1) :=
    {p | p.2 = (p.1 : Set.Icc (0 : ℝ) 1)} ∪ {(y₁, p₀)}
  have hY_dense : Dense Y := fun x ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ by
    by_cases hx0 : (x : ℝ) = 0
    · let r : ℝ := min 1 (ε / 2)
      have hr_pos : 0 < r := lt_min zero_lt_one (by positivity)
      refine ⟨⟨r, ⟨hr_pos.le, min_le_left 1 (ε / 2)⟩⟩, hr_pos, ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq, hx0, zero_sub, abs_neg, abs_of_pos hr_pos]
      linarith [min_le_right (1 : ℝ) (ε / 2)]
    · exact ⟨x, lt_of_le_of_ne x.2.1 (Ne.symm hx0), by simpa using hε⟩
  have hR'_corr : Metric.IsCorrespondence R' := by
    rw [Metric.isCorrespondence_iff]
    refine ⟨fun y ↦ ⟨(y : Set.Icc (0 : ℝ) 1), Or.inl rfl⟩, fun x ↦ ?_⟩
    by_cases hx0 : (x : ℝ) = 0
    · exact ⟨y₁, Or.inr (Prod.ext rfl (Subtype.ext hx0))⟩
    · exact ⟨⟨x, lt_of_le_of_ne x.2.1 (Ne.symm hx0)⟩, Or.inl rfl⟩
  have hR'_closed : IsClosed R' :=
    (isClosed_eq continuous_snd (continuous_subtype_val.comp continuous_fst)).union
      isClosed_singleton
  have hR'_mem : R' ∈ closedCorrespondences Y (Set.Icc (0 : ℝ) 1) :=
    mem_closedCorrespondences_iff.mpr ⟨hR'_corr, hR'_closed⟩
  have hR'_uhc : UpperHemicontinuous (relMap R') :=
    upperHemicontinuous_relMap_of_isClosed_codomain_compact hR'_closed
  have hR'_inv_not_uhc : ¬ UpperHemicontinuous (relMap (relInv R')) := by
    intro hinv
    rw [upperHemicontinuous_iff_isClosed_fullPreimage] at hinv
    let W : Set Y := {y : Y | ((y : Set.Icc (0 : ℝ) 1) : ℝ) ≤ 1 / 2}
    have hW_closed : IsClosed W :=
      isClosed_Iic.preimage (continuous_subtype_val.comp continuous_subtype_val)
    have hF_closed : IsClosed (fullPreimage (relMap (relInv R')) W) := hinv W hW_closed
    have hp₀_not_mem : p₀ ∉ fullPreimage (relMap (relInv R')) W := by
      rintro ⟨y, hyR, hyW⟩
      rw [mem_relMap_iff, mem_relInv_iff] at hyR
      rcases hyR with hdiag | hpair
      · exact ne_of_gt y.2 (congrArg Subtype.val hdiag).symm
      · have hy₁ : y = y₁ := congrArg Prod.fst hpair
        rw [hy₁] at hyW
        change (1 : ℝ) ≤ 1 / 2 at hyW; norm_num at hyW
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hF_closed.isOpen_compl p₀ hp₀_not_mem
    let t : ℝ := min (1 / 2) (ε / 2)
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    let xt : Set.Icc (0 : ℝ) 1 := ⟨t, ⟨ht_pos.le, ht_le_half.trans (by norm_num)⟩⟩
    have hxt_ball : xt ∈ Metric.ball p₀ ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      change |t - 0| < ε
      rw [sub_zero, abs_of_pos ht_pos]
      linarith [min_le_right (1 / 2 : ℝ) (ε / 2)]
    exact hball hxt_ball ⟨⟨xt, ht_pos⟩, Or.inl rfl, ht_le_half⟩
  have hR'_not_us : R' ∉ usCorrespondences Y (Set.Icc (0 : ℝ) 1) := fun hus ↦
    hR'_inv_not_uhc (mem_usCorrespondences_iff.mp hus).2.2
  exact ⟨Y, R', ⟨p₁, hp₁Y⟩, hY_dense, hR'_mem, hR'_uhc, hR'_inv_not_uhc, hR'_not_us,
    fun hsub ↦ hR'_not_us (hsub hR'_mem)⟩

private lemma upperHemicontinuous_relMap_finset_prod {A B ι : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (F : Finset ι)
    (P : ι → Set A) (Q : ι → Set B) (hP : ∀ i ∈ F, IsClosed (P i)) :
    UpperHemicontinuous (relMap {p : A × B | ∃ i ∈ F, p.1 ∈ P i ∧ p.2 ∈ Q i}) := by
  classical
  rw [upperHemicontinuous_iff_isClosed_fullPreimage]
  intro W _
  let F' : Finset ι := F.filter fun i ↦ ∃ b ∈ W, b ∈ Q i
  have hpre : fullPreimage (relMap {p : A × B | ∃ i ∈ F, p.1 ∈ P i ∧ p.2 ∈ Q i}) W =
      ⋃ i ∈ F', P i := by
    ext a
    simp only [mem_fullPreimage_iff, Set.Nonempty, Set.mem_inter_iff, mem_relMap_iff,
      Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, F']
    exact ⟨fun ⟨b, ⟨i, hiF, haP, hbQ⟩, hbW⟩ ↦ ⟨i, ⟨hiF, b, hbW, hbQ⟩, haP⟩,
      fun ⟨i, ⟨hiF, b, hbW, hbQ⟩, haP⟩ ↦ ⟨b, ⟨i, hiF, haP, hbQ⟩, hbW⟩⟩
  rw [hpre]
  exact F'.finite_toSet.isClosed_biUnion fun i hi ↦ hP i (Finset.mem_of_mem_filter i hi)

/-- For any nonempty subset $Y \subseteq X$ of a compact metric space $X$, the upper semicontinuous
Gromov–Hausdorff distance between $\overline{Y}$ and $Y$ vanishes:
$d_{\mathrm{GH}}^{\mathrm{us}}(\overline{Y}, Y) = 0$. -/
theorem usGHEDist_closure_subtype_eq_zero {X : Type u} [MetricSpace X] [CompactSpace X]
    (Y : Set X) [Nonempty Y] :
    usGHEDist (closure Y) Y = 0 := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let _ : Nonempty (closure Y) := ⟨⟨y₀.1, subset_closure y₀.2⟩⟩
  rw [usGHEDist_comm' (closure Y) Y, ← nonpos_iff_eq_zero]
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hδr : 0 < (δ : ℝ) := NNReal.coe_pos.mpr hδ
  let ε : ℝ := (δ : ℝ) / 2
  have hε : 0 < ε := by positivity
  have hcover : closure Y ⊆ ⋃ y : Y, Metric.ball y.1 ε := fun x hx ↦ by
    obtain ⟨a, haY, hxa⟩ := Metric.mem_closure_iff.mp hx ε hε
    exact Set.mem_iUnion.mpr ⟨⟨a, haY⟩, hxa⟩
  obtain ⟨F, hFcover⟩ := isClosed_closure.isCompact.elim_finite_subcover
    (fun y : Y ↦ Metric.ball y.1 ε) (fun _ ↦ Metric.isOpen_ball) hcover
  let P : Y → Set Y := fun y ↦ Metric.closedBall y ε
  let Q : Y → Set (closure Y) := fun y ↦ Metric.closedBall ⟨y.1, subset_closure y.2⟩ ε
  let S : Set (Y × closure Y) := {p | ∃ y ∈ F, p.1 ∈ P y ∧ p.2 ∈ Q y}
  have hS_corr : Metric.IsCorrespondence S := by
    rw [Metric.isCorrespondence_iff]
    refine ⟨fun y' ↦ ?_, fun z ↦ ?_⟩
    · have hy'cl : y'.1 ∈ closure Y := subset_closure y'.2
      obtain ⟨y, hyF, hy'ball⟩ := Set.mem_iUnion₂.mp (hFcover hy'cl)
      have hle : dist y'.1 y.1 ≤ ε := (Metric.mem_ball.mp hy'ball).le
      exact ⟨⟨y'.1, hy'cl⟩, y, hyF, hle, hle⟩
    · obtain ⟨y, hyF, hzball⟩ := Set.mem_iUnion₂.mp (hFcover z.2)
      exact ⟨y, y, hyF, Metric.mem_closedBall_self hε.le, (Metric.mem_ball.mp hzball).le⟩
  have hS_inv : relInv S = {q : closure Y × Y | ∃ y ∈ F, q.1 ∈ Q y ∧ q.2 ∈ P y} := by
    ext ⟨z, y'⟩
    simp only [mem_relInv_iff, Set.mem_ofPred_eq, S, and_comm]
  have hS_us : S ∈ usCorrespondences Y (closure Y) :=
    mem_usCorrespondences_iff.mpr ⟨hS_corr,
      upperHemicontinuous_relMap_finset_prod F P Q (fun _ _ ↦ Metric.isClosed_closedBall),
      hS_inv ▸ upperHemicontinuous_relMap_finset_prod F Q P
        (fun _ _ ↦ Metric.isClosed_closedBall)⟩
  have hS_dis : Metric.edistortion S ≤ ENNReal.ofReal (4 * ε) := by
    rw [Metric.edistortion_le_iff]
    rintro ⟨y₁, z₁⟩ ⟨c₁, _, hy₁c₁, hz₁c₁⟩ ⟨y₂, z₂⟩ ⟨c₂, _, hy₂c₂, hz₂c₂⟩
    rw [Metric.mem_closedBall, Subtype.dist_eq] at hy₁c₁ hz₁c₁ hy₂c₂ hz₂c₂
    have hd₁ : dist y₁.1 z₁.1 ≤ 2 * ε := by linarith [dist_triangle_right y₁.1 z₁.1 c₁.1]
    have hd₂ : dist y₂.1 z₂.1 ≤ 2 * ε := by linarith [dist_triangle_right y₂.1 z₂.1 c₂.1]
    rw [Subtype.dist_eq, Subtype.dist_eq, edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr ⟨?_, ?_⟩)
    · linarith [dist_triangle4 y₁.1 z₁.1 z₂.1 y₂.1, dist_comm z₂.1 y₂.1]
    · linarith [dist_triangle4 z₁.1 y₁.1 y₂.1 z₂.1, dist_comm z₁.1 y₁.1]
  calc
    usGHEDist Y (closure Y) ≤ Metric.edistortion S / 2 := by
      rw [usGHEDist_def]
      exact ENNReal.div_le_div_right (iInf₂_le S hS_us) 2
    _ ≤ ENNReal.ofReal (4 * ε) / 2 := ENNReal.div_le_div_right hS_dis 2
    _ = ENNReal.ofReal (2 * ε) := by
      have h4 : 4 * ε = 2 * (2 * ε) := by ring
      rw [h4, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_comm,
        ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
    _ = 0 + δ := by
      have h2ε : 2 * ε = (δ : ℝ) := by dsimp only [ε]; ring
      rw [zero_add, h2ε, ENNReal.ofReal_coe_nnreal]

/-- Unconditional coincidence of upper semicontinuous and classical Gromov–Hausdorff distances
between a compact metric space $X$ and any nonempty subset $Y \subseteq X$:
$d_{\mathrm{GH}}^{\mathrm{us}}(X, Y) = d_{\mathrm{GH}}(X, Y)$. -/
theorem usGHEDist_subtype_eq_ghEDist {X : Type u} [MetricSpace X] [CompactSpace X]
    (Y : Set X) [Nonempty Y] :
    usGHEDist X Y = ghEDist X Y := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let _ : Nonempty X := ⟨y₀.1⟩
  let _ : Nonempty (closure Y) := ⟨⟨y₀.1, subset_closure y₀.2⟩⟩
  let _ : CompactSpace (closure Y) := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have hcl_us : usGHEDist (closure Y) Y = 0 := usGHEDist_closure_subtype_eq_zero Y
  have hcl_gh : ghEDist (closure Y) Y = 0 :=
    nonpos_iff_eq_zero.mp ((ghEDist_le_usGHEDist (closure Y) Y).trans_eq hcl_us)
  refine le_antisymm ?_ (ghEDist_le_usGHEDist X Y)
  calc
    usGHEDist X Y ≤ usGHEDist X (closure Y) + usGHEDist (closure Y) Y :=
      usGHEDist_triangle' X (closure Y) Y
    _ = ghEDist X (closure Y) := by
      rw [usGHEDist_eq_ghEDist_of_compactSpace X (closure Y), hcl_us, add_zero]
    _ ≤ ghEDist X Y + ghEDist Y (closure Y) := ghEDist_triangle' X Y (closure Y)
    _ = ghEDist X Y := by rw [ghEDist_comm' Y (closure Y), hcl_gh, add_zero]

/-- Symmetric form of `usGHEDist_subtype_eq_ghEDist`: for any nonempty subset $Y \subseteq X$ of a
compact metric space $X$, $d_{\mathrm{GH}}^{\mathrm{us}}(Y, X) = d_{\mathrm{GH}}(Y, X)$. -/
theorem usGHEDist_subtype_left_eq_ghEDist {X : Type u} [MetricSpace X] [CompactSpace X]
    (Y : Set X) [Nonempty Y] :
    usGHEDist Y X = ghEDist Y X := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let _ : Nonempty X := ⟨y₀.1⟩
  rw [usGHEDist_comm' Y X, ghEDist_comm' Y X, usGHEDist_subtype_eq_ghEDist]

/-- If $Y \subseteq X$ is a nonempty dense subset of a compact metric space $X$, then
$d_{\mathrm{GH}}^{\mathrm{us}}(X, Y) = 0$. -/
theorem usGHEDist_eq_zero_of_dense {X : Type u} [MetricSpace X] [CompactSpace X]
    {Y : Set X} [Nonempty Y] (hY : Dense Y) :
    usGHEDist X Y = 0 := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let _ : Nonempty X := ⟨y₀.1⟩
  let _ : Nonempty (closure Y) := ⟨⟨y₀.1, subset_closure y₀.2⟩⟩
  let e : X ≃ᵢ closure Y :=
    { toFun := fun x ↦ ⟨x, hY.closure_eq.symm ▸ trivial⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
  have hcongr : usGHEDist X Y = usGHEDist (closure Y) Y := by
    simpa only [genGHEDist_upperSemicontinuous] using
      genGHEDist_congr .upperSemicontinuous ⟨e⟩ (IsIsometric.refl Y)
  rw [hcongr, usGHEDist_closure_subtype_eq_zero]

/-- If $Y \subseteq X$ is a nonempty dense subset of a compact metric space $X$, then
$d_{\mathrm{GH}}(X, Y) = 0$. -/
theorem ghEDist_eq_zero_of_dense {X : Type u} [MetricSpace X] [CompactSpace X]
    {Y : Set X} [Nonempty Y] (hY : Dense Y) :
    ghEDist X Y = 0 := by
  rw [← usGHEDist_subtype_eq_ghEDist Y, usGHEDist_eq_zero_of_dense hY]

private lemma compactSpace_completion_of_totallyBounded {Z : Type*} [MetricSpace Z]
    (hZ : TotallyBounded (Set.univ : Set Z)) :
    CompactSpace (UniformSpace.Completion Z) := by
  have hrange : TotallyBounded (Set.range ((↑) : Z → UniformSpace.Completion Z)) := by
    rw [← Set.image_univ]
    exact hZ.image (UniformSpace.Completion.uniformContinuous_coe Z)
  have huniv : TotallyBounded (Set.univ : Set (UniformSpace.Completion Z)) := by
    rw [← UniformSpace.Completion.denseRange_coe.closure_eq]
    exact hrange.closure
  exact ⟨isCompact_iff_totallyBounded_isComplete.mpr
    ⟨huniv, completeSpace_iff_isComplete_univ.mp inferInstance⟩⟩

private lemma usGHEDist_completion_eq_zero_of_totallyBounded {Z : Type u}
    [MetricSpace Z] [Nonempty Z] (hZ : TotallyBounded (Set.univ : Set Z)) :
    usGHEDist (UniformSpace.Completion Z) Z = 0 := by
  let _ : CompactSpace (UniformSpace.Completion Z) :=
    compactSpace_completion_of_totallyBounded hZ
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  let _ : Nonempty (UniformSpace.Completion Z) := ⟨(z₀ : UniformSpace.Completion Z)⟩
  let S : Set (UniformSpace.Completion Z) := Set.range ((↑) : Z → UniformSpace.Completion Z)
  let _ : Nonempty S := ⟨⟨(z₀ : UniformSpace.Completion Z), z₀, rfl⟩⟩
  have hS_dense : Dense S := UniformSpace.Completion.denseRange_coe
  have hS_isom : IsIsometric Z S := ⟨UniformSpace.Completion.coe_isometry.isometryEquivOnRange⟩
  have hcongr : usGHEDist (UniformSpace.Completion Z) Z =
      usGHEDist (UniformSpace.Completion Z) S := by
    simpa only [genGHEDist_upperSemicontinuous] using
      genGHEDist_congr .upperSemicontinuous
        (IsIsometric.refl (UniformSpace.Completion Z)) hS_isom
  rw [hcongr, usGHEDist_eq_zero_of_dense hS_dense]

/-- Coincidence of upper semicontinuous and classical Gromov–Hausdorff distances on nonempty
totally bounded metric spaces: $d_{\mathrm{GH}}^{\mathrm{us}}(X, Y) = d_{\mathrm{GH}}(X, Y)$. -/
theorem usGHEDist_eq_ghEDist_of_totallyBounded (X : Type u) (Y : Type v)
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y]
    (hX : TotallyBounded (Set.univ : Set X))
    (hY : TotallyBounded (Set.univ : Set Y)) :
    usGHEDist X Y = ghEDist X Y := by
  let Xbar := UniformSpace.Completion X
  let Ybar := UniformSpace.Completion Y
  let _ : CompactSpace Xbar := compactSpace_completion_of_totallyBounded hX
  let _ : CompactSpace Ybar := compactSpace_completion_of_totallyBounded hY
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let _ : Nonempty Xbar := ⟨(x₀ : Xbar)⟩
  let _ : Nonempty Ybar := ⟨(y₀ : Ybar)⟩
  have hX_us : usGHEDist Xbar X = 0 := usGHEDist_completion_eq_zero_of_totallyBounded hX
  have hY_us : usGHEDist Ybar Y = 0 := usGHEDist_completion_eq_zero_of_totallyBounded hY
  have hX_us' : usGHEDist X Xbar = 0 := (usGHEDist_comm' X Xbar).trans hX_us
  have hX_gh : ghEDist Xbar X = 0 :=
    nonpos_iff_eq_zero.mp ((ghEDist_le_usGHEDist Xbar X).trans_eq hX_us)
  have hY_gh' : ghEDist Y Ybar = 0 := (ghEDist_comm' Y Ybar).trans
    (nonpos_iff_eq_zero.mp ((ghEDist_le_usGHEDist Ybar Y).trans_eq hY_us))
  refine le_antisymm ?_ (ghEDist_le_usGHEDist X Y)
  calc
    usGHEDist X Y ≤ usGHEDist X Xbar + usGHEDist Xbar Y := usGHEDist_triangle' X Xbar Y
    _ ≤ usGHEDist X Xbar + (usGHEDist Xbar Ybar + usGHEDist Ybar Y) :=
      add_le_add le_rfl (usGHEDist_triangle' Xbar Ybar Y)
    _ = ghEDist Xbar Ybar := by
      rw [hX_us', hY_us, zero_add, add_zero, usGHEDist_eq_ghEDist_of_compactSpace Xbar Ybar]
    _ ≤ ghEDist Xbar X + ghEDist X Ybar := ghEDist_triangle' Xbar X Ybar
    _ ≤ ghEDist Xbar X + (ghEDist X Y + ghEDist Y Ybar) :=
      add_le_add le_rfl (ghEDist_triangle' X Y Ybar)
    _ = ghEDist X Y := by rw [hX_gh, hY_gh', zero_add, add_zero]

/-- On nonempty totally bounded metric spaces, the upper and lower semicontinuous Gromov–Hausdorff
distances coincide: $d_{\mathrm{GH}}^{\mathrm{us}}(X, Y) = d_{\mathrm{GH}}^{\mathrm{ls}}(X, Y)$. -/
theorem usGHEDist_eq_lsGHEDist_of_totallyBounded (X : Type u) (Y : Type v)
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y]
    (hX : TotallyBounded (Set.univ : Set X))
    (hY : TotallyBounded (Set.univ : Set Y)) :
    usGHEDist X Y = lsGHEDist X Y :=
  (usGHEDist_eq_ghEDist_of_totallyBounded X Y hX hY).trans (ghEDist_eq_lsGHEDist X Y)

end SubsetsOfCompactAndTotallyBounded

section ProperMetricSpaces

/-- Characterization of boundedly compact (`ProperSpace`) pseudometric spaces as those in which
every closed metric ball is compact. -/
theorem properSpace_iff_forall_isCompact_closedBall (X : Type*) [PseudoMetricSpace X] :
    ProperSpace X ↔ ∀ x : X, ∀ r : ℝ, IsCompact (Metric.closedBall x r) :=
  ⟨fun h ↦ h.isCompact_closedBall, fun h ↦ ⟨h⟩⟩

/-- If $X$ is a metric space, $Y$ is a proper metric space, and $R \in \overline{\mathcal{R}}(X, Y)$
has finite extended distortion, then `relMap R : X → Set Y` is upper hemicontinuous. -/
theorem upperHemicontinuous_relMap_of_properSpace {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] [ProperSpace Y]
    {R : Set (X × Y)} (hR : R ∈ closedCorrespondences X Y)
    (hfin : Metric.edistortion R ≠ ⊤) :
    UpperHemicontinuous (relMap R) := by
  rw [mem_closedCorrespondences_iff] at hR
  rcases hR with ⟨hcorr, hclosed⟩
  rw [upperHemicontinuous_iff]
  intro x₀
  obtain ⟨y₀, hx₀y₀⟩ := hcorr.exists_right x₀
  let K : Set Y := Metric.closedBall y₀ (1 + Metric.distortion R)
  have hK : IsSeqCompact K :=
    (ProperSpace.isCompact_closedBall y₀ (1 + Metric.distortion R)).isSeqCompact
  have hnbhd : ∀ᶠ x in 𝓝 x₀, relMap R x ⊆ K := by
    filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx y hy
    rw [Metric.mem_ball] at hx
    rw [mem_relMap_iff] at hy
    have hdis := Metric.abs_dist_sub_le_distortion hfin hy hx₀y₀
    rw [Metric.mem_closedBall]
    linarith [abs_sub_le_iff.mp hdis]
  refine UpperHemicontinuousAt.of_sequences hK hnbhd fun x hx y hy y' hy' ↦ ?_
  rw [mem_relMap_iff]
  exact hclosed.mem_of_tendsto (hx.prodMk_nhds hy')
    (Filter.Eventually.of_forall fun n ↦ mem_relMap_iff.mp (hy n))

/-- Every closed correspondence of finite extended distortion between proper metric spaces belongs
to $\mathcal{R}_{\mathrm{us}}(X, Y)$. -/
theorem closedCorrespondence_mem_usCorrespondences_of_properSpace {X Y : Type*}
    [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    {R : Set (X × Y)} (hR : R ∈ closedCorrespondences X Y)
    (hfin : Metric.edistortion R ≠ ⊤) :
    R ∈ usCorrespondences X Y := by
  have hR_pair := mem_closedCorrespondences_iff.mp hR
  have hinv_mem : relInv R ∈ closedCorrespondences Y X :=
    mem_closedCorrespondences_iff.mpr ⟨hR_pair.1.inv, isClosed_relInv_iff.mpr hR_pair.2⟩
  have hinv_fin : Metric.edistortion (relInv R) ≠ ⊤ := by rwa [edistortion_relInv]
  rw [mem_usCorrespondences_iff]
  exact ⟨hR_pair.1, upperHemicontinuous_relMap_of_properSpace hR hfin,
    upperHemicontinuous_relMap_of_properSpace hinv_mem hinv_fin⟩

/-- Coincidence of upper semicontinuous and classical Gromov–Hausdorff distances on nonempty proper
(boundedly compact) metric spaces under finite Gromov–Hausdorff distance
$d_{\mathrm{GH}}(X, Y) < \infty$. -/
theorem usGHEDist_eq_ghEDist_of_properSpace_of_lt_top (X : Type u) (Y : Type v)
    [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MetricSpace Y] [ProperSpace Y] [Nonempty Y]
    (hfin : ghEDist X Y < ⊤) :
    usGHEDist X Y = ghEDist X Y := by
  refine le_antisymm ?_ (ghEDist_le_usGHEDist X Y)
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hlt : (⨅ R ∈ closedCorrespondences X Y, Metric.edistortion R) / 2 < ghEDist X Y + δ :=
    ghEDist_eq_half_iInf_closedCorrespondences X Y ▸
      ENNReal.lt_add_right hfin.ne (ENNReal.coe_pos.mpr hδ).ne'
  have hmul_lt : (⨅ R ∈ closedCorrespondences X Y, Metric.edistortion R) < (ghEDist X Y + δ) * 2 :=
    (ENNReal.div_lt_iff (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)).mp hlt
  have hrhs_ne_top : (ghEDist X Y + δ) * 2 ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hfin.ne, ENNReal.coe_ne_top⟩) ENNReal.ofNat_ne_top
  obtain ⟨R, hmul_lt'⟩ := iInf_lt_iff.mp hmul_lt
  obtain ⟨hR_closed, hR_lt⟩ := iInf_lt_iff.mp hmul_lt'
  have hR_fin : Metric.edistortion R ≠ ⊤ :=
    ne_top_of_lt (lt_trans hR_lt (lt_top_iff_ne_top.mpr hrhs_ne_top))
  have hR_us : R ∈ usCorrespondences X Y :=
    closedCorrespondence_mem_usCorrespondences_of_properSpace hR_closed hR_fin
  calc
    usGHEDist X Y ≤ Metric.edistortion R / 2 := by
      rw [usGHEDist_def]
      exact ENNReal.div_le_div_right (iInf₂_le R hR_us) 2
    _ ≤ ((ghEDist X Y + δ) * 2) / 2 := ENNReal.div_le_div_right hR_lt.le 2
    _ = ghEDist X Y + δ := ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top

/-- Unconditional coincidence of upper semicontinuous and classical Gromov–Hausdorff distances on
nonempty proper (boundedly compact) metric spaces:
$d_{\mathrm{GH}}^{\mathrm{us}}(X, Y) = d_{\mathrm{GH}}(X, Y)$. -/
theorem usGHEDist_eq_ghEDist_of_properSpace (X : Type u) (Y : Type v)
    [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MetricSpace Y] [ProperSpace Y] [Nonempty Y] :
    usGHEDist X Y = ghEDist X Y := by
  rcases lt_or_eq_of_le (le_top : ghEDist X Y ≤ ⊤) with hfin | htop
  · exact usGHEDist_eq_ghEDist_of_properSpace_of_lt_top X Y hfin
  · have hge := ghEDist_le_usGHEDist X Y
    rw [htop] at hge ⊢
    exact top_unique hge

/-- On nonempty proper metric spaces, the upper and lower semicontinuous Gromov–Hausdorff distances
coincide: $d_{\mathrm{GH}}^{\mathrm{us}}(X, Y) = d_{\mathrm{GH}}^{\mathrm{ls}}(X, Y)$. -/
theorem usGHEDist_eq_lsGHEDist_of_properSpace (X : Type u) (Y : Type v)
    [MetricSpace X] [ProperSpace X] [Nonempty X]
    [MetricSpace Y] [ProperSpace Y] [Nonempty Y] :
    usGHEDist X Y = lsGHEDist X Y :=
  (usGHEDist_eq_ghEDist_of_properSpace X Y).trans (ghEDist_eq_lsGHEDist X Y)

end ProperMetricSpaces

section NonVacuityAndSeparationBenchmarks

/-- The integer lattice $\mathbb{Z} \subseteq \mathbb{R}$ realized as a metric subspace of
$\mathbb{R}$. -/
def intSubspace : Set ℝ :=
  Set.range (Int.cast : ℤ → ℝ)

/-- Equational unfolding of `intSubspace`. -/
theorem intSubspace_def : intSubspace = Set.range (Int.cast : ℤ → ℝ) := rfl

/-- Membership characterization for `intSubspace`. -/
@[simp, grind =] theorem mem_intSubspace_iff {x : ℝ} :
    x ∈ intSubspace ↔ ∃ k : ℤ, (k : ℝ) = x := Iff.rfl

/-- `intSubspace` is nonempty (witnessed by $0 \in \mathbb{Z}$). -/
instance instNonemptyIntSubspace : Nonempty intSubspace :=
  ⟨⟨0, 0, Int.cast_zero⟩⟩

/-- The integer subset $\mathbb{Z} \subseteq \mathbb{R}$ is closed in $\mathbb{R}$. -/
theorem isClosed_intSubspace : IsClosed intSubspace := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  let k : ℤ := ⌊x⌋
  have hkx_le : (k : ℝ) ≤ x := Int.floor_le x
  have hkx_ne : (k : ℝ) ≠ x := fun heq ↦ hx ⟨k, heq⟩
  have hkx_lt : (k : ℝ) < x := lt_of_le_of_ne hkx_le hkx_ne
  have hxk1_lt : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
  refine Filter.mem_of_superset (Ioo_mem_nhds hkx_lt hxk1_lt) ?_
  rintro y ⟨hy1, hy2⟩ ⟨m, rfl⟩
  have hkm : k < m := Int.cast_lt.mp hy1
  have hmk1 : m < k + 1 := by
    exact_mod_cast hy2
  omega

/-- The subspace `intSubspace` inherits a `ProperSpace` structure as a closed subset of
$\mathbb{R}$. -/
instance instProperSpaceIntSubspace : ProperSpace intSubspace :=
  ProperSpace.of_isClosed isClosed_intSubspace

/-- Explicit theorem form of `ProperSpace intSubspace`. -/
theorem properSpace_intSubspace : ProperSpace intSubspace :=
  inferInstance

/-- The Euclidean line $\mathbb{R}$ is not totally bounded, confirming that
$(\mathbb{R}, \mathbb{Z})$ lies strictly outside the compact and totally bounded regimes. -/
theorem not_totallyBounded_univ_real : ¬ TotallyBounded (Set.univ : Set ℝ) := by
  intro htb
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp htb.isBounded
  let x : ℝ := max C 0 + 1
  have hx : dist x 0 ≤ C := hC trivial trivial
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hx
  linarith [le_max_left C 0]

/-- The integer subspace $\mathbb{Z} \subseteq \mathbb{R}$ is not totally bounded. -/
theorem not_totallyBounded_univ_intSubspace : ¬ TotallyBounded (Set.univ : Set intSubspace) := by
  intro htb
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp htb.isBounded
  let n : ℤ := ⌈max C 0⌉ + 1
  let zn : intSubspace := ⟨(n : ℝ), n, rfl⟩
  let z0 : intSubspace := ⟨0, 0, Int.cast_zero⟩
  have hle : dist zn z0 ≤ C := hC trivial trivial
  have hceil : max C 0 ≤ (⌈max C 0⌉ : ℝ) := Int.le_ceil (max C 0)
  have hcast : (n : ℝ) = (⌈max C 0⌉ : ℝ) + 1 := by
    dsimp only [n]
    push_cast
    rfl
  have hn_gt : C < (n : ℝ) := by linarith [le_max_left C 0]
  have hn_pos : 0 < (n : ℝ) := by linarith [le_max_right C 0]
  rw [Subtype.dist_eq, Real.dist_eq] at hle
  change |(n : ℝ) - 0| ≤ C at hle
  rw [sub_zero, abs_of_pos hn_pos] at hle
  linarith

/-- Upper bound $d_{\mathrm{GH}}(\mathbb{R}, \mathbb{Z}) \le 1 / 2$ via nearest-integer rounding
$x \mapsto \lfloor x + 1 / 2 \rfloor$. -/
theorem ghEDist_real_intSubspace_le_half :
    ghEDist ℝ intSubspace ≤ ENNReal.ofReal (1 / 2) := by
  have hle := ghEDist_le_hausdorffEDist (isometry_id : Isometry (id : ℝ → ℝ))
    (isometry_subtype_coe : Isometry (Subtype.val : intSubspace → ℝ))
  rw [Set.range_id, Subtype.range_coe] at hle
  refine hle.trans (Metric.hausdorffEDist_le_of_mem_edist ?_ ?_)
  · intro x _
    let m : ℤ := ⌊x + 1 / 2⌋
    refine ⟨(m : ℝ), ⟨m, rfl⟩, ?_⟩
    have hm1 : (m : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
    have hm2 : x + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
  · intro z _
    exact ⟨z, trivial, by simp⟩

/-- Positive lower bound $1 / 4 \le d_{\mathrm{GH}}(\mathbb{R}, \mathbb{Z})$, witnessing that
$\mathbb{R}$ and $\mathbb{Z}$ are non-isometric proper metric spaces. -/
theorem quarter_le_ghEDist_real_intSubspace :
    ENNReal.ofReal (1 / 4) ≤ ghEDist ℝ intSubspace := by
  rw [ghEDist_eq_half_iInf_edistortion]
  have h12 : ENNReal.ofReal (1 / 4) = ENNReal.ofReal (1 / 2) / 2 := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos zero_lt_two]
    norm_num
  rw [h12]
  refine ENNReal.div_le_div_right (le_iInf₂ fun R hR ↦ ?_) 2
  rw [mem_correspondences_iff] at hR
  obtain ⟨⟨_, k₀, rfl⟩, h0⟩ := hR.exists_right (0 : ℝ)
  obtain ⟨⟨_, k₁, rfl⟩, hhalf⟩ := hR.exists_right (1 / 2 : ℝ)
  have hstep := Metric.edist_dist_le_edistortion h0 hhalf
  refine le_trans ?_ hstep
  rw [Subtype.dist_eq, edist_dist, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hk : k₀ = k₁
  · subst hk
    norm_num
  · have hkne : (1 : ℝ) ≤ |(k₀ : ℝ) - (k₁ : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |k₀ - k₁| := Int.one_le_abs (sub_ne_zero.mpr hk)
      have hcast : ((|k₀ - k₁| : ℤ) : ℝ) = |(k₀ : ℝ) - (k₁ : ℝ)| := by
        rw [Int.cast_abs, Int.cast_sub]
      rw [← hcast]
      exact_mod_cast h1
    have h05 : |(0 : ℝ) - 1 / 2| = 1 / 2 := by norm_num
    rw [h05, abs_sub_comm]
    linarith [le_abs_self (|(k₀ : ℝ) - (k₁ : ℝ)| - 1 / 2)]

/-- The classical Gromov–Hausdorff distance between $\mathbb{R}$ and $\mathbb{Z}$ is finite. -/
theorem ghEDist_real_intSubspace_lt_top : ghEDist ℝ intSubspace < ⊤ :=
  ghEDist_real_intSubspace_le_half.trans_lt ENNReal.ofReal_lt_top

/-- Intended-domain proper-space benchmark: on the non-compact, non-totally-bounded proper metric
spaces $\mathbb{R}$ and $\mathbb{Z}$ with $0 < d_{\mathrm{GH}}(\mathbb{R}, \mathbb{Z}) \le 1 / 2 <
\infty$, the upper semicontinuous and classical Gromov–Hausdorff distances coincide. -/
theorem usGHEDist_real_intSubspace_eq_ghEDist :
    usGHEDist ℝ intSubspace = ghEDist ℝ intSubspace :=
  usGHEDist_eq_ghEDist_of_properSpace_of_lt_top ℝ intSubspace ghEDist_real_intSubspace_lt_top

/-- On $(\mathbb{R}, \mathbb{Z})$, both semicontinuous Gromov–Hausdorff distances coincide with the
classical one. -/
theorem lsGHEDist_real_intSubspace_eq_ghEDist :
    lsGHEDist ℝ intSubspace = ghEDist ℝ intSubspace :=
  lsGHEDist_eq_ghEDist ℝ intSubspace

/-- Rigidity of continuous correspondences between a nonempty connected space $X$ and a nonempty
discrete space $Y$: the only element of $\mathcal{R}_{\mathrm{rc}}(X, Y)$ is `Set.univ`. -/
theorem rcCorrespondences_eq_singleton_univ_of_connected_discrete
    (X Y : Type*) [TopologicalSpace X] [ConnectedSpace X] [Nonempty X]
    [TopologicalSpace Y] [DiscreteTopology Y] [Nonempty Y] :
    rcCorrespondences X Y = {Set.univ} := by
  refine Set.Subset.antisymm (fun R hR ↦ ?_)
    (Set.singleton_subset_iff.mpr (univ_mem_rcCorrespondences X Y))
  rw [Set.mem_singleton_iff]
  rw [mem_rcCorrespondences_iff] at hR
  rcases hR with ⟨hcorr, hcont, _⟩
  rw [isContinuousSetValued_iff] at hcont
  rcases hcont with ⟨hu, hl⟩
  ext ⟨x, y⟩
  simp only [Set.mem_univ, iff_true]
  let S : Set X := fullPreimage (relMap R) {y}
  have hS_ne : S.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hcorr.exists_left y
    exact ⟨x₀, y, hx₀, rfl⟩
  have hS_open : IsOpen S :=
    lowerHemicontinuous_iff_isOpen_fullPreimage.mp hl {y} (isOpen_discrete _)
  have hS_closed : IsClosed S :=
    upperHemicontinuous_iff_isClosed_fullPreimage.mp hu {y} (isClosed_discrete _)
  have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hS_ne
  have hxS : x ∈ S := hS_univ ▸ trivial
  obtain ⟨y', hy'R, hy'eq⟩ := hxS
  rw [Set.mem_singleton_iff] at hy'eq
  subst hy'eq
  exact mem_relMap_iff.mp hy'R

/-- Between a nonempty connected metric space $X$ and a nonempty discrete metric space $Y$, the
$R$-continuous Gromov–Hausdorff distance equals half the distortion of `Set.univ`. -/
theorem rcGHEDist_eq_half_edistortion_univ_of_connected_discrete
    (X : Type u) (Y : Type v) [MetricSpace X] [ConnectedSpace X] [Nonempty X]
    [MetricSpace Y] [DiscreteTopology Y] [Nonempty Y] :
    rcGHEDist X Y = Metric.edistortion (Set.univ : Set (X × Y)) / 2 := by
  rw [rcGHEDist_def, rcCorrespondences_eq_singleton_univ_of_connected_discrete X Y, iInf_singleton]

private lemma discreteTopology_threePointSet : DiscreteTopology ({0, 1, 2} : Set ℝ) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro y
  have hball : Metric.ball y (1 / 2) = {y} := by
    ext z
    simp only [Metric.mem_ball, Set.mem_singleton_iff, Subtype.dist_eq, Real.dist_eq]
    refine ⟨fun hlt ↦ Subtype.ext ?_, fun h ↦ by simp [h]⟩
    rcases y with ⟨yv, rfl | rfl | rfl⟩ <;> rcases z with ⟨zv, rfl | rfl | rfl⟩ <;>
      first | rfl | norm_num at hlt
  rw [← hball]
  exact Metric.isOpen_ball

private lemma compactSpace_threePointSet : CompactSpace ({0, 1, 2} : Set ℝ) := by
  have hfin : ({0, 1, 2} : Set ℝ).Finite :=
    ((Set.finite_singleton (2 : ℝ)).insert 1).insert 0
  exact isCompact_iff_compactSpace.mp hfin.isCompact

/-- On $X = [0, 2]$ and $Y = \{0, 1, 2\}$, the classical and upper semicontinuous Gromov–Hausdorff
distances coincide. -/
theorem ghEDist_Icc_zero_two_threePoint_eq_usGHEDist :
    ghEDist (Set.Icc (0 : ℝ) 2) ({0, 1, 2} : Set ℝ) =
      usGHEDist (Set.Icc (0 : ℝ) 2) ({0, 1, 2} : Set ℝ) := by
  let _ : Nonempty (Set.Icc (0 : ℝ) 2) := ⟨⟨0, by norm_num⟩⟩
  let _ : Nonempty ({0, 1, 2} : Set ℝ) := ⟨⟨0, by simp⟩⟩
  let _ : CompactSpace ({0, 1, 2} : Set ℝ) := compactSpace_threePointSet
  exact (usGHEDist_eq_ghEDist_of_compactSpace
    (Set.Icc (0 : ℝ) 2) ({0, 1, 2} : Set ℝ)).symm

/-- On $X = [0, 2]$ and $Y = \{0, 1, 2\}$, the classical and lower semicontinuous Gromov–Hausdorff
distances coincide. -/
theorem ghEDist_Icc_zero_two_threePoint_eq_lsGHEDist :
    ghEDist (Set.Icc (0 : ℝ) 2) ({0, 1, 2} : Set ℝ) =
      lsGHEDist (Set.Icc (0 : ℝ) 2) ({0, 1, 2} : Set ℝ) := by
  let _ : Nonempty (Set.Icc (0 : ℝ) 2) := ⟨⟨0, by norm_num⟩⟩
  let _ : Nonempty ({0, 1, 2} : Set ℝ) := ⟨⟨0, by simp⟩⟩
  exact ghEDist_eq_lsGHEDist (Set.Icc (0 : ℝ) 2) ({0, 1, 2} : Set ℝ)

/-- Upper bound $d_{\mathrm{GH}}([0, 2], \{0, 1, 2\}) \le 1 / 2$ via ambient Hausdorff distance in
$\mathbb{R}$. -/
theorem ghEDist_Icc_zero_two_threePoint_le_half :
    ghEDist (Set.Icc (0 : ℝ) 2) ({0, 1, 2} : Set ℝ) ≤ ENNReal.ofReal (1 / 2) := by
  have hle := ghEDist_le_hausdorffEDist
    (isometry_subtype_coe : Isometry (Subtype.val : Set.Icc (0 : ℝ) 2 → ℝ))
    (isometry_subtype_coe : Isometry (Subtype.val : ({0, 1, 2} : Set ℝ) → ℝ))
  rw [Subtype.range_coe, Subtype.range_coe] at hle
  refine hle.trans (Metric.hausdorffEDist_le_of_mem_edist ?_ ?_)
  · rintro x ⟨hx0, hx2⟩
    by_cases hx05 : x ≤ 1 / 2
    · refine ⟨0, by simp, ?_⟩
      rw [edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg hx0]
      exact ENNReal.ofReal_le_ofReal hx05
    · by_cases hx15 : x ≤ 3 / 2
      · exact ⟨1, by simp, edist_dist x 1 ▸ Real.dist_eq x 1 ▸
          ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)⟩
      · exact ⟨2, by simp, edist_dist x 2 ▸ Real.dist_eq x 2 ▸
          ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)⟩
  · intro y hy
    exact ⟨y, by rcases hy with rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩, by simp⟩

/-- Exact evaluation $d_{\mathrm{GH}}^{\mathrm{rc}}([0, 2], \{0, 1, 2\}) = 1$ between the connected
interval $[0, 2]$ and the discrete three-point space $\{0, 1, 2\}$. -/
theorem rcGHEDist_Icc_zero_two_threePoint_eq_one :
    rcGHEDist (Set.Icc (0 : ℝ) 2) ({0, 1, 2} : Set ℝ) = 1 := by
  let _ : Nonempty (Set.Icc (0 : ℝ) 2) := ⟨⟨0, by norm_num⟩⟩
  let _ : Nonempty ({0, 1, 2} : Set ℝ) := ⟨⟨0, by simp⟩⟩
  let _ : ConnectedSpace (Set.Icc (0 : ℝ) 2) :=
    isConnected_iff_connectedSpace.mp (isConnected_Icc (by norm_num : (0 : ℝ) ≤ 2))
  let _ : DiscreteTopology ({0, 1, 2} : Set ℝ) := discreteTopology_threePointSet
  rw [rcGHEDist_eq_half_edistortion_univ_of_connected_discrete
    (Set.Icc (0 : ℝ) 2) ({0, 1, 2} : Set ℝ)]
  have huniv_dis :
      Metric.edistortion (Set.univ : Set (Set.Icc (0 : ℝ) 2 × ({0, 1, 2} : Set ℝ))) = 2 := by
    refine le_antisymm ?_ ?_
    · rw [← ENNReal.ofReal_ofNat 2, Metric.edistortion_le_iff]
      rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _
      have hy₁ : (y₁ : ℝ) ∈ Set.Icc (0 : ℝ) 2 := by
        rcases y₁.2 with h | h | h <;> rw [h] <;> exact ⟨by norm_num, by norm_num⟩
      have hy₂ : (y₂ : ℝ) ∈ Set.Icc (0 : ℝ) 2 := by
        rcases y₂.2 with h | h | h <;> rw [h] <;> exact ⟨by norm_num, by norm_num⟩
      have hx_le : dist x₁ x₂ ≤ 2 := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_le]
        exact ⟨by linarith [x₁.2.1, x₂.2.2], by linarith [x₁.2.2, x₂.2.1]⟩
      have hy_le : dist y₁ y₂ ≤ 2 := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_le]
        exact ⟨by linarith [hy₁.1, hy₂.2], by linarith [hy₁.2, hy₂.1]⟩
      rw [edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal
        (abs_sub_le_iff.mpr ⟨by linarith [dist_nonneg (x := y₁) (y := y₂)],
          by linarith [dist_nonneg (x := x₁) (y := x₂)]⟩)
    · let p : Set.Icc (0 : ℝ) 2 × ({0, 1, 2} : Set ℝ) := (⟨0, by norm_num⟩, ⟨0, by simp⟩)
      let q : Set.Icc (0 : ℝ) 2 × ({0, 1, 2} : Set ℝ) := (⟨2, by norm_num⟩, ⟨0, by simp⟩)
      have hpq := Metric.edist_dist_le_edistortion
        (R := (Set.univ : Set (Set.Icc (0 : ℝ) 2 × ({0, 1, 2} : Set ℝ))))
        (p := p) (q := q) trivial trivial
      have hval : edist (dist p.1 q.1) (dist p.2 q.2) = 2 := by
        rw [Subtype.dist_eq, Subtype.dist_eq, edist_dist, Real.dist_eq, Real.dist_eq, Real.dist_eq]
        change ENNReal.ofReal |(|(0 : ℝ) - 2| - |(0 : ℝ) - 0|)| = 2
        norm_num
      rwa [hval] at hpq
  rw [huniv_dis, ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top]

/-- Strict separation benchmark $d_{\mathrm{GH}} = d_{\mathrm{GH}}^{\mathrm{us}} =
d_{\mathrm{GH}}^{\mathrm{ls}} < d_{\mathrm{GH}}^{\mathrm{rc}}$ on $X = [0, 2]$ and
$Y = \{0, 1, 2\}$. -/
theorem ghEDist_Icc_zero_two_threePoint_lt_rcGHEDist :
    ghEDist (Set.Icc (0 : ℝ) 2) ({0, 1, 2} : Set ℝ) <
      rcGHEDist (Set.Icc (0 : ℝ) 2) ({0, 1, 2} : Set ℝ) :=
  (ghEDist_Icc_zero_two_threePoint_le_half.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num))).trans_eq
    (ENNReal.ofReal_one.trans rcGHEDist_Icc_zero_two_threePoint_eq_one.symm)

end NonVacuityAndSeparationBenchmarks

end Papers.arxiv_2603_26428
