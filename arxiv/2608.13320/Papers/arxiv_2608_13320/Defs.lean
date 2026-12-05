module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David V. Feldman, Alexander Wilce, "A Note
   on Compactness and Clique Size", arXiv:2608.13320, https://arxiv.org/abs/2608.13320. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Topology.Compactness.UltrafilterCompact

/-!
# Cliques of Closed Orthogonality Relations, Chromatic Numbers, and Compactness Hierarchy

This module formalizes the foundational definitions, Section 1 theorems, chromatic invariants, and
hierarchy equivalences from David V. Feldman and Alexander Wilce, *A Note on Compactness and Clique
Size* (`arXiv:2608.13320`).

On a topological space $X$, an *orthogonality relation* is an irreflexive symmetric binary relation
$R \subseteq X \times X$, typically closed in $X \times X$, and an *$R$-clique* is a pairwise
$R$-related subset $A \subseteq X$. We define finite/bounded clique predicates, `cliqueSupremum`,
bundled `ClosedOrthogonality` and `OpenCover`, the cover $\mathrm{Cov}(R)$ of $R$-free opens
(`orthogonalityCov`), the chromatic numbers $\chi(R)$ and $\chi_{\mathrm{op}}(R)$, and the space
classes `FiniteCliqueSpace`, `BoundedCliqueSpace`, and `FiniteOpenChromaticSpace`.

## Main declarations

- `Papers.arxiv_2608_13320.IsOrthogonalityRel`, `Papers.arxiv_2608_13320.IsClosedOrthogonality`,
  `Papers.arxiv_2608_13320.ClosedOrthogonality`, `Papers.arxiv_2608_13320.OpenCover`,
  `Papers.arxiv_2608_13320.symmetrizeRel`, `Papers.arxiv_2608_13320.IsRelClique`,
  `Papers.arxiv_2608_13320.HasFiniteCliques`, `Papers.arxiv_2608_13320.HasBoundedCliques`,
  `Papers.arxiv_2608_13320.cliqueSupremum`: orthogonality relations, bundled closed
  orthogonalities and open covers, symmetrization, cliques, and clique supremum.
- `Papers.arxiv_2608_13320.orthogonalityCov`, `Papers.arxiv_2608_13320.chromaticNumber`,
  `Papers.arxiv_2608_13320.openChromaticNumber`,
  `Papers.arxiv_2608_13320.chromaticNumber_le_natCast_iff_exists_coloring`: $R$-free open covers,
  unrestricted and open chromatic numbers, and `Fin k`-coloring equivalence.
- `Papers.arxiv_2608_13320.FiniteCliqueSpace`, `Papers.arxiv_2608_13320.BoundedCliqueSpace`,
  `Papers.arxiv_2608_13320.FiniteOpenChromaticSpace`,
  `Papers.arxiv_2608_13320.finiteCliqueSpace_tfae`,
  `Papers.arxiv_2608_13320.compactSpace_of_metrizableSpace_finiteCliqueSpace`: hierarchy, $T_1$,
  and metrizable upgrades.

## Source correspondence

- Section 1, Definition 1 & Footnote 1: `IsOrthogonalityRel`, `IsClosedOrthogonality`,
  `ClosedOrthogonality`, `symmetrizeRel`, `IsRelClique`, `HasFiniteCliques`, `HasBoundedCliques`,
  `cliqueSupremum`.
- Section 1, Lemma 1:
  `hasBoundedCliques_of_compactSpace_of_isClosed_of_irrefl`,
  `IsClosedOrthogonality.hasBoundedCliques_of_compactSpace`, `boundedCliqueSpace_of_compactSpace`.
- Section 1, Remark 1(i) & Section 5: `orthogonalityCov`,
  `chromaticNumber`, `openChromaticNumber`, `openChromaticNumber_lt_top_of_compactSpace`,
  `chromaticNumber_le_natCast_iff_exists_coloring`, `FiniteOpenChromaticSpace`.
- Section 1, Definition 2: `FiniteCliqueSpace`, `BoundedCliqueSpace`,
  `finiteCliqueSpace_iff_forall_isClosed_irrefl`, `boundedCliqueSpace_iff_forall_isClosed_irrefl`,
  `finiteCliqueSpace_iff_forall_isClosed_irrefl_symmetrizeRel`,
  `boundedCliqueSpace_iff_forall_isClosed_irrefl_symmetrizeRel`.
- Section 1, Lemma 2 & Corollary 1:
  `FiniteCliqueSpace.limitPointCompactSpace`, `finiteCliqueSpace_of_omegaLimitPointCompactSpace`,
  `instFiniteCliqueSpaceOfCountablyCompactSpace`, `finiteCliqueSpace_iff_limitPointCompactSpace`,
  `finiteCliqueSpace_iff_countablyCompactSpace`, `finiteCliqueSpace_tfae`,
  `compactSpace_of_metrizableSpace_finiteCliqueSpace`,
  `boundedCliqueSpace_of_metrizableSpace_finiteCliqueSpace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_13320

open Filter Function Set Topology TopologicalSpace

/-! ### 1. Orthogonality relations, closed orthogonalities, open covers, and symmetrization -/

section OrthogonalitySet
variable {X : Type*}

/-- An *orthogonality relation* on $X$ is an irreflexive symmetric binary relation. -/
def IsOrthogonalityRel (R : Set (X × X)) : Prop :=
  (∀ x : X, (x, x) ∉ R) ∧ ∀ ⦃x y : X⦄, (x, y) ∈ R → (y, x) ∈ R
lemma isOrthogonalityRel_def (R : Set (X × X)) :
    IsOrthogonalityRel R = ((∀ x : X, (x, x) ∉ R) ∧ ∀ ⦃x y : X⦄, (x, y) ∈ R → (y, x) ∈ R) := by rfl
@[simp, grind =] theorem isOrthogonalityRel_iff {R : Set (X × X)} :
    IsOrthogonalityRel R ↔ (∀ x : X, (x, x) ∉ R) ∧ ∀ ⦃x y : X⦄, (x, y) ∈ R → (y, x) ∈ R := by rfl
/-- Irreflexivity of an orthogonality relation. -/
theorem IsOrthogonalityRel.irrefl {R : Set (X × X)} (hR : IsOrthogonalityRel R) (x : X) :
    (x, x) ∉ R := (isOrthogonalityRel_iff.mp hR).1 x
/-- Symmetry of an orthogonality relation. -/
theorem IsOrthogonalityRel.symm {R : Set (X × X)} (hR : IsOrthogonalityRel R) {x y : X}
    (hxy : (x, y) ∈ R) : (y, x) ∈ R := (isOrthogonalityRel_iff.mp hR).2 hxy
/-- Related elements of an orthogonality relation are distinct. -/
theorem IsOrthogonalityRel.ne_of_mem {R : Set (X × X)} (hR : IsOrthogonalityRel R) {x y : X}
    (hxy : (x, y) ∈ R) : x ≠ y := fun h ↦ hR.irrefl x (h ▸ hxy)
/-- The empty relation is an orthogonality relation. -/
theorem isOrthogonalityRel_empty : IsOrthogonalityRel (∅ : Set (X × X)) :=
  isOrthogonalityRel_iff.mpr ⟨fun _ h ↦ h, fun _ _ h ↦ h⟩

/-- The *symmetrization* $R \cup R^t$ of a binary relation $R \subseteq X \times X$. -/
def symmetrizeRel (R : Set (X × X)) : Set (X × X) := R ∪ Prod.swap ⁻¹' R
lemma symmetrizeRel_def (R : Set (X × X)) : symmetrizeRel R = R ∪ Prod.swap ⁻¹' R := by rfl
@[simp, grind =] theorem mem_symmetrizeRel_iff {R : Set (X × X)} {p : X × X} :
    p ∈ symmetrizeRel R ↔ p ∈ R ∨ p.swap ∈ R := by simp [symmetrizeRel_def]
/-- Every binary relation is contained in its symmetrization. -/
theorem subset_symmetrizeRel (R : Set (X × X)) : R ⊆ symmetrizeRel R := by
  rw [symmetrizeRel_def]; exact subset_union_left
/-- Monotonicity of `symmetrizeRel` with respect to set inclusion. -/
theorem symmetrizeRel_mono {R₁ R₂ : Set (X × X)} (h : R₁ ⊆ R₂) :
    symmetrizeRel R₁ ⊆ symmetrizeRel R₂ := by
  rw [symmetrizeRel_def, symmetrizeRel_def]; exact union_subset_union h (preimage_mono h)
/-- An orthogonality relation equals its own symmetrization. -/
theorem IsOrthogonalityRel.symmetrizeRel_eq {R : Set (X × X)} (hR : IsOrthogonalityRel R) :
    symmetrizeRel R = R := by
  ext ⟨x, y⟩; simp only [mem_symmetrizeRel_iff, Prod.swap_prod_mk, or_iff_left_iff_imp]
  exact fun hyx ↦ hR.symm hyx
/-- The symmetrization of any irreflexive binary relation is an orthogonality relation. -/
theorem isOrthogonalityRel_symmetrizeRel {R : Set (X × X)} (hirr : ∀ x : X, (x, x) ∉ R) :
    IsOrthogonalityRel (symmetrizeRel R) := by
  refine isOrthogonalityRel_iff.mpr ⟨fun x hx ↦ ?_, fun _ _ hxy ↦ ?_⟩
  · rcases mem_symmetrizeRel_iff.mp hx with h | h <;> exact hirr x h
  · exact mem_symmetrizeRel_iff.mpr (mem_symmetrizeRel_iff.mp hxy).symm
end OrthogonalitySet

section ClosedOrthogonality
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A *closed orthogonality relation* on $X$ is a closed subset $R \subseteq X \times X$ that is an
orthogonality relation. -/
def IsClosedOrthogonality (R : Set (X × X)) : Prop := IsClosed R ∧ IsOrthogonalityRel R
lemma isClosedOrthogonality_def (R : Set (X × X)) :
    IsClosedOrthogonality R = (IsClosed R ∧ IsOrthogonalityRel R) := by rfl
@[simp, grind =] theorem isClosedOrthogonality_iff {R : Set (X × X)} :
    IsClosedOrthogonality R ↔ IsClosed R ∧ IsOrthogonalityRel R := by rfl
/-- Closedness of a closed orthogonality relation in $X \times X$. -/
theorem IsClosedOrthogonality.isClosed {R : Set (X × X)} (hR : IsClosedOrthogonality R) :
    IsClosed R := (isClosedOrthogonality_iff.mp hR).1
/-- Underlying orthogonality relation of a closed orthogonality relation. -/
theorem IsClosedOrthogonality.isOrthogonalityRel {R : Set (X × X)} (hR : IsClosedOrthogonality R) :
    IsOrthogonalityRel R := (isClosedOrthogonality_iff.mp hR).2
/-- Irreflexivity of a closed orthogonality relation. -/
theorem IsClosedOrthogonality.irrefl {R : Set (X × X)} (hR : IsClosedOrthogonality R) (x : X) :
    (x, x) ∉ R := hR.isOrthogonalityRel.irrefl x
/-- Symmetry of a closed orthogonality relation. -/
theorem IsClosedOrthogonality.symm {R : Set (X × X)} (hR : IsClosedOrthogonality R) {x y : X}
    (hxy : (x, y) ∈ R) : (y, x) ∈ R := hR.isOrthogonalityRel.symm hxy
/-- Distinctness of related points in a closed orthogonality relation. -/
theorem IsClosedOrthogonality.ne_of_mem {R : Set (X × X)} (hR : IsClosedOrthogonality R) {x y : X}
    (hxy : (x, y) ∈ R) : x ≠ y := hR.isOrthogonalityRel.ne_of_mem hxy
/-- The empty relation is a closed orthogonality relation. -/
theorem isClosedOrthogonality_empty : IsClosedOrthogonality (∅ : Set (X × X)) :=
  isClosedOrthogonality_iff.mpr ⟨isClosed_empty, isOrthogonalityRel_empty⟩
/-- Pulling back a closed orthogonality along `Prod.map f f` for continuous $f : X \to Y$. -/
theorem IsClosedOrthogonality.preimage_prodMap {R : Set (Y × Y)} (hR : IsClosedOrthogonality R)
    {f : X → Y} (hf : Continuous f) : IsClosedOrthogonality (Prod.map f f ⁻¹' R) :=
  isClosedOrthogonality_iff.mpr
    ⟨hR.isClosed.preimage (hf.prodMap hf),
      isOrthogonalityRel_iff.mpr ⟨fun x hx ↦ hR.irrefl (f x) hx, fun _ _ hxy ↦ hR.symm hxy⟩⟩
/-- The symmetrization of a closed irreflexive relation on $X$ is a closed orthogonality. -/
theorem isClosedOrthogonality_symmetrizeRel {R : Set (X × X)} (hcl : IsClosed R)
    (hirr : ∀ x : X, (x, x) ∉ R) : IsClosedOrthogonality (symmetrizeRel R) := by
  refine isClosedOrthogonality_iff.mpr ⟨?_, isOrthogonalityRel_symmetrizeRel hirr⟩
  rw [symmetrizeRel_def]; exact hcl.union (hcl.preimage continuous_swap)
end ClosedOrthogonality

/-- Bundled closed orthogonality on $X$, ordered by inclusion of subsets of $X \times X$. -/
@[ext] structure ClosedOrthogonality (X : Type*) [TopologicalSpace X] where
  /-- Underlying subset of $X \times X$. -/
  rel : Set (X × X)
  /-- Closedness of `rel` in the product topology on $X \times X$. -/
  isClosed : IsClosed rel
  /-- Irreflexivity of `rel`. -/
  irrefl : ∀ x : X, (x, x) ∉ rel
  /-- Symmetry of `rel`. -/
  symm : ∀ ⦃x y : X⦄, (x, y) ∈ rel → (y, x) ∈ rel

section ClosedOrthogonalityAPI
variable {X : Type*} [TopologicalSpace X]

/-- Inclusion partial order on bundled closed orthogonality relations. -/
instance instPartialOrderClosedOrthogonality : PartialOrder (ClosedOrthogonality X) :=
  PartialOrder.lift ClosedOrthogonality.rel fun _ _ ↦ ClosedOrthogonality.ext
@[simp, grind =] theorem ClosedOrthogonality.le_iff {R₁ R₂ : ClosedOrthogonality X} :
    R₁ ≤ R₂ ↔ R₁.rel ⊆ R₂.rel := by rfl
/-- Least closed orthogonality relation on $X$, given by the empty relation. -/
instance instOrderBotClosedOrthogonality : OrderBot (ClosedOrthogonality X) where
  bot := ⟨∅, isClosed_empty, fun _ h ↦ h, fun _ _ h ↦ h⟩
  bot_le _ := empty_subset _
@[simp, grind =] theorem ClosedOrthogonality.bot_rel : (⊥ : ClosedOrthogonality X).rel = ∅ := by rfl
/-- Default inhabitant of `ClosedOrthogonality X` given by `⊥`. -/
instance instInhabitedClosedOrthogonality : Inhabited (ClosedOrthogonality X) := ⟨⊥⟩
/-- The underlying set of a bundled `ClosedOrthogonality` satisfies `IsOrthogonalityRel`. -/
theorem ClosedOrthogonality.isOrthogonalityRel (R : ClosedOrthogonality X) :
    IsOrthogonalityRel R.rel := isOrthogonalityRel_iff.mpr ⟨R.irrefl, R.symm⟩
/-- The underlying set of a bundled `ClosedOrthogonality` satisfies `IsClosedOrthogonality`. -/
theorem ClosedOrthogonality.isClosedOrthogonality (R : ClosedOrthogonality X) :
    IsClosedOrthogonality R.rel := isClosedOrthogonality_iff.mpr ⟨R.isClosed, R.isOrthogonalityRel⟩
/-- Bundles a proof of `IsClosedOrthogonality R` as a `ClosedOrthogonality X`. -/
def IsClosedOrthogonality.toClosedOrthogonality {R : Set (X × X)} (hR : IsClosedOrthogonality R) :
    ClosedOrthogonality X := ⟨R, hR.isClosed, hR.irrefl, fun _ _ ↦ hR.symm⟩
@[simp, grind =] theorem IsClosedOrthogonality.toClosedOrthogonality_rel {R : Set (X × X)}
    (hR : IsClosedOrthogonality R) : hR.toClosedOrthogonality.rel = R := by rfl
end ClosedOrthogonalityAPI

/-- Bundled open cover of a topological space $X$, ordered by inclusion of member families. -/
@[ext] structure OpenCover (X : Type*) [TopologicalSpace X] where
  /-- Underlying family of open subsets of $X$. -/
  sets : Set (Set X)
  /-- Openness of every member set in `sets`. -/
  isOpen_mem : ∀ U ∈ sets, IsOpen U
  /-- Covering property $\bigcup \mathcal{U} = X$. -/
  sUnion_eq_univ : ⋃₀ sets = Set.univ

section OpenCoverAPI
variable {X : Type*} [TopologicalSpace X]

/-- Inclusion partial order on bundled open covers of $X$. -/
instance instPartialOrderOpenCover : PartialOrder (OpenCover X) :=
  PartialOrder.lift OpenCover.sets fun _ _ ↦ OpenCover.ext
@[simp, grind =] theorem OpenCover.le_iff {𝒰 𝒱 : OpenCover X} : 𝒰 ≤ 𝒱 ↔ 𝒰.sets ⊆ 𝒱.sets := by rfl
/-- Largest open cover of $X$, consisting of all open subsets of $X$. -/
instance instOrderTopOpenCover : OrderTop (OpenCover X) where
  top :=
    { sets := {U : Set X | IsOpen U}
      isOpen_mem := fun _ hU ↦ hU
      sUnion_eq_univ := eq_univ_iff_forall.mpr fun x ↦
        mem_sUnion.mpr ⟨Set.univ, isOpen_univ, mem_univ x⟩ }
  le_top 𝒰 U hU := 𝒰.isOpen_mem U hU
@[simp, grind =] theorem OpenCover.top_sets : (⊤ : OpenCover X).sets = {U : Set X | IsOpen U} := by
  rfl
/-- Default inhabitant of `OpenCover X` given by `⊤`. -/
instance instInhabitedOpenCover : Inhabited (OpenCover X) := ⟨⊤⟩
end OpenCoverAPI

/-! ### 2. Cliques, finite and bounded clique properties, and clique supremum -/

section Cliques
variable {X : Type*}

/-- A subset $A \subseteq X$ is an *$R$-clique* if distinct elements of $A$ are $R$-related. -/
def IsRelClique (R : Set (X × X)) (A : Set X) : Prop := A.Pairwise fun x y ↦ (x, y) ∈ R
lemma isRelClique_def (R : Set (X × X)) (A : Set X) :
    IsRelClique R A = A.Pairwise (fun x y ↦ (x, y) ∈ R) := by rfl
@[simp, grind =] theorem isRelClique_iff {R : Set (X × X)} {A : Set X} :
    IsRelClique R A ↔ A.Pairwise (fun x y ↦ (x, y) ∈ R) := by rfl
/-- Off-diagonal characterization: $A$ is an $R$-clique iff $A.\mathrm{offDiag} \subseteq R$. -/
theorem isRelClique_iff_offDiag_subset {R : Set (X × X)} {A : Set X} :
    IsRelClique R A ↔ A.offDiag ⊆ R := by
  rw [isRelClique_iff]
  exact ⟨fun hA ⟨_, _⟩ ⟨hx, hy, hne⟩ ↦ hA hx hy hne, fun hsub _ hx _ hy hne ↦ hsub ⟨hx, hy, hne⟩⟩
/-- The empty set is a clique of every binary relation. -/
theorem isRelClique_empty (R : Set (X × X)) : IsRelClique R ∅ :=
  isRelClique_iff.mpr (pairwise_empty _)
/-- Every singleton subset is a clique of every binary relation. -/
theorem isRelClique_singleton (R : Set (X × X)) (x : X) : IsRelClique R {x} :=
  isRelClique_iff.mpr (pairwise_singleton x _)
/-- Every subset of an $R$-clique is an $R$-clique. -/
theorem IsRelClique.subset {R : Set (X × X)} {A B : Set X} (hA : IsRelClique R A) (hBA : B ⊆ A) :
    IsRelClique R B := isRelClique_iff.mpr ((isRelClique_iff.mp hA).mono hBA)
/-- Enlarging the binary relation preserves cliques. -/
theorem IsRelClique.mono {R₁ R₂ : Set (X × X)} {A : Set X} (hA : IsRelClique R₁ A) (h : R₁ ⊆ R₂) :
    IsRelClique R₂ A := isRelClique_iff.mpr ((isRelClique_iff.mp hA).imp fun _ _ hxy ↦ h hxy)
/-- Every $R$-clique is also a clique of `symmetrizeRel R`. -/
theorem IsRelClique.symmetrizeRel {R : Set (X × X)} {A : Set X} (hA : IsRelClique R A) :
    IsRelClique (symmetrizeRel R) A := hA.mono (subset_symmetrizeRel R)
/-- Cliques of `symmetrizeRel R` unfolded via symmetric disjunction. -/
theorem isRelClique_symmetrizeRel_iff {R : Set (X × X)} {A : Set X} :
    IsRelClique (symmetrizeRel R) A ↔ A.Pairwise fun x y ↦ (x, y) ∈ R ∨ (y, x) ∈ R := by
  simp [isRelClique_iff]

/-- A binary relation $R$ has *finite cliques* if every $R$-clique is finite. -/
def HasFiniteCliques (R : Set (X × X)) : Prop := ∀ A : Set X, IsRelClique R A → A.Finite
lemma hasFiniteCliques_def (R : Set (X × X)) :
    HasFiniteCliques R = ∀ A : Set X, IsRelClique R A → A.Finite := by rfl
@[simp, grind =] theorem hasFiniteCliques_iff {R : Set (X × X)} :
    HasFiniteCliques R ↔ ∀ A : Set X, IsRelClique R A → A.Finite := by rfl
/-- Antitonicity of `HasFiniteCliques` with respect to relation inclusion. -/
theorem HasFiniteCliques.anti {R₁ R₂ : Set (X × X)} (hR : HasFiniteCliques R₂) (h : R₁ ⊆ R₂) :
    HasFiniteCliques R₁ :=
  hasFiniteCliques_iff.mpr fun A hA ↦ hasFiniteCliques_iff.mp hR A (hA.mono h)

/-- A relation $R$ has *bounded cliques* if some $n \in \mathbb{N}$ bounds $|A|$ for all cliques. -/
def HasBoundedCliques (R : Set (X × X)) : Prop :=
  ∃ n : ℕ, ∀ A : Set X, IsRelClique R A → A.encard ≤ n
lemma hasBoundedCliques_def (R : Set (X × X)) :
    HasBoundedCliques R = ∃ n : ℕ, ∀ A : Set X, IsRelClique R A → A.encard ≤ n := by rfl
@[simp, grind =] theorem hasBoundedCliques_iff {R : Set (X × X)} :
    HasBoundedCliques R ↔ ∃ n : ℕ, ∀ A : Set X, IsRelClique R A → A.encard ≤ n := by rfl
/-- Every relation with bounded cliques has finite cliques. -/
theorem HasBoundedCliques.hasFiniteCliques {R : Set (X × X)} (hR : HasBoundedCliques R) :
    HasFiniteCliques R := by
  rcases hasBoundedCliques_iff.mp hR with ⟨n, hn⟩
  exact hasFiniteCliques_iff.mpr fun A hA ↦
    encard_lt_top_iff.mp ((hn A hA).trans_lt (ENat.natCast_lt_top n))
/-- Antitonicity of `HasBoundedCliques` with respect to relation inclusion. -/
theorem HasBoundedCliques.anti {R₁ R₂ : Set (X × X)} (hR : HasBoundedCliques R₂) (h : R₁ ⊆ R₂) :
    HasBoundedCliques R₁ := by
  rcases hasBoundedCliques_iff.mp hR with ⟨n, hn⟩
  exact hasBoundedCliques_iff.mpr ⟨n, fun A hA ↦ hn A (hA.mono h)⟩
/-- Characterization of `HasBoundedCliques` via uniform `Set.ncard` bounds on finite cliques. -/
theorem hasBoundedCliques_iff_finite_ncard {R : Set (X × X)} :
    HasBoundedCliques R ↔ ∃ n : ℕ, ∀ A : Set X, IsRelClique R A → A.Finite → A.ncard ≤ n := by
  rw [hasBoundedCliques_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, fun A hA hfin ↦
      ENat.natCast_le_natCast.mp (hfin.cast_ncard_eq ▸ hn A hA)⟩,
    fun ⟨n, hn⟩ ↦ ⟨n, fun A hA ↦ ?_⟩⟩
  by_cases hfin : A.Finite
  · exact hfin.cast_ncard_eq ▸ ENat.natCast_le_natCast.mpr (hn A hA hfin)
  · exfalso; have hinf : A.Infinite := hfin
    obtain ⟨s, hsA, hscard⟩ := hinf.exists_subset_card_eq (n + 1)
    have hle := hn (s : Set X) (hA.subset hsA) s.finite_toSet
    rw [Set.ncard_coe_finset, hscard] at hle; omega

/-- Supremum in $\mathbb{N}_\infty$ of the extended cardinalities of all $R$-cliques in $X$. -/
noncomputable def cliqueSupremum (R : Set (X × X)) : ℕ∞ :=
  sSup (Set.encard '' {A : Set X | IsRelClique R A})
lemma cliqueSupremum_def (R : Set (X × X)) :
    cliqueSupremum R = sSup (Set.encard '' {A : Set X | IsRelClique R A}) := by rfl
/-- Every $R$-clique has extended cardinality at most `cliqueSupremum R`. -/
theorem encard_le_cliqueSupremum_of_isRelClique {R : Set (X × X)} {A : Set X}
    (hA : IsRelClique R A) : A.encard ≤ cliqueSupremum R := by
  rw [cliqueSupremum_def]; exact le_sSup ⟨A, hA, rfl⟩
/-- Upper-bound universal property of `cliqueSupremum`. -/
theorem cliqueSupremum_le_iff {R : Set (X × X)} {m : ℕ∞} :
    cliqueSupremum R ≤ m ↔ ∀ A : Set X, IsRelClique R A → A.encard ≤ m := by
  rw [cliqueSupremum_def, sSup_le_iff]; refine ⟨fun h A hA ↦ h A.encard ⟨A, hA, rfl⟩, ?_⟩
  rintro h _ ⟨A, hA, rfl⟩; exact h A hA
/-- A relation has bounded cliques iff its clique supremum is strictly less than $\top$. -/
theorem hasBoundedCliques_iff_cliqueSupremum_lt_top {R : Set (X × X)} :
    HasBoundedCliques R ↔ cliqueSupremum R < ⊤ := by
  rw [hasBoundedCliques_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ (cliqueSupremum_le_iff.mpr hn).trans_lt (ENat.natCast_lt_top n),
    fun hlt ↦ ?_⟩
  lift cliqueSupremum R to ℕ using hlt.ne with n hn
  exact ⟨n, cliqueSupremum_le_iff.mp hn.symm.le⟩
/-- Monotonicity of `cliqueSupremum` with respect to relation inclusion. -/
theorem cliqueSupremum_mono {R₁ R₂ : Set (X × X)} (h : R₁ ⊆ R₂) :
    cliqueSupremum R₁ ≤ cliqueSupremum R₂ :=
  cliqueSupremum_le_iff.mpr fun _ hA ↦ encard_le_cliqueSupremum_of_isRelClique (hA.mono h)
end Cliques

/-! ### 3. Totally non-$R$-related open sets and chromatic numbers -/

section ChromaticSet
variable {X : Type*}

/-- Any $R$-clique meets any $R$-free subset $U \subseteq X$ in at most one point. -/
theorem subsingleton_inter_of_isRelClique_of_disjoint {R : Set (X × X)} {A U : Set X}
    (hA : IsRelClique R A) (hU : Disjoint (U ×ˢ U) R) : (A ∩ U).Subsingleton := by
  rintro x ⟨hxA, hxU⟩ y ⟨hyA, hyU⟩; by_contra hne
  exact disjoint_left.mp hU ⟨hxU, hyU⟩ (isRelClique_iff.mp hA hxA hyA hne)

/-- Unrestricted *chromatic number* $\chi(R) \in \mathbb{N}_\infty$, the least extended cardinality
of a cover of $X$ by $R$-free subsets. -/
noncomputable def chromaticNumber (R : Set (X × X)) : ℕ∞ :=
  sInf (Set.encard '' {𝒞 : Set (Set X) | (∀ C ∈ 𝒞, Disjoint (C ×ˢ C) R) ∧ ⋃₀ 𝒞 = Set.univ})
lemma chromaticNumber_def (R : Set (X × X)) :
    chromaticNumber R = sInf (Set.encard '' {𝒞 : Set (Set X) |
      (∀ C ∈ 𝒞, Disjoint (C ×ˢ C) R) ∧ ⋃₀ 𝒞 = Set.univ}) := by rfl
/-- Every $R$-clique has extended cardinality at most $\chi(R)$. -/
theorem encard_le_chromaticNumber_of_isRelClique {R : Set (X × X)} {A : Set X}
    (hA : IsRelClique R A) : A.encard ≤ chromaticNumber R := by
  rw [chromaticNumber_def, le_sInf_iff]; rintro _ ⟨𝒞, ⟨hdisj, hcov⟩, rfl⟩
  have hex : ∀ a : A, ∃ C : 𝒞, a.1 ∈ C.1 := fun a ↦
    let ⟨C, hC, haC⟩ := mem_sUnion.mp (hcov.symm ▸ mem_univ a.1); ⟨⟨C, hC⟩, haC⟩
  choose f hf using hex
  have hfinj : Injective f := fun a b hab ↦ Subtype.ext <|
    (subsingleton_inter_of_isRelClique_of_disjoint hA (hdisj (f a).1 (f a).2))
      ⟨a.2, hf a⟩ ⟨b.2, hab ▸ hf b⟩
  simpa only [ENat.card_coe_set_eq] using ENat.card_le_card_of_injective hfinj
/-- The clique supremum of $R$ is bounded above by $\chi(R)$. -/
theorem cliqueSupremum_le_chromaticNumber (R : Set (X × X)) :
    cliqueSupremum R ≤ chromaticNumber R :=
  cliqueSupremum_le_iff.mpr fun _ ↦ encard_le_chromaticNumber_of_isRelClique

private lemma enat_sInf_le_coe_iff {S : Set ℕ∞} {k : ℕ} :
    sInf S ≤ (k : ℕ∞) ↔ ∃ b ∈ S, b ≤ (k : ℕ∞) := by
  refine ⟨fun hle ↦ ?_, fun ⟨b, hbS, hbk⟩ ↦ (sInf_le hbS).trans hbk⟩
  by_contra! hgt
  have hge : ((k + 1 : ℕ) : ℕ∞) ≤ sInf S := le_sInf fun b hbS ↦ Order.add_one_le_of_lt (hgt b hbS)
  exact (Nat.not_succ_le_self k) (ENat.natCast_le_natCast.mp (hge.trans hle))

/-- Characterization of $\chi(R) \le k$ via proper `Fin k`-colorings $c : X \to \mathrm{Fin}\ k$. -/
theorem chromaticNumber_le_natCast_iff_exists_coloring {R : Set (X × X)} {k : ℕ} :
    chromaticNumber R ≤ (k : ℕ∞) ↔ ∃ c : X → Fin k, ∀ ⦃x y : X⦄, (x, y) ∈ R → c x ≠ c y := by
  classical
  rw [chromaticNumber_def, enat_sInf_le_coe_iff]
  constructor
  · rintro ⟨_, ⟨𝒞, ⟨hdisj, hcov⟩, rfl⟩, hcard⟩
    have hfin : 𝒞.Finite := encard_lt_top_iff.mp (hcard.trans_lt (ENat.natCast_lt_top k))
    let s : Finset (Set X) := hfin.toFinset
    have hscard : s.card ≤ k := ENat.natCast_le_natCast.mp <| by
      rwa [← Set.encard_coe_eq_coe_finsetCard, hfin.coe_toFinset]
    have hex : ∀ x : X, ∃ C : s, x ∈ C.1 := fun x ↦
      let ⟨C, hC, hxC⟩ := mem_sUnion.mp (hcov.symm ▸ mem_univ x)
      ⟨⟨C, hfin.mem_toFinset.mpr hC⟩, hxC⟩
    choose Cx hCx using hex; let e : s ≃ Fin s.card := s.equivFin
    refine ⟨fun x ↦ Fin.castLE hscard (e (Cx x)), fun x y hxy heq ↦ ?_⟩
    have hCeq : Cx x = Cx y := e.injective (Fin.castLE_injective hscard heq)
    exact disjoint_left.mp (hdisj (Cx x).1 (hfin.mem_toFinset.mp (Cx x).2))
      ⟨hCx x, hCeq ▸ hCx y⟩ hxy
  · rintro ⟨c, hc⟩
    let 𝒞 : Set (Set X) := range fun i : Fin k ↦ c ⁻¹' {i}
    refine ⟨𝒞.encard, ⟨𝒞, ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact disjoint_left.mpr fun ⟨_, _⟩ ⟨hx, hy⟩ hxy ↦ hc hxy (hx.trans hy.symm)
    · ext x
      simp only [𝒞, sUnion_range, mem_iUnion, mem_preimage, mem_singleton_iff, mem_univ, iff_true]
      exact ⟨c x, rfl⟩
    · calc 𝒞.encard = ((fun i : Fin k ↦ c ⁻¹' {i}) '' univ).encard := by rw [image_univ]
        _ ≤ (univ : Set (Fin k)).encard := encard_image_le _ _
        _ = (k : ℕ∞) := by simp
end ChromaticSet

section OpenChromatic
variable {X : Type*} [TopologicalSpace X]

/-- Family $\mathrm{Cov}(R)$ of open sets $U \subseteq X$ with $(U \times U) \cap R = \emptyset$. -/
def orthogonalityCov (R : Set (X × X)) : Set (Set X) :=
  {U : Set X | IsOpen U ∧ Disjoint (U ×ˢ U) R}
lemma orthogonalityCov_def (R : Set (X × X)) :
    orthogonalityCov R = {U : Set X | IsOpen U ∧ Disjoint (U ×ˢ U) R} := by rfl
@[simp, grind =] theorem mem_orthogonalityCov_iff {R : Set (X × X)} {U : Set X} :
    U ∈ orthogonalityCov R ↔ IsOpen U ∧ Disjoint (U ×ˢ U) R := by rfl
/-- Antitonicity of `orthogonalityCov` with respect to relation inclusion. -/
theorem orthogonalityCov_anti {R₁ R₂ : Set (X × X)} (h : R₁ ⊆ R₂) :
    orthogonalityCov R₂ ⊆ orthogonalityCov R₁ := fun _ hU ↦
  let ⟨hUo, hdisj⟩ := mem_orthogonalityCov_iff.mp hU
  mem_orthogonalityCov_iff.mpr ⟨hUo, hdisj.mono_right h⟩
/-- For any closed irreflexive relation $R$ on $X$, $\mathrm{Cov}(R)$ covers $X$. -/
theorem sUnion_orthogonalityCov_eq_univ {R : Set (X × X)} (hcl : IsClosed R)
    (hirr : ∀ x : X, (x, x) ∉ R) : ⋃₀ orthogonalityCov R = Set.univ := by
  refine eq_univ_iff_forall.mpr fun x ↦ ?_
  obtain ⟨U, V, hUo, hVo, hxU, hxV, hsub⟩ := isOpen_prod_iff.mp hcl.isOpen_compl x x (hirr x)
  exact mem_sUnion.mpr ⟨U ∩ V, mem_orthogonalityCov_iff.mpr
    ⟨hUo.inter hVo, disjoint_left.mpr fun ⟨_, _⟩ ⟨ha, hb⟩ hR ↦ hsub ⟨ha.1, hb.2⟩ hR⟩,
    ⟨hxU, hxV⟩⟩
/-- For every closed orthogonality relation $R$ on $X$, $\mathrm{Cov}(R)$ covers $X$. -/
theorem IsClosedOrthogonality.sUnion_orthogonalityCov_eq_univ {R : Set (X × X)}
    (hR : IsClosedOrthogonality R) : ⋃₀ orthogonalityCov R = Set.univ :=
  Papers.arxiv_2608_13320.sUnion_orthogonalityCov_eq_univ hR.isClosed hR.irrefl

/-- The *open chromatic number* $\chi_{\mathrm{op}}(R) \in \mathbb{N}_\infty$, the least extended
cardinality of a cover of $X$ by $R$-free open sets. -/
noncomputable def openChromaticNumber (R : Set (X × X)) : ℕ∞ :=
  sInf (Set.encard '' {𝒞 : Set (Set X) | 𝒞 ⊆ orthogonalityCov R ∧ ⋃₀ 𝒞 = Set.univ})
lemma openChromaticNumber_def (R : Set (X × X)) :
    openChromaticNumber R =
      sInf (Set.encard '' {𝒞 : Set (Set X) | 𝒞 ⊆ orthogonalityCov R ∧ ⋃₀ 𝒞 = Set.univ}) := by rfl
/-- Characterization of $\chi_{\mathrm{op}}(R) \le k$ via covers of size at most $k$ in
`orthogonalityCov R`. -/
theorem openChromaticNumber_le_natCast_iff {R : Set (X × X)} {k : ℕ} :
    openChromaticNumber R ≤ (k : ℕ∞) ↔
      ∃ 𝒞 : Set (Set X), 𝒞 ⊆ orthogonalityCov R ∧ ⋃₀ 𝒞 = Set.univ ∧ 𝒞.encard ≤ (k : ℕ∞) := by
  rw [openChromaticNumber_def, enat_sInf_le_coe_iff]
  exact ⟨fun ⟨_, ⟨𝒞, ⟨hsub, hcov⟩, rfl⟩, hle⟩ ↦ ⟨𝒞, hsub, hcov, hle⟩,
    fun ⟨𝒞, hsub, hcov, hle⟩ ↦ ⟨𝒞.encard, ⟨𝒞, ⟨hsub, hcov⟩, rfl⟩, hle⟩⟩
/-- Unrestricted chromatic number is bounded above by $\chi_{\mathrm{op}}(R)$. -/
theorem chromaticNumber_le_openChromaticNumber (R : Set (X × X)) :
    chromaticNumber R ≤ openChromaticNumber R := by
  rw [chromaticNumber_def, openChromaticNumber_def]
  exact sInf_le_sInf (image_mono fun 𝒞 ⟨hsub, hcov⟩ ↦
    ⟨fun C hC ↦ (mem_orthogonalityCov_iff.mp (hsub hC)).2, hcov⟩)
/-- Every $R$-clique has extended cardinality at most $\chi_{\mathrm{op}}(R)$. -/
theorem encard_le_openChromaticNumber_of_isRelClique {R : Set (X × X)} {A : Set X}
    (hA : IsRelClique R A) : A.encard ≤ openChromaticNumber R :=
  (encard_le_chromaticNumber_of_isRelClique hA).trans (chromaticNumber_le_openChromaticNumber R)
/-- The clique supremum of $R$ is bounded above by $\chi_{\mathrm{op}}(R)$. -/
theorem cliqueSupremum_le_openChromaticNumber (R : Set (X × X)) :
    cliqueSupremum R ≤ openChromaticNumber R :=
  (cliqueSupremum_le_chromaticNumber R).trans (chromaticNumber_le_openChromaticNumber R)
/-- On a compact space $X$, every closed irreflexive relation $R$ satisfies
$\chi_{\mathrm{op}}(R) < \top$. -/
theorem openChromaticNumber_lt_top_of_compactSpace [CompactSpace X] {R : Set (X × X)}
    (hcl : IsClosed R) (hirr : ∀ x : X, (x, x) ∉ R) : openChromaticNumber R < ⊤ := by
  have hcov : (univ : Set X) ⊆ ⋃ U ∈ orthogonalityCov R, id U := by
    simpa only [id_eq, ← sUnion_eq_biUnion, sUnion_orthogonalityCov_eq_univ hcl hirr] using
      Subset.rfl
  obtain ⟨𝒞, h𝒞sub, h𝒞fin, h𝒞cov⟩ := isCompact_univ.elim_finite_subcover_image
    (b := orthogonalityCov R) (c := id) (fun _ hU ↦ (mem_orthogonalityCov_iff.mp hU).1) hcov
  have h𝒞univ : ⋃₀ 𝒞 = Set.univ :=
    univ_subset_iff.mp (by simpa only [id_eq, sUnion_eq_biUnion] using h𝒞cov)
  calc openChromaticNumber R ≤ 𝒞.encard := by
        rw [openChromaticNumber_def]; exact sInf_le ⟨𝒞, ⟨h𝒞sub, h𝒞univ⟩, rfl⟩
    _ < ⊤ := encard_lt_top_iff.mpr h𝒞fin
/-- Every closed orthogonality $R$ on a compact space $X$ has $\chi_{\mathrm{op}}(R) < \top$. -/
theorem IsClosedOrthogonality.openChromaticNumber_lt_top_of_compactSpace [CompactSpace X]
    {R : Set (X × X)} (hR : IsClosedOrthogonality R) : openChromaticNumber R < ⊤ :=
  Papers.arxiv_2608_13320.openChromaticNumber_lt_top_of_compactSpace hR.isClosed hR.irrefl
/-- On a compact space $X$, every closed irreflexive relation $R$ has bounded cliques (with no
separation axiom required). -/
theorem hasBoundedCliques_of_compactSpace_of_isClosed_of_irrefl [CompactSpace X] {R : Set (X × X)}
    (hcl : IsClosed R) (hirr : ∀ x : X, (x, x) ∉ R) : HasBoundedCliques R :=
  hasBoundedCliques_iff_cliqueSupremum_lt_top.mpr <|
    (cliqueSupremum_le_openChromaticNumber R).trans_lt
      (openChromaticNumber_lt_top_of_compactSpace hcl hirr)
/-- Every closed orthogonality relation on a compact topological space has bounded cliques. -/
theorem IsClosedOrthogonality.hasBoundedCliques_of_compactSpace [CompactSpace X] {R : Set (X × X)}
    (hR : IsClosedOrthogonality R) : HasBoundedCliques R :=
  hasBoundedCliques_of_compactSpace_of_isClosed_of_irrefl hR.isClosed hR.irrefl
end OpenChromatic

/-! ### 4. Space classes, hierarchy, and compactness equivalences -/

/-- A space $X$ has *finite cliques* if every closed orthogonality on $X$ has finite cliques. -/
class FiniteCliqueSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every closed orthogonality relation on $X$ has finite cliques. -/
  forall_isClosedOrthogonality_hasFiniteCliques :
    ∀ ⦃R : Set (X × X)⦄, IsClosedOrthogonality R → HasFiniteCliques R
/-- A space $X$ has *bounded cliques* if every closed orthogonality on $X$ has bounded cliques. -/
class BoundedCliqueSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every closed orthogonality relation on $X$ has bounded cliques. -/
  forall_isClosedOrthogonality_hasBoundedCliques :
    ∀ ⦃R : Set (X × X)⦄, IsClosedOrthogonality R → HasBoundedCliques R
/-- A space $X$ has *finite open chromatic number* if $\chi_{\mathrm{op}}(R) < \top$ for all closed
orthogonalities $R$ on $X$. -/
class FiniteOpenChromaticSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every closed orthogonality relation on $X$ has finite open chromatic number. -/
  forall_isClosedOrthogonality_openChromaticNumber_lt_top :
    ∀ ⦃R : Set (X × X)⦄, IsClosedOrthogonality R → openChromaticNumber R < ⊤

section SpaceClasses
variable {X : Type*} [TopologicalSpace X]

@[simp, grind =] theorem finiteCliqueSpace_iff :
    FiniteCliqueSpace X ↔ ∀ ⦃R : Set (X × X)⦄, IsClosedOrthogonality R → HasFiniteCliques R :=
  ⟨fun h ↦ h.forall_isClosedOrthogonality_hasFiniteCliques, fun h ↦ ⟨h⟩⟩
/-- Symmetrized directed-graph characterization of `FiniteCliqueSpace`. -/
theorem finiteCliqueSpace_iff_forall_isClosed_irrefl_symmetrizeRel :
    FiniteCliqueSpace X ↔ ∀ ⦃R : Set (X × X)⦄, IsClosed R → (∀ x : X, (x, x) ∉ R) →
      HasFiniteCliques (symmetrizeRel R) :=
  ⟨fun h _ hcl hirr ↦ h.forall_isClosedOrthogonality_hasFiniteCliques
      (isClosedOrthogonality_symmetrizeRel hcl hirr),
    fun h ↦ ⟨fun R hR ↦ (h hR.isClosed hR.irrefl).anti (subset_symmetrizeRel R)⟩⟩
/-- Directed-graph characterization of `FiniteCliqueSpace` over closed irreflexive relations. -/
theorem finiteCliqueSpace_iff_forall_isClosed_irrefl :
    FiniteCliqueSpace X ↔ ∀ ⦃R : Set (X × X)⦄, IsClosed R → (∀ x : X, (x, x) ∉ R) →
      HasFiniteCliques R := by
  rw [finiteCliqueSpace_iff_forall_isClosed_irrefl_symmetrizeRel]
  refine ⟨fun h R hcl hirr ↦ (h hcl hirr).anti (subset_symmetrizeRel R), fun h R hcl hirr ↦ ?_⟩
  have hsymm := isClosedOrthogonality_symmetrizeRel hcl hirr; exact h hsymm.isClosed hsymm.irrefl

@[simp, grind =] theorem boundedCliqueSpace_iff :
    BoundedCliqueSpace X ↔ ∀ ⦃R : Set (X × X)⦄, IsClosedOrthogonality R → HasBoundedCliques R :=
  ⟨fun h ↦ h.forall_isClosedOrthogonality_hasBoundedCliques, fun h ↦ ⟨h⟩⟩
/-- Symmetrized directed-graph characterization of `BoundedCliqueSpace`. -/
theorem boundedCliqueSpace_iff_forall_isClosed_irrefl_symmetrizeRel :
    BoundedCliqueSpace X ↔ ∀ ⦃R : Set (X × X)⦄, IsClosed R → (∀ x : X, (x, x) ∉ R) →
      HasBoundedCliques (symmetrizeRel R) :=
  ⟨fun h _ hcl hirr ↦ h.forall_isClosedOrthogonality_hasBoundedCliques
      (isClosedOrthogonality_symmetrizeRel hcl hirr),
    fun h ↦ ⟨fun R hR ↦ (h hR.isClosed hR.irrefl).anti (subset_symmetrizeRel R)⟩⟩
/-- Directed-graph characterization of `BoundedCliqueSpace` over closed irreflexive relations. -/
theorem boundedCliqueSpace_iff_forall_isClosed_irrefl :
    BoundedCliqueSpace X ↔ ∀ ⦃R : Set (X × X)⦄, IsClosed R → (∀ x : X, (x, x) ∉ R) →
      HasBoundedCliques R := by
  rw [boundedCliqueSpace_iff_forall_isClosed_irrefl_symmetrizeRel]
  refine ⟨fun h R hcl hirr ↦ (h hcl hirr).anti (subset_symmetrizeRel R), fun h R hcl hirr ↦ ?_⟩
  have hsymm := isClosedOrthogonality_symmetrizeRel hcl hirr; exact h hsymm.isClosed hsymm.irrefl

@[simp, grind =] theorem finiteOpenChromaticSpace_iff :
    FiniteOpenChromaticSpace X ↔
      ∀ ⦃R : Set (X × X)⦄, IsClosedOrthogonality R → openChromaticNumber R < ⊤ :=
  ⟨fun h ↦ h.forall_isClosedOrthogonality_openChromaticNumber_lt_top, fun h ↦ ⟨h⟩⟩
/-- Every compact topological space has finite open chromatic number. -/
instance (priority := 100) instFiniteOpenChromaticSpaceOfCompactSpace [CompactSpace X] :
    FiniteOpenChromaticSpace X where
  forall_isClosedOrthogonality_openChromaticNumber_lt_top _ hR :=
    hR.openChromaticNumber_lt_top_of_compactSpace
/-- Every topological space with finite open chromatic number has bounded cliques. -/
instance (priority := 100) instBoundedCliqueSpaceOfFiniteOpenChromaticSpace
    [FiniteOpenChromaticSpace X] : BoundedCliqueSpace X where
  forall_isClosedOrthogonality_hasBoundedCliques R hR :=
    hasBoundedCliques_iff_cliqueSupremum_lt_top.mpr <|
      (cliqueSupremum_le_openChromaticNumber R).trans_lt
        (FiniteOpenChromaticSpace.forall_isClosedOrthogonality_openChromaticNumber_lt_top hR)
/-- Every topological space with bounded cliques has finite cliques. -/
instance (priority := 100) instFiniteCliqueSpaceOfBoundedCliqueSpace [BoundedCliqueSpace X] :
    FiniteCliqueSpace X where
  forall_isClosedOrthogonality_hasFiniteCliques _ hR :=
    (BoundedCliqueSpace.forall_isClosedOrthogonality_hasBoundedCliques hR).hasFiniteCliques
/-- Every compact topological space has bounded cliques (with no separation axiom required). -/
theorem boundedCliqueSpace_of_compactSpace [CompactSpace X] : BoundedCliqueSpace X := inferInstance

/-- Every space with finite cliques is limit point compact (with no separation axiom required). -/
theorem FiniteCliqueSpace.limitPointCompactSpace [FiniteCliqueSpace X] :
    LimitPointCompactSpace X := by
  refine limitPointCompactSpace_iff.mpr fun A hAinf ↦ ?_
  by_contra! hno
  have hA_closed : IsClosed A := isClosed_of_closure_subset fun x hx ↦ by
    by_contra hxA; refine hno x (accPt_iff_nhds.mpr fun U hU ↦ ?_)
    obtain ⟨y, hyU, hyA⟩ := mem_closure_iff_nhds.mp hx U hU
    exact ⟨y, ⟨hyU, hyA⟩, fun hyx ↦ hxA (hyx ▸ hyA)⟩
  have hoff_closed : IsClosed A.offDiag := isClosed_of_closure_subset fun ⟨x, y⟩ hxy ↦ by
    have hsub_prod : A.offDiag ⊆ A ×ˢ A := fun _ hp ↦ ⟨hp.1, hp.2.1⟩
    have hmem_prod : (x, y) ∈ A ×ˢ A :=
      (hA_closed.prod hA_closed).closure_eq ▸ closure_mono hsub_prod hxy
    rcases eq_or_ne x y with rfl | hne
    · exfalso; have hnotAcc := hno x; rw [accPt_iff_nhds] at hnotAcc; push Not at hnotAcc
      obtain ⟨V, hV, hVsub⟩ := hnotAcc; obtain ⟨U, hUV, hUo, hxU⟩ := mem_nhds_iff.mp hV
      obtain ⟨⟨z, w⟩, ⟨hzU, hwU⟩, hzA, hwA, hzw⟩ :=
        mem_closure_iff.mp hxy (U ×ˢ U) (hUo.prod hUo) ⟨hxU, hxU⟩
      exact hzw ((hVsub z ⟨hUV hzU, hzA⟩).trans (hVsub w ⟨hUV hwU, hwA⟩).symm)
    · exact ⟨hmem_prod.1, hmem_prod.2, hne⟩
  have hoff_orth : IsClosedOrthogonality A.offDiag :=
    isClosedOrthogonality_iff.mpr ⟨hoff_closed, isOrthogonalityRel_iff.mpr
      ⟨fun _ ⟨_, _, hne⟩ ↦ hne rfl, fun _ _ ⟨hx, hy, hne⟩ ↦ ⟨hy, hx, hne.symm⟩⟩⟩
  exact hAinf (hasFiniteCliques_iff.mp
    (FiniteCliqueSpace.forall_isClosedOrthogonality_hasFiniteCliques hoff_orth) A
      (isRelClique_iff_offDiag_subset.mpr Subset.rfl))

/-- Every topological space with finite cliques is limit point compact. -/
instance (priority := 100) instLimitPointCompactSpaceOfFiniteCliqueSpace [FiniteCliqueSpace X] :
    LimitPointCompactSpace X := FiniteCliqueSpace.limitPointCompactSpace

/-- Every $\omega$-limit point compact space has finite cliques (with no separation axiom
required). -/
theorem finiteCliqueSpace_of_omegaLimitPointCompactSpace [OmegaLimitPointCompactSpace X] :
    FiniteCliqueSpace X where
  forall_isClosedOrthogonality_hasFiniteCliques R hR := hasFiniteCliques_iff.mpr fun A hA ↦ by
    by_contra hinf; have hAinf : A.Infinite := hinf
    obtain ⟨x, hx⟩ := omegaLimitPointCompactSpace_iff.mp ‹OmegaLimitPointCompactSpace X› A hAinf
    have hxx_cl : (x, x) ∈ closure R := mem_closure_iff.mpr fun W hWo hxW ↦ by
      obtain ⟨U₁, U₂, hU₁o, hU₂o, hxU₁, hxU₂, hsub⟩ := isOpen_prod_iff.mp hWo x x hxW
      obtain ⟨y, ⟨⟨hy₁, _⟩, hyA⟩, z, ⟨⟨_, hz₂⟩, hzA⟩, hyz⟩ :=
        (isOmegaLimitPt_iff.mp hx (U₁ ∩ U₂) (hU₁o.inter hU₂o) ⟨hxU₁, hxU₂⟩).nontrivial
      exact ⟨(y, z), hsub ⟨hy₁, hz₂⟩, isRelClique_iff.mp hA hyA hzA hyz⟩
    exact hR.irrefl x (hR.isClosed.closure_eq ▸ hxx_cl)

/-- Every countably compact space has finite cliques (with no separation axiom required). -/
instance (priority := 100) instFiniteCliqueSpaceOfCountablyCompactSpace [CountablyCompactSpace X] :
    FiniteCliqueSpace X :=
  have : OmegaLimitPointCompactSpace X := omegaLimitPointCompactSpace_of_countablyCompactSpace
  finiteCliqueSpace_of_omegaLimitPointCompactSpace

/-- In a $T_1$ space, having finite cliques is equivalent to limit point compactness. -/
theorem finiteCliqueSpace_iff_limitPointCompactSpace [T1Space X] :
    FiniteCliqueSpace X ↔ LimitPointCompactSpace X :=
  ⟨fun _ ↦ inferInstance, fun h ↦
    have := limitPointCompactSpace_iff_countablyCompactSpace.mp h; inferInstance⟩
/-- In a $T_1$ space, having finite cliques is equivalent to countable compactness. -/
theorem finiteCliqueSpace_iff_countablyCompactSpace [T1Space X] :
    FiniteCliqueSpace X ↔ CountablyCompactSpace X :=
  finiteCliqueSpace_iff_limitPointCompactSpace.trans
    limitPointCompactSpace_iff_countablyCompactSpace
/-- For any $T_1$ space $X$, `FiniteCliqueSpace`, `LimitPointCompactSpace`, and
`CountablyCompactSpace` are equivalent. -/
theorem finiteCliqueSpace_tfae [T1Space X] :
    List.TFAE [FiniteCliqueSpace X, LimitPointCompactSpace X, CountablyCompactSpace X] := by
  tfae_have 1 ↔ 2 := finiteCliqueSpace_iff_limitPointCompactSpace
  tfae_have 2 ↔ 3 := limitPointCompactSpace_iff_countablyCompactSpace
  tfae_finish
/-- Every metrizable space with finite cliques is compact. -/
theorem compactSpace_of_metrizableSpace_finiteCliqueSpace [MetrizableSpace X]
    [FiniteCliqueSpace X] : CompactSpace X := by
  have : LimitPointCompactSpace X := inferInstance
  let : MetricSpace X := metrizableSpaceMetric X
  exact ((Metric.compactSpace_tfae X).out 4 1).mp ‹LimitPointCompactSpace X›
/-- Every metrizable space with finite cliques has bounded cliques. -/
theorem boundedCliqueSpace_of_metrizableSpace_finiteCliqueSpace
    [MetrizableSpace X] [FiniteCliqueSpace X] : BoundedCliqueSpace X :=
  have : CompactSpace X := compactSpace_of_metrizableSpace_finiteCliqueSpace; inferInstance
end SpaceClasses

/-! ### 5. Concrete intended-domain benchmark witnesses -/

/-- Non-empty `ClosedOrthogonality` on `unitInterval`, relating pairs at distance $\ge 1/2$. -/
def unitIntervalFarOrthogonality : ClosedOrthogonality unitInterval where
  rel := {p | (1 : ℝ) / 2 ≤ dist p.1 p.2}
  isClosed := isClosed_le continuous_const continuous_dist
  irrefl x h := by have h0 : (1 : ℝ) / 2 ≤ dist x x := h; rw [dist_self] at h0; norm_num at h0
  symm _ _ h := by have h0 : (1 : ℝ) / 2 ≤ dist _ _ := h; rwa [dist_comm] at h0
/-- `unitIntervalFarOrthogonality` on $[0, 1]$ is nonempty, witnessed by $(0, 1)$. -/
theorem nonempty_unitIntervalFarOrthogonality : unitIntervalFarOrthogonality.rel.Nonempty :=
  ⟨(0, 1), by
    change (1 : ℝ) / 2 ≤ dist (0 : unitInterval) 1; rw [Subtype.dist_eq, Real.dist_eq]; norm_num⟩
/-- The compact Hausdorff unit interval $[0, 1]$ has finite open chromatic number. -/
theorem finiteOpenChromaticSpace_unitInterval : FiniteOpenChromaticSpace unitInterval :=
  inferInstance
/-- The compact Hausdorff unit interval $[0, 1]$ has bounded cliques. -/
theorem boundedCliqueSpace_unitInterval : BoundedCliqueSpace unitInterval := inferInstance
/-- The discrete space $\mathbb{N}$ does not have finite cliques. -/
theorem not_finiteCliqueSpace_nat : ¬ FiniteCliqueSpace ℕ := fun h ↦
  not_omegaLimitPointCompactSpace_nat <|
    have : CountablyCompactSpace ℕ := finiteCliqueSpace_iff_countablyCompactSpace.mp h
    omegaLimitPointCompactSpace_of_countablyCompactSpace

end Papers.arxiv_2608_13320

end
