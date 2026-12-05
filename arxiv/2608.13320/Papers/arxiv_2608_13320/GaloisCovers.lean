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
public import PaperLib.Topology.Compactness.StarCompact
public import Papers.arxiv_2608_13320.Defs

/-!
# A Galois Connection, Cover Reduction, and Strong Star-Compactness

This module formalizes Section 2 of David V. Feldman and Alexander Wilce, *A Note on Compactness
and Clique Size* (`arXiv:2608.13320`), under standard Lean axioms.

For a family $\mathcal{U}$ of subsets of $X$, we define the cover orthogonality relation
$\perp_{\mathcal{U}} \subseteq X \times X$ (`coverPerp`), relating pairs $(x, y)$ in no common
member of $\mathcal{U}$. For an open cover $\mathcal{U}$ (`OpenCover X`), $\perp_{\mathcal{U}}$ is a
closed orthogonality whose cliques are the $\mathcal{U}$-separated subsets of $X$, while every
closed orthogonality $R$ determines the open cover $\mathrm{Cov}(R)$ (`orthogonalityCov R`). We
prove $(\perp, \mathrm{Cov})$ is an antitone Galois connection, characterize Galois-closed elements,
reduce clique suprema and `FiniteCliqueSpace` / `BoundedCliqueSpace` to open covers (including the
finite-subcover bound re-proving Lemma 1), and deduce strong star-compactness from finite cliques
along with the cocountable counterexample to the converse.

## Main declarations

- `Papers.arxiv_2608_13320.coverPerp`,
  `Papers.arxiv_2608_13320.isClosedOrthogonality_coverPerp`,
  `Papers.arxiv_2608_13320.isRelClique_coverPerp_iff_isCoverSeparated`,
  `Papers.arxiv_2608_13320.OpenCover.toClosedOrthogonality`,
  `Papers.arxiv_2608_13320.ClosedOrthogonality.toOpenCover`: cover orthogonality
  $\perp_{\mathcal{U}}$, clique correspondence, and bundled open-cover maps.
- `Papers.arxiv_2608_13320.subset_coverPerp_iff_subset_orthogonalityCov`,
  `Papers.arxiv_2608_13320.ClosedOrthogonality.le_toClosedOrthogonality_iff`,
  `Papers.arxiv_2608_13320.galoisConnection_toOpenCover_toClosedOrthogonality`,
  `Papers.arxiv_2608_13320.galoisConnection_toClosedOrthogonality_toOpenCover`,
  `Papers.arxiv_2608_13320.ClosedOrthogonality.eq_toOpenCover_toClosedOrthogonality_iff_exists`,
  `Papers.arxiv_2608_13320.OpenCover.eq_toClosedOrthogonality_toOpenCover_iff_exists`: antitone
  Galois connection and Galois-closed characterizations.
- `Papers.arxiv_2608_13320.iSup_cliqueSupremum_closedOrthogonality_eq_openCover`,
  `Papers.arxiv_2608_13320.sSup_image_cliqueSupremum_isClosedOrthogonality_eq_coverPerp`,
  `Papers.arxiv_2608_13320.encard_le_card_of_isCoverSeparated_finset_subcover`,
  `Papers.arxiv_2608_13320.exists_encard_le_of_compactSpace_openCover`,
  `Papers.arxiv_2608_13320.finiteCliqueSpace_iff_forall_isCoverSeparated_finite`,
  `Papers.arxiv_2608_13320.boundedCliqueSpace_iff_forall_isCoverSeparated_encard_le`: cover
  reduction and finite subcover cardinality bound.
- `Papers.arxiv_2608_13320.FiniteCliqueSpace.stronglyStarCompactSpace`,
  `Papers.arxiv_2608_13320.instStronglyStarCompactSpaceOfFiniteCliqueSpace`,
  `Papers.arxiv_2608_13320.not_finiteCliqueSpace_cocountableTopology`,
  `Papers.arxiv_2608_13320.exists_t1Space_stronglyStarCompactSpace_not_finiteCliqueSpace`: strong
  star-compactness from finite cliques and cocountable failure of the converse.

## Source correspondence

- Section 2, cover orthogonality $\perp_{\mathcal{U}}$ and bundled open-cover maps: `coverPerp`,
  `isClosedOrthogonality_coverPerp`, `isRelClique_coverPerp_iff_isCoverSeparated`,
  `OpenCover.toClosedOrthogonality`, `ClosedOrthogonality.toOpenCover`.
- Proposition 1 and Galois-closed characterizations:
  `subset_coverPerp_iff_subset_orthogonalityCov`,
  `ClosedOrthogonality.le_toClosedOrthogonality_iff`,
  `galoisConnection_toOpenCover_toClosedOrthogonality`,
  `galoisConnection_toClosedOrthogonality_toOpenCover`,
  `ClosedOrthogonality.eq_toOpenCover_toClosedOrthogonality_iff_exists`,
  `OpenCover.eq_toClosedOrthogonality_toOpenCover_iff_exists`.
- Corollary 2 and finite subcover re-proof of Lemma 1:
  `iSup_cliqueSupremum_closedOrthogonality_eq_openCover`,
  `sSup_image_cliqueSupremum_isClosedOrthogonality_eq_coverPerp`,
  `subsingleton_inter_of_isCoverSeparated`, `encard_le_card_of_isCoverSeparated_finset_subcover`,
  `exists_encard_le_of_compactSpace_openCover`,
  `finiteCliqueSpace_iff_forall_openCover_isCoverSeparated_finite`,
  `finiteCliqueSpace_iff_forall_isCoverSeparated_finite`,
  `boundedCliqueSpace_iff_forall_openCover_isCoverSeparated_encard_le`,
  `boundedCliqueSpace_iff_forall_isCoverSeparated_encard_le`.
- Corollary 3 and failure of its converse:
  `FiniteCliqueSpace.stronglyStarCompactSpace`,
  `instStronglyStarCompactSpaceOfFiniteCliqueSpace`,
  `not_finiteCliqueSpace_cocountableTopology`, `not_finiteCliqueSpace_cocountable_real`,
  `exists_t1Space_stronglyStarCompactSpace_not_finiteCliqueSpace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_13320

open Function Set Topology TopologicalSpace

/-! ### 1. Cover orthogonality $\perp_{\mathcal{U}}$ and bundled open-cover maps -/

section CoverPerpSet
variable {X : Type*}

/-- The *cover orthogonality relation* $\perp_{\mathcal{U}}$ associated to a family $\mathcal{U}$
of subsets of $X$, relating pairs $(x, y)$ that lie in no common member of $\mathcal{U}$. -/
def coverPerp (𝒰 : Set (Set X)) : Set (X × X) := {p | ¬ ∃ U ∈ 𝒰, p.1 ∈ U ∧ p.2 ∈ U}
lemma coverPerp_def (𝒰 : Set (Set X)) :
    coverPerp 𝒰 = {p | ¬ ∃ U ∈ 𝒰, p.1 ∈ U ∧ p.2 ∈ U} := by rfl
@[simp, grind =] theorem mem_coverPerp_iff {𝒰 : Set (Set X)} {p : X × X} :
    p ∈ coverPerp 𝒰 ↔ ¬ ∃ U ∈ 𝒰, p.1 ∈ U ∧ p.2 ∈ U := by rfl
/-- Connection between $\perp_{\mathcal{U}}$ and singleton cover stars: $(x, y) \in
\perp_{\mathcal{U}}$ if and only if $y \notin \mathrm{St}(\{x\}, \mathcal{U})$. -/
theorem mk_mem_coverPerp_iff_notMem_coverStar_singleton {𝒰 : Set (Set X)} {x y : X} :
    (x, y) ∈ coverPerp 𝒰 ↔ y ∉ coverStar {x} 𝒰 := by
  rw [mem_coverPerp_iff, mem_coverStar_singleton_iff]
/-- Complement-of-squares formula
$\perp_{\mathcal{U}} = (\bigcup_{U \in \mathcal{U}} U \times U)^c$. -/
theorem coverPerp_eq_compl_biUnion (𝒰 : Set (Set X)) :
    coverPerp 𝒰 = (⋃ U ∈ 𝒰, U ×ˢ U)ᶜ := by ext ⟨x, y⟩; simp [mem_coverPerp_iff]
/-- Antitonicity of `coverPerp` with respect to family inclusion. -/
theorem coverPerp_anti {𝒰 𝒱 : Set (Set X)} (h : 𝒰 ⊆ 𝒱) : coverPerp 𝒱 ⊆ coverPerp 𝒰 := by
  intro _ hp ⟨U, hU, hpU⟩; exact hp ⟨U, h hU, hpU⟩
/-- For any family $\mathcal{U}$ covering $X$, $\perp_{\mathcal{U}}$ is an orthogonality
relation. -/
theorem isOrthogonalityRel_coverPerp {𝒰 : Set (Set X)} (hcov : ⋃₀ 𝒰 = Set.univ) :
    IsOrthogonalityRel (coverPerp 𝒰) := by
  rw [isOrthogonalityRel_iff]; refine ⟨fun x hx ↦ ?_, fun _ _ hxy ↦ ?_⟩
  · rcases mem_sUnion.mp (hcov.symm ▸ mem_univ x) with ⟨U, hU, hxU⟩
    exact mem_coverPerp_iff.mp hx ⟨U, hU, hxU, hxU⟩
  · rw [mem_coverPerp_iff] at hxy ⊢; exact fun ⟨U, hU, hyU, hxU⟩ ↦ hxy ⟨U, hU, hxU, hyU⟩
/-- Cliques of $\perp_{\mathcal{U}}$ are precisely the $\mathcal{U}$-separated subsets of $X$. -/
theorem isRelClique_coverPerp_iff_isCoverSeparated {𝒰 : Set (Set X)} {A : Set X} :
    IsRelClique (coverPerp 𝒰) A ↔ IsCoverSeparated 𝒰 A := by
  rw [isRelClique_iff, isCoverSeparated_iff]
  refine ⟨fun h x hx y hy hne U hU hxyU ↦ mem_coverPerp_iff.mp (h hx hy hne) ⟨U, hU, hxyU⟩,
    fun h x hx y hy hne ↦ mem_coverPerp_iff.mpr fun ⟨U, hU, hxyU⟩ ↦ h hx hy hne U hU hxyU⟩
/-- $\perp_{\mathcal{U}}$ has finite cliques if and only if every $\mathcal{U}$-separated subset of
$X$ is finite. -/
theorem hasFiniteCliques_coverPerp_iff {𝒰 : Set (Set X)} :
    HasFiniteCliques (coverPerp 𝒰) ↔ ∀ A : Set X, IsCoverSeparated 𝒰 A → A.Finite := by
  rw [hasFiniteCliques_iff]
  exact forall_congr' fun _ ↦ imp_congr_left isRelClique_coverPerp_iff_isCoverSeparated
/-- $\perp_{\mathcal{U}}$ has bounded cliques if and only if there is a uniform natural bound on the
cardinality of all $\mathcal{U}$-separated subsets of $X$. -/
theorem hasBoundedCliques_coverPerp_iff {𝒰 : Set (Set X)} :
    HasBoundedCliques (coverPerp 𝒰) ↔
      ∃ n : ℕ, ∀ A : Set X, IsCoverSeparated 𝒰 A → A.encard ≤ n := by
  rw [hasBoundedCliques_iff]
  exact exists_congr fun _ ↦
    forall_congr' fun _ ↦ imp_congr_left isRelClique_coverPerp_iff_isCoverSeparated
/-- Pointwise adjunction for arbitrary families: $R \subseteq \perp_{\mathcal{U}}$ if and only if
no member of $\mathcal{U}$ contains an $R$-related pair. -/
theorem subset_coverPerp_iff_forall_disjoint {R : Set (X × X)} {𝒰 : Set (Set X)} :
    R ⊆ coverPerp 𝒰 ↔ ∀ U ∈ 𝒰, Disjoint (U ×ˢ U) R := by
  refine ⟨fun hR U hU ↦ disjoint_left.mpr fun ⟨x, y⟩ ⟨hxU, hyU⟩ hxyR ↦
      mem_coverPerp_iff.mp (hR hxyR) ⟨U, hU, hxU, hyU⟩,
    fun hdisj ⟨x, y⟩ hxyR ↦ mem_coverPerp_iff.mpr fun ⟨U, hU, hxU, hyU⟩ ↦
      disjoint_left.mp (hdisj U hU) ⟨hxU, hyU⟩ hxyR⟩
end CoverPerpSet

section CoverPerpTopological
variable {X : Type*} [TopologicalSpace X]

/-- If every member of $\mathcal{U}$ is open in $X$, then $\perp_{\mathcal{U}}$ is closed in
$X \times X$. -/
theorem isClosed_coverPerp {𝒰 : Set (Set X)} (hopen : ∀ U ∈ 𝒰, IsOpen U) :
    IsClosed (coverPerp 𝒰) := by
  rw [coverPerp_eq_compl_biUnion, isClosed_compl_iff]
  exact isOpen_biUnion fun U hU ↦ (hopen U hU).prod (hopen U hU)
/-- For any open cover $\mathcal{U}$ of $X$, $\perp_{\mathcal{U}}$ is a closed orthogonality
relation on $X$. -/
theorem isClosedOrthogonality_coverPerp {𝒰 : Set (Set X)} (hopen : ∀ U ∈ 𝒰, IsOpen U)
    (hcov : ⋃₀ 𝒰 = Set.univ) : IsClosedOrthogonality (coverPerp 𝒰) :=
  isClosedOrthogonality_iff.mpr ⟨isClosed_coverPerp hopen, isOrthogonalityRel_coverPerp hcov⟩
/-- Associated closed orthogonality relation $\perp_{\mathcal{U}}$ of a bundled open cover
$\mathcal{U}$ of $X$. -/
def OpenCover.toClosedOrthogonality (𝒰 : OpenCover X) : ClosedOrthogonality X where
  rel := coverPerp 𝒰.sets
  isClosed := isClosed_coverPerp 𝒰.isOpen_mem
  irrefl := (isOrthogonalityRel_coverPerp 𝒰.sUnion_eq_univ).irrefl
  symm := fun _ _ ↦ (isOrthogonalityRel_coverPerp 𝒰.sUnion_eq_univ).symm
@[simp, grind =] theorem OpenCover.toClosedOrthogonality_rel (𝒰 : OpenCover X) :
    𝒰.toClosedOrthogonality.rel = coverPerp 𝒰.sets := by rfl
/-- Associated open cover $\mathrm{Cov}(R)$ of $R$-free open sets for a bundled closed
orthogonality $R$ on $X$. -/
def ClosedOrthogonality.toOpenCover (R : ClosedOrthogonality X) : OpenCover X where
  sets := orthogonalityCov R.rel
  isOpen_mem := fun _ hU ↦ (mem_orthogonalityCov_iff.mp hU).1
  sUnion_eq_univ := R.isClosedOrthogonality.sUnion_orthogonalityCov_eq_univ
@[simp, grind =] theorem ClosedOrthogonality.toOpenCover_sets (R : ClosedOrthogonality X) :
    R.toOpenCover.sets = orthogonalityCov R.rel := by rfl
end CoverPerpTopological

/-! ### 2. Antitone Galois connection and Galois-closed characterizations -/

section GaloisConnection
variable {X : Type*} [TopologicalSpace X]

/-- Unbundled antitone Galois adjunction between cover orthogonality $\perp_{\mathcal{U}}$ and
$\mathrm{Cov}(R)$: for any family $\mathcal{U}$ of open subsets of $X$ and any binary relation
$R \subseteq X \times X$, $R \subseteq \perp_{\mathcal{U}} \iff \mathcal{U} \subseteq
\mathrm{Cov}(R)$. -/
theorem subset_coverPerp_iff_subset_orthogonalityCov {R : Set (X × X)} {𝒰 : Set (Set X)}
    (hopen : ∀ U ∈ 𝒰, IsOpen U) :
    R ⊆ coverPerp 𝒰 ↔ 𝒰 ⊆ orthogonalityCov R := by
  rw [subset_coverPerp_iff_forall_disjoint]
  exact ⟨fun h U hU ↦ mem_orthogonalityCov_iff.mpr ⟨hopen U hU, h U hU⟩,
    fun h U hU ↦ (mem_orthogonalityCov_iff.mp (h hU)).2⟩

/-- Bundled antitone adjunction between `OpenCover.toClosedOrthogonality` and
`ClosedOrthogonality.toOpenCover`: $R \le \perp_{\mathcal{U}} \iff \mathcal{U} \le
\mathrm{Cov}(R)$. -/
theorem ClosedOrthogonality.le_toClosedOrthogonality_iff {R : ClosedOrthogonality X}
    {𝒰 : OpenCover X} :
    R ≤ 𝒰.toClosedOrthogonality ↔ 𝒰 ≤ R.toOpenCover := by
  rw [ClosedOrthogonality.le_iff, OpenCover.toClosedOrthogonality_rel, OpenCover.le_iff,
    ClosedOrthogonality.toOpenCover_sets]
  exact subset_coverPerp_iff_subset_orthogonalityCov 𝒰.isOpen_mem

/-- Antitonicity of `OpenCover.toClosedOrthogonality`. -/
theorem OpenCover.toClosedOrthogonality_anti :
    Antitone (OpenCover.toClosedOrthogonality (X := X)) :=
  fun _ _ h ↦ ClosedOrthogonality.le_iff.mpr (coverPerp_anti (OpenCover.le_iff.mp h))

/-- Antitonicity of `ClosedOrthogonality.toOpenCover`. -/
theorem ClosedOrthogonality.toOpenCover_anti :
    Antitone (ClosedOrthogonality.toOpenCover (X := X)) :=
  fun _ _ h ↦ OpenCover.le_iff.mpr (orthogonalityCov_anti (ClosedOrthogonality.le_iff.mp h))

/-- Antitone Galois connection from `ClosedOrthogonality X` to `(OpenCover X)ᵒᵈ` given by
$\mathrm{Cov}$ and $\perp$. -/
theorem galoisConnection_toOpenCover_toClosedOrthogonality :
    GaloisConnection
      (fun R : ClosedOrthogonality X ↦ OrderDual.toDual R.toOpenCover)
      (fun 𝒰 : (OpenCover X)ᵒᵈ ↦ (OrderDual.ofDual 𝒰).toClosedOrthogonality) :=
  fun _ _ ↦ ClosedOrthogonality.le_toClosedOrthogonality_iff.symm

/-- Antitone Galois connection from `OpenCover X` to `(ClosedOrthogonality X)ᵒᵈ` given by $\perp$
and $\mathrm{Cov}$. -/
theorem galoisConnection_toClosedOrthogonality_toOpenCover :
    GaloisConnection
      (fun 𝒰 : OpenCover X ↦ OrderDual.toDual 𝒰.toClosedOrthogonality)
      (fun R : (ClosedOrthogonality X)ᵒᵈ ↦ (OrderDual.ofDual R).toOpenCover) :=
  fun _ _ ↦ ClosedOrthogonality.le_toClosedOrthogonality_iff

/-- Unbundled inflation on relations: every relation $R \subseteq X \times X$ satisfies
$R \subseteq \perp_{\mathrm{Cov}(R)}$. -/
theorem subset_coverPerp_orthogonalityCov (R : Set (X × X)) :
    R ⊆ coverPerp (orthogonalityCov R) :=
  (subset_coverPerp_iff_subset_orthogonalityCov fun _ hU ↦ (mem_orthogonalityCov_iff.mp hU).1).mpr
    Subset.rfl

/-- Bundled inflation on closed orthogonalities: $R \le \perp_{\mathrm{Cov}(R)}$. -/
theorem ClosedOrthogonality.le_toOpenCover_toClosedOrthogonality (R : ClosedOrthogonality X) :
    R ≤ R.toOpenCover.toClosedOrthogonality :=
  ClosedOrthogonality.le_toClosedOrthogonality_iff.mpr le_rfl

/-- Unbundled inflation on families of open sets: every family $\mathcal{U}$ of open subsets of $X$
satisfies $\mathcal{U} \subseteq \mathrm{Cov}(\perp_{\mathcal{U}})$. -/
theorem subset_orthogonalityCov_coverPerp {𝒰 : Set (Set X)} (hopen : ∀ U ∈ 𝒰, IsOpen U) :
    𝒰 ⊆ orthogonalityCov (coverPerp 𝒰) :=
  (subset_coverPerp_iff_subset_orthogonalityCov hopen).mp Subset.rfl

/-- Bundled inflation on open covers: $\mathcal{U} \le \mathrm{Cov}(\perp_{\mathcal{U}})$. -/
theorem OpenCover.le_toClosedOrthogonality_toOpenCover (𝒰 : OpenCover X) :
    𝒰 ≤ 𝒰.toClosedOrthogonality.toOpenCover :=
  ClosedOrthogonality.le_toClosedOrthogonality_iff.mp le_rfl

/-- Galois reduction identity $\perp_{\mathrm{Cov}(\perp_{\mathcal{U}})} = \perp_{\mathcal{U}}$ on
bundled open covers. -/
@[simp]
theorem OpenCover.toClosedOrthogonality_toOpenCover_toClosedOrthogonality (𝒰 : OpenCover X) :
    𝒰.toClosedOrthogonality.toOpenCover.toClosedOrthogonality = 𝒰.toClosedOrthogonality :=
  le_antisymm (OpenCover.toClosedOrthogonality_anti 𝒰.le_toClosedOrthogonality_toOpenCover)
    𝒰.toClosedOrthogonality.le_toOpenCover_toClosedOrthogonality

/-- Galois reduction identity $\mathrm{Cov}(\perp_{\mathrm{Cov}(R)}) = \mathrm{Cov}(R)$ on bundled
closed orthogonalities. -/
@[simp]
theorem ClosedOrthogonality.toOpenCover_toClosedOrthogonality_toOpenCover
    (R : ClosedOrthogonality X) :
    R.toOpenCover.toClosedOrthogonality.toOpenCover = R.toOpenCover :=
  le_antisymm (ClosedOrthogonality.toOpenCover_anti R.le_toOpenCover_toClosedOrthogonality)
    R.toOpenCover.le_toClosedOrthogonality_toOpenCover

/-- Characterization of Galois-closed orthogonalities: a bundled closed orthogonality $R$ satisfies
$R = \perp_{\mathrm{Cov}(R)}$ if and only if $R = \perp_{\mathcal{U}}$ for some open cover
$\mathcal{U}$ of $X$. -/
theorem ClosedOrthogonality.eq_toOpenCover_toClosedOrthogonality_iff_exists
    {R : ClosedOrthogonality X} :
    R = R.toOpenCover.toClosedOrthogonality ↔
      ∃ 𝒰 : OpenCover X, R = 𝒰.toClosedOrthogonality := by
  refine ⟨fun h ↦ ⟨R.toOpenCover, h⟩, ?_⟩
  rintro ⟨𝒰, rfl⟩
  exact 𝒰.toClosedOrthogonality_toOpenCover_toClosedOrthogonality.symm

/-- Characterization of Galois-closed open covers: a bundled open cover $\mathcal{U}$ satisfies
$\mathcal{U} = \mathrm{Cov}(\perp_{\mathcal{U}})$ if and only if $\mathcal{U} = \mathrm{Cov}(R)$
for some closed orthogonality $R$ on $X$. -/
theorem OpenCover.eq_toClosedOrthogonality_toOpenCover_iff_exists {𝒰 : OpenCover X} :
    𝒰 = 𝒰.toClosedOrthogonality.toOpenCover ↔
      ∃ R : ClosedOrthogonality X, 𝒰 = R.toOpenCover := by
  refine ⟨fun h ↦ ⟨𝒰.toClosedOrthogonality, h⟩, ?_⟩
  rintro ⟨R, rfl⟩
  exact R.toOpenCover_toClosedOrthogonality_toOpenCover.symm

end GaloisConnection

/-! ### 3. Reduction of clique suprema and clique bounds to open covers -/

section CoverReduction

/-- The supremum of `cliqueSupremum` over all bundled closed orthogonalities on $X$ coincides with
the supremum over all cover orthogonalities $\perp_{\mathcal{U}}$ of bundled open covers
$\mathcal{U}$ of $X$. -/
theorem iSup_cliqueSupremum_closedOrthogonality_eq_openCover (X : Type*) [TopologicalSpace X] :
    (⨆ R : ClosedOrthogonality X, cliqueSupremum R.rel) =
      ⨆ 𝒰 : OpenCover X, cliqueSupremum (coverPerp 𝒰.sets) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun R ↦ ?_
    calc cliqueSupremum R.rel
        ≤ cliqueSupremum (coverPerp (orthogonalityCov R.rel)) :=
          cliqueSupremum_mono (subset_coverPerp_orthogonalityCov R.rel)
      _ = cliqueSupremum (coverPerp R.toOpenCover.sets) := by
          rw [ClosedOrthogonality.toOpenCover_sets]
      _ ≤ ⨆ 𝒰 : OpenCover X, cliqueSupremum (coverPerp 𝒰.sets) :=
          le_iSup (fun 𝒰 : OpenCover X ↦ cliqueSupremum (coverPerp 𝒰.sets)) R.toOpenCover
  · refine iSup_le fun 𝒰 ↦ ?_
    simpa only [← OpenCover.toClosedOrthogonality_rel] using
      le_iSup (fun R : ClosedOrthogonality X ↦ cliqueSupremum R.rel) 𝒰.toClosedOrthogonality

/-- `sSup` image formulation: the supremum of clique sizes over all closed orthogonalities on $X$
equals the supremum over all relations of the form $\perp_{\mathcal{U}}$ for open covers
$\mathcal{U}$ of $X$. -/
theorem sSup_image_cliqueSupremum_isClosedOrthogonality_eq_coverPerp
    (X : Type*) [TopologicalSpace X] :
    sSup (cliqueSupremum '' {R : Set (X × X) | IsClosedOrthogonality R}) =
      sSup (cliqueSupremum '' range fun 𝒰 : OpenCover X ↦ coverPerp 𝒰.sets) := by
  have hlhs : sSup (cliqueSupremum '' {R : Set (X × X) | IsClosedOrthogonality R}) =
      ⨆ R : ClosedOrthogonality X, cliqueSupremum R.rel := by
    refine le_antisymm (sSup_le ?_) (iSup_le fun R ↦ le_sSup ⟨R.rel, R.isClosedOrthogonality, rfl⟩)
    rintro _ ⟨R, hR, rfl⟩
    have hle :=
      le_iSup (fun R' : ClosedOrthogonality X ↦ cliqueSupremum R'.rel) hR.toClosedOrthogonality
    rwa [hR.toClosedOrthogonality_rel] at hle
  have hrhs : sSup (cliqueSupremum '' range fun 𝒰 : OpenCover X ↦ coverPerp 𝒰.sets) =
      ⨆ 𝒰 : OpenCover X, cliqueSupremum (coverPerp 𝒰.sets) := by
    rw [← image_univ, image_image, sSup_image, iSup_univ]
  rw [hlhs, hrhs, iSup_cliqueSupremum_closedOrthogonality_eq_openCover]

/-- Any $\mathcal{U}$-separated subset $A \subseteq X$ meets each member $U \in \mathcal{U}$ in at
most one point. -/
theorem subsingleton_inter_of_isCoverSeparated {X : Type*} {𝒰 : Set (Set X)} {A U : Set X}
    (hA : IsCoverSeparated 𝒰 A) (hU : U ∈ 𝒰) : (A ∩ U).Subsingleton := by
  rintro x ⟨hxA, hxU⟩ y ⟨hyA, hyU⟩
  by_contra hne
  exact isCoverSeparated_iff.mp hA hxA hyA hne U hU ⟨hxU, hyU⟩

/-- If a finite subfamily $\mathcal{F} \subseteq \mathcal{U}$ covers $X$, then every
$\mathcal{U}$-separated subset $A \subseteq X$ has extended cardinality at most $|\mathcal{F}|$. -/
theorem encard_le_card_of_isCoverSeparated_finset_subcover {X : Type*} {𝒰 : Set (Set X)}
    {A : Set X} (hA : IsCoverSeparated 𝒰 A) {ℱ : Finset (Set X)}
    (hℱsub : (ℱ : Set (Set X)) ⊆ 𝒰) (hℱcov : ⋃₀ (ℱ : Set (Set X)) = Set.univ) :
    A.encard ≤ ℱ.card := by
  have hex : ∀ a : A, ∃ U : ℱ, a.1 ∈ U.1 := fun a ↦
    let ⟨U, hU, haU⟩ := mem_sUnion.mp (hℱcov.symm ▸ mem_univ a.1)
    ⟨⟨U, hU⟩, haU⟩
  choose f hf using hex
  have hfinj : Injective f := fun a b hab ↦ Subtype.ext <|
    (subsingleton_inter_of_isCoverSeparated hA (hℱsub (f a).2)) ⟨a.2, hf a⟩ ⟨b.2, hab ▸ hf b⟩
  calc A.encard = ENat.card A := (ENat.card_coe_set_eq A).symm
    _ ≤ ENat.card ℱ := ENat.card_le_card_of_injective hfinj
    _ = (ℱ : Set (Set X)).encard := ENat.card_coe_set_eq (ℱ : Set (Set X))
    _ = ℱ.card := Set.encard_coe_eq_coe_finsetCard ℱ

/-- Indexed-union variant: if a `Finset` subfamily $\mathcal{F} \subseteq \mathcal{U}$ satisfies
$\bigcup_{U \in \mathcal{F}} U = X$, then every $\mathcal{U}$-separated subset $A \subseteq X$
satisfies $|A| \le |\mathcal{F}|$. -/
theorem encard_le_card_of_isCoverSeparated_biUnion_eq_univ {X : Type*} {𝒰 : Set (Set X)}
    {A : Set X} (hA : IsCoverSeparated 𝒰 A) {ℱ : Finset (Set X)}
    (hℱsub : (ℱ : Set (Set X)) ⊆ 𝒰) (hℱcov : (⋃ U ∈ ℱ, U) = Set.univ) :
    A.encard ≤ ℱ.card :=
  encard_le_card_of_isCoverSeparated_finset_subcover hA hℱsub
    (by simpa only [sUnion_eq_biUnion, Finset.mem_coe] using hℱcov)

/-- On a compact space $X$, every bundled open cover $\mathcal{U}$ admits a finite subcover, giving
a uniform bound on the extended cardinality of all $\mathcal{U}$-separated subsets. -/
theorem exists_encard_le_of_compactSpace_openCover {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (𝒰 : OpenCover X) :
    ∃ n : ℕ, ∀ A : Set X, IsCoverSeparated 𝒰.sets A → A.encard ≤ n := by
  classical
  have hcov : (univ : Set X) ⊆ ⋃ U ∈ 𝒰.sets, id U := by
    simpa only [id_eq, ← sUnion_eq_biUnion, 𝒰.sUnion_eq_univ] using Subset.rfl
  obtain ⟨𝒞, h𝒞sub, h𝒞fin, h𝒞cov⟩ := isCompact_univ.elim_finite_subcover_image
    (b := 𝒰.sets) (c := id) 𝒰.isOpen_mem hcov
  refine ⟨h𝒞fin.toFinset.card, fun A hA ↦
    encard_le_card_of_isCoverSeparated_finset_subcover hA ?_ ?_⟩
  · simpa only [h𝒞fin.coe_toFinset] using h𝒞sub
  · refine univ_subset_iff.mp ?_
    simpa only [h𝒞fin.coe_toFinset, id_eq, sUnion_eq_biUnion] using h𝒞cov

end CoverReduction

section SpaceCoverCharacterizations
variable {X : Type*} [TopologicalSpace X]

/-- Bundled open-cover characterization of `FiniteCliqueSpace`: $X$ has finite cliques if and only
if for every bundled open cover $\mathcal{U}$ of $X$, every $\mathcal{U}$-separated subset of $X$
is finite. -/
theorem finiteCliqueSpace_iff_forall_openCover_isCoverSeparated_finite :
    FiniteCliqueSpace X ↔
      ∀ 𝒰 : OpenCover X, ∀ A : Set X, IsCoverSeparated 𝒰.sets A → A.Finite := by
  rw [finiteCliqueSpace_iff]
  constructor
  · intro h 𝒰
    exact hasFiniteCliques_coverPerp_iff.mp (h 𝒰.toClosedOrthogonality.isClosedOrthogonality)
  · intro h R hR
    rw [hasFiniteCliques_iff]
    intro A hA
    have hA' : IsRelClique (coverPerp hR.toClosedOrthogonality.toOpenCover.sets) A := by
      rw [ClosedOrthogonality.toOpenCover_sets, IsClosedOrthogonality.toClosedOrthogonality_rel]
      exact hA.mono (subset_coverPerp_orthogonalityCov R)
    exact h hR.toClosedOrthogonality.toOpenCover A
      (isRelClique_coverPerp_iff_isCoverSeparated.mp hA')

/-- Unbundled open-cover characterization of `FiniteCliqueSpace`: $X$ has finite cliques if and
only if for every open cover $\mathcal{U}$ of $X$, every $\mathcal{U}$-separated subset of $X$ is
finite. -/
theorem finiteCliqueSpace_iff_forall_isCoverSeparated_finite :
    FiniteCliqueSpace X ↔
      ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
        ∀ A : Set X, IsCoverSeparated 𝒰 A → A.Finite := by
  rw [finiteCliqueSpace_iff_forall_openCover_isCoverSeparated_finite]
  exact ⟨fun h 𝒰 hopen hcov ↦ h ⟨𝒰, hopen, hcov⟩,
    fun h 𝒰 ↦ h 𝒰.sets 𝒰.isOpen_mem 𝒰.sUnion_eq_univ⟩

/-- Bundled open-cover characterization of `BoundedCliqueSpace`: $X$ has bounded cliques if and
only if for every bundled open cover $\mathcal{U}$ of $X$ there is a natural number $n$ bounding the
extended cardinality of all $\mathcal{U}$-separated subsets of $X$. -/
theorem boundedCliqueSpace_iff_forall_openCover_isCoverSeparated_encard_le :
    BoundedCliqueSpace X ↔
      ∀ 𝒰 : OpenCover X, ∃ n : ℕ, ∀ A : Set X, IsCoverSeparated 𝒰.sets A → A.encard ≤ n := by
  rw [boundedCliqueSpace_iff]
  constructor
  · intro h 𝒰
    exact hasBoundedCliques_coverPerp_iff.mp (h 𝒰.toClosedOrthogonality.isClosedOrthogonality)
  · intro h R hR
    obtain ⟨n, hn⟩ := h hR.toClosedOrthogonality.toOpenCover
    rw [hasBoundedCliques_iff]
    refine ⟨n, fun A hA ↦ hn A ?_⟩
    have hA' : IsRelClique (coverPerp hR.toClosedOrthogonality.toOpenCover.sets) A := by
      rw [ClosedOrthogonality.toOpenCover_sets, IsClosedOrthogonality.toClosedOrthogonality_rel]
      exact hA.mono (subset_coverPerp_orthogonalityCov R)
    exact isRelClique_coverPerp_iff_isCoverSeparated.mp hA'

/-- Unbundled open-cover characterization of `BoundedCliqueSpace`: $X$ has bounded cliques if and
only if for every open cover $\mathcal{U}$ of $X$ there is a natural number $n$ bounding the
extended cardinality of all $\mathcal{U}$-separated subsets of $X$. -/
theorem boundedCliqueSpace_iff_forall_isCoverSeparated_encard_le :
    BoundedCliqueSpace X ↔
      ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
        ∃ n : ℕ, ∀ A : Set X, IsCoverSeparated 𝒰 A → A.encard ≤ n := by
  rw [boundedCliqueSpace_iff_forall_openCover_isCoverSeparated_encard_le]
  exact ⟨fun h 𝒰 hopen hcov ↦ h ⟨𝒰, hopen, hcov⟩,
    fun h 𝒰 ↦ h 𝒰.sets 𝒰.isOpen_mem 𝒰.sUnion_eq_univ⟩

/-! ### 4. Strong star-compactness and failure of the converse -/

/-- Every topological space with finite cliques is strongly star-compact (with no separation axiom
required). -/
theorem FiniteCliqueSpace.stronglyStarCompactSpace [FiniteCliqueSpace X] :
    StronglyStarCompactSpace X :=
  stronglyStarCompactSpace_of_forall_isCoverSeparated_finite
    (finiteCliqueSpace_iff_forall_isCoverSeparated_finite.mp ‹FiniteCliqueSpace X›)

/-- Instance upgrading `FiniteCliqueSpace X` to `StronglyStarCompactSpace X`. -/
instance (priority := 100) instStronglyStarCompactSpaceOfFiniteCliqueSpace [FiniteCliqueSpace X] :
    StronglyStarCompactSpace X :=
  FiniteCliqueSpace.stronglyStarCompactSpace

end SpaceCoverCharacterizations

section CocountableCounterexample

/-- For every infinite type $\alpha$, `WithTopology α (cocountableTopology α)` does not have finite
cliques. -/
theorem not_finiteCliqueSpace_cocountableTopology (α : Type*) [Infinite α] :
    ¬ FiniteCliqueSpace (WithTopology α (cocountableTopology α)) := by
  intro h
  exact not_limitPointCompactSpace_cocountableTopology α
    (@FiniteCliqueSpace.limitPointCompactSpace _ _ h)

/-- For every uncountable type $\alpha$, `WithTopology α (cocountableTopology α)` is a $T_1$
strongly star-compact space that fails `FiniteCliqueSpace`. -/
theorem stronglyStarCompactSpace_and_not_finiteCliqueSpace_cocountableTopology
    (α : Type*) [Uncountable α] :
    T1Space (WithTopology α (cocountableTopology α)) ∧
      StronglyStarCompactSpace (WithTopology α (cocountableTopology α)) ∧
      ¬ FiniteCliqueSpace (WithTopology α (cocountableTopology α)) :=
  ⟨t1Space_cocountableTopology α, stronglyStarCompactSpace_cocountableTopology α,
    not_finiteCliqueSpace_cocountableTopology α⟩

/-- `WithTopology ℝ (cocountableTopology ℝ)` does not have finite cliques. -/
theorem not_finiteCliqueSpace_cocountable_real :
    ¬ FiniteCliqueSpace (WithTopology ℝ (cocountableTopology ℝ)) :=
  not_finiteCliqueSpace_cocountableTopology ℝ

/-- Strong star-compactness does not imply finite cliques, even for nontrivial $T_1$ spaces, as
witnessed by $\mathbb{R}$ equipped with the cocountable topology. -/
theorem exists_t1Space_stronglyStarCompactSpace_not_finiteCliqueSpace :
    ∃ (X : Type) (tX : TopologicalSpace X),
      Nontrivial X ∧ @T1Space X tX ∧ @StronglyStarCompactSpace X tX ∧
        ¬ @FiniteCliqueSpace X tX :=
  ⟨WithTopology ℝ (cocountableTopology ℝ), inferInstance,
    ⟨WithTopology.toTopology _ 0, WithTopology.toTopology _ 1,
      (WithTopology.toTopology_injective _).ne zero_ne_one⟩,
    t1Space_cocountable_real, stronglyStarCompactSpace_cocountable_real,
    not_finiteCliqueSpace_cocountable_real⟩

end CocountableCounterexample

/-! ### 5. Concrete intended-domain benchmark witness -/

/-- Two-element open cover $\{[0, 3/4), (1/4, 1]\}$ of the compact Hausdorff unit interval
$[0, 1]$, witnessing a non-$\top$ bundled `OpenCover` whose associated closed orthogonality is
nonempty. -/
def unitIntervalTwoSetOpenCover : OpenCover unitInterval where
  sets := {{x : unitInterval | (x : ℝ) < 3 / 4}, {x : unitInterval | (1 / 4 : ℝ) < (x : ℝ)}}
  isOpen_mem U hU := by
    rcases hU with rfl | rfl
    · exact isOpen_lt continuous_subtype_val continuous_const
    · exact isOpen_lt continuous_const continuous_subtype_val
  sUnion_eq_univ := by
    refine eq_univ_iff_forall.mpr fun x ↦ ?_
    by_cases hx : (x : ℝ) < 3 / 4
    · exact mem_sUnion.mpr ⟨{y : unitInterval | (y : ℝ) < 3 / 4}, Or.inl rfl, hx⟩
    · refine mem_sUnion.mpr ⟨{y : unitInterval | (1 / 4 : ℝ) < (y : ℝ)}, Or.inr rfl, ?_⟩
      change (1 / 4 : ℝ) < (x : ℝ); linarith
@[simp, grind =] theorem unitIntervalTwoSetOpenCover_sets :
    unitIntervalTwoSetOpenCover.sets =
      {{x : unitInterval | (x : ℝ) < 3 / 4}, {x : unitInterval | (1 / 4 : ℝ) < (x : ℝ)}} := by rfl

/-- The cover orthogonality $\perp_{\mathcal{U}}$ of `unitIntervalTwoSetOpenCover` relates $0$ and
$1$, confirming non-vacuity of `OpenCover.toClosedOrthogonality`. -/
theorem nonempty_unitIntervalTwoSetOpenCover_toClosedOrthogonality :
    unitIntervalTwoSetOpenCover.toClosedOrthogonality.rel.Nonempty := by
  refine ⟨(0, 1), ?_⟩
  rw [OpenCover.toClosedOrthogonality_rel, mem_coverPerp_iff, unitIntervalTwoSetOpenCover_sets]
  rintro ⟨U, rfl | rfl, h0, h1⟩
  · have h1val : ((1 : unitInterval) : ℝ) = 1 := rfl
    change ((1 : unitInterval) : ℝ) < 3 / 4 at h1; linarith
  · have h0val : ((0 : unitInterval) : ℝ) = 0 := rfl
    change (1 / 4 : ℝ) < ((0 : unitInterval) : ℝ) at h0; linarith

end Papers.arxiv_2608_13320

end
