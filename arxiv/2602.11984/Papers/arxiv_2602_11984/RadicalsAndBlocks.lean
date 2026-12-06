module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Andrey Mamontov, Sergey Shpectorov, and Victor
Zhelyabin, "Radicals in primitive axial algebras", arXiv:2602.11984 (v1),
https://arxiv.org/abs/2602.11984. Original paper copyright (c) 2026 Andrey Mamontov, Sergey
Shpectorov, Victor Zhelyabin, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md.
-/
public import PaperLib.Algebra.NonAssociative.Axial.Structure
public import PaperLib.Algebra.NonAssociative.Ideal

/-!
# Radicals, Direct Sums, Blocks, and Projection Graphs in Axial Algebras

Structure theory of radicals, orthogonal direct sums, generator blocks, axis domination and
equivalence, projection digraphs, non-orthogonality graphs, and the inclusion of the axial radical
into the Jacobson radical for primitive axial algebras over arbitrary fields.

## Main declarations

- **Ideal components & sums**: `Papers.arxiv_2602_11984.eigenProj_mem_ideal`,
  `Papers.arxiv_2602_11984.mem_iSup_ideal_iff_of_isPrimitiveAxis`,
  `Papers.arxiv_2602_11984.mem_sSup_ideal_iff_of_isPrimitiveAxis`,
  `Papers.arxiv_2602_11984.exists_mem_of_iSup_eq_top`.
- **Axial radical**: `Papers.arxiv_2602_11984.axialRadical`,
  `Papers.arxiv_2602_11984.disjoint_axialRadical`,
  `Papers.arxiv_2602_11984.notMem_axialRadical_of_mem`,
  `Papers.arxiv_2602_11984.le_axialRadical_iff`,
  `Papers.arxiv_2602_11984.isGreatest_axialRadical`.
- **Frobenius radical ideal**: `Papers.arxiv_2602_11984.frobeniusRadicalIdeal`,
  `Papers.arxiv_2602_11984.frobeniusRadicalIdeal_eq_bot_iff`,
  `Papers.arxiv_2602_11984.frobeniusRadicalIdeal_eq_top_iff`,
  `Papers.arxiv_2602_11984.eigenspace_orthogonal_of_ne`,
  `Papers.arxiv_2602_11984.mem_frobeniusRadicalIdeal_iff_apply_self_eq_zero`,
  `Papers.arxiv_2602_11984.axialRadical_le_frobeniusRadicalIdeal`,
  `Papers.arxiv_2602_11984.axialRadical_eq_frobeniusRadicalIdeal_of_forall_ne_zero`,
  `Papers.arxiv_2602_11984.axialRadical_eq_frobeniusRadicalIdeal_iff`.
- **Direct sums & unitality**: `Papers.arxiv_2602_11984.orthogonalSumAxes`,
  `Papers.arxiv_2602_11984.orthogonalSumAxes_eq_iUnion_single`,
  `Papers.arxiv_2602_11984.exists_coord_of_isPrimitiveAxis_orthogonalSum`,
  `Papers.arxiv_2602_11984.exists_eq_single_of_isPrimitiveAxis_orthogonalSum`,
  `Papers.arxiv_2602_11984.isAxialAlgebra_orthogonalSum_of_zero_mem`,
  `Papers.arxiv_2602_11984.isPrimitiveAxialAlgebra_orthogonalSum_of_zero_mem`,
  `Papers.arxiv_2602_11984.isAxialAlgebra_orthogonalSum_iff_of_exists_nontrivial`,
  `Papers.arxiv_2602_11984.isAxialAlgebra_orthogonalSum_iff`,
  `Papers.arxiv_2602_11984.isPrimitiveAxialAlgebra_orthogonalSum_iff_of_exists_nontrivial`,
  `Papers.arxiv_2602_11984.isPrimitiveAxialAlgebra_orthogonalSum_iff`,
  `Papers.arxiv_2602_11984.zero_mem_and_zero_mem_star_of_exists_left_id`.
- **Blocks, domination & projection graphs**: `Papers.arxiv_2602_11984.axialBlock`,
  `Papers.arxiv_2602_11984.biSup_axialBlock_eq_top`,
  `Papers.arxiv_2602_11984.exists_axialBlock_eq_top_of_isIndecomposable`,
  `Papers.arxiv_2602_11984.isIndecomposable_of_axialBlock_eq_top`,
  `Papers.arxiv_2602_11984.isIndecomposable_iff_exists_axialBlock_eq_top`,
  `Papers.arxiv_2602_11984.AxisDominates`, `Papers.arxiv_2602_11984.AxisEquivalent`,
  `Papers.arxiv_2602_11984.axisEquivSetoid`, `Papers.arxiv_2602_11984.blockOfClass`,
  `Papers.arxiv_2602_11984.biSup_blockOfClass_eq_top`,
  `Papers.arxiv_2602_11984.projectionDigraph`,
  `Papers.arxiv_2602_11984.axisDominates_of_projectionDigraph_adj`,
  `Papers.arxiv_2602_11984.axisDominates_of_reflTransGen_projectionDigraph`,
  `Papers.arxiv_2602_11984.axisEquivalent_of_reachable_toSimpleGraphStrict`,
  `Papers.arxiv_2602_11984.nonOrthogonalityGraph`,
  `Papers.arxiv_2602_11984.projectionDigraph_adj_iff_nonOrthogonalityGraph_adj`,
  `Papers.arxiv_2602_11984.toSimpleGraphStrict_projectionDigraph_eq_nonOrthogonalityGraph`,
  `Papers.arxiv_2602_11984.axisEquivalent_of_reachable_nonOrthogonalityGraph`,
  `Papers.arxiv_2602_11984.axisEquivalent_of_connectedComponent_eq`.
- **Jacobson radical inclusion**: `Papers.arxiv_2602_11984.axialRadical_le_jacobsonRadical`.

## Source correspondence

- `Radical.tex` (arXiv:2602.11984v1, Sections 1--4):
  - Section 1, lines 89--91 ($R(A) \subseteq A^\perp$ and equality criterion):
    `Papers.arxiv_2602_11984.axialRadical_le_frobeniusRadicalIdeal`,
    `Papers.arxiv_2602_11984.axialRadical_eq_frobeniusRadicalIdeal_iff`.
  - Section 2:
    - Definition 2.5 & KMS Lemma 4.2: `Papers.arxiv_2602_11984.axialRadical`,
      `Papers.arxiv_2602_11984.mem_iSup_ideal_iff_of_isPrimitiveAxis`,
      `Papers.arxiv_2602_11984.mem_sSup_ideal_iff_of_isPrimitiveAxis`,
      `Papers.arxiv_2602_11984.disjoint_axialRadical`,
      `Papers.arxiv_2602_11984.le_axialRadical_iff`,
      `Papers.arxiv_2602_11984.isGreatest_axialRadical`.
    - Lemma 2.6: `Papers.arxiv_2602_11984.eigenProj_mem_ideal`.
    - Frobenius radical ideal $A^\perp$, Lemma 2.8,
      Lemma 2.9, Lemma 2.10:
      `Papers.arxiv_2602_11984.frobeniusRadicalIdeal`,
      `Papers.arxiv_2602_11984.eigenspace_orthogonal_of_ne`,
      `Papers.arxiv_2602_11984.mem_frobeniusRadicalIdeal_iff_apply_self_eq_zero`,
      `Papers.arxiv_2602_11984.axialRadical_eq_frobeniusRadicalIdeal_of_forall_ne_zero`,
      `Papers.arxiv_2602_11984.axialRadical_eq_frobeniusRadicalIdeal_iff`.
    - Lemma 2.11 & Lemma 2.12 & unitality remark:
      `Papers.arxiv_2602_11984.orthogonalSumAxes`,
      `Papers.arxiv_2602_11984.exists_coord_of_isPrimitiveAxis_orthogonalSum`,
      `Papers.arxiv_2602_11984.exists_eq_single_of_isPrimitiveAxis_orthogonalSum`,
      `Papers.arxiv_2602_11984.isAxialAlgebra_orthogonalSum_of_zero_mem`,
      `Papers.arxiv_2602_11984.isPrimitiveAxialAlgebra_orthogonalSum_of_zero_mem`,
      `Papers.arxiv_2602_11984.isAxialAlgebra_orthogonalSum_iff_of_exists_nontrivial`,
      `Papers.arxiv_2602_11984.isAxialAlgebra_orthogonalSum_iff`,
      `Papers.arxiv_2602_11984.isPrimitiveAxialAlgebra_orthogonalSum_iff_of_exists_nontrivial`,
      `Papers.arxiv_2602_11984.isPrimitiveAxialAlgebra_orthogonalSum_iff`,
      `Papers.arxiv_2602_11984.zero_mem_and_zero_mem_star_of_exists_left_id`.
  - Section 3:
    - Definition 3.1, Lemma 3.2,
      Lemma 3.4, Corollary 3.5: `Papers.arxiv_2602_11984.axialBlock`,
      `Papers.arxiv_2602_11984.biSup_axialBlock_eq_top`,
      `Papers.arxiv_2602_11984.exists_mem_of_iSup_eq_top`,
      `Papers.arxiv_2602_11984.exists_axialBlock_eq_top_of_isIndecomposable`,
      `Papers.arxiv_2602_11984.isIndecomposable_of_axialBlock_eq_top`,
      `Papers.arxiv_2602_11984.isIndecomposable_iff_exists_axialBlock_eq_top`.
    - Definition 3.6, Definition 3.7, Lemmas 3.8--3.9 & non-orthogonality graph (lines 415--420):
      `Papers.arxiv_2602_11984.AxisDominates`, `Papers.arxiv_2602_11984.AxisEquivalent`,
      `Papers.arxiv_2602_11984.axisEquivSetoid`, `Papers.arxiv_2602_11984.blockOfClass`,
      `Papers.arxiv_2602_11984.biSup_blockOfClass_eq_top`,
      `Papers.arxiv_2602_11984.projectionDigraph`,
      `Papers.arxiv_2602_11984.axisDominates_of_projectionDigraph_adj`,
      `Papers.arxiv_2602_11984.axisDominates_of_reflTransGen_projectionDigraph`,
      `Papers.arxiv_2602_11984.axisEquivalent_of_reachable_toSimpleGraphStrict`,
      `Papers.arxiv_2602_11984.nonOrthogonalityGraph`,
      `Papers.arxiv_2602_11984.projectionDigraph_adj_iff_nonOrthogonalityGraph_adj`,
      `Papers.arxiv_2602_11984.toSimpleGraphStrict_projectionDigraph_eq_nonOrthogonalityGraph`,
      `Papers.arxiv_2602_11984.axisEquivalent_of_reachable_nonOrthogonalityGraph`,
      `Papers.arxiv_2602_11984.axisEquivalent_of_connectedComponent_eq`.
  - Section 4 (Proposition 4.2): `Papers.arxiv_2602_11984.axialRadical_le_jacobsonRadical`.

## Formalization Notes

- **Standing non-zero algebra convention in Section 2 (`Radical.tex`, lines 306--313)**:
  In Lean, `AxialAlgebra.IsAxialAlgebra K F ∅` and `AxialAlgebra.IsPrimitiveAxialAlgebra K F ∅`
  hold vacuously on the zero algebra `{0}`, whereas `Radical.tex` tacitly restricts attention to
  non-zero axial algebras. Accordingly:
  - For Lemma 2.12 (`Radical.tex`, lines 306--310),
    `Papers.arxiv_2602_11984.isAxialAlgebra_orthogonalSum_iff` and
    `Papers.arxiv_2602_11984.isPrimitiveAxialAlgebra_orthogonalSum_iff` pair `[Nontrivial J]`
    ($|J| \ge 2$) with `[∀ j, Nontrivial (A j)]`, and their minimal-hypothesis companions
    `isAxialAlgebra_orthogonalSum_iff_of_exists_nontrivial` and
    `isPrimitiveAxialAlgebra_orthogonalSum_iff_of_exists_nontrivial` require only two distinct
    non-trivial summands.
  - For the unitality remark (`Radical.tex`, lines 312--313),
    `Papers.arxiv_2602_11984.zero_mem_and_zero_mem_star_of_exists_left_id` includes
    `[Nontrivial A]` alongside `IsEmpty (A ≃ₙₐ[K] K)`, since `{0}` has a left identity `0` and
    is not isomorphic to `K`.
-/

public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2602_11984

open AxialAlgebra
open NonAssocAlgebra (OrthogonalSum IsIndecomposable isIndecomposable_iff jacobsonRadical
  le_jacobsonRadical_iff)

private theorem isScalarTower_of_comm {K A : Type*} [CommRing K]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A] : IsScalarTower K A A :=
  ⟨fun r x y ↦ by simp only [smul_eq_mul]; rw [mul_comm, mul_smul_comm, mul_comm]⟩

/-! ### 1. Ideal component invariance and primitive axes in sums of ideals -/

section IdealComponents
variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
/-- Every two-sided ideal `I` of `A` contains all eigenspace projections `eigenProj ha μ u` of any
element `u ∈ I` with respect to an $\mathcal{F}$-axis `a`. -/
theorem eigenProj_mem_ideal {F : FusionLaw K} {a : A} (ha : IsAxis F a)
    {I : NonAssocAlgebra.Ideal K A} {u : A} (hu : u ∈ I) (μ : K) : eigenProj ha μ u ∈ I :=
  eigenProj_mem_of_mul_mem ha (I := I.toSubmodule) (fun _ hx ↦ I.mul_mem_left a hx) hu μ
private lemma axisProj_eq_zero_of_notMem_ideal {F : FusionLaw K} {a : A} (ha : IsPrimitiveAxis F a)
    {I : NonAssocAlgebra.Ideal K A} (haI : a ∉ I) {u : A} (hu : u ∈ I) : axisProj ha u = 0 := by
  have hmem : axisProj ha u • a ∈ I := by
    rw [← eigenProj_one_eq_axisProj_smul ha u]; exact eigenProj_mem_ideal ha.isAxis hu 1
  by_contra hne
  exact haI (by simpa only [inv_smul_smul₀ hne] using I.smul_mem (axisProj ha u)⁻¹ hmem)
/-- A primitive $\mathcal{F}$-axis `a` belongs to an indexed supremum `⨆ j, I j` of two-sided
ideals if and only if `a` belongs to `I j` for some index `j`. -/
theorem mem_iSup_ideal_iff_of_isPrimitiveAxis {J : Sort*} {F : FusionLaw K} {a : A}
    (ha : IsPrimitiveAxis F a) (I : J → NonAssocAlgebra.Ideal K A) :
    a ∈ ⨆ j, I j ↔ ∃ j, a ∈ I j := by
  refine ⟨fun ha_sup ↦ ?_, fun ⟨j, hj⟩ ↦ (le_iSup I j) hj⟩
  by_contra hall; push Not at hall
  have hle : (⨆ j, I j).toSubmodule ≤ LinearMap.ker (axisProj ha) := by
    rw [NonAssocAlgebra.Ideal.toSubmodule_iSup]
    exact iSup_le fun j _ hu ↦
      LinearMap.mem_ker.mpr (axisProj_eq_zero_of_notMem_ideal ha (hall j) hu)
  have h0 : axisProj ha a = 0 := LinearMap.mem_ker.mp (hle ha_sup)
  rw [axisProj_self] at h0; exact one_ne_zero h0
/-- A primitive $\mathcal{F}$-axis `a` belongs to `sSup S` for a set `S` of two-sided ideals if and
only if `a ∈ I` for some `I ∈ S`. -/
theorem mem_sSup_ideal_iff_of_isPrimitiveAxis {F : FusionLaw K} {a : A}
    (ha : IsPrimitiveAxis F a) (S : Set (NonAssocAlgebra.Ideal K A)) :
    a ∈ sSup S ↔ ∃ I ∈ S, a ∈ I := by
  rw [sSup_eq_iSup]; simp only [mem_iSup_ideal_iff_of_isPrimitiveAxis ha, exists_prop]
/-- If `A` is decomposed as a supremum `⨆ j, I j = ⊤` of two-sided ideals, then every primitive
$\mathcal{F}$-axis `a : A` lies in at least one summand `I j`. -/
theorem exists_mem_of_iSup_eq_top {J : Sort*} {F : FusionLaw K} {a : A}
    (ha : IsPrimitiveAxis F a) {I : J → NonAssocAlgebra.Ideal K A} (htop : ⨆ j, I j = ⊤) :
    ∃ j, a ∈ I j :=
  (mem_iSup_ideal_iff_of_isPrimitiveAxis ha I).mp (htop ▸ NonAssocAlgebra.Ideal.mem_top a)
end IdealComponents

/-! ### 2. The axial radical -/

section AxialRadicalDef
variable (K : Type*) {A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A]
/-- The axial radical $R(A)$ of a `K`-algebra `A` with respect to `X ⊆ A`: supremum of all
two-sided ideals disjoint from `X`. -/
def axialRadical (X : Set A) : NonAssocAlgebra.Ideal K A :=
  sSup {I : NonAssocAlgebra.Ideal K A | Disjoint (I : Set A) X}
/-- Unfolding characterization of `Papers.arxiv_2602_11984.axialRadical`. -/
theorem axialRadical_def (X : Set A) :
    axialRadical K X = sSup {I : NonAssocAlgebra.Ideal K A | Disjoint (I : Set A) X} := by rfl
end AxialRadicalDef

section AxialRadicalProps
variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
/-- When every element of `X` is a primitive $\mathcal{F}$-axis, `axialRadical K X` is disjoint
from `X`. -/
theorem disjoint_axialRadical {F : FusionLaw K} {X : Set A} (hX : ∀ a ∈ X, IsPrimitiveAxis F a) :
    Disjoint (axialRadical K X : Set A) X := by
  refine Set.disjoint_right.mpr fun a haX haR ↦ ?_
  change a ∈ axialRadical K X at haR
  rw [axialRadical_def, mem_sSup_ideal_iff_of_isPrimitiveAxis (hX a haX)] at haR
  rcases haR with ⟨_, hdisj, haI⟩; exact Set.disjoint_left.mp hdisj haI haX
/-- When every element of `X` is a primitive $\mathcal{F}$-axis, no `a ∈ X` lies in
`axialRadical K X`. -/
theorem notMem_axialRadical_of_mem {F : FusionLaw K} {X : Set A}
    (hX : ∀ a ∈ X, IsPrimitiveAxis F a) {a : A} (ha : a ∈ X) : a ∉ axialRadical K X :=
  Set.disjoint_right.mp (disjoint_axialRadical hX) ha
/-- For a set `X` of primitive $\mathcal{F}$-axes, a two-sided ideal `I` is contained in
`axialRadical K X` if and only if `I` is disjoint from `X`. -/
theorem le_axialRadical_iff {F : FusionLaw K} {X : Set A}
    (hX : ∀ a ∈ X, IsPrimitiveAxis F a) {I : NonAssocAlgebra.Ideal K A} :
    I ≤ axialRadical K X ↔ Disjoint (I : Set A) X := by
  rw [axialRadical_def]; exact ⟨fun h ↦ (disjoint_axialRadical hX).mono_left h, fun h ↦ le_sSup h⟩
/-- When every element of `X` is a primitive $\mathcal{F}$-axis, `axialRadical K X` is the unique
largest two-sided ideal of `A` disjoint from `X`. -/
theorem isGreatest_axialRadical {F : FusionLaw K} {X : Set A} (hX : ∀ a ∈ X, IsPrimitiveAxis F a) :
    IsGreatest {I : NonAssocAlgebra.Ideal K A | Disjoint (I : Set A) X} (axialRadical K X) :=
  ⟨disjoint_axialRadical hX, fun _ hI ↦ (le_axialRadical_iff hX).mpr hI⟩
end AxialRadicalProps

/-! ### 3. The Frobenius form radical ideal and comparison with the axial radical -/

section FrobeniusRadicalBasic
variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A]
/-- The radical $A^\perp = \{u \in A \mid \forall v \in A,\, B(u, v) = 0\}$ of a Frobenius form `B`
bundled as a two-sided `K`-algebra ideal of `A`. -/
def frobeniusRadicalIdeal {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B) :
    NonAssocAlgebra.Ideal K A :=
  NonAssocAlgebra.Ideal.ofMulMem (frobeniusRadical B)
    (fun a _ hu ↦ frobeniusRadical_mul_mem_right hB a hu)
    (fun _ hu a ↦ frobeniusRadical_mul_mem_left hB hu a)
/-- Unfolding characterization of `Papers.arxiv_2602_11984.frobeniusRadicalIdeal`. -/
theorem frobeniusRadicalIdeal_def {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B) :
    frobeniusRadicalIdeal hB =
      NonAssocAlgebra.Ideal.ofMulMem (frobeniusRadical B)
        (fun a _ hu ↦ frobeniusRadical_mul_mem_right hB a hu)
        (fun _ hu a ↦ frobeniusRadical_mul_mem_left hB hu a) := by rfl
@[simp, grind =] theorem toSubmodule_frobeniusRadicalIdeal {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) : (frobeniusRadicalIdeal hB).toSubmodule = frobeniusRadical B := by rfl
@[simp, grind =] theorem mem_frobeniusRadicalIdeal_iff {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {u : A} : u ∈ frobeniusRadicalIdeal hB ↔ ∀ y : A, B u y = 0 := by
  rw [← NonAssocAlgebra.Ideal.mem_toSubmodule, toSubmodule_frobeniusRadicalIdeal,
    mem_frobeniusRadical_iff]
/-- The Frobenius radical ideal `frobeniusRadicalIdeal hB` is trivial if and only if `B` is
nondegenerate. -/
theorem frobeniusRadicalIdeal_eq_bot_iff {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B) :
    frobeniusRadicalIdeal hB = ⊥ ↔ B.Nondegenerate := by
  refine ⟨fun hbot ↦ ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩, fun hnd ↦ ?_⟩
  · have hmem : x ∈ frobeniusRadicalIdeal hB := (mem_frobeniusRadicalIdeal_iff hB).mpr hx
    rwa [hbot, NonAssocAlgebra.Ideal.mem_bot] at hmem
  · have hmem : y ∈ frobeniusRadicalIdeal hB :=
      (mem_frobeniusRadicalIdeal_iff hB).mpr fun x ↦ by rw [hB.isSymm.eq, hy]
    rwa [hbot, NonAssocAlgebra.Ideal.mem_bot] at hmem
  · ext x; rw [mem_frobeniusRadicalIdeal_iff, NonAssocAlgebra.Ideal.mem_bot]
    exact ⟨fun hx ↦ hnd.1 x hx, fun hx y ↦ by rw [hx, map_zero, LinearMap.zero_apply]⟩
/-- The Frobenius radical ideal `frobeniusRadicalIdeal hB` equals `⊤` if and only if `B = 0`. -/
theorem frobeniusRadicalIdeal_eq_top_iff {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B) :
    frobeniusRadicalIdeal hB = ⊤ ↔ B = 0 := by
  refine ⟨fun htop ↦ LinearMap.BilinForm.ext fun x y ↦ ?_, fun h0 ↦ ?_⟩
  · exact (mem_frobeniusRadicalIdeal_iff hB).mp (htop ▸ NonAssocAlgebra.Ideal.mem_top x) y
  · ext x; simp only [mem_frobeniusRadicalIdeal_iff, NonAssocAlgebra.Ideal.mem_top, h0,
      LinearMap.zero_apply, implies_true]
end FrobeniusRadicalBasic

section FrobeniusRadicalAxial
variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
/-- For an $\mathcal{F}$-axis `a` and distinct eigenvalues $\lambda \ne \mu$, the eigenspaces
$A_\lambda(a)$ and $A_\mu(a)$ are orthogonal with respect to any Frobenius form `B`. -/
theorem eigenspace_orthogonal_of_ne {F : FusionLaw K} {a : A} (_ha : IsAxis F a)
    {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B) {μ ν : K} (hμν : μ ≠ ν)
    {u v : A} (hu : u ∈ eigenspace K a μ) (hv : v ∈ eigenspace K a ν) :
    B u v = 0 := by
  have h1 : μ * B u v = B (a * u) v := by
    rw [(mem_eigenspace_iff K).mp hu, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have h2 : B (a * u) v = ν * B u v := by
    rw [mul_comm a u, hB.mul_left u a v, (mem_eigenspace_iff K).mp hv, map_smul, smul_eq_mul]
  have hsub : (μ - ν) * B u v = 0 := by rw [sub_mul, h1.trans h2, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hμν)
/-- A primitive $\mathcal{F}$-axis `a` lies in `frobeniusRadicalIdeal hB` if and only if
`B a a = 0`. -/
theorem mem_frobeniusRadicalIdeal_iff_apply_self_eq_zero {F : FusionLaw K} {a : A}
    (ha : IsPrimitiveAxis F a) {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B) :
    a ∈ frobeniusRadicalIdeal hB ↔ B a a = 0 := by
  rw [mem_frobeniusRadicalIdeal_iff]
  exact ⟨fun h ↦ h a, fun h0 y ↦ by rw [frobenius_axis_apply hB ha y, h0, mul_zero]⟩
/-- In a primitive $\mathcal{F}$-axial algebra `(A, X)` equipped with any Frobenius form `B`, the
axial radical `axialRadical K X` is contained in `frobeniusRadicalIdeal hB`. -/
theorem axialRadical_le_frobeniusRadicalIdeal {F : FusionLaw K} {X : Set A}
    (hAX : IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B) :
    axialRadical K X ≤ frobeniusRadicalIdeal hB := by
  have hperp : ∀ v : A, ∀ u ∈ axialRadical K X, B u v = 0 := fun v ↦
    hAX.induction (motive := fun w ↦ ∀ u ∈ axialRadical K X, B u w = 0)
      (fun a haX u hu ↦ by
        have ha := hAX.isPrimitiveAxis haX
        have hproj : axisProj ha u = 0 := axisProj_eq_zero_of_notMem_ideal ha
          (notMem_axialRadical_of_mem (fun _ hx ↦ hAX.isPrimitiveAxis hx) haX) hu
        rw [hB.isSymm.eq u a, frobenius_axis_apply hB ha u, hproj, zero_mul])
      (fun u _ ↦ map_zero (B u))
      (fun _ _ hx hy u hu ↦ by rw [map_add, hx u hu, hy u hu, add_zero])
      (fun x _ _ hy u hu ↦ by
        rw [← hB.mul_left, hy (u * x) ((axialRadical K X).mul_mem_right hu x)])
      (fun r _ hx u hu ↦ by rw [map_smul, hx u hu, smul_zero]) v
  exact fun u hu ↦ (mem_frobeniusRadicalIdeal_iff hB).mpr fun v ↦ hperp v u hu
/-- If a Frobenius form `B` on a primitive $\mathcal{F}$-axial algebra `(A, X)` satisfies
`B a a ≠ 0` for all `a ∈ X`, then `axialRadical K X = frobeniusRadicalIdeal hB`. -/
theorem axialRadical_eq_frobeniusRadicalIdeal_of_forall_ne_zero {F : FusionLaw K} {X : Set A}
    (hAX : IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    (hns : ∀ a ∈ X, B a a ≠ 0) : axialRadical K X = frobeniusRadicalIdeal hB := by
  refine le_antisymm (axialRadical_le_frobeniusRadicalIdeal hAX hB) ?_
  rw [le_axialRadical_iff (fun _ ha ↦ hAX.isPrimitiveAxis ha)]
  exact Set.disjoint_right.mpr fun a haX haB ↦
    hns a haX ((mem_frobeniusRadicalIdeal_iff_apply_self_eq_zero
      (hAX.isPrimitiveAxis haX) hB).mp haB)
/-- On a primitive $\mathcal{F}$-axial algebra `(A, X)` with Frobenius form `B`, the axial radical
coincides with `frobeniusRadicalIdeal hB` if and only if `B a a ≠ 0` for all `a ∈ X`. -/
theorem axialRadical_eq_frobeniusRadicalIdeal_iff {F : FusionLaw K} {X : Set A}
    (hAX : IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B) :
    axialRadical K X = frobeniusRadicalIdeal hB ↔ ∀ a ∈ X, B a a ≠ 0 := by
  refine ⟨fun hEq a haX h0 ↦ ?_, axialRadical_eq_frobeniusRadicalIdeal_of_forall_ne_zero hAX hB⟩
  have haB : a ∈ frobeniusRadicalIdeal hB :=
    (mem_frobeniusRadicalIdeal_iff_apply_self_eq_zero (hAX.isPrimitiveAxis haX) hB).mpr h0
  rw [← hEq] at haB
  exact notMem_axialRadical_of_mem (fun _ hb ↦ hAX.isPrimitiveAxis hb) haX haB
end FrobeniusRadicalAxial

/-! ### 4. Orthogonal direct sums of axial algebras and unitality criterion -/

section OrthogonalSumAxesDef
/-- The set $\bigcup_{j \in J} X_j$ of coordinate axes in `OrthogonalSum J A` associated to a
family `X : ∀ j, Set (A j)` of subsets of the summands. -/
def orthogonalSumAxes {J : Type*} {A : J → Type*} [∀ j, Zero (A j)] (X : ∀ j, Set (A j)) :
    Set (OrthogonalSum J A) :=
  {x | ∃ j : J, x.toDFinsupp j ∈ X j ∧ ∀ i ≠ j, x.toDFinsupp i = 0}
/-- Unfolding characterization of `Papers.arxiv_2602_11984.orthogonalSumAxes`. -/
theorem orthogonalSumAxes_def {J : Type*} {A : J → Type*} [∀ j, Zero (A j)] (X : ∀ j, Set (A j)) :
    orthogonalSumAxes X =
      {x | ∃ j : J, x.toDFinsupp j ∈ X j ∧ ∀ i ≠ j, x.toDFinsupp i = 0} := by rfl
@[simp, grind =] theorem mem_orthogonalSumAxes_iff {J : Type*} {A : J → Type*} [∀ j, Zero (A j)]
    {X : ∀ j, Set (A j)} {x : OrthogonalSum J A} :
    x ∈ orthogonalSumAxes X ↔ ∃ j : J, x.toDFinsupp j ∈ X j ∧ ∀ i ≠ j, x.toDFinsupp i = 0 := by
  rfl
/-- Under decidable index equality, `orthogonalSumAxes X` equals the union of the coordinate images
`OrthogonalSum.single K j '' X j`. -/
theorem orthogonalSumAxes_eq_iUnion_single {K J : Type*} {A : J → Type*} [Field K]
    [∀ j, NonUnitalNonAssocCommRing (A j)] [∀ j, Module K (A j)] [DecidableEq J]
    (X : ∀ j, Set (A j)) :
    orthogonalSumAxes X = ⋃ j : J, OrthogonalSum.single K j '' X j := by
  ext x; simp only [mem_orthogonalSumAxes_iff, Set.mem_iUnion, Set.mem_image]
  refine ⟨fun ⟨j, hjX, hother⟩ ↦ ⟨j, x.toDFinsupp j, hjX, ?_⟩,
    fun ⟨j, y, hyX, hy⟩ ↦ ⟨j, ?_, fun i hij ↦ ?_⟩⟩
  · ext k; rw [OrthogonalSum.toDFinsupp_single]
    by_cases hkj : k = j
    · subst hkj; exact DFinsupp.single_eq_same
    · rw [DFinsupp.single_eq_of_ne hkj, hother k hkj]
  · rw [← hy, OrthogonalSum.toDFinsupp_single, DFinsupp.single_eq_same]; exact hyX
  · rw [← hy, OrthogonalSum.toDFinsupp_single, DFinsupp.single_eq_of_ne hij]
end OrthogonalSumAxesDef

section OrthogonalSumTheorems
private lemma zero_mem_and_zero_mem_star_of_idempotent_eigenspace_zero {K B : Type*} [Field K]
    [NonUnitalNonAssocCommRing B] [Module K B] [SMulCommClass K B B] {F : FusionLaw K} {a b : B}
    (ha : IsAxis F a) (hb0 : b ≠ 0) (hb_eig : b ∈ eigenspace K a 0) (hb_idem : b * b = b) :
    (0 : K) ∈ F.carrier ∧ (0 : K) ∈ F.star 0 0 := by
  have h0 : (0 : K) ∈ F.carrier := by
    by_contra h0_not
    have hdisj := disjoint_eigenspaceSum (a := a) (Set.disjoint_singleton_left.mpr h0_not)
    rw [eigenspaceSum_singleton, ha.eigenspaceSum_eq_top, disjoint_top] at hdisj
    exact hb0 ((Submodule.mem_bot K).mp (hdisj ▸ hb_eig))
  refine ⟨h0, ?_⟩; by_contra h00_not
  have hprod : b ∈ eigenspaceSum K a (F.star 0 0) :=
    hb_idem ▸ ha.mul_mem_eigenspaceSum h0 h0 hb_eig hb_eig
  have hdisj := disjoint_eigenspaceSum (a := a) (Set.disjoint_singleton_left.mpr h00_not)
  rw [eigenspaceSum_singleton] at hdisj
  exact hb0 ((Submodule.mem_bot K).mp (hdisj.le_bot ⟨hb_eig, hprod⟩))

section DirectSum
variable {K J : Type*} {A : J → Type*} [Field K] [∀ j, NonUnitalNonAssocCommRing (A j)]
  [∀ j, Module K (A j)] [∀ j, SMulCommClass K (A j) (A j)]
private lemma eval_mem_eigenspaceSum (j : J) {a : OrthogonalSum J A} {S : Set K}
    {z : OrthogonalSum J A} (hz : z ∈ eigenspaceSum K a S) :
    z.toDFinsupp j ∈ eigenspaceSum K (a.toDFinsupp j) S :=
  eigenspaceSum_induction K
    (motive := fun w ↦ w.toDFinsupp j ∈ eigenspaceSum K (a.toDFinsupp j) S) hz
    (fun _ hμ _ hw ↦ mem_eigenspaceSum_of_mem K hμ <| (mem_eigenspace_iff K).mpr <| by
      simpa only [OrthogonalSum.toDFinsupp_mul_apply, OrthogonalSum.toDFinsupp_smul,
        DFinsupp.smul_apply] using congrArg (fun u ↦ u.toDFinsupp j) ((mem_eigenspace_iff K).mp hw))
    (by simp only [OrthogonalSum.toDFinsupp_zero, DFinsupp.coe_zero, Pi.zero_apply,
      Submodule.zero_mem])
    (fun _ _ hy hw ↦ by
      rw [OrthogonalSum.toDFinsupp_add, DFinsupp.add_apply]; exact Submodule.add_mem _ hy hw)
private lemma single_mem_eigenspace [DecidableEq J] (j : J) {x u : A j} {μ : K}
    (hu : u ∈ eigenspace K x μ) :
    OrthogonalSum.single K j u ∈ eigenspace K (OrthogonalSum.single K j x) μ := by
  rw [mem_eigenspace_iff, OrthogonalSum.single_mul_single_same, (mem_eigenspace_iff K).mp hu,
    map_smul]
private lemma single_mem_eigenspaceSum [DecidableEq J] (j : J) {x : A j} {S : Set K} {u : A j}
    (hu : u ∈ eigenspaceSum K x S) :
    OrthogonalSum.single K j u ∈ eigenspaceSum K (OrthogonalSum.single K j x) S :=
  eigenspaceSum_induction K
    (motive := fun w ↦ OrthogonalSum.single K j w ∈ eigenspaceSum K (OrthogonalSum.single K j x) S)
    hu (fun _ hμ _ hw ↦ mem_eigenspaceSum_of_mem K hμ (single_mem_eigenspace j hw))
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
private lemma coord_eq_zero_of_mem_eigenspace_single [DecidableEq J] {j k : J} (hkj : k ≠ j)
    {x : A j} {μ : K} (hμ0 : μ ≠ 0) {u : OrthogonalSum J A}
    (hu : u ∈ eigenspace K (OrthogonalSum.single K j x) μ) : u.toDFinsupp k = 0 := by
  have h := congrArg (fun z ↦ z.toDFinsupp k) ((mem_eigenspace_iff K).mp hu)
  simp only [OrthogonalSum.toDFinsupp_mul_apply, OrthogonalSum.toDFinsupp_single,
    DFinsupp.single_eq_of_ne hkj, zero_mul, OrthogonalSum.toDFinsupp_smul, DFinsupp.smul_apply] at h
  exact (smul_eq_zero.mp h.symm).resolve_left hμ0
/-- Every primitive $\mathcal{F}$-axis `a` in `OrthogonalSum J A` is supported at a single
coordinate `j : J`, where `a.toDFinsupp j` is a primitive $\mathcal{F}$-axis of `A j`. -/
theorem exists_coord_of_isPrimitiveAxis_orthogonalSum {F : FusionLaw K} {a : OrthogonalSum J A}
    (ha : IsPrimitiveAxis F a) :
    ∃ j : J, a.toDFinsupp j ≠ 0 ∧ IsPrimitiveAxis F (a.toDFinsupp j) ∧
      ∀ i ≠ j, a.toDFinsupp i = 0 := by
  classical
  obtain ⟨j, hj0⟩ : ∃ j : J, a.toDFinsupp j ≠ 0 := by
    by_contra hall; push Not at hall; exact ha.ne_zero (OrthogonalSum.ext (DFinsupp.ext hall))
  have hcoord_mem : ∀ k : J, OrthogonalSum.single K k (a.toDFinsupp k) ∈ eigenspace K a 1 :=
    fun k ↦ by
      rw [mem_eigenspace_iff, one_smul]; ext m
      rw [OrthogonalSum.toDFinsupp_mul_apply, OrthogonalSum.toDFinsupp_single]
      by_cases hmk : m = k
      · subst hmk
        rw [DFinsupp.single_eq_same, ← OrthogonalSum.toDFinsupp_mul_apply, ha.mul_self]
      · rw [DFinsupp.single_eq_of_ne hmk, mul_zero]
  have hother : ∀ i ≠ j, a.toDFinsupp i = 0 := fun i hij ↦ by
    have hmem := hcoord_mem i
    rw [ha.eigenspace_one, Submodule.mem_span_singleton] at hmem; rcases hmem with ⟨r, hr⟩
    have heval := congrArg (fun u ↦ u.toDFinsupp j) hr
    simp only [OrthogonalSum.toDFinsupp_smul, DFinsupp.smul_apply, OrthogonalSum.toDFinsupp_single,
      DFinsupp.single_eq_of_ne hij.symm] at heval
    have hr0 : r = 0 := (smul_eq_zero.mp heval).resolve_right hj0
    have hval := congrArg (fun u ↦ u.toDFinsupp i) hr
    simp only [hr0, zero_smul, OrthogonalSum.toDFinsupp_zero, DFinsupp.coe_zero, Pi.zero_apply,
      OrthogonalSum.toDFinsupp_single, DFinsupp.single_eq_same] at hval
    exact hval.symm
  have ha_eq : a = OrthogonalSum.single K j (a.toDFinsupp j) := by
    ext k; rw [OrthogonalSum.toDFinsupp_single]
    by_cases hkj : k = j
    · subst hkj; exact DFinsupp.single_eq_same.symm
    · rw [DFinsupp.single_eq_of_ne hkj, hother k hkj]
  set x := a.toDFinsupp j
  have hx_idem : x * x = x := by
    simpa only [x, OrthogonalSum.toDFinsupp_mul_apply] using
      congrArg (fun u ↦ u.toDFinsupp j) ha.mul_self
  have hx_eig1 : eigenspace K x 1 = K ∙ x := by
    refine le_antisymm (fun y hy ↦ ?_) ((Submodule.span_singleton_le_iff_mem x _).mpr <|
      (mem_eigenspace_iff K).mpr (by rw [hx_idem, one_smul]))
    have hsy : OrthogonalSum.single K j y ∈ eigenspace K a 1 :=
      ha_eq ▸ single_mem_eigenspace j hy
    rw [ha.eigenspace_one, Submodule.mem_span_singleton] at hsy; rcases hsy with ⟨r, hr⟩
    refine Submodule.mem_span_singleton.mpr ⟨r, ?_⟩
    simpa only [x, OrthogonalSum.toDFinsupp_smul, DFinsupp.smul_apply,
      OrthogonalSum.toDFinsupp_single, DFinsupp.single_eq_same] using
      congrArg (fun u ↦ u.toDFinsupp j) hr
  have hx_top : eigenspaceSum K x F.carrier = ⊤ := by
    rw [eq_top_iff]; intro y _
    have hsy : OrthogonalSum.single K j y ∈ eigenspaceSum K a F.carrier :=
      ha.eigenspaceSum_eq_top ▸ Submodule.mem_top
    simpa only [x, OrthogonalSum.toDFinsupp_single, DFinsupp.single_eq_same] using
      eval_mem_eigenspaceSum j hsy
  have hx_fus : ∀ ⦃μ⦄, μ ∈ F.carrier → ∀ ⦃ν⦄, ν ∈ F.carrier →
      ∀ ⦃u⦄, u ∈ eigenspace K x μ → ∀ ⦃v⦄, v ∈ eigenspace K x ν →
        u * v ∈ eigenspaceSum K x (F.star μ ν) := fun _ hμ _ hν u hu v hv ↦ by
    have hprod := ha.mul_mem_eigenspaceSum hμ hν
      (ha_eq ▸ single_mem_eigenspace j hu) (ha_eq ▸ single_mem_eigenspace j hv)
    rw [OrthogonalSum.single_mul_single_same] at hprod
    simpa only [x, OrthogonalSum.toDFinsupp_single, DFinsupp.single_eq_same] using
      eval_mem_eigenspaceSum j hprod
  exact ⟨j, hj0, isPrimitiveAxis_iff.mpr ⟨ha.one_mem, hj0, hx_idem, hx_eig1, hx_top, hx_fus⟩,
    hother⟩
/-- Under decidable index equality, every primitive $\mathcal{F}$-axis `a` in `OrthogonalSum J A`
equals `OrthogonalSum.single K j x` for some `j : J` and primitive $\mathcal{F}$-axis `x : A j`. -/
theorem exists_eq_single_of_isPrimitiveAxis_orthogonalSum [DecidableEq J] {F : FusionLaw K}
    {a : OrthogonalSum J A} (ha : IsPrimitiveAxis F a) :
    ∃ (j : J) (x : A j), IsPrimitiveAxis F x ∧ a = OrthogonalSum.single K j x := by
  obtain ⟨j, -, hprim, hother⟩ := exists_coord_of_isPrimitiveAxis_orthogonalSum ha
  refine ⟨j, a.toDFinsupp j, hprim, ?_⟩; ext k; rw [OrthogonalSum.toDFinsupp_single]
  by_cases hkj : k = j
  · subst hkj; exact DFinsupp.single_eq_same.symm
  · rw [DFinsupp.single_eq_of_ne hkj, hother k hkj]
private lemma isAxis_single_of_zero_mem [DecidableEq J] {F : FusionLaw K} (h0 : (0 : K) ∈ F.carrier)
    (h00 : (0 : K) ∈ F.star 0 0) (j : J) {x : A j} (hx : IsAxis F x) :
    IsAxis F (OrthogonalSum.single K j x) := by
  set a := OrthogonalSum.single K j x
  have hne : a ≠ 0 := fun h ↦
    hx.ne_zero (OrthogonalSum.single_injective j (h.trans (map_zero _).symm))
  have hidem : a * a = a := by rw [OrthogonalSum.single_mul_single_same, hx.mul_self]
  have hzero_eig : ∀ {w : OrthogonalSum J A}, w.toDFinsupp j = 0 → w ∈ eigenspace K a 0 :=
    fun {w} hw ↦ by
      rw [mem_eigenspace_iff, zero_smul]; ext k
      rw [OrthogonalSum.toDFinsupp_mul_apply, OrthogonalSum.toDFinsupp_single,
        OrthogonalSum.toDFinsupp_zero, DFinsupp.coe_zero, Pi.zero_apply]
      by_cases hkj : k = j
      · subst hkj; rw [hw, mul_zero]
      · rw [DFinsupp.single_eq_of_ne hkj, zero_mul]
  have htop : eigenspaceSum K a F.carrier = ⊤ := by
    rw [eq_top_iff]
    suffices ∀ fw : Π₀ i : J, A i, ⟨fw⟩ ∈ eigenspaceSum K a F.carrier from fun ⟨fw⟩ _ ↦ this fw
    intro fw; induction fw using DFinsupp.induction with
    | h0 => exact Submodule.zero_mem _
    | @ha i y fw' _ _ ih =>
      change OrthogonalSum.single K i y + ⟨fw'⟩ ∈ _; refine Submodule.add_mem _ ?_ ih
      by_cases hij : i = j
      · subst hij; exact single_mem_eigenspaceSum i (hx.eigenspaceSum_eq_top ▸ Submodule.mem_top)
      · exact mem_eigenspaceSum_of_mem K h0 <| hzero_eig <| by
          rw [OrthogonalSum.toDFinsupp_single, DFinsupp.single_eq_of_ne (Ne.symm hij)]
  have hfus : ∀ ⦃μ⦄, μ ∈ F.carrier → ∀ ⦃ν⦄, ν ∈ F.carrier →
      ∀ ⦃u⦄, u ∈ eigenspace K a μ → ∀ ⦃v⦄, v ∈ eigenspace K a ν →
        u * v ∈ eigenspaceSum K a (F.star μ ν) := fun μ hμ ν hν u hu v hv ↦ by
    have heig_j : ∀ {ω : K} {w : OrthogonalSum J A},
        w ∈ eigenspace K a ω → w.toDFinsupp j ∈ eigenspace K x ω := fun {ω w} hw ↦
      (mem_eigenspace_iff K).mpr <| by
        simpa only [a, OrthogonalSum.toDFinsupp_mul_apply, OrthogonalSum.toDFinsupp_single,
          DFinsupp.single_eq_same, OrthogonalSum.toDFinsupp_smul, DFinsupp.smul_apply] using
          congrArg (fun z ↦ z.toDFinsupp j) ((mem_eigenspace_iff K).mp hw)
    have hmain : OrthogonalSum.single K j ((u * v).toDFinsupp j) ∈ eigenspaceSum K a (F.star μ ν) :=
      OrthogonalSum.toDFinsupp_mul_apply u v j ▸
        single_mem_eigenspaceSum j (hx.mul_mem_eigenspaceSum hμ hν (heig_j hu) (heig_j hv))
    set rem := u * v - OrthogonalSum.single K j ((u * v).toDFinsupp j)
    have hrem_zero (hvan : ∀ k ≠ j, (u * v).toDFinsupp k = 0) : rem = 0 := by
      ext k; simp only [rem, OrthogonalSum.toDFinsupp_sub, DFinsupp.sub_apply,
        OrthogonalSum.toDFinsupp_single, OrthogonalSum.toDFinsupp_zero, DFinsupp.coe_zero,
        Pi.zero_apply]
      by_cases hkj : k = j
      · subst hkj; rw [DFinsupp.single_eq_same, sub_self]
      · rw [DFinsupp.single_eq_of_ne hkj, hvan k hkj, sub_self]
    rw [show u * v = OrthogonalSum.single K j ((u * v).toDFinsupp j) + rem by simp [rem]]
    refine Submodule.add_mem _ hmain ?_
    by_cases hμ0 : μ = 0
    · by_cases hν0 : ν = 0
      · subst hμ0 hν0; refine mem_eigenspaceSum_of_mem K h00 (hzero_eig ?_)
        simp only [rem, OrthogonalSum.toDFinsupp_sub, DFinsupp.sub_apply,
          OrthogonalSum.toDFinsupp_single, DFinsupp.single_eq_same, sub_self]
      · rw [hrem_zero fun k hkj ↦ by
          rw [OrthogonalSum.toDFinsupp_mul_apply,
            coord_eq_zero_of_mem_eigenspace_single hkj hν0 hv, mul_zero]]
        exact Submodule.zero_mem _
    · rw [hrem_zero fun k hkj ↦ by
        rw [OrthogonalSum.toDFinsupp_mul_apply,
          coord_eq_zero_of_mem_eigenspace_single hkj hμ0 hu, zero_mul]]
      exact Submodule.zero_mem _
  exact isAxis_iff.mpr ⟨hx.one_mem, hne, hidem, htop, hfus⟩
private lemma isPrimitiveAxis_single_of_zero_mem [DecidableEq J] {F : FusionLaw K}
    (h0 : (0 : K) ∈ F.carrier) (h00 : (0 : K) ∈ F.star 0 0) (j : J) {x : A j}
    (hx : IsPrimitiveAxis F x) : IsPrimitiveAxis F (OrthogonalSum.single K j x) := by
  have hax := isAxis_single_of_zero_mem h0 h00 j hx.isAxis
  refine isPrimitiveAxis_iff_isAxis_and_eigenspace_one.mpr ⟨hax, le_antisymm (fun z hz ↦ ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hax.self_mem_eigenspace_one)⟩
  have hzj : z.toDFinsupp j ∈ eigenspace K x 1 := (mem_eigenspace_iff K).mpr <| by
    simpa only [OrthogonalSum.toDFinsupp_mul_apply, OrthogonalSum.toDFinsupp_single,
      DFinsupp.single_eq_same, OrthogonalSum.toDFinsupp_smul, DFinsupp.smul_apply] using
      congrArg (fun w ↦ w.toDFinsupp j) ((mem_eigenspace_iff K).mp hz)
  rw [hx.eigenspace_one, Submodule.mem_span_singleton] at hzj; rcases hzj with ⟨r, hr⟩
  refine Submodule.mem_span_singleton.mpr ⟨r, ?_⟩; ext k
  rw [OrthogonalSum.toDFinsupp_smul, DFinsupp.smul_apply, OrthogonalSum.toDFinsupp_single]
  by_cases hkj : k = j
  · subst hkj; rwa [DFinsupp.single_eq_same]
  · rw [DFinsupp.single_eq_of_ne hkj, smul_zero,
      coord_eq_zero_of_mem_eigenspace_single hkj one_ne_zero hz]
private lemma adjoin_orthogonalSumAxes_eq_top {F : FusionLaw K} {X : ∀ j, Set (A j)}
    (hA : ∀ j, IsAxialAlgebra K F (X j)) :
    let _ : IsScalarTower K (OrthogonalSum J A) (OrthogonalSum J A) := isScalarTower_of_comm
    NonUnitalAlgebra.adjoin K (orthogonalSumAxes X) = ⊤ := by
  classical
  let _ : IsScalarTower K (OrthogonalSum J A) (OrthogonalSum J A) := isScalarTower_of_comm
  refine NonUnitalAlgebra.eq_top_iff.mpr fun ⟨fw⟩ ↦ ?_
  have hsingle : ∀ (j : J) (y : A j),
      OrthogonalSum.single K j y ∈ NonUnitalAlgebra.adjoin K (orthogonalSumAxes X) := fun j y ↦
    (hA j).induction
      (motive := fun w ↦
        OrthogonalSum.single K j w ∈ NonUnitalAlgebra.adjoin K (orthogonalSumAxes X))
      (fun a haX ↦ NonUnitalAlgebra.subset_adjoin K <| mem_orthogonalSumAxes_iff.mpr
        ⟨j, by simpa only [OrthogonalSum.toDFinsupp_single, DFinsupp.single_eq_same] using haX,
          fun i hij ↦ by rw [OrthogonalSum.toDFinsupp_single, DFinsupp.single_eq_of_ne hij]⟩)
      (by rw [map_zero]; exact zero_mem _) (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
      (fun _ _ h₁ h₂ ↦ by rw [map_mul]; exact mul_mem h₁ h₂)
      (fun r _ h₁ ↦ by rw [map_smul]; exact SMulMemClass.smul_mem r h₁) y
  induction fw using DFinsupp.induction with
  | h0 => exact zero_mem _
  | @ha j y fw' _ _ ih =>
    change OrthogonalSum.single K j y + ⟨fw'⟩ ∈ _; exact add_mem (hsingle j y) ih
/-- If `0 ∈ F.carrier` and `0 ∈ F.star 0 0`, then the orthogonal direct sum of any family of
$\mathcal{F}$-axial algebras `(A j, X j)` is an $\mathcal{F}$-axial algebra generated by
`orthogonalSumAxes X`. -/
theorem isAxialAlgebra_orthogonalSum_of_zero_mem {F : FusionLaw K} {X : ∀ j, Set (A j)}
    (hA : ∀ j, IsAxialAlgebra K F (X j)) (h0 : (0 : K) ∈ F.carrier) (h00 : (0 : K) ∈ F.star 0 0) :
    IsAxialAlgebra K F (orthogonalSumAxes X) := by
  classical
  let _ : IsScalarTower K (OrthogonalSum J A) (OrthogonalSum J A) := isScalarTower_of_comm
  refine isAxialAlgebra_iff.mpr ⟨?_, adjoin_orthogonalSumAxes_eq_top hA⟩
  rw [orthogonalSumAxes_eq_iUnion_single (K := K)]
  rintro a ha; rcases Set.mem_iUnion.mp ha with ⟨j, y, hyX, rfl⟩
  exact isAxis_single_of_zero_mem h0 h00 j ((hA j).isAxis hyX)
/-- If `0 ∈ F.carrier` and `0 ∈ F.star 0 0`, then the orthogonal direct sum of any family of
primitive $\mathcal{F}$-axial algebras `(A j, X j)` is a primitive $\mathcal{F}$-axial algebra
generated by `orthogonalSumAxes X`. -/
theorem isPrimitiveAxialAlgebra_orthogonalSum_of_zero_mem {F : FusionLaw K} {X : ∀ j, Set (A j)}
    (hA : ∀ j, IsPrimitiveAxialAlgebra K F (X j)) (h0 : (0 : K) ∈ F.carrier)
    (h00 : (0 : K) ∈ F.star 0 0) : IsPrimitiveAxialAlgebra K F (orthogonalSumAxes X) := by
  classical
  let _ : IsScalarTower K (OrthogonalSum J A) (OrthogonalSum J A) := isScalarTower_of_comm
  refine isPrimitiveAxialAlgebra_iff.mpr
    ⟨?_, adjoin_orthogonalSumAxes_eq_top fun j ↦ (hA j).isAxialAlgebra⟩
  rw [orthogonalSumAxes_eq_iUnion_single (K := K)]
  rintro a ha; rcases Set.mem_iUnion.mp ha with ⟨j, y, hyX, rfl⟩
  exact isPrimitiveAxis_single_of_zero_mem h0 h00 j ((hA j).isPrimitiveAxis hyX)
private lemma exists_mem_of_isAxialAlgebra_of_nontrivial {B : Type*} [NonUnitalNonAssocCommRing B]
    [Module K B] [SMulCommClass K B B] [Nontrivial B] {F : FusionLaw K} {Y : Set B}
    (hBY : IsAxialAlgebra K F Y) : ∃ a : B, a ∈ Y := by
  by_contra hemp; push Not at hemp; obtain ⟨u, hu0⟩ := exists_ne (0 : B)
  exact hu0 <| hBY.induction (motive := fun w ↦ w = 0) (fun a ha ↦ (hemp a ha).elim) rfl
    (fun _ _ h₁ h₂ ↦ by rw [h₁, h₂, add_zero]) (fun _ _ h₁ _ ↦ by rw [h₁, zero_mul])
    (fun _ _ h₁ ↦ by rw [h₁, smul_zero]) u
/-- Sharp form of Lemma 2.12: if `(A j, X j)` are $\mathcal{F}$-axial algebras and at least
two distinct summands `j₁ ≠ j₂` are nontrivial, then `(OrthogonalSum J A, orthogonalSumAxes X)` is
an $\mathcal{F}$-axial algebra if and only if `0 ∈ F.carrier` and `0 ∈ F.star 0 0`. -/
theorem isAxialAlgebra_orthogonalSum_iff_of_exists_nontrivial {F : FusionLaw K}
    {X : ∀ j, Set (A j)} (hA : ∀ j, IsAxialAlgebra K F (X j))
    (hnt : ∃ j₁ j₂ : J, j₁ ≠ j₂ ∧ Nontrivial (A j₁) ∧ Nontrivial (A j₂)) :
    IsAxialAlgebra K F (orthogonalSumAxes X) ↔ (0 : K) ∈ F.carrier ∧ (0 : K) ∈ F.star 0 0 := by
  refine ⟨fun hSum ↦ ?_, fun ⟨h0, h00⟩ ↦ isAxialAlgebra_orthogonalSum_of_zero_mem hA h0 h00⟩
  classical
  obtain ⟨j₁, j₂, hj, hj₁, hj₂⟩ := hnt
  let _ : Nontrivial (A j₁) := hj₁
  let _ : Nontrivial (A j₂) := hj₂
  obtain ⟨x₁, hx₁⟩ := exists_mem_of_isAxialAlgebra_of_nontrivial (hA j₁)
  obtain ⟨x₂, hx₂⟩ := exists_mem_of_isAxialAlgebra_of_nontrivial (hA j₂)
  set a := OrthogonalSum.single K j₁ x₁; set b := OrthogonalSum.single K j₂ x₂
  have ha_mem : a ∈ orthogonalSumAxes X := by
    rw [orthogonalSumAxes_eq_iUnion_single (K := K)]; exact Set.mem_iUnion.mpr ⟨j₁, x₁, hx₁, rfl⟩
  have hb0 : b ≠ 0 := fun h ↦ ((hA j₂).isAxis hx₂).ne_zero
    (OrthogonalSum.single_injective j₂ (h.trans (map_zero _).symm))
  have hb_eig : b ∈ eigenspace K a 0 := by
    rw [mem_eigenspace_iff, zero_smul]; exact OrthogonalSum.single_mul_single_of_ne hj x₁ x₂
  have hb_idem : b * b = b := by
    rw [OrthogonalSum.single_mul_single_same, ((hA j₂).isAxis hx₂).mul_self]
  exact zero_mem_and_zero_mem_star_of_idempotent_eigenspace_zero
    (hSum.isAxis ha_mem) hb0 hb_eig hb_idem
/-- For an index type `J` with at least two elements and nontrivial $\mathcal{F}$-axial algebras
`(A j, X j)`, `(OrthogonalSum J A, orthogonalSumAxes X)` is an $\mathcal{F}$-axial algebra if and
only if `0 ∈ F.carrier` and `0 ∈ F.star 0 0`. -/
theorem isAxialAlgebra_orthogonalSum_iff [Nontrivial J] [∀ j, Nontrivial (A j)] {F : FusionLaw K}
    {X : ∀ j, Set (A j)} (hA : ∀ j, IsAxialAlgebra K F (X j)) :
    IsAxialAlgebra K F (orthogonalSumAxes X) ↔ (0 : K) ∈ F.carrier ∧ (0 : K) ∈ F.star 0 0 :=
  isAxialAlgebra_orthogonalSum_iff_of_exists_nontrivial hA <| by
    obtain ⟨j₁, j₂, hj⟩ := exists_pair_ne J
    exact ⟨j₁, j₂, hj, inferInstance, inferInstance⟩
/-- Sharp form of Lemma 2.12 for primitive axial algebras: if `(A j, X j)` are primitive
$\mathcal{F}$-axial algebras and at least two distinct summands `j₁ ≠ j₂` are nontrivial, then
`(OrthogonalSum J A, orthogonalSumAxes X)` is a primitive $\mathcal{F}$-axial algebra if and only
if `0 ∈ F.carrier` and `0 ∈ F.star 0 0`. -/
theorem isPrimitiveAxialAlgebra_orthogonalSum_iff_of_exists_nontrivial {F : FusionLaw K}
    {X : ∀ j, Set (A j)} (hA : ∀ j, IsPrimitiveAxialAlgebra K F (X j))
    (hnt : ∃ j₁ j₂ : J, j₁ ≠ j₂ ∧ Nontrivial (A j₁) ∧ Nontrivial (A j₂)) :
    IsPrimitiveAxialAlgebra K F (orthogonalSumAxes X) ↔
      (0 : K) ∈ F.carrier ∧ (0 : K) ∈ F.star 0 0 :=
  ⟨fun hSum ↦
      (isAxialAlgebra_orthogonalSum_iff_of_exists_nontrivial (fun j ↦ (hA j).isAxialAlgebra) hnt).mp
        hSum.isAxialAlgebra,
    fun ⟨h0, h00⟩ ↦ isPrimitiveAxialAlgebra_orthogonalSum_of_zero_mem hA h0 h00⟩
/-- For an index type `J` with at least two elements and nontrivial primitive $\mathcal{F}$-axial
algebras `(A j, X j)`, `(OrthogonalSum J A, orthogonalSumAxes X)` is a primitive $\mathcal{F}$-axial
algebra if and only if `0 ∈ F.carrier` and `0 ∈ F.star 0 0`. -/
theorem isPrimitiveAxialAlgebra_orthogonalSum_iff [Nontrivial J] [∀ j, Nontrivial (A j)]
    {F : FusionLaw K} {X : ∀ j, Set (A j)} (hA : ∀ j, IsPrimitiveAxialAlgebra K F (X j)) :
    IsPrimitiveAxialAlgebra K F (orthogonalSumAxes X) ↔
      (0 : K) ∈ F.carrier ∧ (0 : K) ∈ F.star 0 0 :=
  ⟨fun hSum ↦ (isAxialAlgebra_orthogonalSum_iff fun j ↦ (hA j).isAxialAlgebra).mp
      hSum.isAxialAlgebra,
    fun ⟨h0, h00⟩ ↦ isPrimitiveAxialAlgebra_orthogonalSum_of_zero_mem hA h0 h00⟩
end DirectSum

/-- If a nontrivial primitive $\mathcal{F}$-axial algebra `A` not isomorphic to the base field `K`
admits a left multiplicative identity element `e`, then `0 ∈ F.carrier` and `0 ∈ F.star 0 0`. -/
theorem zero_mem_and_zero_mem_star_of_exists_left_id {K A : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A] [Nontrivial A]
    {F : FusionLaw K} {X : Set A} (hAX : IsPrimitiveAxialAlgebra K F X)
    (hnotIso : IsEmpty (A ≃ₙₐ[K] K)) (he : ∃ e : A, ∀ x : A, e * x = x) :
    (0 : K) ∈ F.carrier ∧ (0 : K) ∈ F.star 0 0 := by
  let _ : IsScalarTower K A A := isScalarTower_of_comm
  obtain ⟨e, he⟩ := he
  obtain ⟨a, haX⟩ := exists_mem_of_isAxialAlgebra_of_nontrivial hAX.isAxialAlgebra
  have ha := hAX.isPrimitiveAxis haX
  rcases eq_or_ne e a with rfl | hea
  · have hspan : ∀ x : A, axisProj ha x • e = x := fun x ↦ by
      have hx1 : x ∈ eigenspace K e 1 := (mem_eigenspace_iff K).mpr (by rw [he x, one_smul])
      rw [ha.eigenspace_one, Submodule.mem_span_singleton] at hx1; rcases hx1 with ⟨r, rfl⟩
      rw [map_smul, axisProj_self, smul_eq_mul, mul_one]
    let φ : A ≃ₙₐ[K] K :=
      { toFun := axisProj ha, invFun := fun r ↦ r • e, left_inv := hspan
        right_inv := fun r ↦ by rw [map_smul, axisProj_self, smul_eq_mul, mul_one]
        map_add' := map_add (axisProj ha), map_smul' := map_smul (axisProj ha)
        map_mul' := fun x y ↦ by
          nth_rw 1 [← hspan x, ← hspan y]
          rw [smul_mul_assoc, mul_smul_comm, ha.mul_self, smul_smul, map_smul, axisProj_self,
            smul_eq_mul, mul_one] }
    exact (hnotIso.false φ).elim
  · set b := e - a
    have hab0 : a * b = 0 := by rw [mul_sub, mul_comm a e, he a, ha.mul_self, sub_self]
    exact zero_mem_and_zero_mem_star_of_idempotent_eigenspace_zero ha.isAxis (sub_ne_zero.mpr hea)
      ((mem_eigenspace_iff K).mpr (by rw [hab0, zero_smul]))
      (by change (e - a) * b = b; rw [sub_mul, he b, hab0, sub_zero])
end OrthogonalSumTheorems

/-! ### 5. Blocks, decomposability, domination, and projection graphs -/

section BlocksExplicitK
variable (K : Type*) {A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A]
/-- The block $I_a$ of `A` corresponding to `a : A`: the two-sided ideal generated by `a`. -/
def axialBlock (a : A) : NonAssocAlgebra.Ideal K A := NonAssocAlgebra.Ideal.span K {a}
/-- Unfolding characterization of `Papers.arxiv_2602_11984.axialBlock`. -/
theorem axialBlock_def (a : A) : axialBlock K a = NonAssocAlgebra.Ideal.span K {a} := by rfl
/-- An element `a` dominates `b` when $I_b \subseteq I_a$. -/
def AxisDominates (a b : A) : Prop := axialBlock K b ≤ axialBlock K a
/-- Unfolding characterization of `Papers.arxiv_2602_11984.AxisDominates`. -/
theorem axisDominates_def (a b : A) : AxisDominates K a b = (axialBlock K b ≤ axialBlock K a) := by
  rfl
/-- Axis domination is reflexive. -/
theorem AxisDominates.refl (a : A) : AxisDominates K a a := by rw [axisDominates_def]
/-- Two elements `a` and `b` are block-equivalent when $I_a = I_b$. -/
def AxisEquivalent (a b : A) : Prop := axialBlock K a = axialBlock K b
/-- Unfolding characterization of `Papers.arxiv_2602_11984.AxisEquivalent`. -/
theorem axisEquivalent_def (a b : A) :
    AxisEquivalent K a b = (axialBlock K a = axialBlock K b) := by rfl
/-- Axis equivalence is reflexive. -/
theorem AxisEquivalent.refl (a : A) : AxisEquivalent K a a := by rw [axisEquivalent_def]
end BlocksExplicitK

section BlocksImplicitK
variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A]
/-- Every element `a : A` belongs to its own block `axialBlock K a`. -/
@[simp, grind .] theorem self_mem_axialBlock (a : A) : a ∈ axialBlock K a := by
  rw [axialBlock_def]; exact NonAssocAlgebra.Ideal.subset_span (Set.mem_singleton a)
@[simp, grind =] theorem axialBlock_le_iff {a : A} {I : NonAssocAlgebra.Ideal K A} :
    axialBlock K a ≤ I ↔ a ∈ I := by
  rw [axialBlock_def, NonAssocAlgebra.Ideal.span_le, Set.singleton_subset_iff]; rfl
@[simp, grind =] theorem axisDominates_iff {a b : A} :
    AxisDominates K a b ↔ axialBlock K b ≤ axialBlock K a := by rw [axisDominates_def]
/-- Characterization of axis domination via membership `b ∈ axialBlock K a`. -/
theorem axisDominates_iff_mem {a b : A} : AxisDominates K a b ↔ b ∈ axialBlock K a := by
  rw [axisDominates_iff, axialBlock_le_iff]
/-- Axis domination is transitive. -/
@[trans] theorem AxisDominates.trans {a b c : A} (hab : AxisDominates K a b)
    (hbc : AxisDominates K b c) : AxisDominates K a c := by
  rw [axisDominates_iff] at hab hbc ⊢; exact le_trans hbc hab
@[simp, grind =] theorem axisEquivalent_iff {a b : A} :
    AxisEquivalent K a b ↔ axialBlock K a = axialBlock K b := by rw [axisEquivalent_def]
/-- Two axes are equivalent if and only if each dominates the other. -/
theorem axisEquivalent_iff_dominates {a b : A} :
    AxisEquivalent K a b ↔ AxisDominates K a b ∧ AxisDominates K b a := by
  rw [axisEquivalent_iff, axisDominates_iff, axisDominates_iff, le_antisymm_iff, and_comm]
/-- Axis equivalence is symmetric. -/
@[symm] theorem AxisEquivalent.symm {a b : A} (h : AxisEquivalent K a b) :
    AxisEquivalent K b a := by rw [axisEquivalent_iff] at h ⊢; exact Eq.symm h
/-- Axis equivalence is transitive. -/
@[trans] theorem AxisEquivalent.trans {a b c : A} (hab : AxisEquivalent K a b)
    (hbc : AxisEquivalent K b c) : AxisEquivalent K a c := by
  rw [axisEquivalent_iff] at hab hbc ⊢; exact Eq.trans hab hbc
end BlocksImplicitK

section BlockClasses
variable (K : Type*) {A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A]
/-- The setoid on `X : Set A` induced by mutual block domination (`AxisEquivalent K`). -/
def axisEquivSetoid (X : Set A) : Setoid X where
  r (x y : X) := AxisEquivalent K (x : A) (y : A)
  iseqv := ⟨fun x ↦ AxisEquivalent.refl K (x : A), fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
/-- Relation characterization of `Papers.arxiv_2602_11984.axisEquivSetoid`. -/
theorem axisEquivSetoid_rel_iff {X : Set A} {x y : X} :
    (axisEquivSetoid K X).r x y ↔ AxisEquivalent K (x : A) (y : A) := by rfl
/-- Well-defined block ideal `I_c` associated to an equivalence class `c` of axes in `X`. -/
def blockOfClass (X : Set A) : Quotient (axisEquivSetoid K X) → NonAssocAlgebra.Ideal K A :=
  Quotient.lift (fun x : X ↦ axialBlock K (x : A)) fun _ _ h ↦
    axisEquivalent_iff.mp ((axisEquivSetoid_rel_iff K).mp h)
/-- Unfolding characterization of `Papers.arxiv_2602_11984.blockOfClass`. -/
theorem blockOfClass_def (X : Set A) :
    blockOfClass K X =
      Quotient.lift (fun x : X ↦ axialBlock K (x : A))
        (fun _ _ h ↦ axisEquivalent_iff.mp ((axisEquivSetoid_rel_iff K).mp h)) := by rfl
end BlockClasses

section BlockClassesImplicit
variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A]
@[simp, grind =] theorem blockOfClass_mk {X : Set A} (x : X) :
    blockOfClass K X (Quotient.mk (axisEquivSetoid K X) x) = axialBlock K (x : A) := by
  rw [blockOfClass_def]; rfl
end BlockClassesImplicit

section BlockDecompositionAndIndecomposability
variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
/-- Every $\mathcal{F}$-axial algebra `(A, X)` equals the supremum `⨆ a ∈ X, axialBlock K a` of the
blocks of its generating axes. -/
theorem biSup_axialBlock_eq_top {F : FusionLaw K} {X : Set A} (hAX : IsAxialAlgebra K F X) :
    (⨆ a ∈ X, axialBlock K a) = ⊤ := by
  let J := ⨆ a ∈ X, axialBlock K a
  rw [eq_top_iff]; intro u _
  exact hAX.induction (motive := fun w ↦ w ∈ J)
    (fun a ha ↦ (le_iSup₂ (f := fun b (_ : b ∈ X) ↦ axialBlock K b) a ha) (self_mem_axialBlock a))
    J.zero_mem (fun _ _ hx hy ↦ J.add_mem hx hy) (fun _ y hx _ ↦ J.mul_mem_right hx y)
    (fun r _ hx ↦ J.smul_mem r hx) u
/-- Every $\mathcal{F}$-axial algebra `(A, X)` equals the supremum of the distinct block ideals
indexed by `AxisEquivalent`-classes in `X`. -/
theorem biSup_blockOfClass_eq_top {F : FusionLaw K} {X : Set A} (hAX : IsAxialAlgebra K F X) :
    (⨆ c, blockOfClass K X c) = ⊤ := by
  rw [eq_top_iff, ← biSup_axialBlock_eq_top hAX]
  refine iSup₂_le fun a ha ↦ ?_
  simpa only [blockOfClass_mk] using
    le_iSup (blockOfClass K X) (Quotient.mk (axisEquivSetoid K X) ⟨a, ha⟩)
/-- If an $\mathcal{F}$-axial algebra `(A, X)` is indecomposable, then `A = axialBlock K a` for
some generating axis `a ∈ X`. -/
theorem exists_axialBlock_eq_top_of_isIndecomposable {F : FusionLaw K} {X : Set A}
    (hAX : IsAxialAlgebra K F X) (hind : IsIndecomposable K A) :
    ∃ a ∈ X, axialBlock K a = ⊤ := by
  by_contra hall; push Not at hall
  have hle : (⨆ a ∈ X, axialBlock K a) ≤ ⨆ (I : NonAssocAlgebra.Ideal K A) (_ : I < ⊤), I :=
    iSup₂_le fun a ha ↦ le_iSup₂_of_le (axialBlock K a) (lt_top_iff_ne_top.mpr (hall a ha)) le_rfl
  rw [biSup_axialBlock_eq_top hAX, top_le_iff] at hle
  exact (isIndecomposable_iff K A).mp hind hle
/-- If `A` equals the block `axialBlock K a` of a single primitive $\mathcal{F}$-axis `a`, then `A`
is indecomposable. -/
theorem isIndecomposable_of_axialBlock_eq_top {F : FusionLaw K} {a : A}
    (ha : IsPrimitiveAxis F a) (htop : axialBlock K a = ⊤) : IsIndecomposable K A := by
  rw [isIndecomposable_iff]; intro hsum
  obtain ⟨I, haI⟩ := exists_mem_of_iSup_eq_top ha hsum
  obtain ⟨hlt, haI'⟩ := (mem_iSup_ideal_iff_of_isPrimitiveAxis ha _).mp haI
  exact hlt.ne (top_le_iff.mp (htop ▸ axialBlock_le_iff.mpr haI'))
/-- A primitive $\mathcal{F}$-axial algebra `(A, X)` is indecomposable if and only if
`axialBlock K a = ⊤` for some generating axis `a ∈ X`. -/
theorem isIndecomposable_iff_exists_axialBlock_eq_top {F : FusionLaw K} {X : Set A}
    (hAX : IsPrimitiveAxialAlgebra K F X) :
    IsIndecomposable K A ↔ ∃ a ∈ X, axialBlock K a = ⊤ :=
  ⟨exists_axialBlock_eq_top_of_isIndecomposable hAX.isAxialAlgebra,
    fun ⟨_, ha, htop⟩ ↦ isIndecomposable_of_axialBlock_eq_top (hAX.isPrimitiveAxis ha) htop⟩
end BlockDecompositionAndIndecomposability

section ProjectionAndNonOrthogonalityGraphs
section NonOrthogonalityBasic
variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A]
/-- The non-orthogonality simple graph on `X : Set A` with respect to a Frobenius form `B`, having
an undirected edge between distinct vertices `a, b ∈ X` whenever `B a b ≠ 0`. -/
def nonOrthogonalityGraph (X : Set A) {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B) :
    SimpleGraph X where
  Adj (a b : X) := (a : A) ≠ (b : A) ∧ B (a : A) (b : A) ≠ 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [hB.isSymm.eq]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
/-- Unfolding characterization of `Papers.arxiv_2602_11984.nonOrthogonalityGraph`. -/
theorem nonOrthogonalityGraph_def (X : Set A) {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) :
    nonOrthogonalityGraph X hB =
      { Adj := fun a b ↦ (a : A) ≠ (b : A) ∧ B (a : A) (b : A) ≠ 0
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [hB.isSymm.eq]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl
@[simp, grind =] theorem nonOrthogonalityGraph_adj_iff {X : Set A} {B : LinearMap.BilinForm K A}
    (hB : IsFrobeniusForm B) {a b : X} :
    (nonOrthogonalityGraph X hB).Adj a b ↔ (a : A) ≠ (b : A) ∧ B (a : A) (b : A) ≠ 0 := by rfl
end NonOrthogonalityBasic

section ProjectionDigraph
variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
/-- The projection digraph on a set `X` of primitive $\mathcal{F}$-axes, with a directed arc from
`a` to `b` when `a ≠ b` and the $1$-eigenspace projection of `a` onto $A_1(b)$ is nonzero. -/
def projectionDigraph {F : FusionLaw K} {X : Set A} (hX : ∀ a ∈ X, IsPrimitiveAxis F a) :
    Digraph X where
  Adj a b := (a : A) ≠ (b : A) ∧ eigenProj (hX b b.2).isAxis 1 (a : A) ≠ 0
/-- Unfolding characterization of `Papers.arxiv_2602_11984.projectionDigraph`. -/
theorem projectionDigraph_def {F : FusionLaw K} {X : Set A} (hX : ∀ a ∈ X, IsPrimitiveAxis F a) :
    projectionDigraph hX =
      ⟨fun a b ↦ (a : A) ≠ (b : A) ∧ eigenProj (hX b b.2).isAxis 1 (a : A) ≠ 0⟩ := by rfl
@[simp, grind =] theorem projectionDigraph_adj_iff {F : FusionLaw K} {X : Set A}
    (hX : ∀ a ∈ X, IsPrimitiveAxis F a) {a b : X} :
    (projectionDigraph hX).Adj a b ↔
      (a : A) ≠ (b : A) ∧ eigenProj (hX b b.2).isAxis 1 (a : A) ≠ 0 := by rfl
/-- Characterization of arcs in `projectionDigraph hX` via nonvanishing of `axisProj`. -/
theorem projectionDigraph_adj_iff_axisProj_ne_zero {F : FusionLaw K} {X : Set A}
    (hX : ∀ a ∈ X, IsPrimitiveAxis F a) {a b : X} :
    (projectionDigraph hX).Adj a b ↔
      (a : A) ≠ (b : A) ∧ axisProj (hX b b.2) (a : A) ≠ 0 := by
  rw [projectionDigraph_adj_iff, eigenProj_one_eq_axisProj_smul (hX b b.2) (a : A),
    smul_ne_zero_iff]
  exact and_congr_right' (and_iff_left (hX b b.2).ne_zero)
/-- Every directed arc `a → b` in `projectionDigraph hX` implies that `a` dominates `b`. -/
theorem axisDominates_of_projectionDigraph_adj {F : FusionLaw K} {X : Set A}
    {hX : ∀ a ∈ X, IsPrimitiveAxis F a} {a b : X} (hadj : (projectionDigraph hX).Adj a b) :
    AxisDominates K (a : A) (b : A) := by
  rw [axisDominates_iff_mem]; by_contra hb_notMem
  exact ((projectionDigraph_adj_iff_axisProj_ne_zero hX).mp hadj).2
    (axisProj_eq_zero_of_notMem_ideal (hX b b.2) hb_notMem (self_mem_axialBlock (a : A)))
/-- Every axis `a ∈ X` dominates all axes `b ∈ X` reachable from `a` via directed paths in
`projectionDigraph hX`. -/
theorem axisDominates_of_reflTransGen_projectionDigraph {F : FusionLaw K} {X : Set A}
    {hX : ∀ a ∈ X, IsPrimitiveAxis F a} {a b : X}
    (hpath : Relation.ReflTransGen (projectionDigraph hX).Adj a b) :
    AxisDominates K (a : A) (b : A) := by
  induction hpath with
  | refl => exact AxisDominates.refl K (a : A)
  | tail _ hadj ih => exact ih.trans (axisDominates_of_projectionDigraph_adj hadj)
/-- Two axes `a, b ∈ X` connected by a walk of bidirectional edges in
`(projectionDigraph hX).toSimpleGraphStrict` are block-equivalent (`AxisEquivalent`). -/
theorem axisEquivalent_of_reachable_toSimpleGraphStrict {F : FusionLaw K} {X : Set A}
    {hX : ∀ a ∈ X, IsPrimitiveAxis F a} {a b : X}
    (hreach : (projectionDigraph hX).toSimpleGraphStrict.Reachable a b) :
    AxisEquivalent K (a : A) (b : A) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
  induction hreach with
  | refl => exact AxisEquivalent.refl K (a : A)
  | tail _ hadj ih =>
    exact ih.trans <| axisEquivalent_iff_dominates.mpr
      ⟨axisDominates_of_projectionDigraph_adj hadj.2.1,
        axisDominates_of_projectionDigraph_adj hadj.2.2⟩
/-- When all axes in `X` are non-singular under a Frobenius form `B` (`∀ a ∈ X, B a a ≠ 0`), an
arc from `a` to `b` exists in `projectionDigraph hX` if and only if `a` and `b` are adjacent in
`nonOrthogonalityGraph X hB`. -/
theorem projectionDigraph_adj_iff_nonOrthogonalityGraph_adj {F : FusionLaw K} {X : Set A}
    (hX : ∀ a ∈ X, IsPrimitiveAxis F a) {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    (hns : ∀ a ∈ X, B a a ≠ 0) {a b : X} :
    (projectionDigraph hX).Adj a b ↔ (nonOrthogonalityGraph X hB).Adj a b := by
  rw [projectionDigraph_adj_iff_axisProj_ne_zero, nonOrthogonalityGraph_adj_iff,
    hB.isSymm.eq (a : A) (b : A), frobenius_axis_apply hB (hX b b.2) (a : A), mul_ne_zero_iff]
  exact and_congr_right' (and_iff_left (hns b b.2)).symm
/-- When all axes in `X` are non-singular under a Frobenius form `B`, the bidirectional-edge graph
`(projectionDigraph hX).toSimpleGraphStrict` coincides with `nonOrthogonalityGraph X hB`. -/
theorem toSimpleGraphStrict_projectionDigraph_eq_nonOrthogonalityGraph {F : FusionLaw K} {X : Set A}
    (hX : ∀ a ∈ X, IsPrimitiveAxis F a) {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    (hns : ∀ a ∈ X, B a a ≠ 0) :
    (projectionDigraph hX).toSimpleGraphStrict = nonOrthogonalityGraph X hB := by
  ext a b
  change (a ≠ b ∧ (projectionDigraph hX).Adj a b ∧ (projectionDigraph hX).Adj b a) ↔
    (nonOrthogonalityGraph X hB).Adj a b
  rw [projectionDigraph_adj_iff_nonOrthogonalityGraph_adj hX hB hns,
    projectionDigraph_adj_iff_nonOrthogonalityGraph_adj hX hB hns,
    (nonOrthogonalityGraph X hB).adj_comm (u := b) (v := a)]
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨Subtype.coe_ne_coe.mp h.1, h, h⟩⟩
/-- When all axes in `X` are non-singular under a Frobenius form `B`, any two axes reachable from
one another in `nonOrthogonalityGraph X hB` are block-equivalent. -/
theorem axisEquivalent_of_reachable_nonOrthogonalityGraph {F : FusionLaw K} {X : Set A}
    (hX : ∀ a ∈ X, IsPrimitiveAxis F a) {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    (hns : ∀ a ∈ X, B a a ≠ 0) {a b : X} (hreach : (nonOrthogonalityGraph X hB).Reachable a b) :
    AxisEquivalent K (a : A) (b : A) := by
  rw [← toSimpleGraphStrict_projectionDigraph_eq_nonOrthogonalityGraph hX hB hns] at hreach
  exact axisEquivalent_of_reachable_toSimpleGraphStrict hreach
/-- When all axes in `X` are non-singular under a Frobenius form `B`, all axes in the same
connected component of `nonOrthogonalityGraph X hB` are block-equivalent. -/
theorem axisEquivalent_of_connectedComponent_eq {F : FusionLaw K} {X : Set A}
    (hX : ∀ a ∈ X, IsPrimitiveAxis F a) {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    (hns : ∀ a ∈ X, B a a ≠ 0) {a b : X}
    (hcomp : (nonOrthogonalityGraph X hB).connectedComponentMk a =
      (nonOrthogonalityGraph X hB).connectedComponentMk b) :
    AxisEquivalent K (a : A) (b : A) :=
  axisEquivalent_of_reachable_nonOrthogonalityGraph hX hB hns
    (SimpleGraph.ConnectedComponent.eq.mp hcomp)
end ProjectionDigraph
end ProjectionAndNonOrthogonalityGraphs

/-! ### 6. Inclusion of the axial radical into the Jacobson radical -/

section JacobsonRadical
variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
/-- In any primitive $\mathcal{F}$-axial algebra `(A, X)`, the axial radical `axialRadical K X` is
contained in the Jacobson radical `jacobsonRadical K A`. -/
theorem axialRadical_le_jacobsonRadical {F : FusionLaw K} {X : Set A}
    (hAX : IsPrimitiveAxialAlgebra K F X) : axialRadical K X ≤ jacobsonRadical K A := by
  rw [le_jacobsonRadical_iff]; intro I hI; by_contra hnot
  have hlt : I < axialRadical K X ⊔ I :=
    lt_of_le_of_ne le_sup_right fun hEq ↦ hnot (le_sup_left.trans hEq.symm.le)
  have hsup_top : (⨆ b : Bool, cond b (axialRadical K X) I) = ⊤ := by
    rw [iSup_bool_eq]
    exact ((NonAssocAlgebra.Ideal.isMaximal_iff I).mp hI).2 (axialRadical K X ⊔ I) hlt
  have hXI : ∀ a ∈ X, a ∈ I := fun a haX ↦ by
    obtain ⟨b, hb⟩ := exists_mem_of_iSup_eq_top (hAX.isPrimitiveAxis haX) hsup_top
    cases b
    · exact hb
    · exact (notMem_axialRadical_of_mem (fun _ hx ↦ hAX.isPrimitiveAxis hx) haX hb).elim
  have hItop : I = ⊤ := top_le_iff.mp <| by
    rw [← biSup_axialBlock_eq_top hAX.isAxialAlgebra]
    exact iSup₂_le fun a ha ↦ axialBlock_le_iff.mpr (hXI a ha)
  exact hI.ne_top hItop
end JacobsonRadical

end Papers.arxiv_2602_11984
