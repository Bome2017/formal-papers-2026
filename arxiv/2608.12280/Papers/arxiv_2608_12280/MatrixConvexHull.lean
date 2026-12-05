module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Liehr, Mitchell A. Taylor, Peiyang
   Yu, "Grothendieck's theorem for Bessel sequences", arXiv:2608.12280,
   https://arxiv.org/abs/2608.12280v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.PosSemidefProjection
public import PaperLib.Geometry.Convex.SupportFunction
public import TauCeti.Analysis.InnerProductSpace.PointSpectrum
public import TauCeti.LinearAlgebra.Matrix.Realify

import PaperLib.Geometry.Convex.Plank.BallProdromou
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.Realify

/-!
# Rank-One Convex Hull Representations of Contractive Positive Semidefinite Matrices

This module formalizes the convex-geometric and spectral-theoretic core of Section 2 of
Lukas Liehr, Mitchell A. Taylor, and Peiyang Yu, *Grothendieck's theorem for Bessel sequences*
(`arXiv:2608.12280v1`): every symmetric real matrix $G$ satisfying $0 \le G \le I$ lies in the
convex hull of hypercube rank-one outer products $\{x x^{\mathsf{T}} : x \in [-1, 1]^N\}$, and
every Hermitian matrix $G$ satisfying $0 \le G \le I$ lies in the real convex hull of unit-disk
rank-one outer products $\{\zeta \zeta^* : \zeta \in \mathbb{D}^N\}$.

## Main declarations

- **Directional support maximum and inclusion criterion**
  (`Papers.arxiv_2608_12280.InnerProductSpace`): `supportMax`, `supportMax_def`,
  `inner_le_supportMax`, `isGreatest_image_inner_supportMax`, `exists_mem_inner_eq_supportMax`,
  `supportMax_le_iff`, `supportMax_coe_convexBody`, `supportMax_convexHull`,
  `subset_of_forall_supportMax_le_of_completeSpace`, `subset_of_forall_supportMax_le`.
- **Positive spectral subspace and orthogonal projector**
  (`Papers.arxiv_2608_12280.Matrix`): `posEigenSubspace`, `posEigenSubspace_def`,
  `posEigenSubspace_eq_pointSpectralSubspace`, `posEigenProjMatrix`, `posEigenProjMatrix_def`,
  `posEigenProjMatrix_eq_cfc`, `toEuclideanLin_posEigenProjMatrix`,
  `isHermitian_posEigenProjMatrix`, `isSymm_posEigenProjMatrix`, `posSemidef_posEigenProjMatrix`,
  `posSemidef_one_sub_posEigenProjMatrix`, `mul_posEigenProjMatrix`,
  `posSemidefPart_mul_posEigenProjMatrix`, `neg_posSemidefPart_mul_posEigenProjMatrix_eq_zero`,
  `trace_mul_posEigenProjMatrix`, `trace_mul_le_trace_posSemidefPart`,
  `posEigenSubspace_invariant`, `trace_restrict_posEigenSubspace`.
- **Real symmetric rank-one convex hull** (`Papers.arxiv_2608_12280.Matrix`):
  `convex_setOf_isSymm_posSemidef_le_one`, `isCompact_setOf_isSymm_posSemidef_le_one`,
  `isCompact_vecMulVec_Icc`, `isCompact_convexHull_vecMulVec_Icc`,
  `supportMax_setOf_isSymm_posSemidef_le_one`, `exists_vec_mem_Icc_trace_posSemidefPart_le`,
  `mem_convexHull_vecMulVec_Icc_of_isSymm_posSemidef_le_one`,
  `real_loewner_unitInterval_subset_convexHull`,
  `exists_mem_convexHull_vecMulVec_Icc_not_le_one_fin_two`.
- **Complex Hermitian and `RCLike` rank-one convex hull**
  (`Papers.arxiv_2608_12280.Matrix`): `realifyRetractLinearMap`,
  `realifyRetractLinearMap_def`, `realifyRetractLinearMap_apply`,
  `realifyRetractLinearMap_realify`, `realifyRetractLinearMap_vecMulVec`,
  `mem_convexHull_vecMulVec_closedBall_of_posSemidef_le_one`,
  `mem_convexHull_vecMulVec_unitDisk_of_isHermitian_posSemidef_le_one`,
  `complex_loewner_unitInterval_subset_convexHull`.

## Source correspondence

Source paper: `paper.tex` (`arXiv:2608.12280v1`, Section 2).

- Section 2 spectral decomposition ($E(A)$, $P_{E(A)}$, $A_+$, $A_-$):
  `posEigenSubspace`, `posEigenProjMatrix`, `posSemidefPart_mul_posEigenProjMatrix`,
  `neg_posSemidefPart_mul_posEigenProjMatrix_eq_zero`, `trace_mul_posEigenProjMatrix`,
  `trace_mul_le_trace_posSemidefPart`, `trace_restrict_posEigenSubspace`.
- `\label{lem:support_functions}`: `supportMax`, `isGreatest_image_inner_supportMax`,
  `subset_of_forall_supportMax_le`, `subset_of_forall_supportMax_le_of_completeSpace`.
- `\label{prop:real_convex_hull}`: `mem_convexHull_vecMulVec_Icc_of_isSymm_posSemidef_le_one`,
  `real_loewner_unitInterval_subset_convexHull`,
  `exists_mem_convexHull_vecMulVec_Icc_not_le_one_fin_two`.
- `\label{cor:complex_convec_hull}`:
  `mem_convexHull_vecMulVec_closedBall_of_posSemidef_le_one`,
  `mem_convexHull_vecMulVec_unitDisk_of_isHermitian_posSemidef_le_one`,
  `complex_loewner_unitInterval_subset_convexHull`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Set
open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace Papers.arxiv_2608_12280

open _root_.InnerProductSpace _root_.Matrix

/-! ### 1. Directional Support Maximum and Compact Convex Inclusion -/

namespace InnerProductSpace

section SupportMax

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The directional support maximum $h_K(a) = \sup \{ \langle a, x \rangle \mid x \in K \}$ of a
subset `K` in a real inner product space `V`. When `K` is nonempty and compact, this supremum is
attained as a maximum on `K`. -/
def supportMax (K : Set V) (a : V) : ℝ := sSup ((fun x : V ↦ ⟪a, x⟫_ℝ) '' K)

/-- Definitional unfolding of `InnerProductSpace.supportMax`. -/
theorem supportMax_def (K : Set V) (a : V) :
    supportMax K a = sSup ((fun x : V ↦ ⟪a, x⟫_ℝ) '' K) := rfl

/-- Every point `x` of a compact set `K` satisfies `⟪a, x⟫_ℝ ≤ supportMax K a`. -/
theorem inner_le_supportMax {K : Set V} (hK_cpt : IsCompact K) {x : V} (hx : x ∈ K) (a : V) :
    ⟪a, x⟫_ℝ ≤ supportMax K a :=
  le_csSup (hK_cpt.image (continuous_const.inner continuous_id)).bddAbove ⟨x, hx, rfl⟩

/-- On a nonempty compact subset `K` of a real inner product space `V`, `supportMax K a` is the
greatest element of the image `{⟪a, x⟫_ℝ | x ∈ K}`. -/
theorem isGreatest_image_inner_supportMax {K : Set V} (hK_ne : K.Nonempty) (hK_cpt : IsCompact K)
    (a : V) : IsGreatest ((fun x : V ↦ ⟪a, x⟫_ℝ) '' K) (supportMax K a) := by
  have himg_cpt : IsCompact ((fun x : V ↦ ⟪a, x⟫_ℝ) '' K) :=
    hK_cpt.image (continuous_const.inner continuous_id)
  obtain ⟨y, hy_mem, hy_max⟩ := himg_cpt.exists_isMaxOn (hK_ne.image _) continuousOn_id
  have hy_eq : y = supportMax K a :=
    le_antisymm (le_csSup himg_cpt.bddAbove hy_mem) (csSup_le (hK_ne.image _) fun _ hz ↦ hy_max hz)
  refine ⟨hy_eq ▸ hy_mem, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact inner_le_supportMax hK_cpt hx a

/-- On a nonempty compact subset `K`, `supportMax K a` is attained at some point `x ∈ K`. -/
theorem exists_mem_inner_eq_supportMax {K : Set V} (hK_ne : K.Nonempty) (hK_cpt : IsCompact K)
    (a : V) : ∃ x ∈ K, ⟪a, x⟫_ℝ = supportMax K a :=
  (isGreatest_image_inner_supportMax hK_ne hK_cpt a).1

/-- For a nonempty compact subset `K`, `supportMax K a ≤ c` holds if and only if `⟪a, x⟫_ℝ ≤ c`
for every `x ∈ K`. -/
theorem supportMax_le_iff {K : Set V} (hK_ne : K.Nonempty) (hK_cpt : IsCompact K) {a : V}
    {c : ℝ} : supportMax K a ≤ c ↔ ∀ x ∈ K, ⟪a, x⟫_ℝ ≤ c := by
  refine ⟨fun hc x hx ↦ (inner_le_supportMax hK_cpt hx a).trans hc, fun hc ↦ ?_⟩
  obtain ⟨x, hx, hx_eq⟩ := exists_mem_inner_eq_supportMax hK_ne hK_cpt a
  exact hx_eq ▸ hc x hx

/-- On a bundled `ConvexBody V`, `supportMax` coincides with `ConvexBody.innerSupportFun`. -/
@[simp, grind =]
theorem supportMax_coe_convexBody (K : ConvexBody V) (a : V) :
    supportMax (K : Set V) a = K.innerSupportFun a :=
  le_antisymm
    ((supportMax_le_iff K.nonempty K.isCompact).mpr fun x hx ↦
      real_inner_comm x a ▸ K.inner_le_innerSupportFun a hx)
    (K.innerSupportFun_le_iff.mpr fun x hx ↦
      real_inner_comm a x ▸ inner_le_supportMax K.isCompact hx a)

/-- In a finite-dimensional real inner product space, taking the convex hull of a nonempty compact
set `S` preserves `supportMax` in every direction. -/
theorem supportMax_convexHull [FiniteDimensional ℝ V] {S : Set V} (hS_ne : S.Nonempty)
    (hS_cpt : IsCompact S) (a : V) : supportMax (convexHull ℝ S) a = supportMax S a := by
  have hconv_cpt : IsCompact (convexHull ℝ S) := hS_cpt.convexHull
  refine le_antisymm ((supportMax_le_iff hS_ne.convexHull hconv_cpt).mpr ?_)
    ((supportMax_le_iff hS_ne hS_cpt).mpr fun x hx ↦
      inner_le_supportMax hconv_cpt (subset_convexHull ℝ S hx) a)
  have hhalf_conv : Convex ℝ {x : V | ⟪a, x⟫_ℝ ≤ supportMax S a} := by
    intro x hx y hy u v hu hv huv
    rw [mem_ofPred_eq] at hx hy ⊢
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    linarith [mul_le_mul_of_nonneg_left hx hu, mul_le_mul_of_nonneg_left hy hv,
      show u * supportMax S a + v * supportMax S a = supportMax S a by
        rw [← add_mul, huv, one_mul]]
  exact fun x hx ↦ convexHull_min (fun y hy ↦ inner_le_supportMax hS_cpt hy a) hhalf_conv hx

/-- In a complete real inner product space `V`, if `K` and `L` are nonempty compact convex subsets
satisfying `supportMax K a ≤ supportMax L a` for every `a : V`, then `K ⊆ L`. -/
theorem subset_of_forall_supportMax_le_of_completeSpace [CompleteSpace V] {K L : Set V}
    (hK_ne : K.Nonempty) (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K)
    (hL_ne : L.Nonempty) (hL_cpt : IsCompact L) (hL_conv : Convex ℝ L)
    (h : ∀ a : V, supportMax K a ≤ supportMax L a) : K ⊆ L := by
  let K' : ConvexBody V := ⟨K, hK_conv, hK_cpt, hK_ne⟩
  let L' : ConvexBody V := ⟨L, hL_conv, hL_cpt, hL_ne⟩
  change (K' : Set V) ⊆ (L' : Set V)
  rw [ConvexBody.coe_subset_iff_forall_supportFun_le]
  intro f
  let a : V := (toDual ℝ V).symm f
  have hf : f = toDual ℝ V a := ((toDual ℝ V).apply_symm_apply f).symm
  rw [hf, ← K'.innerSupportFun_eq_supportFun_toDual, ← L'.innerSupportFun_eq_supportFun_toDual,
    ← supportMax_coe_convexBody, ← supportMax_coe_convexBody]
  exact h a

/-- Support-function characterization of inclusion in finite-dimensional real inner product spaces:
for nonempty compact convex sets `K, L ⊆ V`, if `supportMax K a ≤ supportMax L a` for every
direction `a : V`, then `K ⊆ L`. -/
theorem subset_of_forall_supportMax_le [FiniteDimensional ℝ V] {K L : Set V}
    (hK_ne : K.Nonempty) (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K)
    (hL_ne : L.Nonempty) (hL_cpt : IsCompact L) (hL_conv : Convex ℝ L)
    (h : ∀ a : V, supportMax K a ≤ supportMax L a) : K ⊆ L :=
  subset_of_forall_supportMax_le_of_completeSpace hK_ne hK_cpt hK_conv hL_ne hL_cpt hL_conv h

end SupportMax

end InnerProductSpace

/-! ### 2. Positive Spectral Subspace, Orthogonal Projection, and Real Rank-One Convex Hull -/

namespace Matrix

section SpectralPositiveSubspace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The positive spectral subspace $E(A) = \mathrm{span}\{v_r : \lambda_r > 0\}$ of a real
symmetric matrix `A : Matrix ι ι ℝ` in `EuclideanSpace ℝ ι`, spanned by the orthonormal
eigenvectors of `A` with strictly positive eigenvalues. -/
def posEigenSubspace {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    Submodule ℝ (EuclideanSpace ℝ ι) :=
  Submodule.span ℝ (hA.eigenvectorBasis '' {r : ι | 0 < hA.eigenvalues r})

/-- Definitional unfolding of `Matrix.posEigenSubspace`. -/
theorem posEigenSubspace_def {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    posEigenSubspace hA =
      Submodule.span ℝ (hA.eigenvectorBasis '' {r : ι | 0 < hA.eigenvalues r}) := rfl

private lemma toEuclideanLin_eigenvectorBasis_real {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (r : ι) :
    toEuclideanLin A (hA.eigenvectorBasis r) = hA.eigenvalues r • hA.eigenvectorBasis r := by
  ext i; simp [toLpLin_apply, hA.mulVec_eigenvectorBasis]

/-- `Matrix.posEigenSubspace hA` coincides with the basis-free point-spectral subspace
`Module.End.pointSpectralSubspace (toEuclideanLin A) (Set.Ioi 0)` of `toEuclideanLin A` attached
to `(0, ∞)`. -/
theorem posEigenSubspace_eq_pointSpectralSubspace {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    posEigenSubspace hA = Module.End.pointSpectralSubspace (toEuclideanLin A) (Set.Ioi 0) := by
  refine le_antisymm ?_ ?_
  · rw [posEigenSubspace_def, Submodule.span_le]
    rintro _ ⟨r, hr, rfl⟩
    exact Module.End.eigenspace_le_pointSpectralSubspace hr
      (Module.End.mem_eigenspace_iff.mpr (toEuclideanLin_eigenvectorBasis_real hA r))
  · rw [Module.End.pointSpectralSubspace_le_iff]
    intro μ hμ x hx
    have hx_eig : toEuclideanLin A x = μ • x := Module.End.mem_eigenspace_iff.mp hx
    have hsymm : (toEuclideanLin A).IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA
    rw [← hA.eigenvectorBasis.sum_repr' x]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    by_cases hr : 0 < hA.eigenvalues r
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, hr, rfl⟩)
    · have hne : hA.eigenvalues r ≠ μ := by linarith [Set.mem_Ioi.mp hμ]
      have h1 := hsymm (hA.eigenvectorBasis r) x
      rw [toEuclideanLin_eigenvectorBasis_real hA r, hx_eig, real_inner_smul_left,
        real_inner_smul_right] at h1
      have hsub : (hA.eigenvalues r - μ) * ⟪hA.eigenvectorBasis r, x⟫_ℝ = 0 := by linarith
      rw [(mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne), zero_smul]
      exact Submodule.zero_mem _

/-- The matrix in the standard basis of `EuclideanSpace ℝ ι` of the orthogonal projection
$P_{E(A)}$ onto `posEigenSubspace hA`, defined via the Hermitian functional calculus of the
indicator of `(0, ∞)`. -/
def posEigenProjMatrix {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : Matrix ι ι ℝ :=
  hA.cfc ((Set.Ioi (0 : ℝ)).indicator 1)

/-- Definitional unfolding of `Matrix.posEigenProjMatrix`. -/
theorem posEigenProjMatrix_def {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    posEigenProjMatrix hA = hA.cfc ((Set.Ioi (0 : ℝ)).indicator 1) := rfl

/-- `Matrix.posEigenProjMatrix hA` agrees with `cfc ((Set.Ioi 0).indicator 1) A`. -/
theorem posEigenProjMatrix_eq_cfc {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    posEigenProjMatrix hA = cfc ((Set.Ioi (0 : ℝ)).indicator 1) A :=
  (hA.cfc_eq ((Set.Ioi (0 : ℝ)).indicator 1)).symm

/-- Under `Matrix.toEuclideanLin`, `posEigenProjMatrix hA` represents the orthogonal projection
`(posEigenSubspace hA).starProjection` onto the positive spectral subspace $E(A)$. -/
theorem toEuclideanLin_posEigenProjMatrix {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    toEuclideanLin (posEigenProjMatrix hA) =
      ((posEigenSubspace hA).starProjection : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) := by
  rw [posEigenProjMatrix_eq_cfc, hA.toEuclideanLin_cfc_indicator,
    posEigenSubspace_eq_pointSpectralSubspace]

/-- The positive spectral projection matrix `posEigenProjMatrix hA` is positive semidefinite. -/
theorem posSemidef_posEigenProjMatrix {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (posEigenProjMatrix hA).PosSemidef := by
  rw [posEigenProjMatrix_eq_cfc, ← nonneg_iff_posSemidef]
  exact cfc_nonneg fun t _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t

/-- The positive spectral projection matrix `posEigenProjMatrix hA` is Hermitian. -/
theorem isHermitian_posEigenProjMatrix {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (posEigenProjMatrix hA).IsHermitian :=
  (posSemidef_posEigenProjMatrix hA).isHermitian

/-- The positive spectral projection matrix `posEigenProjMatrix hA` is symmetric. -/
theorem isSymm_posEigenProjMatrix {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (posEigenProjMatrix hA).IsSymm := by
  rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial]
  exact (isHermitian_posEigenProjMatrix hA).eq

/-- The complementary projection matrix `1 - posEigenProjMatrix hA` is positive semidefinite, i.e.,
`posEigenProjMatrix hA ≤ 1` in the Loewner order. -/
theorem posSemidef_one_sub_posEigenProjMatrix {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (1 - posEigenProjMatrix hA).PosSemidef := by
  have hsub : 1 - posEigenProjMatrix hA =
      cfc (fun t : ℝ ↦ 1 - (Set.Ioi (0 : ℝ)).indicator 1 t) A := by
    rw [posEigenProjMatrix_eq_cfc,
      cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) ((Set.Ioi (0 : ℝ)).indicator 1) A
        (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),
      cfc_const 1 A hA.isSelfAdjoint, Algebra.algebraMap_eq_smul_one, one_smul]
  rw [hsub, ← nonneg_iff_posSemidef]
  refine cfc_nonneg fun t _ ↦ ?_
  by_cases ht : (0 : ℝ) < t <;> simp [Set.mem_Ioi, ht]

/-- Multiplying a symmetric matrix `A` on the right by `posEigenProjMatrix hA` recovers its
spectral positive part `hA.posSemidefPart`. -/
theorem mul_posEigenProjMatrix {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    A * posEigenProjMatrix hA = hA.posSemidefPart := by
  rw [posEigenProjMatrix_eq_cfc, hA.mul_cfc, hA.posSemidefPart_eq_cfc]
  refine cfc_congr fun t _ ↦ ?_
  by_cases ht : (0 : ℝ) < t
  · simp [Set.mem_Ioi, ht, max_eq_left ht.le]
  · simp [Set.mem_Ioi, ht, max_eq_right (not_lt.mp ht)]

/-- Absorptive identity $A_+ P_{E(A)} = A_+$ for the spectral positive part and the positive
spectral projection matrix. -/
theorem posSemidefPart_mul_posEigenProjMatrix {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    hA.posSemidefPart * posEigenProjMatrix hA = hA.posSemidefPart := by
  rw [hA.posSemidefPart_eq_cfc, posEigenProjMatrix_eq_cfc,
    ← _root_.cfc_mul (fun t : ℝ ↦ max t 0) ((Set.Ioi (0 : ℝ)).indicator 1) A
      (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun t _ ↦ ?_
  by_cases ht : (0 : ℝ) < t
  · simp [Set.mem_Ioi, ht]
  · simp [Set.mem_Ioi, ht, max_eq_right (not_lt.mp ht)]

/-- Annihilation identity $A_- P_{E(A)} = 0$ for the spectral negative part `hA.neg.posSemidefPart`
and the positive spectral projection matrix. -/
theorem neg_posSemidefPart_mul_posEigenProjMatrix_eq_zero {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) : hA.neg.posSemidefPart * posEigenProjMatrix hA = 0 := by
  rw [← hA.posSemidefPart_sub_self, sub_mul, posSemidefPart_mul_posEigenProjMatrix,
    mul_posEigenProjMatrix, sub_self]

/-- Trace identity $\mathrm{tr}(A P_{E(A)}) = \mathrm{tr}(A_+)$. -/
theorem trace_mul_posEigenProjMatrix {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (A * posEigenProjMatrix hA).trace = hA.posSemidefPart.trace := by
  rw [mul_posEigenProjMatrix]

/-- For every positive semidefinite contraction `G` (`0 ≤ G ≤ 1`) and every real symmetric matrix
`A`, `(A * G).trace ≤ hA.posSemidefPart.trace`. -/
theorem trace_mul_le_trace_posSemidefPart {A G : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hG : G.PosSemidef) (h1G : (1 - G).PosSemidef) :
    (A * G).trace ≤ hA.posSemidefPart.trace := by
  open scoped Matrix.Norms.Frobenius in
  have hpsd_trace : ∀ {X Y : Matrix ι ι ℝ}, X.PosSemidef → Y.PosSemidef → 0 ≤ (X * Y).trace := by
    intro X Y hX hY
    have hnn := hX.re_frobenius_inner_nonneg hY
    rwa [RCLike.re_to_real, frobenius_inner_eq_trace_conjTranspose_mul, hX.isHermitian.eq] at hnn
  have hdecomp : A * G =
      hA.posSemidefPart - hA.posSemidefPart * (1 - G) - hA.neg.posSemidefPart * G := by
    calc A * G
        = (hA.posSemidefPart - hA.neg.posSemidefPart) * G := by rw [hA.posSemidefPart_sub_neg]
      _ = hA.posSemidefPart - hA.posSemidefPart * (1 - G) - hA.neg.posSemidefPart * G := by
        noncomm_ring
  have htr : (A * G).trace = hA.posSemidefPart.trace -
      (hA.posSemidefPart * (1 - G)).trace - (hA.neg.posSemidefPart * G).trace := by
    rw [hdecomp, trace_sub, trace_sub]
  linarith [hpsd_trace hA.posSemidef_posSemidefPart h1G,
    hpsd_trace hA.neg.posSemidef_posSemidefPart hG]

/-- The Euclidean operator `toEuclideanLin A` maps `posEigenSubspace hA` into itself. -/
theorem posEigenSubspace_invariant {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∀ v ∈ posEigenSubspace hA, toEuclideanLin A v ∈ posEigenSubspace hA := fun v hv ↦ by
  rw [posEigenSubspace_eq_pointSpectralSubspace] at hv ⊢
  exact Module.End.map_pointSpectralSubspace_le ⟨v, hv, rfl⟩

/-- The operator trace of `toEuclideanLin A` restricted to `posEigenSubspace hA` equals the matrix
trace `hA.posSemidefPart.trace` of the spectral positive part $A_+$. -/
theorem trace_restrict_posEigenSubspace {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    LinearMap.trace ℝ (posEigenSubspace hA)
        ((toEuclideanLin A).restrict (posEigenSubspace_invariant hA)) =
      hA.posSemidefPart.trace := by
  set E := posEigenSubspace hA
  set T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι := toEuclideanLin hA.posSemidefPart
  have hT_eq : T = (toEuclideanLin A).comp (E.starProjection : _ →ₗ[ℝ] _) := by
    rw [← toEuclideanLin_posEigenProjMatrix hA]; ext x
    simp [T, ← mul_posEigenProjMatrix hA, toEuclideanLin, toLpLin_mul_same]
  have hTE : ∀ v ∈ E, T v ∈ E := fun v hv ↦ by
    rw [hT_eq, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      Submodule.starProjection_eq_self_iff.mpr hv]
    exact posEigenSubspace_invariant hA v hv
  have hTE_orth : ∀ v ∈ Eᗮ, T v ∈ Eᗮ := fun v hv ↦ by
    rw [hT_eq, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      (E.starProjection_apply_eq_zero_iff).mpr hv, map_zero]
    exact Eᗮ.zero_mem
  have hresE : T.restrict hTE = (toEuclideanLin A).restrict (posEigenSubspace_invariant hA) := by
    ext ⟨v, hv⟩; simp [hT_eq, Submodule.starProjection_eq_self_iff.mpr hv]
  have hresOrth : T.restrict hTE_orth = 0 := by
    ext ⟨v, hv⟩; simp [hT_eq, (E.starProjection_apply_eq_zero_iff).mpr hv]
  let e : (E × Eᗮ) ≃ₗ[ℝ] EuclideanSpace ℝ ι := E.prodEquivOfIsCompl Eᗮ E.isCompl_orthogonal
  have hconj : e.conj (LinearMap.prodMap (T.restrict hTE) (T.restrict hTE_orth)) = T := by
    ext y; obtain ⟨⟨x₁, x₂⟩, rfl⟩ := e.surjective y; simp [e, LinearEquiv.conj_apply]
  have htr_T : LinearMap.trace ℝ (EuclideanSpace ℝ ι) T = hA.posSemidefPart.trace := by
    have hconj_lp : (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.conj hA.posSemidefPart.toLin' = T := rfl
    rw [← hconj_lp, LinearMap.trace_conj', Matrix.trace_toLin'_eq]
  rw [← hresE, ← htr_T]; conv_rhs => rw [← hconj]
  rw [LinearMap.trace_conj', LinearMap.trace_prodMap', hresOrth, map_zero, add_zero]

end SpectralPositiveSubspace

section LoewnerAndCubeCompactness

private lemma setOf_isSymm_posSemidef_le_one_eq_Icc {ι : Type*} [DecidableEq ι] :
    {G : Matrix ι ι ℝ | G.IsSymm ∧ G.PosSemidef ∧ (1 - G).PosSemidef} =
      Set.Icc (0 : Matrix ι ι ℝ) 1 := by
  ext G; simp only [mem_ofPred_eq, Set.mem_Icc, Matrix.le_iff, sub_zero]
  refine ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, fun ⟨h0, h1⟩ ↦ ⟨?_, h0, h1⟩⟩
  rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial]; exact h0.isHermitian.eq

private lemma nonempty_setOf_isSymm_posSemidef_le_one {ι : Type*} [DecidableEq ι] :
    {G : Matrix ι ι ℝ | G.IsSymm ∧ G.PosSemidef ∧ (1 - G).PosSemidef}.Nonempty :=
  ⟨0, isSymm_zero, PosSemidef.zero, by simpa using PosSemidef.one⟩

private lemma nonempty_vecMulVec_Icc {ι : Type*} :
    {Matrix.vecMulVec x x | (x : ι → ℝ) (_ : ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1)}.Nonempty :=
  ⟨Matrix.vecMulVec 0 0, 0, fun _ ↦ ⟨by norm_num, by norm_num⟩, rfl⟩

/-- The real Loewner unit interval
`{G : Matrix ι ι ℝ | G.IsSymm ∧ G.PosSemidef ∧ (1 - G).PosSemidef}` is convex over `ℝ`. -/
theorem convex_setOf_isSymm_posSemidef_le_one {ι : Type*} [DecidableEq ι] :
    Convex ℝ {G : Matrix ι ι ℝ | G.IsSymm ∧ G.PosSemidef ∧ (1 - G).PosSemidef} := by
  intro G₁ hG₁ G₂ hG₂ a b ha hb hab
  refine ⟨(hG₁.1.smul a).add (hG₂.1.smul b), (hG₁.2.1.smul ha).add (hG₂.2.1.smul hb), ?_⟩
  have hone : 1 - (a • G₁ + b • G₂) = a • (1 - G₁) + b • (1 - G₂) := by
    calc 1 - (a • G₁ + b • G₂)
        = (a + b) • (1 : Matrix ι ι ℝ) - (a • G₁ + b • G₂) := by rw [hab, one_smul]
      _ = a • (1 - G₁) + b • (1 - G₂) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hone]; exact (hG₁.2.2.smul ha).add (hG₂.2.2.smul hb)

/-- The real Loewner unit interval
`{G : Matrix ι ι ℝ | G.IsSymm ∧ G.PosSemidef ∧ (1 - G).PosSemidef}` is compact for any finite index
type `ι`. -/
theorem isCompact_setOf_isSymm_posSemidef_le_one {ι : Type*} [Finite ι] [DecidableEq ι] :
    IsCompact {G : Matrix ι ι ℝ | G.IsSymm ∧ G.PosSemidef ∧ (1 - G).PosSemidef} := by
  rw [setOf_isSymm_posSemidef_le_one_eq_Icc]; exact isCompact_Icc

/-- The hypercube rank-one generator set
`{Matrix.vecMulVec x x | (x : ι → ℝ) (_ : ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1)}` is compact for any
index type `ι`. -/
theorem isCompact_vecMulVec_Icc {ι : Type*} :
    IsCompact {Matrix.vecMulVec x x | (x : ι → ℝ) (_ : ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1)} := by
  have heq : {Matrix.vecMulVec x x | (x : ι → ℝ) (_ : ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1)} =
      (fun x : ι → ℝ ↦ Matrix.vecMulVec x x) '' Set.pi Set.univ (fun _ ↦ Set.Icc (-1 : ℝ) 1) := by
    ext M; simp only [mem_ofPred_eq, mem_image, mem_univ_pi, exists_prop]
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (continuous_matrix fun i j ↦ (continuous_apply i).mul (continuous_apply j))

/-- The convex hull `convexHull ℝ {Matrix.vecMulVec x x | x ∈ [-1, 1]^ι}` is compact in
`Matrix ι ι ℝ` for any finite index type `ι` by Carathéodory's theorem. -/
theorem isCompact_convexHull_vecMulVec_Icc {ι : Type*} [Finite ι] :
    IsCompact
      (convexHull ℝ {Matrix.vecMulVec x x | (x : ι → ℝ) (_ : ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1)}) := by
  cases nonempty_fintype ι; exact isCompact_vecMulVec_Icc.convexHull

end LoewnerAndCubeCompactness

section RealConvexHullSupport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Matrix.Norms.Frobenius in
/-- Under the Frobenius inner product, the directional support maximum of
`{G : Matrix ι ι ℝ | G.IsSymm ∧ G.PosSemidef ∧ (1 - G).PosSemidef}` at a real symmetric matrix `A`
equals `hA.posSemidefPart.trace`. -/
theorem supportMax_setOf_isSymm_posSemidef_le_one {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    InnerProductSpace.supportMax
        {G : Matrix ι ι ℝ | G.IsSymm ∧ G.PosSemidef ∧ (1 - G).PosSemidef} A =
      hA.posSemidefPart.trace := by
  refine le_antisymm ?_ ?_
  · rw [InnerProductSpace.supportMax_le_iff nonempty_setOf_isSymm_posSemidef_le_one
      isCompact_setOf_isSymm_posSemidef_le_one]
    intro G hG
    rw [frobenius_inner_eq_trace_conjTranspose_mul, hA.eq]
    exact trace_mul_le_trace_posSemidefPart hA hG.2.1 hG.2.2
  · have hP_mem : posEigenProjMatrix hA ∈
        {G : Matrix ι ι ℝ | G.IsSymm ∧ G.PosSemidef ∧ (1 - G).PosSemidef} :=
      ⟨isSymm_posEigenProjMatrix hA, posSemidef_posEigenProjMatrix hA,
        posSemidef_one_sub_posEigenProjMatrix hA⟩
    calc hA.posSemidefPart.trace
        = (A * posEigenProjMatrix hA).trace := (trace_mul_posEigenProjMatrix hA).symm
      _ = ⟪A, posEigenProjMatrix hA⟫_ℝ := by
          rw [frobenius_inner_eq_trace_conjTranspose_mul, hA.eq]
      _ ≤ InnerProductSpace.supportMax
            {G : Matrix ι ι ℝ | G.IsSymm ∧ G.PosSemidef ∧ (1 - G).PosSemidef} A :=
          InnerProductSpace.inner_le_supportMax isCompact_setOf_isSymm_posSemidef_le_one hP_mem A

/-- Applying the Ball--Prodromou theorem to the projected standard basis on `posEigenSubspace hA`
produces a hypercube vector `x : ι → ℝ` with entries in `[-1, 1]` satisfying
`hA.posSemidefPart.trace ≤ x ⬝ᵥ A *ᵥ x`. -/
theorem exists_vec_mem_Icc_trace_posSemidefPart_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∃ x : ι → ℝ, (∀ j, x j ∈ Set.Icc (-1 : ℝ) 1) ∧ hA.posSemidefPart.trace ≤ x ⬝ᵥ A *ᵥ x := by
  set E := posEigenSubspace hA
  let b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι) := EuclideanSpace.basisFun ι ℝ
  have hb_parseval : ∀ v : EuclideanSpace ℝ ι, ∑ j : ι, ⟪v, b j⟫_ℝ • b j = v := fun v ↦ by
    simpa only [real_inner_comm] using b.sum_repr' v
  let u : ι → E := fun j ↦ E.orthogonalProjectionOnto (b j)
  have hu_parseval : ∀ v : E, ∑ j : ι, ⟪v, u j⟫_ℝ • u j = v :=
    sum_inner_smul_orthogonalProjectionOnto_of_parseval hb_parseval E
  let Q : E →ₗ[ℝ] E := (toEuclideanLin A).restrict (posEigenSubspace_invariant hA)
  have hsymm_A : (toEuclideanLin A).IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA
  have hQ_nonneg : ∀ x : E, 0 ≤ ⟪Q x, x⟫_ℝ := fun x ↦ by
    have hx_mem : (x : EuclideanSpace ℝ ι) ∈
        Module.End.pointSpectralSubspace (toEuclideanLin A) (Set.Ioi 0) :=
      posEigenSubspace_eq_pointSpectralSubspace hA ▸ x.2
    simpa [Q] using hsymm_A.re_inner_apply_self_nonneg_of_mem_pointSpectralSubspace
      Set.Ioi_subset_Ici_self hx_mem
  obtain ⟨w, hw_cube, hw_tr⟩ :=
    exists_mem_cubeSectionSet_trace_le_inner hu_parseval
      (fun x y ↦ hsymm_A x y) hQ_nonneg
  have hw_E : (w : EuclideanSpace ℝ ι) ∈ cubeSectionSet b :=
    (mem_cubeSectionSet_orthogonalProjectionOnto_iff b E w).mp hw_cube
  let x : ι → ℝ := (w : EuclideanSpace ℝ ι).ofLp
  refine ⟨x, fun j ↦ ?_, ?_⟩
  · have hj : |⟪(w : EuclideanSpace ℝ ι), b j⟫_ℝ| ≤ 1 := hw_E j
    rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, one_mul,
      RCLike.conj_to_real] at hj
    exact abs_le.mp hj
  · rw [trace_restrict_posEigenSubspace hA] at hw_tr
    have hinner : ⟪Q w, w⟫_ℝ = x ⬝ᵥ A *ᵥ x := by
      change ⟪toEuclideanLin A (w : EuclideanSpace ℝ ι), (w : EuclideanSpace ℝ ι)⟫_ℝ = _
      simp only [x, PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, RCLike.conj_to_real,
        dotProduct]
    rwa [hinner] at hw_tr

omit [DecidableEq ι] in
private lemma trace_transpose_mul_vecMulVec (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    (Mᵀ * Matrix.vecMulVec x x).trace = x ⬝ᵥ M *ᵥ x := by
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, vecMulVec_apply, dotProduct,
    mulVec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring

omit [DecidableEq ι] in
private lemma trace_transpose_mul_symmPart_of_isSymm (M : Matrix ι ι ℝ) {S : Matrix ι ι ℝ}
    (hS : S.IsSymm) : (Mᵀ * S).trace = (((2⁻¹ : ℝ) • (M + Mᵀ))ᵀ * S).trace := by
  have htr : (M * S).trace = (Mᵀ * S).trace := by
    rw [← trace_transpose (M * S), transpose_mul, trace_mul_comm, hS.eq]
  rw [transpose_smul, transpose_add, transpose_transpose, smul_mul, add_mul, trace_smul,
    trace_add, htr, smul_eq_mul]
  ring

end RealConvexHullSupport

section RealConvexHull

/-- Every symmetric positive semidefinite real matrix `G` on a finite index type `ι` satisfying
`G ≤ 1` (`(1 - G).PosSemidef`) belongs to the convex hull of hypercube rank-one outer products
`{Matrix.vecMulVec x x | x ∈ [-1, 1]^ι}`. -/
theorem mem_convexHull_vecMulVec_Icc_of_isSymm_posSemidef_le_one
    {ι : Type*} [Finite ι] [DecidableEq ι] {G : Matrix ι ι ℝ}
    (hG_symm : G.IsSymm) (hG_psd : G.PosSemidef) (h1G_psd : (1 - G).PosSemidef) :
    G ∈ convexHull ℝ {Matrix.vecMulVec x x | (x : ι → ℝ) (_ : ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1)} := by
  cases nonempty_fintype ι
  let K : Set (Matrix ι ι ℝ) := {M | M.IsSymm ∧ M.PosSemidef ∧ (1 - M).PosSemidef}
  let S : Set (Matrix ι ι ℝ) :=
    {Matrix.vecMulVec x x | (x : ι → ℝ) (_ : ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1)}
  let L : Set (Matrix ι ι ℝ) := convexHull ℝ S
  have hL_symm : ∀ H ∈ L, H.IsSymm := by
    have hS_sub : S ⊆ {H : Matrix ι ι ℝ | H.IsSymm} := by
      rintro _ ⟨x, -, rfl⟩; ext i j; simp [vecMulVec_apply, mul_comm]
    exact fun H hH ↦ convexHull_min hS_sub (fun H₁ h₁ H₂ h₂ a b _ _ _ ↦ (h₁.smul a).add (h₂.smul b))
      hH
  let φ : Matrix ι ι ℝ →ₗ[ℝ] EuclideanSpace ℝ (ι × ι) :=
    { toFun := fun M ↦ WithLp.toLp 2 (fun p : ι × ι ↦ M p.1 p.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hφ_inj : Function.Injective φ := fun M₁ M₂ h ↦ by
    ext i j; exact congrFun (congrArg WithLp.ofLp h) (i, j)
  have hφ_cont : Continuous φ :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦ continuous_apply_apply p.1 p.2)
  have hφ_inner : ∀ M X : Matrix ι ι ℝ, ⟪φ M, φ X⟫_ℝ = (Mᵀ * X).trace := fun M X ↦ by
    simp only [φ, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real,
      Fintype.sum_prod_type, trace, diag_apply, Matrix.mul_apply, transpose_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hK'_cpt : IsCompact (φ '' K) := isCompact_setOf_isSymm_posSemidef_le_one.image hφ_cont
  have hL'_cpt : IsCompact (φ '' L) := isCompact_convexHull_vecMulVec_Icc.image hφ_cont
  have hsub_img : φ '' K ⊆ φ '' L := by
    refine InnerProductSpace.subset_of_forall_supportMax_le
      (nonempty_setOf_isSymm_posSemidef_le_one.image φ) hK'_cpt
      (convex_setOf_isSymm_posSemidef_le_one.linear_image φ)
      (nonempty_vecMulVec_Icc.convexHull.image φ) hL'_cpt
      ((convex_convexHull ℝ S).linear_image φ) fun u ↦ ?_
    let M : Matrix ι ι ℝ := Matrix.of fun i j ↦ u (i, j)
    have hφM : φ M = u := by ext p; rfl
    let A : Matrix ι ι ℝ := (2⁻¹ : ℝ) • (M + Mᵀ)
    have hA : A.IsHermitian := by
      rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; simp [A, transpose_add, add_comm]
    have hK_le : InnerProductSpace.supportMax (φ '' K) u ≤ hA.posSemidefPart.trace := by
      rw [InnerProductSpace.supportMax_le_iff
        (nonempty_setOf_isSymm_posSemidef_le_one.image φ) hK'_cpt]
      rintro _ ⟨X, hX, rfl⟩
      rw [← hφM, hφ_inner, trace_transpose_mul_symmPart_of_isSymm M hX.1]
      have hAT : Aᵀ = A := by
        simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hA
      rw [hAT]; exact trace_mul_le_trace_posSemidefPart hA hX.2.1 hX.2.2
    obtain ⟨x, hx_mem, hx_tr⟩ := exists_vec_mem_Icc_trace_posSemidefPart_le hA
    have hxS : Matrix.vecMulVec x x ∈ L := subset_convexHull ℝ S ⟨x, hx_mem, rfl⟩
    calc InnerProductSpace.supportMax (φ '' K) u
        ≤ hA.posSemidefPart.trace := hK_le
      _ ≤ x ⬝ᵥ A *ᵥ x := hx_tr
      _ = (Aᵀ * Matrix.vecMulVec x x).trace := (trace_transpose_mul_vecMulVec A x).symm
      _ = (Mᵀ * Matrix.vecMulVec x x).trace :=
          (trace_transpose_mul_symmPart_of_isSymm M (hL_symm _ hxS)).symm
      _ = ⟪u, φ (Matrix.vecMulVec x x)⟫_ℝ := by rw [← hφM, hφ_inner]
      _ ≤ InnerProductSpace.supportMax (φ '' L) u :=
          InnerProductSpace.inner_le_supportMax hL'_cpt ⟨_, hxS, rfl⟩ u
  obtain ⟨H, hHL, hφH⟩ := hsub_img ⟨G, ⟨hG_symm, hG_psd, h1G_psd⟩, rfl⟩
  exact hφ_inj hφH ▸ hHL

/-- Real symmetric rank-one convex hull inclusion on `Fin N`: every symmetric matrix
`G : Matrix (Fin N) (Fin N) ℝ` with `0 ≤ G ≤ 1` belongs to
`convexHull ℝ {Matrix.vecMulVec x x | x ∈ [-1, 1]^N}`. -/
theorem real_loewner_unitInterval_subset_convexHull (N : ℕ) :
    {G : Matrix (Fin N) (Fin N) ℝ | G.IsSymm ∧ G.PosSemidef ∧ (1 - G).PosSemidef} ⊆
      convexHull ℝ
        {Matrix.vecMulVec x x | (x : Fin N → ℝ) (_ : ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1)} :=
  fun _ ⟨hSymm, hPsd, hLeOne⟩ ↦
    mem_convexHull_vecMulVec_Icc_of_isSymm_posSemidef_le_one hSymm hPsd hLeOne

/-- Strictness of the inclusion in `real_loewner_unitInterval_subset_convexHull` for `N = 2`: the
all-ones rank-one matrix `Matrix.vecMulVec ![1, 1] ![1, 1]` lies in
`convexHull ℝ {Matrix.vecMulVec x x | x ∈ [-1, 1]^2}`, is symmetric and positive semidefinite,
but violates `(1 - G).PosSemidef`. -/
theorem exists_mem_convexHull_vecMulVec_Icc_not_le_one_fin_two :
    ∃ G : Matrix (Fin 2) (Fin 2) ℝ,
      G ∈ convexHull ℝ
        {Matrix.vecMulVec x x | (x : Fin 2 → ℝ) (_ : ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1)} ∧
      G.IsSymm ∧ G.PosSemidef ∧ ¬ (1 - G).PosSemidef := by
  let v : Fin 2 → ℝ := ![1, 1]
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec v v
  have hv : ∀ j : Fin 2, v j ∈ Set.Icc (-1 : ℝ) 1 := fun j ↦ by fin_cases j <;> simp [v]
  have hG_symm : G.IsSymm := by ext i j; simp [G, vecMulVec_apply, mul_comm]
  have hG_psd : G.PosSemidef := by simpa [G, star_trivial] using posSemidef_vecMulVec_self_star v
  refine ⟨G, subset_convexHull ℝ _ ⟨v, hv, rfl⟩, hG_symm, hG_psd, fun h1G ↦ ?_⟩
  have hnn := h1G.dotProduct_mulVec_nonneg v
  rw [star_trivial] at hnn
  have hval : v ⬝ᵥ (1 - G) *ᵥ v = -2 := by
    simp only [v, G, dotProduct, mulVec, Fin.sum_univ_two]
    norm_num [Matrix.sub_apply, Matrix.one_apply, vecMulVec_apply]
  linarith

end RealConvexHull

/-! ### 3. Complex Hermitian and `RCLike` Rank-One Convex Hull -/

section ComplexConvexHull

/-- The `ℝ`-linear retraction `Φ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ →ₗ[ℝ] Matrix ι ι 𝕜` averaging the
diagonal blocks into the real part and anti-symmetrizing the off-diagonal blocks into the
`RCLike.I` part:
`Φ(M)_{jk} = (M_{inl j, inl k} + M_{inr j, inr k}) / 2`
`+ I * (M_{inr j, inl k} - M_{inl j, inr k}) / 2`. -/
def realifyRetractLinearMap (𝕜 ι : Type*) [RCLike 𝕜] :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ →ₗ[ℝ] Matrix ι ι 𝕜 where
  toFun M := Matrix.of fun j k ↦
    (((M (Sum.inl j) (Sum.inl k) + M (Sum.inr j) (Sum.inr k)) / 2 : ℝ) : 𝕜) +
      (RCLike.I : 𝕜) *
        (((M (Sum.inr j) (Sum.inl k) - M (Sum.inl j) (Sum.inr k)) / 2 : ℝ) : 𝕜)
  map_add' M N := by ext j k; simp only [Matrix.add_apply, of_apply]; push_cast; ring
  map_smul' c M := by
    ext j k
    simp only [Matrix.smul_apply, of_apply, smul_eq_mul, RingHom.id_apply,
      RCLike.real_smul_eq_coe_mul]
    push_cast; ring

/-- Definitional entrywise formula for `Matrix.realifyRetractLinearMap`. -/
theorem realifyRetractLinearMap_def (𝕜 ι : Type*) [RCLike 𝕜] (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (j k : ι) :
    realifyRetractLinearMap 𝕜 ι M j k =
      (((M (Sum.inl j) (Sum.inl k) + M (Sum.inr j) (Sum.inr k)) / 2 : ℝ) : 𝕜) +
        (RCLike.I : 𝕜) *
          (((M (Sum.inr j) (Sum.inl k) - M (Sum.inl j) (Sum.inr k)) / 2 : ℝ) : 𝕜) := rfl

/-- Entrywise evaluation of `Matrix.realifyRetractLinearMap`. -/
@[simp, grind =]
theorem realifyRetractLinearMap_apply (𝕜 ι : Type*) [RCLike 𝕜] (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (j k : ι) :
    realifyRetractLinearMap 𝕜 ι M j k =
      (((M (Sum.inl j) (Sum.inl k) + M (Sum.inr j) (Sum.inr k)) / 2 : ℝ) : 𝕜) +
        (RCLike.I : 𝕜) *
          (((M (Sum.inr j) (Sum.inl k) - M (Sum.inl j) (Sum.inr k)) / 2 : ℝ) : 𝕜) := rfl

/-- `Matrix.realifyRetractLinearMap` is a left inverse to `Matrix.realify` for every matrix over an
`RCLike` field `𝕜`. -/
@[simp, grind =]
theorem realifyRetractLinearMap_realify {𝕜 ι : Type*} [RCLike 𝕜] (G : Matrix ι ι 𝕜) :
    realifyRetractLinearMap 𝕜 ι G.realify = G := by
  ext j k
  simp only [realifyRetractLinearMap_apply, realify_apply_inl_inl, realify_apply_inr_inr,
    realify_apply_inr_inl, realify_apply_inl_inr, sub_neg_eq_add]
  have hhalf_re : (RCLike.re (G j k) + RCLike.re (G j k)) / 2 = RCLike.re (G j k) := by ring
  have hhalf_im : (RCLike.im (G j k) + RCLike.im (G j k)) / 2 = RCLike.im (G j k) := by ring
  rw [hhalf_re, hhalf_im, mul_comm (RCLike.I : 𝕜), RCLike.re_add_im]

/-- When `(RCLike.I : 𝕜) ≠ 0`, `realifyRetractLinearMap` sends any real rank-one matrix
`Matrix.vecMulVec q q` on `ι ⊕ ι` to the Hermitian rank-one matrix `Matrix.vecMulVec ζ (star ζ)`
with `ζ j = (q(inl j) + I * q(inr j)) / √2`. -/
theorem realifyRetractLinearMap_vecMulVec {𝕜 ι : Type*} [RCLike 𝕜]
    (hI : (RCLike.I : 𝕜) ≠ 0) (q : ι ⊕ ι → ℝ) :
    realifyRetractLinearMap 𝕜 ι (Matrix.vecMulVec q q) =
      Matrix.vecMulVec
        (fun j ↦ ((q (Sum.inl j) / √2 : ℝ) : 𝕜) +
          (RCLike.I : 𝕜) * ((q (Sum.inr j) / √2 : ℝ) : 𝕜))
        (star fun j ↦ ((q (Sum.inl j) / √2 : ℝ) : 𝕜) +
          (RCLike.I : 𝕜) * ((q (Sum.inr j) / √2 : ℝ) : 𝕜)) := by
  have hII : (RCLike.I : 𝕜) * (RCLike.I : 𝕜) = -1 := RCLike.I_mul_I_of_ne_zero hI
  have hsqrt2_K : ((√2 : ℝ) : 𝕜) * ((√2 : ℝ) : 𝕜) = 2 := by
    exact_mod_cast Real.mul_self_sqrt zero_le_two
  ext j k
  simp only [realifyRetractLinearMap_apply, vecMulVec_apply, Pi.star_apply, star_add, star_mul',
    RCLike.star_def, RCLike.conj_ofReal, RCLike.conj_I]
  push_cast
  calc (q (Sum.inl j) * q (Sum.inl k) + q (Sum.inr j) * q (Sum.inr k)) / 2 +
        (RCLike.I : 𝕜) * ((q (Sum.inr j) * q (Sum.inl k) - q (Sum.inl j) * q (Sum.inr k)) / 2)
      = ((q (Sum.inl j) * q (Sum.inl k) -
            (RCLike.I : 𝕜) * (RCLike.I : 𝕜) * (q (Sum.inr j) * q (Sum.inr k))) +
          (RCLike.I : 𝕜) * (q (Sum.inr j) * q (Sum.inl k) - q (Sum.inl j) * q (Sum.inr k))) /
        (((√2 : ℝ) : 𝕜) * ((√2 : ℝ) : 𝕜)) := by rw [hII, hsqrt2_K]; ring
    _ = (q (Sum.inl j) / ((√2 : ℝ) : 𝕜) + (RCLike.I : 𝕜) * (q (Sum.inr j) / ((√2 : ℝ) : 𝕜))) *
        (q (Sum.inl k) / ((√2 : ℝ) : 𝕜) + -(RCLike.I : 𝕜) * (q (Sum.inr k) / ((√2 : ℝ) : 𝕜))) := by
          have hne : ((√2 : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne'
          field_simp [hne]; ring

/-- Unified `RCLike` rank-one convex hull representation: for `𝕜` (`ℝ` or `ℂ`) and any finite index
type `ι`, every Hermitian positive semidefinite matrix `G : Matrix ι ι 𝕜` satisfying
`(1 - G).PosSemidef` lies in the real convex hull
`convexHull ℝ {Matrix.vecMulVec ζ (star ζ) | (ζ : ι → 𝕜) (_ : ∀ j, ‖ζ j‖ ≤ 1)}`. -/
theorem mem_convexHull_vecMulVec_closedBall_of_posSemidef_le_one
    {𝕜 ι : Type*} [RCLike 𝕜] [Finite ι] [DecidableEq ι] {G : Matrix ι ι 𝕜}
    (hG_herm : G.IsHermitian) (hG_psd : G.PosSemidef) (h1G_psd : (1 - G).PosSemidef) :
    G ∈ convexHull ℝ {Matrix.vecMulVec ζ (star ζ) | (ζ : ι → 𝕜) (_ : ∀ j, ‖ζ j‖ ≤ 1)} := by
  have h1G_real : (1 - G.realify).PosSemidef := by
    have hsub : (1 - G).realify = 1 - G.realify := by
      rw [sub_eq_add_neg, realify_add, realify_one, realify_neg, ← sub_eq_add_neg]
    exact hsub ▸ posSemidef_realify_iff.mpr h1G_psd
  have hG_real_mem : G.realify ∈ convexHull ℝ
      {Matrix.vecMulVec q q | (q : ι ⊕ ι → ℝ) (_ : ∀ p, q p ∈ Set.Icc (-1 : ℝ) 1)} :=
    mem_convexHull_vecMulVec_Icc_of_isSymm_posSemidef_le_one
      hG_herm.isSymm_realify (posSemidef_realify_iff.mpr hG_psd) h1G_real
  by_cases hI : (RCLike.I : 𝕜) = 0
  · let Ψ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ →ₗ[ℝ] Matrix ι ι 𝕜 :=
      { toFun := fun M ↦ Matrix.of fun j k ↦ (M (Sum.inl j) (Sum.inl k) : 𝕜)
        map_add' := fun M N ↦ by ext j k; simp [Matrix.add_apply]
        map_smul' := fun c M ↦ by ext j k; simp [Matrix.smul_apply, RCLike.real_smul_eq_coe_mul] }
    have hΨG : Ψ G.realify = G := by
      ext j k
      have hre := RCLike.re_add_im (G j k)
      rw [hI, mul_zero, add_zero] at hre
      simpa [Ψ, realify_apply_inl_inl] using hre
    have hΨ_img : Ψ G.realify ∈ convexHull ℝ
        (Ψ '' {Matrix.vecMulVec q q | (q : ι ⊕ ι → ℝ) (_ : ∀ p, q p ∈ Set.Icc (-1 : ℝ) 1)}) := by
      rw [← Ψ.image_convexHull]; exact ⟨G.realify, hG_real_mem, rfl⟩
    rw [← hΨG]
    refine convexHull_mono ?_ hΨ_img
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    refine ⟨fun j ↦ (q (Sum.inl j) : 𝕜), fun j ↦ ?_, by ext j k; simp [Ψ, vecMulVec_apply]⟩
    rw [RCLike.norm_ofReal]; exact abs_le.mpr (hq (Sum.inl j))
  · have himI : RCLike.im (RCLike.I : 𝕜) = 1 :=
      (RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜)).resolve_left hI
    have hΦ_img : realifyRetractLinearMap 𝕜 ι G.realify ∈ convexHull ℝ
        (realifyRetractLinearMap 𝕜 ι ''
          {Matrix.vecMulVec q q | (q : ι ⊕ ι → ℝ) (_ : ∀ p, q p ∈ Set.Icc (-1 : ℝ) 1)}) := by
      rw [← (realifyRetractLinearMap 𝕜 ι).image_convexHull]; exact ⟨G.realify, hG_real_mem, rfl⟩
    rw [← realifyRetractLinearMap_realify G]
    refine convexHull_mono ?_ hΦ_img
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    let ζ : ι → 𝕜 := fun j ↦
      ((q (Sum.inl j) / √2 : ℝ) : 𝕜) + (RCLike.I : 𝕜) * ((q (Sum.inr j) / √2 : ℝ) : 𝕜)
    refine ⟨ζ, fun j ↦ ?_, (realifyRetractLinearMap_vecMulVec hI q).symm⟩
    have hre_ζ : RCLike.re (ζ j) = q (Sum.inl j) / √2 := by
      simp only [ζ, map_add, RCLike.mul_re, RCLike.I_re, himI, RCLike.ofReal_re, RCLike.ofReal_im]
      ring
    have him_ζ : RCLike.im (ζ j) = q (Sum.inr j) / √2 := by
      simp only [ζ, map_add, RCLike.mul_im, RCLike.I_re, himI, RCLike.ofReal_re, RCLike.ofReal_im]
      ring
    have hsq_a : q (Sum.inl j) ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr (hq (Sum.inl j)))
    have hsq_b : q (Sum.inr j) ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr (hq (Sum.inr j)))
    have hnorm_sq : ‖ζ j‖ ^ 2 ≤ 1 := by
      rw [RCLike.norm_sq_eq_def, hre_ζ, him_ζ]
      calc q (Sum.inl j) / √2 * (q (Sum.inl j) / √2) +
            q (Sum.inr j) / √2 * (q (Sum.inr j) / √2)
          = (q (Sum.inl j) ^ 2 + q (Sum.inr j) ^ 2) / (√2 : ℝ) ^ 2 := by ring
        _ = (q (Sum.inl j) ^ 2 + q (Sum.inr j) ^ 2) / 2 := by rw [Real.sq_sqrt zero_le_two]
        _ ≤ 1 := by linarith
    nlinarith [norm_nonneg (ζ j)]

/-- Complex Hermitian rank-one convex hull representation: for any finite index type `ι`, every
Hermitian positive semidefinite matrix `G : Matrix ι ι ℂ` satisfying `(1 - G).PosSemidef` belongs
to `convexHull ℝ {Matrix.vecMulVec ζ (star ζ) | (ζ : ι → ℂ) (_ : ∀ j, ‖ζ j‖ ≤ 1)}`. -/
theorem mem_convexHull_vecMulVec_unitDisk_of_isHermitian_posSemidef_le_one
    {ι : Type*} [Finite ι] [DecidableEq ι] {G : Matrix ι ι ℂ}
    (hG_herm : G.IsHermitian) (hG_psd : G.PosSemidef) (h1G_psd : (1 - G).PosSemidef) :
    G ∈ convexHull ℝ {Matrix.vecMulVec ζ (star ζ) | (ζ : ι → ℂ) (_ : ∀ j, ‖ζ j‖ ≤ 1)} :=
  mem_convexHull_vecMulVec_closedBall_of_posSemidef_le_one hG_herm hG_psd h1G_psd

/-- Complex Hermitian rank-one convex hull inclusion on `Fin N`: every Hermitian matrix
`G : Matrix (Fin N) (Fin N) ℂ` with `0 ≤ G ≤ 1` belongs to the real convex hull of rank-one outer
products `ζ ζ*` with entries in the closed unit disk `Metric.closedBall (0 : ℂ) 1`. -/
theorem complex_loewner_unitInterval_subset_convexHull (N : ℕ) :
    {G : Matrix (Fin N) (Fin N) ℂ | G.IsHermitian ∧ G.PosSemidef ∧ (1 - G).PosSemidef} ⊆
      convexHull ℝ
        {Matrix.vecMulVec ζ (star ζ) |
          (ζ : Fin N → ℂ) (_ : ∀ j, ζ j ∈ Metric.closedBall (0 : ℂ) 1)} := by
  intro G ⟨hHerm, hPsd, hLeOne⟩
  refine convexHull_mono ?_
    (mem_convexHull_vecMulVec_unitDisk_of_isHermitian_posSemidef_le_one hHerm hPsd hLeOne)
  rintro _ ⟨ζ, hζ, rfl⟩
  exact ⟨ζ, fun j ↦ by simpa [mem_closedBall_zero_iff] using hζ j, rfl⟩

end ComplexConvexHull

end Matrix

end Papers.arxiv_2608_12280
