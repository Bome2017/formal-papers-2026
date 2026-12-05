module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Thamban Nair, "A Finite Data Based
   Regularization in a Normed Linear Space Setting", arXiv:2609.11960,
   https://arxiv.org/abs/2609.11960. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Papers.arxiv_2609_11960.WeightedInnerSpace

/-!
# Adjoint of the Finite-Data Evaluation Operator and Least-Squares Normal Equations

Formalizes the adjoint operator, its weighted coordinate expansion, kernel and
orthogonal-complement identities, and the least-squares characterization via normal equations from
Section 3 of M. Thamban Nair, *A Finite Data Based Regularization in a Normed Linear Space
Setting* (`FDR.tex`, `arXiv:2609.11960`):

1. Construction of the adjoint `Papers.arxiv_2609_11960.phiAdjoint` mapping `InnerEuclideanSpace c`
   to `StrongDual ℝ X` via precomposition of the Riesz dual with `Papers.arxiv_2609_11960.phiOp`,
   together with its pairing identity `phiAdjoint_apply_apply`, operator norm bounds
   `opNorm_phiAdjoint_apply_le` and `opNorm_phiAdjoint_le`, and the normal operator
   `Papers.arxiv_2609_11960.normalDualOp`.
2. Coordinate sum formulas `phiAdjoint_weighted_eq` and `normalDualOp_weighted_eq` when
   `InnerEuclideanSpace` carries the weighted inner product `weightedInnerCore hw`.
3. Kernel characterizations `ker_phiAdjoint_eq_orthogonal_range` and
   `ker_normalDualOp_eq_ker_phiOp`.
4. Equivalence between least-squares minimization, orthogonal projection onto the range of `phiOp`,
   and the normal equation `normalDualOp φ c f = phiAdjoint φ c ξ` over an arbitrary real normed
   linear space `X` (without assuming completeness of `X`), together with existence of
   least-squares and normal-equation solutions.

## Main declarations

* `Papers.arxiv_2609_11960.phiAdjoint`, `Papers.arxiv_2609_11960.phiAdjoint_def`,
  `Papers.arxiv_2609_11960.phiAdjoint_apply_apply`,
  `Papers.arxiv_2609_11960.opNorm_phiAdjoint_apply_le`,
  `Papers.arxiv_2609_11960.opNorm_phiAdjoint_le`: continuous linear adjoint
  `InnerEuclideanSpace c →L[ℝ] StrongDual ℝ X` of `phiOp φ c` and its operator norm bounds.
* `Papers.arxiv_2609_11960.normalDualOp`, `Papers.arxiv_2609_11960.normalDualOp_def`,
  `Papers.arxiv_2609_11960.normalDualOp_apply`, `Papers.arxiv_2609_11960.normalDualOp_apply_apply`:
  composite normal operator `(phiAdjoint φ c).comp (phiOp φ c) : X →L[ℝ] StrongDual ℝ X`.
* `Papers.arxiv_2609_11960.phiAdjoint_weighted_eq`,
  `Papers.arxiv_2609_11960.normalDualOp_weighted_eq`:
  explicit finite-sum formulas under `weightedInnerCore hw`.
* `Papers.arxiv_2609_11960.ker_phiAdjoint_eq_orthogonal_range`,
  `Papers.arxiv_2609_11960.ker_normalDualOp_eq_ker_phiOp`: kernel and orthogonal complement
  identities.
* `Papers.arxiv_2609_11960.phiOp_eq_starProjection_iff_normal_eq`,
  `Papers.arxiv_2609_11960.forall_norm_sub_le_iff_phiOp_eq_starProjection`,
  `Papers.arxiv_2609_11960.forall_norm_sub_le_iff_normal_eq`,
  `Papers.arxiv_2609_11960.isGLB_norm_sub_phiOp_iff_normal_eq`,
  `Papers.arxiv_2609_11960.norm_sub_eq_sInf_iff_normal_eq`,
  `Papers.arxiv_2609_11960.exists_isLeastSquares_phiOp`,
  `Papers.arxiv_2609_11960.exists_normal_eq`: characterization and existence of least-squares and
  normal-equation solutions.

## Source correspondence

* `FDR.tex`, Section 3, Theorem `\label{Th-adj}` (`lines 330–337`):
  `Papers.arxiv_2609_11960.phiAdjoint`, `Papers.arxiv_2609_11960.phiAdjoint_def`,
  `Papers.arxiv_2609_11960.phiAdjoint_apply_apply`,
  `Papers.arxiv_2609_11960.opNorm_phiAdjoint_apply_le`,
  `Papers.arxiv_2609_11960.opNorm_phiAdjoint_le`, `Papers.arxiv_2609_11960.normalDualOp`,
  `Papers.arxiv_2609_11960.normalDualOp_def`, `Papers.arxiv_2609_11960.normalDualOp_apply`,
  `Papers.arxiv_2609_11960.normalDualOp_apply_apply`.
* `FDR.tex`, Section 3, Theorem `\label{adj}` (`lines 340–357`):
  `Papers.arxiv_2609_11960.phiAdjoint_weighted_eq`,
  `Papers.arxiv_2609_11960.normalDualOp_weighted_eq`.
* `FDR.tex`, Section 3, Lemma `\label{lem-adj}` (`lines 361–375`):
  `Papers.arxiv_2609_11960.ker_phiAdjoint_eq_orthogonal_range`,
  `Papers.arxiv_2609_11960.ker_normalDualOp_eq_ker_phiOp`.
* `FDR.tex`, Section 3, Theorem `\label{Th-LS}` (`lines 379–398`):
  `Papers.arxiv_2609_11960.phiOp_eq_starProjection_iff_normal_eq`,
  `Papers.arxiv_2609_11960.forall_norm_sub_le_iff_phiOp_eq_starProjection`,
  `Papers.arxiv_2609_11960.forall_norm_sub_le_iff_normal_eq`,
  `Papers.arxiv_2609_11960.isGLB_norm_sub_phiOp_iff_normal_eq`,
  `Papers.arxiv_2609_11960.norm_sub_eq_sInf_iff_normal_eq`,
  `Papers.arxiv_2609_11960.exists_isLeastSquares_phiOp`,
  `Papers.arxiv_2609_11960.exists_normal_eq`.

## Formalization Notes

None. (The proofs of `\label{lem-adj}` and `\label{Th-LS}` write `\R_w^n` informally for `ℝⁿ`
equipped with an arbitrary inner product, and `\label{adj}` inherits weight positivity `0 < w i`
from `\label{ip-n}`; all statements are formalized at full generality.)
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2609_11960

section Adjoint

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}

/-- The adjoint `Φ* : InnerEuclideanSpace c →L[ℝ] StrongDual ℝ X` of `phiOp φ c`, obtained by
precomposing the Riesz representation isomorphism on `InnerEuclideanSpace c` with `phiOp φ c`. -/
def phiAdjoint (φ : Fin n → StrongDual ℝ X) (c : InnerProductSpace.Core ℝ (Fin n → ℝ)) :
    InnerEuclideanSpace c →L[ℝ] StrongDual ℝ X :=
  (ContinuousLinearMap.precomp ℝ (phiOp φ c)).comp
    (InnerProductSpace.toDual ℝ
      (InnerEuclideanSpace c)).toContinuousLinearEquiv.toContinuousLinearMap

/-- Definitional formula for `phiAdjoint` as precomposition of `InnerProductSpace.toDual` with
`phiOp φ c`. -/
lemma phiAdjoint_def (φ : Fin n → StrongDual ℝ X) (c : InnerProductSpace.Core ℝ (Fin n → ℝ)) :
    phiAdjoint φ c =
      (ContinuousLinearMap.precomp ℝ (phiOp φ c)).comp
        (InnerProductSpace.toDual ℝ
          (InnerEuclideanSpace c)).toContinuousLinearEquiv.toContinuousLinearMap :=
  rfl

/-- Duality pairing characterization of `phiAdjoint`: `phiAdjoint φ c u f = ⟪phiOp φ c f, u⟫_ℝ`.
-/
@[simp, grind =]
lemma phiAdjoint_apply_apply (φ : Fin n → StrongDual ℝ X)
    (c : InnerProductSpace.Core ℝ (Fin n → ℝ)) (u : InnerEuclideanSpace c) (f : X) :
    phiAdjoint φ c u f = ⟪phiOp φ c f, u⟫_ℝ := by
  rw [phiAdjoint_def]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    InnerProductSpace.toDual_apply_apply]
  exact real_inner_comm _ _

/-- Pointwise operator-norm bound `‖phiAdjoint φ c u‖ ≤ ‖phiOp φ c‖ * ‖u‖`. -/
theorem opNorm_phiAdjoint_apply_le (φ : Fin n → StrongDual ℝ X)
    (c : InnerProductSpace.Core ℝ (Fin n → ℝ)) (u : InnerEuclideanSpace c) :
    ‖phiAdjoint φ c u‖ ≤ ‖phiOp φ c‖ * ‖u‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  rw [phiAdjoint_apply_apply]
  calc
    ‖⟪phiOp φ c f, u⟫_ℝ‖ ≤ ‖phiOp φ c f‖ * ‖u‖ := norm_inner_le_norm _ _
    _ ≤ (‖phiOp φ c‖ * ‖f‖) * ‖u‖ := by
      gcongr
      exact (phiOp φ c).le_opNorm f
    _ = ‖phiOp φ c‖ * ‖u‖ * ‖f‖ := by ring

/-- Operator-norm bound `‖phiAdjoint φ c‖ ≤ ‖phiOp φ c‖`. -/
theorem opNorm_phiAdjoint_le (φ : Fin n → StrongDual ℝ X)
    (c : InnerProductSpace.Core ℝ (Fin n → ℝ)) :
    ‖phiAdjoint φ c‖ ≤ ‖phiOp φ c‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (phiOp φ c)) (opNorm_phiAdjoint_apply_le φ c)

/-- The composite normal operator `Φ* ∘ Φ : X →L[ℝ] StrongDual ℝ X` associated with `phiOp φ c`
and `phiAdjoint φ c`. -/
def normalDualOp (φ : Fin n → StrongDual ℝ X) (c : InnerProductSpace.Core ℝ (Fin n → ℝ)) :
    X →L[ℝ] StrongDual ℝ X :=
  (phiAdjoint φ c).comp (phiOp φ c)

/-- Definitional unfolding lemma for `normalDualOp`. -/
lemma normalDualOp_def (φ : Fin n → StrongDual ℝ X)
    (c : InnerProductSpace.Core ℝ (Fin n → ℝ)) :
    normalDualOp φ c = (phiAdjoint φ c).comp (phiOp φ c) :=
  rfl

/-- Pointwise evaluation of `normalDualOp φ c` at `f : X`. -/
@[simp, grind =]
lemma normalDualOp_apply (φ : Fin n → StrongDual ℝ X)
    (c : InnerProductSpace.Core ℝ (Fin n → ℝ)) (f : X) :
    normalDualOp φ c f = phiAdjoint φ c (phiOp φ c f) :=
  rfl

/-- Bilinear pairing evaluation of `normalDualOp φ c`:
`normalDualOp φ c f g = ⟪phiOp φ c g, phiOp φ c f⟫_ℝ`. -/
lemma normalDualOp_apply_apply (φ : Fin n → StrongDual ℝ X)
    (c : InnerProductSpace.Core ℝ (Fin n → ℝ)) (f g : X) :
    normalDualOp φ c f g = ⟪phiOp φ c g, phiOp φ c f⟫_ℝ := by
  simp

end Adjoint

section WeightedAdjoint

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}

/-- Under the weighted inner product `weightedInnerCore hw`, `phiAdjoint` acts on `u` as the
weighted linear combination `∑ j, (w j * u.ofCore j) • φ j` in `StrongDual ℝ X`. -/
theorem phiAdjoint_weighted_eq (φ : Fin n → StrongDual ℝ X) {w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (u : InnerEuclideanSpace (weightedInnerCore hw)) :
    phiAdjoint φ (weightedInnerCore hw) u = ∑ j : Fin n, (w j * u.ofCore j) • φ j := by
  ext f
  rw [phiAdjoint_apply_apply, weightedInner_apply hw]
  simp only [ofCore_phiOp_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Under the weighted inner product `weightedInnerCore hw`, `normalDualOp` acts on `f : X` as
`∑ j, (w j * φ j f) • φ j` in `StrongDual ℝ X`. -/
theorem normalDualOp_weighted_eq (φ : Fin n → StrongDual ℝ X) {w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (f : X) :
    normalDualOp φ (weightedInnerCore hw) f = ∑ j : Fin n, (w j * φ j f) • φ j := by
  rw [normalDualOp_apply, phiAdjoint_weighted_eq]
  simp

end WeightedAdjoint

section KernelAndLeastSquares

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}

/-- The kernel of `phiAdjoint φ c` equals the orthogonal complement of the range of `phiOp φ c`.
-/
theorem ker_phiAdjoint_eq_orthogonal_range (φ : Fin n → StrongDual ℝ X)
    (c : InnerProductSpace.Core ℝ (Fin n → ℝ)) :
    LinearMap.ker (phiAdjoint φ c : InnerEuclideanSpace c →ₗ[ℝ] StrongDual ℝ X) =
      (LinearMap.range (phiOp φ c : X →ₗ[ℝ] InnerEuclideanSpace c))ᗮ := by
  ext u
  rw [LinearMap.mem_ker, Submodule.mem_orthogonal]
  change phiAdjoint φ c u = 0 ↔
    ∀ v ∈ LinearMap.range (phiOp φ c : X →ₗ[ℝ] InnerEuclideanSpace c), ⟪v, u⟫_ℝ = 0
  constructor
  · intro hu v hv
    obtain ⟨f, rfl⟩ := hv
    have huf := DFunLike.congr_fun hu f
    simpa using huf
  · intro hu
    ext f
    simpa using hu (phiOp φ c f) ⟨f, rfl⟩

/-- The kernel of the normal operator `normalDualOp φ c` equals the kernel of `phiOp φ c`. -/
theorem ker_normalDualOp_eq_ker_phiOp (φ : Fin n → StrongDual ℝ X)
    (c : InnerProductSpace.Core ℝ (Fin n → ℝ)) :
    LinearMap.ker (normalDualOp φ c : X →ₗ[ℝ] StrongDual ℝ X) =
      LinearMap.ker (phiOp φ c : X →ₗ[ℝ] InnerEuclideanSpace c) := by
  ext f
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  change normalDualOp φ c f = 0 ↔ phiOp φ c f = 0
  constructor
  · intro hf
    have hker : phiOp φ c f ∈
        LinearMap.ker (phiAdjoint φ c : InnerEuclideanSpace c →ₗ[ℝ] StrongDual ℝ X) :=
      hf
    rw [ker_phiAdjoint_eq_orthogonal_range] at hker
    have hdisj :
        Disjoint (LinearMap.range (phiOp φ c : X →ₗ[ℝ] InnerEuclideanSpace c))
          (LinearMap.range (phiOp φ c : X →ₗ[ℝ] InnerEuclideanSpace c))ᗮ :=
      (isCompl_range_phiOp_orthogonal φ c).disjoint
    exact (Submodule.disjoint_def.mp hdisj) (phiOp φ c f) ⟨f, rfl⟩ hker
  · intro hf
    rw [normalDualOp_apply, hf, map_zero]

/-- On an arbitrary real normed linear space `X`, `phiOp φ c f` equals the orthogonal projection
of `ξ` onto `R(phiOp φ c)` if and only if `f` solves the normal equation
`normalDualOp φ c f = phiAdjoint φ c ξ`. -/
theorem phiOp_eq_starProjection_iff_normal_eq (φ : Fin n → StrongDual ℝ X)
    (c : InnerProductSpace.Core ℝ (Fin n → ℝ)) (f : X) (ξ : InnerEuclideanSpace c) :
    phiOp φ c f =
        (LinearMap.range (phiOp φ c : X →ₗ[ℝ] InnerEuclideanSpace c)).starProjection ξ ↔
      normalDualOp φ c f = phiAdjoint φ c ξ := by
  let R := LinearMap.range (phiOp φ c : X →ₗ[ℝ] InnerEuclideanSpace c)
  have hmem : phiOp φ c f ∈ R := ⟨f, rfl⟩
  calc
    phiOp φ c f = R.starProjection ξ ↔ R.starProjection (phiOp φ c f - ξ) = 0 := by
      rw [map_sub, R.starProjection_eq_self_iff.mpr hmem, sub_eq_zero]
    _ ↔ phiOp φ c f - ξ ∈ R.starProjection.ker := LinearMap.mem_ker.symm
    _ ↔ phiOp φ c f - ξ ∈ Rᗮ := by rw [Submodule.ker_starProjection]
    _ ↔ phiOp φ c f - ξ ∈
        LinearMap.ker (phiAdjoint φ c : InnerEuclideanSpace c →ₗ[ℝ] StrongDual ℝ X) := by
      rw [ker_phiAdjoint_eq_orthogonal_range]
    _ ↔ phiAdjoint φ c (phiOp φ c f - ξ) = 0 := LinearMap.mem_ker
    _ ↔ normalDualOp φ c f = phiAdjoint φ c ξ := by
      rw [map_sub, sub_eq_zero, normalDualOp_apply]

/-- `f : X` minimizes `‖phiOp φ c h - ξ‖` over all `h : X` if and only if `phiOp φ c f` equals the
orthogonal projection of `ξ` onto the range of `phiOp φ c`. -/
theorem forall_norm_sub_le_iff_phiOp_eq_starProjection (φ : Fin n → StrongDual ℝ X)
    (c : InnerProductSpace.Core ℝ (Fin n → ℝ)) (f : X) (ξ : InnerEuclideanSpace c) :
    (∀ h : X, ‖phiOp φ c f - ξ‖ ≤ ‖phiOp φ c h - ξ‖) ↔
      phiOp φ c f =
        (LinearMap.range (phiOp φ c : X →ₗ[ℝ] InnerEuclideanSpace c)).starProjection ξ := by
  let R := LinearMap.range (phiOp φ c : X →ₗ[ℝ] InnerEuclideanSpace c)
  have hbdd : BddBelow (Set.range fun w : R ↦ ‖ξ - (w : InnerEuclideanSpace c)‖) :=
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
  constructor
  · intro hmin
    have hmem : phiOp φ c f ∈ R := ⟨f, rfl⟩
    have hiInf : ‖ξ - phiOp φ c f‖ = ⨅ w : R, ‖ξ - (w : InnerEuclideanSpace c)‖ := by
      refine le_antisymm ?_ (ciInf_le hbdd ⟨phiOp φ c f, hmem⟩)
      refine le_ciInf fun w ↦ ?_
      obtain ⟨h, hh⟩ := w.2
      rw [← hh, norm_sub_rev, norm_sub_rev ξ]
      exact hmin h
    have horth : ∀ w ∈ R, ⟪ξ - phiOp φ c f, w⟫_ℝ = 0 :=
      (R.norm_eq_iInf_iff_inner_eq_zero hmem).mp hiInf
    exact (R.eq_starProjection_of_mem_of_inner_eq_zero hmem horth).symm
  · intro hproj h
    rw [hproj, norm_sub_rev, R.starProjection_minimal ξ, norm_sub_rev (phiOp φ c h) ξ]
    exact ciInf_le hbdd ⟨phiOp φ c h, ⟨h, rfl⟩⟩

/-- `f : X` minimizes `‖phiOp φ c h - ξ‖` over all `h : X` if and only if `f` satisfies the
normal equation `normalDualOp φ c f = phiAdjoint φ c ξ`. -/
theorem forall_norm_sub_le_iff_normal_eq (φ : Fin n → StrongDual ℝ X)
    (c : InnerProductSpace.Core ℝ (Fin n → ℝ)) (f : X) (ξ : InnerEuclideanSpace c) :
    (∀ h : X, ‖phiOp φ c f - ξ‖ ≤ ‖phiOp φ c h - ξ‖) ↔
      normalDualOp φ c f = phiAdjoint φ c ξ := by
  rw [forall_norm_sub_le_iff_phiOp_eq_starProjection, phiOp_eq_starProjection_iff_normal_eq]

private lemma range_norm_sub_nonempty (φ : Fin n → StrongDual ℝ X)
    (c : InnerProductSpace.Core ℝ (Fin n → ℝ)) (ξ : InnerEuclideanSpace c) :
    (Set.range fun h : X ↦ ‖phiOp φ c h - ξ‖).Nonempty :=
  ⟨‖phiOp φ c 0 - ξ‖, 0, rfl⟩

private lemma range_norm_sub_bddBelow (φ : Fin n → StrongDual ℝ X)
    (c : InnerProductSpace.Core ℝ (Fin n → ℝ)) (ξ : InnerEuclideanSpace c) :
    BddBelow (Set.range fun h : X ↦ ‖phiOp φ c h - ξ‖) :=
  ⟨0, fun _ ⟨_, hh⟩ ↦ hh ▸ norm_nonneg _⟩

/-- `‖phiOp φ c f - ξ‖` is the greatest lower bound of `Set.range fun h : X ↦ ‖phiOp φ c h - ξ‖`
if and only if `normalDualOp φ c f = phiAdjoint φ c ξ`. -/
theorem isGLB_norm_sub_phiOp_iff_normal_eq (φ : Fin n → StrongDual ℝ X)
    (c : InnerProductSpace.Core ℝ (Fin n → ℝ)) (f : X) (ξ : InnerEuclideanSpace c) :
    IsGLB (Set.range fun h : X ↦ ‖phiOp φ c h - ξ‖) ‖phiOp φ c f - ξ‖ ↔
      normalDualOp φ c f = phiAdjoint φ c ξ := by
  rw [← forall_norm_sub_le_iff_normal_eq]
  constructor
  · intro hglb h
    exact hglb.1 ⟨h, rfl⟩
  · intro hmin
    refine ⟨?_, ?_⟩
    · rintro _ ⟨h, rfl⟩
      exact hmin h
    · intro b hb
      exact hb ⟨f, rfl⟩

/-- `f : X` attains `‖phiOp φ c f - ξ‖ = sInf (Set.range fun h : X ↦ ‖phiOp φ c h - ξ‖)` if and
only if `normalDualOp φ c f = phiAdjoint φ c ξ`. -/
theorem norm_sub_eq_sInf_iff_normal_eq (φ : Fin n → StrongDual ℝ X)
    (c : InnerProductSpace.Core ℝ (Fin n → ℝ)) (f : X) (ξ : InnerEuclideanSpace c) :
    ‖phiOp φ c f - ξ‖ = sInf (Set.range fun h : X ↦ ‖phiOp φ c h - ξ‖) ↔
      normalDualOp φ c f = phiAdjoint φ c ξ := by
  rw [← isGLB_norm_sub_phiOp_iff_normal_eq]
  constructor
  · intro heq
    rw [heq]
    exact Real.isGLB_sInf (range_norm_sub_nonempty φ c ξ) (range_norm_sub_bddBelow φ c ξ)
  · intro hglb
    exact (hglb.csInf_eq (range_norm_sub_nonempty φ c ξ)).symm

/-- For every `ξ : InnerEuclideanSpace c` (without assuming completeness of `X`), the normal
equation `normalDualOp φ c f = phiAdjoint φ c ξ` admits a solution `f : X`. -/
theorem exists_normal_eq (φ : Fin n → StrongDual ℝ X)
    (c : InnerProductSpace.Core ℝ (Fin n → ℝ)) (ξ : InnerEuclideanSpace c) :
    ∃ f : X, normalDualOp φ c f = phiAdjoint φ c ξ := by
  let R := LinearMap.range (phiOp φ c : X →ₗ[ℝ] InnerEuclideanSpace c)
  obtain ⟨f, hf⟩ := R.starProjection_apply_mem ξ
  exact ⟨f, (phiOp_eq_starProjection_iff_normal_eq φ c f ξ).mp hf⟩

/-- For every `ξ : InnerEuclideanSpace c` (without assuming completeness of `X`), there exists a
least-squares solution `f : X` minimizing `‖phiOp φ c h - ξ‖` over `h : X`. -/
theorem exists_isLeastSquares_phiOp (φ : Fin n → StrongDual ℝ X)
    (c : InnerProductSpace.Core ℝ (Fin n → ℝ)) (ξ : InnerEuclideanSpace c) :
    ∃ f : X,
      ‖phiOp φ c f - ξ‖ = sInf (Set.range fun h : X ↦ ‖phiOp φ c h - ξ‖) ∧
        ∀ h : X, ‖phiOp φ c f - ξ‖ ≤ ‖phiOp φ c h - ξ‖ := by
  obtain ⟨f, hf⟩ := exists_normal_eq φ c ξ
  exact ⟨f, (norm_sub_eq_sInf_iff_normal_eq φ c f ξ).mpr hf,
    (forall_norm_sub_le_iff_normal_eq φ c f ξ).mpr hf⟩

end KernelAndLeastSquares

end Papers.arxiv_2609_11960
