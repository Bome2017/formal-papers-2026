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

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import Papers.arxiv_2609_11960.DualAdjointAndLeastSquares
public import Papers.arxiv_2609_11960.DualSurjectivity

/-!
# Subspace Decomposition, Splitting Norm, and Unique Generalized Solution

Formalizes the biorthogonal projection, direct-sum decomposition, splitting norm `‖·‖₀`, unique
generalized solution `f†`, and Hilbert-space Moore–Penrose specialization from Section 4 of
M. Thamban Nair, *A Finite Data Based Regularization in a Normed Linear Space Setting*
(`FDR.tex`, `arXiv:2609.11960`):

1. **Biorthogonal projection `Papers.arxiv_2609_11960.projQ`**: given a spanning dual family
   `ψ : Fin k → StrongDual ℝ X` with
   `Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ)` and a biorthogonal tuple
   `h : Fin k → X`, constructs `Q f = ∑ i, ψ i f • h i` as a continuous linear idempotent with
   range `X₀ = Submodule.span ℝ (Set.range h)`, kernel `N(Φ)`, direct-sum decomposition
   `X = N(Φ) ⊕ X₀`, invariance `Φ (Q f) = Φ f`, and `R(Φ) = Φ '' X₀`.
2. **Splitting norm `Papers.arxiv_2609_11960.splittingNorm` and generalized solution
   `Papers.arxiv_2609_11960.generalizedSol`**: constructs the unique decomposition `f = g + h₀` in
   `N(Φ) × X₀`, proves all normed-space axioms and norm equivalence bounds for
   `‖f‖₀ = ‖f - Q f‖ + ‖Q f‖`, establishes existence and uniqueness of `f† ∈ X₀` solving
   `Φ* Φ f† = Φ* ξ`, and characterizes `f†` as the unique normal-equation solution minimizing
   `‖·‖₀`.
3. **Hilbert-space Moore–Penrose specialization**: when `X` is a complete real inner product space
   and `X₀ = N(Φ)ᗮ`, identifies `generalizedSol` with `ContinuousLinearMap.moorePenrose` of `Φ`,
   shows that such a biorthogonal basis `h` spanning `N(Φ)ᗮ` always exists for any linearly
   independent spanning `ψ`, and exhibits a non-surjective witness on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Papers.arxiv_2609_11960.projQ`, `Papers.arxiv_2609_11960.projQ_def`,
  `Papers.arxiv_2609_11960.projQ_apply`,
  `Papers.arxiv_2609_11960.projQ_apply_mem_span`,
  `Papers.arxiv_2609_11960.projQ_eq_self_of_mem_span`,
  `Papers.arxiv_2609_11960.projQ_projQ`, `Papers.arxiv_2609_11960.isIdempotentElem_projQ`,
  `Papers.arxiv_2609_11960.range_projQ_eq_span`, `Papers.arxiv_2609_11960.ker_projQ_eq_iInf_ker`,
  `Papers.arxiv_2609_11960.ker_projQ_eq_ker_phiOp`,
  `Papers.arxiv_2609_11960.isCompl_ker_phiOp_span`,
  `Papers.arxiv_2609_11960.phiOp_projQ`, `Papers.arxiv_2609_11960.range_phiOp_eq_map_span`,
  `Papers.arxiv_2609_11960.range_phiOp_eq_image_span`.
* `Papers.arxiv_2609_11960.existsUnique_decomp_ker_add_span`,
  `Papers.arxiv_2609_11960.splittingNorm`,
  `Papers.arxiv_2609_11960.splittingNorm_def`, `Papers.arxiv_2609_11960.splittingNorm_nonneg`,
  `Papers.arxiv_2609_11960.splittingNorm_zero`,
  `Papers.arxiv_2609_11960.splittingNorm_eq_zero_iff`,
  `Papers.arxiv_2609_11960.splittingNorm_smul`, `Papers.arxiv_2609_11960.splittingNorm_neg`,
  `Papers.arxiv_2609_11960.splittingNorm_add_le`, `Papers.arxiv_2609_11960.norm_le_splittingNorm`,
  `Papers.arxiv_2609_11960.splittingNorm_le_mul_norm`,
  `Papers.arxiv_2609_11960.splittingNorm_eq_of_decomp`,
  `Papers.arxiv_2609_11960.splittingNorm_eq_norm_of_mem_span`.
* `Papers.arxiv_2609_11960.existsUnique_generalizedSol`,
  `Papers.arxiv_2609_11960.generalizedSol`,
  `Papers.arxiv_2609_11960.generalizedSol_def`, `Papers.arxiv_2609_11960.generalizedSol_mem_span`,
  `Papers.arxiv_2609_11960.generalizedSol_normal_eq`,
  `Papers.arxiv_2609_11960.generalizedSol_isLeastSquares`,
  `Papers.arxiv_2609_11960.norm_sub_phiOp_generalizedSol_eq_sInf`,
  `Papers.arxiv_2609_11960.generalizedSol_eq_projQ_of_normal_eq`,
  `Papers.arxiv_2609_11960.eq_generalizedSol_of_mem_span_of_normal_eq`,
  `Papers.arxiv_2609_11960.splittingNorm_generalizedSol_le`,
  `Papers.arxiv_2609_11960.splittingNorm_eq_generalizedSol_iff`,
  `Papers.arxiv_2609_11960.isGLB_splittingNorm_generalizedSol`,
  `Papers.arxiv_2609_11960.splittingNorm_generalizedSol_eq_sInf`,
  `Papers.arxiv_2609_11960.existsUnique_min_splittingNorm_normal_eq`.
* `Papers.arxiv_2609_11960.generalizedSol_eq_moorePenrose`,
  `Papers.arxiv_2609_11960.exists_biorthogonal_span_eq_orthogonal_ker`,
  `Papers.arxiv_2609_11960.exists_subspaceDecomposition_witness_finTwo`.

## Source correspondence

* `FDR.tex`, Section 4, Equation `\label{gen-proj}` and Theorem
  `\label{projection}` (`lines 424–445`): `Papers.arxiv_2609_11960.projQ`,
  `Papers.arxiv_2609_11960.projQ_def`, `Papers.arxiv_2609_11960.projQ_apply`,
  `Papers.arxiv_2609_11960.projQ_apply_mem_span`,
  `Papers.arxiv_2609_11960.projQ_eq_self_of_mem_span`,
  `Papers.arxiv_2609_11960.projQ_projQ`, `Papers.arxiv_2609_11960.isIdempotentElem_projQ`,
  `Papers.arxiv_2609_11960.range_projQ_eq_span`, `Papers.arxiv_2609_11960.ker_projQ_eq_iInf_ker`,
  `Papers.arxiv_2609_11960.ker_projQ_eq_ker_phiOp`,
  `Papers.arxiv_2609_11960.isCompl_ker_phiOp_span`,
  `Papers.arxiv_2609_11960.phiOp_projQ`, `Papers.arxiv_2609_11960.range_phiOp_eq_map_span`,
  `Papers.arxiv_2609_11960.range_phiOp_eq_image_span`.
* `FDR.tex`, Section 4, Theorem `\label{LS-2}` (`lines 449–486`):
  `Papers.arxiv_2609_11960.existsUnique_decomp_ker_add_span`,
  `Papers.arxiv_2609_11960.splittingNorm`,
  `Papers.arxiv_2609_11960.splittingNorm_def`, `Papers.arxiv_2609_11960.splittingNorm_nonneg`,
  `Papers.arxiv_2609_11960.splittingNorm_zero`,
  `Papers.arxiv_2609_11960.splittingNorm_eq_zero_iff`,
  `Papers.arxiv_2609_11960.splittingNorm_smul`, `Papers.arxiv_2609_11960.splittingNorm_neg`,
  `Papers.arxiv_2609_11960.splittingNorm_add_le`, `Papers.arxiv_2609_11960.norm_le_splittingNorm`,
  `Papers.arxiv_2609_11960.splittingNorm_le_mul_norm`,
  `Papers.arxiv_2609_11960.splittingNorm_eq_of_decomp`,
  `Papers.arxiv_2609_11960.splittingNorm_eq_norm_of_mem_span`,
  `Papers.arxiv_2609_11960.existsUnique_generalizedSol`,
  `Papers.arxiv_2609_11960.generalizedSol`,
  `Papers.arxiv_2609_11960.generalizedSol_def`, `Papers.arxiv_2609_11960.generalizedSol_mem_span`,
  `Papers.arxiv_2609_11960.generalizedSol_normal_eq`,
  `Papers.arxiv_2609_11960.generalizedSol_isLeastSquares`,
  `Papers.arxiv_2609_11960.norm_sub_phiOp_generalizedSol_eq_sInf`,
  `Papers.arxiv_2609_11960.generalizedSol_eq_projQ_of_normal_eq`,
  `Papers.arxiv_2609_11960.eq_generalizedSol_of_mem_span_of_normal_eq`,
  `Papers.arxiv_2609_11960.splittingNorm_generalizedSol_le`,
  `Papers.arxiv_2609_11960.splittingNorm_eq_generalizedSol_iff`,
  `Papers.arxiv_2609_11960.isGLB_splittingNorm_generalizedSol`,
  `Papers.arxiv_2609_11960.splittingNorm_generalizedSol_eq_sInf`,
  `Papers.arxiv_2609_11960.existsUnique_min_splittingNorm_normal_eq`.
* `FDR.tex`, Section 4, final remark (`lines 487–489`):
  `Papers.arxiv_2609_11960.generalizedSol_eq_moorePenrose`,
  `Papers.arxiv_2609_11960.exists_biorthogonal_span_eq_orthogonal_ker`.

## Formalization Notes

- **Section 4, Hilbert-space Moore–Penrose remark (`FDR.tex`, lines 487–489)**: the remark states
  that when $\mathcal{X}$ is a Hilbert space, the generalized solution $f^\dagger \in \mathcal{X}_0$
  coincides with the Moore–Penrose pseudoinverse $\Phi^\dagger(\xi)$. Because an arbitrary
  biorthogonal tuple $h_1, \dots, h_k \in \mathcal{X}$ need not span $N(\Phi)^\perp$, this
  identification requires the subspace alignment $\mathcal{X}_0 = N(\Phi)^\perp$. Theorem
  `Papers.arxiv_2609_11960.generalizedSol_eq_moorePenrose` records that hypothesis explicitly, and
  `Papers.arxiv_2609_11960.exists_biorthogonal_span_eq_orthogonal_ker` proves that such a
  biorthogonal tuple $h$ always exists in any complete real inner product space.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2609_11960

section Projection

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Biorthogonal projection operator `Q : X →L[ℝ] X` associated to a family of functionals
`ψ : Fin k → StrongDual ℝ X` and vectors `h : Fin k → X`, defined by
`Q f = ∑ i, ψ i f • h i`. -/
def projQ {k : ℕ} (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X) : X →L[ℝ] X :=
  ∑ i : Fin k, (ψ i).smulRight (h i)

/-- Definitional unfolding lemma for `Papers.arxiv_2609_11960.projQ`. -/
lemma projQ_def {k : ℕ} (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X) :
    projQ ψ h = ∑ i : Fin k, (ψ i).smulRight (h i) :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2609_11960.projQ`:
`projQ ψ h f = ∑ i : Fin k, ψ i f • h i`. -/
@[simp, grind =]
lemma projQ_apply {k : ℕ} (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X) (f : X) :
    projQ ψ h f = ∑ i : Fin k, ψ i f • h i := by
  rw [projQ_def]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply]

/-- Every value `projQ ψ h f` lies in `Submodule.span ℝ (Set.range h)`. -/
theorem projQ_apply_mem_span {k : ℕ} (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X) (f : X) :
    projQ ψ h f ∈ Submodule.span ℝ (Set.range h) := by
  rw [projQ_apply]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (ψ i f) (Submodule.subset_span ⟨i, rfl⟩)

private lemma projQ_apply_generator {k : ℕ} (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0) (j : Fin k) :
    projQ ψ h (h j) = h j := by
  rw [projQ_apply]
  simp only [hbiorth, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- Under biorthogonality `ψ i (h j) = δ_{ij}`, `projQ ψ h` acts as the identity on
`Submodule.span ℝ (Set.range h)`. -/
theorem projQ_eq_self_of_mem_span {k : ℕ} (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0) {f : X}
    (hf : f ∈ Submodule.span ℝ (Set.range h)) :
    projQ ψ h f = f := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hf
  simp only [map_sum, map_smul, projQ_apply_generator ψ h hbiorth]

/-- Under biorthogonality, `projQ ψ h` is idempotent pointwise: `Q (Q f) = Q f`. -/
theorem projQ_projQ {k : ℕ} (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0) (f : X) :
    projQ ψ h (projQ ψ h f) = projQ ψ h f :=
  projQ_eq_self_of_mem_span ψ h hbiorth (projQ_apply_mem_span ψ h f)

/-- Under biorthogonality, `projQ ψ h : X →L[ℝ] X` is an idempotent element (`Q * Q = Q`). -/
theorem isIdempotentElem_projQ {k : ℕ} (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0) :
    IsIdempotentElem (projQ ψ h) := by
  ext f
  exact projQ_projQ ψ h hbiorth f

/-- Under biorthogonality, the range of `projQ ψ h` equals `Submodule.span ℝ (Set.range h)`. -/
theorem range_projQ_eq_span {k : ℕ} (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0) :
    LinearMap.range (projQ ψ h : X →ₗ[ℝ] X) = Submodule.span ℝ (Set.range h) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨f, rfl⟩
    exact projQ_apply_mem_span ψ h f
  · intro f hf
    exact ⟨f, projQ_eq_self_of_mem_span ψ h hbiorth hf⟩

/-- Under biorthogonality, the kernel of `projQ ψ h` equals the intersection of the kernels
of the dual functionals `ψ i`. -/
theorem ker_projQ_eq_iInf_ker {k : ℕ} (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0) :
    LinearMap.ker (projQ ψ h : X →ₗ[ℝ] X) = ⨅ i : Fin k, LinearMap.ker (ψ i : X →ₗ[ℝ] ℝ) := by
  ext f
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_iInf]
  constructor
  · intro hf j
    have hj := congrArg (ψ j) hf
    rw [map_zero, projQ_apply, map_sum] at hj
    simp only [map_smul, smul_eq_mul, hbiorth, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hj
    exact hj
  · intro hf
    rw [projQ_apply]
    simp only [hf, zero_smul, Finset.sum_const_zero]

private lemma iInf_ker_le_of_span_le {n k : ℕ}
    (φ : Fin n → StrongDual ℝ X) (ψ : Fin k → StrongDual ℝ X)
    (hsub : Submodule.span ℝ (Set.range ψ) ≤ Submodule.span ℝ (Set.range φ)) :
    (⨅ j : Fin n, LinearMap.ker (φ j : X →ₗ[ℝ] ℝ)) ≤
      ⨅ i : Fin k, LinearMap.ker (ψ i : X →ₗ[ℝ] ℝ) := by
  intro f hf
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hf ⊢
  intro i
  have hi : ψ i ∈ Submodule.span ℝ (Set.range φ) := hsub (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hi
  have heval := DFunLike.congr_fun ha f
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul] at heval
  rw [← heval]
  simp only [hf, mul_zero, Finset.sum_const_zero]

private lemma iInf_ker_eq_of_span_eq {n k : ℕ}
    (φ : Fin n → StrongDual ℝ X) (ψ : Fin k → StrongDual ℝ X)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ)) :
    (⨅ i : Fin k, LinearMap.ker (ψ i : X →ₗ[ℝ] ℝ)) =
      ⨅ j : Fin n, LinearMap.ker (φ j : X →ₗ[ℝ] ℝ) :=
  le_antisymm (iInf_ker_le_of_span_le ψ φ hspan.symm.le) (iInf_ker_le_of_span_le φ ψ hspan.le)

/-- Under biorthogonality of `(ψ, h)` and equality of dual spans
`Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ)`, the kernel of `projQ ψ h`
equals the kernel of `phiOp φ c`. -/
theorem ker_projQ_eq_ker_phiOp {n k : ℕ}
    (φ : Fin n → StrongDual ℝ X) (c : InnerProductSpace.Core ℝ (Fin n → ℝ))
    (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ)) :
    LinearMap.ker (projQ ψ h : X →ₗ[ℝ] X) =
      LinearMap.ker (phiOp φ c : X →ₗ[ℝ] InnerEuclideanSpace c) := by
  rw [ker_projQ_eq_iInf_ker ψ h hbiorth, ker_phiOp_eq_iInf_ker φ c,
    iInf_ker_eq_of_span_eq φ ψ hspan]

private lemma sub_projQ_mem_ker_phiOp {n k : ℕ}
    (φ : Fin n → StrongDual ℝ X) (c : InnerProductSpace.Core ℝ (Fin n → ℝ))
    (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ))
    (f : X) :
    f - projQ ψ h f ∈ LinearMap.ker (phiOp φ c : X →ₗ[ℝ] InnerEuclideanSpace c) := by
  rw [← ker_projQ_eq_ker_phiOp φ c ψ h hbiorth hspan, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, map_sub, projQ_projQ ψ h hbiorth, sub_self]

/-- Direct-sum decomposition `X = N(phiOp φ c) ⊕ Submodule.span ℝ (Set.range h)` induced by a
biorthogonal pair `(ψ, h)` with the same dual span as `φ`. -/
theorem isCompl_ker_phiOp_span {n k : ℕ}
    (φ : Fin n → StrongDual ℝ X) (c : InnerProductSpace.Core ℝ (Fin n → ℝ))
    (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ)) :
    IsCompl (LinearMap.ker (phiOp φ c : X →ₗ[ℝ] InnerEuclideanSpace c))
      (Submodule.span ℝ (Set.range h)) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · rw [eq_bot_iff]
    intro f hf
    obtain ⟨hf_ker, hf_span⟩ := hf
    rw [SetLike.mem_coe, ← ker_projQ_eq_ker_phiOp φ c ψ h hbiorth hspan, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe] at hf_ker
    rw [Submodule.mem_bot, ← projQ_eq_self_of_mem_span ψ h hbiorth hf_span, hf_ker]
  · rw [Submodule.eq_top_iff']
    intro f
    rw [← sub_add_cancel f (projQ ψ h f)]
    exact Submodule.add_mem_sup (sub_projQ_mem_ker_phiOp φ c ψ h hbiorth hspan f)
      (projQ_apply_mem_span ψ h f)

/-- Evaluating `phiOp φ c` on `projQ ψ h f` recovers `phiOp φ c f`. -/
theorem phiOp_projQ {n k : ℕ}
    (φ : Fin n → StrongDual ℝ X) (c : InnerProductSpace.Core ℝ (Fin n → ℝ))
    (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ))
    (f : X) :
    phiOp φ c (projQ ψ h f) = phiOp φ c f := by
  have hker := sub_projQ_mem_ker_phiOp φ c ψ h hbiorth hspan f
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero] at hker
  exact hker.symm

/-- Submodule form of the range equality `R(Φ) = Φ(X₀)`. -/
theorem range_phiOp_eq_map_span {n k : ℕ}
    (φ : Fin n → StrongDual ℝ X) (c : InnerProductSpace.Core ℝ (Fin n → ℝ))
    (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ)) :
    LinearMap.range (phiOp φ c : X →ₗ[ℝ] InnerEuclideanSpace c) =
      (Submodule.span ℝ (Set.range h)).map (phiOp φ c : X →ₗ[ℝ] InnerEuclideanSpace c) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨f, rfl⟩
    exact ⟨projQ ψ h f, projQ_apply_mem_span ψ h f, phiOp_projQ φ c ψ h hbiorth hspan f⟩
  · rintro _ ⟨f, _, rfl⟩
    exact ⟨f, rfl⟩

/-- Set-theoretic range equality `Set.range (phiOp φ c) = phiOp φ c '' X₀`. -/
theorem range_phiOp_eq_image_span {n k : ℕ}
    (φ : Fin n → StrongDual ℝ X) (c : InnerProductSpace.Core ℝ (Fin n → ℝ))
    (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ)) :
    Set.range (phiOp φ c) = phiOp φ c '' (Submodule.span ℝ (Set.range h) : Set X) := by
  ext u
  simp only [Set.mem_range, Set.mem_image, SetLike.mem_coe]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨projQ ψ h f, projQ_apply_mem_span ψ h f,
      hf ▸ phiOp_projQ φ c ψ h hbiorth hspan f⟩,
    fun ⟨f, _, hf⟩ ↦ ⟨f, hf⟩⟩

end Projection

section SplittingNormAndGeneralizedSolution

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Every `f : X` admits a unique decomposition `f = p.1 + p.2` with `p.1 ∈ N(phiOp φ c)` and
`p.2 ∈ Submodule.span ℝ (Set.range h)`, witnessed by `(f - projQ ψ h f, projQ ψ h f)`. -/
theorem existsUnique_decomp_ker_add_span {n k : ℕ}
    (φ : Fin n → StrongDual ℝ X) (c : InnerProductSpace.Core ℝ (Fin n → ℝ))
    (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ)) :
    ∀ f : X, ∃! p : X × X,
      p.1 ∈ LinearMap.ker (phiOp φ c : X →ₗ[ℝ] InnerEuclideanSpace c) ∧
      p.2 ∈ Submodule.span ℝ (Set.range h) ∧
      f = p.1 + p.2 := by
  intro f
  refine ⟨(f - projQ ψ h f, projQ ψ h f),
    ⟨sub_projQ_mem_ker_phiOp φ c ψ h hbiorth hspan f, projQ_apply_mem_span ψ h f,
      (sub_add_cancel f _).symm⟩, ?_⟩
  rintro ⟨g, h₀⟩ ⟨hg_ker, hh₀_span, rfl⟩
  have hgQ : projQ ψ h g = 0 := by
    rw [← ker_projQ_eq_ker_phiOp φ c ψ h hbiorth hspan, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe] at hg_ker
    exact hg_ker
  have hQ_eq : projQ ψ h (g + h₀) = h₀ := by
    rw [map_add, hgQ, zero_add, projQ_eq_self_of_mem_span ψ h hbiorth hh₀_span]
  ext
  · simp [hQ_eq]
  · simp [hQ_eq]

/-- The splitting norm `‖f‖₀ = ‖f - Q f‖ + ‖Q f‖` induced by `projQ ψ h`. -/
def splittingNorm {k : ℕ} (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X) (f : X) : ℝ :=
  ‖f - projQ ψ h f‖ + ‖projQ ψ h f‖

/-- Definitional unfolding lemma for `Papers.arxiv_2609_11960.splittingNorm`. -/
lemma splittingNorm_def {k : ℕ} (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X) (f : X) :
    splittingNorm ψ h f = ‖f - projQ ψ h f‖ + ‖projQ ψ h f‖ :=
  rfl

/-- Nonnegativity of `Papers.arxiv_2609_11960.splittingNorm`. -/
theorem splittingNorm_nonneg {k : ℕ} (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X) (f : X) :
    0 ≤ splittingNorm ψ h f :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Definiteness of `Papers.arxiv_2609_11960.splittingNorm`: `splittingNorm ψ h f = 0 ↔ f = 0`. -/
@[simp]
theorem splittingNorm_eq_zero_iff {k : ℕ} (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X) (f : X) :
    splittingNorm ψ h f = 0 ↔ f = 0 := by
  rw [splittingNorm_def, add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _),
    norm_eq_zero, norm_eq_zero, sub_eq_zero]
  exact ⟨fun ⟨h1, h2⟩ ↦ h1.trans h2, fun h0 ↦ ⟨by simp [h0], by simp [h0]⟩⟩

/-- Vanishing of `Papers.arxiv_2609_11960.splittingNorm` at `0`. -/
@[simp]
lemma splittingNorm_zero {k : ℕ} (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X) :
    splittingNorm ψ h 0 = 0 :=
  (splittingNorm_eq_zero_iff ψ h 0).mpr rfl

/-- Absolute homogeneity of `Papers.arxiv_2609_11960.splittingNorm`:
`splittingNorm ψ h (a • f) = |a| * splittingNorm ψ h f`. -/
@[simp]
theorem splittingNorm_smul {k : ℕ} (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (a : ℝ) (f : X) :
    splittingNorm ψ h (a • f) = |a| * splittingNorm ψ h f := by
  rw [splittingNorm_def, splittingNorm_def, map_smul, ← smul_sub, norm_smul, norm_smul,
    Real.norm_eq_abs, mul_add]

/-- Negation invariance of `Papers.arxiv_2609_11960.splittingNorm`. -/
@[simp]
lemma splittingNorm_neg {k : ℕ} (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X) (f : X) :
    splittingNorm ψ h (-f) = splittingNorm ψ h f := by
  rw [← neg_one_smul ℝ f, splittingNorm_smul, abs_neg, abs_one, one_mul]

/-- Triangle inequality for `Papers.arxiv_2609_11960.splittingNorm`. -/
theorem splittingNorm_add_le {k : ℕ} (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X) (f g : X) :
    splittingNorm ψ h (f + g) ≤ splittingNorm ψ h f + splittingNorm ψ h g := by
  calc
    splittingNorm ψ h (f + g)
        = ‖(f - projQ ψ h f) + (g - projQ ψ h g)‖ + ‖projQ ψ h f + projQ ψ h g‖ := by
          rw [splittingNorm_def, map_add, add_sub_add_comm]
    _ ≤ (‖f - projQ ψ h f‖ + ‖g - projQ ψ h g‖) + (‖projQ ψ h f‖ + ‖projQ ψ h g‖) :=
          add_le_add (norm_add_le _ _) (norm_add_le _ _)
    _ = splittingNorm ψ h f + splittingNorm ψ h g := by
          rw [splittingNorm_def, splittingNorm_def]
          ring

/-- Lower norm comparison `‖f‖ ≤ splittingNorm ψ h f`. -/
theorem norm_le_splittingNorm {k : ℕ} (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X) (f : X) :
    ‖f‖ ≤ splittingNorm ψ h f := by
  calc
    ‖f‖ = ‖(f - projQ ψ h f) + projQ ψ h f‖ := by rw [sub_add_cancel]
    _ ≤ ‖f - projQ ψ h f‖ + ‖projQ ψ h f‖ := norm_add_le _ _
    _ = splittingNorm ψ h f := rfl

/-- Upper norm comparison `splittingNorm ψ h f ≤ (1 + 2 * ‖projQ ψ h‖) * ‖f‖`. -/
theorem splittingNorm_le_mul_norm {k : ℕ} (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X) (f : X) :
    splittingNorm ψ h f ≤ (1 + 2 * ‖projQ ψ h‖) * ‖f‖ := by
  have hsub : ‖f - projQ ψ h f‖ ≤ ‖f‖ + ‖projQ ψ h f‖ := norm_sub_le f (projQ ψ h f)
  have hQ : ‖projQ ψ h f‖ ≤ ‖projQ ψ h‖ * ‖f‖ := (projQ ψ h).le_opNorm f
  rw [splittingNorm_def]
  linarith

/-- Splitting norm evaluation on a `N(phiOp φ c) ⊕ Submodule.span ℝ (Set.range h)`
decomposition: if `f = g + h₀` with `g ∈ N(phiOp φ c)` and `h₀ ∈ span h`, then
`splittingNorm ψ h f = ‖g‖ + ‖h₀‖`. -/
theorem splittingNorm_eq_of_decomp {n k : ℕ}
    (φ : Fin n → StrongDual ℝ X) (c : InnerProductSpace.Core ℝ (Fin n → ℝ))
    (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ))
    {f g h₀ : X}
    (hg : g ∈ LinearMap.ker (phiOp φ c : X →ₗ[ℝ] InnerEuclideanSpace c))
    (hh₀ : h₀ ∈ Submodule.span ℝ (Set.range h)) (hf : f = g + h₀) :
    splittingNorm ψ h f = ‖g‖ + ‖h₀‖ := by
  have hp1 : (f - projQ ψ h f, projQ ψ h f) = (g, h₀) :=
    (existsUnique_decomp_ker_add_span φ c ψ h hbiorth hspan f).unique
      ⟨sub_projQ_mem_ker_phiOp φ c ψ h hbiorth hspan f, projQ_apply_mem_span ψ h f,
        (sub_add_cancel f _).symm⟩
      ⟨hg, hh₀, hf⟩
  have h1 : f - projQ ψ h f = g := congrArg Prod.fst hp1
  have h2 : projQ ψ h f = h₀ := congrArg Prod.snd hp1
  rw [splittingNorm_def, h1, h2]

/-- On `Submodule.span ℝ (Set.range h)`, `splittingNorm ψ h` coincides with the ambient norm
`‖·‖`. -/
theorem splittingNorm_eq_norm_of_mem_span {k : ℕ} (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0) {f : X}
    (hf : f ∈ Submodule.span ℝ (Set.range h)) :
    splittingNorm ψ h f = ‖f‖ := by
  rw [splittingNorm_def, projQ_eq_self_of_mem_span ψ h hbiorth hf, sub_self, norm_zero, zero_add]

/-- Existence and uniqueness of a solution `f† ∈ Submodule.span ℝ (Set.range h)` to the normal
equation `normalDualOp φ c f† = phiAdjoint φ c ξ`. -/
theorem existsUnique_generalizedSol {n k : ℕ}
    (φ : Fin n → StrongDual ℝ X) (c : InnerProductSpace.Core ℝ (Fin n → ℝ))
    (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ))
    (ξ : InnerEuclideanSpace c) :
    ∃! f_dag : X, f_dag ∈ Submodule.span ℝ (Set.range h) ∧
      normalDualOp φ c f_dag = phiAdjoint φ c ξ := by
  obtain ⟨f₀, hf₀⟩ := exists_normal_eq φ c ξ
  refine ⟨projQ ψ h f₀, ⟨projQ_apply_mem_span ψ h f₀, ?_⟩, ?_⟩
  · rw [normalDualOp_apply, phiOp_projQ φ c ψ h hbiorth hspan f₀]
    exact hf₀
  · rintro g ⟨hg_span, hg_eq⟩
    have hdiff_normal : g - projQ ψ h f₀ ∈
        LinearMap.ker (normalDualOp φ c : X →ₗ[ℝ] StrongDual ℝ X) := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hg_eq,
        normalDualOp_apply, phiOp_projQ φ c ψ h hbiorth hspan f₀, ← normalDualOp_apply, hf₀,
        sub_self]
    rw [ker_normalDualOp_eq_ker_phiOp φ c] at hdiff_normal
    have hdiff_span : g - projQ ψ h f₀ ∈ Submodule.span ℝ (Set.range h) :=
      Submodule.sub_mem _ hg_span (projQ_apply_mem_span ψ h f₀)
    have hdisj := (isCompl_ker_phiOp_span φ c ψ h hbiorth hspan).disjoint
    exact sub_eq_zero.mp (Submodule.disjoint_def.mp hdisj _ hdiff_normal hdiff_span)

/-- The unique generalized solution `f† ∈ Submodule.span ℝ (Set.range h)` solving the normal
equation `normalDualOp φ c f† = phiAdjoint φ c ξ`. -/
def generalizedSol {n k : ℕ}
    (φ : Fin n → StrongDual ℝ X) (c : InnerProductSpace.Core ℝ (Fin n → ℝ))
    (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ))
    (ξ : InnerEuclideanSpace c) : X :=
  (existsUnique_generalizedSol φ c ψ h hbiorth hspan ξ).choose

/-- Definitional unfolding lemma for `Papers.arxiv_2609_11960.generalizedSol`. -/
lemma generalizedSol_def {n k : ℕ}
    (φ : Fin n → StrongDual ℝ X) (c : InnerProductSpace.Core ℝ (Fin n → ℝ))
    (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ))
    (ξ : InnerEuclideanSpace c) :
    generalizedSol φ c ψ h hbiorth hspan ξ =
      (existsUnique_generalizedSol φ c ψ h hbiorth hspan ξ).choose :=
  rfl

/-- `generalizedSol φ c ψ h hbiorth hspan ξ` belongs to `Submodule.span ℝ (Set.range h)`. -/
theorem generalizedSol_mem_span {n k : ℕ}
    (φ : Fin n → StrongDual ℝ X) (c : InnerProductSpace.Core ℝ (Fin n → ℝ))
    (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ))
    (ξ : InnerEuclideanSpace c) :
    generalizedSol φ c ψ h hbiorth hspan ξ ∈ Submodule.span ℝ (Set.range h) :=
  (existsUnique_generalizedSol φ c ψ h hbiorth hspan ξ).choose_spec.1.1

/-- `generalizedSol φ c ψ h hbiorth hspan ξ` solves the normal equation
`normalDualOp φ c f = phiAdjoint φ c ξ`. -/
theorem generalizedSol_normal_eq {n k : ℕ}
    (φ : Fin n → StrongDual ℝ X) (c : InnerProductSpace.Core ℝ (Fin n → ℝ))
    (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ))
    (ξ : InnerEuclideanSpace c) :
    normalDualOp φ c (generalizedSol φ c ψ h hbiorth hspan ξ) = phiAdjoint φ c ξ :=
  (existsUnique_generalizedSol φ c ψ h hbiorth hspan ξ).choose_spec.1.2

/-- `generalizedSol φ c ψ h hbiorth hspan ξ` is a least-squares solution for `phiOp φ c` and
target `ξ`. -/
theorem generalizedSol_isLeastSquares {n k : ℕ}
    (φ : Fin n → StrongDual ℝ X) (c : InnerProductSpace.Core ℝ (Fin n → ℝ))
    (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ))
    (ξ : InnerEuclideanSpace c) (g : X) :
    ‖phiOp φ c (generalizedSol φ c ψ h hbiorth hspan ξ) - ξ‖ ≤ ‖phiOp φ c g - ξ‖ :=
  (forall_norm_sub_le_iff_normal_eq φ c (generalizedSol φ c ψ h hbiorth hspan ξ) ξ).mpr
    (generalizedSol_normal_eq φ c ψ h hbiorth hspan ξ) g

/-- Infimum residual characterization for `generalizedSol φ c ψ h hbiorth hspan ξ`. -/
theorem norm_sub_phiOp_generalizedSol_eq_sInf {n k : ℕ}
    (φ : Fin n → StrongDual ℝ X) (c : InnerProductSpace.Core ℝ (Fin n → ℝ))
    (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ))
    (ξ : InnerEuclideanSpace c) :
    ‖phiOp φ c (generalizedSol φ c ψ h hbiorth hspan ξ) - ξ‖ =
      sInf (Set.range fun g : X ↦ ‖phiOp φ c g - ξ‖) :=
  (norm_sub_eq_sInf_iff_normal_eq φ c (generalizedSol φ c ψ h hbiorth hspan ξ) ξ).mpr
    (generalizedSol_normal_eq φ c ψ h hbiorth hspan ξ)

/-- Any element `f ∈ Submodule.span ℝ (Set.range h)` solving the normal equation
`normalDualOp φ c f = phiAdjoint φ c ξ` equals `generalizedSol φ c ψ h hbiorth hspan ξ`. -/
theorem eq_generalizedSol_of_mem_span_of_normal_eq {n k : ℕ}
    (φ : Fin n → StrongDual ℝ X) (c : InnerProductSpace.Core ℝ (Fin n → ℝ))
    (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ))
    {ξ : InnerEuclideanSpace c} {f : X}
    (hf_span : f ∈ Submodule.span ℝ (Set.range h))
    (hf_eq : normalDualOp φ c f = phiAdjoint φ c ξ) :
    f = generalizedSol φ c ψ h hbiorth hspan ξ :=
  (existsUnique_generalizedSol φ c ψ h hbiorth hspan ξ).choose_spec.2 f ⟨hf_span, hf_eq⟩

/-- Projecting any normal-equation solution `f` via `projQ ψ h` yields
`generalizedSol φ c ψ h hbiorth hspan ξ`. -/
theorem generalizedSol_eq_projQ_of_normal_eq {n k : ℕ}
    (φ : Fin n → StrongDual ℝ X) (c : InnerProductSpace.Core ℝ (Fin n → ℝ))
    (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ))
    {ξ : InnerEuclideanSpace c} {f : X}
    (hf : normalDualOp φ c f = phiAdjoint φ c ξ) :
    projQ ψ h f = generalizedSol φ c ψ h hbiorth hspan ξ := by
  refine eq_generalizedSol_of_mem_span_of_normal_eq φ c ψ h hbiorth hspan
    (projQ_apply_mem_span ψ h f) ?_
  rw [normalDualOp_apply, phiOp_projQ φ c ψ h hbiorth hspan f]
  exact hf

/-- Every normal-equation solution `f` satisfies
`splittingNorm ψ h (generalizedSol ...) ≤ splittingNorm ψ h f`. -/
theorem splittingNorm_generalizedSol_le {n k : ℕ}
    (φ : Fin n → StrongDual ℝ X) (c : InnerProductSpace.Core ℝ (Fin n → ℝ))
    (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ))
    {ξ : InnerEuclideanSpace c} {f : X}
    (hf : normalDualOp φ c f = phiAdjoint φ c ξ) :
    splittingNorm ψ h (generalizedSol φ c ψ h hbiorth hspan ξ) ≤ splittingNorm ψ h f := by
  have hQ : projQ ψ h f = generalizedSol φ c ψ h hbiorth hspan ξ :=
    generalizedSol_eq_projQ_of_normal_eq φ c ψ h hbiorth hspan hf
  rw [splittingNorm_eq_norm_of_mem_span ψ h hbiorth
    (generalizedSol_mem_span φ c ψ h hbiorth hspan ξ), splittingNorm_def, hQ]
  exact le_add_of_nonneg_left (norm_nonneg _)

/-- A normal-equation solution `f` achieves the minimal splitting norm
`splittingNorm ψ h (generalizedSol ...)` if and only if `f = generalizedSol ...`. -/
theorem splittingNorm_eq_generalizedSol_iff {n k : ℕ}
    (φ : Fin n → StrongDual ℝ X) (c : InnerProductSpace.Core ℝ (Fin n → ℝ))
    (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ))
    {ξ : InnerEuclideanSpace c} {f : X}
    (hf : normalDualOp φ c f = phiAdjoint φ c ξ) :
    splittingNorm ψ h f = splittingNorm ψ h (generalizedSol φ c ψ h hbiorth hspan ξ) ↔
      f = generalizedSol φ c ψ h hbiorth hspan ξ := by
  have hQ : projQ ψ h f = generalizedSol φ c ψ h hbiorth hspan ξ :=
    generalizedSol_eq_projQ_of_normal_eq φ c ψ h hbiorth hspan hf
  have hdag_norm :
      splittingNorm ψ h (generalizedSol φ c ψ h hbiorth hspan ξ) =
        ‖generalizedSol φ c ψ h hbiorth hspan ξ‖ :=
    splittingNorm_eq_norm_of_mem_span ψ h hbiorth
      (generalizedSol_mem_span φ c ψ h hbiorth hspan ξ)
  constructor
  · intro heq
    rw [splittingNorm_def, hQ, hdag_norm] at heq
    have hzero : ‖f - generalizedSol φ c ψ h hbiorth hspan ξ‖ = 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  · intro heq
    rw [heq]

/-- Greatest-lower-bound characterization of `splittingNorm ψ h (generalizedSol ...)` over all
solutions of the normal equation `normalDualOp φ c f = phiAdjoint φ c ξ`. -/
theorem isGLB_splittingNorm_generalizedSol {n k : ℕ}
    (φ : Fin n → StrongDual ℝ X) (c : InnerProductSpace.Core ℝ (Fin n → ℝ))
    (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ))
    (ξ : InnerEuclideanSpace c) :
    IsGLB
      ((fun f ↦ splittingNorm ψ h f) '' {f : X | normalDualOp φ c f = phiAdjoint φ c ξ})
      (splittingNorm ψ h (generalizedSol φ c ψ h hbiorth hspan ξ)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact splittingNorm_generalizedSol_le φ c ψ h hbiorth hspan hf
  · intro b hb
    exact hb ⟨generalizedSol φ c ψ h hbiorth hspan ξ,
      generalizedSol_normal_eq φ c ψ h hbiorth hspan ξ, rfl⟩

/-- Infimum formula for `splittingNorm ψ h (generalizedSol ...)` over the normal-equation
solution set. -/
theorem splittingNorm_generalizedSol_eq_sInf {n k : ℕ}
    (φ : Fin n → StrongDual ℝ X) (c : InnerProductSpace.Core ℝ (Fin n → ℝ))
    (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ))
    (ξ : InnerEuclideanSpace c) :
    splittingNorm ψ h (generalizedSol φ c ψ h hbiorth hspan ξ) =
      sInf ((fun f ↦ splittingNorm ψ h f) '' {f : X | normalDualOp φ c f = phiAdjoint φ c ξ}) :=
  ((isGLB_splittingNorm_generalizedSol φ c ψ h hbiorth hspan ξ).csInf_eq
    ⟨_, generalizedSol φ c ψ h hbiorth hspan ξ,
      generalizedSol_normal_eq φ c ψ h hbiorth hspan ξ, rfl⟩).symm

/-- `generalizedSol φ c ψ h hbiorth hspan ξ` is the unique normal-equation solution minimizing
`splittingNorm ψ h`. -/
theorem existsUnique_min_splittingNorm_normal_eq {n k : ℕ}
    (φ : Fin n → StrongDual ℝ X) (c : InnerProductSpace.Core ℝ (Fin n → ℝ))
    (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ))
    (ξ : InnerEuclideanSpace c) :
    ∃! f_dag : X, normalDualOp φ c f_dag = phiAdjoint φ c ξ ∧
      ∀ f : X, normalDualOp φ c f = phiAdjoint φ c ξ →
        splittingNorm ψ h f_dag ≤ splittingNorm ψ h f := by
  refine ⟨generalizedSol φ c ψ h hbiorth hspan ξ,
    ⟨generalizedSol_normal_eq φ c ψ h hbiorth hspan ξ,
      fun _ hf ↦ splittingNorm_generalizedSol_le φ c ψ h hbiorth hspan hf⟩, ?_⟩
  rintro f' ⟨hf'_eq, hf'_min⟩
  have hle1 : splittingNorm ψ h f' ≤
      splittingNorm ψ h (generalizedSol φ c ψ h hbiorth hspan ξ) :=
    hf'_min _ (generalizedSol_normal_eq φ c ψ h hbiorth hspan ξ)
  have hle2 : splittingNorm ψ h (generalizedSol φ c ψ h hbiorth hspan ξ) ≤
      splittingNorm ψ h f' :=
    splittingNorm_generalizedSol_le φ c ψ h hbiorth hspan hf'_eq
  exact (splittingNorm_eq_generalizedSol_iff φ c ψ h hbiorth hspan hf'_eq).mp
    (le_antisymm hle1 hle2)

end SplittingNormAndGeneralizedSolution

section HilbertMoorePenrose

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- In a complete real inner product space `X`, when `Submodule.span ℝ (Set.range h)` equals
the orthogonal complement `(LinearMap.ker (phiOp φ c : X →ₗ[ℝ] InnerEuclideanSpace c))ᗮ`,
`generalizedSol` coincides with the bounded Moore–Penrose pseudoinverse
`(phiOp φ c).moorePenrose`. -/
theorem generalizedSol_eq_moorePenrose {n k : ℕ}
    (φ : Fin n → StrongDual ℝ X) (c : InnerProductSpace.Core ℝ (Fin n → ℝ))
    (ψ : Fin k → StrongDual ℝ X) (h : Fin k → X)
    (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ))
    (horth : Submodule.span ℝ (Set.range h) =
      (LinearMap.ker (phiOp φ c : X →ₗ[ℝ] InnerEuclideanSpace c))ᗮ)
    (ξ : InnerEuclideanSpace c) :
    generalizedSol φ c ψ h hbiorth hspan ξ =
      (phiOp φ c).moorePenrose (Submodule.isClosed_of_finiteDimensional _) ξ := by
  let hA : IsClosed ((phiOp φ c).range : Set (InnerEuclideanSpace c)) :=
    Submodule.isClosed_of_finiteDimensional _
  have hx_mem : (phiOp φ c).moorePenrose hA ξ ∈ Submodule.span ℝ (Set.range h) := by
    rw [horth]
    exact (phiOp φ c).moorePenrose_apply_mem_ker_orthogonal hA ξ
  have hx_normal : normalDualOp φ c ((phiOp φ c).moorePenrose hA ξ) = phiAdjoint φ c ξ :=
    (phiOp_eq_starProjection_iff_normal_eq φ c ((phiOp φ c).moorePenrose hA ξ) ξ).mp
      ((phiOp φ c).apply_moorePenrose_eq_starProjection hA ξ)
  exact (eq_generalizedSol_of_mem_span_of_normal_eq φ c ψ h hbiorth hspan hx_mem hx_normal).symm

/-- On a complete real inner product space `X`, any linearly independent family
`ψ : Fin k → StrongDual ℝ X` spanning `Submodule.span ℝ (Set.range φ)` admits a biorthogonal
tuple `h : Fin k → X` whose span is `(LinearMap.ker (phiOp φ c : X →ₗ[ℝ] InnerEuclideanSpace c))ᗮ`.
-/
theorem exists_biorthogonal_span_eq_orthogonal_ker {n k : ℕ}
    (φ : Fin n → StrongDual ℝ X) (c : InnerProductSpace.Core ℝ (Fin n → ℝ))
    (ψ : Fin k → StrongDual ℝ X) (hψ : LinearIndependent ℝ ψ)
    (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ)) :
    ∃ h : Fin k → X,
      (∀ i j, ψ i (h j) = if i = j then 1 else 0) ∧
      Submodule.span ℝ (Set.range h) =
        (LinearMap.ker (phiOp φ c : X →ₗ[ℝ] InnerEuclideanSpace c))ᗮ := by
  let K : Submodule ℝ X := LinearMap.ker (phiOp φ c : X →ₗ[ℝ] InnerEuclideanSpace c)
  let r : Fin k → X := fun i ↦ (InnerProductSpace.toDual ℝ X).symm (ψ i)
  have hr_apply : ∀ (i : Fin k) (f : X), ⟪r i, f⟫_ℝ = ψ i f := fun i f ↦
    InnerProductSpace.toDual_symm_apply
  have hr_mem : ∀ i : Fin k, r i ∈ Kᗮ := by
    intro i
    rw [Submodule.mem_orthogonal']
    intro f hf
    have hf' : f ∈ ⨅ j : Fin k, LinearMap.ker (ψ j : X →ₗ[ℝ] ℝ) := by
      have hf0 : f ∈ ⨅ j : Fin n, LinearMap.ker (φ j : X →ₗ[ℝ] ℝ) := by
        simpa only [K, ker_phiOp_eq_iInf_ker φ c] using hf
      exact iInf_ker_le_of_span_le φ ψ hspan.le hf0
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hf'
    rw [hr_apply i f, hf' i]
  let ψ' : Fin k → StrongDual ℝ Kᗮ := fun i ↦ (ψ i).comp Kᗮ.subtypeL
  have hψ'_li : LinearIndependent ℝ ψ' := by
    refine Fintype.linearIndependent_iff.mpr fun a ha ↦ ?_
    let v : X := ∑ j : Fin k, a j • r j
    have hv_mem : v ∈ Kᗮ :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (a j) (hr_mem j)
    have heval := DFunLike.congr_fun ha ⟨v, hv_mem⟩
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, zero_apply, ψ',
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] at heval
    have hnorm : ‖v‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      calc
        ⟪v, v⟫_ℝ = ∑ i : Fin k, a i * ⟪r i, v⟫_ℝ := by
          simp only [v, sum_inner, real_inner_smul_left]
        _ = ∑ i : Fin k, a i * ψ i v := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hr_apply]
        _ = 0 := heval
    have hv0 : v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    have hdual0 : (InnerProductSpace.toDual ℝ X).symm (∑ i : Fin k, a i • ψ i) = 0 := by
      simpa only [v, r, map_sum, map_smul] using hv0
    have hsum0 : ∑ i : Fin k, a i • ψ i = 0 :=
      (InnerProductSpace.toDual ℝ X).symm.injective (hdual0.trans (map_zero _).symm)
    exact Fintype.linearIndependent_iff.mp hψ a hsum0
  obtain ⟨h₀, hh₀⟩ := exists_biorthogonal_of_linearIndependent_strongDual hψ'_li
  let h : Fin k → X := fun j ↦ (h₀ j : X)
  have hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0 := fun i j ↦ hh₀ i j
  refine ⟨h, hbiorth, le_antisymm ?_ ?_⟩
  · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j ↦ (h₀ j).2)
  · intro x hx
    have hcomp := (isCompl_ker_phiOp_span φ c ψ h hbiorth hspan).codisjoint
    have hx_sup : x ∈ K ⊔ Submodule.span ℝ (Set.range h) := by
      rw [codisjoint_iff.mp hcomp]
      trivial
    obtain ⟨u, huK, v, hv_span, rfl⟩ := Submodule.mem_sup.mp hx_sup
    have hv_orth : v ∈ Kᗮ :=
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j ↦ (h₀ j).2)) hv_span
    have hu_orth : u ∈ Kᗮ := by
      simpa only [add_sub_cancel_right] using Kᗮ.sub_mem hx hv_orth
    have hu_inner : ⟪u, u⟫_ℝ = 0 := (Submodule.mem_orthogonal' K u).mp hu_orth u huK
    have hu0 : u = 0 := inner_self_eq_zero.mp hu_inner
    simpa only [hu0, zero_add] using hv_span

/-- Nontrivial non-surjective witness on `EuclideanSpace ℝ (Fin 2)` (`n = 2`, `k = 1`):
`φ 0 = φ 1` gives `LinearMap.ker (phiOp φ (stdInnerCore 2)) ≠ ⊥` and
`LinearMap.range (phiOp φ (stdInnerCore 2)) ≠ ⊤`, with a biorthogonal pair `(ψ, h)` satisfying
`Submodule.span ℝ (Set.range h) = (LinearMap.ker (phiOp φ (stdInnerCore 2)))ᗮ` and
`generalizedSol φ (stdInnerCore 2) ψ h hbiorth hspan ξ = (phiOp ...).moorePenrose ... ξ`. -/
theorem exists_subspaceDecomposition_witness_finTwo :
    ∃ (φ : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (ψ : Fin 1 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (h : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (hbiorth : ∀ i j, ψ i (h j) = if i = j then 1 else 0)
      (hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ)),
      Submodule.span ℝ (Set.range h) =
        (LinearMap.ker (phiOp φ (stdInnerCore 2) :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] InnerEuclideanSpace (stdInnerCore 2)))ᗮ ∧
      LinearMap.ker (phiOp φ (stdInnerCore 2) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] InnerEuclideanSpace (stdInnerCore 2)) ≠ ⊥ ∧
      LinearMap.range (phiOp φ (stdInnerCore 2) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] InnerEuclideanSpace (stdInnerCore 2)) ≠ ⊤ ∧
      projQ ψ h ≠ 0 ∧ projQ ψ h ≠ 1 ∧
      ∀ ξ : InnerEuclideanSpace (stdInnerCore 2),
        generalizedSol φ (stdInnerCore 2) ψ h hbiorth hspan ξ =
          (phiOp φ (stdInnerCore 2)).moorePenrose (Submodule.isClosed_of_finiteDimensional _) ξ :=
            by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let f₀ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := InnerProductSpace.toDual ℝ _ e₀
  let φ : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ f₀
  let ψ : Fin 1 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ f₀
  let h : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀
  have he₀_apply : ∀ x : EuclideanSpace ℝ (Fin 2), f₀ x = x 0 := fun x ↦ by
    simp [f₀, e₀, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  have hbiorth : ∀ i j : Fin 1, ψ i (h j) = if i = j then 1 else 0 := fun i j ↦ by
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp [ψ, h, he₀_apply, e₀]
  have hspan : Submodule.span ℝ (Set.range ψ) = Submodule.span ℝ (Set.range φ) := by
    have hr : Set.range ψ = Set.range φ := by
      ext g
      simp [ψ, φ]
    rw [hr]
  have he₁_ker : e₁ ∈ LinearMap.ker (phiOp φ (stdInnerCore 2) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] InnerEuclideanSpace (stdInnerCore 2)) := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    ext i
    simp [φ, he₀_apply, e₁]
  have horth : Submodule.span ℝ (Set.range h) =
      (LinearMap.ker (phiOp φ (stdInnerCore 2) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] InnerEuclideanSpace (stdInnerCore 2)))ᗮ := by
    refine le_antisymm ?_ ?_
    · refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j ↦ ?_)
      rw [SetLike.mem_coe, Submodule.mem_orthogonal']
      intro x hx
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
      have hx0 : f₀ x = 0 := by
        simpa [φ, ofCore_phiOp_apply] using
          congrArg (fun u : InnerEuclideanSpace (stdInnerCore 2) ↦ u.ofCore 0) hx
      change ⟪e₀, x⟫_ℝ = 0
      exact hx0
    · intro x hx
      have hx1 : x 1 = 0 := by
        have hinner : ⟪x, e₁⟫_ℝ = 0 := (Submodule.mem_orthogonal' _ x).mp hx e₁ he₁_ker
        rw [real_inner_comm] at hinner
        simpa [e₁, EuclideanSpace.inner_single_left] using hinner
      have hx_eq : x = x 0 • e₀ := by
        ext i
        fin_cases i
        · simp [e₀]
        · simp [e₀, hx1]
      rw [hx_eq]
      exact Submodule.smul_mem _ (x 0) (Submodule.subset_span ⟨0, rfl⟩)
  have hker_ne : LinearMap.ker (phiOp φ (stdInnerCore 2) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] InnerEuclideanSpace (stdInnerCore 2)) ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Submodule.mem_bot] at he₁_ker
    simpa [e₁] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) he₁_ker
  have hrange_ne : LinearMap.range (phiOp φ (stdInnerCore 2) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] InnerEuclideanSpace (stdInnerCore 2)) ≠ ⊤ := fun htop ↦ by
    let y : InnerEuclideanSpace (stdInnerCore 2) :=
      InnerEuclideanSpace.toCore (stdInnerCore 2) ![1, 0]
    have hy : y ∈ LinearMap.range (phiOp φ (stdInnerCore 2) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] InnerEuclideanSpace (stdInnerCore 2)) := by
      rw [htop]
      trivial
    obtain ⟨x, hx⟩ := hy
    have hx0 : f₀ x = 1 := by
      simpa [y, φ, ofCore_phiOp_apply] using
        congrArg (fun u : InnerEuclideanSpace (stdInnerCore 2) ↦ u.ofCore 0) hx
    have hx1 : f₀ x = 0 := by
      simpa [y, φ, ofCore_phiOp_apply] using
        congrArg (fun u : InnerEuclideanSpace (stdInnerCore 2) ↦ u.ofCore 1) hx
    linarith
  have hne0 : projQ ψ h ≠ 0 := fun h0 ↦ by
    have hv := DFunLike.congr_fun h0 e₀
    have hv1 : e₀ 0 = 0 := by
      simpa [projQ_apply, ψ, h, he₀_apply] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hv
    simp [e₀] at hv1
  have hne1 : projQ ψ h ≠ 1 := fun h1 ↦ by
    have hv := DFunLike.congr_fun h1 e₁
    have hv1 : (0 : ℝ) = e₁ 1 := by
      simpa [projQ_apply, ψ, h, he₀_apply, e₀, e₁] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hv
    simp [e₁] at hv1
  exact ⟨φ, ψ, h, hbiorth, hspan, horth, hker_ne, hrange_ne, hne0, hne1, fun ξ ↦
    generalizedSol_eq_moorePenrose φ (stdInnerCore 2) ψ h hbiorth hspan horth ξ⟩

end HilbertMoorePenrose

end Papers.arxiv_2609_11960
