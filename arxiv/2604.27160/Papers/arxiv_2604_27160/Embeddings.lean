module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Gnewuch, Peter Kritzer, Klaus
   Ritter, "Embeddings of Reproducing Kernel Hilbert Spaces with General Weights",
   arXiv:2604.27160 (v1), https://arxiv.org/abs/2604.27160v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.KernelSuperposition
public import Papers.arxiv_2604_27160.SumOperator

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Function Space Embeddings for Weighted Tensor Product Kernels

Formalization of Section 4 (and Equation (2) of Section 1) of Michael Gnewuch, Peter Kritzer,
and Klaus Ritter, *Embeddings of Reproducing Kernel Hilbert Spaces with General Weights*
(`arXiv:2604.27160v1`), developing canonical scalar reproducing kernel Hilbert spaces $H(M)$,
contractive and restriction embeddings, superpositions of weighted coordinate-product kernels
$M^{\boldsymbol{\eta}, m}$ on maximal domains $\mathfrak{Z}^{\boldsymbol{\eta}, m}$ in finite and
infinite dimensions, and the strict domain-inclusion witness on $[0, 1]^{\mathbb{N}_+}$.

## Main declarations

* `Papers.arxiv_2604_27160.KernelSpace`, `Papers.arxiv_2604_27160.kernel_kernelSpace`,
  `Papers.arxiv_2604_27160.nontrivial_kernelSpace_iff`: scalar RKHS $H(M)$ for
  `Matrix.PosSemidef M`.
* `Papers.arxiv_2604_27160.tensorKernel`, `Papers.arxiv_2604_27160.IsContractivelyContained`,
  `Papers.arxiv_2604_27160.IsRestrictContained`,
  `Papers.arxiv_2604_27160.IsContractiveRestrictContained`,
  `Papers.arxiv_2604_27160.contractiveRestrictCLM`,
  `Papers.arxiv_2604_27160.isContractivelyContained_kernelSpace_iff`,
  `Papers.arxiv_2604_27160.isContractivelyContained_tensorKernel`,
  `Papers.arxiv_2604_27160.isContractiveRestrictContained_kernelSpace_iff`: Lemmas 16–18.
* `Papers.arxiv_2604_27160.coordProdKernel`, `Papers.arxiv_2604_27160.maxDomain`,
  `Papers.arxiv_2604_27160.superposKernel`, `Papers.arxiv_2604_27160.SuperposSpace`,
  `Papers.arxiv_2604_27160.SuperposSpaceFin`,
  `Papers.arxiv_2604_27160.superposKernel_prod_weight_eq_tprod`: coordinate-product kernels,
  maximal domains $\mathfrak{Z}^{\boldsymbol{\eta}, m}$, and product factorization.
* `Papers.arxiv_2604_27160.diagInf`, `Papers.arxiv_2604_27160.nonempty_maxDomain_inf_iff`,
  `Papers.arxiv_2604_27160.remark_univariate_inclusion`,
  `Papers.arxiv_2604_27160.tsum_pow_card_mul_sumOp_ennreal`,
  `Papers.arxiv_2604_27160.nonempty_maxDomain_sumOp_inf_iff`,
  `Papers.arxiv_2604_27160.diagInf_le_and_nonempty_maxDomain_of_sumOp`: Remarks 9–11.
* `Papers.arxiv_2604_27160.superpos_mono_weight`,
  `Papers.arxiv_2604_27160.superposKernel_sumOp_eq_tsum_shifted`,
  `Papers.arxiv_2604_27160.superpos_restrict_contractive`,
  `Papers.arxiv_2604_27160.superpos_contractive_fin`,
  `Papers.arxiv_2604_27160.superpos_contractive_fin_maxDomain`,
  `Papers.arxiv_2604_27160.superpos_restrict_contractive_inf`: Theorems 3–4.
* `Papers.arxiv_2604_27160.strictDomainUnivariateKernel`,
  `Papers.arxiv_2604_27160.dyadicPrefix`, `Papers.arxiv_2604_27160.dyadicPrefixWeight`,
  `Papers.arxiv_2604_27160.activeDyadicCount`,
  `Papers.arxiv_2604_27160.strict_maxDomain_inclusion_remark`: Remark 12 strict domain inclusion.

## Source correspondence

`Gnewuch_Kritzer_Ritter_2026.tex` (`arXiv:2604.27160v1`):
* Section 1 (`\eqref{g17}`, line 265) & Section 4 (`\label{Sec:Embeddings}`, lines 2153–2252):
  `superposKernel_prod_weight_eq_tprod`, Lemmas 16–18 (`\ref{l10}`, `\ref{l11}`, `\ref{l12}`).
* Sections 4.1–4.3 (`\label{s4.1}`, lines 2254–2573): Remarks 9–11 (`\ref{r4}`, `\ref{r5}`,
  `\ref{r6}`), Theorem 3 (`\ref{Lemma1}`), `\eqref{eq:for_next_remark}`, Theorem 4 (`\ref{Lemma4}`),
  and Remark 12 (`strict_maxDomain_inclusion_remark`).

## Formalization Notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace Matrix
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2604_27160

/-! ### 1. Canonical Scalar RKHS `H(M)` and Contractive / Restriction Containment -/

/-- Canonical scalar reproducing kernel Hilbert space $H(M)$ associated with a positive
semidefinite scalar kernel `M : Z → Z → 𝕜`. -/
@[expose]
def KernelSpace {𝕜 Z : Type*} [RCLike 𝕜] (M : Z → Z → 𝕜) (hM : Matrix.PosSemidef M) : Type _ :=
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator M).PosSemidef :=
    ⟨(RKHS.posSemidef_positiveDefiniteKernelOperator_iff M).mpr hM⟩
  RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator M)

instance instNormedAddCommGroupKernelSpace {𝕜 Z : Type*} [RCLike 𝕜]
    (M : Z → Z → 𝕜) (hM : Matrix.PosSemidef M) : NormedAddCommGroup (KernelSpace M hM) := by
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator M).PosSemidef :=
    ⟨(RKHS.posSemidef_positiveDefiniteKernelOperator_iff M).mpr hM⟩
  exact inferInstanceAs (NormedAddCommGroup
    (RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator M)))

instance instInnerProductSpaceKernelSpace {𝕜 Z : Type*} [RCLike 𝕜]
    (M : Z → Z → 𝕜) (hM : Matrix.PosSemidef M) : InnerProductSpace 𝕜 (KernelSpace M hM) := by
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator M).PosSemidef :=
    ⟨(RKHS.posSemidef_positiveDefiniteKernelOperator_iff M).mpr hM⟩
  exact inferInstanceAs (InnerProductSpace 𝕜
    (RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator M)))

instance instCompleteSpaceKernelSpace {𝕜 Z : Type*} [RCLike 𝕜]
    (M : Z → Z → 𝕜) (hM : Matrix.PosSemidef M) : CompleteSpace (KernelSpace M hM) := by
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator M).PosSemidef :=
    ⟨(RKHS.posSemidef_positiveDefiniteKernelOperator_iff M).mpr hM⟩
  exact inferInstanceAs (CompleteSpace
    (RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator M)))

instance instRKHSKernelSpace {𝕜 Z : Type*} [RCLike 𝕜]
    (M : Z → Z → 𝕜) (hM : Matrix.PosSemidef M) : RKHS 𝕜 (KernelSpace M hM) Z 𝕜 := by
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator M).PosSemidef :=
    ⟨(RKHS.posSemidef_positiveDefiniteKernelOperator_iff M).mpr hM⟩
  exact inferInstanceAs (RKHS 𝕜 (RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator M)) Z 𝕜)

/-- Reproducing kernel evaluation identity `(RKHS.kernel (KernelSpace M hM) x y) 1 = M x y`. -/
@[simp]
theorem kernel_kernelSpace {𝕜 Z : Type*} [RCLike 𝕜]
    (M : Z → Z → 𝕜) (hM : Matrix.PosSemidef M) (x y : Z) :
    RKHS.kernel (KernelSpace M hM) x y 1 = M x y := by
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator M).PosSemidef :=
    ⟨(RKHS.posSemidef_positiveDefiniteKernelOperator_iff M).mpr hM⟩
  change RKHS.kernel (RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator M)) x y 1 = M x y
  rw [RKHS.OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply, mul_one]

private lemma posSemidef_kernelSpace_submatrix_iff {𝕜 Z₁ Z₂ : Type*} [RCLike 𝕜]
    {M₁ : Z₁ → Z₁ → 𝕜} {M₂ : Z₂ → Z₂ → 𝕜}
    (hM₁ : Matrix.PosSemidef M₁) (hM₂ : Matrix.PosSemidef M₂) (φ : Z₂ → Z₁) :
    (((1 : ℝ) : 𝕜) ^ 2 • RKHS.kernel (KernelSpace M₂ hM₂) -
      (RKHS.kernel (KernelSpace M₁ hM₁)).submatrix φ φ).PosSemidef ↔
      Matrix.PosSemidef (M₂ - fun x y : Z₂ ↦ M₁ (φ x) (φ y)) := by
  have hk₂ := RKHS.kernel_eq_positiveDefiniteKernelOperator (kernel_kernelSpace M₂ hM₂)
  have hk₁ := RKHS.kernel_eq_positiveDefiniteKernelOperator (kernel_kernelSpace M₁ hM₁)
  have hsubm : (RKHS.kernel (KernelSpace M₁ hM₁)).submatrix φ φ =
      TauCeti.positiveDefiniteKernelOperator (fun x y : Z₂ ↦ M₁ (φ x) (φ y)) := by
    rw [hk₁]
    exact Matrix.ext fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
      simp [TauCeti.positiveDefiniteKernelOperator_apply]
  rw [RCLike.ofReal_one, one_pow, one_smul, hk₂, hsubm,
    ← RKHS.posSemidef_sub_iff_positiveDefiniteKernelOperator_sub]

/-- `KernelSpace M hM` is nontrivial (`H(M) ≠ {0}`) if and only if `M ≠ 0`. -/
theorem nontrivial_kernelSpace_iff {𝕜 Z : Type*} [RCLike 𝕜]
    (M : Z → Z → 𝕜) (hM : Matrix.PosSemidef M) : Nontrivial (KernelSpace M hM) ↔ M ≠ 0 := by
  constructor
  · rintro ⟨f, g, hfg⟩ h0
    apply hfg; refine RKHS.ext fun x ↦ ?_
    have hker : RKHS.kerFun (KernelSpace M hM) x 1 = 0 := by
      rw [← norm_eq_zero, ← sq_eq_zero_iff, ← inner_self_eq_norm_sq (𝕜 := 𝕜),
        RKHS.kerFun_inner, RKHS.kerFun_apply, kernel_kernelSpace, h0]; simp
    have hzero : ∀ h : KernelSpace M hM, h x = 0 := fun h ↦ by
      have h1 : ⟪RKHS.kerFun (KernelSpace M hM) x 1, h⟫_𝕜 = 0 := by rw [hker, inner_zero_left]
      simpa [RKHS.kerFun_inner, RCLike.inner_apply] using h1
    rw [hzero f, hzero g]
  · intro hne
    have ⟨x, y, hxy⟩ : ∃ x y : Z, M x y ≠ 0 := by
      by_contra! hall; exact hne (funext fun x ↦ funext fun y ↦ hall x y)
    refine ⟨RKHS.kerFun (KernelSpace M hM) y 1, 0, fun heq ↦ hxy ?_⟩
    simpa [RKHS.kerFun_apply, kernel_kernelSpace] using
      congrArg (fun f : KernelSpace M hM ↦ f x) heq

/-- Tensor product of two scalar kernels `M₁` on `Z₁` and `M₂` on `Z₂`, defined on `Z₁ × Z₂` by
`(M₁ ⊗ M₂) ((x₁, x₂), (y₁, y₂)) = M₁ p.1 q.1 * M₂ p.2 q.2`. -/
def tensorKernel {𝕜 Z₁ Z₂ : Type*} [Mul 𝕜]
    (M₁ : Z₁ → Z₁ → 𝕜) (M₂ : Z₂ → Z₂ → 𝕜) (p q : Z₁ × Z₂) : 𝕜 :=
  M₁ p.1 q.1 * M₂ p.2 q.2

theorem tensorKernel_def {𝕜 Z₁ Z₂ : Type*} [Mul 𝕜]
    (M₁ : Z₁ → Z₁ → 𝕜) (M₂ : Z₂ → Z₂ → 𝕜) :
    tensorKernel M₁ M₂ = fun p q : Z₁ × Z₂ ↦ M₁ p.1 q.1 * M₂ p.2 q.2 := by rfl

@[simp, grind =]
theorem tensorKernel_apply {𝕜 Z₁ Z₂ : Type*} [Mul 𝕜]
    (M₁ : Z₁ → Z₁ → 𝕜) (M₂ : Z₂ → Z₂ → 𝕜) (p q : Z₁ × Z₂) :
    tensorKernel M₁ M₂ p q = M₁ p.1 q.1 * M₂ p.2 q.2 := by rfl

/-- By Schur's product theorem, the tensor product of two positive semidefinite scalar kernels is
positive semidefinite. -/
theorem posSemidef_tensorKernel {𝕜 Z₁ Z₂ : Type*} [RCLike 𝕜]
    {M₁ : Z₁ → Z₁ → 𝕜} {M₂ : Z₂ → Z₂ → 𝕜}
    (hM₁ : Matrix.PosSemidef M₁) (hM₂ : Matrix.PosSemidef M₂) :
    Matrix.PosSemidef (tensorKernel M₁ M₂) := by
  simpa [tensorKernel_def] using RKHS.posSemidef_tensorProd_sub_tensorProd
    (M₁ := (0 : Z₁ → Z₁ → 𝕜)) (M₁' := M₁) (M₂ := (0 : Z₂ → Z₂ → 𝕜)) (M₂' := M₂)
    Matrix.PosSemidef.zero ((sub_zero M₁).symm ▸ hM₁) hM₂ ((sub_zero M₂).symm ▸ hM₂)

/-- Contractive containment of a reproducing kernel Hilbert space `H₁` in `H₂` over a common domain
`Z`: there exists a continuous linear embedding `T : H₁ →L[𝕜] H₂` preserving function values with
`‖T‖ ≤ 1`. -/
def IsContractivelyContained (𝕜 : Type*) {Z V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] (H₁ H₂ : Type*)
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [RKHS 𝕜 H₁ Z V]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [RKHS 𝕜 H₂ Z V] : Prop :=
  ∃ T : H₁ →L[𝕜] H₂, (∀ f₁ x, T f₁ x = f₁ x) ∧ ‖T‖ ≤ 1

theorem isContractivelyContained_def (𝕜 : Type*) {Z V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] (H₁ H₂ : Type*)
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [RKHS 𝕜 H₁ Z V]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [RKHS 𝕜 H₂ Z V] :
    IsContractivelyContained 𝕜 H₁ H₂ ↔
      ∃ T : H₁ →L[𝕜] H₂, (∀ f₁ x, T f₁ x = f₁ x) ∧ ‖T‖ ≤ 1 := by rfl

@[simp, grind =]
theorem isContractivelyContained_iff {𝕜 Z V H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [RKHS 𝕜 H₁ Z V]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [RKHS 𝕜 H₂ Z V] :
    IsContractivelyContained 𝕜 H₁ H₂ ↔
      ∃ T : H₁ →L[𝕜] H₂, (∀ f₁ x, T f₁ x = f₁ x) ∧ ‖T‖ ≤ 1 := by rfl

/-- Pointwise function-inclusion and norm characterization of `IsContractivelyContained` for scalar
RKHSs: `H₁` is contractively contained in `H₂` if and only if every `f₁ : H₁` coincides as a
function with some `f₂ : H₂` satisfying `‖f₂‖ ≤ ‖f₁‖`. -/
theorem isContractivelyContained_iff_forall_exists_coe_eq_and_norm_le
    {𝕜 Z H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁] [RKHS 𝕜 H₁ Z 𝕜]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂] [RKHS 𝕜 H₂ Z 𝕜] :
    IsContractivelyContained 𝕜 H₁ H₂ ↔ ∀ f₁ : H₁, ∃ f₂ : H₂, ⇑f₂ = ⇑f₁ ∧ ‖f₂‖ ≤ ‖f₁‖ := by
  rw [isContractivelyContained_iff]
  refine ⟨fun ⟨T, hT_coe, hT_norm⟩ f₁ ↦ ⟨T f₁, funext (hT_coe f₁),
    (T.le_opNorm f₁).trans (mul_le_of_le_one_left (norm_nonneg f₁) hT_norm)⟩,
    fun h ↦ RKHS.opNorm_inclusion_le_of_unitBall_le zero_le_one fun f₁ hf₁ ↦ ?_⟩
  obtain ⟨f₂, hcoe, hnorm⟩ := h f₁
  exact ⟨f₂, hcoe, hnorm.trans hf₁⟩

/-- Restriction containment `H₁ ⊑ H₂` over a subset `S : Set Z`: every `f₁ : H₁` restricts on `S`
to some element `f₂ : H₂`. -/
def IsRestrictContained (𝕜 : Type*) {Z V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] (S : Set Z) (H₁ H₂ : Type*)
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [RKHS 𝕜 H₁ Z V]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [RKHS 𝕜 H₂ S V] : Prop :=
  ∀ f₁ : H₁, ∃ f₂ : H₂, ∀ x : S, f₂ x = f₁ x

theorem isRestrictContained_def (𝕜 : Type*) {Z V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] (S : Set Z) (H₁ H₂ : Type*)
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [RKHS 𝕜 H₁ Z V]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [RKHS 𝕜 H₂ S V] :
    IsRestrictContained 𝕜 S H₁ H₂ ↔ ∀ f₁ : H₁, ∃ f₂ : H₂, ∀ x : S, f₂ x = f₁ x := by rfl

@[simp, grind =]
theorem isRestrictContained_iff {𝕜 Z V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] {S : Set Z} {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [RKHS 𝕜 H₁ Z V]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [RKHS 𝕜 H₂ S V] :
    IsRestrictContained 𝕜 S H₁ H₂ ↔ ∀ f₁ : H₁, ∃ f₂ : H₂, ∀ x : S, f₂ x = f₁ x := by rfl

/-- Contractive restriction containment: `H₁ ⊑ H₂` via a continuous linear restriction mapping
`T : H₁ →L[𝕜] H₂` (`T f₁ x = f₁ x` for all `x : S`) of operator norm at most `1`. -/
def IsContractiveRestrictContained (𝕜 : Type*) {Z V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] (S : Set Z) (H₁ H₂ : Type*)
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [RKHS 𝕜 H₁ Z V]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [RKHS 𝕜 H₂ S V] : Prop :=
  ∃ T : H₁ →L[𝕜] H₂, (∀ f₁ (x : S), T f₁ x = f₁ x) ∧ ‖T‖ ≤ 1

theorem isContractiveRestrictContained_def (𝕜 : Type*) {Z V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] (S : Set Z) (H₁ H₂ : Type*)
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [RKHS 𝕜 H₁ Z V]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [RKHS 𝕜 H₂ S V] :
    IsContractiveRestrictContained 𝕜 S H₁ H₂ ↔
      ∃ T : H₁ →L[𝕜] H₂, (∀ f₁ (x : S), T f₁ x = f₁ x) ∧ ‖T‖ ≤ 1 := by rfl

@[simp, grind =]
theorem isContractiveRestrictContained_iff {𝕜 Z V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] {S : Set Z} {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [RKHS 𝕜 H₁ Z V]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [RKHS 𝕜 H₂ S V] :
    IsContractiveRestrictContained 𝕜 S H₁ H₂ ↔
      ∃ T : H₁ →L[𝕜] H₂, (∀ f₁ (x : S), T f₁ x = f₁ x) ∧ ‖T‖ ≤ 1 := by rfl

/-- Contractive restriction containment implies restriction containment `H₁ ⊑ H₂`. -/
theorem IsContractiveRestrictContained.isRestrictContained {𝕜 Z V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] {S : Set Z} {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [RKHS 𝕜 H₁ Z V]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [RKHS 𝕜 H₂ S V]
    (h : IsContractiveRestrictContained 𝕜 S H₁ H₂) : IsRestrictContained 𝕜 S H₁ H₂ := by
  obtain ⟨T, hT, _⟩ := h; exact fun f₁ ↦ ⟨T f₁, hT f₁⟩

/-- Canonical unique contractive restriction operator `H₁ →L[𝕜] H₂` extracted from
`IsContractiveRestrictContained 𝕜 S H₁ H₂`. -/
def contractiveRestrictCLM {𝕜 Z V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] {S : Set Z} {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [RKHS 𝕜 H₁ Z V]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [RKHS 𝕜 H₂ S V]
    (h : IsContractiveRestrictContained 𝕜 S H₁ H₂) : H₁ →L[𝕜] H₂ := h.choose

@[simp, grind =]
theorem contractiveRestrictCLM_apply {𝕜 Z V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] {S : Set Z} {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [RKHS 𝕜 H₁ Z V]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [RKHS 𝕜 H₂ S V]
    (h : IsContractiveRestrictContained 𝕜 S H₁ H₂) (f₁ : H₁) (x : S) :
    contractiveRestrictCLM h f₁ x = f₁ x := h.choose_spec.1 f₁ x

theorem opNorm_contractiveRestrictCLM_le_one {𝕜 Z V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] {S : Set Z} {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [RKHS 𝕜 H₁ Z V]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [RKHS 𝕜 H₂ S V]
    (h : IsContractiveRestrictContained 𝕜 S H₁ H₂) : ‖contractiveRestrictCLM h‖ ≤ 1 :=
  h.choose_spec.2

theorem eq_contractiveRestrictCLM {𝕜 Z V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] {S : Set Z} {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [RKHS 𝕜 H₁ Z V]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [RKHS 𝕜 H₂ S V]
    (h : IsContractiveRestrictContained 𝕜 S H₁ H₂)
    {T : H₁ →L[𝕜] H₂} (hT : ∀ f₁ (x : S), T f₁ x = f₁ x) : T = contractiveRestrictCLM h :=
  RKHS.clm_coe_eq_on_unique hT (contractiveRestrictCLM_apply h)

/-- Pointwise function-restriction and norm characterization of `IsContractiveRestrictContained`
for scalar RKHSs via the restriction theorem (`RKHS.RestrictSpace`). -/
theorem isContractiveRestrictContained_iff_forall_exists_coe_eq_on_and_norm_le
    {𝕜 Z : Type*} [RCLike 𝕜] {S : Set Z} {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁] [RKHS 𝕜 H₁ Z 𝕜]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂] [RKHS 𝕜 H₂ S 𝕜] :
    IsContractiveRestrictContained 𝕜 S H₁ H₂ ↔
      ∀ f₁ : H₁, ∃ f₂ : H₂, (∀ x : S, f₂ x = f₁ x) ∧ ‖f₂‖ ≤ ‖f₁‖ := by
  rw [isContractiveRestrictContained_iff]
  refine ⟨fun ⟨T, hT_coe, hT_norm⟩ f₁ ↦ ⟨T f₁, hT_coe f₁,
    (T.le_opNorm f₁).trans (mul_le_of_le_one_left (norm_nonneg f₁) hT_norm)⟩, fun h ↦ ?_⟩
  have hq : IsContractivelyContained 𝕜 (RKHS.RestrictSpace H₁ S) H₂ := by
    rw [isContractivelyContained_iff_forall_exists_coe_eq_and_norm_le]
    intro q
    obtain ⟨f₁, rfl⟩ := Submodule.Quotient.mk_surjective
      (RKHS.pullbackKer H₁ (Subtype.val : S → Z)) q
    let p : H₁ := Submodule.starProjection (RKHS.pullbackKer H₁ (Subtype.val : S → Z))ᗮ f₁
    have hmk : (Submodule.Quotient.mk f₁ : RKHS.RestrictSpace H₁ S) = Submodule.Quotient.mk p := by
      rw [Submodule.Quotient.eq]
      have hmem := Submodule.sub_starProjection_mem_orthogonal
        (K := (RKHS.pullbackKer H₁ (Subtype.val : S → Z))ᗮ) f₁
      rwa [Submodule.orthogonal_orthogonal] at hmem
    obtain ⟨f₂, hf₂_coe, hf₂_norm⟩ := h p
    exact ⟨f₂, funext fun x ↦ by rw [hf₂_coe x, hmk, RKHS.pullbackSpace_mk_apply],
      by rw [RKHS.norm_mk_pullbackSpace_eq_norm_starProjection]; exact hf₂_norm⟩
  obtain ⟨T', hT'_coe, hT'_norm⟩ := hq
  refine ⟨T'.comp (RKHS.restrictCLM H₁ S),
    fun f₁ x ↦ by rw [ContinuousLinearMap.comp_apply, hT'_coe, RKHS.restrictCLM_apply],
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul hT'_norm (RKHS.opNorm_restrictCLM_le_one S) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1)⟩

/-- General scalar-RKHS contractive inclusion characterization: `H₁` is contractively contained
in `H₂` if and only if `M' - M` is positive semidefinite. -/
theorem isContractivelyContained_iff_posSemidef_sub {𝕜 Z H₁ H₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁] [RKHS 𝕜 H₁ Z 𝕜]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂] [RKHS 𝕜 H₂ Z 𝕜]
    {M M' : Z → Z → 𝕜} (hM : ∀ x y, RKHS.kernel H₁ x y 1 = M x y)
    (hM' : ∀ x y, RKHS.kernel H₂ x y 1 = M' x y) :
    IsContractivelyContained 𝕜 H₁ H₂ ↔ Matrix.PosSemidef (M' - M) :=
  (isContractivelyContained_iff).trans
    (RKHS.exists_clm_coe_eq_and_norm_le_one_iff_posSemidef_scalar hM hM')

/-- Aronszajn contractive inclusion: $H(M)$ is contractively contained in $H(M')$ if and only if
$M' - M$ is positive semidefinite (`Matrix.PosSemidef (M' - M)`). -/
theorem isContractivelyContained_kernelSpace_iff {𝕜 Z : Type*} [RCLike 𝕜]
    {M M' : Z → Z → 𝕜} (hM : Matrix.PosSemidef M) (hM' : Matrix.PosSemidef M') :
    IsContractivelyContained 𝕜 (KernelSpace M hM) (KernelSpace M' hM') ↔
      Matrix.PosSemidef (M' - M) :=
  isContractivelyContained_iff_posSemidef_sub (kernel_kernelSpace M hM) (kernel_kernelSpace M' hM')

/-- Tensor-space contractive containment: contractive containment of `H₁` in `H₁'` and `H₂` in
`H₂'` implies contractive containment of `RKHS.TensorProdSpace H₁ H₂` in
`RKHS.TensorProdSpace H₁' H₂'`. -/
theorem isContractivelyContained_tensorProdSpace {𝕜 Z₁ Z₂ H₁ H₂ H₁' H₂' : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁] [RKHS 𝕜 H₁ Z₁ 𝕜]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂] [RKHS 𝕜 H₂ Z₂ 𝕜]
    [NormedAddCommGroup H₁'] [InnerProductSpace 𝕜 H₁'] [CompleteSpace H₁'] [RKHS 𝕜 H₁' Z₁ 𝕜]
    [NormedAddCommGroup H₂'] [InnerProductSpace 𝕜 H₂'] [CompleteSpace H₂'] [RKHS 𝕜 H₂' Z₂ 𝕜]
    (h₁ : IsContractivelyContained 𝕜 H₁ H₁') (h₂ : IsContractivelyContained 𝕜 H₂ H₂') :
    IsContractivelyContained 𝕜 (RKHS.TensorProdSpace H₁ H₂) (RKHS.TensorProdSpace H₁' H₂') := by
  rw [isContractivelyContained_iff] at h₁ h₂ ⊢
  exact RKHS.exists_clm_coe_eq_and_norm_le_one_tensorProd
    (by simpa only [RCLike.ofReal_one, one_pow, one_smul] using
      (RKHS.exists_clm_coe_eq_and_norm_le_iff_posSemidef (H₁ := H₁) (H₂ := H₁') zero_le_one).mp h₁)
    (by simpa only [RCLike.ofReal_one, one_pow, one_smul] using
      (RKHS.exists_clm_coe_eq_and_norm_le_iff_posSemidef (H₁ := H₂) (H₂ := H₂') zero_le_one).mp h₂)

/-- Tensor-product contractive inclusion: if $H(M_1)$ is contractively contained in $H(M'_1)$ and
$H(M_2)$ is contractively contained in $H(M'_2)$, then $H(M_1 \otimes M_2)$ is contractively
contained in $H(M'_1 \otimes M'_2)$. -/
theorem isContractivelyContained_tensorKernel {𝕜 Z₁ Z₂ : Type*} [RCLike 𝕜]
    {M₁ M₁' : Z₁ → Z₁ → 𝕜} {M₂ M₂' : Z₂ → Z₂ → 𝕜}
    (hM₁ : Matrix.PosSemidef M₁) (hM₁' : Matrix.PosSemidef M₁')
    (hM₂ : Matrix.PosSemidef M₂) (hM₂' : Matrix.PosSemidef M₂')
    (h₁ : IsContractivelyContained 𝕜 (KernelSpace M₁ hM₁) (KernelSpace M₁' hM₁'))
    (h₂ : IsContractivelyContained 𝕜 (KernelSpace M₂ hM₂) (KernelSpace M₂' hM₂')) :
    IsContractivelyContained 𝕜
      (KernelSpace (tensorKernel M₁ M₂) (posSemidef_tensorKernel hM₁ hM₂))
      (KernelSpace (tensorKernel M₁' M₂') (posSemidef_tensorKernel hM₁' hM₂')) := by
  rw [isContractivelyContained_kernelSpace_iff] at h₁ h₂ ⊢
  exact RKHS.posSemidef_tensorProd_sub_tensorProd hM₁ h₁ hM₂' h₂

/-- General scalar-RKHS contractive restriction characterization: `H₁ ⊑ H₂` with a restriction
map of norm at most `1` on `S : Set Z` if and only if `M' - M|_{S × S}` is positive semidefinite.
-/
theorem isContractiveRestrictContained_iff_posSemidef_sub {𝕜 Z : Type*} [RCLike 𝕜]
    {S : Set Z} {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁] [RKHS 𝕜 H₁ Z 𝕜]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂] [RKHS 𝕜 H₂ S 𝕜]
    {M : Z → Z → 𝕜} {M' : S → S → 𝕜} (hM : ∀ x y, RKHS.kernel H₁ x y 1 = M x y)
    (hM' : ∀ x y : S, RKHS.kernel H₂ x y 1 = M' x y) :
    IsContractiveRestrictContained 𝕜 S H₁ H₂ ↔ Matrix.PosSemidef (M' - fun x y : S ↦ M x y) := by
  rw [isContractiveRestrictContained_iff]
  simpa only [RCLike.ofReal_one, one_pow, one_smul] using
    RKHS.exists_clm_coe_eq_on_and_norm_le_iff_posSemidef_scalar hM hM' zero_le_one

/-- Contractive restriction inclusion: $H(M) \sqsubseteq H(M')$ with a restriction mapping
$f \mapsto f|_{S}$ of norm at most one if and only if $M' - M|_{S \times S}$ is positive
semidefinite (`Matrix.PosSemidef (M' - fun x y : S ↦ M x y)`). -/
theorem isContractiveRestrictContained_kernelSpace_iff {𝕜 Z : Type*} [RCLike 𝕜]
    {S : Set Z} {M : Z → Z → 𝕜} {M' : S → S → 𝕜}
    (hM : Matrix.PosSemidef M) (hM' : Matrix.PosSemidef M') :
    IsContractiveRestrictContained 𝕜 S (KernelSpace M hM) (KernelSpace M' hM') ↔
      Matrix.PosSemidef (M' - fun x y : S ↦ M x y) :=
  isContractiveRestrictContained_iff_posSemidef_sub (kernel_kernelSpace M hM)
    (kernel_kernelSpace M' hM')

/-! ### 2. Superpositions of Weighted Tensor Product Kernels (Section 4.1) -/

/-- Coordinate-product tensor kernel $m_u(\mathbf{x}, \mathbf{y}) = \prod_{j \in u} m(x_j, y_j)$
for a finite coordinate subset `u : Subset d` and univariate kernel `m : D → D → 𝕜`. -/
def coordProdKernel {d : Dim} {D 𝕜 : Type*} [CommMonoid 𝕜]
    (m : D → D → 𝕜) (u : Subset d) (x y : Coord d → D) : 𝕜 :=
  ∏ j ∈ u, m (x j) (y j)

theorem coordProdKernel_def {d : Dim} {D 𝕜 : Type*} [CommMonoid 𝕜]
    (m : D → D → 𝕜) (u : Subset d) :
    coordProdKernel m u = fun x y : Coord d → D ↦ ∏ j ∈ u, m (x j) (y j) := by rfl

@[simp, grind =]
theorem coordProdKernel_apply {d : Dim} {D 𝕜 : Type*} [CommMonoid 𝕜]
    (m : D → D → 𝕜) (u : Subset d) (x y : Coord d → D) :
    coordProdKernel m u x y = ∏ j ∈ u, m (x j) (y j) := by rfl

theorem coordProdKernel_empty {d : Dim} {D 𝕜 : Type*} [CommMonoid 𝕜]
    (m : D → D → 𝕜) (x y : Coord d → D) : coordProdKernel m (∅ : Subset d) x y = 1 := by
  simp [coordProdKernel_apply]

/-- For a positive semidefinite univariate kernel `m`, every coordinate-product kernel
`coordProdKernel m u` is positive semidefinite. -/
theorem posSemidef_coordProdKernel {d : Dim} {D 𝕜 : Type*} [RCLike 𝕜]
    {m : D → D → 𝕜} (hm : Matrix.PosSemidef m) (u : Subset d) :
    Matrix.PosSemidef (coordProdKernel m u) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    rw [show coordProdKernel m (∅ : Subset d) =
        fun x y : Coord d → D ↦ 1 + (0 : (Coord d → D) → (Coord d → D) → 𝕜) x y from
      funext fun _ ↦ funext fun _ ↦ by simp]
    exact RKHS.posSemidef_const_one_add Matrix.PosSemidef.zero
  | @insert j t hjt ih =>
    have hj_psd : Matrix.PosSemidef (fun x y : Coord d → D ↦ m (x j) (y j)) :=
      hm.submatrix fun x : Coord d → D ↦ x j
    have hmul := RKHS.posSemidef_mul_sub_mul_left (A := (0 : (Coord d → D) → (Coord d → D) → 𝕜))
      (B := fun x y : Coord d → D ↦ m (x j) (y j)) (C := coordProdKernel m t)
      (by simpa using hj_psd) ih
    exact (show (fun x y : Coord d → D ↦
        m (x j) (y j) * coordProdKernel m t x y - 0 * coordProdKernel m t x y) =
        coordProdKernel m (insert j t) from
      funext fun _ ↦ funext fun _ ↦ by simp [coordProdKernel_apply, Finset.prod_insert hjt]) ▸ hmul

/-- For a positive semidefinite univariate kernel `m`, each diagonal entry `m (x j) (x j)` equals
the real-scalar cast of its nonnegative real part. -/
theorem posSemidef_diag_eq_ofReal_re {D 𝕜 : Type*} [RCLike 𝕜]
    {m : D → D → 𝕜} (hm : Matrix.PosSemidef m) (z : D) :
    m z z = (RCLike.re (m z z) : 𝕜) ∧ 0 ≤ RCLike.re (m z z) := by
  obtain ⟨hre, him⟩ := RCLike.nonneg_iff.mp (by simpa using hm.diag_nonneg (i := z))
  exact ⟨RCLike.ext (by simp) (by simp [him]), hre⟩

/-- On the diagonal, `coordProdKernel m u x x` is real and nonnegative, equal to
`∏ j ∈ u, RCLike.re (m (x j) (x j))`. -/
theorem coordProdKernel_diag_eq_ofReal_prod_re {d : Dim} {D 𝕜 : Type*} [RCLike 𝕜]
    {m : D → D → 𝕜} (hm : Matrix.PosSemidef m) (u : Subset d) (x : Coord d → D) :
    coordProdKernel m u x x = ((∏ j ∈ u, RCLike.re (m (x j) (x j)) : ℝ) : 𝕜) ∧
      RCLike.re (coordProdKernel m u x x) = ∏ j ∈ u, RCLike.re (m (x j) (x j)) ∧
      0 ≤ RCLike.re (coordProdKernel m u x x) := by
  have heq : coordProdKernel m u x x = ((∏ j ∈ u, RCLike.re (m (x j) (x j)) : ℝ) : 𝕜) := by
    rw [coordProdKernel_apply, RCLike.ofReal_prod]
    exact Finset.prod_congr rfl fun j _ ↦ (posSemidef_diag_eq_ofReal_re hm (x j)).1
  have hre : RCLike.re (coordProdKernel m u x x) = ∏ j ∈ u, RCLike.re (m (x j) (x j)) := by
    rw [heq, RCLike.ofReal_re]
  exact ⟨heq, hre, hre ▸ Finset.prod_nonneg fun j _ ↦ (posSemidef_diag_eq_ofReal_re hm (x j)).2⟩

/-- Maximal convergence domain $\mathfrak{Z}^{\boldsymbol{\eta}, m} = \{\mathbf{x} \in D^{[d]} :
\sum_{u \in \mathcal{U}_d} \eta_u m_u(\mathbf{x}, \mathbf{x}) < \infty\}$. -/
def maxDomain (d : Dim) {D 𝕜 : Type*} [RCLike 𝕜]
    (η : Subset d → ℝ) (m : D → D → 𝕜) : Set (Coord d → D) :=
  {x | Summable fun u : Subset d ↦ η u * RCLike.re (coordProdKernel m u x x)}

theorem maxDomain_def (d : Dim) {D 𝕜 : Type*} [RCLike 𝕜]
    (η : Subset d → ℝ) (m : D → D → 𝕜) :
    maxDomain d η m =
      {x | Summable fun u : Subset d ↦ η u * RCLike.re (coordProdKernel m u x x)} := by rfl

@[simp, grind =]
theorem mem_maxDomain_iff {d : Dim} {D 𝕜 : Type*} [RCLike 𝕜]
    {η : Subset d → ℝ} {m : D → D → 𝕜} {x : Coord d → D} :
    x ∈ maxDomain d η m ↔
      Summable fun u : Subset d ↦ η u * RCLike.re (coordProdKernel m u x x) := by rfl

/-- For `hm : Matrix.PosSemidef m`, membership in `maxDomain d η m` is equivalent to `𝕜`-valued
diagonal summability `Summable fun u ↦ (η u : 𝕜) * coordProdKernel m u x x`. -/
theorem mem_maxDomain_iff_summable_scalar {d : Dim} {D 𝕜 : Type*} [RCLike 𝕜]
    {η : Subset d → ℝ} {m : D → D → 𝕜} (hm : Matrix.PosSemidef m) {x : Coord d → D} :
    x ∈ maxDomain d η m ↔ Summable fun u : Subset d ↦ (η u : 𝕜) * coordProdKernel m u x x := by
  rw [mem_maxDomain_iff, show (fun u : Subset d ↦ (η u : 𝕜) * coordProdKernel m u x x) =
      fun u : Subset d ↦ ((η u * RCLike.re (coordProdKernel m u x x) : ℝ) : 𝕜) from
    funext fun u ↦ by
      obtain ⟨h1, h2, _⟩ := coordProdKernel_diag_eq_ofReal_prod_re hm u x
      rw [h2, h1, RCLike.ofReal_mul]]
  exact ⟨fun h ↦ RCLike.ofRealCLM.summable h, fun h ↦ by
    simpa only [RCLike.reCLM_apply, RCLike.ofReal_re] using RCLike.reCLM.summable h⟩

/-- Weighted tensor-product superposition kernel $M^{\boldsymbol{\eta}, m}(\mathbf{x}, \mathbf{y}) =
\sum_{u \in \mathcal{U}_d} \eta_u m_u(\mathbf{x}, \mathbf{y})$ on `maxDomain d η m`. -/
def superposKernel (d : Dim) {D 𝕜 : Type*} [RCLike 𝕜]
    (η : Subset d → ℝ) (m : D → D → 𝕜) (x y : maxDomain d η m) : 𝕜 :=
  ∑' u : Subset d, (η u : 𝕜) * coordProdKernel m u x.1 y.1

theorem superposKernel_def (d : Dim) {D 𝕜 : Type*} [RCLike 𝕜]
    (η : Subset d → ℝ) (m : D → D → 𝕜) :
    superposKernel d η m =
      fun x y : maxDomain d η m ↦ ∑' u : Subset d, (η u : 𝕜) * coordProdKernel m u x.1 y.1 := by rfl

@[simp, grind =]
theorem superposKernel_apply (d : Dim) {D 𝕜 : Type*} [RCLike 𝕜]
    (η : Subset d → ℝ) (m : D → D → 𝕜) (x y : maxDomain d η m) :
    superposKernel d η m x y = ∑' u : Subset d, (η u : 𝕜) * coordProdKernel m u x.1 y.1 := by rfl

/-- Finite-dimensional weighted superposition kernel defined directly on `Coord (.fin n) → D`. -/
def superposKernelFin (n : ℕ+) {D 𝕜 : Type*} [RCLike 𝕜]
    (η : Subset (.fin n) → ℝ) (m : D → D → 𝕜) (x y : Coord (.fin n) → D) : 𝕜 :=
  ∑ u : Subset (.fin n), (η u : 𝕜) * coordProdKernel m u x y

theorem superposKernelFin_def (n : ℕ+) {D 𝕜 : Type*} [RCLike 𝕜]
    (η : Subset (.fin n) → ℝ) (m : D → D → 𝕜) :
    superposKernelFin n η m = fun x y : Coord (.fin n) → D ↦
      ∑ u : Subset (.fin n), (η u : 𝕜) * coordProdKernel m u x y := by rfl

@[simp, grind =]
theorem superposKernelFin_apply (n : ℕ+) {D 𝕜 : Type*} [RCLike 𝕜]
    (η : Subset (.fin n) → ℝ) (m : D → D → 𝕜) (x y : Coord (.fin n) → D) :
    superposKernelFin n η m x y =
      ∑ u : Subset (.fin n), (η u : 𝕜) * coordProdKernel m u x y := by rfl

/-- Absolute / norm and scalar summability of `u ↦ (η u : 𝕜) * coordProdKernel m u x.1 y.1` for all
`x, y : maxDomain d η m`. -/
theorem summable_superposKernel {d : Dim} {D 𝕜 : Type*} [RCLike 𝕜]
    {η : Subset d → ℝ} {m : D → D → 𝕜}
    (hm : Matrix.PosSemidef m) (hη : IsWeight η) (x y : maxDomain d η m) :
    Summable (fun u : Subset d ↦ (η u : 𝕜) * coordProdKernel m u x.1 y.1) ∧
      Summable (fun u : Subset d ↦ η u * ‖coordProdKernel m u x.1 y.1‖) := by
  have hpair := RKHS.summable_smul_of_summable_re_diag hη.nonneg
    (K := fun u (a b : maxDomain d η m) ↦ coordProdKernel m u a.1 b.1)
    (fun u ↦ (posSemidef_coordProdKernel hm u).submatrix Subtype.val) (fun z ↦ z.2)
  exact ⟨hpair.1 x y, hpair.2 x y⟩

/-- The superposition kernel `superposKernel d η m` is positive semidefinite on `maxDomain d η m`.
-/
theorem posSemidef_superposKernel {d : Dim} {D 𝕜 : Type*} [RCLike 𝕜]
    {η : Subset d → ℝ} {m : D → D → 𝕜}
    (hm : Matrix.PosSemidef m) (hη : IsWeight η) : Matrix.PosSemidef (superposKernel d η m) := by
  rw [show superposKernel d η m =
      RKHS.kernelSum η (fun u (a b : maxDomain d η m) ↦ coordProdKernel m u a.1 b.1) from
    funext fun _ ↦ funext fun _ ↦ by rw [superposKernel_apply, RKHS.kernelSum_apply]]
  exact RKHS.posSemidef_kernelSum_of_summable_re_diag hη.nonneg
    (fun u ↦ (posSemidef_coordProdKernel hm u).submatrix Subtype.val) (fun z ↦ z.2)

/-- The finite-dimensional superposition kernel `superposKernelFin n η m` is positive semidefinite
on `Coord (.fin n) → D`. -/
theorem posSemidef_superposKernelFin {n : ℕ+} {D 𝕜 : Type*} [RCLike 𝕜]
    {η : Subset (.fin n) → ℝ} {m : D → D → 𝕜}
    (hm : Matrix.PosSemidef m) (hη : IsWeight η) :
    Matrix.PosSemidef (superposKernelFin n η m) := by
  rw [show superposKernelFin n η m = RKHS.kernelSum η (coordProdKernel m) from
    funext fun _ ↦ funext fun _ ↦ by
      rw [superposKernelFin_apply, RKHS.kernelSum_apply, tsum_fintype]]
  exact RKHS.posSemidef_kernelSum_of_summable_re_diag hη.nonneg
    (posSemidef_coordProdKernel hm) (fun _ ↦ Summable.of_finite)

/-- Canonical scalar RKHS $H(M^{\boldsymbol{\eta}, m})$ over `maxDomain d η m`. -/
abbrev SuperposSpace (d : Dim) {D 𝕜 : Type*} [RCLike 𝕜]
    (η : Subset d → ℝ) (m : D → D → 𝕜) (hm : Matrix.PosSemidef m) (hη : IsWeight η) : Type _ :=
  KernelSpace (superposKernel d η m) (posSemidef_superposKernel hm hη)

/-- Canonical finite-dimensional scalar RKHS $H(M^{\boldsymbol{\eta}, m})$ directly over
`Coord (.fin n) → D`. -/
abbrev SuperposSpaceFin (n : ℕ+) {D 𝕜 : Type*} [RCLike 𝕜]
    (η : Subset (.fin n) → ℝ) (m : D → D → 𝕜) (hm : Matrix.PosSemidef m) (hη : IsWeight η) :
    Type _ :=
  KernelSpace (superposKernelFin n η m) (posSemidef_superposKernelFin hm hη)

/-- Product factorization of the superposition kernel: for nonnegative coordinate weights
$\gamma_u = \prod_{j \in u} \gamma_j$ and positive semidefinite univariate kernel $m$,
$M^{\boldsymbol{\gamma}, m}(\mathbf{x}, \mathbf{y}) =
\prod_{j \in [d]} (1 + \gamma_j m(x_j, y_j))$ for all $\mathbf{x}, \mathbf{y} \in
\mathfrak{Z}^{\boldsymbol{\gamma}, m}$ and all $d \in \mathbb{N}_+ \cup \{\infty\}$. -/
theorem superposKernel_prod_weight_eq_tprod {d : Dim} {D 𝕜 : Type*} [RCLike 𝕜]
    {γ_seq : Coord d → ℝ} (hγ_seq : ∀ j, 0 ≤ γ_seq j)
    {m : D → D → 𝕜} (hm : Matrix.PosSemidef m)
    (x y : maxDomain d (fun u : Subset d ↦ ∏ j ∈ u, γ_seq j) m) :
    superposKernel d (fun u : Subset d ↦ ∏ j ∈ u, γ_seq j) m x y =
      ∏' j : Coord d, (1 + (γ_seq j : 𝕜) * m (x.1 j) (y.1 j)) := by
  have hsum_single : ∀ a : maxDomain d (fun u : Subset d ↦ ∏ j ∈ u, γ_seq j) m,
      Summable fun j : Coord d ↦ γ_seq j * RCLike.re (m (a.1 j) (a.1 j)) := fun a ↦
    ((mem_maxDomain_iff.mp a.2).comp_injective
      (fun _ _ hij ↦ Finset.singleton_injective hij :
        Function.Injective fun j : Coord d ↦ ({j} : Subset d))).congr fun j ↦ by
      simp [coordProdKernel_apply]
  have hsum_norm : Summable fun j : Coord d ↦ ‖(γ_seq j : 𝕜) * m (x.1 j) (y.1 j)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (((hsum_single x).add (hsum_single y)).mul_left (2⁻¹ : ℝ))
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hγ_seq j)]
    linarith [mul_le_mul_of_nonneg_left (RKHS.norm_apply_le_re_diag_add hm (x.1 j) (y.1 j))
      (hγ_seq j)]
  rw [tprod_one_add (summable_finsetProd_of_summable_norm hsum_norm), superposKernel_apply]
  exact tsum_congr fun u ↦ by
    rw [coordProdKernel_apply, Finset.prod_mul_distrib, RCLike.ofReal_prod]

/-- Finite-dimensional maximal convergence domain: for $d \in \mathbb{N}_+$,
$\mathfrak{Z}^{\boldsymbol{\eta}, m} = D^{[d]}$. -/
@[simp]
theorem maxDomain_fin_eq_univ (n : ℕ+) {D 𝕜 : Type*} [RCLike 𝕜]
    (η : Subset (.fin n) → ℝ) (m : D → D → 𝕜) : maxDomain (.fin n) η m = Set.univ := by
  ext x; simp only [mem_maxDomain_iff, Set.mem_univ, iff_true]; exact Summable.of_finite

/-- For $d \in \mathbb{N}_+$ and nonempty `D`, `maxDomain (.fin n) η m` is nonempty. -/
theorem nonempty_maxDomain_fin (n : ℕ+) {D 𝕜 : Type*} [RCLike 𝕜] [Nonempty D]
    (η : Subset (.fin n) → ℝ) (m : D → D → 𝕜) : (maxDomain (.fin n) η m).Nonempty := by
  rw [maxDomain_fin_eq_univ]; exact Set.univ_nonempty

/-- Diagonal infimum $q := \inf_{x \in D} \mathrm{Re}\, m(x, x)$ of a univariate kernel `m`. -/
def diagInf {D 𝕜 : Type*} [RCLike 𝕜] (m : D → D → 𝕜) : ℝ :=
  sInf (Set.range fun x : D ↦ RCLike.re (m x x))

theorem diagInf_def {D 𝕜 : Type*} [RCLike 𝕜] (m : D → D → 𝕜) :
    diagInf m = sInf (Set.range fun x : D ↦ RCLike.re (m x x)) := by rfl

/-- The diagonal real-part range of a positive semidefinite kernel is bounded below by `0`. -/
theorem bddBelow_range_re_diag {D 𝕜 : Type*} [RCLike 𝕜]
    {m : D → D → 𝕜} (hm : Matrix.PosSemidef m) :
    BddBelow (Set.range fun x : D ↦ RCLike.re (m x x)) :=
  ⟨0, fun _ ⟨x, hx⟩ ↦ hx ▸ (posSemidef_diag_eq_ofReal_re hm x).2⟩

/-- `diagInf m` is nonnegative for any positive semidefinite kernel `m`. -/
theorem diagInf_nonneg {D 𝕜 : Type*} [RCLike 𝕜]
    {m : D → D → 𝕜} (hm : Matrix.PosSemidef m) : 0 ≤ diagInf m := by
  by_cases hD : Nonempty D
  · exact le_csInf (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦
      hx ▸ (posSemidef_diag_eq_ofReal_re hm x).2
  · rw [diagInf_def, show (Set.range fun x : D ↦ RCLike.re (m x x)) = ∅ from
      Set.eq_empty_of_forall_notMem fun _ ⟨x, _⟩ ↦ hD ⟨x⟩, Real.sInf_empty]

/-- Pointwise lower bound `diagInf m ≤ RCLike.re (m x x)` for every `x : D`. -/
theorem diagInf_le_re_diag {D 𝕜 : Type*} [RCLike 𝕜]
    {m : D → D → 𝕜} (hm : Matrix.PosSemidef m) (x : D) : diagInf m ≤ RCLike.re (m x x) :=
  csInf_le (bddBelow_range_re_diag hm) ⟨x, rfl⟩

private lemma summable_half_pow_pnat : Summable fun j : ℕ+ ↦ (2⁻¹ : ℝ) ^ (j : ℕ) := by
  have hgeom_nat : Summable fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by positivity) (by norm_num))
  refine (Equiv.pnatEquivNat.summable_iff.mpr hgeom_nat).congr fun j ↦ ?_
  change (2⁻¹ : ℝ) ^ (j.natPred + 1) = (2⁻¹ : ℝ) ^ (j : ℕ)
  rw [PNat.natPred_add_one]

private lemma tsum_half_pow_pnat_le_one : ∑' j : ℕ+, (2⁻¹ : ℝ) ^ (j : ℕ) ≤ 1 := by
  have h1 : (∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1)) = 1 := by
    rw [show (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1)) = fun n : ℕ ↦ (2⁻¹ : ℝ) * ((1 / 2 : ℝ) ^ n) from
      funext fun n ↦ by ring, tsum_mul_left, tsum_geometric_two]; norm_num
  have h2 : (∑' j : ℕ+, (2⁻¹ : ℝ) ^ (j : ℕ)) = ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) := by
    rw [← Equiv.pnatEquivNat.tsum_eq]
    exact tsum_congr fun j ↦ by
      change (2⁻¹ : ℝ) ^ (j : ℕ) = (2⁻¹ : ℝ) ^ (j.natPred + 1); rw [PNat.natPred_add_one]
  linarith

/-- Infinite-dimensional nonemptiness criterion for the maximal convergence domain: for
$d = \infty$, nonempty $D$, positive semidefinite $m$, and $\boldsymbol{\eta} \in
\mathcal{W}_\infty$, $\mathfrak{Z}^{\boldsymbol{\eta}, m} \neq \emptyset \iff
\sum_{u \in \mathcal{U}_\infty} q^{|u|} \eta_u < \infty$ where
$q = \inf_{x \in D} \mathrm{Re}\, m(x, x)$. -/
theorem nonempty_maxDomain_inf_iff {D 𝕜 : Type*} [RCLike 𝕜] [Nonempty D]
    {η : Subset .inf → ℝ} {m : D → D → 𝕜} (hm : Matrix.PosSemidef m) (hη : IsWeight η) :
    (maxDomain .inf η m).Nonempty ↔ Summable fun u : Subset .inf ↦ diagInf m ^ u.card * η u := by
  set q := diagInf m
  have hq0 : 0 ≤ q := diagInf_nonneg hm
  constructor
  · rintro ⟨x, hx⟩
    refine Summable.of_nonneg_of_le (fun u ↦ mul_nonneg (pow_nonneg hq0 u.card) (hη.nonneg u))
      (fun u ↦ ?_) hx
    rw [(coordProdKernel_diag_eq_ofReal_prod_re hm u x).2.1, mul_comm]
    exact mul_le_mul_of_nonneg_left ((Finset.prod_const q).symm.trans_le <|
      Finset.prod_le_prod₀ (fun _ _ ↦ hq0) fun j _ ↦ diagInf_le_re_diag hm (x j)) (hη.nonneg u)
  · intro hsum
    rcases eq_or_lt_of_le hq0 with hq_zero | hq_pos
    · let M : ℕ+ → ℝ := fun j ↦ 1 + ∑ u ∈ (prefixSet .inf (Coord.mkInf j)).powerset, η u
      have hM_pos : ∀ j : ℕ+, 0 < M j := fun j ↦ by
        linarith [Finset.sum_nonneg (s := (prefixSet .inf (Coord.mkInf j)).powerset)
          fun u _ ↦ hη.nonneg u]
      have hex_x : ∀ j : Coord .inf,
          ∃ z : D, RCLike.re (m z z) < min 1 ((2⁻¹ : ℝ) ^ (j.1 : ℕ) / M j.1) := fun j ↦ by
        have hpos : 0 < min 1 ((2⁻¹ : ℝ) ^ (j.1 : ℕ) / M j.1) :=
          lt_min zero_lt_one (div_pos (pow_pos (by positivity) _) (hM_pos j.1))
        have hlt : sInf (Set.range fun z : D ↦ RCLike.re (m z z)) <
            min 1 ((2⁻¹ : ℝ) ^ (j.1 : ℕ) / M j.1) := by change q < _; linarith
        obtain ⟨_, ⟨z, rfl⟩, hz⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hlt
        exact ⟨z, hz⟩
      choose x hx using hex_x
      refine ⟨x, summable_of_sum_le (c := η ∅ + ∑' j : ℕ+, (2⁻¹ : ℝ) ^ (j : ℕ))
        (fun u ↦ mul_nonneg (hη.nonneg u) (coordProdKernel_diag_eq_ofReal_prod_re hm u x).2.2)
        fun F ↦ ?_⟩
      let F' := F.erase ∅
      have hsplit : ∑ u ∈ F, η u * RCLike.re (coordProdKernel m u x x) ≤
          η ∅ + ∑ u ∈ F', η u * RCLike.re (coordProdKernel m u x x) := by
        by_cases hmem : (∅ : Subset .inf) ∈ F
        · rw [← Finset.add_sum_erase F _ hmem]; simp [F']
        · dsimp [F']; rw [Finset.erase_eq_of_notMem hmem]; linarith [hη.nonneg ∅]
      let J : Finset ℕ+ := F'.image fun u ↦ (maxIdx u).toPNat'
      have hpart : ∑ u ∈ F', η u * RCLike.re (coordProdKernel m u x x) ≤
          ∑ j ∈ J, (2⁻¹ : ℝ) ^ (j : ℕ) := by
        have hdisj : (J : Set ℕ+).PairwiseDisjoint
            (fun j : ℕ+ ↦ F'.filter fun u ↦ maxIdx u = (j : ℕ)) := fun j₁ _ j₂ _ hjne ↦
          Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hjne <| PNat.coe_injective <| by
            rw [← (Finset.mem_filter.mp hu₁).2, ← (Finset.mem_filter.mp hu₂).2]
        have hbiUnion : F' = J.biUnion (fun j ↦ F'.filter fun u ↦ maxIdx u = (j : ℕ)) := by
          ext u; simp only [Finset.mem_biUnion, Finset.mem_filter]
          refine ⟨fun hu ↦ ⟨(maxIdx u).toPNat', Finset.mem_image_of_mem _ hu, hu, by
            have hmpos : 0 < maxIdx u := maxIdx_pos_iff.mpr
              (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hu).1)
            rw [Nat.toPNat'_coe, ite_eq_left_iff.mpr fun h ↦ absurd hmpos h]⟩,
            fun ⟨_, _, hu, _⟩ ↦ hu⟩
        rw [hbiUnion, Finset.sum_biUnion hdisj]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hterm : ∀ u ∈ F'.filter (fun u ↦ maxIdx u = (j : ℕ)),
            η u * RCLike.re (coordProdKernel m u x x) ≤ η u * ((2⁻¹ : ℝ) ^ (j : ℕ) / M j) := by
          intro u hu
          have hmax : maxIdx u = (j : ℕ) := (Finset.mem_filter.mp hu).2
          have hj_in_u : Coord.mkInf j ∈ u := by
            obtain ⟨k, hku, hk_eq⟩ := u.exists_mem_eq_sup
              (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp (Finset.mem_filter.mp hu).1).1)
              (fun z : Coord .inf ↦ (z.1 : ℕ))
            exact (show k = Coord.mkInf j from Subtype.ext <| PNat.coe_injective <| by
              rw [← maxIdx_def] at hk_eq; simpa [Coord.val_mkInf, hmax] using hk_eq.symm) ▸ hku
          rw [(coordProdKernel_diag_eq_ofReal_prod_re hm u x).2.1,
            ← Finset.mul_prod_erase u _ hj_in_u]
          refine mul_le_mul_of_nonneg_left ?_ (hη.nonneg u)
          have h2 : ∏ k ∈ u.erase (Coord.mkInf j), RCLike.re (m (x k) (x k)) ≤ 1 :=
            Finset.prod_le_one₀ (fun k _ ↦ (posSemidef_diag_eq_ofReal_re hm (x k)).2)
              (fun k _ ↦ (hx k).le.trans (min_le_left _ _))
          exact ((mul_le_mul_of_nonneg_left h2
            (posSemidef_diag_eq_ofReal_re hm (x (Coord.mkInf j))).2).trans_eq (mul_one _)).trans
            ((hx (Coord.mkInf j)).le.trans (min_le_right _ _))
        have hsub_pow : F'.filter (fun u ↦ maxIdx u = (j : ℕ)) ⊆
            (prefixSet .inf (Coord.mkInf j)).powerset := fun u hu ↦ by
          rw [Finset.mem_powerset, subset_prefixSet_iff_maxIdx_le, Coord.val_mkInf,
            (Finset.mem_filter.mp hu).2]
        have hdn : 0 ≤ (2⁻¹ : ℝ) ^ (j : ℕ) / M j := div_nonneg (by positivity) (hM_pos j).le
        exact (Finset.sum_le_sum hterm).trans <| (Finset.sum_mul _ _ _).symm.trans_le <|
          (mul_le_mul_of_nonneg_right
            ((Finset.sum_le_sum_of_subset_of_nonneg hsub_pow fun u _ _ ↦ hη.nonneg u).trans
              (by dsimp [M]; linarith)) hdn).trans_eq (mul_div_cancel₀ _ (hM_pos j).ne')
      linarith [summable_half_pow_pnat.sum_le_tsum J fun _ _ ↦ by positivity]
    · have hex_x : ∀ j : Coord .inf,
          ∃ z : D, RCLike.re (m z z) < q * Real.exp ((2⁻¹ : ℝ) ^ (j.1 : ℕ)) := fun j ↦ by
        have hlt : sInf (Set.range fun z : D ↦ RCLike.re (m z z)) <
            q * Real.exp ((2⁻¹ : ℝ) ^ (j.1 : ℕ)) :=
          lt_mul_of_one_lt_right hq_pos (Real.one_lt_exp_iff.mpr (pow_pos (by positivity) _))
        obtain ⟨_, ⟨z, rfl⟩, hz⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hlt
        exact ⟨z, hz⟩
      choose x hx using hex_x
      refine ⟨x, Summable.of_nonneg_of_le
        (fun u ↦ mul_nonneg (hη.nonneg u) (coordProdKernel_diag_eq_ofReal_prod_re hm u x).2.2)
        (fun u ↦ ?_) (hsum.mul_left (Real.exp 1))⟩
      rw [(coordProdKernel_diag_eq_ofReal_prod_re hm u x).2.1]
      have hsum_le : ∑ j ∈ u, (2⁻¹ : ℝ) ^ (j.1 : ℕ) ≤ 1 := by
        rw [← Finset.sum_image (f := fun k : ℕ+ ↦ (2⁻¹ : ℝ) ^ (k : ℕ))
          (g := fun j : Coord .inf ↦ j.1) fun _ _ _ _ h ↦ Subtype.ext h]
        exact (summable_half_pow_pnat.sum_le_tsum _ fun _ _ ↦ by positivity).trans
          tsum_half_pow_pnat_le_one
      have hprod_le : ∏ j ∈ u, RCLike.re (m (x j) (x j)) ≤ Real.exp 1 * q ^ u.card :=
        calc ∏ j ∈ u, RCLike.re (m (x j) (x j))
            ≤ ∏ j ∈ u, (q * Real.exp ((2⁻¹ : ℝ) ^ (j.1 : ℕ))) :=
              Finset.prod_le_prod₀ (fun j _ ↦ (posSemidef_diag_eq_ofReal_re hm (x j)).2)
                fun j _ ↦ (hx j).le
          _ = q ^ u.card * Real.exp (∑ j ∈ u, (2⁻¹ : ℝ) ^ (j.1 : ℕ)) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Real.exp_sum]
          _ ≤ q ^ u.card * Real.exp 1 :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_le) (pow_nonneg hq_pos.le _)
          _ = Real.exp 1 * q ^ u.card := mul_comm _ _
      exact (mul_le_mul_of_nonneg_left hprod_le (hη.nonneg u)).trans_eq (by ring)

/-- Univariate kernel inclusion consequences: if $m \neq 0$ and $H(m) \subseteq H(1 + m^\uparrow)$
with unit-ball inclusion norm supremum bounded by $C$, then $H(m)$ is nontrivial, embeds
continuously into $H(1 + m^\uparrow)$ with norm at most $C$, satisfies
$C^2 (1 + m^\uparrow) - m \succeq 0$, is contractively contained in $H(C^2 (1 + m^\uparrow))$,
satisfies $\mathrm{Re}\, m(x, x) \le C^2 (1 + \mathrm{Re}\, m^\uparrow(x, x))$, and has $0 < C$.
-/
theorem remark_univariate_inclusion {D 𝕜 : Type*} [RCLike 𝕜]
    {m m_up : D → D → 𝕜} (hm : Matrix.PosSemidef m) (hm_ne : m ≠ 0)
    (hm_up : Matrix.PosSemidef m_up) {C : ℝ}
    (hinc : ∀ f : KernelSpace m hm,
      ∃ g : KernelSpace (fun x y ↦ 1 + m_up x y) (RKHS.posSemidef_const_one_add hm_up),
        ⇑g = ⇑f)
    (hC_sup : sSup {r : ℝ | ∃ (f : KernelSpace m hm)
      (g : KernelSpace (fun x y ↦ 1 + m_up x y) (RKHS.posSemidef_const_one_add hm_up)),
      ‖f‖ ≤ 1 ∧ ⇑g = ⇑f ∧ r = ‖g‖} ≤ C) :
    Nontrivial (KernelSpace m hm) ∧
      (∃ T : KernelSpace m hm →L[𝕜]
          KernelSpace (fun x y ↦ 1 + m_up x y) (RKHS.posSemidef_const_one_add hm_up),
        (∀ f x, T f x = f x) ∧ ‖T‖ ≤ C) ∧
      Matrix.PosSemidef ((C : 𝕜) ^ 2 • (fun x y ↦ 1 + m_up x y) - m) ∧
      IsContractivelyContained 𝕜 (KernelSpace m hm)
        (KernelSpace ((C : 𝕜) ^ 2 • fun x y ↦ 1 + m_up x y)
          ((RKHS.posSemidef_const_one_add hm_up).smul
            (by rw [← RCLike.ofReal_pow]; exact RCLike.ofReal_nonneg.mpr (sq_nonneg C)))) ∧
      (∀ x : D, RCLike.re (m x x) ≤ C ^ 2 * (1 + RCLike.re (m_up x x))) ∧
      0 < C := by
  have hnt : Nontrivial (KernelSpace m hm) := (nontrivial_kernelSpace_iff m hm).mpr hm_ne
  obtain ⟨T, hT_coe, hT_norm⟩ := RKHS.opNorm_inclusion_le_of_forall_coe_eq hinc hC_sup
  have hC_pos : 0 < C := by
    obtain ⟨f, hf⟩ := @exists_ne (KernelSpace m hm) hnt 0
    have hTf_ne : T f ≠ 0 := fun h0 ↦ hf <| RKHS.ext fun x ↦ by
      simpa [hT_coe f x] using congrArg (fun g : KernelSpace (fun x y ↦ 1 + m_up x y)
        (RKHS.posSemidef_const_one_add hm_up) ↦ g x) h0
    have hT_pos : 0 < ‖T‖ := by
      by_contra hle; push Not at hle
      exact (norm_pos_iff.mpr hTf_ne).not_ge
        ((T.le_opNorm f).trans (mul_nonpos_of_nonpos_of_nonneg hle (norm_nonneg f)))
    exact hT_pos.trans_le hT_norm
  have hpsd := RKHS.posSemidef_smul_one_add_sub_of_subset (kernel_kernelSpace m hm)
    (kernel_kernelSpace (fun x y ↦ 1 + m_up x y) (RKHS.posSemidef_const_one_add hm_up))
    hinc hC_sup
  refine ⟨hnt, ⟨T, hT_coe, hT_norm⟩, hpsd,
    (isContractivelyContained_kernelSpace_iff hm _).mpr hpsd, fun x ↦ ?_, hC_pos⟩
  have hdiag : 0 ≤ RCLike.re (((C : 𝕜) ^ 2 • (fun x y ↦ 1 + m_up x y) - m) x x) :=
    (posSemidef_diag_eq_ofReal_re hpsd x).2
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← RCLike.ofReal_pow, map_sub,
    RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero, map_add,
    RCLike.one_re] at hdiag
  linarith

private lemma tsum_ofReal_ne_top_iff_summable_of_nonneg {α : Type*} {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) : (∑' a, ENNReal.ofReal (f a)) ≠ ⊤ ↔ Summable f := by
  let g : α → NNReal := fun a ↦ ⟨f a, hf a⟩
  rw [show (fun a ↦ ENNReal.ofReal (f a)) = fun a ↦ (g a : ℝ≥0∞) from
    funext fun a ↦ ENNReal.ofReal_eq_coe_nnreal (hf a), ENNReal.tsum_coe_ne_top_iff_summable_coe]
  rfl

/-- Double-sum identity in $[0, \infty]$: for $q \ge 0$ and $\boldsymbol{\eta} \in
\mathcal{S}_{d, C}$, $\sum_{u \in \mathcal{U}_d} q^{|u|} (T^\uparrow_{d, C} \boldsymbol{\eta})_u
= \sum_{v \in \mathcal{U}_d} (1 + q)^{|v|} C^{2|v|} \eta_v$. -/
theorem tsum_pow_card_mul_sumOp_ennreal {d : Dim} {q C : ℝ}
    (hq : 0 ≤ q) {η : Subset d → ℝ} (hη : IsSummableWeight C η) :
    (∑' u : Subset d, ENNReal.ofReal (q ^ u.card * sumOp C η u)) =
      ∑' v : Subset d, ENNReal.ofReal ((1 + q) ^ v.card * C ^ (2 * v.card) * η v) := by
  have hC_nn : ∀ k : ℕ, 0 ≤ C ^ (2 * k) := fun k ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg C) k
  have h1 : ∀ u : Subset d, ENNReal.ofReal (q ^ u.card * sumOp C η u) =
      ∑' v : Subset d,
        ENNReal.ofReal (if u ⊆ v then q ^ u.card * (C ^ (2 * v.card) * η v) else 0) :=
    fun u ↦ by
      rw [sumOp_apply, ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
        (fun v ↦ mul_nonneg (pow_nonneg hq _) (by
          split_ifs
          · exact mul_nonneg (hC_nn _) (hη.nonneg v)
          · exact le_rfl))
        ((hη.summable_subset u).mul_left (q ^ u.card))]
      exact tsum_congr fun v ↦ by split_ifs <;> simp
  simp_rw [h1]; rw [tsum_comm]
  refine tsum_congr fun v ↦ ?_
  rw [tsum_eq_sum (s := v.powerset) fun u hu ↦ by rw [Finset.mem_powerset] at hu; simp [hu],
    Finset.sum_congr rfl fun u hu ↦ show ENNReal.ofReal
        (if u ⊆ v then q ^ u.card * (C ^ (2 * v.card) * η v) else 0) =
        ENNReal.ofReal (q ^ u.card * (C ^ (2 * v.card) * η v)) by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_powerset.mp hu) h],
    ← ENNReal.ofReal_sum_of_nonneg fun u _ ↦ mul_nonneg (pow_nonneg hq _)
      (mul_nonneg (hC_nn _) (hη.nonneg v)), ← Finset.sum_mul,
    show (∑ u ∈ v.powerset, q ^ u.card) = (1 + q) ^ v.card by
      simpa [add_comm] using Finset.sum_pow_mul_eq_add_pow q 1 v, mul_assoc]

/-- Maximal-domain nonemptiness characterization for transformed weights: for $d = \infty$,
nonempty $D$, positive semidefinite $m^\uparrow$, and $\boldsymbol{\eta} \in \mathcal{S}_{\infty,
C}$, $\mathfrak{Z}^{T^\uparrow_{\infty, C} \boldsymbol{\eta}, m^\uparrow} \neq \emptyset \iff
\boldsymbol{\eta} \in \mathcal{S}_{\infty, \widetilde{C}}$ with $\widetilde{C} =
\sqrt{1 + \inf_{x \in D} \mathrm{Re}\, m^\uparrow(x, x)} \cdot C$. -/
theorem nonempty_maxDomain_sumOp_inf_iff {D 𝕜 : Type*} [RCLike 𝕜] [Nonempty D]
    {m_up : D → D → 𝕜} (hm_up : Matrix.PosSemidef m_up)
    {C : ℝ} {η : Subset .inf → ℝ} (hη : IsSummableWeight C η) :
    (maxDomain .inf (sumOp C η) m_up).Nonempty ↔
      IsSummableWeight (Real.sqrt (1 + diagInf m_up) * C) η := by
  set q := diagInf m_up
  have hq : 0 ≤ q := diagInf_nonneg hm_up
  rw [nonempty_maxDomain_inf_iff hm_up (sumOp_isWeight hη.isWeight), isSummableWeight_iff]
  simp_rw [show ∀ v : Subset .inf, (Real.sqrt (1 + q) * C) ^ (2 * v.card) * η v =
      (1 + q) ^ v.card * C ^ (2 * v.card) * η v from fun v ↦ by
    rw [mul_pow, pow_mul (Real.sqrt (1 + q)), Real.sq_sqrt (by linarith)]]
  change (Summable fun u : Subset .inf ↦ q ^ u.card * sumOp C η u) ↔ _
  rw [← tsum_ofReal_ne_top_iff_summable_of_nonneg (fun u ↦
      mul_nonneg (pow_nonneg hq _) (sumOp_nonneg hη.isWeight u)),
    tsum_pow_card_mul_sumOp_ennreal hq hη,
    tsum_ofReal_ne_top_iff_summable_of_nonneg (fun v ↦ mul_nonneg (mul_nonneg
      (pow_nonneg (by linarith) _) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg C) _))
      (hη.nonneg v))]
  exact ⟨fun hs ↦ ⟨hη.isWeight, hs⟩, fun h ↦ h.2⟩

/-- Diagonal infimum comparison and domain nonemptiness transfer: under the univariate inclusion
bound on nonempty $D$ with $m \neq 0$,
$\inf_{x \in D} \mathrm{Re}\, m(x, x) \le (1 + \inf_{x \in D} \mathrm{Re}\, m^\uparrow(x, x))
C^2$, and for $d = \infty$, $\mathfrak{Z}^{T^\uparrow_{\infty, C} \boldsymbol{\eta}, m^\uparrow}
\neq \emptyset \implies \mathfrak{Z}^{\boldsymbol{\eta}, m} \neq \emptyset$. -/
theorem diagInf_le_and_nonempty_maxDomain_of_sumOp {D 𝕜 : Type*} [RCLike 𝕜] [Nonempty D]
    {m m_up : D → D → 𝕜} (hm : Matrix.PosSemidef m) (hm_ne : m ≠ 0)
    (hm_up : Matrix.PosSemidef m_up) {C : ℝ}
    (hinc : ∀ f : KernelSpace m hm,
      ∃ g : KernelSpace (fun x y ↦ 1 + m_up x y) (RKHS.posSemidef_const_one_add hm_up),
        ⇑g = ⇑f)
    (hC_sup : sSup {r : ℝ | ∃ (f : KernelSpace m hm)
      (g : KernelSpace (fun x y ↦ 1 + m_up x y) (RKHS.posSemidef_const_one_add hm_up)),
      ‖f‖ ≤ 1 ∧ ⇑g = ⇑f ∧ r = ‖g‖} ≤ C) :
    diagInf m ≤ (1 + diagInf m_up) * C ^ 2 ∧
      ∀ {η : Subset .inf → ℝ}, IsSummableWeight C η →
        (maxDomain .inf (sumOp C η) m_up).Nonempty → (maxDomain .inf η m).Nonempty := by
  obtain ⟨_, _, _, _, hdiag, hC⟩ := remark_univariate_inclusion hm hm_ne hm_up hinc hC_sup
  have hC2 : 0 < C ^ 2 := sq_pos_of_pos hC
  have hinf_le : diagInf m ≤ (1 + diagInf m_up) * C ^ 2 := by
    have hle_div : (diagInf m / C ^ 2 - 1) ≤ diagInf m_up :=
      le_csInf (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ by
        rw [← hx, sub_le_iff_le_add, div_le_iff₀ hC2]
        linarith [(diagInf_le_re_diag hm x).trans (hdiag x)]
    have hmul := mul_le_mul_of_nonneg_right (add_le_add_left hle_div 1) hC2.le
    have hcancel : (1 + (diagInf m / C ^ 2 - 1)) * C ^ 2 = diagInf m := by field_simp; ring
    linarith
  refine ⟨hinf_le, fun {η} hη hne_up ↦ ?_⟩
  rw [nonempty_maxDomain_inf_iff hm hη.isWeight]
  refine Summable.of_nonneg_of_le
    (fun u ↦ mul_nonneg (pow_nonneg (diagInf_nonneg hm) _) (hη.nonneg u))
    (fun u ↦ mul_le_mul_of_nonneg_right ?_ (hη.nonneg u))
    ((nonempty_maxDomain_sumOp_inf_iff hm_up hη).mp hne_up).summable
  rw [show (Real.sqrt (1 + diagInf m_up) * C) ^ (2 * u.card) =
      ((1 + diagInf m_up) * C ^ 2) ^ u.card by
    rw [mul_pow, pow_mul (Real.sqrt _), Real.sq_sqrt (by linarith [diagInf_nonneg hm_up]),
      pow_mul C, mul_pow]]
  exact pow_le_pow_left₀ (diagInf_nonneg hm) hinf_le u.card

/-! ### 3. Main Embedding and Restriction Theorems (Sections 4.2 & 4.3) -/

/-- Monotonicity of `maxDomain` and contractive restriction containment under pointwise weight
dominance $\boldsymbol{\eta}_1 \le \boldsymbol{\eta}_2$. -/
theorem superpos_mono_weight {d : Dim} {D 𝕜 : Type*} [RCLike 𝕜]
    {m : D → D → 𝕜} (hm : Matrix.PosSemidef m)
    {η₁ η₂ : Subset d → ℝ} (hη₁ : IsWeight η₁) (hη₂ : IsWeight η₂)
    (hle : ∀ u, η₁ u ≤ η₂ u) :
    maxDomain d η₂ m ⊆ maxDomain d η₁ m ∧
      (∃ T : SuperposSpace d η₁ m hm hη₁ →L[𝕜] SuperposSpace d η₂ m hm hη₂,
        (∀ f (x : maxDomain d η₂ m), T f x = f ⟨x.1,
          mem_maxDomain_iff.mpr <| Summable.of_nonneg_of_le
            (fun u ↦ mul_nonneg (hη₁.nonneg u)
              (coordProdKernel_diag_eq_ofReal_prod_re hm u x.1).2.2)
            (fun u ↦ mul_le_mul_of_nonneg_right (hle u)
              (coordProdKernel_diag_eq_ofReal_prod_re hm u x.1).2.2)
            (mem_maxDomain_iff.mp x.2)⟩) ∧ ‖T‖ ≤ 1) := by
  have hsub : maxDomain d η₂ m ⊆ maxDomain d η₁ m := fun x hx ↦
    mem_maxDomain_iff.mpr <| Summable.of_nonneg_of_le
      (fun u ↦ mul_nonneg (hη₁.nonneg u) (coordProdKernel_diag_eq_ofReal_prod_re hm u x).2.2)
      (fun u ↦ mul_le_mul_of_nonneg_right (hle u)
        (coordProdKernel_diag_eq_ofReal_prod_re hm u x).2.2) (mem_maxDomain_iff.mp hx)
  refine ⟨hsub, ?_⟩
  let φ : maxDomain d η₂ m → maxDomain d η₁ m := fun x ↦ ⟨x.1, hsub x.2⟩
  refine (RKHS.exists_clm_coe_eq_comp_and_norm_le_iff_posSemidef φ zero_le_one).mpr
    ((posSemidef_kernelSpace_submatrix_iff (posSemidef_superposKernel hm hη₁)
      (posSemidef_superposKernel hm hη₂) φ).mpr ?_)
  let K : Subset d → maxDomain d η₂ m → maxDomain d η₂ m → 𝕜 :=
    fun u a b ↦ coordProdKernel m u a.1 b.1
  have hks := RKHS.posSemidef_kernelSum_of_summable_re_diag (w := fun u ↦ η₂ u - η₁ u)
    (fun u ↦ sub_nonneg.mpr (hle u))
    (fun u ↦ (posSemidef_coordProdKernel hm u).submatrix Subtype.val)
    fun z ↦ ((mem_maxDomain_iff.mp z.2).sub (mem_maxDomain_iff.mp (hsub z.2))).congr fun u ↦
      (sub_mul (η₂ u) (η₁ u) _).symm
  refine (show RKHS.kernelSum (fun u ↦ η₂ u - η₁ u) K =
      superposKernel d η₂ m - fun x y : maxDomain d η₂ m ↦ superposKernel d η₁ m (φ x) (φ y) from
    funext fun x ↦ funext fun y ↦ ?_) ▸ hks
  rw [RKHS.kernelSum_apply]
  change (∑' u : Subset d, ((η₂ u - η₁ u : ℝ) : 𝕜) * coordProdKernel m u x.1 y.1) =
    superposKernel d η₂ m x y - superposKernel d η₁ m (φ x) (φ y)
  rw [superposKernel_apply, superposKernel_apply, ← (summable_superposKernel hm hη₂ x y).1.tsum_sub
    (summable_superposKernel hm hη₁ (φ x) (φ y)).1]
  exact tsum_congr fun u ↦ by rw [RCLike.ofReal_sub, sub_mul]

private lemma shiftedProd_eq_sum_coordProdKernel {d : Dim} {D 𝕜 : Type*} [RCLike 𝕜]
    (C : ℝ) (m_up : D → D → 𝕜) (u : Subset d) (x y : Coord d → D) :
    (∏ j ∈ u, ((C : 𝕜) ^ 2 * (1 + m_up (x j) (y j)))) =
      (C : 𝕜) ^ (2 * u.card) * ∑ v ∈ u.powerset, coordProdKernel m_up v x y := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul, mul_comm 2 u.card,
    Finset.prod_one_add]
  rfl

/-- Superposition kernel series expansion for transformed weights: for any dimension
$d \in \mathbb{N}_+ \cup \{\infty\}$, positive semidefinite $m^\uparrow$, real $C$,
$\boldsymbol{\eta} \in \mathcal{S}_{d, C}$, and $\mathbf{x}, \mathbf{y} \in
\mathfrak{Z}^{T^\uparrow_{d, C} \boldsymbol{\eta}, m^\uparrow}$,
$M^{T^\uparrow_{d, C} \boldsymbol{\eta}, m^\uparrow}(\mathbf{x}, \mathbf{y}) =
\sum_{u \in \mathcal{U}_d} \eta_u \prod_{j \in u} (C^2 (1 + m^\uparrow(x_j, y_j)))$ with
absolutely convergent series. -/
theorem superposKernel_sumOp_eq_tsum_shifted {d : Dim} {D 𝕜 : Type*} [RCLike 𝕜]
    {m_up : D → D → 𝕜} (hm_up : Matrix.PosSemidef m_up)
    {C : ℝ} {η : Subset d → ℝ} (hη : IsSummableWeight C η)
    (x y : maxDomain d (sumOp C η) m_up) :
    (Summable fun u : Subset d ↦
      η u * ‖∏ j ∈ u, ((C : 𝕜) ^ 2 * (1 + m_up (x.1 j) (y.1 j)))‖) ∧
      superposKernel d (sumOp C η) m_up x y =
        ∑' u : Subset d, (η u : 𝕜) * ∏ j ∈ u, ((C : 𝕜) ^ 2 * (1 + m_up (x.1 j) (y.1 j))) := by
  have hC_nn : ∀ k : ℕ, 0 ≤ C ^ (2 * k) := fun k ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg C) k
  let g : Subset d → Subset d → ℝ := fun v u ↦
    if v ⊆ u then C ^ (2 * u.card) * η u * ‖coordProdKernel m_up v x.1 y.1‖ else 0
  have hg_nonneg : ∀ p : Subset d × Subset d, 0 ≤ g p.1 p.2 := fun ⟨v, u⟩ ↦ by
    dsimp [g]; split_ifs
    · exact mul_nonneg (mul_nonneg (hC_nn _) (hη.nonneg u)) (norm_nonneg _)
    · exact le_rfl
  have hg_row : ∀ v : Subset d, Summable fun u : Subset d ↦ g v u := fun v ↦
    ((hη.summable_subset v).mul_right ‖coordProdKernel m_up v x.1 y.1‖).congr fun u ↦ by
      dsimp [g]; split_ifs <;> ring
  have hg_prod : Summable (Function.uncurry g) := by
    refine (summable_prod_of_nonneg hg_nonneg).mpr ⟨hg_row, ?_⟩
    simp_rw [show ∀ v : Subset d, (∑' u : Subset d, g v u) =
        sumOp C η v * ‖coordProdKernel m_up v x.1 y.1‖ from fun v ↦ by
      rw [show (fun u : Subset d ↦ g v u) = fun u : Subset d ↦
          (if v ⊆ u then C ^ (2 * u.card) * η u else 0) * ‖coordProdKernel m_up v x.1 y.1‖ from
        funext fun u ↦ by dsimp [g]; split_ifs <;> ring, tsum_mul_right, ← sumOp_apply]]
    exact (summable_superposKernel hm_up (sumOp_isWeight hη.isWeight) x y).2
  have hg_col_sum : Summable fun u : Subset d ↦ ∑' v : Subset d, g v u :=
    ((summable_prod_of_nonneg fun p : Subset d × Subset d ↦ hg_nonneg (p.2, p.1)).mp <|
      ((Equiv.prodComm (Subset d) (Subset d)).summable_iff.mpr hg_prod).congr fun ⟨_, _⟩ ↦ rfl).2
  have hnorm_sum : Summable fun u : Subset d ↦
      η u * ‖∏ j ∈ u, ((C : 𝕜) ^ 2 * (1 + m_up (x.1 j) (y.1 j)))‖ := by
    refine Summable.of_nonneg_of_le (fun u ↦ mul_nonneg (hη.nonneg u) (norm_nonneg _))
      (fun u ↦ ?_) hg_col_sum
    have hcol : (∑' v : Subset d, g v u) =
        C ^ (2 * u.card) * η u * ∑ v ∈ u.powerset, ‖coordProdKernel m_up v x.1 y.1‖ := by
      rw [tsum_eq_sum (s := u.powerset) fun v hv ↦ by rw [Finset.mem_powerset] at hv; simp [g, hv],
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun v hv ↦ by rw [Finset.mem_powerset] at hv; simp [g, hv]
    rw [hcol, shiftedProd_eq_sum_coordProdKernel, norm_mul, norm_pow, RCLike.norm_ofReal,
      show |C| ^ (2 * u.card) = C ^ (2 * u.card) by rw [pow_mul, pow_mul, sq_abs]]
    exact (by ring : η u * (C ^ (2 * u.card) * ‖∑ v ∈ u.powerset, coordProdKernel m_up v x.1 y.1‖) =
        C ^ (2 * u.card) * η u * ‖∑ v ∈ u.powerset, coordProdKernel m_up v x.1 y.1‖).trans_le <|
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (mul_nonneg (hC_nn _) (hη.nonneg u))
  refine ⟨hnorm_sum, ?_⟩
  let F : Subset d → Subset d → 𝕜 := fun v u ↦
    if v ⊆ u then ((C ^ (2 * u.card) * η u : ℝ) : 𝕜) * coordProdKernel m_up v x.1 y.1 else 0
  have hF_norm : ∀ p : Subset d × Subset d, ‖F p.1 p.2‖ ≤ g p.1 p.2 := fun ⟨v, u⟩ ↦ by
    dsimp [F, g]; split_ifs
    · rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (mul_nonneg (hC_nn _) (hη.nonneg u))]
    · simp
  have hcomm := (Summable.of_norm_bounded hg_prod hF_norm).tsum_comm'
    (fun v ↦ Summable.of_norm_bounded (hg_row v) fun u ↦ hF_norm (v, u))
    (fun u ↦ (hasSum_sum_of_ne_finset_zero (s := u.powerset) fun v hv ↦ by
      rw [Finset.mem_powerset] at hv; simp [F, hv]).summable)
  have hRHS : (∑' v : Subset d, ∑' u : Subset d, F v u) =
      superposKernel d (sumOp C η) m_up x y := by
    rw [superposKernel_apply]
    refine tsum_congr fun v ↦ ?_
    rw [show (fun u : Subset d ↦ F v u) = fun u : Subset d ↦
        (((if v ⊆ u then C ^ (2 * u.card) * η u else 0 : ℝ) : 𝕜) *
          coordProdKernel m_up v x.1 y.1) from funext fun u ↦ by dsimp [F]; split_ifs <;> simp,
      tsum_mul_right, show (∑' u : Subset d,
          ((if v ⊆ u then C ^ (2 * u.card) * η u else 0 : ℝ) : 𝕜)) = (sumOp C η v : 𝕜) by
        rw [sumOp_apply]
        simpa only [RCLike.ofRealCLM_apply] using
          ((RCLike.ofRealCLM (K := 𝕜)).map_tsum (hη.summable_subset v)).symm]
  have hLHS : (∑' u : Subset d, ∑' v : Subset d, F v u) =
      ∑' u : Subset d, (η u : 𝕜) * ∏ j ∈ u, ((C : 𝕜) ^ 2 * (1 + m_up (x.1 j) (y.1 j))) :=
    tsum_congr fun u ↦ by
      rw [tsum_eq_sum (s := u.powerset) fun v hv ↦ by rw [Finset.mem_powerset] at hv; simp [F, hv],
        show (∑ v ∈ u.powerset, F v u) = ((C ^ (2 * u.card) * η u : ℝ) : 𝕜) *
            ∑ v ∈ u.powerset, coordProdKernel m_up v x.1 y.1 by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v hv ↦ by rw [Finset.mem_powerset] at hv; simp [F, hv],
        shiftedProd_eq_sum_coordProdKernel, RCLike.ofReal_mul, RCLike.ofReal_pow]
      ring
  rw [← hRHS, ← hcomm, hLHS]

/-- Unified embedding / restriction theorem across all $d \in \mathbb{N}_+ \cup \{\infty\}$:
if $H(m) \subseteq H(1 + m^\uparrow)$ with unit-ball inclusion norm bounded by $C$ and
$\boldsymbol{\eta} \in \mathcal{S}_{d, C}$, then $\mathfrak{Z}^{T^\uparrow_{d, C}
\boldsymbol{\eta}, m^\uparrow} \subseteq \mathfrak{Z}^{\boldsymbol{\eta}, m}$,
$H(M^{\boldsymbol{\eta}, m}) \sqsubseteq H(M^{T^\uparrow_{d, C} \boldsymbol{\eta},
m^\uparrow})$, and there exists a continuous linear restriction map
$H(M^{\boldsymbol{\eta}, m}) \to H(M^{T^\uparrow_{d, C} \boldsymbol{\eta}, m^\uparrow})$ of
norm at most $1$. -/
theorem superpos_restrict_contractive {d : Dim} {D 𝕜 : Type*} [RCLike 𝕜]
    {m m_up : D → D → 𝕜} (hm : Matrix.PosSemidef m) (hm_up : Matrix.PosSemidef m_up) {C : ℝ}
    (hinc : ∀ f : KernelSpace m hm,
      ∃ g : KernelSpace (fun x y ↦ 1 + m_up x y) (RKHS.posSemidef_const_one_add hm_up), ⇑g = ⇑f)
    (hC_sup : sSup {r : ℝ | ∃ (f : KernelSpace m hm)
      (g : KernelSpace (fun x y ↦ 1 + m_up x y) (RKHS.posSemidef_const_one_add hm_up)),
      ‖f‖ ≤ 1 ∧ ⇑g = ⇑f ∧ r = ‖g‖} ≤ C)
    {η : Subset d → ℝ} (hη : IsSummableWeight C η) :
    ∃ hsub : maxDomain d (sumOp C η) m_up ⊆ maxDomain d η m,
      (∀ f : SuperposSpace d η m hm hη.isWeight,
        ∃ g : SuperposSpace d (sumOp C η) m_up hm_up (sumOp_isWeight hη.isWeight),
          ∀ x : maxDomain d (sumOp C η) m_up, g x = f ⟨x.1, hsub x.2⟩) ∧
      ∃ T : SuperposSpace d η m hm hη.isWeight →L[𝕜]
          SuperposSpace d (sumOp C η) m_up hm_up (sumOp_isWeight hη.isWeight),
        (∀ f (x : maxDomain d (sumOp C η) m_up), T f x = f ⟨x.1, hsub x.2⟩) ∧ ‖T‖ ≤ 1 := by
  have hpsd_univ := RKHS.posSemidef_smul_one_add_sub_of_subset (kernel_kernelSpace m hm)
    (kernel_kernelSpace (fun x y ↦ 1 + m_up x y) (RKHS.posSemidef_const_one_add hm_up))
    hinc hC_sup
  have hdiag_univ : ∀ x : D, RCLike.re (m x x) ≤ C ^ 2 * (1 + RCLike.re (m_up x x)) := fun x ↦ by
    have hdiag := (posSemidef_diag_eq_ofReal_re hpsd_univ x).2
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← RCLike.ofReal_pow, map_sub,
      RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero, map_add,
      RCLike.one_re] at hdiag
    linarith
  let m_hat : D → D → 𝕜 := (C : 𝕜) ^ 2 • fun x y ↦ 1 + m_up x y
  have hm_hat_psd : Matrix.PosSemidef m_hat := (RKHS.posSemidef_const_one_add hm_up).smul
    (by rw [← RCLike.ofReal_pow]; exact RCLike.ofReal_nonneg.mpr (sq_nonneg C))
  have hsub : maxDomain d (sumOp C η) m_up ⊆ maxDomain d η m := fun x hx ↦ by
    refine Summable.of_nonneg_of_le
      (fun u ↦ mul_nonneg (hη.nonneg u) (coordProdKernel_diag_eq_ofReal_prod_re hm u x).2.2)
      (fun u ↦ ?_) (superposKernel_sumOp_eq_tsum_shifted hm_up hη ⟨x, hx⟩ ⟨x, hx⟩).1
    rw [(coordProdKernel_diag_eq_ofReal_prod_re hm u x).2.1]
    refine mul_le_mul_of_nonneg_left ?_ (hη.nonneg u)
    rw [show (∏ j ∈ u, ((C : 𝕜) ^ 2 * (1 + m_up (x j) (x j)))) = coordProdKernel m_hat u x x from
        rfl,
      (coordProdKernel_diag_eq_ofReal_prod_re hm_hat_psd u x).1, RCLike.norm_ofReal,
      abs_of_nonneg
        (Finset.prod_nonneg fun j _ ↦ (posSemidef_diag_eq_ofReal_re hm_hat_psd (x j)).2)]
    refine Finset.prod_le_prod₀ (fun j _ ↦ (posSemidef_diag_eq_ofReal_re hm (x j)).2) fun j _ ↦ ?_
    rw [show RCLike.re (m_hat (x j) (x j)) = C ^ 2 * (1 + RCLike.re (m_up (x j) (x j))) by
      simp only [m_hat, Pi.smul_apply, smul_eq_mul, ← RCLike.ofReal_pow, RCLike.mul_re,
        RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero, map_add, RCLike.one_re]]
    exact hdiag_univ (x j)
  refine ⟨hsub, ?_⟩
  let φ : maxDomain d (sumOp C η) m_up → maxDomain d η m := fun x ↦ ⟨x.1, hsub x.2⟩
  let K₁ : Subset d → maxDomain d (sumOp C η) m_up → maxDomain d (sumOp C η) m_up → 𝕜 :=
    fun u a b ↦ coordProdKernel m u a.1 b.1
  let K₂ : Subset d → maxDomain d (sumOp C η) m_up → maxDomain d (sumOp C η) m_up → 𝕜 :=
    fun u a b ↦ coordProdKernel m_hat u a.1 b.1
  have hpsd_sum := RKHS.posSemidef_kernelSum_sub_kernelSum_of_summable_re_diag hη.nonneg (K₁ := K₁)
    (K₂ := K₂) (fun u ↦ (posSemidef_coordProdKernel hm u).submatrix Subtype.val)
    (fun u ↦ (RKHS.posSemidef_schur_finset_prod_sub_finset_prod u
      (A := fun j : Coord d ↦ fun x y : Coord d → D ↦ m (x j) (y j))
      (B := fun j : Coord d ↦ fun x y : Coord d → D ↦ m_hat (x j) (y j)) fun j _ ↦
        ⟨hm.submatrix fun x : Coord d → D ↦ x j,
          hpsd_univ.submatrix fun x : Coord d → D ↦ x j⟩).submatrix Subtype.val)
    fun z ↦ (superposKernel_sumOp_eq_tsum_shifted hm_up hη z z).1.congr fun u ↦ by
      change η u * ‖coordProdKernel m_hat u z.1 z.1‖ =
        η u * RCLike.re (coordProdKernel m_hat u z.1 z.1)
      obtain ⟨h1, h2, h3⟩ := coordProdKernel_diag_eq_ofReal_prod_re hm_hat_psd u z.1
      rw [h2, h1, RCLike.norm_ofReal, abs_of_nonneg (h2 ▸ h3)]
  rw [show RKHS.kernelSum η K₂ = superposKernel d (sumOp C η) m_up from
        funext fun x ↦ funext fun y ↦ by
          rw [RKHS.kernelSum_apply, (superposKernel_sumOp_eq_tsum_shifted hm_up hη x y).2]; rfl,
      show RKHS.kernelSum η K₁ = fun x y : maxDomain d (sumOp C η) m_up ↦
          superposKernel d η m (φ x) (φ y) from funext fun x ↦ funext fun y ↦ by
        rw [RKHS.kernelSum_apply, superposKernel_apply]] at hpsd_sum
  obtain ⟨T, hT_coe, hT_norm⟩ :=
    (RKHS.exists_clm_coe_eq_comp_and_norm_le_iff_posSemidef φ zero_le_one).mpr
      ((posSemidef_kernelSpace_submatrix_iff (posSemidef_superposKernel hm hη.isWeight)
        (posSemidef_superposKernel hm_up (sumOp_isWeight hη.isWeight)) φ).mpr hpsd_sum)
  exact ⟨fun f ↦ ⟨T f, hT_coe f⟩, ⟨T, hT_coe, hT_norm⟩⟩

/-- Finite-dimensional contractive containment (`Coord (.fin n) → D` form): for $d = n \in
\mathbb{N}_+$, if $H(m) \subseteq H(1 + m^\uparrow)$ with unit-ball inclusion norm bounded by
$C$ and $\boldsymbol{\eta} \in \mathcal{S}_{d, C}$, then $H(M^{\boldsymbol{\eta}, m})$ is
contractively contained in $H(M^{T^\uparrow_{d, C} \boldsymbol{\eta}, m^\uparrow})$ over
$D^{[d]}$. -/
theorem superpos_contractive_fin {n : ℕ+} {D 𝕜 : Type*} [RCLike 𝕜]
    {m m_up : D → D → 𝕜} (hm : Matrix.PosSemidef m) (hm_up : Matrix.PosSemidef m_up) {C : ℝ}
    (hinc : ∀ f : KernelSpace m hm,
      ∃ g : KernelSpace (fun x y ↦ 1 + m_up x y) (RKHS.posSemidef_const_one_add hm_up), ⇑g = ⇑f)
    (hC_sup : sSup {r : ℝ | ∃ (f : KernelSpace m hm)
      (g : KernelSpace (fun x y ↦ 1 + m_up x y) (RKHS.posSemidef_const_one_add hm_up)),
      ‖f‖ ≤ 1 ∧ ⇑g = ⇑f ∧ r = ‖g‖} ≤ C)
    {η : Subset (.fin n) → ℝ} (hη : IsSummableWeight C η) :
    IsContractivelyContained 𝕜 (SuperposSpaceFin n η m hm hη.isWeight)
      (SuperposSpaceFin n (sumOp C η) m_up hm_up (sumOp_isWeight hη.isWeight)) := by
  obtain ⟨hsub, _, T, hT_coe, hT_norm⟩ := superpos_restrict_contractive hm hm_up hinc hC_sup hη
  let φ : maxDomain (.fin n) (sumOp C η) m_up → maxDomain (.fin n) η m := fun x ↦ ⟨x.1, hsub x.2⟩
  have hpsd_sub := (posSemidef_kernelSpace_submatrix_iff (posSemidef_superposKernel hm hη.isWeight)
    (posSemidef_superposKernel hm_up (sumOp_isWeight hη.isWeight)) φ).mp <|
    (RKHS.exists_clm_coe_eq_comp_and_norm_le_iff_posSemidef φ zero_le_one).mp ⟨T, hT_coe, hT_norm⟩
  rw [isContractivelyContained_kernelSpace_iff]
  let ψ : (Coord (.fin n) → D) → maxDomain (.fin n) (sumOp C η) m_up := fun x ↦ ⟨x, by simp⟩
  exact (show Matrix.submatrix (Matrix.of (superposKernel (.fin n) (sumOp C η) m_up -
      fun x y : maxDomain (.fin n) (sumOp C η) m_up ↦ superposKernel (.fin n) η m (φ x) (φ y)))
      ψ ψ = superposKernelFin n (sumOp C η) m_up - superposKernelFin n η m from
    Matrix.ext fun x y ↦ by
      simp [ψ, φ, superposKernel_apply, superposKernelFin_apply, tsum_fintype]) ▸
    hpsd_sub.submatrix ψ

/-- Finite-dimensional contractive embedding (`maxDomain` form): for $d = n \in \mathbb{N}_+$,
if $H(m) \subseteq H(1 + m^\uparrow)$ with unit-ball inclusion norm bounded by $C$ and
$\boldsymbol{\eta} \in \mathcal{S}_{d, C}$, then the maximal domains satisfy
$\mathfrak{Z}^{\boldsymbol{\eta}, m} = \mathfrak{Z}^{T^\uparrow_{d, C} \boldsymbol{\eta},
m^\uparrow} = D^{[d]}$, and there is a contractive evaluation-preserving embedding between the
corresponding `SuperposSpace`s. -/
theorem superpos_contractive_fin_maxDomain {n : ℕ+} {D 𝕜 : Type*} [RCLike 𝕜]
    {m m_up : D → D → 𝕜} (hm : Matrix.PosSemidef m) (hm_up : Matrix.PosSemidef m_up) {C : ℝ}
    (hinc : ∀ f : KernelSpace m hm,
      ∃ g : KernelSpace (fun x y ↦ 1 + m_up x y) (RKHS.posSemidef_const_one_add hm_up), ⇑g = ⇑f)
    (hC_sup : sSup {r : ℝ | ∃ (f : KernelSpace m hm)
      (g : KernelSpace (fun x y ↦ 1 + m_up x y) (RKHS.posSemidef_const_one_add hm_up)),
      ‖f‖ ≤ 1 ∧ ⇑g = ⇑f ∧ r = ‖g‖} ≤ C)
    {η : Subset (.fin n) → ℝ} (hη : IsSummableWeight C η) :
    maxDomain (.fin n) (sumOp C η) m_up = maxDomain (.fin n) η m ∧
      ∃ T : SuperposSpace (.fin n) η m hm hη.isWeight →L[𝕜]
          SuperposSpace (.fin n) (sumOp C η) m_up hm_up (sumOp_isWeight hη.isWeight),
        (∀ f (x : maxDomain (.fin n) (sumOp C η) m_up), T f x = f ⟨x.1, by simp⟩) ∧ ‖T‖ ≤ 1 := by
  obtain ⟨_, _, T, hT_coe, hT_norm⟩ := superpos_restrict_contractive hm hm_up hinc hC_sup hη
  exact ⟨by simp, T, hT_coe, hT_norm⟩

/-- Infinite-dimensional contractive restriction embedding: for $d = \infty$, if
$H(m) \subseteq H(1 + m^\uparrow)$ with unit-ball inclusion norm bounded by $C$,
$\boldsymbol{\eta} \in \mathcal{S}_{\infty, C}$, and
$\mathfrak{Z}^{T^\uparrow_{\infty, C}\boldsymbol{\eta}, m^\uparrow} \neq \emptyset$, then
$\mathfrak{Z}^\uparrow \subseteq \mathfrak{Z}$, $H(M) \sqsubseteq H(M^\uparrow)$, and the
restriction mapping $H(M) \to H(M^\uparrow)$, $f \mapsto f|_{\mathfrak{Z}^\uparrow}$, has
operator norm at most $1$. -/
theorem superpos_restrict_contractive_inf {D 𝕜 : Type*} [RCLike 𝕜]
    {m m_up : D → D → 𝕜} (hm : Matrix.PosSemidef m) (hm_up : Matrix.PosSemidef m_up) {C : ℝ}
    (hinc : ∀ f : KernelSpace m hm,
      ∃ g : KernelSpace (fun x y ↦ 1 + m_up x y) (RKHS.posSemidef_const_one_add hm_up), ⇑g = ⇑f)
    (hC_sup : sSup {r : ℝ | ∃ (f : KernelSpace m hm)
      (g : KernelSpace (fun x y ↦ 1 + m_up x y) (RKHS.posSemidef_const_one_add hm_up)),
      ‖f‖ ≤ 1 ∧ ⇑g = ⇑f ∧ r = ‖g‖} ≤ C)
    {η : Subset .inf → ℝ} (hη : IsSummableWeight C η)
    (hZ_up : (maxDomain .inf (sumOp C η) m_up).Nonempty) :
    (maxDomain .inf η m).Nonempty ∧
      ∃ hsub : maxDomain .inf (sumOp C η) m_up ⊆ maxDomain .inf η m,
        (∀ f : SuperposSpace .inf η m hm hη.isWeight,
          ∃ g : SuperposSpace .inf (sumOp C η) m_up hm_up (sumOp_isWeight hη.isWeight),
            ∀ x : maxDomain .inf (sumOp C η) m_up, g x = f ⟨x.1, hsub x.2⟩) ∧
        ∃ T : SuperposSpace .inf η m hm hη.isWeight →L[𝕜]
            SuperposSpace .inf (sumOp C η) m_up hm_up (sumOp_isWeight hη.isWeight),
          (∀ f (x : maxDomain .inf (sumOp C η) m_up), T f x = f ⟨x.1, hsub x.2⟩) ∧ ‖T‖ ≤ 1 := by
  obtain ⟨hsub, hinc_res, hexT⟩ := superpos_restrict_contractive hm hm_up hinc hC_sup hη
  exact ⟨hZ_up.mono hsub, hsub, hinc_res, hexT⟩

/-! ### 4. Strict Domain-Inclusion Remark on `[0, 1]^ℕ+` (Section 4.3, Final Remark) -/

/-- Univariate indicator kernel $m \colon [0, 1] \times [0, 1] \to \mathbb{R}$ given by
$m(x, y) = 1$ if $x = y \in (0, 1]$ and $0$ otherwise. -/
def strictDomainUnivariateKernel (x y : unitInterval) : ℝ :=
  if x = y ∧ 0 < (x : ℝ) then 1 else 0

theorem strictDomainUnivariateKernel_def :
    strictDomainUnivariateKernel =
      fun x y : unitInterval ↦ if x = y ∧ 0 < (x : ℝ) then 1 else 0 := by rfl

@[simp, grind =]
theorem strictDomainUnivariateKernel_apply (x y : unitInterval) :
    strictDomainUnivariateKernel x y = if x = y ∧ 0 < (x : ℝ) then 1 else 0 := by rfl

/-- Dyadic prefix `[2^j] = {1, ..., 2^j}` as a finite subset of `Coord .inf`. -/
def dyadicPrefix (j : ℕ+) : Subset .inf :=
  prefixSet .inf (Coord.mkInf (2 ^ (j : ℕ)).toPNat')

theorem dyadicPrefix_def (j : ℕ+) :
    dyadicPrefix j = prefixSet .inf (Coord.mkInf (2 ^ (j : ℕ)).toPNat') := by rfl

@[simp, grind =]
theorem card_dyadicPrefix (j : ℕ+) : (dyadicPrefix j).card = 2 ^ (j : ℕ) := by
  rw [dyadicPrefix_def, card_prefixSet, Coord.val_mkInf, Nat.toPNat'_coe,
    ite_eq_left_iff.mpr fun h ↦ absurd (pow_pos zero_lt_two (j : ℕ)) h]

private lemma dyadicPrefix_injective : Function.Injective dyadicPrefix := fun _ _ heq ↦
  PNat.coe_injective <| Nat.pow_right_injective (by norm_num : 2 ≤ 2) <| by
    have hc := congrArg Finset.card heq; rwa [card_dyadicPrefix, card_dyadicPrefix] at hc

/-- Dyadic prefix weight $\boldsymbol{\eta} \in \mathcal{W}_\infty$ assigning $\eta_u = 2^{-j}$
when $u = \{1, \dots, 2^j\}$ for $j \in \mathbb{N}_+$ and $0$ otherwise. -/
def dyadicPrefixWeight (u : Subset .inf) : ℝ := by
  classical
  exact if h : ∃ j : ℕ+, u = dyadicPrefix j then (2⁻¹ : ℝ) ^ (h.choose : ℕ) else 0

@[simp]
theorem dyadicPrefixWeight_prefix (j : ℕ+) :
    dyadicPrefixWeight (dyadicPrefix j) = (2⁻¹ : ℝ) ^ (j : ℕ) := by
  classical
  unfold dyadicPrefixWeight
  split_ifs with h
  · rw [show h.choose = j from dyadicPrefix_injective h.choose_spec.symm]
  · exact absurd ⟨j, rfl⟩ h

/-- `dyadicPrefixWeight` vanishes outside the range of `dyadicPrefix`. -/
theorem dyadicPrefixWeight_eq_zero_of_not_range {u : Subset .inf}
    (hu : u ∉ Set.range dyadicPrefix) : dyadicPrefixWeight u = 0 := by
  classical
  unfold dyadicPrefixWeight
  exact dite_eq_right_iff.mpr fun ⟨j, hj⟩ ↦ absurd ⟨j, hj.symm⟩ hu

/-- Count $a_j(\mathbf{x}) = |\{\nu \in \{1, \dots, 2^j\} : x_\nu > 0\}|$ of positive coordinates
in the first $2^j$ entries of $\mathbf{x} \in [0, 1]^{\mathbb{N}_+}$. -/
def activeDyadicCount (x : Coord .inf → unitInterval) (j : ℕ+) : ℕ :=
  ((dyadicPrefix j).filter fun ν ↦ 0 < (x ν : ℝ)).card

theorem activeDyadicCount_def (x : Coord .inf → unitInterval) :
    activeDyadicCount x = fun j : ℕ+ ↦ ((dyadicPrefix j).filter fun ν ↦ 0 < (x ν : ℝ)).card := by
  rfl

@[simp, grind =]
theorem activeDyadicCount_apply (x : Coord .inf → unitInterval) (j : ℕ+) :
    activeDyadicCount x j = ((dyadicPrefix j).filter fun ν ↦ 0 < (x ν : ℝ)).card := by rfl

/-- Strict domain-inclusion witness on $d = \infty$ and $D = [0, 1]$ with $m = m^\uparrow$ given
by $m(x, y) = 1$ for $x = y \in (0, 1]$ and $0$ otherwise, $C = 1$, and dyadic prefix weights
$\boldsymbol{\eta}$:
1. $m$ is a nonzero reproducing kernel (`Matrix.PosSemidef m` and `m ≠ 0`), and
   $\boldsymbol{\eta} \in \mathcal{S}_{\infty, 1}$;
2. $\mathfrak{Z}^{\boldsymbol{\eta}, m} = [0, 1]^{\mathbb{N}_+}$ (`Set.univ`);
3. $\mathfrak{Z}^{T^\uparrow_{\infty, 1} \boldsymbol{\eta}, m} \subsetneq
   \{\mathbf{x} \in [0, 1]^{\mathbb{N}_+} : \exists j_0 \in \mathbb{N}_+,\ \forall j \ge j_0,\
   a_j(\mathbf{x}) \le j\} \subsetneq [0, 1]^{\mathbb{N}_+}$. -/
theorem strict_maxDomain_inclusion_remark :
    let m := strictDomainUnivariateKernel
    let η := dyadicPrefixWeight
    let A : Set (Coord .inf → unitInterval) :=
      {x | ∃ j₀ : ℕ+, ∀ j : ℕ+, j₀ ≤ j → activeDyadicCount x j ≤ (j : ℕ)}
    Matrix.PosSemidef m ∧ m ≠ 0 ∧ IsSummableWeight 1 η ∧ maxDomain .inf η m = Set.univ ∧
      maxDomain .inf (sumOp 1 η) m ⊂ A ∧ A ⊂ Set.univ := by
  classical
  intro m η A
  have hm_psd : Matrix.PosSemidef m := by
    refine ⟨Matrix.IsHermitian.ext fun x y ↦ ?_, fun f ↦ ?_⟩
    · dsimp [m, strictDomainUnivariateKernel]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy, Ne.symm hxy]
    · rw [show (f.sum fun a xa ↦ f.sum fun b xb ↦ star xa * m a b * xb) =
          ∑ a ∈ f.support, (if 0 < (a : ℝ) then f a ^ 2 else 0) by
        simp only [Finsupp.sum, star_trivial, m, strictDomainUnivariateKernel]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [hba.symm]) fun h ↦ absurd ha h]
        by_cases ha0 : 0 < (a : ℝ) <;> simp [ha0, sq]]
      exact Finset.sum_nonneg fun a _ ↦ by split_ifs <;> positivity
  have hm_ne : m ≠ 0 := fun h0 ↦ by have h1 := congrFun (congrFun h0 1) 1; simp [m] at h1
  have hη_weight : IsWeight η := isWeight_iff.mpr fun u ↦ by
    dsimp [η]; unfold dyadicPrefixWeight; split_ifs <;> positivity
  have hη_outside : ∀ u ∉ Set.range dyadicPrefix, η u = 0 :=
    fun _ ↦ dyadicPrefixWeight_eq_zero_of_not_range
  have hη_sum : Summable η := by
    rw [← dyadicPrefix_injective.summable_iff hη_outside]
    exact summable_half_pow_pnat.congr fun j ↦ (dyadicPrefixWeight_prefix j).symm
  have hS1 : IsSummableWeight 1 η := isSummableWeight_one_iff_summable.mpr ⟨hη_weight, hη_sum⟩
  have hZ_univ : maxDomain .inf η m = Set.univ := by
    ext x; simp only [mem_maxDomain_iff, Set.mem_univ, iff_true]
    refine Summable.of_nonneg_of_le
      (fun u ↦ mul_nonneg (hη_weight.nonneg u)
        (coordProdKernel_diag_eq_ofReal_prod_re hm_psd u x).2.2)
      (fun u ↦ (mul_le_mul_of_nonneg_left ?_ (hη_weight.nonneg u)).trans_eq (mul_one _)) hη_sum
    rw [(coordProdKernel_diag_eq_ofReal_prod_re hm_psd u x).2.1]
    exact Finset.prod_le_one₀ (fun j _ ↦ (posSemidef_diag_eq_ofReal_re hm_psd (x j)).2)
      fun j _ ↦ by dsimp [m, strictDomainUnivariateKernel]; split_ifs <;> norm_num
  have hmem_Z_up_iff : ∀ x : Coord .inf → unitInterval, x ∈ maxDomain .inf (sumOp 1 η) m ↔
      Summable fun j : ℕ+ ↦ (2⁻¹ : ℝ) ^ (j : ℕ) * (2 : ℝ) ^ (activeDyadicCount x j) := fun x ↦ by
    have hterm_pref : ∀ j : ℕ+, η (dyadicPrefix j) * ∏ ν ∈ dyadicPrefix j, (1 + m (x ν) (x ν)) =
        (2⁻¹ : ℝ) ^ (j : ℕ) * (2 : ℝ) ^ (activeDyadicCount x j) := fun j ↦ by
      rw [show η (dyadicPrefix j) = (2⁻¹ : ℝ) ^ (j : ℕ) from dyadicPrefixWeight_prefix j]
      congr 1
      have hfactor : ∀ ν ∈ dyadicPrefix j,
          (1 + m (x ν) (x ν)) = if 0 < (x ν : ℝ) then (2 : ℝ) else 1 := fun ν _ ↦ by
        dsimp [m, strictDomainUnivariateKernel]
        by_cases h0 : 0 < (x ν : ℝ)
        · simp [h0]; norm_num
        · simp [h0]
      rw [Finset.prod_congr rfl hfactor, Finset.prod_ite, Finset.prod_const_one, mul_one,
        Finset.prod_const]
      rfl
    constructor
    · intro hx
      refine ((superposKernel_sumOp_eq_tsum_shifted hm_psd hS1 ⟨x, hx⟩ ⟨x, hx⟩).1.comp_injective
        dyadicPrefix_injective).congr fun j ↦ ?_
      change η (dyadicPrefix j) * ‖∏ ν ∈ dyadicPrefix j, ((1 : ℝ) ^ 2 * (1 + m (x ν) (x ν)))‖ = _
      have hpos : 0 ≤ ∏ ν ∈ dyadicPrefix j, (1 + m (x ν) (x ν)) := Finset.prod_nonneg fun ν _ ↦ by
        dsimp [m, strictDomainUnivariateKernel]; split_ifs <;> positivity
      simp only [one_pow, one_mul, Real.norm_of_nonneg hpos]; exact hterm_pref j
    · intro hsum_dyad
      rw [mem_maxDomain_iff, ← tsum_ofReal_ne_top_iff_summable_of_nonneg fun v ↦
        mul_nonneg (sumOp_nonneg hη_weight v)
          (coordProdKernel_diag_eq_ofReal_prod_re hm_psd v x).2.2]
      have h1 : ∀ v : Subset .inf,
          ENNReal.ofReal (sumOp 1 η v * RCLike.re (coordProdKernel m v x x)) =
            ∑' u : Subset .inf, ENNReal.ofReal
              (if v ⊆ u then η u * RCLike.re (coordProdKernel m v x x) else 0) := fun v ↦ by
        rw [sumOp_apply, ← tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg
          (fun u ↦ mul_nonneg (by
            split_ifs
            · exact mul_nonneg (by positivity) (hη_weight.nonneg u)
            · exact le_rfl)
            (coordProdKernel_diag_eq_ofReal_prod_re hm_psd v x).2.2)
          ((hS1.summable_subset v).mul_right _)]
        exact tsum_congr fun u ↦ by split_ifs <;> simp
      simp_rw [h1]; rw [tsum_comm]
      have h2 : ∀ u : Subset .inf, (∑' v : Subset .inf, ENNReal.ofReal
          (if v ⊆ u then η u * RCLike.re (coordProdKernel m v x x) else 0)) =
            ENNReal.ofReal (η u * ∏ ν ∈ u, (1 + m (x ν) (x ν))) := fun u ↦ by
        rw [tsum_eq_sum (s := u.powerset) fun v hv ↦ by rw [Finset.mem_powerset] at hv; simp [hv],
          Finset.sum_congr rfl fun v hv ↦ show ENNReal.ofReal
              (if v ⊆ u then η u * RCLike.re (coordProdKernel m v x x) else 0) =
              ENNReal.ofReal (η u * RCLike.re (coordProdKernel m v x x)) by
            rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_powerset.mp hv) h],
          ← ENNReal.ofReal_sum_of_nonneg fun v _ ↦ mul_nonneg (hη_weight.nonneg u)
            (coordProdKernel_diag_eq_ofReal_prod_re hm_psd v x).2.2,
          ← Finset.mul_sum, Finset.prod_one_add,
          Finset.sum_congr rfl fun v _ ↦ (coordProdKernel_diag_eq_ofReal_prod_re hm_psd v x).2.1,
          show (∑ v ∈ u.powerset, ∏ j ∈ v, RCLike.re (m (x j) (x j))) =
            ∑ v ∈ u.powerset, ∏ j ∈ v, m (x j) (x j) from rfl]
      simp_rw [h2]
      exact (tsum_ofReal_ne_top_iff_summable_of_nonneg fun u ↦ mul_nonneg (hη_weight.nonneg u) <|
        Finset.prod_nonneg fun ν _ ↦ by
          dsimp [m, strictDomainUnivariateKernel]; split_ifs <;> positivity).mpr <|
        (dyadicPrefix_injective.summable_iff fun u hu ↦ by simp [hη_outside u hu]).mp <|
          hsum_dyad.congr fun j ↦ (hterm_pref j).symm
  have hZ_up_ssub_A : maxDomain .inf (sumOp 1 η) m ⊂ A := by
    refine ⟨fun x hx ↦ ?_, fun hA_sub ↦ ?_⟩
    · have hB_fin : {j : ℕ+ | ¬ (2⁻¹ : ℝ) ^ (j : ℕ) * (2 : ℝ) ^ activeDyadicCount x j < 1}.Finite :=
        Filter.eventually_cofinite.mp <|
          ((hmem_Z_up_iff x).mp hx).tendsto_cofinite_zero.eventually (gt_mem_nhds zero_lt_one)
      let N : ℕ := hB_fin.toFinset.sup fun k : ℕ+ ↦ (k : ℕ)
      refine ⟨⟨N + 1, Nat.succ_pos N⟩, fun j hj ↦ ?_⟩
      have hlt1 : (2⁻¹ : ℝ) ^ (j : ℕ) * (2 : ℝ) ^ activeDyadicCount x j < 1 := by
        by_contra hjB
        have hle : (j : ℕ) ≤ N :=
          Finset.le_sup (f := fun k : ℕ+ ↦ (k : ℕ)) (hB_fin.mem_toFinset.mpr hjB)
        have hge : N + 1 ≤ (j : ℕ) := hj; omega
      by_contra hgt; push Not at hgt
      have hprod_ge : (2 : ℝ) ≤ (2⁻¹ : ℝ) ^ (j : ℕ) * (2 : ℝ) ^ activeDyadicCount x j :=
        (by rw [pow_succ, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero),
            one_mul] : (2 : ℝ) = (2⁻¹ : ℝ) ^ (j : ℕ) * (2 : ℝ) ^ ((j : ℕ) + 1)).trans_le <|
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hgt) (by positivity)
      linarith
    · let isPow2Pos : Coord .inf → Prop := fun ν ↦ ∃ k : ℕ+, (ν.1 : ℕ) = 2 ^ (k : ℕ)
      let x_star : Coord .inf → unitInterval := fun ν ↦ if isPow2Pos ν then 1 else 0
      have hpos_iff : ∀ ν : Coord .inf, 0 < (x_star ν : ℝ) ↔ isPow2Pos ν := fun ν ↦ by
        dsimp [x_star]; split_ifs with h <;> simp [h]
      have hcount_eq : ∀ j : ℕ+, activeDyadicCount x_star j = (j : ℕ) := fun j ↦ by
        rw [activeDyadicCount_apply]
        have hbij : ((dyadicPrefix j).filter fun ν ↦ 0 < (x_star ν : ℝ)).card =
            (Finset.Icc (1 : ℕ+) j).card := by
          refine Finset.card_bij (fun ν hν ↦ ((hpos_iff ν).mp (Finset.mem_filter.mp hν).2).choose)
            (fun ν hν ↦ ?_) (fun ν₁ hν₁ ν₂ hν₂ heq ↦ ?_) (fun k hk ↦ ?_)
          · obtain ⟨hmem_p, hpos⟩ := Finset.mem_filter.mp hν
            rw [Finset.mem_Icc]; refine ⟨one_le, ?_⟩
            rw [dyadicPrefix_def, mem_prefixSet_iff] at hmem_p
            have hle_nat : (ν.1 : ℕ) ≤ ((2 ^ (j : ℕ)).toPNat' : ℕ) := hmem_p
            rw [Nat.toPNat'_coe,
              ite_eq_left_iff.mpr fun h ↦ absurd (pow_pos zero_lt_two (j : ℕ)) h,
              ((hpos_iff ν).mp hpos).choose_spec] at hle_nat
            exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hle_nat
          · exact Subtype.ext <| PNat.coe_injective <| by
              rw [((hpos_iff ν₁).mp (Finset.mem_filter.mp hν₁).2).choose_spec,
                ((hpos_iff ν₂).mp (Finset.mem_filter.mp hν₂).2).choose_spec, heq]
          · let ν : Coord .inf := Coord.mkInf (2 ^ (k : ℕ)).toPNat'
            have hν_val : (ν.1 : ℕ) = 2 ^ (k : ℕ) := by
              rw [Coord.val_mkInf, Nat.toPNat'_coe,
                ite_eq_left_iff.mpr fun h ↦ absurd (pow_pos zero_lt_two (k : ℕ)) h]
            have hν_mem : ν ∈ (dyadicPrefix j).filter fun ν ↦ 0 < (x_star ν : ℝ) := by
              rw [Finset.mem_filter, dyadicPrefix_def, mem_prefixSet_iff, hpos_iff]
              refine ⟨?_, ⟨k, hν_val⟩⟩
              change (ν.1 : ℕ) ≤ ((2 ^ (j : ℕ)).toPNat' : ℕ)
              rw [hν_val, Nat.toPNat'_coe,
                ite_eq_left_iff.mpr fun h ↦ absurd (pow_pos zero_lt_two (j : ℕ)) h]
              exact Nat.pow_le_pow_right zero_lt_two (Finset.mem_Icc.mp hk).2
            have hspec := ((hpos_iff ν).mp (Finset.mem_filter.mp hν_mem).2).choose_spec
            refine ⟨ν, hν_mem, PNat.coe_injective <| Nat.pow_right_injective (by norm_num : 2 ≤ 2)
              (hν_val.symm.trans hspec).symm⟩
        rw [hbij, PNat.card_Icc, PNat.one_coe]; have h1 : 1 ≤ (j : ℕ) := j.2; omega
      have hsum_one := (hmem_Z_up_iff x_star).mp (hA_sub ⟨1, fun j _ ↦ (hcount_eq j).le⟩)
      rw [show (fun j : ℕ+ ↦ (2⁻¹ : ℝ) ^ (j : ℕ) * (2 : ℝ) ^ activeDyadicCount x_star j) =
          fun _ : ℕ+ ↦ (1 : ℝ) from funext fun j ↦ by
        rw [hcount_eq j, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)]] at hsum_one
      exact (inferInstance : Infinite ℕ+).not_finite (Finite.of_summable_const zero_lt_one hsum_one)
  have hA_ssub_univ : A ⊂ Set.univ := ⟨Set.subset_univ A, fun huniv ↦ by
    obtain ⟨j₀, hj₀⟩ := huniv (Set.mem_univ fun _ : Coord .inf ↦ (1 : unitInterval))
    have hle := hj₀ j₀ le_rfl
    rw [activeDyadicCount_apply,
      Finset.filter_eq_self.mpr fun _ _ ↦ by norm_num, card_dyadicPrefix] at hle
    exact absurd hle (not_le.mpr Nat.lt_two_pow_self)⟩
  exact ⟨hm_psd, hm_ne, hS1, hZ_univ, hZ_up_ssub_A, hA_ssub_univ⟩

end Papers.arxiv_2604_27160
