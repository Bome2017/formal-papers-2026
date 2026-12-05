module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamara Bottazzi, Alejandro Varela, "Best
   approximants relative to a C$^*$-subalgebra, joint numerical range and subdifferentials",
   arXiv:2604.16041, https://arxiv.org/abs/2604.16041. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Papers.arxiv_2604_16041.Subdifferentials

import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.Algebra.Module.TopDualPairing
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Subdifferentials of the Spectral Norm and Minimum Eigenvalue

Subdifferential and superdifferential characterizations of $-\lambda_{\min}(A(x))$,
$\lambda_{\min}(A(x))$, and the spectral norm $\|A(x)\|$ for affine Hermitian matrix pencils.

## Main declarations

- **Extremal norm eigenspaces**: `normEigenspacePos`, `normEigenspaceNeg`,
  `normEigenspacePos_orthogonal_normEigenspaceNeg`, `exists_unit_mem_minEigenspace`.
- **Self-adjoint spectral-norm subdifferential**:
  `subdifferential_l2_opNorm_selfAdjoint_eq`, `subdifferential_l2_opNorm_selfAdjoint_of_ne_zero`,
  `subdifferential_l2_opNorm_selfAdjoint_zero`.
- **Affine pencil minimum-eigenvalue and spectral-norm subdifferentials**:
  `subdifferential_neg_minEigenvalue_affineMatrix_eq_neg_subspaceMoment`,
  `superdifferential_minEigenvalue_affineMatrix_eq_subspaceMoment`,
  `subdifferential_l2_opNorm_affineMatrix_of_neg_min_lt_max`,
  `subdifferential_l2_opNorm_affineMatrix_of_max_lt_neg_min`,
  `subdifferential_l2_opNorm_affineMatrix_of_max_eq_neg_min`,
  `subdifferential_l2_opNorm_affineMatrix_eq`,
  `subdifferential_l2_opNorm_affineMatrix_piecewise`,
  `subdifferential_l2_opNorm_affineMatrix_piecewise_subdiff`.

## Source correspondence

Corresponds to `JNR_general_10_unificado.tex`, Section 3,
Proposition 3 (`\label{eq subdif norma -eig matrix}`), items 1--3.

## Formalization notes

Statement clarifications for Proposition 3 (documented in `README.md#formalization-notes`):
- Item 1 (`\label{watsonhermit}`): includes both positive (`+‖A‖`) and negative (`-‖A‖`)
  eigenspaces and projects to parameter coordinates via `coordProjMap B`.
- Item 2 (`\label{subdiff min = momento}`): holds for `-λ_min` (with `-subspaceMoment`) and as a
  superdifferential (`superdifferential`) for concave `λ_min` (the convex subdifferential of
  `λ_min` is generally empty when the eigenspace moment is non-constant).
- Item 3: strict inequalities separate the positive- and negative-dominated regimes from the
  balanced regime `λ_max = -λ_min`.
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder InnerProductSpace Topology Pointwise

namespace Papers.arxiv_2604_16041

section NormAndMinEigenvalueSubdiff

open scoped Matrix.Norms.L2Operator

/-- The eigenspace of `A` corresponding to `+‖A‖` in the spectral (`L2Operator`) norm. -/
def normEigenspacePos {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    Submodule ℂ (EuclideanSpace ℂ ι) :=
  Module.End.eigenspace A.toEuclideanLin (‖A‖ : ℂ)

/-- Definitional unfolding of `normEigenspacePos`. -/
theorem normEigenspacePos_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    normEigenspacePos A = Module.End.eigenspace A.toEuclideanLin (‖A‖ : ℂ) := by rfl

@[simp, grind =]
theorem mem_normEigenspacePos_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    {v : EuclideanSpace ℂ ι} :
    v ∈ normEigenspacePos A ↔ A.toEuclideanLin v = (‖A‖ : ℂ) • v :=
  Module.End.mem_eigenspace_iff

/-- The eigenspace of `A` corresponding to `-‖A‖` in the spectral (`L2Operator`) norm. -/
def normEigenspaceNeg {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    Submodule ℂ (EuclideanSpace ℂ ι) :=
  Module.End.eigenspace A.toEuclideanLin (-(‖A‖ : ℂ))

/-- Definitional unfolding of `normEigenspaceNeg`. -/
theorem normEigenspaceNeg_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    normEigenspaceNeg A = Module.End.eigenspace A.toEuclideanLin (-(‖A‖ : ℂ)) := by rfl

@[simp, grind =]
theorem mem_normEigenspaceNeg_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    {v : EuclideanSpace ℂ ι} :
    v ∈ normEigenspaceNeg A ↔ A.toEuclideanLin v = (-(‖A‖ : ℂ)) • v :=
  Module.End.mem_eigenspace_iff

@[simp]
theorem normEigenspacePos_zero {ι : Type*} [Fintype ι] [DecidableEq ι] :
    normEigenspacePos (0 : Matrix ι ι ℂ) = ⊤ := by ext v; simp

@[simp]
theorem normEigenspaceNeg_zero {ι : Type*} [Fintype ι] [DecidableEq ι] :
    normEigenspaceNeg (0 : Matrix ι ι ℂ) = ⊤ := by ext v; simp

/-- For nonzero Hermitian `A`, `normEigenspacePos A` and `normEigenspaceNeg A` are orthogonal. -/
theorem normEigenspacePos_orthogonal_normEigenspaceNeg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hAne : A ≠ 0) :
    normEigenspacePos A ⟂ normEigenspaceNeg A := by
  have hnorm_pos : 0 < ‖A‖ := norm_pos_iff.mpr hAne
  have hne : (‖A‖ : ℂ) ≠ -(‖A‖ : ℂ) := fun h ↦ by
    rw [← Complex.ofReal_neg] at h; linarith [Complex.ofReal_injective h]
  intro u hu v hv
  exact (isSymmetric_toEuclideanLin_iff.mpr hA).orthogonalFamily_eigenspaces hne.symm
    ⟨v, hv⟩ ⟨u, hu⟩

private lemma normEigenspacePos_eq_maxEigenspace_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hle : -minEigenvalue A ≤ maxEigenvalue A) :
    normEigenspacePos A = maxEigenspace A := by
  rw [normEigenspacePos_def, maxEigenspace_def, l2_opNorm_eq_max_maxEigenvalue_neg_minEigenvalue hA,
    max_eq_left hle]

private lemma normEigenspaceNeg_eq_minEigenspace_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hle : maxEigenvalue A ≤ -minEigenvalue A) :
    normEigenspaceNeg A = minEigenspace A := by
  rw [normEigenspaceNeg_def, minEigenspace_def, l2_opNorm_eq_max_maxEigenvalue_neg_minEigenvalue hA,
    max_eq_right hle, Complex.ofReal_neg, neg_neg]

private lemma normEigenspaceNeg_eq_bot_of_lt {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hlt : -minEigenvalue A < maxEigenvalue A) :
    normEigenspaceNeg A = ⊥ := by
  rw [eq_bot_iff]; intro v hv; by_contra hv0
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let q : EuclideanSpace ℂ ι := (‖v‖ : ℂ)⁻¹ • v
  have hq1 : ‖q‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      inv_mul_cancel₀ hpos.ne']
  have hray : (⟪q, A.toEuclideanLin q⟫_ℂ).re = -‖A‖ := by
    rw [mem_normEigenspaceNeg_iff.mp (Submodule.smul_mem _ _ hv), inner_smul_right,
      inner_self_eq_norm_sq_to_K, hq1]; simp
  have hmin := minEigenvalue_le_of_norm_eq_one A hq1
  rw [hray, l2_opNorm_eq_max_maxEigenvalue_neg_minEigenvalue hA, max_eq_left hlt.le] at hmin
  linarith

private lemma normEigenspacePos_eq_bot_of_lt {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hlt : maxEigenvalue A < -minEigenvalue A) :
    normEigenspacePos A = ⊥ := by
  rw [eq_bot_iff]; intro v hv; by_contra hv0
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let q : EuclideanSpace ℂ ι := (‖v‖ : ℂ)⁻¹ • v
  have hq1 : ‖q‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      inv_mul_cancel₀ hpos.ne']
  have hray : (⟪q, A.toEuclideanLin q⟫_ℂ).re = ‖A‖ := by
    rw [mem_normEigenspacePos_iff.mp (Submodule.smul_mem _ _ hv), inner_smul_right,
      inner_self_eq_norm_sq_to_K, hq1]; simp
  have hmax := le_maxEigenvalue_of_norm_eq_one A hq1
  rw [hray, l2_opNorm_eq_max_maxEigenvalue_neg_minEigenvalue hA, max_eq_right hlt.le] at hmax
  linarith

private lemma continuous_minEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    Continuous (minEigenvalue : Matrix ι ι ℂ → ℝ) := by
  have heq : (minEigenvalue : Matrix ι ι ℂ → ℝ) = fun M ↦ -maxEigenvalue (-M) :=
    funext fun M ↦ minEigenvalue_eq_neg_maxEigenvalue_neg M
  rw [heq]; exact (continuous_maxEigenvalue.comp continuous_neg).neg

private lemma subdifferential_max_eq_left_of_lt {E F : Type*} [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] [ContinuousAdd E] [ContinuousSMul ℝ E] [AddCommMonoid F] [Module ℝ F]
    (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f₁ f₂ : E → ℝ} (hf₁_conv : ConvexOn ℝ Set.univ f₁)
    (hf₁_cont : Continuous f₁) (hf₂_cont : Continuous f₂) {x : E} (hlt : f₂ x < f₁ x) :
    TauCeti.subdifferential B (fun y ↦ ((max (f₁ y) (f₂ y) : ℝ) : EReal)) x =
      TauCeti.subdifferential B (fun y ↦ (f₁ y : EReal)) x := by
  ext v; rw [TauCeti.mem_subdifferential_coe_iff, TauCeti.mem_subdifferential_coe_iff]
  constructor
  · intro hv y
    have ht_cont : Continuous (fun t : ℝ ↦ x + t • (y - x)) := by fun_prop
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp <|
      (ht_cont.continuousAt (x := (0 : ℝ))).preimage_mem_nhds
        (by simpa using (isOpen_lt hf₂_cont hf₁_cont).mem_nhds hlt)
    let t : ℝ := min (1 / 2) (δ / 2)
    have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hδ_pos)
    have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hlt_t : f₂ (x + t • (y - x)) < f₁ (x + t • (y - x)) := hδ <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
    have hsub_t := hv (x + t • (y - x))
    rw [max_eq_left hlt.le, max_eq_left hlt_t.le, add_sub_cancel_left, map_smul,
      LinearMap.smul_apply, smul_eq_mul] at hsub_t
    have hconv_t : f₁ (x + t • (y - x)) ≤ (1 - t) * f₁ x + t * f₁ y := by
      have hline : x + t • (y - x) = (1 - t) • x + t • y := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [hline]
      exact hf₁_conv.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.mpr ht_le1) ht_pos.le
        (sub_add_cancel 1 t)
    have hdiv := le_of_mul_le_mul_left (show t * B (y - x) v ≤ t * (f₁ y - f₁ x) by linarith) ht_pos
    linarith
  · intro hv y; rw [max_eq_left hlt.le]; exact (hv y).trans (le_max_left _ _)

private lemma subdifferential_max_eq_right_of_lt {E F : Type*} [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] [ContinuousAdd E] [ContinuousSMul ℝ E] [AddCommMonoid F] [Module ℝ F]
    (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f₁ f₂ : E → ℝ} (hf₂_conv : ConvexOn ℝ Set.univ f₂)
    (hf₁_cont : Continuous f₁) (hf₂_cont : Continuous f₂) {x : E} (hlt : f₁ x < f₂ x) :
    TauCeti.subdifferential B (fun y ↦ ((max (f₁ y) (f₂ y) : ℝ) : EReal)) x =
      TauCeti.subdifferential B (fun y ↦ (f₂ y : EReal)) x := by
  have heq : (fun y ↦ ((max (f₁ y) (f₂ y) : ℝ) : EReal)) =
      fun y ↦ ((max (f₂ y) (f₁ y) : ℝ) : EReal) := by ext y; rw [max_comm]
  rw [heq]; exact subdifferential_max_eq_left_of_lt B hf₂_conv hf₂_cont hf₁_cont hlt

private lemma isCompact_convexHull_union_of_isCompact_convex {E : Type*} [TopologicalSpace E]
    [AddCommGroup E] [Module ℝ E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {K₁ K₂ : Set E} (hK₁_ne : K₁.Nonempty) (hK₁_comp : IsCompact K₁) (hK₁_conv : Convex ℝ K₁)
    (hK₂_ne : K₂.Nonempty) (hK₂_comp : IsCompact K₂) (hK₂_conv : Convex ℝ K₂) :
    IsCompact (convexHull ℝ (K₁ ∪ K₂)) := by
  rw [Convex.convexHull_union hK₁_conv hK₂_conv hK₁_ne hK₂_ne]
  have himg : convexJoin ℝ K₁ K₂ =
      (fun p : ℝ × E × E ↦ (1 - p.1) • p.2.1 + p.1 • p.2.2) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ K₁ ×ˢ K₂) := by
    ext z
    simp only [convexJoin, Set.mem_iUnion, segment, Set.mem_ofPred_eq, Set.mem_image,
      Set.mem_prod, Set.mem_Icc, Prod.exists]
    constructor
    · rintro ⟨x₁, hx₁, x₂, hx₂, a, b, ha, hb, hab, rfl⟩
      refine ⟨b, x₁, x₂, ⟨⟨hb, by linarith⟩, hx₁, hx₂⟩, ?_⟩
      rw [show 1 - b = a by linarith]
    · rintro ⟨t, x₁, x₂, ⟨⟨ht0, ht1⟩, hx₁, hx₂⟩, rfl⟩
      exact ⟨x₁, hx₁, x₂, hx₂, 1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, rfl⟩
  rw [himg]
  exact (isCompact_Icc.prod (hK₁_comp.prod hK₂_comp)).image (by fun_prop)

private lemma convexHull_union_convexHull {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (A B : Set E) :
    convexHull ℝ (convexHull ℝ A ∪ convexHull ℝ B) = convexHull ℝ (A ∪ B) :=
  le_antisymm
    (convexHull_min (Set.union_subset (convexHull_mono Set.subset_union_left)
      (convexHull_mono Set.subset_union_right)) (convex_convexHull ℝ _))
    (convexHull_mono (Set.union_subset_union (subset_convexHull ℝ A) (subset_convexHull ℝ B)))

private lemma convexHull_neg_image {E : Type*} [AddCommGroup E] [Module ℝ E] (A : Set E) :
    convexHull ℝ (Neg.neg '' A) = Neg.neg '' convexHull ℝ A :=
  (LinearMap.image_convexHull (-LinearMap.id : E →ₗ[ℝ] E) A).symm

private lemma maxEigenspace_neg_eq_minEigenspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : Matrix ι ι ℂ) :
    maxEigenspace (-A) = minEigenspace A := by
  ext v
  simp only [mem_maxEigenspace_iff, mem_minEigenspace_iff, maxEigenvalue_eq_neg_minEigenvalue_neg,
    neg_neg, map_neg, LinearMap.neg_apply, Complex.ofReal_neg, neg_smul, neg_inj]

private lemma subspaceMoment_neg_eq {ι : Type*} [Fintype ι] {t : ℕ}
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) (B : Fin t → Matrix ι ι ℂ) :
    subspaceMoment S (fun k ↦ -B k) = -subspaceMoment S B := by
  classical
  rw [subspaceMoment_eq_image_subspaceDensityMatrices,
    subspaceMoment_eq_image_subspaceDensityMatrices]
  ext w; simp only [Set.mem_neg, Set.mem_image]
  constructor
  · rintro ⟨ρ, hρ, h⟩
    refine ⟨ρ, hρ, ?_⟩
    rw [← h]
    ext k
    simp [coordProjMap_apply]
  · rintro ⟨ρ, hρ, hw⟩
    refine ⟨ρ, hρ, ?_⟩
    ext k
    have hk := congrFun hw k
    simp only [coordProjMap_apply, Pi.neg_apply, mul_neg, trace_neg, Complex.neg_re] at hk ⊢
    linarith

/-- Existence of a unit eigenvector in `minEigenspace A` for a Hermitian matrix `A` on a
nonempty index type. -/
theorem exists_unit_mem_minEigenspace {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ∃ q ∈ minEigenspace A, ‖q‖ = 1 := by
  obtain ⟨q, hqS, hq1⟩ := exists_unit_mem_maxEigenspace hA.neg
  exact ⟨q, maxEigenspace_neg_eq_minEigenspace A ▸ hqS, hq1⟩

private lemma subspaceDensityMatrices_bot {ι : Type*} [Fintype ι] [DecidableEq ι] :
    subspaceDensityMatrices (⊥ : Submodule ℂ (EuclideanSpace ℂ ι)) = ∅ := by
  ext ρ; simp only [mem_subspaceDensityMatrices_iff, mem_densityMatrices_iff,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro hρ hle
  have hmat0 : ρ = 0 := toEuclideanLin.injective <|
    LinearMap.ext fun x ↦ by simpa using (Submodule.mem_bot ℂ).mp (hle ⟨x, rfl⟩)
  rw [hmat0, trace_zero] at hρ; exact zero_ne_one hρ.2

private lemma subspaceMoment_bot {ι : Type*} [Fintype ι] {t : ℕ} (B : Fin t → Matrix ι ι ℂ) :
    subspaceMoment (⊥ : Submodule ℂ (EuclideanSpace ℂ ι)) B = ∅ := by
  classical
  rw [subspaceMoment_eq_image_subspaceDensityMatrices, subspaceDensityMatrices_bot, Set.image_empty]

private lemma tendsto_neg_minEigenvalue_add_smul_slope {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A H : Matrix ι ι ℂ} (hA : A.IsHermitian) (hH : H.IsHermitian) :
    Filter.Tendsto (fun s : ℝ ↦ (-minEigenvalue (A + s • H) - (-minEigenvalue A)) / s) (𝓝[>] 0)
      (𝓝 (sSup {r : ℝ | ∃ q ∈ minEigenspace A, ‖q‖ = 1 ∧
        r = (⟪q, (-H).toEuclideanLin q⟫_ℂ).re})) := by
  have ht := tendsto_maxEigenvalue_add_smul_slope hA.neg hH.neg
  rw [maxEigenspace_neg_eq_minEigenspace] at ht
  refine ht.congr fun s ↦ ?_
  have hneg : -A + s • (-H) = -(A + s • H) := by simp [smul_neg, add_comm]
  rw [hneg, minEigenvalue_eq_neg_maxEigenvalue_neg, minEigenvalue_eq_neg_maxEigenvalue_neg,
    neg_neg, neg_neg]

private lemma balanced_subdifferential_contradiction {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A H : Matrix ι ι ℂ} (hA : A.IsHermitian) (hH : H.IsHermitian)
    {u r₁ r₂ L : ℝ} (huL : u < L)
    (hray₁ : ∀ q ∈ maxEigenspace A, ‖q‖ = 1 → (⟪q, H.toEuclideanLin q⟫_ℂ).re ≤ r₁)
    (hray₂ : ∀ q ∈ minEigenspace A, ‖q‖ = 1 → (⟪q, (-H).toEuclideanLin q⟫_ℂ).re ≤ r₂)
    (hr₁ : r₁ < u) (hr₂ : r₂ < u) (heq : maxEigenvalue A = -minEigenvalue A)
    (hL : ∀ s : ℝ, 0 < s → maxEigenvalue A + s * L ≤
      max (maxEigenvalue (A + s • H)) (-minEigenvalue (A + s • H))) :
    False := by
  have hsup₁ : sSup {r : ℝ | ∃ q ∈ maxEigenspace A, ‖q‖ = 1 ∧
      r = (⟪q, H.toEuclideanLin q⟫_ℂ).re} ≤ r₁ := by
    obtain ⟨q₀, hq₀S, hq₀1⟩ := exists_unit_mem_maxEigenspace hA
    exact csSup_le ⟨_, q₀, hq₀S, hq₀1, rfl⟩ fun _ ⟨q, hqS, hq1, hq⟩ ↦ hq ▸ hray₁ q hqS hq1
  have hsup₂ : sSup {r : ℝ | ∃ q ∈ minEigenspace A, ‖q‖ = 1 ∧
      r = (⟪q, (-H).toEuclideanLin q⟫_ℂ).re} ≤ r₂ := by
    obtain ⟨q₀, hq₀S, hq₀1⟩ := exists_unit_mem_minEigenspace hA
    exact csSup_le ⟨_, q₀, hq₀S, hq₀1, rfl⟩ fun _ ⟨q, hqS, hq1, hq⟩ ↦ hq ▸ hray₂ q hqS hq1
  have hge : L ≤ max (sSup {r : ℝ | ∃ q ∈ maxEigenspace A, ‖q‖ = 1 ∧
        r = (⟪q, H.toEuclideanLin q⟫_ℂ).re})
      (sSup {r : ℝ | ∃ q ∈ minEigenspace A, ‖q‖ = 1 ∧
        r = (⟪q, (-H).toEuclideanLin q⟫_ℂ).re}) := by
    refine ge_of_tendsto ((tendsto_maxEigenvalue_add_smul_slope hA hH).max
      (tendsto_neg_minEigenvalue_add_smul_slope hA hH))
      (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ ?_)
    rw [max_div_div_right hs.le, heq, max_sub_sub_right, le_div_iff₀ hs]
    linarith [hL s hs]
  have hmax_lt := max_lt (hsup₁.trans_lt hr₁) (hsup₂.trans_lt hr₂)
  linarith

private lemma subdifferential_neg_minEigenvalue_selfAdjoint_eq {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (A : selfAdjoint (Matrix ι ι ℂ)) :
    Subtype.val '' TauCeti.subdifferential (hermitianTracePairing ι)
        (fun Y ↦ ((-minEigenvalue (Y : Matrix ι ι ℂ) : ℝ) : EReal)) A =
      Neg.neg '' subspaceDensityMatrices (minEigenspace (A : Matrix ι ι ℂ)) := by
  have hmax (Z : selfAdjoint (Matrix ι ι ℂ)) :
      maxEigenvalue ((-Z : selfAdjoint _) : Matrix ι ι ℂ) = -minEigenvalue (Z : Matrix ι ι ℂ) := by
    rw [NegMemClass.coe_neg, minEigenvalue_eq_neg_maxEigenvalue_neg, neg_neg]
  have heq : TauCeti.subdifferential (hermitianTracePairing ι)
      (fun Y ↦ ((-minEigenvalue (Y : Matrix ι ι ℂ) : ℝ) : EReal)) A =
      Neg.neg '' TauCeti.subdifferential (hermitianTracePairing ι)
        (fun Y ↦ (maxEigenvalue (Y : Matrix ι ι ℂ) : EReal)) (-A) := by
    ext V; simp only [Set.mem_image]; constructor
    · intro hV; refine ⟨-V, (TauCeti.mem_subdifferential_coe_iff _ _).mpr fun Z ↦ ?_, neg_neg V⟩
      have hZ := (TauCeti.mem_subdifferential_coe_iff _ _).mp hV (-Z)
      have hp : hermitianTracePairing ι (-Z - A) V = hermitianTracePairing ι (Z - -A) (-V) := by
        simp [sub_eq_add_neg, add_comm]
      have hZA : maxEigenvalue (Z : Matrix ι ι ℂ) =
          -minEigenvalue ((-Z : selfAdjoint _) : Matrix ι ι ℂ) := by simpa using hmax (-Z)
      rw [← hmax A, ← hZA, hp] at hZ; exact hZ
    · rintro ⟨W, hW, rfl⟩
      rw [TauCeti.mem_subdifferential_coe_iff]; intro Y
      have hY := (TauCeti.mem_subdifferential_coe_iff _ _).mp hW (-Y)
      have hp : hermitianTracePairing ι (-Y - -A) W = hermitianTracePairing ι (Y - A) (-W) := by
        simp [sub_eq_add_neg, add_comm]
      rw [hmax A, hmax Y, hp] at hY; exact hY
  rw [heq, Set.image_image]
  have hcomm : (fun x : selfAdjoint (Matrix ι ι ℂ) ↦ ((-x : selfAdjoint _) : Matrix ι ι ℂ)) =
      fun x : selfAdjoint (Matrix ι ι ℂ) ↦ -(x : Matrix ι ι ℂ) :=
    funext fun x ↦ NegMemClass.coe_neg x
  change (fun x : selfAdjoint (Matrix ι ι ℂ) ↦ ((-x : selfAdjoint _) : Matrix ι ι ℂ)) ''
      TauCeti.subdifferential (hermitianTracePairing ι)
        (fun Y ↦ (maxEigenvalue (Y : Matrix ι ι ℂ) : EReal)) (-A) = _
  rw [hcomm, ← Set.image_image Neg.neg Subtype.val,
    subdifferential_maxEigenvalue_selfAdjoint_eq (-A),
    NegMemClass.coe_neg, maxEigenspace_neg_eq_minEigenspace]

private lemma subdifferential_l2_opNorm_selfAdjoint_subspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : selfAdjoint (Matrix ι ι ℂ)) :
    Subtype.val '' TauCeti.subdifferential (hermitianTracePairing ι)
        (fun Y ↦ (‖(Y : Matrix ι ι ℂ)‖ : EReal)) A =
      convexHull ℝ (subspaceDensityMatrices (normEigenspacePos (A : Matrix ι ι ℂ)) ∪
        Neg.neg '' subspaceDensityMatrices (normEigenspaceNeg (A : Matrix ι ι ℂ))) := by
  have hA : (A : Matrix ι ι ℂ).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.2
  have hnorm_eq : (fun Y : selfAdjoint (Matrix ι ι ℂ) ↦ (‖(Y : Matrix ι ι ℂ)‖ : EReal)) =
      fun Y : selfAdjoint (Matrix ι ι ℂ) ↦ ((max (maxEigenvalue (Y : Matrix ι ι ℂ))
        (-minEigenvalue (Y : Matrix ι ι ℂ)) : ℝ) : EReal) := by
    ext Y
    rw [l2_opNorm_eq_max_maxEigenvalue_neg_minEigenvalue
      (isHermitian_iff_isSelfAdjoint.mpr Y.2)]
  have hconv_min : ConvexOn ℝ Set.univ
      (fun Y : selfAdjoint (Matrix ι ι ℂ) ↦ -minEigenvalue (Y : Matrix ι ι ℂ)) := by
    refine ⟨convex_univ, fun U _ V _ a b ha hb hab ↦ ?_⟩
    have hneg : -((a • U + b • V : selfAdjoint (Matrix ι ι ℂ)) : Matrix ι ι ℂ) =
        a • (-(U : Matrix ι ι ℂ)) + b • (-(V : Matrix ι ι ℂ)) := by
      rw [AddSubgroup.coe_add, selfAdjoint.val_smul, selfAdjoint.val_smul,
        ← IsScalarTower.algebraMap_smul ℂ a, ← IsScalarTower.algebraMap_smul ℂ b,
        smul_neg, smul_neg]; abel
    change -minEigenvalue ((a • U + b • V : selfAdjoint _) : Matrix ι ι ℂ) ≤
      a • (-minEigenvalue (U : Matrix ι ι ℂ)) + b • (-minEigenvalue (V : Matrix ι ι ℂ))
    rw [minEigenvalue_eq_neg_maxEigenvalue_neg, minEigenvalue_eq_neg_maxEigenvalue_neg,
      minEigenvalue_eq_neg_maxEigenvalue_neg, neg_neg, neg_neg, neg_neg, hneg]
    exact convexOn_maxEigenvalue.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  let : ContinuousSMul ℝ (selfAdjoint (Matrix ι ι ℂ)) :=
    ⟨continuous_induced_rng.mpr (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))⟩
  have hcont₁ :
      Continuous (fun Y : selfAdjoint (Matrix ι ι ℂ) ↦ maxEigenvalue (Y : Matrix ι ι ℂ)) :=
    continuous_maxEigenvalue.comp continuous_subtype_val
  have hcont₂ :
      Continuous (fun Y : selfAdjoint (Matrix ι ι ℂ) ↦ -minEigenvalue (Y : Matrix ι ι ℂ)) :=
    (continuous_minEigenvalue.comp continuous_subtype_val).neg
  rw [hnorm_eq]
  rcases lt_trichotomy (-minEigenvalue (A : Matrix ι ι ℂ)) (maxEigenvalue (A : Matrix ι ι ℂ))
      with hlt | heq | hgt
  · rw [subdifferential_max_eq_left_of_lt (hermitianTracePairing ι)
        convexOn_maxEigenvalue_selfAdjoint hcont₁ hcont₂ hlt,
      subdifferential_maxEigenvalue_selfAdjoint_eq A,
      normEigenspacePos_eq_maxEigenspace_of_le hA hlt.le,
      normEigenspaceNeg_eq_bot_of_lt hA hlt, subspaceDensityMatrices_bot, Set.image_empty,
      Set.union_empty, (convex_subspaceDensityMatrices _).convexHull_eq]
  · rw [normEigenspacePos_eq_maxEigenspace_of_le hA heq.le,
      normEigenspaceNeg_eq_minEigenspace_of_le hA heq.symm.le]
    let K₁ := subspaceDensityMatrices (maxEigenspace (A : Matrix ι ι ℂ))
    let K₂ := Neg.neg '' subspaceDensityMatrices (minEigenspace (A : Matrix ι ι ℂ))
    have hK₁_ne : K₁.Nonempty := by
      obtain ⟨q, hqS, hq1⟩ := exists_unit_mem_maxEigenspace hA
      exact ⟨rankOneDensity q, rankOneDensity_mem_subspaceDensityMatrices hqS hq1⟩
    have hK₂_ne : K₂.Nonempty := by
      obtain ⟨q, hqS, hq1⟩ := exists_unit_mem_minEigenspace hA
      exact ⟨-rankOneDensity q, rankOneDensity q,
        rankOneDensity_mem_subspaceDensityMatrices hqS hq1, rfl⟩
    have hK_comp := isCompact_convexHull_union_of_isCompact_convex
      hK₁_ne (isCompact_subspaceDensityMatrices _) (convex_subspaceDensityMatrices _)
      hK₂_ne ((isCompact_subspaceDensityMatrices _).image continuous_neg)
      ((convex_subspaceDensityMatrices _).linear_image (-LinearMap.id : _ →ₗ[ℝ] _))
    apply Set.Subset.antisymm
    · rintro V ⟨Vsa, hVmem, rfl⟩; by_contra hV_not
      obtain ⟨ℓ, u, hK_lt, hV_gt⟩ :=
        geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hK_comp.isClosed hV_not
      let valCLM : selfAdjoint (Matrix ι ι ℂ) →L[ℝ] Matrix ι ι ℂ :=
        { toFun := Subtype.val
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          cont := continuous_subtype_val }
      let ℓ_sa : StrongDual ℝ (selfAdjoint (Matrix ι ι ℂ)) := ℓ.comp valCLM
      let Hsa : selfAdjoint (Matrix ι ι ℂ) := hermitianTraceDualEquiv ι ℓ_sa
      let H : Matrix ι ι ℂ := Hsa
      have hH : H.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr Hsa.2
      have hℓ_eq : ∀ U : selfAdjoint (Matrix ι ι ℂ),
          hermitianTracePairing ι U Hsa = ℓ (U : Matrix ι ι ℂ) := fun U ↦ by
        rw [hermitianTracePairing_hermitianTraceDualEquiv]
        rfl
      obtain ⟨X₁, hX₁, hX₁_max⟩ :=
        (isCompact_subspaceDensityMatrices _).exists_isMaxOn hK₁_ne ℓ.continuous.continuousOn
      obtain ⟨X₂, hX₂, hX₂_max⟩ := ((isCompact_subspaceDensityMatrices _).image
        continuous_neg).exists_isMaxOn hK₂_ne ℓ.continuous.continuousOn
      refine balanced_subdifferential_contradiction hA hH
        (u := u) (r₁ := ℓ X₁) (r₂ := ℓ X₂) (L := ℓ (Vsa : Matrix ι ι ℂ)) hV_gt ?_ ?_
        (hK_lt X₁ (subset_convexHull ℝ _ (Or.inl hX₁)))
        (hK_lt X₂ (subset_convexHull ℝ _ (Or.inr hX₂))) heq.symm fun s hs ↦ ?_
      · intro q hqS hq1
        let Rsa : selfAdjoint (Matrix ι ι ℂ) :=
          ⟨rankOneDensity q, isHermitian_iff_isSelfAdjoint.mp (rankOneDensity_isHermitian q)⟩
        rw [← re_trace_rankOneDensity_mul, ← hermitianTracePairing_apply Rsa Hsa, hℓ_eq Rsa]
        exact hX₁_max (rankOneDensity_mem_subspaceDensityMatrices hqS hq1)
      · intro q hqS hq1
        let Rsa : selfAdjoint (Matrix ι ι ℂ) :=
          ⟨-rankOneDensity q, isHermitian_iff_isSelfAdjoint.mp (rankOneDensity_isHermitian q).neg⟩
        have h1 : (⟪q, (-H).toEuclideanLin q⟫_ℂ).re = ℓ (-rankOneDensity q) := by
          rw [map_neg, LinearMap.neg_apply, inner_neg_right, Complex.neg_re,
            ← re_trace_rankOneDensity_mul, ← Complex.neg_re, ← trace_neg, ← neg_mul,
            ← hermitianTracePairing_apply Rsa Hsa, hℓ_eq Rsa]
        rw [h1]
        exact hX₂_max ⟨rankOneDensity q, rankOneDensity_mem_subspaceDensityMatrices hqS hq1, rfl⟩
      · have h1 := (TauCeti.mem_subdifferential_coe_iff (hermitianTracePairing ι) _).mp
          hVmem (A + s • Hsa)
        have hpair : hermitianTracePairing ι ((A + s • Hsa) - A) Vsa =
            s * ℓ (Vsa : Matrix ι ι ℂ) := by
          rw [add_sub_cancel_left, map_smul, LinearMap.smul_apply, smul_eq_mul,
            hermitianTracePairing_comm, hℓ_eq Vsa]
        have hval_s : ((A + s • Hsa : selfAdjoint (Matrix ι ι ℂ)) : Matrix ι ι ℂ) =
            (A : Matrix ι ι ℂ) + s • H := by
          rw [AddSubgroup.coe_add, selfAdjoint.val_smul, ← IsScalarTower.algebraMap_smul ℂ s]
        rw [hpair, max_eq_left heq.le, hval_s] at h1; exact h1
    · have hconv_img : Convex ℝ (Subtype.val '' TauCeti.subdifferential (hermitianTracePairing ι)
          (fun Y : selfAdjoint (Matrix ι ι ℂ) ↦ ((max (maxEigenvalue (Y : Matrix ι ι ℂ))
            (-minEigenvalue (Y : Matrix ι ι ℂ)) : ℝ) : EReal)) A) :=
        (TauCeti.convex_subdifferential (hermitianTracePairing ι) _ A).linear_image
          ({ toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
            selfAdjoint (Matrix ι ι ℂ) →ₗ[ℝ] Matrix ι ι ℂ)
      refine convexHull_min (Set.union_subset ?_ ?_) hconv_img
      · rw [← subdifferential_maxEigenvalue_selfAdjoint_eq A]
        rintro _ ⟨Vsa, hVsa, rfl⟩
        refine ⟨Vsa, (TauCeti.mem_subdifferential_coe_iff _ _).mpr fun Y ↦ ?_, rfl⟩
        rw [max_eq_left heq.le]
        exact ((TauCeti.mem_subdifferential_coe_iff _ _).mp hVsa Y).trans (le_max_left _ _)
      · rw [← subdifferential_neg_minEigenvalue_selfAdjoint_eq A]
        rintro _ ⟨Vsa, hVsa, rfl⟩
        refine ⟨Vsa, (TauCeti.mem_subdifferential_coe_iff _ _).mpr fun Y ↦ ?_, rfl⟩
        rw [max_eq_right heq.symm.le]
        exact ((TauCeti.mem_subdifferential_coe_iff _ _).mp hVsa Y).trans (le_max_right _ _)
  · rw [subdifferential_max_eq_right_of_lt (hermitianTracePairing ι) hconv_min hcont₁ hcont₂ hgt,
      subdifferential_neg_minEigenvalue_selfAdjoint_eq A,
      normEigenspaceNeg_eq_minEigenspace_of_le hA hgt.le,
      normEigenspacePos_eq_bot_of_lt hA hgt, subspaceDensityMatrices_bot, Set.empty_union]
    exact ((convex_subspaceDensityMatrices _).linear_image
      (-LinearMap.id : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ)).convexHull_eq.symm

/-- Subdifferential of the spectral (`L2Operator`) norm on `selfAdjoint (Matrix ι ι ℂ)` for
every self-adjoint matrix `A`. -/
theorem subdifferential_l2_opNorm_selfAdjoint_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : selfAdjoint (Matrix ι ι ℂ)) :
    Subtype.val '' TauCeti.subdifferential (hermitianTracePairing ι)
        (fun Y ↦ (‖(Y : Matrix ι ι ℂ)‖ : EReal)) A =
      convexHull ℝ ((rankOneDensity ''
          {u : EuclideanSpace ℂ ι | u ∈ normEigenspacePos (A : Matrix ι ι ℂ) ∧ ‖u‖ = 1}) ∪
        ((fun v ↦ -rankOneDensity v) ''
          {v : EuclideanSpace ℂ ι | v ∈ normEigenspaceNeg (A : Matrix ι ι ℂ) ∧ ‖v‖ = 1})) := by
  rw [subdifferential_l2_opNorm_selfAdjoint_subspace A,
    subspaceDensityMatrices_eq_convexHull_rankOneDensity,
    subspaceDensityMatrices_eq_convexHull_rankOneDensity,
    ← convexHull_neg_image, convexHull_union_convexHull, Set.image_image]

/-- Subdifferential of the spectral (`L2Operator`) norm on `selfAdjoint (Matrix ι ι ℂ)` at a
nonzero Hermitian matrix `A`. -/
theorem subdifferential_l2_opNorm_selfAdjoint_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : selfAdjoint (Matrix ι ι ℂ)} (_hA : A ≠ 0) :
    Subtype.val '' TauCeti.subdifferential (hermitianTracePairing ι)
        (fun Y ↦ (‖(Y : Matrix ι ι ℂ)‖ : EReal)) A =
      convexHull ℝ ((rankOneDensity ''
          {u : EuclideanSpace ℂ ι | u ∈ normEigenspacePos (A : Matrix ι ι ℂ) ∧ ‖u‖ = 1}) ∪
        ((fun v ↦ -rankOneDensity v) ''
          {v : EuclideanSpace ℂ ι | v ∈ normEigenspaceNeg (A : Matrix ι ι ℂ) ∧ ‖v‖ = 1})) :=
  subdifferential_l2_opNorm_selfAdjoint_eq A

/-- Subdifferential of the spectral (`L2Operator`) norm on `selfAdjoint (Matrix ι ι ℂ)` at `0`:
the trace-norm unit ball `convexHull ℝ (densityMatrices ι ∪ -densityMatrices ι)`. -/
theorem subdifferential_l2_opNorm_selfAdjoint_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] :
    Subtype.val '' TauCeti.subdifferential (hermitianTracePairing ι)
        (fun Y ↦ (‖(Y : Matrix ι ι ℂ)‖ : EReal)) (0 : selfAdjoint (Matrix ι ι ℂ)) =
      convexHull ℝ (densityMatrices ι ∪ Neg.neg '' densityMatrices ι) := by
  rw [subdifferential_l2_opNorm_selfAdjoint_subspace 0]
  have htop : subspaceDensityMatrices (⊤ : Submodule ℂ (EuclideanSpace ℂ ι)) =
      densityMatrices ι := by ext ρ; simp
  simp [htop]

/-- Subdifferential of `x ↦ -minEigenvalue (affineMatrix A₀ B x)` equals
`-subspaceMoment (minEigenspace (affineMatrix A₀ B x)) B`. -/
theorem subdifferential_neg_minEigenvalue_affineMatrix_eq_neg_subspaceMoment {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {t : ℕ} {A₀ : Matrix ι ι ℂ} (hA₀ : A₀.IsHermitian)
    {B : Fin t → Matrix ι ι ℂ} (hB : ∀ k, (B k).IsHermitian) (x : Fin t → ℝ) :
    TauCeti.subdifferential (realDotPairing t)
        (fun y ↦ ((-minEigenvalue (affineMatrix A₀ B y) : ℝ) : EReal)) x =
      -subspaceMoment (minEigenspace (affineMatrix A₀ B x)) B := by
  have heq : (fun y ↦ ((-minEigenvalue (affineMatrix A₀ B y) : ℝ) : EReal)) =
      fun y ↦ (maxEigenvalue (affineMatrix (-A₀) (fun k ↦ -B k) y) : EReal) := by
    ext y
    have haff : affineMatrix (-A₀) (fun k ↦ -B k) y = -affineMatrix A₀ B y := by
      simp [affineMatrix_def, Finset.sum_neg_distrib, add_comm]
    rw [haff, minEigenvalue_eq_neg_maxEigenvalue_neg, neg_neg]
  rw [heq]
  have hsub := subdifferential_maxEigenvalue_affineMatrix_eq_subspaceMoment hA₀.neg
    (fun k ↦ (hB k).neg) x
  have haffx : affineMatrix (-A₀) (fun k ↦ -B k) x = -affineMatrix A₀ B x := by
    simp [affineMatrix_def, Finset.sum_neg_distrib, add_comm]
  rw [haffx, maxEigenspace_neg_eq_minEigenspace, subspaceMoment_neg_eq] at hsub
  exact hsub

/-- Superdifferential of `x ↦ minEigenvalue (affineMatrix A₀ B x)` equals
`subspaceMoment (minEigenspace (affineMatrix A₀ B x)) B`. -/
theorem superdifferential_minEigenvalue_affineMatrix_eq_subspaceMoment {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {t : ℕ} {A₀ : Matrix ι ι ℂ} (hA₀ : A₀.IsHermitian)
    {B : Fin t → Matrix ι ι ℂ} (hB : ∀ k, (B k).IsHermitian) (x : Fin t → ℝ) :
    superdifferential (realDotPairing t) (fun y ↦ minEigenvalue (affineMatrix A₀ B y)) x =
      subspaceMoment (minEigenspace (affineMatrix A₀ B x)) B := by
  rw [superdifferential_eq_neg_subdifferential_neg]
  simp only [← EReal.coe_neg]
  rw [subdifferential_neg_minEigenvalue_affineMatrix_eq_neg_subspaceMoment hA₀ hB x, neg_neg]

private lemma continuous_affineMatrix {ι : Type*} {t : ℕ}
    (A₀ : Matrix ι ι ℂ) (B : Fin t → Matrix ι ι ℂ) : Continuous (affineMatrix A₀ B) := by
  have hfun : affineMatrix A₀ B = fun y ↦ A₀ + ∑ k, (y k : ℂ) • B k := by
    ext y i j; simp [affineMatrix_def]
  rw [hfun]; fun_prop

/-- Strict positive-dominance case of the affine spectral norm subdifferential:
when `-minEigenvalue (A x) < maxEigenvalue (A x)`, `∂‖A(·)‖(x) = m_{S_max}`. -/
theorem subdifferential_l2_opNorm_affineMatrix_of_neg_min_lt_max {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {t : ℕ} {A₀ : Matrix ι ι ℂ} (hA₀ : A₀.IsHermitian)
    {B : Fin t → Matrix ι ι ℂ} (hB : ∀ k, (B k).IsHermitian) {x : Fin t → ℝ}
    (hlt : -minEigenvalue (affineMatrix A₀ B x) < maxEigenvalue (affineMatrix A₀ B x)) :
    TauCeti.subdifferential (realDotPairing t) (fun y ↦ (‖affineMatrix A₀ B y‖ : EReal)) x =
      subspaceMoment (maxEigenspace (affineMatrix A₀ B x)) B := by
  have heq : (fun y ↦ (‖affineMatrix A₀ B y‖ : EReal)) =
      fun y ↦ ((max (maxEigenvalue (affineMatrix A₀ B y))
        (-minEigenvalue (affineMatrix A₀ B y)) : ℝ) : EReal) := by
    ext y; rw [l2_opNorm_eq_max_maxEigenvalue_neg_minEigenvalue (isHermitian_affineMatrix hA₀ hB y)]
  have hc₁ : Continuous (fun y ↦ maxEigenvalue (affineMatrix A₀ B y)) :=
    continuous_maxEigenvalue.comp (continuous_affineMatrix A₀ B)
  have hc₂ : Continuous (fun y ↦ -minEigenvalue (affineMatrix A₀ B y)) :=
    (continuous_minEigenvalue.comp (continuous_affineMatrix A₀ B)).neg
  rw [heq, subdifferential_max_eq_left_of_lt (realDotPairing t)
    (convexOn_maxEigenvalue_affineMatrix A₀ B) hc₁ hc₂ hlt,
    subdifferential_maxEigenvalue_affineMatrix_eq_subspaceMoment hA₀ hB x]

/-- Strict negative-dominance case of the affine spectral norm subdifferential:
when `maxEigenvalue (A x) < -minEigenvalue (A x)`, `∂‖A(·)‖(x) = -m_{S_min}`. -/
theorem subdifferential_l2_opNorm_affineMatrix_of_max_lt_neg_min {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {t : ℕ} {A₀ : Matrix ι ι ℂ} (hA₀ : A₀.IsHermitian)
    {B : Fin t → Matrix ι ι ℂ} (hB : ∀ k, (B k).IsHermitian) {x : Fin t → ℝ}
    (hlt : maxEigenvalue (affineMatrix A₀ B x) < -minEigenvalue (affineMatrix A₀ B x)) :
    TauCeti.subdifferential (realDotPairing t) (fun y ↦ (‖affineMatrix A₀ B y‖ : EReal)) x =
      -subspaceMoment (minEigenspace (affineMatrix A₀ B x)) B := by
  have heq : (fun y ↦ (‖affineMatrix A₀ B y‖ : EReal)) =
      fun y ↦ ((max (maxEigenvalue (affineMatrix A₀ B y))
        (-minEigenvalue (affineMatrix A₀ B y)) : ℝ) : EReal) := by
    ext y; rw [l2_opNorm_eq_max_maxEigenvalue_neg_minEigenvalue (isHermitian_affineMatrix hA₀ hB y)]
  have hconv₂ : ConvexOn ℝ Set.univ (fun y ↦ -minEigenvalue (affineMatrix A₀ B y)) := by
    have heq2 : (fun y ↦ -minEigenvalue (affineMatrix A₀ B y)) =
        fun y ↦ maxEigenvalue (affineMatrix (-A₀) (fun k ↦ -B k) y) := by
      ext y
      have haff : affineMatrix (-A₀) (fun k ↦ -B k) y = -affineMatrix A₀ B y := by
        simp [affineMatrix_def, Finset.sum_neg_distrib, add_comm]
      rw [haff, minEigenvalue_eq_neg_maxEigenvalue_neg, neg_neg]
    rw [heq2]; exact convexOn_maxEigenvalue_affineMatrix (-A₀) (fun k ↦ -B k)
  have hc₁ : Continuous (fun y ↦ maxEigenvalue (affineMatrix A₀ B y)) :=
    continuous_maxEigenvalue.comp (continuous_affineMatrix A₀ B)
  have hc₂ : Continuous (fun y ↦ -minEigenvalue (affineMatrix A₀ B y)) :=
    (continuous_minEigenvalue.comp (continuous_affineMatrix A₀ B)).neg
  rw [heq, subdifferential_max_eq_right_of_lt (realDotPairing t) hconv₂ hc₁ hc₂ hlt,
    subdifferential_neg_minEigenvalue_affineMatrix_eq_neg_subspaceMoment hA₀ hB x]

/-- Balanced case of the affine spectral norm subdifferential: when
`maxEigenvalue (A x) = -minEigenvalue (A x)`,
`∂‖A(·)‖(x) = convexHull ℝ (m_{S_max} ∪ -m_{S_min})`. -/
theorem subdifferential_l2_opNorm_affineMatrix_of_max_eq_neg_min {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {t : ℕ} {A₀ : Matrix ι ι ℂ} (hA₀ : A₀.IsHermitian)
    {B : Fin t → Matrix ι ι ℂ} (hB : ∀ k, (B k).IsHermitian) {x : Fin t → ℝ}
    (heq_eig : maxEigenvalue (affineMatrix A₀ B x) = -minEigenvalue (affineMatrix A₀ B x)) :
    TauCeti.subdifferential (realDotPairing t) (fun y ↦ (‖affineMatrix A₀ B y‖ : EReal)) x =
      convexHull ℝ (subspaceMoment (maxEigenspace (affineMatrix A₀ B x)) B ∪
        -subspaceMoment (minEigenspace (affineMatrix A₀ B x)) B) := by
  have hAx := isHermitian_affineMatrix hA₀ hB x
  let K₁ := subspaceMoment (maxEigenspace (affineMatrix A₀ B x)) B
  let K₂ := -subspaceMoment (minEigenspace (affineMatrix A₀ B x)) B
  have hK₁_ne : K₁.Nonempty := by
    obtain ⟨q, hqS, hq1⟩ := exists_unit_mem_maxEigenspace hAx
    refine ⟨coordProjMap B (rankOneDensity q), ?_⟩
    change coordProjMap B (rankOneDensity q) ∈
      subspaceMoment (maxEigenspace (affineMatrix A₀ B x)) B
    rw [subspaceMoment_eq_image_subspaceDensityMatrices]
    exact ⟨rankOneDensity q, rankOneDensity_mem_subspaceDensityMatrices hqS hq1, rfl⟩
  have hK₂_ne : K₂.Nonempty := by
    obtain ⟨q, hqS, hq1⟩ := exists_unit_mem_minEigenspace hAx
    have hm : coordProjMap B (rankOneDensity q) ∈
        subspaceMoment (minEigenspace (affineMatrix A₀ B x)) B := by
      rw [subspaceMoment_eq_image_subspaceDensityMatrices]
      exact ⟨rankOneDensity q, rankOneDensity_mem_subspaceDensityMatrices hqS hq1, rfl⟩
    exact ⟨-coordProjMap B (rankOneDensity q), by simpa [K₂] using hm⟩
  have hK₂_comp : IsCompact K₂ := by
    simpa [K₂, Set.image_neg_eq_neg] using (isCompact_subspaceMoment _ B).image continuous_neg
  have hK₂_conv : Convex ℝ K₂ := by
    simpa [K₂, ← Set.image_neg_eq_neg] using (convex_subspaceMoment _ B).linear_image
      (-LinearMap.id : (Fin t → ℝ) →ₗ[ℝ] (Fin t → ℝ))
  have hK_comp := isCompact_convexHull_union_of_isCompact_convex
    hK₁_ne (isCompact_subspaceMoment _ B) (convex_subspaceMoment _ B) hK₂_ne hK₂_comp hK₂_conv
  apply Set.Subset.antisymm
  · intro v hv; by_contra hv_not
    obtain ⟨ℓ, u, hK_lt, hv_gt⟩ :=
      geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hK_comp.isClosed hv_not
    let w := realDotDualEquiv t ℓ
    have hℓ_eq : ∀ z, ℓ z = realDotPairing t z w :=
      fun z ↦ (realDotPairing_realDotDualEquiv t ℓ z).symm
    let H : Matrix ι ι ℂ := ∑ k, (w k : ℂ) • B k
    obtain ⟨a₁, ha₁, ha₁_max⟩ :=
      (isCompact_subspaceMoment _ B).exists_isMaxOn hK₁_ne ℓ.continuous.continuousOn
    obtain ⟨a₂, ha₂, ha₂_max⟩ := hK₂_comp.exists_isMaxOn hK₂_ne ℓ.continuous.continuousOn
    refine balanced_subdifferential_contradiction hAx (isHermitian_sum_ofReal_smul w hB)
      (u := u) (r₁ := ℓ a₁) (r₂ := ℓ a₂) (L := ℓ v) hv_gt ?_ ?_
      (hK_lt a₁ (subset_convexHull ℝ _ (Or.inl ha₁)))
      (hK_lt a₂ (subset_convexHull ℝ _ (Or.inr ha₂))) heq_eig fun r hr ↦ ?_
    · intro q hqS hq1
      let a : Fin t → ℝ := fun k ↦ (⟪q, (B k).toEuclideanLin q⟫_ℂ).re
      have ha_mem : a ∈ K₁ := by
        change a ∈ subspaceMoment (maxEigenspace (affineMatrix A₀ B x)) B
        rw [subspaceMoment_eq_convexHull_inner]
        exact subset_convexHull ℝ _ ⟨q, hqS, hq1, fun _ ↦ rfl⟩
      have ha_val : (⟪q, H.toEuclideanLin q⟫_ℂ).re = ℓ a := by
        rw [hℓ_eq a]
        simp only [H, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum,
          inner_smul_right, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, realDotPairing_apply, a]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [ha_val]; exact ha₁_max ha_mem
    · intro q hqS hq1
      let a : Fin t → ℝ := fun k ↦ -(⟪q, (B k).toEuclideanLin q⟫_ℂ).re
      have ha_mem : a ∈ K₂ := by
        have hm : (-a) ∈ subspaceMoment (minEigenspace (affineMatrix A₀ B x)) B := by
          rw [subspaceMoment_eq_convexHull_inner]
          exact subset_convexHull ℝ _ ⟨q, hqS, hq1, fun k ↦ by simp [a]⟩
        simpa [K₂] using hm
      have ha_val : (⟪q, (-H).toEuclideanLin q⟫_ℂ).re = ℓ a := by
        rw [hℓ_eq a]
        simp only [H, map_neg, LinearMap.neg_apply, map_sum, map_smul, LinearMap.sum_apply,
          LinearMap.smul_apply, inner_neg_right, Complex.neg_re, inner_sum, inner_smul_right,
          Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          realDotPairing_apply, a]
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [ha_val]; exact ha₂_max ha_mem
    · have h1 := (TauCeti.mem_subdifferential_coe_iff (realDotPairing t) _).mp hv (x + r • w)
      have hpair : realDotPairing t ((x + r • w) - x) v = r * ℓ v := by
        rw [add_sub_cancel_left, map_smul, LinearMap.smul_apply, smul_eq_mul,
          realDotPairing_comm, ← hℓ_eq v]
      rw [hpair, l2_opNorm_eq_max_maxEigenvalue_neg_minEigenvalue hAx, max_eq_left heq_eig.symm.le,
        l2_opNorm_eq_max_maxEigenvalue_neg_minEigenvalue (isHermitian_affineMatrix hA₀ hB _),
        affineMatrix_add_smul] at h1
      exact h1
  · refine convexHull_min (Set.union_subset ?_ ?_) (TauCeti.convex_subdifferential _ _ _)
    · rw [← subdifferential_maxEigenvalue_affineMatrix_eq_subspaceMoment hA₀ hB x]
      intro v hv; rw [TauCeti.mem_subdifferential_coe_iff] at hv ⊢; intro y
      rw [l2_opNorm_eq_max_maxEigenvalue_neg_minEigenvalue hAx, max_eq_left heq_eig.symm.le,
        l2_opNorm_eq_max_maxEigenvalue_neg_minEigenvalue (isHermitian_affineMatrix hA₀ hB y)]
      exact (hv y).trans (le_max_left _ _)
    · rw [← subdifferential_neg_minEigenvalue_affineMatrix_eq_neg_subspaceMoment hA₀ hB x]
      intro v hv; rw [TauCeti.mem_subdifferential_coe_iff] at hv ⊢; intro y
      rw [l2_opNorm_eq_max_maxEigenvalue_neg_minEigenvalue hAx, max_eq_right heq_eig.le,
        l2_opNorm_eq_max_maxEigenvalue_neg_minEigenvalue (isHermitian_affineMatrix hA₀ hB y)]
      exact (hv y).trans (le_max_right _ _)

/-- Unified formula for the subdifferential of `x ↦ ‖affineMatrix A₀ B x‖` for all `x`:
`convexHull ℝ (subspaceMoment (normEigenspacePos (A x)) B ∪`
`-subspaceMoment (normEigenspaceNeg (A x)) B)`. -/
theorem subdifferential_l2_opNorm_affineMatrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {t : ℕ} {A₀ : Matrix ι ι ℂ} (hA₀ : A₀.IsHermitian)
    {B : Fin t → Matrix ι ι ℂ} (hB : ∀ k, (B k).IsHermitian) (x : Fin t → ℝ) :
    TauCeti.subdifferential (realDotPairing t) (fun y ↦ (‖affineMatrix A₀ B y‖ : EReal)) x =
      convexHull ℝ (subspaceMoment (normEigenspacePos (affineMatrix A₀ B x)) B ∪
        Neg.neg '' subspaceMoment (normEigenspaceNeg (affineMatrix A₀ B x)) B) := by
  have hAx := isHermitian_affineMatrix hA₀ hB x
  rw [Set.image_neg_eq_neg]
  rcases lt_trichotomy (-minEigenvalue (affineMatrix A₀ B x))
      (maxEigenvalue (affineMatrix A₀ B x)) with hlt | heq | hgt
  · rw [subdifferential_l2_opNorm_affineMatrix_of_neg_min_lt_max hA₀ hB hlt,
      normEigenspacePos_eq_maxEigenspace_of_le hAx hlt.le,
      normEigenspaceNeg_eq_bot_of_lt hAx hlt, subspaceMoment_bot, Set.neg_empty,
      Set.union_empty, (convex_subspaceMoment _ B).convexHull_eq]
  · rw [subdifferential_l2_opNorm_affineMatrix_of_max_eq_neg_min hA₀ hB heq.symm,
      normEigenspacePos_eq_maxEigenspace_of_le hAx heq.le,
      normEigenspaceNeg_eq_minEigenspace_of_le hAx heq.symm.le]
  · rw [subdifferential_l2_opNorm_affineMatrix_of_max_lt_neg_min hA₀ hB hgt,
      normEigenspaceNeg_eq_minEigenspace_of_le hAx hgt.le,
      normEigenspacePos_eq_bot_of_lt hAx hgt, subspaceMoment_bot, Set.empty_union,
      ← Set.image_neg_eq_neg]
    exact ((convex_subspaceMoment _ B).linear_image
      (-LinearMap.id : (Fin t → ℝ) →ₗ[ℝ] (Fin t → ℝ))).convexHull_eq.symm

/-- Repaired three-case piecewise formula for `∂‖A(·)‖(x)` in terms of `subspaceMoment` with
strict spectral dominance inequalities separating the unbalanced regimes from the balanced one. -/
theorem subdifferential_l2_opNorm_affineMatrix_piecewise {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {t : ℕ} {A₀ : Matrix ι ι ℂ} (hA₀ : A₀.IsHermitian)
    {B : Fin t → Matrix ι ι ℂ} (hB : ∀ k, (B k).IsHermitian) (x : Fin t → ℝ) :
    (-minEigenvalue (affineMatrix A₀ B x) < maxEigenvalue (affineMatrix A₀ B x) →
      TauCeti.subdifferential (realDotPairing t) (fun y ↦ (‖affineMatrix A₀ B y‖ : EReal)) x =
        subspaceMoment (maxEigenspace (affineMatrix A₀ B x)) B) ∧
    (maxEigenvalue (affineMatrix A₀ B x) < -minEigenvalue (affineMatrix A₀ B x) →
      TauCeti.subdifferential (realDotPairing t) (fun y ↦ (‖affineMatrix A₀ B y‖ : EReal)) x =
        -subspaceMoment (minEigenspace (affineMatrix A₀ B x)) B) ∧
    (maxEigenvalue (affineMatrix A₀ B x) = -minEigenvalue (affineMatrix A₀ B x) →
      TauCeti.subdifferential (realDotPairing t) (fun y ↦ (‖affineMatrix A₀ B y‖ : EReal)) x =
        convexHull ℝ (subspaceMoment (maxEigenspace (affineMatrix A₀ B x)) B ∪
          -subspaceMoment (minEigenspace (affineMatrix A₀ B x)) B)) :=
  ⟨subdifferential_l2_opNorm_affineMatrix_of_neg_min_lt_max hA₀ hB,
   subdifferential_l2_opNorm_affineMatrix_of_max_lt_neg_min hA₀ hB,
   subdifferential_l2_opNorm_affineMatrix_of_max_eq_neg_min hA₀ hB⟩

/-- Repaired three-case piecewise formula for `∂‖A(·)‖(x)` expressed directly in terms of the
subdifferentials of `maxEigenvalue (A ·)` and `-minEigenvalue (A ·)`. -/
theorem subdifferential_l2_opNorm_affineMatrix_piecewise_subdiff {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {t : ℕ} {A₀ : Matrix ι ι ℂ} (hA₀ : A₀.IsHermitian)
    {B : Fin t → Matrix ι ι ℂ} (hB : ∀ k, (B k).IsHermitian) (x : Fin t → ℝ) :
    (-minEigenvalue (affineMatrix A₀ B x) < maxEigenvalue (affineMatrix A₀ B x) →
      TauCeti.subdifferential (realDotPairing t) (fun y ↦ (‖affineMatrix A₀ B y‖ : EReal)) x =
        TauCeti.subdifferential (realDotPairing t)
          (fun y ↦ (maxEigenvalue (affineMatrix A₀ B y) : EReal)) x) ∧
    (maxEigenvalue (affineMatrix A₀ B x) < -minEigenvalue (affineMatrix A₀ B x) →
      TauCeti.subdifferential (realDotPairing t) (fun y ↦ (‖affineMatrix A₀ B y‖ : EReal)) x =
        TauCeti.subdifferential (realDotPairing t)
          (fun y ↦ ((-minEigenvalue (affineMatrix A₀ B y) : ℝ) : EReal)) x) ∧
    (maxEigenvalue (affineMatrix A₀ B x) = -minEigenvalue (affineMatrix A₀ B x) →
      TauCeti.subdifferential (realDotPairing t) (fun y ↦ (‖affineMatrix A₀ B y‖ : EReal)) x =
        convexHull ℝ
          (TauCeti.subdifferential (realDotPairing t)
              (fun y ↦ (maxEigenvalue (affineMatrix A₀ B y) : EReal)) x ∪
            TauCeti.subdifferential (realDotPairing t)
              (fun y ↦ ((-minEigenvalue (affineMatrix A₀ B y) : ℝ) : EReal)) x)) := by
  have hp := subdifferential_l2_opNorm_affineMatrix_piecewise hA₀ hB x
  rw [subdifferential_maxEigenvalue_affineMatrix_eq_subspaceMoment hA₀ hB x,
    subdifferential_neg_minEigenvalue_affineMatrix_eq_neg_subspaceMoment hA₀ hB x]
  exact hp

end NormAndMinEigenvalueSubdiff

end Papers.arxiv_2604_16041

end
