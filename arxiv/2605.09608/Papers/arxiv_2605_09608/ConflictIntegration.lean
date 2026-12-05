module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanyi Wang, Yifan Yang, Su Lu, Yanggan Gu,
   Pengkai Wang, Wenjun Wang, Zhaoyi Yan, Congkai Xie, Jianmin Wu, Jialun Cao, Shing-Chi Cheung,
   Hongxia Yang, "Geometry Conflict: Explaining and Controlling Forgetting in LLM Continual
   Post-Training", arXiv:2605.09608 (v1), https://arxiv.org/abs/2605.09608. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Papers.arxiv_2605_09608.WassersteinMetric

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Conflict-Controlled Integration Theory, Compatibility Regimes, and Algorithm Bridges

Formalizes Section 4.4, Appendix B (`\label{app:algorithm}`, Algorithm 1 `\label{alg:rcwm_impl}`),
Appendix C, and Appendix D of Wang et al., *Geometry Conflict: Explaining and
Controlling Forgetting in LLM Continual Post-Training* (`arXiv:2605.09608v1`):

- `LayerMatrixSpace`: Euclidean `L^2` space `EuclideanSpace ℝ (Σ l, dOut l × dIn l)` equipped with
  layer matrix extraction `layerMatrix` and assembly `ofLayerMatrices`, matching the layer-summed
  Frobenius inner product `⟪X, Y⟫ = ∑ l, tr((X^{(l)})ᵀ * Y^{(l)})`;
- Second-order Taylor identity with integral remainder (`sub_eq_inner_gradient_add_integral`)
  and Hessian quadratic-form bridge (`inner_fderiv_gradient_eq_iteratedFDeriv_two`);
- Appendix C Assumptions 1–3 (`LocalSmoothnessOnSegment`, `ProjectedGeometryAdequacy`,
  `LayerMetricCurvatureBound`), Theorem 1 (`conflict_controlled_integration` and
  `conflict_controlled_integration_gcwm`), and the gate-scaled displacement remark
  (`gate_scaled_displacement_sq`);
- Proposition 1 (`compatibility_regimes`) characterizing the low- and high-conflict regimes;
- Algorithm 1 bridges connecting `fullSpaceWhiten`/`fullSpaceRecolor` at `Q = 1` to the dense
  branch, `svdProjectedGeometry` to `Matrix.CompactSVD.IsCompactSVD`, and skip-thresholded branch
  selection (`thresholdedMerge`);
- Explicit non-degenerate 2-layer `2 × 2` intended-domain witness jointly satisfying all
  assumptions of Theorem 1 and Proposition 1 with strictly positive Bures–Wasserstein conflict.

## Main declarations

- `Papers.arxiv_2605_09608.LayerMatrixSpace`, `Papers.arxiv_2605_09608.layerMatrix`,
  `Papers.arxiv_2605_09608.ofLayerMatrices`, `Papers.arxiv_2605_09608.layerFrobeniusInner`.
- `Papers.arxiv_2605_09608.LocalSmoothnessOnSegment`,
  `Papers.arxiv_2605_09608.ProjectedGeometryAdequacy`,
  `Papers.arxiv_2605_09608.LayerMetricCurvatureBound`.
- `Papers.arxiv_2605_09608.conflict_controlled_integration`,
  `Papers.arxiv_2605_09608.conflict_controlled_integration_gcwm`,
  `Papers.arxiv_2605_09608.gate_scaled_displacement_sq`,
  `Papers.arxiv_2605_09608.compatibility_regimes`.
- `Papers.arxiv_2605_09608.projectedGeometry_taskCovariance_of_isCompactSVD`,
  `Papers.arxiv_2605_09608.thresholdedMerge`.
- `Papers.arxiv_2605_09608.exists_intendedDomain_witness_fin_two`.

## Source correspondence

- `main.tex` (`arXiv:2605.09608v1`), Section 4.4,
  Appendix B (`\label{app:algorithm}`, Algorithm 1 `\label{alg:rcwm_impl}`), Appendix C, and
  Appendix D.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_09608

open scoped Matrix MatrixOrder InnerProductSpace RealInnerProductSpace Matrix.Norms.Frobenius
  Gradient

/-! ### 1. Layer-wise Matrix Parameter Space and Taylor Integral Identities -/

section LayerMatrixCalculus

/-- Layer-wise parameter update space `∏_l ℝ^{d_{out}(l) × d_{in}(l)}` realized as the canonical
Euclidean Hilbert space `EuclideanSpace ℝ (Σ l, dOut l × dIn l)`. -/
abbrev LayerMatrixSpace (Λ : Type*) (dOut dIn : Λ → Type*) : Type _ :=
  EuclideanSpace ℝ (Σ l : Λ, dOut l × dIn l)

/-- Extracts the layer-`l` parameter matrix `X^{(l)} ∈ ℝ^{d_{out}(l) × d_{in}(l)}` from a
`LayerMatrixSpace` vector. -/
def layerMatrix {Λ : Type*} {dOut dIn : Λ → Type*}
    (X : LayerMatrixSpace Λ dOut dIn) (l : Λ) : Matrix (dOut l) (dIn l) ℝ :=
  Matrix.of fun i j ↦ X ⟨l, i, j⟩

/-- Definitional expansion of `layerMatrix`. -/
lemma layerMatrix_def {Λ : Type*} {dOut dIn : Λ → Type*}
    (X : LayerMatrixSpace Λ dOut dIn) (l : Λ) (i : dOut l) (j : dIn l) :
    layerMatrix X l i j = X ⟨l, i, j⟩ := rfl

/-- Assembles a layer-indexed family of matrices into `LayerMatrixSpace`. -/
def ofLayerMatrices {Λ : Type*} {dOut dIn : Λ → Type*}
    (X : ∀ l, Matrix (dOut l) (dIn l) ℝ) : LayerMatrixSpace Λ dOut dIn :=
  WithLp.toLp 2 fun p ↦ X p.1 p.2.1 p.2.2

/-- Definitional expansion of `ofLayerMatrices`. -/
lemma ofLayerMatrices_def {Λ : Type*} {dOut dIn : Λ → Type*}
    (X : ∀ l, Matrix (dOut l) (dIn l) ℝ) (p : Σ l : Λ, dOut l × dIn l) :
    ofLayerMatrices X p = X p.1 p.2.1 p.2.2 := rfl

@[simp, grind =]
lemma layerMatrix_ofLayerMatrices {Λ : Type*} {dOut dIn : Λ → Type*}
    (X : ∀ l, Matrix (dOut l) (dIn l) ℝ) (l : Λ) :
    layerMatrix (ofLayerMatrices X) l = X l := by
  ext i j
  rfl

@[simp, grind =]
lemma ofLayerMatrices_layerMatrix {Λ : Type*} {dOut dIn : Λ → Type*}
    (X : LayerMatrixSpace Λ dOut dIn) :
    ofLayerMatrices (layerMatrix X) = X := by
  ext p
  rcases p with ⟨l, i, j⟩
  rfl

@[simp]
lemma layerMatrix_zero {Λ : Type*} {dOut dIn : Λ → Type*} (l : Λ) :
    layerMatrix (0 : LayerMatrixSpace Λ dOut dIn) l = 0 := by
  ext i j
  rfl

@[simp]
lemma layerMatrix_add {Λ : Type*} {dOut dIn : Λ → Type*}
    (X Y : LayerMatrixSpace Λ dOut dIn) (l : Λ) :
    layerMatrix (X + Y) l = layerMatrix X l + layerMatrix Y l := by
  ext i j
  rfl

@[simp]
lemma layerMatrix_sub {Λ : Type*} {dOut dIn : Λ → Type*}
    (X Y : LayerMatrixSpace Λ dOut dIn) (l : Λ) :
    layerMatrix (X - Y) l = layerMatrix X l - layerMatrix Y l := by
  ext i j
  rfl

@[simp]
lemma layerMatrix_neg {Λ : Type*} {dOut dIn : Λ → Type*}
    (X : LayerMatrixSpace Λ dOut dIn) (l : Λ) :
    layerMatrix (-X) l = -layerMatrix X l := by
  ext i j
  rfl

@[simp]
lemma layerMatrix_smul {Λ : Type*} {dOut dIn : Λ → Type*}
    (c : ℝ) (X : LayerMatrixSpace Λ dOut dIn) (l : Λ) :
    layerMatrix (c • X) l = c • layerMatrix X l := by
  ext i j
  rfl

/-- Layer-wise Frobenius inner product `⟨X, Y⟩ = ∑ l, tr((X^{(l)})ᵀ * Y^{(l)})`. -/
def layerFrobeniusInner {Λ : Type*} [Fintype Λ] {dOut dIn : Λ → Type*}
    [∀ l, Fintype (dOut l)] [∀ l, Fintype (dIn l)]
    (X Y : LayerMatrixSpace Λ dOut dIn) : ℝ :=
  ∑ l : Λ, ((layerMatrix X l)ᵀ * layerMatrix Y l).trace

/-- Definitional expansion of `layerFrobeniusInner`. -/
lemma layerFrobeniusInner_def {Λ : Type*} [Fintype Λ] {dOut dIn : Λ → Type*}
    [∀ l, Fintype (dOut l)] [∀ l, Fintype (dIn l)]
    (X Y : LayerMatrixSpace Λ dOut dIn) :
    layerFrobeniusInner X Y = ∑ l : Λ, ((layerMatrix X l)ᵀ * layerMatrix Y l).trace := rfl

/-- The `InnerProductSpace` inner product on `LayerMatrixSpace` equals `layerFrobeniusInner`. -/
lemma inner_eq_layerFrobeniusInner {Λ : Type*} [Fintype Λ] {dOut dIn : Λ → Type*}
    [∀ l, Fintype (dOut l)] [∀ l, Fintype (dIn l)]
    (X Y : LayerMatrixSpace Λ dOut dIn) :
    ⟪X, Y⟫_ℝ = layerFrobeniusInner X Y := by
  rw [PiLp.inner_apply, layerFrobeniusInner_def, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Fintype.sum_prod_type]
  simp only [RCLike.inner_apply', conj_trivial, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.transpose_apply, layerMatrix_def]
  exact Finset.sum_comm

/-- The norm on `LayerMatrixSpace` agrees with `updateNorm`. -/
lemma norm_layerMatrixSpace_eq_updateNorm {Λ : Type*} [Fintype Λ] {dOut dIn : Λ → Type*}
    [∀ l, Fintype (dOut l)] [∀ l, Fintype (dIn l)]
    (X : LayerMatrixSpace Λ dOut dIn) :
    ‖X‖ = updateNorm (layerMatrix X) := by
  have hsq : ‖X‖ ^ 2 = ∑ l : Λ, ‖layerMatrix X l‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hfl : ‖layerMatrix X l‖ ^ 2 =
        ∑ i : dOut l, ∑ j : dIn l, (layerMatrix X l i j) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp_rw [sq]
    rw [hfl, Fintype.sum_prod_type]
    simp_rw [layerMatrix_def]
  rw [← Real.sqrt_sq (norm_nonneg X), hsq, updateNorm_def]

/-- Decomposes `⟪∇ L θ, δ⟫` into the layer-wise trace pairing
`∑ l, tr((layerMatrix (∇ L θ) l)ᵀ * layerMatrix δ l)`. -/
lemma inner_gradient_eq_sum_layer {Λ : Type*} [Fintype Λ] {dOut dIn : Λ → Type*}
    [∀ l, Fintype (dOut l)] [∀ l, Fintype (dIn l)]
    (L : LayerMatrixSpace Λ dOut dIn → ℝ) (θ δ : LayerMatrixSpace Λ dOut dIn) :
    ⟪∇ L θ, δ⟫_ℝ = ∑ l : Λ, ((layerMatrix (∇ L θ) l)ᵀ * layerMatrix δ l).trace :=
  inner_eq_layerFrobeniusInner (∇ L θ) δ

private lemma integral_one_sub_zero_one : ∫ s in (0 : ℝ)..1, (1 - s) = 1 / 2 := by
  have hid : IntervalIntegrable (fun s : ℝ ↦ s) MeasureTheory.volume 0 1 :=
    continuous_id.intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub intervalIntegrable_const hid,
    intervalIntegral.integral_const, integral_id]
  norm_num

/-- Second-order Taylor identity with integral remainder for a `C^2` real-valued function on a
Hilbert space. -/
lemma sub_eq_inner_gradient_add_integral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x y : E}
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + s • y)) :
    f (x + y) - f x = ⟪∇ f x, y⟫_ℝ +
      ∫ s in (0 : ℝ)..1, (1 - s) * iteratedFDeriv ℝ 2 f (x + s • y) (fun _ ↦ y) := by
  have htaylor := map_add_eq_sum_add_integral_iteratedFDeriv (f := f) (x := x) (y := y) (n := 1) hf
  rw [Finset.sum_range_succ, Finset.sum_range_one] at htaylor
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, iteratedFDeriv_zero_apply,
    Nat.factorial_one, iteratedFDeriv_one_apply, pow_one, smul_eq_mul,
    ← inner_gradient_left] at htaylor
  linarith

/-- Identifies the Hessian quadratic form `⟪δ, D(∇ f)(z) δ⟫` with `iteratedFDeriv ℝ 2 f z ![δ, δ]`
whenever `f` is `C^2` at `z`. -/
lemma inner_fderiv_gradient_eq_iteratedFDeriv_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {z : E}
    (hf : ContDiffAt ℝ 2 f z) (δ : E) :
    ⟪δ, fderiv ℝ (∇ f) z δ⟫_ℝ = iteratedFDeriv ℝ 2 f z (fun _ ↦ δ) := by
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  let T : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap
  have hgrad_eq : ∇ f = fun w ↦ T (fderiv ℝ f w) := by
    ext w
    rfl
  have hgrad_fderiv : HasFDerivAt (∇ f) (T.comp (fderiv ℝ (fderiv ℝ f) z)) z := by
    rw [hgrad_eq]
    exact T.hasFDerivAt.comp z hfd_diff.hasFDerivAt
  have hfgrad : fderiv ℝ (∇ f) z δ =
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ f) z δ) := by
    rw [hgrad_fderiv.fderiv]
    rfl
  rw [real_inner_comm, hfgrad, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := E),
    LinearIsometryEquiv.apply_symm_apply, iteratedFDeriv_two_apply]

/-- Quadratic scaling of `iteratedFDeriv ℝ 2 f z` along constant arguments `η • δ`. -/
lemma iteratedFDeriv_two_smul_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (z : E) (η : ℝ) (δ : E) :
    iteratedFDeriv ℝ 2 f z (fun _ ↦ η • δ) = η ^ 2 * iteratedFDeriv ℝ 2 f z (fun _ ↦ δ) := by
  have heq : (fun _ : Fin 2 ↦ η • δ) = fun i ↦ η • (fun _ : Fin 2 ↦ δ) i := rfl
  rw [heq, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_fin,
    smul_eq_mul]

/-- Continuity of the second-order Taylor integrand along `[0, 1]`. -/
lemma continuousOn_iteratedFDeriv_two_segment {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {x y : E}
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + s • y)) :
    ContinuousOn (fun s : ℝ ↦ iteratedFDeriv ℝ 2 f (x + s • y) (fun _ ↦ y)) (Set.Icc 0 1) := by
  intro s hs
  have hcont_at : ContinuousAt (iteratedFDeriv ℝ 2 f) (x + s • y) :=
    ((hf s hs).iteratedFDeriv_right (i := 2) (m := 0) (by simp)).continuousAt
  exact (hcont_at.comp (x := s) (by fun_prop)).continuousWithinAt.eval_const _

end LayerMatrixCalculus

/-! ### 2. Appendix C Assumptions and Theorem 1 (Conflict-Controlled Integration) -/

section ConflictControlledIntegration

/-- Local `C^2` smoothness predicate: `L` is twice continuously differentiable at every point of
the closed segment `{θPlain + s • (η • δ) | s ∈ [0, 1]}`. -/
def LocalSmoothnessOnSegment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E → ℝ) (θPlain δ : E) (η : ℝ) : Prop :=
  ∀ s ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 L (θPlain + s • (η • δ))

/-- Definitional expansion of `LocalSmoothnessOnSegment`. -/
lemma localSmoothnessOnSegment_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E → ℝ) (θPlain δ : E) (η : ℝ) :
    LocalSmoothnessOnSegment L θPlain δ η ↔
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 L (θPlain + s • (η • δ)) := Iff.rfl

/-- Projected-geometry adequacy bound: at each layer `l`, `0 ≤ a l` and the first-order inner
product `|tr((∇_l L(θPlain))ᵀ δ_l)|` is controlled by `a l * centerMismatch (B l) ω (Bbar l)`. -/
def ProjectedGeometryAdequacy {Λ : Type*} [Fintype Λ] {dOut dIn r : Λ → Type*}
    [∀ l, Fintype (dOut l)] [∀ l, Fintype (dIn l)]
    [∀ l, Fintype (r l)] [∀ l, DecidableEq (r l)] {m : ℕ}
    (L : LayerMatrixSpace Λ dOut dIn → ℝ) (θPlain δ : LayerMatrixSpace Λ dOut dIn)
    (B : ∀ l, Fin m → Matrix (r l) (r l) ℝ) (ω : Fin m → ℝ)
    (Bbar : ∀ l, Matrix (r l) (r l) ℝ) (a : Λ → ℝ) : Prop :=
  ∀ l : Λ, 0 ≤ a l ∧
    |((layerMatrix (∇ L θPlain) l)ᵀ * layerMatrix δ l).trace| ≤
      a l * centerMismatch (B l) ω (Bbar l)

/-- Definitional expansion of `ProjectedGeometryAdequacy`. -/
lemma projectedGeometryAdequacy_iff {Λ : Type*} [Fintype Λ] {dOut dIn r : Λ → Type*}
    [∀ l, Fintype (dOut l)] [∀ l, Fintype (dIn l)]
    [∀ l, Fintype (r l)] [∀ l, DecidableEq (r l)] {m : ℕ}
    (L : LayerMatrixSpace Λ dOut dIn → ℝ) (θPlain δ : LayerMatrixSpace Λ dOut dIn)
    (B : ∀ l, Fin m → Matrix (r l) (r l) ℝ) (ω : Fin m → ℝ)
    (Bbar : ∀ l, Matrix (r l) (r l) ℝ) (a : Λ → ℝ) :
    ProjectedGeometryAdequacy L θPlain δ B ω Bbar a ↔
      ∀ l : Λ, 0 ≤ a l ∧
        |((layerMatrix (∇ L θPlain) l)ᵀ * layerMatrix δ l).trace| ≤
          a l * centerMismatch (B l) ω (Bbar l) := Iff.rfl

/-- Layer-separable metric curvature bound: `0 ≤ d l` and along the segment
`θPlain + s • (η • δ)` (`s ∈ [0, 1]`), the Hessian quadratic form `⟨δ, D(∇ L)(z) δ⟩` is bounded
by `∑ l, d l * metricNormSq (Btilde l) (layerMatrix δ l)`. -/
def LayerMetricCurvatureBound {Λ : Type*} [Fintype Λ] {dOut dIn : Λ → Type*}
    [∀ l, Fintype (dOut l)] [∀ l, Fintype (dIn l)]
    (L : LayerMatrixSpace Λ dOut dIn → ℝ) (θPlain : LayerMatrixSpace Λ dOut dIn)
    (η : ℝ) (δ : LayerMatrixSpace Λ dOut dIn)
    (Btilde : ∀ l, Matrix (dIn l) (dIn l) ℝ) (d : Λ → ℝ) : Prop :=
  (∀ l : Λ, 0 ≤ d l) ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ⟪δ, fderiv ℝ (∇ L) (θPlain + s • (η • δ)) δ⟫_ℝ ≤
        ∑ l : Λ, d l * metricNormSq (Btilde l) (layerMatrix δ l)

/-- Definitional expansion of `LayerMetricCurvatureBound`. -/
lemma layerMetricCurvatureBound_iff {Λ : Type*} [Fintype Λ] {dOut dIn : Λ → Type*}
    [∀ l, Fintype (dOut l)] [∀ l, Fintype (dIn l)]
    (L : LayerMatrixSpace Λ dOut dIn → ℝ) (θPlain : LayerMatrixSpace Λ dOut dIn)
    (η : ℝ) (δ : LayerMatrixSpace Λ dOut dIn)
    (Btilde : ∀ l, Matrix (dIn l) (dIn l) ℝ) (d : Λ → ℝ) :
    LayerMetricCurvatureBound L θPlain η δ Btilde d ↔
      (∀ l : Λ, 0 ≤ d l) ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ⟪δ, fderiv ℝ (∇ L) (θPlain + s • (η • δ)) δ⟫_ℝ ≤
            ∑ l : Λ, d l * metricNormSq (Btilde l) (layerMatrix δ l) := Iff.rfl

/-- Conflict-controlled integration bound: under local `C^2` smoothness, projected-geometry
adequacy, layer-separable metric curvature, and `IsMinOn` Fréchet optimality of `Bbar` (with
`2 ≤ m`, `0 ≤ η`, `0 < pairWeightNorm ω`, `0 < eps`), the relative loss change
`L(θPrev + η ΔMerge) - L(θPrev + η ΔPlain)` is bounded by the layer geometry conflict `g^{(l)}`
and the metric displacement `‖ΔMerge^{(l)} - ΔPlain^{(l)}‖_{Btilde^{(l)}}^2`. -/
theorem conflict_controlled_integration {Λ : Type*} [Fintype Λ] {dOut dIn r : Λ → Type*}
    [∀ l, Fintype (dOut l)] [∀ l, Fintype (dIn l)]
    [∀ l, Fintype (r l)] [∀ l, DecidableEq (r l)] {m : ℕ} (hm : 2 ≤ m)
    (L : LayerMatrixSpace Λ dOut dIn → ℝ)
    (θPrev ΔPlain ΔMerge : LayerMatrixSpace Λ dOut dIn) {η : ℝ} (hη : 0 ≤ η)
    (B : ∀ l, Fin m → Matrix (r l) (r l) ℝ) (hB : ∀ l i, (B l i).PosSemidef)
    (ω : Fin m → ℝ) (hω0 : ∀ i, 0 ≤ ω i) (hω1 : ∑ i : Fin m, ω i = 1)
    (hZ : 0 < pairWeightNorm ω) {eps : ℝ} (heps : 0 < eps)
    (Bbar : ∀ l, Matrix (r l) (r l) ℝ)
    (hmin : ∀ l, IsMinOn (buresFrechetFunctional (B l) ω) {M | M.PosSemidef} (Bbar l))
    (Btilde : ∀ l, Matrix (dIn l) (dIn l) ℝ) (a d : Λ → ℝ)
    (hsmooth : LocalSmoothnessOnSegment L (θPrev + η • ΔPlain) (ΔMerge - ΔPlain) η)
    (hadeq : ProjectedGeometryAdequacy L (θPrev + η • ΔPlain) (ΔMerge - ΔPlain) B ω Bbar a)
    (hcurv : LayerMetricCurvatureBound L (θPrev + η • ΔPlain) η (ΔMerge - ΔPlain) Btilde d) :
    L (θPrev + η • ΔMerge) - L (θPrev + η • ΔPlain) ≤
      η * ∑ l : Λ, (a l * traceScaleConstant hm (B l) eps) *
        layerGeometryConflict (B l) (pairWeights ω) eps +
      (η ^ 2 / 2) * ∑ l : Λ, d l *
        metricNormSq (Btilde l) (layerMatrix ΔMerge l - layerMatrix ΔPlain l) := by
  set θPlain : LayerMatrixSpace Λ dOut dIn := θPrev + η • ΔPlain
  set δ : LayerMatrixSpace Λ dOut dIn := ΔMerge - ΔPlain
  have hθ_eq : θPrev + η • ΔMerge = θPlain + η • δ := by
    simp only [θPlain, δ, smul_sub, add_sub_cancel, add_assoc]
  rw [hθ_eq]
  have htaylor := sub_eq_inner_gradient_add_integral (f := L) (x := θPlain) (y := η • δ) hsmooth
  rw [htaylor]
  have hlin_eq : ⟪∇ L θPlain, η • δ⟫_ℝ = η * ⟪∇ L θPlain, δ⟫_ℝ :=
    real_inner_smul_right (∇ L θPlain) δ η
  have hlin_abs : |⟪∇ L θPlain, δ⟫_ℝ| ≤
      ∑ l : Λ, (a l * traceScaleConstant hm (B l) eps) *
        layerGeometryConflict (B l) (pairWeights ω) eps := by
    rw [inner_gradient_eq_sum_layer]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    have ha_l := (hadeq l).1
    have hadeq_l := (hadeq l).2
    have hlem1 := centerMismatch_le_traceScale_mul_layerConflict_of_isMinOn hm (hB l) hω0 hω1
      hZ heps (hmin l)
    calc |((layerMatrix (∇ L θPlain) l)ᵀ * layerMatrix δ l).trace|
        ≤ a l * centerMismatch (B l) ω (Bbar l) := hadeq_l
      _ ≤ a l * (traceScaleConstant hm (B l) eps *
            layerGeometryConflict (B l) (pairWeights ω) eps) :=
          mul_le_mul_of_nonneg_left hlem1 ha_l
      _ = (a l * traceScaleConstant hm (B l) eps) *
            layerGeometryConflict (B l) (pairWeights ω) eps := by ring
  have hlin_bound : ⟪∇ L θPlain, η • δ⟫_ℝ ≤
      η * ∑ l : Λ, (a l * traceScaleConstant hm (B l) eps) *
        layerGeometryConflict (B l) (pairWeights ω) eps := by
    rw [hlin_eq]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hlin_abs) hη
  let C : ℝ := ∑ l : Λ, d l * metricNormSq (Btilde l) (layerMatrix δ l)
  have hquad_pt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (1 - s) * iteratedFDeriv ℝ 2 L (θPlain + s • (η • δ)) (fun _ ↦ η • δ) ≤
        (η ^ 2 * C) * (1 - s) := fun s hs ↦ by
    have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    have hhess : iteratedFDeriv ℝ 2 L (θPlain + s • (η • δ)) (fun _ ↦ δ) ≤ C := by
      rw [← inner_fderiv_gradient_eq_iteratedFDeriv_two (hsmooth s hs) δ]
      exact hcurv.2 s hs
    calc (1 - s) * iteratedFDeriv ℝ 2 L (θPlain + s • (η • δ)) (fun _ ↦ η • δ)
        = (1 - s) * (η ^ 2 * iteratedFDeriv ℝ 2 L (θPlain + s • (η • δ)) (fun _ ↦ δ)) := by
          rw [iteratedFDeriv_two_smul_const]
      _ ≤ (1 - s) * (η ^ 2 * C) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhess (sq_nonneg η)) h1s
      _ = (η ^ 2 * C) * (1 - s) := by ring
  have hint_lhs : IntervalIntegrable
      (fun s : ℝ ↦ (1 - s) * iteratedFDeriv ℝ 2 L (θPlain + s • (η • δ)) (fun _ ↦ η • δ))
      MeasureTheory.volume 0 1 := by
    have hcont1 : ContinuousOn (fun s : ℝ ↦ 1 - s) (Set.Icc 0 1) :=
      (continuous_const.sub continuous_id).continuousOn
    have hcont2 := continuousOn_iteratedFDeriv_two_segment hsmooth
    exact (hcont1.mul hcont2).intervalIntegrable_of_Icc zero_le_one
  have hint_rhs : IntervalIntegrable (fun s : ℝ ↦ (η ^ 2 * C) * (1 - s))
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 1
  have hquad_int :
      ∫ s in (0 : ℝ)..1,
          (1 - s) * iteratedFDeriv ℝ 2 L (θPlain + s • (η • δ)) (fun _ ↦ η • δ) ≤
        (η ^ 2 / 2) * ∑ l : Λ, d l *
          metricNormSq (Btilde l) (layerMatrix ΔMerge l - layerMatrix ΔPlain l) := by
    calc ∫ s in (0 : ℝ)..1,
            (1 - s) * iteratedFDeriv ℝ 2 L (θPlain + s • (η • δ)) (fun _ ↦ η • δ)
        ≤ ∫ s in (0 : ℝ)..1, (η ^ 2 * C) * (1 - s) :=
          intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs hquad_pt
      _ = (η ^ 2 * C) * ∫ s in (0 : ℝ)..1, (1 - s) :=
          intervalIntegral.integral_const_mul _ _
      _ = (η ^ 2 / 2) * C := by rw [integral_one_sub_zero_one]; ring
      _ = (η ^ 2 / 2) * ∑ l : Λ, d l *
            metricNormSq (Btilde l) (layerMatrix ΔMerge l - layerMatrix ΔPlain l) := by
          simp only [C, δ, layerMatrix_sub]
  linarith

/-- Gate-scaled displacement identity: the squared metric displacement between the blended merge
`blendedMerge (conflictGate αMin αMax kappa tau g) ΔGeo ΔPlain` and `ΔPlain` scales as `α^2`. -/
lemma gate_scaled_displacement_sq {dOut dIn : Type*} [Fintype dOut] [Fintype dIn]
    (M : Matrix dIn dIn ℝ) (αMin αMax kappa tau g : ℝ) (ΔGeo ΔPlain : Matrix dOut dIn ℝ) :
    metricNormSq M (blendedMerge (conflictGate αMin αMax kappa tau g) ΔGeo ΔPlain - ΔPlain) =
      conflictGate αMin αMax kappa tau g ^ 2 * metricNormSq M (ΔGeo - ΔPlain) := by
  rw [blendedMerge_sub_plain, metricNormSq_smul]

/-- Conflict-controlled integration bound specialized to `buresBarycenter`, `fullSpaceMetric`,
`conflictGate`, and `blendedMerge`, with `α_l ∈ [0, 1]` and gate-scaled quadratic displacement. -/
theorem conflict_controlled_integration_gcwm {Λ : Type*} [Fintype Λ] {dOut dIn r : Λ → Type*}
    [∀ l, Fintype (dOut l)] [∀ l, Fintype (dIn l)]
    [∀ l, Fintype (r l)] [∀ l, DecidableEq (r l)] [∀ l, DecidableEq (dIn l)]
    {m : ℕ} (hm : 2 ≤ m)
    (L : LayerMatrixSpace Λ dOut dIn → ℝ)
    (θPrev ΔPlain ΔGeo : LayerMatrixSpace Λ dOut dIn) {η : ℝ} (hη : 0 ≤ η)
    (B : ∀ l, Fin m → Matrix (r l) (r l) ℝ) (hB : ∀ l i, (B l i).PosSemidef)
    (ω : Fin m → ℝ) (hω0 : ∀ i, 0 ≤ ω i) (hω1 : ∑ i : Fin m, ω i = 1)
    {i₀ : Fin m} (hi₀ : 0 < ω i₀) (hBi₀ : ∀ l, (B l i₀).PosDef)
    (hZ : 0 < pairWeightNorm ω) {eps : ℝ} (heps : 0 < eps)
    (Q : ∀ l, Matrix (dIn l) (r l) ℝ) {lam : ℝ}
    (αMin αMax kappa tau : ℝ) (hα0 : 0 ≤ αMin) (hα : αMin ≤ αMax) (hα1 : αMax ≤ 1)
    (a d : Λ → ℝ)
    (hsmooth : LocalSmoothnessOnSegment L (θPrev + η • ΔPlain)
      (ofLayerMatrices (fun l ↦
        blendedMerge (conflictGate αMin αMax kappa tau
          (layerGeometryConflict (B l) (pairWeights ω) eps))
          (layerMatrix ΔGeo l) (layerMatrix ΔPlain l)) - ΔPlain) η)
    (hadeq : ProjectedGeometryAdequacy L (θPrev + η • ΔPlain)
      (ofLayerMatrices (fun l ↦
        blendedMerge (conflictGate αMin αMax kappa tau
          (layerGeometryConflict (B l) (pairWeights ω) eps))
          (layerMatrix ΔGeo l) (layerMatrix ΔPlain l)) - ΔPlain)
      B ω (fun l ↦ buresBarycenter hω0 hω1 (hB l) hi₀ (hBi₀ l)) a)
    (hcurv : LayerMetricCurvatureBound L (θPrev + η • ΔPlain) η
      (ofLayerMatrices (fun l ↦
        blendedMerge (conflictGate αMin αMax kappa tau
          (layerGeometryConflict (B l) (pairWeights ω) eps))
          (layerMatrix ΔGeo l) (layerMatrix ΔPlain l)) - ΔPlain)
      (fun l ↦ fullSpaceMetric (Q l) (buresBarycenter hω0 hω1 (hB l) hi₀ (hBi₀ l)) lam) d) :
    let g : Λ → ℝ := fun l ↦ layerGeometryConflict (B l) (pairWeights ω) eps
    let α : Λ → ℝ := fun l ↦ conflictGate αMin αMax kappa tau (g l)
    let ΔMerge : LayerMatrixSpace Λ dOut dIn :=
      ofLayerMatrices fun l ↦ blendedMerge (α l) (layerMatrix ΔGeo l) (layerMatrix ΔPlain l)
    let Btilde : ∀ l, Matrix (dIn l) (dIn l) ℝ :=
      fun l ↦ fullSpaceMetric (Q l) (buresBarycenter hω0 hω1 (hB l) hi₀ (hBi₀ l)) lam
    (∀ l, α l ∈ Set.Icc 0 1) ∧
    L (θPrev + η • ΔMerge) - L (θPrev + η • ΔPlain) ≤
      η * ∑ l : Λ, (a l * traceScaleConstant hm (B l) eps) * g l +
      (η ^ 2 / 2) * ∑ l : Λ,
        d l * (α l ^ 2 * metricNormSq (Btilde l) (layerMatrix ΔGeo l - layerMatrix ΔPlain l)) := by
  intro g α ΔMerge Btilde
  refine ⟨fun l ↦ ⟨conflictGate_nonneg hα0 hα _ _ _, conflictGate_le_one hα hα1 _ _ _⟩, ?_⟩
  have hmain := conflict_controlled_integration hm L θPrev ΔPlain ΔMerge hη B hB ω hω0 hω1 hZ
    heps (fun l ↦ buresBarycenter hω0 hω1 (hB l) hi₀ (hBi₀ l))
    (fun l ↦ isMinOn_buresFrechetFunctional_buresBarycenter hω0 hω1 (hB l) hi₀ (hBi₀ l))
    Btilde a d hsmooth hadeq hcurv
  refine hmain.trans_eq ?_
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [show layerMatrix ΔMerge l =
      blendedMerge (α l) (layerMatrix ΔGeo l) (layerMatrix ΔPlain l) from
    layerMatrix_ofLayerMatrices _ l, gate_scaled_displacement_sq]

end ConflictControlledIntegration

/-! ### 3. Proposition 1 (Compatibility Regimes) and Algorithm 1 Bridges -/

section CompatibilityAndAlgorithm

/-- Compatibility regimes of update integration: for `0 ≤ αMin ≤ αMax ≤ 1` and `0 ≤ κ`, the
displacements of `blendedMerge α ΔGeo ΔPlain` from `ΔPlain` and `ΔGeo` under metric `M` are
`α D` and `(1 - α) D`, while `g ≤ τ` keeps `α ≤ (αMin + αMax) / 2` and `τ ≤ g` keeps
`α ≥ (αMin + αMax) / 2`. -/
theorem compatibility_regimes {dOut dIn : Type*} [Fintype dOut] [Fintype dIn]
    (M : Matrix dIn dIn ℝ) {αMin αMax kappa : ℝ}
    (hα0 : 0 ≤ αMin) (hα : αMin ≤ αMax) (hα1 : αMax ≤ 1) (hκ : 0 ≤ kappa)
    (tau g : ℝ) (ΔGeo ΔPlain : Matrix dOut dIn ℝ) :
    let α := conflictGate αMin αMax kappa tau g
    let ΔMerge := blendedMerge α ΔGeo ΔPlain
    let D := metricNorm M (ΔGeo - ΔPlain)
    metricNorm M (ΔMerge - ΔPlain) = α * D ∧
      metricNorm M (ΔMerge - ΔGeo) = (1 - α) * D ∧
      (g ≤ tau → α ≤ (αMin + αMax) / 2) ∧
      (tau ≤ g → (αMin + αMax) / 2 ≤ α) := by
  intro α ΔMerge D
  have hα_nn : 0 ≤ α := conflictGate_nonneg hα0 hα kappa tau g
  have h1α_nn : 0 ≤ 1 - α := one_sub_conflictGate_nonneg hα hα1 kappa tau g
  refine ⟨?_, ?_, ?_, ?_⟩
  · change metricNorm M (blendedMerge α ΔGeo ΔPlain - ΔPlain) = α * metricNorm M (ΔGeo - ΔPlain)
    rw [blendedMerge_sub_plain, metricNorm_smul_of_nonneg M hα_nn]
  · change metricNorm M (blendedMerge α ΔGeo ΔPlain - ΔGeo) =
      (1 - α) * metricNorm M (ΔGeo - ΔPlain)
    rw [blendedMerge_sub_geo, metricNorm_smul_of_nonneg M h1α_nn, metricNorm_sub_comm]
  · exact conflictGate_le_mid_of_le hα hκ
  · exact mid_le_conflictGate_of_ge hα hκ

/-- Dense-local full-space metric specialization: when `Q = 1`, `fullSpaceMetric 1 Σ lam = Σ`. -/
@[simp]
lemma fullSpaceMetric_one {dIn : Type*} [Fintype dIn] [DecidableEq dIn]
    (Sigma : Matrix dIn dIn ℝ) (lam : ℝ) :
    fullSpaceMetric (1 : Matrix dIn dIn ℝ) Sigma lam = Sigma := by
  simp only [fullSpaceMetric_def, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, sub_self,
    smul_zero, add_zero]

/-- Dense-local full-space whitening specialization: when `Q = 1`,
`fullSpaceWhiten 1 Σ lam Δ = Δ * (CFC.sqrt Σ)⁻¹`. -/
lemma fullSpaceWhiten_one {dOut dIn : Type*} [Fintype dIn] [DecidableEq dIn]
    (Sigma : Matrix dIn dIn ℝ) (lam : ℝ) (Δ : Matrix dOut dIn ℝ) :
    fullSpaceWhiten (1 : Matrix dIn dIn ℝ) Sigma lam Δ = Δ * (CFC.sqrt Sigma)⁻¹ := by
  simp only [fullSpaceWhiten_def, fullSpaceWhitenFactor_def, Matrix.transpose_one, Matrix.one_mul,
    Matrix.mul_one, sub_self, smul_zero, add_zero]

/-- Dense-local full-space recoloring specialization: when `Q = 1`,
`fullSpaceRecolor 1 Σ lam Δtilde = Δtilde * CFC.sqrt Σ`. -/
lemma fullSpaceRecolor_one {dOut dIn : Type*} [Fintype dIn] [DecidableEq dIn]
    (Sigma : Matrix dIn dIn ℝ) (lam : ℝ) (Δtilde : Matrix dOut dIn ℝ) :
    fullSpaceRecolor (1 : Matrix dIn dIn ℝ) Sigma lam Δtilde = Δtilde * CFC.sqrt Sigma := by
  simp only [fullSpaceRecolor_def, fullSpaceRecolorFactor_def, Matrix.transpose_one, Matrix.one_mul,
    Matrix.mul_one, sub_self, smul_zero, add_zero]

/-- Compact-SVD covariance projection identity: if `D` is a compact SVD of `Δ` and `Q` has
orthonormal columns (`Qᵀ * Q = 1`), then `projectedGeometry (taskCovariance Δ lam) Q` coincides
with `svdProjectedGeometry Q D.V D.s lam`. -/
lemma projectedGeometry_taskCovariance_of_isCompactSVD {dOut dIn rk : ℕ}
    {D : Matrix.CompactSVD dOut dIn rk} {Δ : Matrix (Fin dOut) (Fin dIn) ℝ}
    (hD : D.IsCompactSVD Δ) {r : Type*} [DecidableEq r]
    {Q : Matrix (Fin dIn) r ℝ} (hQ : Qᵀ * Q = 1) (lam : ℝ) :
    projectedGeometry (taskCovariance Δ lam) Q = svdProjectedGeometry Q D.V D.s lam := by
  rcases hD with ⟨hU, _, _, rfl⟩
  rw [projectedGeometry_def, taskCovariance_def, svdProjectedGeometry_def,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ]
  congr 1
  have hU1 : D.Uᵀ * D.U = 1 := (Matrix.isOrthonormalCols_iff).mp hU
  have hgram : D.evalᵀ * D.eval =
      D.V * Matrix.diagonal (fun j ↦ D.s j ^ 2) * D.Vᵀ := by
    rw [Matrix.CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose]
    calc D.V * (Matrix.diagonal D.s * D.Uᵀ) * (D.U * Matrix.diagonal D.s * D.Vᵀ)
        = D.V * Matrix.diagonal D.s * (D.Uᵀ * D.U) * Matrix.diagonal D.s * D.Vᵀ := by
          simp only [Matrix.mul_assoc]
      _ = D.V * (Matrix.diagonal D.s * Matrix.diagonal D.s) * D.Vᵀ := by
          rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D.V * Matrix.diagonal (fun j ↦ D.s j ^ 2) * D.Vᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2; ext j; simp [sq]
  rw [hgram]
  simp only [Matrix.mul_assoc]

/-- Skip-thresholded merge branch selection: falls back to `ΔPlain` when `α < skipTol`, selects
`ΔGeo` when `1 - skipTol < α`, and blends via `blendedMerge` otherwise. -/
def thresholdedMerge {E : Type*} [SMul ℝ E] [Add E]
    (skipTol α : ℝ) (ΔGeo ΔPlain : E) : E :=
  if α < skipTol then ΔPlain else if 1 - skipTol < α then ΔGeo else blendedMerge α ΔGeo ΔPlain

/-- Definitional expansion of `thresholdedMerge`. -/
lemma thresholdedMerge_def {E : Type*} [SMul ℝ E] [Add E]
    (skipTol α : ℝ) (ΔGeo ΔPlain : E) :
    thresholdedMerge skipTol α ΔGeo ΔPlain =
      if α < skipTol then ΔPlain else
        if 1 - skipTol < α then ΔGeo else blendedMerge α ΔGeo ΔPlain := rfl

/-- When `α ∈ [skipTol, 1 - skipTol]`, `thresholdedMerge` coincides with `blendedMerge`. -/
lemma thresholdedMerge_eq_blendedMerge_of_mem_Icc {E : Type*} [SMul ℝ E] [Add E]
    {skipTol α : ℝ} (hlo : skipTol ≤ α) (hhi : α ≤ 1 - skipTol) (ΔGeo ΔPlain : E) :
    thresholdedMerge skipTol α ΔGeo ΔPlain = blendedMerge α ΔGeo ΔPlain := by
  simp only [thresholdedMerge_def, not_lt.mpr hlo, not_lt.mpr hhi, ↓reduceIte]

end CompatibilityAndAlgorithm

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

private lemma cfc_sqrt_smul_one_fin_two (c : ℝ) (hc : 0 ≤ c) :
    CFC.sqrt (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = Real.sqrt c • 1 := by
  have hpsd1 : (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hc
  have hpsd2 : (Real.sqrt c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (Real.sqrt_nonneg c)
  rw [CFC.sqrt_eq_iff _ _ hpsd1.nonneg hpsd2.nonneg, smul_mul_smul_comm, Matrix.one_mul,
    Real.mul_self_sqrt hc]

private lemma cfc_sqrt_diagonal_fin_two (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    CFC.sqrt (Matrix.diagonal ![a, b]) = Matrix.diagonal ![Real.sqrt a, Real.sqrt b] := by
  have h1 : (Matrix.diagonal ![a, b]).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> assumption
  have h2 : (Matrix.diagonal ![Real.sqrt a, Real.sqrt b]).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> exact Real.sqrt_nonneg _
  rw [CFC.sqrt_eq_iff _ _ h1.nonneg h2.nonneg, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  fin_cases i <;> simp [Real.mul_self_sqrt ha, Real.mul_self_sqrt hb]

private lemma gradient_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (x : E) :
    ∇ (fun y : E ↦ ‖y‖ ^ 2 / 2) x = x := by
  have h1 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)
  have hcongr : (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) = fun y ↦ ‖y‖ ^ 2 / 2 := by
    ext y; ring
  have hfd : HasGradientAt (fun y : E ↦ ‖y‖ ^ 2 / 2) x x := by
    rw [hasGradientAt_iff_hasFDerivAt, ← hcongr]
    refine h1.congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      innerSL_apply_apply, InnerProductSpace.toDual_apply_apply]
    ring
  exact hfd.gradient

/-- Explicit non-degenerate 2-layer `2 × 2` intended-domain witness verifying joint satisfiability
of all hypotheses of `conflict_controlled_integration`, `conflict_controlled_integration_gcwm`, and
`compatibility_regimes` with strictly positive Bures–Wasserstein distance `d_B^2 = 32`, positive
layer geometry conflict, and non-zero task updates. -/
theorem exists_intendedDomain_witness_fin_two :
    ∃ (L : LayerMatrixSpace (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) → ℝ)
      (θPrev ΔPlain ΔGeo : LayerMatrixSpace (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2))
      (Δtasks : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (B : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (ω : Fin 2 → ℝ) (Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (Bbar : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (a d : Fin 2 → ℝ),
      (∀ l i, Δtasks l i ≠ 0) ∧
      (∀ l i, B l i = projectedGeometry (taskCovariance (Δtasks l i) 15) (Q l)) ∧
      (∀ l i, (B l i).PosDef) ∧
      (∀ l, Q l ^ 2 = 1 ∧ (Q l)ᵀ * Q l = 1) ∧
      (∀ i, 0 ≤ ω i) ∧ (∑ i : Fin 2, ω i = 1) ∧ 0 < pairWeightNorm ω ∧
      0 < buresDistSq (B 0 0) (B 0 1) ∧
      0 < layerGeometryConflict (B 0) (pairWeights ω) 1 ∧
      (∀ l, Bbar l = (36 : ℝ) • 1) ∧
      (∀ l, IsMinOn (buresFrechetFunctional (B l) ω) {M | M.PosSemidef} (Bbar l)) ∧
      (∀ l (hω0' : ∀ i, 0 ≤ ω i) (hω1' : ∑ i : Fin 2, ω i = 1)
        (hB' : ∀ i, (B l i).PosSemidef) (hi0' : 0 < ω 0) (hBi0' : (B l 0).PosDef),
        buresBarycenter hω0' hω1' hB' hi0' hBi0' = Bbar l) ∧
      LocalSmoothnessOnSegment L (θPrev + (1 / 10 : ℝ) • ΔPlain)
        (ofLayerMatrices (fun l ↦
          blendedMerge (conflictGate (1 / 4) (3 / 4) 10 (1 / 10)
            (layerGeometryConflict (B l) (pairWeights ω) 1))
            (layerMatrix ΔGeo l) (layerMatrix ΔPlain l)) - ΔPlain)
        (1 / 10) ∧
      ProjectedGeometryAdequacy L (θPrev + (1 / 10 : ℝ) • ΔPlain)
        (ofLayerMatrices (fun l ↦
          blendedMerge (conflictGate (1 / 4) (3 / 4) 10 (1 / 10)
            (layerGeometryConflict (B l) (pairWeights ω) 1))
            (layerMatrix ΔGeo l) (layerMatrix ΔPlain l)) - ΔPlain)
        B ω Bbar a ∧
      LayerMetricCurvatureBound L (θPrev + (1 / 10 : ℝ) • ΔPlain) (1 / 10)
        (ofLayerMatrices (fun l ↦
          blendedMerge (conflictGate (1 / 4) (3 / 4) 10 (1 / 10)
            (layerGeometryConflict (B l) (pairWeights ω) 1))
            (layerMatrix ΔGeo l) (layerMatrix ΔPlain l)) - ΔPlain)
        (fun l ↦ fullSpaceMetric (Q l) (Bbar l) 15) d := by
  let L : LayerMatrixSpace (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) → ℝ :=
    fun x ↦ ‖x‖ ^ 2 / 2
  let θPrev : LayerMatrixSpace (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) :=
    ofLayerMatrices fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let ΔPlain : LayerMatrixSpace (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) :=
    ofLayerMatrices fun _ ↦ Matrix.diagonal ![1, 2]
  let ΔGeo : LayerMatrixSpace (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) :=
    ofLayerMatrices fun _ ↦ Matrix.diagonal ![2, 1]
  let Δtasks : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ i ↦ if i = 0 then Matrix.diagonal ![1, 7] else Matrix.diagonal ![7, 1]
  let Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let B : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun l i ↦ projectedGeometry (taskCovariance (Δtasks l i) 15) (Q l)
  let ω : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let Bbar : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (36 : ℝ) • 1
  have hQ : ∀ l, Q l ^ 2 = 1 ∧ (Q l)ᵀ * Q l = 1 := fun l ↦ by
    simp [Q]
  have hB0_eq : ∀ l, B l 0 = Matrix.diagonal ![16, 64] := fun l ↦ by
    simp only [B, Q, projectedGeometry_def, taskCovariance_def, Matrix.transpose_one,
      Matrix.one_mul, Matrix.mul_one, Δtasks, ↓reduceIte]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hB1_eq : ∀ l, B l 1 = Matrix.diagonal ![64, 16] := fun l ↦ by
    simp only [B, Q, projectedGeometry_def, taskCovariance_def, Matrix.transpose_one,
      Matrix.one_mul, Matrix.mul_one, Δtasks, Fin.isValue, one_ne_zero, ↓reduceIte]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hB_pd : ∀ l i, (B l i).PosDef := fun l i ↦
    posDef_projectedGeometry (posDef_taskCovariance _ (by norm_num)) (hQ l).2
  have hω0 : ∀ i, 0 ≤ ω i := fun i ↦ by fin_cases i <;> norm_num [ω]
  have hω1 : ∑ i : Fin 2, ω i = 1 := by simp [ω, Fin.sum_univ_two]; norm_num
  have hZ : 0 < pairWeightNorm ω := by
    have h2 : 2 * pairWeightNorm ω = (∑ i : Fin 2, ω i) ^ 2 - ∑ i : Fin 2, ω i ^ 2 :=
      two_mul_pairWeightNorm ω
    rw [hω1] at h2
    simp [ω, Fin.sum_univ_two] at h2
    linarith
  have hdb : buresDistSq (B 0 0) (B 0 1) = 32 := by
    rw [buresDistSq_def, hB0_eq 0, hB1_eq 0, cfc_sqrt_diagonal_fin_two 16 64 (by norm_num)
      (by norm_num)]
    have hsqrt_16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt_64 : Real.sqrt 64 = 8 := by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt_16, hsqrt_64, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    have h1024 : (fun i : Fin 2 ↦ (![(4 : ℝ), 8] i * ![64, 16] i) * ![4, 8] i) =
        ![1024, 1024] := by
      ext i; fin_cases i <;> norm_num
    rw [h1024]
    rw [cfc_sqrt_diagonal_fin_two 1024 1024 (by norm_num) (by norm_num)]
    have hsqrt_1024 : Real.sqrt 1024 = 32 := by
      rw [show (1024 : ℝ) = 32 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt_1024]
    simp [Matrix.trace_diagonal, Fin.sum_univ_two]
    norm_num
  have hgc_pos : 0 < layerGeometryConflict (B 0) (pairWeights ω) 1 := by
    rw [layerGeometryConflict_def, Fin.sum_univ_two]
    have hIoi0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
    have hIoi1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
    rw [hIoi0, hIoi1, Finset.sum_singleton, Finset.sum_empty, add_zero]
    have hw01 : pairWeights ω 0 1 = 1 := by
      have hs := sum_pairWeights_eq_one hZ
      rw [Fin.sum_univ_two, hIoi0, hIoi1, Finset.sum_singleton, Finset.sum_empty, add_zero] at hs
      exact hs
    rw [hw01, one_mul, geometryConflict_def, hdb]
    have htr0 : (B 0 0).trace = 80 := by
      rw [hB0_eq 0]; simp [Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num
    have htr1 : (B 0 1).trace = 80 := by
      rw [hB1_eq 0]; simp [Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num
    rw [htr0, htr1]
    norm_num
  let g : Fin 2 → ℝ := fun l ↦ layerGeometryConflict (B l) (pairWeights ω) 1
  let α : Fin 2 → ℝ := fun l ↦ conflictGate (1 / 4) (3 / 4) 10 (1 / 10) (g l)
  let ΔMerge : LayerMatrixSpace (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) :=
    ofLayerMatrices fun l ↦ blendedMerge (α l) (layerMatrix ΔGeo l) (layerMatrix ΔPlain l)
  let θPlain : LayerMatrixSpace (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) :=
    θPrev + (1 / 10 : ℝ) • ΔPlain
  let δ := ΔMerge - ΔPlain
  have hL_diff : ∀ x : LayerMatrixSpace (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2),
      ContDiffAt ℝ 2 L x := fun x ↦ by
    have hL_eq : L = fun y ↦ (1 / 2 : ℝ) * ⟪y, y⟫_ℝ := by
      ext y; dsimp [L]; rw [real_inner_self_eq_norm_sq]; ring
    rw [hL_eq]
    exact contDiffAt_const.mul (contDiffAt_id.inner ℝ contDiffAt_id)
  have hL_grad : ∀ x : LayerMatrixSpace (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2),
      ∇ L x = x := fun x ↦ gradient_half_norm_sq x
  have hL_hess : ∀ z : LayerMatrixSpace (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2),
      ⟪δ, fderiv ℝ (∇ L) z δ⟫_ℝ = ‖δ‖ ^ 2 := fun z ↦ by
    have hgrad_eq : ∇ L = fun x ↦ x := funext hL_grad
    rw [hgrad_eq, fderiv_fun_id, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  have hBbar_eq : ∀ l (hω0' : ∀ i, 0 ≤ ω i) (hω1' : ∑ i : Fin 2, ω i = 1)
      (hB' : ∀ i, (B l i).PosSemidef) (hi0' : 0 < ω 0) (hBi0' : (B l 0).PosDef),
      buresBarycenter hω0' hω1' hB' hi0' hBi0' = Bbar l :=
    fun l hω0' hω1' hB' hi0' hBi0' ↦ by
      symm
      refine buresBarycenter_eq_of_fixedPt hω0' hω1' hB' hi0' hBi0'
        (Matrix.PosDef.one.smul (by norm_num)) ?_
      dsimp only
      rw [Fin.sum_univ_two]
      simp only [ω, Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp [Bbar]
      rw [cfc_sqrt_smul_one_fin_two 36 (by norm_num)]
      have hs36 : Real.sqrt 36 = 6 := by
        rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hs36, hB0_eq l, hB1_eq l]
      simp_rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_mul_diagonal]
      have hm0 : (fun i : Fin 2 ↦ ((6 : ℝ) * ![16, 64] i) * 6) = ![576, 2304] := by
        ext i; fin_cases i <;> norm_num
      have hm1 : (fun i : Fin 2 ↦ ((6 : ℝ) * ![64, 16] i) * 6) = ![2304, 576] := by
        ext i; fin_cases i <;> norm_num
      rw [hm0, hm1, cfc_sqrt_diagonal_fin_two 576 2304 (by norm_num) (by norm_num),
        cfc_sqrt_diagonal_fin_two 2304 576 (by norm_num) (by norm_num)]
      have hs576 : Real.sqrt 576 = 24 := by
        rw [show (576 : ℝ) = 24 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hs2304 : Real.sqrt 2304 = 48 := by
        rw [show (2304 : ℝ) = 48 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hs576, hs2304]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hBbar_min : ∀ l, IsMinOn (buresFrechetFunctional (B l) ω) {M | M.PosSemidef} (Bbar l) :=
    fun l ↦ by
      rw [← hBbar_eq l hω0 hω1 (fun i ↦ (hB_pd l i).posSemidef) (by norm_num [ω]) (hB_pd l 0)]
      exact isMinOn_buresFrechetFunctional_buresBarycenter hω0 hω1
        (fun i ↦ (hB_pd l i).posSemidef) (by norm_num [ω]) (hB_pd l 0)
  have hcm_pos : ∀ l, 0 < centerMismatch (B l) ω (Bbar l) := fun l ↦ by
    dsimp [Bbar]
    rw [centerMismatch_def, Fin.sum_univ_two, buresDistSq_def, buresDistSq_def, hB0_eq l,
      hB1_eq l, cfc_sqrt_diagonal_fin_two 16 64 (by norm_num) (by norm_num),
      cfc_sqrt_diagonal_fin_two 64 16 (by norm_num) (by norm_num)]
    have h4 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h8 : Real.sqrt 64 = 8 := by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4, h8]
    simp_rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_mul_diagonal]
    have hp0 : (fun i : Fin 2 ↦ (![(4 : ℝ), 8] i * 36) * ![4, 8] i) = ![576, 2304] := by
      ext i; fin_cases i <;> norm_num
    have hp1 : (fun i : Fin 2 ↦ (![(8 : ℝ), 4] i * 36) * ![8, 4] i) = ![2304, 576] := by
      ext i; fin_cases i <;> norm_num
    rw [hp0, hp1, cfc_sqrt_diagonal_fin_two 576 2304 (by norm_num) (by norm_num),
      cfc_sqrt_diagonal_fin_two 2304 576 (by norm_num) (by norm_num)]
    have hs576 : Real.sqrt 576 = 24 := by
      rw [show (576 : ℝ) = 24 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hs2304 : Real.sqrt 2304 = 48 := by
      rw [show (2304 : ℝ) = 48 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs576, hs2304]
    simp [ω, Matrix.trace_diagonal, Fin.sum_univ_two]
    norm_num
  let a : Fin 2 → ℝ := fun l ↦
    |((layerMatrix (∇ L θPlain) l)ᵀ * layerMatrix δ l).trace| / centerMismatch (B l) ω (Bbar l)
  let d : Fin 2 → ℝ := fun _ ↦ 1
  refine ⟨L, θPrev, ΔPlain, ΔGeo, Δtasks, B, ω, Q, Bbar, a, d, ?_, ?_, hB_pd, hQ, hω0, hω1, hZ,
    by rw [hdb]; norm_num, hgc_pos, fun _ ↦ rfl, hBbar_min, hBbar_eq, ?_, ?_, ?_⟩
  · intro l i hzero
    fin_cases i
    · have h0 := congrFun (congrFun hzero 0) 0
      simp [Δtasks] at h0
    · have h0 := congrFun (congrFun hzero 0) 0
      simp [Δtasks] at h0
  · intro l i; rfl
  · intro s _; exact hL_diff _
  · intro l
    refine ⟨div_nonneg (abs_nonneg _) (hcm_pos l).le, ?_⟩
    simp only [a]
    rw [div_mul_cancel₀ _ (hcm_pos l).ne']
  · refine ⟨fun _ ↦ zero_le_one, fun s _ ↦ ?_⟩
    rw [hL_hess (θPlain + s • ((1 / 10 : ℝ) • δ)), norm_layerMatrixSpace_eq_updateNorm,
      updateNorm_sq]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have hnorm_l : ‖layerMatrix δ l‖ ^ 2 = (layerMatrix δ l * (layerMatrix δ l)ᵀ).trace := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm]
    have hmet_l : metricNormSq (fullSpaceMetric (Q l) (Bbar l) 15) (layerMatrix δ l) =
        36 * ‖layerMatrix δ l‖ ^ 2 := by
      rw [show Q l = 1 from rfl, fullSpaceMetric_one, show Bbar l = (36 : ℝ) • 1 from rfl,
        metricNormSq_def, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul, ← hnorm_l]
    rw [show d l = 1 from rfl, one_mul, hmet_l]
    nlinarith [sq_nonneg ‖layerMatrix δ l‖]

end NonVacuityWitness

end Papers.arxiv_2605_09608

end
end
