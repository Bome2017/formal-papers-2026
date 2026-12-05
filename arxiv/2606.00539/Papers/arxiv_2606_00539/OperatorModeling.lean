module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boao Kong, Weichen Jia, Engao Zhang,
   Guohong Li, Yonghan Dong, Yao Wang, Yaoyuan Wang, Yunke Peng, Kun Yuan, "GNMR: Runtime
   Stability Control for Low-Precision Large Language Model Training", arXiv:2606.00539 (v1),
   https://arxiv.org/abs/2606.00539v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2606_00539.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Exp
import PaperLib.Optimization.FirstOrder.Smoothness

/-!
# Nest–Parallel Operator Composition, Backpropagation Adjoints, and Local Gradient Norms

This module formalizes the expected training objective, nest–parallel operator-wise composition,
sibling-operator aggregation (including Multi-Head Self-Attention, two-layer residual FFN, and
Mixture-of-Experts instantiations), Hilbert-space backpropagation identities via bounded Fréchet
derivative adjoints, and per-unit local gradient norms from Section 2 (`sec:preliminaries`) and
Appendix B (`appendix: operator-level modeling`) of Kong et al., *GNMR: Runtime Stability Control
for Low-Precision Large Language Model Training* (`arXiv:2606.00539v1`).

## Main declarations

- `Papers.arxiv_2606_00539.trainingObjective`,
  `Papers.arxiv_2606_00539.trainingObjective_mono`,
  `Papers.arxiv_2606_00539.trainingObjective_nestStack`: expected training risk
  `∫ p, ell (readout (model p.1 θ) θr) p.2 ∂𝒟` over data distribution `𝒟`, its monotonicity under
  pointwise loss dominance, and its specialization to a depth-`U` `nestStack` (Section 2,
  `eq: modeling_1`).
- `Papers.arxiv_2606_00539.nestBlock`, `Papers.arxiv_2606_00539.nestStack`: single-layer
  nest–parallel block `z₀(f₁(y; θ₁), ..., f_K(y; θ_K); θ₀, y)` and depth-`U` compositional
  operator stack `y^{[0]} = x`, `y^{[u]} = N^{[u]}(y^{[u-1]})` (Section 2, `eq: modeling_2`,
  Appendix B, `eq: modeling_3`–`eq: modeling_4`).
- `Papers.arxiv_2606_00539.rowSoftmax`, `Papers.arxiv_2606_00539.selfAttentionBlock`,
  `Papers.arxiv_2606_00539.multiHeadAttentionBlock`,
  `Papers.arxiv_2606_00539.moeBlock`, `Papers.arxiv_2606_00539.twoLayerFfnBlock`:
  row-wise matrix softmax, single-head and multi-head scaled dot-product self-attention
  (`softmax(Q Kᵀ / √d_k) V W_O + H`), gated Mixture-of-Experts (`∑ k, α_k(y) • f_k(y; θ_k)`),
  and residual two-layer FFN (`y + W₂(φ(W₁(LN(y))))`) instantiations of `nestBlock`
  (Appendix B, `eq:attention`, `eq:ffn`).
- `Papers.arxiv_2606_00539.localGradientNorm`: Hilbert-space local parameter gradient norm
  `n_b = ‖g_b‖` associated with `HasFDerivAt L_hat (innerSL ℝ g_b) θ_b` (Section 2,
  `eq:local_gradient`).
- `Papers.arxiv_2606_00539.sibling_upstream_grad`,
  `Papers.arxiv_2606_00539.sibling_param_backprop`,
  `Papers.arxiv_2606_00539.aggregator_param_backprop`,
  `Papers.arxiv_2606_00539.layer_input_backprop`,
  `Papers.arxiv_2606_00539.exists_nontrivial_nest_backprop_witness`: Fréchet-adjoint
  backpropagation identities for sibling sensitivities `z̄^{[u,k]}`, parameter gradients
  `∇_{θ^{[u,k]}} L` and `∇_{θ^{[u,0]}} L`, and layer-input gradients `ȳ^{[u-1]}` across
  `PiLp 2` Hilbert products (Appendix B).

## Source correspondence

- `main.tex` (`arXiv:2606.00539v1`): Section 2
  (`sec:preliminaries`, `eq: modeling_1`, `eq: modeling_2`, `eq:local_gradient`) and Appendix B
  (`appendix: operator-level modeling`, `eq: modeling_3`, `eq: modeling_4`, `eq:attention`,
  `eq:ffn`, and backpropagation adjoint equations lines 970–996).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_00539

open ContinuousLinearMap Finset MeasureTheory WithLp
open scoped InnerProduct Matrix RealInnerProductSpace

section NestParallelComposition

/-- Expected training objective `∫ p, ell (readout (model p.1 θ) θr) p.2 ∂𝒟` integrating the
pointwise loss `ell` of readout logits `readout (model x θ) θr` against label `y` with respect to a
data measure `𝒟` on `X × Y`. -/
noncomputable def trainingObjective {X Y Z R Θ Θr : Type*} [MeasurableSpace (X × Y)]
    (𝒟 : Measure (X × Y)) (ell : R → Y → ℝ) (readout : Z → Θr → R)
    (model : X → Θ → Z) (θ : Θ) (θr : Θr) : ℝ :=
  ∫ p, ell (readout (model p.1 θ) θr) p.2 ∂𝒟

/-- Unfolding identity for `trainingObjective`. -/
lemma trainingObjective_def {X Y Z R Θ Θr : Type*} [MeasurableSpace (X × Y)]
    (𝒟 : Measure (X × Y)) (ell : R → Y → ℝ) (readout : Z → Θr → R)
    (model : X → Θ → Z) (θ : Θ) (θr : Θr) :
    trainingObjective 𝒟 ell readout model θ θr =
      ∫ p, ell (readout (model p.1 θ) θr) p.2 ∂𝒟 := by
  rfl

/-- Monotonicity of `trainingObjective` under almost-everywhere dominance of integrable per-sample
losses on `𝒟`. -/
theorem trainingObjective_mono {X Y Z R Θ Θr : Type*} [MeasurableSpace (X × Y)]
    {𝒟 : Measure (X × Y)} {ell₁ ell₂ : R → Y → ℝ} {readout : Z → Θr → R} {model : X → Θ → Z}
    {θ : Θ} {θr : Θr}
    (hint₁ : Integrable (fun p : X × Y ↦ ell₁ (readout (model p.1 θ) θr) p.2) 𝒟)
    (hint₂ : Integrable (fun p : X × Y ↦ ell₂ (readout (model p.1 θ) θr) p.2) 𝒟)
    (hle : ∀ᵐ p ∂𝒟, ell₁ (readout (model p.1 θ) θr) p.2 ≤ ell₂ (readout (model p.1 θ) θr) p.2) :
    trainingObjective 𝒟 ell₁ readout model θ θr ≤
      trainingObjective 𝒟 ell₂ readout model θ θr := by
  rw [trainingObjective_def, trainingObjective_def]
  exact integral_mono_ae hint₁ hint₂ hle

/-- Single nest–parallel operator block `z₀((k ↦ f k y (θ k)), θ₀, y)` combining `ι`-indexed
sibling operators `f k` (with parameters `θ k`) and skip input `y` through an aggregator `z₀`
(with parameter `θ₀`). -/
noncomputable def nestBlock {Y Z₀ Θ₀ ι : Type*} {Z Θ : ι → Type*}
    (f : ∀ k : ι, Y → Θ k → Z k) (z₀ : PiLp 2 Z → Θ₀ → Y → Z₀)
    (θ₀ : Θ₀) (θ : ∀ k : ι, Θ k) (y : Y) : Z₀ :=
  z₀ (toLp 2 fun k ↦ f k y (θ k)) θ₀ y

/-- Unfolding identity for `nestBlock`. -/
lemma nestBlock_def {Y Z₀ Θ₀ ι : Type*} {Z Θ : ι → Type*}
    (f : ∀ k : ι, Y → Θ k → Z k) (z₀ : PiLp 2 Z → Θ₀ → Y → Z₀)
    (θ₀ : Θ₀) (θ : ∀ k : ι, Θ k) (y : Y) :
    nestBlock f z₀ θ₀ θ y = z₀ (toLp 2 fun k ↦ f k y (θ k)) θ₀ y := by
  rfl

/-- Depth-`U` compositional operator stack `y^{[0]} = x`, `y^{[u+1]} = block u y^{[u]}` over
homogeneous state space `Y`. -/
def nestStack {Y : Type*} (block : ℕ → Y → Y) (x : Y) : ℕ → Y
  | 0 => x
  | u + 1 => block u (nestStack block x u)

/-- Base-layer evaluation `nestStack block x 0 = x`. -/
@[simp]
lemma nestStack_zero {Y : Type*} (block : ℕ → Y → Y) (x : Y) :
    nestStack block x 0 = x := by
  rfl

/-- Layer-step recurrence `nestStack block x (u + 1) = block u (nestStack block x u)`. -/
@[simp]
lemma nestStack_succ {Y : Type*} (block : ℕ → Y → Y) (x : Y) (u : ℕ) :
    nestStack block x (u + 1) = block u (nestStack block x u) := by
  rfl

/-- Expected training objective specialized to a depth-`U` compositional `nestStack` parameterized
by layer parameter family `θ : ℕ → Ξ`. -/
theorem trainingObjective_nestStack {Y Lbl R Ξ Θr : Type*} [MeasurableSpace (Y × Lbl)]
    (𝒟 : Measure (Y × Lbl)) (ell : R → Lbl → ℝ) (readout : Y → Θr → R)
    (layer : ℕ → Ξ → Y → Y) (U : ℕ) (θ : ℕ → Ξ) (θr : Θr) :
    trainingObjective 𝒟 ell readout (fun x θ' ↦ nestStack (fun u ↦ layer u (θ' u)) x U) θ θr =
      ∫ p, ell (readout (nestStack (fun u ↦ layer u (θ u)) p.1 U) θr) p.2 ∂𝒟 := by
  rfl

/-- Row-wise softmax of a real matrix `S : Matrix m n ℝ`, normalizing each row `i` by
`∑ k : n, Real.exp (S i k)`. -/
noncomputable def rowSoftmax {m n : Type*} [Fintype n] (S : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ Real.exp (S i j) / ∑ k : n, Real.exp (S i k)

/-- Entrywise evaluation of `rowSoftmax`. -/
@[simp]
lemma rowSoftmax_apply {m n : Type*} [Fintype n] (S : Matrix m n ℝ) (i : m) (j : n) :
    rowSoftmax S i j = Real.exp (S i j) / ∑ k : n, Real.exp (S i k) := by
  rfl

/-- Every entry of `rowSoftmax S` is nonnegative. -/
theorem rowSoftmax_nonneg {m n : Type*} [Fintype n] (S : Matrix m n ℝ) (i : m) (j : n) :
    0 ≤ rowSoftmax S i j :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)

/-- For a nonempty column index type `n`, each row of `rowSoftmax S` has strictly positive
normalization denominator and sums to `1`. -/
theorem rowSoftmax_row_sum_eq_one {m n : Type*} [Fintype n] [Nonempty n]
    (S : Matrix m n ℝ) (i : m) :
    0 < (∑ k : n, Real.exp (S i k)) ∧ ∑ j : n, rowSoftmax S i j = 1 := by
  have hpos : 0 < ∑ k : n, Real.exp (S i k) :=
    Finset.sum_pos (fun k _ ↦ Real.exp_pos (S i k)) Finset.univ_nonempty
  refine ⟨hpos, ?_⟩
  simp_rw [rowSoftmax_apply]
  rw [← Finset.sum_div, div_self hpos.ne']

/-- Single-head scaled dot-product self-attention block with residual skip connection
`rowSoftmax ((1 / Real.sqrt dkScale) • (Q * Kᵀ)) * V * W_O + H` (where `Q = H * W_Q`, `K = H * W_K`,
`V = H * W_V`), realized as a 3-sibling (`Fin 3`) `nestBlock` with head dimensions `dk`
(queries/keys) and `dv` (values). -/
noncomputable def selfAttentionBlock.{u, v, w} {seq : Type v} {dm : Type w} {dk dv : Type u}
    [Fintype seq] [Fintype dm] [Fintype dk] [Fintype dv] (dkScale : ℝ)
    (W_Q W_K : Matrix dm dk ℝ) (W_V : Matrix dm dv ℝ) (W_O : Matrix dv dm ℝ)
    (H : Matrix seq dm ℝ) : Matrix seq dm ℝ :=
  nestBlock (ι := Fin 3)
    (Z := fun k ↦ match k with
      | 0 => Matrix seq dk ℝ
      | 1 => Matrix seq dk ℝ
      | 2 => Matrix seq dv ℝ)
    (Θ := fun k ↦ match k with
      | 0 => Matrix dm dk ℝ
      | 1 => Matrix dm dk ℝ
      | 2 => Matrix dm dv ℝ)
    (fun k H' W ↦ match k with
      | 0 => H' * W
      | 1 => H' * W
      | 2 => H' * W)
    (fun z W_O' H' ↦
      rowSoftmax ((1 / Real.sqrt dkScale) • (z.ofLp 0 * (z.ofLp 1)ᵀ)) * z.ofLp 2 * W_O' + H')
    W_O (fun k ↦ match k with
      | 0 => W_Q
      | 1 => W_K
      | 2 => W_V) H

/-- Evaluation of `selfAttentionBlock` yields
`rowSoftmax ((1 / Real.sqrt dkScale) • ((H * W_Q) * (H * W_K)ᵀ)) * (H * W_V) * W_O + H`. -/
@[simp]
lemma selfAttentionBlock_apply.{u, v, w} {seq : Type v} {dm : Type w} {dk dv : Type u}
    [Fintype seq] [Fintype dm] [Fintype dk] [Fintype dv] (dkScale : ℝ)
    (W_Q W_K : Matrix dm dk ℝ) (W_V : Matrix dm dv ℝ) (W_O : Matrix dv dm ℝ)
    (H : Matrix seq dm ℝ) :
    selfAttentionBlock dkScale W_Q W_K W_V W_O H =
      rowSoftmax ((1 / Real.sqrt dkScale) • ((H * W_Q) * (H * W_K)ᵀ)) * (H * W_V) * W_O + H := by
  rfl

/-- Multi-head scaled dot-product self-attention block over head index `Head`, where each sibling
head `h : Head` computes `rowSoftmax ((1 / Real.sqrt dkScale) • ((H * W_Q h) * (H * W_K h)ᵀ)) *
(H * W_V h)` and the aggregator concatenates head outputs along `Head × dv` before multiplying by
`W_O : Matrix (Head × dv) dm ℝ` and adding the residual input `H`. -/
noncomputable def multiHeadAttentionBlock {Head seq dm dk dv : Type*} [Fintype Head] [Fintype seq]
    [Fintype dm] [Fintype dk] [Fintype dv] (dkScale : ℝ)
    (W_Q W_K : Head → Matrix dm dk ℝ) (W_V : Head → Matrix dm dv ℝ)
    (W_O : Matrix (Head × dv) dm ℝ) (H : Matrix seq dm ℝ) : Matrix seq dm ℝ :=
  nestBlock (ι := Head)
    (Z := fun _ ↦ Matrix seq dv ℝ)
    (Θ := fun _ ↦ Matrix dm dk ℝ × Matrix dm dk ℝ × Matrix dm dv ℝ)
    (fun _ H' w ↦
      rowSoftmax ((1 / Real.sqrt dkScale) • ((H' * w.1) * (H' * w.2.1)ᵀ)) * (H' * w.2.2))
    (fun z W_O' H' ↦ (Matrix.of fun i (hj : Head × dv) ↦ z.ofLp hj.1 i hj.2) * W_O' + H')
    W_O (fun h ↦ (W_Q h, W_K h, W_V h)) H

/-- Evaluating `multiHeadAttentionBlock` expands the concatenated head product with `W_O` into the
sum of per-head output-projected attention matrices plus the residual input `H`. -/
theorem multiHeadAttentionBlock_eq_sum {Head seq dm dk dv : Type*} [Fintype Head] [Fintype seq]
    [Fintype dm] [Fintype dk] [Fintype dv] (dkScale : ℝ)
    (W_Q W_K : Head → Matrix dm dk ℝ) (W_V : Head → Matrix dm dv ℝ)
    (W_O : Matrix (Head × dv) dm ℝ) (H : Matrix seq dm ℝ) :
    multiHeadAttentionBlock dkScale W_Q W_K W_V W_O H =
      (∑ h : Head,
        (rowSoftmax ((1 / Real.sqrt dkScale) • ((H * W_Q h) * (H * W_K h)ᵀ)) * (H * W_V h)) *
          Matrix.of (fun j m ↦ W_O (h, j) m)) + H := by
  ext i m
  simp only [multiHeadAttentionBlock, nestBlock_def, Matrix.add_apply, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.of_apply]
  congr 1
  rw [Fintype.sum_prod_type]

/-- Gated Mixture-of-Experts (MoE) aggregation block `∑ k, α k y • f k y (θ k)` instantiated as a
special case of `nestBlock`. -/
noncomputable def moeBlock {Y ι : Type*} [Fintype ι] [AddCommMonoid Y] [Module ℝ Y]
    {Θ : ι → Type*} (f : ∀ k : ι, Y → Θ k → Y) (α : ι → Y → ℝ) (θ : ∀ k : ι, Θ k) (y : Y) : Y :=
  nestBlock (Z := fun _ ↦ Y) f (fun z _ y' ↦ ∑ k : ι, α k y' • z.ofLp k) () θ y

/-- Unfolding identity for `moeBlock`. -/
lemma moeBlock_eq_sum {Y ι : Type*} [Fintype ι] [AddCommMonoid Y] [Module ℝ Y]
    {Θ : ι → Type*} (f : ∀ k : ι, Y → Θ k → Y) (α : ι → Y → ℝ) (θ : ∀ k : ι, Θ k) (y : Y) :
    moeBlock f α θ y = ∑ k : ι, α k y • f k y (θ k) := by
  rfl

/-- Residual two-layer feed-forward network block `y + W₂ (φ (W₁ (lnorm y)))` instantiated as a
single-sibling (`Fin 1`) `nestBlock`. -/
noncomputable def twoLayerFfnBlock {Y H : Type*} [AddCommGroup Y]
    (lnorm : Y → Y) (φ : H → H) (W₁ : Y → H) (W₂ : H → Y) (y : Y) : Y :=
  nestBlock (ι := Fin 1) (Z := fun _ ↦ H) (Θ := fun _ ↦ Y → H)
    (fun _ y' w₁ ↦ φ (w₁ (lnorm y')))
    (fun z w₂ y' ↦ y' + w₂ (z.ofLp 0)) W₂ (fun _ ↦ W₁) y

/-- Evaluation of `twoLayerFfnBlock` recovers `y + W₂ (φ (W₁ (lnorm y)))`. -/
@[simp]
lemma twoLayerFfnBlock_apply {Y H : Type*} [AddCommGroup Y]
    (lnorm : Y → Y) (φ : H → H) (W₁ : Y → H) (W₂ : H → Y) (y : Y) :
    twoLayerFfnBlock lnorm φ W₁ W₂ y = y + W₂ (φ (W₁ (lnorm y))) := by
  rfl

/-- Local gradient norm `‖g‖` of a monitored unit in a seminormed parameter space. -/
noncomputable def localGradientNorm {Θ : Type*} [SeminormedAddCommGroup Θ] (g : Θ) : ℝ :=
  ‖g‖

/-- Unfolding identity for `localGradientNorm`. -/
@[simp]
lemma localGradientNorm_apply {Θ : Type*} [SeminormedAddCommGroup Θ] (g : Θ) :
    localGradientNorm g = ‖g‖ := by
  rfl

end NestParallelComposition

section BackpropagationAdjoints

/-- Continuous linear inclusion `v ↦ PiLp.single 2 k v` into the `k`-th Hilbert sibling component
of `PiLp 2 Z`. -/
noncomputable def piLpSingleCLM {ι : Type*} [DecidableEq ι] {Z : ι → Type*}
    [∀ k, NormedAddCommGroup (Z k)] [∀ k, NormedSpace ℝ (Z k)] (k : ι) :
    Z k →L[ℝ] PiLp 2 Z :=
  (PiLp.continuousLinearEquiv 2 ℝ Z).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (Pi.single k (ContinuousLinearMap.id ℝ (Z k)))

/-- Evaluating `piLpSingleCLM k v` at coordinate `j` yields `Pi.single k v j`. -/
@[simp]
lemma piLpSingleCLM_apply {ι : Type*} [DecidableEq ι] {Z : ι → Type*}
    [∀ k, NormedAddCommGroup (Z k)] [∀ k, NormedSpace ℝ (Z k)] (k j : ι) (v : Z k) :
    (piLpSingleCLM k v).ofLp j = Pi.single k v j := by
  simp only [piLpSingleCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_symm_apply,
    ContinuousLinearMap.pi_apply]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk]

/-- Core Hilbert-adjoint chain rule: if `L_up` has gradient `yBar`
(`HasFDerivAt L_up (innerSL ℝ yBar)`) and `φ` has Fréchet derivative `Dφ`, then `L_up ∘ φ` has
gradient `(Dφ†) yBar`. -/
theorem hasFDerivAt_comp_adjoint_grad {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {L_up : F → ℝ} {φ : E → F} {x : E} {yBar : F} {Dφ : E →L[ℝ] F}
    (hL : HasFDerivAt L_up (innerSL ℝ yBar) (φ x))
    (hφ : HasFDerivAt φ Dφ x) :
    HasFDerivAt (fun x' ↦ L_up (φ x')) (innerSL ℝ ((Dφ†) yBar)) x := by
  have hcomp := hL.comp x hφ
  have heq : (innerSL ℝ yBar).comp Dφ = innerSL ℝ ((Dφ†) yBar) := by
    ext v
    simp [ContinuousLinearMap.comp_apply, innerSL_apply_apply, adjoint_inner_left]
  exact heq ▸ hcomp

/-- Sibling upstream gradient routing: differentiating `L_up (z₀ z θ₀ y)` with respect to the
`k`-th sibling output around `z` routes the upstream gradient `yBar` via
`((Dz ∘L piLpSingleCLM k)†) yBar`. -/
theorem sibling_upstream_grad {Y Z₀ Θ₀ ι : Type*} [Finite ι] [DecidableEq ι]
    {Z : ι → Type*} [∀ k, NormedAddCommGroup (Z k)] [∀ k, InnerProductSpace ℝ (Z k)]
    [∀ k, CompleteSpace (Z k)] [NormedAddCommGroup Z₀] [InnerProductSpace ℝ Z₀] [CompleteSpace Z₀]
    {L_up : Z₀ → ℝ} {z₀ : PiLp 2 Z → Θ₀ → Y → Z₀} {z : PiLp 2 Z} {θ₀ : Θ₀} {y : Y}
    {yBar : Z₀} {Dz : PiLp 2 Z →L[ℝ] Z₀} (k : ι)
    (hL : HasFDerivAt L_up (innerSL ℝ yBar) (z₀ z θ₀ y))
    (hz₀ : HasFDerivAt (fun z' ↦ z₀ z' θ₀ y) Dz z) :
    HasFDerivAt (fun zk : Z k ↦ L_up (z₀ (z + piLpSingleCLM k (zk - z.ofLp k)) θ₀ y))
      (innerSL ℝ (((Dz ∘L piLpSingleCLM k)†) yBar)) (z.ofLp k) := by
  cases nonempty_fintype ι
  let ψ : Z k → PiLp 2 Z := fun zk ↦ z + piLpSingleCLM k (zk - z.ofLp k)
  have hψ0 : ψ (z.ofLp k) = z := by simp [ψ]
  have hlin : HasFDerivAt ψ (piLpSingleCLM k) (z.ofLp k) := by
    have hsub : HasFDerivAt (fun zk : Z k ↦ zk - z.ofLp k) (ContinuousLinearMap.id ℝ (Z k))
        (z.ofLp k) := (hasFDerivAt_id (z.ofLp k)).sub_const (z.ofLp k)
    have hcomp := HasFDerivAt.comp (g := piLpSingleCLM (Z := Z) k)
      (f := fun zk : Z k ↦ zk - z.ofLp k) (z.ofLp k) (piLpSingleCLM (Z := Z) k).hasFDerivAt hsub
    simpa [ψ, Function.comp_def, ContinuousLinearMap.comp_id] using hcomp.const_add z
  have hz₀_ψ : HasFDerivAt (fun z' ↦ z₀ z' θ₀ y) Dz (ψ (z.ofLp k)) := hψ0.symm ▸ hz₀
  have hφ : HasFDerivAt (fun zk : Z k ↦ z₀ (ψ zk) θ₀ y) (Dz ∘L piLpSingleCLM k) (z.ofLp k) := by
    have hcomp := HasFDerivAt.comp (g := fun z' ↦ z₀ z' θ₀ y) (f := ψ)
      (z.ofLp k) hz₀_ψ hlin
    simpa [Function.comp_def] using hcomp
  have hL_ψ : HasFDerivAt L_up (innerSL ℝ yBar) (z₀ (ψ (z.ofLp k)) θ₀ y) := hψ0.symm ▸ hL
  exact hasFDerivAt_comp_adjoint_grad hL_ψ hφ

private lemma hasFDerivAt_toLp_siblings {X ι : Type*} [Finite ι] [NormedAddCommGroup X]
    [NormedSpace ℝ X] {Z : ι → Type*} [∀ k, NormedAddCommGroup (Z k)]
    [∀ k, NormedSpace ℝ (Z k)] {g : ∀ k : ι, X → Z k} {Dg : ∀ k : ι, X →L[ℝ] Z k} {x : X}
    (hg : ∀ k : ι, HasFDerivAt (g k) (Dg k) x) :
    HasFDerivAt (fun x' ↦ (toLp 2 fun k ↦ g k x' : PiLp 2 Z))
      ((PiLp.continuousLinearEquiv 2 ℝ Z).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi Dg) x := by
  cases nonempty_fintype ι
  let eL := (PiLp.continuousLinearEquiv 2 ℝ Z).symm.toContinuousLinearMap
  have hpi : HasFDerivAt (fun x' k ↦ g k x') (ContinuousLinearMap.pi Dg) x :=
    hasFDerivAt_pi.mpr hg
  have hcomp := HasFDerivAt.comp (g := eL) (f := fun x' k ↦ g k x') x eL.hasFDerivAt hpi
  simpa [eL, Function.comp_def] using hcomp

private lemma adjoint_toLp_pi_eq_sum {X Z₀ ι : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {Z : ι → Type*} [∀ k, NormedAddCommGroup (Z k)] [∀ k, InnerProductSpace ℝ (Z k)]
    [∀ k, CompleteSpace (Z k)] [NormedAddCommGroup Z₀] [InnerProductSpace ℝ Z₀] [CompleteSpace Z₀]
    (Dg : ∀ k : ι, X →L[ℝ] Z k) (Dz : PiLp 2 Z →L[ℝ] Z₀) (yBar : Z₀) :
    (((Dz ∘L ((PiLp.continuousLinearEquiv 2 ℝ Z).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi Dg))†) yBar) =
      ∑ k : ι, ((Dg k)†) (((Dz ∘L piLpSingleCLM k)†) yBar) := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [adjoint_inner_left, sum_inner]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply]
  have hdecomp : toLp 2 ((ContinuousLinearMap.pi Dg) v) =
      ∑ k : ι, piLpSingleCLM k (Dg k v) := by
    ext j
    simp
  rw [hdecomp, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [adjoint_inner_left, adjoint_inner_left, ContinuousLinearMap.comp_apply]

/-- Sibling parameter backpropagation: holding all other parameters and `y` fixed, differentiating
`L_up (nestBlock f z₀ θ₀ θ y)` with respect to `θ k` produces
`(Dθk†) (((Dz ∘L piLpSingleCLM k)†) yBar)`. -/
theorem sibling_param_backprop {Y Z₀ Θ₀ ι : Type*} [Finite ι] [DecidableEq ι]
    {Z Θ : ι → Type*} [∀ j, NormedAddCommGroup (Z j)] [∀ j, InnerProductSpace ℝ (Z j)]
    [∀ j, CompleteSpace (Z j)] [∀ j, NormedAddCommGroup (Θ j)] [∀ j, InnerProductSpace ℝ (Θ j)]
    [∀ j, CompleteSpace (Θ j)] [NormedAddCommGroup Z₀] [InnerProductSpace ℝ Z₀] [CompleteSpace Z₀]
    {L_up : Z₀ → ℝ} {f : ∀ j : ι, Y → Θ j → Z j} {z₀ : PiLp 2 Z → Θ₀ → Y → Z₀}
    {θ₀ : Θ₀} {θ : ∀ j : ι, Θ j} {y : Y} {yBar : Z₀} {Dz : PiLp 2 Z →L[ℝ] Z₀} (k : ι)
    {Dθk : Θ k →L[ℝ] Z k}
    (hL : HasFDerivAt L_up (innerSL ℝ yBar) (nestBlock f z₀ θ₀ θ y))
    (hz₀ : HasFDerivAt (fun z' ↦ z₀ z' θ₀ y) Dz (toLp 2 fun j ↦ f j y (θ j)))
    (hf : HasFDerivAt (fun t : Θ k ↦ f k y t) Dθk (θ k)) :
    HasFDerivAt (fun t : Θ k ↦ L_up (nestBlock f z₀ θ₀ (Function.update θ k t) y))
      (innerSL ℝ ((Dθk†) (((Dz ∘L piLpSingleCLM k)†) yBar))) (θ k) := by
  cases nonempty_fintype ι
  let zBase : PiLp 2 Z := toLp 2 fun j ↦ f j y (θ j)
  have hupd_eq : ∀ t : Θ k,
      (toLp 2 fun j ↦ f j y (Function.update θ k t j) : PiLp 2 Z) =
        zBase + piLpSingleCLM k (f k y t - zBase.ofLp k) := by
    intro t
    ext j
    by_cases hjk : j = k
    · subst hjk; simp [zBase]
    · simp [zBase, hjk]
  have hsub := sibling_upstream_grad (z := zBase) k hL hz₀
  have hcomp := hasFDerivAt_comp_adjoint_grad
    (φ := fun t : Θ k ↦ f k y t) (x := θ k)
    (L_up := fun zk : Z k ↦ L_up (z₀ (zBase + piLpSingleCLM k (zk - zBase.ofLp k)) θ₀ y))
    hsub hf
  simpa only [nestBlock_def, hupd_eq] using hcomp

/-- Aggregator parameter backpropagation: differentiating `L_up (nestBlock f z₀ θ₀' θ y)` with
respect to `θ₀'` yields `(Dθ₀†) yBar`. -/
theorem aggregator_param_backprop {Y Z₀ Θ₀ ι : Type*} {Z Θ : ι → Type*}
    [NormedAddCommGroup Θ₀] [InnerProductSpace ℝ Θ₀] [CompleteSpace Θ₀]
    [NormedAddCommGroup Z₀] [InnerProductSpace ℝ Z₀] [CompleteSpace Z₀]
    {L_up : Z₀ → ℝ} {f : ∀ k : ι, Y → Θ k → Z k} {z₀ : PiLp 2 Z → Θ₀ → Y → Z₀}
    {θ₀ : Θ₀} {θ : ∀ k : ι, Θ k} {y : Y} {yBar : Z₀} {Dθ₀ : Θ₀ →L[ℝ] Z₀}
    (hL : HasFDerivAt L_up (innerSL ℝ yBar) (nestBlock f z₀ θ₀ θ y))
    (hz₀ : HasFDerivAt (fun θ₀' ↦ z₀ (toLp 2 fun k ↦ f k y (θ k)) θ₀' y) Dθ₀ θ₀) :
    HasFDerivAt (fun θ₀' ↦ L_up (nestBlock f z₀ θ₀' θ y))
      (innerSL ℝ ((Dθ₀†) yBar)) θ₀ :=
  hasFDerivAt_comp_adjoint_grad hL hz₀

/-- Layer-input backpropagation: when `(z, y') ↦ z₀ z θ₀ y'` is jointly differentiable on
`PiLp 2 Z × Y` with partial derivatives `Dz` and `Dy`, the input gradient of
`L_up (nestBlock f z₀ θ₀ θ y')` equals the sum of routed sibling input adjoints plus the
skip/aggregator input adjoint. -/
theorem layer_input_backprop {Y Z₀ Θ₀ ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z Θ : ι → Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [∀ k, NormedAddCommGroup (Z k)] [∀ k, InnerProductSpace ℝ (Z k)] [∀ k, CompleteSpace (Z k)]
    [NormedAddCommGroup Z₀] [InnerProductSpace ℝ Z₀] [CompleteSpace Z₀]
    {L_up : Z₀ → ℝ} {f : ∀ k : ι, Y → Θ k → Z k} {z₀ : PiLp 2 Z → Θ₀ → Y → Z₀}
    {θ₀ : Θ₀} {θ : ∀ k : ι, Θ k} {y : Y} {yBar : Z₀}
    {Dz : PiLp 2 Z →L[ℝ] Z₀} {Dy : Y →L[ℝ] Z₀} {Df : ∀ k : ι, Y →L[ℝ] Z k}
    (hL : HasFDerivAt L_up (innerSL ℝ yBar) (nestBlock f z₀ θ₀ θ y))
    (hz₀ : HasFDerivAt (fun p : PiLp 2 Z × Y ↦ z₀ p.1 θ₀ p.2)
      (Dz.coprod Dy) (toLp 2 fun k ↦ f k y (θ k), y))
    (hf : ∀ k : ι, HasFDerivAt (fun y' ↦ f k y' (θ k)) (Df k) y) :
    HasFDerivAt (fun y' ↦ L_up (nestBlock f z₀ θ₀ θ y'))
      (innerSL ℝ ((∑ k : ι, ((Df k)†) (((Dz ∘L piLpSingleCLM k)†) yBar)) + (Dy†) yBar)) y := by
  let Dsib : Y →L[ℝ] PiLp 2 Z :=
    (PiLp.continuousLinearEquiv 2 ℝ Z).symm.toContinuousLinearMap ∘L ContinuousLinearMap.pi Df
  let pairMap : Y → PiLp 2 Z × Y := fun y' ↦ (toLp 2 fun k ↦ f k y' (θ k), y')
  have hsib : HasFDerivAt (fun y' ↦ (toLp 2 fun k ↦ f k y' (θ k) : PiLp 2 Z)) Dsib y :=
    hasFDerivAt_toLp_siblings hf
  have hpair : HasFDerivAt pairMap (Dsib.prod (ContinuousLinearMap.id ℝ Y)) y :=
    hsib.prodMk (hasFDerivAt_id y)
  have hblock : HasFDerivAt (fun y' ↦ nestBlock f z₀ θ₀ θ y') (Dz ∘L Dsib + Dy) y := by
    have hcomp := HasFDerivAt.comp (g := fun p : PiLp 2 Z × Y ↦ z₀ p.1 θ₀ p.2)
      (f := pairMap) y hz₀ hpair
    have heq : (Dz.coprod Dy) ∘L (Dsib.prod (ContinuousLinearMap.id ℝ Y)) = Dz ∘L Dsib + Dy := by
      ext v; simp [ContinuousLinearMap.coprod_apply]
    simpa [nestBlock_def, pairMap, Function.comp_def, heq] using hcomp
  have hadj := hasFDerivAt_comp_adjoint_grad hL hblock
  have hgrad_eq : ((Dz ∘L Dsib + Dy)†) yBar =
      (∑ k : ι, ((Df k)†) (((Dz ∘L piLpSingleCLM k)†) yBar)) + (Dy†) yBar := by
    rw [map_add, add_apply, adjoint_toLp_pi_eq_sum]
  exact hgrad_eq ▸ hadj

/-- Concrete non-vacuity witness with two sibling operators (`Fin 2`) and residual skip connection
simultaneously inhabiting `sibling_param_backprop`, `aggregator_param_backprop`, and
`layer_input_backprop` with strictly positive `localGradientNorm`. -/
theorem exists_nontrivial_nest_backprop_witness :
    ∃ (L_up : ℝ → ℝ)
      (f : ∀ _ : Fin 2, ℝ → ℝ → ℝ)
      (z₀ : PiLp 2 (fun _ : Fin 2 ↦ ℝ) → ℝ → ℝ → ℝ)
      (θ₀ y yBar : ℝ) (θ : Fin 2 → ℝ)
      (gParam₀ gAgg gInput : ℝ),
      HasFDerivAt L_up (innerSL ℝ yBar) (nestBlock f z₀ θ₀ θ y) ∧
      HasFDerivAt (fun t ↦ L_up (nestBlock f z₀ θ₀ (Function.update θ 0 t) y))
        (innerSL ℝ gParam₀) (θ 0) ∧
      HasFDerivAt (fun θ₀' ↦ L_up (nestBlock f z₀ θ₀' θ y))
        (innerSL ℝ gAgg) θ₀ ∧
      HasFDerivAt (fun y' ↦ L_up (nestBlock f z₀ θ₀ θ y'))
        (innerSL ℝ gInput) y ∧
      0 < localGradientNorm gParam₀ ∧
      0 < localGradientNorm gAgg ∧
      0 < localGradientNorm gInput := by
  let L_up : ℝ → ℝ := fun z ↦ z ^ 2 / 2
  let f : ∀ _ : Fin 2, ℝ → ℝ → ℝ := fun _ y' t ↦ y' + t
  let Dz : PiLp 2 (fun _ : Fin 2 ↦ ℝ) →L[ℝ] ℝ :=
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 + PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  let z₀ : PiLp 2 (fun _ : Fin 2 ↦ ℝ) → ℝ → ℝ → ℝ := fun z θ₀' y' ↦ Dz z + θ₀' + y'
  let θ₀ : ℝ := 1
  let y : ℝ := 1
  let θ : Fin 2 → ℝ := ![1, 2]
  have hval : nestBlock f z₀ θ₀ θ y = 7 := by
    simp [nestBlock_def, z₀, Dz, f, θ₀, y, θ]
    norm_num
  have hL : HasFDerivAt L_up (innerSL ℝ (7 : ℝ)) (nestBlock f z₀ θ₀ θ y) := by
    rw [hval]
    have hd := TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (7 : ℝ)
    simpa [L_up, Real.norm_eq_abs, sq_abs] using hd
  have hz_only : HasFDerivAt (fun z' ↦ z₀ z' θ₀ y) Dz (toLp 2 fun j ↦ f j y (θ j)) := by
    have h1 := Dz.hasFDerivAt (x := (toLp 2 fun j ↦ f j y (θ j)))
    exact (h1.add_const θ₀).add_const y
  have hf0 : HasFDerivAt (fun t : ℝ ↦ f 0 y t) (ContinuousLinearMap.id ℝ ℝ) (θ 0) :=
    (hasFDerivAt_id (θ 0)).const_add y
  have hparam := sibling_param_backprop (k := (0 : Fin 2)) hL hz_only hf0
  have hz_agg : HasFDerivAt (fun θ₀' ↦ z₀ (toLp 2 fun k ↦ f k y (θ k)) θ₀' y)
      (ContinuousLinearMap.id ℝ ℝ) θ₀ :=
    ((hasFDerivAt_id θ₀).const_add (Dz (toLp 2 fun k ↦ f k y (θ k)))).add_const y
  have hagg := aggregator_param_backprop hL hz_agg
  have hjoint : HasFDerivAt (fun p : PiLp 2 (fun _ : Fin 2 ↦ ℝ) × ℝ ↦ z₀ p.1 θ₀ p.2)
      (Dz.coprod (ContinuousLinearMap.id ℝ ℝ)) (toLp 2 fun k ↦ f k y (θ k), y) := by
    let A : (PiLp 2 (fun _ : Fin 2 ↦ ℝ) × ℝ) →L[ℝ] ℝ := Dz.coprod (ContinuousLinearMap.id ℝ ℝ)
    have hA : HasFDerivAt (fun p : PiLp 2 (fun _ : Fin 2 ↦ ℝ) × ℝ ↦ A p + θ₀) A
        (toLp 2 fun k ↦ f k y (θ k), y) := A.hasFDerivAt.add_const θ₀
    have hfun : (fun p : PiLp 2 (fun _ : Fin 2 ↦ ℝ) × ℝ ↦ z₀ p.1 θ₀ p.2) =
        fun p ↦ A p + θ₀ := by
      ext p
      simp only [z₀, A, ContinuousLinearMap.coprod_apply, ContinuousLinearMap.id_apply]
      ring
    exact hfun ▸ hA
  have hfy : ∀ k : Fin 2, HasFDerivAt (fun y' : ℝ ↦ f k y' (θ k)) (ContinuousLinearMap.id ℝ ℝ) y :=
    fun k ↦ (hasFDerivAt_id y).add_const (θ k)
  have hinp := layer_input_backprop hL hjoint hfy
  refine ⟨L_up, f, z₀, θ₀, y, 7, θ, _, _, _, hL, hparam, hagg, hinp, ?_, ?_, ?_⟩
  · rw [localGradientNorm_apply]
    have hinner : ⟪((ContinuousLinearMap.id ℝ ℝ)†) (((Dz ∘L piLpSingleCLM 0)†) (7 : ℝ)), (1 : ℝ)⟫ =
        7 := by
      rw [adjoint_inner_left, adjoint_inner_left]
      simp [Dz, piLpSingleCLM_apply]
    have hne : ((ContinuousLinearMap.id ℝ ℝ)†) (((Dz ∘L piLpSingleCLM 0)†) (7 : ℝ)) ≠ 0 := by
      intro h0; rw [h0, inner_zero_left] at hinner; norm_num at hinner
    exact norm_pos_iff.mpr hne
  · rw [localGradientNorm_apply]
    have hinner : ⟪((ContinuousLinearMap.id ℝ ℝ)†) (7 : ℝ), (1 : ℝ)⟫ = 7 := by
      rw [adjoint_inner_left]; simp
    have hne : ((ContinuousLinearMap.id ℝ ℝ)†) (7 : ℝ) ≠ 0 := by
      intro h0; rw [h0, inner_zero_left] at hinner; norm_num at hinner
    exact norm_pos_iff.mpr hne
  · rw [localGradientNorm_apply]
    have hinner :
        ⟪(∑ k : Fin 2, ((ContinuousLinearMap.id ℝ ℝ)†) (((Dz ∘L piLpSingleCLM k)†) (7 : ℝ))) +
            ((ContinuousLinearMap.id ℝ ℝ)†) (7 : ℝ), (1 : ℝ)⟫ = 21 := by
      rw [inner_add_left, Fin.sum_univ_two, inner_add_left,
        adjoint_inner_left, adjoint_inner_left, adjoint_inner_left, adjoint_inner_left,
        adjoint_inner_left]
      simp [Dz, piLpSingleCLM_apply]
      norm_num
    have hne :
        (∑ k : Fin 2, ((ContinuousLinearMap.id ℝ ℝ)†) (((Dz ∘L piLpSingleCLM k)†) (7 : ℝ))) +
            ((ContinuousLinearMap.id ℝ ℝ)†) (7 : ℝ) ≠ 0 := by
      intro h0; rw [h0, inner_zero_left] at hinner; norm_num at hinner
    exact norm_pos_iff.mpr hne

end BackpropagationAdjoints

end Papers.arxiv_2606_00539
