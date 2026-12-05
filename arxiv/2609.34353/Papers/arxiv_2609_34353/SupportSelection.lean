module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hu Xu, Chun Li, Siyuan Qiu, Zeyan Li,
   Jianfeng Xu, "SemRD-V2X: Closure-Guided Communication with Bounded Inference for Cooperative
   Perception", arXiv:2609.34353 (v1), https://arxiv.org/abs/2609.34353. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Prod

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Pointwise Importance Scorer, Gumbel-Threshold Relaxation, and Exact-Budget Top-$k$ Support

This module formalizes the BEV spatial support selection mechanism of SemRD-V2X:

1. **Pointwise two-layer MLP scorer (`PointwiseScorerMLP`)**: concatenates the $C$-channel BEV
   feature vector $\mathbf{F}_i(:, h, w)$ with $5$ spatial metadata features and applies a
   128-hidden-unit ReLU MLP (`NeuralNetwork.AffineLayer`) to produce spatial importance scores
   $\alpha_i \in \mathbb{R}^{H \times W}$.
2. **Differentiable Gumbel-threshold relaxation (`kthScore`, `gumbelSoftMask`)**: perturbs scores
   $\boldsymbol{\beta}_i = \alpha_i + \mathbf{g}_i$, extracts the $k$-th largest noisy score
   $\kappa_i^{\mathrm{tr}} = \mathrm{kth}(\boldsymbol{\beta}_i, k)$, and evaluates
   $\mathbf{S}_i(h, w) = \sigma((\boldsymbol{\beta}_i(h, w) - \kappa_i^{\mathrm{tr}}) / \tau)
   \in (0, 1)$, proving threshold separation at $1/2$ for $\tau > 0$.
3. **Exact-budget inference-time Top-$k$ support (`spatialBudget`, `topKSupport`, `hardMask`,
   `activeMask`)**: for $k = \max\{1, \lfloor \rho H W \rfloor\} \le H W$, proves exact support
   cardinality $|\widehat{A}_i(\rho)| = k$, binary mask sum
   $\sum_{h,w} \mathbf{M}_i^\rho(h, w) = k$, and Top-$k$ score dominance over unselected positions.

## Main declarations

- `Papers.«arxiv-2609.34353».BEVFeature`, `Papers.«arxiv-2609.34353».SpatialMask`
- `Papers.«arxiv-2609.34353».relu`, `Papers.«arxiv-2609.34353».PointwiseScorerMLP`,
  `Papers.«arxiv-2609.34353».PointwiseScorerMLP.evalVector`,
  `Papers.«arxiv-2609.34353».PointwiseScorerMLP.scoreMap`,
  `Papers.«arxiv-2609.34353».PointwiseScorerMLP.toANN`
- `Papers.«arxiv-2609.34353».spatialBudget`, `Papers.«arxiv-2609.34353».one_le_spatialBudget`,
  `Papers.«arxiv-2609.34353».spatialBudget_le`
- `Papers.«arxiv-2609.34353».flatGrid`, `Papers.«arxiv-2609.34353».topKSupport`,
  `Papers.«arxiv-2609.34353».card_topKSupport`,
  `Papers.«arxiv-2609.34353».card_topKSupport_spatialBudget`,
  `Papers.«arxiv-2609.34353».topKSupport_ge_of_notMem`
- `Papers.«arxiv-2609.34353».hardMask`, `Papers.«arxiv-2609.34353».hardMask_isBinary`,
  `Papers.«arxiv-2609.34353».sum_hardMask`
- `Papers.«arxiv-2609.34353».kthScore`, `Papers.«arxiv-2609.34353».gumbelSoftMask`,
  `Papers.«arxiv-2609.34353».gumbelSoftMask_pos`,
  `Papers.«arxiv-2609.34353».gumbelSoftMask_lt_one`,
  `Papers.«arxiv-2609.34353».gumbelSoftMask_ge_half_of_mem_topK`,
  `Papers.«arxiv-2609.34353».gumbelSoftMask_le_half_of_notMem_topK`
- `Papers.«arxiv-2609.34353».ExecMode`, `Papers.«arxiv-2609.34353».activeMask`

## Source correspondence

In `paper.tex` (`arXiv:2609.34353v1`, Sections 3.2–3.3):
- `\label{eq:method_constraints}` (exact support budget $|\widehat{A}_i| = k$): `spatialBudget`,
  `card_topKSupport`, `card_topKSupport_spatialBudget`, `sum_hardMask`.
- `\label{eq:method_score}`: `relu`, `PointwiseScorerMLP`, `PointwiseScorerMLP.evalVector`,
  `PointwiseScorerMLP.scoreMap`.
- `\label{eq:method_soft_mask}`: `kthScore`, `gumbelSoftMask`, `gumbelSoftMask_pos`,
  `gumbelSoftMask_lt_one`, `gumbelSoftMask_ge_half_of_mem_topK`,
  `gumbelSoftMask_le_half_of_notMem_topK`.
- `\label{eq:method_hard_mask}`: `topKSupport`, `hardMask`, `hardMask_isBinary`,
  `topKSupport_ge_of_notMem`.
- `\label{eq:method_active_mask}`: `ExecMode`, `activeMask`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2609_34353

section TensorsAndScorer

/-- Bird's-Eye-View (BEV) feature tensor $\mathbf{F} \in \mathbb{R}^{C \times H \times W}$. -/
abbrev BEVFeature (C H W : ℕ) : Type := Fin C → Fin H → Fin W → ℝ

/-- Two-dimensional BEV spatial map $\mathbf{M} \in \mathbb{R}^{H \times W}$. -/
abbrev SpatialMask (H W : ℕ) : Type := Fin H → Fin W → ℝ

/-- Rectified Linear Unit activation $\mathrm{ReLU}(x) = \max(0, x)$. -/
def relu (x : ℝ) : ℝ := max 0 x

/-- Definitional unfolding of `relu`. -/
lemma relu_def (x : ℝ) : relu x = max 0 x := rfl

lemma relu_nonneg (x : ℝ) : 0 ≤ relu x := le_max_left 0 x

lemma relu_of_nonneg {x : ℝ} (hx : 0 ≤ x) : relu x = x := max_eq_right hx

lemma relu_of_nonpos {x : ℝ} (hx : x ≤ 0) : relu x = 0 := max_eq_left hx

/-- `relu` is continuous on `ℝ`. -/
theorem continuous_relu : Continuous relu := by
  unfold relu
  fun_prop

/-- Two-layer pointwise MLP importance scorer with `128` hidden units mapping concatenated
`(C + 5)`-dimensional per-position features and metadata to a scalar importance score. -/
@[ext]
structure PointwiseScorerMLP (C : ℕ) where
  /-- First affine layer from `C + 5` concatenated inputs to `128` hidden units. -/
  layer1 : NeuralNetwork.AffineLayer (C + 5) 128
  /-- Output affine layer from `128` hidden units to a scalar score. -/
  layer2 : NeuralNetwork.AffineLayer 128 1

namespace PointwiseScorerMLP

/-- Per-position forward pass of `PointwiseScorerMLP` on feature vector `feat : Fin C → ℝ` and
metadata vector `metaVec : Fin 5 → ℝ`. -/
def evalVector {C : ℕ} (mlp : PointwiseScorerMLP C) (feat : Fin C → ℝ)
    (metaVec : Fin 5 → ℝ) : ℝ :=
  mlp.layer2.eval
    (NeuralNetwork.multidimAct relu (mlp.layer1.eval (Fin.append feat metaVec))) 0

/-- Definitional unfolding of `PointwiseScorerMLP.evalVector`. -/
lemma evalVector_def {C : ℕ} (mlp : PointwiseScorerMLP C) (feat : Fin C → ℝ)
    (metaVec : Fin 5 → ℝ) :
    evalVector mlp feat metaVec =
      mlp.layer2.eval
        (NeuralNetwork.multidimAct relu (mlp.layer1.eval (Fin.append feat metaVec))) 0 :=
  rfl

/-- Spatial score map $\alpha_i(h, w) = f_{\mathrm{score}}([\mathbf{F}_i(:, h, w),
\mathbf{m}_i(h, w)]) \in \mathbb{R}^{H \times W}$. -/
def scoreMap {C H W : ℕ} (mlp : PointwiseScorerMLP C) (F : BEVFeature C H W)
    (metaMap : Fin H → Fin W → Fin 5 → ℝ) : SpatialMask H W :=
  fun h w ↦ mlp.evalVector (fun c ↦ F c h w) (metaMap h w)

/-- Definitional unfolding of `PointwiseScorerMLP.scoreMap`. -/
lemma scoreMap_def {C H W : ℕ} (mlp : PointwiseScorerMLP C) (F : BEVFeature C H W)
    (metaMap : Fin H → Fin W → Fin 5 → ℝ) :
    scoreMap mlp F metaMap = fun h w ↦ mlp.evalVector (fun c ↦ F c h w) (metaMap h w) := rfl

/-- Embed `PointwiseScorerMLP C` as a two-layer `NeuralNetwork.ANN` with input dimension `C + 5`,
hidden width `128`, and output dimension `1`. -/
def toANN {C : ℕ} (mlp : PointwiseScorerMLP C) : NeuralNetwork.ANN where
  inDim := C + 5
  outDim := 1
  chain := NeuralNetwork.ANNChain.cons mlp.layer1 (NeuralNetwork.ANNChain.single mlp.layer2)

@[simp]
lemma toANN_length {C : ℕ} (mlp : PointwiseScorerMLP C) : mlp.toANN.length = 2 := rfl

@[simp]
lemma toANN_dims {C : ℕ} (mlp : PointwiseScorerMLP C) : mlp.toANN.dims = [C + 5, 128, 1] := rfl

/-- The embedded `ANN` of `PointwiseScorerMLP C` has strictly positive layer dimensions. -/
theorem toANN_hasPosDims {C : ℕ} (mlp : PointwiseScorerMLP C) : mlp.toANN.HasPosDims := by
  rw [NeuralNetwork.ANN.hasPosDims_def]
  simp [toANN]

/-- Realization of `mlp.toANN` with `relu` agrees with `mlp.evalVector`. -/
theorem toANN_realize_eq {C : ℕ} (mlp : PointwiseScorerMLP C) (feat : Fin C → ℝ)
    (metaVec : Fin 5 → ℝ) :
    mlp.toANN.realize relu (Fin.append feat metaVec) ⟨0, Nat.zero_lt_one⟩ =
      mlp.evalVector feat metaVec := rfl

/-- `PointwiseScorerMLP.evalVector` is jointly continuous in feature and metadata vectors. -/
theorem continuous_evalVector {C : ℕ} (mlp : PointwiseScorerMLP C) :
    Continuous (fun p : (Fin C → ℝ) × (Fin 5 → ℝ) ↦ mlp.evalVector p.1 p.2) := by
  have happ : Continuous (fun p : (Fin C → ℝ) × (Fin 5 → ℝ) ↦ Fin.append p.1 p.2) := by
    refine continuous_pi fun i ↦ ?_
    refine Fin.addCases
      (motive := fun idx ↦
        Continuous (fun p : (Fin C → ℝ) × (Fin 5 → ℝ) ↦ Fin.append p.1 p.2 idx))
      (fun c ↦ ?_) (fun m ↦ ?_) i
    · simp only [Fin.append_left]
      exact (continuous_apply c).comp continuous_fst
    · simp only [Fin.append_right]
      exact (continuous_apply m).comp continuous_snd
  exact (continuous_apply 0).comp
    (mlp.layer2.continuous_eval.comp
      ((NeuralNetwork.continuous_multidimAct continuous_relu).comp
        (mlp.layer1.continuous_eval.comp happ)))

end PointwiseScorerMLP

end TensorsAndScorer

section SupportBudgetAndTopK

/-- Exact spatial transmission budget $k = \max\{1, \lfloor \rho H W \rfloor\}$. -/
def spatialBudget (ρ : ℝ) (H W : ℕ) : ℕ :=
  max 1 ⌊ρ * ((H * W : ℕ) : ℝ)⌋₊

/-- Definitional unfolding of `spatialBudget`. -/
lemma spatialBudget_def (ρ : ℝ) (H W : ℕ) :
    spatialBudget ρ H W = max 1 ⌊ρ * ((H * W : ℕ) : ℝ)⌋₊ := rfl

/-- The spatial budget is always at least `1`. -/
theorem one_le_spatialBudget (ρ : ℝ) (H W : ℕ) : 1 ≤ spatialBudget ρ H W :=
  le_max_left 1 _

/-- The spatial budget is always strictly positive. -/
theorem spatialBudget_pos (ρ : ℝ) (H W : ℕ) : 0 < spatialBudget ρ H W :=
  one_le_spatialBudget ρ H W

/-- Whenever `1 ≤ H * W` and `ρ ≤ 1`, the spatial budget does not exceed `H * W`. -/
theorem spatialBudget_le {ρ : ℝ} {H W : ℕ} (hHW : 1 ≤ H * W) (hρ : ρ ≤ 1) :
    spatialBudget ρ H W ≤ H * W := by
  rw [spatialBudget_def, max_le_iff]
  refine ⟨hHW, Nat.floor_le_of_le ?_⟩
  have hcast_nn : (0 : ℝ) ≤ ((H * W : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Flatten a 2-D spatial map `α : SpatialMask H W` into a `Fin (H * W)`-indexed tuple via
`finProdFinEquiv`. -/
def flatGrid {H W : ℕ} (α : SpatialMask H W) : Fin (H * W) → ℝ :=
  fun idx ↦
    let p := finProdFinEquiv.symm idx
    α p.1 p.2

/-- Definitional unfolding of `flatGrid`. -/
lemma flatGrid_def {H W : ℕ} (α : SpatialMask H W) (idx : Fin (H * W)) :
    flatGrid α idx = α (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := rfl

@[simp, grind =]
lemma flatGrid_finProdFinEquiv {H W : ℕ} (α : SpatialMask H W) (h : Fin H) (w : Fin W) :
    flatGrid α (finProdFinEquiv (h, w)) = α h w := by
  simp [flatGrid_def]

/-- Exact-budget Top-$k$ spatial support $\widehat{A}_i(\rho) = \mathrm{TopK}(\alpha_i, k)$
constructed via the canonical stable descending permutation `Tuple.sortDesc`. -/
def topKSupport {H W : ℕ} (α : SpatialMask H W) (k : ℕ) : Finset (Fin H × Fin W) :=
  (Finset.univ.filter (fun j : Fin (H * W) ↦ j.1 < k)).image
    (fun j ↦ finProdFinEquiv.symm (Tuple.sortDesc (flatGrid α) j))

/-- Definitional unfolding of `topKSupport`. -/
lemma topKSupport_def {H W : ℕ} (α : SpatialMask H W) (k : ℕ) :
    topKSupport α k =
      (Finset.univ.filter (fun j : Fin (H * W) ↦ j.1 < k)).image
        (fun j ↦ finProdFinEquiv.symm (Tuple.sortDesc (flatGrid α) j)) := rfl

/-- For every `k ≤ H * W`, `topKSupport α k` has cardinality exactly `k`. -/
theorem card_topKSupport {H W : ℕ} (α : SpatialMask H W) {k : ℕ} (hk : k ≤ H * W) :
    (topKSupport α k).card = k := by
  rw [topKSupport_def, Finset.card_image_of_injective _
    (fun j₁ j₂ h ↦
      (Tuple.sortDesc (flatGrid α)).injective (finProdFinEquiv.symm.injective h))]
  have hfilter : Finset.univ.filter (fun j : Fin (H * W) ↦ j.1 < k) =
      Finset.univ.map ⟨Fin.castLE hk, Fin.castLE_injective hk⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    refine ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, ?_⟩
    rintro ⟨i, rfl⟩
    exact i.2
  rw [hfilter, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Exact-budget cardinality invariant $|\widehat{A}_i(\rho)| = k$ for
$k = \max\{1, \lfloor \rho H W \rfloor\}$ whenever `1 ≤ H * W` and `ρ ≤ 1`. -/
theorem card_topKSupport_spatialBudget {H W : ℕ} (α : SpatialMask H W) {ρ : ℝ}
    (hHW : 1 ≤ H * W) (hρ : ρ ≤ 1) :
    (topKSupport α (spatialBudget ρ H W)).card = spatialBudget ρ H W :=
  card_topKSupport α (spatialBudget_le hHW hρ)

/-- Every position in `topKSupport α k` has score at least that of every unselected position. -/
theorem topKSupport_ge_of_notMem {H W : ℕ} (α : SpatialMask H W) (k : ℕ)
    {p q : Fin H × Fin W} (hp : p ∈ topKSupport α k) (hq : q ∉ topKSupport α k) :
    α q.1 q.2 ≤ α p.1 p.2 := by
  rw [topKSupport_def, Finset.mem_image] at hp
  obtain ⟨j₁, hj₁_mem, hp_eq⟩ := hp
  have hj₁ : j₁.1 < k := (Finset.mem_filter.1 hj₁_mem).2
  let σ := Tuple.sortDesc (flatGrid α)
  let j₂ : Fin (H * W) := σ.symm (finProdFinEquiv q)
  have hj₂_not : ¬ j₂.1 < k := by
    intro hj₂_lt
    apply hq
    rw [topKSupport_def, Finset.mem_image]
    refine ⟨j₂, Finset.mem_filter.2 ⟨Finset.mem_univ j₂, hj₂_lt⟩, ?_⟩
    simp [j₂, σ]
  have hj_le : j₁ ≤ j₂ := Fin.le_iff_val_le_val.2 (by omega)
  have hant := Tuple.antitone_sortDesc (flatGrid α) hj_le
  have hσj₁ : σ j₁ = finProdFinEquiv p := finProdFinEquiv.symm_apply_eq.1 hp_eq
  have hσj₂ : σ j₂ = finProdFinEquiv q := by simp [j₂, σ]
  have hp_score : (flatGrid α ∘ σ) j₁ = α p.1 p.2 := by
    change flatGrid α (σ j₁) = α p.1 p.2
    rw [hσj₁, flatGrid_finProdFinEquiv]
  have hq_score : (flatGrid α ∘ σ) j₂ = α q.1 q.2 := by
    change flatGrid α (σ j₂) = α q.1 q.2
    rw [hσj₂, flatGrid_finProdFinEquiv]
  linarith

/-- Binary Top-$k$ hard mask
$\mathbf{M}_i^\rho(h, w) = \mathbb{I}[(h, w) \in \widehat{A}_i(\rho)]$. -/
def hardMask {H W : ℕ} (α : SpatialMask H W) (k : ℕ) : SpatialMask H W :=
  fun h w ↦ if (h, w) ∈ topKSupport α k then 1 else 0

/-- Definitional unfolding of `hardMask`. -/
lemma hardMask_def {H W : ℕ} (α : SpatialMask H W) (k : ℕ) (h : Fin H) (w : Fin W) :
    hardMask α k h w = if (h, w) ∈ topKSupport α k then 1 else 0 := rfl

/-- Every entry of `hardMask α k` lies in `{0, 1}`. -/
theorem hardMask_isBinary {H W : ℕ} (α : SpatialMask H W) (k : ℕ) (h : Fin H) (w : Fin W) :
    hardMask α k h w = 0 ∨ hardMask α k h w = 1 := by
  rw [hardMask_def]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

lemma hardMask_nonneg {H W : ℕ} (α : SpatialMask H W) (k : ℕ) (h : Fin H) (w : Fin W) :
    0 ≤ hardMask α k h w := by
  rcases hardMask_isBinary α k h w with h0 | h1 <;> linarith

lemma hardMask_le_one {H W : ℕ} (α : SpatialMask H W) (k : ℕ) (h : Fin H) (w : Fin W) :
    hardMask α k h w ≤ 1 := by
  rcases hardMask_isBinary α k h w with h0 | h1 <;> linarith

/-- The spatial sum of `hardMask α k` equals `k` whenever `k ≤ H * W`. -/
theorem sum_hardMask {H W : ℕ} (α : SpatialMask H W) {k : ℕ} (hk : k ≤ H * W) :
    (∑ h : Fin H, ∑ w : Fin W, hardMask α k h w) = (k : ℝ) := by
  have hprod : (∑ h : Fin H, ∑ w : Fin W, hardMask α k h w) =
      ∑ p : Fin H × Fin W, hardMask α k p.1 p.2 :=
    (Fintype.sum_prod_type (fun p : Fin H × Fin W ↦ hardMask α k p.1 p.2)).symm
  rw [hprod]
  simp_rw [hardMask_def, ← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun p : Fin H × Fin W ↦ p ∈ topKSupport α k) =
      topKSupport α k := by
    ext p
    simp
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, card_topKSupport α hk]

/-- The $k$-th largest noisy score
$\kappa_i^{\mathrm{tr}} = \mathrm{kth}(\boldsymbol{\beta}_i, k)$ for `1 ≤ k ≤ H * W`. -/
def kthScore {H W : ℕ} (β : SpatialMask H W) (k : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k ≤ H * W) : ℝ :=
  flatGrid β (Tuple.sortDesc (flatGrid β) ⟨k - 1, by omega⟩)

/-- Definitional unfolding of `kthScore`. -/
lemma kthScore_def {H W : ℕ} (β : SpatialMask H W) (k : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k ≤ H * W) :
    kthScore β k hk₁ hk₂ = flatGrid β (Tuple.sortDesc (flatGrid β) ⟨k - 1, by omega⟩) := rfl

/-- Training-time Gumbel-threshold continuous mask
$\mathbf{S}_i(h, w) = \sigma\!\left(\frac{\boldsymbol{\beta}_i(h, w) -
\kappa_i^{\mathrm{tr}}}{\tau}\right)$. -/
def gumbelSoftMask {H W : ℕ} (β : SpatialMask H W) (k : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k ≤ H * W)
    (τ : ℝ) : SpatialMask H W :=
  fun h w ↦ Real.sigmoid ((β h w - kthScore β k hk₁ hk₂) / τ)

/-- Definitional unfolding of `gumbelSoftMask`. -/
lemma gumbelSoftMask_def {H W : ℕ} (β : SpatialMask H W) (k : ℕ) (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ H * W) (τ : ℝ) (h : Fin H) (w : Fin W) :
    gumbelSoftMask β k hk₁ hk₂ τ h w =
      Real.sigmoid ((β h w - kthScore β k hk₁ hk₂) / τ) := rfl

/-- Every entry of `gumbelSoftMask` is strictly positive. -/
theorem gumbelSoftMask_pos {H W : ℕ} (β : SpatialMask H W) (k : ℕ) (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ H * W) (τ : ℝ) (h : Fin H) (w : Fin W) :
    0 < gumbelSoftMask β k hk₁ hk₂ τ h w :=
  Real.sigmoid_pos _

/-- Every entry of `gumbelSoftMask` is strictly less than `1`. -/
theorem gumbelSoftMask_lt_one {H W : ℕ} (β : SpatialMask H W) (k : ℕ) (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ H * W) (τ : ℝ) (h : Fin H) (w : Fin W) :
    gumbelSoftMask β k hk₁ hk₂ τ h w < 1 :=
  Real.sigmoid_lt_one _

/-- At positive temperature `0 < τ`, every position in the noisy Top-$k$ set `topKSupport β k`
receives soft mask weight at least `1 / 2`. -/
theorem gumbelSoftMask_ge_half_of_mem_topK {H W : ℕ} (β : SpatialMask H W) (k : ℕ)
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ H * W) {τ : ℝ} (hτ : 0 < τ) {h : Fin H} {w : Fin W}
    (hp : (h, w) ∈ topKSupport β k) :
    (1 : ℝ) / 2 ≤ gumbelSoftMask β k hk₁ hk₂ τ h w := by
  rw [topKSupport_def, Finset.mem_image] at hp
  obtain ⟨j₁, hj₁_mem, hp_eq⟩ := hp
  have hj₁ : j₁.1 < k := (Finset.mem_filter.1 hj₁_mem).2
  have hj_le : j₁ ≤ ⟨k - 1, by omega⟩ := by
    rw [Fin.le_iff_val_le_val]
    dsimp only
    omega
  have hant := Tuple.antitone_sortDesc (flatGrid β) hj_le
  have hσj₁ : Tuple.sortDesc (flatGrid β) j₁ = finProdFinEquiv (h, w) :=
    finProdFinEquiv.symm_apply_eq.1 hp_eq
  have hp_score : (flatGrid β ∘ Tuple.sortDesc (flatGrid β)) j₁ = β h w := by
    change flatGrid β (Tuple.sortDesc (flatGrid β) j₁) = β h w
    rw [hσj₁, flatGrid_finProdFinEquiv]
  have hge : kthScore β k hk₁ hk₂ ≤ β h w := by
    rw [kthScore_def, ← hp_score]
    exact hant
  have hdiv_nn : 0 ≤ (β h w - kthScore β k hk₁ hk₂) / τ :=
    div_nonneg (sub_nonneg.2 hge) hτ.le
  rw [gumbelSoftMask_def, one_div, ← Real.sigmoid_zero]
  exact Real.sigmoid_strictMono.monotone hdiv_nn

/-- At positive temperature `0 < τ`, every position outside the noisy Top-$k$ set
`topKSupport β k` receives soft mask weight at most `1 / 2`. -/
theorem gumbelSoftMask_le_half_of_notMem_topK {H W : ℕ} (β : SpatialMask H W) (k : ℕ)
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ H * W) {τ : ℝ} (hτ : 0 < τ) {h : Fin H} {w : Fin W}
    (hp : (h, w) ∉ topKSupport β k) :
    gumbelSoftMask β k hk₁ hk₂ τ h w ≤ (1 : ℝ) / 2 := by
  let σ := Tuple.sortDesc (flatGrid β)
  let j₂ : Fin (H * W) := σ.symm (finProdFinEquiv (h, w))
  have hj₂_not : ¬ j₂.1 < k := by
    intro hj₂_lt
    apply hp
    rw [topKSupport_def, Finset.mem_image]
    refine ⟨j₂, Finset.mem_filter.2 ⟨Finset.mem_univ j₂, hj₂_lt⟩, ?_⟩
    simp [j₂, σ]
  have hj_le : ⟨k - 1, by omega⟩ ≤ j₂ := by
    rw [Fin.le_iff_val_le_val]
    dsimp only
    omega
  have hant := Tuple.antitone_sortDesc (flatGrid β) hj_le
  have hσj₂ : σ j₂ = finProdFinEquiv (h, w) := by simp [j₂, σ]
  have hp_score : (flatGrid β ∘ σ) j₂ = β h w := by
    change flatGrid β (σ j₂) = β h w
    rw [hσj₂, flatGrid_finProdFinEquiv]
  have hle : β h w ≤ kthScore β k hk₁ hk₂ := by
    rw [kthScore_def, ← hp_score]
    exact hant
  have hdiv_np : (β h w - kthScore β k hk₁ hk₂) / τ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hle) hτ.le
  rw [gumbelSoftMask_def, one_div, ← Real.sigmoid_zero]
  exact Real.sigmoid_strictMono.monotone hdiv_np

/-- Execution mode distinguishing training-time continuous relaxation from inference-time hard
selection. -/
inductive ExecMode : Type
  | train
  | infer
  deriving DecidableEq, Repr

/-- Active spatial mask $\widetilde{\mathbf{M}}_i$: equals the continuous Gumbel mask
$\mathbf{S}_i$ during training and the binary Top-$k$ mask $\mathbf{M}_i^\rho$ during inference. -/
def activeMask {H W : ℕ} (mode : ExecMode) (soft hard : SpatialMask H W) : SpatialMask H W :=
  match mode with
  | .train => soft
  | .infer => hard

@[simp]
lemma activeMask_train {H W : ℕ} (soft hard : SpatialMask H W) :
    activeMask .train soft hard = soft := rfl

@[simp]
lemma activeMask_infer {H W : ℕ} (soft hard : SpatialMask H W) :
    activeMask .infer soft hard = hard := rfl

/-- During inference, `activeMask .infer soft (hardMask α k)` is binary-valued in `{0, 1}`. -/
theorem activeMask_isBinary_infer {H W : ℕ} (α : SpatialMask H W) (k : ℕ)
    (soft : SpatialMask H W) (h : Fin H) (w : Fin W) :
    activeMask .infer soft (hardMask α k) h w = 0 ∨
      activeMask .infer soft (hardMask α k) h w = 1 :=
  hardMask_isBinary α k h w

end SupportBudgetAndTopK

section ConcreteWitness

/-- Concrete `PointwiseScorerMLP` witness for `C = 2` channels, `H = 2`, `W = 2`, and `ρ = 1 / 2`:
verifies `spatialBudget = 2`, `card_topKSupport = 2`, `sum_hardMask = 2`, and `toANN.HasPosDims`.
-/
theorem example_bev_support_budget :
    let mlp : PointwiseScorerMLP 2 := ⟨⟨0, 0⟩, ⟨0, 0⟩⟩
    let α : SpatialMask 2 2 := fun h w ↦ (h.1 : ℝ) * 2 + (w.1 : ℝ)
    let k := spatialBudget ((1 : ℝ) / 2) 2 2
    mlp.toANN.HasPosDims ∧ k = 2 ∧ (topKSupport α k).card = 2 ∧
      (∑ h : Fin 2, ∑ w : Fin 2, hardMask α k h w) = 2 := by
  intro mlp α k
  have hk : k = 2 := by norm_num [k, spatialBudget]
  refine ⟨mlp.toANN_hasPosDims, hk, ?_, ?_⟩
  · rw [hk]
    exact card_topKSupport α (by norm_num)
  · rw [hk]
    simpa using sum_hardMask α (k := 2) (H := 2) (W := 2) (by norm_num)

end ConcreteWitness

end Papers.arxiv_2609_34353

end
