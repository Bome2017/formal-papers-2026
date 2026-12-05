module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Noorizadegan, Sifan Wang, Leevan Ling,
   "Making Gaussian Kolmogorov-Arnold Networks Reliable and Accurate", arXiv:2604.21174 (v3),
   https://arxiv.org/abs/2604.21174, DOI: https://doi.org/10.1016/j.neucom.2026.134771. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.KolmogorovSuperposition.Superposition
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Gaussian Kolmogorov-Arnold Networks: Core Definitions and First-Layer Kernel Structure

This module formalizes Section 2 (Theorem 1 / Kolmogorov superposition theorem and the Gaussian
KAN layer formulation) and Section 3.1 (the first-layer feature map, additive induced kernel,
coordinate feature blocks, and empirical kernel matrix) of Noorizadegan, Wang, and Ling
(`arXiv:2604.21174v3`).

## Main definitions and results

* `kolmogorov_superposition_theorem`: Theorem 1 (`thm:kst`), the classical Kolmogorov
  superposition theorem on `C([0,1]^d)` for `d ≥ 2`, derived from the `PaperLib` proof.
* `uniformCenters`: uniform grid of `G` centers `c_g = g / (G - 1)` in `[0, 1]`.
* `gaussianFeature`, `variableGaussianFeature`, `gaussianEdge`, `stackedFeature`,
  `blockCoeffMatrix`, `kanLayerEval`, `layerOp`: the Gaussian KAN layer primitives from
  Section 2.2 and Section 4.7.
* `kanLayerEval_gaussianEdge_eq_layerOp`: exact equivalence between the edge-wise KAN layer
  definition and the finite-feature matrix form `W *ᵥ Φ(x)`.
* `DeepGaussianKAN`, `DeepGaussianKAN.eval`, `DeepGaussianKAN.firstLayer`,
  `DeepGaussianKAN.downstream`: deep `L`-layer Gaussian KAN and its first-layer factorization
  `f = T ∘ G`.
* `scalarKernel`, `firstLayerKernel`, `firstLayerKernel_eq_sum_scalarKernel`: the additive
  first-layer kernel `K_0(x, x') = ∑ i, k(x_i, x'_i)`.
* `coordFeatureMatrix`, `firstLayerFeatureMatrix`, `empiricalKernelMatrix`,
  `empiricalKernelMatrix_eq_sum`, `empiricalKernelMatrix_posSemidef`: block structure and
  positive semidefiniteness of the empirical first-layer kernel matrix `K_0 = Φ Φᵀ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_21174

open scoped unitInterval BigOperators Matrix

/-! ### Section 2.1: Kolmogorov Superposition Theorem (Theorem 1) -/

/-- **Theorem 1 (Kolmogorov superposition theorem, Kolmogorov 1957)** (`thm:kst`,
`eq:kst_representation`): for every `d ≥ 2`, there exist continuous univariate inner functions
`θ : Fin (2 * d + 1) → Fin d → C(I, ℝ)`, independent of the target function `f`, such that every
continuous function `f ∈ C([0,1]^d)` admits continuous outer functions
`Ψ : Fin (2 * d + 1) → C(ℝ, ℝ)` satisfying
`f(x) = ∑ q : Fin (2 * d + 1), Ψ q (∑ p : Fin d, θ q p (x p))` for all `x : Fin d → I`. -/
theorem kolmogorov_superposition_theorem {d : ℕ} (_hd : 2 ≤ d) :
    ∃ θ : Fin (2 * d + 1) → Fin d → C(I, ℝ),
      ∀ f : C(Fin d → I, ℝ),
        ∃ Ψ : Fin (2 * d + 1) → C(ℝ, ℝ),
          ∀ x : Fin d → I, f x = ∑ q : Fin (2 * d + 1), Ψ q (∑ p : Fin d, θ q p (x p)) := by
  obtain ⟨θ, _, hθ⟩ := ContinuousMap.exists_universal_inner_kolmogorovSuperposition d
  refine ⟨θ, fun f ↦ ?_⟩
  obtain ⟨Ψ, hf⟩ := hθ f
  refine ⟨Ψ, fun x ↦ ?_⟩
  have hx := congrArg (fun g : C(Fin d → I, ℝ) ↦ g x) hf
  simpa [ContinuousMap.kolmogorovSuperposition_apply] using hx

/-! ### Section 2.2: Gaussian KAN Layer Formulation -/

/-- Uniformly distributed Gaussian centers `c_g = g / (G - 1)` on `[0, 1]` for `g = 0, ..., G - 1`
(corresponding to 1-based `(g - 1) / (G - 1)` in Section 3.3 and Section 4.11). -/
def uniformCenters (G : ℕ) : Fin G → ℝ :=
  fun g ↦ (g : ℝ) / ((G : ℝ) - 1)

theorem uniformCenters_def (G : ℕ) (g : Fin G) :
    uniformCenters G g = (g : ℝ) / ((G : ℝ) - 1) := by rfl

@[simp]
theorem uniformCenters_apply (G : ℕ) (g : Fin G) :
    uniformCenters G g = (g : ℝ) / ((G : ℝ) - 1) := by rfl

/-- For `G ≥ 2`, every uniform center lies in `[0, 1]`. -/
theorem uniformCenters_mem_Icc {G : ℕ} (hG : 2 ≤ G) (g : Fin G) :
    uniformCenters G g ∈ Set.Icc (0 : ℝ) 1 := by
  have hden : (0 : ℝ) < (G : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG
    linarith
  have hle : (g : ℝ) ≤ (G : ℝ) - 1 := by
    have hlt : (g : ℕ) + 1 ≤ G := g.isLt
    have hlt' : (g : ℝ) + 1 ≤ (G : ℝ) := by exact_mod_cast hlt
    linarith
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hden)
  · exact (div_le_one hden).2 hle

/-- For `G ≥ 2`, consecutive uniform centers have spacing `1 / (G - 1)`. -/
theorem uniformCenters_succ_sub {G : ℕ} (hG : 2 ≤ G) (g : Fin G) (hg : (g : ℕ) + 1 < G) :
    uniformCenters G ⟨(g : ℕ) + 1, hg⟩ - uniformCenters G g = 1 / ((G : ℝ) - 1) := by
  have hden : ((G : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG
    linarith
  simp only [uniformCenters_apply, Nat.cast_add, Nat.cast_one]
  field_simp [hden]
  ring

/-- The shared Gaussian feature map `φ : ℝ → ℝ^G` (`eq:gaussian_feature_map`):
`φ(t)_g = exp(-(t - c_g)^2 / ε^2)`. -/
def gaussianFeature {G : ℕ} (c : Fin G → ℝ) (ε : ℝ) (t : ℝ) : Fin G → ℝ :=
  fun g ↦ Real.exp (-((t - c g) ^ 2 / ε ^ 2))

theorem gaussianFeature_def {G : ℕ} (c : Fin G → ℝ) (ε t : ℝ) :
    gaussianFeature c ε t = fun g ↦ Real.exp (-((t - c g) ^ 2 / ε ^ 2)) := by rfl

@[simp]
theorem gaussianFeature_apply {G : ℕ} (c : Fin G → ℝ) (ε t : ℝ) (g : Fin G) :
    gaussianFeature c ε t g = Real.exp (-((t - c g) ^ 2 / ε ^ 2)) := by rfl

theorem gaussianFeature_pos {G : ℕ} (c : Fin G → ℝ) (ε t : ℝ) (g : Fin G) :
    0 < gaussianFeature c ε t g := by
  rw [gaussianFeature_apply]
  exact Real.exp_pos _

theorem gaussianFeature_le_one {G : ℕ} (c : Fin G → ℝ) (ε t : ℝ) (g : Fin G) :
    gaussianFeature c ε t g ≤ 1 := by
  rw [gaussianFeature_apply, Real.exp_le_one_iff]
  have hsq : 0 ≤ (t - c g) ^ 2 / ε ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

/-- The shared centerwise variable-scale Gaussian feature map `φ_E : ℝ → ℝ^G`
(`eq:variable_gaussian_feature_map`, Section 4.7):
`φ_E(t)_g = exp(-(t - c_g)^2 / ε_g^2)`. -/
def variableGaussianFeature {G : ℕ} (c ε : Fin G → ℝ) (t : ℝ) : Fin G → ℝ :=
  fun g ↦ Real.exp (-((t - c g) ^ 2 / (ε g) ^ 2))

theorem variableGaussianFeature_def {G : ℕ} (c ε : Fin G → ℝ) (t : ℝ) :
    variableGaussianFeature c ε t =
      fun g ↦ Real.exp (-((t - c g) ^ 2 / (ε g) ^ 2)) := by rfl

@[simp]
theorem variableGaussianFeature_apply {G : ℕ} (c ε : Fin G → ℝ) (t : ℝ) (g : Fin G) :
    variableGaussianFeature c ε t g = Real.exp (-((t - c g) ^ 2 / (ε g) ^ 2)) := by rfl

/-- When all centerwise scales equal a common `ε`, `variableGaussianFeature` reduces to
`gaussianFeature`. -/
@[simp]
theorem variableGaussianFeature_const {G : ℕ} (c : Fin G → ℝ) (ε t : ℝ) :
    variableGaussianFeature c (fun _ ↦ ε) t = gaussianFeature c ε t := by rfl

/-- Univariate Gaussian KAN edge function `ψ(t) = wᵀ φ(t)` (`eq:gaussian_edge_function`). -/
def gaussianEdge {G : ℕ} (c : Fin G → ℝ) (ε : ℝ) (w : Fin G → ℝ) (t : ℝ) : ℝ :=
  dotProduct w (gaussianFeature c ε t)

theorem gaussianEdge_def {G : ℕ} (c : Fin G → ℝ) (ε : ℝ) (w : Fin G → ℝ) (t : ℝ) :
    gaussianEdge c ε w t = dotProduct w (gaussianFeature c ε t) := by rfl

@[simp]
theorem gaussianEdge_apply {G : ℕ} (c : Fin G → ℝ) (ε : ℝ) (w : Fin G → ℝ) (t : ℝ) :
    gaussianEdge c ε w t = ∑ g : Fin G, w g * Real.exp (-((t - c g) ^ 2 / ε ^ 2)) := by rfl

/-- Componentwise KAN layer evaluation (`eq:kan_layer_definition`):
`x^{(ℓ+1)}_j = ∑ i, ψ_{j,i}(x^{(ℓ)}_i)`. -/
def kanLayerEval {n_in n_out : ℕ} (ψ : Fin n_out → Fin n_in → ℝ → ℝ)
    (x : Fin n_in → ℝ) : Fin n_out → ℝ :=
  fun j ↦ ∑ i : Fin n_in, ψ j i (x i)

theorem kanLayerEval_def {n_in n_out : ℕ} (ψ : Fin n_out → Fin n_in → ℝ → ℝ)
    (x : Fin n_in → ℝ) :
    kanLayerEval ψ x = fun j ↦ ∑ i : Fin n_in, ψ j i (x i) := by rfl

@[simp]
theorem kanLayerEval_apply {n_in n_out : ℕ} (ψ : Fin n_out → Fin n_in → ℝ → ℝ)
    (x : Fin n_in → ℝ) (j : Fin n_out) :
    kanLayerEval ψ x j = ∑ i : Fin n_in, ψ j i (x i) := by rfl

/-- Stacked Gaussian feature vector `Φ(x) ∈ ℝ^{n G}` (`eq:stacked_feature_vector`,
`eq:first_layer_stacked_feature`), stacking `φ(x_1), ..., φ(x_n)` via `finProdFinEquiv`. -/
def stackedFeature {G n : ℕ} (c : Fin G → ℝ) (ε : ℝ) (x : Fin n → ℝ) : Fin (n * G) → ℝ :=
  fun k ↦
    let ig := finProdFinEquiv.symm k
    gaussianFeature c ε (x ig.1) ig.2

theorem stackedFeature_def {G n : ℕ} (c : Fin G → ℝ) (ε : ℝ) (x : Fin n → ℝ) :
    stackedFeature c ε x = fun k ↦
      let ig := finProdFinEquiv.symm k
      gaussianFeature c ε (x ig.1) ig.2 := by rfl

@[simp]
theorem stackedFeature_apply {G n : ℕ} (c : Fin G → ℝ) (ε : ℝ) (x : Fin n → ℝ)
    (k : Fin (n * G)) :
    stackedFeature c ε x k =
      gaussianFeature c ε (x (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2 := by rfl

theorem stackedFeature_finProdFinEquiv {G n : ℕ} (c : Fin G → ℝ) (ε : ℝ)
    (x : Fin n → ℝ) (i : Fin n) (g : Fin G) :
    stackedFeature c ε x (finProdFinEquiv (i, g)) = gaussianFeature c ε (x i) g := by
  simp [stackedFeature_apply]

/-- Block coefficient matrix `W ∈ ℝ^{n_out × (n_in * G)}` assembled from per-edge coefficient
vectors `w_{j,i} ∈ ℝ^G` (`eq:gaussian_layer_matrix`). -/
def blockCoeffMatrix {n_in n_out G : ℕ} (w : Fin n_out → Fin n_in → Fin G → ℝ) :
    Matrix (Fin n_out) (Fin (n_in * G)) ℝ :=
  Matrix.of fun j k ↦
    let ig := finProdFinEquiv.symm k
    w j ig.1 ig.2

theorem blockCoeffMatrix_def {n_in n_out G : ℕ} (w : Fin n_out → Fin n_in → Fin G → ℝ) :
    blockCoeffMatrix w = Matrix.of fun j k ↦
      let ig := finProdFinEquiv.symm k
      w j ig.1 ig.2 := by rfl

@[simp]
theorem blockCoeffMatrix_apply {n_in n_out G : ℕ} (w : Fin n_out → Fin n_in → Fin G → ℝ)
    (j : Fin n_out) (k : Fin (n_in * G)) :
    blockCoeffMatrix w j k =
      w j (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl

/-- Gaussian KAN layer operator `F(z) = W Φ(z)` (`eq:gaussian_kan_layer_matrix_form`,
`eq:layer_operator_definition`). -/
def layerOp {G n_in n_out : ℕ} (c : Fin G → ℝ) (ε : ℝ)
    (W : Matrix (Fin n_out) (Fin (n_in * G)) ℝ) (z : Fin n_in → ℝ) : Fin n_out → ℝ :=
  W *ᵥ stackedFeature c ε z

theorem layerOp_def {G n_in n_out : ℕ} (c : Fin G → ℝ) (ε : ℝ)
    (W : Matrix (Fin n_out) (Fin (n_in * G)) ℝ) (z : Fin n_in → ℝ) :
    layerOp c ε W z = W *ᵥ stackedFeature c ε z := by rfl

@[simp]
theorem layerOp_apply {G n_in n_out : ℕ} (c : Fin G → ℝ) (ε : ℝ)
    (W : Matrix (Fin n_out) (Fin (n_in * G)) ℝ) (z : Fin n_in → ℝ) (j : Fin n_out) :
    layerOp c ε W z j = (W *ᵥ stackedFeature c ε z) j := by rfl

/-- Exact equivalence between the edge-wise KAN layer definition (`eq:kan_layer_definition`,
`eq:gaussian_edge_function`) and the finite-feature matrix form `W Φ(x)`
(`eq:gaussian_kan_layer_matrix_form`). -/
theorem kanLayerEval_gaussianEdge_eq_layerOp {G n_in n_out : ℕ} (c : Fin G → ℝ) (ε : ℝ)
    (w : Fin n_out → Fin n_in → Fin G → ℝ) (x : Fin n_in → ℝ) :
    kanLayerEval (fun j i ↦ gaussianEdge c ε (w j i)) x =
      layerOp c ε (blockCoeffMatrix w) x := by
  ext j
  simp only [kanLayerEval_apply, gaussianEdge_apply, layerOp_apply, Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
  simp

/-- A deep `L`-layer Gaussian KAN with `G` shared centers in `[0, 1]`, shared scale `ε > 0`,
layer widths `n_0, n_1, ..., n_L`, and layer weight matrices `W^{(ℓ)} ∈ ℝ^{n_{ℓ+1} × (n_ℓ G)}`
(`eq:shared_centers`, `eq:shared_epsilon`, `eq:deep_gaussian_kan`). -/
structure DeepGaussianKAN (G L : ℕ) where
  /-- Shared Gaussian centers `c_1, ..., c_G` (`eq:shared_centers`). -/
  centers : Fin G → ℝ
  /-- All shared centers lie in `[0, 1]`. -/
  centers_mem : ∀ g, centers g ∈ Set.Icc (0 : ℝ) 1
  /-- Shared Gaussian scale parameter `ε` (`eq:shared_epsilon`). -/
  eps : ℝ
  /-- Positivity of the shared Gaussian scale parameter `ε > 0`. -/
  eps_pos : 0 < eps
  /-- Layer widths `n_0, n_1, ..., n_L` of the network. -/
  widths : Fin (L + 1) → ℕ
  /-- Block coefficient matrix `W^{(ℓ)} ∈ ℝ^{n_{ℓ+1} × (n_ℓ G)}` for layer `ℓ`. -/
  weights : (ℓ : Fin L) → Matrix (Fin (widths ℓ.succ)) (Fin (widths ℓ.castSucc * G)) ℝ

/-- The first layer map `G(x) = W^{(0)} Φ(x)` of a deep Gaussian KAN with `L + 1` layers
(`eq:first_layer_map`, `eq:network_factorization_first_layer`). -/
def DeepGaussianKAN.firstLayer {G L : ℕ} (net : DeepGaussianKAN G (L + 1)) :
    (Fin (net.widths 0) → ℝ) → (Fin (net.widths 1) → ℝ) :=
  layerOp net.centers net.eps (net.weights 0)

theorem DeepGaussianKAN.firstLayer_def {G L : ℕ} (net : DeepGaussianKAN G (L + 1)) :
    net.firstLayer = layerOp net.centers net.eps (net.weights 0) := by rfl

/-- The downstream subnetwork consisting of layers `1, ..., L` of an `(L + 1)`-layer Gaussian
KAN. -/
@[expose] def DeepGaussianKAN.tail {G L : ℕ} (net : DeepGaussianKAN G (L + 1)) :
    DeepGaussianKAN G L where
  centers := net.centers
  centers_mem := net.centers_mem
  eps := net.eps
  eps_pos := net.eps_pos
  widths := fun i ↦ net.widths i.succ
  weights := fun ℓ ↦ net.weights ℓ.succ

@[simp]
theorem DeepGaussianKAN.tail_widths {G L : ℕ} (net : DeepGaussianKAN G (L + 1))
    (i : Fin (L + 1)) : net.tail.widths i = net.widths i.succ := rfl

/-- Evaluation of a deep `L`-layer Gaussian KAN `f = F^{(L-1)} ∘ ⋯ ∘ F^{(0)}`
(`eq:deep_gaussian_kan`). -/
def DeepGaussianKAN.eval {G : ℕ} :
    ∀ {L : ℕ} (net : DeepGaussianKAN G L),
      (Fin (net.widths 0) → ℝ) → (Fin (net.widths (Fin.last L)) → ℝ)
  | 0, _, x => x
  | _ + 1, net, x => net.tail.eval (net.firstLayer x)

/-- Downstream composition `T = F^{(L-1)} ∘ ⋯ ∘ F^{(1)}`
(`eq:network_factorization_first_layer`). -/
def DeepGaussianKAN.downstream {G L : ℕ} (net : DeepGaussianKAN G (L + 1)) :
    (Fin (net.widths 1) → ℝ) → (Fin (net.widths (Fin.last (L + 1))) → ℝ) :=
  net.tail.eval

theorem DeepGaussianKAN.downstream_def {G L : ℕ} (net : DeepGaussianKAN G (L + 1)) :
    net.downstream = net.tail.eval := by rfl

/-- Exact first-layer factorization `f = T ∘ G` (`eq:network_factorization_first_layer`). -/
theorem DeepGaussianKAN.eval_eq_downstream_comp_firstLayer {G L : ℕ}
    (net : DeepGaussianKAN G (L + 1)) (x : Fin (net.widths 0) → ℝ) :
    net.eval x = net.downstream (net.firstLayer x) := by rfl

/-! ### Section 3.1: First-Layer Feature Map and Induced Kernel -/

/-- One-dimensional Gaussian feature kernel `k(s, t) = φ(s)ᵀ φ(t)`
(`eq:first_layer_scalar_kernel`). -/
def scalarKernel {G : ℕ} (c : Fin G → ℝ) (ε s t : ℝ) : ℝ :=
  dotProduct (gaussianFeature c ε s) (gaussianFeature c ε t)

theorem scalarKernel_def {G : ℕ} (c : Fin G → ℝ) (ε s t : ℝ) :
    scalarKernel c ε s t = dotProduct (gaussianFeature c ε s) (gaussianFeature c ε t) := by rfl

theorem scalarKernel_symm {G : ℕ} (c : Fin G → ℝ) (ε s t : ℝ) :
    scalarKernel c ε s t = scalarKernel c ε t s :=
  dotProduct_comm _ _

theorem scalarKernel_self_nonneg {G : ℕ} (c : Fin G → ℝ) (ε s : ℝ) :
    0 ≤ scalarKernel c ε s s := by
  rw [scalarKernel_def, dotProduct]
  exact Finset.sum_nonneg fun g _ ↦ mul_self_nonneg _

/-- First-layer kernel `K_0(x, x') = Φ(x)ᵀ Φ(x')` (`eq:first_layer_kernel_definition`). -/
def firstLayerKernel {G d : ℕ} (c : Fin G → ℝ) (ε : ℝ) (x x' : Fin d → ℝ) : ℝ :=
  dotProduct (stackedFeature c ε x) (stackedFeature c ε x')

theorem firstLayerKernel_def {G d : ℕ} (c : Fin G → ℝ) (ε : ℝ) (x x' : Fin d → ℝ) :
    firstLayerKernel c ε x x' =
      dotProduct (stackedFeature c ε x) (stackedFeature c ε x') := by rfl

theorem firstLayerKernel_symm {G d : ℕ} (c : Fin G → ℝ) (ε : ℝ) (x x' : Fin d → ℝ) :
    firstLayerKernel c ε x x' = firstLayerKernel c ε x' x :=
  dotProduct_comm _ _

/-- Exact additive decomposition of the first-layer kernel (`eq:first_layer_kernel_sum`):
`K_0(x, x') = ∑ i, φ(x_i)ᵀ φ(x'_i) = ∑ i, k(x_i, x'_i)`. -/
theorem firstLayerKernel_eq_sum_scalarKernel {G d : ℕ} (c : Fin G → ℝ) (ε : ℝ)
    (x x' : Fin d → ℝ) :
    firstLayerKernel c ε x x' = ∑ i : Fin d, scalarKernel c ε (x i) (x' i) := by
  rw [firstLayerKernel_def, dotProduct, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [scalarKernel_def, dotProduct]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp

/-- Coordinate-wise first-layer feature block `Φ^{(i)} ∈ ℝ^{N × G}`
(`eq:first_layer_coordinate_matrix`). -/
def coordFeatureMatrix {G N d : ℕ} (c : Fin G → ℝ) (ε : ℝ)
    (X : Fin N → Fin d → ℝ) (i : Fin d) : Matrix (Fin N) (Fin G) ℝ :=
  Matrix.of fun a g ↦ gaussianFeature c ε (X a i) g

theorem coordFeatureMatrix_def {G N d : ℕ} (c : Fin G → ℝ) (ε : ℝ)
    (X : Fin N → Fin d → ℝ) (i : Fin d) :
    coordFeatureMatrix c ε X i = Matrix.of fun a g ↦ gaussianFeature c ε (X a i) g := by rfl

@[simp]
theorem coordFeatureMatrix_apply {G N d : ℕ} (c : Fin G → ℝ) (ε : ℝ)
    (X : Fin N → Fin d → ℝ) (i : Fin d) (a : Fin N) (g : Fin G) :
    coordFeatureMatrix c ε X i a g = gaussianFeature c ε (X a i) g := by rfl

/-- Full first-layer feature matrix `Φ = [Φ^{(1)} ⋯ Φ^{(d)}] ∈ ℝ^{N × dG}`
(`eq:full_first_layer_matrix`). -/
def firstLayerFeatureMatrix {G N d : ℕ} (c : Fin G → ℝ) (ε : ℝ)
    (X : Fin N → Fin d → ℝ) : Matrix (Fin N) (Fin (d * G)) ℝ :=
  Matrix.of fun a k ↦ stackedFeature c ε (X a) k

theorem firstLayerFeatureMatrix_def {G N d : ℕ} (c : Fin G → ℝ) (ε : ℝ)
    (X : Fin N → Fin d → ℝ) :
    firstLayerFeatureMatrix c ε X = Matrix.of fun a k ↦ stackedFeature c ε (X a) k := by rfl

@[simp]
theorem firstLayerFeatureMatrix_apply {G N d : ℕ} (c : Fin G → ℝ) (ε : ℝ)
    (X : Fin N → Fin d → ℝ) (a : Fin N) (k : Fin (d * G)) :
    firstLayerFeatureMatrix c ε X a k = stackedFeature c ε (X a) k := by rfl

/-- The `(i, g)` block entry of `Φ` equals the `(a, g)` entry of `Φ^{(i)}`. -/
theorem firstLayerFeatureMatrix_finProdFinEquiv {G N d : ℕ} (c : Fin G → ℝ) (ε : ℝ)
    (X : Fin N → Fin d → ℝ) (a : Fin N) (i : Fin d) (g : Fin G) :
    firstLayerFeatureMatrix c ε X a (finProdFinEquiv (i, g)) =
      coordFeatureMatrix c ε X i a g := by
  simp [firstLayerFeatureMatrix_apply, coordFeatureMatrix_apply]

/-- Empirical first-layer kernel matrix `K_0 = Φ Φᵀ ∈ ℝ^{N × N}`
(`eq:empirical_first_layer_kernel`). -/
def empiricalKernelMatrix {G N d : ℕ} (c : Fin G → ℝ) (ε : ℝ)
    (X : Fin N → Fin d → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  firstLayerFeatureMatrix c ε X * (firstLayerFeatureMatrix c ε X)ᵀ

theorem empiricalKernelMatrix_def {G N d : ℕ} (c : Fin G → ℝ) (ε : ℝ)
    (X : Fin N → Fin d → ℝ) :
    empiricalKernelMatrix c ε X =
      firstLayerFeatureMatrix c ε X * (firstLayerFeatureMatrix c ε X)ᵀ := by rfl

/-- The `(a, b)` entry of the empirical kernel matrix `K_0 = Φ Φᵀ` equals `K_0(x^a, x^b)`. -/
theorem empiricalKernelMatrix_apply {G N d : ℕ} (c : Fin G → ℝ) (ε : ℝ)
    (X : Fin N → Fin d → ℝ) (a b : Fin N) :
    empiricalKernelMatrix c ε X a b = firstLayerKernel c ε (X a) (X b) := by
  simp [empiricalKernelMatrix_def, Matrix.mul_apply, firstLayerKernel_def, dotProduct]

/-- Exact block-sum identity for the empirical first-layer kernel matrix
(`eq:empirical_first_layer_kernel_sum`):
`K_0 = ∑ i, Φ^{(i)} (Φ^{(i)})ᵀ`. -/
theorem empiricalKernelMatrix_eq_sum {G N d : ℕ} (c : Fin G → ℝ) (ε : ℝ)
    (X : Fin N → Fin d → ℝ) :
    empiricalKernelMatrix c ε X =
      ∑ i : Fin d, coordFeatureMatrix c ε X i * (coordFeatureMatrix c ε X i)ᵀ := by
  ext a b
  rw [empiricalKernelMatrix_apply, firstLayerKernel_eq_sum_scalarKernel, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [scalarKernel_def, dotProduct, Matrix.mul_apply, coordFeatureMatrix_apply]

/-- The empirical first-layer kernel matrix `K_0 = Φ Φᵀ` is symmetric. -/
theorem empiricalKernelMatrix_isSymm {G N d : ℕ} (c : Fin G → ℝ) (ε : ℝ)
    (X : Fin N → Fin d → ℝ) :
    (empiricalKernelMatrix c ε X).IsSymm := by
  rw [empiricalKernelMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The empirical first-layer kernel matrix `K_0 = Φ Φᵀ` is positive semidefinite. -/
theorem empiricalKernelMatrix_posSemidef {G N d : ℕ} (c : Fin G → ℝ) (ε : ℝ)
    (X : Fin N → Fin d → ℝ) :
    (empiricalKernelMatrix c ε X).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (empiricalKernelMatrix_isSymm c ε X).eq
  · rw [empiricalKernelMatrix_def, star_trivial, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _

/-! ### Non-Vacuity Witness -/

/-- Non-degenerate 3-layer Gaussian KAN with architecture `[2, 3, 2, 1]`, `G = 4` uniform centers
in `[0, 1]`, and scale `ε = 1 / 3` (lying at the lower endpoint `1 / (G - 1)` of the practical
interval). -/
def sampleDeepGaussianKAN : DeepGaussianKAN 4 3 where
  centers := uniformCenters 4
  centers_mem := uniformCenters_mem_Icc (by omega)
  eps := 1 / 3
  eps_pos := by positivity
  widths := ![2, 3, 2, 1]
  weights := fun ℓ ↦ Matrix.of fun _ _ ↦ (1 : ℝ)

theorem sampleDeepGaussianKAN_nonvacuous :
    sampleDeepGaussianKAN.widths 0 = 2 ∧
    sampleDeepGaussianKAN.widths (Fin.last 3) = 1 ∧
    0 < sampleDeepGaussianKAN.eps ∧
    ∀ g, sampleDeepGaussianKAN.centers g ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by rfl, by rfl, sampleDeepGaussianKAN.eps_pos, sampleDeepGaussianKAN.centers_mem⟩

end Papers.arxiv_2604_21174

end
