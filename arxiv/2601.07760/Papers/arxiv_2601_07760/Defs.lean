module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shao-Ting Chiu, Siu Wun Cheung, Ulisses
   Braga-Neto, Chak Shing Lee, Rui Peng Li, "Free-RBF-KAN: Kolmogorov-Arnold Networks with
   Adaptive Radial Basis Functions for Efficient Function Learning", arXiv:2601.07760 (v3),
   https://arxiv.org/abs/2601.07760. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.SiLUActivation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Architectural Carriers, Adaptive Reparameterizations, and Parameter-Count Formulas

This module defines the core RBF-KAN layer and multilayer network data structures, residual SiLU
RBF-KAN layers, adaptive centroid and smoothness reparameterizations, unconstrained Free-RBF-KAN
layers, Table 1 trainable parameter-count formulas, and `RbfKanDeepONet` branch-trunk operator
architectures from Sections 3.2, 4, 4.1, 4.2, and 5.5 of Chiu et al. (`arXiv:2601.07760v3`,
`arxiv.tex`).

## Main declarations

* `Papers.arxiv_2601_07760.rbf1D`: univariate radial basis expansion
  $g(x) = \sum_{n=1}^N w_n K((x - c_n) / \sigma_n)$ (Eq. (1)).
* `Papers.arxiv_2601_07760.RbfKanLayer`, `Papers.arxiv_2601_07760.GeneralRbfKanLayer`,
  `Papers.arxiv_2601_07760.RbfKanNetwork`, `Papers.arxiv_2601_07760.GeneralRbfKanNetwork`:
  shared-grid and general per-edge RBF-KAN layers and multilayer networks (Eq. (2)
  `\label{eq:rbfkan}`, Table 1 `\label{tbl:param}`), together with `RbfKanNetwork.posSmoothness`
  and `GeneralRbfKanNetwork.posSmoothness`.
* `Papers.arxiv_2601_07760.silu`, `Papers.arxiv_2601_07760.ResidualRbfKanLayer`:
  SiLU activation and residual-scaled RBF-KAN layer (Section 4 Eq. (4)).
* `Papers.arxiv_2601_07760.reparamCentroid`, `Papers.arxiv_2601_07760.adaptiveCentroid`,
  `Papers.arxiv_2601_07760.adaptiveCentroidInv`, `Papers.arxiv_2601_07760.tanhCentroid`,
  `Papers.arxiv_2601_07760.adaptiveSmoothness`:
  adaptive centroid and smoothness reparameterizations (Sections 4.1–4.2, `arxiv.tex:255-281`).
* `Papers.arxiv_2601_07760.FreeRbfKanLayer`, `Papers.arxiv_2601_07760.PerEdgeFreeRbfKanLayer`:
  unconstrained shared-grid and per-edge Free-RBF-KAN layers and their conversions to/from
  `RbfKanLayer` and `GeneralRbfKanLayer`.
* `Papers.arxiv_2601_07760.mlpLayerParams`, `Papers.arxiv_2601_07760.kanSplineLayerParams`,
  `Papers.arxiv_2601_07760.rbfKanFixedGridLayerParams`,
  `Papers.arxiv_2601_07760.freeRbfKanLayerParams`,
  `Papers.arxiv_2601_07760.perEdgeFreeRbfKanLayerParams`,
  `Papers.arxiv_2601_07760.perEdgeResidualFreeRbfKanLayerParams`:
  layer parameter-count formulas.
* `Papers.arxiv_2601_07760.RbfKanDeepONet`: branch-trunk DeepONet operator architecture with an
  `RbfKanNetwork` trunk.

## Formalization notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2601_07760

/-! ### 1. Univariate and Multilayer RBF-KAN Architectures -/

/-- One-dimensional radial basis function (RBF) network expansion
$g(x) = \sum_{n=1}^N w_n K((x - c_n) / \sigma_n)$ (`arxiv.tex` Section 3.2 Eq. (1)). -/
noncomputable def rbf1D {N : ℕ} (K : ℝ → ℝ) (w c σ : Fin N → ℝ) (x : ℝ) : ℝ :=
  ∑ n : Fin N, w n * K ((x - c n) / σ n)

lemma rbf1D_def {N : ℕ} (K : ℝ → ℝ) (w c σ : Fin N → ℝ) :
    rbf1D K w c σ = fun x ↦ ∑ n : Fin N, w n * K ((x - c n) / σ n) := by
  rfl

@[simp, grind =]
lemma rbf1D_apply {N : ℕ} (K : ℝ → ℝ) (w c σ : Fin N → ℝ) (x : ℝ) :
    rbf1D K w c σ x = ∑ n : Fin N, w n * K ((x - c n) / σ n) := by
  rfl

@[grind =]
lemma rbf1D_zero (K : ℝ → ℝ) (w c σ : Fin 0 → ℝ) (x : ℝ) :
    rbf1D K w c σ x = 0 := by
  simp

@[grind =]
lemma rbf1D_zero_weights {N : ℕ} (K : ℝ → ℝ) (c σ : Fin N → ℝ) (x : ℝ) :
    rbf1D K 0 c σ x = 0 := by
  simp

/-- A single RBF-KAN layer mapping `ℝ^{d_in}` to `ℝ^{d_out}` with `N` shared radial basis centers
`c` and smoothness parameters `σ` (`arxiv.tex` Section 4 Eq. (2)). -/
@[ext]
structure RbfKanLayer (d_in d_out N : ℕ) where
  /-- Linear combination weights `w j i n` connecting input `i` to output `j` via basis `n`. -/
  w : Fin d_out → Fin d_in → Fin N → ℝ
  /-- Shared radial basis centroid locations `c n`. -/
  c : Fin N → ℝ
  /-- Shared radial basis smoothness (scale) parameters `σ n`. -/
  σ : Fin N → ℝ

/-- Forward evaluation of a single `RbfKanLayer` with radial basis kernel `K`:
$(L(x))_j = \sum_{i=1}^{d_{\mathrm{in}}} \sum_{n=1}^N w_{j,i,n} K((x_i - c_n) / \sigma_n)$. -/
noncomputable def RbfKanLayer.eval {d_in d_out N : ℕ} (L : RbfKanLayer d_in d_out N)
    (K : ℝ → ℝ) (x : Fin d_in → ℝ) : Fin d_out → ℝ :=
  fun j ↦ ∑ i : Fin d_in, ∑ n : Fin N, L.w j i n * K ((x i - L.c n) / L.σ n)

lemma RbfKanLayer.eval_def {d_in d_out N : ℕ} (L : RbfKanLayer d_in d_out N)
    (K : ℝ → ℝ) (x : Fin d_in → ℝ) :
    L.eval K x = fun j ↦ ∑ i : Fin d_in, ∑ n : Fin N, L.w j i n * K ((x i - L.c n) / L.σ n) := by
  rfl

@[simp, grind =]
lemma RbfKanLayer.eval_apply {d_in d_out N : ℕ} (L : RbfKanLayer d_in d_out N)
    (K : ℝ → ℝ) (x : Fin d_in → ℝ) (j : Fin d_out) :
    L.eval K x j = ∑ i : Fin d_in, ∑ n : Fin N, L.w j i n * K ((x i - L.c n) / L.σ n) := by
  rfl

/-- Each output coordinate of `RbfKanLayer.eval` is a sum of univariate `rbf1D` expansions across
the input coordinates. -/
lemma RbfKanLayer.eval_eq_sum_rbf1D {d_in d_out N : ℕ} (L : RbfKanLayer d_in d_out N)
    (K : ℝ → ℝ) (x : Fin d_in → ℝ) (j : Fin d_out) :
    L.eval K x j = ∑ i : Fin d_in, rbf1D K (L.w j i) L.c L.σ (x i) := by
  rfl

/-- General per-edge RBF-KAN layer in which each edge `(j, i)` has its own centroids `c j i n`
and smoothness parameters `σ j i n`. -/
@[ext]
structure GeneralRbfKanLayer (d_in d_out N : ℕ) where
  /-- Per-edge RBF weights `w j i n`. -/
  w : Fin d_out → Fin d_in → Fin N → ℝ
  /-- Per-edge RBF centroids `c j i n`. -/
  c : Fin d_out → Fin d_in → Fin N → ℝ
  /-- Per-edge RBF smoothness parameters `σ j i n`. -/
  σ : Fin d_out → Fin d_in → Fin N → ℝ

/-- Forward evaluation of a general per-edge `GeneralRbfKanLayer`. -/
noncomputable def GeneralRbfKanLayer.eval {d_in d_out N : ℕ}
    (L : GeneralRbfKanLayer d_in d_out N) (K : ℝ → ℝ) (x : Fin d_in → ℝ) : Fin d_out → ℝ :=
  fun j ↦ ∑ i : Fin d_in, ∑ n : Fin N, L.w j i n * K ((x i - L.c j i n) / L.σ j i n)

lemma GeneralRbfKanLayer.eval_def {d_in d_out N : ℕ}
    (L : GeneralRbfKanLayer d_in d_out N) (K : ℝ → ℝ) (x : Fin d_in → ℝ) :
    L.eval K x =
      fun j ↦ ∑ i : Fin d_in, ∑ n : Fin N, L.w j i n * K ((x i - L.c j i n) / L.σ j i n) := by
  rfl

@[simp, grind =]
lemma GeneralRbfKanLayer.eval_apply {d_in d_out N : ℕ}
    (L : GeneralRbfKanLayer d_in d_out N) (K : ℝ → ℝ) (x : Fin d_in → ℝ) (j : Fin d_out) :
    L.eval K x j =
      ∑ i : Fin d_in, ∑ n : Fin N, L.w j i n * K ((x i - L.c j i n) / L.σ j i n) := by
  rfl

/-- Embedding of a shared-grid `RbfKanLayer` into `GeneralRbfKanLayer` by broadcasting `c` and `σ`
across all edges `(j, i)`. -/
def RbfKanLayer.toGeneralRbfKanLayer {d_in d_out N : ℕ}
    (L : RbfKanLayer d_in d_out N) : GeneralRbfKanLayer d_in d_out N where
  w := L.w
  c := fun _ _ ↦ L.c
  σ := fun _ _ ↦ L.σ

/-- Coercion from a shared-grid `RbfKanLayer` to a per-edge `GeneralRbfKanLayer`. -/
instance {d_in d_out N : ℕ} :
    Coe (RbfKanLayer d_in d_out N) (GeneralRbfKanLayer d_in d_out N) where
  coe := RbfKanLayer.toGeneralRbfKanLayer

@[simp, grind =]
lemma RbfKanLayer.toGeneralRbfKanLayer_w {d_in d_out N : ℕ} (L : RbfKanLayer d_in d_out N) :
    L.toGeneralRbfKanLayer.w = L.w := by
  rfl

@[simp, grind =]
lemma RbfKanLayer.toGeneralRbfKanLayer_c {d_in d_out N : ℕ} (L : RbfKanLayer d_in d_out N)
    (j : Fin d_out) (i : Fin d_in) :
    L.toGeneralRbfKanLayer.c j i = L.c := by
  rfl

@[simp, grind =]
lemma RbfKanLayer.toGeneralRbfKanLayer_σ {d_in d_out N : ℕ} (L : RbfKanLayer d_in d_out N)
    (j : Fin d_out) (i : Fin d_in) :
    L.toGeneralRbfKanLayer.σ j i = L.σ := by
  rfl

@[simp, grind =]
lemma RbfKanLayer.eval_toGeneralRbfKanLayer {d_in d_out N : ℕ} (L : RbfKanLayer d_in d_out N)
    (K : ℝ → ℝ) (x : Fin d_in → ℝ) :
    L.toGeneralRbfKanLayer.eval K x = L.eval K x := by
  rfl

/-- Multilayer shared-grid RBF-KAN network indexed by its list of layer dimensions
`[d_0, d_1, ..., d_L]` and radial basis grid size `N`, composing layer maps
$x^{(l+1)} = \Phi^{(l)}(x^{(l)})$. -/
inductive RbfKanNetwork : List ℕ → ℕ → Type
  /-- Empty 0-dimensional network on `[]`. -/
  | empty (N : ℕ) : RbfKanNetwork [] N
  /-- Zero-layer (identity) network on a single layer dimension `[d]`. -/
  | single (d N : ℕ) : RbfKanNetwork [d] N
  /-- Prepend a layer `RbfKanLayer d_in d_mid N` to a network with dimensions `d_mid :: rest`. -/
  | cons {d_in d_mid : ℕ} {rest : List ℕ} {N : ℕ}
      (layer : RbfKanLayer d_in d_mid N)
      (tail : RbfKanNetwork (d_mid :: rest) N) :
      RbfKanNetwork (d_in :: d_mid :: rest) N

/-- Forward evaluation of a multilayer `RbfKanNetwork` by recursive layer composition
$x^{(l+1)} = \Phi^{(l)}(x^{(l)})$. -/
noncomputable def RbfKanNetwork.eval {dims : List ℕ} {N : ℕ}
    (net : RbfKanNetwork dims N) (K : ℝ → ℝ) (x : Fin (dims.headD 0) → ℝ) :
    Fin (dims.getLastD 0) → ℝ :=
  match net with
  | .empty _ => x
  | .single _ _ => x
  | .cons layer tail => tail.eval K (layer.eval K x)

@[simp, grind =]
lemma RbfKanNetwork.eval_empty (N : ℕ) (K : ℝ → ℝ) (x : Fin 0 → ℝ) :
    (RbfKanNetwork.empty N).eval K x = x := by
  rfl

@[simp, grind =]
lemma RbfKanNetwork.eval_single (d N : ℕ) (K : ℝ → ℝ) (x : Fin d → ℝ) :
    (RbfKanNetwork.single d N).eval K x = x := by
  rfl

@[simp, grind =]
lemma RbfKanNetwork.eval_cons {d_in d_mid : ℕ} {rest : List ℕ} {N : ℕ}
    (layer : RbfKanLayer d_in d_mid N) (tail : RbfKanNetwork (d_mid :: rest) N)
    (K : ℝ → ℝ) (x : Fin d_in → ℝ) :
    (RbfKanNetwork.cons layer tail).eval K x = tail.eval K (layer.eval K x) := by
  rfl

/-- Two-layer shared-grid `RbfKanNetwork [d_in, d_mid, d_out] N` built from layers `L₁` and
`L₂`. -/
def RbfKanNetwork.twoLayer {d_in d_mid d_out N : ℕ}
    (L₁ : RbfKanLayer d_in d_mid N) (L₂ : RbfKanLayer d_mid d_out N) :
    RbfKanNetwork [d_in, d_mid, d_out] N :=
  .cons L₁ (.cons L₂ (.single d_out N))

@[simp, grind =]
lemma RbfKanNetwork.eval_twoLayer {d_in d_mid d_out N : ℕ}
    (L₁ : RbfKanLayer d_in d_mid N) (L₂ : RbfKanLayer d_mid d_out N)
    (K : ℝ → ℝ) (x : Fin d_in → ℝ) :
    (RbfKanNetwork.twoLayer L₁ L₂).eval K x = L₂.eval K (L₁.eval K x) := by
  rfl

/-- Strict positivity of all smoothness parameters $\sigma_n > 0$ across every layer of a
multilayer `RbfKanNetwork` (`arxiv.tex:182-183`). -/
def RbfKanNetwork.posSmoothness : {dims : List ℕ} → {N : ℕ} → RbfKanNetwork dims N → Prop
  | _, _, .empty _ => True
  | _, _, .single _ _ => True
  | _, _, .cons layer tail => (∀ n, 0 < layer.σ n) ∧ tail.posSmoothness

@[simp]
lemma RbfKanNetwork.posSmoothness_empty (N : ℕ) :
    (RbfKanNetwork.empty N).posSmoothness :=
  trivial

@[simp]
lemma RbfKanNetwork.posSmoothness_single (d N : ℕ) :
    (RbfKanNetwork.single d N).posSmoothness :=
  trivial

@[simp, grind =]
lemma RbfKanNetwork.posSmoothness_cons {d_in d_mid : ℕ} {rest : List ℕ} {N : ℕ}
    (layer : RbfKanLayer d_in d_mid N) (tail : RbfKanNetwork (d_mid :: rest) N) :
    (RbfKanNetwork.cons layer tail).posSmoothness ↔
      (∀ n, 0 < layer.σ n) ∧ tail.posSmoothness := by
  rfl

@[simp, grind =]
lemma RbfKanNetwork.posSmoothness_twoLayer {d_in d_mid d_out N : ℕ}
    (L₁ : RbfKanLayer d_in d_mid N) (L₂ : RbfKanLayer d_mid d_out N) :
    (RbfKanNetwork.twoLayer L₁ L₂).posSmoothness ↔
      (∀ n, 0 < L₁.σ n) ∧ (∀ n, 0 < L₂.σ n) := by
  simp [RbfKanNetwork.twoLayer]

/-- Multilayer per-edge RBF-KAN network indexed by its list of layer dimensions
`[n_0, n_1, ..., n_L]` and basis count `G` (`arxiv.tex` Section 4 Eq. (2)). -/
inductive GeneralRbfKanNetwork : List ℕ → ℕ → Type
  /-- Empty 0-dimensional network on `[]`. -/
  | empty (G : ℕ) : GeneralRbfKanNetwork [] G
  /-- Zero-layer (identity) network on `[d]`. -/
  | single (d G : ℕ) : GeneralRbfKanNetwork [d] G
  /-- Prepend a per-edge `GeneralRbfKanLayer` to a network on `d_mid :: rest`. -/
  | cons {d_in d_mid : ℕ} {rest : List ℕ} {G : ℕ}
      (layer : GeneralRbfKanLayer d_in d_mid G)
      (tail : GeneralRbfKanNetwork (d_mid :: rest) G) :
      GeneralRbfKanNetwork (d_in :: d_mid :: rest) G

/-- Forward evaluation of a multilayer per-edge `GeneralRbfKanNetwork`. -/
noncomputable def GeneralRbfKanNetwork.eval {dims : List ℕ} {G : ℕ}
    (net : GeneralRbfKanNetwork dims G) (K : ℝ → ℝ) (x : Fin (dims.headD 0) → ℝ) :
    Fin (dims.getLastD 0) → ℝ :=
  match net with
  | .empty _ => x
  | .single _ _ => x
  | .cons layer tail => tail.eval K (layer.eval K x)

@[simp, grind =]
lemma GeneralRbfKanNetwork.eval_empty (G : ℕ) (K : ℝ → ℝ) (x : Fin 0 → ℝ) :
    (GeneralRbfKanNetwork.empty G).eval K x = x := by
  rfl

@[simp, grind =]
lemma GeneralRbfKanNetwork.eval_single (d G : ℕ) (K : ℝ → ℝ) (x : Fin d → ℝ) :
    (GeneralRbfKanNetwork.single d G).eval K x = x := by
  rfl

@[simp, grind =]
lemma GeneralRbfKanNetwork.eval_cons {d_in d_mid : ℕ} {rest : List ℕ} {G : ℕ}
    (layer : GeneralRbfKanLayer d_in d_mid G) (tail : GeneralRbfKanNetwork (d_mid :: rest) G)
    (K : ℝ → ℝ) (x : Fin d_in → ℝ) :
    (GeneralRbfKanNetwork.cons layer tail).eval K x = tail.eval K (layer.eval K x) := by
  rfl

/-- Two-layer per-edge `GeneralRbfKanNetwork [d_in, d_mid, d_out] G` built from layers `L₁` and
`L₂`. -/
def GeneralRbfKanNetwork.twoLayer {d_in d_mid d_out G : ℕ}
    (L₁ : GeneralRbfKanLayer d_in d_mid G) (L₂ : GeneralRbfKanLayer d_mid d_out G) :
    GeneralRbfKanNetwork [d_in, d_mid, d_out] G :=
  .cons L₁ (.cons L₂ (.single d_out G))

@[simp, grind =]
lemma GeneralRbfKanNetwork.eval_twoLayer {d_in d_mid d_out G : ℕ}
    (L₁ : GeneralRbfKanLayer d_in d_mid G) (L₂ : GeneralRbfKanLayer d_mid d_out G)
    (K : ℝ → ℝ) (x : Fin d_in → ℝ) :
    (GeneralRbfKanNetwork.twoLayer L₁ L₂).eval K x = L₂.eval K (L₁.eval K x) := by
  rfl

/-- Strict positivity of all per-edge smoothness parameters $\sigma_{j,i,n} > 0$ across every
layer of a `GeneralRbfKanNetwork` (`arxiv.tex:182-183`). -/
def GeneralRbfKanNetwork.posSmoothness :
    {dims : List ℕ} → {G : ℕ} → GeneralRbfKanNetwork dims G → Prop
  | _, _, .empty _ => True
  | _, _, .single _ _ => True
  | _, _, .cons layer tail => (∀ j i n, 0 < layer.σ j i n) ∧ tail.posSmoothness

@[simp]
lemma GeneralRbfKanNetwork.posSmoothness_empty (G : ℕ) :
    (GeneralRbfKanNetwork.empty G).posSmoothness :=
  trivial

@[simp]
lemma GeneralRbfKanNetwork.posSmoothness_single (d G : ℕ) :
    (GeneralRbfKanNetwork.single d G).posSmoothness :=
  trivial

@[simp, grind =]
lemma GeneralRbfKanNetwork.posSmoothness_cons {d_in d_mid : ℕ} {rest : List ℕ} {G : ℕ}
    (layer : GeneralRbfKanLayer d_in d_mid G) (tail : GeneralRbfKanNetwork (d_mid :: rest) G) :
    (GeneralRbfKanNetwork.cons layer tail).posSmoothness ↔
      (∀ j i n, 0 < layer.σ j i n) ∧ tail.posSmoothness := by
  rfl

@[simp, grind =]
lemma GeneralRbfKanNetwork.posSmoothness_twoLayer {d_in d_mid d_out G : ℕ}
    (L₁ : GeneralRbfKanLayer d_in d_mid G) (L₂ : GeneralRbfKanLayer d_mid d_out G) :
    (GeneralRbfKanNetwork.twoLayer L₁ L₂).posSmoothness ↔
      (∀ j i n, 0 < L₁.σ j i n) ∧ (∀ j i n, 0 < L₂.σ j i n) := by
  simp [GeneralRbfKanNetwork.twoLayer]

/-- Canonical embedding of a shared-grid `RbfKanNetwork` into `GeneralRbfKanNetwork`. -/
def RbfKanNetwork.toGeneralRbfKanNetwork :
    {dims : List ℕ} → {N : ℕ} → RbfKanNetwork dims N → GeneralRbfKanNetwork dims N
  | _, _, .empty N => .empty N
  | _, _, .single d N => .single d N
  | _, _, .cons layer tail => .cons layer.toGeneralRbfKanLayer tail.toGeneralRbfKanNetwork

@[simp, grind =]
lemma RbfKanNetwork.eval_toGeneralRbfKanNetwork {dims : List ℕ} {N : ℕ}
    (net : RbfKanNetwork dims N) (K : ℝ → ℝ) (x : Fin (dims.headD 0) → ℝ) :
    net.toGeneralRbfKanNetwork.eval K x = net.eval K x := by
  induction net with
  | empty _ => rfl
  | single _ _ => rfl
  | cons layer tail ih => exact ih (layer.eval K x)

/-- Preserving strictly positive smoothness parameters under `toGeneralRbfKanNetwork`. -/
theorem RbfKanNetwork.posSmoothness_toGeneralRbfKanNetwork {dims : List ℕ} {N : ℕ}
    {net : RbfKanNetwork dims N} (h : net.posSmoothness) :
    net.toGeneralRbfKanNetwork.posSmoothness := by
  induction net with
  | empty _ => trivial
  | single _ _ => trivial
  | cons layer tail ih =>
    rcases h with ⟨hlayer, htail⟩
    exact ⟨fun _ _ n ↦ hlayer n, ih htail⟩

/-! ### 2. Residual SiLU Layer and Table 1 Parameter Counts -/

/-- The Sigmoid Linear Unit (SiLU / Swish) activation function
$\mathrm{silu}(x) = x / (1 + e^{-x}) = x\,\sigma(x)$ used in the residual branch of KAN and RBF-KAN
layers (`arxiv.tex` Section 4 Eq. (4)), abbreviated to the canonical `Real.silu`. -/
noncomputable abbrev silu : ℝ → ℝ := Real.silu

lemma silu_def : silu = fun x ↦ x * Real.sigmoid x := funext Real.silu_def

@[grind =]
lemma silu_apply (x : ℝ) : silu x = x * Real.sigmoid x := Real.silu_def x

/-- Equivalence of `silu` with the quotient expression $x / (1 + e^{-x})$. -/
lemma silu_eq_div (x : ℝ) : silu x = x / (1 + Real.exp (-x)) := Real.silu_eq_div x

/-- Residual-scaled RBF-KAN layer combining a scaled SiLU residual branch with a scaled RBF-KAN
branch (`arxiv.tex` Section 4 Eq. (4) and Table 1 `\label{tbl:param}`), where `W_rbf` (`wS`) and
`W` (`wB`) act edgewise across `(j, i)` as in Table 1. -/
@[ext]
structure ResidualRbfKanLayer (d_in d_out N : ℕ) extends RbfKanLayer d_in d_out N where
  /-- Scaling factors $W$ (`wB`) on the residual activation branch $\rho(x_i)$. -/
  wB : Fin d_out → Fin d_in → ℝ
  /-- Scaling factors $W_{\mathrm{rbf}}$ (`wS`) on the radial basis branch $\phi_{j,i}(x_i)$. -/
  wS : Fin d_out → Fin d_in → ℝ

/-- Embed an `RbfKanLayer` into `ResidualRbfKanLayer` with zero residual weights `wB = 0` and unit
RBF branch scaling `wS = 1`. -/
def RbfKanLayer.toResidualRbfKanLayer {d_in d_out N : ℕ}
    (L : RbfKanLayer d_in d_out N) : ResidualRbfKanLayer d_in d_out N where
  toRbfKanLayer := L
  wB := 0
  wS := fun _ _ ↦ 1

/-- Forward evaluation of a `ResidualRbfKanLayer` combining the SiLU residual connection and the
RBF expansion (`arxiv.tex` Section 4 Eq. (4) with identity output nonlinearity
$\rho_o = \mathrm{id}$):
$(L(x))_j = \sum_{i=1}^{d_{\mathrm{in}}}
  (w_{b,j,i}\,\mathrm{silu}(x_i) + w_{s,j,i} \sum_{n=1}^N w_{j,i,n} K((x_i - c_n)/\sigma_n))$. -/
noncomputable def ResidualRbfKanLayer.eval {d_in d_out N : ℕ}
    (L : ResidualRbfKanLayer d_in d_out N) (K : ℝ → ℝ) (x : Fin d_in → ℝ) : Fin d_out → ℝ :=
  fun j ↦ ∑ i : Fin d_in,
    (L.wB j i * silu (x i) + L.wS j i * rbf1D K (L.w j i) L.c L.σ (x i))

lemma ResidualRbfKanLayer.eval_def {d_in d_out N : ℕ}
    (L : ResidualRbfKanLayer d_in d_out N) (K : ℝ → ℝ) (x : Fin d_in → ℝ) :
    L.eval K x = fun j ↦ ∑ i : Fin d_in,
      (L.wB j i * silu (x i) + L.wS j i * rbf1D K (L.w j i) L.c L.σ (x i)) := by
  rfl

@[simp, grind =]
lemma ResidualRbfKanLayer.eval_apply {d_in d_out N : ℕ}
    (L : ResidualRbfKanLayer d_in d_out N) (K : ℝ → ℝ) (x : Fin d_in → ℝ) (j : Fin d_out) :
    L.eval K x j = ∑ i : Fin d_in,
      (L.wB j i * silu (x i) + L.wS j i * rbf1D K (L.w j i) L.c L.σ (x i)) := by
  rfl

@[simp, grind =]
lemma RbfKanLayer.eval_toResidualRbfKanLayer {d_in d_out N : ℕ}
    (L : RbfKanLayer d_in d_out N) (K : ℝ → ℝ) (x : Fin d_in → ℝ) :
    L.toResidualRbfKanLayer.eval K x = L.eval K x := by
  ext j
  simp [RbfKanLayer.toResidualRbfKanLayer]

/-- Generalized residual RBF-KAN layer evaluation with outer nonlinearity $\rho_o$ and inner
residual activation $\rho$ (`arxiv.tex` Section 4 Eq. (4)):
$x^{(l+1)}_j = \rho_o(\sum_{i=1}^{d_{\mathrm{in}}}
  (W_{\mathrm{rbf},j,i} \phi_{j,i}(x_i) + W_{j,i} \rho(x_i)))$. -/
noncomputable def ResidualRbfKanLayer.evalWithActivation {d_in d_out N : ℕ}
    (L : ResidualRbfKanLayer d_in d_out N) (K ρ_o ρ : ℝ → ℝ) (x : Fin d_in → ℝ) :
    Fin d_out → ℝ :=
  fun j ↦ ρ_o (∑ i : Fin d_in,
    (L.wB j i * ρ (x i) + L.wS j i * rbf1D K (L.w j i) L.c L.σ (x i)))

@[simp, grind =]
lemma ResidualRbfKanLayer.evalWithActivation_apply {d_in d_out N : ℕ}
    (L : ResidualRbfKanLayer d_in d_out N) (K ρ_o ρ : ℝ → ℝ)
    (x : Fin d_in → ℝ) (j : Fin d_out) :
    L.evalWithActivation K ρ_o ρ x j = ρ_o (∑ i : Fin d_in,
      (L.wB j i * ρ (x i) + L.wS j i * rbf1D K (L.w j i) L.c L.σ (x i))) := by
  rfl

@[simp, grind =]
lemma ResidualRbfKanLayer.evalWithActivation_id_silu {d_in d_out N : ℕ}
    (L : ResidualRbfKanLayer d_in d_out N) (K : ℝ → ℝ) (x : Fin d_in → ℝ) :
    L.evalWithActivation K id silu x = L.eval K x := by
  rfl

/-- Number of trainable parameters in a standard dense MLP layer with input dimension `d_in` and
output dimension `d_out` (weights plus biases). -/
def mlpLayerParams (d_in d_out : ℕ) : ℕ :=
  d_in * d_out + d_out

lemma mlpLayerParams_def (d_in d_out : ℕ) :
    mlpLayerParams d_in d_out = d_in * d_out + d_out := by
  rfl

/-- Number of trainable spline coefficient parameters in a B-spline KAN layer with input dimension
`d_in`, output dimension `d_out`, grid size `G`, and spline order `k`. -/
def kanSplineLayerParams (d_in d_out G k : ℕ) : ℕ :=
  d_in * d_out * (G + k)

lemma kanSplineLayerParams_def (d_in d_out G k : ℕ) :
    kanSplineLayerParams d_in d_out G k = d_in * d_out * (G + k) := by
  rfl

/-- Number of trainable weight parameters in a fixed-grid RBF-KAN layer with `N` basis nodes. -/
def rbfKanFixedGridLayerParams (d_in d_out N : ℕ) : ℕ :=
  d_in * d_out * N

lemma rbfKanFixedGridLayerParams_def (d_in d_out N : ℕ) :
    rbfKanFixedGridLayerParams d_in d_out N = d_in * d_out * N := by
  rfl

/-- Number of trainable parameters in a shared-grid Free-RBF-KAN layer with `d_in * d_out * N`
basis weights and `2 * N` shared adaptive centroid and smoothness parameters. -/
def freeRbfKanLayerParams (d_in d_out N : ℕ) : ℕ :=
  d_in * d_out * N + 2 * N

lemma freeRbfKanLayerParams_def (d_in d_out N : ℕ) :
    freeRbfKanLayerParams d_in d_out N = d_in * d_out * N + 2 * N := by
  rfl

/-- Number of trainable RBF basis parameters ($\omega, c, \sigma$) in a per-edge adaptive
Free-RBF-KAN layer. -/
def perEdgeFreeRbfKanLayerParams (d_in d_out N : ℕ) : ℕ :=
  d_in * d_out * (3 * N)

lemma perEdgeFreeRbfKanLayerParams_def (d_in d_out N : ℕ) :
    perEdgeFreeRbfKanLayerParams d_in d_out N = d_in * d_out * (3 * N) := by
  rfl

/-- Total trainable parameter count across all five rows of Table 1:
per-edge weights $\omega$, centroids $c$, smoothness parameters $\sigma$ ($3 G n_{l+1} n_l$),
plus the two scaling matrices $W_{\mathrm{rbf}}$ and $W$ ($2 n_{l+1} n_l$). -/
def perEdgeResidualFreeRbfKanLayerParams (d_in d_out N : ℕ) : ℕ :=
  d_in * d_out * (3 * N + 2)

lemma perEdgeResidualFreeRbfKanLayerParams_def (d_in d_out N : ℕ) :
    perEdgeResidualFreeRbfKanLayerParams d_in d_out N = d_in * d_out * (3 * N + 2) := by
  rfl

/-! ### 3. DeepONet with RBF-KAN Trunk (`arxiv.tex` Section 5.5) -/

/-- DeepONet architecture pairing a fixed branch network `branch : (Fin m → ℝ) → (Fin p → ℝ)`
on $m$ sensor observations with a multilayer `RbfKanNetwork` trunk on spatiotemporal coordinates
(`arxiv.tex` Section 5.5). -/
structure RbfKanDeepONet (m : ℕ) (trunkDims : List ℕ) (N : ℕ) where
  /-- Branch network mapping $m$-dimensional sensor input vectors to $p$-dimensional coefficients,
  where $p = \mathrm{trunkDims.getLastD}\ 0$. -/
  branch : (Fin m → ℝ) → (Fin (trunkDims.getLastD 0) → ℝ)
  /-- Trunk network implemented as a multilayer `RbfKanNetwork trunkDims N`. -/
  trunk : RbfKanNetwork trunkDims N

/-- Forward evaluation of an `RbfKanDeepONet` via the inner product of the branch output and the
RBF-KAN trunk output:
$\mathcal{G}(v)(y) = \sum_{r=1}^p b_r(v)\,t_r(y)$ (`arxiv.tex` Section 5.5). -/
noncomputable def RbfKanDeepONet.eval {m : ℕ} {trunkDims : List ℕ} {N : ℕ}
    (net : RbfKanDeepONet m trunkDims N) (K : ℝ → ℝ)
    (v : Fin m → ℝ) (y : Fin (trunkDims.headD 0) → ℝ) : ℝ :=
  ∑ r : Fin (trunkDims.getLastD 0), net.branch v r * net.trunk.eval K y r

lemma RbfKanDeepONet.eval_def {m : ℕ} {trunkDims : List ℕ} {N : ℕ}
    (net : RbfKanDeepONet m trunkDims N) (K : ℝ → ℝ) (v : Fin m → ℝ) :
    net.eval K v =
      fun y ↦ ∑ r : Fin (trunkDims.getLastD 0), net.branch v r * net.trunk.eval K y r := by
  rfl

@[simp, grind =]
lemma RbfKanDeepONet.eval_apply {m : ℕ} {trunkDims : List ℕ} {N : ℕ}
    (net : RbfKanDeepONet m trunkDims N) (K : ℝ → ℝ)
    (v : Fin m → ℝ) (y : Fin (trunkDims.headD 0) → ℝ) :
    net.eval K v y = ∑ r : Fin (trunkDims.getLastD 0), net.branch v r * net.trunk.eval K y r := by
  rfl

/-! ### 4. Sections 4.1 & 4.2: Adaptive Reparameterizations and Free-RBF-KAN Layers -/

/-- General bounded-activation centroid reparameterization (`arxiv.tex` Section 4.1 (lines
255-263)): given grid domain endpoints $(x_l, x_r)$ and an activation $\rho : \mathbb{R} \to
(a, b)$ with $a < b$, maps an unconstrained parameter $\tilde{c} \in \mathbb{R}$ to
$c = x_l + \frac{x_r - x_l}{b - a}(\rho(\tilde{c}) - a)$. -/
noncomputable def reparamCentroid (x_l x_r a b : ℝ) (ρ : ℝ → ℝ) (t : ℝ) : ℝ :=
  x_l + (x_r - x_l) / (b - a) * (ρ t - a)

lemma reparamCentroid_def (x_l x_r a b : ℝ) (ρ : ℝ → ℝ) :
    reparamCentroid x_l x_r a b ρ = fun t ↦ x_l + (x_r - x_l) / (b - a) * (ρ t - a) := by rfl

@[grind =]
lemma reparamCentroid_apply (x_l x_r a b : ℝ) (ρ : ℝ → ℝ) (t : ℝ) :
    reparamCentroid x_l x_r a b ρ t = x_l + (x_r - x_l) / (b - a) * (ρ t - a) := by rfl

/-- Adaptive centroid reparameterization mapping an unconstrained parameter $t \in \mathbb{R}$
into $(x_l, x_r)$ via Mathlib's `Real.sigmoid` (Section 4.1, `arxiv.tex:255-265`, with
$a = 0, b = 1$): $c(t) = x_l + (x_r - x_l)\,\sigma(t)$. -/
noncomputable def adaptiveCentroid (x_l x_r t : ℝ) : ℝ :=
  x_l + (x_r - x_l) * Real.sigmoid t

lemma adaptiveCentroid_def (x_l x_r : ℝ) :
    adaptiveCentroid x_l x_r = fun t ↦ x_l + (x_r - x_l) * Real.sigmoid t := by rfl

@[grind =]
lemma adaptiveCentroid_apply (x_l x_r t : ℝ) :
    adaptiveCentroid x_l x_r t = x_l + (x_r - x_l) * Real.sigmoid t := by rfl

/-- Explicit logit inverse of `adaptiveCentroid x_l x_r` on $(x_l, x_r)$:
$t(c) = \log((c - x_l) / (x_r - c))$. -/
noncomputable def adaptiveCentroidInv (x_l x_r c : ℝ) : ℝ :=
  Real.log ((c - x_l) / (x_r - c))

lemma adaptiveCentroidInv_def (x_l x_r : ℝ) :
    adaptiveCentroidInv x_l x_r = fun c ↦ Real.log ((c - x_l) / (x_r - c)) := by rfl

@[grind =]
lemma adaptiveCentroidInv_apply (x_l x_r c : ℝ) :
    adaptiveCentroidInv x_l x_r c = Real.log ((c - x_l) / (x_r - c)) := by rfl

/-- Default $\tanh$-based adaptive centroid reparameterization (Section 4.1, `arxiv.tex:255-265`,
with $a = -1, b = 1, \rho = \tanh$):
$c_{\tanh}(t) = x_l + (x_r - x_l)\,\frac{1 + \tanh(t)}{2}$. -/
noncomputable def tanhCentroid (x_l x_r t : ℝ) : ℝ :=
  x_l + (x_r - x_l) * ((1 + Real.tanh t) / 2)

lemma tanhCentroid_def (x_l x_r : ℝ) :
    tanhCentroid x_l x_r = fun t ↦ x_l + (x_r - x_l) * ((1 + Real.tanh t) / 2) := by rfl

@[grind =]
lemma tanhCentroid_apply (x_l x_r t : ℝ) :
    tanhCentroid x_l x_r t = x_l + (x_r - x_l) * ((1 + Real.tanh t) / 2) := by rfl

/-- Adaptive smoothness reparameterization $\sigma(s) = \exp(s)$ mapping an unconstrained real
parameter $s \in \mathbb{R}$ onto $(0, \infty)$ (`arxiv.tex` Section 4.2 (line 281)). -/
noncomputable def adaptiveSmoothness (s : ℝ) : ℝ := Real.exp s

lemma adaptiveSmoothness_def : adaptiveSmoothness = Real.exp := by rfl

@[grind =]
lemma adaptiveSmoothness_apply (s : ℝ) : adaptiveSmoothness s = Real.exp s := by rfl

/-- A shared-grid Free-RBF-KAN layer with grid domain bounds `x_l, x_r : ℝ` and unconstrained
trainable weights `w`, pre-sigmoid centroid parameters `t : Fin N → ℝ`, and log-smoothness
parameters `s : Fin N → ℝ` (Sections 4.1–4.2). -/
@[ext]
structure FreeRbfKanLayer (d_in d_out N : ℕ) where
  /-- Left endpoint $x_l$ of the centroid grid interval $(x_l, x_r)$. -/
  x_l : ℝ
  /-- Right endpoint $x_r$ of the centroid grid interval $(x_l, x_r)$. -/
  x_r : ℝ
  /-- RBF linear combination weights $w_{j,i,n}$. -/
  w : Fin d_out → Fin d_in → Fin N → ℝ
  /-- Unconstrained trainable centroid parameters $t_n \in \mathbb{R}$. -/
  t : Fin N → ℝ
  /-- Unconstrained trainable log-smoothness parameters $s_n \in \mathbb{R}$. -/
  s : Fin N → ℝ

/-- Conversion of a `FreeRbfKanLayer` to its underlying `RbfKanLayer` by applying
`adaptiveCentroid L.x_l L.x_r` to `L.t` and `adaptiveSmoothness` to `L.s`. -/
noncomputable def FreeRbfKanLayer.toRbfKanLayer {d_in d_out N : ℕ}
    (L : FreeRbfKanLayer d_in d_out N) : RbfKanLayer d_in d_out N where
  w := L.w
  c := fun n ↦ adaptiveCentroid L.x_l L.x_r (L.t n)
  σ := fun n ↦ adaptiveSmoothness (L.s n)

@[simp, grind =]
lemma FreeRbfKanLayer.toRbfKanLayer_w {d_in d_out N : ℕ}
    (L : FreeRbfKanLayer d_in d_out N) : L.toRbfKanLayer.w = L.w := by rfl

@[simp, grind =]
lemma FreeRbfKanLayer.toRbfKanLayer_c {d_in d_out N : ℕ}
    (L : FreeRbfKanLayer d_in d_out N) (n : Fin N) :
    L.toRbfKanLayer.c n = adaptiveCentroid L.x_l L.x_r (L.t n) := by rfl

@[simp, grind =]
lemma FreeRbfKanLayer.toRbfKanLayer_σ {d_in d_out N : ℕ}
    (L : FreeRbfKanLayer d_in d_out N) (n : Fin N) :
    L.toRbfKanLayer.σ n = Real.exp (L.s n) := by rfl

/-- Forward evaluation of a `FreeRbfKanLayer` with kernel `K` on `x : Fin d_in → ℝ`. -/
noncomputable def FreeRbfKanLayer.eval {d_in d_out N : ℕ}
    (L : FreeRbfKanLayer d_in d_out N) (K : ℝ → ℝ) (x : Fin d_in → ℝ) : Fin d_out → ℝ :=
  L.toRbfKanLayer.eval K x

lemma FreeRbfKanLayer.eval_def {d_in d_out N : ℕ}
    (L : FreeRbfKanLayer d_in d_out N) (K : ℝ → ℝ) (x : Fin d_in → ℝ) :
    L.eval K x = L.toRbfKanLayer.eval K x := by rfl

@[simp, grind =]
lemma FreeRbfKanLayer.eval_apply {d_in d_out N : ℕ}
    (L : FreeRbfKanLayer d_in d_out N) (K : ℝ → ℝ) (x : Fin d_in → ℝ) (j : Fin d_out) :
    L.eval K x j =
      ∑ i : Fin d_in, ∑ n : Fin N,
        L.w j i n * K ((x i - adaptiveCentroid L.x_l L.x_r (L.t n)) / Real.exp (L.s n)) := by
  simp [FreeRbfKanLayer.eval_def]

/-- Inverse reparameterization constructing a `FreeRbfKanLayer` from any `RbfKanLayer` and domain
bounds `x_l, x_r`. -/
noncomputable def RbfKanLayer.toFreeRbfKanLayer {d_in d_out N : ℕ}
    (x_l x_r : ℝ) (M : RbfKanLayer d_in d_out N) : FreeRbfKanLayer d_in d_out N where
  x_l := x_l
  x_r := x_r
  w := M.w
  t := fun n ↦ adaptiveCentroidInv x_l x_r (M.c n)
  s := fun n ↦ Real.log (M.σ n)

@[simp, grind =]
lemma RbfKanLayer.toFreeRbfKanLayer_x_l {d_in d_out N : ℕ}
    (x_l x_r : ℝ) (M : RbfKanLayer d_in d_out N) :
    (M.toFreeRbfKanLayer x_l x_r).x_l = x_l := by rfl

@[simp, grind =]
lemma RbfKanLayer.toFreeRbfKanLayer_x_r {d_in d_out N : ℕ}
    (x_l x_r : ℝ) (M : RbfKanLayer d_in d_out N) :
    (M.toFreeRbfKanLayer x_l x_r).x_r = x_r := by rfl

@[simp, grind =]
lemma RbfKanLayer.toFreeRbfKanLayer_w {d_in d_out N : ℕ}
    (x_l x_r : ℝ) (M : RbfKanLayer d_in d_out N) :
    (M.toFreeRbfKanLayer x_l x_r).w = M.w := by rfl

@[simp, grind =]
lemma RbfKanLayer.toFreeRbfKanLayer_t {d_in d_out N : ℕ}
    (x_l x_r : ℝ) (M : RbfKanLayer d_in d_out N) (n : Fin N) :
    (M.toFreeRbfKanLayer x_l x_r).t n = adaptiveCentroidInv x_l x_r (M.c n) := by rfl

@[simp, grind =]
lemma RbfKanLayer.toFreeRbfKanLayer_s {d_in d_out N : ℕ}
    (x_l x_r : ℝ) (M : RbfKanLayer d_in d_out N) (n : Fin N) :
    (M.toFreeRbfKanLayer x_l x_r).s n = Real.log (M.σ n) := by rfl

/-- Per-edge unconstrained Free-RBF-KAN layer corresponding directly to Table 1 (`\label{tbl:param}`
and Eq. (2) `\label{eq:rbfkan}`), with per-edge weights `w`, unconstrained $\tanh$ centroid
parameters `t j i n`, and unconstrained log-smoothness parameters `s j i n`. -/
@[ext]
structure PerEdgeFreeRbfKanLayer (d_in d_out N : ℕ) where
  /-- Left endpoint $x_l$ of the centroid grid interval $(x_l, x_r)$. -/
  x_l : ℝ
  /-- Right endpoint $x_r$ of the centroid grid interval $(x_l, x_r)$. -/
  x_r : ℝ
  /-- Per-edge RBF weights $\omega_{j,i,n}$. -/
  w : Fin d_out → Fin d_in → Fin N → ℝ
  /-- Per-edge unconstrained centroid parameters $\tilde{c}_{j,i,n} \in \mathbb{R}$. -/
  t : Fin d_out → Fin d_in → Fin N → ℝ
  /-- Per-edge unconstrained log-smoothness parameters $\tilde{\sigma}_{j,i,n} \in \mathbb{R}$. -/
  s : Fin d_out → Fin d_in → Fin N → ℝ

/-- Conversion of a `PerEdgeFreeRbfKanLayer` to its underlying `GeneralRbfKanLayer` using the
default $\tanh$ centroid reparameterization (Section 4.1) and exponential smoothness
reparameterization (Section 4.2). -/
noncomputable def PerEdgeFreeRbfKanLayer.toGeneralRbfKanLayer {d_in d_out N : ℕ}
    (L : PerEdgeFreeRbfKanLayer d_in d_out N) : GeneralRbfKanLayer d_in d_out N where
  w := L.w
  c := fun j i n ↦ tanhCentroid L.x_l L.x_r (L.t j i n)
  σ := fun j i n ↦ Real.exp (L.s j i n)

@[simp, grind =]
lemma PerEdgeFreeRbfKanLayer.toGeneralRbfKanLayer_w {d_in d_out N : ℕ}
    (L : PerEdgeFreeRbfKanLayer d_in d_out N) : L.toGeneralRbfKanLayer.w = L.w := by rfl

@[simp, grind =]
lemma PerEdgeFreeRbfKanLayer.toGeneralRbfKanLayer_c {d_in d_out N : ℕ}
    (L : PerEdgeFreeRbfKanLayer d_in d_out N) (j : Fin d_out) (i : Fin d_in) (n : Fin N) :
    L.toGeneralRbfKanLayer.c j i n = tanhCentroid L.x_l L.x_r (L.t j i n) := by rfl

@[simp, grind =]
lemma PerEdgeFreeRbfKanLayer.toGeneralRbfKanLayer_σ {d_in d_out N : ℕ}
    (L : PerEdgeFreeRbfKanLayer d_in d_out N) (j : Fin d_out) (i : Fin d_in) (n : Fin N) :
    L.toGeneralRbfKanLayer.σ j i n = Real.exp (L.s j i n) := by rfl

/-- Forward evaluation of a `PerEdgeFreeRbfKanLayer` with kernel `K`. -/
noncomputable def PerEdgeFreeRbfKanLayer.eval {d_in d_out N : ℕ}
    (L : PerEdgeFreeRbfKanLayer d_in d_out N) (K : ℝ → ℝ) (x : Fin d_in → ℝ) : Fin d_out → ℝ :=
  L.toGeneralRbfKanLayer.eval K x

lemma PerEdgeFreeRbfKanLayer.eval_def {d_in d_out N : ℕ}
    (L : PerEdgeFreeRbfKanLayer d_in d_out N) (K : ℝ → ℝ) (x : Fin d_in → ℝ) :
    L.eval K x = L.toGeneralRbfKanLayer.eval K x := by rfl

@[simp, grind =]
lemma PerEdgeFreeRbfKanLayer.eval_apply {d_in d_out N : ℕ}
    (L : PerEdgeFreeRbfKanLayer d_in d_out N) (K : ℝ → ℝ) (x : Fin d_in → ℝ) (j : Fin d_out) :
    L.eval K x j =
      ∑ i : Fin d_in, ∑ n : Fin N,
        L.w j i n * K ((x i - tanhCentroid L.x_l L.x_r (L.t j i n)) / Real.exp (L.s j i n)) := by
  simp [PerEdgeFreeRbfKanLayer.eval_def]

/-- Inverse reparameterization constructing a `PerEdgeFreeRbfKanLayer` from any
`GeneralRbfKanLayer` and domain bounds `x_l, x_r`. -/
noncomputable def GeneralRbfKanLayer.toPerEdgeFreeRbfKanLayer {d_in d_out N : ℕ}
    (x_l x_r : ℝ) (M : GeneralRbfKanLayer d_in d_out N) : PerEdgeFreeRbfKanLayer d_in d_out N where
  x_l := x_l
  x_r := x_r
  w := M.w
  t := fun j i n ↦ adaptiveCentroidInv x_l x_r (M.c j i n) / 2
  s := fun j i n ↦ Real.log (M.σ j i n)

@[simp, grind =]
lemma GeneralRbfKanLayer.toPerEdgeFreeRbfKanLayer_x_l {d_in d_out N : ℕ}
    (x_l x_r : ℝ) (M : GeneralRbfKanLayer d_in d_out N) :
    (M.toPerEdgeFreeRbfKanLayer x_l x_r).x_l = x_l := by rfl

@[simp, grind =]
lemma GeneralRbfKanLayer.toPerEdgeFreeRbfKanLayer_x_r {d_in d_out N : ℕ}
    (x_l x_r : ℝ) (M : GeneralRbfKanLayer d_in d_out N) :
    (M.toPerEdgeFreeRbfKanLayer x_l x_r).x_r = x_r := by rfl

@[simp, grind =]
lemma GeneralRbfKanLayer.toPerEdgeFreeRbfKanLayer_w {d_in d_out N : ℕ}
    (x_l x_r : ℝ) (M : GeneralRbfKanLayer d_in d_out N) :
    (M.toPerEdgeFreeRbfKanLayer x_l x_r).w = M.w := by rfl

@[simp, grind =]
lemma GeneralRbfKanLayer.toPerEdgeFreeRbfKanLayer_t {d_in d_out N : ℕ}
    (x_l x_r : ℝ) (M : GeneralRbfKanLayer d_in d_out N) (j : Fin d_out) (i : Fin d_in)
    (n : Fin N) :
    (M.toPerEdgeFreeRbfKanLayer x_l x_r).t j i n = adaptiveCentroidInv x_l x_r (M.c j i n) / 2 := by
  rfl

@[simp, grind =]
lemma GeneralRbfKanLayer.toPerEdgeFreeRbfKanLayer_s {d_in d_out N : ℕ}
    (x_l x_r : ℝ) (M : GeneralRbfKanLayer d_in d_out N) (j : Fin d_out) (i : Fin d_in)
    (n : Fin N) :
    (M.toPerEdgeFreeRbfKanLayer x_l x_r).s j i n = Real.log (M.σ j i n) := by rfl

end Papers.arxiv_2601_07760
