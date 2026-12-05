module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni S. Alberti, Damiana Lazzaro,
   Serena Morigi, Matteo Santacesaria, Shibo Wang, "Diffusion Graph Posterior Sampling for
   Nonlinear Inverse Problems with Application to Electrical Impedance Tomography",
   arXiv:2605.19621 (v1), https://arxiv.org/abs/2605.19621v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Transformer.Architecture
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Graph-Based Unconditional Score Network (Multi-Scale DGN)

This module formalizes the multi-scale denoising graph neural network $\mathrm{DGN}_\theta$ from
Section 5 of Alberti, Lazzaro, Morigi, Santacesaria, and Wang
(`arXiv:2605.19621v1`), approximating the score $\varepsilon_\theta(x_t, t) \approx
\nabla_{x_t} \log p_t(x_t)$ directly on unstructured triangular meshes.

## Main declarations

- **SELU activation and concatenation**: `Papers.arxiv_2605_19621.selu`,
  `Papers.arxiv_2605_19621.continuous_selu`, `Papers.arxiv_2605_19621.selu_of_pos`,
  `Papers.arxiv_2605_19621.selu_zero`, `Papers.arxiv_2605_19621.seluVec`,
  `Papers.arxiv_2605_19621.concat2`, `Papers.arxiv_2605_19621.concat3`.
- **Positional time and graph input embeddings**: `Papers.arxiv_2605_19621.sinusoidalPE`,
  `Papers.arxiv_2605_19621.continuous_sinusoidalPE`, `Papers.arxiv_2605_19621.TimeEmbedParams`,
  `Papers.arxiv_2605_19621.timeEmbedding`, `Papers.arxiv_2605_19621.GraphState`,
  `Papers.arxiv_2605_19621.InputEmbedParams`, `Papers.arxiv_2605_19621.graphInputEmbed`.
- **Edge/node kernels and graph convolution blocks**: `Papers.arxiv_2605_19621.EdgeKernelParams`,
  `Papers.arxiv_2605_19621.edgeConvKernel`, `Papers.arxiv_2605_19621.NodeKernelParams`,
  `Papers.arxiv_2605_19621.nodeConvKernel`, `Papers.arxiv_2605_19621.GraphConvLayerParams`,
  `Papers.arxiv_2605_19621.graphConvLayer`, `Papers.arxiv_2605_19621.GraphConvBlockParams`,
  `Papers.arxiv_2605_19621.graphConvBlock`.
- **Multi-scale GU-Net and $\mathrm{DGN}_\theta$**: `Papers.arxiv_2605_19621.guNetEncodeStep`,
  `Papers.arxiv_2605_19621.guNetCoarseStep`, `Papers.arxiv_2605_19621.guNetDecodeStep`,
  `Papers.arxiv_2605_19621.GraphHierarchy`, `Papers.arxiv_2605_19621.GUNetParams`,
  `Papers.arxiv_2605_19621.DGNParams`, `Papers.arxiv_2605_19621.dgnScoreNetwork`,
  `Papers.arxiv_2605_19621.dgnScoreNetwork_twoScale_eq`.
- **2-scale triangle-mesh witness**: `Papers.arxiv_2605_19621.fineTriangleMesh`,
  `Papers.arxiv_2605_19621.coarseTriangleMesh`,
  `Papers.arxiv_2605_19621.exists_twoScaleTriangleDGN`.

## Source correspondence

From `arxiv.tex`:

- `\label{eq:dgneq}`, `\label{eq:dgn}` (`arxiv.tex:616-673`): `GraphHierarchy`, `GUNetParams`,
  `guNetEncodeStep`, `guNetCoarseStep`, `guNetDecodeStep`, `guNetEval`, `graphOutputEmbed`,
  `DGNParams`, `dgnScoreNetwork`, `dgnScoreNetwork_twoScale_eq`.
- `\label{eq:temb}` (`arxiv.tex:632-644`): `selu`, `sinusoidalPE`, `TimeEmbedParams`,
  `timeEmbedding`, `GraphState`, `InputEmbedParams`, `GraphInputEmbedding`, `graphInputEmbed`.
- `\label{eq:edge_update}`, `\label{eq:node_update}` (`arxiv.tex:675-695`): `EdgeKernelParams`,
  `edgeConvKernel`, `NodeKernelParams`, `nodeConvKernel`, `incomingEdgeSum`, `graphConvLayer`,
  `graphConvBlock`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_19621

/-! ### 1. SELU Activation and Feature Concatenation -/

section ActivationAndConcat

/-- Scaled Exponential Linear Unit (SELU) activation
$\phi(z) = \lambda z$ for $z > 0$ and $\phi(z) = \lambda \alpha (e^z - 1)$ for $z \le 0$. -/
noncomputable def selu (lam alpha z : ℝ) : ℝ :=
  lam * if 0 < z then z else alpha * (Real.exp z - 1)

lemma selu_def (lam alpha z : ℝ) :
    selu lam alpha z = lam * if 0 < z then z else alpha * (Real.exp z - 1) := rfl

lemma selu_of_pos (lam alpha : ℝ) {z : ℝ} (hz : 0 < z) :
    selu lam alpha z = lam * z := by
  rw [selu_def, ite_eq_left_iff.mpr fun h ↦ absurd hz h]

lemma selu_of_nonpos (lam alpha : ℝ) {z : ℝ} (hz : z ≤ 0) :
    selu lam alpha z = lam * (alpha * (Real.exp z - 1)) := by
  rw [selu_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hz)]

@[simp, grind =]
lemma selu_zero (lam alpha : ℝ) : selu lam alpha 0 = 0 := by
  rw [selu_of_nonpos lam alpha le_rfl, Real.exp_zero, sub_self, mul_zero, mul_zero]

lemma selu_eq_max_min (lam alpha z : ℝ) :
    selu lam alpha z = lam * (max 0 z + alpha * (Real.exp (min 0 z) - 1)) := by
  rcases lt_or_ge 0 z with hz | hz
  · rw [selu_of_pos lam alpha hz, max_eq_right hz.le, min_eq_left hz.le, Real.exp_zero, sub_self,
      mul_zero, add_zero]
  · rw [selu_of_nonpos lam alpha hz, max_eq_left hz, min_eq_right hz, zero_add]

/-- The SELU activation `selu lam alpha` is continuous on `ℝ` for all `lam, alpha`. -/
theorem continuous_selu (lam alpha : ℝ) : Continuous (selu lam alpha) := by
  have h : selu lam alpha = fun z ↦ lam * (max 0 z + alpha * (Real.exp (min 0 z) - 1)) :=
    funext (selu_eq_max_min lam alpha)
  rw [h]; fun_prop

/-- Coordinatewise SELU activation on `Fin d → ℝ`. -/
noncomputable def seluVec (lam alpha : ℝ) {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ :=
  NeuralNetwork.multidimAct (selu lam alpha) x

@[simp, grind =]
lemma seluVec_apply (lam alpha : ℝ) {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    seluVec lam alpha x i = selu lam alpha (x i) := rfl

/-- Coordinatewise SELU activation is continuous on `Fin d → ℝ`. -/
theorem continuous_seluVec (lam alpha : ℝ) {d : ℕ} :
    Continuous (seluVec lam alpha (d := d)) :=
  NeuralNetwork.continuous_multidimAct (continuous_selu lam alpha)

/-- Concatenation `[a | b] ∈ ℝ^{2 F_h}` of two feature vectors `a, b ∈ ℝ^{F_h}`. -/
def concat2 {Fh : ℕ} (a b : Fin Fh → ℝ) : Fin (2 * Fh) → ℝ :=
  NeuralNetwork.castVec (two_mul Fh) (Fin.append a b)

/-- Concatenation `[e | v_i | v_j] ∈ ℝ^{3 F_h}` of three feature vectors in `ℝ^{F_h}`. -/
def concat3 {Fh : ℕ} (e vi vj : Fin Fh → ℝ) : Fin (3 * Fh) → ℝ :=
  NeuralNetwork.castVec (by omega) (Fin.append (Fin.append e vi) vj)

end ActivationAndConcat

/-! ### 2. Sinusoidal Positional Encoding, Time Embedding, and Input Embedding -/

section InputEmbedding

/-- Sinusoidal positional encoding $\mathrm{PE}(t) \in \mathbb{R}^{2 d_{\mathrm{half}}}$ of
diffusion time $t \in \mathbb{R}$. -/
noncomputable def sinusoidalPE (dHalf : ℕ) (t : ℝ) : Fin (2 * dHalf) → ℝ :=
  fun k ↦
    let freq : ℝ := (10000 : ℝ) ^ (-((k.val / 2 : ℕ) : ℝ) / (dHalf : ℝ))
    if k.val % 2 = 0 then Real.sin (t * freq) else Real.cos (t * freq)

/-- Sinusoidal positional encoding `sinusoidalPE dHalf` is continuous in `t : ℝ`. -/
theorem continuous_sinusoidalPE (dHalf : ℕ) : Continuous (sinusoidalPE dHalf) := by
  refine continuous_pi fun k ↦ ?_
  dsimp only [sinusoidalPE]
  split_ifs <;> fun_prop

/-- Learnable linear projections $(W_t, W_{\mathrm{proj}}^t)$ for the diffusion time embedding. -/
structure TimeEmbedParams (dHalf Fh : ℕ) where
  /-- Linear projection $W_t \in \mathbb{R}^{F_h \times 2 d_{\mathrm{half}}}$. -/
  wTime : Matrix (Fin Fh) (Fin (2 * dHalf)) ℝ
  /-- Hidden-space projection $W_{\mathrm{proj}}^t \in \mathbb{R}^{F_h \times F_h}$. -/
  wProj : Matrix (Fin Fh) (Fin Fh) ℝ

/-- Diffusion time embedding $t_{\mathrm{emb}} = W_{\mathrm{proj}}^t \phi(W_t \mathrm{PE}(t))$
mapping $t \in \mathbb{R}$ into $\mathbb{R}^{F_h}$. -/
noncomputable def timeEmbedding {dHalf Fh : ℕ} (P : TimeEmbedParams dHalf Fh)
    (lam alpha t : ℝ) : Fin Fh → ℝ :=
  P.wProj.mulVec (seluVec lam alpha (P.wTime.mulVec (sinusoidalPE dHalf t)))

/-- Hidden node and directed-edge feature state $(V, E)$ on $G = (\mathcal{V}, \mathcal{E})$. -/
structure GraphState {N : ℕ} (G : SimpleGraph (Fin N)) (Fh : ℕ) where
  /-- Node feature field $V = \{v_i \in \mathbb{R}^{F_h} \mid i \in \mathcal{V}\}$. -/
  nodes : Fin N → Fin Fh → ℝ
  /-- Edge feature field $E = \{e_{i,j} \in \mathbb{R}^{F_h} \mid (i,j) \in \mathcal{E}\}$. -/
  edges : G.Dart → Fin Fh → ℝ

/-- Learnable parameters of the input feature embedding operator $\mathcal{E}_{\mathrm{in}}$. -/
structure InputEmbedParams (dHalf Fh : ℕ) where
  /-- Time embedding projection matrices $(W_t, W_{\mathrm{proj}}^t)$. -/
  timeParams : TimeEmbedParams dHalf Fh
  /-- Scalar node feature encoder $W_n \in \mathbb{R}^{F_h \times 1}$. -/
  wNode : Fin Fh → ℝ
  /-- Concatenated node-time projection $W_{\mathrm{proj}}^n \in \mathbb{R}^{F_h \times 2F_h}$. -/
  wProjNode : Matrix (Fin Fh) (Fin (2 * Fh)) ℝ
  /-- Physical edge-length encoder $W_{\mathrm{proj}}^e \in \mathbb{R}^{F_h \times 1}$. -/
  wProjEdge : Fin Fh → ℝ

/-- Output triple $(t_{\mathrm{emb}}, V, E)$ produced by $\mathcal{E}_{\mathrm{in}}(x_t, t)$. -/
structure GraphInputEmbedding {N : ℕ} (G : SimpleGraph (Fin N)) (Fh : ℕ) where
  /-- Embedded diffusion time vector $t_{\mathrm{emb}} \in \mathbb{R}^{F_h}$. -/
  timeEmb : Fin Fh → ℝ
  /-- Initial hidden node and edge feature state $(V, E)$ on $G$. -/
  state : GraphState G Fh

/-- Input embedding operator $\mathcal{E}_{\mathrm{in}}$ mapping node signal $x_t \in \mathbb{R}^N$,
physical edge lengths $|\mathrm{edge}_{i,j}|$, and time $t \in \mathbb{R}$ to
$(t_{\mathrm{emb}}, V, E)$ via $v_i = W_{\mathrm{proj}}^n \phi([W_n x_t^i \mid t_{\mathrm{emb}}])$
and $e_{i,j} = W_{\mathrm{proj}}^e |\mathrm{edge}_{i,j}|$. -/
noncomputable def graphInputEmbed {N dHalf Fh : ℕ} (G : SimpleGraph (Fin N))
    (P : InputEmbedParams dHalf Fh) (lam alpha : ℝ)
    (x : Fin N → ℝ) (edgeLen : G.Dart → ℝ) (t : ℝ) : GraphInputEmbedding G Fh :=
  let tEmb := timeEmbedding P.timeParams lam alpha t
  { timeEmb := tEmb
    state :=
      { nodes := fun i ↦ P.wProjNode.mulVec (seluVec lam alpha (concat2 (x i • P.wNode) tEmb))
        edges := fun d ↦ edgeLen d • P.wProjEdge } }

end InputEmbedding

/-! ### 3. Edge and Node Convolutional Kernels and Graph Convolutional Blocks -/

section GraphConvolution

/-- Parameter set $\Theta_e = \{W_e^{(1)}, b_e^{(1)}, W_e^{(2)}, b_e^{(2)}, \mathrm{LN}_e\}$ of the
edge convolutional kernel $\sigma_{\mathrm{edge}}$ acting on $y_e \in \mathbb{R}^{3 F_h}$. -/
structure EdgeKernelParams (Fh : ℕ) where
  /-- Affine layer normalization on concatenated edge-endpoint features in $\mathbb{R}^{3 F_h}$. -/
  norm : NeuralNetwork.LayerNormAffine (3 * Fh)
  /-- First affine layer $y \mapsto W_e^{(1)} y + b_e^{(1)}$ from $3F_h$ to $F_h$. -/
  layer1 : NeuralNetwork.AffineLayer (3 * Fh) Fh
  /-- Second affine layer $y \mapsto W_e^{(2)} y + b_e^{(2)}$ from $F_h$ to $F_h$. -/
  layer2 : NeuralNetwork.AffineLayer Fh Fh

/-- Edge convolutional kernel
$\sigma_{\mathrm{edge}}(y_e; \Theta_e) = \phi(W_e^{(2)} \phi(W_e^{(1)} \mathrm{LN}(y_e) + b_e^{(1)})
+ b_e^{(2)})$ built on `NeuralNetwork.LayerNormAffine (3 * Fh)`. -/
noncomputable def edgeConvKernel {Fh : ℕ} (P : EdgeKernelParams Fh)
    (eps lam alpha : ℝ) (y : Fin (3 * Fh) → ℝ) : Fin Fh → ℝ :=
  seluVec lam alpha (P.layer2.eval (seluVec lam alpha (P.layer1.eval (P.norm.eval eps y))))

/-- The edge convolutional kernel `edgeConvKernel` is continuous whenever `0 < eps`. -/
theorem continuous_edgeConvKernel {Fh : ℕ} (P : EdgeKernelParams Fh)
    {eps : ℝ} (heps : 0 < eps) (lam alpha : ℝ) :
    Continuous (edgeConvKernel P eps lam alpha) :=
  (continuous_seluVec lam alpha).comp <| P.layer2.continuous_eval.comp <|
    (continuous_seluVec lam alpha).comp <| P.layer1.continuous_eval.comp
      (P.norm.contDiff_eval heps (r := 0)).continuous

/-- Parameter set $\Theta_v = \{W_v^{(1)}, b_v^{(1)}, W_v^{(2)}, b_v^{(2)}, \mathrm{LN}_v\}$ of the
node convolutional kernel $\sigma_{\mathrm{node}}$ acting on $y_v \in \mathbb{R}^{2 F_h}$. -/
structure NodeKernelParams (Fh : ℕ) where
  /-- Affine layer normalization on concatenated node-neighborhood features in
  $\mathbb{R}^{2 F_h}$. -/
  norm : NeuralNetwork.LayerNormAffine (2 * Fh)
  /-- First affine layer $y \mapsto W_v^{(1)} y + b_v^{(1)}$ from $2F_h$ to $F_h$. -/
  layer1 : NeuralNetwork.AffineLayer (2 * Fh) Fh
  /-- Second affine layer $y \mapsto W_v^{(2)} y + b_v^{(2)}$ from $F_h$ to $F_h$. -/
  layer2 : NeuralNetwork.AffineLayer Fh Fh

/-- Node convolutional kernel
$\sigma_{\mathrm{node}}(y_v; \Theta_v) = \phi(W_v^{(2)} \phi(W_v^{(1)} \mathrm{LN}(y_v) + b_v^{(1)})
+ b_v^{(2)})$ built on `NeuralNetwork.LayerNormAffine (2 * Fh)`. -/
noncomputable def nodeConvKernel {Fh : ℕ} (P : NodeKernelParams Fh)
    (eps lam alpha : ℝ) (y : Fin (2 * Fh) → ℝ) : Fin Fh → ℝ :=
  seluVec lam alpha (P.layer2.eval (seluVec lam alpha (P.layer1.eval (P.norm.eval eps y))))

/-- The node convolutional kernel `nodeConvKernel` is continuous whenever `0 < eps`. -/
theorem continuous_nodeConvKernel {Fh : ℕ} (P : NodeKernelParams Fh)
    {eps : ℝ} (heps : 0 < eps) (lam alpha : ℝ) :
    Continuous (nodeConvKernel P eps lam alpha) :=
  (continuous_seluVec lam alpha).comp <| P.layer2.continuous_eval.comp <|
    (continuous_seluVec lam alpha).comp <| P.layer1.continuous_eval.comp
      (P.norm.contDiff_eval heps (r := 0)).continuous

/-- Incoming neighborhood edge aggregation $\bar{e}_j = \sum_{i \in \mathfrak{N}_j} e_{ij} \in
\mathbb{R}^{F_h}$ at vertex $j \in \mathcal{V}$. -/
def incomingEdgeSum {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] {Fh : ℕ}
    (edges : G.Dart → Fin Fh → ℝ) (j : Fin N) : Fin Fh → ℝ :=
  ∑ i ∈ (G.neighborFinset j).attach,
    edges ⟨(i.1, j), ((G.mem_neighborFinset j i.1).mp i.2).symm⟩

/-- Learnable parameters $(W_e, W_v, \Theta_e, \Theta_v)$ of a single graph convolutional layer
$\mathcal{C}_k$. -/
structure GraphConvLayerParams (Fh : ℕ) where
  /-- Residual linear weight matrix $W_e \in \mathbb{R}^{F_h \times F_h}$ on edges. -/
  wEdge : Matrix (Fin Fh) (Fin Fh) ℝ
  /-- Residual linear weight matrix $W_v \in \mathbb{R}^{F_h \times F_h}$ on nodes. -/
  wNode : Matrix (Fin Fh) (Fin Fh) ℝ
  /-- Edge kernel parameters $\Theta_e$. -/
  edgeKernel : EdgeKernelParams Fh
  /-- Node kernel parameters $\Theta_v$. -/
  nodeKernel : NodeKernelParams Fh

/-- Single graph convolutional layer $\mathcal{C}_k$ updating edges via
$e'_{ij} = W_e e_{ij} + \sigma_{\mathrm{edge}}([e_{ij} \mid v_i \mid v_j]; \Theta_e)$, aggregating
$\bar{e}_j = \sum_{i \in \mathfrak{N}_j} e'_{ij}$, and updating nodes via
$v'_j = W_v v_j + \sigma_{\mathrm{node}}([\bar{e}_j \mid v_j]; \Theta_v)$. -/
noncomputable def graphConvLayer {N Fh : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (P : GraphConvLayerParams Fh) (eps lam alpha : ℝ) (S : GraphState G Fh) :
    GraphState G Fh :=
  let edges' : G.Dart → Fin Fh → ℝ := fun d ↦
    P.wEdge.mulVec (S.edges d) +
      edgeConvKernel P.edgeKernel eps lam alpha
        (concat3 (S.edges d) (S.nodes d.fst) (S.nodes d.snd))
  let eBar : Fin N → Fin Fh → ℝ := incomingEdgeSum G edges'
  let nodes' : Fin N → Fin Fh → ℝ := fun j ↦
    P.wNode.mulVec (S.nodes j) +
      nodeConvKernel P.nodeKernel eps lam alpha (concat2 (eBar j) (S.nodes j))
  { nodes := nodes', edges := edges' }

/-- Parameter pair $(\mathcal{C}_k^{(1)}, \mathcal{C}_k^{(2)})$ of a two-layer spatial graph
convolution block $\mathcal{G}_k = \mathcal{C}_k^{(2)} \circ \mathcal{C}_k^{(1)}$. -/
structure GraphConvBlockParams (Fh : ℕ) where
  /-- First graph convolutional layer $\mathcal{C}_k^{(1)}$. -/
  layer1 : GraphConvLayerParams Fh
  /-- Second graph convolutional layer $\mathcal{C}_k^{(2)}$. -/
  layer2 : GraphConvLayerParams Fh

/-- Two-layer spatial graph convolution block $\mathcal{G}_k = \mathcal{C}_k^{(2)} \circ
\mathcal{C}_k^{(1)}$. -/
noncomputable def graphConvBlock {N Fh : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (B : GraphConvBlockParams Fh) (eps lam alpha : ℝ) (S : GraphState G Fh) :
    GraphState G Fh :=
  graphConvLayer G B.layer2 eps lam alpha (graphConvLayer G B.layer1 eps lam alpha S)

end GraphConvolution

/-! ### 4. Multi-Scale GU-Net Operators and Full $\mathrm{DGN}_\theta$ Score Network -/

section MultiScaleGUNet

/-- Channelwise concatenation `[S₁ | S₂]` of two `GraphState G Fh` states into width `2 * Fh`. -/
def concatGraphStates {N Fh : ℕ} {G : SimpleGraph (Fin N)}
    (S₁ S₂ : GraphState G Fh) : GraphState G (2 * Fh) where
  nodes := fun i ↦ concat2 (S₁.nodes i) (S₂.nodes i)
  edges := fun d ↦ concat2 (S₁.edges d) (S₂.edges d)

/-- Linear fusion matrices $(W_{\mathrm{skip}}^v, W_{\mathrm{skip}}^e)$ projecting concatenated
unpooled and skip features in $\mathbb{R}^{2 F_h}$ back to $\mathbb{R}^{F_h}$. -/
structure SkipFusionParams (Fh : ℕ) where
  /-- Node skip-concatenation projection $W_{\mathrm{skip}}^v \in \mathbb{R}^{F_h \times 2F_h}$. -/
  wNode : Matrix (Fin Fh) (Fin (2 * Fh)) ℝ
  /-- Edge skip-concatenation projection $W_{\mathrm{skip}}^e \in \mathbb{R}^{F_h \times 2F_h}$. -/
  wEdge : Matrix (Fin Fh) (Fin (2 * Fh)) ℝ

/-- Encoding operator $T_k = \mathcal{P}_k \circ \mathcal{G}_k$ ($k < L$), returning the fine
skip-connection state $\mathcal{G}_k(S)$ and pooled coarse state $\mathcal{P}_k(\mathcal{G}_k(S))$.
-/
noncomputable def guNetEncodeStep {N_fine N_coarse Fh : ℕ}
    {G_fine : SimpleGraph (Fin N_fine)} [DecidableRel G_fine.Adj]
    {G_coarse : SimpleGraph (Fin N_coarse)}
    (block : GraphConvBlockParams Fh)
    (pool : GraphState G_fine Fh → GraphState G_coarse Fh)
    (eps lam alpha : ℝ) (S : GraphState G_fine Fh) :
    GraphState G_fine Fh × GraphState G_coarse Fh :=
  let skip := graphConvBlock G_fine block eps lam alpha S
  (skip, pool skip)

/-- Coarsest-level operator $T_L = \mathcal{G}_L$ on the coarsest mesh $G_L$. -/
noncomputable def guNetCoarseStep {N_coarse Fh : ℕ}
    (G_coarse : SimpleGraph (Fin N_coarse)) [DecidableRel G_coarse.Adj]
    (block : GraphConvBlockParams Fh)
    (eps lam alpha : ℝ) (S : GraphState G_coarse Fh) :
    GraphState G_coarse Fh :=
  graphConvBlock G_coarse block eps lam alpha S

/-- Decoding operator $T_k = \mathcal{G}_k \circ \mathcal{U}_k(\cdot, \mathrm{skip})$ ($k > L$):
unpools coarse features, concatenates them with `skip`, projects to $F_h$, and applies
$\mathcal{G}_k$. -/
noncomputable def guNetDecodeStep {N_fine N_coarse Fh : ℕ}
    {G_fine : SimpleGraph (Fin N_fine)} [DecidableRel G_fine.Adj]
    {G_coarse : SimpleGraph (Fin N_coarse)}
    (unpool : GraphState G_coarse Fh → GraphState G_fine Fh)
    (fusion : SkipFusionParams Fh)
    (block : GraphConvBlockParams Fh)
    (eps lam alpha : ℝ)
    (S_coarse : GraphState G_coarse Fh)
    (skip : GraphState G_fine Fh) :
    GraphState G_fine Fh :=
  let cat := concatGraphStates (unpool S_coarse) skip
  let fused : GraphState G_fine Fh :=
    { nodes := fun i ↦ fusion.wNode.mulVec (cat.nodes i)
      edges := fun d ↦ fusion.wEdge.mulVec (cat.edges d) }
  graphConvBlock G_fine block eps lam alpha fused

/-- Output readout parameters $(w_{\mathrm{out}}, b_{\mathrm{out}})$ of $\mathcal{E}_{out}$. -/
structure OutEmbedParams (Fh : ℕ) where
  /-- Linear node readout weights $w_{\mathrm{out}} \in \mathbb{R}^{F_h}$. -/
  wOut : Fin Fh → ℝ
  /-- Scalar readout bias $b_{\mathrm{out}} \in \mathbb{R}$. -/
  bOut : ℝ

/-- Output embedding operator $\mathcal{E}_{out}$ mapping finest-scale node features
$v_i \in \mathbb{R}^{F_h}$ back to scalar noise predictions in $\mathbb{R}^N$. -/
def graphOutputEmbed {N Fh : ℕ} {G : SimpleGraph (Fin N)}
    (P : OutEmbedParams Fh) (S : GraphState G Fh) : Fin N → ℝ :=
  fun i ↦ (∑ f : Fin Fh, P.wOut f * S.nodes i f) + P.bOut

/-- Hierarchy of $L = m + 1$ graphs $\{G_1, \dots, G_L\}$ with finest vertex count $N$ and
strictly decreasing spatial resolutions $|\mathcal{V}_1| > \dots > |\mathcal{V}_L|$. -/
inductive GraphHierarchy : ℕ → ℕ → Type where
  | single {N : ℕ} (G : SimpleGraph (Fin N)) (decAdj : DecidableRel G.Adj) :
      GraphHierarchy 0 N
  | cons {m N_fine N_coarse : ℕ} (G : SimpleGraph (Fin N_fine)) (decAdj : DecidableRel G.Adj)
      (tail : GraphHierarchy m N_coarse) (hRes : N_coarse < N_fine) :
      GraphHierarchy (m + 1) N_fine

/-- Finest mesh $G_1$ at the top of a `GraphHierarchy m N`. -/
@[reducible]
def GraphHierarchy.finestGraph : ∀ {m N : ℕ}, GraphHierarchy m N → SimpleGraph (Fin N)
  | 0, _, .single G _ => G
  | _ + 1, _, .cons G _ _ _ => G

/-- Operator parameters for the $(2L - 1)$-stage multi-scale GU-Net $T_{2L-1} \circ \dots \circ
T_L \circ \dots \circ T_1$ over an $(m + 1)$-level `GraphHierarchy m N`. -/
inductive GUNetParams : ∀ {m N : ℕ}, GraphHierarchy m N → ℕ → Type where
  | coarse {N Fh : ℕ} {G : SimpleGraph (Fin N)} (decAdj : DecidableRel G.Adj)
      (coarseBlock : GraphConvBlockParams Fh) :
      GUNetParams (GraphHierarchy.single G decAdj) Fh
  | scale {m N_fine N_coarse Fh : ℕ} {G : SimpleGraph (Fin N_fine)}
      (decAdj : DecidableRel G.Adj)
      {tail : GraphHierarchy m N_coarse} {hRes : N_coarse < N_fine}
      (encBlock : GraphConvBlockParams Fh)
      (pool : GraphState G Fh → GraphState tail.finestGraph Fh)
      (inner : GUNetParams tail Fh)
      (unpool : GraphState tail.finestGraph Fh → GraphState G Fh)
      (fusion : SkipFusionParams Fh)
      (decBlock : GraphConvBlockParams Fh) :
      GUNetParams (GraphHierarchy.cons G decAdj tail hRes) Fh

/-- Recursive evaluation of the $(2L - 1)$-operator multi-scale GU-Net
$T_{2L-1} \circ \dots \circ T_L \circ \dots \circ T_1$. -/
noncomputable def guNetEval : ∀ {m N Fh : ℕ} {H : GraphHierarchy m N},
    GUNetParams H Fh → ℝ → ℝ → ℝ → GraphState H.finestGraph Fh → GraphState H.finestGraph Fh
  | 0, _, _, .single G decAdj, .coarse _ coarseBlock, eps, lam, alpha, S =>
      @guNetCoarseStep _ _ G decAdj coarseBlock eps lam alpha S
  | _ + 1, _, _, .cons G decAdj _ _, .scale _ encBlock pool inner unpool fusion decBlock,
      eps, lam, alpha, S =>
      let (skip, S_coarse) := @guNetEncodeStep _ _ _ G decAdj _ encBlock pool eps lam alpha S
      let S_coarse' := guNetEval inner eps lam alpha S_coarse
      @guNetDecodeStep _ _ _ G decAdj _ unpool fusion decBlock eps lam alpha S_coarse' skip

/-- Complete parameter bundle $\theta$ for $\mathrm{DGN}_\theta = \mathcal{E}_{out} \circ
(T_{2L-1} \circ \dots \circ T_1) \circ \mathcal{E}_{in}$. -/
structure DGNParams {m N : ℕ} (H : GraphHierarchy m N) (dHalf Fh : ℕ) where
  /-- Input feature embedding parameters $\mathcal{E}_{\mathrm{in}}$. -/
  inEmbed : InputEmbedParams dHalf Fh
  /-- Multi-scale GU-Net operator parameters. -/
  guNet : GUNetParams H Fh
  /-- Output readout parameters $\mathcal{E}_{out}$. -/
  outEmbed : OutEmbedParams Fh
  /-- Physical edge lengths $|\mathrm{edge}_{i,j}|$ on the finest mesh $G_1$. -/
  edgeLen : H.finestGraph.Dart → ℝ
  /-- Layer-normalization variance stabilizer $\varepsilon > 0$. -/
  eps : ℝ
  /-- SELU output scale $\lambda$. -/
  seluLam : ℝ
  /-- SELU negative-branch scale $\alpha$. -/
  seluAlpha : ℝ

/-- Full multi-scale denoising graph score network
$\mathrm{DGN}_\theta(x_t, t) = \mathcal{E}_{out}((T_{2L-1} \circ \dots \circ T_1)
(\mathcal{E}_{in}(x_t, t).2)) \in \mathbb{R}^{|\mathcal{V}_1|}$. -/
noncomputable def dgnScoreNetwork {m N dHalf Fh : ℕ} {H : GraphHierarchy m N}
    (P : DGNParams H dHalf Fh) (x : Fin N → ℝ) (t : ℝ) : Fin N → ℝ :=
  let emb := graphInputEmbed H.finestGraph P.inEmbed P.seluLam P.seluAlpha x P.edgeLen t
  graphOutputEmbed P.outEmbed (guNetEval P.guNet P.eps P.seluLam P.seluAlpha emb.state)

/-- On a 2-scale hierarchy ($L = 2$), `dgnScoreNetwork` decomposes explicitly into
$\mathcal{E}_{out} \circ T_3 \circ T_2 \circ T_1 \circ \mathcal{E}_{in}$. -/
theorem dgnScoreNetwork_twoScale_eq {N_fine N_coarse dHalf Fh : ℕ}
    (G_fine : SimpleGraph (Fin N_fine)) [decFine : DecidableRel G_fine.Adj]
    (G_coarse : SimpleGraph (Fin N_coarse)) [decCoarse : DecidableRel G_coarse.Adj]
    (hRes : N_coarse < N_fine)
    (inEmbed : InputEmbedParams dHalf Fh)
    (encBlock coarseBlock decBlock : GraphConvBlockParams Fh)
    (pool : GraphState G_fine Fh → GraphState G_coarse Fh)
    (unpool : GraphState G_coarse Fh → GraphState G_fine Fh)
    (fusion : SkipFusionParams Fh)
    (outEmbed : OutEmbedParams Fh)
    (edgeLen : G_fine.Dart → ℝ) (eps lam alpha : ℝ)
    (x : Fin N_fine → ℝ) (t : ℝ) :
    let H : GraphHierarchy 1 N_fine :=
      GraphHierarchy.cons G_fine decFine (GraphHierarchy.single G_coarse decCoarse) hRes
    let P : DGNParams H dHalf Fh :=
      { inEmbed := inEmbed
        guNet := GUNetParams.scale decFine encBlock pool
          (GUNetParams.coarse decCoarse coarseBlock) unpool fusion decBlock
        outEmbed := outEmbed
        edgeLen := edgeLen
        eps := eps
        seluLam := lam
        seluAlpha := alpha }
    dgnScoreNetwork P x t =
      let emb := graphInputEmbed G_fine inEmbed lam alpha x edgeLen t
      let step1 := guNetEncodeStep encBlock pool eps lam alpha emb.state
      let step2 := guNetCoarseStep G_coarse coarseBlock eps lam alpha step1.2
      let step3 := guNetDecodeStep unpool fusion decBlock eps lam alpha step2 step1.1
      graphOutputEmbed outEmbed step3 := rfl

end MultiScaleGUNet

/-! ### 5. Non-Vacuity Instantiation on a 2-Scale Triangle Mesh ($L = 2$) -/

section TriangleMeshWitness

/-- Adjacency relation of a 4-vertex, 5-edge planar mesh formed by two triangles `(0, 1, 2)` and
`(1, 2, 3)` glued along the interior edge `{1, 2}`. -/
def fineTriangleAdj (i j : Fin 4) : Prop :=
  i ≠ j ∧ ¬ (i = 0 ∧ j = 3) ∧ ¬ (i = 3 ∧ j = 0)

instance : DecidableRel fineTriangleAdj := fun _ _ ↦ instDecidableAnd

/-- Fine-scale triangle mesh $G_1$ on 4 vertices with 5 undirected edges. -/
def fineTriangleMesh : SimpleGraph (Fin 4) where
  Adj := fineTriangleAdj
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun ⟨h1, h2⟩ ↦ h.2.2 ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ h.2.1 ⟨h2, h1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance : DecidableRel fineTriangleMesh.Adj := fun _ _ ↦ instDecidableAnd

/-- Coarse-scale triangle mesh $G_2$ on 3 vertices with 3 undirected edges forming `(0, 1, 2)`. -/
def coarseTriangleMesh : SimpleGraph (Fin 3) := ⊤

instance : DecidableRel coarseTriangleMesh.Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ ≠ _))

/-- The fine 2-triangle mesh `fineTriangleMesh` has 5 undirected edges. -/
theorem fineTriangleMesh_card_undirectedEdges :
    (Finset.univ.filter fun e : Fin 4 × Fin 4 ↦
      e.1 < e.2 ∧ fineTriangleMesh.Adj e.1 e.2).card = 5 := by
  decide

/-- The coarse 1-triangle mesh `coarseTriangleMesh` has 3 undirected edges. -/
theorem coarseTriangleMesh_card_undirectedEdges :
    (Finset.univ.filter fun e : Fin 3 × Fin 3 ↦
      e.1 < e.2 ∧ coarseTriangleMesh.Adj e.1 e.2).card = 3 := by
  decide

/-- Two-scale triangle mesh hierarchy $\{G_1, G_2\}$ with $|\mathcal{V}_1| = 4 > 3 =
|\mathcal{V}_2|$. -/
@[reducible]
def triangleHierarchy : GraphHierarchy 1 4 :=
  GraphHierarchy.cons fineTriangleMesh inferInstance
    (GraphHierarchy.single coarseTriangleMesh inferInstance) (by decide)

/-- Coarsening operator $\mathcal{P}_1$ contracting vertex `3` into vertex `2`. -/
noncomputable def trianglePool {Fh : ℕ} (S : GraphState fineTriangleMesh Fh) :
    GraphState coarseTriangleMesh Fh where
  nodes := fun
    | 0 => S.nodes 0
    | 1 => S.nodes 1
    | 2 => (1 / 2 : ℝ) • (S.nodes 2 + S.nodes 3)
  edges := fun d ↦
    S.edges ⟨(d.fst.castSucc, d.snd.castSucc),
      ⟨Fin.castSucc_inj.ne.mpr d.adj,
        fun h ↦ by have h2 := congrArg Fin.val h.2; have hlt := d.snd.isLt; simp at h2; omega,
        fun h ↦ by have h1 := congrArg Fin.val h.1; have hlt := d.fst.isLt; simp at h1; omega⟩⟩

/-- Unpooling operator $\mathcal{U}_1$ propagating coarse features back to the 4-vertex mesh. -/
def triangleUnpool {Fh : ℕ} (S : GraphState coarseTriangleMesh Fh) :
    GraphState fineTriangleMesh Fh where
  nodes := fun
    | 0 => S.nodes 0
    | 1 => S.nodes 1
    | 2 => S.nodes 2
    | 3 => S.nodes 2
  edges := fun d ↦
    let p : Fin 4 → Fin 3 := fun
      | 0 => 0
      | 1 => 1
      | 2 => 2
      | 3 => 2
    if h : p d.fst ≠ p d.snd then
      S.edges ⟨(p d.fst, p d.snd), h⟩
    else
      0

/-- Non-vacuity theorem: there exists a concrete, non-degenerate 2-scale triangle-mesh
$\mathrm{DGN}_\theta$ network (`L = 2`, fine graph `Fin 4` with 5 edges, coarse graph `Fin 3`
with 3 edges, `eps = 1`, positive SELU parameters) mapping every nodal signal `x : Fin 4 → ℝ` and
diffusion time `t : ℝ` to a well-typed score prediction `dgnScoreNetwork P x t : Fin 4 → ℝ`. -/
theorem exists_twoScaleTriangleDGN :
    ∃ (P : DGNParams triangleHierarchy 2 2),
      0 < P.eps ∧ 0 < P.seluLam ∧ 0 < P.seluAlpha ∧
      (Finset.univ.filter fun e : Fin 4 × Fin 4 ↦
        e.1 < e.2 ∧ fineTriangleMesh.Adj e.1 e.2).card = 5 ∧
      (Finset.univ.filter fun e : Fin 3 × Fin 3 ↦
        e.1 < e.2 ∧ coarseTriangleMesh.Adj e.1 e.2).card = 3 ∧
      ∀ (x : Fin 4 → ℝ) (t : ℝ),
        dgnScoreNetwork P x t =
          graphOutputEmbed P.outEmbed
            (guNetEval P.guNet P.eps P.seluLam P.seluAlpha
              (graphInputEmbed fineTriangleMesh P.inEmbed P.seluLam P.seluAlpha
                x P.edgeLen t).state) := by
  let id2 : Matrix (Fin 2) (Fin 2) ℝ := 1
  let edgeKer : EdgeKernelParams 2 :=
    { norm := { gain := fun _ ↦ 1, bias := fun _ ↦ 0 }
      layer1 := { weight := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0, bias := 0 }
      layer2 := { weight := id2, bias := 0 } }
  let nodeKer : NodeKernelParams 2 :=
    { norm := { gain := fun _ ↦ 1, bias := fun _ ↦ 0 }
      layer1 := { weight := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0, bias := 0 }
      layer2 := { weight := id2, bias := 0 } }
  let convLayer : GraphConvLayerParams 2 :=
    { wEdge := id2, wNode := id2, edgeKernel := edgeKer, nodeKernel := nodeKer }
  let convBlock : GraphConvBlockParams 2 := { layer1 := convLayer, layer2 := convLayer }
  let fusion : SkipFusionParams 2 :=
    { wNode := Matrix.of fun i j ↦ if j.val % 2 = i.val then (1 / 2 : ℝ) else 0
      wEdge := Matrix.of fun i j ↦ if j.val % 2 = i.val then (1 / 2 : ℝ) else 0 }
  refine ⟨
    { inEmbed :=
        { timeParams :=
            { wTime := Matrix.of fun i j ↦ if j.val % 2 = i.val then 1 else 0
              wProj := id2 }
          wNode := fun _ ↦ 1
          wProjNode := Matrix.of fun i j ↦ if j.val % 2 = i.val then 1 else 0
          wProjEdge := fun _ ↦ 1 }
      guNet := GUNetParams.scale inferInstance convBlock trianglePool
        (GUNetParams.coarse inferInstance convBlock) triangleUnpool fusion convBlock
      outEmbed := { wOut := fun _ ↦ 1, bOut := 0 }
      edgeLen := fun _ ↦ 1
      eps := 1
      seluLam := 10507 / 10000
      seluAlpha := 167326 / 100000 },
    by norm_num, by norm_num, by norm_num,
    fineTriangleMesh_card_undirectedEdges, coarseTriangleMesh_card_undirectedEdges,
    fun _ _ ↦ rfl⟩

end TriangleMeshWitness

end Papers.arxiv_2605_19621
