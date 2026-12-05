module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingwen Fu, Ming Xiao, "Resource-efficient
   Semantic Coding Schemes with Manifold-constrained Hyper-connections", arXiv:2608.13253 (v1),
   https://arxiv.org/abs/2608.13253. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Tactic

/-!
# Manifold-Constrained Hyper-Connection Semantic Coding Architecture

Core definitions and foundational properties for the manifold-constrained hyper-connection (`mHC`)
semantic and task-oriented coding scheme of Fu and Xiao (`arXiv:2608.13253v1`), proved under
standard Lean axioms on canonical `Mathlib` and `PaperLib` carriers.

## Main declarations

- `Papers.arxiv_2608_13253.residualStep`, `Papers.arxiv_2608_13253.residualStack`:
  single-stream residual layer update and multi-layer composition.
- `Papers.arxiv_2608_13253.HCLayer`, `Papers.arxiv_2608_13253.hcStack`:
  unconstrained hyper-connection (`HC`) layer and stack over `Matrix S D ℝ`.
- `Papers.arxiv_2608_13253.MHCLayer`, `Papers.arxiv_2608_13253.MHCLayer.ofLogits`,
  `Papers.arxiv_2608_13253.mhcStack`: manifold-constrained hyper-connection (`mHC`) layer with
  `hRes ∈ doublyStochastic ℝ S` and simplex-normalized `hPre`, `hPost`.
- `Papers.arxiv_2608_13253.sinkhornRowNorm`, `Papers.arxiv_2608_13253.sinkhornColNorm`,
  `Papers.arxiv_2608_13253.sinkhornStep`, `Papers.arxiv_2608_13253.sinkhornIter`:
  Sinkhorn-Knopp alternating row/column normalization and doubly-stochastic fixed points.
- `Papers.arxiv_2608_13253.streamExpand`, `Papers.arxiv_2608_13253.streamReduce`,
  `Papers.arxiv_2608_13253.mhcEncode`, `Papers.arxiv_2608_13253.mhcEncodeNorm`,
  `Papers.arxiv_2608_13253.streamReduce_mul_doublyStochastic`: stream expansion, stream-sum
  reduction, end-to-end `mHC` semantic encoding, and stream-sum invariance under doubly stochastic
  mixing.
- `Papers.arxiv_2608_13253.ebCodeLength`, `Papers.arxiv_2608_13253.awgnChannel`,
  `Papers.arxiv_2608_13253.ricianFadingGain`, `Papers.arxiv_2608_13253.rayleighFadingGain`,
  `Papers.arxiv_2608_13253.integral_norm_sq_ricianFadingGain`,
  `Papers.arxiv_2608_13253.semanticCrossEntropy`, `Papers.arxiv_2608_13253.perplexity`,
  `Papers.arxiv_2608_13253.tocCrossEntropy`, `Papers.arxiv_2608_13253.rateTaskObjective`,
  `Papers.arxiv_2608_13253.bandwidthRatio`: entropy bottleneck coding length, AWGN/Rician/Rayleigh
  channel models and unit-power identity, semantic/task cross-entropy losses, rate-task Lagrangian
  objective, and resource ratios.

## Source correspondence

- `bare_jrnl.tex` (`arXiv:2608.13253v1`) and companion TikZ diagrams
  `fig_three_arc.tex`, `fig_framework.tex`, `fig_mhc_dataflow.tex`:
  - Section III-A (Equations 1–7): transceiver pipeline, entropy bottleneck coding length,
    AWGN/Rician/Rayleigh fading channels, and rate-task objective.
  - Section III-B (Equations 8–10): standard residual connection, `HC` layer update, single-stream
    reduction at `S = 1`, and `mHC` doubly stochastic + simplex constraints.
  - Sections IV-A–IV-E (Equations 11–14): stream expansion, Sinkhorn-Knopp and softmax
    parameterizations, stream reduction, task losses, and resource-overhead ratios.
  - Section V-B (Equation 19): `one_vecMul_mul_doublyStochastic` and
    `streamReduce_mul_doublyStochastic`.
- See `README.md` (`## Formalization Notes`) for formalization notes across this project.
-/

public section

namespace Papers.arxiv_2608_13253

open Matrix Finset MeasureTheory ProbabilityTheory BigOperators

/-! ### Residual, Hyper-Connection (`HC`), and Manifold-Constrained (`mHC`) Layers -/

section Architecture

variable {S D : Type*}

/-- Standard single-stream residual connection `x + F(x)` on feature vectors `D → ℝ`. -/
def residualStep (F : (D → ℝ) → (D → ℝ)) (x : D → ℝ) : D → ℝ :=
  x + F x

theorem residualStep_def (F : (D → ℝ) → (D → ℝ)) :
    residualStep F = fun x ↦ x + F x := by rfl

@[simp, grind =]
theorem residualStep_apply (F : (D → ℝ) → (D → ℝ)) (x : D → ℝ) :
    residualStep F x = x + F x := by rfl

/-- Composition of `L` standard residual layers `x_{l+1} = x_l + F_l(x_l)`. -/
def residualStack : ∀ {L : ℕ}, (Fin L → (D → ℝ) → (D → ℝ)) → (D → ℝ) → (D → ℝ)
  | 0, _, x => x
  | L + 1, F, x =>
      residualStep (F (Fin.last L)) (residualStack (fun i : Fin L ↦ F i.castSucc) x)

@[simp, grind =]
theorem residualStack_zero (F : Fin 0 → (D → ℝ) → (D → ℝ)) (x : D → ℝ) :
    residualStack F x = x := by rfl

@[simp, grind =]
theorem residualStack_succ {L : ℕ} (F : Fin (L + 1) → (D → ℝ) → (D → ℝ)) (x : D → ℝ) :
    residualStack F x =
      residualStep (F (Fin.last L)) (residualStack (fun i : Fin L ↦ F i.castSucc) x) := by rfl

/-- An unconstrained Hyper-Connection (`HC`) layer over stream index type `S` and feature index
type `D`, storing the skip-path mixing matrix `hRes : Matrix S S ℝ`, pre-mixing vector
`hPre : S → ℝ`, post-mixing vector `hPost : S → ℝ`, and Transformer sub-block
`subblock : (D → ℝ) → (D → ℝ)`. -/
@[ext]
structure HCLayer (S D : Type*) where
  /-- Skip-path stream-mixing matrix `H^{res} ∈ ℝ^{S × S}`. -/
  hRes : Matrix S S ℝ
  /-- Pre-mixing stream-aggregation weights `H^{pre} ∈ ℝ^S`. -/
  hPre : S → ℝ
  /-- Post-mixing stream-redistribution weights `H^{post} ∈ ℝ^S`. -/
  hPost : S → ℝ
  /-- Backbone sub-block map `F(·; W) : ℝ^D → ℝ^D`. -/
  subblock : (D → ℝ) → (D → ℝ)

/-- One-layer `HC` update `H^{res} X + (H^{post})^⊤ F(H^{pre} X)` on `X : Matrix S D ℝ`. -/
def HCLayer.step [Fintype S] (layer : HCLayer S D) (X : Matrix S D ℝ) : Matrix S D ℝ :=
  layer.hRes * X + Matrix.vecMulVec layer.hPost (layer.subblock (layer.hPre ᵥ* X))

theorem HCLayer.step_def [Fintype S] (layer : HCLayer S D) :
    layer.step = fun X ↦
      layer.hRes * X + Matrix.vecMulVec layer.hPost (layer.subblock (layer.hPre ᵥ* X)) := by rfl

@[simp, grind =]
theorem HCLayer.step_apply [Fintype S] (layer : HCLayer S D) (X : Matrix S D ℝ) :
    layer.step X =
      layer.hRes * X + Matrix.vecMulVec layer.hPost (layer.subblock (layer.hPre ᵥ* X)) := by rfl

theorem HCLayer.step_entry [Fintype S] (layer : HCLayer S D) (X : Matrix S D ℝ) (s : S) (j : D) :
    layer.step X s j =
      (∑ s' : S, layer.hRes s s' * X s' j) +
        layer.hPost s * layer.subblock (layer.hPre ᵥ* X) j := by
  simp [HCLayer.step_apply, Matrix.mul_apply, Matrix.vecMulVec_apply]

/-- Composition of `L` unconstrained `HC` layers on `Matrix S D ℝ`. -/
def hcStack [Fintype S] : ∀ {L : ℕ}, (Fin L → HCLayer S D) → Matrix S D ℝ → Matrix S D ℝ
  | 0, _, X => X
  | L + 1, layers, X =>
      (layers (Fin.last L)).step (hcStack (fun i : Fin L ↦ layers i.castSucc) X)

@[simp, grind =]
theorem hcStack_zero [Fintype S] (layers : Fin 0 → HCLayer S D) (X : Matrix S D ℝ) :
    hcStack layers X = X := by rfl

@[simp, grind =]
theorem hcStack_succ [Fintype S] {L : ℕ} (layers : Fin (L + 1) → HCLayer S D)
    (X : Matrix S D ℝ) :
    hcStack layers X =
      (layers (Fin.last L)).step (hcStack (fun i : Fin L ↦ layers i.castSucc) X) := by rfl

/-- When `S = Fin 1` and `hRes = 1`, `hPre 0 = 1`, `hPost 0 = 1`, the `HC` layer update reduces
directly to the standard single-stream residual update `x + F(x)`. -/
theorem HCLayer.step_fin_one_eq_residualStep (F : (D → ℝ) → (D → ℝ))
    (X : Matrix (Fin 1) D ℝ) :
    (HCLayer.mk (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1) (fun _ ↦ 1) F).step X 0 =
      residualStep F (X 0) := by
  have hpre : ((fun _ : Fin 1 ↦ (1 : ℝ)) ᵥ* X) = X 0 := by
    ext k
    simp [Matrix.vecMul, dotProduct]
  ext j
  simp [HCLayer.step_entry, residualStep_apply, hpre]

/-- A Manifold-Constrained Hyper-Connection (`mHC`) layer over `S` streams and feature index `D`,
constraining `hRes` to the Birkhoff polytope `doublyStochastic ℝ S` and `hPre`, `hPost` to the
probability simplex `Finset.univ.IsSimplexWeightOn`. -/
@[ext]
structure MHCLayer (S D : Type*) [Fintype S] [DecidableEq S] extends HCLayer S D where
  /-- Residual mixing matrix lies in the doubly stochastic submonoid `doublyStochastic ℝ S`. -/
  hRes_mem_ds : hRes ∈ doublyStochastic ℝ S
  /-- Pre-mixing weights are nonnegative and sum to one over `S`. -/
  hPre_simplex : (Finset.univ : Finset S).IsSimplexWeightOn hPre
  /-- Post-mixing weights are nonnegative and sum to one over `S`. -/
  hPost_simplex : (Finset.univ : Finset S).IsSimplexWeightOn hPost

/-- One-layer `mHC` update on `X : Matrix S D ℝ`. -/
def MHCLayer.step [Fintype S] [DecidableEq S] (layer : MHCLayer S D) (X : Matrix S D ℝ) :
    Matrix S D ℝ :=
  layer.toHCLayer.step X

theorem MHCLayer.step_def [Fintype S] [DecidableEq S] (layer : MHCLayer S D) :
    layer.step = layer.toHCLayer.step := by rfl

@[simp, grind =]
theorem MHCLayer.step_apply [Fintype S] [DecidableEq S] (layer : MHCLayer S D)
    (X : Matrix S D ℝ) :
    layer.step X =
      layer.hRes * X + Matrix.vecMulVec layer.hPost (layer.subblock (layer.hPre ᵥ* X)) := by rfl

/-- Logit-parameterized `mHC` layer using a doubly stochastic `hRes` and softmax-normalized
pre-mixing and post-mixing logit vectors `aPre, aPost : S → ℝ`. -/
noncomputable def MHCLayer.ofLogits [Fintype S] [DecidableEq S] [Nonempty S]
    (hRes : Matrix S S ℝ) (hDS : hRes ∈ doublyStochastic ℝ S)
    (aPre aPost : S → ℝ) (F : (D → ℝ) → (D → ℝ)) : MHCLayer S D where
  hRes := hRes
  hPre := (Finset.univ : Finset S).softmax aPre
  hPost := (Finset.univ : Finset S).softmax aPost
  subblock := F
  hRes_mem_ds := hDS
  hPre_simplex := Finset.isSimplexWeightOn_softmax Finset.univ_nonempty aPre
  hPost_simplex := Finset.isSimplexWeightOn_softmax Finset.univ_nonempty aPost

@[simp, grind =]
theorem MHCLayer.ofLogits_hRes [Fintype S] [DecidableEq S] [Nonempty S]
    (hRes : Matrix S S ℝ) (hDS : hRes ∈ doublyStochastic ℝ S)
    (aPre aPost : S → ℝ) (F : (D → ℝ) → (D → ℝ)) :
    (MHCLayer.ofLogits hRes hDS aPre aPost F).hRes = hRes := by rfl

@[simp, grind =]
theorem MHCLayer.ofLogits_hPre [Fintype S] [DecidableEq S] [Nonempty S]
    (hRes : Matrix S S ℝ) (hDS : hRes ∈ doublyStochastic ℝ S)
    (aPre aPost : S → ℝ) (F : (D → ℝ) → (D → ℝ)) :
    (MHCLayer.ofLogits hRes hDS aPre aPost F).hPre = (Finset.univ : Finset S).softmax aPre := by rfl

@[simp, grind =]
theorem MHCLayer.ofLogits_hPost [Fintype S] [DecidableEq S] [Nonempty S]
    (hRes : Matrix S S ℝ) (hDS : hRes ∈ doublyStochastic ℝ S)
    (aPre aPost : S → ℝ) (F : (D → ℝ) → (D → ℝ)) :
    (MHCLayer.ofLogits hRes hDS aPre aPost F).hPost =
      (Finset.univ : Finset S).softmax aPost := by rfl

@[simp, grind =]
theorem MHCLayer.ofLogits_subblock [Fintype S] [DecidableEq S] [Nonempty S]
    (hRes : Matrix S S ℝ) (hDS : hRes ∈ doublyStochastic ℝ S)
    (aPre aPost : S → ℝ) (F : (D → ℝ) → (D → ℝ)) :
    (MHCLayer.ofLogits hRes hDS aPre aPost F).subblock = F := by rfl

/-- Composition of `L` manifold-constrained `mHC` layers on `Matrix S D ℝ`. -/
def mhcStack [Fintype S] [DecidableEq S] :
    ∀ {L : ℕ}, (Fin L → MHCLayer S D) → Matrix S D ℝ → Matrix S D ℝ
  | 0, _, X => X
  | L + 1, layers, X =>
      (layers (Fin.last L)).step (mhcStack (fun i : Fin L ↦ layers i.castSucc) X)

@[simp, grind =]
theorem mhcStack_zero [Fintype S] [DecidableEq S] (layers : Fin 0 → MHCLayer S D)
    (X : Matrix S D ℝ) :
    mhcStack layers X = X := by rfl

@[simp, grind =]
theorem mhcStack_succ [Fintype S] [DecidableEq S] {L : ℕ} (layers : Fin (L + 1) → MHCLayer S D)
    (X : Matrix S D ℝ) :
    mhcStack layers X =
      (layers (Fin.last L)).step (mhcStack (fun i : Fin L ↦ layers i.castSucc) X) := by rfl

/-! ### Stream Expansion, Stream Reduction, and Stream-Sum Invariance -/

/-- Stream expansion replicating an input feature vector `x : D → ℝ` across all streams `s : S`. -/
def streamExpand (S : Type*) {D : Type*} (x : D → ℝ) : Matrix S D ℝ :=
  Matrix.of fun _ j ↦ x j

theorem streamExpand_def (S : Type*) {D : Type*} (x : D → ℝ) :
    streamExpand S x = Matrix.of fun _ j ↦ x j := by rfl

@[simp, grind =]
theorem streamExpand_apply (S : Type*) {D : Type*} (x : D → ℝ) (s : S) (j : D) :
    streamExpand S x s j = x j := by rfl

theorem streamExpand_row (S : Type*) {D : Type*} (x : D → ℝ) (s : S) :
    streamExpand S x s = x := by rfl

/-- Stream reduction aggregating `S` streams into a single feature vector `D → ℝ` by summation
across streams (`1 ᵥ* X`). -/
def streamReduce [Fintype S] (X : Matrix S D ℝ) : D → ℝ :=
  1 ᵥ* X

theorem streamReduce_def [Fintype S] (X : Matrix S D ℝ) :
    streamReduce X = 1 ᵥ* X := by rfl

@[simp, grind =]
theorem streamReduce_apply [Fintype S] (X : Matrix S D ℝ) (j : D) :
    streamReduce X j = ∑ s : S, X s j := by
  simp [streamReduce_def, Matrix.vecMul, dotProduct]

@[simp]
theorem streamReduce_streamExpand [Fintype S] (x : D → ℝ) :
    streamReduce (streamExpand S x) = (Fintype.card S : ℝ) • x := by
  ext j
  simp [streamReduce_apply, streamExpand_apply, Pi.smul_apply, smul_eq_mul]

/-- Column-sum invariance `1 ᵥ* (H * Z) = 1 ᵥ* Z` under left-multiplication by a doubly stochastic
matrix `H ∈ doublyStochastic ℝ S`. -/
theorem one_vecMul_mul_doublyStochastic [Fintype S] [DecidableEq S] {H : Matrix S S ℝ}
    (hH : H ∈ doublyStochastic ℝ S) (Z : Matrix S D ℝ) :
    (1 : S → ℝ) ᵥ* (H * Z) = (1 : S → ℝ) ᵥ* Z := by
  rw [← Matrix.vecMul_vecMul, one_vecMul_of_mem_doublyStochastic hH]

/-- Stream reduction is invariant under doubly stochastic residual stream mixing
`streamReduce (H * Z) = streamReduce Z`. -/
@[simp]
theorem streamReduce_mul_doublyStochastic [Fintype S] [DecidableEq S] {H : Matrix S S ℝ}
    (hH : H ∈ doublyStochastic ℝ S) (Z : Matrix S D ℝ) :
    streamReduce (H * Z) = streamReduce Z := by
  rw [streamReduce_def, streamReduce_def, one_vecMul_mul_doublyStochastic hH]

/-- Across any `mHC` layer, stream reduction evolves additively by `F(H^{pre} X)` because
`H^{res}` preserves column sums and `H^{post}` sums to `1`. -/
theorem streamReduce_mhcLayer_step [Fintype S] [DecidableEq S] (layer : MHCLayer S D)
    (X : Matrix S D ℝ) :
    streamReduce (layer.step X) =
      streamReduce X + layer.subblock (layer.hPre ᵥ* X) := by
  ext j
  have hsum : ∑ s : S, layer.hPost s = 1 :=
    (Finset.isSimplexWeightOn_iff.mp layer.hPost_simplex).2
  have hvec : ∑ s : S, layer.hPost s * layer.subblock (layer.hPre ᵥ* X) j =
      layer.subblock (layer.hPre ᵥ* X) j := by
    rw [← Finset.sum_mul, hsum, one_mul]
  have hds := congrFun (streamReduce_mul_doublyStochastic layer.hRes_mem_ds X) j
  rw [streamReduce_apply, streamReduce_apply] at hds
  rw [streamReduce_apply, Pi.add_apply, streamReduce_apply]
  simp only [MHCLayer.step_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Finset.sum_add_distrib,
    hds, hvec]

/-- End-to-end `mHC` semantic encoder mapping `x` to `streamReduce (mhcStack layers ...)`. -/
def mhcEncode [Fintype S] [DecidableEq S] {L : ℕ} (layers : Fin L → MHCLayer S D)
    (x : D → ℝ) : D → ℝ :=
  streamReduce (mhcStack layers (streamExpand S x))

theorem mhcEncode_def [Fintype S] [DecidableEq S] {L : ℕ} (layers : Fin L → MHCLayer S D) :
    mhcEncode layers = fun x ↦ streamReduce (mhcStack layers (streamExpand S x)) := by rfl

@[simp, grind =]
theorem mhcEncode_apply [Fintype S] [DecidableEq S] {L : ℕ} (layers : Fin L → MHCLayer S D)
    (x : D → ℝ) :
    mhcEncode layers x = streamReduce (mhcStack layers (streamExpand S x)) := by rfl

/-- End-to-end `mHC` semantic encoder with a per-stream output normalization map
`norm : (D → ℝ) → (D → ℝ)` (such as LayerNorm) applied prior to stream reduction. -/
def mhcEncodeNorm [Fintype S] [DecidableEq S] {L : ℕ} (norm : (D → ℝ) → (D → ℝ))
    (layers : Fin L → MHCLayer S D) (x : D → ℝ) : D → ℝ :=
  streamReduce (Matrix.of fun s j ↦ norm (mhcStack layers (streamExpand S x) s) j)

theorem mhcEncodeNorm_def [Fintype S] [DecidableEq S] {L : ℕ} (norm : (D → ℝ) → (D → ℝ))
    (layers : Fin L → MHCLayer S D) :
    mhcEncodeNorm norm layers = fun x ↦
      streamReduce (Matrix.of fun s j ↦ norm (mhcStack layers (streamExpand S x) s) j) := by rfl

@[simp, grind =]
theorem mhcEncodeNorm_apply [Fintype S] [DecidableEq S] {L : ℕ} (norm : (D → ℝ) → (D → ℝ))
    (layers : Fin L → MHCLayer S D) (x : D → ℝ) :
    mhcEncodeNorm norm layers x =
      streamReduce (Matrix.of fun s j ↦ norm (mhcStack layers (streamExpand S x) s) j) := by rfl

/-- At `norm = id`, `mhcEncodeNorm` coincides with `mhcEncode`. -/
theorem mhcEncodeNorm_id [Fintype S] [DecidableEq S] {L : ℕ} (layers : Fin L → MHCLayer S D)
    (x : D → ℝ) :
    mhcEncodeNorm id layers x = mhcEncode layers x := by rfl

end Architecture

/-! ### Sinkhorn-Knopp Alternating Normalization -/

section Sinkhorn

variable {S : Type*} [Fintype S]

/-- Row-normalization step of the Sinkhorn-Knopp algorithm on `A : Matrix S S ℝ`. -/
noncomputable def sinkhornRowNorm (A : Matrix S S ℝ) : Matrix S S ℝ :=
  Matrix.of fun i j ↦ A i j / ∑ k : S, A i k

@[simp, grind =]
theorem sinkhornRowNorm_apply (A : Matrix S S ℝ) (i j : S) :
    sinkhornRowNorm A i j = A i j / ∑ k : S, A i k := by rfl

/-- Column-normalization step of the Sinkhorn-Knopp algorithm on `A : Matrix S S ℝ`. -/
noncomputable def sinkhornColNorm (A : Matrix S S ℝ) : Matrix S S ℝ :=
  Matrix.of fun i j ↦ A i j / ∑ k : S, A k j

@[simp, grind =]
theorem sinkhornColNorm_apply (A : Matrix S S ℝ) (i j : S) :
    sinkhornColNorm A i j = A i j / ∑ k : S, A k j := by rfl

/-- One full Sinkhorn-Knopp alternating projection step (row normalization followed by column
normalization). -/
noncomputable def sinkhornStep (A : Matrix S S ℝ) : Matrix S S ℝ :=
  sinkhornColNorm (sinkhornRowNorm A)

@[simp, grind =]
theorem sinkhornStep_apply (A : Matrix S S ℝ) (i j : S) :
    sinkhornStep A i j = sinkhornColNorm (sinkhornRowNorm A) i j := by rfl

/-- `t`-step iterated Sinkhorn-Knopp projection on `A : Matrix S S ℝ`. -/
noncomputable def sinkhornIter (t : ℕ) (A : Matrix S S ℝ) : Matrix S S ℝ :=
  sinkhornStep^[t] A

@[simp, grind =]
theorem sinkhornIter_zero (A : Matrix S S ℝ) : sinkhornIter 0 A = A := by rfl

/-- Strictly positive matrices remain strictly positive and become column-stochastic after each
`sinkhornStep`. -/
theorem sinkhornStep_pos_and_colSum [Nonempty S] {A : Matrix S S ℝ} (hA : ∀ i j, 0 < A i j) :
    (∀ i j, 0 < sinkhornStep A i j) ∧ ∀ j, ∑ i : S, sinkhornStep A i j = 1 := by
  have hrow_pos : ∀ i j, 0 < sinkhornRowNorm A i j := fun i j ↦
    div_pos (hA i j) (Finset.sum_pos (fun k _ ↦ hA i k) Finset.univ_nonempty)
  refine ⟨fun i j ↦ div_pos (hrow_pos i j)
    (Finset.sum_pos (fun k _ ↦ hrow_pos k j) Finset.univ_nonempty), fun j ↦ ?_⟩
  have hcol_pos : 0 < ∑ k : S, sinkhornRowNorm A k j :=
    Finset.sum_pos (fun k _ ↦ hrow_pos k j) Finset.univ_nonempty
  simp only [sinkhornStep_apply, sinkhornColNorm_apply, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ hcol_pos.ne'

/-- Every doubly stochastic matrix is a fixed point of `sinkhornStep` and all iterates
`sinkhornIter t`. -/
theorem sinkhornIter_eq_self_of_mem_doublyStochastic [DecidableEq S] {H : Matrix S S ℝ}
    (hH : H ∈ doublyStochastic ℝ S) (t : ℕ) :
    sinkhornIter t H = H := by
  have hstep : sinkhornStep H = H := by
    have hrow : sinkhornRowNorm H = H := by
      ext i j
      rw [sinkhornRowNorm_apply, sum_row_of_mem_doublyStochastic hH i, div_one]
    ext i j
    rw [sinkhornStep_apply, hrow, sinkhornColNorm_apply, sum_col_of_mem_doublyStochastic hH j,
      div_one]
  exact Function.IsFixedPt.iterate hstep t

end Sinkhorn

/-! ### Entropy Bottleneck, Wireless Fading Channels, Task Losses, and Resource Ratios -/

section TransceiverAndChannels

/-- Scalar nearest-integer quantizer `Q(z) = round z` used by the entropy bottleneck. -/
noncomputable def scalarQuantize (z : ℝ) : ℤ := round z

@[simp, grind =]
theorem scalarQuantize_apply (z : ℝ) : scalarQuantize z = round z := by rfl

/-- Ideal coding length proxy `R(zHat) = ∑ i, -log_2 p_ψ(zHat_i)` over index type `K`. -/
noncomputable def ebCodeLength {K α : Type*} [Fintype K] (p : K → α → ℝ) (zHat : K → α) : ℝ :=
  ∑ i : K, -Real.logb 2 (p i (zHat i))

theorem ebCodeLength_def {K α : Type*} [Fintype K] (p : K → α → ℝ) (zHat : K → α) :
    ebCodeLength p zHat = ∑ i : K, -Real.logb 2 (p i (zHat i)) := by rfl

@[simp, grind =]
theorem ebCodeLength_apply {K α : Type*} [Fintype K] (p : K → α → ℝ) (zHat : K → α) :
    ebCodeLength p zHat = ∑ i : K, -Real.logb 2 (p i (zHat i)) := by rfl

/-- Nonnegativity of `ebCodeLength` when every modeled coordinate probability lies in `(0, 1]`. -/
theorem ebCodeLength_nonneg {K α : Type*} [Fintype K] {p : K → α → ℝ} (zHat : K → α)
    (hp_pos : ∀ i, 0 < p i (zHat i)) (hp_le : ∀ i, p i (zHat i) ≤ 1) :
    0 ≤ ebCodeLength p zHat := by
  rw [ebCodeLength_def]
  refine Finset.sum_nonneg fun i _ ↦ neg_nonneg.mpr ?_
  exact Real.logb_nonpos (by norm_num) (hp_pos i).le (hp_le i)

/-- Received wireless signal `y = h • zHat + n` on a real or complex vector channel. -/
def wirelessChannel {V : Type*} [Add V] [SMul ℂ V] (h : ℂ) (zHat n : V) : V :=
  h • zHat + n

@[simp, grind =]
theorem wirelessChannel_apply {V : Type*} [Add V] [SMul ℂ V] (h : ℂ) (zHat n : V) :
    wirelessChannel h zHat n = h • zHat + n := by rfl

/-- AWGN channel (`h = 1`, no fading): `y = zHat + n`. -/
def awgnChannel {V : Type*} [Add V] (zHat n : V) : V :=
  zHat + n

@[simp, grind =]
theorem awgnChannel_apply {V : Type*} [Add V] (zHat n : V) :
    awgnChannel zHat n = zHat + n := by rfl

/-- Rician fading coefficient `h = √(K / (K + 1)) + h_s` for Rician `K`-factor `K ≥ 0` and
scattered component `h_s : ℂ`. -/
noncomputable def ricianFadingGain (K : ℝ) (hs : ℂ) : ℂ :=
  (Real.sqrt (K / (K + 1)) : ℂ) + hs

@[simp, grind =]
theorem ricianFadingGain_apply (K : ℝ) (hs : ℂ) :
    ricianFadingGain K hs = (Real.sqrt (K / (K + 1)) : ℂ) + hs := by rfl

/-- Rayleigh fading coefficient as the `K = 0` special case of `ricianFadingGain`. -/
noncomputable def rayleighFadingGain (hs : ℂ) : ℂ :=
  ricianFadingGain 0 hs

@[simp, grind =]
theorem rayleighFadingGain_eq (hs : ℂ) :
    rayleighFadingGain hs = hs := by
  simp [rayleighFadingGain]

/-- For any Rician `K`-factor `K ≥ 0` and zero-mean scattered fading component `hs : Ω → ℂ` with
`∫ ω, ‖hs ω‖ ^ 2 ∂P = 1 / (K + 1)` on a probability space `(Ω, P)`, the Rician fading gain
satisfies unit average power `∫ ω, ‖ricianFadingGain K (hs ω)‖ ^ 2 ∂P = 1`. -/
theorem integral_norm_sq_ricianFadingGain {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {K : ℝ} (hK : 0 ≤ K) {hs : Ω → ℂ}
    (hInt1 : Integrable hs P) (hInt2 : Integrable (fun ω ↦ ‖hs ω‖ ^ 2) P)
    (hMean : ∫ ω, hs ω ∂P = 0) (hVar : ∫ ω, ‖hs ω‖ ^ 2 ∂P = 1 / (K + 1)) :
    ∫ ω, ‖ricianFadingGain K (hs ω)‖ ^ 2 ∂P = 1 := by
  let a : ℝ := Real.sqrt (K / (K + 1))
  have hK1 : 0 < K + 1 := by linarith
  have ha_sq : a ^ 2 = K / (K + 1) := Real.sq_sqrt (div_nonneg hK hK1.le)
  have hexpand : ∀ ω, ‖ricianFadingGain K (hs ω)‖ ^ 2 =
      (a ^ 2 + ‖hs ω‖ ^ 2) + 2 * a * (hs ω).re := fun ω ↦ by
    rw [ricianFadingGain_apply, show (Real.sqrt (K / (K + 1)) : ℂ) = (a : ℂ) from rfl,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
      Complex.normSq_ofReal, Complex.re_ofReal_mul, Complex.conj_re]
    ring
  have hre_int : Integrable (fun ω ↦ (hs ω).re) P := Complex.reCLM.integrable_comp hInt1
  have hre_zero : ∫ ω, (hs ω).re ∂P = 0 := by
    have hcomm := Complex.reCLM.integral_comp_comm hInt1
    rw [hMean, map_zero] at hcomm
    exact hcomm
  have hIntA : Integrable (fun ω ↦ a ^ 2 + ‖hs ω‖ ^ 2) P :=
    (integrable_const (a ^ 2)).add hInt2
  have hIntB : Integrable (fun ω ↦ 2 * a * (hs ω).re) P :=
    hre_int.const_mul (2 * a)
  calc
    ∫ ω, ‖ricianFadingGain K (hs ω)‖ ^ 2 ∂P
        = ∫ ω, ((a ^ 2 + ‖hs ω‖ ^ 2) + 2 * a * (hs ω).re) ∂P :=
          integral_congr_ae (Filter.Eventually.of_forall hexpand)
    _ = (∫ ω, (a ^ 2 + ‖hs ω‖ ^ 2) ∂P) + ∫ ω, 2 * a * (hs ω).re ∂P :=
          integral_add hIntA hIntB
    _ = ((∫ _ : Ω, a ^ 2 ∂P) + ∫ ω, ‖hs ω‖ ^ 2 ∂P) + (2 * a) * ∫ ω, (hs ω).re ∂P := by
          rw [integral_add (integrable_const (a ^ 2)) hInt2, integral_const_mul]
    _ = 1 := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul, ha_sq, hVar, hre_zero, mul_zero,
            add_zero]
          field_simp [hK1.ne']

/-- Token-level semantic cross-entropy loss `-(1 / N) * ∑ i, log p_ω(s_i | uHat)`. -/
noncomputable def semanticCrossEntropy {N V : Type*} [Fintype N]
    (p : N → V → ℝ) (s : N → V) : ℝ :=
  -(Fintype.card N : ℝ)⁻¹ * ∑ i : N, Real.log (p i (s i))

@[simp, grind =]
theorem semanticCrossEntropy_apply {N V : Type*} [Fintype N]
    (p : N → V → ℝ) (s : N → V) :
    semanticCrossEntropy p s = -(Fintype.card N : ℝ)⁻¹ * ∑ i : N, Real.log (p i (s i)) := by rfl

/-- Language-modeling perplexity `exp(CE)`. -/
noncomputable def perplexity (ce : ℝ) : ℝ := Real.exp ce

@[simp, grind =]
theorem perplexity_apply (ce : ℝ) : perplexity ce = Real.exp ce := by rfl

/-- Task-oriented classification cross-entropy loss `-∑ c, y_c * log yHat_c`. -/
noncomputable def tocCrossEntropy {C : Type*} [Fintype C] (y yHat : C → ℝ) : ℝ :=
  -∑ c : C, y c * Real.log (yHat c)

@[simp, grind =]
theorem tocCrossEntropy_apply {C : Type*} [Fintype C] (y yHat : C → ℝ) :
    tocCrossEntropy y yHat = -∑ c : C, y c * Real.log (yHat c) := by rfl

/-- Lagrangian rate-task objective `E[L] + λ * E[R]` on `(Ω, P)`. -/
noncomputable def rateTaskObjective {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (loss rate : Ω → ℝ) (lam : ℝ) : ℝ :=
  (∫ ω, loss ω ∂P) + lam * ∫ ω, rate ω ∂P

@[simp, grind =]
theorem rateTaskObjective_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (loss rate : Ω → ℝ) (lam : ℝ) :
    rateTaskObjective P loss rate lam = (∫ ω, loss ω ∂P) + lam * ∫ ω, rate ω ∂P := by rfl

/-- Wireless bandwidth ratio `ρ = k / d` for bottleneck dimension `k` and feature dimension `d`. -/
noncomputable def bandwidthRatio (k d : ℕ) : ℝ := (k : ℝ) / (d : ℝ)

@[simp, grind =]
theorem bandwidthRatio_apply (k d : ℕ) : bandwidthRatio k d = (k : ℝ) / (d : ℝ) := by rfl

/-- Relative FLOPs scaling `(N * S * d) / (N * d ^ 2) = S / d` for `N > 0`, `d > 0`. -/
theorem mhcFlopsRatio_eq (N S d : ℕ) (hN : 0 < N) (hd : 0 < d) :
    ((N * S * d : ℝ) / (N * d ^ 2 : ℝ)) = (S : ℝ) / (d : ℝ) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp [hN', hd']

/-- Relative parameter-count scaling `(3 * S ^ 2 * L) / (L * d ^ 2) = 3 * (S / d) ^ 2` for
`L > 0`, `d > 0`. -/
theorem mhcParamRatio_eq (L S d : ℕ) (hL : 0 < L) (hd : 0 < d) :
    ((3 * S ^ 2 * L : ℝ) / (L * d ^ 2 : ℝ)) = 3 * ((S : ℝ) / (d : ℝ)) ^ 2 := by
  have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp [hL', hd']

end TransceiverAndChannels

end Papers.arxiv_2608_13253
