module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasis Kratsios, Gregory Cousins, Haitz
   Sáez de Ocáriz Borde, Bum Jun Kim, Simone Brugiapaglia, "Every Feedforward Neural Network
   Definable in an o-Minimal Structure Has Finite Sample Complexity", arXiv:2605.07097 (v1),
   https://arxiv.org/abs/2605.07097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07097.Layers
public import Papers.arxiv_2605_07097.OMinimalVC
public import Papers.arxiv_2605_07097.PfaffianAndActivations
public import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
public import PaperLib.Analysis.AnalyticOMinimality.GabrielovSubanalytic
public import PaperLib.Analysis.AnalyticOMinimality.ExpansionBridge.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Definability of Normalization, Embedding, Fourier Positional, Pooling, and DEQ Layers

Formalizes Propositions 4.8–4.13, Definition 4.10, Remark B.10, and the Appendix B.3 proofs of
Kratsios, Cousins, Sáez de Ocáriz Borde, Kim, and Brugiapaglia (`arXiv:2605.07097v1`):
normalization layers (layer, group, instance, finite-batch, and RMS normalization), finite-index
embedding lookup, bounded and finite-domain Fourier positional encodings (plus the global sine and
cosine non-definability obstruction), average/max/multi-window pooling, and deep equilibrium (DEQ)
layers.

## Main declarations

- **Normalization layers**: `IsCoordBlockMap`, `IsCoordPartition`, `blockMean`, `blockVar`,
  `blockMeanSq`, `normLayerMap`, `normLayerJointMap`, `normLayerGate`, `layerNormMap`,
  `groupNormBlocks`, `instanceNormBlocks`, `batchNormBlocks`, `batchNormInferenceMap`,
  `rmsNormLayerMap`, `rmsNormLayerJointMap`, `norm_layer_definable`, `normLayerJoint_definable`,
  `layerNorm_definable`, `rmsNorm_layer_definable`, `rmsNormLayerJoint_definable`.
- **Embedding layers**: `embeddingDom`, `embeddingLayerEval`, `embeddingLayerMap`,
  `packEmbeddingInput`, `embeddingLayerGate`, `isSemialgebraic_embeddingDom`,
  `embedding_layer_definable`, `embedding_layer_definable_univ`.
- **Fourier positional encodings**: `fourierPairEquiv`, `boundedFourierPE`,
  `boundedFourierJointPE`, `boundedFourierPE_definable`,
  `boundedFourierPE_definable_restrictedAnalytic`, `boundedFourierPE_definable_anExp`,
  `boundedFourierJointPE_definable`, `boundedFourierPE_semialgebraic_of_finite`,
  `discretePosDom`, `boundedFourierPE_semialgebraic_discretePosDom`,
  `not_isDefinableFun_globalSin`, `not_isDefinableFun_globalCos`,
  `not_isDefinableFun_jointSinFreq`, `not_isDefinableMap_unbounded_fourierPE`.
- **Pooling layers**: `avgPoolMap`, `maxPoolMap`, `avgPool_pfaffian_and_definable`,
  `maxPool_semialgebraic_and_definable`, `PoolKind`, `windowPoolScalar`, `multiWindowPoolMap`,
  `multiWindowPool_definable`.
- **DEQ layers**: `deqLayerMap`, `deq_equilibrium_selector_definable`,
  `deq_layer_definable_of_unique`, `deq_layer_definable_of_unique_exp`,
  `deq_layer_definable_exists_skolem`, `deq_nonunique_counterexample`,
  `deq_linear_contraction_witness`.

## Source correspondence

- `00___arxiv.tex` (`arXiv:2605.07097v1`):
  - `\label{prop:normalization_layers_definable}` (`L769-793`, `L2821-2851`)
  - `\label{prop:embedding_layers_definable}` (`L803-819`, `L2854-2880`)
  - `\label{def:bounded_fourier_positional_encoding}`,
    `\label{prop:bounded_fourier_positional_encoding_definable}`,
    `\label{rmk:global_sine_not_definable}` (`L827-860`, `L2885-2906`)
  - `\label{prop:pooling_layers_definable}` (`L867-880`, `L2909-2944`)
  - `\label{prop:deq_layers_definable}` (`L889-914`, `L2947-2983`)

## Formalization Notes

In `00___arxiv.tex` (`arXiv:2605.07097v1`),
`\label{prop:deq_layers_definable}` (`L889-914`) assumes only existence of an equilibrium
$z_x \in Z$ satisfying $z_x = F(x, z_x)$, whereas its proof (`L2958-2960`, `L2981-2982`) relies on
uniqueness of the equilibrium fiber (`\Gamma_x` being a singleton). Without uniqueness or a
definable selection rule, an arbitrary selector `zSel` need not yield a definable map
`x ↦ G(x, zSel x)`, witnessed by `deq_nonunique_counterexample`. Both the repaired
unique-equilibrium theorem (`deq_layer_definable_of_unique`) and the existence-only definable
Skolem theorem (`deq_layer_definable_exists_skolem`) are formalized below.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_07097

open Set Finset Function
open Real (OMinimalStructure)

/-! ### Internal Definability Helpers -/

private theorem isDefinableMap_iff_isSemialgebraic_mapGraph {n m : ℕ}
    {U : Set (Fin n → ℝ)} {F : (Fin n → ℝ) → (Fin m → ℝ)} :
    Real.semialgebraicOMinimalStructure.IsDefinableMap U F ↔
      TauCeti.IsSemialgebraic (mapGraph U F) := by
  rw [isDefinableMap_iff_definable_graph, ← mapGraph_def, OMinimalStructure.isDefinable_iff,
    Real.mem_semialgebraicOMinimalStructure_definableSets_iff]

private theorem isDefinableFun_finset_sup' {S : OMinimalStructure} {ι : Type*} {n : ℕ}
    (s : Finset ι) (hs : s.Nonempty) {U : Set (Fin n → ℝ)} {F : ι → (Fin n → ℝ) → ℝ}
    (hF : ∀ i ∈ s, S.IsDefinableFun U (F i)) :
    S.IsDefinableFun U (fun x ↦ s.sup' hs (fun i ↦ F i x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    exact (hF a (Finset.mem_singleton_self a)).congr fun x _ ↦
      (Finset.sup'_singleton (f := fun i ↦ F i x)).symm
  | cons a t hat ht ih =>
    have hrest := ih fun i hi ↦ hF i (Finset.mem_cons_of_mem hi)
    exact ((hF a (Finset.mem_cons_self a t)).sup hrest).congr fun x _ ↦
      (Finset.sup'_cons ht (f := fun i ↦ F i x)).symm

private theorem isSemialgebraic_and_definable_of_semialgebraicMap {n m : ℕ}
    {U : Set (Fin n → ℝ)} {F : (Fin n → ℝ) → (Fin m → ℝ)}
    (hF : Real.semialgebraicOMinimalStructure.IsDefinableMap U F) :
    TauCeti.IsSemialgebraic (mapGraph U F) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableMap U F ∧
      ∀ S : OMinimalStructure, S.IsDefinableMap U F :=
  ⟨isDefinableMap_iff_isSemialgebraic_mapGraph.mp hF, hF,
    fun S ↦ isDefinableMap_of_semialgebraic S hF⟩

/-! ### 1. Normalization Layers (Proposition 4.8) -/

/-- A coordinate block assignment `G : Fin d → Finset (Fin d)` satisfying `i ∈ G i`. -/
def IsCoordBlockMap {d : ℕ} (G : Fin d → Finset (Fin d)) : Prop :=
  ∀ i : Fin d, i ∈ G i

lemma isCoordBlockMap_def {d : ℕ} (G : Fin d → Finset (Fin d)) :
    IsCoordBlockMap G = (∀ i : Fin d, i ∈ G i) := by rfl

@[simp] theorem isCoordBlockMap_iff {d : ℕ} {G : Fin d → Finset (Fin d)} :
    IsCoordBlockMap G ↔ ∀ i : Fin d, i ∈ G i := by rfl

theorem IsCoordBlockMap.nonempty {d : ℕ} {G : Fin d → Finset (Fin d)}
    (hG : IsCoordBlockMap G) (i : Fin d) : (G i).Nonempty :=
  ⟨i, hG i⟩

/-- A partition `G : Fin d → Finset (Fin d)` of coordinates `Fin d`: every `i ∈ G i`, and any two
blocks `G i`, `G j` are equal or disjoint. -/
def IsCoordPartition {d : ℕ} (G : Fin d → Finset (Fin d)) : Prop :=
  (∀ i : Fin d, i ∈ G i) ∧ (∀ i j : Fin d, G i = G j ∨ Disjoint (G i) (G j))

lemma isCoordPartition_def {d : ℕ} (G : Fin d → Finset (Fin d)) :
    IsCoordPartition G =
      ((∀ i : Fin d, i ∈ G i) ∧ (∀ i j : Fin d, G i = G j ∨ Disjoint (G i) (G j))) := by rfl

@[simp] theorem isCoordPartition_iff {d : ℕ} {G : Fin d → Finset (Fin d)} :
    IsCoordPartition G ↔
      (∀ i : Fin d, i ∈ G i) ∧ (∀ i j : Fin d, G i = G j ∨ Disjoint (G i) (G j)) := by rfl

theorem IsCoordPartition.isCoordBlockMap {d : ℕ} {G : Fin d → Finset (Fin d)}
    (hG : IsCoordPartition G) : IsCoordBlockMap G := hG.1

theorem IsCoordPartition.nonempty {d : ℕ} {G : Fin d → Finset (Fin d)}
    (hG : IsCoordPartition G) (i : Fin d) : (G i).Nonempty := ⟨i, hG.1 i⟩

/-- Membership characterization for blocks of a coordinate partition: `j ∈ G i ↔ G j = G i`. -/
theorem IsCoordPartition.mem_iff_eq {d : ℕ} {G : Fin d → Finset (Fin d)}
    (hG : IsCoordPartition G) {i j : Fin d} : j ∈ G i ↔ G j = G i := by
  constructor
  · intro hj
    rcases hG.2 j i with heq | hdisj
    · exact heq
    · exact False.elim (Finset.disjoint_left.mp hdisj (hG.1 j) hj)
  · intro heq; rw [← heq]; exact hG.1 j

/-- The blocks of a coordinate partition cover `Finset.univ`. -/
theorem IsCoordPartition.biUnion_eq_univ {d : ℕ} {G : Fin d → Finset (Fin d)}
    (hG : IsCoordPartition G) : Finset.univ.biUnion G = Finset.univ := by
  ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]; exact ⟨i, hG.1 i⟩

private theorem isCoordPartition_of_fiber {d : ℕ} {ι : Type*} [DecidableEq ι] (f : Fin d → ι) :
    IsCoordPartition (fun i ↦ Finset.univ.filter fun j ↦ f j = f i) := by
  refine ⟨fun i ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩, fun i j ↦ ?_⟩
  by_cases hij : f i = f j
  · left; ext k; simp [Finset.mem_filter, hij]
  · right; rw [Finset.disjoint_left]; intro k hki hkj
    rw [Finset.mem_filter] at hki hkj
    exact hij (hki.2.symm.trans hkj.2)

/-- Block mean `μ_G(x) = |G|⁻¹ ∑_{j ∈ G} x_j`. -/
def blockMean {d : ℕ} (G : Finset (Fin d)) (x : Fin d → ℝ) : ℝ :=
  (∑ j ∈ G, x j) / (G.card : ℝ)

lemma blockMean_def {d : ℕ} (G : Finset (Fin d)) (x : Fin d → ℝ) :
    blockMean G x = (∑ j ∈ G, x j) / (G.card : ℝ) := by rfl

/-- Block variance `σ_G²(x) = |G|⁻¹ ∑_{j ∈ G} (x_j - μ_G(x))²`. -/
def blockVar {d : ℕ} (G : Finset (Fin d)) (x : Fin d → ℝ) : ℝ :=
  (∑ j ∈ G, (x j - blockMean G x) ^ 2) / (G.card : ℝ)

lemma blockVar_def {d : ℕ} (G : Finset (Fin d)) (x : Fin d → ℝ) :
    blockVar G x = (∑ j ∈ G, (x j - blockMean G x) ^ 2) / (G.card : ℝ) := by rfl

/-- Block variance is always nonnegative. -/
theorem blockVar_nonneg {d : ℕ} (G : Finset (Fin d)) (x : Fin d → ℝ) : 0 ≤ blockVar G x :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Adding `ε > 0` to `blockVar G x` is strictly positive. -/
theorem blockVar_add_pos {d : ℕ} (G : Finset (Fin d)) (x : Fin d → ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < blockVar G x + ε :=
  add_pos_of_nonneg_of_pos (blockVar_nonneg G x) hε

/-- Mean squared magnitude `|G|⁻¹ ∑_{j ∈ G} x_j²` used in RMS normalization. -/
def blockMeanSq {d : ℕ} (G : Finset (Fin d)) (x : Fin d → ℝ) : ℝ :=
  (∑ j ∈ G, x j ^ 2) / (G.card : ℝ)

lemma blockMeanSq_def {d : ℕ} (G : Finset (Fin d)) (x : Fin d → ℝ) :
    blockMeanSq G x = (∑ j ∈ G, x j ^ 2) / (G.card : ℝ) := by rfl

/-- Mean squared magnitude is always nonnegative. -/
theorem blockMeanSq_nonneg {d : ℕ} (G : Finset (Fin d)) (x : Fin d → ℝ) : 0 ≤ blockMeanSq G x :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Adding `ε > 0` to `blockMeanSq G x` is strictly positive. -/
theorem blockMeanSq_add_pos {d : ℕ} (G : Finset (Fin d)) (x : Fin d → ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < blockMeanSq G x + ε :=
  add_pos_of_nonneg_of_pos (blockMeanSq_nonneg G x) hε

/-- Block-partitioned normalization map
`Norm_{γ, β, ε}(x)_i = γ_i * (x_i - μ_{G(i)}(x)) / √(σ_{G(i)}²(x) + ε) + β_i`. -/
def normLayerMap {d : ℕ} (G : Fin d → Finset (Fin d)) (γ β : Fin d → ℝ) (ε : ℝ)
    (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ γ i * ((x i - blockMean (G i) x) / Real.sqrt (blockVar (G i) x + ε)) + β i

lemma normLayerMap_def {d : ℕ} (G : Fin d → Finset (Fin d)) (γ β : Fin d → ℝ) (ε : ℝ)
    (x : Fin d → ℝ) :
    normLayerMap G γ β ε x =
      fun i ↦ γ i * ((x i - blockMean (G i) x) / Real.sqrt (blockVar (G i) x + ε)) + β i := by rfl

@[simp] theorem normLayerMap_apply {d : ℕ} (G : Fin d → Finset (Fin d)) (γ β : Fin d → ℝ)
    (ε : ℝ) (x : Fin d → ℝ) (i : Fin d) :
    normLayerMap G γ β ε x i =
      γ i * ((x i - blockMean (G i) x) / Real.sqrt (blockVar (G i) x + ε)) + β i := by rfl

/-- Jointly uncurried normalization layer `ℝ^{d + (d + d)} → ℝ^d` varying `(x, γ, β)` for fixed
`ε > 0`. -/
def normLayerJointMap {d : ℕ} (G : Fin d → Finset (Fin d)) (ε : ℝ)
    (z : Fin (d + (d + d)) → ℝ) : Fin d → ℝ :=
  normLayerMap G (OMinimalStructure.splitLeft (OMinimalStructure.splitRight z))
    (OMinimalStructure.splitRight (OMinimalStructure.splitRight z)) ε
    (OMinimalStructure.splitLeft z)

lemma normLayerJointMap_def {d : ℕ} (G : Fin d → Finset (Fin d)) (ε : ℝ)
    (z : Fin (d + (d + d)) → ℝ) :
    normLayerJointMap G ε z =
      normLayerMap G (OMinimalStructure.splitLeft (OMinimalStructure.splitRight z))
        (OMinimalStructure.splitRight (OMinimalStructure.splitRight z)) ε
        (OMinimalStructure.splitLeft z) := by rfl

@[simp] theorem normLayerJointMap_append {d : ℕ} (G : Fin d → Finset (Fin d)) (ε : ℝ)
    (x γ β : Fin d → ℝ) :
    normLayerJointMap G ε (Fin.append x (Fin.append γ β)) = normLayerMap G γ β ε x := by
  simp [normLayerJointMap_def]

/-- Packaging of parametric normalization `(x, (γ, β)) ↦ normLayerMap G γ β ε x` (`0 < d`) as a
`ParametricGate`. -/
@[expose] def normLayerGate {d : ℕ} (hd : 0 < d) (G : Fin d → Finset (Fin d)) (ε : ℝ) :
    ParametricGate where
  inDim := d
  paramDim := d + d
  outDim := d
  inDim_pos := hd
  paramDim_pos := Nat.add_pos_left hd d
  outDim_pos := hd
  eval := fun x θ ↦
    normLayerMap G (OMinimalStructure.splitLeft θ) (OMinimalStructure.splitRight θ) ε x

lemma normLayerGate_def {d : ℕ} (hd : 0 < d) (G : Fin d → Finset (Fin d)) (ε : ℝ) :
    (normLayerGate hd G ε).jointEval = normLayerJointMap G ε := by
  funext z; exact ParametricGate.jointEval_def (normLayerGate hd G ε) z

/-- Layer normalization specialization with the single block `Finset.univ`. -/
def layerNormMap {d : ℕ} (γ β : Fin d → ℝ) (ε : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  normLayerMap (fun _ ↦ Finset.univ) γ β ε x

lemma layerNormMap_def {d : ℕ} (γ β : Fin d → ℝ) (ε : ℝ) (x : Fin d → ℝ) :
    layerNormMap γ β ε x = normLayerMap (fun _ ↦ Finset.univ) γ β ε x := by rfl

theorem isCoordPartition_layerNorm (d : ℕ) :
    IsCoordPartition (fun _ : Fin d ↦ (Finset.univ : Finset (Fin d))) :=
  ⟨fun i ↦ Finset.mem_univ i, fun _ _ ↦ .inl rfl⟩

/-- Group normalization partition on `K * C` channels (`K` groups of `C` channels each). -/
def groupNormBlocks (K C : ℕ) : Fin (K * C) → Finset (Fin (K * C)) :=
  fun i ↦ Finset.univ.filter fun j ↦
    (finProdFinEquiv.symm j).1 = (finProdFinEquiv.symm i).1

theorem isCoordPartition_groupNormBlocks (K C : ℕ) :
    IsCoordPartition (groupNormBlocks K C) :=
  isCoordPartition_of_fiber fun i ↦ (finProdFinEquiv.symm i).1

/-- Instance normalization partition on `B * C` channels × `S` spatial entries (`(b, c)` blocks). -/
def instanceNormBlocks (B C S : ℕ) : Fin ((B * C) * S) → Finset (Fin ((B * C) * S)) :=
  groupNormBlocks (B * C) S

theorem isCoordPartition_instanceNormBlocks (B C S : ℕ) :
    IsCoordPartition (instanceNormBlocks B C S) :=
  isCoordPartition_groupNormBlocks (B * C) S

/-- Finite-batch normalization partition on `B * C` entries (`B` batch items × `C` features). -/
def batchNormBlocks (B C : ℕ) : Fin (B * C) → Finset (Fin (B * C)) :=
  fun i ↦ Finset.univ.filter fun j ↦
    (finProdFinEquiv.symm j).2 = (finProdFinEquiv.symm i).2

theorem isCoordPartition_batchNormBlocks (B C : ℕ) :
    IsCoordPartition (batchNormBlocks B C) :=
  isCoordPartition_of_fiber fun i ↦ (finProdFinEquiv.symm i).2

/-- Inference-time batch normalization map using fixed population mean `μ` and variance `σSq`. -/
def batchNormInferenceMap {d : ℕ} (γ β μ σSq : Fin d → ℝ) (ε : ℝ) (x : Fin d → ℝ) :
    Fin d → ℝ :=
  fun i ↦ γ i * ((x i - μ i) / Real.sqrt (σSq i + ε)) + β i

lemma batchNormInferenceMap_def {d : ℕ} (γ β μ σSq : Fin d → ℝ) (ε : ℝ) (x : Fin d → ℝ) :
    batchNormInferenceMap γ β μ σSq ε x =
      fun i ↦ γ i * ((x i - μ i) / Real.sqrt (σSq i + ε)) + β i := by rfl

/-- Inference-time batch normalization is an affine (hence polynomial) map in `x`. -/
theorem isPolynomialMap_batchNormInferenceMap {d : ℕ} (γ β μ σSq : Fin d → ℝ) (ε : ℝ) :
    IsPolynomialMap (batchNormInferenceMap γ β μ σSq ε) := by
  rw [isPolynomialMap_iff]; intro i
  refine ⟨MvPolynomial.C (γ i / Real.sqrt (σSq i + ε)) *
      (MvPolynomial.X i - MvPolynomial.C (μ i)) + MvPolynomial.C (β i), fun x ↦ ?_⟩
  simp only [batchNormInferenceMap_def, map_add, map_mul, map_sub, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  ring

theorem batchNormInference_definable {d : ℕ} (γ β μ σSq : Fin d → ℝ) (ε : ℝ) :
    IsPolynomialMap (batchNormInferenceMap γ β μ σSq ε) ∧
      TauCeti.IsSemialgebraic (mapGraph Set.univ (batchNormInferenceMap γ β μ σSq ε)) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableMap Set.univ
        (batchNormInferenceMap γ β μ σSq ε) ∧
      ∀ S : OMinimalStructure, S.IsDefinableMap Set.univ (batchNormInferenceMap γ β μ σSq ε) := by
  have hpoly := isPolynomialMap_batchNormInferenceMap γ β μ σSq ε
  obtain ⟨hsa, halg, hall, _⟩ := polynomial_map_definable hpoly
  exact ⟨hpoly, hsa, halg, hall⟩

/-- RMS normalization map `RMSNorm_{γ, ε}(x)_i = γ_i * x_i / √(blockMeanSq_{G(i)}(x) + ε)`. -/
def rmsNormLayerMap {d : ℕ} (G : Fin d → Finset (Fin d)) (γ : Fin d → ℝ) (ε : ℝ)
    (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ γ i * (x i / Real.sqrt (blockMeanSq (G i) x + ε))

lemma rmsNormLayerMap_def {d : ℕ} (G : Fin d → Finset (Fin d)) (γ : Fin d → ℝ) (ε : ℝ)
    (x : Fin d → ℝ) :
    rmsNormLayerMap G γ ε x =
      fun i ↦ γ i * (x i / Real.sqrt (blockMeanSq (G i) x + ε)) := by rfl

@[simp] theorem rmsNormLayerMap_apply {d : ℕ} (G : Fin d → Finset (Fin d)) (γ : Fin d → ℝ)
    (ε : ℝ) (x : Fin d → ℝ) (i : Fin d) :
    rmsNormLayerMap G γ ε x i = γ i * (x i / Real.sqrt (blockMeanSq (G i) x + ε)) := by rfl

/-- Jointly uncurried RMS normalization layer `ℝ^{d + d} → ℝ^d` varying `(x, γ)` for `ε > 0`. -/
def rmsNormLayerJointMap {d : ℕ} (G : Fin d → Finset (Fin d)) (ε : ℝ) (z : Fin (d + d) → ℝ) :
    Fin d → ℝ :=
  rmsNormLayerMap G (OMinimalStructure.splitRight z) ε (OMinimalStructure.splitLeft z)

lemma rmsNormLayerJointMap_def {d : ℕ} (G : Fin d → Finset (Fin d)) (ε : ℝ)
    (z : Fin (d + d) → ℝ) :
    rmsNormLayerJointMap G ε z =
      rmsNormLayerMap G (OMinimalStructure.splitRight z) ε (OMinimalStructure.splitLeft z) := by rfl

theorem rmsNormLayerJointMap_append {d : ℕ} (G : Fin d → Finset (Fin d)) (ε : ℝ)
    (x γ : Fin d → ℝ) :
    rmsNormLayerJointMap G ε (Fin.append x γ) = rmsNormLayerMap G γ ε x := by
  simp [rmsNormLayerJointMap_def]

private theorem isDefinableFun_blockMean_comp {S : OMinimalStructure} {p d : ℕ}
    {U : Set (Fin p → ℝ)} (hU : S.IsDefinable U) {X : (Fin p → ℝ) → Fin d → ℝ}
    (hX : S.IsDefinableMap U X) {G : Finset (Fin d)} (hG : G.Nonempty) :
    S.IsDefinableFun U (fun z ↦ blockMean G (X z)) :=
  ((isDefinableFun_sum G hU fun j _ ↦ hX.2 j).div
    (OMinimalStructure.IsDefinableFun.const hU (G.card : ℝ))
    (fun _ _ ↦ Nat.cast_ne_zero.mpr hG.card_pos.ne')).congr fun _ _ ↦ rfl

private theorem isDefinableFun_blockVar_comp {S : OMinimalStructure} {p d : ℕ}
    {U : Set (Fin p → ℝ)} (hU : S.IsDefinable U) {X : (Fin p → ℝ) → Fin d → ℝ}
    (hX : S.IsDefinableMap U X) {G : Finset (Fin d)} (hG : G.Nonempty) :
    S.IsDefinableFun U (fun z ↦ blockVar G (X z)) := by
  have hmean := isDefinableFun_blockMean_comp hU hX hG
  have hsum : S.IsDefinableFun U (fun z ↦ ∑ j ∈ G, (X z j - blockMean G (X z)) ^ 2) :=
    isDefinableFun_sum G hU fun j _ ↦
      (((hX.2 j).sub hmean).mul ((hX.2 j).sub hmean)).congr fun _ _ ↦ (sq _).symm
  exact (hsum.div (OMinimalStructure.IsDefinableFun.const hU (G.card : ℝ))
    (fun _ _ ↦ Nat.cast_ne_zero.mpr hG.card_pos.ne')).congr fun _ _ ↦ rfl

private theorem isDefinableFun_blockMeanSq_comp {S : OMinimalStructure} {p d : ℕ}
    {U : Set (Fin p → ℝ)} (hU : S.IsDefinable U) {X : (Fin p → ℝ) → Fin d → ℝ}
    (hX : S.IsDefinableMap U X) {G : Finset (Fin d)} (hG : G.Nonempty) :
    S.IsDefinableFun U (fun z ↦ blockMeanSq G (X z)) :=
  ((isDefinableFun_sum G hU fun j _ ↦
    ((hX.2 j).mul (hX.2 j)).congr fun _ _ ↦ (sq _).symm).div
    (OMinimalStructure.IsDefinableFun.const hU (G.card : ℝ))
    (fun _ _ ↦ Nat.cast_ne_zero.mpr hG.card_pos.ne')).congr fun _ _ ↦ rfl

private theorem isDefinableMap_normLayerComp {S : OMinimalStructure} {p d : ℕ}
    {U : Set (Fin p → ℝ)} (hU : S.IsDefinable U) (G : Fin d → Finset (Fin d))
    (hG : ∀ i : Fin d, (G i).Nonempty) {ε : ℝ} (hε : 0 < ε)
    {X Γ Β : (Fin p → ℝ) → Fin d → ℝ}
    (hX : S.IsDefinableMap U X) (hΓ : S.IsDefinableMap U Γ) (hΒ : S.IsDefinableMap U Β) :
    S.IsDefinableMap U (fun z ↦ normLayerMap G (Γ z) (Β z) ε (X z)) := by
  refine ⟨hU, fun i ↦ ?_⟩
  have hmean := isDefinableFun_blockMean_comp hU hX (hG i)
  have hvar := isDefinableFun_blockVar_comp hU hX (hG i)
  have hrad := (hvar.add (OMinimalStructure.IsDefinableFun.const hU ε)).sqrt
    fun z _ ↦ (blockVar_add_pos (G i) (X z) hε).le
  have hden : ∀ z ∈ U, Real.sqrt (blockVar (G i) (X z) + ε) ≠ 0 := fun z _ ↦
    (Real.sqrt_pos.mpr (blockVar_add_pos (G i) (X z) hε)).ne'
  exact (((hΓ.2 i).mul (((hX.2 i).sub hmean).div hrad hden)).add (hΒ.2 i)).congr
    fun _ _ ↦ rfl

private theorem isDefinableMap_rmsNormLayerComp {S : OMinimalStructure} {p d : ℕ}
    {U : Set (Fin p → ℝ)} (hU : S.IsDefinable U) (G : Fin d → Finset (Fin d))
    (hG : ∀ i : Fin d, (G i).Nonempty) {ε : ℝ} (hε : 0 < ε) {X Γ : (Fin p → ℝ) → Fin d → ℝ}
    (hX : S.IsDefinableMap U X) (hΓ : S.IsDefinableMap U Γ) :
    S.IsDefinableMap U (fun z ↦ rmsNormLayerMap G (Γ z) ε (X z)) := by
  refine ⟨hU, fun i ↦ ?_⟩
  have hms := isDefinableFun_blockMeanSq_comp hU hX (hG i)
  have hrad := (hms.add (OMinimalStructure.IsDefinableFun.const hU ε)).sqrt
    fun z _ ↦ (blockMeanSq_add_pos (G i) (X z) hε).le
  have hden : ∀ z ∈ U, Real.sqrt (blockMeanSq (G i) (X z) + ε) ≠ 0 := fun z _ ↦
    (Real.sqrt_pos.mpr (blockMeanSq_add_pos (G i) (X z) hε)).ne'
  exact ((hΓ.2 i).mul ((hX.2 i).div hrad hden)).congr fun _ _ ↦ rfl

/-- Definability of `normLayerMap` for any nonempty coordinate block family `G` and `ε > 0`. -/
theorem norm_layer_definable_of_nonempty {d : ℕ} (G : Fin d → Finset (Fin d))
    (hG : ∀ i : Fin d, (G i).Nonempty) (γ β : Fin d → ℝ) {ε : ℝ} (hε : 0 < ε) :
    TauCeti.IsSemialgebraic (mapGraph Set.univ (normLayerMap G γ β ε)) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableMap Set.univ (normLayerMap G γ β ε) ∧
      ∀ S : OMinimalStructure, S.IsDefinableMap Set.univ (normLayerMap G γ β ε) := by
  have hU := OMinimalStructure.IsDefinable.univ Real.semialgebraicOMinimalStructure d
  exact isSemialgebraic_and_definable_of_semialgebraicMap
    (isDefinableMap_normLayerComp hU G hG hε
      (isDefinableMap_id Real.semialgebraicOMinimalStructure hU)
      (isDefinableMap_const Real.semialgebraicOMinimalStructure hU γ)
      (isDefinableMap_const Real.semialgebraicOMinimalStructure hU β))

/-- **Definability of Standard Normalization Layers**: for any coordinate partition `G` of `Fin d`,
parameters `γ, β : Fin d → ℝ`, and `ε > 0`, `normLayerMap G γ β ε` has a semialgebraic graph and
is definable in `ℝ_alg` and in every o-minimal expansion of `ℝ`. -/
theorem norm_layer_definable {d : ℕ} {G : Fin d → Finset (Fin d)} (hG : IsCoordPartition G)
    (γ β : Fin d → ℝ) {ε : ℝ} (hε : 0 < ε) :
    TauCeti.IsSemialgebraic (mapGraph Set.univ (normLayerMap G γ β ε)) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableMap Set.univ (normLayerMap G γ β ε) ∧
      ∀ S : OMinimalStructure, S.IsDefinableMap Set.univ (normLayerMap G γ β ε) :=
  norm_layer_definable_of_nonempty G hG.nonempty γ β hε

/-- Joint semialgebraic and o-minimal definability of `normLayerJointMap G ε` varying `(x, γ, β)`.
-/
theorem normLayerJoint_definable {d : ℕ} (G : Fin d → Finset (Fin d))
    (hG : ∀ i : Fin d, (G i).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    TauCeti.IsSemialgebraic (mapGraph Set.univ (normLayerJointMap G ε)) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableMap Set.univ (normLayerJointMap G ε) ∧
      ∀ S : OMinimalStructure, S.IsDefinableMap Set.univ (normLayerJointMap G ε) := by
  have hU := OMinimalStructure.IsDefinable.univ Real.semialgebraicOMinimalStructure (d + (d + d))
  have hR := isDefinableMap_splitRight Real.semialgebraicOMinimalStructure (p := d) (n := d + d) hU
  have hU2 := OMinimalStructure.IsDefinable.univ Real.semialgebraicOMinimalStructure (d + d)
  exact isSemialgebraic_and_definable_of_semialgebraicMap
    (isDefinableMap_normLayerComp hU G hG hε
      (isDefinableMap_splitLeft Real.semialgebraicOMinimalStructure hU)
      ((isDefinableMap_splitLeft Real.semialgebraicOMinimalStructure hU2).comp hR
        (Set.mapsTo_univ _ _))
      ((isDefinableMap_splitRight Real.semialgebraicOMinimalStructure hU2).comp hR
        (Set.mapsTo_univ _ _)))

/-- `normLayerGate` is jointly definable in every o-minimal structure `S` on `ℝ` for `ε > 0`. -/
theorem isDefinableIn_normLayerGate (S : OMinimalStructure) {d : ℕ} (hd : 0 < d)
    (G : Fin d → Finset (Fin d)) (hG : ∀ i : Fin d, (G i).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    (normLayerGate hd G ε).IsDefinableIn S := by
  rw [ParametricGate.isDefinableIn_iff, normLayerGate_def]
  exact (normLayerJoint_definable G hG hε).2.2 S

/-- Layer normalization (`G = fun _ ↦ Finset.univ`) is semialgebraic and definable in every `S`. -/
theorem layerNorm_definable {d : ℕ} (γ β : Fin d → ℝ) {ε : ℝ} (hε : 0 < ε) :
    TauCeti.IsSemialgebraic (mapGraph Set.univ (layerNormMap γ β ε)) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableMap Set.univ (layerNormMap γ β ε) ∧
      ∀ S : OMinimalStructure, S.IsDefinableMap Set.univ (layerNormMap γ β ε) :=
  norm_layer_definable (isCoordPartition_layerNorm d) γ β hε

/-- **Definability of RMS Normalization Layers**: for nonempty blocks `G`, gain `γ`, and `ε > 0`,
`rmsNormLayerMap G γ ε` is semialgebraic and definable in every o-minimal structure `S` on `ℝ`. -/
theorem rmsNorm_layer_definable {d : ℕ} (G : Fin d → Finset (Fin d))
    (hG : ∀ i : Fin d, (G i).Nonempty) (γ : Fin d → ℝ) {ε : ℝ} (hε : 0 < ε) :
    TauCeti.IsSemialgebraic (mapGraph Set.univ (rmsNormLayerMap G γ ε)) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableMap Set.univ (rmsNormLayerMap G γ ε) ∧
      ∀ S : OMinimalStructure, S.IsDefinableMap Set.univ (rmsNormLayerMap G γ ε) := by
  have hU := OMinimalStructure.IsDefinable.univ Real.semialgebraicOMinimalStructure d
  exact isSemialgebraic_and_definable_of_semialgebraicMap
    (isDefinableMap_rmsNormLayerComp hU G hG hε
      (isDefinableMap_id Real.semialgebraicOMinimalStructure hU)
      (isDefinableMap_const Real.semialgebraicOMinimalStructure hU γ))

/-- Joint semialgebraic and o-minimal definability of `rmsNormLayerJointMap G ε` varying `(x, γ)`.
-/
theorem rmsNormLayerJoint_definable {d : ℕ} (G : Fin d → Finset (Fin d))
    (hG : ∀ i : Fin d, (G i).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    TauCeti.IsSemialgebraic (mapGraph Set.univ (rmsNormLayerJointMap G ε)) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableMap Set.univ (rmsNormLayerJointMap G ε) ∧
      ∀ S : OMinimalStructure, S.IsDefinableMap Set.univ (rmsNormLayerJointMap G ε) := by
  have hU := OMinimalStructure.IsDefinable.univ Real.semialgebraicOMinimalStructure (d + d)
  exact isSemialgebraic_and_definable_of_semialgebraicMap
    (isDefinableMap_rmsNormLayerComp hU G hG hε
      (isDefinableMap_splitLeft Real.semialgebraicOMinimalStructure hU)
      (isDefinableMap_splitRight Real.semialgebraicOMinimalStructure hU))

/-- Intended-domain witness: `groupNormBlocks 2 2` partitions `Fin 4` into two 2-element blocks,
yielding a definable normalization map. -/
theorem groupNorm_nontrivial_witness :
    IsCoordPartition (groupNormBlocks 2 2) ∧ (groupNormBlocks 2 2 0).card = 2 ∧
      ∀ S : OMinimalStructure,
        S.IsDefinableMap Set.univ (normLayerMap (groupNormBlocks 2 2) 1 0 1) :=
  ⟨isCoordPartition_groupNormBlocks 2 2, by decide,
    (norm_layer_definable (isCoordPartition_groupNormBlocks 2 2) 1 0 one_pos).2.2⟩

/-! ### 2. Embedding Layers (Proposition 4.9) -/

/-- Valid joint domain `{1, ..., N} × ℝ^{N × d}` embedded in `Fin (1 + N * d) → ℝ` as
`{z | ∃ r : Fin N, z 0 = (r.1 + 1 : ℝ)}`. -/
def embeddingDom (N d : ℕ) : Set (Fin (1 + N * d) → ℝ) :=
  {z | ∃ r : Fin N, z 0 = (r.1 + 1 : ℝ)}

lemma embeddingDom_def (N d : ℕ) :
    embeddingDom N d = {z : Fin (1 + N * d) → ℝ | ∃ r : Fin N, z 0 = (r.1 + 1 : ℝ)} := by rfl

@[simp] theorem mem_embeddingDom_iff {N d : ℕ} {z : Fin (1 + N * d) → ℝ} :
    z ∈ embeddingDom N d ↔ ∃ r : Fin N, z 0 = (r.1 + 1 : ℝ) := by rfl

/-- Row lookup `Emb(i, E) = E_{i, :}` on vocabulary index `i : Fin N` and embedding matrix `E`. -/
def embeddingLayerEval {N d : ℕ} (i : Fin N) (E : Matrix (Fin N) (Fin d) ℝ) : Fin d → ℝ :=
  fun j ↦ E i j

lemma embeddingLayerEval_def {N d : ℕ} (i : Fin N) (E : Matrix (Fin N) (Fin d) ℝ) :
    embeddingLayerEval i E = fun j ↦ E i j := by rfl

@[simp] theorem embeddingLayerEval_apply {N d : ℕ} (i : Fin N) (E : Matrix (Fin N) (Fin d) ℝ)
    (j : Fin d) : embeddingLayerEval i E j = E i j := by rfl

/-- Uncurried finite-vocabulary embedding lookup map on `Fin (1 + N * d) → ℝ`. -/
def embeddingLayerMap {N d : ℕ} (z : Fin (1 + N * d) → ℝ) : Fin d → ℝ :=
  fun j ↦ ∑ r : Fin N, propIndicator (z 0 = (r.1 + 1 : ℝ)) *
    z (Fin.natAdd 1 (finProdFinEquiv (r, j)))

lemma embeddingLayerMap_def {N d : ℕ} (z : Fin (1 + N * d) → ℝ) :
    embeddingLayerMap z = fun j ↦ ∑ r : Fin N,
      propIndicator (z 0 = (r.1 + 1 : ℝ)) * z (Fin.natAdd 1 (finProdFinEquiv (r, j))) := by rfl

@[simp] theorem embeddingLayerMap_apply {N d : ℕ} (z : Fin (1 + N * d) → ℝ) (j : Fin d) :
    embeddingLayerMap z j = ∑ r : Fin N,
      propIndicator (z 0 = (r.1 + 1 : ℝ)) * z (Fin.natAdd 1 (finProdFinEquiv (r, j))) := by rfl

/-- Pack `(i, E) ∈ Fin N × Matrix (Fin N) (Fin d) ℝ` into `Fin (1 + N * d) → ℝ`. -/
def packEmbeddingInput {N d : ℕ} (i : Fin N) (E : Matrix (Fin N) (Fin d) ℝ) :
    Fin (1 + N * d) → ℝ :=
  Fin.append ![(i.1 + 1 : ℝ)] (vecMatrix E)

lemma packEmbeddingInput_def {N d : ℕ} (i : Fin N) (E : Matrix (Fin N) (Fin d) ℝ) :
    packEmbeddingInput i E = Fin.append ![(i.1 + 1 : ℝ)] (vecMatrix E) := by rfl

theorem packEmbeddingInput_mem_embeddingDom {N d : ℕ} (i : Fin N)
    (E : Matrix (Fin N) (Fin d) ℝ) : packEmbeddingInput i E ∈ embeddingDom N d := by
  refine ⟨i, ?_⟩
  change Fin.append ![(i.1 + 1 : ℝ)] (vecMatrix E) (Fin.castAdd (N * d) 0) = (i.1 + 1 : ℝ)
  rw [Fin.append_left]; rfl

theorem embeddingLayerMap_of_eq {N d : ℕ} {z : Fin (1 + N * d) → ℝ} {i : Fin N}
    (hz : z 0 = (i.1 + 1 : ℝ)) :
    embeddingLayerMap z = fun j ↦ z (Fin.natAdd 1 (finProdFinEquiv (i, j))) := by
  ext j
  rw [embeddingLayerMap_apply, Finset.sum_eq_single i]
  · rw [propIndicator_of_true hz, one_mul]
  · intro r _ hri
    have hne : z 0 ≠ (r.1 + 1 : ℝ) := by
      rw [hz]; intro heq; apply hri
      exact Fin.ext (by exact_mod_cast (add_right_cancel heq).symm)
    rw [propIndicator_of_false hne, zero_mul]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

@[simp] theorem embeddingLayerMap_pack {N d : ℕ} (i : Fin N) (E : Matrix (Fin N) (Fin d) ℝ) :
    embeddingLayerMap (packEmbeddingInput i E) = embeddingLayerEval i E := by
  have hz0 : packEmbeddingInput i E 0 = (i.1 + 1 : ℝ) := by
    change Fin.append ![(i.1 + 1 : ℝ)] (vecMatrix E) (Fin.castAdd (N * d) 0) = (i.1 + 1 : ℝ)
    rw [Fin.append_left]; rfl
  rw [embeddingLayerMap_of_eq hz0]
  ext j
  change Fin.append ![(i.1 + 1 : ℝ)] (vecMatrix E)
    (Fin.natAdd 1 (finProdFinEquiv (i, j))) = E i j
  rw [Fin.append_right, vecMatrix_apply_equiv]

/-- The discrete-token embedding domain `embeddingDom N d` is semialgebraic. -/
theorem isSemialgebraic_embeddingDom (N d : ℕ) : TauCeti.IsSemialgebraic (embeddingDom N d) := by
  have heq : embeddingDom N d = ⋃ r : Fin N, {z : Fin (1 + N * d) → ℝ |
      MvPolynomial.eval z (MvPolynomial.X 0 - MvPolynomial.C (r.1 + 1 : ℝ)) = 0} := by
    ext z; simp [sub_eq_zero]
  rw [heq]; exact TauCeti.IsSemialgebraic.iUnion fun _ ↦ TauCeti.isSemialgebraic_eval_eq_zero _

/-- The embedding domain `embeddingDom N d` is definable in every o-minimal structure `S` on `ℝ`.
-/
theorem isDefinable_embeddingDom (S : OMinimalStructure) (N d : ℕ) :
    S.IsDefinable (embeddingDom N d) :=
  isDefinable_of_isSemialgebraic S (isSemialgebraic_embeddingDom N d)

/-- **Definability of Embedding Layers**: on `embeddingDom N d`, `embeddingLayerMap` has a
semialgebraic graph (a finite union of affine-linear slices) and is definable in `ℝ_alg` and in
every o-minimal structure `S` on `ℝ`. -/
theorem embedding_layer_definable (N d : ℕ) :
    TauCeti.IsSemialgebraic (mapGraph (embeddingDom N d) (embeddingLayerMap (N := N) (d := d))) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableMap (embeddingDom N d)
        (embeddingLayerMap (N := N) (d := d)) ∧
      ∀ S : OMinimalStructure, S.IsDefinableMap (embeddingDom N d)
        (embeddingLayerMap (N := N) (d := d)) := by
  have hsa : TauCeti.IsSemialgebraic
      (mapGraph (embeddingDom N d) (embeddingLayerMap (N := N) (d := d))) := by
    let slice : Fin N → Set (Fin ((1 + N * d) + d) → ℝ) := fun r ↦
      {w | w (Fin.castAdd d (0 : Fin (1 + N * d))) = (r.1 + 1 : ℝ)} ∩
        ⋂ j : Fin d, {w | w (Fin.natAdd (1 + N * d) j) =
          w (Fin.castAdd d (Fin.natAdd 1 (finProdFinEquiv (r, j))))}
    have heq : mapGraph (embeddingDom N d) (embeddingLayerMap (N := N) (d := d)) =
        ⋃ r : Fin N, slice r := by
      ext w
      simp only [mem_mapGraph_iff, mem_embeddingDom_iff, mem_iUnion, mem_inter_iff, mem_iInter,
        mem_ofPred_eq, funext_iff, slice]
      constructor
      · rintro ⟨⟨r, hr⟩, hw⟩; refine ⟨r, hr, fun j ↦ ?_⟩
        have hwj := hw j; rw [embeddingLayerMap_of_eq hr] at hwj; exact hwj
      · rintro ⟨r, hr, hw⟩; refine ⟨⟨r, hr⟩, fun j ↦ ?_⟩
        rw [embeddingLayerMap_of_eq hr]; exact hw j
    rw [heq]
    refine TauCeti.IsSemialgebraic.iUnion fun r ↦ ?_
    have hslice : slice r =
        {w | MvPolynomial.eval w (MvPolynomial.X (Fin.castAdd d (0 : Fin (1 + N * d)))) =
            MvPolynomial.eval w (MvPolynomial.C (r.1 + 1 : ℝ))} ∩
          ⋂ j : Fin d, {w | MvPolynomial.eval w (MvPolynomial.X (Fin.natAdd (1 + N * d) j)) =
            MvPolynomial.eval w
              (MvPolynomial.X (Fin.castAdd d (Fin.natAdd 1 (finProdFinEquiv (r, j)))))} := by
      ext w; simp [slice]
    rw [hslice]
    exact (TauCeti.isSemialgebraic_eval_eq (MvPolynomial.X (Fin.castAdd d (0 : Fin (1 + N * d))))
      (MvPolynomial.C (r.1 + 1 : ℝ))).inter (TauCeti.IsSemialgebraic.iInter fun j ↦
        TauCeti.isSemialgebraic_eval_eq (MvPolynomial.X (Fin.natAdd (1 + N * d) j))
          (MvPolynomial.X (Fin.castAdd d (Fin.natAdd 1 (finProdFinEquiv (r, j))))))
  exact isSemialgebraic_and_definable_of_semialgebraicMap
    (isDefinableMap_iff_isSemialgebraic_mapGraph.mpr hsa)

/-- Total `Set.univ` extension of `embeddingLayerMap` (returning `0` off `embeddingDom N d`) is
semialgebraic and definable in every o-minimal structure `S` on `ℝ`. -/
theorem embedding_layer_definable_univ (N d : ℕ) :
    TauCeti.IsSemialgebraic (mapGraph Set.univ (embeddingLayerMap (N := N) (d := d))) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableMap Set.univ
        (embeddingLayerMap (N := N) (d := d)) ∧
      ∀ S : OMinimalStructure, S.IsDefinableMap Set.univ
        (embeddingLayerMap (N := N) (d := d)) := by
  have hDom := isDefinable_embeddingDom Real.semialgebraicOMinimalStructure N d
  have hU := OMinimalStructure.IsDefinable.univ Real.semialgebraicOMinimalStructure (1 + N * d)
  have hRest := (embedding_layer_definable N d).2.1
  refine isSemialgebraic_and_definable_of_semialgebraicMap ⟨hU, fun j ↦ ?_⟩
  have hzero : ∀ z ∈ (embeddingDom N d)ᶜ, embeddingLayerMap (N := N) (d := d) z j = 0 :=
    fun z hz ↦ Finset.sum_eq_zero fun r _ ↦ by
      rw [propIndicator_of_false (fun heq ↦ hz ⟨r, heq⟩), zero_mul]
  rw [← union_compl_self (embeddingDom N d)]
  exact (hRest.2 j).glue (OMinimalStructure.IsDefinableFun.const hDom.compl 0)
    (fun _ _ ↦ rfl) (fun z hz ↦ hzero z hz.1)

/-- Packaging of finite-vocabulary embedding lookup as a `PartialParametricGate` (`0 < N`,
`0 < d`) on `embeddingDom N d`. -/
@[expose] def embeddingLayerGate {N d : ℕ} (hN : 0 < N) (hd : 0 < d) : PartialParametricGate where
  inDim := 1
  paramDim := N * d
  outDim := d
  inDim_pos := one_pos
  paramDim_pos := Nat.mul_pos hN hd
  outDim_pos := hd
  dom := embeddingDom N d
  eval := fun i Evec ↦ embeddingLayerMap (Fin.append i Evec)

lemma embeddingLayerGate_def {N d : ℕ} (hN : 0 < N) (hd : 0 < d) :
    (embeddingLayerGate hN hd).jointEval = embeddingLayerMap := by
  funext z
  rw [PartialParametricGate.jointEval_def]
  exact congrArg embeddingLayerMap (OMinimalStructure.append_splitLeft_splitRight z)

theorem isDefinableIn_embeddingLayerGate (S : OMinimalStructure) {N d : ℕ}
    (hN : 0 < N) (hd : 0 < d) : (embeddingLayerGate hN hd).IsDefinableIn S := by
  rw [PartialParametricGate.isDefinableIn_iff, embeddingLayerGate_def]
  exact (embedding_layer_definable N d).2.2 S

/-! ### 3. Bounded Fourier Positional Encodings and Global Sine Obstruction
(Definition 4.10, Proposition 4.11, Remark B.10) -/

/-- Canonical pairing equivalence `Fin M × Fin 2 ≃ Fin (2 * M)` mapping `(j, 0) ↦ 2 * j` and
`(j, 1) ↦ 2 * j + 1`. -/
def fourierPairEquiv (M : ℕ) : Fin M × Fin 2 ≃ Fin (2 * M) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm M 2))

lemma fourierPairEquiv_def (M : ℕ) :
    fourierPairEquiv M = finProdFinEquiv.trans (finCongr (Nat.mul_comm M 2)) := by rfl

@[simp] theorem fourierPairEquiv_val_zero {M : ℕ} (j : Fin M) :
    (fourierPairEquiv M (j, 0) : Fin (2 * M)).1 = 2 * j.1 := by
  change (finProdFinEquiv (j, (0 : Fin 2))).1 = 2 * j.1
  simp [finProdFinEquiv]

@[simp] theorem fourierPairEquiv_val_one {M : ℕ} (j : Fin M) :
    (fourierPairEquiv M (j, 1) : Fin (2 * M)).1 = 2 * j.1 + 1 := by
  change (finProdFinEquiv (j, (1 : Fin 2))).1 = 2 * j.1 + 1
  simp [finProdFinEquiv]; omega

/-- Bounded Fourier positional encoding
`PE_{Ω, φ}(t) = (sin(2π ⟨ω_j, t⟩ + φ_j), cos(2π ⟨ω_j, t⟩ + φ_j))_{j=1}^M`. -/
def boundedFourierPE {r M : ℕ} (ω : Fin M → Fin r → ℝ) (φ : Fin M → ℝ) (t : Fin r → ℝ) :
    Fin (2 * M) → ℝ :=
  fun m ↦
    let p := (fourierPairEquiv M).symm m
    let angle := 2 * Real.pi * (∑ i : Fin r, ω p.1 i * t i) + φ p.1
    if p.2 = 0 then Real.sin angle else Real.cos angle

lemma boundedFourierPE_def {r M : ℕ} (ω : Fin M → Fin r → ℝ) (φ : Fin M → ℝ)
    (t : Fin r → ℝ) (m : Fin (2 * M)) :
    boundedFourierPE ω φ t m =
      let p := (fourierPairEquiv M).symm m
      let angle := 2 * Real.pi * (∑ i : Fin r, ω p.1 i * t i) + φ p.1
      if p.2 = 0 then Real.sin angle else Real.cos angle := by rfl

@[simp] theorem boundedFourierPE_apply_zero {r M : ℕ} (ω : Fin M → Fin r → ℝ) (φ : Fin M → ℝ)
    (t : Fin r → ℝ) (j : Fin M) :
    boundedFourierPE ω φ t (fourierPairEquiv M (j, 0)) =
      Real.sin (2 * Real.pi * (∑ i : Fin r, ω j i * t i) + φ j) := by
  simp [boundedFourierPE_def]

@[simp] theorem boundedFourierPE_apply_one {r M : ℕ} (ω : Fin M → Fin r → ℝ) (φ : Fin M → ℝ)
    (t : Fin r → ℝ) (j : Fin M) :
    boundedFourierPE ω φ t (fourierPairEquiv M (j, 1)) =
      Real.cos (2 * Real.pi * (∑ i : Fin r, ω j i * t i) + φ j) := by
  simp [boundedFourierPE_def]

/-- Jointly uncurried Fourier positional encoding `(t, ω, φ) ↦ boundedFourierPE ω φ t` on
`Fin (r + (M * r + M)) → ℝ`. -/
def boundedFourierJointPE {r M : ℕ} (z : Fin (r + (M * r + M)) → ℝ) : Fin (2 * M) → ℝ :=
  boundedFourierPE
    (fun j i ↦ OMinimalStructure.splitLeft (OMinimalStructure.splitRight z)
      (finProdFinEquiv (j, i)))
    (OMinimalStructure.splitRight (OMinimalStructure.splitRight z))
    (OMinimalStructure.splitLeft z)

lemma boundedFourierJointPE_def {r M : ℕ} (z : Fin (r + (M * r + M)) → ℝ) :
    boundedFourierJointPE z =
      boundedFourierPE
        (fun j i ↦ OMinimalStructure.splitLeft (OMinimalStructure.splitRight z)
          (finProdFinEquiv (j, i)))
        (OMinimalStructure.splitRight (OMinimalStructure.splitRight z))
        (OMinimalStructure.splitLeft z) := by rfl

theorem boundedFourierJointPE_append {r M : ℕ} (t : Fin r → ℝ) (ω : Fin M → Fin r → ℝ)
    (φ : Fin M → ℝ) :
    boundedFourierJointPE
      (Fin.append t (Fin.append (fun k ↦ ω (finProdFinEquiv.symm k).1
        (finProdFinEquiv.symm k).2) φ)) =
      boundedFourierPE ω φ t := by
  ext m
  dsimp only [boundedFourierJointPE, boundedFourierPE]
  simp only [OMinimalStructure.splitLeft_append, OMinimalStructure.splitRight_append,
    Equiv.symm_apply_apply]

private theorem isDefinableFun_analytic_comp_of_bound {S : OMinimalStructure}
    (hAn : Real.restrictedAnalyticOMinimalStructure ≤ S) {n : ℕ} {D : Set (Fin n → ℝ)}
    (hDd : S.IsDefinable D) {θ : (Fin n → ℝ) → ℝ} (hθ : S.IsDefinableFun D θ)
    {B : ℝ} (hB : 0 < B) (hθB : ∀ x ∈ D, |θ x| ≤ B)
    {g : ℝ → ℝ} (hg : AnalyticOnNhd ℝ g Set.univ) :
    S.IsDefinableFun D (fun x ↦ g (θ x)) := by
  let a : Fin 1 → ℝ := fun _ ↦ -B
  let b : Fin 1 → ℝ := fun _ ↦ B
  have hab : ∀ i : Fin 1, a i < b i := fun _ ↦ by dsimp [a, b]; linarith
  have hg1 : AnalyticOnNhd ℝ (fun u : Fin 1 → ℝ ↦ g (u 0)) Set.univ := fun u _ ↦ by
    have hproj : AnalyticAt ℝ (fun y : Fin 1 → ℝ ↦ y 0) u :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).analyticAt u
    exact AnalyticAt.comp (f := fun y : Fin 1 → ℝ ↦ y 0) (hg (u 0) trivial) hproj
  have hg_S : S.IsDefinableFun (Real.compactBox a b) (fun u : Fin 1 → ℝ ↦ g (u 0)) :=
    isDefinableFun_of_le hAn
      (Real.isDefinableFun_compactBox_restrictedAnalytic_of_analyticOnNhd hab isOpen_univ
        (Set.subset_univ _) hg1)
  have hθ_map : S.IsDefinableMap D (fun x ↦ ![θ x]) := ⟨hDd, fun i ↦ by fin_cases i; exact hθ⟩
  have hMaps : Set.MapsTo (fun x ↦ ![θ x]) D (Real.compactBox a b) := fun x hx ↦ by
    rw [Real.mem_compactBox_iff]; intro i; fin_cases i; simpa [a, b] using abs_le.mp (hθB x hx)
  exact (hg_S.comp_map hθ_map hMaps).congr fun _ _ ↦ rfl

private theorem isDefinableFun_sin_cos_branch {S : OMinimalStructure}
    (hAn : Real.restrictedAnalyticOMinimalStructure ≤ S) {n : ℕ} {D : Set (Fin n → ℝ)}
    (hDd : S.IsDefinable D) {θ : (Fin n → ℝ) → ℝ} (hθ : S.IsDefinableFun D θ)
    {B : ℝ} (hB : 0 < B) (hθB : ∀ x ∈ D, |θ x| ≤ B) (k : Fin 2) :
    S.IsDefinableFun D (fun x ↦ if k = 0 then Real.sin (θ x) else Real.cos (θ x)) := by
  by_cases hk : k = 0
  · exact (isDefinableFun_analytic_comp_of_bound hAn hDd hθ hB hθB
      Real.analyticOnNhd_sin).congr fun _ _ ↦ by simp [hk]
  · exact (isDefinableFun_analytic_comp_of_bound hAn hDd hθ hB hθB
      Real.analyticOnNhd_cos).congr fun _ _ ↦ by simp [hk]

/-- **Definability of Bounded Fourier Positional Encodings**: for any bounded `S`-definable
domain `D ⊆ ℝ^r` and any o-minimal expansion `S` of `ℝ_an` (in particular `ℝ_an` and `ℝ_{an,exp}`),
`boundedFourierPE ω φ` is `S`-definable on `D`. -/
theorem boundedFourierPE_definable {S : OMinimalStructure}
    (hAn : Real.restrictedAnalyticOMinimalStructure ≤ S) {r M : ℕ} {D : Set (Fin r → ℝ)}
    (hDb : Bornology.IsBounded D) (hDd : S.IsDefinable D)
    (ω : Fin M → Fin r → ℝ) (φ : Fin M → ℝ) :
    S.IsDefinableMap D (boundedFourierPE ω φ) := by
  obtain ⟨R, hRpos, hR⟩ := hDb.exists_pos_norm_le
  refine ⟨hDd, fun m ↦ ?_⟩
  let p := (fourierPairEquiv M).symm m
  let angle : (Fin r → ℝ) → ℝ := fun t ↦ 2 * Real.pi * (∑ i : Fin r, ω p.1 i * t i) + φ p.1
  have hangle : S.IsDefinableFun D angle :=
    ((OMinimalStructure.IsDefinableFun.const hDd (2 * Real.pi)).mul
      (isDefinableFun_sum Finset.univ hDd fun i _ ↦
        (OMinimalStructure.IsDefinableFun.const hDd (ω p.1 i)).mul
          (OMinimalStructure.IsDefinableFun.proj hDd i))).add
      (OMinimalStructure.IsDefinableFun.const hDd (φ p.1))
  let B : ℝ := 2 * Real.pi * (∑ i : Fin r, |ω p.1 i| * R) + |φ p.1| + 1
  have hbound : ∀ t ∈ D, |angle t| ≤ B := fun t ht ↦ by
    have hsum : |∑ i : Fin r, ω p.1 i * t i| ≤ ∑ i : Fin r, |ω p.1 i| * R :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _ ▸ norm_le_pi_norm t i).trans
          (hR t ht)) (abs_nonneg _))
    have hmul : |2 * Real.pi * ∑ i : Fin r, ω p.1 i * t i| ≤
        2 * Real.pi * ∑ i : Fin r, |ω p.1 i| * R := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    linarith [abs_add_le (2 * Real.pi * ∑ i : Fin r, ω p.1 i * t i) (φ p.1)]
  exact (isDefinableFun_sin_cos_branch hAn hDd hangle (by positivity) hbound p.2).congr
    fun _ _ ↦ rfl

/-- Definability of `boundedFourierPE` on a bounded `ℝ_an`-definable domain in
`Real.restrictedAnalyticOMinimalStructure`. -/
theorem boundedFourierPE_definable_restrictedAnalytic {r M : ℕ} {D : Set (Fin r → ℝ)}
    (hDb : Bornology.IsBounded D) (hDd : Real.restrictedAnalyticOMinimalStructure.IsDefinable D)
    (ω : Fin M → Fin r → ℝ) (φ : Fin M → ℝ) :
    Real.restrictedAnalyticOMinimalStructure.IsDefinableMap D (boundedFourierPE ω φ) :=
  boundedFourierPE_definable le_rfl hDb hDd ω φ

/-- Definability of `boundedFourierPE` on a bounded `ℝ_{an,exp}`-definable domain in
`Real.anExpOMinimalStructure`. -/
theorem boundedFourierPE_definable_anExp {r M : ℕ} {D : Set (Fin r → ℝ)}
    (hDb : Bornology.IsBounded D) (hDd : Real.anExpOMinimalStructure.IsDefinable D)
    (ω : Fin M → Fin r → ℝ) (φ : Fin M → ℝ) :
    Real.anExpOMinimalStructure.IsDefinableMap D (boundedFourierPE ω φ) :=
  boundedFourierPE_definable Real.restrictedAnalyticOMinimalStructure_le_anExp hDb hDd ω φ

/-- Joint definability of `boundedFourierJointPE` (with trainable frequencies and phases `(ω, φ)`)
over any bounded `S`-definable joint domain `D ⊆ ℝ^{r + M * r + M}` in any expansion `S ≥ ℝ_an`. -/
theorem boundedFourierJointPE_definable {S : OMinimalStructure}
    (hAn : Real.restrictedAnalyticOMinimalStructure ≤ S) {r M : ℕ}
    {D : Set (Fin (r + (M * r + M)) → ℝ)}
    (hDb : Bornology.IsBounded D) (hDd : S.IsDefinable D) :
    S.IsDefinableMap D (boundedFourierJointPE (r := r) (M := M)) := by
  obtain ⟨R, hRpos, hR⟩ := hDb.exists_pos_norm_le
  refine ⟨hDd, fun m ↦ ?_⟩
  let p := (fourierPairEquiv M).symm m
  let wIdx : Fin r → Fin (r + (M * r + M)) := fun i ↦
    Fin.natAdd r (Fin.castAdd M (finProdFinEquiv (p.1, i)))
  let tIdx : Fin r → Fin (r + (M * r + M)) := fun i ↦ Fin.castAdd (M * r + M) i
  let phIdx : Fin (r + (M * r + M)) := Fin.natAdd r (Fin.natAdd (M * r) p.1)
  let angle : (Fin (r + (M * r + M)) → ℝ) → ℝ :=
    fun z ↦ 2 * Real.pi * (∑ i : Fin r, z (wIdx i) * z (tIdx i)) + z phIdx
  have hangle : S.IsDefinableFun D angle :=
    ((OMinimalStructure.IsDefinableFun.const hDd (2 * Real.pi)).mul
      (isDefinableFun_sum Finset.univ hDd fun i _ ↦
        (OMinimalStructure.IsDefinableFun.proj hDd (wIdx i)).mul
          (OMinimalStructure.IsDefinableFun.proj hDd (tIdx i)))).add
      (OMinimalStructure.IsDefinableFun.proj hDd phIdx)
  let B : ℝ := 2 * Real.pi * ((r : ℝ) * (R * R)) + R + 1
  have hbound : ∀ z ∈ D, |angle z| ≤ B := fun z hz ↦ by
    have hc : ∀ k : Fin (r + (M * r + M)), |z k| ≤ R := fun k ↦
      (Real.norm_eq_abs _ ▸ norm_le_pi_norm z k).trans (hR z hz)
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin r)), |z (wIdx i) * z (tIdx i)| ≤ R * R :=
      fun i _ ↦ by rw [abs_mul]; exact mul_le_mul (hc _) (hc _) (abs_nonneg _) hRpos.le
    have hsum : |∑ i : Fin r, z (wIdx i) * z (tIdx i)| ≤ (r : ℝ) * (R * R) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum hterm).trans_eq (by simp [nsmul_eq_mul]))
    have hmul : |2 * Real.pi * ∑ i : Fin r, z (wIdx i) * z (tIdx i)| ≤
        2 * Real.pi * ((r : ℝ) * (R * R)) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    linarith [abs_add_le (2 * Real.pi * ∑ i : Fin r, z (wIdx i) * z (tIdx i)) (z phIdx), hc phIdx]
  exact (isDefinableFun_sin_cos_branch hAn hDd hangle (by positivity) hbound p.2).congr
    fun _ _ ↦ rfl

/-- On any finite position set `D`, `boundedFourierPE ω φ` has a finite (hence semialgebraic)
graph and is definable in `ℝ_alg` and in every o-minimal structure `S` on `ℝ`. -/
theorem boundedFourierPE_semialgebraic_of_finite {r M : ℕ} {D : Set (Fin r → ℝ)}
    (hDf : D.Finite) (ω : Fin M → Fin r → ℝ) (φ : Fin M → ℝ) :
    TauCeti.IsSemialgebraic (mapGraph D (boundedFourierPE ω φ)) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableMap D (boundedFourierPE ω φ) ∧
      ∀ S : OMinimalStructure, S.IsDefinableMap D (boundedFourierPE ω φ) := by
  have hGraph : mapGraph D (boundedFourierPE ω φ) =
      (fun t ↦ Fin.append t (boundedFourierPE ω φ t)) '' D := by
    ext z; simp only [mem_mapGraph_iff, Set.mem_image]
    refine ⟨fun ⟨htD, hzt⟩ ↦ ⟨OMinimalStructure.splitLeft z, htD, ?_⟩,
      fun ⟨t, htD, htz⟩ ↦ ?_⟩
    · rw [← hzt, OMinimalStructure.append_splitLeft_splitRight]
    · rw [← htz, OMinimalStructure.splitLeft_append, OMinimalStructure.splitRight_append]
      exact ⟨htD, rfl⟩
  exact isSemialgebraic_and_definable_of_semialgebraicMap
    (isDefinableMap_iff_isSemialgebraic_mapGraph.mpr (hGraph ▸ (hDf.image _).isSemialgebraic))

/-- Finite discrete 1D position domain `{1, ..., N} ⊆ ℝ¹`. -/
def discretePosDom (N : ℕ) : Set (Fin 1 → ℝ) :=
  {t | ∃ i : Fin N, t 0 = (i.1 + 1 : ℝ)}

lemma discretePosDom_def (N : ℕ) :
    discretePosDom N = {t : Fin 1 → ℝ | ∃ i : Fin N, t 0 = (i.1 + 1 : ℝ)} := by rfl

theorem isFinite_discretePosDom (N : ℕ) : (discretePosDom N).Finite := by
  have heq : discretePosDom N = Set.range (fun i : Fin N ↦ ![(i.1 + 1 : ℝ)]) := by
    ext t; simp only [discretePosDom_def, Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, funext fun j ↦ by fin_cases j; exact hi.symm⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, by rw [← hi]; rfl⟩⟩
  rw [heq]; exact Set.finite_range _

/-- Bounded Fourier positional encoding on `{1, ..., N}` is semialgebraic and definable in every
`S`. -/
theorem boundedFourierPE_semialgebraic_discretePosDom {N M : ℕ}
    (ω : Fin M → Fin 1 → ℝ) (φ : Fin M → ℝ) :
    TauCeti.IsSemialgebraic (mapGraph (discretePosDom N) (boundedFourierPE ω φ)) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableMap (discretePosDom N)
        (boundedFourierPE ω φ) ∧
      ∀ S : OMinimalStructure, S.IsDefinableMap (discretePosDom N) (boundedFourierPE ω φ) :=
  boundedFourierPE_semialgebraic_of_finite (isFinite_discretePosDom N) ω φ

private theorem not_isDefinable_zeroSet_of_isolated {S : OMinimalStructure} {f : ℝ → ℝ}
    (hZeroInf : {t : ℝ | f t = 0}.Infinite)
    (hNoIoo : ∀ u v : ℝ, u < v → ¬ Set.Ioo u v ⊆ {t : ℝ | f t = 0}) :
    ¬ S.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ f (x 0)) := by
  intro hf
  have hZ : S.IsDefinable {x : Fin 1 → ℝ | f (x 0) = 0} :=
    (hf.inter (OMinimalStructure.IsDefinable.poly_zero S
      (MvPolynomial.X (Fin.last 1)))).exists_snoc.of_eq <| Set.ext fun x ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ, true_and, Fin.init_snoc,
        Fin.snoc_last, MvPolynomial.eval_X]
      exact ⟨fun ⟨_, h1, h2⟩ ↦ h1.symm.trans h2, fun h ↦ ⟨0, h.symm, rfl⟩⟩
  obtain ⟨pts, ivs, hivs, hEq⟩ := exists_finite_points_and_paperIntervals_of_definable_one S hZ
  have hEq' : {t : ℝ | f t = 0} = (pts : Set ℝ) ∪ ⋃ I ∈ ivs, I := by
    simpa only [Set.mem_ofPred_eq, Matrix.cons_val_zero] using hEq
  have hIvs_empty : ∀ I ∈ ivs, I = ∅ := fun I hI ↦ by
    rcases isPaperInterval_iff.mp (hivs I hI) with ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨b, rfl⟩
    · by_cases hab : a < b
      · exact False.elim (hNoIoo a b hab fun t ht ↦ hEq' ▸ Set.mem_union_right _
          (Set.mem_biUnion hI ht))
      · exact Set.Ioo_eq_empty hab
    · exact False.elim (hNoIoo (a - 1) a (by linarith) fun t ht ↦ hEq' ▸ Set.mem_union_right _
        (Set.mem_biUnion hI ht.2))
    · exact False.elim (hNoIoo b (b + 1) (by linarith) fun t ht ↦ hEq' ▸ Set.mem_union_right _
        (Set.mem_biUnion hI ht.1))
  refine hZeroInf (pts.finite_toSet.subset fun t ht ↦ ?_)
  rw [hEq'] at ht
  rcases ht with ht | ht
  · exact ht
  · obtain ⟨I, hI, htI⟩ := Set.mem_iUnion₂.mp ht
    rw [hIvs_empty I hI] at htI; exact htI.elim

/-- **Remark B.10 (`sin`)**: global `sin` is not definable in any o-minimal structure on `ℝ`,
proved directly from 1D o-minimal cell decomposition on its infinite zero set `{k * π : k ∈ ℤ}`.
-/
theorem not_isDefinableFun_globalSin (S : OMinimalStructure) :
    ¬ S.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ Real.sin (x 0)) := by
  refine not_isDefinable_zeroSet_of_isolated ?_ ?_
  · have hinj : Function.Injective (fun k : ℤ ↦ (k : ℝ) * Real.pi) := fun k₁ k₂ heq ↦ by
      exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero heq
    have hsub : Set.range (fun k : ℤ ↦ (k : ℝ) * Real.pi) ⊆ {t : ℝ | Real.sin t = 0} := by
      rintro _ ⟨k, rfl⟩; exact Real.sin_eq_zero_iff.mpr ⟨k, rfl⟩
    exact (Set.infinite_range_of_injective hinj).mono hsub
  · intro u v huv hsub
    obtain ⟨x, hx⟩ := exists_between huv
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp (hsub hx)
    obtain ⟨y, hy⟩ := exists_between (lt_min hx.2 (by linarith [Real.pi_pos] : x < x + Real.pi))
    obtain ⟨m, hm⟩ :=
      Real.sin_eq_zero_iff.mp (hsub ⟨hx.1.trans hy.1, hy.2.trans_le (min_le_left _ _)⟩)
    have hkm : k < m := Int.cast_lt.mp (lt_of_mul_lt_mul_right (by rw [hk, hm]; exact hy.1)
      Real.pi_pos.le)
    have hle : ((k + 1 : ℤ) : ℝ) * Real.pi ≤ (m : ℝ) * Real.pi :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Int.add_one_le_iff.mpr hkm) Real.pi_pos.le
    have hlt : y < x + Real.pi := hy.2.trans_le (min_le_right _ _)
    push_cast at hle; linarith

/-- **Remark B.10 (`cos`)**: global `cos` is not definable in any o-minimal structure on `ℝ`,
since its zero set `{(k + 1/2) * π : k ∈ ℤ}` is infinite and discrete. -/
theorem not_isDefinableFun_globalCos (S : OMinimalStructure) :
    ¬ S.IsDefinableFun Set.univ (fun x : Fin 1 → ℝ ↦ Real.cos (x 0)) := by
  refine not_isDefinable_zeroSet_of_isolated ?_ ?_
  · have hinj : Function.Injective (fun k : ℤ ↦ (2 * (k : ℝ) + 1) * Real.pi / 2) :=
      fun k₁ k₂ heq ↦ by
        have h1 : 2 * (k₁ : ℝ) + 1 = 2 * (k₂ : ℝ) + 1 :=
          mul_right_cancel₀ Real.pi_ne_zero (by linarith)
        exact_mod_cast (by linarith : (k₁ : ℝ) = k₂)
    have hsub : Set.range (fun k : ℤ ↦ (2 * (k : ℝ) + 1) * Real.pi / 2) ⊆
        {t : ℝ | Real.cos t = 0} := by
      rintro _ ⟨k, rfl⟩; exact Real.cos_eq_zero_iff.mpr ⟨k, rfl⟩
    exact (Set.infinite_range_of_injective hinj).mono hsub
  · intro u v huv hsub
    obtain ⟨x, hx⟩ := exists_between huv
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp (hsub hx)
    obtain ⟨y, hy⟩ := exists_between (lt_min hx.2 (by linarith [Real.pi_pos] : x < x + Real.pi))
    obtain ⟨m, hm⟩ :=
      Real.cos_eq_zero_iff.mp (hsub ⟨hx.1.trans hy.1, hy.2.trans_le (min_le_left _ _)⟩)
    have hdiv : (2 * (k : ℝ) + 1) * (Real.pi / 2) < (2 * (m : ℝ) + 1) * (Real.pi / 2) := by
      linarith [hk, hm, hy.1]
    have h2 : 2 * (k : ℝ) + 1 < 2 * (m : ℝ) + 1 :=
      lt_of_mul_lt_mul_right hdiv (half_pos Real.pi_pos).le
    have hk_lt_m : (k : ℝ) < m := by linarith
    have hkm : k < m := Int.cast_lt.mp hk_lt_m
    have h1 : (k : ℝ) + 1 ≤ m := by exact_mod_cast Int.add_one_le_iff.mpr hkm
    have hle : (2 * ((k : ℝ) + 1) + 1) * (Real.pi / 2) ≤ (2 * (m : ℝ) + 1) * (Real.pi / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (half_pos Real.pi_pos).le
    have hlt : y < x + Real.pi := hy.2.trans_le (min_le_right _ _)
    linarith

/-- **Remark B.10 (unbounded trainable frequencies)**: for `0 < r`, the joint oscillatory map
`(t, ω) ↦ sin(2π ⟨ω, t⟩)` is not definable on all of `ℝ^{r + r}` in any o-minimal structure `S`
on `ℝ`. -/
theorem not_isDefinableFun_jointSinFreq (S : OMinimalStructure) {r : ℕ} (hr : 0 < r) :
    ¬ S.IsDefinableFun Set.univ (fun z : Fin (r + r) → ℝ ↦
      Real.sin (2 * Real.pi * ∑ i : Fin r,
        OMinimalStructure.splitRight z i * OMinimalStructure.splitLeft z i)) := by
  intro hdef
  let idx0 : Fin r := ⟨0, hr⟩
  let ω₀ : Fin r → ℝ := Pi.single idx0 (1 / (2 * Real.pi))
  let hslice : (Fin 1 → ℝ) → Fin (r + r) → ℝ :=
    fun x ↦ Fin.append (x 0 • Pi.single idx0 (1 : ℝ)) ω₀
  have hU := OMinimalStructure.IsDefinable.univ S 1
  have hmap : S.IsDefinableMap Set.univ hslice := by
    refine isDefinableMap_finAppend ⟨hU, fun i ↦ ?_⟩ (isDefinableMap_const S hU ω₀)
    by_cases hi : i = idx0
    · subst hi; exact (OMinimalStructure.IsDefinableFun.proj hU 0).congr fun _ _ ↦ by simp
    · exact (OMinimalStructure.IsDefinableFun.const hU 0).congr fun _ _ ↦ by simp [hi]
  refine not_isDefinableFun_globalSin S ((hdef.comp_map hmap (Set.mapsTo_univ _ _)).congr
    fun x _ ↦ ?_)
  simp only [Function.comp_apply, hslice, OMinimalStructure.splitLeft_append,
    OMinimalStructure.splitRight_append, ω₀]
  rw [Finset.sum_eq_single idx0]
  · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
    congr 1; field_simp [Real.pi_ne_zero]
  · intro i _ hi; simp [hi]
  · intro hnot; exact (hnot (Finset.mem_univ idx0)).elim

/-- Unbounded Fourier positional encoding with a nonzero frequency entry `ω j i ≠ 0` is not
globally definable on `Set.univ` in any o-minimal structure `S` on `ℝ`. -/
theorem not_isDefinableMap_unbounded_fourierPE (S : OMinimalStructure) {r M : ℕ}
    {ω : Fin M → Fin r → ℝ} {φ : Fin M → ℝ} {j : Fin M} {i : Fin r} (hω : ω j i ≠ 0) :
    ¬ S.IsDefinableMap Set.univ (boundedFourierPE ω φ) := by
  intro hPE
  have hU := OMinimalStructure.IsDefinable.univ S 1
  let scale : ℝ := 2 * Real.pi * ω j i
  have hscale : scale ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hω
  let slice : (Fin 1 → ℝ) → Fin r → ℝ := fun x ↦ ((x 0 - φ j) / scale) • Pi.single i (1 : ℝ)
  have hslice : S.IsDefinableMap Set.univ slice := by
    refine ⟨hU, fun k ↦ ?_⟩
    by_cases hk : k = i
    · subst hk
      exact (((OMinimalStructure.IsDefinableFun.proj hU 0).sub
        (OMinimalStructure.IsDefinableFun.const hU (φ j))).div
        (OMinimalStructure.IsDefinableFun.const hU scale) (fun _ _ ↦ hscale)).congr
        fun _ _ ↦ by simp [slice]
    · exact (OMinimalStructure.IsDefinableFun.const hU 0).congr fun _ _ ↦ by simp [slice, hk]
  have hcomp := (hPE.2 (fourierPairEquiv M (j, 0))).comp_map hslice (Set.mapsTo_univ _ _)
  refine not_isDefinableFun_globalSin S (hcomp.congr fun x _ ↦ ?_)
  simp only [Function.comp_apply, boundedFourierPE_apply_zero, slice]
  rw [Finset.sum_eq_single i]
  · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
    congr 1; dsimp [scale]; field_simp [hω, Real.pi_ne_zero]; ring
  · intro k _ hk; simp [hk]
  · intro hnot; exact (hnot (Finset.mem_univ i)).elim

/-! ### 4. Pooling Layers (Proposition 4.12) -/

private lemma td_sum_le {ι σ : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ) (d : ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) : (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma isPfaffianFunOfFormat_congr {n q D d : ℕ} {U : Set (Fin n → ℝ)}
    {g₁ g₂ : (Fin n → ℝ) → ℝ} (hg : Real.IsPfaffianFunOfFormat q D d U g₁)
    (heq : ∀ x ∈ U, g₁ x = g₂ x) : Real.IsPfaffianFunOfFormat q D d U g₂ := by
  obtain ⟨f, hf, Q, hQdeg, hQ⟩ := Real.isPfaffianFunOfFormat_iff.mp hg
  exact Real.isPfaffianFunOfFormat_iff.mpr
    ⟨f, hf, Q, hQdeg, fun x hx ↦ (heq x hx).symm.trans (hQ x hx)⟩

/-- Average pooling map `P_avg(x) = d⁻¹ ∑_{i=1}^d x_i` (`ℝ^d → ℝ¹`). -/
def avgPoolMap {d : ℕ} (x : Fin d → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ (∑ i : Fin d, x i) / (d : ℝ)

lemma avgPoolMap_def {d : ℕ} (x : Fin d → ℝ) :
    avgPoolMap x = fun _ ↦ (∑ i : Fin d, x i) / (d : ℝ) := by rfl

@[simp] theorem avgPoolMap_apply {d : ℕ} (x : Fin d → ℝ) (k : Fin 1) :
    avgPoolMap x k = (∑ i : Fin d, x i) / (d : ℝ) := by rfl

/-- Max pooling map `P_max(x) = max_{1 ≤ i ≤ d} x_i` (`ℝ^d → ℝ¹`, `0 < d`). -/
def maxPoolMap {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ x

lemma maxPoolMap_def {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) :
    maxPoolMap hd x = fun _ ↦ Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ x := by rfl

@[simp] theorem maxPoolMap_apply {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) (k : Fin 1) :
    maxPoolMap hd x k = Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ x := by rfl

/-- **Definability and Pfaffianity of Average Pooling**: for `0 < d`, `avgPoolMap` preserves
constants, is polynomial, has a semialgebraic graph, is definable in `ℝ_alg` and every o-minimal
structure `S`, and is Pfaffian of format `(0, 0, 1)`. -/
theorem avgPool_pfaffian_and_definable {d : ℕ} (hd : 0 < d) :
    (∀ c : ℝ, avgPoolMap (fun _ : Fin d ↦ c) 0 = c) ∧
      IsPolynomialMap (avgPoolMap (d := d)) ∧
      TauCeti.IsSemialgebraic (mapGraph Set.univ (avgPoolMap (d := d))) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableMap Set.univ (avgPoolMap (d := d)) ∧
      (∀ S : OMinimalStructure, S.IsDefinableMap Set.univ (avgPoolMap (d := d))) ∧
      Real.IsPfaffianMapOfFormat 0 0 1 Set.univ (avgPoolMap (d := d)) := by
  have hconst : ∀ c : ℝ, avgPoolMap (fun _ : Fin d ↦ c) 0 = c := fun c ↦ by
    simp only [avgPoolMap_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact mul_div_cancel_left₀ c (Nat.cast_ne_zero.mpr hd.ne')
  let P : MvPolynomial (Fin d) ℝ :=
    MvPolynomial.C (1 / (d : ℝ)) * ∑ i : Fin d, MvPolynomial.X i
  have hP : IsPolynomialMap (avgPoolMap (d := d)) := by
    rw [isPolynomialMap_iff]; intro _
    refine ⟨P, fun x ↦ ?_⟩
    simp only [avgPoolMap_apply, P, map_mul, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X]
    ring
  obtain ⟨hsa, halg, hall, _⟩ := polynomial_map_definable hP
  have hdeg : P.totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by
      simpa [P, MvPolynomial.totalDegree_C] using
        td_sum_le Finset.univ (fun i : Fin d ↦ (MvPolynomial.X i : MvPolynomial (Fin d) ℝ)) 1
          fun i _ ↦ le_of_eq (MvPolynomial.totalDegree_X i))
  have hpf : Real.IsPfaffianMapOfFormat 0 0 1 Set.univ (avgPoolMap (d := d)) := by
    rw [Real.isPfaffianMapOfFormat_iff]; refine ⟨isOpen_univ, fun _ ↦ ?_⟩
    refine isPfaffianFunOfFormat_congr
      ((Real.IsPfaffianFunOfFormat.of_mvPolynomial isOpen_univ P).mono_format le_rfl hdeg)
      fun x _ ↦ ?_
    simp only [avgPoolMap_apply, P, map_mul, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X]
    ring
  exact ⟨hconst, hP, hsa, halg, hall, hpf⟩

/-- Pairwise maximum formula `max a b = (a + b + |a - b|) / 2`. -/
theorem max_eq_add_abs_div_two (a b : ℝ) : max a b = (a + b + |a - b|) / 2 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

/-- **Definability of Max Pooling**: for `0 < d`, `maxPoolMap hd` has a semialgebraic graph and is
definable in `ℝ_alg` and in every o-minimal structure `S` on `ℝ`. -/
theorem maxPool_semialgebraic_and_definable {d : ℕ} (hd : 0 < d) :
    TauCeti.IsSemialgebraic (mapGraph Set.univ (maxPoolMap hd)) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableMap Set.univ (maxPoolMap hd) ∧
      ∀ S : OMinimalStructure, S.IsDefinableMap Set.univ (maxPoolMap hd) := by
  have hU := OMinimalStructure.IsDefinable.univ Real.semialgebraicOMinimalStructure d
  exact isSemialgebraic_and_definable_of_semialgebraicMap
    ⟨hU, fun _ ↦ isDefinableFun_finset_sup' Finset.univ ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      fun i _ ↦ OMinimalStructure.IsDefinableFun.proj hU i⟩

/-- Selector distinguishing average pooling from max pooling on a pooling window. -/
inductive PoolKind : Type
  | avg
  | max
  deriving DecidableEq

/-- Scalar pooling operation (`avg` or `max`) evaluated on a nonempty window `W : Finset (Fin d)`.
-/
def windowPoolScalar {d : ℕ} (kind : PoolKind) (W : Finset (Fin d)) (hW : W.Nonempty)
    (x : Fin d → ℝ) : ℝ :=
  match kind with
  | .avg => (∑ i ∈ W, x i) / (W.card : ℝ)
  | .max => W.sup' hW x

@[simp] theorem windowPoolScalar_avg {d : ℕ} (W : Finset (Fin d)) (hW : W.Nonempty)
    (x : Fin d → ℝ) : windowPoolScalar .avg W hW x = (∑ i ∈ W, x i) / (W.card : ℝ) := by rfl

@[simp] theorem windowPoolScalar_max {d : ℕ} (W : Finset (Fin d)) (hW : W.Nonempty)
    (x : Fin d → ℝ) : windowPoolScalar .max W hW x = W.sup' hW x := by rfl

/-- Multi-window pooling layer applying average or max pooling to each nonempty window `W k` and
concatenating the `K` scalar outputs into `Fin K → ℝ`. -/
def multiWindowPoolMap {d K : ℕ} (kind : Fin K → PoolKind) (W : Fin K → Finset (Fin d))
    (hW : ∀ k : Fin K, (W k).Nonempty) (x : Fin d → ℝ) : Fin K → ℝ :=
  fun k ↦ windowPoolScalar (kind k) (W k) (hW k) x

@[simp] theorem multiWindowPoolMap_apply {d K : ℕ} (kind : Fin K → PoolKind)
    (W : Fin K → Finset (Fin d)) (hW : ∀ k : Fin K, (W k).Nonempty) (x : Fin d → ℝ)
    (k : Fin K) :
    multiWindowPoolMap kind W hW x k = windowPoolScalar (kind k) (W k) (hW k) x := by rfl

/-- **Definability of Multi-Window Pooling Layers**: any finite pooling layer built from nonempty
average-pooling and max-pooling windows has a semialgebraic graph and is definable in `ℝ_alg` and
in every o-minimal structure `S` on `ℝ`. -/
theorem multiWindowPool_definable {d K : ℕ} (kind : Fin K → PoolKind)
    (W : Fin K → Finset (Fin d)) (hW : ∀ k : Fin K, (W k).Nonempty) :
    TauCeti.IsSemialgebraic (mapGraph Set.univ (multiWindowPoolMap kind W hW)) ∧
      Real.semialgebraicOMinimalStructure.IsDefinableMap Set.univ (multiWindowPoolMap kind W hW) ∧
      ∀ S : OMinimalStructure, S.IsDefinableMap Set.univ (multiWindowPoolMap kind W hW) := by
  have hU := OMinimalStructure.IsDefinable.univ Real.semialgebraicOMinimalStructure d
  refine isSemialgebraic_and_definable_of_semialgebraicMap ⟨hU, fun k ↦ ?_⟩
  cases hkind : kind k
  · have hsum := isDefinableFun_sum (W k) hU fun i _ ↦ OMinimalStructure.IsDefinableFun.proj hU i
    exact (hsum.div (OMinimalStructure.IsDefinableFun.const hU ((W k).card : ℝ))
      (fun _ _ ↦ Nat.cast_ne_zero.mpr (hW k).card_pos.ne')).congr fun x _ ↦ by simp [hkind]
  · exact (isDefinableFun_finset_sup' (W k) (hW k) fun i _ ↦
      OMinimalStructure.IsDefinableFun.proj hU i).congr fun x _ ↦ by simp [hkind]

/-! ### 5. Deep Equilibrium (DEQ) Layers (Proposition 4.13) -/

/-- Deep equilibrium (DEQ) layer `DEQ(x) = G(x, zSel(x))` along an equilibrium selector
`zSel : ℝ^{d_x} → ℝ^{d_z}` for `z = F(x, z)`. -/
def deqLayerMap {d_x d_z d_y : ℕ}
    (_F : (Fin d_x → ℝ) → (Fin d_z → ℝ) → Fin d_z → ℝ)
    (G : (Fin d_x → ℝ) → (Fin d_z → ℝ) → Fin d_y → ℝ)
    (zSel : (Fin d_x → ℝ) → Fin d_z → ℝ) (x : Fin d_x → ℝ) : Fin d_y → ℝ :=
  G x (zSel x)

lemma deqLayerMap_def {d_x d_z d_y : ℕ}
    (F : (Fin d_x → ℝ) → (Fin d_z → ℝ) → Fin d_z → ℝ)
    (G : (Fin d_x → ℝ) → (Fin d_z → ℝ) → Fin d_y → ℝ)
    (zSel : (Fin d_x → ℝ) → Fin d_z → ℝ) (x : Fin d_x → ℝ) :
    deqLayerMap F G zSel x = G x (zSel x) := by rfl

@[simp] theorem deqLayerMap_apply {d_x d_z d_y : ℕ}
    (F : (Fin d_x → ℝ) → (Fin d_z → ℝ) → Fin d_z → ℝ)
    (G : (Fin d_x → ℝ) → (Fin d_z → ℝ) → Fin d_y → ℝ)
    (zSel : (Fin d_x → ℝ) → Fin d_z → ℝ) (x : Fin d_x → ℝ) (j : Fin d_y) :
    deqLayerMap F G zSel x j = G x (zSel x) j := by rfl

private theorem isDefinable_fixedPointLocus {S : OMinimalStructure} {d_x d_z : ℕ}
    {X : Set (Fin d_x → ℝ)} {Z : Set (Fin d_z → ℝ)} (hX : S.IsDefinable X)
    (hZ : S.IsDefinable Z) {F : (Fin d_x → ℝ) → (Fin d_z → ℝ) → Fin d_z → ℝ}
    (hF : S.IsDefinableMap (jointDomain X Z)
      (fun w ↦ F (OMinimalStructure.splitLeft w) (OMinimalStructure.splitRight w))) :
    S.IsDefinable {w : Fin (d_x + d_z) → ℝ |
      w ∈ jointDomain X Z ∧
        OMinimalStructure.splitRight w =
          F (OMinimalStructure.splitLeft w) (OMinimalStructure.splitRight w)} := by
  have hDom := isDefinable_jointDomain hX hZ
  have hR := isDefinableMap_splitRight S (p := d_x) (n := d_z) hDom
  refine (hDom.inter (OMinimalStructure.IsDefinable.iInter_fin fun j : Fin d_z ↦
    OMinimalStructure.IsDefinable.eq_fun (hR.2 j) (hF.2 j))).of_eq (Set.ext fun w ↦ ?_)
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, funext_iff]
  exact ⟨fun ⟨hw, hj⟩ ↦ ⟨hw, fun j ↦ (hj j).2⟩, fun ⟨hw, hj⟩ ↦ ⟨hw, fun j ↦ ⟨hw, hj j⟩⟩⟩

/-- When each `x ∈ X` admits a unique equilibrium `zSel x ∈ Z` of `z = F x z`, the equilibrium
selector `zSel` is `S`-definable on `X`. -/
theorem deq_equilibrium_selector_definable {S : OMinimalStructure} {d_x d_z : ℕ}
    {X : Set (Fin d_x → ℝ)} {Z : Set (Fin d_z → ℝ)} (hX : S.IsDefinable X)
    (hZ : S.IsDefinable Z) {F : (Fin d_x → ℝ) → (Fin d_z → ℝ) → Fin d_z → ℝ}
    (hF : S.IsDefinableMap (jointDomain X Z)
      (fun w ↦ F (OMinimalStructure.splitLeft w) (OMinimalStructure.splitRight w)))
    {zSel : (Fin d_x → ℝ) → Fin d_z → ℝ} (hmem : ∀ x ∈ X, zSel x ∈ Z)
    (hfix : ∀ x ∈ X, zSel x = F x (zSel x))
    (huniq : ∀ x ∈ X, ∀ z ∈ Z, z = F x z → z = zSel x) :
    S.IsDefinableMap X zSel := by
  have hLocus := isDefinable_fixedPointLocus hX hZ hF
  have hGraph : {w : Fin (d_x + d_z) → ℝ |
      w ∈ jointDomain X Z ∧
        OMinimalStructure.splitRight w =
          F (OMinimalStructure.splitLeft w) (OMinimalStructure.splitRight w)} =
      mapGraph X zSel := by
    ext w; simp only [Set.mem_ofPred_eq, mem_jointDomain_iff, mem_mapGraph_iff]
    exact ⟨fun ⟨⟨hx, hz⟩, hweq⟩ ↦ ⟨hx, huniq _ hx _ hz hweq⟩,
      fun ⟨hx, hweq⟩ ↦ ⟨⟨hx, hweq ▸ hmem _ hx⟩, hweq ▸ hfix _ hx⟩⟩
  rw [hGraph, mapGraph_def] at hLocus
  exact (isDefinableMap_iff_definable_graph S).mpr hLocus

/-- **Definability of Unique-Equilibrium DEQ Layers**: if `X, Z` are `S`-definable, `F, G` are
`S`-definable on `jointDomain X Z`, and for each `x ∈ X` the equilibrium `zSel x ∈ Z` is the unique
solution to `z = F x z` in `Z`, then `deqLayerMap F G zSel` is `S`-definable on `X`. -/
theorem deq_layer_definable_of_unique {S : OMinimalStructure} {d_x d_z d_y : ℕ}
    {X : Set (Fin d_x → ℝ)} {Z : Set (Fin d_z → ℝ)} (hX : S.IsDefinable X)
    (hZ : S.IsDefinable Z) {F : (Fin d_x → ℝ) → (Fin d_z → ℝ) → Fin d_z → ℝ}
    {G : (Fin d_x → ℝ) → (Fin d_z → ℝ) → Fin d_y → ℝ}
    (hF : S.IsDefinableMap (jointDomain X Z)
      (fun w ↦ F (OMinimalStructure.splitLeft w) (OMinimalStructure.splitRight w)))
    (hG : S.IsDefinableMap (jointDomain X Z)
      (fun w ↦ G (OMinimalStructure.splitLeft w) (OMinimalStructure.splitRight w)))
    {zSel : (Fin d_x → ℝ) → Fin d_z → ℝ} (hmem : ∀ x ∈ X, zSel x ∈ Z)
    (hfix : ∀ x ∈ X, zSel x = F x (zSel x))
    (huniq : ∀ x ∈ X, ∀ z ∈ Z, z = F x z → z = zSel x) :
    S.IsDefinableMap X (deqLayerMap F G zSel) := by
  have hzSel := deq_equilibrium_selector_definable hX hZ hF hmem hfix huniq
  have hPair := isDefinableMap_finAppend (isDefinableMap_id S hX) hzSel
  have hMaps : Set.MapsTo (fun x ↦ Fin.append x (zSel x)) X (jointDomain X Z) := fun x hx ↦
    append_mem_jointDomain_iff.mpr ⟨hx, hmem x hx⟩
  exact isDefinableMap_congr (hG.comp hPair hMaps) fun x _ ↦ by simp [deqLayerMap_def]

/-- `ℝ_exp` specialization of `deq_layer_definable_of_unique` for DEQ blocks built from
`ℝ_exp`-definable operations. -/
theorem deq_layer_definable_of_unique_exp {d_x d_z d_y : ℕ}
    {X : Set (Fin d_x → ℝ)} {Z : Set (Fin d_z → ℝ)}
    (hX : Real.expOMinimalStructure.IsDefinable X)
    (hZ : Real.expOMinimalStructure.IsDefinable Z)
    {F : (Fin d_x → ℝ) → (Fin d_z → ℝ) → Fin d_z → ℝ}
    {G : (Fin d_x → ℝ) → (Fin d_z → ℝ) → Fin d_y → ℝ}
    (hF : Real.expOMinimalStructure.IsDefinableMap (jointDomain X Z)
      (fun w ↦ F (OMinimalStructure.splitLeft w) (OMinimalStructure.splitRight w)))
    (hG : Real.expOMinimalStructure.IsDefinableMap (jointDomain X Z)
      (fun w ↦ G (OMinimalStructure.splitLeft w) (OMinimalStructure.splitRight w)))
    {zSel : (Fin d_x → ℝ) → Fin d_z → ℝ} (hmem : ∀ x ∈ X, zSel x ∈ Z)
    (hfix : ∀ x ∈ X, zSel x = F x (zSel x))
    (huniq : ∀ x ∈ X, ∀ z ∈ Z, z = F x z → z = zSel x) :
    Real.expOMinimalStructure.IsDefinableMap X (deqLayerMap F G zSel) :=
  deq_layer_definable_of_unique hX hZ hF hG hmem hfix huniq

/-- **Existence-Only DEQ Definable Selection (Definable Skolem Theorem)**: if `X, Z` are
`S`-definable, `F, G` are `S`-definable on `jointDomain X Z`, and each `x ∈ X` admits at least one
equilibrium `z ∈ Z` with `z = F x z`, then there exists an `S`-definable selector `zSel` on `X`
yielding an `S`-definable `deqLayerMap F G zSel`. -/
theorem deq_layer_definable_exists_skolem {S : OMinimalStructure} {d_x d_z d_y : ℕ}
    {X : Set (Fin d_x → ℝ)} {Z : Set (Fin d_z → ℝ)} (hX : S.IsDefinable X)
    (hZ : S.IsDefinable Z) {F : (Fin d_x → ℝ) → (Fin d_z → ℝ) → Fin d_z → ℝ}
    {G : (Fin d_x → ℝ) → (Fin d_z → ℝ) → Fin d_y → ℝ}
    (hF : S.IsDefinableMap (jointDomain X Z)
      (fun w ↦ F (OMinimalStructure.splitLeft w) (OMinimalStructure.splitRight w)))
    (hG : S.IsDefinableMap (jointDomain X Z)
      (fun w ↦ G (OMinimalStructure.splitLeft w) (OMinimalStructure.splitRight w)))
    (hex : ∀ x ∈ X, ∃ z ∈ Z, z = F x z) :
    ∃ zSel : (Fin d_x → ℝ) → Fin d_z → ℝ,
      (∀ x ∈ X, zSel x ∈ Z ∧ zSel x = F x (zSel x)) ∧
        S.IsDefinableMap X zSel ∧ S.IsDefinableMap X (deqLayerMap F G zSel) := by
  have hLocus := isDefinable_fixedPointLocus hX hZ hF
  obtain ⟨zSel, hzSel_univ, hzSel_sk⟩ := OMinimalStructure.exists_definableMap_skolem hLocus
  have hsel : ∀ x ∈ X, zSel x ∈ Z ∧ zSel x = F x (zSel x) := fun x hx ↦ by
    obtain ⟨z, hzZ, hzf⟩ := hex x hx
    obtain ⟨hwDom, hwFix⟩ := hzSel_sk x
      ⟨z, append_mem_jointDomain_iff.mpr ⟨hx, hzZ⟩, by simpa using hzf⟩
    rw [append_mem_jointDomain_iff] at hwDom
    simp only [OMinimalStructure.splitLeft_append, OMinimalStructure.splitRight_append] at hwFix
    exact ⟨hwDom.2, hwFix⟩
  have hzSel_X : S.IsDefinableMap X zSel := isDefinableMap_mono hzSel_univ hX (Set.subset_univ _)
  have hPair := isDefinableMap_finAppend (isDefinableMap_id S hX) hzSel_X
  have hMaps : Set.MapsTo (fun x ↦ Fin.append x (zSel x)) X (jointDomain X Z) := fun x hx ↦
    append_mem_jointDomain_iff.mpr ⟨hx, (hsel x hx).1⟩
  exact ⟨zSel, hsel, hzSel_X,
    isDefinableMap_congr (hG.comp hPair hMaps) fun x _ ↦ by simp [deqLayerMap_def]⟩

/-- **Counterexample Showing Uniqueness Cannot Be Omitted in General Selection**: for EVERY
o-minimal structure `S` on `ℝ`, taking `X = Z = Set.univ : Set (Fin 1 → ℝ)`, `F x z = z`,
`G x z = z`, and `zSel x = ![sin (x 0)]`, every equilibrium condition holds pointwise yet
`deqLayerMap F G zSel` fails to be `S`-definable. -/
theorem deq_nonunique_counterexample (S : OMinimalStructure) :
    let X : Set (Fin 1 → ℝ) := Set.univ
    let Z : Set (Fin 1 → ℝ) := Set.univ
    let F : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 1 → ℝ := fun _ z ↦ z
    let G : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 1 → ℝ := fun _ z ↦ z
    let zSel : (Fin 1 → ℝ) → Fin 1 → ℝ := fun x ↦ ![Real.sin (x 0)]
    S.IsDefinable X ∧ S.IsDefinable Z ∧
      S.IsDefinableMap (jointDomain X Z)
        (fun w ↦ F (OMinimalStructure.splitLeft w) (OMinimalStructure.splitRight w)) ∧
      S.IsDefinableMap (jointDomain X Z)
        (fun w ↦ G (OMinimalStructure.splitLeft w) (OMinimalStructure.splitRight w)) ∧
      (∀ x ∈ X, zSel x ∈ Z ∧ zSel x = F x (zSel x)) ∧
      ¬ S.IsDefinableMap X (deqLayerMap F G zSel) := by
  intro X Z F G zSel
  have hX := OMinimalStructure.IsDefinable.univ S 1
  have hR := isDefinableMap_splitRight S (p := 1) (n := 1) (isDefinable_jointDomain hX hX)
  exact ⟨hX, hX, hR, hR, fun _ _ ↦ ⟨trivial, rfl⟩,
    fun hDEQ ↦ not_isDefinableFun_globalSin S ((hDEQ.2 0).congr fun _ _ ↦ rfl)⟩

/-- Intended-domain witness for `deq_layer_definable_of_unique`: the contractive affine map
`F x z = (1 / 2) • z + x` on `ℝ² × ℝ²` has unique equilibrium `zSel x = 2 • x`, yielding a
definable DEQ map in every o-minimal structure `S` on `ℝ`. -/
theorem deq_linear_contraction_witness (S : OMinimalStructure) :
    let X : Set (Fin 2 → ℝ) := Set.univ
    let Z : Set (Fin 2 → ℝ) := Set.univ
    let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℝ := fun x z ↦ (1 / 2 : ℝ) • z + x
    let G : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℝ := fun _ z ↦ z
    let zSel : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦ (2 : ℝ) • x
    (∀ x ∈ X, zSel x ∈ Z ∧ zSel x = F x (zSel x) ∧ ∀ z ∈ Z, z = F x z → z = zSel x) ∧
      S.IsDefinableMap X (deqLayerMap F G zSel) := by
  intro X Z F G zSel
  have hX := OMinimalStructure.IsDefinable.univ S 2
  have hDom := isDefinable_jointDomain hX hX
  have hL := isDefinableMap_splitLeft S (p := 2) (n := 2) hDom
  have hR := isDefinableMap_splitRight S (p := 2) (n := 2) hDom
  have hF : S.IsDefinableMap (jointDomain X Z)
      (fun w ↦ F (OMinimalStructure.splitLeft w) (OMinimalStructure.splitRight w)) :=
    isDefinableMap_add (isDefinableMap_smul (1 / 2 : ℝ) hR) hL
  have hmem : ∀ x ∈ X, zSel x ∈ Z := fun _ _ ↦ trivial
  have hfix : ∀ x ∈ X, zSel x = F x (zSel x) := fun x _ ↦ by
    ext i; simp only [zSel, F, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have huniq : ∀ x ∈ X, ∀ z ∈ Z, z = F x z → z = zSel x := fun x _ z _ hz ↦ by
    ext i; have hi := congrFun hz i
    simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    simp only [zSel, Pi.smul_apply, smul_eq_mul]; linarith
  exact ⟨fun x hx ↦ ⟨hmem x hx, hfix x hx, huniq x hx⟩,
    deq_layer_definable_of_unique hX hX hF hR hmem hfix huniq⟩

end Papers.arxiv_2605_07097
