module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Shu, Junxiong Jia, Deyu Meng, Zongben
   Xu, "A Limit Theory of Foundation Models: A Mathematical Approach to Understanding Emergent
   Intelligence and Scaling Laws", arXiv:2604.24037 (v1), https://arxiv.org/abs/2604.24037.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Generalization
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Foundational Definitions, Risk Decomposition, and Neural Functional Blocks

Foundational mathematical carriers, asymptotic limit definitions, statistical risk decomposition,
sample-wise $L^\infty$ covering numbers, and concrete neural functional blocks for
`arXiv:2604.24037v1` in Lean with standard Lean axioms.

## Main declarations

- `archIterate`, `hetArchIterate`, `zeroPadEuclidean`, `projEuclidean`, `liftBlock`,
  `totalParamCount`: sequential operator products, heterogeneous Euclidean compositions, isometric
  zero-padding, norm-one coordinate projection, virtual-neuron lifting, and parameter counting.
- `empiricalRisk`, `populationRisk`, `excessRisk`, `gdIterates`: empirical/population/excess risks
  and gradient descent trajectories.
- `IsPerformanceLink`, `performanceFn`, `tendsto_iterated_of_joint_three`,
  `tendsto_iterated_of_joint_two`: right-continuous performance links and joint-to-iterated limit
  interchange.
- `HasEmergentIntelligence`, `DisplaysEmergentIntelligence`, `IsNeuralScalingLaw`, `weightError`,
  `archError`, `sampleError`, `HasLimitArchitecture`, `HasLimitOperator`: emergent intelligence,
  neural scaling laws, three-term error decomposition, and infinite-depth limit architectures.
- `IsEmpiricalNet`, `IsExternalEmpiricalNet`, `empiricalCoveringNumber`,
  `externalEmpiricalCoveringNumber`, `uniformEmpiricalCoveringNumber`: internal and external
  empirical $L^\infty$ covering numbers and factor-$2$ comparison.
- `TokenMatrix`, `linearBlock`, `elemAct`, `relu`, `mlpBlock`, `deepMlpBlock`, `softmaxVec`,
  `singleHeadAttention`, `multiHeadAttention`, `layerNorm0`, `layerNorm`, `TransformerWeights`,
  `postLNTransformerBlock`, `preLNTransformerBlock`, `gpt1Arch`, `gpt2Arch`: Frobenius-normed
  token matrices and concrete neural network functional blocks.

## Source correspondence

Corresponds to `LLMlimit.tex` (`arXiv:2604.24037v1`):
- `\label{sec2}`, `\label{Eqarch}`, `\label{eqsss}`: `archIterate`, `hetArchIterate`,
  `zeroPadEuclidean`, `projEuclidean`, `liftBlock`, `projEuclidean_archIterate_liftBlock`,
  `totalParamCount`, `empiricalRisk`, `populationRisk`, `excessRisk`, `gdIterates`.
- `\label{aaa}`, `\label{eqc1}`, `\label{eqc2}`: `IsPerformanceLink`, `isPerformanceLink_id`,
  `isPerformanceLink_exp_neg`, `isPerformanceLink_step_lt`, `performanceFn`,
  `IsPerformanceLink.tendsto_comp_of_ge`, `IsPerformanceLink.tendsto_comp_of_antitone`,
  `tendsto_iterated_of_joint_three`, `tendsto_iterated_of_joint_two`,
  `performanceFn_limit_interchange_K`, `performanceFn_limit_interchange_P`.
- `\label{sec2}` (Definitions 1–2): `HasEmergentIntelligence`, `DisplaysEmergentIntelligence`,
  `hasEmergentIntelligence_iff_tail_sInf_sSup`, `IsNeuralScalingLaw`,
  `isNeuralScalingLaw_of_tendsto_zero`, `tendsto_exp_scaling_zero`, `tendsto_power_scaling_zero`,
  `isNeuralScalingLaw_of_sum_rates`.
- `\label{sec3}`, `\label{eqdecom}`, `\label{eqlimit}`, `\label{limitsa}`: `weightError`,
  `archError`, `sampleError`, `error_decomposition`, `abs_sub_le_error_decomposition`,
  `hasEmergentIntelligence_of_error_tendsto_zero`, `HasLimitArchitecture`, `HasLimitOperator`,
  `HasLimitArchitecture.fixedPt_of_const`, `HasLimitArchitecture.fixedPt_of_frequently_eq`,
  `HasLimitArchitecture.fixedPt_of_tendstoUniformlyOn`.
- `\label{datascaling}`, `\label{def-CoveringNumber}`: `IsEmpiricalNet`, `IsExternalEmpiricalNet`,
  `empiricalCoveringNumber`, `externalEmpiricalCoveringNumber`, `uniformEmpiricalCoveringNumber`,
  `empiricalCoveringNumber_two_mul_le_externalEmpiricalCoveringNumber`,
  `externalEmpiricalCoveringNumber_real_eq_supCoveringNumber`.
- `\label{eqmodel}`, `\label{ex2}`, `\label{ex1}`, `\label{eq5}`, `\label{ex6}`, `\label{ex7}`,
  `\label{ex8}`, `\label{ex9}`, `\label{ex10}`, `\label{attention}`, `\label{layernorm}`,
  `\label{postlayernorm}`, `\label{prelayernorm}`: `TokenMatrix`, `linearBlock`, `elemAct`, `relu`,
  `mlpBlock`, `deepMlpBlock`, `softmaxVec`, `singleHeadAttention`, `multiHeadAttention`,
  `layerNormMean`, `layerNormVar`, `layerNormStd`, `layerNorm0`, `layerNorm`, `rowMap`,
  `rowLayerNorm`, `rowMlp`, `rowLinear`, `TransformerWeights`, `postLNTransformerBlock`,
  `preLNTransformerBlock`, `gpt1Arch`, `gpt2Arch`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2604_24037

/-! ### 1. Layer Composition, Virtual-Neuron Lifting, and Parameter Counting -/

section LayerComposition

/-- Sequential depth-`L` composition $T_{L-1} \circ \cdots \circ T_0(f_0)$ of self-mappings. -/
def archIterate {X : Type*} (T : ℕ → X → X) : ℕ → X → X
  | 0, f₀ => f₀
  | L + 1, f₀ => T L (archIterate T L f₀)
lemma archIterate_def {X : Type*} (T : ℕ → X → X) (L : ℕ) (f₀ : X) :
    archIterate T L f₀ = Nat.rec f₀ (fun i acc ↦ T i acc) L := by
  induction L with | zero => rfl | succ L ih => exact congrArg (T L) ih
@[simp, grind =] theorem archIterate_zero {X : Type*} (T : ℕ → X → X) (f₀ : X) :
    archIterate T 0 f₀ = f₀ := rfl
@[simp, grind =] theorem archIterate_succ {X : Type*} (T : ℕ → X → X) (L : ℕ) (f₀ : X) :
    archIterate T (L + 1) f₀ = T L (archIterate T L f₀) := rfl
@[simp, grind =] theorem archIterate_one {X : Type*} (T : ℕ → X → X) (f₀ : X) :
    archIterate T 1 f₀ = T 0 f₀ := rfl
/-- Constant-block `archIterate` coincides with standard `L`-fold iteration `S^[L]`. -/
@[simp] theorem archIterate_const {X : Type*} (S : X → X) (L : ℕ) (f₀ : X) :
    archIterate (fun _ ↦ S) L f₀ = S^[L] f₀ := by
  induction L with
  | zero => rfl
  | succ L ih => rw [archIterate_succ, ih, Function.iterate_succ_apply']
/-- Splitting a depth-`(M + K)` operator product at depth `M`. -/
theorem archIterate_add {X : Type*} (T : ℕ → X → X) (M K : ℕ) (f₀ : X) :
    archIterate T (M + K) f₀ = archIterate (fun i ↦ T (M + i)) K (archIterate T M f₀) := by
  induction K with
  | zero => rfl
  | succ K ih => rw [Nat.add_succ, archIterate_succ, archIterate_succ, ih]
/-- Peeling off the initial block `T 0` shifts the remaining `L` blocks by one index. -/
theorem archIterate_succ_init {X : Type*} (T : ℕ → X → X) (L : ℕ) (f₀ : X) :
    archIterate T (L + 1) f₀ = archIterate (fun i ↦ T (i + 1)) L (T 0 f₀) := by
  simpa only [Nat.add_comm 1, archIterate_one] using archIterate_add T 1 L f₀
/-- Congruence of `archIterate` when two block sequences agree on all indices `< L`. -/
theorem archIterate_congr {X : Type*} {T₁ T₂ : ℕ → X → X} {L : ℕ}
    (h : ∀ i < L, T₁ i = T₂ i) (f₀ : X) : archIterate T₁ L f₀ = archIterate T₂ L f₀ := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [archIterate_succ, archIterate_succ, h L (Nat.lt_succ_self L),
      ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi)]
/-- Common fixed points of all blocks `T i` are fixed by `archIterate T L` at every depth `L`. -/
theorem archIterate_eq_self_of_forall_fixed {X : Type*} {T : ℕ → X → X} {x : X}
    (h : ∀ i, T i x = x) (L : ℕ) : archIterate T L x = x := by
  induction L with | zero => rfl | succ L ih => rw [archIterate_succ, ih, h L]
/-- Subset invariance under `archIterate` when every block maps `D` into `D`. -/
theorem archIterate_mem_of_mapsTo {X : Type*} {D : Set X} {T : ℕ → X → X}
    (hD : ∀ i, MapsTo (T i) D D) {f₀ : X} (hf₀ : f₀ ∈ D) (L : ℕ) : archIterate T L f₀ ∈ D := by
  induction L with | zero => exact hf₀ | succ L ih => exact hD L ih
/-- Product Lipschitz bound for `archIterate` on `D` with block constants `K i ≥ 0`. -/
theorem dist_archIterate_le_prod {X : Type*} [PseudoMetricSpace X] {D : Set X} {T : ℕ → X → X}
    (hD : ∀ i, MapsTo (T i) D D) {K : ℕ → ℝ} (hK : ∀ i, 0 ≤ K i) {L : ℕ}
    (hlip : ∀ i < L, ∀ x ∈ D, ∀ y ∈ D, dist (T i x) (T i y) ≤ K i * dist x y)
    {x y : X} (hx : x ∈ D) (hy : y ∈ D) :
    dist (archIterate T L x) (archIterate T L y) ≤ (∏ i ∈ Finset.range L, K i) * dist x y := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [archIterate_succ, archIterate_succ, Finset.prod_range_succ, mul_comm _ (K L), mul_assoc]
    exact (hlip L (Nat.lt_succ_self L) _ (archIterate_mem_of_mapsTo hD hx L)
      _ (archIterate_mem_of_mapsTo hD hy L)).trans
      (mul_le_mul_of_nonneg_left (ih fun i hi ↦ hlip i (Nat.lt_succ_of_lt hi)) (hK L))

/-- Heterogeneous Euclidean layer composition $\mathbb{R}^{d_0} \to \mathbb{R}^{d_L}$ across widths
$d : \mathbb{N} \to \mathbb{N}$. -/
def hetArchIterate (d : ℕ → ℕ)
    (T : ∀ i, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d (i + 1)))) :
    ∀ L, EuclideanSpace ℝ (Fin (d 0)) → EuclideanSpace ℝ (Fin (d L))
  | 0, x => x
  | L + 1, x => T L (hetArchIterate d T L x)
lemma hetArchIterate_def (d : ℕ → ℕ)
    (T : ∀ i, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d (i + 1)))) :
    hetArchIterate d T 0 = id ∧
      ∀ L x, hetArchIterate d T (L + 1) x = T L (hetArchIterate d T L x) := ⟨rfl, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem hetArchIterate_zero (d : ℕ → ℕ)
    (T : ∀ i, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d (i + 1))))
    (x : EuclideanSpace ℝ (Fin (d 0))) : hetArchIterate d T 0 x = x := rfl
@[simp, grind =] theorem hetArchIterate_succ (d : ℕ → ℕ)
    (T : ∀ i, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d (i + 1)))) (L : ℕ)
    (x : EuclideanSpace ℝ (Fin (d 0))) :
    hetArchIterate d T (L + 1) x = T L (hetArchIterate d T L x) := rfl

/-- Squared Euclidean norm of $x \in \mathbb{R}^d$ expanded as $\sum_{i=1}^d x_i^2$. -/
theorem euclideanSpace_norm_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = ∑ i : Fin d, (x.ofLp i) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- Isometric zero-padding embedding $\mathbb{R}^m \hookrightarrow \mathbb{R}^n$ ($m \le n$)
realizing virtual neurons with zero connection weights. -/
def zeroPadEuclidean {m n : ℕ} (h : m ≤ n) :
    EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toLinearMap :=
    { toFun x := WithLp.toLp 2 fun j : Fin n ↦ if hj : (j : ℕ) < m then x.ofLp ⟨j, hj⟩ else 0
      map_add' x y := by
        ext j
        change (if hj : (j : ℕ) < m then x.ofLp ⟨j, hj⟩ + y.ofLp ⟨j, hj⟩ else 0) =
          (if hj : (j : ℕ) < m then x.ofLp ⟨j, hj⟩ else 0) +
            if hj : (j : ℕ) < m then y.ofLp ⟨j, hj⟩ else 0
        split_ifs <;> simp
      map_smul' c x := by
        ext j
        change (if hj : (j : ℕ) < m then c * x.ofLp ⟨j, hj⟩ else 0) =
          c * if hj : (j : ℕ) < m then x.ofLp ⟨j, hj⟩ else 0
        split_ifs <;> simp }
  norm_map' x := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    rw [euclideanSpace_norm_sq, euclideanSpace_norm_sq,
      ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb h)))]
    · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (if hj : ((Fin.castLEEmb h i : Fin n) : ℕ) < m then x.ofLp ⟨_, hj⟩ else 0) ^ 2 =
        (x.ofLp i) ^ 2
      simp [i.isLt]
    · intro j _ hj
      change (if hlt : (j : ℕ) < m then x.ofLp ⟨j, hlt⟩ else 0) ^ 2 = 0
      split_ifs with hlt
      · exact False.elim (hj (Finset.mem_map.mpr ⟨⟨j, hlt⟩, Finset.mem_univ _, rfl⟩))
      · simp
@[simp] theorem zeroPadEuclidean_ofLp_castLE {m n : ℕ} (h : m ≤ n) (x : EuclideanSpace ℝ (Fin m))
    (i : Fin m) : (zeroPadEuclidean h x).ofLp (Fin.castLE h i) = x.ofLp i := by
  change (if hj : ((Fin.castLE h i : Fin n) : ℕ) < m then x.ofLp ⟨_, hj⟩ else 0) = x.ofLp i
  simp [i.isLt]
/-- Zero-padded virtual-neuron coordinates at indices `j ≥ m` vanish. -/
theorem zeroPadEuclidean_ofLp_of_ge {m n : ℕ} (h : m ≤ n) (x : EuclideanSpace ℝ (Fin m))
    {j : Fin n} (hj : m ≤ (j : ℕ)) : (zeroPadEuclidean h x).ofLp j = 0 := by
  change (if hlt : (j : ℕ) < m then x.ofLp ⟨j, hlt⟩ else 0) = 0
  split_ifs with hlt
  · exact absurd hlt (not_lt.mpr hj)
  · rfl

private lemma norm_projEuclidean_aux {m n : ℕ} (h : m ≤ n) (y : EuclideanSpace ℝ (Fin n)) :
    ‖(WithLp.toLp 2 fun i : Fin m ↦ y.ofLp (Fin.castLE h i) : EuclideanSpace ℝ (Fin m))‖ ≤
      1 * ‖y‖ := by
  rw [one_mul, ← abs_of_nonneg (norm_nonneg _), ← abs_of_nonneg (norm_nonneg y)]
  refine sq_le_sq.mp ?_
  rw [euclideanSpace_norm_sq, euclideanSpace_norm_sq]
  calc ∑ i : Fin m, (y.ofLp (Fin.castLE h i)) ^ 2
      = ∑ j ∈ Finset.univ.map (Fin.castLEEmb h), (y.ofLp j) ^ 2 := by rw [Finset.sum_map]; rfl
    _ ≤ ∑ j : Fin n, (y.ofLp j) ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

/-- Continuous linear coordinate projection $\mathbb{R}^n \to \mathbb{R}^m$ ($m \le n$). -/
def projEuclidean {m n : ℕ} (h : m ≤ n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.mkContinuous
    { toFun y := WithLp.toLp 2 fun i : Fin m ↦ y.ofLp (Fin.castLE h i)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    1 (by exact norm_projEuclidean_aux h)
@[simp, grind =] theorem projEuclidean_ofLp {m n : ℕ} (h : m ≤ n) (y : EuclideanSpace ℝ (Fin n))
    (i : Fin m) : (projEuclidean h y).ofLp i = y.ofLp (Fin.castLE h i) := rfl
/-- Coordinate projection is a left inverse to isometric zero-padding. -/
@[simp, grind =] theorem projEuclidean_zeroPadEuclidean {m n : ℕ} (h : m ≤ n)
    (x : EuclideanSpace ℝ (Fin m)) : projEuclidean h (zeroPadEuclidean h x) = x := by
  ext i; exact zeroPadEuclidean_ofLp_castLE h x i
/-- The operator norm of `projEuclidean h` is at most `1`. -/
theorem norm_projEuclidean_le {m n : ℕ} (h : m ≤ n) : ‖projEuclidean h‖ ≤ 1 := by
  rw [projEuclidean]; exact LinearMap.mkContinuous_norm_le _ zero_le_one _
/-- `projEuclidean h` is `1`-Lipschitz. -/
theorem lipschitzWith_one_projEuclidean {m n : ℕ} (h : m ≤ n) :
    LipschitzWith 1 (projEuclidean h) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [dist_eq_norm, ← map_sub] using ((projEuclidean h).le_opNorm (x - y)).trans
      (mul_le_mul_of_nonneg_right (norm_projEuclidean_le h) (norm_nonneg _))

/-- Virtual-neuron lifting operator embedding $S : \mathbb{R}^m \to \mathbb{R}^k$ ($m, k \le n$)
into a self-mapping on $\mathbb{R}^n$. -/
def liftBlock {m k n : ℕ} (hm : m ≤ n) (hk : k ≤ n)
    (S : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  fun x ↦ zeroPadEuclidean hk (S (projEuclidean hm x))
lemma liftBlock_def {m k n : ℕ} (hm : m ≤ n) (hk : k ≤ n)
    (S : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)) :
    liftBlock hm hk S = fun x ↦ zeroPadEuclidean hk (S (projEuclidean hm x)) := rfl
@[simp, grind =] theorem liftBlock_apply {m k n : ℕ} (hm : m ≤ n) (hk : k ≤ n)
    (S : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin n)) :
    liftBlock hm hk S x = zeroPadEuclidean hk (S (projEuclidean hm x)) := rfl
/-- Virtual-neuron lifting preserves any global Lipschitz constant `K`. -/
theorem lipschitzWith_liftBlock {m k n : ℕ} {hm : m ≤ n} {hk : k ≤ n} {K : ℝ≥0}
    {S : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)} (hS : LipschitzWith K S) :
    LipschitzWith K (liftBlock hm hk S) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [liftBlock_apply, liftBlock_apply, (zeroPadEuclidean hk).isometry.dist_eq]
    refine (hS.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    simpa [one_mul] using (lipschitzWith_one_projEuclidean hm).dist_le_mul x y
/-- Iterating lifted self-mappings on $\mathbb{R}^n$ from `zeroPadEuclidean` of an initial input
equals `zeroPadEuclidean` of `hetArchIterate`. -/
theorem archIterate_liftBlock_zeroPad {d : ℕ → ℕ} {n : ℕ} (hd : ∀ i, d i ≤ n)
    (T : ∀ i, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d (i + 1))))
    (L : ℕ) (x : EuclideanSpace ℝ (Fin (d 0))) :
    archIterate (fun i ↦ liftBlock (hd i) (hd (i + 1)) (T i)) L (zeroPadEuclidean (hd 0) x) =
      zeroPadEuclidean (hd L) (hetArchIterate d T L x) := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [archIterate_succ, ih, liftBlock_apply, projEuclidean_zeroPadEuclidean,
      hetArchIterate_succ]
/-- Projecting the `L`-fold iterate of virtual-neuron lifted self-mappings recovers
`hetArchIterate`. -/
@[simp] theorem projEuclidean_archIterate_liftBlock {d : ℕ → ℕ} {n : ℕ} (hd : ∀ i, d i ≤ n)
    (T : ∀ i, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d (i + 1))))
    (L : ℕ) (x : EuclideanSpace ℝ (Fin (d 0))) :
    projEuclidean (hd L)
      (archIterate (fun i ↦ liftBlock (hd i) (hd (i + 1)) (T i)) L
        (zeroPadEuclidean (hd 0) x)) = hetArchIterate d T L x := by
  rw [archIterate_liftBlock_zeroPad, projEuclidean_zeroPadEuclidean]

/-- Total parameter count $P = \sum_{i=0}^{L-1} |w_i|$ across the first `L` functional blocks. -/
def totalParamCount (paramCard : ℕ → ℕ) (L : ℕ) : ℕ := ∑ i ∈ Finset.range L, paramCard i
lemma totalParamCount_def (paramCard : ℕ → ℕ) (L : ℕ) :
    totalParamCount paramCard L = ∑ i ∈ Finset.range L, paramCard i := rfl
@[simp, grind =] theorem totalParamCount_zero (paramCard : ℕ → ℕ) :
    totalParamCount paramCard 0 = 0 := rfl
@[simp, grind =] theorem totalParamCount_succ (paramCard : ℕ → ℕ) (L : ℕ) :
    totalParamCount paramCard (L + 1) = totalParamCount paramCard L + paramCard L :=
  Finset.sum_range_succ paramCard L
/-- Uniform parameter cardinality `w` per block yields `L * w` total parameters at depth `L`. -/
@[simp] theorem totalParamCount_const (w L : ℕ) :
    totalParamCount (fun _ ↦ w) L = L * w := by simp [totalParamCount_def]
/-- Monotonicity of `totalParamCount` in the network depth `L`. -/
theorem totalParamCount_mono (paramCard : ℕ → ℕ) {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) :
    totalParamCount paramCard L₁ ≤ totalParamCount paramCard L₂ :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)
/-- When every block has at least one parameter, `totalParamCount` tends to infinity with `L`. -/
theorem tendsto_totalParamCount_atTop {paramCard : ℕ → ℕ} (hpos : ∀ i, 1 ≤ paramCard i) :
    Tendsto (totalParamCount paramCard) atTop atTop :=
  tendsto_atTop_mono (fun L ↦ by
    calc L = ∑ _i ∈ Finset.range L, 1 := by simp
      _ ≤ ∑ i ∈ Finset.range L, paramCard i := Finset.sum_le_sum fun i _ ↦ hpos i) tendsto_id

end LayerComposition

/-! ### 2. Empirical Risk, Population Risk, Excess Risk, and Gradient Descent -/

section EmpiricalRiskAndGD

/-- Empirical risk $N^{-1} \sum_{i=1}^N \ell(f(x_i), y_i)$ on sample $D$ ($0$ when $N = 0$). -/
def empiricalRisk {𝒳 𝒴 Ŷ : Type*} (ℓ : Ŷ → 𝒴 → ℝ) (f : 𝒳 → Ŷ) {N : ℕ}
    (D : Fin N → 𝒳 × 𝒴) : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, ℓ (f (D i).1) (D i).2
lemma empiricalRisk_def {𝒳 𝒴 Ŷ : Type*} (ℓ : Ŷ → 𝒴 → ℝ) (f : 𝒳 → Ŷ) {N : ℕ}
    (D : Fin N → 𝒳 × 𝒴) :
    empiricalRisk ℓ f D = (N : ℝ)⁻¹ * ∑ i : Fin N, ℓ (f (D i).1) (D i).2 := rfl
/-- Agreement of `empiricalRisk` with `ProbabilityTheory.empiricalExpectation`. -/
theorem empiricalRisk_eq_empiricalExpectation {𝒳 𝒴 Ŷ : Type*} (ℓ : Ŷ → 𝒴 → ℝ) (f : 𝒳 → Ŷ)
    {N : ℕ} (D : Fin N → 𝒳 × 𝒴) :
    empiricalRisk ℓ f D = ProbabilityTheory.empiricalExpectation D (fun z ↦ ℓ (f z.1) z.2) := by
  simp [empiricalRisk_def, ProbabilityTheory.empiricalExpectation_def]
@[simp, grind =] theorem empiricalRisk_zero_samples {𝒳 𝒴 Ŷ : Type*} (ℓ : Ŷ → 𝒴 → ℝ)
    (f : 𝒳 → Ŷ) (D : Fin 0 → 𝒳 × 𝒴) : empiricalRisk ℓ f D = 0 := by simp [empiricalRisk_def]
@[simp] theorem empiricalRisk_const_loss {𝒳 𝒴 Ŷ : Type*} (c : ℝ) (f : 𝒳 → Ŷ) {N : ℕ}
    (hN : 0 < N) (D : Fin N → 𝒳 × 𝒴) : empiricalRisk (fun _ _ ↦ c) f D = c := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  rw [empiricalRisk_eq_empiricalExpectation, ProbabilityTheory.empiricalExpectation_const]
/-- Non-negativity of `empiricalRisk` for non-negative loss functions. -/
theorem empiricalRisk_nonneg {𝒳 𝒴 Ŷ : Type*} {ℓ : Ŷ → 𝒴 → ℝ} (hℓ : ∀ yhat y, 0 ≤ ℓ yhat y)
    (f : 𝒳 → Ŷ) {N : ℕ} (D : Fin N → 𝒳 × 𝒴) : 0 ≤ empiricalRisk ℓ f D :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ hℓ _ _)

/-- Gradient descent iterate trajectory $W_{k+1} = W_k - \gamma_k \nabla L(W_k)$. -/
def gdIterates {𝒲 : Type*} [AddCommGroup 𝒲] [Module ℝ 𝒲]
    (gradL : 𝒲 → 𝒲) (γ : ℕ → ℝ) (W₀ : 𝒲) : ℕ → 𝒲
  | 0 => W₀
  | k + 1 => gdIterates gradL γ W₀ k - γ k • gradL (gdIterates gradL γ W₀ k)
lemma gdIterates_def {𝒲 : Type*} [AddCommGroup 𝒲] [Module ℝ 𝒲]
    (gradL : 𝒲 → 𝒲) (γ : ℕ → ℝ) (W₀ : 𝒲) :
    gdIterates gradL γ W₀ 0 = W₀ ∧ ∀ k, gdIterates gradL γ W₀ (k + 1) =
      gdIterates gradL γ W₀ k - γ k • gradL (gdIterates gradL γ W₀ k) := ⟨rfl, fun _ ↦ rfl⟩
@[simp, grind =] theorem gdIterates_zero {𝒲 : Type*} [AddCommGroup 𝒲] [Module ℝ 𝒲]
    (gradL : 𝒲 → 𝒲) (γ : ℕ → ℝ) (W₀ : 𝒲) : gdIterates gradL γ W₀ 0 = W₀ := rfl
@[simp, grind =] theorem gdIterates_succ {𝒲 : Type*} [AddCommGroup 𝒲] [Module ℝ 𝒲]
    (gradL : 𝒲 → 𝒲) (γ : ℕ → ℝ) (W₀ : 𝒲) (k : ℕ) :
    gdIterates gradL γ W₀ (k + 1) =
      gdIterates gradL γ W₀ k - γ k • gradL (gdIterates gradL γ W₀ k) := rfl
/-- Characterization of `gdIterates` as an instance of `archIterate`. -/
theorem gdIterates_eq_archIterate {𝒲 : Type*} [AddCommGroup 𝒲] [Module ℝ 𝒲]
    (gradL : 𝒲 → 𝒲) (γ : ℕ → ℝ) (W₀ : 𝒲) (k : ℕ) :
    gdIterates gradL γ W₀ k = archIterate (fun i W ↦ W - γ i • gradL W) k W₀ := by
  induction k with | zero => rfl | succ k ih => simp [gdIterates, ih]
/-- Any stationary parameter $W^*$ with $\nabla L(W^*) = 0$ is fixed by all gradient steps. -/
theorem gdIterates_eq_self_of_grad_eq_zero {𝒲 : Type*} [AddCommGroup 𝒲] [Module ℝ 𝒲]
    {gradL : 𝒲 → 𝒲} {Wstar : 𝒲} (hgrad : gradL Wstar = 0) (γ : ℕ → ℝ) (k : ℕ) :
    gdIterates gradL γ Wstar k = Wstar := by
  rw [gdIterates_eq_archIterate]
  exact archIterate_eq_self_of_forall_fixed (fun _ ↦ by simp [hgrad]) k

end EmpiricalRiskAndGD

section PopulationAndExcessRisk
variable {𝒳 𝒴 Ŷ : Type*} [MeasurableSpace (𝒳 × 𝒴)]

/-- Population risk $R(f) = \int \ell(f(z_1), z_2)\,d\mu(z)$ under joint distribution $\mu$. -/
def populationRisk (μ : Measure (𝒳 × 𝒴)) (ℓ : Ŷ → 𝒴 → ℝ) (f : 𝒳 → Ŷ) : ℝ :=
  ∫ z, ℓ (f z.1) z.2 ∂μ
lemma populationRisk_def (μ : Measure (𝒳 × 𝒴)) (ℓ : Ŷ → 𝒴 → ℝ) (f : 𝒳 → Ŷ) :
    populationRisk μ ℓ f = ∫ z, ℓ (f z.1) z.2 ∂μ := rfl
/-- Non-negativity of `populationRisk` for non-negative loss functions. -/
theorem populationRisk_nonneg (μ : Measure (𝒳 × 𝒴)) {ℓ : Ŷ → 𝒴 → ℝ}
    (hℓ : ∀ yhat y, 0 ≤ ℓ yhat y) (f : 𝒳 → Ŷ) : 0 ≤ populationRisk μ ℓ f :=
  integral_nonneg fun z ↦ hℓ (f z.1) z.2
@[simp] theorem populationRisk_const_loss (μ : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure μ]
    (c : ℝ) (f : 𝒳 → Ŷ) : populationRisk μ (fun _ _ ↦ c) f = c := by simp [populationRisk_def]
/-- Uniform generalization deviation bound via `ProbabilityTheory.empiricalSupDiscrepancy`. -/
theorem abs_empiricalRisk_sub_populationRisk_le_empiricalSupDiscrepancy
    (μ : Measure (𝒳 × 𝒴)) (ℓ : Ŷ → 𝒴 → ℝ) {ℱ : Set (𝒳 → Ŷ)} {f : 𝒳 → Ŷ} (hf : f ∈ ℱ)
    {N : ℕ} (D : Fin N → 𝒳 × 𝒴)
    (hbdd : BddAbove ((fun h : 𝒳 × 𝒴 → ℝ ↦
      |ProbabilityTheory.empiricalExpectation D h - ∫ z, h z ∂μ|) ''
        ((fun g (z : 𝒳 × 𝒴) ↦ ℓ (g z.1) z.2) '' ℱ))) :
    |empiricalRisk ℓ f D - populationRisk μ ℓ f| ≤
      ProbabilityTheory.empiricalSupDiscrepancy μ
        ((fun g (z : 𝒳 × 𝒴) ↦ ℓ (g z.1) z.2) '' ℱ) D := by
  rw [empiricalRisk_eq_empiricalExpectation, populationRisk_def]
  exact ProbabilityTheory.abs_sub_le_empiricalSupDiscrepancy hbdd ⟨f, hf, rfl⟩

/-- Excess risk $R(f) - \inf_{g \in \mathcal{F}} R(g)$ relative to hypothesis class $\mathcal{F}$,
defined via `sInf (populationRisk μ ℓ '' ℱ)` to avoid ambient junk values on proper subsets. -/
def excessRisk (μ : Measure (𝒳 × 𝒴)) (ℓ : Ŷ → 𝒴 → ℝ) (ℱ : Set (𝒳 → Ŷ)) (f : 𝒳 → Ŷ) : ℝ :=
  populationRisk μ ℓ f - sInf (populationRisk μ ℓ '' ℱ)
lemma excessRisk_def (μ : Measure (𝒳 × 𝒴)) (ℓ : Ŷ → 𝒴 → ℝ) (ℱ : Set (𝒳 → Ŷ)) (f : 𝒳 → Ŷ) :
    excessRisk μ ℓ ℱ f = populationRisk μ ℓ f - sInf (populationRisk μ ℓ '' ℱ) := rfl
/-- Subtype-indexed infimum representation of `excessRisk`. -/
theorem excessRisk_eq_sub_ciInf (μ : Measure (𝒳 × 𝒴)) (ℓ : Ŷ → 𝒴 → ℝ) (ℱ : Set (𝒳 → Ŷ))
    (f : 𝒳 → Ŷ) : excessRisk μ ℓ ℱ f = populationRisk μ ℓ f - ⨅ g : ℱ, populationRisk μ ℓ g.1 := by
  rw [excessRisk_def, sInf_image']
/-- Non-negativity of `excessRisk` for `f ∈ ℱ` when population risk is bounded below on `ℱ`. -/
theorem excessRisk_nonneg {μ : Measure (𝒳 × 𝒴)} {ℓ : Ŷ → 𝒴 → ℝ} {ℱ : Set (𝒳 → Ŷ)} {f : 𝒳 → Ŷ}
    (hf : f ∈ ℱ) (hbdd : BddBelow (populationRisk μ ℓ '' ℱ)) : 0 ≤ excessRisk μ ℓ ℱ f :=
  sub_nonneg.mpr (csInf_le hbdd ⟨f, hf, rfl⟩)
/-- For any `g ∈ ℱ`, `R(f) - R(g) ≤ excessRisk μ ℓ ℱ f` under boundedness below on `ℱ`. -/
theorem sub_le_excessRisk {μ : Measure (𝒳 × 𝒴)} {ℓ : Ŷ → 𝒴 → ℝ} {ℱ : Set (𝒳 → Ŷ)} (f : 𝒳 → Ŷ)
    {g : 𝒳 → Ŷ} (hg : g ∈ ℱ) (hbdd : BddBelow (populationRisk μ ℓ '' ℱ)) :
    populationRisk μ ℓ f - populationRisk μ ℓ g ≤ excessRisk μ ℓ ℱ f :=
  sub_le_sub_left (csInf_le hbdd ⟨g, hg, rfl⟩) _
/-- Upper bound `excessRisk μ ℓ ℱ f ≤ R(f) - R(g)` when `g` is a lower bound on nonempty `ℱ`. -/
theorem excessRisk_le_sub {μ : Measure (𝒳 × 𝒴)} {ℓ : Ŷ → 𝒴 → ℝ} {ℱ : Set (𝒳 → Ŷ)}
    (hℱ : ℱ.Nonempty) (f : 𝒳 → Ŷ) {g : 𝒳 → Ŷ}
    (hmin : ∀ h ∈ ℱ, populationRisk μ ℓ g ≤ populationRisk μ ℓ h) :
    excessRisk μ ℓ ℱ f ≤ populationRisk μ ℓ f - populationRisk μ ℓ g := by
  refine sub_le_sub_left (le_csInf (hℱ.image _) ?_) _; rintro _ ⟨h, hh, rfl⟩; exact hmin h hh
/-- Subtracting two excess risks over the same class `ℱ` cancels the oracle infimum. -/
theorem excessRisk_sub_excessRisk (μ : Measure (𝒳 × 𝒴)) (ℓ : Ŷ → 𝒴 → ℝ) (ℱ : Set (𝒳 → Ŷ))
    (f g : 𝒳 → Ŷ) : excessRisk μ ℓ ℱ f - excessRisk μ ℓ ℱ g =
      populationRisk μ ℓ f - populationRisk μ ℓ g := by simp [excessRisk_def]

end PopulationAndExcessRisk

/-! ### 3. Performance Link Functions and Iterated Limit Interchange -/

section PerformanceLink

/-- A performance link $g : \mathbb{R} \to \mathbb{R}$ is non-negative and right-continuous on
$[0, \infty)$. -/
def IsPerformanceLink (g : ℝ → ℝ) : Prop :=
  (∀ x ≥ 0, 0 ≤ g x) ∧ ∀ x ≥ 0, ContinuousWithinAt g (Ici x) x
lemma isPerformanceLink_def (g : ℝ → ℝ) :
    IsPerformanceLink g = ((∀ x ≥ 0, 0 ≤ g x) ∧ ∀ x ≥ 0, ContinuousWithinAt g (Ici x) x) := rfl
@[simp, grind =] theorem isPerformanceLink_iff {g : ℝ → ℝ} :
    IsPerformanceLink g ↔ (∀ x ≥ 0, 0 ≤ g x) ∧ ∀ x ≥ 0, ContinuousWithinAt g (Ici x) x := Iff.rfl
/-- Non-negativity of a performance link on `[0, ∞)`. -/
theorem IsPerformanceLink.nonneg {g : ℝ → ℝ} (hg : IsPerformanceLink g) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ g x := hg.1 x hx
/-- Right-continuity of a performance link at `x ≥ 0`. -/
theorem IsPerformanceLink.continuousWithinAt {g : ℝ → ℝ} (hg : IsPerformanceLink g) {x : ℝ}
    (hx : 0 ≤ x) : ContinuousWithinAt g (Ici x) x := hg.2 x hx
/-- Non-negative functions continuous on `[0, ∞)` satisfy `IsPerformanceLink`. -/
theorem IsPerformanceLink.of_continuousOn {g : ℝ → ℝ} (hnn : ∀ x ≥ 0, 0 ≤ g x)
    (hcont : ContinuousOn g (Ici 0)) : IsPerformanceLink g :=
  ⟨hnn, fun x hx ↦ (hcont x hx).mono (Ici_subset_Ici.mpr hx)⟩
/-- Non-negative functions Lipschitz on `[0, ∞)` satisfy `IsPerformanceLink`. -/
theorem IsPerformanceLink.of_lipschitzOnWith {g : ℝ → ℝ} {K : ℝ≥0}
    (hnn : ∀ x ≥ 0, 0 ≤ g x) (hlip : LipschitzOnWith K g (Ici 0)) : IsPerformanceLink g :=
  IsPerformanceLink.of_continuousOn hnn hlip.continuousOn
/-- Identity link $g(x) = x$, reducing performance to excess risk. -/
theorem isPerformanceLink_id : IsPerformanceLink id :=
  IsPerformanceLink.of_continuousOn (fun _ hx ↦ hx) continuousOn_id
/-- Exponential accuracy link $g(x) = C e^{-x}$ ($C \ge 0$). -/
theorem isPerformanceLink_exp_neg (C : ℝ) (hC : 0 ≤ C) :
    IsPerformanceLink (fun x ↦ C * Real.exp (-x)) :=
  IsPerformanceLink.of_continuousOn (fun x _ ↦ mul_nonneg hC (Real.exp_pos (-x)).le)
    (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).continuousOn
/-- Threshold indicator $g(x) = \mathbf{1}_{x < \tau}$ is a discontinuous performance link. -/
theorem isPerformanceLink_step_lt (τ : ℝ) :
    IsPerformanceLink (fun x ↦ if x < τ then (1 : ℝ) else 0) := by
  refine ⟨fun x _ ↦ by dsimp only; split_ifs <;> norm_num, fun x _ ↦ ?_⟩
  by_cases hlt : x < τ
  · have hev : (fun y ↦ if y < τ then (1 : ℝ) else 0) =ᶠ[𝓝[Ici x] x] fun _ ↦ (1 : ℝ) :=
      ((eventually_lt_nhds hlt).filter_mono nhdsWithin_le_nhds).mono fun y hy ↦ by simp [hy]
    simpa [hlt] using continuousWithinAt_const.congr_of_eventuallyEq hev
  · have hge : τ ≤ x := not_lt.mp hlt
    have hev : (fun y ↦ if y < τ then (1 : ℝ) else 0) =ᶠ[𝓝[Ici x] x] fun _ ↦ (0 : ℝ) :=
      (eventually_nhdsWithin_of_forall fun _ hy ↦ hy).mono fun y (hy : x ≤ y) ↦ by
        simp [not_lt.mpr (hge.trans hy)]
    simpa [hlt] using continuousWithinAt_const.congr_of_eventuallyEq hev

/-- Performance function $\mathcal{E}(N, P, K) = g(E(N, P, K))$. -/
def performanceFn (g : ℝ → ℝ) (E : ℕ → ℕ → ℕ → ℝ) (N P K : ℕ) : ℝ := g (E N P K)
lemma performanceFn_def (g : ℝ → ℝ) (E : ℕ → ℕ → ℕ → ℝ) (N P K : ℕ) :
    performanceFn g E N P K = g (E N P K) := rfl
@[simp, grind =] theorem performanceFn_apply (g : ℝ → ℝ) (E : ℕ → ℕ → ℕ → ℝ) (N P K : ℕ) :
    performanceFn g E N P K = g (E N P K) := rfl
@[simp] theorem performanceFn_id (E : ℕ → ℕ → ℕ → ℝ) : performanceFn id E = E := rfl
/-- Right-continuous limit preservation when `u k → L ≥ 0` from above. -/
theorem IsPerformanceLink.tendsto_comp_of_ge {g : ℝ → ℝ} (hg : IsPerformanceLink g)
    {u : ℕ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hge : ∀ᶠ k in atTop, L ≤ u k)
    (hu : Tendsto u atTop (𝓝 L)) : Tendsto (fun k ↦ g (u k)) atTop (𝓝 (g L)) :=
  (hg.continuousWithinAt hL).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hu, hge⟩)
/-- Right-continuous limit preservation for antitone non-negative sequences. -/
theorem IsPerformanceLink.tendsto_comp_of_antitone {g : ℝ → ℝ} (hg : IsPerformanceLink g)
    {u : ℕ → ℝ} {L : ℝ} (hanti : Antitone u) (hnn : ∀ k, 0 ≤ u k)
    (hu : Tendsto u atTop (𝓝 L)) : Tendsto (fun k ↦ g (u k)) atTop (𝓝 (g L)) :=
  hg.tendsto_comp_of_ge (ge_of_tendsto' hu hnn)
    (Eventually.of_forall fun k ↦ hanti.le_of_tendsto hu k) hu
/-- Every antitone non-negative sequence satisfies `g (u k) → g (⨅ k, u k)`. -/
theorem IsPerformanceLink.tendsto_comp_ciInf_of_antitone {g : ℝ → ℝ} (hg : IsPerformanceLink g)
    {u : ℕ → ℝ} (hanti : Antitone u) (hnn : ∀ k, 0 ≤ u k) :
    Tendsto (fun k ↦ g (u k)) atTop (𝓝 (g (⨅ k, u k))) :=
  hg.tendsto_comp_of_antitone hanti hnn
    (tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨k, rfl⟩; exact hnn k⟩)

/-- Joint-to-iterated limit interchange on `ℕ × ℕ × ℕ`: joint convergence of `ℰ` together with
inner limits in `K` implies `(N, P)`-convergence of `ℰ_NP` to the same limit. -/
theorem tendsto_iterated_of_joint_three {ℰ : ℕ → ℕ → ℕ → ℝ} {ℰ_NP : ℕ → ℕ → ℝ} {ℰ_inf : ℝ}
    (hjoint : Tendsto (fun q : ℕ × ℕ × ℕ ↦ ℰ q.1 q.2.1 q.2.2)
      (atTop ×ˢ atTop ×ˢ atTop) (𝓝 ℰ_inf))
    (hinner : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop,
      Tendsto (fun K ↦ ℰ p.1 p.2 K) atTop (𝓝 (ℰ_NP p.1 p.2))) :
    Tendsto (fun p : ℕ × ℕ ↦ ℰ_NP p.1 p.2) (atTop ×ˢ atTop) (𝓝 ℰ_inf) := by
  rw [Metric.tendsto_nhds] at hjoint ⊢; intro ε hε
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp (hjoint (ε / 2) (half_pos hε))
  obtain ⟨B₁, hB₁, B₂, hB₂, hB₁₂⟩ := Filter.mem_prod_iff.mp hB
  obtain ⟨K₀, hK₀⟩ := Filter.mem_atTop_sets.mp hB₂
  filter_upwards [Filter.prod_mem_prod hA hB₁, hinner] with p hp hlim
  have hev : ∀ᶠ K in atTop, dist (ℰ p.1 p.2 K) ℰ_inf ≤ ε / 2 :=
    Filter.eventually_atTop.mpr ⟨K₀, fun K hK ↦
      (Set.mem_ofPred.mp (hAB (Set.mk_mem_prod hp.1 (hB₁₂ (Set.mk_mem_prod hp.2 (hK₀ K hK)))))).le⟩
  exact (le_of_tendsto (hlim.dist tendsto_const_nhds) hev).trans_lt (half_lt_self hε)

/-- Joint-to-iterated limit interchange on `ℕ × ℕ`: joint convergence of `ℰ_NP` together with
inner limits in `P` implies `N`-convergence of `ℰ_N` to the same limit. -/
theorem tendsto_iterated_of_joint_two {ℰ_NP : ℕ → ℕ → ℝ} {ℰ_N : ℕ → ℝ} {ℰ_inf : ℝ}
    (hjoint : Tendsto (fun p : ℕ × ℕ ↦ ℰ_NP p.1 p.2) (atTop ×ˢ atTop) (𝓝 ℰ_inf))
    (hinner : ∀ᶠ N in atTop, Tendsto (fun P ↦ ℰ_NP N P) atTop (𝓝 (ℰ_N N))) :
    Tendsto ℰ_N atTop (𝓝 ℰ_inf) := by
  rw [Metric.tendsto_nhds] at hjoint ⊢; intro ε hε
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp (hjoint (ε / 2) (half_pos hε))
  obtain ⟨P₀, hP₀⟩ := Filter.mem_atTop_sets.mp hB
  filter_upwards [hA, hinner] with N hN hlim
  have hev : ∀ᶠ P in atTop, dist (ℰ_NP N P) ℰ_inf ≤ ε / 2 :=
    Filter.eventually_atTop.mpr ⟨P₀, fun P hP ↦
      (Set.mem_ofPred.mp (hAB (Set.mk_mem_prod hN (hP₀ P hP)))).le⟩
  exact (le_of_tendsto (hlim.dist tendsto_const_nhds) hev).trans_lt (half_lt_self hε)

/-- Training-step limit interchange for `performanceFn g E` when `K ↦ E N P K` is antitone. -/
theorem performanceFn_limit_interchange_K {g : ℝ → ℝ} (hg : IsPerformanceLink g)
    {E : ℕ → ℕ → ℕ → ℝ} {E_NP : ℕ → ℕ → ℝ} {ℰ_inf : ℝ}
    (hanti : ∀ N P, Antitone (fun K ↦ E N P K)) (hnn : ∀ N P K, 0 ≤ E N P K)
    (hE_K : ∀ N P, Tendsto (fun K ↦ E N P K) atTop (𝓝 (E_NP N P)))
    (hjoint : Tendsto (fun q : ℕ × ℕ × ℕ ↦ performanceFn g E q.1 q.2.1 q.2.2)
      (atTop ×ˢ atTop ×ˢ atTop) (𝓝 ℰ_inf)) :
    (∀ N P, Tendsto (fun K ↦ performanceFn g E N P K) atTop (𝓝 (g (E_NP N P)))) ∧
      Tendsto (fun p : ℕ × ℕ ↦ g (E_NP p.1 p.2)) (atTop ×ˢ atTop) (𝓝 ℰ_inf) := by
  have hinner := fun N P ↦ hg.tendsto_comp_of_antitone (hanti N P) (hnn N P) (hE_K N P)
  exact ⟨hinner, tendsto_iterated_of_joint_three (ℰ_NP := fun N P ↦ g (E_NP N P)) hjoint
    (Eventually.of_forall fun p ↦ hinner p.1 p.2)⟩

/-- Model-size limit interchange for `g (E_NP N P)` when `P ↦ E_NP N P` is antitone. -/
theorem performanceFn_limit_interchange_P {g : ℝ → ℝ} (hg : IsPerformanceLink g)
    {E_NP : ℕ → ℕ → ℝ} {E_N : ℕ → ℝ} {ℰ_inf : ℝ}
    (hanti : ∀ N, Antitone (fun P ↦ E_NP N P)) (hnn : ∀ N P, 0 ≤ E_NP N P)
    (hE_P : ∀ N, Tendsto (fun P ↦ E_NP N P) atTop (𝓝 (E_N N)))
    (hjoint : Tendsto (fun p : ℕ × ℕ ↦ g (E_NP p.1 p.2)) (atTop ×ˢ atTop) (𝓝 ℰ_inf)) :
    (∀ N, Tendsto (fun P ↦ g (E_NP N P)) atTop (𝓝 (g (E_N N)))) ∧
      Tendsto (fun N ↦ g (E_N N)) atTop (𝓝 ℰ_inf) := by
  have hinner := fun N ↦ hg.tendsto_comp_of_antitone (hanti N) (hnn N) (hE_P N)
  exact ⟨hinner, tendsto_iterated_of_joint_two (ℰ_N := fun N ↦ g (E_N N)) hjoint
    (Eventually.of_forall hinner)⟩

end PerformanceLink

/-! ### 4. Emergent Intelligence, Scaling Laws, Error Decomposition, and Limit Architecture -/

section EmergenceAndScaling

/-- Joint asymptotic limit `ℰ N P K → ℰ_inf` along `atTop ×ˢ atTop ×ˢ atTop`. -/
def HasEmergentIntelligence (ℰ : ℕ → ℕ → ℕ → ℝ) (ℰ_inf : ℝ) : Prop :=
  Tendsto (fun q : ℕ × ℕ × ℕ ↦ ℰ q.1 q.2.1 q.2.2) (atTop ×ˢ atTop ×ˢ atTop) (𝓝 ℰ_inf)
lemma hasEmergentIntelligence_def (ℰ : ℕ → ℕ → ℕ → ℝ) (ℰ_inf : ℝ) :
    HasEmergentIntelligence ℰ ℰ_inf =
      Tendsto (fun q : ℕ × ℕ × ℕ ↦ ℰ q.1 q.2.1 q.2.2) (atTop ×ˢ atTop ×ˢ atTop) (𝓝 ℰ_inf) := rfl
@[simp, grind =] theorem hasEmergentIntelligence_iff {ℰ : ℕ → ℕ → ℕ → ℝ} {ℰ_inf : ℝ} :
    HasEmergentIntelligence ℰ ℰ_inf ↔
      Tendsto (fun q : ℕ × ℕ × ℕ ↦ ℰ q.1 q.2.1 q.2.2) (atTop ×ˢ atTop ×ˢ atTop) (𝓝 ℰ_inf) :=
  Iff.rfl

/-- Existence of a joint emergent intelligence limit as `(N, P, K) → ∞`. -/
def DisplaysEmergentIntelligence (ℰ : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∃ ℰ_inf : ℝ, HasEmergentIntelligence ℰ ℰ_inf
lemma displaysEmergentIntelligence_def (ℰ : ℕ → ℕ → ℕ → ℝ) :
    DisplaysEmergentIntelligence ℰ = ∃ ℰ_inf : ℝ, HasEmergentIntelligence ℰ ℰ_inf := rfl
@[simp, grind =] theorem displaysEmergentIntelligence_iff {ℰ : ℕ → ℕ → ℕ → ℝ} :
    DisplaysEmergentIntelligence ℰ ↔ ∃ ℰ_inf : ℝ, HasEmergentIntelligence ℰ ℰ_inf := Iff.rfl
/-- Uniqueness of the emergent intelligence value `ℰ_inf`. -/
theorem HasEmergentIntelligence.unique {ℰ : ℕ → ℕ → ℕ → ℝ} {a b : ℝ}
    (ha : HasEmergentIntelligence ℰ a) (hb : HasEmergentIntelligence ℰ b) : a = b :=
  tendsto_nhds_unique ha hb

/-- Threshold characterization of `HasEmergentIntelligence`. -/
theorem hasEmergentIntelligence_iff_eps {ℰ : ℕ → ℕ → ℕ → ℝ} {ℰ_inf : ℝ} :
    HasEmergentIntelligence ℰ ℰ_inf ↔
      ∀ ε > 0, ∃ N₀ P₀ K₀ : ℕ, ∀ N ≥ N₀, ∀ P ≥ P₀, ∀ K ≥ K₀, |ℰ N P K - ℰ_inf| < ε := by
  rw [hasEmergentIntelligence_iff, Metric.tendsto_nhds]; constructor
  · intro h ε hε
    obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp (h ε hε)
    obtain ⟨B₁, hB₁, B₂, hB₂, hB₁₂⟩ := Filter.mem_prod_iff.mp hB
    obtain ⟨N₀, hN₀⟩ := Filter.mem_atTop_sets.mp hA
    obtain ⟨P₀, hP₀⟩ := Filter.mem_atTop_sets.mp hB₁
    obtain ⟨K₀, hK₀⟩ := Filter.mem_atTop_sets.mp hB₂
    refine ⟨N₀, P₀, K₀, fun N hN P hP K hK ↦ ?_⟩
    simpa [Real.dist_eq] using Set.mem_ofPred.mp
      (hAB (Set.mk_mem_prod (hN₀ N hN) (hB₁₂ (Set.mk_mem_prod (hP₀ P hP) (hK₀ K hK)))))
  · intro h ε hε
    obtain ⟨N₀, P₀, K₀, hNPK⟩ := h ε hε
    refine Filter.mem_prod_iff.mpr ⟨Ici N₀, Ici_mem_atTop N₀,
      Ici P₀ ×ˢ Ici K₀, Filter.prod_mem_prod (Ici_mem_atTop P₀) (Ici_mem_atTop K₀), ?_⟩
    rintro ⟨N, P, K⟩ ⟨hN, hP, hK⟩; simpa [Real.dist_eq] using hNPK N hN P hP K hK

/-- Set of performance values in the asymptotic tail `{N ≥ N₀, P ≥ P₀, K ≥ K₀}`. -/
def tailPerformanceSet (ℰ : ℕ → ℕ → ℕ → ℝ) (N₀ P₀ K₀ : ℕ) : Set ℝ :=
  (fun q : ℕ × ℕ × ℕ ↦ ℰ q.1 q.2.1 q.2.2) '' {q | N₀ ≤ q.1 ∧ P₀ ≤ q.2.1 ∧ K₀ ≤ q.2.2}

/-- Equivalence between `HasEmergentIntelligence ℰ ℰ_inf` and the tail infimum/supremum sandwich
$\mathcal{E}_\infty - \varepsilon \le \inf \mathcal{E} \le \sup \mathcal{E} \le
\mathcal{E}_\infty + \varepsilon$. -/
theorem hasEmergentIntelligence_iff_tail_sInf_sSup {ℰ : ℕ → ℕ → ℕ → ℝ} {ℰ_inf : ℝ} :
    HasEmergentIntelligence ℰ ℰ_inf ↔
      ∀ ε > 0, ∃ N₀ P₀ K₀ : ℕ,
        BddBelow (tailPerformanceSet ℰ N₀ P₀ K₀) ∧
        BddAbove (tailPerformanceSet ℰ N₀ P₀ K₀) ∧
        ℰ_inf - ε ≤ sInf (tailPerformanceSet ℰ N₀ P₀ K₀) ∧
        sInf (tailPerformanceSet ℰ N₀ P₀ K₀) ≤ sSup (tailPerformanceSet ℰ N₀ P₀ K₀) ∧
        sSup (tailPerformanceSet ℰ N₀ P₀ K₀) ≤ ℰ_inf + ε := by
  rw [hasEmergentIntelligence_iff_eps]; constructor
  · intro h ε hε
    obtain ⟨N₀, P₀, K₀, hbd⟩ := h ε hε
    let S := tailPerformanceSet ℰ N₀ P₀ K₀
    have hne : S.Nonempty := ⟨ℰ N₀ P₀ K₀, ⟨(N₀, P₀, K₀), ⟨le_rfl, le_rfl, le_rfl⟩, rfl⟩⟩
    have hlow : ∀ y ∈ S, ℰ_inf - ε ≤ y := by
      rintro _ ⟨⟨N, P, K⟩, ⟨hN, hP, hK⟩, rfl⟩; linarith [(abs_lt.mp (hbd N hN P hP K hK)).1]
    have hhigh : ∀ y ∈ S, y ≤ ℰ_inf + ε := by
      rintro _ ⟨⟨N, P, K⟩, ⟨hN, hP, hK⟩, rfl⟩; linarith [(abs_lt.mp (hbd N hN P hP K hK)).2]
    exact ⟨N₀, P₀, K₀, ⟨ℰ_inf - ε, hlow⟩, ⟨ℰ_inf + ε, hhigh⟩, le_csInf hne hlow,
      (csInf_le ⟨ℰ_inf - ε, hlow⟩ hne.some_mem).trans
        (le_csSup ⟨ℰ_inf + ε, hhigh⟩ hne.some_mem), csSup_le hne hhigh⟩
  · intro h ε hε
    obtain ⟨N₀, P₀, K₀, hbb, hba, hlo, _, hhi⟩ := h (ε / 2) (half_pos hε)
    refine ⟨N₀, P₀, K₀, fun N hN P hP K hK ↦ ?_⟩
    have hmem : ℰ N P K ∈ tailPerformanceSet ℰ N₀ P₀ K₀ := ⟨(N, P, K), ⟨hN, hP, hK⟩, rfl⟩
    exact abs_lt.mpr ⟨by linarith [hlo.trans (csInf_le hbb hmem)],
      by linarith [(le_csSup hba hmem).trans hhi]⟩

/-- Neural scaling law predicate combining `HasEmergentIntelligence ℰ ℰ_inf` with the global rate
bound `|ℰ N P K - ℰ_inf| ≤ δ N P K`. -/
def IsNeuralScalingLaw (ℰ : ℕ → ℕ → ℕ → ℝ) (ℰ_inf : ℝ) (δ : ℕ → ℕ → ℕ → ℝ) : Prop :=
  HasEmergentIntelligence ℰ ℰ_inf ∧ ∀ N P K, |ℰ N P K - ℰ_inf| ≤ δ N P K
lemma isNeuralScalingLaw_def (ℰ : ℕ → ℕ → ℕ → ℝ) (ℰ_inf : ℝ) (δ : ℕ → ℕ → ℕ → ℝ) :
    IsNeuralScalingLaw ℰ ℰ_inf δ =
      (HasEmergentIntelligence ℰ ℰ_inf ∧ ∀ N P K, |ℰ N P K - ℰ_inf| ≤ δ N P K) := rfl
@[simp, grind =] theorem isNeuralScalingLaw_iff {ℰ : ℕ → ℕ → ℕ → ℝ} {ℰ_inf : ℝ}
    {δ : ℕ → ℕ → ℕ → ℝ} : IsNeuralScalingLaw ℰ ℰ_inf δ ↔
      HasEmergentIntelligence ℰ ℰ_inf ∧ ∀ N P K, |ℰ N P K - ℰ_inf| ≤ δ N P K := Iff.rfl
/-- If `|ℰ N P K - ℰ_inf| ≤ δ N P K` and `δ → 0` jointly, then `IsNeuralScalingLaw ℰ ℰ_inf δ`. -/
theorem isNeuralScalingLaw_of_tendsto_zero {ℰ : ℕ → ℕ → ℕ → ℝ} {ℰ_inf : ℝ}
    {δ : ℕ → ℕ → ℕ → ℝ}
    (hδ : Tendsto (fun q : ℕ × ℕ × ℕ ↦ δ q.1 q.2.1 q.2.2) (atTop ×ˢ atTop ×ˢ atTop) (𝓝 0))
    (hbd : ∀ N P K, |ℰ N P K - ℰ_inf| ≤ δ N P K) : IsNeuralScalingLaw ℰ ℰ_inf δ := by
  refine ⟨?_, hbd⟩
  have habs : Tendsto (fun q : ℕ × ℕ × ℕ ↦ |ℰ q.1 q.2.1 q.2.2 - ℰ_inf|)
      (atTop ×ˢ atTop ×ˢ atTop) (𝓝 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _) (fun q ↦ hbd q.1 q.2.1 q.2.2) hδ
  rw [hasEmergentIntelligence_iff, ← tendsto_sub_nhds_zero_iff]
  simpa [Real.norm_eq_abs] using tendsto_zero_iff_norm_tendsto_zero.mpr habs
/-- Exponential scaling rate `A ^ P → 0` ($0 \le A < 1$) and $A^P = \exp(-P \log(1 / A))$. -/
theorem tendsto_exp_scaling_zero {A : ℝ} (hA₀ : 0 ≤ A) (hA₁ : A < 1) :
    Tendsto (fun P : ℕ ↦ A ^ P) atTop (𝓝 0) ∧
      (0 < A → ∀ P : ℕ, A ^ P = Real.exp (-(P : ℝ) * Real.log (1 / A))) := by
  refine ⟨tendsto_pow_atTop_nhds_zero_of_lt_one hA₀ hA₁, fun hpos P ↦ ?_⟩
  rw [one_div, Real.log_inv, mul_neg, neg_mul, neg_neg, mul_comm,
    ← Real.rpow_def_of_pos hpos, Real.rpow_natCast]
/-- Power-law scaling rate `(P : ℝ) ^ (-c) → 0` for $c > 0$. -/
theorem tendsto_power_scaling_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun P : ℕ ↦ (P : ℝ) ^ (-c)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop
/-- Single-factor rates `δ_N N + δ_P P + δ_K K` decaying to `0` yield `IsNeuralScalingLaw`. -/
theorem isNeuralScalingLaw_of_sum_rates {ℰ : ℕ → ℕ → ℕ → ℝ} {ℰ_inf : ℝ} {δ_N δ_P δ_K : ℕ → ℝ}
    (hN : Tendsto δ_N atTop (𝓝 0)) (hP : Tendsto δ_P atTop (𝓝 0)) (hK : Tendsto δ_K atTop (𝓝 0))
    (hbd : ∀ N P K, |ℰ N P K - ℰ_inf| ≤ δ_N N + δ_P P + δ_K K) :
    IsNeuralScalingLaw ℰ ℰ_inf (fun N P K ↦ δ_N N + δ_P P + δ_K K) := by
  refine isNeuralScalingLaw_of_tendsto_zero ?_ hbd
  have h1 : Tendsto (fun q : ℕ × ℕ × ℕ ↦ δ_N q.1) (atTop ×ˢ atTop ×ˢ atTop) (𝓝 0) :=
    hN.comp tendsto_fst
  have h2 : Tendsto (fun q : ℕ × ℕ × ℕ ↦ δ_P q.2.1) (atTop ×ˢ atTop ×ˢ atTop) (𝓝 0) :=
    hP.comp (tendsto_fst.comp tendsto_snd)
  have h3 : Tendsto (fun q : ℕ × ℕ × ℕ ↦ δ_K q.2.2) (atTop ×ˢ atTop ×ˢ atTop) (𝓝 0) :=
    hK.comp (tendsto_snd.comp tendsto_snd)
  simpa using (h1.add h2).add h3

/-- Optimization (weight) error $\mathcal{E}(N, P, K) - \mathcal{E}(N, P, \infty)$. -/
def weightError (ℰ : ℕ → ℕ → ℕ → ℝ) (ℰ_NP : ℕ → ℕ → ℝ) (N P K : ℕ) : ℝ := ℰ N P K - ℰ_NP N P
/-- Architecture error $\mathcal{E}(N, P, \infty) - \mathcal{E}(N, \infty, \infty)$. -/
def archError (ℰ_NP : ℕ → ℕ → ℝ) (ℰ_N : ℕ → ℝ) (N P : ℕ) : ℝ := ℰ_NP N P - ℰ_N N
/-- Sample error $\mathcal{E}(N, \infty, \infty) - \mathcal{E}(\infty, \infty, \infty)$. -/
def sampleError (ℰ_N : ℕ → ℝ) (ℰ_inf : ℝ) (N : ℕ) : ℝ := ℰ_N N - ℰ_inf
@[simp, grind =] theorem weightError_apply (ℰ : ℕ → ℕ → ℕ → ℝ) (ℰ_NP : ℕ → ℕ → ℝ) (N P K : ℕ) :
    weightError ℰ ℰ_NP N P K = ℰ N P K - ℰ_NP N P := rfl
@[simp, grind =] theorem archError_apply (ℰ_NP : ℕ → ℕ → ℝ) (ℰ_N : ℕ → ℝ) (N P : ℕ) :
    archError ℰ_NP ℰ_N N P = ℰ_NP N P - ℰ_N N := rfl
@[simp, grind =] theorem sampleError_apply (ℰ_N : ℕ → ℝ) (ℰ_inf : ℝ) (N : ℕ) :
    sampleError ℰ_N ℰ_inf N = ℰ_N N - ℰ_inf := rfl
/-- Exact telescoping error decomposition into weight, architecture, and sample errors. -/
theorem error_decomposition (ℰ : ℕ → ℕ → ℕ → ℝ) (ℰ_NP : ℕ → ℕ → ℝ) (ℰ_N : ℕ → ℝ)
    (ℰ_inf : ℝ) (N P K : ℕ) : ℰ N P K - ℰ_inf =
      weightError ℰ ℰ_NP N P K + archError ℰ_NP ℰ_N N P + sampleError ℰ_N ℰ_inf N := by
  simp only [weightError_apply, archError_apply, sampleError_apply]; ring
/-- Triangle inequality upper bound from the three-term error decomposition. -/
theorem abs_sub_le_error_decomposition (ℰ : ℕ → ℕ → ℕ → ℝ) (ℰ_NP : ℕ → ℕ → ℝ) (ℰ_N : ℕ → ℝ)
    (ℰ_inf : ℝ) (N P K : ℕ) : |ℰ N P K - ℰ_inf| ≤
      |weightError ℰ ℰ_NP N P K| + |archError ℰ_NP ℰ_N N P| + |sampleError ℰ_N ℰ_inf N| := by
  rw [error_decomposition ℰ ℰ_NP ℰ_N ℰ_inf N P K]
  exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
/-- Vanishing weight, architecture, and sample errors imply `HasEmergentIntelligence`. -/
theorem hasEmergentIntelligence_of_error_tendsto_zero {ℰ : ℕ → ℕ → ℕ → ℝ}
    {ℰ_NP : ℕ → ℕ → ℝ} {ℰ_N : ℕ → ℝ} {ℰ_inf : ℝ}
    (hw : Tendsto (fun q : ℕ × ℕ × ℕ ↦ weightError ℰ ℰ_NP q.1 q.2.1 q.2.2)
      (atTop ×ˢ atTop ×ˢ atTop) (𝓝 0))
    (ha : Tendsto (fun p : ℕ × ℕ ↦ archError ℰ_NP ℰ_N p.1 p.2) (atTop ×ˢ atTop) (𝓝 0))
    (hs : Tendsto (sampleError ℰ_N ℰ_inf) atTop (𝓝 0)) :
    HasEmergentIntelligence ℰ ℰ_inf := by
  rw [hasEmergentIntelligence_iff, ← tendsto_sub_nhds_zero_iff]
  have ha' : Tendsto (fun q : ℕ × ℕ × ℕ ↦ archError ℰ_NP ℰ_N q.1 q.2.1)
      (atTop ×ˢ atTop ×ˢ atTop) (𝓝 0) :=
    ha.comp (tendsto_fst.prodMk (tendsto_fst.comp tendsto_snd))
  have hs' : Tendsto (fun q : ℕ × ℕ × ℕ ↦ sampleError ℰ_N ℰ_inf q.1)
      (atTop ×ˢ atTop ×ˢ atTop) (𝓝 0) := hs.comp tendsto_fst
  have hsum := (hw.add ha').add hs'
  simp only [add_zero] at hsum
  exact hsum.congr fun q ↦ (error_decomposition ℰ ℰ_NP ℰ_N ℰ_inf q.1 q.2.1 q.2.2).symm

/-- Existence of a limit architecture $f^* = \lim_{L \to \infty} (\prod_{i=1}^L T_i) f_0$. -/
def HasLimitArchitecture {X : Type*} [TopologicalSpace X] (T : ℕ → X → X) (f₀ f_star : X) :
    Prop := Tendsto (fun L ↦ archIterate T L f₀) atTop (𝓝 f_star)
lemma hasLimitArchitecture_def {X : Type*} [TopologicalSpace X] (T : ℕ → X → X) (f₀ f_star : X) :
    HasLimitArchitecture T f₀ f_star = Tendsto (fun L ↦ archIterate T L f₀) atTop (𝓝 f_star) :=
  rfl
@[simp, grind =] theorem hasLimitArchitecture_iff {X : Type*} [TopologicalSpace X] {T : ℕ → X → X}
    {f₀ f_star : X} : HasLimitArchitecture T f₀ f_star ↔
      Tendsto (fun L ↦ archIterate T L f₀) atTop (𝓝 f_star) := Iff.rfl
/-- Pointwise convergence of $\prod_{i=1}^L T_i$ on $D \subseteq X$ to $T^* : X \to X$. -/
def HasLimitOperator {X : Type*} [TopologicalSpace X] (D : Set X) (T : ℕ → X → X)
    (T_star : X → X) : Prop := ∀ x ∈ D, HasLimitArchitecture T x (T_star x)
lemma hasLimitOperator_def {X : Type*} [TopologicalSpace X] (D : Set X) (T : ℕ → X → X)
    (T_star : X → X) : HasLimitOperator D T T_star = ∀ x ∈ D, HasLimitArchitecture T x (T_star x) :=
  rfl
@[simp, grind =] theorem hasLimitOperator_iff {X : Type*} [TopologicalSpace X] {D : Set X}
    {T : ℕ → X → X} {T_star : X → X} :
    HasLimitOperator D T T_star ↔ ∀ x ∈ D, HasLimitArchitecture T x (T_star x) := Iff.rfl
/-- Uniqueness of the limit architecture in a Hausdorff space. -/
theorem HasLimitArchitecture.unique {X : Type*} [TopologicalSpace X] [T2Space X]
    {T : ℕ → X → X} {f₀ a b : X}
    (ha : HasLimitArchitecture T f₀ a) (hb : HasLimitArchitecture T f₀ b) : a = b :=
  tendsto_nhds_unique ha hb
/-- A closed invariant subset `D` contains every limit architecture starting in `D`. -/
theorem HasLimitArchitecture.mem_of_isClosed {X : Type*} [TopologicalSpace X] {D : Set X}
    (hD : IsClosed D) {T : ℕ → X → X} (hmaps : ∀ i, MapsTo (T i) D D) {f₀ f_star : X}
    (hf₀ : f₀ ∈ D) (hlim : HasLimitArchitecture T f₀ f_star) : f_star ∈ D :=
  hD.mem_of_tendsto hlim (Eventually.of_forall (archIterate_mem_of_mapsTo hmaps hf₀))
/-- Any operator `S` occurring infinitely often in `T` and continuous at `f_star` fixes `f_star`. -/
theorem HasLimitArchitecture.fixedPt_of_frequently_eq {X : Type*} [TopologicalSpace X]
    [T2Space X] {T : ℕ → X → X} {S : X → X} {f₀ f_star : X}
    (hlim : HasLimitArchitecture T f₀ f_star) (hfreq : ∃ᶠ L in atTop, T L = S)
    (hcont : ContinuousAt S f_star) : S f_star = f_star := by
  have : Filter.NeBot (atTop ⊓ 𝓟 {L | T L = S}) := Filter.frequently_iff_neBot.mp hfreq
  have h1 := ((tendsto_add_atTop_iff_nat 1).mpr hlim).mono_left
    (inf_le_left : atTop ⊓ 𝓟 {L | T L = S} ≤ atTop)
  have h2 := (hcont.tendsto.comp hlim).mono_left
    (inf_le_left : atTop ⊓ 𝓟 {L | T L = S} ≤ atTop)
  have heq : (fun L ↦ S (archIterate T L f₀)) =ᶠ[atTop ⊓ 𝓟 {L | T L = S}]
      (fun L ↦ archIterate T (L + 1) f₀) :=
    Filter.mem_inf_of_right fun L (hL : T L = S) ↦ by simp [hL]
  exact tendsto_nhds_unique h2 (h1.congr' heq.symm)
/-- For constant continuous blocks `T i = S`, the limit architecture is a fixed point of `S`. -/
theorem HasLimitArchitecture.fixedPt_of_const {X : Type*} [TopologicalSpace X] [T2Space X]
    {S : X → X} {f₀ f_star : X} (hlim : HasLimitArchitecture (fun _ ↦ S) f₀ f_star)
    (hcont : ContinuousAt S f_star) : S f_star = f_star :=
  hlim.fixedPt_of_frequently_eq (Eventually.of_forall fun _ ↦ rfl).frequently hcont
/-- Fixed-point extraction when `T i → S` uniformly on a closed `T`-invariant set `D`. -/
theorem HasLimitArchitecture.fixedPt_of_tendstoUniformlyOn {X : Type*} [MetricSpace X]
    {D : Set X} (hD : IsClosed D) {T : ℕ → X → X} (hmaps : ∀ i, MapsTo (T i) D D)
    {S : X → X} {f₀ f_star : X} (hf₀ : f₀ ∈ D) (hlim : HasLimitArchitecture T f₀ f_star)
    (hunif : TendstoUniformlyOn T S atTop D) (hcont : ContinuousWithinAt S D f_star) :
    f_star ∈ D ∧ S f_star = f_star := by
  have hmem_all : ∀ L, archIterate T L f₀ ∈ D := archIterate_mem_of_mapsTo hmaps hf₀
  refine ⟨hlim.mem_of_isClosed hD hmaps hf₀, ?_⟩
  have hS_lim : Tendsto (fun L ↦ S (archIterate T L f₀)) atTop (𝓝 (S f_star)) :=
    hcont.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hmem_all⟩)
  have hT_lim : Tendsto (fun L ↦ T L (archIterate T L f₀)) atTop (𝓝 (S f_star)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif) (ε / 2) (half_pos hε),
      Metric.tendsto_nhds.mp hS_lim (ε / 2) (half_pos hε)] with L hL₁ hL₂
    calc dist (T L (archIterate T L f₀)) (S f_star)
        ≤ dist (T L (archIterate T L f₀)) (S (archIterate T L f₀)) +
            dist (S (archIterate T L f₀)) (S f_star) := dist_triangle ..
      _ < ε / 2 + ε / 2 := by rw [dist_comm]; exact add_lt_add (hL₁ _ (hmem_all L)) hL₂
      _ = ε := add_halves ε
  exact tendsto_nhds_unique hT_lim ((tendsto_add_atTop_iff_nat 1).mpr hlim)

end EmergenceAndScaling

/-! ### 5. Empirical Sample $L^\infty$ Covering Numbers -/

section EmpiricalCoveringNumber

/-- Internal empirical `ε`-net `C ⊆ ℱ` for `ℱ ⊆ (𝒳 → Y)` on sample `x : Fin N → 𝒳`. -/
def IsEmpiricalNet {𝒳 Y : Type*} [SeminormedAddCommGroup Y] (ℱ : Set (𝒳 → Y)) (ε : ℝ)
    {N : ℕ} (x : Fin N → 𝒳) (C : Finset (𝒳 → Y)) : Prop :=
  (C : Set (𝒳 → Y)) ⊆ ℱ ∧ ∀ f ∈ ℱ, ∃ g ∈ C, ∀ i : Fin N, ‖f (x i) - g (x i)‖ ≤ ε
/-- External empirical `ε`-net `C : Finset (𝒳 → Y)` for `ℱ ⊆ (𝒳 → Y)` on sample `x`. -/
def IsExternalEmpiricalNet {𝒳 Y : Type*} [SeminormedAddCommGroup Y] (ℱ : Set (𝒳 → Y)) (ε : ℝ)
    {N : ℕ} (x : Fin N → 𝒳) (C : Finset (𝒳 → Y)) : Prop :=
  ∀ f ∈ ℱ, ∃ g ∈ C, ∀ i : Fin N, ‖f (x i) - g (x i)‖ ≤ ε
@[simp] theorem isEmpiricalNet_iff {𝒳 Y : Type*} [SeminormedAddCommGroup Y] {ℱ : Set (𝒳 → Y)}
    {ε : ℝ} {N : ℕ} {x : Fin N → 𝒳} {C : Finset (𝒳 → Y)} : IsEmpiricalNet ℱ ε x C ↔
      (C : Set (𝒳 → Y)) ⊆ ℱ ∧ ∀ f ∈ ℱ, ∃ g ∈ C, ∀ i : Fin N, ‖f (x i) - g (x i)‖ ≤ ε := Iff.rfl
@[simp] theorem isExternalEmpiricalNet_iff {𝒳 Y : Type*} [SeminormedAddCommGroup Y]
    {ℱ : Set (𝒳 → Y)} {ε : ℝ} {N : ℕ} {x : Fin N → 𝒳} {C : Finset (𝒳 → Y)} :
    IsExternalEmpiricalNet ℱ ε x C ↔ ∀ f ∈ ℱ, ∃ g ∈ C, ∀ i : Fin N, ‖f (x i) - g (x i)‖ ≤ ε :=
  Iff.rfl
/-- Every internal empirical `ε`-net is an external empirical `ε`-net. -/
theorem IsEmpiricalNet.toExternal {𝒳 Y : Type*} [SeminormedAddCommGroup Y] {ℱ : Set (𝒳 → Y)}
    {ε : ℝ} {N : ℕ} {x : Fin N → 𝒳} {C : Finset (𝒳 → Y)} (h : IsEmpiricalNet ℱ ε x C) :
    IsExternalEmpiricalNet ℱ ε x C := h.2

/-- Internal empirical $L^\infty$ covering number $\mathcal{N}_\infty(\mathcal{F}; \varepsilon; x;
\|\cdot\|) \in \mathbb{N}_\infty$. -/
def empiricalCoveringNumber {𝒳 Y : Type*} [SeminormedAddCommGroup Y] (ℱ : Set (𝒳 → Y)) (ε : ℝ)
    {N : ℕ} (x : Fin N → 𝒳) : ℕ∞ :=
  ⨅ (C : Finset (𝒳 → Y)) (_ : IsEmpiricalNet ℱ ε x C), (C.card : ℕ∞)
/-- External empirical $L^\infty$ covering number on sample `x : Fin N → 𝒳`. -/
def externalEmpiricalCoveringNumber {𝒳 Y : Type*} [SeminormedAddCommGroup Y] (ℱ : Set (𝒳 → Y))
    (ε : ℝ) {N : ℕ} (x : Fin N → 𝒳) : ℕ∞ :=
  ⨅ (C : Finset (𝒳 → Y)) (_ : IsExternalEmpiricalNet ℱ ε x C), (C.card : ℕ∞)
/-- Worst-case internal empirical $L^\infty$ covering number over all $N$-samples. -/
def uniformEmpiricalCoveringNumber {𝒳 Y : Type*} [SeminormedAddCommGroup Y] (ℱ : Set (𝒳 → Y))
    (ε : ℝ) (N : ℕ) : ℕ∞ := ⨆ x : Fin N → 𝒳, empiricalCoveringNumber ℱ ε x
/-- Worst-case external empirical $L^\infty$ covering number over all $N$-samples. -/
def uniformExternalEmpiricalCoveringNumber {𝒳 Y : Type*} [SeminormedAddCommGroup Y]
    (ℱ : Set (𝒳 → Y)) (ε : ℝ) (N : ℕ) : ℕ∞ :=
  ⨆ x : Fin N → 𝒳, externalEmpiricalCoveringNumber ℱ ε x
lemma empiricalCoveringNumber_def {𝒳 Y : Type*} [SeminormedAddCommGroup Y] (ℱ : Set (𝒳 → Y))
    (ε : ℝ) {N : ℕ} (x : Fin N → 𝒳) : empiricalCoveringNumber ℱ ε x =
      ⨅ (C : Finset (𝒳 → Y)) (_ : IsEmpiricalNet ℱ ε x C), (C.card : ℕ∞) := rfl
lemma externalEmpiricalCoveringNumber_def {𝒳 Y : Type*} [SeminormedAddCommGroup Y]
    (ℱ : Set (𝒳 → Y)) (ε : ℝ) {N : ℕ} (x : Fin N → 𝒳) : externalEmpiricalCoveringNumber ℱ ε x =
      ⨅ (C : Finset (𝒳 → Y)) (_ : IsExternalEmpiricalNet ℱ ε x C), (C.card : ℕ∞) := rfl
lemma uniformEmpiricalCoveringNumber_def {𝒳 Y : Type*} [SeminormedAddCommGroup Y]
    (ℱ : Set (𝒳 → Y)) (ε : ℝ) (N : ℕ) :
    uniformEmpiricalCoveringNumber ℱ ε N = ⨆ x : Fin N → 𝒳, empiricalCoveringNumber ℱ ε x := rfl
@[simp] theorem empiricalCoveringNumber_empty {𝒳 Y : Type*} [SeminormedAddCommGroup Y] (ε : ℝ)
    {N : ℕ} (x : Fin N → 𝒳) : empiricalCoveringNumber (∅ : Set (𝒳 → Y)) ε x = 0 :=
  le_antisymm
    ((iInf₂_le (∅ : Finset (𝒳 → Y)) ⟨by simp, fun _ hf ↦ False.elim hf⟩).trans (by simp))
    (OrderBot.bot_le _)
@[simp] theorem externalEmpiricalCoveringNumber_empty {𝒳 Y : Type*} [SeminormedAddCommGroup Y]
    (ε : ℝ) {N : ℕ} (x : Fin N → 𝒳) : externalEmpiricalCoveringNumber (∅ : Set (𝒳 → Y)) ε x = 0 :=
  le_antisymm ((iInf₂_le (∅ : Finset (𝒳 → Y)) fun _ hf ↦ False.elim hf).trans (by simp))
    (OrderBot.bot_le _)
@[simp] theorem empiricalCoveringNumber_singleton {𝒳 Y : Type*} [SeminormedAddCommGroup Y]
    (f : 𝒳 → Y) {ε : ℝ} (hε : 0 ≤ ε) {N : ℕ} (x : Fin N → 𝒳) :
    empiricalCoveringNumber ({f} : Set (𝒳 → Y)) ε x = 1 := by
  refine le_antisymm ?_ (le_iInf₂ fun C hC ↦ ?_)
  · refine (iInf₂_le ({f} : Finset (𝒳 → Y)) ⟨by simp, fun g hg ↦ ?_⟩).trans (by simp)
    rw [mem_singleton_iff.mp hg]; exact ⟨f, Finset.mem_singleton_self _, fun _ ↦ by simpa using hε⟩
  · obtain ⟨g, hg, _⟩ := hC.2 f (mem_singleton f); exact_mod_cast Finset.card_pos.mpr ⟨g, hg⟩
/-- Antitonicity of `empiricalCoveringNumber` in `ε`. -/
theorem empiricalCoveringNumber_anti {𝒳 Y : Type*} [SeminormedAddCommGroup Y] (ℱ : Set (𝒳 → Y))
    {ε₁ ε₂ : ℝ} (hle : ε₁ ≤ ε₂) {N : ℕ} (x : Fin N → 𝒳) :
    empiricalCoveringNumber ℱ ε₂ x ≤ empiricalCoveringNumber ℱ ε₁ x :=
  le_iInf₂ fun C ⟨hsub, hcov⟩ ↦ iInf₂_le C
    ⟨hsub, fun f hf ↦ let ⟨g, hg, hd⟩ := hcov f hf; ⟨g, hg, fun i ↦ (hd i).trans hle⟩⟩
/-- Antitonicity of `externalEmpiricalCoveringNumber` in `ε`. -/
theorem externalEmpiricalCoveringNumber_anti {𝒳 Y : Type*} [SeminormedAddCommGroup Y]
    (ℱ : Set (𝒳 → Y)) {ε₁ ε₂ : ℝ} (hle : ε₁ ≤ ε₂) {N : ℕ} (x : Fin N → 𝒳) :
    externalEmpiricalCoveringNumber ℱ ε₂ x ≤ externalEmpiricalCoveringNumber ℱ ε₁ x :=
  le_iInf₂ fun C hcov ↦ iInf₂_le C fun f hf ↦
    let ⟨g, hg, hd⟩ := hcov f hf; ⟨g, hg, fun i ↦ (hd i).trans hle⟩
/-- Monotonicity of `externalEmpiricalCoveringNumber` under set inclusion. -/
theorem externalEmpiricalCoveringNumber_mono_set {𝒳 Y : Type*} [SeminormedAddCommGroup Y]
    {ℱ 𝒢 : Set (𝒳 → Y)} (hsub : ℱ ⊆ 𝒢) (ε : ℝ) {N : ℕ} (x : Fin N → 𝒳) :
    externalEmpiricalCoveringNumber ℱ ε x ≤ externalEmpiricalCoveringNumber 𝒢 ε x :=
  le_iInf₂ fun C hcov ↦ iInf₂_le C fun f hf ↦ hcov f (hsub hf)
/-- External empirical covering number is bounded above by the internal covering number. -/
theorem externalEmpiricalCoveringNumber_le_empiricalCoveringNumber {𝒳 Y : Type*}
    [SeminormedAddCommGroup Y] (ℱ : Set (𝒳 → Y)) (ε : ℝ) {N : ℕ} (x : Fin N → 𝒳) :
    externalEmpiricalCoveringNumber ℱ ε x ≤ empiricalCoveringNumber ℱ ε x :=
  le_iInf₂ fun C hC ↦ iInf₂_le C hC.toExternal
/-- Factor-$2$ comparison: internal `(2 * ε)`-covering number is at most external `ε`-covering
number. -/
theorem empiricalCoveringNumber_two_mul_le_externalEmpiricalCoveringNumber {𝒳 Y : Type*}
    [SeminormedAddCommGroup Y] (ℱ : Set (𝒳 → Y)) (ε : ℝ) {N : ℕ} (x : Fin N → 𝒳) :
    empiricalCoveringNumber ℱ (2 * ε) x ≤ externalEmpiricalCoveringNumber ℱ ε x := by
  classical
  refine le_iInf₂ fun C hC ↦ ?_
  let P : (𝒳 → Y) → Prop := fun g ↦ ∃ f ∈ ℱ, ∀ i : Fin N, ‖f (x i) - g (x i)‖ ≤ ε
  let C' : Finset (𝒳 → Y) :=
    (C.attach.filter fun g ↦ P g.1).image fun g ↦ if hg : P g.1 then hg.choose else g.1
  have hsub : (C' : Set (𝒳 → Y)) ⊆ ℱ := fun h hh ↦ by
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hh
    have hPg : P g.1 := (Finset.mem_filter.mp hg).2; simpa [hPg] using hPg.choose_spec.1
  have hcov : ∀ f ∈ ℱ, ∃ h ∈ C', ∀ i : Fin N, ‖f (x i) - h (x i)‖ ≤ 2 * ε := fun f hf ↦ by
    obtain ⟨g, hgC, hfg⟩ := hC f hf
    have hPg : P g := ⟨f, hf, hfg⟩
    refine ⟨if hg : P g then hg.choose else g, Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨Finset.mem_attach C ⟨g, hgC⟩, hPg⟩), fun i ↦ ?_⟩
    simp only [hPg, ↓reduceDIte]
    calc ‖f (x i) - hPg.choose (x i)‖
        = ‖(f (x i) - g (x i)) - (hPg.choose (x i) - g (x i))‖ := by abel_nf
      _ ≤ ‖f (x i) - g (x i)‖ + ‖hPg.choose (x i) - g (x i)‖ := norm_sub_le ..
      _ ≤ ε + ε := add_le_add (hfg i) (hPg.choose_spec.2 i)
      _ = 2 * ε := by ring
  exact (iInf₂_le C' ⟨hsub, hcov⟩).trans
    (mod_cast Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp)))
/-- Worst-case factor-$2$ comparison between uniform internal and external covering numbers. -/
theorem uniformEmpiricalCoveringNumber_two_mul_le_uniformExternal {𝒳 Y : Type*}
    [SeminormedAddCommGroup Y] (ℱ : Set (𝒳 → Y)) (ε : ℝ) (N : ℕ) :
    uniformEmpiricalCoveringNumber ℱ (2 * ε) N ≤ uniformExternalEmpiricalCoveringNumber ℱ ε N :=
  iSup_mono fun x ↦ empiricalCoveringNumber_two_mul_le_externalEmpiricalCoveringNumber ℱ ε x
/-- Agreement of real-valued `externalEmpiricalCoveringNumber` with
`ProbabilityTheory.supCoveringNumber (range x)`. -/
theorem externalEmpiricalCoveringNumber_real_eq_supCoveringNumber {𝒳 : Type*}
    (ℱ : Set (𝒳 → ℝ)) (ε : ℝ) {N : ℕ} (x : Fin N → 𝒳) :
    externalEmpiricalCoveringNumber ℱ ε x =
      ProbabilityTheory.supCoveringNumber (range x) ε ℱ := by
  have heq : ∀ C : Finset (𝒳 → ℝ),
      IsExternalEmpiricalNet ℱ ε x C ↔ ProbabilityTheory.IsSupNet (range x) ε ℱ C := fun C ↦ by
    simp [isExternalEmpiricalNet_iff, ProbabilityTheory.isSupNet_iff, Real.norm_eq_abs]
  simp_rw [externalEmpiricalCoveringNumber_def, ProbabilityTheory.supCoveringNumber_def, heq]
/-- `ProbabilityTheory.supCoveringNumber (range x) ε ℱ` is bounded by `empiricalCoveringNumber`. -/
theorem supCoveringNumber_range_le_empiricalCoveringNumber {𝒳 : Type*}
    (ℱ : Set (𝒳 → ℝ)) (ε : ℝ) {N : ℕ} (x : Fin N → 𝒳) :
    ProbabilityTheory.supCoveringNumber (range x) ε ℱ ≤ empiricalCoveringNumber ℱ ε x :=
  externalEmpiricalCoveringNumber_real_eq_supCoveringNumber ℱ ε x ▸
    externalEmpiricalCoveringNumber_le_empiricalCoveringNumber ℱ ε x

end EmpiricalCoveringNumber

/-! ### 6. Token Matrices and Canonical Neural Functional Blocks -/

section NeuralFunctionalBlocks

/-- Real $N \times d$ token-embedding space with Frobenius ($L^2$) Hilbert norm. -/
abbrev TokenMatrix (N d : ℕ) : Type := WithLp 2 (Fin N → EuclideanSpace ℝ (Fin d))
/-- Frobenius norm-squared identity on `TokenMatrix N d` as sum of squared row norms. -/
@[simp] theorem tokenMatrix_norm_sq {N d : ℕ} (X : TokenMatrix N d) :
    ‖X‖ ^ 2 = ∑ i : Fin N, ‖X.ofLp i‖ ^ 2 :=
  @PiLp.norm_sq_eq_of_L2 (Fin N) _ (fun _ ↦ EuclideanSpace ℝ (Fin d)) _ X
/-- Entrywise Frobenius norm-squared identity $\sum_{i=1}^N \sum_{j=1}^d X_{i,j}^2$. -/
theorem tokenMatrix_norm_sq_entries {N d : ℕ} (X : TokenMatrix N d) :
    ‖X‖ ^ 2 = ∑ i : Fin N, ∑ j : Fin d, (X.ofLp i j) ^ 2 := by
  rw [tokenMatrix_norm_sq]; exact Finset.sum_congr rfl fun i _ ↦ euclideanSpace_norm_sq (X.ofLp i)

/-- Conversion from `TokenMatrix N d` to `Matrix (Fin N) (Fin d) ℝ`. -/
def tokenMatrixToMatrix {N d : ℕ} (X : TokenMatrix N d) : Matrix (Fin N) (Fin d) ℝ :=
  Matrix.of fun i j ↦ X.ofLp i j
/-- Conversion from `Matrix (Fin N) (Fin d) ℝ` to `TokenMatrix N d`. -/
def matrixToTokenMatrix {N d : ℕ} (M : Matrix (Fin N) (Fin d) ℝ) : TokenMatrix N d :=
  WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ M i j
@[simp, grind =] theorem tokenMatrixToMatrix_apply {N d : ℕ} (X : TokenMatrix N d) (i : Fin N)
    (j : Fin d) : tokenMatrixToMatrix X i j = X.ofLp i j := rfl
@[simp, grind =] theorem matrixToTokenMatrix_ofLp_apply {N d : ℕ} (M : Matrix (Fin N) (Fin d) ℝ)
    (i : Fin N) (j : Fin d) : (matrixToTokenMatrix M).ofLp i j = M i j := rfl
@[simp] theorem matrixToTokenMatrix_tokenMatrixToMatrix {N d : ℕ} (X : TokenMatrix N d) :
    matrixToTokenMatrix (tokenMatrixToMatrix X) = X := rfl
@[simp] theorem tokenMatrixToMatrix_matrixToTokenMatrix {N d : ℕ} (M : Matrix (Fin N) (Fin d) ℝ) :
    tokenMatrixToMatrix (matrixToTokenMatrix M) = M := rfl

/-- Linear functional block $x \mapsto W x$ mapping $\mathbb{R}^d \to \mathbb{R}^m$. -/
def linearBlock {d m : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (W.mulVec x.ofLp)
lemma linearBlock_def {d m : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    linearBlock W x = WithLp.toLp 2 (W.mulVec x.ofLp) := rfl
@[simp, grind =] theorem linearBlock_ofLp {d m : ℕ} (W : Matrix (Fin m) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : (linearBlock W x).ofLp = W.mulVec x.ofLp := rfl
@[simp] theorem linearBlock_zero_right {d m : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) :
    linearBlock W 0 = 0 := by ext i; simp [linearBlock_def]
@[simp] theorem linearBlock_zero_left {d m : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    linearBlock (0 : Matrix (Fin m) (Fin d) ℝ) x = 0 := by ext i; simp [linearBlock_def]
@[simp] theorem linearBlock_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    linearBlock (1 : Matrix (Fin d) (Fin d) ℝ) x = x := by ext i; simp [linearBlock_def]
@[simp] theorem linearBlock_comp {d m k : ℕ} (W₂ : Matrix (Fin k) (Fin m) ℝ)
    (W₁ : Matrix (Fin m) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    linearBlock W₂ (linearBlock W₁ x) = linearBlock (W₂ * W₁) x := by
  ext i; simp [linearBlock_def, Matrix.mulVec_mulVec]

/-- Coordinatewise activation operator $(\sigma(x_1), \dots, \sigma(x_n))^\top$. -/
def elemAct {n : ℕ} (σ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ σ (x.ofLp i)
lemma elemAct_def {n : ℕ} (σ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    elemAct σ x = WithLp.toLp 2 fun i ↦ σ (x.ofLp i) := rfl
@[simp, grind =] theorem elemAct_ofLp_apply {n : ℕ} (σ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : (elemAct σ x).ofLp i = σ (x.ofLp i) := rfl
/-- Coordinatewise lifting preserves the Lipschitz constant `K` on `EuclideanSpace ℝ (Fin n)`. -/
theorem lipschitzWith_elemAct {n : ℕ} {σ : ℝ → ℝ} {K : ℝ≥0} (hσ : LipschitzWith K σ) :
    LipschitzWith K (elemAct (n := n) σ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← abs_of_nonneg (norm_nonneg (elemAct σ x - elemAct σ y)),
    ← abs_of_nonneg (mul_nonneg K.coe_nonneg (norm_nonneg _))]
  refine sq_le_sq.mp ?_
  rw [euclideanSpace_norm_sq, mul_pow, euclideanSpace_norm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi : |σ (x.ofLp i) - σ (y.ofLp i)| ≤ (K : ℝ) * |x.ofLp i - y.ofLp i| := by
    simpa [Real.dist_eq] using hσ.dist_le_mul (x.ofLp i) (y.ofLp i)
  calc ((elemAct σ x - elemAct σ y).ofLp i) ^ 2
      = |σ (x.ofLp i) - σ (y.ofLp i)| ^ 2 := (sq_abs _).symm
    _ ≤ ((K : ℝ) * |x.ofLp i - y.ofLp i|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hi 2
    _ = (K : ℝ) ^ 2 * ((x - y).ofLp i) ^ 2 := by rw [mul_pow, sq_abs]; rfl

/-- Rectified linear unit activation $\mathrm{ReLU}(t) = \max(0, t)$. -/
def relu (t : ℝ) : ℝ := max 0 t
lemma relu_def (t : ℝ) : relu t = max 0 t := rfl
@[simp, grind =] theorem relu_zero : relu 0 = 0 := max_self 0
theorem relu_nonneg (t : ℝ) : 0 ≤ relu t := le_max_left 0 t
theorem relu_of_nonneg {t : ℝ} (ht : 0 ≤ t) : relu t = t := max_eq_right ht
theorem relu_of_nonpos {t : ℝ} (ht : t ≤ 0) : relu t = 0 := max_eq_left ht
/-- `relu` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_one_relu : LipschitzWith 1 relu :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [relu, Real.dist_eq, NNReal.coe_one, one_mul]
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
      simp only [max_eq_right, max_eq_left, hx, hy, sub_zero, zero_sub, abs_neg]
    · exact le_rfl
    · rw [abs_of_nonneg hx, abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]; linarith
    · rw [abs_of_nonneg hy, abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]; linarith
    · simp

/-- Two-layer MLP block $x \mapsto W_2(\sigma(W_1 x))$ from $\mathbb{R}^d$ to $\mathbb{R}^{n_2}$. -/
def mlpBlock {d n₁ n₂ : ℕ} (σ : ℝ → ℝ) (W₁ : Matrix (Fin n₁) (Fin d) ℝ)
    (W₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin n₂) := linearBlock W₂ (elemAct σ (linearBlock W₁ x))
lemma mlpBlock_def {d n₁ n₂ : ℕ} (σ : ℝ → ℝ) (W₁ : Matrix (Fin n₁) (Fin d) ℝ)
    (W₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    mlpBlock σ W₁ W₂ x = linearBlock W₂ (elemAct σ (linearBlock W₁ x)) := rfl
@[simp, grind =] theorem mlpBlock_apply {d n₁ n₂ : ℕ} (σ : ℝ → ℝ) (W₁ : Matrix (Fin n₁) (Fin d) ℝ)
    (W₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    mlpBlock σ W₁ W₂ x = linearBlock W₂ (elemAct σ (linearBlock W₁ x)) := rfl

/-- Depth-`L` MLP $W_{L-1}(\sigma(\cdots \sigma(W_0 x)\cdots))$ across widths $d : \mathbb{N} \to
\mathbb{N}$. -/
def deepMlpBlock (d : ℕ → ℕ) (σ : ℝ → ℝ)
    (W : ∀ k, Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ) :
    ∀ L, EuclideanSpace ℝ (Fin (d 0)) → EuclideanSpace ℝ (Fin (d L))
  | 0, x => x
  | 1, x => linearBlock (W 0) x
  | L + 2, x => linearBlock (W (L + 1)) (elemAct σ (deepMlpBlock d σ W (L + 1) x))
@[simp, grind =] theorem deepMlpBlock_zero (d : ℕ → ℕ) (σ : ℝ → ℝ)
    (W : ∀ k, Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ) (x : EuclideanSpace ℝ (Fin (d 0))) :
    deepMlpBlock d σ W 0 x = x := rfl
@[simp, grind =] theorem deepMlpBlock_one (d : ℕ → ℕ) (σ : ℝ → ℝ)
    (W : ∀ k, Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ) (x : EuclideanSpace ℝ (Fin (d 0))) :
    deepMlpBlock d σ W 1 x = linearBlock (W 0) x := rfl
@[simp, grind =] theorem deepMlpBlock_succ_succ (d : ℕ → ℕ) (σ : ℝ → ℝ)
    (W : ∀ k, Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ) (L : ℕ)
    (x : EuclideanSpace ℝ (Fin (d 0))) : deepMlpBlock d σ W (L + 2) x =
      linearBlock (W (L + 1)) (elemAct σ (deepMlpBlock d σ W (L + 1) x)) := rfl
theorem deepMlpBlock_two_eq_mlpBlock (d : ℕ → ℕ) (σ : ℝ → ℝ)
    (W : ∀ k, Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ) (x : EuclideanSpace ℝ (Fin (d 0))) :
    deepMlpBlock d σ W 2 x = mlpBlock σ (W 0) (W 1) x := rfl

/-- Softmax probability vector $\mathrm{softmax}(z)_j = e^{z_j} / \sum_{k=1}^N e^{z_k}$. -/
def softmaxVec {N : ℕ} (z : Fin N → ℝ) : Fin N → ℝ :=
  fun j ↦ Real.exp (z j) / ∑ k : Fin N, Real.exp (z k)
lemma softmaxVec_def {N : ℕ} (z : Fin N → ℝ) :
    softmaxVec z = fun j ↦ Real.exp (z j) / ∑ k : Fin N, Real.exp (z k) := rfl
@[grind =] theorem softmaxVec_apply {N : ℕ} (z : Fin N → ℝ) (j : Fin N) :
    softmaxVec z j = Real.exp (z j) / ∑ k : Fin N, Real.exp (z k) := rfl
/-- Every coordinate of `softmaxVec z` is strictly positive. -/
theorem softmaxVec_pos {N : ℕ} (z : Fin N → ℝ) (j : Fin N) : 0 < softmaxVec z j :=
  div_pos (Real.exp_pos (z j))
    (Finset.sum_pos (fun k _ ↦ Real.exp_pos (z k)) ⟨j, Finset.mem_univ j⟩)
/-- Every coordinate of `softmaxVec z` is non-negative. -/
theorem softmaxVec_nonneg {N : ℕ} (z : Fin N → ℝ) (j : Fin N) : 0 ≤ softmaxVec z j :=
  (softmaxVec_pos z j).le
/-- When `0 < N`, the coordinates of `softmaxVec z` sum to `1`. -/
@[simp] theorem sum_softmaxVec {N : ℕ} (hN : 0 < N) (z : Fin N → ℝ) :
    ∑ j : Fin N, softmaxVec z j = 1 := by
  simp only [softmaxVec_apply, ← Finset.sum_div]
  exact div_self (ne_of_gt (Finset.sum_pos (fun k _ ↦ Real.exp_pos (z k))
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩))
/-- Every coordinate of `softmaxVec z` is at most `1`. -/
theorem softmaxVec_le_one {N : ℕ} (z : Fin N → ℝ) (j : Fin N) : softmaxVec z j ≤ 1 := by
  rw [← sum_softmaxVec j.pos z]
  exact Finset.single_le_sum (fun k _ ↦ softmaxVec_nonneg z k) (Finset.mem_univ j)
@[simp] theorem softmaxVec_add_const {N : ℕ} (z : Fin N → ℝ) (c : ℝ) :
    softmaxVec (fun j ↦ z j + c) = softmaxVec z := by
  ext j; simp only [softmaxVec_apply, Real.exp_add, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_pos c).ne'
@[simp] theorem softmaxVec_const {N : ℕ} (c : ℝ) (j : Fin N) :
    softmaxVec (fun _ : Fin N ↦ c) j = (N : ℝ)⁻¹ := by
  have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr j.pos
  simp only [softmaxVec_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [div_eq_iff (mul_ne_zero hpos.ne' (Real.exp_pos c).ne'), inv_mul_cancel_left₀ hpos.ne']

/-- Scaled query-key attention score matrix $S(X) = d^{-1/2} X W^Q (X W^K)^\top$. -/
def attentionScores {N d d_K : ℕ} (W_Q W_K : Matrix (Fin d) (Fin d_K) ℝ)
    (X : TokenMatrix N d) : Matrix (Fin N) (Fin N) ℝ :=
  ((Real.sqrt (d : ℝ))⁻¹) •
    ((tokenMatrixToMatrix X * W_Q) * (tokenMatrixToMatrix X * W_K).transpose)
/-- Row-wise softmax attention weight matrix $P(X) = \mathrm{softmax}(S(X))$. -/
def attentionWeights {N d d_K : ℕ} (W_Q W_K : Matrix (Fin d) (Fin d_K) ℝ)
    (X : TokenMatrix N d) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ softmaxVec (attentionScores W_Q W_K X i) j
/-- Single-head scaled dot-product self-attention $\mathrm{softmax}(X W^Q (X W^K)^\top / \sqrt{d})
X W^V$. -/
def singleHeadAttention {N d d_K d_V : ℕ} (W_Q W_K : Matrix (Fin d) (Fin d_K) ℝ)
    (W_V : Matrix (Fin d) (Fin d_V) ℝ) (X : TokenMatrix N d) : TokenMatrix N d_V :=
  matrixToTokenMatrix (attentionWeights W_Q W_K X * (tokenMatrixToMatrix X * W_V))
lemma singleHeadAttention_def {N d d_K d_V : ℕ} (W_Q W_K : Matrix (Fin d) (Fin d_K) ℝ)
    (W_V : Matrix (Fin d) (Fin d_V) ℝ) (X : TokenMatrix N d) :
    singleHeadAttention W_Q W_K W_V X =
      matrixToTokenMatrix (attentionWeights W_Q W_K X * (tokenMatrixToMatrix X * W_V)) := rfl

/-- Multi-head scaled dot-product self-attention $[\mathrm{SA}_1(X), \dots, \mathrm{SA}_K(X)] W^O$
on `TokenMatrix N d`, indexed horizontally via `finProdFinEquiv`. -/
def multiHeadAttention {N d K d_K d_V : ℕ}
    (W_Q W_K : Fin K → Matrix (Fin d) (Fin d_K) ℝ) (W_V : Fin K → Matrix (Fin d) (Fin d_V) ℝ)
    (W_O : Matrix (Fin (K * d_V)) (Fin d) ℝ) (X : TokenMatrix N d) : TokenMatrix N d :=
  let heads : Fin K → TokenMatrix N d_V := fun h ↦ singleHeadAttention (W_Q h) (W_K h) (W_V h) X
  matrixToTokenMatrix ((Matrix.of fun i idx ↦
    (heads (finProdFinEquiv.symm idx).1).ofLp i (finProdFinEquiv.symm idx).2) * W_O)
/-- Explicit coordinate expansion of `multiHeadAttention` across heads and value channels. -/
theorem multiHeadAttention_ofLp_apply {N d K d_K d_V : ℕ}
    (W_Q W_K : Fin K → Matrix (Fin d) (Fin d_K) ℝ) (W_V : Fin K → Matrix (Fin d) (Fin d_V) ℝ)
    (W_O : Matrix (Fin (K * d_V)) (Fin d) ℝ) (X : TokenMatrix N d) (i : Fin N) (r : Fin d) :
    (multiHeadAttention W_Q W_K W_V W_O X).ofLp i r =
      ∑ h : Fin K, ∑ v : Fin d_V,
        (singleHeadAttention (W_Q h) (W_K h) (W_V h) X).ofLp i v *
          W_O (finProdFinEquiv (h, v)) r := by
  simp only [multiHeadAttention, matrixToTokenMatrix_ofLp_apply, Matrix.mul_apply, Matrix.of_apply]
  rw [← finProdFinEquiv.sum_comp]; simp [Fintype.sum_prod_type]

/-- Coordinate mean $\mu(x) = d^{-1} \sum_{i=1}^d x_i$ on $\mathbb{R}^d$. -/
def layerNormMean {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ := (d : ℝ)⁻¹ * ∑ i : Fin d, x.ofLp i
/-- Coordinate variance $s(x) = d^{-1} \sum_{i=1}^d (x_i - \mu(x))^2$ on $\mathbb{R}^d$. -/
def layerNormVar {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (d : ℝ)⁻¹ * ∑ i : Fin d, (x.ofLp i - layerNormMean x) ^ 2
/-- Regularized standard deviation $\sigma_\varepsilon(x) = \sqrt{s(x) + \varepsilon}$. -/
def layerNormStd {d : ℕ} (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (layerNormVar x + ε)
/-- Parameter-free normalized LayerNorm vector $\mathrm{LN}_0(x) = (x - \mu(x)\mathbf{1}) /
\sigma_\varepsilon(x)$. -/
def layerNorm0 {d : ℕ} (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (x.ofLp i - layerNormMean x) / layerNormStd ε x
/-- Affine LayerNorm operator $\mathrm{LN}(x) = \gamma \odot \mathrm{LN}_0(x) + \beta$. -/
def layerNorm {d : ℕ} (γ β : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ γ.ofLp i * (layerNorm0 ε x).ofLp i + β.ofLp i
@[simp, grind =] theorem layerNorm0_ofLp_apply {d : ℕ} (ε : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : (layerNorm0 ε x).ofLp i = (x.ofLp i - layerNormMean x) / layerNormStd ε x := rfl
@[simp, grind =] theorem layerNorm_ofLp_apply {d : ℕ} (γ β : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (layerNorm γ β ε x).ofLp i = γ.ofLp i * (layerNorm0 ε x).ofLp i + β.ofLp i := rfl
/-- Non-negativity of `layerNormVar`. -/
theorem layerNormVar_nonneg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ layerNormVar x :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- Lower bound $\sqrt{\varepsilon} \le \sigma_\varepsilon(x)$ on `layerNormStd`. -/
theorem sqrt_le_layerNormStd {d : ℕ} {ε : ℝ} (x : EuclideanSpace ℝ (Fin d)) :
    Real.sqrt ε ≤ layerNormStd ε x :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_left (layerNormVar_nonneg x))
/-- Strict positivity of `layerNormStd ε x` whenever `0 < ε`. -/
theorem layerNormStd_pos {d : ℕ} {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin d)) :
    0 < layerNormStd ε x := (Real.sqrt_pos.mpr hε).trans_le (sqrt_le_layerNormStd x)
/-- Uniform sphere bound $\|\mathrm{LN}_0(x)\|_2 \le \sqrt{d}$ for all $x \in \mathbb{R}^d$ when
$\varepsilon > 0$. -/
theorem norm_layerNorm0_le_sqrt {d : ℕ} {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin d)) :
    ‖layerNorm0 ε x‖ ≤ Real.sqrt (d : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Subsingleton.elim (layerNorm0 ε x) 0]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hstd_pos : 0 < layerNormVar x + ε := add_pos_of_nonneg_of_pos (layerNormVar_nonneg x) hε
  rw [← abs_of_nonneg (norm_nonneg _), ← abs_of_nonneg (Real.sqrt_nonneg (d : ℝ))]
  refine sq_le_sq.mp ?_
  rw [euclideanSpace_norm_sq, Real.sq_sqrt hd_pos.le]; simp only [layerNorm0_ofLp_apply]
  have hsum : ∑ i : Fin d, ((x.ofLp i - layerNormMean x) / layerNormStd ε x) ^ 2 =
      ((d : ℝ) * layerNormVar x) / (layerNormVar x + ε) := by
    simp only [div_pow, ← Finset.sum_div]
    rw [layerNormStd, Real.sq_sqrt hstd_pos.le, layerNormVar, mul_inv_cancel_left₀ hd_pos.ne']
  rw [hsum, div_le_iff₀ hstd_pos]; nlinarith [layerNormVar_nonneg x]

/-- Row-wise application of $F : \mathbb{R}^{d_1} \to \mathbb{R}^{d_2}$ on `TokenMatrix N d₁`. -/
def rowMap {N d₁ d₂ : ℕ} (F : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂))
    (X : TokenMatrix N d₁) : TokenMatrix N d₂ := WithLp.toLp 2 fun i ↦ F (X.ofLp i)
@[simp, grind =] theorem rowMap_ofLp {N d₁ d₂ : ℕ}
    (F : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂)) (X : TokenMatrix N d₁)
    (i : Fin N) : (rowMap F X).ofLp i = F (X.ofLp i) := rfl
/-- Row-wise lifting preserves any global Lipschitz constant `K` in the Frobenius norm. -/
theorem lipschitzWith_rowMap {N d₁ d₂ : ℕ}
    {F : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂)} {K : ℝ≥0}
    (hF : LipschitzWith K F) : LipschitzWith K (rowMap (N := N) F) := by
  refine LipschitzWith.of_dist_le_mul fun X Y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← abs_of_nonneg (norm_nonneg (rowMap F X - rowMap F Y)),
    ← abs_of_nonneg (mul_nonneg K.coe_nonneg (norm_nonneg _))]
  refine sq_le_sq.mp ?_
  rw [tokenMatrix_norm_sq, mul_pow, tokenMatrix_norm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi : ‖F (X.ofLp i) - F (Y.ofLp i)‖ ≤ (K : ℝ) * ‖X.ofLp i - Y.ofLp i‖ := by
    simpa [dist_eq_norm] using hF.dist_le_mul (X.ofLp i) (Y.ofLp i)
  calc ‖(rowMap F X - rowMap F Y).ofLp i‖ ^ 2
      = ‖F (X.ofLp i) - F (Y.ofLp i)‖ ^ 2 := rfl
    _ ≤ ((K : ℝ) * ‖X.ofLp i - Y.ofLp i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hi 2
    _ = (K : ℝ) ^ 2 * ‖(X - Y).ofLp i‖ ^ 2 := by rw [mul_pow]; rfl

/-- Row-wise LayerNorm on `TokenMatrix N d`. -/
def rowLayerNorm {N d : ℕ} (γ β : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (X : TokenMatrix N d) : TokenMatrix N d := rowMap (layerNorm γ β ε) X
/-- Row-wise two-layer MLP on `TokenMatrix N d`. -/
def rowMlp {N d n₁ n₂ : ℕ} (σ : ℝ → ℝ) (W₁ : Matrix (Fin n₁) (Fin d) ℝ)
    (W₂ : Matrix (Fin n₂) (Fin n₁) ℝ) (X : TokenMatrix N d) : TokenMatrix N n₂ :=
  rowMap (mlpBlock σ W₁ W₂) X
/-- Row-wise linear projection on `TokenMatrix N d`. -/
def rowLinear {N d m : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) (X : TokenMatrix N d) :
    TokenMatrix N m := rowMap (linearBlock W) X

/-- Concrete learnable weights and normalization parameters of a single Transformer layer. -/
structure TransformerWeights (d K d_K d_V d_ff : ℕ) where
  /-- Per-head query projection matrices $W_h^Q \in \mathbb{R}^{d \times d_K}$. -/
  wQ : Fin K → Matrix (Fin d) (Fin d_K) ℝ
  /-- Per-head key projection matrices $W_h^K \in \mathbb{R}^{d \times d_K}$. -/
  wK : Fin K → Matrix (Fin d) (Fin d_K) ℝ
  /-- Per-head value projection matrices $W_h^V \in \mathbb{R}^{d \times d_V}$. -/
  wV : Fin K → Matrix (Fin d) (Fin d_V) ℝ
  /-- Multi-head output projection matrix $W^O \in \mathbb{R}^{(K d_V) \times d}$. -/
  wO : Matrix (Fin (K * d_V)) (Fin d) ℝ
  /-- First LayerNorm scale vector $\gamma_1 \in \mathbb{R}^d$. -/
  γ₁ : EuclideanSpace ℝ (Fin d)
  /-- First LayerNorm bias vector $\beta_1 \in \mathbb{R}^d$. -/
  β₁ : EuclideanSpace ℝ (Fin d)
  /-- First LayerNorm regularization parameter $\varepsilon_1 \in \mathbb{R}$. -/
  ε₁ : ℝ
  /-- Feed-forward coordinatewise activation $\sigma : \mathbb{R} \to \mathbb{R}$. -/
  σ : ℝ → ℝ
  /-- First MLP weight matrix $W_1 \in \mathbb{R}^{d_{\mathrm{ff}} \times d}$. -/
  w₁ : Matrix (Fin d_ff) (Fin d) ℝ
  /-- Second MLP weight matrix $W_2 \in \mathbb{R}^{d \times d_{\mathrm{ff}}}$. -/
  w₂ : Matrix (Fin d) (Fin d_ff) ℝ
  /-- Second LayerNorm scale vector $\gamma_2 \in \mathbb{R}^d$. -/
  γ₂ : EuclideanSpace ℝ (Fin d)
  /-- Second LayerNorm bias vector $\beta_2 \in \mathbb{R}^d$. -/
  β₂ : EuclideanSpace ℝ (Fin d)
  /-- Second LayerNorm regularization parameter $\varepsilon_2 \in \mathbb{R}$. -/
  ε₂ : ℝ

/-- Canonical inhabited instance for `TransformerWeights`. -/
instance instInhabitedTransformerWeights (d K d_K d_V d_ff : ℕ) :
    Inhabited (TransformerWeights d K d_K d_V d_ff) :=
  ⟨{ wQ := 0, wK := 0, wV := 0, wO := 0
     γ₁ := WithLp.toLp 2 fun _ ↦ 1, β₁ := 0, ε₁ := 1, σ := relu, w₁ := 0, w₂ := 0
     γ₂ := WithLp.toLp 2 fun _ ↦ 1, β₂ := 0, ε₂ := 1 }⟩

/-- Multi-head self-attention sub-block of `p : TransformerWeights`. -/
def TransformerWeights.msa {N d K d_K d_V d_ff : ℕ}
    (p : TransformerWeights d K d_K d_V d_ff) (X : TokenMatrix N d) : TokenMatrix N d :=
  multiHeadAttention p.wQ p.wK p.wV p.wO X
/-- First row-wise LayerNorm sub-block of `p : TransformerWeights`. -/
def TransformerWeights.ln₁ {N d K d_K d_V d_ff : ℕ}
    (p : TransformerWeights d K d_K d_V d_ff) (X : TokenMatrix N d) : TokenMatrix N d :=
  rowLayerNorm p.γ₁ p.β₁ p.ε₁ X
/-- Row-wise MLP sub-block of `p : TransformerWeights`. -/
def TransformerWeights.mlp {N d K d_K d_V d_ff : ℕ}
    (p : TransformerWeights d K d_K d_V d_ff) (X : TokenMatrix N d) : TokenMatrix N d :=
  rowMlp p.σ p.w₁ p.w₂ X
/-- Second row-wise LayerNorm sub-block of `p : TransformerWeights`. -/
def TransformerWeights.ln₂ {N d K d_K d_V d_ff : ℕ}
    (p : TransformerWeights d K d_K d_V d_ff) (X : TokenMatrix N d) : TokenMatrix N d :=
  rowLayerNorm p.γ₂ p.β₂ p.ε₂ X

/-- Post-LayerNorm Transformer block $\mathrm{LN}_2 \circ (I + \mathrm{MLP}) \circ \mathrm{LN}_1
\circ (I + \mathrm{MSA})$. -/
def postLNTransformerBlock {N d K d_K d_V d_ff : ℕ}
    (p : TransformerWeights d K d_K d_V d_ff) (X : TokenMatrix N d) : TokenMatrix N d :=
  let Y := p.ln₁ (X + p.msa X); p.ln₂ (Y + p.mlp Y)
@[simp, grind =] theorem postLNTransformerBlock_apply {N d K d_K d_V d_ff : ℕ}
    (p : TransformerWeights d K d_K d_V d_ff) (X : TokenMatrix N d) :
    postLNTransformerBlock p X =
      p.ln₂ (p.ln₁ (X + p.msa X) + p.mlp (p.ln₁ (X + p.msa X))) := rfl

/-- Pre-LayerNorm Transformer block $(I + \mathrm{MLP} \circ \mathrm{LN}_2) \circ
(I + \mathrm{MSA} \circ \mathrm{LN}_1)$. -/
def preLNTransformerBlock {N d K d_K d_V d_ff : ℕ}
    (p : TransformerWeights d K d_K d_V d_ff) (X : TokenMatrix N d) : TokenMatrix N d :=
  let Y := X + p.msa (p.ln₁ X); Y + p.mlp (p.ln₂ Y)
@[simp, grind =] theorem preLNTransformerBlock_apply {N d K d_K d_V d_ff : ℕ}
    (p : TransformerWeights d K d_K d_V d_ff) (X : TokenMatrix N d) :
    preLNTransformerBlock p X =
      (X + p.msa (p.ln₁ X)) + p.mlp (p.ln₂ (X + p.msa (p.ln₁ X))) := rfl

/-- GPT-1-style depth-`L` Post-LayerNorm architecture (standard GPT-1: `L = 12`). -/
def gpt1Arch {𝒳 : Type*} {N d K d_K d_V d_ff d_out : ℕ}
    (f₀ : 𝒳 → TokenMatrix N d) (layers : ℕ → TransformerWeights d K d_K d_V d_ff)
    (W_pred : Matrix (Fin d_out) (Fin d) ℝ) (L : ℕ) (x : 𝒳) : TokenMatrix N d_out :=
  rowLinear W_pred (archIterate (fun i ↦ postLNTransformerBlock (layers i)) L (f₀ x))
/-- GPT-2-style depth-`L` Pre-LayerNorm architecture (standard GPT-2: `L = 48`). -/
def gpt2Arch {𝒳 : Type*} {N d K d_K d_V d_ff d_out : ℕ}
    (f₀ : 𝒳 → TokenMatrix N d) (layers : ℕ → TransformerWeights d K d_K d_V d_ff)
    (W_pred : Matrix (Fin d_out) (Fin d) ℝ) (L : ℕ) (x : 𝒳) : TokenMatrix N d_out :=
  rowLinear W_pred (archIterate (fun i ↦ preLNTransformerBlock (layers i)) L (f₀ x))
@[simp, grind =] theorem gpt1Arch_apply {𝒳 : Type*} {N d K d_K d_V d_ff d_out : ℕ}
    (f₀ : 𝒳 → TokenMatrix N d) (layers : ℕ → TransformerWeights d K d_K d_V d_ff)
    (W_pred : Matrix (Fin d_out) (Fin d) ℝ) (L : ℕ) (x : 𝒳) :
    gpt1Arch f₀ layers W_pred L x =
      rowLinear W_pred (archIterate (fun i ↦ postLNTransformerBlock (layers i)) L (f₀ x)) := rfl
@[simp, grind =] theorem gpt2Arch_apply {𝒳 : Type*} {N d K d_K d_V d_ff d_out : ℕ}
    (f₀ : 𝒳 → TokenMatrix N d) (layers : ℕ → TransformerWeights d K d_K d_V d_ff)
    (W_pred : Matrix (Fin d_out) (Fin d) ℝ) (L : ℕ) (x : 𝒳) :
    gpt2Arch f₀ layers W_pred L x =
      rowLinear W_pred (archIterate (fun i ↦ preLNTransformerBlock (layers i)) L (f₀ x)) := rfl

/-- Depth-independent Lipschitz stability of `gpt2Arch` under nonexpansive Pre-LayerNorm blocks. -/
theorem lipschitzWith_gpt2Arch_of_nonexpansive {𝒳 : Type*} [PseudoMetricSpace 𝒳]
    {N d K d_K d_V d_ff d_out L : ℕ}
    {f₀ : 𝒳 → TokenMatrix N d} {K₀ K_pred : ℝ≥0} (hf₀ : LipschitzWith K₀ f₀)
    {layers : ℕ → TransformerWeights d K d_K d_V d_ff}
    (hlayers : ∀ i < L, LipschitzWith 1 (preLNTransformerBlock (N := N) (layers i)))
    {W_pred : Matrix (Fin d_out) (Fin d) ℝ}
    (hpred : LipschitzWith K_pred (linearBlock W_pred)) :
    LipschitzWith (K_pred * K₀) (gpt2Arch f₀ layers W_pred L) := by
  have hiter : LipschitzWith 1
      (archIterate (fun i ↦ preLNTransformerBlock (N := N) (layers i)) L) := by
    refine LipschitzWith.of_dist_le_mul fun X Y ↦ ?_
    have hbd := dist_archIterate_le_prod (D := univ) (fun _ _ _ ↦ trivial)
      (K := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
      (fun i hi U _ V _ ↦ by simpa only [NNReal.coe_one] using (hlayers i hi).dist_le_mul U V)
      (mem_univ X) (mem_univ Y)
    simpa only [Finset.prod_const_one, NNReal.coe_one] using hbd
  change LipschitzWith (K_pred * K₀)
    ((rowMap (N := N) (linearBlock W_pred)) ∘
      (archIterate (fun i ↦ preLNTransformerBlock (N := N) (layers i)) L) ∘ f₀)
  simpa only [mul_one, one_mul] using
    (lipschitzWith_rowMap (N := N) hpred).comp (hiter.comp hf₀)

end NeuralFunctionalBlocks

end Papers.arxiv_2604_24037
