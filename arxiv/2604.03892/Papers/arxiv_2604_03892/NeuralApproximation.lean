module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstic, Iasson Karafyllis, Luke
   Bhan, Carina Veil, "Lotka-Sharpe Neural Operators for Control of Population PDEs",
   arXiv:2604.03892 (v1), https://arxiv.org/abs/2604.03892. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_03892.OperatorLipschitz
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.NonPolynomialUniversal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Topology.MetricSpace.Equicontinuity

import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Compactness of Admissible Profiles and Neural-Operator Approximation

This module formalizes the Arzela-Ascoli compactness of the Lipschitz profile classes `H_G` and `S`
together with the neural-operator universal approximation of the Lotka-Sharpe intrinsic growth-rate
mapping in Krstic, Karafyllis, Bhan, and Veil, *Lotka-Sharpe Neural Operators for Control of
Population PDEs* (`arXiv:2604.03892v1`, Section 5):

## Main declarations

- **Arzela-Ascoli compactness of `HGSet` and `SSet`**: `isClosed_HGSet`, `equicontinuous_HGSet`,
  `isCompact_HGSet`, `isClosed_SSet`, `isCompact_SSet`.
- **Sensor encoding and feedforward neural-operator carrier**: `sensorGridRatio`,
  `sensorGridNode`, `sensorEncodePair`, `LotkaSharpeNeuralOperator`,
  `LotkaSharpeNeuralOperator.eval`, `LotkaSharpeNeuralOperator.singleHiddenLayer`,
  `LotkaSharpeNeuralOperator.continuous_eval`.
- **Clamped piecewise-linear reconstruction and `O(1 / M)` discretization**:
  `pwLinearProfile`, `clampProfile`, `reconstructProfile`, `reconstructPair`,
  `continuous_lotkaSharpeOp_comp_reconstructPair`, `norm_reconstructPair_sub_le_of_mem_SSet`,
  `abs_lotkaSharpeOp_reconstructPair_sub_le`.
- **Universal neural-operator approximation of `\mathcal{G}_{\mathrm{LS}}`**:
  `lotkaSharpeOp_neural_approx`, `lotkaSharpeOp_sigmoid_neural_approx`,
  `exists_ageVarying_sigmoid_neural_approx`.

## Source correspondence

- `\label{eq:set_HG}`, `\label{eq:set_S}`, and `main.tex:1826–1830` (`arXiv:2604.03892v1`):
  `isClosed_HGSet`, `equicontinuous_HGSet`, `isCompact_HGSet`, `isClosed_SSet`, `isCompact_SSet`.
- Section 5 Corollary (`main.tex:1832–1859`, `arXiv:2604.03892v1`):
  `LotkaSharpeNeuralOperator`, `lotkaSharpeOp_neural_approx`, `lotkaSharpeOp_sigmoid_neural_approx`.
-/

@[expose] public section

namespace Papers.arxiv_2604_03892

open MeasureTheory Filter Topology
open scoped NNReal

/-! ### Arzela-Ascoli Compactness of `HGSet` and `SSet` -/

section Compactness

private lemma continuous_eval_ageProfile {A : ℝ} (a : Set.Icc (0 : ℝ) A) :
    Continuous (fun f : AgeProfile A ↦ f a) :=
  (BoundedContinuousFunction.evalCLM ℝ a).continuous

private lemma eq_empty_HGSet_of_neg {A G : ℝ} (hG : G < 0) :
    HGSet A G = ∅ := by
  ext f
  simp only [mem_HGSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ _ hsum
  linarith [norm_nonneg f, Metric.lipschitzSeminorm_nonneg (f : Set.Icc (0 : ℝ) A → ℝ)]

/-- Closedness of the nonnegative Lipschitz ball `HGSet A G` in the uniform-norm topology on
`AgeProfile A`. -/
theorem isClosed_HGSet (A G : ℝ) : IsClosed (HGSet A G) := by
  rcases lt_trichotomy A 0 with hA_neg | rfl | hA_pos
  · have hsub : (HGSet A G).Subsingleton := fun f _ g _ ↦ by
      ext x
      exact False.elim (not_lt_of_ge (x.2.1.trans x.2.2) hA_neg)
    exact hsub.finite.isClosed
  · have hEq : HGSet 0 G = (⋂ a : Set.Icc (0 : ℝ) 0, {f : AgeProfile 0 | 0 ≤ f a}) ∩
        {f : AgeProfile 0 | ‖f‖ ≤ G} := by
      ext f
      have hsub : Subsingleton (Set.Icc (0 : ℝ) 0) :=
        ⟨fun x y ↦ Subtype.ext (le_antisymm x.2.2 x.2.1 |>.trans
          (le_antisymm y.2.2 y.2.1).symm)⟩
      have hlip0 : LipschitzWith 0 (f : Set.Icc (0 : ℝ) 0 → ℝ) := by
        refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
        rw [Subsingleton.elim x y]
        simp
      have hsemi0 : Metric.lipschitzSeminorm (f : Set.Icc (0 : ℝ) 0 → ℝ) = 0 :=
        le_antisymm (by simpa using Metric.lipschitzSeminorm_le_coe hlip0)
          (Metric.lipschitzSeminorm_nonneg (f : Set.Icc (0 : ℝ) 0 → ℝ))
      simp only [mem_HGSet_iff, hsemi0, add_zero, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hlip0.isLipschitz, h.2⟩⟩
    rw [hEq]
    exact (isClosed_iInter fun a ↦
      isClosed_le continuous_const (continuous_eval_ageProfile a)).inter
        (isClosed_le continuous_norm continuous_const)
  · have hEq : HGSet A G =
        (⋂ a : Set.Icc (0 : ℝ) A, {f : AgeProfile A | 0 ≤ f a}) ∩
          ⋂ (a : Set.Icc (0 : ℝ) A) (s : Set.Icc (0 : ℝ) A) (_ : a ≠ s),
            {f : AgeProfile A | ‖f‖ + |f a - f s| / |a.1 - s.1| ≤ G} := by
      ext f
      rw [mem_HGSet_iff_ratio hA_pos]
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      rfl
    rw [hEq]
    refine (isClosed_iInter fun a ↦
      isClosed_le continuous_const (continuous_eval_ageProfile a)).inter ?_
    refine isClosed_iInter fun a ↦ isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦ ?_
    have hcont : Continuous (fun f : AgeProfile A ↦ ‖f‖ + |f a - f s| / |a.1 - s.1|) :=
      continuous_norm.add
        (((continuous_eval_ageProfile a).sub (continuous_eval_ageProfile s)).abs.div_const _)
    exact isClosed_le hcont continuous_const

/-- Pointwise equicontinuity of the family `HGSet A G` on `Set.Icc 0 A`. -/
theorem equicontinuous_HGSet (A G : ℝ) :
    Equicontinuous ((↑) : HGSet A G → Set.Icc (0 : ℝ) A → ℝ) := by
  refine Metric.equicontinuous_of_continuity_modulus (fun d ↦ max G 0 * d) ?_ _ fun x y f ↦ ?_
  · have hc : Continuous (fun d : ℝ ↦ max G 0 * d) := continuous_const.mul continuous_id
    simpa using hc.tendsto 0
  · exact ((lipschitzWith_of_mem_HGSet f.2).dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_right (le_max_left G 0) dist_nonneg)

/-- Compactness of `HGSet A G` in `AgeProfile A` via the Arzela-Ascoli theorem. -/
theorem isCompact_HGSet (A G : ℝ) : IsCompact (HGSet A G) := by
  rcases lt_or_ge G 0 with hG_neg | hG_nn
  · rw [eq_empty_HGSet_of_neg hG_neg]
    exact isCompact_empty
  · refine BoundedContinuousFunction.arzela_ascoli₂ (Set.Icc 0 G) isCompact_Icc (HGSet A G)
      (isClosed_HGSet A G) (fun f x hf ↦ ?_) (equicontinuous_HGSet A G)
    rw [mem_HGSet_iff] at hf
    have hfx : f x ≤ ‖f‖ :=
      (le_abs_self (f x)).trans (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)
    exact ⟨hf.1 x,
      by linarith [Metric.lipschitzSeminorm_nonneg (f : Set.Icc (0 : ℝ) A → ℝ), hf.2.2]⟩

/-- Closedness of the admissible sandwich domain `SSet A G kMin kMax μMin μMax` in
`AgeProfile A × AgeProfile A`. -/
theorem isClosed_SSet (A G : ℝ) (kMin kMax μMin μMax : AgeProfile A) :
    IsClosed (SSet A G kMin kMax μMin μMax) := by
  have hEq : SSet A G kMin kMax μMin μMax =
      ((HGSet A G) ×ˢ (HGSet A G)) ∩
        ((⋂ a : Set.Icc (0 : ℝ) A,
            {p : AgeProfile A × AgeProfile A | kMin a ≤ p.1 a} ∩
              {p : AgeProfile A × AgeProfile A | p.1 a ≤ kMax a}) ∩
          (⋂ a : Set.Icc (0 : ℝ) A,
            {p : AgeProfile A × AgeProfile A | μMin a ≤ p.2 a} ∩
              {p : AgeProfile A × AgeProfile A | p.2 a ≤ μMax a})) := by
    ext p
    simp only [mem_SSet_iff, Set.mem_inter_iff, Set.mem_prod, Set.mem_iInter]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, h3, h4⟩,
      fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
  rw [hEq]
  refine ((isClosed_HGSet A G).prod (isClosed_HGSet A G)).inter ?_
  refine (isClosed_iInter fun a ↦ ?_).inter (isClosed_iInter fun a ↦ ?_)
  · exact (isClosed_le continuous_const ((continuous_eval_ageProfile a).comp continuous_fst)).inter
      (isClosed_le ((continuous_eval_ageProfile a).comp continuous_fst) continuous_const)
  · exact (isClosed_le continuous_const ((continuous_eval_ageProfile a).comp continuous_snd)).inter
      (isClosed_le ((continuous_eval_ageProfile a).comp continuous_snd) continuous_const)

/-- Compactness of the admissible sandwich domain `SSet A G kMin kMax μMin μMax` in
`AgeProfile A × AgeProfile A`. -/
theorem isCompact_SSet (A G : ℝ) (kMin kMax μMin μMax : AgeProfile A) :
    IsCompact (SSet A G kMin kMax μMin μMax) :=
  IsCompact.of_isClosed_subset ((isCompact_HGSet A G).prod (isCompact_HGSet A G))
    (isClosed_SSet A G kMin kMax μMin μMax)
    fun _ hp ↦ ⟨(mem_SSet_iff.mp hp).1, (mem_SSet_iff.mp hp).2.1⟩

end Compactness

/-! ### Uniform Sensor Grid and Feedforward Neural-Operator Carrier -/

section NeuralOperatorCarrier

/-- Normalized uniform sensor coordinate in `[0, 1]` for grid index `j : Fin (M + 1)`: equals `0`
when `M = 0` and `(j : ℝ) / (M : ℝ)` when `0 < M`. -/
noncomputable def sensorGridRatio (M : ℕ) (j : Fin (M + 1)) : ℝ :=
  if M = 0 then 0 else (j : ℝ) / (M : ℝ)

/-- Unfolding identity for `sensorGridRatio`. -/
theorem sensorGridRatio_def (M : ℕ) (j : Fin (M + 1)) :
    sensorGridRatio M j = if M = 0 then 0 else (j : ℝ) / (M : ℝ) := rfl

/-- Evaluation of `sensorGridRatio` for positive grid subdivision count `0 < M`. -/
@[simp]
theorem sensorGridRatio_of_pos {M : ℕ} (hM : 0 < M) (j : Fin (M + 1)) :
    sensorGridRatio M j = (j : ℝ) / (M : ℝ) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hM.ne'

/-- Every normalized sensor coordinate `sensorGridRatio M j` lies in `[0, 1]`. -/
theorem sensorGridRatio_mem_Icc (M : ℕ) (j : Fin (M + 1)) :
    sensorGridRatio M j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [sensorGridRatio_def]
  split_ifs with hM
  · exact ⟨le_rfl, zero_le_one⟩
  · have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    have hj_le : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
    exact ⟨div_nonneg (Nat.cast_nonneg _) hM_pos.le, (div_le_one hM_pos).mpr hj_le⟩

/-- Uniform `(M + 1)`-point sensor node `a_j ∈ [0, A]` on the age interval `[0, A]`. -/
noncomputable def sensorGridNode {A : ℝ} (hA : 0 ≤ A) (M : ℕ) (j : Fin (M + 1)) :
    Set.Icc (0 : ℝ) A :=
  ⟨sensorGridRatio M j * A,
    ⟨mul_nonneg (sensorGridRatio_mem_Icc M j).1 hA,
      (mul_le_mul_of_nonneg_right (sensorGridRatio_mem_Icc M j).2 hA).trans_eq (one_mul A)⟩⟩

/-- Underlying real value of `sensorGridNode`. -/
@[simp]
theorem coe_sensorGridNode {A : ℝ} (hA : 0 ≤ A) (M : ℕ) (j : Fin (M + 1)) :
    (sensorGridNode hA M j : ℝ) = sensorGridRatio M j * A := rfl

/-- Uniform sensor encoder mapping an age-profile pair `(k, μ) ∈ AgeProfile A × AgeProfile A` to
the `2 * (M + 1)` nodal evaluations `(k(a_0), …, k(a_M), μ(a_0), …, μ(a_M))` in
`EuclideanSpace ℝ (Fin (2 * (M + 1)))`. -/
noncomputable def sensorEncodePair {A : ℝ} (hA : 0 ≤ A) (M : ℕ) :
    AgeProfile A × AgeProfile A → EuclideanSpace ℝ (Fin (2 * (M + 1))) :=
  fun p ↦ WithLp.toLp 2 fun i : Fin (2 * (M + 1)) ↦
    if hi : (i : ℕ) < M + 1 then p.1 (sensorGridNode hA M ⟨i, hi⟩)
    else p.2 (sensorGridNode hA M ⟨(i : ℕ) - (M + 1), by omega⟩)

/-- Coordinate formula for `sensorEncodePair`. -/
theorem sensorEncodePair_ofLp_apply {A : ℝ} (hA : 0 ≤ A) (M : ℕ)
    (p : AgeProfile A × AgeProfile A) (i : Fin (2 * (M + 1))) :
    (sensorEncodePair hA M p).ofLp i =
      if hi : (i : ℕ) < M + 1 then p.1 (sensorGridNode hA M ⟨i, hi⟩)
      else p.2 (sensorGridNode hA M ⟨(i : ℕ) - (M + 1), by omega⟩) := rfl

/-- First block of `sensorEncodePair` evaluates the fertility profile `k` at `sensorGridNode`. -/
@[simp]
theorem sensorEncodePair_left {A : ℝ} (hA : 0 ≤ A) (M : ℕ)
    (p : AgeProfile A × AgeProfile A) (j : Fin (M + 1)) :
    (sensorEncodePair hA M p).ofLp ⟨j, by omega⟩ = p.1 (sensorGridNode hA M j) := by
  rw [sensorEncodePair_ofLp_apply]
  split_ifs with hi
  · rfl
  · exact absurd j.isLt hi

/-- Second block of `sensorEncodePair` evaluates the mortality profile `μ` at `sensorGridNode`. -/
@[simp]
theorem sensorEncodePair_right {A : ℝ} (hA : 0 ≤ A) (M : ℕ)
    (p : AgeProfile A × AgeProfile A) (j : Fin (M + 1)) :
    (sensorEncodePair hA M p).ofLp ⟨(M + 1) + j, by omega⟩ = p.2 (sensorGridNode hA M j) := by
  rw [sensorEncodePair_ofLp_apply]
  split_ifs with hi
  · simp at hi; omega
  · congr 2; ext; exact Nat.add_sub_cancel_left (M + 1) j

/-- Continuity of the uniform sensor encoder `sensorEncodePair hA M`. -/
@[continuity, fun_prop]
theorem continuous_sensorEncodePair {A : ℝ} (hA : 0 ≤ A) (M : ℕ) :
    Continuous (sensorEncodePair hA M) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  by_cases hi : (i : ℕ) < M + 1
  · have hfn : (fun p : AgeProfile A × AgeProfile A ↦
        if h : (i : ℕ) < M + 1 then p.1 (sensorGridNode hA M ⟨i, h⟩)
        else p.2 (sensorGridNode hA M ⟨(i : ℕ) - (M + 1), by omega⟩)) =
        fun p ↦ p.1 (sensorGridNode hA M ⟨i, hi⟩) := funext fun p ↦ by simp [hi]
    rw [hfn]; exact (continuous_eval_ageProfile _).comp continuous_fst
  · have hfn : (fun p : AgeProfile A × AgeProfile A ↦
        if h : (i : ℕ) < M + 1 then p.1 (sensorGridNode hA M ⟨i, h⟩)
        else p.2 (sensorGridNode hA M ⟨(i : ℕ) - (M + 1), by omega⟩)) =
        fun p ↦ p.2 (sensorGridNode hA M ⟨(i : ℕ) - (M + 1), by omega⟩) := funext fun p ↦ by
      simp [hi]
    rw [hfn]; exact (continuous_eval_ageProfile _).comp continuous_snd

/-- Feedforward neural operator on `AgeProfile A × AgeProfile A` acting via uniform `(M + 1)`-node
sensor encoding on `[0, A]` composed with a scalar-output `NeuralNetwork.ANN` of input dimension
`2 * (M + 1)`. -/
@[ext]
structure LotkaSharpeNeuralOperator (A : ℝ) (M : ℕ) where
  /-- Nonnegativity `0 ≤ A` of the maximum age horizon. -/
  age_nonneg : 0 ≤ A
  /-- Underlying feedforward artificial neural network (`NeuralNetwork.ANN`). -/
  ann : NeuralNetwork.ANN
  /-- Input dimension matches the `2 * (M + 1)` sensor evaluations of `(k, μ)`. -/
  inDim_eq : ann.inDim = 2 * (M + 1)
  /-- Output dimension is `1` (scalar intrinsic growth-rate prediction). -/
  outDim_eq : ann.outDim = 1

/-- Evaluate a `LotkaSharpeNeuralOperator` with activation `σ : ℝ → ℝ` on `(k, μ)`. -/
noncomputable def LotkaSharpeNeuralOperator.eval {A : ℝ} {M : ℕ}
    (op : LotkaSharpeNeuralOperator A M) (σ : ℝ → ℝ) (k μ : AgeProfile A) : ℝ :=
  op.ann.realizeEuclidScalar σ op.inDim_eq op.outDim_eq
    (sensorEncodePair op.age_nonneg M (k, μ))

/-- Unfolding identity for `LotkaSharpeNeuralOperator.eval`. -/
theorem LotkaSharpeNeuralOperator.eval_def {A : ℝ} {M : ℕ}
    (op : LotkaSharpeNeuralOperator A M) (σ : ℝ → ℝ) (k μ : AgeProfile A) :
    op.eval σ k μ =
      op.ann.realizeEuclidScalar σ op.inDim_eq op.outDim_eq
        (sensorEncodePair op.age_nonneg M (k, μ)) := rfl

/-- Construct a single-hidden-layer `LotkaSharpeNeuralOperator` directly from hidden weights `W₁`,
hidden biases `b₁`, readout weights `w₂`, and scalar readout bias `b₂`. -/
def LotkaSharpeNeuralOperator.singleHiddenLayer {A : ℝ} (hA : 0 ≤ A) {M N : ℕ}
    (W₁ : Matrix (Fin N) (Fin (2 * (M + 1))) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ) :
    LotkaSharpeNeuralOperator A M where
  age_nonneg := hA
  ann := NeuralNetwork.ANN.singleHiddenLayer W₁ b₁ w₂ b₂
  inDim_eq := rfl
  outDim_eq := rfl

/-- Underlying `ANN` of `LotkaSharpeNeuralOperator.singleHiddenLayer`. -/
@[simp]
theorem LotkaSharpeNeuralOperator.ann_singleHiddenLayer {A : ℝ} (hA : 0 ≤ A) {M N : ℕ}
    (W₁ : Matrix (Fin N) (Fin (2 * (M + 1))) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ) :
    (LotkaSharpeNeuralOperator.singleHiddenLayer hA W₁ b₁ w₂ b₂).ann =
      NeuralNetwork.ANN.singleHiddenLayer W₁ b₁ w₂ b₂ := rfl

/-- Explicit sum-of-neurons formula for `LotkaSharpeNeuralOperator.singleHiddenLayer`. -/
@[simp]
theorem LotkaSharpeNeuralOperator.eval_singleHiddenLayer {A : ℝ} (hA : 0 ≤ A) {M N : ℕ}
    (W₁ : Matrix (Fin N) (Fin (2 * (M + 1))) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ)
    (σ : ℝ → ℝ) (k μ : AgeProfile A) :
    (LotkaSharpeNeuralOperator.singleHiddenLayer hA W₁ b₁ w₂ b₂).eval σ k μ =
      ∑ i : Fin N, w₂ i * σ ((W₁.mulVec (sensorEncodePair hA M (k, μ)).ofLp) i + b₁ i) + b₂ :=
  NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayer W₁ b₁ w₂ b₂ σ
    (sensorEncodePair hA M (k, μ))

/-- For any continuous activation `σ : ℝ → ℝ`, `op.eval σ` defines a continuous nonlinear operator
on `AgeProfile A × AgeProfile A`. -/
theorem LotkaSharpeNeuralOperator.continuous_eval {A : ℝ} {M : ℕ}
    (op : LotkaSharpeNeuralOperator A M) {σ : ℝ → ℝ} (hσ : Continuous σ) :
    Continuous (fun p : AgeProfile A × AgeProfile A ↦ op.eval σ p.1 p.2) :=
  (op.ann.continuous_realizeEuclidScalar hσ op.inDim_eq op.outDim_eq).comp
    (continuous_sensorEncodePair op.age_nonneg M)

end NeuralOperatorCarrier

/-! ### Clamped Piecewise-Linear Grid Reconstruction and `O(1 / M)` Discretization -/

section GridReconstruction

private def hatBasis (t : ℝ) : ℝ := max 0 (1 - |t|)

private lemma hatBasis_nonneg (t : ℝ) : 0 ≤ hatBasis t := le_max_left 0 _

private lemma hatBasis_le_one (t : ℝ) : hatBasis t ≤ 1 :=
  max_le zero_le_one (sub_le_self 1 (abs_nonneg t))

private lemma hatBasis_mul_abs_le (t : ℝ) : hatBasis t * |t| ≤ hatBasis t := by
  rcases le_or_gt |t| 1 with hle | hgt
  · exact (mul_le_mul_of_nonneg_left hle (hatBasis_nonneg t)).trans_eq (mul_one _)
  · have hz : hatBasis t = 0 := max_eq_left (by linarith)
    rw [hz, zero_mul]

private lemma sum_hatBasis_eq_one {M : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (huM : u ≤ M) :
    ∑ j : Fin (M + 1), hatBasis (u - (j : ℝ)) = 1 := by
  rcases eq_or_lt_of_le huM with rfl | hlt
  · rw [Finset.sum_eq_single (Fin.last M)]
    · simp [hatBasis]
    · intro j _ hj
      have hj_lt : (j : ℕ) < M :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) fun h ↦ hj (Fin.ext h)
      have hj1 : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj_lt
      have habs : 1 ≤ |(M : ℝ) - (j : ℝ)| :=
        (by linarith : 1 ≤ (M : ℝ) - (j : ℝ)).trans (le_abs_self _)
      exact max_eq_left (by linarith)
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  · let m : ℕ := ⌊u⌋₊
    have hm_lt : m < M := (Nat.floor_lt hu0).mpr hlt
    have hm_le : (m : ℝ) ≤ u := Nat.floor_le hu0
    have hu_lt : u < (m : ℝ) + 1 := Nat.lt_floor_add_one u
    let j₀ : Fin (M + 1) := ⟨m, by omega⟩
    let j₁ : Fin (M + 1) := ⟨m + 1, by omega⟩
    have hj_ne : j₀ ≠ j₁ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [j₀, j₁] at hv; omega
    have hsub : ∑ j : Fin (M + 1), hatBasis (u - (j : ℝ)) =
        ∑ j ∈ ({j₀, j₁} : Finset (Fin (M + 1))), hatBasis (u - (j : ℝ)) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at hj_not
      dsimp [j₀, j₁] at hj_not
      rcases lt_or_gt_of_ne hj_not.1 with hj_lo | hj_hi
      · have hj1 : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj_lo
        have habs : 1 ≤ |u - (j : ℝ)| := (by linarith : 1 ≤ u - (j : ℝ)).trans (le_abs_self _)
        exact max_eq_left (by linarith)
      · have hj2r : (m : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast (show m + 2 ≤ (j : ℕ) by omega)
        have habs : 1 ≤ |u - (j : ℝ)| := by
          rw [abs_sub_comm]; exact (by linarith : 1 ≤ (j : ℝ) - u).trans (le_abs_self _)
        exact max_eq_left (by linarith)
    rw [hsub, Finset.sum_pair hj_ne]
    have h0 : hatBasis (u - (j₀ : ℝ)) = 1 - (u - (m : ℝ)) := by
      dsimp [hatBasis, j₀]; rw [abs_of_nonneg (by linarith)]; exact max_eq_right (by linarith)
    have h1 : hatBasis (u - (j₁ : ℝ)) = u - (m : ℝ) := by
      dsimp [hatBasis, j₁]; push_cast
      rw [abs_of_nonpos (by linarith), show 1 - -(u - ((m : ℝ) + 1)) = u - (m : ℝ) by ring]
      exact max_eq_right (by linarith)
    rw [h0, h1]; ring

/-- Piecewise-linear age profile on `[0, A]` interpolating `(M + 1)` nodal values `v` via the
Courant tent basis on the uniform grid of `[0, A]`. -/
noncomputable def pwLinearProfile (A : ℝ) (M : ℕ) (v : Fin (M + 1) → ℝ) : AgeProfile A :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun a : Set.Icc (0 : ℝ) A ↦
      ∑ j : Fin (M + 1), v j * max 0 (1 - |(M : ℝ) * (a.1 / A) - (j : ℝ)|), by fun_prop⟩

/-- Pointwise evaluation of `pwLinearProfile`. -/
@[simp]
theorem pwLinearProfile_apply (A : ℝ) (M : ℕ) (v : Fin (M + 1) → ℝ) (a : Set.Icc (0 : ℝ) A) :
    pwLinearProfile A M v a =
      ∑ j : Fin (M + 1), v j * max 0 (1 - |(M : ℝ) * (a.1 / A) - (j : ℝ)|) := rfl

private lemma continuous_pwLinearProfile (A : ℝ) (M : ℕ) :
    Continuous (pwLinearProfile A M) := by
  refine Metric.continuous_iff.mpr fun v ε hε ↦ ?_
  let δ : ℝ := ε / ((M : ℝ) + 2)
  have hδ : 0 < δ := div_pos hε (by positivity)
  refine ⟨δ, hδ, fun w hw ↦ ?_⟩
  have hle : dist (pwLinearProfile A M w) (pwLinearProfile A M v) ≤ ((M : ℝ) + 1) * δ := by
    refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun a ↦ ?_
    rw [Real.dist_eq, pwLinearProfile_apply, pwLinearProfile_apply, ← Finset.sum_sub_distrib]
    calc |∑ j : Fin (M + 1),
            (w j * hatBasis ((M : ℝ) * (a.1 / A) - (j : ℝ)) -
              v j * hatBasis ((M : ℝ) * (a.1 / A) - (j : ℝ)))|
        ≤ ∑ j : Fin (M + 1),
            |(w j - v j) * hatBasis ((M : ℝ) * (a.1 / A) - (j : ℝ))| := by
          simpa only [sub_mul] using Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (M + 1), δ := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (hatBasis_nonneg _)]
          have hj_lt : |w j - v j| < δ := by
            simpa [Real.dist_eq] using lt_of_le_of_lt (dist_le_pi_dist w v j) hw
          exact (mul_le_mul_of_nonneg_left (hatBasis_le_one _) (abs_nonneg _)).trans (by linarith)
      _ = ((M : ℝ) + 1) * δ := by simp [Nat.cast_add, Nat.cast_one]
  have hstrict : ((M : ℝ) + 1) * δ < ε := by
    dsimp [δ]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    linarith
  exact lt_of_le_of_lt hle hstrict

private lemma norm_pwLinearProfile_sub_le {A : ℝ} (hA : 0 < A) {M : ℕ} (hM : 0 < M)
    {L : ℝ≥0} {f : AgeProfile A} (hf : LipschitzWith L f) :
    ‖pwLinearProfile A M (fun j ↦ f (sensorGridNode hA.le M j)) - f‖ ≤
      (L : ℝ) * A / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  refine (BoundedContinuousFunction.norm_le (div_nonneg (mul_nonneg L.coe_nonneg hA.le)
    hM_pos.le)).mpr fun a ↦ ?_
  rw [sub_apply, Real.norm_eq_abs, pwLinearProfile_apply]
  let u : ℝ := (M : ℝ) * (a.1 / A)
  have hu0 : 0 ≤ u := mul_nonneg hM_pos.le (div_nonneg a.2.1 hA.le)
  have huM : u ≤ (M : ℝ) :=
    (mul_le_mul_of_nonneg_left ((div_le_one hA).mpr a.2.2) hM_pos.le).trans_eq (mul_one _)
  have hsum1 := sum_hatBasis_eq_one hu0 huM
  have hdiff : (∑ j : Fin (M + 1),
        f (sensorGridNode hA.le M j) * hatBasis (u - (j : ℝ))) - f a =
      ∑ j : Fin (M + 1), hatBasis (u - (j : ℝ)) * (f (sensorGridNode hA.le M j) - f a) := by
    calc (∑ j : Fin (M + 1), f (sensorGridNode hA.le M j) * hatBasis (u - (j : ℝ))) - f a
        = (∑ j : Fin (M + 1), hatBasis (u - (j : ℝ)) * f (sensorGridNode hA.le M j)) -
            (∑ j : Fin (M + 1), hatBasis (u - (j : ℝ))) * f a := by
          rw [hsum1, one_mul]
          congr 1
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = ∑ j : Fin (M + 1), hatBasis (u - (j : ℝ)) * (f (sensorGridNode hA.le M j) - f a) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm
  change |(∑ j : Fin (M + 1), f (sensorGridNode hA.le M j) * hatBasis (u - (j : ℝ))) - f a| ≤ _
  rw [hdiff]
  calc |∑ j : Fin (M + 1), hatBasis (u - (j : ℝ)) * (f (sensorGridNode hA.le M j) - f a)|
      ≤ ∑ j : Fin (M + 1), |hatBasis (u - (j : ℝ)) * (f (sensorGridNode hA.le M j) - f a)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin (M + 1),
          ((L : ℝ) * (A / (M : ℝ))) * (hatBasis (u - (j : ℝ)) * |u - (j : ℝ)|) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hatBasis_nonneg _)]
        have hnode : |(sensorGridNode hA.le M j : ℝ) - a.1| = (A / (M : ℝ)) * |u - (j : ℝ)| := by
          rw [coe_sensorGridNode, sensorGridRatio_of_pos hM]
          have hrw : (j : ℝ) / (M : ℝ) * A - a.1 = -((A / (M : ℝ)) * (u - (j : ℝ))) := by
            dsimp [u]; field_simp [hA.ne', hM_pos.ne']; ring
          rw [hrw, abs_neg, abs_mul, abs_of_pos (div_pos hA hM_pos)]
        have hfj : |f (sensorGridNode hA.le M j) - f a| ≤
            (L : ℝ) * ((A / (M : ℝ)) * |u - (j : ℝ)|) := by
          rw [← hnode]
          simpa [Real.dist_eq, Subtype.dist_eq] using hf.dist_le_mul (sensorGridNode hA.le M j) a
        exact (mul_le_mul_of_nonneg_left hfj (hatBasis_nonneg _)).trans_eq (by ring)
    _ ≤ ∑ j : Fin (M + 1), ((L : ℝ) * (A / (M : ℝ))) * hatBasis (u - (j : ℝ)) :=
        Finset.sum_le_sum fun _ _ ↦
          mul_le_mul_of_nonneg_left (hatBasis_mul_abs_le _) (by positivity)
    _ = (L : ℝ) * A / (M : ℝ) := by rw [← Finset.mul_sum, hsum1, mul_one, mul_div_assoc]

/-- Pointwise clamping of an age profile `g` between lower and upper profiles `fMin` and `fMax`. -/
noncomputable def clampProfile {A : ℝ} (fMin fMax g : AgeProfile A) : AgeProfile A :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun a : Set.Icc (0 : ℝ) A ↦ max (fMin a) (min (fMax a) (g a)),
      fMin.continuous.max (fMax.continuous.min g.continuous)⟩

/-- Pointwise evaluation of `clampProfile`. -/
@[simp]
theorem clampProfile_apply {A : ℝ} (fMin fMax g : AgeProfile A) (a : Set.Icc (0 : ℝ) A) :
    clampProfile fMin fMax g a = max (fMin a) (min (fMax a) (g a)) := rfl

private lemma abs_min_sub_min_le (hi x y : ℝ) : |min hi x - min hi y| ≤ |x - y| := by
  rcases le_total hi x with hx | hx <;> rcases le_total hi y with hy | hy
  · rw [min_eq_left hx, min_eq_left hy, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right hx, min_eq_right hy]

private lemma abs_max_sub_max_le (lo u v : ℝ) : |max lo u - max lo v| ≤ |u - v| := by
  rcases le_total lo u with hu | hu <;> rcases le_total lo v with hv | hv
  · rw [max_eq_right hu, max_eq_right hv]
  · rw [max_eq_right hu, max_eq_left hv, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hu, max_eq_right hv, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left hu, max_eq_left hv, sub_self, abs_zero]
    exact abs_nonneg _

private lemma abs_clamp_sub_clamp_le (lo hi x y : ℝ) :
    |max lo (min hi x) - max lo (min hi y)| ≤ |x - y| :=
  (abs_max_sub_max_le lo (min hi x) (min hi y)).trans (abs_min_sub_min_le hi x y)

private lemma clamp_eq_of_mem {lo hi y : ℝ} (hlo : lo ≤ y) (hhi : y ≤ hi) :
    max lo (min hi y) = y := by
  rw [min_eq_right hhi, max_eq_right hlo]

private lemma continuous_clampProfile {A : ℝ} (fMin fMax : AgeProfile A) :
    Continuous (clampProfile fMin fMax) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun g h ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul]
  refine (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun a ↦ ?_
  have hd : |g a - h a| ≤ dist g h := by
    simpa [Real.dist_eq] using (BoundedContinuousFunction.dist_coe_le_dist a : dist (g a) (h a) ≤ _)
  simpa [Real.dist_eq] using (abs_clamp_sub_clamp_le (fMin a) (fMax a) (g a) (h a)).trans hd

/-- Clamped piecewise-linear profile reconstruction mapping `(M + 1)` nodal values into the ordered
box `[fMin, fMax]`. -/
noncomputable def reconstructProfile (A : ℝ) (M : ℕ) (fMin fMax : AgeProfile A)
    (v : Fin (M + 1) → ℝ) : AgeProfile A :=
  clampProfile fMin fMax (pwLinearProfile A M v)

/-- Unfolding identity for `reconstructProfile`. -/
theorem reconstructProfile_def (A : ℝ) (M : ℕ) (fMin fMax : AgeProfile A)
    (v : Fin (M + 1) → ℝ) :
    reconstructProfile A M fMin fMax v = clampProfile fMin fMax (pwLinearProfile A M v) := rfl

/-- Clamped piecewise-linear pair reconstruction from `EuclideanSpace ℝ (Fin (2 * (M + 1)))` into
`AgeProfile A × AgeProfile A`. -/
noncomputable def reconstructPair (A : ℝ) (M : ℕ) (kMin kMax μMin μMax : AgeProfile A)
    (x : EuclideanSpace ℝ (Fin (2 * (M + 1)))) : AgeProfile A × AgeProfile A :=
  (reconstructProfile A M kMin kMax (fun j : Fin (M + 1) ↦ x.ofLp ⟨j, by omega⟩),
   reconstructProfile A M μMin μMax (fun j : Fin (M + 1) ↦ x.ofLp ⟨(M + 1) + j, by omega⟩))

/-- Unfolding identity for `reconstructPair`. -/
theorem reconstructPair_def (A : ℝ) (M : ℕ) (kMin kMax μMin μMax : AgeProfile A)
    (x : EuclideanSpace ℝ (Fin (2 * (M + 1)))) :
    reconstructPair A M kMin kMax μMin μMax x =
      (reconstructProfile A M kMin kMax (fun j : Fin (M + 1) ↦ x.ofLp ⟨j, by omega⟩),
       reconstructProfile A M μMin μMax
         (fun j : Fin (M + 1) ↦ x.ofLp ⟨(M + 1) + j, by omega⟩)) := rfl

/-- Whenever `kMin ≤ kMax` and `μMin ≤ μMax`, `reconstructPair` lands inside the pointwise box
`[kMin, kMax] × [μMin, μMax]` for every input vector `x`. -/
theorem reconstructPair_bounds {A : ℝ} {M : ℕ} {kMin kMax μMin μMax : AgeProfile A}
    (hk_le : ∀ a, kMin a ≤ kMax a) (hμ_le : ∀ a, μMin a ≤ μMax a)
    (x : EuclideanSpace ℝ (Fin (2 * (M + 1)))) :
    (∀ a, kMin a ≤ (reconstructPair A M kMin kMax μMin μMax x).1 a ∧
        (reconstructPair A M kMin kMax μMin μMax x).1 a ≤ kMax a) ∧
      (∀ a, μMin a ≤ (reconstructPair A M kMin kMax μMin μMax x).2 a ∧
        (reconstructPair A M kMin kMax μMin μMax x).2 a ≤ μMax a) := by
  rw [reconstructPair_def]
  dsimp only
  simp only [reconstructProfile_def, clampProfile_apply]
  exact ⟨fun a ↦ ⟨le_max_left _ _, max_le (hk_le a) (min_le_left _ _)⟩,
    fun a ↦ ⟨le_max_left _ _, max_le (hμ_le a) (min_le_left _ _)⟩⟩

/-- Continuity of `reconstructPair` from `EuclideanSpace ℝ (Fin (2 * (M + 1)))` to
`AgeProfile A × AgeProfile A`. -/
@[continuity, fun_prop]
theorem continuous_reconstructPair (A : ℝ) (M : ℕ) (kMin kMax μMin μMax : AgeProfile A) :
    Continuous (reconstructPair A M kMin kMax μMin μMax) := by
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin (2 * (M + 1))) ↦
      fun j : Fin (M + 1) ↦ x.ofLp ⟨j, by omega⟩) :=
    continuous_pi fun j ↦
      (continuous_apply (⟨j, by omega⟩ : Fin (2 * (M + 1)))).comp (PiLp.continuous_ofLp 2 _)
  have hc2 : Continuous (fun x : EuclideanSpace ℝ (Fin (2 * (M + 1))) ↦
      fun j : Fin (M + 1) ↦ x.ofLp ⟨(M + 1) + j, by omega⟩) :=
    continuous_pi fun j ↦
      (continuous_apply (⟨(M + 1) + j, by omega⟩ : Fin (2 * (M + 1)))).comp
        (PiLp.continuous_ofLp 2 _)
  exact ((continuous_clampProfile kMin kMax).comp
    ((continuous_pwLinearProfile A M).comp hc1)).prodMk
      ((continuous_clampProfile μMin μMax).comp ((continuous_pwLinearProfile A M).comp hc2))

/-- Continuity of the composite finite-dimensional target map
`x ↦ lotkaSharpeOp A hA.le (reconstructPair ... x).1 (reconstructPair ... x).2` on
`EuclideanSpace ℝ (Fin (2 * (M + 1)))`, obtained from `lotkaSharpeOp_lipschitz_of_bounds`. -/
theorem continuous_lotkaSharpeOp_comp_reconstructPair {A : ℝ} (hA : 0 < A) (M : ℕ)
    {kMin kMax μMin μMax : AgeProfile A}
    (hkMin : ∀ a, 0 ≤ kMin a) (hμMin : ∀ a, 0 ≤ μMin a)
    (hk_le : ∀ a, kMin a ≤ kMax a) (hμ_le : ∀ a, μMin a ≤ μMax a)
    (hadm : 1 < lotkaSharpeCharFn A hA.le kMin μMax 0) :
    Continuous (fun x : EuclideanSpace ℝ (Fin (2 * (M + 1))) ↦
      lotkaSharpeOp A hA.le (reconstructPair A M kMin kMax μMin μMax x).1
        (reconstructPair A M kMin kMax μMin μMax x).2) := by
  let L := lotkaSharpeOp_lipschitzConst A hA.le kMin kMax μMax
  let recFn := reconstructPair A M kMin kMax μMin μMax
  have hrec_cont : Continuous recFn := continuous_reconstructPair A M kMin kMax μMin μMax
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  let C : ℝ := |L| * (1 + ‖kMax‖ * A) + 1
  have hC_pos : 0 < C := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hrec_cont.continuousAt (x := x₀))
    (ε / C) (div_pos hε hC_pos)
  refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
  have hb := reconstructPair_bounds (A := A) (M := M) hk_le hμ_le x
  have hb₀ := reconstructPair_bounds (A := A) (M := M) hk_le hμ_le x₀
  have hlip := (lotkaSharpeOp_lipschitz_of_bounds hA hkMin hμMin hadm hb₀.1 hb₀.2 hb.1 hb.2).2
  have hd_rec := hδ hx
  rw [Prod.dist_eq] at hd_rec
  have hdk : ‖(recFn x).1 - (recFn x₀).1‖ < ε / C := by
    rw [← dist_eq_norm]; exact lt_of_le_of_lt (le_max_left _ _) hd_rec
  have hdμ : ‖(recFn x).2 - (recFn x₀).2‖ < ε / C := by
    rw [← dist_eq_norm]; exact lt_of_le_of_lt (le_max_right _ _) hd_rec
  rw [Real.dist_eq]
  calc |lotkaSharpeOp A hA.le (recFn x).1 (recFn x).2 -
        lotkaSharpeOp A hA.le (recFn x₀).1 (recFn x₀).2|
      ≤ L * ‖(recFn x).1 - (recFn x₀).1‖ + L * ‖kMax‖ * A * ‖(recFn x).2 - (recFn x₀).2‖ := hlip
    _ ≤ |L| * (ε / C) + |L| * ‖kMax‖ * A * (ε / C) := by
        have hL_le : L ≤ |L| := le_abs_self L
        have h1 : L * ‖(recFn x).1 - (recFn x₀).1‖ ≤ |L| * (ε / C) :=
          (mul_le_mul_of_nonneg_right hL_le (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_left hdk.le (abs_nonneg L))
        have h2 : L * ‖kMax‖ * A * ‖(recFn x).2 - (recFn x₀).2‖ ≤ |L| * ‖kMax‖ * A * (ε / C) := by
          have hLA : L * ‖kMax‖ * A ≤ |L| * ‖kMax‖ * A :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL_le (norm_nonneg _)) hA.le
          exact (mul_le_mul_of_nonneg_right hLA (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_left hdμ.le (by positivity))
        linarith
    _ = (|L| * (1 + ‖kMax‖ * A)) * (ε / C) := by ring
    _ < C * (ε / C) := mul_lt_mul_of_pos_right (by dsimp [C]; linarith) (div_pos hε hC_pos)
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

private lemma norm_reconstructProfile_sub_le {A G : ℝ} (hA : 0 < A) {M : ℕ} (hM : 0 < M)
    {fMin fMax f : AgeProfile A} (hf_HG : f ∈ HGSet A G)
    (hf_box : ∀ a, fMin a ≤ f a ∧ f a ≤ fMax a) :
    ‖reconstructProfile A M fMin fMax (fun j ↦ f (sensorGridNode hA.le M j)) - f‖ ≤
      G * A / (M : ℝ) := by
  have hG_nn : 0 ≤ G := by
    rw [mem_HGSet_iff] at hf_HG
    linarith [norm_nonneg f,
      Metric.lipschitzSeminorm_nonneg (f : Set.Icc (0 : ℝ) A → ℝ), hf_HG.2.2]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let g := pwLinearProfile A M (fun j ↦ f (sensorGridNode hA.le M j))
  have hg_pw : ‖g - f‖ ≤ G * A / (M : ℝ) :=
    norm_pwLinearProfile_sub_le hA hM (lipschitzWith_of_mem_HGSet hf_HG)
  refine (BoundedContinuousFunction.norm_le
    (div_nonneg (mul_nonneg hG_nn hA.le) hM_pos.le)).mpr fun a ↦ ?_
  rw [sub_apply, Real.norm_eq_abs, reconstructProfile_def, clampProfile_apply]
  have hcl : |max (fMin a) (min (fMax a) (g a)) - f a| ≤ |g a - f a| := by
    have heq := clamp_eq_of_mem (hf_box a).1 (hf_box a).2
    calc |max (fMin a) (min (fMax a) (g a)) - f a|
        = |max (fMin a) (min (fMax a) (g a)) - max (fMin a) (min (fMax a) (f a))| := by rw [heq]
      _ ≤ |g a - f a| := abs_clamp_sub_clamp_le (fMin a) (fMax a) (g a) (f a)
  have hnorm_a : |g a - f a| ≤ ‖g - f‖ := by
    simpa [Real.norm_eq_abs] using (g - f).norm_coe_le_norm a
  exact hcl.trans (hnorm_a.trans hg_pw)

/-- Uniform `O(1 / M)` reconstruction bound on `SSet`: for every `(k, μ) ∈ SSet` and `0 < M`,
reconstructing `(k, μ)` from `sensorEncodePair` incurs supremum-norm error at most `G * A / M`
in each component. -/
theorem norm_reconstructPair_sub_le_of_mem_SSet {A G : ℝ} (hA : 0 < A) {M : ℕ} (hM : 0 < M)
    {kMin kMax μMin μMax k μ : AgeProfile A}
    (hS : (k, μ) ∈ SSet A G kMin kMax μMin μMax) :
    ‖(reconstructPair A M kMin kMax μMin μMax (sensorEncodePair hA.le M (k, μ))).1 - k‖ ≤
        G * A / (M : ℝ) ∧
      ‖(reconstructPair A M kMin kMax μMin μMax (sensorEncodePair hA.le M (k, μ))).2 - μ‖ ≤
        G * A / (M : ℝ) := by
  obtain ⟨hk_HG, hμ_HG, hk_box, hμ_box⟩ := mem_SSet_iff.mp hS
  rw [reconstructPair_def]
  simp only [sensorEncodePair_left, sensorEncodePair_right]
  exact ⟨norm_reconstructProfile_sub_le hA hM hk_HG hk_box,
    norm_reconstructProfile_sub_le hA hM hμ_HG hμ_box⟩

/-- Quantitative `O(1 / M)` discretization error for `lotkaSharpeOp` under uniform sensor encoding
and clamped piecewise-linear reconstruction on `SSet`. -/
theorem abs_lotkaSharpeOp_reconstructPair_sub_le {A G : ℝ} (hA : 0 < A) {M : ℕ} (hM : 0 < M)
    {kMin kMax μMin μMax k μ : AgeProfile A}
    (hkMin : ∀ a, 0 ≤ kMin a) (hμMin : ∀ a, 0 ≤ μMin a)
    (hadm : 1 < lotkaSharpeCharFn A hA.le kMin μMax 0)
    (hS : (k, μ) ∈ SSet A G kMin kMax μMin μMax) :
    |lotkaSharpeOp A hA.le
        (reconstructPair A M kMin kMax μMin μMax (sensorEncodePair hA.le M (k, μ))).1
        (reconstructPair A M kMin kMax μMin μMax (sensorEncodePair hA.le M (k, μ))).2 -
      lotkaSharpeOp A hA.le k μ| ≤
      lotkaSharpeOp_lipschitzConst A hA.le kMin kMax μMax *
        (1 + ‖kMax‖ * A) * (G * A / (M : ℝ)) := by
  have hS' := mem_SSet_iff.mp hS
  have hk_le : ∀ a, kMin a ≤ kMax a := fun a ↦ (hS'.2.2.1 a).1.trans (hS'.2.2.1 a).2
  have hμ_le : ∀ a, μMin a ≤ μMax a := fun a ↦ (hS'.2.2.2 a).1.trans (hS'.2.2.2 a).2
  let pRec := reconstructPair A M kMin kMax μMin μMax (sensorEncodePair hA.le M (k, μ))
  have hb := reconstructPair_bounds (A := A) (M := M) hk_le hμ_le (sensorEncodePair hA.le M (k, μ))
  have hlip := (lotkaSharpeOp_lipschitz_of_bounds hA hkMin hμMin hadm
    hS'.2.2.1 hS'.2.2.2 hb.1 hb.2).2
  obtain ⟨hdk, hdμ⟩ := norm_reconstructPair_sub_le_of_mem_SSet hA hM hS
  have hL_nn : 0 ≤ lotkaSharpeOp_lipschitzConst A hA.le kMin kMax μMax := by
    have hL1_le := lotkaSharpeOp_lipschitzConst₁_le hkMin hμMin
      (fun a ↦ (hμMin a).trans (hμ_le a)) hk_le hμ_le hadm
    have hadm_min : IsLotkaSharpeAdmissible A hA.le kMin μMax :=
      ⟨hkMin, fun a ↦ (hμMin a).trans (hμ_le a), hadm⟩
    have hζmin := lotkaSharpeOp_pos hadm_min
    have hζmax := lotkaSharpeOp_pos (isLotkaSharpeAdmissible_mono hadm_min hμMin hk_le hμ_le)
    have hκ := kappaOp_zero_pos hadm_min
    have hL1_nn : 0 ≤ lotkaSharpeOp_lipschitzConst₁ A hA.le kMin kMax μMin μMax := by
      rw [lotkaSharpeOp_lipschitzConst₁_def]
      exact div_nonneg (by linarith [Real.one_le_exp (mul_nonneg hζmax.le hA.le)]) (by positivity)
    exact hL1_nn.trans hL1_le
  calc |lotkaSharpeOp A hA.le pRec.1 pRec.2 - lotkaSharpeOp A hA.le k μ|
      ≤ lotkaSharpeOp_lipschitzConst A hA.le kMin kMax μMax * ‖pRec.1 - k‖ +
          lotkaSharpeOp_lipschitzConst A hA.le kMin kMax μMax * ‖kMax‖ * A * ‖pRec.2 - μ‖ := hlip
    _ ≤ lotkaSharpeOp_lipschitzConst A hA.le kMin kMax μMax * (G * A / (M : ℝ)) +
          lotkaSharpeOp_lipschitzConst A hA.le kMin kMax μMax * ‖kMax‖ * A *
            (G * A / (M : ℝ)) := by gcongr
    _ = lotkaSharpeOp_lipschitzConst A hA.le kMin kMax μMax *
          (1 + ‖kMax‖ * A) * (G * A / (M : ℝ)) := by ring

end GridReconstruction

/-! ### Universal Neural-Operator Approximability of the Lotka-Sharpe Operator -/

section UniversalOperatorApproximation

private lemma not_isPolynomialFun_sigmoid : ¬ NeuralNetwork.IsPolynomialFun Real.sigmoid := by
  intro hpoly
  obtain ⟨d, ε, hε, hbad⟩ :=
    NeuralNetwork.not_exists_singleHiddenLayer_isPolynomialFun_approx_Icc hpoly
  obtain ⟨N, w₁, b₁, w₂, b₂, hgood⟩ :=
    NeuralNetwork.exists_singleHiddenLayer1D_sigmoid_approx_Icc (a := 0) (b := 1)
      (f := fun x : ℝ ↦ x ^ d) (continuous_pow d).continuousOn hε
  obtain ⟨x, hx, hle⟩ := hbad N w₁ b₁ w₂ b₂
  exact not_lt_of_ge hle (hgood x hx)

/-- **Neural-Operator Approximability of the Lotka-Sharpe Mapping**: for any age horizon `A > 0`,
ordered nonnegative envelope profiles `kMin ≤ kMax` and `μMin ≤ μMax` with net reproductive number
`lotkaSharpeCharFn A hA.le kMin μMax 0 > 1`, any continuous non-polynomial activation `σ : ℝ → ℝ`,
and any tolerance `δ > 0`, there exist a positive grid subdivision count `M : ℕ` (`0 < M`) and a
single-hidden-layer `LotkaSharpeNeuralOperator A M` uniformly approximating `lotkaSharpeOp` strictly
within `δ` (hence `≤ δ`) across `SSet A G kMin kMax μMin μMax`. -/
theorem lotkaSharpeOp_neural_approx {A G : ℝ} (hA : 0 < A)
    {kMin kMax μMin μMax : AgeProfile A}
    (hkMin : ∀ a, 0 ≤ kMin a) (hμMin : ∀ a, 0 ≤ μMin a)
    (hk_le : ∀ a, kMin a ≤ kMax a) (hμ_le : ∀ a, μMin a ≤ μMax a)
    (hadm : 1 < lotkaSharpeCharFn A hA.le kMin μMax 0)
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hnotpoly : ¬ NeuralNetwork.IsPolynomialFun σ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (M : ℕ) (op : LotkaSharpeNeuralOperator A M),
      0 < M ∧
      (∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin (2 * (M + 1))) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ),
        op.ann = NeuralNetwork.ANN.singleHiddenLayer W₁ b₁ w₂ b₂) ∧
      ∀ k μ : AgeProfile A, (k, μ) ∈ SSet A G kMin kMax μMin μMax →
        |lotkaSharpeOp A hA.le k μ - op.eval σ k μ| < δ ∧
          |lotkaSharpeOp A hA.le k μ - op.eval σ k μ| ≤ δ := by
  let B : ℝ :=
    |lotkaSharpeOp_lipschitzConst A hA.le kMin kMax μMax| * (1 + ‖kMax‖ * A) * (max G 0 * A)
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max 0 (B / (δ / 2)))
  have hM_pos_real : (0 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_left 0 _) hM_gt
  have hM_pos : 0 < M := Nat.cast_pos.mp hM_pos_real
  have hdisc_lt : B / (M : ℝ) < δ / 2 :=
    (div_lt_iff₀ hM_pos_real).mpr
      (((div_lt_iff₀ (half_pos hδ)).mp (lt_of_le_of_lt (le_max_right 0 _) hM_gt)).trans_eq
        (mul_comm (M : ℝ) (δ / 2)))
  let K : Set (EuclideanSpace ℝ (Fin (2 * (M + 1)))) :=
    sensorEncodePair hA.le M '' SSet A G kMin kMax μMin μMax
  have hK_compact : IsCompact K :=
    (isCompact_SSet A G kMin kMax μMin μMax).image (continuous_sensorEncodePair hA.le M)
  let targetFn : EuclideanSpace ℝ (Fin (2 * (M + 1))) → ℝ := fun x ↦
    lotkaSharpeOp A hA.le (reconstructPair A M kMin kMax μMin μMax x).1
      (reconstructPair A M kMin kMax μMin μMax x).2
  have htarget_cont : ContinuousOn targetFn K :=
    (continuous_lotkaSharpeOp_comp_reconstructPair hA M hkMin hμMin hk_le hμ_le hadm).continuousOn
  obtain ⟨N, W₁, b₁, w₂, b₂, hnn⟩ :=
    NeuralNetwork.exists_singleHiddenLayer_approx_compact_of_not_polynomial hσ hnotpoly
      hK_compact htarget_cont (half_pos hδ)
  let op : LotkaSharpeNeuralOperator A M :=
    LotkaSharpeNeuralOperator.singleHiddenLayer hA.le W₁ b₁ w₂ b₂
  refine ⟨M, op, hM_pos, ⟨N, W₁, b₁, w₂, b₂, rfl⟩, fun k μ hS ↦ ?_⟩
  let x := sensorEncodePair hA.le M (k, μ)
  have herr_nn : |op.eval σ k μ - targetFn x| < δ / 2 := hnn x ⟨(k, μ), hS, rfl⟩
  have herr_disc : |targetFn x - lotkaSharpeOp A hA.le k μ| < δ / 2 := by
    have h1 := abs_lotkaSharpeOp_reconstructPair_sub_le hA hM_pos hkMin hμMin hadm hS
    have hG_le : G * A ≤ max G 0 * A := mul_le_mul_of_nonneg_right (le_max_left G 0) hA.le
    have hG_nn : 0 ≤ G := by
      have hk_HG := mem_HGSet_iff.mp (mem_SSet_iff.mp hS).1
      linarith [norm_nonneg k,
        Metric.lipschitzSeminorm_nonneg (k : Set.Icc (0 : ℝ) A → ℝ), hk_HG.2.2]
    have h2 : lotkaSharpeOp_lipschitzConst A hA.le kMin kMax μMax *
        (1 + ‖kMax‖ * A) * (G * A / (M : ℝ)) ≤ B / (M : ℝ) := by
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hM_pos_real.le
      dsimp [B]
      refine mul_le_mul ?_ hG_le (mul_nonneg hG_nn hA.le) (by positivity)
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    exact (h1.trans h2).trans_lt hdisc_lt
  have htot : |lotkaSharpeOp A hA.le k μ - op.eval σ k μ| < δ := by
    calc |lotkaSharpeOp A hA.le k μ - op.eval σ k μ|
        = |(lotkaSharpeOp A hA.le k μ - targetFn x) + (targetFn x - op.eval σ k μ)| := by ring_nf
      _ ≤ |lotkaSharpeOp A hA.le k μ - targetFn x| + |targetFn x - op.eval σ k μ| :=
          abs_add_le _ _
      _ = |targetFn x - lotkaSharpeOp A hA.le k μ| + |op.eval σ k μ - targetFn x| := by
          rw [abs_sub_comm, abs_sub_comm (targetFn x) (op.eval σ k μ)]
      _ < δ / 2 + δ / 2 := add_lt_add herr_disc herr_nn
      _ = δ := add_halves δ
  exact ⟨htot, htot.le⟩

/-- Specialization of `lotkaSharpeOp_neural_approx` to the logistic activation `Real.sigmoid`. -/
theorem lotkaSharpeOp_sigmoid_neural_approx {A G : ℝ} (hA : 0 < A)
    {kMin kMax μMin μMax : AgeProfile A}
    (hkMin : ∀ a, 0 ≤ kMin a) (hμMin : ∀ a, 0 ≤ μMin a)
    (hk_le : ∀ a, kMin a ≤ kMax a) (hμ_le : ∀ a, μMin a ≤ μMax a)
    (hadm : 1 < lotkaSharpeCharFn A hA.le kMin μMax 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (M : ℕ) (op : LotkaSharpeNeuralOperator A M),
      0 < M ∧
      (∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin (2 * (M + 1))) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ),
        op.ann = NeuralNetwork.ANN.singleHiddenLayer W₁ b₁ w₂ b₂) ∧
      ∀ k μ : AgeProfile A, (k, μ) ∈ SSet A G kMin kMax μMin μMax →
        |lotkaSharpeOp A hA.le k μ - op.eval Real.sigmoid k μ| < δ ∧
          |lotkaSharpeOp A hA.le k μ - op.eval Real.sigmoid k μ| ≤ δ :=
  lotkaSharpeOp_neural_approx hA hkMin hμMin hk_le hμ_le hadm
    (NeuralNetwork.contDiff_sigmoid' (k := 0)).continuous not_isPolynomialFun_sigmoid hδ

end UniversalOperatorApproximation

/-! ### Non-Vacuity Witness on Age-Varying Demographic Profiles -/

section NonVacuity

private noncomputable def affineAgeProfile {A : ℝ} (c₀ c₁ : ℝ) : AgeProfile A :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun a : Set.Icc (0 : ℝ) A ↦ c₀ + c₁ * a.1,
      continuous_const.add (continuous_const.mul continuous_subtype_val)⟩

private lemma affineAgeProfile_mem_HGSet {A G c₀ c₁ : ℝ} (hA : 0 ≤ A)
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hbound : c₀ + c₁ * A + c₁ ≤ G) :
    affineAgeProfile (A := A) c₀ c₁ ∈ HGSet A G := by
  rw [mem_HGSet_iff]
  have hnn : ∀ a : Set.Icc (0 : ℝ) A, 0 ≤ affineAgeProfile c₀ c₁ a := fun a ↦
    add_nonneg hc₀ (mul_nonneg hc₁ a.2.1)
  let L : ℝ≥0 := ⟨c₁, hc₁⟩
  have hlip : LipschitzWith L (affineAgeProfile (A := A) c₀ c₁ : Set.Icc (0 : ℝ) A → ℝ) := by
    refine LipschitzWith.of_dist_le_mul fun a s ↦ ?_
    change |c₀ + c₁ * a.1 - (c₀ + c₁ * s.1)| ≤ c₁ * dist a s
    rw [show c₀ + c₁ * a.1 - (c₀ + c₁ * s.1) = c₁ * (a.1 - s.1) by ring,
      abs_mul, abs_of_nonneg hc₁, Subtype.dist_eq, Real.dist_eq]
  have hnorm : ‖affineAgeProfile (A := A) c₀ c₁‖ ≤ c₀ + c₁ * A := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun a ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn a)]
    change c₀ + c₁ * a.1 ≤ c₀ + c₁ * A
    linarith [mul_le_mul_of_nonneg_left a.2.2 hc₁]
  have hsemi : Metric.lipschitzSeminorm
      (affineAgeProfile (A := A) c₀ c₁ : Set.Icc (0 : ℝ) A → ℝ) ≤ c₁ :=
    Metric.lipschitzSeminorm_le_coe hlip
  exact ⟨hnn, hlip.isLipschitz, by linarith⟩

/-- Concrete non-vacuity check on strictly age-varying (non-constant) demographic envelopes on
`[0, 2]`: `SSet` contains distinct profiles `(kMin, μMax) ≠ (kMax, μMin)`, and for every `δ > 0`
there exists a single-hidden-layer `Real.sigmoid`-activated `LotkaSharpeNeuralOperator` uniformly
approximating `lotkaSharpeOp` across `SSet`. -/
theorem exists_ageVarying_sigmoid_neural_approx {δ : ℝ} (hδ : 0 < δ) :
    ∃ (kMin kMax μMin μMax : AgeProfile 2) (M : ℕ) (op : LotkaSharpeNeuralOperator 2 M),
      kMin ≠ kMax ∧ μMin ≠ μMax ∧
      (kMin, μMax) ∈ SSet 2 10 kMin kMax μMin μMax ∧
      (kMax, μMin) ∈ SSet 2 10 kMin kMax μMin μMax ∧
      0 < M ∧
      ∀ k μ : AgeProfile 2, (k, μ) ∈ SSet 2 10 kMin kMax μMin μMax →
        |lotkaSharpeOp 2 (by norm_num) k μ - op.eval Real.sigmoid k μ| < δ := by
  have hA : (0 : ℝ) < 2 := by norm_num
  let kMin : AgeProfile 2 := affineAgeProfile 1 (1 / 4)
  let kMax : AgeProfile 2 := affineAgeProfile 2 (1 / 2)
  let μMin : AgeProfile 2 := affineAgeProfile (1 / 40) (1 / 40)
  let μMax : AgeProfile 2 := affineAgeProfile (1 / 20) (1 / 20)
  have hkMin_HG : kMin ∈ HGSet 2 10 := affineAgeProfile_mem_HGSet hA.le (by norm_num)
    (by norm_num) (by norm_num)
  have hkMax_HG : kMax ∈ HGSet 2 10 := affineAgeProfile_mem_HGSet hA.le (by norm_num)
    (by norm_num) (by norm_num)
  have hμMin_HG : μMin ∈ HGSet 2 10 := affineAgeProfile_mem_HGSet hA.le (by norm_num)
    (by norm_num) (by norm_num)
  have hμMax_HG : μMax ∈ HGSet 2 10 := affineAgeProfile_mem_HGSet hA.le (by norm_num)
    (by norm_num) (by norm_num)
  have hk_le : ∀ a : Set.Icc (0 : ℝ) 2, kMin a ≤ kMax a := fun a ↦ by
    change 1 + (1 / 4 : ℝ) * a.1 ≤ 2 + (1 / 2 : ℝ) * a.1; linarith [a.2.1]
  have hμ_le : ∀ a : Set.Icc (0 : ℝ) 2, μMin a ≤ μMax a := fun a ↦ by
    change 1 / 40 + (1 / 40 : ℝ) * a.1 ≤ 1 / 20 + (1 / 20 : ℝ) * a.1; linarith [a.2.1]
  have hk_ne : kMin ≠ kMax := fun h ↦ by
    have h0 := congrArg (fun f : AgeProfile 2 ↦ f ⟨0, ⟨le_rfl, hA.le⟩⟩) h
    change (1 : ℝ) + (1 / 4) * 0 = 2 + (1 / 2) * 0 at h0; norm_num at h0
  have hμ_ne : μMin ≠ μMax := fun h ↦ by
    have h0 := congrArg (fun f : AgeProfile 2 ↦ f ⟨0, ⟨le_rfl, hA.le⟩⟩) h
    change (1 / 40 : ℝ) + (1 / 40) * 0 = 1 / 20 + (1 / 20) * 0 at h0; norm_num at h0
  have hadm : 1 < lotkaSharpeCharFn 2 hA.le kMin μMax 0 := by
    rw [lotkaSharpeCharFn_def]
    have hcontR : Continuous (fun a : ℝ ↦ extendProfile hA.le kMin a *
        Real.exp (-0 * a - ∫ s in (0 : ℝ)..a, extendProfile hA.le μMax s)) :=
      (continuous_extendProfile hA.le kMin).mul ((continuous_const.mul continuous_id).sub
        (intervalIntegral.continuous_primitive
          (fun x y ↦ intervalIntegrable_extendProfile hA.le μMax x y) 0)).rexp
    have hlow : ∫ _a in (0 : ℝ)..2, (7 / 10 : ℝ) ≤
        ∫ a in (0 : ℝ)..2, extendProfile hA.le kMin a *
          Real.exp (-0 * a - ∫ s in (0 : ℝ)..a, extendProfile hA.le μMax s) := by
      refine intervalIntegral.integral_mono_on hA.le intervalIntegrable_const
        (hcontR.intervalIntegrable 0 2) fun a ha ↦ ?_
      have hk1 : (1 : ℝ) ≤ extendProfile hA.le kMin a := by
        rw [extendProfile_apply_mem hA.le kMin ha]
        change (1 : ℝ) ≤ 1 + (1 / 4) * a; linarith [ha.1]
      have hμ_int : ∫ s in (0 : ℝ)..a, extendProfile hA.le μMax s ≤ 3 / 10 := by
        have hc := intervalIntegral.integral_mono_on ha.1
          (intervalIntegrable_extendProfile hA.le μMax 0 a) intervalIntegrable_const fun s hs ↦ by
            have hsm : s ∈ Set.Icc (0 : ℝ) 2 := ⟨hs.1, hs.2.trans ha.2⟩
            rw [extendProfile_apply_mem hA.le μMax hsm]
            change 1 / 20 + (1 / 20 : ℝ) * s ≤ 3 / 20; linarith [hsm.2]
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hc; linarith [ha.2]
      have hexp : (7 / 10 : ℝ) ≤
          Real.exp (-0 * a - ∫ s in (0 : ℝ)..a, extendProfile hA.le μMax s) :=
        (by linarith [Real.one_sub_le_exp_neg (3 / 10 : ℝ)] :
          (7 / 10 : ℝ) ≤ Real.exp (-(3 / 10 : ℝ))).trans (Real.exp_le_exp.mpr (by linarith))
      exact (by norm_num : (7 / 10 : ℝ) = 1 * (7 / 10)).trans_le
        (mul_le_mul hk1 hexp (by norm_num) (by linarith))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
    exact lt_of_lt_of_le (by norm_num) hlow
  obtain ⟨M, op, hM_pos, _, happrox⟩ := lotkaSharpeOp_sigmoid_neural_approx (G := 10) hA
    (mem_HGSet_iff.mp hkMin_HG).1 (mem_HGSet_iff.mp hμMin_HG).1 hk_le hμ_le hadm hδ
  exact ⟨kMin, kMax, μMin, μMax, M, op, hk_ne, hμ_ne,
    nonempty_SSet hkMin_HG hμMax_HG hk_le hμ_le,
    ⟨hkMax_HG, hμMin_HG, fun a ↦ ⟨hk_le a, le_rfl⟩, fun a ↦ ⟨le_rfl, hμ_le a⟩⟩,
    hM_pos, fun k μ hS ↦ (happrox k μ hS).1⟩

end NonVacuity

end Papers.arxiv_2604_03892

end
