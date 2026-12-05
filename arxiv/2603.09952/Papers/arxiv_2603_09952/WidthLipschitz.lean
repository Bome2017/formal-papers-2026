module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruihan Xu, Jiajin Li, Yiping Lu, "On the
   Width Scaling of Neural Optimizers Under Matrix Operator Norms I: Row/Column Normalization
   and Hyperparameter Transfer", arXiv:2603.09952 (v1), https://arxiv.org/abs/2603.09952.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2603_09952.NeuralNet

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Width-Independent Lipschitz Continuity Under Mean-Normalized Geometry (`arXiv:2603.09952v1`)

Formalization of Section 2.2 and Appendix A Lemma
`\label{lem:Mlip-set}` of `arXiv:2603.09952v1` under standard Lean axioms:

- **Convex norm-ball Lipschitz lemma**:
  `abs_sub_le_of_directional_fderiv_le_on_ball` and
  `abs_sub_le_of_directional_fderiv_le_on_weightBall`.
- **Cross-layer norm-compatibility chaining**:
  `iteratedMulVec`, `norm_toMeanLp_iteratedMulVec_le_prod`, and
  `norm_toMeanLp_iteratedMulVec_le_pow` for `(p, mean) → (q, mean)` operator norms (`1 ≤ p ≤ q`).
- **Single-block parameter embeddings and backpropagation**:
  canonical block embeddings `embedW₁`, `embedWMid`, `embedWLast`, `embedB₁`, `embedBMid`,
  `embedBLast` into `NetWeights p q h d w`, exact block-norm identities, additive parameter and
  directional-derivative decompositions, and per-block backpropagation formulas.
- **Width-independent Lipschitz bounds**:
  `lipConstDimFree`, `lipConstHiddenFree`, uniform directional-derivative bound
  `abs_fderiv_netLoss_le`, fully dimension-free Lipschitz bound
  `netLoss_lipschitz_dimFree` (`σ(0) = 0`, `‖x‖_1 ≤ C`), and hidden-width-independent Lipschitz
  bound `netLoss_lipschitz_hiddenWidthFree` (`‖x‖_2 ≤ C`, arbitrary `σ(0)`).
- **Decoupled weight-decay ball invariance (`template.tex` Remark in Section 2.2)**:
  `weightDecayStep`, one-step contraction `norm_weightDecayStep_le`, ball invariance
  `norm_weightDecayStep_le_radius`, and trajectory bound `norm_weightDecay_iter_le`.
- **Joint satisfiability**: explicit non-degenerate multi-layer neural network configuration
  `netLoss_lipschitz_nonvacuous` jointly satisfying all hypotheses of both Lipschitz theorems.

## Main declarations

- `abs_sub_le_of_directional_fderiv_le_on_ball`,
  `abs_sub_le_of_directional_fderiv_le_on_weightBall`: Lemma `\label{lem:Mlip-set}`.
- `iteratedMulVec`, `norm_toMeanLp_iteratedMulVec_le_prod`,
  `norm_toMeanLp_iteratedMulVec_le_pow`: norm-compatibility chaining.
- `embedW₁`, `embedWMid`, `embedWLast`, `embedB₁`, `embedBMid`, `embedBLast`,
  `netWeights_eq_sum_embeds`, `fderiv_evalNet_eq_sum_embeds`: block decomposition and
  backpropagation.
- `lipConstDimFree`, `lipConstHiddenFree`, `abs_fderiv_netLoss_le`, `netLoss_lipschitz_dimFree`,
  `netLoss_lipschitz_hiddenWidthFree`: Theorem `\label{thm:width-lip}`.
- `weightDecayStep`, `norm_weightDecayStep_le_radius`, `norm_weightDecay_iter_le`: decoupled
  weight-decay parameter-ball invariance.
- `netLoss_lipschitz_nonvacuous`: non-degenerate joint satisfiability.

## Source correspondence

- `\label{lem:Mlip-set}`: `abs_sub_le_of_directional_fderiv_le_on_ball`,
  `abs_sub_le_of_directional_fderiv_le_on_weightBall`
- `\label{cond:norm-compat}`: `iteratedMulVec`, `norm_toMeanLp_iteratedMulVec_le_prod`,
  `norm_toMeanLp_iteratedMulVec_le_pow`
- `\label{eq:goal-dir-bound}`: `abs_fderiv_netLoss_le`
- `\label{eq:first_deri}`: `embedW₁`, `embedWMid`, `embedWLast`, `embedB₁`, `embedBMid`,
  `embedBLast`, `netWeights_eq_sum_embeds`, `fderiv_evalNet_eq_sum_embeds`,
  `dActHidden_embedW₁_zero`, `dActHidden_embedWMid_self`, `dActHidden_succ_of_zero_at`
- `\label{thm:width-lip}`: `lipConstDimFree`, `lipConstHiddenFree`, `netLoss_lipschitz_dimFree`,
  `netLoss_lipschitz_hiddenWidthFree`

## Formalization Notes

Theorem `\label{thm:width-lip}` is formalized in two sharp forms: `netLoss_lipschitz_dimFree`
under `σ(0) = 0` and `‖x‖_1 ≤ C` (completely independent of `w, d, p, q`), and
`netLoss_lipschitz_hiddenWidthFree` under the stated `‖x‖_2 ≤ C` and arbitrary `σ(0)` (completely
independent of hidden width `w` and exponents `p, q`, with explicit dependence on `d` and
`|σ(0)|`). See `README.md#formalization-notes` and `Papers/arxiv_2603_09952/Errata.lean` for
counterexamples showing
both dependencies are necessary.
-/

public section

open Filter Finset Matrix
open scoped ENNReal

namespace Papers.arxiv_2603_09952

/-! ### Appendix A Lemma `\label{lem:Mlip-set}`: Lipschitz from directional derivatives -/

section DirectionalLipschitz

/-- Convex norm-ball Lipschitz lemma: if `f : E → ℝ` is differentiable on
`Metric.closedBall 0 C` and `|fderiv ℝ f z Δ| ≤ M` for all `z ∈ Metric.closedBall 0 C` and
`‖Δ‖ ≤ 1`, then `f` is `M`-Lipschitz on `Metric.closedBall 0 C`. -/
theorem abs_sub_le_of_directional_fderiv_le_on_ball {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {C M : ℝ} {f : E → ℝ}
    (hf : ∀ z ∈ Metric.closedBall (0 : E) C, DifferentiableAt ℝ f z)
    (hM : ∀ z ∈ Metric.closedBall (0 : E) C, ∀ Δ : E, ‖Δ‖ ≤ 1 → |fderiv ℝ f z Δ| ≤ M) :
    ∀ x ∈ Metric.closedBall (0 : E) C, ∀ y ∈ Metric.closedBall (0 : E) C,
      |f x - f y| ≤ M * ‖x - y‖ := by
  intro x hx y hy
  have hM0 : 0 ≤ M := by simpa using hM x hx 0 (by norm_num)
  have hnorm : ∀ z ∈ Metric.closedBall (0 : E) C, ‖fderiv ℝ f z‖ ≤ M := fun z hz ↦ by
    refine ContinuousLinearMap.opNorm_le_bound (fderiv ℝ f z) hM0 fun v ↦ ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
      have hunit : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hv_pos.le),
          inv_mul_cancel₀ hv_pos.ne']
      have hfv := hM z hz (‖v‖⁻¹ • v) hunit
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 hv_pos.le),
        inv_mul_le_iff₀ hv_pos] at hfv
      simpa [Real.norm_eq_abs, mul_comm] using hfv
  simpa only [Real.norm_eq_abs, norm_sub_rev x y] using
    (convex_closedBall (0 : E) C).norm_image_sub_le_of_norm_fderiv_le hf hnorm hy hx

/-- Specialization of Lemma `\label{lem:Mlip-set}` to the neural-network parameter ball
`weightBall p q h d w C` (`Ω_C`). -/
theorem abs_sub_le_of_directional_fderiv_le_on_weightBall {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ} {C M : ℝ}
    {f : NetWeights p q h d w → ℝ}
    (hf : ∀ z ∈ weightBall p q h d w C, DifferentiableAt ℝ f z)
    (hM : ∀ Θ ∈ weightBall p q h d w C, ∀ Δ : NetWeights p q h d w, ‖Δ‖ ≤ 1 →
      |fderiv ℝ f Θ Δ| ≤ M) :
    ∀ Θ₁ ∈ weightBall p q h d w C, ∀ Θ₂ ∈ weightBall p q h d w C,
      |f Θ₁ - f Θ₂| ≤ M * ‖Θ₁ - Θ₂‖ := by
  rw [weightBall_def] at hf hM ⊢
  exact abs_sub_le_of_directional_fderiv_le_on_ball hf hM

end DirectionalLipschitz

/-! ### Norm-compatibility chaining across layers -/

section NormCompatibilityChaining

/-- Iterated matrix-vector product `W_{m-1} (⋯ (W_0 v))` across `m` consecutive width-`w` linear
layers. -/
def iteratedMulVec {w : ℕ} :
    {m : ℕ} → (Fin m → Matrix (Fin w) (Fin w) ℝ) → (Fin w → ℝ) → (Fin w → ℝ)
  | 0, _, v => v
  | m + 1, W, v =>
      W (Fin.last m) *ᵥ iteratedMulVec (fun i : Fin m ↦ W i.castSucc) v

@[simp]
theorem iteratedMulVec_zero {w : ℕ} (W : Fin 0 → Matrix (Fin w) (Fin w) ℝ) (v : Fin w → ℝ) :
    iteratedMulVec W v = v := by rfl

@[simp]
theorem iteratedMulVec_succ {w m : ℕ} (W : Fin (m + 1) → Matrix (Fin w) (Fin w) ℝ)
    (v : Fin w → ℝ) :
    iteratedMulVec W v =
      W (Fin.last m) *ᵥ iteratedMulVec (fun i : Fin m ↦ W i.castSucc) v := by rfl

/-- Multi-layer operator-norm chaining under `(p, mean) → (q, mean)` with `1 ≤ p ≤ q ≤ ∞`:
monotonicity `‖·‖_{(p, mean)} ≤ ‖·‖_{(q, mean)}` glues consecutive
layers without any width-dependent distortion factor. -/
theorem norm_toMeanLp_iteratedMulVec_le_prod {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) {w m : ℕ}
    (W : Fin m → Matrix (Fin w) (Fin w) ℝ) (v : Fin w → ℝ) :
    ‖toMeanLp q (iteratedMulVec W v)‖ ≤ (∏ i : Fin m, meanOpNorm p q (W i)) * ‖toMeanLp q v‖ := by
  have hp : 1 ≤ p := Fact.out
  induction m with
  | zero =>
    rw [iteratedMulVec_zero, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  | succ m ih =>
    rw [iteratedMulVec_succ, Fin.prod_univ_castSucc]
    set u := iteratedMulVec (fun i : Fin m ↦ W i.castSucc) v
    calc ‖toMeanLp q (W (Fin.last m) *ᵥ u)‖
        ≤ meanOpNorm p q (W (Fin.last m)) * ‖toMeanLp p u‖ :=
          meanOpNorm_mul_vec_le p q (W (Fin.last m)) u
      _ ≤ meanOpNorm p q (W (Fin.last m)) * ‖toMeanLp q u‖ :=
          mul_le_mul_of_nonneg_left (norm_toMeanLp_mono hp hpq u)
            (meanOpNorm_nonneg p q (W (Fin.last m)))
      _ ≤ meanOpNorm p q (W (Fin.last m)) *
            ((∏ i : Fin m, meanOpNorm p q (W i.castSucc)) * ‖toMeanLp q v‖) :=
          mul_le_mul_of_nonneg_left (ih (fun i ↦ W i.castSucc))
            (meanOpNorm_nonneg p q (W (Fin.last m)))
      _ = ((∏ i : Fin m, meanOpNorm p q (W i.castSucc)) * meanOpNorm p q (W (Fin.last m))) *
            ‖toMeanLp q v‖ := by ring

/-- Uniform `C ^ m` multi-layer operator bound under `1 ≤ p ≤ q ≤ ∞`:
if `meanOpNorm p q (W i) ≤ C` for all `i`, then
`‖toMeanLp q (iteratedMulVec W v)‖ ≤ C ^ m * ‖toMeanLp q v‖` independently of `w`. -/
theorem norm_toMeanLp_iteratedMulVec_le_pow {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) {w m : ℕ}
    {W : Fin m → Matrix (Fin w) (Fin w) ℝ} {C : ℝ}
    (hW : ∀ i : Fin m, meanOpNorm p q (W i) ≤ C) (v : Fin w → ℝ) :
    ‖toMeanLp q (iteratedMulVec W v)‖ ≤ C ^ m * ‖toMeanLp q v‖ := by
  have hprod : (∏ i : Fin m, meanOpNorm p q (W i)) ≤ C ^ m := by
    calc ∏ i : Fin m, meanOpNorm p q (W i)
        ≤ ∏ _i : Fin m, C := by
          gcongr with i
          · intro j _
            exact meanOpNorm_nonneg p q (W j)
          · exact hW i
      _ = C ^ m := by simp
  exact (norm_toMeanLp_iteratedMulVec_le_prod hpq W v).trans
    (mul_le_mul_of_nonneg_right hprod (norm_nonneg _))

end NormCompatibilityChaining

/-! ### Single-block parameter embeddings and backpropagation -/

section BlockEmbeddingsAndBackprop

private theorem netWeights_ext {p q : ℝ≥0∞} {h d w : ℕ} {Θ₁ Θ₂ : NetWeights p q h d w}
    (hw₁ : Θ₁.w₁ = Θ₂.w₁) (hwMid : ∀ i, Θ₁.wMid i = Θ₂.wMid i) (hwLast : Θ₁.wLast = Θ₂.wLast)
    (hb₁ : Θ₁.b₁ = Θ₂.b₁) (hbMid : ∀ i, Θ₁.bMid i = Θ₂.bMid i) (hbLast : Θ₁.bLast = Θ₂.bLast) :
    Θ₁ = Θ₂ := by
  rw [← NetWeights.mkRaw_eta Θ₁, ← NetWeights.mkRaw_eta Θ₂, hw₁, funext hwMid, hwLast,
    hb₁, funext hbMid, hbLast]

private theorem lpToMeanOpNorm_zero (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ} :
    lpToMeanOpNorm p q (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  rw [lpToMeanOpNorm_def, lpToMeanCLM_zero, norm_zero]

private theorem meanOpNorm_zero (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m n : ℕ} :
    meanOpNorm p q (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  rw [meanOpNorm_def, toMeanCLM_zero, norm_zero]

private theorem norm_toLp_top_zero {n : ℕ} :
    ‖WithLp.toLp ⊤ (0 : Fin n → ℝ)‖ = 0 := by
  change ‖(0 : PiLp ⊤ (fun _ : Fin n ↦ ℝ))‖ = 0
  exact norm_zero

/-- Canonical embedding of a first-layer weight perturbation `W₁ ∈ ℝ^{w × d}` into
`NetWeights p q h d w`. -/
def embedW₁ (p q : ℝ≥0∞) (h : ℕ) {d w : ℕ} (W₁ : Matrix (Fin w) (Fin d) ℝ) :
    NetWeights p q h d w :=
  NetWeights.mkRaw W₁ 0 0 0 0 0

/-- Canonical embedding of an intermediate hidden-layer weight perturbation `W ∈ ℝ^{w × w}` at
index `i : Fin h` into `NetWeights p q h d w`. -/
def embedWMid (p q : ℝ≥0∞) (d : ℕ) {h w : ℕ} (i : Fin h) (W : Matrix (Fin w) (Fin w) ℝ) :
    NetWeights p q h d w :=
  NetWeights.mkRaw 0 (Pi.single i W) 0 0 0 0

/-- Canonical embedding of an output-layer weight perturbation `WLast ∈ ℝ^{1 × w}` into
`NetWeights p q h d w`. -/
def embedWLast (p q : ℝ≥0∞) (h d : ℕ) {w : ℕ} (WLast : Matrix (Fin 1) (Fin w) ℝ) :
    NetWeights p q h d w :=
  NetWeights.mkRaw 0 0 WLast 0 0 0

/-- Canonical embedding of a first-layer bias perturbation `B₁ ∈ ℝ^w` into
`NetWeights p q h d w`. -/
def embedB₁ (p q : ℝ≥0∞) (h d : ℕ) {w : ℕ} (B₁ : Fin w → ℝ) :
    NetWeights p q h d w :=
  NetWeights.mkRaw 0 0 0 B₁ 0 0

/-- Canonical embedding of an intermediate hidden-layer bias perturbation `B ∈ ℝ^w` at index
`i : Fin h` into `NetWeights p q h d w`. -/
def embedBMid (p q : ℝ≥0∞) (d : ℕ) {h w : ℕ} (i : Fin h) (B : Fin w → ℝ) :
    NetWeights p q h d w :=
  NetWeights.mkRaw 0 0 0 0 (Pi.single i B) 0

/-- Canonical embedding of an output-layer scalar bias perturbation `BLast ∈ ℝ` into
`NetWeights p q h d w`. -/
def embedBLast (p q : ℝ≥0∞) (h d w : ℕ) (BLast : ℝ) :
    NetWeights p q h d w :=
  NetWeights.mkRaw 0 0 0 0 0 BLast

@[simp] theorem embedW₁_w₁ (p q : ℝ≥0∞) (h : ℕ) {d w : ℕ} (W₁ : Matrix (Fin w) (Fin d) ℝ) :
    (embedW₁ p q h W₁).w₁ = W₁ := by simp [embedW₁]
@[simp] theorem embedW₁_wMid (p q : ℝ≥0∞) (h : ℕ) {d w : ℕ} (W₁ : Matrix (Fin w) (Fin d) ℝ)
    (i : Fin h) : (embedW₁ p q h W₁).wMid i = 0 := by simp [embedW₁]
@[simp] theorem embedW₁_wLast (p q : ℝ≥0∞) (h : ℕ) {d w : ℕ} (W₁ : Matrix (Fin w) (Fin d) ℝ) :
    (embedW₁ p q h W₁).wLast = 0 := by simp [embedW₁]
@[simp] theorem embedW₁_b₁ (p q : ℝ≥0∞) (h : ℕ) {d w : ℕ} (W₁ : Matrix (Fin w) (Fin d) ℝ) :
    (embedW₁ p q h W₁).b₁ = 0 := by simp [embedW₁]
@[simp] theorem embedW₁_bMid (p q : ℝ≥0∞) (h : ℕ) {d w : ℕ} (W₁ : Matrix (Fin w) (Fin d) ℝ)
    (i : Fin h) : (embedW₁ p q h W₁).bMid i = 0 := by simp [embedW₁]
@[simp] theorem embedW₁_bLast (p q : ℝ≥0∞) (h : ℕ) {d w : ℕ} (W₁ : Matrix (Fin w) (Fin d) ℝ) :
    (embedW₁ p q h W₁).bLast = 0 := by simp [embedW₁]

@[simp] theorem embedWMid_w₁ (p q : ℝ≥0∞) (d : ℕ) {h w : ℕ} (i : Fin h)
    (W : Matrix (Fin w) (Fin w) ℝ) : (embedWMid p q d i W).w₁ = 0 := by simp [embedWMid]
@[simp] theorem embedWMid_wMid (p q : ℝ≥0∞) (d : ℕ) {h w : ℕ} (i : Fin h)
    (W : Matrix (Fin w) (Fin w) ℝ) (j : Fin h) :
    (embedWMid p q d i W).wMid j =
      (Pi.single i W : Fin h → Matrix (Fin w) (Fin w) ℝ) j := by simp [embedWMid]
@[simp] theorem embedWMid_wLast (p q : ℝ≥0∞) (d : ℕ) {h w : ℕ} (i : Fin h)
    (W : Matrix (Fin w) (Fin w) ℝ) : (embedWMid p q d i W).wLast = 0 := by simp [embedWMid]
@[simp] theorem embedWMid_b₁ (p q : ℝ≥0∞) (d : ℕ) {h w : ℕ} (i : Fin h)
    (W : Matrix (Fin w) (Fin w) ℝ) : (embedWMid p q d i W).b₁ = 0 := by simp [embedWMid]
@[simp] theorem embedWMid_bMid (p q : ℝ≥0∞) (d : ℕ) {h w : ℕ} (i : Fin h)
    (W : Matrix (Fin w) (Fin w) ℝ) (j : Fin h) :
    (embedWMid p q d i W).bMid j = 0 := by simp [embedWMid]
@[simp] theorem embedWMid_bLast (p q : ℝ≥0∞) (d : ℕ) {h w : ℕ} (i : Fin h)
    (W : Matrix (Fin w) (Fin w) ℝ) : (embedWMid p q d i W).bLast = 0 := by simp [embedWMid]

@[simp] theorem embedWLast_w₁ (p q : ℝ≥0∞) (h d : ℕ) {w : ℕ} (WLast : Matrix (Fin 1) (Fin w) ℝ) :
    (embedWLast p q h d WLast).w₁ = 0 := by simp [embedWLast]
@[simp] theorem embedWLast_wMid (p q : ℝ≥0∞) (h d : ℕ) {w : ℕ} (WLast : Matrix (Fin 1) (Fin w) ℝ)
    (i : Fin h) : (embedWLast p q h d WLast).wMid i = 0 := by simp [embedWLast]
@[simp] theorem embedWLast_wLast (p q : ℝ≥0∞) (h d : ℕ) {w : ℕ}
    (WLast : Matrix (Fin 1) (Fin w) ℝ) : (embedWLast p q h d WLast).wLast = WLast := by
  simp [embedWLast]
@[simp] theorem embedWLast_b₁ (p q : ℝ≥0∞) (h d : ℕ) {w : ℕ} (WLast : Matrix (Fin 1) (Fin w) ℝ) :
    (embedWLast p q h d WLast).b₁ = 0 := by simp [embedWLast]
@[simp] theorem embedWLast_bMid (p q : ℝ≥0∞) (h d : ℕ) {w : ℕ} (WLast : Matrix (Fin 1) (Fin w) ℝ)
    (i : Fin h) : (embedWLast p q h d WLast).bMid i = 0 := by simp [embedWLast]
@[simp] theorem embedWLast_bLast (p q : ℝ≥0∞) (h d : ℕ) {w : ℕ}
    (WLast : Matrix (Fin 1) (Fin w) ℝ) : (embedWLast p q h d WLast).bLast = 0 := by
  simp [embedWLast]

@[simp] theorem embedB₁_w₁ (p q : ℝ≥0∞) (h d : ℕ) {w : ℕ} (B₁ : Fin w → ℝ) :
    (embedB₁ p q h d B₁).w₁ = 0 := by simp [embedB₁]
@[simp] theorem embedB₁_wMid (p q : ℝ≥0∞) (h d : ℕ) {w : ℕ} (B₁ : Fin w → ℝ) (i : Fin h) :
    (embedB₁ p q h d B₁).wMid i = 0 := by simp [embedB₁]
@[simp] theorem embedB₁_wLast (p q : ℝ≥0∞) (h d : ℕ) {w : ℕ} (B₁ : Fin w → ℝ) :
    (embedB₁ p q h d B₁).wLast = 0 := by simp [embedB₁]
@[simp] theorem embedB₁_b₁ (p q : ℝ≥0∞) (h d : ℕ) {w : ℕ} (B₁ : Fin w → ℝ) :
    (embedB₁ p q h d B₁).b₁ = B₁ := by simp [embedB₁]
@[simp] theorem embedB₁_bMid (p q : ℝ≥0∞) (h d : ℕ) {w : ℕ} (B₁ : Fin w → ℝ) (i : Fin h) :
    (embedB₁ p q h d B₁).bMid i = 0 := by simp [embedB₁]
@[simp] theorem embedB₁_bLast (p q : ℝ≥0∞) (h d : ℕ) {w : ℕ} (B₁ : Fin w → ℝ) :
    (embedB₁ p q h d B₁).bLast = 0 := by simp [embedB₁]

@[simp] theorem embedBMid_w₁ (p q : ℝ≥0∞) (d : ℕ) {h w : ℕ} (i : Fin h) (B : Fin w → ℝ) :
    (embedBMid p q d i B).w₁ = 0 := by simp [embedBMid]
@[simp] theorem embedBMid_wMid (p q : ℝ≥0∞) (d : ℕ) {h w : ℕ} (i : Fin h) (B : Fin w → ℝ)
    (j : Fin h) : (embedBMid p q d i B).wMid j = 0 := by simp [embedBMid]
@[simp] theorem embedBMid_wLast (p q : ℝ≥0∞) (d : ℕ) {h w : ℕ} (i : Fin h) (B : Fin w → ℝ) :
    (embedBMid p q d i B).wLast = 0 := by simp [embedBMid]
@[simp] theorem embedBMid_b₁ (p q : ℝ≥0∞) (d : ℕ) {h w : ℕ} (i : Fin h) (B : Fin w → ℝ) :
    (embedBMid p q d i B).b₁ = 0 := by simp [embedBMid]
@[simp] theorem embedBMid_bMid (p q : ℝ≥0∞) (d : ℕ) {h w : ℕ} (i : Fin h) (B : Fin w → ℝ)
    (j : Fin h) :
    (embedBMid p q d i B).bMid j =
      (Pi.single i B : Fin h → Fin w → ℝ) j := by simp [embedBMid]
@[simp] theorem embedBMid_bLast (p q : ℝ≥0∞) (d : ℕ) {h w : ℕ} (i : Fin h) (B : Fin w → ℝ) :
    (embedBMid p q d i B).bLast = 0 := by simp [embedBMid]

@[simp] theorem embedBLast_w₁ (p q : ℝ≥0∞) (h d w : ℕ) (BLast : ℝ) :
    (embedBLast p q h d w BLast).w₁ = 0 := by simp [embedBLast]
@[simp] theorem embedBLast_wMid (p q : ℝ≥0∞) (h d w : ℕ) (BLast : ℝ) (i : Fin h) :
    (embedBLast p q h d w BLast).wMid i = 0 := by simp [embedBLast]
@[simp] theorem embedBLast_wLast (p q : ℝ≥0∞) (h d w : ℕ) (BLast : ℝ) :
    (embedBLast p q h d w BLast).wLast = 0 := by simp [embedBLast]
@[simp] theorem embedBLast_b₁ (p q : ℝ≥0∞) (h d w : ℕ) (BLast : ℝ) :
    (embedBLast p q h d w BLast).b₁ = 0 := by simp [embedBLast]
@[simp] theorem embedBLast_bMid (p q : ℝ≥0∞) (h d w : ℕ) (BLast : ℝ) (i : Fin h) :
    (embedBLast p q h d w BLast).bMid i = 0 := by simp [embedBLast]
@[simp] theorem embedBLast_bLast (p q : ℝ≥0∞) (h d w : ℕ) (BLast : ℝ) :
    (embedBLast p q h d w BLast).bLast = BLast := by simp [embedBLast]

/-- Exact block norm of `embedW₁`: `‖embedW₁ p q h W₁‖ = lpToMeanOpNorm 1 q W₁`. -/
@[simp]
theorem norm_embedW₁ (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (h : ℕ) {d w : ℕ}
    (W₁ : Matrix (Fin w) (Fin d) ℝ) :
    ‖embedW₁ p q h W₁‖ = lpToMeanOpNorm 1 q W₁ := by
  have h0 : 0 ≤ lpToMeanOpNorm 1 q W₁ := lpToMeanOpNorm_nonneg 1 q W₁
  apply le_antisymm
  · rw [norm_netWeights_le_iff h0]
    simp only [embedW₁_w₁, embedW₁_wMid, embedW₁_wLast, embedW₁_b₁, embedW₁_bMid, embedW₁_bLast,
      meanOpNorm_zero, norm_toLp_top_zero, abs_zero]
    exact ⟨le_rfl, fun _ ↦ h0, h0, h0, fun _ ↦ h0, h0⟩
  · simpa only [embedW₁_w₁] using lpToMeanOpNorm_w₁_le (embedW₁ p q h W₁)

/-- Exact block norm of `embedWMid`: `‖embedWMid p q d i W‖ = meanOpNorm p q W`. -/
@[simp]
theorem norm_embedWMid (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (d : ℕ) {h w : ℕ}
    (i : Fin h) (W : Matrix (Fin w) (Fin w) ℝ) :
    ‖embedWMid p q d i W‖ = meanOpNorm p q W := by
  have h0 : 0 ≤ meanOpNorm p q W := meanOpNorm_nonneg p q W
  apply le_antisymm
  · rw [norm_netWeights_le_iff h0]
    simp only [embedWMid_w₁, embedWMid_wMid, embedWMid_wLast, embedWMid_b₁, embedWMid_bMid,
      embedWMid_bLast, lpToMeanOpNorm_zero, meanOpNorm_zero, norm_toLp_top_zero, abs_zero]
    refine ⟨h0, fun j ↦ ?_, h0, h0, fun _ ↦ h0, h0⟩
    by_cases hji : j = i
    · subst hji; rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hji, meanOpNorm_zero]; exact h0
  · have hle := meanOpNorm_wMid_le (embedWMid p q d i W) i
    simpa only [embedWMid_wMid, Pi.single_eq_same] using hle

/-- Exact block norm of `embedWLast`: `‖embedWLast p q h d WLast‖ = meanOpNorm p ⊤ WLast`. -/
@[simp]
theorem norm_embedWLast (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (h d : ℕ) {w : ℕ}
    (WLast : Matrix (Fin 1) (Fin w) ℝ) :
    ‖embedWLast p q h d WLast‖ = meanOpNorm p ⊤ WLast := by
  have h0 : 0 ≤ meanOpNorm p ⊤ WLast := meanOpNorm_nonneg p ⊤ WLast
  apply le_antisymm
  · rw [norm_netWeights_le_iff h0]
    simp only [embedWLast_w₁, embedWLast_wMid, embedWLast_wLast, embedWLast_b₁, embedWLast_bMid,
      embedWLast_bLast, lpToMeanOpNorm_zero, meanOpNorm_zero, norm_toLp_top_zero, abs_zero]
    exact ⟨h0, fun _ ↦ h0, le_rfl, h0, fun _ ↦ h0, h0⟩
  · simpa only [embedWLast_wLast] using meanOpNorm_wLast_le (embedWLast p q h d WLast)

/-- Exact block norm of `embedB₁`: `‖embedB₁ p q h d B₁‖ = ‖WithLp.toLp ⊤ B₁‖`. -/
@[simp]
theorem norm_embedB₁ (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (h d : ℕ) {w : ℕ}
    (B₁ : Fin w → ℝ) :
    ‖embedB₁ p q h d B₁‖ = ‖WithLp.toLp ⊤ B₁‖ := by
  have h0 : 0 ≤ ‖WithLp.toLp ⊤ B₁‖ := norm_nonneg _
  apply le_antisymm
  · rw [norm_netWeights_le_iff h0]
    simp only [embedB₁_w₁, embedB₁_wMid, embedB₁_wLast, embedB₁_b₁, embedB₁_bMid, embedB₁_bLast,
      lpToMeanOpNorm_zero, meanOpNorm_zero, norm_toLp_top_zero, abs_zero]
    exact ⟨h0, fun _ ↦ h0, h0, le_rfl, fun _ ↦ h0, h0⟩
  · simpa only [embedB₁_b₁] using norm_b₁_le (embedB₁ p q h d B₁)

/-- Exact block norm of `embedBMid`: `‖embedBMid p q d i B‖ = ‖WithLp.toLp ⊤ B‖`. -/
@[simp]
theorem norm_embedBMid (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (d : ℕ) {h w : ℕ}
    (i : Fin h) (B : Fin w → ℝ) :
    ‖embedBMid p q d i B‖ = ‖WithLp.toLp ⊤ B‖ := by
  have h0 : 0 ≤ ‖WithLp.toLp ⊤ B‖ := norm_nonneg _
  apply le_antisymm
  · rw [norm_netWeights_le_iff h0]
    simp only [embedBMid_w₁, embedBMid_wMid, embedBMid_wLast, embedBMid_b₁, embedBMid_bMid,
      embedBMid_bLast, lpToMeanOpNorm_zero, meanOpNorm_zero, norm_toLp_top_zero, abs_zero]
    refine ⟨h0, fun _ ↦ h0, h0, h0, fun j ↦ ?_, h0⟩
    by_cases hji : j = i
    · subst hji; rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hji, norm_toLp_top_zero]; exact h0
  · have hle := norm_bMid_le (embedBMid p q d i B) i
    simpa only [embedBMid_bMid, Pi.single_eq_same] using hle

/-- Exact block norm of `embedBLast`: `‖embedBLast p q h d w BLast‖ = |BLast|`. -/
@[simp]
theorem norm_embedBLast (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (h d w : ℕ)
    (BLast : ℝ) :
    ‖embedBLast p q h d w BLast‖ = |BLast| := by
  have h0 : 0 ≤ |BLast| := abs_nonneg _
  apply le_antisymm
  · rw [norm_netWeights_le_iff h0]
    simp only [embedBLast_w₁, embedBLast_wMid, embedBLast_wLast, embedBLast_b₁, embedBLast_bMid,
      embedBLast_bLast, lpToMeanOpNorm_zero, meanOpNorm_zero, norm_toLp_top_zero]
    exact ⟨h0, fun _ ↦ h0, h0, h0, fun _ ↦ h0, le_rfl⟩
  · simpa only [embedBLast_bLast] using abs_bLast_le (embedBLast p q h d w BLast)

private theorem sum_w₁ {p q : ℝ≥0∞} {h d w : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → NetWeights p q h d w) : (∑ i ∈ s, f i).w₁ = ∑ i ∈ s, (f i).w₁ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem sum_wMid {p q : ℝ≥0∞} {h d w : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → NetWeights p q h d w) (j : Fin h) :
    (∑ i ∈ s, f i).wMid j = ∑ i ∈ s, (f i).wMid j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem sum_wLast {p q : ℝ≥0∞} {h d w : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → NetWeights p q h d w) : (∑ i ∈ s, f i).wLast = ∑ i ∈ s, (f i).wLast := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem sum_b₁ {p q : ℝ≥0∞} {h d w : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → NetWeights p q h d w) : (∑ i ∈ s, f i).b₁ = ∑ i ∈ s, (f i).b₁ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem sum_bMid {p q : ℝ≥0∞} {h d w : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → NetWeights p q h d w) (j : Fin h) :
    (∑ i ∈ s, f i).bMid j = ∑ i ∈ s, (f i).bMid j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem sum_bLast {p q : ℝ≥0∞} {h d w : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → NetWeights p q h d w) : (∑ i ∈ s, f i).bLast = ∑ i ∈ s, (f i).bLast := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Additive block decomposition of any parameter tuple `Θ : NetWeights p q h d w` into its six
layer-weight and bias components. -/
theorem netWeights_eq_sum_embeds {p q : ℝ≥0∞} {h d w : ℕ} (Θ : NetWeights p q h d w) :
    Θ = embedW₁ p q h Θ.w₁ +
      (∑ i : Fin h, embedWMid p q d i (Θ.wMid i)) +
      embedWLast p q h d Θ.wLast +
      embedB₁ p q h d Θ.b₁ +
      (∑ i : Fin h, embedBMid p q d i (Θ.bMid i)) +
      embedBLast p q h d w Θ.bLast := by
  refine netWeights_ext ?_ (fun j ↦ ?_) ?_ ?_ (fun j ↦ ?_) ?_
  · simp [sum_w₁]
  · simp [sum_wMid]
  · simp [sum_wLast]
  · simp [sum_b₁]
  · simp [sum_bMid]
  · simp [sum_bLast]

/-- Additive block decomposition of the directional derivative `fderiv ℝ (evalNet σ x) Θ Δ` into
the sum of single-block weight and bias directional derivatives (`template.tex` Eq. before
`\label{eq:sigma-lip}`). -/
theorem fderiv_evalNet_eq_sum_embeds {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    (σ : ℝ → ℝ) (x : Fin d → ℝ) (Θ Δ : NetWeights p q h d w) :
    fderiv ℝ (evalNet σ x) Θ Δ =
      fderiv ℝ (evalNet σ x) Θ (embedW₁ p q h Δ.w₁) +
      (∑ i : Fin h, fderiv ℝ (evalNet σ x) Θ (embedWMid p q d i (Δ.wMid i))) +
      fderiv ℝ (evalNet σ x) Θ (embedWLast p q h d Δ.wLast) +
      fderiv ℝ (evalNet σ x) Θ (embedB₁ p q h d Δ.b₁) +
      (∑ i : Fin h, fderiv ℝ (evalNet σ x) Θ (embedBMid p q d i (Δ.bMid i))) +
      fderiv ℝ (evalNet σ x) Θ (embedBLast p q h d w Δ.bLast) := by
  conv_lhs => rw [netWeights_eq_sum_embeds Δ]
  simp only [map_add, map_sum]

/-- Backpropagation base case `j = i = 1` for `W₁`:
`Λ^W_{1, 1} = Σ_1 (ΔW_1 x)`. -/
theorem dActHidden_embedW₁_zero {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (x : Fin d → ℝ) (hk : 0 ≤ h)
    (Θ : NetWeights p q h d w) (W₁ : Matrix (Fin w) (Fin d) ℝ) :
    dActHidden σ x 0 hk Θ (embedW₁ p q h W₁) =
      (fun r ↦ deriv σ (preActHidden σ x Θ 0 hk r)) * (W₁ *ᵥ x) := by
  rw [dActHidden_eq hσ, dPreActHidden_zero_eq, embedW₁_w₁, embedW₁_b₁, add_zero]

/-- Backpropagation base case `j = i = 1` for `b₁`:
`Λ^b_{1, 1} = Σ_1 Δb_1`. -/
theorem dActHidden_embedB₁_zero {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (x : Fin d → ℝ) (hk : 0 ≤ h)
    (Θ : NetWeights p q h d w) (B₁ : Fin w → ℝ) :
    dActHidden σ x 0 hk Θ (embedB₁ p q h d B₁) =
      (fun r ↦ deriv σ (preActHidden σ x Θ 0 hk r)) * B₁ := by
  rw [dActHidden_eq hσ, dPreActHidden_zero_eq, embedB₁_w₁, embedB₁_b₁, Matrix.zero_mulVec,
    zero_add]

private theorem dActHidden_eq_zero_below {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (x : Fin d → ℝ) (Θ Δ : NetWeights p q h d w)
    (hw₁ : Δ.w₁ = 0) (hb₁ : Δ.b₁ = 0)
    (k : ℕ) (hk : k ≤ h)
    (hwMid : ∀ j : Fin h, (j : ℕ) < k → Δ.wMid j = 0)
    (hbMid : ∀ j : Fin h, (j : ℕ) < k → Δ.bMid j = 0) :
    dActHidden σ x k hk Θ Δ = 0 := by
  induction k with
  | zero =>
    rw [dActHidden_eq hσ, dPreActHidden_zero_eq, hw₁, hb₁, Matrix.zero_mulVec, add_zero, mul_zero]
  | succ k ih =>
    have hk' : k ≤ h := Nat.le_of_succ_le hk
    have hprev : dActHidden σ x k hk' Θ Δ = 0 :=
      ih hk' (fun j hj ↦ hwMid j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ hbMid j (Nat.lt_succ_of_lt hj))
    rw [dActHidden_eq hσ, dPreActHidden_succ_eq hσ, hwMid ⟨k, hk⟩ (Nat.lt_succ_self k),
      hbMid ⟨k, hk⟩ (Nat.lt_succ_self k), hprev, Matrix.zero_mulVec, Matrix.mulVec_zero,
      add_zero, add_zero, mul_zero]

/-- Backpropagation diagonal case `j = i` (`2 ≤ i ≤ K - 1`) for `W_i`:
`Λ^W_{i, i} = Σ_i (ΔW_i y_{i-1})`. -/
theorem dActHidden_embedWMid_self {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (x : Fin d → ℝ) (k : ℕ) (hk : k + 1 ≤ h)
    (Θ : NetWeights p q h d w) (W : Matrix (Fin w) (Fin w) ℝ) :
    dActHidden σ x (k + 1) hk Θ (embedWMid p q d ⟨k, hk⟩ W) =
      (fun r ↦ deriv σ (preActHidden σ x Θ (k + 1) hk r)) *
        (W *ᵥ actHidden σ x Θ k (Nat.le_of_succ_le hk)) := by
  have hk' : k ≤ h := Nat.le_of_succ_le hk
  have hzero : dActHidden σ x k hk' Θ (embedWMid p q d ⟨k, hk⟩ W) = 0 :=
    dActHidden_eq_zero_below hσ x Θ (embedWMid p q d ⟨k, hk⟩ W) (by simp) (by simp) k hk'
      (fun j hj ↦ by
        have hne : j ≠ ⟨k, hk⟩ := fun h ↦ hj.ne (congrArg Fin.val h)
        simp [hne])
      (fun _ _ ↦ by simp)
  rw [dActHidden_eq hσ, dPreActHidden_succ_eq hσ, embedWMid_wMid, Pi.single_eq_same,
    embedWMid_bMid, hzero, Matrix.mulVec_zero, add_zero, add_zero]

/-- Backpropagation diagonal case `j = i` (`2 ≤ i ≤ K - 1`) for `b_i`:
`Λ^b_{i, i} = Σ_i Δb_i`. -/
theorem dActHidden_embedBMid_self {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (x : Fin d → ℝ) (k : ℕ) (hk : k + 1 ≤ h)
    (Θ : NetWeights p q h d w) (B : Fin w → ℝ) :
    dActHidden σ x (k + 1) hk Θ (embedBMid p q d ⟨k, hk⟩ B) =
      (fun r ↦ deriv σ (preActHidden σ x Θ (k + 1) hk r)) * B := by
  have hk' : k ≤ h := Nat.le_of_succ_le hk
  have hzero : dActHidden σ x k hk' Θ (embedBMid p q d ⟨k, hk⟩ B) = 0 :=
    dActHidden_eq_zero_below hσ x Θ (embedBMid p q d ⟨k, hk⟩ B) (by simp) (by simp) k hk'
      (fun _ _ ↦ by simp)
      (fun j hj ↦ by
        have hne : j ≠ ⟨k, hk⟩ := fun h ↦ hj.ne (congrArg Fin.val h)
        simp [hne])
  rw [dActHidden_eq hσ, dPreActHidden_succ_eq hσ, embedBMid_wMid, embedBMid_bMid,
    Pi.single_eq_same, hzero, Matrix.zero_mulVec, Matrix.mulVec_zero, add_zero, zero_add]

/-- Backpropagation propagation step `j < i ≤ K - 1`: whenever the
perturbation `Δ` vanishes at layer `k + 1` (`Δ.wMid ⟨k, hk⟩ = 0` and `Δ.bMid ⟨k, hk⟩ = 0`),
`Λ_{i, j} = Σ_i W_i Λ_{i-1, j}`. -/
theorem dActHidden_succ_of_zero_at {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (x : Fin d → ℝ) (k : ℕ) (hk : k + 1 ≤ h)
    (Θ Δ : NetWeights p q h d w) (hw : Δ.wMid ⟨k, hk⟩ = 0) (hb : Δ.bMid ⟨k, hk⟩ = 0) :
    dActHidden σ x (k + 1) hk Θ Δ =
      (fun r ↦ deriv σ (preActHidden σ x Θ (k + 1) hk r)) *
        ((Θ.wMid ⟨k, hk⟩) *ᵥ dActHidden σ x k (Nat.le_of_succ_le hk) Θ Δ) := by
  rw [dActHidden_eq hσ, dPreActHidden_succ_eq hσ, hw, hb, Matrix.zero_mulVec, zero_add, add_zero]

/-- Backpropagation terminal diagonal case `j = i = K` for `W_K`:
`Λ^W_{K, K} = σ'(z_K) (ΔW_K y_{K-1})_0`. -/
theorem fderiv_evalNet_embedWLast {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (x : Fin d → ℝ) (Θ : NetWeights p q h d w)
    (WLast : Matrix (Fin 1) (Fin w) ℝ) :
    fderiv ℝ (evalNet σ x) Θ (embedWLast p q h d WLast) =
      deriv σ (preActLast σ x Θ) * (WLast *ᵥ actHidden σ x Θ h le_rfl) 0 := by
  have hzero : dActHidden σ x h le_rfl Θ (embedWLast p q h d WLast) = 0 :=
    dActHidden_eq_zero_below hσ x Θ _ (by simp) (by simp) h le_rfl
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  rw [fderiv_evalNet_apply hσ, fderiv_preActLast_apply hσ, embedWLast_wLast, embedWLast_bLast,
    hzero, Matrix.mulVec_zero, Pi.zero_apply, add_zero, add_zero]

/-- Backpropagation terminal diagonal case `j = i = K` for `b_K`:
`Λ^b_{K, K} = σ'(z_K) Δb_K`. -/
theorem fderiv_evalNet_embedBLast {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 2 σ) (x : Fin d → ℝ) (Θ : NetWeights p q h d w)
    (BLast : ℝ) :
    fderiv ℝ (evalNet σ x) Θ (embedBLast p q h d w BLast) =
      deriv σ (preActLast σ x Θ) * BLast := by
  have hzero : dActHidden σ x h le_rfl Θ (embedBLast p q h d w BLast) = 0 :=
    dActHidden_eq_zero_below hσ x Θ _ (by simp) (by simp) h le_rfl
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  rw [fderiv_evalNet_apply hσ, fderiv_preActLast_apply hσ, embedBLast_wLast, embedBLast_bLast,
    hzero, Matrix.zero_mulVec, Matrix.mulVec_zero, Pi.zero_apply, add_zero, zero_add]

end BlockEmbeddingsAndBackprop

/-! ### Theorem `\label{thm:width-lip}`: Width-independent Lipschitz bounds -/

section WidthIndependentLipschitz

/-- Explicit dimension-free Lipschitz constant `M_net(C, h, Lσ, LJ)` for `netLoss` when
`σ(0) = 0` and `‖x‖_1 ≤ C`, with zero dependence on `w, d, p, q`. -/
def lipConstDimFree (C : ℝ) (h : ℕ) (Lσ LJ : ℝ) : ℝ :=
  LJ * evalDerivBound C C Lσ 0 h

/-- Explicit hidden-width-independent Lipschitz constant `M_net(C, h, d, Lσ, LJ, A₀)` for
`netLoss` when `‖x‖_2 ≤ C` and `|σ(0)| ≤ A₀`, completely independent of hidden width `w` and
exponents `p, q`. -/
noncomputable def lipConstHiddenFree (C : ℝ) (h d : ℕ) (Lσ LJ A₀ : ℝ) : ℝ :=
  LJ * evalDerivBound (Real.sqrt d * C) C Lσ A₀ h

@[simp]
theorem lipConstDimFree_apply (C : ℝ) (h : ℕ) (Lσ LJ : ℝ) :
    lipConstDimFree C h Lσ LJ = LJ * evalDerivBound C C Lσ 0 h := by rfl

@[simp]
theorem lipConstHiddenFree_apply (C : ℝ) (h d : ℕ) (Lσ LJ A₀ : ℝ) :
    lipConstHiddenFree C h d Lσ LJ A₀ =
      LJ * evalDerivBound (Real.sqrt d * C) C Lσ A₀ h := by rfl

private theorem evalDerivBound_pos {B_x C Lσ A₀ : ℝ} (hBx : 0 ≤ B_x) (hC : 0 ≤ C)
    (hLσ : 0 < Lσ) (hA₀ : 0 ≤ A₀) (h : ℕ) :
    0 < evalDerivBound B_x C Lσ A₀ h := by
  rw [evalDerivBound_apply, preActLastDerivBound_apply, dActBound_apply]
  have hf := forwardBound_nonneg hBx hC hLσ.le hA₀ h
  have hd := dPreActBound_nonneg hBx hC hLσ.le hA₀ h
  have hinner : 0 < forwardBound B_x C Lσ A₀ h + C * (Lσ * dPreActBound B_x C Lσ A₀ h) + 1 := by
    positivity
  exact mul_pos hLσ hinner

/-- Strict positivity of `lipConstDimFree C h Lσ LJ`. -/
theorem lipConstDimFree_pos {C : ℝ} {h : ℕ} {Lσ LJ : ℝ}
    (hC : 0 < C) (hLσ : 0 < Lσ) (hLJ : 0 < LJ) :
    0 < lipConstDimFree C h Lσ LJ := by
  rw [lipConstDimFree_apply]
  exact mul_pos hLJ (evalDerivBound_pos hC.le hC.le hLσ le_rfl h)

/-- Strict positivity of `lipConstHiddenFree C h d Lσ LJ A₀`. -/
theorem lipConstHiddenFree_pos {C : ℝ} {h d : ℕ} {Lσ LJ A₀ : ℝ}
    (hC : 0 ≤ C) (hLσ : 0 < Lσ) (hLJ : 0 < LJ) (hA₀ : 0 ≤ A₀) :
    0 < lipConstHiddenFree C h d Lσ LJ A₀ := by
  rw [lipConstHiddenFree_apply]
  exact mul_pos hLJ
    (evalDerivBound_pos (mul_nonneg (Real.sqrt_nonneg d) hC) hC hLσ hA₀ h)

/-- Cauchy–Schwarz comparison `‖x‖_1 ≤ √d ‖x‖_2` on `ℝ^d`. -/
theorem norm_piLp_one_le_sqrt_mul_two {d : ℕ} (x : Fin d → ℝ) :
    ‖WithLp.toLp 1 x‖ ≤ Real.sqrt d * ‖WithLp.toLp 2 x‖ := by
  rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal),
    PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, ENNReal.toReal_ofNat, Real.rpow_one, div_one, Real.norm_eq_abs]
  have hcs := Real.inner_le_Lp_mul_Lq Finset.univ (fun _ : Fin d ↦ (1 : ℝ))
    (fun i : Fin d ↦ |x i|) Real.HolderConjugate.two_two
  have h1 : (∑ _i : Fin d, |(1 : ℝ)| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt d := by
    rw [Real.sqrt_eq_rpow]
    simp
  have h2 : (∑ i : Fin d, |(|x i|)| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
      (∑ i : Fin d, |x i| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    simp
  calc ∑ i : Fin d, |x i|
      = ∑ i : Fin d, 1 * |x i| := by simp
    _ ≤ (∑ _i : Fin d, |(1 : ℝ)| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∑ i : Fin d, |(|x i|)| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := hcs
    _ = Real.sqrt d * (∑ i : Fin d, |x i| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by rw [h1, h2]

/-- Uniform directional-derivative bound on `netLoss` over `Θ ∈ weightBall p q h d w C` and
`‖Δ‖ ≤ 1`. -/
theorem abs_fderiv_netLoss_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) {h d w : ℕ}
    {σ loss : ℝ → ℝ} {Lσ Mσ LJ MJ A₀ B_x C : ℝ}
    (hσ : HasBoundedActivationDeriv σ Lσ Mσ) (hloss : HasBoundedLossDeriv loss LJ MJ)
    (hA : |σ 0| ≤ A₀) (hC : 0 ≤ C) {x : Fin d → ℝ} (hx : ‖WithLp.toLp 1 x‖ ≤ B_x)
    {Θ Δ : NetWeights p q h d w} (hΘ : Θ ∈ weightBall p q h d w C) (hΔ : ‖Δ‖ ≤ 1) :
    |fderiv ℝ (netLoss σ loss x) Θ Δ| ≤ LJ * evalDerivBound B_x C Lσ A₀ h := by
  obtain ⟨hσ_cd, _, _, hσ_d1, _⟩ := hasBoundedActivationDeriv_iff.mp hσ
  obtain ⟨hloss_cd, hLJ_pos, _, hloss_d1, _⟩ := hasBoundedLossDeriv_iff.mp hloss
  rw [fderiv_netLoss_apply hσ_cd hloss_cd, abs_mul]
  exact mul_le_mul (hloss_d1 _) (abs_fderiv_evalNet_le hpq hσ_cd hσ_d1 hA hC hx hΘ hΔ)
    (abs_nonneg _) hLJ_pos.le

/-- **Theorem `\label{thm:width-lip}` (dimension-free regime)**: for `1 ≤ p ≤ q` and
bounded-derivative `σ` and `loss` with `σ 0 = 0`, `1 < C`, and `‖x‖_1 ≤ C`, `netLoss σ loss x` is
`lipConstDimFree C h Lσ LJ`-Lipschitz on `weightBall p q h d w C`, with a Lipschitz constant
independent of `w, d, p, q`. -/
theorem netLoss_lipschitz_dimFree {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) {h d w : ℕ}
    {σ loss : ℝ → ℝ} {Lσ Mσ LJ MJ C : ℝ}
    (hσ : HasBoundedActivationDeriv σ Lσ Mσ) (hloss : HasBoundedLossDeriv loss LJ MJ)
    (hσ0 : σ 0 = 0) (hC : 1 < C) {x : Fin d → ℝ} (hx : ‖WithLp.toLp 1 x‖ ≤ C)
    {Θ₁ Θ₂ : NetWeights p q h d w}
    (hΘ₁ : Θ₁ ∈ weightBall p q h d w C) (hΘ₂ : Θ₂ ∈ weightBall p q h d w C) :
    |netLoss σ loss x Θ₁ - netLoss σ loss x Θ₂| ≤ lipConstDimFree C h Lσ LJ * ‖Θ₁ - Θ₂‖ := by
  have hC0 : 0 ≤ C := (zero_lt_one.trans hC).le
  have hA : |σ 0| ≤ 0 := by rw [hσ0, abs_zero]
  have hdiff : Differentiable ℝ (netLoss (p := p) (q := q) (h := h) (d := d) (w := w) σ loss x) :=
    (contDiff_netLoss (hasBoundedActivationDeriv_iff.mp hσ).1
      (hasBoundedLossDeriv_iff.mp hloss).1 x).differentiable (by norm_num)
  rw [lipConstDimFree_apply]
  exact abs_sub_le_of_directional_fderiv_le_on_weightBall (fun z _ ↦ hdiff z)
    (fun Θ hΘ Δ hΔ ↦ abs_fderiv_netLoss_le hpq hσ hloss hA hC0 hx hΘ hΔ)
    Θ₁ hΘ₁ Θ₂ hΘ₂

/-- **Theorem `\label{thm:width-lip}` (hidden-width-free `‖x‖_2 ≤ C` regime)**: for `1 ≤ p ≤ q`,
bounded-derivative `σ` and `loss` (allowing arbitrary `σ 0`), `1 < C`, and `‖x‖_2 ≤ C`,
`netLoss σ loss x` is `lipConstHiddenFree C h d Lσ LJ |σ 0|`-Lipschitz on
`weightBall p q h d w C`, with a Lipschitz constant completely independent of hidden width `w`
and exponents `p, q`. -/
theorem netLoss_lipschitz_hiddenWidthFree {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) {h d w : ℕ}
    {σ loss : ℝ → ℝ} {Lσ Mσ LJ MJ C : ℝ}
    (hσ : HasBoundedActivationDeriv σ Lσ Mσ) (hloss : HasBoundedLossDeriv loss LJ MJ)
    (hC : 1 < C) {x : Fin d → ℝ} (hx : ‖WithLp.toLp 2 x‖ ≤ C)
    {Θ₁ Θ₂ : NetWeights p q h d w}
    (hΘ₁ : Θ₁ ∈ weightBall p q h d w C) (hΘ₂ : Θ₂ ∈ weightBall p q h d w C) :
    |netLoss σ loss x Θ₁ - netLoss σ loss x Θ₂| ≤
      lipConstHiddenFree C h d Lσ LJ |σ 0| * ‖Θ₁ - Θ₂‖ := by
  have hC0 : 0 ≤ C := (zero_lt_one.trans hC).le
  have hx1 : ‖WithLp.toLp 1 x‖ ≤ Real.sqrt d * C :=
    (norm_piLp_one_le_sqrt_mul_two x).trans
      (mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg d))
  have hdiff : Differentiable ℝ (netLoss (p := p) (q := q) (h := h) (d := d) (w := w) σ loss x) :=
    (contDiff_netLoss (hasBoundedActivationDeriv_iff.mp hσ).1
      (hasBoundedLossDeriv_iff.mp hloss).1 x).differentiable (by norm_num)
  rw [lipConstHiddenFree_apply]
  exact abs_sub_le_of_directional_fderiv_le_on_weightBall (fun z _ ↦ hdiff z)
    (fun Θ hΘ Δ hΔ ↦ abs_fderiv_netLoss_le hpq hσ hloss le_rfl hC0 hx1 hΘ hΔ)
    Θ₁ hΘ₁ Θ₂ hΘ₂

end WidthIndependentLipschitz

/-! ### Decoupled weight-decay parameter-ball invariance (`template.tex` Section 2.2 Remark) -/

section DecoupledWeightDecay

/-- One step of decoupled weight decay `(1 - η * lam) • Θ - η • D` along a normalized update
direction `D` (`template.tex` Section 2.2 Remark). -/
def weightDecayStep {E : Type*} [AddCommGroup E] [Module ℝ E] (η lam : ℝ) (Θ D : E) : E :=
  (1 - η * lam) • Θ - η • D

theorem weightDecayStep_def {E : Type*} [AddCommGroup E] [Module ℝ E] (η lam : ℝ) :
    weightDecayStep (E := E) η lam = fun Θ D ↦ (1 - η * lam) • Θ - η • D := by rfl

@[simp]
theorem weightDecayStep_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (η lam : ℝ) (Θ D : E) :
    weightDecayStep η lam Θ D = (1 - η * lam) • Θ - η • D := by rfl

/-- One-step norm contraction under decoupled weight decay (`‖D‖ ≤ 1`):
`‖weightDecayStep η lam Θ D‖ ≤ (1 - η * lam) * ‖Θ‖ + η`. -/
theorem norm_weightDecayStep_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η lam : ℝ} (hη : 0 ≤ η) (hηlam : η * lam ≤ 1) (Θ : E) {D : E} (hD : ‖D‖ ≤ 1) :
    ‖weightDecayStep η lam Θ D‖ ≤ (1 - η * lam) * ‖Θ‖ + η := by
  have hsub : 0 ≤ 1 - η * lam := sub_nonneg.mpr hηlam
  rw [weightDecayStep_apply]
  calc ‖(1 - η * lam) • Θ - η • D‖
      ≤ ‖(1 - η * lam) • Θ‖ + ‖η • D‖ := norm_sub_le _ _
    _ = (1 - η * lam) * ‖Θ‖ + η * ‖D‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hsub, Real.norm_of_nonneg hη]
    _ ≤ (1 - η * lam) * ‖Θ‖ + η * 1 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hD hη)
    _ = (1 - η * lam) * ‖Θ‖ + η := by rw [mul_one]

/-- One-step norm-ball invariance under decoupled weight decay: if `1 / lam ≤ C` and `‖Θ‖ ≤ C`,
then `‖weightDecayStep η lam Θ D‖ ≤ C`. -/
theorem norm_weightDecayStep_le_radius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η lam C : ℝ} (hη : 0 ≤ η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1) (hC : 1 / lam ≤ C)
    {Θ D : E} (hΘ : ‖Θ‖ ≤ C) (hD : ‖D‖ ≤ 1) :
    ‖weightDecayStep η lam Θ D‖ ≤ C := by
  have hsub : 0 ≤ 1 - η * lam := sub_nonneg.mpr hηlam
  have hlamC : 1 ≤ lam * C := by
    have h1 := mul_le_mul_of_nonneg_left hC hlam.le
    rwa [mul_one_div_cancel hlam.ne'] at h1
  calc ‖weightDecayStep η lam Θ D‖
      ≤ (1 - η * lam) * ‖Θ‖ + η := norm_weightDecayStep_le hη hηlam Θ hD
    _ ≤ (1 - η * lam) * C + η := add_le_add (mul_le_mul_of_nonneg_left hΘ hsub) le_rfl
    _ = C - η * (lam * C - 1) := by ring
    _ ≤ C := by nlinarith

/-- Specialization of decoupled weight-decay invariance to `weightBall p q h d w C`. -/
theorem weightDecayStep_mem_weightBall {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h d w : ℕ}
    {η lam C : ℝ} (hη : 0 ≤ η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1) (hC : 1 / lam ≤ C)
    {Θ D : NetWeights p q h d w} (hΘ : Θ ∈ weightBall p q h d w C) (hD : ‖D‖ ≤ 1) :
    weightDecayStep η lam Θ D ∈ weightBall p q h d w C :=
  mem_weightBall_iff.mpr
    (norm_weightDecayStep_le_radius hη hlam hηlam hC (mem_weightBall_iff.mp hΘ) hD)

/-- Iterated trajectory norm bound under decoupled weight decay (`template.tex` Section 2.2
Remark): `‖Θ t‖ ≤ (1 - η * lam) ^ t * ‖Θ 0‖ + 1 / lam`. -/
theorem norm_weightDecay_iter_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η lam : ℝ} (hη : 0 ≤ η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (Θ D : ℕ → E) (hstep : ∀ t, Θ (t + 1) = weightDecayStep η lam (Θ t) (D t))
    (hD : ∀ t, ‖D t‖ ≤ 1) (t : ℕ) :
    ‖Θ t‖ ≤ (1 - η * lam) ^ t * ‖Θ 0‖ + 1 / lam := by
  have hsub : 0 ≤ 1 - η * lam := sub_nonneg.mpr hηlam
  induction t with
  | zero =>
    rw [pow_zero, one_mul]
    linarith [one_div_pos.mpr hlam]
  | succ t ih =>
    rw [hstep t]
    have h1 := norm_weightDecayStep_le hη hηlam (Θ t) (hD t)
    have hmul := mul_le_mul_of_nonneg_left ih hsub
    have halg : (1 - η * lam) * ((1 - η * lam) ^ t * ‖Θ 0‖ + 1 / lam) + η =
        (1 - η * lam) ^ (t + 1) * ‖Θ 0‖ + 1 / lam := by
      have hne : lam ≠ 0 := hlam.ne'
      field_simp [hne]
      ring
    linarith

end DecoupledWeightDecay

/-! ### Non-vacuity and joint satisfiability in the intended multi-layer domain -/

section JointSatisfiability

/-- `Real.sin` satisfies `HasBoundedActivationDeriv Real.sin 1 1` with `Real.sin 0 = 0`. -/
theorem hasBoundedActivationDeriv_sin : HasBoundedActivationDeriv Real.sin 1 1 := by
  rw [hasBoundedActivationDeriv_iff]
  have hd1 : deriv Real.sin = Real.cos := Real.deriv_sin
  refine ⟨Real.contDiff_sin, zero_lt_one, zero_lt_one, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [hd1]
    exact Real.abs_cos_le_one z
  · rw [hd1, Real.deriv_cos, abs_neg]
    exact Real.abs_sin_le_one z

/-- `fun y ↦ 1 - Real.cos y` satisfies `HasBoundedLossDeriv (fun y ↦ 1 - Real.cos y) 1 1`. -/
theorem hasBoundedLossDeriv_one_sub_cos :
    HasBoundedLossDeriv (fun y : ℝ ↦ 1 - Real.cos y) 1 1 := by
  rw [hasBoundedLossDeriv_iff]
  have hd1 : deriv (fun y : ℝ ↦ 1 - Real.cos y) = Real.sin := by
    ext y
    have h := (hasDerivAt_const y (1 : ℝ)).sub (Real.hasDerivAt_cos y)
    exact h.deriv.trans (by simp)
  refine ⟨contDiff_const.sub Real.contDiff_cos, zero_lt_one, zero_lt_one, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [hd1]
    exact Real.abs_sin_le_one z
  · rw [hd1, Real.deriv_sin]
    exact Real.abs_cos_le_one z

/-- Explicit non-degenerate multi-layer configuration (`d = 2, w = 2, h = 1`, `p = 1, q = 2`,
`σ = Real.sin`, `loss = fun y ↦ 1 - Real.cos y`, `C = 2`) jointly satisfying all hypotheses of
both `netLoss_lipschitz_dimFree` and `netLoss_lipschitz_hiddenWidthFree` on a nonzero input `x`
and two distinct parameter tuples `Θ₁ ≠ Θ₂` in `weightBall 1 2 1 2 2 2`. -/
theorem netLoss_lipschitz_nonvacuous :
    ∃ (x : Fin 2 → ℝ) (Θ₁ Θ₂ : NetWeights 1 2 1 2 2),
      x ≠ 0 ∧ Θ₁ ≠ Θ₂ ∧
      ‖WithLp.toLp 1 x‖ ≤ 2 ∧ ‖WithLp.toLp 2 x‖ ≤ 2 ∧
      Θ₁ ∈ weightBall 1 2 1 2 2 2 ∧ Θ₂ ∈ weightBall 1 2 1 2 2 2 ∧
      |netLoss Real.sin (fun y ↦ 1 - Real.cos y) x Θ₁ -
        netLoss Real.sin (fun y ↦ 1 - Real.cos y) x Θ₂| ≤
        lipConstDimFree 2 1 1 1 * ‖Θ₁ - Θ₂‖ ∧
      |netLoss Real.sin (fun y ↦ 1 - Real.cos y) x Θ₁ -
        netLoss Real.sin (fun y ↦ 1 - Real.cos y) x Θ₂| ≤
        lipConstHiddenFree 2 1 2 1 1 |Real.sin 0| * ‖Θ₁ - Θ₂‖ := by
  let x : Fin 2 → ℝ := Pi.single 0 1
  let Θ₁ : NetWeights 1 2 1 2 2 := embedBLast 1 2 1 2 2 1
  let Θ₂ : NetWeights 1 2 1 2 2 := 0
  have hx_ne : x ≠ 0 := by
    intro h
    have h0 : x 0 = 0 := congrFun h 0
    simp [x] at h0
  have hΘ_ne : Θ₁ ≠ Θ₂ := by
    intro h
    have hb : Θ₁.bLast = Θ₂.bLast := congrArg NetWeights.bLast h
    simp [Θ₁, Θ₂] at hb
  have hx1 : ‖WithLp.toLp 1 x‖ ≤ 2 := by
    rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp [x, Fin.sum_univ_two]
  have hx2 : ‖WithLp.toLp 2 x‖ ≤ 2 := by
    rw [PiLp.norm_eq_of_L2]
    have hsum : (∑ i : Fin 2, ‖x i‖ ^ 2) = 1 := by
      simp [x, Fin.sum_univ_two]
    rw [hsum, Real.sqrt_one]
    norm_num
  have hΘ₁_mem : Θ₁ ∈ weightBall 1 2 1 2 2 2 := by
    rw [mem_weightBall_iff]
    simp [Θ₁]
  have hΘ₂_mem : Θ₂ ∈ weightBall 1 2 1 2 2 2 := by
    rw [mem_weightBall_iff]
    simp [Θ₂]
  have hC : (1 : ℝ) < 2 := one_lt_two
  have hpq : (1 : ℝ≥0∞) ≤ 2 := one_le_two
  refine ⟨x, Θ₁, Θ₂, hx_ne, hΘ_ne, hx1, hx2, hΘ₁_mem, hΘ₂_mem,
    netLoss_lipschitz_dimFree hpq hasBoundedActivationDeriv_sin hasBoundedLossDeriv_one_sub_cos
      Real.sin_zero hC hx1 hΘ₁_mem hΘ₂_mem,
    netLoss_lipschitz_hiddenWidthFree hpq hasBoundedActivationDeriv_sin
      hasBoundedLossDeriv_one_sub_cos hC hx2 hΘ₁_mem hΘ₂_mem⟩

end JointSatisfiability

end Papers.arxiv_2603_09952
