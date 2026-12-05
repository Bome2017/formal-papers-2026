module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barsha Shaw, Md Abu Talhamainuddin Ansary,
   Soundararajan Ganesan, Minvydas Ragulskis, "A Novel Fractional-Order Accelerated Gradient
   Descent Method for Nonlinear Optimization with Application to Posture Recognition",
   arXiv:2608.24766, https://arxiv.org/abs/2608.24766. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Data.Finset.Max

/-!
# Shallow ReLU-Softmax Classifier, Regularized Cross-Entropy, and Perturbation Stability

Formalizes the shallow neural-network classifier, regularized cross-entropy objective, empirical
classification accuracy, and perturbation stability flip rate from Section 5.2 of
`arXiv:2608.24766` under standard Lean axioms:

- Scalar ReLU activation `relu` and coordinate-wise `reluVec` on `EuclideanSpace ℝ (Fin H)`,
  including nonnegativity, idempotence, and the `1`-Lipschitz property in both scalar and
  Euclidean norms.
- Single-hidden-layer ReLU-softmax classifier `PostureNet d H K` with hidden pre-activation
  `hiddenPreAct`, hidden activation `hiddenAct`, logits `logits`, softmax probabilities
  `softmaxProb`, and argmax prediction `predictClass`.
- Exact probability invariants of `softmaxProb` (`0 < p_k`, `p_k ≤ 1`, `∑_k p_k = 1`,
  `0 ≤ -log p_k`) and maximality of `predictClass`.
- Regularized cross-entropy loss `regularizedCrossEntropyLoss` with squared Frobenius weight
  regularization (`frobeniusNormSq`), proving lower bounding by the regularization penalty.
- Empirical classification accuracy `empiricalAccuracy` (`0 ≤ Acc ≤ 1`, characterization of
  `Acc = 1`) and perturbation stability flip rate `perturbationFlipRate` (`0 ≤ Flip ≤ 1`,
  reflexivity, symmetry, triangle inequality, and complement relation with accuracy).
- Concrete instantiation on the paper's posture-recognition architecture `(d, H, K) = (30, 12, 4)`
  with regularization $\lambda = 10^{-4}$ and zero-parameter symmetry evaluation.

## Main declarations

- `Papers.arxiv_2608_24766.relu`, `Papers.arxiv_2608_24766.reluVec`: scalar and Euclidean ReLU
  activations.
- `Papers.arxiv_2608_24766.PostureNet`: single-hidden-layer ReLU-softmax network parameters.
- `Papers.arxiv_2608_24766.hiddenPreAct`, `Papers.arxiv_2608_24766.hiddenAct`,
  `Papers.arxiv_2608_24766.logits`, `Papers.arxiv_2608_24766.softmaxProb`,
  `Papers.arxiv_2608_24766.predictClass`: forward pass and predicted class label.
- `Papers.arxiv_2608_24766.frobeniusNormSq`,
  `Papers.arxiv_2608_24766.regularizedCrossEntropyLoss`: squared Frobenius norm and regularized
  cross-entropy objective.
- `Papers.arxiv_2608_24766.empiricalAccuracy`: empirical classification accuracy.
- `Papers.arxiv_2608_24766.perturbationFlipRate`: prediction flip rate under input perturbations.
- `Papers.arxiv_2608_24766.postureModelDims`, `Papers.arxiv_2608_24766.postureRegParam`,
  `Papers.arxiv_2608_24766.zeroPostureNet`: concrete `(30, 12, 4)` architecture instantiation.

## Source correspondence

- `main.tex` (Section 5.2):
  - Shallow ReLU-softmax architecture, hidden representation $a(x) = W_1 x + b_1$,
    $h(x) = \phi(a(x))$, logits $z(x) = W_2 h(x) + b_2$, and predicted label
    $\hat{y} = \arg\max_k p_k(x)$: `PostureNet`, `relu`, `reluVec`, `hiddenPreAct`, `hiddenAct`,
    `logits`, `softmaxProb`, `predictClass`, `predictClass_spec`.
  - Regularized cross-entropy objective $\mathcal{L}_{\mathcal{I}}(\theta)$: `frobeniusNormSq`,
    `regularizedCrossEntropyLoss`, `reg_penalty_le_regularizedCrossEntropyLoss`.
  - Empirical accuracy $\mathrm{Acc}(\mathcal{I})$: `empiricalAccuracy`,
    `empiricalAccuracy_nonneg`, `empiricalAccuracy_le_one`, `empiricalAccuracy_eq_one_iff`.
  - Perturbation stability flip rate: `perturbationFlipRate`, `perturbationFlipRate_nonneg`,
    `perturbationFlipRate_le_one`, `perturbationFlipRate_self`, `perturbationFlipRate_symm`,
    `perturbationFlipRate_triangle`.
  - Posture-recognition architecture $(d, H, K) = (30, 12, 4)$ and $\lambda = 10^{-4}$:
    `postureModelDims`, `postureRegParam`, `softmaxProb_zeroPostureClassifier`,
    `regularizedCrossEntropyLoss_zeroPostureClassifier`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for discrepancies in earlier sections.
-/

public section

open Finset

namespace Papers.arxiv_2608_24766

/-! ### ReLU Activation -/

/-- Scalar rectified linear unit $\phi(t) = \max\{0, t\}$. -/
@[expose] def relu (t : ℝ) : ℝ := max 0 t

/-- Definitional unfolding of `relu`. -/
lemma relu_def (t : ℝ) : relu t = max 0 t := rfl

/-- Nonnegativity of `relu`. -/
theorem relu_nonneg (t : ℝ) : 0 ≤ relu t := le_max_left 0 t

/-- `relu` is the identity on nonnegative inputs. -/
theorem relu_of_nonneg {t : ℝ} (ht : 0 ≤ t) : relu t = t := max_eq_right ht

/-- `relu` vanishes on nonpositive inputs. -/
theorem relu_of_nonpos {t : ℝ} (ht : t ≤ 0) : relu t = 0 := max_eq_left ht

/-- `relu` vanishes at `0`. -/
@[simp]
theorem relu_zero : relu 0 = 0 := max_self 0

/-- Idempotence of `relu`. -/
@[simp]
theorem relu_idem (t : ℝ) : relu (relu t) = relu t := max_eq_right (relu_nonneg t)

/-- Scalar `1`-Lipschitz property $|\phi(s) - \phi(t)| \le |s - t|$. -/
theorem abs_relu_sub_relu_le (s t : ℝ) : |relu s - relu t| ≤ |s - t| := by
  have haux : ∀ a b : ℝ, relu a - relu b ≤ |a - b| := by
    intro a b
    have hab : a ≤ b + |a - b| := by
      have := le_abs_self (a - b)
      linarith
    have h1 : relu a ≤ max 0 (b + |a - b|) := max_le_max_left 0 hab
    have h2 : max 0 (b + |a - b|) ≤ relu b + |a - b| := by
      refine max_le ?_ ?_
      · exact add_nonneg (relu_nonneg b) (abs_nonneg (a - b))
      · rw [relu_def]
        linarith [le_max_right (0 : ℝ) b]
    linarith
  rw [abs_sub_le_iff]
  exact ⟨haux s t, by rw [abs_sub_comm]; exact haux t s⟩

/-- Coordinate-wise ReLU activation on `EuclideanSpace ℝ (Fin H)`. -/
@[expose] noncomputable def reluVec {H : ℕ} (v : EuclideanSpace ℝ (Fin H)) :
    EuclideanSpace ℝ (Fin H) :=
  WithLp.toLp 2 fun i : Fin H ↦ relu (v i)

/-- Definitional unfolding of `reluVec`. -/
lemma reluVec_def {H : ℕ} (v : EuclideanSpace ℝ (Fin H)) :
    reluVec v = WithLp.toLp 2 fun i : Fin H ↦ relu (v i) := rfl

/-- Coordinate evaluation of `reluVec`. -/
@[simp]
theorem reluVec_apply {H : ℕ} (v : EuclideanSpace ℝ (Fin H)) (i : Fin H) :
    reluVec v i = relu (v i) := rfl

/-- `reluVec` maps the zero vector to the zero vector. -/
@[simp]
theorem reluVec_zero (H : ℕ) : reluVec (0 : EuclideanSpace ℝ (Fin H)) = 0 := by
  ext i
  simp

/-- Euclidean `1`-Lipschitz contraction property `‖reluVec u - reluVec v‖ ≤ ‖u - v‖`. -/
theorem norm_reluVec_sub_reluVec_le {H : ℕ} (u v : EuclideanSpace ℝ (Fin H)) :
    ‖reluVec u - reluVec v‖ ≤ ‖u - v‖ := by
  have hsq : ‖reluVec u - reluVec v‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PiLp.sub_apply, reluVec_apply, Real.norm_eq_abs, sq_abs]
    exact sq_le_sq.mpr (abs_relu_sub_relu_le (u i) (v i))
  nlinarith [norm_nonneg (reluVec u - reluVec v), norm_nonneg (u - v)]

/-! ### Single-Hidden-Layer ReLU-Softmax Classifier -/

/-- Parameters $\theta = (W_1, b_1, W_2, b_2)$ of a shallow neural network with input dimension `d`,
hidden layer width `H`, and `K` output classes. -/
@[ext]
structure PostureNet (d H K : ℕ) where
  /-- Input-to-hidden weight matrix $W_1 \in \mathbb{R}^{H \times d}$. -/
  W₁ : Matrix (Fin H) (Fin d) ℝ
  /-- Hidden-layer bias vector $b_1 \in \mathbb{R}^H$. -/
  b₁ : EuclideanSpace ℝ (Fin H)
  /-- Hidden-to-output weight matrix $W_2 \in \mathbb{R}^{K \times H}$. -/
  W₂ : Matrix (Fin K) (Fin H) ℝ
  /-- Output-layer bias vector $b_2 \in \mathbb{R}^K$. -/
  b₂ : EuclideanSpace ℝ (Fin K)

/-- Hidden pre-activation $a(x) = W_1 x + b_1$. -/
@[expose] noncomputable def hiddenPreAct {d H K : ℕ} (net : PostureNet d H K)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin H) :=
  WithLp.toLp 2 (net.W₁.mulVec (WithLp.ofLp x)) + net.b₁

/-- Definitional unfolding of `hiddenPreAct`. -/
lemma hiddenPreAct_def {d H K : ℕ} (net : PostureNet d H K)
    (x : EuclideanSpace ℝ (Fin d)) :
    hiddenPreAct net x = WithLp.toLp 2 (net.W₁.mulVec (WithLp.ofLp x)) + net.b₁ := rfl

/-- Coordinate evaluation of `hiddenPreAct`. -/
@[simp]
theorem hiddenPreAct_apply {d H K : ℕ} (net : PostureNet d H K)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin H) :
    hiddenPreAct net x i = (∑ j : Fin d, net.W₁ i j * x j) + net.b₁ i := by
  simp [hiddenPreAct_def, Matrix.mulVec, dotProduct]

/-- Hidden-layer representation $h(x) = \phi(a(x))$. -/
@[expose] noncomputable def hiddenAct {d H K : ℕ} (net : PostureNet d H K)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin H) :=
  reluVec (hiddenPreAct net x)

/-- Definitional unfolding of `hiddenAct`. -/
lemma hiddenAct_def {d H K : ℕ} (net : PostureNet d H K)
    (x : EuclideanSpace ℝ (Fin d)) :
    hiddenAct net x = reluVec (hiddenPreAct net x) := rfl

/-- Coordinate evaluation of `hiddenAct`. -/
@[simp]
theorem hiddenAct_apply {d H K : ℕ} (net : PostureNet d H K)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin H) :
    hiddenAct net x i = relu (hiddenPreAct net x i) := rfl

/-- Output logits $z(x) = W_2 h(x) + b_2$. -/
@[expose] noncomputable def logits {d H K : ℕ} (net : PostureNet d H K)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (net.W₂.mulVec (WithLp.ofLp (hiddenAct net x))) + net.b₂

/-- Definitional unfolding of `logits`. -/
lemma logits_def {d H K : ℕ} (net : PostureNet d H K)
    (x : EuclideanSpace ℝ (Fin d)) :
    logits net x = WithLp.toLp 2 (net.W₂.mulVec (WithLp.ofLp (hiddenAct net x))) + net.b₂ := rfl

/-- Coordinate evaluation of `logits`. -/
@[simp]
theorem logits_apply {d H K : ℕ} (net : PostureNet d H K)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    logits net x k = (∑ i : Fin H, net.W₂ k i * hiddenAct net x i) + net.b₂ k := by
  simp [logits_def, Matrix.mulVec, dotProduct]

/-- Softmax class probability $p_k(x) = \exp(z_k(x)) / \sum_{j=1}^K \exp(z_j(x))$. -/
@[expose] noncomputable def softmaxProb {d H K : ℕ} (net : PostureNet d H K)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin K) : ℝ :=
  Real.exp (logits net x k) / ∑ j : Fin K, Real.exp (logits net x j)

/-- Definitional unfolding of `softmaxProb`. -/
lemma softmaxProb_def {d H K : ℕ} (net : PostureNet d H K)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    softmaxProb net x k =
      Real.exp (logits net x k) / ∑ j : Fin K, Real.exp (logits net x j) := rfl

private theorem sum_exp_logits_pos {d H K : ℕ} (hK : 0 < K) (net : PostureNet d H K)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < ∑ j : Fin K, Real.exp (logits net x j) := by
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  exact Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Every softmax probability is strictly positive. -/
theorem softmaxProb_pos {d H K : ℕ} (net : PostureNet d H K)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    0 < softmaxProb net x k := by
  rw [softmaxProb_def]
  exact div_pos (Real.exp_pos _) (sum_exp_logits_pos k.pos net x)

/-- Every softmax probability is bounded above by `1`. -/
theorem softmaxProb_le_one {d H K : ℕ} (net : PostureNet d H K)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    softmaxProb net x k ≤ 1 := by
  rw [softmaxProb_def]
  have hden : 0 < ∑ j : Fin K, Real.exp (logits net x j) := sum_exp_logits_pos k.pos net x
  have hnum : Real.exp (logits net x k) ≤ ∑ j : Fin K, Real.exp (logits net x j) :=
    Finset.single_le_sum (fun j _ ↦ (Real.exp_pos _).le) (mem_univ k)
  exact (div_le_one hden).mpr hnum

/-- Softmax probabilities sum to `1` across all `K` classes when `0 < K`. -/
theorem sum_softmaxProb_eq_one {d H K : ℕ} (hK : 0 < K) (net : PostureNet d H K)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑ k : Fin K, softmaxProb net x k = 1 := by
  simp only [softmaxProb_def, ← Finset.sum_div]
  exact div_self (sum_exp_logits_pos hK net x).ne'

/-- Negative log-softmax probability $-\log p_k(x)$ is nonnegative. -/
theorem neg_log_softmaxProb_nonneg {d H K : ℕ} (net : PostureNet d H K)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    0 ≤ -Real.log (softmaxProb net x k) :=
  neg_nonneg.mpr (Real.log_nonpos (softmaxProb_pos net x k).le (softmaxProb_le_one net x k))

private theorem exists_max_softmaxProb {d H K : ℕ} (hK : 0 < K) (net : PostureNet d H K)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ k : Fin K, ∀ k' : Fin K, softmaxProb net x k' ≤ softmaxProb net x k := by
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  obtain ⟨k, _, hk⟩ :=
    Finset.exists_max_image Finset.univ (softmaxProb net x) Finset.univ_nonempty
  exact ⟨k, fun k' ↦ hk k' (mem_univ k')⟩

/-- Predicted class label $\hat{y}(x) = \arg\max_{k \in \{1,\dots,K\}} p_k(x)$ for `0 < K`. -/
noncomputable def predictClass {d H K : ℕ} (hK : 0 < K) (net : PostureNet d H K)
    (x : EuclideanSpace ℝ (Fin d)) : Fin K :=
  Classical.choose (exists_max_softmaxProb hK net x)

/-- Optimality of `predictClass`: no class has strictly higher softmax probability. -/
theorem predictClass_spec {d H K : ℕ} (hK : 0 < K) (net : PostureNet d H K)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    softmaxProb net x k ≤ softmaxProb net x (predictClass hK net x) :=
  Classical.choose_spec (exists_max_softmaxProb hK net x) k

/-! ### Regularized Cross-Entropy Objective -/

/-- Squared Frobenius norm $\|A\|_F^2 = \sum_{i,j} A_{ij}^2$ of a real matrix. -/
@[expose] def frobeniusNormSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2

/-- Definitional unfolding of `frobeniusNormSq`. -/
lemma frobeniusNormSq_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNormSq A = ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2 := rfl

/-- Nonnegativity of `frobeniusNormSq`. -/
theorem frobeniusNormSq_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ frobeniusNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `frobeniusNormSq` of the zero matrix vanishes. -/
@[simp]
theorem frobeniusNormSq_zero (m n : ℕ) :
    frobeniusNormSq (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  simp [frobeniusNormSq_def]

/-- Regularized cross-entropy loss
$\mathcal{L}_{\mathcal{I}}(\theta) = -\frac{1}{|\mathcal{I}|}\sum_{i\in\mathcal{I}}\log p_{y_i}(x_i)
+ \frac{\lambda}{2}(\|W_1\|_F^2 + \|W_2\|_F^2)$. -/
@[expose] noncomputable def regularizedCrossEntropyLoss {ι : Type*} {d H K : ℕ}
    (net : PostureNet d H K) (lam : ℝ) (samples : Finset ι)
    (x : ι → EuclideanSpace ℝ (Fin d)) (y : ι → Fin K) : ℝ :=
  -(1 / (samples.card : ℝ)) * (∑ i ∈ samples, Real.log (softmaxProb net (x i) (y i))) +
    (lam / 2) * (frobeniusNormSq net.W₁ + frobeniusNormSq net.W₂)

/-- Definitional unfolding of `regularizedCrossEntropyLoss`. -/
lemma regularizedCrossEntropyLoss_def {ι : Type*} {d H K : ℕ}
    (net : PostureNet d H K) (lam : ℝ) (samples : Finset ι)
    (x : ι → EuclideanSpace ℝ (Fin d)) (y : ι → Fin K) :
    regularizedCrossEntropyLoss net lam samples x y =
      -(1 / (samples.card : ℝ)) * (∑ i ∈ samples, Real.log (softmaxProb net (x i) (y i))) +
        (lam / 2) * (frobeniusNormSq net.W₁ + frobeniusNormSq net.W₂) := rfl

/-- The cross-entropy data term is nonnegative, so `regularizedCrossEntropyLoss` is bounded below
by the $\ell_2$ regularization term $(\lambda / 2)(\|W_1\|_F^2 + \|W_2\|_F^2)$. -/
theorem reg_penalty_le_regularizedCrossEntropyLoss {ι : Type*} {d H K : ℕ}
    (net : PostureNet d H K) (lam : ℝ) (samples : Finset ι)
    (x : ι → EuclideanSpace ℝ (Fin d)) (y : ι → Fin K) :
    (lam / 2) * (frobeniusNormSq net.W₁ + frobeniusNormSq net.W₂) ≤
      regularizedCrossEntropyLoss net lam samples x y := by
  rw [regularizedCrossEntropyLoss_def]
  have hsum : ∑ i ∈ samples, Real.log (softmaxProb net (x i) (y i)) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦
      Real.log_nonpos (softmaxProb_pos net (x i) (y i)).le (softmaxProb_le_one net (x i) (y i))
  have hcoeff : 0 ≤ 1 / (samples.card : ℝ) := one_div_nonneg.mpr (Nat.cast_nonneg _)
  have hdata : 0 ≤ -(1 / (samples.card : ℝ)) *
      ∑ i ∈ samples, Real.log (softmaxProb net (x i) (y i)) := by
    rw [neg_mul, neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos hcoeff hsum
  linarith

/-- Nonnegativity of `regularizedCrossEntropyLoss` when `0 ≤ lam`. -/
theorem regularizedCrossEntropyLoss_nonneg {ι : Type*} {d H K : ℕ}
    (net : PostureNet d H K) {lam : ℝ} (hlam : 0 ≤ lam) (samples : Finset ι)
    (x : ι → EuclideanSpace ℝ (Fin d)) (y : ι → Fin K) :
    0 ≤ regularizedCrossEntropyLoss net lam samples x y := by
  have hreg : 0 ≤ (lam / 2) * (frobeniusNormSq net.W₁ + frobeniusNormSq net.W₂) :=
    mul_nonneg (div_nonneg hlam (by norm_num))
      (add_nonneg (frobeniusNormSq_nonneg net.W₁) (frobeniusNormSq_nonneg net.W₂))
  exact hreg.trans (reg_penalty_le_regularizedCrossEntropyLoss net lam samples x y)

/-! ### Empirical Classification Accuracy -/

/-- Empirical classification accuracy
$\mathrm{Acc}(\mathcal{I}) =
\frac{1}{|\mathcal{I}|}\sum_{i\in\mathcal{I}}\mathbf{1}\{\hat{y}_i = y_i\}$
on a finite sample set `samples`. -/
@[expose] noncomputable def empiricalAccuracy {ι : Type*} {d H K : ℕ} (hK : 0 < K)
    (net : PostureNet d H K) (samples : Finset ι)
    (x : ι → EuclideanSpace ℝ (Fin d)) (y : ι → Fin K) : ℝ :=
  (1 / (samples.card : ℝ)) *
    ∑ i ∈ samples, if predictClass hK net (x i) = y i then (1 : ℝ) else 0

/-- Definitional unfolding of `empiricalAccuracy`. -/
lemma empiricalAccuracy_def {ι : Type*} {d H K : ℕ} (hK : 0 < K)
    (net : PostureNet d H K) (samples : Finset ι)
    (x : ι → EuclideanSpace ℝ (Fin d)) (y : ι → Fin K) :
    empiricalAccuracy hK net samples x y =
      (1 / (samples.card : ℝ)) *
        ∑ i ∈ samples, if predictClass hK net (x i) = y i then (1 : ℝ) else 0 := rfl

/-- Empirical accuracy is nonnegative. -/
theorem empiricalAccuracy_nonneg {ι : Type*} {d H K : ℕ} (hK : 0 < K)
    (net : PostureNet d H K) (samples : Finset ι)
    (x : ι → EuclideanSpace ℝ (Fin d)) (y : ι → Fin K) :
    0 ≤ empiricalAccuracy hK net samples x y := by
  rw [empiricalAccuracy_def]
  refine mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) ?_
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs <;> norm_num

/-- Empirical accuracy is bounded above by `1`. -/
theorem empiricalAccuracy_le_one {ι : Type*} {d H K : ℕ} (hK : 0 < K)
    (net : PostureNet d H K) (samples : Finset ι)
    (x : ι → EuclideanSpace ℝ (Fin d)) (y : ι → Fin K) :
    empiricalAccuracy hK net samples x y ≤ 1 := by
  rw [empiricalAccuracy_def]
  rcases samples.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hcard : (0 : ℝ) < samples.card := Nat.cast_pos.mpr hs.card_pos
    have hsum : (∑ i ∈ samples, if predictClass hK net (x i) = y i then (1 : ℝ) else 0) ≤
        samples.card := by
      calc (∑ i ∈ samples, if predictClass hK net (x i) = y i then (1 : ℝ) else 0)
          ≤ ∑ _i ∈ samples, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
        _ = samples.card := by simp
    calc ((1 / (samples.card : ℝ)) *
            ∑ i ∈ samples, if predictClass hK net (x i) = y i then (1 : ℝ) else 0)
        ≤ (1 / (samples.card : ℝ)) * samples.card :=
          mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr hcard.le)
      _ = 1 := one_div_mul_cancel hcard.ne'

/-- On a nonempty sample set, `empiricalAccuracy` equals `1` if and only if every sample is
classified correctly. -/
theorem empiricalAccuracy_eq_one_iff {ι : Type*} {d H K : ℕ} (hK : 0 < K)
    (net : PostureNet d H K) {samples : Finset ι} (hs : samples.Nonempty)
    (x : ι → EuclideanSpace ℝ (Fin d)) (y : ι → Fin K) :
    empiricalAccuracy hK net samples x y = 1 ↔
      ∀ i ∈ samples, predictClass hK net (x i) = y i := by
  rw [empiricalAccuracy_def]
  have hcard : (0 : ℝ) < samples.card := Nat.cast_pos.mpr hs.card_pos
  have hmul : (1 / (samples.card : ℝ)) *
      (∑ i ∈ samples, if predictClass hK net (x i) = y i then (1 : ℝ) else 0) = 1 ↔
      (∑ i ∈ samples, if predictClass hK net (x i) = y i then (1 : ℝ) else 0) =
        ∑ i ∈ samples, (1 : ℝ) := by
    rw [one_div, inv_mul_eq_one₀ hcard.ne', Finset.sum_const, nsmul_eq_mul, mul_one]
    exact eq_comm
  have hle : ∀ i ∈ samples,
      (if predictClass hK net (x i) = y i then (1 : ℝ) else 0) ≤ 1 := by
    intro i _
    split_ifs <;> norm_num
  rw [hmul, Finset.sum_eq_sum_iff_of_le hle]
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · have hi' := h i hi
    split_ifs at hi' with heq
    · exact heq
    · norm_num at hi'
  · exact ite_eq_left_iff.mpr fun hne ↦ False.elim (hne (h i hi))

/-! ### Perturbation Stability Flip Rate -/

/-- Prediction flip rate
$\mathrm{Flip\ rate} = \frac{1}{|\mathcal{I}|}\sum_{i\in\mathcal{I}}
\mathbf{1}\{\hat{y}_i^{(\mathrm{pert})} \ne \hat{y}_i^{(\mathrm{orig})}\}$
measuring prediction sensitivity under input perturbations. -/
@[expose] noncomputable def perturbationFlipRate {ι α : Type*} [DecidableEq α]
    (samples : Finset ι) (yOrig yPert : ι → α) : ℝ :=
  (1 / (samples.card : ℝ)) *
    ∑ i ∈ samples, if yPert i ≠ yOrig i then (1 : ℝ) else 0

/-- Definitional unfolding of `perturbationFlipRate`. -/
lemma perturbationFlipRate_def {ι α : Type*} [DecidableEq α]
    (samples : Finset ι) (yOrig yPert : ι → α) :
    perturbationFlipRate samples yOrig yPert =
      (1 / (samples.card : ℝ)) *
        ∑ i ∈ samples, if yPert i ≠ yOrig i then (1 : ℝ) else 0 := rfl

/-- `perturbationFlipRate` is nonnegative. -/
theorem perturbationFlipRate_nonneg {ι α : Type*} [DecidableEq α]
    (samples : Finset ι) (yOrig yPert : ι → α) :
    0 ≤ perturbationFlipRate samples yOrig yPert := by
  rw [perturbationFlipRate_def]
  refine mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) ?_
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs <;> norm_num

/-- `perturbationFlipRate` is bounded above by `1`. -/
theorem perturbationFlipRate_le_one {ι α : Type*} [DecidableEq α]
    (samples : Finset ι) (yOrig yPert : ι → α) :
    perturbationFlipRate samples yOrig yPert ≤ 1 := by
  rw [perturbationFlipRate_def]
  rcases samples.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hcard : (0 : ℝ) < samples.card := Nat.cast_pos.mpr hs.card_pos
    have hsum : (∑ i ∈ samples, if yPert i ≠ yOrig i then (1 : ℝ) else 0) ≤ samples.card := by
      calc (∑ i ∈ samples, if yPert i ≠ yOrig i then (1 : ℝ) else 0)
          ≤ ∑ _i ∈ samples, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
        _ = samples.card := by simp
    calc ((1 / (samples.card : ℝ)) *
            ∑ i ∈ samples, if yPert i ≠ yOrig i then (1 : ℝ) else 0)
        ≤ (1 / (samples.card : ℝ)) * samples.card :=
          mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr hcard.le)
      _ = 1 := one_div_mul_cancel hcard.ne'

/-- Zero perturbation leaves predictions unchanged, giving flip rate `0`. -/
@[simp]
theorem perturbationFlipRate_self {ι α : Type*} [DecidableEq α]
    (samples : Finset ι) (y : ι → α) :
    perturbationFlipRate samples y y = 0 := by
  simp [perturbationFlipRate_def]

/-- Symmetry of `perturbationFlipRate` in original and perturbed labelings. -/
theorem perturbationFlipRate_symm {ι α : Type*} [DecidableEq α]
    (samples : Finset ι) (yOrig yPert : ι → α) :
    perturbationFlipRate samples yOrig yPert = perturbationFlipRate samples yPert yOrig := by
  simp only [perturbationFlipRate_def, ne_comm]

/-- Triangle inequality for `perturbationFlipRate` across sequential perturbations. -/
theorem perturbationFlipRate_triangle {ι α : Type*} [DecidableEq α]
    (samples : Finset ι) (y₂ y₁ y₀ : ι → α) :
    perturbationFlipRate samples y₂ y₀ ≤
      perturbationFlipRate samples y₂ y₁ + perturbationFlipRate samples y₁ y₀ := by
  rw [perturbationFlipRate_def, perturbationFlipRate_def, perturbationFlipRate_def, ← mul_add,
    ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (one_div_nonneg.mpr (Nat.cast_nonneg _))
  split_ifs with h02 h12 h01 <;> simp_all

/-- On a nonempty sample set, the flip rate between true labels and network predictions is the
complement of `empiricalAccuracy`. -/
theorem perturbationFlipRate_add_empiricalAccuracy {ι : Type*} {d H K : ℕ} (hK : 0 < K)
    (net : PostureNet d H K) {samples : Finset ι} (hs : samples.Nonempty)
    (x : ι → EuclideanSpace ℝ (Fin d)) (y : ι → Fin K) :
    perturbationFlipRate samples y (fun i ↦ predictClass hK net (x i)) +
      empiricalAccuracy hK net samples x y = 1 := by
  rw [perturbationFlipRate_def, empiricalAccuracy_def, ← mul_add, ← Finset.sum_add_distrib]
  have hcard : (0 : ℝ) < samples.card := Nat.cast_pos.mpr hs.card_pos
  have hsum : (∑ i ∈ samples, ((if predictClass hK net (x i) ≠ y i then (1 : ℝ) else 0) +
      if predictClass hK net (x i) = y i then (1 : ℝ) else 0)) = samples.card := by
    calc (∑ i ∈ samples, ((if predictClass hK net (x i) ≠ y i then (1 : ℝ) else 0) +
            if predictClass hK net (x i) = y i then (1 : ℝ) else 0))
        = ∑ _i ∈ samples, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
            split_ifs <;> simp_all
      _ = samples.card := by simp
  rw [hsum, one_div_mul_cancel hcard.ne']

/-! ### Posture-Recognition Architecture `(30, 12, 4)` Instantiation -/

/-- Architecture dimensions `(d, H, K) = (30, 12, 4)` used for the posture-recognition
classifier (`30` PCA features, hidden width `12`, `4` posture classes). -/
@[expose] def postureModelDims : ℕ × ℕ × ℕ := (30, 12, 4)

/-- $\ell_2$ regularization parameter $\lambda = 10^{-4}$ used in the posture-recognition study. -/
@[expose] noncomputable def postureRegParam : ℝ := (10 : ℝ) ^ (-4 : ℤ)

/-- Network with all weights and biases set to zero. -/
@[expose] def zeroPostureNet (d H K : ℕ) : PostureNet d H K where
  W₁ := 0
  b₁ := 0
  W₂ := 0
  b₂ := 0

/-- Hidden pre-activation of `zeroPostureNet` vanishes identically. -/
@[simp]
theorem hiddenPreAct_zeroPostureNet (d H K : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    hiddenPreAct (zeroPostureNet d H K) x = 0 := by
  ext i
  simp [zeroPostureNet]

/-- Hidden activation of `zeroPostureNet` vanishes identically. -/
@[simp]
theorem hiddenAct_zeroPostureNet (d H K : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    hiddenAct (zeroPostureNet d H K) x = 0 := by
  simp [hiddenAct_def]

/-- Logits of `zeroPostureNet` vanish identically. -/
@[simp]
theorem logits_zeroPostureNet (d H K : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    logits (zeroPostureNet d H K) x = 0 := by
  ext k
  simp [zeroPostureNet]

/-- `zeroPostureNet d H K` assigns uniform softmax probability `1 / K` to every class. -/
theorem softmaxProb_zeroPostureNet {d H K : ℕ} (x : EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    softmaxProb (zeroPostureNet d H K) x k = 1 / (K : ℝ) := by
  simp [softmaxProb_def]

/-- On the `(30, 12, 4)` posture-recognition architecture, `zeroPostureNet 30 12 4` assigns
probability `1 / 4` to each of the four posture classes. -/
theorem softmaxProb_zeroPostureClassifier (x : EuclideanSpace ℝ (Fin 30)) (k : Fin 4) :
    softmaxProb (zeroPostureNet 30 12 4) x k = 1 / 4 := by
  simpa using softmaxProb_zeroPostureNet (d := 30) (H := 12) x k

/-- On any nonempty sample set, `zeroPostureNet 30 12 4` with regularization `postureRegParam`
incurs regularized cross-entropy loss equal to `Real.log 4`. -/
theorem regularizedCrossEntropyLoss_zeroPostureClassifier {ι : Type*}
    {samples : Finset ι} (hs : samples.Nonempty)
    (x : ι → EuclideanSpace ℝ (Fin 30)) (y : ι → Fin 4) :
    regularizedCrossEntropyLoss (zeroPostureNet 30 12 4) postureRegParam samples x y =
      Real.log 4 := by
  have hcard : (samples.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  rw [regularizedCrossEntropyLoss_def]
  simp only [softmaxProb_zeroPostureClassifier]
  simp only [zeroPostureNet, frobeniusNormSq_zero, add_zero, mul_zero, Finset.sum_const,
    nsmul_eq_mul]
  have hlog : Real.log ((1 : ℝ) / 4) = -Real.log 4 := by
    rw [one_div, Real.log_inv]
  rw [hlog]
  field_simp [hcard]

end Papers.arxiv_2608_24766
