module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Vävinggren, Francis Bach,
   André M. H. Teixeira, Dave Zachariah, and Antônio H. Ribeiro, "A Robust Optimization
   Approach to Sparse Principal Component Analysis", arXiv:2606.03553 (v1),
   https://arxiv.org/abs/2606.03553.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Normed.Lp.PiLp

/-!
# Adversarial PCA Formulation and Closed-Form Reduction (`arXiv:2606.03553v1`)

This module formalizes Section 4 (`\section{Proposed Formulation}`) of David Vävinggren,
Francis Bach, André M. H. Teixeira, Dave Zachariah, and Antônio H. Ribeiro,
*A Robust Optimization Approach to Sparse Principal Component Analysis* (`arXiv:2606.03553v1`).

Specifically, we define the coordinate $\ell_1$, squared $\ell_2$, and $\ell_\infty$ norms on
$\mathbb{R}^m$ via `PiLp`, the tie-breaking sign function `posSign`, the latent-space
hyperrectangle $\Omega_\delta$, the ordinary PCA and Adversarial PCA single-sample and empirical
objectives, the closed-form sample and empirical objectives, and the columnwise adversarial
linear regression risk. We then prove the orthogonal projection identity, the quadratic expansion
under orthonormal decoder columns $A^\top A = I_k$, the exact closed-form inner maximization and
maximizer attainment (Proposition 1), consistency with ordinary PCA at $\delta = 0$, the global
reformulation, columnwise separability of the encoder update for fixed $A$, and an explicit
non-degenerate $3 \times 2$ witness.

## Main declarations

* `l1VecNorm`, `l2VecNormSq`, `lInfVecNorm`, `posSign`:
  coordinate norms on `Fin m → ℝ` linked to `PiLp` and tie-breaking sign function.
* `latentHyperrectangle`: axis-aligned latent perturbation set
  $\Omega_\delta = \prod_{j=1}^k [-\delta_j \|\beta_j\|_1, \delta_j \|\beta_j\|_1]$.
* `pcaSampleLoss`, `pcaObj`, `pcaThreshold`, `sparsePCAObj`:
  ordinary PCA reconstruction loss and objective, entrywise hard thresholding, and
  $\ell_1$-penalized Sparse PCA objective.
* `advPCASampleLoss`, `advPCASampleSupLoss`, `advPCAObj`:
  adversarially perturbed latent reconstruction loss, inner supremum, and empirical objective.
* `advPCAClosedFormSample`, `advPCAClosedFormObj`:
  closed-form regularized sample loss and empirical objective.
* `advPCAFixedAColObj`, `advPCARisk`, `meanAdvPCARisk`:
  columnwise adversarial linear regression objective and empirical risk.
* `l2VecNormSq_sub_proj_eq`, `advPCASampleLoss_eq_of_transpose_mul_self`:
  orthogonal projection norm identity and quadratic expansion for $A^\top A = I_k$.
* `advPCASampleLoss_optPert_mem`, `advPCASampleLoss_optPert_eq`,
  `advPCASampleLoss_le_closedForm`, `isGreatest_advPCASampleLoss`,
  `advPCASampleSupLoss_eq_closedForm`, `advPCASampleSupLoss_attained`:
  closed-form inner maximization and attainment of the worst-case latent perturbation.
* `advPCAClosedFormSample_zero`, `advPCAObj_zero_eq_pcaObj`:
  consistency with ordinary PCA at $\delta = 0$.
* `advPCAObj_eq_closedFormObj`: global equivalence of the min-max and closed-form
  objectives.
* `advPCAClosedFormObj_eq_sum_col`, `isMinOn_advPCAClosedFormObj_B_iff`:
  columnwise separability of the encoder minimization for fixed $A$.
* `exists_nontrivial_advPCA_prop1_witness`: explicit $3 \times 2$ intended-domain witness.

## Source correspondence

Corresponds to `main_preprint.tex` (`arXiv:2606.03553v1`),
Sections 1 and 3--4 and Appendix B.1:
* Sec. 1, Sec. 3: `pcaSampleLoss`, `pcaObj`.
* Section 3 thresholding and Sparse PCA: `pcaThreshold`, `sparsePCAObj`.
* Sec. 1 and Sec. 4 min-max formulation: `advPCASampleLoss`,
  `advPCASampleSupLoss`, `advPCAObj`.
* Latent hyperrectangle: `latentHyperrectangle`.
* Proposition 1 and Appendix B.1: `advPCASampleLoss_optPert_mem`,
  `advPCASampleLoss_optPert_eq`, `advPCASampleLoss_le_closedForm`, `isGreatest_advPCASampleLoss`,
  `advPCASampleSupLoss_eq_closedForm`, `advPCASampleSupLoss_attained`.
* Consistency at $\delta = 0$: `advPCAClosedFormSample_zero`, `advPCAObj_zero_eq_pcaObj`.
* Closed-form reformulation: `advPCAClosedFormSample`, `advPCAClosedFormObj`,
  `advPCAObj_eq_closedFormObj`.
* Columnwise separation and empirical risk: `advPCAFixedAColObj`,
  `advPCARisk`, `meanAdvPCARisk`, `advPCAClosedFormObj_eq_sum_col`,
  `isMinOn_advPCAClosedFormObj_B_iff`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2606_03553

/-! ### 1. Coordinate vector norms and sign function -/

/-- Coordinate $\ell_1$ norm $\|v\|_1 = \sum_{i=1}^m |v_i|$ on `Fin m → ℝ`. -/
def l1VecNorm {m : ℕ} (v : Fin m → ℝ) : ℝ := ∑ i : Fin m, |v i|

/-- Definitional equality for `l1VecNorm`. -/
lemma l1VecNorm_def {m : ℕ} (v : Fin m → ℝ) : l1VecNorm v = ∑ i : Fin m, |v i| := rfl

/-- Identification of `l1VecNorm` with the `PiLp 1` norm. -/
@[simp]
lemma l1VecNorm_eq_norm_toLp {m : ℕ} (v : Fin m → ℝ) :
    l1VecNorm v = ‖WithLp.toLp 1 v‖ := by
  rw [l1VecNorm_def, PiLp.norm_eq_of_L1]; simp [Real.norm_eq_abs]

/-- Nonnegativity of `l1VecNorm`. -/
lemma l1VecNorm_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ l1VecNorm v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The $\ell_1$ norm of the zero vector is zero. -/
@[grind =]
lemma l1VecNorm_zero {m : ℕ} : l1VecNorm (0 : Fin m → ℝ) = 0 := by rw [l1VecNorm_def]; simp

/-- Invariance of `l1VecNorm` under negation. -/
@[grind =]
lemma l1VecNorm_neg {m : ℕ} (v : Fin m → ℝ) : l1VecNorm (-v) = l1VecNorm v := by
  rw [l1VecNorm_def, l1VecNorm_def]; simp

/-- Squared Euclidean $\ell_2$ norm $\|v\|_2^2 = \sum_{i=1}^m v_i^2$ on `Fin m → ℝ`. -/
def l2VecNormSq {m : ℕ} (v : Fin m → ℝ) : ℝ := ∑ i : Fin m, (v i) ^ 2

/-- Definitional equality for `l2VecNormSq`. -/
lemma l2VecNormSq_def {m : ℕ} (v : Fin m → ℝ) :
    l2VecNormSq v = ∑ i : Fin m, (v i) ^ 2 := rfl

/-- Identification of `l2VecNormSq` with the squared `PiLp 2` norm. -/
@[simp]
lemma l2VecNormSq_eq_norm_sq {m : ℕ} (v : Fin m → ℝ) :
    l2VecNormSq v = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [l2VecNormSq_def, PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]

/-- Identification of `l2VecNormSq` with the coordinate dot product `v ⬝ᵥ v`. -/
@[grind =]
lemma l2VecNormSq_eq_dotProduct {m : ℕ} (v : Fin m → ℝ) :
    l2VecNormSq v = v ⬝ᵥ v := by
  rw [l2VecNormSq_eq_norm_sq, ← EuclideanSpace.dotProduct_ofLp_self]

/-- Nonnegativity of `l2VecNormSq`. -/
lemma l2VecNormSq_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ l2VecNormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The squared $\ell_2$ norm of the zero vector is zero. -/
@[grind =]
lemma l2VecNormSq_zero {m : ℕ} : l2VecNormSq (0 : Fin m → ℝ) = 0 := by rw [l2VecNormSq_def]; simp

/-- Invariance of `l2VecNormSq` under negation. -/
@[grind =]
lemma l2VecNormSq_neg {m : ℕ} (v : Fin m → ℝ) : l2VecNormSq (-v) = l2VecNormSq v := by
  rw [l2VecNormSq_def, l2VecNormSq_def]; simp

/-- Coordinate $\ell_\infty$ norm $\|v\|_\infty$ on `Fin m → ℝ` defined via `PiLp ⊤`. -/
def lInfVecNorm {m : ℕ} (v : Fin m → ℝ) : ℝ := ‖WithLp.toLp ⊤ v‖

/-- Definitional equality for `lInfVecNorm`. -/
lemma lInfVecNorm_def {m : ℕ} (v : Fin m → ℝ) : lInfVecNorm v = ‖WithLp.toLp ⊤ v‖ := rfl

/-- Nonnegativity of `lInfVecNorm`. -/
lemma lInfVecNorm_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ lInfVecNorm v := by
  rw [lInfVecNorm_def]; exact norm_nonneg _

/-- Each coordinate's absolute value is bounded above by `lInfVecNorm`. -/
lemma abs_le_lInfVecNorm {m : ℕ} (v : Fin m → ℝ) (i : Fin m) : |v i| ≤ lInfVecNorm v := by
  rw [lInfVecNorm_def, PiLp.norm_toLp, ← Real.norm_eq_abs]; exact norm_le_pi_norm v i

/-- Characterization of `lInfVecNorm v ≤ c` for `0 ≤ c`. -/
lemma lInfVecNorm_le_iff {m : ℕ} {v : Fin m → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    lInfVecNorm v ≤ c ↔ ∀ i : Fin m, |v i| ≤ c := by
  rw [lInfVecNorm_def, PiLp.norm_toLp, pi_norm_le_iff_of_nonneg hc]; simp only [Real.norm_eq_abs]

/-- Positive definiteness of `lInfVecNorm`. -/
@[simp, grind =]
lemma lInfVecNorm_eq_zero {m : ℕ} (v : Fin m → ℝ) : lInfVecNorm v = 0 ↔ v = 0 := by
  rw [lInfVecNorm_def, PiLp.norm_toLp, norm_eq_zero]

/-- Invariance of `lInfVecNorm` under negation. -/
@[simp, grind =]
lemma lInfVecNorm_neg {m : ℕ} (v : Fin m → ℝ) : lInfVecNorm (-v) = lInfVecNorm v := by
  rw [lInfVecNorm_def, lInfVecNorm_def, PiLp.norm_toLp, PiLp.norm_toLp, norm_neg]

/-- Tie-breaking real sign function returning `1` on `[0, ∞)` and `-1` on `(-∞, 0)`. -/
def posSign (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

/-- Definitional equality for `posSign`. -/
lemma posSign_def (t : ℝ) : posSign t = if 0 ≤ t then 1 else -1 := rfl

/-- The square of `posSign t` is always `1`. -/
@[simp, grind =]
lemma posSign_sq (t : ℝ) : posSign t ^ 2 = 1 := by rw [posSign_def]; split_ifs <;> norm_num

/-- Multiplying `posSign t` by `t` recovers `|t|`. -/
@[simp, grind =]
lemma posSign_mul_self_eq_abs (t : ℝ) : posSign t * t = |t| := by
  rw [posSign_def]; split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [abs_of_neg (not_le.mp h)]; ring

/-- The absolute value of `posSign t` is always `1`. -/
@[simp, grind =]
lemma abs_posSign_eq_one (t : ℝ) : |posSign t| = 1 := by rw [posSign_def]; split_ifs <;> norm_num

/-- The absolute value of `posSign t` is at most `1`. -/
lemma abs_posSign_le_one (t : ℝ) : |posSign t| ≤ 1 := (abs_posSign_eq_one t).le

/-! ### 2. Latent-space perturbation hyperrectangle -/

/-- Axis-aligned latent-space perturbation hyperrectangle
$\Omega_\delta = \prod_{j=1}^k [-\delta_j \|\beta_j\|_1, \delta_j \|\beta_j\|_1]$. -/
def latentHyperrectangle {d k : ℕ} (δ : Fin k → ℝ) (B : Matrix (Fin d) (Fin k) ℝ) :
    Set (Fin k → ℝ) :=
  {r | ∀ j : Fin k, |r j| ≤ δ j * l1VecNorm (fun i ↦ B i j)}

/-- Definitional equality for `latentHyperrectangle`. -/
lemma latentHyperrectangle_def {d k : ℕ} (δ : Fin k → ℝ) (B : Matrix (Fin d) (Fin k) ℝ) :
    latentHyperrectangle δ B =
      {r | ∀ j : Fin k, |r j| ≤ δ j * l1VecNorm (fun i ↦ B i j)} := rfl

/-- Membership characterization for `latentHyperrectangle`. -/
@[simp, grind =]
lemma mem_latentHyperrectangle_iff {d k : ℕ} (δ : Fin k → ℝ)
    (B : Matrix (Fin d) (Fin k) ℝ) (r : Fin k → ℝ) :
    r ∈ latentHyperrectangle δ B ↔
      ∀ j : Fin k, |r j| ≤ δ j * l1VecNorm (fun i ↦ B i j) :=
  Iff.rfl

/-- The zero perturbation belongs to `latentHyperrectangle δ B` whenever `0 ≤ δ j`
for all `j`. -/
lemma zero_mem_latentHyperrectangle {d k : ℕ} {δ : Fin k → ℝ} (hδ : ∀ j : Fin k, 0 ≤ δ j)
    (B : Matrix (Fin d) (Fin k) ℝ) : (0 : Fin k → ℝ) ∈ latentHyperrectangle δ B := by
  rw [mem_latentHyperrectangle_iff]; intro j; simp only [Pi.zero_apply, abs_zero]
  exact mul_nonneg (hδ j) (l1VecNorm_nonneg _)

/-- At zero radii `δ = 0`, `latentHyperrectangle 0 B` collapses to `{0}`. -/
@[grind =]
lemma latentHyperrectangle_zero {d k : ℕ} (B : Matrix (Fin d) (Fin k) ℝ) (r : Fin k → ℝ) :
    r ∈ latentHyperrectangle (0 : Fin k → ℝ) B ↔ r = 0 := by
  rw [mem_latentHyperrectangle_iff]; simp [funext_iff]

/-! ### 3. Single-sample and empirical PCA and Adversarial PCA objectives -/

/-- Single-sample ordinary PCA squared reconstruction error $\|x - A B^\top x\|_2^2$. -/
def pcaSampleLoss {d k : ℕ} (x : Fin d → ℝ) (A B : Matrix (Fin d) (Fin k) ℝ) : ℝ :=
  l2VecNormSq (x - A *ᵥ (Bᵀ *ᵥ x))

/-- Definitional equality for `pcaSampleLoss`. -/
lemma pcaSampleLoss_def {d k : ℕ} (x : Fin d → ℝ) (A B : Matrix (Fin d) (Fin k) ℝ) :
    pcaSampleLoss x A B = l2VecNormSq (x - A *ᵥ (Bᵀ *ᵥ x)) := rfl

/-- Nonnegativity of `pcaSampleLoss`. -/
lemma pcaSampleLoss_nonneg {d k : ℕ} (x : Fin d → ℝ) (A B : Matrix (Fin d) (Fin k) ℝ) :
    0 ≤ pcaSampleLoss x A B := by rw [pcaSampleLoss_def]; exact l2VecNormSq_nonneg _

/-- Empirical ordinary PCA reconstruction objective $\sum_{i=1}^n \|x_i - A B^\top x_i\|_2^2$. -/
def pcaObj {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (A B : Matrix (Fin d) (Fin k) ℝ) : ℝ :=
  ∑ i : Fin n, pcaSampleLoss (X i) A B

/-- Definitional equality for `pcaObj`. -/
lemma pcaObj_def {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (A B : Matrix (Fin d) (Fin k) ℝ) :
    pcaObj X A B = ∑ i : Fin n, pcaSampleLoss (X i) A B := rfl

/-- Nonnegativity of `pcaObj`. -/
lemma pcaObj_nonneg {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (A B : Matrix (Fin d) (Fin k) ℝ) : 0 ≤ pcaObj X A B :=
  Finset.sum_nonneg fun i _ ↦ pcaSampleLoss_nonneg (X i) A B

/-- Entrywise hard-thresholding operator $B_{ij} \mathbf{1}\{|B_{ij}| \ge \varepsilon\}$ on
encoder matrices `Matrix (Fin d) (Fin k) ℝ`. -/
def pcaThreshold {d k : ℕ} (B : Matrix (Fin d) (Fin k) ℝ) (ε : ℝ) :
    Matrix (Fin d) (Fin k) ℝ :=
  Matrix.of fun i j ↦ if ε ≤ |B i j| then B i j else 0

/-- Definitional equality for `pcaThreshold`. -/
lemma pcaThreshold_def {d k : ℕ} (B : Matrix (Fin d) (Fin k) ℝ) (ε : ℝ) :
    pcaThreshold B ε = Matrix.of fun i j ↦ if ε ≤ |B i j| then B i j else 0 := rfl

/-- Entrywise evaluation of `pcaThreshold`. -/
@[simp, grind =]
lemma pcaThreshold_apply {d k : ℕ} (B : Matrix (Fin d) (Fin k) ℝ) (ε : ℝ)
    (i : Fin d) (j : Fin k) :
    pcaThreshold B ε i j = if ε ≤ |B i j| then B i j else 0 := rfl

/-- At threshold $\varepsilon = 0$, `pcaThreshold B 0` leaves `B` unchanged. -/
@[simp, grind =]
lemma pcaThreshold_zero {d k : ℕ} (B : Matrix (Fin d) (Fin k) ℝ) :
    pcaThreshold B 0 = B := by ext i j; simp [abs_nonneg]

/-- Regularized Sparse PCA reconstruction objective
$\sum_{i=1}^n \|x_i - A B^\top x_i\|_2^2 + \sum_{j=1}^k \lambda_j \|\beta_j\|_1$. -/
def sparsePCAObj {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (A B : Matrix (Fin d) (Fin k) ℝ) (lam : Fin k → ℝ) : ℝ :=
  pcaObj X A B + ∑ j : Fin k, lam j * l1VecNorm (fun i ↦ B i j)

/-- Definitional equality for `sparsePCAObj`. -/
lemma sparsePCAObj_def {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (A B : Matrix (Fin d) (Fin k) ℝ) (lam : Fin k → ℝ) :
    sparsePCAObj X A B lam =
      pcaObj X A B + ∑ j : Fin k, lam j * l1VecNorm (fun i ↦ B i j) := rfl

/-- At zero regularization weights $\lambda = 0$, `sparsePCAObj` coincides with `pcaObj`. -/
@[simp, grind =]
lemma sparsePCAObj_zero {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (A B : Matrix (Fin d) (Fin k) ℝ) :
    sparsePCAObj X A B 0 = pcaObj X A B := by simp [sparsePCAObj_def]

/-- Nonnegativity of `sparsePCAObj` for nonnegative regularization weights $\lambda_j \ge 0$. -/
lemma sparsePCAObj_nonneg {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (A B : Matrix (Fin d) (Fin k) ℝ) {lam : Fin k → ℝ} (hlam : ∀ j, 0 ≤ lam j) :
    0 ≤ sparsePCAObj X A B lam :=
  add_nonneg (pcaObj_nonneg X A B)
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hlam j) (l1VecNorm_nonneg _))

/-- Single-sample adversarially perturbed reconstruction loss
$\|x - A(B^\top x + r)\|_2^2$. -/
def advPCASampleLoss {d k : ℕ} (x : Fin d → ℝ) (A B : Matrix (Fin d) (Fin k) ℝ)
    (r : Fin k → ℝ) : ℝ :=
  l2VecNormSq (x - A *ᵥ (Bᵀ *ᵥ x + r))

/-- Definitional equality for `advPCASampleLoss`. -/
lemma advPCASampleLoss_def {d k : ℕ} (x : Fin d → ℝ) (A B : Matrix (Fin d) (Fin k) ℝ)
    (r : Fin k → ℝ) :
    advPCASampleLoss x A B r = l2VecNormSq (x - A *ᵥ (Bᵀ *ᵥ x + r)) := rfl

/-- Evaluating `advPCASampleLoss` at zero perturbation recovers `pcaSampleLoss`. -/
@[simp, grind =]
lemma advPCASampleLoss_zero {d k : ℕ} (x : Fin d → ℝ) (A B : Matrix (Fin d) (Fin k) ℝ) :
    advPCASampleLoss x A B 0 = pcaSampleLoss x A B := by
  rw [advPCASampleLoss_def, pcaSampleLoss_def, add_zero]

/-- Nonnegativity of `advPCASampleLoss`. -/
lemma advPCASampleLoss_nonneg {d k : ℕ} (x : Fin d → ℝ) (A B : Matrix (Fin d) (Fin k) ℝ)
    (r : Fin k → ℝ) : 0 ≤ advPCASampleLoss x A B r := by
  rw [advPCASampleLoss_def]; exact l2VecNormSq_nonneg _

/-- Single-sample worst-case adversarial reconstruction loss
$\sup_{r \in \Omega_\delta} \|x - A(B^\top x + r)\|_2^2$. -/
def advPCASampleSupLoss {d k : ℕ} (x : Fin d → ℝ) (δ : Fin k → ℝ)
    (A B : Matrix (Fin d) (Fin k) ℝ) : ℝ :=
  sSup (advPCASampleLoss x A B '' latentHyperrectangle δ B)

/-- Definitional equality for `advPCASampleSupLoss`. -/
lemma advPCASampleSupLoss_def {d k : ℕ} (x : Fin d → ℝ) (δ : Fin k → ℝ)
    (A B : Matrix (Fin d) (Fin k) ℝ) :
    advPCASampleSupLoss x δ A B =
      sSup (advPCASampleLoss x A B '' latentHyperrectangle δ B) := rfl

/-- Empirical Adversarial PCA min-max objective
$\sum_{i=1}^n \sup_{r_i \in \Omega_\delta} \|x_i - A(B^\top x_i + r_i)\|_2^2$. -/
def advPCAObj {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (δ : Fin k → ℝ)
    (A B : Matrix (Fin d) (Fin k) ℝ) : ℝ :=
  ∑ i : Fin n, advPCASampleSupLoss (X i) δ A B

/-- Definitional equality for `advPCAObj`. -/
lemma advPCAObj_def {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (δ : Fin k → ℝ)
    (A B : Matrix (Fin d) (Fin k) ℝ) :
    advPCAObj X δ A B = ∑ i : Fin n, advPCASampleSupLoss (X i) δ A B := rfl

/-- Single-sample closed-form Adversarial PCA loss
$\|x - A A^\top x\|_2^2 + \sum_{j=1}^k (|\beta_j^\top x - \alpha_j^\top x| +
\delta_j \|\beta_j\|_1)^2$. -/
def advPCAClosedFormSample {d k : ℕ} (x : Fin d → ℝ) (δ : Fin k → ℝ)
    (A B : Matrix (Fin d) (Fin k) ℝ) : ℝ :=
  l2VecNormSq (x - A *ᵥ (Aᵀ *ᵥ x)) +
    ∑ j : Fin k, (|(fun i ↦ B i j) ⬝ᵥ x - (fun i ↦ A i j) ⬝ᵥ x| +
      δ j * l1VecNorm (fun i ↦ B i j)) ^ 2

/-- Definitional equality for `advPCAClosedFormSample`. -/
lemma advPCAClosedFormSample_def {d k : ℕ} (x : Fin d → ℝ) (δ : Fin k → ℝ)
    (A B : Matrix (Fin d) (Fin k) ℝ) :
    advPCAClosedFormSample x δ A B =
      l2VecNormSq (x - A *ᵥ (Aᵀ *ᵥ x)) +
        ∑ j : Fin k, (|(fun i ↦ B i j) ⬝ᵥ x - (fun i ↦ A i j) ⬝ᵥ x| +
          δ j * l1VecNorm (fun i ↦ B i j)) ^ 2 := rfl

/-- Nonnegativity of `advPCAClosedFormSample`. -/
lemma advPCAClosedFormSample_nonneg {d k : ℕ} (x : Fin d → ℝ) (δ : Fin k → ℝ)
    (A B : Matrix (Fin d) (Fin k) ℝ) : 0 ≤ advPCAClosedFormSample x δ A B := by
  rw [advPCAClosedFormSample_def]
  exact add_nonneg (l2VecNormSq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Empirical closed-form Adversarial PCA objective summed over all $n$ samples. -/
def advPCAClosedFormObj {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (δ : Fin k → ℝ)
    (A B : Matrix (Fin d) (Fin k) ℝ) : ℝ :=
  ∑ i : Fin n, advPCAClosedFormSample (X i) δ A B

/-- Definitional equality for `advPCAClosedFormObj`. -/
lemma advPCAClosedFormObj_def {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (δ : Fin k → ℝ)
    (A B : Matrix (Fin d) (Fin k) ℝ) :
    advPCAClosedFormObj X δ A B = ∑ i : Fin n, advPCAClosedFormSample (X i) δ A B := rfl

/-- Nonnegativity of `advPCAClosedFormObj`. -/
lemma advPCAClosedFormObj_nonneg {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (δ : Fin k → ℝ)
    (A B : Matrix (Fin d) (Fin k) ℝ) : 0 ≤ advPCAClosedFormObj X δ A B :=
  Finset.sum_nonneg fun i _ ↦ advPCAClosedFormSample_nonneg (X i) δ A B

/-- Columnwise Adversarial PCA objective for fixed decoder column $\alpha$:
$\sum_{i=1}^n (|\beta^\top x_i - \alpha^\top x_i| + \delta \|\beta\|_1)^2$. -/
def advPCAFixedAColObj {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ)
    (δ : ℝ) (β : Fin d → ℝ) : ℝ :=
  ∑ i : Fin n, (|β ⬝ᵥ X i - α ⬝ᵥ X i| + δ * l1VecNorm β) ^ 2

/-- Definitional equality for `advPCAFixedAColObj`. -/
lemma advPCAFixedAColObj_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ)
    (δ : ℝ) (β : Fin d → ℝ) :
    advPCAFixedAColObj X α δ β =
      ∑ i : Fin n, (|β ⬝ᵥ X i - α ⬝ᵥ X i| + δ * l1VecNorm β) ^ 2 := rfl

/-- Nonnegativity of `advPCAFixedAColObj`. -/
lemma advPCAFixedAColObj_nonneg {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ)
    (δ : ℝ) (β : Fin d → ℝ) : 0 ≤ advPCAFixedAColObj X α δ β :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Empirical Adversarial PCA risk $\widehat{\mathcal{R}}_\delta(\beta)$:
$\sum_{i=1}^n (|\alpha^\top x_i - \beta^\top x_i| + \delta \|\beta\|_1)^2$. -/
def advPCARisk {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ)
    (δ : ℝ) (β : Fin d → ℝ) : ℝ :=
  ∑ i : Fin n, (|α ⬝ᵥ X i - β ⬝ᵥ X i| + δ * l1VecNorm β) ^ 2

/-- Definitional equality for `advPCARisk`. -/
lemma advPCARisk_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ)
    (δ : ℝ) (β : Fin d → ℝ) :
    advPCARisk X α δ β = ∑ i : Fin n, (|α ⬝ᵥ X i - β ⬝ᵥ X i| + δ * l1VecNorm β) ^ 2 := rfl

/-- Equality of `advPCAFixedAColObj` and `advPCARisk` by symmetry of `|·|`. -/
theorem advPCAFixedAColObj_eq_advPCARisk {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (α : Fin d → ℝ) (δ : ℝ) (β : Fin d → ℝ) :
    advPCAFixedAColObj X α δ β = advPCARisk X α δ β := by
  rw [advPCAFixedAColObj_def, advPCARisk_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [abs_sub_comm]

/-- Nonnegativity of `advPCARisk`. -/
lemma advPCARisk_nonneg {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ)
    (δ : ℝ) (β : Fin d → ℝ) : 0 ≤ advPCARisk X α δ β :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Mean empirical Adversarial PCA risk $\frac{1}{n} \widehat{\mathcal{R}}_\delta(\beta)$. -/
def meanAdvPCARisk {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ)
    (δ : ℝ) (β : Fin d → ℝ) : ℝ :=
  (1 / (n : ℝ)) * advPCARisk X α δ β

/-- Definitional equality for `meanAdvPCARisk`. -/
lemma meanAdvPCARisk_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ)
    (δ : ℝ) (β : Fin d → ℝ) :
    meanAdvPCARisk X α δ β = (1 / (n : ℝ)) * advPCARisk X α δ β := rfl

/-- Nonnegativity of `meanAdvPCARisk`. -/
lemma meanAdvPCARisk_nonneg {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ)
    (δ : ℝ) (β : Fin d → ℝ) : 0 ≤ meanAdvPCARisk X α δ β :=
  mul_nonneg (by positivity) (advPCARisk_nonneg X α δ β)

/-- For $n > 0$, `advPCARisk` equals `n` times `meanAdvPCARisk`. -/
theorem advPCARisk_eq_nat_mul_meanAdvPCARisk {n d : ℕ} (hn : 0 < n)
    (X : Matrix (Fin n) (Fin d) ℝ) (α : Fin d → ℝ) (δ : ℝ) (β : Fin d → ℝ) :
    advPCARisk X α δ β = (n : ℝ) * meanAdvPCARisk X α δ β := by
  rw [meanAdvPCARisk_def]; have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; field_simp [hn']

/-! ### 4. Orthogonal projection identity and inner hyperrectangle maximization -/

private lemma transpose_mulVec_sub_proj_eq_zero {d k : ℕ} (x : Fin d → ℝ)
    {A : Matrix (Fin d) (Fin k) ℝ} (hA : Aᵀ * A = 1) :
    Aᵀ *ᵥ (x - A *ᵥ (Aᵀ *ᵥ x)) = 0 := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec, sub_self]

private lemma l2VecNormSq_mulVec_eq {d k : ℕ} (w : Fin k → ℝ)
    {A : Matrix (Fin d) (Fin k) ℝ} (hA : Aᵀ * A = 1) :
    l2VecNormSq (A *ᵥ w) = l2VecNormSq w := by
  rw [l2VecNormSq_eq_dotProduct, l2VecNormSq_eq_dotProduct, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]

private lemma l2VecNormSq_add {m : ℕ} (u v : Fin m → ℝ) :
    l2VecNormSq (u + v) = l2VecNormSq u + l2VecNormSq v + 2 * (v ⬝ᵥ u) := by
  rw [l2VecNormSq_eq_dotProduct, l2VecNormSq_eq_dotProduct, l2VecNormSq_eq_dotProduct,
    dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_comm u v]; ring

private lemma l2VecNormSq_sub {m : ℕ} (u v : Fin m → ℝ) :
    l2VecNormSq (u - v) = l2VecNormSq u + l2VecNormSq v - 2 * (u ⬝ᵥ v) := by
  rw [l2VecNormSq_eq_dotProduct, l2VecNormSq_eq_dotProduct, l2VecNormSq_eq_dotProduct,
    dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_comm v u]; ring

private lemma transpose_sub_mulVec_apply {d k : ℕ} (A B : Matrix (Fin d) (Fin k) ℝ)
    (x : Fin d → ℝ) (j : Fin k) :
    ((B - A)ᵀ *ᵥ x) j = (fun i ↦ B i j) ⬝ᵥ x - (fun i ↦ A i j) ⬝ᵥ x := by
  simp [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]

/-- **Orthogonal projection norm identity.** When $A^\top A = I_k$, the squared residual norm
$\|x - A A^\top x\|_2^2$ equals $\|x\|_2^2 - \|A^\top x\|_2^2$. -/
theorem l2VecNormSq_sub_proj_eq {d k : ℕ} (x : Fin d → ℝ)
    {A : Matrix (Fin d) (Fin k) ℝ} (hA : Aᵀ * A = 1) :
    l2VecNormSq (x - A *ᵥ (Aᵀ *ᵥ x)) = l2VecNormSq x - l2VecNormSq (Aᵀ *ᵥ x) := by
  set u : Fin d → ℝ := x - A *ᵥ (Aᵀ *ᵥ x)
  set v : Fin d → ℝ := A *ᵥ (Aᵀ *ᵥ x)
  have hx : x = u + v := by simp [u, v]
  have huv : v ⬝ᵥ u = 0 := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      transpose_mulVec_sub_proj_eq_zero x hA, zero_dotProduct]
  have hv : l2VecNormSq v = l2VecNormSq (Aᵀ *ᵥ x) := l2VecNormSq_mulVec_eq (Aᵀ *ᵥ x) hA
  have hsum : l2VecNormSq x = l2VecNormSq u + l2VecNormSq (Aᵀ *ᵥ x) := by
    calc l2VecNormSq x = l2VecNormSq (u + v) := by rw [hx]
      _ = l2VecNormSq u + l2VecNormSq (Aᵀ *ᵥ x) := by rw [l2VecNormSq_add, huv, hv]; ring
  linarith

/-- **Quadratic expansion of the perturbed sample loss.** When $A^\top A = I_k$,
$\|x - A(B^\top x + r)\|_2^2 = \|x - A A^\top x\|_2^2 + \|(B - A)^\top x\|_2^2 + \|r\|_2^2
+ 2 r^\top (B - A)^\top x$. -/
theorem advPCASampleLoss_eq_of_transpose_mul_self {d k : ℕ} (x : Fin d → ℝ)
    (A B : Matrix (Fin d) (Fin k) ℝ) (r : Fin k → ℝ) (hA : Aᵀ * A = 1) :
    advPCASampleLoss x A B r =
      l2VecNormSq (x - A *ᵥ (Aᵀ *ᵥ x)) + l2VecNormSq ((B - A)ᵀ *ᵥ x) +
        l2VecNormSq r + 2 * (r ⬝ᵥ ((B - A)ᵀ *ᵥ x)) := by
  rw [advPCASampleLoss_def]
  set u : Fin d → ℝ := x - A *ᵥ (Aᵀ *ᵥ x)
  set e : Fin k → ℝ := (B - A)ᵀ *ᵥ x
  have hdecomp : x - A *ᵥ (Bᵀ *ᵥ x + r) = u - A *ᵥ (e + r) := by
    simp only [u, e, Matrix.transpose_sub, Matrix.sub_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_sub]; abel
  have horth : u ⬝ᵥ (A *ᵥ (e + r)) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      transpose_mulVec_sub_proj_eq_zero x hA, zero_dotProduct]
  rw [hdecomp, l2VecNormSq_sub, horth, l2VecNormSq_mulVec_eq (e + r) hA, l2VecNormSq_add]; ring

/-- **Feasibility of the signed worst-case perturbation.** When $\delta_j \ge 0$ for all
$j$, the signed perturbation $\hat{r}_j = \mathrm{posSign}(\beta_j^\top x - \alpha_j^\top x)
\delta_j \|\beta_j\|_1$ lies in $\Omega_\delta$. -/
theorem advPCASampleLoss_optPert_mem {d k : ℕ} (x : Fin d → ℝ) {δ : Fin k → ℝ}
    (hδ : ∀ j : Fin k, 0 ≤ δ j) (A B : Matrix (Fin d) (Fin k) ℝ) :
    (fun j : Fin k ↦
      posSign ((fun i ↦ B i j) ⬝ᵥ x - (fun i ↦ A i j) ⬝ᵥ x) *
        (δ j * l1VecNorm (fun i ↦ B i j))) ∈ latentHyperrectangle δ B := by
  rw [mem_latentHyperrectangle_iff]; intro j
  rw [abs_mul, abs_posSign_eq_one, one_mul, abs_of_nonneg (mul_nonneg (hδ j) (l1VecNorm_nonneg _))]

/-- **Attainment of the closed-form sample loss at the signed perturbation.** Under
$A^\top A = I_k$, evaluating `advPCASampleLoss` at $\hat{r}$ yields
`advPCAClosedFormSample`. -/
theorem advPCASampleLoss_optPert_eq {d k : ℕ} (x : Fin d → ℝ) (δ : Fin k → ℝ)
    (A B : Matrix (Fin d) (Fin k) ℝ) (hA : Aᵀ * A = 1) :
    advPCASampleLoss x A B
      (fun j : Fin k ↦
        posSign ((fun i ↦ B i j) ⬝ᵥ x - (fun i ↦ A i j) ⬝ᵥ x) *
          (δ j * l1VecNorm (fun i ↦ B i j))) =
      advPCAClosedFormSample x δ A B := by
  set rHat : Fin k → ℝ := fun j ↦
    posSign ((fun i ↦ B i j) ⬝ᵥ x - (fun i ↦ A i j) ⬝ᵥ x) * (δ j * l1VecNorm (fun i ↦ B i j))
  rw [advPCASampleLoss_eq_of_transpose_mul_self x A B rHat hA, advPCAClosedFormSample_def]
  simp_rw [l2VecNormSq_def]
  have hdot : rHat ⬝ᵥ ((B - A)ᵀ *ᵥ x) = ∑ j : Fin k, rHat j * ((B - A)ᵀ *ᵥ x) j := rfl
  have hsum :
      (∑ j : Fin k, ((B - A)ᵀ *ᵥ x) j ^ 2) + (∑ j : Fin k, rHat j ^ 2) +
          2 * ∑ j : Fin k, rHat j * ((B - A)ᵀ *ᵥ x) j =
        ∑ j : Fin k,
          (|(fun i ↦ B i j) ⬝ᵥ x - (fun i ↦ A i j) ⬝ᵥ x| +
            δ j * l1VecNorm (fun i ↦ B i j)) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    set e : ℝ := (fun i ↦ B i j) ⬝ᵥ x - (fun i ↦ A i j) ⬝ᵥ x
    set c : ℝ := δ j * l1VecNorm (fun i ↦ B i j)
    have he : ((B - A)ᵀ *ᵥ x) j = e := transpose_sub_mulVec_apply A B x j
    have hr1 : rHat j ^ 2 = c ^ 2 := by simp only [rHat, mul_pow, posSign_sq, one_mul, c]
    have hr2 : rHat j * e = c * |e| := by
      calc rHat j * e = c * (posSign e * e) := by dsimp [rHat, e, c]; ring
        _ = c * |e| := by rw [posSign_mul_self_eq_abs]
    rw [he, hr1, hr2, ← sq_abs e]; ring
  rw [hdot]; linarith

/-- **Upper bound on `latentHyperrectangle`.** Under $A^\top A = I_k$,
for every $r \in \Omega_\delta$, the perturbed loss is at most `advPCAClosedFormSample`. -/
theorem advPCASampleLoss_le_closedForm {d k : ℕ} (x : Fin d → ℝ) {δ : Fin k → ℝ}
    (A B : Matrix (Fin d) (Fin k) ℝ) {r : Fin k → ℝ} (hr : r ∈ latentHyperrectangle δ B)
    (hA : Aᵀ * A = 1) :
    advPCASampleLoss x A B r ≤ advPCAClosedFormSample x δ A B := by
  rw [mem_latentHyperrectangle_iff] at hr
  rw [advPCASampleLoss_eq_of_transpose_mul_self x A B r hA, advPCAClosedFormSample_def]
  simp_rw [l2VecNormSq_def]
  have hdot : r ⬝ᵥ ((B - A)ᵀ *ᵥ x) = ∑ j : Fin k, r j * ((B - A)ᵀ *ᵥ x) j := rfl
  have hsum :
      (∑ j : Fin k, ((B - A)ᵀ *ᵥ x) j ^ 2) + (∑ j : Fin k, r j ^ 2) +
          2 * ∑ j : Fin k, r j * ((B - A)ᵀ *ᵥ x) j ≤
        ∑ j : Fin k,
          (|(fun i ↦ B i j) ⬝ᵥ x - (fun i ↦ A i j) ⬝ᵥ x| +
            δ j * l1VecNorm (fun i ↦ B i j)) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    set e : ℝ := (fun i ↦ B i j) ⬝ᵥ x - (fun i ↦ A i j) ⬝ᵥ x
    set c : ℝ := δ j * l1VecNorm (fun i ↦ B i j)
    have he : ((B - A)ᵀ *ᵥ x) j = e := transpose_sub_mulVec_apply A B x j
    have hrj : |r j| ≤ c := hr j
    have hsq : r j ^ 2 ≤ c ^ 2 := by
      rw [← sq_abs (r j)]; exact sq_le_sq' (by linarith [abs_nonneg (r j)]) hrj
    have hmul : r j * e ≤ c * |e| := by
      calc r j * e ≤ |r j * e| := le_abs_self _
        _ = |r j| * |e| := abs_mul _ _
        _ ≤ c * |e| := mul_le_mul_of_nonneg_right hrj (abs_nonneg _)
    rw [he]
    calc e ^ 2 + r j ^ 2 + 2 * (r j * e)
        ≤ |e| ^ 2 + c ^ 2 + 2 * (c * |e|) := by rw [sq_abs]; linarith
      _ = (|e| + c) ^ 2 := by ring
  rw [hdot]; linarith

/-- **Greatest element of the perturbed loss image.** Under $A^\top A = I_k$ and
$\delta_j \ge 0$, `advPCAClosedFormSample x δ A B` is the greatest element of
`advPCASampleLoss x A B '' latentHyperrectangle δ B`. -/
theorem isGreatest_advPCASampleLoss {d k : ℕ} (x : Fin d → ℝ) (δ : Fin k → ℝ)
    (A B : Matrix (Fin d) (Fin k) ℝ) (hA : Aᵀ * A = 1) (hδ : ∀ j : Fin k, 0 ≤ δ j) :
    IsGreatest (advPCASampleLoss x A B '' latentHyperrectangle δ B)
      (advPCAClosedFormSample x δ A B) := by
  refine ⟨⟨_, advPCASampleLoss_optPert_mem x hδ A B, advPCASampleLoss_optPert_eq x δ A B hA⟩, ?_⟩
  rintro y ⟨r, hr, rfl⟩; exact advPCASampleLoss_le_closedForm x A B hr hA

/-- **Closed-form evaluation of the inner supremum.** Under $A^\top A = I_k$ and $\delta_j \ge 0$,
`advPCASampleSupLoss x δ A B = advPCAClosedFormSample x δ A B`. -/
theorem advPCASampleSupLoss_eq_closedForm {d k : ℕ} (x : Fin d → ℝ) (δ : Fin k → ℝ)
    (A B : Matrix (Fin d) (Fin k) ℝ) (hA : Aᵀ * A = 1) (hδ : ∀ j : Fin k, 0 ≤ δ j) :
    advPCASampleSupLoss x δ A B = advPCAClosedFormSample x δ A B := by
  rw [advPCASampleSupLoss_def]; exact (isGreatest_advPCASampleLoss x δ A B hA hδ).csSup_eq

/-- **Attainment of the inner supremum on the latent hyperrectangle.** Under $A^\top A = I_k$
and $\delta_j \ge 0$, `advPCASampleSupLoss x δ A B` is attained by some
$r \in \Omega_\delta$. -/
theorem advPCASampleSupLoss_attained {d k : ℕ} (x : Fin d → ℝ) (δ : Fin k → ℝ)
    (A B : Matrix (Fin d) (Fin k) ℝ) (hA : Aᵀ * A = 1) (hδ : ∀ j : Fin k, 0 ≤ δ j) :
    ∃ r ∈ latentHyperrectangle δ B,
      advPCASampleLoss x A B r = advPCASampleSupLoss x δ A B := by
  refine ⟨_, advPCASampleLoss_optPert_mem x hδ A B, ?_⟩
  rw [advPCASampleLoss_optPert_eq x δ A B hA, advPCASampleSupLoss_eq_closedForm x δ A B hA hδ]

/-- Nonnegativity of `advPCASampleSupLoss` under $A^\top A = I_k$ and $\delta_j \ge 0$. -/
lemma advPCASampleSupLoss_nonneg {d k : ℕ} (x : Fin d → ℝ) (δ : Fin k → ℝ)
    (A B : Matrix (Fin d) (Fin k) ℝ) (hA : Aᵀ * A = 1) (hδ : ∀ j : Fin k, 0 ≤ δ j) :
    0 ≤ advPCASampleSupLoss x δ A B := by
  rw [advPCASampleSupLoss_eq_closedForm x δ A B hA hδ]; exact advPCAClosedFormSample_nonneg x δ A B

/-- Nonnegativity of `advPCAObj` under $A^\top A = I_k$ and $\delta_j \ge 0$. -/
lemma advPCAObj_nonneg {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (δ : Fin k → ℝ)
    (A B : Matrix (Fin d) (Fin k) ℝ) (hA : Aᵀ * A = 1) (hδ : ∀ j : Fin k, 0 ≤ δ j) :
    0 ≤ advPCAObj X δ A B :=
  Finset.sum_nonneg fun i _ ↦ advPCASampleSupLoss_nonneg (X i) δ A B hA hδ

/-! ### 5. Consistency with PCA at `δ = 0`, global reformulation, and columnwise separability -/

/-- **Consistency with ordinary PCA at $\delta = 0$ (sample level).** Under $A^\top A = I_k$,
setting $\delta = 0$ in `advPCAClosedFormSample` recovers `pcaSampleLoss`. -/
theorem advPCAClosedFormSample_zero {d k : ℕ} (x : Fin d → ℝ)
    (A B : Matrix (Fin d) (Fin k) ℝ) (hA : Aᵀ * A = 1) :
    advPCAClosedFormSample x 0 A B = pcaSampleLoss x A B := by
  rw [← advPCASampleSupLoss_eq_closedForm x 0 A B hA (fun _ ↦ le_rfl), advPCASampleSupLoss_def]
  have himg : advPCASampleLoss x A B '' latentHyperrectangle (0 : Fin k → ℝ) B =
      {pcaSampleLoss x A B} := by
    ext y; simp only [Set.mem_image, latentHyperrectangle_zero, exists_eq_left,
      advPCASampleLoss_zero, Set.mem_singleton_iff, eq_comm]
  rw [himg, csSup_singleton]

/-- **Consistency with ordinary PCA at $\delta = 0$ (empirical objective).** Under
$A^\top A = I_k$, `advPCAObj X 0 A B = pcaObj X A B`. -/
theorem advPCAObj_zero_eq_pcaObj {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (A B : Matrix (Fin d) (Fin k) ℝ) (hA : Aᵀ * A = 1) :
    advPCAObj X 0 A B = pcaObj X A B := by
  rw [advPCAObj_def, pcaObj_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [advPCASampleSupLoss_eq_closedForm (X i) 0 A B hA (fun _ ↦ le_rfl),
    advPCAClosedFormSample_zero (X i) A B hA]

/-- **Global closed-form reformulation.** Under $A^\top A = I_k$ and
$\delta_j \ge 0$, `advPCAObj X δ A B = advPCAClosedFormObj X δ A B`. -/
theorem advPCAObj_eq_closedFormObj {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (δ : Fin k → ℝ) (A B : Matrix (Fin d) (Fin k) ℝ)
    (hA : Aᵀ * A = 1) (hδ : ∀ j : Fin k, 0 ≤ δ j) :
    advPCAObj X δ A B = advPCAClosedFormObj X δ A B := by
  rw [advPCAObj_def, advPCAClosedFormObj_def]
  exact Finset.sum_congr rfl fun i _ ↦ advPCASampleSupLoss_eq_closedForm (X i) δ A B hA hδ

/-- **Columnwise decomposition of the closed-form objective.** For any fixed $A$,
`advPCAClosedFormObj X δ A B` decomposes as `pcaObj X A A` plus the sum over
$j = 1, \dots, k$ of `advPCAFixedAColObj X (fun i ↦ A i j) (δ j) (fun i ↦ B i j)`. -/
theorem advPCAClosedFormObj_eq_sum_col {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (δ : Fin k → ℝ) (A B : Matrix (Fin d) (Fin k) ℝ) :
    advPCAClosedFormObj X δ A B =
      pcaObj X A A +
        ∑ j : Fin k, advPCAFixedAColObj X (fun i ↦ A i j) (δ j) (fun i ↦ B i j) := by
  rw [advPCAClosedFormObj_def, pcaObj_def]
  simp_rw [advPCAClosedFormSample_def, pcaSampleLoss_def, advPCAFixedAColObj_def]
  rw [Finset.sum_add_distrib, Finset.sum_comm]

/-- **Columnwise separability of encoder minimization.** For fixed $A$, a matrix
$B$ globally minimizes `advPCAClosedFormObj X δ A` if and only if each column
$j \mapsto B(\cdot, j)$ globally minimizes `advPCAFixedAColObj X (fun i ↦ A i j) (δ j)`. -/
theorem isMinOn_advPCAClosedFormObj_B_iff {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (δ : Fin k → ℝ) (A B : Matrix (Fin d) (Fin k) ℝ) :
    IsMinOn (fun B' : Matrix (Fin d) (Fin k) ℝ ↦ advPCAClosedFormObj X δ A B') Set.univ B ↔
      ∀ j : Fin k,
        IsMinOn (advPCAFixedAColObj X (fun i ↦ A i j) (δ j)) Set.univ (fun i ↦ B i j) := by
  constructor
  · intro hmin j₀ β _; classical
    let B' : Matrix (Fin d) (Fin k) ℝ := Matrix.of fun i j ↦ if j = j₀ then β i else B i j
    have hle : advPCAClosedFormObj X δ A B ≤ advPCAClosedFormObj X δ A B' := hmin (Set.mem_univ B')
    rw [advPCAClosedFormObj_eq_sum_col, advPCAClosedFormObj_eq_sum_col] at hle
    have hsum := le_of_add_le_add_left hle
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at hsum
    have hrest :
        ∑ j ∈ Finset.univ.erase j₀,
            advPCAFixedAColObj X (fun i ↦ A i j) (δ j) (fun i ↦ B i j) =
          ∑ j ∈ Finset.univ.erase j₀,
            advPCAFixedAColObj X (fun i ↦ A i j) (δ j) (fun i ↦ B' i j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjne : j ≠ j₀ := Finset.ne_of_mem_erase hj
      have hcol : (fun i ↦ B' i j) = fun i ↦ B i j := by ext i; simp [B', hjne]
      rw [hcol]
    have hj0 : (fun i ↦ B' i j₀) = β := by ext i; simp [B']
    rw [hrest, hj0] at hsum; exact le_of_add_le_add_right hsum
  · intro hcol B' _
    change advPCAClosedFormObj X δ A B ≤ advPCAClosedFormObj X δ A B'
    rw [advPCAClosedFormObj_eq_sum_col, advPCAClosedFormObj_eq_sum_col]
    gcongr with j _; exact hcol j (Set.mem_univ (fun i ↦ B' i j))

/-- **Columnwise decomposition in terms of `advPCARisk`.** For any fixed $A$,
`advPCAClosedFormObj X δ A B` equals `pcaObj X A A` plus the sum of columnwise
empirical risks `advPCARisk X (fun i ↦ A i j) (δ j) (fun i ↦ B i j)`. -/
theorem advPCAClosedFormObj_eq_sum_risk {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (δ : Fin k → ℝ) (A B : Matrix (Fin d) (Fin k) ℝ) :
    advPCAClosedFormObj X δ A B =
      pcaObj X A A +
        ∑ j : Fin k, advPCARisk X (fun i ↦ A i j) (δ j) (fun i ↦ B i j) := by
  rw [advPCAClosedFormObj_eq_sum_col]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ advPCAFixedAColObj_eq_advPCARisk _ _ _ _

/-! ### 6. Non-degenerate intended-domain witness -/

/-- **Non-degenerate intended-domain witness for closed-form Adversarial PCA.** On $d = 3$,
$k = 2$ with orthonormal decoder columns $A^\top A = I_2$, nonzero encoder $B \ne 0$, and strictly
positive radii $\delta_j > 0$, the signed perturbation $\hat{r} \in \Omega_\delta$ attains
`advPCASampleSupLoss x δ A B = advPCAClosedFormSample x δ A B` and strictly
exceeds the unperturbed PCA loss `pcaSampleLoss x A B`. -/
theorem exists_nontrivial_advPCA_prop1_witness :
    ∃ (x : Fin 3 → ℝ) (δ : Fin 2 → ℝ) (A B : Matrix (Fin 3) (Fin 2) ℝ) (rHat : Fin 2 → ℝ),
      Aᵀ * A = 1 ∧ B ≠ 0 ∧ (∀ j : Fin 2, 0 < δ j) ∧ rHat ∈ latentHyperrectangle δ B ∧
      advPCASampleLoss x A B rHat = advPCASampleSupLoss x δ A B ∧
      advPCASampleSupLoss x δ A B = advPCAClosedFormSample x δ A B ∧
      pcaSampleLoss x A B < advPCASampleSupLoss x δ A B := by
  let x : Fin 3 → ℝ := fun i ↦ if (i : ℕ) = 0 then 1 else if (i : ℕ) = 1 then -1 else 2
  let δ : Fin 2 → ℝ := fun j ↦ if (j : ℕ) = 0 then 1 else 2
  let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
  let B : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    if (i : ℕ) = 0 then 2 else if (i : ℕ) = 2 ∧ (j : ℕ) = 1 then 1 else 0
  let rHat : Fin 2 → ℝ := fun j ↦
    posSign ((fun i ↦ B i j) ⬝ᵥ x - (fun i ↦ A i j) ⬝ᵥ x) * (δ j * l1VecNorm (fun i ↦ B i j))
  have hA : Aᵀ * A = 1 := by
    ext j₁ j₂; fin_cases j₁ <;> fin_cases j₂ <;> simp [A, Matrix.mul_apply, Fin.sum_univ_three]
  have hB : B ≠ 0 := by
    intro h0; have h00 : B 0 0 = (0 : Matrix (Fin 3) (Fin 2) ℝ) 0 0 := congrFun (congrFun h0 0) 0
    simp [B] at h00
  have hδpos : ∀ j : Fin 2, 0 < δ j := fun j ↦ by fin_cases j <;> norm_num [δ]
  have hδnonneg : ∀ j : Fin 2, 0 ≤ δ j := fun j ↦ (hδpos j).le
  have hmem : rHat ∈ latentHyperrectangle δ B := advPCASampleLoss_optPert_mem x hδnonneg A B
  have heq_closed : advPCASampleSupLoss x δ A B = advPCAClosedFormSample x δ A B :=
    advPCASampleSupLoss_eq_closedForm x δ A B hA hδnonneg
  have heq_att : advPCASampleLoss x A B rHat = advPCASampleSupLoss x δ A B := by
    rw [advPCASampleLoss_optPert_eq x δ A B hA, heq_closed]
  have hpca : pcaSampleLoss x A B = 30 := by
    rw [pcaSampleLoss_def, l2VecNormSq_def]
    simp only [Matrix.mulVec_mulVec, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, Pi.sub_apply, x, A, B]; norm_num
  have hclosed : advPCAClosedFormSample x δ A B = 134 := by
    rw [advPCAClosedFormSample_def, l2VecNormSq_def]; simp_rw [l1VecNorm_def]
    simp only [Matrix.mulVec_mulVec, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, Pi.sub_apply, x, δ, A, B]; norm_num
  refine ⟨x, δ, A, B, rHat, hA, hB, hδpos, hmem, heq_att, heq_closed, ?_⟩
  rw [hpca, heq_closed, hclosed]; norm_num

end Papers.arxiv_2606_03553

end
