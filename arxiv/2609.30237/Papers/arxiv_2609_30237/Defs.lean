module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio López-Rivera, "Proximity operator
   of the weighted squared $\ell_{2,\infty}$ norm with applications", arXiv:2609.30237,
   https://arxiv.org/abs/2609.30237. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Definitions for Proximity Operators of the Weighted Squared $\ell_{2,\infty}$ Norm

Core definitions and algebraic/analytic helpers for the formalization of
*Proximity operator of the weighted squared $\ell_{2,\infty}$ norm with applications*
(`arXiv:2609.30237`):

- Product Euclidean block space `BlockSpace N n = PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))`
  and standard probability simplex `Optimization.stdSimplex (Fin N)`.
- Weighted squared $\ell_{2,\infty}$ objective `weightedL2InftySq` and its weakly convex negated
  counterpart `negWeightedL2InftySq`, together with translated versions `weightedL2InftySqShift`
  and `negWeightedL2InftySqShift`.
- Simplex auxiliary objectives `convexAuxObj` and `weaklyConvexAuxObj`, active-set threshold
  indices `convexThresholdIdx` and `weaklyConvexThresholdIdx`, and closed-form simplex solutions
  `convexSimplexSol` and `weaklyConvexSimplexSol`.
- Forward–backward denoising iteration `denoisingFBStep` / `denoisingFBIter` and projected
  variable-smoothing iteration `dispersionVSStep` / `dispersionVSIter` for weighted max-min
  dispersion.

## Main declarations

- `Papers.arxiv_2609_30237.BlockSpace`, `Papers.arxiv_2609_30237.weightedL2InftySq`,
  `Papers.arxiv_2609_30237.negWeightedL2InftySq`.
- `Papers.arxiv_2609_30237.convexAuxObj`, `Papers.arxiv_2609_30237.convexThresholdIdx`,
  `Papers.arxiv_2609_30237.convexSimplexSol`.
- `Papers.arxiv_2609_30237.weaklyConvexAuxObj`,
  `Papers.arxiv_2609_30237.weaklyConvexThresholdIdx`,
  `Papers.arxiv_2609_30237.weaklyConvexSimplexSol`.
- `Papers.arxiv_2609_30237.denoisingSmoothObj`, `Papers.arxiv_2609_30237.denoisingGrad`,
  `Papers.arxiv_2609_30237.denoisingFBStepReg`, `Papers.arxiv_2609_30237.denoisingFBIterReg`,
  `Papers.arxiv_2609_30237.denoisingFBStep`, `Papers.arxiv_2609_30237.denoisingFBIter`.
- `Papers.arxiv_2609_30237.diagonalSubspace`, `Papers.arxiv_2609_30237.projDiagonal`,
  `Papers.arxiv_2609_30237.dispersionPenaltyObj`, `Papers.arxiv_2609_30237.dispersionSmoothObj`,
  `Papers.arxiv_2609_30237.dispersionGrad`, `Papers.arxiv_2609_30237.dispersionSmoothingObj`,
  `Papers.arxiv_2609_30237.dispersionVSStep`, `Papers.arxiv_2609_30237.dispersionVSIter`,
  `Papers.arxiv_2609_30237.dispersionRateConst`.

## Source correspondence

Corresponds to `main_prox.tex` (`arXiv:2609.30237`):
- `\label{fun_conv_1}`, `\label{sol_prob_paso_1}`
- `\label{fun_nonconv_1}`, `\label{sol_prob_aux_w}`
- `\label{dro_quad_sep}`, `\label{alg_fb_1}`
- `\label{pen_max_dis}`, `\label{proj_inter_1}`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2609_30237

/-! ### Block Euclidean space and weighted squared $\ell_{2,\infty}$ objectives -/

section BlockSpaceDefs

/-- Product Euclidean space $\mathbb{R}^{nN}$ modeled as $N$ blocks in $\mathbb{R}^n$ equipped
with the $\ell_2$ block norm `‖x‖ ^ 2 = ∑ i, ‖x i‖ ^ 2`. -/
abbrev BlockSpace (N n : ℕ) := PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin n))

/-- Squared norm decomposition on `BlockSpace N n`: `‖x‖ ^ 2 = ∑ i, ‖x i‖ ^ 2`. -/
theorem blockSpace_norm_sq {N n : ℕ} (x : BlockSpace N n) :
    ‖x‖ ^ 2 = ∑ i : Fin N, ‖x i‖ ^ 2 := by
  simpa [Real.norm_eq_abs, sq_abs] using PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin N ↦
    EuclideanSpace ℝ (Fin n)) x

/-- Inner product decomposition on `BlockSpace N n`: `⟪x, y⟫ = ∑ i, ⟪x i, y i⟫`. -/
theorem blockSpace_inner {N n : ℕ} (x y : BlockSpace N n) :
    ⟪x, y⟫ = ∑ i : Fin N, ⟪x i, y i⟫ :=
  PiLp.inner_apply x y

/-- Weighted squared $\ell_{2,\infty}$ norm
$f(\mathbf{x}) = \max_{1 \le i \le N} \omega_i \|x_i\|^2$ on `BlockSpace N n`. -/
def weightedL2InftySq {N n : ℕ} [NeZero N] (ω : Fin N → ℝ) (x : BlockSpace N n) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty (fun i ↦ ω i * ‖x i‖ ^ 2)

/-- Definitional unfolding of `weightedL2InftySq`. -/
theorem weightedL2InftySq_def {N n : ℕ} [NeZero N] (ω : Fin N → ℝ) (x : BlockSpace N n) :
    weightedL2InftySq ω x =
      Finset.sup' Finset.univ Finset.univ_nonempty (fun i ↦ ω i * ‖x i‖ ^ 2) := rfl

/-- Each block term `ω i * ‖x i‖ ^ 2` is bounded above by `weightedL2InftySq ω x`. -/
theorem le_weightedL2InftySq {N n : ℕ} [NeZero N] (ω : Fin N → ℝ) (x : BlockSpace N n)
    (i : Fin N) : ω i * ‖x i‖ ^ 2 ≤ weightedL2InftySq ω x :=
  Finset.le_sup' (fun j ↦ ω j * ‖x j‖ ^ 2) (Finset.mem_univ i)

/-- `weightedL2InftySq ω x ≤ c` iff `ω i * ‖x i‖ ^ 2 ≤ c` for every block `i`. -/
theorem weightedL2InftySq_le_iff {N n : ℕ} [NeZero N] {ω : Fin N → ℝ} {x : BlockSpace N n}
    {c : ℝ} : weightedL2InftySq ω x ≤ c ↔ ∀ i : Fin N, ω i * ‖x i‖ ^ 2 ≤ c :=
  (Finset.sup'_le_iff Finset.univ_nonempty (fun i ↦ ω i * ‖x i‖ ^ 2)).trans (by simp)

/-- Continuity of `weightedL2InftySq ω`. -/
theorem continuous_weightedL2InftySq {N n : ℕ} [NeZero N] (ω : Fin N → ℝ) :
    Continuous (weightedL2InftySq ω (n := n)) := by
  classical
  have hfun : weightedL2InftySq ω (n := n) =
      Finset.univ.sup' Finset.univ_nonempty (fun i (x : BlockSpace N n) ↦ ω i * ‖x i‖ ^ 2) := by
    ext x; simp [weightedL2InftySq]
  rw [hfun]
  refine Finset.sup'_induction (p := fun g : BlockSpace N n → ℝ ↦ Continuous g)
    Finset.univ_nonempty (fun i (x : BlockSpace N n) ↦ ω i * ‖x i‖ ^ 2)
    (fun _ h₁ _ h₂ ↦ h₁.sup h₂) fun i _ ↦ ?_
  exact continuous_const.mul ((continuous_norm.comp (PiLp.continuous_apply 2 _ i)).pow 2)

/-- Convexity of `weightedL2InftySq ω` when all weights `ω i ≥ 0`. -/
theorem convexOn_weightedL2InftySq {N n : ℕ} [NeZero N] {ω : Fin N → ℝ}
    (hω : ∀ i, 0 ≤ ω i) : ConvexOn ℝ Set.univ (weightedL2InftySq ω (n := n)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [weightedL2InftySq_le_iff]
  intro i
  have hconv_norm : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) :=
    ConvexOn.pow (convexOn_norm convex_univ) (fun _ _ ↦ norm_nonneg _) 2
  have h1 := hconv_norm.2 (mem_univ (x i)) (mem_univ (y i)) ha hb hab
  simp only [smul_eq_mul] at h1 ⊢
  calc ω i * ‖a • x i + b • y i‖ ^ 2
      ≤ ω i * (a * ‖x i‖ ^ 2 + b * ‖y i‖ ^ 2) := mul_le_mul_of_nonneg_left h1 (hω i)
    _ = a * (ω i * ‖x i‖ ^ 2) + b * (ω i * ‖y i‖ ^ 2) := by ring
    _ ≤ a * weightedL2InftySq ω x + b * weightedL2InftySq ω y := by
        gcongr <;> exact le_weightedL2InftySq ω _ i

/-- Translated weighted squared $\ell_{2,\infty}$ function
$f(\mathbf{x}) = \max_i \omega_i \|x_i - b_i\|^2$. -/
def weightedL2InftySqShift {N n : ℕ} [NeZero N] (ω : Fin N → ℝ)
    (b x : BlockSpace N n) : ℝ :=
  weightedL2InftySq ω (x - b)

/-- Definitional unfolding of `weightedL2InftySqShift`. -/
theorem weightedL2InftySqShift_def {N n : ℕ} [NeZero N] (ω : Fin N → ℝ)
    (b x : BlockSpace N n) :
    weightedL2InftySqShift ω b x = weightedL2InftySq ω (x - b) := rfl

/-- Evaluation of `weightedL2InftySqShift`. -/
@[simp] theorem weightedL2InftySqShift_apply {N n : ℕ} [NeZero N] (ω : Fin N → ℝ)
    (b x : BlockSpace N n) :
    weightedL2InftySqShift ω b x = weightedL2InftySq ω (x - b) := rfl

/-- Negated weighted squared $\ell_{2,\infty}$ function
$f(\mathbf{x}) = \max_{1 \le i \le N} (-\omega_i \|x_i\|^2)$ on `BlockSpace N n`. -/
def negWeightedL2InftySq {N n : ℕ} [NeZero N] (ω : Fin N → ℝ) (x : BlockSpace N n) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty (fun i ↦ -(ω i * ‖x i‖ ^ 2))

/-- Definitional unfolding of `negWeightedL2InftySq`. -/
theorem negWeightedL2InftySq_def {N n : ℕ} [NeZero N] (ω : Fin N → ℝ) (x : BlockSpace N n) :
    negWeightedL2InftySq ω x =
      Finset.sup' Finset.univ Finset.univ_nonempty (fun i ↦ -(ω i * ‖x i‖ ^ 2)) := rfl

/-- Each negated block term `-(ω i * ‖x i‖ ^ 2)` is bounded above by `negWeightedL2InftySq ω x`. -/
theorem le_negWeightedL2InftySq {N n : ℕ} [NeZero N] (ω : Fin N → ℝ) (x : BlockSpace N n)
    (i : Fin N) : -(ω i * ‖x i‖ ^ 2) ≤ negWeightedL2InftySq ω x :=
  Finset.le_sup' (fun j ↦ -(ω j * ‖x j‖ ^ 2)) (Finset.mem_univ i)

/-- `negWeightedL2InftySq ω x ≤ c` iff `-(ω i * ‖x i‖ ^ 2) ≤ c` for every block `i`. -/
theorem negWeightedL2InftySq_le_iff {N n : ℕ} [NeZero N] {ω : Fin N → ℝ} {x : BlockSpace N n}
    {c : ℝ} : negWeightedL2InftySq ω x ≤ c ↔ ∀ i : Fin N, -(ω i * ‖x i‖ ^ 2) ≤ c :=
  (Finset.sup'_le_iff Finset.univ_nonempty (fun i ↦ -(ω i * ‖x i‖ ^ 2))).trans (by simp)

/-- Continuity of `negWeightedL2InftySq ω`. -/
theorem continuous_negWeightedL2InftySq {N n : ℕ} [NeZero N] (ω : Fin N → ℝ) :
    Continuous (negWeightedL2InftySq ω (n := n)) := by
  classical
  have hfun : negWeightedL2InftySq ω (n := n) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i (x : BlockSpace N n) ↦ -(ω i * ‖x i‖ ^ 2)) := by
    ext x; simp [negWeightedL2InftySq]
  rw [hfun]
  refine Finset.sup'_induction (p := fun g : BlockSpace N n → ℝ ↦ Continuous g)
    Finset.univ_nonempty (fun i (x : BlockSpace N n) ↦ -(ω i * ‖x i‖ ^ 2))
    (fun _ h₁ _ h₂ ↦ h₁.sup h₂) fun i _ ↦ ?_
  exact (continuous_const.mul ((continuous_norm.comp (PiLp.continuous_apply 2 _ i)).pow 2)).neg

/-- Translated negated weighted squared $\ell_{2,\infty}$ function
$g(\mathbf{x}) = \max_i (-\omega_i \|x_i - u_i\|^2)$. -/
def negWeightedL2InftySqShift {N n : ℕ} [NeZero N] (ω : Fin N → ℝ)
    (u x : BlockSpace N n) : ℝ :=
  negWeightedL2InftySq ω (x - u)

/-- Definitional unfolding of `negWeightedL2InftySqShift`. -/
theorem negWeightedL2InftySqShift_def {N n : ℕ} [NeZero N] (ω : Fin N → ℝ)
    (u x : BlockSpace N n) :
    negWeightedL2InftySqShift ω u x = negWeightedL2InftySq ω (x - u) := rfl

/-- Evaluation of `negWeightedL2InftySqShift`. -/
@[simp] theorem negWeightedL2InftySqShift_apply {N n : ℕ} [NeZero N] (ω : Fin N → ℝ)
    (u x : BlockSpace N n) :
    negWeightedL2InftySqShift ω u x = negWeightedL2InftySq ω (x - u) := rfl

end BlockSpaceDefs

/-! ### Convex auxiliary simplex problem and closed-form solution -/

section ConvexAuxDefs

/-- Auxiliary simplex objective $\ell(p) = \sum_{i=1}^N \frac{\alpha_i p_i}{1 + 2\lambda_i p_i}$
for the convex proximity operator. -/
def convexAuxObj {N : ℕ} (α lam : Fin N → ℝ) (p : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ i : Fin N, α i * p i / (1 + 2 * lam i * p i)

/-- Definitional unfolding of `convexAuxObj`. -/
theorem convexAuxObj_def {N : ℕ} (α lam : Fin N → ℝ) (p : EuclideanSpace ℝ (Fin N)) :
    convexAuxObj α lam p = ∑ i : Fin N, α i * p i / (1 + 2 * lam i * p i) := rfl

/-- Threshold predicate at index `i` for the convex simplex problem under permutation `σ`:
`(2 + ∑_{j ∉ I_i} 1 / lam j) * √(α (σ i)) > ∑_{j ∉ I_i} √(α j) / lam j`. -/
def convexThresholdPred {N : ℕ} (α lam : Fin N → ℝ) (σ : Equiv.Perm (Fin N))
    (i : Fin N) : Prop :=
  (2 + ∑ j : Fin N with (i : ℕ) ≤ (σ.symm j : ℕ), 1 / lam j) * Real.sqrt (α (σ i)) >
    ∑ j : Fin N with (i : ℕ) ≤ (σ.symm j : ℕ), Real.sqrt (α j) / lam j

/-- Active-set cutoff index $k \in \{0, \dots, N-1\}$ defined as the minimum index `i : Fin N`
satisfying `convexThresholdPred α lam σ i` (defaulting to `⟨N - 1, _⟩` if none exists). -/
def convexThresholdIdx {N : ℕ} [NeZero N] (α lam : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) : Fin N := by
  classical
  exact if h : (Finset.univ.filter (convexThresholdPred α lam σ)).Nonempty then
    (Finset.univ.filter (convexThresholdPred α lam σ)).min' h
  else
    ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one⟩

/-- Closed-form simplex solution $\overline{p} \in \Delta_N$ for the convex auxiliary problem
given permutation `σ` sorting `α` in nondecreasing order. -/
def convexSimplexSol {N : ℕ} [NeZero N] (α lam : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  let k := convexThresholdIdx α lam σ
  let denom := ∑ j : Fin N with (k : ℕ) ≤ (σ.symm j : ℕ), Real.sqrt (α j) / lam j
  let coeff := 2 + ∑ j : Fin N with (k : ℕ) ≤ (σ.symm j : ℕ), 1 / lam j
  WithLp.toLp 2 (fun i : Fin N ↦
    if (σ.symm i : ℕ) < (k : ℕ) then 0
    else (1 / (2 * lam i)) * (coeff * Real.sqrt (α i) / denom - 1))

end ConvexAuxDefs

/-! ### Weakly convex auxiliary simplex problem and closed-form solution -/

section WeaklyConvexAuxDefs

/-- Auxiliary simplex objective $\phi(p) = \sum_{i=1}^N \frac{\alpha_i p_i}{2\mu_i p_i - 1}$
for the weakly convex proximity operator. -/
def weaklyConvexAuxObj {N : ℕ} (α mu : Fin N → ℝ) (p : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ i : Fin N, α i * p i / (2 * mu i * p i - 1)

/-- Definitional unfolding of `weaklyConvexAuxObj`. -/
theorem weaklyConvexAuxObj_def {N : ℕ} (α mu : Fin N → ℝ) (p : EuclideanSpace ℝ (Fin N)) :
    weaklyConvexAuxObj α mu p = ∑ i : Fin N, α i * p i / (2 * mu i * p i - 1) := rfl

/-- Threshold predicate at index `i` for the weakly convex simplex problem under permutation `σ`:
`(∑_{j ∉ I_i} 1 / mu j - 2) * √(α (σ i)) < ∑_{j ∉ I_i} √(α j) / mu j`. -/
def weaklyConvexThresholdPred {N : ℕ} (α mu : Fin N → ℝ) (σ : Equiv.Perm (Fin N))
    (i : Fin N) : Prop :=
  ((∑ j : Fin N with (i : ℕ) ≤ (σ.symm j : ℕ), 1 / mu j) - 2) * Real.sqrt (α (σ i)) <
    ∑ j : Fin N with (i : ℕ) ≤ (σ.symm j : ℕ), Real.sqrt (α j) / mu j

/-- Active-set cutoff index $k \in \{0, \dots, N-1\}$ defined as the minimum index `i : Fin N`
satisfying `weaklyConvexThresholdPred α mu σ i` (defaulting to `⟨N - 1, _⟩` if none exists). -/
def weaklyConvexThresholdIdx {N : ℕ} [NeZero N] (α mu : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) : Fin N := by
  classical
  exact if h : (Finset.univ.filter (weaklyConvexThresholdPred α mu σ)).Nonempty then
    (Finset.univ.filter (weaklyConvexThresholdPred α mu σ)).min' h
  else
    ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one⟩

/-- Closed-form simplex solution $\overline{p} \in \Delta_N$ for the weakly convex auxiliary
problem given permutation `σ` sorting `α` in nonincreasing order. -/
def weaklyConvexSimplexSol {N : ℕ} [NeZero N] (α mu : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  let k := weaklyConvexThresholdIdx α mu σ
  let denom := ∑ j : Fin N with (k : ℕ) ≤ (σ.symm j : ℕ), Real.sqrt (α j) / mu j
  let coeff := (∑ j : Fin N with (k : ℕ) ≤ (σ.symm j : ℕ), 1 / mu j) - 2
  WithLp.toLp 2 (fun i : Fin N ↦
    if (σ.symm i : ℕ) < (k : ℕ) then 0
    else (1 / (2 * mu i)) * (1 - coeff * Real.sqrt (α i) / denom))

end WeaklyConvexAuxDefs

/-! ### Denoising and weighted max-min dispersion definitions -/

section ApplicationDefs

/-- Smooth quadratic regularization term $H(\mathbf{x}) = \lambda \sum_{j=1}^N \|L_j x^j\|^2$
in the multi-signal denoising problem. -/
def denoisingSmoothObj {N n m : ℕ} (lam : ℝ)
    (L : Fin N → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (x : BlockSpace N n) : ℝ :=
  lam * ∑ j : Fin N, ‖L j (x j)‖ ^ 2

/-- Definitional unfolding of `denoisingSmoothObj`. -/
theorem denoisingSmoothObj_def {N n m : ℕ} (lam : ℝ)
    (L : Fin N → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (x : BlockSpace N n) :
    denoisingSmoothObj lam L x = lam * ∑ j : Fin N, ‖L j (x j)‖ ^ 2 := rfl

/-- Gradient $\nabla H(\mathbf{x}) = 2\lambda (L_1^\top L_1 x^1, \dots, L_N^\top L_N x^N)$
of `denoisingSmoothObj`. -/
def denoisingGrad {N n m : ℕ} (lam : ℝ)
    (L : Fin N → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (x : BlockSpace N n) : BlockSpace N n :=
  WithLp.toLp 2 (fun j : Fin N ↦ (2 * lam) • (LinearMap.adjoint (L j) (L j (x j))))

/-- Definitional unfolding of `denoisingGrad`. -/
theorem denoisingGrad_def {N n m : ℕ} (lam : ℝ)
    (L : Fin N → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (x : BlockSpace N n) :
    denoisingGrad lam L x =
      WithLp.toLp 2 (fun j : Fin N ↦ (2 * lam) • (LinearMap.adjoint (L j) (L j (x j)))) := rfl

/-- Blockwise evaluation of `denoisingGrad`. -/
@[simp] theorem denoisingGrad_apply {N n m : ℕ} (lam : ℝ)
    (L : Fin N → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (x : BlockSpace N n) (j : Fin N) :
    denoisingGrad lam L x j = (2 * lam) • (LinearMap.adjoint (L j) (L j (x j))) := rfl

/-- Forward–backward iteration step for the multi-signal denoising problem with regularization
parameter `lamReg` and step size `gamma`: `y = x - gamma • denoisingGrad lamReg L x`, followed by
`b + prox_{gamma * g}(y - b)`. -/
def denoisingFBStepReg {N n m : ℕ} [NeZero N] (lamReg : ℝ) (gamma : ℝ≥0)
    (L : Fin N → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (ω : Fin N → ℝ) (b x : BlockSpace N n) : BlockSpace N n :=
  let y := x - (gamma : ℝ) • denoisingGrad lamReg L x
  b + TauCeti.proximalMap (fun z : BlockSpace N n ↦ (weightedL2InftySq ω z : EReal)) gamma (y - b)

/-- Definitional unfolding of `denoisingFBStepReg`. -/
theorem denoisingFBStepReg_def {N n m : ℕ} [NeZero N] (lamReg : ℝ) (gamma : ℝ≥0)
    (L : Fin N → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (ω : Fin N → ℝ) (b x : BlockSpace N n) :
    denoisingFBStepReg lamReg gamma L ω b x =
      b + TauCeti.proximalMap (fun z : BlockSpace N n ↦ (weightedL2InftySq ω z : EReal)) gamma
        ((x - (gamma : ℝ) • denoisingGrad lamReg L x) - b) := rfl

/-- Forward–backward iterate sequence `x^n` starting from `x₀` with regularization weight
`lamReg` and step size `gamma`. -/
def denoisingFBIterReg {N n m : ℕ} [NeZero N] (lamReg : ℝ) (gamma : ℝ≥0)
    (L : Fin N → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (ω : Fin N → ℝ) (b x₀ : BlockSpace N n) : ℕ → BlockSpace N n
  | 0 => x₀
  | k + 1 => denoisingFBStepReg lamReg gamma L ω b (denoisingFBIterReg lamReg gamma L ω b x₀ k)

/-- Initial iterate of `denoisingFBIterReg`. -/
@[simp] theorem denoisingFBIterReg_zero {N n m : ℕ} [NeZero N] (lamReg : ℝ) (gamma : ℝ≥0)
    (L : Fin N → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (ω : Fin N → ℝ) (b x₀ : BlockSpace N n) :
    denoisingFBIterReg lamReg gamma L ω b x₀ 0 = x₀ := rfl

/-- Recurrence step of `denoisingFBIterReg`. -/
@[simp] theorem denoisingFBIterReg_succ {N n m : ℕ} [NeZero N] (lamReg : ℝ) (gamma : ℝ≥0)
    (L : Fin N → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (ω : Fin N → ℝ) (b x₀ : BlockSpace N n) (k : ℕ) :
    denoisingFBIterReg lamReg gamma L ω b x₀ (k + 1) =
      denoisingFBStepReg lamReg gamma L ω b (denoisingFBIterReg lamReg gamma L ω b x₀ k) := rfl

/-- Forward–backward iteration step for the multi-signal denoising problem when the step size
equals the regularization parameter `lam`: `denoisingFBStepReg (lam : ℝ) lam`. -/
def denoisingFBStep {N n m : ℕ} [NeZero N] (lam : ℝ≥0)
    (L : Fin N → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (ω : Fin N → ℝ) (b x : BlockSpace N n) : BlockSpace N n :=
  denoisingFBStepReg (lam : ℝ) lam L ω b x

/-- Definitional unfolding of `denoisingFBStep`. -/
theorem denoisingFBStep_def {N n m : ℕ} [NeZero N] (lam : ℝ≥0)
    (L : Fin N → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (ω : Fin N → ℝ) (b x : BlockSpace N n) :
    denoisingFBStep lam L ω b x = denoisingFBStepReg (lam : ℝ) lam L ω b x := rfl

/-- Forward–backward iterate sequence `x^n` starting from `x^0` with shared parameter `lam`. -/
def denoisingFBIter {N n m : ℕ} [NeZero N] (lam : ℝ≥0)
    (L : Fin N → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (ω : Fin N → ℝ) (b x₀ : BlockSpace N n) : ℕ → BlockSpace N n
  | 0 => x₀
  | k + 1 => denoisingFBStep lam L ω b (denoisingFBIter lam L ω b x₀ k)

/-- Initial iterate of `denoisingFBIter`. -/
@[simp] theorem denoisingFBIter_zero {N n m : ℕ} [NeZero N] (lam : ℝ≥0)
    (L : Fin N → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (ω : Fin N → ℝ) (b x₀ : BlockSpace N n) :
    denoisingFBIter lam L ω b x₀ 0 = x₀ := rfl

/-- Recurrence step of `denoisingFBIter`. -/
@[simp] theorem denoisingFBIter_succ {N n m : ℕ} [NeZero N] (lam : ℝ≥0)
    (L : Fin N → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (ω : Fin N → ℝ) (b x₀ : BlockSpace N n) (k : ℕ) :
    denoisingFBIter lam L ω b x₀ (k + 1) =
      denoisingFBStep lam L ω b (denoisingFBIter lam L ω b x₀ k) := rfl

/-- Diagonal subspace $\mathcal{D} = \{\mathbf{x} \in \mathbb{R}^{nN} : x_1 = \cdots = x_N\}$
in `BlockSpace N n`. -/
def diagonalSubspace (N n : ℕ) : Submodule ℝ (BlockSpace N n) where
  carrier := {x | ∀ i j : Fin N, x i = x j}
  add_mem' hx hy i j := by simp [hx i j, hy i j]
  zero_mem' _ _ := rfl
  smul_mem' c _ hx i j := by simp [hx i j]

/-- Membership characterization for `diagonalSubspace`. -/
@[simp] theorem mem_diagonalSubspace_iff {N n : ℕ} {x : BlockSpace N n} :
    x ∈ diagonalSubspace N n ↔ ∀ i j : Fin N, x i = x j := Iff.rfl

/-- Closed-form orthogonal projection onto the diagonal subspace $\mathcal{D}$:
$P_{\mathcal{D}}(\mathbf{x}) = \left(\frac{1}{N}\sum_{i=1}^N x_i\right)_{j=1}^N$. -/
def projDiagonal (N n : ℕ) (x : BlockSpace N n) : BlockSpace N n :=
  WithLp.toLp 2 (fun _ : Fin N ↦ ((N : ℝ)⁻¹) • ∑ i : Fin N, x i)

/-- Definitional unfolding of `projDiagonal`. -/
theorem projDiagonal_def (N n : ℕ) (x : BlockSpace N n) :
    projDiagonal N n x = WithLp.toLp 2 (fun _ : Fin N ↦ ((N : ℝ)⁻¹) • ∑ i : Fin N, x i) := rfl

/-- Blockwise evaluation of `projDiagonal`. -/
@[simp] theorem projDiagonal_apply (N n : ℕ) (x : BlockSpace N n) (j : Fin N) :
    projDiagonal N n x j = ((N : ℝ)⁻¹) • ∑ i : Fin N, x i := rfl

/-- `projDiagonal N n x` always lies in `diagonalSubspace N n`. -/
theorem projDiagonal_mem_diagonalSubspace (N n : ℕ) (x : BlockSpace N n) :
    projDiagonal N n x ∈ diagonalSubspace N n := fun _ _ ↦ rfl

/-- Quadratic distance penalty $P(x) = \frac{1}{2} d^2(x, S)$
for a set $S \subseteq \mathbb{R}^n$. -/
def dispersionPenaltyObj {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * Metric.infDist x S ^ 2

/-- Definitional unfolding of `dispersionPenaltyObj`. -/
theorem dispersionPenaltyObj_def {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    dispersionPenaltyObj S x = (1 / 2 : ℝ) * Metric.infDist x S ^ 2 := rfl

/-- Smooth first-block penalty $H(\mathbf{x}) = \frac{\lambda}{2} d^2(x_1, S)$ in the
product-space reformulation of weighted max-min dispersion. -/
def dispersionSmoothObj {N n : ℕ} [NeZero N] (lam : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (x : BlockSpace N n) : ℝ :=
  lam * dispersionPenaltyObj S (x 0)

/-- Definitional unfolding of `dispersionSmoothObj`. -/
theorem dispersionSmoothObj_def {N n : ℕ} [NeZero N] (lam : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (x : BlockSpace N n) :
    dispersionSmoothObj lam S x = lam * dispersionPenaltyObj S (x 0) := rfl

/-- Gradient $\nabla H(\mathbf{x}) = (\lambda(x_1 - P_S(x_1)), 0, \dots, 0)$ of
`dispersionSmoothObj`. -/
def dispersionGrad {N n : ℕ} [NeZero N] (lam : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (x : BlockSpace N n) : BlockSpace N n :=
  WithLp.toLp 2 (fun j : Fin N ↦
    if j = 0 then lam • (x 0 - Optimization.metricProj S (x 0)) else 0)

/-- Definitional unfolding of `dispersionGrad`. -/
theorem dispersionGrad_def {N n : ℕ} [NeZero N] (lam : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (x : BlockSpace N n) :
    dispersionGrad lam S x =
      WithLp.toLp 2 (fun j : Fin N ↦
        if j = 0 then lam • (x 0 - Optimization.metricProj S (x 0)) else 0) := rfl

/-- Blockwise evaluation of `dispersionGrad`. -/
@[simp] theorem dispersionGrad_apply {N n : ℕ} [NeZero N] (lam : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (x : BlockSpace N n) (j : Fin N) :
    dispersionGrad lam S x j =
      if j = 0 then lam • (x 0 - Optimization.metricProj S (x 0)) else 0 := rfl

/-- Variable-smoothing surrogate objective
$F_k(\mathbf{x}) = H(\mathbf{x}) + e_{\mu_k} g(\mathbf{x})$ at step $k \ge 1$ with
$\mu_k = C k^{-\alpha}$. -/
def dispersionSmoothingObj {N n : ℕ} [NeZero N] (lam C alpha : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (ω : Fin N → ℝ) (u x : BlockSpace N n)
    (k : ℕ) : ℝ :=
  let muk := Real.toNNReal (C * (k : ℝ) ^ (-alpha))
  dispersionSmoothObj lam S x +
    TauCeti.moreauEnvelope
      (fun z : BlockSpace N n ↦ (negWeightedL2InftySqShift ω u z : EReal)) muk x

/-- Definitional unfolding of `dispersionSmoothingObj`. -/
theorem dispersionSmoothingObj_def {N n : ℕ} [NeZero N] (lam C alpha : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (ω : Fin N → ℝ) (u x : BlockSpace N n)
    (k : ℕ) :
    dispersionSmoothingObj lam C alpha S ω u x k =
      dispersionSmoothObj lam S x +
        TauCeti.moreauEnvelope
          (fun z : BlockSpace N n ↦ (negWeightedL2InftySqShift ω u z : EReal))
          (Real.toNNReal (C * (k : ℝ) ^ (-alpha))) x := rfl

/-- Single step of the projected variable-smoothing algorithm for weighted max-min dispersion
at iteration index `k ≥ 1`. -/
def dispersionVSStep {N n : ℕ} [NeZero N] (lam C alpha : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (ω : Fin N → ℝ) (u x : BlockSpace N n)
    (k : ℕ) : BlockSpace N n :=
  let muk_real := C * (k : ℝ) ^ (-alpha)
  let muk := Real.toNNReal muk_real
  let zk := dispersionGrad lam S x
  let pk := TauCeti.proximalMap
    (fun z : BlockSpace N n ↦ (negWeightedL2InftySqShift ω u z : EReal)) muk x
  projDiagonal N n ((1 / (1 + lam * muk_real)) • (muk_real • (lam • x - zk) + pk))

/-- Definitional unfolding of `dispersionVSStep`. -/
theorem dispersionVSStep_def {N n : ℕ} [NeZero N] (lam C alpha : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (ω : Fin N → ℝ) (u x : BlockSpace N n)
    (k : ℕ) :
    dispersionVSStep lam C alpha S ω u x k =
      let muk_real := C * (k : ℝ) ^ (-alpha)
      projDiagonal N n ((1 / (1 + lam * muk_real)) •
        (muk_real • (lam • x - dispersionGrad lam S x) +
          TauCeti.proximalMap
            (fun z : BlockSpace N n ↦ (negWeightedL2InftySqShift ω u z : EReal))
            (Real.toNNReal muk_real) x)) := rfl

/-- Projected variable-smoothing iterate sequence `x^k` (`k ≥ 1`, with `x^0 = x^1 = x₁`). -/
def dispersionVSIter {N n : ℕ} [NeZero N] (lam C alpha : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (ω : Fin N → ℝ) (u x₁ : BlockSpace N n) :
    ℕ → BlockSpace N n
  | 0 => x₁
  | 1 => x₁
  | k + 1 => dispersionVSStep lam C alpha S ω u (dispersionVSIter lam C alpha S ω u x₁ k) k

/-- Step `0` of `dispersionVSIter`. -/
@[simp] theorem dispersionVSIter_zero {N n : ℕ} [NeZero N] (lam C alpha : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (ω : Fin N → ℝ) (u x₁ : BlockSpace N n) :
    dispersionVSIter lam C alpha S ω u x₁ 0 = x₁ := rfl

/-- Step `1` of `dispersionVSIter`. -/
@[simp] theorem dispersionVSIter_one {N n : ℕ} [NeZero N] (lam C alpha : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (ω : Fin N → ℝ) (u x₁ : BlockSpace N n) :
    dispersionVSIter lam C alpha S ω u x₁ 1 = x₁ := rfl

/-- Recurrence step `k + 1` of `dispersionVSIter` for `1 ≤ k`. -/
@[simp] theorem dispersionVSIter_succ {N n : ℕ} [NeZero N] (lam C alpha : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (ω : Fin N → ℝ) (u x₁ : BlockSpace N n) {k : ℕ}
    (hk : 1 ≤ k) :
    dispersionVSIter lam C alpha S ω u x₁ (k + 1) =
      dispersionVSStep lam C alpha S ω u (dispersionVSIter lam C alpha S ω u x₁ k) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  rfl

/-- Convergence rate prefactor $\widetilde{C}_{N_0}$ in the projected variable-smoothing theorem. -/
def dispersionRateConst (lam C alpha FStar ell F_N0 : ℝ) (N₀ : ℕ) : ℝ :=
  let mu_N0 := C * (N₀ : ℝ) ^ (-alpha)
  (Real.sqrt 2 * Real.sqrt (lam + C⁻¹)) /
      Real.sqrt ((1 + 1 / (N₀ : ℝ)) ^ (1 - alpha) - 1) *
    Real.sqrt (F_N0 - FStar + mu_N0 * ell ^ 2)

/-- Definitional unfolding of `dispersionRateConst`. -/
theorem dispersionRateConst_def (lam C alpha FStar ell F_N0 : ℝ) (N₀ : ℕ) :
    dispersionRateConst lam C alpha FStar ell F_N0 N₀ =
      (Real.sqrt 2 * Real.sqrt (lam + C⁻¹)) /
          Real.sqrt ((1 + 1 / (N₀ : ℝ)) ^ (1 - alpha) - 1) *
        Real.sqrt (F_N0 - FStar + C * (N₀ : ℝ) ^ (-alpha) * ell ^ 2) := rfl

end ApplicationDefs

end Papers.arxiv_2609_30237
