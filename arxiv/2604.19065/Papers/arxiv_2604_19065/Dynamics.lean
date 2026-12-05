module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Siddharth Chandak, Ramanan Tamizholi, and Nicholas Bambos, "Last-Iterate Guarantees for Learning in
Co-coercive Games", arXiv:2604.19065 (v1), https://arxiv.org/abs/2604.19065v1. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
public import Papers.arxiv_2604_19065.Games
public import Papers.arxiv_2604_19065.Stepsize

import PaperLib.Analysis.FormalizedPaper.FejerMonotone

/-!
# Stochastic Gradient Dynamics and Affine-Variance Martingale Noise Model (Sections III & V)

This module formalizes the stochastic gradient learning dynamics, the affine-variance martingale
difference noise model, the averaged noise and modified iterate sequences, and the one-step
Robbins–Siegmund conditional and unconditional inequalities (Lemma 1) from Section III
(`\label{sec:SGD_noise}`, lines 275–288), Section V (`\label{sec:outline}`, lines 327–373), and
Appendix B (`\label{app:proof_outline}`, lines 542–630 and 695–785) of Chandak, Tamizholi, and
Bambos, *Last-Iterate Guarantees for Learning in Co-coercive Games* (arXiv:2604.19065v1):

1. **Stochastic gradient recursion, averaged noise, and modified iterates** (Section III
   `\label{SGD-iter}`, lines 278–285; Section V `\label{SGD-iter-vector}`, lines 330–333 and 372;
   Appendix B, lines 545–595 and 702–785): `sgdIter`, `noisyGrad`, `sgdIter_player_apply`,
   `avgNoise`, `avgNoise_eq_sum_prod`, `modIter`, `resPerturb`, `modIter_succ`, and pathwise
   estimates `norm_v_sgdIter_sq_le`, `norm_v_modIter_sq_le`, `norm_resPerturb_le`,
   `norm_resPerturb_sq_le`, `norm_sgdIter_succ_sub_sq_le`, `norm_v_modIter_succ_sq_le`.
2. **Martingale difference noise model (Assumption 2)** (`\label{assu:martingale}`,
   lines 283–286): `IsMartingaleNoiseModel`, noiseless witness `isMartingaleNoiseModel_zero`,
   strong adaptedness and $L^2(\mu)$ integrability of all iterate and noise sequences, and
   conditional orthogonality identities `condExp_inner_sgdIter_sub_M_ae_eq_zero`,
   `condExp_inner_v_sgdIter_sub_M_ae_eq_zero`, and `condExp_inner_avgNoise_M_ae_eq_zero`.
3. **One-step Robbins–Siegmund inequalities (Lemma 1)** (`\label{lemma:intermediate}`,
   lines 335–341 and 543–616): `condExp_norm_sgdIter_succ_sub_sq_le`,
   `exists_mem_nashEqSet_condExp_norm_sgdIter_succ_sub_sq_le`,
   `isAlmostSupermartingale_norm_sgdIter_sub_sq`, and `integral_norm_sgdIter_succ_sub_sq_le`.

## Main declarations

- `Papers.arxiv_2604_19065.sgdIter`, `Papers.arxiv_2604_19065.noisyGrad`,
  `Papers.arxiv_2604_19065.sgdIter_player_apply`
- `Papers.arxiv_2604_19065.avgNoise`, `Papers.arxiv_2604_19065.avgNoise_eq_sum_prod`
- `Papers.arxiv_2604_19065.modIter`, `Papers.arxiv_2604_19065.resPerturb`,
  `Papers.arxiv_2604_19065.modIter_succ`
- `Papers.arxiv_2604_19065.norm_sq_le_two_mul_norm_sub_sq_add`,
  `Papers.arxiv_2604_19065.norm_v_sgdIter_sq_le`,
  `Papers.arxiv_2604_19065.norm_v_modIter_sq_le`,
  `Papers.arxiv_2604_19065.norm_resPerturb_le`,
  `Papers.arxiv_2604_19065.norm_resPerturb_sq_le`,
  `Papers.arxiv_2604_19065.norm_sgdIter_succ_sub_sq_le`,
  `Papers.arxiv_2604_19065.norm_v_modIter_succ_sq_le`
- `Papers.arxiv_2604_19065.IsMartingaleNoiseModel`,
  `Papers.arxiv_2604_19065.isMartingaleNoiseModel_zero`,
  `Papers.arxiv_2604_19065.stronglyMeasurable_sgdIter`,
  `Papers.arxiv_2604_19065.stronglyMeasurable_avgNoise`,
  `Papers.arxiv_2604_19065.stronglyMeasurable_modIter`,
  `Papers.arxiv_2604_19065.memLp_sgdIter`, `Papers.arxiv_2604_19065.memLp_v_sgdIter`,
  `Papers.arxiv_2604_19065.memLp_avgNoise`, `Papers.arxiv_2604_19065.memLp_modIter`,
  `Papers.arxiv_2604_19065.memLp_v_modIter`
- `Papers.arxiv_2604_19065.condExp_inner_sgdIter_sub_M_ae_eq_zero`,
  `Papers.arxiv_2604_19065.condExp_inner_v_sgdIter_sub_M_ae_eq_zero`,
  `Papers.arxiv_2604_19065.condExp_inner_avgNoise_M_ae_eq_zero`
- `Papers.arxiv_2604_19065.condExp_norm_sgdIter_succ_sub_sq_le`,
  `Papers.arxiv_2604_19065.exists_mem_nashEqSet_condExp_norm_sgdIter_succ_sub_sq_le`,
  `Papers.arxiv_2604_19065.isAlmostSupermartingale_norm_sgdIter_sub_sq`,
  `Papers.arxiv_2604_19065.integral_norm_sgdIter_succ_sub_sq_le`

## Source correspondence

- Section III (`\label{sec:SGD_noise}`, lines 275–288): `\label{SGD-iter}` (`sgdIter`,
  `noisyGrad`, `sgdIter_player_apply`) and Assumption 2 `\label{assu:martingale}`
  (`IsMartingaleNoiseModel`, `isMartingaleNoiseModel_zero`).
- Section V (`\label{sec:outline}`, lines 327–373) & Appendix B (`\label{app:proof_outline}`,
  lines 542–630 and 695–785): `\label{SGD-iter-vector}` (`sgdIter`), Lemma 1
  `\label{lemma:intermediate}` (`condExp_norm_sgdIter_succ_sub_sq_le`,
  `isAlmostSupermartingale_norm_sgdIter_sub_sq`, `integral_norm_sgdIter_succ_sub_sq_le`),
  `\label{eq:e_bound}` (`norm_resPerturb_sq_le`), and `\label{eqn-v-split1}`
  (`norm_v_modIter_succ_sq_le`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_19065

open Filter Finset MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

/-! ### 1. SGD Update Rule, Averaged Noise, Modified Iterates, and Pathwise Estimates -/

section PathwiseDynamics

/-- Vector stochastic gradient ascent recursion
$\mathbf{x}_{t+1} = \mathbf{x}_t + \beta_t (\mathbf{v}(\mathbf{x}_t) + \mathbf{M}_{t+1})$
(`\label{SGD-iter-vector}`, Section V, line 332). In $0$-indexed notation, `M t` represents the
martingale difference noise $\mathbf{M}_{t+1}$ observed at step $t$. -/
def sgdIter {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (v : E → E) (β : ℕ → ℝ) (x₀ : Ω → E) (M : ℕ → Ω → E) : ℕ → Ω → E
  | 0, ω => x₀ ω
  | t + 1, ω => sgdIter v β x₀ M t ω + β t • (v (sgdIter v β x₀ M t ω) + M t ω)

/-- Definitional characterization of `sgdIter` via `Nat.rec`. -/
theorem sgdIter_def {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (v : E → E) (β : ℕ → ℝ) (x₀ : Ω → E) (M : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    sgdIter v β x₀ M t ω = Nat.rec (x₀ ω) (fun k xk ↦ xk + β k • (v xk + M k ω)) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [sgdIter, ih]

/-- At $t = 0$, `sgdIter` equals the initial profile `x₀`. -/
@[simp, grind =]
theorem sgdIter_zero {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (v : E → E) (β : ℕ → ℝ) (x₀ : Ω → E) (M : ℕ → Ω → E) (ω : Ω) :
    sgdIter v β x₀ M 0 ω = x₀ ω := rfl

/-- One-step recursion for `sgdIter` (`\label{SGD-iter-vector}`, line 332). -/
@[simp, grind =]
theorem sgdIter_succ {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (v : E → E) (β : ℕ → ℝ) (x₀ : Ω → E) (M : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    sgdIter v β x₀ M (t + 1) ω =
      sgdIter v β x₀ M t ω + β t • (v (sgdIter v β x₀ M t ω) + M t ω) := rfl

/-- The noisy gradient observation $\hat{\mathbf{v}}_t = \mathbf{v}(\mathbf{x}_t) +
\mathbf{M}_{t+1}$ at step $t$ (Assumption 2 `\label{assu:martingale}`, Section III, line 284). -/
def noisyGrad {Ω E : Type*} [Add E] (v : E → E) (x M : ℕ → Ω → E) (t : ℕ) (ω : Ω) : E :=
  v (x t ω) + M t ω

/-- Definitional equality for `noisyGrad`. -/
theorem noisyGrad_def {Ω E : Type*} [Add E] (v : E → E) (x M : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    noisyGrad v x M t ω = v (x t ω) + M t ω := rfl

/-- Evaluation of `noisyGrad`. -/
@[simp, grind =]
theorem noisyGrad_apply {Ω E : Type*} [Add E] (v : E → E) (x M : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    noisyGrad v x M t ω = v (x t ω) + M t ω := rfl

/-- `sgdIter` expressed in terms of `noisyGrad`. -/
theorem sgdIter_succ_eq_add_smul_noisyGrad {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (v : E → E) (β : ℕ → ℝ) (x₀ : Ω → E) (M : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    sgdIter v β x₀ M (t + 1) ω =
      sgdIter v β x₀ M t ω + β t • noisyGrad v (sgdIter v β x₀ M) M t ω := rfl

/-- Player-level coordinate update rule $x_{n,t+1} = x_{n,t} + \beta_t \hat{v}_{n,t}$ with
$\hat{v}_{n,t} = v_n(\mathbf{x}_t) + M_{n,t+1}$ on `ProfileSpace N d` (`\label{SGD-iter}`,
Section III, line 280). -/
theorem sgdIter_player_apply {Ω : Type*} {N d : ℕ}
    (u : Fin N → ProfileSpace N d → ℝ) (β : ℕ → ℝ)
    (x₀ : Ω → ProfileSpace N d) (M : ℕ → Ω → ProfileSpace N d) (t : ℕ) (ω : Ω) (n : Fin N) :
    sgdIter (gameGrad u) β x₀ M (t + 1) ω n =
      sgdIter (gameGrad u) β x₀ M t ω n +
        β t • (playerGrad u n (sgdIter (gameGrad u) β x₀ M t ω) + M t ω n) := by
  simp [sgdIter_succ, gameGrad_apply]

/-- The averaged noise sequence $\mathbf{U}_t$ defined recursively by $\mathbf{U}_0 = 0$ and
$\mathbf{U}_{t+1} = (1 - \beta_t) \mathbf{U}_t + \beta_t \mathbf{M}_{t+1}$ (Section V,
line 372). -/
def avgNoise {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (β : ℕ → ℝ) (M : ℕ → Ω → E) : ℕ → Ω → E
  | 0, _ => 0
  | t + 1, ω => (1 - β t) • avgNoise β M t ω + β t • M t ω

/-- Definitional characterization of `avgNoise` via `Nat.rec`. -/
theorem avgNoise_def {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (β : ℕ → ℝ) (M : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    avgNoise β M t ω = Nat.rec 0 (fun k uk ↦ (1 - β k) • uk + β k • M k ω) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [avgNoise, ih]

/-- At $t = 0$, the averaged noise `avgNoise` is $0$. -/
@[simp, grind =]
theorem avgNoise_zero {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (β : ℕ → ℝ) (M : ℕ → Ω → E) (ω : Ω) : avgNoise β M 0 ω = 0 := rfl

/-- One-step recursion for `avgNoise` (Section V, line 372). -/
@[simp, grind =]
theorem avgNoise_succ {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (β : ℕ → ℝ) (M : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    avgNoise β M (t + 1) ω = (1 - β t) • avgNoise β M t ω + β t • M t ω := rfl

/-- Closed-form sum-of-products expansion
$\mathbf{U}_t = \sum_{i=0}^{t-1} \beta_i \bigl(\prod_{j=i+1}^{t-1} (1 - \beta_j)\bigr)
\mathbf{M}_{i+1}$ for `avgNoise` (Appendix B-D, line 703). -/
theorem avgNoise_eq_sum_prod {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (β : ℕ → ℝ) (M : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    avgNoise β M t ω =
      ∑ i ∈ Finset.range t, (β i * ∏ j ∈ Finset.Ico (i + 1) t, (1 - β j)) • M i ω := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [avgNoise_succ, ih, Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty,
      mul_one, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hit : i + 1 ≤ t := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    rw [smul_smul, Finset.prod_Ico_succ_top hit]
    ring_nf

/-- The modified iterate $\mathbf{z}_t = \mathbf{x}_t - \mathbf{U}_t$ obtained by subtracting the
averaged noise $\mathbf{U}_t$ from the SGD iterate $\mathbf{x}_t$ (Section V, line 372). -/
def modIter {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : E → E) (β : ℕ → ℝ) (x₀ : Ω → E) (M : ℕ → Ω → E) (t : ℕ) (ω : Ω) : E :=
  sgdIter v β x₀ M t ω - avgNoise β M t ω

/-- Definitional equality for `modIter`. -/
theorem modIter_def {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : E → E) (β : ℕ → ℝ) (x₀ : Ω → E) (M : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    modIter v β x₀ M t ω = sgdIter v β x₀ M t ω - avgNoise β M t ω := rfl

/-- At $t = 0$, the modified iterate `modIter` coincides with `x₀`. -/
@[simp, grind =]
theorem modIter_zero {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : E → E) (β : ℕ → ℝ) (x₀ : Ω → E) (M : ℕ → Ω → E) (ω : Ω) :
    modIter v β x₀ M 0 ω = x₀ ω := by simp [modIter]

/-- The difference $\mathbf{x}_t - \mathbf{z}_t$ between the SGD iterate and the modified iterate
is identically the averaged noise $\mathbf{U}_t$ (Section V, line 372). -/
@[simp, grind =]
theorem sgdIter_sub_modIter {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : E → E) (β : ℕ → ℝ) (x₀ : Ω → E) (M : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    sgdIter v β x₀ M t ω - modIter v β x₀ M t ω = avgNoise β M t ω := sub_sub_cancel _ _

/-- The difference $\mathbf{z}_t - \mathbf{x}_t$ equals $-\mathbf{U}_t$. -/
@[simp, grind =]
theorem modIter_sub_sgdIter {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : E → E) (β : ℕ → ℝ) (x₀ : Ω → E) (M : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    modIter v β x₀ M t ω - sgdIter v β x₀ M t ω = -avgNoise β M t ω :=
  sub_right_comm _ _ _ |>.trans (by simp)

/-- Pathwise norm identity $\|\mathbf{x}_t - \mathbf{z}_t\| = \|\mathbf{U}_t\|$. -/
theorem norm_sgdIter_sub_modIter {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (v : E → E) (β : ℕ → ℝ) (x₀ : Ω → E) (M : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    ‖sgdIter v β x₀ M t ω - modIter v β x₀ M t ω‖ = ‖avgNoise β M t ω‖ := by
  rw [sgdIter_sub_modIter]

/-- Pathwise squared-norm identity $\|\mathbf{x}_t - \mathbf{z}_t\|^2 = \|\mathbf{U}_t\|^2$
(Lemma 4(a), line 377). -/
theorem norm_sgdIter_sub_modIter_sq {Ω E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (v : E → E) (β : ℕ → ℝ) (x₀ : Ω → E) (M : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    ‖sgdIter v β x₀ M t ω - modIter v β x₀ M t ω‖ ^ 2 = ‖avgNoise β M t ω‖ ^ 2 := by
  rw [sgdIter_sub_modIter]

/-- The residual perturbation
$\mathbf{e}_t = \mathbf{v}(\mathbf{x}_t) - \mathbf{v}(\mathbf{z}_t) + \mathbf{U}_t$
in the modified iterate update (Appendix B-D, line 752). -/
def resPerturb {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : E → E) (β : ℕ → ℝ) (x₀ : Ω → E) (M : ℕ → Ω → E) (t : ℕ) (ω : Ω) : E :=
  v (sgdIter v β x₀ M t ω) - v (modIter v β x₀ M t ω) + avgNoise β M t ω

/-- Definitional equality for `resPerturb`. -/
theorem resPerturb_def {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : E → E) (β : ℕ → ℝ) (x₀ : Ω → E) (M : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    resPerturb v β x₀ M t ω =
      v (sgdIter v β x₀ M t ω) - v (modIter v β x₀ M t ω) + avgNoise β M t ω := rfl

/-- Perturbed deterministic-form recursion
$\mathbf{z}_{t+1} = \mathbf{z}_t + \beta_t (\mathbf{v}(\mathbf{z}_t) + \mathbf{e}_t)$
for the modified iterate `modIter` (Appendix B-D, lines 747–751). -/
theorem modIter_succ {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : E → E) (β : ℕ → ℝ) (x₀ : Ω → E) (M : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    modIter v β x₀ M (t + 1) ω =
      modIter v β x₀ M t ω + β t • (v (modIter v β x₀ M t ω) + resPerturb v β x₀ M t ω) := by
  dsimp only [modIter, resPerturb]
  rw [sgdIter_succ, avgNoise_succ]
  module

private lemma norm_add_sq_le_two_mul_add_two_mul {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h1 : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  linarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- Elementary bound $\|x\|^2 \le 2\|x - y\|^2 + 2\|y\|^2$ in a normed space
(Appendix B-A, lines 610–614, and Appendix B-D, line 699). -/
theorem norm_sq_le_two_mul_norm_sub_sq_add {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  simpa only [sub_add_cancel] using norm_add_sq_le_two_mul_add_two_mul (x - y) y

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Under `IsCocoerciveGameOp lam v`, $\|\mathbf{v}(\mathbf{x}_t)\|^2 \le
2\|\mathbf{v}(\mathbf{z}_t)\|^2 + \frac{2}{\lambda^2}\|\mathbf{U}_t\|^2$
(Appendix A-C, lines 497–508). -/
theorem norm_v_sgdIter_sq_le {lam : ℝ} {v : E → E} (hv : IsCocoerciveGameOp lam v)
    (β : ℕ → ℝ) (x₀ : Ω → E) (M : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    ‖v (sgdIter v β x₀ M t ω)‖ ^ 2 ≤
      2 * ‖v (modIter v β x₀ M t ω)‖ ^ 2 + (2 / lam ^ 2) * ‖avgNoise β M t ω‖ ^ 2 := by
  set x := sgdIter v β x₀ M t ω
  set z := modIter v β x₀ M t ω
  set u := avgNoise β M t ω
  have hlip : ‖v x - v z‖ ≤ (1 / lam) * ‖u‖ := by
    simpa only [x, z, u, sgdIter_sub_modIter] using hv.norm_sub_le x z
  have h2lip_sq : 2 * ‖v x - v z‖ ^ 2 ≤ (2 / lam ^ 2) * ‖u‖ ^ 2 := by
    calc 2 * ‖v x - v z‖ ^ 2 ≤ 2 * ((1 / lam) * ‖u‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hlip 2) zero_le_two
      _ = (2 / lam ^ 2) * ‖u‖ ^ 2 := by ring
  have hsplit : ‖v x‖ ^ 2 ≤ 2 * ‖v z‖ ^ 2 + 2 * ‖v x - v z‖ ^ 2 := by
    have h := norm_add_sq_le_two_mul_add_two_mul (v z) (v x - v z)
    rwa [add_sub_cancel] at h
  linarith

/-- Under `IsCocoerciveGameOp lam v`, $\|\mathbf{v}(\mathbf{z}_t)\|^2 \le
2\|\mathbf{v}(\mathbf{x}_t)\|^2 + \frac{2}{\lambda^2}\|\mathbf{U}_t\|^2$
(Appendix B-D, lines 729–734). -/
theorem norm_v_modIter_sq_le {lam : ℝ} {v : E → E} (hv : IsCocoerciveGameOp lam v)
    (β : ℕ → ℝ) (x₀ : Ω → E) (M : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    ‖v (modIter v β x₀ M t ω)‖ ^ 2 ≤
      2 * ‖v (sgdIter v β x₀ M t ω)‖ ^ 2 + (2 / lam ^ 2) * ‖avgNoise β M t ω‖ ^ 2 := by
  set x := sgdIter v β x₀ M t ω
  set z := modIter v β x₀ M t ω
  set u := avgNoise β M t ω
  have hlip : ‖v z - v x‖ ≤ (1 / lam) * ‖u‖ := by
    have h := hv.norm_sub_le z x
    rwa [modIter_sub_sgdIter, norm_neg] at h
  have h2lip_sq : 2 * ‖v z - v x‖ ^ 2 ≤ (2 / lam ^ 2) * ‖u‖ ^ 2 := by
    calc 2 * ‖v z - v x‖ ^ 2 ≤ 2 * ((1 / lam) * ‖u‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hlip 2) zero_le_two
      _ = (2 / lam ^ 2) * ‖u‖ ^ 2 := by ring
  have hsplit : ‖v z‖ ^ 2 ≤ 2 * ‖v x‖ ^ 2 + 2 * ‖v z - v x‖ ^ 2 := by
    have h := norm_add_sq_le_two_mul_add_two_mul (v x) (v z - v x)
    rwa [add_sub_cancel] at h
  linarith

/-- Under `IsCocoerciveGameOp lam v`, the residual perturbation satisfies
$\|\mathbf{e}_t\| \le (1 + 1/\lambda)\|\mathbf{U}_t\|$ (Appendix B-D, line 752). -/
theorem norm_resPerturb_le {lam : ℝ} {v : E → E} (hv : IsCocoerciveGameOp lam v)
    (β : ℕ → ℝ) (x₀ : Ω → E) (M : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    ‖resPerturb v β x₀ M t ω‖ ≤ (1 + 1 / lam) * ‖avgNoise β M t ω‖ := by
  dsimp only [resPerturb]
  have hlip : ‖v (sgdIter v β x₀ M t ω) - v (modIter v β x₀ M t ω)‖ ≤
      (1 / lam) * ‖avgNoise β M t ω‖ := by
    simpa only [sgdIter_sub_modIter] using
      hv.norm_sub_le (sgdIter v β x₀ M t ω) (modIter v β x₀ M t ω)
  calc ‖v (sgdIter v β x₀ M t ω) - v (modIter v β x₀ M t ω) + avgNoise β M t ω‖
      ≤ ‖v (sgdIter v β x₀ M t ω) - v (modIter v β x₀ M t ω)‖ + ‖avgNoise β M t ω‖ :=
        norm_add_le _ _
    _ ≤ (1 / lam) * ‖avgNoise β M t ω‖ + ‖avgNoise β M t ω‖ := by linarith
    _ = (1 + 1 / lam) * ‖avgNoise β M t ω‖ := by ring

/-- Under `IsCocoerciveGameOp lam v`, the squared norm of the residual perturbation satisfies
$\|\mathbf{e}_t\|^2 \le (1 + 1/\lambda)^2 \|\mathbf{U}_t\|^2$ (Appendix B-D, line 754). -/
theorem norm_resPerturb_sq_le {lam : ℝ} {v : E → E} (hv : IsCocoerciveGameOp lam v)
    (β : ℕ → ℝ) (x₀ : Ω → E) (M : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    ‖resPerturb v β x₀ M t ω‖ ^ 2 ≤ (1 + 1 / lam) ^ 2 * ‖avgNoise β M t ω‖ ^ 2 := by
  calc ‖resPerturb v β x₀ M t ω‖ ^ 2
      ≤ ((1 + 1 / lam) * ‖avgNoise β M t ω‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_resPerturb_le hv β x₀ M t ω) 2
    _ = (1 + 1 / lam) ^ 2 * ‖avgNoise β M t ω‖ ^ 2 := mul_pow _ _ 2

/-- Pathwise one-step squared-distance inequality for `sgdIter` around any equilibrium
$\mathbf{x}^* \in \mathcal{X}^*$ when $0 \le \beta_t \le \lambda$ (`\label{split1}`, Appendix B-A,
lines 551–595). -/
theorem norm_sgdIter_succ_sub_sq_le {lam : ℝ} {v : E → E} (hv : IsCocoerciveGameOp lam v)
    {β : ℕ → ℝ} {x₀ : Ω → E} {M : ℕ → Ω → E} {t : ℕ} {xStar : E}
    (hxStar : xStar ∈ nashEqSet v) (hβ0 : 0 ≤ β t) (hβ_lam : β t ≤ lam) (ω : Ω) :
    ‖sgdIter v β x₀ M (t + 1) ω - xStar‖ ^ 2 ≤
      ‖sgdIter v β x₀ M t ω - xStar‖ ^ 2 -
        lam * β t * ‖v (sgdIter v β x₀ M t ω)‖ ^ 2 + (β t) ^ 2 * ‖M t ω‖ ^ 2 +
        2 * β t * ⟪sgdIter v β x₀ M t ω - xStar, M t ω⟫_ℝ +
        2 * (β t) ^ 2 * ⟪v (sgdIter v β x₀ M t ω) - v xStar, M t ω⟫_ℝ := by
  rw [mem_nashEqSet_iff] at hxStar
  set x := sgdIter v β x₀ M t ω
  set m := M t ω
  set b := β t
  have hsub : sgdIter v β x₀ M (t + 1) ω - xStar = (x - xStar) + b • ((v x - v xStar) + m) := by
    simp only [sgdIter_succ, x, m, b, hxStar, sub_zero]; abel
  have hexp1 : ‖(x - xStar) + b • ((v x - v xStar) + m)‖ ^ 2 =
      ‖x - xStar‖ ^ 2 + 2 * b * ⟪x - xStar, v x - v xStar⟫_ℝ + 2 * b * ⟪x - xStar, m⟫_ℝ +
        b ^ 2 * ‖(v x - v xStar) + m‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, inner_add_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  have hexp2 : ‖(v x - v xStar) + m‖ ^ 2 = ‖v x‖ ^ 2 + 2 * ⟪v x - v xStar, m⟫_ℝ + ‖m‖ ^ 2 := by
    rw [norm_add_sq_real, hxStar, sub_zero]
  have hcoco : ⟪x - xStar, v x - v xStar⟫_ℝ ≤ -lam * ‖v x‖ ^ 2 := by
    simpa only [hxStar, sub_zero] using hv.2 xStar x
  have hcoco_mul : 2 * b * ⟪x - xStar, v x - v xStar⟫_ℝ ≤ 2 * b * (-lam * ‖v x‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hcoco (by positivity)
  have hdiss : b * (lam - b) * ‖v x‖ ^ 2 ≥ 0 :=
    mul_nonneg (mul_nonneg hβ0 (sub_nonneg.mpr hβ_lam)) (sq_nonneg _)
  rw [hsub, hexp1, hexp2]
  linarith

/-- Pathwise one-step residual growth bound for the modified iterate `modIter` under
`IsCocoerciveGameOp lam v` and $0 < \beta_t \le \lambda$:
$\|\mathbf{v}(\mathbf{z}_{t+1})\|^2 \le \|\mathbf{v}(\mathbf{z}_t)\|^2 +
\frac{\beta_t}{\lambda}\|\mathbf{e}_t\|^2$ (`\label{eqn-v-split1}`, Appendix B-D,
lines 762–785). -/
theorem norm_v_modIter_succ_sq_le {lam : ℝ} {v : E → E} (hv : IsCocoerciveGameOp lam v)
    {β : ℕ → ℝ} {x₀ : Ω → E} {M : ℕ → Ω → E} {t : ℕ}
    (hβ0 : 0 < β t) (hβ_lam : β t ≤ lam) (ω : Ω) :
    ‖v (modIter v β x₀ M (t + 1) ω)‖ ^ 2 ≤
      ‖v (modIter v β x₀ M t ω)‖ ^ 2 + (β t / lam) * ‖resPerturb v β x₀ M t ω‖ ^ 2 := by
  have hlam : 0 < lam := hv.1
  set z := modIter v β x₀ M t ω
  set z' := modIter v β x₀ M (t + 1) ω
  set e := resPerturb v β x₀ M t ω
  set b := β t
  set u := v z' - v z
  have hbvz : b • v z = (z' - z) - b • e := by
    have hstep : z' - z = b • (v z + e) := by
      dsimp only [z, z', e, b]; rw [modIter_succ, add_sub_cancel_left]
    rw [hstep, smul_add, add_sub_cancel_right]
  have hvz' : ‖v z'‖ ^ 2 = ‖v z‖ ^ 2 + 2 * ⟪v z, u⟫_ℝ + ‖u‖ ^ 2 := by
    have hsum : v z' = v z + u := (add_sub_cancel (v z) (v z')).symm
    rw [hsum, norm_add_sq_real]
  have hinner_bvz : b * ⟪v z, u⟫_ℝ = ⟪z' - z, u⟫_ℝ - b * ⟪u, e⟫_ℝ := by
    calc b * ⟪v z, u⟫_ℝ = ⟪b • v z, u⟫_ℝ := (real_inner_smul_left (v z) u b).symm
      _ = ⟪(z' - z) - b • e, u⟫_ℝ := by rw [hbvz]
      _ = ⟪z' - z, u⟫_ℝ - b * ⟪u, e⟫_ℝ := by
        rw [inner_sub_left, real_inner_smul_left, real_inner_comm e u]
  have hcoco : ⟪z' - z, u⟫_ℝ ≤ -lam * ‖u‖ ^ 2 := hv.2 z z'
  have hsq_pos : 0 ≤ lam ^ 2 * ‖u‖ ^ 2 + 2 * lam * b * ⟪u, e⟫_ℝ + b ^ 2 * ‖e‖ ^ 2 := by
    have h2 : 0 ≤ ‖lam • u + b • e‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs] at h2
    linarith
  have hdiss : 0 ≤ (lam - b) * ‖u‖ ^ 2 := mul_nonneg (sub_nonneg.mpr hβ_lam) (sq_nonneg _)
  have hstep1 : b * (‖v z'‖ ^ 2 - ‖v z‖ ^ 2) ≤ -lam * ‖u‖ ^ 2 - 2 * b * ⟪u, e⟫_ℝ := by
    have heq : b * (‖v z'‖ ^ 2 - ‖v z‖ ^ 2) = 2 * (b * ⟪v z, u⟫_ℝ) + b * ‖u‖ ^ 2 := by
      rw [hvz']; ring
    linarith
  have hstep2 : lam * (b * (‖v z'‖ ^ 2 - ‖v z‖ ^ 2)) ≤
      lam * (-lam * ‖u‖ ^ 2 - 2 * b * ⟪u, e⟫_ℝ) :=
    mul_le_mul_of_nonneg_left hstep1 hlam.le
  have hprod : b * lam * (‖v z'‖ ^ 2 - ‖v z‖ ^ 2) ≤ (b * lam) * ((b / lam) * ‖e‖ ^ 2) := by
    have hdiv : (b * lam) * ((b / lam) * ‖e‖ ^ 2) = b ^ 2 * ‖e‖ ^ 2 := by field_simp [hlam.ne']
    rw [hdiv]; linarith
  linarith [le_of_mul_le_mul_left hprod (mul_pos hβ0 hlam)]

end PathwiseDynamics

/-! ### 2. Assumption 2: Martingale Difference Noise Model and $L^2$ Adaptedness -/

section MartingaleNoiseModel

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {lam σ : ℝ} {v : E → E} {β : ℕ → ℝ} {x₀ : Ω → E} {M : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ}

/-- Assumption 2 (`\label{assu:martingale}`, Section III, lines 283–286): the gradient noise
process `M` (where `M t` represents $\mathbf{M}_{t+1}$) is a square-integrable martingale
difference sequence with respect to `(ℱ, μ)` starting from an $\mathcal{F}_0$-strongly measurable
square-integrable initial profile `x₀`, with conditional second moment scaling affinely with the
squared norm of the iterate:
$\mathbb{E}[\|\mathbf{M}_{t+1}\|^2 \mid \mathcal{F}_t] \le \sigma^2 (1 + \|\mathbf{x}_t\|^2)$ a.s.
for some $\sigma \ge 0$. -/
def IsMartingaleNoiseModel (v : E → E) (β : ℕ → ℝ) (x₀ : Ω → E) (M : ℕ → Ω → E)
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (σ : ℝ) : Prop :=
  0 ≤ σ ∧ StronglyMeasurable[ℱ 0] x₀ ∧ MemLp x₀ 2 μ ∧
    MeasureTheory.IsMartingaleDifference M ℱ μ ∧ (∀ t, MemLp (M t) 2 μ) ∧
    ∀ t, μ[fun ω ↦ ‖M t ω‖ ^ 2 | ℱ t] ≤ᵐ[μ]
      fun ω ↦ σ ^ 2 * (1 + ‖sgdIter v β x₀ M t ω‖ ^ 2)

/-- Definitional equality for `IsMartingaleNoiseModel`. -/
theorem isMartingaleNoiseModel_def (v : E → E) (β : ℕ → ℝ) (x₀ : Ω → E) (M : ℕ → Ω → E)
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (σ : ℝ) :
    IsMartingaleNoiseModel v β x₀ M ℱ μ σ =
      (0 ≤ σ ∧ StronglyMeasurable[ℱ 0] x₀ ∧ MemLp x₀ 2 μ ∧
        MeasureTheory.IsMartingaleDifference M ℱ μ ∧ (∀ t, MemLp (M t) 2 μ) ∧
        ∀ t, μ[fun ω ↦ ‖M t ω‖ ^ 2 | ℱ t] ≤ᵐ[μ]
          fun ω ↦ σ ^ 2 * (1 + ‖sgdIter v β x₀ M t ω‖ ^ 2)) := rfl

/-- Logical characterization of `IsMartingaleNoiseModel`. -/
@[simp, grind =]
theorem isMartingaleNoiseModel_iff :
    IsMartingaleNoiseModel v β x₀ M ℱ μ σ ↔
      0 ≤ σ ∧ StronglyMeasurable[ℱ 0] x₀ ∧ MemLp x₀ 2 μ ∧
        MeasureTheory.IsMartingaleDifference M ℱ μ ∧ (∀ t, MemLp (M t) 2 μ) ∧
        ∀ t, μ[fun ω ↦ ‖M t ω‖ ^ 2 | ℱ t] ≤ᵐ[μ]
          fun ω ↦ σ ^ 2 * (1 + ‖sgdIter v β x₀ M t ω‖ ^ 2) := Iff.rfl

namespace IsMartingaleNoiseModel

/-- The noise scale parameter $\sigma$ is nonnegative. -/
theorem σ_nonneg (h : IsMartingaleNoiseModel v β x₀ M ℱ μ σ) : 0 ≤ σ := h.1

/-- The initial profile `x₀` is $\mathcal{F}_0$-strongly measurable. -/
theorem stronglyMeasurable_x₀ (h : IsMartingaleNoiseModel v β x₀ M ℱ μ σ) :
    StronglyMeasurable[ℱ 0] x₀ := h.2.1

/-- The initial profile `x₀` belongs to $L^2(\mu; E)$. -/
theorem memLp_x₀ (h : IsMartingaleNoiseModel v β x₀ M ℱ μ σ) : MemLp x₀ 2 μ := h.2.2.1

/-- The noise sequence `M` is a martingale difference sequence with respect to `(ℱ, μ)`. -/
theorem isMartingaleDifference (h : IsMartingaleNoiseModel v β x₀ M ℱ μ σ) :
    MeasureTheory.IsMartingaleDifference M ℱ μ := h.2.2.2.1

/-- Every noise vector `M t` belongs to $L^2(\mu; E)$. -/
theorem memLp_M (h : IsMartingaleNoiseModel v β x₀ M ℱ μ σ) (t : ℕ) : MemLp (M t) 2 μ :=
  h.2.2.2.2.1 t

/-- Affine conditional variance upper bound
$\mathbb{E}[\|\mathbf{M}_{t+1}\|^2 \mid \mathcal{F}_t] \le \sigma^2 (1 + \|\mathbf{x}_t\|^2)$ a.s.
(Assumption 2 `\label{assu:martingale}`, line 285). -/
theorem condExp_norm_M_sq_le (h : IsMartingaleNoiseModel v β x₀ M ℱ μ σ) (t : ℕ) :
    μ[fun ω ↦ ‖M t ω‖ ^ 2 | ℱ t] ≤ᵐ[μ]
      fun ω ↦ σ ^ 2 * (1 + ‖sgdIter v β x₀ M t ω‖ ^ 2) := h.2.2.2.2.2 t

end IsMartingaleNoiseModel

/-- The noiseless deterministic model (`M = 0`, `σ = 0`, constant initial profile `xInit`)
satisfies `IsMartingaleNoiseModel` on any finite measure space. -/
theorem isMartingaleNoiseModel_zero [IsFiniteMeasure μ]
    (v : E → E) (β : ℕ → ℝ) (xInit : E) (ℱ : Filtration ℕ mΩ) :
    IsMartingaleNoiseModel v β (fun _ ↦ xInit) (0 : ℕ → Ω → E) ℱ μ 0 := by
  refine ⟨le_rfl, stronglyMeasurable_const, memLp_const xInit,
    MeasureTheory.isMartingaleDifference_zero ℱ μ, fun _ ↦ MemLp.zero, fun t ↦ ?_⟩
  have hzero : (fun ω : Ω ↦ ‖(0 : ℕ → Ω → E) t ω‖ ^ 2) = 0 := by ext ω; simp
  rw [hzero, condExp_zero]
  exact Filter.Eventually.of_forall fun _ ↦ by simp

/-- Composition with a $\lambda$-co-coercive game operator preserves `MemLp` on a finite measure
space via its $(1/\lambda)$-Lipschitz linear growth bound. -/
theorem IsCocoerciveGameOp.memLp_comp [IsFiniteMeasure μ]
    (hv : IsCocoerciveGameOp lam v) {f : Ω → E} {p : ℝ≥0∞} (hf : MemLp f p μ) :
    MemLp (fun ω ↦ v (f ω)) p μ := by
  have hbound : MemLp (fun ω ↦ (1 / lam) * ‖f ω‖ + ‖v 0‖) p μ :=
    (hf.norm.const_mul (1 / lam)).add (memLp_const ‖v 0‖)
  refine hbound.mono' (hv.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  calc ‖v (f ω)‖ = ‖(v (f ω) - v 0) + v 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖v (f ω) - v 0‖ + ‖v 0‖ := norm_add_le _ _
    _ ≤ (1 / lam) * ‖f ω‖ + ‖v 0‖ := by gcongr; simpa using hv.norm_sub_le (f ω) 0

/-- Under `IsCocoerciveGameOp lam v` and `IsMartingaleNoiseModel v β x₀ M ℱ μ σ`, the SGD iterate
`sgdIter v β x₀ M t` is $\mathcal{F}_t$-strongly measurable for every $t \in \mathbb{N}$
(Appendix B-A, line 602). -/
theorem stronglyMeasurable_sgdIter (hv : IsCocoerciveGameOp lam v)
    (hM : IsMartingaleNoiseModel v β x₀ M ℱ μ σ) (t : ℕ) :
    StronglyMeasurable[ℱ t] (sgdIter v β x₀ M t) := by
  induction t with
  | zero => exact hM.stronglyMeasurable_x₀
  | succ t ih =>
    have hxt : StronglyMeasurable[ℱ (t + 1)] (sgdIter v β x₀ M t) := ih.mono (ℱ.mono t.le_succ)
    have hvxt := hv.continuous.comp_stronglyMeasurable hxt
    exact hxt.add ((hvxt.add (hM.isMartingaleDifference.stronglyMeasurable_succ t)).const_smul _)

/-- Under `IsMartingaleNoiseModel v β x₀ M ℱ μ σ`, the averaged noise `avgNoise β M t` is
$\mathcal{F}_t$-strongly measurable for every $t \in \mathbb{N}$. -/
theorem stronglyMeasurable_avgNoise (hM : IsMartingaleNoiseModel v β x₀ M ℱ μ σ) (t : ℕ) :
    StronglyMeasurable[ℱ t] (avgNoise β M t) := by
  induction t with
  | zero => exact stronglyMeasurable_zero
  | succ t ih =>
    exact ((ih.mono (ℱ.mono t.le_succ)).const_smul (1 - β t)).add
      ((hM.isMartingaleDifference.stronglyMeasurable_succ t).const_smul (β t))

/-- Under `IsCocoerciveGameOp lam v` and `IsMartingaleNoiseModel v β x₀ M ℱ μ σ`, the modified
iterate `modIter v β x₀ M t` is $\mathcal{F}_t$-strongly measurable for every $t \in \mathbb{N}$. -/
theorem stronglyMeasurable_modIter (hv : IsCocoerciveGameOp lam v)
    (hM : IsMartingaleNoiseModel v β x₀ M ℱ μ σ) (t : ℕ) :
    StronglyMeasurable[ℱ t] (modIter v β x₀ M t) :=
  (stronglyMeasurable_sgdIter hv hM t).sub (stronglyMeasurable_avgNoise hM t)

/-- Under `IsCocoerciveGameOp lam v` and `IsMartingaleNoiseModel v β x₀ M ℱ μ σ` on a finite
measure space, `sgdIter v β x₀ M t` belongs to $L^2(\mu; E)$ for every $t \in \mathbb{N}$. -/
theorem memLp_sgdIter [IsFiniteMeasure μ] (hv : IsCocoerciveGameOp lam v)
    (hM : IsMartingaleNoiseModel v β x₀ M ℱ μ σ) (t : ℕ) :
    MemLp (sgdIter v β x₀ M t) 2 μ := by
  induction t with
  | zero => exact hM.memLp_x₀
  | succ t ih => exact ih.add (((hv.memLp_comp ih).add (hM.memLp_M t)).const_smul (β t))

/-- Under `IsCocoerciveGameOp lam v` and `IsMartingaleNoiseModel v β x₀ M ℱ μ σ` on a finite
measure space, `fun ω ↦ v (sgdIter v β x₀ M t ω)` belongs to $L^2(\mu; E)$. -/
theorem memLp_v_sgdIter [IsFiniteMeasure μ] (hv : IsCocoerciveGameOp lam v)
    (hM : IsMartingaleNoiseModel v β x₀ M ℱ μ σ) (t : ℕ) :
    MemLp (fun ω ↦ v (sgdIter v β x₀ M t ω)) 2 μ :=
  hv.memLp_comp (memLp_sgdIter hv hM t)

/-- Under `IsMartingaleNoiseModel v β x₀ M ℱ μ σ`, `avgNoise β M t` belongs to $L^2(\mu; E)$. -/
theorem memLp_avgNoise (hM : IsMartingaleNoiseModel v β x₀ M ℱ μ σ) (t : ℕ) :
    MemLp (avgNoise β M t) 2 μ := by
  induction t with
  | zero => exact MemLp.zero
  | succ t ih => exact (ih.const_smul (1 - β t)).add ((hM.memLp_M t).const_smul (β t))

/-- Under `IsCocoerciveGameOp lam v` and `IsMartingaleNoiseModel v β x₀ M ℱ μ σ` on a finite
measure space, `modIter v β x₀ M t` belongs to $L^2(\mu; E)$. -/
theorem memLp_modIter [IsFiniteMeasure μ] (hv : IsCocoerciveGameOp lam v)
    (hM : IsMartingaleNoiseModel v β x₀ M ℱ μ σ) (t : ℕ) :
    MemLp (modIter v β x₀ M t) 2 μ :=
  (memLp_sgdIter hv hM t).sub (memLp_avgNoise hM t)

/-- Under `IsCocoerciveGameOp lam v` and `IsMartingaleNoiseModel v β x₀ M ℱ μ σ` on a finite
measure space, `fun ω ↦ v (modIter v β x₀ M t ω)` belongs to $L^2(\mu; E)$. -/
theorem memLp_v_modIter [IsFiniteMeasure μ] (hv : IsCocoerciveGameOp lam v)
    (hM : IsMartingaleNoiseModel v β x₀ M ℱ μ σ) (t : ℕ) :
    MemLp (fun ω ↦ v (modIter v β x₀ M t ω)) 2 μ :=
  hv.memLp_comp (memLp_modIter hv hM t)

/-- Under `IsCocoerciveGameOp lam v` and `IsMartingaleNoiseModel v β x₀ M ℱ μ σ` on a finite
measure space, `resPerturb v β x₀ M t` belongs to $L^2(\mu; E)$. -/
theorem memLp_resPerturb [IsFiniteMeasure μ] (hv : IsCocoerciveGameOp lam v)
    (hM : IsMartingaleNoiseModel v β x₀ M ℱ μ σ) (t : ℕ) :
    MemLp (resPerturb v β x₀ M t) 2 μ :=
  ((memLp_v_sgdIter hv hM t).sub (memLp_v_modIter hv hM t)).add (memLp_avgNoise hM t)

/-- Integrability of `fun ω ↦ ‖sgdIter v β x₀ M t ω - y‖ ^ 2` for any anchor $y \in E$. -/
theorem integrable_norm_sgdIter_sub_sq [IsFiniteMeasure μ] (hv : IsCocoerciveGameOp lam v)
    (hM : IsMartingaleNoiseModel v β x₀ M ℱ μ σ) (t : ℕ) (y : E) :
    Integrable (fun ω ↦ ‖sgdIter v β x₀ M t ω - y‖ ^ 2) μ :=
  ((memLp_sgdIter hv hM t).sub (memLp_const y)).integrable_norm_pow (by norm_num)

/-- Integrability of `fun ω ↦ ‖sgdIter v β x₀ M t ω‖ ^ 2`. -/
theorem integrable_norm_sgdIter_sq [IsFiniteMeasure μ] (hv : IsCocoerciveGameOp lam v)
    (hM : IsMartingaleNoiseModel v β x₀ M ℱ μ σ) (t : ℕ) :
    Integrable (fun ω ↦ ‖sgdIter v β x₀ M t ω‖ ^ 2) μ :=
  (memLp_sgdIter hv hM t).integrable_norm_pow (by norm_num)

/-- Integrability of `fun ω ↦ ‖v (sgdIter v β x₀ M t ω)‖ ^ 2`. -/
theorem integrable_norm_v_sgdIter_sq [IsFiniteMeasure μ] (hv : IsCocoerciveGameOp lam v)
    (hM : IsMartingaleNoiseModel v β x₀ M ℱ μ σ) (t : ℕ) :
    Integrable (fun ω ↦ ‖v (sgdIter v β x₀ M t ω)‖ ^ 2) μ :=
  (memLp_v_sgdIter hv hM t).integrable_norm_pow (by norm_num)

/-- Integrability of `fun ω ↦ ‖M t ω‖ ^ 2`. -/
theorem integrable_norm_M_sq (hM : IsMartingaleNoiseModel v β x₀ M ℱ μ σ) (t : ℕ) :
    Integrable (fun ω ↦ ‖M t ω‖ ^ 2) μ :=
  (hM.memLp_M t).integrable_norm_pow (by norm_num)

/-- Integrability of `fun ω ↦ ‖avgNoise β M t ω‖ ^ 2`. -/
theorem integrable_norm_avgNoise_sq (hM : IsMartingaleNoiseModel v β x₀ M ℱ μ σ) (t : ℕ) :
    Integrable (fun ω ↦ ‖avgNoise β M t ω‖ ^ 2) μ :=
  (memLp_avgNoise hM t).integrable_norm_pow (by norm_num)

/-- Integrability of `fun ω ↦ ‖v (modIter v β x₀ M t ω)‖ ^ 2`. -/
theorem integrable_norm_v_modIter_sq [IsFiniteMeasure μ] (hv : IsCocoerciveGameOp lam v)
    (hM : IsMartingaleNoiseModel v β x₀ M ℱ μ σ) (t : ℕ) :
    Integrable (fun ω ↦ ‖v (modIter v β x₀ M t ω)‖ ^ 2) μ :=
  (memLp_v_modIter hv hM t).integrable_norm_pow (by norm_num)

/-- Integrability of `fun ω ↦ ‖resPerturb v β x₀ M t ω‖ ^ 2`. -/
theorem integrable_norm_resPerturb_sq [IsFiniteMeasure μ] (hv : IsCocoerciveGameOp lam v)
    (hM : IsMartingaleNoiseModel v β x₀ M ℱ μ σ) (t : ℕ) :
    Integrable (fun ω ↦ ‖resPerturb v β x₀ M t ω‖ ^ 2) μ :=
  (memLp_resPerturb hv hM t).integrable_norm_pow (by norm_num)

/-- Conditional expectation vanishing identity
$\mathbb{E}[\langle \mathbf{x}_t - \mathbf{x}^*, \mathbf{M}_{t+1}\rangle \mid \mathcal{F}_t] = 0$
a.s. (Appendix B-A, line 598). -/
theorem condExp_inner_sgdIter_sub_M_ae_eq_zero [CompleteSpace E] [IsFiniteMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hM : IsMartingaleNoiseModel v β x₀ M ℱ μ σ)
    (t : ℕ) (xStar : E) :
    μ[fun ω ↦ ⟪sgdIter v β x₀ M t ω - xStar, M t ω⟫_ℝ | ℱ t] =ᵐ[μ] 0 :=
  hM.isMartingaleDifference.condExp_inner_left_ae_eq_zero
    ((stronglyMeasurable_sgdIter hv hM t).sub stronglyMeasurable_const)
    ((memLp_sgdIter hv hM t).sub (memLp_const xStar)) (hM.memLp_M t)

/-- Conditional expectation vanishing identity
$\mathbb{E}[\langle \mathbf{v}(\mathbf{x}_t) - \mathbf{v}(\mathbf{x}^*), \mathbf{M}_{t+1}\rangle
\mid \mathcal{F}_t] = 0$ a.s. (Appendix B-A, line 600). -/
theorem condExp_inner_v_sgdIter_sub_M_ae_eq_zero [CompleteSpace E] [IsFiniteMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hM : IsMartingaleNoiseModel v β x₀ M ℱ μ σ)
    (t : ℕ) (xStar : E) :
    μ[fun ω ↦ ⟪v (sgdIter v β x₀ M t ω) - v xStar, M t ω⟫_ℝ | ℱ t] =ᵐ[μ] 0 :=
  hM.isMartingaleDifference.condExp_inner_left_ae_eq_zero
    ((hv.continuous.comp_stronglyMeasurable (stronglyMeasurable_sgdIter hv hM t)).sub
      stronglyMeasurable_const)
    ((memLp_v_sgdIter hv hM t).sub (memLp_const (v xStar))) (hM.memLp_M t)

/-- Conditional expectation vanishing identity
$\mathbb{E}[\langle \mathbf{U}_t, \mathbf{M}_{t+1}\rangle \mid \mathcal{F}_t] = 0$ a.s.
(Appendix B-D, line 704). -/
theorem condExp_inner_avgNoise_M_ae_eq_zero [CompleteSpace E]
    (hM : IsMartingaleNoiseModel v β x₀ M ℱ μ σ) (t : ℕ) :
    μ[fun ω ↦ ⟪avgNoise β M t ω, M t ω⟫_ℝ | ℱ t] =ᵐ[μ] 0 :=
  hM.isMartingaleDifference.condExp_inner_left_ae_eq_zero
    (stronglyMeasurable_avgNoise hM t) (memLp_avgNoise hM t) (hM.memLp_M t)

end MartingaleNoiseModel

/-! ### 3. Lemma 1: One-Step Robbins–Siegmund Conditional and Unconditional Bounds -/

section Lemma1

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {lam T₀ b σ : ℝ} {v : E → E} {β : ℕ → ℝ} {x₀ : Ω → E} {M : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ}

/-- **Lemma 1** (`\label{lemma:intermediate}`, Section V, lines 335–341 & Appendix B-A,
lines 543–616): for any equilibrium $\mathbf{x}^* \in \mathcal{X}^*$ and stepsize
$0 \le \beta_t \le \lambda$,
$\mathbb{E}[\|\mathbf{x}_{t+1} - \mathbf{x}^*\|^2 \mid \mathcal{F}_t] \le
(1 + 2\beta_t^2 \sigma^2)\|\mathbf{x}_t - \mathbf{x}^*\|^2 -
\lambda \beta_t \|\mathbf{v}(\mathbf{x}_t)\|^2 + \beta_t^2 \sigma^2 (1 + 2\|\mathbf{x}^*\|^2)$
almost surely. -/
theorem condExp_norm_sgdIter_succ_sub_sq_le [IsFiniteMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hM : IsMartingaleNoiseModel v β x₀ M ℱ μ σ)
    {xStar : E} (hxStar : xStar ∈ nashEqSet v) {t : ℕ}
    (hβ0 : 0 ≤ β t) (hβ_lam : β t ≤ lam) :
    μ[fun ω ↦ ‖sgdIter v β x₀ M (t + 1) ω - xStar‖ ^ 2 | ℱ t] ≤ᵐ[μ]
      fun ω ↦ (1 + 2 * (β t) ^ 2 * σ ^ 2) * ‖sgdIter v β x₀ M t ω - xStar‖ ^ 2 -
        lam * β t * ‖v (sgdIter v β x₀ M t ω)‖ ^ 2 +
        (β t) ^ 2 * σ ^ 2 * (1 + 2 * ‖xStar‖ ^ 2) := by
  let f0 : Ω → ℝ := fun ω ↦
    ‖sgdIter v β x₀ M t ω - xStar‖ ^ 2 - lam * β t * ‖v (sgdIter v β x₀ M t ω)‖ ^ 2
  let f1 : Ω → ℝ := fun ω ↦ (β t) ^ 2 * ‖M t ω‖ ^ 2
  let f2 : Ω → ℝ := fun ω ↦ 2 * β t * ⟪sgdIter v β x₀ M t ω - xStar, M t ω⟫_ℝ
  let f3 : Ω → ℝ := fun ω ↦ 2 * (β t) ^ 2 * ⟪v (sgdIter v β x₀ M t ω) - v xStar, M t ω⟫_ℝ
  have hf0_meas : StronglyMeasurable[ℱ t] f0 :=
    (((stronglyMeasurable_sgdIter hv hM t).sub stronglyMeasurable_const).norm.pow 2).sub
      (stronglyMeasurable_const.mul
        ((hv.continuous.comp_stronglyMeasurable (stronglyMeasurable_sgdIter hv hM t)).norm.pow 2))
  have hf0_int : Integrable f0 μ :=
    (integrable_norm_sgdIter_sub_sq hv hM t xStar).sub
      ((integrable_norm_v_sgdIter_sq hv hM t).const_mul (lam * β t))
  have hf1_int : Integrable f1 μ := (integrable_norm_M_sq hM t).const_mul ((β t) ^ 2)
  have hf2_int : Integrable f2 μ :=
    (hM.isMartingaleDifference.integrable_inner_left
      ((memLp_sgdIter hv hM t).sub (memLp_const xStar)) (hM.memLp_M t)).const_mul (2 * β t)
  have hf3_int : Integrable f3 μ :=
    (hM.isMartingaleDifference.integrable_inner_left
      ((memLp_v_sgdIter hv hM t).sub (memLp_const (v xStar))) (hM.memLp_M t)).const_mul
        (2 * (β t) ^ 2)
  have hpath : (fun ω ↦ ‖sgdIter v β x₀ M (t + 1) ω - xStar‖ ^ 2) ≤ᵐ[μ] ((f0 + f1) + f2) + f3 :=
    Filter.Eventually.of_forall fun ω ↦ norm_sgdIter_succ_sub_sq_le hv hxStar hβ0 hβ_lam ω
  have hmono : μ[fun ω ↦ ‖sgdIter v β x₀ M (t + 1) ω - xStar‖ ^ 2 | ℱ t] ≤ᵐ[μ]
      μ[((f0 + f1) + f2) + f3 | ℱ t] :=
    condExp_mono (integrable_norm_sgdIter_sub_sq hv hM (t + 1) xStar)
      (((hf0_int.add hf1_int).add hf2_int).add hf3_int) hpath
  have hcond_f0 : μ[f0 | ℱ t] = f0 := condExp_of_stronglyMeasurable (ℱ.le t) hf0_meas hf0_int
  have hcond_f1 : μ[f1 | ℱ t] ≤ᵐ[μ]
      fun ω ↦ (β t) ^ 2 * (σ ^ 2 * (1 + ‖sgdIter v β x₀ M t ω‖ ^ 2)) := by
    have hsmul : f1 = (β t) ^ 2 • fun ω ↦ ‖M t ω‖ ^ 2 := by ext ω; simp [f1, smul_eq_mul]
    rw [hsmul]
    filter_upwards [condExp_smul ((β t) ^ 2) (fun ω ↦ ‖M t ω‖ ^ 2) (ℱ t),
      hM.condExp_norm_M_sq_le t] with ω hsm hle
    simp only [Pi.smul_apply, smul_eq_mul] at hsm ⊢
    rw [hsm]; exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
  have hcond_f2 : μ[f2 | ℱ t] =ᵐ[μ] 0 := by
    have hsmul : f2 = (2 * β t) • fun ω ↦ ⟪sgdIter v β x₀ M t ω - xStar, M t ω⟫_ℝ := by
      ext ω; simp [f2, smul_eq_mul]
    rw [hsmul]
    filter_upwards [condExp_smul (2 * β t)
        (fun ω ↦ ⟪sgdIter v β x₀ M t ω - xStar, M t ω⟫_ℝ) (ℱ t),
      condExp_inner_sgdIter_sub_M_ae_eq_zero hv hM t xStar] with ω hsm hz
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hsm hz ⊢
    rw [hsm, hz, mul_zero]
  have hcond_f3 : μ[f3 | ℱ t] =ᵐ[μ] 0 := by
    have hsmul : f3 = (2 * (β t) ^ 2) • fun ω ↦ ⟪v (sgdIter v β x₀ M t ω) - v xStar, M t ω⟫_ℝ := by
      ext ω; simp [f3, smul_eq_mul]
    rw [hsmul]
    filter_upwards [condExp_smul (2 * (β t) ^ 2)
        (fun ω ↦ ⟪v (sgdIter v β x₀ M t ω) - v xStar, M t ω⟫_ℝ) (ℱ t),
      condExp_inner_v_sgdIter_sub_M_ae_eq_zero hv hM t xStar] with ω hsm hz
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hsm hz ⊢
    rw [hsm, hz, mul_zero]
  filter_upwards [hmono,
    condExp_add ((hf0_int.add hf1_int).add hf2_int) hf3_int (ℱ t),
    condExp_add (hf0_int.add hf1_int) hf2_int (ℱ t),
    condExp_add hf0_int hf1_int (ℱ t),
    hcond_f1, hcond_f2, hcond_f3] with ω hle ha1 ha2 ha3 hf1_le hf2_0 hf3_0
  simp only [Pi.add_apply, Pi.zero_apply] at ha1 ha2 ha3 hf2_0 hf3_0
  rw [ha1, ha2, ha3, hcond_f0, hf2_0, hf3_0] at hle
  dsimp only [f0] at hle
  have hnorm_x := norm_sq_le_two_mul_norm_sub_sq_add (sgdIter v β x₀ M t ω) xStar
  have hmul_x : (β t) ^ 2 * (σ ^ 2 * (1 + ‖sgdIter v β x₀ M t ω‖ ^ 2)) ≤
      (β t) ^ 2 * (σ ^ 2 * (1 + (2 * ‖sgdIter v β x₀ M t ω - xStar‖ ^ 2 + 2 * ‖xStar‖ ^ 2))) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add_right hnorm_x 1) (sq_nonneg _)) (sq_nonneg _)
  linarith

/-- Existential form of **Lemma 1** (`\label{lemma:intermediate}`, Section V, lines 335–341)
under Assumption 1 (`(nashEqSet v).Nonempty`) and Assumption 3 (`IsAdmissibleStepsize lam T₀ b`). -/
theorem exists_mem_nashEqSet_condExp_norm_sgdIter_succ_sub_sq_le [IsFiniteMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hne : (nashEqSet v).Nonempty)
    (hβ : IsAdmissibleStepsize lam T₀ b)
    (hM : IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ) :
    ∃ xStar ∈ nashEqSet v, ∀ t : ℕ,
      μ[fun ω ↦ ‖sgdIter v (stepsize T₀ b) x₀ M (t + 1) ω - xStar‖ ^ 2 | ℱ t] ≤ᵐ[μ]
        fun ω ↦ (1 + 2 * (stepsize T₀ b t) ^ 2 * σ ^ 2) *
          ‖sgdIter v (stepsize T₀ b) x₀ M t ω - xStar‖ ^ 2 -
          lam * stepsize T₀ b t * ‖v (sgdIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2 +
          (stepsize T₀ b t) ^ 2 * σ ^ 2 * (1 + 2 * ‖xStar‖ ^ 2) := by
  obtain ⟨xStar, hxStar⟩ := hne
  exact ⟨xStar, hxStar, fun t ↦
    condExp_norm_sgdIter_succ_sub_sq_le hv hM hxStar (hβ.stepsize_nonneg t) (hβ.stepsize_le_lam t)⟩

/-- The Robbins–Siegmund quadruple
$V_t = \|\mathbf{x}_t - \mathbf{x}^*\|^2$, $A_t = 2\beta_t^2 \sigma^2$,
$B_t = \lambda \beta_t \|\mathbf{v}(\mathbf{x}_t)\|^2$,
$C_t = \beta_t^2 \sigma^2 (1 + 2\|\mathbf{x}^*\|^2)$
satisfies `MeasureTheory.IsAlmostSupermartingale` (Appendix A-A, lines 430–432). -/
theorem isAlmostSupermartingale_norm_sgdIter_sub_sq [IsFiniteMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hβ : IsAdmissibleStepsize lam T₀ b)
    (hM : IsMartingaleNoiseModel v (stepsize T₀ b) x₀ M ℱ μ σ)
    {xStar : E} (hxStar : xStar ∈ nashEqSet v) :
    MeasureTheory.IsAlmostSupermartingale
      (fun t ω ↦ ‖sgdIter v (stepsize T₀ b) x₀ M t ω - xStar‖ ^ 2)
      (fun t _ ↦ 2 * (stepsize T₀ b t) ^ 2 * σ ^ 2)
      (fun t ω ↦ lam * stepsize T₀ b t * ‖v (sgdIter v (stepsize T₀ b) x₀ M t ω)‖ ^ 2)
      (fun t _ ↦ (stepsize T₀ b t) ^ 2 * σ ^ 2 * (1 + 2 * ‖xStar‖ ^ 2)) ℱ μ := by
  have hlam : 0 < lam := hv.1
  rw [MeasureTheory.isAlmostSupermartingale_iff]
  refine ⟨fun t ↦ (((stronglyMeasurable_sgdIter hv hM t).sub stronglyMeasurable_const).norm.pow 2),
    fun _ ↦ stronglyMeasurable_const,
    fun t ↦ stronglyMeasurable_const.mul
      ((hv.continuous.comp_stronglyMeasurable (stronglyMeasurable_sgdIter hv hM t)).norm.pow 2),
    fun _ ↦ stronglyMeasurable_const,
    fun t ↦ integrable_norm_sgdIter_sub_sq hv hM t xStar,
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ sq_nonneg _,
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by positivity,
    fun t ↦ Filter.Eventually.of_forall fun _ ↦
      mul_nonneg (mul_nonneg hlam.le (hβ.stepsize_nonneg t)) (sq_nonneg _),
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by positivity,
    fun t ↦ condExp_norm_sgdIter_succ_sub_sq_le hv hM hxStar
      (hβ.stepsize_nonneg t) (hβ.stepsize_le_lam t)⟩

/-- Unconditional expectation one-step inequality from Lemma 1 (Appendix B-B, line 636, and
Appendix B-C, lines 652–660):
$\mathbb{E}[\|\mathbf{x}_{t+1} - \mathbf{x}^*\|^2] \le
(1 + 2\beta_t^2 \sigma^2)\mathbb{E}[\|\mathbf{x}_t - \mathbf{x}^*\|^2] -
\lambda \beta_t \mathbb{E}[\|\mathbf{v}(\mathbf{x}_t)\|^2] +
\beta_t^2 \sigma^2 (1 + 2\|\mathbf{x}^*\|^2)$. -/
theorem integral_norm_sgdIter_succ_sub_sq_le [IsProbabilityMeasure μ]
    (hv : IsCocoerciveGameOp lam v) (hM : IsMartingaleNoiseModel v β x₀ M ℱ μ σ)
    {xStar : E} (hxStar : xStar ∈ nashEqSet v) {t : ℕ}
    (hβ0 : 0 ≤ β t) (hβ_lam : β t ≤ lam) :
    ∫ ω, ‖sgdIter v β x₀ M (t + 1) ω - xStar‖ ^ 2 ∂μ ≤
      (1 + 2 * (β t) ^ 2 * σ ^ 2) * (∫ ω, ‖sgdIter v β x₀ M t ω - xStar‖ ^ 2 ∂μ) -
        lam * β t * (∫ ω, ‖v (sgdIter v β x₀ M t ω)‖ ^ 2 ∂μ) +
        (β t) ^ 2 * σ ^ 2 * (1 + 2 * ‖xStar‖ ^ 2) := by
  have hcond := condExp_norm_sgdIter_succ_sub_sq_le hv hM hxStar hβ0 hβ_lam
  have hint_x : Integrable
      (fun ω ↦ (1 + 2 * (β t) ^ 2 * σ ^ 2) * ‖sgdIter v β x₀ M t ω - xStar‖ ^ 2) μ :=
    (integrable_norm_sgdIter_sub_sq hv hM t xStar).const_mul _
  have hint_v : Integrable (fun ω ↦ lam * β t * ‖v (sgdIter v β x₀ M t ω)‖ ^ 2) μ :=
    (integrable_norm_v_sgdIter_sq hv hM t).const_mul _
  have hint_sub : Integrable
      (fun ω ↦ (1 + 2 * (β t) ^ 2 * σ ^ 2) * ‖sgdIter v β x₀ M t ω - xStar‖ ^ 2 -
        lam * β t * ‖v (sgdIter v β x₀ M t ω)‖ ^ 2) μ := hint_x.sub hint_v
  have hint_c : Integrable (fun _ : Ω ↦ (β t) ^ 2 * σ ^ 2 * (1 + 2 * ‖xStar‖ ^ 2)) μ :=
    integrable_const _
  have hint_rhs : Integrable
      (fun ω ↦ (1 + 2 * (β t) ^ 2 * σ ^ 2) * ‖sgdIter v β x₀ M t ω - xStar‖ ^ 2 -
        lam * β t * ‖v (sgdIter v β x₀ M t ω)‖ ^ 2 +
        (β t) ^ 2 * σ ^ 2 * (1 + 2 * ‖xStar‖ ^ 2)) μ := hint_sub.add hint_c
  rw [← integral_condExp (ℱ.le t)]
  refine (integral_mono_ae integrable_condExp hint_rhs hcond).trans_eq ?_
  rw [integral_add hint_sub hint_c, integral_sub hint_x hint_v,
    integral_const_mul, integral_const_mul, integral_const]
  simp [probReal_univ]

end Lemma1

end Papers.arxiv_2604_19065
