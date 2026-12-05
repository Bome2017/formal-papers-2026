module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Ghita, Dhruv Desai, Jake Goldberg,
   Roman Yokunda Enzmann, "Low-Rank Dependence Decomposition via Accelerated Symmetric
   Non-negative Matrix Factorization", arXiv:2607.24518 (v1), https://arxiv.org/abs/2607.24518.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import PaperLib.Analysis.Matrix.DissipativeExponential
public import Papers.arxiv_2607_24518.SymNMF

/-!
# SymNMF Solver Families, Constraint Reparameterizations, and Sub-Quadratic Analysis

This module formalizes the solver update families, constraint-handling strategies, two-factor
splitting subproblems, and sub-quadratic stochastic/sketching/dual-averaging analyses from
Sections 2.2, 2.3, and 5.1 and Appendices C and D of Lavinia Ghita, Dhruv Desai, Jake Goldberg,
and Roman Yokunda Enzmann, *"Low-Rank Dependence Decomposition via Accelerated Symmetric
Non-negative Matrix Factorization"* (`arXiv:2607.24518v1`), under standard Lean axioms.

## Main declarations

* `clampMatrix`, `pgdStep`, `SatisfiesArmijo`, `fistaTauStep` (Euclidean clamp & first-order PGD).
* `muStep`, `traceNormRegLoss`, `expGradStep` (dampened MU, trace penalty, mirror descent).
* `hasDerivAt_softplus_sigmoid`, `softplusMatrix`, `logspaceGrad`,
  `hasDerivAt_symnmfLoss_softplusMatrix_coord` (LogSpace softplus reparameterization).
* `coupledBilinearLoss`, `halsColObj`, `halsColUpdate`, `admmSubproblemObj`, `admmSystemMatrix`,
  `admmHStep`, `admmWStep`, `admmUStep` (two-factor splitting, HALS column update, ADMM).
* `symnmfEntryLoss`, `entryPairGrad`, `adaptGrowStep`, `norm_symnmfGrad_sub_le`, `dualAvgObj`,
  `dualAvgProxMatrix`, `adagradZeroMaskStep`, `rmspropZeroMaskStep` (sub-quadratic & missing data).

## Source correspondence

* Section 2.2.1 & Appendix C (`\label{fam:1}`, `\label{eq:mu_update}`, lines 274–280, 1210–1216):
  `muStep`, `isEntrywiseNonneg_muStep`, `isStrictlyPositive_muStep`, `muStep_apply_eq_zero`,
  `tendsto_muStep_apply_of_grad_eq_zero`, `traceNormRegLoss`, `expGradStep`.
* Section 2.2.2, Section 2.3 & Appendix C (`\label{fam:2}`, `\label{snmf:logspace}`, lines 281–283,
  304–322, 1208, 1218–1231): `clampMatrix`, `pgdStep`, `SatisfiesArmijo`, `fistaTauStep`,
  `hasDerivAt_softplus_sigmoid`, `softplusMatrix`, `logspaceGrad`,
  `hasDerivAt_symnmfLoss_softplusMatrix_coord`.
* Section 2.2 & Appendix C (`\label{fam:4}`, `\label{fam:6}`, `\label{eq:admm_H}`–
  `\label{eq:admm_U}`, lines 251, 287–295, 1266–1304): `coupledBilinearLoss`, `halsColObj`,
  `halsColUpdate`, `admmSubproblemObj`, `admmSystemMatrix`, `admmHStep`, `admmWStep`, `admmUStep`.
* Section 5.1 & Appendix D (`\label{eq:entry_grad}`, `\label{eq:dual_avg}`, lines 682–748,
  1257–1265, 1319–1352): `symnmfEntryLoss`, `entryPairGrad`, `adaptGrowStep`,
  `norm_symnmfGrad_sub_le`, `dualAvgObj`, `dualAvgProxMatrix`, `adagradZeroMaskStep_iterate`,
  `rmspropZeroMaskStep_iterate`, `rmspropZeroMaskStep_iterate_lt`.
-/

public section

namespace Papers.arxiv_2607_24518

open Matrix
open scoped Matrix.Norms.Frobenius

/-! ## 1. Euclidean Clamp Projection and Projected First-Order Steps -/

/-- Element-wise Euclidean clamp projection $[A]_+ = \max(A, 0)$ onto the non-negative orthant. -/
def clampMatrix {m n : Type*} (A : Matrix m n ℝ) : Matrix m n ℝ := Matrix.of fun i j ↦ max (A i j) 0
theorem clampMatrix_def {m n : Type*} (A : Matrix m n ℝ) :
    clampMatrix A = Matrix.of fun i j ↦ max (A i j) 0 := by rfl
@[simp, grind =] theorem clampMatrix_apply {m n : Type*} (A : Matrix m n ℝ) (i : m) (j : n) :
    clampMatrix A i j = max (A i j) 0 := by rfl

/-- The clamped matrix $[A]_+$ is entrywise non-negative. -/
theorem isEntrywiseNonneg_clampMatrix {m n : Type*} (A : Matrix m n ℝ) :
    (clampMatrix A).IsEntrywiseNonneg :=
  Matrix.isEntrywiseNonneg_iff.mpr fun i j ↦ le_max_right (A i j) 0

/-- The clamp projection fixes every entrywise non-negative matrix. -/
theorem clampMatrix_eq_self_of_isEntrywiseNonneg {m n : Type*} {A : Matrix m n ℝ}
    (hA : A.IsEntrywiseNonneg) : clampMatrix A = A := by
  ext i j; exact max_eq_left (Matrix.isEntrywiseNonneg_iff.mp hA i j)

/-- The clamp projection is idempotent. -/
@[simp, grind =] theorem clampMatrix_idem {m n : Type*} (A : Matrix m n ℝ) :
    clampMatrix (clampMatrix A) = clampMatrix A :=
  clampMatrix_eq_self_of_isEntrywiseNonneg (isEntrywiseNonneg_clampMatrix A)

/-- Clamping the zero matrix returns the zero matrix. -/
@[simp, grind =] theorem clampMatrix_zero {m n : Type*} : clampMatrix (0 : Matrix m n ℝ) = 0 :=
  clampMatrix_eq_self_of_isEntrywiseNonneg Matrix.isEntrywiseNonneg_zero

private theorem clamp_scalar_pythagoras (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    (a - max a 0) ^ 2 + (max a 0 - b) ^ 2 ≤ (a - b) ^ 2 := by
  by_cases ha : 0 ≤ a
  · rw [max_eq_left ha]; linarith
  · push Not at ha; rw [max_eq_right (le_of_lt ha)]; nlinarith

private theorem frobeniusNormSq_sub_clampMatrix_add_le {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) {B : Matrix m n ℝ} (hB : B.IsEntrywiseNonneg) :
    ‖A - clampMatrix A‖ ^ 2 + ‖clampMatrix A - B‖ ^ 2 ≤ ‖A - B‖ ^ 2 := by
  rw [frobeniusNormSq_eq_sum_sq, frobeniusNormSq_eq_sum_sq, frobeniusNormSq_eq_sum_sq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun j _ ↦ ?_
  simpa only [Matrix.sub_apply, clampMatrix_apply] using
    clamp_scalar_pythagoras (A i j) (Matrix.isEntrywiseNonneg_iff.mp hB i j)

/-- Squared Frobenius projection optimality of `clampMatrix` over $B \ge 0$. -/
theorem frobeniusNormSq_sub_clampMatrix_le {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) {B : Matrix m n ℝ} (hB : B.IsEntrywiseNonneg) :
    ‖A - clampMatrix A‖ ^ 2 ≤ ‖A - B‖ ^ 2 := by
  linarith [frobeniusNormSq_sub_clampMatrix_add_le A hB, sq_nonneg ‖clampMatrix A - B‖]

/-- Frobenius metric projection optimality of `clampMatrix` over $B \ge 0$. -/
theorem frobeniusNorm_sub_clampMatrix_le {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) {B : Matrix m n ℝ} (hB : B.IsEntrywiseNonneg) :
    ‖A - clampMatrix A‖ ≤ ‖A - B‖ := by
  nlinarith [frobeniusNormSq_sub_clampMatrix_le A hB,
    norm_nonneg (A - clampMatrix A), norm_nonneg (A - B)]

/-- Uniqueness of the Euclidean Frobenius projection onto the non-negative orthant. -/
theorem frobeniusNorm_sub_clampMatrix_eq_iff {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) {B : Matrix m n ℝ} (hB : B.IsEntrywiseNonneg) :
    ‖A - B‖ = ‖A - clampMatrix A‖ ↔ B = clampMatrix A := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hpyth := frobeniusNormSq_sub_clampMatrix_add_le A hB; rw [← heq] at hpyth
  have hzero := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg ‖clampMatrix A - B‖))
  exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm

/-- One step of Projected Gradient Descent: $H^{(t+1)} = [H^{(t)} - \eta \nabla_H f(H^{(t)})]_+$. -/
def pgdStep {n k : Type*} [Fintype n] [Fintype k] (S : Matrix n n ℝ) (H : Matrix n k ℝ) (η : ℝ) :
    Matrix n k ℝ := clampMatrix (H - η • symnmfGrad S H)
theorem pgdStep_def {n k : Type*} [Fintype n] [Fintype k] (S : Matrix n n ℝ) (H : Matrix n k ℝ)
    (η : ℝ) : pgdStep S H η = clampMatrix (H - η • symnmfGrad S H) := by rfl
@[simp, grind =] theorem pgdStep_apply {n k : Type*} [Fintype n] [Fintype k] (S : Matrix n n ℝ)
    (H : Matrix n k ℝ) (η : ℝ) (i : n) (j : k) :
    pgdStep S H η i j = max (H i j - η * symnmfGrad S H i j) 0 := by rfl

/-- Every Projected Gradient Descent iterate is entrywise non-negative. -/
theorem isEntrywiseNonneg_pgdStep {n k : Type*} [Fintype n] [Fintype k] (S : Matrix n n ℝ)
    (H : Matrix n k ℝ) (η : ℝ) : (pgdStep S H η).IsEntrywiseNonneg :=
  isEntrywiseNonneg_clampMatrix _

/-- Armijo backtracking sufficient-decrease condition for Projected Gradient Descent. -/
def SatisfiesArmijo {n k : Type*} [Fintype n] [Fintype k] (S : Matrix n n ℝ) (H : Matrix n k ℝ)
    (η c : ℝ) : Prop := symnmfLoss S (pgdStep S H η) ≤ symnmfLoss S H - c * η * ‖symnmfGrad S H‖ ^ 2
theorem satisfiesArmijo_def {n k : Type*} [Fintype n] [Fintype k] (S : Matrix n n ℝ)
    (H : Matrix n k ℝ) (η c : ℝ) : SatisfiesArmijo S H η c =
      (symnmfLoss S (pgdStep S H η) ≤ symnmfLoss S H - c * η * ‖symnmfGrad S H‖ ^ 2) := by rfl
@[simp, grind =] theorem satisfiesArmijo_iff {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) (H : Matrix n k ℝ) (η c : ℝ) : SatisfiesArmijo S H η c ↔
      symnmfLoss S (pgdStep S H η) ≤ symnmfLoss S H - c * η * ‖symnmfGrad S H‖ ^ 2 := by rfl

/-- Any Armijo step with $c \ge 0$ and $\eta \ge 0$ monotonically decreases `symnmfLoss`. -/
theorem symnmfLoss_pgdStep_le_of_satisfiesArmijo {n k : Type*} [Fintype n] [Fintype k]
    {S : Matrix n n ℝ} {H : Matrix n k ℝ} {η c : ℝ} (hη : 0 ≤ η) (hc : 0 ≤ c)
    (harm : SatisfiesArmijo S H η c) : symnmfLoss S (pgdStep S H η) ≤ symnmfLoss S H := by
  rw [satisfiesArmijo_iff] at harm
  linarith [mul_nonneg (mul_nonneg hc hη) (sq_nonneg ‖symnmfGrad S H‖)]

/-- APG/FISTA momentum parameter update $\tau_{t+1} = \frac{1}{2}(1 + \sqrt{1 + 4\tau_t^2})$. -/
noncomputable def fistaTauStep (τ : ℝ) : ℝ := (1 + Real.sqrt (1 + 4 * τ ^ 2)) / 2
theorem fistaTauStep_def (τ : ℝ) : fistaTauStep τ = (1 + Real.sqrt (1 + 4 * τ ^ 2)) / 2 := by rfl

/-- For $\tau \ge 1$, the APG/FISTA momentum update satisfies $1 < \tau_{t+1}$. -/
theorem one_lt_fistaTauStep {τ : ℝ} (hτ : 1 ≤ τ) : 1 < fistaTauStep τ := by
  rw [fistaTauStep_def]
  linarith [(Real.lt_sqrt (by norm_num)).mpr (by nlinarith : (1 : ℝ) ^ 2 < 1 + 4 * τ ^ 2)]

/-- Defining quadratic recurrence of APG/FISTA: $\tau_{t+1}^2 - \tau_{t+1} = \tau_t^2$. -/
theorem fistaTauStep_sq_sub (τ : ℝ) : (fistaTauStep τ) ^ 2 - fistaTauStep τ = τ ^ 2 := by
  rw [fistaTauStep_def]; linarith [Real.sq_sqrt (by positivity : 0 ≤ 1 + 4 * τ ^ 2)]

/-! ## 2. Family 1: Dampened Multiplicative Updates, Trace-Norm Regularization & Mirror Descent -/

/-- One step of the dampened Multiplicative Update (MU) rule. -/
noncomputable def muStep {n k : Type*} [Fintype n] [Fintype k] (S : Matrix n n ℝ)
    (H : Matrix n k ℝ) (ε : ℝ) : Matrix n k ℝ :=
  Matrix.of fun i j ↦ (1 / 2 : ℝ) * H i j * (1 + (S * H) i j / ((H * (Hᵀ * H)) i j + ε))
theorem muStep_def {n k : Type*} [Fintype n] [Fintype k] (S : Matrix n n ℝ) (H : Matrix n k ℝ)
    (ε : ℝ) : muStep S H ε = Matrix.of fun i j ↦
      (1 / 2 : ℝ) * H i j * (1 + (S * H) i j / ((H * (Hᵀ * H)) i j + ε)) := by rfl
@[simp, grind =] theorem muStep_apply {n k : Type*} [Fintype n] [Fintype k] (S : Matrix n n ℝ)
    (H : Matrix n k ℝ) (ε : ℝ) (i : n) (j : k) : muStep S H ε i j =
      (1 / 2 : ℝ) * H i j * (1 + (S * H) i j / ((H * (Hᵀ * H)) i j + ε)) := by rfl

/-- Dampened MU preserves non-negativity when $S, H \ge 0$ and $\varepsilon > 0$. -/
theorem isEntrywiseNonneg_muStep {n k : Type*} [Fintype n] [Fintype k] {S : Matrix n n ℝ}
    {H : Matrix n k ℝ} {ε : ℝ} (hS : S.IsEntrywiseNonneg) (hH : H.IsEntrywiseNonneg)
    (hε : 0 < ε) : (muStep S H ε).IsEntrywiseNonneg := by
  rw [Matrix.isEntrywiseNonneg_iff]; intro i j; rw [muStep_apply]
  have hSH := Matrix.isEntrywiseNonneg_iff.mp (hS.mul hH) i j
  have hHHH := Matrix.isEntrywiseNonneg_iff.mp (hH.mul (hH.transpose.mul hH)) i j
  have hdiv := div_nonneg hSH (le_of_lt (add_pos_of_nonneg_of_pos hHHH hε))
  exact mul_nonneg (mul_nonneg (by norm_num) (Matrix.isEntrywiseNonneg_iff.mp hH i j))
    (by linarith)

/-- Dampened MU preserves strict positivity when $S \ge 0$, $H > 0$, and $\varepsilon > 0$. -/
theorem isStrictlyPositive_muStep {n k : Type*} [Fintype n] [Fintype k] {S : Matrix n n ℝ}
    {H : Matrix n k ℝ} {ε : ℝ} (hS : S.IsEntrywiseNonneg) (hH : H.IsStrictlyPositive)
    (hε : 0 < ε) : (muStep S H ε).IsStrictlyPositive := by
  rw [Matrix.isStrictlyPositive_iff]; intro i j; rw [muStep_apply]
  have hH_nn := isEntrywiseNonneg_of_isStrictlyPositive hH
  have hSH := Matrix.isEntrywiseNonneg_iff.mp (hS.mul hH_nn) i j
  have hHHH := Matrix.isEntrywiseNonneg_iff.mp (hH_nn.mul (hH_nn.transpose.mul hH_nn)) i j
  have hdiv := div_nonneg hSH (le_of_lt (add_pos_of_nonneg_of_pos hHHH hε))
  exact mul_pos (mul_pos (by norm_num) (Matrix.isStrictlyPositive_iff.mp hH i j))
    (by linarith)

/-- Zero-pinning of Multiplicative Updates: any zero entry $H_{ij} = 0$ remains zero. -/
theorem muStep_apply_eq_zero {n k : Type*} [Fintype n] [Fintype k] (S : Matrix n n ℝ)
    {H : Matrix n k ℝ} (ε : ℝ) {i : n} {j : k} (h0 : H i j = 0) :
    muStep S H ε i j = 0 := by simp [muStep_apply, h0]

/-- Asymptotic stationarity of `muStep` as $\varepsilon \to 0^+$ when $[\nabla_H f(H)]_{ij} = 0$
and $(H(H^\top H))_{ij} > 0$. -/
theorem tendsto_muStep_apply_of_grad_eq_zero {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) (H : Matrix n k ℝ) (i : n) (j : k)
    (hgrad : symnmfGrad S H i j = 0) (hpos : 0 < (H * (Hᵀ * H)) i j) :
    Filter.Tendsto (fun ε : ℝ ↦ muStep S H ε i j) (nhdsWithin 0 (Set.Ioi 0)) (nhds (H i j)) := by
  have heq : (S * H) i j = (H * (Hᵀ * H)) i j := by rw [symnmfGrad_apply] at hgrad; linarith
  have hcont : ContinuousAt
      (fun ε : ℝ ↦ (1 / 2 : ℝ) * H i j * (1 + (S * H) i j / ((H * (Hᵀ * H)) i j + ε))) 0 :=
    continuousAt_const.mul (continuousAt_const.add
      (continuousAt_const.div (continuousAt_const.add continuousAt_id) (by linarith)))
  have hval : (1 / 2 : ℝ) * H i j * (1 + (S * H) i j / ((H * (Hᵀ * H)) i j + 0)) = H i j := by
    rw [add_zero, heq, div_self (ne_of_gt hpos)]; ring
  have htend : Filter.Tendsto (fun ε : ℝ ↦ muStep S H ε i j) (nhds 0) (nhds (H i j)) := by
    simpa only [muStep_apply, hval] using hcont.tendsto
  exact htend.mono_left nhdsWithin_le_nhds

/-- Trace-norm scale-regularized SymNMF objective. -/
noncomputable def traceNormRegLoss {n k : Type*} [Fintype n] [Fintype k] (S : Matrix n n ℝ)
    (H : Matrix n k ℝ) (lam : ℝ) : ℝ := symnmfLoss S H + lam * (S.trace - ‖H‖ ^ 2) ^ 2
theorem traceNormRegLoss_def {n k : Type*} [Fintype n] [Fintype k] (S : Matrix n n ℝ)
    (H : Matrix n k ℝ) (lam : ℝ) :
    traceNormRegLoss S H lam = symnmfLoss S H + lam * (S.trace - ‖H‖ ^ 2) ^ 2 := by rfl

/-- For $\lambda \ge 0$, `traceNormRegLoss` is non-negative. -/
theorem traceNormRegLoss_nonneg {n k : Type*} [Fintype n] [Fintype k] (S : Matrix n n ℝ)
    (H : Matrix n k ℝ) {lam : ℝ} (hlam : 0 ≤ lam) : 0 ≤ traceNormRegLoss S H lam :=
  add_nonneg (symnmfLoss_nonneg S H) (mul_nonneg hlam (sq_nonneg _))

/-- When $\|H\|_F^2 = \mathrm{tr}(S)$, `traceNormRegLoss` equals `symnmfLoss`. -/
theorem traceNormRegLoss_eq_symnmfLoss_of_normSq_eq_trace {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) {H : Matrix n k ℝ} (lam : ℝ) (htr : ‖H‖ ^ 2 = S.trace) :
    traceNormRegLoss S H lam = symnmfLoss S H := by rw [traceNormRegLoss_def, htr, sub_self]; ring

/-- Exponentiated gradient (negative-entropy mirror descent) update. -/
noncomputable def expGradStep {n k : Type*} [Fintype n] [Fintype k] (S : Matrix n n ℝ)
    (H : Matrix n k ℝ) (η : ℝ) : Matrix n k ℝ :=
  Matrix.of fun i j ↦ H i j * Real.exp (-η * symnmfGrad S H i j)
theorem expGradStep_def {n k : Type*} [Fintype n] [Fintype k] (S : Matrix n n ℝ)
    (H : Matrix n k ℝ) (η : ℝ) :
    expGradStep S H η = Matrix.of fun i j ↦ H i j * Real.exp (-η * symnmfGrad S H i j) := by rfl
@[simp, grind =] theorem expGradStep_apply {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) (H : Matrix n k ℝ) (η : ℝ) (i : n) (j : k) :
    expGradStep S H η i j = H i j * Real.exp (-η * symnmfGrad S H i j) := by rfl

/-- Exponentiated gradient preserves entrywise strict positivity without projection. -/
theorem isStrictlyPositive_expGradStep {n k : Type*} [Fintype n] [Fintype k] (S : Matrix n n ℝ)
    {H : Matrix n k ℝ} (hH : H.IsStrictlyPositive) (η : ℝ) :
    (expGradStep S H η).IsStrictlyPositive :=
  Matrix.isStrictlyPositive_iff.mpr fun i j ↦
    mul_pos (Matrix.isStrictlyPositive_iff.mp hH i j) (Real.exp_pos _)

/-- Exponentiated gradient preserves entrywise non-negativity. -/
theorem isEntrywiseNonneg_expGradStep {n k : Type*} [Fintype n] [Fintype k] (S : Matrix n n ℝ)
    {H : Matrix n k ℝ} (hH : H.IsEntrywiseNonneg) (η : ℝ) :
    (expGradStep S H η).IsEntrywiseNonneg :=
  Matrix.isEntrywiseNonneg_iff.mpr fun i j ↦
    mul_nonneg (Matrix.isEntrywiseNonneg_iff.mp hH i j) (le_of_lt (Real.exp_pos _))

/-- Fixed-point characterization of exponentiated gradient on positive entries. -/
theorem expGradStep_apply_eq_self_iff {n k : Type*} [Fintype n] [Fintype k] (S : Matrix n n ℝ)
    {H : Matrix n k ℝ} {η : ℝ} {i : n} {j : k} (hH : 0 < H i j) (hη : η ≠ 0) :
    expGradStep S H η i j = H i j ↔ symnmfGrad S H i j = 0 := by
  rw [expGradStep_apply]; refine ⟨fun h ↦ ?_, fun hg ↦ by rw [hg]; simp⟩
  have hexp : Real.exp (-η * symnmfGrad S H i j) = Real.exp 0 := by
    rw [Real.exp_zero]; exact mul_left_cancel₀ (ne_of_gt hH) (by linarith)
  exact (mul_eq_zero.mp (Real.exp_injective hexp)).resolve_left (neg_ne_zero.mpr hη)

/-! ## 3. Softplus Reparameterization (LogSpace) -/

/-- Algebraic identity equating $\frac{e^x}{1 + e^x}$ with `Real.sigmoid x`. -/
theorem exp_div_one_add_exp_eq_sigmoid (x : ℝ) :
    Real.exp x / (1 + Real.exp x) = Real.sigmoid x := by
  rw [Real.sigmoid_def, Real.exp_neg]; have := Real.exp_pos x
  have : 0 < 1 + Real.exp x := by linarith
  field_simp; ring

/-- The derivative of `Real.softplus` at $x$ is `Real.sigmoid x`. -/
theorem hasDerivAt_softplus_sigmoid (x : ℝ) : HasDerivAt Real.softplus (Real.sigmoid x) x :=
  exp_div_one_add_exp_eq_sigmoid x ▸ Real.hasDerivAt_softplus x

/-- Entrywise softplus reparameterization $H = \mathrm{softplus}(\Theta)$. -/
noncomputable def softplusMatrix {m n : Type*} (Θ : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ Real.softplus (Θ i j)
theorem softplusMatrix_def {m n : Type*} (Θ : Matrix m n ℝ) :
    softplusMatrix Θ = Matrix.of fun i j ↦ Real.softplus (Θ i j) := by rfl
@[simp, grind =] theorem softplusMatrix_apply {m n : Type*} (Θ : Matrix m n ℝ) (i : m) (j : n) :
    softplusMatrix Θ i j = Real.softplus (Θ i j) := by rfl

/-- The softplus-reparameterized matrix is entrywise strictly positive. -/
theorem isStrictlyPositive_softplusMatrix {m n : Type*} (Θ : Matrix m n ℝ) :
    (softplusMatrix Θ).IsStrictlyPositive :=
  Matrix.isStrictlyPositive_iff.mpr fun i j ↦ Real.softplus_pos (Θ i j)

/-- The softplus-reparameterized matrix is entrywise non-negative. -/
theorem isEntrywiseNonneg_softplusMatrix {m n : Type*} (Θ : Matrix m n ℝ) :
    (softplusMatrix Θ).IsEntrywiseNonneg :=
  isEntrywiseNonneg_of_isStrictlyPositive (isStrictlyPositive_softplusMatrix Θ)

/-- The LogSpace parameter-space gradient. -/
noncomputable def logspaceGrad {n k : Type*} [Fintype n] [Fintype k] (S : Matrix n n ℝ)
    (Θ : Matrix n k ℝ) : Matrix n k ℝ :=
  Matrix.of fun i j ↦ symnmfGrad S (softplusMatrix Θ) i j * Real.sigmoid (Θ i j)
theorem logspaceGrad_def {n k : Type*} [Fintype n] [Fintype k] (S : Matrix n n ℝ)
    (Θ : Matrix n k ℝ) : logspaceGrad S Θ =
      Matrix.of fun i j ↦ symnmfGrad S (softplusMatrix Θ) i j * Real.sigmoid (Θ i j) := by rfl
@[simp, grind =] theorem logspaceGrad_apply {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) (Θ : Matrix n k ℝ) (i : n) (j : k) :
    logspaceGrad S Θ i j = symnmfGrad S (softplusMatrix Θ) i j * Real.sigmoid (Θ i j) := by rfl

/-- Exact coordinate chain rule for the softplus-reparameterized SymNMF objective. -/
theorem hasDerivAt_symnmfLoss_softplusMatrix_coord {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] {S : Matrix n n ℝ} (hS : S.IsSymm) (Θ : Matrix n k ℝ)
    (i : n) (j : k) :
    HasDerivAt (fun t : ℝ ↦ symnmfLoss S (softplusMatrix (Θ + t • Matrix.single i j 1)))
      (logspaceGrad S Θ i j) 0 := by
  let g : ℝ → ℝ := fun t ↦ Real.softplus (Θ i j + t) - Real.softplus (Θ i j)
  have hg0 : g 0 = 0 := by simp [g]
  have hmat : ∀ t : ℝ, softplusMatrix (Θ + t • Matrix.single i j 1) =
      softplusMatrix Θ + g t • Matrix.single i j 1 := fun t ↦ by
    ext i' j'; simp only [softplusMatrix_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.single_apply, smul_eq_mul]
    by_cases h : i' = i ∧ j' = j
    · rcases h with ⟨rfl, rfl⟩; simp [g]
    · have h' : ¬(i = i' ∧ j = j') := fun ⟨hi, hj⟩ ↦ h ⟨hi.symm, hj.symm⟩; simp [h']
  have houter : HasDerivAt (fun u : ℝ ↦ symnmfLoss S (softplusMatrix Θ + u • Matrix.single i j 1))
      (symnmfGrad S (softplusMatrix Θ) i j) (g 0) := by
    rw [hg0]; exact hasDerivAt_symnmfLoss_coord hS (softplusMatrix Θ) i j
  have hinner : HasDerivAt g (Real.sigmoid (Θ i j)) 0 := by
    have hsp : HasDerivAt Real.softplus (Real.sigmoid (Θ i j)) (Θ i j + 0) := by
      rw [add_zero]; exact hasDerivAt_softplus_sigmoid (Θ i j)
    have h2 := hsp.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (Θ i j))
    rw [mul_one] at h2; exact h2.sub_const (Real.softplus (Θ i j))
  have hcomp := houter.comp (0 : ℝ) hinner
  have hfun : ((fun u : ℝ ↦ symnmfLoss S (softplusMatrix Θ + u • Matrix.single i j 1)) ∘ g) =
      (fun t : ℝ ↦ symnmfLoss S (softplusMatrix (Θ + t • Matrix.single i j 1))) := by
    funext t; dsimp [Function.comp]; rw [hmat t]
  rwa [hfun, ← logspaceGrad_apply S Θ i j] at hcomp

/-! ## 4. Coupled Two-Factor Splitting, HALS Column Update, and ADMM -/

/-- Coupled two-factor splitting objective $\|S - W H^\top\|_F^2 + \alpha \|H - W\|_F^2$. -/
noncomputable def coupledBilinearLoss {n k : Type*} [Fintype n] [Fintype k] (S : Matrix n n ℝ)
    (W H : Matrix n k ℝ) (α : ℝ) : ℝ := ‖S - W * Hᵀ‖ ^ 2 + α * ‖H - W‖ ^ 2
theorem coupledBilinearLoss_def {n k : Type*} [Fintype n] [Fintype k] (S : Matrix n n ℝ)
    (W H : Matrix n k ℝ) (α : ℝ) :
    coupledBilinearLoss S W H α = ‖S - W * Hᵀ‖ ^ 2 + α * ‖H - W‖ ^ 2 := by rfl

/-- Along the consensus diagonal $W = H$, `coupledBilinearLoss` recovers `symnmfLoss`. -/
@[simp, grind =] theorem coupledBilinearLoss_self {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) (H : Matrix n k ℝ) (α : ℝ) :
    coupledBilinearLoss S H H α = symnmfLoss S H := by
  simp [coupledBilinearLoss_def, symnmfLoss_def]

private theorem quad_proj_sub_ge_sq {c : ℝ} (hc : 0 < c) (b : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    c * (x - max (b / c) 0) ^ 2 ≤
      (c * x ^ 2 - 2 * b * x) - (c * (max (b / c) 0) ^ 2 - 2 * b * max (b / c) 0) := by
  by_cases hb : b ≤ 0
  · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hb (le_of_lt hc))]; nlinarith
  · push Not at hb; rw [max_eq_left (div_nonneg (le_of_lt hb) (le_of_lt hc))]
    have hident : (c * x ^ 2 - 2 * b * x) - (c * (b / c) ^ 2 - 2 * b * (b / c)) =
        c * (x - b / c) ^ 2 := by have hc0 : c ≠ 0 := ne_of_gt hc; field_simp; ring
    linarith

/-- Single-column HALS subproblem objective $\|R - w h^\top\|_F^2 + \alpha \|h - w\|_2^2$. -/
noncomputable def halsColObj {n : Type*} [Fintype n] (R : Matrix n n ℝ) (w : n → ℝ) (α : ℝ)
    (h : n → ℝ) : ℝ := ‖R - Matrix.of (fun i q ↦ w i * h q)‖ ^ 2 + α * ∑ q, (h q - w q) ^ 2
theorem halsColObj_def {n : Type*} [Fintype n] (R : Matrix n n ℝ) (w : n → ℝ) (α : ℝ)
    (h : n → ℝ) : halsColObj R w α h =
      ‖R - Matrix.of (fun i q ↦ w i * h q)‖ ^ 2 + α * ∑ q, (h q - w q) ^ 2 := by rfl

/-- Closed-form HALS single-column non-negative least-squares update. -/
noncomputable def halsColUpdate {n : Type*} [Fintype n] (R : Matrix n n ℝ) (w : n → ℝ) (α : ℝ) :
    n → ℝ := fun q ↦ max (((Rᵀ *ᵥ w) q + α * w q) / ((w ⬝ᵥ w) + α)) 0
theorem halsColUpdate_def {n : Type*} [Fintype n] (R : Matrix n n ℝ) (w : n → ℝ) (α : ℝ) :
    halsColUpdate R w α = fun q ↦ max (((Rᵀ *ᵥ w) q + α * w q) / ((w ⬝ᵥ w) + α)) 0 := by rfl
@[simp, grind =] theorem halsColUpdate_apply {n : Type*} [Fintype n] (R : Matrix n n ℝ)
    (w : n → ℝ) (α : ℝ) (q : n) :
    halsColUpdate R w α q = max (((Rᵀ *ᵥ w) q + α * w q) / ((w ⬝ᵥ w) + α)) 0 := by rfl

/-- Every coordinate of `halsColUpdate` is non-negative. -/
theorem halsColUpdate_nonneg {n : Type*} [Fintype n] (R : Matrix n n ℝ) (w : n → ℝ) (α : ℝ)
    (q : n) : 0 ≤ halsColUpdate R w α q := le_max_right _ 0

private def halsCoordTerm {n : Type*} [Fintype n] (R : Matrix n n ℝ) (w : n → ℝ) (α : ℝ) (q : n)
    (x : ℝ) : ℝ := ((w ⬝ᵥ w) + α) * x ^ 2 - 2 * ((Rᵀ *ᵥ w) q + α * w q) * x
private theorem halsColObj_expand {n : Type*} [Fintype n] (R : Matrix n n ℝ) (w : n → ℝ) (α : ℝ)
    (h : n → ℝ) :
    halsColObj R w α h = ‖R‖ ^ 2 + α * (∑ q, (w q) ^ 2) + ∑ q, halsCoordTerm R w α q (h q) := by
  rw [halsColObj_def, frobeniusNormSq_eq_sum_sq, frobeniusNormSq_eq_sum_sq]
  simp only [Matrix.sub_apply, Matrix.of_apply, halsCoordTerm]
  have h1 : (∑ i : n, ∑ q : n, (R i q - w i * h q) ^ 2) = (∑ i : n, ∑ q : n, (R i q) ^ 2) +
      ∑ q : n, ((w ⬝ᵥ w) * (h q) ^ 2 - 2 * (Rᵀ *ᵥ w) q * h q) := by
    rw [Finset.sum_comm (f := fun i q ↦ (R i q - w i * h q) ^ 2),
      Finset.sum_comm (f := fun i q ↦ (R i q) ^ 2), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
    rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : α * (∑ q : n, (h q - w q) ^ 2) =
      α * (∑ q : n, (w q) ^ 2) + ∑ q : n, (α * (h q) ^ 2 - 2 * (α * w q) * h q) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  have h3 : (∑ q : n, ((w ⬝ᵥ w) * (h q) ^ 2 - 2 * (Rᵀ *ᵥ w) q * h q)) +
      (∑ q : n, (α * (h q) ^ 2 - 2 * (α * w q) * h q)) =
      ∑ q : n, (((w ⬝ᵥ w) + α) * (h q) ^ 2 - 2 * ((Rᵀ *ᵥ w) q + α * w q) * h q) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun q _ ↦ by ring
  linarith
private theorem halsColObj_sub_ge {n : Type*} [Fintype n] (R : Matrix n n ℝ) (w : n → ℝ) {α : ℝ}
    (hpos : 0 < (w ⬝ᵥ w) + α) {h : n → ℝ} (hh : ∀ q, 0 ≤ h q) :
    ((w ⬝ᵥ w) + α) * (∑ q, (h q - halsColUpdate R w α q) ^ 2) ≤
      halsColObj R w α h - halsColObj R w α (halsColUpdate R w α) := by
  have hdiff : halsColObj R w α h - halsColObj R w α (halsColUpdate R w α) =
      ∑ q : n, (halsCoordTerm R w α q (h q) - halsCoordTerm R w α q (halsColUpdate R w α q)) := by
    have hsub := Finset.sum_sub_distrib (s := Finset.univ)
      (f := fun q : n ↦ halsCoordTerm R w α q (h q))
      (g := fun q : n ↦ halsCoordTerm R w α q (halsColUpdate R w α q))
    linarith [halsColObj_expand R w α h, halsColObj_expand R w α (halsColUpdate R w α), hsub]
  rw [hdiff, Finset.mul_sum]; refine Finset.sum_le_sum fun q _ ↦ ?_
  simpa only [halsCoordTerm, halsColUpdate_apply] using
    quad_proj_sub_ge_sq hpos ((Rᵀ *ᵥ w) q + α * w q) (hh q)

/-- Global optimality of `halsColUpdate` over $h \ge 0$ whenever $w^\top w + \alpha > 0$. -/
theorem halsColObj_halsColUpdate_le {n : Type*} [Fintype n] (R : Matrix n n ℝ) (w : n → ℝ)
    {α : ℝ} (hpos : 0 < (w ⬝ᵥ w) + α) {h : n → ℝ} (hh : ∀ q, 0 ≤ h q) :
    halsColObj R w α (halsColUpdate R w α) ≤ halsColObj R w α h := by
  have hnn : 0 ≤ ((w ⬝ᵥ w) + α) * ∑ q : n, (h q - halsColUpdate R w α q) ^ 2 :=
    mul_nonneg (le_of_lt hpos) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith [halsColObj_sub_ge R w hpos hh]

/-- Uniqueness of the HALS single-column minimizer over $h \ge 0$ when $w^\top w + \alpha > 0$. -/
theorem halsColObj_eq_min_iff {n : Type*} [Fintype n] (R : Matrix n n ℝ) (w : n → ℝ) {α : ℝ}
    (hpos : 0 < (w ⬝ᵥ w) + α) {h : n → ℝ} (hh : ∀ q, 0 ≤ h q) :
    halsColObj R w α h = halsColObj R w α (halsColUpdate R w α) ↔ h = halsColUpdate R w α := by
  refine ⟨fun heq ↦ ?_, fun h_eq ↦ by rw [h_eq]⟩
  have hge := halsColObj_sub_ge R w hpos hh; rw [heq, sub_self] at hge
  have hnn : 0 ≤ ∑ q : n, (h q - halsColUpdate R w α q) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hzero : ∑ q : n, (h q - halsColUpdate R w α q) ^ 2 = 0 := by nlinarith
  ext q; exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    sq_nonneg _).mp hzero q (Finset.mem_univ q)))

/-- Augmented Lagrangian $H$-subproblem objective of ADMM. -/
noncomputable def admmSubproblemObj {n k : Type*} [Fintype n] [Fintype k] (S : Matrix n n ℝ)
    (W U : Matrix n k ℝ) (ρ : ℝ) (H : Matrix n k ℝ) : ℝ :=
  ‖S - H * Wᵀ‖ ^ 2 + (ρ / 2) * ‖H - (W - U)‖ ^ 2
theorem admmSubproblemObj_def {n k : Type*} [Fintype n] [Fintype k] (S : Matrix n n ℝ)
    (W U : Matrix n k ℝ) (ρ : ℝ) (H : Matrix n k ℝ) :
    admmSubproblemObj S W U ρ H = ‖S - H * Wᵀ‖ ^ 2 + (ρ / 2) * ‖H - (W - U)‖ ^ 2 := by rfl

/-- Normal-equation matrix $2 W^\top W + \rho I_k$ inverted in the ADMM $H$-update. -/
def admmSystemMatrix {n k : Type*} [Fintype n] [DecidableEq k] (W : Matrix n k ℝ) (ρ : ℝ) :
    Matrix k k ℝ := (2 : ℝ) • (Wᵀ * W) + ρ • (1 : Matrix k k ℝ)
theorem admmSystemMatrix_def {n k : Type*} [Fintype n] [DecidableEq k] (W : Matrix n k ℝ)
    (ρ : ℝ) : admmSystemMatrix W ρ = (2 : ℝ) • (Wᵀ * W) + ρ • (1 : Matrix k k ℝ) := by rfl

/-- For $\rho > 0$, the ADMM system matrix $2 W^\top W + \rho I_k$ is positive definite. -/
theorem posDef_admmSystemMatrix {n k : Type*} [Fintype n] [Finite k] [DecidableEq k]
    (W : Matrix n k ℝ) {ρ : ℝ} (hρ : 0 < ρ) : (admmSystemMatrix W ρ).PosDef := by
  cases nonempty_fintype k
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, admmSystemMatrix_def,
      Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_one]
  · simp only [star_trivial, admmSystemMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hWx : x ⬝ᵥ ((Wᵀ * W) *ᵥ x) = ∑ i : n, (W *ᵥ x) i ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm
    rcases Function.ne_iff.mp hx with ⟨j, hj⟩
    have hxx_pos : 0 < x ⬝ᵥ x := lt_of_lt_of_le (sq_pos_of_ne_zero hj) (by
      simpa only [dotProduct, sq] using Finset.single_le_sum (fun j' _ ↦ mul_self_nonneg (x j'))
        (Finset.mem_univ j))
    rw [hWx]; nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ((W *ᵥ x) i)]

/-- For $\rho > 0$, the ADMM system matrix $2 W^\top W + \rho I_k$ is invertible (`IsUnit`). -/
theorem isUnit_admmSystemMatrix {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (W : Matrix n k ℝ) {ρ : ℝ} (hρ : 0 < ρ) : IsUnit (admmSystemMatrix W ρ) := by
  exact (posDef_admmSystemMatrix W hρ).isUnit

/-- Closed-form ADMM $H$-update. -/
noncomputable def admmHStep {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (S : Matrix n n ℝ) (W U : Matrix n k ℝ) (ρ : ℝ) : Matrix n k ℝ :=
  ((2 : ℝ) • (S * W) + ρ • (W - U)) * (admmSystemMatrix W ρ)⁻¹
theorem admmHStep_def {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] (S : Matrix n n ℝ)
    (W U : Matrix n k ℝ) (ρ : ℝ) :
    admmHStep S W U ρ = ((2 : ℝ) • (S * W) + ρ • (W - U)) * (admmSystemMatrix W ρ)⁻¹ := by rfl

/-- For $\rho > 0$, `admmHStep` solves $H^{(t+1)}(2 W^\top W + \rho I_k) = 2 S W + \rho(W - U)$. -/
theorem admmHStep_mul_admmSystemMatrix {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (S : Matrix n n ℝ) (W U : Matrix n k ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    admmHStep S W U ρ * admmSystemMatrix W ρ = (2 : ℝ) • (S * W) + ρ • (W - U) := by
  rw [admmHStep_def]; exact Matrix.nonsing_inv_mul_cancel_right (admmSystemMatrix W ρ) _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_admmSystemMatrix W hρ))

/-- Closed-form ADMM clamped auxiliary update $W^{(t+1)} = [H^{(t+1)} + U^{(t)}]_+$. -/
def admmWStep {n k : Type*} (H_next U : Matrix n k ℝ) : Matrix n k ℝ := clampMatrix (H_next + U)
theorem admmWStep_def {n k : Type*} (H_next U : Matrix n k ℝ) :
    admmWStep H_next U = clampMatrix (H_next + U) := by rfl
@[simp, grind =] theorem admmWStep_apply {n k : Type*} (H_next U : Matrix n k ℝ) (i : n) (j : k) :
    admmWStep H_next U i j = max (H_next i j + U i j) 0 := by rfl
/-- The ADMM auxiliary factor $W^{(t+1)}$ is entrywise non-negative. -/
theorem isEntrywiseNonneg_admmWStep {n k : Type*} (H_next U : Matrix n k ℝ) :
    (admmWStep H_next U).IsEntrywiseNonneg := isEntrywiseNonneg_clampMatrix _
/-- Scaled dual ascent step of ADMM: $U^{(t+1)} = U^{(t)} + H^{(t+1)} - W^{(t+1)}$. -/
def admmUStep {n k : Type*} (U H_next W_next : Matrix n k ℝ) : Matrix n k ℝ := U + H_next - W_next
theorem admmUStep_def {n k : Type*} (U H_next W_next : Matrix n k ℝ) :
    admmUStep U H_next W_next = U + H_next - W_next := by rfl
@[simp, grind =] theorem admmUStep_apply {n k : Type*} (U H_next W_next : Matrix n k ℝ)
    (i : n) (j : k) : admmUStep U H_next W_next i j = U i j + H_next i j - W_next i j := by rfl

private theorem trace_admmSystemMatrix_quad {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (W Δ : Matrix n k ℝ) (ρ : ℝ) :
    (1 / 2 : ℝ) * (Δ * admmSystemMatrix W ρ * Δᵀ).trace = ‖Δ * Wᵀ‖ ^ 2 + (ρ / 2) * ‖Δ‖ ^ 2 := by
  rw [admmSystemMatrix_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  have h1 : (Δ * (Wᵀ * W) * Δᵀ).trace = ‖Δ * Wᵀ‖ ^ 2 := by
    rw [frobeniusNormSq_eq_trace_mul_transpose (Δ * Wᵀ)]
    congr 1; simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [h1, ← frobeniusNormSq_eq_trace_mul_transpose Δ]; ring
private theorem trace_transpose_mul_transpose {n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix n n ℝ) (B C : Matrix n k ℝ) : (Aᵀ * (B * Cᵀ)).trace = ((A * C) * Bᵀ).trace := by
  rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_transpose,
    Matrix.trace_mul_comm (C * Bᵀ) A, ← Matrix.mul_assoc]

/-- Exact quadratic completion of the ADMM $H$-subproblem objective around `admmHStep`. -/
theorem admmSubproblemObj_eq_add_quad {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (S : Matrix n n ℝ) (W U : Matrix n k ℝ) {ρ : ℝ} (hρ : 0 < ρ) (H : Matrix n k ℝ) :
    admmSubproblemObj S W U ρ H =
      admmSubproblemObj S W U ρ (admmHStep S W U ρ) + (1 / 2 : ℝ) *
        ((H - admmHStep S W U ρ) * admmSystemMatrix W ρ * (H - admmHStep S W U ρ)ᵀ).trace := by
  let H_star : Matrix n k ℝ := admmHStep S W U ρ
  let Δ : Matrix n k ℝ := H - H_star
  change admmSubproblemObj S W U ρ H =
    admmSubproblemObj S W U ρ H_star + (1 / 2 : ℝ) * (Δ * admmSystemMatrix W ρ * Δᵀ).trace
  rw [trace_admmSystemMatrix_quad W Δ ρ, admmSubproblemObj_def, admmSubproblemObj_def]
  have h1 : S - H * Wᵀ = (S - H_star * Wᵀ) - Δ * Wᵀ := by dsimp [Δ]; rw [Matrix.sub_mul]; abel
  have h2 : H - (W - U) = (H_star - (W - U)) + Δ := by dsimp [Δ]; abel
  rw [h1, h2, frobeniusNormSq_sub (S - H_star * Wᵀ) (Δ * Wᵀ),
    frobeniusNormSq_add (H_star - (W - U)) Δ]
  have hcross1 : ((S - H_star * Wᵀ)ᵀ * (Δ * Wᵀ)).trace =
      ((S * W - H_star * (Wᵀ * W)) * Δᵀ).trace := by
    rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_sub,
      trace_transpose_mul_transpose S Δ W, trace_transpose_mul_transpose (H_star * Wᵀ) Δ W,
      Matrix.mul_assoc H_star Wᵀ W, ← Matrix.trace_sub, ← Matrix.sub_mul]
  have hcross2 : ((H_star - (W - U))ᵀ * Δ).trace = ((H_star - (W - U)) * Δᵀ).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.trace_mul_comm]
  have h_opt := admmHStep_mul_admmSystemMatrix S W U hρ
  have hnormal : (2 : ℝ) • (S * W - H_star * (Wᵀ * W)) - ρ • (H_star - (W - U)) = 0 := by
    rw [admmSystemMatrix_def, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_one] at h_opt
    ext i j; have hij := congrFun (congrFun h_opt i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply, H_star] at hij ⊢; linarith
  have hzero_trace :
      2 * ((S - H_star * Wᵀ)ᵀ * (Δ * Wᵀ)).trace - ρ * ((H_star - (W - U))ᵀ * Δ).trace = 0 := by
    rw [hcross1, hcross2]
    have hcomb : (((2 : ℝ) • (S * W - H_star * (Wᵀ * W)) - ρ • (H_star - (W - U))) * Δᵀ).trace =
        2 * ((S * W - H_star * (Wᵀ * W)) * Δᵀ).trace - ρ * ((H_star - (W - U)) * Δᵀ).trace := by
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_sub,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    rw [← hcomb, hnormal, Matrix.zero_mul, Matrix.trace_zero]
  linarith

/-- Global optimality of `admmHStep` for the ADMM $H$-subproblem when $\rho > 0$. -/
theorem admmSubproblemObj_admmHStep_le {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (S : Matrix n n ℝ) (W U : Matrix n k ℝ) {ρ : ℝ} (hρ : 0 < ρ) (H : Matrix n k ℝ) :
    admmSubproblemObj S W U ρ (admmHStep S W U ρ) ≤ admmSubproblemObj S W U ρ H := by
  rw [admmSubproblemObj_eq_add_quad S W U hρ H, trace_admmSystemMatrix_quad]
  linarith [sq_nonneg ‖(H - admmHStep S W U ρ) * Wᵀ‖,
    mul_nonneg (div_nonneg (le_of_lt hρ) (by norm_num : (0 : ℝ) ≤ 2))
      (sq_nonneg ‖H - admmHStep S W U ρ‖)]

/-- Unique global minimization of `admmSubproblemObj` by `admmHStep` when $\rho > 0$. -/
theorem admmSubproblemObj_min_iff {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (S : Matrix n n ℝ) (W U : Matrix n k ℝ) {ρ : ℝ} (hρ : 0 < ρ) (H : Matrix n k ℝ) :
    admmSubproblemObj S W U ρ (admmHStep S W U ρ) ≤ admmSubproblemObj S W U ρ H ∧
      (admmSubproblemObj S W U ρ H = admmSubproblemObj S W U ρ (admmHStep S W U ρ) ↔
        H = admmHStep S W U ρ) := by
  refine ⟨admmSubproblemObj_admmHStep_le S W U hρ H, ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩⟩
  rw [admmSubproblemObj_eq_add_quad S W U hρ H, trace_admmSystemMatrix_quad] at heq
  have h1 := sq_nonneg ‖(H - admmHStep S W U ρ) * Wᵀ‖; have h2 := sq_nonneg ‖H - admmHStep S W U ρ‖
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith)))

/-! ## 5. Entry-Stochastic Unbiasedness, AdaptGrow, Sketch Bias, Dual Averaging & Zero-Masking -/

/-- Per-entry squared reconstruction loss $f_{ij}(H) = (S_{ij} - (H H^\top)_{ij})^2$. -/
def symnmfEntryLoss {n k : Type*} [Fintype k] (S : Matrix n n ℝ) (H : Matrix n k ℝ)
    (i j : n) : ℝ := (S i j - (H * Hᵀ) i j) ^ 2
theorem symnmfEntryLoss_def {n k : Type*} [Fintype k] (S : Matrix n n ℝ) (H : Matrix n k ℝ)
    (i j : n) : symnmfEntryLoss S H i j = (S i j - (H * Hᵀ) i j) ^ 2 := by rfl
/-- Summing the per-entry squared residuals over all $(i, j)$ recovers `symnmfLoss`. -/
theorem sum_symnmfEntryLoss_eq_symnmfLoss {n k : Type*} [Fintype n] [Fintype k]
    (S : Matrix n n ℝ) (H : Matrix n k ℝ) :
    (∑ i : n, ∑ j : n, symnmfEntryLoss S H i j) = symnmfLoss S H := by
  rw [symnmfLoss_def, frobeniusNormSq_eq_sum_sq]; rfl

/-- Per-pair entry-stochastic gradient contribution at a sampled pair $(i, j) \in n \times n$. -/
def entryPairGrad {n k : Type*} [Fintype k] [DecidableEq n] (S : Matrix n n ℝ) (H : Matrix n k ℝ)
    (i j : n) : Matrix n k ℝ :=
  Matrix.of fun r l ↦ (if r = i then 2 * ((H * Hᵀ) i j - S i j) * H j l else 0) +
    (if r = j then 2 * ((H * Hᵀ) i j - S i j) * H i l else 0)
theorem entryPairGrad_def {n k : Type*} [Fintype k] [DecidableEq n] (S : Matrix n n ℝ)
    (H : Matrix n k ℝ) (i j : n) : entryPairGrad S H i j = Matrix.of fun r l ↦
      (if r = i then 2 * ((H * Hᵀ) i j - S i j) * H j l else 0) +
        (if r = j then 2 * ((H * Hᵀ) i j - S i j) * H i l else 0) := by rfl
@[simp, grind =] theorem entryPairGrad_apply {n k : Type*} [Fintype k] [DecidableEq n]
    (S : Matrix n n ℝ) (H : Matrix n k ℝ) (i j r : n) (l : k) : entryPairGrad S H i j r l =
      (if r = i then 2 * ((H * Hᵀ) i j - S i j) * H j l else 0) +
        (if r = j then 2 * ((H * Hᵀ) i j - S i j) * H i l else 0) := by rfl

/-- Exact unbiasedness of the entry-stochastic gradient estimator for symmetric $S$. -/
theorem sum_entryPairGrad_eq_symnmfGrad {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (H : Matrix n k ℝ) :
    (∑ i : n, ∑ j : n, entryPairGrad S H i j) = symnmfGrad S H := by
  ext r l; simp only [Matrix.sum_apply, entryPairGrad_apply, Finset.sum_add_distrib]
  have h1 : (∑ i : n, ∑ j : n, if r = i then 2 * ((H * Hᵀ) i j - S i j) * H j l else 0) =
      2 * (((H * Hᵀ) * H) r l - (S * H) r l) := by
    rw [Finset.sum_eq_single r]
    · simp only [↓reduceIte, Matrix.mul_apply]; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    · intro i _ hi; simp [Ne.symm hi]
    · intro hr; exact False.elim (hr (Finset.mem_univ r))
  have h2 : (∑ i : n, ∑ j : n, if r = j then 2 * ((H * Hᵀ) i j - S i j) * H i l else 0) =
      2 * (((H * Hᵀ) * H) r l - (S * H) r l) := by
    rw [Finset.sum_comm, Finset.sum_eq_single r]
    · have hHH_symm : ∀ i : n, (H * Hᵀ) i r = (H * Hᵀ) r i := fun i ↦ by
        have htr : (H * Hᵀ)ᵀ = H * Hᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        exact congrFun (congrFun htr r) i
      have hS_symm : ∀ i : n, S i r = S r i := fun i ↦ congrFun (congrFun hS.eq r) i
      simp only [↓reduceIte, hHH_symm, hS_symm, Matrix.mul_apply]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    · intro j _ hj; simp [Ne.symm hj]
    · intro hr; exact False.elim (hr (Finset.mem_univ r))
  rw [h1, h2, symnmfGrad_apply, Matrix.mul_assoc]; ring

/-- Adaptive Growing-Batch (`AdaptGrow`) doubling rule $\phi \mapsto \min(2\phi, 1)$. -/
def adaptGrowStep (φ : ℝ) : ℝ := min (2 * φ) 1
theorem adaptGrowStep_def (φ : ℝ) : adaptGrowStep φ = min (2 * φ) 1 := by rfl
/-- Closed-form $t$-doubling trajectory of `adaptGrowStep` for $\phi_0 \le 1$. -/
theorem adaptGrowStep_iterate {φ₀ : ℝ} (hφ : φ₀ ≤ 1) (t : ℕ) :
    (adaptGrowStep^[t]) φ₀ = min ((2 : ℝ) ^ t * φ₀) 1 := by
  induction t with
  | zero => simp [min_eq_left hφ]
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih, adaptGrowStep_def]
    by_cases h : (2 : ℝ) ^ d * φ₀ ≤ 1
    · have hmul : 2 * ((2 : ℝ) ^ d * φ₀) = (2 : ℝ) ^ (d + 1) * φ₀ := by ring
      rw [min_eq_left h, hmul]
    · push Not at h; have h2 : 1 ≤ (2 : ℝ) ^ (d + 1) * φ₀ := by rw [pow_succ]; linarith
      rw [min_eq_right (le_of_lt h), min_eq_right h2]; norm_num
/-- Exact full-batch saturation of `adaptGrowStep` whenever $\phi_0 \le 1 \le 2^t \phi_0$. -/
theorem adaptGrowStep_iterate_eq_one {φ₀ : ℝ} (hφ : φ₀ ≤ 1) {t : ℕ}
    (ht : 1 ≤ (2 : ℝ) ^ t * φ₀) : (adaptGrowStep^[t]) φ₀ = 1 := by
  rw [adaptGrowStep_iterate hφ t, min_eq_right ht]

/-- Exact gradient difference between target matrices $S_1$ and $S_2$. -/
theorem symnmfGrad_sub_symnmfGrad {n k : Type*} [Fintype n] [Fintype k]
    (S₁ S₂ : Matrix n n ℝ) (H : Matrix n k ℝ) :
    symnmfGrad S₁ H - symnmfGrad S₂ H = (4 : ℝ) • ((S₂ - S₁) * H) := by
  rw [symnmfGrad_def, symnmfGrad_def, ← smul_sub]; congr 1; rw [Matrix.sub_mul]; abel
/-- Low-rank sketch gradient bias bound. -/
theorem norm_symnmfGrad_sub_le {n k : Type*} [Fintype n] [Fintype k]
    (S S_hat : Matrix n n ℝ) (H : Matrix n k ℝ) :
    ‖symnmfGrad S_hat H - symnmfGrad S H‖ ≤ 4 * ‖S - S_hat‖ * ‖H‖ := by
  rw [symnmfGrad_sub_symnmfGrad, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul (S - S_hat) H) (by norm_num)

/-- Full matrix objective of the ADAGRAD-RDA dual-averaging proximal recovery step. -/
noncomputable def dualAvgObj {n k : Type*} [Fintype n] [Fintype k] (Z G : Matrix n k ℝ) (η δ : ℝ)
    (t : ℕ) (H : Matrix n k ℝ) : ℝ :=
  (Zᵀ * H).trace + (1 / η) * (∑ i, ∑ j, Real.sqrt (G i j) * (H i j) ^ 2) +
    (δ * Real.sqrt (t : ℝ) / 2) * ‖H‖ ^ 2
theorem dualAvgObj_def {n k : Type*} [Fintype n] [Fintype k] (Z G : Matrix n k ℝ) (η δ : ℝ)
    (t : ℕ) (H : Matrix n k ℝ) : dualAvgObj Z G η δ t H =
      (Zᵀ * H).trace + (1 / η) * (∑ i, ∑ j, Real.sqrt (G i j) * (H i j) ^ 2) +
        (δ * Real.sqrt (t : ℝ) / 2) * ‖H‖ ^ 2 := by rfl

/-- Closed-form non-negative proximal map of ADAGRAD-RDA dual averaging. -/
noncomputable def dualAvgProxMatrix {n k : Type*} (Z G : Matrix n k ℝ) (η δ : ℝ) (t : ℕ) :
    Matrix n k ℝ :=
  Matrix.of fun i j ↦ max (-Z i j / ((2 / η) * Real.sqrt (G i j) + δ * Real.sqrt (t : ℝ))) 0
theorem dualAvgProxMatrix_def {n k : Type*} (Z G : Matrix n k ℝ) (η δ : ℝ) (t : ℕ) :
    dualAvgProxMatrix Z G η δ t = Matrix.of fun i j ↦
      max (-Z i j / ((2 / η) * Real.sqrt (G i j) + δ * Real.sqrt (t : ℝ))) 0 := by rfl
@[simp, grind =] theorem dualAvgProxMatrix_apply {n k : Type*} (Z G : Matrix n k ℝ) (η δ : ℝ)
    (t : ℕ) (i : n) (j : k) : dualAvgProxMatrix Z G η δ t i j =
      max (-Z i j / ((2 / η) * Real.sqrt (G i j) + δ * Real.sqrt (t : ℝ))) 0 := by rfl
/-- The dual-averaging proximal map always lies in the non-negative orthant. -/
theorem isEntrywiseNonneg_dualAvgProxMatrix {n k : Type*} (Z G : Matrix n k ℝ) (η δ : ℝ)
    (t : ℕ) : (dualAvgProxMatrix Z G η δ t).IsEntrywiseNonneg :=
  Matrix.isEntrywiseNonneg_iff.mpr fun _ _ ↦ le_max_right _ 0
/-- Initialization zero-collapse of dual averaging: when $Z = 0$, the proximal map returns $0$. -/
@[simp, grind =] theorem dualAvgProxMatrix_zero_left {n k : Type*} (G : Matrix n k ℝ) (η δ : ℝ)
    (t : ℕ) : dualAvgProxMatrix (0 : Matrix n k ℝ) G η δ t = 0 := by
  ext i j; simp [dualAvgProxMatrix_apply]

private theorem dualAvgObj_eq_sum {n k : Type*} [Fintype n] [Fintype k] (Z G : Matrix n k ℝ)
    (η δ : ℝ) (t : ℕ) (H : Matrix n k ℝ) : dualAvgObj Z G η δ t H = ∑ i : n, ∑ j : k,
      (1 / 2 : ℝ) * (((2 / η) * Real.sqrt (G i j) + δ * Real.sqrt (t : ℝ)) * (H i j) ^ 2 -
        2 * (-Z i j) * H i j) := by
  rw [dualAvgObj_def, frobeniusNormSq_eq_sum_sq]
  have htr : (Zᵀ * H).trace = ∑ i : n, ∑ j : k, Z i j * H i j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_comm
  rw [htr, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring
private theorem dualAvgObj_sub_ge {n k : Type*} [Fintype n] [Fintype k] (Z : Matrix n k ℝ)
    {G : Matrix n k ℝ} (hG : G.IsEntrywiseNonneg) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) {t : ℕ}
    (ht : 1 ≤ t) {H : Matrix n k ℝ} (hH : H.IsEntrywiseNonneg) :
    (δ * Real.sqrt (t : ℝ) / 2) * ‖H - dualAvgProxMatrix Z G η δ t‖ ^ 2 ≤
      dualAvgObj Z G η δ t H - dualAvgObj Z G η δ t (dualAvgProxMatrix Z G η δ t) := by
  rw [dualAvgObj_eq_sum Z G η δ t H, dualAvgObj_eq_sum Z G η δ t (dualAvgProxMatrix Z G η δ t),
    frobeniusNormSq_eq_sum_sq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun j _ ↦ ?_
  have hg_sqrt : 0 ≤ Real.sqrt (G i j) := by
    simpa only [Real.sqrt_zero] using Real.sqrt_le_sqrt (Matrix.isEntrywiseNonneg_iff.mp hG i j)
  have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
  have hcurv_ge : δ * Real.sqrt (t : ℝ) ≤ (2 / η) * Real.sqrt (G i j) + δ * Real.sqrt (t : ℝ) := by
    linarith [mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hη)) hg_sqrt]
  have hcurv_pos : 0 < (2 / η) * Real.sqrt (G i j) + δ * Real.sqrt (t : ℝ) :=
    lt_of_lt_of_le (mul_pos hδ (Real.sqrt_pos.mpr ht_pos)) hcurv_ge
  have hquad := quad_proj_sub_ge_sq hcurv_pos (-Z i j) (Matrix.isEntrywiseNonneg_iff.mp hH i j)
  simp only [Matrix.sub_apply, dualAvgProxMatrix_apply] at hquad ⊢
  have hmono := mul_le_mul_of_nonneg_right hcurv_ge (sq_nonneg (H i j -
    max (-Z i j / ((2 / η) * Real.sqrt (G i j) + δ * Real.sqrt (t : ℝ))) 0))
  linarith

/-- Global optimality of `dualAvgProxMatrix` over $H \ge 0$ when $\eta > 0$, $G \ge 0$,
$\delta > 0$, and $t \ge 1$. -/
theorem dualAvgObj_dualAvgProxMatrix_le {n k : Type*} [Fintype n] [Fintype k] (Z : Matrix n k ℝ)
    {G : Matrix n k ℝ} (hG : G.IsEntrywiseNonneg) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) {t : ℕ}
    (ht : 1 ≤ t) {H : Matrix n k ℝ} (hH : H.IsEntrywiseNonneg) :
    dualAvgObj Z G η δ t (dualAvgProxMatrix Z G η δ t) ≤ dualAvgObj Z G η δ t H := by
  have hnn : 0 ≤ (δ * Real.sqrt (t : ℝ) / 2) * ‖H - dualAvgProxMatrix Z G η δ t‖ ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  linarith [dualAvgObj_sub_ge Z hG hη hδ ht hH]
/-- Unique global minimization of `dualAvgObj` over $H \ge 0$ by `dualAvgProxMatrix`. -/
theorem dualAvgObj_min_iff {n k : Type*} [Fintype n] [Fintype k] (Z : Matrix n k ℝ)
    {G : Matrix n k ℝ} (hG : G.IsEntrywiseNonneg) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) {t : ℕ}
    (ht : 1 ≤ t) {H : Matrix n k ℝ} (hH : H.IsEntrywiseNonneg) :
    dualAvgObj Z G η δ t (dualAvgProxMatrix Z G η δ t) ≤ dualAvgObj Z G η δ t H ∧
      (dualAvgObj Z G η δ t H = dualAvgObj Z G η δ t (dualAvgProxMatrix Z G η δ t) ↔
        H = dualAvgProxMatrix Z G η δ t) := by
  refine ⟨dualAvgObj_dualAvgProxMatrix_le Z hG hη hδ ht hH,
    ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩⟩
  have hge := dualAvgObj_sub_ge Z hG hη hδ ht hH; rw [heq, sub_self] at hge
  have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
  have hcoef_pos : 0 < δ * Real.sqrt (t : ℝ) / 2 :=
    div_pos (mul_pos hδ (Real.sqrt_pos.mpr ht_pos)) (by norm_num)
  have hsq_nonneg : 0 ≤ ‖H - dualAvgProxMatrix Z G η δ t‖ ^ 2 := sq_nonneg _
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith)))

/-- One step of the diagonal AdaGrad accumulator on a zero-masked coordinate. -/
def adagradZeroMaskStep (G : ℝ) : ℝ := G + (0 : ℝ) ^ 2
theorem adagradZeroMaskStep_def (G : ℝ) : adagradZeroMaskStep G = G + (0 : ℝ) ^ 2 := by rfl
/-- Missing-data invariance of AdaGrad under zero-masked gradients. -/
@[simp, grind =] theorem adagradZeroMaskStep_iterate (t : ℕ) (G : ℝ) :
    adagradZeroMaskStep^[t] G = G := by
  induction t with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply', ih, adagradZeroMaskStep_def]; ring
/-- One step of the RMSprop EMA accumulator on a zero-masked coordinate. -/
def rmspropZeroMaskStep (α v : ℝ) : ℝ := α * v + (1 - α) * (0 : ℝ) ^ 2
theorem rmspropZeroMaskStep_def (α v : ℝ) :
    rmspropZeroMaskStep α v = α * v + (1 - α) * (0 : ℝ) ^ 2 := by rfl
/-- Missing-data exponential decay of RMSprop under zero-masked gradients. -/
@[simp, grind =] theorem rmspropZeroMaskStep_iterate (α : ℝ) (t : ℕ) (v : ℝ) :
    (rmspropZeroMaskStep α)^[t] v = α ^ t * v := by
  induction t with
  | zero => simp
  | succ d ih => rw [Function.iterate_succ_apply', ih, rmspropZeroMaskStep_def]; ring
/-- Strict decay of the RMSprop accumulator under missing-data zero-masking for $0 \le \alpha < 1$,
$v > 0$, and $t \ge 1$. -/
theorem rmspropZeroMaskStep_iterate_lt {α v : ℝ} {t : ℕ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hv : 0 < v)
    (ht : 1 ≤ t) : (rmspropZeroMaskStep α)^[t] v < v := by
  rw [rmspropZeroMaskStep_iterate]
  exact mul_lt_of_lt_one_left hv (pow_lt_one₀ hα₀ hα₁ (by omega))

end Papers.arxiv_2607_24518
