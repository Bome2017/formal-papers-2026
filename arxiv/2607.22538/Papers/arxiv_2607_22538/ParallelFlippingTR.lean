module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghan Wu, Pengcheng Xie, "Low-Rank KKT
   Updates and a Parallel Flipping Mechanism for Model-Based Derivative-Free Optimization",
   arXiv:2607.22538 (v1), https://arxiv.org/abs/2607.22538. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22538.LowRankFlipping
public import PaperLib.Optimization.FirstOrder.LogProfile
public import PaperLib.Optimization.MonotoneEquation.DiscreteRate
public import PaperLib.Optimization.TrustRegion.SteihaugCG

import Mathlib.Tactic.FinCases

/-!
# Parallel Flipping Trust-Region Algorithm and Experimental Profiles

Formalization of Sections 4 ("Algorithm") and 5 ("Numerical Experiments") of Donghan Wu and
Pengcheng Xie, *Low-Rank KKT Updates and a Parallel Flipping Mechanism for Model-Based
Derivative-Free Optimization* (`arXiv:2607.22538`).

## Main declarations

- **Sample cardinality, initial radius & trust-region parameters (`§4`, `§5`)**:
  `Papers.arxiv_2607_22538.sampleCount`, `Papers.arxiv_2607_22538.sampleCount_ge`,
  `Papers.arxiv_2607_22538.sampleCount_le_fullQuad`,
  `Papers.arxiv_2607_22538.initRadius`, `Papers.arxiv_2607_22538.one_le_initRadius`,
  `Papers.arxiv_2607_22538.initRadius_pos`,
  `Papers.arxiv_2607_22538.initRadius_eq_max_sup'`,
  `Papers.arxiv_2607_22538.TrustRegionParams`, `Papers.arxiv_2607_22538.paperTRParams`.
- **Argmin/argmax, TCG subproblem & trust-region step updates (`§4`)**:
  `Papers.arxiv_2607_22538.argminFin`, `Papers.arxiv_2607_22538.argmaxFin`,
  `Papers.arxiv_2607_22538.bestVal`, `Papers.arxiv_2607_22538.evalQuad_add_eq_quadObj`,
  `Papers.arxiv_2607_22538.tcgStep`, `Papers.arxiv_2607_22538.tcgStep_norm_le`,
  `Papers.arxiv_2607_22538.modelReduction_nonneg`,
  `Papers.arxiv_2607_22538.modelReduction_pos`,
  `Papers.arxiv_2607_22538.trRatio`, `Papers.arxiv_2607_22538.updateRadius`.
- **Parallel flipping trust-region framework**:
  `Papers.arxiv_2607_22538.GlobalTRState`, `Papers.arxiv_2607_22538.WorkerTRState`,
  `Papers.arxiv_2607_22538.initGlobalState`, `Papers.arxiv_2607_22538.updateModelFromKKT`,
  `Papers.arxiv_2607_22538.workerFlipUpdate`,
  `Papers.arxiv_2607_22538.workerFlipUpdate_spec`,
  `Papers.arxiv_2607_22538.workerInnerStep`,
  `Papers.arxiv_2607_22538.workerInnerStep_antitone_best`,
  `Papers.arxiv_2607_22538.workerInnerStep_accepted_spec`,
  `Papers.arxiv_2607_22538.workerInnerLoop`,
  `Papers.arxiv_2607_22538.workerInnerLoop_antitone_best`,
  `Papers.arxiv_2607_22538.globalSync`, `Papers.arxiv_2607_22538.parallelFlippingEpoch`,
  `Papers.arxiv_2607_22538.parallelFlippingEpoch_bestVal_le`.
- **Concrete 2D execution witness (`Euc 2`, `poisedPts5`, `P = 2`)**:
  `Papers.arxiv_2607_22538.parallelFlipping_2d_execution_witness`.
- **Benchmark setup, accuracy metrics & evaluation profiles (`§5`)**:
  `Papers.arxiv_2607_22538.paperNumProblems`, `Papers.arxiv_2607_22538.paperVariations`,
  `Papers.arxiv_2607_22538.paperTotalInstances`, `Papers.arxiv_2607_22538.paperDimRange`,
  `Papers.arxiv_2607_22538.paperTolerances`, `Papers.arxiv_2607_22538.paperMachines`,
  `Papers.arxiv_2607_22538.fAcc`, `Papers.arxiv_2607_22538.solvesByAcc`,
  `Papers.arxiv_2607_22538.solvesByAcc_iff_sub_le`,
  `Papers.arxiv_2607_22538.paperDataProfile`,
  `Papers.arxiv_2607_22538.paperDataProfile_mono_beta`,
  `Papers.arxiv_2607_22538.paperDataProfile_mono_tau`,
  `Papers.arxiv_2607_22538.paperPerfProfile`,
  `Papers.arxiv_2607_22538.paperPerfProfile_mono_alpha`,
  `Papers.arxiv_2607_22538.paperBenchmark_fin3_witness`.

## Source correspondence

- `main.tex` (`arXiv:2607.22538v1`, Sections 4–5):
  - Algorithm 1 (`main.tex:174–206`) & Figure 1 (`main.tex:217–267`):
    `initGlobalState`, `workerFlipUpdate`, `workerFlipUpdate_spec`, `workerInnerStep`,
    `workerInnerStep_antitone_best`, `workerInnerStep_accepted_spec`, `workerInnerLoop`,
    `globalSync`, `parallelFlippingEpoch`, `parallelFlipping_2d_execution_witness`.
  - Section 5 accuracy metric (`Eq. (7)`, `main.tex:281–285`): `fAcc`, `solvesByAcc`,
    `solvesByAcc_iff_sub_le`, `solvesByAcc_mono_tau`, `solvesByAcc_antitone_val`.
  - Section 5 experimental parameters & profiles (`main.tex:275, 287, 301–310`):
    `initRadius`, `paperTRParams`, `paperNumProblems`, `paperVariations`, `paperTotalInstances`,
    `paperTolerances`, `paperMachines`, `paperDataProfile`, `paperPerfProfile`,
    `paperBenchmark_fin3_witness`.

## Formalization Notes

- **Updated column in Algorithm 1**: Algorithm 1 line 5 (`main.tex:185`,
  `Rank2Up(H, t_i + m + 1, w)`) and line 16 (`main.tex:196`, `Rank2Up(H_s, t, w)`) use the
  updated column `w = W_new *ᵥ e_k` in Powell's `rank2UpdateCol` (`§3.2`).
- **Deterministic axis parameterization**: Random per-machine axis selection (`t_i ← rand{1..n}`,
  Algorithm 1 line 4, `main.tex:184`; Figure 1, `main.tex:242`) is parameterized deterministically
  via `axes : Fin P → Fin n` in `parallelFlippingEpoch`, so all monotonicity, update, and
  synchronization results hold universally for every realization of `axes`.
- **Trust-region radius update & explicit guards**: Algorithm 1 line 13 (`main.tex:193`) is
  instantiated by the piecewise `(γ, η₁, η₂)` rule `updateRadius` (`paperTRParams` sets
  `γ = 2, η₁ = 1/4, η₂ = 3/4` from Section 5, `main.tex:287`), and nondegeneracy/division guards
  (`0 < Q_old - Q_new` in `trRatio`, `rank2PowSigma ≠ 0` in `workerInnerStep_accepted_spec`,
  `fBest < f0` in `fAcc`/`solvesByAcc`) are made explicit.
-/

public section

open Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2607_22538

/-! ### Sample Cardinality, Initial Trust-Region Radius, and Algorithmic Parameters -/

section SetupParams

/-- Sample-set size `2 * n + 1` used for underdetermined quadratic interpolation. -/
def sampleCount (n : ℕ) : ℕ := 2 * n + 1

/-- Definitional unfolding of `sampleCount`. -/
theorem sampleCount_def (n : ℕ) : sampleCount n = 2 * n + 1 := by rfl

/-- For `1 ≤ n`, `sampleCount n = 2 * n + 1` satisfies the underdetermined lower bound `n + 2`. -/
theorem sampleCount_ge {n : ℕ} (hn : 1 ≤ n) : n + 2 ≤ sampleCount n := by
  rw [sampleCount_def]; omega

/-- For all `n`, `sampleCount n = 2 * n + 1` never exceeds full quadratic degrees of freedom
`(n + 1) * (n + 2) / 2`. -/
theorem sampleCount_le_fullQuad (n : ℕ) : sampleCount n ≤ (n + 1) * (n + 2) / 2 := by
  rw [sampleCount_def, Nat.le_div_iff_mul_le zero_lt_two]
  have hsq : n ≤ n * n := Nat.le_mul_self n
  calc (2 * n + 1) * 2 = 4 * n + 2 := by ring
    _ ≤ n * n + 3 * n + 2 := by linarith
    _ = (n + 1) * (n + 2) := by ring

/-- Initial trust-region radius `Δ₀ = max 1 ‖x₀‖_∞`. -/
noncomputable def initRadius {n : ℕ} (x₀ : Euc n) : ℝ := max 1 ‖WithLp.ofLp x₀‖

/-- Definitional unfolding of `initRadius`. -/
theorem initRadius_def {n : ℕ} (x₀ : Euc n) : initRadius x₀ = max 1 ‖WithLp.ofLp x₀‖ := by rfl

/-- Lower bound `1 ≤ initRadius x₀`. -/
theorem one_le_initRadius {n : ℕ} (x₀ : Euc n) : 1 ≤ initRadius x₀ := le_max_left _ _

/-- Positivity of `initRadius x₀`. -/
theorem initRadius_pos {n : ℕ} (x₀ : Euc n) : 0 < initRadius x₀ :=
  lt_of_lt_of_le zero_lt_one (one_le_initRadius x₀)

/-- Coordinate bound `|x₀ i| ≤ initRadius x₀`. -/
theorem abs_apply_le_initRadius {n : ℕ} (x₀ : Euc n) (i : Fin n) : |x₀ i| ≤ initRadius x₀ := by
  have hi : |x₀ i| ≤ ‖WithLp.ofLp x₀‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp x₀) i
  exact hi.trans (le_max_right _ _)

/-- Explicit coordinate-supremum expression `max 1 (max_i |x₀ i|)` when `0 < n`. -/
theorem initRadius_eq_max_sup' {n : ℕ} (hn : 0 < n) (x₀ : Euc n) :
    initRadius x₀ =
      max 1 (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i : Fin n ↦ |x₀ i|) := by
  let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hnorm : ‖WithLp.ofLp x₀‖ = Finset.univ.sup' hne fun i : Fin n ↦ |x₀ i| := by
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg
        (Finset.le_sup'_of_le (fun i : Fin n ↦ |x₀ i|) (Finset.mem_univ ⟨0, hn⟩)
          (abs_nonneg _))).mpr fun i ↦ ?_
      simpa [Real.norm_eq_abs] using Finset.le_sup' (fun j : Fin n ↦ |x₀ j|) (Finset.mem_univ i)
    · refine Finset.sup'_le hne _ fun i _ ↦ ?_
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp x₀) i
  rw [initRadius_def, hnorm]

/-- Algorithmic parameters for the parallel trust-region framework. -/
@[ext]
structure TrustRegionParams where
  /-- Inner trust-region loop iterations `S` per worker per epoch. -/
  innerSteps : ℕ
  /-- Radius expansion and contraction factor `γ`. -/
  gamma : ℝ
  /-- Ratio threshold `η₁` below which the trust-region radius shrinks. -/
  eta1 : ℝ
  /-- Ratio threshold `η₂` at or above which the trust-region radius expands. -/
  eta2 : ℝ
  /-- Stopping residual tolerance `tol` for Steihaug–Toint TCG (`0 ≤ tol`). -/
  tcgTol : ℝ
  /-- Maximum Steihaug–Toint TCG iterations per subproblem solve. -/
  tcgMaxIter : ℕ

/-- Default experimental parameters (`S = 10`, `γ = 2`, `η₁ = 0.25`, `η₂ = 0.75`, `tol = 0`). -/
noncomputable def paperTRParams (tcgMaxIter : ℕ) : TrustRegionParams where
  innerSteps := 10
  gamma := 2
  eta1 := 1 / 4
  eta2 := 3 / 4
  tcgTol := 0
  tcgMaxIter := tcgMaxIter

/-- Radius scaling factor `gamma` of `paperTRParams` equals `2`. -/
theorem paperTRParams_gamma (tcgMaxIter : ℕ) : (paperTRParams tcgMaxIter).gamma = 2 := by rfl

end SetupParams

/-! ### Finite Extrema and Steihaug–Toint Trust-Region Subproblem Bridge -/

section SubproblemBridge

/-- Deterministic choice of a minimizing index over nonempty `Fin m`. -/
noncomputable def argminFin {m : ℕ} [NeZero m] (v : Fin m → ℝ) : Fin m :=
  (Finset.exists_min_image Finset.univ v Finset.univ_nonempty).choose

/-- Minimality property of `argminFin`. -/
theorem argminFin_le {m : ℕ} [NeZero m] (v : Fin m → ℝ) (i : Fin m) :
    v (argminFin v) ≤ v i :=
  (Finset.exists_min_image Finset.univ v Finset.univ_nonempty).choose_spec.2 i (Finset.mem_univ i)

/-- Uniqueness criterion: a strict global minimum `i₀` must equal `argminFin v`. -/
theorem argminFin_eq_of_lt {m : ℕ} [NeZero m] {v : Fin m → ℝ} {i₀ : Fin m}
    (hmin : ∀ i : Fin m, i ≠ i₀ → v i₀ < v i) : argminFin v = i₀ := by
  by_contra hne; exact not_lt_of_ge (argminFin_le v i₀) (hmin (argminFin v) hne)

/-- Deterministic choice of a maximizing index over nonempty `Fin m`. -/
noncomputable def argmaxFin {m : ℕ} [NeZero m] (v : Fin m → ℝ) : Fin m :=
  (Finset.exists_max_image Finset.univ v Finset.univ_nonempty).choose

/-- Maximality property of `argmaxFin`. -/
theorem le_argmaxFin {m : ℕ} [NeZero m] (v : Fin m → ℝ) (i : Fin m) :
    v i ≤ v (argmaxFin v) :=
  (Finset.exists_max_image Finset.univ v Finset.univ_nonempty).choose_spec.2 i (Finset.mem_univ i)

/-- Uniqueness criterion: a strict global maximum `i₀` must equal `argmaxFin v`. -/
theorem argmaxFin_eq_of_lt {m : ℕ} [NeZero m] {v : Fin m → ℝ} {i₀ : Fin m}
    (hmax : ∀ i : Fin m, i ≠ i₀ → v i < v i₀) : argmaxFin v = i₀ := by
  by_contra hne; exact not_lt_of_ge (le_argmaxFin v i₀) (hmax (argmaxFin v) hne)

/-- Best objective value `min_j f (pts j)` over a nonempty sample set `pts : Fin m → Euc n`. -/
noncomputable def bestVal {n m : ℕ} [NeZero m] (f : Euc n → ℝ) (pts : Fin m → Euc n) : ℝ :=
  f (pts (argminFin fun j ↦ f (pts j)))

/-- Definitional unfolding of `bestVal`. -/
theorem bestVal_def {n m : ℕ} [NeZero m] (f : Euc n → ℝ) (pts : Fin m → Euc n) :
    bestVal f pts = f (pts (argminFin fun j ↦ f (pts j))) := by rfl

theorem bestVal_le {n m : ℕ} [NeZero m] (f : Euc n → ℝ) (pts : Fin m → Euc n) (i : Fin m) :
    bestVal f pts ≤ f (pts i) := argminFin_le (fun j ↦ f (pts j)) i

theorem le_bestVal_iff {n m : ℕ} [NeZero m] {f : Euc n → ℝ} {pts : Fin m → Euc n} {y : ℝ} :
    y ≤ bestVal f pts ↔ ∀ i : Fin m, y ≤ f (pts i) :=
  ⟨fun hy i ↦ hy.trans (bestVal_le f pts i), fun h ↦ h _⟩

/-- Exact recentering identity connecting `evalQuad c g B` with `Optimization.quadObj` around
`x` when `B` is symmetric. -/
theorem evalQuad_add_eq_quadObj {n : ℕ} (c : ℝ) (g : Euc n) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsSymm) (x p : Euc n) :
    evalQuad c g B (x + p) - evalQuad c g B x =
      Optimization.quadObj (g + symMatrixToCLM B x) (symMatrixToCLM B) p := by
  rw [evalQuad_eq_quadraticModel, evalQuad_eq_quadraticModel]
  rw [Optimization.quadraticModel_diff_eq c g (isSymmetric_symMatrixToCLM hB) 0 (x + p) x]
  simp [Optimization.quadObj_def]

/-- Truncated Conjugate Gradient (Steihaug–Toint) step minimizing
`p ↦ ⟪∇Q(xOpt), p⟫ + (1/2) * ⟪p, ∇²Q p⟫` over `Metric.closedBall 0 Δ`. -/
noncomputable def tcgStep {n : ℕ} (g : Euc n) (B : Matrix (Fin n) (Fin n) ℝ)
    (xOpt : Euc n) (Δ tol : ℝ) (kMax : ℕ) : Euc n :=
  (Optimization.steihaugIter (g + symMatrixToCLM B xOpt) (symMatrixToCLM B)
    (Metric.closedBall (0 : Euc n) Δ) tol kMax).p

/-- Definitional unfolding of `tcgStep`. -/
theorem tcgStep_def {n : ℕ} (g : Euc n) (B : Matrix (Fin n) (Fin n) ℝ)
    (xOpt : Euc n) (Δ tol : ℝ) (kMax : ℕ) :
    tcgStep g B xOpt Δ tol kMax =
      (Optimization.steihaugIter (g + symMatrixToCLM B xOpt) (symMatrixToCLM B)
        (Metric.closedBall (0 : Euc n) Δ) tol kMax).p := by rfl

/-- Analytic identification of `tcgStep` with `gradient (evalQuad c g B)` and
`Optimization.gradHessian (evalQuad c g B)` for symmetric `B`. -/
theorem tcgStep_eq_gradient_gradHessian {n : ℕ} (c : ℝ) (g : Euc n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) (xOpt : Euc n) (Δ tol : ℝ) (kMax : ℕ) :
    tcgStep g B xOpt Δ tol kMax =
      (Optimization.steihaugIter (gradient (evalQuad c g B) xOpt)
        (Optimization.gradHessian (evalQuad c g B) xOpt)
        (Metric.closedBall (0 : Euc n) Δ) tol kMax).p := by
  rw [tcgStep_def, gradient_evalQuad c g hB xOpt, gradHessian_evalQuad c g hB xOpt]

/-- Trust-region feasibility: whenever `0 ≤ Δ`, `‖tcgStep g B xOpt Δ tol kMax‖ ≤ Δ`. -/
theorem tcgStep_norm_le {n : ℕ} (g : Euc n) (B : Matrix (Fin n) (Fin n) ℝ)
    (xOpt : Euc n) {Δ : ℝ} (hΔ : 0 ≤ Δ) (tol : ℝ) (kMax : ℕ) :
    ‖tcgStep g B xOpt Δ tol kMax‖ ≤ Δ := by
  have hmem := Optimization.steihaugIter_mem (S := Metric.closedBall (0 : Euc n) Δ)
    Metric.isClosed_closedBall (convex_closedBall (0 : Euc n) Δ) Metric.isBounded_closedBall
    (Metric.mem_closedBall_self hΔ) (g + symMatrixToCLM B xOpt) (symMatrixToCLM B) tol kMax
  simpa [tcgStep_def, Metric.mem_closedBall, dist_zero_right] using hmem

/-- Nonnegativity of predicted quadratic model reduction along `tcgStep` for symmetric `B`. -/
theorem modelReduction_nonneg {n : ℕ} (c : ℝ) (g : Euc n) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsSymm) (xOpt : Euc n) (Δ tol : ℝ) (kMax : ℕ) :
    0 ≤ evalQuad c g B xOpt - evalQuad c g B (xOpt + tcgStep g B xOpt Δ tol kMax) := by
  have hnp := Optimization.quadObj_steihaugIter_nonpos (isSymmetric_symMatrixToCLM hB)
    (g + symMatrixToCLM B xOpt) (Metric.closedBall (0 : Euc n) Δ) tol kMax
  have hdiff := evalQuad_add_eq_quadObj c g hB xOpt (tcgStep g B xOpt Δ tol kMax)
  rw [← tcgStep_def] at hnp; linarith

/-- Strict model decrease (`0 < Q_old - Q_new`): when `0 < Δ`, `0 ≤ tol`, `1 ≤ kMax`, and
`tol < ‖∇Q(xOpt)‖`, Steihaug–Toint TCG strictly decreases `evalQuad c g B`. -/
theorem modelReduction_pos {n : ℕ} (c : ℝ) (g : Euc n) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsSymm) (xOpt : Euc n) {Δ tol : ℝ} (hΔ : 0 < Δ) (htol : 0 ≤ tol)
    {kMax : ℕ} (hk : 1 ≤ kMax) (hg : tol < ‖gradient (evalQuad c g B) xOpt‖) :
    0 < evalQuad c g B xOpt - evalQuad c g B (xOpt + tcgStep g B xOpt Δ tol kMax) := by
  let gOpt := g + symMatrixToCLM B xOpt
  let H := symMatrixToCLM B
  let S := Metric.closedBall (0 : Euc n) Δ
  have hg' : tol < ‖gOpt‖ := by simpa [gOpt, gradient_evalQuad c g hB xOpt] using hg
  have hg_pos : 0 < ‖gOpt‖ := htol.trans_lt hg'
  let st0 := Optimization.steihaugIter gOpt H S tol 0
  have hh0 : st0.halted = false := by
    simp [st0, Optimization.steihaugInit_def, not_le.mpr hg']
  have hres0 : st0.r = gOpt + H st0.p := by simp [st0]
  have hdesc0 : ⟪st0.r, st0.d⟫_ℝ = -‖st0.r‖ ^ 2 := by simp [st0]
  have hr0_sq : 0 < ‖st0.r‖ ^ 2 := sq_pos_of_pos (by simpa [st0] using hg_pos)
  have hd0_ne : st0.d ≠ 0 := by simpa [st0, neg_ne_zero] using norm_pos_iff.mp hg_pos
  have hτ_pos : 0 < Optimization.rayExitStep S st0.p st0.d := by
    rw [show st0.p = 0 from rfl, Optimization.rayExitStep_closedBall_zero hΔ.le hd0_ne]
    exact div_pos hΔ (norm_pos_iff.mpr hd0_ne)
  have hq1_lt : Optimization.quadObj gOpt H (Optimization.steihaugIter gOpt H S tol 1).p < 0 := by
    rw [Optimization.steihaugIter_succ]
    change Optimization.quadObj gOpt H (Optimization.steihaugStep gOpt H S tol st0).p < 0
    have hq0 : Optimization.quadObj gOpt H st0.p = 0 := by simp [st0]
    rcases Optimization.steihaugStep_cases H S st0 with
      hhal | ⟨_, hκ⟩ | ⟨_, hκ, hb⟩ | hint
    · exact absurd (hh0.symm.trans hhal) (by decide)
    · have hle := Optimization.quadObj_steihaugStep_le_of_nonpos_curv (S := S) (tol := tol)
        (isSymmetric_symMatrixToCLM hB) hres0 hdesc0 hh0 hκ
      have hprod : 0 < Optimization.rayExitStep S st0.p st0.d * ‖st0.r‖ ^ 2 :=
        mul_pos hτ_pos hr0_sq
      linarith
    · have hle := Optimization.quadObj_steihaugStep_le_of_boundary (S := S) (tol := tol)
        (isSymmetric_symMatrixToCLM hB) hres0 hdesc0 hh0 hκ hb
      have hprod : 0 < (1 / 2 : ℝ) * Optimization.rayExitStep S st0.p st0.d * ‖st0.r‖ ^ 2 :=
        mul_pos (mul_pos (by norm_num) hτ_pos) hr0_sq
      linarith
    · have heq := Optimization.quadObj_steihaugStep_eq_of_interior (S := S) (tol := tol)
        (isSymmetric_symMatrixToCLM hB) hres0 hdesc0 hint
      have hnum : 0 < (1 / 2 : ℝ) * ‖st0.r‖ ^ 4 :=
        mul_pos (by norm_num) (pow_pos (by simpa [st0] using hg_pos) 4)
      have hfrac : 0 < (1 / 2 : ℝ) * ‖st0.r‖ ^ 4 / ⟪st0.d, H st0.d⟫_ℝ :=
        div_pos hnum hint.2.1
      linarith
  have hqk_lt :
      Optimization.quadObj gOpt H (Optimization.steihaugIter gOpt H S tol kMax).p < 0 :=
    lt_of_le_of_lt
      (Optimization.quadObj_steihaugIter_antitone (isSymmetric_symMatrixToCLM hB) gOpt S tol hk)
      hq1_lt
  have hdiff := evalQuad_add_eq_quadObj c g hB xOpt (tcgStep g B xOpt Δ tol kMax)
  change evalQuad c g B (xOpt + tcgStep g B xOpt Δ tol kMax) - evalQuad c g B xOpt =
    Optimization.quadObj gOpt H (Optimization.steihaugIter gOpt H S tol kMax).p at hdiff
  linarith

/-- Guarded trust-region reduction ratio `ρ = (f_old - f_new) / (Q_old - Q_new)`, returning `0`
if `Q_old - Q_new ≤ 0`. -/
noncomputable def trRatio {n : ℕ} (f : Euc n → ℝ) (c : ℝ) (g : Euc n)
    (B : Matrix (Fin n) (Fin n) ℝ) (xOpt xNew : Euc n) : ℝ :=
  let qRed := evalQuad c g B xOpt - evalQuad c g B xNew
  if 0 < qRed then (f xOpt - f xNew) / qRed else 0

/-- Definitional unfolding of `trRatio`. -/
theorem trRatio_def {n : ℕ} (f : Euc n → ℝ) (c : ℝ) (g : Euc n)
    (B : Matrix (Fin n) (Fin n) ℝ) (xOpt xNew : Euc n) :
    trRatio f c g B xOpt xNew =
      let qRed := evalQuad c g B xOpt - evalQuad c g B xNew
      if 0 < qRed then (f xOpt - f xNew) / qRed else 0 := by rfl

/-- Acceptance implies both positive predicted model decrease and strict objective reduction. -/
theorem f_lt_of_trRatio_pos {n : ℕ} {f : Euc n → ℝ} {c : ℝ} {g : Euc n}
    {B : Matrix (Fin n) (Fin n) ℝ} {xOpt xNew : Euc n}
    (hrho : 0 < trRatio f c g B xOpt xNew) :
    0 < evalQuad c g B xOpt - evalQuad c g B xNew ∧ f xNew < f xOpt := by
  rw [trRatio_def] at hrho
  by_cases hq : 0 < evalQuad c g B xOpt - evalQuad c g B xNew
  · simp only [hq, ↓reduceIte] at hrho
    exact ⟨hq, sub_pos.mp ((div_pos_iff_of_pos_right hq).mp hrho)⟩
  · simp [hq] at hrho

/-- Piecewise trust-region radius adaptation using `(γ, η₁, η₂)` from `prm`. -/
noncomputable def updateRadius (prm : TrustRegionParams) (Δ rho : ℝ) : ℝ :=
  if rho < prm.eta1 then Δ / prm.gamma
  else if prm.eta2 ≤ rho then prm.gamma * Δ
  else Δ

/-- Definitional unfolding of `updateRadius`. -/
theorem updateRadius_def (prm : TrustRegionParams) (Δ rho : ℝ) :
    updateRadius prm Δ rho =
      if rho < prm.eta1 then Δ / prm.gamma
      else if prm.eta2 ≤ rho then prm.gamma * Δ
      else Δ := by rfl

/-- Trust-region radius update preserves positivity whenever `0 < prm.gamma` and `0 < Δ`. -/
theorem updateRadius_pos {prm : TrustRegionParams} (hγ : 0 < prm.gamma) {Δ : ℝ} (hΔ : 0 < Δ)
    (rho : ℝ) : 0 < updateRadius prm Δ rho := by
  rw [updateRadius_def]; split_ifs <;> [exact div_pos hΔ hγ; exact mul_pos hγ hΔ; exact hΔ]

end SubproblemBridge

/-! ### Parallel Flipping Trust-Region State Machine -/

section ParallelFramework

/-- Global baseline state `(pts, H, c, g, B, radius)` broadcast to all parallel workers and
updated upon global synchronization. -/
@[ext]
structure GlobalTRState (n m : ℕ) where
  /-- Current global interpolation set `X = {x₀, ..., x_{m-1}}`. -/
  pts : Fin m → Euc n
  /-- Tracked inverse `H = W⁻¹` of `kktMatrix pts`. -/
  kktInv : Matrix (Fin (m + (n + 1))) (Fin (m + (n + 1))) ℝ
  /-- Quadratic model constant term `c`. -/
  quadC : ℝ
  /-- Quadratic model linear gradient `g`. -/
  quadG : Euc n
  /-- Quadratic model Hessian matrix `B`. -/
  quadB : Matrix (Fin n) (Fin n) ℝ
  /-- Current trust-region radius `Δ`. -/
  radius : ℝ

/-- Local worker state `(pts, H, c, g, B, radius)` on an individual parallel worker. -/
@[ext]
structure WorkerTRState (n m : ℕ) where
  /-- Local interpolation set `X^(i)` / `X_s`. -/
  pts : Fin m → Euc n
  /-- Local tracked KKT inverse `H^(i)` / `H_s`. -/
  kktInv : Matrix (Fin (m + (n + 1))) (Fin (m + (n + 1))) ℝ
  /-- Local model constant term `c_s`. -/
  quadC : ℝ
  /-- Local model linear gradient `g_s`. -/
  quadG : Euc n
  /-- Local model Hessian matrix `B_s`. -/
  quadB : Matrix (Fin n) (Fin n) ℝ
  /-- Local trust-region radius `Δ^(i)`. -/
  radius : ℝ

/-- Initial global state: `X₀ = pts₀`, `Q₀ = 0`, `H₀ = W₀⁻¹`, and `Δ₀ = initRadius x₀`. -/
noncomputable def initGlobalState {n m : ℕ} (pts₀ : Fin m → Euc n) (x₀ : Euc n) :
    GlobalTRState n m where
  pts := pts₀
  kktInv := (kktMatrix pts₀)⁻¹
  quadC := 0
  quadG := 0
  quadB := 0
  radius := initRadius x₀

/-- Definitional unfolding of `initGlobalState`. -/
theorem initGlobalState_def {n m : ℕ} (pts₀ : Fin m → Euc n) (x₀ : Euc n) :
    initGlobalState pts₀ x₀ = ⟨pts₀, (kktMatrix pts₀)⁻¹, 0, 0, 0, initRadius x₀⟩ := by rfl

/-- Update quadratic model `(c, g, B)` via explicit KKT inverse solve `v = H *ᵥ kktRHS r` with
residuals `r j = f (pts j) - Q_old (pts j)`. -/
noncomputable def updateModelFromKKT {n m : ℕ} (f : Euc n → ℝ) (pts : Fin m → Euc n)
    (H : Matrix (Fin (m + (n + 1))) (Fin (m + (n + 1))) ℝ)
    (cOld : ℝ) (gOld : Euc n) (BOld : Matrix (Fin n) (Fin n) ℝ) :
    ℝ × Euc n × Matrix (Fin n) (Fin n) ℝ :=
  let r : Fin m → ℝ := fun j ↦ f (pts j) - evalQuad cOld gOld BOld (pts j)
  let v := H.mulVec (kktRHS r)
  let lam : Fin m → ℝ := fun i ↦ v (Fin.castAdd (n + 1) i)
  let cD : ℝ := v (Fin.natAdd m 0)
  let gD : Euc n := WithLp.toLp 2 fun t ↦ v (Fin.natAdd m t.succ)
  (cOld + cD, gOld + gD, BOld + kktHessian pts lam)

private lemma evalQuad_updateModelFromKKT_eq {n m : ℕ} (f : Euc n → ℝ) (pts : Fin m → Euc n)
    {H : Matrix (Fin (m + (n + 1))) (Fin (m + (n + 1))) ℝ}
    (hH : H = (kktMatrix pts)⁻¹) (hW : IsUnit (kktMatrix pts))
    (cOld : ℝ) (gOld : Euc n) (BOld : Matrix (Fin n) (Fin n) ℝ) :
    let res := updateModelFromKKT f pts H cOld gOld BOld
    ∀ j : Fin m, evalQuad res.1 res.2.1 res.2.2 (pts j) = f (pts j) := by
  dsimp only [updateModelFromKKT]
  set r : Fin m → ℝ := fun j ↦ f (pts j) - evalQuad cOld gOld BOld (pts j)
  have hkkt := (kkt_inv_mulVec_solves hW r).1
  rw [← hH] at hkkt
  have hD := ((kkt_mulVec_eq_iff pts _ _ _ r).mp hkkt).1
  intro j
  have hDj := hD j
  have hrj : r j = f (pts j) - evalQuad cOld gOld BOld (pts j) := rfl
  rw [diffQuad_eq_evalQuad, hrj] at hDj
  simp only [evalQuad_def, inner_add_left, Matrix.add_mulVec, dotProduct_add] at hDj ⊢
  linarith

/-- Whenever `H = (kktMatrix pts)⁻¹` and `(lam, cD, gD)` solves the KKT system for residuals
`f (pts j) - evalQuad cOld gOld BOld (pts j)`, `updateModelFromKKT` returns
`(cOld + cD, gOld + gD, BOld + kktHessian pts lam)`. -/
theorem updateModelFromKKT_eq_of_kkt {n m : ℕ} (f : Euc n → ℝ) (pts : Fin m → Euc n)
    {H : Matrix (Fin (m + (n + 1))) (Fin (m + (n + 1))) ℝ}
    (hH : H = (kktMatrix pts)⁻¹) (hW : IsUnit (kktMatrix pts))
    (cOld : ℝ) (gOld : Euc n) (BOld : Matrix (Fin n) (Fin n) ℝ)
    {lam : Fin m → ℝ} {cD : ℝ} {gD : Euc n}
    (hkkt : (kktMatrix pts).mulVec (kktParamsVec lam cD gD) =
      kktRHS (fun j ↦ f (pts j) - evalQuad cOld gOld BOld (pts j))) :
    updateModelFromKKT f pts H cOld gOld BOld =
      (cOld + cD, gOld + gD, BOld + kktHessian pts lam) := by
  dsimp only [updateModelFromKKT]
  set r : Fin m → ℝ := fun j ↦ f (pts j) - evalQuad cOld gOld BOld (pts j)
  have hsol := (kkt_inv_mulVec_solves hW r).1
  have huniq := kkt_params_unique_of_isUnit hW hsol hkkt
  rw [hH, huniq.1, huniq.2.1, huniq.2.2]

/-- Parallel worker flip and Rank-2 KKT update step: flip axis `t`, extract `-pts i t` into `w`,
apply `rank2UpdateCol`, and solve KKT for `Q^(i)`. -/
noncomputable def workerFlipUpdate {n m : ℕ} (f : Euc n → ℝ) (st : GlobalTRState n m)
    (t : Fin n) : WorkerTRState n m :=
  let pts' := flipCoord st.pts t
  let k : Fin (m + (n + 1)) := Fin.natAdd m t.succ
  let w : Fin (m + (n + 1)) → ℝ := Fin.addCases (fun i ↦ -st.pts i t) (fun _ ↦ 0)
  let H' := rank2UpdateCol st.kktInv k w
  let (c', g', B') := updateModelFromKKT f pts' H' st.quadC st.quadG st.quadB
  ⟨pts', H', c', g', B', st.radius⟩

/-- Worker flip-update specification: if `st` tracks an invertible `kktMatrix st.pts`
(`st.kktInv = (kktMatrix st.pts)⁻¹`) and symmetric Hessian `st.quadB`, then flipping axis `t` via
`workerFlipUpdate f st t` preserves poisedness, updates `kktInv` to `(kktMatrix pts')⁻¹`, preserves
Hessian symmetry, interpolates `f` on `pts'`, and minimizes `‖B' - st.quadB‖_F²` over all
symmetric interpolants `B'` on `pts'`. -/
theorem workerFlipUpdate_spec {n m : ℕ} (f : Euc n → ℝ) (st : GlobalTRState n m) (t : Fin n)
    (hW : IsUnit (kktMatrix st.pts)) (hH : st.kktInv = (kktMatrix st.pts)⁻¹)
    (hB : st.quadB.IsSymm) :
    let w := workerFlipUpdate f st t
    IsUnit (kktMatrix w.pts) ∧
      w.kktInv = (kktMatrix w.pts)⁻¹ ∧
      w.quadB.IsSymm ∧
      (∀ j : Fin m, evalQuad w.quadC w.quadG w.quadB (w.pts j) = f (w.pts j)) ∧
      (∀ (c' : ℝ) (g' : Euc n) (B' : Matrix (Fin n) (Fin n) ℝ),
        B'.IsSymm →
        (∀ j : Fin m, evalQuad c' g' B' (w.pts j) = f (w.pts j)) →
        frobNormSq (w.quadB - st.quadB) ≤ frobNormSq (B' - st.quadB)) := by
  dsimp only [workerFlipUpdate, updateModelFromKKT]
  set pts' := flipCoord st.pts t
  set k : Fin (m + (n + 1)) := Fin.natAdd m t.succ
  set wvec : Fin (m + (n + 1)) → ℝ := Fin.addCases (fun i ↦ -st.pts i t) (fun _ ↦ 0)
  have hwvec : wvec = (kktMatrix pts').mulVec (Pi.single k 1) :=
    (flipCoord_kktMatrix_mulVec_basis st.pts t).symm
  have hcol := rank2UpdateCol_flipCoord_eq hW t
  have hH' : rank2UpdateCol st.kktInv k wvec = (kktMatrix pts')⁻¹ := by
    rw [hH, hwvec]
    exact hcol.2.1
  have hW' : IsUnit (kktMatrix pts') := (isUnit_kktMatrix_flipCoord_iff st.pts t).mpr hW
  set r : Fin m → ℝ := fun j ↦ f (pts' j) - evalQuad st.quadC st.quadG st.quadB (pts' j)
  have hkkt := (kkt_inv_mulVec_solves hW' r).1
  rw [← hH'] at hkkt
  refine ⟨hW', hH', hB.add (kktHessian_isSymm _ _),
    evalQuad_updateModelFromKKT_eq f pts' hH' hW' st.quadC st.quadG st.quadB,
    fun c' g' B' hB' hinterp' ↦ ?_⟩
  exact (kkt_minimizes_leastFrob_update f pts' st.quadC st.quadG hB hkkt hB' hinterp').2

/-- Single inner trust-region step: find `xOpt = argmin f`, take `xNew = xOpt + tcgStep`, evaluate
`ρ` and update `Δ`; if `0 < ρ`, replace worst point `t = argmax f`, update `H_s` via
`rank2UpdateCol`, and update `Q_s`. -/
noncomputable def workerInnerStep {n m : ℕ} [NeZero m] (f : Euc n → ℝ)
    (prm : TrustRegionParams) (st : WorkerTRState n m) : WorkerTRState n m :=
  let iOpt := argminFin fun j ↦ f (st.pts j)
  let xOpt := st.pts iOpt
  let xNew := xOpt + tcgStep st.quadG st.quadB xOpt st.radius prm.tcgTol prm.tcgMaxIter
  let rho := trRatio f st.quadC st.quadG st.quadB xOpt xNew
  let radius' := updateRadius prm st.radius rho
  if 0 < rho then
    let tWorst := argmaxFin fun j ↦ f (st.pts j)
    let pts' := singleReplace st.pts tWorst xNew
    let k : Fin (m + (n + 1)) := Fin.castAdd (n + 1) tWorst
    let w := (kktMatrix pts').mulVec (Pi.single k 1)
    let H' := rank2UpdateCol st.kktInv k w
    let (c', g', B') := updateModelFromKKT f pts' H' st.quadC st.quadG st.quadB
    ⟨pts', H', c', g', B', radius'⟩
  else
    ⟨st.pts, st.kktInv, st.quadC, st.quadG, st.quadB, radius'⟩

/-- Every inner step preserves positive trust-region radius whenever `0 < prm.gamma`. -/
theorem workerInnerStep_radius_pos {n m : ℕ} [NeZero m] (f : Euc n → ℝ)
    {prm : TrustRegionParams} (hγ : 0 < prm.gamma) {st : WorkerTRState n m}
    (hΔ : 0 < st.radius) : 0 < (workerInnerStep f prm st).radius := by
  dsimp only [workerInnerStep]
  split_ifs <;> exact updateRadius_pos hγ hΔ _

/-- Monotonicity of best observed sample value along every inner trust-region step; moreover,
when accepted (`0 < ρ`), `bestVal` drops strictly to `f xNew`. -/
theorem workerInnerStep_antitone_best {n m : ℕ} [NeZero m] (f : Euc n → ℝ)
    (prm : TrustRegionParams) (st : WorkerTRState n m) :
    bestVal f (workerInnerStep f prm st).pts ≤ bestVal f st.pts := by
  dsimp only [workerInnerStep]
  set iOpt := argminFin fun j ↦ f (st.pts j)
  set xOpt := st.pts iOpt
  set xNew := xOpt + tcgStep st.quadG st.quadB xOpt st.radius prm.tcgTol prm.tcgMaxIter
  set rho := trRatio f st.quadC st.quadG st.quadB xOpt xNew
  by_cases hrho : 0 < rho
  · simp only [hrho, ↓reduceIte]
    set tWorst := argmaxFin fun j ↦ f (st.pts j)
    have hlt := (f_lt_of_trRatio_pos hrho).2
    exact (bestVal_le f (singleReplace st.pts tWorst xNew) tWorst).trans
      (by simpa [singleReplace_self, xOpt, iOpt, bestVal_def] using hlt.le)
  · simp [hrho]

private lemma kktMatrix_singleReplace_eq_of_ne {n m : ℕ} (pts : Fin m → Euc n) (t : Fin m)
    (xNew : Euc n) {i j : Fin (m + (n + 1))}
    (hi : i ≠ Fin.castAdd (n + 1) t) (hj : j ≠ Fin.castAdd (n + 1) t) :
    kktMatrix (singleReplace pts t xNew) i j = kktMatrix pts i j := by
  have hsub := congrFun₂ (kktMatrix_singleReplace_sub_eq_rank2 pts t xNew) i j
  rw [Matrix.sub_apply] at hsub
  simp only [Matrix.add_apply, vecMulVec_apply, Pi.single_apply, hi, hj, ↓reduceIte, mul_zero,
    zero_mul, add_zero] at hsub
  exact sub_eq_zero.mp hsub

/-- Accepted inner-step Rank-2 and model-update specification: when `0 < ρ` occurs from a poised
symmetric state (`W` invertible, `H = W⁻¹`, `B` symmetric) with nonzero denominator `rank2PowSigma`,
`workerInnerStep` preserves poisedness, updates `kktInv` to `(kktMatrix pts')⁻¹`, preserves
Hessian symmetry, interpolates `f` on `pts'`, and minimizes the Frobenius update norm (matching the
difference least-norm problem whenever the previous model interpolated `f`). -/
theorem workerInnerStep_accepted_spec {n m : ℕ} [NeZero m] (f : Euc n → ℝ)
    (prm : TrustRegionParams) (st : WorkerTRState n m)
    (hW : IsUnit (kktMatrix st.pts)) (hH : st.kktInv = (kktMatrix st.pts)⁻¹)
    (hB : st.quadB.IsSymm) :
    let iOpt := argminFin fun j ↦ f (st.pts j)
    let xOpt := st.pts iOpt
    let xNew := xOpt + tcgStep st.quadG st.quadB xOpt st.radius prm.tcgTol prm.tcgMaxIter
    let tWorst := argmaxFin fun j ↦ f (st.pts j)
    let pts' := singleReplace st.pts tWorst xNew
    let k : Fin (m + (n + 1)) := Fin.castAdd (n + 1) tWorst
    let w := (kktMatrix pts').mulVec (Pi.single k 1)
    0 < trRatio f st.quadC st.quadG st.quadB xOpt xNew →
    rank2PowSigma st.kktInv k w ≠ 0 →
      let st' := workerInnerStep f prm st
      IsUnit (kktMatrix st'.pts) ∧
        st'.kktInv = (kktMatrix st'.pts)⁻¹ ∧
        st'.quadB.IsSymm ∧
        bestVal f st'.pts = f xNew ∧
        bestVal f st'.pts < bestVal f st.pts ∧
        (∀ j : Fin m, evalQuad st'.quadC st'.quadG st'.quadB (st'.pts j) = f (st'.pts j)) ∧
        (∀ (c' : ℝ) (g' : Euc n) (B' : Matrix (Fin n) (Fin n) ℝ),
          B'.IsSymm →
          (∀ j : Fin m, evalQuad c' g' B' (st'.pts j) = f (st'.pts j)) →
          frobNormSq (st'.quadB - st.quadB) ≤ frobNormSq (B' - st.quadB)) ∧
        ((∀ j : Fin m, evalQuad st.quadC st.quadG st.quadB (st.pts j) = f (st.pts j)) →
          ∀ (c' : ℝ) (g' : Euc n) (B' : Matrix (Fin n) (Fin n) ℝ),
            B'.IsSymm →
            (∀ j : Fin m, j ≠ tWorst → evalQuad c' g' B' (st.pts j) = 0) →
            evalQuad c' g' B' xNew = f xNew - evalQuad st.quadC st.quadG st.quadB xNew →
            frobNormSq (st'.quadB - st.quadB) ≤ frobNormSq B') := by
  dsimp only
  intro hrho hσ
  set iOpt := argminFin fun j ↦ f (st.pts j)
  set xOpt := st.pts iOpt
  set xNew := xOpt + tcgStep st.quadG st.quadB xOpt st.radius prm.tcgTol prm.tcgMaxIter
  set tWorst := argmaxFin fun j ↦ f (st.pts j)
  set pts' := singleReplace st.pts tWorst xNew
  set k : Fin (m + (n + 1)) := Fin.castAdd (n + 1) tWorst
  set w := (kktMatrix pts').mulVec (Pi.single k 1)
  have hoff : ∀ i j : Fin (m + (n + 1)), i ≠ k → j ≠ k →
      kktMatrix pts' i j = kktMatrix st.pts i j := fun i j hi hj ↦
    kktMatrix_singleReplace_eq_of_ne st.pts tWorst xNew hi hj
  have hcol := rank2UpdateCol_eq_inv_of_sigma_ne_zero (kktMatrix_isSymm st.pts)
    (kktMatrix_isSymm pts') hW k hoff
  have hσ' : rank2PowSigma (kktMatrix st.pts)⁻¹ k w ≠ 0 := by rwa [← hH]
  have hW' : IsUnit (kktMatrix pts') := hcol.2.2.1.mpr hσ'
  have hH' : rank2UpdateCol st.kktInv k w = (kktMatrix pts')⁻¹ := by
    rw [hH]
    exact (hcol.2.2.2 hσ').symm
  have hlt : f xNew < f xOpt := (f_lt_of_trRatio_pos hrho).2
  have hbest_eq : bestVal f pts' = f xNew := by
    refine le_antisymm ?_ ?_
    · simpa [pts', singleReplace_self] using bestVal_le f pts' tWorst
    · rw [le_bestVal_iff]
      intro j
      by_cases hj : j = tWorst
      · subst hj; simp [pts']
      · simp only [pts', singleReplace_ne _ hj]
        exact hlt.le.trans (by simpa [bestVal_def, xOpt, iOpt] using bestVal_le f st.pts j)
  set r : Fin m → ℝ := fun j ↦ f (pts' j) - evalQuad st.quadC st.quadG st.quadB (pts' j)
  have hkkt := (kkt_inv_mulVec_solves hW' r).1
  rw [← hH'] at hkkt
  dsimp only [workerInnerStep]
  split_ifs with hneg
  · refine ⟨hW', hH', hB.add (kktHessian_isSymm _ _), hbest_eq,
      by rw [hbest_eq]; exact hlt,
      evalQuad_updateModelFromKKT_eq f pts' hH' hW' st.quadC st.quadG st.quadB,
      fun c' g' B' hB' hinterp' ↦ ?_,
      fun hprev c' g' B' hB' hother hnew ↦ ?_⟩
    · exact (kkt_minimizes_leastFrob_update f pts' st.quadC st.quadG hB hkkt hB' hinterp').2
    · set r0 := Function.update (fun _ : Fin m ↦ (0 : ℝ)) tWorst
          (f xNew - evalQuad st.quadC st.quadG st.quadB xNew)
      have hr_eq : r = r0 := by
        ext j
        by_cases hj : j = tWorst
        · subst hj; simp [r, r0, pts']
        · simp [r, r0, pts', hj, hprev j]
      have hpts_eq : Function.update st.pts tWorst xNew = pts' :=
        (singleReplace_def st.pts tWorst xNew).symm
      set v := (rank2UpdateCol st.kktInv k w).mulVec (kktRHS r)
      set lam : Fin m → ℝ := fun i ↦ v (Fin.castAdd (n + 1) i)
      have hkkt' : (kktMatrix (Function.update st.pts tWorst xNew)).mulVec
          (kktParamsVec lam (v (Fin.natAdd m 0))
            (WithLp.toLp 2 fun t ↦ v (Fin.natAdd m t.succ))) =
          kktRHS r0 := by
        rw [hpts_eq, ← hr_eq]
        exact hkkt
      have hmini := kkt_minimizes_frobNormSq_singlePoint f st.pts tWorst xNew st.quadC st.quadG
        st.quadB hkkt' hB' hother hnew
      have hb : (updateModelFromKKT f pts' (rank2UpdateCol st.kktInv k w)
          st.quadC st.quadG st.quadB).2.2 - st.quadB = kktHessian pts' lam := by
        dsimp only [updateModelFromKKT]; exact add_sub_cancel_left _ _
      change frobNormSq ((updateModelFromKKT f pts' (rank2UpdateCol st.kktInv k w)
        st.quadC st.quadG st.quadB).2.2 - st.quadB) ≤ frobNormSq B'
      rw [hb, ← hpts_eq]; exact hmini.2.2
  · exact absurd hrho hneg

/-- Worker inner trust-region loop of `steps` iterations. -/
noncomputable def workerInnerLoop {n m : ℕ} [NeZero m] (f : Euc n → ℝ)
    (prm : TrustRegionParams) (steps : ℕ) (st : WorkerTRState n m) : WorkerTRState n m :=
  Nat.iterate (workerInnerStep f prm) steps st

theorem workerInnerLoop_zero {n m : ℕ} [NeZero m] (f : Euc n → ℝ)
    (prm : TrustRegionParams) (st : WorkerTRState n m) :
    workerInnerLoop f prm 0 st = st := by rfl

theorem workerInnerLoop_succ {n m : ℕ} [NeZero m] (f : Euc n → ℝ)
    (prm : TrustRegionParams) (s : ℕ) (st : WorkerTRState n m) :
    workerInnerLoop f prm (s + 1) st = workerInnerStep f prm (workerInnerLoop f prm s st) :=
  Function.iterate_succ_apply' (workerInnerStep f prm) s st

/-- `bestVal` is monotonically nonincreasing in inner iteration count `s`. -/
theorem workerInnerLoop_antitone_best {n m : ℕ} [NeZero m] (f : Euc n → ℝ)
    (prm : TrustRegionParams) (st : WorkerTRState n m) :
    Antitone (fun s ↦ bestVal f (workerInnerLoop f prm s st).pts) :=
  antitone_nat_of_succ_le fun s ↦ by
    rw [workerInnerLoop_succ]
    exact workerInnerStep_antitone_best f prm (workerInnerLoop f prm s st)

/-- Every finite inner loop preserves positive trust-region radius when `0 < prm.gamma`. -/
theorem workerInnerLoop_radius_pos {n m : ℕ} [NeZero m] (f : Euc n → ℝ)
    {prm : TrustRegionParams} (hγ : 0 < prm.gamma) (s : ℕ) {st : WorkerTRState n m}
    (hΔ : 0 < st.radius) : 0 < (workerInnerLoop f prm s st).radius := by
  induction s with
  | zero => exact hΔ
  | succ s ih =>
    rw [workerInnerLoop_succ]
    exact workerInnerStep_radius_pos f hγ ih

/-- Global synchronization across `P` parallel workers: select `i* = argmin_i bestVal f (workers i)`
and broadcast its state as the new global baseline. -/
noncomputable def globalSync {n m P : ℕ} [NeZero m] [NeZero P] (f : Euc n → ℝ)
    (workers : Fin P → WorkerTRState n m) : GlobalTRState n m :=
  let bestIdx := argminFin fun i ↦ bestVal f (workers i).pts
  let w := workers bestIdx
  ⟨w.pts, w.kktInv, w.quadC, w.quadG, w.quadB, w.radius⟩

/-- Global synchronization attains a best sample value at most every worker's `bestVal`. -/
theorem globalSync_bestVal_le {n m P : ℕ} [NeZero m] [NeZero P] (f : Euc n → ℝ)
    (workers : Fin P → WorkerTRState n m) (i : Fin P) :
    bestVal f (globalSync f workers).pts ≤ bestVal f (workers i).pts :=
  argminFin_le (fun j ↦ bestVal f (workers j).pts) i

/-- One full parallel epoch: given machine flip axes `axes : Fin P → Fin n`, each machine flips its
axis, executes the Rank-2 KKT inverse and model update, runs `prm.innerSteps` TCG trust-region
iterations, and synchronizes the globally best worker state. -/
noncomputable def parallelFlippingEpoch {n m P : ℕ} [NeZero m] [NeZero P] (f : Euc n → ℝ)
    (prm : TrustRegionParams) (st : GlobalTRState n m) (axes : Fin P → Fin n) :
    GlobalTRState n m :=
  let workers : Fin P → WorkerTRState n m :=
    fun i ↦ workerInnerLoop f prm prm.innerSteps (workerFlipUpdate f st (axes i))
  globalSync f workers

/-- An epoch achieves a best sample value at most each worker's post-flip `bestVal`. -/
theorem parallelFlippingEpoch_bestVal_le {n m P : ℕ} [NeZero m] [NeZero P] (f : Euc n → ℝ)
    (prm : TrustRegionParams) (st : GlobalTRState n m) (axes : Fin P → Fin n) (i : Fin P) :
    bestVal f (parallelFlippingEpoch f prm st axes).pts ≤
      bestVal f (workerFlipUpdate f st (axes i)).pts := by
  have hsync := globalSync_bestVal_le f
    (fun j ↦ workerInnerLoop f prm prm.innerSteps (workerFlipUpdate f st (axes j))) i
  have hanti := workerInnerLoop_antitone_best f prm (workerFlipUpdate f st (axes i))
    (Nat.zero_le prm.innerSteps)
  dsimp only at hanti
  rw [workerInnerLoop_zero] at hanti
  exact hsync.trans hanti

/-- An epoch preserves positive trust-region radius whenever `0 < prm.gamma` and `0 < st.radius`. -/
theorem parallelFlippingEpoch_radius_pos {n m P : ℕ} [NeZero m] [NeZero P] (f : Euc n → ℝ)
    {prm : TrustRegionParams} (hγ : 0 < prm.gamma) {st : GlobalTRState n m}
    (hΔ : 0 < st.radius) (axes : Fin P → Fin n) :
    0 < (parallelFlippingEpoch f prm st axes).radius := by
  dsimp only [parallelFlippingEpoch, globalSync]
  exact workerInnerLoop_radius_pos f hγ prm.innerSteps hΔ

end ParallelFramework

/-! ### Concrete Non-Degenerate 2D Execution Witness (`Euc 2`, `poisedPts5`, `P = 2`) -/

section Witness2D

private noncomputable def poisedMat5Local : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of ![
    ![0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 1 / 2, 0, 1 / 2, 2, 1, 1, 0],
    ![0, 0, 1 / 2, 1 / 2, 1 / 2, 1, 0, 1],
    ![0, 1 / 2, 1 / 2, 2, 9 / 2, 1, 1, 1],
    ![0, 2, 1 / 2, 9 / 2, 25 / 2, 1, 2, 1],
    ![1, 1, 1, 1, 1, 0, 0, 0],
    ![0, 1, 0, 1, 2, 0, 0, 0],
    ![0, 0, 1, 1, 1, 0, 0, 0]
  ]

private noncomputable def poisedInv5Local : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of ![
    ![1, -1, -1, 1, 0, 1, -1, -1],
    ![-1, 1, 1, -1, 0, 0, 1, 0],
    ![-1, 1, 3 / 2, -2, 1 / 2, 0, -1 / 2, 1],
    ![1, -1, -2, 3, -1, 0, 1, 0],
    ![0, 0, 1 / 2, -1, 1 / 2, 0, -1 / 2, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 1, -1 / 2, 1, -1 / 2, 0, 0, 0],
    ![-1, 0, 1, 0, 0, 0, 0, -1 / 2]
  ]

private lemma poisedPts5_kkt_inv_eq :
    (kktMatrix (n := 2) (m := 5) poisedPts5)⁻¹ = poisedInv5Local := by
  have hW : kktMatrix (n := 2) (m := 5) poisedPts5 = poisedMat5Local := by
    ext i j
    refine Fin.addCases (fun a ↦ Fin.addCases (fun b ↦ ?_) (fun r ↦ ?_) j)
      (fun r ↦ Fin.addCases (fun b ↦ ?_) (fun s ↦ ?_) j) i
    · rw [kktMatrix_apply_castAdd_castAdd, geomMatrix_apply, PiLp.inner_apply, Fin.sum_univ_two]
      fin_cases a <;> fin_cases b <;> simp [poisedMat5Local] <;> norm_num
    · rw [kktMatrix_apply_castAdd_natAdd]
      refine Fin.cases ?_ (fun t ↦ ?_) r
      · rw [coordMatrix_apply_zero]; fin_cases a <;> simp [poisedMat5Local]
      · rw [coordMatrix_apply_succ]; fin_cases a <;> fin_cases t <;> simp [poisedMat5Local]
    · rw [kktMatrix_apply_natAdd_castAdd]
      refine Fin.cases ?_ (fun t ↦ ?_) r
      · rw [coordMatrix_apply_zero]; fin_cases b <;> simp [poisedMat5Local]
      · rw [coordMatrix_apply_succ]; fin_cases t <;> fin_cases b <;> simp [poisedMat5Local]
    · rw [kktMatrix_apply_natAdd_natAdd]
      fin_cases r <;> fin_cases s <;> simp [poisedMat5Local]
  rw [hW]
  refine inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, poisedMat5Local, poisedInv5Local] <;> norm_num

private lemma tcg_step1_witness (xOpt : Euc 2) :
    let B1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 0]]
    let g1 : Euc 2 := mkEuc2 6 (-1)
    xOpt = mkEuc2 (-2) 1 →
    tcgStep g1 B1 xOpt 1 0 1 = (1 / Real.sqrt 5) • mkEuc2 (-2) 1 := by
  intro B1 g1 hx
  subst hx
  have hgrad : g1 + symMatrixToCLM B1 (mkEuc2 (-2) 1) = mkEuc2 2 (-1) := by
    ext i
    fin_cases i <;>
      simp [g1, B1, symMatrixToCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  set gOpt : Euc 2 := mkEuc2 2 (-1)
  have hs5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hgnorm_sq : ‖gOpt‖ ^ 2 = 5 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp [gOpt]; norm_num
  have hgnorm : ‖gOpt‖ = Real.sqrt 5 := by
    rw [← Real.sqrt_sq (norm_nonneg gOpt), hgnorm_sq]
  let S := Metric.closedBall (0 : Euc 2) 1
  let H := symMatrixToCLM B1
  let st0 := Optimization.steihaugIter gOpt H S 0 0
  have hh0 : st0.halted = false := by
    simp [st0, Optimization.steihaugInit_def, hgnorm, not_le.mpr hs5_pos]
  have hd_eq : st0.d = mkEuc2 (-2) 1 := by
    ext i; fin_cases i <;> simp [st0, gOpt]
  have hκ : ⟪st0.d, H st0.d⟫_ℝ = 8 := by
    rw [hd_eq, PiLp.inner_apply, Fin.sum_univ_two]
    simp [H, B1, symMatrixToCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hd_ne : st0.d ≠ 0 := by
    intro h0
    have := congrArg (fun v : Euc 2 ↦ v 0) h0
    simp [hd_eq] at this
  have hdn : ‖st0.d‖ = Real.sqrt 5 := by
    have : st0.d = -gOpt := rfl
    rw [this, norm_neg, hgnorm]
  have hτ : Optimization.rayExitStep S st0.p st0.d = 1 / Real.sqrt 5 := by
    have hp0 : st0.p = 0 := rfl
    rw [hp0, Optimization.rayExitStep_closedBall_zero zero_le_one hd_ne, hdn]
  have hb : Optimization.rayExitStep S st0.p st0.d ≤ ‖st0.r‖ ^ 2 / ⟪st0.d, H st0.d⟫_ℝ := by
    have hr : st0.r = gOpt := rfl
    rw [hτ, hr, hgnorm_sq, hκ, div_le_div_iff₀ hs5_pos (by norm_num)]
    nlinarith [hs5_pos, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  rw [tcgStep_def, hgrad]
  change (Optimization.steihaugIter gOpt H S 0 1).p = _
  rw [Optimization.steihaugIter_succ,
    Optimization.steihaugStep_of_boundary hh0 (by rw [hκ]; norm_num) hb]
  dsimp only
  rw [hτ, show st0.p = 0 from rfl, zero_add, hd_eq]

private lemma sigma_2d_witness_ne_zero :
    let pts1 := flipCoord poisedPts5 0
    let xNew := mkEuc2 (-2) 1 + (1 / Real.sqrt 5) • mkEuc2 (-2) 1
    let pts' := singleReplace pts1 0 xNew
    let k : Fin 8 := Fin.castAdd 3 (0 : Fin 5)
    let w := (kktMatrix pts').mulVec (Pi.single k 1)
    rank2PowSigma (kktMatrix pts1)⁻¹ k w ≠ 0 := by
  dsimp only
  set s := Real.sqrt 5
  have hs_pos : (0 : ℝ) < s := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs_inv : s⁻¹ = s / 5 := inv_eq_of_mul_eq_one_right (by linear_combination (1 / 5 : ℝ) * hs2)
  set pts1 := flipCoord poisedPts5 0
  set xNew := mkEuc2 (-2) 1 + (1 / s) • mkEuc2 (-2) 1
  set pts' := singleReplace pts1 0 xNew
  set k : Fin 8 := Fin.castAdd 3 (0 : Fin 5)
  set w : Fin 8 → ℝ := (kktMatrix pts').mulVec (Pi.single k 1)
  have hH1 : (kktMatrix pts1)⁻¹ =
      flipDiagMatrix 8 6 * poisedInv5Local * flipDiagMatrix 8 6 := by
    have hinv := kktMatrix_flipCoord_inv_eq (n := 2) (m := 5) poisedPts5 0
    rw [poisedPts5_kkt_inv_eq] at hinv; simpa [pts1] using hinv
  have hxNew0 : xNew 0 = -2 - 2 * s / 5 := by simp [xNew, one_div, hs_inv]; ring
  have hxNew1 : xNew 1 = 1 + s / 5 := by simp [xNew, one_div, hs_inv]
  have hw_top : ∀ i : Fin 5,
      w (Fin.castAdd 3 i) =
        (1 / 2 : ℝ) * (pts' i 0 * (-2 - 2 * s / 5) + pts' i 1 * (1 + s / 5)) ^ 2 := fun i ↦ by
    change ((kktMatrix pts').mulVec (Pi.single (Fin.castAdd 3 (0 : Fin 5)) 1))
      (Fin.castAdd 3 i) = _
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, kktMatrix_apply_castAdd_castAdd,
      geomMatrix_apply, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    simp only [pts', singleReplace_self, hxNew0, hxNew1, mul_comm]
  have hw_bot : ∀ r : Fin 3, w (Fin.natAdd 5 r) = coordMatrix pts' r 0 := fun r ↦ by
    change ((kktMatrix pts').mulVec (Pi.single (Fin.castAdd 3 (0 : Fin 5)) 1))
      (Fin.natAdd 5 r) = _
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, kktMatrix_apply_natAdd_castAdd]
  have hs3 : s ^ 3 = 5 * s := by linear_combination s * hs2
  have hs4 : s ^ 4 = 25 := by linear_combination (s ^ 2 + 5) * hs2
  have hw0 : w 0 = 28 + 12 * s := by
    rw [show (0 : Fin 8) = Fin.castAdd 3 (0 : Fin 5) from rfl, hw_top]
    simp [pts', hxNew0, hxNew1]; ring_nf; rw [hs2, hs3, hs4]; ring
  have hw1 : w 1 = 12 / 5 + 4 / 5 * s := by
    rw [show (1 : Fin 8) = Fin.castAdd 3 (1 : Fin 5) from rfl, hw_top]
    simp [pts', pts1]; ring_nf; rw [hs2]; ring
  have hw2 : w 2 = 3 / 5 + 1 / 5 * s := by
    rw [show (2 : Fin 8) = Fin.castAdd 3 (2 : Fin 5) from rfl, hw_top]
    simp [pts', pts1]; ring_nf; rw [hs2]; ring
  have hw3 : w 3 = 27 / 5 + 9 / 5 * s := by
    rw [show (3 : Fin 8) = Fin.castAdd 3 (3 : Fin 5) from rfl, hw_top]
    simp [pts', pts1]; ring_nf; rw [hs2]; ring
  have hw4 : w 4 = 15 + 5 * s := by
    rw [show (4 : Fin 8) = Fin.castAdd 3 (4 : Fin 5) from rfl, hw_top]
    simp [pts', pts1]; ring_nf; rw [hs2]; ring
  have hw5 : w 5 = 1 := by
    rw [show (5 : Fin 8) = Fin.natAdd 5 (0 : Fin 3) from rfl, hw_bot]; simp
  have hw6 : w 6 = -2 - 2 / 5 * s := by
    rw [show (6 : Fin 8) = Fin.natAdd 5 (Fin.succ (0 : Fin 2)) from rfl, hw_bot,
      coordMatrix_apply_succ]
    simp [pts', hxNew0]; ring
  have hw7 : w 7 = 1 + 1 / 5 * s := by
    rw [show (7 : Fin 8) = Fin.natAdd 5 (Fin.succ (1 : Fin 2)) from rfl, hw_bot,
      coordMatrix_apply_succ]
    simp [pts', hxNew1]; ring
  have hw_eq : w =
      ![28 + 12 * s, 12 / 5 + 4 / 5 * s, 3 / 5 + 1 / 5 * s, 27 / 5 + 9 / 5 * s,
        15 + 5 * s, 1, -2 - 2 / 5 * s, 1 + 1 / 5 * s] := by
    ext j; fin_cases j <;> simp [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
  have hk0 : k = (0 : Fin 8) := by decide
  have hsig : rank2PowSigma (kktMatrix pts1)⁻¹ k w = 12 / 25 + 1 / 5 * s := by
    let H1Lit : Matrix (Fin 8) (Fin 8) ℝ :=
      Matrix.of ![
        ![1, -1, -1, 1, 0, 1, 1, -1],
        ![-1, 1, 1, -1, 0, 0, -1, 0],
        ![-1, 1, 3 / 2, -2, 1 / 2, 0, 1 / 2, 1],
        ![1, -1, -2, 3, -1, 0, -1, 0],
        ![0, 0, 1 / 2, -1, 1 / 2, 0, 1 / 2, 0],
        ![1, 0, 0, 0, 0, 0, 0, 0],
        ![1, -1, 1 / 2, -1, 1 / 2, 0, 0, 0],
        ![-1, 0, 1, 0, 0, 0, 0, -1 / 2]
      ]
    have hH1_eq : flipDiagMatrix 8 6 * poisedInv5Local * flipDiagMatrix 8 6 = H1Lit := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [flipDiagMatrix_def, Matrix.diagonal_mul, Matrix.mul_diagonal, poisedInv5Local,
          H1Lit] <;> norm_num
    have hHw : H1Lit.mulVec w =
        ![142 / 5 + 61 / 5 * s, -142 / 5 - 62 / 5 * s, -28 - 12 * s, 138 / 5 + 58 / 5 * s,
          7 / 5 + 3 / 5 * s, 28 + 12 * s, 28 + 12 * s, -279 / 10 - 119 / 10 * s] := by
      ext i; rw [hw_eq]; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, H1Lit] <;> ring
    have halpha : rank2PowAlpha H1Lit 0 = 1 := by
      simp [rank2PowAlpha_def, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, H1Lit]
    have htau : rank2PowTau H1Lit 0 w = 142 / 5 + 61 / 5 * s := by
      rw [rank2PowTau_def, hHw]; simp [dotProduct, Fin.sum_univ_succ]
    have hbeta : rank2PowBeta H1Lit 0 w = -38757 / 25 - 17319 / 25 * s := by
      rw [rank2PowBeta_def, hHw, hw_eq]
      simp [dotProduct, Fin.sum_univ_succ]; ring_nf; rw [hs2]; ring
    rw [hH1, hH1_eq, hk0, rank2PowSigma_def, halpha, hbeta, htau]; ring_nf; rw [hs2]; ring
  rw [hsig]; exact ne_of_gt (by positivity)

private lemma quad_obj_norm_le_one_ge_four (p : Euc 2) (hp : ‖p‖ ≤ 1) :
    (4 : ℝ) ≤ (p 0 + 3) ^ 2 + (p 1 - 1) ^ 2 := by
  have hsum : (p 0) ^ 2 + (p 1) ^ 2 = ‖p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]; ring
  have hnsq : ‖p‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg p]
  have hp0sq : (p 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p 1)]
  have hp0 : -1 ≤ p 0 := by nlinarith
  have h4 : (4 : ℝ) ≤ (p 0 + 3) ^ 2 := by nlinarith
  exact h4.trans (le_add_of_nonneg_right (sq_nonneg _))

private lemma workerInnerStep_bestVal_ge_of_pts {f : Euc 2 → ℝ} (prm : TrustRegionParams)
    (w : WorkerTRState 2 5) {lb : ℝ} (hpts : ∀ j : Fin 5, lb ≤ f (w.pts j))
    (hstep : lb ≤ f (w.pts (argminFin fun j ↦ f (w.pts j)) +
      tcgStep w.quadG w.quadB (w.pts (argminFin fun j ↦ f (w.pts j)))
        w.radius prm.tcgTol prm.tcgMaxIter)) :
    lb ≤ bestVal f (workerInnerStep f prm w).pts := by
  dsimp only [workerInnerStep]
  split_ifs
  · rw [le_bestVal_iff]; intro j
    by_cases hj : j = argmaxFin fun k ↦ f (w.pts k)
    · subst hj; simpa [singleReplace_self] using hstep
    · simpa [singleReplace_ne _ hj] using hpts j
  · exact le_bestVal_iff.mpr hpts

/-- **Exact 2D Parallel Flipping Trust-Region Execution Witness (`Euc 2`, `poisedPts5`, `P = 2`)**:
for the quadratic objective `f x = (x 0 + 3)² + (x 1 - 1)²` initialized at `x₀ = 0` on
`poisedPts5` (`Δ₀ = initRadius 0 = 1`, `bestVal = 9`) and `P = 2` parallel machines flipping axes
`0` and `1`:
1. Worker `0` flips axis `0`, updates `H₀` via `rank2UpdateCol`, solves the KKT system to get the
   exact underdetermined quadratic model `Q(x) = 10 + 6 x₀ - x₁ + x₀²`, takes a boundary
   Steihaug–Toint TCG step `p₁ = (1 / √5) • (-2, 1)` from `xOpt = (-2, 1)`, accepts (`0 < ρ`),
   replaces worst point `0`, preserves poisedness (`IsUnit (kktMatrix w0'.pts)`), and reaches
   `bestVal = 2 - 4 / √5`.
2. Worker `1` flips axis `1` (`bestVal ≥ 4` after 1 inner step inside `closedBall 0 1`).
3. Global synchronization selects Worker `0`, strictly reducing `bestVal` from `9` to
   `2 - 4 / √5`, while preserving KKT invertibility and positive trust-region radius. -/
theorem parallelFlipping_2d_execution_witness :
    let f : Euc 2 → ℝ := fun x ↦ (x 0 + 3) ^ 2 + (x 1 - 1) ^ 2
    let prm : TrustRegionParams := ⟨1, 2, 1 / 4, 3 / 4, 0, 1⟩
    let st0 := initGlobalState poisedPts5 (0 : Euc 2)
    let axes : Fin 2 → Fin 2 := ![0, 1]
    let w0 := workerFlipUpdate f st0 (axes 0)
    let w0' := workerInnerLoop f prm 1 w0
    let w1' := workerInnerLoop f prm 1 (workerFlipUpdate f st0 (axes 1))
    let st1 := parallelFlippingEpoch f prm st0 axes
    st0.radius = 1 ∧
      bestVal f st0.pts = 9 ∧
      w0.quadC = 10 ∧
      w0.quadG = mkEuc2 6 (-1) ∧
      w0.quadB = Matrix.of ![![2, 0], ![0, 0]] ∧
      IsUnit (kktMatrix w0'.pts) ∧
      w0'.kktInv = (kktMatrix w0'.pts)⁻¹ ∧
      bestVal f w0'.pts = 2 - 4 / Real.sqrt 5 ∧
      4 ≤ bestVal f w1'.pts ∧
      st1 = ⟨w0'.pts, w0'.kktInv, w0'.quadC, w0'.quadG, w0'.quadB, w0'.radius⟩ ∧
      bestVal f st1.pts = 2 - 4 / Real.sqrt 5 ∧
      bestVal f st1.pts < bestVal f st0.pts ∧
      0 < st1.radius := by
  dsimp only
  set f : Euc 2 → ℝ := fun x ↦ (x 0 + 3) ^ 2 + (x 1 - 1) ^ 2
  set prm : TrustRegionParams := ⟨1, 2, 1 / 4, 3 / 4, 0, 1⟩
  set st0 := initGlobalState poisedPts5 (0 : Euc 2)
  set axes : Fin 2 → Fin 2 := ![0, 1]
  set w0 := workerFlipUpdate f st0 (axes 0)
  set w0' := workerInnerLoop f prm 1 w0
  set w1 := workerFlipUpdate f st0 (axes 1)
  set w1' := workerInnerLoop f prm 1 w1
  set st1 := parallelFlippingEpoch f prm st0 axes
  have hrad0 : st0.radius = 1 := by
    dsimp only [st0]; rw [initGlobalState_def, initRadius_def]; simp
  have hargmin0 : argminFin (fun j ↦ f (st0.pts j)) = 2 := by
    refine argminFin_eq_of_lt fun j hj ↦ ?_
    fin_cases j <;> simp [st0, initGlobalState_def, f] at hj ⊢ <;> norm_num
  have hbest0 : bestVal f st0.pts = 9 := by
    rw [bestVal_def, hargmin0]; simp [st0, initGlobalState_def, f]; norm_num
  have hw0_spec := workerFlipUpdate_spec f st0 0 isUnit_kktMatrix_poisedPts5 rfl Matrix.isSymm_zero
  set pts1 := flipCoord poisedPts5 0
  have hw0_pts : w0.pts = pts1 := rfl
  have hw0_Wu : IsUnit (kktMatrix pts1) := hw0_spec.1
  have hw0_inv : w0.kktInv = (kktMatrix pts1)⁻¹ := hw0_spec.2.1
  set lam1 : Fin 5 → ℝ := ![0, 0, 1, -2, 1]
  set c1 : ℝ := 10
  set g1 : Euc 2 := mkEuc2 6 (-1)
  set B1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 0]]
  set r1 : Fin 5 → ℝ := fun j ↦ f (pts1 j) - evalQuad 0 0 0 (pts1 j)
  have hkkt1 : (kktMatrix pts1).mulVec (kktParamsVec lam1 c1 g1) = kktRHS r1 := by
    rw [kkt_mulVec_eq_iff]
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · fin_cases i <;>
        simp [diffQuad_def, pts1, lam1, c1, g1, r1, f, evalQuad_def, PiLp.inner_apply,
          Fin.sum_univ_succ] <;> norm_num
    · simp [Fin.sum_univ_succ, lam1]; norm_num
    · ext t; fin_cases t <;> simp [Fin.sum_univ_succ, lam1, pts1]; norm_num
  have hum1 := updateModelFromKKT_eq_of_kkt f pts1 hw0_inv hw0_Wu 0 0 0 hkkt1
  have hw0C : w0.quadC = c1 := by
    change (updateModelFromKKT f pts1 w0.kktInv 0 0 0).1 = c1; rw [hum1, zero_add]
  have hw0G : w0.quadG = g1 := by
    change (updateModelFromKKT f pts1 w0.kktInv 0 0 0).2.1 = g1
    rw [hum1]; dsimp only; rw [zero_add]
  have hw0B_hess : kktHessian pts1 lam1 = B1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [kktHessian_apply, Fin.sum_univ_succ, lam1, pts1, B1] <;> norm_num
  have hw0B : w0.quadB = B1 := by
    change (updateModelFromKKT f pts1 w0.kktInv 0 0 0).2.2 = B1
    rw [hum1]; dsimp only; rw [zero_add, hw0B_hess]
  have hw0_rad : w0.radius = 1 := hrad0
  have hargmin_w0 : argminFin (fun j ↦ f (w0.pts j)) = 4 := by
    refine argminFin_eq_of_lt fun j hj ↦ ?_
    fin_cases j <;> simp [hw0_pts, pts1, f] at hj ⊢ <;> norm_num
  have hargmax_w0 : argmaxFin (fun j ↦ f (w0.pts j)) = 0 := by
    refine argmaxFin_eq_of_lt fun j hj ↦ ?_
    fin_cases j <;> simp [hw0_pts, pts1, f] at hj ⊢ <;> norm_num
  have hxOpt0 : w0.pts (argminFin fun j ↦ f (w0.pts j)) = mkEuc2 (-2) 1 := by
    rw [hargmin_w0, hw0_pts]; ext i; fin_cases i <;> simp [pts1]
  have htcg0 :
      tcgStep w0.quadG w0.quadB (w0.pts (argminFin fun j ↦ f (w0.pts j)))
          w0.radius prm.tcgTol prm.tcgMaxIter =
        (1 / Real.sqrt 5) • mkEuc2 (-2) 1 := by
    rw [hw0G, hw0B, hw0_rad, hxOpt0]; exact tcg_step1_witness (mkEuc2 (-2) 1) rfl
  set xNew0 := mkEuc2 (-2) 1 + (1 / Real.sqrt 5) • mkEuc2 (-2) 1
  have hs5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hf_xOpt0 : f (mkEuc2 (-2) 1) = 1 := by simp [f]; norm_num
  have hf_xNew0 : f xNew0 = 2 - 4 / Real.sqrt 5 := by
    simp only [f, xNew0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkEuc2_apply_zero,
      mkEuc2_apply_one]
    field_simp; ring_nf; rw [hs5_sq]; ring
  have hQ_xOpt0 : evalQuad c1 g1 B1 (mkEuc2 (-2) 1) = 1 := by
    simp [evalQuad_def, c1, g1, B1, PiLp.inner_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hQ_xNew0 : evalQuad c1 g1 B1 xNew0 = 1 + 4 / 5 - Real.sqrt 5 := by
    simp only [evalQuad_def, c1, g1, B1, xNew0, PiLp.inner_apply, PiLp.add_apply, PiLp.smul_apply,
      RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, smul_eq_mul, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mkEuc2_apply_zero,
      mkEuc2_apply_one]
    field_simp; ring_nf
    rw [show Real.sqrt 5 ^ 3 = Real.sqrt 5 ^ 2 * Real.sqrt 5 by ring, hs5_sq]; ring
  have hqRed0 : 0 < evalQuad c1 g1 B1 (mkEuc2 (-2) 1) - evalQuad c1 g1 B1 xNew0 := by
    rw [hQ_xOpt0, hQ_xNew0]; nlinarith [hs5_pos, hs5_sq]
  have hdiv : 1 < 4 / Real.sqrt 5 := (one_lt_div hs5_pos).mpr (by nlinarith [hs5_pos, hs5_sq])
  have hfRed0 : 0 < f (mkEuc2 (-2) 1) - f xNew0 := by rw [hf_xOpt0, hf_xNew0]; linarith
  have hrho0 : 0 < trRatio f w0.quadC w0.quadG w0.quadB
      (w0.pts (argminFin fun j ↦ f (w0.pts j)))
      (w0.pts (argminFin fun j ↦ f (w0.pts j)) +
        tcgStep w0.quadG w0.quadB (w0.pts (argminFin fun j ↦ f (w0.pts j)))
          w0.radius prm.tcgTol prm.tcgMaxIter) := by
    rw [htcg0, hxOpt0, hw0C, hw0G, hw0B, trRatio_def]
    change 0 < if 0 < evalQuad c1 g1 B1 (mkEuc2 (-2) 1) - evalQuad c1 g1 B1 xNew0 then _ else 0
    simp only [hqRed0, ↓reduceIte]; exact div_pos hfRed0 hqRed0
  have hB1_symm : B1.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [B1]
  have hacc0 := workerInnerStep_accepted_spec f prm w0 (by rw [hw0_pts]; exact hw0_Wu)
    (by rw [hw0_pts, hw0_inv]) (by rw [hw0B]; exact hB1_symm) hrho0 (by
      rw [hw0_inv, htcg0, hxOpt0, hargmax_w0, hw0_pts]
      exact sigma_2d_witness_ne_zero)
  have hw0'_step : w0' = workerInnerStep f prm w0 := rfl
  have hw0'_best : bestVal f w0'.pts = 2 - 4 / Real.sqrt 5 := by
    rw [hw0'_step, hacc0.2.2.2.1, htcg0, hxOpt0, hf_xNew0]
  have hw1'_ge : 4 ≤ bestVal f w1'.pts := by
    have hpts1 : w1.pts = flipCoord poisedPts5 1 := rfl
    have hw1_rad : w1.radius = 1 := hrad0
    have hpts1_ge : ∀ j : Fin 5, 4 ≤ f (w1.pts j) := fun j ↦ by
      fin_cases j <;> simp [hpts1, f] <;> norm_num
    have hargmin1 : argminFin (fun j ↦ f (w1.pts j)) = 0 := by
      refine argminFin_eq_of_lt fun j hj ↦ ?_
      fin_cases j <;> simp [hpts1, f] at hj ⊢ <;> norm_num
    have hxOpt1 : w1.pts (argminFin fun j ↦ f (w1.pts j)) = 0 := by
      rw [hargmin1]; ext i; fin_cases i <;> simp [hpts1]
    set p1 := tcgStep w1.quadG w1.quadB (w1.pts (argminFin fun j ↦ f (w1.pts j)))
      w1.radius prm.tcgTol prm.tcgMaxIter
    have hp1_norm : ‖p1‖ ≤ 1 :=
      (tcgStep_norm_le w1.quadG w1.quadB _ (hw1_rad ▸ zero_le_one)
        prm.tcgTol prm.tcgMaxIter).trans_eq hw1_rad
    have hxNew1_ge : 4 ≤ f (w1.pts (argminFin fun j ↦ f (w1.pts j)) + p1) := by
      rw [hxOpt1, zero_add]; exact quad_obj_norm_le_one_ge_four p1 hp1_norm
    exact workerInnerStep_bestVal_ge_of_pts prm w1 hpts1_ge hxNew1_ge
  have hw0'_lt_w1' : bestVal f w0'.pts < bestVal f w1'.pts := by rw [hw0'_best]; linarith
  have hsync_idx :
      argminFin (fun i : Fin 2 ↦
        bestVal f (workerInnerLoop f prm prm.innerSteps (workerFlipUpdate f st0 (axes i))).pts) =
        0 := by
    refine argminFin_eq_of_lt fun i hi ↦ ?_
    fin_cases i
    · exact absurd rfl hi
    · simpa [w0', w1'] using hw0'_lt_w1'
  have hst1_eq : st1 = ⟨w0'.pts, w0'.kktInv, w0'.quadC, w0'.quadG, w0'.quadB, w0'.radius⟩ := by
    change globalSync f
        (fun i ↦ workerInnerLoop f prm prm.innerSteps (workerFlipUpdate f st0 (axes i))) = _
    dsimp only [globalSync]
    rw [hsync_idx]
  have hst1_best : bestVal f st1.pts = 2 - 4 / Real.sqrt 5 := by
    rw [hst1_eq]; exact hw0'_best
  have hst1_lt : bestVal f st1.pts < bestVal f st0.pts := by
    rw [hst1_best, hbest0]
    have hdiv_pos : 0 < 4 / Real.sqrt 5 := div_pos (by norm_num) hs5_pos
    linarith
  have hst1_rad : 0 < st1.radius :=
    parallelFlippingEpoch_radius_pos f (by norm_num [prm]) (by rw [hrad0]; norm_num) axes
  exact ⟨hrad0, hbest0, hw0C, hw0G, hw0B, hw0'_step ▸ hacc0.1, hw0'_step ▸ hacc0.2.1,
    hw0'_best, hw1'_ge, hst1_eq, hst1_best, hst1_lt, hst1_rad⟩

end Witness2D

/-! ### Numerical Experiment Setup, Accuracy Metric, and Evaluation Profiles -/

section ExperimentsProfiles

/-- Number of unique Moré–Wild derivative-free benchmark problems. -/
def paperNumProblems : ℕ := 53

/-- Number of variations per Moré–Wild benchmark problem (smooth, non-smooth, noisy, etc.). -/
def paperVariations : ℕ := 10

/-- Total number of benchmark instances (`53 * 10 = 530`). -/
def paperTotalInstances : ℕ := 530

/-- Verification that `paperNumProblems * paperVariations = paperTotalInstances`. -/
theorem paperTotalInstances_eq : paperNumProblems * paperVariations = paperTotalInstances := by
  decide

/-- Problem dimension range `n ∈ [2, 12]`. -/
def paperDimRange : Set ℕ := Set.Icc 2 12

/-- Four convergence accuracy tolerances `τ ∈ {10⁻¹, 10⁻², 10⁻³, 10⁻⁴}`. -/
noncomputable def paperTolerances : Finset ℝ := {1 / 10, 1 / 100, 1 / 1000, 1 / 10000}

/-- Tested parallel machine counts `P ∈ {2, 4, 8}`. -/
def paperMachines : Finset ℕ := {2, 4, 8}

/-- Normalized accuracy reduction `f_acc^N = (f₀ - f_N) / (f₀ - f_best)`, guarded to `0` when
`f₀ ≤ f_best`. -/
noncomputable def fAcc (f0 fN fBest : ℝ) : ℝ :=
  if fBest < f0 then (f0 - fN) / (f0 - fBest) else 0

/-- Definitional unfolding of `fAcc`. -/
theorem fAcc_def (f0 fN fBest : ℝ) :
    fAcc f0 fN fBest = if fBest < f0 then (f0 - fN) / (f0 - fBest) else 0 := by rfl

/-- Nonnegativity of `fAcc` whenever `fN ≤ f0`. -/
theorem fAcc_nonneg {f0 fN fBest : ℝ} (hN : fN ≤ f0) : 0 ≤ fAcc f0 fN fBest := by
  rw [fAcc_def]
  split_ifs with h
  · exact div_nonneg (sub_nonneg.mpr hN) (sub_pos.mpr h).le
  · exact le_rfl

/-- Upper bound `fAcc ≤ 1` whenever `fBest ≤ fN`. -/
theorem fAcc_le_one {f0 fN fBest : ℝ} (hBest : fBest ≤ fN) : fAcc f0 fN fBest ≤ 1 := by
  rw [fAcc_def]
  split_ifs with h
  · rw [div_le_one (sub_pos.mpr h)]; linarith
  · exact zero_le_one

/-- Attainment `fAcc = 1` when `fBest < f0` and `fN = fBest`. -/
theorem fAcc_eq_one_of_eq {f0 fN fBest : ℝ} (h : fBest < f0) (heq : fN = fBest) :
    fAcc f0 fN fBest = 1 := by simp [fAcc_def, h, heq, (sub_pos.mpr h).ne']

/-- Solver convergence criterion: `fBest < f0` and `1 - τ ≤ f_acc^N`. -/
def solvesByAcc (τ f0 fN fBest : ℝ) : Prop :=
  fBest < f0 ∧ 1 - τ ≤ fAcc f0 fN fBest

/-- Definitional unfolding of `solvesByAcc`. -/
theorem solvesByAcc_def (τ f0 fN fBest : ℝ) :
    solvesByAcc τ f0 fN fBest ↔ fBest < f0 ∧ 1 - τ ≤ fAcc f0 fN fBest := Iff.rfl

/-- Moré–Wild gap equivalence: `1 - τ ≤ (f₀ - f_N) / (f₀ - f_best)` holds iff
`f_N ≤ f_best + τ * (f₀ - f_best)` (with `f_best < f₀`). -/
theorem solvesByAcc_iff_sub_le (τ f0 fN fBest : ℝ) :
    solvesByAcc τ f0 fN fBest ↔ fBest < f0 ∧ fN ≤ fBest + τ * (f0 - fBest) := by
  rw [solvesByAcc_def, fAcc_def]
  constructor
  · rintro ⟨hlt, hacc⟩
    simp only [hlt, ↓reduceIte, le_div_iff₀ (sub_pos.mpr hlt)] at hacc
    exact ⟨hlt, by linarith⟩
  · rintro ⟨hlt, hle⟩
    exact ⟨hlt, by simp only [hlt, ↓reduceIte, le_div_iff₀ (sub_pos.mpr hlt)]; linarith⟩

/-- Monotonicity of `solvesByAcc` in the accuracy tolerance `τ`. -/
theorem solvesByAcc_mono_tau {τ₁ τ₂ f0 fN fBest : ℝ} (hτ : τ₁ ≤ τ₂) :
    solvesByAcc τ₁ f0 fN fBest → solvesByAcc τ₂ f0 fN fBest := fun h ↦
  ⟨h.1, le_trans (by linarith) h.2⟩

/-- Antitonicity of `solvesByAcc` in the attained objective value `fN`. -/
theorem solvesByAcc_antitone_val {τ f0 fN₁ fN₂ fBest : ℝ} (hle : fN₁ ≤ fN₂) :
    solvesByAcc τ f0 fN₂ fBest → solvesByAcc τ f0 fN₁ fBest := by
  rw [solvesByAcc_iff_sub_le, solvesByAcc_iff_sub_le]
  exact fun ⟨hlt, h2⟩ ↦ ⟨hlt, hle.trans h2⟩

/-- Moré–Wild data profile `δ_a(β)` measuring the fraction of problems in `P` solved at
accuracy `τ` within normalized evaluation budget `β = N_f / (n + 1)`. -/
noncomputable def paperDataProfile {σ ι : Type*} (P : Finset ι)
    (f0 fBest : ι → ℝ) (bestAtBudget : σ → ι → ℝ) (evals : σ → ι → ℝ) (dim : ι → ℕ)
    (τ : ℝ) (s : σ) (beta : ℝ) : ℝ :=
  Optimization.dataProfile P (fun s p ↦ solvesByAcc τ (f0 p) (bestAtBudget s p) (fBest p))
    evals dim s beta

/-- Definitional unfolding of `paperDataProfile`. -/
theorem paperDataProfile_def {σ ι : Type*} (P : Finset ι)
    (f0 fBest : ι → ℝ) (bestAtBudget : σ → ι → ℝ) (evals : σ → ι → ℝ) (dim : ι → ℕ)
    (τ : ℝ) (s : σ) (beta : ℝ) :
    paperDataProfile P f0 fBest bestAtBudget evals dim τ s beta =
      Optimization.dataProfile P (fun s p ↦ solvesByAcc τ (f0 p) (bestAtBudget s p) (fBest p))
        evals dim s beta := by rfl

/-- Nonnegativity of `paperDataProfile`. -/
theorem paperDataProfile_nonneg {σ ι : Type*} (P : Finset ι)
    (f0 fBest : ι → ℝ) (bestAtBudget : σ → ι → ℝ) (evals : σ → ι → ℝ) (dim : ι → ℕ)
    (τ : ℝ) (s : σ) (beta : ℝ) :
    0 ≤ paperDataProfile P f0 fBest bestAtBudget evals dim τ s beta :=
  Optimization.dataProfile_nonneg _ _ _ _ _ _

/-- Upper bound `paperDataProfile ≤ 1`. -/
theorem paperDataProfile_le_one {σ ι : Type*} (P : Finset ι)
    (f0 fBest : ι → ℝ) (bestAtBudget : σ → ι → ℝ) (evals : σ → ι → ℝ) (dim : ι → ℕ)
    (τ : ℝ) (s : σ) (beta : ℝ) :
    paperDataProfile P f0 fBest bestAtBudget evals dim τ s beta ≤ 1 :=
  Optimization.dataProfile_le_one _ _ _ _ _ _

/-- Monotonicity of `paperDataProfile` in the normalized evaluation budget `β`. -/
theorem paperDataProfile_mono_beta {σ ι : Type*} (P : Finset ι)
    (f0 fBest : ι → ℝ) (bestAtBudget : σ → ι → ℝ) (evals : σ → ι → ℝ) (dim : ι → ℕ)
    (τ : ℝ) (s : σ) :
    Monotone (paperDataProfile P f0 fBest bestAtBudget evals dim τ s) :=
  Optimization.dataProfile_mono _ _ _ _ _

/-- Monotonicity of `paperDataProfile` in the accuracy tolerance `τ`. -/
theorem paperDataProfile_mono_tau {σ ι : Type*} (P : Finset ι)
    (f0 fBest : ι → ℝ) (bestAtBudget : σ → ι → ℝ) (evals : σ → ι → ℝ) (dim : ι → ℕ)
    (s : σ) (beta : ℝ) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    paperDataProfile P f0 fBest bestAtBudget evals dim τ₁ s beta ≤
      paperDataProfile P f0 fBest bestAtBudget evals dim τ₂ s beta := by
  classical
  simp only [paperDataProfile_def, Optimization.dataProfile_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Nat.cast_le.mpr (Finset.card_le_card fun p hp ↦ ?_)
  rw [Finset.mem_filter, Optimization.dataRatio_le_coe_iff] at hp ⊢
  exact ⟨hp.1, solvesByAcc_mono_tau hτ hp.2.1, hp.2.2⟩

/-- Dolan–Moré performance profile `ρ_a(α)` measuring the fraction of problems in `P` whose
evaluation ratio against the best solver in `S` is at most `α`. -/
noncomputable def paperPerfProfile {σ ι : Type*} (S : Finset σ) (P : Finset ι)
    (f0 fBest : ι → ℝ) (bestAtBudget : σ → ι → ℝ) (evals : σ → ι → ℝ)
    (τ : ℝ) (s : σ) (alpha : ℝ) : ℝ :=
  MonotoneEquation.perfProfile S P
    (fun s p ↦ solvesByAcc τ (f0 p) (bestAtBudget s p) (fBest p)) evals s alpha

/-- Definitional unfolding of `paperPerfProfile`. -/
theorem paperPerfProfile_def {σ ι : Type*} (S : Finset σ) (P : Finset ι)
    (f0 fBest : ι → ℝ) (bestAtBudget : σ → ι → ℝ) (evals : σ → ι → ℝ)
    (τ : ℝ) (s : σ) (alpha : ℝ) :
    paperPerfProfile S P f0 fBest bestAtBudget evals τ s alpha =
      MonotoneEquation.perfProfile S P
        (fun s p ↦ solvesByAcc τ (f0 p) (bestAtBudget s p) (fBest p)) evals s alpha := by rfl

/-- Nonnegativity of `paperPerfProfile`. -/
theorem paperPerfProfile_nonneg {σ ι : Type*} (S : Finset σ) (P : Finset ι)
    (f0 fBest : ι → ℝ) (bestAtBudget : σ → ι → ℝ) (evals : σ → ι → ℝ)
    (τ : ℝ) (s : σ) (alpha : ℝ) :
    0 ≤ paperPerfProfile S P f0 fBest bestAtBudget evals τ s alpha :=
  MonotoneEquation.perfProfile_nonneg _ _ _ _ _ _

/-- Upper bound `paperPerfProfile ≤ 1`. -/
theorem paperPerfProfile_le_one {σ ι : Type*} (S : Finset σ) (P : Finset ι)
    (f0 fBest : ι → ℝ) (bestAtBudget : σ → ι → ℝ) (evals : σ → ι → ℝ)
    (τ : ℝ) (s : σ) (alpha : ℝ) :
    paperPerfProfile S P f0 fBest bestAtBudget evals τ s alpha ≤ 1 :=
  MonotoneEquation.perfProfile_le_one _ _ _ _ _ _

/-- Monotonicity of `paperPerfProfile` in the performance ratio threshold `α`. -/
theorem paperPerfProfile_mono_alpha {σ ι : Type*} (S : Finset σ) (P : Finset ι)
    (f0 fBest : ι → ℝ) (bestAtBudget : σ → ι → ℝ) (evals : σ → ι → ℝ)
    (τ : ℝ) (s : σ) :
    Monotone (paperPerfProfile S P f0 fBest bestAtBudget evals τ s) :=
  MonotoneEquation.perfProfile_mono _ _ _ _ _

/-- **Concrete `Fin 3 × Fin 2` Benchmark Witness**: three solvers (`0` = parallel flipping, `1`,
`2`) on two benchmark problems (`dim ∈ [2, 12]`) at tolerance `τ = 10⁻² ∈ paperTolerances`,
exercising `solvesByAcc`, `paperDataProfile`, and `paperPerfProfile` across low-budget (`β = 2`)
and unit-ratio (`α = 1`, `α = 2`) regimes. -/
theorem paperBenchmark_fin3_witness :
    let P : Finset (Fin 2) := Finset.univ
    let S : Finset (Fin 3) := Finset.univ
    let dim : Fin 2 → ℕ := ![2, 4]
    let f0 : Fin 2 → ℝ := ![10, 20]
    let fBest : Fin 2 → ℝ := ![0, 0]
    let τ : ℝ := 1 / 100
    let bestAtBudget : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![0, 0], ![0, 1]]
    let evals : Fin 3 → Fin 2 → ℝ := ![![6, 10], ![12, 15], ![9, 25]]
    τ ∈ paperTolerances ∧
      (∀ p : Fin 2, dim p ∈ paperDimRange) ∧
      paperDataProfile P f0 fBest bestAtBudget evals dim τ 0 2 = 1 ∧
      paperDataProfile P f0 fBest bestAtBudget evals dim τ 1 2 = 0 ∧
      paperDataProfile P f0 fBest bestAtBudget evals dim τ 2 2 = 0 ∧
      paperDataProfile P f0 fBest bestAtBudget evals dim τ 1 3 = 1 / 2 ∧
      paperPerfProfile S P f0 fBest bestAtBudget evals τ 0 1 = 1 ∧
      paperPerfProfile S P f0 fBest bestAtBudget evals τ 1 1 = 0 ∧
      paperPerfProfile S P f0 fBest bestAtBudget evals τ 1 2 = 1 ∧
      paperPerfProfile S P f0 fBest bestAtBudget evals τ 2 2 = 1 / 2 := by
  classical
  dsimp only
  set P : Finset (Fin 2) := Finset.univ
  set S : Finset (Fin 3) := Finset.univ
  set dim : Fin 2 → ℕ := ![2, 4]
  set f0 : Fin 2 → ℝ := ![10, 20]
  set fBest : Fin 2 → ℝ := ![0, 0]
  set τ : ℝ := 1 / 100
  set bestAtBudget : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![0, 0], ![0, 1]]
  set evals : Fin 3 → Fin 2 → ℝ := ![![6, 10], ![12, 15], ![9, 25]]
  let solves := fun (s : Fin 3) (p : Fin 2) ↦ solvesByAcc τ (f0 p) (bestAtBudget s p) (fBest p)
  have hsol_iff : ∀ s p, solves s p ↔ ¬ (s = 2 ∧ p = 1) := fun s p ↦ by
    fin_cases s <;> fin_cases p <;>
      simp [solves, solvesByAcc_iff_sub_le, f0, fBest, bestAtBudget, τ]; norm_num
  have hmin0 : MonotoneEquation.minSolverCost S solves evals 0 = 6 := by
    refine le_antisymm ?_ (MonotoneEquation.le_minSolverCost S solves evals
      ⟨0, Finset.mem_univ _, (hsol_iff 0 0).mpr (by decide)⟩ fun s _ _ ↦ ?_)
    · simpa [evals] using MonotoneEquation.minSolverCost_le S solves evals
        (Finset.mem_univ (0 : Fin 3)) ((hsol_iff 0 0).mpr (by decide))
    · fin_cases s <;> norm_num [evals]
  have hmin1 : MonotoneEquation.minSolverCost S solves evals 1 = 10 := by
    refine le_antisymm ?_ (MonotoneEquation.le_minSolverCost S solves evals
      ⟨0, Finset.mem_univ _, (hsol_iff 0 1).mpr (by decide)⟩ fun s _ hsol ↦ ?_)
    · simpa [evals] using MonotoneEquation.minSolverCost_le S solves evals
        (Finset.mem_univ (0 : Fin 3)) ((hsol_iff 0 1).mpr (by decide))
    · fin_cases s <;>
        [norm_num [evals]; norm_num [evals]; exact absurd hsol (by rw [hsol_iff]; decide)]
  have hτ_mem : τ ∈ paperTolerances := by simp [τ, paperTolerances]
  have hdim_mem : ∀ p : Fin 2, dim p ∈ paperDimRange := fun p ↦ by
    fin_cases p <;> simp [dim, paperDimRange]
  have hd_eq : ∀ (s : Fin 3) (b : ℝ) (T : Finset (Fin 2)),
      (∀ p : Fin 2, p ∈ T ↔ solves s p ∧ evals s p / ((dim p : ℝ) + 1) ≤ b) →
      paperDataProfile P f0 fBest bestAtBudget evals dim τ s b = (T.card : ℝ) / 2 := by
    intro s b T hT
    rw [paperDataProfile_def, Optimization.dataProfile_def]
    have hf : P.filter (fun p ↦
        Optimization.dataRatio solves evals dim s p ≤ ((b : ℝ) : WithTop ℝ)) = T := by
      ext p; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and,
        Optimization.dataRatio_le_coe_iff]; exact (hT p).symm
    change ((P.filter (fun p ↦ Optimization.dataRatio solves evals dim s p ≤
      ((b : ℝ) : WithTop ℝ))).card : ℝ) / (P.card : ℝ) = (T.card : ℝ) / 2
    rw [hf]; norm_num [P]
  have hd02 : paperDataProfile P f0 fBest bestAtBudget evals dim τ 0 2 = 1 := by
    rw [hd_eq 0 2 P fun p ↦ by fin_cases p <;> simp [P, hsol_iff, evals, dim] <;> norm_num]
    norm_num [P]
  have hd12 : paperDataProfile P f0 fBest bestAtBudget evals dim τ 1 2 = 0 := by
    rw [hd_eq 1 2 ∅ fun p ↦ by fin_cases p <;> simp [hsol_iff, evals, dim] <;> norm_num]; norm_num
  have hd22 : paperDataProfile P f0 fBest bestAtBudget evals dim τ 2 2 = 0 := by
    rw [hd_eq 2 2 ∅ fun p ↦ by fin_cases p <;> simp [hsol_iff, evals, dim]; norm_num]; norm_num
  have hd13 : paperDataProfile P f0 fBest bestAtBudget evals dim τ 1 3 = 1 / 2 := by
    rw [hd_eq 1 3 {1} fun p ↦ by fin_cases p <;> simp [hsol_iff, evals, dim] <;> norm_num]
    norm_num
  have hr00 : MonotoneEquation.perfRatio S solves evals 0 0 = ((1 : ℝ) : WithTop ℝ) := by
    rw [MonotoneEquation.perfRatio_of_solves _ _ _ ((hsol_iff 0 0).mpr (by decide)), hmin0]
    norm_num [evals]
  have hr01 : MonotoneEquation.perfRatio S solves evals 0 1 = ((1 : ℝ) : WithTop ℝ) := by
    rw [MonotoneEquation.perfRatio_of_solves _ _ _ ((hsol_iff 0 1).mpr (by decide)), hmin1]
    norm_num [evals]
  have hr10 : MonotoneEquation.perfRatio S solves evals 1 0 = ((2 : ℝ) : WithTop ℝ) := by
    rw [MonotoneEquation.perfRatio_of_solves _ _ _ ((hsol_iff 1 0).mpr (by decide)), hmin0]
    norm_num [evals]
  have hr11 : MonotoneEquation.perfRatio S solves evals 1 1 = ((3 / 2 : ℝ) : WithTop ℝ) := by
    rw [MonotoneEquation.perfRatio_of_solves _ _ _ ((hsol_iff 1 1).mpr (by decide)), hmin1]
    norm_num [evals]
  have hr20 : MonotoneEquation.perfRatio S solves evals 2 0 = ((3 / 2 : ℝ) : WithTop ℝ) := by
    rw [MonotoneEquation.perfRatio_of_solves _ _ _ ((hsol_iff 2 0).mpr (by decide)), hmin0]
    norm_num [evals]
  have hr21 : MonotoneEquation.perfRatio S solves evals 2 1 = ⊤ :=
    MonotoneEquation.perfRatio_eq_top_of_not_solves _ _ _ (by rw [hsol_iff]; decide)
  have hp01 : paperPerfProfile S P f0 fBest bestAtBudget evals τ 0 1 = 1 := by
    rw [paperPerfProfile_def]
    refine MonotoneEquation.perfProfile_eq_one_of_forall S P solves evals Finset.univ_nonempty ?_
    intro p _; fin_cases p <;> simp [hr00, hr01]
  have hp11 : paperPerfProfile S P f0 fBest bestAtBudget evals τ 1 1 = 0 := by
    rw [paperPerfProfile_def, MonotoneEquation.perfProfile_def]
    have hf : P.filter (fun p ↦ MonotoneEquation.perfRatio S solves evals 1 p ≤
        ((1 : ℝ) : WithTop ℝ)) = ∅ := by
      ext p; fin_cases p <;> simp [hr10, hr11]; norm_num
    change ((P.filter (fun p ↦ MonotoneEquation.perfRatio S solves evals 1 p ≤
      ((1 : ℝ) : WithTop ℝ))).card : ℝ) / (P.card : ℝ) = 0
    rw [hf]; norm_num [P]
  have hp12 : paperPerfProfile S P f0 fBest bestAtBudget evals τ 1 2 = 1 := by
    rw [paperPerfProfile_def]
    refine MonotoneEquation.perfProfile_eq_one_of_forall S P solves evals Finset.univ_nonempty ?_
    intro p _; fin_cases p
    · dsimp; rw [hr10]; exact WithTop.coe_le_coe.mpr le_rfl
    · dsimp; rw [hr11]; exact WithTop.coe_le_coe.mpr (by norm_num)
  have hp22 : paperPerfProfile S P f0 fBest bestAtBudget evals τ 2 2 = 1 / 2 := by
    rw [paperPerfProfile_def, MonotoneEquation.perfProfile_def]
    have hf : P.filter (fun p ↦ MonotoneEquation.perfRatio S solves evals 2 p ≤
        ((2 : ℝ) : WithTop ℝ)) = {0} := by
      ext p; fin_cases p
      · dsimp; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          iff_true, hr20]
        exact WithTop.coe_le_coe.mpr (by norm_num)
      · dsimp; simp [hr21]
    change ((P.filter (fun p ↦ MonotoneEquation.perfRatio S solves evals 2 p ≤
      ((2 : ℝ) : WithTop ℝ))).card : ℝ) / (P.card : ℝ) = 1 / 2
    rw [hf]; norm_num [P]
  exact ⟨hτ_mem, hdim_mem, hd02, hd12, hd22, hd13, hp01, hp11, hp12, hp22⟩

end ExperimentsProfiles

end Papers.arxiv_2607_22538
