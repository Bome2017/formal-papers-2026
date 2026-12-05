module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Larsson, Frederik Fabricius-Bjerre,
   "How to Train Your Intercept: A Comparison of Intercept Update Strategies in Coordinate
   Descent", arXiv:2610.18043 (v1), https://arxiv.org/abs/2610.18043v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Order.LeftRight
public import Papers.arxiv_2610_18043.FrozenBlockRate
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Topology.Algebra.Order.Field

/-!
# Frozen Pass-Count Asymptotics, Centering-Sweep Invariance, and Sweep Matrices

Formalizes the integer pass-count optimality characterizations, asymptotic pass-count ratio
limits, curvature-weighted mean squared coupling, centering-sweep invariance, frozen coordinate
sweep matrices, Armijo first-trial acceptance of the bare-Lipschitz gradient step, and a
non-degenerate $3 \times 3$ active-set instantiation from Supplement S1.1 of Johan Larsson and
Frederik Fabricius-Bjerre, *"How to Train Your Intercept: A Comparison of Intercept Update
Strategies in Coordinate Descent"* (`arXiv:2610.18043v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_18043.contractionPassCount`,
  `Papers.arxiv_2610_18043.newtonPassCount`,
  `Papers.arxiv_2610_18043.gradientPassCount`,
  `Papers.arxiv_2610_18043.abs_pow_mul_le_iff_contractionPassCount_le`,
  `Papers.arxiv_2610_18043.newtonFrozenPass_abs_fst_le_iff`,
  `Papers.arxiv_2610_18043.gradientFrozenPass_abs_fst_le_iff`: guarded integer pass counts
  $T_{\mathrm{N}}(\varepsilon)$ and $T_{\mathrm{G}}(\varepsilon)$, their universal exact iff
  characterization $|r^k a_0| \le \varepsilon |a_0| \iff T(\varepsilon) \le k$ for all
  $r \in [0, 1)$, $\varepsilon > 0$, $a_0 \ne 0$, and $k \in \mathbb{N}$, single-pass behavior
  $T_{\mathrm{N}}(\varepsilon) = 1$ once $\kappa \le \varepsilon < 1$, and finite-pass
  attainability of $T_{\mathrm{G}}(\varepsilon)$ at fixed tolerance.
- `Papers.arxiv_2610_18043.asymptoticPassRatio`,
  `Papers.arxiv_2610_18043.tendsto_passCount_ratio`,
  `Papers.arxiv_2610_18043.tendsto_asymptotic_ratio_strong_coupling`,
  `Papers.arxiv_2610_18043.tendsto_asymptotic_ratio_strong_coupling_curvatures`,
  `Papers.arxiv_2610_18043.tendsto_asymptotic_ratio_weak_coupling`: exact $\varepsilon \to 0^+$
  limit of $T_{\mathrm{G}}(\varepsilon) / T_{\mathrm{N}}(\varepsilon)$, strong-coupling limit
  $1/q = L_0 / H_{00}$ as $\kappa \to 1^-$, and weak-coupling divergence to $+\infty$ as
  $\kappa \to 0^+$ for $0 < q < 1$.
- `Papers.arxiv_2610_18043.weightedMeanSqCoupling`,
  `Papers.arxiv_2610_18043.centeringSweepDesign`,
  `Papers.arxiv_2610_18043.centeringInterceptShift`,
  `Papers.arxiv_2610_18043.lassoLambdaMax`,
  `Papers.arxiv_2610_18043.isMinOn_primalObjective_centeringSweepDesign_iff`,
  `Papers.arxiv_2610_18043.hessian00_centeringSweepDesign`,
  `Papers.arxiv_2610_18043.lassoLambdaMax_centeringSweepDesign`: curvature-weighted mean
  squared coupling $\bar\rho^2 \in [0, 1]$ and exact invariance along the centering sweep
  $X(\alpha) = (X - (1 - \alpha)\bar x^\top) / s$ of linear predictors $\hat\eta$, composite
  primal minimizers $\beta^\star$, intercept curvature $H_{00}$, and null-model threshold
  $\lambda_{\max}$.
- `Papers.arxiv_2610_18043.newtonInterceptStepMatrix`,
  `Papers.arxiv_2610_18043.gradientInterceptStepMatrix`,
  `Papers.arxiv_2610_18043.gradientInterceptStepMatrix_eq_affine_comb`,
  `Papers.arxiv_2610_18043.armijoCondition_gradientInterceptUpdate_first_trial`,
  `Papers.arxiv_2610_18043.exists_fin2_frozenBlockRate_instantiation`: frozen sweep intercept
  matrices $E_{\mathrm{N}}$, $E_{\mathrm{G}}$ with $E_{\mathrm{G}} = (1 - q) I + q E_{\mathrm{N}}$
  and $E_{\mathrm{G}} C_\pi = (1 - q) C_\pi + q E_{\mathrm{N}} C_\pi$, first-trial Armijo
  acceptance of the bare-Lipschitz gradient step for $c \le 1/2$, and concrete $3 \times 3$
  positive-definite instantiation on $A = \mathrm{Fin}\,2$.

## Source correspondence

- `main.tex`, Supplement `sec-s-rate` (S1.1), Proposition
  `prp-frozen-block-rate` and Equation `eq-frozen-block-rate` (lines 2501–2526), curvature-weighted
  mean coupling and Equation `eq-centering-sweep` (lines 2530–2549), frozen permuted-sweep pass
  matrices (lines 2581–2588), and Armijo backtracking analysis of the Lipschitz gradient step
  (lines 2652–2663) of `arXiv:2610.18043v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_18043

open scoped BigOperators Matrix NNReal Topology
open Filter Real Set Finset

/-! ### 1. Guarded integer pass counts and universal optimality -/

section GuardedPassCounts

/-- Guarded integer pass count required for a contraction factor $r$ to reduce a nonzero error
magnitude by a tolerance factor $\varepsilon$. -/
noncomputable def contractionPassCount (r ε : ℝ) : ℕ :=
  if ε ≤ 0 then 0 else if 1 ≤ ε then 0 else if r ≤ 0 then 1 else if 1 ≤ r then 0
  else ⌈Real.log ε / Real.log r⌉₊

theorem contractionPassCount_def :
    contractionPassCount = fun r ε ↦
      if ε ≤ 0 then 0 else if 1 ≤ ε then 0 else if r ≤ 0 then 1 else if 1 ≤ r then 0
      else ⌈Real.log ε / Real.log r⌉₊ := (rfl)

/-- Guarded integer pass count $T_{\mathrm{N}}(\varepsilon)$ for the Newton frozen two-block
strategy with collective coupling $\kappa$. -/
noncomputable def newtonPassCount (κ ε : ℝ) : ℕ :=
  contractionPassCount (newtonContraction κ) ε

theorem newtonPassCount_def :
    newtonPassCount = fun κ ε ↦ contractionPassCount (newtonContraction κ) ε := (rfl)

@[simp]
theorem newtonPassCount_apply (κ ε : ℝ) :
    newtonPassCount κ ε = contractionPassCount κ ε := by
  rw [newtonPassCount_def]
  dsimp only
  rw [newtonContraction_apply]

/-- Guarded integer pass count $T_{\mathrm{G}}(\varepsilon)$ for the gradient frozen two-block
strategy with curvature ratio $q = H_{00} / L_0$ and collective coupling $\kappa$. -/
noncomputable def gradientPassCount (q κ ε : ℝ) : ℕ :=
  contractionPassCount (gradientContraction q κ) ε

theorem gradientPassCount_def :
    gradientPassCount = fun q κ ε ↦ contractionPassCount (gradientContraction q κ) ε := (rfl)

@[simp]
theorem gradientPassCount_apply (q κ ε : ℝ) :
    gradientPassCount q κ ε = contractionPassCount (1 - q * (1 - κ)) ε := by
  rw [gradientPassCount_def]
  dsimp only
  rw [gradientContraction_apply]

/-- On the interior regime $r \in (0, 1)$ and $\varepsilon \in (0, 1)$, the guarded pass count
evaluates to $\lceil \log \varepsilon / \log r \rceil_+$. -/
theorem contractionPassCount_of_mem_Ioo {r ε : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    contractionPassCount r ε = ⌈Real.log ε / Real.log r⌉₊ := by
  rw [contractionPassCount_def]; dsimp only
  split_ifs with h1 h2 h3 h4 <;> linarith

/-- When $\varepsilon \ge 1$, zero passes already achieve the tolerance factor $\varepsilon$. -/
theorem contractionPassCount_of_one_le {r ε : ℝ} (hε1 : 1 ≤ ε) :
    contractionPassCount r ε = 0 := by
  rw [contractionPassCount_def]; dsimp only; split_ifs <;> rfl

/-- When $r \le 0$ and $\varepsilon \in (0, 1)$, a single pass reduces any error to $0 \le
\varepsilon |a_0|$ if $r = 0$, so the guarded pass count equals $1$. -/
theorem contractionPassCount_of_nonpos {r ε : ℝ} (hr0 : r ≤ 0) (hε0 : 0 < ε) (hε1 : ε < 1) :
    contractionPassCount r ε = 1 := by
  rw [contractionPassCount_def]; dsimp only
  split_ifs <;> linarith

private lemma pow_le_iff_contractionPassCount_le {r ε : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (hε : 0 < ε) (k : ℕ) :
    r ^ k ≤ ε ↔ contractionPassCount r ε ≤ k := by
  rcases hr with ⟨hr0, hr1⟩
  by_cases hε1 : 1 ≤ ε
  · rw [contractionPassCount_of_one_le hε1]
    exact ⟨fun _ ↦ Nat.zero_le k, fun _ ↦ (pow_le_one₀ hr0 hr1.le).trans hε1⟩
  · push Not at hε1
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · rw [contractionPassCount_of_nonpos le_rfl hε hε1]
      cases k with
      | zero => simp only [pow_zero, Nat.reduceLeDiff, iff_false, not_le]; exact hε1
      | succ k => simp [hε.le]
    · rw [contractionPassCount_of_mem_Ioo hr_pos hr1 hε hε1, Nat.ceil_le]
      have hlogr : Real.log r < 0 := Real.log_neg hr_pos hr1
      rw [div_le_iff_of_neg hlogr, ← Real.log_pow, Real.log_le_log_iff (pow_pos hr_pos k) hε]

/-- Universal exact optimality characterization of `contractionPassCount`: for every contraction
factor $r \in [0, 1)$, tolerance $\varepsilon > 0$, nonzero initial error $a_0 \ne 0$, and pass
number $k \in \mathbb{N}$, $|r^k a_0| \le \varepsilon |a_0|$ holds if and only if
$\mathrm{contractionPassCount}\,r\,\varepsilon \le k$. -/
theorem abs_pow_mul_le_iff_contractionPassCount_le {r ε a0 : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) (hε : 0 < ε) (ha0 : a0 ≠ 0) (k : ℕ) :
    |r ^ k * a0| ≤ ε * |a0| ↔ contractionPassCount r ε ≤ k := by
  rw [abs_mul, abs_of_nonneg (pow_nonneg hr.1 k), mul_le_mul_iff_left₀ (abs_pos.mpr ha0)]
  exact pow_le_iff_contractionPassCount_le hr hε k

section FrozenOperatorPassCounts

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Exact pass-count characterization for the Newton frozen pass operator: from any initial error
$(a_0, \beta_0)$ with $a_0 \ne 0$ on a positive-definite frozen two-block Hessian, $k$ Newton
passes reduce the intercept error magnitude within $\varepsilon |a_0|$ if and only if
$T_{\mathrm{N}}(\varepsilon) \le k$. -/
theorem newtonFrozenPass_abs_fst_le_iff {H00 : ℝ} {hA0 : A → ℝ} {HAA : Matrix A A ℝ}
    (hH : (frozenBlockHessian H00 hA0 HAA).PosDef) {ε a0 : ℝ} (hε : 0 < ε) (ha0 : a0 ≠ 0)
    (β0 : A → ℝ) (k : ℕ) :
    |(((newtonFrozenPass H00 hA0 HAA) ^ k) (a0, β0)).1| ≤ ε * |a0| ↔
      newtonPassCount (collectiveCoupling H00 hA0 HAA) ε ≤ k := by
  have h00 : 0 < H00 := pos_H00_of_posDef hH
  rw [newtonFrozenPass_pow_fst h00.ne', newtonContraction_apply, newtonPassCount_apply]
  exact abs_pow_mul_le_iff_contractionPassCount_le (collectiveCoupling_mem_Ico hH) hε ha0 k

/-- Exact pass-count characterization for the gradient-strategy frozen pass operator: when
$H_{00} \le L_0$ on a positive-definite frozen two-block Hessian and $a_0 \ne 0$, $k$ gradient
passes reduce the intercept error magnitude within $\varepsilon |a_0|$ if and only if
$T_{\mathrm{G}}(\varepsilon) \le k$. -/
theorem gradientFrozenPass_abs_fst_le_iff {H00 L0 : ℝ} {hA0 : A → ℝ} {HAA : Matrix A A ℝ}
    (hH : (frozenBlockHessian H00 hA0 HAA).PosDef) (hL0 : H00 ≤ L0)
    {ε a0 : ℝ} (hε : 0 < ε) (ha0 : a0 ≠ 0) (β0 : A → ℝ) (k : ℕ) :
    |(((gradientFrozenPass H00 L0 hA0 HAA) ^ k) (a0, β0)).1| ≤ ε * |a0| ↔
      gradientPassCount (H00 / L0) (collectiveCoupling H00 hA0 HAA) ε ≤ k := by
  have h00 : 0 < H00 := pos_H00_of_posDef hH
  have hL0_pos : 0 < L0 := h00.trans_le hL0
  have hκ := collectiveCoupling_mem_Ico hH
  have hrG := gradientContraction_mem_Ico (div_pos h00 hL0_pos) ((div_le_one hL0_pos).mpr hL0)
    hκ.1 hκ.2
  rw [gradientFrozenPass_pow_fst h00.ne' hL0_pos.ne', gradientPassCount_def]
  exact abs_pow_mul_le_iff_contractionPassCount_le hrG hε ha0 k

/-- At any fixed tolerance $\varepsilon > 0$, executing $k = T_{\mathrm{G}}(\varepsilon)$ finite
gradient passes achieves the target intercept reduction $\le \varepsilon |a_0|$ for all initial
errors $(a_0, \beta_0)$ (including $\kappa = 0$ and $a_0 = 0$). -/
theorem gradientFrozenPass_abs_fst_le_at_passCount {H00 L0 : ℝ} {hA0 : A → ℝ}
    {HAA : Matrix A A ℝ} (hH : (frozenBlockHessian H00 hA0 HAA).PosDef) (hL0 : H00 ≤ L0)
    {ε : ℝ} (hε : 0 < ε) (a0 : ℝ) (β0 : A → ℝ) :
    let k := gradientPassCount (H00 / L0) (collectiveCoupling H00 hA0 HAA) ε
    |(((gradientFrozenPass H00 L0 hA0 HAA) ^ k) (a0, β0)).1| ≤ ε * |a0| := by
  dsimp only
  by_cases ha0 : a0 = 0
  · subst ha0
    have h00 : 0 < H00 := pos_H00_of_posDef hH
    rw [gradientFrozenPass_pow_fst h00.ne' (h00.trans_le hL0).ne']; simp
  · exact (gradientFrozenPass_abs_fst_le_iff hH hL0 hε ha0 β0 _).mpr le_rfl

end FrozenOperatorPassCounts

/-- Fixed-tolerance single-pass regime for Newton: whenever $0 \le \kappa \le \varepsilon < 1$ and
$\varepsilon > 0$, Newton requires exactly one pass ($T_{\mathrm{N}}(\varepsilon) = 1$), including
at $\kappa = 0$. -/
theorem newtonPassCount_eq_one_of_le_tol {κ ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hκ0 : 0 ≤ κ) (hκε : κ ≤ ε) :
    newtonPassCount κ ε = 1 := by
  rw [newtonPassCount_apply]
  rcases eq_or_lt_of_le hκ0 with rfl | hκ_pos
  · exact contractionPassCount_of_nonpos le_rfl hε0 hε1
  · have hκ1 : κ < 1 := hκε.trans_lt hε1
    rw [contractionPassCount_of_mem_Ioo hκ_pos hκ1 hε0 hε1]
    have hlogκ : Real.log κ < 0 := Real.log_neg hκ_pos hκ1
    have hpos : 0 < Real.log ε / Real.log κ :=
      div_pos_of_neg_of_neg (Real.log_neg hε0 hε1) hlogκ
    have hle : Real.log ε / Real.log κ ≤ 1 := by
      rw [div_le_iff_of_neg hlogκ, one_mul]; exact Real.log_le_log hκ_pos hκε
    exact le_antisymm (Nat.ceil_le.mpr (by simpa using hle))
      (Nat.succ_le_of_lt (Nat.ceil_pos.mpr hpos))

/-- When $q = 1$, the gradient and Newton guarded pass counts coincide for all $\kappa$ and
$\varepsilon$. -/
theorem gradientPassCount_one_eq_newtonPassCount (κ ε : ℝ) :
    gradientPassCount 1 κ ε = newtonPassCount κ ε := by
  rw [gradientPassCount_apply, newtonPassCount_apply]; congr 1; ring

end GuardedPassCounts

/-! ### 2. Asymptotic pass-count ratio limits -/

section PassCountAsymptotics

/-- Asymptotic pass-count ratio $\log \kappa / \log(1 - q(1 - \kappa))$ between the gradient and
Newton frozen pass strategies as tolerance $\varepsilon \to 0^+$. -/
noncomputable def asymptoticPassRatio (q κ : ℝ) : ℝ :=
  Real.log κ / Real.log (gradientContraction q κ)

theorem asymptoticPassRatio_def :
    asymptoticPassRatio = fun q κ ↦ Real.log κ / Real.log (gradientContraction q κ) := (rfl)

@[simp]
theorem asymptoticPassRatio_apply (q κ : ℝ) :
    asymptoticPassRatio q κ = Real.log κ / Real.log (1 - q * (1 - κ)) := by
  rw [asymptoticPassRatio_def]
  dsimp only
  rw [gradientContraction_apply]

private lemma tendsto_neg_log_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ -Real.log ε) (𝓝[>] 0) atTop :=
  Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

private lemma tendsto_contractionPassCount_div_neg_log {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun ε : ℝ ↦ (contractionPassCount r ε : ℝ) / (-Real.log ε))
      (𝓝[>] 0) (𝓝 ((-Real.log r)⁻¹)) := by
  have hlogr : Real.log r < 0 := Real.log_neg hr0 hr1
  have ha_pos : 0 < (-Real.log r)⁻¹ := inv_pos.mpr (neg_pos.mpr hlogr)
  have hcomp := (tendsto_nat_ceil_mul_div_atTop ha_pos.le).comp tendsto_neg_log_nhdsGT_zero
  refine hcomp.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
  dsimp only [Function.comp_def]
  rw [contractionPassCount_of_mem_Ioo hr0 hr1 hε0 hε1]
  have hdiv : (-Real.log r)⁻¹ * (-Real.log ε) = Real.log ε / Real.log r := by
    field_simp [hlogr.ne]
  rw [hdiv]

/-- Exact $\varepsilon \to 0^+$ limit of the integer pass-count ratio: for $q \in (0, 1]$ and
$\kappa \in (0, 1)$, $T_{\mathrm{G}}(\varepsilon) / T_{\mathrm{N}}(\varepsilon) \to
\log \kappa / \log(1 - q(1 - \kappa))$ as $\varepsilon \to 0^+$. -/
theorem tendsto_passCount_ratio {q κ : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    Tendsto (fun ε : ℝ ↦ (gradientPassCount q κ ε : ℝ) / (newtonPassCount κ ε : ℝ))
      (𝓝[>] 0) (𝓝 (asymptoticPassRatio q κ)) := by
  have hrG0 : 0 < gradientContraction q κ := gradientContraction_pos_of_pos_coupling hq1 hκ0 hκ1
  have hrG1 : gradientContraction q κ < 1 := (gradientContraction_mem_Ico hq0 hq1 hκ0.le hκ1).2
  have hG := tendsto_contractionPassCount_div_neg_log hrG0 hrG1
  have hN := tendsto_contractionPassCount_div_neg_log hκ0 hκ1
  have hlogκ : Real.log κ < 0 := Real.log_neg hκ0 hκ1
  have hlogG : Real.log (gradientContraction q κ) < 0 := Real.log_neg hrG0 hrG1
  have hquot := hG.div hN (inv_ne_zero (neg_ne_zero.mpr hlogκ.ne))
  have hlim : (-Real.log (gradientContraction q κ))⁻¹ / (-Real.log κ)⁻¹ =
      asymptoticPassRatio q κ := by
    rw [asymptoticPassRatio_def]; field_simp [hlogκ.ne, hlogG.ne]
  rw [hlim] at hquot
  refine hquot.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
  have hlogε : -Real.log ε ≠ 0 := neg_ne_zero.mpr (Real.log_neg hε0 hε1).ne
  dsimp only [Pi.div_apply]
  rw [gradientPassCount_def, newtonPassCount_apply]
  exact div_div_div_cancel_right₀ hlogε _ _

/-- Strong-coupling limit as $\kappa \to 1^-$: for every $q > 0$,
$\log \kappa / \log(1 - q(1 - \kappa)) \to 1 / q$. -/
theorem tendsto_asymptotic_ratio_strong_coupling {q : ℝ} (hq : 0 < q) :
    Tendsto (fun κ : ℝ ↦ asymptoticPassRatio q κ) (𝓝[<] 1) (𝓝 (1 / q)) := by
  have hd1 : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log one_ne_zero
  have hd2 : HasDerivAt (fun κ : ℝ ↦ Real.log (1 - q * (1 - κ))) q 1 := by
    have hinner : HasDerivAt (fun κ : ℝ ↦ 1 - q * (1 - κ)) q 1 := by
      have hsub : HasDerivAt (fun κ : ℝ ↦ 1 - κ) (-1) 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).const_sub 1
      simpa using (hsub.const_mul q).const_sub 1
    simpa [div_one] using hinner.log (by norm_num : 1 - q * (1 - (1 : ℝ)) ≠ 0)
  have hsl1 : Tendsto (fun κ : ℝ ↦ (κ - 1)⁻¹ * (Real.log κ - Real.log 1)) (𝓝[<] 1) (𝓝 1) :=
    (hasDerivAt_iff_tendsto_slope.mp hd1).mono_left (nhdsLT_le_nhdsNE 1)
  have hsl2 : Tendsto (fun κ : ℝ ↦
      (κ - 1)⁻¹ * (Real.log (1 - q * (1 - κ)) - Real.log (1 - q * (1 - 1)))) (𝓝[<] 1) (𝓝 q) :=
    (hasDerivAt_iff_tendsto_slope.mp hd2).mono_left (nhdsLT_le_nhdsNE 1)
  refine (hsl1.div hsl2 hq.ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with κ (hκ : κ < 1)
  have hne : (κ - 1)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hκ.ne)
  dsimp only [Pi.div_apply]
  simp only [sub_self, mul_zero, sub_zero, Real.log_one, asymptoticPassRatio_apply]
  exact mul_div_mul_left _ _ hne

/-- Strong-coupling limit in terms of intercept curvatures: for $H_{00} > 0$ and $L_0 > 0$,
the asymptotic pass-count ratio with $q = H_{00} / L_0$ converges to $L_0 / H_{00}$ as
$\kappa \to 1^-$. -/
theorem tendsto_asymptotic_ratio_strong_coupling_curvatures {H00 L0 : ℝ}
    (h00 : 0 < H00) (hL0 : 0 < L0) :
    Tendsto (fun κ : ℝ ↦ asymptoticPassRatio (H00 / L0) κ) (𝓝[<] 1) (𝓝 (L0 / H00)) := by
  have h := tendsto_asymptotic_ratio_strong_coupling (div_pos h00 hL0)
  rwa [one_div_div] at h

/-- Weak-coupling divergence as $\kappa \to 0^+$: for fixed $0 < q < 1$, the asymptotic pass-count
ratio $\log \kappa / \log(1 - q(1 - \kappa))$ diverges to $+\infty$. -/
theorem tendsto_asymptotic_ratio_weak_coupling {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun κ : ℝ ↦ asymptoticPassRatio q κ) (𝓝[>] 0) atTop := by
  have hlog_neg : Real.log (1 - q) < 0 := Real.log_neg (sub_pos.mpr hq1) (by linarith)
  have hinv_pos : 0 < (-Real.log (1 - q))⁻¹ := inv_pos.mpr (neg_pos.mpr hlog_neg)
  have hcont_inner : ContinuousAt (fun κ : ℝ ↦ 1 - q * (1 - κ)) 0 := by fun_prop
  have h0 : 1 - q * (1 - (0 : ℝ)) ≠ 0 := by linarith
  have hcont_log : ContinuousAt (fun κ : ℝ ↦ -Real.log (1 - q * (1 - κ))) 0 :=
    ((Real.continuousAt_log h0).comp_of_eq hcont_inner rfl).neg
  have hcont_inv : ContinuousAt (fun κ : ℝ ↦ (-Real.log (1 - q * (1 - κ)))⁻¹) 0 :=
    hcont_log.inv₀ (by simpa using neg_ne_zero.mpr hlog_neg.ne)
  have htend_inv :
      Tendsto (fun κ : ℝ ↦ (-Real.log (1 - q * (1 - κ)))⁻¹)
        (𝓝[>] 0) (𝓝 ((-Real.log (1 - q))⁻¹)) := by
    simpa using hcont_inv.tendsto.mono_left nhdsWithin_le_nhds
  refine (tendsto_neg_log_nhdsGT_zero.atTop_mul_pos hinv_pos htend_inv).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hq1)] with κ ⟨_, _⟩
  rw [asymptoticPassRatio_apply]; ring

end PassCountAsymptotics

/-! ### 3. Curvature-weighted mean coupling and centering-sweep invariance -/

section CenteringSweep

/-- Curvature-weighted mean squared intercept–coefficient coupling
$\bar\rho^2 = (\sum_{j=1}^p H_{jj} \rho_{0j}^2) / (\sum_{j=1}^p H_{jj})$. -/
noncomputable def weightedMeanSqCoupling {p : ℕ} (H00 : ℝ) (H0 Hdiag : Fin p → ℝ) : ℝ :=
  (∑ j : Fin p, Hdiag j * (normalizedCoupling H00 (H0 j) (Hdiag j)) ^ 2) / (∑ j : Fin p, Hdiag j)

theorem weightedMeanSqCoupling_def {p : ℕ} :
    weightedMeanSqCoupling (p := p) = fun H00 H0 Hdiag ↦
      (∑ j : Fin p, Hdiag j * (normalizedCoupling H00 (H0 j) (Hdiag j)) ^ 2) /
        (∑ j : Fin p, Hdiag j) := (rfl)

@[simp]
theorem weightedMeanSqCoupling_apply {p : ℕ} (H00 : ℝ) (H0 Hdiag : Fin p → ℝ) :
    weightedMeanSqCoupling H00 H0 Hdiag =
      (∑ j : Fin p, Hdiag j * (normalizedCoupling H00 (H0 j) (Hdiag j)) ^ 2) /
        (∑ j : Fin p, Hdiag j) := (rfl)

/-- When diagonal curvatures are nonnegative with positive total curvature and each coordinate
coupling satisfies $|\rho_{0j}| \le 1$, the curvature-weighted mean squared coupling lies in
$[0, 1]$. -/
theorem weightedMeanSqCoupling_mem_Icc {p : ℕ} {H00 : ℝ} {H0 Hdiag : Fin p → ℝ}
    (hdiag : ∀ j : Fin p, 0 ≤ Hdiag j)
    (hρ : ∀ j : Fin p, |normalizedCoupling H00 (H0 j) (Hdiag j)| ≤ 1)
    (hsum : 0 < ∑ j : Fin p, Hdiag j) :
    weightedMeanSqCoupling H00 H0 Hdiag ∈ Set.Icc (0 : ℝ) 1 := by
  rw [weightedMeanSqCoupling_apply]
  refine ⟨div_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hdiag j) (sq_nonneg _)) hsum.le, ?_⟩
  rw [div_le_one hsum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hsq : (normalizedCoupling H00 (H0 j) (Hdiag j)) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [hρ j, abs_nonneg (normalizedCoupling H00 (H0 j) (Hdiag j))]
  nlinarith [hdiag j]

/-- Algebraic simplification $\bar\rho^2 = (\sum_j H_{0j}^2 / H_{00}) / (\sum_j H_{jj})$ when
$H_{00} > 0$ and $H_{jj} > 0$ for all $j$. -/
theorem weightedMeanSqCoupling_eq_sum_sq_div {p : ℕ} {H00 : ℝ} {H0 Hdiag : Fin p → ℝ}
    (h00 : 0 < H00) (hdiag : ∀ j : Fin p, 0 < Hdiag j) :
    weightedMeanSqCoupling H00 H0 Hdiag =
      (∑ j : Fin p, (H0 j) ^ 2 / H00) / (∑ j : Fin p, Hdiag j) := by
  rw [weightedMeanSqCoupling_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hjj : 0 < Hdiag j := hdiag j
  rw [normalizedCoupling_apply, div_pow, Real.sq_sqrt (mul_pos h00 hjj).le]
  field_simp [h00.ne', hjj.ne']

/-- Empirical GLM bound $\bar\rho^2 \in [0, 1]$ for curvature blocks induced by nonnegative
observation weights $w_i \ge 0$ when $p > 0$, $H_{00} > 0$, and $H_{jj} > 0$ for all $j$. -/
theorem weightedMeanSqCoupling_empirical_mem_Icc {n p : ℕ} (hp : 0 < p)
    {X : Matrix (Fin n) (Fin p) ℝ} {w : Fin n → ℝ} (hw : ∀ i : Fin n, 0 ≤ w i)
    (h00 : 0 < (n : ℝ)⁻¹ * ∑ i : Fin n, w i)
    (hjj : ∀ j : Fin p, 0 < (n : ℝ)⁻¹ * ∑ i : Fin n, X i j ^ 2 * w i) :
    weightedMeanSqCoupling ((n : ℝ)⁻¹ * ∑ i : Fin n, w i)
      (fun j ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, X i j * w i)
      (fun j ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, X i j ^ 2 * w i) ∈ Set.Icc (0 : ℝ) 1 := by
  have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  exact weightedMeanSqCoupling_mem_Icc (fun j ↦ (hjj j).le)
    (fun j ↦ abs_normalizedCoupling_le_one j hw h00 (hjj j))
    (Finset.sum_pos (fun j _ ↦ hjj j) hne)

/-- Centering-sweep design matrix $X(\alpha)_{ij} = (X_{ij} - (1 - \alpha) \bar x_j) / s_j$
interpolating between the centered standardized design ($\alpha = 0$) and the uncentered scaled
design ($\alpha = 1$) at fixed column scales $s$. -/
noncomputable def centeringSweepDesign {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (xBar s : Fin p → ℝ) (α : ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun i j ↦ (X i j - (1 - α) * xBar j) / s j

theorem centeringSweepDesign_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (xBar s : Fin p → ℝ) (α : ℝ) :
    centeringSweepDesign X xBar s α =
      Matrix.of fun i j ↦ (X i j - (1 - α) * xBar j) / s j := (rfl)

@[simp]
theorem centeringSweepDesign_apply {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (xBar s : Fin p → ℝ) (α : ℝ) (i : Fin n) (j : Fin p) :
    centeringSweepDesign X xBar s α i j = (X i j - (1 - α) * xBar j) / s j := (rfl)

/-- Compensating intercept translation
$\beta_0(\alpha) = \beta_0 + (1 - \alpha) \sum_{j=1}^p (\bar x_j / s_j) \beta_j$ absorbing the
column shift $(1 - \alpha) \bar x^\top / s$ into the unpenalized intercept. -/
noncomputable def centeringInterceptShift {p : ℕ} (xBar s : Fin p → ℝ) (α β₀ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  β₀ + (1 - α) * ∑ j : Fin p, (xBar j / s j) * β j

theorem centeringInterceptShift_def {p : ℕ} (xBar s : Fin p → ℝ) :
    centeringInterceptShift xBar s =
      fun α β₀ β ↦ β₀ + (1 - α) * ∑ j : Fin p, (xBar j / s j) * β j := (rfl)

@[simp]
theorem centeringInterceptShift_apply {p : ℕ} (xBar s : Fin p → ℝ) (α β₀ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) :
    centeringInterceptShift xBar s α β₀ β =
      β₀ + (1 - α) * ∑ j : Fin p, (xBar j / s j) * β j := (rfl)

theorem centeringInterceptShift_zero_slope {p : ℕ} (xBar s : Fin p → ℝ) (α β₀ : ℝ) :
    centeringInterceptShift xBar s α β₀ 0 = β₀ := by
  simp [centeringInterceptShift_apply]

theorem centeringInterceptShift_involution {p : ℕ} (xBar s : Fin p → ℝ) (α β₀ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) :
    centeringInterceptShift xBar s (2 - α) (centeringInterceptShift xBar s α β₀ β) β = β₀ := by
  rw [centeringInterceptShift_apply, centeringInterceptShift_apply]; ring

/-- Sample column mean of $X(\alpha)$ equals $\alpha (\bar x_j / s_j)$ whenever $\bar x_j$ is the
empirical column mean of $X$, vanishing at $\alpha = 0$. -/
theorem columnMean_centeringSweepDesign {n p : ℕ} (hn : 0 < n) (X : Matrix (Fin n) (Fin p) ℝ)
    (xBar s : Fin p → ℝ) (α : ℝ) (j : Fin p)
    (hxBar : xBar j = (n : ℝ)⁻¹ * ∑ i : Fin n, X i j) :
    (n : ℝ)⁻¹ * (∑ i : Fin n, centeringSweepDesign X xBar s α i j) =
      α * (xBar j / s j) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsumX : ∑ i : Fin n, X i j = (n : ℝ) * xBar j := by
    rw [hxBar, ← mul_assoc, mul_inv_cancel₀ hnR, one_mul]
  have hterms :
      (∑ i : Fin n, centeringSweepDesign X xBar s α i j) =
        ((∑ i : Fin n, X i j) - (n : ℝ) * ((1 - α) * xBar j)) / s j := by
    simp only [centeringSweepDesign_apply, sub_div, Finset.sum_sub_distrib,
      ← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hterms, hsumX]
  calc
    (n : ℝ)⁻¹ * (((n : ℝ) * xBar j - (n : ℝ) * ((1 - α) * xBar j)) / s j)
      = ((n : ℝ)⁻¹ * (n : ℝ)) * (α * xBar j / s j) := by ring
    _ = α * (xBar j / s j) := by rw [inv_mul_cancel₀ hnR]; ring

/-- Exact linear-predictor invariance along the centering sweep: shifting the intercept by
`centeringInterceptShift` absorbs the column shift $(1 - \alpha) \bar x^\top / s$ identically for
every observation $i$ and every $\alpha \in \mathbb{R}$. -/
theorem linPred_centeringSweepDesign {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (xBar s : Fin p → ℝ) (α β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    linPred (centeringSweepDesign X xBar s α) (centeringInterceptShift xBar s α β₀ β) β =
      linPred (centeringSweepDesign X xBar s 1) β₀ β := by
  ext i
  simp only [linPred_apply, centeringSweepDesign_apply, centeringInterceptShift_apply, sub_self,
    zero_mul, sub_zero]
  have hsum :
      (∑ j : Fin p, (X i j - (1 - α) * xBar j) / s j * β j) =
        (∑ j : Fin p, X i j / s j * β j) - (1 - α) * ∑ j : Fin p, xBar j / s j * β j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]; ring

/-- Empirical GLM loss invariance along the centering sweep. -/
theorem empiricalLoss_centeringSweepDesign {n p : ℕ} (f : ℝ → ℝ → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (xBar s : Fin p → ℝ) (α β₀ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) :
    empiricalLoss f (centeringSweepDesign X xBar s α) y
        (centeringInterceptShift xBar s α β₀ β) β =
      empiricalLoss f (centeringSweepDesign X xBar s 1) y β₀ β := by
  simp only [empiricalLoss_apply, linPred_centeringSweepDesign]

/-- Composite penalized primal objective invariance along the centering sweep. -/
theorem primalObjective_centeringSweepDesign {n p : ℕ} (f : ℝ → ℝ → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (g : Fin p → ℝ → ℝ)
    (xBar s : Fin p → ℝ) (α β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    primalObjective (empiricalLoss f (centeringSweepDesign X xBar s α) y) g
        (centeringInterceptShift xBar s α β₀ β) β =
      primalObjective (empiricalLoss f (centeringSweepDesign X xBar s 1) y) g β₀ β := by
  simp only [primalObjective_apply, empiricalLoss_centeringSweepDesign]

/-- Global primal minimizer invariance along the centering sweep: $(\beta_0^\star, \beta^\star)$
minimizes the uncentered ($\alpha = 1$) composite primal problem if and only if
$(\mathrm{centeringInterceptShift}\,\bar x\,s\,\alpha\,\beta_0^\star\,\beta^\star, \beta^\star)$
minimizes the $\alpha$-swept composite primal problem, preserving optimal slopes $\beta^\star$ and
fitted linear predictors $\hat\eta$. -/
theorem isMinOn_primalObjective_centeringSweepDesign_iff {n p : ℕ} (f : ℝ → ℝ → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (g : Fin p → ℝ → ℝ)
    (xBar s : Fin p → ℝ) (α β₀Star : ℝ) (βStar : EuclideanSpace ℝ (Fin p)) :
    IsMinOn
        (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦
          primalObjective (empiricalLoss f (centeringSweepDesign X xBar s α) y) g q.1 q.2)
        Set.univ (centeringInterceptShift xBar s α β₀Star βStar, βStar) ↔
      IsMinOn
        (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦
          primalObjective (empiricalLoss f (centeringSweepDesign X xBar s 1) y) g q.1 q.2)
        Set.univ (β₀Star, βStar) := by
  rw [isMinOn_univ_iff, isMinOn_univ_iff]
  constructor
  · intro hmin ⟨β₀, β⟩
    simpa only [primalObjective_centeringSweepDesign] using
      hmin (centeringInterceptShift xBar s α β₀ β, β)
  · intro hmin ⟨β₀', β⟩
    set β₀ : ℝ := centeringInterceptShift xBar s (2 - α) β₀' β
    have hshift : centeringInterceptShift xBar s α β₀ β = β₀' := by
      simp only [β₀, centeringInterceptShift_apply]; ring
    rw [← hshift, primalObjective_centeringSweepDesign, primalObjective_centeringSweepDesign]
    exact hmin (β₀, β)

/-- Intercept partial derivative $\partial_0 F$ invariance along the centering sweep. -/
theorem partialIntercept_centeringSweepDesign {n p : ℕ} (f : ℝ → ℝ → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (xBar s : Fin p → ℝ) (α β₀ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) :
    partialIntercept (empiricalLoss f (centeringSweepDesign X xBar s α) y)
        (centeringInterceptShift xBar s α β₀ β) β =
      partialIntercept (empiricalLoss f (centeringSweepDesign X xBar s 1) y) β₀ β := by
  set c : ℝ := (1 - α) * ∑ j : Fin p, (xBar j / s j) * β j
  set G : ℝ → ℝ := fun u ↦ empiricalLoss f (centeringSweepDesign X xBar s 1) y u β
  have hfn : (fun t : ℝ ↦ empiricalLoss f (centeringSweepDesign X xBar s α) y t β) =
      fun t : ℝ ↦ G (t + (-c)) := by
    ext t
    have ht : centeringInterceptShift xBar s α (t + (-c)) β = t := by
      rw [centeringInterceptShift_apply]; dsimp only [c]; ring
    dsimp only [G]
    rw [← empiricalLoss_centeringSweepDesign f X y xBar s α (t + (-c)) β, ht]
  have hshift : centeringInterceptShift xBar s α β₀ β + (-c) = β₀ := by
    rw [centeringInterceptShift_apply]; dsimp only [c]; ring
  rw [partialIntercept_apply, partialIntercept_apply, hfn,
    deriv_comp_add_const G (-c) (centeringInterceptShift xBar s α β₀ β), hshift]

/-- Intercept curvature $H_{00}$ invariance along the centering sweep. -/
theorem hessian00_centeringSweepDesign {n p : ℕ} (f : ℝ → ℝ → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (xBar s : Fin p → ℝ) (α β₀ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) :
    hessian00 (empiricalLoss f (centeringSweepDesign X xBar s α) y)
        (centeringInterceptShift xBar s α β₀ β) β =
      hessian00 (empiricalLoss f (centeringSweepDesign X xBar s 1) y) β₀ β := by
  set c : ℝ := (1 - α) * ∑ j : Fin p, (xBar j / s j) * β j
  set G : ℝ → ℝ :=
    fun u ↦ partialIntercept (empiricalLoss f (centeringSweepDesign X xBar s 1) y) u β
  have hfn :
      (fun t : ℝ ↦ partialIntercept (empiricalLoss f (centeringSweepDesign X xBar s α) y) t β) =
        fun t : ℝ ↦ G (t + (-c)) := by
    ext t
    have ht : centeringInterceptShift xBar s α (t + (-c)) β = t := by
      rw [centeringInterceptShift_apply]; dsimp only [c]; ring
    dsimp only [G]
    rw [← partialIntercept_centeringSweepDesign f X y xBar s α (t + (-c)) β, ht]
  have hshift : centeringInterceptShift xBar s α β₀ β + (-c) = β₀ := by
    rw [centeringInterceptShift_apply]; dsimp only [c]; ring
  rw [hessian00_apply, hessian00_apply, hfn,
    deriv_comp_add_const G (-c) (centeringInterceptShift xBar s α β₀ β), hshift]

/-- Null-model $\ell_1$ lasso threshold $\lambda_{\max} = \max_{1 \le j \le p}
|\partial_j F(\beta_0^{\mathrm{null}}, 0)|$ above which all slope coordinates remain inactive. -/
noncomputable def lassoLambdaMax {p : ℕ} (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ)
    (β₀Null : ℝ) : ℝ :=
  NNReal.toReal (Finset.univ.sup fun j : Fin p ↦ ⟨|partialCoord F j β₀Null 0|, abs_nonneg _⟩)

theorem lassoLambdaMax_def {p : ℕ} (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ) (β₀Null : ℝ) :
    lassoLambdaMax F β₀Null =
      NNReal.toReal
        (Finset.univ.sup fun j : Fin p ↦ ⟨|partialCoord F j β₀Null 0|, abs_nonneg _⟩) := (rfl)

theorem abs_partialCoord_le_lassoLambdaMax {p : ℕ} (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ)
    (β₀Null : ℝ) (j : Fin p) :
    |partialCoord F j β₀Null 0| ≤ lassoLambdaMax F β₀Null := by
  rw [lassoLambdaMax_def]
  have hle : (⟨|partialCoord F j β₀Null 0|, abs_nonneg _⟩ : ℝ≥0) ≤
      Finset.univ.sup (fun k : Fin p ↦ ⟨|partialCoord F k β₀Null 0|, abs_nonneg _⟩) :=
    Finset.le_sup (f := fun k : Fin p ↦ (⟨|partialCoord F k β₀Null 0|, abs_nonneg _⟩ : ℝ≥0))
      (Finset.mem_univ j)
  exact NNReal.coe_le_coe.mpr hle

theorem lassoLambdaMax_eq_sup' {p : ℕ} (hp : 0 < p) (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ)
    (β₀Null : ℝ) :
    lassoLambdaMax F β₀Null =
      Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩
        (fun j : Fin p ↦ |partialCoord F j β₀Null 0|) := by
  have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  apply le_antisymm
  · rw [lassoLambdaMax_def]
    have hsup_nonneg :
        0 ≤ Finset.univ.sup' hne (fun j : Fin p ↦ |partialCoord F j β₀Null 0|) :=
      (abs_nonneg (partialCoord F ⟨0, hp⟩ β₀Null 0)).trans
        (Finset.le_sup' (fun j : Fin p ↦ |partialCoord F j β₀Null 0|) (Finset.mem_univ _))
    set M : ℝ≥0 := ⟨Finset.univ.sup' hne (fun j : Fin p ↦ |partialCoord F j β₀Null 0|),
      hsup_nonneg⟩
    have hle : (Finset.univ.sup fun j : Fin p ↦
        (⟨|partialCoord F j β₀Null 0|, abs_nonneg _⟩ : ℝ≥0)) ≤ M := by
      refine Finset.sup_le fun j hj ↦ ?_
      exact Subtype.mk_le_mk.mpr
        (Finset.le_sup' (fun k : Fin p ↦ |partialCoord F k β₀Null 0|) hj)
    exact NNReal.coe_le_coe.mpr hle
  · exact Finset.sup'_le hne _ fun j _ ↦ abs_partialCoord_le_lassoLambdaMax F β₀Null j

/-- Coordinatewise gradient identity at $\beta = 0$ along the centering sweep: the shift term
equals $-((1 - \alpha) \bar x_j / s_j) \, \partial_0 F_{\alpha = 1}(\beta_0, 0)$. -/
theorem partialCoord_centeringSweepDesign_zero_slope_eq {n p : ℕ} {f : ℝ → ℝ → ℝ}
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (xBar s : Fin p → ℝ)
    (α β₀ : ℝ) (j : Fin p)
    (hf : ∀ i : Fin n, DifferentiableAt ℝ (fun η ↦ f η (y i)) β₀) :
    partialCoord (empiricalLoss f (centeringSweepDesign X xBar s α) y) j β₀ 0 =
      partialCoord (empiricalLoss f (centeringSweepDesign X xBar s 1) y) j β₀ 0 -
        ((1 - α) * xBar j / s j) *
          partialIntercept (empiricalLoss f (centeringSweepDesign X xBar s 1) y) β₀ 0 := by
  have hlin : ∀ α' : ℝ, ∀ i : Fin n,
      linPred (centeringSweepDesign X xBar s α') β₀ 0 i = β₀ := fun α' i ↦ by simp [linPred_apply]
  have hfα : ∀ i : Fin n, DifferentiableAt ℝ (fun η ↦ f η (y i))
      (linPred (centeringSweepDesign X xBar s α) β₀ 0 i) := fun i ↦ by rw [hlin α i]; exact hf i
  have hf1 : ∀ i : Fin n, DifferentiableAt ℝ (fun η ↦ f η (y i))
      (linPred (centeringSweepDesign X xBar s 1) β₀ 0 i) := fun i ↦ by rw [hlin 1 i]; exact hf i
  rw [partialCoord_empiricalLoss j hfα, partialCoord_empiricalLoss j hf1,
    partialIntercept_empiricalLoss hf1]
  simp only [hlin, centeringSweepDesign_apply, sub_self, zero_mul, sub_zero]
  have hsum :
      (∑ i : Fin n, (X i j - (1 - α) * xBar j) / s j * obsResidual f β₀ (y i)) =
        (∑ i : Fin n, X i j / s j * obsResidual f β₀ (y i)) -
          ((1 - α) * xBar j / s j) * ∑ i : Fin n, obsResidual f β₀ (y i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]; ring

/-- At an intercept-stationary null model ($\partial_0 F(\beta_0^{\mathrm{null}}, 0) = 0$), every
null coordinate gradient $\partial_j F(\beta_0^{\mathrm{null}}, 0)$ is strictly invariant along the
centering sweep. -/
theorem partialCoord_centeringSweepDesign_null {n p : ℕ} {f : ℝ → ℝ → ℝ}
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (xBar s : Fin p → ℝ)
    (α β₀Null : ℝ) (j : Fin p)
    (hf : ∀ i : Fin n, DifferentiableAt ℝ (fun η ↦ f η (y i)) β₀Null)
    (hNull : partialIntercept (empiricalLoss f (centeringSweepDesign X xBar s 1) y) β₀Null 0 = 0) :
    partialCoord (empiricalLoss f (centeringSweepDesign X xBar s α) y) j β₀Null 0 =
      partialCoord (empiricalLoss f (centeringSweepDesign X xBar s 1) y) j β₀Null 0 := by
  rw [partialCoord_centeringSweepDesign_zero_slope_eq X y xBar s α β₀Null j hf, hNull,
    mul_zero, sub_zero]

/-- Null-model $\lambda_{\max}$ invariance along the centering sweep: when $\beta_0^{\mathrm{null}}$
is stationary for the unpenalized intercept at $\beta = 0$, $\lambda_{\max}$ is independent of the
centering fraction $\alpha \in \mathbb{R}$. -/
theorem lassoLambdaMax_centeringSweepDesign {n p : ℕ} {f : ℝ → ℝ → ℝ}
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (xBar s : Fin p → ℝ)
    (α β₀Null : ℝ)
    (hf : ∀ i : Fin n, DifferentiableAt ℝ (fun η ↦ f η (y i)) β₀Null)
    (hNull : partialIntercept (empiricalLoss f (centeringSweepDesign X xBar s 1) y) β₀Null 0 = 0) :
    lassoLambdaMax (empiricalLoss f (centeringSweepDesign X xBar s α) y) β₀Null =
      lassoLambdaMax (empiricalLoss f (centeringSweepDesign X xBar s 1) y) β₀Null := by
  rw [lassoLambdaMax_def, lassoLambdaMax_def]
  congr 2
  ext j : 1
  exact Subtype.ext (by rw [partialCoord_centeringSweepDesign_null X y xBar s α β₀Null j hf hNull])

end CenteringSweep

/-! ### 4. Frozen sweep matrices, Armijo first-trial acceptance, and `Fin 2` instantiation -/

section SweepMatricesAndArmijo

section SweepMatrices

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Newton frozen intercept-step matrix
$E_{\mathrm{N}} = I - H_{00}^{-1} e_0 e_0^\top H$ on $\mathrm{Unit} \oplus A$. -/
noncomputable def newtonInterceptStepMatrix (H00 : ℝ)
    (H : Matrix (Unit ⊕ A) (Unit ⊕ A) ℝ) : Matrix (Unit ⊕ A) (Unit ⊕ A) ℝ :=
  1 - H00⁻¹ • (Matrix.single (Sum.inl () : Unit ⊕ A) (Sum.inl () : Unit ⊕ A) (1 : ℝ) * H)

theorem newtonInterceptStepMatrix_def (H00 : ℝ) (H : Matrix (Unit ⊕ A) (Unit ⊕ A) ℝ) :
    newtonInterceptStepMatrix H00 H =
      1 - H00⁻¹ • (Matrix.single (Sum.inl () : Unit ⊕ A) (Sum.inl () : Unit ⊕ A) (1 : ℝ) * H) :=
  (rfl)

/-- Gradient-strategy frozen intercept-step matrix
$E_{\mathrm{G}} = I - L_0^{-1} e_0 e_0^\top H$ on $\mathrm{Unit} \oplus A$. -/
noncomputable def gradientInterceptStepMatrix (L0 : ℝ)
    (H : Matrix (Unit ⊕ A) (Unit ⊕ A) ℝ) : Matrix (Unit ⊕ A) (Unit ⊕ A) ℝ :=
  1 - L0⁻¹ • (Matrix.single (Sum.inl () : Unit ⊕ A) (Sum.inl () : Unit ⊕ A) (1 : ℝ) * H)

theorem gradientInterceptStepMatrix_def (L0 : ℝ) (H : Matrix (Unit ⊕ A) (Unit ⊕ A) ℝ) :
    gradientInterceptStepMatrix L0 H =
      1 - L0⁻¹ • (Matrix.single (Sum.inl () : Unit ⊕ A) (Sum.inl () : Unit ⊕ A) (1 : ℝ) * H) :=
  (rfl)

/-- Affine interpolation identity $E_{\mathrm{G}} = (1 - q) I + q E_{\mathrm{N}}$ where
$q = H_{00} / L_0$ ($H_{00} \ne 0$), showing that the gradient intercept matrix relaxes the Newton
intercept correction toward the identity by factor $q$. -/
theorem gradientInterceptStepMatrix_eq_affine_comb {H00 : ℝ} (h00 : H00 ≠ 0) (L0 : ℝ)
    (H : Matrix (Unit ⊕ A) (Unit ⊕ A) ℝ) :
    gradientInterceptStepMatrix L0 H =
      (1 - H00 / L0) • (1 : Matrix (Unit ⊕ A) (Unit ⊕ A) ℝ) +
        (H00 / L0) • newtonInterceptStepMatrix H00 H := by
  rw [gradientInterceptStepMatrix_def, newtonInterceptStepMatrix_def, smul_sub, smul_smul]
  have hcoeff : H00 / L0 * H00⁻¹ = L0⁻¹ := by
    calc
      H00 / L0 * H00⁻¹ = (H00 * H00⁻¹) * L0⁻¹ := by ring
      _ = L0⁻¹ := by rw [mul_inv_cancel₀ h00, one_mul]
  rw [hcoeff]
  ext row col
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Right-multiplied frozen coordinate-sweep pass-matrix identity
$P_{\mathrm{G},\pi} = E_{\mathrm{G}} C_\pi = (1 - q) C_\pi + q (E_{\mathrm{N}} C_\pi)$ for any
coefficient sweep operator $C_\pi$ in coordinate order $\pi$. -/
theorem gradientInterceptStepMatrix_mul_eq {H00 : ℝ} (h00 : H00 ≠ 0) (L0 : ℝ)
    (H Cπ : Matrix (Unit ⊕ A) (Unit ⊕ A) ℝ) :
    gradientInterceptStepMatrix L0 H * Cπ =
      (1 - H00 / L0) • Cπ + (H00 / L0) • (newtonInterceptStepMatrix H00 H * Cπ) := by
  rw [gradientInterceptStepMatrix_eq_affine_comb h00 L0 H, add_mul, smul_mul_assoc, one_mul,
    smul_mul_assoc]

end SweepMatrices

section ArmijoFirstTrial

variable {p : ℕ}

private lemma slice_le_quadratic_of_basepoint_lipschitz {ϕ : ℝ → ℝ} {a δ L : ℝ}
    (hd : ∀ t ∈ uIcc a (a + δ), DifferentiableAt ℝ ϕ t)
    (hLip : ∀ t ∈ uIcc a (a + δ), |deriv ϕ t - deriv ϕ a| ≤ L * |t - a|) :
    ϕ (a + δ) ≤ ϕ a + deriv ϕ a * δ + (L / 2) * δ ^ 2 := by
  set ψ : ℝ → ℝ := fun τ ↦ ϕ (a + τ * δ) - ϕ a - τ * (deriv ϕ a * δ) - (L / 2) * (τ * δ) ^ 2
  have hmem_uIcc : ∀ τ ∈ Set.Icc (0 : ℝ) 1, a + τ * δ ∈ uIcc a (a + δ) := by
    intro τ ⟨hτ0, hτ1⟩
    have hcomb : (1 - τ) * a + τ * (a + δ) = a + τ * δ := by ring
    rw [← hcomb]
    exact convex_uIcc a (a + δ) left_mem_uIcc right_mem_uIcc (sub_nonneg.mpr hτ1) hτ0 (by ring)
  have hderiv_ψ : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt ψ ((deriv ϕ (a + τ * δ) - deriv ϕ a) * δ - L * τ * δ ^ 2) τ := by
    intro τ hτ
    have hlin : HasDerivAt (fun s : ℝ ↦ a + s * δ) δ τ := by
      simpa [one_mul] using ((hasDerivAt_id τ).mul_const δ).const_add a
    have hϕ : HasDerivAt (fun s : ℝ ↦ ϕ (a + s * δ)) (deriv ϕ (a + τ * δ) * δ) τ :=
      (hd (a + τ * δ) (hmem_uIcc τ hτ)).hasDerivAt.comp τ hlin
    have hterm2 : HasDerivAt (fun s : ℝ ↦ s * (deriv ϕ a * δ)) (deriv ϕ a * δ) τ := by
      simpa [one_mul] using (hasDerivAt_id τ).mul_const (deriv ϕ a * δ)
    have hsq : HasDerivAt (fun s : ℝ ↦ (L / 2) * (s * δ) ^ 2) (L * τ * δ ^ 2) τ := by
      have hm : HasDerivAt (fun s : ℝ ↦ s * δ) δ τ := by
        simpa [one_mul] using (hasDerivAt_id τ).mul_const δ
      have hc := (hm.pow 2).const_mul (L / 2)
      have hval : (L / 2) * (↑2 * (τ * δ) ^ (2 - 1) * δ) = L * τ * δ ^ 2 := by
        push_cast; ring
      exact hval ▸ hc
    have hfull := ((hϕ.sub_const (ϕ a)).sub hterm2).sub hsq
    have hval : deriv ϕ (a + τ * δ) * δ - deriv ϕ a * δ - L * τ * δ ^ 2 =
        (deriv ϕ (a + τ * δ) - deriv ϕ a) * δ - L * τ * δ ^ 2 := by ring
    rwa [hval] at hfull
  have hcont : ContinuousOn ψ (Set.Icc 0 1) := fun τ hτ ↦
    (hderiv_ψ τ hτ).continuousAt.continuousWithinAt
  have hanti : AntitoneOn ψ (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont
      (fun τ hτ ↦ (hderiv_ψ τ (interior_subset hτ)).differentiableAt.differentiableWithinAt) ?_
    intro τ hτ
    have hτ_mem : τ ∈ Set.Icc (0 : ℝ) 1 := interior_subset hτ
    rw [(hderiv_ψ τ hτ_mem).deriv]
    have hb := hLip (a + τ * δ) (hmem_uIcc τ hτ_mem)
    have hprod : (deriv ϕ (a + τ * δ) - deriv ϕ a) * δ ≤ L * τ * δ ^ 2 := by
      calc
        (deriv ϕ (a + τ * δ) - deriv ϕ a) * δ
          ≤ |(deriv ϕ (a + τ * δ) - deriv ϕ a) * δ| := le_abs_self _
        _ = |deriv ϕ (a + τ * δ) - deriv ϕ a| * |δ| := abs_mul _ _
        _ ≤ (L * |(a + τ * δ) - a|) * |δ| := mul_le_mul_of_nonneg_right hb (abs_nonneg δ)
        _ = L * τ * δ ^ 2 := by
          have hsub : (a + τ * δ) - a = τ * δ := by ring
          rw [hsub, abs_mul, abs_of_nonneg hτ_mem.1]
          have hsqabs : |δ| * |δ| = δ ^ 2 := by rw [← sq, sq_abs]
          calc
            L * (τ * |δ|) * |δ| = L * τ * (|δ| * |δ|) := by ring
            _ = L * τ * δ ^ 2 := by rw [hsqabs]
    linarith
  have h10 : ψ 1 ≤ ψ 0 := hanti (by norm_num) (by norm_num) zero_le_one
  have h0 : ψ 0 = 0 := by simp [ψ]
  have h1 : ψ 1 = ϕ (a + δ) - ϕ a - deriv ϕ a * δ - (L / 2) * δ ^ 2 := by simp [ψ]
  linarith

/-- Armijo first-trial acceptance of the bare-Lipschitz gradient step: when $L_0 > 0$, Armijo
slope parameter $c \le 1 / 2$, and the intercept gradient is $L_0$-Lipschitz relative to $\beta_0$
along the trial segment, the unit trial step $\alpha = 1$ along direction
$\delta = -\partial_0 F(\beta_0, \beta) / L_0$ satisfies `armijoCondition` on the first attempt, so
a backtracking-Armijo line search never fires. -/
theorem armijoCondition_gradientInterceptUpdate_first_trial
    {F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ} {L₀ c β₀ : ℝ} {β : EuclideanSpace ℝ (Fin p)}
    (hL₀ : 0 < L₀) (hc : c ≤ 1 / 2)
    (hd : ∀ t ∈ uIcc β₀ (gradientInterceptUpdate F L₀ β₀ β),
      DifferentiableAt ℝ (fun s ↦ F s β) t)
    (hLip : ∀ t ∈ uIcc β₀ (gradientInterceptUpdate F L₀ β₀ β),
      |partialIntercept F t β - partialIntercept F β₀ β| ≤ L₀ * |t - β₀|) :
    armijoCondition F c 1 (-partialIntercept F β₀ β / L₀) β₀ β := by
  set g₀ : ℝ := partialIntercept F β₀ β
  set δ : ℝ := -g₀ / L₀
  have hupd : gradientInterceptUpdate F L₀ β₀ β = β₀ + δ := by
    rw [gradientInterceptUpdate_apply]; dsimp only [g₀, δ]; ring
  rw [hupd] at hd hLip
  have hg₀ : deriv (fun s ↦ F s β) β₀ = g₀ := (partialIntercept_apply F β₀ β).symm
  have hLip' : ∀ t ∈ uIcc β₀ (β₀ + δ),
      |deriv (fun s ↦ F s β) t - deriv (fun s ↦ F s β) β₀| ≤ L₀ * |t - β₀| := fun t ht ↦ by
    rw [hg₀]
    simpa only [partialIntercept_apply] using hLip t ht
  have hquad := slice_le_quadratic_of_basepoint_lipschitz (ϕ := fun s ↦ F s β) (L := L₀) hd hLip'
  rw [hg₀] at hquad
  rw [armijoCondition_iff]
  have hstep : β₀ + 1 * δ = β₀ + δ := by ring
  rw [hstep]
  have hval : g₀ * δ + (L₀ / 2) * δ ^ 2 = -(1 / 2 : ℝ) * (g₀ ^ 2 / L₀) := by
    dsimp only [δ]; field_simp [hL₀.ne']; ring
  have harmijo : c * 1 * δ * g₀ = -c * (g₀ ^ 2 / L₀) := by
    dsimp only [δ]; field_simp [hL₀.ne']
  have hnonneg : 0 ≤ g₀ ^ 2 / L₀ := div_nonneg (sq_nonneg g₀) hL₀.le
  nlinarith

/-- Expanding the bare-Lipschitz gradient step by the inverse curvature fraction
$L_0 / H_{00}$ ($H_{00}(\beta_0, \beta) \ne 0$, $L_0 \ne 0$) recovers the full Newton intercept
update identically. -/
theorem expand_gradientStep_eq_newtonInterceptUpdate
    (F : ℝ → EuclideanSpace ℝ (Fin p) → ℝ) {L₀ : ℝ} {β₀ : ℝ} {β : EuclideanSpace ℝ (Fin p)}
    (h00 : hessian00 F β₀ β ≠ 0) (hL₀ : L₀ ≠ 0) :
    β₀ + (L₀ / hessian00 F β₀ β) * (-partialIntercept F β₀ β / L₀) =
      newtonInterceptUpdate F β₀ β := by
  rw [newtonInterceptUpdate_apply]
  field_simp [h00, hL₀]
  ring

end ArmijoFirstTrial

section Fin2Instantiation

/-- Concrete non-degenerate $3 \times 3$ frozen active-set instantiation on $A = \mathrm{Fin}\,2$
with correlated active block $H_{AA} = \begin{bmatrix} 2 & 1 \\ 1 & 2 \end{bmatrix}$, cross-block
$h_{A0} = (1, 1)^\top$, $H_{00} = 2$, and global Lipschitz bound $L_0 = 4$: the $3 \times 3$
frozen Hessian is strictly positive definite, collective coupling equals $\kappa = 1/3 \in (0, 1)$
(strictly exceeding the individual coordinate coupling $\bar\rho^2 = 1/4$), curvature ratio equals
$q = 1/2 \in (0, 1)$, and the pass-count ratio converges to $\log(1/3) / \log(2/3)$ as
$\varepsilon \to 0^+$. -/
theorem exists_fin2_frozenBlockRate_instantiation :
    ∃ (H00 L0 : ℝ) (hA0 : Fin 2 → ℝ) (HAA : Matrix (Fin 2) (Fin 2) ℝ),
      (frozenBlockHessian H00 hA0 HAA).PosDef ∧
      0 < H00 / L0 ∧ H00 / L0 < 1 ∧
      collectiveCoupling H00 hA0 HAA = 1 / 3 ∧
      weightedMeanSqCoupling H00 hA0 (fun j ↦ HAA j j) = 1 / 4 ∧
      newtonContraction (collectiveCoupling H00 hA0 HAA) = 1 / 3 ∧
      gradientContraction (H00 / L0) (collectiveCoupling H00 hA0 HAA) = 2 / 3 ∧
      Tendsto
        (fun ε : ℝ ↦
          (gradientPassCount (H00 / L0) (collectiveCoupling H00 hA0 HAA) ε : ℝ) /
            (newtonPassCount (collectiveCoupling H00 hA0 HAA) ε : ℝ))
        (𝓝[>] 0) (𝓝 (Real.log (1 / 3) / Real.log (2 / 3))) := by
  set HAA : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
  set hA0 : Fin 2 → ℝ := ![1, 1]
  have hκ : collectiveCoupling 2 hA0 HAA = 1 / 3 := by
    have hunit : IsUnit HAA.det := by
      rw [Matrix.det_fin_two]; simp [HAA]; norm_num
    have hmul : HAA *ᵥ (![1 / 3, 1 / 3] : Fin 2 → ℝ) = hA0 := by
      ext i
      fin_cases i <;>
        (simp [HAA, hA0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num)
    have hinv_vec : HAA⁻¹ *ᵥ hA0 = ![1 / 3, 1 / 3] := by
      rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul HAA hunit, Matrix.one_mulVec]
    rw [collectiveCoupling_apply, hinv_vec]
    simp [hA0, dotProduct, Fin.sum_univ_two]
  refine ⟨2, 4, hA0, HAA, ?_, by norm_num, by norm_num, hκ, ?_, ?_, ?_, ?_⟩
  · have hHerm : (frozenBlockHessian 2 hA0 HAA).IsHermitian := by
      ext (u | i) (v | j)
      · cases u; cases v; simp
      · cases u; fin_cases j <;> simp [hA0]
      · cases v; fin_cases i <;> simp [hA0]
      · fin_cases i <;> fin_cases j <;> simp [HAA]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
    set x0 : ℝ := v (Sum.inl ())
    set x1 : ℝ := v (Sum.inr 0)
    set x2 : ℝ := v (Sum.inr 1)
    have hveq : v = Sum.elim (fun _ : Unit ↦ x0) ![x1, x2] := by
      ext (u | i)
      · cases u; rfl
      · fin_cases i <;> rfl
    have hquad :
        star v ⬝ᵥ (frozenBlockHessian 2 hA0 HAA *ᵥ v) =
          (x0 + x1 + x2) ^ 2 + x0 ^ 2 + x1 ^ 2 + x2 ^ 2 := by
      have hf := frozenQuadratic_eq 2 hA0 HAA x0 ![x1, x2]
      rw [frozenQuadratic_apply, ← hveq] at hf
      have hdot1 : hA0 ⬝ᵥ ![x1, x2] = x1 + x2 := by simp [hA0, Fin.sum_univ_two, dotProduct]
      have hdot2 : (![x1, x2] : Fin 2 → ℝ) ⬝ᵥ (HAA *ᵥ ![x1, x2]) =
          2 * x1 ^ 2 + 2 * x1 * x2 + 2 * x2 ^ 2 := by
        simp [HAA, Fin.sum_univ_two, Matrix.mulVec, dotProduct]; ring
      rw [hdot1, hdot2] at hf
      change v ⬝ᵥ (frozenBlockHessian 2 hA0 HAA *ᵥ v) = _
      linarith
    rw [hquad]
    have hnz : x0 ≠ 0 ∨ x1 ≠ 0 ∨ x2 ≠ 0 := by
      by_contra h; push Not at h; rcases h with ⟨h0, h1, h2⟩
      apply hv; rw [hveq, h0, h1, h2]
      ext (u | i); · cases u; rfl
      · fin_cases i <;> rfl
    rcases hnz with h0 | h1 | h2
    · have : 0 < x0 ^ 2 := sq_pos_of_ne_zero h0; positivity
    · have : 0 < x1 ^ 2 := sq_pos_of_ne_zero h1; positivity
    · have : 0 < x2 ^ 2 := sq_pos_of_ne_zero h2; positivity
  · rw [weightedMeanSqCoupling_eq_sum_sq_div (by norm_num) (fun j ↦ by fin_cases j <;> simp [HAA])]
    simp [hA0, HAA, Fin.sum_univ_two]; norm_num
  · rw [newtonContraction_apply, hκ]
  · rw [gradientContraction_apply, hκ]; norm_num
  · rw [hκ]
    have ht := tendsto_passCount_ratio (q := (2 : ℝ) / 4) (κ := 1 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hlim :
        asymptoticPassRatio ((2 : ℝ) / 4) (1 / 3) = Real.log (1 / 3) / Real.log (2 / 3) := by
      rw [asymptoticPassRatio_apply]; congr 2; norm_num
    rwa [hlim] at ht

end Fin2Instantiation

end SweepMatricesAndArmijo

end Papers.arxiv_2610_18043
