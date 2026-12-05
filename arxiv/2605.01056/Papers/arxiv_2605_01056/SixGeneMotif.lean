module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Belgacem, "Numerical Reliability of
   Logistic Gene Regulatory Network Models: Preventing Expression Shutdown and Robust
   Integration of Boolean-Derived ODE Systems", arXiv:2605.01056 (v2),
   https://arxiv.org/abs/2605.01056. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01056.BooleanDeMorgan

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Minimal Boolean-Derived Six-Gene Motif: Basal Expression vs. Hill Shutdown

Formalizes the six-gene Boolean-derived regulatory network (`g₁..g₆`), domain-guarded Hill and
slope-matched logistic ODE systems, global flows, box invariance, exact `g₁` decay
`0.8 * exp (-t)`, basal bounds `(1 + exp 3.50918)⁻¹ ∈ (0.02905, 0.02906)`, and `g₂` convergence
contrast from `paper2.tex` (`subsec:minimal_boolean`, `eq:boolean_motif_rules`,
`eq:boolean_motif_phi`, `eq:boolean_motif_basal`, `fig:boolean_motif`) of `arXiv:2605.01056v2`.

## Main declarations

- `SixGene`, `sixGeneRules`, `sixGeneKappa`/`Gamma`/`Theta`/`HillExp`/`Lam`/`Init`,
  `hillPosGuarded`, `hillNegGuarded`, `hillEvalGuarded`, `lipschitzWith_hillPosGuarded`.
- `sixGenePhi_g1`..`g6`, `sixGeneHillGuardedPhi_g1`..`g6`, `sixGeneLogisticField`/`Flow`/`Traj`,
  `sixGeneHillGuardedField`/`Flow`/`Traj`, `sixGene_basal_bounds`, `sixGene_basal_contrast`.

## Source correspondence

- `paper2.tex`: `subsec:minimal_boolean`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_01056

open Filter Function PropositionalLogic Real Set
open scoped NNReal Topology ContDiff

/-! ### 1. Six-Gene Boolean Rules and Model Parameters (`eq:boolean_motif_rules`) -/

/-- The six genes `g₁, …, g₆` of the minimal Boolean-derived regulatory motif. -/
inductive SixGene : Type
  | g1 | g2 | g3 | g4 | g5 | g6
  deriving DecidableEq, Repr

instance instFintypeSixGene : Fintype SixGene where
  elems := {.g1, .g2, .g3, .g4, .g5, .g6}
  complete g := by cases g <;> simp

instance instNonemptySixGene : Nonempty SixGene := ⟨.g1⟩

/-- Boolean update rules (`eq:boolean_motif_rules`). -/
def sixGeneRules : SixGene → PropFormula SixGene
  | .g1 => .bot | .g2 => .var .g1 | .g3 => .neg (.var .g4) | .g4 => .neg (.var .g3)
  | .g5 => .or (.var .g3) (.var .g6) | .g6 => .and (.var .g3) (.neg (.var .g2))

@[simp] theorem sixGeneRules_g1 : sixGeneRules .g1 = .bot := by rfl
@[simp] theorem sixGeneRules_g2 : sixGeneRules .g2 = .var .g1 := by rfl
@[simp] theorem sixGeneRules_g3 : sixGeneRules .g3 = .neg (.var .g4) := by rfl
@[simp] theorem sixGeneRules_g4 : sixGeneRules .g4 = .neg (.var .g3) := by rfl
@[simp] theorem sixGeneRules_g5 : sixGeneRules .g5 = .or (.var .g3) (.var .g6) := by rfl
@[simp] theorem sixGeneRules_g6 : sixGeneRules .g6 = .and (.var .g3) (.neg (.var .g2)) := by rfl

/-- Synthesis rates `κ = (1, 1, 1.2, 1.2, 1, 0.9)`. -/
def sixGeneKappa : SixGene → ℝ
  | .g1 => 1 | .g2 => 1 | .g3 => 1.2 | .g4 => 1.2 | .g5 => 1 | .g6 => 0.9

@[simp] theorem sixGeneKappa_g1 : sixGeneKappa .g1 = 1 := by rfl
@[simp] theorem sixGeneKappa_g2 : sixGeneKappa .g2 = 1 := by rfl
@[simp] theorem sixGeneKappa_g3 : sixGeneKappa .g3 = 1.2 := by rfl
@[simp] theorem sixGeneKappa_g4 : sixGeneKappa .g4 = 1.2 := by rfl
@[simp] theorem sixGeneKappa_g5 : sixGeneKappa .g5 = 1 := by rfl
@[simp] theorem sixGeneKappa_g6 : sixGeneKappa .g6 = 0.9 := by rfl
theorem sixGeneKappa_pos (g : SixGene) : 0 < sixGeneKappa g := by cases g <;> norm_num

/-- Degradation rates `γ = (1, 1, 1, 1, 1, 1)` and activation threshold `θ = 0.5`. -/
def sixGeneGamma (_ : SixGene) : ℝ := 1
@[simp] theorem sixGeneGamma_apply (g : SixGene) : sixGeneGamma g = 1 := by rfl
theorem sixGeneGamma_pos (g : SixGene) : 0 < sixGeneGamma g := by rw [sixGeneGamma_apply]; norm_num
/-- Uniform activation threshold `θ = 0.5` for the six-gene motif. -/
def sixGeneTheta (_ : SixGene) : ℝ := 0.5
@[simp] theorem sixGeneTheta_apply (g : SixGene) : sixGeneTheta g = 0.5 := by rfl
theorem sixGeneTheta_pos (g : SixGene) : 0 < sixGeneTheta g := by rw [sixGeneTheta_apply]; norm_num

/-- Non-integer Hill exponent `n = 3.50918` and slope-matched logistic steepness `λ = 7.01836`. -/
def sixGeneHillExp : ℝ := 3.50918
theorem sixGeneHillExp_def : sixGeneHillExp = 3.50918 := by rfl
theorem one_le_sixGeneHillExp : 1 ≤ sixGeneHillExp := by rw [sixGeneHillExp_def]; norm_num
/-- Slope-matched logistic steepness `λ = n / θ = 7.01836`. -/
noncomputable def sixGeneLam (_ : SixGene) : ℝ := sixGeneHillExp / 0.5
@[simp] theorem sixGeneLam_apply (g : SixGene) : sixGeneLam g = 7.01836 := by
  change sixGeneHillExp / 0.5 = 7.01836; rw [sixGeneHillExp_def]; norm_num
theorem sixGeneLam_eq_div (g : SixGene) : sixGeneLam g = sixGeneHillExp / sixGeneTheta g := by
  rw [sixGeneLam_apply, sixGeneHillExp_def, sixGeneTheta_apply]; norm_num

/-- Initial expression state `x(0) = (0.8, 0.6, 0.9, 0.2, 0.5, 0.4)`. -/
def sixGeneInit : SixGene → ℝ
  | .g1 => 0.8 | .g2 => 0.6 | .g3 => 0.9 | .g4 => 0.2 | .g5 => 0.5 | .g6 => 0.4

@[simp] theorem sixGeneInit_g1 : sixGeneInit .g1 = 0.8 := by rfl
@[simp] theorem sixGeneInit_g2 : sixGeneInit .g2 = 0.6 := by rfl
@[simp] theorem sixGeneInit_g3 : sixGeneInit .g3 = 0.9 := by rfl
@[simp] theorem sixGeneInit_g4 : sixGeneInit .g4 = 0.2 := by rfl
@[simp] theorem sixGeneInit_g5 : sixGeneInit .g5 = 0.5 := by rfl
@[simp] theorem sixGeneInit_g6 : sixGeneInit .g6 = 0.4 := by rfl
theorem sixGeneInit_mem_box (g : SixGene) :
    sixGeneInit g ∈ Set.Icc 0 (sixGeneKappa g / sixGeneGamma g) := by
  cases g <;> simp <;> norm_num

/-! ### 2. Domain-Guarded Hill Kernels and Global Lipschitz Continuity -/

/-- Domain-guarded increasing Hill kernel `h₊(max(x, 0); θ, n)`. -/
noncomputable def hillPosGuarded (θ n x : ℝ) : ℝ := hillPos θ n (max x 0)
/-- Domain-guarded decreasing Hill kernel `h₋(max(x, 0); θ, n)`. -/
noncomputable def hillNegGuarded (θ n x : ℝ) : ℝ := hillNeg θ n (max x 0)
theorem hillPosGuarded_def (θ n x : ℝ) : hillPosGuarded θ n x = hillPos θ n (max x 0) := by rfl
theorem hillNegGuarded_def (θ n x : ℝ) : hillNegGuarded θ n x = hillNeg θ n (max x 0) := by rfl

@[simp] theorem hillPosGuarded_of_nonpos {θ n x : ℝ} (hx : x ≤ 0) (hn : 0 < n) :
    hillPosGuarded θ n x = 0 := by rw [hillPosGuarded_def, max_eq_right hx, hillPos_zero θ hn]
theorem hillPosGuarded_zero (θ : ℝ) {n : ℝ} (hn : 0 < n) :
    hillPosGuarded θ n 0 = 0 := hillPosGuarded_of_nonpos le_rfl hn
theorem hillPosGuarded_nonneg {θ : ℝ} (hθ : 0 < θ) (n x : ℝ) :
    0 ≤ hillPosGuarded θ n x := hillPos_nonneg hθ (le_max_right x 0)
theorem hillPosGuarded_le_one {θ : ℝ} (hθ : 0 < θ) (n x : ℝ) :
    hillPosGuarded θ n x ≤ 1 := (hillPos_lt_one hθ (le_max_right x 0)).le
theorem hillNegGuarded_eq_one_sub {θ : ℝ} (hθ : 0 < θ) (n x : ℝ) :
    hillNegGuarded θ n x = 1 - hillPosGuarded θ n x := by
  rw [hillNegGuarded_def, hillPosGuarded_def, hillNeg_eq_one_sub_hillPos hθ (le_max_right x 0)]

theorem continuous_hillPosGuarded {θ n : ℝ} (hθ : 0 < θ) (hn : 0 < n) :
    Continuous (hillPosGuarded θ n) := by
  have hpow : Continuous (fun x : ℝ ↦ (max x 0) ^ n) :=
    (continuous_id.max continuous_const).rpow_const (fun _ ↦ Or.inr hn.le)
  rw [show hillPosGuarded θ n = fun x : ℝ ↦ (max x 0) ^ n / (θ ^ n + (max x 0) ^ n) by
    ext x; rw [hillPosGuarded_def, hillPos_def]]
  exact hpow.div (continuous_const.add hpow) fun x ↦ (add_pos_of_pos_of_nonneg
    (Real.rpow_pos_of_pos hθ n) (Real.rpow_nonneg (le_max_right x 0) n)).ne'

private lemma hasDerivAt_hillPos_zero_of_one_le {θ n : ℝ} (hθ : 0 < θ) (hn : 1 ≤ n) :
    HasDerivAt (hillPos θ n) (n * (0 : ℝ) ^ (n - 1) / θ ^ n) 0 := by
  rw [show hillPos θ n = fun t ↦ t ^ n / (θ ^ n + t ^ n) by ext t; exact hillPos_def θ n t]
  have hxpow := Real.hasDerivAt_rpow_const (x := (0 : ℝ)) (Or.inr hn)
  have h0n : (0 : ℝ) ^ n = 0 := Real.zero_rpow (lt_of_lt_of_le zero_lt_one hn).ne'
  have hθp : 0 < θ ^ n := Real.rpow_pos_of_pos hθ n
  convert hxpow.div (hxpow.const_add (θ ^ n)) (by rw [h0n, add_zero]; exact hθp.ne') using 1
  rw [h0n, add_zero, zero_mul, sub_zero, sq]; field_simp [hθp.ne']

/-- Derivative bounds `0 ≤ deriv (hillPos θ n) x ≤ n / θ` on `[0, ∞)` for `θ > 0` and `n ≥ 1`. -/
theorem deriv_hillPos_nonneg_and_le {θ n x : ℝ} (hθ : 0 < θ) (hn : 1 ≤ n) (hx : 0 ≤ x) :
    0 ≤ deriv (hillPos θ n) x ∧ deriv (hillPos θ n) x ≤ n / θ := by
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [(hasDerivAt_hillPos_zero_of_one_le hθ hn).deriv]
    rcases hn.eq_or_lt with rfl | hn1
    · simp [one_div, (inv_pos.mpr hθ).le]
    · rw [Real.zero_rpow (sub_pos.mpr hn1).ne', mul_zero, zero_div]
      exact ⟨le_rfl, (div_pos hn0 hθ).le⟩
  · rw [(hasDerivAt_hillPos_of_pos hθ hx_pos).deriv]
    have hθn := Real.rpow_pos_of_pos hθ n; have hxn := Real.rpow_pos_of_pos hx_pos n
    have hden : 0 < (θ ^ n + x ^ n) ^ 2 := sq_pos_of_pos (add_pos hθn hxn)
    refine ⟨div_nonneg (by positivity) hden.le, (div_le_div_iff₀ hden hθ).mpr ?_⟩
    rcases le_or_gt x θ with hxθ | hθx
    · have h1 := Real.rpow_le_rpow hx_pos.le hxθ (sub_nonneg.mpr hn)
      have h2 : (θ ^ n) ^ 2 ≤ (θ ^ n + x ^ n) ^ 2 := by nlinarith
      calc n * θ ^ n * x ^ (n - 1) * θ ≤ n * θ ^ n * (θ ^ (n - 1) * θ) := by
            rw [mul_assoc (n * θ ^ n)]; gcongr
        _ = n * (θ ^ n) ^ 2 := by rw [← Real.rpow_add_one hθ.ne', sub_add_cancel, sq, mul_assoc]
        _ ≤ n * (θ ^ n + x ^ n) ^ 2 := by gcongr
    · have h2 := Real.rpow_le_rpow hθ.le hθx.le (by linarith : 0 ≤ n + 1)
      have h3 : (x ^ n) ^ 2 ≤ (θ ^ n + x ^ n) ^ 2 := by nlinarith
      have h5 : x ^ (n + 1) * x ^ (n - 1) = (x ^ n) ^ 2 := by
        rw [← Real.rpow_add hx_pos, show n + 1 + (n - 1) = n * 2 by ring,
          Real.rpow_mul hx_pos.le, Real.rpow_two]
      calc n * θ ^ n * x ^ (n - 1) * θ = n * (θ ^ (n + 1) * x ^ (n - 1)) := by
            rw [Real.rpow_add_one hθ.ne']; ring
        _ ≤ n * (x ^ (n + 1) * x ^ (n - 1)) := by gcongr
        _ = n * (x ^ n) ^ 2 := by rw [h5]
        _ ≤ n * (θ ^ n + x ^ n) ^ 2 := by gcongr

/-- Global `(‖n‖₊ / ‖θ‖₊)`-Lipschitz continuity of `hillPosGuarded θ n` on all of `ℝ`. -/
theorem lipschitzWith_hillPosGuarded {θ n : ℝ} (hθ : 0 < θ) (hn : 1 ≤ n) :
    LipschitzWith (‖n‖₊ / ‖θ‖₊) (hillPosGuarded θ n) := by
  have hIci : LipschitzOnWith (‖n‖₊ / ‖θ‖₊) (hillPos θ n) (Set.Ici 0) := by
    refine Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun x hx ↦ hx.eq_or_lt.elim
      (fun h ↦ h ▸ (hasDerivAt_hillPos_zero_of_one_le hθ hn).differentiableAt)
      fun h ↦ (hasDerivAt_hillPos_of_pos hθ h).differentiableAt) (fun x hx ↦ ?_) (convex_Ici 0)
    have hbd := deriv_hillPos_nonneg_and_le hθ hn hx
    rw [← NNReal.coe_le_coe]
    simpa [coe_nnNorm, NNReal.coe_div, Real.norm_eq_abs, abs_of_nonneg hbd.1,
      abs_of_nonneg (zero_le_one.trans hn), abs_of_pos hθ] using hbd.2
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hle : ∀ a b : ℝ, max a 0 - max b 0 ≤ |a - b| := fun a b ↦ sub_le_iff_le_add.mpr
    (max_le (by linarith [le_max_left b 0, le_abs_self (a - b)])
      (by linarith [le_max_right b 0, abs_nonneg (a - b)]))
  exact (hIci.dist_le_mul (max x 0) (le_max_right x 0) (max y 0) (le_max_right y 0)).trans
    (mul_le_mul_of_nonneg_left (by rw [Real.dist_eq, Real.dist_eq, abs_le]; exact
      ⟨by linarith [hle y x, abs_sub_comm x y], hle x y⟩) (NNReal.coe_nonneg _))

/-- Recursive De Morgan evaluation of a propositional formula using domain-guarded Hill kernels. -/
noncomputable def hillEvalGuarded {V : Type*} (θ : V → ℝ) (n : ℝ) (x : V → ℝ)
    (φ : PropFormula V) : ℝ := deMorganEval (fun j ↦ hillPosGuarded (θ j) n (x j)) φ
theorem hillEvalGuarded_def {V : Type*} (θ : V → ℝ) (n : ℝ) (x : V → ℝ) (φ : PropFormula V) :
    hillEvalGuarded θ n x φ = deMorganEval (fun j ↦ hillPosGuarded (θ j) n (x j)) φ := by rfl
@[simp] theorem hillEvalGuarded_bot {V : Type*} (θ : V → ℝ) (n : ℝ) (x : V → ℝ) :
    hillEvalGuarded θ n x .bot = 0 := deMorganEval_bot _
@[simp] theorem hillEvalGuarded_top {V : Type*} (θ : V → ℝ) (n : ℝ) (x : V → ℝ) :
    hillEvalGuarded θ n x .top = 1 := deMorganEval_top _
@[simp] theorem hillEvalGuarded_var {V : Type*} (θ : V → ℝ) (n : ℝ) (x : V → ℝ) (j : V) :
    hillEvalGuarded θ n x (.var j) = hillPosGuarded (θ j) n (x j) := deMorganEval_var _ j
@[simp] theorem hillEvalGuarded_neg {V : Type*} (θ : V → ℝ) (n : ℝ) (x : V → ℝ)
    (φ : PropFormula V) : hillEvalGuarded θ n x (.neg φ) = 1 - hillEvalGuarded θ n x φ :=
  deMorganEval_neg _ φ
@[simp] theorem hillEvalGuarded_and {V : Type*} (θ : V → ℝ) (n : ℝ) (x : V → ℝ)
    (φ ψ : PropFormula V) : hillEvalGuarded θ n x (.and φ ψ) =
      hillEvalGuarded θ n x φ * hillEvalGuarded θ n x ψ := deMorganEval_and _ φ ψ
@[simp] theorem hillEvalGuarded_or {V : Type*} (θ : V → ℝ) (n : ℝ) (x : V → ℝ)
    (φ ψ : PropFormula V) : hillEvalGuarded θ n x (.or φ ψ) =
      1 - (1 - hillEvalGuarded θ n x φ) * (1 - hillEvalGuarded θ n x ψ) := deMorganEval_or _ φ ψ

theorem hillEvalGuarded_mem_Icc {V : Type*} {θ : V → ℝ} (hθ : ∀ j, 0 < θ j) (n : ℝ)
    (x : V → ℝ) (φ : PropFormula V) : hillEvalGuarded θ n x φ ∈ Set.Icc (0 : ℝ) 1 :=
  deMorganEval_mem_Icc (fun j ↦ ⟨hillPosGuarded_nonneg (hθ j) n (x j),
    hillPosGuarded_le_one (hθ j) n (x j)⟩) φ

/-- Explicit global Lipschitz constant for `hillEvalGuarded`. -/
noncomputable def hillGuardedLip {V : Type*} (θ : V → ℝ) (n : ℝ) : PropFormula V → ℝ≥0
  | .bot => 0 | .top => 0 | .var j => ‖n‖₊ / ‖θ j‖₊ | .neg φ => hillGuardedLip θ n φ
  | .and φ ψ => hillGuardedLip θ n φ + hillGuardedLip θ n ψ
  | .or φ ψ => hillGuardedLip θ n φ + hillGuardedLip θ n ψ

private lemma lipschitzWith_one_sub_real {E : Type*} [PseudoMetricSpace E] {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzWith K f) : LipschitzWith K fun x ↦ 1 - f x :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, show (1 - f x) - (1 - f y) = -(f x - f y) by ring, abs_neg]
    simpa [Real.dist_eq] using hf.dist_le_mul x y

private lemma lipschitzWith_mul_Icc {E : Type*} [PseudoMetricSpace E] {Kf Kg : ℝ≥0}
    {f g : E → ℝ} (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (hf01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hg01 : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) :
    LipschitzWith (Kf + Kg) fun x ↦ f x * g x := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, show f x * g x - f y * g y = (f x - f y) * g x + f y * (g x - g y) by ring]
  have h1 : |(f x - f y) * g x| ≤ dist (f x) (f y) := by
    rw [abs_mul, abs_of_nonneg (hg01 x).1, Real.dist_eq]
    exact mul_le_of_le_one_right (abs_nonneg _) (hg01 x).2
  have h2 : |f y * (g x - g y)| ≤ dist (g x) (g y) := by
    rw [abs_mul, abs_of_nonneg (hf01 y).1, Real.dist_eq]
    exact mul_le_of_le_one_left (abs_nonneg _) (hf01 y).2
  exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans
    ((add_le_add (hf.dist_le_mul x y) (hg.dist_le_mul x y)).trans_eq (by push_cast; ring))

/-- Global `hillGuardedLip θ n φ`-Lipschitz continuity of `x ↦ hillEvalGuarded θ n x φ`. -/
theorem lipschitzWith_hillEvalGuarded {V : Type*} [Fintype V] {θ : V → ℝ} (hθ : ∀ j, 0 < θ j)
    {n : ℝ} (hn : 1 ≤ n) (φ : PropFormula V) :
    LipschitzWith (hillGuardedLip θ n φ) (fun x ↦ hillEvalGuarded θ n x φ) := by
  induction φ with
  | var j =>
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simpa [hillEvalGuarded_var, hillGuardedLip] using
      ((lipschitzWith_hillPosGuarded (hθ j) hn).dist_le_mul (x j) (y j)).trans
        (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y j) (NNReal.coe_nonneg _))
  | top | bot => simp [hillGuardedLip]
  | neg _ ih => simpa only [hillEvalGuarded_neg, hillGuardedLip] using lipschitzWith_one_sub_real ih
  | and φ ψ ihφ ihψ =>
    simpa only [hillEvalGuarded_and, hillGuardedLip] using lipschitzWith_mul_Icc ihφ ihψ
      (fun x ↦ hillEvalGuarded_mem_Icc hθ n x φ) (fun x ↦ hillEvalGuarded_mem_Icc hθ n x ψ)
  | or φ ψ ihφ ihψ =>
    have h01 : ∀ χ : PropFormula V, ∀ x, 1 - hillEvalGuarded θ n x χ ∈ Set.Icc (0 : ℝ) 1 :=
      fun χ x ↦ ⟨sub_nonneg.mpr (hillEvalGuarded_mem_Icc hθ n x χ).2,
        sub_le_self 1 (hillEvalGuarded_mem_Icc hθ n x χ).1⟩
    simpa only [hillEvalGuarded_or, hillGuardedLip] using lipschitzWith_one_sub_real
      (lipschitzWith_mul_Icc (lipschitzWith_one_sub_real ihφ) (lipschitzWith_one_sub_real ihψ)
        (h01 φ) (h01 ψ))

/-! ### 3. Six-Gene Regulatory Functions (`eq:boolean_motif_phi`), Fields, and Flows -/

theorem sixGenePhi_g1 (x : SixGene → ℝ) :
    deMorganPhi sixGeneTheta sixGeneLam (sixGeneRules .g1) x = 0 := by simp
theorem sixGenePhi_g2 (x : SixGene → ℝ) : deMorganPhi sixGeneTheta sixGeneLam (sixGeneRules .g2) x =
    logisticPos 0.5 7.01836 (x .g1) := by simp
theorem sixGenePhi_g3 (x : SixGene → ℝ) : deMorganPhi sixGeneTheta sixGeneLam (sixGeneRules .g3) x =
    logisticNeg 0.5 7.01836 (x .g4) := by simp
theorem sixGenePhi_g4 (x : SixGene → ℝ) : deMorganPhi sixGeneTheta sixGeneLam (sixGeneRules .g4) x =
    logisticNeg 0.5 7.01836 (x .g3) := by simp
theorem sixGenePhi_g5 (x : SixGene → ℝ) :
    deMorganPhi sixGeneTheta sixGeneLam (sixGeneRules .g5) x = 1 -
      (1 - logisticPos 0.5 7.01836 (x .g3)) * (1 - logisticPos 0.5 7.01836 (x .g6)) := by simp
theorem sixGenePhi_g6 (x : SixGene → ℝ) :
    deMorganPhi sixGeneTheta sixGeneLam (sixGeneRules .g6) x =
      logisticPos 0.5 7.01836 (x .g3) * logisticNeg 0.5 7.01836 (x .g2) := by simp

theorem sixGeneHillGuardedPhi_g1 (x : SixGene → ℝ) :
    hillEvalGuarded sixGeneTheta sixGeneHillExp x (sixGeneRules .g1) = 0 := by simp
theorem sixGeneHillGuardedPhi_g2 (x : SixGene → ℝ) :
    hillEvalGuarded sixGeneTheta sixGeneHillExp x (sixGeneRules .g2) =
      hillPosGuarded 0.5 3.50918 (x .g1) := by simp [sixGeneHillExp_def]
theorem sixGeneHillGuardedPhi_g3 (x : SixGene → ℝ) :
    hillEvalGuarded sixGeneTheta sixGeneHillExp x (sixGeneRules .g3) =
      hillNegGuarded 0.5 3.50918 (x .g4) := by
  simp [sixGeneHillExp_def, hillNegGuarded_eq_one_sub (by norm_num : (0 : ℝ) < 0.5)]
theorem sixGeneHillGuardedPhi_g4 (x : SixGene → ℝ) :
    hillEvalGuarded sixGeneTheta sixGeneHillExp x (sixGeneRules .g4) =
      hillNegGuarded 0.5 3.50918 (x .g3) := by
  simp [sixGeneHillExp_def, hillNegGuarded_eq_one_sub (by norm_num : (0 : ℝ) < 0.5)]
theorem sixGeneHillGuardedPhi_g5 (x : SixGene → ℝ) :
    hillEvalGuarded sixGeneTheta sixGeneHillExp x (sixGeneRules .g5) = 1 -
      (1 - hillPosGuarded 0.5 3.50918 (x .g3)) * (1 - hillPosGuarded 0.5 3.50918 (x .g6)) := by
  simp [sixGeneHillExp_def]
theorem sixGeneHillGuardedPhi_g6 (x : SixGene → ℝ) :
    hillEvalGuarded sixGeneTheta sixGeneHillExp x (sixGeneRules .g6) =
      hillPosGuarded 0.5 3.50918 (x .g3) * hillNegGuarded 0.5 3.50918 (x .g2) := by
  simp [sixGeneHillExp_def, hillNegGuarded_eq_one_sub (by norm_num : (0 : ℝ) < 0.5)]

/-- Slope-matched logistic vector field for the six-gene motif. -/
noncomputable def sixGeneLogisticField : (SixGene → ℝ) → (SixGene → ℝ) :=
  multiGeneField sixGeneKappa sixGeneGamma sixGeneTheta sixGeneLam sixGeneRules
/-- Global Lipschitz flow of the slope-matched six-gene logistic ODE system. -/
noncomputable def sixGeneLogisticFlow : Flow ℝ (SixGene → ℝ) :=
  multiGeneFlow sixGeneKappa sixGeneGamma sixGeneTheta sixGeneLam sixGeneRules
/-- Slope-matched six-gene logistic trajectory starting from `sixGeneInit`. -/
noncomputable def sixGeneLogisticTraj (t : ℝ) : SixGene → ℝ := sixGeneLogisticFlow t sixGeneInit
theorem sixGeneLogisticField_def : sixGeneLogisticField =
    multiGeneField sixGeneKappa sixGeneGamma sixGeneTheta sixGeneLam sixGeneRules := by rfl
@[simp] theorem sixGeneLogisticField_apply (x : SixGene → ℝ) (g : SixGene) :
    sixGeneLogisticField x g =
      sixGeneKappa g * deMorganPhi sixGeneTheta sixGeneLam (sixGeneRules g) x -
        sixGeneGamma g * x g := by rw [sixGeneLogisticField_def, multiGeneField_apply]
theorem sixGeneLogisticFlow_def : sixGeneLogisticFlow =
    multiGeneFlow sixGeneKappa sixGeneGamma sixGeneTheta sixGeneLam sixGeneRules := by rfl
theorem sixGeneLogisticTraj_def :
    sixGeneLogisticTraj = fun t ↦ sixGeneLogisticFlow t sixGeneInit := by rfl
@[simp] theorem sixGeneLogisticTraj_zero : sixGeneLogisticTraj 0 = sixGeneInit := by
  rw [sixGeneLogisticTraj_def]; simp
theorem lipschitzWith_sixGeneLogisticField :
    LipschitzWith (multiGeneLip sixGeneKappa sixGeneGamma sixGeneLam sixGeneRules)
      sixGeneLogisticField :=
  lipschitzWith_multiGeneField sixGeneKappa sixGeneGamma sixGeneTheta sixGeneLam sixGeneRules
theorem contDiff_sixGeneLogisticField {m : WithTop ℕ∞} : ContDiff ℝ m sixGeneLogisticField :=
  contDiff_multiGeneField sixGeneKappa sixGeneGamma sixGeneTheta sixGeneLam sixGeneRules
theorem hasDerivAt_sixGeneLogisticTraj_coord (t : ℝ) (g : SixGene) :
    HasDerivAt (fun s ↦ sixGeneLogisticTraj s g) (sixGeneKappa g *
        deMorganPhi sixGeneTheta sixGeneLam (sixGeneRules g) (sixGeneLogisticTraj t) -
      sixGeneGamma g * sixGeneLogisticTraj t g) t := by
  simpa [sixGeneLogisticTraj_def, sixGeneLogisticFlow_def] using
    hasDerivAt_multiGeneFlow_coord sixGeneKappa sixGeneGamma sixGeneTheta sixGeneLam sixGeneRules
      sixGeneInit t g

/-- Domain-guarded Hill vector field for the six-gene motif. -/
noncomputable def sixGeneHillGuardedField (x : SixGene → ℝ) (g : SixGene) : ℝ :=
  sixGeneKappa g * hillEvalGuarded sixGeneTheta sixGeneHillExp x (sixGeneRules g) -
    sixGeneGamma g * x g
/-- Explicit global Lipschitz constant for `sixGeneHillGuardedField`. -/
noncomputable def sixGeneHillGuardedLip : ℝ≥0 := Finset.univ.sup fun g : SixGene ↦
  ‖sixGeneKappa g‖₊ * hillGuardedLip sixGeneTheta sixGeneHillExp (sixGeneRules g) +
    ‖sixGeneGamma g‖₊
theorem sixGeneHillGuardedField_def : sixGeneHillGuardedField = fun x g ↦
    sixGeneKappa g * hillEvalGuarded sixGeneTheta sixGeneHillExp x (sixGeneRules g) -
      sixGeneGamma g * x g := by rfl
@[simp] theorem sixGeneHillGuardedField_apply (x : SixGene → ℝ) (g : SixGene) :
    sixGeneHillGuardedField x g =
      sixGeneKappa g * hillEvalGuarded sixGeneTheta sixGeneHillExp x (sixGeneRules g) -
        sixGeneGamma g * x g := by rfl

theorem lipschitzWith_sixGeneHillGuardedField :
    LipschitzWith sixGeneHillGuardedLip sixGeneHillGuardedField := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)]
  intro g; simp only [sixGeneHillGuardedField_apply]
  have h1 := (lipschitzWith_hillEvalGuarded sixGeneTheta_pos one_le_sixGeneHillExp
    (sixGeneRules g)).dist_le_mul x y
  have h2 := dist_le_pi_dist x y g
  let L : ℝ≥0 := ‖sixGeneKappa g‖₊ * hillGuardedLip sixGeneTheta sixGeneHillExp (sixGeneRules g) +
    ‖sixGeneGamma g‖₊
  have hle : (L : ℝ) ≤ sixGeneHillGuardedLip := NNReal.coe_le_coe.mpr (Finset.le_sup
    (f := fun j : SixGene ↦ ‖sixGeneKappa j‖₊ *
      hillGuardedLip sixGeneTheta sixGeneHillExp (sixGeneRules j) + ‖sixGeneGamma j‖₊)
    (Finset.mem_univ g))
  have hle' := mul_le_mul_of_nonneg_right hle (dist_nonneg : (0 : ℝ) ≤ dist x y)
  simp only [L, NNReal.coe_add, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs] at hle'
  let φ := fun z ↦ hillEvalGuarded sixGeneTheta sixGeneHillExp z (sixGeneRules g)
  rw [Real.dist_eq, show (sixGeneKappa g * φ x - sixGeneGamma g * x g) -
      (sixGeneKappa g * φ y - sixGeneGamma g * y g) =
      sixGeneKappa g * (φ x - φ y) - sixGeneGamma g * (x g - y g) by ring]
  have habs := abs_sub (sixGeneKappa g * (φ x - φ y)) (sixGeneGamma g * (x g - y g))
  simp only [abs_mul, Real.dist_eq] at habs h1 h2
  exact habs.trans (by nlinarith [abs_nonneg (sixGeneKappa g), abs_nonneg (sixGeneGamma g)])

/-- Global Lipschitz flow of the domain-guarded six-gene Hill ODE system. -/
noncomputable def sixGeneHillGuardedFlow : Flow ℝ (SixGene → ℝ) :=
  TauCeti.flowOfLipschitz sixGeneHillGuardedField lipschitzWith_sixGeneHillGuardedField
/-- Domain-guarded six-gene Hill trajectory starting from `sixGeneInit`. -/
noncomputable def sixGeneHillGuardedTraj (t : ℝ) : SixGene → ℝ :=
  sixGeneHillGuardedFlow t sixGeneInit
theorem sixGeneHillGuardedFlow_def : sixGeneHillGuardedFlow =
    TauCeti.flowOfLipschitz sixGeneHillGuardedField lipschitzWith_sixGeneHillGuardedField := by rfl
theorem sixGeneHillGuardedTraj_def :
    sixGeneHillGuardedTraj = fun t ↦ sixGeneHillGuardedFlow t sixGeneInit := by rfl
@[simp] theorem sixGeneHillGuardedTraj_zero : sixGeneHillGuardedTraj 0 = sixGeneInit := by
  rw [sixGeneHillGuardedTraj_def]; simp

theorem hasDerivAt_sixGeneHillGuardedTraj_coord (t : ℝ) (g : SixGene) :
    HasDerivAt (fun s ↦ sixGeneHillGuardedTraj s g) (sixGeneKappa g *
        hillEvalGuarded sixGeneTheta sixGeneHillExp (sixGeneHillGuardedTraj t) (sixGeneRules g) -
      sixGeneGamma g * sixGeneHillGuardedTraj t g) t := by
  have hd := TauCeti.hasDerivAt_flowOfLipschitz lipschitzWith_sixGeneHillGuardedField sixGeneInit t
  simpa [Function.comp_def, sixGeneHillGuardedTraj_def, sixGeneHillGuardedFlow_def,
    sixGeneHillGuardedField_apply] using ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : SixGene ↦ ℝ) g).hasFDerivAt (x := sixGeneHillGuardedTraj t)).comp_hasDerivAt
      t hd

/-! ### 4. Forward Box Invariance and Exact `g₁` Exponential Decay -/

/-- Forward invariance of `∏ᵢ [0, κᵢ / γᵢ]` for both trajectories. -/
theorem sixGeneLogisticTraj_mem_box {t : ℝ} (ht : 0 ≤ t) (g : SixGene) :
    sixGeneLogisticTraj t g ∈ Set.Icc 0 (sixGeneKappa g / sixGeneGamma g) := by
  rw [sixGeneLogisticTraj_def, sixGeneLogisticFlow_def]
  exact multiGeneFlow_box_invariant sixGeneRules (fun i ↦ (sixGeneKappa_pos i).le) sixGeneGamma_pos
    sixGeneInit_mem_box ht g

private lemma coord_box_invariant_of_Icc {κ γ : ℝ} {φ x : ℝ → ℝ} (hκ : 0 ≤ κ) (hγ : 0 < γ)
    (hφ : ∀ s, φ s ∈ Set.Icc (0 : ℝ) 1) (hx0 : x 0 ∈ Set.Icc 0 (κ / γ))
    (hx : ∀ t, HasDerivAt x (κ * φ t - γ * x t) t) {t : ℝ} (ht : 0 ≤ t) :
    x t ∈ Set.Icc 0 (κ / γ) := by
  have he : ∀ s, HasDerivAt (fun r ↦ Real.exp (γ * r)) (γ * Real.exp (γ * s)) s := fun s ↦ by
    simpa [mul_comm] using ((hasDerivAt_id s).const_mul γ).exp
  let u : ℝ → ℝ := fun s ↦ x s * Real.exp (γ * s)
  let v : ℝ → ℝ := fun s ↦ (x s - κ / γ) * Real.exp (γ * s)
  have hu : Monotone u := monotone_of_deriv_nonneg
    (fun s ↦ ((hx s).mul (he s)).differentiableAt) fun s ↦ by
      rw [(show HasDerivAt u (κ * φ s * Real.exp (γ * s)) s by
        convert (hx s).mul (he s) using 1; ring).deriv]
      exact mul_nonneg (mul_nonneg hκ (hφ s).1) (Real.exp_pos _).le
  have hv : Antitone v := antitone_of_deriv_nonpos
    (fun s ↦ (((hx s).sub_const (κ / γ)).mul (he s)).differentiableAt) fun s ↦ by
      rw [(show HasDerivAt v (κ * (φ s - 1) * Real.exp (γ * s)) s by
        convert ((hx s).sub_const (κ / γ)).mul (he s) using 1; field_simp [hγ.ne']; ring).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hκ
        (sub_nonpos.mpr (hφ s).2)) (Real.exp_pos _).le
  refine ⟨(mul_nonneg_iff_of_pos_right (Real.exp_pos (γ * t))).mp
    ((by simpa [u] using hx0.1 : 0 ≤ u 0).trans (hu ht)), ?_⟩
  by_contra hgt
  exact (mul_pos (sub_pos.mpr (not_le.mp hgt)) (Real.exp_pos (γ * t))).not_ge
    ((hv ht).trans (by simpa [v] using sub_nonpos.mpr hx0.2))

theorem sixGeneHillGuardedTraj_mem_box {t : ℝ} (ht : 0 ≤ t) (g : SixGene) :
    sixGeneHillGuardedTraj t g ∈ Set.Icc 0 (sixGeneKappa g / sixGeneGamma g) :=
  coord_box_invariant_of_Icc (sixGeneKappa_pos g).le (sixGeneGamma_pos g)
    (fun s ↦ hillEvalGuarded_mem_Icc sixGeneTheta_pos sixGeneHillExp
      (sixGeneHillGuardedTraj s) (sixGeneRules g))
    (by simpa using sixGeneInit_mem_box g) (fun s ↦ hasDerivAt_sixGeneHillGuardedTraj_coord s g) ht

/-- Exact closed-form exponential decay `x₁(t) = 0.8 * exp (-t)` for both models. -/
theorem sixGeneLogisticTraj_g1 (t : ℝ) : sixGeneLogisticTraj t .g1 = 0.8 * Real.exp (-t) := by
  simpa using multiGene_coord_bot (V := SixGene) (κ := sixGeneKappa) (γ := sixGeneGamma)
    (θ := sixGeneTheta) (lam := sixGeneLam) (rules := sixGeneRules) (i := .g1)
    sixGeneRules_g1 (fun s ↦ hasDerivAt_sixGeneLogisticTraj_coord s .g1) t

theorem sixGeneHillGuardedTraj_g1 (t : ℝ) :
    sixGeneHillGuardedTraj t .g1 = 0.8 * Real.exp (-t) := by
  let u : ℝ → ℝ := fun s ↦ sixGeneHillGuardedTraj s .g1 * Real.exp s
  have hu : ∀ s, HasDerivAt u 0 s := fun s ↦ by
    have hd := hasDerivAt_sixGeneHillGuardedTraj_coord s .g1
    rw [sixGeneRules_g1, hillEvalGuarded_bot, mul_zero, zero_sub,
      sixGeneGamma_apply, one_mul] at hd
    convert hd.mul (Real.hasDerivAt_exp s) using 1; ring
  have hc := is_const_of_deriv_eq_zero (fun s ↦ (hu s).differentiableAt)
    (fun s ↦ (hu s).deriv) t 0
  calc sixGeneHillGuardedTraj t .g1 = u t * Real.exp (-t) := by
        dsimp [u]; rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = 0.8 * Real.exp (-t) := by rw [hc]; simp [u]

private lemma tendsto_const_mul_exp_neg (c : ℝ) :
    Tendsto (fun t : ℝ ↦ c * Real.exp (-t)) atTop (𝓝 0) := by
  simpa [mul_zero] using (tendsto_const_nhds (x := c)).mul
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)

theorem sixGeneLogisticTraj_g1_tendsto_zero :
    Tendsto (fun t ↦ sixGeneLogisticTraj t .g1) atTop (𝓝 0) :=
  (tendsto_const_mul_exp_neg 0.8).congr fun t ↦ (sixGeneLogisticTraj_g1 t).symm

theorem sixGeneHillGuardedTraj_g1_tendsto_zero :
    Tendsto (fun t ↦ sixGeneHillGuardedTraj t .g1) atTop (𝓝 0) :=
  (tendsto_const_mul_exp_neg 0.8).congr fun t ↦ (sixGeneHillGuardedTraj_g1 t).symm

/-! ### 5. Equilibria, Basal Bounds (`eq:boolean_motif_basal`), and `g₂` Convergence Contrast -/

/-- Closed-form basal production value `κ₂ f⁺(0; θ, λ) / γ₂ = (1 + exp 3.50918)⁻¹`. -/
theorem sixGene_basal_eq :
    sixGeneKappa .g2 * logisticPos (sixGeneTheta .g1) (sixGeneLam .g1) 0 / sixGeneGamma .g2 =
      (1 + Real.exp 3.50918)⁻¹ := by
  rw [sixGeneKappa_g2, sixGeneGamma_apply, sixGeneTheta_apply, sixGeneLam_apply,
    logisticPos_zero, one_mul, div_one]; norm_num

/-- Sharp bracket `(1 + exp 3.50918)⁻¹ ∈ (0.02905, 0.02906)` (`eq:boolean_motif_basal`). -/
theorem sixGene_basal_bounds :
    (1 + Real.exp 3.50918)⁻¹ ∈ Set.Ioo (0.02905 : ℝ) 0.02906 := by
  have hexp3 : Real.exp (3 : ℝ) = (Real.exp 1) ^ (3 : ℕ) := by
    rw [← Real.exp_nat_mul, mul_one]; norm_num
  have h3_lo : (2.7182818283 : ℝ) ^ 3 < Real.exp 3 :=
    hexp3 ▸ pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
  have h3_hi : Real.exp 3 < (2.7182818286 : ℝ) ^ 3 :=
    hexp3 ▸ pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
  have hr_lo := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.50918) 6
  have hr_hi := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 0.50918) (by norm_num)
    (by norm_num : 0 < 6)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hr_lo hr_hi
  have hr_lo' : (1.663900 : ℝ) < Real.exp 0.50918 := by norm_num at hr_lo; linarith
  have hr_hi' : Real.exp 0.50918 < (1.663960 : ℝ) := by norm_num at hr_hi; linarith
  have hsplit : Real.exp (3.50918 : ℝ) = Real.exp 3 * Real.exp 0.50918 := by
    rw [← Real.exp_add]; norm_num
  have hexp_lo : (33.420 : ℝ) < Real.exp 3.50918 := by
    rw [hsplit]
    calc (33.420 : ℝ) < (2.7182818283 : ℝ) ^ 3 * 1.663900 := by norm_num
      _ < Real.exp 3 * Real.exp 0.50918 := by gcongr
  have hexp_hi : Real.exp 3.50918 < (33.422 : ℝ) := by
    rw [hsplit]
    calc Real.exp 3 * Real.exp 0.50918 < (2.7182818286 : ℝ) ^ 3 * 1.663960 := by gcongr
      _ < (33.422 : ℝ) := by norm_num
  rw [inv_eq_one_div]
  exact ⟨(lt_div_iff₀ (by linarith)).mpr (by linarith),
    (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩

/-- Equilibrium contrast: `x* .g2 = 0` for guarded Hill vs `(1 + exp 3.50918)⁻¹` for logistic. -/
theorem sixGeneHillGuardedField_eq_zero_g1_g2 {x : SixGene → ℝ}
    (hx : sixGeneHillGuardedField x = 0) : x .g1 = 0 ∧ x .g2 = 0 := by
  have h1 : x .g1 = 0 := by simpa using congrFun hx .g1
  have h2 : x .g2 = 0 := by
    simpa [h1, sixGeneHillExp_def, hillPosGuarded_zero _ (by norm_num : (0 : ℝ) < 3.50918)] using
      congrFun hx .g2
  exact ⟨h1, h2⟩

theorem sixGeneLogisticField_eq_zero_g1_g2 {x : SixGene → ℝ}
    (hx : sixGeneLogisticField x = 0) : x .g1 = 0 ∧ x .g2 = (1 + Real.exp 3.50918)⁻¹ := by
  have h1 : x .g1 = 0 := by simpa using congrFun hx .g1
  have h2 := congrFun hx .g2
  simp [h1, logisticPos_zero, sub_eq_zero] at h2
  exact ⟨h1, h2.symm.trans (by norm_num)⟩

private lemma exists_fixedPoint_of_continuous_Icc (f : ℝ → ℝ) (hf : Continuous f)
    (h0 : 0 ≤ f 0) (h1 : f 1.2 ≤ 1.2) : ∃ r ∈ Set.Icc (0 : ℝ) 1.2, f r = r := by
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1.2)
    (continuous_id.sub hf).continuousOn
    (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Set.Icc ((0 : ℝ) - f 0) (1.2 - f 1.2))
  exact ⟨r, hr, by simp only [Pi.sub_apply, id_eq] at hreq; linarith⟩

/-- Non-vacuity witnesses: both vector fields admit equilibria in the state space. -/
theorem exists_sixGeneHillGuardedField_eq_zero :
    ∃ x : SixGene → ℝ, sixGeneHillGuardedField x = 0 := by
  let s : ℝ → ℝ := fun r ↦ 1.2 * (1 - hillPosGuarded 0.5 3.50918 r)
  obtain ⟨r, _, hr⟩ := exists_fixedPoint_of_continuous_Icc s
    (continuous_const.mul (continuous_const.sub (continuous_hillPosGuarded (by norm_num)
      (by norm_num))))
    (by norm_num [s, hillPosGuarded_zero _ (by norm_num : (0 : ℝ) < 3.50918)])
    (by have := hillPosGuarded_nonneg (by norm_num : (0 : ℝ) < 0.5) 3.50918 1.2
        dsimp [s]; linarith)
  let x6 := 0.9 * hillPosGuarded 0.5 3.50918 r
  let x5 := 1 - (1 - hillPosGuarded 0.5 3.50918 r) * (1 - hillPosGuarded 0.5 3.50918 x6)
  refine ⟨fun | .g1 => 0 | .g2 => 0 | .g3 => r | .g4 => r | .g5 => x5 | .g6 => x6,
    funext fun g ↦ ?_⟩
  cases g <;> simp [sixGeneHillExp_def, hillPosGuarded_zero _ (by norm_num : (0 : ℝ) < 3.50918),
    x5, x6] <;> [dsimp [s] at hr; dsimp [s] at hr] <;> linarith

theorem exists_sixGeneLogisticField_eq_zero :
    ∃ x : SixGene → ℝ, sixGeneLogisticField x = 0 := by
  let s : ℝ → ℝ := fun r ↦ 1.2 * logisticNeg 0.5 7.01836 r
  obtain ⟨r, _, hr⟩ := exists_fixedPoint_of_continuous_Icc s
    (continuous_const.mul (contDiff_logisticNeg (m := ⊤) 0.5 7.01836).continuous)
    (mul_nonneg (by norm_num) (logisticNeg_nonneg _ _ _))
    (by have := logisticNeg_le_one 0.5 7.01836 1.2; dsimp [s]; linarith)
  let x2 := logisticPos 0.5 7.01836 0
  let x6 := 0.9 * (logisticPos 0.5 7.01836 r * logisticNeg 0.5 7.01836 x2)
  let x5 := 1 - (1 - logisticPos 0.5 7.01836 r) * (1 - logisticPos 0.5 7.01836 x6)
  refine ⟨fun | .g1 => 0 | .g2 => x2 | .g3 => r | .g4 => r | .g5 => x5 | .g6 => x6,
    funext fun g ↦ ?_⟩
  cases g <;> simp [x2, x5, x6, ← logisticNeg_eq_one_sub] <;>
    [dsimp [s] at hr; dsimp [s] at hr] <;> linarith

private lemma eventually_lt_add_of_hasDerivAt_sub (f x : ℝ → ℝ) {M ε : ℝ}
    (hf : ∀ᶠ t in atTop, f t ≤ M) (hx : ∀ t ≥ 0, HasDerivAt x (f t - x t) t) (hε : 0 < ε) :
    ∀ᶠ t in atTop, x t < M + ε := by
  obtain ⟨T₀, hT₀⟩ := hf.exists_forall_of_atTop
  set T : ℝ := max T₀ 0; have hT_nn : 0 ≤ T := le_max_right T₀ 0
  let u : ℝ → ℝ := fun t ↦ (x t - M) * Real.exp t
  have hu_d : ∀ t ≥ T, HasDerivAt u ((f t - M) * Real.exp t) t := fun t ht ↦ by
    convert ((hx t (hT_nn.trans ht)).sub_const M).mul (Real.hasDerivAt_exp t) using 1; ring
  have hu_anti : AntitoneOn u (Set.Ici T) := antitoneOn_of_deriv_nonpos (convex_Ici T)
    (fun t ht ↦ (hu_d t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hu_d t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      rw [(hu_d t (interior_subset ht)).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hT₀ t ((le_max_left T₀ 0).trans (interior_subset ht)))) (Real.exp_pos t).le
  filter_upwards [(tendsto_const_mul_exp_neg |u T|).eventually (gt_mem_nhds hε),
    eventually_ge_atTop T] with t ht_tail htT
  have h2 := mul_le_mul_of_nonneg_right (hu_anti (le_rfl : T ∈ Set.Ici T) htT htT)
    (Real.exp_pos (-t)).le
  have hid : u t * Real.exp (-t) = x t - M := by dsimp [u]; rw [mul_assoc, ← Real.exp_add]; simp
  linarith [(mul_le_mul_of_nonneg_right (le_abs_self (u T)) (Real.exp_pos (-t)).le).trans_lt
    ht_tail]

/-- Asymptotic tracking lemma for `x'(t) = f(t) - x(t)`: if `f(t) → L`, then `x(t) → L`. -/
theorem tendsto_of_hasDerivAt_sub_eq_forcing {f x : ℝ → ℝ} {L : ℝ}
    (hf : Tendsto f atTop (𝓝 L)) (hx : ∀ t ≥ 0, HasDerivAt x (f t - x t) t) :
    Tendsto x atTop (𝓝 L) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have hup := eventually_lt_add_of_hasDerivAt_sub f x
    ((hf.eventually (gt_mem_nhds (lt_add_of_pos_right L (half_pos hε)))).mono fun _ ↦ le_of_lt)
    hx (half_pos hε)
  have hlo := eventually_lt_add_of_hasDerivAt_sub (fun t ↦ -f t) (fun t ↦ -x t)
    ((hf.neg.eventually (gt_mem_nhds (lt_add_of_pos_right (-L) (half_pos hε)))).mono
      fun _ ↦ le_of_lt) (fun t ht ↦ (hx t ht).neg.congr_deriv (by ring)) (half_pos hε)
  obtain ⟨T, hT⟩ := (hup.and hlo).exists_forall_of_atTop
  refine ⟨T, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [(hT t ht).2], by linarith [(hT t ht).1]⟩

/-- Under the domain-guarded Hill kernel, `g₂` collapses to `0` (loss of basal expression). -/
theorem sixGeneHillGuardedTraj_g2_tendsto_zero :
    Tendsto (fun t ↦ sixGeneHillGuardedTraj t .g2) atTop (𝓝 0) := by
  refine tendsto_of_hasDerivAt_sub_eq_forcing
    (hillPosGuarded_zero 0.5 (by norm_num : (0 : ℝ) < 3.50918) ▸
      ((continuous_hillPosGuarded (θ := 0.5) (n := 3.50918) (by norm_num)
        (by norm_num)).continuousAt.tendsto).comp sixGeneHillGuardedTraj_g1_tendsto_zero)
    fun t _ ↦ ?_
  simpa [sixGeneHillExp_def] using hasDerivAt_sixGeneHillGuardedTraj_coord t .g2

/-- Under the slope-matched logistic kernel, `g₂` converges to `(1 + exp 3.50918)⁻¹`. -/
theorem sixGeneLogisticTraj_g2_tendsto_basal :
    Tendsto (fun t ↦ sixGeneLogisticTraj t .g2) atTop (𝓝 ((1 + Real.exp 3.50918)⁻¹)) := by
  refine tendsto_of_hasDerivAt_sub_eq_forcing ((by rw [logisticPos_zero]; norm_num :
    logisticPos 0.5 7.01836 0 = (1 + Real.exp 3.50918)⁻¹) ▸
    ((contDiff_logisticPos (m := ⊤) 0.5 7.01836).continuous.continuousAt.tendsto).comp
      sixGeneLogisticTraj_g1_tendsto_zero) fun t _ ↦ ?_
  simpa [sixGeneLam_apply] using hasDerivAt_sixGeneLogisticTraj_coord t .g2

/-- Summary contrast theorem (`eq:boolean_motif_basal`, `fig:boolean_motif`). -/
theorem sixGene_basal_contrast :
    (∀ t, sixGeneHillGuardedTraj t .g1 = 0.8 * Real.exp (-t)) ∧
      (∀ t, sixGeneLogisticTraj t .g1 = 0.8 * Real.exp (-t)) ∧
      Tendsto (fun t ↦ sixGeneHillGuardedTraj t .g2) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ sixGeneLogisticTraj t .g2) atTop (𝓝 ((1 + Real.exp 3.50918)⁻¹)) ∧
      (1 + Real.exp 3.50918)⁻¹ ∈ Set.Ioo (0.02905 : ℝ) 0.02906 :=
  ⟨sixGeneHillGuardedTraj_g1, sixGeneLogisticTraj_g1, sixGeneHillGuardedTraj_g2_tendsto_zero,
    sixGeneLogisticTraj_g2_tendsto_basal, sixGene_basal_bounds⟩

end Papers.arxiv_2605_01056
