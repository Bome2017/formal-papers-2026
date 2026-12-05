module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawit Kiros Redie, Reza Arablouei, Stefan
   Werner, "SA-PEF: Step-Ahead Partial Error Feedback for Efficient Federated Learning",
   arXiv:2601.20738 (v1), https://arxiv.org/abs/2601.20738. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20738.PartialParticipation
public import Papers.arxiv_2601_20738.Convergence

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Witness Counterexamples for Displayed Constant-Stepsize and Unrescaled PP Formulas

Self-contained genuine-carrier witness constructions on `EuclideanSpace ℝ (Fin d)` clarifying two
algebraic specialization and scaling points in `arXiv:2601.20738v1` under standard Lean axioms:

1. When specializing the decaying-stepsize stationary-point bound to a constant inner-loop stepsize
   $\eta_r \equiv \eta_0$, the displayed constant-stepsize formula places the compression factor
   $(1 - 1/\delta)$ in front of the uncompressed local-SGD drift terms $V_0, H_0$ and multiplies
   $C_\sigma, C_\nu$ a second time by $\eta_0^2 L^2 T$ and $\eta_0^2 L^2 T^2$. Both under lossless
   communication ($\delta = 1$ on `EuclideanSpace ℝ (Fin 2)`) and under strictly biased Top-$k$
   sparsification ($\delta = d / (d - 1) > 1$ on `EuclideanSpace ℝ (Fin d)`), concrete smooth
   heterogeneous quadratic instances satisfying all assumptions of the constant-stepsize theorem
   exceed the literal displayed right-hand side (whereas the exact specialization
   `stationary_point_bound_const_stepsize_le` holds).
2. Under partial client participation ($1 \le m < K$) with the unrescaled virtual iterate
   $x_r = w_r - \eta \tilde{e}_r$ and unscaled server step $w_{r+1} = w_r - \eta \bar{C}_{r+1}$,
   the one-round increment $x_{r+1} - x_r$ retains an uncompensated $(1 - p)\bar{C}_{r+1}$ term.
   For a Borel-measurable deterministic contractive compressor ($\delta = 100 > 1$) on
   `EuclideanSpace ℝ (Fin 2)` with $K = 10$, $m = 1$, $T = 1$, $e_r = 0$, $\sigma = 0$, and
   $\nu = 0$, all smooth, dissimilarity, stepsize, and uniform-sampling assumptions hold while
   $\mathbb{E}[f(x_{r+1}) - f(x_r)] > 0$ (motivating the rescaled virtual iterate
   `ppScaledVirtualIterate` and $1/K$-normalized server update `ppNormNextGlobalModel`).

## Main declarations

* `Papers.arxiv_2601_20738.displayedConstVarFactor`,
  `Papers.arxiv_2601_20738.displayedConstHetFactor`,
  `Papers.arxiv_2601_20738.displayedConstRhs`,
  `Papers.arxiv_2601_20738.displayedPPConstRhs`: literal displayed constant-stepsize
  variance and heterogeneity factors and right-hand side expressions.
* `Papers.arxiv_2601_20738.exists_const_stepsize_lossless_counterexample`: lossless
  ($\delta = 1$) witness on `EuclideanSpace ℝ (Fin 2)` satisfying all constant-stepsize
  hypotheses where the literal displayed bound evaluates to $0$ while the average squared global
  gradient norm is strictly positive.
* `Papers.arxiv_2601_20738.exists_const_stepsize_displayed_bound_counterexample`: strictly
  biased ($\delta = d / (d - 1) > 1$) `Optimization.topKApply` witness on `EuclideanSpace ℝ (Fin d)`
  with interior step-ahead $\alpha_r = 1/2 \in (0, 1)$ satisfying all constant-stepsize
  hypotheses while strictly exceeding both `displayedConstRhs` and `displayedPPConstRhs`.
* `Papers.arxiv_2601_20738.exists_pp_unrescaled_virtualIterate_descent_counterexample`:
  partial-participation witness on `EuclideanSpace ℝ (Fin 2)` ($K = 10$, $m = 1$, $T = 1$,
  $\delta = 100 > 1$) satisfying all standing and stepsize hypotheses where the expected objective
  value along the unrescaled virtual iterate strictly increases in one communication round.

## Source correspondence

From `iclr2026_conference.tex` (`arXiv:2601.20738v1`):
* `\label{main_theorem}` (lines 324–342), Appendix A.1.3 (lines 1043–1058), and
  `\eqref{eq:const-eta0-bound}` (lines 1574–1580): `displayedConstVarFactor`,
  `displayedConstHetFactor`, `displayedConstRhs`, `displayedPPConstRhs`,
  `exists_const_stepsize_lossless_counterexample`,
  `exists_const_stepsize_displayed_bound_counterexample`.
* `\label{lem:pp-descent}` and `\eqref{eq:pp-per-round}` (Appendix A.3, lines 1498–1519):
  `exists_pp_unrescaled_virtualIterate_descent_counterexample`.
-/

public section
noncomputable section
open Filter Finset MeasureTheory Metric Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2601_20738

/-! ### Section 1: Constant-Stepsize Displayed Formula Witnesses -/

section ConstantStepsizeDisplayed

/-- Literal displayed variance factor
$C_\sigma := \frac{32}{\eta}\left(6\eta\eta_0^2 L^2 T + 96 L^3 \eta \eta_0^3 T^2\right) +
\frac{32}{\eta}\frac{\mathcal{E}_{\max}}{1 - \rho_{\max}}
\left(4\eta_0 + 96 L^2 \eta_0^3 T^2\right)$ in the constant-stepsize display. -/
def displayedConstVarFactor (η η₀ L E_max ρ_max : ℝ) (T : ℕ) : ℝ :=
  (32 / η) * (6 * η * η₀ ^ 2 * L ^ 2 * (T : ℝ) + 96 * L ^ 3 * η * η₀ ^ 3 * (T : ℝ) ^ 2) +
    (32 / η) * (E_max / (1 - ρ_max)) * (4 * η₀ + 96 * L ^ 2 * η₀ ^ 3 * (T : ℝ) ^ 2)

/-- Function-level defining equation for `displayedConstVarFactor`. -/
theorem displayedConstVarFactor_def : displayedConstVarFactor =
    fun (η η₀ L E_max ρ_max : ℝ) (T : ℕ) ↦
      (32 / η) * (6 * η * η₀ ^ 2 * L ^ 2 * (T : ℝ) + 96 * L ^ 3 * η * η₀ ^ 3 * (T : ℝ) ^ 2) +
        (32 / η) * (E_max / (1 - ρ_max)) * (4 * η₀ + 96 * L ^ 2 * η₀ ^ 3 * (T : ℝ) ^ 2) := by rfl

/-- Pointwise evaluation of `displayedConstVarFactor`. -/
@[simp, grind =] theorem displayedConstVarFactor_apply (η η₀ L E_max ρ_max : ℝ) (T : ℕ) :
    displayedConstVarFactor η η₀ L E_max ρ_max T =
      (32 / η) * (6 * η * η₀ ^ 2 * L ^ 2 * (T : ℝ) + 96 * L ^ 3 * η * η₀ ^ 3 * (T : ℝ) ^ 2) +
        (32 / η) * (E_max / (1 - ρ_max)) * (4 * η₀ + 96 * L ^ 2 * η₀ ^ 3 * (T : ℝ) ^ 2) := by rfl

/-- Literal displayed heterogeneity factor
$C_\nu := \frac{32}{\eta}\left(84\eta\eta_0^2 L^2 T^2 + 1344 L^3 \eta \eta_0^3 T^3\right) +
\frac{32}{\eta}\frac{\mathcal{E}_{\max}}{1 - \rho_{\max}}
\left(8\eta_0 T + 1344 L^2 \eta_0^3 T^3\right)$
in the constant-stepsize display. -/
def displayedConstHetFactor (η η₀ L E_max ρ_max : ℝ) (T : ℕ) : ℝ :=
  (32 / η) * (84 * η * η₀ ^ 2 * L ^ 2 * (T : ℝ) ^ 2 +
      1344 * L ^ 3 * η * η₀ ^ 3 * (T : ℝ) ^ 3) +
    (32 / η) * (E_max / (1 - ρ_max)) *
      (8 * η₀ * (T : ℝ) + 1344 * L ^ 2 * η₀ ^ 3 * (T : ℝ) ^ 3)

/-- Function-level defining equation for `displayedConstHetFactor`. -/
theorem displayedConstHetFactor_def : displayedConstHetFactor =
    fun (η η₀ L E_max ρ_max : ℝ) (T : ℕ) ↦
      (32 / η) * (84 * η * η₀ ^ 2 * L ^ 2 * (T : ℝ) ^ 2 +
          1344 * L ^ 3 * η * η₀ ^ 3 * (T : ℝ) ^ 3) +
        (32 / η) * (E_max / (1 - ρ_max)) *
          (8 * η₀ * (T : ℝ) + 1344 * L ^ 2 * η₀ ^ 3 * (T : ℝ) ^ 3) := by rfl

/-- Pointwise evaluation of `displayedConstHetFactor`. -/
@[simp, grind =] theorem displayedConstHetFactor_apply (η η₀ L E_max ρ_max : ℝ) (T : ℕ) :
    displayedConstHetFactor η η₀ L E_max ρ_max T =
      (32 / η) * (84 * η * η₀ ^ 2 * L ^ 2 * (T : ℝ) ^ 2 +
          1344 * L ^ 3 * η * η₀ ^ 3 * (T : ℝ) ^ 3) +
        (32 / η) * (E_max / (1 - ρ_max)) *
          (8 * η₀ * (T : ℝ) + 1344 * L ^ 2 * η₀ ^ 3 * (T : ℝ) ^ 3) := by rfl

/-- Literal displayed full-participation constant-stepsize right-hand side
$\frac{32 f_{\mathrm{gap}}}{\eta \eta_0 T R} + (1 - 1/\delta)\left(C_\sigma \eta_0^2 L^2 T
\sigma^2 + C_\nu \eta_0^2 L^2 T^2 \nu^2\right) + \frac{128 L \eta_0}{K}\sigma^2$. -/
def displayedConstRhs (K R T : ℕ) (f_gap L δ σ ν η η₀ E_max ρ_max : ℝ) : ℝ :=
  32 * f_gap / (η * η₀ * (T : ℝ) * (R : ℝ)) +
    (1 - 1 / δ) *
      (displayedConstVarFactor η η₀ L E_max ρ_max T * η₀ ^ 2 * L ^ 2 * (T : ℝ) * σ ^ 2 +
        displayedConstHetFactor η η₀ L E_max ρ_max T * η₀ ^ 2 * L ^ 2 * (T : ℝ) ^ 2 * ν ^ 2) +
    128 * L * η₀ / (K : ℝ) * σ ^ 2

/-- Function-level defining equation for `displayedConstRhs`. -/
theorem displayedConstRhs_def : displayedConstRhs =
    fun (K R T : ℕ) (f_gap L δ σ ν η η₀ E_max ρ_max : ℝ) ↦
      32 * f_gap / (η * η₀ * (T : ℝ) * (R : ℝ)) +
        (1 - 1 / δ) *
          (displayedConstVarFactor η η₀ L E_max ρ_max T * η₀ ^ 2 * L ^ 2 * (T : ℝ) * σ ^ 2 +
            displayedConstHetFactor η η₀ L E_max ρ_max T *
              η₀ ^ 2 * L ^ 2 * (T : ℝ) ^ 2 * ν ^ 2) +
        128 * L * η₀ / (K : ℝ) * σ ^ 2 := by rfl

/-- Pointwise evaluation of `displayedConstRhs`. -/
@[simp, grind =] theorem displayedConstRhs_apply
    (K R T : ℕ) (f_gap L δ σ ν η η₀ E_max ρ_max : ℝ) :
    displayedConstRhs K R T f_gap L δ σ ν η η₀ E_max ρ_max =
      32 * f_gap / (η * η₀ * (T : ℝ) * (R : ℝ)) +
        (1 - 1 / δ) *
          (displayedConstVarFactor η η₀ L E_max ρ_max T * η₀ ^ 2 * L ^ 2 * (T : ℝ) * σ ^ 2 +
            displayedConstHetFactor η η₀ L E_max ρ_max T *
              η₀ ^ 2 * L ^ 2 * (T : ℝ) ^ 2 * ν ^ 2) +
        128 * L * η₀ / (K : ℝ) * σ ^ 2 := by rfl

/-- Literal displayed partial-participation constant-stepsize right-hand side
$\frac{32 f_{\mathrm{gap}}}{\eta p \eta_0 T R} + \frac{128 L \eta_0}{\eta p m}\sigma^2 +
\frac{32}{\eta p}(1 - 1/\delta)\left(C_\sigma \eta_0^2 L^2 T \sigma^2 +
C_\nu \eta_0^2 L^2 T^2 \nu^2\right)$. -/
def displayedPPConstRhs (m R T : ℕ) (p f_gap L δ σ ν η η₀ E_max ρ_max : ℝ) : ℝ :=
  32 * f_gap / (η * p * η₀ * (T : ℝ) * (R : ℝ)) +
    128 * L * η₀ / (η * p * (m : ℝ)) * σ ^ 2 +
    (32 / (η * p)) * (1 - 1 / δ) *
      (displayedConstVarFactor η η₀ L E_max ρ_max T * η₀ ^ 2 * L ^ 2 * (T : ℝ) * σ ^ 2 +
        displayedConstHetFactor η η₀ L E_max ρ_max T * η₀ ^ 2 * L ^ 2 * (T : ℝ) ^ 2 * ν ^ 2)

/-- Function-level defining equation for `displayedPPConstRhs`. -/
theorem displayedPPConstRhs_def : displayedPPConstRhs =
    fun (m R T : ℕ) (p f_gap L δ σ ν η η₀ E_max ρ_max : ℝ) ↦
      32 * f_gap / (η * p * η₀ * (T : ℝ) * (R : ℝ)) +
        128 * L * η₀ / (η * p * (m : ℝ)) * σ ^ 2 +
        (32 / (η * p)) * (1 - 1 / δ) *
          (displayedConstVarFactor η η₀ L E_max ρ_max T * η₀ ^ 2 * L ^ 2 * (T : ℝ) * σ ^ 2 +
            displayedConstHetFactor η η₀ L E_max ρ_max T *
              η₀ ^ 2 * L ^ 2 * (T : ℝ) ^ 2 * ν ^ 2) := by rfl

/-- Pointwise evaluation of `displayedPPConstRhs`. -/
@[simp, grind =] theorem displayedPPConstRhs_apply
    (m R T : ℕ) (p f_gap L δ σ ν η η₀ E_max ρ_max : ℝ) :
    displayedPPConstRhs m R T p f_gap L δ σ ν η η₀ E_max ρ_max =
      32 * f_gap / (η * p * η₀ * (T : ℝ) * (R : ℝ)) +
        128 * L * η₀ / (η * p * (m : ℝ)) * σ ^ 2 +
        (32 / (η * p)) * (1 - 1 / δ) *
          (displayedConstVarFactor η η₀ L E_max ρ_max T * η₀ ^ 2 * L ^ 2 * (T : ℝ) * σ ^ 2 +
            displayedConstHetFactor η η₀ L E_max ρ_max T *
              η₀ ^ 2 * L ^ 2 * (T : ℝ) ^ 2 * ν ^ 2) := by rfl

private def errUnit0 {d : ℕ} (hd : 0 < d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ if i = ⟨0, hd⟩ then (1 : ℝ) else 0)

private lemma norm_errUnit0_sq {d : ℕ} (hd : 0 < d) : ‖errUnit0 hd‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
  · simp [errUnit0]
  · intro i _ hi; simp [errUnit0, hi]
  · intro h0; exact absurd (Finset.mem_univ _) h0

private lemma errUnit0_ne_zero {d : ℕ} (hd : 0 < d) : errUnit0 hd ≠ 0 := by
  intro h0
  have hsq := norm_errUnit0_sq hd
  rw [h0, norm_zero] at hsq
  norm_num at hsq

private lemma topKApply_smul_errUnit0 {d : ℕ} (hd : 2 ≤ d) (a : ℝ) :
    Optimization.topKApply (Fin d) (d - 1) (a • errUnit0 (by omega : 0 < d)) =
      a • errUnit0 (by omega : 0 < d) := by
  have hd0 : 0 < d := by omega
  by_cases ha : a = 0
  · subst ha
    rw [zero_smul, Optimization.topKApply_zero_vec]
  · set x : EuclideanSpace ℝ (Fin d) := a • errUnit0 hd0
    have hcard : (Optimization.topKSupport (Fin d) (d - 1) x).card = d - 1 :=
      Optimization.card_topKSupport_of_le (by simp) x
    have hcard_pos : 0 < (Optimization.topKSupport (Fin d) (d - 1) x).card := by omega
    obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp hcard_pos
    have hmem0 : (⟨0, hd0⟩ : Fin d) ∈ Optimization.topKSupport (Fin d) (d - 1) x := by
      by_contra hnot
      have hne : i₁ ≠ ⟨0, hd0⟩ := fun heq ↦ hnot (heq ▸ hi₁)
      have hle : |x ⟨0, hd0⟩| ≤ |x i₁| :=
        Optimization.abs_le_abs_of_mem_topKSupport hi₁ hnot
      have hx0 : |x ⟨0, hd0⟩| = |a| := by simp [x, errUnit0]
      have hxi : |x i₁| = 0 := by simp [x, errUnit0, hne]
      rw [hx0, hxi] at hle
      exact ha (abs_eq_zero.mp (le_antisymm hle (abs_nonneg a)))
    ext j
    rw [Optimization.topKApply_apply]
    by_cases hj : j = ⟨0, hd0⟩
    · subst hj; simp [hmem0]
    · simp [x, errUnit0, hj]

private def errConstObj {d : ℕ} (hd : 0 < d) : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ :=
  fun k w ↦
    if k = 0 then ‖w - errUnit0 hd‖ ^ 2 / 2
    else ‖w + (2 : ℝ) • errUnit0 hd‖ ^ 2 / 4

private def errConstGrad {d : ℕ} (hd : 0 < d) :
    Fin 2 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  fun k w ↦
    if k = 0 then w - errUnit0 hd
    else (1 / 2 : ℝ) • w + errUnit0 hd

private lemma errConstObj_zero {d : ℕ} (hd : 0 < d) (w : EuclideanSpace ℝ (Fin d)) :
    errConstObj hd 0 w = ‖w - errUnit0 hd‖ ^ 2 / 2 := rfl

private lemma errConstObj_one {d : ℕ} (hd : 0 < d) (w : EuclideanSpace ℝ (Fin d)) :
    errConstObj hd 1 w = ‖w + (2 : ℝ) • errUnit0 hd‖ ^ 2 / 4 := rfl

private lemma errConstGrad_zero {d : ℕ} (hd : 0 < d) (w : EuclideanSpace ℝ (Fin d)) :
    errConstGrad hd 0 w = w - errUnit0 hd := rfl

private lemma errConstGrad_one {d : ℕ} (hd : 0 < d) (w : EuclideanSpace ℝ (Fin d)) :
    errConstGrad hd 1 w = (1 / 2 : ℝ) • w + errUnit0 hd := rfl

private lemma hasLipschitzGrad_shifted_scaled {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (s : E) :
    TauCeti.HasLipschitzGrad 1 (fun x : E ↦ ‖x - s‖ ^ 2 / 2) (fun x : E ↦ x - s) := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hcomp := ((TauCeti.hasLipschitzGrad_half_norm_sq (E := E)).hasFDerivAt (x - s)).comp x
      ((hasFDerivAt_id x).sub_const s)
    rw [Function.comp_def, ContinuousLinearMap.comp_id, id_eq] at hcomp
    exact hcomp
  · rw [sub_sub_sub_cancel_right, one_mul]

private lemma hasLipschitzGrad_errConstObj {d : ℕ} (hd : 0 < d) (k : Fin 2) :
    TauCeti.HasLipschitzGrad 1 (errConstObj hd k) (errConstGrad hd k) := by
  have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  rcases hk with rfl | rfl
  · exact hasLipschitzGrad_shifted_scaled (errUnit0 hd)
  · have hf_eq : errConstObj hd 1 =
        fun w : EuclideanSpace ℝ (Fin d) ↦
          (1 / 2 : ℝ) * (‖w - -((2 : ℝ) • errUnit0 hd)‖ ^ 2 / 2) := by
      ext w; rw [errConstObj_one, sub_neg_eq_add]; ring
    have hg_eq : errConstGrad hd 1 =
        fun w : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) • w + errUnit0 hd := rfl
    rw [hf_eq, hg_eq]
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hbase :=
        (hasLipschitzGrad_shifted_scaled (-((2 : ℝ) • errUnit0 hd))).hasFDerivAt x
      refine (hbase.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
      ext v
      simp only [smul_apply, innerSL_apply_apply, sub_neg_eq_add, smul_eq_mul]
      rw [← real_inner_smul_left]
      congr 1
      rw [smul_add, smul_smul]; norm_num
    · have hsub : ((1 / 2 : ℝ) • x + errUnit0 hd) - ((1 / 2 : ℝ) • y + errUnit0 hd) =
          (1 / 2 : ℝ) • (x - y) := by
        rw [add_sub_add_right_eq_sub, smul_sub]
      rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith [norm_nonneg (x - y)]

private lemma globalObj_errConstObj_eq {d : ℕ} (hd : 0 < d) (w : EuclideanSpace ℝ (Fin d)) :
    globalObj (errConstObj hd) w = (3 / 8 : ℝ) * ‖w‖ ^ 2 + 3 / 4 := by
  rw [globalObj_apply, Fin.sum_univ_two, errConstObj_zero, errConstObj_one,
    norm_sub_sq_real, norm_add_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow, norm_errUnit0_sq hd]
  ring

private lemma globalGrad_errConstGrad_eq {d : ℕ} (hd : 0 < d) (w : EuclideanSpace ℝ (Fin d)) :
    globalGrad (errConstGrad hd) w = (3 / 4 : ℝ) • w := by
  rw [globalGrad_apply, Fin.sum_univ_two, errConstGrad_zero, errConstGrad_one]
  ext i
  change (2 : ℝ)⁻¹ * ((w i - errUnit0 hd i) + ((1 / 2 : ℝ) * w i + errUnit0 hd i)) =
    (3 / 4 : ℝ) * w i
  ring

private lemma bddBelow_errConstObj {d : ℕ} (hd : 0 < d) :
    BddBelow (Set.range (globalObj (errConstObj hd))) := by
  refine ⟨3 / 4, ?_⟩
  rintro _ ⟨w, rfl⟩
  rw [globalObj_errConstObj_eq hd]
  nlinarith [sq_nonneg ‖w‖]

private lemma globalObjInf_errConstObj_eq {d : ℕ} (hd : 0 < d) :
    globalObjInf (errConstObj hd) = 3 / 4 := by
  apply le_antisymm
  · have hle := globalObjInf_le (bddBelow_errConstObj hd) 0
    rwa [globalObj_errConstObj_eq hd, norm_zero, sq, mul_zero, mul_zero, zero_add] at hle
  · rw [globalObjInf_def]
    refine le_csInf ⟨globalObj (errConstObj hd) 0, 0, rfl⟩ ?_
    rintro _ ⟨w, rfl⟩
    rw [globalObj_errConstObj_eq hd]
    nlinarith [sq_nonneg ‖w‖]

private lemma errConstGrad_ne {d : ℕ} (hd : 0 < d) :
    errConstGrad hd 0 ≠ errConstGrad hd 1 := by
  intro heq
  have h0 := congrFun heq 0
  rw [errConstGrad_zero, errConstGrad_one, zero_sub, smul_zero, zero_add] at h0
  have h2 : (2 : ℝ) • errUnit0 hd = 0 := by
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h0
    change -(errUnit0 hd i) = errUnit0 hd i at hi
    change (2 : ℝ) * errUnit0 hd i = 0
    linarith
  exact errUnit0_ne_zero hd ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

private lemma isGradientDissimilar_errConstGrad {d : ℕ} (hd : 0 < d) :
    IsGradientDissimilar (errConstGrad hd) 2 2 := by
  rw [isGradientDissimilar_iff]
  refine ⟨by norm_num, by norm_num, fun w ↦ ?_⟩
  rw [Fin.sum_univ_two, errConstGrad_zero, errConstGrad_one, globalGrad_errConstGrad_eq hd,
    norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4), mul_pow,
    norm_sub_sq_real, norm_add_sq_real, real_inner_smul_left, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow, norm_errUnit0_sq hd]
  have hcs : |⟪w, errUnit0 hd⟫| ≤ ‖w‖ * ‖errUnit0 hd‖ := abs_real_inner_le_norm w (errUnit0 hd)
  have hc1 : ‖errUnit0 hd‖ = 1 := by
    nlinarith [norm_errUnit0_sq hd, norm_nonneg (errUnit0 hd)]
  rw [hc1, mul_one] at hcs
  have hin : -‖w‖ ≤ ⟪w, errUnit0 hd⟫ := neg_le_of_abs_le hcs
  nlinarith [sq_nonneg (‖w‖ - 1)]

private def unitConstFiltration :
    ℕ → Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
  fun _ ↦ { seq := fun _ ↦ inferInstance, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ le_rfl }

private lemma avg_grad_norm_sq_errConst_eq {d : ℕ} (hd : 0 < d)
    {C : ℕ → Fin 2 → Unit → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hC_span : ∀ k : Fin 2, ∀ a : ℝ, C 0 k () (a • errUnit0 hd) = a • errUnit0 hd)
    (α : ℕ → ℝ) (η η₀ : ℝ) :
    (2 : ℝ)⁻¹ * (∑ r ∈ Finset.range 2,
        ∫ ω, ‖globalGrad (errConstGrad hd)
          (sapefModel (errConstGrad hd) 0 C α (fun _ ↦ η₀) η 2 0 r ω)‖ ^ 2
          ∂(Measure.dirac ())) =
      (9 / 512 : ℝ) * η ^ 2 * η₀ ^ 4 := by
  have hp0 : preCompUpdate (errConstGrad hd) 0 (fun _ : Unit ↦ (0 : EuclideanSpace ℝ (Fin d)))
      (fun _ _ ↦ 0) (α 0) η₀ 2 0 () = (η₀ ^ 2 - 2 * η₀) • errUnit0 hd := by
    rw [preCompUpdate_def, smul_zero, zero_add, localAccUpdate_def,
      localIter_succ, localIter_succ, localIter_zero]
    simp only [errConstGrad_zero, Pi.zero_apply, smul_zero, sub_zero, add_zero]
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
    ring
  have hp1 : preCompUpdate (errConstGrad hd) 0 (fun _ : Unit ↦ (0 : EuclideanSpace ℝ (Fin d)))
      (fun _ _ ↦ 0) (α 0) η₀ 2 1 () = (2 * η₀ - η₀ ^ 2 / 2) • errUnit0 hd := by
    rw [preCompUpdate_def, smul_zero, zero_add, localAccUpdate_def,
      localIter_succ, localIter_succ, localIter_zero]
    simp only [errConstGrad_one, Pi.zero_apply, smul_zero, sub_zero, add_zero]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
    ring
  have hw1 : sapefModel (errConstGrad hd) 0 C α (fun _ ↦ η₀) η 2 0 1 () =
      (-(η * η₀ ^ 2 / 4)) • errUnit0 hd := by
    rw [sapefModel_succ, nextGlobalModel_def, serverAggUpdate_def, Fin.sum_univ_two]
    have hm0 : sapefModel (errConstGrad hd) 0 C α (fun _ ↦ η₀) η 2 0 0 = fun _ ↦ 0 :=
      funext fun u ↦ sapefModel_zero _ _ _ _ _ _ _ _ u
    have hr0 : sapefResidual (errConstGrad hd) 0 C α (fun _ ↦ η₀) η 2 0 0 = fun _ _ ↦ 0 :=
      funext fun k ↦ funext fun u ↦ sapefResidual_zero _ _ _ _ _ _ _ _ k u
    have hξ0 : (0 : ℕ → Fin 2 → ℕ → Unit → EuclideanSpace ℝ (Fin d)) 0 = 0 := rfl
    rw [hm0, hr0, hξ0, hp0, hp1, hC_span 0 _, hC_span 1 _]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
    ring
  rw [Finset.sum_range_succ, Finset.sum_range_one, integral_dirac, integral_dirac,
    sapefModel_zero, hw1, globalGrad_errConstGrad_eq hd, globalGrad_errConstGrad_eq hd,
    smul_zero, norm_zero, smul_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    norm_errUnit0_sq hd]
  ring

/-- **Lossless ($\delta = 1$) witness for the displayed constant-stepsize formula**: on
`EuclideanSpace ℝ (Fin 2)` with $K = 2$ clients, $T = 2$ local steps, $R = 2$ rounds, identity
compression ($\delta = 1$), deterministic local updates ($\sigma = 0$), and interior step-ahead
$\alpha_r = 1/2 \in (0, 1)$, all assumptions of the constant-stepsize convergence theorem hold
while `displayedConstRhs` evaluates to $0$ and the average squared global gradient norm is strictly
positive. -/
theorem exists_const_stepsize_lossless_counterexample :
    ∃ (μ : Measure Unit) (_ : IsProbabilityMeasure μ)
      (ℱ : ℕ → Filtration ℕ (inferInstance : MeasurableSpace Unit))
      (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradF : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (ξ : ℕ → Fin 2 → ℕ → Unit → EuclideanSpace ℝ (Fin 2))
      (C : ℕ → Fin 2 → Unit → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (α : ℕ → ℝ) (L σ β ν η η₀ E_max ρ_max : ℝ) (w₀ : EuclideanSpace ℝ (Fin 2)),
      0 < α 0 ∧ α 0 < 1 ∧ gradF 0 ≠ gradF 1 ∧
      0 < L ∧ 0 < η ∧ η ≤ 1 ∧ 0 < η₀ ∧
      η₀ * L * (2 : ℝ) ≤ 1 / 8 ∧ 18 * β ^ 2 * (η₀ * L * (2 : ℝ)) ^ 2 ≤ 1 / 8 ∧
      η ≤ 1 / (256 * β ^ 2 * L * η₀ * (2 : ℝ)) ∧ 0 ≤ E_max ∧
      (∀ r ∈ Finset.range 2, descentResidCoeff L η (α r) η₀ 2 ≤ E_max) ∧ ρ_max < 1 ∧
      (∀ r ∈ Finset.range 2, rhoFactor 1 (α r) (η₀ * L * (2 : ℝ)) ≤ ρ_max) ∧
      constTheta L β 1 η η₀ E_max ρ_max 2 ≤ 1 / 2 ∧ BddBelow (Set.range (globalObj f)) ∧
      (∀ k : Fin 2, TauCeti.HasLipschitzGrad L (f k) (gradF k)) ∧
      (∀ r : ℕ, (ℱ r) 2 ≤ (ℱ (r + 1)) 0) ∧ (∀ r : ℕ, IsLocalStochasticNoise (ℱ r) μ σ (ξ r)) ∧
      IsGradientDissimilar gradF β ν ∧
      (∀ r : ℕ, ∀ k : Fin 2,
        IsRandomContractiveCompressor 1 ((ℱ r) 2) ((ℱ (r + 1)) 0) μ (C r k)) ∧
      displayedConstRhs 2 2 2 (globalObj f w₀ - globalObjInf f) L 1 σ ν η η₀ E_max ρ_max = 0 ∧
      0 < (2 : ℝ)⁻¹ * (∑ r ∈ Finset.range 2,
        ∫ ω, ‖globalGrad gradF (sapefModel gradF ξ C α (fun _ ↦ η₀) η 2 w₀ r ω)‖ ^ 2 ∂μ) := by
  have hd : 0 < 2 := by decide
  let C : ℕ → Fin 2 → Unit → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ _ x ↦ x
  let α : ℕ → ℝ := fun _ ↦ 1 / 2
  let η : ℝ := 1 / 64
  let η₀ : ℝ := 1 / 64
  let E_max : ℝ := descentResidCoeff 1 η (1 / 2) η₀ 2
  have hE0 : 0 ≤ E_max := by dsimp only [E_max]; rw [descentResidCoeff_def]; norm_num [η, η₀]
  have hρ : ∀ r ∈ Finset.range 2, rhoFactor 1 (α r) (η₀ * 1 * (2 : ℝ)) ≤ 0 := fun _ _ ↦ by
    rw [rhoFactor_def]; norm_num
  have hΘ : constTheta 1 2 1 η η₀ E_max 0 2 ≤ 1 / 2 := by
    rw [constTheta_delta_one]; norm_num
  have hC : ∀ r : ℕ, ∀ k : Fin 2,
      IsRandomContractiveCompressor 1
        ((unitConstFiltration r) 2) ((unitConstFiltration (r + 1)) 0)
        (Measure.dirac ()) (C r k) := fun r _ ↦
    (isDetContractiveCompressor_id le_rfl).isRandomContractiveCompressor_of_measurable
      measurable_id le_rfl le_rfl (Measure.dirac ())
  have hfgap : globalObj (errConstObj hd) 0 - globalObjInf (errConstObj hd) = 0 := by
    rw [globalObj_errConstObj_eq hd, globalObjInf_errConstObj_eq hd, norm_zero]
    norm_num
  have hrhs : displayedConstRhs 2 2 2
      (globalObj (errConstObj hd) 0 - globalObjInf (errConstObj hd))
      1 1 0 2 η η₀ E_max 0 = 0 := by
    rw [hfgap, displayedConstRhs_apply]
    norm_num
  have hlhs : (2 : ℝ)⁻¹ * (∑ r ∈ Finset.range 2,
      ∫ ω, ‖globalGrad (errConstGrad hd)
        (sapefModel (errConstGrad hd) 0 C α (fun _ ↦ η₀) η 2 0 r ω)‖ ^ 2
        ∂(Measure.dirac ())) = (9 / 512 : ℝ) * η ^ 2 * η₀ ^ 4 :=
    avg_grad_norm_sq_errConst_eq hd (fun _ _ ↦ rfl) α η η₀
  refine ⟨Measure.dirac (), Measure.dirac.isProbabilityMeasure, unitConstFiltration,
    errConstObj hd, errConstGrad hd, 0, C, α, 1, 0, 2, 2, η, η₀, E_max, 0, 0,
    by norm_num [α], by norm_num [α], errConstGrad_ne hd,
    by norm_num, by norm_num [η], by norm_num [η], by norm_num [η₀],
    by norm_num [η₀], by norm_num [η₀], by norm_num [η, η₀], hE0,
    fun _ _ ↦ le_rfl, zero_lt_one, hρ, hΘ, bddBelow_errConstObj hd,
    hasLipschitzGrad_errConstObj hd, fun _ ↦ le_rfl,
    fun r ↦ isLocalStochasticNoise_zero (unitConstFiltration r) (Measure.dirac ()) le_rfl,
    isGradientDissimilar_errConstGrad hd, hC, hrhs, ?_⟩
  rw [hlhs]
  norm_num [η, η₀]

/-- **Strictly biased ($\delta > 1$) `Optimization.topKApply` witness for the displayed
constant-stepsize formulas**: on `EuclideanSpace ℝ (Fin d)` ($d \ge 2$) with canonical Top-$(d - 1)$
sparsification ($\delta = d / (d - 1) > 1$), $K = 2$ clients, $T = 2$ local steps, $R = 2$ rounds,
interior step-ahead $\alpha_r = 1/2 \in (0, 1)$, and exact suprema $E_{\max} = \mathcal{E}_0$ and
$\rho_{\max} = \rho_0$, all hypotheses of the constant-stepsize theorem hold simultaneously while
both `displayedConstRhs` and `displayedPPConstRhs` (at full participation $m = K = 2$, $p = 1$)
are strictly smaller than the actual average squared global gradient norm. -/
theorem exists_const_stepsize_displayed_bound_counterexample :
    ∃ (d : ℕ) (μ : Measure Unit) (_ : IsProbabilityMeasure μ)
      (ℱ : ℕ → Filtration ℕ (inferInstance : MeasurableSpace Unit))
      (f : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ)
      (gradF : Fin 2 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (ξ : ℕ → Fin 2 → ℕ → Unit → EuclideanSpace ℝ (Fin d))
      (C : ℕ → Fin 2 → Unit → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (α : ℕ → ℝ) (L σ β ν δ η η₀ E_max ρ_max : ℝ) (w₀ : EuclideanSpace ℝ (Fin d)),
      2 ≤ d ∧ δ = (d : ℝ) / ((d - 1 : ℕ) : ℝ) ∧ 1 < δ ∧
      (∀ (r : ℕ) (k : Fin 2) (ω : Unit), C r k ω = Optimization.topKApply (Fin d) (d - 1)) ∧
      0 < α 0 ∧ α 0 < 1 ∧ gradF 0 ≠ gradF 1 ∧
      0 < L ∧ 0 < η ∧ η ≤ 1 ∧ 0 < η₀ ∧
      η₀ * L * (2 : ℝ) ≤ 1 / 8 ∧ 18 * β ^ 2 * (η₀ * L * (2 : ℝ)) ^ 2 ≤ 1 / 8 ∧
      η ≤ 1 / (256 * β ^ 2 * L * η₀ * (2 : ℝ)) ∧ 0 ≤ E_max ∧
      E_max = descentResidCoeff L η (α 0) η₀ 2 ∧
      (∀ r ∈ Finset.range 2, descentResidCoeff L η (α r) η₀ 2 ≤ E_max) ∧
      ρ_max = rhoFactor δ (α 0) (η₀ * L * (2 : ℝ)) ∧ ρ_max < 1 ∧
      (∀ r ∈ Finset.range 2, rhoFactor δ (α r) (η₀ * L * (2 : ℝ)) ≤ ρ_max) ∧
      constTheta L β δ η η₀ E_max ρ_max 2 ≤ 1 / 2 ∧ BddBelow (Set.range (globalObj f)) ∧
      (∀ k : Fin 2, TauCeti.HasLipschitzGrad L (f k) (gradF k)) ∧
      (∀ r : ℕ, (ℱ r) 2 ≤ (ℱ (r + 1)) 0) ∧ (∀ r : ℕ, IsLocalStochasticNoise (ℱ r) μ σ (ξ r)) ∧
      IsGradientDissimilar gradF β ν ∧
      (∀ r : ℕ, ∀ k : Fin 2,
        IsRandomContractiveCompressor δ ((ℱ r) 2) ((ℱ (r + 1)) 0) μ (C r k)) ∧
      displayedConstRhs 2 2 2 (globalObj f w₀ - globalObjInf f) L δ σ ν η η₀ E_max ρ_max <
        (2 : ℝ)⁻¹ * (∑ r ∈ Finset.range 2,
          ∫ ω, ‖globalGrad gradF (sapefModel gradF ξ C α (fun _ ↦ η₀) η 2 w₀ r ω)‖ ^ 2 ∂μ) ∧
      displayedPPConstRhs 2 2 2 (participationRate 2 2) (globalObj f w₀ - globalObjInf f)
          L δ σ ν η η₀ E_max ρ_max <
        (2 : ℝ)⁻¹ * (∑ r ∈ Finset.range 2,
          ∫ ω, ‖globalGrad gradF (sapefModel gradF ξ C α (fun _ ↦ η₀) η 2 w₀ r ω)‖ ^ 2 ∂μ) := by
  let d : ℕ := 2 ^ 60
  have hd2 : 2 ≤ d := by norm_num [d]
  have hd0 : 0 < d := by omega
  let δ : ℝ := (d : ℝ) / ((d - 1 : ℕ) : ℝ)
  have hδ_gt : 1 < δ := by dsimp only [δ, d]; norm_num
  let C : ℕ → Fin 2 → Unit → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun _ _ _ x ↦ Optimization.topKApply (Fin d) (d - 1) x
  let α : ℕ → ℝ := fun _ ↦ 1 / 2
  let η : ℝ := 1 / 64
  let η₀ : ℝ := 1 / 64
  let E_max : ℝ := descentResidCoeff 1 η (1 / 2) η₀ 2
  let ρ_max : ℝ := rhoFactor δ (1 / 2) (η₀ * 1 * (2 : ℝ))
  have hE0 : 0 ≤ E_max := by dsimp only [E_max]; rw [descentResidCoeff_def]; norm_num [η, η₀]
  have hρ_lt : ρ_max < 1 := by
    dsimp only [ρ_max, δ, d, η₀]; rw [rhoFactor_def]; norm_num
  have hΘ : constTheta 1 2 δ η η₀ E_max ρ_max 2 ≤ 1 / 2 := by
    dsimp only [E_max, ρ_max, δ, d, η, η₀]
    rw [constTheta_def, descentResidCoeff_def, rhoFactor_def]
    norm_num
  have hdetC : IsDetContractiveCompressor δ (Optimization.topKApply (Fin d) (d - 1)) :=
    isDetContractiveCompressor_topKApply (d := d) (k := d - 1) (by omega) (by omega)
  have hC : ∀ r : ℕ, ∀ k : Fin 2,
      IsRandomContractiveCompressor δ
        ((unitConstFiltration r) 2) ((unitConstFiltration (r + 1)) 0)
        (Measure.dirac ()) (C r k) := fun r _ ↦
    hdetC.isRandomContractiveCompressor_of_measurable
      (Optimization.measurable_topKApply (Fin d) (d - 1)) le_rfl le_rfl (Measure.dirac ())
  have hfgap : globalObj (errConstObj hd0) 0 - globalObjInf (errConstObj hd0) = 0 := by
    rw [globalObj_errConstObj_eq hd0, globalObjInf_errConstObj_eq hd0, norm_zero]
    norm_num
  have hlhs : (2 : ℝ)⁻¹ * (∑ r ∈ Finset.range 2,
      ∫ ω, ‖globalGrad (errConstGrad hd0)
        (sapefModel (errConstGrad hd0) 0 C α (fun _ ↦ η₀) η 2 0 r ω)‖ ^ 2
        ∂(Measure.dirac ())) = (9 / 512 : ℝ) * η ^ 2 * η₀ ^ 4 :=
    avg_grad_norm_sq_errConst_eq hd0 (fun _ a ↦ topKApply_smul_errUnit0 hd2 a) α η η₀
  refine ⟨d, Measure.dirac (), Measure.dirac.isProbabilityMeasure, unitConstFiltration,
    errConstObj hd0, errConstGrad hd0, 0, C, α, 1, 0, 2, 2, δ, η, η₀, E_max, ρ_max, 0,
    hd2, rfl, hδ_gt, fun _ _ _ ↦ rfl,
    by norm_num [α], by norm_num [α], errConstGrad_ne hd0,
    by norm_num, by norm_num [η], by norm_num [η], by norm_num [η₀],
    by norm_num [η₀], by norm_num [η₀], by norm_num [η, η₀], hE0,
    rfl, fun _ _ ↦ le_rfl, rfl, hρ_lt, fun _ _ ↦ le_rfl, hΘ,
    bddBelow_errConstObj hd0, hasLipschitzGrad_errConstObj hd0, fun _ ↦ le_rfl,
    fun r ↦ isLocalStochasticNoise_zero (unitConstFiltration r) (Measure.dirac ()) le_rfl,
    isGradientDissimilar_errConstGrad hd0, hC, ?_, ?_⟩
  · rw [hfgap, hlhs, displayedConstRhs_apply, displayedConstHetFactor_apply]
    dsimp only [E_max, ρ_max, δ, d, η, η₀]
    rw [descentResidCoeff_def, rhoFactor_def]
    norm_num
  · rw [hfgap, hlhs, participationRate_apply, displayedPPConstRhs_apply,
      displayedConstHetFactor_apply]
    dsimp only [E_max, ρ_max, δ, d, η, η₀]
    rw [descentResidCoeff_def, rhoFactor_def]
    norm_num

end ConstantStepsizeDisplayed

/-! ### Section 2: Partial-Participation Unrescaled Virtual-Iterate Witness -/

section PartialParticipationUnrescaled

private def ppBasis0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
private def ppBasis1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
private def ppOnes : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]

private def ppErrObj (k : Fin 10) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if k.val < 5 then 2 * (w 0) ^ 2 else 2 * (w 1) ^ 2

private def ppErrGrad (k : Fin 10) (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if k.val < 5 then (4 * w 0) • ppBasis0 else (4 * w 1) • ppBasis1

private lemma hasLipschitzGrad_coord_sq (i : Fin 2) (b : EuclideanSpace ℝ (Fin 2))
    (hb_inner : ∀ w : EuclideanSpace ℝ (Fin 2), ⟪b, w⟫ = w i) (hb_norm : ‖b‖ = 1) :
    TauCeti.HasLipschitzGrad 4 (fun w : EuclideanSpace ℝ (Fin 2) ↦ 2 * (w i) ^ 2)
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ (4 * w i) • b) := by
  refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) (innerSL ℝ b) x := by
      simpa [hb_inner] using (innerSL ℝ b).hasFDerivAt (x := x)
    refine ((hlin.pow 2).const_mul (2 : ℝ)).congr_fderiv ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul, real_inner_smul_left,
      Nat.cast_ofNat]
    ring
  · rw [← sub_smul, norm_smul, Real.norm_eq_abs, hb_norm, mul_one,
      show 4 * x i - 4 * y i = 4 * (x i - y i) by ring, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    have hcoord : (x i - y i) ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl <;>
        · change _ ≤ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2
          nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
    have habs : |x i - y i| ≤ ‖x - y‖ := by
      rw [← sq_abs (x i - y i)] at hcoord
      nlinarith [abs_nonneg (x i - y i), norm_nonneg (x - y)]
    linarith

private lemma hasLipschitzGrad_ppErrObj (k : Fin 10) :
    TauCeti.HasLipschitzGrad 4 (ppErrObj k) (ppErrGrad k) := by
  by_cases hk : k.val < 5
  · have hf_eq : ppErrObj k = fun w ↦ 2 * (w 0) ^ 2 := by ext w; simp [ppErrObj, hk]
    have hg_eq : ppErrGrad k = fun w ↦ (4 * w 0) • ppBasis0 := by ext w j; simp [ppErrGrad, hk]
    rw [hf_eq, hg_eq]
    refine hasLipschitzGrad_coord_sq 0 ppBasis0 (fun w ↦ ?_) ?_
    · rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [ppBasis0]
    · have hsq : ‖ppBasis0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [ppBasis0]
      nlinarith [norm_nonneg ppBasis0]
  · have hf_eq : ppErrObj k = fun w ↦ 2 * (w 1) ^ 2 := by ext w; simp [ppErrObj, hk]
    have hg_eq : ppErrGrad k = fun w ↦ (4 * w 1) • ppBasis1 := by ext w j; simp [ppErrGrad, hk]
    rw [hf_eq, hg_eq]
    refine hasLipschitzGrad_coord_sq 1 ppBasis1 (fun w ↦ ?_) ?_
    · rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [ppBasis1]
    · have hsq : ‖ppBasis1‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [ppBasis1]
      nlinarith [norm_nonneg ppBasis1]

private lemma sum_fin10_split {M : Type*} [AddCommMonoid M] (a b : M) :
    (∑ k : Fin 10, if k.val < 5 then a else b) = 5 • a + 5 • b := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  have hc1 : ((Finset.univ : Finset (Fin 10)).filter (fun k : Fin 10 ↦ k.val < 5)).card = 5 := by
    decide
  have hc2 : ((Finset.univ : Finset (Fin 10)).filter (fun k : Fin 10 ↦ ¬k.val < 5)).card = 5 := by
    decide
  rw [hc1, hc2]

private lemma globalObj_ppErrObj_eq (w : EuclideanSpace ℝ (Fin 2)) :
    globalObj ppErrObj w = ‖w‖ ^ 2 := by
  rw [globalObj_apply]
  change (10 : ℝ)⁻¹ * (∑ k : Fin 10, if k.val < 5 then 2 * (w 0) ^ 2 else 2 * (w 1) ^ 2) = ‖w‖ ^ 2
  rw [sum_fin10_split, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    nsmul_eq_mul, nsmul_eq_mul]
  ring

private lemma globalGrad_ppErrGrad_eq (w : EuclideanSpace ℝ (Fin 2)) :
    globalGrad ppErrGrad w = (2 : ℝ) • w := by
  rw [globalGrad_apply]
  change (10 : ℝ)⁻¹ • (∑ k : Fin 10,
    if k.val < 5 then (4 * w 0) • ppBasis0 else (4 * w 1) • ppBasis1) = (2 : ℝ) • w
  rw [sum_fin10_split]
  ext i
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl <;>
    · simp [ppBasis0, ppBasis1]; ring

private lemma bddBelow_ppErrObj : BddBelow (Set.range (globalObj ppErrObj)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨w, rfl⟩
  rw [globalObj_ppErrObj_eq]
  exact sq_nonneg ‖w‖

private lemma isGradientDissimilar_ppErrGrad : IsGradientDissimilar ppErrGrad 2 0 := by
  rw [isGradientDissimilar_iff]
  refine ⟨by norm_num, by norm_num, fun w ↦ ?_⟩
  have hnorm_k : ∀ k : Fin 10,
      ‖ppErrGrad k w‖ ^ 2 = if k.val < 5 then 16 * (w 0) ^ 2 else 16 * (w 1) ^ 2 := fun k ↦ by
    dsimp only [ppErrGrad]
    split_ifs <;>
      · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [ppBasis0, ppBasis1]; ring
  simp_rw [hnorm_k]
  rw [sum_fin10_split, nsmul_eq_mul, nsmul_eq_mul, globalGrad_ppErrGrad_eq,
    norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]

private def rotCompressor (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if u 1 = 0 then (3 / 10 * u 0) • ppBasis0 + (-(7 / 10) * u 0) • ppBasis1
  else if u 0 = 0 then (-(7 / 10) * u 1) • ppBasis0 + (3 / 10 * u 1) • ppBasis1
  else u

private lemma isDetContractiveCompressor_rotCompressor :
    IsDetContractiveCompressor 100 rotCompressor := by
  rw [isDetContractiveCompressor_iff]
  refine ⟨by norm_num, Optimization.isDetContractiveCompressor_iff.mpr fun u ↦ ?_⟩
  dsimp only [rotCompressor]
  split_ifs with h1 h0
  · rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [ppBasis0, ppBasis1, h1]
    nlinarith [sq_nonneg (u 0)]
  · rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [ppBasis0, ppBasis1, h0]
    nlinarith [sq_nonneg (u 1)]
  · rw [sub_self, norm_zero]
    nlinarith [sq_nonneg ‖u‖]

private lemma isRandomContractiveCompressor_rotCompressor {Ω : Type*}
    {m₀ m₁ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (hm₀₁ : m₀ ≤ m₁) (hm₁ : m₁ ≤ mΩ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsRandomContractiveCompressor 100 m₀ m₁ μ (fun _ u ↦ rotCompressor u) := by
  have hc0 : Continuous fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0 := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1 := PiLp.continuous_apply 2 _ 1
  have hs1 : MeasurableSet {u : EuclideanSpace ℝ (Fin 2) | u 1 = 0} :=
    (isClosed_eq hc1 continuous_const).measurableSet
  have hs0 : MeasurableSet {u : EuclideanSpace ℝ (Fin 2) | u 0 = 0} :=
    (isClosed_eq hc0 continuous_const).measurableSet
  have hb1 : Measurable fun u : EuclideanSpace ℝ (Fin 2) ↦
      (3 / 10 * u 0) • ppBasis0 + (-(7 / 10) * u 0) • ppBasis1 :=
    (((continuous_const.mul hc0).smul continuous_const).add
      ((continuous_const.mul hc0).smul continuous_const)).measurable
  have hb2 : Measurable fun u : EuclideanSpace ℝ (Fin 2) ↦
      (-(7 / 10) * u 1) • ppBasis0 + (3 / 10 * u 1) • ppBasis1 :=
    (((continuous_const.mul hc1).smul continuous_const).add
      ((continuous_const.mul hc1).smul continuous_const)).measurable
  have hmeas : Measurable rotCompressor := by
    have heq : rotCompressor = fun u ↦ if u 1 = 0 then
        (3 / 10 * u 0) • ppBasis0 + (-(7 / 10) * u 0) • ppBasis1
      else if u 0 = 0 then
        (-(7 / 10) * u 1) • ppBasis0 + (3 / 10 * u 1) • ppBasis1
      else u := rfl
    rw [heq]
    exact Measurable.ite hs1 hb1 (Measurable.ite hs0 hb2 measurable_id)
  exact isDetContractiveCompressor_rotCompressor.isRandomContractiveCompressor_of_measurable
    hmeas hm₀₁ hm₁ μ

private def ppSampleFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (Unit × UniformClientSubset 10 1)) where
  seq := fun _ ↦ MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Unit)
  mono' := fun _ _ _ ↦ le_rfl
  le' := fun _ ↦ measurable_fst.comap_le

/-- **Partial-participation witness for the unrescaled virtual iterate**: on
`EuclideanSpace ℝ (Fin 2)` with $K = 10$ clients, $m = 1$ active client ($p = 1/10$), $T = 1$ local
step, a Borel-measurable contractive compressor ($\delta = 100 > 1$), zero initial residual
($e_r = 0$), deterministic gradients ($\sigma = 0$), and $\nu = 0$ gradient dissimilarity, all
standing smoothness, noise, dissimilarity, uniform-sampling, and stepsize conditions hold while
$\mathbb{E}[f(x_{r+1})] - \mathbb{E}[f(x_r)] > 0$ along the unrescaled virtual iterate
$x_r = w_r - \eta \tilde{e}_r$, refuting the unrescaled one-round descent inequality for every
$c > 0$ and every $\widehat{\mathcal{E}}_r, \widehat{\mathcal{V}}_r, \widehat{\mathcal{H}}_r \in
\mathbb{R}$. -/
theorem exists_pp_unrescaled_virtualIterate_descent_counterexample :
    ∃ (m_comp m_next : MeasurableSpace (Unit × UniformClientSubset 10 1))
      (μ : Measure (Unit × UniformClientSubset 10 1)) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Unit × UniformClientSubset 10 1)))
      (M : Unit × UniformClientSubset 10 1 → Finset (Fin 10))
      (f : Fin 10 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradF : Fin 10 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (ξ : Fin 10 → ℕ → Unit × UniformClientSubset 10 1 → EuclideanSpace ℝ (Fin 2))
      (C : Fin 10 → Unit × UniformClientSubset 10 1 →
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (w : Unit × UniformClientSubset 10 1 → EuclideanSpace ℝ (Fin 2))
      (e : Fin 10 → Unit × UniformClientSubset 10 1 → EuclideanSpace ℝ (Fin 2))
      (L σ β ν δ α_r η_r η : ℝ),
      1 < δ ∧ 0 < L ∧ 0 < η ∧ η ≤ 1 ∧ 0 < η_r ∧ 0 ≤ α_r ∧ α_r ≤ 1 ∧
      ℱ 1 ≤ m_comp ∧ m_comp ≤ m_next ∧
      m_next ≤ (inferInstance : MeasurableSpace (Unit × UniformClientSubset 10 1)) ∧
      (∀ k : Fin 10, TauCeti.HasLipschitzGrad L (f k) (gradF k)) ∧
      BddBelow (Set.range (globalObj f)) ∧
      IsLocalStochasticNoise ℱ μ σ ξ ∧
      IsGradientDissimilar gradF β ν ∧
      (∀ k : Fin 10, IsRandomContractiveCompressor δ (ℱ 1) m_comp μ (C k)) ∧
      IsUniformClientSample 1 m_comp m_next μ M ∧
      StronglyMeasurable[ℱ 0] w ∧ MemLp w 2 μ ∧
      (∀ k : Fin 10, StronglyMeasurable[ℱ 0] (e k)) ∧ (∀ k : Fin 10, MemLp (e k) 2 μ) ∧
      η_r ^ 2 * L ^ 2 * β ^ 2 * (6 * (1 : ℝ) ^ 2 + 12 * (1 : ℝ) ^ 3) ≤ (1 : ℝ) / 8 ∧
      18 * β ^ 2 * (η_r * L * (1 : ℝ)) ^ 2 ≤ 1 / 8 ∧
      η_r * L * (1 : ℝ) ≤ 1 / 8 ∧
      η ≤ 1 / (256 * β ^ 2 * L * η_r * (1 : ℝ)) ∧
      0 < (∫ ω, ‖globalGrad gradF (w ω)‖ ^ 2 ∂μ) ∧
      0 < (∫ ω, globalObj f
            (virtualIterate (ppNextGlobalModel M gradF ξ w e α_r η_r 1 C η)
              (ppNextResidual M gradF ξ w e α_r η_r 1 C) η ω) ∂μ) -
          (∫ ω, globalObj f (virtualIterate w e η ω) ∂μ) ∧
      (∀ c : ℝ, 0 < c → ∀ E_hat V_hat H_hat : ℝ,
        ¬ ((∫ ω, globalObj f
              (virtualIterate (ppNextGlobalModel M gradF ξ w e α_r η_r 1 C η)
                (ppNextResidual M gradF ξ w e α_r η_r 1 C) η ω) ∂μ) -
            (∫ ω, globalObj f (virtualIterate w e η ω) ∂μ) ≤
          -c * participationRate 10 1 * η * η_r * (1 : ℝ) *
              (∫ ω, ‖globalGrad gradF (w ω)‖ ^ 2 ∂μ) +
            E_hat * (∫ ω, avgResidualEnergy e ω ∂μ) +
            V_hat * σ ^ 2 + H_hat * ν ^ 2)) := by
  let Ω := Unit × UniformClientSubset 10 1
  let m_comp : MeasurableSpace Ω :=
    MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Unit)
  let m_next : MeasurableSpace Ω := Prod.instMeasurableSpace
  let μ : Measure Ω := uniformSampleProductMeasure (K := 10) 1 (Measure.dirac ())
  let hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformSampleProductMeasure (by decide : 1 ≤ 10) (Measure.dirac ())
  let M : Ω → Finset (Fin 10) := fun q ↦ q.2.1
  let C : Fin 10 → Ω → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ u ↦ rotCompressor u
  let w : Ω → EuclideanSpace ℝ (Fin 2) := fun _ ↦ ppOnes
  let e : Fin 10 → Ω → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
  let η_r : ℝ := 1 / 100
  let η : ℝ := 1 / 64
  have hm_comp_next : m_comp ≤ m_next := measurable_fst.comap_le
  have hC : ∀ k : Fin 10,
      IsRandomContractiveCompressor 100 (ppSampleFiltration 1) m_comp μ (C k) :=
    fun _ ↦ isRandomContractiveCompressor_rotCompressor le_rfl hm_comp_next μ
  have hM : IsUniformClientSample 1 m_comp m_next μ M :=
    isUniformClientSample_uniformSampleProductMeasure (by decide) (by decide) (Measure.dirac ())
  have hξ : IsLocalStochasticNoise ppSampleFiltration μ 0
      (0 : Fin 10 → ℕ → Ω → EuclideanSpace ℝ (Fin 2)) :=
    isLocalStochasticNoise_zero ppSampleFiltration μ le_rfl
  let x₀ : Ω → EuclideanSpace ℝ (Fin 2) := virtualIterate w e η
  let x₁ : Ω → EuclideanSpace ℝ (Fin 2) :=
    virtualIterate (ppNextGlobalModel M ppErrGrad 0 w e 0 η_r 1 C η)
      (ppNextResidual M ppErrGrad 0 w e 0 η_r 1 C) η
  have hinner_acc : ∀ (k : Fin 10) (ω : Ω),
      ⟪ppOnes, localAccUpdate ppErrGrad 0 w e 0 η_r 1 k ω⟫ = 4 * η_r := fun k ω ↦ by
    rw [localAccUpdate_def, localIter_succ, localIter_zero]
    dsimp only [w, e, ppErrGrad]
    simp only [zero_smul, sub_zero, Pi.zero_apply, add_zero, sub_sub_cancel]
    split_ifs <;>
      · rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp [ppOnes, ppBasis0, ppBasis1]; ring
  have hinner_comp : ∀ (k : Fin 10) (ω : Ω),
      ⟪ppOnes, rotCompressor (preCompUpdate ppErrGrad 0 w e 0 η_r 1 k ω)⟫ = -(8 / 5) * η_r :=
    fun k ω ↦ by
      rw [preCompUpdate_def, localAccUpdate_def, localIter_succ, localIter_zero]
      dsimp only [w, e, ppErrGrad]
      simp only [sub_zero, one_smul, zero_smul, zero_add, Pi.zero_apply, add_zero, sub_sub_cancel]
      by_cases hk : k.val < 5
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
        dsimp only [rotCompressor]
        have h1 : (η_r • (4 * ppOnes 0) • ppBasis0) 1 = 0 := by simp [ppBasis0]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), PiLp.inner_apply, Fin.sum_univ_two]
        simp [ppOnes, ppBasis0, ppBasis1]; ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
        dsimp only [rotCompressor]
        have h1 : (η_r • (4 * ppOnes 1) • ppBasis1) 1 ≠ 0 := by
          simp [ppOnes, ppBasis1, η_r]
        have h0 : (η_r • (4 * ppOnes 1) • ppBasis1) 0 = 0 := by simp [ppBasis1]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_left_iff.mpr (fun h ↦ absurd h0 h),
          PiLp.inner_apply, Fin.sum_univ_two]
        simp [ppOnes, ppBasis0, ppBasis1]; ring
  have hpt_inc : ∀ ω : Ω,
      (13 / 40000 : ℝ) ≤ globalObj ppErrObj (x₁ ω) - globalObj ppErrObj (x₀ ω) := fun ω ↦ by
    have hcard : (M ω).card = 1 := (isUniformClientSample_iff.mp hM).2.2.1 ω
    have hx₀_eq : x₀ ω = ppOnes := by
      dsimp only [x₀, w, e]
      rw [virtualIterate_def, avgResidual_def, Finset.sum_const_zero, smul_zero, smul_zero,
        sub_zero]
    have hdiff := virtualIterate_ppNextGlobalModel_sub_eq ppErrGrad 0 w e 0 η_r 1 C
      (by decide : 1 ≤ 1) (by decide : 1 ≤ 10) η hcard
    change x₁ ω - x₀ ω = _ at hdiff
    have hact_in : ⟪ppOnes, ppActiveAvgUpdate M ppErrGrad 0 w e 0 η_r 1 ω⟫ = 4 * η_r := by
      rw [ppActiveAvgUpdate_apply, hcard, real_inner_smul_right, inner_sum]
      simp_rw [hinner_acc]
      rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
    have hagg_in :
        ⟪ppOnes, ppServerAggUpdate M ppErrGrad 0 w e 0 η_r 1 C ω⟫ = -(8 / 5) * η_r := by
      rw [ppServerAggUpdate_apply, hcard, real_inner_smul_right, inner_sum]
      dsimp only [C]
      simp_rw [hinner_comp]
      rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
    have hinner_d : ⟪ppOnes, x₁ ω - x₀ ω⟫ = (26 / 25) * η * η_r := by
      rw [hdiff, zero_smul, zero_sub, real_inner_smul_right, inner_sub_right,
        real_inner_smul_right, inner_neg_right, real_inner_smul_right,
        hact_in, hagg_in, participationRate_apply]
      ring
    have hquad : globalObj ppErrObj (x₁ ω) - globalObj ppErrObj (x₀ ω) =
        2 * ⟪ppOnes, x₁ ω - x₀ ω⟫ + ‖x₁ ω - x₀ ω‖ ^ 2 := by
      rw [globalObj_ppErrObj_eq, globalObj_ppErrObj_eq,
        show x₁ ω = x₀ ω + (x₁ ω - x₀ ω) by abel, norm_add_sq_real, hx₀_eq,
        add_sub_cancel_left]
      ring
    rw [hquad, hinner_d]
    have hsq0 : 0 ≤ ‖x₁ ω - x₀ ω‖ ^ 2 := sq_nonneg _
    dsimp only [η, η_r]
    linarith
  have hint_inc : (13 / 40000 : ℝ) ≤
      (∫ ω, globalObj ppErrObj (x₁ ω) ∂μ) - (∫ ω, globalObj ppErrObj (x₀ ω) ∂μ) := by
    have hint1 : Integrable (fun ω ↦ globalObj ppErrObj (x₁ ω)) μ := Integrable.of_finite
    have hint0 : Integrable (fun ω ↦ globalObj ppErrObj (x₀ ω)) μ := Integrable.of_finite
    rw [← integral_sub hint1 hint0]
    calc
      (13 / 40000 : ℝ) = ∫ _ω, (13 / 40000 : ℝ) ∂μ := by simp [integral_const]
      _ ≤ ∫ ω, (globalObj ppErrObj (x₁ ω) - globalObj ppErrObj (x₀ ω)) ∂μ :=
        integral_mono (integrable_const _) (hint1.sub hint0) hpt_inc
  have hgrad_int : ∫ ω, ‖globalGrad ppErrGrad (w ω)‖ ^ 2 ∂μ = 8 := by
    have hconst : (fun ω : Ω ↦ ‖globalGrad ppErrGrad (w ω)‖ ^ 2) = fun _ ↦ (8 : ℝ) := by
      ext ω
      dsimp only [w]
      rw [globalGrad_ppErrGrad_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [ppOnes]; norm_num
    rw [hconst, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have he_int : ∫ ω, avgResidualEnergy e ω ∂μ = 0 := by
    have hz : avgResidualEnergy e = fun _ ↦ (0 : ℝ) := by
      ext ω; rw [avgResidualEnergy_def]; simp [e]
    rw [hz, integral_zero]
  refine ⟨m_comp, m_next, μ, hprob, ppSampleFiltration, M, ppErrObj, ppErrGrad, 0, C, w, e,
    4, 0, 2, 0, 100, 0, η_r, η,
    by norm_num, by norm_num, by norm_num [η], by norm_num [η], by norm_num [η_r],
    le_rfl, zero_le_one, le_rfl, hm_comp_next, le_rfl,
    hasLipschitzGrad_ppErrObj, bddBelow_ppErrObj, hξ, isGradientDissimilar_ppErrGrad,
    hC, hM, stronglyMeasurable_const, memLp_const ppOnes,
    fun _ ↦ stronglyMeasurable_const, fun _ ↦ memLp_const 0,
    by norm_num [η_r], by norm_num [η_r], by norm_num [η_r], by norm_num [η, η_r],
    by rw [hgrad_int]; norm_num,
    by linarith, ?_⟩
  intro c hc E_hat V_hat H_hat hle
  rw [hgrad_int, he_int, participationRate_apply] at hle
  have hneg : -c * ((1 : ℝ) / 10) * η * η_r * 1 * 8 + E_hat * 0 + V_hat * 0 ^ 2 + H_hat * 0 ^ 2 <
      0 := by
    have : 0 < c * η * η_r := mul_pos (mul_pos hc (by norm_num [η])) (by norm_num [η_r])
    linarith
  linarith

end PartialParticipationUnrescaled

end Papers.arxiv_2601_20738
end
