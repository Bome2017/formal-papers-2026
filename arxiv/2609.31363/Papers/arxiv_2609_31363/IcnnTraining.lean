module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Abdollahpoorrostam, Ehsan
   Sharifian, Buse Şen, Marco Cuturi, Daniel Kuhn, "Brenier Meets Adversarial Training: Optimal
   Transport Geometry for Robust Learning", arXiv:2609.31363 (v1),
   https://arxiv.org/abs/2609.31363v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2609_31363.DroFoundations
public import TauCeti.Probability.Distributions.LogNormal.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# ICNN Initialization and Adaptive Barzilai–Borwein + Armijo Inner Optimization

Formalization of Appendix D of
*Brenier Meets Adversarial Training: Optimal Transport Geometry for Robust Learning*
(`arXiv:2609.31363v1`, CC BY 4.0), built on `Mathlib`, `TauCeti`, `PaperLib`, and
`DroFoundations` under standard Lean axioms.

## Main declarations and source correspondence

- Appendix D.1: `principledDenom`, `principledMean`, `principledVar`,
  `principledBiasOffset`, `logNormalInitMu`, `logNormalInitVar`, `logNormalInitVar_pos`,
  `exp_logNormalInit_mean`, `exp_logNormalInit_var`, `integral_id_principledLogNormal`,
  `variance_id_principledLogNormal`, `expLayerBiasAbsorb_eq`, `expReadoutBiasAbsorb_eq`.
- Appendix D.2: `bbStepSize`,
  `bbStepSize_pos`, `bbStepSize_least_squares_optimality`, `clampInterval`, `bbArmijoProposal`,
  `bbArmijoProposal_mem_Icc`, `armijoBacktrack`, `armijoBacktrack_pos`, `armijoBacktrack_spec`,
  `armijo_condition_of_hasLipschitzGrad`, `armijoBacktrack_sufficient_ascent_of_hasLipschitzGrad`,
  `bbArmijoStep`, `bbArmijoPairIter`, `bbArmijoIter`, `bbArmijoIter_sufficient_ascent`,
  `bbArmijoIter_monotone`, `batchDroObjective`.
- Non-vacuity witness: `icnnTraining_nonvacuity_witness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2609_31363

/-! ### 1. Appendix D.1: Principled LogNormal Moment-Matching and Bias Absorption -/

section PrincipledInit

/-- Denominator `6(π - 1) + (n_in - 1)(3√3 + 2π - 6)` in `\label{eq:principled-moments}` and
`\label{eq:mu-b}`. -/
def principledDenom (n_in : ℕ) : ℝ :=
  6 * (Real.pi - 1) + ((n_in : ℝ) - 1) * (3 * Real.sqrt 3 + 2 * Real.pi - 6)

/-- Definitional formula for `principledDenom`. -/
theorem principledDenom_def (n_in : ℕ) :
    principledDenom n_in =
      6 * (Real.pi - 1) + ((n_in : ℝ) - 1) * (3 * Real.sqrt 3 + 2 * Real.pi - 6) :=
  rfl

/-- Target weight mean `μ_w`. -/
def principledMean (n_in : ℕ) : ℝ :=
  Real.sqrt (6 * Real.pi / ((n_in : ℝ) * principledDenom n_in))

/-- Definitional formula for `principledMean`. -/
theorem principledMean_def (n_in : ℕ) :
    principledMean n_in = Real.sqrt (6 * Real.pi / ((n_in : ℝ) * principledDenom n_in)) :=
  rfl

/-- Target weight variance `σ_w² = 1 / n_in`. -/
def principledVar (n_in : ℕ) : ℝ := (n_in : ℝ)⁻¹

/-- Definitional formula for `principledVar`. -/
theorem principledVar_def (n_in : ℕ) : principledVar n_in = (n_in : ℝ)⁻¹ := rfl

/-- Explicit bias-offset scale `μ_b`. -/
def principledBiasOffset (n_in : ℕ) : ℝ :=
  Real.sqrt (3 * (n_in : ℝ) / principledDenom n_in)

/-- Definitional formula for `principledBiasOffset`. -/
theorem principledBiasOffset_def (n_in : ℕ) :
    principledBiasOffset n_in = Real.sqrt (3 * (n_in : ℝ) / principledDenom n_in) :=
  rfl

/-- Positivity of `principledDenom n_in` whenever `1 ≤ n_in`. -/
theorem principledDenom_pos {n_in : ℕ} (hn : 1 ≤ n_in) : 0 < principledDenom n_in := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hsq3 : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hn1 : (0 : ℝ) ≤ (n_in : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hn)
  have hcoeff : 0 < 3 * Real.sqrt 3 + 2 * Real.pi - 6 := by linarith
  have hlead : 0 < 6 * (Real.pi - 1) := by linarith
  rw [principledDenom_def]
  nlinarith

/-- Positivity of `principledMean n_in` whenever `1 ≤ n_in`. -/
theorem principledMean_pos {n_in : ℕ} (hn : 1 ≤ n_in) : 0 < principledMean n_in := by
  have hn_pos : (0 : ℝ) < n_in := Nat.cast_pos.2 hn
  have hd_pos : 0 < principledDenom n_in := principledDenom_pos hn
  have hpi : 0 < Real.pi := Real.pi_pos
  exact Real.sqrt_pos.2 (div_pos (by positivity) (mul_pos hn_pos hd_pos))

/-- Positivity of `principledVar n_in` whenever `1 ≤ n_in`. -/
theorem principledVar_pos {n_in : ℕ} (hn : 1 ≤ n_in) : 0 < principledVar n_in :=
  inv_pos.2 (Nat.cast_pos.2 hn)

/-- Positivity of `principledBiasOffset n_in` whenever `1 ≤ n_in`. -/
theorem principledBiasOffset_pos {n_in : ℕ} (hn : 1 ≤ n_in) : 0 < principledBiasOffset n_in := by
  have hn_pos : (0 : ℝ) < n_in := Nat.cast_pos.2 hn
  have hd_pos : 0 < principledDenom n_in := principledDenom_pos hn
  exact Real.sqrt_pos.2 (div_pos (by positivity) hd_pos)

/-- Pre-exponential Gaussian mean `μ` matching target LogNormal moments `(μ_w, σ_w²)`. -/
def logNormalInitMu (μ_w σ_w_sq : ℝ) : ℝ :=
  Real.log (μ_w ^ 2) - (1 / 2 : ℝ) * Real.log (σ_w_sq + μ_w ^ 2)

/-- Definitional formula for `logNormalInitMu`. -/
theorem logNormalInitMu_def (μ_w σ_w_sq : ℝ) :
    logNormalInitMu μ_w σ_w_sq =
      Real.log (μ_w ^ 2) - (1 / 2 : ℝ) * Real.log (σ_w_sq + μ_w ^ 2) :=
  rfl

/-- Pre-exponential Gaussian variance `σ²` matching target LogNormal moments `(μ_w, σ_w²)`. -/
def logNormalInitVar (μ_w σ_w_sq : ℝ) : ℝ :=
  Real.log (σ_w_sq + μ_w ^ 2) - Real.log (μ_w ^ 2)

/-- Definitional formula for `logNormalInitVar`. -/
theorem logNormalInitVar_def (μ_w σ_w_sq : ℝ) :
    logNormalInitVar μ_w σ_w_sq = Real.log (σ_w_sq + μ_w ^ 2) - Real.log (μ_w ^ 2) :=
  rfl

/-- Strictly positive LogNormal variance parameter `σ² > 0` for `μ_w > 0`, `σ_w² > 0`. -/
theorem logNormalInitVar_pos {μ_w σ_w_sq : ℝ} (hμ : 0 < μ_w) (hσ : 0 < σ_w_sq) :
    0 < logNormalInitVar μ_w σ_w_sq :=
  sub_pos.2 (Real.log_lt_log (sq_pos_of_pos hμ) (by linarith))

/-- Moment-matching mean identity `exp(μ + σ²/2) = μ_w`. -/
theorem exp_logNormalInit_mean {μ_w σ_w_sq : ℝ} (hμ : 0 < μ_w) (_hσ : 0 < σ_w_sq) :
    Real.exp (logNormalInitMu μ_w σ_w_sq + logNormalInitVar μ_w σ_w_sq / 2) = μ_w := by
  have harg : logNormalInitMu μ_w σ_w_sq + logNormalInitVar μ_w σ_w_sq / 2 = Real.log μ_w := by
    rw [logNormalInitMu_def, logNormalInitVar_def, sq, Real.log_mul hμ.ne' hμ.ne']
    ring
  rw [harg, Real.exp_log hμ]

/-- Moment-matching variance identity `(exp σ² - 1) * exp(2μ + σ²) = σ_w²`. -/
theorem exp_logNormalInit_var {μ_w σ_w_sq : ℝ} (hμ : 0 < μ_w) (hσ : 0 < σ_w_sq) :
    (Real.exp (logNormalInitVar μ_w σ_w_sq) - 1) *
        Real.exp (2 * logNormalInitMu μ_w σ_w_sq + logNormalInitVar μ_w σ_w_sq) =
      σ_w_sq := by
  have hμ2 : 0 < μ_w ^ 2 := sq_pos_of_pos hμ
  have hsum : 0 < σ_w_sq + μ_w ^ 2 := add_pos hσ hμ2
  have hexp_v : Real.exp (logNormalInitVar μ_w σ_w_sq) = (σ_w_sq + μ_w ^ 2) / μ_w ^ 2 := by
    rw [logNormalInitVar_def, Real.exp_sub, Real.exp_log hsum, Real.exp_log hμ2]
  have h2m : 2 * logNormalInitMu μ_w σ_w_sq + logNormalInitVar μ_w σ_w_sq =
      Real.log (μ_w ^ 2) := by
    rw [logNormalInitMu_def, logNormalInitVar_def]
    ring
  rw [hexp_v, h2m, Real.exp_log hμ2]
  field_simp [hμ2.ne']
  ring

/-- `TauCeti.Probability.logNormalMeasure` matches any target mean `μ_w > 0`. -/
theorem integral_id_logNormalInit {μ_w σ_w_sq : ℝ} (hμ : 0 < μ_w) (hσ : 0 < σ_w_sq) :
    ∫ x, x ∂TauCeti.Probability.logNormalMeasure (logNormalInitMu μ_w σ_w_sq)
        (logNormalInitVar μ_w σ_w_sq).toNNReal =
      μ_w := by
  rw [TauCeti.Probability.integral_id_logNormalMeasure,
    Real.coe_toNNReal _ (logNormalInitVar_pos hμ hσ).le]
  exact exp_logNormalInit_mean hμ hσ

/-- `TauCeti.Probability.logNormalMeasure` matches any target variance `σ_w² > 0`. -/
theorem variance_id_logNormalInit {μ_w σ_w_sq : ℝ} (hμ : 0 < μ_w) (hσ : 0 < σ_w_sq) :
    Var[id; TauCeti.Probability.logNormalMeasure (logNormalInitMu μ_w σ_w_sq)
        (logNormalInitVar μ_w σ_w_sq).toNNReal] =
      σ_w_sq := by
  rw [TauCeti.Probability.variance_id_logNormalMeasure,
    Real.coe_toNNReal _ (logNormalInitVar_pos hμ hσ).le]
  exact exp_logNormalInit_var hμ hσ

/-- Principled initialization `logNormalMeasure` attains target mean `principledMean n_in`. -/
theorem integral_id_principledLogNormal {n_in : ℕ} (hn : 1 ≤ n_in) :
    ∫ x, x ∂TauCeti.Probability.logNormalMeasure
        (logNormalInitMu (principledMean n_in) (principledVar n_in))
        (logNormalInitVar (principledMean n_in) (principledVar n_in)).toNNReal =
      principledMean n_in :=
  integral_id_logNormalInit (principledMean_pos hn) (principledVar_pos hn)

/-- Principled initialization `logNormalMeasure` attains target variance `principledVar n_in`. -/
theorem variance_id_principledLogNormal {n_in : ℕ} (hn : 1 ≤ n_in) :
    Var[id; TauCeti.Probability.logNormalMeasure
        (logNormalInitMu (principledMean n_in) (principledVar n_in))
        (logNormalInitVar (principledMean n_in) (principledVar n_in)).toNNReal] =
      principledVar n_in :=
  variance_id_logNormalInit (principledMean_pos hn) (principledVar_pos hn)

/-- Algebraic equivalence (`main.tex` L1825–1830): subtracting a constant shift `b_shift` from
an exp-reparameterized hidden layer yields the exact same activation as absorbing `b_shift` into
the passthrough bias `b - b_shift`. -/
theorem expLayerBiasAbsorb_eq {q_out q_in m : ℕ} (σ : ℝ → ℝ)
    (W_y : Matrix (Fin q_out) (Fin q_in) ℝ) (W_z : Matrix (Fin q_out) (Fin m) ℝ)
    (b b_shift : Fin q_out → ℝ) (y : Fin q_in → ℝ) (z : Fin m → ℝ) (i : Fin q_out) :
    σ (((∑ j : Fin q_in, Real.exp (W_y i j) * y j) - b_shift i) +
        (∑ j : Fin m, W_z i j * z j) + b i) =
      σ ((∑ j : Fin q_in, Real.exp (W_y i j) * y j) +
        (∑ j : Fin m, W_z i j * z j) + (b i - b_shift i)) := by
  congr 1; ring

/-- Readout bias-absorption equivalence (`main.tex` L1825–1830): subtracting `b_L_shift` from the
exp-reparameterized readout equals absorbing it into the scalar bias `b_L - b_L_shift`. -/
theorem expReadoutBiasAbsorb_eq {q_in : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w_L_y : Fin q_in → ℝ) (w_L_z : E) (b_L b_L_shift : ℝ)
    (y : Fin q_in → ℝ) (z : E) :
    ((∑ j : Fin q_in, Real.exp (w_L_y j) * y j) - b_L_shift) + ⟪w_L_z, z⟫ + b_L =
      (∑ j : Fin q_in, Real.exp (w_L_y j) * y j) + ⟪w_L_z, z⟫ + (b_L - b_L_shift) := by
  ring

end PrincipledInit

/-! ### 2. Appendix D.2: Barzilai–Borwein + Armijo Backtracking Step Size -/

section AdaptiveInnerStepsize

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Barzilai–Borwein inverse-curvature step size `η_BB = ‖s‖² / ⟪s, y⟫`. -/
def bbStepSize (s y : E) : ℝ := ‖s‖ ^ 2 / ⟪s, y⟫

/-- Definitional formula for `bbStepSize`. -/
theorem bbStepSize_def (s y : E) : bbStepSize s y = ‖s‖ ^ 2 / ⟪s, y⟫ := rfl

/-- Positivity of `bbStepSize s y` when `s ≠ 0` and `0 < ⟪s, y⟫`. -/
theorem bbStepSize_pos {s y : E} (hs : s ≠ 0) (hsy : 0 < ⟪s, y⟫) :
    0 < bbStepSize s y :=
  div_pos (sq_pos_of_pos (norm_pos_iff.2 hs)) hsy

/-- Exact quadratic decomposition of the secant residual `‖α • s - y‖²`. -/
theorem bbStepSize_least_squares_eq {s y : E} (hs : s ≠ 0) (α : ℝ) :
    ‖α • s - y‖ ^ 2 =
      ‖(bbStepSize s y)⁻¹ • s - y‖ ^ 2 + (α - (bbStepSize s y)⁻¹) ^ 2 * ‖s‖ ^ 2 := by
  have hsn : ‖s‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hs)
  set α_star : ℝ := (bbStepSize s y)⁻¹
  have hα : α_star = ⟪s, y⟫ / ‖s‖ ^ 2 := by
    simp only [α_star, bbStepSize, inv_div]
  have hinner : ⟪s, y⟫ = α_star * ‖s‖ ^ 2 := by
    rw [hα, div_mul_cancel₀ _ hsn]
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left,
    real_inner_smul_left, hinner]
  ring

/-- Least-squares optimality of `bbStepSize s y` (`main.tex` L1865–1868): among all `η > 0`,
`η_BB` uniquely minimizes `‖η⁻¹ • s - y‖²`. -/
theorem bbStepSize_least_squares_optimality {s y : E} (hs : s ≠ 0) (hsy : 0 < ⟪s, y⟫)
    {η : ℝ} (hη : 0 < η) :
    ‖(bbStepSize s y)⁻¹ • s - y‖ ^ 2 ≤ ‖η⁻¹ • s - y‖ ^ 2 ∧
      (‖η⁻¹ • s - y‖ ^ 2 = ‖(bbStepSize s y)⁻¹ • s - y‖ ^ 2 ↔ η = bbStepSize s y) := by
  have hsn_pos : 0 < ‖s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hs)
  have heq := bbStepSize_least_squares_eq (y := y) hs η⁻¹
  refine ⟨by linarith [mul_nonneg (sq_nonneg (η⁻¹ - (bbStepSize s y)⁻¹)) hsn_pos.le], ?_⟩
  rw [heq, add_eq_left, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl (by rw [h])⟩
  have heq_inv : η⁻¹ = (bbStepSize s y)⁻¹ := h.resolve_right hsn_pos.ne'
  have hbb_ne : bbStepSize s y ≠ 0 := (bbStepSize_pos hs hsy).ne'
  have hmul : η * bbStepSize s y * η⁻¹ = η * bbStepSize s y * (bbStepSize s y)⁻¹ :=
    congrArg (η * bbStepSize s y * ·) heq_inv
  rw [mul_right_comm, mul_inv_cancel₀ hη.ne', one_mul, mul_assoc, mul_inv_cancel₀ hbb_ne,
    mul_one] at hmul
  exact hmul.symm

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Clamping projection `Proj_{[η_min, η_max]}(η) = max η_min (min η η_max)`. -/
def clampInterval (η_min η_max η : ℝ) : ℝ := max η_min (min η η_max)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- `clampInterval η_min η_max η` lies in `Set.Icc η_min η_max` when `η_min ≤ η_max`. -/
theorem mem_Icc_clampInterval {η_min η_max : ℝ} (hle : η_min ≤ η_max) (η : ℝ) :
    clampInterval η_min η_max η ∈ Set.Icc η_min η_max :=
  ⟨le_max_left _ _, max_le hle (min_le_right _ _)⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- On `Set.Icc η_min η_max`, `clampInterval` is the identity. -/
theorem clampInterval_eq_self {η_min η_max η : ℝ} (hη : η ∈ Set.Icc η_min η_max) :
    clampInterval η_min η_max η = η := by
  rw [clampInterval, min_eq_left hη.2, max_eq_right hη.1]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- `clampInterval η_min η_max η` is the metric projection of `η` onto `[η_min, η_max]`. -/
theorem clampInterval_isClosest {η_min η_max : ℝ} (hle : η_min ≤ η_max) (η x : ℝ)
    (hx : x ∈ Set.Icc η_min η_max) :
    |clampInterval η_min η_max η - η| ≤ |x - η| := by
  rw [clampInterval]
  rcases le_total η η_min with h1 | h1
  · rw [min_eq_left (h1.trans hle), max_eq_left h1, abs_of_nonneg (sub_nonneg.2 h1),
      abs_of_nonneg (sub_nonneg.2 (h1.trans hx.1))]
    linarith [hx.1]
  · rcases le_total η η_max with h2 | h2
    · rw [min_eq_left h2, max_eq_right h1, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [min_eq_right h2, max_eq_right hle, abs_of_nonpos (sub_nonpos.2 h2),
        abs_of_nonpos (sub_nonpos.2 (hx.2.trans h2))]
      linarith [hx.2]

/-- Initial step-size proposal `η_k` before Armijo backtracking. -/
def bbArmijoProposal (η_min η_max η₀ : ℝ) (s y : E) : ℝ :=
  if 0 < ⟪s, y⟫ then clampInterval η_min η_max (bbStepSize s y) else η₀

/-- Whenever `η₀ ∈ [η_min, η_max]`, `bbArmijoProposal` lies in `[η_min, η_max]`. -/
theorem bbArmijoProposal_mem_Icc {η_min η_max η₀ : ℝ} (hη₀ : η₀ ∈ Set.Icc η_min η_max)
    (s y : E) :
    bbArmijoProposal η_min η_max η₀ s y ∈ Set.Icc η_min η_max := by
  rw [bbArmijoProposal]
  split_ifs
  · exact mem_Icc_clampInterval (hη₀.1.trans hη₀.2) _
  · exact hη₀

/-- Armijo backtracking line-search loop: shrinks `η` by
`τ` up to `J` times while `f_obj (z + η • g) - f_obj z < c * η * ‖g‖²`. -/
def armijoBacktrack (f_obj : E → ℝ) (c τ : ℝ) (z g : E) : ℕ → ℝ → ℝ
  | 0, η => η
  | j + 1, η =>
      if f_obj (z + η • g) - f_obj z < c * η * ‖g‖ ^ 2 then
        armijoBacktrack f_obj c τ z g j (τ * η)
      else
        η

/-- Positivity of the step size returned by `armijoBacktrack`. -/
theorem armijoBacktrack_pos (f_obj : E → ℝ) (c : ℝ) {τ : ℝ} (hτ : 0 < τ) (z g : E)
    (J : ℕ) {η : ℝ} (hη : 0 < η) :
    0 < armijoBacktrack f_obj c τ z g J η := by
  induction J generalizing η with
  | zero => exact hη
  | succ j ih =>
      dsimp only [armijoBacktrack]
      split_ifs
      · exact ih (mul_pos hτ hη)
      · exact hη

/-- Upper bound `armijoBacktrack ... J η ≤ η` when `0 < τ ≤ 1` and `0 ≤ η`. -/
theorem armijoBacktrack_le (f_obj : E → ℝ) (c : ℝ) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1)
    (z g : E) (J : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    armijoBacktrack f_obj c τ z g J η ≤ η := by
  induction J generalizing η with
  | zero => exact le_rfl
  | succ j ih =>
      dsimp only [armijoBacktrack]
      split_ifs
      · exact (ih (mul_nonneg hτ₀.le hη)).trans (mul_le_of_le_one_left hη hτ₁)
      · exact le_rfl

/-- Either `armijoBacktrack` terminates early with the Armijo sufficient-ascent condition holding,
or it executes all `J` shrink steps and returns `τ ^ J * η`. -/
theorem armijoBacktrack_spec (f_obj : E → ℝ) (c : ℝ) {τ : ℝ} (hτ : 0 < τ) (z g : E)
    (J : ℕ) {η : ℝ} (hη : 0 < η) :
    let η' := armijoBacktrack f_obj c τ z g J η
    0 < η' ∧ (c * η' * ‖g‖ ^ 2 ≤ f_obj (z + η' • g) - f_obj z ∨ η' = τ ^ J * η) := by
  refine ⟨armijoBacktrack_pos f_obj c hτ z g J hη, ?_⟩
  induction J generalizing η with
  | zero => right; simp [armijoBacktrack]
  | succ j ih =>
      dsimp only [armijoBacktrack]
      split_ifs with hlt
      · rcases ih (mul_pos hτ hη) with hsuf | heq
        · left; exact hsuf
        · right; rw [heq, pow_succ']; ring
      · left; exact not_lt.1 hlt

/-- Under `L`-smoothness (`TauCeti.HasLipschitzGrad L f_obj grad_obj`), any step size
`0 ≤ η ≤ 2 * (1 - c) / L` satisfies the Armijo sufficient-ascent condition at `z`. -/
theorem armijo_condition_of_hasLipschitzGrad {L : ℝ} (hL : 0 < L) {f_obj : E → ℝ}
    {grad_obj : E → E} (hsmooth : TauCeti.HasLipschitzGrad L f_obj grad_obj) {c : ℝ}
    (_hc₀ : 0 < c) (hc₁ : c < 1) (z : E) {η : ℝ} (hη_nonneg : 0 ≤ η)
    (hη_le : η ≤ 2 * (1 - c) / L) :
    c * η * ‖grad_obj z‖ ^ 2 ≤ f_obj (z + η • grad_obj z) - f_obj z := by
  have hsand := hsmooth.abs_sub_sub_inner_le z (z + η • grad_obj z)
  have hlow := (abs_le.1 hsand).1
  rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_of_nonneg hη_nonneg, mul_pow] at hlow
  have hηL : η * L ≤ 2 * (1 - c) := (le_div_iff₀ hL).1 hη_le
  have hquad : c * η ≤ η - L / 2 * η ^ 2 := by nlinarith
  have hgn : 0 ≤ ‖grad_obj z‖ ^ 2 := sq_nonneg _
  nlinarith

/-- If `τ ^ J * η_max ≤ 2 * (1 - c) / L`, then `armijoBacktrack` guarantees `0 < η'` and the
Armijo sufficient-ascent inequality within at most `J` steps. -/
theorem armijoBacktrack_sufficient_ascent_of_hasLipschitzGrad {L : ℝ} (hL : 0 < L)
    {f_obj : E → ℝ} {grad_obj : E → E} (hsmooth : TauCeti.HasLipschitzGrad L f_obj grad_obj)
    {c τ η_max : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1) (hτ₀ : 0 < τ) (z : E) (J : ℕ) {η : ℝ}
    (hη_pos : 0 < η) (hη_max : η ≤ η_max) (hJ : τ ^ J * η_max ≤ 2 * (1 - c) / L) :
    let η' := armijoBacktrack f_obj c τ z (grad_obj z) J η
    0 < η' ∧ c * η' * ‖grad_obj z‖ ^ 2 ≤ f_obj (z + η' • grad_obj z) - f_obj z := by
  obtain ⟨hpos, hsuf | heq⟩ := armijoBacktrack_spec f_obj c hτ₀ z (grad_obj z) J hη_pos
  · exact ⟨hpos, hsuf⟩
  · refine ⟨hpos, armijo_condition_of_hasLipschitzGrad hL hsmooth hc₀ hc₁ z hpos.le ?_⟩
    rw [heq]
    exact (mul_le_mul_of_nonneg_left hη_max (pow_nonneg hτ₀.le J)).trans hJ

/-- Step size selected at a state pair `(zPrev, zCurr)` in
`\label{alg:adaptive_inner_stepsize}`. -/
def bbArmijoStep (f_obj : E → ℝ) (grad_obj : E → E)
    (η_min η_max η₀ c τ : ℝ) (J : ℕ) (zPrev zCurr : E) : ℝ :=
  let s := zCurr - zPrev
  let y := grad_obj zPrev - grad_obj zCurr
  let η_prop := bbArmijoProposal η_min η_max η₀ s y
  armijoBacktrack f_obj c τ zCurr (grad_obj zCurr) J η_prop

/-- Pair recursion `(z_{k-1}, z_k)` initialized at `(z₀, z₀)` for
`\label{alg:adaptive_inner_stepsize}`. -/
def bbArmijoPairIter (f_obj : E → ℝ) (grad_obj : E → E)
    (η_min η_max η₀ c τ : ℝ) (J : ℕ) (z₀ : E) : ℕ → E × E
  | 0 => (z₀, z₀)
  | k + 1 =>
      let p := bbArmijoPairIter f_obj grad_obj η_min η_max η₀ c τ J z₀ k
      let η_k := bbArmijoStep f_obj grad_obj η_min η_max η₀ c τ J p.1 p.2
      (p.2, p.2 + η_k • grad_obj p.2)

/-- Iterate `z_k` of the adaptive BB + Armijo ascent algorithm. -/
def bbArmijoIter (f_obj : E → ℝ) (grad_obj : E → E)
    (η_min η_max η₀ c τ : ℝ) (J : ℕ) (z₀ : E) (k : ℕ) : E :=
  (bbArmijoPairIter f_obj grad_obj η_min η_max η₀ c τ J z₀ k).2

/-- Base equation `bbArmijoIter ... z₀ 0 = z₀`. -/
theorem bbArmijoIter_zero (f_obj : E → ℝ) (grad_obj : E → E)
    (η_min η_max η₀ c τ : ℝ) (J : ℕ) (z₀ : E) :
    bbArmijoIter f_obj grad_obj η_min η_max η₀ c τ J z₀ 0 = z₀ :=
  rfl

/-- Every iteration of `bbArmijoIter` achieves the Armijo sufficient-ascent bound when `f_obj` is
`L`-smooth and `τ ^ J * η_max ≤ 2 * (1 - c) / L`. -/
theorem bbArmijoIter_sufficient_ascent {L : ℝ} (hL : 0 < L) {f_obj : E → ℝ} {grad_obj : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f_obj grad_obj)
    {η_min η_max η₀ c τ : ℝ} (hη_min : 0 < η_min) (hη₀ : η₀ ∈ Set.Icc η_min η_max)
    (hc₀ : 0 < c) (hc₁ : c < 1) (hτ₀ : 0 < τ) {J : ℕ}
    (hJ : τ ^ J * η_max ≤ 2 * (1 - c) / L) (z₀ : E) (k : ℕ) :
    let z := bbArmijoIter f_obj grad_obj η_min η_max η₀ c τ J z₀
    let p := bbArmijoPairIter f_obj grad_obj η_min η_max η₀ c τ J z₀ k
    let η_k := bbArmijoStep f_obj grad_obj η_min η_max η₀ c τ J p.1 p.2
    0 < η_k ∧ c * η_k * ‖grad_obj (z k)‖ ^ 2 ≤ f_obj (z (k + 1)) - f_obj (z k) := by
  intro z p η_k
  have hmem := bbArmijoProposal_mem_Icc hη₀ (p.2 - p.1) (grad_obj p.1 - grad_obj p.2)
  have hprop_pos :
      0 < bbArmijoProposal η_min η_max η₀ (p.2 - p.1) (grad_obj p.1 - grad_obj p.2) :=
    hη_min.trans_le hmem.1
  exact armijoBacktrack_sufficient_ascent_of_hasLipschitzGrad hL hsmooth hc₀ hc₁ hτ₀ (z k) J
    hprop_pos hmem.2 hJ

/-- Monotonicity of `f_obj` along `bbArmijoIter` when `c ∈ (0, 1)`. -/
theorem bbArmijoIter_monotone {L : ℝ} (hL : 0 < L) {f_obj : E → ℝ} {grad_obj : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f_obj grad_obj)
    {η_min η_max η₀ c τ : ℝ} (hη_min : 0 < η_min) (hη₀ : η₀ ∈ Set.Icc η_min η_max)
    (hc₀ : 0 < c) (hc₁ : c < 1) (hτ₀ : 0 < τ) {J : ℕ}
    (hJ : τ ^ J * η_max ≤ 2 * (1 - c) / L) (z₀ : E) (k : ℕ) :
    f_obj z₀ ≤ f_obj (bbArmijoIter f_obj grad_obj η_min η_max η₀ c τ J z₀ k) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
      obtain ⟨hη_pos, hsuf⟩ :=
        bbArmijoIter_sufficient_ascent hL hsmooth hη_min hη₀ hc₀ hc₁ hτ₀ hJ z₀ k
      have hgain : 0 ≤ c *
          bbArmijoStep f_obj grad_obj η_min η_max η₀ c τ J
            (bbArmijoPairIter f_obj grad_obj η_min η_max η₀ c τ J z₀ k).1
            (bbArmijoPairIter f_obj grad_obj η_min η_max η₀ c τ J z₀ k).2 *
          ‖grad_obj (bbArmijoIter f_obj grad_obj η_min η_max η₀ c τ J z₀ k)‖ ^ 2 := by
        exact mul_nonneg (mul_nonneg hc₀.le hη_pos.le) (sq_nonneg _)
      linarith [ih, hgain, hsuf]

omit [InnerProductSpace ℝ E] in
/-- Mini-batch average DRO objective
`f_{zhat}(z) = (1/B) ∑ i, droDualObjective f_loss lam (zhat i) (z i)` (`main.tex` L1886–1890). -/
def batchDroObjective {B : ℕ} (f_loss : E → ℝ) (lam : ℝ)
    (zhat z : PiLp 2 (fun _ : Fin B ↦ E)) : ℝ :=
  (B : ℝ)⁻¹ * ∑ i : Fin B, droDualObjective f_loss lam (zhat i) (z i)

omit [InnerProductSpace ℝ E] in
/-- Definitional formula for `batchDroObjective`. -/
theorem batchDroObjective_def {B : ℕ} (f_loss : E → ℝ) (lam : ℝ)
    (zhat z : PiLp 2 (fun _ : Fin B ↦ E)) :
    batchDroObjective f_loss lam zhat z =
      (B : ℝ)⁻¹ * ∑ i : Fin B, (f_loss (z i) - lam * ‖z i - zhat i‖ ^ 2) :=
  rfl

end AdaptiveInnerStepsize

/-! ### 3. Concrete Non-Vacuity Witness -/

section NonVacuity

private lemma hasLipschitzGrad_neg_half_norm_sq :
    TauCeti.HasLipschitzGrad 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ -(‖z‖ ^ 2 / 2))
      (fun z ↦ -z) :=
  (TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 2))).neg

/-- Concrete non-vacuity witness for Appendix D.1 and D.2:
- For `n_in = 4`, the principled `LogNormal` measure has exact mean `principledMean 4 > 0`,
  variance `principledVar 4 = 1/4`, and `principledBiasOffset 4 > 0`.
- For `s = (2, 0)`, `y = (1, 1)`, `bbStepSize s y = 2` minimizes the secant residual.
- On `f_obj z = -(‖z‖² / 2)` (`1`-smooth), one step of `bbArmijoIter` from `z₀ = (2, 0)` achieves
  strict Armijo sufficient ascent. -/
theorem icnnTraining_nonvacuity_witness :
    let μ := logNormalInitMu (principledMean 4) (principledVar 4)
    let v := (logNormalInitVar (principledMean 4) (principledVar 4)).toNNReal
    let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let f_obj : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ -(‖z‖ ^ 2 / 2)
    let z_next :=
      bbArmijoIter f_obj (fun z ↦ -z) ((1 / 8 : ℝ)) 1 ((1 / 2 : ℝ)) ((1 / 2 : ℝ))
        ((1 / 2 : ℝ)) 2 s 1
    0 < principledMean 4 ∧ 0 < principledBiasOffset 4 ∧
      (∫ x, x ∂TauCeti.Probability.logNormalMeasure μ v = principledMean 4) ∧
      (Var[id; TauCeti.Probability.logNormalMeasure μ v] = principledVar 4) ∧
      bbStepSize s y = 2 ∧
      (∀ η : ℝ, 0 < η → ‖(bbStepSize s y)⁻¹ • s - y‖ ^ 2 ≤ ‖η⁻¹ • s - y‖ ^ 2) ∧
      f_obj s < f_obj z_next := by
  intro μ v s y f_obj z_next
  have hs_ne : s ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h
    norm_num [s] at h0
  have hnorm_s : ‖s‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num [s]
  have hinner_sy : ⟪s, y⟫ = 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    norm_num [s, y]
  have hbb : bbStepSize s y = 2 := by rw [bbStepSize, hnorm_s, hinner_sy]; norm_num
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc (1 / 8 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hJ : (1 / 2 : ℝ) ^ 2 * 1 ≤ 2 * (1 - (1 / 2 : ℝ)) / 1 := by norm_num
  obtain ⟨hη_pos, hsuf⟩ := bbArmijoIter_sufficient_ascent (L := 1) one_pos
    hasLipschitzGrad_neg_half_norm_sq (by norm_num) hmem (by norm_num) (by norm_num) (by norm_num)
    hJ s 0
  let η_step := bbArmijoStep f_obj (fun z ↦ -z) (1 / 8 : ℝ) 1 (1 / 2 : ℝ) (1 / 2 : ℝ)
    (1 / 2 : ℝ) 2 s s
  have hgrad_pos : 0 < (1 / 2 : ℝ) * η_step * ‖-s‖ ^ 2 := by
    have hgn : ‖-s‖ ^ 2 = 4 := by simpa [norm_neg] using hnorm_s
    rw [hgn]
    have hη_step_pos : 0 < η_step := hη_pos
    positivity
  refine ⟨principledMean_pos (by norm_num), principledBiasOffset_pos (by norm_num),
    integral_id_principledLogNormal (by norm_num),
    variance_id_principledLogNormal (by norm_num), hbb,
    fun η hη ↦ (bbStepSize_least_squares_optimality hs_ne (by linarith) hη).1, ?_⟩
  have hsuf' : (1 / 2 : ℝ) * η_step * ‖-s‖ ^ 2 ≤ f_obj z_next - f_obj s := hsuf
  linarith [hsuf', hgrad_pos]

end NonVacuity

end Papers.arxiv_2609_31363

end
end
