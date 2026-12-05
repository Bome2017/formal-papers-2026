module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael C. Dallaston, "Self-similar smoothing of a discontinuity by degenerate cross-diffusion",
arXiv:2606.15228 (2026), https://arxiv.org/abs/2606.15228. Original paper copyright (c) 2026
Michael C. Dallaston, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Asymptotics.Lemmas

/-!
# Asymptotic Matching and Series Inversion (`arXiv:2606.15228`, Section 3.3)

Formalization of the inner-outer asymptotic matching and logarithmic series inversion from
Section 3.3 of Michael C. Dallaston, *Self-similar smoothing of a discontinuity by degenerate
cross-diffusion* (`arXiv:2606.15228`, lines 374–423).

1. **Matching constants**: `xi0Star`, `xi1Star`, `ell0Const`, `ell1Const`,
   `deltaTwoTermCoeff1`, `deltaTwoTermCoeff2`, `etaTwoTermCoeff1`, and `etaTwoTermCoeff2`,
   together with their simplification and special-value identities.
2. **Algebraic matching identities**:
   - `innerOuter_log_expansion` expands `(ξ₀ + δ * ξ₁) ^ 2 * δ ^ 2 * (ℓ₀ * δ⁻¹ ^ 2 + ℓ₁ * δ⁻¹ +
     Real.log f)` by powers of `δ`, and `log_add_mul_eq_add_log`, `isBigO_log_add_mul_sub`,
     `isLittleO_log_add_mul_sub`, `isBigO_innerOuter_log_expansion`, and
     `isLittleO_innerOuter_log_expansion` supply the asymptotic expansion for `f = f₀ + δ * f₁`
     when `0 < f₀` as `δ → 0`.
   - `outer_f1_div_f0_eq` and `matching_g3_pole_eq` prove automatic matching of the `(ξ₀ - ξ)⁻¹`
     pole in `g₃`.
   - `matching_eq_iff` uniquely determines `(ξ₀, ξ₁, ℓ₀, ℓ₁)` from the matching system.
   - `etaTwoTermCoeff_simplify` proves that the two-term coefficients of `η*` and `a₁` simplify to
     `1` and `-(1 / (2 * a₁₁))`, independently of `a₁₂`.
3. **Asymptotic series inversion**: as `ε → 0⁺`, `tendsto_delta_mul_sqrt_log`,
   `tendsto_log_mul_delta_sub`, `isLittleO_twoTerm_inversion_delta`,
   `isLittleO_twoTerm_inversion_a1`, and `isLittleO_twoTerm_inversion_etaStar` rigorously invert
   the logarithmic relation `log (1 / ε) = ℓ₀ * δ⁻² + ℓ₁ * δ⁻¹ + o(δ⁻¹)` into two-term
   expansions in `(log (1 / ε)) ^ (-1 / 2)` and `(log (1 / ε))⁻¹`, with joint non-vacuity verified
   by `exists_twoTerm_inversion_witness`.

## Main declarations

- `CrossDiffusion.xi0Star`, `CrossDiffusion.xi0Star_def`, `CrossDiffusion.xi0Star_apply`,
  `CrossDiffusion.xi1Star`, `CrossDiffusion.xi1Star_def`, `CrossDiffusion.xi1Star_apply`,
  `CrossDiffusion.ell0Const`, `CrossDiffusion.ell0Const_def`, `CrossDiffusion.ell0Const_apply`,
  `CrossDiffusion.ell1Const`, `CrossDiffusion.ell1Const_def`, `CrossDiffusion.ell1Const_apply`,
  `CrossDiffusion.deltaTwoTermCoeff1`, `CrossDiffusion.deltaTwoTermCoeff1_def`,
  `CrossDiffusion.deltaTwoTermCoeff1_apply`, `CrossDiffusion.deltaTwoTermCoeff2`,
  `CrossDiffusion.deltaTwoTermCoeff2_def`, `CrossDiffusion.deltaTwoTermCoeff2_apply`,
  `CrossDiffusion.etaTwoTermCoeff1`, `CrossDiffusion.etaTwoTermCoeff1_def`,
  `CrossDiffusion.etaTwoTermCoeff1_apply`, `CrossDiffusion.etaTwoTermCoeff2`,
  `CrossDiffusion.etaTwoTermCoeff2_def`, `CrossDiffusion.etaTwoTermCoeff2_apply`.
- `CrossDiffusion.innerOuter_log_expansion`, `CrossDiffusion.log_add_mul_eq_add_log`,
  `CrossDiffusion.isBigO_log_add_mul_sub`, `CrossDiffusion.isLittleO_log_add_mul_sub`,
  `CrossDiffusion.isBigO_innerOuter_log_expansion`,
  `CrossDiffusion.isLittleO_innerOuter_log_expansion`,
  `CrossDiffusion.outer_f1_div_f0_eq`, `CrossDiffusion.matching_g3_pole_eq`,
  `CrossDiffusion.matching_eq_iff`, `CrossDiffusion.etaTwoTermCoeff1_simplify`,
  `CrossDiffusion.etaTwoTermCoeff2_simplify`, `CrossDiffusion.etaTwoTermCoeff_simplify`,
  `CrossDiffusion.deltaTwoTermCoeff1_a11_eq`, `CrossDiffusion.deltaTwoTermCoeff2_a11_a12_eq`,
  `CrossDiffusion.etaTwoTermCoeff2_a11_eq`.
- `CrossDiffusion.tendsto_delta_mul_sqrt_log`, `CrossDiffusion.tendsto_log_mul_delta_sub`,
  `CrossDiffusion.isLittleO_twoTerm_inversion_delta`,
  `CrossDiffusion.isLittleO_twoTerm_inversion_a1`,
  `CrossDiffusion.isLittleO_twoTerm_inversion_etaStar`,
  `CrossDiffusion.exists_twoTerm_inversion_witness`.

## Source correspondence

- `article.tex` (Section 3.3, lines 374–423):
  - Eq. (30)–(31) (`\label{eq:gInnerOuter}`, `\label{eq:innerOuter}`):
    `innerOuter_log_expansion`, `log_add_mul_eq_add_log`, `isBigO_log_add_mul_sub`,
    `isLittleO_log_add_mul_sub`, `isBigO_innerOuter_log_expansion`,
    `isLittleO_innerOuter_log_expansion`, `outer_f1_div_f0_eq`, `matching_g3_pole_eq`.
  - Eq. (32) (lines 397–401):
    `xi0Star`, `xi1Star`, `ell0Const`, `ell1Const`, `matching_eq_iff`.
  - Eq. (33a)–(33c) (`\label{eq:deltaFinalSeries}`, `\label{eq:etaSFinalSeries}`,
    `\label{eq:a1FinalSeries}`, `\label{eq:finalSeries}`):
    `deltaTwoTermCoeff1`, `deltaTwoTermCoeff2`, `etaTwoTermCoeff1`, `etaTwoTermCoeff2`,
    `etaTwoTermCoeff_simplify`, `deltaTwoTermCoeff1_a11_eq`, `deltaTwoTermCoeff2_a11_a12_eq`,
    `etaTwoTermCoeff2_a11_eq`, `tendsto_delta_mul_sqrt_log`, `tendsto_log_mul_delta_sub`,
    `isLittleO_twoTerm_inversion_delta`, `isLittleO_twoTerm_inversion_etaStar`,
    `isLittleO_twoTerm_inversion_a1`.

-/

@[expose] public section

open Filter Topology Asymptotics

namespace Papers.arxiv_2606_15228

/-! ### 1. Matching Constants -/

section MatchingConstants

/-- Leading-order matching parameter $\xi_0^* = a_{11}$ for the apparent interface scale. -/
def xi0Star (a₁₁ : ℝ) : ℝ := a₁₁

/-- Definitional equality for `CrossDiffusion.xi0Star`. -/
theorem xi0Star_def (a₁₁ : ℝ) : xi0Star a₁₁ = a₁₁ := rfl

/-- Evaluation of `CrossDiffusion.xi0Star`. -/
@[simp, grind =]
theorem xi0Star_apply (a₁₁ : ℝ) : xi0Star a₁₁ = a₁₁ := rfl

/-- Next-order matching parameter $\xi_1^* = a_{12}$ for the apparent interface scale. -/
def xi1Star (a₁₂ : ℝ) : ℝ := a₁₂

/-- Definitional equality for `CrossDiffusion.xi1Star`. -/
theorem xi1Star_def (a₁₂ : ℝ) : xi1Star a₁₂ = a₁₂ := rfl

/-- Evaluation of `CrossDiffusion.xi1Star`. -/
@[simp, grind =]
theorem xi1Star_apply (a₁₂ : ℝ) : xi1Star a₁₂ = a₁₂ := rfl

/-- Leading-order matching coefficient $\ell_0 = 1 / a_{11}^2$ in the expansion of
$\log(1/\epsilon)$. -/
noncomputable def ell0Const (a₁₁ : ℝ) : ℝ := 1 / a₁₁ ^ 2

/-- Definitional equality for `CrossDiffusion.ell0Const`. -/
theorem ell0Const_def (a₁₁ : ℝ) : ell0Const a₁₁ = 1 / a₁₁ ^ 2 := rfl

/-- Evaluation of `CrossDiffusion.ell0Const`. -/
@[simp, grind =]
theorem ell0Const_apply (a₁₁ : ℝ) : ell0Const a₁₁ = 1 / a₁₁ ^ 2 := rfl

/-- Next-order matching coefficient $\ell_1 = -(1 / a_{11}^2 + 2 a_{12} / a_{11}^3)$ in the
expansion of $\log(1/\epsilon)$. -/
noncomputable def ell1Const (a₁₁ a₁₂ : ℝ) : ℝ := -(1 / a₁₁ ^ 2 + 2 * a₁₂ / a₁₁ ^ 3)

/-- Definitional equality for `CrossDiffusion.ell1Const`. -/
theorem ell1Const_def (a₁₁ a₁₂ : ℝ) :
    ell1Const a₁₁ a₁₂ = -(1 / a₁₁ ^ 2 + 2 * a₁₂ / a₁₁ ^ 3) := rfl

/-- Evaluation of `CrossDiffusion.ell1Const`. -/
@[simp, grind =]
theorem ell1Const_apply (a₁₁ a₁₂ : ℝ) :
    ell1Const a₁₁ a₁₂ = -(1 / a₁₁ ^ 2 + 2 * a₁₂ / a₁₁ ^ 3) := rfl

/-- Leading coefficient $\ell_0^{1/2}$ of $\delta(\epsilon)$ in $[\log(1/\epsilon)]^{-1/2}$. -/
noncomputable def deltaTwoTermCoeff1 (ℓ₀ : ℝ) : ℝ := √ℓ₀

/-- Definitional equality for `CrossDiffusion.deltaTwoTermCoeff1`. -/
theorem deltaTwoTermCoeff1_def (ℓ₀ : ℝ) : deltaTwoTermCoeff1 ℓ₀ = √ℓ₀ := rfl

/-- Evaluation of `CrossDiffusion.deltaTwoTermCoeff1`. -/
@[simp, grind =]
theorem deltaTwoTermCoeff1_apply (ℓ₀ : ℝ) : deltaTwoTermCoeff1 ℓ₀ = √ℓ₀ := rfl

/-- Second-term coefficient $\ell_1 / 2$ of $\delta(\epsilon)$ in $[\log(1/\epsilon)]^{-1}$. -/
noncomputable def deltaTwoTermCoeff2 (ℓ₁ : ℝ) : ℝ := ℓ₁ / 2

/-- Definitional equality for `CrossDiffusion.deltaTwoTermCoeff2`. -/
theorem deltaTwoTermCoeff2_def (ℓ₁ : ℝ) : deltaTwoTermCoeff2 ℓ₁ = ℓ₁ / 2 := rfl

/-- Evaluation of `CrossDiffusion.deltaTwoTermCoeff2`. -/
@[simp, grind =]
theorem deltaTwoTermCoeff2_apply (ℓ₁ : ℝ) : deltaTwoTermCoeff2 ℓ₁ = ℓ₁ / 2 := rfl

/-- Leading coefficient $\xi_0^* \ell_0^{1/2}$ in the two-term series for $\eta^*(\epsilon)$ and
$a_1(\epsilon)$. -/
noncomputable def etaTwoTermCoeff1 (ξ₀ ℓ₀ : ℝ) : ℝ := ξ₀ * √ℓ₀

/-- Definitional equality for `CrossDiffusion.etaTwoTermCoeff1`. -/
theorem etaTwoTermCoeff1_def (ξ₀ ℓ₀ : ℝ) : etaTwoTermCoeff1 ξ₀ ℓ₀ = ξ₀ * √ℓ₀ := rfl

/-- Evaluation of `CrossDiffusion.etaTwoTermCoeff1`. -/
@[simp, grind =]
theorem etaTwoTermCoeff1_apply (ξ₀ ℓ₀ : ℝ) : etaTwoTermCoeff1 ξ₀ ℓ₀ = ξ₀ * √ℓ₀ := rfl

/-- Second-term coefficient $\xi_0^* \ell_1 / 2 + \xi_1^* \ell_0$ in the two-term series for
$\eta^*(\epsilon)$ and $a_1(\epsilon)$. -/
noncomputable def etaTwoTermCoeff2 (ξ₀ ξ₁ ℓ₀ ℓ₁ : ℝ) : ℝ := ξ₀ * ℓ₁ / 2 + ξ₁ * ℓ₀

/-- Definitional equality for `CrossDiffusion.etaTwoTermCoeff2`. -/
theorem etaTwoTermCoeff2_def (ξ₀ ξ₁ ℓ₀ ℓ₁ : ℝ) :
    etaTwoTermCoeff2 ξ₀ ξ₁ ℓ₀ ℓ₁ = ξ₀ * ℓ₁ / 2 + ξ₁ * ℓ₀ := rfl

/-- Evaluation of `CrossDiffusion.etaTwoTermCoeff2`. -/
@[simp, grind =]
theorem etaTwoTermCoeff2_apply (ξ₀ ξ₁ ℓ₀ ℓ₁ : ℝ) :
    etaTwoTermCoeff2 ξ₀ ξ₁ ℓ₀ ℓ₁ = ξ₀ * ℓ₁ / 2 + ξ₁ * ℓ₀ := rfl

end MatchingConstants

/-! ### 2. Algebraic Matching Theorems -/

section AlgebraicMatching

/-- Exact power-of-`δ` expansion of `(ξ₀ + δ * ξ₁) ^ 2 * δ ^ 2 * (ℓ₀ * δ⁻¹ ^ 2 + ℓ₁ * δ⁻¹ +
Real.log f)` when `δ ≠ 0`. -/
theorem innerOuter_log_expansion (ξ₀ ξ₁ ℓ₀ ℓ₁ δ f : ℝ) (hδ : δ ≠ 0) :
    (ξ₀ + δ * ξ₁) ^ 2 * δ ^ 2 * (ℓ₀ * δ⁻¹ ^ 2 + ℓ₁ * δ⁻¹ + Real.log f) =
      (ξ₀ ^ 2 * ℓ₀) +
      δ * (ξ₀ ^ 2 * ℓ₁ + 2 * ξ₀ * ξ₁ * ℓ₀) +
      δ ^ 2 * (ξ₀ ^ 2 * Real.log f + 2 * ξ₀ * ξ₁ * ℓ₁ + ξ₁ ^ 2 * ℓ₀) +
      δ ^ 3 * (2 * ξ₀ * ξ₁ * Real.log f + ξ₁ ^ 2 * ℓ₁) +
      δ ^ 4 * (ξ₁ ^ 2 * Real.log f) := by
  field_simp [hδ]
  ring

/-- Logarithmic splitting `log (f₀ + δ * f₁) = log f₀ + log (1 + δ * (f₁ / f₀))` when `0 < f₀`
and `0 < f₀ + δ * f₁`. -/
theorem log_add_mul_eq_add_log {f₀ f₁ δ : ℝ} (hf₀ : 0 < f₀) (hsum : 0 < f₀ + δ * f₁) :
    Real.log (f₀ + δ * f₁) = Real.log f₀ + Real.log (1 + δ * (f₁ / f₀)) := by
  have h1 : 0 < 1 + δ * (f₁ / f₀) := by
    have hmul : f₀ * (1 + δ * (f₁ / f₀)) = f₀ + δ * f₁ := by
      field_simp [hf₀.ne']
    nlinarith
  have hfac : f₀ + δ * f₁ = f₀ * (1 + δ * (f₁ / f₀)) := by
    field_simp [hf₀.ne']
  rw [hfac, Real.log_mul hf₀.ne' h1.ne']

private lemma abs_log_one_add_sub_self_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.log (1 + t) - t| ≤ 2 * t ^ 2 := by
  let g : ℝ → ℝ := fun x ↦ Real.log (1 + x) - x
  have hs : Convex ℝ (Set.Icc (-|t|) |t|) := convex_Icc (-|t|) |t|
  have hdiff : ∀ x ∈ Set.Icc (-|t|) |t|, DifferentiableAt ℝ g x := fun x hx ↦ by
    have hxabs : |x| ≤ 1 / 2 := (abs_le.2 hx).trans ht
    have hpos : 1 + x ≠ 0 := by linarith [abs_le.1 hxabs]
    exact ((differentiableAt_id.const_add 1).log hpos).sub differentiableAt_id
  have hbound : ∀ x ∈ Set.Icc (-|t|) |t|, ‖deriv g x‖ ≤ 2 * |t| := fun x hx ↦ by
    have hxabs : |x| ≤ |t| := abs_le.2 hx
    have hhalf : 1 / 2 ≤ 1 + x := by linarith [abs_le.1 (hxabs.trans ht)]
    have hpos : 1 + x ≠ 0 := by linarith
    have hd : HasDerivAt g ((1 + x)⁻¹ - 1) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := by
        simpa using (hasDerivAt_id x).const_add 1
      have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 + x)⁻¹ x := by
        simpa [Function.comp_def] using (Real.hasDerivAt_log hpos).comp x h1
      exact hlog.sub (hasDerivAt_id x)
    rw [hd.deriv, Real.norm_eq_abs]
    have hinv : (1 + x)⁻¹ - 1 = -x / (1 + x) := by
      field_simp [hpos]
      ring
    rw [hinv, abs_div, abs_neg, abs_of_pos (by linarith : 0 < 1 + x)]
    calc
      |x| / (1 + x) ≤ |t| / (1 / 2) := div_le_div₀ (abs_nonneg t) hxabs (by norm_num) hhalf
      _ = 2 * |t| := by ring
  have hx0 : (0 : ℝ) ∈ Set.Icc (-|t|) |t| := ⟨neg_nonpos.2 (abs_nonneg t), abs_nonneg t⟩
  have hxt : t ∈ Set.Icc (-|t|) |t| := abs_le.1 le_rfl
  have hmvt := hs.norm_image_sub_le_of_norm_deriv_le hdiff hbound hx0 hxt
  have hg0 : g 0 = 0 := by simp [g]
  simpa [g, hg0, Real.norm_eq_abs, mul_assoc, sq_abs, sq] using hmvt

/-- Quadratic remainder bound `log (f₀ + δ * f₁) - (log f₀ + δ * (f₁ / f₀)) = O(δ ^ 2)` as
`δ → 0` whenever `0 < f₀`. -/
theorem isBigO_log_add_mul_sub {f₀ : ℝ} (hf₀ : 0 < f₀) (f₁ : ℝ) :
    (fun δ : ℝ ↦ Real.log (f₀ + δ * f₁) - (Real.log f₀ + δ * (f₁ / f₀))) =O[𝓝 (0 : ℝ)]
      fun δ ↦ δ ^ 2 := by
  by_cases hf₁ : f₁ = 0
  · subst hf₁
    simp [isBigO_zero]
  have hpos_coef : 0 < |f₁| / f₀ := div_pos (abs_pos.2 hf₁) hf₀
  have hbound_r : 0 < (1 / 2 : ℝ) / (|f₁| / f₀) := div_pos (by norm_num) hpos_coef
  refine isBigO_iff.2 ⟨2 * (f₁ / f₀) ^ 2, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hbound_r] with δ hδ
  have hδ_abs : |δ| < (1 / 2 : ℝ) / (|f₁| / f₀) := by
    simpa [Metric.mem_ball, Real.dist_eq] using hδ
  have ht : |δ * (f₁ / f₀)| ≤ 1 / 2 := by
    have hmul : |δ| * (|f₁| / f₀) < 1 / 2 := (lt_div_iff₀ hpos_coef).1 hδ_abs
    rw [abs_mul, abs_div, abs_of_pos hf₀]
    exact hmul.le
  have hsum : 0 < f₀ + δ * f₁ := by
    have h1 : 0 < 1 + δ * (f₁ / f₀) := by linarith [abs_le.1 ht]
    have hfac : f₀ + δ * f₁ = f₀ * (1 + δ * (f₁ / f₀)) := by
      field_simp [hf₀.ne']
    rw [hfac]
    exact mul_pos hf₀ h1
  rw [log_add_mul_eq_add_log hf₀ hsum]
  have hsub :
      Real.log f₀ + Real.log (1 + δ * (f₁ / f₀)) - (Real.log f₀ + δ * (f₁ / f₀)) =
        Real.log (1 + δ * (f₁ / f₀)) - δ * (f₁ / f₀) := by ring
  rw [Real.norm_eq_abs, hsub, Real.norm_eq_abs, abs_sq]
  calc
    |Real.log (1 + δ * (f₁ / f₀)) - δ * (f₁ / f₀)| ≤ 2 * (δ * (f₁ / f₀)) ^ 2 :=
      abs_log_one_add_sub_self_le ht
    _ = 2 * (f₁ / f₀) ^ 2 * δ ^ 2 := by ring

/-- Linear asymptotic remainder `log (f₀ + δ * f₁) - (log f₀ + δ * (f₁ / f₀)) = o(δ)` as
`δ → 0` whenever `0 < f₀`. -/
theorem isLittleO_log_add_mul_sub {f₀ : ℝ} (hf₀ : 0 < f₀) (f₁ : ℝ) :
    (fun δ : ℝ ↦ Real.log (f₀ + δ * f₁) - (Real.log f₀ + δ * (f₁ / f₀))) =o[𝓝 (0 : ℝ)] id := by
  refine (isBigO_log_add_mul_sub hf₀ f₁).trans_isLittleO ?_
  have hid : (fun δ : ℝ ↦ δ) =o[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
    (isLittleO_one_iff ℝ).2 (show Tendsto (fun δ : ℝ ↦ δ) (𝓝 0) (𝓝 0) from tendsto_id)
  have hsq : (fun δ : ℝ ↦ δ ^ 2) =o[𝓝 (0 : ℝ)] fun δ : ℝ ↦ δ := by
    have hm := hid.mul_isBigO (isBigO_refl (fun δ : ℝ ↦ δ) (𝓝 (0 : ℝ)))
    refine hm.congr' (Eventually.of_forall fun δ ↦ ?_) (Eventually.of_forall fun δ ↦ ?_)
    · exact (sq δ).symm
    · exact one_mul δ
  exact hsq

/-- Fourth-order remainder estimate for the inner-outer matching expansion when `f = f₀ + δ * f₁`
with `0 < f₀` as `δ → 0`, `δ ≠ 0`. -/
theorem isBigO_innerOuter_log_expansion (ξ₀ ξ₁ ℓ₀ ℓ₁ f₀ f₁ : ℝ) (hf₀ : 0 < f₀) :
    (fun δ : ℝ ↦
      (ξ₀ + δ * ξ₁) ^ 2 * δ ^ 2 * (ℓ₀ * δ⁻¹ ^ 2 + ℓ₁ * δ⁻¹ + Real.log (f₀ + δ * f₁)) -
        ((ξ₀ ^ 2 * ℓ₀) +
         δ * (ξ₀ ^ 2 * ℓ₁ + 2 * ξ₀ * ξ₁ * ℓ₀) +
         δ ^ 2 * (ξ₀ ^ 2 * Real.log f₀ + 2 * ξ₀ * ξ₁ * ℓ₁ + ξ₁ ^ 2 * ℓ₀) +
         δ ^ 3 * (ξ₀ ^ 2 * (f₁ / f₀) + 2 * ξ₀ * ξ₁ * Real.log f₀ + ξ₁ ^ 2 * ℓ₁)))
      =O[𝓝[≠] (0 : ℝ)] fun δ ↦ δ ^ 4 := by
  let r : ℝ → ℝ := fun δ ↦ Real.log (f₀ + δ * f₁) - (Real.log f₀ + δ * (f₁ / f₀))
  have hr2 : r =O[𝓝[≠] (0 : ℝ)] fun δ ↦ δ ^ 2 :=
    (isBigO_log_add_mul_sub hf₀ f₁).mono nhdsWithin_le_nhds
  have hr1 : r =O[𝓝[≠] (0 : ℝ)] fun δ ↦ δ :=
    ((isLittleO_log_add_mul_sub hf₀ f₁).isBigO).mono nhdsWithin_le_nhds
  have ht1 : (fun δ : ℝ ↦ ξ₀ ^ 2 * (δ ^ 2 * r δ)) =O[𝓝[≠] (0 : ℝ)] fun δ ↦ δ ^ 4 := by
    have hsq := ((isBigO_refl (fun δ : ℝ ↦ δ ^ 2) (𝓝[≠] 0)).mul hr2).const_mul_left (ξ₀ ^ 2)
    simpa [pow_succ, mul_assoc, sq] using hsq
  have ht2 : (fun δ : ℝ ↦ 2 * ξ₀ * ξ₁ * (δ ^ 3 * r δ)) =O[𝓝[≠] (0 : ℝ)] fun δ ↦ δ ^ 4 := by
    have hcu := ((isBigO_refl (fun δ : ℝ ↦ δ ^ 3) (𝓝[≠] 0)).mul hr1).const_mul_left (2 * ξ₀ * ξ₁)
    simpa [pow_succ, mul_assoc] using hcu
  have ht3 :
      (fun δ : ℝ ↦ δ ^ 4 * (ξ₁ ^ 2 * Real.log (f₀ + δ * f₁))) =O[𝓝[≠] (0 : ℝ)] fun δ ↦ δ ^ 4 := by
    have hlog_cont : ContinuousAt (fun δ : ℝ ↦ Real.log (f₀ + δ * f₁)) 0 := by
      have hlin : ContinuousAt (fun δ : ℝ ↦ f₀ + δ * f₁) 0 :=
        continuousAt_const.add (continuousAt_id.mul continuousAt_const)
      exact hlin.log (by simpa using hf₀.ne')
    have hlog_bigO : (fun δ : ℝ ↦ Real.log (f₀ + δ * f₁)) =O[𝓝[≠] (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
      (hlog_cont.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ
    have h4 := (isBigO_refl (fun δ : ℝ ↦ δ ^ 4) (𝓝[≠] 0)).mul (hlog_bigO.const_mul_left (ξ₁ ^ 2))
    simpa using h4
  have ht4 : (fun δ : ℝ ↦ δ ^ 4 * (2 * ξ₀ * ξ₁ * (f₁ / f₀))) =O[𝓝[≠] (0 : ℝ)] fun δ ↦ δ ^ 4 := by
    have h4 := (isBigO_refl (fun δ : ℝ ↦ δ ^ 4) (𝓝[≠] 0)).const_mul_left (2 * ξ₀ * ξ₁ * (f₁ / f₀))
    simpa [mul_comm] using h4
  have hsum := ((ht1.add ht2).add ht3).add ht4
  refine hsum.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : δ ≠ 0)
  rw [innerOuter_log_expansion ξ₀ ξ₁ ℓ₀ ℓ₁ δ (f₀ + δ * f₁) hδ]
  have hsplit : Real.log (f₀ + δ * f₁) = Real.log f₀ + δ * (f₁ / f₀) + r δ := by
    simp [r]
  rw [hsplit]
  ring

/-- Third-order little-o form of the inner-outer matching expansion when `f = f₀ + δ * f₁` with
`0 < f₀` as `δ → 0`, `δ ≠ 0`. -/
theorem isLittleO_innerOuter_log_expansion (ξ₀ ξ₁ ℓ₀ ℓ₁ f₀ f₁ : ℝ) (hf₀ : 0 < f₀) :
    (fun δ : ℝ ↦
      (ξ₀ + δ * ξ₁) ^ 2 * δ ^ 2 * (ℓ₀ * δ⁻¹ ^ 2 + ℓ₁ * δ⁻¹ + Real.log (f₀ + δ * f₁)) -
        ((ξ₀ ^ 2 * ℓ₀) +
         δ * (ξ₀ ^ 2 * ℓ₁ + 2 * ξ₀ * ξ₁ * ℓ₀) +
         δ ^ 2 * (ξ₀ ^ 2 * Real.log f₀ + 2 * ξ₀ * ξ₁ * ℓ₁ + ξ₁ ^ 2 * ℓ₀) +
         δ ^ 3 * (ξ₀ ^ 2 * (f₁ / f₀) + 2 * ξ₀ * ξ₁ * Real.log f₀ + ξ₁ ^ 2 * ℓ₁)))
      =o[𝓝[≠] (0 : ℝ)] fun δ ↦ δ ^ 3 := by
  refine (isBigO_innerOuter_log_expansion ξ₀ ξ₁ ℓ₀ ℓ₁ f₀ f₁ hf₀).trans_isLittleO ?_
  have hid : (fun δ : ℝ ↦ δ) =o[𝓝[≠] (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
    (isLittleO_one_iff ℝ).2 <|
      (show Tendsto (fun δ : ℝ ↦ δ) (𝓝 (0 : ℝ)) (𝓝 0) from tendsto_id).mono_left
        nhdsWithin_le_nhds
  have hm := (isBigO_refl (fun δ : ℝ ↦ δ ^ 3) (𝓝[≠] 0)).mul_isLittleO hid
  refine hm.congr' (Eventually.of_forall fun δ ↦ ?_) (Eventually.of_forall fun δ ↦ ?_)
  · ring
  · exact mul_one (δ ^ 3)

/-- Rational cancellation identity for `ξ₀ ^ 2 * (f₁ / f₀)` in `g₃`: for `ξ₀ ≠ 0` and
`ξ ≠ ξ₀`, with `f₀ = 1 - ξ / ξ₀` and `f₁ = -1 + (ξ₀ + ξ₁) / ξ₀ ^ 2 * ξ`,
`ξ₀ ^ 2 * (f₁ / f₀) = -(ξ₀ ^ 2) + ξ₀ * ξ₁ * (ξ / (ξ₀ - ξ))`. -/
theorem outer_f1_div_f0_eq (ξ₀ ξ₁ ξ : ℝ) (hξ₀ : ξ₀ ≠ 0) (hξ : ξ ≠ ξ₀) :
    let f₀ : ℝ := 1 - ξ / ξ₀
    let f₁ : ℝ := -1 + (ξ₀ + ξ₁) / ξ₀ ^ 2 * ξ
    ξ₀ ^ 2 * (f₁ / f₀) = -(ξ₀ ^ 2) + ξ₀ * ξ₁ * (ξ / (ξ₀ - ξ)) := by
  have hsub1 : ξ₀ - ξ ≠ 0 := sub_ne_zero.2 hξ.symm
  have hsub2 : 1 - ξ / ξ₀ ≠ 0 := by
    intro h
    have hmul : ξ₀ * (1 - ξ / ξ₀) = 0 := by rw [h, mul_zero]
    have h' : ξ₀ - ξ = 0 := by
      calc
        ξ₀ - ξ = ξ₀ * (1 - ξ / ξ₀) := by field_simp [hξ₀]
        _ = 0 := hmul
    exact hsub1 h'
  dsimp only
  field_simp [hξ₀, hsub1, hsub2]
  ring

/-- Exact matching of the singular `(ξ₀ - ξ)⁻¹` and `log(1 - ξ / ξ₀)` terms between `g₃` in the
outer expansion and the inner-outer matching expansion when `ξ₀ = a₁₁` and `ξ₁ = a₁₂`. -/
theorem matching_g3_pole_eq (a₁₁ a₁₂ ξ : ℝ) (ha₁₁ : a₁₁ ≠ 0) (hξ : ξ ≠ a₁₁) :
    let f₀ : ℝ := 1 - ξ / a₁₁
    let f₁ : ℝ := -1 + (a₁₁ + a₁₂) / a₁₁ ^ 2 * ξ
    a₁₁ ^ 2 * (f₁ / f₀) + 2 * a₁₁ * a₁₂ * Real.log f₀ =
      -(a₁₁ ^ 2) + (a₁₁ * (a₁₂ * ξ / (a₁₁ - ξ)) +
        (a₁₂ * a₁₁ + a₁₁ * a₁₂) * Real.log (1 - ξ / a₁₁)) := by
  dsimp only
  rw [outer_f1_div_f0_eq a₁₁ a₁₂ ξ ha₁₁ hξ]
  ring

/-- Unique determination of `(ξ₀, ξ₁, ℓ₀, ℓ₁)` from the inner-outer matching system when
`a₁₁ ≠ 0`. -/
theorem matching_eq_iff (a₁₁ a₁₂ ξ₀ ξ₁ ℓ₀ ℓ₁ : ℝ) (ha₁₁ : a₁₁ ≠ 0) :
    (1 = ξ₀ ^ 2 * ℓ₀ ∧ -1 = ξ₀ ^ 2 * ℓ₁ + 2 * ξ₀ * ξ₁ * ℓ₀ ∧
      a₁₁ * ξ₀ = ξ₀ ^ 2 ∧ a₁₂ * ξ₀ + a₁₁ * ξ₁ = 2 * ξ₀ * ξ₁ ∧ ξ₀ ≠ 0) ↔
    (ξ₀ = xi0Star a₁₁ ∧ ξ₁ = xi1Star a₁₂ ∧
      ℓ₀ = ell0Const a₁₁ ∧ ℓ₁ = ell1Const a₁₁ a₁₂) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, hξ₀⟩
    have hξ₀_eq : ξ₀ = a₁₁ := by
      have hmul : (a₁₁ - ξ₀) * ξ₀ = 0 := by linear_combination h3
      rcases mul_eq_zero.1 hmul with hdiff | h0
      · exact (sub_eq_zero.1 hdiff).symm
      · exact False.elim (hξ₀ h0)
    have hξ₁_eq : ξ₁ = a₁₂ := by
      rw [hξ₀_eq] at h4
      have hmul : a₁₁ * (a₁₂ - ξ₁) = 0 := by linear_combination h4
      rcases mul_eq_zero.1 hmul with h0 | hdiff
      · exact False.elim (ha₁₁ h0)
      · exact (sub_eq_zero.1 hdiff).symm
    have hℓ₀_eq : ℓ₀ = 1 / a₁₁ ^ 2 := by
      rw [hξ₀_eq] at h1
      have ha2 : a₁₁ ^ 2 ≠ 0 := pow_ne_zero 2 ha₁₁
      field_simp [ha2]
      linarith
    have hℓ₁_eq : ℓ₁ = -(1 / a₁₁ ^ 2 + 2 * a₁₂ / a₁₁ ^ 3) := by
      rw [hξ₀_eq, hξ₁_eq, hℓ₀_eq] at h2
      have ha3 : a₁₁ ^ 3 ≠ 0 := pow_ne_zero 3 ha₁₁
      have hclear : a₁₁ ^ 3 * (-1) = a₁₁ ^ 3 * (a₁₁ ^ 2 * ℓ₁ + 2 * a₁₁ * a₁₂ * (1 / a₁₁ ^ 2)) := by
        rw [← h2]
      have hpoly : a₁₁ ^ 2 * (a₁₁ ^ 3 * ℓ₁ + a₁₁ + 2 * a₁₂) = 0 := by
        have hstep : a₁₁ ^ 3 * (a₁₁ ^ 2 * ℓ₁ + 2 * a₁₁ * a₁₂ * (1 / a₁₁ ^ 2)) =
            a₁₁ ^ 5 * ℓ₁ + 2 * a₁₁ ^ 2 * a₁₂ := by
          field_simp [ha₁₁]
        linarith [hclear, hstep]
      have ha2 : a₁₁ ^ 2 ≠ 0 := pow_ne_zero 2 ha₁₁
      have hlin : a₁₁ ^ 3 * ℓ₁ + a₁₁ + 2 * a₁₂ = 0 := (mul_eq_zero.1 hpoly).resolve_left ha2
      field_simp [ha₁₁, ha3]
      linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [xi0Star_apply] using hξ₀_eq
    · simpa [xi1Star_apply] using hξ₁_eq
    · simpa [ell0Const_apply] using hℓ₀_eq
    · simpa [ell1Const_apply] using hℓ₁_eq
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    simp only [ell0Const_apply, ell1Const_apply]
    refine ⟨?_, ?_, ?_, ?_, ha₁₁⟩
    · field_simp [ha₁₁]
    · field_simp [ha₁₁]
      ring
    · ring
    · ring

/-- Simplification of the leading coefficient `etaTwoTermCoeff1 (xi0Star a₁₁) (ell0Const a₁₁)` to
`1` for `0 < a₁₁`. -/
theorem etaTwoTermCoeff1_simplify (a₁₁ : ℝ) (ha₁₁ : 0 < a₁₁) :
    etaTwoTermCoeff1 (xi0Star a₁₁) (ell0Const a₁₁) = 1 := by
  simp only [etaTwoTermCoeff1_apply, xi0Star_apply, ell0Const_apply]
  rw [one_div, Real.sqrt_inv, Real.sqrt_sq ha₁₁.le, mul_inv_cancel₀ ha₁₁.ne']

/-- Simplification of the second coefficient `etaTwoTermCoeff2` to `-(1 / (2 * a₁₁))` (independent
of `a₁₂`) for `a₁₁ ≠ 0`. -/
theorem etaTwoTermCoeff2_simplify (a₁₁ a₁₂ : ℝ) (ha₁₁ : a₁₁ ≠ 0) :
    etaTwoTermCoeff2 (xi0Star a₁₁) (xi1Star a₁₂) (ell0Const a₁₁) (ell1Const a₁₁ a₁₂) =
      -(1 / (2 * a₁₁)) := by
  simp only [etaTwoTermCoeff2_apply, xi0Star_apply, xi1Star_apply, ell0Const_apply, ell1Const_apply]
  field_simp [ha₁₁]
  ring

/-- Combined simplification of both two-term coefficients of $\eta^*$ and $a_1$ for `0 < a₁₁`. -/
theorem etaTwoTermCoeff_simplify (a₁₁ a₁₂ : ℝ) (ha₁₁ : 0 < a₁₁) :
    etaTwoTermCoeff1 (xi0Star a₁₁) (ell0Const a₁₁) = 1 ∧
      etaTwoTermCoeff2 (xi0Star a₁₁) (xi1Star a₁₂) (ell0Const a₁₁) (ell1Const a₁₁ a₁₂) =
        -(1 / (2 * a₁₁)) :=
  ⟨etaTwoTermCoeff1_simplify a₁₁ ha₁₁, etaTwoTermCoeff2_simplify a₁₁ a₁₂ ha₁₁.ne'⟩

/-- Explicit evaluation of `deltaTwoTermCoeff1 (ell0Const √(2 / π))` as `√(π / 2)`. -/
theorem deltaTwoTermCoeff1_a11_eq :
    deltaTwoTermCoeff1 (ell0Const √(2 / Real.pi)) = √(Real.pi / 2) := by
  have hpos : 0 ≤ 2 / Real.pi := div_nonneg zero_le_two Real.pi_pos.le
  simp only [deltaTwoTermCoeff1_apply, ell0Const_apply, Real.sq_sqrt hpos, one_div, inv_div]

/-- Explicit evaluation of `deltaTwoTermCoeff2 (ell1Const a₁₁ a₁₂)` for `a₁₁ = √(2 / π)` and
the printed expression `a₁₂ = (5π - 2 - 2 log 2) / (3 √2 π^(3/2))` (whereas differentiating the
second-order profile `g₂` produces `+2 log 2` in `a₁₂`, shifting the second-order coefficient to
`-((4π - 1 + log 2) / 6)`). -/
theorem deltaTwoTermCoeff2_a11_a12_eq :
    let a₁₁ : ℝ := √(2 / Real.pi)
    let a₁₂ : ℝ := (5 * Real.pi - 2 - 2 * Real.log 2) / (3 * √2 * Real.pi ^ (3 / 2 : ℝ))
    deltaTwoTermCoeff2 (ell1Const a₁₁ a₁₂) = -((4 * Real.pi - 1 - Real.log 2) / 6) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : (√(2 / Real.pi)) ^ 2 = 2 / Real.pi := Real.sq_sqrt (div_nonneg zero_le_two hpi.le)
  have h2sq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hpi32 : Real.pi ^ (3 / 2 : ℝ) = Real.pi * √Real.pi := by
    have h32 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [h32, Real.rpow_add hpi, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hcub : (√(2 / Real.pi)) ^ 3 = 2 * √2 / Real.pi ^ (3 / 2 : ℝ) := by
    calc
      (√(2 / Real.pi)) ^ 3 = (√(2 / Real.pi)) ^ 2 * √(2 / Real.pi) := by ring
      _ = (2 / Real.pi) * (√2 / √Real.pi) := by rw [hsq, Real.sqrt_div zero_le_two]
      _ = 2 * √2 / (Real.pi * √Real.pi) := by ring
      _ = 2 * √2 / Real.pi ^ (3 / 2 : ℝ) := by rw [hpi32]
  dsimp only
  simp only [deltaTwoTermCoeff2_apply, ell1Const_apply]
  rw [hsq, hcub]
  have hpi32_ne : Real.pi ^ (3 / 2 : ℝ) ≠ 0 := by positivity
  have hrt2_ne : √2 ≠ 0 := by positivity
  field_simp [hpi.ne', hpi32_ne, hrt2_ne]
  rw [h2sq]
  ring

/-- Explicit evaluation of `-(1 / (2 * √(2 / π)))` as `-(√π / (2 * √2))`. -/
theorem etaTwoTermCoeff2_a11_eq :
    -(1 / (2 * √(2 / Real.pi))) = -(√Real.pi / (2 * √2)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [Real.sqrt_div zero_le_two]
  have hrt2 : √2 ≠ 0 := by positivity
  have hrtpi : √Real.pi ≠ 0 := by positivity
  field_simp [hrt2, hrtpi]

end AlgebraicMatching

/-! ### 3. Asymptotic Series Inversion (`ε → 0⁺`) -/

section SeriesInversion

private lemma tendsto_log_inv_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ Real.log (1 / ε)) (𝓝[>] 0) atTop := by
  simpa only [one_div, Function.comp_def] using Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

private lemma eventually_pos_log_inv :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < Real.log (1 / ε) :=
  tendsto_log_inv_nhdsGT_zero.eventually_gt_atTop 0

private lemma eventually_inv_log_inv_ne_zero :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, (Real.log (1 / ε))⁻¹ ≠ 0 := by
  filter_upwards [eventually_pos_log_inv] with ε hL_p
  exact inv_ne_zero hL_p.ne'

private lemma tendsto_inv_delta_atTop {δ : ℝ → ℝ} (hδ_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < δ ε)
    (hδ_zero : Tendsto δ (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε ↦ (δ ε)⁻¹) (𝓝[>] 0) atTop :=
  tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hδ_zero, hδ_pos⟩)

private lemma tendsto_rem_div_inv_delta {δ : ℝ → ℝ} {ℓ₀ ℓ₁ : ℝ}
    (hL : (fun ε ↦ Real.log (1 / ε) - (ℓ₀ * (δ ε)⁻¹ ^ 2 + ℓ₁ * (δ ε)⁻¹)) =o[𝓝[>] 0]
      fun ε ↦ (δ ε)⁻¹) :
    Tendsto (fun ε ↦ (Real.log (1 / ε) - (ℓ₀ * (δ ε)⁻¹ ^ 2 + ℓ₁ * (δ ε)⁻¹)) / (δ ε)⁻¹)
      (𝓝[>] 0) (𝓝 0) :=
  hL.tendsto_div_nhds_zero

private lemma tendsto_delta_sq_mul_log {δ : ℝ → ℝ} {ℓ₀ ℓ₁ : ℝ}
    (hδ_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < δ ε) (hδ_zero : Tendsto δ (𝓝[>] 0) (𝓝 0))
    (hL : (fun ε ↦ Real.log (1 / ε) - (ℓ₀ * (δ ε)⁻¹ ^ 2 + ℓ₁ * (δ ε)⁻¹)) =o[𝓝[>] 0]
      fun ε ↦ (δ ε)⁻¹) :
    Tendsto (fun ε ↦ δ ε ^ 2 * Real.log (1 / ε)) (𝓝[>] 0) (𝓝 ℓ₀) := by
  have hrem := tendsto_rem_div_inv_delta hL
  have hlim : Tendsto (fun ε ↦
      ℓ₀ + ℓ₁ * δ ε +
        δ ε * ((Real.log (1 / ε) - (ℓ₀ * (δ ε)⁻¹ ^ 2 + ℓ₁ * (δ ε)⁻¹)) / (δ ε)⁻¹))
      (𝓝[>] 0) (𝓝 (ℓ₀ + ℓ₁ * 0 + 0 * 0)) :=
    (tendsto_const_nhds.add (hδ_zero.const_mul ℓ₁)).add (hδ_zero.mul hrem)
  rw [mul_zero, add_zero, mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hδ_pos] with ε hε
  have hne : δ ε ≠ 0 := hε.ne'
  field_simp [hne]
  ring

/-- Leading-order asymptotic relation `δ(ε) * √(log (1 / ε)) → √ℓ₀` as `ε → 0⁺`. -/
theorem tendsto_delta_mul_sqrt_log {δ : ℝ → ℝ} {ℓ₀ ℓ₁ : ℝ} (hℓ₀ : 0 < ℓ₀)
    (hδ_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < δ ε) (hδ_zero : Tendsto δ (𝓝[>] 0) (𝓝 0))
    (hL : (fun ε ↦ Real.log (1 / ε) - (ℓ₀ * (δ ε)⁻¹ ^ 2 + ℓ₁ * (δ ε)⁻¹)) =o[𝓝[>] 0]
      fun ε ↦ (δ ε)⁻¹) :
    Tendsto (fun ε ↦ δ ε * √(Real.log (1 / ε))) (𝓝[>] 0) (𝓝 √ℓ₀) := by
  have hsq : Tendsto (fun ε ↦ δ ε ^ 2 * Real.log (1 / ε)) (𝓝[>] 0) (𝓝 ℓ₀) :=
    tendsto_delta_sq_mul_log hδ_pos hδ_zero hL
  have hsqrt : Tendsto (fun ε ↦ √(δ ε ^ 2 * Real.log (1 / ε))) (𝓝[>] 0) (𝓝 √ℓ₀) :=
    (Real.hasDerivAt_sqrt hℓ₀.ne').continuousAt.tendsto.comp hsq
  refine hsqrt.congr' ?_
  filter_upwards [hδ_pos, eventually_pos_log_inv] with ε hδ _
  rw [Real.sqrt_mul (sq_nonneg (δ ε)), Real.sqrt_sq hδ.le]

/-- Second-order limit `log (1 / ε) * (δ(ε) - √ℓ₀ * (log (1 / ε)) ^ (-1 / 2)) → ℓ₁ / 2` as
`ε → 0⁺`. -/
theorem tendsto_log_mul_delta_sub {δ : ℝ → ℝ} {ℓ₀ ℓ₁ : ℝ} (hℓ₀ : 0 < ℓ₀)
    (hδ_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < δ ε) (hδ_zero : Tendsto δ (𝓝[>] 0) (𝓝 0))
    (hL : (fun ε ↦ Real.log (1 / ε) - (ℓ₀ * (δ ε)⁻¹ ^ 2 + ℓ₁ * (δ ε)⁻¹)) =o[𝓝[>] 0]
      fun ε ↦ (δ ε)⁻¹) :
    Tendsto (fun ε ↦ Real.log (1 / ε) * (δ ε - √ℓ₀ * (Real.log (1 / ε)) ^ (-(1 / 2 : ℝ))))
      (𝓝[>] 0) (𝓝 (ℓ₁ / 2)) := by
  have hs : Tendsto (fun ε ↦ δ ε * √(Real.log (1 / ε))) (𝓝[>] 0) (𝓝 √ℓ₀) :=
    tendsto_delta_mul_sqrt_log hℓ₀ hδ_pos hδ_zero hL
  have hrem := tendsto_rem_div_inv_delta hL
  have hnum :
      Tendsto (fun ε ↦
          δ ε * √(Real.log (1 / ε)) *
            (ℓ₁ + (Real.log (1 / ε) - (ℓ₀ * (δ ε)⁻¹ ^ 2 + ℓ₁ * (δ ε)⁻¹)) / (δ ε)⁻¹))
        (𝓝[>] 0) (𝓝 (√ℓ₀ * (ℓ₁ + 0))) :=
    hs.mul (tendsto_const_nhds.add hrem)
  have hden : Tendsto (fun ε ↦ δ ε * √(Real.log (1 / ε)) + √ℓ₀) (𝓝[>] 0) (𝓝 (√ℓ₀ + √ℓ₀)) :=
    hs.add tendsto_const_nhds
  have hden_ne : √ℓ₀ + √ℓ₀ ≠ 0 := by
    have hsqrt_pos : 0 < √ℓ₀ := Real.sqrt_pos.2 hℓ₀
    linarith
  have hdiv :
      Tendsto (fun ε ↦
          (δ ε * √(Real.log (1 / ε)) *
              (ℓ₁ + (Real.log (1 / ε) - (ℓ₀ * (δ ε)⁻¹ ^ 2 + ℓ₁ * (δ ε)⁻¹)) / (δ ε)⁻¹)) /
            (δ ε * √(Real.log (1 / ε)) + √ℓ₀))
        (𝓝[>] 0) (𝓝 ((√ℓ₀ * (ℓ₁ + 0)) / (√ℓ₀ + √ℓ₀))) :=
    hnum.div hden hden_ne
  have hlim_eq : (√ℓ₀ * (ℓ₁ + 0)) / (√ℓ₀ + √ℓ₀) = ℓ₁ / 2 := by
    have hsqrt_ne : √ℓ₀ ≠ 0 := (Real.sqrt_pos.2 hℓ₀).ne'
    field_simp [hsqrt_ne]
    ring
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hδ_pos, eventually_pos_log_inv] with ε hδ_p hL_p
  have hsqrtL_ne : √(Real.log (1 / ε)) ≠ 0 := (Real.sqrt_pos.2 hL_p).ne'
  have hden_pos : δ ε * √(Real.log (1 / ε)) + √ℓ₀ ≠ 0 := by
    have h1 : 0 < δ ε * √(Real.log (1 / ε)) := mul_pos hδ_p (Real.sqrt_pos.2 hL_p)
    have h2 : 0 < √ℓ₀ := Real.sqrt_pos.2 hℓ₀
    linarith
  have hrpow : (Real.log (1 / ε)) ^ (-(1 / 2 : ℝ)) = (√(Real.log (1 / ε)))⁻¹ := by
    rw [Real.rpow_neg hL_p.le, Real.sqrt_eq_rpow]
  have hL_sq : (√(Real.log (1 / ε))) ^ 2 = Real.log (1 / ε) := Real.sq_sqrt hL_p.le
  have hℓ₀_sq : (√ℓ₀) ^ 2 = ℓ₀ := Real.sq_sqrt hℓ₀.le
  have hδ_ne : δ ε ≠ 0 := hδ_p.ne'
  rw [hrpow]
  refine (div_eq_iff hden_pos).2 ?_
  calc
    δ ε * √(Real.log (1 / ε)) *
        (ℓ₁ + (Real.log (1 / ε) - (ℓ₀ * (δ ε)⁻¹ ^ 2 + ℓ₁ * (δ ε)⁻¹)) / (δ ε)⁻¹)
      = √(Real.log (1 / ε)) * (δ ε ^ 2 * Real.log (1 / ε) - ℓ₀) := by
        field_simp [hδ_ne]
        ring
    _ = √(Real.log (1 / ε)) * ((δ ε * √(Real.log (1 / ε))) ^ 2 - (√ℓ₀) ^ 2) := by
        rw [mul_pow, hL_sq, hℓ₀_sq]
    _ = Real.log (1 / ε) * (δ ε - √ℓ₀ * (√(Real.log (1 / ε)))⁻¹) *
          (δ ε * √(Real.log (1 / ε)) + √ℓ₀) := by
        have hmul :
            √(Real.log (1 / ε)) * (δ ε * √(Real.log (1 / ε)) - √ℓ₀) =
              Real.log (1 / ε) * (δ ε - √ℓ₀ * (√(Real.log (1 / ε)))⁻¹) := by
          field_simp [hsqrtL_ne]
          rw [Real.sq_sqrt (by simpa only [one_div] using hL_p.le)]
          ring
        calc
          √(Real.log (1 / ε)) * ((δ ε * √(Real.log (1 / ε))) ^ 2 - (√ℓ₀) ^ 2)
            = √(Real.log (1 / ε)) * (δ ε * √(Real.log (1 / ε)) - √ℓ₀) *
                (δ ε * √(Real.log (1 / ε)) + √ℓ₀) := by ring
          _ = Real.log (1 / ε) * (δ ε - √ℓ₀ * (√(Real.log (1 / ε)))⁻¹) *
                (δ ε * √(Real.log (1 / ε)) + √ℓ₀) := by rw [hmul]

/-- Two-term asymptotic series inversion for `δ(ε)` as `ε → 0⁺`:
`δ(ε) - (√ℓ₀ * (log (1 / ε)) ^ (-1 / 2) + (ℓ₁ / 2) * (log (1 / ε))⁻¹) = o((log (1 / ε))⁻¹)`. -/
theorem isLittleO_twoTerm_inversion_delta {δ : ℝ → ℝ} {ℓ₀ ℓ₁ : ℝ} (hℓ₀ : 0 < ℓ₀)
    (hδ_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < δ ε) (hδ_zero : Tendsto δ (𝓝[>] 0) (𝓝 0))
    (hL : (fun ε ↦ Real.log (1 / ε) - (ℓ₀ * (δ ε)⁻¹ ^ 2 + ℓ₁ * (δ ε)⁻¹)) =o[𝓝[>] 0]
      fun ε ↦ (δ ε)⁻¹) :
    (fun ε ↦ δ ε - (√ℓ₀ * (Real.log (1 / ε)) ^ (-(1 / 2 : ℝ)) +
      (ℓ₁ / 2) * (Real.log (1 / ε))⁻¹)) =o[𝓝[>] 0] fun ε ↦ (Real.log (1 / ε))⁻¹ := by
  have hlim :
      Tendsto (fun ε ↦ (δ ε - √ℓ₀ * (Real.log (1 / ε)) ^ (-(1 / 2 : ℝ))) / (Real.log (1 / ε))⁻¹)
        (𝓝[>] 0) (𝓝 (ℓ₁ / 2)) := by
    simpa only [div_inv_eq_mul, mul_comm] using tendsto_log_mul_delta_sub hℓ₀ hδ_pos hδ_zero hL
  have hlo := (isLittleO_sub_mul_iff_tendsto_div eventually_inv_log_inv_ne_zero).2 hlim
  refine hlo.congr' ?_ EventuallyEq.rfl
  filter_upwards with ε
  ring

private lemma isLittleO_delta_sq_sub_ell0_mul_inv_log {δ : ℝ → ℝ} {ℓ₀ ℓ₁ : ℝ}
    (hδ_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < δ ε) (hδ_zero : Tendsto δ (𝓝[>] 0) (𝓝 0))
    (hL : (fun ε ↦ Real.log (1 / ε) - (ℓ₀ * (δ ε)⁻¹ ^ 2 + ℓ₁ * (δ ε)⁻¹)) =o[𝓝[>] 0]
      fun ε ↦ (δ ε)⁻¹) :
    (fun ε ↦ δ ε ^ 2 - ℓ₀ * (Real.log (1 / ε))⁻¹) =o[𝓝[>] 0] fun ε ↦ (Real.log (1 / ε))⁻¹ := by
  have hsq : Tendsto (fun ε ↦ δ ε ^ 2 * Real.log (1 / ε)) (𝓝[>] 0) (𝓝 ℓ₀) :=
    tendsto_delta_sq_mul_log hδ_pos hδ_zero hL
  have hlim : Tendsto (fun ε ↦ δ ε ^ 2 / (Real.log (1 / ε))⁻¹) (𝓝[>] 0) (𝓝 ℓ₀) := by
    simpa only [div_inv_eq_mul] using hsq
  exact (isLittleO_sub_mul_iff_tendsto_div eventually_inv_log_inv_ne_zero).2 hlim

/-- Two-term asymptotic series inversion for `a₁(ε) = a₁₁ * δ(ε) + a₁₂ * δ(ε) ^ 2 + o(δ(ε) ^ 2)`
as `ε → 0⁺`, showing that `a₁₁` and `a₁₂` cancel to yield `(log (1 / ε)) ^ (-1 / 2) -
(1 / (2 * a₁₁)) * (log (1 / ε))⁻¹ + o((log (1 / ε))⁻¹)`. -/
theorem isLittleO_twoTerm_inversion_a1 {δ a₁ : ℝ → ℝ} {a₁₁ a₁₂ ℓ₀ ℓ₁ : ℝ}
    (ha₁₁ : 0 < a₁₁) (hℓ₀ : ℓ₀ = ell0Const a₁₁) (hℓ₁ : ℓ₁ = ell1Const a₁₁ a₁₂)
    (hδ_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < δ ε) (hδ_zero : Tendsto δ (𝓝[>] 0) (𝓝 0))
    (hL : (fun ε ↦ Real.log (1 / ε) - (ℓ₀ * (δ ε)⁻¹ ^ 2 + ℓ₁ * (δ ε)⁻¹)) =o[𝓝[>] 0]
      fun ε ↦ (δ ε)⁻¹)
    (ha₁ : (fun ε ↦ a₁ ε - (a₁₁ * δ ε + a₁₂ * δ ε ^ 2)) =o[𝓝[>] 0] fun ε ↦ δ ε ^ 2) :
    (fun ε ↦ a₁ ε - ((Real.log (1 / ε)) ^ (-(1 / 2 : ℝ)) -
      (1 / (2 * a₁₁)) * (Real.log (1 / ε))⁻¹)) =o[𝓝[>] 0] fun ε ↦ (Real.log (1 / ε))⁻¹ := by
  have hℓ₀_pos : 0 < ℓ₀ := by
    rw [hℓ₀, ell0Const_apply]
    exact div_pos one_pos (sq_pos_of_pos ha₁₁)
  have hdelta_inv := isLittleO_twoTerm_inversion_delta hℓ₀_pos hδ_pos hδ_zero hL
  have hterm1 := hdelta_inv.const_mul_left a₁₁
  have hsq_sub := isLittleO_delta_sq_sub_ell0_mul_inv_log hδ_pos hδ_zero hL
  have hterm2 := hsq_sub.const_mul_left a₁₂
  have hsq_bigO : (fun ε ↦ δ ε ^ 2) =O[𝓝[>] 0] fun ε ↦ (Real.log (1 / ε))⁻¹ := by
    have hsq_lim : Tendsto (fun ε ↦ δ ε ^ 2 / (Real.log (1 / ε))⁻¹) (𝓝[>] 0) (𝓝 ℓ₀) := by
      simpa only [div_inv_eq_mul] using tendsto_delta_sq_mul_log hδ_pos hδ_zero hL
    have hdiv_bigO := hsq_lim.isBigO_one ℝ
    have hmul_bigO := hdiv_bigO.mul (isBigO_refl (fun ε ↦ (Real.log (1 / ε))⁻¹) (𝓝[>] 0))
    refine hmul_bigO.congr' ?_ (Eventually.of_forall fun ε ↦ by ring)
    filter_upwards [eventually_inv_log_inv_ne_zero] with ε hε
    rw [div_mul_cancel₀ _ hε]
  have hterm3 :
      (fun ε ↦ a₁ ε - (a₁₁ * δ ε + a₁₂ * δ ε ^ 2)) =o[𝓝[>] 0] fun ε ↦ (Real.log (1 / ε))⁻¹ :=
    ha₁.trans_isBigO hsq_bigO
  have hsum := (hterm1.add hterm2).add hterm3
  have hc1 : a₁₁ * √ℓ₀ = 1 := by
    rw [hℓ₀]
    simpa [etaTwoTermCoeff1_apply, xi0Star_apply] using etaTwoTermCoeff1_simplify a₁₁ ha₁₁
  have hc2 : a₁₁ * (ℓ₁ / 2) + a₁₂ * ℓ₀ = -(1 / (2 * a₁₁)) := by
    rw [hℓ₀, hℓ₁]
    simpa [etaTwoTermCoeff2_apply, xi0Star_apply, xi1Star_apply, mul_div_assoc] using
      etaTwoTermCoeff2_simplify a₁₁ a₁₂ ha₁₁.ne'
  refine hsum.congr' ?_ EventuallyEq.rfl
  filter_upwards with ε
  calc
    a₁₁ * (δ ε - (√ℓ₀ * (Real.log (1 / ε)) ^ (-(1 / 2 : ℝ)) + (ℓ₁ / 2) * (Real.log (1 / ε))⁻¹)) +
        a₁₂ * (δ ε ^ 2 - ℓ₀ * (Real.log (1 / ε))⁻¹) + (a₁ ε - (a₁₁ * δ ε + a₁₂ * δ ε ^ 2))
      = a₁ ε - ((a₁₁ * √ℓ₀) * (Real.log (1 / ε)) ^ (-(1 / 2 : ℝ)) +
          (a₁₁ * (ℓ₁ / 2) + a₁₂ * ℓ₀) * (Real.log (1 / ε))⁻¹) := by ring
    _ = a₁ ε - ((Real.log (1 / ε)) ^ (-(1 / 2 : ℝ)) -
          (1 / (2 * a₁₁)) * (Real.log (1 / ε))⁻¹) := by
        rw [hc1, hc2]
        ring

/-- Two-term asymptotic series inversion for `η*(ε) = δ(ε) * ξ*(ε)` when
`ξ*(ε) = a₁₁ + a₁₂ * δ(ε) + o(δ(ε))` as `ε → 0⁺`. -/
theorem isLittleO_twoTerm_inversion_etaStar {δ ξStar : ℝ → ℝ} {a₁₁ a₁₂ ℓ₀ ℓ₁ : ℝ}
    (ha₁₁ : 0 < a₁₁) (hℓ₀ : ℓ₀ = ell0Const a₁₁) (hℓ₁ : ℓ₁ = ell1Const a₁₁ a₁₂)
    (hδ_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < δ ε) (hδ_zero : Tendsto δ (𝓝[>] 0) (𝓝 0))
    (hL : (fun ε ↦ Real.log (1 / ε) - (ℓ₀ * (δ ε)⁻¹ ^ 2 + ℓ₁ * (δ ε)⁻¹)) =o[𝓝[>] 0]
      fun ε ↦ (δ ε)⁻¹)
    (hξ : (fun ε ↦ ξStar ε - (a₁₁ + a₁₂ * δ ε)) =o[𝓝[>] 0] δ) :
    (fun ε ↦ δ ε * ξStar ε - ((Real.log (1 / ε)) ^ (-(1 / 2 : ℝ)) -
      (1 / (2 * a₁₁)) * (Real.log (1 / ε))⁻¹)) =o[𝓝[>] 0] fun ε ↦ (Real.log (1 / ε))⁻¹ := by
  have ha₁ : (fun ε ↦ δ ε * ξStar ε - (a₁₁ * δ ε + a₁₂ * δ ε ^ 2)) =o[𝓝[>] 0]
      fun ε ↦ δ ε ^ 2 := by
    have hmul := (isBigO_refl δ (𝓝[>] 0)).mul_isLittleO hξ
    refine hmul.congr' ?_ (Eventually.of_forall fun ε ↦ (sq (δ ε)).symm)
    filter_upwards with ε
    ring
  exact isLittleO_twoTerm_inversion_a1 ha₁₁ hℓ₀ hℓ₁ hδ_pos hδ_zero hL ha₁

private lemma inv_sub_twoTerm_identity {s b u : ℝ} (hu : u ≠ 0) (hs : s + b / 2 * u ≠ 0) :
    -(b ^ 2 / 4) / (s + b / 2 * u) ^ 2 =
      u⁻¹ ^ 2 - (s ^ 2 * (u * (s + b / 2 * u))⁻¹ ^ 2 + b * (u * (s + b / 2 * u))⁻¹) := by
  have hs2 : s * 2 + b * u ≠ 0 := fun h ↦ hs (by linarith)
  field_simp [hu, hs, hs2]
  ring

/-- Joint non-vacuity witness for the asymptotic inversion hypotheses: for any `a₁₁ > 0` and
`a₁₂ : ℝ`, setting `ℓ₀ = ell0Const a₁₁`, `ℓ₁ = ell1Const a₁₁ a₁₂`, and choosing the exact
two-term asymptotic profiles `δ`, `ξStar`, and `a₁` satisfies all hypotheses of
`tendsto_delta_mul_sqrt_log`, `tendsto_log_mul_delta_sub`, `isLittleO_twoTerm_inversion_delta`,
`isLittleO_twoTerm_inversion_etaStar`, and `isLittleO_twoTerm_inversion_a1`. -/
theorem exists_twoTerm_inversion_witness (a₁₁ a₁₂ : ℝ) (ha₁₁ : 0 < a₁₁) :
    let ℓ₀ := ell0Const a₁₁
    let ℓ₁ := ell1Const a₁₁ a₁₂
    let δ : ℝ → ℝ := fun ε ↦ √ℓ₀ * (Real.log (1 / ε)) ^ (-(1 / 2 : ℝ)) +
      (ℓ₁ / 2) * (Real.log (1 / ε))⁻¹
    let ξStar : ℝ → ℝ := fun ε ↦ a₁₁ + a₁₂ * δ ε
    let a₁ : ℝ → ℝ := fun ε ↦ a₁₁ * δ ε + a₁₂ * δ ε ^ 2
    0 < ℓ₀ ∧
      (∀ᶠ ε in 𝓝[>] 0, 0 < δ ε) ∧
      Tendsto δ (𝓝[>] 0) (𝓝 0) ∧
      (fun ε ↦ Real.log (1 / ε) - (ℓ₀ * (δ ε)⁻¹ ^ 2 + ℓ₁ * (δ ε)⁻¹)) =o[𝓝[>] 0]
        (fun ε ↦ (δ ε)⁻¹) ∧
      (fun ε ↦ ξStar ε - (a₁₁ + a₁₂ * δ ε)) =o[𝓝[>] 0] δ ∧
      (fun ε ↦ a₁ ε - (a₁₁ * δ ε + a₁₂ * δ ε ^ 2)) =o[𝓝[>] 0] fun ε ↦ δ ε ^ 2 := by
  let ℓ₀ := ell0Const a₁₁
  let ℓ₁ := ell1Const a₁₁ a₁₂
  let δ : ℝ → ℝ := fun ε ↦ √ℓ₀ * (Real.log (1 / ε)) ^ (-(1 / 2 : ℝ)) +
    (ℓ₁ / 2) * (Real.log (1 / ε))⁻¹
  have hℓ₀_pos : 0 < ℓ₀ := by
    dsimp [ℓ₀, ell0Const_apply]
    exact div_pos one_pos (sq_pos_of_pos ha₁₁)
  have hu_tend : Tendsto (fun ε : ℝ ↦ (Real.log (1 / ε)) ^ (-(1 / 2 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    exact h1.comp tendsto_log_inv_nhdsGT_zero
  have hinv_tend : Tendsto (fun ε : ℝ ↦ (Real.log (1 / ε))⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_log_inv_nhdsGT_zero
  have hδ_zero : Tendsto δ (𝓝[>] 0) (𝓝 0) := by
    simpa [δ] using (hu_tend.const_mul √ℓ₀).add (hinv_tend.const_mul (ℓ₁ / 2))
  have hfac_tend : Tendsto (fun ε : ℝ ↦ √ℓ₀ + (ℓ₁ / 2) * (Real.log (1 / ε)) ^ (-(1 / 2 : ℝ)))
      (𝓝[>] 0) (𝓝 √ℓ₀) := by
    simpa using tendsto_const_nhds.add (hu_tend.const_mul (ℓ₁ / 2))
  have hsqrt_pos : 0 < √ℓ₀ := Real.sqrt_pos.2 hℓ₀_pos
  have hfac_pos : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 < √ℓ₀ + (ℓ₁ / 2) * (Real.log (1 / ε)) ^ (-(1 / 2 : ℝ)) :=
    hfac_tend.eventually (Ioi_mem_nhds hsqrt_pos)
  have hδ_pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < δ ε := by
    filter_upwards [eventually_pos_log_inv, hfac_pos] with ε hL_p hfac_p
    have hu_p : 0 < (Real.log (1 / ε)) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_pos_of_pos hL_p _
    have hrew : δ ε = (Real.log (1 / ε)) ^ (-(1 / 2 : ℝ)) *
        (√ℓ₀ + (ℓ₁ / 2) * (Real.log (1 / ε)) ^ (-(1 / 2 : ℝ))) := by
      have hsq : ((Real.log (1 / ε)) ^ (-(1 / 2 : ℝ))) ^ 2 = (Real.log (1 / ε))⁻¹ := by
        rw [Real.rpow_neg hL_p.le, ← Real.sqrt_eq_rpow, inv_pow, Real.sq_sqrt hL_p.le]
      dsimp only [δ]
      rw [← hsq]
      ring
    rw [hrew]
    exact mul_pos hu_p hfac_p
  have hinv_δ_atTop : Tendsto (fun ε ↦ (δ ε)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_delta_atTop hδ_pos hδ_zero
  have hrem_tend :
      Tendsto (fun ε ↦ Real.log (1 / ε) - (ℓ₀ * (δ ε)⁻¹ ^ 2 + ℓ₁ * (δ ε)⁻¹))
        (𝓝[>] 0) (𝓝 (-(ℓ₁ ^ 2 / 4) / ℓ₀)) := by
    have hlim :
        Tendsto (fun ε : ℝ ↦
            -(ℓ₁ ^ 2 / 4) / (√ℓ₀ + (ℓ₁ / 2) * (Real.log (1 / ε)) ^ (-(1 / 2 : ℝ))) ^ 2)
          (𝓝[>] 0) (𝓝 (-(ℓ₁ ^ 2 / 4) / (√ℓ₀) ^ 2)) :=
      tendsto_const_nhds.div (hfac_tend.pow 2) (pow_ne_zero 2 hsqrt_pos.ne')
    rw [Real.sq_sqrt hℓ₀_pos.le] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_pos_log_inv, hfac_pos] with ε hL_p hfac_p
    set u : ℝ := (Real.log (1 / ε)) ^ (-(1 / 2 : ℝ))
    have hu_p : 0 < u := Real.rpow_pos_of_pos hL_p _
    have hu_ne : u ≠ 0 := hu_p.ne'
    have hL_eq : Real.log (1 / ε) = u⁻¹ ^ 2 := by
      dsimp only [u]
      rw [Real.rpow_neg hL_p.le, inv_inv, ← Real.sqrt_eq_rpow, Real.sq_sqrt hL_p.le]
    have hδ_eq : δ ε = u * (√ℓ₀ + (ℓ₁ / 2) * u) := by
      have hsq : u ^ 2 = (Real.log (1 / ε))⁻¹ := by
        dsimp only [u]
        rw [Real.rpow_neg hL_p.le, ← Real.sqrt_eq_rpow, inv_pow, Real.sq_sqrt hL_p.le]
      dsimp only [δ]
      rw [← hsq]
      ring
    rw [hL_eq, hδ_eq, inv_sub_twoTerm_identity hu_ne hfac_p.ne', Real.sq_sqrt hℓ₀_pos.le]
  have hL_o :
      (fun ε ↦ Real.log (1 / ε) - (ℓ₀ * (δ ε)⁻¹ ^ 2 + ℓ₁ * (δ ε)⁻¹)) =o[𝓝[>] 0]
        fun ε ↦ (δ ε)⁻¹ := by
    refine (hrem_tend.isBigO_one ℝ).trans_isLittleO ?_
    rw [isLittleO_const_left]
    right
    exact (tendsto_norm_atTop_atTop.comp hinv_δ_atTop)
  refine ⟨hℓ₀_pos, hδ_pos, hδ_zero, hL_o, ?_, ?_⟩
  · simp
  · simp

end SeriesInversion

end Papers.arxiv_2606_15228
