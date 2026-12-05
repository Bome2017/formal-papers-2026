module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew P. Grace, David Richter,
   "Development and application of a multiphase Lagrangian structure function model in
   anisotropic turbulence", arXiv:2607.03455 (v1), https://arxiv.org/abs/2607.03455. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03455.Defs
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Phase-Space Moment Regularity and Zeroth-Moment Conservation

Provides dominated spatial differentiation and velocity-slice integration-by-parts calculus
lemmas for `IsMasterPDERegularAt`, and proves the zeroth-moment conservation PDE
`∂_z (ϱ ⟨w⟩) + r⁻¹ ∂_r (r ϱ ⟨ω_∥⟩) = 0` from `IsSteadyMasterPDE` under standard Lean axioms.

## Source correspondence
- `appendix1.tex` (lines 20–36): zeroth-moment conservation
  equation `\eqref{zeroth}` derived from the steady master PDE.
-/

public section
noncomputable section

namespace Papers.arxiv_2607_03455

open MeasureTheory Filter
open scoped Topology

/-! ### Phase-Space Integration and Differentiation Infrastructure -/

private theorem momentWeight_pos (ξ : ℝ × ℝ × ℝ) :
    0 < (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 3 := by
  have h1 : (0 : ℝ) < 1 + |ξ.1| + |ξ.2.1| + |ξ.2.2| := by positivity
  exact pow_pos h1 3

private theorem momentWeight_continuous :
    Continuous (fun ξ : ℝ × ℝ × ℝ ↦ 1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) :=
  ((continuous_const.add (continuous_abs.comp continuous_fst)).add
    (continuous_abs.comp (continuous_fst.comp continuous_snd))).add
    (continuous_abs.comp (continuous_snd.comp continuous_snd))

private theorem integrable_poly_of_B {B : ℝ × ℝ × ℝ → ℝ}
    (hB : Integrable (fun ξ : ℝ × ℝ × ℝ ↦ (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 3 * B ξ))
    (hBnn : ∀ ξ : ℝ × ℝ × ℝ, 0 ≤ B ξ) (C : ℝ) (hC : 0 ≤ C) (k : ℕ) (hk : k ≤ 3)
    {f : ℝ × ℝ × ℝ → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hf_le : ∀ ξ : ℝ × ℝ × ℝ, ‖f ξ‖ ≤ C * (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ k * B ξ) :
    Integrable f := by
  refine (hB.const_mul C).mono hf_meas ?_
  filter_upwards with ξ
  have hS : 1 ≤ 1 + |ξ.1| + |ξ.2.1| + |ξ.2.2| := by
    linarith [abs_nonneg ξ.1, abs_nonneg ξ.2.1, abs_nonneg ξ.2.2]
  have hpow : (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ k ≤
      (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 3 :=
    pow_le_pow_right₀ hS hk
  have h1 : ‖f ξ‖ ≤ C * ((1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 3 * B ξ) := by
    calc
      ‖f ξ‖ ≤ C * (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ k * B ξ := hf_le ξ
      _ = C * ((1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ k * B ξ) := by ring
      _ ≤ C * ((1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 3 * B ξ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (hBnn ξ)) hC
  have h2 : 0 ≤ C * ((1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 3 * B ξ) :=
    mul_nonneg hC (mul_nonneg (momentWeight_pos ξ).le (hBnn ξ))
  rwa [Real.norm_of_nonneg h2]

private theorem integrable_bound_pow {B : ℝ × ℝ × ℝ → ℝ}
    (hB : Integrable (fun ξ : ℝ × ℝ × ℝ ↦ (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 3 * B ξ))
    (hBnn : ∀ ξ : ℝ × ℝ × ℝ, 0 ≤ B ξ) (k : ℕ) (hk : k ≤ 3) :
    Integrable (fun ξ : ℝ × ℝ × ℝ ↦ (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ k * B ξ) := by
  have hBmeas : AEStronglyMeasurable B volume := by
    have hdiv : (fun ξ : ℝ × ℝ × ℝ ↦
        ((1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 3 * B ξ) /
          (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 3) = B := by
      ext ξ
      exact mul_div_cancel_left₀ _ (momentWeight_pos ξ).ne'
    rw [← hdiv]
    exact hB.aestronglyMeasurable.div₀ (momentWeight_continuous.pow 3).aestronglyMeasurable
  refine integrable_poly_of_B hB hBnn 1 zero_le_one k hk
    ((momentWeight_continuous.pow k).aestronglyMeasurable.mul hBmeas) fun ξ ↦ ?_
  have hnn : 0 ≤ (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ k * B ξ :=
    mul_nonneg (by positivity) (hBnn ξ)
  rw [Real.norm_of_nonneg hnn, one_mul]

private theorem hasDerivAt_integral_Q_poly {Q Q' : ℝ → ℝ × ℝ × ℝ → ℝ} {B : ℝ × ℝ × ℝ → ℝ}
    {x₀ δ : ℝ} (hδ : 0 < δ)
    (hB : Integrable (fun ξ : ℝ × ℝ × ℝ ↦ (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 3 * B ξ))
    (hreg : ∀ x ∈ Metric.ball x₀ δ,
      AEStronglyMeasurable (Q x) volume ∧
      AEStronglyMeasurable (Q' x) volume ∧
      (∀ ξ : ℝ × ℝ × ℝ,
        ‖Q x ξ‖ ≤ B ξ ∧ ‖Q' x ξ‖ ≤ B ξ ∧ HasDerivAt (fun s ↦ Q s ξ) (Q' x ξ) x))
    (m : ℝ × ℝ × ℝ → ℝ) (hm_meas : AEStronglyMeasurable m volume)
    (C : ℝ) (hC : 0 ≤ C) (k : ℕ) (hk : k ≤ 3)
    (hm_le : ∀ ξ : ℝ × ℝ × ℝ, |m ξ| ≤ C * (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ k) :
    HasDerivAt (fun x ↦ ∫ ξ : ℝ × ℝ × ℝ, m ξ * Q x ξ)
      (∫ ξ : ℝ × ℝ × ℝ, m ξ * Q' x₀ ξ) x₀ := by
  have hx₀ : x₀ ∈ Metric.ball x₀ δ := Metric.mem_ball_self hδ
  have hBnn : ∀ ξ : ℝ × ℝ × ℝ, 0 ≤ B ξ := fun ξ ↦
    (norm_nonneg (Q x₀ ξ)).trans ((hreg x₀ hx₀).2.2 ξ).1
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun ξ ↦ m ξ * Q x ξ) volume :=
    Filter.Eventually.mono (Metric.ball_mem_nhds x₀ hδ) fun x hx ↦ hm_meas.mul (hreg x hx).1
  have hbound_int :
      Integrable (fun ξ : ℝ × ℝ × ℝ ↦ C * ((1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ k * B ξ)) :=
    (integrable_bound_pow hB hBnn k hk).const_mul C
  have hF_int : Integrable (fun ξ ↦ m ξ * Q x₀ ξ) := by
    refine hbound_int.mono (hm_meas.mul (hreg x₀ hx₀).1) ?_
    filter_upwards with ξ
    rw [Real.norm_eq_abs, abs_mul,
      Real.norm_of_nonneg (mul_nonneg hC (mul_nonneg (by positivity) (hBnn _)))]
    calc
      |m ξ| * |Q x₀ ξ| ≤ (C * (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ k) * B ξ :=
        mul_le_mul (hm_le ξ) ((hreg x₀ hx₀).2.2 ξ).1 (abs_nonneg _)
          (mul_nonneg hC (by positivity))
      _ = C * ((1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ k * B ξ) := by ring
  have hF'_meas : AEStronglyMeasurable (fun ξ ↦ m ξ * Q' x₀ ξ) volume :=
    hm_meas.mul (hreg x₀ hx₀).2.1
  have h_bound : ∀ᵐ ξ ∂volume, ∀ x ∈ Metric.ball x₀ δ,
      ‖m ξ * Q' x ξ‖ ≤ C * ((1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ k * B ξ) := by
    refine Filter.Eventually.of_forall fun ξ x hx ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |m ξ| * |Q' x ξ| ≤ (C * (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ k) * B ξ :=
        mul_le_mul (hm_le ξ) ((hreg x hx).2.2 ξ).2.1 (abs_nonneg _)
          (mul_nonneg hC (by positivity))
      _ = C * ((1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ k * B ξ) := by ring
  have h_diff : ∀ᵐ ξ ∂volume, ∀ x ∈ Metric.ball x₀ δ,
      HasDerivAt (fun s ↦ m ξ * Q s ξ) (m ξ * Q' x ξ) x :=
    Filter.Eventually.of_forall fun ξ x hx ↦ ((hreg x hx).2.2 ξ).2.2.const_mul (m ξ)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x₀ hδ)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2

/-- Bound `|velW ξ| ≤ 1 + |w| + |ω_∥| + |ω_z|`. -/
theorem abs_velW_le (ξ : ℝ × ℝ × ℝ) :
    |velW ξ| ≤ 1 + |ξ.1| + |ξ.2.1| + |ξ.2.2| := by
  rw [velW_apply]
  linarith [abs_nonneg ξ.2.1, abs_nonneg ξ.2.2]

/-- Bound `|velPar ξ| ≤ 1 + |w| + |ω_∥| + |ω_z|`. -/
theorem abs_velPar_le (ξ : ℝ × ℝ × ℝ) :
    |velPar ξ| ≤ 1 + |ξ.1| + |ξ.2.1| + |ξ.2.2| := by
  rw [velPar_apply]
  linarith [abs_nonneg ξ.1, abs_nonneg ξ.2.2]

/-- Bound `|velComp c ξ| ≤ 1 + |w| + |ω_∥| + |ω_z|`. -/
theorem abs_velComp_le (c : SFComp) (ξ : ℝ × ℝ × ℝ) :
    |velComp c ξ| ≤ 1 + |ξ.1| + |ξ.2.1| + |ξ.2.2| := by
  cases c <;> simp only [velComp_par, velComp_vert] <;>
    linarith [abs_nonneg ξ.1, abs_nonneg ξ.2.1, abs_nonneg ξ.2.2]

/-- Continuity of `velComp c` on `ℝ × ℝ × ℝ`. -/
theorem velComp_continuous (c : SFComp) : Continuous (velComp c) := by
  cases c
  · rw [show velComp .par = fun ξ : ℝ × ℝ × ℝ ↦ ξ.2.1 from funext velComp_par]
    exact (continuous_fst.comp continuous_snd : Continuous fun ξ : ℝ × ℝ × ℝ ↦ ξ.2.1)
  · rw [show velComp .vert = fun ξ : ℝ × ℝ × ℝ ↦ ξ.2.2 from funext velComp_vert]
    exact (continuous_snd.comp continuous_snd : Continuous fun ξ : ℝ × ℝ × ℝ ↦ ξ.2.2)

/-- Integrability of `m ξ * f ξ` from quadratic moment integrability of `f` when `|m ξ|` grows
at most quadratically. -/
theorem integrable_vel_poly_of_quad {f : ℝ × ℝ × ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_int : Integrable (fun ξ : ℝ × ℝ × ℝ ↦
      (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 2 * |f ξ|))
    (m : ℝ × ℝ × ℝ → ℝ) (hm_meas : AEStronglyMeasurable m volume)
    (C : ℝ) (hC : 0 ≤ C) (k : ℕ) (hk : k ≤ 2)
    (hm_le : ∀ ξ : ℝ × ℝ × ℝ, |m ξ| ≤ C * (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ k) :
    Integrable (fun ξ : ℝ × ℝ × ℝ ↦ m ξ * f ξ) := by
  refine (hf_int.const_mul C).mono (hm_meas.mul hf_meas) ?_
  filter_upwards with ξ
  have hS : 1 ≤ 1 + |ξ.1| + |ξ.2.1| + |ξ.2.2| := by
    linarith [abs_nonneg ξ.1, abs_nonneg ξ.2.1, abs_nonneg ξ.2.2]
  have hpow : (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ k ≤
      (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 2 :=
    pow_le_pow_right₀ hS hk
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |m ξ| * |f ξ| ≤ C * ((1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 2 * |f ξ|) := by
    calc
      |m ξ| * |f ξ| ≤ (C * (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ k) * |f ξ| :=
        mul_le_mul_of_nonneg_right (hm_le ξ) (abs_nonneg _)
      _ ≤ (C * (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 2) * |f ξ| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC) (abs_nonneg _)
      _ = C * ((1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 2 * |f ξ|) := by ring
  have hnn : 0 ≤ C * ((1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 2 * |f ξ|) := by positivity
  rwa [Real.norm_of_nonneg hnn]

private theorem abs_quad_le (a b c t : ℝ) :
    |a + b * t + c * t ^ 2| ≤ (|a| + |b| + |c|) * (1 + |t|) ^ 2 := by
  have ht1 : (1 : ℝ) ≤ 1 + |t| := le_add_of_nonneg_right (abs_nonneg t)
  have hsq1 : (1 : ℝ) ≤ (1 + |t|) ^ 2 := by nlinarith
  have htsq1 : |t| ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t]
  have htsq2 : |t| ^ 2 ≤ (1 + |t|) ^ 2 := pow_le_pow_left₀ (abs_nonneg t) (by linarith) 2
  have h1 := (abs_add_le (a + b * t) (c * t ^ 2)).trans
    (add_le_add_left (abs_add_le a (b * t)) _)
  rw [abs_mul, abs_mul, abs_pow] at h1
  have ha1 : |a| ≤ |a| * (1 + |t|) ^ 2 := le_mul_of_one_le_right (abs_nonneg a) hsq1
  have hb1 : |b| * |t| ≤ |b| * (1 + |t|) ^ 2 := mul_le_mul_of_nonneg_left htsq1 (abs_nonneg b)
  have hc1 : |c| * |t| ^ 2 ≤ |c| * (1 + |t|) ^ 2 := mul_le_mul_of_nonneg_left htsq2 (abs_nonneg c)
  linarith

/-- Line-slice weight reduction `(1 + |t|)² |f t|` from `(1 + |t| + A + B)² |f t|`. -/
theorem integrable_line_le {f : ℝ → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : Integrable (fun t : ℝ ↦ (1 + |t| + A + B) ^ 2 * |f t|)) :
    Integrable (fun t : ℝ ↦ (1 + |t|) ^ 2 * |f t|) := by
  have hfabs : AEStronglyMeasurable (fun t : ℝ ↦ |f t|) volume := by
    have hdiv : (fun t : ℝ ↦ ((1 + |t| + A + B) ^ 2 * |f t|) / (1 + |t| + A + B) ^ 2) =
        fun t ↦ |f t| := by
      ext t
      have hpos : (0 : ℝ) < (1 + |t| + A + B) ^ 2 := by positivity
      exact mul_div_cancel_left₀ _ hpos.ne'
    rw [← hdiv]
    exact hf.aestronglyMeasurable.div₀
      ((((continuous_const.add continuous_abs).add continuous_const).add
        continuous_const).pow 2).aestronglyMeasurable
  refine hf.mono ((continuous_const.add continuous_abs).pow 2 |>.aestronglyMeasurable.mul
    hfabs) ?_
  filter_upwards with t
  have hle : 1 + |t| ≤ 1 + |t| + A + B := by linarith
  have hpow : (1 + |t|) ^ 2 ≤ (1 + |t| + A + B) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hle 2
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right hpow (abs_nonneg _)

private theorem tendsto_quad_mul_zero_of_quad_mul {a b c : ℝ} {g : ℝ → ℝ}
    {l : Filter ℝ} (hg : Tendsto (fun t : ℝ ↦ (1 + |t|) ^ 2 * g t) l (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ (a + b * t + c * t ^ 2) * g t) l (𝓝 0) := by
  have hbound : ∀ t : ℝ, ‖(a + b * t + c * t ^ 2) * g t‖ ≤
      (|a| + |b| + |c|) * |(1 + |t|) ^ 2 * g t| := by
    intro t
    have hpos : (0 : ℝ) < (1 + |t|) ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hpos]
    calc
      |a + b * t + c * t ^ 2| * |g t|
          ≤ ((|a| + |b| + |c|) * (1 + |t|) ^ 2) * |g t| :=
        mul_le_mul_of_nonneg_right (abs_quad_le a b c t) (abs_nonneg _)
      _ = (|a| + |b| + |c|) * ((1 + |t|) ^ 2 * |g t|) := by ring
  have hlim : Tendsto (fun t : ℝ ↦ (|a| + |b| + |c|) * |(1 + |t|) ^ 2 * g t|) l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := |a| + |b| + |c|)).mul hg.abs
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ norm_nonneg _) hbound

/-- Integration by parts on `ℝ` for a quadratic test weight `a + b t + c t²` against `f'` when
`(1 + |t|)² f(t) → 0` at `±∞`. -/
theorem integral_line_deriv_eq_zero_of_quad_bound
    {f f' : ℝ → ℝ} {a b c : ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hf : Integrable (fun t : ℝ ↦ (1 + |t|) * |f t|))
    (hf' : Integrable (fun t : ℝ ↦ (1 + |t|) ^ 2 * |f' t|))
    (hbot : Tendsto (fun t : ℝ ↦ (1 + |t|) ^ 2 * f t) atBot (𝓝 0))
    (htop : Tendsto (fun t : ℝ ↦ (1 + |t|) ^ 2 * f t) atTop (𝓝 0)) :
    ∫ t : ℝ, (a + b * t + c * t ^ 2) * f' t + (b + 2 * c * t) * f t = 0 := by
  have hf_meas : AEStronglyMeasurable f volume :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt).aestronglyMeasurable
  have hf'_meas : AEStronglyMeasurable f' volume := by
    have hEq : f' = deriv f := funext fun t ↦ (hderiv t).deriv.symm
    rw [hEq]
    exact aestronglyMeasurable_deriv f volume
  have hpoly_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (a + b * s + c * s ^ 2) * f s)
      ((b + 2 * c * t) * f t + (a + b * t + c * t ^ 2) * f' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ b * s) b t := by
      simpa using (hasDerivAt_id t).const_mul b
    have h2 : HasDerivAt (fun s : ℝ ↦ c * s ^ 2) (2 * c * t) t := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using (hasDerivAt_pow 2 t).const_mul c
    have hpoly : HasDerivAt (fun s : ℝ ↦ a + b * s + c * s ^ 2) (b + 2 * c * t) t := by
      convert ((hasDerivAt_const t a).add h1).add h2 using 1
      simp
    exact hpoly.mul (hderiv t)
  have h_eq :
      (fun t : ℝ ↦ (a + b * t + c * t ^ 2) * f' t + (b + 2 * c * t) * f t) =
        fun t : ℝ ↦ (b + 2 * c * t) * f t + (a + b * t + c * t ^ 2) * f' t := by
    ext t
    ring
  rw [h_eq]
  have hlin_int : Integrable (fun t : ℝ ↦ (b + 2 * c * t) * f t) := by
    refine (hf.const_mul (|b| + 2 * |c|)).mono
      ((continuous_const.add (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
        hf_meas) ?_
    filter_upwards with t
    have ht1 : 1 ≤ 1 + |t| := le_add_of_nonneg_right (abs_nonneg t)
    have htabs : |t| ≤ 1 + |t| := by linarith
    have htri : |b + 2 * c * t| ≤ (|b| + 2 * |c|) * (1 + |t|) := by
      have h1 := abs_add_le b (2 * c * t)
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)] at h1
      have hb1 : |b| ≤ |b| * (1 + |t|) := le_mul_of_one_le_right (abs_nonneg b) ht1
      have hc1 : 2 * |c| * |t| ≤ 2 * |c| * (1 + |t|) :=
        mul_le_mul_of_nonneg_left htabs (by positivity)
      linarith
    rw [Real.norm_eq_abs, abs_mul,
      Real.norm_of_nonneg (by positivity : 0 ≤ (|b| + 2 * |c|) * ((1 + |t|) * |f t|))]
    calc
      |b + 2 * c * t| * |f t| ≤ ((|b| + 2 * |c|) * (1 + |t|)) * |f t| :=
        mul_le_mul_of_nonneg_right htri (abs_nonneg _)
      _ = (|b| + 2 * |c|) * ((1 + |t|) * |f t|) := by ring
  have hquad_int : Integrable (fun t : ℝ ↦ (a + b * t + c * t ^ 2) * f' t) := by
    refine (hf'.const_mul (|a| + |b| + |c|)).mono
      ((((continuous_const.add (continuous_const.mul continuous_id)).add
        (continuous_const.mul (continuous_id.pow 2))).aestronglyMeasurable).mul hf'_meas) ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_mul,
      Real.norm_of_nonneg (by positivity : 0 ≤ (|a| + |b| + |c|) * ((1 + |t|) ^ 2 * |f' t|))]
    calc
      |a + b * t + c * t ^ 2| * |f' t| ≤ ((|a| + |b| + |c|) * (1 + |t|) ^ 2) * |f' t| :=
        mul_le_mul_of_nonneg_right (abs_quad_le a b c t) (abs_nonneg _)
      _ = (|a| + |b| + |c|) * ((1 + |t|) ^ 2 * |f' t|) := by ring
  simpa using integral_of_hasDerivAt_of_tendsto hpoly_deriv (hlin_int.add hquad_int)
    (tendsto_quad_mul_zero_of_quad_mul hbot) (tendsto_quad_mul_zero_of_quad_mul htop)

/-- Fubini slice zero criterion along the `w` coordinate (`ξ.1`). -/
theorem integral_velW_slice_zero {G : ℝ × ℝ × ℝ → ℝ} (hint : Integrable G)
    (h0 : ∀ y : ℝ × ℝ, ∫ t : ℝ, G (t, y.1, y.2) = 0) :
    ∫ ξ : ℝ × ℝ × ℝ, G ξ = 0 := by
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod_symm G hint]
  simp [h0]

/-- Fubini slice zero criterion along the `ω_∥` coordinate (`ξ.2.1`). -/
theorem integral_velPar_slice_zero {G : ℝ × ℝ × ℝ → ℝ} (hint : Integrable G)
    (h0 : ∀ w oz : ℝ, ∫ t : ℝ, G (w, t, oz) = 0) :
    ∫ ξ : ℝ × ℝ × ℝ, G ξ = 0 := by
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod G hint]
  have hae : ∀ w : ℝ, ∫ y : ℝ × ℝ, G (w, y.1, y.2) = 0 := by
    intro w
    by_cases hw : Integrable (fun y : ℝ × ℝ ↦ G (w, y.1, y.2))
    · rw [Measure.volume_eq_prod] at hw ⊢
      rw [integral_prod_symm (fun y : ℝ × ℝ ↦ G (w, y.1, y.2)) hw]
      simp [h0]
    · exact integral_undef hw
  simp [hae]

/-- Fubini slice zero criterion along the `ω_z` coordinate (`ξ.2.2`). -/
theorem integral_velVert_slice_zero {G : ℝ × ℝ × ℝ → ℝ} (hint : Integrable G)
    (h0 : ∀ w op : ℝ, ∫ t : ℝ, G (w, op, t) = 0) :
    ∫ ξ : ℝ × ℝ × ℝ, G ξ = 0 := by
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod G hint]
  have hae : ∀ w : ℝ, ∫ y : ℝ × ℝ, G (w, y.1, y.2) = 0 := by
    intro w
    by_cases hw : Integrable (fun y : ℝ × ℝ ↦ G (w, y.1, y.2))
    · rw [Measure.volume_eq_prod] at hw ⊢
      rw [integral_prod (fun y : ℝ × ℝ ↦ G (w, y.1, y.2)) hw]
      simp [h0]
    · exact integral_undef hw
  simp [hae]

/-- Pulls a `ξ`-constant weight `m ξ` out of `partialZ`. -/
theorem partialZ_const_mul_eq {P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ} {r₀ z₀ : ℝ}
    {m : ℝ × ℝ × ℝ → ℝ} {ξ : ℝ × ℝ × ℝ}
    (hdz : HasDerivAt (fun z' ↦ P r₀ z' ξ) (partialZ (fun _ z'' ↦ P r₀ z'' ξ) r₀ z₀) z₀) :
    partialZ (fun r' z' ↦ m ξ * P r' z' ξ) r₀ z₀ =
      m ξ * partialZ (fun _ z' ↦ P r₀ z' ξ) r₀ z₀ := by
  rw [partialZ_apply]
  exact (hdz.const_mul (m ξ)).deriv

/-- Expands `radialDiv` on `m ξ * P r' z' ξ` when `r₀ ≠ 0`. -/
theorem radialDiv_const_mul_eq {P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ} {r₀ z₀ : ℝ}
    {m : ℝ × ℝ × ℝ → ℝ} {ξ : ℝ × ℝ × ℝ} (hr₀ : r₀ ≠ 0)
    (hdr : HasDerivAt (fun r' ↦ P r' z₀ ξ) (partialR (fun r'' _ ↦ P r'' z₀ ξ) r₀ z₀) r₀) :
    radialDiv (fun r' z' ↦ m ξ * P r' z' ξ) r₀ z₀ =
      r₀⁻¹ * (m ξ * P r₀ z₀ ξ) + m ξ * partialR (fun r' _ ↦ P r' z₀ ξ) r₀ z₀ := by
  rw [radialDiv_apply]
  have hmul : HasDerivAt (fun s : ℝ ↦ s * (m ξ * P s z₀ ξ))
      (1 * (m ξ * P r₀ z₀ ξ) + r₀ * (m ξ * partialR (fun r' _ ↦ P r' z₀ ξ) r₀ z₀)) r₀ :=
    (hasDerivAt_id r₀).mul (hdr.const_mul (m ξ))
  rw [hmul.deriv, one_mul, mul_add]
  congr 1
  rw [← mul_assoc, inv_mul_cancel₀ hr₀, one_mul]

/-- Extracts integrability and spatial `HasDerivAt` differentiation under `∫ dξ` for any
polynomially bounded weight `m : ℝ × ℝ × ℝ → ℝ` of degree `≤ 3` from `IsMasterPDERegularAt`. -/
theorem moment_regularity_of_reg
    {P wdot parDot vertDot : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ} {r₀ z₀ : ℝ}
    (hreg : IsMasterPDERegularAt P wdot parDot vertDot r₀ z₀)
    (m : ℝ × ℝ × ℝ → ℝ) (hm_meas : AEStronglyMeasurable m volume)
    (C : ℝ) (hC : 0 ≤ C) (k : ℕ) (hk : k ≤ 3)
    (hm_le : ∀ ξ : ℝ × ℝ × ℝ, |m ξ| ≤ C * (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ k) :
    Integrable (fun ξ : ℝ × ℝ × ℝ ↦ m ξ * P r₀ z₀ ξ) ∧
    Integrable (fun ξ : ℝ × ℝ × ℝ ↦ m ξ * partialR (fun r' _ ↦ P r' z₀ ξ) r₀ z₀) ∧
    Integrable (fun ξ : ℝ × ℝ × ℝ ↦ m ξ * partialZ (fun _ z' ↦ P r₀ z' ξ) r₀ z₀) ∧
    HasDerivAt (fun r ↦ ∫ ξ : ℝ × ℝ × ℝ, m ξ * P r z₀ ξ)
      (∫ ξ : ℝ × ℝ × ℝ, m ξ * partialR (fun r' _ ↦ P r' z₀ ξ) r₀ z₀) r₀ ∧
    HasDerivAt (fun z ↦ ∫ ξ : ℝ × ℝ × ℝ, m ξ * P r₀ z ξ)
      (∫ ξ : ℝ × ℝ × ℝ, m ξ * partialZ (fun _ z' ↦ P r₀ z' ξ) r₀ z₀) z₀ := by
  rw [isMasterPDERegularAt_iff] at hreg
  rcases hreg with ⟨δ, hδ, B, hB, hspatial, -⟩
  have hr₀ : r₀ ∈ Metric.ball r₀ δ := Metric.mem_ball_self hδ
  have hz₀ : z₀ ∈ Metric.ball z₀ δ := Metric.mem_ball_self hδ
  have h0 := hspatial r₀ hr₀ z₀ hz₀
  have hBnn : ∀ ξ : ℝ × ℝ × ℝ, 0 ≤ B ξ := fun ξ ↦
    (norm_nonneg (P r₀ z₀ ξ)).trans (h0.2.2.2.2.2.2.2.2.2 ξ).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine integrable_poly_of_B hB hBnn C hC k hk (hm_meas.mul h0.1) fun ξ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hm_le ξ) (h0.2.2.2.2.2.2.2.2.2 ξ).1 (abs_nonneg _)
      (mul_nonneg hC (by positivity))
  · refine integrable_poly_of_B hB hBnn C hC k hk (hm_meas.mul h0.2.1) fun ξ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hm_le ξ) (h0.2.2.2.2.2.2.2.2.2 ξ).2.1 (abs_nonneg _)
      (mul_nonneg hC (by positivity))
  · refine integrable_poly_of_B hB hBnn C hC k hk (hm_meas.mul h0.2.2.1) fun ξ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hm_le ξ) (h0.2.2.2.2.2.2.2.2.2 ξ).2.2.1 (abs_nonneg _)
      (mul_nonneg hC (by positivity))
  · refine hasDerivAt_integral_Q_poly (Q := fun r ↦ P r z₀)
      (Q' := fun r ξ ↦ partialR (fun r' _ ↦ P r' z₀ ξ) r z₀) hδ hB ?_ m hm_meas C hC k hk hm_le
    intro r hr
    have hr' := hspatial r hr z₀ hz₀
    exact ⟨hr'.1, hr'.2.1, fun ξ ↦
      ⟨(hr'.2.2.2.2.2.2.2.2.2 ξ).1, (hr'.2.2.2.2.2.2.2.2.2 ξ).2.1,
        (hr'.2.2.2.2.2.2.2.2.2 ξ).2.2.2.1⟩⟩
  · refine hasDerivAt_integral_Q_poly (Q := fun z ↦ P r₀ z)
      (Q' := fun z ξ ↦ partialZ (fun _ z' ↦ P r₀ z' ξ) r₀ z) hδ hB ?_ m hm_meas C hC k hk hm_le
    intro z hz
    have hz' := hspatial r₀ hr₀ z hz
    exact ⟨hz'.1, hz'.2.2.1, fun ξ ↦
      ⟨(hz'.2.2.2.2.2.2.2.2.2 ξ).1, (hz'.2.2.2.2.2.2.2.2.2 ξ).2.2.1,
        (hz'.2.2.2.2.2.2.2.2.2 ξ).2.2.2.2⟩⟩

/-! ### Zeroth-Moment Conservation (`appendix1.tex:22`) -/

/-- Integral form of zeroth-moment conservation at `(r₀, z₀)` without requiring `ϱ(r₀, z₀) ≠ 0`. -/
theorem zeroth_moment_conservation_integral
    {P wdot parDot vertDot : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ} {r₀ z₀ : ℝ}
    (hr₀ : r₀ ≠ 0)
    (hpde : IsSteadyMasterPDE P wdot parDot vertDot r₀ z₀)
    (hreg : IsMasterPDERegularAt P wdot parDot vertDot r₀ z₀) :
    partialZ (fun r z ↦ ∫ ξ : ℝ × ℝ × ℝ, velW ξ * P r z ξ) r₀ z₀ +
      radialDiv (fun r z ↦ ∫ ξ : ℝ × ℝ × ℝ, velPar ξ * P r z ξ) r₀ z₀ = 0 := by
  have hmw := moment_regularity_of_reg hreg velW
    (by
      rw [velW_def]
      exact (continuous_fst : Continuous fun ξ : ℝ × ℝ × ℝ ↦ ξ.1).aestronglyMeasurable)
    1 zero_le_one 1 (by norm_num) fun ξ ↦ by simpa using abs_velW_le ξ
  have hmp := moment_regularity_of_reg hreg velPar
    (by rw [velPar_def]; exact (continuous_fst.comp continuous_snd :
      Continuous fun ξ : ℝ × ℝ × ℝ ↦ ξ.2.1).aestronglyMeasurable)
    1 zero_le_one 1 (by norm_num) fun ξ ↦ by simpa using abs_velPar_le ξ
  rw [isMasterPDERegularAt_iff] at hreg
  rcases hreg with ⟨δ, hδ, B, hB, hspatial, hlines, hWm, hPm, hVm, hWi, hPm', hVi⟩
  have h0 := hspatial r₀ (Metric.mem_ball_self hδ) z₀ (Metric.mem_ball_self hδ)
  have hdz_eq :
      partialZ (fun r z ↦ ∫ ξ : ℝ × ℝ × ℝ, velW ξ * P r z ξ) r₀ z₀ =
        ∫ ξ : ℝ × ℝ × ℝ, partialZ (fun r' z' ↦ velW ξ * P r' z' ξ) r₀ z₀ := by
    rw [partialZ_apply, hmw.2.2.2.2.deriv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    exact (partialZ_const_mul_eq (h0.2.2.2.2.2.2.2.2.2 ξ).2.2.2.2).symm
  have hmul_r :
      HasDerivAt (fun s ↦ s * ∫ ξ : ℝ × ℝ × ℝ, velPar ξ * P s z₀ ξ)
        (1 * (∫ ξ : ℝ × ℝ × ℝ, velPar ξ * P r₀ z₀ ξ) +
          r₀ * ∫ ξ : ℝ × ℝ × ℝ, velPar ξ * partialR (fun r' _ ↦ P r' z₀ ξ) r₀ z₀) r₀ :=
    (hasDerivAt_id r₀).mul hmp.2.2.2.1
  have hI_Z : Integrable (fun ξ : ℝ × ℝ × ℝ ↦ partialZ (fun r' z' ↦ velW ξ * P r' z' ξ) r₀ z₀) :=
    hmw.2.2.1.congr (Filter.Eventually.of_forall fun ξ ↦
      (partialZ_const_mul_eq (h0.2.2.2.2.2.2.2.2.2 ξ).2.2.2.2).symm)
  have hI_R : Integrable (fun ξ : ℝ × ℝ × ℝ ↦
      radialDiv (fun r' z' ↦ velPar ξ * P r' z' ξ) r₀ z₀) :=
    ((hmp.1.const_mul r₀⁻¹).add hmp.2.1).congr (Filter.Eventually.of_forall fun ξ ↦
      (radialDiv_const_mul_eq hr₀ (h0.2.2.2.2.2.2.2.2.2 ξ).2.2.2.1).symm)
  have hdr_eq :
      radialDiv (fun r z ↦ ∫ ξ : ℝ × ℝ × ℝ, velPar ξ * P r z ξ) r₀ z₀ =
        ∫ ξ : ℝ × ℝ × ℝ, radialDiv (fun r' z' ↦ velPar ξ * P r' z' ξ) r₀ z₀ := by
    rw [radialDiv_apply, hmul_r.deriv, one_mul, mul_add]
    have hinv : r₀⁻¹ * (r₀ * ∫ ξ, velPar ξ * partialR (fun r' _ ↦ P r' z₀ ξ) r₀ z₀) =
        ∫ ξ, velPar ξ * partialR (fun r' _ ↦ P r' z₀ ξ) r₀ z₀ := by
      rw [← mul_assoc, inv_mul_cancel₀ hr₀, one_mul]
    rw [hinv, ← integral_const_mul, ← integral_add (hmp.1.const_mul r₀⁻¹) hmp.2.1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    exact (radialDiv_const_mul_eq hr₀ (h0.2.2.2.2.2.2.2.2.2 ξ).2.2.2.1).symm
  have hI_W : Integrable (fun ξ : ℝ × ℝ × ℝ ↦ partialW (fun η ↦ wdot r₀ z₀ η * P r₀ z₀ η) ξ) := by
    simpa using integrable_vel_poly_of_quad hWm hWi (fun _ ↦ 1) aestronglyMeasurable_const
      1 zero_le_one 0 (by norm_num) fun _ ↦ by simp
  have hI_Par : Integrable (fun ξ : ℝ × ℝ × ℝ ↦
      partialVel .par (fun η ↦ parDot r₀ z₀ η * P r₀ z₀ η) ξ) := by
    simpa using integrable_vel_poly_of_quad hPm hPm' (fun _ ↦ 1) aestronglyMeasurable_const
      1 zero_le_one 0 (by norm_num) fun _ ↦ by simp
  have hI_Vert : Integrable (fun ξ : ℝ × ℝ × ℝ ↦
      partialVel .vert (fun η ↦ vertDot r₀ z₀ η * P r₀ z₀ η) ξ) := by
    simpa using integrable_vel_poly_of_quad hVm hVi (fun _ ↦ 1) aestronglyMeasurable_const
      1 zero_le_one 0 (by norm_num) fun _ ↦ by simp
  have hW0 : ∫ ξ : ℝ × ℝ × ℝ, partialW (fun η ↦ wdot r₀ z₀ η * P r₀ z₀ η) ξ = 0 := by
    refine integral_velW_slice_zero hI_W fun y ↦ ?_
    have hl := hlines (0, y.1, y.2)
    have hli := integrable_line_le (abs_nonneg y.1) (abs_nonneg y.2) hl.1
    simpa [partialW_apply] using
      integral_line_deriv_eq_zero_of_quad_bound (a := 1) (b := 0) (c := 0)
        (fun t ↦ (hlines (t, y.1, y.2)).2.2.2.2.2.2.1) hl.2.2.2.1 hli
        hl.2.2.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2.2.1
  have hPar0 : ∫ ξ : ℝ × ℝ × ℝ,
      partialVel .par (fun η ↦ parDot r₀ z₀ η * P r₀ z₀ η) ξ = 0 := by
    refine integral_velPar_slice_zero hI_Par fun w oz ↦ ?_
    have hl := hlines (w, 0, oz)
    have hl' : Integrable (fun t : ℝ ↦ (1 + |t| + |w| + |oz|) ^ 2 *
        |partialVel .par (fun η ↦ parDot r₀ z₀ η * P r₀ z₀ η) (w, t, oz)|) := by
      refine hl.2.1.congr (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only
      ring_nf
    have hli := integrable_line_le (abs_nonneg w) (abs_nonneg oz) hl'
    simpa [partialVel_par] using
      integral_line_deriv_eq_zero_of_quad_bound (a := 1) (b := 0) (c := 0)
        (fun t ↦ (hlines (w, t, oz)).2.2.2.2.2.2.2.1) hl.2.2.2.2.1 hli
        hl.2.2.2.2.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hVert0 : ∫ ξ : ℝ × ℝ × ℝ,
      partialVel .vert (fun η ↦ vertDot r₀ z₀ η * P r₀ z₀ η) ξ = 0 := by
    refine integral_velVert_slice_zero hI_Vert fun w op ↦ ?_
    have hl := hlines (w, op, 0)
    have hl' : Integrable (fun t : ℝ ↦ (1 + |t| + |w| + |op|) ^ 2 *
        |partialVel .vert (fun η ↦ vertDot r₀ z₀ η * P r₀ z₀ η) (w, op, t)|) := by
      refine hl.2.2.1.congr (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only
      ring_nf
    have hli := integrable_line_le (abs_nonneg w) (abs_nonneg op) hl'
    simpa [partialVel_vert] using
      integral_line_deriv_eq_zero_of_quad_bound (a := 1) (b := 0) (c := 0)
        (fun t ↦ (hlines (w, op, t)).2.2.2.2.2.2.2.2.1) hl.2.2.2.2.2.1 hli
        hl.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsum :
      ((∫ ξ, partialZ (fun r' z' ↦ velW ξ * P r' z' ξ) r₀ z₀) +
        ∫ ξ, radialDiv (fun r' z' ↦ velPar ξ * P r' z' ξ) r₀ z₀) +
        (∫ ξ, partialW (fun η ↦ wdot r₀ z₀ η * P r₀ z₀ η) ξ) +
        (∫ ξ, partialVel .par (fun η ↦ parDot r₀ z₀ η * P r₀ z₀ η) ξ) +
        (∫ ξ, partialVel .vert (fun η ↦ vertDot r₀ z₀ η * P r₀ z₀ η) ξ) = 0 := by
    have h12 : (∫ ξ, partialZ (fun r' z' ↦ velW ξ * P r' z' ξ) r₀ z₀) +
        ∫ ξ, radialDiv (fun r' z' ↦ velPar ξ * P r' z' ξ) r₀ z₀ =
        ∫ ξ, partialZ (fun r' z' ↦ velW ξ * P r' z' ξ) r₀ z₀ +
          radialDiv (fun r' z' ↦ velPar ξ * P r' z' ξ) r₀ z₀ := (integral_add hI_Z hI_R).symm
    have h123 : (∫ ξ, partialZ (fun r' z' ↦ velW ξ * P r' z' ξ) r₀ z₀ +
          radialDiv (fun r' z' ↦ velPar ξ * P r' z' ξ) r₀ z₀) +
        ∫ ξ, partialW (fun η ↦ wdot r₀ z₀ η * P r₀ z₀ η) ξ =
        ∫ ξ, partialZ (fun r' z' ↦ velW ξ * P r' z' ξ) r₀ z₀ +
          radialDiv (fun r' z' ↦ velPar ξ * P r' z' ξ) r₀ z₀ +
          partialW (fun η ↦ wdot r₀ z₀ η * P r₀ z₀ η) ξ :=
      (integral_add (hI_Z.add hI_R) hI_W).symm
    have h1234 : (∫ ξ, partialZ (fun r' z' ↦ velW ξ * P r' z' ξ) r₀ z₀ +
          radialDiv (fun r' z' ↦ velPar ξ * P r' z' ξ) r₀ z₀ +
          partialW (fun η ↦ wdot r₀ z₀ η * P r₀ z₀ η) ξ) +
        ∫ ξ, partialVel .par (fun η ↦ parDot r₀ z₀ η * P r₀ z₀ η) ξ =
        ∫ ξ, partialZ (fun r' z' ↦ velW ξ * P r' z' ξ) r₀ z₀ +
          radialDiv (fun r' z' ↦ velPar ξ * P r' z' ξ) r₀ z₀ +
          partialW (fun η ↦ wdot r₀ z₀ η * P r₀ z₀ η) ξ +
          partialVel .par (fun η ↦ parDot r₀ z₀ η * P r₀ z₀ η) ξ :=
      (integral_add ((hI_Z.add hI_R).add hI_W) hI_Par).symm
    have h12345 : (∫ ξ, partialZ (fun r' z' ↦ velW ξ * P r' z' ξ) r₀ z₀ +
          radialDiv (fun r' z' ↦ velPar ξ * P r' z' ξ) r₀ z₀ +
          partialW (fun η ↦ wdot r₀ z₀ η * P r₀ z₀ η) ξ +
          partialVel .par (fun η ↦ parDot r₀ z₀ η * P r₀ z₀ η) ξ) +
        ∫ ξ, partialVel .vert (fun η ↦ vertDot r₀ z₀ η * P r₀ z₀ η) ξ =
        ∫ ξ, partialZ (fun r' z' ↦ velW ξ * P r' z' ξ) r₀ z₀ +
          radialDiv (fun r' z' ↦ velPar ξ * P r' z' ξ) r₀ z₀ +
          partialW (fun η ↦ wdot r₀ z₀ η * P r₀ z₀ η) ξ +
          partialVel .par (fun η ↦ parDot r₀ z₀ η * P r₀ z₀ η) ξ +
          partialVel .vert (fun η ↦ vertDot r₀ z₀ η * P r₀ z₀ η) ξ :=
      (integral_add (((hI_Z.add hI_R).add hI_W).add hI_Par) hI_Vert).symm
    rw [h12, h123, h1234, h12345]
    have hpde' : (fun ξ : ℝ × ℝ × ℝ ↦
        partialZ (fun r' z' ↦ velW ξ * P r' z' ξ) r₀ z₀ +
          radialDiv (fun r' z' ↦ velPar ξ * P r' z' ξ) r₀ z₀ +
          partialW (fun η ↦ wdot r₀ z₀ η * P r₀ z₀ η) ξ +
          partialVel .par (fun η ↦ parDot r₀ z₀ η * P r₀ z₀ η) ξ +
          partialVel .vert (fun η ↦ vertDot r₀ z₀ η * P r₀ z₀ η) ξ) = fun _ ↦ 0 :=
      funext ((isSteadyMasterPDE_iff P wdot parDot vertDot r₀ z₀).mp hpde)
    rw [hpde']
    exact integral_zero _ _
  rw [hdz_eq, hdr_eq]
  linarith [hW0, hPar0, hVert0, hsum]

/-- Zeroth-moment conservation equation (`appendix1.tex:22`):
`∂_z (ϱ ⟨w⟩) + r⁻¹ ∂_r (r ϱ ⟨ω_∥⟩) = 0` at `(r₀, z₀)`. -/
theorem zeroth_moment_conservation
    {P wdot parDot vertDot : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ} {r₀ z₀ : ℝ}
    (hr₀ : r₀ ≠ 0) (hρ : marginalDensity P r₀ z₀ ≠ 0)
    (hpde : IsSteadyMasterPDE P wdot parDot vertDot r₀ z₀)
    (hreg : IsMasterPDERegularAt P wdot parDot vertDot r₀ z₀) :
    partialZ (fun r z ↦ marginalDensity P r z * meanW P r z) r₀ z₀ +
      radialDiv (fun r z ↦ marginalDensity P r z * meanComp P .par r z) r₀ z₀ = 0 := by
  have hcons := zeroth_moment_conservation_integral hr₀ hpde hreg
  have hm1 := moment_regularity_of_reg hreg (fun _ ↦ 1) aestronglyMeasurable_const 1 zero_le_one 0
    (by norm_num) fun _ ↦ by simp
  have hρ_z :
      HasDerivAt (fun z ↦ marginalDensity P r₀ z)
        (∫ ξ : ℝ × ℝ × ℝ, 1 * partialZ (fun _ z' ↦ P r₀ z' ξ) r₀ z₀) z₀ := by
    simpa [marginalDensity_apply] using hm1.2.2.2.2
  have hρ_r :
      HasDerivAt (fun r ↦ marginalDensity P r z₀)
        (∫ ξ : ℝ × ℝ × ℝ, 1 * partialR (fun r' _ ↦ P r' z₀ ξ) r₀ z₀) r₀ := by
    simpa [marginalDensity_apply] using hm1.2.2.2.1
  have heq_z :
      (fun z ↦ marginalDensity P r₀ z * meanW P r₀ z) =ᶠ[𝓝 z₀]
        (fun z ↦ ∫ ξ : ℝ × ℝ × ℝ, velW ξ * P r₀ z ξ) := by
    filter_upwards [hρ_z.continuousAt.eventually_ne hρ] with z hz
    simp only [meanW_apply, condMean_apply]
    rw [← mul_assoc, mul_inv_cancel₀ hz, one_mul]
  have heq_r :
      (fun r ↦ r * (marginalDensity P r z₀ * meanComp P .par r z₀)) =ᶠ[𝓝 r₀]
        (fun r ↦ r * ∫ ξ : ℝ × ℝ × ℝ, velPar ξ * P r z₀ ξ) := by
    filter_upwards [hρ_r.continuousAt.eventually_ne hρ] with r hr
    simp only [meanComp_apply, condMean_apply, velPar_apply, velComp_par]
    rw [← mul_assoc (marginalDensity P r z₀), mul_inv_cancel₀ hr, one_mul]
  rw [partialZ_apply, radialDiv_apply, heq_z.deriv_eq, heq_r.deriv_eq]
  simpa [partialZ_apply, radialDiv_apply] using hcons

end Papers.arxiv_2607_03455

end
end
