module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel McBride, Pratik Khandagale, Cristina
   Garcia-Cardona, Yen Ting Lin, "Wasserstein Gradient Flows and Forward-Only Diffusion Are Not
   Enough for Multimodal Sampling", arXiv:2610.02081 (v1), https://arxiv.org/abs/2610.02081v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Mean First-Passage Time Analysis and Bimodal Barrier Scaling

This module formalizes the mean first-passage time (MFPT) theory, the two-state Markov state model
(MSM) relaxation-time approximation, the one-dimensional backward Kolmogorov boundary-value problem
and its infinite-boundary limits, and the closed-form error-function formulas and quantitative
exponential barrier lower bounds for one-dimensional bimodal Gaussian mixtures under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2610_02081.firstHittingTime`: first nonnegative hitting time
  $\tau_S = \inf \{t \ge 0 \mid X_t \in S\}$ valued in $[0, \infty]$.
* `Papers.arxiv_2610_02081.msmMixingTime`, `Papers.arxiv_2610_02081.msmGenerator`: two-state
  MSM mixing timescale $(T_{1 \to 2}^{-1} + T_{2 \to 1}^{-1})^{-1}$ and its $2 \times 2$
  continuous-time rate generator.
* `Papers.arxiv_2610_02081.backwardGenerator1D`: one-dimensional overdamped Langevin backward
  generator $\mathcal{L} T = T'' + (\log \nu)' T'$ and its Sturm--Liouville identity
  `backwardGenerator1D_eq_inv_mul_deriv`.
* `Papers.arxiv_2610_02081.densityCDF`: cumulative distribution function
  $F(x) = \int_{(-\infty, x]} \nu(t)\,\mathrm{d}t$ of a positive integrable density on $\mathbb{R}$.
* `Papers.arxiv_2610_02081.mfptGeneralSolution`, `Papers.arxiv_2610_02081.mfptAbsorbingConst`,
  `Papers.arxiv_2610_02081.mfptTwoSided`: explicit quadrature solution of $\mathcal{L} T = -1$ on
  $(a, b)$ with $T(a) = T(b) = 0$, interior positivity `mfptTwoSided_pos`, and uniqueness
  `eq_mfptTwoSided_of_bvp`.
* `Papers.arxiv_2610_02081.mfptReflectingRight`, `Papers.arxiv_2610_02081.mfptRightToLeft`,
  `Papers.arxiv_2610_02081.mfptLeftToRight`: reflecting-boundary and infinite-boundary MFPT
  quadrature formulas and unconditional limits `tendsto_mfptAbsorbingConst_atTop`,
  `tendsto_mfptTwoSided_atTop`, `tendsto_mfptReflectingRight_atTop`, and
  `tendsto_mfptTwoSided_atBot`.
* `Papers.arxiv_2610_02081.bimodalGaussian1D`: one-dimensional bimodal Gaussian mixture density
  $w_1 \mathcal{N}(d, \sigma^2) + w_2 \mathcal{N}(-d, \sigma^2)$, closed-form `erf`/`erfc` CDF and
  MFPT formulas (`densityCDF_gaussianPDFReal`, `densityCDF_bimodalGaussian1D`,
  `one_sub_densityCDF_bimodalGaussian1D`, `mfpt1To2_bimodalGaussian1D`,
  `mfpt2To1_bimodalGaussian1D`), and quantitative exponential barrier lower bounds
  (`mfptRightToLeft_bimodalGaussian1D_ge`, `mfptLeftToRight_bimodalGaussian1D_ge`,
  `msmMixingTime_bimodalGaussian1D_ge`, `mfptRightToLeft_bimodalGaussian1D_ge_sharp`,
  `mfptLeftToRight_bimodalGaussian1D_ge_sharp`, `msmMixingTime_bimodalGaussian1D_ge_sharp`).

## Source correspondence

* Section 2.3 of
  `arXiv:2610.02081v1`: `firstHittingTime`, `msmMixingTime`, `msmGenerator`, and their spectral and
  order properties.
* Appendix B of `arXiv:2610.02081v1`: `backwardGenerator1D`, `densityCDF`,
  `mfptGeneralSolution`, `mfptAbsorbingConst`, `mfptTwoSided`, `mfptReflectingRight`,
  `mfptRightToLeft`, `mfptLeftToRight`, `bimodalGaussian1D`, and exponential barrier lower bounds.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped ENNReal NNReal Topology ContDiff Matrix

namespace Papers.arxiv_2610_02081

/-! ### 1. First Hitting Time and Two-State MSM Mixing Formula -/

section FirstHittingTime

/-- First nonnegative hitting time $\tau_S = \inf \{t \ge 0 \mid X_t \in S\}$ of a target set
$S \subseteq \Omega$ by a trajectory $X : \mathbb{R} \to \Omega$, valued in
$\mathbb{R}_{\ge 0}^\infty$ so that trajectories never entering $S$ have hitting time $\top$. -/
def firstHittingTime {Ω : Type*} (S : Set Ω) (X : ℝ → Ω) : ℝ≥0∞ :=
  sInf (ENNReal.ofReal '' {t : ℝ | 0 ≤ t ∧ X t ∈ S})

theorem firstHittingTime_def {Ω : Type*} (S : Set Ω) (X : ℝ → Ω) :
    firstHittingTime S X = sInf (ENNReal.ofReal '' {t : ℝ | 0 ≤ t ∧ X t ∈ S}) := (rfl)

@[simp, grind =]
theorem firstHittingTime_apply {Ω : Type*} (S : Set Ω) (X : ℝ → Ω) :
    firstHittingTime S X = sInf (ENNReal.ofReal '' {t : ℝ | 0 ≤ t ∧ X t ∈ S}) := (rfl)

/-- If a trajectory starts inside the target set $S$ at time $0$, its first hitting time is $0$. -/
theorem firstHittingTime_of_mem_zero {Ω : Type*} {S : Set Ω} {X : ℝ → Ω} (h0 : X 0 ∈ S) :
    firstHittingTime S X = 0 := by
  rw [firstHittingTime_def, ← nonpos_iff_eq_zero]
  exact sInf_le ⟨0, ⟨le_rfl, h0⟩, ENNReal.ofReal_zero⟩

/-- The first hitting time equals $\top$ if and only if the trajectory avoids $S$ at all
nonnegative times. -/
theorem firstHittingTime_eq_top_iff {Ω : Type*} {S : Set Ω} {X : ℝ → Ω} :
    firstHittingTime S X = ⊤ ↔ ∀ t ≥ 0, X t ∉ S := by
  rw [firstHittingTime_def, sInf_eq_top]
  constructor
  · intro h t ht hm
    exact ENNReal.ofReal_ne_top (h (ENNReal.ofReal t) ⟨t, ⟨ht, hm⟩, rfl⟩)
  · rintro h _ ⟨t, ⟨ht, hm⟩, rfl⟩
    exact False.elim (h t ht hm)

/-- Enlarging the target set $S_1 \subseteq S_2$ can only decrease the first hitting time. -/
theorem firstHittingTime_anti {Ω : Type*} {S₁ S₂ : Set Ω} (hS : S₁ ⊆ S₂) (X : ℝ → Ω) :
    firstHittingTime S₂ X ≤ firstHittingTime S₁ X := by
  rw [firstHittingTime_def, firstHittingTime_def]
  exact sInf_le_sInf (image_mono fun _ ht ↦ ⟨ht.1, hS ht.2⟩)

/-- For a continuous trajectory on $[0, \infty)$ and a closed target set $S$, whenever the hitting
time $\tau = \tau_S$ is finite, the trajectory enters $S$ at time $\tau.\mathrm{toReal}$ and stays
outside $S$ throughout $[0, \tau.\mathrm{toReal})$. -/
theorem firstHittingTime_mem_and_notMem_Ico {Ω : Type*} [TopologicalSpace Ω] {S : Set Ω}
    {X : ℝ → Ω} (hS : IsClosed S) (hX : ContinuousOn X (Ici 0))
    (hfin : firstHittingTime S X ≠ ⊤) :
    firstHittingTime S X = ENNReal.ofReal (firstHittingTime S X).toReal ∧
      X (firstHittingTime S X).toReal ∈ S ∧
      ∀ t ∈ Ico 0 (firstHittingTime S X).toReal, X t ∉ S := by
  let H : Set ℝ := {t : ℝ | 0 ≤ t ∧ X t ∈ S}
  have hne : H.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hfin (firstHittingTime_eq_top_iff.mpr fun t ht hm ↦ by
      have htH : t ∈ H := ⟨ht, hm⟩; rwa [hemp] at htH)
  have hbdd : BddBelow H := ⟨0, fun _ ht ↦ ht.1⟩
  let τ : ℝ := sInf H
  have hτ_nonneg : 0 ≤ τ := le_csInf hne fun _ ht ↦ ht.1
  have hτ_mem : τ ∈ H := by
    refine ⟨hτ_nonneg, ?_⟩
    have hseq : ∀ n : ℕ, ∃ t ∈ H, τ ≤ t ∧ t < τ + 1 / ((n : ℝ) + 1) := fun n ↦ by
      obtain ⟨t, htH, hlt⟩ := exists_lt_of_csInf_lt hne
        (lt_add_of_pos_right τ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
      exact ⟨t, htH, csInf_le hbdd htH, hlt⟩
    choose u huH hu_ge hu_lt using hseq
    have hu_lim : Tendsto u atTop (𝓝 τ) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hu_ge
        fun n ↦ (hu_lt n).le
      have h0 := (tendsto_const_nhds (x := τ)).add tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [add_zero] at h0
    have hu_in : Tendsto u atTop (𝓝[Ici 0] τ) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim
        (Eventually.of_forall fun n ↦ (huH n).1)
    exact hS.mem_of_tendsto ((hX τ hτ_nonneg).tendsto.comp hu_in)
      (Eventually.of_forall fun n ↦ (huH n).2)
  have hfht_eq : firstHittingTime S X = ENNReal.ofReal τ := by
    rw [firstHittingTime_def]
    refine le_antisymm (sInf_le ⟨τ, hτ_mem, rfl⟩) (le_sInf ?_)
    rintro _ ⟨t, htH, rfl⟩
    exact ENNReal.ofReal_le_ofReal (csInf_le hbdd htH)
  have htoReal : (firstHittingTime S X).toReal = τ := by
    rw [hfht_eq, ENNReal.toReal_ofReal hτ_nonneg]
  refine ⟨by rw [htoReal, hfht_eq], htoReal ▸ hτ_mem.2, ?_⟩
  rw [htoReal]
  exact fun t ht hXt ↦ not_le_of_gt ht.2 (csInf_le hbdd ⟨ht.1, hXt⟩)

end FirstHittingTime

section TwoStateMSM

/-- Two-state Markov state model (MSM) mixing-time approximation
$T_{\mathrm{mix}} = (T_{1 \to 2}^{-1} + T_{2 \to 1}^{-1})^{-1}$ built from the forward and backward
inter-mode mean first-passage times. -/
def msmMixingTime (T12 T21 : ℝ) : ℝ := (T12⁻¹ + T21⁻¹)⁻¹

theorem msmMixingTime_def : msmMixingTime = fun T12 T21 ↦ (T12⁻¹ + T21⁻¹)⁻¹ := (rfl)

@[simp, grind =]
theorem msmMixingTime_apply (T12 T21 : ℝ) : msmMixingTime T12 T21 = (T12⁻¹ + T21⁻¹)⁻¹ := (rfl)

/-- Symmetry of the two-state MSM mixing timescale with respect to mode labels. -/
theorem msmMixingTime_comm (T12 T21 : ℝ) : msmMixingTime T12 T21 = msmMixingTime T21 T12 := by
  simp [add_comm]

/-- Rational form $T_{1 \to 2} T_{2 \to 1} / (T_{1 \to 2} + T_{2 \to 1})$ of the two-state MSM
mixing time for positive transition times. -/
theorem msmMixingTime_eq_div {T12 T21 : ℝ} (h12 : 0 < T12) (h21 : 0 < T21) :
    msmMixingTime T12 T21 = T12 * T21 / (T12 + T21) := by
  have hsum : T12 + T21 ≠ 0 := by linarith
  have hsum' : T21 + T12 ≠ 0 := by linarith
  rw [msmMixingTime_apply]
  field_simp [h12.ne', h21.ne', hsum, hsum']
  ring

/-- Strict positivity of the two-state MSM mixing time for positive MFPTs. -/
theorem msmMixingTime_pos {T12 T21 : ℝ} (h12 : 0 < T12) (h21 : 0 < T21) :
    0 < msmMixingTime T12 T21 := by
  rw [msmMixingTime_eq_div h12 h21]; positivity

/-- The two-state MSM mixing time is at least half the smaller directional MFPT. -/
theorem half_min_le_msmMixingTime {T12 T21 : ℝ} (h12 : 0 < T12) (h21 : 0 < T21) :
    min T12 T21 / 2 ≤ msmMixingTime T12 T21 := by
  rw [msmMixingTime_eq_div h12 h21, div_le_div_iff₀ two_pos (by positivity)]
  rcases le_total T12 T21 with h | h <;> simp [h] <;> nlinarith

/-- The two-state MSM mixing time is bounded above by the smaller directional MFPT. -/
theorem msmMixingTime_le_min {T12 T21 : ℝ} (h12 : 0 < T12) (h21 : 0 < T21) :
    msmMixingTime T12 T21 ≤ min T12 T21 := by
  rw [msmMixingTime_eq_div h12 h21, div_le_iff₀ (by positivity)]
  rcases le_total T12 T21 with h | h <;> simp [h] <;> nlinarith

/-- Monotonicity of `msmMixingTime` on $(0, \infty) \times (0, \infty)$. -/
theorem msmMixingTime_mono {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    msmMixingTime a₁ b₁ ≤ msmMixingTime a₂ b₂ := by
  have ha₂ : 0 < a₂ := ha₁.trans_le ha
  have hb₂ : 0 < b₂ := hb₁.trans_le hb
  rw [msmMixingTime_apply, msmMixingTime_apply]
  exact inv_anti₀ (by positivity) (add_le_add (inv_anti₀ ha₁ ha) (inv_anti₀ hb₁ hb))

/-- Continuous-time $2 \times 2$ forward master-equation generator of the two-state Markov state
model with transition rates $k_{1 \to 2} = T_{1 \to 2}^{-1}$ and
$k_{2 \to 1} = T_{2 \to 1}^{-1}$. -/
def msmGenerator (T12 T21 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-T12⁻¹, T21⁻¹], ![T12⁻¹, -T21⁻¹]]

theorem msmGenerator_def (T12 T21 : ℝ) :
    msmGenerator T12 T21 = Matrix.of ![![-T12⁻¹, T21⁻¹], ![T12⁻¹, -T21⁻¹]] := (rfl)

@[simp, grind =]
theorem msmGenerator_apply (T12 T21 : ℝ) (i j : Fin 2) :
    msmGenerator T12 T21 i j = ![![-T12⁻¹, T21⁻¹], ![T12⁻¹, -T21⁻¹]] i j := (rfl)

/-- The trace of the $2 \times 2$ MSM generator equals $-(T_{1 \to 2}^{-1} + T_{2 \to 1}^{-1})$. -/
theorem msmGenerator_trace (T12 T21 : ℝ) :
    (msmGenerator T12 T21).trace = -(T12⁻¹ + T21⁻¹) := by
  simp [Matrix.trace, Fin.sum_univ_two]; ring

/-- The determinant of the $2 \times 2$ MSM generator vanishes due to probability conservation. -/
theorem msmGenerator_det (T12 T21 : ℝ) : (msmGenerator T12 T21).det = 0 := by
  simp [Matrix.det_fin_two]; ring

/-- Left-multiplying the $2 \times 2$ MSM generator by $(1, 1)$ gives $0$ (column-sum zero
conservation of probability mass). -/
theorem vecMul_ones_msmGenerator (T12 T21 : ℝ) :
    ![(1 : ℝ), 1] ᵥ* msmGenerator T12 T21 = 0 := by
  ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- The vector $(T_{2 \to 1}^{-1}, T_{1 \to 2}^{-1})$ of reverse transition rates (proportional to
the mean residence times $(T_{1 \to 2}, T_{2 \to 1})$) lies in the right kernel of
`msmGenerator T12 T21`, and equivalently `[T21, T12]` is stationary for `msmGenerator T21 T12`. -/
theorem msmGenerator_mulVec_inv_stationary (T12 T21 : ℝ) :
    msmGenerator T12 T21 *ᵥ ![T21⁻¹, T12⁻¹] = 0 := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- For nonzero transition times, the residence-time vector `![T12, T21]` is stationary in the right
kernel of `msmGenerator T12 T21` (so `![T21, T12]` is stationary for `msmGenerator T21 T12`). -/
theorem msmGenerator_mulVec_stationary {T12 T21 : ℝ} (h12 : T12 ≠ 0) (h21 : T21 ≠ 0) :
    msmGenerator T12 T21 *ᵥ ![T12, T21] = 0 := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h12, h21]

/-- The zero-mean mode $(1, -1)$ is a right eigenvector of `msmGenerator T12 T21` with nonzero
relaxation eigenvalue $\lambda_1 = -(T_{1 \to 2}^{-1} + T_{2 \to 1}^{-1})$. -/
theorem msmGenerator_mulVec_relaxationMode (T12 T21 : ℝ) :
    msmGenerator T12 T21 *ᵥ ![(1 : ℝ), -1] = -(T12⁻¹ + T21⁻¹) • ![(1 : ℝ), -1] := by
  ext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The inverse magnitude $|\lambda_1|^{-1}$ of the relaxation eigenvalue
$\lambda_1 = -(T_{1 \to 2}^{-1} + T_{2 \to 1}^{-1})$ of `msmGenerator T12 T21` coincides with
`msmMixingTime T12 T21`. -/
theorem inv_abs_msmEigenvalue_eq_msmMixingTime {T12 T21 : ℝ} (h12 : 0 < T12) (h21 : 0 < T21) :
    |-(T12⁻¹ + T21⁻¹)|⁻¹ = msmMixingTime T12 T21 := by
  rw [abs_neg, abs_of_pos (by positivity), msmMixingTime_apply]

end TwoStateMSM

/-! ### 2. One-Dimensional Backward Kolmogorov BVP: Existence, Positivity and Uniqueness -/

section BackwardKolmogorov1D

/-- One-dimensional backward Kolmogorov generator
$\mathcal{L} T(x) = T''(x) + (\frac{\mathrm{d}}{\mathrm{d}x} \log \nu(x)) T'(x)$ of the overdamped
Langevin diffusion $\mathrm{d}X_t = (\log \nu)'(X_t)\,\mathrm{d}t + \sqrt{2}\,\mathrm{d}W_t$. -/
def backwardGenerator1D (ν T : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (deriv T) x + deriv (fun y ↦ Real.log (ν y)) x * deriv T x

theorem backwardGenerator1D_def (ν T : ℝ → ℝ) :
    backwardGenerator1D ν T =
      fun x ↦ deriv (deriv T) x + deriv (fun y ↦ Real.log (ν y)) x * deriv T x := (rfl)

@[simp, grind =]
theorem backwardGenerator1D_apply (ν T : ℝ → ℝ) (x : ℝ) :
    backwardGenerator1D ν T x =
      deriv (deriv T) x + deriv (fun y ↦ Real.log (ν y)) x * deriv T x := (rfl)

/-- Sturm--Liouville divergence-form identity
$\mathcal{L} T(x) = \nu(x)^{-1} \frac{\mathrm{d}}{\mathrm{d}x}[\nu(x) T'(x)]$ at any point $x$ where
$\nu(x) > 0$ and both $\nu$ and $T'$ are differentiable. -/
theorem backwardGenerator1D_eq_inv_mul_deriv {ν T : ℝ → ℝ} {x : ℝ}
    (hν_pos : 0 < ν x) (hν_diff : DifferentiableAt ℝ ν x)
    (hT_deriv_diff : DifferentiableAt ℝ (deriv T) x) :
    backwardGenerator1D ν T x = (ν x)⁻¹ * deriv (fun y ↦ ν y * deriv T y) x := by
  have hlog : deriv (fun y ↦ Real.log (ν y)) x = deriv ν x / ν x :=
    (hν_diff.hasDerivAt.log hν_pos.ne').deriv
  have hprod :
      deriv (fun y ↦ ν y * deriv T y) x = deriv ν x * deriv T x + ν x * deriv (deriv T) x :=
    (hν_diff.hasDerivAt.mul hT_deriv_diff.hasDerivAt).deriv
  rw [backwardGenerator1D_apply, hlog, hprod]
  field_simp [hν_pos.ne']; ring

/-- Cumulative distribution function $F(x) = \int_{(-\infty, x]} \nu(t)\,\mathrm{d}t$ associated
with a real-valued density $\nu : \mathbb{R} \to \mathbb{R}$. -/
def densityCDF (ν : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in Iic x, ν t

theorem densityCDF_def (ν : ℝ → ℝ) : densityCDF ν = fun x ↦ ∫ t in Iic x, ν t := (rfl)

@[simp, grind =]
theorem densityCDF_apply (ν : ℝ → ℝ) (x : ℝ) : densityCDF ν x = ∫ t in Iic x, ν t := (rfl)

/-- Difference of `densityCDF` values equals the oriented interval integral of $\nu$. -/
theorem densityCDF_sub_densityCDF {ν : ℝ → ℝ} (hν_int : Integrable ν) (a x : ℝ) :
    densityCDF ν x - densityCDF ν a = ∫ t in a..x, ν t := by
  rw [densityCDF_apply, densityCDF_apply]
  exact intervalIntegral.integral_Iic_sub_Iic (a := a) (b := x)
    hν_int.integrableOn hν_int.integrableOn

/-- Fundamental theorem of calculus for `densityCDF`: if $\nu$ is continuous and integrable on
$\mathbb{R}$, then $F'(x) = \nu(x)$ everywhere. -/
theorem hasStrictDerivAt_densityCDF {ν : ℝ → ℝ} (hν_cont : Continuous ν) (hν_int : Integrable ν)
    (x : ℝ) : HasStrictDerivAt (densityCDF ν) (ν x) x := by
  have heq : densityCDF ν = fun y ↦ densityCDF ν 0 + ∫ t in (0 : ℝ)..y, ν t := by
    ext y; linarith [densityCDF_sub_densityCDF hν_int 0 y]
  rw [heq]
  exact (hν_cont.integral_hasStrictDerivAt 0 x).const_add (densityCDF ν 0)

/-- Pointwise derivative of `densityCDF` for a continuous integrable density. -/
theorem hasDerivAt_densityCDF {ν : ℝ → ℝ} (hν_cont : Continuous ν) (hν_int : Integrable ν)
    (x : ℝ) : HasDerivAt (densityCDF ν) (ν x) x :=
  (hasStrictDerivAt_densityCDF hν_cont hν_int x).hasDerivAt

/-- `deriv` form of the fundamental theorem of calculus for `densityCDF`. -/
theorem deriv_densityCDF {ν : ℝ → ℝ} (hν_cont : Continuous ν) (hν_int : Integrable ν) (x : ℝ) :
    deriv (densityCDF ν) x = ν x :=
  (hasDerivAt_densityCDF hν_cont hν_int x).deriv

/-- Continuity of `densityCDF` for a continuous integrable density. -/
theorem continuous_densityCDF {ν : ℝ → ℝ} (hν_cont : Continuous ν) (hν_int : Integrable ν) :
    Continuous (densityCDF ν) :=
  Differentiable.continuous fun x ↦ (hasDerivAt_densityCDF hν_cont hν_int x).differentiableAt

/-- `densityCDF ν x` tends to $0$ as $x \to -\infty$. -/
theorem tendsto_densityCDF_atBot (ν : ℝ → ℝ) : Tendsto (densityCDF ν) atBot (𝓝 0) := by
  simpa [densityCDF_def] using MeasureTheory.tendsto_integral_Iic_zero (f := ν) tendsto_id

/-- `densityCDF ν x` tends to $\int_{\mathbb{R}} \nu$ as $x \to +\infty$ for integrable $\nu$. -/
theorem tendsto_densityCDF_atTop_integral {ν : ℝ → ℝ} (hν_int : Integrable ν) :
    Tendsto (densityCDF ν) atTop (𝓝 (∫ t, ν t)) := by
  simpa [densityCDF_def] using
    (aecover_Iic (μ := volume) tendsto_id).integral_tendsto_of_countably_generated hν_int

/-- For an integrable density normalizing to $1$, `densityCDF ν x` tends to $1$ as
$x \to +\infty$. -/
theorem tendsto_densityCDF_atTop {ν : ℝ → ℝ} (hν_int : Integrable ν)
    (hν_mass : ∫ x, ν x = 1) : Tendsto (densityCDF ν) atTop (𝓝 1) := by
  simpa [hν_mass] using tendsto_densityCDF_atTop_integral hν_int

/-- For a continuous, integrable, everywhere strictly positive density $\nu$, `densityCDF ν` is
strictly increasing on $\mathbb{R}$. -/
theorem strictMono_densityCDF {ν : ℝ → ℝ} (hν_cont : Continuous ν) (hν_int : Integrable ν)
    (hν_pos : ∀ x, 0 < ν x) : StrictMono (densityCDF ν) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_densityCDF hν_cont hν_int) hν_pos

/-- For a continuous, integrable, everywhere strictly positive density $\nu$, `densityCDF ν x > 0`
for all $x \in \mathbb{R}$. -/
theorem densityCDF_pos {ν : ℝ → ℝ} (hν_cont : Continuous ν) (hν_int : Integrable ν)
    (hν_pos : ∀ x, 0 < ν x) (x : ℝ) : 0 < densityCDF ν x := by
  have hmono := strictMono_densityCDF hν_cont hν_int hν_pos
  have h0 : 0 ≤ densityCDF ν (x - 1) :=
    le_of_tendsto (tendsto_densityCDF_atBot ν) <|
      eventually_atBot.2 ⟨x - 1, fun _ hy ↦ hmono.monotone hy⟩
  exact h0.trans_lt (hmono (sub_one_lt x))

/-- For a continuous, integrable, strictly positive probability density $\nu$ with total mass $1$,
`densityCDF ν x < 1` for all $x \in \mathbb{R}$. -/
theorem densityCDF_lt_one {ν : ℝ → ℝ} (hν_cont : Continuous ν) (hν_int : Integrable ν)
    (hν_pos : ∀ x, 0 < ν x) (hν_mass : ∫ x, ν x = 1) (x : ℝ) : densityCDF ν x < 1 := by
  have hmono := strictMono_densityCDF hν_cont hν_int hν_pos
  have h1 : densityCDF ν (x + 1) ≤ 1 :=
    ge_of_tendsto (tendsto_densityCDF_atTop hν_int hν_mass) <|
      eventually_atTop.2 ⟨x + 1, fun _ hy ↦ hmono.monotone hy⟩
  exact (hmono (lt_add_one x)).trans_le h1

/-- General two-parameter quadrature solution
$T(x) = C_2 + C_1 \int_a^x \nu(t)^{-1}\,\mathrm{d}t - \int_a^x \frac{F(t)}{\nu(t)}\,\mathrm{d}t$
of the one-dimensional inhomogeneous backward Kolmogorov ODE $\mathcal{L} T = -1$. -/
def mfptGeneralSolution (ν : ℝ → ℝ) (a C1 C2 x : ℝ) : ℝ :=
  C2 + C1 * (∫ t in a..x, (ν t)⁻¹) - ∫ t in a..x, densityCDF ν t / ν t

theorem mfptGeneralSolution_def (ν : ℝ → ℝ) :
    mfptGeneralSolution ν =
      fun a C1 C2 x ↦ C2 + C1 * (∫ t in a..x, (ν t)⁻¹) - ∫ t in a..x, densityCDF ν t / ν t :=
  (rfl)

@[simp, grind =]
theorem mfptGeneralSolution_apply (ν : ℝ → ℝ) (a C1 C2 x : ℝ) :
    mfptGeneralSolution ν a C1 C2 x =
      C2 + C1 * (∫ t in a..x, (ν t)⁻¹) - ∫ t in a..x, densityCDF ν t / ν t := (rfl)

/-- Integration constant
$C_1 = (\int_a^b \frac{F(t)}{\nu(t)}\,\mathrm{d}t) / (\int_a^b \nu(t)^{-1}\,\mathrm{d}t)$
enforcing the two-sided absorbing boundary condition $T(a) = T(b) = 0$. -/
def mfptAbsorbingConst (ν : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (∫ t in a..b, densityCDF ν t / ν t) / ∫ t in a..b, (ν t)⁻¹

theorem mfptAbsorbingConst_def (ν : ℝ → ℝ) :
    mfptAbsorbingConst ν =
      fun a b ↦ (∫ t in a..b, densityCDF ν t / ν t) / ∫ t in a..b, (ν t)⁻¹ := (rfl)

@[simp, grind =]
theorem mfptAbsorbingConst_apply (ν : ℝ → ℝ) (a b : ℝ) :
    mfptAbsorbingConst ν a b =
      (∫ t in a..b, densityCDF ν t / ν t) / ∫ t in a..b, (ν t)⁻¹ := (rfl)

/-- Explicit two-sided absorbing MFPT solution on $[a, b]$ satisfying $T(a) = T(b) = 0$. -/
def mfptTwoSided (ν : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  mfptAbsorbingConst ν a b * (∫ t in a..x, (ν t)⁻¹) - ∫ t in a..x, densityCDF ν t / ν t

theorem mfptTwoSided_def (ν : ℝ → ℝ) :
    mfptTwoSided ν =
      fun a b x ↦
        mfptAbsorbingConst ν a b * (∫ t in a..x, (ν t)⁻¹) - ∫ t in a..x, densityCDF ν t / ν t :=
  (rfl)

@[simp, grind =]
theorem mfptTwoSided_apply (ν : ℝ → ℝ) (a b x : ℝ) :
    mfptTwoSided ν a b x =
      mfptAbsorbingConst ν a b * (∫ t in a..x, (ν t)⁻¹) - ∫ t in a..x, densityCDF ν t / ν t :=
  (rfl)

/-- `mfptTwoSided` specializes `mfptGeneralSolution` with $C_1 = \mathrm{mfptAbsorbingConst}$ and
$C_2 = 0$. -/
theorem mfptTwoSided_eq_mfptGeneralSolution (ν : ℝ → ℝ) (a b x : ℝ) :
    mfptTwoSided ν a b x = mfptGeneralSolution ν a (mfptAbsorbingConst ν a b) 0 x := by simp

private lemma continuous_inv_density {ν : ℝ → ℝ} (hν_cont : Continuous ν)
    (hν_pos : ∀ x, 0 < ν x) : Continuous fun t ↦ (ν t)⁻¹ :=
  hν_cont.inv₀ fun t ↦ (hν_pos t).ne'

private lemma continuous_cdf_div_density {ν : ℝ → ℝ} (hν_cont : Continuous ν)
    (hν_int : Integrable ν) (hν_pos : ∀ x, 0 < ν x) :
    Continuous fun t ↦ densityCDF ν t / ν t :=
  (continuous_densityCDF hν_cont hν_int).div hν_cont fun t ↦ (hν_pos t).ne'

private lemma eq_of_hasDerivAt_zero {f : ℝ → ℝ} (hf : ∀ z, HasDerivAt f 0 z) (y x : ℝ) :
    f y = f x := by
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · obtain ⟨ξ, -, hslope⟩ := exists_deriv_eq_slope f hyx
      (fun z _ ↦ (hf z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (hf z).differentiableAt.differentiableWithinAt)
    rw [(hf ξ).deriv] at hslope
    linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hyx.ne')]
  · rfl
  · obtain ⟨ξ, -, hslope⟩ := exists_deriv_eq_slope f hxy
      (fun z _ ↦ (hf z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (hf z).differentiableAt.differentiableWithinAt)
    rw [(hf ξ).deriv] at hslope
    linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hxy.ne')]

private lemma eq_of_hasDerivAt_zero_on_Ioo {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ z ∈ Ioo a b, HasDerivAt f 0 z) {y c : ℝ} (hy : y ∈ Ioo a b) (hc : c ∈ Ioo a b) :
    f y = f c := by
  rcases lt_trichotomy y c with hyc | rfl | hcy
  · have hsub : Icc y c ⊆ Ioo a b := fun z hz ↦ ⟨hy.1.trans_le hz.1, hz.2.trans_lt hc.2⟩
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f hyc
      (fun z hz ↦ (hf z (hsub hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hf z (hsub ⟨hz.1.le, hz.2.le⟩)).differentiableAt.differentiableWithinAt)
    rw [(hf ξ (hsub ⟨hξ.1.le, hξ.2.le⟩)).deriv] at hslope
    linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hyc.ne')]
  · rfl
  · have hsub : Icc c y ⊆ Ioo a b := fun z hz ↦ ⟨hc.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f hcy
      (fun z hz ↦ (hf z (hsub hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hf z (hsub ⟨hz.1.le, hz.2.le⟩)).differentiableAt.differentiableWithinAt)
    rw [(hf ξ (hsub ⟨hξ.1.le, hξ.2.le⟩)).deriv] at hslope
    linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hcy.ne')]

/-- The scale integral $\int_a^b \nu(t)^{-1}\,\mathrm{d}t$ is strictly positive for $a < b$ whenever
$\nu$ is continuous and strictly positive. -/
theorem integral_inv_density_pos {ν : ℝ → ℝ} (hν_cont : Continuous ν) (hν_pos : ∀ x, 0 < ν x)
    {a b : ℝ} (hab : a < b) : 0 < ∫ t in a..b, (ν t)⁻¹ :=
  intervalIntegral.integral_pos hab (continuous_inv_density hν_cont hν_pos).continuousOn
    (fun t _ ↦ inv_nonneg.mpr (hν_pos t).le) ⟨a, left_mem_Icc.mpr hab.le, inv_pos.mpr (hν_pos a)⟩

/-- Strict lower bound $F(a) < C_1(a, b)$ on the two-sided absorbing constant for $a < b$. -/
theorem densityCDF_lt_mfptAbsorbingConst {ν : ℝ → ℝ} (hν_cont : Continuous ν)
    (hν_int : Integrable ν) (hν_pos : ∀ x, 0 < ν x) {a b : ℝ} (hab : a < b) :
    densityCDF ν a < mfptAbsorbingConst ν a b := by
  have hI : 0 < ∫ t in a..b, (ν t)⁻¹ := integral_inv_density_pos hν_cont hν_pos hab
  rw [mfptAbsorbingConst_apply, lt_div_iff₀ hI]
  have hi1 := (continuous_inv_density hν_cont hν_pos).intervalIntegrable (μ := volume) a b
  have hi2 :=
    (continuous_cdf_div_density hν_cont hν_int hν_pos).intervalIntegrable (μ := volume) a b
  have hdiff :
      (∫ t in a..b, densityCDF ν t / ν t) - densityCDF ν a * (∫ t in a..b, (ν t)⁻¹) =
        ∫ t in a..b, (densityCDF ν t - densityCDF ν a) / ν t := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hi2 (hi1.const_mul _)]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hpos : 0 < ∫ t in a..b, (densityCDF ν t - densityCDF ν a) / ν t := by
    have hmono := strictMono_densityCDF hν_cont hν_int hν_pos
    have hcont_sub : Continuous fun t ↦ (densityCDF ν t - densityCDF ν a) / ν t :=
      ((continuous_densityCDF hν_cont hν_int).sub continuous_const).div hν_cont
        fun t ↦ (hν_pos t).ne'
    refine intervalIntegral.integral_pos hab hcont_sub.continuousOn
      (fun t ht ↦ div_nonneg (sub_nonneg.mpr (hmono.monotone ht.1.le)) (hν_pos t).le)
      ⟨b, right_mem_Icc.mpr hab.le, div_pos (sub_pos.mpr (hmono hab)) (hν_pos b)⟩
  linarith

/-- Strict upper bound $C_1(a, b) < F(b)$ on the two-sided absorbing constant for $a < b$. -/
theorem mfptAbsorbingConst_lt_densityCDF {ν : ℝ → ℝ} (hν_cont : Continuous ν)
    (hν_int : Integrable ν) (hν_pos : ∀ x, 0 < ν x) {a b : ℝ} (hab : a < b) :
    mfptAbsorbingConst ν a b < densityCDF ν b := by
  have hI : 0 < ∫ t in a..b, (ν t)⁻¹ := integral_inv_density_pos hν_cont hν_pos hab
  rw [mfptAbsorbingConst_apply, div_lt_iff₀ hI]
  have hi1 := (continuous_inv_density hν_cont hν_pos).intervalIntegrable (μ := volume) a b
  have hi2 :=
    (continuous_cdf_div_density hν_cont hν_int hν_pos).intervalIntegrable (μ := volume) a b
  have hdiff :
      densityCDF ν b * (∫ t in a..b, (ν t)⁻¹) - (∫ t in a..b, densityCDF ν t / ν t) =
        ∫ t in a..b, (densityCDF ν b - densityCDF ν t) / ν t := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hi1.const_mul _) hi2]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hpos : 0 < ∫ t in a..b, (densityCDF ν b - densityCDF ν t) / ν t := by
    have hmono := strictMono_densityCDF hν_cont hν_int hν_pos
    have hcont_sub : Continuous fun t ↦ (densityCDF ν b - densityCDF ν t) / ν t :=
      (continuous_const.sub (continuous_densityCDF hν_cont hν_int)).div hν_cont
        fun t ↦ (hν_pos t).ne'
    refine intervalIntegral.integral_pos hab hcont_sub.continuousOn
      (fun t ht ↦ div_nonneg (sub_nonneg.mpr (hmono.monotone ht.2)) (hν_pos t).le)
      ⟨a, left_mem_Icc.mpr hab.le, div_pos (sub_pos.mpr (hmono hab)) (hν_pos a)⟩
  linarith

/-- Left absorbing boundary condition $T(a) = 0$ for `mfptTwoSided`. -/
theorem mfptTwoSided_left (ν : ℝ → ℝ) (a b : ℝ) : mfptTwoSided ν a b a = 0 := by simp

/-- Right absorbing boundary condition $T(b) = 0$ for `mfptTwoSided` when $a < b$. -/
theorem mfptTwoSided_right {ν : ℝ → ℝ} (hν_cont : Continuous ν) (hν_pos : ∀ x, 0 < ν x)
    {a b : ℝ} (hab : a < b) : mfptTwoSided ν a b b = 0 := by
  have hI : (∫ t in a..b, (ν t)⁻¹) ≠ 0 := (integral_inv_density_pos hν_cont hν_pos hab).ne'
  rw [mfptTwoSided_apply, mfptAbsorbingConst_apply, div_mul_cancel₀ _ hI, sub_self]

/-- Pointwise derivative of `mfptGeneralSolution`. -/
theorem hasDerivAt_mfptGeneralSolution {ν : ℝ → ℝ} (hν_cont : Continuous ν)
    (hν_int : Integrable ν) (hν_pos : ∀ x, 0 < ν x) (a C1 C2 x : ℝ) :
    HasDerivAt (mfptGeneralSolution ν a C1 C2) ((C1 - densityCDF ν x) / ν x) x := by
  have h1 := ((continuous_inv_density hν_cont hν_pos).integral_hasStrictDerivAt a x).hasDerivAt
  have h2 :=
    ((continuous_cdf_div_density hν_cont hν_int hν_pos).integral_hasStrictDerivAt a x).hasDerivAt
  convert ((h1.const_mul C1).const_add C2).sub h2 using 1
  · ext y; simp
  · ring

/-- Pointwise derivative of `mfptTwoSided`. -/
theorem hasDerivAt_mfptTwoSided {ν : ℝ → ℝ} (hν_cont : Continuous ν) (hν_int : Integrable ν)
    (hν_pos : ∀ x, 0 < ν x) (a b x : ℝ) :
    HasDerivAt (mfptTwoSided ν a b) ((mfptAbsorbingConst ν a b - densityCDF ν x) / ν x) x := by
  have heq : mfptTwoSided ν a b = mfptGeneralSolution ν a (mfptAbsorbingConst ν a b) 0 :=
    funext (mfptTwoSided_eq_mfptGeneralSolution ν a b)
  rw [heq]
  exact hasDerivAt_mfptGeneralSolution hν_cont hν_int hν_pos a (mfptAbsorbingConst ν a b) 0 x

/-- `deriv` formula for `mfptTwoSided`. -/
theorem deriv_mfptTwoSided {ν : ℝ → ℝ} (hν_cont : Continuous ν) (hν_int : Integrable ν)
    (hν_pos : ∀ x, 0 < ν x) (a b x : ℝ) :
    deriv (mfptTwoSided ν a b) x = (mfptAbsorbingConst ν a b - densityCDF ν x) / ν x :=
  (hasDerivAt_mfptTwoSided hν_cont hν_int hν_pos a b x).deriv

/-- First integral $\nu(x) T'(x) = C_1 - F(x)$ of the backward Kolmogorov equation for
`mfptTwoSided`. -/
theorem density_mul_deriv_mfptTwoSided {ν : ℝ → ℝ} (hν_cont : Continuous ν)
    (hν_int : Integrable ν) (hν_pos : ∀ x, 0 < ν x) (a b x : ℝ) :
    ν x * deriv (mfptTwoSided ν a b) x = mfptAbsorbingConst ν a b - densityCDF ν x := by
  rw [deriv_mfptTwoSided hν_cont hν_int hν_pos a b x, mul_div_cancel₀ _ (hν_pos x).ne']

/-- Every `mfptGeneralSolution` satisfies $\mathcal{L} T(x) = -1$ at any point $x$ where $\nu$ is
differentiable. -/
theorem backwardGenerator1D_mfptGeneralSolution {ν : ℝ → ℝ} (hν_cont : Continuous ν)
    (hν_int : Integrable ν) (hν_pos : ∀ y, 0 < ν y) {x : ℝ} (hν_diff : DifferentiableAt ℝ ν x)
    (a C1 C2 : ℝ) :
    backwardGenerator1D ν (mfptGeneralSolution ν a C1 C2) x = -1 := by
  have hderiv_eq :
      deriv (mfptGeneralSolution ν a C1 C2) = fun y ↦ (C1 - densityCDF ν y) / ν y :=
    funext fun y ↦ (hasDerivAt_mfptGeneralSolution hν_cont hν_int hν_pos a C1 C2 y).deriv
  have hT2 : DifferentiableAt ℝ (deriv (mfptGeneralSolution ν a C1 C2)) x := by
    rw [hderiv_eq]
    exact ((differentiableAt_const C1).sub
      (hasDerivAt_densityCDF hν_cont hν_int x).differentiableAt).div hν_diff (hν_pos x).ne'
  rw [backwardGenerator1D_eq_inv_mul_deriv (hν_pos x) hν_diff hT2]
  have hprod_eq :
      (fun y ↦ ν y * deriv (mfptGeneralSolution ν a C1 C2) y) = fun y ↦ C1 - densityCDF ν y := by
    ext y; rw [hderiv_eq, mul_div_cancel₀ _ (hν_pos y).ne']
  rw [hprod_eq, ((hasDerivAt_densityCDF hν_cont hν_int x).const_sub C1).deriv]
  field_simp [(hν_pos x).ne']

/-- `mfptTwoSided ν a b` solves the backward Kolmogorov equation $\mathcal{L} T(x) = -1$ on
$(a, b)$ whenever $\nu$ is differentiable on $(a, b)$. -/
theorem backwardGenerator1D_mfptTwoSided {ν : ℝ → ℝ} (hν_cont : Continuous ν)
    (hν_int : Integrable ν) (hν_pos : ∀ y, 0 < ν y) {a b : ℝ}
    (hν_diff : DifferentiableOn ℝ ν (Ioo a b)) {x : ℝ} (hx : x ∈ Ioo a b) :
    backwardGenerator1D ν (mfptTwoSided ν a b) x = -1 := by
  have hdiff_at : DifferentiableAt ℝ ν x :=
    (hν_diff x hx).differentiableAt (Ioo_mem_nhds hx.1 hx.2)
  rw [funext (mfptTwoSided_eq_mfptGeneralSolution ν a b)]
  exact backwardGenerator1D_mfptGeneralSolution hν_cont hν_int hν_pos hdiff_at
    a (mfptAbsorbingConst ν a b) 0

/-- Strict interior positivity of the two-sided absorbing MFPT: $T(x) > 0$ for every
$x \in (a, b)$. -/
theorem mfptTwoSided_pos {ν : ℝ → ℝ} (hν_cont : Continuous ν) (hν_int : Integrable ν)
    (hν_pos : ∀ y, 0 < ν y) {a b x : ℝ} (hx : x ∈ Ioo a b) :
    0 < mfptTwoSided ν a b x := by
  have hab : a < b := hx.1.trans hx.2
  have hmonoF := strictMono_densityCDF hν_cont hν_int hν_pos
  have hcontT : Continuous (mfptTwoSided ν a b) :=
    Differentiable.continuous fun y ↦
      (hasDerivAt_mfptTwoSided hν_cont hν_int hν_pos a b y).differentiableAt
  rcases le_or_gt (densityCDF ν x) (mfptAbsorbingConst ν a b) with hle | hgt
  · have hinc : StrictMonoOn (mfptTwoSided ν a b) (Icc a x) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc a x) hcontT.continuousOn ?_
      rw [interior_Icc]
      intro t ht
      rw [deriv_mfptTwoSided hν_cont hν_int hν_pos a b t]
      exact div_pos (sub_pos.mpr ((hmonoF ht.2).trans_le hle)) (hν_pos t)
    have hlt := hinc (left_mem_Icc.mpr hx.1.le) (right_mem_Icc.mpr hx.1.le) hx.1
    rwa [mfptTwoSided_left] at hlt
  · have hdec : StrictAntiOn (mfptTwoSided ν a b) (Icc x b) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc x b) hcontT.continuousOn ?_
      rw [interior_Icc]
      intro t ht
      rw [deriv_mfptTwoSided hν_cont hν_int hν_pos a b t]
      exact div_neg_of_neg_of_pos (sub_neg.mpr (hgt.trans (hmonoF ht.1))) (hν_pos t)
    have hlt := hdec (left_mem_Icc.mpr hx.2.le) (right_mem_Icc.mpr hx.2.le) hx.2
    rwa [mfptTwoSided_right hν_cont hν_pos hab] at hlt

/-- Uniqueness for the one-dimensional backward Kolmogorov Dirichlet boundary-value problem: any
function $T$ continuous on $[a, b]$ with $T(a) = T(b) = 0$ such that $T$ and $T'$ are differentiable
on $(a, b)$ and satisfy $\mathcal{L} T = -1$ on $(a, b)$ coincides with `mfptTwoSided ν a b` at
every point of $[a, b]$. -/
theorem eq_mfptTwoSided_of_bvp {ν T : ℝ → ℝ} (hν_cont : Continuous ν) (hν_int : Integrable ν)
    (hν_pos : ∀ x, 0 < ν x) {a b : ℝ} (hab : a < b)
    (hν_diff : DifferentiableOn ℝ ν (Ioo a b))
    (hT_cont : ContinuousOn T (Icc a b))
    (hT_int : ∀ x ∈ Ioo a b,
      DifferentiableAt ℝ T x ∧ DifferentiableAt ℝ (deriv T) x ∧ backwardGenerator1D ν T x = -1)
    (hTa : T a = 0) (hTb : T b = 0) {x : ℝ} (hx : x ∈ Icc a b) :
    T x = mfptTwoSided ν a b x := by
  let T₀ : ℝ → ℝ := mfptTwoSided ν a b
  let D : ℝ → ℝ := fun y ↦ T y - T₀ y
  have hT₀_diff : ∀ y, DifferentiableAt ℝ T₀ y :=
    fun y ↦ (hasDerivAt_mfptTwoSided hν_cont hν_int hν_pos a b y).differentiableAt
  have hD_cont : ContinuousOn D (Icc a b) :=
    hT_cont.sub (Differentiable.continuous hT₀_diff).continuousOn
  have hDa : D a = 0 := by
    change T a - mfptTwoSided ν a b a = 0; rw [hTa, mfptTwoSided_left, sub_self]
  have hDb : D b = 0 := by
    change T b - mfptTwoSided ν a b b = 0
    rw [hTb, mfptTwoSided_right hν_cont hν_pos hab, sub_self]
  have hD_diff : ∀ y ∈ Ioo a b, DifferentiableAt ℝ D y :=
    fun y hy ↦ (hT_int y hy).1.sub (hT₀_diff y)
  have hderivD_eqOn : ∀ y ∈ Ioo a b, deriv D y = deriv T y - deriv T₀ y :=
    fun y hy ↦ deriv_sub (hT_int y hy).1 (hT₀_diff y)
  have hT₀_deriv_diff : ∀ y ∈ Ioo a b, DifferentiableAt ℝ (deriv T₀) y := by
    intro y hy
    have hνy : DifferentiableAt ℝ ν y := (hν_diff y hy).differentiableAt (Ioo_mem_nhds hy.1 hy.2)
    rw [funext (deriv_mfptTwoSided hν_cont hν_int hν_pos a b)]
    exact ((differentiableAt_const _).sub
      (hasDerivAt_densityCDF hν_cont hν_int y).differentiableAt).div hνy (hν_pos y).ne'
  have hflux_deriv_zero : ∀ y ∈ Ioo a b, HasDerivAt (fun z ↦ ν z * deriv D z) 0 y := by
    intro y hy
    have hνy : DifferentiableAt ℝ ν y := (hν_diff y hy).differentiableAt (Ioo_mem_nhds hy.1 hy.2)
    have h_ev : deriv D =ᶠ[𝓝 y] fun z ↦ deriv T z - deriv T₀ z := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz using hderivD_eqOn z hz
    have hD2 : DifferentiableAt ℝ (deriv D) y :=
      ((hT_int y hy).2.1.sub (hT₀_deriv_diff y hy)).congr_of_eventuallyEq h_ev
    have hD2_val : deriv (deriv D) y = deriv (deriv T) y - deriv (deriv T₀) y := by
      rw [h_ev.deriv_eq]
      exact ((hT_int y hy).2.1.hasDerivAt.sub (hT₀_deriv_diff y hy).hasDerivAt).deriv
    have hgenD : backwardGenerator1D ν D y = 0 := by
      have hgen0 := backwardGenerator1D_mfptTwoSided hν_cont hν_int hν_pos hν_diff hy
      have hgenT := (hT_int y hy).2.2
      rw [backwardGenerator1D_apply, hD2_val, hderivD_eqOn y hy]
      rw [backwardGenerator1D_apply] at hgen0 hgenT; linarith
    have hsl := backwardGenerator1D_eq_inv_mul_deriv (hν_pos y) hνy hD2
    rw [hgenD] at hsl
    have hzero : deriv (fun z ↦ ν z * deriv D z) y = 0 :=
      (mul_eq_zero.mp hsl.symm).resolve_left (inv_ne_zero (hν_pos y).ne')
    exact hzero ▸ (hνy.mul hD2).hasDerivAt
  obtain ⟨c, hc_mem, hc_zero⟩ : ∃ c ∈ Ioo a b, deriv D c = 0 := by
    obtain ⟨c, hc_mem, hc_slope⟩ :=
      exists_deriv_eq_slope D hab hD_cont fun y hy ↦ (hD_diff y hy).differentiableWithinAt
    exact ⟨c, hc_mem, by rw [hc_slope, hDa, hDb, sub_self, zero_div]⟩
  have hderivD_zero : ∀ y ∈ Ioo a b, deriv D y = 0 := by
    intro y hy
    have hF : ν y * deriv D y = ν c * deriv D c :=
      eq_of_hasDerivAt_zero_on_Ioo hflux_deriv_zero hy hc_mem
    rw [hc_zero, mul_zero] at hF
    exact (mul_eq_zero.mp hF).resolve_left (hν_pos y).ne'
  suffices hDx : D x = 0 by change T x - mfptTwoSided ν a b x = 0 at hDx; linarith
  rcases hx.1.eq_or_lt with rfl | hax
  · exact hDa
  · obtain ⟨ξ, hξ, hslope⟩ :=
      exists_deriv_eq_slope D hax (hD_cont.mono (Icc_subset_Icc_right hx.2))
        fun z hz ↦ (hD_diff z ⟨hz.1, hz.2.trans_le hx.2⟩).differentiableWithinAt
    rw [hderivD_zero ξ ⟨hξ.1, hξ.2.trans_le hx.2⟩, hDa, sub_zero] at hslope
    exact (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hax.ne')

end BackwardKolmogorov1D

/-! ### 3. One-Sided Infinite-Boundary and Reflecting Limits -/

section OneSidedLimits

/-- Mixed absorbing-reflecting MFPT solution
$T(x) = \int_a^x \frac{F(b) - F(t)}{\nu(t)}\,\mathrm{d}t$ satisfying $T(a) = 0$, $T'(b) = 0$, and
$\mathcal{L} T = -1$. -/
def mfptReflectingRight (ν : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  ∫ t in a..x, (densityCDF ν b - densityCDF ν t) / ν t

theorem mfptReflectingRight_def (ν : ℝ → ℝ) :
    mfptReflectingRight ν =
      fun a b x ↦ ∫ t in a..x, (densityCDF ν b - densityCDF ν t) / ν t := (rfl)

@[simp, grind =]
theorem mfptReflectingRight_apply (ν : ℝ → ℝ) (a b x : ℝ) :
    mfptReflectingRight ν a b x = ∫ t in a..x, (densityCDF ν b - densityCDF ν t) / ν t := (rfl)

/-- Right-to-left one-sided MFPT
$T_{\{y \le a\}}(x) = \int_a^x \frac{1 - F(t)}{\nu(t)}\,\mathrm{d}t$ obtained as $b \to +\infty$. -/
def mfptRightToLeft (ν : ℝ → ℝ) (a x : ℝ) : ℝ := ∫ t in a..x, (1 - densityCDF ν t) / ν t

theorem mfptRightToLeft_def (ν : ℝ → ℝ) :
    mfptRightToLeft ν = fun a x ↦ ∫ t in a..x, (1 - densityCDF ν t) / ν t := (rfl)

@[simp, grind =]
theorem mfptRightToLeft_apply (ν : ℝ → ℝ) (a x : ℝ) :
    mfptRightToLeft ν a x = ∫ t in a..x, (1 - densityCDF ν t) / ν t := (rfl)

/-- Left-to-right one-sided MFPT $T_{\{y \ge b\}}(x) = \int_x^b \frac{F(t)}{\nu(t)}\,\mathrm{d}t$
obtained as $a \to -\infty$. -/
def mfptLeftToRight (ν : ℝ → ℝ) (x b : ℝ) : ℝ := ∫ t in x..b, densityCDF ν t / ν t

theorem mfptLeftToRight_def (ν : ℝ → ℝ) :
    mfptLeftToRight ν = fun x b ↦ ∫ t in x..b, densityCDF ν t / ν t := (rfl)

@[simp, grind =]
theorem mfptLeftToRight_apply (ν : ℝ → ℝ) (x b : ℝ) :
    mfptLeftToRight ν x b = ∫ t in x..b, densityCDF ν t / ν t := (rfl)

/-- `mfptReflectingRight ν a b` coincides with `mfptGeneralSolution` for $C_1 = F(b)$ and
$C_2 = 0$. -/
theorem mfptReflectingRight_eq_mfptGeneralSolution {ν : ℝ → ℝ} (hν_cont : Continuous ν)
    (hν_int : Integrable ν) (hν_pos : ∀ x, 0 < ν x) (a b x : ℝ) :
    mfptReflectingRight ν a b x = mfptGeneralSolution ν a (densityCDF ν b) 0 x := by
  have h1 := (continuous_inv_density hν_cont hν_pos).intervalIntegrable (μ := volume) a x
  have h2 := (continuous_cdf_div_density hν_cont hν_int hν_pos).intervalIntegrable (μ := volume) a x
  rw [mfptReflectingRight_apply, mfptGeneralSolution_apply, zero_add,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (h1.const_mul _) h2]
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

/-- Left absorbing boundary condition $T(a) = 0$ for `mfptReflectingRight`. -/
theorem mfptReflectingRight_left (ν : ℝ → ℝ) (a b : ℝ) : mfptReflectingRight ν a b a = 0 := by simp

/-- Right reflecting boundary condition $T'(b) = 0$ for `mfptReflectingRight`. -/
theorem deriv_mfptReflectingRight_right {ν : ℝ → ℝ} (hν_cont : Continuous ν)
    (hν_int : Integrable ν) (hν_pos : ∀ x, 0 < ν x) (a b : ℝ) :
    deriv (mfptReflectingRight ν a b) b = 0 := by
  rw [funext (mfptReflectingRight_eq_mfptGeneralSolution hν_cont hν_int hν_pos a b),
    (hasDerivAt_mfptGeneralSolution hν_cont hν_int hν_pos a (densityCDF ν b) 0 b).deriv]
  simp

/-- `mfptReflectingRight ν a b` solves $\mathcal{L} T(x) = -1$ wherever $\nu$ is differentiable. -/
theorem backwardGenerator1D_mfptReflectingRight {ν : ℝ → ℝ} (hν_cont : Continuous ν)
    (hν_int : Integrable ν) (hν_pos : ∀ y, 0 < ν y) {x : ℝ} (hν_diff : DifferentiableAt ℝ ν x)
    (a b : ℝ) : backwardGenerator1D ν (mfptReflectingRight ν a b) x = -1 := by
  rw [funext (mfptReflectingRight_eq_mfptGeneralSolution hν_cont hν_int hν_pos a b)]
  exact backwardGenerator1D_mfptGeneralSolution hν_cont hν_int hν_pos hν_diff a (densityCDF ν b) 0

/-- Cauchy--Schwarz lower bound
$(b - a)^2 \le (\int_a^b \nu(t)\,\mathrm{d}t) (\int_a^b \nu(t)^{-1}\,\mathrm{d}t)$ for any
continuous strictly positive density on $[a, b]$ with $a \le b$. -/
theorem sq_sub_le_integral_mul_integral_inv {ν : ℝ → ℝ} (hν_cont : Continuous ν)
    (hν_pos : ∀ x, 0 < ν x) {a b : ℝ} (hab : a ≤ b) :
    (b - a) ^ 2 ≤ (∫ t in a..b, ν t) * (∫ t in a..b, (ν t)⁻¹) := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  let A : ℝ := ∫ t in a..b, ν t
  let B : ℝ := ∫ t in a..b, (ν t)⁻¹
  have hA_pos : 0 < A :=
    intervalIntegral.integral_pos hab' hν_cont.continuousOn (fun t _ ↦ (hν_pos t).le)
      ⟨a, left_mem_Icc.mpr hab, hν_pos a⟩
  let r : ℝ := (b - a) / A
  have hquad_nonneg : 0 ≤ ∫ t in a..b, ((r * ν t - 1) ^ 2 / ν t) :=
    intervalIntegral.integral_nonneg hab fun t _ ↦ div_nonneg (sq_nonneg _) (hν_pos t).le
  have hquad_expand :
      (∫ t in a..b, ((r * ν t - 1) ^ 2 / ν t)) = r ^ 2 * A - 2 * r * (b - a) + B := by
    have hcongr :
        (∫ t in a..b, ((r * ν t - 1) ^ 2 / ν t)) =
          ∫ t in a..b, ((r ^ 2 * ν t - 2 * r) + (ν t)⁻¹) :=
      intervalIntegral.integral_congr fun t _ ↦ by field_simp [(hν_pos t).ne']; ring
    have hi_ν := hν_cont.intervalIntegrable (μ := volume) a b
    have hi_inv := (continuous_inv_density hν_cont hν_pos).intervalIntegrable (μ := volume) a b
    have hi_const : IntervalIntegrable (fun _ : ℝ ↦ (2 * r : ℝ)) volume a b :=
      intervalIntegrable_const
    rw [hcongr,
      intervalIntegral.integral_add ((hi_ν.const_mul (r ^ 2)).sub hi_const) hi_inv,
      intervalIntegral.integral_sub (hi_ν.const_mul (r ^ 2)) hi_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hquad_expand] at hquad_nonneg
  have hmul : 0 ≤ A * (r ^ 2 * A - 2 * r * (b - a) + B) := mul_nonneg hA_pos.le hquad_nonneg
  have hsimp : A * (r ^ 2 * A - 2 * r * (b - a) + B) = A * B - (b - a) ^ 2 := by
    dsimp [r]; field_simp [hA_pos.ne']; ring
  linarith

/-- Quadratic lower bound $(b - a)^2 \le \int_a^b \nu(t)^{-1}\,\mathrm{d}t$ for any continuous,
strictly positive probability density $\nu$ with $\int_{\mathbb{R}} \nu = 1$ and $a \le b$. -/
theorem sq_sub_le_integral_inv_density {ν : ℝ → ℝ} (hν_cont : Continuous ν)
    (hν_int : Integrable ν) (hν_pos : ∀ x, 0 < ν x) (hν_mass : ∫ x, ν x = 1)
    {a b : ℝ} (hab : a ≤ b) : (b - a) ^ 2 ≤ ∫ t in a..b, (ν t)⁻¹ := by
  have hcs := sq_sub_le_integral_mul_integral_inv hν_cont hν_pos hab
  have hA_le_one : (∫ t in a..b, ν t) ≤ 1 := by
    rw [intervalIntegral.integral_of_le hab, ← hν_mass]
    exact setIntegral_le_integral hν_int (ae_of_all _ fun t ↦ (hν_pos t).le)
  have hB_nonneg : 0 ≤ ∫ t in a..b, (ν t)⁻¹ :=
    intervalIntegral.integral_nonneg hab fun t _ ↦ inv_nonneg.mpr (hν_pos t).le
  nlinarith

/-- Unconditional divergence $\int_a^b \nu(t)^{-1}\,\mathrm{d}t \to +\infty$ as $b \to +\infty$ for
every continuous, strictly positive probability density $\nu$. -/
theorem tendsto_integral_inv_density_atTop {ν : ℝ → ℝ} (hν_cont : Continuous ν)
    (hν_int : Integrable ν) (hν_pos : ∀ x, 0 < ν x) (hν_mass : ∫ x, ν x = 1) (a : ℝ) :
    Tendsto (fun b ↦ ∫ t in a..b, (ν t)⁻¹) atTop atTop := by
  have hsub : Tendsto (fun b : ℝ ↦ b - a) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-a) tendsto_id).congr fun b ↦ (sub_eq_add_neg b a).symm
  have hsq : Tendsto (fun b : ℝ ↦ (b - a) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hsub
  refine tendsto_atTop_mono' atTop ?_ hsq
  filter_upwards [Ici_mem_atTop a] with b hb
  exact sq_sub_le_integral_inv_density hν_cont hν_int hν_pos hν_mass hb

/-- Unconditional limit $\lim_{b \to +\infty} C_1(a, b) = 1$ of the two-sided absorbing constant for
every continuous, strictly positive probability density $\nu$ with $\int_{\mathbb{R}} \nu = 1$. -/
theorem tendsto_mfptAbsorbingConst_atTop {ν : ℝ → ℝ} (hν_cont : Continuous ν)
    (hν_int : Integrable ν) (hν_pos : ∀ x, 0 < ν x) (hν_mass : ∫ x, ν x = 1) (a : ℝ) :
    Tendsto (mfptAbsorbingConst ν a) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hF_top := tendsto_densityCDF_atTop hν_int hν_mass
  rw [Metric.tendsto_atTop] at hF_top
  obtain ⟨M₀, hM₀⟩ := hF_top (ε / 2) (half_pos hε)
  let M : ℝ := max (a + 1) M₀
  have haM : a < M := (lt_add_one a).trans_le (le_max_left _ _)
  have hM_ge : M₀ ≤ M := le_max_right _ _
  have hcont_inv := continuous_inv_density hν_cont hν_pos
  have hcont_rem : Continuous fun t ↦ (1 - densityCDF ν t) / ν t :=
    (continuous_const.sub (continuous_densityCDF hν_cont hν_int)).div hν_cont fun t ↦ (hν_pos t).ne'
  let K : ℝ := ∫ t in a..M, (1 - densityCDF ν t) / ν t
  have hK_div_zero : Tendsto (fun b ↦ K / ∫ t in a..b, (ν t)⁻¹) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_integral_inv_density_atTop hν_cont hν_int hν_pos hν_mass a)
  rw [Metric.tendsto_atTop] at hK_div_zero
  obtain ⟨B₀, hB₀⟩ := hK_div_zero (ε / 2) (half_pos hε)
  refine ⟨max (M + 1) B₀, fun b hb ↦ ?_⟩
  have hMb : M < b := (lt_add_one M).trans_le ((le_max_left _ _).trans hb)
  have hab : a < b := haM.trans hMb
  have hIb_pos : 0 < ∫ t in a..b, (ν t)⁻¹ := integral_inv_density_pos hν_cont hν_pos hab
  have h1_sub :
      1 - mfptAbsorbingConst ν a b =
        (∫ t in a..b, (1 - densityCDF ν t) / ν t) / ∫ t in a..b, (ν t)⁻¹ := by
    rw [mfptAbsorbingConst_apply, one_sub_div hIb_pos.ne']
    congr 1
    rw [← intervalIntegral.integral_sub (hcont_inv.intervalIntegrable (μ := volume) a b)
      ((continuous_cdf_div_density hν_cont hν_int hν_pos).intervalIntegrable (μ := volume) a b)]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hrem_nonneg : 0 ≤ 1 - mfptAbsorbingConst ν a b := by
    rw [h1_sub]
    refine div_nonneg (intervalIntegral.integral_nonneg hab.le fun t _ ↦ ?_) hIb_pos.le
    exact div_nonneg (sub_nonneg.mpr (densityCDF_lt_one hν_cont hν_int hν_pos hν_mass t).le)
      (hν_pos t).le
  have hsplit :
      (∫ t in a..b, (1 - densityCDF ν t) / ν t) = K + ∫ t in M..b, (1 - densityCDF ν t) / ν t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_rem.intervalIntegrable (μ := volume) a M)
      (hcont_rem.intervalIntegrable (μ := volume) M b)).symm
  have htail :
      (∫ t in M..b, (1 - densityCDF ν t) / ν t) ≤ (ε / 2) * ∫ t in a..b, (ν t)⁻¹ := by
    have htail1 :
        (∫ t in M..b, (1 - densityCDF ν t) / ν t) ≤ ∫ t in M..b, (ε / 2) * (ν t)⁻¹ := by
      refine intervalIntegral.integral_mono_on hMb.le
        (hcont_rem.intervalIntegrable (μ := volume) M b)
        ((hcont_inv.intervalIntegrable (μ := volume) M b).const_mul (ε / 2)) fun t ht ↦ ?_
      have hFt_close := hM₀ t (hM_ge.trans ht.1)
      rw [Real.dist_eq, abs_lt] at hFt_close
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (hν_pos t).le)
    have htail2 : (∫ t in M..b, (ν t)⁻¹) ≤ ∫ t in a..b, (ν t)⁻¹ := by
      have hadj := (intervalIntegral.integral_add_adjacent_intervals
        (hcont_inv.intervalIntegrable (μ := volume) a M)
        (hcont_inv.intervalIntegrable (μ := volume) M b)).symm
      linarith [(integral_inv_density_pos hν_cont hν_pos haM).le]
    rw [intervalIntegral.integral_const_mul] at htail1
    exact htail1.trans (mul_le_mul_of_nonneg_left htail2 (half_pos hε).le)
  have hKb_small : K / (∫ t in a..b, (ν t)⁻¹) < ε / 2 := by
    have hdist := hB₀ b ((le_max_right _ _).trans hb)
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans_lt hdist
  have h1_lt : 1 - mfptAbsorbingConst ν a b < ε := by
    rw [h1_sub, hsplit, add_div]
    linarith [(div_le_iff₀ hIb_pos).mpr htail]
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hrem_nonneg]
  exact h1_lt

/-- Pointwise convergence $\lim_{b \to +\infty} T_{[a, b]}^{\mathrm{abs}}(x) = T_{\{y \le a\}}(x)$
of the two-sided absorbing MFPT to the right-to-left one-sided MFPT. -/
theorem tendsto_mfptTwoSided_atTop {ν : ℝ → ℝ} (hν_cont : Continuous ν) (hν_int : Integrable ν)
    (hν_pos : ∀ x, 0 < ν x) (hν_mass : ∫ x, ν x = 1) (a x : ℝ) :
    Tendsto (fun b ↦ mfptTwoSided ν a b x) atTop (𝓝 (mfptRightToLeft ν a x)) := by
  have hlim := ((tendsto_mfptAbsorbingConst_atTop hν_cont hν_int hν_pos hν_mass a).mul_const
    (∫ t in a..x, (ν t)⁻¹)).sub_const (∫ t in a..x, densityCDF ν t / ν t)
  have hrhs : 1 * (∫ t in a..x, (ν t)⁻¹) - (∫ t in a..x, densityCDF ν t / ν t) =
      mfptRightToLeft ν a x := by
    rw [one_mul, mfptRightToLeft_apply, ← intervalIntegral.integral_sub
      ((continuous_inv_density hν_cont hν_pos).intervalIntegrable (μ := volume) a x)
      ((continuous_cdf_div_density hν_cont hν_int hν_pos).intervalIntegrable (μ := volume) a x)]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rwa [hrhs] at hlim

/-- Pointwise convergence $\lim_{b \to +\infty} T_{[a, b]}^{\mathrm{refl}}(x) = T_{\{y \le a\}}(x)$
of the right-reflecting MFPT to the same right-to-left one-sided MFPT. -/
theorem tendsto_mfptReflectingRight_atTop {ν : ℝ → ℝ} (hν_cont : Continuous ν)
    (hν_int : Integrable ν) (hν_pos : ∀ x, 0 < ν x) (hν_mass : ∫ x, ν x = 1) (a x : ℝ) :
    Tendsto (fun b ↦ mfptReflectingRight ν a b x) atTop (𝓝 (mfptRightToLeft ν a x)) := by
  have hlim := ((tendsto_densityCDF_atTop hν_int hν_mass).mul_const
    (∫ t in a..x, (ν t)⁻¹)).sub_const (∫ t in a..x, densityCDF ν t / ν t)
  have hrhs : 1 * (∫ t in a..x, (ν t)⁻¹) - (∫ t in a..x, densityCDF ν t / ν t) =
      mfptRightToLeft ν a x := by
    rw [one_mul, mfptRightToLeft_apply, ← intervalIntegral.integral_sub
      ((continuous_inv_density hν_cont hν_pos).intervalIntegrable (μ := volume) a x)
      ((continuous_cdf_div_density hν_cont hν_int hν_pos).intervalIntegrable (μ := volume) a x)]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hrhs] at hlim
  exact hlim.congr fun b ↦ by
    rw [mfptReflectingRight_eq_mfptGeneralSolution hν_cont hν_int hν_pos a b x,
      mfptGeneralSolution_apply, zero_add]

private lemma densityCDF_comp_neg {ν : ℝ → ℝ} (hν_cont : Continuous ν) (hν_int : Integrable ν)
    (hν_mass : ∫ x, ν x = 1) (t : ℝ) :
    densityCDF (fun u ↦ ν (-u)) (-t) = 1 - densityCDF ν t := by
  let ν' : ℝ → ℝ := fun u ↦ ν (-u)
  have hν'_cont : Continuous ν' := hν_cont.comp continuous_neg
  have hν'_int : Integrable ν' := hν_int.comp_neg
  let G : ℝ → ℝ := fun y ↦ densityCDF ν' (-y) - (1 - densityCDF ν y)
  have hG_deriv : ∀ y, HasDerivAt G 0 y := by
    intro y
    have hd : HasDerivAt (fun z ↦ densityCDF ν' (-z)) (ν' (-y) * -1) y :=
      (hasDerivAt_densityCDF hν'_cont hν'_int (-y)).comp y (hasDerivAt_neg y)
    have h1 : HasDerivAt (fun z ↦ densityCDF ν' (-z)) (-ν y) y := by
      have hv : ν' (-y) * -1 = -ν y := by change ν (- -y) * -1 = -ν y; rw [neg_neg]; ring
      rwa [hv] at hd
    have h2 : HasDerivAt (fun z ↦ 1 - densityCDF ν z) (-ν y) y := by
      simpa using (hasDerivAt_densityCDF hν_cont hν_int y).const_sub 1
    convert h1.sub h2 using 1; ring
  have hG_const : ∀ y, G y = G t := fun y ↦ eq_of_hasDerivAt_zero hG_deriv y t
  have hG_lim : Tendsto G atTop (𝓝 0) := by
    have h1 : Tendsto (fun y ↦ densityCDF ν' (-y)) atTop (𝓝 0) :=
      (tendsto_densityCDF_atBot ν').comp tendsto_neg_atTop_atBot
    have h2 : Tendsto (fun y ↦ 1 - densityCDF ν y) atTop (𝓝 0) := by
      have hs := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_densityCDF_atTop hν_int hν_mass)
      rwa [sub_self] at hs
    have hs := h1.sub h2; rw [sub_self] at hs
    exact hs.congr fun _ ↦ rfl
  have hGt_zero : G t = 0 :=
    tendsto_nhds_unique ((tendsto_const_nhds (x := G t)).congr fun y ↦ (hG_const y).symm) hG_lim
  change densityCDF ν' (-t) - (1 - densityCDF ν t) = 0 at hGt_zero; linarith

/-- Coordinate-reversal identity relating the left-to-right MFPT under $\nu$ on $[x, b]$ to the
right-to-left MFPT under $u \mapsto \nu(-u)$ on $[-b, -x]$. -/
theorem mfptLeftToRight_eq_mfptRightToLeft_neg {ν : ℝ → ℝ} (hν_cont : Continuous ν)
    (hν_int : Integrable ν) (hν_mass : ∫ y, ν y = 1) (x b : ℝ) :
    mfptLeftToRight ν x b = mfptRightToLeft (fun u ↦ ν (-u)) (-b) (-x) := by
  rw [mfptLeftToRight_apply, mfptRightToLeft_apply,
    ← intervalIntegral.integral_comp_neg (a := x) (b := b)
      (fun u ↦ (1 - densityCDF (fun v ↦ ν (-v)) u) / ν (-u))]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [densityCDF_comp_neg hν_cont hν_int hν_mass t, neg_neg]; ring

/-- Dual unconditional limit
$\lim_{a \to -\infty} T_{[a, b]}^{\mathrm{abs}}(x) = T_{\{y \ge b\}}(x)$ of the two-sided absorbing
MFPT to the left-to-right one-sided MFPT. -/
theorem tendsto_mfptTwoSided_atBot {ν : ℝ → ℝ} (hν_cont : Continuous ν) (hν_int : Integrable ν)
    (hν_pos : ∀ x, 0 < ν x) (hν_mass : ∫ x, ν x = 1) (b x : ℝ) :
    Tendsto (fun a ↦ mfptTwoSided ν a b x) atBot (𝓝 (mfptLeftToRight ν x b)) := by
  let ν' : ℝ → ℝ := fun u ↦ ν (-u)
  have hν'_cont : Continuous ν' := hν_cont.comp continuous_neg
  have hν'_int : Integrable ν' := hν_int.comp_neg
  have hν'_pos : ∀ u, 0 < ν' u := fun u ↦ hν_pos (-u)
  have hν'_mass : ∫ u, ν' u = 1 := by
    have hsub := ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_densityCDF_atBot ν)).comp
      tendsto_neg_atTop_atBot
    rw [sub_zero] at hsub
    exact tendsto_nhds_unique (tendsto_densityCDF_atTop_integral hν'_int)
      (hsub.congr fun u ↦ by
        simpa [ν', Function.comp_apply] using
          (densityCDF_comp_neg hν_cont hν_int hν_mass (-u)).symm)
  have hlim := (tendsto_mfptTwoSided_atTop hν'_cont hν'_int hν'_pos hν'_mass (-b) (-x)).comp
    tendsto_neg_atBot_atTop
  rw [mfptLeftToRight_eq_mfptRightToLeft_neg hν_cont hν_int hν_mass x b]
  refine hlim.congr' ?_
  filter_upwards [Iio_mem_atBot b] with a hab
  dsimp [Function.comp_apply]
  have hI_pos : 0 < ∫ t in a..b, (ν t)⁻¹ := integral_inv_density_pos hν_cont hν_pos hab
  have hinv_aux : ∀ p : ℝ, (∫ u in (-b)..(-p), (ν' u)⁻¹) = ∫ t in p..b, (ν t)⁻¹ := fun p ↦ by
    rw [← intervalIntegral.integral_comp_neg (a := p) (b := b) (fun u ↦ (ν' u)⁻¹)]
    exact intervalIntegral.integral_congr fun t _ ↦ by change (ν (- -t))⁻¹ = (ν t)⁻¹; rw [neg_neg]
  have hcdf_aux : ∀ p : ℝ, (∫ u in (-b)..(-p), densityCDF ν' u / ν' u) =
      (∫ t in p..b, (ν t)⁻¹) - ∫ t in p..b, densityCDF ν t / ν t := fun p ↦ by
    rw [← intervalIntegral.integral_comp_neg (a := p) (b := b) (fun u ↦ densityCDF ν' u / ν' u),
      ← intervalIntegral.integral_sub
        ((continuous_inv_density hν_cont hν_pos).intervalIntegrable (μ := volume) p b)
        ((continuous_cdf_div_density hν_cont hν_int hν_pos).intervalIntegrable (μ := volume) p b)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    change densityCDF ν' (-t) / ν (- -t) = (ν t)⁻¹ - densityCDF ν t / ν t
    rw [densityCDF_comp_neg hν_cont hν_int hν_mass t, neg_neg]; ring
  have hadj_inv : (∫ t in a..x, (ν t)⁻¹) = (∫ t in a..b, (ν t)⁻¹) - ∫ t in x..b, (ν t)⁻¹ := by
    linarith [intervalIntegral.integral_add_adjacent_intervals
      ((continuous_inv_density hν_cont hν_pos).intervalIntegrable (μ := volume) a x)
      ((continuous_inv_density hν_cont hν_pos).intervalIntegrable (μ := volume) x b)]
  have hadj_cdf : (∫ t in a..x, densityCDF ν t / ν t) =
      (∫ t in a..b, densityCDF ν t / ν t) - ∫ t in x..b, densityCDF ν t / ν t := by
    linarith [intervalIntegral.integral_add_adjacent_intervals
      ((continuous_cdf_div_density hν_cont hν_int hν_pos).intervalIntegrable (μ := volume) a x)
      ((continuous_cdf_div_density hν_cont hν_int hν_pos).intervalIntegrable (μ := volume) x b)]
  rw [mfptTwoSided_apply, mfptAbsorbingConst_apply, hinv_aux a, hinv_aux x, hcdf_aux a, hcdf_aux x,
    mfptTwoSided_apply, mfptAbsorbingConst_apply, hadj_inv, hadj_cdf]
  field_simp [hI_pos.ne']; ring

end OneSidedLimits

/-! ### 4. Bimodal Gaussian Mixture MFPT and Exponential Barrier Scaling -/

section BimodalGaussian1D

/-- One-dimensional two-component Gaussian mixture density
$\nu(x) = w_1 \mathcal{N}(x; d, \sigma^2) + w_2 \mathcal{N}(x; -d, \sigma^2)$ with mode locations at
$+d$ (mode $1$) and $-d$ (mode $2$) and common variance $\sigma^2$. -/
def bimodalGaussian1D (w₁ w₂ d σ x : ℝ) : ℝ :=
  w₁ * ProbabilityTheory.gaussianPDFReal d ⟨σ ^ 2, sq_nonneg σ⟩ x +
    w₂ * ProbabilityTheory.gaussianPDFReal (-d) ⟨σ ^ 2, sq_nonneg σ⟩ x

theorem bimodalGaussian1D_def (w₁ w₂ d σ : ℝ) :
    bimodalGaussian1D w₁ w₂ d σ =
      fun x ↦
        w₁ * ProbabilityTheory.gaussianPDFReal d ⟨σ ^ 2, sq_nonneg σ⟩ x +
          w₂ * ProbabilityTheory.gaussianPDFReal (-d) ⟨σ ^ 2, sq_nonneg σ⟩ x := (rfl)

@[simp, grind =]
theorem bimodalGaussian1D_apply (w₁ w₂ d σ x : ℝ) :
    bimodalGaussian1D w₁ w₂ d σ x =
      w₁ * ProbabilityTheory.gaussianPDFReal d ⟨σ ^ 2, sq_nonneg σ⟩ x +
        w₂ * ProbabilityTheory.gaussianPDFReal (-d) ⟨σ ^ 2, sq_nonneg σ⟩ x := (rfl)

private lemma var_ne_zero_of_pos {σ : ℝ} (hσ : 0 < σ) :
    (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 :=
  fun h ↦ (pow_ne_zero 2 hσ.ne') (congrArg NNReal.toReal h)

private lemma gaussianPDFReal_sq_eq (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    ProbabilityTheory.gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x =
      (√(2 * π) * σ)⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2)) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hdef := congrFun (ProbabilityTheory.gaussianPDFReal_def μ v) x
  have hv : (v : ℝ) = σ ^ 2 := rfl
  rw [hv, Real.sqrt_mul (by positivity : 0 ≤ 2 * π), Real.sqrt_sq hσ.le] at hdef
  exact hdef

/-- Smoothness ($C^\infty$) of `bimodalGaussian1D` for $\sigma > 0$. -/
theorem contDiff_bimodalGaussian1D (w₁ w₂ d : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ContDiff ℝ ∞ (bimodalGaussian1D w₁ w₂ d σ) := by
  have heq :
      bimodalGaussian1D w₁ w₂ d σ =
        fun x ↦
          w₁ * ((√(2 * π) * σ)⁻¹ * Real.exp (-(x - d) ^ 2 / (2 * σ ^ 2))) +
            w₂ * ((√(2 * π) * σ)⁻¹ * Real.exp (-(x - -d) ^ 2 / (2 * σ ^ 2))) := by
    ext x
    rw [bimodalGaussian1D_apply, gaussianPDFReal_sq_eq d hσ x, gaussianPDFReal_sq_eq (-d) hσ x]
  rw [heq]; fun_prop

/-- Continuity of `bimodalGaussian1D` for $\sigma > 0$. -/
theorem continuous_bimodalGaussian1D (w₁ w₂ d : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Continuous (bimodalGaussian1D w₁ w₂ d σ) :=
  (contDiff_bimodalGaussian1D w₁ w₂ d hσ).continuous

/-- Lebesgue integrability of `bimodalGaussian1D` on $\mathbb{R}$. -/
theorem integrable_bimodalGaussian1D (w₁ w₂ d σ : ℝ) :
    Integrable (bimodalGaussian1D w₁ w₂ d σ) := by
  rw [bimodalGaussian1D_def]
  exact ((ProbabilityTheory.integrable_gaussianPDFReal d _).const_mul w₁).add
    ((ProbabilityTheory.integrable_gaussianPDFReal (-d) _).const_mul w₂)

/-- Normalization $\int_{\mathbb{R}} \nu(x)\,\mathrm{d}x = 1$ of `bimodalGaussian1D` when
$w_1 + w_2 = 1$ and $\sigma > 0$. -/
theorem integral_bimodalGaussian1D {w₁ w₂ : ℝ} (d : ℝ) {σ : ℝ} (hw : w₁ + w₂ = 1) (hσ : 0 < σ) :
    ∫ x, bimodalGaussian1D w₁ w₂ d σ x = 1 := by
  have hv := var_ne_zero_of_pos hσ
  have hi1 := (ProbabilityTheory.integrable_gaussianPDFReal d ⟨σ ^ 2, sq_nonneg σ⟩).const_mul w₁
  have hi2 := (ProbabilityTheory.integrable_gaussianPDFReal (-d) ⟨σ ^ 2, sq_nonneg σ⟩).const_mul w₂
  rw [bimodalGaussian1D_def, integral_add hi1 hi2, integral_const_mul, integral_const_mul,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one d hv,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one (-d) hv]
  linarith

/-- Strict positivity of `bimodalGaussian1D` across all of $\mathbb{R}$ for nonnegative weights
summing to $1$ and $\sigma > 0$. -/
theorem bimodalGaussian1D_pos {w₁ w₂ : ℝ} (d : ℝ) {σ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hw : w₁ + w₂ = 1) (hσ : 0 < σ) (x : ℝ) :
    0 < bimodalGaussian1D w₁ w₂ d σ x := by
  have hv := var_ne_zero_of_pos hσ
  have hg₁ := ProbabilityTheory.gaussianPDFReal_pos d ⟨σ ^ 2, sq_nonneg σ⟩ x hv
  have hg₂ := ProbabilityTheory.gaussianPDFReal_pos (-d) ⟨σ ^ 2, sq_nonneg σ⟩ x hv
  rw [bimodalGaussian1D_apply]
  rcases hw₁.eq_or_lt with rfl | hw₁_pos
  · have hw₂_one : w₂ = 1 := by linarith
    rw [hw₂_one]; positivity
  · linarith [mul_pos hw₁_pos hg₁, mul_nonneg hw₂ hg₂.le]

/-- Closed-form Gaussian CDF identity in terms of `TauCeti.Real.erf`: for $\sigma > 0$,
$\int_{(-\infty, x]} \mathcal{N}(t; \mu, \sigma^2)\,\mathrm{d}t
  = \frac{1}{2}\bigl(1 + \mathrm{erf}(\frac{x - \mu}{\sqrt{2}\sigma})\bigr)$. -/
theorem densityCDF_gaussianPDFReal (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    densityCDF (ProbabilityTheory.gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩) x =
      (1 / 2) * (1 + TauCeti.Real.erf ((x - μ) / (√2 * σ))) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let g : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal μ v
  let R : ℝ → ℝ := fun y ↦ (1 / 2) * (1 + TauCeti.Real.erf ((y - μ) / (√2 * σ)))
  have hg_cont : Continuous g := by
    have heq : g = fun y ↦ (√(2 * π) * σ)⁻¹ * Real.exp (-(y - μ) ^ 2 / (2 * σ ^ 2)) :=
      funext (gaussianPDFReal_sq_eq μ hσ)
    rw [heq]; fun_prop
  have hg_int : Integrable g := ProbabilityTheory.integrable_gaussianPDFReal μ v
  have hR_deriv : ∀ y, HasDerivAt R (g y) y := by
    intro y
    have hlin : HasDerivAt (fun z ↦ (z - μ) / (√2 * σ)) (1 / (√2 * σ)) y := by
      simpa using ((hasDerivAt_id y).sub_const μ).div_const (√2 * σ)
    have herf := (TauCeti.Real.hasDerivAt_erf ((y - μ) / (√2 * σ))).comp y hlin
    have hcomb : HasDerivAt R
        ((1 / 2) * (2 / √π * rexp (-((y - μ) / (√2 * σ)) ^ 2) * (1 / (√2 * σ)))) y :=
      (herf.const_add 1).const_mul (1 / 2 : ℝ)
    have hval :
        (1 / 2) * (2 / √π * rexp (-((y - μ) / (√2 * σ)) ^ 2) * (1 / (√2 * σ))) = g y := by
      change _ = ProbabilityTheory.gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ y
      rw [gaussianPDFReal_sq_eq μ hσ y, Real.sqrt_mul two_pos.le π]
      have hsq_arg : -(((y - μ) / (√2 * σ)) ^ 2) = -(y - μ) ^ 2 / (2 * σ ^ 2) := by
        rw [div_pow, mul_pow, Real.sq_sqrt two_pos.le]; ring
      rw [hsq_arg]
      have hsqrt2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      have hsqrtpi : (√π : ℝ) ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hσ.ne', hsqrt2, hsqrtpi]
    rwa [hval] at hcomb
  let D : ℝ → ℝ := fun y ↦ densityCDF g y - R y
  have hD_deriv : ∀ y, HasDerivAt D 0 y := by
    intro y
    convert (hasDerivAt_densityCDF hg_cont hg_int y).sub (hR_deriv y) using 1; ring
  have hD_const : ∀ y, D y = D x := fun y ↦ eq_of_hasDerivAt_zero hD_deriv y x
  have hR_bot : Tendsto R atBot (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ ↦ y - μ) atBot atBot :=
      (tendsto_atBot_add_const_right atBot (-μ) tendsto_id).congr fun y ↦
        (sub_eq_add_neg y μ).symm
    have hlin_bot : Tendsto (fun y ↦ (y - μ) / (√2 * σ)) atBot atBot := by
      have hpos : 0 < (√2 * σ)⁻¹ := by positivity
      simpa [div_eq_mul_inv] using h1.atBot_mul_const hpos
    have hcomb := ((TauCeti.Real.tendsto_erf_atBot.comp hlin_bot).const_add (1 : ℝ)).const_mul
      (1 / 2 : ℝ)
    norm_num at hcomb
    exact hcomb
  have hD_bot : Tendsto D atBot (𝓝 0) := by
    have hs := (tendsto_densityCDF_atBot g).sub hR_bot
    rw [sub_self] at hs
    exact hs.congr fun y ↦ rfl
  have hDx_zero : D x = 0 :=
    tendsto_nhds_unique ((tendsto_const_nhds (x := D x)).congr fun y ↦ (hD_const y).symm) hD_bot
  exact sub_eq_zero.mp hDx_zero

/-- Closed-form CDF of `bimodalGaussian1D` in terms of `TauCeti.Real.erf`. -/
theorem densityCDF_bimodalGaussian1D (w₁ w₂ d : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    densityCDF (bimodalGaussian1D w₁ w₂ d σ) x =
      (w₁ / 2) * (1 + TauCeti.Real.erf ((x - d) / (√2 * σ))) +
        (w₂ / 2) * (1 + TauCeti.Real.erf ((x + d) / (√2 * σ))) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hi1 := ((ProbabilityTheory.integrable_gaussianPDFReal d v).const_mul w₁).integrableOn
    (s := Iic x)
  have hi2 := ((ProbabilityTheory.integrable_gaussianPDFReal (-d) v).const_mul w₂).integrableOn
    (s := Iic x)
  rw [densityCDF_apply, bimodalGaussian1D_def, integral_add hi1 hi2,
    integral_const_mul, integral_const_mul, ← densityCDF_apply, ← densityCDF_apply,
    densityCDF_gaussianPDFReal d hσ x, densityCDF_gaussianPDFReal (-d) hσ x, sub_neg_eq_add]
  ring

/-- Complementary CDF $1 - F(x)$ of `bimodalGaussian1D` in terms of `TauCeti.Real.erfc` when
$w_1 + w_2 = 1$ and $\sigma > 0$. -/
theorem one_sub_densityCDF_bimodalGaussian1D {w₁ w₂ : ℝ} (d : ℝ) {σ : ℝ}
    (hw : w₁ + w₂ = 1) (hσ : 0 < σ) (x : ℝ) :
    1 - densityCDF (bimodalGaussian1D w₁ w₂ d σ) x =
      (w₁ / 2) * TauCeti.Real.erfc ((x - d) / (√2 * σ)) +
        (w₂ / 2) * TauCeti.Real.erfc ((x + d) / (√2 * σ)) := by
  rw [densityCDF_bimodalGaussian1D w₁ w₂ d hσ x, TauCeti.Real.erfc_def, TauCeti.Real.erfc_def]
  linarith

/-- Closed-form right-to-left inter-mode MFPT $T_{1 \to 2}$ from mode $1$ at $+d$ to mode $2$ at
$-d$ for `bimodalGaussian1D`. -/
theorem mfpt1To2_bimodalGaussian1D {w₁ w₂ : ℝ} (d : ℝ) {σ : ℝ}
    (hw : w₁ + w₂ = 1) (hσ : 0 < σ) :
    mfptRightToLeft (bimodalGaussian1D w₁ w₂ d σ) (-d) d =
      ∫ t in (-d)..d,
        (w₁ * TauCeti.Real.erfc ((t - d) / (√2 * σ)) +
          w₂ * TauCeti.Real.erfc ((t + d) / (√2 * σ))) /
            (2 * bimodalGaussian1D w₁ w₂ d σ t) := by
  rw [mfptRightToLeft_apply]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [one_sub_densityCDF_bimodalGaussian1D d hw hσ t]; ring

/-- Closed-form left-to-right inter-mode MFPT $T_{2 \to 1}$ from mode $2$ at $-d$ to mode $1$ at
$+d$ for `bimodalGaussian1D`. -/
theorem mfpt2To1_bimodalGaussian1D {w₁ w₂ : ℝ} (d : ℝ) {σ : ℝ}
    (hw : w₁ + w₂ = 1) (hσ : 0 < σ) :
    mfptLeftToRight (bimodalGaussian1D w₁ w₂ d σ) (-d) d =
      ∫ t in (-d)..d,
        (1 - (w₁ / 2) * TauCeti.Real.erfc ((t - d) / (√2 * σ)) -
          (w₂ / 2) * TauCeti.Real.erfc ((t + d) / (√2 * σ))) /
            bimodalGaussian1D w₁ w₂ d σ t := by
  rw [mfptLeftToRight_apply]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hF := one_sub_densityCDF_bimodalGaussian1D d hw hσ t
  have hFt :
      densityCDF (bimodalGaussian1D w₁ w₂ d σ) t =
        1 - (w₁ / 2) * TauCeti.Real.erfc ((t - d) / (√2 * σ)) -
          (w₂ / 2) * TauCeti.Real.erfc ((t + d) / (√2 * σ)) := by linarith
  rw [hFt]

private lemma bimodalGaussian1D_le_on_subinterval {w₁ w₂ d σ r t : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ)
    (hrd : r ≤ d) (ht : t ∈ Icc (-r) r) :
    bimodalGaussian1D w₁ w₂ d σ t ≤
      (√(2 * π) * σ)⁻¹ * Real.exp (-(d - r) ^ 2 / (2 * σ ^ 2)) := by
  have hdr_nonneg : 0 ≤ d - r := sub_nonneg.mpr hrd
  have hsq1 : (d - r) ^ 2 ≤ (t - d) ^ 2 := by
    have h := mul_self_le_mul_self hdr_nonneg (by linarith [ht.2] : d - r ≤ d - t); nlinarith
  have hsq2 : (d - r) ^ 2 ≤ (t - -d) ^ 2 := by
    have h := mul_self_le_mul_self hdr_nonneg (by linarith [ht.1] : d - r ≤ t + d); nlinarith
  have hexp1 :
      Real.exp (-(t - d) ^ 2 / (2 * σ ^ 2)) ≤ Real.exp (-(d - r) ^ 2 / (2 * σ ^ 2)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hexp2 :
      Real.exp (-(t - -d) ^ 2 / (2 * σ ^ 2)) ≤ Real.exp (-(d - r) ^ 2 / (2 * σ ^ 2)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hc_pos : 0 ≤ (√(2 * π) * σ)⁻¹ := by positivity
  rw [bimodalGaussian1D_apply, gaussianPDFReal_sq_eq d hσ t, gaussianPDFReal_sq_eq (-d) hσ t]
  have hterm1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp1 hc_pos) hw₁
  have hterm2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp2 hc_pos) hw₂
  calc
    w₁ * ((√(2 * π) * σ)⁻¹ * Real.exp (-(t - d) ^ 2 / (2 * σ ^ 2))) +
        w₂ * ((√(2 * π) * σ)⁻¹ * Real.exp (-(t - -d) ^ 2 / (2 * σ ^ 2)))
      ≤ (w₁ + w₂) * ((√(2 * π) * σ)⁻¹ * Real.exp (-(d - r) ^ 2 / (2 * σ ^ 2))) := by linarith
    _ = (√(2 * π) * σ)⁻¹ * Real.exp (-(d - r) ^ 2 / (2 * σ ^ 2)) := by rw [hw, one_mul]

private lemma inv_bimodalGaussian1D_ge_on_subinterval {w₁ w₂ d σ r t : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ)
    (hrd : r ≤ d) (ht : t ∈ Icc (-r) r) :
    √(2 * π) * σ * Real.exp ((d - r) ^ 2 / (2 * σ ^ 2)) ≤
      (bimodalGaussian1D w₁ w₂ d σ t)⁻¹ := by
  have hinv := inv_anti₀ (bimodalGaussian1D_pos d hw₁ hw₂ hw hσ t)
    (bimodalGaussian1D_le_on_subinterval hw₁ hw₂ hw hσ hrd ht)
  rwa [mul_inv, inv_inv, ← Real.exp_neg, neg_div, neg_neg] at hinv

private lemma mfptRightToLeft_bimodalGaussian1D_ge_of_subinterval {w₁ w₂ d σ r : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ)
    (hr : 0 < r) (hrd : r ≤ d) :
    w₁ * r * √(2 * π) * σ * Real.exp ((d - r) ^ 2 / (2 * σ ^ 2)) ≤
      mfptRightToLeft (bimodalGaussian1D w₁ w₂ d σ) (-d) d := by
  let ν : ℝ → ℝ := bimodalGaussian1D w₁ w₂ d σ
  have hν_cont := continuous_bimodalGaussian1D w₁ w₂ d hσ
  have hν_int := integrable_bimodalGaussian1D w₁ w₂ d σ
  have hν_pos := bimodalGaussian1D_pos d hw₁.le hw₂.le hw hσ
  have hν_mass := integral_bimodalGaussian1D d hw hσ
  let f : ℝ → ℝ := fun t ↦ (1 - densityCDF ν t) / ν t
  have hf_cont : Continuous f :=
    (continuous_const.sub (continuous_densityCDF hν_cont hν_int)).div hν_cont
      fun t ↦ (hν_pos t).ne'
  have hf_nonneg : ∀ t, 0 ≤ f t := fun t ↦
    div_nonneg (sub_nonneg.mpr (densityCDF_lt_one hν_cont hν_int hν_pos hν_mass t).le)
      (hν_pos t).le
  have hsub_int : (∫ t in (-r)..r, f t) ≤ ∫ t in (-d)..d, f t :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) hrd
      (ae_of_all _ hf_nonneg) (hf_cont.intervalIntegrable (μ := volume) (-d) d)
  let C : ℝ := (w₁ / 2) * (√(2 * π) * σ * Real.exp ((d - r) ^ 2 / (2 * σ ^ 2)))
  have hpt : ∀ t ∈ Icc (-r) r, C ≤ f t := by
    intro t ht
    have hinv := inv_bimodalGaussian1D_ge_on_subinterval hw₁.le hw₂.le hw hσ hrd ht
    have h1F : w₁ / 2 ≤ 1 - densityCDF ν t := by
      rw [one_sub_densityCDF_bimodalGaussian1D d hw hσ t]
      have harg_le : (t - d) / (√2 * σ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) (by positivity)
      have herfc1 : 1 ≤ TauCeti.Real.erfc ((t - d) / (√2 * σ)) := by
        simpa [TauCeti.Real.erfc_zero] using TauCeti.Real.strictAnti_erfc.antitone harg_le
      have herfc2 : 0 ≤ (w₂ / 2) * TauCeti.Real.erfc ((t + d) / (√2 * σ)) :=
        mul_nonneg (by positivity) (TauCeti.Real.erfc_pos _).le
      nlinarith
    dsimp [C, f]
    rw [div_eq_mul_inv]
    exact mul_le_mul h1F hinv (by positivity)
      (sub_nonneg.mpr (densityCDF_lt_one hν_cont hν_int hν_pos hν_mass t).le)
  have hconst_int : (∫ _t in (-r)..r, C) ≤ ∫ t in (-r)..r, f t :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hf_cont.intervalIntegrable (μ := volume) (-r) r) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hconst_int
  have hval : (r - -r) * C = w₁ * r * √(2 * π) * σ * Real.exp ((d - r) ^ 2 / (2 * σ ^ 2)) := by
    dsimp [C]; ring
  rw [mfptRightToLeft_apply]
  linarith

private lemma mfptLeftToRight_bimodalGaussian1D_ge_of_subinterval {w₁ w₂ d σ r : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ)
    (hr : 0 < r) (hrd : r ≤ d) :
    w₂ * r * √(2 * π) * σ * Real.exp ((d - r) ^ 2 / (2 * σ ^ 2)) ≤
      mfptLeftToRight (bimodalGaussian1D w₁ w₂ d σ) (-d) d := by
  have hw' : w₂ + w₁ = 1 := by linarith
  have hrev_eq :
      (fun u ↦ bimodalGaussian1D w₁ w₂ d σ (-u)) = bimodalGaussian1D w₂ w₁ d σ := by
    ext u
    rw [bimodalGaussian1D_apply, bimodalGaussian1D_apply,
      gaussianPDFReal_sq_eq d hσ (-u), gaussianPDFReal_sq_eq (-d) hσ (-u),
      gaussianPDFReal_sq_eq d hσ u, gaussianPDFReal_sq_eq (-d) hσ u]
    have h1 : (-u - d) ^ 2 = (u - -d) ^ 2 := by ring
    have h2 : (-u - -d) ^ 2 = (u - d) ^ 2 := by ring
    rw [h1, h2]; ring
  rw [mfptLeftToRight_eq_mfptRightToLeft_neg (continuous_bimodalGaussian1D w₁ w₂ d hσ)
    (integrable_bimodalGaussian1D w₁ w₂ d σ) (integral_bimodalGaussian1D d hw hσ) (-d) d,
    neg_neg, hrev_eq]
  exact mfptRightToLeft_bimodalGaussian1D_ge_of_subinterval hw₂ hw₁ hw' hσ hr hrd

private lemma msmMixingTime_ge_of_weighted_bounds {w₁ w₂ B T12 T21 : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) (hB : 0 < B)
    (h12 : w₁ * B ≤ T12) (h21 : w₂ * B ≤ T21) :
    w₁ * w₂ * B ≤ msmMixingTime T12 T21 := by
  have hmono := msmMixingTime_mono (mul_pos hw₁ hB) (mul_pos hw₂ hB) h12 h21
  have heval : msmMixingTime (w₁ * B) (w₂ * B) = w₁ * w₂ * B := by
    rw [msmMixingTime_eq_div (mul_pos hw₁ hB) (mul_pos hw₂ hB)]
    have hsum : w₁ * B + w₂ * B = B := by
      calc w₁ * B + w₂ * B = (w₁ + w₂) * B := by ring
        _ = B := by rw [hw, one_mul]
    rw [hsum]; field_simp [hB.ne']
  rwa [heval] at hmono

/-- Quantitative exponential barrier lower bound for $T_{1 \to 2}$ valid for all $d > 0$
(obtained by integrating over the central barrier subinterval $[-d/2, d/2]$). -/
theorem mfptRightToLeft_bimodalGaussian1D_ge {w₁ w₂ d σ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ) (hd : 0 < d) :
    (√(2 * π) / 2) * w₁ * σ * d * Real.exp (d ^ 2 / (8 * σ ^ 2)) ≤
      mfptRightToLeft (bimodalGaussian1D w₁ w₂ d σ) (-d) d := by
  have h := mfptRightToLeft_bimodalGaussian1D_ge_of_subinterval hw₁ hw₂ hw hσ
    (half_pos hd) (half_le_self hd.le)
  have hexp : (d - d / 2) ^ 2 / (2 * σ ^ 2) = d ^ 2 / (8 * σ ^ 2) := by ring
  rw [hexp] at h
  exact (by ring :
    (√(2 * π) / 2) * w₁ * σ * d * Real.exp (d ^ 2 / (8 * σ ^ 2)) =
      w₁ * (d / 2) * √(2 * π) * σ * Real.exp (d ^ 2 / (8 * σ ^ 2))).trans_le h

/-- Quantitative exponential barrier lower bound for $T_{2 \to 1}$ valid for all $d > 0$. -/
theorem mfptLeftToRight_bimodalGaussian1D_ge {w₁ w₂ d σ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ) (hd : 0 < d) :
    (√(2 * π) / 2) * w₂ * σ * d * Real.exp (d ^ 2 / (8 * σ ^ 2)) ≤
      mfptLeftToRight (bimodalGaussian1D w₁ w₂ d σ) (-d) d := by
  have h := mfptLeftToRight_bimodalGaussian1D_ge_of_subinterval hw₁ hw₂ hw hσ
    (half_pos hd) (half_le_self hd.le)
  have hexp : (d - d / 2) ^ 2 / (2 * σ ^ 2) = d ^ 2 / (8 * σ ^ 2) := by ring
  rw [hexp] at h
  exact (by ring :
    (√(2 * π) / 2) * w₂ * σ * d * Real.exp (d ^ 2 / (8 * σ ^ 2)) =
      w₂ * (d / 2) * √(2 * π) * σ * Real.exp (d ^ 2 / (8 * σ ^ 2))).trans_le h

/-- Quantitative exponential barrier lower bound for the two-state MSM mixing timescale of
`bimodalGaussian1D` valid for all $d > 0$. -/
theorem msmMixingTime_bimodalGaussian1D_ge {w₁ w₂ d σ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ) (hd : 0 < d) :
    (√(2 * π) / 2) * w₁ * w₂ * σ * d * Real.exp (d ^ 2 / (8 * σ ^ 2)) ≤
      msmMixingTime
        (mfptRightToLeft (bimodalGaussian1D w₁ w₂ d σ) (-d) d)
        (mfptLeftToRight (bimodalGaussian1D w₁ w₂ d σ) (-d) d) := by
  let B : ℝ := (√(2 * π) / 2) * σ * d * Real.exp (d ^ 2 / (8 * σ ^ 2))
  have hB : 0 < B := by positivity
  have h12 : w₁ * B ≤ mfptRightToLeft (bimodalGaussian1D w₁ w₂ d σ) (-d) d :=
    (by dsimp [B]; ring : w₁ * B =
      (√(2 * π) / 2) * w₁ * σ * d * Real.exp (d ^ 2 / (8 * σ ^ 2))).trans_le
      (mfptRightToLeft_bimodalGaussian1D_ge hw₁ hw₂ hw hσ hd)
  have h21 : w₂ * B ≤ mfptLeftToRight (bimodalGaussian1D w₁ w₂ d σ) (-d) d :=
    (by dsimp [B]; ring : w₂ * B =
      (√(2 * π) / 2) * w₂ * σ * d * Real.exp (d ^ 2 / (8 * σ ^ 2))).trans_le
      (mfptLeftToRight_bimodalGaussian1D_ge hw₁ hw₂ hw hσ hd)
  exact (by dsimp [B]; ring :
    (√(2 * π) / 2) * w₁ * w₂ * σ * d * Real.exp (d ^ 2 / (8 * σ ^ 2)) = w₁ * w₂ * B).trans_le
      (msmMixingTime_ge_of_weighted_bounds hw₁ hw₂ hw hB h12 h21)

/-- Sharp exponential barrier lower bound for $T_{1 \to 2}$ in the separated-mode regime
$2\sigma \le d$ (obtained by integrating over $[-\sigma, \sigma]$). -/
theorem mfptRightToLeft_bimodalGaussian1D_ge_sharp {w₁ w₂ d σ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ) (hd : 2 * σ ≤ d) :
    w₁ * √(2 * π) * σ ^ 2 * Real.exp ((d - σ) ^ 2 / (2 * σ ^ 2)) ≤
      mfptRightToLeft (bimodalGaussian1D w₁ w₂ d σ) (-d) d :=
  (by ring : w₁ * √(2 * π) * σ ^ 2 * Real.exp ((d - σ) ^ 2 / (2 * σ ^ 2)) =
    w₁ * σ * √(2 * π) * σ * Real.exp ((d - σ) ^ 2 / (2 * σ ^ 2))).trans_le
    (mfptRightToLeft_bimodalGaussian1D_ge_of_subinterval hw₁ hw₂ hw hσ hσ (by linarith))

/-- Sharp exponential barrier lower bound for $T_{2 \to 1}$ in the separated-mode regime
$2\sigma \le d$. -/
theorem mfptLeftToRight_bimodalGaussian1D_ge_sharp {w₁ w₂ d σ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ) (hd : 2 * σ ≤ d) :
    w₂ * √(2 * π) * σ ^ 2 * Real.exp ((d - σ) ^ 2 / (2 * σ ^ 2)) ≤
      mfptLeftToRight (bimodalGaussian1D w₁ w₂ d σ) (-d) d :=
  (by ring : w₂ * √(2 * π) * σ ^ 2 * Real.exp ((d - σ) ^ 2 / (2 * σ ^ 2)) =
    w₂ * σ * √(2 * π) * σ * Real.exp ((d - σ) ^ 2 / (2 * σ ^ 2))).trans_le
    (mfptLeftToRight_bimodalGaussian1D_ge_of_subinterval hw₁ hw₂ hw hσ hσ (by linarith))

/-- Sharp exponential barrier lower bound for the two-state MSM mixing timescale of
`bimodalGaussian1D` in the separated-mode regime $2\sigma \le d$. -/
theorem msmMixingTime_bimodalGaussian1D_ge_sharp {w₁ w₂ d σ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) (hσ : 0 < σ) (hd : 2 * σ ≤ d) :
    w₁ * w₂ * √(2 * π) * σ ^ 2 * Real.exp ((d - σ) ^ 2 / (2 * σ ^ 2)) ≤
      msmMixingTime
        (mfptRightToLeft (bimodalGaussian1D w₁ w₂ d σ) (-d) d)
        (mfptLeftToRight (bimodalGaussian1D w₁ w₂ d σ) (-d) d) := by
  let B : ℝ := √(2 * π) * σ ^ 2 * Real.exp ((d - σ) ^ 2 / (2 * σ ^ 2))
  have hB : 0 < B := by positivity
  have h12 : w₁ * B ≤ mfptRightToLeft (bimodalGaussian1D w₁ w₂ d σ) (-d) d :=
    (by dsimp [B]; ring : w₁ * B =
      w₁ * √(2 * π) * σ ^ 2 * Real.exp ((d - σ) ^ 2 / (2 * σ ^ 2))).trans_le
      (mfptRightToLeft_bimodalGaussian1D_ge_sharp hw₁ hw₂ hw hσ hd)
  have h21 : w₂ * B ≤ mfptLeftToRight (bimodalGaussian1D w₁ w₂ d σ) (-d) d :=
    (by dsimp [B]; ring : w₂ * B =
      w₂ * √(2 * π) * σ ^ 2 * Real.exp ((d - σ) ^ 2 / (2 * σ ^ 2))).trans_le
      (mfptLeftToRight_bimodalGaussian1D_ge_sharp hw₁ hw₂ hw hσ hd)
  exact (by dsimp [B]; ring :
    w₁ * w₂ * √(2 * π) * σ ^ 2 * Real.exp ((d - σ) ^ 2 / (2 * σ ^ 2)) = w₁ * w₂ * B).trans_le
      (msmMixingTime_ge_of_weighted_bounds hw₁ hw₂ hw hB h12 h21)

end BimodalGaussian1D

end Papers.arxiv_2610_02081
