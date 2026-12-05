module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, Nicholas Brendle, Joel T.
   Johnson, David Starobinski, "Physics-grounded Mechanism Design for Spectrum Sharing between
   Passive and Active Users", arXiv:2603.18776, https://arxiv.org/abs/2603.18776v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# System and Retrieval Model (`arXiv:2603.18776v1`, Section III)

Formalization of Section III (*System and Retrieval Model*, Eqs. (1)–(7)) of
Jiguang Yu, Nicholas Brendle, Joel T. Johnson, and David Starobinski,
*"Physics-grounded Mechanism Design for Spectrum Sharing between Passive and Active Users"*
(`arXiv:2603.18776v1`), proved under standard Lean axioms.

## Main declarations

1. **Integral residual RFI model**:
   - `Papers.arxiv_2603_18776.rfiPower`, `rfiPower_def`, `rfiPower_nonneg`, `rfiPower_mono`,
     `rfiPower_le_of_le`, `convexOn_rfiPower`: detector passband Lebesgue integral
     `P_{RFI,j}(M_j) = ∫ G_j(f) S_j^{max}(f; M_j) df`, together with non-negativity, mask
     monotonicity, and convexity derived directly from passband integration.
   - `Papers.arxiv_2603_18776.rfiPenaltyFromPSD`, `rfiPenaltyFromPSD_def`,
     `rfiPenaltyFromPSD_nonneg`, `rfiPenaltyFromPSD_mono`, `rfiPenaltyFromPSD_le_of_le`,
     `convexOn_rfiPenaltyFromPSD`: linear-quadratic residual RFI variance penalty
     `φ_j(M_j) = γ_j P_{RFI,j}(M_j) + β_j P_{RFI,j}(M_j)^2`, proving non-negativity, mask
     monotonicity, and convexity from non-negative calibration parameters `γ, β ≥ 0` and
     non-negative, mask-monotone, convex mask-limited PSDs.
2. **Probability-theoretic linear retrieval variance propagation**:
   - `Papers.arxiv_2603_18776.linearEstimator`, `linearEstimator_def`,
     `linearEstimator_empty`, `linearEstimator_singleton`, `linearEstimator_insert`: linear
     multi-channel retrieval estimator `ŷ_k = ∑_{j ∈ s} c_{k,j} T_{b,j}`.
   - `Papers.arxiv_2603_18776.variance_linearEstimator_eq_of_uncorrelated`,
     `Papers.arxiv_2603_18776.variance_linearEstimator_eq`: exact variance propagation identity
     `Var[∑ j, c_j T_j] = ∑ j, c_j^2 Var[T_j]` for pairwise uncorrelated (zero-covariance) and
     pairwise independent square-integrable channel brightness temperatures.
3. **Time–frequency discretization, effective bandwidth, noise, and feasibility**:
   - `Papers.arxiv_2603_18776.RadiometerSystem`: multi-channel EESS radiometer and discretized
     time–frequency tile system.
   - `RadiometerSystem.tileSpectralVolume`, `RadiometerSystem.effectiveBandwidth`,
     `RadiometerSystem.thermalNoiseVar`, `RadiometerSystem.channelTotalVar`,
     `RadiometerSystem.retrievalVar`, `RadiometerSystem.IsFeasibleAlloc`,
     `RadiometerSystem.feasibleAllocs`, and their monotonicity, antitonicity, modularity,
     positivity, upper-set, and variance-propagation properties.
   - `Papers.arxiv_2603_18776.amsr2System`: concrete three-channel, 300-tile AMSR-2 IWV
     benchmark instance witnessing non-vacuity and feasibility separation between `∅` and
     `Finset.univ`.

## Source correspondence

Corresponds to Section III of
`techreport.tex` (`arXiv:2603.18776v1`):
- `\eqref{eq:cleanBW}`: `RadiometerSystem.tileSpectralVolume`,
  `RadiometerSystem.effectiveBandwidth`
- `\eqref{eq:radiometer}`: `RadiometerSystem.thermalNoiseVar`
- `\eqref{eq:rfi-penalty}`: `rfiPower`, `rfiPenaltyFromPSD`, `rfiPenaltyFromPSD_mono`,
  `convexOn_rfiPenaltyFromPSD`
- `\eqref{eq:sigma-total}`: `RadiometerSystem.channelTotalVar`
- `\eqref{eq:linear-retrieval}`–`\eqref{eq:retrieval-var}`: `linearEstimator`,
  `variance_linearEstimator_eq_of_uncorrelated`, `variance_linearEstimator_eq`,
  `RadiometerSystem.retrievalVar`,
  `RadiometerSystem.retrievalVar_eq_variance_linearEstimator_of_uncorrelated`,
  `RadiometerSystem.retrievalVar_eq_variance_linearEstimator`
- `\eqref{eq:accuracy-constraint}`: `RadiometerSystem.IsFeasibleAlloc`,
  `RadiometerSystem.feasibleAllocs`, `RadiometerSystem.feasibleAllocs_upper`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_18776

/-! ### 1. Integral Residual RFI Model -/

section ResidualRFI

/-- Total residual radio-frequency interference (RFI) power at the detector passband,
defined by integrating the product of the detector passband response `G` and the
mask-limited power spectral density `sMax m` over frequency `f : ℝ`. -/
noncomputable def rfiPower (G : ℝ → ℝ) (sMax : ℝ → ℝ → ℝ) (m : ℝ) : ℝ :=
  ∫ f : ℝ, G f * sMax m f

/-- Definitional unfolding of `rfiPower`. -/
theorem rfiPower_def (G : ℝ → ℝ) (sMax : ℝ → ℝ → ℝ) (m : ℝ) :
    rfiPower G sMax m = ∫ f : ℝ, G f * sMax m f :=
  rfl

/-- Residual interference power `rfiPower G sMax m` is non-negative whenever the detector
passband response `G` and mask-limited PSD `sMax m` are pointwise non-negative. -/
theorem rfiPower_nonneg {G : ℝ → ℝ} {sMax : ℝ → ℝ → ℝ} {m : ℝ}
    (hG : ∀ f, 0 ≤ G f) (hsMax : ∀ f, 0 ≤ sMax m f) :
    0 ≤ rfiPower G sMax m := by
  rw [rfiPower_def]
  exact MeasureTheory.integral_nonneg fun f ↦ mul_nonneg (hG f) (hsMax f)

/-- Pointwise comparison of residual interference power between two mask levels `m₁` and `m₂`
whose mask-limited PSDs satisfy `sMax m₁ f ≤ sMax m₂ f` for all frequencies `f`, assuming `G ≥ 0`
and Lebesgue integrability of both passband products. -/
theorem rfiPower_le_of_le {G : ℝ → ℝ} {sMax : ℝ → ℝ → ℝ} {m₁ m₂ : ℝ}
    (hG : ∀ f, 0 ≤ G f) (hsMax : ∀ f, sMax m₁ f ≤ sMax m₂ f)
    (hInt₁ : MeasureTheory.Integrable (fun f ↦ G f * sMax m₁ f))
    (hInt₂ : MeasureTheory.Integrable (fun f ↦ G f * sMax m₂ f)) :
    rfiPower G sMax m₁ ≤ rfiPower G sMax m₂ := by
  rw [rfiPower_def, rfiPower_def]
  exact MeasureTheory.integral_mono hInt₁ hInt₂ fun f ↦
    mul_le_mul_of_nonneg_left (hsMax f) (hG f)

/-- Mask-monotonicity of residual interference power `rfiPower G sMax` on a set `s : Set ℝ`
when `G ≥ 0`, `m ↦ sMax m f` is monotone on `s` for every frequency `f`, and `f ↦ G f * sMax m f`
is Lebesgue integrable for all `m ∈ s`. -/
theorem rfiPower_mono {G : ℝ → ℝ} {sMax : ℝ → ℝ → ℝ} {s : Set ℝ}
    (hG : ∀ f, 0 ≤ G f)
    (hsMax : ∀ f, MonotoneOn (fun m ↦ sMax m f) s)
    (hInt : ∀ m ∈ s, MeasureTheory.Integrable (fun f ↦ G f * sMax m f)) :
    MonotoneOn (rfiPower G sMax) s :=
  fun _ hm₁ _ hm₂ hm ↦
    rfiPower_le_of_le hG (fun f ↦ (hsMax f) hm₁ hm₂ hm) (hInt _ hm₁) (hInt _ hm₂)

/-- Convexity of residual interference power `rfiPower G sMax` on a set `s : Set ℝ` when
`G ≥ 0`, `m ↦ sMax m f` is convex on `s` for every frequency `f`, and `f ↦ G f * sMax m f` is
Lebesgue integrable for all `m ∈ s`. -/
theorem convexOn_rfiPower {G : ℝ → ℝ} {sMax : ℝ → ℝ → ℝ} {s : Set ℝ}
    (hG : ∀ f, 0 ≤ G f)
    (hsMax : ∀ f, ConvexOn ℝ s (fun m ↦ sMax m f))
    (hInt : ∀ m ∈ s, MeasureTheory.Integrable (fun f ↦ G f * sMax m f)) :
    ConvexOn ℝ s (rfiPower G sMax) := by
  have hs : Convex ℝ s := (hsMax 0).1
  refine ⟨hs, fun m₁ hm₁ m₂ hm₂ a b ha hb hab ↦ ?_⟩
  have hm : a • m₁ + b • m₂ ∈ s := hs hm₁ hm₂ ha hb hab
  simp only [rfiPower_def, smul_eq_mul]
  have hpoint : ∀ f, G f * sMax (a * m₁ + b * m₂) f ≤
      a * (G f * sMax m₁ f) + b * (G f * sMax m₂ f) := by
    intro f
    have hconv : sMax (a * m₁ + b * m₂) f ≤ a * sMax m₁ f + b * sMax m₂ f := by
      simpa only [smul_eq_mul] using (hsMax f).2 hm₁ hm₂ ha hb hab
    calc
      G f * sMax (a * m₁ + b * m₂) f
        ≤ G f * (a * sMax m₁ f + b * sMax m₂ f) :=
          mul_le_mul_of_nonneg_left hconv (hG f)
      _ = a * (G f * sMax m₁ f) + b * (G f * sMax m₂ f) := by ring
  have hInt₁ : MeasureTheory.Integrable (fun f ↦ a * (G f * sMax m₁ f)) :=
    (hInt m₁ hm₁).const_mul a
  have hInt₂ : MeasureTheory.Integrable (fun f ↦ b * (G f * sMax m₂ f)) :=
    (hInt m₂ hm₂).const_mul b
  calc
    ∫ f : ℝ, G f * sMax (a * m₁ + b * m₂) f
      ≤ ∫ f : ℝ, a * (G f * sMax m₁ f) + b * (G f * sMax m₂ f) :=
        MeasureTheory.integral_mono (hInt (a * m₁ + b * m₂) hm) (hInt₁.add hInt₂) hpoint
    _ = (∫ f : ℝ, a * (G f * sMax m₁ f)) + ∫ f : ℝ, b * (G f * sMax m₂ f) :=
        MeasureTheory.integral_add hInt₁ hInt₂
    _ = a * (∫ f : ℝ, G f * sMax m₁ f) + b * (∫ f : ℝ, G f * sMax m₂ f) := by
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]

/-- Linear-quadratic residual RFI brightness-temperature variance penalty
`φ_j(M_j) = γ_j P_{RFI,j}(M_j) + β_j P_{RFI,j}(M_j)^2` induced by the integrated residual
interference power `rfiPower G sMax m`. -/
noncomputable def rfiPenaltyFromPSD
    (γ β : ℝ) (G : ℝ → ℝ) (sMax : ℝ → ℝ → ℝ) (m : ℝ) : ℝ :=
  γ * rfiPower G sMax m + β * (rfiPower G sMax m) ^ 2

/-- Definitional unfolding of `rfiPenaltyFromPSD`. -/
theorem rfiPenaltyFromPSD_def
    (γ β : ℝ) (G : ℝ → ℝ) (sMax : ℝ → ℝ → ℝ) (m : ℝ) :
    rfiPenaltyFromPSD γ β G sMax m =
      γ * rfiPower G sMax m + β * (rfiPower G sMax m) ^ 2 :=
  rfl

/-- Residual RFI penalty `rfiPenaltyFromPSD γ β G sMax m` is non-negative when `γ, β ≥ 0`,
`G ≥ 0`, and `sMax m ≥ 0`. -/
theorem rfiPenaltyFromPSD_nonneg {γ β : ℝ} {G : ℝ → ℝ} {sMax : ℝ → ℝ → ℝ} {m : ℝ}
    (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hG : ∀ f, 0 ≤ G f) (hsMax : ∀ f, 0 ≤ sMax m f) :
    0 ≤ rfiPenaltyFromPSD γ β G sMax m := by
  rw [rfiPenaltyFromPSD_def]
  have hP : 0 ≤ rfiPower G sMax m := rfiPower_nonneg hG hsMax
  positivity

/-- Pointwise comparison of residual RFI penalty between two mask levels `m₁` and `m₂`
when `γ, β ≥ 0`, `G ≥ 0`, `0 ≤ sMax m₁ f ≤ sMax m₂ f` for all `f`, and both passband products
are Lebesgue integrable. -/
theorem rfiPenaltyFromPSD_le_of_le {γ β : ℝ} {G : ℝ → ℝ} {sMax : ℝ → ℝ → ℝ} {m₁ m₂ : ℝ}
    (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hG : ∀ f, 0 ≤ G f)
    (hsMax_nonneg : ∀ f, 0 ≤ sMax m₁ f) (hsMax_mono : ∀ f, sMax m₁ f ≤ sMax m₂ f)
    (hInt₁ : MeasureTheory.Integrable (fun f ↦ G f * sMax m₁ f))
    (hInt₂ : MeasureTheory.Integrable (fun f ↦ G f * sMax m₂ f)) :
    rfiPenaltyFromPSD γ β G sMax m₁ ≤ rfiPenaltyFromPSD γ β G sMax m₂ := by
  have hP_nonneg : 0 ≤ rfiPower G sMax m₁ := rfiPower_nonneg hG hsMax_nonneg
  have hP_le : rfiPower G sMax m₁ ≤ rfiPower G sMax m₂ :=
    rfiPower_le_of_le hG hsMax_mono hInt₁ hInt₂
  rw [rfiPenaltyFromPSD_def, rfiPenaltyFromPSD_def]
  have hsq : rfiPower G sMax m₁ ^ 2 ≤ rfiPower G sMax m₂ ^ 2 :=
    sq_le_sq' (by linarith) hP_le
  exact add_le_add
    (mul_le_mul_of_nonneg_left hP_le hγ)
    (mul_le_mul_of_nonneg_left hsq hβ)

/-- Mask-monotonicity of the residual RFI penalty `rfiPenaltyFromPSD γ β G sMax` on `s : Set ℝ`
derived directly from passband integration when `γ, β ≥ 0`, `G ≥ 0`, `sMax m f ≥ 0` on `s`,
`m ↦ sMax m f` is monotone on `s`, and `f ↦ G f * sMax m f` is integrable for all `m ∈ s`. -/
theorem rfiPenaltyFromPSD_mono {γ β : ℝ} {G : ℝ → ℝ} {sMax : ℝ → ℝ → ℝ} {s : Set ℝ}
    (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hG : ∀ f, 0 ≤ G f)
    (hsMax_nonneg : ∀ m ∈ s, ∀ f, 0 ≤ sMax m f)
    (hsMax_mono : ∀ f, MonotoneOn (fun m ↦ sMax m f) s)
    (hInt : ∀ m ∈ s, MeasureTheory.Integrable (fun f ↦ G f * sMax m f)) :
    MonotoneOn (rfiPenaltyFromPSD γ β G sMax) s :=
  fun _ hm₁ _ hm₂ hm ↦
    rfiPenaltyFromPSD_le_of_le hγ hβ hG (hsMax_nonneg _ hm₁)
      (fun f ↦ (hsMax_mono f) hm₁ hm₂ hm) (hInt _ hm₁) (hInt _ hm₂)

/-- Convexity of the residual RFI penalty `rfiPenaltyFromPSD γ β G sMax` on `s : Set ℝ`
derived directly from passband integration when `γ, β ≥ 0`, `G ≥ 0`, `sMax m f ≥ 0` on `s`,
`m ↦ sMax m f` is convex on `s` for every `f`, and `f ↦ G f * sMax m f` is integrable for all
`m ∈ s`. -/
theorem convexOn_rfiPenaltyFromPSD {γ β : ℝ} {G : ℝ → ℝ} {sMax : ℝ → ℝ → ℝ} {s : Set ℝ}
    (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hG : ∀ f, 0 ≤ G f)
    (hsMax_nonneg : ∀ m ∈ s, ∀ f, 0 ≤ sMax m f)
    (hsMax_conv : ∀ f, ConvexOn ℝ s (fun m ↦ sMax m f))
    (hInt : ∀ m ∈ s, MeasureTheory.Integrable (fun f ↦ G f * sMax m f)) :
    ConvexOn ℝ s (rfiPenaltyFromPSD γ β G sMax) := by
  have hP_conv : ConvexOn ℝ s (rfiPower G sMax) := convexOn_rfiPower hG hsMax_conv hInt
  refine ⟨hP_conv.1, fun m₁ hm₁ m₂ hm₂ a b ha hb hab ↦ ?_⟩
  have hm : a • m₁ + b • m₂ ∈ s := hP_conv.1 hm₁ hm₂ ha hb hab
  have hP_nonneg : 0 ≤ rfiPower G sMax (a • m₁ + b • m₂) :=
    rfiPower_nonneg hG (hsMax_nonneg (a • m₁ + b • m₂) hm)
  have hP_le : rfiPower G sMax (a • m₁ + b • m₂) ≤
      a * rfiPower G sMax m₁ + b * rfiPower G sMax m₂ := by
    simpa only [smul_eq_mul] using hP_conv.2 hm₁ hm₂ ha hb hab
  set pm : ℝ := rfiPower G sMax (a • m₁ + b • m₂)
  set p₁ : ℝ := rfiPower G sMax m₁
  set p₂ : ℝ := rfiPower G sMax m₂
  have hquad_mono : γ * pm + β * pm ^ 2 ≤
      γ * (a * p₁ + b * p₂) + β * (a * p₁ + b * p₂) ^ 2 := by
    have hsq : pm ^ 2 ≤ (a * p₁ + b * p₂) ^ 2 := sq_le_sq' (by linarith) hP_le
    exact add_le_add
      (mul_le_mul_of_nonneg_left hP_le hγ)
      (mul_le_mul_of_nonneg_left hsq hβ)
  have hquad_conv : γ * (a * p₁ + b * p₂) + β * (a * p₁ + b * p₂) ^ 2 ≤
      a * (γ * p₁ + β * p₁ ^ 2) + b * (γ * p₂ + β * p₂ ^ 2) := by
    have hdiff :
        a * (γ * p₁ + β * p₁ ^ 2) + b * (γ * p₂ + β * p₂ ^ 2) -
          (γ * (a * p₁ + b * p₂) + β * (a * p₁ + b * p₂) ^ 2) =
        β * a * b * (p₁ - p₂) ^ 2 +
          (1 - (a + b)) * (β * (a * p₁ ^ 2 + b * p₂ ^ 2)) := by
      ring
    have hrem : 0 ≤ β * a * b * (p₁ - p₂) ^ 2 := by positivity
    rw [hab, sub_self, zero_mul, add_zero] at hdiff
    linarith
  calc
    rfiPenaltyFromPSD γ β G sMax (a • m₁ + b • m₂)
      = γ * pm + β * pm ^ 2 := by simp [rfiPenaltyFromPSD_def, pm, smul_eq_mul]
    _ ≤ γ * (a * p₁ + b * p₂) + β * (a * p₁ + b * p₂) ^ 2 := hquad_mono
    _ ≤ a * (γ * p₁ + β * p₁ ^ 2) + b * (γ * p₂ + β * p₂ ^ 2) := hquad_conv
    _ = a • rfiPenaltyFromPSD γ β G sMax m₁ + b • rfiPenaltyFromPSD γ β G sMax m₂ := by
        simp [rfiPenaltyFromPSD_def, p₁, p₂, smul_eq_mul]

end ResidualRFI

/-! ### 2. Probability-Theoretic Linear Retrieval Variance Propagation -/

section LinearRetrieval

/-- Linearized geophysical retrieval estimator `ŷ_k(ω) = ∑_{j ∈ s} c_j T_j(ω)` combining
channel brightness-temperature measurements `T_j` with sensitivity weights `c_j`. -/
def linearEstimator {J Ωp : Type*} (s : Finset J) (c : J → ℝ) (T : J → Ωp → ℝ)
    (ω : Ωp) : ℝ :=
  ∑ j ∈ s, c j * T j ω

/-- Definitional unfolding of `linearEstimator`. -/
theorem linearEstimator_def {J Ωp : Type*} (s : Finset J) (c : J → ℝ) (T : J → Ωp → ℝ)
    (ω : Ωp) :
    linearEstimator s c T ω = ∑ j ∈ s, c j * T j ω :=
  rfl

@[simp, grind =]
theorem linearEstimator_empty {J Ωp : Type*} (c : J → ℝ) (T : J → Ωp → ℝ) (ω : Ωp) :
    linearEstimator ∅ c T ω = 0 := by
  simp [linearEstimator_def]

@[simp, grind =]
theorem linearEstimator_singleton {J Ωp : Type*} (j : J) (c : J → ℝ) (T : J → Ωp → ℝ)
    (ω : Ωp) :
    linearEstimator {j} c T ω = c j * T j ω := by
  simp [linearEstimator_def]

@[simp, grind =]
theorem linearEstimator_insert {J Ωp : Type*} [DecidableEq J] {j : J} {s : Finset J}
    (hj : j ∉ s) (c : J → ℝ) (T : J → Ωp → ℝ) (ω : Ωp) :
    linearEstimator (insert j s) c T ω = c j * T j ω + linearEstimator s c T ω := by
  simp [linearEstimator_def, Finset.sum_insert hj]

/-- Variance propagation for a linear retrieval estimator over pairwise uncorrelated
(zero-covariance), square-integrable channel brightness-temperature random variables:
`Var[∑ j, c_j T_j] = ∑ j, c_j^2 Var[T_j]`. -/
theorem variance_linearEstimator_eq_of_uncorrelated {J Ωp : Type*} [Fintype J]
    [MeasurableSpace Ωp] {μ : MeasureTheory.Measure Ωp} [MeasureTheory.IsFiniteMeasure μ]
    (c : J → ℝ) (T : J → Ωp → ℝ)
    (hT_mem : ∀ j, MeasureTheory.MemLp (T j) 2 μ)
    (hT_uncorr : Pairwise (fun j₁ j₂ ↦ ProbabilityTheory.covariance (T j₁) (T j₂) μ = 0)) :
    ProbabilityTheory.variance (linearEstimator Finset.univ c T) μ =
      ∑ j : J, c j ^ 2 * ProbabilityTheory.variance (T j) μ := by
  classical
  have hfun : linearEstimator Finset.univ c T = ∑ j : J, fun ω ↦ c j * T j ω := by
    ext ω
    simp [linearEstimator_def]
  rw [hfun, ProbabilityTheory.variance_sum (fun j ↦ (hT_mem j).const_mul (c j))]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.sum_eq_single j₁]
  · rw [ProbabilityTheory.covariance_self
      (((hT_mem j₁).const_mul (c j₁)).aestronglyMeasurable.aemeasurable),
      ProbabilityTheory.variance_const_mul]
  · intro j₂ _ hj₂
    rw [ProbabilityTheory.covariance_const_mul_left, ProbabilityTheory.covariance_const_mul_right,
      hT_uncorr hj₂.symm, mul_zero, mul_zero]
  · intro hj₁
    exact absurd (Finset.mem_univ j₁) hj₁

/-- Variance propagation for a linear retrieval estimator over pairwise independent,
square-integrable channel brightness-temperature random variables:
`Var[∑ j, c_j T_j] = ∑ j, c_j^2 Var[T_j]`. -/
theorem variance_linearEstimator_eq {J Ωp : Type*} [Fintype J]
    [MeasurableSpace Ωp] {μ : MeasureTheory.Measure Ωp}
    (c : J → ℝ) (T : J → Ωp → ℝ)
    (hT_mem : ∀ j, MeasureTheory.MemLp (T j) 2 μ)
    (hT_indep : Pairwise (fun j₁ j₂ ↦ ProbabilityTheory.IndepFun (T j₁) (T j₂) μ)) :
    ProbabilityTheory.variance (linearEstimator Finset.univ c T) μ =
      ∑ j : J, c j ^ 2 * ProbabilityTheory.variance (T j) μ := by
  have hfun : linearEstimator Finset.univ c T = ∑ j : J, fun ω ↦ c j * T j ω := by
    ext ω
    simp [linearEstimator_def]
  rw [hfun, ProbabilityTheory.IndepFun.variance_sum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact ProbabilityTheory.variance_const_mul (c j) (T j) μ
  · exact fun j _ ↦ (hT_mem j).const_mul (c j)
  · intro j₁ _ j₂ _ hij
    exact (hT_indep hij).comp (measurable_const_mul (c j₁)) (measurable_const_mul (c j₂))

end LinearRetrieval

/-! ### 3. Time–Frequency Discretization, Effective Bandwidth, Noise, and Feasibility -/

/-- Multi-channel EESS passive microwave radiometer and discretized time–frequency tile system.
Over an integration window of duration `τ > 0`, tiles `x : Ω` belong to channels `tileChannel x`
with durations `δt_x ∈ [0, τ]`, bandwidths `δf_x ≥ 0`, and clean duty cycles `α_x ∈ [0, 1]`.
Each channel `j : J` has baseline protected bandwidth `B_j^{(0)} > 0`, thermal-noise constant
`κ_j ≥ 0`, and residual RFI variance penalty `φ_j(M_j) ≥ 0`; each geophysical product `k : K`
has linear retrieval sensitivities `c_{k,j}` and maximum permissible RMSE `ε_k ≥ 0`. -/
@[ext]
structure RadiometerSystem (J K Ω : Type*)
    [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K]
    [Fintype Ω] [DecidableEq Ω] where
  /-- Radiometric integration window duration `τ` (in seconds). -/
  tau : ℝ
  /-- Integration window duration `τ` is strictly positive. -/
  tau_pos : 0 < tau
  /-- Baseline protected clean bandwidth `B_j^{(0)}` for each channel `j` (in Hz). -/
  baseBW : J → ℝ
  /-- Baseline protected bandwidth `B_j^{(0)}` is strictly positive on every channel. -/
  baseBW_pos : ∀ j, 0 < baseBW j
  /-- Radiometer system thermal-noise constant `κ_j` for each channel `j` (in K²·Hz·s). -/
  noiseConst : J → ℝ
  /-- Radiometer system noise constant `κ_j` is non-negative on every channel. -/
  noiseConst_nonneg : ∀ j, 0 ≤ noiseConst j
  /-- Channel assignment map `j(x)` sending each time–frequency tile `x` to its channel. -/
  tileChannel : Ω → J
  /-- Time duration `δt_x` of each time–frequency tile `x` (in seconds). -/
  tileDuration : Ω → ℝ
  /-- Tile duration `δt_x` is non-negative for every tile `x`. -/
  tileDuration_nonneg : ∀ x, 0 ≤ tileDuration x
  /-- Tile duration `δt_x` does not exceed the integration window duration `τ`. -/
  tileDuration_le_tau : ∀ x, tileDuration x ≤ tau
  /-- Frequency bandwidth `δf_x` of each time–frequency tile `x` (in Hz). -/
  tileBandwidth : Ω → ℝ
  /-- Tile bandwidth `δf_x` is non-negative for every tile `x`. -/
  tileBandwidth_nonneg : ∀ x, 0 ≤ tileBandwidth x
  /-- Clean duty cycle `α_x ∈ [0, 1]` of each time–frequency tile `x`. -/
  dutyCycle : Ω → ℝ
  /-- Clean duty cycle `α_x` is non-negative for every tile `x`. -/
  dutyCycle_nonneg : ∀ x, 0 ≤ dutyCycle x
  /-- Clean duty cycle `α_x` is at most `1` for every tile `x`. -/
  dutyCycle_le_one : ∀ x, dutyCycle x ≤ 1
  /-- Residual RFI variance penalty `φ_j(M_j)` on each channel `j` under mask `M_j` (in K²). -/
  rfiPenalty : J → ℝ
  /-- Residual RFI variance penalty `φ_j(M_j)` is non-negative on every channel. -/
  rfiPenalty_nonneg : ∀ j, 0 ≤ rfiPenalty j
  /-- Linearized retrieval sensitivity coefficient `c_{k,j}` of product `k` to channel `j`. -/
  sensitivity : K → J → ℝ
  /-- Maximum permissible root-mean-square error `ε_k` for each geophysical product `k`. -/
  maxRmse : K → ℝ
  /-- Maximum permissible RMSE `ε_k` is non-negative for every product `k`. -/
  maxRmse_nonneg : ∀ k, 0 ≤ maxRmse k

namespace RadiometerSystem

section SystemModel

variable {J K Ω : Type*}
  [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]
  [Fintype Ω] [DecidableEq Ω]

/-- Physical spectral volume `α_x · δt_x · δf_x` (in Hz·s) contributed by designating
time–frequency tile `x` as quiet. -/
def tileSpectralVolume (sys : RadiometerSystem J K Ω) (x : Ω) : ℝ :=
  sys.dutyCycle x * sys.tileDuration x * sys.tileBandwidth x

/-- Definitional unfolding of `tileSpectralVolume`. -/
theorem tileSpectralVolume_def (sys : RadiometerSystem J K Ω) (x : Ω) :
    sys.tileSpectralVolume x = sys.dutyCycle x * sys.tileDuration x * sys.tileBandwidth x :=
  rfl

/-- Spectral volume `sys.tileSpectralVolume x` of every tile `x` is non-negative. -/
theorem tileSpectralVolume_nonneg (sys : RadiometerSystem J K Ω) (x : Ω) :
    0 ≤ sys.tileSpectralVolume x := by
  rw [tileSpectralVolume_def]
  exact mul_nonneg (mul_nonneg (sys.dutyCycle_nonneg x) (sys.tileDuration_nonneg x))
    (sys.tileBandwidth_nonneg x)

/-- Spectral volume `sys.tileSpectralVolume x` is bounded above by the full integration-window
bandwidth product `sys.tau * sys.tileBandwidth x`. -/
theorem tileSpectralVolume_le (sys : RadiometerSystem J K Ω) (x : Ω) :
    sys.tileSpectralVolume x ≤ sys.tau * sys.tileBandwidth x := by
  rw [tileSpectralVolume_def]
  have h1 : sys.dutyCycle x * sys.tileDuration x ≤ 1 * sys.tau :=
    mul_le_mul (sys.dutyCycle_le_one x) (sys.tileDuration_le_tau x)
      (sys.tileDuration_nonneg x) zero_le_one
  have h2 : sys.dutyCycle x * sys.tileDuration x * sys.tileBandwidth x ≤
      1 * sys.tau * sys.tileBandwidth x :=
    mul_le_mul_of_nonneg_right h1 (sys.tileBandwidth_nonneg x)
  linarith

/-- Effective clean bandwidth `B_j(S) = B_j^{(0)} + τ⁻¹ ∑_{x ∈ S, j(x)=j} α_x δt_x δf_x`
(in Hz) available to channel `j` under quiet-tile allocation `S`. -/
noncomputable def effectiveBandwidth (sys : RadiometerSystem J K Ω) (S : Finset Ω) (j : J) : ℝ :=
  sys.baseBW j +
    (∑ x ∈ S.filter (fun x ↦ sys.tileChannel x = j), sys.tileSpectralVolume x) / sys.tau

/-- Definitional unfolding of `effectiveBandwidth`. -/
theorem effectiveBandwidth_def (sys : RadiometerSystem J K Ω) (S : Finset Ω) (j : J) :
    sys.effectiveBandwidth S j =
      sys.baseBW j +
        (∑ x ∈ S.filter (fun x ↦ sys.tileChannel x = j), sys.tileSpectralVolume x) / sys.tau :=
  rfl

@[simp, grind =]
theorem effectiveBandwidth_empty (sys : RadiometerSystem J K Ω) (j : J) :
    sys.effectiveBandwidth ∅ j = sys.baseBW j := by
  simp [effectiveBandwidth_def]

/-- Effective clean bandwidth `sys.effectiveBandwidth S j` is always at least the baseline
protected bandwidth `sys.baseBW j`. -/
theorem baseBW_le_effectiveBandwidth (sys : RadiometerSystem J K Ω) (S : Finset Ω) (j : J) :
    sys.baseBW j ≤ sys.effectiveBandwidth S j := by
  rw [effectiveBandwidth_def]
  have hsum : 0 ≤ ∑ x ∈ S.filter (fun x ↦ sys.tileChannel x = j), sys.tileSpectralVolume x :=
    Finset.sum_nonneg fun x _ ↦ sys.tileSpectralVolume_nonneg x
  have hdiv : 0 ≤
      (∑ x ∈ S.filter (fun x ↦ sys.tileChannel x = j), sys.tileSpectralVolume x) / sys.tau :=
    div_nonneg hsum sys.tau_pos.le
  linarith

/-- Effective clean bandwidth `sys.effectiveBandwidth S j` is strictly positive for every
allocation `S` and channel `j`, ensuring non-singularity of the radiometer equation. -/
theorem effectiveBandwidth_pos (sys : RadiometerSystem J K Ω) (S : Finset Ω) (j : J) :
    0 < sys.effectiveBandwidth S j :=
  lt_of_lt_of_le (sys.baseBW_pos j) (sys.baseBW_le_effectiveBandwidth S j)

/-- Effective clean bandwidth `sys.effectiveBandwidth S j` is monotone non-decreasing with
respect to the quiet-tile allocation `S`. -/
theorem effectiveBandwidth_mono (sys : RadiometerSystem J K Ω) {S₁ S₂ : Finset Ω}
    (hS : S₁ ⊆ S₂) (j : J) :
    sys.effectiveBandwidth S₁ j ≤ sys.effectiveBandwidth S₂ j := by
  rw [effectiveBandwidth_def, effectiveBandwidth_def]
  have hsub : S₁.filter (fun x ↦ sys.tileChannel x = j) ⊆
      S₂.filter (fun x ↦ sys.tileChannel x = j) :=
    Finset.filter_subset_filter _ hS
  have hsum : ∑ x ∈ S₁.filter (fun x ↦ sys.tileChannel x = j), sys.tileSpectralVolume x ≤
      ∑ x ∈ S₂.filter (fun x ↦ sys.tileChannel x = j), sys.tileSpectralVolume x :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ sys.tileSpectralVolume_nonneg x
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hsum sys.tau_pos.le)

/-- Inserting a fresh tile `x ∉ S` belonging to channel `j` increases channel `j`'s effective
clean bandwidth by `sys.tileSpectralVolume x / sys.tau`. -/
theorem effectiveBandwidth_insert_eq (sys : RadiometerSystem J K Ω) {x : Ω} {S : Finset Ω}
    {j : J} (hx : x ∉ S) (hj : sys.tileChannel x = j) :
    sys.effectiveBandwidth (insert x S) j =
      sys.effectiveBandwidth S j + sys.tileSpectralVolume x / sys.tau := by
  have hx_filt : x ∉ S.filter (fun y ↦ sys.tileChannel y = j) :=
    fun hmem ↦ hx (Finset.mem_filter.mp hmem).1
  rw [effectiveBandwidth_def, effectiveBandwidth_def, Finset.filter_insert]
  split_ifs
  rw [Finset.sum_insert hx_filt, add_div]
  ring

/-- Inserting a tile `x` belonging to a different channel `sys.tileChannel x ≠ j` leaves
channel `j`'s effective clean bandwidth unchanged. -/
theorem effectiveBandwidth_insert_ne (sys : RadiometerSystem J K Ω) {x : Ω} (S : Finset Ω)
    {j : J} (hj : sys.tileChannel x ≠ j) :
    sys.effectiveBandwidth (insert x S) j = sys.effectiveBandwidth S j := by
  rw [effectiveBandwidth_def, effectiveBandwidth_def, Finset.filter_insert]
  split_ifs with h
  · exact absurd h hj
  · rfl

/-- Effective clean bandwidth satisfies the modular valuation identity
`B_j(S₁ ∪ S₂) + B_j(S₁ ∩ S₂) = B_j(S₁) + B_j(S₂)`. -/
theorem effectiveBandwidth_union_add_inter (sys : RadiometerSystem J K Ω)
    (S₁ S₂ : Finset Ω) (j : J) :
    sys.effectiveBandwidth (S₁ ∪ S₂) j + sys.effectiveBandwidth (S₁ ∩ S₂) j =
      sys.effectiveBandwidth S₁ j + sys.effectiveBandwidth S₂ j := by
  have hfilt_inter :
      (S₁ ∩ S₂).filter (fun x ↦ sys.tileChannel x = j) =
        S₁.filter (fun x ↦ sys.tileChannel x = j) ∩
          S₂.filter (fun x ↦ sys.tileChannel x = j) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_inter]
    tauto
  rw [effectiveBandwidth_def, effectiveBandwidth_def, effectiveBandwidth_def,
    effectiveBandwidth_def, Finset.filter_union, hfilt_inter]
  have hsum :
      (∑ x ∈ S₁.filter (fun x ↦ sys.tileChannel x = j) ∪
          S₂.filter (fun x ↦ sys.tileChannel x = j), sys.tileSpectralVolume x) +
        (∑ x ∈ S₁.filter (fun x ↦ sys.tileChannel x = j) ∩
          S₂.filter (fun x ↦ sys.tileChannel x = j), sys.tileSpectralVolume x) =
      (∑ x ∈ S₁.filter (fun x ↦ sys.tileChannel x = j), sys.tileSpectralVolume x) +
        (∑ x ∈ S₂.filter (fun x ↦ sys.tileChannel x = j), sys.tileSpectralVolume x) :=
    Finset.sum_union_inter
  have hdiv :
      (∑ x ∈ S₁.filter (fun x ↦ sys.tileChannel x = j) ∪
          S₂.filter (fun x ↦ sys.tileChannel x = j), sys.tileSpectralVolume x) / sys.tau +
        (∑ x ∈ S₁.filter (fun x ↦ sys.tileChannel x = j) ∩
          S₂.filter (fun x ↦ sys.tileChannel x = j), sys.tileSpectralVolume x) / sys.tau =
      (∑ x ∈ S₁.filter (fun x ↦ sys.tileChannel x = j), sys.tileSpectralVolume x) / sys.tau +
        (∑ x ∈ S₂.filter (fun x ↦ sys.tileChannel x = j), sys.tileSpectralVolume x) / sys.tau := by
    rw [← add_div, hsum, add_div]
  linarith

/-- Thermal-noise brightness-temperature variance `σ_{j,th}^2(S) = κ_j / (B_j(S) · τ)` (in K²)
in channel `j` under quiet-tile allocation `S`. -/
noncomputable def thermalNoiseVar (sys : RadiometerSystem J K Ω) (S : Finset Ω) (j : J) : ℝ :=
  sys.noiseConst j / (sys.effectiveBandwidth S j * sys.tau)

/-- Definitional unfolding of `thermalNoiseVar`. -/
theorem thermalNoiseVar_def (sys : RadiometerSystem J K Ω) (S : Finset Ω) (j : J) :
    sys.thermalNoiseVar S j = sys.noiseConst j / (sys.effectiveBandwidth S j * sys.tau) :=
  rfl

/-- Thermal-noise variance `sys.thermalNoiseVar S j` is non-negative for every allocation `S`
and channel `j`. -/
theorem thermalNoiseVar_nonneg (sys : RadiometerSystem J K Ω) (S : Finset Ω) (j : J) :
    0 ≤ sys.thermalNoiseVar S j := by
  rw [thermalNoiseVar_def]
  exact div_nonneg (sys.noiseConst_nonneg j)
    (mul_pos (sys.effectiveBandwidth_pos S j) sys.tau_pos).le

/-- Thermal-noise variance `sys.thermalNoiseVar S j` is antitone (non-increasing) with respect
to the quiet-tile allocation `S`. -/
theorem thermalNoiseVar_anti (sys : RadiometerSystem J K Ω) {S₁ S₂ : Finset Ω}
    (hS : S₁ ⊆ S₂) (j : J) :
    sys.thermalNoiseVar S₂ j ≤ sys.thermalNoiseVar S₁ j := by
  rw [thermalNoiseVar_def, thermalNoiseVar_def]
  exact div_le_div_of_nonneg_left (sys.noiseConst_nonneg j)
    (mul_pos (sys.effectiveBandwidth_pos S₁ j) sys.tau_pos)
    (mul_le_mul_of_nonneg_right (sys.effectiveBandwidth_mono hS j) sys.tau_pos.le)

/-- Total measurement error variance `σ_j^2(B_j(S), M_j) = σ_{j,th}^2(S) + φ_j(M_j)` (in K²)
in channel `j` under quiet-tile allocation `S`. -/
noncomputable def channelTotalVar (sys : RadiometerSystem J K Ω) (S : Finset Ω) (j : J) : ℝ :=
  sys.thermalNoiseVar S j + sys.rfiPenalty j

/-- Definitional unfolding of `channelTotalVar`. -/
theorem channelTotalVar_def (sys : RadiometerSystem J K Ω) (S : Finset Ω) (j : J) :
    sys.channelTotalVar S j = sys.thermalNoiseVar S j + sys.rfiPenalty j :=
  rfl

/-- Total measurement error variance `sys.channelTotalVar S j` is non-negative for every
allocation `S` and channel `j`. -/
theorem channelTotalVar_nonneg (sys : RadiometerSystem J K Ω) (S : Finset Ω) (j : J) :
    0 ≤ sys.channelTotalVar S j := by
  rw [channelTotalVar_def]
  exact add_nonneg (sys.thermalNoiseVar_nonneg S j) (sys.rfiPenalty_nonneg j)

/-- Total measurement error variance `sys.channelTotalVar S j` is antitone (non-increasing) with
respect to the quiet-tile allocation `S`. -/
theorem channelTotalVar_anti (sys : RadiometerSystem J K Ω) {S₁ S₂ : Finset Ω}
    (hS : S₁ ⊆ S₂) (j : J) :
    sys.channelTotalVar S₂ j ≤ sys.channelTotalVar S₁ j := by
  rw [channelTotalVar_def, channelTotalVar_def]
  exact add_le_add_left (sys.thermalNoiseVar_anti hS j) (sys.rfiPenalty j)

/-- Linearized geophysical retrieval error variance `Var[ŷ_k] = ∑ j, c_{k,j}^2 σ_j^2(S)` for
geophysical product `k` under quiet-tile allocation `S`. -/
noncomputable def retrievalVar (sys : RadiometerSystem J K Ω) (S : Finset Ω) (k : K) : ℝ :=
  ∑ j : J, sys.sensitivity k j ^ 2 * sys.channelTotalVar S j

/-- Definitional unfolding of `retrievalVar`. -/
theorem retrievalVar_def (sys : RadiometerSystem J K Ω) (S : Finset Ω) (k : K) :
    sys.retrievalVar S k = ∑ j : J, sys.sensitivity k j ^ 2 * sys.channelTotalVar S j :=
  rfl

/-- Retrieval error variance `sys.retrievalVar S k` is non-negative for every allocation `S`
and geophysical product `k`. -/
theorem retrievalVar_nonneg (sys : RadiometerSystem J K Ω) (S : Finset Ω) (k : K) :
    0 ≤ sys.retrievalVar S k := by
  rw [retrievalVar_def]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (sys.channelTotalVar_nonneg S j)

/-- Retrieval error variance `sys.retrievalVar S k` is antitone (non-increasing) with respect
to the quiet-tile allocation `S`. -/
theorem retrievalVar_anti (sys : RadiometerSystem J K Ω) {S₁ S₂ : Finset Ω}
    (hS : S₁ ⊆ S₂) (k : K) :
    sys.retrievalVar S₂ k ≤ sys.retrievalVar S₁ k := by
  rw [retrievalVar_def, retrievalVar_def]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (sys.channelTotalVar_anti hS j) (sq_nonneg _)

/-- Exact equality between the deterministic retrieval error variance `sys.retrievalVar S k` and
the probabilistic variance `Var[linearEstimator Finset.univ (sys.sensitivity k) T]` when the
channel brightness-temperature measurements `T_j` are pairwise uncorrelated, square-integrable
random variables with channel variances `Var[T_j] = sys.channelTotalVar S j`. -/
theorem retrievalVar_eq_variance_linearEstimator_of_uncorrelated (sys : RadiometerSystem J K Ω)
    (S : Finset Ω) (k : K) {Ωp : Type*} [MeasurableSpace Ωp]
    {μ : MeasureTheory.Measure Ωp} [MeasureTheory.IsFiniteMeasure μ]
    (T : J → Ωp → ℝ)
    (hT_mem : ∀ j, MeasureTheory.MemLp (T j) 2 μ)
    (hT_uncorr : Pairwise (fun j₁ j₂ ↦ ProbabilityTheory.covariance (T j₁) (T j₂) μ = 0))
    (hT_var : ∀ j, ProbabilityTheory.variance (T j) μ = sys.channelTotalVar S j) :
    sys.retrievalVar S k =
      ProbabilityTheory.variance (linearEstimator Finset.univ (sys.sensitivity k) T) μ := by
  rw [retrievalVar_def, variance_linearEstimator_eq_of_uncorrelated (sys.sensitivity k) T
    hT_mem hT_uncorr]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hT_var j]

/-- Exact equality between the deterministic retrieval error variance `sys.retrievalVar S k` and
the probabilistic variance `Var[linearEstimator Finset.univ (sys.sensitivity k) T]` when the
channel brightness-temperature measurements `T_j` are pairwise independent, square-integrable
random variables with channel variances `Var[T_j] = sys.channelTotalVar S j`. -/
theorem retrievalVar_eq_variance_linearEstimator (sys : RadiometerSystem J K Ω)
    (S : Finset Ω) (k : K) {Ωp : Type*} [MeasurableSpace Ωp]
    {μ : MeasureTheory.Measure Ωp}
    (T : J → Ωp → ℝ)
    (hT_mem : ∀ j, MeasureTheory.MemLp (T j) 2 μ)
    (hT_indep : Pairwise (fun j₁ j₂ ↦ ProbabilityTheory.IndepFun (T j₁) (T j₂) μ))
    (hT_var : ∀ j, ProbabilityTheory.variance (T j) μ = sys.channelTotalVar S j) :
    sys.retrievalVar S k =
      ProbabilityTheory.variance (linearEstimator Finset.univ (sys.sensitivity k) T) μ := by
  rw [retrievalVar_def, variance_linearEstimator_eq (sys.sensitivity k) T hT_mem hT_indep]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hT_var j]

/-- Mission accuracy feasibility predicate: an allocation `S : Finset Ω` is feasible if every
geophysical product `k` satisfies `sys.retrievalVar S k ≤ sys.maxRmse k ^ 2`. -/
def IsFeasibleAlloc (sys : RadiometerSystem J K Ω) (S : Finset Ω) : Prop :=
  ∀ k, sys.retrievalVar S k ≤ sys.maxRmse k ^ 2

/-- Definitional unfolding of `IsFeasibleAlloc`. -/
theorem isFeasibleAlloc_def (sys : RadiometerSystem J K Ω) (S : Finset Ω) :
    sys.IsFeasibleAlloc S ↔ ∀ k, sys.retrievalVar S k ≤ sys.maxRmse k ^ 2 :=
  Iff.rfl

/-- Feasibility is upward-closed: if `S₁` satisfies all mission accuracy constraints and
`S₁ ⊆ S₂`, then `S₂` also satisfies all mission accuracy constraints. -/
theorem IsFeasibleAlloc.mono {sys : RadiometerSystem J K Ω} {S₁ S₂ : Finset Ω}
    (hfeas : sys.IsFeasibleAlloc S₁) (hS : S₁ ⊆ S₂) :
    sys.IsFeasibleAlloc S₂ :=
  fun k ↦ (sys.retrievalVar_anti hS k).trans (hfeas k)

/-- Finite set `mathcal{A} ⊆ 2^Ω` of all quiet-tile allocations satisfying mission accuracy
constraints. -/
noncomputable def feasibleAllocs (sys : RadiometerSystem J K Ω) : Finset (Finset Ω) :=
  Finset.univ.filter (fun S ↦ ∀ k, sys.retrievalVar S k ≤ sys.maxRmse k ^ 2)

/-- Definitional unfolding of `feasibleAllocs`. -/
theorem feasibleAllocs_def (sys : RadiometerSystem J K Ω) :
    sys.feasibleAllocs =
      Finset.univ.filter (fun S ↦ ∀ k, sys.retrievalVar S k ≤ sys.maxRmse k ^ 2) :=
  rfl

@[simp, grind =]
theorem mem_feasibleAllocs_iff (sys : RadiometerSystem J K Ω) (S : Finset Ω) :
    S ∈ sys.feasibleAllocs ↔ sys.IsFeasibleAlloc S := by
  simp [feasibleAllocs_def, isFeasibleAlloc_def]

/-- The family `sys.feasibleAllocs` of feasible allocations forms an upper set in `Finset Ω`. -/
theorem feasibleAllocs_upper (sys : RadiometerSystem J K Ω) :
    IsUpperSet (sys.feasibleAllocs : Set (Finset Ω)) := by
  intro S₁ S₂ hS h₁
  rw [Finset.mem_coe, mem_feasibleAllocs_iff] at h₁ ⊢
  exact h₁.mono hS

end SystemModel

end RadiometerSystem

/-! ### 4. Concrete AMSR-2 Benchmark Instantiation -/

section BenchmarkWitness

/-- Concrete three-channel, 300-tile AMSR-2 Integrated Water Vapor (IWV) radiometer system
configuration (`c_{IWV} = [0.45, -0.20, 0.05]`, `κ = 500`, `ε_{IWV} = 0.5`). -/
noncomputable def amsr2System : RadiometerSystem (Fin 3) (Fin 1) (Fin 3 × Fin 100) where
  tau := 1
  tau_pos := zero_lt_one
  baseBW := fun _ ↦ 300
  baseBW_pos := fun _ ↦ by norm_num
  noiseConst := fun _ ↦ 500
  noiseConst_nonneg := fun _ ↦ by norm_num
  tileChannel := fun x ↦ x.1
  tileDuration := fun _ ↦ 1 / 20
  tileDuration_nonneg := fun _ ↦ by norm_num
  tileDuration_le_tau := fun _ ↦ by norm_num
  tileBandwidth := fun _ ↦ 60
  tileBandwidth_nonneg := fun _ ↦ by norm_num
  dutyCycle := fun _ ↦ 1
  dutyCycle_nonneg := fun _ ↦ zero_le_one
  dutyCycle_le_one := fun _ ↦ le_rfl
  rfiPenalty := fun _ ↦ 0
  rfiPenalty_nonneg := fun _ ↦ le_rfl
  sensitivity := fun _ j ↦ ![0.45, -0.20, 0.05] j
  maxRmse := fun _ ↦ 0.5
  maxRmse_nonneg := fun _ ↦ by norm_num

/-- Under `amsr2System`, the baseline protected bandwidth alone (`S = ∅`) fails to satisfy
the IWV mission accuracy constraint. -/
theorem amsr2System_not_isFeasibleAlloc_empty : ¬ amsr2System.IsFeasibleAlloc ∅ := by
  rw [RadiometerSystem.isFeasibleAlloc_def]
  push Not
  refine ⟨0, ?_⟩
  simp only [RadiometerSystem.retrievalVar_def, RadiometerSystem.channelTotalVar_def,
    RadiometerSystem.thermalNoiseVar_def, RadiometerSystem.effectiveBandwidth_empty,
    amsr2System, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  norm_num

/-- Under `amsr2System`, procuring all quiet tiles (`S = Finset.univ`) satisfies the IWV mission
accuracy constraint. -/
theorem amsr2System_isFeasibleAlloc_univ : amsr2System.IsFeasibleAlloc Finset.univ := by
  intro k
  fin_cases k
  have hbw : ∀ j : Fin 3, amsr2System.effectiveBandwidth Finset.univ j = 600 := by
    intro j
    rw [RadiometerSystem.effectiveBandwidth_def]
    have hfilt :
        (Finset.univ : Finset (Fin 3 × Fin 100)).filter (fun x ↦ amsr2System.tileChannel x = j) =
          (Finset.univ : Finset (Fin 100)).map
            ⟨fun y ↦ (j, y), fun y₁ y₂ h ↦ (Prod.mk.inj h).2⟩ := by
      ext ⟨a, b⟩
      rw [Finset.mem_filter, Finset.mem_map]
      simp only [Finset.mem_univ, true_and, amsr2System]
      constructor
      · rintro rfl
        exact ⟨b, rfl⟩
      · rintro ⟨y, hy⟩
        exact (Prod.mk.inj hy).1.symm
    have hvol : ∀ x : Fin 3 × Fin 100, amsr2System.tileSpectralVolume x = 3 := by
      intro x
      simp only [RadiometerSystem.tileSpectralVolume_def, amsr2System]
      norm_num
    rw [hfilt, Finset.sum_map]
    simp only [hvol, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    simp only [amsr2System]
    norm_num
  rw [RadiometerSystem.retrievalVar_def]
  simp only [RadiometerSystem.channelTotalVar_def, RadiometerSystem.thermalNoiseVar_def, hbw]
  simp only [amsr2System, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  norm_num

end BenchmarkWitness

end Papers.arxiv_2603_18776
