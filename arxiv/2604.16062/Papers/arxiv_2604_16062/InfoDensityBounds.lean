module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guodong Sun, Samir M. Perlaza, Philippe
   Mary, Jean-Marie Gorce, "VLSF Decoding with Reliability Guarantees over Correlated
   Noncoherent Fading Channels", arXiv:2604.16062 (v1), https://arxiv.org/abs/2604.16062.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2604_16062.VLSFSampleSpace
public import PaperLib.InformationTheory.Renyi.Divergence
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Information Density Lower and Upper Bounds via Change of Fading Measure

This module formalizes the change-of-measure representation of the marginal output density,
Theorem 2 (`\label{thm:lower_bound}`), Remark 2 (operational bridge to threshold-based VLSF
decoding), and Theorem 3 (`\label{thm:lower_bound_numerator}`) from Section 3
(`\label{sec:main_result}`) of `arXiv:2604.16062v1` for **general correlated fading processes**
$P_{H^n}$ (as explicitly noted at `3_Main_Results.tex` line 10) together with their Gauss–Markov
specializations:

1. **Change-of-measure representation (`\label{eq:llr_H}`, `\label{eq:output_change_of_measure}`)**:
   for any fading probability measure $P_{H^n}$ and reference measure $Q_{H^n}$ with
   $P_{H^n} \ll Q_{H^n}$, $L(h^n) = \frac{\mathrm{d}P_{H^n}}{\mathrm{d}Q_{H^n}}(h^n)$ gives
   $f_{Y^n}(y^n) = \int f_{Y^n \mid H^n}(y^n \mid h^n) L(h^n)\,\mathrm{d}Q_{H^n}(h^n)$.
2. **Theorem 2 (`\label{thm:lower_bound}`, Hölder Lower Bound) and Remark 2**:
   for general $P_{H^n} \ll Q_{H^n}$ and $r > 1$ with $s = \frac{r}{r - 1}$, Hölder's inequality
   (`\label{eq:holder_inequality}`) and $\mathbb{E}_{Q_{H^n}}[L(H^n)^r] =
   \exp((r - 1) D_r(P_{H^n} \Vert Q_{H^n}))$ (`\label{eq:renyi_term}`) yield the lower bound
   (`\label{eq:holder_measure}`), stated both in `EReal` (for all $Q_{H^n} \in \mathcal{Q}$ without
   finiteness restriction) and in `ℝ` (under finite Hellinger integral), plus the Remark 2
   operational VLSF reliability guarantee on both `vlsfSampleMeasure` and `vlsfJointMeasure`.
3. **Theorem 3 (`\label{thm:lower_bound_numerator}`, KL Upper Bound and Erratum)**:
   Jensen's inequality under $Q_{H^n}$ gives $\mathbb{E}_{Q_{H^n}}[\log L(H^n)] =
   -D(Q_{H^n} \Vert P_{H^n})$, yielding the repaired general-fading upper bound in both `EReal`
   and `ℝ`, a sufficient condition for the printed formula (`klInfoDensityUpperBoundPaper`), and
   a Gaussian counterexample showing that the printed direction $D(P_{H^n} \Vert Q_{H^n})$ can fail.
-/

@[expose] public section

noncomputable section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2604_16062

/-! ### 1. General-fading change-of-measure representation of the marginal output density -/

section ChangeOfMeasure

/-- General Radon–Nikodym fading likelihood ratio
$L(h^n) = \frac{\mathrm{d}P_{H^n}}{\mathrm{d}Q_{H^n}}(h^n)$ (`\label{eq:llr_H}`). -/
def fadingRNLikelihoodRatioOf {n : ℕ} (P_Hn Q_H : Measure (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (P_Hn.rnDeriv Q_H h).toReal

/-- Definitional unfolding of `fadingRNLikelihoodRatioOf`. -/
theorem fadingRNLikelihoodRatioOf_def {n : ℕ} (P_Hn Q_H : Measure (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n)) :
    fadingRNLikelihoodRatioOf P_Hn Q_H h = (P_Hn.rnDeriv Q_H h).toReal :=
  rfl

/-- Nonnegativity of `fadingRNLikelihoodRatioOf`. -/
theorem fadingRNLikelihoodRatioOf_nonneg {n : ℕ} (P_Hn Q_H : Measure (EuclideanSpace ℝ (Fin n)))
    (h : EuclideanSpace ℝ (Fin n)) :
    0 ≤ fadingRNLikelihoodRatioOf P_Hn Q_H h :=
  ENNReal.toReal_nonneg

/-- Measurability of `fadingRNLikelihoodRatioOf`. -/
@[fun_prop]
theorem measurable_fadingRNLikelihoodRatioOf {n : ℕ}
    (P_Hn Q_H : Measure (EuclideanSpace ℝ (Fin n))) :
    Measurable (fadingRNLikelihoodRatioOf P_Hn Q_H) :=
  (Measure.measurable_rnDeriv P_Hn Q_H).ennreal_toReal

/-- Gauss–Markov specialization of the Radon–Nikodym fading likelihood ratio
$L(h^n) = \frac{\mathrm{d}P_{H^n}}{\mathrm{d}Q_{H^n}}(h^n)$ (`\label{eq:llr_H}`). -/
def fadingRNLikelihoodRatio {n : ℕ} (ρ : ℝ)
    (Q_H : Measure (EuclideanSpace ℝ (Fin n))) (h : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fadingRNLikelihoodRatioOf (fadingMeasure n ρ) Q_H h

/-- Definitional unfolding of `fadingRNLikelihoodRatio`. -/
theorem fadingRNLikelihoodRatio_def {n : ℕ} (ρ : ℝ)
    (Q_H : Measure (EuclideanSpace ℝ (Fin n))) (h : EuclideanSpace ℝ (Fin n)) :
    fadingRNLikelihoodRatio ρ Q_H h = ((fadingMeasure n ρ).rnDeriv Q_H h).toReal :=
  rfl

/-- Nonnegativity of `fadingRNLikelihoodRatio`. -/
theorem fadingRNLikelihoodRatio_nonneg {n : ℕ} (ρ : ℝ)
    (Q_H : Measure (EuclideanSpace ℝ (Fin n))) (h : EuclideanSpace ℝ (Fin n)) :
    0 ≤ fadingRNLikelihoodRatio ρ Q_H h :=
  ENNReal.toReal_nonneg

/-- Measurability of `fadingRNLikelihoodRatio`. -/
@[fun_prop]
theorem measurable_fadingRNLikelihoodRatio {n : ℕ} (ρ : ℝ)
    (Q_H : Measure (EuclideanSpace ℝ (Fin n))) : Measurable (fadingRNLikelihoodRatio ρ Q_H) :=
  measurable_fadingRNLikelihoodRatioOf (fadingMeasure n ρ) Q_H

/-- Lebesgue-density fading likelihood ratio $f_{H^n}(h^n) / q_{H^n}(h^n)$ for Gauss–Markov
fading. -/
def fadingDensityRatio {n : ℕ} (ρ : ℝ)
    (q_H : EuclideanSpace ℝ (Fin n) → ℝ) (h : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fadingDensity n ρ h / q_H h

/-- Definitional unfolding of `fadingDensityRatio`. -/
theorem fadingDensityRatio_def {n : ℕ} (ρ : ℝ)
    (q_H : EuclideanSpace ℝ (Fin n) → ℝ) (h : EuclideanSpace ℝ (Fin n)) :
    fadingDensityRatio ρ q_H h = fadingDensity n ρ h / q_H h :=
  rfl

/-- **General-fading change-of-measure representation of the marginal output density**
(`\label{eq:llr_H}`, `\label{eq:output_change_of_measure}`, Eq. 12): for any fading probability
measure $P_{H^n}$ and reference probability measure $Q_{H^n}$ with $P_{H^n} \ll Q_{H^n}$,
$f_{Y^n}(y^n) = \int f_{Y^n \mid H^n}(y^n \mid h^n) L(h^n)\,\mathrm{d}Q_{H^n}(h^n)$. -/
theorem marginalOutputDensityOf_eq_integral_fadingRNLikelihoodRatioOf {n : ℕ}
    (P_Xn P_Hn Q_H : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P_Hn] [IsProbabilityMeasure Q_H]
    (σ_z : ℝ) (hac : P_Hn ≪ Q_H) (y : EuclideanSpace ℝ (Fin n)) :
    marginalOutputDensityOf P_Xn P_Hn σ_z y =
      ∫ h, condOutputDensityGivenFading P_Xn σ_z h y * fadingRNLikelihoodRatioOf P_Hn Q_H h ∂Q_H :=
  by
  have : P_Hn.HaveLebesgueDecomposition Q_H := Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
  have hwd := Measure.withDensity_rnDeriv_eq P_Hn Q_H hac
  rw [marginalOutputDensityOf_def]
  nth_rw 1 [← hwd]
  rw [integral_withDensity_eq_integral_toReal_smul
    (Measure.measurable_rnDeriv P_Hn Q_H) (Measure.rnDeriv_lt_top P_Hn Q_H)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
  dsimp only
  rw [fadingRNLikelihoodRatioOf_def, smul_eq_mul, mul_comm]

/-- Gauss–Markov specialization of `marginalOutputDensityOf_eq_integral_fadingRNLikelihoodRatioOf`.
-/
theorem marginalOutputDensity_eq_integral_fadingRNLikelihoodRatio {n : ℕ}
    (P_Xn Q_H : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q_H]
    (ρ σ_z : ℝ) (hac : fadingMeasure n ρ ≪ Q_H) (y : EuclideanSpace ℝ (Fin n)) :
    marginalOutputDensity P_Xn ρ σ_z y =
      ∫ h, condOutputDensityGivenFading P_Xn σ_z h y * fadingRNLikelihoodRatio ρ Q_H h ∂Q_H :=
  marginalOutputDensityOf_eq_integral_fadingRNLikelihoodRatioOf P_Xn (fadingMeasure n ρ) Q_H σ_z
    hac y

/-- Under $P_{H^n} \ll Q_{H^n}$, $h^n \mapsto f_{Y^n \mid H^n}(y^n \mid h^n) L(h^n)$ is
integrable with respect to $Q_{H^n}$. -/
theorem integrable_condOutputDensityGivenFading_mul_fadingRNLikelihoodRatioOf {n : ℕ}
    (P_Xn P_Hn Q_H : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P_Xn] [IsProbabilityMeasure P_Hn] [IsProbabilityMeasure Q_H]
    (σ_z : ℝ) (hac : P_Hn ≪ Q_H) (y : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun h ↦ condOutputDensityGivenFading P_Xn σ_z h y *
      fadingRNLikelihoodRatioOf P_Hn Q_H h) Q_H := by
  have : P_Hn.HaveLebesgueDecomposition Q_H := Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
  have hwd := Measure.withDensity_rnDeriv_eq P_Hn Q_H hac
  have hint := integrable_condOutputDensityGivenFading P_Xn P_Hn σ_z y
  rw [← hwd, integrable_withDensity_iff_integrable_smul'
    (Measure.measurable_rnDeriv P_Hn Q_H) (Measure.rnDeriv_lt_top P_Hn Q_H)] at hint
  simpa only [fadingRNLikelihoodRatioOf_def, smul_eq_mul, mul_comm] using hint

/-- For $\rho \in [0, 1)$ and $Q_{H^n} = \mathrm{volume}.\mathrm{withDensity}(q_{H^n})$ with
positive measurable density $q_{H^n}$, $P_{H^n} \ll Q_{H^n}$ and `fadingRNLikelihoodRatio ρ Q_H`
agrees $Q_{H^n}$-a.e. with `fadingDensityRatio ρ q_H`. -/
theorem fadingRNLikelihoodRatio_ae_eq_fadingDensityRatio {n : ℕ}
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    {q_H : EuclideanSpace ℝ (Fin n) → ℝ} (hq_meas : Measurable q_H) (hq_pos : ∀ h, 0 < q_H h) :
    let Q_H := volume.withDensity (fun h ↦ ENNReal.ofReal (q_H h))
    fadingMeasure n ρ ≪ Q_H ∧
      fadingRNLikelihoodRatio ρ Q_H =ᵐ[Q_H] fadingDensityRatio ρ q_H := by
  intro Q_H
  have hac_fv : fadingMeasure n ρ ≪ volume := by
    rw [fadingMeasure_eq_withDensity n hρ₀ hρ₁]
    exact withDensity_absolutelyContinuous _ _
  have hac_qv : Q_H ≪ volume := withDensity_absolutelyContinuous _ _
  have hac_vq : (volume : Measure (EuclideanSpace ℝ (Fin n))) ≪ Q_H :=
    absolutelyContinuous_withDensity_ofReal hq_meas.aemeasurable (Eventually.of_forall hq_pos)
  refine ⟨hac_fv.trans hac_vq, ?_⟩
  have h_meas_f : Measurable fun h ↦ ENNReal.ofReal (fadingDensity n ρ h) :=
    (measurable_multivariateGaussianPDFReal 0 (fadingCovMatrix n ρ)).ennreal_ofReal
  have hrn_f : (fadingMeasure n ρ).rnDeriv volume =ᵐ[volume]
      fun h ↦ ENNReal.ofReal (fadingDensity n ρ h) := by
    rw [fadingMeasure_eq_withDensity n hρ₀ hρ₁]
    exact Measure.rnDeriv_withDensity volume h_meas_f
  have hrn_q : Q_H.rnDeriv volume =ᵐ[volume] fun h ↦ ENNReal.ofReal (q_H h) :=
    Measure.rnDeriv_withDensity volume hq_meas.ennreal_ofReal
  filter_upwards [Measure.rnDeriv_eq_div hac_fv hac_qv, hac_qv.ae_le hrn_f,
    hac_qv.ae_le hrn_q] with h hdiv_h hf_h hq_h
  have hf_nonneg : 0 ≤ fadingDensity n ρ h :=
    multivariateGaussianPDFReal_nonneg 0 (fadingCovMatrix n ρ) h
  rw [fadingRNLikelihoodRatio_def, hdiv_h, hf_h, hq_h, ENNReal.toReal_div,
    ENNReal.toReal_ofReal hf_nonneg, ENNReal.toReal_ofReal (hq_pos h).le, fadingDensityRatio_def]

/-- **Lebesgue-density change-of-measure representation of the marginal output density**:
for $\rho \in [0, 1)$ and $Q_{H^n} = \mathrm{volume}.\mathrm{withDensity}(q_{H^n})$ with positive
measurable density $q_{H^n}$, $f_{Y^n}(y^n)$ equals both the $Q_{H^n}$-expectation and the
Lebesgue integral with `fadingDensityRatio ρ q_H`. -/
theorem marginalOutputDensity_eq_integral_fadingDensityRatio {n : ℕ}
    (P_Xn : Measure (EuclideanSpace ℝ (Fin n)))
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (σ_z : ℝ)
    {q_H : EuclideanSpace ℝ (Fin n) → ℝ} (hq_meas : Measurable q_H) (hq_pos : ∀ h, 0 < q_H h)
    [IsProbabilityMeasure (volume.withDensity (fun h ↦ ENNReal.ofReal (q_H h)))]
    (y : EuclideanSpace ℝ (Fin n)) :
    let Q_H := volume.withDensity (fun h ↦ ENNReal.ofReal (q_H h))
    marginalOutputDensity P_Xn ρ σ_z y =
      (∫ h, condOutputDensityGivenFading P_Xn σ_z h y * fadingDensityRatio ρ q_H h ∂Q_H) ∧
    marginalOutputDensity P_Xn ρ σ_z y =
      ∫ h, condOutputDensityGivenFading P_Xn σ_z h y *
        fadingDensityRatio ρ q_H h * q_H h ∂volume := by
  intro Q_H
  obtain ⟨hac, hrn_ae⟩ := fadingRNLikelihoodRatio_ae_eq_fadingDensityRatio hρ₀ hρ₁ hq_meas hq_pos
  have h1 : marginalOutputDensity P_Xn ρ σ_z y =
      ∫ h, condOutputDensityGivenFading P_Xn σ_z h y * fadingDensityRatio ρ q_H h ∂Q_H := by
    rw [marginalOutputDensity_eq_integral_fadingRNLikelihoodRatio P_Xn Q_H ρ σ_z hac y]
    exact integral_congr_ae (hrn_ae.mono fun h hh ↦ by dsimp only; rw [hh])
  refine ⟨h1, h1.trans ?_⟩
  dsimp [Q_H]
  rw [integral_withDensity_eq_integral_toReal_smul hq_meas.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hq_pos h).le, smul_eq_mul, mul_comm (q_H h)]

end ChangeOfMeasure

/-! ### 2. Theorem 2: Hölder lower bound on the information density (general fading & Gauss–Markov)
-/

section Theorem2HolderLowerBound

/-- General-fading real-valued Hölder lower bound on the information density from Theorem 2
(`\label{thm:lower_bound}`, Eq. 13 `\label{eq:holder_measure}`) with $s = \frac{r}{r - 1}$. -/
def holderInfoDensityLowerBoundOf {n : ℕ}
    (P_Xn P_Hn Q_H : Measure (EuclideanSpace ℝ (Fin n)))
    (σ_z r : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let s := r / (r - 1)
  Real.log (condOutputDensityGivenInputOf P_Hn σ_z x y) -
    ((r - 1) / r) * (InformationTheory.renyiDiv (ENNReal.ofReal r) P_Hn Q_H).toReal -
    (1 / s) * Real.log (∫ h, condOutputDensityGivenFading P_Xn σ_z h y ^ s ∂Q_H)

/-- Definitional unfolding of `holderInfoDensityLowerBoundOf`. -/
theorem holderInfoDensityLowerBoundOf_def {n : ℕ}
    (P_Xn P_Hn Q_H : Measure (EuclideanSpace ℝ (Fin n)))
    (σ_z r : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    holderInfoDensityLowerBoundOf P_Xn P_Hn Q_H σ_z r x y =
      let s := r / (r - 1)
      Real.log (condOutputDensityGivenInputOf P_Hn σ_z x y) -
        ((r - 1) / r) * (InformationTheory.renyiDiv (ENNReal.ofReal r) P_Hn Q_H).toReal -
        (1 / s) * Real.log (∫ h, condOutputDensityGivenFading P_Xn σ_z h y ^ s ∂Q_H) :=
  rfl

/-- Extended-real (`EReal`) general-fading Hölder lower bound from Theorem 2
(`\label{thm:lower_bound}`), faithfully assigning $-\infty$ when
$D_r(P_{H^n} \Vert Q_{H^n}) = \infty$. -/
def holderInfoDensityLowerBoundOfEReal {n : ℕ}
    (P_Xn P_Hn Q_H : Measure (EuclideanSpace ℝ (Fin n)))
    (σ_z r : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : EReal :=
  let s := r / (r - 1)
  ((Real.log (condOutputDensityGivenInputOf P_Hn σ_z x y) -
      (1 / s) * Real.log (∫ h, condOutputDensityGivenFading P_Xn σ_z h y ^ s ∂Q_H) : ℝ) : EReal) -
    (((r - 1) / r : ℝ) : EReal) * (InformationTheory.renyiDiv (ENNReal.ofReal r) P_Hn Q_H : EReal)

/-- Gauss–Markov specialization of the Hölder lower bound (`\label{eq:holder_measure}`). -/
def holderInfoDensityLowerBound {n : ℕ} (P_Xn Q_H : Measure (EuclideanSpace ℝ (Fin n)))
    (ρ σ_z r : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let s := r / (r - 1)
  Real.log (condOutputDensityGivenInput ρ σ_z x y) -
    ((r - 1) / r) *
      (InformationTheory.renyiDiv (ENNReal.ofReal r) (fadingMeasure n ρ) Q_H).toReal -
    (1 / s) * Real.log (∫ h, condOutputDensityGivenFading P_Xn σ_z h y ^ s ∂Q_H)

/-- Definitional unfolding of `holderInfoDensityLowerBound`. -/
theorem holderInfoDensityLowerBound_def {n : ℕ} (P_Xn Q_H : Measure (EuclideanSpace ℝ (Fin n)))
    (ρ σ_z r : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    holderInfoDensityLowerBound P_Xn Q_H ρ σ_z r x y =
      let s := r / (r - 1)
      Real.log (condOutputDensityGivenInput ρ σ_z x y) -
        ((r - 1) / r) *
          (InformationTheory.renyiDiv (ENNReal.ofReal r) (fadingMeasure n ρ) Q_H).toReal -
        (1 / s) * Real.log (∫ h, condOutputDensityGivenFading P_Xn σ_z h y ^ s ∂Q_H) :=
  rfl

/-- Agreement between `holderInfoDensityLowerBoundOf` at `fadingMeasure n ρ` and
`holderInfoDensityLowerBound`. -/
theorem holderInfoDensityLowerBoundOf_fadingMeasure {n : ℕ}
    (P_Xn Q_H : Measure (EuclideanSpace ℝ (Fin n)))
    {ρ σ_z : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hσ : σ_z ≠ 0) (r : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    holderInfoDensityLowerBoundOf P_Xn (fadingMeasure n ρ) Q_H σ_z r x y =
      holderInfoDensityLowerBound P_Xn Q_H ρ σ_z r x y := by
  rw [holderInfoDensityLowerBoundOf_def, holderInfoDensityLowerBound_def]
  dsimp only
  rw [condOutputDensityGivenInputOf_fadingMeasure hρ₀ hρ₁ hσ x y]

/-- For $r > 1$, $P_{H^n} \ll Q_{H^n}$, and $H_r(P_{H^n} \Vert Q_{H^n}) < \infty$, $L(h^n)^r$ is
integrable under $Q_{H^n}$ and its expectation equals `hellingerIntegral.toReal`. -/
theorem integrable_and_integral_fadingRNLikelihoodRatioOf_rpow {n : ℕ}
    (P_Hn Q_H : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P_Hn] {r : ℝ}
    (hr : 1 < r) (hac : P_Hn ≪ Q_H)
    (hfin : InformationTheory.hellingerIntegral r P_Hn Q_H ≠ ⊤) :
    Integrable (fun h ↦ fadingRNLikelihoodRatioOf P_Hn Q_H h ^ r) Q_H ∧
      ∫ h, fadingRNLikelihoodRatioOf P_Hn Q_H h ^ r ∂Q_H =
        (InformationTheory.hellingerIntegral r P_Hn Q_H).toReal := by
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hm : Measurable fun h ↦ fadingRNLikelihoodRatioOf P_Hn Q_H h ^ r :=
    (measurable_fadingRNLikelihoodRatioOf P_Hn Q_H).pow_const r
  have hnonneg : ∀ h, 0 ≤ fadingRNLikelihoodRatioOf P_Hn Q_H h ^ r :=
    fun h ↦ Real.rpow_nonneg (fadingRNLikelihoodRatioOf_nonneg P_Hn Q_H h) r
  have hlint : ∫⁻ h, ENNReal.ofReal (fadingRNLikelihoodRatioOf P_Hn Q_H h ^ r) ∂Q_H =
      InformationTheory.hellingerIntegral r P_Hn Q_H := by
    rw [InformationTheory.hellingerIntegral_of_one_lt_of_ac hr hac]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_ne_top P_Hn Q_H] with h hh
    rw [fadingRNLikelihoodRatioOf_def,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr₀.le, ENNReal.ofReal_toReal hh]
  have hint : Integrable (fun h ↦ fadingRNLikelihoodRatioOf P_Hn Q_H h ^ r) Q_H := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : ∫⁻ h, ‖fadingRNLikelihoodRatioOf P_Hn Q_H h ^ r‖ₑ ∂Q_H =
        InformationTheory.hellingerIntegral r P_Hn Q_H := by
      rw [← hlint]
      exact lintegral_congr fun h ↦ Real.eNorm_eq_ofReal (hnonneg h)
    rw [hnorm]
    exact hfin.lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnonneg) hm.aestronglyMeasurable,
    hlint]

/-- Under $r > 1$, $P_{H^n} \ll Q_{H^n}$, and $H_r(P_{H^n} \Vert Q_{H^n}) < \infty$,
$L \in L^r(Q_{H^n})$. -/
theorem memLp_fadingRNLikelihoodRatioOf {n : ℕ}
    (P_Hn Q_H : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P_Hn] {r : ℝ}
    (hr : 1 < r) (hac : P_Hn ≪ Q_H)
    (hfin : InformationTheory.hellingerIntegral r P_Hn Q_H ≠ ⊤) :
    MemLp (fadingRNLikelihoodRatioOf P_Hn Q_H) (ENNReal.ofReal r) Q_H := by
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hp₀ : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr₀).ne'
  rw [← integrable_norm_rpow_iff
    (measurable_fadingRNLikelihoodRatioOf P_Hn Q_H).aestronglyMeasurable
    hp₀ ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr₀.le]
  have heq : (fun h ↦ ‖fadingRNLikelihoodRatioOf P_Hn Q_H h‖ ^ r) =
      fun h ↦ fadingRNLikelihoodRatioOf P_Hn Q_H h ^ r :=
    funext fun h ↦ by rw [Real.norm_of_nonneg (fadingRNLikelihoodRatioOf_nonneg P_Hn Q_H h)]
  rw [heq]
  exact (integrable_and_integral_fadingRNLikelihoodRatioOf_rpow P_Hn Q_H hr hac hfin).1

/-- Strict positivity $\mathbb{E}_{Q_{H^n}}[L(H^n)^r] > 0$ for $r > 1$. -/
theorem integral_fadingRNLikelihoodRatioOf_rpow_pos {n : ℕ}
    (P_Hn Q_H : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P_Hn] [IsProbabilityMeasure Q_H] {r : ℝ}
    (hr : 1 < r) (hac : P_Hn ≪ Q_H)
    (hfin : InformationTheory.hellingerIntegral r P_Hn Q_H ≠ ⊤) :
    0 < ∫ h, fadingRNLikelihoodRatioOf P_Hn Q_H h ^ r ∂Q_H := by
  rw [(integrable_and_integral_fadingRNLikelihoodRatioOf_rpow P_Hn Q_H hr hac hfin).2]
  have h1 : (1 : ℝ≥0∞) ≤ InformationTheory.hellingerIntegral r P_Hn Q_H :=
    InformationTheory.one_le_hellingerIntegral hr
  exact ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le h1)) hfin

/-- **Rényi moment identity** (`\label{eq:renyi_term}`, Eq. 15) for general fading $P_{H^n}$:
$\mathbb{E}_{Q_{H^n}}[L(H^n)^r] = \exp((r - 1) D_r(P_{H^n} \Vert Q_{H^n}))$. -/
theorem integral_fadingRNLikelihoodRatioOf_rpow_eq_exp_renyiDiv {n : ℕ}
    (P_Hn Q_H : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P_Hn] [IsProbabilityMeasure Q_H] {r : ℝ}
    (hr : 1 < r) (hac : P_Hn ≪ Q_H)
    (hfin : InformationTheory.hellingerIntegral r P_Hn Q_H ≠ ⊤) :
    ∫ h, fadingRNLikelihoodRatioOf P_Hn Q_H h ^ r ∂Q_H =
      Real.exp ((r - 1) * (InformationTheory.renyiDiv (ENNReal.ofReal r) P_Hn Q_H).toReal) := by
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hα₀ : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr₀).ne'
  have hα₁ : ENNReal.ofReal r ≠ 1 := fun h ↦
    hr.ne' (by simpa [hr₀.le] using congrArg ENNReal.toReal h)
  have hexp := InformationTheory.exp_mul_renyiDiv
    (μ := P_Hn) (ν := Q_H) hα₀ hα₁ ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hr₀.le] at hexp
  have hr_sub_pos : 0 < r - 1 := sub_pos.mpr hr
  let D_r := InformationTheory.renyiDiv (ENNReal.ofReal r) P_Hn Q_H
  have hd_ne_top : D_r ≠ ⊤ := fun hd ↦ by
    rw [show InformationTheory.renyiDiv (ENNReal.ofReal r) P_Hn Q_H = ⊤ from hd,
      EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hr_sub_pos, EReal.exp_top] at hexp
    exact hfin hexp.symm
  have hd_coe : (D_r : EReal) = (D_r.toReal : EReal) :=
    (EReal.coe_ennreal_toReal hd_ne_top).symm
  change EReal.exp (((r - 1 : ℝ) : EReal) * (D_r : EReal)) = _ at hexp
  rw [hd_coe, ← EReal.coe_mul, EReal.exp_coe] at hexp
  rw [(integrable_and_integral_fadingRNLikelihoodRatioOf_rpow P_Hn Q_H hr hac hfin).2, ← hexp,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)]

/-- Gauss–Markov specialization of the Rényi moment identity (`\label{eq:renyi_term}`, Eq. 15). -/
theorem integral_fadingRNLikelihoodRatio_rpow_eq_exp_renyiDiv {n : ℕ}
    (Q_H : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q_H] (ρ : ℝ) {r : ℝ}
    (hr : 1 < r) (hac : fadingMeasure n ρ ≪ Q_H)
    (hfin : InformationTheory.hellingerIntegral r (fadingMeasure n ρ) Q_H ≠ ⊤) :
    ∫ h, fadingRNLikelihoodRatio ρ Q_H h ^ r ∂Q_H =
      Real.exp ((r - 1) *
        (InformationTheory.renyiDiv (ENNReal.ofReal r) (fadingMeasure n ρ) Q_H).toReal) :=
  integral_fadingRNLikelihoodRatioOf_rpow_eq_exp_renyiDiv (fadingMeasure n ρ) Q_H hr hac hfin

/-- Integrability of $h^n \mapsto f_{Y^n \mid H^n}(y^n \mid h^n)^s$ under $Q_{H^n}$ for $s > 0$. -/
theorem integrable_condOutputDensityGivenFading_rpow {n : ℕ}
    (P_Xn Q_H : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P_Xn] [IsProbabilityMeasure Q_H]
    (σ_z : ℝ) {s : ℝ} (hs : 0 < s) (y : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun h ↦ condOutputDensityGivenFading P_Xn σ_z h y ^ s) Q_H := by
  have hm : Measurable fun h ↦ condOutputDensityGivenFading P_Xn σ_z h y ^ s :=
    ((measurable_condOutputDensityGivenFading_uncurry P_Xn σ_z).comp
      (continuous_id.prodMk continuous_const).measurable).pow_const s
  refine Integrable.of_bound hm.aestronglyMeasurable (noiseGaussianPeak n σ_z ^ s)
    (Filter.Eventually.of_forall fun h ↦ ?_)
  have hnonneg := condOutputDensityGivenFading_nonneg P_Xn σ_z h y
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hnonneg s)]
  exact Real.rpow_le_rpow hnonneg (condOutputDensityGivenFading_le_peak P_Xn σ_z h y) hs.le

/-- For any $p \in [0, \infty]$, $h^n \mapsto f_{Y^n \mid H^n}(y^n \mid h^n) \in L^p(Q_{H^n})$. -/
theorem memLp_condOutputDensityGivenFading {n : ℕ}
    (P_Xn Q_H : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P_Xn] [IsProbabilityMeasure Q_H]
    (σ_z : ℝ) (p : ℝ≥0∞) (y : EuclideanSpace ℝ (Fin n)) :
    MemLp (fun h ↦ condOutputDensityGivenFading P_Xn σ_z h y) p Q_H := by
  have hm : Measurable fun h ↦ condOutputDensityGivenFading P_Xn σ_z h y :=
    (measurable_condOutputDensityGivenFading_uncurry P_Xn σ_z).comp
      (continuous_id.prodMk continuous_const).measurable
  refine MemLp.of_bound hm.aestronglyMeasurable (noiseGaussianPeak n σ_z)
    (Filter.Eventually.of_forall fun h ↦ ?_)
  rw [Real.norm_of_nonneg (condOutputDensityGivenFading_nonneg P_Xn σ_z h y)]
  exact condOutputDensityGivenFading_le_peak P_Xn σ_z h y

/-- Strict positivity $\mathbb{E}_{Q_{H^n}}[f_{Y^n \mid H^n}(y^n \mid H^n)^s] > 0$ for $s > 0$. -/
theorem integral_condOutputDensityGivenFading_rpow_pos {n : ℕ}
    (P_Xn Q_H : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P_Xn] [IsProbabilityMeasure Q_H]
    {σ_z : ℝ} (hσ : σ_z ≠ 0) {s : ℝ} (hs : 0 < s) (y : EuclideanSpace ℝ (Fin n)) :
    0 < ∫ h, condOutputDensityGivenFading P_Xn σ_z h y ^ s ∂Q_H := by
  rw [integral_pos_iff_support_of_nonneg
    (fun h ↦ Real.rpow_nonneg (condOutputDensityGivenFading_nonneg P_Xn σ_z h y) s)
    (integrable_condOutputDensityGivenFading_rpow P_Xn Q_H σ_z hs y)]
  have hsupp : Function.support (fun h ↦ condOutputDensityGivenFading P_Xn σ_z h y ^ s) =
      Set.univ := Set.eq_univ_of_forall fun h ↦
    (Real.rpow_pos_of_pos (condOutputDensityGivenFading_pos P_Xn hσ h y) s).ne'
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- **General-fading Hölder upper bound on the marginal output density**
(`\label{eq:holder_inequality}`, Eq. 14): for any fading probability measure $P_{H^n}$, reference
probability measure $Q_{H^n}$ with $P_{H^n} \ll Q_{H^n}$, $r > 1$, $s = \frac{r}{r - 1}$, and
finite $H_r(P_{H^n} \Vert Q_{H^n})$,
$f_{Y^n}(y^n) \le (\int L(h^n)^r\,\mathrm{d}Q_{H^n})^{1/r}
  (\int f_{Y^n \mid H^n}(y^n \mid h^n)^s\,\mathrm{d}Q_{H^n})^{1/s}$. -/
theorem marginalOutputDensityOf_le_holder {n : ℕ}
    (P_Xn P_Hn Q_H : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P_Xn] [IsProbabilityMeasure P_Hn] [IsProbabilityMeasure Q_H]
    (σ_z : ℝ) {r : ℝ} (hr : 1 < r) (hac : P_Hn ≪ Q_H)
    (hfin : InformationTheory.hellingerIntegral r P_Hn Q_H ≠ ⊤)
    (y : EuclideanSpace ℝ (Fin n)) :
    marginalOutputDensityOf P_Xn P_Hn σ_z y ≤
      (∫ h, fadingRNLikelihoodRatioOf P_Hn Q_H h ^ r ∂Q_H) ^ (1 / r) *
        (∫ h, condOutputDensityGivenFading P_Xn σ_z h y ^ (r / (r - 1)) ∂Q_H) ^
          (1 / (r / (r - 1))) := by
  have hpq : r.HolderConjugate (r / (r - 1)) := Real.HolderConjugate.conjExponent hr
  rw [marginalOutputDensityOf_eq_integral_fadingRNLikelihoodRatioOf P_Xn P_Hn Q_H σ_z hac y,
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)]
  exact MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Filter.Eventually.of_forall fun h ↦ fadingRNLikelihoodRatioOf_nonneg P_Hn Q_H h)
    (Filter.Eventually.of_forall fun h ↦ condOutputDensityGivenFading_nonneg P_Xn σ_z h y)
    (memLp_fadingRNLikelihoodRatioOf P_Hn Q_H hr hac hfin)
    (memLp_condOutputDensityGivenFading P_Xn Q_H σ_z (ENNReal.ofReal (r / (r - 1))) y)

/-- Gauss–Markov specialization of `marginalOutputDensityOf_le_holder`
(`\label{eq:holder_inequality}`, Eq. 14). -/
theorem marginalOutputDensity_le_holder {n : ℕ}
    (P_Xn Q_H : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P_Xn] [IsProbabilityMeasure Q_H]
    (ρ σ_z : ℝ) {r : ℝ} (hr : 1 < r) (hac : fadingMeasure n ρ ≪ Q_H)
    (hfin : InformationTheory.hellingerIntegral r (fadingMeasure n ρ) Q_H ≠ ⊤)
    (y : EuclideanSpace ℝ (Fin n)) :
    marginalOutputDensity P_Xn ρ σ_z y ≤
      (∫ h, fadingRNLikelihoodRatio ρ Q_H h ^ r ∂Q_H) ^ (1 / r) *
        (∫ h, condOutputDensityGivenFading P_Xn σ_z h y ^ (r / (r - 1)) ∂Q_H) ^
          (1 / (r / (r - 1))) :=
  marginalOutputDensityOf_le_holder P_Xn (fadingMeasure n ρ) Q_H σ_z hr hac hfin y

/-- **Theorem 2 (`\label{thm:lower_bound}`, General Correlated Fading, Real-Valued)**:
for any fading probability measure $P_{H^n}$, any $Q_{H^n} \in \mathcal{Q}$ ($P_{H^n} \ll Q_{H^n}$),
$r > 1$, finite $H_r(P_{H^n} \Vert Q_{H^n})$, and $\sigma_z \ne 0$,
$\imath(x^n; y^n) \ge \mathrm{holderInfoDensityLowerBoundOf}(P_{X^n}, P_{H^n}, Q_{H^n},
\sigma_z, r, x^n, y^n)$. -/
theorem infoDensityOf_ge_holderInfoDensityLowerBoundOf {n : ℕ}
    (P_Xn P_Hn Q_H : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P_Xn] [IsProbabilityMeasure P_Hn] [IsProbabilityMeasure Q_H]
    {σ_z r : ℝ} (hσ : σ_z ≠ 0) (hr : 1 < r) (hac : P_Hn ≪ Q_H)
    (hfin : InformationTheory.hellingerIntegral r P_Hn Q_H ≠ ⊤)
    (x y : EuclideanSpace ℝ (Fin n)) :
    holderInfoDensityLowerBoundOf P_Xn P_Hn Q_H σ_z r x y ≤
      infoDensityOf P_Xn P_Hn σ_z x y := by
  have hs_pos : 0 < r / (r - 1) := (Real.HolderConjugate.conjExponent hr).symm.pos
  have hIL_pos := integral_fadingRNLikelihoodRatioOf_rpow_pos P_Hn Q_H hr hac hfin
  have hIf_pos := integral_condOutputDensityGivenFading_rpow_pos P_Xn Q_H hσ hs_pos y
  have hden_pos := marginalOutputDensityOf_pos P_Xn P_Hn hσ y
  have hlog_le := Real.log_le_log hden_pos
    (marginalOutputDensityOf_le_holder P_Xn P_Hn Q_H σ_z hr hac hfin y)
  have hlog_rhs :
      Real.log ((∫ h, fadingRNLikelihoodRatioOf P_Hn Q_H h ^ r ∂Q_H) ^ (1 / r) *
        (∫ h, condOutputDensityGivenFading P_Xn σ_z h y ^ (r / (r - 1)) ∂Q_H) ^
          (1 / (r / (r - 1)))) =
      ((r - 1) / r) * (InformationTheory.renyiDiv (ENNReal.ofReal r) P_Hn Q_H).toReal +
      (1 / (r / (r - 1))) *
        Real.log (∫ h, condOutputDensityGivenFading P_Xn σ_z h y ^ (r / (r - 1)) ∂Q_H) := by
    rw [Real.log_mul (Real.rpow_pos_of_pos hIL_pos _).ne' (Real.rpow_pos_of_pos hIf_pos _).ne',
      Real.log_rpow hIL_pos, Real.log_rpow hIf_pos,
      integral_fadingRNLikelihoodRatioOf_rpow_eq_exp_renyiDiv P_Hn Q_H hr hac hfin, Real.log_exp]
    ring
  rw [hlog_rhs] at hlog_le
  rw [infoDensityOf_eq_sub_log P_Xn P_Hn hσ x y, holderInfoDensityLowerBoundOf_def]
  dsimp only
  linarith

/-- **Theorem 2 (`\label{thm:lower_bound}`, General Correlated Fading, Extended Real `EReal`)**:
holds for **every** $Q_{H^n} \in \mathcal{Q}$ ($P_{H^n} \ll Q_{H^n}$) and every $r > 1$ without
requiring $D_r(P_{H^n} \Vert Q_{H^n}) < \infty$. -/
theorem infoDensityOf_ge_holderInfoDensityLowerBoundOfEReal {n : ℕ}
    (P_Xn P_Hn Q_H : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P_Xn] [IsProbabilityMeasure P_Hn] [IsProbabilityMeasure Q_H]
    {σ_z r : ℝ} (hσ : σ_z ≠ 0) (hr : 1 < r) (hac : P_Hn ≪ Q_H)
    (x y : EuclideanSpace ℝ (Fin n)) :
    holderInfoDensityLowerBoundOfEReal P_Xn P_Hn Q_H σ_z r x y ≤
      (infoDensityOf P_Xn P_Hn σ_z x y : EReal) := by
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hcoef_pos : 0 < (r - 1) / r := div_pos (sub_pos.mpr hr) hr₀
  by_cases hD : InformationTheory.renyiDiv (ENNReal.ofReal r) P_Hn Q_H = ⊤
  · rw [holderInfoDensityLowerBoundOfEReal, hD, EReal.coe_ennreal_top,
      EReal.coe_mul_top_of_pos hcoef_pos]
    simp [EReal.sub_top]
  · have hα₀ : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr₀).ne'
    have hα₁ : ENNReal.ofReal r ≠ 1 := fun h ↦
      hr.ne' (by simpa [hr₀.le] using congrArg ENNReal.toReal h)
    have hexp := InformationTheory.exp_mul_renyiDiv
      (μ := P_Hn) (ν := Q_H) hα₀ hα₁ ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hr₀.le] at hexp
    have hfin : InformationTheory.hellingerIntegral r P_Hn Q_H ≠ ⊤ := by
      rw [← hexp, ← EReal.coe_ennreal_toReal hD, ← EReal.coe_mul, EReal.exp_coe]
      exact ENNReal.ofReal_ne_top
    have hreal := infoDensityOf_ge_holderInfoDensityLowerBoundOf P_Xn P_Hn Q_H hσ hr hac hfin x y
    rw [holderInfoDensityLowerBoundOfEReal, ← EReal.coe_ennreal_toReal hD, ← EReal.coe_mul,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    rw [holderInfoDensityLowerBoundOf_def] at hreal
    dsimp only at hreal ⊢
    linarith

/-- **Theorem 2 (`\label{thm:lower_bound}`, `\label{eq:holder_measure}`, Gauss–Markov
Specialization)**: for $P_{H^n} \ll Q_{H^n}$, $r > 1$, $H_r(P_{H^n} \Vert Q_{H^n}) < \infty$,
$\rho \in [0, 1]$, and $\sigma_z \ne 0$,
$\imath(x^n; y^n) \ge \mathrm{holderInfoDensityLowerBound}(P_{X^n}, Q_{H^n}, \rho, \sigma_z, r,
x^n, y^n)$. -/
theorem infoDensity_ge_holderInfoDensityLowerBound {n : ℕ}
    (P_Xn Q_H : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P_Xn] [IsProbabilityMeasure Q_H]
    {ρ σ_z r : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hσ : σ_z ≠ 0) (hr : 1 < r)
    (hac : fadingMeasure n ρ ≪ Q_H)
    (hfin : InformationTheory.hellingerIntegral r (fadingMeasure n ρ) Q_H ≠ ⊤)
    (x y : EuclideanSpace ℝ (Fin n)) :
    holderInfoDensityLowerBound P_Xn Q_H ρ σ_z r x y ≤ infoDensity P_Xn ρ σ_z x y := by
  rw [← holderInfoDensityLowerBoundOf_fadingMeasure P_Xn Q_H hρ₀ hρ₁ hσ r x y,
    ← infoDensityOf_fadingMeasure P_Xn hρ₀ hρ₁ hσ x y]
  exact infoDensityOf_ge_holderInfoDensityLowerBoundOf P_Xn (fadingMeasure n ρ) Q_H hσ hr hac
    hfin x y

/-- Joint measurability of $(x^n, y^n) \mapsto
\mathrm{holderInfoDensityLowerBound}(P_{X^n}, Q_{H^n}, \rho, \sigma_z, r, x^n, y^n)$. -/
@[fun_prop]
theorem measurable_holderInfoDensityLowerBound_uncurry {n : ℕ}
    (P_Xn Q_H : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P_Xn] [IsProbabilityMeasure Q_H]
    {ρ σ_z : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hσ : σ_z ≠ 0) (r : ℝ) :
    Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      holderInfoDensityLowerBound P_Xn Q_H ρ σ_z r p.1 p.2 := by
  set s := r / (r - 1)
  have hlog_num : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      Real.log (condOutputDensityGivenInput ρ σ_z p.1 p.2) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        Real.log (condOutputDensityGivenInput ρ σ_z p.1 p.2)) =
        fun p ↦ infoDensity P_Xn ρ σ_z p.1 p.2 +
          Real.log (marginalOutputDensity P_Xn ρ σ_z p.2) :=
      funext fun p ↦ by rw [infoDensity_eq_sub_log P_Xn hρ₀ hρ₁ hσ p.1 p.2, sub_add_cancel]
    rw [heq]
    exact (measurable_infoDensity_uncurry P_Xn ρ σ_z).add (Real.measurable_log.comp
      ((measurable_marginalOutputDensity P_Xn ρ σ_z).comp continuous_snd.measurable))
  have hint_s : Measurable fun y : EuclideanSpace ℝ (Fin n) ↦
      ∫ h, condOutputDensityGivenFading P_Xn σ_z h y ^ s ∂Q_H := by
    have hm : StronglyMeasurable fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        condOutputDensityGivenFading P_Xn σ_z q.2 q.1 ^ s :=
      (((measurable_condOutputDensityGivenFading_uncurry P_Xn σ_z).comp
        (continuous_snd.prodMk continuous_fst).measurable).pow_const s).stronglyMeasurable
    exact (hm.integral_prod_right' (ν := Q_H)).measurable
  have henv : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (1 / s) * Real.log (∫ h, condOutputDensityGivenFading P_Xn σ_z h p.2 ^ s ∂Q_H) :=
    measurable_const.mul (Real.measurable_log.comp (hint_s.comp continuous_snd.measurable))
  exact (hlog_num.sub measurable_const).sub henv

/-- **Remark 2 Operational Bridge to Threshold-Based VLSF Decoding (Fixed Message)**:
driving the threshold-based VLSF decoding rule by the Theorem 2 Hölder lower bound guarantees
error probability $\le (M - 1) e^{-\gamma} \le \epsilon$. -/
theorem vlsfSampleMeasure_holderInfoDensityLowerBound_stopping_error_prob_le
    (P_X : Measure ℝ) [IsProbabilityMeasure P_X]
    (Q_H : (k : ℕ) → Measure (EuclideanSpace ℝ (Fin k))) [∀ k, IsProbabilityMeasure (Q_H k)]
    {ρ σ_z r : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hσ : σ_z ≠ 0) (hr : 1 < r)
    (hac : ∀ k : ℕ, 0 < k → fadingMeasure k ρ ≪ Q_H k)
    (hfin : ∀ k : ℕ, 0 < k →
      InformationTheory.hellingerIntegral r (fadingMeasure k ρ) (Q_H k) ≠ ⊤)
    {M : ℕ} (hM : 0 < M) {ε γ : ℝ} (hε : 0 < ε) (hγ : Real.log (((M : ℝ) - 1) / ε) ≤ γ)
    (m : Fin M) :
    let score := fun k : ℕ ↦
      holderInfoDensityLowerBound (inputPrefixMeasure P_X k) (Q_H k) ρ σ_z r
    (vlsfSampleMeasure M P_X)
        {ω | vlsfScoreStoppingTime score γ (vlsfSampleCodebook ω)
            (vlsfSampleOutput ρ σ_z m ω) < ⊤ ∧
          vlsfScoreDecodedMessage score γ (vlsfSampleCodebook ω)
            (vlsfSampleOutput ρ σ_z m ω) ≠ some m} ≤
      ENNReal.ofReal (((M : ℝ) - 1) * Real.exp (-γ)) ∧
    ENNReal.ofReal (((M : ℝ) - 1) * Real.exp (-γ)) ≤ ENNReal.ofReal ε := by
  intro score
  exact vlsfSampleMeasure_score_stopping_error_prob_le P_X hρ₀ hρ₁ hσ hM hε hγ score
    (fun k ↦ measurable_holderInfoDensityLowerBound_uncurry
      (inputPrefixMeasure P_X k) (Q_H k) hρ₀ hρ₁ hσ r)
    (fun k x y hk ↦ infoDensity_ge_holderInfoDensityLowerBound
      (inputPrefixMeasure P_X k) (Q_H k) hρ₀ hρ₁ hσ hr (hac k hk) (hfin k hk) x y) m

/-- **Remark 2 Operational Bridge to Threshold-Based VLSF Decoding (Uniform Random Message $W$)**:
taking probability jointly over the uniform message $W$, random codebook, fading process, and
noise, driving VLSF decoding by the Theorem 2 Hölder lower bound guarantees
$\mathbb{P}[\tau < \infty \wedge \hat{W} \ne \mathrm{some}\, W] \le (M - 1) e^{-\gamma} \le
\epsilon$. -/
theorem vlsfJointMeasure_holderInfoDensityLowerBound_stopping_error_prob_le
    (P_X : Measure ℝ) [IsProbabilityMeasure P_X]
    (Q_H : (k : ℕ) → Measure (EuclideanSpace ℝ (Fin k))) [∀ k, IsProbabilityMeasure (Q_H k)]
    {ρ σ_z r : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hσ : σ_z ≠ 0) (hr : 1 < r)
    (hac : ∀ k : ℕ, 0 < k → fadingMeasure k ρ ≪ Q_H k)
    (hfin : ∀ k : ℕ, 0 < k →
      InformationTheory.hellingerIntegral r (fadingMeasure k ρ) (Q_H k) ≠ ⊤)
    {M : ℕ} (hM : 0 < M) {ε γ : ℝ} (hε : 0 < ε) (hγ : Real.log (((M : ℝ) - 1) / ε) ≤ γ) :
    let score := fun k : ℕ ↦
      holderInfoDensityLowerBound (inputPrefixMeasure P_X k) (Q_H k) ρ σ_z r
    (vlsfJointMeasure M P_X)
        {ω | vlsfScoreStoppingTime score γ (vlsfJointCodebook ω)
            (vlsfJointOutput ρ σ_z ω) < ⊤ ∧
          vlsfScoreDecodedMessage score γ (vlsfJointCodebook ω)
            (vlsfJointOutput ρ σ_z ω) ≠ some (vlsfJointMessage ω)} ≤
      ENNReal.ofReal (((M : ℝ) - 1) * Real.exp (-γ)) ∧
    ENNReal.ofReal (((M : ℝ) - 1) * Real.exp (-γ)) ≤ ENNReal.ofReal ε := by
  intro score
  exact vlsfJointMeasure_score_stopping_error_prob_le P_X hρ₀ hρ₁ hσ hM hε hγ score
    (fun k ↦ measurable_holderInfoDensityLowerBound_uncurry
      (inputPrefixMeasure P_X k) (Q_H k) hρ₀ hρ₁ hσ r)
    (fun k x y hk ↦ infoDensity_ge_holderInfoDensityLowerBound
      (inputPrefixMeasure P_X k) (Q_H k) hρ₀ hρ₁ hσ hr (hac k hk) (hfin k hk) x y)

end Theorem2HolderLowerBound

/-! ### 3. Theorem 3: KL upper bound on the information density and source erratum -/

section Theorem3KLUpperBound

/-- General-fading repaired Jensen upper bound $\varphi(x^n, y^n)$ for Theorem 3
(`\label{thm:lower_bound_numerator}`) with reverse KL divergence $D(Q_{H^n} \Vert P_{H^n})$. -/
def klInfoDensityUpperBoundOf {n : ℕ}
    (P_Xn P_Hn Q_H : Measure (EuclideanSpace ℝ (Fin n))) (σ_z : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.log (condOutputDensityGivenInputOf P_Hn σ_z x y) +
    (InformationTheory.klDiv Q_H P_Hn).toReal -
    ∫ h, Real.log (condOutputDensityGivenFading P_Xn σ_z h y) ∂Q_H

/-- Definitional unfolding of `klInfoDensityUpperBoundOf`. -/
theorem klInfoDensityUpperBoundOf_def {n : ℕ}
    (P_Xn P_Hn Q_H : Measure (EuclideanSpace ℝ (Fin n))) (σ_z : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    klInfoDensityUpperBoundOf P_Xn P_Hn Q_H σ_z x y =
      Real.log (condOutputDensityGivenInputOf P_Hn σ_z x y) +
        (InformationTheory.klDiv Q_H P_Hn).toReal -
        ∫ h, Real.log (condOutputDensityGivenFading P_Xn σ_z h y) ∂Q_H :=
  rfl

/-- Extended-real (`EReal`) general-fading repaired KL upper bound for Theorem 3, faithfully
assigning $+\infty$ when $D(Q_{H^n} \Vert P_{H^n}) = \infty$. -/
def klInfoDensityUpperBoundOfEReal {n : ℕ}
    (P_Xn P_Hn Q_H : Measure (EuclideanSpace ℝ (Fin n))) (σ_z : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((Real.log (condOutputDensityGivenInputOf P_Hn σ_z x y) -
      ∫ h, Real.log (condOutputDensityGivenFading P_Xn σ_z h y) ∂Q_H : ℝ) : EReal) +
    (InformationTheory.klDiv Q_H P_Hn : EReal)

/-- The printed upper-bound expression $\varphi_{\mathrm{paper}}(x^n, y^n)$ from Eq. (31)
(`\label{eq:def_upper_bound_psi}`) with forward KL divergence $D(P_{H^n} \Vert Q_{H^n})$. -/
def klInfoDensityUpperBoundPaper {n : ℕ} (P_Xn Q_H : Measure (EuclideanSpace ℝ (Fin n)))
    (ρ σ_z : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.log (condOutputDensityGivenInput ρ σ_z x y) +
    (InformationTheory.klDiv (fadingMeasure n ρ) Q_H).toReal -
    ∫ h, Real.log (condOutputDensityGivenFading P_Xn σ_z h y) ∂Q_H

/-- Definitional unfolding of `klInfoDensityUpperBoundPaper`. -/
theorem klInfoDensityUpperBoundPaper_def {n : ℕ} (P_Xn Q_H : Measure (EuclideanSpace ℝ (Fin n)))
    (ρ σ_z : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    klInfoDensityUpperBoundPaper P_Xn Q_H ρ σ_z x y =
      Real.log (condOutputDensityGivenInput ρ σ_z x y) +
        (InformationTheory.klDiv (fadingMeasure n ρ) Q_H).toReal -
        ∫ h, Real.log (condOutputDensityGivenFading P_Xn σ_z h y) ∂Q_H :=
  rfl

/-- Gauss–Markov specialization of the repaired Jensen upper bound $\varphi(x^n, y^n)$ for
Theorem 3 (`\label{thm:lower_bound_numerator}`) with $D(Q_{H^n} \Vert P_{H^n})$. -/
def klInfoDensityUpperBound {n : ℕ} (P_Xn Q_H : Measure (EuclideanSpace ℝ (Fin n)))
    (ρ σ_z : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.log (condOutputDensityGivenInput ρ σ_z x y) +
    (InformationTheory.klDiv Q_H (fadingMeasure n ρ)).toReal -
    ∫ h, Real.log (condOutputDensityGivenFading P_Xn σ_z h y) ∂Q_H

/-- Definitional unfolding of `klInfoDensityUpperBound`. -/
theorem klInfoDensityUpperBound_def {n : ℕ} (P_Xn Q_H : Measure (EuclideanSpace ℝ (Fin n)))
    (ρ σ_z : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    klInfoDensityUpperBound P_Xn Q_H ρ σ_z x y =
      Real.log (condOutputDensityGivenInput ρ σ_z x y) +
        (InformationTheory.klDiv Q_H (fadingMeasure n ρ)).toReal -
        ∫ h, Real.log (condOutputDensityGivenFading P_Xn σ_z h y) ∂Q_H :=
  rfl

/-- Agreement between `klInfoDensityUpperBoundOf` at `fadingMeasure n ρ` and
`klInfoDensityUpperBound`. -/
theorem klInfoDensityUpperBoundOf_fadingMeasure {n : ℕ}
    (P_Xn Q_H : Measure (EuclideanSpace ℝ (Fin n)))
    {ρ σ_z : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hσ : σ_z ≠ 0)
    (x y : EuclideanSpace ℝ (Fin n)) :
    klInfoDensityUpperBoundOf P_Xn (fadingMeasure n ρ) Q_H σ_z x y =
      klInfoDensityUpperBound P_Xn Q_H ρ σ_z x y := by
  rw [klInfoDensityUpperBoundOf_def, klInfoDensityUpperBound_def,
    condOutputDensityGivenInputOf_fadingMeasure hρ₀ hρ₁ hσ x y]

/-- Under $Q_{H^n} \ll P_{H^n}$ with $\sigma_z \ne 0$,
$f_{Y^n \mid H^n}(y^n \mid h^n) L(h^n)$ agrees $Q_{H^n}$-a.e. with
$\exp(\log f_{Y^n \mid H^n}(y^n \mid h^n) - \mathrm{llr}(Q_{H^n}, P_{H^n})(h^n))$. -/
theorem condOutputDensityGivenFading_mul_fadingRNLikelihoodRatioOf_ae_eq_exp {n : ℕ}
    (P_Xn P_Hn Q_H : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P_Xn] [IsProbabilityMeasure P_Hn] [IsProbabilityMeasure Q_H]
    {σ_z : ℝ} (hσ : σ_z ≠ 0) (hac₂ : Q_H ≪ P_Hn) (y : EuclideanSpace ℝ (Fin n)) :
    (fun h ↦ condOutputDensityGivenFading P_Xn σ_z h y * fadingRNLikelihoodRatioOf P_Hn Q_H h)
      =ᵐ[Q_H]
    fun h ↦ Real.exp (Real.log (condOutputDensityGivenFading P_Xn σ_z h y) -
      MeasureTheory.llr Q_H P_Hn h) := by
  have : P_Hn.HaveLebesgueDecomposition Q_H := Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
  have : Q_H.HaveLebesgueDecomposition P_Hn := Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
  have hmul : Q_H.rnDeriv P_Hn * P_Hn.rnDeriv Q_H =ᵐ[Q_H] 1 :=
    (Measure.rnDeriv_mul_rnDeriv hac₂).trans (Measure.rnDeriv_self Q_H)
  filter_upwards [hmul] with h hprod
  have htr : (P_Hn.rnDeriv Q_H h).toReal * (Q_H.rnDeriv P_Hn h).toReal = 1 := by
    rw [mul_comm, ← ENNReal.toReal_mul]
    change ((Q_H.rnDeriv P_Hn * P_Hn.rnDeriv Q_H) h).toReal = 1
    rw [hprod, Pi.one_apply, ENNReal.toReal_one]
  have hq_pos : 0 < (Q_H.rnDeriv P_Hn h).toReal :=
    lt_of_le_of_ne ENNReal.toReal_nonneg fun hzero ↦
      zero_ne_one (by rw [← hzero, mul_zero] at htr; exact htr)
  have hL_eq : fadingRNLikelihoodRatioOf P_Hn Q_H h = ((Q_H.rnDeriv P_Hn h).toReal)⁻¹ :=
    eq_inv_of_mul_eq_one_left htr
  rw [Real.exp_sub, Real.exp_log (condOutputDensityGivenFading_pos P_Xn hσ h y),
    MeasureTheory.llr_def, Real.exp_log hq_pos, div_eq_mul_inv, ← hL_eq]

/-- **General-fading Jensen lower bound on the log marginal output density** (Eq. 32 repaired):
for any fading probability measure $P_{H^n}$ and $Q_{H^n} \in \mathcal{Q}$ with
$D(Q_{H^n} \Vert P_{H^n}) < \infty$,
$\mathbb{E}_{Q_{H^n}}[\log f_{Y^n \mid H^n}(y^n \mid H^n)] - D(Q_{H^n} \Vert P_{H^n}) \le
\log f_{Y^n}(y^n)$. -/
theorem log_marginalOutputDensityOf_ge_expectation_sub_klDiv {n : ℕ}
    (P_Xn P_Hn Q_H : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P_Xn] [IsProbabilityMeasure P_Hn] [IsProbabilityMeasure Q_H]
    {σ_z : ℝ} (hσ : σ_z ≠ 0) (hac₁ : P_Hn ≪ Q_H)
    (hkl : InformationTheory.klDiv Q_H P_Hn ≠ ⊤) (y : EuclideanSpace ℝ (Fin n))
    (hlog : Integrable (fun h ↦ Real.log (condOutputDensityGivenFading P_Xn σ_z h y)) Q_H) :
    (∫ h, Real.log (condOutputDensityGivenFading P_Xn σ_z h y) ∂Q_H) -
        (InformationTheory.klDiv Q_H P_Hn).toReal ≤
      Real.log (marginalOutputDensityOf P_Xn P_Hn σ_z y) := by
  obtain ⟨hac₂, hllr_int⟩ := InformationTheory.klDiv_ne_top_iff.mp hkl
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun h ↦
    Real.log (condOutputDensityGivenFading P_Xn σ_z h y) - MeasureTheory.llr Q_H P_Hn h
  have hg_int : Integrable g Q_H := hlog.sub hllr_int
  have hexp_ae :=
    condOutputDensityGivenFading_mul_fadingRNLikelihoodRatioOf_ae_eq_exp P_Xn P_Hn Q_H hσ hac₂ y
  have hexp_int : Integrable (Real.exp ∘ g) Q_H :=
    (integrable_congr hexp_ae).mp
      (integrable_condOutputDensityGivenFading_mul_fadingRNLikelihoodRatioOf P_Xn P_Hn Q_H σ_z
        hac₁ y)
  have hjensen : Real.exp (∫ h, g h ∂Q_H) ≤ ∫ h, Real.exp (g h) ∂Q_H :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hg_int hexp_int
  have hint_exp : ∫ h, Real.exp (g h) ∂Q_H = marginalOutputDensityOf P_Xn P_Hn σ_z y := by
    rw [marginalOutputDensityOf_eq_integral_fadingRNLikelihoodRatioOf P_Xn P_Hn Q_H σ_z hac₁ y]
    exact integral_congr_ae hexp_ae.symm
  rw [hint_exp] at hjensen
  have hlog_le := Real.log_le_log (Real.exp_pos _) hjensen
  rw [Real.log_exp, integral_sub hlog hllr_int,
    ← InformationTheory.toReal_klDiv_of_measure_eq hac₂ (by simp)] at hlog_le
  exact hlog_le

/-- **Theorem 3 (`\label{thm:lower_bound_numerator}`, General Correlated Fading, Real-Valued)**:
for any fading probability measure $P_{H^n}$, $Q_{H^n} \in \mathcal{Q}$ ($P_{H^n} \ll Q_{H^n}$)
with $D(Q_{H^n} \Vert P_{H^n}) < \infty$, and $\sigma_z \ne 0$,
$\imath(x^n; y^n) \le \mathrm{klInfoDensityUpperBoundOf}(P_{X^n}, P_{H^n}, Q_{H^n}, \sigma_z,
x^n, y^n)$. -/
theorem infoDensityOf_le_klInfoDensityUpperBoundOf {n : ℕ}
    (P_Xn P_Hn Q_H : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P_Xn] [IsProbabilityMeasure P_Hn] [IsProbabilityMeasure Q_H]
    {σ_z : ℝ} (hσ : σ_z ≠ 0) (hac₁ : P_Hn ≪ Q_H)
    (hkl : InformationTheory.klDiv Q_H P_Hn ≠ ⊤) (x y : EuclideanSpace ℝ (Fin n))
    (hlog : Integrable (fun h ↦ Real.log (condOutputDensityGivenFading P_Xn σ_z h y)) Q_H) :
    infoDensityOf P_Xn P_Hn σ_z x y ≤ klInfoDensityUpperBoundOf P_Xn P_Hn Q_H σ_z x y := by
  have hjensen :=
    log_marginalOutputDensityOf_ge_expectation_sub_klDiv P_Xn P_Hn Q_H hσ hac₁ hkl y hlog
  rw [infoDensityOf_eq_sub_log P_Xn P_Hn hσ x y, klInfoDensityUpperBoundOf_def]
  linarith

/-- **Theorem 3 (`\label{thm:lower_bound_numerator}`, General Correlated Fading, Extended Real
`EReal`)**: holds for **every** $Q_{H^n} \in \mathcal{Q}$ ($P_{H^n} \ll Q_{H^n}$) without
requiring $D(Q_{H^n} \Vert P_{H^n}) < \infty$ or $Q_{H^n} \ll P_{H^n}$. -/
theorem infoDensityOf_le_klInfoDensityUpperBoundOfEReal {n : ℕ}
    (P_Xn P_Hn Q_H : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P_Xn] [IsProbabilityMeasure P_Hn] [IsProbabilityMeasure Q_H]
    {σ_z : ℝ} (hσ : σ_z ≠ 0) (hac₁ : P_Hn ≪ Q_H) (x y : EuclideanSpace ℝ (Fin n))
    (hlog : Integrable (fun h ↦ Real.log (condOutputDensityGivenFading P_Xn σ_z h y)) Q_H) :
    (infoDensityOf P_Xn P_Hn σ_z x y : EReal) ≤
      klInfoDensityUpperBoundOfEReal P_Xn P_Hn Q_H σ_z x y := by
  by_cases hkl : InformationTheory.klDiv Q_H P_Hn = ⊤
  · rw [klInfoDensityUpperBoundOfEReal, hkl, EReal.coe_ennreal_top, EReal.coe_add_top]
    exact le_top
  · have hreal := infoDensityOf_le_klInfoDensityUpperBoundOf P_Xn P_Hn Q_H hσ hac₁ hkl x y hlog
    rw [klInfoDensityUpperBoundOfEReal, ← EReal.coe_ennreal_toReal hkl, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    rw [klInfoDensityUpperBoundOf_def] at hreal
    linarith

/-- Gauss–Markov specialization of the Jensen lower bound on $\log f_{Y^n}(y^n)$. -/
theorem log_marginalOutputDensity_ge_expectation_sub_klDiv {n : ℕ}
    (P_Xn Q_H : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P_Xn] [IsProbabilityMeasure Q_H] (ρ : ℝ) {σ_z : ℝ} (hσ : σ_z ≠ 0)
    (hac₁ : fadingMeasure n ρ ≪ Q_H)
    (hkl : InformationTheory.klDiv Q_H (fadingMeasure n ρ) ≠ ⊤) (y : EuclideanSpace ℝ (Fin n))
    (hlog : Integrable (fun h ↦ Real.log (condOutputDensityGivenFading P_Xn σ_z h y)) Q_H) :
    (∫ h, Real.log (condOutputDensityGivenFading P_Xn σ_z h y) ∂Q_H) -
        (InformationTheory.klDiv Q_H (fadingMeasure n ρ)).toReal ≤
      Real.log (marginalOutputDensity P_Xn ρ σ_z y) :=
  log_marginalOutputDensityOf_ge_expectation_sub_klDiv P_Xn (fadingMeasure n ρ) Q_H hσ hac₁ hkl y
    hlog

/-- **Theorem 3 (`\label{thm:lower_bound_numerator}`, Gauss–Markov Specialization)**:
$\imath(x^n; y^n) \le \mathrm{klInfoDensityUpperBound}(P_{X^n}, Q_{H^n}, \rho, \sigma_z,
x^n, y^n)$. -/
theorem infoDensity_le_klInfoDensityUpperBound {n : ℕ}
    (P_Xn Q_H : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P_Xn] [IsProbabilityMeasure Q_H]
    {ρ σ_z : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hσ : σ_z ≠ 0)
    (hac₁ : fadingMeasure n ρ ≪ Q_H)
    (hkl : InformationTheory.klDiv Q_H (fadingMeasure n ρ) ≠ ⊤) (x y : EuclideanSpace ℝ (Fin n))
    (hlog : Integrable (fun h ↦ Real.log (condOutputDensityGivenFading P_Xn σ_z h y)) Q_H) :
    infoDensity P_Xn ρ σ_z x y ≤ klInfoDensityUpperBound P_Xn Q_H ρ σ_z x y := by
  rw [← infoDensityOf_fadingMeasure P_Xn hρ₀ hρ₁ hσ x y,
    ← klInfoDensityUpperBoundOf_fadingMeasure P_Xn Q_H hρ₀ hρ₁ hσ x y]
  exact infoDensityOf_le_klInfoDensityUpperBoundOf P_Xn (fadingMeasure n ρ) Q_H hσ hac₁ hkl x y
    hlog

/-- Sufficient condition for the paper's printed formula `klInfoDensityUpperBoundPaper`:
whenever $D(Q_{H^n} \Vert P_{H^n}) \le D(P_{H^n} \Vert Q_{H^n}) < \infty$. -/
theorem infoDensity_le_klInfoDensityUpperBoundPaper_of_klDiv_le {n : ℕ}
    (P_Xn Q_H : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P_Xn] [IsProbabilityMeasure Q_H]
    {ρ σ_z : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hσ : σ_z ≠ 0)
    (hac₁ : fadingMeasure n ρ ≪ Q_H)
    (hkl_le : InformationTheory.klDiv Q_H (fadingMeasure n ρ) ≤
      InformationTheory.klDiv (fadingMeasure n ρ) Q_H)
    (hkl_fin : InformationTheory.klDiv (fadingMeasure n ρ) Q_H ≠ ⊤) (x y : EuclideanSpace ℝ (Fin n))
    (hlog : Integrable (fun h ↦ Real.log (condOutputDensityGivenFading P_Xn σ_z h y)) Q_H) :
    infoDensity P_Xn ρ σ_z x y ≤ klInfoDensityUpperBoundPaper P_Xn Q_H ρ σ_z x y := by
  have hkl_rev_fin : InformationTheory.klDiv Q_H (fadingMeasure n ρ) ≠ ⊤ :=
    (hkl_le.trans_lt hkl_fin.lt_top).ne
  have hrep := infoDensity_le_klInfoDensityUpperBound P_Xn Q_H hρ₀ hρ₁ hσ hac₁
    hkl_rev_fin x y hlog
  have htr_le : (InformationTheory.klDiv Q_H (fadingMeasure n ρ)).toReal ≤
      (InformationTheory.klDiv (fadingMeasure n ρ) Q_H).toReal := ENNReal.toReal_mono hkl_fin hkl_le
  rw [klInfoDensityUpperBound_def] at hrep
  rw [klInfoDensityUpperBoundPaper_def]
  linarith

/-! ### 4. Erratum counterexample for the printed KL direction in Theorem 3 -/

/-- Input point $x_0 = 1 \in \mathbb{R}^1$ for the Theorem 3 counterexample. -/
def erratumInputVec : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

/-- Reference fading mean $\mu_h = 6 \in \mathbb{R}^1$ (and output $y_0 = \mu_h$). -/
def erratumFadingMean : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (6 : ℝ)

/-- Reference fading covariance matrix $S_h = 4 I_1$. -/
def erratumFadingCov : Matrix (Fin 1) (Fin 1) ℝ := (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)

/-- Reference Gaussian fading measure $Q_{H^1} = \mathcal{N}(6, 4)$ on $\mathbb{R}^1$. -/
def erratumRefFadingMeasure : Measure (EuclideanSpace ℝ (Fin 1)) :=
  multivariateGaussian erratumFadingMean erratumFadingCov

private lemma posDef_erratumFadingCov : erratumFadingCov.PosDef :=
  Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 4)

private lemma det_erratumFadingCov : erratumFadingCov.det = 4 := by simp [erratumFadingCov]

private lemma inv_erratumFadingCov :
    erratumFadingCov⁻¹ = (4⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i; fin_cases j; simp [erratumFadingCov]

private lemma diagMulVec_erratumInputVec (h : EuclideanSpace ℝ (Fin 1)) :
    diagMulVec erratumInputVec h = h := by
  ext i; fin_cases i; simp [erratumInputVec]

private lemma condOutputCovMatrix_erratum :
    condOutputCovMatrix 0 1 erratumInputVec = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; fin_cases i; fin_cases j
  simp [condOutputCovMatrix, erratumInputVec, fadingCovMatrix_zero]; norm_num

private lemma inner_smul_one_fin_one (c : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    ⟪v, (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin v⟫ = c * v 0 ^ 2 := by
  rw [PiLp.inner_apply, Fintype.sum_unique]
  change (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).mulVec v.ofLp 0 * v 0 = c * v 0 ^ 2
  simp [Matrix.mulVec, dotProduct]; ring

private lemma inner_one_fin_one (v : EuclideanSpace ℝ (Fin 1)) :
    ⟪v, (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin v⟫ = v 0 ^ 2 := by
  simpa using inner_smul_one_fin_one 1 v

private lemma log_condOutputDensityGivenInput_erratum :
    Real.log (condOutputDensityGivenInput 0 1 erratumInputVec erratumFadingMean) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi) - 2⁻¹ * Real.log 2 - 9 := by
  let S₂ : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hdet : S₂.det = 2 := by simp [S₂]
  have hinv : S₂⁻¹ = (2⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i; fin_cases j; simp [S₂]
  have hquad : ⟪erratumFadingMean - 0, S₂⁻¹.toEuclideanLin (erratumFadingMean - 0)⟫ = 18 := by
    rw [hinv, sub_zero, inner_smul_one_fin_one]; simp [erratumFadingMean]; norm_num
  have hdef := congrFun (multivariateGaussianPDFReal_def 0 S₂) erratumFadingMean
  rw [condOutputDensityGivenInput_def, condOutputCovMatrix_erratum]
  change Real.log (multivariateGaussianPDFReal 0 S₂ erratumFadingMean) = _
  rw [hdef, hdet, hquad, Fintype.card_fin]
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [Real.log_mul (mul_pos (Real.rpow_pos_of_pos hpi _)
      (Real.rpow_pos_of_pos zero_lt_two _)).ne' (Real.exp_pos _).ne',
    Real.log_mul (Real.rpow_pos_of_pos hpi _).ne' (Real.rpow_pos_of_pos zero_lt_two _).ne',
    Real.log_rpow hpi, Real.log_rpow zero_lt_two, Real.log_exp]; ring

private lemma log_condOutputDensityGivenFading_erratum (h : EuclideanSpace ℝ (Fin 1)) :
    Real.log (condOutputDensityGivenFading (Measure.dirac erratumInputVec) 1 h erratumFadingMean) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi) - 2⁻¹ * ⟪h - erratumFadingMean,
        (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (h - erratumFadingMean)⟫ := by
  rw [condOutputDensityGivenFading_def, integral_dirac, condOutputDensityGivenInputFading_def,
    diagMulVec_erratumInputVec, one_pow, one_smul]
  have hdef := congrFun
    (multivariateGaussianPDFReal_def h (1 : Matrix (Fin 1) (Fin 1) ℝ)) erratumFadingMean
  rw [hdef, Matrix.det_one, inv_one, Real.one_rpow, mul_one, Fintype.card_fin]
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [Real.log_mul (Real.rpow_pos_of_pos hpi _).ne' (Real.exp_pos _).ne',
    Real.log_rpow hpi, Real.log_exp]
  have hsym : ⟪erratumFadingMean - h,
      (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (erratumFadingMean - h)⟫ =
      ⟪h - erratumFadingMean,
        (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (h - erratumFadingMean)⟫ := by
    rw [inner_one_fin_one, inner_one_fin_one]; simp only [PiLp.sub_apply]; ring
  rw [hsym]; ring

private lemma integral_log_condOutputDensityGivenFading_erratum :
    ∫ h, Real.log (condOutputDensityGivenFading (Measure.dirac erratumInputVec) 1 h
      erratumFadingMean) ∂erratumRefFadingMeasure = -(1 / 2 : ℝ) * Real.log (2 * Real.pi) - 2 := by
  have : IsProbabilityMeasure erratumRefFadingMeasure := by
    dsimp [erratumRefFadingMeasure]; infer_instance
  have hmem : MemLp id 2 erratumRefFadingMeasure := by
    dsimp [erratumRefFadingMeasure]; exact IsGaussian.memLp_two_id
  have hquad_int :=
    InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two hmem 1 erratumFadingMean
  have hquad_val : ∫ h, ⟪h - erratumFadingMean,
      (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (h - erratumFadingMean)⟫
      ∂erratumRefFadingMeasure = 4 := by
    rw [InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add hmem
      Matrix.isHermitian_one erratumFadingMean]
    dsimp [erratumRefFadingMeasure]
    rw [integral_id_multivariateGaussian,
      covMatrix_multivariateGaussian erratumFadingMean posDef_erratumFadingCov.posSemidef,
      Matrix.one_mul, sub_self, map_zero, inner_zero_right, add_zero]
    simp [erratumFadingCov, Matrix.trace]
  simp_rw [log_condOutputDensityGivenFading_erratum]
  rw [integral_sub (integrable_const _) (hquad_int.const_mul 2⁻¹),
    integral_const, probReal_univ, one_smul, integral_const_mul, hquad_val]; ring

private lemma toReal_klDiv_fading_erratumRef :
    (InformationTheory.klDiv (fadingMeasure 1 0) erratumRefFadingMeasure).toReal =
      Real.log 2 + 33 / 8 := by
  rw [fadingMeasure_def, fadingCovMatrix_zero, erratumRefFadingMeasure,
    InformationTheory.toReal_klDiv_multivariateGaussian 0 erratumFadingMean
      Matrix.PosDef.one posDef_erratumFadingCov,
    det_erratumFadingCov, Matrix.det_one, div_one, Fintype.card_fin, Nat.cast_one,
    inv_erratumFadingCov, Matrix.mul_one, sub_zero, inner_smul_one_fin_one]
  have htr : ((4⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).trace = 1 / 4 := by simp [Matrix.trace]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow, Nat.cast_ofNat]
  rw [htr, hlog4]; simp [erratumFadingMean]; ring

private lemma toReal_klDiv_erratumRef_fading :
    (InformationTheory.klDiv erratumRefFadingMeasure (fadingMeasure 1 0)).toReal =
      39 / 2 - Real.log 2 := by
  rw [fadingMeasure_def, fadingCovMatrix_zero, erratumRefFadingMeasure,
    InformationTheory.toReal_klDiv_multivariateGaussian erratumFadingMean 0
      posDef_erratumFadingCov Matrix.PosDef.one,
    det_erratumFadingCov, Matrix.det_one, Fintype.card_fin, Nat.cast_one,
    inv_one, Matrix.one_mul, zero_sub, inner_one_fin_one]
  have htr : erratumFadingCov.trace = 4 := by simp [erratumFadingCov, Matrix.trace]
  have hlog14 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    have : (1 / 4 : ℝ) = (2 ^ (2 : ℕ))⁻¹ := by norm_num
    rw [this, Real.log_inv, Real.log_pow, Nat.cast_ofNat]; ring
  rw [htr, hlog14]; simp [erratumFadingMean]; ring

private lemma infoDensity_erratum_eq_zero :
    infoDensity (Measure.dirac erratumInputVec) 0 1 erratumInputVec erratumFadingMean = 0 := by
  let m_post : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (3 : ℝ)
  let S_post : Matrix (Fin 1) (Fin 1) ℝ := (2⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let Q_post : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian m_post S_post
  have hS_post : S_post.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2⁻¹)
  have hS_post_det : S_post.det = 2⁻¹ := by simp [S_post]
  have hS_post_inv : S_post⁻¹ = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i; fin_cases j; simp [S_post]
  have : IsProbabilityMeasure Q_post := by dsimp [Q_post]; infer_instance
  have hac₁ : fadingMeasure 1 0 ≪ Q_post := by
    rw [fadingMeasure_def, fadingCovMatrix_zero]
    exact InformationTheory.multivariateGaussian_absolutelyContinuous_multivariateGaussian
      0 m_post Matrix.PosDef.one hS_post
  have hac₂ : Q_post ≪ fadingMeasure 1 0 := by
    rw [fadingMeasure_def, fadingCovMatrix_zero]
    exact InformationTheory.multivariateGaussian_absolutelyContinuous_multivariateGaussian
      m_post 0 hS_post Matrix.PosDef.one
  have hexp_ae := condOutputDensityGivenFading_mul_fadingRNLikelihoodRatioOf_ae_eq_exp
    (Measure.dirac erratumInputVec) (fadingMeasure 1 0) Q_post one_ne_zero hac₂ erratumFadingMean
  have hllr_ae : MeasureTheory.llr Q_post (fadingMeasure 1 0) =ᵐ[Q_post]
      fun h ↦ 2⁻¹ * (Real.log ((1 : Matrix (Fin 1) (Fin 1) ℝ).det / S_post.det) -
        ⟪h - m_post, S_post⁻¹.toEuclideanLin (h - m_post)⟫ +
        ⟪h - 0, (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.toEuclideanLin (h - 0)⟫) := by
    rw [fadingMeasure_def, fadingCovMatrix_zero]
    exact InformationTheory.llr_multivariateGaussian_ae m_post 0 hS_post Matrix.PosDef.one
  have hconst_ae : (fun h ↦ condOutputDensityGivenFading (Measure.dirac erratumInputVec) 1 h
      erratumFadingMean * fadingRNLikelihoodRatio 0 Q_post h) =ᵐ[Q_post]
      fun _ ↦ condOutputDensityGivenInput 0 1 erratumInputVec erratumFadingMean := by
    filter_upwards [hexp_ae, hllr_ae] with h h₁ h₂
    have hdiv2 : (1 : ℝ) / 2⁻¹ = 2 := by norm_num
    rw [fadingRNLikelihoodRatio, h₁, h₂, log_condOutputDensityGivenFading_erratum, Matrix.det_one,
      hS_post_det, hdiv2, hS_post_inv, inv_one, sub_zero, inner_one_fin_one,
      inner_smul_one_fin_one, inner_one_fin_one]
    have hlin : -(1 / 2 : ℝ) * Real.log (2 * Real.pi) - 2⁻¹ * (h - erratumFadingMean) 0 ^ 2 -
        2⁻¹ * (Real.log 2 - 2 * (h - m_post) 0 ^ 2 + h 0 ^ 2) =
        Real.log (condOutputDensityGivenInput 0 1 erratumInputVec erratumFadingMean) := by
      rw [log_condOutputDensityGivenInput_erratum]; simp [erratumFadingMean, m_post]; ring
    rw [hlin, Real.exp_log (condOutputDensityGivenInput_pos le_rfl zero_le_one one_ne_zero
      erratumInputVec erratumFadingMean)]
  have hmarg : marginalOutputDensity (Measure.dirac erratumInputVec) 0 1 erratumFadingMean =
      condOutputDensityGivenInput 0 1 erratumInputVec erratumFadingMean := by
    rw [marginalOutputDensity_eq_integral_fadingRNLikelihoodRatio
      (Measure.dirac erratumInputVec) Q_post 0 1 hac₁ erratumFadingMean,
      integral_congr_ae hconst_ae, integral_const, probReal_univ, one_smul]
  rw [infoDensity_eq_sub_log (Measure.dirac erratumInputVec) le_rfl zero_le_one one_ne_zero
    erratumInputVec erratumFadingMean, hmarg, sub_self]

/-- **Erratum Counterexample for the Printed KL Direction in Theorem 3
(`\label{thm:lower_bound_numerator}`)**: at $n = 1$, $\rho = 0$, $\sigma_z = 1$, $x_0 = 1$,
$P_{X^1} = \delta_{x_0}$, $Q_{H^1} = \mathcal{N}(6, 4)$, and $y_0 = 6$:
1. $P_{H^1} \ll Q_{H^1}$ and $Q_{H^1} \ll P_{H^1}$ (so $Q_{H^1} \in \mathcal{Q}$),
2. $\imath(x_0; y_0) = 0$,
3. `klInfoDensityUpperBoundPaper` is $\frac{1}{2} \log 2 - \frac{23}{8} < 0 = \imath(x_0; y_0)$,
4. `klInfoDensityUpperBound` is $\frac{25}{2} - \frac{3}{2} \log 2 > 0 = \imath(x_0; y_0)$. -/
theorem klInfoDensityUpperBoundPaper_lt_infoDensity_counterexample :
    let P_X1 := Measure.dirac erratumInputVec
    let Q_H := erratumRefFadingMeasure
    let x₀ := erratumInputVec
    let y₀ := erratumFadingMean
    (fadingMeasure 1 0 ≪ Q_H ∧ Q_H ≪ fadingMeasure 1 0) ∧
      infoDensity P_X1 0 1 x₀ y₀ = 0 ∧
      klInfoDensityUpperBoundPaper P_X1 Q_H 0 1 x₀ y₀ = 2⁻¹ * Real.log 2 - 23 / 8 ∧
      klInfoDensityUpperBoundPaper P_X1 Q_H 0 1 x₀ y₀ < infoDensity P_X1 0 1 x₀ y₀ ∧
      klInfoDensityUpperBound P_X1 Q_H 0 1 x₀ y₀ = 25 / 2 - (3 / 2) * Real.log 2 ∧
      infoDensity P_X1 0 1 x₀ y₀ < klInfoDensityUpperBound P_X1 Q_H 0 1 x₀ y₀ := by
  intro P_X1 Q_H x₀ y₀
  have hac₁ : fadingMeasure 1 0 ≪ Q_H := by
    rw [fadingMeasure_def, fadingCovMatrix_zero]
    exact InformationTheory.multivariateGaussian_absolutelyContinuous_multivariateGaussian
      0 erratumFadingMean Matrix.PosDef.one posDef_erratumFadingCov
  have hac₂ : Q_H ≪ fadingMeasure 1 0 := by
    rw [fadingMeasure_def, fadingCovMatrix_zero]
    exact InformationTheory.multivariateGaussian_absolutelyContinuous_multivariateGaussian
      erratumFadingMean 0 posDef_erratumFadingCov Matrix.PosDef.one
  have hpaper : klInfoDensityUpperBoundPaper P_X1 Q_H 0 1 x₀ y₀ =
      2⁻¹ * Real.log 2 - 23 / 8 := by
    rw [klInfoDensityUpperBoundPaper_def, log_condOutputDensityGivenInput_erratum,
      toReal_klDiv_fading_erratumRef, integral_log_condOutputDensityGivenFading_erratum]; ring
  have hrepaired : klInfoDensityUpperBound P_X1 Q_H 0 1 x₀ y₀ =
      25 / 2 - (3 / 2) * Real.log 2 := by
    rw [klInfoDensityUpperBound_def, log_condOutputDensityGivenInput_erratum,
      toReal_klDiv_erratumRef_fading, integral_log_condOutputDensityGivenFading_erratum]; ring
  have hlog2_lt : Real.log 2 < 1 := by
    rw [← Real.exp_lt_exp, Real.exp_log zero_lt_two]
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  refine ⟨⟨hac₁, hac₂⟩, infoDensity_erratum_eq_zero, hpaper, ?_, hrepaired, ?_⟩
  · rw [hpaper, infoDensity_erratum_eq_zero]; linarith
  · rw [hrepaired, infoDensity_erratum_eq_zero]; linarith

end Theorem3KLUpperBound

end Papers.arxiv_2604_16062
