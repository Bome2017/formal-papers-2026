module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Geng, Wenyi Zhang, "Sensing with Random
   Signals: The Role of Time Sharing", arXiv:2605.31353 (v1), https://arxiv.org/abs/2605.31353v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.KernelMutualInformation
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# BPSK-AWGN, Rayleigh, SIMO-BPSK, and Normalized Curvature Definitions (§IV, App. C–F)

Canonical definitions and basic unfolding/evaluation API for the continuous BPSK-AWGN, scalar
Rayleigh-fading, i.i.d. SIMO-BPSK, and normalized geometric curvature analysis of
`arXiv:2605.31353v1` (*Sensing with Random Signals: The Role of Time Sharing*):

- **BPSK-AWGN mutual-information kernel & curvature (§IV-A, App. D)**: clamped binary prior
  `bpskInputPMF`, BPSK-AWGN joint measure `bpskJointLaw`, mutual informations `bpskAWGNNats` and
  `bpskAWGNMI`, kernel curvature ratio `bpskCurvatureRatio`, tilted SNR density `tiltedSNRDensity`,
  and tilted mean `tiltedKappaMean`.
- **Scalar Rayleigh-BPSK & i.i.d. SIMO-BPSK channels (§IV-A–B, App. C)**: effective SNR
  `rayleighAvgSNR`, BPSK sign `bpskSign`, circularly symmetric scalar complex Gaussian
  `complexCSCG`, physical link laws `scalarComplexLinkLaw` and `simoComplexLinkLaw`, mutual
  informations `rayleighCommMI` and `simoCommMI` (defined directly on the canonical
  `InformationTheory.kernelCondMutualInfoRV` carrier), `rayleighSensMI`, `simoSensMI`, frontier
  `bpskSingleModeFrontier`, and marginal cost `marginalCommCost`.
- **Normalized curvature & chord deviations (App. F)**: `normSensCoord`, `normCommCoord`,
  `normSignedCurvature`, `normTSGain`, and `normChordDev`.

## Main declarations

- `Papers.arxiv_2605_31353.bpskInputPMF`, `Papers.arxiv_2605_31353.bpskJointLaw`,
  `Papers.arxiv_2605_31353.bpskAWGNNats`, `Papers.arxiv_2605_31353.bpskAWGNMI`,
  `Papers.arxiv_2605_31353.bpskCurvatureRatio`, `Papers.arxiv_2605_31353.tiltedSNRDensity`,
  `Papers.arxiv_2605_31353.tiltedKappaMean`.
- `Papers.arxiv_2605_31353.rayleighAvgSNR`, `Papers.arxiv_2605_31353.bpskSign`,
  `Papers.arxiv_2605_31353.complexCSCG`,
  `Papers.arxiv_2605_31353.scalarComplexLinkLaw`, `Papers.arxiv_2605_31353.rayleighCommMI`,
  `Papers.arxiv_2605_31353.rayleighSensMI`, `Papers.arxiv_2605_31353.simoComplexLinkLaw`,
  `Papers.arxiv_2605_31353.simoCommMI`, `Papers.arxiv_2605_31353.simoSensMI`,
  `Papers.arxiv_2605_31353.bpskSingleModeFrontier`,
  `Papers.arxiv_2605_31353.marginalCommCost`.
- `Papers.arxiv_2605_31353.normSensCoord`, `Papers.arxiv_2605_31353.normCommCoord`,
  `Papers.arxiv_2605_31353.normSignedCurvature`, `Papers.arxiv_2605_31353.normTSGain`,
  `Papers.arxiv_2605_31353.normChordDev`.

## Source correspondence

`full_v1.tex` (`arXiv:2605.31353v1`):
- §IV-A (L351–496): scalar BPSK-AWGN kernel `J(p, \gamma)`, `R(p)`, `G(p)`, `C_0(D)`, `\eta(p)`,
  `\kappa_p(\gamma)`, `\mu_{a,p}(\gamma)`.
- §IV-B (L609–654): i.i.d. SIMO-BPSK model, MRC SNR variables `\Gamma_c, \Gamma_s`.
- App. F (L1629–1723): normalized coordinates `(x(p), y(p))`, `\widetilde{\mathcal{K}}(p)`,
  `\Delta_{\mathrm{TS,n}}`, `\Delta_{\mathrm{ch,n}}`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_31353

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability

/-! ### 1. Scalar BPSK-AWGN Mutual Information Kernel & Derivatives (§IV-A, App. D) -/

section BPSKAWGN

/-- Clamped probability weight `max 0 (min 1 p)` mapping `true ↦ +1`, `false ↦ -1`. -/
def bpskInputPMF (p : ℝ) : PMF Bool :=
  let q := max 0 (min 1 p)
  have hq0 : 0 ≤ q := le_max_left 0 _
  have hq1 : q ≤ 1 := max_le zero_le_one (min_le_left 1 p)
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then q else 1 - q)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true,
      ← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1), add_sub_cancel, ENNReal.ofReal_one])

/-- Evaluation of `bpskInputPMF` at `b : Bool`. -/
@[simp] theorem bpskInputPMF_apply (p : ℝ) (b : Bool) :
    bpskInputPMF p b = ENNReal.ofReal (if b then max 0 (min 1 p) else 1 - max 0 (min 1 p)) := by
  rw [bpskInputPMF, PMF.ofFintype_apply]

/-- Joint probability measure of `(B, √γ · sgn(B) + Z)` on `Bool × ℝ` where `Pr(B = true) = p`
(for `p ∈ [0, 1]`) and `Z ∼ N(0, 1)` is independent of `B`. -/
def bpskJointLaw (p γ : ℝ) : Measure (Bool × ℝ) :=
  (bpskInputPMF p true : ℝ≥0∞) • (Measure.dirac true).prod (gaussianReal (Real.sqrt γ) 1) +
  (bpskInputPMF p false : ℝ≥0∞) • (Measure.dirac false).prod (gaussianReal (-Real.sqrt γ) 1)

/-- Definitional unfolding of `bpskJointLaw`. -/
lemma bpskJointLaw_def (p γ : ℝ) :
    bpskJointLaw p γ =
      (bpskInputPMF p true : ℝ≥0∞) • (Measure.dirac true).prod (gaussianReal (Real.sqrt γ) 1) +
      (bpskInputPMF p false : ℝ≥0∞) •
        (Measure.dirac false).prod (gaussianReal (-Real.sqrt γ) 1) := by
  rfl

/-- Every `bpskJointLaw p γ` is a probability measure on `Bool × ℝ`. -/
instance isProbabilityMeasure_bpskJointLaw (p γ : ℝ) :
    IsProbabilityMeasure (bpskJointLaw p γ) where
  measure_univ := by
    rw [bpskJointLaw_def]
    simp only [add_apply, smul_apply, smul_eq_mul, ← Set.univ_prod_univ,
      Measure.prod_prod, measure_univ, mul_one]
    have hsum := (bpskInputPMF p).tsum_coe
    rwa [tsum_fintype, Fintype.sum_bool] at hsum

/-- Scalar BPSK-AWGN mutual information $J(p, \gamma) = I(B; \sqrt{\gamma}B + Z)$ in **nats**. -/
def bpskAWGNNats (p γ : ℝ) : ℝ :=
  (mutualInfo (bpskJointLaw p γ)).toReal

/-- Definitional unfolding of `bpskAWGNNats`. -/
lemma bpskAWGNNats_def (p γ : ℝ) :
    bpskAWGNNats p γ = (mutualInfo (bpskJointLaw p γ)).toReal := by
  rfl

/-- Scalar BPSK-AWGN mutual information $J(p, \gamma) = I(B; \sqrt{\gamma}B + Z)$ in **bits**. -/
def bpskAWGNMI (p γ : ℝ) : ℝ :=
  bpskAWGNNats p γ / Real.log 2

/-- Definitional unfolding of `bpskAWGNMI`. -/
lemma bpskAWGNMI_def (p γ : ℝ) :
    bpskAWGNMI p γ = bpskAWGNNats p γ / Real.log 2 := by
  rfl

/-- Nonnegativity of `bpskAWGNNats`. -/
theorem bpskAWGNNats_nonneg (p γ : ℝ) : 0 ≤ bpskAWGNNats p γ := by
  rw [bpskAWGNNats_def]; exact ENNReal.toReal_nonneg

/-- Nonnegativity of `bpskAWGNMI`. -/
theorem bpskAWGNMI_nonneg (p γ : ℝ) : 0 ≤ bpskAWGNMI p γ := by
  rw [bpskAWGNMI_def]
  exact div_nonneg (bpskAWGNNats_nonneg p γ) (Real.log_pos one_lt_two).le

/-- Kernel curvature ratio $\kappa_p(\gamma) = J_{pp}(p, \gamma) / J_p(p, \gamma)$. -/
def bpskCurvatureRatio (p γ : ℝ) : ℝ :=
  deriv (deriv (fun t : ℝ ↦ bpskAWGNMI t γ)) p / deriv (fun t : ℝ ↦ bpskAWGNMI t γ) p

/-- Definitional unfolding of `bpskCurvatureRatio`. -/
lemma bpskCurvatureRatio_def (p γ : ℝ) :
    bpskCurvatureRatio p γ =
      deriv (deriv (fun t : ℝ ↦ bpskAWGNMI t γ)) p /
        deriv (fun t : ℝ ↦ bpskAWGNMI t γ) p := by
  rfl

/-- Tilted SNR density $\mu_{a,p}(\gamma) = \frac{-J_p(p, \gamma) w_a(\gamma)}{\int_0^\infty
-J_p(p, t) w_a(t)\,dt}$ associated with an SNR density `w : ℝ → ℝ`. -/
def tiltedSNRDensity (w : ℝ → ℝ) (p γ : ℝ) : ℝ :=
  (-deriv (fun t : ℝ ↦ bpskAWGNMI t γ) p * w γ) /
    ∫ t in Set.Ioi (0 : ℝ), (-deriv (fun s : ℝ ↦ bpskAWGNMI s t) p * w t)

/-- Definitional unfolding of `tiltedSNRDensity`. -/
lemma tiltedSNRDensity_def (w : ℝ → ℝ) (p γ : ℝ) :
    tiltedSNRDensity w p γ =
      (-deriv (fun t : ℝ ↦ bpskAWGNMI t γ) p * w γ) /
        ∫ t in Set.Ioi (0 : ℝ), (-deriv (fun s : ℝ ↦ bpskAWGNMI s t) p * w t) := by
  rfl

/-- Tilted expectation $\mathbb{E}_{\mu_{a,p}}[\kappa_p(\Gamma)]$ over `(0, ∞)`. -/
def tiltedKappaMean (w : ℝ → ℝ) (p : ℝ) : ℝ :=
  ∫ γ in Set.Ioi (0 : ℝ), bpskCurvatureRatio p γ * tiltedSNRDensity w p γ

/-- Definitional unfolding of `tiltedKappaMean`. -/
lemma tiltedKappaMean_def (w : ℝ → ℝ) (p : ℝ) :
    tiltedKappaMean w p =
      ∫ γ in Set.Ioi (0 : ℝ), bpskCurvatureRatio p γ * tiltedSNRDensity w p γ := by
  rfl

end BPSKAWGN

/-! ### 2. Scalar Rayleigh-BPSK & i.i.d. SIMO-BPSK Models (§IV-A–B, App. C) -/

section RayleighAndSIMO

/-- Effective average SNR $\bar\gamma = 2 P \Omega / \sigma^2$. -/
def rayleighAvgSNR (P Ω σ : ℝ) : ℝ := 2 * P * Ω / σ ^ 2

/-- Definitional unfolding of `rayleighAvgSNR`. -/
lemma rayleighAvgSNR_def (P Ω σ : ℝ) : rayleighAvgSNR P Ω σ = 2 * P * Ω / σ ^ 2 := by
  rfl

/-- Positivity of `rayleighAvgSNR` for positive parameters. -/
theorem rayleighAvgSNR_pos {P Ω σ : ℝ} (hP : 0 < P) (hΩ : 0 < Ω) (hσ : 0 < σ) :
    0 < rayleighAvgSNR P Ω σ := by
  rw [rayleighAvgSNR_def]; positivity

/-- Sign map `Bool → ℂ` sending `true ↦ 1` and `false ↦ -1`. -/
def bpskSign (b : Bool) : ℂ := if b then 1 else -1

/-- Definitional unfolding of `bpskSign`. -/
lemma bpskSign_def (b : Bool) : bpskSign b = if b then 1 else -1 := by rfl

@[simp] theorem bpskSign_true : bpskSign true = 1 := by rfl
@[simp] theorem bpskSign_false : bpskSign false = -1 := by rfl

/-- Scalar centered circularly symmetric complex Gaussian distribution $\mathcal{CN}(0, v)$ on
`ℂ`, defined as the coordinate pushforward of `properComplexGaussianMeasure (0 : Fin 1 → ℂ)
((v : ℂ) • 1)`. -/
def complexCSCG (v : ℝ) : Measure ℂ :=
  (properComplexGaussianMeasure (0 : Fin 1 → ℂ) ((v : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))).map
    (fun z ↦ z 0)

/-- Definitional unfolding of `complexCSCG`. -/
lemma complexCSCG_def (v : ℝ) :
    complexCSCG v =
      (properComplexGaussianMeasure (0 : Fin 1 → ℂ)
        ((v : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))).map (fun z ↦ z 0) := by
  rfl

/-- Every `complexCSCG v` is a probability measure on `ℂ`. -/
instance isProbabilityMeasure_complexCSCG (v : ℝ) : IsProbabilityMeasure (complexCSCG v) := by
  rw [complexCSCG_def]
  exact ⟨by rw [Measure.map_apply (continuous_apply 0).measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Physical joint probability measure on `Bool × ℂ × ℂ` for scalar complex Gaussian fading
$H \sim \mathcal{CN}(0, \Omega)$ and noise $N \sim \mathcal{CN}(0, \sigma^2)$ with independent
BPSK bit `B`. -/
def scalarComplexLinkLaw (Ω σ p : ℝ) : Measure (Bool × ℂ × ℂ) :=
  (bpskInputPMF p).toMeasure.prod ((complexCSCG Ω).prod (complexCSCG (σ ^ 2)))

/-- Definitional unfolding of `scalarComplexLinkLaw`. -/
lemma scalarComplexLinkLaw_def (Ω σ p : ℝ) :
    scalarComplexLinkLaw Ω σ p =
      (bpskInputPMF p).toMeasure.prod ((complexCSCG Ω).prod (complexCSCG (σ ^ 2))) := by
  rfl

/-- Every `scalarComplexLinkLaw Ω σ p` is a probability measure. -/
instance isProbabilityMeasure_scalarComplexLinkLaw (Ω σ p : ℝ) :
    IsProbabilityMeasure (scalarComplexLinkLaw Ω σ p) := by
  rw [scalarComplexLinkLaw_def]; infer_instance

/-- Scalar Rayleigh-BPSK communication mutual information $R(p) = I(X; Y \mid H)$ in bits for
$Y = H(\sqrt{P} B) + N_1$, defined via `InformationTheory.kernelCondMutualInfoRV`. -/
def rayleighCommMI (P Ω_H σ₁ p : ℝ) : ℝ :=
  (InformationTheory.kernelCondMutualInfoRV
    (fun ω : Bool × ℂ × ℂ ↦ (Real.sqrt P : ℂ) * bpskSign ω.1)
    (fun ω : Bool × ℂ × ℂ ↦ ω.2.1 * ((Real.sqrt P : ℂ) * bpskSign ω.1) + ω.2.2)
    (fun ω : Bool × ℂ × ℂ ↦ ω.2.1)
    (scalarComplexLinkLaw Ω_H σ₁ p)).toReal / Real.log 2

/-- Definitional unfolding of `rayleighCommMI`. -/
lemma rayleighCommMI_def (P Ω_H σ₁ p : ℝ) :
    rayleighCommMI P Ω_H σ₁ p =
      (InformationTheory.kernelCondMutualInfoRV
        (fun ω : Bool × ℂ × ℂ ↦ (Real.sqrt P : ℂ) * bpskSign ω.1)
        (fun ω : Bool × ℂ × ℂ ↦ ω.2.1 * ((Real.sqrt P : ℂ) * bpskSign ω.1) + ω.2.2)
        (fun ω : Bool × ℂ × ℂ ↦ ω.2.1)
        (scalarComplexLinkLaw Ω_H σ₁ p)).toReal / Real.log 2 := by
  rfl

/-- Scalar Rayleigh-BPSK symbol-unaware sensing mutual information $G(p) = I(S; V)$ in bits for
$V = S(\sqrt{P} B) + N_2$. -/
def rayleighSensMI (P Ω_S σ₂ p : ℝ) : ℝ :=
  (mutualInfoRV
    (fun ω : Bool × ℂ × ℂ ↦ ω.2.1)
    (fun ω : Bool × ℂ × ℂ ↦ ω.2.1 * ((Real.sqrt P : ℂ) * bpskSign ω.1) + ω.2.2)
    (scalarComplexLinkLaw Ω_S σ₂ p)).toReal / Real.log 2

/-- Definitional unfolding of `rayleighSensMI`. -/
lemma rayleighSensMI_def (P Ω_S σ₂ p : ℝ) :
    rayleighSensMI P Ω_S σ₂ p =
      (mutualInfoRV
        (fun ω : Bool × ℂ × ℂ ↦ ω.2.1)
        (fun ω : Bool × ℂ × ℂ ↦ ω.2.1 * ((Real.sqrt P : ℂ) * bpskSign ω.1) + ω.2.2)
        (scalarComplexLinkLaw Ω_S σ₂ p)).toReal / Real.log 2 := by
  rfl

/-- Physical joint probability measure on `Bool × (Fin N → ℂ) × (Fin N → ℂ)` for an i.i.d. SIMO
complex Gaussian link with covariance $\Omega I_N$ and noise covariance $\sigma^2 I_N$. -/
def simoComplexLinkLaw (N : ℕ) (Ω σ p : ℝ) : Measure (Bool × (Fin N → ℂ) × (Fin N → ℂ)) :=
  (bpskInputPMF p).toMeasure.prod
    ((properComplexGaussianMeasure (0 : Fin N → ℂ) ((Ω : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))).prod
      (properComplexGaussianMeasure (0 : Fin N → ℂ)
        (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))))

/-- Definitional unfolding of `simoComplexLinkLaw`. -/
lemma simoComplexLinkLaw_def (N : ℕ) (Ω σ p : ℝ) :
    simoComplexLinkLaw N Ω σ p =
      (bpskInputPMF p).toMeasure.prod
        ((properComplexGaussianMeasure (0 : Fin N → ℂ)
          ((Ω : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))).prod
          (properComplexGaussianMeasure (0 : Fin N → ℂ)
            (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)))) := by
  rfl

/-- Every `simoComplexLinkLaw N Ω σ p` is a probability measure. -/
instance isProbabilityMeasure_simoComplexLinkLaw (N : ℕ) (Ω σ p : ℝ) :
    IsProbabilityMeasure (simoComplexLinkLaw N Ω σ p) := by
  rw [simoComplexLinkLaw_def]; infer_instance

/-- i.i.d. SIMO-BPSK communication mutual information $R(p) = I(X; \bm{Y} \mid \bm{H})$ in bits,
defined via `InformationTheory.kernelCondMutualInfoRV`. -/
def simoCommMI (N_c : ℕ) (P Ω_c σ p : ℝ) : ℝ :=
  (InformationTheory.kernelCondMutualInfoRV
    (fun ω : Bool × (Fin N_c → ℂ) × (Fin N_c → ℂ) ↦ (Real.sqrt P : ℂ) * bpskSign ω.1)
    (fun ω : Bool × (Fin N_c → ℂ) × (Fin N_c → ℂ) ↦
      fun i ↦ ω.2.1 i * ((Real.sqrt P : ℂ) * bpskSign ω.1) + ω.2.2 i)
    (fun ω : Bool × (Fin N_c → ℂ) × (Fin N_c → ℂ) ↦ ω.2.1)
    (simoComplexLinkLaw N_c Ω_c σ p)).toReal / Real.log 2

/-- Definitional unfolding of `simoCommMI`. -/
lemma simoCommMI_def (N_c : ℕ) (P Ω_c σ p : ℝ) :
    simoCommMI N_c P Ω_c σ p =
      (InformationTheory.kernelCondMutualInfoRV
        (fun ω : Bool × (Fin N_c → ℂ) × (Fin N_c → ℂ) ↦ (Real.sqrt P : ℂ) * bpskSign ω.1)
        (fun ω : Bool × (Fin N_c → ℂ) × (Fin N_c → ℂ) ↦
          fun i ↦ ω.2.1 i * ((Real.sqrt P : ℂ) * bpskSign ω.1) + ω.2.2 i)
        (fun ω : Bool × (Fin N_c → ℂ) × (Fin N_c → ℂ) ↦ ω.2.1)
        (simoComplexLinkLaw N_c Ω_c σ p)).toReal / Real.log 2 := by
  rfl

/-- i.i.d. SIMO-BPSK symbol-unaware sensing mutual information $G(p) = I(\bm{S}; \bm{V})$ in bits.
-/
def simoSensMI (N_s : ℕ) (P Ω_s σ p : ℝ) : ℝ :=
  (mutualInfoRV
    (fun ω : Bool × (Fin N_s → ℂ) × (Fin N_s → ℂ) ↦ ω.2.1)
    (fun ω : Bool × (Fin N_s → ℂ) × (Fin N_s → ℂ) ↦
      fun i ↦ ω.2.1 i * ((Real.sqrt P : ℂ) * bpskSign ω.1) + ω.2.2 i)
    (simoComplexLinkLaw N_s Ω_s σ p)).toReal / Real.log 2

/-- Definitional unfolding of `simoSensMI`. -/
lemma simoSensMI_def (N_s : ℕ) (P Ω_s σ p : ℝ) :
    simoSensMI N_s P Ω_s σ p =
      (mutualInfoRV
        (fun ω : Bool × (Fin N_s → ℂ) × (Fin N_s → ℂ) ↦ ω.2.1)
        (fun ω : Bool × (Fin N_s → ℂ) × (Fin N_s → ℂ) ↦
          fun i ↦ ω.2.1 i * ((Real.sqrt P : ℂ) * bpskSign ω.1) + ω.2.2 i)
        (simoComplexLinkLaw N_s Ω_s σ p)).toReal / Real.log 2 := by
  rfl

/-- Single-mode communication--sensing frontier $C_0(D) = R(G^{-1}(D))$ parameterized over
$p \in [1/2, 1]$. -/
def bpskSingleModeFrontier (R G : ℝ → ℝ) (D : ℝ) : ℝ :=
  R (Function.invFunOn G (Set.Icc (1 / 2) 1) D)

/-- Definitional unfolding of `bpskSingleModeFrontier`. -/
lemma bpskSingleModeFrontier_def (R G : ℝ → ℝ) (D : ℝ) :
    bpskSingleModeFrontier R G D = R (Function.invFunOn G (Set.Icc (1 / 2) 1) D) := by
  rfl

/-- Marginal communication cost $\eta(p) = -R'(p) / G'(p)$. -/
def marginalCommCost (R G : ℝ → ℝ) (p : ℝ) : ℝ :=
  -(deriv R p / deriv G p)

/-- Definitional unfolding of `marginalCommCost`. -/
lemma marginalCommCost_def (R G : ℝ → ℝ) (p : ℝ) :
    marginalCommCost R G p = -(deriv R p / deriv G p) := by
  rfl

end RayleighAndSIMO

/-! ### 3. Normalized Curvature and Chord Deviations (App. F) -/

section NormalizedCurvature

/-- Normalized sensing coordinate $x(p) = \frac{G(p) - G(1/2)}{G(1) - G(1/2)}$. -/
def normSensCoord (G : ℝ → ℝ) (p : ℝ) : ℝ :=
  (G p - G (1 / 2)) / (G 1 - G (1 / 2))

/-- Definitional unfolding of `normSensCoord`. -/
lemma normSensCoord_def (G : ℝ → ℝ) (p : ℝ) :
    normSensCoord G p = (G p - G (1 / 2)) / (G 1 - G (1 / 2)) := by
  rfl

/-- Normalized communication coordinate $y(p) = R(p) / R(1/2)$. -/
def normCommCoord (R : ℝ → ℝ) (p : ℝ) : ℝ :=
  R p / R (1 / 2)

/-- Definitional unfolding of `normCommCoord`. -/
lemma normCommCoord_def (R : ℝ → ℝ) (p : ℝ) :
    normCommCoord R p = R p / R (1 / 2) := by
  rfl

/-- Normalized signed geometric curvature
$\widetilde{\mathcal{K}}(p) = \frac{x'(p) y''(p) - y'(p) x''(p)}{(x'(p)^2 + y'(p)^2)^{3/2}}$. -/
def normSignedCurvature (R G : ℝ → ℝ) (p : ℝ) : ℝ :=
  let x := normSensCoord G
  let y := normCommCoord R
  (deriv x p * deriv (deriv y) p - deriv y p * deriv (deriv x) p) /
    (deriv x p ^ 2 + deriv y p ^ 2) ^ ((3 : ℝ) / 2)

/-- Definitional unfolding of `normSignedCurvature`. -/
lemma normSignedCurvature_def (R G : ℝ → ℝ) (p : ℝ) :
    normSignedCurvature R G p =
      let x := normSensCoord G
      let y := normCommCoord R
      (deriv x p * deriv (deriv y) p - deriv y p * deriv (deriv x) p) /
        (deriv x p ^ 2 + deriv y p ^ 2) ^ ((3 : ℝ) / 2) := by
  rfl

/-- Normalized endpoint time-sharing gain
$\Delta_{\mathrm{TS,n}} = \sup_{p \in [1/2, 1]} [1 - x(p) - y(p)]_+$. -/
def normTSGain (R G : ℝ → ℝ) : ℝ :=
  sSup ((fun p : ℝ ↦ max (1 - normSensCoord G p - normCommCoord R p) 0) '' Set.Icc (1 / 2) 1)

/-- Definitional unfolding of `normTSGain`. -/
lemma normTSGain_def (R G : ℝ → ℝ) :
    normTSGain R G =
      sSup ((fun p : ℝ ↦ max (1 - normSensCoord G p - normCommCoord R p) 0) ''
        Set.Icc (1 / 2) 1) := by
  rfl

/-- Normalized absolute endpoint chord deviation
$\Delta_{\mathrm{ch,n}} = \sup_{p \in [1/2, 1]} |1 - x(p) - y(p)|$. -/
def normChordDev (R G : ℝ → ℝ) : ℝ :=
  sSup ((fun p : ℝ ↦ |1 - normSensCoord G p - normCommCoord R p|) '' Set.Icc (1 / 2) 1)

/-- Definitional unfolding of `normChordDev`. -/
lemma normChordDev_def (R G : ℝ → ℝ) :
    normChordDev R G =
      sSup ((fun p : ℝ ↦ |1 - normSensCoord G p - normCommCoord R p|) ''
        Set.Icc (1 / 2) 1) := by
  rfl

end NormalizedCurvature

end Papers.arxiv_2605_31353

end
