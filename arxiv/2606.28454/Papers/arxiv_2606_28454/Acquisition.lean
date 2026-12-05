module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marouan Mizmizi, Sanzhar Yergaliev, "From
   Focusing to Con-Focusing: Optimal Power Transfer in Line-of-Sight Near-Field MIMO",
   arXiv:2606.28454 (v1), https://arxiv.org/abs/2606.28454. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.Location
public import PaperLib.InformationTheory.FisherInformation.Score.Basic
public import PaperLib.InformationTheory.FisherInformation.Score.Tensorization
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2606_28454.ClosedForm
public import Papers.arxiv_2606_28454.Landscape
public import Papers.arxiv_2606_28454.Model

import PaperLib.InformationTheory.FisherInformation.DataProcessing.CramerRao
import PaperLib.InformationTheory.FisherInformation.ExponentialFamily
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Geometry-Free Acquisition: Observation Model, Fisher Information, Solvability, and Algorithm 1

Formalization under standard Lean axioms of Section 4 (`sec:acquisition`) of Marouan Mizmizi and
Sanzhar Yergaliev, *From Focusing to Con-Focusing: Optimal Power Transfer in Line-of-Sight
Near-Field MIMO* (`arXiv:2606.28454v1`).

## Main declarations

- **Complex circular Gaussian pilot observation model (`ssec:obs`, `eq:rx`, `eq:Ghat`, `eq:varG`)**:
  `complexGaussianMeasure`, `pilotNoiseMeasure`, `probeSignal`, `perProbeSNR`, `gainEstimator`,
  single-symbol moments `integral_norm_sq_add_complexGaussian` and
  `variance_norm_sq_add_complexGaussian`, exact unbiasedness `expectation_gainEstimator` (and its
  link to `arrayGain`), and exact variance `variance_gainEstimator`.
- **Fisher information, product tensorization, sequential `D`-optimal design, and Cramér–Rao
  (`ssec:crb`, `eq:fim`, `eq:fisher`)**: `probeVariance`, `probeFisherTerm`, `probeFisherTerm_eq`,
  `hasScoreAt_gaussianReal_mean`, `toReal_fisherInfo_gaussianReal_comp_hasDerivAt`,
  `totalFisherInfo`, `toReal_fisherInfo_pi_gaussianReal_comp_hasDerivAt`,
  `totalFisherInfo_append`, `dOptimal_maximizes_totalFisherInfo`,
  `dOptimal_minimizes_cramerRaoBound`, `cramerRao_gaussianProbe_location`, and
  `cramerRao_unbiased_multiProbe_gaussian`.
- **Noiseless solvability (`ssec:lever`)**: `strictMonoOn_focusingGain_of_distance` and
  `noiseless_range_recovery_unique`.
- **Algorithm 1 (`alg:acq`)**: `acqExtConfocalDepths`, `acqStopping_implies_dof_tolerance`,
  `acqStopping_implies_within_3dB`, `acqExtConfocalDepths_eq_extConfocal`, and
  `benchmarkLink30GHz_acquisition_witness`.

## Source correspondence

- `eq:rx`: `complexGaussianMeasure`, `pilotNoiseMeasure`, `probeSignal`
- `eq:Ghat`: `perProbeSNR`, `gainEstimator`, `expectation_gainEstimator`,
  `expectation_gainEstimator_arrayGain`
- `eq:varG`: `variance_gainEstimator`, `probeVariance`
- `eq:fim`: `probeFisherTerm`, `probeFisherTerm_eq`, `totalFisherInfo`,
  `toReal_fisherInfo_gaussianReal_comp_hasDerivAt`,
  `toReal_fisherInfo_pi_gaussianReal_comp_hasDerivAt`
- `eq:fisher`: `totalFisherInfo_append`, `dOptimal_maximizes_totalFisherInfo`,
  `dOptimal_minimizes_cramerRaoBound`, `cramerRao_gaussianProbe_location`,
  `cramerRao_unbiased_multiProbe_gaussian`
- `ssec:lever`: `strictMonoOn_focusingGain_of_distance`, `noiseless_range_recovery_unique`
- `alg:acq`: `acqExtConfocalDepths`, `acqStopping_implies_dof_tolerance`,
  `acqStopping_implies_within_3dB`, `acqExtConfocalDepths_eq_extConfocal`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2606_28454

/-! ### Part 1: Complex Circular Gaussian Observation Model (`eq:rx`, `eq:Ghat`, `eq:varG`) -/

/-- Proper circular complex Gaussian law $\mathcal{CN}(0, \sigma^2)$ realized as the product
$\mathcal{N}(0, \sigma^2/2) \otimes \mathcal{N}(0, \sigma^2/2)$ on $\mathbb{R} \times \mathbb{R}$.
-/
def complexGaussianMeasure (σSq : ℝ≥0) : Measure (ℝ × ℝ) :=
  (ProbabilityTheory.gaussianReal 0 (σSq / 2)).prod (ProbabilityTheory.gaussianReal 0 (σSq / 2))

theorem complexGaussianMeasure_def (σSq : ℝ≥0) :
    complexGaussianMeasure σSq =
      (ProbabilityTheory.gaussianReal 0 (σSq / 2)).prod
        (ProbabilityTheory.gaussianReal 0 (σSq / 2)) := rfl

instance instIsProbabilityMeasureComplexGaussianMeasure (σSq : ℝ≥0) :
    IsProbabilityMeasure (complexGaussianMeasure σSq) := by
  unfold complexGaussianMeasure; infer_instance

/-- Joint law of $L$ independent complex circular Gaussian pilot noise symbols
$n_1, \dots, n_L \stackrel{\text{i.i.d.}}{\sim} \mathcal{CN}(0, \sigma^2)$ (`eq:rx`). -/
def pilotNoiseMeasure (L : ℕ) (σSq : ℝ≥0) : Measure (Fin L → ℝ × ℝ) :=
  Measure.pi (fun _ : Fin L ↦ complexGaussianMeasure σSq)

theorem pilotNoiseMeasure_def (L : ℕ) (σSq : ℝ≥0) :
    pilotNoiseMeasure L σSq = Measure.pi (fun _ : Fin L ↦ complexGaussianMeasure σSq) := rfl

instance instIsProbabilityMeasurePilotNoiseMeasure (L : ℕ) (σSq : ℝ≥0) :
    IsProbabilityMeasure (pilotNoiseMeasure L σSq) := by
  unfold pilotNoiseMeasure; infer_instance

/-- Received pilot symbol $y_\ell = \sqrt{p}\,h\,s_\ell + n_\ell$ (`eq:rx`), where
$h = \mathbf{w}_{\mathrm{r}}^H \mathbf{H} \mathbf{w}_{\mathrm{t}}$ and
$n_\ell = n_{\ell,1} + i\,n_{\ell,2} \in \mathbb{C}$. -/
def probeSignal (p : ℝ) (h : ℂ) (s : ℂ) (n : ℝ × ℝ) : ℂ :=
  ((Real.sqrt p : ℝ) : ℂ) * h * s + (n.1 : ℂ) + Complex.I * (n.2 : ℂ)

theorem probeSignal_def (p : ℝ) (h s : ℂ) (n : ℝ × ℝ) :
    probeSignal p h s n =
      ((Real.sqrt p : ℝ) : ℂ) * h * s + (n.1 : ℂ) + Complex.I * (n.2 : ℂ) := rfl

/-- Per-probe signal-to-noise ratio $\gamma = p N M / \sigma^2$ (`eq:Ghat`). -/
def perProbeSNR (p : ℝ) (N M : ℕ) (σSq : ℝ) : ℝ := p * ((N : ℝ) * (M : ℝ)) / σSq

theorem perProbeSNR_def (p : ℝ) (N M : ℕ) (σSq : ℝ) :
    perProbeSNR p N M σSq = p * ((N : ℝ) * (M : ℝ)) / σSq := rfl

theorem perProbeSNR_pos {p σSq : ℝ} {N M : ℕ}
    (hp : 0 < p) (hN : 0 < N) (hM : 0 < M) (hσ : 0 < σSq) :
    0 < perProbeSNR p N M σSq :=
  div_pos (mul_pos hp (mul_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hM))) hσ

/-- Matched-filter, noise-floor-subtracted unbiased gain estimator (`eq:Ghat`):
$\widehat G = \frac{1}{L\gamma} \sum_{\ell=1}^L |s_\ell^* y_\ell|^2 / \sigma^2 - 1/\gamma$. -/
def gainEstimator (L : ℕ) (p : ℝ) (N M : ℕ) (σSq : ℝ) (h : ℂ) (s : Fin L → ℂ)
    (ω : Fin L → ℝ × ℝ) : ℝ :=
  (1 / ((L : ℝ) * perProbeSNR p N M σSq)) *
      (∑ l : Fin L, ‖star (s l) * probeSignal p h (s l) (ω l)‖ ^ 2 / σSq) -
    1 / perProbeSNR p N M σSq

theorem gainEstimator_def (L : ℕ) (p : ℝ) (N M : ℕ) (σSq : ℝ) (h : ℂ) (s : Fin L → ℂ)
    (ω : Fin L → ℝ × ℝ) :
    gainEstimator L p N M σSq h s ω =
      (1 / ((L : ℝ) * perProbeSNR p N M σSq)) *
          (∑ l : Fin L, ‖star (s l) * probeSignal p h (s l) (ω l)‖ ^ 2 / σSq) -
        1 / perProbeSNR p N M σSq := rfl

private lemma norm_sq_add_complex (a : ℂ) (n : ℝ × ℝ) :
    ‖a + (n.1 : ℂ) + Complex.I * (n.2 : ℂ)‖ ^ 2 = (a.re + n.1) ^ 2 + (a.im + n.2) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, one_mul, sub_zero, add_zero, Complex.add_im, zero_add,
    Complex.mul_im]
  ring

private lemma integral_add_sq_gaussianReal (c : ℝ) (v : ℝ≥0) :
    ∫ x, (c + x) ^ 2 ∂(gaussianReal 0 v) = c ^ 2 + (v : ℝ) := by
  have h1 : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 v) := by
    simpa only [pow_one] using TauCeti.integrable_pow_gaussianReal 0 v 1
  have h2 := TauCeti.integrable_pow_gaussianReal 0 v 2
  have h01 : Integrable (fun x : ℝ ↦ c ^ 2 + (2 * c) * x) (gaussianReal 0 v) :=
    (integrable_const (c ^ 2)).add (h1.const_mul (2 * c))
  rw [show (fun x : ℝ ↦ (c + x) ^ 2) = fun x ↦ (c ^ 2 + (2 * c) * x) + x ^ 2 by ext x; ring,
    integral_add h01 h2, integral_add (integrable_const (c ^ 2)) (h1.const_mul (2 * c)),
    integral_const_mul, integral_const, probReal_univ, one_smul, integral_id_gaussianReal,
    TauCeti.Probability.integral_sq_gaussianReal]
  ring

private lemma memLp_add_sq_gaussianReal (c : ℝ) (v : ℝ≥0) :
    MemLp (fun x : ℝ ↦ (c + x) ^ 2) 2 (gaussianReal 0 v) := by
  have h1 : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 v) := by
    simpa only [pow_one] using TauCeti.integrable_pow_gaussianReal 0 v 1
  rw [memLp_two_iff_integrable_sq (by fun_prop),
    show (fun x : ℝ ↦ ((c + x) ^ 2) ^ 2) = fun x ↦
      (((c ^ 4 + (4 * c ^ 3) * x) + (6 * c ^ 2) * x ^ 2) + (4 * c) * x ^ 3) + x ^ 4 by
        ext x; ring]
  exact (((integrable_const _).add (h1.const_mul _)).add
    ((TauCeti.integrable_pow_gaussianReal 0 v 2).const_mul _)).add
    ((TauCeti.integrable_pow_gaussianReal 0 v 3).const_mul _) |>.add
    (TauCeti.integrable_pow_gaussianReal 0 v 4)

private lemma variance_add_sq_gaussianReal (c : ℝ) (v : ℝ≥0) :
    variance (fun x : ℝ ↦ (c + x) ^ 2) (gaussianReal 0 v) =
      4 * c ^ 2 * (v : ℝ) + 2 * (v : ℝ) ^ 2 := by
  rw [variance_eq_sub (memLp_add_sq_gaussianReal c v), integral_add_sq_gaussianReal]
  have h1 : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 v) := by
    simpa only [pow_one] using TauCeti.integrable_pow_gaussianReal 0 v 1
  have h2 := TauCeti.integrable_pow_gaussianReal 0 v 2
  have h3 := TauCeti.integrable_pow_gaussianReal 0 v 3
  have h4 := TauCeti.integrable_pow_gaussianReal 0 v 4
  have hi01 : Integrable (fun x : ℝ ↦ c ^ 4 + (4 * c ^ 3) * x) (gaussianReal 0 v) :=
    (integrable_const (c ^ 4)).add (h1.const_mul (4 * c ^ 3))
  have hi02 : Integrable (fun x : ℝ ↦ (c ^ 4 + (4 * c ^ 3) * x) + (6 * c ^ 2) * x ^ 2)
      (gaussianReal 0 v) := hi01.add (h2.const_mul (6 * c ^ 2))
  have hi03 : Integrable (fun x : ℝ ↦
      ((c ^ 4 + (4 * c ^ 3) * x) + (6 * c ^ 2) * x ^ 2) + (4 * c) * x ^ 3) (gaussianReal 0 v) :=
    hi02.add (h3.const_mul (4 * c))
  have hpow3 : ∫ x, x ^ 3 ∂(gaussianReal 0 v) = 0 := by
    simpa [centralMoment, integral_id_gaussianReal] using
      TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 v 1
  have hpow4 : ∫ x, x ^ 4 ∂(gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v
  change (∫ x, ((c + x) ^ 2) ^ 2 ∂gaussianReal 0 v) - (c ^ 2 + (v : ℝ)) ^ 2 = _
  rw [show (fun x : ℝ ↦ ((c + x) ^ 2) ^ 2) = fun x ↦
      (((c ^ 4 + (4 * c ^ 3) * x) + (6 * c ^ 2) * x ^ 2) + (4 * c) * x ^ 3) + x ^ 4 by
        ext x; ring,
    integral_add hi03 h4, integral_add hi02 (h3.const_mul (4 * c)),
    integral_add hi01 (h2.const_mul (6 * c ^ 2)),
    integral_add (integrable_const (c ^ 4)) (h1.const_mul (4 * c ^ 3)), integral_const,
    probReal_univ, one_smul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_id_gaussianReal, TauCeti.Probability.integral_sq_gaussianReal, hpow3, hpow4]
  ring

private lemma memLp_norm_sq_add_complexGaussian (a : ℂ) (σSq : ℝ≥0) :
    MemLp (fun ω : ℝ × ℝ ↦ ‖a + (ω.1 : ℂ) + Complex.I * (ω.2 : ℂ)‖ ^ 2) 2
      (complexGaussianMeasure σSq) :=
  (((memLp_add_sq_gaussianReal a.re (σSq / 2)).comp_measurePreserving measurePreserving_fst).add
    ((memLp_add_sq_gaussianReal a.im (σSq / 2)).comp_measurePreserving measurePreserving_snd)).ae_eq
    (ae_of_all _ fun ω ↦ (norm_sq_add_complex a ω).symm)

/-- First moment of the squared complex amplitude $|a + n|^2$ under $n \sim \mathcal{CN}(0,
\sigma^2)$: $\mathbb{E}[|a + n|^2] = |a|^2 + \sigma^2$. -/
theorem integral_norm_sq_add_complexGaussian (a : ℂ) (σSq : ℝ≥0) :
    ∫ ω, ‖a + (ω.1 : ℂ) + Complex.I * (ω.2 : ℂ)‖ ^ 2 ∂(complexGaussianMeasure σSq) =
      ‖a‖ ^ 2 + (σSq : ℝ) := by
  have h1 := ((memLp_add_sq_gaussianReal a.re (σSq / 2)).integrable one_le_two).comp_fst
    (gaussianReal 0 (σSq / 2))
  have h2 := ((memLp_add_sq_gaussianReal a.im (σSq / 2)).integrable one_le_two).comp_snd
    (gaussianReal 0 (σSq / 2))
  simp_rw [norm_sq_add_complex]
  rw [complexGaussianMeasure_def, integral_add h1 h2,
    integral_fun_fst (fun x : ℝ ↦ (a.re + x) ^ 2), integral_fun_snd (fun y : ℝ ↦ (a.im + y) ^ 2),
    probReal_univ, one_smul, integral_add_sq_gaussianReal, integral_add_sq_gaussianReal,
    Complex.sq_norm, Complex.normSq_apply]
  push_cast; ring

/-- Exact variance of the noncentral squared complex amplitude $|a + n|^2$ under
$n \sim \mathcal{CN}(0, \sigma^2)$: $\mathrm{Var}(|a + n|^2) = 2 |a|^2 \sigma^2 + \sigma^4$. -/
theorem variance_norm_sq_add_complexGaussian (a : ℂ) (σSq : ℝ≥0) :
    variance (fun ω ↦ ‖a + (ω.1 : ℂ) + Complex.I * (ω.2 : ℂ)‖ ^ 2)
        (complexGaussianMeasure σSq) =
      2 * ‖a‖ ^ 2 * (σSq : ℝ) + (σSq : ℝ) ^ 2 := by
  set μ := gaussianReal 0 (σSq / 2)
  have h1 := (memLp_add_sq_gaussianReal a.re (σSq / 2)).comp_measurePreserving
    (measurePreserving_fst (μ := μ) (ν := μ))
  have h2 := (memLp_add_sq_gaussianReal a.im (σSq / 2)).comp_measurePreserving
    (measurePreserving_snd (μ := μ) (ν := μ))
  have hfst : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) (μ.prod μ) := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    have h1s : (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' s = s ×ˢ (Set.univ : Set ℝ) := by ext p; simp
    have h2t : (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' t = (Set.univ : Set ℝ) ×ˢ t := by ext p; simp
    rw [show (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' s ∩ (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' t = s ×ˢ t from rfl,
      h1s, h2t, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one,
      one_mul]
  have hind := hfst.comp (by fun_prop : Measurable fun x : ℝ ↦ (a.re + x) ^ 2)
    (by fun_prop : Measurable fun y : ℝ ↦ (a.im + y) ^ 2)
  rw [complexGaussianMeasure_def,
    show (fun ω : ℝ × ℝ ↦ ‖a + (ω.1 : ℂ) + Complex.I * (ω.2 : ℂ)‖ ^ 2) =
      ((fun x : ℝ ↦ (a.re + x) ^ 2) ∘ Prod.fst) + ((fun y : ℝ ↦ (a.im + y) ^ 2) ∘ Prod.snd) from
        funext fun ω ↦ norm_sq_add_complex a ω,
    hind.variance_add h1 h2,
    ← variance_map (by fun_prop) measurable_fst.aemeasurable, measurePreserving_fst.map_eq,
    ← variance_map (by fun_prop) measurable_snd.aemeasurable, measurePreserving_snd.map_eq,
    variance_add_sq_gaussianReal, variance_add_sq_gaussianReal, Complex.sq_norm,
    Complex.normSq_apply]
  push_cast; ring

private lemma norm_sq_matched_probe {p : ℝ} {h s : ℂ} (hs : ‖s‖ = 1) (n : ℝ × ℝ) :
    ‖star s * probeSignal p h s n‖ ^ 2 =
      ‖(((Real.sqrt p : ℝ) : ℂ) * h * s) + (n.1 : ℂ) + Complex.I * (n.2 : ℂ)‖ ^ 2 := by
  rw [probeSignal_def, norm_mul, norm_star, hs, one_mul]

private lemma norm_sq_signal_term {p : ℝ} (hp : 0 ≤ p) (h s : ℂ) (hs : ‖s‖ = 1) :
    ‖((Real.sqrt p : ℝ) : ℂ) * h * s‖ ^ 2 = p * ‖h‖ ^ 2 := by
  rw [norm_mul, norm_mul, hs, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg p), mul_pow, Real.sq_sqrt hp]

/-- Exact unbiasedness of the matched-filter gain estimator (`eq:Ghat`, `main.tex:1422-1426`):
for $L, N, M > 0$, $p > 0$, $\sigma^2 > 0$, and unit-modulus pilot symbols $|s_\ell| = 1$,
$\mathbb{E}[\widehat G] = |h|^2 / (NM)$. -/
theorem expectation_gainEstimator {L N M : ℕ} {p : ℝ} {σSq : ℝ≥0} (h : ℂ) (s : Fin L → ℂ)
    (hL : 0 < L) (hN : 0 < N) (hM : 0 < M) (hp : 0 < p) (hσ : 0 < σSq)
    (hs : ∀ l : Fin L, ‖s l‖ = 1) :
    ∫ ω, gainEstimator L p N M (σSq : ℝ) h s ω ∂(pilotNoiseMeasure L σSq) =
      ‖h‖ ^ 2 / ((N : ℝ) * (M : ℝ)) := by
  have hσR : (0 : ℝ) < (σSq : ℝ) := NNReal.coe_pos.mpr hσ
  have hLR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let f : Fin L → (ℝ × ℝ) → ℝ := fun l n ↦
    ‖star (s l) * probeSignal p h (s l) n‖ ^ 2 / (σSq : ℝ)
  have hf_mem : ∀ l : Fin L, MemLp (f l) 2 (complexGaussianMeasure σSq) := fun l ↦
    ((memLp_norm_sq_add_complexGaussian (((Real.sqrt p : ℝ) : ℂ) * h * s l) σSq).const_mul
      (σSq : ℝ)⁻¹).ae_eq (ae_of_all _ fun n ↦ by
        dsimp only [f]; rw [norm_sq_matched_probe (hs l), div_eq_inv_mul])
  have hf_int : ∀ l : Fin L,
      Integrable (fun ω : Fin L → ℝ × ℝ ↦ f l (ω l)) (pilotNoiseMeasure L σSq) := fun l ↦
    ((hf_mem l).comp_measurePreserving (measurePreserving_eval _ l)).integrable one_le_two
  have hsum_both : ∀ t : Finset (Fin L),
      Integrable (fun ω : Fin L → ℝ × ℝ ↦ ∑ l ∈ t, f l (ω l)) (pilotNoiseMeasure L σSq) ∧
        ∫ ω, (∑ l ∈ t, f l (ω l)) ∂(pilotNoiseMeasure L σSq) =
          ∑ l ∈ t, ∫ ω, f l (ω l) ∂(pilotNoiseMeasure L σSq) := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ⟨(hf_int a).add ih.1, by rw [integral_add (hf_int a) ih.1, ih.2]⟩
  have hterm : ∀ l : Fin L,
      ∫ ω, f l (ω l) ∂(pilotNoiseMeasure L σSq) =
        (p * ‖h‖ ^ 2 + (σSq : ℝ)) / (σSq : ℝ) := fun l ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin L ↦ complexGaussianMeasure σSq) l
    have hcomp : ∫ ω, f l (ω l) ∂(pilotNoiseMeasure L σSq) =
        ∫ n, f l n ∂(complexGaussianMeasure σSq) := by
      symm
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        (by rw [hmp.map_eq]; exact (hf_mem l).aestronglyMeasurable)]
      rfl
    rw [hcomp]
    dsimp only [f]
    rw [integral_div, integral_congr_ae (ae_of_all _ fun n ↦ norm_sq_matched_probe (hs l) n),
      integral_norm_sq_add_complexGaussian, norm_sq_signal_term hp.le h (s l) (hs l)]
  unfold gainEstimator
  rw [integral_sub ((hsum_both Finset.univ).1.const_mul _) (integrable_const _),
    integral_const_mul, (hsum_both Finset.univ).2, integral_const, probReal_univ, one_smul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [perProbeSNR_def]
  field_simp [hLR.ne', hNR.ne', hMR.ne', hp.ne', hσR.ne']
  ring

/-- Unbiasedness of `gainEstimator` for the true discrete array gain `arrayGain H wt wr` when
$h = \mathbf{w}_{\mathrm{r}}^H \mathbf{H} \mathbf{w}_{\mathrm{t}}$. -/
theorem expectation_gainEstimator_arrayGain {L N M : ℕ} {p : ℝ} {σSq : ℝ≥0}
    (H : Matrix (Fin M) (Fin N) ℂ) (wt : Fin N → ℂ) (wr : Fin M → ℂ) (s : Fin L → ℂ)
    (hL : 0 < L) (hN : 0 < N) (hM : 0 < M) (hp : 0 < p) (hσ : 0 < σSq)
    (hs : ∀ l : Fin L, ‖s l‖ = 1) :
    ∫ ω, gainEstimator L p N M (σSq : ℝ) (star wr ⬝ᵥ H *ᵥ wt) s ω ∂(pilotNoiseMeasure L σSq) =
      arrayGain H wt wr := by
  rw [expectation_gainEstimator _ s hL hN hM hp hσ hs, arrayGain_eq_dotProduct]

/-- Exact variance of the matched-filter gain estimator (`eq:varG`, `main.tex:1429-1431`):
$\mathrm{Var}(\widehat G) = (2 \gamma G + 1) / (L \gamma^2)$, where
$G = |h|^2 / (NM)$ and $\gamma = p NM / \sigma^2$. -/
theorem variance_gainEstimator {L N M : ℕ} {p : ℝ} {σSq : ℝ≥0} (h : ℂ) (s : Fin L → ℂ)
    (hL : 0 < L) (hN : 0 < N) (hM : 0 < M) (hp : 0 < p) (hσ : 0 < σSq)
    (hs : ∀ l : Fin L, ‖s l‖ = 1) :
    variance (gainEstimator L p N M (σSq : ℝ) h s) (pilotNoiseMeasure L σSq) =
      (2 * perProbeSNR p N M (σSq : ℝ) * (‖h‖ ^ 2 / ((N : ℝ) * (M : ℝ))) + 1) /
        ((L : ℝ) * perProbeSNR p N M (σSq : ℝ) ^ 2) := by
  have hσR : (0 : ℝ) < (σSq : ℝ) := NNReal.coe_pos.mpr hσ
  have hLR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let f : Fin L → (ℝ × ℝ) → ℝ := fun l n ↦
    ‖star (s l) * probeSignal p h (s l) n‖ ^ 2 / (σSq : ℝ)
  have hf_mem : ∀ l : Fin L, MemLp (f l) 2 (complexGaussianMeasure σSq) := fun l ↦
    ((memLp_norm_sq_add_complexGaussian (((Real.sqrt p : ℝ) : ℂ) * h * s l) σSq).const_mul
      (σSq : ℝ)⁻¹).ae_eq (ae_of_all _ fun n ↦ by
        dsimp only [f]; rw [norm_sq_matched_probe (hs l), div_eq_inv_mul])
  have hsum_asm : AEStronglyMeasurable (fun ω : Fin L → ℝ × ℝ ↦ ∑ l : Fin L, f l (ω l))
      (pilotNoiseMeasure L σSq) :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun l _ ↦
      ((hf_mem l).comp_measurePreserving (measurePreserving_eval _ l)).aestronglyMeasurable
  have hv_term : ∀ l : Fin L, variance (f l) (complexGaussianMeasure σSq) =
      (2 * p * ‖h‖ ^ 2 * (σSq : ℝ) + (σSq : ℝ) ^ 2) / (σSq : ℝ) ^ 2 := fun l ↦ by
    rw [show f l = fun n ↦ (σSq : ℝ)⁻¹ *
        ‖(((Real.sqrt p : ℝ) : ℂ) * h * s l) + (n.1 : ℂ) + Complex.I * (n.2 : ℂ)‖ ^ 2 by
          ext n; dsimp only [f]; rw [norm_sq_matched_probe (hs l), div_eq_inv_mul],
      variance_const_mul, variance_norm_sq_add_complexGaussian,
      norm_sq_signal_term hp.le h (s l) (hs l)]
    field_simp [hσR.ne']
  have hv_sum : variance (fun ω : Fin L → ℝ × ℝ ↦ ∑ l : Fin L, f l (ω l))
      (pilotNoiseMeasure L σSq) = ∑ l : Fin L, variance (f l) (complexGaussianMeasure σSq) := by
    have hpi := variance_sum_pi (μ := fun _ : Fin L ↦ complexGaussianMeasure σSq) (X := f) hf_mem
    rwa [show (∑ i : Fin L, fun ω : Fin L → ℝ × ℝ ↦ f i (ω i)) =
      fun ω ↦ ∑ l : Fin L, f l (ω l) by ext ω; simp] at hpi
  change variance (fun ω ↦ (1 / ((L : ℝ) * perProbeSNR p N M (σSq : ℝ))) *
      (∑ l : Fin L, f l (ω l)) - 1 / perProbeSNR p N M (σSq : ℝ)) (pilotNoiseMeasure L σSq) = _
  rw [variance_sub_const (hsum_asm.const_mul _), variance_const_mul, hv_sum]
  simp_rw [hv_term, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [perProbeSNR_def]
  field_simp [hLR.ne', hNR.ne', hMR.ne', hp.ne', hσR.ne']

/-! ### Part 2: Fisher Information, Product Tensorization, `D`-Optimality, and Cramér–Rao -/

/-- Single-probe estimator variance $\mathrm{Var}\widehat G = (2\gamma G + 1)/(L\gamma^2)$
(`eq:varG`). -/
def probeVariance (L : ℕ) (γ G : ℝ) : ℝ := (2 * γ * G + 1) / ((L : ℝ) * γ ^ 2)

theorem probeVariance_def (L : ℕ) (γ G : ℝ) :
    probeVariance L γ G = (2 * γ * G + 1) / ((L : ℝ) * γ ^ 2) := rfl

theorem probeVariance_pos {L : ℕ} {γ G : ℝ} (hL : 0 < L) (hγ : 0 < γ) (hG : 0 ≤ G) :
    0 < probeVariance L γ G := by
  rw [probeVariance_def]
  have hLR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  positivity

/-- Single-probe Fisher information contribution $[\partial_D G]^2 / \mathrm{Var}\widehat G$
(`eq:fim`, `eq:fisher`). -/
def probeFisherTerm (L : ℕ) (γ G dG : ℝ) : ℝ := dG ^ 2 / probeVariance L γ G

theorem probeFisherTerm_def (L : ℕ) (γ G dG : ℝ) :
    probeFisherTerm L γ G dG = dG ^ 2 / probeVariance L γ G := rfl

/-- Closed-form single-probe Fisher information term (`eq:fim`, `main.tex:1499-1500`):
$[\partial_D G]^2 / \mathrm{Var}\widehat G = L \gamma^2 (\partial_D G)^2 / (2\gamma G + 1)$. -/
theorem probeFisherTerm_eq {L : ℕ} {γ G : ℝ} (dG : ℝ) (hL : 0 < L) (hγ : 0 < γ) (hG : 0 ≤ G) :
    probeFisherTerm L γ G dG = (L : ℝ) * γ ^ 2 * dG ^ 2 / (2 * γ * G + 1) := by
  have hLR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hden : 0 < 2 * γ * G + 1 := by positivity
  rw [probeFisherTerm_def, probeVariance_def]
  field_simp [hLR.ne', hγ.ne', hden.ne']

theorem probeFisherTerm_nonneg {L : ℕ} {γ G : ℝ} (dG : ℝ)
    (hL : 0 < L) (hγ : 0 < γ) (hG : 0 ≤ G) :
    0 ≤ probeFisherTerm L γ G dG :=
  div_nonneg (sq_nonneg dG) (probeVariance_pos hL hγ hG).le

theorem probeFisherTerm_pos {L : ℕ} {γ G dG : ℝ}
    (hL : 0 < L) (hγ : 0 < γ) (hG : 0 ≤ G) (hdG : dG ≠ 0) :
    0 < probeFisherTerm L γ G dG :=
  div_pos (sq_pos_of_ne_zero hdG) (probeVariance_pos hL hγ hG)

private lemma gaussianReal_eq_tilted_zero (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal m v = (gaussianReal 0 v).tilted (fun x ↦ (m / (v : ℝ)) * x) := by
  have hvR : (v : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)).ne'
  have hmgf : ∫ x, Real.exp ((m / (v : ℝ)) * x) ∂(gaussianReal 0 v) =
      Real.exp (m ^ 2 / (2 * (v : ℝ))) := by
    have hm := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) (m / (v : ℝ))
    change ∫ x, Real.exp ((m / (v : ℝ)) * x) ∂(gaussianReal 0 v) =
      Real.exp (0 * (m / (v : ℝ)) + (v : ℝ) * (m / (v : ℝ)) ^ 2 / 2) at hm
    rw [hm]; congr 1; field_simp [hvR]; ring
  let g : ℝ → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (Real.exp ((m / (v : ℝ)) * x) / Real.exp (m ^ 2 / (2 * (v : ℝ))))
  rw [Measure.tilted, hmgf, gaussianReal_of_var_ne_zero m hv, gaussianReal_of_var_ne_zero 0 hv]
  change volume.withDensity (gaussianPDF m v) = (volume.withDensity (gaussianPDF 0 v)).withDensity g
  rw [← withDensity_mul volume (measurable_gaussianPDF 0 v) (by dsimp [g]; fun_prop)]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [g]
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1; rw [gaussianPDFReal_def, gaussianPDFReal_def]; dsimp only
  rw [sub_zero, ← Real.exp_sub, mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  congr 2; field_simp [hvR]; ring

/-- Quadratic-mean score of the 1D Gaussian location family `m ↦ gaussianReal m v` (`v ≠ 0`)
at `m₀`, derived from the natural exponential family `hasScoreAt_tilted_mul` and reparametrization
`HasScoreAt.comp_hasDerivAt`, with exact score `x ↦ (x - m₀) / v`. -/
theorem hasScoreAt_gaussianReal_mean (m₀ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∃ u : Lp ℝ 2 (gaussianReal m₀ v),
      InformationTheory.HasScoreAt (fun m : ℝ ↦ gaussianReal m v) m₀ u ∧
      (u : ℝ → ℝ) =ᵐ[gaussianReal m₀ v] (fun x ↦ (x - m₀) / (v : ℝ)) ∧
      ‖u‖ ^ 2 = (v : ℝ)⁻¹ := by
  have hvR : (v : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)).ne'
  let μ₀ := gaussianReal 0 v
  have hmem : m₀ / (v : ℝ) ∈ interior (integrableExpSet id μ₀) := by simp [μ₀]
  have hφ : HasDerivAt (fun m : ℝ ↦ m / (v : ℝ)) ((v : ℝ)⁻¹) m₀ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id m₀).div_const (v : ℝ)
  have hsc_comp :=
    (InformationTheory.hasScoreAt_tilted_mul (μ := μ₀) (X := id) hmem).comp_hasDerivAt
      (φ := fun m : ℝ ↦ m / (v : ℝ)) hφ
  have hfam : (fun m : ℝ ↦ μ₀.tilted ((m / (v : ℝ)) * id ·)) = fun m ↦ gaussianReal m v :=
    funext fun m ↦ (gaussianReal_eq_tilted_zero m hv).symm
  let u : Lp ℝ 2 (gaussianReal m₀ v) := InformationTheory.gaussianLocationScore m₀ v
  have hu_ae := InformationTheory.gaussianLocationScore_ae_eq m₀ v
  have hcgf_deriv : deriv (cgf id μ₀) (m₀ / (v : ℝ)) = m₀ := by
    rw [show cgf id μ₀ = fun t : ℝ ↦ (v : ℝ) * t ^ 2 / 2 from funext fun t ↦ by
        simpa using cgf_gaussianReal (μ := 0) (v := v) (X := id) (p := μ₀) (by simp [μ₀]) t]
    exact ((((hasDerivAt_pow 2 (m₀ / (v : ℝ))).const_mul (v : ℝ)).div_const 2).congr_deriv
      (by norm_num; field_simp [hvR] : (v : ℝ) * (2 * (m₀ / (v : ℝ)) ^ (2 - 1)) / 2 = m₀)).deriv
  have hcast_ae : (((v : ℝ)⁻¹ • InformationTheory.tiltedScore id μ₀ hmem :
        Lp ℝ 2 (μ₀.tilted ((m₀ / (v : ℝ)) * id ·))) : ℝ → ℝ) =ᵐ[μ₀.tilted ((m₀ / (v : ℝ)) * id ·)]
      u := by
    have hu_ae' : (u : ℝ → ℝ) =ᵐ[μ₀.tilted ((m₀ / (v : ℝ)) * id ·)]
        fun x ↦ (x - m₀) / (v : ℝ) := (congrFun hfam m₀).symm ▸ hu_ae
    filter_upwards [Lp.coeFn_smul (v : ℝ)⁻¹ (InformationTheory.tiltedScore id μ₀ hmem),
      InformationTheory.tiltedScore_ae_eq hmem, hu_ae'] with x hsmul htilt hu_x
    rw [hsmul, Pi.smul_apply, smul_eq_mul, htilt, hcgf_deriv, hu_x, id_eq, div_eq_inv_mul]
  refine ⟨u, hsc_comp.congr_nhds (Eventually.of_forall fun m ↦ congrFun hfam m) hcast_ae, hu_ae, ?_⟩
  have h1 := (InformationTheory.hasLocationScore_gaussianReal m₀ hv).toReal_locationFisherInfo
  rw [InformationTheory.locationFisherInfo_gaussianReal, ENNReal.toReal_inv, ENNReal.coe_toReal]
    at h1
  exact h1.symm

/-- Exact Fisher information of the 1D Gaussian location family `m ↦ gaussianReal m v` (`v ≠ 0`):
`fisherInfo (fun m ↦ gaussianReal m v) m₀ = (v : ℝ≥0∞)⁻¹`. -/
theorem fisherInfo_gaussianReal_mean (m₀ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    InformationTheory.fisherInfo (fun m : ℝ ↦ gaussianReal m v) m₀ = (v : ℝ≥0∞)⁻¹ := by
  obtain ⟨u, hsc, _, hnorm⟩ := hasScoreAt_gaussianReal_mean m₀ hv
  rw [hsc.fisherInfo_eq, hnorm,
    ENNReal.ofReal_inv_of_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)),
    ENNReal.ofReal_coe_nnreal]

/-- Direct bridge between `InformationTheory.fisherInfo` and the single-probe Fisher term
(`eq:fim`, `main.tex:1495-1501`): for any differentiable probe gain curve $G : \mathbb{R} \to
\mathbb{R}$ (`HasDerivAt G dG D₀`) with asymptotic Gaussian observation model
$P(D) = \mathcal{N}(G(D), v)$ at variance $v = \mathrm{Var}\widehat G(D_0)$,
`(fisherInfo (fun D ↦ gaussianReal (G D) v) D₀).toReal = probeFisherTerm L γ (G D₀) dG`. -/
theorem toReal_fisherInfo_gaussianReal_comp_hasDerivAt {L : ℕ} {γ D₀ dG : ℝ} {G : ℝ → ℝ}
    (hL : 0 < L) (hγ : 0 < γ) (hG0 : 0 ≤ G D₀) (hG : HasDerivAt G dG D₀) :
    let v : ℝ≥0 := ⟨probeVariance L γ (G D₀), (probeVariance_pos hL hγ hG0).le⟩
    (InformationTheory.fisherInfo (fun D : ℝ ↦ gaussianReal (G D) v) D₀).toReal =
      probeFisherTerm L γ (G D₀) dG := by
  intro v
  have hv_ne : v ≠ 0 := NNReal.coe_ne_zero.mp (probeVariance_pos hL hγ hG0).ne'
  obtain ⟨_, hsc, _, _⟩ := hasScoreAt_gaussianReal_mean (G D₀) hv_ne
  rw [hsc.fisherInfo_comp_hasDerivAt hG, fisherInfo_gaussianReal_mean (G D₀) hv_ne,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg dG), ENNReal.toReal_inv,
    ENNReal.coe_toReal, probeFisherTerm_def, div_eq_mul_inv]
  rfl

/-- Total Fisher information across $K$ independent probes (`eq:fim`, `main.tex:1495-1501`):
$J(D) = \sum_{k=1}^K [\partial_D G_k]^2 / \mathrm{Var}\widehat G_k$. -/
def totalFisherInfo (K L : ℕ) (γ : ℝ) (G dG : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, probeFisherTerm L γ (G k) (dG k)

theorem totalFisherInfo_def (K L : ℕ) (γ : ℝ) (G dG : Fin K → ℝ) :
    totalFisherInfo K L γ G dG = ∑ k : Fin K, probeFisherTerm L γ (G k) (dG k) := rfl

theorem totalFisherInfo_nonneg {K L : ℕ} {γ : ℝ} {G dG : Fin K → ℝ}
    (hL : 0 < L) (hγ : 0 < γ) (hG : ∀ k, 0 ≤ G k) :
    0 ≤ totalFisherInfo K L γ G dG :=
  Finset.sum_nonneg fun k _ ↦ probeFisherTerm_nonneg (dG k) hL hγ (hG k)

theorem totalFisherInfo_pos {K L : ℕ} {γ : ℝ} {G dG : Fin K → ℝ}
    (hL : 0 < L) (hγ : 0 < γ) (hG : ∀ k, 0 ≤ G k) (hne : ∃ k : Fin K, dG k ≠ 0) :
    0 < totalFisherInfo K L γ G dG := by
  obtain ⟨k₀, hk₀⟩ := hne
  exact Finset.sum_pos' (fun k _ ↦ probeFisherTerm_nonneg (dG k) hL hγ (hG k))
    ⟨k₀, Finset.mem_univ k₀, probeFisherTerm_pos hL hγ (hG k₀) hk₀⟩

/-- Closed-form sum formula for `totalFisherInfo` (`eq:fim`, `main.tex:1499-1500`):
$J(D) = L \gamma^2 \sum_{k=1}^K (\partial_D G_k)^2 / (2\gamma G_k + 1)$. -/
theorem totalFisherInfo_eq_mul_sum {K L : ℕ} {γ : ℝ} {G dG : Fin K → ℝ}
    (hL : 0 < L) (hγ : 0 < γ) (hG : ∀ k, 0 ≤ G k) :
    totalFisherInfo K L γ G dG =
      (L : ℝ) * γ ^ 2 * ∑ k : Fin K, dG k ^ 2 / (2 * γ * G k + 1) := by
  rw [totalFisherInfo_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [probeFisherTerm_eq (dG k) hL hγ (hG k), mul_div_assoc]

private lemma hasScoreAt_map_measurableEquiv {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P : ℝ → Measure Ω₁} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : InformationTheory.HasScoreAt P θ u) (e : Ω₁ ≃ᵐ Ω₂) :
    ∃ (w : Lp ℝ 2 ((P θ).map e)), InformationTheory.HasScoreAt (fun t ↦ (P t).map e) θ w ∧
      ‖w‖ = ‖u‖ := by
  have hP₀ : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  have hmp_symm : MeasurePreserving e.symm ((P θ).map e) (P θ) :=
    ⟨e.symm.measurable, by
      rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]⟩
  let w : Lp ℝ 2 ((P θ).map e) := Lp.compMeasurePreserving e.symm hmp_symm u
  have hw_ae := Lp.coeFn_compMeasurePreserving u hmp_symm
  refine ⟨w, InformationTheory.hasScoreAt_iff.mpr ⟨inferInstance, ?_, ?_⟩,
    Lp.norm_compMeasurePreserving u hmp_symm⟩
  · filter_upwards [hP.eventually_isProbabilityMeasure] with t ht
    have : IsProbabilityMeasure (P (θ + t)) := ht; exact inferInstance
  · refine hP.tendsto_dqmRemainderSq.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hP.eventually_isProbabilityMeasure] with t ht
    have : IsProbabilityMeasure (P (θ + t)) := ht
    let Q := P (θ + t); let μ := P θ + Q
    have hmap_add : (P θ).map e + Q.map e = μ.map e := (Measure.map_add (P θ) Q e.measurable).symm
    have hf_meas : AEStronglyMeasurable (fun y ↦ (√(((Q.map e).rnDeriv (μ.map e) y).toReal) -
          √((((P θ).map e).rnDeriv (μ.map e) y).toReal) -
            (t / 2) * w y * √((((P θ).map e).rnDeriv (μ.map e) y).toReal)) ^ 2) (μ.map e) :=
      (hmap_add ▸
        MeasureTheory.integrable_dqmIntegrand ((P θ).map e) (Q.map e) t w).aestronglyMeasurable
    congr 1; rw [MeasureTheory.dqmRemainderSq_def, MeasureTheory.dqmRemainderSq_def]
    change (∫ x, (√((Q.rnDeriv μ x).toReal) - √(((P θ).rnDeriv μ x).toReal) -
        (t / 2) * u x * √(((P θ).rnDeriv μ x).toReal)) ^ 2 ∂μ) =
      ∫ y, (√(((Q.map e).rnDeriv ((P θ).map e + Q.map e) y).toReal) -
        √((((P θ).map e).rnDeriv ((P θ).map e + Q.map e) y).toReal) -
          (t / 2) * w y * √((((P θ).map e).rnDeriv ((P θ).map e + Q.map e) y).toReal)) ^ 2
            ∂((P θ).map e + Q.map e)
    rw [hmap_add, integral_map e.measurable.aemeasurable hf_meas]
    have hw_comp_P : (fun x ↦ w (e x)) =ᵐ[P θ] u := by
      filter_upwards [(ae_map_iff e.measurable.aemeasurable
        (measurableSet_eq_fun w.1.measurable
          (u.1.measurable.comp e.symm.measurable))).mp hw_ae] with x hx
      simpa using hx
    refine integral_congr_ae ?_
    filter_upwards [e.measurableEmbedding.rnDeriv_map (P θ) μ,
      e.measurableEmbedding.rnDeriv_map Q μ,
      Measure.ae_rnDeriv_ne_zero_imp_of_ae μ hw_comp_P] with x hPx hQx hwx
    rw [hPx, hQx]
    by_cases h0 : (P θ).rnDeriv μ x = 0
    · simp [h0]
    · rw [hwx h0]

private lemma hasScoreAt_and_fisherInfo_pi_hetero {Ω : Type*} [MeasurableSpace Ω] :
    ∀ (K : ℕ) (P : Fin K → ℝ → Measure Ω) (θ : ℝ),
      (∀ k : Fin K, ∃ u : Lp ℝ 2 (P k θ), InformationTheory.HasScoreAt (P k) θ u) →
      (∃ w : Lp ℝ 2 (Measure.pi fun k : Fin K ↦ P k θ),
        InformationTheory.HasScoreAt (fun t ↦ Measure.pi fun k : Fin K ↦ P k t) θ w) ∧
      InformationTheory.fisherInfo (fun t ↦ Measure.pi fun k : Fin K ↦ P k t) θ =
        ∑ k : Fin K, InformationTheory.fisherInfo (P k) θ
  | 0, P, θ, _ => by
      have h_fam : (fun _ : ℝ ↦ Measure.dirac (Fin.elim0 : Fin 0 → Ω)) =ᶠ[𝓝 θ]
          fun t ↦ Measure.pi fun k : Fin 0 ↦ P k t :=
        Eventually.of_forall fun t ↦ (Measure.pi_of_empty (fun k : Fin 0 ↦ P k t) Fin.elim0).symm
      refine ⟨⟨_, (InformationTheory.hasScoreAt_congr_nhds h_fam h_fam.self_of_nhds 0).mp
        (InformationTheory.HasScoreAt.const _ θ)⟩, ?_⟩
      rw [← InformationTheory.fisherInfo_congr_nhds h_fam,
        InformationTheory.fisherInfo_const, Finset.univ_eq_empty, Finset.sum_empty]
  | K + 1, P, θ, hP => by
      obtain ⟨⟨w_tail, hw_tail⟩, hfi_tail⟩ := hasScoreAt_and_fisherInfo_pi_hetero K
        (fun k ↦ P k.succ) θ (fun k ↦ hP k.succ)
      obtain ⟨u0, hu0⟩ := hP 0
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ Ω) 0).symm
      obtain ⟨w_map, hw_map, hw_norm⟩ := hasScoreAt_map_measurableEquiv (hu0.prod hw_tail) e
      have hprob_all : ∀ᶠ s in 𝓝 θ, ∀ k : Fin (K + 1), IsProbabilityMeasure (P k s) :=
        Filter.eventually_all.mpr fun k ↦ by
          obtain ⟨_, huk⟩ := hP k; exact huk.eventually_nhds_isProbabilityMeasure
      have h_fam : (fun t ↦ ((P 0 t).prod (Measure.pi fun k : Fin K ↦ P k.succ t)).map e) =ᶠ[𝓝 θ]
          fun t ↦ Measure.pi fun k : Fin (K + 1) ↦ P k t := by
        filter_upwards [hprob_all] with s hs
        have : ∀ k : Fin (K + 1), IsProbabilityMeasure (P k s) := hs
        exact (MeasureTheory.measurePreserving_piFinSuccAbove
          (fun k : Fin (K + 1) ↦ P k s) 0).symm.map_eq
      refine ⟨⟨_, (InformationTheory.hasScoreAt_congr_nhds h_fam h_fam.self_of_nhds w_map).mp
        hw_map⟩, ?_⟩
      rw [← InformationTheory.fisherInfo_congr_nhds h_fam, hw_map.fisherInfo_eq, hw_norm,
        ← (hu0.prod hw_tail).fisherInfo_eq, hu0.fisherInfo_prod hw_tail, hfi_tail,
        Fin.sum_univ_succ]

/-- Exact heterogeneous `Measure.pi` Fisher information bridge (`eq:fim`, `main.tex:1495-1501`):
for $K$ independent probes with differentiable gain curves $G_k : \mathbb{R} \to \mathbb{R}$
(`HasDerivAt (G k) (dG k) D₀`) and asymptotic Gaussian laws
$P_k(D) = \mathcal{N}(G_k(D), v_k)$ with $v_k = \mathrm{Var}\widehat G_k(D_0)$, the
parametric Fisher information of the joint product experiment $\bigotimes_{k=1}^K P_k(D)$ equals
`totalFisherInfo K L γ (fun k ↦ G k D₀) dG`. -/
theorem toReal_fisherInfo_pi_gaussianReal_comp_hasDerivAt {K L : ℕ} {γ D₀ : ℝ}
    {G : Fin K → ℝ → ℝ} {dG : Fin K → ℝ}
    (hL : 0 < L) (hγ : 0 < γ) (hG0 : ∀ k : Fin K, 0 ≤ G k D₀)
    (hG : ∀ k : Fin K, HasDerivAt (G k) (dG k) D₀) :
    let v : Fin K → ℝ≥0 :=
      fun k ↦ ⟨probeVariance L γ (G k D₀), (probeVariance_pos hL hγ (hG0 k)).le⟩
    (InformationTheory.fisherInfo
        (fun D : ℝ ↦ Measure.pi (fun k : Fin K ↦ gaussianReal (G k D) (v k))) D₀).toReal =
      totalFisherInfo K L γ (fun k ↦ G k D₀) dG := by
  intro v
  have hcomp : ∀ k : Fin K, ∃ u : Lp ℝ 2 (gaussianReal (G k D₀) (v k)),
      InformationTheory.HasScoreAt (fun D : ℝ ↦ gaussianReal (G k D) (v k)) D₀ u := fun k ↦ by
    have hv_ne : v k ≠ 0 := NNReal.coe_ne_zero.mp (probeVariance_pos hL hγ (hG0 k)).ne'
    obtain ⟨u, hsc, _, _⟩ := hasScoreAt_gaussianReal_mean (G k D₀) hv_ne
    exact ⟨dG k • u, hsc.comp_hasDerivAt (hG k)⟩
  obtain ⟨_, hfi_sum⟩ := hasScoreAt_and_fisherInfo_pi_hetero K
    (fun k D ↦ gaussianReal (G k D) (v k)) D₀ hcomp
  rw [hfi_sum, ENNReal.toReal_sum (fun k _ ↦ by
    obtain ⟨_, hu⟩ := hcomp k; exact hu.fisherInfo_ne_top), totalFisherInfo_def]
  exact Finset.sum_congr rfl fun k _ ↦
    toReal_fisherInfo_gaussianReal_comp_hasDerivAt hL hγ (hG0 k) (hG k)

/-- Exact additivity of `totalFisherInfo` when appending a $(K+1)$-st probe (`ssec:crb`,
`main.tex:1519-1520`). -/
theorem totalFisherInfo_append (K L : ℕ) (γ : ℝ) (G dG : Fin K → ℝ) (gNew dgNew : ℝ) :
    totalFisherInfo (K + 1) L γ (Fin.snoc G gNew) (Fin.snoc dG dgNew) =
      totalFisherInfo K L γ G dG + probeFisherTerm L γ gNew dgNew := by
  rw [totalFisherInfo_def, totalFisherInfo_def, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- Sequential `D`-optimal probe selection (`eq:fisher`, `main.tex:1514-1520`): among candidate
configurations $c \in \mathcal{C}$, choosing $c^\star$ to maximize the single-probe Fisher term
$[\partial_D G(c)]^2 / \mathrm{Var}\widehat G(c)$ maximizes the updated total Fisher
information $J_{K+1}$. -/
theorem dOptimal_maximizes_totalFisherInfo {ι : Type*} {K L : ℕ} {γ : ℝ}
    (G dG : Fin K → ℝ) (gCand dgCand : ι → ℝ) {cStar : ι}
    (hopt : ∀ c : ι, probeFisherTerm L γ (gCand c) (dgCand c) ≤
      probeFisherTerm L γ (gCand cStar) (dgCand cStar)) :
    ∀ c : ι,
      totalFisherInfo (K + 1) L γ (Fin.snoc G (gCand c)) (Fin.snoc dG (dgCand c)) ≤
        totalFisherInfo (K + 1) L γ (Fin.snoc G (gCand cStar)) (Fin.snoc dG (dgCand cStar)) := by
  intro c; rw [totalFisherInfo_append, totalFisherInfo_append]; exact add_le_add_right (hopt c) _

/-- Sequential `D`-optimal probe selection minimizes the Cramér–Rao lower bound $1 / J_{K+1}$
(`eq:fisher`, `main.tex:1519-1520`). -/
theorem dOptimal_minimizes_cramerRaoBound {ι : Type*} {K L : ℕ} {γ : ℝ}
    (G dG : Fin K → ℝ) (gCand dgCand : ι → ℝ) {cStar : ι}
    (hpos : ∀ c : ι, 0 < totalFisherInfo K L γ G dG + probeFisherTerm L γ (gCand c) (dgCand c))
    (hopt : ∀ c : ι, probeFisherTerm L γ (gCand c) (dgCand c) ≤
      probeFisherTerm L γ (gCand cStar) (dgCand cStar)) :
    ∀ c : ι,
      1 / totalFisherInfo (K + 1) L γ (Fin.snoc G (gCand cStar)) (Fin.snoc dG (dgCand cStar)) ≤
        1 / totalFisherInfo (K + 1) L γ (Fin.snoc G (gCand c)) (Fin.snoc dG (dgCand c)) :=
  fun c ↦ one_div_le_one_div_of_le (by rw [totalFisherInfo_append]; exact hpos c)
    (dOptimal_maximizes_totalFisherInfo G dG gCand dgCand hopt c)

/-- Location Cramér–Rao bound for a Gaussian probe observation (`ssec:crb`): for the asymptotic
Gaussian observation law $\mathcal{N}(G, v)$ at $v = \mathrm{Var}\widehat G > 0$,
`HasLocationScore.one_le_locationFisherInfo_mul_variance` yields $1 \le J(\mathcal{N}(G, v))
\cdot \mathrm{Var}(\mathrm{id})$, attained with equality $J = v^{-1}$. -/
theorem cramerRao_gaussianProbe_location {L : ℕ} {γ G : ℝ}
    (hL : 0 < L) (hγ : 0 < γ) (hG : 0 ≤ G) :
    let v : ℝ≥0 := ⟨probeVariance L γ G, (probeVariance_pos hL hγ hG).le⟩
    let μ : Measure ℝ := gaussianReal G v
    1 ≤ (InformationTheory.locationFisherInfo μ).toReal * variance id μ ∧
      (InformationTheory.locationFisherInfo μ).toReal = (probeVariance L γ G)⁻¹ := by
  intro v μ
  have hv_ne : v ≠ 0 := NNReal.coe_ne_zero.mp (probeVariance_pos hL hγ hG).ne'
  have hloc := InformationTheory.hasLocationScore_gaussianReal G hv_ne
  refine ⟨hloc.one_le_locationFisherInfo_mul_variance
    (memLp_id_gaussianReal' 2 (by norm_num)), ?_⟩
  rw [show μ = gaussianReal G v from rfl, InformationTheory.locationFisherInfo_gaussianReal,
    ENNReal.toReal_inv, ENNReal.coe_toReal]
  rfl

/-- Multi-probe Cramér–Rao lower bound for any regular locally unbiased range estimator
$\widehat D$ from $K$ independent Gaussian probes (`ssec:crb`, `main.tex:1505-1507`):
$1 / J(D_0) \le \mathrm{Var}_{P_{D_0}}(\widehat D)$. -/
theorem cramerRao_unbiased_multiProbe_gaussian {K L : ℕ} {γ D₀ : ℝ}
    {G : Fin K → ℝ → ℝ} {dG : Fin K → ℝ}
    (hL : 0 < L) (hγ : 0 < γ) (hG0 : ∀ k : Fin K, 0 ≤ G k D₀)
    (hG : ∀ k : Fin K, HasDerivAt (G k) (dG k) D₀)
    {Dhat : (Fin K → ℝ) → ℝ} (hDhat_meas : Measurable Dhat)
    (hDhat_lp : ∀ᶠ D in 𝓝 D₀,
      MemLp Dhat 2 (Measure.pi fun k : Fin K ↦
        gaussianReal (G k D)
          ⟨probeVariance L γ (G k D₀), (probeVariance_pos hL hγ (hG0 k)).le⟩))
    (hDhat_cont : ContinuousAt (fun D : ℝ ↦ ∫ x, Dhat x ^ 2 ∂(Measure.pi fun k : Fin K ↦
        gaussianReal (G k D)
          ⟨probeVariance L γ (G k D₀), (probeVariance_pos hL hγ (hG0 k)).le⟩)) D₀)
    (hunb : ∀ᶠ D in 𝓝 D₀, ∫ x, Dhat x ∂(Measure.pi fun k : Fin K ↦
        gaussianReal (G k D)
          ⟨probeVariance L γ (G k D₀), (probeVariance_pos hL hγ (hG0 k)).le⟩) = D) :
    let v : Fin K → ℝ≥0 :=
      fun k ↦ ⟨probeVariance L γ (G k D₀), (probeVariance_pos hL hγ (hG0 k)).le⟩
    1 / totalFisherInfo K L γ (fun k ↦ G k D₀) dG ≤
      variance Dhat (Measure.pi fun k : Fin K ↦ gaussianReal (G k D₀) (v k)) := by
  intro v
  have hcomp : ∀ k : Fin K, ∃ u : Lp ℝ 2 (gaussianReal (G k D₀) (v k)),
      InformationTheory.HasScoreAt (fun D : ℝ ↦ gaussianReal (G k D) (v k)) D₀ u := fun k ↦ by
    have hv_ne : v k ≠ 0 := NNReal.coe_ne_zero.mp (probeVariance_pos hL hγ (hG0 k)).ne'
    obtain ⟨u, hsc, _, _⟩ := hasScoreAt_gaussianReal_mean (G k D₀) hv_ne
    exact ⟨dG k • u, hsc.comp_hasDerivAt (hG k)⟩
  obtain ⟨⟨_, hw⟩, _⟩ := hasScoreAt_and_fisherInfo_pi_hetero K
    (fun k D ↦ gaussianReal (G k D) (v k)) D₀ hcomp
  have hcr := hw.inv_fisherInfo_le_variance_of_unbiased hDhat_meas hDhat_lp hDhat_cont hunb
  rwa [toReal_fisherInfo_pi_gaussianReal_comp_hasDerivAt hL hγ hG0 hG] at hcr

/-! ### Part 3: Noiseless Solvability (`ssec:lever`, `main.tex:1471-1488`) -/

/-- For fixed positive aperture lengths $L_{\mathrm{t}}, L_{\mathrm{r}}$ and wavelength $\lambda$,
the continuous-aperture focusing gain $D \mapsto G_{\mathrm{foc}}(L_{\mathrm{t}} L_{\mathrm{r}} /
(\lambda D))$ is strictly increasing on $(0, \infty)$ (`ssec:lever`). -/
theorem strictMonoOn_focusingGain_of_distance {Lt Lr lam : ℝ}
    (hLt : 0 < Lt) (hLr : 0 < Lr) (hlam : 0 < lam) :
    StrictMonoOn (fun D : ℝ ↦ focusingGain (Lt * Lr / (lam * D))) (Ioi 0) :=
  fun _ hD₁ _ hD₂ hlt ↦ strictAntiOn_focusingGain
    (div_pos (mul_pos hLt hLr) (mul_pos hlam hD₂)).le
    (div_pos (mul_pos hLt hLr) (mul_pos hlam hD₁)).le
    (div_lt_div_of_pos_left (mul_pos hLt hLr) (mul_pos hlam hD₁) (mul_lt_mul_of_pos_left hlt hlam))

/-- Exact noiseless range identifiability (`ssec:lever`, `main.tex:1473-1476`): for fixed positive
$L_{\mathrm{t}}, L_{\mathrm{r}}, \lambda$, two positive ranges $D_1, D_2 > 0$ yield equal
focusing gains if and only if $D_1 = D_2$. Consequently a single noiseless focusing probe (and a
fortiori any probe pair containing it) uniquely determines $D$. -/
theorem noiseless_range_recovery_unique {Lt Lr lam D₁ D₂ : ℝ}
    (hLt : 0 < Lt) (hLr : 0 < Lr) (hlam : 0 < lam) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (heq : focusingGain (Lt * Lr / (lam * D₁)) = focusingGain (Lt * Lr / (lam * D₂))) :
    D₁ = D₂ :=
  (strictMonoOn_focusingGain_of_distance hLt hLr hlam).injOn hD₁ hD₂ heq

/-- Equivalent contrapositive form: distinct positive ranges produce strictly different focusing
gains. -/
theorem focusingGain_ne_of_distance_ne {Lt Lr lam D₁ D₂ : ℝ}
    (hLt : 0 < Lt) (hLr : 0 < Lr) (hlam : 0 < lam) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hne : D₁ ≠ D₂) :
    focusingGain (Lt * Lr / (lam * D₁)) ≠ focusingGain (Lt * Lr / (lam * D₂)) :=
  fun heq ↦ hne (noiseless_range_recovery_unique hLt hLr hlam hD₁ hD₂ heq)

/-! ### Part 4: Algorithm 1 Output Map and Stopping Criterion (`alg:acq`, `main.tex:1438-1469`) -/

/-- Final output map of Algorithm 1 (lines 9–10 of `alg:acq`): given an estimated range
$\widehat D$ and known aperture ratio $\rho = L_{\mathrm{r}} / L_{\mathrm{t}}$, return the
external con-focusing focal-depth pair
$(r_{\mathrm{t}}^\star, r_{\mathrm{r}}^\star) = (\widehat D / (1 - \rho),\, -\rho \widehat D /
(1 - \rho))$. -/
def acqExtConfocalDepths (Dhat ρ : ℝ) : ℝ × ℝ :=
  (Dhat / (1 - ρ), -ρ * (Dhat / (1 - ρ)))

theorem acqExtConfocalDepths_def (Dhat ρ : ℝ) :
    acqExtConfocalDepths Dhat ρ = (Dhat / (1 - ρ), -ρ * (Dhat / (1 - ρ))) := rfl

/-- Algorithm 1 stopping criterion implies the Lemma 2 depth-of-focus condition (`alg:acq` line 8):
if $\sqrt{1 / J} / \widehat D < c_1 / \widehat{\nu}_+$ where $\widehat{\nu}_+ = (L_{\mathrm{t}} +
L_{\mathrm{r}})^2 / (4 \lambda \widehat D)$ is the sum-aperture Fresnel parameter evaluated at
$\widehat D$, and the actual ranging error satisfies $|\widehat D - D| \le \sqrt{1/J}$, then
$\varepsilon = (\widehat D - D) / D$ satisfies the exact Lemma 2 relative error bound
$|\varepsilon| < c_1 / \nu_+$ (with identical absolute error bound
$|\widehat D - D| < 4 c_1 \lambda (D / (L_{\mathrm{t}} + L_{\mathrm{r}}))^2$ whenever
$\widehat D \le D$, and $|\varepsilon| < c_1 (\widehat D / D)^2 / \nu_+$ unconditionally). -/
theorem acqStopping_implies_dof_tolerance (L : LinearApertureLink)
    {Dhat J c₁ : ℝ} (hDhat : 0 < Dhat) (hJ : 0 < J)
    (hstop : Real.sqrt (1 / J) / Dhat <
      c₁ / ((L.txApertureLen + L.rxApertureLen) ^ 2 / (4 * L.wavelength * Dhat)))
    (herr : |Dhat - L.distance| ≤ Real.sqrt (1 / J)) :
    let ε : ℝ := (Dhat - L.distance) / L.distance
    |ε| < c₁ * (Dhat / L.distance) ^ 2 / nuPlus L ∧
      (Dhat ≤ L.distance → |ε| < c₁ / nuPlus L) := by
  intro ε
  have hnu_pos := nuPlus_pos L
  have hnuHat_eq : (L.txApertureLen + L.rxApertureLen) ^ 2 / (4 * L.wavelength * Dhat) =
      nuPlus L * (L.distance / Dhat) := by
    rw [nuPlus_def]; field_simp [L.wavelength_ne_zero, L.distance_ne_zero, hDhat.ne']
  rw [hnuHat_eq] at hstop
  have habs_lt : |Dhat - L.distance| < c₁ * Dhat ^ 2 / (nuPlus L * L.distance) :=
    herr.trans_lt (((div_lt_iff₀ hDhat).mp hstop).trans_eq
      (by field_simp [hnu_pos.ne', L.distance_ne_zero, hDhat.ne']))
  have hε_lt : |ε| < c₁ * (Dhat / L.distance) ^ 2 / nuPlus L := by
    dsimp only [ε]; rw [abs_div, abs_of_pos L.distance_pos, div_lt_iff₀ L.distance_pos]
    exact habs_lt.trans_eq (by field_simp [hnu_pos.ne', L.distance_ne_zero])
  refine ⟨hε_lt, fun hle ↦ hε_lt.trans_le (div_le_div_of_nonneg_right ?_ hnu_pos.le)⟩
  have hrat_le : (Dhat / L.distance) ^ 2 ≤ 1 := by
    have h1 := (div_le_one L.distance_pos).mpr hle
    have h0 := div_nonneg hDhat.le L.distance_nonneg
    nlinarith
  have hc1_pos : 0 < c₁ := (div_pos_iff_of_pos_right (mul_pos hnu_pos (div_pos L.distance_pos
    hDhat))).mp ((div_pos (Real.sqrt_pos.mpr (one_div_pos.mpr hJ)) hDhat).trans hstop)
  nlinarith

/-- Combined stopping-criterion and 3-dB persistence guarantee (`alg:acq` line 8 + Lemma 2):
under the high-Fresnel regime `1679616 ≤ fresnelNumber L`, if Algorithm 1 terminates with
`c₁ = 1 / 200` and `|Dhat - L.distance| ≤ Real.sqrt (1 / J)` (with `Dhat ≤ L.distance`), the
resulting relative error `ε = (Dhat - L.distance) / L.distance` keeps `detunedConfocalGain L ε`
within 3 dB of `confocusingGain (fresnelNumber L)`. -/
theorem acqStopping_implies_within_3dB (L : LinearApertureLink)
    (hNF : 1679616 ≤ fresnelNumber L) {Dhat J : ℝ} (hDhat : 0 < Dhat) (hJ : 0 < J)
    (hle : Dhat ≤ L.distance)
    (hstop : Real.sqrt (1 / J) / Dhat <
      (1 / 200) / ((L.txApertureLen + L.rxApertureLen) ^ 2 / (4 * L.wavelength * Dhat)))
    (herr : |Dhat - L.distance| ≤ Real.sqrt (1 / J)) :
    (1 / 2) * confocusingGain (fresnelNumber L) ≤
      detunedConfocalGain L ((Dhat - L.distance) / L.distance) := by
  have htol := (acqStopping_implies_dof_tolerance L hDhat hJ hstop herr).2 hle
  exact lemma_dof_inner L hNF htol.le

/-- Consistency of Algorithm 1's output pair with the external con-focusing law (`alg:acq` lines
9–10): for a link `Lhat` with estimated range `Lhat.distance` and aperture ratio
`ρ = apertureRatio Lhat ≠ 1`, `acqExtConfocalDepths Lhat.distance (apertureRatio Lhat)` equals
`(extConfocalTxDist Lhat, extConfocalRxDist Lhat)`, lies on the confocal ridge
`omegaDet = 0`, and attains `confocusingGain (fresnelNumber Lhat)` (hence `confocusingGain
(fresnelNumber L)` when `Dhat = L.distance`). -/
theorem acqExtConfocalDepths_eq_extConfocal (Lhat : LinearApertureLink)
    (hρ : apertureRatio Lhat ≠ 1) :
    let pair := acqExtConfocalDepths Lhat.distance (apertureRatio Lhat)
    pair = (extConfocalTxDist Lhat, extConfocalRxDist Lhat) ∧
      pair.1 + pair.2 = Lhat.distance ∧
      omegaDet (fresnelNumber Lhat) (curvatureA Lhat pair.1) (curvatureB Lhat pair.2) = 0 ∧
      continuousGain (fresnelNumber Lhat) (curvatureA Lhat pair.1) (curvatureB Lhat pair.2) 0 0 =
        confocusingGain (fresnelNumber Lhat) := by
  intro pair
  have hpair : pair = (extConfocalTxDist Lhat, extConfocalRxDist Lhat) := by
    dsimp only [pair]
    rw [acqExtConfocalDepths_def, extConfocalTxDist_def, extConfocalRxDist_def]
    ext
    · rfl
    · ring
  refine ⟨hpair, ?_, ?_, ?_⟩
  · rw [hpair]; exact extConfocalTxDist_add_extConfocalRxDist Lhat hρ
  · rw [hpair, curvatureA_extConfocal Lhat hρ, curvatureB_extConfocal Lhat hρ]
    exact omegaDet_extConfocal _
  · rw [hpair, curvatureA_extConfocal Lhat hρ, curvatureB_extConfocal Lhat hρ]
    exact continuousGain_extConfocal_eq_confocal _

/-- Non-degenerate 30 GHz benchmark verification for Section 4 acquisition:
1. Algorithm 1 returns the exact external con-focusing depths `(40, -20)` at the true range
   $D = 20\text{ m}$ (`benchmarkLink30GHz`), attaining `confocusingGain (128 / 125)`.
2. At $L = 16$ pilot symbols, $p = 1$, $N = 64$, $M = 32$, $\sigma^2 = 1$, the per-probe SNR is
   $\gamma = 2048$ and the exact estimator variance at $G = 1/2$ matches `probeVariance`.
3. Noiseless focusing gain strictly separates $D_1 = 10\text{ m}$ from $D_2 = 20\text{ m}$. -/
theorem benchmarkLink30GHz_acquisition_witness :
    acqExtConfocalDepths benchmarkLink30GHz.distance (apertureRatio benchmarkLink30GHz) =
        (40, -20) ∧
      perProbeSNR 1 64 32 1 = 2048 ∧
      probeVariance 16 2048 (1 / 2) = 2049 / 67108864 ∧
      focusingGain (benchmarkLink30GHz.txApertureLen * benchmarkLink30GHz.rxApertureLen /
          (benchmarkLink30GHz.wavelength * 10)) <
        focusingGain (benchmarkLink30GHz.txApertureLen * benchmarkLink30GHz.rxApertureLen /
          (benchmarkLink30GHz.wavelength * 20)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hρ : apertureRatio benchmarkLink30GHz ≠ 1 := by
      rw [benchmarkLink30GHz_apertureRatio]; norm_num
    rw [(acqExtConfocalDepths_eq_extConfocal benchmarkLink30GHz hρ).1,
      benchmarkLink30GHz_extConfocalTxDist, benchmarkLink30GHz_extConfocalRxDist]
  · rw [perProbeSNR_def]; norm_num
  · rw [probeVariance_def]; norm_num
  · exact strictMonoOn_focusingGain_of_distance benchmarkLink30GHz.txApertureLen_pos
      benchmarkLink30GHz.rxApertureLen_pos benchmarkLink30GHz.wavelength_pos
      (by norm_num : (0 : ℝ) < 10) (by norm_num : (0 : ℝ) < 20) (by norm_num : (10 : ℝ) < 20)

end Papers.arxiv_2606_28454

end
