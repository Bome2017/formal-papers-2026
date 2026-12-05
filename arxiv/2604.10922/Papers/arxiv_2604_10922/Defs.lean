module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Milanian, Alex Dytso, Martina
   Cardone, "$\alpha$-Mutual Information for the Gaussian Noise Channel", arXiv:2604.10922 (v3),
   https://arxiv.org/abs/2604.10922. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.Entropy.Euclidean
public import PaperLib.InformationTheory.FisherInformation.StamInequality
public import PaperLib.InformationTheory.Renyi.Differential
public import PaperLib.InformationTheory.Renyi.MutualInformation
public import PaperLib.InformationTheory.FisherInformation.ScoreMatching.Basic
public import PaperLib.Probability.Combinatorics.SubsetSumEntropy
public import PaperLib.Statistics.Bayesian.MeanSquareError
public import PaperLib.Statistics.Bayesian.SmoothedNegentropy
public import PaperLib.Statistics.Bayesian.TiltedChannel
public import TauCeti.MeasureTheory.Measure.Decomposition.Atomic
public import TauCeti.MeasureTheory.Measure.Tilted
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.InformationTheory.FisherInformation.Location
import PaperLib.Statistics.Bayesian.TweedieFreeEnergy
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Channels, Entropies, and Information-Theoretic Definitions (`arXiv:2604.10922v3`)

Shared definitions and canonical carrier bridges for Milanian, Dytso, and Cardone,
*"$\alpha$-Mutual Information for the Gaussian Noise Channel"* (`arXiv:2604.10922v3`), stated
under standard Lean axioms on upstream `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- `Papers.arxiv_2604_10922.closedBallInf`, `Papers.arxiv_2604_10922.uniformQuantizer`:
  closed $\ell_\infty$ ball $\mathcal{B}_\infty(y, \varepsilon) =
  [y - \varepsilon, y + \varepsilon]$ and uniform quantizer
  $\langle x \rangle_m = \lfloor m x \rfloor / m$.
- `Papers.arxiv_2604_10922.renyiBallRatio`, `Papers.arxiv_2604_10922.lowerRenyiInfoDim`,
  `Papers.arxiv_2604_10922.upperRenyiInfoDim`, `Papers.arxiv_2604_10922.HasRenyiInfoDim`:
  Rényi information dimension $d_\alpha(\mathsf{X})$ of order $\alpha > 0$.
- `Papers.arxiv_2604_10922.awgnKernel`, `Papers.arxiv_2604_10922.awgnAlphaMI`,
  `Papers.arxiv_2604_10922.awgnOutputPDF`, `Papers.arxiv_2604_10922.awgnDelta`:
  additive white Gaussian noise channel $\mathsf{Y} = \mathsf{X} + \mathrm{snr}^{-1/2}\mathsf{Z}$,
  Sibson $\alpha$-mutual information $I_\alpha(\mathsf{X}; \mathrm{snr})$, output density
  $f_{\mathsf{Y}}(y; \mathrm{snr})$, and log-normalization shift $\Delta(\alpha, \mathrm{snr})$.
- `Papers.arxiv_2604_10922.tiltedOutputPartition`, `Papers.arxiv_2604_10922.HasTiltedOutputPDF`,
  `Papers.arxiv_2604_10922.tiltedOutputPDF`, `Papers.arxiv_2604_10922.tiltedOutputMeasure`,
  `Papers.arxiv_2604_10922.awgnPosteriorKernel`, `Papers.arxiv_2604_10922.tiltedJointMeasure`,
  `Papers.arxiv_2604_10922.tiltedInputMeasure`:
  Sibson tilted output law $P_{\mathsf{Y}_\alpha}$, posterior kernel, tilted joint law
  $P_{\mathsf{X}_\alpha, \mathsf{Y}_\alpha}$, and tilted input marginal $P_{\mathsf{X}_\alpha}$.
- `Papers.arxiv_2604_10922.uniformNoiseKernel`, `Papers.arxiv_2604_10922.uniformAlphaMI`:
  additive uniform noise channel $\mathsf{Y}_\varepsilon = \mathsf{X} + \varepsilon \mathsf{U}$
  and its $\alpha$-mutual information $I_\alpha(\mathsf{X}; \mathsf{Y}_\varepsilon)$.
- `Papers.arxiv_2604_10922.mmseAlphaENNReal`, `Papers.arxiv_2604_10922.mmseAlpha`,
  `Papers.arxiv_2604_10922.awgnCondVar`, `Papers.arxiv_2604_10922.densityScore`,
  `Papers.arxiv_2604_10922.renyiFisherInfo`:
  tilted minimum mean-square error $\mathrm{mmse}_\alpha(\mathsf{X}; \mathrm{snr})$, pointwise
  conditional variance, score function $\rho_{\mathsf{Y}}$ (paired with upstream
  `InformationTheory.densityFisherInfo`), and Rényi–Fisher information $J_\alpha(\mathsf{X})$.
- `Papers.arxiv_2604_10922.extendedDiffRenyiEntropy`,
  `Papers.arxiv_2604_10922.diffRenyiEntropyMeasure`:
  extended-real (`EReal`) differential Rényi entropy of order $\alpha \in (0, 1) \cup (1, \infty)$
  for densities and Borel measures on $\mathbb{R}$.

## Source correspondence

- `\label{def:ReyniEntropy}` (`ArXiv_Revision_v2.tex:139-150`): reused via
  `InformationTheory.pmfRenyiEntropy` and `InformationTheory.renyiEntropyRV`.
- `\label{def:diff_renyi_entropy}` (`ArXiv_Revision_v2.tex:176-181`): reused via
  `InformationTheory.renyiDiffEntropy`, paired with extended-real `extendedDiffRenyiEntropy` and
  `diffRenyiEntropyMeasure`.
- `\label{def:RDalpha}`, `\label{eq:Def_I}`
  (`ArXiv_Revision_v2.tex:187-207`): reused via `InformationTheory.renyiDiv` and
  `InformationTheory.sibsonMutualInfo`.
- `\label{def:AlphaInfDim}`, `\label{eq:def_dalpha}` (`ArXiv_Revision_v2.tex:227-238`):
  `closedBallInf`, `uniformQuantizer`, `renyiBallRatio`, `lowerRenyiInfoDim`,
  `upperRenyiInfoDim`, `HasRenyiInfoDim`.
- `\label{eq:GaussianChannel}`,
  Remark at `ArXiv_Revision_v2.tex:306-309` (`ArXiv_Revision_v2.tex:271-309`):
  `awgnKernel`, `awgnAlphaMI`, `awgnOutputPDF`, `tiltedOutputPartition`, `HasTiltedOutputPDF`,
  `tiltedOutputPDF`, `tiltedOutputMeasure`, `awgnPosteriorKernel`, `tiltedJointMeasure`,
  `tiltedInputMeasure`, `hasTiltedOutputPDF_one`, `tiltedOutputPDF_one`.
- `\label{eq:UnifoNoiseChannel}` (`ArXiv_Revision_v2.tex:380-386`):
  `uniformNoiseKernel`, `uniformAlphaMI`.
- `\label{eq:MMSE}`,
  `\label{def:Renyi-Fisher}` (`ArXiv_Revision_v2.tex:616-665`):
  `mmseAlphaENNReal`, `mmseAlpha`, `awgnCondVar`, `densityScore`,
  `InformationTheory.densityFisherInfo`, `renyiFisherInfo`.
-/

@[expose] public section

namespace Papers.arxiv_2604_10922

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

/-! ### Closed $\ell_\infty$ Balls, Quantizers, and Discrete Distributions -/

/-- Closed $\ell_\infty$ ball $\mathcal{B}_\infty(y, \varepsilon) = [y - \varepsilon, y +
\varepsilon]$ on $\mathbb{R}$. -/
def closedBallInf (y ε : ℝ) : Set ℝ := Set.Icc (y - ε) (y + ε)

theorem closedBallInf_def (y ε : ℝ) : closedBallInf y ε = Set.Icc (y - ε) (y + ε) := rfl

@[simp]
theorem mem_closedBallInf {x y ε : ℝ} :
    x ∈ closedBallInf y ε ↔ y - ε ≤ x ∧ x ≤ y + ε := Iff.rfl

theorem mem_closedBallInf_iff_abs_le {x y ε : ℝ} :
    x ∈ closedBallInf y ε ↔ |x - y| ≤ ε := by
  rw [mem_closedBallInf, abs_sub_le_iff]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem closedBallInf_symm {x y ε : ℝ} :
    x ∈ closedBallInf y ε ↔ y ∈ closedBallInf x ε := by
  rw [mem_closedBallInf_iff_abs_le, mem_closedBallInf_iff_abs_le, abs_sub_comm]

theorem measurableSet_closedBallInf (y ε : ℝ) : MeasurableSet (closedBallInf y ε) :=
  measurableSet_Icc

theorem closedBallInf_eq_closedBall (y ε : ℝ) :
    closedBallInf y ε = Metric.closedBall y ε := by
  ext x
  rw [mem_closedBallInf_iff_abs_le, Metric.mem_closedBall, Real.dist_eq]

theorem volume_closedBallInf (y ε : ℝ) :
    volume (closedBallInf y ε) = ENNReal.ofReal (2 * ε) := by
  rw [closedBallInf_def, Real.volume_Icc]
  ring_nf

/-- Every point outside a `P`-null set has strictly positive closed-ball mass
`P (closedBallInf x ε) > 0` for `ε > 0`. -/
theorem ae_closedBallInf_pos (P : Measure ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂P, 0 < P (closedBallInf x ε) := by
  rw [ae_iff]
  have hnull : P {x : ℝ | P (closedBallInf x ε) = 0} = 0 := by
    refine MeasureTheory.measure_null_of_locally_null _ fun x hx ↦ ?_
    refine ⟨{z | P (closedBallInf z ε) = 0} ∩ Set.Ioo (x - ε / 2) (x + ε / 2),
      inter_mem_nhdsWithin _ (Ioo_mem_nhds (by linarith) (by linarith)), ?_⟩
    refine measure_mono_null (fun z hz ↦ ?_) hx
    rw [mem_closedBallInf]
    exact ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
  simpa [pos_iff_ne_zero] using hnull

/-- Uniform step-$1/m$ floor quantizer $\langle x \rangle_m = \lfloor m x \rfloor / m$ on
$\mathbb{R}$. -/
def uniformQuantizer (m : ℕ) (x : ℝ) : ℝ := (⌊(m : ℝ) * x⌋ : ℝ) / (m : ℝ)

theorem uniformQuantizer_def (m : ℕ) (x : ℝ) :
    uniformQuantizer m x = (⌊(m : ℝ) * x⌋ : ℝ) / (m : ℝ) := rfl

@[simp]
theorem uniformQuantizer_zero (x : ℝ) : uniformQuantizer 0 x = 0 := by
  simp [uniformQuantizer]

@[simp]
theorem uniformQuantizer_one (x : ℝ) : uniformQuantizer 1 x = (⌊x⌋ : ℝ) := by
  simp [uniformQuantizer]

theorem measurable_uniformQuantizer (m : ℕ) : Measurable (uniformQuantizer m) :=
  ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp
    (Int.measurable_floor.comp (measurable_const.mul measurable_id))).div_const _

/-- Nested floor identity $\lfloor \langle x \rangle_m \rfloor = \lfloor x \rfloor$ for positive
integer $m$. -/
theorem floor_uniformQuantizer {m : ℕ} (hm : 0 < m) (x : ℝ) :
    ⌊uniformQuantizer m x⌋ = ⌊x⌋ := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [uniformQuantizer_def, Int.floor_eq_iff]
  have hfl1 : (⌊(m : ℝ) * x⌋ : ℝ) ≤ (m : ℝ) * x := Int.floor_le ((m : ℝ) * x)
  have hx1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hx2 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  have hlow_int : (m : ℤ) * ⌊x⌋ ≤ ⌊(m : ℝ) * x⌋ :=
    Int.le_floor.mpr (by push_cast; exact mul_le_mul_of_nonneg_left hx1 hmR.le)
  have hupp_int : ⌊(m : ℝ) * x⌋ < (m : ℤ) * (⌊x⌋ + 1) := by
    by_contra hge
    push Not at hge
    have hgeR : ((m : ℤ) * (⌊x⌋ + 1) : ℝ) ≤ (⌊(m : ℝ) * x⌋ : ℝ) := by exact_mod_cast hge
    have : (m : ℝ) * ((⌊x⌋ : ℝ) + 1) ≤ (m : ℝ) * x := by
      calc (m : ℝ) * ((⌊x⌋ : ℝ) + 1) = ((m : ℤ) * (⌊x⌋ + 1) : ℝ) := by push_cast; ring
        _ ≤ (⌊(m : ℝ) * x⌋ : ℝ) := hgeR
        _ ≤ (m : ℝ) * x := hfl1
    linarith [mul_lt_mul_of_pos_left hx2 hmR]
  have hupp_le : ⌊(m : ℝ) * x⌋ ≤ (m : ℤ) * (⌊x⌋ + 1) - 1 := Int.le_sub_one_of_lt hupp_int
  constructor
  · rw [le_div_iff₀ hmR]
    exact_mod_cast (by simpa [mul_comm] using hlow_int : ⌊x⌋ * (m : ℤ) ≤ ⌊(m : ℝ) * x⌋)
  · rw [div_lt_iff₀ hmR]
    have h1 : (⌊(m : ℝ) * x⌋ : ℝ) ≤ (m : ℝ) * ((⌊x⌋ : ℝ) + 1) - 1 := by exact_mod_cast hupp_le
    linarith

/-- Fiber probabilities of any measurable map into a countable space with measurable singletons
sum to `1` under any probability measure. -/
theorem hasSum_fiber_of_countable {Ω E : Type*} [MeasurableSpace Ω] [Countable E]
    [MeasurableSpace E] [MeasurableSingletonClass E] {Y : Ω → E} (hY : Measurable Y)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    HasSum (fun y : E ↦ P {ω | Y ω = y}) 1 := by
  let _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  refine (P.map Y).toPMF.hasSum_coe_one.congr_fun fun y ↦ ?_
  rw [Measure.toPMF_apply, Measure.map_apply hY (measurableSet_singleton y)]
  rfl

/-- `renyiEntropyRV` agrees with `pmfRenyiEntropy` of the pushforward `toPMF` for measurable maps
into countable spaces. -/
theorem renyiEntropyRV_eq_pmfRenyiEntropy_toPMF {Ω E : Type*} [MeasurableSpace Ω] [Countable E]
    [MeasurableSpace E] [MeasurableSingletonClass E] (α : ℝ≥0∞) {Y : Ω → E} (hY : Measurable Y)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    have _ : IsProbabilityMeasure (P.map Y) :=
      (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
    renyiEntropyRV α Y P = pmfRenyiEntropy α (P.map Y).toPMF := by
  let _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hsum := hasSum_fiber_of_countable hY P
  rw [renyiEntropyRV_of_hasSum α hsum]
  congr 1
  ext y
  rw [Measure.toPMF_apply, Measure.map_apply hY (measurableSet_singleton y)]
  rfl

/-- `renyiEntropyRV` of `uniformQuantizer m` ($m > 0$) equals `renyiEntropyRV` of the integer
map $x \mapsto \lfloor m x \rfloor$. -/
theorem renyiEntropyRV_uniformQuantizer_eq {m : ℕ} (hm : 0 < m) (α : ℝ≥0∞) (P : Measure ℝ) :
    renyiEntropyRV α (uniformQuantizer m) P =
      renyiEntropyRV α (fun x : ℝ ↦ ⌊(m : ℝ) * x⌋) P := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hinj : Function.Injective (fun k : ℤ ↦ (k : ℝ) / (m : ℝ)) := by
    intro a b hab
    exact_mod_cast (div_left_inj₀ hmR).mp hab
  exact renyiEntropyRV_comp_of_injective hinj α (fun x : ℝ ↦ ⌊(m : ℝ) * x⌋) P

/-- A Borel probability measure `P` on `ℝ` is purely atomic (`P.diffusePart = 0`) if and only if
its singleton masses sum to `1`. -/
theorem diffusePart_eq_zero_iff_hasSum_singleton (P : Measure ℝ) [IsProbabilityMeasure P] :
    P.diffusePart = 0 ↔ HasSum (fun x : ℝ ↦ P {x}) 1 := by
  have hdecomp := Measure.atomicPart_add_diffusePart P
  constructor
  · intro hdiff
    have hatom : P.atomicPart Set.univ = 1 := by
      have h1 : (P.atomicPart + P.diffusePart) Set.univ = P Set.univ :=
        congrArg (fun μ : Measure ℝ ↦ μ Set.univ) hdecomp
      simpa [hdiff] using h1
    rw [Measure.atomicPart_eq_sum_dirac, Measure.sum_apply _ MeasurableSet.univ] at hatom
    have htsum_sub : (∑' x : P.positiveSingletons, P {(x : ℝ)}) = 1 := by
      simpa using hatom
    have hhas_sub : HasSum (fun x : P.positiveSingletons ↦ P {(x : ℝ)}) 1 :=
      htsum_sub ▸ CompleteLattice.summable.hasSum
    exact (Subtype.val_injective.hasSum_iff fun x hx ↦ by
      rw [Subtype.range_coe] at hx
      by_contra hne
      exact hx ((Measure.mem_positiveSingletons_iff P x).mpr hne)).mp hhas_sub
  · intro hsum
    have htsum : (∑' x : P.positiveSingletons, P {(x : ℝ)}) = 1 := by
      have hsub : HasSum (fun x : P.positiveSingletons ↦ P {(x : ℝ)}) 1 :=
        (Subtype.val_injective.hasSum_iff fun x hx ↦ by
          rw [Subtype.range_coe] at hx
          by_contra hne
          exact hx ((Measure.mem_positiveSingletons_iff P x).mpr hne)).mpr hsum
      exact hsub.tsum_eq
    have hatom : P.atomicPart Set.univ = 1 := by
      rw [Measure.atomicPart_eq_sum_dirac, Measure.sum_apply _ MeasurableSet.univ]
      simpa using htsum
    have huniv : P.atomicPart Set.univ + P.diffusePart Set.univ = 1 := by
      have h1 := congrArg (fun μ : Measure ℝ ↦ μ Set.univ) hdecomp
      simpa using h1
    rw [hatom] at huniv
    have h0 : P.diffusePart Set.univ = 0 :=
      (ENNReal.add_right_inj (by simp : (1 : ℝ≥0∞) ≠ ∞)).mp (by simpa using huniv)
    exact Measure.measure_univ_eq_zero.mp h0

/-! ### Rényi Information Dimension -/

/-- Scale-$\varepsilon$ Rényi ball-mass ratio
$\frac{\log \mathbb{E}[P_{\mathsf{X}}(\mathcal{B}_\infty(\mathsf{X}, \varepsilon))^{\alpha - 1}]}
{(\alpha - 1) \log \varepsilon}$ in `EReal`, extended by continuity at $\alpha = 1$ via
$\frac{\mathbb{E}[-\log P_{\mathsf{X}}(\mathcal{B}_\infty(\mathsf{X}, \varepsilon))]}
{-\log \varepsilon}$. -/
def renyiBallRatio (α : ℝ) (P : Measure ℝ) (ε : ℝ) : EReal :=
  if ε ≤ 0 ∨ ε = 1 then 0
  else if α = 1 then
    (((-Real.log ε)⁻¹ : ℝ) : EReal) *
      ((∫⁻ x, (-ENNReal.log (P (closedBallInf x ε))).toENNReal ∂P : ℝ≥0∞) : EReal)
  else
    ((((α - 1) * Real.log ε)⁻¹ : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, (P (closedBallInf x ε)) ^ (α - 1) ∂P)

theorem renyiBallRatio_def (α : ℝ) (P : Measure ℝ) (ε : ℝ) :
    renyiBallRatio α P ε =
      if ε ≤ 0 ∨ ε = 1 then 0
      else if α = 1 then
        (((-Real.log ε)⁻¹ : ℝ) : EReal) *
          ((∫⁻ x, (-ENNReal.log (P (closedBallInf x ε))).toENNReal ∂P : ℝ≥0∞) : EReal)
      else
        ((((α - 1) * Real.log ε)⁻¹ : ℝ) : EReal) *
          ENNReal.log (∫⁻ x, (P (closedBallInf x ε)) ^ (α - 1) ∂P) := rfl

theorem renyiBallRatio_of_ne_one {α ε : ℝ} (hα : α ≠ 1) (hε0 : 0 < ε) (hε1 : ε ≠ 1)
    (P : Measure ℝ) :
    renyiBallRatio α P ε =
      ((((α - 1) * Real.log ε)⁻¹ : ℝ) : EReal) *
        ENNReal.log (∫⁻ x, (P (closedBallInf x ε)) ^ (α - 1) ∂P) := by
  rw [renyiBallRatio_def]
  have hcond : ¬(ε ≤ 0 ∨ ε = 1) := by push Not; exact ⟨hε0, hε1⟩
  simp [hcond, hα]

theorem renyiBallRatio_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≠ 1) (P : Measure ℝ) :
    renyiBallRatio 1 P ε =
      (((-Real.log ε)⁻¹ : ℝ) : EReal) *
        ((∫⁻ x, (-ENNReal.log (P (closedBallInf x ε))).toENNReal ∂P : ℝ≥0∞) : EReal) := by
  rw [renyiBallRatio_def]
  have hcond : ¬(ε ≤ 0 ∨ ε = 1) := by push Not; exact ⟨hε0, hε1⟩
  simp [hcond]

/-- Lower Rényi information dimension $\underline{d}_\alpha(\mathsf{X}) \in [-\infty, +\infty]$ as
$\liminf_{\varepsilon \downarrow 0}$ of `renyiBallRatio`. -/
def lowerRenyiInfoDim (α : ℝ) (P : Measure ℝ) : EReal :=
  Filter.liminf (renyiBallRatio α P) (𝓝[>] 0)

theorem lowerRenyiInfoDim_def (α : ℝ) (P : Measure ℝ) :
    lowerRenyiInfoDim α P = Filter.liminf (renyiBallRatio α P) (𝓝[>] 0) := rfl

/-- Upper Rényi information dimension $\overline{d}_\alpha(\mathsf{X}) \in [-\infty, +\infty]$ as
$\limsup_{\varepsilon \downarrow 0}$ of `renyiBallRatio`. -/
def upperRenyiInfoDim (α : ℝ) (P : Measure ℝ) : EReal :=
  Filter.limsup (renyiBallRatio α P) (𝓝[>] 0)

theorem upperRenyiInfoDim_def (α : ℝ) (P : Measure ℝ) :
    upperRenyiInfoDim α P = Filter.limsup (renyiBallRatio α P) (𝓝[>] 0) := rfl

/-- Predicate stating that `P` has finite Rényi information dimension $d_\alpha(\mathsf{X}) = d$
of order $\alpha$. -/
def HasRenyiInfoDim (α : ℝ) (P : Measure ℝ) (d : ℝ) : Prop :=
  Tendsto (renyiBallRatio α P) (𝓝[>] 0) (𝓝 (d : EReal))

theorem hasRenyiInfoDim_def (α : ℝ) (P : Measure ℝ) (d : ℝ) :
    HasRenyiInfoDim α P d = Tendsto (renyiBallRatio α P) (𝓝[>] 0) (𝓝 (d : EReal)) := rfl

@[simp]
theorem hasRenyiInfoDim_iff {α : ℝ} {P : Measure ℝ} {d : ℝ} :
    HasRenyiInfoDim α P d ↔ Tendsto (renyiBallRatio α P) (𝓝[>] 0) (𝓝 (d : EReal)) := Iff.rfl

theorem HasRenyiInfoDim.lowerRenyiInfoDim_eq {α : ℝ} {P : Measure ℝ} {d : ℝ}
    (h : HasRenyiInfoDim α P d) : lowerRenyiInfoDim α P = (d : EReal) :=
  h.liminf_eq

theorem HasRenyiInfoDim.upperRenyiInfoDim_eq {α : ℝ} {P : Measure ℝ} {d : ℝ}
    (h : HasRenyiInfoDim α P d) : upperRenyiInfoDim α P = (d : EReal) :=
  h.limsup_eq

theorem hasRenyiInfoDim_of_lower_eq_upper {α : ℝ} {P : Measure ℝ} {d : ℝ}
    (hlo : lowerRenyiInfoDim α P = (d : EReal)) (hup : upperRenyiInfoDim α P = (d : EReal)) :
    HasRenyiInfoDim α P d :=
  tendsto_of_liminf_eq_limsup hlo hup

/-! ### Additive Gaussian Noise Channel, Tilted Distributions, and Uniform Noise Channel -/

/-- Conditional Markov kernel $P_{\mathsf{Y}\mid \mathsf{X}; \mathrm{snr}}$ of the additive white
Gaussian noise channel $\mathsf{Y} = \mathsf{X} + \mathrm{snr}^{-1/2}\mathsf{Z}$ for
$\mathrm{snr} > 0$, defaulting to the noiseless identity kernel `Measure.dirac` when
$\mathrm{snr} \le 0$. -/
def awgnKernel (snr : ℝ) : Kernel ℝ ℝ where
  toFun x := if 0 < snr then gaussianReal x (Real.toNNReal snr⁻¹) else Measure.dirac x
  measurable' := by
    split_ifs with h
    · exact measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)
    · exact Measure.measurable_dirac

theorem awgnKernel_def (snr x : ℝ) :
    awgnKernel snr x =
      if 0 < snr then gaussianReal x (Real.toNNReal snr⁻¹) else Measure.dirac x := rfl

@[simp]
theorem awgnKernel_of_pos {snr : ℝ} (hsnr : 0 < snr) (x : ℝ) :
    awgnKernel snr x = gaussianReal x (Real.toNNReal snr⁻¹) := by
  rw [awgnKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd hsnr h]

@[simp]
theorem awgnKernel_of_nonpos {snr : ℝ} (hsnr : snr ≤ 0) (x : ℝ) :
    awgnKernel snr x = Measure.dirac x := by
  rw [awgnKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hsnr)]

scoped instance instIsMarkovKernelAwgnKernel (snr : ℝ) : IsMarkovKernel (awgnKernel snr) :=
  ⟨fun x ↦ by
    by_cases h : 0 < snr
    · rw [awgnKernel_of_pos h]
      infer_instance
    · rw [awgnKernel_of_nonpos (not_lt.mp h)]
      infer_instance⟩

/-- Sibson $\alpha$-mutual information $I_\alpha(\mathsf{X}; \mathrm{snr}) \in [0, \infty]$ for the
additive white Gaussian noise channel. -/
def awgnAlphaMI (α : ℝ) (P : Measure ℝ) (snr : ℝ) : ℝ≥0∞ :=
  sibsonMutualInfo (ENNReal.ofReal α) P (awgnKernel snr)

theorem awgnAlphaMI_def (α : ℝ) (P : Measure ℝ) (snr : ℝ) :
    awgnAlphaMI α P snr = sibsonMutualInfo (ENNReal.ofReal α) P (awgnKernel snr) := rfl

/-- Output Lebesgue density $f_{\mathsf{Y}}(y; \mathrm{snr}) =
\sqrt{\mathrm{snr}}\,\mathbb{E}[\phi(\sqrt{\mathrm{snr}}(y - \mathsf{X}))]$ of
$\mathsf{Y} = \mathsf{X} + \mathrm{snr}^{-1/2}\mathsf{Z}$, represented canonically via
`ProbabilityTheory.gaussianSmoothedPDF P snr⁻¹ y`. -/
def awgnOutputPDF (P : Measure ℝ) (snr y : ℝ) : ℝ :=
  gaussianSmoothedPDF P snr⁻¹ y

theorem awgnOutputPDF_def (P : Measure ℝ) (snr y : ℝ) :
    awgnOutputPDF P snr y = gaussianSmoothedPDF P snr⁻¹ y := rfl

/-- Equivalence between `awgnOutputPDF` and the scaled standard-normal expectation formula
$\sqrt{\mathrm{snr}}\,\int \phi(\sqrt{\mathrm{snr}}(y - x))\,dP(x)$. -/
theorem awgnOutputPDF_eq_sqrt_mul_integral (P : Measure ℝ) {snr : ℝ} (hsnr : 0 < snr) (y : ℝ) :
    awgnOutputPDF P snr y =
      Real.sqrt snr * ∫ x, gaussianPDFReal 0 1 (Real.sqrt snr * (y - x)) ∂P := by
  have hinv : 0 < snr⁻¹ := inv_pos.mpr hsnr
  rw [awgnOutputPDF_def, gaussianSmoothedPDF_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [gaussianPDFReal_toNNReal_of_pos hinv,
    show (1 : ℝ≥0) = (1 : ℝ).toNNReal by simp,
    gaussianPDFReal_toNNReal_of_pos one_pos]
  have hsq : -(Real.sqrt snr * (y - x) - 0) ^ 2 / (2 * 1) = -(y - x) ^ 2 / (2 * snr⁻¹) := by
    rw [sub_zero, mul_pow, Real.sq_sqrt hsnr.le]
    field_simp [hsnr.ne']
  have hpre : (Real.sqrt (2 * Real.pi * snr⁻¹))⁻¹ =
      Real.sqrt snr * (Real.sqrt (2 * Real.pi * 1))⁻¹ := by
    rw [mul_one, Real.sqrt_mul (by positivity), Real.sqrt_inv, mul_inv]
    field_simp [(Real.sqrt_pos.mpr hsnr).ne']
  rw [hsq, hpre, mul_assoc]

/-- The marginal output measure `(awgnKernel snr) ∘ₘ P` equals the Gaussian convolution
`P ∗ gaussianReal 0 (Real.toNNReal snr⁻¹)`. -/
theorem awgnKernel_comp_eq_conv (P : Measure ℝ) {snr : ℝ} (hsnr : 0 < snr) :
    (awgnKernel snr) ∘ₘ P = P ∗ gaussianReal 0 (Real.toNNReal snr⁻¹) := by
  refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
  rw [Measure.lintegral_bind (awgnKernel snr).measurable.aemeasurable hφ.aemeasurable,
    Measure.lintegral_conv hφ]
  refine lintegral_congr fun x ↦ ?_
  rw [awgnKernel_of_pos hsnr,
    show gaussianReal x (Real.toNNReal snr⁻¹) =
      (gaussianReal 0 (Real.toNNReal snr⁻¹)).map (x + ·) by
      rw [gaussianReal_map_const_add, zero_add],
    lintegral_map hφ (measurable_const_add x)]

/-- The marginal output measure `(awgnKernel snr) ∘ₘ P` has Lebesgue density
`awgnOutputPDF P snr`. -/
theorem awgnKernel_comp_eq_withDensity (P : Measure ℝ) [IsProbabilityMeasure P] {snr : ℝ}
    (hsnr : 0 < snr) :
    (awgnKernel snr) ∘ₘ P =
      volume.withDensity (fun y ↦ ENNReal.ofReal (awgnOutputPDF P snr y)) := by
  rw [awgnKernel_comp_eq_conv P hsnr,
    conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF (inv_pos.mpr hsnr)]
  rfl

/-- Additive log-normalization constant $\Delta(\alpha, \mathrm{snr}) =
\frac{1}{2(1-\alpha)}\log\alpha + \frac{1}{2}\log\mathrm{snr} - \frac{1}{2}\log(2\pi)$. -/
def awgnDelta (α snr : ℝ) : ℝ :=
  (2 * (1 - α))⁻¹ * Real.log α + 2⁻¹ * Real.log snr - 2⁻¹ * Real.log (2 * Real.pi)

theorem awgnDelta_def (α snr : ℝ) :
    awgnDelta α snr =
      (2 * (1 - α))⁻¹ * Real.log α + 2⁻¹ * Real.log snr - 2⁻¹ * Real.log (2 * Real.pi) := rfl

/-- Normalization integral $\int_{\mathbb{R}} f_{\mathsf{Y}}(t; \alpha\,\mathrm{snr})^{1/\alpha}
\,dt$ of the Sibson tilted output density. -/
def tiltedOutputPartition (α : ℝ) (P : Measure ℝ) (snr : ℝ) : ℝ :=
  ∫ t, awgnOutputPDF P (α * snr) t ^ (1 / α)

theorem tiltedOutputPartition_def (α : ℝ) (P : Measure ℝ) (snr : ℝ) :
    tiltedOutputPartition α P snr = ∫ t, awgnOutputPDF P (α * snr) t ^ (1 / α) := rfl

/-- Existence predicate for the Sibson tilted output density $f_{\mathsf{Y}_\alpha}$:
$t \mapsto f_{\mathsf{Y}}(t; \alpha\,\mathrm{snr})^{1/\alpha}$ is Lebesgue integrable with
strictly positive integral. -/
def HasTiltedOutputPDF (α : ℝ) (P : Measure ℝ) (snr : ℝ) : Prop :=
  Integrable (fun t ↦ awgnOutputPDF P (α * snr) t ^ (1 / α)) volume ∧
    0 < tiltedOutputPartition α P snr

theorem hasTiltedOutputPDF_def (α : ℝ) (P : Measure ℝ) (snr : ℝ) :
    HasTiltedOutputPDF α P snr =
      (Integrable (fun t ↦ awgnOutputPDF P (α * snr) t ^ (1 / α)) volume ∧
        0 < tiltedOutputPartition α P snr) := rfl

/-- For any probability measure `P` and `α * snr > 0`, integrability of
`t ↦ awgnOutputPDF P (α * snr) t ^ (1 / α)` automatically implies positivity of
`tiltedOutputPartition α P snr`. -/
theorem hasTiltedOutputPDF_iff_integrable (P : Measure ℝ) [IsProbabilityMeasure P] {α snr : ℝ}
    (hαsnr : 0 < α * snr) :
    HasTiltedOutputPDF α P snr ↔
      Integrable (fun t ↦ awgnOutputPDF P (α * snr) t ^ (1 / α)) volume := by
  rw [hasTiltedOutputPDF_def]
  refine ⟨And.left, fun hint ↦ ⟨hint, ?_⟩⟩
  rw [tiltedOutputPartition_def]
  have hpos : ∀ t, 0 < awgnOutputPDF P (α * snr) t ^ (1 / α) := fun t ↦
    Real.rpow_pos_of_pos (gaussianSmoothedPDF_pos P (inv_pos.mpr hαsnr) t) (1 / α)
  have hsupp : Function.support (fun t ↦ awgnOutputPDF P (α * snr) t ^ (1 / α)) = Set.univ :=
    Set.eq_univ_of_forall fun t ↦ (hpos t).ne'
  refine (integral_pos_iff_support_of_nonneg (fun t ↦ (hpos t).le) hint).mpr ?_
  rw [hsupp]
  simp

/-- Sibson tilted output Lebesgue density
$f_{\mathsf{Y}_\alpha}(y) = \frac{f_{\mathsf{Y}}(y; \alpha\,\mathrm{snr})^{1/\alpha}}
{\int_{\mathbb{R}} f_{\mathsf{Y}}(t; \alpha\,\mathrm{snr})^{1/\alpha}\,dt}$. -/
def tiltedOutputPDF (α : ℝ) (P : Measure ℝ) (snr y : ℝ) : ℝ :=
  awgnOutputPDF P (α * snr) y ^ (1 / α) / tiltedOutputPartition α P snr

theorem tiltedOutputPDF_def (α : ℝ) (P : Measure ℝ) (snr y : ℝ) :
    tiltedOutputPDF α P snr y =
      awgnOutputPDF P (α * snr) y ^ (1 / α) / tiltedOutputPartition α P snr := rfl

/-- Sibson tilted output distribution $P_{\mathsf{Y}_\alpha}$ with Lebesgue density
`tiltedOutputPDF α P snr`. -/
def tiltedOutputMeasure (α : ℝ) (P : Measure ℝ) (snr : ℝ) : Measure ℝ :=
  volume.withDensity (fun y ↦ ENNReal.ofReal (tiltedOutputPDF α P snr y))

theorem tiltedOutputMeasure_def (α : ℝ) (P : Measure ℝ) (snr : ℝ) :
    tiltedOutputMeasure α P snr =
      volume.withDensity (fun y ↦ ENNReal.ofReal (tiltedOutputPDF α P snr y)) := rfl

scoped instance instSFiniteTiltedOutputMeasure (α : ℝ) (P : Measure ℝ) (snr : ℝ) :
    SFinite (tiltedOutputMeasure α P snr) := by
  rw [tiltedOutputMeasure_def]; infer_instance

theorem HasTiltedOutputPDF.tiltedOutputPDF_pos {α : ℝ} {P : Measure ℝ} [IsProbabilityMeasure P]
    {snr : ℝ} (h : HasTiltedOutputPDF α P snr) (hαsnr : 0 < α * snr) (y : ℝ) :
    0 < tiltedOutputPDF α P snr y :=
  div_pos (Real.rpow_pos_of_pos (gaussianSmoothedPDF_pos P (inv_pos.mpr hαsnr) y) _) h.2

theorem HasTiltedOutputPDF.integrable_tiltedOutputPDF {α : ℝ} {P : Measure ℝ} {snr : ℝ}
    (h : HasTiltedOutputPDF α P snr) :
    Integrable (tiltedOutputPDF α P snr) volume :=
  h.1.div_const _

theorem HasTiltedOutputPDF.integral_tiltedOutputPDF_eq_one {α : ℝ} {P : Measure ℝ} {snr : ℝ}
    (h : HasTiltedOutputPDF α P snr) :
    ∫ y, tiltedOutputPDF α P snr y = 1 := by
  simp only [tiltedOutputPDF_def]
  rw [integral_div, ← tiltedOutputPartition_def, div_self h.2.ne']

theorem HasTiltedOutputPDF.isProbabilityMeasure_tiltedOutputMeasure {α : ℝ} {P : Measure ℝ}
    [IsProbabilityMeasure P] {snr : ℝ} (h : HasTiltedOutputPDF α P snr) (hαsnr : 0 < α * snr) :
    IsProbabilityMeasure (tiltedOutputMeasure α P snr) := by
  refine ⟨?_⟩
  rw [tiltedOutputMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.integrable_tiltedOutputPDF
      (ae_of_all _ fun y ↦ (h.tiltedOutputPDF_pos hαsnr y).le),
    h.integral_tiltedOutputPDF_eq_one, ENNReal.ofReal_one]

/-- At $\alpha = 1$ and $\mathrm{snr} > 0$, `HasTiltedOutputPDF` holds unconditionally for every
probability measure `P`. -/
theorem hasTiltedOutputPDF_one (P : Measure ℝ) [IsProbabilityMeasure P] {snr : ℝ}
    (hsnr : 0 < snr) : HasTiltedOutputPDF 1 P snr := by
  have hint : Integrable (fun t ↦ awgnOutputPDF P (1 * snr) t ^ (1 / (1 : ℝ))) volume := by
    simpa [awgnOutputPDF_def] using integrable_gaussianSmoothedPDF P (inv_pos.mpr hsnr)
  exact (hasTiltedOutputPDF_iff_integrable P (by simpa using hsnr)).mpr hint

/-- At $\alpha = 1$ and $\mathrm{snr} > 0$, the Sibson tilted output density coincides with the
channel output density $f_{\mathsf{Y}}(\cdot; \mathrm{snr})$. -/
theorem tiltedOutputPDF_one (P : Measure ℝ) [IsProbabilityMeasure P] {snr : ℝ} (hsnr : 0 < snr)
    (y : ℝ) : tiltedOutputPDF 1 P snr y = awgnOutputPDF P snr y := by
  have hpart : tiltedOutputPartition 1 P snr = 1 := by
    simpa [tiltedOutputPartition_def, awgnOutputPDF_def] using
      integral_gaussianSmoothedPDF_eq_one P (inv_pos.mpr hsnr)
  simp [tiltedOutputPDF_def, hpart]

/-- Posterior Markov kernel $y \mapsto P_{\mathsf{X}\mid \mathsf{Y} = y; \mathrm{snr}}$ of the
additive Gaussian noise channel at signal-to-noise ratio `snr`, implemented canonically via
`ProbabilityTheory.tiltedPosterior P snr (snr * y)`. -/
def awgnPosteriorKernel (P : Measure ℝ) (snr : ℝ) : Kernel ℝ ℝ where
  toFun y := if 0 < snr then tiltedPosterior P snr (snr * y) else P
  measurable' := by
    split_ifs with h
    · simp_rw [tiltedPosterior_def]
      refine Measure.measurable_tilted P ?_
      fun_prop
    · exact measurable_const

theorem awgnPosteriorKernel_def (P : Measure ℝ) (snr y : ℝ) :
    awgnPosteriorKernel P snr y =
      if 0 < snr then tiltedPosterior P snr (snr * y) else P := rfl

@[simp]
theorem awgnPosteriorKernel_of_pos (P : Measure ℝ) {snr : ℝ} (hsnr : 0 < snr) (y : ℝ) :
    awgnPosteriorKernel P snr y = tiltedPosterior P snr (snr * y) := by
  rw [awgnPosteriorKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd hsnr h]

@[simp]
theorem awgnPosteriorKernel_of_nonpos (P : Measure ℝ) {snr : ℝ} (hsnr : snr ≤ 0) (y : ℝ) :
    awgnPosteriorKernel P snr y = P := by
  rw [awgnPosteriorKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hsnr)]

scoped instance instIsMarkovKernelAwgnPosteriorKernel (P : Measure ℝ) [IsProbabilityMeasure P]
    (snr : ℝ) : IsMarkovKernel (awgnPosteriorKernel P snr) :=
  ⟨fun y ↦ by
    by_cases h : 0 < snr
    · rw [awgnPosteriorKernel_of_pos P h]
      exact isProbabilityMeasure_tiltedPosterior P h (snr * y)
    · rw [awgnPosteriorKernel_of_nonpos P (not_lt.mp h)]
      infer_instance⟩

/-- Tilted joint distribution $P_{\mathsf{X}_\alpha, \mathsf{Y}_\alpha}$ on $\mathbb{R} \times
\mathbb{R}$ with $\mathsf{Y}_\alpha$-marginal `tiltedOutputMeasure α P snr` and conditional law
$P_{\mathsf{X}_\alpha \mid \mathsf{Y}_\alpha = y} = P_{\mathsf{X}\mid \mathsf{Y} = y;
\alpha\,\mathrm{snr}}$. -/
def tiltedJointMeasure (α : ℝ) (P : Measure ℝ) (snr : ℝ) : Measure (ℝ × ℝ) :=
  ((tiltedOutputMeasure α P snr) ⊗ₘ (awgnPosteriorKernel P (α * snr))).map Prod.swap

theorem tiltedJointMeasure_def (α : ℝ) (P : Measure ℝ) (snr : ℝ) :
    tiltedJointMeasure α P snr =
      ((tiltedOutputMeasure α P snr) ⊗ₘ (awgnPosteriorKernel P (α * snr))).map Prod.swap := rfl

/-- Marginal distribution $P_{\mathsf{X}_\alpha}$ of $\mathsf{X}_\alpha$ under
`tiltedJointMeasure`. -/
def tiltedInputMeasure (α : ℝ) (P : Measure ℝ) (snr : ℝ) : Measure ℝ :=
  (tiltedJointMeasure α P snr).map Prod.fst

theorem tiltedInputMeasure_def (α : ℝ) (P : Measure ℝ) (snr : ℝ) :
    tiltedInputMeasure α P snr = (tiltedJointMeasure α P snr).map Prod.fst := rfl

/-- Density representation of `tiltedJointMeasure` with respect to `P.prod volume`:
$dP_{\mathsf{X}_\alpha, \mathsf{Y}_\alpha}(x, y) = f_{\mathsf{Y}\mid \mathsf{X};
\alpha\,\mathrm{snr}}(y\mid x) \frac{f_{\mathsf{Y}_\alpha}(y)}{f_{\mathsf{Y}}(y;
\alpha\,\mathrm{snr})}\,dP_{\mathsf{X}}(x)\,dy$. -/
theorem tiltedJointMeasure_eq_withDensity (P : Measure ℝ) [IsProbabilityMeasure P] {α snr : ℝ}
    (hαsnr : 0 < α * snr) :
    tiltedJointMeasure α P snr =
      (P.prod volume).withDensity fun p : ℝ × ℝ ↦
        ENNReal.ofReal
          (gaussianPDFReal p.1 (Real.toNNReal (α * snr)⁻¹) p.2 *
            (tiltedOutputPDF α P snr p.2 / awgnOutputPDF P (α * snr) p.2)) := by
  have hinv : 0 < (α * snr)⁻¹ := inv_pos.mpr hαsnr
  have hm_smooth : Measurable (gaussianSmoothedPDF P (α * snr)⁻¹) :=
    (continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_gaussianSmoothedPDF P hinv y).continuousAt).measurable
  have hm_fy : Measurable (fun y ↦ ENNReal.ofReal (tiltedOutputPDF α P snr y)) := by
    unfold tiltedOutputPDF awgnOutputPDF
    exact ENNReal.measurable_ofReal.comp ((hm_smooth.pow_const (1 / α)).div_const _)
  have hmeas_dens : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal
        (gaussianPDFReal p.1 (Real.toNNReal (α * snr)⁻¹) p.2 *
          (tiltedOutputPDF α P snr p.2 / awgnOutputPDF P (α * snr) p.2)) := by
    unfold tiltedOutputPDF awgnOutputPDF
    have hm1 : Measurable fun p : ℝ × ℝ ↦
        gaussianPDFReal p.1 (Real.toNNReal (α * snr)⁻¹) p.2 := by
      have : (fun p : ℝ × ℝ ↦ gaussianPDFReal p.1 (Real.toNNReal (α * snr)⁻¹) p.2) =
          fun p : ℝ × ℝ ↦ (Real.sqrt (2 * Real.pi * (α * snr)⁻¹))⁻¹ *
            Real.exp (-(p.2 - p.1) ^ 2 / (2 * (α * snr)⁻¹)) := by
        ext p; exact gaussianPDFReal_toNNReal_of_pos hinv p.1 p.2
      rw [this]; fun_prop
    exact ENNReal.measurable_ofReal.comp
      (hm1.mul ((((hm_smooth.comp measurable_snd).pow_const (1 / α)).div_const _).div
        (hm_smooth.comp measurable_snd)))
  ext s hs
  rw [tiltedJointMeasure_def, Measure.map_apply measurable_swap hs,
    Measure.compProd_apply (measurable_swap hs), withDensity_apply _ hs]
  have hpost_eq : ∀ y : ℝ, ∀ t : Set ℝ, MeasurableSet t →
      awgnPosteriorKernel P (α * snr) y t =
        ∫⁻ x in t, ENNReal.ofReal
          (gaussianPDFReal x (Real.toNNReal (α * snr)⁻¹) y /
            awgnOutputPDF P (α * snr) y) ∂P := by
    intro y t ht
    rw [awgnPosteriorKernel_of_pos P hαsnr, tiltedPosterior_def, MeasureTheory.tilted_apply' P _ ht]
    refine setLIntegral_congr_fun ht fun x _ ↦ ?_
    congr 1
    rw [awgnOutputPDF_def, gaussianSmoothedPDF_eq_mul_tiltedPartitionZ P hinv y,
      inv_inv, div_inv_eq_mul, mul_comm y (α * snr),
      gaussianPDFReal_toNNReal_of_pos hinv x y,
      gaussianPDFReal_toNNReal_of_pos hinv 0 y]
    have hZpos : 0 < tiltedPartitionZ P (α * snr) (α * snr * y) :=
      tiltedPartitionZ_pos_of_pos P hαsnr (α * snr * y)
    have h0pos : 0 < (Real.sqrt (2 * Real.pi * (α * snr)⁻¹))⁻¹ *
        Real.exp (-(y - 0) ^ 2 / (2 * (α * snr)⁻¹)) := by positivity
    have hexp : -(y - x) ^ 2 / (2 * (α * snr)⁻¹) =
        -(y - 0) ^ 2 / (2 * (α * snr)⁻¹) + (α * snr * y * x - α * snr * x ^ 2 / 2) := by
      field_simp [hαsnr.ne']
      ring
    rw [hexp, Real.exp_add, ← tiltedPartitionZ_def]
    field_simp [h0pos.ne', hZpos.ne']
  rw [tiltedOutputMeasure_def,
    lintegral_withDensity_eq_lintegral_mul₀ hm_fy.aemeasurable
      (Kernel.measurable_kernel_prodMk_left (measurable_swap hs)).aemeasurable]
  have hprod : ∫⁻ p in s, ENNReal.ofReal
        (gaussianPDFReal p.1 (Real.toNNReal (α * snr)⁻¹) p.2 *
          (tiltedOutputPDF α P snr p.2 / awgnOutputPDF P (α * snr) p.2)) ∂(P.prod volume) =
      ∫⁻ y, ∫⁻ x, s.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal
        (gaussianPDFReal p.1 (Real.toNNReal (α * snr)⁻¹) p.2 *
          (tiltedOutputPDF α P snr p.2 / awgnOutputPDF P (α * snr) p.2))) (x, y) ∂P ∂volume := by
    rw [← lintegral_indicator hs, lintegral_prod_symm _ (hmeas_dens.indicator hs).aemeasurable]
  rw [hprod]
  refine lintegral_congr fun y ↦ ?_
  dsimp only [Pi.mul_apply]
  have hsy : MeasurableSet {x : ℝ | (x, y) ∈ s} := measurable_prodMk_right hs
  have hpre : Prod.mk y ⁻¹' (Prod.swap ⁻¹' s) = {x : ℝ | (x, y) ∈ s} := rfl
  rw [hpre, hpost_eq y _ hsy, ← lintegral_const_mul _ (by
      have hm1 : Measurable fun x : ℝ ↦ gaussianPDFReal x (Real.toNNReal (α * snr)⁻¹) y := by
        have : (fun x : ℝ ↦ gaussianPDFReal x (Real.toNNReal (α * snr)⁻¹) y) =
            fun x : ℝ ↦ (Real.sqrt (2 * Real.pi * (α * snr)⁻¹))⁻¹ *
              Real.exp (-(y - x) ^ 2 / (2 * (α * snr)⁻¹)) := by
          ext x; exact gaussianPDFReal_toNNReal_of_pos hinv x y
        rw [this]; fun_prop
      exact ENNReal.measurable_ofReal.comp (hm1.div_const _)),
    ← lintegral_indicator hsy]
  refine lintegral_congr fun x ↦ ?_
  by_cases hxy : (x, y) ∈ s
  · have hmem : x ∈ {z : ℝ | (z, y) ∈ s} := hxy
    have hfy_nn : 0 ≤ tiltedOutputPDF α P snr y := by
      unfold tiltedOutputPDF tiltedOutputPartition awgnOutputPDF
      exact div_nonneg
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ gaussianPDFReal_nonneg _ _ _) _)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg
          (integral_nonneg fun _ ↦ gaussianPDFReal_nonneg _ _ _) _)
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hxy, ← ENNReal.ofReal_mul hfy_nn]
    congr 1
    ring
  · have hnot : x ∉ {z : ℝ | (z, y) ∈ s} := hxy
    rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hxy]

/-- Conditional Markov kernel of the additive uniform noise channel
$\mathsf{Y}_\varepsilon = \mathsf{X} + \varepsilon \mathsf{U}$ with
$\mathsf{U} \sim \mathrm{Unif}(-1/2, 1/2)$. -/
def uniformNoiseKernel (ε : ℝ) : Kernel ℝ ℝ where
  toFun x := if 0 < ε then TauCeti.Probability.uniformMeasure (x - ε / 2) (x + ε / 2)
    else Measure.dirac x
  measurable' := by
    split_ifs with h
    · exact TauCeti.Probability.measurable_uniformMeasure.comp
        ((measurable_id.sub measurable_const).prodMk (measurable_id.add measurable_const))
    · exact Measure.measurable_dirac

theorem uniformNoiseKernel_def (ε x : ℝ) :
    uniformNoiseKernel ε x =
      if 0 < ε then TauCeti.Probability.uniformMeasure (x - ε / 2) (x + ε / 2)
      else Measure.dirac x := rfl

@[simp]
theorem uniformNoiseKernel_of_pos {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    uniformNoiseKernel ε x = TauCeti.Probability.uniformMeasure (x - ε / 2) (x + ε / 2) := by
  rw [uniformNoiseKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd hε h]

@[simp]
theorem uniformNoiseKernel_of_nonpos {ε : ℝ} (hε : ε ≤ 0) (x : ℝ) :
    uniformNoiseKernel ε x = Measure.dirac x := by
  rw [uniformNoiseKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hε)]

scoped instance instIsMarkovKernelUniformNoiseKernel (ε : ℝ) :
    IsMarkovKernel (uniformNoiseKernel ε) :=
  ⟨fun x ↦ by
    by_cases h : 0 < ε
    · rw [uniformNoiseKernel_of_pos h]
      exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
    · rw [uniformNoiseKernel_of_nonpos (not_lt.mp h)]
      infer_instance⟩

/-- Sibson $\alpha$-mutual information $I_\alpha(\mathsf{X}; \mathsf{Y}_\varepsilon)$ for the
additive uniform noise channel. -/
def uniformAlphaMI (α : ℝ) (P : Measure ℝ) (ε : ℝ) : ℝ≥0∞ :=
  sibsonMutualInfo (ENNReal.ofReal α) P (uniformNoiseKernel ε)

theorem uniformAlphaMI_def (α : ℝ) (P : Measure ℝ) (ε : ℝ) :
    uniformAlphaMI α P ε = sibsonMutualInfo (ENNReal.ofReal α) P (uniformNoiseKernel ε) := rfl

/-! ### Tilted MMSE, Score Function, and Rényi–Fisher Information -/

/-- Extended-real minimum mean-square error $\mathrm{mmse}(\mathsf{X}_\alpha \mid
\mathsf{Y}_\alpha) = \inf_{g\text{ measurable}} \mathbb{E}[(\mathsf{X}_\alpha -
g(\mathsf{Y}_\alpha))^2] \in [0, \infty]$ under `tiltedJointMeasure α P snr`. -/
def mmseAlphaENNReal (α : ℝ) (P : Measure ℝ) (snr : ℝ) : ℝ≥0∞ :=
  ⨅ (g : ℝ → ℝ) (_ : Measurable g),
    ∫⁻ p, ENNReal.ofReal ((p.1 - g p.2) ^ 2) ∂tiltedJointMeasure α P snr

theorem mmseAlphaENNReal_def (α : ℝ) (P : Measure ℝ) (snr : ℝ) :
    mmseAlphaENNReal α P snr =
      ⨅ (g : ℝ → ℝ) (_ : Measurable g),
        ∫⁻ p, ENNReal.ofReal ((p.1 - g p.2) ^ 2) ∂tiltedJointMeasure α P snr := rfl

/-- Real-valued tilted minimum mean-square error $\mathrm{mmse}_\alpha(\mathsf{X}; \mathrm{snr}) =
\mathrm{mmse}(\mathsf{X}_\alpha \mid \mathsf{Y}_\alpha)$. -/
def mmseAlpha (α : ℝ) (P : Measure ℝ) (snr : ℝ) : ℝ :=
  (mmseAlphaENNReal α P snr).toReal

theorem mmseAlpha_def (α : ℝ) (P : Measure ℝ) (snr : ℝ) :
    mmseAlpha α P snr = (mmseAlphaENNReal α P snr).toReal := rfl

theorem mmseAlpha_nonneg (α : ℝ) (P : Measure ℝ) (snr : ℝ) : 0 ≤ mmseAlpha α P snr :=
  ENNReal.toReal_nonneg

/-- Pointwise conditional variance $\mathrm{Var}(\mathsf{X} \mid \mathsf{Y} = y; \mathrm{snr})$
under `tiltedPosterior P snr (snr * y)`. -/
def awgnCondVar (P : Measure ℝ) (snr y : ℝ) : ℝ :=
  ∫ x, (x - tiltedPosteriorMean P snr (snr * y)) ^ 2 ∂tiltedPosterior P snr (snr * y)

theorem awgnCondVar_def (P : Measure ℝ) (snr y : ℝ) :
    awgnCondVar P snr y =
      ∫ x, (x - tiltedPosteriorMean P snr (snr * y)) ^ 2 ∂tiltedPosterior P snr (snr * y) := rfl

theorem awgnCondVar_nonneg (P : Measure ℝ) (snr y : ℝ) : 0 ≤ awgnCondVar P snr y :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Exact conditional-variance representation of `mmseAlphaENNReal`: the Bayes estimator
$y \mapsto \mathbb{E}[\mathsf{X}\mid \mathsf{Y} = y; \alpha\,\mathrm{snr}]$ attains the infimum
`mmseAlphaENNReal α P snr = ∫⁻ y, awgnCondVar P (α * snr) y ∂tiltedOutputMeasure α P snr` for
every probability measure `P` and `α * snr > 0`, without requiring
$\mathbb{E}[\mathsf{X}_\alpha^2] < \infty$. -/
theorem mmseAlphaENNReal_eq_lintegral_awgnCondVar (P : Measure ℝ) [IsProbabilityMeasure P]
    {α snr : ℝ} (hαsnr : 0 < α * snr) :
    mmseAlphaENNReal α P snr =
      ∫⁻ y, ENNReal.ofReal (awgnCondVar P (α * snr) y) ∂tiltedOutputMeasure α P snr := by
  let t := α * snr
  let m : ℝ → ℝ := fun y ↦ tiltedPosteriorMean P t (t * y)
  have hm_meas : Measurable m := by
    simp_rw [m, tiltedPosteriorMean_def, tiltedPartitionZ_def]
    have hc1 : Continuous fun p : ℝ × ℝ ↦
        p.1 * Real.exp (t * p.2 * p.1 - t * p.1 ^ 2 / 2) := by fun_prop
    have hc2 : Continuous fun p : ℝ × ℝ ↦
        Real.exp (t * p.2 * p.1 - t * p.1 ^ 2 / 2) := by fun_prop
    exact hc1.stronglyMeasurable.integral_prod_left.measurable.div
      hc2.stronglyMeasurable.integral_prod_left.measurable
  have hdecomp : ∀ (g : ℝ → ℝ), Measurable g →
      ∫⁻ p, ENNReal.ofReal ((p.1 - g p.2) ^ 2) ∂tiltedJointMeasure α P snr =
        ∫⁻ y, (ENNReal.ofReal (awgnCondVar P t y) + ENNReal.ofReal ((m y - g y) ^ 2))
          ∂tiltedOutputMeasure α P snr := by
    intro g hg
    have hf_meas : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal ((p.1 - g p.2) ^ 2) :=
      ENNReal.measurable_ofReal.comp ((measurable_fst.sub (hg.comp measurable_snd)).pow_const 2)
    have hf_swap_meas : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal ((p.2 - g p.1) ^ 2) :=
      ENNReal.measurable_ofReal.comp ((measurable_snd.sub (hg.comp measurable_fst)).pow_const 2)
    rw [tiltedJointMeasure_def, lintegral_map hf_meas measurable_swap]
    change ∫⁻ p, ENNReal.ofReal ((p.2 - g p.1) ^ 2)
        ∂(tiltedOutputMeasure α P snr ⊗ₘ awgnPosteriorKernel P (α * snr)) = _
    rw [Measure.lintegral_compProd hf_swap_meas]
    refine lintegral_congr fun y ↦ ?_
    rw [awgnPosteriorKernel_of_pos P hαsnr]
    let _ : IsProbabilityMeasure (tiltedPosterior P t (t * y)) :=
      isProbabilityMeasure_tiltedPosterior P hαsnr (t * y)
    have hint1 : Integrable (fun x : ℝ ↦ x) (tiltedPosterior P t (t * y)) := by
      rw [tiltedPosterior_def,
        MeasureTheory.integrable_tilted_iff (integrable_exp_tilted P hαsnr (t * y))]
      simpa [mul_comm] using integrable_mul_exp_tilted P hαsnr (t * y)
    have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) (tiltedPosterior P t (t * y)) := by
      rw [tiltedPosterior_def,
        MeasureTheory.integrable_tilted_iff (integrable_exp_tilted P hαsnr (t * y))]
      simpa [mul_comm] using integrable_pow_mul_exp_tilted P hαsnr (t * y) 2
    have hsub_int : Integrable (fun x : ℝ ↦ (x - g y) ^ 2) (tiltedPosterior P t (t * y)) := by
      have : (fun x : ℝ ↦ (x - g y) ^ 2) =
          fun x ↦ x ^ 2 - 2 * g y * x + g y ^ 2 := by ext x; ring
      rw [this]
      exact (hint2.sub (hint1.const_mul _)).add (integrable_const _)
    have hvar_int : Integrable (fun x : ℝ ↦ (x - m y) ^ 2) (tiltedPosterior P t (t * y)) := by
      have : (fun x : ℝ ↦ (x - m y) ^ 2) =
          fun x ↦ x ^ 2 - 2 * m y * x + m y ^ 2 := by ext x; ring
      rw [this]
      exact (hint2.sub (hint1.const_mul _)).add (integrable_const _)
    have hcross_int : Integrable (fun x : ℝ ↦ 2 * (m y - g y) * (x - m y))
        (tiltedPosterior P t (t * y)) :=
      (hint1.sub (integrable_const _)).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hsub_int (ae_of_all _ fun _ ↦ sq_nonneg _),
      ← ENNReal.ofReal_add (awgnCondVar_nonneg P t y) (sq_nonneg _)]
    congr 1
    have hvc : Integrable (fun x ↦ (x - m y) ^ 2 + 2 * (m y - g y) * (x - m y))
        (tiltedPosterior P t (t * y)) := hvar_int.add hcross_int
    have hsplit1 : ∫ x, (x - g y) ^ 2 ∂tiltedPosterior P t (t * y) =
        (∫ x, (x - m y) ^ 2 ∂tiltedPosterior P t (t * y) +
          ∫ x, 2 * (m y - g y) * (x - m y) ∂tiltedPosterior P t (t * y)) +
          ∫ _, (m y - g y) ^ 2 ∂tiltedPosterior P t (t * y) := by
      rw [← integral_add hvar_int hcross_int, ← integral_add hvc (integrable_const _)]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    rw [hsplit1, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_sub hint1 (integrable_const _),
      integral_const, probReal_univ, one_smul,
      integral_id_tiltedPosterior P t (t * y), sub_self, mul_zero, add_zero]
    rfl
  rw [mmseAlphaENNReal_def]
  refine le_antisymm ?_ ?_
  · refine iInf₂_le_of_le m hm_meas ?_
    rw [hdecomp m hm_meas]
    simp [t]
  · refine le_iInf₂ fun g hg ↦ ?_
    rw [hdecomp g hg]
    exact lintegral_mono fun y ↦ le_self_add

/-- Pointwise logarithmic derivative (score function)
$\rho_{\mathsf{Y}}(y) = \frac{d}{dy}\log f_{\mathsf{Y}}(y)$ of a real density, reusing
`InformationTheory.densityScore`. -/
abbrev densityScore (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  PaperLib.InformationTheory.densityScore f y

theorem densityScore_def (f : ℝ → ℝ) (y : ℝ) :
    densityScore f y = deriv (fun t ↦ Real.log (f t)) y := by
  simp [PaperLib.InformationTheory.densityScore_apply, gradient_eq_deriv]

theorem densityScore_eq_deriv_div {f : ℝ → ℝ} {y : ℝ} (hf : DifferentiableAt ℝ f y)
    (hpos : 0 < f y) : densityScore f y = deriv f y / f y := by
  rw [densityScore_def, (hf.hasDerivAt.log hpos.ne').deriv]

/-- Pointwise identity `densityFisherInfo f = ∫ y, densityScore f y ^ 2 * f y` on `ℝ`, connecting
upstream `InformationTheory.densityFisherInfo` to the 1D score function `densityScore`. -/
theorem densityFisherInfo_eq_integral_densityScore_sq (f : ℝ → ℝ) :
    densityFisherInfo f = ∫ y, densityScore f y ^ 2 * f y := by
  rw [densityFisherInfo_def]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [densityScore_def, ← toSpanSingleton_deriv, ContinuousLinearMap.norm_toSpanSingleton,
    Real.norm_eq_abs, sq_abs, mul_comm]

/-- Bridge from `InformationTheory.densityFisherInfo` to `InformationTheory.locationFisherInfo` on
differentiable strictly positive probability densities on `ℝ`. -/
theorem ofReal_densityFisherInfo_eq_locationFisherInfo {f : ℝ → ℝ} (hf_diff : Differentiable ℝ f)
    (hf_pos : ∀ y, 0 < f y) (hf_mass : ∫ y, f y = 1) (hf'_int : Integrable (deriv f) volume)
    (hJ_int : Integrable (fun y ↦ deriv f y ^ 2 / f y) volume) :
    ENNReal.ofReal (densityFisherInfo f) =
      locationFisherInfo (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) := by
  have heq : (fun y ↦ densityScore f y ^ 2 * f y) = fun y ↦ deriv f y ^ 2 / f y := by
    ext y
    rw [densityScore_eq_deriv_div (hf_diff y) (hf_pos y)]
    field_simp [(hf_pos y).ne']
  rw [densityFisherInfo_eq_integral_densityScore_sq, heq,
    locationFisherInfo_withDensity_of_differentiable hf_diff (fun y ↦ (hf_pos y).le) hf_mass
      hf'_int hJ_int]

/-- Rényi–Fisher information $J_\alpha(\mathsf{X}) = \alpha \frac{\int_{\mathbb{R}}
|f'_{\mathsf{X}}(x)|^2 f_{\mathsf{X}}(x)^{\alpha - 2}\,dx}{\int_{\mathbb{R}}
f_{\mathsf{X}}(x)^\alpha\,dx}$. -/
def renyiFisherInfo (α : ℝ) (f : ℝ → ℝ) : ℝ :=
  α * (∫ x, deriv f x ^ 2 * f x ^ (α - 2)) / ∫ x, f x ^ α

theorem renyiFisherInfo_def (α : ℝ) (f : ℝ → ℝ) :
    renyiFisherInfo α f = α * (∫ x, deriv f x ^ 2 * f x ^ (α - 2)) / ∫ x, f x ^ α := rfl

/-! ### Extended-Real Differential Rényi Entropy on $\mathbb{R}$ -/

/-- Extended-real differential Rényi entropy $h_\alpha(f) \in [-\infty, +\infty]$ (`EReal`) for a
real-valued density $f : \mathbb{R} \to \mathbb{R}$ and order $\alpha \in [0, \infty]$. -/
def extendedDiffRenyiEntropy (α : ℝ≥0∞) (f : ℝ → ℝ) : EReal :=
  if α = 0 then ENNReal.log (volume {x : ℝ | 0 < f x})
  else if α = 1 then
    -TauCeti.boltzmannEntropy volume (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
  else if α = ⊤ then -ENNReal.log (essSup (fun x : ℝ ↦ ENNReal.ofReal (f x)) volume)
  else (((1 - α.toReal)⁻¹ : ℝ) : EReal) *
    ENNReal.log (∫⁻ x : ℝ, ENNReal.ofReal (f x) ^ α.toReal)

theorem extendedDiffRenyiEntropy_of_ne {α : ℝ≥0∞} (h0 : α ≠ 0) (h1 : α ≠ 1) (htop : α ≠ ⊤)
    (f : ℝ → ℝ) :
    extendedDiffRenyiEntropy α f =
      (((1 - α.toReal)⁻¹ : ℝ) : EReal) *
        ENNReal.log (∫⁻ x : ℝ, ENNReal.ofReal (f x) ^ α.toReal) := by
  simp [extendedDiffRenyiEntropy, h0, h1, htop]

theorem extendedDiffRenyiEntropy_ofReal_eq_renyiDiffEntropy {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hint : Integrable (fun x ↦ (f x) ^ a) volume)
    (hpos : 0 < ∫ x, (f x) ^ a) :
    extendedDiffRenyiEntropy (ENNReal.ofReal a) f = ((renyiDiffEntropy a f : ℝ) : EReal) := by
  have h0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have h1 : ENNReal.ofReal a ≠ 1 := fun h ↦
    ha1 (by simpa [ha.le] using congrArg ENNReal.toReal h)
  have hlint : (∫⁻ x : ℝ, ENNReal.ofReal (f x) ^ a) = ENNReal.ofReal (∫ x : ℝ, (f x) ^ a) := by
    have hfun : (fun x : ℝ ↦ ENNReal.ofReal (f x) ^ a) =
        fun x : ℝ ↦ ENNReal.ofReal ((f x) ^ a) :=
      funext fun x ↦ ENNReal.ofReal_rpow_of_nonneg (hf0 x) ha.le
    rw [hfun, ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hf0 x) a)]
  rw [extendedDiffRenyiEntropy_of_ne h0 h1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ha.le,
    hlint, ENNReal.log_ofReal_of_pos hpos, ← EReal.coe_mul, renyiDiffEntropy_of_ne_one ha1]

/-- Measure-level extended-real differential Rényi entropy $h_\alpha(\mu) \in [-\infty, +\infty]$
for a Borel measure $\mu$ on $\mathbb{R}$. -/
def diffRenyiEntropyMeasure (α : ℝ≥0∞) (μ : Measure ℝ) : EReal :=
  @ite EReal (μ ≪ volume) (Classical.propDecidable _)
    (if α = 0 then ENNReal.log (volume {x : ℝ | 0 < μ.rnDeriv volume x})
    else if α = 1 then -TauCeti.boltzmannEntropy volume μ
    else if α = ⊤ then -ENNReal.log (essSup (μ.rnDeriv volume) volume)
    else (((1 - α.toReal)⁻¹ : ℝ) : EReal) *
      ENNReal.log (∫⁻ x : ℝ, (μ.rnDeriv volume x) ^ α.toReal))
    ⊥

theorem diffRenyiEntropyMeasure_withDensity_ofReal (α : ℝ≥0∞) {f : ℝ → ℝ}
    (hf : AEMeasurable f volume) :
    diffRenyiEntropyMeasure α (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) =
      extendedDiffRenyiEntropy α f := by
  set μ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  have hac : μ ≪ volume := withDensity_absolutelyContinuous volume _
  have hmk : (fun x ↦ ENNReal.ofReal (f x)) =ᵐ[volume] fun x ↦ ENNReal.ofReal (hf.mk f x) :=
    hf.ae_eq_mk.mono fun x hx ↦ congrArg ENNReal.ofReal hx
  have hμ_mk : μ = volume.withDensity fun x ↦ ENNReal.ofReal (hf.mk f x) :=
    withDensity_congr_ae hmk
  have hrn : μ.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (f x) :=
    (hμ_mk ▸ Measure.rnDeriv_withDensity volume
      (ENNReal.measurable_ofReal.comp hf.measurable_mk)).trans hmk.symm
  simp only [diffRenyiEntropyMeasure, hac, ↓reduceIte, extendedDiffRenyiEntropy]
  split_ifs with h0 h1 htop
  · congr 1
    exact measure_congr (hrn.mono fun x hx ↦ by simp [hx, ENNReal.ofReal_pos])
  · rfl
  · congr 2; exact essSup_congr_ae hrn
  · congr 2; exact lintegral_congr_ae (hrn.mono fun x hx ↦ by dsimp only; rw [hx])

open scoped Pointwise in
theorem diffRenyiEntropyMeasure_map_smul_of_ne {c : ℝ} (hc : c ≠ 0) {α : ℝ≥0∞} (h0 : α ≠ 0)
    (h1 : α ≠ 1) (htop : α ≠ ⊤) {f : ℝ → ℝ} (hf : Measurable f) :
    diffRenyiEntropyMeasure α
        ((volume.withDensity fun x ↦ ENNReal.ofReal (f x)).map (fun x ↦ c • x)) =
      diffRenyiEntropyMeasure α (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) +
        ((Real.log |c| : ℝ) : EReal) := by
  let g : ℝ → ℝ := fun y ↦ |c|⁻¹ * f (c⁻¹ * y)
  have hgm : Measurable g := (hf.comp (measurable_const_mul c⁻¹)).const_mul _
  have hvol_smul : Measure.map (fun x : ℝ ↦ c • x) (volume : Measure ℝ) =
      ENNReal.ofReal |c|⁻¹ • (volume : Measure ℝ) := by
    ext s hs
    have hpre : (fun x : ℝ ↦ c • x) ⁻¹' s = c⁻¹ • s := by
      ext y; simp [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hc)]
    rw [Measure.map_apply (measurable_const_smul c) hs, hpre,
      Measure.addHaar_smul volume c⁻¹ s, Module.finrank_self, pow_one, abs_inv, smul_apply,
      smul_eq_mul]
  have hmap_eq : (volume.withDensity fun x ↦ ENNReal.ofReal (f x)).map (fun x ↦ c • x) =
      volume.withDensity fun y ↦ ENNReal.ofReal (g y) := by
    ext s hs
    rw [Measure.map_apply (measurable_const_smul c) hs,
      withDensity_apply _ (measurable_const_smul c hs), withDensity_apply _ hs,
      ← lintegral_indicator (measurable_const_smul c hs), ← lintegral_indicator hs]
    have hchg := lintegral_map (μ := (volume : Measure ℝ))
      (f := s.indicator fun y ↦ ENNReal.ofReal (g y))
      ((ENNReal.measurable_ofReal.comp hgm).indicator hs) (measurable_const_smul c)
    rw [hvol_smul, lintegral_smul_measure, smul_eq_mul] at hchg
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    have hmul := congrArg (ENNReal.ofReal |c| * ·) hchg
    rw [← mul_assoc, ← ENNReal.ofReal_mul hc_pos.le, mul_inv_cancel₀ hc_pos.ne',
      ENNReal.ofReal_one, one_mul, ← lintegral_const_mul _ (by
        exact ((ENNReal.measurable_ofReal.comp hgm).indicator hs).comp
          (measurable_const_smul c))] at hmul
    rw [hmul]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : c • x ∈ s
    · have hx' : x ∈ (fun t ↦ c • t) ⁻¹' s := hx
      rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx]
      dsimp [g]
      rw [inv_mul_cancel_left₀ hc, ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le),
        ← mul_assoc, ← ENNReal.ofReal_mul hc_pos.le, mul_inv_cancel₀ hc_pos.ne',
        ENNReal.ofReal_one, one_mul]
    · have hx' : x ∉ (fun t ↦ c • t) ⁻¹' s := hx
      rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx, mul_zero]
  rw [hmap_eq, diffRenyiEntropyMeasure_withDensity_ofReal α hgm.aemeasurable,
    diffRenyiEntropyMeasure_withDensity_ofReal α hf.aemeasurable,
    extendedDiffRenyiEntropy_of_ne h0 h1 htop, extendedDiffRenyiEntropy_of_ne h0 h1 htop]
  set p : ℝ := α.toReal
  have hp_pos : 0 < p := ENNReal.toReal_pos h0 htop
  have hp_ne1 : p ≠ 1 := fun hp1 ↦
    h1 (by
      rw [← ENNReal.ofReal_toReal htop]
      change ENNReal.ofReal p = 1; rw [hp1, ENNReal.ofReal_one])
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  have hlint : ∫⁻ y : ℝ, ENNReal.ofReal (g y) ^ p =
      ENNReal.ofReal (|c| ^ (1 - p)) * ∫⁻ x : ℝ, ENNReal.ofReal (f x) ^ p := by
    have hchg := lintegral_map (μ := (volume : Measure ℝ))
      (f := fun y ↦ ENNReal.ofReal (g y) ^ p)
      ((ENNReal.measurable_ofReal.comp hgm).pow_const p) (measurable_const_smul c)
    rw [hvol_smul, lintegral_smul_measure, smul_eq_mul] at hchg
    have hmul := congrArg (ENNReal.ofReal |c| * ·) hchg
    rw [← mul_assoc, ← ENNReal.ofReal_mul hc_pos.le, mul_inv_cancel₀ hc_pos.ne',
      ENNReal.ofReal_one, one_mul] at hmul
    rw [hmul]
    have hfun : (fun x : ℝ ↦ ENNReal.ofReal (g (c • x)) ^ p) =
        fun x : ℝ ↦ ENNReal.ofReal (|c| ^ (-p)) * ENNReal.ofReal (f x) ^ p := funext fun x ↦ by
      dsimp [g]
      rw [inv_mul_cancel_left₀ hc, ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le),
        ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
        ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hc_pos.le) hp_pos.le,
        Real.inv_rpow hc_pos.le, ← Real.rpow_neg hc_pos.le]
    rw [hfun, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
      ← ENNReal.ofReal_mul hc_pos.le]
    congr 2
    rw [sub_eq_add_neg, Real.rpow_add hc_pos, Real.rpow_one]
  rw [hlint, ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos (Real.rpow_pos_of_pos hc_pos _),
    Real.log_rpow hc_pos]
  set L : EReal := ENNReal.log (∫⁻ x : ℝ, ENNReal.ofReal (f x) ^ p)
  have h1p : (1 - p) ≠ 0 := sub_ne_zero.mpr hp_ne1.symm
  induction L using EReal.rec with
  | bot =>
    rcases lt_or_gt_of_ne h1p with hneg | hpos
    · simp [EReal.coe_mul_bot_of_neg (inv_lt_zero.mpr hneg)]
    · simp [EReal.coe_mul_bot_of_pos (inv_pos.mpr hpos)]
  | top =>
    rcases lt_or_gt_of_ne h1p with hneg | hpos
    · rw [EReal.coe_add_top, EReal.coe_mul_top_of_neg (inv_lt_zero.mpr hneg),
        EReal.bot_add ((Real.log |c| : ℝ) : EReal)]
    · rw [EReal.coe_add_top, EReal.coe_mul_top_of_pos (inv_pos.mpr hpos), EReal.top_add_coe]
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
    congr 1; field_simp [h1p]; ring

end

end Papers.arxiv_2604_10922
