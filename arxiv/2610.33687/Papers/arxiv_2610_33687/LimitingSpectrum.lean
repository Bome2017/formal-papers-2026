module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wangjun Yuan, "Limiting moments of sample
covariance matrices from large fold tensor vectors", arXiv:2610.33687 (v1),
https://arxiv.org/abs/2610.33687. Original paper copyright (c) 2026 Wangjun Yuan, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/
public import PaperLib.Probability.Moments.CarlemanWeakConvergence
public import Papers.arxiv_2610_33687.IntendedDomainModels
public import Papers.arxiv_2610_33687.MainTermAsymptotics
public import TauCeti.Probability.Distributions.MarchenkoPastur.Basic

import Papers.arxiv_2610_33687.AsymptoticMoments
import Papers.arxiv_2610_33687.GraphCombinatorics
import Papers.arxiv_2610_33687.NormMoments
import Papers.arxiv_2610_33687.Variance
import TauCeti.Probability.Distributions.MarchenkoPastur.Moments

/-!
# Sample Covariance Matrices from Large Fold Tensor Vectors: Limiting Spectral Regimes

Limiting spectral moments and weak convergence of empirical spectral distributions for normalized
sample covariance matrices formed from $k$-fold Kronecker tensor products across the unit-modulus
regime ($|\xi_1| = 1$ almost surely, equivalently $m_4 = 1$), the sublinear fold regime
($k / n \to 0$), and the linear fold regime ($k / n = O(1)$ and $k / n \to d$), together with the
scaled Marchenko--Pastur identification for constant unit weights and concrete probability-space
instantiations.

## Main declarations
- `integrable_pow_expectedTensorESD_of_isIIDBaseCopyFamily`,
  `representsHamburgerMoment_expectedTensorESD`,
  `isHankelPosSemidef_moments_expectedTensorESD`,
  `existsUnique_limitingMeasure_and_tendsto_tensorESD_of_tendsto_moments`: polynomial moment
  integrability, Hamburger moment representation, Hankel positive semidefiniteness, and Carleman
  method-of-moments weak convergence in expectation and almost surely for `expectedTensorESD` and
  `tensorESD`.
- `tendsto_integral_re_trace_normalizedTensorSampleCov_pow_of_ae_norm_eq_one`,
  `tendsto_integral_trace_normalizedTensorSampleCov_pow_of_ae_norm_eq_one`,
  `ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_of_ae_norm_eq_one`,
  `ae_tendsto_re_trace_normalizedTensorSampleCov_pow_of_ae_norm_eq_one`,
  `ae_tendsto_trace_normalizedTensorSampleCov_pow_of_ae_norm_eq_one`,
  `existsUnique_limitingMeasure_and_tendsto_tensorESD_of_ae_norm_eq_one`,
  `existsUnique_limitingMeasure_and_tendsto_tensorESD_of_absMoment_four_eq_one`: limiting moments
  and weak convergence of the empirical spectral distribution in the unit-modulus regime without
  restrictions on the growth of $k$.
- `limitingNoncrossingMoment_const_one`,
  `integrable_pow_map_marchenkoPastur`,
  `integral_pow_map_marchenkoPastur_eq_limitingNoncrossingMoment`,
  `tendsto_tensorESD_map_marchenkoPastur_of_ae_norm_eq_one`: Narayana polynomial evaluation of
  `limitingNoncrossingMoment (fun _ ↦ 1)` and identification of the unique limiting measure with
  the scaled Marchenko--Pastur distribution when $\tau_\alpha \equiv 1$.
- `tendsto_integral_re_trace_normalizedTensorSampleCov_pow_of_tendsto_div_zero`,
  `tendsto_integral_trace_normalizedTensorSampleCov_pow_of_tendsto_div_zero`,
  `ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_of_tendsto_div_zero`,
  `ae_tendsto_re_trace_normalizedTensorSampleCov_pow_of_tendsto_div_zero`,
  `ae_tendsto_trace_normalizedTensorSampleCov_pow_of_tendsto_div_zero`,
  `existsUnique_limitingMeasure_and_tendsto_tensorESD_of_tendsto_div_zero`: limiting moments and
  weak convergence of the empirical spectral distribution in the sublinear fold regime
  $k / n \to 0$.
- `deformedNoncrossingMoment`,
  `deformedNoncrossingMoment_zero_right`,
  `tendsto_integral_re_trace_normalizedTensorSampleCov_pow_sub_exp_of_isBigO`,
  `ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_sub_exp_of_isBigO`,
  `tendsto_integral_re_trace_normalizedTensorSampleCov_pow_of_tendsto_div`,
  `tendsto_integral_trace_normalizedTensorSampleCov_pow_of_tendsto_div`,
  `ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_of_tendsto_div`,
  `tendsto_integral_re_trace_normalizedTensorSampleCov_pow_of_tendsto_div_zero_of_linear`,
  `ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_of_tendsto_div_zero_of_linear`:
  fourth-moment exponentially deformed non-crossing moments, asymptotic/limiting moment formulas
  in the linear fold regime $k / n = O(1)$ and $k / n \to d$, and the $d = 0$ reduction to the
  sublinear regime.
- `exists_unitModulus_quadFold_esd_convergence`,
  `exists_nonUnitModulus_sublinear_esd_convergence`,
  `exists_nonUnitModulus_linear_moment_convergence`: end-to-end concrete instantiations on infinite
  product probability spaces with injective weight sequences.

## Source correspondence
- `Limiting_moments_20261024_arXiv.tex` (`arXiv:2610.33687v1`):
  - Section 6.1: `\label{prop-example-unit-modulus}`, and the
    Marchenko--Pastur remark for $\tau_\alpha \equiv 1$.
  - Section 6.2: `\label{prop-example-small-k-moments}`, `\label{Coro-example-small-k-moments}`.
  - Section 6.3: `\label{prop-example-linear-k-moments}`, and the
    $d = 0$ reduction remark.

## Formalization notes
None.
-/

public section

open Asymptotics BoundedContinuousFunction Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_33687

/-! ### Carleman ESD Weak Convergence and Moment Integrability -/

section CarlemanESD

private def natSuccPNat (j : ℕ) : ℕ+ := ⟨j + 1, Nat.succ_pos j⟩

private def pnatPredNat (n : ℕ+) : ℕ := (n : ℕ) - 1

private lemma natSuccPNat_pnatPredNat (n : ℕ+) : natSuccPNat (pnatPredNat n) = n :=
  Subtype.ext (Nat.sub_add_cancel n.pos)

private lemma tendsto_natSuccPNat_atTop :
    Filter.Tendsto natSuccPNat Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr
    ⟨(b : ℕ), fun _ hj ↦ Subtype.coe_le_coe.mp (Nat.le_succ_of_le hj)⟩

private lemma tendsto_pnatPredNat_atTop :
    Filter.Tendsto pnatPredNat Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr
    ⟨⟨b + 1, Nat.succ_pos b⟩, fun n hn ↦ by
      have hle : b + 1 ≤ (n : ℕ) := Subtype.coe_le_coe.mpr hn
      dsimp only [pnatPredNat]; omega⟩

private lemma tendsto_pnat_of_tendsto_natSuccPNat {α : Type*} {f : ℕ+ → α} {l : Filter α}
    (h : Filter.Tendsto (fun j : ℕ ↦ f (natSuccPNat j)) Filter.atTop l) :
    Filter.Tendsto f Filter.atTop l :=
  (h.comp tendsto_pnatPredNat_atTop).congr fun n ↦ congrArg f (natSuccPNat_pnatPredNat n)

private lemma integrable_pow_tensorESD {k m : ℕ} (n : ℕ+) (τ : ℕ → ℝ)
    (z : Fin m → Fin k → Fin n → ℂ) (p : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ p) (tensorESD n τ z : Measure ℝ) := by
  have : Nonempty (Fin k → Fin n) := ⟨fun _ ↦ ⟨0, n.pos⟩⟩
  rw [tensorESD_def, Matrix.spectralMeasure_def,
    ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype,
    TauCeti.Probability.empiricalFiniteMeasure_toMeasure, integrable_finsetSum_measure]
  exact fun _ _ ↦ (integrable_dirac (by simp)).smul_measure (by simp)

private lemma integral_trace_norm_pow_eq_ofReal_re {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n k m : ℕ} (τ : ℕ → ℝ) (y : Fin m → Fin k → Fin n → Ω → ℂ) (p : ℕ) :
    (∫ ω, (normalizedTensorSampleCov τ (fun α l b ↦ y α l b ω) ^ p).trace ∂P) =
      ((∫ ω, ((normalizedTensorSampleCov τ (fun α l b ↦ y α l b ω) ^ p).trace).re ∂P : ℝ) : ℂ) := by
  rw [integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
    (coe_re_trace_normalizedTensorSampleCov_pow τ (fun α l b ↦ y α l b ω) p).symm),
    integral_complex_ofReal]

private lemma tendsto_complex_trace_of_tendsto_re {k m : ℕ+ → ℕ} (τ : ℕ → ℝ)
    (z : (n : ℕ+) → Fin (m n) → Fin (k n) → Fin n → ℂ) {p : ℕ} {L : ℝ}
    (h : Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℝ) ^ k n) *
      ((normalizedTensorSampleCov τ (z n) ^ p).trace).re) Filter.atTop (nhds L)) :
    Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℂ) ^ k n) *
      (normalizedTensorSampleCov τ (z n) ^ p).trace) Filter.atTop (nhds (L : ℂ)) := by
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp h).congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [← coe_re_trace_normalizedTensorSampleCov_pow τ (z n) p]; push_cast; rfl

private lemma tendsto_integral_complex_trace_of_tendsto_re {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {k m : ℕ+ → ℕ} (τ : ℕ → ℝ)
    (y : (n : ℕ+) → Fin (m n) → Fin (k n) → Fin n → Ω → ℂ) {p : ℕ} {L : ℝ}
    (h : Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℝ) ^ k n) *
      ∫ ω, ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P)
      Filter.atTop (nhds L)) :
    Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℂ) ^ k n) *
      ∫ ω, (normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace ∂P)
      Filter.atTop (nhds (L : ℂ)) := by
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp h).congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [integral_trace_norm_pow_eq_ofReal_re P τ (y n) p]; push_cast; rfl

private lemma tendsto_of_tendsto_div_one {X M : ℕ+ → ℝ} {L : ℝ} (hM_ne : ∀ n : ℕ+, M n ≠ 0)
    (hdiv : Filter.Tendsto (fun n : ℕ+ ↦ X n / M n) Filter.atTop (nhds 1))
    (hM : Filter.Tendsto M Filter.atTop (nhds L)) :
    Filter.Tendsto X Filter.atTop (nhds L) := by
  have hmul := hdiv.mul hM
  rw [one_mul] at hmul
  exact hmul.congr fun n ↦ div_mul_cancel₀ (X n) (hM_ne n)

/-- Every polynomial monomial $x \mapsto x^p$ is integrable under `expectedTensorESD` when the
underlying entry array is an i.i.d. copy family of an admissible base random variable and the
sample weights are nonnegative. -/
theorem integrable_pow_expectedTensorESD_of_isIIDBaseCopyFamily
    {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hξ : IsAdmissibleBaseEntry ξ P) {k m : ℕ} (n : ℕ+) {τ : ℕ → ℝ} (hτ : ∀ j < m, 0 ≤ τ j)
    {y : Fin m → Fin k → Fin n → Ω → ℂ} (hy : IsIIDBaseCopyFamily ξ y P) (p : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ p)
      (expectedTensorESD n τ y P hy.aemeasurable_entry : Measure ℝ) := by
  refine integrable_pow_expectedTensorESD_of_integrable_trace n hτ y P hy.aemeasurable_entry p ?_
  have hraw : Integrable (fun ω ↦ (1 / ((n : ℕ) : ℝ) ^ k) *
      ((tensorSampleCov τ (fun α l b ↦ y α l b ω) ^ p).trace).re) P :=
    (memLp_two_trace_tensorSampleCov_pow hξ τ hy).integrable one_le_two
  have hn_ne : (((n : ℕ) : ℝ) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr n.ne_zero)
  refine (hraw.const_mul (((((n : ℕ) : ℝ) ^ (p * k))⁻¹) * (((n : ℕ) : ℝ) ^ k))).congr
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [re_trace_normalizedTensorSampleCov_pow]
  field_simp [hn_ne]

/-- For every fixed finite dimension $n \in \mathbb{N}_+$, `expectedTensorESD` solves the Hamburger
moment problem for its polynomial moment sequence. -/
theorem representsHamburgerMoment_expectedTensorESD
    {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hξ : IsAdmissibleBaseEntry ξ P) {k m : ℕ} (n : ℕ+) {τ : ℕ → ℝ} (hτ : ∀ j < m, 0 ≤ τ j)
    {y : Fin m → Fin k → Fin n → Ω → ℂ} (hy : IsIIDBaseCopyFamily ξ y P) :
    RepresentsHamburgerMoment
      (expectedTensorESD n τ y P hy.aemeasurable_entry : Measure ℝ)
      (fun p : ℕ ↦ ∫ x : ℝ, x ^ p
        ∂(expectedTensorESD n τ y P hy.aemeasurable_entry : Measure ℝ)) :=
  ⟨inferInstance, fun p ↦
    ⟨integrable_pow_expectedTensorESD_of_isIIDBaseCopyFamily hξ n hτ hy p, rfl⟩⟩

/-- The polynomial moment sequence of `expectedTensorESD` is Hankel positive semidefinite for every
$n \in \mathbb{N}_+$. -/
theorem isHankelPosSemidef_moments_expectedTensorESD
    {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hξ : IsAdmissibleBaseEntry ξ P) {k m : ℕ} (n : ℕ+) {τ : ℕ → ℝ} (hτ : ∀ j < m, 0 ≤ τ j)
    {y : Fin m → Fin k → Fin n → Ω → ℂ} (hy : IsIIDBaseCopyFamily ξ y P) :
    IsHankelPosSemidef (fun p : ℕ ↦ ∫ x : ℝ, x ^ p
      ∂(expectedTensorESD n τ y P hy.aemeasurable_entry : Measure ℝ)) :=
  (representsHamburgerMoment_expectedTensorESD hξ n hτ hy).isHankelPosSemidef

/-- Carleman weak-convergence principle for normalized tensor sample covariance matrices: if the
weight moments satisfy $m_q^{(\tau)} \le A^q q^q$ for some $A > 0$ and the normalized spectral
moments converge in expectation and simultaneously almost surely to `limitingNoncrossingMoment` for
every $p \ge 1$, then there exists a unique probability measure $\mu$ on $\mathbb{R}$ with moments
`limitingNoncrossingMoment`, $\mu$ is moment-determinate, `expectedTensorESD` converges weakly to
$\mu$, and almost surely `tensorESD` converges weakly to $\mu$. -/
theorem existsUnique_limitingMeasure_and_tendsto_tensorESD_of_tendsto_moments
    {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hξ : IsAdmissibleBaseEntry ξ P) {k m : ℕ+ → ℕ} {c : ℝ}
    (hreg : IsAsymptoticTensorRegime k m c) {τ mTau : ℕ → ℝ}
    (hτ : IsConvergentWeightSeq τ mTau)
    {y : (n : ℕ+) → Fin (m n) → Fin (k n) → Fin n → Ω → ℂ}
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) {A : ℝ} (hA : 0 < A)
    (hmTau : ∀ q : ℕ, 1 ≤ q → mTau q ≤ A ^ q * (q : ℝ) ^ q)
    (hmom_exp : ∀ p : ℕ, 1 ≤ p → Filter.Tendsto (fun n : ℕ+ ↦
      (1 / ((n : ℕ) : ℝ) ^ k n) *
        ∫ ω, ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P)
      Filter.atTop (nhds (limitingNoncrossingMoment mTau c p)))
    (hmom_ae : ∀ᵐ ω ∂P, ∀ p : ℕ, 1 ≤ p → Filter.Tendsto (fun n : ℕ+ ↦
      (1 / ((n : ℕ) : ℝ) ^ k n) *
        ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re)
      Filter.atTop (nhds (limitingNoncrossingMoment mTau c p))) :
    ∃! μ : ProbabilityMeasure ℝ,
      (∀ p : ℕ, Integrable (fun x : ℝ ↦ x ^ p) (μ : Measure ℝ) ∧
        ∫ x : ℝ, x ^ p ∂(μ : Measure ℝ) = limitingNoncrossingMoment mTau c p) ∧
      IsMomentDeterminate μ ∧
      Filter.Tendsto
        (fun n : ℕ+ ↦ expectedTensorESD n τ (y n) P (hy n).aemeasurable_entry)
        Filter.atTop (nhds μ) ∧
      (∀ᵐ ω ∂P, Filter.Tendsto
        (fun n : ℕ+ ↦ tensorESD n τ (fun α l j ↦ y n α l j ω))
        Filter.atTop (nhds μ)) := by
  let μE : ℕ+ → ProbabilityMeasure ℝ :=
    fun n ↦ expectedTensorESD n τ (y n) P (hy n).aemeasurable_entry
  have hintE : ∀ (n : ℕ+) (p : ℕ), Integrable (fun x : ℝ ↦ x ^ p) (μE n : Measure ℝ) :=
    fun n p ↦ integrable_pow_expectedTensorESD_of_isIIDBaseCopyFamily
      hξ n (fun j _ ↦ hτ.nonneg j) (hy n) p
  have htendE : ∀ p : ℕ, Filter.Tendsto
      (fun j : ℕ ↦ ∫ x : ℝ, x ^ p ∂(μE (natSuccPNat j) : Measure ℝ))
      Filter.atTop (nhds (limitingNoncrossingMoment mTau c p)) := fun p ↦ by
    rcases eq_or_ne p 0 with rfl | hp
    · simp only [pow_zero, integral_const, probReal_univ, one_smul, limitingNoncrossingMoment_zero]
      exact tendsto_const_nhds
    · have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp
      refine ((hmom_exp p hp1).comp tendsto_natSuccPNat_atTop).congr fun j ↦ ?_
      exact (integral_pow_expectedTensorESD (natSuccPNat j) τ (y (natSuccPNat j)) P
        (hy (natSuccPNat j)).aemeasurable_entry p (hintE (natSuccPNat j) p)).symm
  have hhankel : IsHankelPosSemidef (limitingNoncrossingMoment mTau c) :=
    (ProbabilityTheory.isHankelPosSemidef_of_tendsto_moments
      (mSeq := fun j : ℕ ↦ fun p : ℕ ↦ ∫ x : ℝ, x ^ p ∂(μE (natSuccPNat j) : Measure ℝ))
      (Filter.Eventually.of_forall fun j ↦ by simp)
      (Filter.Eventually.of_forall fun j ↦ isHankelPosSemidef_moments_expectedTensorESD
        hξ (natSuccPNat j) (fun i _ ↦ hτ.nonneg i) (hy (natSuccPNat j)))
      htendE).2
  have hcarl : SatisfiesCarlemanSeries
      (fun r : ℕ ↦ Real.sqrt (limitingNoncrossingMoment mTau c (2 * r))) :=
    satisfiesCarlemanSeries_limitingNoncrossingMoment hreg.c_pos.le hA
      fun q hq ↦ ⟨(hτ.limit_pos q hq).le, hmTau q hq⟩
  obtain ⟨μ, hμ_mom, hμ_uniq⟩ :=
    ProbabilityTheory.existsUnique_probabilityMeasure_of_isHankelPosSemidef_carleman
      (limitingNoncrossingMoment_zero mTau c) hhankel hcarl
  have hdet : IsMomentDeterminate μ :=
    ProbabilityTheory.isMomentDeterminate_of_carleman (fun p ↦ (hμ_mom p).1)
      (by simpa only [(hμ_mom _).2] using hcarl)
  have hweak_exp : Filter.Tendsto μE Filter.atTop (nhds μ) := by
    refine tendsto_pnat_of_tendsto_natSuccPNat
      (ProbabilityTheory.tendsto_of_tendsto_integral_pow_of_isMomentDeterminate hdet
        (fun p ↦ Filter.Eventually.of_forall fun j ↦ hintE (natSuccPNat j) p) fun p ↦ ?_)
    rw [(hμ_mom p).2]
    exact htendE p
  have hweak_ae : ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n : ℕ+ ↦ tensorESD n τ (fun α l j ↦ y n α l j ω)) Filter.atTop (nhds μ) := by
    filter_upwards [hmom_ae] with ω hω
    refine tendsto_pnat_of_tendsto_natSuccPNat
      (ProbabilityTheory.tendsto_of_tendsto_integral_pow_of_isMomentDeterminate hdet
        (fun p ↦ Filter.Eventually.of_forall fun j ↦
          integrable_pow_tensorESD (natSuccPNat j) τ _ p) fun p ↦ ?_)
    rw [(hμ_mom p).2]
    rcases eq_or_ne p 0 with rfl | hp
    · simp only [pow_zero, integral_const, probReal_univ, one_smul, limitingNoncrossingMoment_zero]
      exact tendsto_const_nhds
    · refine ((hω p (Nat.one_le_iff_ne_zero.mpr hp)).comp tendsto_natSuccPNat_atTop).congr
        fun j ↦ ?_
      exact (integral_pow_tensorESD (natSuccPNat j) τ _ p).symm
  exact ⟨μ, ⟨hμ_mom, hdet, hweak_exp, hweak_ae⟩, fun ν hν ↦ hμ_uniq ν hν.1⟩

end CarlemanESD

/-! ### Unit-Modulus Regime -/

section UnitModulusRegime

variable {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
  {k m : ℕ+ → ℕ} {c : ℝ} {τ mTau : ℕ → ℝ}
  {y : (n : ℕ+) → Fin (m n) → Fin (k n) → Fin n → Ω → ℂ}

/-- In the unit-modulus regime $\|\xi\| = 1$ almost surely, the expected $p$-th normalized spectral
moment $n^{-k} \mathbb{E}[\mathrm{Re}\,\mathrm{Tr}\, \widetilde{M}_{n,k,m}^p]$ converges to
`limitingNoncrossingMoment mTau c p` for every fixed $p \ge 1$ without any growth condition on
$k(n)$. -/
theorem tendsto_integral_re_trace_normalizedTensorSampleCov_pow_of_ae_norm_eq_one
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hae : ∀ᵐ ω ∂P, ‖ξ ω‖ = 1)
    {p : ℕ} (hp : 1 ≤ p) :
    Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℝ) ^ k n) *
      ∫ ω, ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P)
      Filter.atTop (nhds (limitingNoncrossingMoment mTau c p)) := by
  refine tendsto_of_tendsto_div_one
    (fun n ↦ (normalizedMomentMainTerm_pos hξ hreg.c_pos hτ n.pos (k n) hp).ne')
    (tendsto_integral_re_trace_normalizedTensorSampleCov_pow_div_mainTerm hξ hmix hreg hτ hy hp)
    (tendsto_const_nhds.congr fun n ↦
      (normalizedMomentMainTerm_eq_limitingNoncrossingMoment_of_ae_norm_eq_one
        hae mTau c n.pos (k n) hp).symm)

/-- Complex-trace version of the expected normalized moment limit when $\|\xi\| = 1$ almost
surely. -/
theorem tendsto_integral_trace_normalizedTensorSampleCov_pow_of_ae_norm_eq_one
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hae : ∀ᵐ ω ∂P, ‖ξ ω‖ = 1)
    {p : ℕ} (hp : 1 ≤ p) :
    Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℂ) ^ k n) *
      ∫ ω, (normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace ∂P)
      Filter.atTop (nhds (limitingNoncrossingMoment mTau c p : ℂ)) :=
  tendsto_integral_complex_trace_of_tendsto_re P τ y
    (tendsto_integral_re_trace_normalizedTensorSampleCov_pow_of_ae_norm_eq_one
      hξ hmix hreg hτ hy hae hp)

/-- Simultaneous almost sure convergence of all fixed-order normalized spectral moments
$n^{-k} \mathrm{Re}\,\mathrm{Tr}\, \widetilde{M}_{n,k,m}^p$ ($p \ge 1$) to
`limitingNoncrossingMoment mTau c p` when $\|\xi\| = 1$ almost surely. -/
theorem ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_of_ae_norm_eq_one
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hae : ∀ᵐ ω ∂P, ‖ξ ω‖ = 1) :
    ∀ᵐ ω ∂P, ∀ p : ℕ, 1 ≤ p → Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℝ) ^ k n) *
      ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re)
      Filter.atTop (nhds (limitingNoncrossingMoment mTau c p)) := by
  filter_upwards [ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_div_mainTerm
    hξ hmix hreg hτ hy] with ω hω p hp
  exact tendsto_of_tendsto_div_one
    (fun n ↦ (normalizedMomentMainTerm_pos hξ hreg.c_pos hτ n.pos (k n) hp).ne')
    (hω p hp)
    (tendsto_const_nhds.congr fun n ↦
      (normalizedMomentMainTerm_eq_limitingNoncrossingMoment_of_ae_norm_eq_one
        hae mTau c n.pos (k n) hp).symm)

/-- Per-order almost sure convergence of the $p$-th normalized spectral moment ($p \ge 1$) when
$\|\xi\| = 1$ almost surely. -/
theorem ae_tendsto_re_trace_normalizedTensorSampleCov_pow_of_ae_norm_eq_one
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hae : ∀ᵐ ω ∂P, ‖ξ ω‖ = 1)
    {p : ℕ} (hp : 1 ≤ p) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℝ) ^ k n) *
      ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re)
      Filter.atTop (nhds (limitingNoncrossingMoment mTau c p)) :=
  (ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_of_ae_norm_eq_one
    hξ hmix hreg hτ hy hae).mono fun _ hω ↦ hω p hp

/-- Complex-trace per-order almost sure normalized moment limit ($p \ge 1$) when $\|\xi\| = 1$
almost surely. -/
theorem ae_tendsto_trace_normalizedTensorSampleCov_pow_of_ae_norm_eq_one
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hae : ∀ᵐ ω ∂P, ‖ξ ω‖ = 1)
    {p : ℕ} (hp : 1 ≤ p) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℂ) ^ k n) *
      (normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace)
      Filter.atTop (nhds (limitingNoncrossingMoment mTau c p : ℂ)) :=
  (ae_tendsto_re_trace_normalizedTensorSampleCov_pow_of_ae_norm_eq_one
    hξ hmix hreg hτ hy hae hp).mono fun ω hω ↦
      tendsto_complex_trace_of_tendsto_re τ (fun n α l b ↦ y n α l b ω) hω

/-- Under $m_4 = \mathbb{E}[\|\xi\|^4] = 1$, the expected $p$-th normalized spectral moment
($p \ge 1$) converges to `limitingNoncrossingMoment mTau c p`. -/
theorem tendsto_integral_re_trace_normalizedTensorSampleCov_pow_of_absMoment_four_eq_one
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : absMoment ξ P 4 = 1)
    {p : ℕ} (hp : 1 ≤ p) :
    Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℝ) ^ k n) *
      ∫ ω, ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P)
      Filter.atTop (nhds (limitingNoncrossingMoment mTau c p)) :=
  tendsto_integral_re_trace_normalizedTensorSampleCov_pow_of_ae_norm_eq_one
    hξ hmix hreg hτ hy ((absMoment_four_eq_one_iff_ae_norm_eq_one hξ).mp hm4) hp

/-- Under $m_4 = \mathbb{E}[\|\xi\|^4] = 1$, all fixed-order normalized spectral moments ($p \ge 1$)
converge simultaneously almost surely to `limitingNoncrossingMoment mTau c p`. -/
theorem ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_of_absMoment_four_eq_one
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : absMoment ξ P 4 = 1) :
    ∀ᵐ ω ∂P, ∀ p : ℕ, 1 ≤ p → Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℝ) ^ k n) *
      ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re)
      Filter.atTop (nhds (limitingNoncrossingMoment mTau c p)) :=
  ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_of_ae_norm_eq_one
    hξ hmix hreg hτ hy ((absMoment_four_eq_one_iff_ae_norm_eq_one hξ).mp hm4)

/-- Weak convergence of `expectedTensorESD` and almost sure weak convergence of `tensorESD` to a
unique moment-determinate probability measure in the unit-modulus regime $\|\xi\| = 1$ almost
surely under Carleman weight growth $m_q^{(\tau)} \le A^q q^q$. -/
theorem existsUnique_limitingMeasure_and_tendsto_tensorESD_of_ae_norm_eq_one
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hae : ∀ᵐ ω ∂P, ‖ξ ω‖ = 1)
    {A : ℝ} (hA : 0 < A) (hmTau : ∀ q : ℕ, 1 ≤ q → mTau q ≤ A ^ q * (q : ℝ) ^ q) :
    ∃! μ : ProbabilityMeasure ℝ,
      (∀ p : ℕ, Integrable (fun x : ℝ ↦ x ^ p) (μ : Measure ℝ) ∧
        ∫ x : ℝ, x ^ p ∂(μ : Measure ℝ) = limitingNoncrossingMoment mTau c p) ∧
      IsMomentDeterminate μ ∧
      Filter.Tendsto
        (fun n : ℕ+ ↦ expectedTensorESD n τ (y n) P (hy n).aemeasurable_entry)
        Filter.atTop (nhds μ) ∧
      (∀ᵐ ω ∂P, Filter.Tendsto
        (fun n : ℕ+ ↦ tensorESD n τ (fun α l j ↦ y n α l j ω))
        Filter.atTop (nhds μ)) :=
  existsUnique_limitingMeasure_and_tendsto_tensorESD_of_tendsto_moments hξ hreg hτ hy hA hmTau
    (fun _ hp ↦ tendsto_integral_re_trace_normalizedTensorSampleCov_pow_of_ae_norm_eq_one
      hξ hmix hreg hτ hy hae hp)
    (ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_of_ae_norm_eq_one
      hξ hmix hreg hτ hy hae)

/-- Weak convergence of `expectedTensorESD` and almost sure weak convergence of `tensorESD` to a
unique moment-determinate probability measure under $m_4 = \mathbb{E}[\|\xi\|^4] = 1$ and Carleman
weight growth $m_q^{(\tau)} \le A^q q^q$. -/
theorem existsUnique_limitingMeasure_and_tendsto_tensorESD_of_absMoment_four_eq_one
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hm4 : absMoment ξ P 4 = 1)
    {A : ℝ} (hA : 0 < A) (hmTau : ∀ q : ℕ, 1 ≤ q → mTau q ≤ A ^ q * (q : ℝ) ^ q) :
    ∃! μ : ProbabilityMeasure ℝ,
      (∀ p : ℕ, Integrable (fun x : ℝ ↦ x ^ p) (μ : Measure ℝ) ∧
        ∫ x : ℝ, x ^ p ∂(μ : Measure ℝ) = limitingNoncrossingMoment mTau c p) ∧
      IsMomentDeterminate μ ∧
      Filter.Tendsto
        (fun n : ℕ+ ↦ expectedTensorESD n τ (y n) P (hy n).aemeasurable_entry)
        Filter.atTop (nhds μ) ∧
      (∀ᵐ ω ∂P, Filter.Tendsto
        (fun n : ℕ+ ↦ tensorESD n τ (fun α l j ↦ y n α l j ω))
        Filter.atTop (nhds μ)) :=
  existsUnique_limitingMeasure_and_tendsto_tensorESD_of_ae_norm_eq_one
    hξ hmix hreg hτ hy ((absMoment_four_eq_one_iff_ae_norm_eq_one hξ).mp hm4) hA hmTau

/-- For constant unit weight moments $m_q^{(\tau)} \equiv 1$ and $p \ge 1$,
`limitingNoncrossingMoment` evaluates to the Narayana polynomial
$\sum_{s=1}^p \frac{1}{p} \binom{p}{s-1} \binom{p}{s} c^s$. -/
theorem limitingNoncrossingMoment_const_one (c : ℝ) {p : ℕ} (hp : 1 ≤ p) :
    limitingNoncrossingMoment (fun _ ↦ 1) c p =
      ∑ s ∈ Finset.Icc 1 p,
        (1 / (p : ℝ)) * (p.choose (s - 1) : ℝ) * (p.choose s : ℝ) * c ^ s := by
  rw [limitingNoncrossingMoment_of_one_le _ c hp]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  obtain ⟨hs1, hsp⟩ := Finset.mem_Icc.mp hs
  simp only [Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [card_leadingCanonicalSeqFinset_eq_real hs1 hsp]
  ring

/-- Polynomial moments of all orders are integrable under the scaled Marchenko--Pastur measure
$(\mu_{\mathrm{MP}, c^{-1}})_*(x \mapsto c x)$ for $c > 0$. -/
theorem integrable_pow_map_marchenkoPastur {c : ℝ} (hc : 0 < c) (p : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ p)
      ((TauCeti.Probability.marchenkoPastur ⟨c⁻¹, inv_nonneg.mpr hc.le⟩).map
        (fun x : ℝ ↦ c * x)) := by
  let yMP : ℝ≥0 := ⟨c⁻¹, inv_nonneg.mpr hc.le⟩
  refine (integrable_map_measure (continuous_pow p).aestronglyMeasurable
    (measurable_const_mul c).aemeasurable).mpr ?_
  have hfun : ((fun x : ℝ ↦ x ^ p) ∘ fun x : ℝ ↦ c * x) = fun x : ℝ ↦ c ^ p * x ^ p := by
    ext x; exact mul_pow c x p
  rw [hfun]
  exact (TauCeti.Probability.integrable_pow_marchenkoPastur yMP p).const_mul (c ^ p)

/-- For $c > 0$ and every $p \in \mathbb{N}$, the $p$-th moment of the scaled Marchenko--Pastur
measure $(\mu_{\mathrm{MP}, c^{-1}})_*(x \mapsto c x)$ equals
`limitingNoncrossingMoment (fun _ ↦ 1) c p`. -/
theorem integral_pow_map_marchenkoPastur_eq_limitingNoncrossingMoment
    {c : ℝ} (hc : 0 < c) (p : ℕ) :
    ∫ x : ℝ, x ^ p
      ∂((TauCeti.Probability.marchenkoPastur ⟨c⁻¹, inv_nonneg.mpr hc.le⟩).map
        (fun x : ℝ ↦ c * x)) =
      limitingNoncrossingMoment (fun _ ↦ 1) c p := by
  let yMP : ℝ≥0 := ⟨c⁻¹, inv_nonneg.mpr hc.le⟩
  rw [integral_map (measurable_const_mul c).aemeasurable (continuous_pow p).aestronglyMeasurable]
  rcases eq_or_ne p 0 with rfl | hp
  · have : IsProbabilityMeasure
        (TauCeti.Probability.marchenkoPastur ⟨c⁻¹, inv_nonneg.mpr hc.le⟩) :=
      TauCeti.Probability.isProbabilityMeasure_marchenkoPastur _
    simp
  · have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp
    simp_rw [mul_pow, integral_const_mul]
    rw [TauCeti.Probability.integral_pow_marchenkoPastur yMP p, Finset.mul_sum,
      limitingNoncrossingMoment_of_one_le _ c hp1]
    have hmaps : ∀ π ∈ (Finset.univ : Finset
        (TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin p)))),
        #π.1.parts ∈ Finset.Icc 1 p := fun π _ ↦ by
      refine Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr fun he ↦ ?_),
        π.1.card_parts_le_card.trans_eq (by simp)⟩
      have hu := Finpartition.parts_eq_empty_iff.mp he
      have : Nonempty (Fin p) := ⟨⟨0, hp1⟩⟩
      exact Finset.univ_nonempty.ne_empty hu
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    obtain ⟨hs1, hsp⟩ := Finset.mem_Icc.mp hs
    have hterm : ∀ π ∈ (Finset.univ : Finset
        (TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin p)))).filter
        (fun π ↦ #π.1.parts = s),
        c ^ p * (yMP : ℝ) ^ (p - #π.1.parts) = c ^ s := fun π hπ ↦ by
      rw [(Finset.mem_filter.mp hπ).2]
      change c ^ p * c⁻¹ ^ (p - s) = c ^ s
      have hps : s + (p - s) = p := Nat.add_sub_of_le hsp
      calc
        c ^ p * c⁻¹ ^ (p - s) = c ^ (s + (p - s)) * c⁻¹ ^ (p - s) := by rw [hps]
        _ = c ^ s * (c * c⁻¹) ^ (p - s) := by rw [pow_add, mul_assoc, ← mul_pow]
        _ = c ^ s := by rw [mul_inv_cancel₀ hc.ne', one_pow, mul_one]
    have hcard : #((Finset.univ : Finset
        (TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin p)))).filter
        (fun π ↦ #π.1.parts = s)) = #(leadingCanonicalSeqFinset s p) := by
      have hcard_sub := Fintype.card_congr (leadingCanonicalSeqEquivNoncrossingPartition hs1 p)
      rw [Fintype.card_coe, Fintype.card_subtype] at hcard_sub
      exact hcard_sub.symm
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.prod_const_one, Finset.sum_const, hcard, nsmul_eq_mul]
    ring

/-- When $\tau_\alpha \equiv 1$ and $\|\xi\| = 1$ almost surely, both `expectedTensorESD` and
almost surely `tensorESD` converge weakly to the scaled Marchenko--Pastur probability measure
$(\mu_{\mathrm{MP}, c^{-1}})_*(x \mapsto c x)$. -/
theorem tendsto_tensorESD_map_marchenkoPastur_of_ae_norm_eq_one
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) (hae : ∀ᵐ ω ∂P, ‖ξ ω‖ = 1) :
    let μMP : ProbabilityMeasure ℝ :=
      ⟨(TauCeti.Probability.marchenkoPastur ⟨c⁻¹, inv_nonneg.mpr hreg.c_pos.le⟩).map
        (fun x : ℝ ↦ c * x),
        (Measure.isProbabilityMeasure_map_iff
          (measurable_const_mul c).aemeasurable).mpr
          (TauCeti.Probability.isProbabilityMeasure_marchenkoPastur _)⟩
    Filter.Tendsto
      (fun n : ℕ+ ↦ expectedTensorESD n (fun _ ↦ 1) (y n) P (hy n).aemeasurable_entry)
      Filter.atTop (nhds μMP) ∧
    (∀ᵐ ω ∂P, Filter.Tendsto
      (fun n : ℕ+ ↦ tensorESD n (fun _ ↦ 1) (fun α l j ↦ y n α l j ω))
      Filter.atTop (nhds μMP)) := by
  intro μMP
  have hτ1 : IsConvergentWeightSeq (fun _ ↦ 1) (fun _ ↦ 1) := by
    refine ⟨fun _ ↦ zero_le_one, fun _ _ ↦ zero_lt_one, fun q _ ↦ ?_⟩
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun r hr ↦ ?_⟩)
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [one_div, inv_mul_cancel₀ hr0]
  have hmTau1 : ∀ q : ℕ, 1 ≤ q → (1 : ℝ) ≤ (1 : ℝ) ^ q * (q : ℝ) ^ q := fun q hq ↦ by
    rw [one_pow, one_mul]
    exact one_le_pow₀ (by exact_mod_cast hq)
  obtain ⟨μ, ⟨hμ_mom, hdet, hexp, hae_w⟩, -⟩ :=
    existsUnique_limitingMeasure_and_tendsto_tensorESD_of_ae_norm_eq_one
      hξ hmix hreg hτ1 hy hae zero_lt_one hmTau1
  have hμ_eq : μMP = μ := hdet.eq_of_forall_integral_pow_eq fun p ↦
    ⟨integrable_pow_map_marchenkoPastur hreg.c_pos p,
      (integral_pow_map_marchenkoPastur_eq_limitingNoncrossingMoment hreg.c_pos p).trans
        (hμ_mom p).2.symm⟩
  rw [hμ_eq]
  exact ⟨hexp, hae_w⟩

end UnitModulusRegime

/-! ### Sublinear Fold Regime $k / n \to 0$ -/

section SublinearRegime

variable {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
  {k m : ℕ+ → ℕ} {c : ℝ} {τ mTau : ℕ → ℝ}
  {y : (n : ℕ+) → Fin (m n) → Fin (k n) → Fin n → Ω → ℂ}

/-- In the sublinear fold regime $k(n) / n \to 0$, the expected $p$-th normalized spectral moment
$n^{-k} \mathbb{E}[\mathrm{Re}\,\mathrm{Tr}\, \widetilde{M}_{n,k,m}^p]$ converges to
`limitingNoncrossingMoment mTau c p` for every fixed $p \ge 1$. -/
theorem tendsto_integral_re_trace_normalizedTensorSampleCov_pow_of_tendsto_div_zero
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P)
    (hk : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop (nhds 0))
    {p : ℕ} (hp : 1 ≤ p) :
    Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℝ) ^ k n) *
      ∫ ω, ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P)
      Filter.atTop (nhds (limitingNoncrossingMoment mTau c p)) :=
  tendsto_of_tendsto_div_one
    (fun n ↦ (normalizedMomentMainTerm_pos hξ hreg.c_pos hτ n.pos (k n) hp).ne')
    (tendsto_integral_re_trace_normalizedTensorSampleCov_pow_div_mainTerm hξ hmix hreg hτ hy hp)
    (tendsto_normalizedMomentMainTerm_of_tendsto_div_zero hξ mTau c hp hk)

/-- Complex-trace version of the expected normalized moment limit in the sublinear fold regime
$k(n) / n \to 0$. -/
theorem tendsto_integral_trace_normalizedTensorSampleCov_pow_of_tendsto_div_zero
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P)
    (hk : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop (nhds 0))
    {p : ℕ} (hp : 1 ≤ p) :
    Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℂ) ^ k n) *
      ∫ ω, (normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace ∂P)
      Filter.atTop (nhds (limitingNoncrossingMoment mTau c p : ℂ)) :=
  tendsto_integral_complex_trace_of_tendsto_re P τ y
    (tendsto_integral_re_trace_normalizedTensorSampleCov_pow_of_tendsto_div_zero
      hξ hmix hreg hτ hy hk hp)

/-- Simultaneous almost sure convergence of all fixed-order normalized spectral moments ($p \ge 1$)
to `limitingNoncrossingMoment mTau c p` when $k(n) / n \to 0$. -/
theorem ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_of_tendsto_div_zero
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P)
    (hk : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop (nhds 0)) :
    ∀ᵐ ω ∂P, ∀ p : ℕ, 1 ≤ p → Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℝ) ^ k n) *
      ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re)
      Filter.atTop (nhds (limitingNoncrossingMoment mTau c p)) := by
  filter_upwards [ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_div_mainTerm
    hξ hmix hreg hτ hy] with ω hω p hp
  exact tendsto_of_tendsto_div_one
    (fun n ↦ (normalizedMomentMainTerm_pos hξ hreg.c_pos hτ n.pos (k n) hp).ne')
    (hω p hp)
    (tendsto_normalizedMomentMainTerm_of_tendsto_div_zero hξ mTau c hp hk)

/-- Per-order almost sure convergence of the $p$-th normalized spectral moment ($p \ge 1$) when
$k(n) / n \to 0$. -/
theorem ae_tendsto_re_trace_normalizedTensorSampleCov_pow_of_tendsto_div_zero
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P)
    (hk : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop (nhds 0))
    {p : ℕ} (hp : 1 ≤ p) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℝ) ^ k n) *
      ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re)
      Filter.atTop (nhds (limitingNoncrossingMoment mTau c p)) :=
  (ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_of_tendsto_div_zero
    hξ hmix hreg hτ hy hk).mono fun _ hω ↦ hω p hp

/-- Complex-trace per-order almost sure normalized moment limit ($p \ge 1$) when
$k(n) / n \to 0$. -/
theorem ae_tendsto_trace_normalizedTensorSampleCov_pow_of_tendsto_div_zero
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P)
    (hk : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop (nhds 0))
    {p : ℕ} (hp : 1 ≤ p) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℂ) ^ k n) *
      (normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace)
      Filter.atTop (nhds (limitingNoncrossingMoment mTau c p : ℂ)) :=
  (ae_tendsto_re_trace_normalizedTensorSampleCov_pow_of_tendsto_div_zero
    hξ hmix hreg hτ hy hk hp).mono fun ω hω ↦
      tendsto_complex_trace_of_tendsto_re τ (fun n α l b ↦ y n α l b ω) hω

/-- Weak convergence of `expectedTensorESD` and almost sure weak convergence of `tensorESD` to a
unique moment-determinate probability measure in the sublinear fold regime $k(n) / n \to 0$ under
Carleman weight growth $m_q^{(\tau)} \le A^q q^q$. -/
theorem existsUnique_limitingMeasure_and_tendsto_tensorESD_of_tendsto_div_zero
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P)
    (hk : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop (nhds 0))
    {A : ℝ} (hA : 0 < A) (hmTau : ∀ q : ℕ, 1 ≤ q → mTau q ≤ A ^ q * (q : ℝ) ^ q) :
    ∃! μ : ProbabilityMeasure ℝ,
      (∀ p : ℕ, Integrable (fun x : ℝ ↦ x ^ p) (μ : Measure ℝ) ∧
        ∫ x : ℝ, x ^ p ∂(μ : Measure ℝ) = limitingNoncrossingMoment mTau c p) ∧
      IsMomentDeterminate μ ∧
      Filter.Tendsto
        (fun n : ℕ+ ↦ expectedTensorESD n τ (y n) P (hy n).aemeasurable_entry)
        Filter.atTop (nhds μ) ∧
      (∀ᵐ ω ∂P, Filter.Tendsto
        (fun n : ℕ+ ↦ tensorESD n τ (fun α l j ↦ y n α l j ω))
        Filter.atTop (nhds μ)) :=
  existsUnique_limitingMeasure_and_tendsto_tensorESD_of_tendsto_moments hξ hreg hτ hy hA hmTau
    (fun _ hp ↦ tendsto_integral_re_trace_normalizedTensorSampleCov_pow_of_tendsto_div_zero
      hξ hmix hreg hτ hy hk hp)
    (ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_of_tendsto_div_zero
      hξ hmix hreg hτ hy hk)

end SublinearRegime

/-! ### Linear Fold Regime $k / n = O(1)$ and $k / n \to d$ -/

section LinearRegime

/-- Fourth-moment exponentially deformed non-crossing moment sequence
$\sum_{s=1}^p c^s \sum_{\alpha \in \mathcal{C}_{s,p}^{(1)}}
(\prod_{a=1}^s m_{\deg_a(\alpha)}^{(\tau)})
\exp(d (m_4 - 1) \sum_{a=1}^s \binom{\deg_a(\alpha)}{2})$ for $p \ge 1$, normalized by $1$ at
$p = 0$. -/
noncomputable def deformedNoncrossingMoment (mTau : ℕ → ℝ) (c m4 d : ℝ) (p : ℕ) : ℝ :=
  if p = 0 then 1
  else ∑ s ∈ Finset.Icc 1 p, c ^ s * ∑ α ∈ leadingCanonicalSeqFinset s p,
    (∏ a : Fin s, mTau (seqDeg a α)) *
      Real.exp (d * (m4 - 1) * ∑ a : Fin s, ((seqDeg a α).choose 2 : ℝ))

theorem deformedNoncrossingMoment_def (mTau : ℕ → ℝ) (c m4 d : ℝ) (p : ℕ) :
    deformedNoncrossingMoment mTau c m4 d p =
      if p = 0 then 1
      else ∑ s ∈ Finset.Icc 1 p, c ^ s * ∑ α ∈ leadingCanonicalSeqFinset s p,
        (∏ a : Fin s, mTau (seqDeg a α)) *
          Real.exp (d * (m4 - 1) * ∑ a : Fin s, ((seqDeg a α).choose 2 : ℝ)) := by rfl

/-- Normalization `deformedNoncrossingMoment mTau c m4 d 0 = 1`. -/
@[simp, grind =]
theorem deformedNoncrossingMoment_zero (mTau : ℕ → ℝ) (c m4 d : ℝ) :
    deformedNoncrossingMoment mTau c m4 d 0 = 1 := by
  rw [deformedNoncrossingMoment_def]; simp

/-- Explicit sum formula for `deformedNoncrossingMoment` when $p \ge 1$. -/
theorem deformedNoncrossingMoment_of_one_le (mTau : ℕ → ℝ) (c m4 d : ℝ) {p : ℕ} (hp : 1 ≤ p) :
    deformedNoncrossingMoment mTau c m4 d p =
      ∑ s ∈ Finset.Icc 1 p, c ^ s * ∑ α ∈ leadingCanonicalSeqFinset s p,
        (∏ a : Fin s, mTau (seqDeg a α)) *
          Real.exp (d * (m4 - 1) * ∑ a : Fin s, ((seqDeg a α).choose 2 : ℝ)) := by
  rw [deformedNoncrossingMoment_def]
  split_ifs with hp0
  · omega
  · rfl

/-- At $d = 0$, `deformedNoncrossingMoment` reduces identically to `limitingNoncrossingMoment`. -/
@[simp]
theorem deformedNoncrossingMoment_zero_right (mTau : ℕ → ℝ) (c m4 : ℝ) (p : ℕ) :
    deformedNoncrossingMoment mTau c m4 0 p = limitingNoncrossingMoment mTau c p := by
  rw [deformedNoncrossingMoment_def, limitingNoncrossingMoment_def]
  split_ifs with hp0
  · rfl
  · simp [Real.exp_zero]

/-- At $m_4 = 1$, `deformedNoncrossingMoment` reduces identically to `limitingNoncrossingMoment`. -/
@[simp]
theorem deformedNoncrossingMoment_one_moment (mTau : ℕ → ℝ) (c d : ℝ) (p : ℕ) :
    deformedNoncrossingMoment mTau c 1 d p = limitingNoncrossingMoment mTau c p := by
  rw [deformedNoncrossingMoment_def, limitingNoncrossingMoment_def]
  split_ifs with hp0
  · rfl
  · simp [Real.exp_zero]

variable {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
  {k m : ℕ+ → ℕ} {c : ℝ} {τ mTau : ℕ → ℝ}
  {y : (n : ℕ+) → Fin (m n) → Fin (k n) → Fin n → Ω → ℂ}

private lemma tendsto_sub_exp_of_tendsto_div_mainTerm
    (hξ : IsAdmissibleBaseEntry ξ P) (hreg : IsAsymptoticTensorRegime k m c)
    (hτ : IsConvergentWeightSeq τ mTau) {p : ℕ} (hp : 1 ≤ p)
    (hk : (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) =O[Filter.atTop] (fun _ : ℕ+ ↦ (1 : ℝ)))
    {X : ℕ+ → ℝ}
    (hdiv : Filter.Tendsto (fun n : ℕ+ ↦
      X n / normalizedMomentMainTerm (absMoment ξ P) mTau c (n : ℕ) (k n) p)
      Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n : ℕ+ ↦
      X n - ∑ s ∈ Finset.Icc 1 p, c ^ s * ∑ α ∈ leadingCanonicalSeqFinset s p,
        (∏ a : Fin s, mTau (seqDeg a α)) *
          Real.exp (((k n : ℝ) / (n : ℕ)) * (absMoment ξ P 4 - 1) *
            ∑ a : Fin s, ((seqDeg a α).choose 2 : ℝ)))
      Filter.atTop (nhds 0) := by
  let Mseq : ℕ+ → ℝ := fun n ↦ normalizedMomentMainTerm (absMoment ξ P) mTau c (n : ℕ) (k n) p
  let Gseq : ℕ+ → ℝ := fun n ↦ ∑ s ∈ Finset.Icc 1 p, c ^ s * ∑ α ∈ leadingCanonicalSeqFinset s p,
    (∏ a : Fin s, mTau (seqDeg a α)) *
      Real.exp (((k n : ℝ) / (n : ℕ)) * (absMoment ξ P 4 - 1) *
        ∑ a : Fin s, ((seqDeg a α).choose 2 : ℝ))
  have hMG : Filter.Tendsto (fun n : ℕ+ ↦ Mseq n - Gseq n) Filter.atTop (nhds 0) :=
    tendsto_normalizedMomentMainTerm_sub_exp_of_isBigO hξ mTau c hp hk
  obtain ⟨K₀, hK₀⟩ := hk.bound
  let K : ℝ := max K₀ 0
  have hev_k : ∀ᶠ n : ℕ+ in Filter.atTop, (k n : ℝ) / (n : ℕ) ≤ K :=
    hK₀.mono fun n hn ↦ by
      rw [Real.norm_of_nonneg (by positivity), norm_one, mul_one] at hn
      exact hn.trans (le_max_left _ _)
  let B : ℝ := ∑ s ∈ Finset.Icc 1 p, c ^ s * ∑ α ∈ leadingCanonicalSeqFinset s p,
    (∏ a : Fin s, mTau (seqDeg a α)) *
      Real.exp (K * (absMoment ξ P 4 - 1) * ∑ a : Fin s, ((seqDeg a α).choose 2 : ℝ))
  have hdeg_pos : ∀ {s : ℕ} {α : Fin p → Fin s}, α ∈ leadingCanonicalSeqFinset s p →
      ∀ a : Fin s, 1 ≤ seqDeg a α := fun hα a ↦ by
    obtain ⟨u, rfl⟩ := (isCanonicalSeq_iff.mp
      (mem_canonicalSeqFinset.mp (leadingCanonicalSeqFinset_subset_canonicalSeqFinset _ p hα))).1 a
    rw [seqDeg_def]
    exact Finset.card_pos.mpr ⟨u, by simp⟩
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun s _ ↦ mul_nonneg (pow_nonneg hreg.c_pos.le s)
    (Finset.sum_nonneg fun α hα ↦ mul_nonneg
      (Finset.prod_nonneg fun a _ ↦ (hτ.limit_pos _ (hdeg_pos hα a)).le)
      (Real.exp_pos _).le)
  have hev_M : ∀ᶠ n : ℕ+ in Filter.atTop, Mseq n ≤ B + 1 := by
    filter_upwards [hev_k, hMG.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with n hkn hdist
    rw [Real.dist_eq, sub_zero] at hdist
    have hm4_nn : 0 ≤ absMoment ξ P 4 - 1 := sub_nonneg.mpr (one_le_absMoment_four hξ)
    have hG_le : Gseq n ≤ B := Finset.sum_le_sum fun s _ ↦
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α hα ↦
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkn hm4_nn)
            (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)))
          (Finset.prod_nonneg fun a _ ↦ (hτ.limit_pos _ (hdeg_pos hα a)).le))
        (pow_nonneg hreg.c_pos.le s)
    linarith [(le_abs_self (Mseq n - Gseq n)).trans_lt hdist]
  have hXM : Filter.Tendsto (fun n : ℕ+ ↦ X n - Mseq n) Filter.atTop (nhds 0) := by
    have hsub1 : Filter.Tendsto (fun n : ℕ+ ↦ |X n / Mseq n - 1| * (B + 1))
        Filter.atTop (nhds 0) := by
      simpa only [sub_self, abs_zero, zero_mul] using
        ((hdiv.sub_const 1).abs).mul_const (B + 1)
    refine squeeze_zero_norm' (hev_M.mono fun n hMn ↦ ?_) hsub1
    have hM_pos : 0 < Mseq n := normalizedMomentMainTerm_pos hξ hreg.c_pos hτ n.pos (k n) hp
    have hfac : X n - Mseq n = (X n / Mseq n - 1) * Mseq n := by
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hM_pos.ne']
    rw [Real.norm_eq_abs, hfac, abs_mul, abs_of_pos hM_pos]
    exact mul_le_mul_of_nonneg_left hMn (abs_nonneg _)
  simpa only [sub_add_sub_cancel, add_zero] using hXM.add hMG

/-- In the linear fold regime $k(n) / n = O(1)$, the expected $p$-th normalized spectral moment
($p \ge 1$) is approximated within $o(1)$ by the fourth-moment exponentially deformed non-crossing
sum. -/
theorem tendsto_integral_re_trace_normalizedTensorSampleCov_pow_sub_exp_of_isBigO
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P)
    (hk : (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) =O[Filter.atTop] (fun _ : ℕ+ ↦ (1 : ℝ)))
    {p : ℕ} (hp : 1 ≤ p) :
    Filter.Tendsto (fun n : ℕ+ ↦
      (1 / ((n : ℕ) : ℝ) ^ k n) *
        ∫ ω, ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P -
      ∑ s ∈ Finset.Icc 1 p, c ^ s * ∑ α ∈ leadingCanonicalSeqFinset s p,
        (∏ a : Fin s, mTau (seqDeg a α)) *
          Real.exp (((k n : ℝ) / (n : ℕ)) * (absMoment ξ P 4 - 1) *
            ∑ a : Fin s, ((seqDeg a α).choose 2 : ℝ)))
      Filter.atTop (nhds 0) :=
  tendsto_sub_exp_of_tendsto_div_mainTerm hξ hreg hτ hp hk
    (tendsto_integral_re_trace_normalizedTensorSampleCov_pow_div_mainTerm hξ hmix hreg hτ hy hp)

/-- Complex-trace $o(1)$ expectation asymptotic formula in the linear fold regime
$k(n) / n = O(1)$. -/
theorem tendsto_integral_trace_normalizedTensorSampleCov_pow_sub_exp_of_isBigO
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P)
    (hk : (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) =O[Filter.atTop] (fun _ : ℕ+ ↦ (1 : ℝ)))
    {p : ℕ} (hp : 1 ≤ p) :
    Filter.Tendsto (fun n : ℕ+ ↦
      (1 / ((n : ℕ) : ℂ) ^ k n) *
        ∫ ω, (normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace ∂P -
      ((∑ s ∈ Finset.Icc 1 p, c ^ s * ∑ α ∈ leadingCanonicalSeqFinset s p,
        (∏ a : Fin s, mTau (seqDeg a α)) *
          Real.exp (((k n : ℝ) / (n : ℕ)) * (absMoment ξ P 4 - 1) *
            ∑ a : Fin s, ((seqDeg a α).choose 2 : ℝ)) : ℝ) : ℂ))
      Filter.atTop (nhds (0 : ℂ)) := by
  have hreal := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_integral_re_trace_normalizedTensorSampleCov_pow_sub_exp_of_isBigO
      hξ hmix hreg hτ hy hk hp)
  rw [Complex.ofReal_zero] at hreal
  refine hreal.congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [integral_trace_norm_pow_eq_ofReal_re P τ (y n) p]; push_cast; rfl

/-- Simultaneous almost sure $o(1)$ asymptotic formula across all fixed orders $p \ge 1$ in the
linear fold regime $k(n) / n = O(1)$. -/
theorem ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_sub_exp_of_isBigO
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P)
    (hk : (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) =O[Filter.atTop] (fun _ : ℕ+ ↦ (1 : ℝ))) :
    ∀ᵐ ω ∂P, ∀ p : ℕ, 1 ≤ p → Filter.Tendsto (fun n : ℕ+ ↦
      (1 / ((n : ℕ) : ℝ) ^ k n) *
        ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re -
      ∑ s ∈ Finset.Icc 1 p, c ^ s * ∑ α ∈ leadingCanonicalSeqFinset s p,
        (∏ a : Fin s, mTau (seqDeg a α)) *
          Real.exp (((k n : ℝ) / (n : ℕ)) * (absMoment ξ P 4 - 1) *
            ∑ a : Fin s, ((seqDeg a α).choose 2 : ℝ)))
      Filter.atTop (nhds 0) := by
  filter_upwards [ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_div_mainTerm
    hξ hmix hreg hτ hy] with ω hω p hp
  exact tendsto_sub_exp_of_tendsto_div_mainTerm hξ hreg hτ hp hk (hω p hp)

/-- Per-order almost sure $o(1)$ asymptotic formula for fixed $p \ge 1$ in the linear fold regime
$k(n) / n = O(1)$. -/
theorem ae_tendsto_re_trace_normalizedTensorSampleCov_pow_sub_exp_of_isBigO
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P)
    (hk : (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) =O[Filter.atTop] (fun _ : ℕ+ ↦ (1 : ℝ)))
    {p : ℕ} (hp : 1 ≤ p) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ+ ↦
      (1 / ((n : ℕ) : ℝ) ^ k n) *
        ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re -
      ∑ s ∈ Finset.Icc 1 p, c ^ s * ∑ α ∈ leadingCanonicalSeqFinset s p,
        (∏ a : Fin s, mTau (seqDeg a α)) *
          Real.exp (((k n : ℝ) / (n : ℕ)) * (absMoment ξ P 4 - 1) *
            ∑ a : Fin s, ((seqDeg a α).choose 2 : ℝ)))
      Filter.atTop (nhds 0) :=
  (ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_sub_exp_of_isBigO
    hξ hmix hreg hτ hy hk).mono fun _ hω ↦ hω p hp

/-- When $k(n) / n \to d$, the expected $p$-th normalized spectral moment ($p \ge 1$) converges to
the fourth-moment exponentially deformed non-crossing moment sum. -/
theorem tendsto_integral_re_trace_normalizedTensorSampleCov_pow_of_tendsto_div
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) {d : ℝ}
    (hk : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop (nhds d))
    {p : ℕ} (hp : 1 ≤ p) :
    Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℝ) ^ k n) *
      ∫ ω, ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P)
      Filter.atTop
      (nhds (∑ s ∈ Finset.Icc 1 p, c ^ s * ∑ α ∈ leadingCanonicalSeqFinset s p,
        (∏ a : Fin s, mTau (seqDeg a α)) *
          Real.exp (d * (absMoment ξ P 4 - 1) *
            ∑ a : Fin s, ((seqDeg a α).choose 2 : ℝ)))) :=
  tendsto_of_tendsto_div_one
    (fun n ↦ (normalizedMomentMainTerm_pos hξ hreg.c_pos hτ n.pos (k n) hp).ne')
    (tendsto_integral_re_trace_normalizedTensorSampleCov_pow_div_mainTerm hξ hmix hreg hτ hy hp)
    (tendsto_normalizedMomentMainTerm_of_tendsto_div hξ mTau c d hp hk)

/-- Complex-trace expected normalized moment limit ($p \ge 1$) when $k(n) / n \to d$. -/
theorem tendsto_integral_trace_normalizedTensorSampleCov_pow_of_tendsto_div
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) {d : ℝ}
    (hk : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop (nhds d))
    {p : ℕ} (hp : 1 ≤ p) :
    Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℂ) ^ k n) *
      ∫ ω, (normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace ∂P)
      Filter.atTop
      (nhds ((∑ s ∈ Finset.Icc 1 p, c ^ s * ∑ α ∈ leadingCanonicalSeqFinset s p,
        (∏ a : Fin s, mTau (seqDeg a α)) *
          Real.exp (d * (absMoment ξ P 4 - 1) *
            ∑ a : Fin s, ((seqDeg a α).choose 2 : ℝ)) : ℝ) : ℂ)) :=
  tendsto_integral_complex_trace_of_tendsto_re P τ y
    (tendsto_integral_re_trace_normalizedTensorSampleCov_pow_of_tendsto_div
      hξ hmix hreg hτ hy hk hp)

/-- Simultaneous almost sure convergence of all fixed-order normalized spectral moments ($p \ge 1$)
when $k(n) / n \to d$. -/
theorem ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_of_tendsto_div
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) {d : ℝ}
    (hk : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop (nhds d)) :
    ∀ᵐ ω ∂P, ∀ p : ℕ, 1 ≤ p → Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℝ) ^ k n) *
      ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re)
      Filter.atTop
      (nhds (∑ s ∈ Finset.Icc 1 p, c ^ s * ∑ α ∈ leadingCanonicalSeqFinset s p,
        (∏ a : Fin s, mTau (seqDeg a α)) *
          Real.exp (d * (absMoment ξ P 4 - 1) *
            ∑ a : Fin s, ((seqDeg a α).choose 2 : ℝ)))) := by
  filter_upwards [ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_div_mainTerm
    hξ hmix hreg hτ hy] with ω hω p hp
  exact tendsto_of_tendsto_div_one
    (fun n ↦ (normalizedMomentMainTerm_pos hξ hreg.c_pos hτ n.pos (k n) hp).ne')
    (hω p hp)
    (tendsto_normalizedMomentMainTerm_of_tendsto_div hξ mTau c d hp hk)

/-- Per-order almost sure convergence of the $p$-th normalized spectral moment ($p \ge 1$) when
$k(n) / n \to d$. -/
theorem ae_tendsto_re_trace_normalizedTensorSampleCov_pow_of_tendsto_div
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) {d : ℝ}
    (hk : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop (nhds d))
    {p : ℕ} (hp : 1 ≤ p) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℝ) ^ k n) *
      ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re)
      Filter.atTop
      (nhds (∑ s ∈ Finset.Icc 1 p, c ^ s * ∑ α ∈ leadingCanonicalSeqFinset s p,
        (∏ a : Fin s, mTau (seqDeg a α)) *
          Real.exp (d * (absMoment ξ P 4 - 1) *
            ∑ a : Fin s, ((seqDeg a α).choose 2 : ℝ)))) :=
  (ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_of_tendsto_div
    hξ hmix hreg hτ hy hk).mono fun _ hω ↦ hω p hp

/-- Complex-trace per-order almost sure normalized moment limit ($p \ge 1$) when
$k(n) / n \to d$. -/
theorem ae_tendsto_trace_normalizedTensorSampleCov_pow_of_tendsto_div
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) {d : ℝ}
    (hk : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop (nhds d))
    {p : ℕ} (hp : 1 ≤ p) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℂ) ^ k n) *
      (normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace)
      Filter.atTop
      (nhds ((∑ s ∈ Finset.Icc 1 p, c ^ s * ∑ α ∈ leadingCanonicalSeqFinset s p,
        (∏ a : Fin s, mTau (seqDeg a α)) *
          Real.exp (d * (absMoment ξ P 4 - 1) *
            ∑ a : Fin s, ((seqDeg a α).choose 2 : ℝ)) : ℝ) : ℂ)) :=
  (ae_tendsto_re_trace_normalizedTensorSampleCov_pow_of_tendsto_div
    hξ hmix hreg hτ hy hk hp).mono fun ω hω ↦
      tendsto_complex_trace_of_tendsto_re τ (fun n α l b ↦ y n α l b ω) hω

/-- Reformulation of the linear-regime expected moment limit ($p \ge 1$) in terms of
`deformedNoncrossingMoment`. -/
theorem tendsto_deformedNoncrossingMoment_integral_of_tendsto_div
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) {d : ℝ}
    (hk : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop (nhds d))
    {p : ℕ} (hp : 1 ≤ p) :
    Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℝ) ^ k n) *
      ∫ ω, ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P)
      Filter.atTop (nhds (deformedNoncrossingMoment mTau c (absMoment ξ P 4) d p)) := by
  rw [deformedNoncrossingMoment_of_one_le _ _ _ _ hp]
  exact tendsto_integral_re_trace_normalizedTensorSampleCov_pow_of_tendsto_div
    hξ hmix hreg hτ hy hk hp

/-- Simultaneous almost sure linear-regime moment convergence ($p \ge 1$) expressed via
`deformedNoncrossingMoment`. -/
theorem ae_forall_tendsto_deformedNoncrossingMoment_of_tendsto_div
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) {d : ℝ}
    (hk : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop (nhds d)) :
    ∀ᵐ ω ∂P, ∀ p : ℕ, 1 ≤ p → Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℝ) ^ k n) *
      ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re)
      Filter.atTop (nhds (deformedNoncrossingMoment mTau c (absMoment ξ P 4) d p)) := by
  filter_upwards [ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_of_tendsto_div
    hξ hmix hreg hτ hy hk] with ω hω p hp
  rw [deformedNoncrossingMoment_of_one_le _ _ _ _ hp]
  exact hω p hp

/-- Specialization of the linear-regime expected moment limit at $d = 0$: taking $d = 0$ in
`tendsto_deformedNoncrossingMoment_integral_of_tendsto_div` reduces directly to the sublinear
expected moment limit via `deformedNoncrossingMoment_zero_right`. -/
theorem tendsto_integral_re_trace_normalizedTensorSampleCov_pow_of_tendsto_div_zero_of_linear
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P)
    (hk : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop (nhds 0))
    {p : ℕ} (hp : 1 ≤ p) :
    Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℝ) ^ k n) *
      ∫ ω, ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P)
      Filter.atTop (nhds (limitingNoncrossingMoment mTau c p)) := by
  simpa only [deformedNoncrossingMoment_zero_right] using
    tendsto_deformedNoncrossingMoment_integral_of_tendsto_div hξ hmix hreg hτ hy hk hp

/-- Specialization of the linear-regime simultaneous almost sure moment limit at $d = 0$: taking
$d = 0$ in `ae_forall_tendsto_deformedNoncrossingMoment_of_tendsto_div` reduces directly to the
sublinear almost sure moment limit via `deformedNoncrossingMoment_zero_right`. -/
theorem ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_of_tendsto_div_zero_of_linear
    (hξ : IsAdmissibleBaseEntry ξ P) (hmix : IsUnitDiffMixedMomentZero ξ P)
    (hreg : IsAsymptoticTensorRegime k m c) (hτ : IsConvergentWeightSeq τ mTau)
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P)
    (hk : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop (nhds 0)) :
    ∀ᵐ ω ∂P, ∀ p : ℕ, 1 ≤ p → Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℝ) ^ k n) *
      ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re)
      Filter.atTop (nhds (limitingNoncrossingMoment mTau c p)) := by
  filter_upwards [ae_forall_tendsto_deformedNoncrossingMoment_of_tendsto_div
    hξ hmix hreg hτ hy hk] with ω hω p hp
  simpa only [deformedNoncrossingMoment_zero_right] using hω p hp

end LinearRegime

/-! ### Concrete Probability-Space Specializations -/

section ConcreteSpecializations

private noncomputable def injectiveWeightSeq (j : ℕ) : ℝ :=
  alternatingWeightSeq j + (1 / 2 : ℝ) ^ (j + 1)

private lemma half_pow_pos (j : ℕ) : 0 < (1 / 2 : ℝ) ^ (j + 1) := by positivity

private lemma half_pow_le_half (j : ℕ) : (1 / 2 : ℝ) ^ (j + 1) ≤ 1 / 2 := by
  have h : (1 / 2 : ℝ) ^ (j + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ (Nat.zero_le j))
  simpa only [pow_one] using h

private lemma injective_injectiveWeightSeq : Function.Injective injectiveWeightSeq := by
  intro i j hij
  dsimp only [injectiveWeightSeq] at hij
  rw [alternatingWeightSeq_def, alternatingWeightSeq_def] at hij
  have hi_pos : 0 < (1 / 2 : ℝ) ^ (i + 1) := half_pow_pos i
  have hj_pos : 0 < (1 / 2 : ℝ) ^ (j + 1) := half_pow_pos j
  have hi_le : (1 / 2 : ℝ) ^ (i + 1) ≤ 1 / 2 := half_pow_le_half i
  have hj_le : (1 / 2 : ℝ) ^ (j + 1) ≤ 1 / 2 := half_pow_le_half j
  split_ifs at hij with hi hj hj
  · have hpow : (1 / 2 : ℝ) ^ (i + 1) = (1 / 2 : ℝ) ^ (j + 1) := by linarith
    have hsucc : i + 1 = j + 1 :=
      pow_right_injective₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≠ 1) hpow
    omega
  · linarith
  · linarith
  · have hpow : (1 / 2 : ℝ) ^ (i + 1) = (1 / 2 : ℝ) ^ (j + 1) := by linarith
    have hsucc : i + 1 = j + 1 :=
      pow_right_injective₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≠ 1) hpow
    omega

private lemma sum_range_half_pow_le : ∀ m : ℕ,
    ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2 : ℝ) ^ m
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ, sum_range_half_pow_le m, pow_succ]
      ring

private lemma pow_add_sub_pow_le {a d : ℝ} (ha : 0 ≤ a) (ha2 : a ≤ 2) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    ∀ q : ℕ, (a + d) ^ q - a ^ q ≤ (q : ℝ) * (3 : ℝ) ^ q * d
  | 0 => by simp
  | q + 1 => by
      have ih := pow_add_sub_pow_le ha ha2 hd hd1 q
      have hdiff_nn : 0 ≤ (a + d) ^ q - a ^ q :=
        sub_nonneg.mpr (pow_le_pow_left₀ ha (by linarith) q)
      have ha_pow : a ^ q ≤ (3 : ℝ) ^ q := pow_le_pow_left₀ ha (by linarith) q
      have h3_le : (3 : ℝ) ^ q ≤ (3 : ℝ) ^ (q + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_succ q)
      have h1 : (a + d) * ((a + d) ^ q - a ^ q) ≤ 3 * ((q : ℝ) * (3 : ℝ) ^ q * d) :=
        (mul_le_mul_of_nonneg_right (by linarith : a + d ≤ 3) hdiff_nn).trans
          (mul_le_mul_of_nonneg_left ih (by norm_num))
      have h2 : d * a ^ q ≤ (3 : ℝ) ^ (q + 1) * d := by
        calc
          d * a ^ q ≤ d * (3 : ℝ) ^ q := mul_le_mul_of_nonneg_left ha_pow hd
          _ ≤ d * (3 : ℝ) ^ (q + 1) := mul_le_mul_of_nonneg_left h3_le hd
          _ = (3 : ℝ) ^ (q + 1) * d := mul_comm _ _
      calc
        (a + d) ^ (q + 1) - a ^ (q + 1)
          = (a + d) * ((a + d) ^ q - a ^ q) + d * a ^ q := by ring
        _ ≤ 3 * ((q : ℝ) * (3 : ℝ) ^ q * d) + (3 : ℝ) ^ (q + 1) * d := add_le_add h1 h2
        _ = ((q + 1 : ℕ) : ℝ) * (3 : ℝ) ^ (q + 1) * d := by
            rw [pow_succ]; push_cast; ring

private lemma isConvergentWeightSeq_injectiveWeightSeq :
    IsConvergentWeightSeq injectiveWeightSeq alternatingWeightMoment := by
  refine ⟨fun j ↦ ?_, isConvergentWeightSeq_alternatingWeightSeq.limit_pos, fun q hq ↦ ?_⟩
  · dsimp only [injectiveWeightSeq]
    exact add_nonneg (isConvergentWeightSeq_alternatingWeightSeq.nonneg j) (half_pow_pos j).le
  · have hbase := isConvergentWeightSeq_alternatingWeightSeq.tendsto_moment q hq
    have hdiff : Filter.Tendsto (fun m : ℕ ↦
        (1 / (m : ℝ)) * (∑ j ∈ Finset.range m, injectiveWeightSeq j ^ q) -
        (1 / (m : ℝ)) * (∑ j ∈ Finset.range m, alternatingWeightSeq j ^ q))
        Filter.atTop (nhds 0) := by
      have hzero : Filter.Tendsto (fun m : ℕ ↦ ((q : ℝ) * (3 : ℝ) ^ q) / (m : ℝ))
          Filter.atTop (nhds 0) :=
        tendsto_natCast_atTop_atTop.const_div_atTop ((q : ℝ) * (3 : ℝ) ^ q)
      refine squeeze_zero (fun m ↦ ?_) (fun m ↦ ?_) hzero
      · rw [← mul_sub, ← Finset.sum_sub_distrib]
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr ?_)
        dsimp only [injectiveWeightSeq]
        exact pow_le_pow_left₀ (isConvergentWeightSeq_alternatingWeightSeq.nonneg j)
          (le_add_of_nonneg_right (half_pow_pos j).le) q
      · rw [← mul_sub, ← Finset.sum_sub_distrib]
        have hsum_le : (∑ j ∈ Finset.range m,
            (injectiveWeightSeq j ^ q - alternatingWeightSeq j ^ q)) ≤
            (q : ℝ) * (3 : ℝ) ^ q := by
          calc
            ∑ j ∈ Finset.range m, (injectiveWeightSeq j ^ q - alternatingWeightSeq j ^ q)
              ≤ ∑ j ∈ Finset.range m, ((q : ℝ) * (3 : ℝ) ^ q * (1 / 2 : ℝ) ^ (j + 1)) := by
                  refine Finset.sum_le_sum fun j _ ↦ ?_
                  dsimp only [injectiveWeightSeq]
                  have ha_le : alternatingWeightSeq j ≤ 2 := by
                    rw [alternatingWeightSeq_def]; split_ifs <;> norm_num
                  exact pow_add_sub_pow_le
                    (isConvergentWeightSeq_alternatingWeightSeq.nonneg j) ha_le
                    (half_pow_pos j).le ((half_pow_le_half j).trans (by norm_num)) q
            _ = (q : ℝ) * (3 : ℝ) ^ q * ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + 1) := by
                  rw [← Finset.mul_sum]
            _ ≤ (q : ℝ) * (3 : ℝ) ^ q * 1 := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  rw [sum_range_half_pow_le m]
                  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]
            _ = (q : ℝ) * (3 : ℝ) ^ q := mul_one _
        calc
          (1 / (m : ℝ)) * ∑ j ∈ Finset.range m,
              (injectiveWeightSeq j ^ q - alternatingWeightSeq j ^ q)
            ≤ (1 / (m : ℝ)) * ((q : ℝ) * (3 : ℝ) ^ q) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = ((q : ℝ) * (3 : ℝ) ^ q) / (m : ℝ) := by ring
    simpa only [sub_add_cancel, zero_add] using hdiff.add hbase

/-- End-to-end concrete instantiation of unit-modulus weak convergence on the quadratic fold
schedule $k(n) = n^2$ with strictly injective Carleman weights: there exists a probability space
carrying an i.i.d. unit-modulus complex array whose empirical spectral distribution converges
weakly in expectation and almost surely to a unique moment-determinate probability measure. -/
theorem exists_unitModulus_quadFold_esd_convergence (cNat : ℕ+) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : Ω → ℂ) (y : (n : ℕ+) → Fin (quadSampleSeq cNat n) → Fin (quadFoldSeq n) → Fin n → Ω → ℂ)
      (τ mTau : ℕ → ℝ) (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P),
      IsAdmissibleBaseEntry ξ P ∧ IsOffDiagMixedMomentZero ξ P ∧ (∀ᵐ ω ∂P, ‖ξ ω‖ = 1) ∧
      absMoment ξ P 4 = 1 ∧ Function.Injective τ ∧
      IsConvergentWeightSeq τ mTau ∧
      ∃! μ : ProbabilityMeasure ℝ,
        (∀ p : ℕ, Integrable (fun x : ℝ ↦ x ^ p) (μ : Measure ℝ) ∧
          ∫ x : ℝ, x ^ p ∂(μ : Measure ℝ) = limitingNoncrossingMoment mTau (cNat : ℝ) p) ∧
        IsMomentDeterminate μ ∧
        Filter.Tendsto
          (fun n : ℕ+ ↦ expectedTensorESD n τ (y n) P (hy n).aemeasurable_entry)
          Filter.atTop (nhds μ) ∧
        (∀ᵐ ω ∂P, Filter.Tendsto
          (fun n : ℕ+ ↦ tensorESD n τ (fun α l j ↦ y n α l j ω))
          Filter.atTop (nhds μ)) := by
  let P₀ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let hreg := isAsymptoticTensorRegime_quadFoldSeq cNat
  let hξ := isAdmissibleBaseEntry_jointBaseEntry P₀ isAdmissibleBaseEntry_unitCircleEntry
    quadFoldSeq (quadSampleSeq cNat)
  let hoff := isOffDiagMixedMomentZero_jointBaseEntry P₀ measurable_unitCircleEntry
    isOffDiagMixedMomentZero_unitCircleEntry quadFoldSeq (quadSampleSeq cNat)
  let hae := ae_norm_jointBaseEntry_eq_one P₀ measurable_unitCircleEntry
    ae_norm_unitCircleEntry_eq_one quadFoldSeq (quadSampleSeq cNat)
  let hm4 := (absMoment_jointBaseEntry P₀ measurable_unitCircleEntry quadFoldSeq
    (quadSampleSeq cNat) 4).trans absMoment_unitCircleEntry_four
  let hy := isIIDBaseCopyFamily_jointBaseCopyFamily P₀ measurable_unitCircleEntry
    quadFoldSeq (quadSampleSeq cNat)
  refine ⟨JointTensorSampleSpace ℝ quadFoldSeq (quadSampleSeq cNat), inferInstance,
    jointTensorMeasure P₀ quadFoldSeq (quadSampleSeq cNat), inferInstance,
    jointBaseEntry unitCircleEntry quadFoldSeq (quadSampleSeq cNat),
    jointBaseCopyFamily unitCircleEntry quadFoldSeq (quadSampleSeq cNat),
    injectiveWeightSeq, alternatingWeightMoment, hy, hξ, hoff, hae, hm4,
    injective_injectiveWeightSeq, isConvergentWeightSeq_injectiveWeightSeq,
    existsUnique_limitingMeasure_and_tendsto_tensorESD_of_ae_norm_eq_one hξ
      hoff.isUnitDiffMixedMomentZero hreg isConvergentWeightSeq_injectiveWeightSeq hy hae
      zero_lt_two alternatingWeightMoment_le_pow⟩

/-- End-to-end concrete instantiation of sublinear-fold weak convergence on a non-unit-modulus
($m_4 > 1$) base entry law with $k(n) = \lfloor \log_2 n \rfloor + 1$ and strictly injective
Carleman weights. -/
theorem exists_nonUnitModulus_sublinear_esd_convergence (cNat : ℕ+) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : Ω → ℂ) (k m : ℕ+ → ℕ)
      (y : (n : ℕ+) → Fin (m n) → Fin (k n) → Fin n → Ω → ℂ) (τ mTau : ℕ → ℝ)
      (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P),
      IsAdmissibleBaseEntry ξ P ∧ IsUnitDiffMixedMomentZero ξ P ∧ 1 < absMoment ξ P 4 ∧
      Function.Injective τ ∧ IsConvergentWeightSeq τ mTau ∧
      IsAsymptoticTensorRegime k m (cNat : ℝ) ∧
      Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop (nhds 0) ∧
      ∃! μ : ProbabilityMeasure ℝ,
        (∀ p : ℕ, Integrable (fun x : ℝ ↦ x ^ p) (μ : Measure ℝ) ∧
          ∫ x : ℝ, x ^ p ∂(μ : Measure ℝ) = limitingNoncrossingMoment mTau (cNat : ℝ) p) ∧
        IsMomentDeterminate μ ∧
        Filter.Tendsto
          (fun n : ℕ+ ↦ expectedTensorESD n τ (y n) P (hy n).aemeasurable_entry)
          Filter.atTop (nhds μ) ∧
        (∀ᵐ ω ∂P, Filter.Tendsto
          (fun n : ℕ+ ↦ tensorESD n τ (fun α l j ↦ y n α l j ω))
          Filter.atTop (nhds μ)) := by
  let P₀ : Measure (Fin 8) := uniformFinMeasure 8
  let hreg := isAsymptoticTensorRegime_sublinFoldSeq cNat
  let hξ := isAdmissibleBaseEntry_jointBaseEntry P₀ isAdmissibleBaseEntry_eightPointEntry
    sublinFoldSeq (sublinSampleSeq cNat)
  let hmix := isUnitDiffMixedMomentZero_jointBaseEntry P₀ measurable_eightPointEntry
    isUnitDiffMixedMomentZero_eightPointEntry sublinFoldSeq (sublinSampleSeq cNat)
  let hm4 := lt_of_lt_of_eq one_lt_absMoment_eightPointEntry_four
    (absMoment_jointBaseEntry P₀ measurable_eightPointEntry sublinFoldSeq
      (sublinSampleSeq cNat) 4).symm
  let hy := isIIDBaseCopyFamily_jointBaseCopyFamily P₀ measurable_eightPointEntry
    sublinFoldSeq (sublinSampleSeq cNat)
  refine ⟨JointTensorSampleSpace (Fin 8) sublinFoldSeq (sublinSampleSeq cNat), inferInstance,
    jointTensorMeasure P₀ sublinFoldSeq (sublinSampleSeq cNat), inferInstance,
    jointBaseEntry eightPointEntry sublinFoldSeq (sublinSampleSeq cNat), sublinFoldSeq,
    sublinSampleSeq cNat, jointBaseCopyFamily eightPointEntry sublinFoldSeq (sublinSampleSeq cNat),
    injectiveWeightSeq, alternatingWeightMoment, hy, hξ, hmix, hm4,
    injective_injectiveWeightSeq, isConvergentWeightSeq_injectiveWeightSeq, hreg,
    tendsto_sublinFoldSeq_div,
    existsUnique_limitingMeasure_and_tendsto_tensorESD_of_tendsto_div_zero hξ hmix hreg
      isConvergentWeightSeq_injectiveWeightSeq hy tendsto_sublinFoldSeq_div zero_lt_two
      alternatingWeightMoment_le_pow⟩

/-- End-to-end concrete instantiation of linear-fold deformed moment convergence on a
non-unit-modulus ($m_4 > 1$) base entry law with $k(n) / n \to 1$ and strictly injective Carleman
weights. -/
theorem exists_nonUnitModulus_linear_moment_convergence (cNat : ℕ+) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : Ω → ℂ) (k m : ℕ+ → ℕ)
      (y : (n : ℕ+) → Fin (m n) → Fin (k n) → Fin n → Ω → ℂ) (τ mTau : ℕ → ℝ),
      IsAdmissibleBaseEntry ξ P ∧ IsUnitDiffMixedMomentZero ξ P ∧ 1 < absMoment ξ P 4 ∧
      (∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) ∧ Function.Injective τ ∧
      IsConvergentWeightSeq τ mTau ∧ IsAsymptoticTensorRegime k m (cNat : ℝ) ∧
      Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop (nhds 1) ∧
      (∀ p : ℕ, 1 ≤ p → Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℝ) ^ k n) *
        ∫ ω, ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re ∂P)
        Filter.atTop (nhds (deformedNoncrossingMoment mTau (cNat : ℝ) (absMoment ξ P 4) 1 p))) ∧
      (∀ᵐ ω ∂P, ∀ p : ℕ, 1 ≤ p → Filter.Tendsto (fun n : ℕ+ ↦ (1 / ((n : ℕ) : ℝ) ^ k n) *
        ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re)
        Filter.atTop (nhds (deformedNoncrossingMoment mTau (cNat : ℝ) (absMoment ξ P 4) 1 p))) := by
  let P₀ : Measure (Fin 8) := uniformFinMeasure 8
  let hreg := isAsymptoticTensorRegime_linFoldSeq cNat
  let hξ := isAdmissibleBaseEntry_jointBaseEntry P₀ isAdmissibleBaseEntry_eightPointEntry
    linFoldSeq (linSampleSeq cNat)
  let hmix := isUnitDiffMixedMomentZero_jointBaseEntry P₀ measurable_eightPointEntry
    isUnitDiffMixedMomentZero_eightPointEntry linFoldSeq (linSampleSeq cNat)
  let hm4 := lt_of_lt_of_eq one_lt_absMoment_eightPointEntry_four
    (absMoment_jointBaseEntry P₀ measurable_eightPointEntry linFoldSeq
      (linSampleSeq cNat) 4).symm
  let hy := isIIDBaseCopyFamily_jointBaseCopyFamily P₀ measurable_eightPointEntry
    linFoldSeq (linSampleSeq cNat)
  refine ⟨JointTensorSampleSpace (Fin 8) linFoldSeq (linSampleSeq cNat), inferInstance,
    jointTensorMeasure P₀ linFoldSeq (linSampleSeq cNat), inferInstance,
    jointBaseEntry eightPointEntry linFoldSeq (linSampleSeq cNat), linFoldSeq, linSampleSeq cNat,
    jointBaseCopyFamily eightPointEntry linFoldSeq (linSampleSeq cNat),
    injectiveWeightSeq, alternatingWeightMoment, hξ, hmix, hm4, hy,
    injective_injectiveWeightSeq, isConvergentWeightSeq_injectiveWeightSeq, hreg,
    tendsto_linFoldSeq_div,
    fun _ hp ↦ tendsto_deformedNoncrossingMoment_integral_of_tendsto_div hξ hmix hreg
      isConvergentWeightSeq_injectiveWeightSeq hy tendsto_linFoldSeq_div hp,
    ae_forall_tendsto_deformedNoncrossingMoment_of_tendsto_div hξ hmix hreg
      isConvergentWeightSeq_injectiveWeightSeq hy tendsto_linFoldSeq_div⟩

end ConcreteSpecializations

end Papers.arxiv_2610_33687
