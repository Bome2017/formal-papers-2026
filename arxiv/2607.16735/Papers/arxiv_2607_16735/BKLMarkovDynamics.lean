module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Gaudreault, "Approximate
   thermodynamics of the two-dimensional Ising model in an external magnetic field",
   arXiv:2607.16735 (v1), https://arxiv.org/abs/2607.16735v1, DOI:
   https://doi.org/10.1088/1751-8121/adcd32. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16735.BKLSamplingClocks

/-!
# Continuous-Time BKL Markov Generators, Detailed Balance, and Ergodicity

Single-site continuous-time Markov generators `isingRateGenerator` driven by arbitrary single-site
rates, jump-chain equivalence with two-stage BKL sampling, local detailed balance and Boltzmann
stationarity, 1D/2D heat-bath and Metropolis BKL class factorizations, uniformized primitivity and
positive spectral gaps, and a concrete $3 \times 3$ torus non-vacuity witness for
`arXiv:2607.16735v1` (`manuscript_v6.0.tex`).

## Main declarations

- **General single-site CTMC generators & jump chain**: `isingRateSingleSiteGenerator`,
  `isingRateGenerator`, `isingRateGenerator_isingGlauberFlipRate`,
  `isMarkovGenerator_isingRateGenerator`, `departureRate_isingRateGenerator`,
  `departureRate_isingRateGenerator_class`, `bklEmbeddedJumpProb_eq_twoStageProb`.
- **Detailed balance & stationarity**: `isReversibleMeasure_isingRateGenerator`,
  `vecMul_isingRateGenerator_eq_zero`, `vecMul_exp_smul_isingRateGenerator`,
  `boltzmann_detailedBalance_of_energyRate`.
- **Heat-bath & Metropolis BKL factorizations**: `heatBathClassRate`,
  `isingGlauberFlipRate_bkl2D`, `isingGlauberFlipRate_bkl1D`, `metropolisClassRate`,
  `isingMetropolisFlipRate`, `isingMetropolisFlipRate_bkl2D`, `isingMetropolisFlipRate_bkl1D`,
  `isingMetropolisGenerator`, `isMarkovGenerator_isingMetropolisGenerator`,
  `isReversibleMeasure_isingMetropolisGenerator`, `vecMul_isingMetropolisGenerator_eq_zero`.
- **Uniformized primitivity, spectral gaps & torus witness**:
  `isPrimitive_uniformizedChain_isingRateGenerator`,
  `absSpectralGap_uniformizedChain_isingRateGenerator_pos`,
  `absSpectralGap_uniformizedChain_isingMetropolisGenerator_pos`, `torus3_allUp_bkl_nonvacuity`.

## Source correspondence

In `manuscript_v6.0.tex`:
- Section IV (`\label{sec:simulation}`, `lines 373–387`) & Table I (`\label{tab:transition}`,
  `lines 600–629`): BKL CTMC dynamics on the 2D square torus ($10$ classes).
- Supplementary Material (`lines 863–875`) & Table S1 (`\label{tab:transition_1D}`,
  `lines 938–964`): BKL CTMC dynamics on the 1D periodic chain ($6$ classes).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_16735

open ProbabilityTheory Finset Matrix MeasureTheory Filter
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Continuous-time BKL generators, detailed balance, and uniformized ergodicity -/

section BKLMarkovDynamics

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Single-site continuous-time Markov generator at site $v \in V$ driven by `rate`. -/
def isingRateSingleSiteGenerator (rate : (V → Bool) → V → ℝ) (v : V) :
    Matrix (V → Bool) (V → Bool) ℝ :=
  fun σ τ ↦ if τ = isingFlipSite σ v then rate σ v else if τ = σ then -rate σ v else 0
theorem isingRateSingleSiteGenerator_def (rate : (V → Bool) → V → ℝ) (v : V) :
    isingRateSingleSiteGenerator rate v =
      fun σ τ ↦ if τ = isingFlipSite σ v then rate σ v else if τ = σ then -rate σ v else 0 := rfl
theorem isingRateSingleSiteGenerator_apply (rate : (V → Bool) → V → ℝ) (v : V)
    (σ τ : V → Bool) :
    isingRateSingleSiteGenerator rate v σ τ =
      if τ = isingFlipSite σ v then rate σ v else if τ = σ then -rate σ v else 0 := rfl
@[simp, grind =] theorem isingRateSingleSiteGenerator_diag (rate : (V → Bool) → V → ℝ) (v : V)
    (σ : V → Bool) : isingRateSingleSiteGenerator rate v σ σ = -rate σ v := by
  simp [isingRateSingleSiteGenerator_apply, (isingFlipSite_ne_self σ v).symm]
@[simp, grind =] theorem isingRateSingleSiteGenerator_flip (rate : (V → Bool) → V → ℝ) (v : V)
    (σ : V → Bool) : isingRateSingleSiteGenerator rate v σ (isingFlipSite σ v) = rate σ v := by
  simp [isingRateSingleSiteGenerator_apply]

/-- Full continuous-time single-site Markov generator $Q = \sum_{v \in V} Q_v$ driven by `rate`. -/
def isingRateGenerator (rate : (V → Bool) → V → ℝ) : Matrix (V → Bool) (V → Bool) ℝ :=
  ∑ v : V, isingRateSingleSiteGenerator rate v
theorem isingRateGenerator_def (rate : (V → Bool) → V → ℝ) :
    isingRateGenerator rate = ∑ v : V, isingRateSingleSiteGenerator rate v := rfl
theorem isingRateGenerator_apply (rate : (V → Bool) → V → ℝ) (σ τ : V → Bool) :
    isingRateGenerator rate σ τ = ∑ v : V, isingRateSingleSiteGenerator rate v σ τ :=
  Matrix.sum_apply _ _ _ _

/-- `isingRateGenerator` specializes to `isingGlauberGenerator` under `isingGlauberFlipRate`. -/
theorem isingRateGenerator_isingGlauberFlipRate (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    isingRateGenerator (isingGlauberFlipRate β J h) = isingGlauberGenerator β J h := by
  rw [isingRateGenerator_def, isingGlauberGenerator_def]
  exact Finset.sum_congr rfl fun v _ ↦ by
    rw [isingRateSingleSiteGenerator_def, isingSingleSiteGenerator_def]

@[simp, grind =] theorem isingRateGenerator_diag (rate : (V → Bool) → V → ℝ) (σ : V → Bool) :
    isingRateGenerator rate σ σ = -∑ v : V, rate σ v := by
  rw [isingRateGenerator_apply]; simp only [isingRateSingleSiteGenerator_diag,
    Finset.sum_neg_distrib]
@[simp, grind =] theorem isingRateGenerator_flip (rate : (V → Bool) → V → ℝ) (σ : V → Bool)
    (v : V) : isingRateGenerator rate σ (isingFlipSite σ v) = rate σ v := by
  rw [isingRateGenerator_apply, Finset.sum_eq_single v]
  · exact isingRateSingleSiteGenerator_flip rate v σ
  · intro u _ huv
    rw [isingRateSingleSiteGenerator_apply,
      ite_eq_right_iff.mpr fun heq ↦ (huv (isingFlipSite_injective_site heq).symm).elim,
      ite_eq_right_iff.mpr fun heq ↦ (isingFlipSite_ne_self σ v heq).elim]
  · intro hv; exact (hv (Finset.mem_univ v)).elim

/-- Off-diagonal entries of `isingRateGenerator rate` vanish outside single-site flips. -/
theorem isingRateGenerator_eq_zero_of_two_le_hammingDist (rate : (V → Bool) → V → ℝ)
    {σ τ : V → Bool} (hd : 2 ≤ hammingDist σ τ) : isingRateGenerator rate σ τ = 0 := by
  have hneq : τ ≠ σ := fun h ↦ by subst h; simp at hd
  have hflip : ∀ v : V, τ ≠ isingFlipSite σ v := fun v h ↦ by subst h; simp at hd
  rw [isingRateGenerator_apply]; refine Finset.sum_eq_zero fun v _ ↦ ?_
  simp [isingRateSingleSiteGenerator_apply, hflip v, hneq]

private lemma isMarkovGenerator_isingRateSingleSite (rate : (V → Bool) → V → ℝ)
    (hrate : ∀ σ v, 0 ≤ rate σ v) (v : V) :
    (isingRateSingleSiteGenerator rate v).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun σ τ hst ↦ ?_, fun σ ↦ ?_⟩
  · rw [isingRateSingleSiteGenerator_apply]
    split_ifs with h1 h2 <;> [exact hrate σ v; exact (hst h2.symm).elim; exact le_rfl]
  · have hsplit : ∀ τ : V → Bool, isingRateSingleSiteGenerator rate v σ τ =
        (if τ = isingFlipSite σ v then rate σ v else 0) +
          (if τ = σ then -rate σ v else 0) := fun τ ↦ by
      by_cases h1 : τ = isingFlipSite σ v
      · subst h1; simp [isingFlipSite_ne_self σ v]
      · by_cases h2 : τ = σ
        · subst h2; simp [h1]
        · simp [isingRateSingleSiteGenerator_apply, h1, h2]
    simp_rw [hsplit]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']; simp

/-- For any nonnegative rate family (`∀ σ v, 0 ≤ rate σ v`), `isingRateGenerator rate` is a
conservative finite-state Markov generator (`Matrix.IsMarkovGenerator`). -/
theorem isMarkovGenerator_isingRateGenerator {rate : (V → Bool) → V → ℝ}
    (hrate : ∀ σ v, 0 ≤ rate σ v) : (isingRateGenerator rate).IsMarkovGenerator := by
  rw [isingRateGenerator_def]
  induction (Finset.univ : Finset V) using Finset.induction with
  | empty => exact Matrix.isMarkovGenerator_zero
  | insert v s hv ih =>
    rw [Finset.sum_insert hv]; exact (isMarkovGenerator_isingRateSingleSite rate hrate v).add ih

/-- Departure rate of `isingRateGenerator rate` at state $\sigma$ equals $\sum_v \mathrm{rate}$. -/
theorem departureRate_isingRateGenerator {rate : (V → Bool) → V → ℝ}
    (hrate : ∀ σ v, 0 ≤ rate σ v) (σ : V → Bool) :
    Matrix.departureRate (isingRateGenerator rate) σ = ∑ v : V, rate σ v := by
  rw [(isMarkovGenerator_isingRateGenerator hrate).departureRate_eq_neg_diag σ,
    isingRateGenerator_diag, neg_neg]

/-- **BKL departure-rate identity**: when single-site flip rates factor through `cls` and
nonnegative class rates `P`, the CTMC departure rate at $\sigma$ equals `bklTotalRate (cls σ) P`. -/
theorem departureRate_isingRateGenerator_class {m : ℕ} (cls : (V → Bool) → V → Fin m)
    {P : Fin m → ℝ} (hP : ∀ j, 0 ≤ P j) (σ : V → Bool) :
    Matrix.departureRate (isingRateGenerator (fun η v ↦ P (cls η v))) σ =
      bklTotalRate (cls σ) P := by
  rw [departureRate_isingRateGenerator (fun η v ↦ hP (cls η v)), ← bklTotalRate_eq_sum_sites]

/-- **Exact CTMC jump-chain equivalence of two-stage BKL sampling**: for any class-factored rate
family `P (cls σ v)` with $P_j \ge 0$ and $Q_{\max}(\sigma) > 0$, the embedded jump probability
$Q(\sigma, \sigma^v) / \mathrm{departureRate}(Q, \sigma)$ equals the two-stage BKL site-selection
probability. -/
theorem bklEmbeddedJumpProb_eq_twoStageProb [MeasurableSpace V] [MeasurableSingletonClass V]
    {m : ℕ} (cls : (V → Bool) → V → Fin m) {P : Fin m → ℝ} (hP : ∀ j, 0 ≤ P j)
    {σ : V → Bool} (hQ : 0 < bklTotalRate (cls σ) P) (v : V) :
    isingRateGenerator (fun η u ↦ P (cls η u)) σ (isingFlipSite σ v) /
        Matrix.departureRate (isingRateGenerator (fun η u ↦ P (cls η u))) σ =
      ∑ k : Fin m,
        (TauCeti.Probability.uniformMeasure 0 1).real
            {u₁ | bklInClassInterval (cls σ) P k u₁} *
          (Measure.uniformOfFinset (bklClassSites (cls σ) k)).real {v} := by
  rw [isingRateGenerator_flip, departureRate_isingRateGenerator_class cls hP σ,
    sum_bklClassProb_mul_uniformOfFinset hP hQ v]

/-- **General local detailed-balance theorem**: if `rate` satisfies
$w(\sigma)\,\mathrm{rate}(\sigma, v) = w(\sigma^v)\,\mathrm{rate}(\sigma^v, v)$ for all $\sigma, v$,
then `isingRateGenerator rate` is reversible with respect to `isingGibbsVec β J h`. -/
theorem isReversibleMeasure_isingRateGenerator (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    {rate : (V → Bool) → V → ℝ}
    (hdb : ∀ σ v, isingBoltzmannWeight β J h σ * rate σ v =
      isingBoltzmannWeight β J h (isingFlipSite σ v) * rate (isingFlipSite σ v) v) :
    IsReversibleMeasure (isingRateGenerator rate) (isingGibbsVec β J h) := by
  intro σ τ; simp only [isingRateGenerator_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hst : τ = σ
  · subst hst; rfl
  · by_cases hflip : τ = isingFlipSite σ v
    · subst hflip
      have hback : isingRateSingleSiteGenerator rate v (isingFlipSite σ v) σ =
          rate (isingFlipSite σ v) v := by
        simpa [isingFlipSite_isingFlipSite] using
          isingRateSingleSiteGenerator_flip rate v (isingFlipSite σ v)
      rw [isingRateSingleSiteGenerator_flip, hback, isingGibbsVec_def, isingGibbsVec_def,
        div_mul_eq_mul_div, div_mul_eq_mul_div, hdb σ v]
    · have hflip' : σ ≠ isingFlipSite τ v := fun heq ↦
        hflip (by rw [heq, isingFlipSite_isingFlipSite])
      simp [isingRateSingleSiteGenerator_apply, hflip, hst, hflip', Ne.symm hst]

/-- Stationarity `isingGibbsVec β J h ᵥ* isingRateGenerator rate = 0` under nonnegative local
detailed-balance rates. -/
theorem vecMul_isingRateGenerator_eq_zero (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    {rate : (V → Bool) → V → ℝ} (hrate : ∀ σ v, 0 ≤ rate σ v)
    (hdb : ∀ σ v, isingBoltzmannWeight β J h σ * rate σ v =
      isingBoltzmannWeight β J h (isingFlipSite σ v) * rate (isingFlipSite σ v) v) :
    isingGibbsVec β J h ᵥ* isingRateGenerator rate = 0 := by
  ext τ; simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
  have hrev := isReversibleMeasure_isingRateGenerator β J h hdb
  calc ∑ σ : V → Bool, isingGibbsVec β J h σ * isingRateGenerator rate σ τ
      = ∑ σ : V → Bool, isingGibbsVec β J h τ * isingRateGenerator rate τ σ :=
        Finset.sum_congr rfl fun σ _ ↦ hrev σ τ
    _ = isingGibbsVec β J h τ * ∑ σ : V → Bool, isingRateGenerator rate τ σ :=
        (Finset.mul_sum ..).symm
    _ = 0 := by rw [(isMarkovGenerator_isingRateGenerator hrate).row_sum τ, mul_zero]

/-- Invariance of `isingGibbsVec β J h` under the semigroup
$\exp(t \cdot \mathrm{isingRateGenerator}\,\mathrm{rate})$. -/
theorem vecMul_exp_smul_isingRateGenerator (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    {rate : (V → Bool) → V → ℝ} (hrate : ∀ σ v, 0 ≤ rate σ v)
    (hdb : ∀ σ v, isingBoltzmannWeight β J h σ * rate σ v =
      isingBoltzmannWeight β J h (isingFlipSite σ v) * rate (isingFlipSite σ v) v) (t : ℝ) :
    isingGibbsVec β J h ᵥ* NormedSpace.exp (t • isingRateGenerator rate) =
      isingGibbsVec β J h :=
  Matrix.vecMul_exp_smul_eq_self_of_vecMul_eq_zero
    (vecMul_isingRateGenerator_eq_zero β J h hrate hdb) t

/-- **Boltzmann energy-ratio detailed-balance criterion**: any rate $\varphi(\Delta E(\sigma, v))$
satisfying $\varphi(x) = \exp(-\beta x) \varphi(-x)$ satisfies local detailed balance. -/
theorem boltzmann_detailedBalance_of_energyRate (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    {φ : ℝ → ℝ} (hφ : ∀ x : ℝ, φ x = Real.exp (-β * x) * φ (-x)) (σ : V → Bool) (v : V) :
    isingBoltzmannWeight β J h σ * φ (isingFlipEnergyDiff J h σ v) =
      isingBoltzmannWeight β J h (isingFlipSite σ v) *
        φ (isingFlipEnergyDiff J h (isingFlipSite σ v) v) := by
  rw [isingFlipEnergyDiff_isingFlipSite, isingBoltzmannWeight_isingFlipSite,
    hφ (isingFlipEnergyDiff J h σ v)]; ring

/-- Heat-bath class transition rate $\varphi_{\mathrm{HB}}(\beta, \Delta E) = (1 + \exp(\beta
\Delta E))^{-1}$. -/
noncomputable def heatBathClassRate (β ΔE : ℝ) : ℝ := 1 / (1 + Real.exp (β * ΔE))
theorem heatBathClassRate_def (β ΔE : ℝ) :
    heatBathClassRate β ΔE = 1 / (1 + Real.exp (β * ΔE)) := rfl
theorem heatBathClassRate_pos (β ΔE : ℝ) : 0 < heatBathClassRate β ΔE := by
  rw [heatBathClassRate_def]; positivity

/-- On the 2D periodic square torus ($n \ge 2$), `isingGlauberFlipRate` factors purely through the
$10$ BKL spin classes of Table I. -/
theorem isingGlauberFlipRate_bkl2D {n : ℕ} [NeZero n] (hn : 2 ≤ n) (β J H : ℝ)
    (ω : Fin n × Fin n → Bool) (p : Fin n × Fin n) :
    isingGlauberFlipRate β (neighborCouplingMatrix (bkl2DNeighbor n) J) (fun _ ↦ H) ω p =
      heatBathClassRate β (bklClassEnergyDiff 4 J H (bklSiteClass (bkl2DNeighbor n) ω p)) := by
  rw [isingGlauberFlipRate_eq_inv_one_add_exp, isingFlipEnergyDiff_bkl2D hn, heatBathClassRate_def]

/-- On the 1D periodic chain ($n \ge 2$), `isingGlauberFlipRate` factors purely through the $6$ BKL
spin classes of Table S1. -/
theorem isingGlauberFlipRate_bkl1D {n : ℕ} [NeZero n] (hn : 2 ≤ n) (β J H : ℝ)
    (ω : Fin n → Bool) (i : Fin n) :
    isingGlauberFlipRate β (neighborCouplingMatrix (bkl1DNeighbor n) J) (fun _ ↦ H) ω i =
      heatBathClassRate β (bklClassEnergyDiff 2 J H (bklSiteClass (bkl1DNeighbor n) ω i)) := by
  rw [isingGlauberFlipRate_eq_inv_one_add_exp, isingFlipEnergyDiff_bkl1D hn, heatBathClassRate_def]

/-- Metropolis class transition rate $\varphi_{\mathrm{M}}(\beta, \Delta E) = \min(1,
\exp(-\beta \Delta E))$. -/
noncomputable def metropolisClassRate (β ΔE : ℝ) : ℝ := min 1 (Real.exp (-β * ΔE))
theorem metropolisClassRate_def (β ΔE : ℝ) :
    metropolisClassRate β ΔE = min 1 (Real.exp (-β * ΔE)) := rfl
theorem metropolisClassRate_pos (β ΔE : ℝ) : 0 < metropolisClassRate β ΔE :=
  lt_min zero_lt_one (Real.exp_pos _)
theorem metropolisClassRate_le_one (β ΔE : ℝ) : metropolisClassRate β ΔE ≤ 1 := min_le_left 1 _

/-- `metropolisClassRate` satisfies $\varphi_{\mathrm{M}}(\beta, \Delta E) = \exp(-\beta \Delta E)\,
\varphi_{\mathrm{M}}(\beta, -\Delta E)$. -/
theorem metropolisClassRate_boltzmann (β ΔE : ℝ) :
    metropolisClassRate β ΔE = Real.exp (-β * ΔE) * metropolisClassRate β (-ΔE) := by
  simp only [metropolisClassRate_def, mul_neg, neg_mul, neg_neg]
  rcases le_total 0 (β * ΔE) with hle | hge
  · rw [min_eq_right (Real.exp_le_one_iff.mpr (by linarith)),
      min_eq_left (Real.one_le_exp hle), mul_one]
  · rw [min_eq_left (Real.one_le_exp (by linarith)),
      min_eq_right (Real.exp_le_one_iff.mpr hge), ← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Single-site Metropolis flip rate $\min(1, \exp(-\beta \Delta E(\sigma, v)))$ on `V → Bool`. -/
noncomputable def isingMetropolisFlipRate (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (σ : V → Bool)
    (v : V) : ℝ := metropolisClassRate β (isingFlipEnergyDiff J h σ v)
theorem isingMetropolisFlipRate_def (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (σ : V → Bool) (v : V) :
    isingMetropolisFlipRate β J h σ v = metropolisClassRate β (isingFlipEnergyDiff J h σ v) := rfl

/-- On the 2D periodic square torus ($n \ge 2$), `isingMetropolisFlipRate` factors purely through
the $10$ BKL spin classes of Table I. -/
theorem isingMetropolisFlipRate_bkl2D {n : ℕ} [NeZero n] (hn : 2 ≤ n) (β J H : ℝ)
    (ω : Fin n × Fin n → Bool) (p : Fin n × Fin n) :
    isingMetropolisFlipRate β (neighborCouplingMatrix (bkl2DNeighbor n) J) (fun _ ↦ H) ω p =
      metropolisClassRate β (bklClassEnergyDiff 4 J H (bklSiteClass (bkl2DNeighbor n) ω p)) := by
  rw [isingMetropolisFlipRate_def, isingFlipEnergyDiff_bkl2D hn]

/-- On the 1D periodic chain ($n \ge 2$), `isingMetropolisFlipRate` factors purely through the $6$
BKL spin classes of Table S1. -/
theorem isingMetropolisFlipRate_bkl1D {n : ℕ} [NeZero n] (hn : 2 ≤ n) (β J H : ℝ)
    (ω : Fin n → Bool) (i : Fin n) :
    isingMetropolisFlipRate β (neighborCouplingMatrix (bkl1DNeighbor n) J) (fun _ ↦ H) ω i =
      metropolisClassRate β (bklClassEnergyDiff 2 J H (bklSiteClass (bkl1DNeighbor n) ω i)) := by
  rw [isingMetropolisFlipRate_def, isingFlipEnergyDiff_bkl1D hn]

/-- Continuous-time Metropolis BKL Markov generator on `V → Bool`. -/
noncomputable def isingMetropolisGenerator (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    Matrix (V → Bool) (V → Bool) ℝ := isingRateGenerator (isingMetropolisFlipRate β J h)
theorem isingMetropolisGenerator_def (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    isingMetropolisGenerator β J h = isingRateGenerator (isingMetropolisFlipRate β J h) := rfl

/-- `isingMetropolisGenerator β J h` is a conservative Markov generator for all $\beta, J, h$. -/
theorem isMarkovGenerator_isingMetropolisGenerator (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    (isingMetropolisGenerator β J h).IsMarkovGenerator :=
  isMarkovGenerator_isingRateGenerator fun _ _ ↦ (metropolisClassRate_pos β _).le

/-- `isingMetropolisGenerator β J h` satisfies detailed balance with respect to `isingGibbsVec`. -/
theorem isReversibleMeasure_isingMetropolisGenerator (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    IsReversibleMeasure (isingMetropolisGenerator β J h) (isingGibbsVec β J h) :=
  isReversibleMeasure_isingRateGenerator β J h fun σ v ↦
    boltzmann_detailedBalance_of_energyRate β J h (metropolisClassRate_boltzmann β) σ v

/-- `isingGibbsVec β J h` is stationary for `isingMetropolisGenerator β J h`. -/
theorem vecMul_isingMetropolisGenerator_eq_zero (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    isingGibbsVec β J h ᵥ* isingMetropolisGenerator β J h = 0 :=
  vecMul_isingRateGenerator_eq_zero β J h (fun _ _ ↦ (metropolisClassRate_pos β _).le)
    fun σ v ↦ boltzmann_detailedBalance_of_energyRate β J h (metropolisClassRate_boltzmann β) σ v

/-- **General uniformized reachability and primitivity**: for any strictly positive single-site rate
family (`∀ σ v, 0 < rate σ v`) and Poisson clock $\Lambda > 0$ strictly dominating all state
departure rates (`∀ σ, (∑ v, rate σ v) < Λ`), `uniformizedChain (isingRateGenerator rate) Λ` is
row-stochastic and primitive. -/
theorem isPrimitive_uniformizedChain_isingRateGenerator {rate : (V → Bool) → V → ℝ}
    (hrate : ∀ σ v, 0 < rate σ v) {Λ : ℝ} (hΛ : 0 < Λ)
    (hdom : ∀ σ, (∑ v : V, rate σ v) < Λ) :
    (Matrix.uniformizedChain (isingRateGenerator rate) Λ).IsPrimitive := by
  have hnn_rate : ∀ σ v, 0 ≤ rate σ v := fun σ v ↦ (hrate σ v).le
  have hQ := isMarkovGenerator_isingRateGenerator hnn_rate
  have hbound : ∀ σ, Matrix.departureRate (isingRateGenerator rate) σ ≤ Λ := fun σ ↦ by
    rw [departureRate_isingRateGenerator hnn_rate]; exact (hdom σ).le
  have hP := Matrix.isStochasticMatrix_uniformizedChain hQ hΛ hbound
  have hdiag_pos : ∀ σ, 0 < Matrix.uniformizedChain (isingRateGenerator rate) Λ σ σ := fun σ ↦ by
    rw [Matrix.uniformizedChain_diag, hQ.diag_eq_neg_departureRate σ,
      departureRate_isingRateGenerator hnn_rate]
    have hlt : (∑ v : V, rate σ v) / Λ < 1 := (div_lt_one hΛ).mpr (hdom σ)
    linarith [show Λ⁻¹ * -(∑ v : V, rate σ v) = -((∑ v : V, rate σ v) / Λ) by ring]
  have hflip_pos : ∀ σ v,
      0 < Matrix.uniformizedChain (isingRateGenerator rate) Λ σ (isingFlipSite σ v) := fun σ v ↦ by
    rw [Matrix.uniformizedChain_of_ne _ _ (isingFlipSite_ne_self σ v).symm,
      isingRateGenerator_flip]
    exact mul_pos (inv_pos.mpr hΛ) (hrate σ v)
  have hreach : ∀ n : ℕ, ∀ {σ τ : V → Bool}, hammingDist σ τ ≤ n →
      0 < (Matrix.uniformizedChain (isingRateGenerator rate) Λ ^ n) σ τ := by
    intro n; induction n with
    | zero => intro σ τ hd; rw [eq_of_hammingDist_eq_zero (Nat.le_zero.mp hd)]; simp
    | succ n ih =>
      intro σ τ hd; rw [pow_succ', Matrix.mul_apply]
      have hnnPn := (Matrix.isStochasticMatrix_uniformizedChain_pow hQ hΛ hbound n).nonneg
      refine (Finset.sum_pos_iff_of_nonneg fun η _ ↦ mul_nonneg (hP.nonneg σ η) (hnnPn η τ)).mpr ?_
      by_cases hst : σ = τ
      · subst hst; exact ⟨σ, Finset.mem_univ σ, mul_pos (hdiag_pos σ) (ih (by simp))⟩
      · obtain ⟨v, hv⟩ : ∃ v : V, σ v ≠ τ v := by
          by_contra hall; push Not at hall; exact hst (funext hall)
        have hdec : hammingDist (isingFlipSite σ v) τ ≤ n := by
          have := hammingDist_isingFlipSite_add_one hv; omega
        exact ⟨isingFlipSite σ v, Finset.mem_univ _, mul_pos (hflip_pos σ v) (ih hdec)⟩
  exact ⟨hP.nonneg, Fintype.card V + 1, Nat.succ_pos _, fun σ τ ↦
    hreach (Fintype.card V + 1) (hammingDist_le_card_fintype.trans (Nat.le_succ _))⟩

/-- Every uniformized chain of `isingRateGenerator rate` with strictly positive single-site rates
and strictly dominating Poisson clock $\Lambda > 0$ has strictly positive absolute spectral gap. -/
theorem absSpectralGap_uniformizedChain_isingRateGenerator_pos {rate : (V → Bool) → V → ℝ}
    (hrate : ∀ σ v, 0 < rate σ v) {Λ : ℝ} (hΛ : 0 < Λ)
    (hdom : ∀ σ, (∑ v : V, rate σ v) < Λ) :
    0 < (Matrix.uniformizedChain (isingRateGenerator rate) Λ).absSpectralGap := by
  have hnn_rate : ∀ σ v, 0 ≤ rate σ v := fun σ v ↦ (hrate σ v).le
  have hP := Matrix.isStochasticMatrix_uniformizedChain
    (isMarkovGenerator_isingRateGenerator hnn_rate) hΛ fun σ ↦ by
      rw [departureRate_isingRateGenerator hnn_rate]; exact (hdom σ).le
  exact Matrix.absSpectralGap_pos_of_isPrimitive hP
    (isPrimitive_uniformizedChain_isingRateGenerator hrate hΛ hdom)

/-- At uniformization clock $\Lambda = |V| + 1$, the uniformized Metropolis BKL chain is primitive
and has strictly positive absolute spectral gap for all $\beta, J, h$. -/
theorem absSpectralGap_uniformizedChain_isingMetropolisGenerator_pos (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) :
    0 < (Matrix.uniformizedChain (isingMetropolisGenerator β J h)
      ((Fintype.card V : ℝ) + 1)).absSpectralGap := by
  rw [isingMetropolisGenerator_def]
  refine absSpectralGap_uniformizedChain_isingRateGenerator_pos
    (fun _ _ ↦ metropolisClassRate_pos β _) (by positivity) fun σ ↦ ?_
  have hle : ∑ v : V, isingMetropolisFlipRate β J h σ v ≤ (Fintype.card V : ℝ) :=
    (Finset.sum_le_sum fun v _ ↦ metropolisClassRate_le_one β _).trans_eq (by simp)
  exact lt_of_le_of_lt hle (lt_add_one _)

end BKLMarkovDynamics

/-! ### 2. Concrete intended-domain non-vacuity on the $3 \times 3$ periodic square torus -/

section ConcreteTorusWitness

/-- On the $3 \times 3$ periodic square torus `Fin 3 × Fin 3` ($N = 9$, all $4$ neighbors pairwise
distinct), the all-up configuration `fun _ ↦ true` places all $9$ spins in 2D BKL Class 1
(`0 : Fin 10`), has spin-flip energy $\Delta E = 8 J + 2 H$, and satisfies $Q_{\max} > 0$ under both
heat-bath and Metropolis BKL class rates for all $\beta, J, H \in \mathbb{R}$. -/
theorem torus3_allUp_bkl_nonvacuity (β J H : ℝ) :
    let ω : Fin 3 × Fin 3 → Bool := fun _ ↦ true
    let cls := bklSiteClass (bkl2DNeighbor 3) ω
    (∀ p : Fin 3 × Fin 3, cls p = 0) ∧
      bklClassCount cls 0 = 9 ∧
      (∀ p : Fin 3 × Fin 3,
        isingFlipEnergyDiff (neighborCouplingMatrix (bkl2DNeighbor 3) J) (fun _ ↦ H) ω p =
          8 * J + 2 * H) ∧
      0 < bklTotalRate cls (fun c ↦ heatBathClassRate β (bklClassEnergyDiff 4 J H c)) ∧
      0 < bklTotalRate cls (fun c ↦ metropolisClassRate β (bklClassEnergyDiff 4 J H c)) := by
  dsimp only
  have hcls : ∀ p : Fin 3 × Fin 3,
      bklSiteClass (bkl2DNeighbor 3) (fun _ ↦ true) p = 0 := fun p ↦ by
    rw [bklSiteClass_def]
    have hup : bklSiteUpCount (bkl2DNeighbor 3) (fun _ ↦ true) p = ⟨4, by decide⟩ := by ext; simp
    rw [hup, Fin.ext_iff, val_bklClassEquiv]; simp
  have hcount : bklClassCount (bklSiteClass (bkl2DNeighbor 3) (fun _ ↦ true)) 0 = 9 := by
    rw [bklClassCount_def, bklClassSites_def]
    have huniv : Finset.univ.filter
        (fun p : Fin 3 × Fin 3 ↦ bklSiteClass (bkl2DNeighbor 3) (fun _ ↦ true) p = 0) =
          Finset.univ := by ext p; simp [hcls p]
    rw [huniv]; decide
  refine ⟨hcls, hcount, fun p ↦ ?_, ?_, ?_⟩
  · rw [isingFlipEnergyDiff_bkl2D (by decide : 2 ≤ 3), hcls p, bklClassEnergyDiff_four_0]
  · rw [(bklTotalRate_pos_iff fun c ↦ (heatBathClassRate_pos β _).le)]
    exact ⟨(0, 0), heatBathClassRate_pos β _⟩
  · rw [(bklTotalRate_pos_iff fun c ↦ (metropolisClassRate_pos β _).le)]
    exact ⟨(0, 0), metropolisClassRate_pos β _⟩

end ConcreteTorusWitness

end Papers.arxiv_2607_16735
