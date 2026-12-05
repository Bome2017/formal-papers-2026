module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilal Ahmed, Heather Cihak, Gregory Handy,
   "Stability and Wandering of Bumps in Neural Fields with Interneuron Subtypes",
   arXiv:2609.13074, https://arxiv.org/abs/2609.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13074.LinearSpectrum
import PaperLib.Analysis.ODE.PlanarStability

/-!
# Deterministic Subtype Stability Landscape and Shifted Routh–Hurwitz Bounds

This module formalizes the deterministic parameter-space stability landscape of the
three-population (`exc`, `pv`, `sst`) neural field model and proves exact shifted Routh–Hurwitz
eigenvalue bounds under standard Lean axioms.

To quantify how inhibitory subtype timescales, weak inhibitory-to-inhibitory coupling strengths,
and presynaptic spatial projection scales reshape bump existence and linear stability, the model
evaluates the shifting, scaling, and overall stability metrics over finite sampled grids in the
inhibitory timescale plane `(τ_p, τ_s)` while holding `τ_e = 1`. Conditioning on valid
single-active-region stationary bump solutions yields the stable sample subset `\mathcal{S}`, the
stable sample proportion `P_{\mathrm{stable}}`, and the minimum sampled stability metric
`\Lambda_{\min}` (represented in `Option ℝ` so that parameter slices without valid single-bump
equilibria remain explicitly undefined).

## Main declarations

* `Papers.arxiv_2609_13074.withInhibitoryTimescales`,
  `Papers.arxiv_2609_13074.withSingleAmp`,
  `Papers.arxiv_2609_13074.withPresynapticScale` — parameter update operators for inhibitory
  membrane timescales `(τ_p, τ_s)`, individual synaptic amplitudes `A_{m₀ n₀}`, and presynaptic
  spatial footprints `\sigma_{m n₀}`.
* `Papers.arxiv_2609_13074.validBumpPoint`,
  `Papers.arxiv_2609_13074.validBumpPoint_iff_base`,
  `Papers.arxiv_2609_13074.stableSampleSubset`,
  `Papers.arxiv_2609_13074.stableSampleProportion`,
  `Papers.arxiv_2609_13074.validSampleMetrics`,
  `Papers.arxiv_2609_13074.minSampledStabilityMetric` — sampled stability landscape definitions,
  invariance of stationary bump validity across `(τ_p, τ_s)`, and exact equivalence between
  negative `\Lambda_{\min}` and positive `P_{\mathrm{stable}}`.
* `Papers.arxiv_2609_13074.lambdaShiftReduced_lt_iff_complexHurwitzStable`,
  `Papers.arxiv_2609_13074.lambdaShiftReduced_lt_iff`,
  `Papers.arxiv_2609_13074.lambdaScale_lt_iff_complexHurwitzStable`,
  `Papers.arxiv_2609_13074.lambdaScale_lt_iff`,
  `Papers.arxiv_2609_13074.lambdaShift_pos_of_shiftSecondInvariant_neg` — shifted quadratic and
  cubic Routh–Hurwitz and `Polynomial.IsComplexHurwitzStable` characterizations of
  `\Lambda_{\mathrm{shift}}^{\mathrm{red}} < \mu` and `\Lambda_{\mathrm{scale}} < \mu` for
  arbitrary real thresholds `\mu`, plus positivity of `\Lambda_{\mathrm{shift}}` when
  `shiftSecondInvariant < 0`.

## Source correspondence

* Section 5 and Section 5.1 (`\label{sec:bifurication}`,
  lines 327–354): `withInhibitoryTimescales`, `lambdaShiftReduced_lt_iff_complexHurwitzStable`,
  `lambdaShiftReduced_lt_iff`, `lambdaScale_lt_iff_complexHurwitzStable`, `lambdaScale_lt_iff`,
  `lambdaShift_pos_of_shiftSecondInvariant_neg`.
* Section 5.2 (`\label{sec:weakIConnect}`, lines 355–387, unnumbered equations on lines 360–371):
  `withSingleAmp`, `withPresynapticScale`, `validBumpPoint`, `validBumpPoint_iff_base`,
  `stableSampleSubset`, `stableSampleProportion`, `validSampleMetrics`, `minSampledStabilityMetric`,
  `minSampledStabilityMetric_eq_none_iff`, `minSampledStabilityMetric_neg_iff_exists_stable`,
  `minSampledStabilityMetric_pos_implies_stableSampleProportion_eq_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix Polynomial Set
open scoped Matrix

namespace Papers.arxiv_2609_13074

/-! ### Parameter modification operators for timescales, amplitudes, and spatial footprints -/

/-- Replaces the membrane time constants of `P` with unit excitatory reference timescale
`τ_e = 1` and inhibitory timescales `(τ_p, τ_s) = (q.1, q.2)`. -/
def withInhibitoryTimescales (P : NeuralFieldParams) (q : ℝ × ℝ) : NeuralFieldParams :=
  { P with tau := fun | .exc => 1 | .pv => q.1 | .sst => q.2 }

/-- Unfolds `withInhibitoryTimescales`. -/
theorem withInhibitoryTimescales_def (P : NeuralFieldParams) (q : ℝ × ℝ) :
    withInhibitoryTimescales P q =
      { P with tau := fun | .exc => 1 | .pv => q.1 | .sst => q.2 } := by rfl

/-- `withInhibitoryTimescales` preserves all synaptic coupling amplitudes. -/
@[simp, grind =]
theorem withInhibitoryTimescales_amp (P : NeuralFieldParams) (q : ℝ × ℝ) :
    (withInhibitoryTimescales P q).amp = P.amp := by rfl

/-- `withInhibitoryTimescales` preserves all spatial decay scales. -/
@[simp, grind =]
theorem withInhibitoryTimescales_scale (P : NeuralFieldParams) (q : ℝ × ℝ) :
    (withInhibitoryTimescales P q).scale = P.scale := by rfl

/-- `withInhibitoryTimescales` normalizes the excitatory membrane time constant to `1`. -/
@[simp, grind =]
theorem withInhibitoryTimescales_tau_exc (P : NeuralFieldParams) (q : ℝ × ℝ) :
    (withInhibitoryTimescales P q).tau .exc = 1 := by rfl

/-- `withInhibitoryTimescales` sets the PV membrane time constant to `q.1`. -/
@[simp, grind =]
theorem withInhibitoryTimescales_tau_pv (P : NeuralFieldParams) (q : ℝ × ℝ) :
    (withInhibitoryTimescales P q).tau .pv = q.1 := by rfl

/-- `withInhibitoryTimescales` sets the SST membrane time constant to `q.2`. -/
@[simp, grind =]
theorem withInhibitoryTimescales_tau_sst (P : NeuralFieldParams) (q : ℝ × ℝ) :
    (withInhibitoryTimescales P q).tau .sst = q.2 := by rfl

/-- Admissibility of `withInhibitoryTimescales P q` when amplitudes are nonnegative, spatial scales
are positive, and both inhibitory timescales `q.1, q.2` are strictly positive. -/
theorem isAdmissibleParams_withInhibitoryTimescales {P : NeuralFieldParams} {q : ℝ × ℝ}
    (hamp : ∀ m n, 0 ≤ P.amp m n) (hscale : ∀ m n, 0 < P.scale m n)
    (hp : 0 < q.1) (hs : 0 < q.2) :
    IsAdmissibleParams (withInhibitoryTimescales P q) := by
  rw [isAdmissibleParams_iff]
  refine ⟨hamp, hscale, rfl, fun m ↦ ?_⟩
  cases m
  · norm_num
  · exact hp
  · exact hs

/-- Updating positive inhibitory timescales preserves `IsAdmissibleParams`. -/
theorem IsAdmissibleParams.withInhibitoryTimescales {P : NeuralFieldParams}
    (hP : IsAdmissibleParams P) {q : ℝ × ℝ} (hp : 0 < q.1) (hs : 0 < q.2) :
    IsAdmissibleParams (Papers.arxiv_2609_13074.withInhibitoryTimescales P q) :=
  isAdmissibleParams_withInhibitoryTimescales hP.amp_nonneg hP.scale_pos hp hs

/-- `withInhibitoryTimescales` preserves `IsBaselineMotif`. -/
@[grind =]
theorem isBaselineMotif_withInhibitoryTimescales_iff (P : NeuralFieldParams) (q : ℝ × ℝ) :
    IsBaselineMotif (withInhibitoryTimescales P q) ↔ IsBaselineMotif P := by
  simp [isBaselineMotif_iff]

/-- When `P` already has unit timescales across all populations, setting `q = (1, 1)` leaves `P`
unchanged. -/
theorem withInhibitoryTimescales_one_eq_self {P : NeuralFieldParams} (hτ : ∀ m, P.tau m = 1) :
    withInhibitoryTimescales P (1, 1) = P := by
  ext m n
  · rfl
  · rfl
  · cases m <;> simp [hτ]

/-- Replaces the single synaptic coupling amplitude `amp m₀ n₀` of `P` with `α`, leaving all other
amplitudes, spatial scales, and time constants unchanged. -/
def withSingleAmp (P : NeuralFieldParams) (m₀ n₀ : SubtypePop) (α : ℝ) : NeuralFieldParams :=
  { P with amp := fun m n ↦ if m = m₀ ∧ n = n₀ then α else P.amp m n }

/-- Unfolds `withSingleAmp`. -/
theorem withSingleAmp_def (P : NeuralFieldParams) (m₀ n₀ : SubtypePop) (α : ℝ) :
    withSingleAmp P m₀ n₀ α =
      { P with amp := fun m n ↦ if m = m₀ ∧ n = n₀ then α else P.amp m n } := by rfl

/-- Entrywise evaluation of `(withSingleAmp P m₀ n₀ α).amp`. -/
@[simp, grind =]
theorem withSingleAmp_amp (P : NeuralFieldParams) (m₀ n₀ : SubtypePop) (α : ℝ)
    (m n : SubtypePop) :
    (withSingleAmp P m₀ n₀ α).amp m n = if m = m₀ ∧ n = n₀ then α else P.amp m n := by rfl

/-- `withSingleAmp` preserves all spatial decay scales. -/
@[simp, grind =]
theorem withSingleAmp_scale (P : NeuralFieldParams) (m₀ n₀ : SubtypePop) (α : ℝ) :
    (withSingleAmp P m₀ n₀ α).scale = P.scale := by rfl

/-- `withSingleAmp` preserves all membrane time constants. -/
@[simp, grind =]
theorem withSingleAmp_tau (P : NeuralFieldParams) (m₀ n₀ : SubtypePop) (α : ℝ) :
    (withSingleAmp P m₀ n₀ α).tau = P.tau := by rfl

/-- Updating a single amplitude with `0 ≤ α` preserves `IsAdmissibleParams`. -/
theorem IsAdmissibleParams.withSingleAmp {P : NeuralFieldParams} (hP : IsAdmissibleParams P)
    (m₀ n₀ : SubtypePop) {α : ℝ} (hα : 0 ≤ α) :
    IsAdmissibleParams (Papers.arxiv_2609_13074.withSingleAmp P m₀ n₀ α) := by
  rw [isAdmissibleParams_iff]
  refine ⟨fun m n ↦ ?_, hP.scale_pos, hP.tau_exc, hP.tau_pos⟩
  simp only [withSingleAmp_amp]
  split_ifs
  · exact hα
  · exact hP.amp_nonneg m n

/-- Replaces all outgoing spatial decay scales `scale m n₀` from presynaptic population `n₀` with
`α`, leaving all other spatial scales, amplitudes, and time constants unchanged. -/
def withPresynapticScale (P : NeuralFieldParams) (n₀ : SubtypePop) (α : ℝ) :
    NeuralFieldParams :=
  { P with scale := fun m n ↦ if n = n₀ then α else P.scale m n }

/-- Unfolds `withPresynapticScale`. -/
theorem withPresynapticScale_def (P : NeuralFieldParams) (n₀ : SubtypePop) (α : ℝ) :
    withPresynapticScale P n₀ α =
      { P with scale := fun m n ↦ if n = n₀ then α else P.scale m n } := by rfl

/-- `withPresynapticScale` preserves all synaptic coupling amplitudes. -/
@[simp, grind =]
theorem withPresynapticScale_amp (P : NeuralFieldParams) (n₀ : SubtypePop) (α : ℝ) :
    (withPresynapticScale P n₀ α).amp = P.amp := by rfl

/-- Entrywise evaluation of `(withPresynapticScale P n₀ α).scale`. -/
@[simp, grind =]
theorem withPresynapticScale_scale (P : NeuralFieldParams) (n₀ : SubtypePop) (α : ℝ)
    (m n : SubtypePop) :
    (withPresynapticScale P n₀ α).scale m n = if n = n₀ then α else P.scale m n := by rfl

/-- `withPresynapticScale` preserves all membrane time constants. -/
@[simp, grind =]
theorem withPresynapticScale_tau (P : NeuralFieldParams) (n₀ : SubtypePop) (α : ℝ) :
    (withPresynapticScale P n₀ α).tau = P.tau := by rfl

/-- Updating a presynaptic spatial decay scale with `0 < α` preserves `IsAdmissibleParams`. -/
theorem IsAdmissibleParams.withPresynapticScale {P : NeuralFieldParams} (hP : IsAdmissibleParams P)
    (n₀ : SubtypePop) {α : ℝ} (hα : 0 < α) :
    IsAdmissibleParams (Papers.arxiv_2609_13074.withPresynapticScale P n₀ α) := by
  rw [isAdmissibleParams_iff]
  refine ⟨hP.amp_nonneg, fun m n ↦ ?_, hP.tau_exc, hP.tau_pos⟩
  simp only [withPresynapticScale_scale]
  split_ifs
  · exact hα
  · exact hP.scale_pos m n

/-! ### Sampled inhibitory-timescale stability landscape (`\mathcal{S}`, `P_{\mathrm{stable}}`,
`\Lambda_{\min}`) -/

private theorem interfaceSinhTerm_congr_tau {P₁ P₂ : NeuralFieldParams}
    (hscale : P₁.scale = P₂.scale) (a : SubtypePop → ℝ) (m n : SubtypePop) :
    interfaceSinhTerm P₁ a m n = interfaceSinhTerm P₂ a m n := by
  simp [interfaceSinhTerm_def, hscale]

private theorem interfaceCoshTerm_congr_tau {P₁ P₂ : NeuralFieldParams}
    (hscale : P₁.scale = P₂.scale) (a : SubtypePop → ℝ) (m n : SubtypePop) :
    interfaceCoshTerm P₁ a m n = interfaceCoshTerm P₂ a m n := by
  simp [interfaceCoshTerm_def, hscale]

/-- `piecewiseThreshold` depends only on synaptic amplitudes and spatial scales, not on membrane
time constants `P.tau`. -/
theorem piecewiseThreshold_congr_tau {P₁ P₂ : NeuralFieldParams} (hamp : P₁.amp = P₂.amp)
    (hscale : P₁.scale = P₂.scale) (a : SubtypePop → ℝ) :
    piecewiseThreshold P₁ a = piecewiseThreshold P₂ a := by
  ext m
  cases m
  · simp [piecewiseThreshold_exc, piecewiseThresholdExc_def, hamp, hscale,
      interfaceSinhTerm_congr_tau hscale, interfaceCoshTerm_congr_tau hscale]
  · simp [piecewiseThreshold_pv, piecewiseThresholdPv_def, hamp, hscale,
      interfaceSinhTerm_congr_tau hscale, interfaceCoshTerm_congr_tau hscale]
  · simp [piecewiseThreshold_sst, piecewiseThresholdSst_def, hamp, hscale,
      interfaceSinhTerm_congr_tau hscale, interfaceCoshTerm_congr_tau hscale]

/-- `IsStationaryLineSolution` depends only on synaptic amplitudes and spatial scales, not on
membrane time constants `P.tau`. -/
theorem isStationaryLineSolution_congr_tau {P₁ P₂ : NeuralFieldParams} (hamp : P₁.amp = P₂.amp)
    (hscale : P₁.scale = P₂.scale) {θ : SubtypePop → ℝ} {U : SubtypePop → ℝ → ℝ} :
    IsStationaryLineSolution P₁ θ U ↔ IsStationaryLineSolution P₂ θ U := by
  have hk : expWeightKernel P₁ = expWeightKernel P₂ := by
    ext m n z
    simp [expWeightKernel_def, hamp, hscale]
  simp [isStationaryLineSolution_iff, hk]

/-- `IsSymmetricLineBump` depends only on synaptic amplitudes and spatial scales, not on membrane
time constants `P.tau`. -/
theorem isSymmetricLineBump_congr_tau {P₁ P₂ : NeuralFieldParams} (hamp : P₁.amp = P₂.amp)
    (hscale : P₁.scale = P₂.scale) {θ a : SubtypePop → ℝ} {U : SubtypePop → ℝ → ℝ} :
    IsSymmetricLineBump P₁ θ a U ↔ IsSymmetricLineBump P₂ θ a U := by
  constructor <;> intro h
  · exact
      { halfwidth_pos := h.halfwidth_pos
        isStationary := (isStationaryLineSolution_congr_tau hamp hscale).mp h.isStationary
        even := h.even
        gt_on_active := h.gt_on_active
        eq_at_right := h.eq_at_right
        lt_outside := h.lt_outside }
  · exact
      { halfwidth_pos := h.halfwidth_pos
        isStationary := (isStationaryLineSolution_congr_tau hamp hscale).mpr h.isStationary
        even := h.even
        gt_on_active := h.gt_on_active
        eq_at_right := h.eq_at_right
        lt_outside := h.lt_outside }

/-- Predicate recording that the sampled inhibitory-timescale point `q = (τ_p, τ_s)` admits a
genuine symmetric single-active-region stationary bump with active half-widths `a`. -/
def validBumpPoint (P : NeuralFieldParams) (a : SubtypePop → ℝ) (q : ℝ × ℝ) : Prop :=
  IsSymmetricLineBump (withInhibitoryTimescales P q)
    (piecewiseThreshold (withInhibitoryTimescales P q) a) a
    (stationaryBumpProfile (withInhibitoryTimescales P q) a)

/-- Unfolds `validBumpPoint`. -/
theorem validBumpPoint_def (P : NeuralFieldParams) (a : SubtypePop → ℝ) (q : ℝ × ℝ) :
    validBumpPoint P a q ↔
      IsSymmetricLineBump (withInhibitoryTimescales P q)
        (piecewiseThreshold (withInhibitoryTimescales P q) a) a
        (stationaryBumpProfile (withInhibitoryTimescales P q) a) := by rfl

/-- Stationary bump validity at any inhibitory-timescale pair `q = (τ_p, τ_s)` is equivalent to
stationary bump validity of the base parameter set `P` (since stationary equilibria do not depend
on membrane time constants). -/
theorem validBumpPoint_iff_base (P : NeuralFieldParams) (a : SubtypePop → ℝ) (q : ℝ × ℝ) :
    validBumpPoint P a q ↔
      IsSymmetricLineBump P (piecewiseThreshold P a) a (stationaryBumpProfile P a) := by
  rw [validBumpPoint_def,
    piecewiseThreshold_congr_tau (withInhibitoryTimescales_amp P q)
      (withInhibitoryTimescales_scale P q) a,
    stationaryBumpProfile_congr_tau (withInhibitoryTimescales_amp P q)
      (withInhibitoryTimescales_scale P q) a]
  exact isSymmetricLineBump_congr_tau (withInhibitoryTimescales_amp P q)
    (withInhibitoryTimescales_scale P q)

/-- Stationary bump validity is invariant across all sampled points `q₁, q₂` in the inhibitory
timescale plane. -/
theorem validBumpPoint_congr_q (P : NeuralFieldParams) (a : SubtypePop → ℝ) (q₁ q₂ : ℝ × ℝ) :
    validBumpPoint P a q₁ ↔ validBumpPoint P a q₂ := by
  rw [validBumpPoint_iff_base, validBumpPoint_iff_base]

/-- Subset `\mathcal{S}` of sampled inhibitory-timescale points `pts` that support a valid
single-active-region stationary bump and are linearly stable (`\Lambda < 0`). -/
def stableSampleSubset (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (pts : Finset (ℝ × ℝ)) : Finset (ℝ × ℝ) :=
  @Finset.filter (ℝ × ℝ)
    (fun q ↦ validBumpPoint P a q ∧ IsLinearlyStable (withInhibitoryTimescales P q) a)
    (Classical.decPred _) pts

/-- Unfolds `stableSampleSubset`. -/
theorem stableSampleSubset_def (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (pts : Finset (ℝ × ℝ))
    [DecidablePred fun q ↦
      validBumpPoint P a q ∧ IsLinearlyStable (withInhibitoryTimescales P q) a] :
    stableSampleSubset P a pts =
      pts.filter fun q ↦
        validBumpPoint P a q ∧ IsLinearlyStable (withInhibitoryTimescales P q) a := by
  unfold stableSampleSubset
  congr!

/-- Membership characterization for `stableSampleSubset`. -/
@[simp, grind =]
theorem mem_stableSampleSubset {P : NeuralFieldParams} {a : SubtypePop → ℝ}
    {pts : Finset (ℝ × ℝ)} {q : ℝ × ℝ} :
    q ∈ stableSampleSubset P a pts ↔
      q ∈ pts ∧ validBumpPoint P a q ∧ IsLinearlyStable (withInhibitoryTimescales P q) a := by
  classical
  simp only [stableSampleSubset, Finset.mem_filter]

/-- Proportion `P_{\mathrm{stable}} = |\mathcal{S}| / |\mathcal{P}|` of sampled inhibitory
timescale points supporting a linearly stable stationary bump. -/
def stableSampleProportion (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (pts : Finset (ℝ × ℝ)) : ℝ :=
  ((stableSampleSubset P a pts).card : ℝ) / (pts.card : ℝ)

/-- Unfolds `stableSampleProportion`. -/
theorem stableSampleProportion_def (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (pts : Finset (ℝ × ℝ)) :
    stableSampleProportion P a pts =
      ((stableSampleSubset P a pts).card : ℝ) / (pts.card : ℝ) := by rfl

/-- Finite set of overall stability metrics `\Lambda(q)` evaluated across all sampled points `q`
that admit a valid single-active-region stationary bump. -/
def validSampleMetrics (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (pts : Finset (ℝ × ℝ)) : Finset ℝ :=
  @Finset.image (ℝ × ℝ) ℝ (Classical.decEq ℝ)
    (fun q ↦ stabilityMetric (withInhibitoryTimescales P q) a)
    (@Finset.filter (ℝ × ℝ) (fun q ↦ validBumpPoint P a q) (Classical.decPred _) pts)

/-- Unfolds `validSampleMetrics`. -/
theorem validSampleMetrics_def (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (pts : Finset (ℝ × ℝ)) [DecidableEq ℝ] [DecidablePred fun q ↦ validBumpPoint P a q] :
    validSampleMetrics P a pts =
      (pts.filter fun q ↦ validBumpPoint P a q).image
        fun q ↦ stabilityMetric (withInhibitoryTimescales P q) a := by
  unfold validSampleMetrics
  congr!

/-- Membership characterization for `validSampleMetrics`. -/
@[simp, grind =]
theorem mem_validSampleMetrics {P : NeuralFieldParams} {a : SubtypePop → ℝ}
    {pts : Finset (ℝ × ℝ)} {v : ℝ} :
    v ∈ validSampleMetrics P a pts ↔
      ∃ q ∈ pts, validBumpPoint P a q ∧
        stabilityMetric (withInhibitoryTimescales P q) a = v := by
  classical
  simp only [validSampleMetrics, Finset.mem_image, Finset.mem_filter, and_assoc]

/-- Minimum stability metric `\Lambda_{\min}` over sampled points supporting a valid stationary
bump, returning `none` when no valid stationary bump exists on `pts`. -/
def minSampledStabilityMetric (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (pts : Finset (ℝ × ℝ)) : Option ℝ :=
  if h : (validSampleMetrics P a pts).Nonempty then
    some ((validSampleMetrics P a pts).min' h)
  else
    none

/-- Unfolds `minSampledStabilityMetric`. -/
theorem minSampledStabilityMetric_def (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (pts : Finset (ℝ × ℝ)) :
    minSampledStabilityMetric P a pts =
      if h : (validSampleMetrics P a pts).Nonempty then
        some ((validSampleMetrics P a pts).min' h)
      else
        none := by rfl

/-- `stableSampleProportion` is always nonnegative. -/
theorem stableSampleProportion_nonneg (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (pts : Finset (ℝ × ℝ)) : 0 ≤ stableSampleProportion P a pts := by
  rw [stableSampleProportion_def]
  positivity

/-- `stableSampleProportion` never exceeds `1`. -/
theorem stableSampleProportion_le_one (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (pts : Finset (ℝ × ℝ)) : stableSampleProportion P a pts ≤ 1 := by
  rw [stableSampleProportion_def]
  rcases eq_or_ne pts.card 0 with h0 | hne
  · simp [h0]
  · have hpos : (0 : ℝ) < (pts.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    rw [div_le_one hpos]
    have hsub : stableSampleSubset P a pts ⊆ pts := fun q hq ↦ (mem_stableSampleSubset.mp hq).1
    exact Nat.cast_le.mpr (Finset.card_le_card hsub)

/-- `stableSampleProportion` vanishes whenever no sampled point supports a linearly stable valid
stationary bump. -/
theorem stableSampleProportion_eq_zero_of_all_unstable {P : NeuralFieldParams}
    {a : SubtypePop → ℝ} {pts : Finset (ℝ × ℝ)}
    (hunstable : ∀ q ∈ pts, validBumpPoint P a q →
      ¬ IsLinearlyStable (withInhibitoryTimescales P q) a) :
    stableSampleProportion P a pts = 0 := by
  have hemp : stableSampleSubset P a pts = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    rintro q hq
    rw [mem_stableSampleSubset] at hq
    exact hunstable q hq.1 hq.2.1 hq.2.2
  simp [stableSampleProportion_def, hemp]

/-- Pointwise stability expansion across a fixed sample grid `pts` implies monotonicity of
`stableSampleProportion`. -/
theorem stableSampleProportion_mono_of_sub {P₁ P₂ : NeuralFieldParams} {a₁ a₂ : SubtypePop → ℝ}
    {pts : Finset (ℝ × ℝ)}
    (hsub : stableSampleSubset P₁ a₁ pts ⊆ stableSampleSubset P₂ a₂ pts) :
    stableSampleProportion P₁ a₁ pts ≤ stableSampleProportion P₂ a₂ pts := by
  rw [stableSampleProportion_def, stableSampleProportion_def]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (Nat.cast_nonneg _)

/-- Strict expansion of `stableSampleSubset` on a nonempty sample grid implies strict increase of
`stableSampleProportion`. -/
theorem stableSampleProportion_strictMono_of_ssubset {P₁ P₂ : NeuralFieldParams}
    {a₁ a₂ : SubtypePop → ℝ} {pts : Finset (ℝ × ℝ)}
    (hssub : stableSampleSubset P₁ a₁ pts ⊂ stableSampleSubset P₂ a₂ pts) :
    stableSampleProportion P₁ a₁ pts < stableSampleProportion P₂ a₂ pts := by
  have hpts_pos : 0 < pts.card := by
    obtain ⟨q, hq, _⟩ := Finset.exists_of_ssubset hssub
    exact Finset.card_pos.mpr ⟨q, (mem_stableSampleSubset.mp hq).1⟩
  rw [stableSampleProportion_def, stableSampleProportion_def]
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (Finset.card_lt_card hssub))
    (Nat.cast_pos.mpr hpts_pos)

/-- `minSampledStabilityMetric` is `none` if and only if no sampled point in `pts` admits a valid
stationary bump. -/
theorem minSampledStabilityMetric_eq_none_iff (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (pts : Finset (ℝ × ℝ)) :
    minSampledStabilityMetric P a pts = none ↔ ∀ q ∈ pts, ¬ validBumpPoint P a q := by
  rw [minSampledStabilityMetric_def]
  split_ifs with h
  · simp only [false_iff]
    obtain ⟨v, hv⟩ := h
    obtain ⟨q, hq, hval, _⟩ := mem_validSampleMetrics.mp hv
    exact fun hall ↦ hall q hq hval
  · simp only [true_iff]
    intro q hq hval
    exact h ⟨_, mem_validSampleMetrics.mpr ⟨q, hq, hval, rfl⟩⟩

/-- Positive `stableSampleProportion` holds if and only if `\Lambda_{\min}` is defined and strictly
negative (`∃ l, minSampledStabilityMetric P a pts = some l ∧ l < 0`). -/
theorem minSampledStabilityMetric_neg_iff_exists_stable (P : NeuralFieldParams)
    (a : SubtypePop → ℝ) (pts : Finset (ℝ × ℝ)) :
    (∃ l : ℝ, minSampledStabilityMetric P a pts = some l ∧ l < 0) ↔
      0 < stableSampleProportion P a pts := by
  constructor
  · rintro ⟨l, hsome, hl⟩
    rw [minSampledStabilityMetric_def] at hsome
    split_ifs at hsome with hne
    injection hsome with hl_eq
    subst hl_eq
    have hmem : (validSampleMetrics P a pts).min' hne ∈ validSampleMetrics P a pts :=
      Finset.min'_mem _ hne
    obtain ⟨q, hq, hval, hmet⟩ := mem_validSampleMetrics.mp hmem
    have hstab : IsLinearlyStable (withInhibitoryTimescales P q) a := by
      rw [isLinearlyStable_def, hmet]
      exact hl
    have hq_sub : q ∈ stableSampleSubset P a pts :=
      mem_stableSampleSubset.mpr ⟨hq, hval, hstab⟩
    have hcard_sub : 0 < (stableSampleSubset P a pts).card := Finset.card_pos.mpr ⟨q, hq_sub⟩
    have hcard_pts : 0 < pts.card := Finset.card_pos.mpr ⟨q, hq⟩
    rw [stableSampleProportion_def]
    exact div_pos (Nat.cast_pos.mpr hcard_sub) (Nat.cast_pos.mpr hcard_pts)
  · intro hpos
    rw [stableSampleProportion_def] at hpos
    have hcard : 0 < (stableSampleSubset P a pts).card := by
      by_contra h0
      push Not at h0
      have hc0 : (stableSampleSubset P a pts).card = 0 := Nat.le_zero.mp h0
      simp [hc0] at hpos
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hcard
    obtain ⟨hq_pts, hval, hstab⟩ := mem_stableSampleSubset.mp hq
    have hmem : stabilityMetric (withInhibitoryTimescales P q) a ∈ validSampleMetrics P a pts :=
      mem_validSampleMetrics.mpr ⟨q, hq_pts, hval, rfl⟩
    have hne : (validSampleMetrics P a pts).Nonempty := ⟨_, hmem⟩
    refine ⟨(validSampleMetrics P a pts).min' hne, ?_, ?_⟩
    · rw [minSampledStabilityMetric_def, dite_eq_left hne]
    · exact (Finset.min'_le _ _ hmem).trans_lt (isLinearlyStable_def _ _ |>.mp hstab)

/-- Whenever `minSampledStabilityMetric` takes a nonnegative (in particular strictly positive)
value `0 ≤ l`, the entire sampled slice is unstable (`stableSampleProportion P a pts = 0`). -/
theorem minSampledStabilityMetric_nonneg_implies_stableSampleProportion_eq_zero
    {P : NeuralFieldParams} {a : SubtypePop → ℝ} {pts : Finset (ℝ × ℝ)} {l : ℝ}
    (hsome : minSampledStabilityMetric P a pts = some l) (hl : 0 ≤ l) :
    stableSampleProportion P a pts = 0 := by
  have hnot : ¬ (0 < stableSampleProportion P a pts) := by
    rw [← minSampledStabilityMetric_neg_iff_exists_stable]
    rintro ⟨l', hsome', hl'⟩
    rw [hsome] at hsome'
    injection hsome' with heq
    linarith
  linarith [stableSampleProportion_nonneg P a pts]

/-- Strict-positivity corollary: if `minSampledStabilityMetric P a pts = some l` with `0 < l`, then
`stableSampleProportion P a pts = 0`. -/
theorem minSampledStabilityMetric_pos_implies_stableSampleProportion_eq_zero
    {P : NeuralFieldParams} {a : SubtypePop → ℝ} {pts : Finset (ℝ × ℝ)} {l : ℝ}
    (hsome : minSampledStabilityMetric P a pts = some l) (hl : 0 < l) :
    stableSampleProportion P a pts = 0 :=
  minSampledStabilityMetric_nonneg_implies_stableSampleProportion_eq_zero hsome hl.le

/-! ### Shifted Routh–Hurwitz eigenvalue bounds and timescale-rescaled matrix invariants -/

/-- Exact characterization of `\Lambda_{\mathrm{shift}}^{\mathrm{red}} < \mu` in terms of root
placement in `Complex.openLeftHalfPlaneAt μ` and shifted `Polynomial.IsComplexHurwitzStable`. -/
theorem lambdaShiftReduced_lt_iff_complexHurwitzStable (P : NeuralFieldParams)
    (a : SubtypePop → ℝ) (μ : ℝ) :
    lambdaShiftReduced P a < μ ↔
      (((shiftReducedQuadReal P a).map (algebraMap ℝ ℂ)).comp
        (X + C (μ : ℂ))).IsComplexHurwitzStable := by
  have hp_ne : (shiftReducedQuadReal P a).map (algebraMap ℝ ℂ) ≠ 0 := by
    intro h0
    have hcoeff : ((shiftReducedQuadReal P a).map (algebraMap ℝ ℂ)).coeff 2 = 0 := by
      simp [h0]
    simp [shiftReducedQuadReal_def] at hcoeff
  rw [lambdaShiftReduced_def, Finset.max'_lt_iff]
  simp only [Finset.mem_image, Multiset.mem_toFinset, forall_exists_index, and_imp]
  rw [Polynomial.isComplexHurwitzStable_comp_add_ofReal_iff, and_iff_right hp_ne,
    nonTransShiftEigenvalues_def]
  simp_rw [Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def, Complex.mem_openLeftHalfPlaneAt_iff]
  exact ⟨fun h z hz ↦ h z.re z hz rfl, fun h _ z hz hre ↦ hre ▸ h z hz⟩

/-- Exact shifted Routh–Hurwitz characterization of `\Lambda_{\mathrm{shift}}^{\mathrm{red}} < \mu`
for any real threshold `\mu : ℝ`. -/
theorem lambdaShiftReduced_lt_iff (P : NeuralFieldParams) (a : SubtypePop → ℝ) (μ : ℝ) :
    lambdaShiftReduced P a < μ ↔
      shiftTrace P a < 2 * μ ∧
        0 < μ ^ 2 - shiftTrace P a * μ + shiftSecondInvariant P a := by
  have hp_ne : (shiftReducedQuadReal P a).map (algebraMap ℝ ℂ) ≠ 0 := by
    intro h0
    have hcoeff : ((shiftReducedQuadReal P a).map (algebraMap ℝ ℂ)).coeff 2 = 0 := by
      simp [h0]
    simp [shiftReducedQuadReal_def] at hcoeff
  rw [lambdaShiftReduced_lt_iff_complexHurwitzStable,
    Polynomial.isComplexHurwitzStable_comp_add_ofReal_iff, and_iff_right hp_ne]
  have hequiv : (∀ z : ℂ, ((shiftReducedQuadReal P a).map (algebraMap ℝ ℂ)).eval z = 0 →
      z ∈ Complex.openLeftHalfPlaneAt μ) ↔
      ∀ w : ℂ, w ^ 2 + ((2 * μ - shiftTrace P a : ℝ) : ℂ) * w +
        ((μ ^ 2 - shiftTrace P a * μ + shiftSecondInvariant P a : ℝ) : ℂ) = 0 →
          w.re < 0 := by
    have heval : ∀ w : ℂ,
        ((shiftReducedQuadReal P a).map (algebraMap ℝ ℂ)).eval (w + (μ : ℂ)) =
          w ^ 2 + ((2 * μ - shiftTrace P a : ℝ) : ℂ) * w +
            ((μ ^ 2 - shiftTrace P a * μ + shiftSecondInvariant P a : ℝ) : ℂ) := by
      intro w
      rw [shiftReducedQuadReal_def]
      simp only [Polynomial.eval_map, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
      change (w + (μ : ℂ)) ^ 2 - (shiftTrace P a : ℂ) * (w + (μ : ℂ)) +
          (shiftSecondInvariant P a : ℂ) = _
      push_cast
      ring
    constructor
    · intro h w hw
      have hz := h (w + (μ : ℂ)) (by rw [heval, hw])
      rw [Complex.mem_openLeftHalfPlaneAt_iff, Complex.add_re, Complex.ofReal_re] at hz
      linarith
    · intro h z hz
      have hw : (z - (μ : ℂ)).re < 0 := h (z - (μ : ℂ)) (by
        rw [← heval, sub_add_cancel, hz])
      rw [Complex.mem_openLeftHalfPlaneAt_iff]
      rw [Complex.sub_re, Complex.ofReal_re] at hw
      linarith
  rw [hequiv, ODE.forall_re_neg_of_quadratic_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩

/-- Exact characterization of `\Lambda_{\mathrm{scale}} < \mu` in terms of root placement in
`Complex.openLeftHalfPlaneAt μ` and shifted `Polynomial.IsComplexHurwitzStable`. -/
theorem lambdaScale_lt_iff_complexHurwitzStable (P : NeuralFieldParams) (a : SubtypePop → ℝ)
    (μ : ℝ) :
    lambdaScale P a < μ ↔
      (((scaleCharpolyReal P a).map (algebraMap ℝ ℂ)).comp
        (X + C (μ : ℂ))).IsComplexHurwitzStable := by
  have hp_ne : (scaleCharpolyReal P a).map (algebraMap ℝ ℂ) ≠ 0 := by
    rw [scaleCharpolyReal_def, ← Matrix.charpoly_map, ← scaleGenMatrix_def]
    exact (Matrix.charpoly_monic _).ne_zero
  rw [lambdaScale_def, Finset.max'_lt_iff]
  simp only [Finset.mem_image, Multiset.mem_toFinset, forall_exists_index, and_imp]
  rw [Polynomial.isComplexHurwitzStable_comp_add_ofReal_iff, and_iff_right hp_ne,
    scaleEigenvalues_def, scaleGenMatrix_def, Matrix.charpoly_map, ← scaleCharpolyReal_def]
  simp_rw [Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def, Complex.mem_openLeftHalfPlaneAt_iff]
  exact ⟨fun h z hz ↦ h z.re z hz rfl, fun h _ z hz hre ↦ hre ▸ h z hz⟩

/-- Exact shifted Routh–Hurwitz characterization of `\Lambda_{\mathrm{scale}} < \mu` for any real
threshold `\mu : ℝ`. -/
theorem lambdaScale_lt_iff (P : NeuralFieldParams) (a : SubtypePop → ℝ) (μ : ℝ) :
    lambdaScale P a < μ ↔
      0 < 3 * μ - scaleTrace P a ∧
        0 < μ ^ 3 - scaleTrace P a * μ ^ 2 + scaleSecondInvariant P a * μ - scaleDet P a ∧
        μ ^ 3 - scaleTrace P a * μ ^ 2 + scaleSecondInvariant P a * μ - scaleDet P a <
          (3 * μ - scaleTrace P a) *
            (3 * μ ^ 2 - 2 * scaleTrace P a * μ + scaleSecondInvariant P a) := by
  have hp_ne : (scaleCharpolyReal P a).map (algebraMap ℝ ℂ) ≠ 0 := by
    rw [scaleCharpolyReal_def, ← Matrix.charpoly_map, ← scaleGenMatrix_def]
    exact (Matrix.charpoly_monic _).ne_zero
  rw [lambdaScale_lt_iff_complexHurwitzStable,
    Polynomial.isComplexHurwitzStable_comp_add_ofReal_iff, and_iff_right hp_ne]
  have hequiv : (∀ z : ℂ, ((scaleCharpolyReal P a).map (algebraMap ℝ ℂ)).eval z = 0 →
      z ∈ Complex.openLeftHalfPlaneAt μ) ↔
      ∀ w : ℂ, w ^ 3 + ((3 * μ - scaleTrace P a : ℝ) : ℂ) * w ^ 2 +
        ((3 * μ ^ 2 - 2 * scaleTrace P a * μ + scaleSecondInvariant P a : ℝ) : ℂ) * w +
        ((μ ^ 3 - scaleTrace P a * μ ^ 2 + scaleSecondInvariant P a * μ -
          scaleDet P a : ℝ) : ℂ) = 0 → w.re < 0 := by
    have heval : ∀ w : ℂ,
        ((scaleCharpolyReal P a).map (algebraMap ℝ ℂ)).eval (w + (μ : ℂ)) =
          w ^ 3 + ((3 * μ - scaleTrace P a : ℝ) : ℂ) * w ^ 2 +
            ((3 * μ ^ 2 - 2 * scaleTrace P a * μ + scaleSecondInvariant P a : ℝ) : ℂ) * w +
            ((μ ^ 3 - scaleTrace P a * μ ^ 2 + scaleSecondInvariant P a * μ -
              scaleDet P a : ℝ) : ℂ) := by
      intro w
      rw [scaleCharpolyReal_eq]
      simp only [Polynomial.eval_map, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
      change (w + (μ : ℂ)) ^ 3 - (scaleTrace P a : ℂ) * (w + (μ : ℂ)) ^ 2 +
          (scaleSecondInvariant P a : ℂ) * (w + (μ : ℂ)) - (scaleDet P a : ℂ) = _
      push_cast
      ring
    constructor
    · intro h w hw
      have hz := h (w + (μ : ℂ)) (by rw [heval, hw])
      rw [Complex.mem_openLeftHalfPlaneAt_iff, Complex.add_re, Complex.ofReal_re] at hz
      linarith
    · intro h z hz
      have hw : (z - (μ : ℂ)).re < 0 := h (z - (μ : ℂ)) (by
        rw [← heval, sub_add_cancel, hz])
      rw [Complex.mem_openLeftHalfPlaneAt_iff]
      rw [Complex.sub_re, Complex.ofReal_re] at hw
      linarith
  rw [hequiv]
  exact Polynomial.forall_re_neg_of_cubic_iff_minimal _ _ _

/-- If `shiftSecondInvariant P a < 0` on a transverse stationary bump (`∀ n, U_n'(a_n) < 0`,
`∀ m, P.tau m ≠ 0`), then `0 < lambdaShift P a`. -/
theorem lambdaShift_pos_of_shiftSecondInvariant_neg {P : NeuralFieldParams}
    (hτ : ∀ m, P.tau m ≠ 0) {a : SubtypePop → ℝ}
    (hderiv : ∀ n, deriv (stationaryBumpProfile P a n) (a n) < 0)
    (hc1 : shiftSecondInvariant P a < 0) :
    0 < lambdaShift P a := by
  rw [lambdaShift_eq_lambdaShiftReduced hτ hderiv hc1.ne]
  by_contra hle
  push Not at hle
  let t := shiftTrace P a
  let c := shiftSecondInvariant P a
  let μ : ℝ := min 1 ((-c) / (2 * (|t| + 1)))
  have hμ_pos : 0 < μ := lt_min zero_lt_one (div_pos (neg_pos.mpr hc1) (by positivity))
  have hμ_le_one : μ ≤ 1 := min_le_left _ _
  have hμ_le_div : μ ≤ (-c) / (2 * (|t| + 1)) := min_le_right _ _
  have hlt : lambdaShiftReduced P a < μ := hle.trans_lt hμ_pos
  obtain ⟨_, hquad⟩ := (lambdaShiftReduced_lt_iff P a μ).mp hlt
  have h1 : μ ^ 2 ≤ μ := by nlinarith
  have h2 : -t * μ ≤ |t| * μ := mul_le_mul_of_nonneg_right (neg_le_abs t) hμ_pos.le
  have h3 : (1 + |t|) * μ ≤ -c / 2 := by
    have hpos : 0 < 2 * (|t| + 1) := by positivity
    have hmul := (le_div_iff₀ hpos).mp hμ_le_div
    linarith
  linarith

end Papers.arxiv_2609_13074
