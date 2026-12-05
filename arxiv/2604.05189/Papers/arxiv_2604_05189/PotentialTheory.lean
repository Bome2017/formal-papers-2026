module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bosco Nyandwi, Christian Hägg, Celestin
   Kurujyibwami, Leon Fidele Ruganzu Uwimbabazi, "Voronoi limit measures for iterates of
   constant-coefficient differential operators on rational functions with simple poles",
   arXiv:2604.05189v1, https://arxiv.org/abs/2604.05189. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.LogarithmicPotential.Extended
public import PaperLib.Analysis.Polynomial.ZeroClustering
public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.MaximumPrinciple
public import PaperLib.MeasureTheory.Measure.VagueCompactness
public import PaperLib.Probability.FunctionalLimit.ConvergenceModes
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Support

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.Topology.UniformSpace.Ascoli

/-!
# Planar Potential Theory, Zero-Counting Measures, and Distributional Riesz Measures

Develops the foundational planar potential-theoretic machinery under standard Lean axioms, built on
canonical `PaperLib` carriers:

* Companion lemmas for normalized zero-counting measures `Polynomial.zeroCountingMeasure`
  (`PaperLib.Analysis.Polynomial.ZeroClustering`),
* Mass lower semicontinuity, vanishing mass away from the limit support, and smooth test-function
  density for `MeasureTheory.TendstoVaguely`
  (`PaperLib.Probability.FunctionalLimit.ConvergenceModes`),
* Subharmonic (`+log ‖z - w‖`) extended-real and real-valued logarithmic potentials
  (`erealLogPotential := -MeasureTheory.extLogPotentialℂ`, `logPotential`), local integrability,
  the distributional Laplacian identity, and polynomial zero-counting potential formulas
  (`erealLogPotential_zeroCountingMeasure`, subharmonicity), and
* Distributional Riesz measures (`IsDistributionalRieszMeasure`, `rieszMeasure`), uniqueness, and
  vanishing on harmonic open loci.

Local `L¹` convergence of shifted logarithmic potentials, vague-convergence transfer, and
asymptotic total-mass formulas live in `Papers/arxiv_2604_05189/PotentialCompactness.lean`.

## Main declarations

* `Papers.arxiv_2604_05189.card_roots_eq_natDegree`,
  `Papers.arxiv_2604_05189.zeroCountingMeasure_univ`,
  `Papers.arxiv_2604_05189.isFiniteMeasure_zeroCountingMeasure`,
  `Papers.arxiv_2604_05189.zeroCountingMeasure_apply`,
  `Papers.arxiv_2604_05189.exists_closedBall_compl_zeroCountingMeasure_eq_zero`.
* `Papers.arxiv_2604_05189.measure_univ_le_of_tendstoVaguely`,
  `Papers.arxiv_2604_05189.isFiniteMeasure_of_tendstoVaguely`,
  `Papers.arxiv_2604_05189.tendsto_measure_compact_eq_zero_of_tendstoVaguely`,
  `Papers.arxiv_2604_05189.tendstoVaguely_of_tendsto_testFunction`.
* `Papers.arxiv_2604_05189.erealLogPotential`, `Papers.arxiv_2604_05189.logPotential`,
  `Papers.arxiv_2604_05189.erealLogPotential_lt_top`,
  `Papers.arxiv_2604_05189.locallyIntegrable_logPotential`,
  `Papers.arxiv_2604_05189.integral_logPotential_sub_const_mul_laplacian`,
  `Papers.arxiv_2604_05189.erealLogPotential_zeroCountingMeasure`,
  `Papers.arxiv_2604_05189.logPotential_zeroCountingMeasure_of_eval_ne_zero`,
  `Papers.arxiv_2604_05189.isPlurisubharmonicOn_erealLogPotential_zeroCountingMeasure`.
* `Papers.arxiv_2604_05189.IsDistributionalRieszMeasure`,
  `Papers.arxiv_2604_05189.rieszMeasure`,
  `Papers.arxiv_2604_05189.isDistributionalRieszMeasure_rieszMeasure`,
  `Papers.arxiv_2604_05189.IsDistributionalRieszMeasure.measure_eq_zero_of_harmonicOnNhd`.

## Source correspondence

Reference: `Paper3BoscoArxiv.tex` (`arXiv:2604.05189v1`).

* Definition 1 (`\label{def:zcmeasure}`): `Polynomial.zeroCountingMeasure` and companion lemmas.
* Remark 2 (`\label{rem:logpot_poly}`): `erealLogPotential_zeroCountingMeasure`,
  `logPotential_zeroCountingMeasure_of_eval_ne_zero`, `logPotential_zeroCountingMeasure_ae_eq`,
  `isPlurisubharmonicOn_erealLogPotential_zeroCountingMeasure`.
* Definition 3 (`\label{def:vague}`), Corollaries 15 & 19 (`\label{cor:away_from_V}`,
  `\label{cor:away_from_V_r}`): `MeasureTheory.TendstoVaguely`,
  `measure_univ_le_of_tendstoVaguely`, `tendsto_measure_compact_eq_zero_of_tendstoVaguely`,
  `tendstoVaguely_of_tendsto_testFunction`.
* Subsections 2.3–2.5 (`\label{sub:sec2_logpot}`, `\label{sub:sec2_harm}`, `\label{sub:sec2_BH}`):
  `erealLogPotential`, `logPotential`, `integral_logPotential_sub_const_mul_laplacian`,
  `IsDistributionalRieszMeasure`, `rieszMeasure`, `measure_eq_zero_of_harmonicOnNhd`.

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal CompactlySupported Distributions BoundedContinuousFunction ContDiff
  Laplacian

namespace Papers.arxiv_2604_05189

/-! ### 1. Zero-counting measure of a complex polynomial -/

private lemma multiset_dirac_sum_apply (m : Multiset ℂ) (s : Set ℂ) [DecidablePred (· ∈ s)] :
    (m.map Measure.dirac).sum s = (Multiset.countP (· ∈ s) m : ℝ≥0∞) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, add_apply, ih, Measure.dirac_apply,
      Multiset.countP_cons]
    by_cases ha : a ∈ s <;> simp [ha, add_comm]

private lemma integrable_multiset_dirac_sum (m : Multiset ℂ) (f : ℂ → ℝ) :
    Integrable f (m.map Measure.dirac).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    exact integrable_add_measure.mpr ⟨integrable_dirac (by simp), ih⟩

/-- The complex root multiset of any complex polynomial `Q` has cardinality `Q.natDegree`. -/
theorem card_roots_eq_natDegree (Q : Polynomial ℂ) :
    Q.roots.card = Q.natDegree :=
  (IsAlgClosed.splits Q).natDegree_eq_card_roots.symm

/-- For `1 ≤ Q.natDegree`, the normalized zero-counting measure of `Q` has unit total mass. -/
theorem zeroCountingMeasure_univ {Q : Polynomial ℂ} (hQ : 1 ≤ Q.natDegree) :
    Q.zeroCountingMeasure Set.univ = 1 :=
  (Polynomial.isProbabilityMeasure_zeroCountingMeasure hQ).measure_univ

/-- Every `Q.zeroCountingMeasure` is a finite Borel measure on `ℂ`. -/
theorem isFiniteMeasure_zeroCountingMeasure (Q : Polynomial ℂ) :
    IsFiniteMeasure Q.zeroCountingMeasure := by
  rcases Nat.eq_zero_or_pos Q.natDegree with h0 | hpos
  · rw [Polynomial.zeroCountingMeasure_of_natDegree_eq_zero h0]; infer_instance
  · have := Polynomial.isProbabilityMeasure_zeroCountingMeasure hpos; infer_instance

/-- Every `Q.zeroCountingMeasure` is a locally finite Borel measure on `ℂ`. -/
theorem isLocallyFiniteMeasure_zeroCountingMeasure (Q : Polynomial ℂ) :
    IsLocallyFiniteMeasure Q.zeroCountingMeasure := by
  have := isFiniteMeasure_zeroCountingMeasure Q; infer_instance

/-- Every `Q.zeroCountingMeasure` is finite on compact subsets of `ℂ`. -/
theorem isFiniteMeasureOnCompacts_zeroCountingMeasure (Q : Polynomial ℂ) :
    IsFiniteMeasureOnCompacts Q.zeroCountingMeasure := by
  have := isFiniteMeasure_zeroCountingMeasure Q; infer_instance

/-- Every function `f : ℂ → ℝ` is integrable against `Q.zeroCountingMeasure`. -/
theorem integrable_zeroCountingMeasure (Q : Polynomial ℂ) (f : ℂ → ℝ) :
    Integrable f Q.zeroCountingMeasure := by
  rcases Nat.eq_zero_or_pos Q.natDegree with h0 | hpos
  · rw [Polynomial.zeroCountingMeasure_of_natDegree_eq_zero h0]; exact integrable_zero_measure
  · rw [Polynomial.zeroCountingMeasure_of_natDegree_ne_zero hpos.ne']
    exact (integrable_multiset_dirac_sum Q.roots f).smul_measure
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hpos.ne'))

/-- Evaluation of `Q.zeroCountingMeasure` on any decidable set `s` counts roots in `s` divided by
`Q.natDegree`. -/
theorem zeroCountingMeasure_apply (Q : Polynomial ℂ) (s : Set ℂ) [DecidablePred (· ∈ s)] :
    Q.zeroCountingMeasure s =
      (Multiset.countP (· ∈ s) Q.roots : ℝ≥0∞) / (Q.natDegree : ℝ≥0∞) := by
  rcases Nat.eq_zero_or_pos Q.natDegree with h0 | hpos
  · have hroots : Q.roots = 0 := by
      by_cases hQ0 : Q = 0
      · simp [hQ0]
      · obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp h0; rw [← hc]; simp
    simp [Polynomial.zeroCountingMeasure_of_natDegree_eq_zero h0, hroots]
  · rw [Polynomial.zeroCountingMeasure_of_natDegree_ne_zero hpos.ne', smul_apply, smul_eq_mul,
      multiset_dirac_sum_apply, div_eq_mul_inv, mul_comm]

/-- Every `Q.zeroCountingMeasure` vanishes outside a closed disc centered at the origin. -/
theorem exists_closedBall_compl_zeroCountingMeasure_eq_zero (Q : Polynomial ℂ) :
    ∃ R ≥ 0, Q.zeroCountingMeasure (Metric.closedBall 0 R)ᶜ = 0 := by
  classical
  let R : ℝ := (Q.roots.map (fun w : ℂ ↦ ‖w‖)).sum
  have hR : 0 ≤ R := Multiset.sum_nonneg fun x hx ↦ by
    obtain ⟨w, -, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg w
  refine ⟨R, hR, ?_⟩
  rw [zeroCountingMeasure_apply, ENNReal.div_eq_zero_iff]
  left
  rw [Nat.cast_eq_zero, Multiset.countP_eq_zero]
  intro w hw hmem; apply hmem; rw [mem_closedBall_zero_iff]
  exact Multiset.single_le_sum (fun x hx ↦ by
    obtain ⟨u, -, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg u)
    (‖w‖) (Multiset.mem_map_of_mem _ hw)

/-! ### 2. Vague convergence of Borel measures on `ℂ` -/

/-- Lower semicontinuity of total mass under vague convergence: if `ν n Set.univ ≤ M < ⊤` for all
`n` and `ν` converges vaguely to `μ`, then `μ Set.univ ≤ M`. -/
theorem measure_univ_le_of_tendstoVaguely {ν : ℕ → Measure ℂ} {μ : Measure ℂ}
    {M : ℝ≥0∞} (hM : M ≠ ⊤) (hν : ∀ n, ν n Set.univ ≤ M)
    (hv : MeasureTheory.TendstoVaguely ν Filter.atTop μ) : μ Set.univ ≤ M := by
  obtain ⟨hμ_comp, -, hv_int⟩ := MeasureTheory.tendstoVaguely_iff.mp hv
  have hfin : ∀ n, IsFiniteMeasure (ν n) := fun n ↦ ⟨lt_of_le_of_lt (hν n) hM.lt_top⟩
  have hball_le : ∀ j : ℕ, μ (closedBall (0 : ℂ) j) ≤ M := fun j ↦ by
    obtain ⟨g, hg1, hg2, -, hg4⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      (isCompact_closedBall (0 : ℂ) j) isOpen_ball
      (closedBall_subset_ball (by linarith : (j : ℝ) < (j : ℝ) + 1))
    let φ : C_c(ℂ, ℝ) := ⟨g, hasCompactSupport_def.mpr hg2⟩
    have hind_int : Integrable ((closedBall (0 : ℂ) j).indicator (1 : ℂ → ℝ)) μ :=
      (integrableOn_const (isCompact_closedBall (0 : ℂ) j).measure_lt_top.ne).integrable_indicator
        measurableSet_closedBall
    have hK_le_int : μ.real (closedBall (0 : ℂ) j) ≤ ∫ z, φ z ∂μ := by
      rw [← integral_indicator_one measurableSet_closedBall]
      refine integral_mono hind_int φ.integrable fun z ↦ ?_
      by_cases hz : z ∈ closedBall (0 : ℂ) j
      · rw [Set.indicator_of_mem hz, Pi.one_apply]
        exact (hg1 hz).ge
      · rw [Set.indicator_of_notMem hz]
        exact (hg4 z).1
    have hint_le : ∫ z, φ z ∂μ ≤ M.toReal := by
      refine le_of_tendsto' (hv_int φ) fun n ↦ ?_
      have := hfin n
      calc ∫ z, φ z ∂(ν n)
          ≤ ∫ _z, (1 : ℝ) ∂(ν n) :=
            integral_mono φ.integrable (integrable_const 1) fun z ↦ (hg4 z).2
        _ = (ν n).real Set.univ := by simp
        _ ≤ M.toReal := ENNReal.toReal_mono hM (hν n)
    have hreal : μ.real (closedBall (0 : ℂ) j) ≤ M.toReal := hK_le_int.trans hint_le
    calc μ (closedBall (0 : ℂ) j)
        = ENNReal.ofReal (μ.real (closedBall (0 : ℂ) j)) :=
          (ENNReal.ofReal_toReal (isCompact_closedBall (0 : ℂ) j).measure_lt_top.ne).symm
      _ ≤ ENNReal.ofReal M.toReal := ENNReal.ofReal_le_ofReal hreal
      _ = M := ENNReal.ofReal_toReal hM
  have hlim : Tendsto (fun j : ℕ ↦ μ (closedBall (0 : ℂ) j)) atTop
      (𝓝 (μ (⋃ j : ℕ, closedBall (0 : ℂ) j))) :=
    tendsto_measure_iUnion_atTop fun _ _ hij ↦ closedBall_subset_closedBall (Nat.cast_le.mpr hij)
  have hunion : (⋃ j : ℕ, closedBall (0 : ℂ) j) = Set.univ := by
    ext z
    simp only [mem_iUnion, mem_closedBall_zero_iff, mem_univ, iff_true]
    exact exists_nat_ge ‖z‖
  rw [hunion] at hlim
  exact le_of_tendsto' hlim hball_le

/-- A vague limit of uniformly mass-bounded Borel measures is finite. -/
theorem isFiniteMeasure_of_tendstoVaguely {ν : ℕ → Measure ℂ} {μ : Measure ℂ}
    {M : ℝ≥0∞} (hM : M ≠ ⊤) (hν : ∀ n, ν n Set.univ ≤ M)
    (hv : MeasureTheory.TendstoVaguely ν Filter.atTop μ) : IsFiniteMeasure μ :=
  ⟨lt_of_le_of_lt (measure_univ_le_of_tendstoVaguely hM hν hv) hM.lt_top⟩

/-- If finite measures `ν n` converge vaguely to a measure `μ` supported in a closed set `V`,
then `(ν n).real K → 0` for every compact set `K` disjoint from `V`. -/
theorem tendsto_measureReal_compact_eq_zero_of_tendstoVaguely {ν : ℕ → Measure ℂ}
    {μ : Measure ℂ} (hfin : ∀ n, IsFiniteMeasure (ν n))
    (hv : MeasureTheory.TendstoVaguely ν Filter.atTop μ) {V K : Set ℂ} (hV : IsClosed V)
    (hsupp : μ.support ⊆ V) (hK : IsCompact K) (hKV : Disjoint K V) :
    Tendsto (fun n ↦ (ν n).real K) atTop (nhds 0) := by
  obtain ⟨-, -, hv_int⟩ := MeasureTheory.tendstoVaguely_iff.mp hv
  obtain ⟨g, hg1, hg2, hg3, hg4⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    hK hV.isOpen_compl hKV.subset_compl_right
  let φ : C_c(ℂ, ℝ) := ⟨g, hasCompactSupport_def.mpr hg2⟩
  have hμ_zero : ∫ z, φ z ∂μ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [μ.support_mem_ae] with z hz
    exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hg3 hmem (hsupp hz)
  have hlim : Tendsto (fun n ↦ ∫ z, φ z ∂(ν n)) atTop (nhds 0) := hμ_zero ▸ hv_int φ
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hlim
  have := hfin n
  rw [← integral_indicator_one hK.measurableSet]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator hK.measurableSet) φ.integrable
    fun z ↦ ?_
  by_cases hz : z ∈ K
  · rw [Set.indicator_of_mem hz, Pi.one_apply]
    exact (hg1 hz).ge
  · rw [Set.indicator_of_notMem hz]
    exact (hg4 z).1

/-- If finite measures `ν n` converge vaguely to a measure `μ` supported in a closed set `V`,
then both `(ν n).real K → 0` and `ν n K → 0` for every compact set `K` disjoint from `V`. -/
theorem tendsto_measure_compact_eq_zero_of_tendstoVaguely {ν : ℕ → Measure ℂ}
    {μ : Measure ℂ} (hfin : ∀ n, IsFiniteMeasure (ν n))
    (hv : MeasureTheory.TendstoVaguely ν Filter.atTop μ) {V K : Set ℂ} (hV : IsClosed V)
    (hsupp : μ.support ⊆ V) (hK : IsCompact K) (hKV : Disjoint K V) :
    Tendsto (fun n ↦ (ν n).real K) atTop (nhds 0) ∧
      Tendsto (fun n ↦ ν n K) atTop (nhds 0) := by
  have hreal := tendsto_measureReal_compact_eq_zero_of_tendstoVaguely hfin hv hV hsupp hK hKV
  refine ⟨hreal, ?_⟩
  have hconv : Tendsto (fun n ↦ ENNReal.ofReal ((ν n).real K)) atTop (nhds (ENNReal.ofReal 0)) :=
    (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  rw [ENNReal.ofReal_zero] at hconv
  refine hconv.congr fun n ↦ ?_
  have := hfin n
  exact ENNReal.ofReal_toReal (measure_ne_top (ν n) K)

/-- Smooth test-function density criterion for vague convergence: for uniformly mass-bounded Borel
measures `ν n` and `μ`, convergence of integrals against all smooth compactly supported test
functions `φ : 𝓓((⊤ : Opens ℂ), ℝ)` implies `MeasureTheory.TendstoVaguely ν Filter.atTop μ`. -/
theorem tendstoVaguely_of_tendsto_testFunction {ν : ℕ → Measure ℂ} {μ : Measure ℂ}
    {M : ℝ≥0∞} (hM : M ≠ ⊤) (hν : ∀ n, ν n Set.univ ≤ M)
    (hμ : μ Set.univ ≤ M)
    (hφ : ∀ φ : 𝓓((⊤ : Opens ℂ), ℝ),
      Tendsto (fun n ↦ ∫ z, φ z ∂(ν n)) atTop (nhds (∫ z, φ z ∂μ))) :
    MeasureTheory.TendstoVaguely ν Filter.atTop μ := by
  have : IsFiniteMeasure μ := ⟨lt_of_le_of_lt hμ hM.lt_top⟩
  refine MeasureTheory.tendstoVaguely_iff.mpr
    ⟨inferInstance, Eventually.of_forall fun n ↦ ?_, fun f ↦ ?_⟩
  · have : IsFiniteMeasure (ν n) := ⟨lt_of_le_of_lt (hν n) hM.lt_top⟩
    infer_instance
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (3 * (M.toReal + 1))
  have hden_pos : 0 < 3 * (M.toReal + 1) := by positivity
  have hδ_pos : 0 < δ := div_pos hε hden_pos
  obtain ⟨φ, -, hdist⟩ := f.continuous.exists_testFunction_dist_le (Ω := (⊤ : Opens ℂ))
    f.hasCompactSupport subset_rfl zero_lt_one (subset_univ _) hδ_pos
  have hφ_cc : HasCompactSupport (φ : ℂ → ℝ) := φ.hasCompactSupport
  have hφ_cont : Continuous (φ : ℂ → ℝ) := φ.contDiff.continuous
  have herr : ∀ ρ : Measure ℂ, ρ Set.univ ≤ M →
      |(∫ z, f z ∂ρ) - (∫ z, φ z ∂ρ)| ≤ ε / 3 := fun ρ hρ ↦ by
    have : IsFiniteMeasure ρ := ⟨lt_of_le_of_lt hρ hM.lt_top⟩
    rw [← integral_sub f.integrable (hφ_cont.integrable_of_hasCompactSupport hφ_cc)]
    calc |∫ z, (f z - φ z) ∂ρ|
        = ‖∫ z, (f z - φ z) ∂ρ‖ := (Real.norm_eq_abs _).symm
      _ ≤ δ * ρ.real Set.univ := by
          refine norm_integral_le_of_norm_le_const (ae_of_all ρ fun z ↦ ?_)
          rw [Real.norm_eq_abs, abs_sub_comm]
          simpa [Real.dist_eq] using hdist z
      _ ≤ (M.toReal + 1) * δ := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right
            ((ENNReal.toReal_mono hM hρ).trans (le_add_of_nonneg_right zero_le_one)) hδ_pos.le
      _ = ε / 3 := by dsimp [δ]; field_simp
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hφ φ) (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 := herr (ν n) (hν n)
  have h2 := herr μ hμ
  have h3 : |(∫ z, φ z ∂(ν n)) - (∫ z, φ z ∂μ)| < ε / 3 := by
    simpa [Real.dist_eq] using hN n hn
  have htri : (∫ z, f z ∂(ν n)) - (∫ z, f z ∂μ) =
      ((∫ z, f z ∂(ν n)) - (∫ z, φ z ∂(ν n))) +
        (((∫ z, φ z ∂(ν n)) - (∫ z, φ z ∂μ)) - ((∫ z, f z ∂μ) - (∫ z, φ z ∂μ))) := by ring
  calc |(∫ z, f z ∂(ν n)) - (∫ z, f z ∂μ)|
      ≤ |(∫ z, f z ∂(ν n)) - (∫ z, φ z ∂(ν n))| +
          |((∫ z, φ z ∂(ν n)) - (∫ z, φ z ∂μ)) - ((∫ z, f z ∂μ) - (∫ z, φ z ∂μ))| := by
        rw [htri]; exact abs_add_le _ _
    _ ≤ |(∫ z, f z ∂(ν n)) - (∫ z, φ z ∂(ν n))| +
          (|(∫ z, φ z ∂(ν n)) - (∫ z, φ z ∂μ)| + |(∫ z, f z ∂μ) - (∫ z, φ z ∂μ)|) := by
        gcongr; exact abs_sub _ _
    _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
    _ = ε := by ring

/-! ### 3. Logarithmic potentials and distributional Laplacians -/

/-- Extended-real subharmonic logarithmic potential `∫ log ‖z - w‖ dμ(w) ∈ [-∞, ∞]` of a Borel
measure `μ` on `ℂ`, defined as the negation of the canonical superharmonic extended potential
`MeasureTheory.extLogPotentialℂ`. -/
noncomputable def erealLogPotential (μ : MeasureTheory.Measure ℂ) (z : ℂ) : EReal :=
  -MeasureTheory.extLogPotentialℂ μ z

/-- Real-valued logarithmic potential `∫ Real.log ‖z - w‖ dμ(w)` representing the `L¹_loc(ℂ)`
equivalence class of `erealLogPotential μ`. -/
noncomputable def logPotential (μ : MeasureTheory.Measure ℂ) (z : ℂ) : ℝ :=
  ∫ w, Real.log ‖z - w‖ ∂μ

/-- Explicit unfolding of `erealLogPotential`. -/
theorem erealLogPotential_def (μ : Measure ℂ) (z : ℂ) :
    erealLogPotential μ z = -MeasureTheory.extLogPotentialℂ μ z := by
  rfl

/-- Explicit unfolding of `logPotential`. -/
theorem logPotential_def (μ : Measure ℂ) (z : ℂ) :
    logPotential μ z = ∫ w, Real.log ‖z - w‖ ∂μ := by
  rfl

/-- For any compactly supported finite Borel measure `μ` on `ℂ`, the extended-real logarithmic
potential never takes the value `+∞` (`⊤`). -/
theorem erealLogPotential_lt_top {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hsupp : ∃ R, μ (closedBall 0 R)ᶜ = 0) (z : ℂ) :
    erealLogPotential μ z < ⊤ := by
  obtain ⟨R, hR⟩ := hsupp
  have hbot : ⊥ < MeasureTheory.extLogPotentialℂ μ z :=
    MeasureTheory.bot_lt_extLogPotentialℂ_of_compact (isCompact_closedBall 0 R) hR z
  rw [erealLogPotential_def, ← EReal.neg_bot]
  exact EReal.neg_lt_neg_iff.mpr hbot

private lemma erealLogPotential_eq_coe_logPotential_of_integrable {μ : Measure ℂ}
    [IsFiniteMeasure μ] (hsupp : ∃ R, μ (closedBall 0 R)ᶜ = 0) {z : ℂ} (hzero : μ {z} = 0)
    (hint : Integrable (fun w ↦ Real.log ‖z - w‖) μ) :
    erealLogPotential μ z = (logPotential μ z : EReal) := by
  obtain ⟨R, hR⟩ := hsupp
  have heq := MeasureTheory.extLogPotentialℂ_eq_bochner_of_integrable
    (isCompact_closedBall 0 R) hR hzero hint.neg
  have hboch : MeasureTheory.bochnerComplexLogPotential μ z = -logPotential μ z := by
    rw [MeasureTheory.bochnerComplexLogPotential_def, integral_neg, logPotential_def]
  rw [erealLogPotential_def, heq, hboch, EReal.coe_neg, neg_neg]

/-- Product integrability of `(z, w) ↦ Real.log ‖z - w‖` on `K × ℂ` for compact `K` and any finite
measure `μ` with bounded support. -/
theorem integrable_log_norm_sub_prod {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hsupp : ∃ R, μ (closedBall 0 R)ᶜ = 0) {K : Set ℂ} (hK : IsCompact K) :
    Integrable (fun p : ℂ × ℂ ↦ Real.log ‖p.1 - p.2‖) ((volume.restrict K).prod μ) := by
  obtain ⟨R, hR⟩ := hsupp
  obtain ⟨rK, hrK⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let B_big : Set ℂ := closedBall (0 : ℂ) (max rK 0 + max R 0 + 1)
  have hint_big : IntegrableOn (fun ζ : ℂ ↦ Real.log ‖ζ‖) B_big volume :=
    TauCeti.locallyIntegrable_log_norm.integrableOn_isCompact (isCompact_closedBall _ _)
  let C : ℝ≥0∞ := ∫⁻ ζ in B_big, ‖Real.log ‖ζ‖‖ₑ
  have hC_lt : C < ⊤ := hint_big.2
  have hm : Measurable (fun p : ℂ × ℂ ↦ Real.log ‖p.1 - p.2‖) := by fun_prop
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hm.eNorm.aemeasurable]
  have hae_R : ∀ᵐ w ∂μ, w ∈ closedBall (0 : ℂ) R := by
    rw [ae_iff]; exact hR
  have hslice : ∀ᵐ w ∂μ, (∫⁻ z in K, ‖Real.log ‖z - w‖‖ₑ) ≤ C := by
    filter_upwards [hae_R] with w hw
    have hsub : K ⊆ (fun z ↦ z - w) ⁻¹' B_big := by
      intro z hzK
      rw [mem_preimage, mem_closedBall_zero_iff]
      have hz_norm : ‖z‖ ≤ max rK 0 :=
        (mem_closedBall_zero_iff.mp (hrK hzK)).trans (le_max_left _ _)
      have hw_norm : ‖w‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp hw).trans (le_max_left _ _)
      linarith [norm_sub_le z w]
    calc ∫⁻ z in K, ‖Real.log ‖z - w‖‖ₑ
        ≤ ∫⁻ z in (fun z ↦ z - w) ⁻¹' B_big, ‖Real.log ‖z - w‖‖ₑ :=
          lintegral_mono_set hsub
      _ = ∫⁻ ζ in B_big, ‖Real.log ‖ζ‖‖ₑ := by
          have hemb := (Homeomorph.subRight w).measurableEmbedding
          have hmp : MeasurePreserving (fun z : ℂ ↦ z - w) volume volume :=
            measurePreserving_sub_right volume w
          rw [← hmp.setLIntegral_comp_preimage_emb hemb _ B_big]
  calc ∫⁻ w, (∫⁻ z, ‖Real.log ‖z - w‖‖ₑ ∂volume.restrict K) ∂μ
      ≤ ∫⁻ _w, C ∂μ := lintegral_mono_ae hslice
    _ = C * μ Set.univ := lintegral_const C
    _ < ⊤ := ENNReal.mul_lt_top hC_lt (measure_lt_top μ Set.univ)

/-- Outside `μ.support`, a compactly supported finite Borel measure `μ` has finite extended-real
logarithmic potential equal to `(logPotential μ z : EReal)`. -/
theorem erealLogPotential_eq_coe_logPotential_of_notMem_support {μ : Measure ℂ}
    [IsFiniteMeasure μ] (hsupp : ∃ R, μ (closedBall 0 R)ᶜ = 0) {z : ℂ}
    (hz : z ∉ μ.support) :
    erealLogPotential μ z = (logPotential μ z : EReal) := by
  obtain ⟨R, hR⟩ := hsupp
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp μ.isOpen_compl_support z hz
  have hμ_ball : μ (ball z δ) = 0 :=
    measure_mono_null hball μ.measure_compl_support
  have hμ_singleton : μ {z} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr (mem_ball_self hδ_pos)) hμ_ball
  let M : ℝ := max |Real.log δ| |Real.log (‖z‖ + max R 0 + 1)|
  have hm_log : Measurable (fun w : ℂ ↦ Real.log ‖z - w‖) :=
    Real.measurable_log.comp (continuous_const.sub continuous_id).norm.measurable
  have hint : Integrable (fun w ↦ Real.log ‖z - w‖) μ := by
    refine Integrable.of_bound hm_log.aestronglyMeasurable M ?_
    have hae_R : ∀ᵐ w ∂μ, w ∈ closedBall (0 : ℂ) R := by rw [ae_iff]; exact hR
    have hae_ball : ∀ᵐ w ∂μ, w ∉ ball z δ := compl_mem_ae_iff.mpr hμ_ball
    filter_upwards [hae_R, hae_ball] with w hwR hw_not_ball
    have hlow : δ ≤ ‖z - w‖ := by
      rw [mem_ball, dist_eq_norm'] at hw_not_ball
      exact not_lt.mp hw_not_ball
    have hhigh : ‖z - w‖ ≤ ‖z‖ + max R 0 + 1 := by
      have hw_norm : ‖w‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp hwR).trans (le_max_left _ _)
      linarith [norm_sub_le z w]
    rw [Real.norm_eq_abs, abs_le]
    have hlog_low : Real.log δ ≤ Real.log ‖z - w‖ := Real.log_le_log hδ_pos hlow
    have hlog_high : Real.log ‖z - w‖ ≤ Real.log (‖z‖ + max R 0 + 1) :=
      Real.log_le_log (hδ_pos.trans_le hlow) hhigh
    constructor
    · linarith [neg_abs_le (Real.log δ), le_max_left |Real.log δ| |Real.log (‖z‖ + max R 0 + 1)|]
    · linarith [le_abs_self (Real.log (‖z‖ + max R 0 + 1)),
        le_max_right |Real.log δ| |Real.log (‖z‖ + max R 0 + 1)|]
  exact erealLogPotential_eq_coe_logPotential_of_integrable ⟨R, hR⟩ hμ_singleton hint

/-- Outside `μ.support`, `erealLogPotential μ z ≠ ⊥` and equals `(logPotential μ z : EReal)` for
any finite Borel measure `μ` with bounded support. -/
theorem erealLogPotential_ne_bot_of_notMem_support {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hsupp : ∃ R, μ (closedBall 0 R)ᶜ = 0) {z : ℂ} (hz : z ∉ μ.support) :
    erealLogPotential μ z ≠ ⊥ ∧ erealLogPotential μ z = (logPotential μ z : EReal) := by
  have heq := erealLogPotential_eq_coe_logPotential_of_notMem_support hsupp hz
  exact ⟨heq ▸ EReal.coe_ne_bot _, heq⟩

/-- For any compactly supported finite Borel measure `μ` on `ℂ`, Lebesgue-almost every `z : ℂ` is
an atom-free point of `μ` where `w ↦ log ‖z - w‖` is `μ`-integrable. -/
theorem ae_volume_singleton_eq_zero_and_integrable_log {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hsupp : ∃ R, μ (closedBall 0 R)ᶜ = 0) :
    ∀ᵐ z ∂volume, μ {z} = 0 ∧ Integrable (fun w ↦ Real.log ‖z - w‖) μ := by
  have hdiag : (volume.prod μ) {p : ℂ × ℂ | p.1 = p.2} = 0 := by
    have hm : MeasurableSet {p : ℂ × ℂ | p.1 = p.2} := isClosed_diagonal.measurableSet
    rw [Measure.prod_apply_symm hm]
    simp
  have hae_zero : ∀ᵐ z ∂volume, μ {z} = 0 := by
    have hprod := (Measure.prod_apply isClosed_diagonal.measurableSet).symm.trans hdiag
    rw [lintegral_eq_zero_iff (measurable_measure_prodMk_left isClosed_diagonal.measurableSet)]
      at hprod
    filter_upwards [hprod] with z hz
    have hpre : Prod.mk z ⁻¹' {p : ℂ × ℂ | p.1 = p.2} = {z} := by
      ext w; simp [eq_comm]
    rw [← hpre]
    exact hz
  have hae_int_balls : ∀ n : ℕ, ∀ᵐ z ∂volume, z ∈ closedBall (0 : ℂ) n →
      Integrable (fun w ↦ Real.log ‖z - w‖) μ := fun n ↦ by
    have hprod :=
      (integrable_log_norm_sub_prod hsupp (isCompact_closedBall (0 : ℂ) n)).prod_right_ae
    rwa [ae_restrict_iff' measurableSet_closedBall] at hprod
  filter_upwards [hae_zero, ae_all_iff.mpr hae_int_balls] with z hz0 hz_int
  obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
  exact ⟨hz0, hz_int n (mem_closedBall_zero_iff.mpr hn)⟩

/-- For any finite Borel measure `μ` with bounded support, `erealLogPotential μ` agrees with
`(logPotential μ · : EReal)` Lebesgue almost everywhere on `ℂ`. -/
theorem erealLogPotential_ae_eq_coe_logPotential {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hsupp : ∃ R, μ (closedBall 0 R)ᶜ = 0) :
    erealLogPotential μ =ᵐ[volume] fun z ↦ (logPotential μ z : EReal) := by
  filter_upwards [ae_volume_singleton_eq_zero_and_integrable_log hsupp] with z ⟨hz0, hint⟩
  exact erealLogPotential_eq_coe_logPotential_of_integrable hsupp hz0 hint

/-- For any finite Borel measure `μ` with bounded support, `logPotential μ` is locally integrable on
`ℂ` with respect to planar Lebesgue measure. -/
theorem locallyIntegrable_logPotential {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hsupp : ∃ R, μ (closedBall 0 R)ᶜ = 0) :
    LocallyIntegrable (logPotential μ) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  exact (integrable_log_norm_sub_prod hsupp hK).integral_prod_left

/-- Distributional Laplacian identity `(2π)⁻¹ ∫ (logPotential μ z - c) Δφ(z) dz = ∫ φ dμ` for any
finite Borel measure `μ` with bounded support, smooth compactly supported test function `φ`, and
constant shift `c : ℝ`. -/
theorem integral_logPotential_sub_const_mul_laplacian {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hsupp : ∃ R, μ (closedBall 0 R)ᶜ = 0) (φ : 𝓓((⊤ : Opens ℂ), ℝ)) (c : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ z, (logPotential μ z - c) * Δ (φ : ℂ → ℝ) z = ∫ w, φ w ∂μ := by
  have hφ2 : ContDiff ℝ 2 (φ : ℂ → ℝ) := φ.contDiff.of_le (by simp)
  have hφc : HasCompactSupport (φ : ℂ → ℝ) := φ.hasCompactSupport
  have hΔc : HasCompactSupport (Δ (φ : ℂ → ℝ)) := hφc.laplacian
  have hΔ_cont : Continuous (Δ (φ : ℂ → ℝ)) := hφ2.continuous_laplacian
  let K : Set ℂ := tsupport (φ : ℂ → ℝ)
  have hK : IsCompact K := hφc
  have hΔ_zero_off : ∀ z ∉ K, Δ (φ : ℂ → ℝ) z = 0 := fun z hz ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hz (TauCeti.tsupport_laplacian_subset _ h)
  obtain ⟨B, hB⟩ := hΔ_cont.bounded_above_of_compact_support hΔc
  have hprod_K : Integrable (fun p : ℂ × ℂ ↦ Real.log ‖p.1 - p.2‖ * Δ (φ : ℂ → ℝ) p.1)
      ((volume.restrict K).prod μ) :=
    (integrable_log_norm_sub_prod hsupp hK).mul_bdd
      (hΔ_cont.comp continuous_fst).aestronglyMeasurable (ae_of_all _ fun p ↦ hB p.1)
  have hprod_all : Integrable (fun p : ℂ × ℂ ↦ Real.log ‖p.1 - p.2‖ * Δ (φ : ℂ → ℝ) p.1)
      (volume.prod μ) := by
    have hm : Measurable (fun p : ℂ × ℂ ↦ Real.log ‖p.1 - p.2‖ * Δ (φ : ℂ → ℝ) p.1) := by
      fun_prop
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun p : ℂ × ℂ ↦ ‖Real.log ‖p.1 - p.2‖ * Δ (φ : ℂ → ℝ) p.1‖ₑ) =
        (K ×ˢ (Set.univ : Set ℂ)).indicator
          (fun p ↦ ‖Real.log ‖p.1 - p.2‖ * Δ (φ : ℂ → ℝ) p.1‖ₑ) := by
      ext p
      by_cases hp : p.1 ∈ K
      · have hp_mem : p ∈ K ×ˢ (Set.univ : Set ℂ) := ⟨hp, mem_univ p.2⟩
        rw [Set.indicator_of_mem hp_mem]
      · have hp' : p ∉ K ×ˢ (Set.univ : Set ℂ) := fun h ↦ hp h.1
        rw [Set.indicator_of_notMem hp', hΔ_zero_off p.1 hp, mul_zero, eNorm_zero]
    rw [heq, lintegral_indicator (hK.isClosed.measurableSet.prod MeasurableSet.univ),
      ← Measure.prod_restrict, Measure.restrict_univ]
    exact hprod_K.2
  have hint_pot : Integrable (fun z ↦ logPotential μ z * Δ (φ : ℂ → ℝ) z) volume :=
    (locallyIntegrable_logPotential hsupp).integrable_smul_right_of_hasCompactSupport hΔ_cont hΔc
  have hint_const : Integrable (fun z ↦ c * Δ (φ : ℂ → ℝ) z) volume :=
    (hΔ_cont.integrable_of_hasCompactSupport hΔc).const_mul c
  have hconst_zero : ∫ z, c * Δ (φ : ℂ → ℝ) z = 0 := by
    rw [integral_const_mul, TauCeti.integral_laplacian_eq_zero_of_hasCompactSupport hφ2 hφc,
      mul_zero]
  have hswap : ∫ z, logPotential μ z * Δ (φ : ℂ → ℝ) z =
      ∫ w, (∫ z, Real.log ‖z - w‖ * Δ (φ : ℂ → ℝ) z) ∂μ := by
    have hlhs : (fun z ↦ logPotential μ z * Δ (φ : ℂ → ℝ) z) =
        fun z ↦ ∫ w, Real.log ‖z - w‖ * Δ (φ : ℂ → ℝ) z ∂μ := by
      ext z
      rw [logPotential, ← integral_mul_const]
    rw [hlhs]
    exact integral_integral_swap hprod_all
  have hinner : ∀ w : ℂ, ∫ z, Real.log ‖z - w‖ * Δ (φ : ℂ → ℝ) z = (2 * Real.pi) * φ w := by
    intro w
    have hfund := TauCeti.integral_laplacian_mul_planarNewtonianKernel_sub hφ2 hφc w
    have heq : (fun z ↦ Real.log ‖z - w‖ * Δ (φ : ℂ → ℝ) z) =
        fun z ↦ -(2 * Real.pi) * (Δ (φ : ℂ → ℝ) z * TauCeti.planarNewtonianKernel (z - w)) := by
      ext z
      rw [TauCeti.planarNewtonianKernel_def]
      field_simp [Real.pi_ne_zero]
    rw [heq, integral_const_mul, hfund]
    ring
  simp_rw [sub_mul]
  rw [integral_sub hint_pot hint_const, hconst_zero, sub_zero, hswap]
  simp_rw [hinner]
  rw [integral_const_mul, inv_mul_cancel_left₀ Real.two_pi_pos.ne']

/-- Unshifted specialization `(2π)⁻¹ ∫ logPotential μ z * Δφ(z) dz = ∫ φ dμ`. -/
theorem integral_logPotential_mul_laplacian {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hsupp : ∃ R, μ (closedBall 0 R)ᶜ = 0) (φ : 𝓓((⊤ : Opens ℂ), ℝ)) :
    (2 * Real.pi)⁻¹ * ∫ z, logPotential μ z * Δ (φ : ℂ → ℝ) z = ∫ w, φ w ∂μ := by
  simpa using integral_logPotential_sub_const_mul_laplacian hsupp φ 0

private lemma multiset_sum_log_eq_log_prod {m : Multiset ℝ} (hpos : ∀ x ∈ m, 0 < x) :
    (m.map Real.log).sum = Real.log m.prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    have ha : 0 < a := hpos a (Multiset.mem_cons_self a t)
    have ht : ∀ x ∈ t, 0 < x := fun x hx ↦ hpos x (Multiset.mem_cons_of_mem hx)
    have ht_prod : 0 < t.prod := Multiset.prod_pos ht
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, ih ht,
      Real.log_mul ha.ne' ht_prod.ne']

private lemma norm_eval_eq_norm_leadingCoeff_mul_prod_roots {Q : Polynomial ℂ} (z : ℂ) :
    ‖Q.eval z‖ = ‖Q.leadingCoeff‖ * (Q.roots.map (fun w ↦ ‖z - w‖)).prod := by
  have heval := (IsAlgClosed.splits Q).eval_eq_prod_roots z
  rw [heval, norm_mul, Multiset.norm_prod, Multiset.map_map]
  rfl

/-- Outside the zeros of a nonconstant polynomial `Q`, the real logarithmic potential of
`Q.zeroCountingMeasure` equals `k⁻¹ log ‖Q(z)‖ - k⁻¹ log ‖LC(Q)‖` where `k = Q.natDegree`. -/
theorem logPotential_zeroCountingMeasure_of_eval_ne_zero {Q : Polynomial ℂ}
    (hQ : 1 ≤ Q.natDegree) {z : ℂ} (hz : Q.eval z ≠ 0) :
    logPotential Q.zeroCountingMeasure z =
      (Q.natDegree : ℝ)⁻¹ * Real.log ‖Q.eval z‖ -
        (Q.natDegree : ℝ)⁻¹ * Real.log ‖Q.leadingCoeff‖ := by
  have hQ_ne : Q ≠ 0 := by rintro rfl; simp at hQ
  have hlc_pos : 0 < ‖Q.leadingCoeff‖ :=
    norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne)
  have hroots_pos : ∀ x ∈ Q.roots.map (fun w ↦ ‖z - w‖), 0 < x := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx
    refine norm_pos_iff.mpr (sub_ne_zero.mpr fun hzw ↦ hz ?_)
    rw [hzw]
    exact Polynomial.isRoot_of_mem_roots hw
  have hprod_pos : 0 < (Q.roots.map (fun w ↦ ‖z - w‖)).prod := Multiset.prod_pos hroots_pos
  rw [logPotential, Polynomial.integral_zeroCountingMeasure, div_eq_inv_mul]
  have hmap : Q.roots.map (fun w ↦ Real.log ‖z - w‖) =
      (Q.roots.map (fun w ↦ ‖z - w‖)).map Real.log :=
    (Multiset.map_map Real.log (fun w ↦ ‖z - w‖) Q.roots).symm
  rw [hmap, multiset_sum_log_eq_log_prod hroots_pos]
  have hnorm := norm_eval_eq_norm_leadingCoeff_mul_prod_roots (Q := Q) z
  have hlog : Real.log ‖Q.eval z‖ =
      Real.log ‖Q.leadingCoeff‖ + Real.log (Q.roots.map (fun w ↦ ‖z - w‖)).prod := by
    rw [hnorm, Real.log_mul hlc_pos.ne' hprod_pos.ne']
  rw [hlog]
  ring

/-- Lebesgue almost-everywhere formula for `logPotential Q.zeroCountingMeasure`. -/
theorem logPotential_zeroCountingMeasure_ae_eq {Q : Polynomial ℂ} (hQ : 1 ≤ Q.natDegree) :
    logPotential Q.zeroCountingMeasure =ᵐ[volume] fun z ↦
      (Q.natDegree : ℝ)⁻¹ * Real.log ‖Q.eval z‖ -
        (Q.natDegree : ℝ)⁻¹ * Real.log ‖Q.leadingCoeff‖ := by
  have hQ_ne : Q ≠ 0 := by rintro rfl; simp at hQ
  have hfin : {z : ℂ | Q.eval z = 0}.Finite := by
    refine Q.roots.toFinset.finite_toSet.subset fun z hz ↦ ?_
    simpa [Polynomial.mem_roots hQ_ne] using hz
  have hae : ∀ᵐ z ∂volume, Q.eval z ≠ 0 := by
    rw [ae_iff]
    simpa [ne_eq, not_not] using Set.Finite.measure_zero hfin volume
  filter_upwards [hae] with z hz
  exact logPotential_zeroCountingMeasure_of_eval_ne_zero hQ hz

/-- Exact `[-\infty, \infty)` identity for `erealLogPotential Q.zeroCountingMeasure` at **all**
points `z : ℂ` (including zeros of `Q`, where both sides equal `⊥`). -/
theorem erealLogPotential_zeroCountingMeasure {Q : Polynomial ℂ} (hQ : 1 ≤ Q.natDegree) (z : ℂ) :
    erealLogPotential Q.zeroCountingMeasure z =
      (((Q.natDegree : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ‖Q.eval z‖) -
        (((Q.natDegree : ℝ)⁻¹ * Real.log ‖Q.leadingCoeff‖ : ℝ) : EReal) := by
  classical
  have hQ_ne : Q ≠ 0 := by rintro rfl; simp at hQ
  have := isFiniteMeasure_zeroCountingMeasure Q
  obtain ⟨R, -, hR⟩ := exists_closedBall_compl_zeroCountingMeasure_eq_zero Q
  by_cases hz : Q.eval z = 0
  · have hz_mem : z ∈ Q.roots := (Polynomial.mem_roots hQ_ne).mpr hz
    have hμ_pos : 0 < Q.zeroCountingMeasure {z} := by
      rw [zeroCountingMeasure_apply]
      refine ENNReal.div_pos ?_ (ENNReal.natCast_ne_top Q.natDegree)
      rw [ne_eq, Nat.cast_eq_zero, Multiset.countP_eq_zero]
      push Not
      exact ⟨z, hz_mem, rfl⟩
    have htop : MeasureTheory.extLogPotentialℂ Q.zeroCountingMeasure z = ⊤ :=
      MeasureTheory.extLogPotentialℂ_eq_top_of_pos (isCompact_closedBall 0 R) hR hμ_pos
    have hk_inv_pos : 0 < (Q.natDegree : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hQ)
    rw [erealLogPotential_def, htop, EReal.neg_top, hz, norm_zero,
      ENNReal.ofReal_zero, ENNReal.log_zero, EReal.coe_mul_bot_of_pos hk_inv_pos, EReal.bot_sub]
  · have hz_not_supp : z ∉ Q.zeroCountingMeasure.support := by
      have hsupp_sub : Q.zeroCountingMeasure.support ⊆ (Q.roots.toFinset : Set ℂ) := by
        refine Measure.support_subset_of_isClosed Q.roots.toFinset.finite_toSet.isClosed ?_
        rw [mem_ae_iff, zeroCountingMeasure_apply, ENNReal.div_eq_zero_iff]
        left
        rw [Nat.cast_eq_zero, Multiset.countP_eq_zero]
        intro w hw hnot
        exact hnot (Multiset.mem_toFinset.mpr hw)
      intro hmem
      have hroot : z ∈ Q.roots := Multiset.mem_toFinset.mp (hsupp_sub hmem)
      exact hz (Polynomial.isRoot_of_mem_roots hroot)
    rw [erealLogPotential_eq_coe_logPotential_of_notMem_support ⟨R, hR⟩ hz_not_supp,
      logPotential_zeroCountingMeasure_of_eval_ne_zero hQ hz,
      ENNReal.log_ofReal_of_pos (norm_pos_iff.mpr hz), ← EReal.coe_mul, ← EReal.coe_sub]

/-- For a nonconstant complex polynomial `Q` (`1 ≤ Q.natDegree`), `erealLogPotential` of
`Q.zeroCountingMeasure` is plurisubharmonic (subharmonic) on all of `ℂ`. -/
theorem isPlurisubharmonicOn_erealLogPotential_zeroCountingMeasure {Q : Polynomial ℂ}
    (hQ : 1 ≤ Q.natDegree) :
    Complex.IsPlurisubharmonicOn (erealLogPotential Q.zeroCountingMeasure) Set.univ := by
  have hpsh_log : Complex.IsPlurisubharmonicOn
      (fun z : ℂ ↦ ENNReal.log (ENNReal.ofReal ‖Q.eval z‖)) Set.univ :=
    Complex.isPlurisubharmonicOn_log_ofReal_norm isOpen_univ
      (Q.differentiable.differentiableOn)
  have hpsh_scaled := hpsh_log.const_mul (inv_nonneg.mpr (Nat.cast_nonneg Q.natDegree))
  have hpsh_shift := hpsh_scaled.add
    (Complex.isPlurisubharmonicOn_coe_const (-((Q.natDegree : ℝ)⁻¹ * Real.log ‖Q.leadingCoeff‖))
      Set.univ)
  refine hpsh_shift.congr fun z _ ↦ ?_
  rw [Pi.add_apply, erealLogPotential_zeroCountingMeasure hQ z, EReal.coe_neg, sub_eq_add_neg]

/-! ### 4. Distributional Riesz measures and asymptotic total mass -/

/-- `IsDistributionalRieszMeasure u μ` asserts that `u` is locally integrable with respect to
planar Lebesgue measure and `μ` is a regular Borel measure on `ℂ` satisfying
`(2π)⁻¹ ∫ u(z) Δφ(z) dz = ∫ φ dμ` for every smooth compactly supported test function `φ` on `ℂ`. -/
def IsDistributionalRieszMeasure (u : ℂ → ℝ) (μ : MeasureTheory.Measure ℂ) : Prop :=
  MeasureTheory.LocallyIntegrable u MeasureTheory.volume ∧ μ.Regular ∧
    ∀ φ : 𝓓((⊤ : Opens ℂ), ℝ),
      (2 * Real.pi)⁻¹ * ∫ z, u z * Δ (φ : ℂ → ℝ) z = ∫ z, φ z ∂μ

/-- Explicit unfolding of `IsDistributionalRieszMeasure`. -/
theorem isDistributionalRieszMeasure_def (u : ℂ → ℝ) (μ : Measure ℂ) :
    IsDistributionalRieszMeasure u μ =
      (MeasureTheory.LocallyIntegrable u MeasureTheory.volume ∧ μ.Regular ∧
        ∀ φ : 𝓓((⊤ : Opens ℂ), ℝ),
          (2 * Real.pi)⁻¹ * ∫ z, u z * Δ (φ : ℂ → ℝ) z = ∫ z, φ z ∂μ) := by
  rfl

/-- Equivalence characterization of `IsDistributionalRieszMeasure`. -/
@[simp, grind =]
theorem isDistributionalRieszMeasure_iff {u : ℂ → ℝ} {μ : Measure ℂ} :
    IsDistributionalRieszMeasure u μ ↔
      MeasureTheory.LocallyIntegrable u MeasureTheory.volume ∧ μ.Regular ∧
        ∀ φ : 𝓓((⊤ : Opens ℂ), ℝ),
          (2 * Real.pi)⁻¹ * ∫ z, u z * Δ (φ : ℂ → ℝ) z = ∫ z, φ z ∂μ := by
  rfl

/-- Two distributional Riesz measures of the same function are equal. -/
theorem IsDistributionalRieszMeasure.unique {u : ℂ → ℝ} {μ₁ μ₂ : Measure ℂ}
    (h₁ : IsDistributionalRieszMeasure u μ₁)
    (h₂ : IsDistributionalRieszMeasure u μ₂) : μ₁ = μ₂ := by
  have := h₁.2.1
  have := h₂.2.1
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  by_contra hne
  let ε : ℝ := |(∫ z, f z ∂μ₁) - (∫ z, f z ∂μ₂)| / 3
  have hε_pos : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  let L : Set ℂ := Metric.cthickening 1 (tsupport (f : ℂ → ℝ))
  have hL_comp : IsCompact L := f.hasCompactSupport.isCompact.cthickening
  let M : ℝ := μ₁.real L + μ₂.real L + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨φ, hφ_supp, hφ_dist⟩ := f.continuous.exists_testFunction_dist_le (Ω := (⊤ : Opens ℂ))
    f.hasCompactSupport subset_rfl zero_lt_one (subset_univ _) (div_pos hε_pos hM_pos)
  have herr : ∀ ρ : Measure ℂ, ρ.Regular → ρ.real L ≤ M →
      |(∫ z, f z ∂ρ) - (∫ z, φ z ∂ρ)| ≤ ε := fun ρ _ hρL ↦ by
    have hf_L : tsupport (f : ℂ → ℝ) ⊆ L := Metric.self_subset_cthickening (tsupport (f : ℂ → ℝ))
    have hzero_off : ∀ z ∉ L, f z - φ z = 0 := fun z hz ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hf_L h),
        image_eq_zero_of_notMem_tsupport fun h ↦ hz (hφ_supp h), sub_zero]
    rw [← integral_sub f.integrable
      (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_off]
    have hnorm_le : ∀ z ∈ L, ‖f z - φ z‖ ≤ ε / M := fun z _ ↦ by
      rw [Real.norm_eq_abs, abs_sub_comm]
      simpa [Real.dist_eq] using hφ_dist z
    calc |∫ z in L, (f z - φ z) ∂ρ|
        = ‖∫ z in L, (f z - φ z) ∂ρ‖ := (Real.norm_eq_abs _).symm
      _ ≤ (ε / M) * ρ.real L :=
          norm_setIntegral_le_of_norm_le_const hL_comp.measure_lt_top hnorm_le
      _ ≤ (ε / M) * M := mul_le_mul_of_nonneg_left hρL (div_pos hε_pos hM_pos).le
      _ = ε := div_mul_cancel₀ ε hM_pos.ne'
  have h1 := herr μ₁ h₁.2.1 (by dsimp [M]; linarith [measureReal_nonneg (μ := μ₂) (s := L)])
  have h2 := herr μ₂ h₂.2.1 (by dsimp [M]; linarith [measureReal_nonneg (μ := μ₁) (s := L)])
  have hφ_eq : ∫ z, φ z ∂μ₁ = ∫ z, φ z ∂μ₂ := by rw [← h₁.2.2 φ, ← h₂.2.2 φ]
  have htri : |(∫ z, f z ∂μ₁) - (∫ z, f z ∂μ₂)| ≤ 2 * ε := by
    calc |(∫ z, f z ∂μ₁) - (∫ z, f z ∂μ₂)|
        = |((∫ z, f z ∂μ₁) - (∫ z, φ z ∂μ₁)) - ((∫ z, f z ∂μ₂) - (∫ z, φ z ∂μ₂))| := by
          rw [hφ_eq]; ring_nf
      _ ≤ |(∫ z, f z ∂μ₁) - (∫ z, φ z ∂μ₁)| + |(∫ z, f z ∂μ₂) - (∫ z, φ z ∂μ₂)| :=
          abs_sub _ _
      _ ≤ ε + ε := add_le_add h1 h2
      _ = 2 * ε := by ring
  have hε_pos' : 0 < |(∫ z, f z ∂μ₁) - (∫ z, f z ∂μ₂)| := abs_pos.mpr (sub_ne_zero.mpr hne)
  dsimp [ε] at htri
  linarith

/-- Nonnegativity of the distributional Laplacian `∫ u * Δφ ≥ 0` for a continuous subharmonic
function `u` on `ℂ` and a nonnegative test function `φ`, proved by smooth bump mollification and the
`C²` Levi criterion (`Δ u_ε = 4 Re(L(u_ε)(1, 1)) ≥ 0`). -/
private lemma integral_mul_laplacian_nonneg_of_plurisubharmonic {u : ℂ → ℝ}
    (hu_cont : Continuous u) (hu_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) univ)
    (φ : 𝓓((⊤ : Opens ℂ), ℝ)) (hφ_nn : ∀ z, 0 ≤ φ z) :
    0 ≤ ∫ z, u z * Δ (φ : ℂ → ℝ) z := by
  open ContinuousLinearMap (lsmul) in
  open scoped Convolution in
  have hφ2 : ContDiff ℝ 2 (φ : ℂ → ℝ) := φ.contDiff.of_le (by simp)
  have hφc : HasCompactSupport (φ : ℂ → ℝ) := φ.hasCompactSupport
  have hΔc : HasCompactSupport (Δ (φ : ℂ → ℝ)) := hφc.laplacian
  have hΔ_cont : Continuous (Δ (φ : ℂ → ℝ)) := hφ2.continuous_laplacian
  obtain ⟨R, hR⟩ := hφc.isBounded.subset_closedBall (0 : ℂ)
  let R₀ : ℝ := max R 0
  let B₂ : Set ℂ := closedBall 0 (R₀ + 2)
  have hB₂_comp : IsCompact B₂ := isCompact_closedBall 0 (R₀ + 2)
  let g : ℂ → ℝ := B₂.indicator u
  have hg_int : Integrable g volume :=
    (hu_cont.continuousOn.integrableOn_compact hB₂_comp).integrable_indicator
      measurableSet_closedBall
  let b : ℕ → ContDiffBump (0 : ℂ) := ContDiffBump.shrinking zero_lt_one
  let u_moll : ℕ → ℂ → ℝ := fun n ↦ (b n).normed volume ⋆[lsmul ℝ ℝ, volume] g
  have hmoll_nonneg : ∀ n : ℕ, 0 ≤ ∫ z, u_moll n z * Δ (φ : ℂ → ℝ) z := fun n ↦ by
    have hn_smooth : ContDiff ℝ ∞ (u_moll n) :=
      (b n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
        ((b n).contDiff_normed (n := (⊤ : ℕ∞))) hg_int.locallyIntegrable
    have hrOut_le : (b n).rOut ≤ 1 := by
      simp only [b, ContDiffBump.rOut_shrinking]
      exact div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) n])
    let U₁ : Set ℂ := ball 0 (R₀ + 1)
    have hpsh_U₁ : Complex.IsPlurisubharmonicOn (fun z ↦ (u_moll n z : EReal)) U₁ := by
      refine (Complex.isPlurisubharmonicOn_coe_iff hn_smooth.continuous.continuousOn).mpr
        fun z hzU₁ v hD ↦ ?_
      let ν_θ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
      let κ : ℂ → ℝ := (b n).normed volume
      have hκ_cont : Continuous κ := ((b n).contDiff_normed (n := (0 : ℕ∞))).continuous
      have hκ_nn : ∀ y, 0 ≤ κ y := (b n).nonneg_normed
      have hκ_zero : ∀ y ∉ closedBall (0 : ℂ) 1, κ y = 0 := fun y hy ↦ by
        have hge : (b n).rOut ≤ dist y 0 := by
          rw [mem_closedBall_zero_iff, not_le] at hy
          exact hrOut_le.trans (by simpa [dist_zero_right] using hy.le)
        dsimp only [κ]
        rw [ContDiffBump.normed_def, (b n).zero_of_le_dist hge, zero_div]
      have hshift_B₂ : ∀ ζ ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1,
          z + ζ • v - y ∈ B₂ := fun ζ hζ y hy ↦ by
        have hz_w : z + ζ • v ∈ U₁ := hD ⟨ζ, hζ, rfl⟩
        rw [mem_closedBall_zero_iff]
        have h1 : ‖z + ζ • v‖ < R₀ + 1 := mem_ball_zero_iff.mp hz_w
        have h2 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy
        linarith [norm_sub_le (z + ζ • v) y]
      obtain ⟨Mκ, hMκ⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
        hκ_cont.continuousOn
      obtain ⟨Mu, hMu⟩ := hB₂_comp.exists_bound_of_continuousOn hu_cont.continuousOn
      let F : ℂ × ℝ → ℝ := fun p ↦ κ p.1 * g (z + circleMap 0 1 p.2 • v - p.1)
      have hF_meas : AEStronglyMeasurable F (volume.prod ν_θ) := by
        have hg_meas : Measurable g := hu_cont.measurable.indicator measurableSet_closedBall
        exact ((hκ_cont.comp continuous_fst).measurable.mul
          (hg_meas.comp (by fun_prop : Continuous fun p : ℂ × ℝ ↦
            z + circleMap 0 1 p.2 • v - p.1).measurable)).aestronglyMeasurable
      have hF_int : Integrable F (volume.prod ν_θ) := by
        let S_p : Set (ℂ × ℝ) := closedBall (0 : ℂ) 1 ×ˢ Set.univ
        have hS_fin : (volume.prod ν_θ) S_p < ⊤ := by
          rw [Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Ioc]
          exact ENNReal.mul_lt_top measure_closedBall_lt_top ENNReal.ofReal_lt_top
        have hdom : Integrable (S_p.indicator fun _ ↦ max Mκ 0 * max Mu 0) (volume.prod ν_θ) :=
          (integrable_indicator_iff (measurableSet_closedBall.prod MeasurableSet.univ)).mpr
            (integrableOn_const hS_fin.ne)
        refine hdom.mono' hF_meas (ae_of_all _ fun ⟨y, θ⟩ ↦ ?_)
        by_cases hy : y ∈ closedBall (0 : ℂ) 1
        · have hy_mem : (y, θ) ∈ closedBall (0 : ℂ) 1 ×ˢ Set.univ := ⟨hy, mem_univ θ⟩
          rw [Set.indicator_of_mem hy_mem]
          dsimp only [F, g]
          have hmem_B₂ : z + circleMap 0 1 θ • v - y ∈ B₂ :=
            hshift_B₂ (circleMap 0 1 θ) (by simp) y hy
          rw [norm_mul, Set.indicator_of_mem hmem_B₂]
          exact mul_le_mul ((hMκ y hy).trans (le_max_left _ _))
            ((hMu _ hmem_B₂).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
        · have hnot : (y, θ) ∉ S_p := fun h ↦ hy h.1
          simp [Set.indicator_of_notMem hnot, F, hκ_zero y hy]
      have hpt_avg : ∀ y : ℂ, κ y * g (z - y) ≤ (2 * Real.pi)⁻¹ * ∫ θ, F (y, θ) ∂ν_θ := fun y ↦ by
        by_cases hy : y ∈ closedBall (0 : ℂ) 1
        · have havg_u := hu_psh.le_circleAverage hu_cont.continuousOn (mem_univ (z - y))
            (v := v) (subset_univ _)
          rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le,
            smul_eq_mul] at havg_u
          have heq_int : ∫ θ, u ((z - y) + circleMap 0 1 θ • v) ∂ν_θ =
              ∫ θ, g (z + circleMap 0 1 θ • v - y) ∂ν_θ := by
            refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
            have hzy : z + circleMap 0 1 θ • v - y ∈ B₂ :=
              hshift_B₂ (circleMap 0 1 θ) (by simp) y hy
            have hab : (z - y) + circleMap 0 1 θ • v = z + circleMap 0 1 θ • v - y := by abel
            dsimp only [g]
            rw [hab, Set.indicator_of_mem hzy]
          have hzy0 : z - y ∈ B₂ := by
            simpa using hshift_B₂ 0 (by simp) y hy
          dsimp only [F, g]
          rw [Set.indicator_of_mem hzy0]
          have heq_mul : (2 * Real.pi)⁻¹ * ∫ θ, u ((z - y) + circleMap 0 1 θ • v) ∂ν_θ =
              (2 * Real.pi)⁻¹ * ∫ θ, B₂.indicator u (z + circleMap 0 1 θ • v - y) ∂ν_θ :=
            congrArg ((2 * Real.pi)⁻¹ * ·) heq_int
          calc κ y * u (z - y)
              ≤ κ y *
                  ((2 * Real.pi)⁻¹ * ∫ θ, B₂.indicator u (z + circleMap 0 1 θ • v - y) ∂ν_θ) :=
                mul_le_mul_of_nonneg_left (havg_u.trans_eq heq_mul) (hκ_nn y)
            _ = (2 * Real.pi)⁻¹ *
                  (κ y * ∫ θ, B₂.indicator u (z + circleMap 0 1 θ • v - y) ∂ν_θ) := by
                ring
            _ = (2 * Real.pi)⁻¹ * ∫ θ, κ y * B₂.indicator u (z + circleMap 0 1 θ • v - y) ∂ν_θ := by
                rw [integral_const_mul]
        · simp [F, hκ_zero y hy]
      have hint_lhs : Integrable (fun y ↦ κ y * g (z - y)) volume := by
        obtain ⟨Mκ', hMκ'⟩ :=
          hκ_cont.bounded_above_of_compact_support (b n).hasCompactSupport_normed
        exact (hg_int.comp_sub_left z).bdd_mul hκ_cont.aestronglyMeasurable (ae_of_all _ hMκ')
      calc u_moll n z
          = ∫ y, κ y * g (z - y) := by simp [u_moll, κ, convolution_def]
        _ ≤ ∫ y, (2 * Real.pi)⁻¹ * ∫ θ, F (y, θ) ∂ν_θ :=
            integral_mono hint_lhs (hF_int.integral_prod_left.const_mul _) hpt_avg
        _ = (2 * Real.pi)⁻¹ * ∫ θ, (∫ y, F (y, θ)) ∂ν_θ := by
            rw [integral_const_mul, integral_integral_swap hF_int]
        _ = Real.circleAverage (fun ζ ↦ u_moll n (z + ζ • v)) 0 1 := by
            rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le,
              smul_eq_mul]
            rfl
    have hlevi_nn :=
      (Complex.isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_ball
        (hn_smooth.contDiffOn.of_le (by norm_cast : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞)))).mp hpsh_U₁
    have hΔ_nn : ∀ z ∈ closedBall (0 : ℂ) R₀, 0 ≤ Δ (u_moll n) z := fun z hz ↦ by
      have hzU₁ : z ∈ U₁ :=
        mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt (lt_add_one _))
      have hlap_levi : Δ (u_moll n) z = 4 * (TauCeti.leviForm (u_moll n) z 1 1).re := by
        rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (u_moll n)
          Complex.orthonormalBasisOneI) z, Fin.sum_univ_two, TauCeti.re_leviForm_apply]
        simp only [Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero, Matrix.cons_val_one,
          iteratedFDeriv_two_apply, smul_eq_mul, mul_one]
        ring
      rw [hlap_levi]
      exact mul_nonneg (by positivity) (hlevi_nn z hzU₁ 1)
    have hgreen := ((hn_smooth.of_le (by norm_cast : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))).contDiffOn
      (s := (⊤ : Opens ℂ))).integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) φ
    have heq_mul : (fun z ↦ u_moll n z * Δ (φ : ℂ → ℝ) z) =
        fun z ↦ Δ (φ : ℂ → ℝ) z • u_moll n z := funext fun _ ↦ mul_comm _ _
    rw [heq_mul, hgreen]
    refine integral_nonneg fun z ↦ ?_
    rw [smul_eq_mul]
    by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
    · have hzR₀ : z ∈ closedBall (0 : ℂ) R₀ :=
        closedBall_subset_closedBall (le_max_left R 0) (hR hz)
      exact mul_nonneg (hφ_nn z) (hΔ_nn z hzR₀)
    · have hφ0 : (φ : ℂ → ℝ) z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [hφ0]
  have hunif_B₀ : TendstoUniformlyOn u_moll u atTop (closedBall 0 R₀) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hu_uc : UniformContinuousOn u B₂ :=
      hB₂_comp.uniformContinuousOn_of_continuous hu_cont.continuousOn
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hu_uc (ε / 2) (half_pos hε)
    have hrOut_lim := ContDiffBump.tendsto_rOut_shrinking (c := (0 : ℂ)) zero_lt_one
    filter_upwards [hrOut_lim.eventually (gt_mem_nhds (lt_min hδ_pos zero_lt_one))] with n hn z hz
    have hn_δ : (b n).rOut < δ := hn.trans_le (min_le_left _ _)
    have hn_1 : (b n).rOut < 1 := hn.trans_le (min_le_right _ _)
    let κ : ℂ → ℝ := (b n).normed volume
    have hκ_cont : Continuous κ := ((b n).contDiff_normed (n := (0 : ℕ∞))).continuous
    have hκ_intable : Integrable κ volume :=
      hκ_cont.integrable_of_hasCompactSupport (b n).hasCompactSupport_normed
    obtain ⟨Mκ, hMκ⟩ := hκ_cont.bounded_above_of_compact_support (b n).hasCompactSupport_normed
    have hint1 : Integrable (fun y ↦ κ y * g (z - y)) volume :=
      (hg_int.comp_sub_left z).bdd_mul hκ_cont.aestronglyMeasurable (ae_of_all _ hMκ)
    have hdiff_eq : u z - u_moll n z = ∫ y, κ y * (u z - g (z - y)) := by
      have h1 : ∫ y, κ y * u z = u z := by rw [integral_mul_const, (b n).integral_normed, one_mul]
      have h2 : u_moll n z = ∫ y, κ y * g (z - y) := by simp [u_moll, κ, convolution_def]
      calc u z - u_moll n z
          = (∫ y, κ y * u z) - ∫ y, κ y * g (z - y) := by rw [h1, h2]
        _ = ∫ y, (κ y * u z - κ y * g (z - y)) := (integral_sub (hκ_intable.mul_const _) hint1).symm
        _ = ∫ y, κ y * (u z - g (z - y)) :=
            integral_congr_ae (ae_of_all _ fun y ↦ (mul_sub (κ y) (u z) (g (z - y))).symm)
    rw [Real.dist_eq, hdiff_eq]
    have hpt_le : ∀ y : ℂ, ‖κ y * (u z - g (z - y))‖ ≤ κ y * (ε / 2) := fun y ↦ by
      by_cases hy : y ∈ ball (0 : ℂ) (b n).rOut
      · have hzB₂ : z ∈ B₂ := closedBall_subset_closedBall (by linarith : R₀ ≤ R₀ + 2) hz
        have hzyB₂ : z - y ∈ B₂ := by
          rw [mem_closedBall_zero_iff]
          have h1 := mem_closedBall_zero_iff.mp hz
          have h2 : ‖y‖ < 1 := (mem_ball_zero_iff.mp hy).trans hn_1
          linarith [norm_sub_le z y]
        have hd_zy : dist z (z - y) < δ := by
          simpa [dist_eq_norm] using (mem_ball_zero_iff.mp hy).trans hn_δ
        dsimp only [κ, g]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((b n).nonneg_normed y),
          Set.indicator_of_mem hzyB₂]
        exact mul_le_mul_of_nonneg_left
          (by simpa [Real.dist_eq] using (hδ z hzB₂ (z - y) hzyB₂ hd_zy).le)
          ((b n).nonneg_normed y)
      · have hge : (b n).rOut ≤ dist y 0 := not_lt.mp (by simpa [mem_ball] using hy)
        have hκ0 : κ y = 0 := by
          dsimp only [κ]; rw [ContDiffBump.normed_def, (b n).zero_of_le_dist hge, zero_div]
        simp [hκ0]
    have hint_diff : Integrable (fun y ↦ κ y * (u z - g (z - y))) volume :=
      ((hκ_intable.mul_const (u z)).sub hint1).congr
        (ae_of_all _ fun y ↦ (mul_sub (κ y) (u z) (g (z - y))).symm)
    calc |∫ y, κ y * (u z - g (z - y))|
        = ‖∫ y, κ y * (u z - g (z - y))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y, ‖κ y * (u z - g (z - y))‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, κ y * (ε / 2) := integral_mono hint_diff.norm (hκ_intable.mul_const _) hpt_le
      _ = ε / 2 := by rw [integral_mul_const, (b n).integral_normed, one_mul]
      _ < ε := half_lt_self hε
  have hlim_int : Tendsto (fun n ↦ ∫ z, u_moll n z * Δ (φ : ℂ → ℝ) z) atTop
      (nhds (∫ z, u z * Δ (φ : ℂ → ℝ) z)) := by
    obtain ⟨BΔ, hBΔ⟩ := hΔ_cont.bounded_above_of_compact_support hΔc
    have hBΔ_nn : 0 ≤ BΔ := (norm_nonneg _).trans (hBΔ 0)
    have hsupp_R₀ : tsupport (Δ (φ : ℂ → ℝ)) ⊆ closedBall 0 R₀ :=
      (TauCeti.tsupport_laplacian_subset _).trans
        (hR.trans (closedBall_subset_closedBall (le_max_left _ _)))
    rw [Metric.tendsto_atTop]
    intro ε hε
    let V₀ : ℝ := volume.real (closedBall (0 : ℂ) R₀) + 1
    have hV₀_pos : 0 < V₀ := by positivity
    let η : ℝ := ε / ((BΔ + 1) * V₀)
    have hη_pos : 0 < η := div_pos hε (by positivity)
    obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.mp hunif_B₀ η hη_pos).exists_forall_of_atTop
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_cont : Continuous (u_moll n) :=
      ((b n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
        ((b n).contDiff_normed (n := (0 : ℕ∞))) hg_int.locallyIntegrable).continuous
    have hint_m : Integrable (fun z ↦ u_moll n z * Δ (φ : ℂ → ℝ) z) volume :=
      (hn_cont.mul hΔ_cont).integrable_of_hasCompactSupport hΔc.mul_left
    have hint_u : Integrable (fun z ↦ u z * Δ (φ : ℂ → ℝ) z) volume :=
      (hu_cont.mul hΔ_cont).integrable_of_hasCompactSupport hΔc.mul_left
    rw [Real.dist_eq, ← integral_sub hint_m hint_u]
    have hzero_off : ∀ z ∉ closedBall (0 : ℂ) R₀,
        u_moll n z * Δ (φ : ℂ → ℝ) z - u z * Δ (φ : ℂ → ℝ) z = 0 := fun z hz ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hsupp_R₀ h), mul_zero, mul_zero, sub_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_off]
    have hbd_pt : ∀ z ∈ closedBall (0 : ℂ) R₀,
        ‖u_moll n z * Δ (φ : ℂ → ℝ) z - u z * Δ (φ : ℂ → ℝ) z‖ ≤ η * (BΔ + 1) := fun z hz ↦ by
      rw [← sub_mul, norm_mul, Real.norm_eq_abs (u_moll n z - u z), abs_sub_comm]
      have h1 : |u z - u_moll n z| ≤ η := (by simpa [Real.dist_eq] using hN n hn z hz : _ < _).le
      have h2 : ‖Δ (φ : ℂ → ℝ) z‖ ≤ BΔ + 1 := (hBΔ z).trans (le_add_of_nonneg_right zero_le_one)
      exact mul_le_mul h1 h2 (norm_nonneg _) hη_pos.le
    calc |∫ z in closedBall 0 R₀, (u_moll n z * Δ (φ : ℂ → ℝ) z - u z * Δ (φ : ℂ → ℝ) z)|
        ≤ (η * (BΔ + 1)) * volume.real (closedBall (0 : ℂ) R₀) := by
          simpa [Real.norm_eq_abs] using
            norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top hbd_pt
      _ < (η * (BΔ + 1)) * V₀ :=
          mul_lt_mul_of_pos_left (lt_add_one _) (mul_pos hη_pos (by positivity))
      _ = ε := by dsimp [η]; field_simp
  exact ge_of_tendsto' hlim_int hmoll_nonneg

/-- Linear functional `T(φ) = (2π)⁻¹ ∫ u(z) Δφ(z) dz` on smooth test functions `𝓓((⊤ : Opens ℂ), ℝ)`
for a locally integrable function `u : ℂ → ℝ`. -/
private def laplacianPairingLinearMap {u : ℂ → ℝ} (hu : LocallyIntegrable u volume) :
    𝓓((⊤ : Opens ℂ), ℝ) →ₗ[ℝ] ℝ where
  toFun φ := (2 * Real.pi)⁻¹ * ∫ z, u z * Δ (φ : ℂ → ℝ) z
  map_add' φ ψ := by
    have hφ2 : ContDiff ℝ 2 (φ : ℂ → ℝ) := φ.contDiff.of_le (by simp)
    have hψ2 : ContDiff ℝ 2 (ψ : ℂ → ℝ) := ψ.contDiff.of_le (by simp)
    have hΔ_add : Δ ((φ + ψ : 𝓓((⊤ : Opens ℂ), ℝ)) : ℂ → ℝ) =
        Δ (φ : ℂ → ℝ) + Δ (ψ : ℂ → ℝ) :=
      funext fun z ↦ (hφ2.contDiffAt (x := z)).laplacian_add (hψ2.contDiffAt (x := z))
    have hint_φ : Integrable (fun z ↦ u z * Δ (φ : ℂ → ℝ) z) volume :=
      hu.integrable_smul_right_of_hasCompactSupport hφ2.continuous_laplacian
        φ.hasCompactSupport.laplacian
    have hint_ψ : Integrable (fun z ↦ u z * Δ (ψ : ℂ → ℝ) z) volume :=
      hu.integrable_smul_right_of_hasCompactSupport hψ2.continuous_laplacian
        ψ.hasCompactSupport.laplacian
    rw [hΔ_add]; simp_rw [Pi.add_apply, mul_add]; rw [integral_add hint_φ hint_ψ, mul_add]
  map_smul' c φ := by
    have hφ2 : ContDiff ℝ 2 (φ : ℂ → ℝ) := φ.contDiff.of_le (by simp)
    have hΔ_smul : Δ ((c • φ : 𝓓((⊤ : Opens ℂ), ℝ)) : ℂ → ℝ) = c • Δ (φ : ℂ → ℝ) :=
      funext fun z ↦ InnerProductSpace.laplacian_smul c (hφ2.contDiffAt (x := z))
    rw [hΔ_smul]
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm (u _) c]
    rw [integral_const_mul]; ring

/-- Order-zero sup-norm bound on `laplacianPairingLinearMap` for a continuous subharmonic function
`u` on `ℂ`. -/
private lemma exists_orderZero_bound_laplacianPairing {u : ℂ → ℝ} (hu_cont : Continuous u)
    (hu_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ) :
    ∀ K : Set ℂ, IsCompact K → K ⊆ (⊤ : Opens ℂ) →
      ∃ C, ∀ φ : 𝓓((⊤ : Opens ℂ), ℝ), tsupport (φ : ℂ → ℝ) ⊆ K →
        |laplacianPairingLinearMap hu_cont.locallyIntegrable φ| ≤ C * ‖(φ : ℂ →ᵇ ℝ)‖ := by
  intro K hK _
  obtain ⟨χ, hχ01, hχ1, -⟩ := TestFunction.exists_cutoff_tsupport_subset (n := ⊤)
    (Ω := (⊤ : Opens ℂ)) hK isOpen_univ (subset_univ K) (subset_univ _)
  let T := laplacianPairingLinearMap hu_cont.locallyIntegrable
  have hT_nn : ∀ ψ : 𝓓((⊤ : Opens ℂ), ℝ), (∀ z, 0 ≤ ψ z) → 0 ≤ T ψ := fun ψ hψ ↦
    mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
      (integral_mul_laplacian_nonneg_of_plurisubharmonic hu_cont hu_psh ψ hψ)
  refine ⟨T χ, fun φ hφK ↦ ?_⟩
  let M : ℝ := ‖(φ : ℂ →ᵇ ℝ)‖
  have hle_pos : ∀ z, 0 ≤ (M • χ - φ) z := fun z ↦ by
    change 0 ≤ M * χ z - φ z
    by_cases hz : z ∈ K
    · rw [hχ1.self_of_nhdsSet z hz, mul_one, sub_nonneg]
      exact (le_abs_self _).trans (by
        simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (φ : ℂ →ᵇ ℝ) z)
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hφK h), sub_zero]
      exact mul_nonneg (norm_nonneg _) (hχ01 z).1
  have hle_neg : ∀ z, 0 ≤ (M • χ + φ) z := fun z ↦ by
    change 0 ≤ M * χ z + φ z
    by_cases hz : z ∈ K
    · rw [hχ1.self_of_nhdsSet z hz, mul_one]
      have h1 : |φ z| ≤ M := by
        simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (φ : ℂ →ᵇ ℝ) z
      linarith [neg_abs_le (φ z)]
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hφK h), add_zero]
      exact mul_nonneg (norm_nonneg _) (hχ01 z).1
  have h1 := hT_nn (M • χ - φ) hle_pos
  have h2 := hT_nn (M • χ + φ) hle_neg
  rw [map_sub, map_smul, smul_eq_mul] at h1
  rw [map_add, map_smul, smul_eq_mul] at h2
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Existence of a regular Borel measure representing `(2π)⁻¹ Δu` for any continuous subharmonic
function `u` on `ℂ`. -/
theorem exists_isDistributionalRieszMeasure {u : ℂ → ℝ} (hu_cont : Continuous u)
    (hu_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ) :
    ∃ μ : Measure ℂ, IsDistributionalRieszMeasure u μ := by
  let T := laplacianPairingLinearMap hu_cont.locallyIntegrable
  have hT_nn : ∀ ψ : 𝓓((⊤ : Opens ℂ), ℝ), (∀ z, 0 ≤ ψ z) → 0 ≤ T ψ := fun ψ hψ ↦
    mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
      (integral_mul_laplacian_nonneg_of_plurisubharmonic hu_cont hu_psh ψ hψ)
  have hexists_approx : ∀ f : C_c(ℂ, ℝ), ∃ φ : ℕ → 𝓓((⊤ : Opens ℂ), ℝ),
      (∀ n, tsupport (φ n : ℂ → ℝ) ⊆ cthickening 1 (tsupport (f : ℂ → ℝ))) ∧
        (∀ n z, |φ n z - f z| ≤ 1 / ((n : ℝ) + 1)) := fun f ↦ by
    have hstep : ∀ n : ℕ, ∃ φ : 𝓓((⊤ : Opens ℂ), ℝ),
        tsupport (φ : ℂ → ℝ) ⊆ cthickening 1 (tsupport (f : ℂ → ℝ)) ∧
          ∀ z, dist (φ z) (f z) ≤ 1 / ((n : ℝ) + 1) := fun n ↦
      f.continuous.exists_testFunction_dist_le f.hasCompactSupport subset_rfl zero_lt_one
        (subset_univ _) (Nat.one_div_pos_of_nat (n := n))
    choose φ hφ_supp hφ_dist using hstep
    exact ⟨φ, hφ_supp, fun n z ↦ by simpa [Real.dist_eq] using hφ_dist n z⟩
  have hord := exists_orderZero_bound_laplacianPairing hu_cont hu_psh
  have hcompat : ∀ {f : C_c(ℂ, ℝ)} {φ ψ : ℕ → 𝓓((⊤ : Opens ℂ), ℝ)} {K : Set ℂ} {ε₁ ε₂ : ℕ → ℝ},
      IsCompact K → (∀ n, tsupport (φ n : ℂ → ℝ) ⊆ K) → (∀ n, tsupport (ψ n : ℂ → ℝ) ⊆ K) →
      (∀ n z, |φ n z - f z| ≤ ε₁ n) → (∀ n z, |ψ n z - f z| ≤ ε₂ n) →
      ∃ C ≥ 0, ∀ m n, |T (φ m) - T (ψ n)| ≤ C * (ε₁ m + ε₂ n) := by
    intro f φ ψ K ε₁ ε₂ hK hφK hψK hε₁ hε₂
    obtain ⟨C₀, hC₀⟩ := hord K hK (subset_univ K)
    let C := max C₀ 0
    refine ⟨C, le_max_right _ _, fun m n ↦ ?_⟩
    rw [← map_sub]
    have hsupp_sub : tsupport ((φ m - ψ n : 𝓓((⊤ : Opens ℂ), ℝ)) : ℂ → ℝ) ⊆ K := by
      refine closure_minimal ?_ hK.isClosed
      exact (Function.support_sub (φ m : ℂ → ℝ) (ψ n : ℂ → ℝ)).trans
        (union_subset ((subset_tsupport _).trans (hφK m)) ((subset_tsupport _).trans (hψK n)))
    have hnorm_le : ‖((φ m - ψ n : 𝓓((⊤ : Opens ℂ), ℝ)) : ℂ →ᵇ ℝ)‖ ≤ ε₁ m + ε₂ n := by
      have hnn : 0 ≤ ε₁ m + ε₂ n :=
        add_nonneg ((abs_nonneg _).trans (hε₁ m 0)) ((abs_nonneg _).trans (hε₂ n 0))
      refine (BoundedContinuousFunction.norm_le hnn).mpr fun z ↦ ?_
      change ‖φ m z - ψ n z‖ ≤ ε₁ m + ε₂ n
      rw [Real.norm_eq_abs]
      calc |φ m z - ψ n z|
          ≤ |φ m z - f z| + |f z - ψ n z| := abs_sub_le _ _ _
        _ ≤ ε₁ m + ε₂ n := add_le_add (hε₁ m z) ((abs_sub_comm _ _).trans_le (hε₂ n z))
    exact (hC₀ _ hsupp_sub).trans
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hnorm_le (le_max_right _ _)))
  let seq : ∀ f : C_c(ℂ, ℝ), ℕ → 𝓓((⊤ : Opens ℂ), ℝ) := fun f ↦ (hexists_approx f).choose
  have hseq_tendsto : ∀ {f : C_c(ℂ, ℝ)} {φ : ℕ → 𝓓((⊤ : Opens ℂ), ℝ)} {K : Set ℂ} {ε : ℕ → ℝ},
      IsCompact K → (∀ n, tsupport (φ n : ℂ → ℝ) ⊆ K) → (∀ n z, |φ n z - f z| ≤ ε n) →
      Tendsto ε atTop (nhds 0) →
      Tendsto (fun n ↦ T (φ n)) atTop (nhds (limUnder atTop fun n ↦ T (seq f n))) := by
    intro f φ K ε hK hφK hφε hε0
    have hseq_spec := (hexists_approx f).choose_spec
    let Kf := cthickening 1 (tsupport (f : ℂ → ℝ))
    have hKf : IsCompact Kf := f.hasCompactSupport.isCompact.cthickening
    have h₀ := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    obtain ⟨C₁, hC₁0, hC₁⟩ := hcompat hKf hseq_spec.1 hseq_spec.1 hseq_spec.2 hseq_spec.2
    have hcauchy : CauchySeq (fun n ↦ T (seq f n)) := by
      refine cauchySeq_of_le_tendsto_0 (fun N ↦ C₁ * (1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1)))
        (fun m n N hm hn ↦ ?_) (by simpa using (h₀.add h₀).const_mul C₁)
      rw [Real.dist_eq]
      exact (hC₁ m n).trans (mul_le_mul_of_nonneg_left
        (add_le_add (Nat.one_div_le_one_div hm) (Nat.one_div_le_one_div hn)) hC₁0)
    have hlim_seq := tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hcauchy)
    obtain ⟨C₂, _, hC₂⟩ := hcompat (hK.union hKf)
      (fun n ↦ (hφK n).trans subset_union_left)
      (fun n ↦ (hseq_spec.1 n).trans subset_union_right) hφε hseq_spec.2
    have hdiff : Tendsto (fun n ↦ T (φ n) - T (seq f n)) atTop (nhds 0) :=
      squeeze_zero_norm (fun n ↦ hC₂ n n) (by simpa using (hε0.add h₀).const_mul C₂)
    simpa using hdiff.add hlim_seq
  let Λ : C_c(ℂ, ℝ) →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀
      { toFun := fun f ↦ limUnder atTop fun n ↦ T (seq f n)
        map_add' := fun f g ↦ by
          have hf := (hexists_approx f).choose_spec
          have hg := (hexists_approx g).choose_spec
          have h₀ := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          let K := cthickening 1 (tsupport (f : ℂ → ℝ)) ∪ cthickening 1 (tsupport (g : ℂ → ℝ))
          have hK : IsCompact K :=
            f.hasCompactSupport.isCompact.cthickening.union
              g.hasCompactSupport.isCompact.cthickening
          have hsum := hseq_tendsto (f := f + g) (φ := seq f + seq g) (K := K)
            (ε := fun n ↦ 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1)) hK
            (fun n ↦ (tsupport_add (seq f n : ℂ → ℝ) (seq g n : ℂ → ℝ)).trans
              (union_subset_union (hf.1 n) (hg.1 n)))
            (fun n z ↦ by
              change |(seq f n z + seq g n z) - (f z + g z)| ≤ _
              have heq : (seq f n z + seq g n z) - (f z + g z) =
                  (seq f n z - f z) + (seq g n z - g z) := by ring
              rw [heq]
              exact (abs_add_le _ _).trans (add_le_add (hf.2 n z) (hg.2 n z)))
            (by simpa using h₀.add h₀)
          have hf_lim := hseq_tendsto f.hasCompactSupport.isCompact.cthickening hf.1 hf.2 h₀
          have hg_lim := hseq_tendsto g.hasCompactSupport.isCompact.cthickening hg.1 hg.2 h₀
          exact tendsto_nhds_unique hsum
            ((hf_lim.add hg_lim).congr fun n ↦ (map_add T _ _).symm)
        map_smul' := fun c f ↦ by
          have hf := (hexists_approx f).choose_spec
          have h₀ := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          have hsmul := hseq_tendsto (f := c • f) (φ := c • seq f)
            (K := cthickening 1 (tsupport (f : ℂ → ℝ)))
            (ε := fun n ↦ |c| * (1 / ((n : ℝ) + 1)))
            f.hasCompactSupport.isCompact.cthickening
            (fun n ↦ (closure_mono (Function.support_const_smul_subset c _)).trans (hf.1 n))
            (fun n z ↦ by
              change |c * seq f n z - c * f z| ≤ _
              rw [← mul_sub, abs_mul]
              exact mul_le_mul_of_nonneg_left (hf.2 n z) (abs_nonneg c))
            (by simpa using h₀.const_mul |c|)
          have hf_lim := hseq_tendsto f.hasCompactSupport.isCompact.cthickening hf.1 hf.2 h₀
          simpa [smul_eq_mul] using tendsto_nhds_unique hsmul
            ((hf_lim.const_mul c).congr fun n ↦ by rw [Pi.smul_apply, map_smul, smul_eq_mul]) }
      fun f hf ↦ by
        open ContinuousLinearMap (lsmul) in
        open scoped Convolution in
        let b_k : ℕ → ContDiffBump (0 : ℂ) := ContDiffBump.shrinking zero_lt_one
        have hb_rOut : ∀ k, (b_k k).rOut ≤ 1 := fun k ↦ by
          simp only [b_k, ContDiffBump.rOut_shrinking]
          exact div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) k])
        let K₁ := cthickening 1 (tsupport (f : ℂ → ℝ))
        have hK₁ : IsCompact K₁ := f.hasCompactSupport.isCompact.cthickening
        have hsupp_sub : ∀ k, tsupport ((b_k k).normed volume ⋆[lsmul ℝ ℝ, volume] (f : ℂ → ℝ))
            ⊆ K₁ := fun k ↦ by
          have hs : Function.support
              ((b_k k).normed volume ⋆[lsmul ℝ ℝ, volume] (f : ℂ → ℝ)) ⊆
              thickening (b_k k).rOut (tsupport (f : ℂ → ℝ)) := by
            refine (support_convolution_subset _).trans ?_
            rw [(b_k k).support_normed_eq, ← ball_add_zero]
            exact add_subset_add_left (subset_tsupport _)
          exact (closure_mono hs).trans <|
            (closure_thickening_subset_cthickening _ _).trans <| cthickening_mono (hb_rOut k) _
        let φ_nn : ℕ → 𝓓((⊤ : Opens ℂ), ℝ) := fun k ↦
          ⟨(b_k k).normed volume ⋆[lsmul ℝ ℝ, volume] (f : ℂ → ℝ),
            (b_k k).hasCompactSupport_normed.contDiff_convolution_left _
              (b_k k).contDiff_normed f.continuous.locallyIntegrable,
            hK₁.of_isClosed_subset (isClosed_tsupport _) (hsupp_sub k), subset_univ _⟩
        have hφ_nn_nonneg : ∀ k z, 0 ≤ φ_nn k z := fun k z ↦ by
          change 0 ≤ ∫ y, (b_k k).normed volume y * f (z - y)
          exact integral_nonneg fun y ↦ mul_nonneg ((b_k k).nonneg_normed y) (hf (z - y))
        have hunif_f : TendstoUniformly (fun k z ↦ φ_nn k z) (f : ℂ → ℝ) atTop := by
          rw [Metric.tendstoUniformly_iff]
          intro ε hε
          obtain ⟨η, hη_pos, hfη⟩ := Metric.uniformContinuous_iff.mp
            (f.hasCompactSupport.uniformContinuous_of_continuous f.continuous) (ε / 2) (half_pos hε)
          have hrOut_ev :=
            (ContDiffBump.tendsto_rOut_shrinking (c := (0 : ℂ)) zero_lt_one).eventually
              (gt_mem_nhds hη_pos)
          filter_upwards [hrOut_ev] with k hk z
          rw [dist_comm]
          exact ((b_k k).dist_normed_convolution_le f.continuous.aestronglyMeasurable
            fun y hy ↦ (hfη ((mem_ball.mp hy).trans hk)).le).trans_lt (half_lt_self hε)
        let err_k : ℕ → ℝ := fun k ↦ sSup (Set.range fun z ↦ |φ_nn k z - f z|)
        have herr_bdd : ∀ k, BddAbove (Set.range fun z ↦ |φ_nn k z - f z|) := fun k ↦ by
          obtain ⟨B, hB⟩ := ((φ_nn k).contDiff.continuous.sub f.continuous)
            |>.bounded_above_of_compact_support ((φ_nn k).hasCompactSupport.sub f.hasCompactSupport)
          exact ⟨B, by rintro _ ⟨z, rfl⟩; simpa [Real.norm_eq_abs] using hB z⟩
        have herr_le : ∀ k z, |φ_nn k z - f z| ≤ err_k k := fun k z ↦
          le_csSup (herr_bdd k) ⟨z, rfl⟩
        have herr_0 : Tendsto err_k atTop (nhds 0) := by
          rw [Metric.tendsto_nhds]
          intro ε hε
          filter_upwards [Metric.tendstoUniformly_iff.mp hunif_f (ε / 2) (half_pos hε)] with k hk
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_trans (abs_nonneg _) (herr_le k 0))]
          refine lt_of_le_of_lt (csSup_le ⟨_, ⟨0, rfl⟩⟩ fun r hr ↦ ?_) (half_lt_self hε)
          obtain ⟨z, rfl⟩ := hr
          dsimp only
          rw [abs_sub_comm]
          exact (by simpa [Real.dist_eq] using hk z : _ < _).le
        have hlim_nn := hseq_tendsto hK₁ hsupp_sub herr_le herr_0
        exact ge_of_tendsto' hlim_nn fun k ↦ hT_nn (φ_nn k) (hφ_nn_nonneg k)
  let μ : Measure ℂ := RealRMK.rieszMeasure Λ
  refine ⟨μ, hu_cont.locallyIntegrable, inferInstance, fun ψ ↦ ?_⟩
  let fψ : C_c(ℂ, ℝ) := ⟨⟨ψ, ψ.contDiff.continuous⟩, ψ.hasCompactSupport⟩
  have hconst_lim := hseq_tendsto (f := fψ) (φ := fun _ ↦ ψ) (K := tsupport (ψ : ℂ → ℝ))
    (ε := fun _ ↦ 0) ψ.hasCompactSupport (fun _ ↦ subset_rfl) (fun _ _ ↦ by simp [fψ])
    tendsto_const_nhds
  have hT_eq : T ψ = Λ fψ := tendsto_nhds_unique tendsto_const_nhds hconst_lim
  change T ψ = ∫ z, ψ z ∂μ
  rw [hT_eq, ← RealRMK.integral_rieszMeasure Λ fψ]
  rfl

/-- Canonical distributional Riesz measure `(2π)⁻¹ Δu` of a continuous subharmonic function `u` on
`ℂ` (returning `0` if the hypotheses on `u` do not hold). -/
noncomputable def rieszMeasure (u : ℂ → ℝ) : MeasureTheory.Measure ℂ := by
  classical
  exact if h : Continuous u ∧ Complex.IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ
    then Classical.choose (exists_isDistributionalRieszMeasure h.1 h.2) else 0

/-- Explicit unfolding of `rieszMeasure`. -/
theorem rieszMeasure_def (u : ℂ → ℝ) :
    rieszMeasure u = by
      classical
      exact if h : Continuous u ∧ Complex.IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ
        then Classical.choose (exists_isDistributionalRieszMeasure h.1 h.2) else 0 := by
  rfl

/-- For any continuous subharmonic function `u` on `ℂ`, `rieszMeasure u` is the unique regular Borel
measure satisfying `(2π)⁻¹ ∫ u(z) Δφ(z) dz = ∫ φ d(rieszMeasure u)` for all test functions `φ`. -/
theorem isDistributionalRieszMeasure_rieszMeasure {u : ℂ → ℝ} (hu_cont : Continuous u)
    (hu_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ) :
    IsDistributionalRieszMeasure u (rieszMeasure u) := by
  classical
  have h : Continuous u ∧ Complex.IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ :=
    ⟨hu_cont, hu_psh⟩
  rw [rieszMeasure]
  split_ifs with hnot
  · exact Classical.choose_spec (exists_isDistributionalRieszMeasure h.1 h.2)
  · exact (hnot h).elim

/-- Every `rieszMeasure u` is a regular Borel measure on `ℂ`. -/
instance regular_rieszMeasure (u : ℂ → ℝ) : (rieszMeasure u).Regular := by
  classical
  rw [rieszMeasure]
  split_ifs with h
  · exact (Classical.choose_spec (exists_isDistributionalRieszMeasure h.1 h.2)).2.1
  · infer_instance

/-- Every `rieszMeasure u` is a locally finite Borel measure on `ℂ`. -/
instance isLocallyFiniteMeasure_rieszMeasure (u : ℂ → ℝ) :
    IsLocallyFiniteMeasure (rieszMeasure u) :=
  inferInstance

/-- Uniqueness characterization: a regular Borel measure `μ` satisfies
`IsDistributionalRieszMeasure u μ` (for continuous subharmonic `u`) if and only if
`μ = rieszMeasure u`. -/
theorem eq_rieszMeasure_of_isDistributionalRieszMeasure {u : ℂ → ℝ} {μ : Measure ℂ}
    (hu_cont : Continuous u)
    (hu_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ)
    (hμ : IsDistributionalRieszMeasure u μ) :
    μ = rieszMeasure u :=
  hμ.unique (isDistributionalRieszMeasure_rieszMeasure hu_cont hu_psh)

/-- **Vanishing of the Riesz measure on harmonic open sets**: if `u` is harmonic on a neighborhood
of an open set `Ω ⊆ ℂ` and `IsDistributionalRieszMeasure u μ`, then `μ Ω = 0` and
`μ.support ⊆ Ωᶜ`. -/
theorem IsDistributionalRieszMeasure.measure_eq_zero_of_harmonicOnNhd {u : ℂ → ℝ} {μ : Measure ℂ}
    (hμ : IsDistributionalRieszMeasure u μ) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hharm : InnerProductSpace.HarmonicOnNhd u Ω) :
    μ Ω = 0 ∧ μ.support ⊆ Ωᶜ := by
  have := hμ.2.1
  have hμΩ : μ Ω = 0 := by
    rw [← nonpos_iff_eq_zero, hΩ.measure_eq_iSup_isCompact]
    refine iSup₂_le fun K hKΩ ↦ iSup_le fun hK_comp ↦ ?_
    obtain ⟨χ, hχ01, hχ1, hχ_supp⟩ := TestFunction.exists_cutoff_tsupport_subset (n := ⊤)
      (Ω := (⊤ : Opens ℂ)) hK_comp hΩ hKΩ (subset_univ _)
    let ψ_Ω : 𝓓(⟨Ω, hΩ⟩, ℝ) := ⟨χ, χ.contDiff, χ.hasCompactSupport, hχ_supp⟩
    have hzero_lap := hharm.integral_laplacian_smul_eq_zero (μ := volume) ψ_Ω
    have hzero_int : ∫ z, χ z ∂μ = 0 := by
      rw [← hμ.2.2 χ]
      have heq_int : ∫ z, u z * Δ (χ : ℂ → ℝ) z = ∫ z, Δ (ψ_Ω : ℂ → ℝ) z • u z :=
        integral_congr_ae (ae_of_all _ fun z ↦ by simp [ψ_Ω, smul_eq_mul, mul_comm])
      rw [heq_int, hzero_lap, mul_zero]
    have hind_int : Integrable (K.indicator (1 : ℂ → ℝ)) μ :=
      (integrableOn_const hK_comp.measure_lt_top.ne).integrable_indicator hK_comp.measurableSet
    have hK_le : μ.real K ≤ ∫ z, χ z ∂μ := by
      rw [← integral_indicator_one hK_comp.measurableSet]
      refine integral_mono hind_int
        (χ.contDiff.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport) fun z ↦ ?_
      by_cases hz : z ∈ K
      · rw [Set.indicator_of_mem hz, Pi.one_apply, hχ1.self_of_nhdsSet z hz]
      · rw [Set.indicator_of_notMem hz]; exact (hχ01 z).1
    have hK_real0 : μ.real K = 0 := le_antisymm (hK_le.trans_eq hzero_int) measureReal_nonneg
    have hK0 : μ K = 0 := by
      simpa [Measure.real, ENNReal.toReal_eq_zero_iff, hK_comp.measure_lt_top.ne] using hK_real0
    exact hK0.le
  refine ⟨hμΩ, ?_⟩
  simpa only [compl_compl] using Set.compl_subset_compl.mpr
    (Measure.subset_compl_support_of_isOpen hΩ hμΩ)

/-- Specialization of `measure_eq_zero_of_harmonicOnNhd` to `rieszMeasure u`. -/
theorem rieszMeasure_eq_zero_of_harmonicOnNhd {u : ℂ → ℝ} (hu_cont : Continuous u)
    (hu_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Set.univ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hharm : InnerProductSpace.HarmonicOnNhd u Ω) :
    rieszMeasure u Ω = 0 ∧ (rieszMeasure u).support ⊆ Ωᶜ :=
  (isDistributionalRieszMeasure_rieszMeasure hu_cont hu_psh).measure_eq_zero_of_harmonicOnNhd
    hΩ hharm

end Papers.arxiv_2604_05189
