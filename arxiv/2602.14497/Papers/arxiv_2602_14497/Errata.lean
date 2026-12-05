module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Schmidt, Mark Sellke, "On
   Anti-Confinement Estimates for Self-Repelling Random Walks", arXiv:2602.14497,
   https://arxiv.org/abs/2602.14497. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_14497.Model

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Tilted
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Statement Discrepancies, Boundary Counterexamples, and Non-Vacuity Witnesses

This module formalizes concrete counterexamples on canonical walk and Gibbs-measure carriers for
two statement discrepancies in Tobias Schmidt and Mark Sellke, "On Anti-Confinement Estimates for
Self-Repelling Random Walks" (`arXiv:2602.14497`), together with joint intended-domain
non-vacuity witnesses for the step-measure and polynomial-potential hypotheses:

1. **Open half-line `(0, ∞)` vs closed half-line `[0, ∞)` in `\label{thm:gks}`** (`main.tex`
   lines 562–578): defining the 1D basic function class `\mathcal{F}_0` with monotonicity and
   nonnegativity only on `(0, ∞)` (`IsOpenHalfLineGKSBasicFun`) admits `errataZeroIndicator =
   1_{\{0\}}` alongside `abs`. For the symmetric, compactly supported three-point step probability
   measure `errataThreePointMeasure = (1 / 2) δ_0 + (1 / 4) δ_1 + (1 / 4) δ_{-1}` (which has an
   atom at `0`) and `errataEvenShortRangeCoeff`, single-step observables built from
   `errataZeroIndicator` and `abs` have strictly negative covariance under `perturbedWalkMeasure`
   (`openHalfLine_gks_cov_counterexample`, `not_forall_openHalfLine_gks_cov`), justifying the
   closed-half-line `[0, ∞)` basic GKS class `ProbabilityTheory.IsGKSBasicFun` used in
   `Papers.arxiv_2602_14497.perturbedWalk_gks_cov`.
2. **Horizon `T = 1` boundary case in `\label{prop:odd_interaction}`** (`main.tex`
   lines 442–450): when `errataOddShortRangeCoeff` is supported at lag `t = 2` (`q = 1`,
   `deg 2 = 1`, `deg t = 0` for `t ≠ 2`, `c 1 2 = 1 > 0`), all odd-interaction hypotheses hold for
   `TauCeti.Probability.rademacherMeasure`, `α = 1`, and `d = 1`, yet at `T = 1` the Hamiltonian
   `shortRangeHamiltonian` vanishes identically because the sole pair `(0, 1) ∈ timePairs 1` has
   lag `1 - 0 = 1`. Consequently `∫ φ, walkEndpoint φ 0 ∂perturbedWalkMeasure ... = 0`, refuting a
   linear lower bound `c * T` at `T = 1` (`odd_interaction_T_eq_one_counterexample`) and
   justifying the horizon guard `2 ≤ T`.
3. **Intended-domain non-vacuity witnesses**: `TauCeti.Probability.rademacherMeasure` and
   `errataThreePointMeasure` simultaneously inhabit all symmetric compactly supported non-degenerate
   step-law hypotheses, `errataEvenShortRangeCoeff` inhabits the even-index lag-`2` hypotheses of
   `\label{thm:short_range}` (`i₀ = 2`), and `errataOddShortRangeCoeff` inhabits the odd-exponent
   lag-`2` hypotheses of `\label{prop:odd_interaction}`.

## Main declarations

- `Papers.arxiv_2602_14497.IsOpenHalfLineGKSBasicFun`,
  `Papers.arxiv_2602_14497.errataZeroIndicator`,
  `Papers.arxiv_2602_14497.errataThreePointMeasure`,
  `Papers.arxiv_2602_14497.errataEvenShortRangeCoeff`,
  `Papers.arxiv_2602_14497.openHalfLine_gks_cov_counterexample`,
  `Papers.arxiv_2602_14497.not_forall_openHalfLine_gks_cov`.
- `Papers.arxiv_2602_14497.errataOddShortRangeCoeff`,
  `Papers.arxiv_2602_14497.shortRangeHamiltonian_errataOddShortRangeCoeff_one`,
  `Papers.arxiv_2602_14497.integral_walkEndpoint_errataOddShortRangeCoeff_one`,
  `Papers.arxiv_2602_14497.odd_interaction_T_eq_one_counterexample`.
- `Papers.arxiv_2602_14497.rademacherMeasure_step_hypotheses`,
  `Papers.arxiv_2602_14497.errataThreePointMeasure_step_hypotheses`,
  `Papers.arxiv_2602_14497.errataEvenShortRangeCoeff_hypotheses`,
  `Papers.arxiv_2602_14497.errataOddShortRangeCoeff_hypotheses`,
  `Papers.arxiv_2602_14497.shortRange_nonvacuity_witness`.

## Source correspondence

- `main.tex`:
  - `\label{thm:gks}` (`main.tex` lines 562–578): `IsOpenHalfLineGKSBasicFun`,
    `openHalfLine_gks_cov_counterexample`, `not_forall_openHalfLine_gks_cov`.
  - `\label{prop:odd_interaction}` (`main.tex` lines 442–450): `errataOddShortRangeCoeff`,
    `odd_interaction_T_eq_one_counterexample`, `errataOddShortRangeCoeff_hypotheses`.
  - `\label{ass:short_range}` and `\label{thm:short_range}` (`main.tex` lines 396–428):
    `errataEvenShortRangeCoeff`, `errataEvenShortRangeCoeff_hypotheses`,
    `shortRange_nonvacuity_witness`.

## Formalization Notes

- `\label{thm:gks}` (`main.tex` line 563): `\mathcal{F}_0` specifies monotonicity and
  nonnegativity on `(0, \infty)` rather than `[0, \infty)`, which fails when `\nu` has an atom at
  `0` (`openHalfLine_gks_cov_counterexample`).
- `\label{prop:odd_interaction}` (`main.tex` lines 444–448): quantifies over all `T \in \mathbb{N}`
  (`T \ge 1`) rather than `T \ge 2`; at `T = 1` no lag-`2` pair exists in `0 \le i < j \le 1`, so
  a potential supported at `t = 2` leaves the centered walk untilted with zero endpoint drift
  (`odd_interaction_T_eq_one_counterexample`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2602_14497

/-! ### 1. Open Half-Line `(0, ∞)` vs Closed Half-Line `[0, ∞)` in `\label{thm:gks}` -/

/-- A function `f : ℝ → ℝ` belongs to the open-half-line GKS basic class if it is nonnegative and
monotone on `(0, ∞)` and either even or odd on `ℝ`. -/
def IsOpenHalfLineGKSBasicFun (f : ℝ → ℝ) : Prop :=
  (∀ x > 0, 0 ≤ f x) ∧ MonotoneOn f (Set.Ioi 0) ∧ (Function.Even f ∨ Function.Odd f)

/-- Definitional unfolding of `IsOpenHalfLineGKSBasicFun`. -/
theorem isOpenHalfLineGKSBasicFun_def (f : ℝ → ℝ) :
    IsOpenHalfLineGKSBasicFun f =
      ((∀ x > 0, 0 ≤ f x) ∧ MonotoneOn f (Set.Ioi 0) ∧ (Function.Even f ∨ Function.Odd f)) := by
  rw [IsOpenHalfLineGKSBasicFun]

/-- Characterization of `IsOpenHalfLineGKSBasicFun`. -/
@[simp, grind =]
theorem isOpenHalfLineGKSBasicFun_iff {f : ℝ → ℝ} :
    IsOpenHalfLineGKSBasicFun f ↔
      (∀ x > 0, 0 ≤ f x) ∧ MonotoneOn f (Set.Ioi 0) ∧ (Function.Even f ∨ Function.Odd f) := by
  rw [IsOpenHalfLineGKSBasicFun]

/-- Every closed-half-line basic GKS function (`IsGKSBasicFun`) also satisfies the weaker
open-half-line condition `IsOpenHalfLineGKSBasicFun`. -/
theorem isOpenHalfLineGKSBasicFun_of_isGKSBasicFun {f : ℝ → ℝ} (hf : IsGKSBasicFun f) :
    IsOpenHalfLineGKSBasicFun f :=
  ⟨fun _ hx ↦ hf.nonneg_of_nonneg hx.le,
    hf.monotoneOn.mono Set.Ioi_subset_Ici_self,
    hf.even_or_odd⟩

/-- Point indicator of the origin on `ℝ`, equal to `1` at `0` and `0` elsewhere. -/
def errataZeroIndicator (x : ℝ) : ℝ :=
  if x = 0 then 1 else 0

/-- Definitional unfolding of `errataZeroIndicator`. -/
theorem errataZeroIndicator_def (x : ℝ) :
    errataZeroIndicator x = if x = 0 then 1 else 0 := by
  rw [errataZeroIndicator]

/-- Evaluation of `errataZeroIndicator` at `0`. -/
@[simp]
theorem errataZeroIndicator_zero : errataZeroIndicator 0 = 1 := by
  simp [errataZeroIndicator]

/-- Evaluation of `errataZeroIndicator` away from `0`. -/
theorem errataZeroIndicator_of_ne {x : ℝ} (hx : x ≠ 0) : errataZeroIndicator x = 0 := by
  simp [errataZeroIndicator, hx]

/-- `errataZeroIndicator` is nonnegative everywhere and bounded above by `1`. -/
theorem errataZeroIndicator_mem_Icc (x : ℝ) :
    errataZeroIndicator x ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hx : x = 0 <;> simp [errataZeroIndicator, hx]

/-- `errataZeroIndicator` belongs to `IsOpenHalfLineGKSBasicFun` because it vanishes identically on
`(0, ∞)` and is even on `ℝ`. -/
theorem isOpenHalfLineGKSBasicFun_errataZeroIndicator :
    IsOpenHalfLineGKSBasicFun errataZeroIndicator := by
  refine ⟨fun x hx ↦ ?_, fun x hx y hy _ ↦ ?_, Or.inl fun x ↦ ?_⟩
  · rw [errataZeroIndicator_of_ne hx.ne']
  · rw [errataZeroIndicator_of_ne (Set.mem_Ioi.mp hx).ne',
      errataZeroIndicator_of_ne (Set.mem_Ioi.mp hy).ne']
  · simp [errataZeroIndicator, neg_eq_zero]

/-- `errataZeroIndicator` does **not** belong to the closed-half-line class `IsGKSBasicFun`, since
`errataZeroIndicator 0 = 1 > 0 = errataZeroIndicator 1` violates monotonicity on `[0, ∞)`. -/
theorem not_isGKSBasicFun_errataZeroIndicator :
    ¬ IsGKSBasicFun errataZeroIndicator := by
  intro hf
  have hle : errataZeroIndicator 0 ≤ errataZeroIndicator 1 :=
    hf.monotoneOn (by simp : (0 : ℝ) ∈ Set.Ici 0) (by simp : (1 : ℝ) ∈ Set.Ici 0) zero_le_one
  rw [errataZeroIndicator_zero, errataZeroIndicator_of_ne one_ne_zero] at hle
  linarith

/-- The absolute value function `abs : ℝ → ℝ` belongs to the closed-half-line basic GKS class
`IsGKSBasicFun` (it agrees with `id` on `[0, ∞)` and is even). -/
theorem isGKSBasicFun_abs : IsGKSBasicFun abs := by
  rw [isGKSBasicFun_iff]
  refine ⟨fun x _ ↦ abs_nonneg x, fun x hx y hy hxy ↦ ?_, Or.inl abs_neg⟩
  rw [abs_of_nonneg (Set.mem_Ici.mp hx), abs_of_nonneg (Set.mem_Ici.mp hy)]
  exact hxy

/-- The absolute value function `abs : ℝ → ℝ` belongs to `IsOpenHalfLineGKSBasicFun`. -/
theorem isOpenHalfLineGKSBasicFun_abs : IsOpenHalfLineGKSBasicFun abs :=
  isOpenHalfLineGKSBasicFun_of_isGKSBasicFun isGKSBasicFun_abs

/-- Concrete symmetric, compactly supported three-point probability measure
`(1 / 2) δ_0 + (1 / 4) δ_1 + (1 / 4) δ_{-1}` on `ℝ` carrying an atom of mass `1 / 2` at `0`. -/
def errataThreePointMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0) • Measure.dirac 0 + (1 / 4 : ℝ≥0) • Measure.dirac 1 +
    (1 / 4 : ℝ≥0) • Measure.dirac (-1)

/-- Definitional unfolding of `errataThreePointMeasure`. -/
theorem errataThreePointMeasure_def :
    errataThreePointMeasure =
      (1 / 2 : ℝ≥0) • Measure.dirac 0 + (1 / 4 : ℝ≥0) • Measure.dirac 1 +
        (1 / 4 : ℝ≥0) • Measure.dirac (-1) := by
  rw [errataThreePointMeasure]

/-- Atom mass `1 / 2` of `errataThreePointMeasure` at `0`. -/
@[simp]
theorem errataThreePointMeasure_singleton_zero :
    errataThreePointMeasure {(0 : ℝ)} = 1 / 2 := by
  simp only [errataThreePointMeasure, add_apply, smul_apply, MeasurableSet.singleton,
    Measure.dirac_apply']
  norm_num

/-- Atom mass `1 / 4` of `errataThreePointMeasure` at `1`. -/
@[simp]
theorem errataThreePointMeasure_singleton_one :
    errataThreePointMeasure {(1 : ℝ)} = 1 / 4 := by
  simp only [errataThreePointMeasure, add_apply, smul_apply, MeasurableSet.singleton,
    Measure.dirac_apply']
  norm_num

/-- Atom mass `1 / 4` of `errataThreePointMeasure` at `-1`. -/
@[simp]
theorem errataThreePointMeasure_singleton_neg_one :
    errataThreePointMeasure {(-1 : ℝ)} = 1 / 4 := by
  simp only [errataThreePointMeasure, add_apply, smul_apply, MeasurableSet.singleton,
    Measure.dirac_apply']
  norm_num

/-- `errataThreePointMeasure` is a probability measure on `ℝ` (`1 / 2 + 1 / 4 + 1 / 4 = 1`). -/
instance instIsProbabilityMeasureErrataThreePointMeasure :
    IsProbabilityMeasure errataThreePointMeasure := ⟨by
  simp only [errataThreePointMeasure, add_apply, smul_apply, ENNReal.smul_def,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  norm_cast
  norm_num⟩

/-- `errataThreePointMeasure` is symmetric (`IsNegInvariant`) on `ℝ`. -/
instance instIsNegInvariantErrataThreePointMeasure :
    errataThreePointMeasure.IsNegInvariant := ⟨by
  have hmap : errataThreePointMeasure.map (fun x : ℝ ↦ -x) = errataThreePointMeasure := by
    simp only [errataThreePointMeasure, Measure.map_add _ _ measurable_neg,
      Measure.map_smul _ measurable_neg.aemeasurable, Measure.map_dirac' measurable_neg,
      neg_zero, neg_neg]
    abel
  simpa [Measure.neg_def] using hmap⟩

/-- `errataThreePointMeasure` has compact topological support (contained in `{0, 1, -1}`). -/
theorem isCompact_support_errataThreePointMeasure :
    IsCompact errataThreePointMeasure.support := by
  refine ({(0 : ℝ), 1, -1} : Set ℝ).toFinite.isCompact.of_isClosed_subset
    Measure.isClosed_support fun x hx ↦ ?_
  by_contra hnx
  have hopen : IsOpen ({(0 : ℝ), 1, -1} : Set ℝ)ᶜ :=
    ({(0 : ℝ), 1, -1} : Set ℝ).toFinite.isClosed.isOpen_compl
  have hzero : errataThreePointMeasure ({(0 : ℝ), 1, -1} : Set ℝ)ᶜ = 0 := by
    simp only [errataThreePointMeasure, add_apply, smul_apply,
      Measure.dirac_apply' _ hopen.measurableSet]
    simp
  exact (Measure.notMem_support_iff_exists.mpr ⟨_, hopen.mem_nhds hnx, hzero⟩) hx

/-- `errataThreePointMeasure` is non-degenerate (`errataThreePointMeasure ≠ Measure.dirac 0`),
since it assigns mass `1 / 4` to `{1}`. -/
theorem errataThreePointMeasure_ne_dirac_zero :
    errataThreePointMeasure ≠ Measure.dirac 0 := by
  intro h
  have h1 : errataThreePointMeasure {(1 : ℝ)} = Measure.dirac (0 : ℝ) {(1 : ℝ)} := by rw [h]
  rw [errataThreePointMeasure_singleton_one] at h1
  simp at h1

/-- Concrete even-power polynomial pair-potential coefficients (`q = 2`, `deg _ = 2`,
`c 2 2 = 1`, and all other `c i t = 0`), corresponding to the quartic lag-`2` repulsion
`W(z, 2) = ‖z‖^4`. -/
def errataEvenShortRangeCoeff : ShortRangeCoeff where
  q := 2
  hq := by omega
  deg := fun _ ↦ 2
  c := fun i t ↦ if i = 2 ∧ t = 2 then 1 else 0
  hc_nonneg := fun _ _ _ _ _ ↦ by split_ifs <;> norm_num
  hc_two_pos := ⟨2, by omega, by omega, by norm_num⟩

/-- Coordinate exponent `q = 2` of `errataEvenShortRangeCoeff`. -/
@[simp]
theorem errataEvenShortRangeCoeff_q : errataEvenShortRangeCoeff.q = 2 := by
  rw [errataEvenShortRangeCoeff]

/-- Polynomial degree `deg t = 2` of `errataEvenShortRangeCoeff`. -/
@[simp]
theorem errataEvenShortRangeCoeff_deg (t : ℕ) : errataEvenShortRangeCoeff.deg t = 2 := by
  rw [errataEvenShortRangeCoeff]

/-- Coefficient formula for `errataEvenShortRangeCoeff`. -/
@[simp]
theorem errataEvenShortRangeCoeff_c (i t : ℕ) :
    errataEvenShortRangeCoeff.c i t = if i = 2 ∧ t = 2 then 1 else 0 := by
  rw [errataEvenShortRangeCoeff]

private lemma integral_pos_of_singleton_pos {ι : Type*} [Fintype ι]
    {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {F : (ι → ℝ) → ℝ} (hF_int : Integrable F (Measure.pi μ))
    (hF_nn : ∀ φ, 0 ≤ F φ) {φ₀ : ι → ℝ}
    (hatom : ∀ i, μ i {φ₀ i} ≠ 0) (hF_pos : 0 < F φ₀) :
    0 < ∫ φ, F φ ∂Measure.pi μ := by
  let P_pi := Measure.pi μ
  have hsing_eq : ({φ₀} : Set (ι → ℝ)) = Set.univ.pi (fun i ↦ {φ₀ i}) := by
    ext ψ
    simp [funext_iff]
  have hmeas_sing : MeasurableSet ({φ₀} : Set (ι → ℝ)) := by
    rw [hsing_eq]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _
  have hpi_ne_zero : P_pi {φ₀} ≠ 0 := by
    rw [hsing_eq, Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hatom i
  have hreal_pos : 0 < P_pi.real {φ₀} := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos hpi_ne_zero (measure_ne_top P_pi {φ₀})
  have hset_eq : ∫ φ in {φ₀}, F φ ∂P_pi = P_pi.real {φ₀} * F φ₀ := by
    rw [setIntegral_congr_fun hmeas_sing (g := fun _ ↦ F φ₀)
        (fun φ hφ ↦ by simp [Set.mem_singleton_iff.mp hφ]),
      MeasureTheory.setIntegral_const, smul_eq_mul]
  have hle : ∫ φ in {φ₀}, F φ ∂P_pi ≤ ∫ φ, F φ ∂P_pi :=
    setIntegral_le_integral hF_int (ae_of_all _ hF_nn)
  exact (mul_pos hreal_pos hF_pos).trans_le (hset_eq ▸ hle)

/-- **Atom-at-zero counterexample to the open-half-line GKS covariance inequality**: for the
symmetric, compactly supported step law `errataThreePointMeasure` and the even polynomial pair
potential `errataEvenShortRangeCoeff` at coupling `α = 1`, horizon `T = 2`, and dimension `d = 1`,
the single-step observables `φ ↦ errataZeroIndicator (φ (0, 0))` and `φ ↦ |φ (0, 0)|` (both built
from `IsOpenHalfLineGKSBasicFun` factors) satisfy the strict reverse inequality
`∫ f * g ∂μ < (∫ f ∂μ) * (∫ g ∂μ)`. -/
theorem openHalfLine_gks_cov_counterexample :
    (∫ φ, errataZeroIndicator (φ (0, 0)) * |φ (0, 0)|
        ∂perturbedWalkMeasure errataThreePointMeasure errataEvenShortRangeCoeff 1 2 1) <
      (∫ φ, errataZeroIndicator (φ (0, 0))
          ∂perturbedWalkMeasure errataThreePointMeasure errataEvenShortRangeCoeff 1 2 1) *
        (∫ φ, |φ (0, 0)|
            ∂perturbedWalkMeasure errataThreePointMeasure errataEvenShortRangeCoeff 1 2 1) := by
  let ν := errataThreePointMeasure
  let H := shortRangeHamiltonian errataEvenShortRangeCoeff 1 2 1
  let P_pi := Measure.pi (fun _ : Fin 2 × Fin 1 ↦ ν)
  have hprod_zero : (fun φ : Fin 2 × Fin 1 → ℝ ↦ errataZeroIndicator (φ (0, 0)) * |φ (0, 0)|) =
      fun _ ↦ 0 := by
    ext φ
    by_cases h0 : φ (0, 0) = 0 <;> simp [errataZeroIndicator, h0]
  rw [hprod_zero, integral_zero]
  have hH_cone : IsGKSConeFun H :=
    (isGKSMonomialConeFun_shortRangeHamiltonian
      errataEvenShortRangeCoeff zero_le_one 2 1).isGKSConeFun
  have hsupp : ∀ _ : Fin 2 × Fin 1, IsCompact ν.support :=
    fun _ ↦ isCompact_support_errataThreePointMeasure
  have hZ_int : Integrable (fun φ ↦ Real.exp (H φ)) P_pi :=
    hH_cone.integrable_exp_of_isCompact_support hsupp
  have hZ_pos : 0 < ∫ ψ, Real.exp (H ψ) ∂P_pi := integral_exp_pos hZ_int
  have hf_meas : Measurable (fun φ : Fin 2 × Fin 1 → ℝ ↦ errataZeroIndicator (φ (0, 0))) :=
    (Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const).comp
      (measurable_pi_apply (0, 0))
  have hf_exp_int : Integrable
      (fun φ : Fin 2 × Fin 1 → ℝ ↦ errataZeroIndicator (φ (0, 0)) * Real.exp (H φ)) P_pi := by
    refine hZ_int.mono' (hf_meas.mul hH_cone.measurable.exp).aestronglyMeasurable
      (ae_of_all _ fun φ ↦ ?_)
    have hb := errataZeroIndicator_mem_Icc (φ (0, 0))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1, abs_of_pos (Real.exp_pos (H φ))]
    exact mul_le_of_le_one_left (Real.exp_pos (H φ)).le hb.2
  have hg_cone : IsGKSConeFun (fun φ : Fin 2 × Fin 1 → ℝ ↦ |φ (0, 0)|) :=
    isGKSConeFun_coord (0, 0) isGKSBasicFun_abs
  have hgH_exp_int : Integrable
      (fun φ : Fin 2 × Fin 1 → ℝ ↦ Real.exp (|φ (0, 0)| + H φ)) P_pi :=
    (isGKSConeFun_add hg_cone hH_cone).integrable_exp_of_isCompact_support hsupp
  have hg_exp_int : Integrable
      (fun φ : Fin 2 × Fin 1 → ℝ ↦ |φ (0, 0)| * Real.exp (H φ)) P_pi := by
    refine hgH_exp_int.mono' (hg_cone.measurable.mul hH_cone.measurable.exp).aestronglyMeasurable
      (ae_of_all _ fun φ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (abs_nonneg _), abs_of_pos (Real.exp_pos _),
      Real.exp_add]
    have hle : |φ (0, 0)| ≤ Real.exp |φ (0, 0)| :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp |φ (0, 0)|)
    exact mul_le_mul_of_nonneg_right hle (Real.exp_pos (H φ)).le
  have hf_num_pos : 0 < ∫ φ, errataZeroIndicator (φ (0, 0)) * Real.exp (H φ) ∂P_pi :=
    integral_pos_of_singleton_pos hf_exp_int
      (fun φ ↦ mul_nonneg (errataZeroIndicator_mem_Icc (φ (0, 0))).1 (Real.exp_pos (H φ)).le)
      (φ₀ := fun _ ↦ 0)
      (fun _ ↦ by rw [errataThreePointMeasure_singleton_zero]; norm_num)
      (by simp [Real.exp_pos])
  have hg_num_pos : 0 < ∫ φ, |φ (0, 0)| * Real.exp (H φ) ∂P_pi :=
    integral_pos_of_singleton_pos hg_exp_int
      (fun φ ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos (H φ)).le)
      (φ₀ := fun _ ↦ 1)
      (fun _ ↦ by rw [errataThreePointMeasure_singleton_one]; norm_num)
      (by simp [Real.exp_pos])
  rw [perturbedWalkMeasure_def, integral_gksTiltMeasure, integral_gksTiltMeasure]
  exact mul_pos (div_pos hf_num_pos hZ_pos) (div_pos hg_num_pos hZ_pos)

/-- Refutation of the universal single-coordinate GKS positive-correlation statement when basic 1D
factors are required to be nonnegative and monotone only on the open half-line `(0, ∞)` rather than
`[0, ∞)`. -/
theorem not_forall_openHalfLine_gks_cov :
    ¬ ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] [ν.IsNegInvariant],
        IsCompact ν.support → ∀ (P : ShortRangeCoeff) {α : ℝ}, 0 ≤ α →
        ∀ {T d : ℕ} (i : Fin T × Fin d) {f₀ g₀ : ℝ → ℝ},
          IsOpenHalfLineGKSBasicFun f₀ → IsOpenHalfLineGKSBasicFun g₀ →
          (∫ φ, f₀ (φ i) ∂perturbedWalkMeasure ν P α T d) *
            (∫ φ, g₀ (φ i) ∂perturbedWalkMeasure ν P α T d) ≤
              ∫ φ, f₀ (φ i) * g₀ (φ i) ∂perturbedWalkMeasure ν P α T d := by
  intro hall
  have hle := hall errataThreePointMeasure isCompact_support_errataThreePointMeasure
    errataEvenShortRangeCoeff zero_le_one ((0 : Fin 2), (0 : Fin 1))
    isOpenHalfLineGKSBasicFun_errataZeroIndicator isOpenHalfLineGKSBasicFun_abs
  exact (not_le_of_gt openHalfLine_gks_cov_counterexample) hle

/-! ### 2. Horizon `T = 1` Counterexample in `\label{prop:odd_interaction}` -/

/-- Concrete odd-power polynomial pair-potential coefficients (`q = 1`, `deg 2 = 1`, `deg t = 0`
for `t ≠ 2`, `c 1 2 = 1`), representing the linear lag-`2` potential `W(z, 2) = ∑_{p=1}^d z^p` with
zero lag-`1` interaction. -/
def errataOddShortRangeCoeff : ShortRangeCoeff where
  q := 1
  hq := le_rfl
  deg := fun t ↦ if t = 2 then 1 else 0
  c := fun i t ↦ if i = 1 ∧ t = 2 then 1 else 0
  hc_nonneg := fun _ _ _ _ _ ↦ by split_ifs <;> norm_num
  hc_two_pos := ⟨1, le_rfl, by simp, by norm_num⟩

/-- Coordinate exponent `q = 1` of `errataOddShortRangeCoeff`. -/
@[simp]
theorem errataOddShortRangeCoeff_q : errataOddShortRangeCoeff.q = 1 := by
  rw [errataOddShortRangeCoeff]

/-- Polynomial degree `deg t` of `errataOddShortRangeCoeff`. -/
@[simp]
theorem errataOddShortRangeCoeff_deg (t : ℕ) :
    errataOddShortRangeCoeff.deg t = if t = 2 then 1 else 0 := by
  rw [errataOddShortRangeCoeff]

/-- Coefficient formula for `errataOddShortRangeCoeff`. -/
@[simp]
theorem errataOddShortRangeCoeff_c (i t : ℕ) :
    errataOddShortRangeCoeff.c i t = if i = 1 ∧ t = 2 then 1 else 0 := by
  rw [errataOddShortRangeCoeff]

/-- At horizon `T = 1`, `shortRangeHamiltonian errataOddShortRangeCoeff α 1 d` vanishes identically
for every coupling `α` and dimension `d`, because the sole ordered pair `(0, 1) ∈ timePairs 1` has
lag `1 - 0 = 1` where `errataOddShortRangeCoeff.deg 1 = 0`. -/
theorem shortRangeHamiltonian_errataOddShortRangeCoeff_one (α : ℝ) (d : ℕ)
    (φ : Fin 1 × Fin d → ℝ) :
    shortRangeHamiltonian errataOddShortRangeCoeff α 1 d φ = 0 := by
  rw [shortRangeHamiltonian_apply]
  suffices hsum : (∑ p ∈ timePairs 1, shortRangePotential errataOddShortRangeCoeff
      (walkDisp φ p.1 p.2) ((p.2 : ℕ) - (p.1 : ℕ))) = 0 by
    rw [hsum, mul_zero]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hlt : (p.1 : ℕ) < (p.2 : ℕ) := Fin.lt_def.mp (mem_timePairs.mp hp)
  have hp2 : (p.2 : ℕ) < 2 := p.2.isLt
  have hlag : (p.2 : ℕ) - (p.1 : ℕ) = 1 := by omega
  rw [hlag, shortRangePotential_apply]
  simp

/-- At horizon `T = 1`, for every symmetric probability measure `ν`, coupling `α`, dimension `d`,
and coordinate `p : Fin d`, the expected endpoint coordinate under
`perturbedWalkMeasure ν errataOddShortRangeCoeff α 1 d` equals `0`. -/
theorem integral_walkEndpoint_errataOddShortRangeCoeff_one {ν : Measure ℝ}
    [IsProbabilityMeasure ν] [ν.IsNegInvariant] (α : ℝ) {d : ℕ} (p : Fin d) :
    ∫ φ, walkEndpoint φ p ∂perturbedWalkMeasure ν errataOddShortRangeCoeff α 1 d = 0 := by
  rw [perturbedWalkMeasure_def, integral_gksTiltMeasure]
  have hH0 : shortRangeHamiltonian errataOddShortRangeCoeff α 1 d = fun _ ↦ 0 :=
    funext (shortRangeHamiltonian_errataOddShortRangeCoeff_one α d)
  rw [hH0]
  simp only [Real.exp_zero, mul_one, MeasureTheory.integral_const, probReal_univ, one_smul, div_one]
  have hend : (fun φ : Fin 1 × Fin d → ℝ ↦ walkEndpoint φ p) =
      fun φ ↦ φ (0, p) := by
    ext φ
    simp [walkEndpoint_apply]
  rw [hend]
  have hmp : MeasurePreserving (Function.eval (0, p))
      (Measure.pi fun _ : Fin 1 × Fin d ↦ ν) ν :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin 1 × Fin d ↦ ν) (0, p)
  have hmap : ∫ φ : Fin 1 × Fin d → ℝ, φ (0, p) ∂Measure.pi (fun _ ↦ ν) = ∫ x, x ∂ν := by
    conv_rhs => rw [← hmp.map_eq]
    exact (integral_map hmp.measurable.aemeasurable measurable_id.aestronglyMeasurable).symm
  rw [hmap]
  exact MeasureTheory.integral_eq_zero_of_odd (fun _ ↦ rfl)

/-- **Horizon `T = 1` counterexample for odd lag-`2` interactions**: although
`TauCeti.Probability.rademacherMeasure`, `errataOddShortRangeCoeff`, `α = 1 > 0`, and `d = 1`
satisfy all odd-exponent lag-`2` assumptions (`Odd q`, `Odd 1`, `c 1 2 > 0`), there is no constant
`c > 0` such that `c * T ≤ ∫ φ, walkEndpoint φ 0 ∂perturbedWalkMeasure ... 1 T 1` holds for all
`T ≥ 1`, because the expectation vanishes at `T = 1`. -/
theorem odd_interaction_T_eq_one_counterexample :
    ¬ ∃ c > 0, ∀ T : ℕ, 1 ≤ T →
      c * (T : ℝ) ≤
        ∫ φ, walkEndpoint φ 0
          ∂perturbedWalkMeasure TauCeti.Probability.rademacherMeasure
            errataOddShortRangeCoeff 1 T 1 := by
  rintro ⟨c, hc_pos, hbound⟩
  have h1 := hbound 1 le_rfl
  rw [integral_walkEndpoint_errataOddShortRangeCoeff_one (ν :=
    TauCeti.Probability.rademacherMeasure) 1 0, Nat.cast_one, mul_one] at h1
  linarith

/-! ### 3. Concrete Intended-Domain Non-Vacuity Witnesses -/

/-- `TauCeti.Probability.rademacherMeasure` has compact topological support `{-1, 1}`. -/
theorem isCompact_support_rademacherMeasure :
    IsCompact TauCeti.Probability.rademacherMeasure.support := by
  rw [TauCeti.Probability.support_rademacherMeasure]
  exact ({(-1 : ℝ), 1} : Set ℝ).toFinite.isCompact

/-- `TauCeti.Probability.rademacherMeasure` is non-degenerate (`≠ Measure.dirac 0`), assigning mass
`1 / 2` to `{1}`. -/
theorem rademacherMeasure_ne_dirac_zero :
    TauCeti.Probability.rademacherMeasure ≠ Measure.dirac 0 := by
  intro h
  have h1 : TauCeti.Probability.rademacherMeasure {(1 : ℝ)} = Measure.dirac (0 : ℝ) {(1 : ℝ)} := by
    rw [h]
  rw [TauCeti.Probability.rademacherMeasure_singleton] at h1
  norm_num at h1

/-- `TauCeti.Probability.rademacherMeasure` simultaneously satisfies all single-coordinate step-law
hypotheses of the model: probability normalization, reflection symmetry, compact support, and
non-degeneracy (`≠ Measure.dirac 0`). -/
theorem rademacherMeasure_step_hypotheses :
    IsProbabilityMeasure TauCeti.Probability.rademacherMeasure ∧
      TauCeti.Probability.rademacherMeasure.IsNegInvariant ∧
      IsCompact TauCeti.Probability.rademacherMeasure.support ∧
      TauCeti.Probability.rademacherMeasure ≠ Measure.dirac 0 :=
  ⟨inferInstance, inferInstance, isCompact_support_rademacherMeasure,
    rademacherMeasure_ne_dirac_zero⟩

/-- `errataThreePointMeasure` simultaneously satisfies all single-coordinate step-law hypotheses
together with having a strictly positive atom at `0`. -/
theorem errataThreePointMeasure_step_hypotheses :
    IsProbabilityMeasure errataThreePointMeasure ∧
      errataThreePointMeasure.IsNegInvariant ∧
      IsCompact errataThreePointMeasure.support ∧
      errataThreePointMeasure ≠ Measure.dirac 0 ∧
      0 < errataThreePointMeasure {(0 : ℝ)} :=
  ⟨inferInstance, inferInstance, isCompact_support_errataThreePointMeasure,
    errataThreePointMeasure_ne_dirac_zero, by
    rw [errataThreePointMeasure_singleton_zero]; norm_num⟩

/-- `errataEvenShortRangeCoeff` inhabits the even-index lag-`2` short-range hypotheses (`i₀ = 2`
even, `1 ≤ 2 ≤ deg 2`, and `c 2 2 = 1 > 0`). -/
theorem errataEvenShortRangeCoeff_hypotheses :
    Even 2 ∧
      1 ≤ 2 ∧
      2 ≤ errataEvenShortRangeCoeff.deg 2 ∧
      errataEvenShortRangeCoeff.c 2 2 = 1 ∧
      0 < errataEvenShortRangeCoeff.c 2 2 := by
  refine ⟨even_two, by omega, by simp, by simp, by simp⟩

/-- `errataOddShortRangeCoeff` inhabits the odd-exponent lag-`2` short-range hypotheses (`Odd q`,
`Odd 1`, `1 ≤ 1 ≤ deg 2`, and `c 1 2 = 1 > 0`). -/
theorem errataOddShortRangeCoeff_hypotheses :
    Odd errataOddShortRangeCoeff.q ∧
      Odd 1 ∧
      1 ≤ 1 ∧
      1 ≤ errataOddShortRangeCoeff.deg 2 ∧
      0 < errataOddShortRangeCoeff.c 1 2 := by
  refine ⟨by simp, odd_one, le_rfl, by simp, by simp⟩

/-- Joint intended-domain non-vacuity check instantiating `perturbedWalkMeasure` and Wells'
comparison (`wells_inequality_perturbedWalk`) on `errataThreePointMeasure` and
`errataEvenShortRangeCoeff`. -/
theorem shortRange_nonvacuity_witness :
    IsProbabilityMeasure
        (perturbedWalkMeasure errataThreePointMeasure errataEvenShortRangeCoeff 1 2 2) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ T : ℕ,
        ∫ ψ, (walkEndpoint1D ψ) ^ 2
            ∂perturbedWalkMeasure1D (scaledRademacherMeasure a) errataEvenShortRangeCoeff 1 T ≤
          ∫ φ, (walkEndpoint1D φ) ^ 2
            ∂perturbedWalkMeasure1D errataThreePointMeasure errataEvenShortRangeCoeff 1 T := by
  refine ⟨isProbabilityMeasure_perturbedWalkMeasure isCompact_support_errataThreePointMeasure
      errataEvenShortRangeCoeff zero_le_one 2 2, ?_⟩
  obtain ⟨a, ha, hwells⟩ := wells_inequality_perturbedWalk
    isCompact_support_errataThreePointMeasure errataThreePointMeasure_ne_dirac_zero
  exact ⟨a, ha, fun T ↦ hwells errataEvenShortRangeCoeff zero_le_one T⟩

end Papers.arxiv_2602_14497
