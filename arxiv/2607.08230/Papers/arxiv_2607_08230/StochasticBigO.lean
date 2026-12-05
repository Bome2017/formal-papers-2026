module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent P. Grande, Marina Meila, "Selecting
   Interpretable Circular Coordinates from Data", arXiv:2607.08230v1,
   https://arxiv.org/abs/2607.08230. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.EmpiricalDensityBernstein
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Stochastic Big-O and Oriented Discrete Cochain Inner Products

This module develops two foundational components for the stochastic consistency analysis of
discrete 1-cochain inner products:

1. **Asymptotic stochastic boundedness (`IsBigOInProbAtTop`)**: filter-based `O_P(r_N)` along
   `Filter.atTop` across `N`-indexed probability spaces `(Ω N, P N)`, algebraic closure under
   negation, addition, subtraction, scalar multiplication, products, rate monotonicity, high-
   probability event domination, first-moment (Markov) and second-moment (Chebyshev) bridges,
   convergence to zero in probability (`TendstoInMeasure`), and comparison with uniform
   `ProbabilityTheory.IsBigOInProbability` on `ℕ` tails.
2. **Oriented 1-skeletons and discrete cochain inner products**: edge orientations
   `IsEdgeOrientation` of `SimpleGraph (Fin N)`, kernel support coverage `CoversKernelSupport`,
   the factor-2 off-diagonal summation identity, empirical kernel masses `empiricalKernelMass`,
   density-corrected discrete edge weights `discreteEdgeWeight`, the weighted cochain inner
   product `discreteCochainInner`, and its exact orientation-independent off-diagonal expansion.

All declarations live under standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2607_08230

open MeasureTheory Filter Set Asymptotics
open scoped ENNReal NNReal Topology

/-! ## Part 1: Asymptotic Stochastic Big-O (`IsBigOInProbAtTop`) -/

section BigOInProbAtTop

variable {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]

/-- Asymptotic stochastic boundedness `Z_N = O_P(r_N)` as `N → ∞` across a sequence of measured
sample spaces `(Ω N, P N)`. -/
def IsBigOInProbAtTop (P : ∀ N : ℕ, Measure (Ω N)) (Z : ∀ N : ℕ, Ω N → ℝ) (r : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
    ∀ᶠ N in Filter.atTop, (P N).real {ω | M * |r N| < |Z N ω|} ≤ ε

/-- Definitional characterization of `IsBigOInProbAtTop`. -/
theorem isBigOInProbAtTop_def (P : ∀ N : ℕ, Measure (Ω N)) (Z : ∀ N : ℕ, Ω N → ℝ) (r : ℕ → ℝ) :
    IsBigOInProbAtTop P Z r ↔
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
        ∀ᶠ N in Filter.atTop, (P N).real {ω | M * |r N| < |Z N ω|} ≤ ε := Iff.rfl

/-- `IsBigOInProbAtTop` depends only on the pointwise magnitudes `|Z N ω|` and `|r N|`. -/
@[simp]
theorem isBigOInProbAtTop_iff_abs (P : ∀ N : ℕ, Measure (Ω N)) (Z : ∀ N : ℕ, Ω N → ℝ)
    (r : ℕ → ℝ) :
    IsBigOInProbAtTop P (fun N ω ↦ |Z N ω|) (fun N ↦ |r N|) ↔ IsBigOInProbAtTop P Z r := by
  simp [IsBigOInProbAtTop]

variable {P : ∀ N : ℕ, Measure (Ω N)} {Z Z₁ Z₂ Y : ∀ N : ℕ, Ω N → ℝ} {r r₁ r₂ s : ℕ → ℝ}

/-- Eventual pointwise congruence for `IsBigOInProbAtTop`. -/
theorem isBigOInProbAtTop_congr
    (hZ : ∀ᶠ N in Filter.atTop, ∀ ω, Z₁ N ω = Z₂ N ω)
    (hr : ∀ᶠ N in Filter.atTop, r₁ N = r₂ N) :
    IsBigOInProbAtTop P Z₁ r₁ ↔ IsBigOInProbAtTop P Z₂ r₂ := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨M, hM, htail⟩ := h ε hε
    refine ⟨M, hM, (htail.and (hZ.and hr)).mono fun N ⟨htN, hZN, hrN⟩ ↦ ?_⟩
    have hset : {ω | M * |r₂ N| < |Z₂ N ω|} = {ω | M * |r₁ N| < |Z₁ N ω|} := by
      ext ω; simp [hZN ω, hrN]
    rwa [hset]
  · obtain ⟨M, hM, htail⟩ := h ε hε
    refine ⟨M, hM, (htail.and (hZ.and hr)).mono fun N ⟨htN, hZN, hrN⟩ ↦ ?_⟩
    have hset : {ω | M * |r₁ N| < |Z₁ N ω|} = {ω | M * |r₂ N| < |Z₂ N ω|} := by
      ext ω; simp [hZN ω, hrN]
    rwa [hset]

/-- Eventual weak-inequality tail bounds imply `IsBigOInProbAtTop` under finite measures. -/
theorem isBigOInProbAtTop_of_tail_le [∀ N, IsFiniteMeasure (P N)]
    (h : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ N in Filter.atTop, (P N).real {ω | M * |r N| ≤ |Z N ω|} ≤ ε) :
    IsBigOInProbAtTop P Z r := fun ε hε ↦ by
  obtain ⟨M, hM, htail⟩ := h ε hε
  refine ⟨M, hM, htail.mono fun N hN ↦ ?_⟩
  exact (measureReal_mono fun _ hω ↦ le_of_lt (show M * |r N| < |Z N _| from hω)).trans hN

/-- Eventual almost-everywhere domination `|Z N ω| ≤ C * |r N|` implies `IsBigOInProbAtTop`. -/
theorem isBigOInProbAtTop_of_eventually_le_ae {C : ℝ}
    (h : ∀ᶠ N in Filter.atTop, ∀ᵐ ω ∂(P N), |Z N ω| ≤ C * |r N|) :
    IsBigOInProbAtTop P Z r := fun ε hε ↦ by
  refine ⟨max C 0 + 1, by positivity, h.mono fun N hN ↦ ?_⟩
  have hnull : (P N) {ω | (max C 0 + 1) * |r N| < |Z N ω|} = 0 :=
    measure_mono_null (fun ω hω ↦ not_le_of_gt <| lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right ((le_max_left C 0).trans (by linarith)) (abs_nonneg _))
      (show (max C 0 + 1) * |r N| < |Z N ω| from hω)) (ae_iff.mp hN)
  simp [Measure.real, hnull, hε.le]

/-- Eventual pointwise domination `|Z N ω| ≤ C * |r N|` implies `IsBigOInProbAtTop`. -/
theorem isBigOInProbAtTop_of_eventually_le {C : ℝ}
    (h : ∀ᶠ N in Filter.atTop, ∀ ω, |Z N ω| ≤ C * |r N|) :
    IsBigOInProbAtTop P Z r :=
  isBigOInProbAtTop_of_eventually_le_ae (h.mono fun _ hN ↦ Filter.Eventually.of_forall hN)

/-- Deterministic big-O sequences define `IsBigOInProbAtTop` constant random variables. -/
theorem isBigOInProbAtTop_of_isBigO {c : ℕ → ℝ} (h : c =O[Filter.atTop] r) :
    IsBigOInProbAtTop P (fun N _ ↦ c N) r := by
  obtain ⟨C, _, hC⟩ := h.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hC
  exact isBigOInProbAtTop_of_eventually_le
    (hC.mono fun N hN _ ↦ by simpa only [Real.norm_eq_abs] using hN)

/-- Rate monotonicity: if `Z = O_P(r)` and eventually `|r N| ≤ C * |s N|`, then `Z = O_P(s)`. -/
theorem IsBigOInProbAtTop.mono [∀ N, IsFiniteMeasure (P N)]
    (hZ : IsBigOInProbAtTop P Z r) (hrs : ∃ C : ℝ, ∀ᶠ N in Filter.atTop, |r N| ≤ C * |s N|) :
    IsBigOInProbAtTop P Z s := fun ε hε ↦ by
  obtain ⟨C, hC⟩ := hrs
  obtain ⟨M, hM, htail⟩ := hZ ε hε
  refine ⟨M * max C 1, mul_pos hM (lt_of_lt_of_le zero_lt_one (le_max_right C 1)),
    (htail.and hC).mono fun N ⟨htN, hrN⟩ ↦ ?_⟩
  refine (measureReal_mono fun ω hω ↦ lt_of_le_of_lt ?_
    (show M * max C 1 * |s N| < |Z N ω| from hω)).trans htN
  calc M * |r N| ≤ M * (C * |s N|) := by gcongr
    _ ≤ M * (max C 1 * |s N|) := by gcongr; exact le_max_left C 1
    _ = M * max C 1 * |s N| := by ring

/-- Rate monotonicity via `Asymptotics.IsBigO`. -/
theorem IsBigOInProbAtTop.mono_isBigO [∀ N, IsFiniteMeasure (P N)]
    (hZ : IsBigOInProbAtTop P Z r) (hrs : r =O[Filter.atTop] s) :
    IsBigOInProbAtTop P Z s := by
  obtain ⟨C, _, hC⟩ := hrs.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hC
  exact hZ.mono ⟨C, hC.mono fun _ hN ↦ by simpa only [Real.norm_eq_abs] using hN⟩

/-- Negation stability of `IsBigOInProbAtTop`. -/
theorem IsBigOInProbAtTop.neg (hZ : IsBigOInProbAtTop P Z r) :
    IsBigOInProbAtTop P (fun N ω ↦ -Z N ω) r := by
  simpa [IsBigOInProbAtTop] using hZ

/-- Additive closure of `IsBigOInProbAtTop` for a common rate sequence `r`. -/
theorem IsBigOInProbAtTop.add [∀ N, IsFiniteMeasure (P N)]
    (hZ : IsBigOInProbAtTop P Z r) (hY : IsBigOInProbAtTop P Y r) :
    IsBigOInProbAtTop P (fun N ω ↦ Z N ω + Y N ω) r := fun ε hε ↦ by
  obtain ⟨M₁, hM₁, htail₁⟩ := hZ (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂, htail₂⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨M₁ + M₂, add_pos hM₁ hM₂, (htail₁.and htail₂).mono fun N ⟨h₁, h₂⟩ ↦ ?_⟩
  have hsub : {ω | (M₁ + M₂) * |r N| < |Z N ω + Y N ω|} ⊆
      {ω | M₁ * |r N| < |Z N ω|} ∪ {ω | M₂ * |r N| < |Y N ω|} := fun ω hω ↦ by
    by_contra hmem
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hmem
    linarith [abs_add_le (Z N ω) (Y N ω), show (M₁ + M₂) * |r N| < |Z N ω + Y N ω| from hω]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add h₁ h₂).trans_eq (add_halves ε)))

/-- Difference closure of `IsBigOInProbAtTop` for a common rate sequence `r`. -/
theorem IsBigOInProbAtTop.sub [∀ N, IsFiniteMeasure (P N)]
    (hZ : IsBigOInProbAtTop P Z r) (hY : IsBigOInProbAtTop P Y r) :
    IsBigOInProbAtTop P (fun N ω ↦ Z N ω - Y N ω) r := by
  simpa [sub_eq_add_neg] using hZ.add hY.neg

/-- Scalar-multiplication closure of `IsBigOInProbAtTop`. -/
theorem IsBigOInProbAtTop.smul (c : ℝ) (hZ : IsBigOInProbAtTop P Z r) :
    IsBigOInProbAtTop P (fun N ω ↦ c * Z N ω) r := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact isBigOInProbAtTop_of_eventually_le (C := 0)
      (Filter.Eventually.of_forall fun _ _ ↦ by simp)
  · intro ε hε
    obtain ⟨M, hM, htail⟩ := hZ ε hε
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    refine ⟨|c| * M, mul_pos hc_pos hM, htail.mono fun N hN ↦ ?_⟩
    rw [show {ω | |c| * M * |r N| < |c * Z N ω|} = {ω | M * |r N| < |Z N ω|} by
      ext ω; simp only [mem_ofPred_eq, abs_mul, mul_assoc]; exact mul_lt_mul_iff_right₀ hc_pos]
    exact hN

/-- Product closure of `IsBigOInProbAtTop`: `O_P(r) * O_P(s) = O_P(r * s)`. -/
theorem IsBigOInProbAtTop.mul [∀ N, IsFiniteMeasure (P N)]
    (hZ : IsBigOInProbAtTop P Z r) (hY : IsBigOInProbAtTop P Y s) :
    IsBigOInProbAtTop P (fun N ω ↦ Z N ω * Y N ω) (fun N ↦ r N * s N) := fun ε hε ↦ by
  obtain ⟨M₁, hM₁, htail₁⟩ := hZ (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂, htail₂⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨M₁ * M₂, mul_pos hM₁ hM₂, (htail₁.and htail₂).mono fun N ⟨h₁, h₂⟩ ↦ ?_⟩
  have hsub : {ω | M₁ * M₂ * |r N * s N| < |Z N ω * Y N ω|} ⊆
      {ω | M₁ * |r N| < |Z N ω|} ∪ {ω | M₂ * |s N| < |Y N ω|} := fun ω hω ↦ by
    by_contra hmem
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hmem
    have hprod := mul_le_mul hmem.1 hmem.2 (abs_nonneg _) (mul_nonneg hM₁.le (abs_nonneg _))
    have hlt : (M₁ * |r N|) * (M₂ * |s N|) < |Z N ω| * |Y N ω| := by
      simpa only [abs_mul, mul_assoc, mul_left_comm] using
        (show M₁ * M₂ * |r N * s N| < |Z N ω * Y N ω| from hω)
    linarith
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add h₁ h₂).trans_eq (add_halves ε)))

/-- Second-moment (Chebyshev) criterion: eventual `L²` bounds `∫ (Z N)^2 ≤ C * (r N)^2` imply
`IsBigOInProbAtTop P Z r`. -/
theorem isBigOInProbAtTop_of_second_moment {C : ℝ}
    (h_int : ∀ᶠ N in Filter.atTop, Integrable (fun ω ↦ (Z N ω) ^ 2) (P N))
    (h_bound : ∀ᶠ N in Filter.atTop, ∫ ω, (Z N ω) ^ 2 ∂(P N) ≤ C * (r N) ^ 2) :
    IsBigOInProbAtTop P Z r := fun ε hε ↦ by
  let C₀ : ℝ := max C 0
  let M : ℝ := Real.sqrt (C₀ / ε) + 1
  refine ⟨M, by positivity, (h_int.and h_bound).mono fun N ⟨hint, hbd⟩ ↦ ?_⟩
  rcases eq_or_ne (r N) 0 with hr0 | hr_ne
  · have hae := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      hint).mp (le_antisymm (by simpa [hr0] using hbd) (integral_nonneg fun _ ↦ sq_nonneg _))
    have hnull : (P N) {ω | M * |r N| < |Z N ω|} = 0 :=
      measure_mono_null (fun ω hω ↦ pow_ne_zero 2 <| abs_pos.mp <| by
        simpa [hr0] using (show M * |r N| < |Z N ω| from hω)) (ae_iff.mp hae)
    simp [Measure.real, hnull, hε.le]
  · set c : ℝ := (M * |r N|) ^ 2
    have hc : 0 < c := by positivity
    have hfin : (P N) {ω | c ≤ (Z N ω) ^ 2} ≠ ∞ := fun htop ↦ by
      have hmul := lt_of_le_of_lt (mul_le_mul_right (measure_mono
        (show {ω | c ≤ (Z N ω) ^ 2} ⊆ {ω | ENNReal.ofReal c ≤ ENNReal.ofReal ((Z N ω) ^ 2)} from
          fun _ hω ↦ ENNReal.ofReal_le_ofReal hω)) _) ((mul_meas_ge_le_lintegral₀
        hint.aemeasurable.ennreal_ofReal (ENNReal.ofReal c)).trans_lt (by
          simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal (sq_nonneg _)] using hint.2))
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at hmul
      exact lt_irrefl _ hmul
    have hsub : {ω | M * |r N| < |Z N ω|} ⊆ {ω | c ≤ (Z N ω) ^ 2} := fun ω hω ↦ by
      simpa [c, sq_abs] using pow_le_pow_left₀ (by positivity)
        (le_of_lt (show M * |r N| < |Z N ω| from hω)) 2
    have h1 : c * (P N).real {ω | M * |r N| < |Z N ω|} ≤ C₀ * (r N) ^ 2 :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub hfin) hc.le).trans
        ((mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          hint c).trans (hbd.trans (by gcongr; exact le_max_left C 0)))
    have hM2 : C₀ ≤ M ^ 2 * ε := (div_le_iff₀ hε).mp <|
      (Real.sq_sqrt (div_nonneg (le_max_right C 0) hε.le)).symm.le.trans
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right zero_le_one) 2)
    have hC₀_le : C₀ * (r N) ^ 2 ≤ ε * c :=
      (mul_le_mul_of_nonneg_right hM2 (sq_nonneg _)).trans_eq (by simp [c, mul_pow, sq_abs]; ring)
    exact le_of_mul_le_mul_left (by linarith) hc

/-- First-moment (Markov) criterion: eventual `L¹` bounds `∫ |Z N| ≤ C * |r N|` imply
`IsBigOInProbAtTop P Z r`. -/
theorem isBigOInProbAtTop_of_first_moment {C : ℝ}
    (h_int : ∀ᶠ N in Filter.atTop, Integrable (fun ω ↦ |Z N ω|) (P N))
    (h_bound : ∀ᶠ N in Filter.atTop, ∫ ω, |Z N ω| ∂(P N) ≤ C * |r N|) :
    IsBigOInProbAtTop P Z r := fun ε hε ↦ by
  let C₀ : ℝ := max C 0
  let M : ℝ := C₀ / ε + 1
  refine ⟨M, by positivity, (h_int.and h_bound).mono fun N ⟨hint, hbd⟩ ↦ ?_⟩
  rcases eq_or_ne (r N) 0 with hr0 | hr_ne
  · have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hint).mp
      (le_antisymm (by simpa [hr0] using hbd) (integral_nonneg fun _ ↦ abs_nonneg _))
    have hnull : (P N) {ω | M * |r N| < |Z N ω|} = 0 :=
      measure_mono_null (fun ω hω ↦ ne_of_gt <| by
        simpa [hr0] using (show M * |r N| < |Z N ω| from hω)) (ae_iff.mp hae)
    simp [Measure.real, hnull, hε.le]
  · set c : ℝ := M * |r N|
    have hc : 0 < c := by positivity
    have hfin : (P N) {ω | c ≤ |Z N ω|} ≠ ∞ := fun htop ↦ by
      have hmul := lt_of_le_of_lt (mul_le_mul_right (measure_mono
        (show {ω | c ≤ |Z N ω|} ⊆ {ω | ENNReal.ofReal c ≤ ENNReal.ofReal |Z N ω|} from
          fun _ hω ↦ ENNReal.ofReal_le_ofReal hω)) _) ((mul_meas_ge_le_lintegral₀
        hint.aemeasurable.ennreal_ofReal (ENNReal.ofReal c)).trans_lt (by
          simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal (abs_nonneg _)] using hint.2))
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at hmul
      exact lt_irrefl _ hmul
    have hsub : {ω | M * |r N| < |Z N ω|} ⊆ {ω | c ≤ |Z N ω|} :=
      fun _ hω ↦ le_of_lt (show c < |Z N _| from hω)
    have h1 : c * (P N).real {ω | M * |r N| < |Z N ω|} ≤ C₀ * |r N| :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub hfin) hc.le).trans
        ((mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          hint c).trans (hbd.trans (by gcongr; exact le_max_left C 0)))
    have hM_le : C₀ ≤ M * ε := (div_le_iff₀ hε).mp (by dsimp [M]; linarith)
    have hC₀_le : C₀ * |r N| ≤ ε * c :=
      (mul_le_mul_of_nonneg_right hM_le (abs_nonneg _)).trans_eq (by dsimp [c]; ring)
    exact le_of_mul_le_mul_left (by linarith) hc

/-- If `Z = O_P(r)` and `r N → 0`, then for every threshold `δ > 0`, the tail probability
`(P N).real {ω | δ ≤ |Z N ω|}` converges to `0`. -/
theorem IsBigOInProbAtTop.tendsto_measureReal_zero [∀ N, IsFiniteMeasure (P N)]
    (hZ : IsBigOInProbAtTop P Z r) (hr : Tendsto r Filter.atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N ↦ (P N).real {ω | δ ≤ |Z N ω|}) Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM, htail⟩ := hZ (ε / 2) (half_pos hε)
  have hr_lt : ∀ᶠ N in Filter.atTop, |r N| < δ / M := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hr (δ / M) (div_pos hδ hM)
  refine (htail.and hr_lt).mono fun N ⟨htN, hrN⟩ ↦ ?_
  have hMr : M * |r N| < δ := (lt_div_iff₀' hM).mp hrN
  have hle : (P N).real {ω | δ ≤ |Z N ω|} ≤ ε / 2 :=
    (measureReal_mono fun ω hω ↦ hMr.trans_le (show δ ≤ |Z N ω| from hω)).trans htN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith

/-- High-probability domination: if `Y = O_P(r)`, the complement of an event sequence `E N` has
vanishing real measure, and `|Z N ω| ≤ C * |Y N ω|` on `E N` eventually, then `Z = O_P(r)`. -/
theorem IsBigOInProbAtTop.of_eventually_le_on_event [∀ N, IsFiniteMeasure (P N)]
    (hY : IsBigOInProbAtTop P Y r) {E : ∀ N : ℕ, Set (Ω N)}
    (hE : Tendsto (fun N ↦ (P N).real (E N)ᶜ) Filter.atTop (𝓝 0))
    {C : ℝ} (hdom : ∀ᶠ N in Filter.atTop, ∀ ω ∈ E N, |Z N ω| ≤ C * |Y N ω|) :
    IsBigOInProbAtTop P Z r := fun ε hε ↦ by
  obtain ⟨M, hM, htail⟩ := hY (ε / 2) (half_pos hε)
  let K : ℝ := max C 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hEc : ∀ᶠ N in Filter.atTop, (P N).real (E N)ᶜ ≤ ε / 2 := by
    refine (Metric.tendsto_nhds.mp hE (ε / 2) (half_pos hε)).mono fun N hN ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hN
    exact hN.le
  refine ⟨K * M, mul_pos hK hM, (htail.and (hEc.and hdom)).mono fun N ⟨htN, hEcN, hdN⟩ ↦ ?_⟩
  have hsub : {ω | K * M * |r N| < |Z N ω|} ⊆ (E N)ᶜ ∪ {ω | M * |r N| < |Y N ω|} := fun ω hω ↦ by
    by_cases hmem : ω ∈ E N
    · right
      have h1 : |Z N ω| ≤ K * |Y N ω| :=
        (hdN ω hmem).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (abs_nonneg _))
      have h2 : K * (M * |r N|) < K * |Y N ω| :=
        lt_of_lt_of_le (by simpa only [mul_assoc] using
          (show K * M * |r N| < |Z N ω| from hω)) h1
      exact lt_of_mul_lt_mul_left h2 hK.le
    · exact Or.inl hmem
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add hEcN htN).trans_eq (add_halves ε)))

/-- Convergence in measure on a fixed finite measure space `(Ω₀, P₀)`: if `Z_N - L = O_P(r_N)` and
`r_N → 0`, then `Z_N` converges in measure to the constant `L`. -/
theorem IsBigOInProbAtTop.tendstoInMeasure {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsFiniteMeasure P₀] {Z₀ : ℕ → Ω₀ → ℝ} {L : ℝ} {r : ℕ → ℝ}
    (hZ : IsBigOInProbAtTop (fun _ ↦ P₀) (fun N ω ↦ Z₀ N ω - L) r)
    (hr : Tendsto r Filter.atTop (𝓝 0)) :
    MeasureTheory.TendstoInMeasure P₀ Z₀ Filter.atTop (fun _ ↦ L) := by
  rw [MeasureTheory.tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  simpa only [Real.norm_eq_abs] using hZ.tendsto_measureReal_zero hr hε

/-- Bridge from uniform `ProbabilityTheory.IsBigOInProbability` on a tail `{N : ℕ // N₀ ≤ N}` to
`IsBigOInProbAtTop`. -/
theorem IsBigOInProbAtTop.of_isBigOInProbability {N₀ : ℕ}
    (h : ProbabilityTheory.IsBigOInProbability
      (fun k : {N : ℕ // N₀ ≤ N} ↦ P k.1)
      (fun k : {N : ℕ // N₀ ≤ N} ↦ Z k.1)
      (fun k : {N : ℕ // N₀ ≤ N} ↦ r k.1)) :
    IsBigOInProbAtTop P Z r := fun ε hε ↦ by
  obtain ⟨M, hM, htail⟩ := h ε hε
  exact ⟨M, hM, Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ htail ⟨N, hN⟩⟩⟩

end BigOInProbAtTop

/-! ## Part 2: Oriented 1-Skeleton, Empirical Kernel Masses, and Cochain Inner Products -/

section OrientedCochainInner

/-- An oriented edge set `E₁ ⊆ Fin N × Fin N` of an undirected graph `G : SimpleGraph (Fin N)`
chooses exactly one directed pair `(i, j)` or `(j, i)` for every undirected edge `{i, j}` of `G`
and contains no non-edges. -/
def IsEdgeOrientation {N : ℕ} (G : SimpleGraph (Fin N)) (E₁ : Finset (Fin N × Fin N)) : Prop :=
  (∀ e ∈ E₁, G.Adj e.1 e.2) ∧
    ∀ i j : Fin N, G.Adj i j → ((i, j) ∈ E₁ ∧ (j, i) ∉ E₁) ∨ ((j, i) ∈ E₁ ∧ (i, j) ∉ E₁)

/-- Definitional characterization of `IsEdgeOrientation`. -/
theorem isEdgeOrientation_def {N : ℕ} (G : SimpleGraph (Fin N)) (E₁ : Finset (Fin N × Fin N)) :
    IsEdgeOrientation G E₁ ↔
      (∀ e ∈ E₁, G.Adj e.1 e.2) ∧
        ∀ i j : Fin N, G.Adj i j →
          ((i, j) ∈ E₁ ∧ (j, i) ∉ E₁) ∨ ((j, i) ∈ E₁ ∧ (i, j) ∉ E₁) := Iff.rfl

/-- A graph `G` on `Fin N` covers the support of `K` on the point cloud `x` if every distinct pair
of indices `(i, j)` with `K (x i) (x j) ≠ 0` is adjacent in `G`. -/
def CoversKernelSupport {N : ℕ} {M : Type*} (K : M → M → ℝ) (x : Fin N → M)
    (G : SimpleGraph (Fin N)) : Prop :=
  ∀ i j : Fin N, i ≠ j → K (x i) (x j) ≠ 0 → G.Adj i j

/-- Definitional characterization of `CoversKernelSupport`. -/
theorem coversKernelSupport_def {N : ℕ} {M : Type*} (K : M → M → ℝ) (x : Fin N → M)
    (G : SimpleGraph (Fin N)) :
    CoversKernelSupport K x G ↔ ∀ i j : Fin N, i ≠ j → K (x i) (x j) ≠ 0 → G.Adj i j := Iff.rfl

private lemma sum_filter_ne_eq_sum_erase {N : ℕ} (F : Fin N → Fin N → ℝ) :
    ∑ e ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2), F e.1 e.2 =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, F i j := by
  rw [← Finset.univ_product_univ, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp [ne_comm]

/-- For any symmetric pair function `F : Fin N → Fin N → ℝ`, twice the sum over strictly ordered
pairs `i < j` equals the full off-diagonal double sum `∑ i, ∑ j ≠ i, F i j`. -/
theorem two_mul_sum_lt_eq_sum_offDiag {N : ℕ} {F : Fin N → Fin N → ℝ}
    (hF_symm : ∀ i j : Fin N, F j i = F i j) :
    2 * ∑ e ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2), F e.1 e.2 =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, F i j := by
  let S_lt := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2)
  let S_gt := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.2 < p.1)
  let S_ne := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2)
  have hdisj : Disjoint S_lt S_gt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact lt_asymm hp1 hp2
  have hunion : S_lt ∪ S_gt = S_ne := by
    ext p
    simp only [S_lt, S_gt, S_ne, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ne_iff_lt_or_gt.symm
  have himg : S_lt.image Prod.swap = S_gt := by
    ext ⟨a, b⟩
    simp only [S_lt, S_gt, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    exact ⟨fun ⟨u, v, huv, hu, hv⟩ ↦ by subst hu hv; exact huv, fun hba ↦ ⟨b, a, hba, rfl, rfl⟩⟩
  have hswap_sum : ∑ e ∈ S_gt, F e.1 e.2 = ∑ e ∈ S_lt, F e.1 e.2 := by
    rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ Prod.swap_injective h)]
    exact Finset.sum_congr rfl fun e _ ↦ hF_symm e.1 e.2
  rw [← sum_filter_ne_eq_sum_erase F]
  change 2 * ∑ e ∈ S_lt, F e.1 e.2 = ∑ e ∈ S_ne, F e.1 e.2
  rw [← hunion, Finset.sum_union hdisj, hswap_sum]
  ring

/-- Factor-2 orientation-independence identity: for any edge orientation `E₁` of `G` and any
symmetric function `F : Fin N → Fin N → ℝ` vanishing on off-diagonal non-edges of `G`, twice the
oriented edge sum equals the full off-diagonal sum `∑ i, ∑ j ≠ i, F i j`. -/
theorem two_mul_sum_oriented_eq_sum_offDiag {N : ℕ} {G : SimpleGraph (Fin N)}
    {E₁ : Finset (Fin N × Fin N)} (hE : IsEdgeOrientation G E₁) {F : Fin N → Fin N → ℝ}
    (hF_symm : ∀ i j : Fin N, F j i = F i j)
    (hF_off : ∀ i j : Fin N, i ≠ j → ¬ G.Adj i j → F i j = 0) :
    2 * ∑ e ∈ E₁, F e.1 e.2 = ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, F i j := by
  classical
  let E_opp : Finset (Fin N × Fin N) := E₁.image Prod.swap
  let A : Finset (Fin N × Fin N) :=
    (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ G.Adj p.1 p.2)
  let S_ne : Finset (Fin N × Fin N) :=
    (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2)
  have hdisj : Disjoint E₁ E_opp := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ hij hswap
    simp only [E_opp, Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq] at hswap
    obtain ⟨u, v, huv, rfl, rfl⟩ := hswap
    rcases hE.2 u v (hE.1 (u, v) huv) with ⟨_, hn⟩ | ⟨_, hn⟩
    · exact hn hij
    · exact hn huv
  have hunion : E₁ ∪ E_opp = A := by
    ext ⟨i, j⟩
    simp only [E_opp, A, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    refine ⟨?_, fun hadj ↦ ?_⟩
    · rintro (hij | ⟨u, v, huv, rfl, rfl⟩)
      · exact hE.1 (i, j) hij
      · exact (hE.1 (u, v) huv).symm
    · rcases hE.2 i j hadj with ⟨hij, _⟩ | ⟨hji, _⟩
      · exact Or.inl hij
      · exact Or.inr ⟨j, i, hji, rfl, rfl⟩
  have hswap_sum : ∑ e ∈ E_opp, F e.1 e.2 = ∑ e ∈ E₁, F e.1 e.2 := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Prod.swap_injective h)]
    exact Finset.sum_congr rfl fun e _ ↦ hF_symm e.1 e.2
  have hA_sub : A ⊆ S_ne := fun p hp ↦ by
    simp only [A, S_ne, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp.ne
  have hA_eq_ne : ∑ e ∈ A, F e.1 e.2 = ∑ e ∈ S_ne, F e.1 e.2 := by
    refine Finset.sum_subset hA_sub fun p hp_ne hp_notA ↦ ?_
    simp only [S_ne, Finset.mem_filter, Finset.mem_univ, true_and] at hp_ne
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hp_notA
    exact hF_off p.1 p.2 hp_ne hp_notA
  rw [← sum_filter_ne_eq_sum_erase F]
  change 2 * ∑ e ∈ E₁, F e.1 e.2 = ∑ e ∈ S_ne, F e.1 e.2
  rw [← hA_eq_ne, ← hunion, Finset.sum_union hdisj, hswap_sum]
  ring

/-- Half-sum form of the oriented off-diagonal summation identity. -/
theorem sum_oriented_eq_half_sum_offDiag {N : ℕ} {G : SimpleGraph (Fin N)}
    {E₁ : Finset (Fin N × Fin N)} (hE : IsEdgeOrientation G E₁) {F : Fin N → Fin N → ℝ}
    (hF_symm : ∀ i j : Fin N, F j i = F i j)
    (hF_off : ∀ i j : Fin N, i ≠ j → ¬ G.Adj i j → F i j = 0) :
    ∑ e ∈ E₁, F e.1 e.2 = (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, F i j := by
  linarith [two_mul_sum_oriented_eq_sum_offDiag hE hF_symm hF_off]

/-- Under `IsEdgeOrientation G E₁`, summing a symmetric function vanishing off `G` over `E₁` agrees
with summing over all strictly ordered index pairs `i < j`. -/
theorem sum_oriented_eq_sum_lt {N : ℕ} {G : SimpleGraph (Fin N)}
    {E₁ : Finset (Fin N × Fin N)} (hE : IsEdgeOrientation G E₁) {F : Fin N → Fin N → ℝ}
    (hF_symm : ∀ i j : Fin N, F j i = F i j)
    (hF_off : ∀ i j : Fin N, i ≠ j → ¬ G.Adj i j → F i j = 0) :
    ∑ e ∈ E₁, F e.1 e.2 =
      ∑ e ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2), F e.1 e.2 := by
  linarith [two_mul_sum_oriented_eq_sum_offDiag hE hF_symm hF_off,
    two_mul_sum_lt_eq_sum_offDiag hF_symm]

/-- Empirical leave-one-out kernel mass `q_i = ∑ l ≠ i, K (x i) (x l)` at sample index `i`. -/
noncomputable def empiricalKernelMass {M : Type*} {N : ℕ} (K : M → M → ℝ) (x : Fin N → M)
    (i : Fin N) : ℝ :=
  ∑ l ∈ Finset.univ.erase i, K (x i) (x l)

/-- Unapplied definitional equation for `empiricalKernelMass`. -/
theorem empiricalKernelMass_def {M : Type*} {N : ℕ} (K : M → M → ℝ) (x : Fin N → M) :
    empiricalKernelMass K x = fun i ↦ ∑ l ∈ Finset.univ.erase i, K (x i) (x l) := by rfl

/-- Pointwise evaluation of `empiricalKernelMass`. -/
@[simp]
theorem empiricalKernelMass_apply {M : Type*} {N : ℕ} (K : M → M → ℝ) (x : Fin N → M) (i : Fin N) :
    empiricalKernelMass K x i = ∑ l ∈ Finset.univ.erase i, K (x i) (x l) := by rfl

/-- Nonnegativity of `empiricalKernelMass` for a nonnegative kernel `K`. -/
theorem empiricalKernelMass_nonneg {M : Type*} {N : ℕ} {K : M → M → ℝ}
    (hK : ∀ u v, 0 ≤ K u v) (x : Fin N → M) (i : Fin N) :
    0 ≤ empiricalKernelMass K x i :=
  Finset.sum_nonneg fun l _ ↦ hK (x i) (x l)

/-- On the strict support of a nonnegative kernel `K`, `empiricalKernelMass K x i` is strictly
positive for every distinct index `j ≠ i` with `0 < K (x i) (x j)`. -/
theorem empiricalKernelMass_pos_of_pos {M : Type*} {N : ℕ} {K : M → M → ℝ}
    (hK : ∀ u v, 0 ≤ K u v) {x : Fin N → M} {i j : Fin N} (hij : i ≠ j)
    (hpos : 0 < K (x i) (x j)) :
    0 < empiricalKernelMass K x i := by
  have hj : j ∈ (Finset.univ : Finset (Fin N)).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (fun l _ ↦ hK (x i) (x l)) hj)

/-- Normalized density-corrected discrete edge weight `w_e` on a directed pair `e = (i, j)`. -/
noncomputable def discreteEdgeWeight {M : Type*} {N : ℕ} (normConst : ℝ) (K : M → M → ℝ)
    (x : Fin N → M) (e : Fin N × Fin N) : ℝ :=
  if 0 < K (x e.1) (x e.2) then
    (2 * normConst) *
      (K (x e.1) (x e.2) / (empiricalKernelMass K x e.1 * empiricalKernelMass K x e.2))
  else 0

/-- Unapplied definitional equation for `discreteEdgeWeight`. -/
theorem discreteEdgeWeight_def {M : Type*} {N : ℕ} (normConst : ℝ) (K : M → M → ℝ)
    (x : Fin N → M) :
    discreteEdgeWeight normConst K x = fun e ↦
      if 0 < K (x e.1) (x e.2) then
        (2 * normConst) *
          (K (x e.1) (x e.2) / (empiricalKernelMass K x e.1 * empiricalKernelMass K x e.2))
      else 0 := by rfl

/-- Pointwise evaluation of `discreteEdgeWeight`. -/
@[simp]
theorem discreteEdgeWeight_apply {M : Type*} {N : ℕ} (normConst : ℝ) (K : M → M → ℝ)
    (x : Fin N → M) (e : Fin N × Fin N) :
    discreteEdgeWeight normConst K x e =
      if 0 < K (x e.1) (x e.2) then
        (2 * normConst) *
          (K (x e.1) (x e.2) / (empiricalKernelMass K x e.1 * empiricalKernelMass K x e.2))
      else 0 := by rfl

/-- Empirical weighted 1-cochain inner product `⟨c, c'⟩_M = ∑ e ∈ E₁, w_e * (c e * c' e)` over an
oriented edge set `E₁`. -/
noncomputable def discreteCochainInner {M : Type*} {N : ℕ} (normConst : ℝ) (K : M → M → ℝ)
    (x : Fin N → M) (E₁ : Finset (Fin N × Fin N)) (c c' : Fin N × Fin N → ℝ) : ℝ :=
  ∑ e ∈ E₁, discreteEdgeWeight normConst K x e * (c e * c' e)

/-- Unapplied definitional equation for `discreteCochainInner`. -/
theorem discreteCochainInner_def {M : Type*} {N : ℕ} (normConst : ℝ) (K : M → M → ℝ)
    (x : Fin N → M) (E₁ : Finset (Fin N × Fin N)) :
    discreteCochainInner normConst K x E₁ =
      fun c c' ↦ ∑ e ∈ E₁, discreteEdgeWeight normConst K x e * (c e * c' e) := by rfl

/-- Pointwise evaluation of `discreteCochainInner`. -/
@[simp]
theorem discreteCochainInner_apply {M : Type*} {N : ℕ} (normConst : ℝ) (K : M → M → ℝ)
    (x : Fin N → M) (E₁ : Finset (Fin N × Fin N)) (c c' : Fin N × Fin N → ℝ) :
    discreteCochainInner normConst K x E₁ c c' =
      ∑ e ∈ E₁, discreteEdgeWeight normConst K x e * (c e * c' e) := by rfl

/-- Orientation-independent off-diagonal representation of `discreteCochainInner` for antisymmetric
pair observables `a, b` when `E₁` orients a graph `G` covering the support of a symmetric kernel
`K`. -/
theorem discreteCochainInner_eq_offDiag {M : Type*} {N : ℕ} {G : SimpleGraph (Fin N)}
    {E₁ : Finset (Fin N × Fin N)} (normConst : ℝ) {K a b : M → M → ℝ} {x : Fin N → M}
    (hE : IsEdgeOrientation G E₁) (hcov : CoversKernelSupport K x G)
    (hK_symm : ∀ u v, K v u = K u v)
    (ha_anti : ∀ u v, a v u = -a u v) (hb_anti : ∀ u v, b v u = -b u v) :
    discreteCochainInner normConst K x E₁
        (fun e ↦ a (x e.1) (x e.2)) (fun e ↦ b (x e.1) (x e.2)) =
      normConst * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        (if 0 < K (x i) (x j) then
          K (x i) (x j) / (empiricalKernelMass K x i * empiricalKernelMass K x j)
        else 0) * (a (x i) (x j) * b (x i) (x j)) := by
  let F : Fin N → Fin N → ℝ := fun i j ↦
    discreteEdgeWeight normConst K x (i, j) * (a (x i) (x j) * b (x i) (x j))
  have hF_symm : ∀ i j : Fin N, F j i = F i j := fun i j ↦ by
    dsimp only [F, discreteEdgeWeight]
    rw [hK_symm (x i) (x j), ha_anti (x i) (x j), hb_anti (x i) (x j), neg_mul_neg,
      mul_comm (empiricalKernelMass K x j) (empiricalKernelMass K x i)]
  have hF_off : ∀ i j : Fin N, i ≠ j → ¬ G.Adj i j → F i j = 0 := fun i j hij hnot ↦ by
    have hK0 : K (x i) (x j) = 0 := by
      by_contra hne
      exact hnot (hcov i j hij hne)
    dsimp only [F, discreteEdgeWeight]
    simp [hK0]
  have hhalf := sum_oriented_eq_half_sum_offDiag hE hF_symm hF_off
  rw [discreteCochainInner_apply]
  change ∑ e ∈ E₁, F e.1 e.2 = _
  rw [hhalf, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [F, discreteEdgeWeight]
  split_ifs <;> ring

/-- Scaled empirical reciprocal `r_i = N / q_i` (with value `0` when `q_i ≤ 0`). -/
noncomputable def empiricalReciprocal {M : Type*} {N : ℕ} (K : M → M → ℝ) (x : Fin N → M)
    (i : Fin N) : ℝ :=
  if 0 < empiricalKernelMass K x i then (N : ℝ) / empiricalKernelMass K x i else 0

/-- Unapplied definitional equation for `empiricalReciprocal`. -/
theorem empiricalReciprocal_def {M : Type*} {N : ℕ} (K : M → M → ℝ) (x : Fin N → M) :
    empiricalReciprocal K x =
      fun i ↦ if 0 < empiricalKernelMass K x i then (N : ℝ) / empiricalKernelMass K x i else 0 :=
  by rfl

/-- Pointwise evaluation of `empiricalReciprocal`. -/
@[simp]
theorem empiricalReciprocal_apply {M : Type*} {N : ℕ} (K : M → M → ℝ) (x : Fin N → M) (i : Fin N) :
    empiricalReciprocal K x i =
      if 0 < empiricalKernelMass K x i then (N : ℝ) / empiricalKernelMass K x i else 0 := by rfl

/-- Nonnegativity of `empiricalReciprocal`. -/
theorem empiricalReciprocal_nonneg {M : Type*} {N : ℕ} (K : M → M → ℝ) (x : Fin N → M) (i : Fin N) :
    0 ≤ empiricalReciprocal K x i := by
  rw [empiricalReciprocal_apply]
  split_ifs with h
  · exact div_nonneg (Nat.cast_nonneg N) h.le
  · exact le_rfl

/-- For any symmetric nonnegative kernel `K`, `N ≥ 1`, and distinct indices `i ≠ j`, the guarded
empirical ratio `(if 0 < K(x_i, x_j) then K(x_i, x_j) / (q_i q_j) else 0)` equals
`(K(x_i, x_j) / N^2) * (r_i * r_j)`. -/
theorem kernel_div_empiricalKernelMass_eq_mul_empiricalReciprocal {M : Type*} {N : ℕ} (hN : 1 ≤ N)
    {K : M → M → ℝ} (hK_symm : ∀ u v, K v u = K u v) (hK_nonneg : ∀ u v, 0 ≤ K u v)
    (x : Fin N → M) {i j : Fin N} (hij : i ≠ j) :
    (if 0 < K (x i) (x j) then
      K (x i) (x j) / (empiricalKernelMass K x i * empiricalKernelMass K x j)
    else 0) =
      (K (x i) (x j) / (N : ℝ) ^ 2) *
        (empiricalReciprocal K x i * empiricalReciprocal K x j) := by
  by_cases hpos : 0 < K (x i) (x j)
  · have hqi : 0 < empiricalKernelMass K x i :=
      empiricalKernelMass_pos_of_pos hK_nonneg hij hpos
    have hpos_ji : 0 < K (x j) (x i) := by rwa [hK_symm]
    have hqj : 0 < empiricalKernelMass K x j :=
      empiricalKernelMass_pos_of_pos hK_nonneg hij.symm hpos_ji
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h, empiricalReciprocal_apply,
      empiricalReciprocal_apply, ite_eq_left_iff.mpr fun h ↦ absurd hqi h,
      ite_eq_left_iff.mpr fun h ↦ absurd hqj h]
    field_simp [hN_ne, hqi.ne', hqj.ne']
  · have hzero : K (x i) (x j) = 0 :=
      le_antisymm (not_lt.mp hpos) (hK_nonneg (x i) (x j))
    simp [hzero]

end OrientedCochainInner

end Papers.arxiv_2607_08230
