module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madison Carlton, Ross McVinish, "Lorenz and
   convex ordering of parasite burden distributions with density-dependent deaths",
   arXiv:2607.21931, https://arxiv.org/abs/2607.21931. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ConvexOrder.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Parasite Burden Model, Mean Parametrisation, and Parametric Families

This module formalizes Section 1 and Section 2.1 of Madison Carlton and Ross McVinish,
"Lorenz and convex ordering of parasite burden distributions with density-dependent deaths"
(`arXiv:2607.21931`):

1. **Parasite death-rate predicates**:
   * `Papers.arxiv_2607_21931.IsPositiveDensityDependent`: positive density dependence
     `0 < σ(1)` and `σ(m) ≤ σ(m + 1)` for all `m ≥ 1`.
   * `Papers.arxiv_2607_21931.IsAdmissibleDeathRate`: positive death rates `σ(m) > 0` for
     `m ≥ 1` with `m ↦ m * σ(m)` non-decreasing and tending to `∞`, covering both positive
     density-dependent rates and Conway–Maxwell–Poisson death rates `σ(m) = m ^ (ν - 1)` for all
     `ν > 0`.
2. **Stationary parasite burden distribution**:
   * `Papers.arxiv_2607_21931.deathProd`, `Papers.arxiv_2607_21931.burdenWeight`,
     `Papers.arxiv_2607_21931.normConst`, `Papers.arxiv_2607_21931.burdenPMF`,
     `Papers.arxiv_2607_21931.burdenMeasure`, and
     `Papers.arxiv_2607_21931.burdenRealMeasure`: the stationary distribution on `ℕ` and its
     real pushforward, together with summability, probability measure, and finite first moment
     properties.
3. **Mean parametrisation**:
   * `Papers.arxiv_2607_21931.burdenMean`, `Papers.arxiv_2607_21931.bijOn_burdenMean`,
     `Papers.arxiv_2607_21931.invRate`, `Papers.arxiv_2607_21931.burdenMeanMeasure`, and
     `Papers.arxiv_2607_21931.burdenMeanRealMeasure`: strict monotonicity, continuity, boundary
     limits `μ(φ, σ) → 0` as `φ → 0⁺` and `μ(φ, σ) → ∞` as `φ → ∞`, bijectivity onto `(0, ∞)`,
     and the inverse rate `φ(μ, σ)`.
4. **Conway–Maxwell–Poisson and discrete Bessel distributions**:
   * `Papers.arxiv_2607_21931.cmpRate`, `Papers.arxiv_2607_21931.cmpMeasure`,
     `Papers.arxiv_2607_21931.cmpMeanMeasure`, and
     `Papers.arxiv_2607_21931.cmpMeasure_one_eq_poissonMeasure`.
   * `Papers.arxiv_2607_21931.besselRate`, `Papers.arxiv_2607_21931.normConst_besselRate`,
     `Papers.arxiv_2607_21931.burdenPMF_besselRate`,
     `Papers.arxiv_2607_21931.besselMeasure`, and
     `Papers.arxiv_2607_21931.besselMeanMeasure`.

## Source correspondence

* Section 1 (parasite burden model and stationary distribution):
  `IsPositiveDensityDependent`, `IsAdmissibleDeathRate`, `deathProd`, `burdenWeight`,
  `summable_burdenWeight`, `normConst`, `burdenPMF`, `burdenMeasure`, `burdenRealMeasure`.
* Section 1, Example 1 (Conway–Maxwell–Poisson distribution):
  `cmpRate`, `isPositiveDensityDependent_cmpRate`, `isAdmissibleDeathRate_cmpRate`,
  `burdenWeight_cmpRate`, `cmpMeasure`, `cmpRealMeasure`, `cmpMeanMeasure`, `cmpMeanRealMeasure`,
  `cmpMeasure_one_eq_poissonMeasure`.
* Section 1, Example 2 (discrete Bessel distribution):
  `besselRate`, `isPositiveDensityDependent_besselRate`, `isAdmissibleDeathRate_besselRate`,
  `normConst_besselRate`, `burdenPMF_besselRate`, `besselMeasure`, `besselRealMeasure`,
  `besselMeanMeasure`, `besselMeanRealMeasure`.
* Section 2.1 (mean parametrisation bijection):
  `burdenMean`, `burdenMean_le_of_isPositiveDensityDependent`,
  `exists_isPositiveDensityDependent_not_burdenMean_le_mul_exp`, `strictMonoOn_burdenMean`,
  `continuousOn_burdenMean`, `tendsto_burdenMean_nhdsGT_zero`, `sum_range_burdenPMF_div_le`,
  `div_three_lt_burdenMean`, `tendsto_burdenMean_atTop`, `bijOn_burdenMean`, `invRate`,
  `burdenMeanMeasure`, `burdenMeanRealMeasure`.

## Formalization Notes

See `README.md#formalization-notes` (Section 2.1 mean upper bound at `Arxiv_version.tex`,
line 119).
-/

public section

noncomputable section

open MeasureTheory Filter Set Real ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators

namespace Papers.arxiv_2607_21931

/-! ### Parasite death-rate predicates -/

section DeathRates

/-- A parasite death-rate sequence `σ : ℕ → ℝ` exhibits **positive density dependence** if
`0 < σ 1` and `m ↦ σ m` is monotone non-decreasing on `{m : ℕ | 1 ≤ m}`. -/
def IsPositiveDensityDependent (σ : ℕ → ℝ) : Prop :=
  0 < σ 1 ∧ MonotoneOn σ (Set.Ici 1)

/-- Definitional unfolding of `IsPositiveDensityDependent`. -/
lemma isPositiveDensityDependent_def (σ : ℕ → ℝ) :
    IsPositiveDensityDependent σ = (0 < σ 1 ∧ MonotoneOn σ (Set.Ici 1)) := by
  rfl

/-- Characterization of `IsPositiveDensityDependent` in terms of positivity at `1` and
monotonicity on `Set.Ici 1`. -/
@[simp, grind =]
lemma isPositiveDensityDependent_iff {σ : ℕ → ℝ} :
    IsPositiveDensityDependent σ ↔ 0 < σ 1 ∧ MonotoneOn σ (Set.Ici 1) := by
  rfl

/-- If `σ` exhibits positive density dependence, then `0 < σ m` for every `m ≥ 1`. -/
lemma IsPositiveDensityDependent.pos_of_one_le {σ : ℕ → ℝ}
    (hσ : IsPositiveDensityDependent σ) {m : ℕ} (hm : 1 ≤ m) : 0 < σ m :=
  lt_of_lt_of_le hσ.1 (hσ.2 (Set.mem_Ici.mpr le_rfl) hm hm)

/-- If `σ` exhibits positive density dependence, then `σ m ≤ σ (m + 1)` for every `m ≥ 1`. -/
lemma IsPositiveDensityDependent.le_succ {σ : ℕ → ℝ}
    (hσ : IsPositiveDensityDependent σ) {m : ℕ} (hm : 1 ≤ m) : σ m ≤ σ (m + 1) :=
  hσ.2 hm (hm.trans (Nat.le_succ m)) (Nat.le_succ m)

/-- A parasite death-rate sequence `σ : ℕ → ℝ` is **admissible** if `0 < σ m` for all `m ≥ 1`,
the total death rate `m ↦ m * σ m` is monotone non-decreasing on `{m : ℕ | 1 ≤ m}`, and
`m * σ m → ∞` as `m → ∞`. -/
def IsAdmissibleDeathRate (σ : ℕ → ℝ) : Prop :=
  (∀ m, 1 ≤ m → 0 < σ m) ∧
    MonotoneOn (fun m : ℕ ↦ (m : ℝ) * σ m) (Set.Ici 1) ∧
    Tendsto (fun m : ℕ ↦ (m : ℝ) * σ m) atTop atTop

/-- Definitional unfolding of `IsAdmissibleDeathRate`. -/
lemma isAdmissibleDeathRate_def (σ : ℕ → ℝ) :
    IsAdmissibleDeathRate σ =
      ((∀ m, 1 ≤ m → 0 < σ m) ∧
        MonotoneOn (fun m : ℕ ↦ (m : ℝ) * σ m) (Set.Ici 1) ∧
        Tendsto (fun m : ℕ ↦ (m : ℝ) * σ m) atTop atTop) := by
  rfl

/-- Characterization of `IsAdmissibleDeathRate`. -/
@[simp, grind =]
lemma isAdmissibleDeathRate_iff {σ : ℕ → ℝ} :
    IsAdmissibleDeathRate σ ↔
      (∀ m, 1 ≤ m → 0 < σ m) ∧
        MonotoneOn (fun m : ℕ ↦ (m : ℝ) * σ m) (Set.Ici 1) ∧
        Tendsto (fun m : ℕ ↦ (m : ℝ) * σ m) atTop atTop := by
  rfl

/-- An admissible death-rate sequence satisfies `0 < σ m` for all `m ≥ 1`. -/
lemma IsAdmissibleDeathRate.pos_of_one_le {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) {m : ℕ} (hm : 1 ≤ m) : 0 < σ m :=
  hσ.1 m hm

/-- For an admissible death-rate sequence `σ`, `m ↦ m * σ m` is monotone on `Set.Ici 1`. -/
lemma IsAdmissibleDeathRate.monotoneOn_mul {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) : MonotoneOn (fun m : ℕ ↦ (m : ℝ) * σ m) (Set.Ici 1) :=
  hσ.2.1

/-- For an admissible death-rate sequence `σ`, `m * σ m → ∞` as `m → ∞`. -/
lemma IsAdmissibleDeathRate.tendsto_mul_atTop {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) : Tendsto (fun m : ℕ ↦ (m : ℝ) * σ m) atTop atTop :=
  hσ.2.2

/-- Every positive density-dependent death-rate sequence is admissible. -/
theorem IsPositiveDensityDependent.isAdmissibleDeathRate {σ : ℕ → ℝ}
    (hσ : IsPositiveDensityDependent σ) : IsAdmissibleDeathRate σ := by
  refine ⟨fun _ hm ↦ hσ.pos_of_one_le hm, fun a ha b hb hab ↦ ?_, ?_⟩
  · exact mul_le_mul (Nat.cast_le.mpr hab) (hσ.2 ha hb hab)
      (hσ.pos_of_one_le ha).le (Nat.cast_nonneg b)
  · refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop.atTop_mul_const hσ.1)
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact mul_le_mul_of_nonneg_left (hσ.2 (Set.mem_Ici.mpr le_rfl) hm hm) (Nat.cast_nonneg m)

end DeathRates

/-! ### Stationary distribution and measure -/

section StationaryDistribution

/-- Product of per-capita death rates `∏ k ∈ Finset.Icc 1 m, σ k`, equal to `1` for `m = 0`. -/
def deathProd (σ : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 m, σ k

/-- Definitional unfolding of `deathProd`. -/
lemma deathProd_def (σ : ℕ → ℝ) (m : ℕ) :
    deathProd σ m = ∏ k ∈ Finset.Icc 1 m, σ k := by
  rfl

/-- Evaluation formula for `deathProd`. -/
@[grind =]
lemma deathProd_apply (σ : ℕ → ℝ) (m : ℕ) :
    deathProd σ m = ∏ k ∈ Finset.Icc 1 m, σ k := by
  rfl

/-- At `m = 0`, the empty death-rate product equals `1`. -/
@[simp]
lemma deathProd_zero (σ : ℕ → ℝ) : deathProd σ 0 = 1 := by
  simp [deathProd_def]

/-- Recurrence relation `deathProd σ (m + 1) = deathProd σ m * σ (m + 1)`. -/
@[simp]
lemma deathProd_succ (σ : ℕ → ℝ) (m : ℕ) :
    deathProd σ (m + 1) = deathProd σ m * σ (m + 1) := by
  rw [deathProd_def, deathProd_def, ← Order.succ_eq_add_one,
    ← Finset.insert_Icc_right_eq_Icc_succ (by rw [Order.succ_eq_add_one]; omega),
    Finset.prod_insert (by simp), mul_comm]

/-- For an admissible death-rate sequence `σ`, `deathProd σ m > 0` for all `m : ℕ`. -/
lemma deathProd_pos {σ : ℕ → ℝ} (hσ : IsAdmissibleDeathRate σ) (m : ℕ) :
    0 < deathProd σ m := by
  rw [deathProd_def]
  exact Finset.prod_pos fun k hk ↦ hσ.pos_of_one_le (Finset.mem_Icc.mp hk).1

/-- Under positive density dependence, `σ 1 ^ m ≤ deathProd σ m` for all `m : ℕ`. -/
lemma pow_le_deathProd_of_isPositiveDensityDependent {σ : ℕ → ℝ}
    (hσ : IsPositiveDensityDependent σ) (m : ℕ) : σ 1 ^ m ≤ deathProd σ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, deathProd_succ]
    exact mul_le_mul ih (hσ.2 (Set.mem_Ici.mpr le_rfl) (Nat.le_add_left 1 m) (Nat.le_add_left 1 m))
      hσ.1.le (deathProd_pos hσ.isAdmissibleDeathRate m).le

/-- Unnormalised stationary weight `φ ^ m / (m! * ∏ k = 1..m, σ k)` at parasite burden `m`. -/
def burdenWeight (φ : ℝ) (σ : ℕ → ℝ) (m : ℕ) : ℝ :=
  φ ^ m / ((m.factorial : ℝ) * deathProd σ m)

/-- Definitional unfolding of `burdenWeight`. -/
lemma burdenWeight_def (φ : ℝ) (σ : ℕ → ℝ) :
    burdenWeight φ σ = fun m ↦ φ ^ m / ((m.factorial : ℝ) * deathProd σ m) := by
  rfl

/-- Evaluation formula for `burdenWeight`. -/
@[simp, grind =]
lemma burdenWeight_apply (φ : ℝ) (σ : ℕ → ℝ) (m : ℕ) :
    burdenWeight φ σ m = φ ^ m / ((m.factorial : ℝ) * deathProd σ m) := by
  rfl

/-- At `m = 0`, the unnormalised stationary weight equals `1`. -/
lemma burdenWeight_zero (φ : ℝ) (σ : ℕ → ℝ) : burdenWeight φ σ 0 = 1 := by
  simp

/-- One-step recurrence for `burdenWeight`. -/
lemma burdenWeight_succ (φ : ℝ) (σ : ℕ → ℝ) (m : ℕ) :
    burdenWeight φ σ (m + 1) =
      burdenWeight φ σ m * (φ / (((m + 1 : ℕ) : ℝ) * σ (m + 1))) := by
  rw [burdenWeight_apply, burdenWeight_apply, pow_succ, Nat.factorial_succ,
    Nat.cast_mul, deathProd_succ]
  have h : (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) * (deathProd σ m * σ (m + 1)) =
      ((m.factorial : ℝ) * deathProd σ m) * (((m + 1 : ℕ) : ℝ) * σ (m + 1)) := by
    ring
  rw [h, div_mul_div_comm]

/-- For `φ ≥ 0` and an admissible death-rate sequence `σ`, `burdenWeight φ σ m ≥ 0`. -/
lemma burdenWeight_nonneg {φ : ℝ} (hφ : 0 ≤ φ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) (m : ℕ) : 0 ≤ burdenWeight φ σ m := by
  rw [burdenWeight_apply]
  have hden : 0 < (m.factorial : ℝ) * deathProd σ m :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) (deathProd_pos hσ m)
  exact div_nonneg (pow_nonneg hφ m) hden.le

/-- For `φ > 0` and an admissible death-rate sequence `σ`, `burdenWeight φ σ m > 0`. -/
lemma burdenWeight_pos {φ : ℝ} (hφ : 0 < φ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) (m : ℕ) : 0 < burdenWeight φ σ m := by
  rw [burdenWeight_apply]
  have hden : 0 < (m.factorial : ℝ) * deathProd σ m :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) (deathProd_pos hσ m)
  exact div_pos (pow_pos hφ m) hden

/-- Under positive density dependence, `burdenWeight φ σ m ≤ φ ^ m / (m! * σ 1 ^ m)`. -/
lemma burdenWeight_le_of_isPositiveDensityDependent {φ : ℝ} (hφ : 0 ≤ φ) {σ : ℕ → ℝ}
    (hσ : IsPositiveDensityDependent σ) (m : ℕ) :
    burdenWeight φ σ m ≤ φ ^ m / ((m.factorial : ℝ) * σ 1 ^ m) := by
  rw [burdenWeight_apply]
  have hden : 0 < (m.factorial : ℝ) * σ 1 ^ m :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) (pow_pos hσ.1 m)
  refine div_le_div_of_nonneg_left (pow_nonneg hφ m) hden ?_
  exact mul_le_mul_of_nonneg_left (pow_le_deathProd_of_isPositiveDensityDependent hσ m)
    (Nat.cast_nonneg m.factorial)

private lemma summable_of_le_half_mul {f : ℕ → ℝ} (hf0 : ∀ m, 0 ≤ f m)
    (hstep : ∃ N : ℕ, ∀ m ≥ N, f (m + 1) ≤ (1 / 2 : ℝ) * f m) : Summable f := by
  obtain ⟨N, hN⟩ := hstep
  have hle : ∀ k : ℕ, f (k + N) ≤ f N * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc f ((k + 1) + N)
          = f ((k + N) + 1) := by ring_nf
        _ ≤ (1 / 2 : ℝ) * f (k + N) := hN (k + N) (Nat.le_add_left N k)
        _ ≤ (1 / 2 : ℝ) * (f N * (1 / 2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = f N * (1 / 2 : ℝ) ^ (k + 1) := by ring
  have hgeom : Summable (fun k : ℕ ↦ f N * (1 / 2 : ℝ) ^ k) :=
    summable_geometric_two.mul_left (f N)
  have hshift : Summable (fun k : ℕ ↦ f (k + N)) :=
    Summable.of_nonneg_of_le (fun k ↦ hf0 (k + N)) hle hgeom
  exact (summable_nat_add_iff N).mp hshift

/-- For `φ ≥ 0` and an admissible death-rate sequence `σ`, `burdenWeight φ σ` is summable. -/
theorem summable_burdenWeight {φ : ℝ} (hφ : 0 ≤ φ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) : Summable (fun m : ℕ ↦ burdenWeight φ σ m) := by
  refine summable_of_le_half_mul (burdenWeight_nonneg hφ hσ) ?_
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hσ.tendsto_mul_atTop (2 * (φ + 1))
  refine ⟨N, fun m hm ↦ ?_⟩
  have hmul : 2 * (φ + 1) ≤ ((m + 1 : ℕ) : ℝ) * σ (m + 1) := hN (m + 1) (by omega)
  have hpos : 0 < ((m + 1 : ℕ) : ℝ) * σ (m + 1) := by linarith
  have hdiv : φ / (((m + 1 : ℕ) : ℝ) * σ (m + 1)) ≤ 1 / 2 := by
    rw [div_le_iff₀ hpos]
    linarith
  rw [burdenWeight_succ]
  calc burdenWeight φ σ m * (φ / (((m + 1 : ℕ) : ℝ) * σ (m + 1)))
      ≤ burdenWeight φ σ m * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hdiv (burdenWeight_nonneg hφ hσ m)
    _ = (1 / 2 : ℝ) * burdenWeight φ σ m := mul_comm _ _

/-- Normalising constant `Z(φ, σ) = ∑' m, burdenWeight φ σ m`. -/
def normConst (φ : ℝ) (σ : ℕ → ℝ) : ℝ :=
  ∑' m : ℕ, burdenWeight φ σ m

/-- Definitional unfolding of `normConst`. -/
lemma normConst_def (φ : ℝ) (σ : ℕ → ℝ) :
    normConst φ σ = ∑' m : ℕ, burdenWeight φ σ m := by
  rfl

/-- Evaluation formula for `normConst`. -/
@[grind =]
lemma normConst_apply (φ : ℝ) (σ : ℕ → ℝ) :
    normConst φ σ = ∑' m : ℕ, burdenWeight φ σ m := by
  rfl

/-- For `φ ≥ 0` and an admissible death-rate sequence `σ`, `1 ≤ normConst φ σ`. -/
theorem one_le_normConst {φ : ℝ} (hφ : 0 ≤ φ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) : 1 ≤ normConst φ σ := by
  rw [normConst_def, ← burdenWeight_zero φ σ]
  exact le_hasSum (summable_burdenWeight hφ hσ).hasSum 0
    fun m _ ↦ burdenWeight_nonneg hφ hσ m

/-- For `φ ≥ 0` and an admissible death-rate sequence `σ`, `0 < normConst φ σ`. -/
theorem normConst_pos {φ : ℝ} (hφ : 0 ≤ φ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) : 0 < normConst φ σ :=
  zero_lt_one.trans_le (one_le_normConst hφ hσ)

/-- On `[0, ∞)`, `φ ↦ normConst φ σ` is strictly increasing for any admissible `σ`. -/
theorem strictMonoOn_normConst_Ici {σ : ℕ → ℝ} (hσ : IsAdmissibleDeathRate σ) :
    StrictMonoOn (fun φ ↦ normConst φ σ) (Set.Ici 0) := by
  intro φ₁ hφ₁ φ₂ hφ₂ hφ₁₂
  dsimp only
  rw [normConst_def, normConst_def]
  refine hasSum_lt (i := 1) (fun m ↦ ?_) ?_
    (summable_burdenWeight hφ₁ hσ).hasSum (summable_burdenWeight hφ₂ hσ).hasSum
  · rw [burdenWeight_apply, burdenWeight_apply]
    have hden : 0 < (m.factorial : ℝ) * deathProd σ m :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) (deathProd_pos hσ m)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hφ₁ hφ₁₂.le m) hden.le
  · simp only [burdenWeight_apply, pow_one, Nat.factorial_one, Nat.cast_one, one_mul,
      deathProd_zero, zero_add, deathProd_succ]
    exact div_lt_div_of_pos_right hφ₁₂ (hσ.pos_of_one_le le_rfl)

/-- On `(0, ∞)`, `φ ↦ normConst φ σ` is strictly increasing for any admissible `σ`. -/
theorem strictMonoOn_normConst {σ : ℕ → ℝ} (hσ : IsAdmissibleDeathRate σ) :
    StrictMonoOn (fun φ ↦ normConst φ σ) (Set.Ioi 0) :=
  (strictMonoOn_normConst_Ici hσ).mono Set.Ioi_subset_Ici_self

/-- Stationary probability mass function `π_m(φ, σ) = burdenWeight φ σ m / normConst φ σ`. -/
def burdenPMF (φ : ℝ) (σ : ℕ → ℝ) (m : ℕ) : ℝ :=
  burdenWeight φ σ m / normConst φ σ

/-- Definitional unfolding of `burdenPMF`. -/
lemma burdenPMF_def (φ : ℝ) (σ : ℕ → ℝ) :
    burdenPMF φ σ = fun m ↦ burdenWeight φ σ m / normConst φ σ := by
  rfl

/-- Evaluation formula for `burdenPMF`. -/
@[simp, grind =]
lemma burdenPMF_apply (φ : ℝ) (σ : ℕ → ℝ) (m : ℕ) :
    burdenPMF φ σ m = burdenWeight φ σ m / normConst φ σ := by
  rfl

/-- For `φ ≥ 0` and an admissible death-rate sequence `σ`, `0 ≤ burdenPMF φ σ m`. -/
lemma burdenPMF_nonneg {φ : ℝ} (hφ : 0 ≤ φ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) (m : ℕ) : 0 ≤ burdenPMF φ σ m :=
  div_nonneg (burdenWeight_nonneg hφ hσ m) (normConst_pos hφ hσ).le

/-- For `φ > 0` and an admissible death-rate sequence `σ`, `0 < burdenPMF φ σ m`. -/
lemma burdenPMF_pos {φ : ℝ} (hφ : 0 < φ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) (m : ℕ) : 0 < burdenPMF φ σ m :=
  div_pos (burdenWeight_pos hφ hσ m) (normConst_pos hφ.le hσ)

/-- For `φ ≥ 0` and an admissible death-rate sequence `σ`, `burdenPMF φ σ` sums to `1`. -/
theorem hasSum_burdenPMF {φ : ℝ} (hφ : 0 ≤ φ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) : HasSum (fun m : ℕ ↦ burdenPMF φ σ m) 1 := by
  have hZ : normConst φ σ ≠ 0 := (normConst_pos hφ hσ).ne'
  simpa only [burdenPMF_apply, ← normConst_def, div_self hZ] using
    (summable_burdenWeight hφ hσ).hasSum.div_const (normConst φ σ)

/-- For `φ ≥ 0` and an admissible death-rate sequence `σ`, `burdenPMF φ σ` is summable. -/
lemma summable_burdenPMF {φ : ℝ} (hφ : 0 ≤ φ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) : Summable (fun m : ℕ ↦ burdenPMF φ σ m) :=
  (hasSum_burdenPMF hφ hσ).summable

/-- For `φ ≥ 0` and an admissible death-rate sequence `σ`, `∑' m, burdenPMF φ σ m = 1`. -/
lemma tsum_burdenPMF {φ : ℝ} (hφ : 0 ≤ φ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) : ∑' m : ℕ, burdenPMF φ σ m = 1 :=
  (hasSum_burdenPMF hφ hσ).tsum_eq

/-- At `m = 0`, `burdenPMF φ σ 0 = 1 / normConst φ σ`. -/
lemma burdenPMF_zero (φ : ℝ) (σ : ℕ → ℝ) : burdenPMF φ σ 0 = 1 / normConst φ σ := by
  rw [burdenPMF_apply, burdenWeight_zero]

/-- Stationary parasite burden distribution on `ℕ` with infection rate `φ` and death rates `σ`. -/
def burdenMeasure (φ : ℝ) (σ : ℕ → ℝ) : Measure ℕ :=
  Measure.sum (fun m : ℕ ↦ ENNReal.ofReal (burdenPMF φ σ m) • Measure.dirac m)

/-- Definitional unfolding of `burdenMeasure`. -/
lemma burdenMeasure_def (φ : ℝ) (σ : ℕ → ℝ) :
    burdenMeasure φ σ =
      Measure.sum (fun m : ℕ ↦ ENNReal.ofReal (burdenPMF φ σ m) • Measure.dirac m) := by
  rfl

/-- Pushforward of `burdenMeasure φ σ` to `ℝ` via `Nat.cast`. -/
def burdenRealMeasure (φ : ℝ) (σ : ℕ → ℝ) : Measure ℝ :=
  (burdenMeasure φ σ).map Nat.cast

/-- Definitional unfolding of `burdenRealMeasure`. -/
lemma burdenRealMeasure_def (φ : ℝ) (σ : ℕ → ℝ) :
    burdenRealMeasure φ σ = (burdenMeasure φ σ).map Nat.cast := by
  rfl

/-- Singleton measure under `burdenMeasure φ σ`. -/
@[simp]
lemma burdenMeasure_singleton (φ : ℝ) (σ : ℕ → ℝ) (m : ℕ) :
    burdenMeasure φ σ {m} = ENNReal.ofReal (burdenPMF φ σ m) := by
  rw [burdenMeasure_def, Measure.sum_smul_dirac_singleton]

/-- Real-valued singleton measure under `burdenMeasure φ σ`. -/
lemma burdenMeasure_real_singleton {φ : ℝ} (hφ : 0 ≤ φ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) (m : ℕ) :
    (burdenMeasure φ σ).real {m} = burdenPMF φ σ m := by
  rw [measureReal_def, burdenMeasure_singleton, ENNReal.toReal_ofReal (burdenPMF_nonneg hφ hσ m)]

/-- Evaluation of `burdenMeasure φ σ` on a set `s : Set ℕ`. -/
lemma burdenMeasure_apply (φ : ℝ) (σ : ℕ → ℝ) (s : Set ℕ) :
    burdenMeasure φ σ s = ∑' m : ℕ, ENNReal.ofReal (burdenPMF φ σ m) * s.indicator 1 m := by
  rw [burdenMeasure_def, Measure.sum_apply _ MeasurableSet.of_discrete]
  refine tsum_congr fun m ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]

/-- Evaluation of `burdenRealMeasure φ σ` on a measurable set `s : Set ℝ`. -/
lemma burdenRealMeasure_apply (φ : ℝ) (σ : ℕ → ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    burdenRealMeasure φ σ s = burdenMeasure φ σ (Nat.cast ⁻¹' s) := by
  rw [burdenRealMeasure_def, Measure.map_apply Measurable.of_discrete hs]

/-- For `φ ≥ 0` and an admissible death-rate sequence `σ`, `burdenMeasure φ σ` is a probability
measure on `ℕ`. -/
theorem isProbabilityMeasure_burdenMeasure {φ : ℝ} (hφ : 0 ≤ φ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) : IsProbabilityMeasure (burdenMeasure φ σ) := by
  rw [burdenMeasure_def]
  exact (hasSum_burdenPMF hφ hσ).isProbabilityMeasure_sum_dirac
    (fun m ↦ burdenPMF_nonneg hφ hσ m)

/-- For `φ ≥ 0` and an admissible death-rate sequence `σ`, `burdenRealMeasure φ σ` is a
probability measure on `ℝ`. -/
theorem isProbabilityMeasure_burdenRealMeasure {φ : ℝ} (hφ : 0 ≤ φ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) : IsProbabilityMeasure (burdenRealMeasure φ σ) := by
  let _ := isProbabilityMeasure_burdenMeasure hφ hσ
  rw [burdenRealMeasure_def]
  infer_instance

/-- Integrability of a measurable function `f : ℝ → ℝ` against `burdenRealMeasure φ σ`. -/
lemma integrable_burdenRealMeasure_iff {φ : ℝ} (hφ : 0 ≤ φ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) {f : ℝ → ℝ} (hf : Measurable f) :
    Integrable f (burdenRealMeasure φ σ) ↔
      Summable (fun m : ℕ ↦ burdenPMF φ σ m * ‖f m‖) := by
  rw [burdenRealMeasure_def, integrable_map_measure hf.aestronglyMeasurable
    AEMeasurable.of_discrete, burdenMeasure_def, integrable_sum_dirac_iff (by simp)]
  congrm Summable (fun m : ℕ ↦ ?_ * _)
  rw [ENNReal.toReal_ofReal (burdenPMF_nonneg hφ hσ m)]

/-- Expectation formula for a measurable function `f : ℝ → ℝ` under `burdenRealMeasure φ σ`. -/
lemma integral_burdenRealMeasure {φ : ℝ} (hφ : 0 ≤ φ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ x, f x ∂(burdenRealMeasure φ σ) = ∑' m : ℕ, burdenPMF φ σ m * f m := by
  rw [burdenRealMeasure_def, integral_map AEMeasurable.of_discrete hf.aestronglyMeasurable,
    burdenMeasure_def, integral_sum_dirac (by simp)]
  refine tsum_congr fun m ↦ ?_
  rw [ENNReal.toReal_ofReal (burdenPMF_nonneg hφ hσ m), smul_eq_mul]

/-- The real pushforward `burdenRealMeasure φ σ` is supported on `[0, ∞)`. -/
lemma ae_nonneg_burdenRealMeasure (φ : ℝ) (σ : ℕ → ℝ) :
    ∀ᵐ x ∂(burdenRealMeasure φ σ), 0 ≤ x := by
  rw [burdenRealMeasure_def]
  exact (ae_map_iff AEMeasurable.of_discrete measurableSet_Ici).mpr
    (ae_of_all _ fun m ↦ Nat.cast_nonneg m)

end StationaryDistribution

/-! ### Mean parametrisation -/

section MeanParametrisation

/-- For `φ ≥ 0` and an admissible death-rate sequence `σ`, `m ↦ m * burdenWeight φ σ m` is
summable. -/
theorem summable_natCast_mul_burdenWeight {φ : ℝ} (hφ : 0 ≤ φ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) : Summable (fun m : ℕ ↦ (m : ℝ) * burdenWeight φ σ m) := by
  refine summable_of_le_half_mul
    (fun m ↦ mul_nonneg (Nat.cast_nonneg m) (burdenWeight_nonneg hφ hσ m)) ?_
  obtain ⟨N₀, hN₀⟩ := tendsto_atTop_atTop.mp hσ.tendsto_mul_atTop (4 * (φ + 1))
  refine ⟨max N₀ 1, fun m hm ↦ ?_⟩
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (le_trans (le_max_right N₀ 1) hm)
  have hmul : 4 * (φ + 1) ≤ ((m + 1 : ℕ) : ℝ) * σ (m + 1) :=
    hN₀ (m + 1) (by omega)
  have hpos : 0 < ((m + 1 : ℕ) : ℝ) * σ (m + 1) := by linarith
  have hdiv : φ / (((m + 1 : ℕ) : ℝ) * σ (m + 1)) ≤ 1 / 4 := by
    rw [div_le_iff₀ hpos]
    linarith
  have hm_succ : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
    push_cast
    linarith
  have hprod : ((m + 1 : ℕ) : ℝ) * (φ / (((m + 1 : ℕ) : ℝ) * σ (m + 1))) ≤
      (1 / 2 : ℝ) * (m : ℝ) := by
    calc ((m + 1 : ℕ) : ℝ) * (φ / (((m + 1 : ℕ) : ℝ) * σ (m + 1)))
        ≤ (2 * (m : ℝ)) * (1 / 4 : ℝ) :=
          mul_le_mul hm_succ hdiv (div_nonneg hφ hpos.le) (by linarith)
      _ = (1 / 2 : ℝ) * (m : ℝ) := by ring
  rw [burdenWeight_succ, ← mul_assoc]
  calc (((m + 1 : ℕ) : ℝ) * burdenWeight φ σ m) *
        (φ / (((m + 1 : ℕ) : ℝ) * σ (m + 1)))
      = (((m + 1 : ℕ) : ℝ) * (φ / (((m + 1 : ℕ) : ℝ) * σ (m + 1)))) *
          burdenWeight φ σ m := by ring
    _ ≤ ((1 / 2 : ℝ) * (m : ℝ)) * burdenWeight φ σ m :=
        mul_le_mul_of_nonneg_right hprod (burdenWeight_nonneg hφ hσ m)
    _ = (1 / 2 : ℝ) * ((m : ℝ) * burdenWeight φ σ m) := by ring

/-- For `φ ≥ 0` and an admissible death-rate sequence `σ`, `m ↦ m * burdenPMF φ σ m` is
summable. -/
theorem summable_natCast_mul_burdenPMF {φ : ℝ} (hφ : 0 ≤ φ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) : Summable (fun m : ℕ ↦ (m : ℝ) * burdenPMF φ σ m) := by
  simpa only [burdenPMF_apply, mul_div_assoc] using
    (summable_natCast_mul_burdenWeight hφ hσ).div_const (normConst φ σ)

/-- Mean parasite burden `μ(φ, σ) = ∑' m, m * π_m(φ, σ)`. -/
def burdenMean (φ : ℝ) (σ : ℕ → ℝ) : ℝ :=
  ∑' m : ℕ, (m : ℝ) * burdenPMF φ σ m

/-- Definitional unfolding of `burdenMean`. -/
lemma burdenMean_def (φ : ℝ) (σ : ℕ → ℝ) :
    burdenMean φ σ = ∑' m : ℕ, (m : ℝ) * burdenPMF φ σ m := by
  rfl

/-- Evaluation formula for `burdenMean`. -/
@[grind =]
lemma burdenMean_apply (φ : ℝ) (σ : ℕ → ℝ) :
    burdenMean φ σ = ∑' m : ℕ, (m : ℝ) * burdenPMF φ σ m := by
  rfl

/-- Expresses `burdenMean φ σ` as the ratio of the unnormalised first moment to `normConst φ σ`. -/
lemma burdenMean_eq_tsum_div (φ : ℝ) (σ : ℕ → ℝ) :
    burdenMean φ σ = (∑' m : ℕ, (m : ℝ) * burdenWeight φ σ m) / normConst φ σ := by
  rw [burdenMean_def, ← tsum_div_const]
  refine tsum_congr fun m ↦ ?_
  rw [burdenPMF_apply, mul_div_assoc]

/-- At `φ = 0`, the mean parasite burden vanishes. -/
lemma burdenMean_zero (σ : ℕ → ℝ) : burdenMean 0 σ = 0 := by
  have h0 : ∀ m : ℕ, (m : ℝ) * burdenPMF 0 σ m = 0 := by
    intro m
    cases m with
    | zero => simp
    | succ m => simp [burdenPMF_apply, burdenWeight_apply, zero_pow (Nat.succ_ne_zero m)]
  simp only [burdenMean_def, h0, tsum_zero]

/-- The identity function is integrable under `burdenRealMeasure φ σ`. -/
theorem integrable_id_burdenRealMeasure {φ : ℝ} (hφ : 0 ≤ φ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) : Integrable (id : ℝ → ℝ) (burdenRealMeasure φ σ) := by
  rw [integrable_burdenRealMeasure_iff hφ hσ measurable_id]
  simpa only [id_eq, Real.norm_eq_abs, Nat.abs_cast, mul_comm] using
    summable_natCast_mul_burdenPMF hφ hσ

/-- For `φ ≥ 0` and an admissible death-rate sequence `σ`, `burdenRealMeasure φ σ` has a finite
first moment. -/
theorem hasFiniteFirstMoment_burdenRealMeasure {φ : ℝ} (hφ : 0 ≤ φ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) : HasFiniteFirstMoment (burdenRealMeasure φ σ) :=
  hasFiniteFirstMoment_iff.mpr
    ⟨isProbabilityMeasure_burdenRealMeasure hφ hσ, integrable_id_burdenRealMeasure hφ hσ⟩

/-- The expectation of the identity map under `burdenRealMeasure φ σ` equals `burdenMean φ σ`. -/
theorem integral_id_burdenRealMeasure {φ : ℝ} (hφ : 0 ≤ φ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) :
    ∫ x, x ∂(burdenRealMeasure φ σ) = burdenMean φ σ := by
  change ∫ x, id x ∂(burdenRealMeasure φ σ) = burdenMean φ σ
  rw [integral_burdenRealMeasure hφ hσ measurable_id, burdenMean_def]
  exact tsum_congr fun m ↦ mul_comm _ _

/-- For `φ > 0` and an admissible death-rate sequence `σ`, `0 < burdenMean φ σ`. -/
theorem burdenMean_pos {φ : ℝ} (hφ : 0 < φ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) : 0 < burdenMean φ σ := by
  rw [burdenMean_def]
  refine hasSum_lt (i := 1) (fun m ↦ mul_nonneg (Nat.cast_nonneg m) (burdenPMF_nonneg hφ.le hσ m))
    ?_ hasSum_zero (summable_natCast_mul_burdenPMF hφ.le hσ).hasSum
  simpa only [Nat.cast_one, one_mul] using burdenPMF_pos hφ hσ 1

/-- Under positive density dependence, `burdenMean φ σ ≤ (φ / σ 1) * exp (φ / σ 1)`. -/
theorem burdenMean_le_of_isPositiveDensityDependent {φ : ℝ} (hφ : 0 ≤ φ) {σ : ℕ → ℝ}
    (hσ : IsPositiveDensityDependent σ) :
    burdenMean φ σ ≤ (φ / σ 1) * Real.exp (φ / σ 1) := by
  have hσ_adm := hσ.isAdmissibleDeathRate
  have hZ : 1 ≤ normConst φ σ := one_le_normConst hφ hσ_adm
  have hle1 : burdenMean φ σ ≤ ∑' m : ℕ, (m : ℝ) * burdenWeight φ σ m := by
    rw [burdenMean_def]
    refine (summable_natCast_mul_burdenPMF hφ hσ_adm).tsum_le_tsum (fun m ↦ ?_)
      (summable_natCast_mul_burdenWeight hφ hσ_adm)
    rw [burdenPMF_apply, ← mul_div_assoc]
    exact div_le_self (mul_nonneg (Nat.cast_nonneg m) (burdenWeight_nonneg hφ hσ_adm m)) hZ
  have hsplit : ∑' m : ℕ, (m : ℝ) * burdenWeight φ σ m =
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * burdenWeight φ σ (k + 1) := by
    rw [(summable_natCast_mul_burdenWeight hφ hσ_adm).tsum_eq_zero_add]
    simp
  have hexp : HasSum (fun k : ℕ ↦ (φ / σ 1) * ((φ / σ 1) ^ k / (k.factorial : ℝ)))
      ((φ / σ 1) * Real.exp (φ / σ 1)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (φ / σ 1)).mul_left (φ / σ 1)
  have hle2 : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * burdenWeight φ σ (k + 1)) ≤
      (φ / σ 1) * Real.exp (φ / σ 1) := by
    rw [← hexp.tsum_eq]
    have hsumm : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * burdenWeight φ σ (k + 1)) :=
      (summable_nat_add_iff 1).mpr (summable_natCast_mul_burdenWeight hφ hσ_adm)
    refine hsumm.tsum_le_tsum (fun k ↦ ?_) hexp.summable
    have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hσ_le : σ 1 ≤ σ (k + 1) :=
      hσ.2 (Set.mem_Ici.mpr le_rfl) (Nat.le_add_left 1 k) (Nat.le_add_left 1 k)
    have hterm : ((k + 1 : ℕ) : ℝ) * burdenWeight φ σ (k + 1) =
        (φ / σ (k + 1)) * burdenWeight φ σ k := by
      rw [burdenWeight_succ]
      field_simp [hk_ne]
    rw [hterm]
    calc (φ / σ (k + 1)) * burdenWeight φ σ k
        ≤ (φ / σ 1) * (φ ^ k / ((k.factorial : ℝ) * σ 1 ^ k)) := by
          refine mul_le_mul (div_le_div_of_nonneg_left hφ hσ.1 hσ_le)
            (burdenWeight_le_of_isPositiveDensityDependent hφ hσ k)
            (burdenWeight_nonneg hφ hσ_adm k) (div_nonneg hφ hσ.1.le)
      _ = (φ / σ 1) * ((φ / σ 1) ^ k / (k.factorial : ℝ)) := by
          rw [div_pow, div_div, mul_comm (σ 1 ^ k) (k.factorial : ℝ)]
  exact hle1.trans (hsplit ▸ hle2)

/-- Counterexample to the upper bound stated in Section 2.1 (`Arxiv_version.tex` line 119):
for the positive density-dependent constant sequence `σ ≡ 1 / 2` and `φ = 1 / 4`, we have
`burdenMean φ σ = 1 / 2 > (1 / 4) * Real.exp (1 / 2) = φ * Real.exp (φ / σ 1)`. -/
theorem exists_isPositiveDensityDependent_not_burdenMean_le_mul_exp :
    ∃ (σ : ℕ → ℝ) (φ : ℝ), IsPositiveDensityDependent σ ∧ 0 < φ ∧
      φ * Real.exp (φ / σ 1) < burdenMean φ σ := by
  let σ : ℕ → ℝ := fun _ ↦ 1 / 2
  have hσ : IsPositiveDensityDependent σ := ⟨by norm_num, fun _ _ _ _ _ ↦ le_rfl⟩
  have hσ_adm : IsAdmissibleDeathRate σ := hσ.isAdmissibleDeathRate
  refine ⟨σ, 1 / 4, hσ, by norm_num, ?_⟩
  have hdeath : ∀ m : ℕ, deathProd σ m = (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [deathProd_succ, ih, pow_succ]
  have hw : ∀ m : ℕ, burdenWeight (1 / 4) σ m = (1 / 2 : ℝ) ^ m / (m.factorial : ℝ) := by
    intro m
    rw [burdenWeight_apply, hdeath m]
    have hpow : (1 / 4 : ℝ) ^ m / (1 / 2 : ℝ) ^ m = (1 / 2 : ℝ) ^ m := by
      rw [← div_pow]
      norm_num
    rw [div_mul_eq_div_div_swap, hpow]
  have hZ : normConst (1 / 4) σ = Real.exp (1 / 2) := by
    rw [normConst_def, Real.exp_eq_exp_ℝ]
    exact (tsum_congr hw).trans (NormedSpace.expSeries_div_hasSum_exp (1 / 2)).tsum_eq
  have hmean : burdenMean (1 / 4) σ = 1 / 2 := by
    have htsum : ∑' m : ℕ, (m : ℝ) * ((1 / 2 : ℝ) ^ m / (m.factorial : ℝ)) =
        (1 / 2 : ℝ) * Real.exp (1 / 2) := by
      have hexp := (NormedSpace.expSeries_div_hasSum_exp (1 / 2 : ℝ)).mul_left (1 / 2 : ℝ)
      rw [← Real.exp_eq_exp_ℝ] at hexp
      have hs : Summable (fun m : ℕ ↦ (m : ℝ) * ((1 / 2 : ℝ) ^ m / (m.factorial : ℝ))) := by
        have h := summable_natCast_mul_burdenWeight (φ := 1 / 4) (by norm_num) hσ_adm
        simpa only [hw] using h
      rw [hs.tsum_eq_zero_add, Nat.cast_zero, zero_mul, zero_add]
      refine (hexp.congr_fun fun k ↦ ?_).tsum_eq
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      change ((k + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) =
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k / (k.factorial : ℝ))
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
      field_simp [hk_pos.ne', hfac_pos.ne']
    have hnum_eq :
        (∑' m : ℕ, (m : ℝ) * burdenWeight (1 / 4) σ m) = (1 / 2 : ℝ) * Real.exp (1 / 2) := by
      simpa only [hw] using htsum
    rw [burdenMean_eq_tsum_div, hZ, hnum_eq]
    have hexp_ne : Real.exp (1 / 2) ≠ 0 := (Real.exp_pos (1 / 2 : ℝ)).ne'
    field_simp [hexp_ne]
  rw [hmean, show (1 / 4 : ℝ) / σ 1 = 1 / 2 by dsimp [σ]; norm_num]
  have hexp_sq : Real.exp (1 / 2) ^ 2 < 4 := by
    rw [← Real.exp_nat_mul]
    have h1 : Real.exp ((2 : ℕ) * (1 / 2 : ℝ)) = Real.exp 1 := by norm_num
    rw [h1]
    exact Real.exp_one_lt_d9.trans (by norm_num)
  have hexp_lt : Real.exp (1 / 2) < 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  linarith

/-- For an admissible death-rate sequence `σ`, `φ ↦ burdenMean φ σ` is strictly increasing on
`(0, ∞)`. -/
theorem strictMonoOn_burdenMean {σ : ℕ → ℝ} (hσ : IsAdmissibleDeathRate σ) :
    StrictMonoOn (fun φ ↦ burdenMean φ σ) (Set.Ioi 0) := by
  intro φ₁ hφ₁ φ₂ hφ₂ hφ₁₂
  set r : ℝ := φ₂ / φ₁
  have hr : 1 < r := (one_lt_div hφ₁).mpr hφ₁₂
  set μ₁ : ℝ := burdenMean φ₁ σ
  set μ₂ : ℝ := burdenMean φ₂ σ
  have hZ₁ : 0 < normConst φ₁ σ := normConst_pos hφ₁.le hσ
  have hZ₂ : 0 < normConst φ₂ σ := normConst_pos hφ₂.le hσ
  have hw_eq : ∀ m : ℕ, burdenWeight φ₂ σ m = r ^ m * burdenWeight φ₁ σ m := by
    intro m
    rw [burdenWeight_apply, burdenWeight_apply, mul_div_assoc', ← mul_pow,
      div_mul_cancel₀ φ₂ hφ₁.ne']
  have hrw : ∀ m : ℕ, r ^ m * burdenPMF φ₁ σ m = burdenWeight φ₂ σ m / normConst φ₁ σ := by
    intro m
    rw [hw_eq m, burdenPMF_apply, mul_div_assoc]
  have h1 : HasSum (fun m : ℕ ↦ (m : ℝ) * r ^ m * burdenPMF φ₁ σ m)
      ((normConst φ₂ σ * μ₂) / normConst φ₁ σ) := by
    have hs := (summable_natCast_mul_burdenWeight hφ₂.le hσ).hasSum.div_const (normConst φ₁ σ)
    have hsum_eq : (∑' m : ℕ, (m : ℝ) * burdenWeight φ₂ σ m) = normConst φ₂ σ * μ₂ := by
      dsimp only [μ₂]
      rw [burdenMean_eq_tsum_div, mul_div_cancel₀ _ hZ₂.ne']
    rw [hsum_eq] at hs
    refine hs.congr_fun fun m ↦ ?_
    rw [mul_assoc, hrw m, mul_div_assoc]
  have h2 : HasSum (fun m : ℕ ↦ μ₁ * (r ^ m * burdenPMF φ₁ σ m))
      (μ₁ * (normConst φ₂ σ / normConst φ₁ σ)) := by
    have hs := ((summable_burdenWeight hφ₂.le hσ).hasSum.div_const (normConst φ₁ σ)).mul_left μ₁
    rw [← normConst_def] at hs
    exact hs.congr_fun fun m ↦ by rw [hrw m]
  have h3 : HasSum (fun m : ℕ ↦ r ^ μ₁ * ((m : ℝ) * burdenPMF φ₁ σ m)) (r ^ μ₁ * μ₁) :=
    (summable_natCast_mul_burdenPMF hφ₁.le hσ).hasSum.mul_left (r ^ μ₁)
  have h4 : HasSum (fun m : ℕ ↦ (μ₁ * r ^ μ₁) * burdenPMF φ₁ σ m) ((μ₁ * r ^ μ₁) * 1) :=
    (hasSum_burdenPMF hφ₁.le hσ).mul_left (μ₁ * r ^ μ₁)
  set g : ℕ → ℝ := fun m ↦ ((m : ℝ) - μ₁) * (r ^ (m : ℝ) - r ^ μ₁) * burdenPMF φ₁ σ m
  have hg_sum : HasSum g ((normConst φ₂ σ / normConst φ₁ σ) * (μ₂ - μ₁)) := by
    have hcomb := ((h1.sub h2).sub h3).add h4
    have hsum_eq : (normConst φ₂ σ * μ₂) / normConst φ₁ σ -
        μ₁ * (normConst φ₂ σ / normConst φ₁ σ) - r ^ μ₁ * μ₁ + (μ₁ * r ^ μ₁) * 1 =
        (normConst φ₂ σ / normConst φ₁ σ) * (μ₂ - μ₁) := by
      ring
    rw [hsum_eq] at hcomb
    refine hcomb.congr_fun fun m ↦ ?_
    dsimp only [g]
    rw [Real.rpow_natCast]
    ring
  have hg_nonneg : ∀ m : ℕ, 0 ≤ g m := by
    intro m
    dsimp only [g]
    refine mul_nonneg ?_ (burdenPMF_nonneg hφ₁.le hσ m)
    rcases le_total (m : ℝ) μ₁ with hm | hm
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hm)
        (sub_nonpos.mpr (Real.rpow_le_rpow_of_exponent_le hr.le hm))
    · exact mul_nonneg (sub_nonneg.mpr hm)
        (sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le hr.le hm))
  have hg_zero : 0 < g 0 := by
    dsimp only [g]
    have hμ₁ : 0 < μ₁ := burdenMean_pos hφ₁ hσ
    have hrpow : 1 < r ^ μ₁ := Real.one_lt_rpow hr hμ₁
    refine mul_pos (mul_pos_of_neg_of_neg ?_ ?_) (burdenPMF_pos hφ₁ hσ 0)
    · simpa using hμ₁
    · simpa using hrpow
  have hprod_pos : 0 < (normConst φ₂ σ / normConst φ₁ σ) * (μ₂ - μ₁) :=
    hasSum_lt (i := 0) hg_nonneg hg_zero hasSum_zero hg_sum
  exact sub_pos.mp (pos_of_mul_pos_right hprod_pos (div_pos hZ₂ hZ₁).le)

private lemma continuousOn_burdenMean_Icc {σ : ℕ → ℝ} (hσ : IsAdmissibleDeathRate σ)
    {R : ℝ} (hR : 0 ≤ R) : ContinuousOn (fun φ ↦ burdenMean φ σ) (Set.Icc 0 R) := by
  have hZ : ContinuousOn (fun φ ↦ normConst φ σ) (Set.Icc 0 R) := by
    rw [show (fun φ ↦ normConst φ σ) = (fun φ ↦ ∑' m : ℕ, burdenWeight φ σ m) from
      funext (fun φ ↦ normConst_def φ σ)]
    refine continuousOn_tsum (fun m ↦ ?_) (summable_burdenWeight hR hσ) fun m φ hφ ↦ ?_
    · exact ((continuous_pow m).div_const _).continuousOn
    · rw [Real.norm_of_nonneg (burdenWeight_nonneg hφ.1 hσ m), burdenWeight_apply,
        burdenWeight_apply]
      have hden : 0 < (m.factorial : ℝ) * deathProd σ m :=
        mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) (deathProd_pos hσ m)
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hφ.1 hφ.2 m) hden.le
  have hnum : ContinuousOn (fun φ ↦ ∑' m : ℕ, (m : ℝ) * burdenWeight φ σ m) (Set.Icc 0 R) := by
    refine continuousOn_tsum (fun m ↦ ?_) (summable_natCast_mul_burdenWeight hR hσ)
      fun m φ hφ ↦ ?_
    · exact (continuous_const.mul ((continuous_pow m).div_const _)).continuousOn
    · rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg m) (burdenWeight_nonneg hφ.1 hσ m)),
        burdenWeight_apply, burdenWeight_apply]
      have hden : 0 < (m.factorial : ℝ) * deathProd σ m :=
        mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) (deathProd_pos hσ m)
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ hφ.1 hφ.2 m) hden.le) (Nat.cast_nonneg m)
  have hdiv : ContinuousOn (fun φ ↦ (∑' m : ℕ, (m : ℝ) * burdenWeight φ σ m) / normConst φ σ)
      (Set.Icc 0 R) :=
    hnum.div hZ fun φ hφ ↦ (normConst_pos hφ.1 hσ).ne'
  exact hdiv.congr fun φ _ ↦ burdenMean_eq_tsum_div φ σ

/-- For an admissible death-rate sequence `σ`, `φ ↦ burdenMean φ σ` is continuous on `(0, ∞)`. -/
theorem continuousOn_burdenMean {σ : ℕ → ℝ} (hσ : IsAdmissibleDeathRate σ) :
    ContinuousOn (fun φ ↦ burdenMean φ σ) (Set.Ioi 0) := by
  intro φ hφ
  have hmem : Set.Icc (0 : ℝ) (φ + 1) ∈ 𝓝 φ := Icc_mem_nhds hφ (lt_add_one φ)
  have hcont : ContinuousAt (fun x ↦ burdenMean x σ) φ :=
    (continuousOn_burdenMean_Icc hσ (by linarith [hφ.out])).continuousAt hmem
  exact hcont.continuousWithinAt

/-- As `φ → 0⁺`, `burdenMean φ σ → 0` for any admissible death-rate sequence `σ`. -/
theorem tendsto_burdenMean_nhdsGT_zero {σ : ℕ → ℝ} (hσ : IsAdmissibleDeathRate σ) :
    Tendsto (fun φ ↦ burdenMean φ σ) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Tendsto (fun φ ↦ burdenMean φ σ) (𝓝[Set.Icc 0 1] 0) (𝓝 (burdenMean 0 σ)) :=
    (continuousOn_burdenMean_Icc hσ zero_le_one).continuousWithinAt (by simp)
  rw [burdenMean_zero] at hcont
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc 0 1] 0 :=
    le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self))
  exact hcont.mono_left hle

private lemma burdenWeight_div_add_le {φ : ℝ} (hφ : 0 < φ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) (k d : ℕ)
    (hd : ((k + d : ℕ) : ℝ) * σ (k + d) < φ / 2) :
    burdenWeight φ σ k / burdenWeight φ σ (k + d) ≤ (1 / 2 : ℝ) ^ d := by
  induction d with
  | zero =>
    simp only [Nat.add_zero, div_self (burdenWeight_pos hφ hσ k).ne', pow_zero, le_refl]
  | succ d ih =>
    have hkds : (((k + d).succ : ℕ) : ℝ) * σ (k + d).succ < φ / 2 := hd
    have hkd : ((k + d : ℕ) : ℝ) * σ (k + d) < φ / 2 := by
      rcases Nat.eq_zero_or_pos (k + d) with h0 | hpos
      · rw [h0, Nat.cast_zero, zero_mul]
        linarith
      · exact (hσ.monotoneOn_mul hpos (Nat.le_succ_of_le hpos)
          (Nat.le_succ (k + d))).trans_lt hkds
    have ih' := ih hkd
    have hpos_mul : 0 < ((k + d + 1 : ℕ) : ℝ) * σ (k + d + 1) :=
      mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (hσ.pos_of_one_le (by omega))
    have hratio : ((k + d + 1 : ℕ) : ℝ) * σ (k + d + 1) / φ ≤ 1 / 2 := by
      rw [div_le_iff₀ hφ]
      linarith
    have hsucc : burdenWeight φ σ (k + (d + 1)) =
        burdenWeight φ σ (k + d) * (φ / (((k + d + 1 : ℕ) : ℝ) * σ (k + d + 1))) := by
      rw [← Nat.add_assoc, burdenWeight_succ]
    rw [hsucc, div_mul_eq_div_div, div_div_eq_mul_div, mul_div_assoc]
    calc (burdenWeight φ σ k / burdenWeight φ σ (k + d)) *
          (((k + d + 1 : ℕ) : ℝ) * σ (k + d + 1) / φ)
        ≤ (1 / 2 : ℝ) ^ d * (1 / 2 : ℝ) :=
          mul_le_mul ih' hratio (div_nonneg hpos_mul.le hφ.le) (by positivity)
      _ = (1 / 2 : ℝ) ^ (d + 1) := by rw [pow_succ]

/-- Tail-dominance bound: if `n * σ n < φ / 2`, then `(∑ k ≤ n, π_k(φ, σ)) / π_n(φ, σ) ≤ 2`. -/
theorem sum_range_burdenPMF_div_le {φ : ℝ} (hφ : 0 < φ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) {n : ℕ} (hn : (n : ℝ) * σ n < φ / 2) :
    (∑ k ∈ Finset.range (n + 1), burdenPMF φ σ k) / burdenPMF φ σ n ≤ 2 := by
  have hZ : 0 < normConst φ σ := normConst_pos hφ.le hσ
  have hdiv : (∑ k ∈ Finset.range (n + 1), burdenPMF φ σ k) / burdenPMF φ σ n =
      ∑ k ∈ Finset.range (n + 1), (burdenWeight φ σ k / burdenWeight φ σ n) := by
    simp only [burdenPMF_apply, ← Finset.sum_div]
    rw [div_div_div_cancel_right₀ hZ.ne']
  rw [hdiv]
  have hle : ∀ k ∈ Finset.range (n + 1),
      burdenWeight φ σ k / burdenWeight φ σ n ≤ (1 / 2 : ℝ) ^ (n - k) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hnd : k + (n - k) = n := Nat.add_sub_of_le hkn
    have hn' : ((k + (n - k) : ℕ) : ℝ) * σ (k + (n - k)) < φ / 2 := by
      simpa only [hnd] using hn
    have hbound := burdenWeight_div_add_le hφ hσ k (n - k) hn'
    simpa only [hnd] using hbound
  calc ∑ k ∈ Finset.range (n + 1), (burdenWeight φ σ k / burdenWeight φ σ n)
      ≤ ∑ k ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (n - k) := Finset.sum_le_sum hle
    _ = ∑ j ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ j := by
        rw [← Finset.sum_range_reflect (fun j ↦ (1 / 2 : ℝ) ^ j) (n + 1)]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hsub : n + 1 - 1 - k = n - k := by omega
        rw [hsub]
    _ ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ j :=
        summable_geometric_two.sum_le_tsum (Finset.range (n + 1)) (fun j _ ↦ by positivity)
    _ = 2 := tsum_geometric_two

/-- If `n * σ n < φ / 2`, then `n / 3 < burdenMean φ σ`. -/
theorem div_three_lt_burdenMean {φ : ℝ} (hφ : 0 < φ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) {n : ℕ} (hn : (n : ℝ) * σ n < φ / 2) :
    (n : ℝ) / 3 < burdenMean φ σ := by
  have hterm_nonneg : ∀ m : ℕ, 0 ≤ (m : ℝ) * burdenPMF φ σ m :=
    fun m ↦ mul_nonneg (Nat.cast_nonneg m) (burdenPMF_nonneg hφ.le hσ m)
  rcases lt_or_ge (1 / 3 : ℝ) (burdenPMF φ σ n) with hbig | hsmall
  · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simpa using burdenMean_pos hφ hσ
    · have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hle : (n : ℝ) * burdenPMF φ σ n ≤ burdenMean φ σ :=
        le_hasSum (summable_natCast_mul_burdenPMF hφ.le hσ).hasSum n fun m _ ↦ hterm_nonneg m
      calc (n : ℝ) / 3
          = (n : ℝ) * (1 / 3 : ℝ) := by ring
        _ < (n : ℝ) * burdenPMF φ σ n := mul_lt_mul_of_pos_left hbig hn_real
        _ ≤ burdenMean φ σ := hle
  · have hsum_le : ∑ k ∈ Finset.range (n + 1), burdenPMF φ σ k ≤ 2 / 3 := by
      have hdiv := sum_range_burdenPMF_div_le hφ hσ hn
      have hpmf_pos : 0 < burdenPMF φ σ n := burdenPMF_pos hφ hσ n
      rw [div_le_iff₀ hpmf_pos] at hdiv
      linarith
    have htail_eq : ∑' k : ℕ, burdenPMF φ σ (k + (n + 1)) =
        1 - ∑ k ∈ Finset.range (n + 1), burdenPMF φ σ k := by
      have h1 : HasSum (fun m : ℕ ↦ burdenPMF φ σ m)
          ((1 - ∑ k ∈ Finset.range (n + 1), burdenPMF φ σ k) +
            ∑ k ∈ Finset.range (n + 1), burdenPMF φ σ k) := by
        simpa only [sub_add_cancel] using hasSum_burdenPMF hφ.le hσ
      exact ((hasSum_nat_add_iff (n + 1)).mpr h1).tsum_eq
    have htail : (1 / 3 : ℝ) ≤ ∑' k : ℕ, burdenPMF φ σ (k + (n + 1)) := by linarith
    have hmean_split : burdenMean φ σ - ∑ k ∈ Finset.range (n + 1), (k : ℝ) * burdenPMF φ σ k =
        ∑' k : ℕ, ((k + (n + 1) : ℕ) : ℝ) * burdenPMF φ σ (k + (n + 1)) := by
      have h2 : HasSum (fun m : ℕ ↦ (m : ℝ) * burdenPMF φ σ m)
          ((burdenMean φ σ - ∑ k ∈ Finset.range (n + 1), (k : ℝ) * burdenPMF φ σ k) +
            ∑ k ∈ Finset.range (n + 1), (k : ℝ) * burdenPMF φ σ k) := by
        simpa only [sub_add_cancel, ← burdenMean_def] using
          (summable_natCast_mul_burdenPMF hφ.le hσ).hasSum
      exact ((hasSum_nat_add_iff (n + 1)).mpr h2).tsum_eq.symm
    have hhead_nonneg : 0 ≤ ∑ k ∈ Finset.range (n + 1), (k : ℝ) * burdenPMF φ σ k :=
      Finset.sum_nonneg fun k _ ↦ hterm_nonneg k
    have htail_summ :
        Summable (fun k : ℕ ↦ ((k + (n + 1) : ℕ) : ℝ) * burdenPMF φ σ (k + (n + 1))) :=
      (summable_nat_add_iff (n + 1)).mpr (summable_natCast_mul_burdenPMF hφ.le hσ)
    have htail_const_summ :
        Summable (fun k : ℕ ↦ ((n + 1 : ℕ) : ℝ) * burdenPMF φ σ (k + (n + 1))) :=
      ((summable_nat_add_iff (n + 1)).mpr (summable_burdenPMF hφ.le hσ)).mul_left _
    have htail_ge : ((n + 1 : ℕ) : ℝ) * (1 / 3 : ℝ) ≤
        ∑' k : ℕ, ((k + (n + 1) : ℕ) : ℝ) * burdenPMF φ σ (k + (n + 1)) := by
      calc ((n + 1 : ℕ) : ℝ) * (1 / 3 : ℝ)
          ≤ ((n + 1 : ℕ) : ℝ) * ∑' k : ℕ, burdenPMF φ σ (k + (n + 1)) :=
            mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg (n + 1))
        _ = ∑' k : ℕ, ((n + 1 : ℕ) : ℝ) * burdenPMF φ σ (k + (n + 1)) :=
            tsum_mul_left.symm
        _ ≤ ∑' k : ℕ, ((k + (n + 1) : ℕ) : ℝ) * burdenPMF φ σ (k + (n + 1)) := by
            refine htail_const_summ.tsum_le_tsum (fun k ↦ ?_) htail_summ
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_left (n + 1) k))
              (burdenPMF_nonneg hφ.le hσ (k + (n + 1)))
    have hn_lt : (n : ℝ) / 3 < ((n + 1 : ℕ) : ℝ) * (1 / 3 : ℝ) := by
      push_cast
      linarith
    linarith

/-- As `φ → ∞`, `burdenMean φ σ → ∞` for any admissible death-rate sequence `σ`. -/
theorem tendsto_burdenMean_atTop {σ : ℕ → ℝ} (hσ : IsAdmissibleDeathRate σ) :
    Tendsto (fun φ ↦ burdenMean φ σ) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  set n : ℕ := Nat.ceil (3 * max b 0)
  have hnb : b ≤ (n : ℝ) / 3 := by
    have hceil : 3 * max b 0 ≤ (n : ℝ) := Nat.le_ceil _
    linarith [le_max_left b 0]
  refine ⟨max 1 (2 * ((n : ℝ) * σ n) + 2), fun φ hφ ↦ ?_⟩
  have hφ_pos : 0 < φ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hφ)
  have hφ_bound : (n : ℝ) * σ n < φ / 2 := by
    have h2 : 2 * ((n : ℝ) * σ n) + 2 ≤ φ := le_trans (le_max_right _ _) hφ
    linarith
  exact hnb.trans (div_three_lt_burdenMean hφ_pos hσ hφ_bound).le

/-- For an admissible death-rate sequence `σ`, `φ ↦ burdenMean φ σ` is a bijection from
`(0, ∞)` onto `(0, ∞)`. -/
theorem bijOn_burdenMean {σ : ℕ → ℝ} (hσ : IsAdmissibleDeathRate σ) :
    Set.BijOn (fun φ ↦ burdenMean φ σ) (Set.Ioi 0) (Set.Ioi 0) := by
  refine ⟨fun _ hφ ↦ burdenMean_pos hφ hσ, (strictMonoOn_burdenMean hσ).injOn, fun μ hμ ↦ ?_⟩
  have hμ_pos : 0 < μ := hμ
  have hnear0 : ∀ᶠ φ in 𝓝[>] (0 : ℝ), burdenMean φ σ < μ :=
    (tendsto_burdenMean_nhdsGT_zero hσ).eventually (gt_mem_nhds hμ_pos)
  obtain ⟨a, ha_lt, ha_pos⟩ := (hnear0.and self_mem_nhdsWithin).exists
  have hnearTop : ∀ᶠ φ in atTop, μ < burdenMean φ σ :=
    (tendsto_burdenMean_atTop hσ).eventually (eventually_gt_atTop μ)
  obtain ⟨b, hb_gt, hab⟩ := (hnearTop.and (eventually_ge_atTop a)).exists
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun x hx ↦ lt_of_lt_of_le ha_pos hx.1
  have hcont : ContinuousOn (fun φ ↦ burdenMean φ σ) (Set.Icc a b) :=
    (continuousOn_burdenMean hσ).mono hsub
  obtain ⟨φ, hφ_mem, hφ_eq⟩ := intermediate_value_Icc hab hcont ⟨ha_lt.le, hb_gt.le⟩
  exact ⟨φ, hsub hφ_mem, hφ_eq⟩

/-- Inverse infection rate `φ(μ, σ)` mapping a target mean `μ > 0` to the unique infection rate
`φ > 0` with `burdenMean φ σ = μ`. -/
def invRate (μ : ℝ) (σ : ℕ → ℝ) : ℝ :=
  Function.invFunOn (fun φ ↦ burdenMean φ σ) (Set.Ioi 0) μ

/-- Definitional unfolding of `invRate`. -/
lemma invRate_def (μ : ℝ) (σ : ℕ → ℝ) :
    invRate μ σ = Function.invFunOn (fun φ ↦ burdenMean φ σ) (Set.Ioi 0) μ := by
  rfl

/-- Evaluation formula for `invRate`. -/
@[grind =]
lemma invRate_apply (μ : ℝ) (σ : ℕ → ℝ) :
    invRate μ σ = Function.invFunOn (fun φ ↦ burdenMean φ σ) (Set.Ioi 0) μ := by
  rfl

/-- For `μ > 0` and an admissible death-rate sequence `σ`, `0 < invRate μ σ`. -/
theorem invRate_pos {μ : ℝ} (hμ : 0 < μ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) : 0 < invRate μ σ := by
  rw [invRate_def]
  exact (bijOn_burdenMean hσ).surjOn.mapsTo_invFunOn hμ

/-- Right-inverse identity: `burdenMean (invRate μ σ) σ = μ` for `μ > 0` and admissible `σ`. -/
theorem burdenMean_invRate {μ : ℝ} (hμ : 0 < μ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) : burdenMean (invRate μ σ) σ = μ := by
  rw [invRate_def]
  exact (bijOn_burdenMean hσ).surjOn.rightInvOn_invFunOn hμ

/-- Left-inverse identity: `invRate (burdenMean φ σ) σ = φ` for `φ > 0` and admissible `σ`. -/
theorem invRate_burdenMean {φ : ℝ} (hφ : 0 < φ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) : invRate (burdenMean φ σ) σ = φ := by
  rw [invRate_def]
  exact (bijOn_burdenMean hσ).injOn.leftInvOn_invFunOn hφ

/-- For an admissible death-rate sequence `σ`, `μ ↦ invRate μ σ` is strictly increasing on
`(0, ∞)`. -/
theorem strictMonoOn_invRate {σ : ℕ → ℝ} (hσ : IsAdmissibleDeathRate σ) :
    StrictMonoOn (fun μ ↦ invRate μ σ) (Set.Ioi 0) := by
  intro μ₁ hμ₁ μ₂ hμ₂ hμ₁₂
  by_contra hle
  push Not at hle
  have hmono := (strictMonoOn_burdenMean hσ).monotoneOn
  have hle_mean : burdenMean (invRate μ₂ σ) σ ≤ burdenMean (invRate μ₁ σ) σ :=
    hmono (invRate_pos hμ₂ hσ) (invRate_pos hμ₁ hσ) hle
  rw [burdenMean_invRate hμ₂ hσ, burdenMean_invRate hμ₁ hσ] at hle_mean
  exact hμ₁₂.not_ge hle_mean

/-- Mean-parametrised stationary parasite burden distribution on `ℕ`. -/
def burdenMeanMeasure (μ : ℝ) (σ : ℕ → ℝ) : Measure ℕ :=
  burdenMeasure (invRate μ σ) σ

/-- Definitional unfolding of `burdenMeanMeasure`. -/
lemma burdenMeanMeasure_def (μ : ℝ) (σ : ℕ → ℝ) :
    burdenMeanMeasure μ σ = burdenMeasure (invRate μ σ) σ := by
  rfl

/-- Mean-parametrised stationary parasite burden distribution on `ℝ`. -/
def burdenMeanRealMeasure (μ : ℝ) (σ : ℕ → ℝ) : Measure ℝ :=
  burdenRealMeasure (invRate μ σ) σ

/-- Definitional unfolding of `burdenMeanRealMeasure`. -/
lemma burdenMeanRealMeasure_def (μ : ℝ) (σ : ℕ → ℝ) :
    burdenMeanRealMeasure μ σ = burdenRealMeasure (invRate μ σ) σ := by
  rfl

/-- For `μ > 0` and an admissible death-rate sequence `σ`, `burdenMeanMeasure μ σ` is a
probability measure on `ℕ`. -/
theorem isProbabilityMeasure_burdenMeanMeasure {μ : ℝ} (hμ : 0 < μ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) : IsProbabilityMeasure (burdenMeanMeasure μ σ) := by
  rw [burdenMeanMeasure_def]
  exact isProbabilityMeasure_burdenMeasure (invRate_pos hμ hσ).le hσ

/-- For `μ > 0` and an admissible death-rate sequence `σ`, `burdenMeanRealMeasure μ σ` is a
probability measure on `ℝ`. -/
theorem isProbabilityMeasure_burdenMeanRealMeasure {μ : ℝ} (hμ : 0 < μ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) : IsProbabilityMeasure (burdenMeanRealMeasure μ σ) := by
  rw [burdenMeanRealMeasure_def]
  exact isProbabilityMeasure_burdenRealMeasure (invRate_pos hμ hσ).le hσ

/-- For `μ > 0` and an admissible death-rate sequence `σ`, `burdenMeanRealMeasure μ σ` has a
finite first moment. -/
theorem hasFiniteFirstMoment_burdenMeanRealMeasure {μ : ℝ} (hμ : 0 < μ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) : HasFiniteFirstMoment (burdenMeanRealMeasure μ σ) := by
  rw [burdenMeanRealMeasure_def]
  exact hasFiniteFirstMoment_burdenRealMeasure (invRate_pos hμ hσ).le hσ

/-- The expectation of `id` under `burdenMeanRealMeasure μ σ` equals `μ`. -/
theorem integral_id_burdenMeanRealMeasure {μ : ℝ} (hμ : 0 < μ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) :
    ∫ x, x ∂(burdenMeanRealMeasure μ σ) = μ := by
  rw [burdenMeanRealMeasure_def, integral_id_burdenRealMeasure (invRate_pos hμ hσ).le hσ,
    burdenMean_invRate hμ hσ]

/-- The real pushforward `burdenMeanRealMeasure μ σ` is supported on `[0, ∞)`. -/
lemma ae_nonneg_burdenMeanRealMeasure (μ : ℝ) (σ : ℕ → ℝ) :
    ∀ᵐ x ∂(burdenMeanRealMeasure μ σ), 0 ≤ x := by
  rw [burdenMeanRealMeasure_def]
  exact ae_nonneg_burdenRealMeasure (invRate μ σ) σ

end MeanParametrisation

/-! ### Example 1: Conway–Maxwell–Poisson distribution -/

section ConwayMaxwellPoisson

/-- Conway–Maxwell–Poisson per-capita death-rate sequence `σ(m) = m ^ (ν - 1)`. -/
def cmpRate (ν : ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) ^ (ν - 1)

/-- Definitional unfolding of `cmpRate`. -/
lemma cmpRate_def (ν : ℝ) : cmpRate ν = fun m : ℕ ↦ (m : ℝ) ^ (ν - 1) := by
  rfl

/-- Evaluation formula for `cmpRate`. -/
@[simp, grind =]
lemma cmpRate_apply (ν : ℝ) (m : ℕ) : cmpRate ν m = (m : ℝ) ^ (ν - 1) := by
  rfl

/-- For `ν = 1`, the Conway–Maxwell–Poisson death rate is identically `1`. -/
lemma cmpRate_one (m : ℕ) : cmpRate 1 m = 1 := by
  simp

/-- For `ν ≥ 1`, `cmpRate ν` exhibits positive density dependence. -/
theorem isPositiveDensityDependent_cmpRate {ν : ℝ} (hν : 1 ≤ ν) :
    IsPositiveDensityDependent (cmpRate ν) := by
  refine ⟨by simp, fun a ha b hb hab ↦ ?_⟩
  rw [cmpRate_apply, cmpRate_apply]
  exact Real.rpow_le_rpow (Nat.cast_nonneg a) (Nat.cast_le.mpr hab) (sub_nonneg.mpr hν)

/-- For every `ν > 0`, `cmpRate ν` is an admissible death-rate sequence. -/
theorem isAdmissibleDeathRate_cmpRate {ν : ℝ} (hν : 0 < ν) :
    IsAdmissibleDeathRate (cmpRate ν) := by
  refine ⟨fun m hm ↦ ?_, fun a ha b hb hab ↦ ?_, ?_⟩
  · rw [cmpRate_apply]
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) (ν - 1)
  · dsimp only
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
    have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
    have ha_eq : (a : ℝ) * cmpRate ν a = (a : ℝ) ^ ν := by
      rw [cmpRate_apply, ← Real.rpow_one_add' ha_pos.le (by linarith)]
      ring_nf
    have hb_eq : (b : ℝ) * cmpRate ν b = (b : ℝ) ^ ν := by
      rw [cmpRate_apply, ← Real.rpow_one_add' hb_pos.le (by linarith)]
      ring_nf
    rw [ha_eq, hb_eq]
    exact Real.rpow_le_rpow ha_pos.le (Nat.cast_le.mpr hab) hν.le
  · have hcong : (fun m : ℕ ↦ (m : ℝ) * cmpRate ν m) =ᶠ[atTop]
        (fun m : ℕ ↦ (m : ℝ) ^ ν) := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      rw [cmpRate_apply, ← Real.rpow_one_add' hm_pos.le (by linarith)]
      ring_nf
    rw [tendsto_congr' hcong]
    exact (tendsto_rpow_atTop hν).comp tendsto_natCast_atTop_atTop

/-- Death-rate product for `cmpRate ν`: `deathProd (cmpRate ν) m = (m!) ^ (ν - 1)`. -/
lemma deathProd_cmpRate (ν : ℝ) (m : ℕ) :
    deathProd (cmpRate ν) m = (m.factorial : ℝ) ^ (ν - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [deathProd_succ, ih, cmpRate_apply, Nat.factorial_succ, mul_comm (m + 1), Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg m.factorial) (Nat.cast_nonneg (m + 1))]

/-- Unnormalised Conway–Maxwell–Poisson weight `φ ^ m / (m!) ^ ν`. -/
theorem burdenWeight_cmpRate (φ ν : ℝ) (m : ℕ) :
    burdenWeight φ (cmpRate ν) m = φ ^ m / ((m.factorial : ℝ) ^ ν) := by
  rw [burdenWeight_apply, deathProd_cmpRate]
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hpow : (m.factorial : ℝ) * (m.factorial : ℝ) ^ (ν - 1) = (m.factorial : ℝ) ^ ν := by
    conv_lhs => lhs; rw [← Real.rpow_one (m.factorial : ℝ)]
    rw [← Real.rpow_add hfac, add_sub_cancel]
  rw [hpow]

/-- Conway–Maxwell–Poisson distribution on `ℕ` with parameters `(φ, ν)`. -/
def cmpMeasure (φ ν : ℝ) : Measure ℕ :=
  burdenMeasure φ (cmpRate ν)

/-- Definitional unfolding of `cmpMeasure`. -/
lemma cmpMeasure_def (φ ν : ℝ) :
    cmpMeasure φ ν = burdenMeasure φ (cmpRate ν) := by
  rfl

/-- Conway–Maxwell–Poisson distribution on `ℝ` with parameters `(φ, ν)`. -/
def cmpRealMeasure (φ ν : ℝ) : Measure ℝ :=
  burdenRealMeasure φ (cmpRate ν)

/-- Definitional unfolding of `cmpRealMeasure`. -/
lemma cmpRealMeasure_def (φ ν : ℝ) :
    cmpRealMeasure φ ν = burdenRealMeasure φ (cmpRate ν) := by
  rfl

/-- Mean-parametrised Conway–Maxwell–Poisson distribution on `ℕ` with parameters `(μ, ν)`. -/
def cmpMeanMeasure (μ ν : ℝ) : Measure ℕ :=
  burdenMeanMeasure μ (cmpRate ν)

/-- Definitional unfolding of `cmpMeanMeasure`. -/
lemma cmpMeanMeasure_def (μ ν : ℝ) :
    cmpMeanMeasure μ ν = burdenMeanMeasure μ (cmpRate ν) := by
  rfl

/-- Mean-parametrised Conway–Maxwell–Poisson distribution on `ℝ` with parameters `(μ, ν)`. -/
def cmpMeanRealMeasure (μ ν : ℝ) : Measure ℝ :=
  burdenMeanRealMeasure μ (cmpRate ν)

/-- Definitional unfolding of `cmpMeanRealMeasure`. -/
lemma cmpMeanRealMeasure_def (μ ν : ℝ) :
    cmpMeanRealMeasure μ ν = burdenMeanRealMeasure μ (cmpRate ν) := by
  rfl

/-- At `ν = 1` and `φ ≥ 0`, `cmpMeasure φ 1` coincides with `poissonMeasure ⟨φ, hφ⟩`. -/
theorem cmpMeasure_one_eq_poissonMeasure {φ : ℝ} (hφ : 0 ≤ φ) :
    cmpMeasure φ 1 = poissonMeasure ⟨φ, hφ⟩ := by
  have hZ : normConst φ (cmpRate 1) = Real.exp φ := by
    rw [normConst_def, Real.exp_eq_exp_ℝ]
    refine (tsum_congr fun m ↦ ?_).trans (NormedSpace.expSeries_div_hasSum_exp φ).tsum_eq
    rw [burdenWeight_cmpRate, Real.rpow_one]
  let r : ℝ≥0 := ⟨φ, hφ⟩
  change cmpMeasure φ 1 = poissonMeasure r
  refine Measure.ext_iff_singleton.mpr fun m ↦ ?_
  rw [cmpMeasure_def, burdenMeasure_singleton, poissonMeasure_singleton, burdenPMF_apply,
    burdenWeight_cmpRate, Real.rpow_one, hZ, Real.exp_neg]
  congr 1
  change (φ ^ m / (m.factorial : ℝ)) / Real.exp φ =
    (Real.exp φ)⁻¹ * φ ^ m / (m.factorial : ℝ)
  ring

/-- At `ν = 1` and `φ ≥ 0`, the mean of the Conway–Maxwell–Poisson distribution is `φ`. -/
theorem burdenMean_cmpRate_one {φ : ℝ} (hφ : 0 ≤ φ) :
    burdenMean φ (cmpRate 1) = φ := by
  have hσ := isAdmissibleDeathRate_cmpRate zero_lt_one
  rw [burdenMean_def, (summable_natCast_mul_burdenPMF hφ hσ).tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  have hterm : ∀ m : ℕ,
      ((m + 1 : ℕ) : ℝ) * burdenPMF φ (cmpRate 1) (m + 1) = φ * burdenPMF φ (cmpRate 1) m := by
    intro m
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [burdenPMF_apply, burdenPMF_apply, burdenWeight_cmpRate, burdenWeight_cmpRate,
      Real.rpow_one, Real.rpow_one, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    field_simp [hm1]
  simp_rw [hterm, tsum_mul_left, tsum_burdenPMF hφ hσ, mul_one]

/-- At `ν = 1` and `μ > 0`, the inverse rate `invRate μ (cmpRate 1)` equals `μ`. -/
theorem invRate_cmpRate_one {μ : ℝ} (hμ : 0 < μ) :
    invRate μ (cmpRate 1) = μ := by
  have hσ := isAdmissibleDeathRate_cmpRate zero_lt_one
  calc invRate μ (cmpRate 1)
      = invRate (burdenMean μ (cmpRate 1)) (cmpRate 1) := by
        rw [burdenMean_cmpRate_one hμ.le]
    _ = μ := invRate_burdenMean hμ hσ

/-- At `ν = 1` and `μ > 0`, `cmpMeanMeasure μ 1` coincides with `poissonMeasure ⟨μ, hμ.le⟩`. -/
theorem cmpMeanMeasure_one_eq_poissonMeasure {μ : ℝ} (hμ : 0 < μ) :
    cmpMeanMeasure μ 1 = poissonMeasure ⟨μ, hμ.le⟩ := by
  rw [cmpMeanMeasure_def, burdenMeanMeasure_def, invRate_cmpRate_one hμ, ← cmpMeasure_def,
    cmpMeasure_one_eq_poissonMeasure hμ.le]

end ConwayMaxwellPoisson

/-! ### Example 2: Discrete Bessel distribution -/

section DiscreteBessel

/-- Discrete Bessel per-capita death-rate sequence `σ(m) = ν + m`. -/
def besselRate (ν : ℝ) (m : ℕ) : ℝ :=
  ν + (m : ℝ)

/-- Definitional unfolding of `besselRate`. -/
lemma besselRate_def (ν : ℝ) : besselRate ν = fun m : ℕ ↦ ν + (m : ℝ) := by
  rfl

/-- Evaluation formula for `besselRate`. -/
@[simp, grind =]
lemma besselRate_apply (ν : ℝ) (m : ℕ) : besselRate ν m = ν + (m : ℝ) := by
  rfl

/-- For `ν > -1`, `besselRate ν` exhibits positive density dependence. -/
theorem isPositiveDensityDependent_besselRate {ν : ℝ} (hν : -1 < ν) :
    IsPositiveDensityDependent (besselRate ν) := by
  refine ⟨?_, fun a _ b _ hab ↦ ?_⟩
  · rw [besselRate_apply, Nat.cast_one]
    linarith
  · rw [besselRate_apply, besselRate_apply]
    exact add_le_add_right (Nat.cast_le.mpr hab) ν

/-- For `ν > -1`, `besselRate ν` is an admissible death-rate sequence. -/
theorem isAdmissibleDeathRate_besselRate {ν : ℝ} (hν : -1 < ν) :
    IsAdmissibleDeathRate (besselRate ν) :=
  (isPositiveDensityDependent_besselRate hν).isAdmissibleDeathRate

/-- Gamma-function identity for the discrete Bessel death-rate product:
`Gamma (ν + 1) * deathProd (besselRate ν) m = Gamma (m + ν + 1)`. -/
lemma Gamma_mul_deathProd_besselRate {ν : ℝ} (hν : -1 < ν) (m : ℕ) :
    Real.Gamma (ν + 1) * deathProd (besselRate ν) m = Real.Gamma ((m : ℝ) + ν + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hs : (m : ℝ) + ν + 1 ≠ 0 := by linarith [m.cast_nonneg (α := ℝ)]
    rw [deathProd_succ, ← mul_assoc, ih, besselRate_apply]
    have hadd : ((m + 1 : ℕ) : ℝ) + ν + 1 = ((m : ℝ) + ν + 1) + 1 := by
      push_cast
      ring
    rw [hadd, Real.Gamma_add_one hs]
    push_cast
    ring

/-- Normalising constant for the discrete Bessel death rate `besselRate ν` (`ν > -1`, `φ > 0`):
`normConst φ (besselRate ν) = Gamma (ν + 1) * φ ^ (-ν / 2) * besselI ν (2 * √φ)`. -/
theorem normConst_besselRate {φ ν : ℝ} (hφ : 0 < φ) (hν : -1 < ν) :
    normConst φ (besselRate ν) =
      Real.Gamma (ν + 1) * φ ^ (-ν / 2) * Real.besselI ν (2 * √φ) := by
  have hsqrt : 0 < √φ := Real.sqrt_pos.mpr hφ
  have hΓ : Real.Gamma (ν + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hbessel := (Real.hasSum_besselI ν (2 * √φ)).mul_left (Real.Gamma (ν + 1) * φ ^ (-ν / 2))
  have hterm : ∀ m : ℕ,
      burdenWeight φ (besselRate ν) m =
        (Real.Gamma (ν + 1) * φ ^ (-ν / 2)) *
          ((2 * √φ / 2) ^ (2 * (m : ℝ) + ν) /
            ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + ν + 1))) := by
    intro m
    have h2 : (2 * √φ) / 2 = √φ := by ring
    have hpow1 : (√φ) ^ (2 * (m : ℝ) + ν) = φ ^ m * φ ^ (ν / 2) := by
      rw [Real.rpow_add hsqrt]
      have hm_pow : (√φ) ^ (2 * (m : ℝ)) = φ ^ m := by
        rw [show (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast, pow_mul, Real.sq_sqrt hφ.le]
      have hν_pow : (√φ) ^ ν = φ ^ (ν / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hφ.le]
        ring_nf
      rw [hm_pow, hν_pow]
    have hpow_cancel : φ ^ (-ν / 2) * φ ^ (ν / 2) = 1 := by
      rw [← Real.rpow_add hφ, neg_div, neg_add_cancel, Real.rpow_zero]
    rw [h2, hpow1, ← Gamma_mul_deathProd_besselRate hν m, burdenWeight_apply]
    calc φ ^ m / ((m.factorial : ℝ) * deathProd (besselRate ν) m)
        = 1 * 1 * (φ ^ m / ((m.factorial : ℝ) * deathProd (besselRate ν) m)) := by ring
      _ = (Real.Gamma (ν + 1) / Real.Gamma (ν + 1)) * (φ ^ (-ν / 2) * φ ^ (ν / 2)) *
            (φ ^ m / ((m.factorial : ℝ) * deathProd (besselRate ν) m)) := by
          rw [div_self hΓ, hpow_cancel]
      _ = (Real.Gamma (ν + 1) * φ ^ (-ν / 2)) *
            (φ ^ m * φ ^ (ν / 2) /
              ((m.factorial : ℝ) * (Real.Gamma (ν + 1) * deathProd (besselRate ν) m))) := by ring
  rw [normConst_def]
  exact (hbessel.congr_fun hterm).tsum_eq

/-- Stationary PMF of the discrete Bessel distribution (`ν > -1`, `φ > 0`), expressed in terms of
`Real.besselI ν (2 * √φ)` and `Real.Gamma (m + ν + 1)`. -/
theorem burdenPMF_besselRate {φ ν : ℝ} (hφ : 0 < φ) (hν : -1 < ν) (m : ℕ) :
    burdenPMF φ (besselRate ν) m =
      (1 / Real.besselI ν (2 * √φ)) *
        (φ ^ ((m : ℝ) + ν / 2) / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + ν + 1))) := by
  have hI : Real.besselI ν (2 * √φ) ≠ 0 := (Real.besselI_pos hν (by positivity)).ne'
  have hΓ : Real.Gamma (ν + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hrpow_ne : φ ^ (-ν / 2) ≠ 0 := (Real.rpow_pos_of_pos hφ (-ν / 2)).ne'
  have hpow_div : φ ^ m / φ ^ (-ν / 2) = φ ^ ((m : ℝ) + ν / 2) := by
    rw [← Real.rpow_natCast φ m, ← Real.rpow_sub hφ]
    ring_nf
  rw [burdenPMF_apply, burdenWeight_apply, normConst_besselRate hφ hν]
  calc (φ ^ m / ((m.factorial : ℝ) * deathProd (besselRate ν) m)) /
        (Real.Gamma (ν + 1) * φ ^ (-ν / 2) * Real.besselI ν (2 * √φ))
      = (1 / Real.besselI ν (2 * √φ)) *
          ((φ ^ m / φ ^ (-ν / 2)) /
            ((m.factorial : ℝ) * (Real.Gamma (ν + 1) * deathProd (besselRate ν) m))) := by
        field_simp [hI, hΓ, hrpow_ne]
    _ = (1 / Real.besselI ν (2 * √φ)) *
          (φ ^ ((m : ℝ) + ν / 2) / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + ν + 1))) := by
        rw [hpow_div, Gamma_mul_deathProd_besselRate hν m]

/-- Discrete Bessel distribution on `ℕ` with parameters `(φ, ν)`. -/
def besselMeasure (φ ν : ℝ) : Measure ℕ :=
  burdenMeasure φ (besselRate ν)

/-- Definitional unfolding of `besselMeasure`. -/
lemma besselMeasure_def (φ ν : ℝ) :
    besselMeasure φ ν = burdenMeasure φ (besselRate ν) := by
  rfl

/-- Discrete Bessel distribution on `ℝ` with parameters `(φ, ν)`. -/
def besselRealMeasure (φ ν : ℝ) : Measure ℝ :=
  burdenRealMeasure φ (besselRate ν)

/-- Definitional unfolding of `besselRealMeasure`. -/
lemma besselRealMeasure_def (φ ν : ℝ) :
    besselRealMeasure φ ν = burdenRealMeasure φ (besselRate ν) := by
  rfl

/-- Mean-parametrised discrete Bessel distribution on `ℕ` with parameters `(μ, ν)`. -/
def besselMeanMeasure (μ ν : ℝ) : Measure ℕ :=
  burdenMeanMeasure μ (besselRate ν)

/-- Definitional unfolding of `besselMeanMeasure`. -/
lemma besselMeanMeasure_def (μ ν : ℝ) :
    besselMeanMeasure μ ν = burdenMeanMeasure μ (besselRate ν) := by
  rfl

/-- Mean-parametrised discrete Bessel distribution on `ℝ` with parameters `(μ, ν)`. -/
def besselMeanRealMeasure (μ ν : ℝ) : Measure ℝ :=
  burdenMeanRealMeasure μ (besselRate ν)

/-- Definitional unfolding of `besselMeanRealMeasure`. -/
lemma besselMeanRealMeasure_def (μ ν : ℝ) :
    besselMeanRealMeasure μ ν = burdenMeanRealMeasure μ (besselRate ν) := by
  rfl

end DiscreteBessel

end Papers.arxiv_2607_21931
