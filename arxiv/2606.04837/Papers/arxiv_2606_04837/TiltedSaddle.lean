module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Deelan Cunden, Noemi Cuppone,
   Giovanni Gramegna, Pierpaolo Vivo, "Maximal Minimal Spacing for Random Points",
   arXiv:2606.04837, https://arxiv.org/abs/2606.04837, DOI:
   https://doi.org/10.1007/s10955-026-03680-5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04837.Defs
public import Papers.arxiv_2606_04837.ResetWalk
public import Papers.arxiv_2606_04837.ExactFormula
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.GeneratingFunction

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Filter
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Moments.Variance

/-!
# Tilted First-Passage Law, Saddle-Point Uniqueness, and Local Expansion

Formalizes `\tau_1(s, z)`, uniqueness of `z(s)`, consecutive support
`{k₀, k₀ + 1}` and strict peak `|p_s(r e^{i\theta})| < p_s(r)`, positive-density sufficiency,
threshold monotonicity, `\psi(s) > 0`, and saddle-circle bounds (§§3.2, 6).

## Main declarations
* `tiltedPMF`, `tiltedMeasure`, `tiltedMean`, `tiltedVar`, `saddleRate`, `pgf_tiltedMeasure`,
  `tiltedMean_eq_integral`, `tiltedVar_eq_variance`: tilted law, PGF, and moments.
* `tiltedVar_pos_iff`, `strictMonoOn_tiltedMean`, `saddlePoint_unique`,
  `exists_consecutive_pos_firstPassageProb`, `strict_norm_tauPgf_lt`: uniqueness and strict peak.
* `firstPassageProb_pos_of_pos_tails`, `existsUnique_saddle_of_pos_tails`,
  `existsUnique_saddle_of_pos_density`, `prob_lt_pos_of_tiltedVar_pos`,
  `strictMonoOn_tiltedMean_one`, `saddle_one_iff`, `saddleRate_pos_of_ne_sStar`: positivity & `wts`.
* `phaseRatio`, `phaseRatio_isBigO`, `clog_phaseRatio_local_bound`,
  `clog_phaseRatio_saddle_isBigO`, `norm_phaseRatio_le_exp_neg_sq`,
  `norm_phaseRatio_lt_one_sub_of_abs_ge`: saddle-circle Taylor and off-peak bounds.

## Source correspondence (`MaxMinSpacing_arXiv.tex`, `arXiv:2606.04837`)
* `L502–528`, `L564–566`: tilted law, moments, positive-density remark.
* `L1169–1254`: consecutive support, strict peak, uniqueness, `eq:var_tauz`, Taylor & `eq:wts`.

## Formalization Notes
None.
-/

public section

open Finset MeasureTheory ProbabilityTheory Filter Set Complex Asymptotics
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2606_04837

private lemma ae_pos_parts {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hpos : ∀ᵐ ω ∂P, 0 < X ω) : (∀ᵐ ω ∂P, 0 ≤ X ω) ∧ P {ω | X ω = 0} < 1 :=
  ⟨hpos.mono fun _ h ↦ h.le, (show P {ω | X ω = 0} = 0 from measure_mono_null
    (fun _ (hx : X _ = 0) ↦ not_lt.mpr hx.le) (ae_iff.mp hpos)).symm ▸ zero_lt_one⟩

private lemma ae_forall_pos_of_identDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hpos : ∀ᵐ ω ∂P, 0 < T 0 ω) :
    ∀ᵐ ω ∂P, ∀ n, 0 < T n ω := ae_all_iff.mpr fun n ↦ by
  rw [ae_iff, show {ω | ¬0 < T n ω} = T n ⁻¹' Set.Iic 0 by ext; simp [not_lt]]
  exact ((hid n).measure_mem_eq measurableSet_Iic).trans (by
    rw [show (T 0 ⁻¹' Set.Iic 0) = {ω | T 0 ω ≤ 0} by ext; simp]; simpa [ae_iff, not_lt] using hpos)

private lemma pos_measure_of_pos_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Set Ω}
    (h : 0 < P.real S) : 0 < P S :=
  pos_iff_ne_zero.mpr fun h0 ↦ by simp [measureReal_def, h0] at h

private lemma pos_Ioo_measure_of_pos_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hpos : ∀ᵐ ω ∂P, 0 < X ω) {δ : ℝ} (h : 0 < P.real {ω | X ω < δ}) :
    0 < P {ω | 0 < X ω ∧ X ω < δ} := by
  rw [measure_congr (show {ω | 0 < X ω ∧ X ω < δ} =ᵐ[P] {ω | X ω < δ} from
    eventuallyEqSet_iff.mpr (hpos.mono fun _ hω ↦ by simp [hω]))]
  exact pos_measure_of_pos_real h

private lemma walkPos_eq_sum_fin (T : ℕ → ℝ) (n : ℕ) : walkPos T n = ∑ i : Fin n, T i.1 := by
  rw [walkPos_def, Fin.sum_univ_eq_sum_range]

private lemma norm_real_mul_cexp_I {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-! ### Exponentially tilted law (`eq:TiltedMeanVar`) -/

/-- Exponentially tilted first-passage probability mass `\mathbb{P}(\tau_1(s, r) = k)`. -/
noncomputable def tiltedPMF {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ) (P : Measure Ω)
    (s r : ℝ) (k : ℕ) : ℝ := firstPassageProb T P s k * r ^ k / tauPgfReal T P s r

/-- Definitional unfolding of `tiltedPMF`. -/
theorem tiltedPMF_def {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ) (P : Measure Ω)
    (s r : ℝ) (k : ℕ) :
    tiltedPMF T P s r k = firstPassageProb T P s k * r ^ k / tauPgfReal T P s r := (rfl)

@[simp] theorem tiltedPMF_zero {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ) (P : Measure Ω)
    (s r : ℝ) : tiltedPMF T P s r 0 = 0 := by simp [tiltedPMF_def]

/-- Nonnegativity of `tiltedPMF` for `0 ≤ r`. -/
theorem tiltedPMF_nonneg {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ) (P : Measure Ω)
    {s r : ℝ} (hr : 0 ≤ r) (k : ℕ) : 0 ≤ tiltedPMF T P s r k :=
  div_nonneg (mul_nonneg (firstPassageProb_nonneg T P s k) (pow_nonneg hr k))
    (tauPgfReal_def T P s r ▸ tsum_nonneg fun j ↦
      mul_nonneg (firstPassageProb_nonneg T P s j) (pow_nonneg hr j))

/-- At `r = 1`, `tiltedPMF` agrees with `firstPassageProb` under non-explosion. -/
theorem tiltedPMF_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ}
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hnn : ∀ᵐ ω ∂P, 0 ≤ T 0 ω)
    (hzero : P {ω | T 0 ω = 0} < 1) (s : ℝ) (k : ℕ) :
    tiltedPMF T P s 1 k = firstPassageProb T P s k := by
  simp [tiltedPMF_def, tauPgfReal_one_eq_one hT hindep hid hnn hzero s]

/-- Exponentially tilted first-passage probability measure `\tau_1(s, r)` on `ℕ`. -/
noncomputable def tiltedMeasure {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ) (P : Measure Ω)
    (s r : ℝ) : Measure ℕ :=
  Measure.sum fun k ↦ ENNReal.ofReal (tiltedPMF T P s r k) • Measure.dirac k

/-- Definitional unfolding of `tiltedMeasure`. -/
theorem tiltedMeasure_def {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ) (P : Measure Ω)
    (s r : ℝ) : tiltedMeasure T P s r =
      Measure.sum fun k ↦ ENNReal.ofReal (tiltedPMF T P s r k) • Measure.dirac k := (rfl)

@[simp] theorem tiltedMeasure_singleton {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ)
    (P : Measure Ω) (s r : ℝ) (k : ℕ) :
    tiltedMeasure T P s r {k} = ENNReal.ofReal (tiltedPMF T P s r k) :=
  tiltedMeasure_def T P s r ▸ Measure.sum_smul_dirac_singleton

theorem tiltedMeasure_singleton_zero {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ)
    (P : Measure Ω) (s r : ℝ) : tiltedMeasure T P s r {0} = 0 := by simp

theorem tiltedMeasure_real_singleton {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ)
    (P : Measure Ω) {s r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    (tiltedMeasure T P s r).real {k} = tiltedPMF T P s r k := by
  rw [measureReal_def, tiltedMeasure_singleton, ENNReal.toReal_ofReal (tiltedPMF_nonneg T P hr k)]

/-- `tiltedMeasure T P s r` assigns zero mass to `(Set.Ici 1)ᶜ = {0}`. -/
theorem tiltedMeasure_compl_Ici_one {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ)
    (P : Measure Ω) (s r : ℝ) : tiltedMeasure T P s r (Set.Ici 1)ᶜ = 0 := by
  rw [show (Set.Ici (1 : ℕ))ᶜ = {0} by ext k; simp, tiltedMeasure_singleton_zero]

/-- Almost surely under `tiltedMeasure T P s r`, `1 ≤ k`. -/
theorem ae_one_le_tiltedMeasure {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ) (P : Measure Ω)
    (s r : ℝ) : ∀ᵐ k ∂(tiltedMeasure T P s r), 1 ≤ k := by
  rw [ae_iff]; convert tiltedMeasure_singleton_zero T P s r using 2; ext k; simp

/-- Mean `\mu(r, s) = r p_s'(r) / p_s(r)` of the exponentially tilted law. -/
noncomputable def tiltedMean {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ) (P : Measure Ω)
    (s r : ℝ) : ℝ := r * deriv (tauPgfReal T P s) r / tauPgfReal T P s r

/-- Definitional unfolding of `tiltedMean`. -/
theorem tiltedMean_def {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ) (P : Measure Ω)
    (s r : ℝ) : tiltedMean T P s r = r * deriv (tauPgfReal T P s) r / tauPgfReal T P s r := (rfl)

/-- Variance `\sigma^2(s, r) = r \frac{d}{dr} \mu(r, s)` of the exponentially tilted law. -/
noncomputable def tiltedVar {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ) (P : Measure Ω)
    (s r : ℝ) : ℝ := r * deriv (tiltedMean T P s) r

/-- Definitional unfolding of `tiltedVar`. -/
theorem tiltedVar_def {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ) (P : Measure Ω)
    (s r : ℝ) : tiltedVar T P s r = r * deriv (tiltedMean T P s) r := (rfl)

/-- Saddle-point rate function `\psi(s) = \ln r - \alpha \log p_s(r)`. -/
noncomputable def saddleRate (α p_s r : ℝ) : ℝ := Real.log r - α * Real.log p_s

/-- Definitional unfolding of `saddleRate`. -/
theorem saddleRate_def (α p_s r : ℝ) : saddleRate α p_s r = Real.log r - α * Real.log p_s := (rfl)

@[simp] theorem saddleRate_one (α : ℝ) : saddleRate α 1 1 = 0 := by simp [saddleRate_def]

/-- Under non-explosion, some `k ≥ 1` has strictly positive first-passage probability. -/
theorem exists_pos_firstPassageProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hnn : ∀ᵐ ω ∂P, 0 ≤ T 0 ω)
    (hzero : P {ω | T 0 ω = 0} < 1) (s : ℝ) : ∃ k : ℕ, 1 ≤ k ∧ 0 < firstPassageProb T P s k := by
  have hsum := tsum_firstPassageProb hT hindep hid hnn hzero s; by_contra hno; push Not at hno
  have hall : ∀ k : ℕ, firstPassageProb T P s k = 0 := fun
    | 0 => firstPassageProb_zero T P s
    | k + 1 => le_antisymm (hno (k + 1) (Nat.succ_pos k)) (firstPassageProb_nonneg T P s _)
  simp [hall] at hsum

private lemma integral_tiltedMeasure_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {T : ℕ → Ω → ℝ}
    {P : Measure Ω} {s r : ℝ} (hr : 0 ≤ r) {f : ℕ → ℝ}
    (hf : Integrable f (tiltedMeasure T P s r)) :
    (∫ k : ℕ, f k ∂(tiltedMeasure T P s r)) = ∑' k : ℕ, f k * tiltedPMF T P s r k :=
  (integral_countable hf).trans <| tsum_congr fun k ↦ by
    rw [tiltedMeasure_real_singleton T P hr k, smul_eq_mul, mul_comm]

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ}
variable (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
variable (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hpos : ∀ᵐ ω ∂P, 0 < T 0 ω)
include hT hindep hid hpos

/-- For `0 < r`, `0 < s`, and `0 < T 0` a.e., `tauPgfReal T P s r > 0`. -/
theorem tauPgfReal_pos {s r : ℝ} (hs : 0 < s) (hr : 0 < r) : 0 < tauPgfReal T P s r :=
  let ⟨hnn, hz⟩ := ae_pos_parts hpos
  let ⟨k, _, hk⟩ := exists_pos_firstPassageProb hT hindep hid hnn hz s
  tauPgfReal_def T P s r ▸ (mul_pos hk (pow_pos hr k)).trans_le
    ((summable_tauPgfReal_of_ae_pos hT hindep hid hpos hs r).le_tsum k fun j _ ↦
      mul_nonneg (firstPassageProb_nonneg T P s j) (pow_nonneg hr.le j))

/-- For `0 < r`, `0 < s`, and `0 < T 0` a.e., `tauPgfReal T P s r ≠ 0`. -/
theorem tauPgfReal_ne_zero {s r : ℝ} (hs : 0 < s) (hr : 0 < r) : tauPgfReal T P s r ≠ 0 :=
  (tauPgfReal_pos hT hindep hid hpos hs hr).ne'

/-- Positivity equivalence `0 < tiltedPMF T P s r k ↔ 0 < firstPassageProb T P s k`. -/
theorem tiltedPMF_pos_iff {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (k : ℕ) :
    0 < tiltedPMF T P s r k ↔ 0 < firstPassageProb T P s k := by
  rw [tiltedPMF_def, div_pos_iff_of_pos_right (tauPgfReal_pos hT hindep hid hpos hs hr),
    mul_pos_iff_of_pos_right (pow_pos hr k)]

/-- The tilted PMF weights sum to `1` for `0 < r`. -/
theorem hasSum_tiltedPMF {s r : ℝ} (hs : 0 < s) (hr : 0 < r) : HasSum (tiltedPMF T P s r) 1 := by
  have hdiv := (summable_tauPgfReal_of_ae_pos hT hindep hid hpos hs r).hasSum.div_const
    (tauPgfReal T P s r)
  rw [← tauPgfReal_def, div_self (tauPgfReal_ne_zero hT hindep hid hpos hs hr)] at hdiv
  exact hdiv.congr_fun fun k ↦ (tiltedPMF_def T P s r k).symm

/-- `∑' k, tiltedPMF T P s r k = 1` for `0 < r`. -/
theorem tsum_tiltedPMF {s r : ℝ} (hs : 0 < s) (hr : 0 < r) : ∑' k : ℕ, tiltedPMF T P s r k = 1 :=
  (hasSum_tiltedPMF hT hindep hid hpos hs hr).tsum_eq

/-- For `0 < s`, `0 < r`, and `0 < T 0` a.e., `tiltedMeasure T P s r` is a probability measure. -/
theorem isProbabilityMeasure_tiltedMeasure {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    IsProbabilityMeasure (tiltedMeasure T P s r) := ⟨by
  rw [tiltedMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ tiltedPMF_nonneg T P hr.le k)
      (hasSum_tiltedPMF hT hindep hid hpos hs hr).summable,
    tsum_tiltedPMF hT hindep hid hpos hs hr, ENNReal.ofReal_one]⟩

/-- `tiltedMeasure T P s r` is supported on `Set.Ici 1`. -/
theorem tiltedMeasure_Ici_one {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    tiltedMeasure T P s r (Set.Ici 1) = 1 :=
  have := isProbabilityMeasure_tiltedMeasure hT hindep hid hpos hs hr
  (prob_compl_eq_zero_iff (μ := tiltedMeasure T P s r) measurableSet_Ici).mp
    (tiltedMeasure_compl_Ici_one T P s r)

/-- At `r = 1`, `tiltedMeasure T P s 1` is the law of `firstPassageNat (walkPos (T · ω)) s`. -/
theorem tiltedMeasure_one_eq_map (s : ℝ) :
    tiltedMeasure T P s 1 = P.map (fun ω ↦ firstPassageNat (walkPos fun j ↦ T j ω) s) := by
  have := hindep.isProbabilityMeasure; obtain ⟨hnn, hzero⟩ := ae_pos_parts hpos
  have hae := ae_crossingTime_lt_top hindep hid hnn hzero s 1
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [tiltedMeasure_singleton, tiltedPMF_one hT hindep hid hnn hzero s k,
    firstPassageProb_eq_firstPassageNat_of_ae T s hae k,
    Measure.map_apply (measurable_firstPassageNat (measurable_walkPos hT) s)
      (measurableSet_singleton k), measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]; rfl

/-- Every power `k ↦ w ^ k` is integrable under `tiltedMeasure T P s r`. -/
theorem integrable_pow_tiltedMeasure {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (w : ℝ) :
    Integrable (fun k : ℕ ↦ w ^ k) (tiltedMeasure T P s r) :=
  tiltedMeasure_def T P s r ▸ integrable_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top)
    (((summable_tauPgfReal_of_ae_pos hT hindep hid hpos hs (|w| * r)).div_const
      (tauPgfReal T P s r)).congr fun k ↦ by
      rw [ENNReal.toReal_ofReal (tiltedPMF_nonneg T P hr.le k), tiltedPMF_def,
        Real.norm_eq_abs, abs_pow, mul_pow]; ring)

/-- Every exponential `k ↦ Real.exp (t * k)` is integrable under `tiltedMeasure T P s r`. -/
theorem integrable_exp_mul_tiltedMeasure {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (t : ℝ) :
    Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ))) (tiltedMeasure T P s r) := by
  simpa only [mul_comm t, Real.exp_nat_mul] using
    integrable_pow_tiltedMeasure hT hindep hid hpos hs hr (Real.exp t)

/-- Every polynomial moment `k ↦ (k : ℝ) ^ n` is integrable under `tiltedMeasure T P s r`. -/
theorem integrable_natCast_pow_tiltedMeasure {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (n : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ n) (tiltedMeasure T P s r) :=
  ProbabilityTheory.integrable_pow_of_integrable_exp_mul one_ne_zero
    (integrable_exp_mul_tiltedMeasure hT hindep hid hpos hs hr 1)
    (integrable_exp_mul_tiltedMeasure hT hindep hid hpos hs hr (-1)) n

/-- The identity `k ↦ (k : ℝ)` belongs to `L²(tiltedMeasure T P s r)`. -/
theorem memLp_natCast_tiltedMeasure {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (tiltedMeasure T P s r) :=
  (memLp_two_iff_integrable_sq (by fun_prop)).mpr (by
    simpa only [Real.norm_eq_abs, sq_abs] using
      integrable_natCast_pow_tiltedMeasure hT hindep hid hpos hs hr 2)

/-- Real PGF of the tilted law (`L509`): `\mathbb{E}[w^{\tau_1(s, r)}] = p_s(w r) / p_s(r)`. -/
theorem pgf_tiltedMeasure {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (w : ℝ) :
    TauCeti.Probability.pgf id (tiltedMeasure T P s r) w =
      tauPgfReal T P s (w * r) / tauPgfReal T P s r := by
  rw [← (TauCeti.Probability.hasSum_pgf_of_integrable (tiltedMeasure T P s r)
      (integrable_pow_tiltedMeasure hT hindep hid hpos hs hr w)).tsum_eq,
    tauPgfReal_def, ← tsum_div_const]
  exact tsum_congr fun k ↦ by
    rw [tiltedMeasure_real_singleton T P hr.le k, tiltedPMF_def, mul_pow]; ring

/-- Complex series expansion of the tilted generating function (`L509`) for all `w : ℂ`. -/
theorem hasSum_tiltedPMF_mul_pow_complex {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (w : ℂ) :
    HasSum (fun k : ℕ ↦ (tiltedPMF T P s r k : ℂ) * w ^ k)
      (tauPgf T P s (w * (r : ℂ)) / (tauPgfReal T P s r : ℂ)) :=
  have hp := Complex.ofReal_ne_zero.mpr (tauPgfReal_ne_zero hT hindep hid hpos hs hr)
  (tauPgf_def T P s _ ▸ (summable_tauPgf_of_ae_pos hT hindep hid hpos hs
    (w * (r : ℂ))).hasSum.div_const (tauPgfReal T P s r : ℂ)).congr_fun fun k ↦ by
      rw [tiltedPMF_def]; push_cast; field_simp [hp]; ring

/-- Complex integral formula for the tilted generating function for all `w : ℂ`. -/
theorem integral_pow_complex_tiltedMeasure {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (w : ℂ) :
    (∫ k : ℕ, w ^ k ∂(tiltedMeasure T P s r)) =
      tauPgf T P s (w * (r : ℂ)) / (tauPgfReal T P s r : ℂ) := by
  have hint : Integrable (fun k : ℕ ↦ ‖w ^ k‖) (tiltedMeasure T P s r) := by
    simpa only [norm_pow] using integrable_pow_tiltedMeasure hT hindep hid hpos hs hr ‖w‖
  rw [integral_countable (hint.mono' (by fun_prop) (ae_of_all _ fun _ ↦ le_rfl))]
  simpa [tiltedMeasure_real_singleton T P hr.le, Complex.real_smul] using
    (hasSum_tiltedPMF_mul_pow_complex hT hindep hid hpos hs hr w).tsum_eq

/-! ### Derivatives of `p_s` and `\label{eq:TiltedMeanVar}` -/

/-- Termwise `n`-th derivative of `tauPgfReal T P s` on `ℝ` when `0 < T 0` a.e. -/
theorem iteratedDeriv_tauPgfReal_eq_tsum {s : ℝ} (hs : 0 < s) (n : ℕ) (r : ℝ) :
    iteratedDeriv n (tauPgfReal T P s) r =
      ∑' k : ℕ, (k.descFactorial n : ℝ) * firstPassageProb T P s k * r ^ (k - n) :=
  (hasFPowerSeriesOnBall_tauPgfReal_of_ae_pos hT hindep hid hpos
    hs).iteratedDeriv_eq_tsum_descFactorial_mul_pow (by simp) n

/-- Termwise `n`-th derivative of `tauPgf T P s` on `ℂ` when `0 < T 0` a.e. -/
theorem iteratedDeriv_tauPgf_eq_tsum {s : ℝ} (hs : 0 < s) (n : ℕ) (z : ℂ) :
    iteratedDeriv n (tauPgf T P s) z =
      ∑' k : ℕ, (k.descFactorial n : ℂ) * (firstPassageProb T P s k : ℂ) * z ^ (k - n) :=
  (hasFPowerSeriesOnBall_tauPgf_of_ae_pos hT hindep hid hpos
    hs).iteratedDeriv_eq_tsum_descFactorial_mul_pow (by simp) n

/-- On real inputs, `iteratedDeriv n` of `tauPgf` agrees with `tauPgfReal`. -/
theorem iteratedDeriv_tauPgf_ofReal_eq {s : ℝ} (hs : 0 < s) (n : ℕ) (r : ℝ) :
    iteratedDeriv n (tauPgf T P s) (r : ℂ) =
      Complex.ofReal (iteratedDeriv n (tauPgfReal T P s) r) := by
  rw [iteratedDeriv_tauPgf_eq_tsum hT hindep hid hpos hs n (r : ℂ),
    iteratedDeriv_tauPgfReal_eq_tsum hT hindep hid hpos hs n r, Complex.ofReal_tsum]
  exact tsum_congr fun k ↦ by push_cast; rfl

/-- First derivative of `tauPgfReal` as a power series. -/
theorem deriv_tauPgfReal_eq_tsum {s : ℝ} (hs : 0 < s) (r : ℝ) :
    deriv (tauPgfReal T P s) r = ∑' k : ℕ, (k : ℝ) * firstPassageProb T P s k * r ^ (k - 1) := by
  simpa only [← iteratedDeriv_one, Nat.descFactorial_one] using
    iteratedDeriv_tauPgfReal_eq_tsum hT hindep hid hpos hs 1 r

private lemma summable_tilted_mul_natCast_pow {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (n : ℕ) :
    Summable fun k : ℕ ↦ (k : ℝ) ^ n * tiltedPMF T P s r k :=
  (MeasureTheory.summable_measureReal_mul_norm_of_integrable
    (integrable_natCast_pow_tiltedMeasure hT hindep hid hpos hs hr n)).congr fun k ↦ by
    rw [tiltedMeasure_real_singleton T P hr.le k, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (Nat.cast_nonneg k) n), mul_comm]

/-- Series identity for `tiltedMean`: `\mu(r, s) = \sum_k k \, \mathbb{P}(\tau_1(s, r) = k)`. -/
theorem tiltedMean_eq_tsum {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    tiltedMean T P s r = ∑' k : ℕ, (k : ℝ) * tiltedPMF T P s r k := by
  have hp := tauPgfReal_pos hT hindep hid hpos hs hr
  rw [tiltedMean_def, deriv_tauPgfReal_eq_tsum hT hindep hid hpos hs r,
    ← tsum_mul_left, ← tsum_div_const]
  exact tsum_congr fun
    | 0 => by simp [tiltedPMF_zero]
    | k + 1 => by rw [Nat.succ_sub_one, tiltedPMF_def, pow_succ']; field_simp [hp.ne']

/-- `\label{eq:TiltedMeanVar}` (mean): `\mu(r, s) = \mathbb{E}[\tau_1(s, r)]`. -/
theorem tiltedMean_eq_integral {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    tiltedMean T P s r = ∫ k : ℕ, (k : ℝ) ∂(tiltedMeasure T P s r) := by
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) (tiltedMeasure T P s r) := by
    simpa only [pow_one] using integrable_natCast_pow_tiltedMeasure hT hindep hid hpos hs hr 1
  rw [integral_tiltedMeasure_eq_tsum hr.le hint, tiltedMean_eq_tsum hT hindep hid hpos hs hr]

/-- Every tilted law satisfies `1 ≤ tiltedMean T P s r`. -/
theorem one_le_tiltedMean {s r : ℝ} (hs : 0 < s) (hr : 0 < r) : 1 ≤ tiltedMean T P s r := by
  have := isProbabilityMeasure_tiltedMeasure hT hindep hid hpos hs hr
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) (tiltedMeasure T P s r) := by
    simpa only [pow_one] using integrable_natCast_pow_tiltedMeasure hT hindep hid hpos hs hr 1
  rw [tiltedMean_eq_integral hT hindep hid hpos hs hr]
  calc (1 : ℝ) = ∫ _k : ℕ, (1 : ℝ) ∂(tiltedMeasure T P s r) := by simp
    _ ≤ ∫ k : ℕ, (k : ℝ) ∂(tiltedMeasure T P s r) := integral_mono_ae (integrable_const 1) hint
        ((ae_one_le_tiltedMeasure T P s r).mono fun _ hk ↦ Nat.one_le_cast.mpr hk)

/-- On `(0, ∞)`, `r ↦ tiltedMean T P s r` is real-analytic. -/
theorem analyticOnNhd_tiltedMean {s : ℝ} (hs : 0 < s) :
    AnalyticOnNhd ℝ (tiltedMean T P s) (Set.Ioi 0) :=
  fun r hr ↦ let hp := analyticOnNhd_tauPgfReal hT hindep hid hpos hs
    (analyticAt_id.mul (hp.deriv r trivial)).div (hp r trivial)
      (tauPgfReal_ne_zero hT hindep hid hpos hs hr)

/-- On `(0, ∞)`, `r ↦ tiltedMean T P s r` is differentiable. -/
theorem differentiableOn_tiltedMean {s : ℝ} (hs : 0 < s) :
    DifferentiableOn ℝ (tiltedMean T P s) (Set.Ioi 0) :=
  (analyticOnNhd_tiltedMean hT hindep hid hpos hs).differentiableOn

/-- On `(0, ∞)`, `r ↦ tiltedMean T P s r` is continuous. -/
theorem continuousOn_tiltedMean {s : ℝ} (hs : 0 < s) :
    ContinuousOn (tiltedMean T P s) (Set.Ioi 0) :=
  (analyticOnNhd_tiltedMean hT hindep hid hpos hs).continuousOn

private lemma tauPgfReal_second_moment_eq {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    (r * deriv (tauPgfReal T P s) r + r ^ 2 * iteratedDeriv 2 (tauPgfReal T P s) r) /
        tauPgfReal T P s r = ∑' k : ℕ, (k : ℝ) ^ 2 * tiltedPMF T P s r k := by
  have hp0 := tauPgfReal_pos hT hindep hid hpos hs hr
  have h1 := summable_tilted_mul_natCast_pow hT hindep hid hpos hs hr 1
  have h2 := summable_tilted_mul_natCast_pow hT hindep hid hpos hs hr 2
  have hsum1 : Summable fun k : ℕ ↦ (k : ℝ) * firstPassageProb T P s k * r ^ (k - 1) :=
    (h1.mul_left (tauPgfReal T P s r / r)).congr fun
      | 0 => by simp [tiltedPMF_zero]
      | k + 1 => by
        rw [tiltedPMF_def, pow_one, Nat.succ_sub_one, pow_succ']; field_simp [hr.ne', hp0.ne']
  have hsum2 : Summable fun k : ℕ ↦
      (k.descFactorial 2 : ℝ) * firstPassageProb T P s k * r ^ (k - 2) :=
    ((h2.sub h1).mul_left (tauPgfReal T P s r / r ^ 2)).congr fun
      | 0 => by simp [tiltedPMF_zero]
      | 1 => by simp [tiltedPMF_def]
      | k + 2 => by rw [tiltedPMF_def, Nat.descFactorial_succ, Nat.descFactorial_one]; push_cast
                    rw [pow_add]; field_simp [hr.ne', hp0.ne']; ring
  rw [deriv_tauPgfReal_eq_tsum hT hindep hid hpos hs r,
    iteratedDeriv_tauPgfReal_eq_tsum hT hindep hid hpos hs 2 r, ← hsum1.tsum_mul_left,
    ← hsum2.tsum_mul_left, ← (hsum1.mul_left r).tsum_add (hsum2.mul_left _), ← tsum_div_const]
  exact tsum_congr fun
    | 0 => by simp [tiltedPMF_zero]
    | 1 => by simp [tiltedPMF_def]; ring
    | k + 2 => by rw [tiltedPMF_def, Nat.descFactorial_succ, Nat.descFactorial_one]; push_cast
                  rw [pow_succ', pow_add]; field_simp [hp0.ne']; ring

/-- Second-moment formula for `tiltedVar`: `\sigma^2(s, r) = \mathbb{E}[\tau_1^2] - \mu^2`. -/
theorem tiltedVar_eq_secondMoment_sub {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    tiltedVar T P s r = (∑' k : ℕ, (k : ℝ) ^ 2 * tiltedPMF T P s r k) - tiltedMean T P s r ^ 2 := by
  have hp0 := tauPgfReal_pos hT hindep hid hpos hs hr
  have hdp : HasDerivAt (deriv (tauPgfReal T P s)) (iteratedDeriv 2 (tauPgfReal T P s) r) r := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((analyticOnNhd_tauPgfReal hT hindep hid hpos hs).deriv r
      trivial).differentiableAt.hasDerivAt
  have hq := ((hasDerivAt_id' r).mul hdp).div
    (differentiable_tauPgfReal hT hindep hid hpos hs r).hasDerivAt hp0.ne'
  have htm : deriv (tiltedMean T P s) r = _ := (hq.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ (tiltedMean_def T P s x).symm)).deriv
  rw [← tauPgfReal_second_moment_eq hT hindep hid hpos hs hr, tiltedVar_def, htm, tiltedMean_def]
  simp only [Pi.mul_apply]; field_simp [hp0.ne']

/-- Integral difference identity for `tiltedVar`. -/
theorem tiltedVar_eq_integral_sq_sub {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    tiltedVar T P s r = (∫ k : ℕ, (k : ℝ) ^ 2 ∂(tiltedMeasure T P s r)) -
      (∫ k : ℕ, (k : ℝ) ∂(tiltedMeasure T P s r)) ^ 2 := by
  rw [tiltedVar_eq_secondMoment_sub hT hindep hid hpos hs hr,
    tiltedMean_eq_integral hT hindep hid hpos hs hr, integral_tiltedMeasure_eq_tsum hr.le
      (integrable_natCast_pow_tiltedMeasure hT hindep hid hpos hs hr 2)]

/-- `\label{eq:TiltedMeanVar}` (variance): `\sigma^2(s, r) = \mathrm{Var}[\tau_1(s, r)]`. -/
theorem tiltedVar_eq_variance {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    tiltedVar T P s r = variance (fun k : ℕ ↦ (k : ℝ)) (tiltedMeasure T P s r) := by
  have := isProbabilityMeasure_tiltedMeasure hT hindep hid hpos hs hr
  rw [tiltedVar_eq_integral_sq_sub hT hindep hid hpos hs hr,
    variance_eq_sub (memLp_natCast_tiltedMeasure hT hindep hid hpos hs hr)]; simp [Pi.pow_apply]

/-- Series identity for `tiltedVar`:
`\sigma^2(s, r) = \sum_k (k - \mu(r, s))^2 \mathbb{P}(\tau_1(s, r) = k)`. -/
theorem tiltedVar_eq_tsum {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    tiltedVar T P s r = ∑' k : ℕ, ((k : ℝ) - tiltedMean T P s r) ^ 2 * tiltedPMF T P s r k := by
  have := isProbabilityMeasure_tiltedMeasure hT hindep hid hpos hs hr
  have hL2 := memLp_natCast_tiltedMeasure hT hindep hid hpos hs hr
  rw [tiltedVar_eq_variance hT hindep hid hpos hs hr, variance_eq_integral hL2.aemeasurable,
    ← tiltedMean_eq_integral hT hindep hid hpos hs hr, integral_tiltedMeasure_eq_tsum hr.le
      (tiltedMean_eq_integral hT hindep hid hpos hs hr ▸
        (memLp_two_iff_integrable_sq (by fun_prop)).mp (hL2.sub (memLp_const _)))]

/-- Nonnegativity of `tiltedVar` for `0 < r`. -/
theorem tiltedVar_nonneg {s r : ℝ} (hs : 0 < s) (hr : 0 < r) : 0 ≤ tiltedVar T P s r :=
  (tiltedVar_eq_variance hT hindep hid hpos hs hr).symm ▸ variance_nonneg _ _

/-- Derivative of `r ↦ -saddleRate α (tauPgfReal T P s r) r`. -/
theorem hasDerivAt_neg_saddleRate {s : ℝ} (hs : 0 < s) (α : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x ↦ α * Real.log (tauPgfReal T P s x) - Real.log x)
      ((α * tiltedMean T P s r - 1) / r) r := by
  have hp0 := tauPgfReal_pos hT hindep hid hpos hs hr
  convert (((differentiable_tauPgfReal hT hindep hid hpos hs r).hasDerivAt.log hp0.ne').const_mul
    α).sub (Real.hasDerivAt_log hr.ne') using 1
  rw [tiltedMean_def]; field_simp [hr.ne', hp0.ne']

/-- `\label{eq:var_tauz}` (`L1215`): at `\alpha \mu(r, s) = 1`,
`g''(r) = \alpha \sigma^2(s, r) / r^2`. -/
theorem iteratedDeriv_two_neg_saddleRate {s α r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (hsaddle : α * tiltedMean T P s r = 1) :
    iteratedDeriv 2 (fun x ↦ α * Real.log (tauPgfReal T P s x) - Real.log x) r =
      α * tiltedVar T P s r / r ^ 2 := by
  have hev : deriv (fun x ↦ α * Real.log (tauPgfReal T P s x) - Real.log x) =ᶠ[𝓝 r]
      fun x ↦ (α * tiltedMean T P s x - 1) / x := (isOpen_Ioi.eventually_mem hr).mono fun _ hx ↦
    (hasDerivAt_neg_saddleRate hT hindep hid hpos hs α hx).deriv
  have hq := ((((differentiableOn_tiltedMean hT hindep hid hpos hs).differentiableAt
    (Ioi_mem_nhds hr)).hasDerivAt.const_mul α).sub_const 1).div (hasDerivAt_id' r) hr.ne'
  change HasDerivAt (fun x ↦ (α * tiltedMean T P s x - 1) / x) _ r at hq
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hq.deriv, hsaddle, sub_self,
    zero_mul, sub_zero, tiltedVar_def]; ring

/-! ### Uniqueness, consecutive support, and strict peak on the circle -/

/-- `tiltedVar T P s r > 0` iff `firstPassageProb T P s` is positive at two distinct indices. -/
theorem tiltedVar_pos_iff {s r : ℝ} (hs : 0 < s) (hr : 0 < r) : 0 < tiltedVar T P s r ↔
    ∃ k₁ k₂ : ℕ, k₁ ≠ k₂ ∧ 0 < firstPassageProb T P s k₁ ∧ 0 < firstPassageProb T P s k₂ := by
  constructor
  · intro hvar; by_contra hno; push Not at hno; obtain ⟨hnn, hzero⟩ := ae_pos_parts hpos
    obtain ⟨k₀, _, hk₀⟩ := exists_pos_firstPassageProb hT hindep hid hnn hzero s
    have hpmf0 (k : ℕ) (hne : k ≠ k₀) : tiltedPMF T P s r k = 0 := by
      simp [tiltedPMF_def, le_antisymm (hno k₀ k hne.symm hk₀) (firstPassageProb_nonneg T P s k)]
    have hm : tiltedMean T P s r = k₀ := by
      rw [tiltedMean_eq_tsum hT hindep hid hpos hs hr,
        tsum_eq_single k₀ fun k hne ↦ by simp [hpmf0 k hne],
        (tsum_eq_single k₀ hpmf0).symm.trans (tsum_tiltedPMF hT hindep hid hpos hs hr), mul_one]
    exact hvar.ne' (by rw [tiltedVar_eq_tsum hT hindep hid hpos hs hr,
      tsum_eq_single k₀ fun k hne ↦ by simp [hpmf0 k hne], hm]; simp)
  · rintro ⟨k₁, k₂, hne, hk₁, hk₂⟩
    have hs1 : Summable fun k : ℕ ↦ (k : ℝ) * tiltedPMF T P s r k := by
      simpa only [pow_one] using summable_tilted_mul_natCast_pow hT hindep hid hpos hs hr 1
    have hsumm : Summable fun k : ℕ ↦ ((k : ℝ) - tiltedMean T P s r) ^ 2 * tiltedPMF T P s r k :=
      (((summable_tilted_mul_natCast_pow hT hindep hid hpos hs hr 2).sub
        (hs1.mul_left (2 * tiltedMean T P s r))).add ((hasSum_tiltedPMF hT hindep hid hpos hs
          hr).summable.mul_left (tiltedMean T P s r ^ 2))).congr fun k ↦ by ring
    refine lt_of_le_of_ne (tiltedVar_nonneg hT hindep hid hpos hs hr) fun heq ↦ ?_
    rw [eq_comm, tiltedVar_eq_tsum hT hindep hid hpos hs hr] at heq
    have hterm_eq (k : ℕ) (hk : 0 < firstPassageProb T P s k) : (k : ℝ) = tiltedMean T P s r :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (le_antisymm (heq ▸ hsumm.le_tsum k
        fun j _ ↦ mul_nonneg (sq_nonneg _) (tiltedPMF_nonneg T P (s := s) hr.le j))
        (mul_nonneg (sq_nonneg _) (tiltedPMF_nonneg T P (s := s) hr.le k)))).resolve_right
        ((tiltedPMF_pos_iff hT hindep hid hpos hs hr k).mpr hk).ne'))
    exact hne (Nat.cast_injective ((hterm_eq k₁ hk₁).trans (hterm_eq k₂ hk₂).symm))

/-- Positivity of `tiltedVar` transfers across any positive tilts `r₁, r₂ > 0`. -/
theorem tiltedVar_pos_of_pos {s r₁ r₂ : ℝ} (hs : 0 < s) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hvar : 0 < tiltedVar T P s r₁) : 0 < tiltedVar T P s r₂ :=
  (tiltedVar_pos_iff hT hindep hid hpos hs hr₂).mpr
    ((tiltedVar_pos_iff hT hindep hid hpos hs hr₁).mp hvar)

/-- Strict monotonicity of `r ↦ tiltedMean T P s r` on `(0, ∞)` under nondegeneracy. -/
theorem strictMonoOn_tiltedMean {s : ℝ} (hs : 0 < s) (hnonconst : ∃ k₁ k₂ : ℕ, k₁ ≠ k₂ ∧
    0 < firstPassageProb T P s k₁ ∧ 0 < firstPassageProb T P s k₂) :
    StrictMonoOn (tiltedMean T P s) (Set.Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0) (continuousOn_tiltedMean hT hindep hid hpos hs)
    fun r hr ↦ by
      rw [interior_Ioi] at hr
      rw [eq_div_of_mul_eq hr.ne' ((mul_comm _ r).trans (tiltedVar_def T P s r).symm)]
      exact div_pos ((tiltedVar_pos_iff hT hindep hid hpos hs hr).mpr hnonconst) hr

/-- Strict monotonicity of `r ↦ tiltedMean T P s r` on `(0, ∞)` given `0 < tiltedVar T P s r₀`. -/
theorem strictMonoOn_tiltedMean_of_tiltedVar_pos {s r₀ : ℝ} (hs : 0 < s) (hr₀ : 0 < r₀)
    (hvar : 0 < tiltedVar T P s r₀) : StrictMonoOn (tiltedMean T P s) (Set.Ioi 0) :=
  strictMonoOn_tiltedMean hT hindep hid hpos hs
    ((tiltedVar_pos_iff hT hindep hid hpos hs hr₀).mp hvar)

/-- Uniqueness of the positive solution `z > 0` to `\alpha \mu(z, s) = 1` (`L1211`). -/
theorem saddlePoint_unique {s α z₁ z₂ : ℝ} (hs : 0 < s) (hα : α ≠ 0) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (heq₁ : α * tiltedMean T P s z₁ = 1) (heq₂ : α * tiltedMean T P s z₂ = 1)
    (hvar : 0 < tiltedVar T P s z₁) : z₁ = z₂ :=
  (strictMonoOn_tiltedMean_of_tiltedVar_pos hT hindep hid hpos hs hz₁ hvar).injOn hz₁ hz₂
    (mul_left_cancel₀ hα (heq₁.trans heq₂.symm))

end

private noncomputable def swapPrefixIdx (k₀ : ℕ) (j : Fin k₀) (r : Fin (k₀ + 1)) : ℕ :=
  if r.1 ≤ j.1 then k₀ + r.1 else if r.1 < k₀ then r.1 else j.1

private lemma swapPrefixIdx_inj (k₀ : ℕ) (j : Fin k₀) :
    Function.Injective (swapPrefixIdx k₀ j) := fun _ _ h ↦ by
  dsimp only [swapPrefixIdx] at h; split_ifs at h <;> exact Fin.ext (by omega)

private lemma sum_swapPrefix_add_last {k₀ : ℕ} (t u : Fin k₀ → ℝ) (j : Fin k₀) :
    (∑ r : Fin k₀, if r.1 ≤ j.1 then u r else t r) + t j =
      (∑ r : Fin k₀, if r.1 < j.1 then u r else t r) + u j := by
  have h1 : (∑ r : Fin k₀, if r.1 ≤ j.1 then u r else t r) -
      (∑ r : Fin k₀, if r.1 < j.1 then u r else t r) = u j - t j := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j (fun r _ hrj ↦ by
      have : r.1 ≠ j.1 := fun h ↦ hrj (Fin.ext h)
      by_cases hlt : r.1 < j.1 <;> [simp [hlt, hlt.le]; simp [hlt, show ¬r.1 ≤ j.1 by omega]])
      (fun h ↦ absurd (Finset.mem_univ j) h)]; simp
  linarith

section
open TauCeti.Probability (blockSigma measurable_blockSigma_of_mem indep_blockSigma_of_disjoint)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ}
variable (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
variable (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hpos : ∀ᵐ ω ∂P, 0 < T 0 ω)
include hT hindep hid hpos

/-- Consecutive positive support `{k₀, k₀ + 1}` (`L1170–1216`): under positive i.i.d.
increments and positive variance, some `k₀ ≥ 1` has `p_{k₀}(s) > 0` and `p_{k₀ + 1}(s) > 0`. -/
theorem exists_consecutive_pos_firstPassageProb {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (hvar : 0 < tiltedVar T P s r) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ 0 < firstPassageProb T P s k₀ ∧ 0 < firstPassageProb T P s (k₀ + 1) := by
  have := hindep.isProbabilityMeasure; classical
  obtain ⟨k₁, k₂, hne, hk₁, hk₂⟩ := (tiltedVar_pos_iff hT hindep hid hpos hs hr).mp hvar
  have hex : ∃ k : ℕ, 0 < firstPassageProb T P s k := ⟨k₁, hk₁⟩; let k₀ : ℕ := Nat.find hex
  have hk₀_pos_prob : 0 < firstPassageProb T P s k₀ := Nat.find_spec hex
  have hk₀_ge : 1 ≤ k₀ := Nat.pos_of_ne_zero fun h0 ↦
    (lt_irrefl (0 : ℝ)) (by rwa [h0, firstPassageProb_zero] at hk₀_pos_prob)
  obtain ⟨k', hk₀_lt_k', hk'_prob⟩ : ∃ k' : ℕ, k₀ < k' ∧ 0 < firstPassageProb T P s k' :=
    if h1 : k₀ < k₁ then ⟨k₁, h1, hk₁⟩ else ⟨k₂, lt_of_le_of_ne (Nat.find_min' hex hk₂)
      fun h ↦ hne (by have := Nat.find_min' hex hk₁; omega), hk₂⟩
  obtain ⟨hnn, _⟩ := ae_pos_parts hpos
  have hPk₀_lt_pos : 0 < P.real {ω | walkPos (fun j ↦ T j ω) k₀ < s} := by
    rw [firstPassageProb_eq_sub hT hid hnn hs (by omega)] at hk'_prob
    have hlt1 : 0 < P.real {ω | walkPos (fun j ↦ T j ω) (k' - 1) < s} := by
      linarith [(measureReal_nonneg : 0 ≤ P.real {ω | walkPos (fun j ↦ T j ω) k' < s})]
    refine hlt1.trans_le (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae <|
      (ae_forall_pos_of_identDistrib hid hpos).mono fun ω hω hlt ↦
        (monotone_walkPos (fun j ↦ (hω j).le) (by omega : k₀ ≤ k' - 1)).trans_lt hlt))
  have hT0_small : 0 < P {ω | 0 < T 0 ω ∧ T 0 ω < s / (k₀ : ℝ)} := by
    refine pos_Ioo_measure_of_pos_real hpos ?_; by_contra hle
    have h0P : P {ω | T 0 ω < s / (k₀ : ℝ)} = 0 := by_contra fun hne0 ↦ hle <| by
      rw [measureReal_def]; exact ENNReal.toReal_pos hne0 (measure_ne_top P _)
    have hnull : P {ω | walkPos (fun j ↦ T j ω) k₀ < s} = 0 := by
      refine measure_mono_null (fun ω hlt ↦ Set.mem_iUnion.mpr ?_) (measure_iUnion_null
        fun j : Fin k₀ ↦ ((hid j.1).measure_mem_eq measurableSet_Iio).trans h0P)
      by_contra hno; push Not at hno; dsimp only [Set.mem_ofPred_eq] at hlt
      have hs_eq : s = ∑ _j : Fin k₀, s / (k₀ : ℝ) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          mul_div_cancel₀ _ (Nat.cast_pos.mpr hk₀_ge).ne']
      refine not_lt.mpr ?_ hlt
      rw [walkPos_eq_sum_fin, hs_eq]; exact Finset.sum_le_sum fun j _ ↦ not_lt.mp (hno j)
    simp [measureReal_def, hnull] at hPk₀_lt_pos
  let A_ev : Set Ω := (⋂ i : Fin k₀, {ω | 0 < T i.1 ω}) ∩ {ω | s ≤ ∑ i : Fin k₀, T i.1 ω}
  let B_ev : Set Ω := ⋂ j ∈ Finset.Ico k₀ (2 * k₀), T j ⁻¹' Set.Ioo (0 : ℝ) (s / (k₀ : ℝ))
  have hA_pos : 0 < P A_ev :=
    (pos_measure_of_pos_real (firstPassageProb_def T P s k₀ ▸ hk₀_pos_prob)).trans_le <|
      measure_mono_ae <| (ae_forall_pos_of_identDistrib hid hpos).mono fun ω hω hct ↦ by
        dsimp only [Set.mem_ofPred_eq] at hct; rw [crossingTime_one, nextCrossing_eq_coe_iff] at hct
        refine ⟨Set.mem_iInter.mpr fun i ↦ hω i.1, ?_⟩
        simpa [walkPos_zero, walkPos_eq_sum_fin, sub_zero] using hct.2.1
  have hB_pos : 0 < P B_ev := by
    rw [hindep.measure_inter_preimage_eq_mul (Finset.Ico k₀ (2 * k₀)) fun _ _ ↦ measurableSet_Ioo]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
      rw [(hid j).measure_mem_eq measurableSet_Ioo]; exact hT0_small.ne')
  have hAB_pos : 0 < P (A_ev ∩ B_ev) := by
    have hA_bl : MeasurableSet[blockSigma T (Set.Iio k₀)] A_ev :=
      let _ := blockSigma T (Set.Iio k₀)
      (MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const
        (measurable_blockSigma_of_mem (Z := T) i.2)).inter (measurableSet_le measurable_const
        (Finset.measurable_sum Finset.univ fun (i : Fin k₀) _ ↦
          measurable_blockSigma_of_mem (Z := T) i.2))
    have hB_bl : MeasurableSet[blockSigma T (Set.Ici k₀)] B_ev :=
      let _ := blockSigma T (Set.Ici k₀)
      Finset.measurableSet_biInter _ fun j hj ↦ (measurable_blockSigma_of_mem (Z := T)
        (Set.mem_Ici.mpr (Finset.mem_Ico.mp hj).1)) measurableSet_Ioo
    rw [(Indep_iff _ _ P).mp (indep_blockSigma_of_disjoint hindep hT
      (Set.Iio_disjoint_Ici (a := k₀) le_rfl)) _ _ hA_bl hB_bl]
    exact ENNReal.mul_pos hA_pos.ne' hB_pos.ne'
  let targetSet : Set (Fin (k₀ + 1) → ℝ) := (⋂ r : Fin (k₀ + 1), {v | 0 < v r}) ∩
    ({v | (∑ r : Fin k₀, v r.castSucc) < s} ∩ {v | s ≤ ∑ r : Fin (k₀ + 1), v r})
  have htarget_meas : MeasurableSet targetSet :=
    (MeasurableSet.iInter fun r ↦ measurableSet_lt measurable_const (measurable_pi_apply r)).inter
      ((measurableSet_lt (Finset.measurable_sum (Finset.univ : Finset (Fin k₀)) fun r _ ↦
        measurable_pi_apply r.castSucc) measurable_const).inter (measurableSet_le measurable_const
        (Finset.measurable_sum (Finset.univ : Finset (Fin (k₀ + 1))) fun r _ ↦
          measurable_pi_apply r)))
  have hcover : A_ev ∩ B_ev ⊆
      ⋃ j : Fin k₀, (fun ω (r : Fin (k₀ + 1)) ↦ T (swapPrefixIdx k₀ j r) ω) ⁻¹' targetSet := by
    intro ω ⟨hA, hB⟩; have hA1 := Set.mem_iInter.mp hA.1
    have hB' (i : ℕ) (hi : i < k₀) : 0 < T (k₀ + i) ω ∧ T (k₀ + i) ω < s / (k₀ : ℝ) := by
      simpa using Set.mem_iInter₂.mp hB (k₀ + i)
        (Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩)
    let t : Fin k₀ → ℝ := fun i ↦ T i.1 ω; let u : Fin k₀ → ℝ := fun i ↦ T (k₀ + i.1) ω
    let S : Fin k₀ → ℝ := fun j ↦ ∑ i : Fin k₀, if i.1 ≤ j.1 then u i else t i
    have hS_last : S ⟨k₀ - 1, Nat.sub_lt hk₀_ge zero_lt_one⟩ < s := by
      rw [show S ⟨k₀ - 1, Nat.sub_lt hk₀_ge zero_lt_one⟩ = ∑ i : Fin k₀, u i from
        Finset.sum_congr rfl fun i _ ↦ by simp [show i.1 ≤ k₀ - 1 by omega]]
      exact (Finset.sum_lt_sum_of_nonempty ⟨⟨0, hk₀_ge⟩, Finset.mem_univ _⟩
        fun i _ ↦ (hB' i.1 i.2).2).trans_eq (by rw [Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_pos.mpr hk₀_ge).ne'])
    have hex_j : ∃ n : ℕ, ∃ hn : n < k₀, S ⟨n, hn⟩ < s := ⟨k₀ - 1, _, hS_last⟩
    let j0 : ℕ := Nat.find hex_j; have hj0_spec := Nat.find_spec hex_j
    have hj0_lt : j0 < k₀ := hj0_spec.1; let j : Fin k₀ := ⟨j0, hj0_lt⟩
    have hj_prev : s ≤ ∑ i : Fin k₀, if i.1 < j.1 then u i else t i := by
      rcases Nat.eq_zero_or_pos j0 with hj0 | hj0
      · exact hA.2.trans_eq (Finset.sum_congr rfl fun i _ ↦ by simp [j, hj0, t])
      · exact (not_lt.mp fun h ↦ Nat.find_min hex_j (by omega : j0 - 1 < j0) ⟨by omega, h⟩).trans_eq
          (Finset.sum_congr rfl fun i _ ↦ by
            simp [show i.1 < j.1 ↔ i.1 ≤ j0 - 1 by dsimp [j]; omega]).symm
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩; simp only [Set.mem_preimage, targetSet, Set.mem_inter_iff]
    have hpos_v : ∀ r : Fin (k₀ + 1), 0 < T (swapPrefixIdx k₀ j r) ω := fun r ↦ by
      dsimp only [swapPrefixIdx]; split_ifs with h1 h2
      exacts [(hB' r.1 (lt_of_le_of_lt h1 j.2)).1, hA1 ⟨r.1, h2⟩, hA1 j]
    have hsum1 : (∑ r : Fin k₀, T (swapPrefixIdx k₀ j r.castSucc) ω) = S j :=
      Finset.sum_congr rfl fun r _ ↦ by
        dsimp only [swapPrefixIdx]; simp only [Fin.val_castSucc, r.2]; split_ifs <;> rfl
    have hsum2 : (∑ r : Fin (k₀ + 1), T (swapPrefixIdx k₀ j r) ω) = S j + t j := by
      rw [Fin.sum_univ_castSucc, hsum1]; congr 1
      dsimp [swapPrefixIdx]; simp [show ¬k₀ ≤ j.1 by omega, t]
    refine ⟨Set.mem_iInter.mpr hpos_v, ?_, ?_⟩
    · change (∑ r : Fin k₀, T (swapPrefixIdx k₀ j r.castSucc) ω) < s; rw [hsum1]; exact hj0_spec.2
    · change s ≤ ∑ r : Fin (k₀ + 1), T (swapPrefixIdx k₀ j r) ω
      rw [hsum2]; dsimp only [S]; rw [sum_swapPrefix_add_last]; linarith [(hB' j.1 j.2).1]
  obtain ⟨j, hj_pos⟩ : ∃ j : Fin k₀,
      0 < P ((fun ω (r : Fin (k₀ + 1)) ↦ T (swapPrefixIdx k₀ j r) ω) ⁻¹' targetSet) :=
    by_contra fun hno ↦ hAB_pos.ne' (measure_mono_null hcover (measure_iUnion_null
      fun j ↦ le_zero_iff.mp (by push Not at hno; exact hno j)))
  have hcanon_pos : 0 < P ((fun ω (r : Fin (k₀ + 1)) ↦ T r.1 ω) ⁻¹' targetSet) := by
    have hmap_eq : P.map (fun ω (r : Fin (k₀ + 1)) ↦ T (swapPrefixIdx k₀ j r) ω) =
        P.map (fun ω (r : Fin (k₀ + 1)) ↦ T r.1 ω) := by
      rw [(hindep.precomp (swapPrefixIdx_inj k₀ j)).map_fun_eq_pi_map
          (fun _ ↦ (hT _).aemeasurable),
        (hindep.precomp Fin.val_injective).map_fun_eq_pi_map (fun _ ↦ (hT _).aemeasurable)]
      congr 1; funext r; exact (hid _).map_eq.trans (hid r.1).map_eq.symm
    rwa [← Measure.map_apply (measurable_pi_iff.mpr fun r ↦ hT r.1) htarget_meas, ← hmap_eq,
      Measure.map_apply (measurable_pi_iff.mpr fun _ ↦ hT _) htarget_meas]
  have hsub_ct : (fun ω (r : Fin (k₀ + 1)) ↦ T r.1 ω) ⁻¹' targetSet ⊆
      {ω | crossingTime (walkPos fun l ↦ T l ω) s 1 = ((k₀ + 1 : ℕ) : ℕ∞)} := by
    intro ω ⟨hpos_v, hlt_k0, hge_k1⟩; rw [Set.mem_iInter] at hpos_v
    dsimp only [Set.mem_ofPred_eq]; rw [crossingTime_one, nextCrossing_eq_coe_iff]
    refine ⟨Nat.succ_pos k₀, by rw [walkPos_zero, sub_zero, walkPos_eq_sum_fin]; exact hge_k1,
      fun m _ hmk ↦ ?_⟩
    rw [walkPos_zero, sub_zero, walkPos_def]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun l hl _ ↦
      (hpos_v ⟨l, Nat.lt_succ_of_lt (Finset.mem_range.mp hl)⟩).le).trans_lt
      (by rw [← Fin.sum_univ_eq_sum_range]; exact hlt_k0)
  refine ⟨k₀, hk₀_ge, hk₀_pos_prob, ?_⟩; rw [firstPassageProb_def, measureReal_def]
  exact ENNReal.toReal_pos (hcanon_pos.trans_le (measure_mono hsub_ct)).ne' (measure_ne_top P _)

/-- Weak peak bound on every circle: `‖p_s(r e^{i\theta})‖ ≤ p_s(r)` for `0 ≤ r`. -/
theorem norm_tauPgf_le {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r) (θ : ℝ) :
    ‖tauPgf T P s ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤ tauPgfReal T P s r := by
  let z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have heq : (∑' k : ℕ, ‖(firstPassageProb T P s k : ℂ) * z ^ k‖) = tauPgfReal T P s r :=
    (tsum_congr fun k ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (firstPassageProb_nonneg T P s k),
        norm_pow, norm_real_mul_cexp_I hr θ]).trans (tauPgfReal_def T P s r).symm
  simpa only [tauPgf_def, heq] using
    norm_tsum_le_tsum_norm (summable_tauPgf_of_ae_pos hT hindep hid hpos hs z).norm

/-- Strict circular peak: under `0 < tiltedVar T P s r`, for `θ ∈ [-π, π] \ {0}`,
`‖p_s(r e^{i\theta})‖ < p_s(r)`. -/
theorem strict_norm_tauPgf_lt {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (hvar : 0 < tiltedVar T P s r)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) (hne : θ ≠ 0) :
    ‖tauPgf T P s ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ < tauPgfReal T P s r := by
  obtain ⟨k₀, _, hk0, hk1⟩ := exists_consecutive_pos_firstPassageProb hT hindep hid hpos hs hr hvar
  let w : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  let u : ℕ → ℂ := fun k ↦ (firstPassageProb T P s k : ℂ) * ((r : ℂ) * w) ^ k
  have hsumm_u := summable_tauPgf_of_ae_pos hT hindep hid hpos hs ((r : ℂ) * w)
  let A : ℝ := firstPassageProb T P s k₀ * r ^ k₀
  let B : ℝ := firstPassageProb T P s (k₀ + 1) * r ^ (k₀ + 1)
  have hA : 0 < A := mul_pos hk0 (pow_pos hr k₀); have hB : 0 < B := mul_pos hk1 (pow_pos hr _)
  have hnorm (k : ℕ) : ‖u k‖ = firstPassageProb T P s k * r ^ k := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (firstPassageProb_nonneg T P s k),
      norm_pow, norm_real_mul_cexp_I hr.le θ]
  have hcos : Real.cos θ < 1 := lt_of_le_of_ne (Real.cos_le_one θ) fun hc ↦ hne
    ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hθ.1, Real.pi_pos])
      (by linarith [hθ.2, Real.pi_pos])).mp hc)
  have hAB : ‖u k₀ + u (k₀ + 1)‖ < ‖u k₀‖ + ‖u (k₀ + 1)‖ := by
    rw [hnorm, hnorm]; change ‖u k₀ + u (k₀ + 1)‖ < A + B
    rw [show u k₀ + u (k₀ + 1) = ((A : ℂ) + (B : ℂ) * w) * w ^ k₀ by
        simp [u, A, B, mul_pow, pow_succ]; ring,
      norm_mul, norm_pow, show ‖w‖ = 1 by simp [w, mul_comm Complex.I], one_pow, mul_one]
    refine lt_of_pow_lt_pow_left₀ 2 (add_pos hA hB).le ?_
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by positivity)]
    simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
      sub_zero, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re, Complex.add_im, Complex.mul_im,
      zero_add, add_zero, Complex.exp_ofReal_mul_I_im]
    have hsq : (A + B * Real.cos θ) ^ 2 + (B * Real.sin θ) ^ 2 =
        A ^ 2 + 2 * A * B * Real.cos θ + B ^ 2 := by
      linear_combination B ^ 2 * Real.cos_sq_add_sin_sq θ
    rw [hsq]; nlinarith [mul_pos hA hB]
  let S : Finset ℕ := {k₀, k₀ + 1}
  rw [tauPgf_def, ← hsumm_u.sum_add_tsum_compl (s := S), Finset.sum_pair (by omega), tauPgfReal_def,
    tsum_congr fun k ↦ (hnorm k).symm, ← hsumm_u.norm.sum_add_tsum_compl (s := S),
    Finset.sum_pair (by omega)]
  exact (norm_add_le _ _).trans_lt
    (add_lt_add_of_lt_of_le hAB (norm_tsum_le_tsum_norm (hsumm_u.norm.subtype _)))

end

/-! ### Positive-density sufficiency (`L564–566` Remark) -/

/-- Under positive lower and upper increment tails, every `firstPassageProb T P s k` (`k ≥ 1`)
is strictly positive. -/
theorem firstPassageProb_pos_of_pos_tails {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} (hindep : iIndepFun T P) (hid : ∀ n, IdentDistrib (T n) (T 0) P P)
    (hnn : ∀ᵐ ω ∂P, 0 ≤ T 0 ω) (htail_lo : ∀ δ > 0, 0 < P.real {ω | T 0 ω < δ})
    (htail_hi : ∀ x > 0, 0 < P.real {ω | x ≤ T 0 ω}) {s : ℝ} (hs : 0 < s) {k : ℕ}
    (hk : 1 ≤ k) : 0 < firstPassageProb T P s k := by
  have := hindep.isProbabilityMeasure; rcases k with _ | _ | m; · omega
  · rw [firstPassageProb_def]; exact (htail_hi s hs).trans_le (ENNReal.toReal_mono
      (measure_ne_top P _) (measure_mono fun ω hω ↦ by
        dsimp only [Set.mem_ofPred_eq]; rw [crossingTime_one, nextCrossing_eq_coe_iff]
        exact ⟨zero_lt_one, by simpa [walkPos_def, walkPos_zero] using hω, fun _ _ _ ↦ by omega⟩))
  · let δ : ℝ := s / ((m + 1 : ℕ) : ℝ); have hδ : 0 < δ := by positivity
    have hlo_pos : 0 < P (T 0 ⁻¹' Set.Ico 0 δ) := by
      rw [measure_congr (show T 0 ⁻¹' Set.Ico 0 δ =ᵐ[P] {ω | T 0 ω < δ} from
        eventuallyEqSet_iff.mpr (hnn.mono fun _ hω ↦ by simp [hω]))]
      exact pos_measure_of_pos_real (htail_lo δ hδ)
    let E : Set Ω := ⋂ j ∈ Finset.range (m + 2), T j ⁻¹' (if j ≤ m then Set.Ico 0 δ else Set.Ici s)
    have hE_pos : 0 < P E := by
      rw [hindep.measure_inter_preimage_eq_mul (Finset.range (m + 2))
        fun j _ ↦ by split_ifs <;> [exact measurableSet_Ico; exact measurableSet_Ici]]
      refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_); split_ifs
      · rw [(hid j).measure_mem_eq measurableSet_Ico]; exact hlo_pos.ne'
      · rw [(hid j).measure_mem_eq measurableSet_Ici]
        exact (pos_measure_of_pos_real (htail_hi s hs)).ne'
    have hsub : E ⊆ {ω | crossingTime (walkPos fun j ↦ T j ω) s 1 = ((m + 2 : ℕ) : ℕ∞)} := by
      intro ω hω
      have hlo (j : ℕ) (hj : j ≤ m) : 0 ≤ T j ω ∧ T j ω < δ := by
        simpa [hj] using Set.mem_iInter₂.mp hω j (Finset.mem_range.mpr (by omega))
      have hhi : s ≤ T (m + 1) ω := by
        simpa [show ¬m + 1 ≤ m by omega] using
          Set.mem_iInter₂.mp hω (m + 1) (Finset.mem_range.mpr (by omega))
      dsimp only [Set.mem_ofPred_eq]; rw [crossingTime_one, nextCrossing_eq_coe_iff]
      refine ⟨Nat.succ_pos _, ?_, fun r _ hr ↦ ?_⟩
      · have hnn_sum : 0 ≤ walkPos (fun j ↦ T j ω) (m + 1) := by
          rw [walkPos_def]
          exact Finset.sum_nonneg fun j hj ↦ (hlo j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).1
        rw [walkPos_zero, sub_zero, walkPos_succ]; linarith
      · rw [walkPos_zero, sub_zero, walkPos_def]
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun j hj _ ↦
          (hlo j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).1).trans_lt ?_
        refine (Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩ fun j hj ↦
          (hlo j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).2).trans_eq ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ s (by positivity)]
    rw [firstPassageProb_def, measureReal_def]
    exact ENNReal.toReal_pos (hE_pos.trans_le (measure_mono hsub)).ne' (measure_ne_top P _)

/-- Whenever `X` has a Lebesgue density `f` strictly positive on `(0, ∞)`, both lower and upper
tails are strictly positive. -/
theorem pos_tails_of_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f volume) (hdens : P.map X = volume.withDensity f)
    (hfpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < f x) :
    (∀ δ > 0, 0 < P.real {ω | X ω < δ}) ∧ (∀ x > 0, 0 < P.real {ω | x ≤ X ω}) := by
  have hIoo_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : 0 < P (X ⁻¹' Set.Ioo a b) := by
    rw [← Measure.map_apply hX measurableSet_Ioo, hdens]; by_contra hle
    have h0 := le_zero_iff.mp (not_lt.mp hle); rw [withDensity_apply_eq_zero' hf] at h0
    have hv0 : volume (Set.Ioo a b) = 0 := by
      refine measure_mono_null (fun y hy ↦ ?_) h0; exact ⟨(hfpos y (ha.trans_lt hy.1)).ne', hy⟩
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hv0; linarith
  refine ⟨fun δ hδ ↦ ?_, fun x hx ↦ ?_⟩ <;> rw [measureReal_def]
  · exact ENNReal.toReal_pos ((hIoo_pos le_rfl hδ).trans_le
      (measure_mono fun _ hω ↦ hω.2)).ne' (measure_ne_top P _)
  · exact ENNReal.toReal_pos ((hIoo_pos hx.le (lt_add_one x)).trans_le
      (measure_mono fun _ hω ↦ hω.1.le)).ne' (measure_ne_top P _)

private lemma sum_nat_mul_sub_succ (q : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.Ico 1 (N + 1), (k : ℝ) * (q (k - 1) - q k) =
      (∑ k ∈ Finset.range N, q k) - (N : ℝ) * q N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Ico_succ_top (Nat.le_add_left 1 N), ih, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel]; push_cast; ring

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ}
variable (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
variable (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hpos : ∀ᵐ ω ∂P, 0 < T 0 ω)
include hT hindep hid hpos

/-- As `z → 0⁺`, `tiltedMean T P s z → 1` whenever `\mathbb{P}(\tau_1(s) = 1) > 0`. -/
theorem tendsto_tiltedMean_nhdsGT_zero {s : ℝ} (hs : 0 < s) (hp1 : 0 < firstPassageProb T P s 1) :
    Tendsto (tiltedMean T P s) (𝓝[>] 0) (𝓝 1) := by
  have hd0 : deriv (tauPgfReal T P s) 0 = firstPassageProb T P s 1 := by
    rw [deriv_tauPgfReal_eq_tsum hT hindep hid hpos hs 0, tsum_eq_single 1 fun
      | 0 => by simp | 1 => fun h ↦ absurd rfl h | _ + 2 => by simp]; simp
  have hnum := hd0 ▸ ((analyticOnNhd_tauPgfReal hT hindep hid hpos hs).deriv 0
    trivial).continuousAt.tendsto
  have hden : Tendsto (fun z ↦ dslope (tauPgfReal T P s) 0 z) (𝓝 0)
      (𝓝 (firstPassageProb T P s 1)) := by
    simpa [hd0] using
      (continuousAt_dslope_same.mpr (differentiable_tauPgfReal hT hindep hid hpos hs 0)).tendsto
  have ht : Tendsto ((fun z ↦ deriv (tauPgfReal T P s) z) /
      fun z ↦ dslope (tauPgfReal T P s) 0 z) (𝓝[>] 0) (𝓝 1) := by
    simpa [hp1.ne'] using (hnum.div hden hp1.ne').mono_left nhdsWithin_le_nhds
  refine ht.congr' ?_; filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
  dsimp only [Pi.div_apply]
  rw [dslope_of_ne _ hz.ne', slope_def_field, sub_zero, tauPgfReal_zero, sub_zero,
    tiltedMean_def, div_div_eq_mul_div, mul_comm (deriv (tauPgfReal T P s) z) z]

/-- As `z → +∞`, `tiltedMean T P s z → +∞` when `firstPassageProb T P s` has unbounded support. -/
theorem tendsto_tiltedMean_atTop {s : ℝ} (hs : 0 < s)
    (hunb : ∀ N : ℕ, ∃ k ≥ N, 0 < firstPassageProb T P s k) :
    Tendsto (tiltedMean T P s) atTop atTop := by
  rw [tendsto_atTop]; intro M
  let m : ℕ := Nat.ceil (max M 0) + 1; have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ge : M ≤ (m : ℝ) - 1 := by
    have := Nat.le_ceil (max M 0); push_cast [m]; linarith [le_max_left M 0]
  obtain ⟨K, hKm, hKpos⟩ := hunb (m + 1)
  have hsum_range_tend :
      Tendsto (fun z : ℝ ↦ ∑ k ∈ Finset.range m, tiltedPMF T P s z k) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _k ∈ Finset.range m, (0 : ℝ) by simp]
    refine tendsto_finsetSum _ fun k hk ↦ ?_
    have hkK : k < K := (Finset.mem_range.mp hk).trans_le (by omega)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
        simpa [Nat.sub_ne_zero_of_lt hkK] using (tendsto_inv_atTop_zero.pow (K - k)).const_mul
          (firstPassageProb T P s k / firstPassageProb T P s K))
      ((eventually_gt_atTop (0 : ℝ)).mono fun z hz ↦ tiltedPMF_nonneg T P hz.le k) ?_
    filter_upwards [eventually_gt_atTop 0] with z hz
    have hden_ge : firstPassageProb T P s K * z ^ K ≤ tauPgfReal T P s z :=
      tauPgfReal_def T P s z ▸ (summable_tauPgfReal_of_ae_pos hT hindep hid hpos hs z).le_tsum K
        fun j _ ↦ mul_nonneg (firstPassageProb_nonneg T P s j) (pow_nonneg hz.le j)
    rw [tiltedPMF_def]
    refine (div_le_div_of_nonneg_left (mul_nonneg (firstPassageProb_nonneg T P s k)
      (pow_nonneg hz.le k)) (mul_pos hKpos (pow_pos hz K)) hden_ge).trans_eq ?_
    rw [show z ^ K = z ^ k * z ^ (K - k) by rw [← pow_add, Nat.add_sub_cancel' hkK.le]]
    field_simp [hz.ne', hKpos.ne']
  filter_upwards [eventually_gt_atTop 0,
    hsum_range_tend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / m))] with z hz hsum_lt
  have hmean_summ : Summable fun k : ℕ ↦ (k : ℝ) * tiltedPMF T P s z k := by
    simpa only [pow_one] using summable_tilted_mul_natCast_pow hT hindep hid hpos hs hz 1
  have hpmf_summ := (hasSum_tiltedPMF hT hindep hid hpos hs hz).summable
  have hcompl : (m : ℝ) * (1 - ∑ k ∈ Finset.range m, tiltedPMF T P s z k) ≤ tiltedMean T P s z := by
    let Sc : Set ℕ := (↑(Finset.range m) : Set ℕ)ᶜ
    have hrem : 1 - ∑ k ∈ Finset.range m, tiltedPMF T P s z k = ∑' k : Sc, tiltedPMF T P s z k.1 :=
      (eq_sub_of_add_eq' ((hpmf_summ.sum_add_tsum_compl (s := Finset.range m)).trans
        (tsum_tiltedPMF hT hindep hid hpos hs hz))).symm
    rw [hrem, ← tsum_mul_left, tiltedMean_eq_tsum hT hindep hid hpos hs hz,
      ← hmean_summ.sum_add_tsum_compl (s := Finset.range m)]
    have hle : (∑' k : Sc, (m : ℝ) * tiltedPMF T P s z k.1) ≤
        ∑' k : Sc, (k.1 : ℝ) * tiltedPMF T P s z k.1 :=
      ((hpmf_summ.subtype (· ∈ Sc)).mul_left (m : ℝ)).tsum_le_tsum (fun k ↦
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (not_lt.mp fun hlt ↦
          k.2 (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt))))
          (tiltedPMF_nonneg T P hz.le k.1)) (hmean_summ.subtype (· ∈ Sc))
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range m) ↦
      mul_nonneg (Nat.cast_nonneg k) (tiltedPMF_nonneg T P (s := s) hz.le k)]
  refine hm_ge.trans (le_trans ?_ hcompl)
  rw [mul_sub, mul_one]
  linarith [mul_le_mul_of_nonneg_left hsum_lt.le hm_pos.le, mul_one_div_cancel hm_pos.ne']

/-- Positive-tails sufficiency (`L564–566` Remark): if `T 0` has positive lower and upper tails,
then for every `s > 0` and `α ∈ (0, 1)`, there is a unique `z > 0` satisfying
`\alpha \mu(z, s) = 1` and `\mathrm{Var}[\tau_1(s, z)] > 0`. -/
theorem existsUnique_saddle_of_pos_tails
    (htail_lo : ∀ δ > 0, 0 < P.real {ω | T 0 ω < δ})
    (htail_hi : ∀ x > 0, 0 < P.real {ω | x ≤ T 0 ω})
    {s α : ℝ} (hs : 0 < s) (hα : α ∈ Set.Ioo 0 1) :
    ∃! z : ℝ, 0 < z ∧ α * tiltedMean T P s z = 1 ∧ 0 < tiltedVar T P s z := by
  have hp_pos (k : ℕ) (hk : 1 ≤ k) : 0 < firstPassageProb T P s k :=
    firstPassageProb_pos_of_pos_tails hindep hid (ae_pos_parts hpos).1 htail_lo htail_hi hs hk
  have hlim0 : Tendsto (fun z ↦ α * tiltedMean T P s z) (𝓝[>] 0) (𝓝 α) := by
    simpa using (tendsto_tiltedMean_nhdsGT_zero hT hindep hid hpos hs (hp_pos 1 le_rfl)).const_mul α
  obtain ⟨a, ha_lt, ha0⟩ := ((hlim0.eventually (gt_mem_nhds hα.2)).and self_mem_nhdsWithin).exists
  have hlim_top := Tendsto.const_mul_atTop hα.1 (tendsto_tiltedMean_atTop hT hindep hid hpos hs
    fun n ↦ ⟨n + 1, Nat.le_succ n, hp_pos (n + 1) (Nat.le_add_left 1 n)⟩)
  obtain ⟨b, hab, hb_gt⟩ := ((eventually_gt_atTop a).and (hlim_top.eventually_gt_atTop 1)).exists
  obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc hab.le
    (continuousOn_const.mul ((continuousOn_tiltedMean hT hindep hid hpos hs).mono
      fun z hz ↦ ha0.trans_le hz.1)) ⟨ha_lt.le, hb_gt.le⟩
  have hz0 : 0 < z := ha0.trans_le hz_mem.1
  have hz_var : 0 < tiltedVar T P s z := (tiltedVar_pos_iff hT hindep hid hpos hs hz0).mpr
    ⟨1, 2, by omega, hp_pos 1 le_rfl, hp_pos 2 (by omega)⟩
  exact ⟨z, ⟨hz0, hz_eq, hz_var⟩, fun z' ⟨hz'0, hz'eq, _⟩ ↦
    (saddlePoint_unique hT hindep hid hpos hs hα.1.ne' hz0 hz'0 hz_eq hz'eq hz_var).symm⟩

/-- Positive-density Remark (`L564–566`): if `T 0` has a Lebesgue density strictly positive on
`(0, ∞)`, then for every `s > 0` and `α ∈ (0, 1)`, there exists a unique saddle point `z > 0`
with `\alpha \mu(z, s) = 1` and `\mathrm{Var}[\tau_1(s, z)] > 0`. -/
theorem existsUnique_saddle_of_pos_density {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume)
    (hdens : P.map (T 0) = volume.withDensity f) (hfpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < f x)
    {s α : ℝ} (hs : 0 < s) (hα : α ∈ Set.Ioo 0 1) :
    ∃! z : ℝ, 0 < z ∧ α * tiltedMean T P s z = 1 ∧ 0 < tiltedVar T P s z :=
  have := hindep.isProbabilityMeasure
  let ⟨hlo, hhi⟩ := pos_tails_of_withDensity (hT 0) hf hdens hfpos
  existsUnique_saddle_of_pos_tails hT hindep hid hpos hlo hhi hs hα

/-! ### Monotonicity in `s`, and positivity of `\psi(s)` -/

/-- If `tiltedVar T P δ r > 0` for every `δ > 0` (for some `r > 0`), then `T 0` charges every
interval `(0, δ)`. -/
theorem prob_lt_pos_of_tiltedVar_pos (hvar : ∀ s > 0, ∃ r > 0, 0 < tiltedVar T P s r)
    {δ : ℝ} (hδ : 0 < δ) : 0 < P.real {ω | T 0 ω < δ} := by
  have := hindep.isProbabilityMeasure; obtain ⟨r, hr, hv⟩ := hvar δ hδ
  obtain ⟨k₀, hk₀, _, hk1⟩ := exists_consecutive_pos_firstPassageProb hT hindep hid hpos hδ hr hv
  rw [firstPassageProb_eq_sub hT hid (ae_pos_parts hpos).1 hδ (Nat.le_add_left 1 k₀),
    Nat.add_sub_cancel] at hk1
  have hpos_k0 : 0 < P.real {ω | walkPos (fun j ↦ T j ω) k₀ < δ} := by
    linarith [(measureReal_nonneg : 0 ≤ P.real {ω | walkPos (fun j ↦ T j ω) (k₀ + 1) < δ})]
  refine hpos_k0.trans_le (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae <|
    (ae_forall_pos_of_identDistrib hid hpos).mono fun ω hω hlt ↦ by
      dsimp only [Set.mem_ofPred_eq] at hlt ⊢; rw [walkPos_def] at hlt
      exact ((le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ (hω j).le)).trans_eq
        (Finset.add_sum_erase _ (fun j ↦ T j ω) (Finset.mem_range.mpr hk₀))).trans_lt hlt))

private lemma summable_prob_walkPos_lt {s : ℝ} (hs : 0 < s) :
    Summable fun k : ℕ ↦ P.real {ω | walkPos (fun j ↦ T j ω) k < s} :=
  Summable.of_norm_bounded_eventually_nat summable_geometric_two
    ((prob_walkPos_lt_superexp_decay hT hindep hid hpos hs one_pos).mono fun _ hk ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]; simpa using hk)

/-- Renewal identity at `r = 1`: `\mathbb{E}[\tau_1(s)] = \sum_{k=0}^\infty \mathbb{P}(P_k < s)`. -/
theorem tiltedMean_one_eq_tsum_prob_lt {s : ℝ} (hs : 0 < s) :
    tiltedMean T P s 1 = ∑' k : ℕ, P.real {ω | walkPos (fun j ↦ T j ω) k < s} := by
  have := hindep.isProbabilityMeasure; obtain ⟨hnn, hzero⟩ := ae_pos_parts hpos
  let q : ℕ → ℝ := fun k ↦ P.real {ω | walkPos (fun j ↦ T j ω) k < s}
  have hdec := prob_walkPos_lt_superexp_decay hT hindep hid hpos hs one_pos
  have hq_summ : Summable q := summable_prob_walkPos_lt hT hindep hid hpos hs
  have hpartial (N : ℕ) : (∑ k ∈ Finset.range (N + 1), (k : ℝ) * firstPassageProb T P s k) =
      (∑ k ∈ Finset.range N, q k) - (N : ℝ) * q N := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N), zero_add,
      show ((0 : ℕ) : ℝ) * firstPassageProb T P s 0 = 0 by simp, zero_add,
      ← sum_nat_mul_sub_succ q N]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [firstPassageProb_eq_sub hT hid hnn hs (Finset.mem_Ico.mp hk).1]
  have hlim : Tendsto (fun N : ℕ ↦ (N : ℝ) * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
    simpa only [pow_one] using (summable_pow_mul_geometric_of_norm_lt_one 1
      (r := (1 / 2 : ℝ)) (by norm_num)).tendsto_atTop_zero
  have hN_zero : Tendsto (fun N : ℕ ↦ (N : ℝ) * q N) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
      (hdec.mono fun _ hN ↦ mul_le_mul_of_nonneg_left (by simpa using hN) (Nat.cast_nonneg _))
  have hL : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), (k : ℝ) * firstPassageProb T P s k)
      atTop (𝓝 (tiltedMean T P s 1)) := by
    rw [tiltedMean_eq_tsum hT hindep hid hpos hs one_pos,
      tsum_congr fun k ↦ by rw [tiltedPMF_one hT hindep hid hnn hzero s k]]
    exact ((summable_tilted_mul_natCast_pow hT hindep hid hpos hs one_pos 1).congr fun k ↦ by
      rw [pow_one, tiltedPMF_one hT hindep hid hnn hzero s k]).hasSum.tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)
  have hR := (hq_summ.hasSum.tendsto_sum_nat.sub hN_zero).congr fun N ↦ (hpartial N).symm
  rw [sub_zero] at hR; exact tendsto_nhds_unique hL hR

/-- If `T 0` charges every `(0, δ)`, then for `0 < s₁ < s₂`, some `P_k` charges `[s₁, s₂)`. -/
theorem prob_walkPos_mem_Ico_pos (hsmall : ∀ δ > 0, 0 < P.real {ω | T 0 ω < δ})
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) :
    ∃ k : ℕ, 1 ≤ k ∧ 0 < P.real {ω | walkPos (fun j ↦ T j ω) k ∈ Set.Ico s₁ s₂} := by
  have := hindep.isProbabilityMeasure; let δ : ℝ := (s₂ - s₁) / 2
  have hpos_Ioo : 0 < (P.map (T 0)) (Set.Ioo 0 δ) := by
    rw [Measure.map_apply (hT 0) measurableSet_Ioo]
    exact pos_Ioo_measure_of_pos_real hpos (hsmall δ (half_pos (sub_pos.mpr hs₁₂)))
  obtain ⟨v, ⟨hv0, hvδ⟩, hv_supp⟩ := Measure.nonempty_inter_support_of_pos hpos_Ioo
  let k : ℕ := Nat.floor (s₁ / v) + 1
  have hk_ge : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _); have hk_pos : (0 : ℝ) < k := by positivity
  have hkv_lo : s₁ < (k : ℝ) * v := (div_lt_iff₀ hv0).mp (by exact_mod_cast Nat.lt_floor_add_one _)
  have hkv_hi : (k : ℝ) * v < s₂ := by
    have hk_le : (k : ℝ) ≤ s₁ / v + 1 := by
      push_cast [k]; linarith [Nat.floor_le (div_nonneg hs₁.le hv0.le)]
    have : (k : ℝ) * v ≤ s₁ + v := (mul_le_mul_of_nonneg_right hk_le hv0.le).trans_eq
      (by rw [add_mul, div_mul_cancel₀ _ hv0.ne', one_mul])
    dsimp [δ] at hvδ; linarith
  let η : ℝ := min (((k : ℝ) * v - s₁) / (2 * k)) ((s₂ - (k : ℝ) * v) / (2 * k))
  have hη : 0 < η := lt_min (div_pos (sub_pos.mpr hkv_lo) (by positivity))
    (div_pos (sub_pos.mpr hkv_hi) (by positivity))
  have hIoo_pos : 0 < P (T 0 ⁻¹' Set.Ioo (v - η) (v + η)) := by
    rw [← Measure.map_apply (hT 0) measurableSet_Ioo]
    exact (Measure.mem_support_iff_forall v).mp hv_supp _
      (Ioo_mem_nhds (sub_lt_self v hη) (lt_add_of_pos_right v hη))
  let E : Set Ω := ⋂ j ∈ Finset.range k, T j ⁻¹' Set.Ioo (v - η) (v + η)
  have hE_pos : 0 < P E := by
    rw [hindep.measure_inter_preimage_eq_mul (Finset.range k) fun _ _ ↦ measurableSet_Ioo]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
      rw [(hid j).measure_mem_eq measurableSet_Ioo]; exact hIoo_pos.ne')
  have hsub : E ⊆ {ω | walkPos (fun j ↦ T j ω) k ∈ Set.Ico s₁ s₂} := fun ω hω ↦ by
    have hmem (j : ℕ) (hj : j ∈ Finset.range k) := Set.mem_iInter₂.mp hω j hj
    have h2k : 0 < 2 * (k : ℝ) := (by positivity); have hkη : 0 < (k : ℝ) * η := mul_pos hk_pos hη
    have hη1 : η * (2 * (k : ℝ)) ≤ (k : ℝ) * v - s₁ := (le_div_iff₀ h2k).mp (min_le_left _ _)
    have hη2 : η * (2 * (k : ℝ)) ≤ s₂ - (k : ℝ) * v := (le_div_iff₀ h2k).mp (min_le_right _ _)
    have hkη1 : s₁ < (k : ℝ) * (v - η) := by linarith
    have hkη2 : (k : ℝ) * (v + η) < s₂ := by linarith
    rw [Set.mem_ofPred_eq, Set.mem_Ico, walkPos_def]
    refine ⟨le_of_lt (hkη1.trans_le <| (Finset.sum_le_sum fun j hj ↦ (hmem j hj).1.le).trans_eq'
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])),
      (lt_of_lt_of_eq (Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hk_ge⟩ fun j hj ↦
        (hmem j hj).2) (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])).trans hkη2⟩
  refine ⟨k, hk_ge, ?_⟩; rw [measureReal_def]
  exact ENNReal.toReal_pos (hE_pos.trans_le (measure_mono hsub)).ne' (measure_ne_top P _)

/-- Strict monotonicity of `s ↦ tiltedMean T P s 1` on `(0, ∞)` under positive tilted variance. -/
theorem strictMonoOn_tiltedMean_one (hvar : ∀ s > 0, ∃ r > 0, 0 < tiltedVar T P s r) :
    StrictMonoOn (fun s ↦ tiltedMean T P s 1) (Set.Ioi 0) := by
  have := hindep.isProbabilityMeasure; intro s₁ hs₁ s₂ hs₂ hs₁₂; dsimp only
  rw [tiltedMean_one_eq_tsum_prob_lt hT hindep hid hpos hs₁,
    tiltedMean_one_eq_tsum_prob_lt hT hindep hid hpos hs₂]
  obtain ⟨k, _, hk⟩ := prob_walkPos_mem_Ico_pos hT hindep hid hpos
    (fun _ hδ ↦ prob_lt_pos_of_tiltedVar_pos hT hindep hid hpos hvar hδ) hs₁ hs₁₂
  have hlt : P.real {ω | walkPos (fun l ↦ T l ω) k < s₁} <
      P.real {ω | walkPos (fun l ↦ T l ω) k < s₂} := by
    have hdisj : Disjoint {ω | walkPos (fun l ↦ T l ω) k < s₁}
        {ω | walkPos (fun l ↦ T l ω) k ∈ Set.Ico s₁ s₂} :=
      Set.disjoint_left.mpr fun _ (h1 : _ < s₁) (h2 : _ ∈ Set.Ico s₁ s₂) ↦ not_le.mpr h1 h2.1
    rw [show {ω | walkPos (fun l ↦ T l ω) k < s₂} =
        {ω | walkPos (fun l ↦ T l ω) k < s₁} ∪ {ω | walkPos (fun l ↦ T l ω) k ∈ Set.Ico s₁ s₂} from
      Set.ext fun _ ↦ ⟨fun h ↦ (lt_or_ge _ s₁).imp_right fun hge ↦ ⟨hge, h⟩,
        fun h ↦ h.elim (fun h1 ↦ h1.trans hs₁₂) (fun h2 ↦ h2.2)⟩,
      measureReal_def, measureReal_def, measure_union hdisj
        ((measurable_walkPos hT k) measurableSet_Ico),
      ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)]
    rw [measureReal_def] at hk; linarith
  exact (summable_prob_walkPos_lt hT hindep hid hpos hs₁).tsum_lt_tsum
    (fun _ ↦ ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun _ h ↦ h.trans hs₁₂))
    hlt (summable_prob_walkPos_lt hT hindep hid hpos hs₂)

/-- Subcritical case of `\label{eq:wts}` (`L1250`): if `s < s^*`, then `z(s) > 1`. -/
theorem saddle_gt_one_of_lt (hvar : ∀ s > 0, ∃ r > 0, 0 < tiltedVar T P s r)
    {α sStar s z : ℝ} (hsStar : 0 < sStar) (hs : 0 < s) (hz : 0 < z) (hα : 0 < α)
    (hstar : α * tiltedMean T P sStar 1 = 1) (hsaddle : α * tiltedMean T P s z = 1)
    (hlt : s < sStar) : 1 < z := by
  have hm_lt := strictMonoOn_tiltedMean_one hT hindep hid hpos hvar hs hsStar hlt
  obtain ⟨r, hr, hv⟩ := hvar s hs
  exact ((strictMonoOn_tiltedMean_of_tiltedVar_pos hT hindep hid hpos hs hr hv).lt_iff_lt
    one_pos hz).mp (by nlinarith)

/-- Critical case of `\label{eq:wts}` (`L1251`): if `s = s^*`, then `z(s) = 1`. -/
theorem saddle_eq_one_of_eq (hvar : ∀ s > 0, ∃ r > 0, 0 < tiltedVar T P s r)
    {α sStar s z : ℝ} (hs : 0 < s) (hz : 0 < z) (hα : 0 < α)
    (hstar : α * tiltedMean T P sStar 1 = 1) (hsaddle : α * tiltedMean T P s z = 1)
    (heq : s = sStar) : z = 1 := by
  subst heq; obtain ⟨r, hr, hv⟩ := hvar s hs
  exact saddlePoint_unique hT hindep hid hpos hs hα.ne' hz one_pos hsaddle hstar
    (tiltedVar_pos_of_pos hT hindep hid hpos hs hr hz hv)

/-- Supercritical case of `\label{eq:wts}` (`L1252`): if `s > s^*`, then `z(s) < 1`. -/
theorem saddle_lt_one_of_gt (hvar : ∀ s > 0, ∃ r > 0, 0 < tiltedVar T P s r)
    {α sStar s z : ℝ} (hsStar : 0 < sStar) (hs : 0 < s) (hz : 0 < z) (hα : 0 < α)
    (hstar : α * tiltedMean T P sStar 1 = 1) (hsaddle : α * tiltedMean T P s z = 1)
    (hgt : sStar < s) : z < 1 := by
  have hm_lt := strictMonoOn_tiltedMean_one hT hindep hid hpos hvar hsStar hs hgt
  obtain ⟨r, hr, hv⟩ := hvar s hs
  exact ((strictMonoOn_tiltedMean_of_tiltedVar_pos hT hindep hid hpos hs hr hv).lt_iff_lt
    hz one_pos).mp (by nlinarith)

/-- Full threshold equivalence `\label{eq:wts}` (`L1248–1253`). -/
theorem saddle_one_iff (hvar : ∀ s > 0, ∃ r > 0, 0 < tiltedVar T P s r)
    {α sStar s z : ℝ} (hsStar : 0 < sStar) (hs : 0 < s) (hz : 0 < z) (hα : 0 < α)
    (hstar : α * tiltedMean T P sStar 1 = 1) (hsaddle : α * tiltedMean T P s z = 1) :
    (s < sStar ↔ 1 < z) ∧ (s = sStar ↔ z = 1) ∧ (sStar < s ↔ z < 1) :=
  have h1 := saddle_gt_one_of_lt hT hindep hid hpos hvar hsStar hs hz hα hstar hsaddle
  have h2 := saddle_eq_one_of_eq hT hindep hid hpos hvar hs hz hα hstar hsaddle
  have h3 := saddle_lt_one_of_gt hT hindep hid hpos hvar hsStar hs hz hα hstar hsaddle
  ⟨⟨h1, fun _ ↦ by rcases lt_trichotomy s sStar with h | rfl | h <;>
      [exact h; linarith [h2 rfl]; linarith [h3 h]]⟩,
   ⟨h2, fun _ ↦ by rcases lt_trichotomy s sStar with h | rfl | h <;>
      [linarith [h1 h]; rfl; linarith [h3 h]]⟩,
   ⟨h3, fun _ ↦ by rcases lt_trichotomy s sStar with h | rfl | h <;>
      [linarith [h1 h]; linarith [h2 rfl]; exact h]⟩⟩

/-- Positivity of the rate function `\psi(s) > 0` whenever the saddle point `z ≠ 1`. -/
theorem saddleRate_pos_of_ne {s α z : ℝ} (hs : 0 < s) (hz : 0 < z) (hα : 0 < α)
    (hsaddle : α * tiltedMean T P s z = 1) (hvar : 0 < tiltedVar T P s z) (hne : z ≠ 1) :
    0 < saddleRate α (tauPgfReal T P s z) z := by
  have := hindep.isProbabilityMeasure; obtain ⟨hnn, hzero⟩ := ae_pos_parts hpos
  let f : ℝ → ℝ := fun x ↦ saddleRate α (tauPgfReal T P s x) x
  have hf1 : f 1 = 0 := by simp [f, tauPgfReal_one_eq_one hT hindep hid hnn hzero s]
  have hmono := strictMonoOn_tiltedMean_of_tiltedVar_pos hT hindep hid hpos hs hz hvar
  have hderiv {x : ℝ} (hx : 0 < x) : HasDerivAt f ((1 - α * tiltedMean T P s x) / x) x :=
    ((hasDerivAt_neg_saddleRate hT hindep hid hpos hs α hx).neg.congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [f, saddleRate_def])).congr_deriv (by ring)
  have hcont (a b : ℝ) (ha : 0 < a) : ContinuousOn f (Set.Icc a b) := fun x hx ↦
    (hderiv (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hne with hz1 | hz1
  · exact hf1 ▸ strictAntiOn_of_deriv_neg (convex_Icc z 1) (hcont z 1 hz) (fun x hx ↦ by
      rw [interior_Icc] at hx; have hx0 : 0 < x := hz.trans hx.1; rw [(hderiv hx0).deriv]
      exact div_neg_of_neg_of_pos (by linarith [mul_lt_mul_of_pos_left (hmono hz hx0 hx.1) hα]) hx0)
      (Set.left_mem_Icc.mpr hz1.le) (Set.right_mem_Icc.mpr hz1.le) hz1
  · exact hf1 ▸ strictMonoOn_of_deriv_pos (convex_Icc 1 z) (hcont 1 z one_pos) (fun x hx ↦ by
      rw [interior_Icc] at hx; have hx0 : 0 < x := one_pos.trans hx.1; rw [(hderiv hx0).deriv]
      exact div_pos (by linarith [mul_lt_mul_of_pos_left (hmono hx0 hz hx.2) hα]) hx0)
      (Set.left_mem_Icc.mpr hz1.le) (Set.right_mem_Icc.mpr hz1.le) hz1

/-- Positivity of the rate function `\psi(s) > 0` for every `s ≠ s^*`. -/
theorem saddleRate_pos_of_ne_sStar (hvar : ∀ s > 0, ∃ r > 0, 0 < tiltedVar T P s r)
    {α sStar s z : ℝ} (hsStar : 0 < sStar) (hs : 0 < s) (hz : 0 < z) (hα : 0 < α)
    (hstar : α * tiltedMean T P sStar 1 = 1) (hsaddle : α * tiltedMean T P s z = 1)
    (hne : s ≠ sStar) : 0 < saddleRate α (tauPgfReal T P s z) z :=
  let ⟨_r, hr, hv⟩ := hvar s hs
  saddleRate_pos_of_ne hT hindep hid hpos hs hz hα hsaddle
    (tiltedVar_pos_of_pos hT hindep hid hpos hs hr hz hv) fun hz1 ↦
      hne ((saddle_one_iff hT hindep hid hpos hvar hsStar hs hz hα hstar hsaddle).2.1.mpr hz1)

end

/-! ### Local quadratic expansion and bounds on the saddle circle -/

/-- Normalized circular generating function ratio `p_s(r e^{i\theta}) / p_s(r)`. -/
noncomputable def phaseRatio {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ) (P : Measure Ω)
    (s r θ : ℝ) : ℂ :=
  tauPgf T P s ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) / (tauPgfReal T P s r : ℂ)

/-- Definitional unfolding of `phaseRatio`. -/
theorem phaseRatio_def {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ) (P : Measure Ω)
    (s r θ : ℝ) : phaseRatio T P s r θ =
      tauPgf T P s ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) / (tauPgfReal T P s r : ℂ) := (rfl)

/-- At `\theta = 0`, `phaseRatio T P s r 0 = 1` whenever `p_s(r) ≠ 0`. -/
theorem phaseRatio_zero {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ) (P : Measure Ω)
    {s r : ℝ} (hp : tauPgfReal T P s r ≠ 0) : phaseRatio T P s r 0 = 1 := by
  rw [phaseRatio_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    tauPgf_ofReal_eq_tauPgfReal, div_self (Complex.ofReal_ne_zero.mpr hp)]

/-- Exponential identity `(phaseRatio)^M e^{-i N \theta} = \exp(M \log(phaseRatio) - i N \theta)`
whenever `phaseRatio T P s r θ ≠ 0`. -/
theorem phaseRatio_pow_mul_exp_eq {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ) (P : Measure Ω)
    {s r θ : ℝ} (M N : ℕ) (hpr : phaseRatio T P s r θ ≠ 0) :
    phaseRatio T P s r θ ^ M * Complex.exp (-Complex.I * (N : ℂ) * (θ : ℂ)) =
      Complex.exp ((M : ℂ) * Complex.log (phaseRatio T P s r θ) - Complex.I * N * θ) := by
  rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_log hpr]; congr 2; ring

private lemma analyticAt_taylor_two_bound {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ u : ℂ, ‖u‖ ≤ δ →
      ‖f u - (f 0 + deriv f 0 * u + (iteratedDeriv 2 f 0 / 2) * u ^ 2)‖ ≤ C * ‖u‖ ^ 3 := by
  obtain ⟨p, r, hp⟩ := hf; obtain ⟨r', hr'0, hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  have hr'_pos : (0 : ℝ) < r' := by exact_mod_cast hr'0
  obtain ⟨a, ha, C, hC, hbound⟩ := hp.uniform_geometric_approx' hr'
  have hcoeff (n : ℕ) : (n.factorial : ℂ) * p.coeff n = iteratedDeriv n f 0 := by
    have hf_eq := hp.factorial_smul 1 n
    rw [p.apply_eq_pow_smul_coeff, one_pow, one_smul, nsmul_eq_mul] at hf_eq
    rw [hf_eq, iteratedDeriv_eq_iteratedFDeriv]
  have h0 : p.coeff 0 = f 0 := by simpa using hcoeff 0
  have h1 : p.coeff 1 = deriv f 0 := by simpa [iteratedDeriv_one] using hcoeff 1
  have h2 : p.coeff 2 = iteratedDeriv 2 f 0 / 2 :=
    eq_div_of_mul_eq (by norm_num) (by simpa [Nat.factorial, mul_comm] using hcoeff 2)
  refine ⟨C * (a / (r' : ℝ)) ^ 3, (r' : ℝ) / 2, mul_pos hC (pow_pos (div_pos ha.1 hr'_pos) 3),
    half_pos hr'_pos, fun u hu ↦ ?_⟩
  have hb := hbound u (mem_ball_zero_iff.mpr (by linarith)) 3
  simp only [zero_add, FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, p.apply_eq_pow_smul_coeff, smul_eq_mul, h0, h1, h2] at hb
  refine (hb.trans_eq ?_).trans_eq' (congrArg norm (by ring)); rw [mul_pow, div_pow]; ring

private noncomputable def phaseRatioC {Ω : Type*} [MeasurableSpace Ω] (T : ℕ → Ω → ℝ)
    (P : Measure Ω) (s r : ℝ) (u : ℂ) : ℂ :=
  tauPgf T P s ((r : ℂ) * Complex.exp (Complex.I * u)) / (tauPgfReal T P s r : ℂ)

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ}
variable (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
variable (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hpos : ∀ᵐ ω ∂P, 0 < T 0 ω)
include hT hindep hid hpos

/-- Fourier-series representation of `phaseRatio T P s r θ`. -/
theorem phaseRatio_eq_tsum {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (θ : ℝ) :
    phaseRatio T P s r θ = ∑' k : ℕ,
      (tiltedPMF T P s r k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
  rw [phaseRatio_def, mul_comm (r : ℂ), ← (hasSum_tiltedPMF_mul_pow_complex hT hindep hid hpos
    hs hr (Complex.exp (Complex.I * (θ : ℂ)))).tsum_eq]
  exact tsum_congr fun k ↦ by rw [← Complex.exp_nat_mul]; congr 2; ring

/-- Continuity of `θ ↦ phaseRatio T P s r θ`. -/
theorem continuous_phaseRatio {s : ℝ} (hs : 0 < s) (r : ℝ) : Continuous (phaseRatio T P s r) :=
  ((analyticOnNhd_tauPgf hT hindep hid hpos hs).continuous.comp (by fun_prop)).div_const _

/-- Weak bound `‖phaseRatio T P s r θ‖ ≤ 1` for `0 ≤ r`. -/
theorem norm_phaseRatio_le_one {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r) (θ : ℝ) :
    ‖phaseRatio T P s r θ‖ ≤ 1 := by
  rcases eq_or_lt_of_le hr with rfl | hr0; · simp [phaseRatio_def]
  have hp := (tauPgfReal_pos hT hindep hid hpos hs hr0).le
  rw [phaseRatio_def, norm_div, Complex.norm_real, Real.norm_of_nonneg hp]
  exact div_le_one_of_le₀ (norm_tauPgf_le hT hindep hid hpos hs hr θ) hp

/-- Strict peak bound `‖phaseRatio T P s r θ‖ < 1` for `θ ∈ [-π, π] \ {0}` under `tiltedVar > 0`. -/
theorem norm_phaseRatio_lt_one {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (hvar : 0 < tiltedVar T P s r)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) (hne : θ ≠ 0) :
    ‖phaseRatio T P s r θ‖ < 1 := by
  rw [phaseRatio_def, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (tauPgfReal_pos hT hindep hid hpos hs hr).le]
  exact (div_lt_one (tauPgfReal_pos hT hindep hid hpos hs hr)).mpr
    (strict_norm_tauPgf_lt hT hindep hid hpos hs hr hvar hθ hne)

private lemma analyticAt_phaseRatioC {s : ℝ} (hs : 0 < s) (r : ℝ) (u : ℂ) :
    AnalyticAt ℂ (phaseRatioC T P s r) u :=
  ((analyticOnNhd_tauPgf hT hindep hid hpos hs _ trivial).comp
    (analyticAt_const.mul (analyticAt_const.mul analyticAt_id).cexp)).div_const

private lemma hasDerivAt_phaseRatioC_u {s : ℝ} (hs : 0 < s) (r : ℝ) (u : ℂ) :
    HasDerivAt (phaseRatioC T P s r) (Complex.I * ((r : ℂ) * Complex.exp (Complex.I * u)) *
      deriv (tauPgf T P s) ((r : ℂ) * Complex.exp (Complex.I * u)) /
        (tauPgfReal T P s r : ℂ)) u := by
  have hexp : HasDerivAt (fun v : ℂ ↦ (r : ℂ) * Complex.exp (Complex.I * v))
      (Complex.I * ((r : ℂ) * Complex.exp (Complex.I * u))) u :=
    (((hasDerivAt_id' u).const_mul Complex.I).cexp.const_mul (r : ℂ)).congr_deriv
      (by simp only [mul_one]; ring)
  have h := (((differentiable_tauPgf hT hindep hid hpos hs _).hasDerivAt).comp u hexp).div_const
    (tauPgfReal T P s r : ℂ)
  change HasDerivAt (phaseRatioC T P s r) _ u at h; exact h.congr_deriv (by ring)

private lemma deriv_phaseRatioC_zero {s : ℝ} (hs : 0 < s) (r : ℝ) :
    deriv (phaseRatioC T P s r) 0 = Complex.I * (tiltedMean T P s r : ℂ) := by
  have hdp := iteratedDeriv_tauPgf_ofReal_eq hT hindep hid hpos hs 1 r
  rw [iteratedDeriv_one, iteratedDeriv_one] at hdp
  rw [(hasDerivAt_phaseRatioC_u hT hindep hid hpos hs r 0).deriv, mul_zero, Complex.exp_zero,
    mul_one, hdp, tiltedMean_def]; push_cast; ring

private lemma iteratedDeriv_two_phaseRatioC_zero {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    iteratedDeriv 2 (phaseRatioC T P s r) 0 =
      -((tiltedVar T P s r + tiltedMean T P s r ^ 2 : ℝ) : ℂ) := by
  let φ : ℂ → ℂ := fun u ↦ (r : ℂ) * Complex.exp (Complex.I * u)
  have hderiv_eq : deriv (phaseRatioC T P s r) = fun u ↦
      (Complex.I / (tauPgfReal T P s r : ℂ)) * (φ u * deriv (tauPgf T P s) (φ u)) := funext fun u ↦
    by rw [(hasDerivAt_phaseRatioC_u hT hindep hid hpos hs r u).deriv]; dsimp [φ]; ring
  have hφ0 : φ 0 = (r : ℂ) := by simp [φ]
  have hφ_deriv : HasDerivAt φ (Complex.I * (r : ℂ)) 0 := by
    simpa [φ, mul_comm (r : ℂ) Complex.I] using
      ((hasDerivAt_id' (0 : ℂ)).const_mul Complex.I).cexp.const_mul (r : ℂ)
  have hdp_deriv : HasDerivAt (fun u ↦ deriv (tauPgf T P s) (φ u))
      (iteratedDeriv 2 (tauPgf T P s) (r : ℂ) * (Complex.I * (r : ℂ))) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, ← hφ0]
    exact (((analyticOnNhd_tauPgf hT hindep hid hpos hs).deriv (φ 0)
      trivial).differentiableAt.hasDerivAt).comp 0 (hφ0.symm ▸ hφ_deriv)
  have hprod := ((hφ_deriv.mul hdp_deriv).const_mul (Complex.I / (tauPgfReal T P s r : ℂ))).deriv
  change deriv (fun u ↦ (Complex.I / (tauPgfReal T P s r : ℂ)) *
    (φ u * deriv (tauPgf T P s) (φ u))) 0 = _ at hprod
  have hd1 : deriv (tauPgf T P s) (r : ℂ) = Complex.ofReal (deriv (tauPgfReal T P s) r) := by
    simpa only [iteratedDeriv_one] using iteratedDeriv_tauPgf_ofReal_eq hT hindep hid hpos hs 1 r
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq, hprod, hφ0, hd1,
    iteratedDeriv_tauPgf_ofReal_eq hT hindep hid hpos hs 2 r]
  have hsum_eq : (r * deriv (tauPgfReal T P s) r +
      r ^ 2 * iteratedDeriv 2 (tauPgfReal T P s) r) / tauPgfReal T P s r =
      tiltedVar T P s r + tiltedMean T P s r ^ 2 := by
    linarith [tauPgfReal_second_moment_eq hT hindep hid hpos hs hr,
      tiltedVar_eq_secondMoment_sub hT hindep hid hpos hs hr]
  rw [show (Complex.I / (tauPgfReal T P s r : ℂ)) *
      (Complex.I * (r : ℂ) * Complex.ofReal (deriv (tauPgfReal T P s) r) +
        (r : ℂ) * (Complex.ofReal (iteratedDeriv 2 (tauPgfReal T P s) r) * (Complex.I * r))) =
      (Complex.I * Complex.I) * (((r : ℂ) * Complex.ofReal (deriv (tauPgfReal T P s) r) +
        (r : ℂ) ^ 2 * Complex.ofReal (iteratedDeriv 2 (tauPgfReal T P s) r)) /
        (tauPgfReal T P s r : ℂ)) by ring, Complex.I_mul_I, ← hsum_eq]
  push_cast; ring

/-- Local quadratic Taylor asymptotic for `phaseRatio T P s r θ` as `θ → 0`. -/
theorem phaseRatio_isBigO {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    (fun θ : ℝ ↦ phaseRatio T P s r θ -
      (1 + Complex.I * (tiltedMean T P s r : ℂ) * (θ : ℂ) -
        (((tiltedVar T P s r + tiltedMean T P s r ^ 2) / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2)) =O[𝓝 0]
      fun θ : ℝ ↦ θ ^ 3 := by
  let Φ := phaseRatioC T P s r
  obtain ⟨C, δ, _, hδ, hbound⟩ :=
    analyticAt_taylor_two_bound (analyticAt_phaseRatioC hT hindep hid hpos hs r 0)
  have hΦ0 : Φ 0 = 1 := by
    simpa [Φ, phaseRatioC, phaseRatio_def] using
      phaseRatio_zero T P (tauPgfReal_ne_zero hT hindep hid hpos hs hr)
  refine Asymptotics.isBigO_iff.mpr ⟨C, eventually_of_mem
    (Metric.closedBall_mem_nhds (0 : ℝ) hδ) fun θ hθ ↦ ?_⟩
  have hb := hbound (θ : ℂ) (by simpa [Complex.norm_real] using hθ)
  change ‖phaseRatio T P s r θ - (Φ 0 + deriv Φ 0 * (θ : ℂ) +
    (iteratedDeriv 2 Φ 0 / 2) * (θ : ℂ) ^ 2)‖ ≤ C * ‖(θ : ℂ)‖ ^ 3 at hb
  rw [hΦ0, deriv_phaseRatioC_zero hT hindep hid hpos hs r,
    iteratedDeriv_two_phaseRatioC_zero hT hindep hid hpos hs hr, Complex.norm_real] at hb
  simpa only [Real.norm_eq_abs, abs_pow] using hb.trans_eq' (congrArg norm (by push_cast; ring))

/-- Explicit local bound on `Complex.log (phaseRatio T P s r θ)` around `θ = 0`:
`\log(p_s(r e^{i\theta}) / p_s(r)) = i \mu \theta - \frac{\sigma^2}{2}\theta^2 + O(|\theta|^3)`. -/
theorem clog_phaseRatio_local_bound {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ θ : ℝ, |θ| ≤ δ →
      phaseRatio T P s r θ ∈ Complex.slitPlane ∧
      ‖Complex.log (phaseRatio T P s r θ) -
        (Complex.I * (tiltedMean T P s r : ℂ) * (θ : ℂ) -
          ((tiltedVar T P s r / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2)‖ ≤ C * |θ| ^ 3 := by
  let Φ := phaseRatioC T P s r; let L : ℂ → ℂ := Complex.log ∘ Φ
  have hΦ0 : Φ 0 = 1 := by
    simpa [Φ, phaseRatioC, phaseRatio_def] using
      phaseRatio_zero T P (tauPgfReal_ne_zero hT hindep hid hpos hs hr)
  have hΦ_ana : AnalyticAt ℂ Φ 0 := analyticAt_phaseRatioC hT hindep hid hpos hs r 0
  obtain ⟨C, δ₁, hC, hδ₁, hbound⟩ :=
    analyticAt_taylor_two_bound (hΦ_ana.clog (hΦ0 ▸ Complex.one_mem_slitPlane))
  have hmem_slit : ∀ᶠ u in 𝓝 (0 : ℂ), Φ u ∈ Complex.slitPlane :=
    hΦ_ana.continuousAt.preimage_mem_nhds
      (Complex.isOpen_slitPlane.mem_nhds (hΦ0 ▸ Complex.one_mem_slitPlane))
  obtain ⟨δ₂, hδ₂, hδ₂_slit⟩ := Metric.mem_nhds_iff.mp hmem_slit
  have hL_deriv : ∀ᶠ u in 𝓝 (0 : ℂ), HasDerivAt L (deriv Φ u / Φ u) u := hmem_slit.mono fun u hu ↦
    (analyticAt_phaseRatioC hT hindep hid hpos hs r u).differentiableAt.hasDerivAt.clog hu
  have hL0 : L 0 = 0 := by simp [L, hΦ0]
  have hL1 : deriv L 0 = Complex.I * (tiltedMean T P s r : ℂ) := by
    rw [hL_deriv.self_of_nhds.deriv, hΦ0, div_one, deriv_phaseRatioC_zero hT hindep hid hpos hs r]
  have hL2 : iteratedDeriv 2 L 0 = -((tiltedVar T P s r : ℝ) : ℂ) := by
    have hq := hΦ_ana.deriv.differentiableAt.hasDerivAt.div hΦ_ana.differentiableAt.hasDerivAt
      (hΦ0 ▸ one_ne_zero)
    have hΦ2 := iteratedDeriv_two_phaseRatioC_zero hT hindep hid hpos hs hr
    rw [iteratedDeriv_succ, iteratedDeriv_one] at hΦ2
    change HasDerivAt (fun u ↦ deriv Φ u / Φ u) _ 0 at hq
    have hev : deriv L =ᶠ[𝓝 (0 : ℂ)] fun u ↦ deriv Φ u / Φ u :=
      hL_deriv.mono fun _ hu ↦ hu.deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hq.deriv, hΦ0, one_pow, div_one,
      mul_one, deriv_phaseRatioC_zero hT hindep hid hpos hs r, hΦ2]
    push_cast; linear_combination -(tiltedMean T P s r : ℂ) ^ 2 * Complex.I_mul_I
  refine ⟨C, min δ₁ (δ₂ / 2), hC, lt_min hδ₁ (half_pos hδ₂), fun θ hθ ↦ ⟨hδ₂_slit ?_, ?_⟩⟩
  · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    linarith [hθ.trans (min_le_right _ _)]
  · have hb := hbound (θ : ℂ) (by simpa [Complex.norm_real] using hθ.trans (min_le_left _ _))
    change ‖Complex.log (phaseRatio T P s r θ) - (L 0 + deriv L 0 * (θ : ℂ) +
      (iteratedDeriv 2 L 0 / 2) * (θ : ℂ) ^ 2)‖ ≤ C * ‖(θ : ℂ)‖ ^ 3 at hb
    rw [hL0, zero_add, hL1, hL2, Complex.norm_real] at hb
    simpa only [Real.norm_eq_abs] using hb.trans_eq' (congrArg norm (by push_cast; ring))

/-- Big-O quadratic expansion of `Complex.log (phaseRatio T P s r θ)` as `θ → 0`. -/
theorem clog_phaseRatio_isBigO {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    (fun θ : ℝ ↦ Complex.log (phaseRatio T P s r θ) -
      (Complex.I * (tiltedMean T P s r : ℂ) * (θ : ℂ) -
        ((tiltedVar T P s r / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2)) =O[𝓝 0]
      fun θ : ℝ ↦ θ ^ 3 := by
  obtain ⟨C, δ, _, hδ, hloc⟩ := clog_phaseRatio_local_bound hT hindep hid hpos hs hr
  refine Asymptotics.isBigO_iff.mpr ⟨C, eventually_of_mem
    (Metric.closedBall_mem_nhds (0 : ℝ) hδ) fun θ hθ ↦ ?_⟩
  simpa only [Real.norm_eq_abs, abs_pow] using (hloc θ (by simpa [Real.norm_eq_abs] using hθ)).2

/-- Local quadratic expansion (`L1220`) of `\alpha \log(\mathrm{phaseRatio}) - i\theta`
at the saddle point `\alpha \mu(r, s) = 1`. -/
theorem clog_phaseRatio_saddle_isBigO {s r α : ℝ} (hs : 0 < s) (hr : 0 < r)
    (hsaddle : α * tiltedMean T P s r = 1) :
    (fun θ : ℝ ↦ (α : ℂ) * Complex.log (phaseRatio T P s r θ) - Complex.I * (θ : ℂ) +
      ((α * tiltedVar T P s r / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2) =O[𝓝 0]
      fun θ : ℝ ↦ θ ^ 3 := by
  have hαμ : (α : ℂ) * (tiltedMean T P s r : ℂ) = 1 := by exact_mod_cast hsaddle
  rw [show (fun θ : ℝ ↦ (α : ℂ) * Complex.log (phaseRatio T P s r θ) - Complex.I * (θ : ℂ) +
      ((α * tiltedVar T P s r / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2) = fun θ : ℝ ↦ (α : ℂ) *
        (Complex.log (phaseRatio T P s r θ) - (Complex.I * (tiltedMean T P s r : ℂ) * (θ : ℂ) -
          ((tiltedVar T P s r / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2)) from funext fun θ ↦ by
      push_cast; linear_combination Complex.I * (θ : ℂ) * hαμ]
  exact (clog_phaseRatio_isBigO hT hindep hid hpos hs hr).const_mul_left (α : ℂ)

/-- Sub-Gaussian decay `‖phaseRatio T P s r θ‖ ≤ Real.exp (-c * θ^2)` near `θ = 0` for any
`c < \sigma^2(s, r) / 2`. -/
theorem norm_phaseRatio_le_exp_neg_sq_of_lt {s r c : ℝ} (hs : 0 < s) (hr : 0 < r)
    (hc : c < tiltedVar T P s r / 2) :
    ∃ δ > 0, ∀ θ : ℝ, |θ| ≤ δ → ‖phaseRatio T P s r θ‖ ≤ Real.exp (-c * θ ^ 2) := by
  obtain ⟨C, δ₀, hC, hδ₀, hloc⟩ := clog_phaseRatio_local_bound hT hindep hid hpos hs hr
  let η : ℝ := tiltedVar T P s r / 2 - c
  refine ⟨min δ₀ (η / C), lt_min hδ₀ (div_pos (sub_pos.mpr hc) hC), fun θ hθ ↦ ?_⟩
  obtain ⟨hslit, hbound⟩ := hloc θ (hθ.trans (min_le_left _ _))
  have hre_le : (Complex.log (phaseRatio T P s r θ)).re +
      (tiltedVar T P s r / 2) * θ ^ 2 ≤ C * |θ| ^ 3 := by
    have h := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hbound)
    have hq : (Complex.I * (tiltedMean T P s r : ℂ) * (θ : ℂ) -
        ((tiltedVar T P s r / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2).re = -(tiltedVar T P s r / 2) * θ ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
      simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [Complex.sub_re, hq] at h; linarith
  rw [← Complex.exp_log (Complex.slitPlane_ne_zero hslit), Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have h3 : C * |θ| * θ ^ 2 = C * |θ| ^ 3 := by rw [← sq_abs θ]; ring
  have hη : C * |θ| * θ ^ 2 ≤ η * θ ^ 2 := mul_le_mul_of_nonneg_right
    ((le_div_iff₀' hC).mp (hθ.trans (min_le_right _ _))) (sq_nonneg θ)
  dsimp only [η] at hη; linarith

/-- Sub-Gaussian decay `‖phaseRatio T P s r θ‖ ≤ Real.exp (-c * θ^2)` near `θ = 0` for some
`c > 0, δ > 0` whenever `tiltedVar T P s r > 0`. -/
theorem norm_phaseRatio_le_exp_neg_sq {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (hvar : 0 < tiltedVar T P s r) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ θ : ℝ, |θ| ≤ δ →
      ‖phaseRatio T P s r θ‖ ≤ Real.exp (-c * θ ^ 2) :=
  let ⟨δ, hδ, h⟩ := norm_phaseRatio_le_exp_neg_sq_of_lt hT hindep hid hpos hs hr
    (c := tiltedVar T P s r / 4) (by linarith)
  ⟨tiltedVar T P s r / 4, δ, by linarith, hδ, h⟩

/-- Uniform off-peak circular bound: for every `δ > 0`, there is `η ∈ (0, 1)` such that
`‖phaseRatio T P s r θ‖ < 1 - η` for all `θ ∈ [-π, π]` with `|θ| ≥ δ`. -/
theorem norm_phaseRatio_lt_one_sub_of_abs_ge {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (hvar : 0 < tiltedVar T P s r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η ∈ Set.Ioo (0 : ℝ) 1, ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, δ ≤ |θ| →
      ‖phaseRatio T P s r θ‖ < 1 - η := by
  let K : Set ℝ := Set.Icc (-Real.pi) Real.pi ∩ {θ : ℝ | δ ≤ |θ|}
  by_cases hK : K.Nonempty
  · obtain ⟨θ₀, hθ₀_mem, hθ₀_max⟩ := (isCompact_Icc.inter_right
      (isClosed_le continuous_const continuous_abs)).exists_isMaxOn hK
      (continuous_phaseRatio hT hindep hid hpos hs r).norm.continuousOn
    have hm_lt : ‖phaseRatio T P s r θ₀‖ < 1 := norm_phaseRatio_lt_one hT hindep hid hpos hs hr hvar
      hθ₀_mem.1 fun h0 ↦ by have h : δ ≤ |θ₀| := hθ₀_mem.2; rw [h0, abs_zero] at h; linarith
    refine ⟨(1 - ‖phaseRatio T P s r θ₀‖) / 2, ⟨by linarith, by
        linarith [norm_nonneg (phaseRatio T P s r θ₀)]⟩, fun θ hθ hθδ ↦ by
      have hle : ‖phaseRatio T P s r θ‖ ≤ ‖phaseRatio T P s r θ₀‖ := hθ₀_max ⟨hθ, hθδ⟩
      linarith⟩
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun θ hθ hθδ ↦ absurd ⟨θ, hθ, hθδ⟩ hK⟩

end

end Papers.arxiv_2606_04837
