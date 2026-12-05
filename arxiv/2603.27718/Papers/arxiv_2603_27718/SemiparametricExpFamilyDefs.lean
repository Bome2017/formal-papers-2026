module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "Induced
   replication and the assessment of models", arXiv:2603.27718 (v3),
   https://arxiv.org/abs/2603.27718. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.ExponentialFamily.Basic
public import PaperLib.Statistics.ExponentialFamily.SingleParameter
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2603_27718.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Semiparametric Exponential-Family Regression Definitions and Gaussian Factorization

This module defines the semiparametric canonical exponential-family regression model
(`eqGeneralForm`), piecewise-constant approximation (`eqLocalConstant`), equally spaced
partitions of `[0, 1]`, joint density ratios, and the exact Gaussian conditional model (`eqCondExp`)
for Section 5 (`secExpFamilyReg`) and Appendix C of H. S. Battey and N. Reid, *Induced replication
and the assessment of models* (`arXiv:2603.27718v3`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2603_27718

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology

/-! ### Canonical exponential-family regression and equally spaced partitions -/

/-- Binary treatment indicator predicate `t i ∈ {0, 1}` for every unit `i`. -/
def IsBinaryTreatment {n : ℕ} (t : Fin n → ℝ) : Prop := ∀ i, t i = 0 ∨ t i = 1

theorem isBinaryTreatment_def {n : ℕ} (t : Fin n → ℝ) :
    IsBinaryTreatment t = ∀ i, t i = 0 ∨ t i = 1 := by rfl
@[simp] theorem isBinaryTreatment_iff {n : ℕ} (t : Fin n → ℝ) :
    IsBinaryTreatment t ↔ ∀ i, t i = 0 ∨ t i = 1 := by rfl

/-- True natural parameter `t i * β + h (x i)` in the canonical regression model. -/
noncomputable def semiparamRegNatParam {n : ℕ} (t : Fin n → ℝ) (h : ℝ → ℝ) (x : Fin n → ℝ)
    (β : ℝ) (i : Fin n) : ℝ := t i * β + h (x i)

theorem semiparamRegNatParam_def {n : ℕ} (t : Fin n → ℝ) (h : ℝ → ℝ) (x : Fin n → ℝ)
    (β : ℝ) : semiparamRegNatParam t h x β = fun i ↦ t i * β + h (x i) := by rfl
@[simp] theorem semiparamRegNatParam_apply {n : ℕ} (t : Fin n → ℝ) (h : ℝ → ℝ) (x : Fin n → ℝ)
    (β : ℝ) (i : Fin n) : semiparamRegNatParam t h x β i = t i * β + h (x i) := by rfl

/-- Piecewise-constant natural parameter `t i * β + γ (block i)` under `eqLocalConstant`. -/
noncomputable def localConstNatParam {n m : ℕ} (t : Fin n → ℝ) (block : Fin n → Fin m)
    (γ : Fin m → ℝ) (β : ℝ) (i : Fin n) : ℝ := t i * β + γ (block i)

theorem localConstNatParam_def {n m : ℕ} (t : Fin n → ℝ) (block : Fin n → Fin m) (γ : Fin m → ℝ)
    (β : ℝ) : localConstNatParam t block γ β = fun i ↦ t i * β + γ (block i) := by rfl
@[simp] theorem localConstNatParam_apply {n m : ℕ} (t : Fin n → ℝ) (block : Fin n → Fin m)
    (γ : Fin m → ℝ) (β : ℝ) (i : Fin n) :
    localConstNatParam t block γ β i = t i * β + γ (block i) := by rfl

/-- Joint distribution of `(Y₁, …, Yₙ)` under the true semiparametric regression model. -/
noncomputable def trueRegJointMeasure {n : ℕ} (ν : Measure ℝ) (a : ℝ → ℝ) (t x : Fin n → ℝ)
    (h : ℝ → ℝ) (β : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i ↦ spefMeasure ν a (semiparamRegNatParam t h x β i)

theorem trueRegJointMeasure_def {n : ℕ} (ν : Measure ℝ) (a : ℝ → ℝ) (t x : Fin n → ℝ)
    (h : ℝ → ℝ) (β : ℝ) :
    trueRegJointMeasure ν a t x h β =
      Measure.pi fun i ↦ spefMeasure ν a (semiparamRegNatParam t h x β i) := by rfl

/-- Joint distribution of `(Y₁, …, Yₙ)` under the piecewise-constant approximating model. -/
noncomputable def localConstJointMeasure {n m : ℕ} (ν : Measure ℝ) (a : ℝ → ℝ) (t : Fin n → ℝ)
    (block : Fin n → Fin m) (γ : Fin m → ℝ) (β : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i ↦ spefMeasure ν a (localConstNatParam t block γ β i)

theorem localConstJointMeasure_def {n m : ℕ} (ν : Measure ℝ) (a : ℝ → ℝ) (t : Fin n → ℝ)
    (block : Fin n → Fin m) (γ : Fin m → ℝ) (β : ℝ) :
    localConstJointMeasure ν a t block γ β =
      Measure.pi fun i ↦ spefMeasure ν a (localConstNatParam t block γ β i) := by rfl

/-- Joint product density `f*_Y(y; β, h)` with respect to `ν^n`. -/
noncomputable def trueRegJointPDF {n : ℕ} (ν : Measure ℝ) (a : ℝ → ℝ) (t x : Fin n → ℝ)
    (h : ℝ → ℝ) (β : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, expFamilyPDFReal ν a spefStat (fun _ ↦ semiparamRegNatParam t h x β i) (y i)

@[simp] theorem trueRegJointPDF_apply {n : ℕ} (ν : Measure ℝ) (a : ℝ → ℝ) (t x : Fin n → ℝ)
    (h : ℝ → ℝ) (β : ℝ) (y : Fin n → ℝ) :
    trueRegJointPDF ν a t x h β y =
      ∏ i : Fin n, expFamilyPDFReal ν a spefStat (fun _ ↦ semiparamRegNatParam t h x β i) (y i) :=
  by rfl

/-- Approximating joint product density `f_Y(y; β, γ)` with respect to `ν^n`. -/
noncomputable def localConstJointPDF {n m : ℕ} (ν : Measure ℝ) (a : ℝ → ℝ) (t : Fin n → ℝ)
    (block : Fin n → Fin m) (γ : Fin m → ℝ) (β : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, expFamilyPDFReal ν a spefStat (fun _ ↦ localConstNatParam t block γ β i) (y i)

@[simp] theorem localConstJointPDF_apply {n m : ℕ} (ν : Measure ℝ) (a : ℝ → ℝ) (t : Fin n → ℝ)
    (block : Fin n → Fin m) (γ : Fin m → ℝ) (β : ℝ) (y : Fin n → ℝ) :
    localConstJointPDF ν a t block γ β y =
      ∏ i : Fin n, expFamilyPDFReal ν a spefStat (fun _ ↦ localConstNatParam t block γ β i) (y i) :=
  by rfl

/-- Canonical equally-spaced `m`-bin index `min (m - 1) ⌊m * x⌋₊` on `[0, 1]`. -/
noncomputable def eqSpacedBlock (m : ℕ) (hm : 0 < m) (x : ℝ) : Fin m :=
  ⟨min (m - 1) ⌊(m : ℝ) * x⌋₊, Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hm zero_lt_one)⟩

/-- Predicate asserting that `block` assigns every covariate `x i` to an interval
`[j / m, (j + 1) / m]` of an equally-spaced `m`-partition of `[0, 1]`. -/
def IsEquallySpacedPartition {n : ℕ} (m : ℕ) (x : Fin n → ℝ) (block : Fin n → Fin m) : Prop :=
  ∀ i, x i ∈ Icc ((block i : ℝ) / m) (((block i : ℝ) + 1) / m)

@[simp]
theorem isEquallySpacedPartition_iff {n : ℕ} (m : ℕ) (x : Fin n → ℝ) (block : Fin n → Fin m) :
    IsEquallySpacedPartition m x block ↔
      ∀ i, x i ∈ Icc ((block i : ℝ) / m) (((block i : ℝ) + 1) / m) := by rfl

/-- `eqSpacedBlock` induces an equally-spaced `m`-partition when covariates lie in `[0, 1]`. -/
theorem isEquallySpacedPartition_eqSpacedBlock {n m : ℕ} (hm : 0 < m) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1) :
    IsEquallySpacedPartition m x (fun i ↦ eqSpacedBlock m hm (x i)) := by
  intro i
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h0 : 0 ≤ (m : ℝ) * x i := mul_nonneg hm_pos.le (hx i).1
  rcases eq_or_lt_of_le (hx i).2 with hxeq | hxlt
  · have hfl : ⌊(m : ℝ) * x i⌋₊ = m := by rw [hxeq, mul_one, Nat.floor_natCast]
    have hmin : min (m - 1) ⌊(m : ℝ) * x i⌋₊ = m - 1 := by rw [hfl]; omega
    simp only [eqSpacedBlock, Fin.val_mk, hmin]
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := Nat.cast_pred hm
    rw [hm1, mem_Icc, hxeq]
    exact ⟨(div_le_one hm_pos).mpr (by linarith), by rw [sub_add_cancel, div_self hm_pos.ne']⟩
  · have hmlt : (m : ℝ) * x i < m := by nlinarith
    have hfl_lt : ⌊(m : ℝ) * x i⌋₊ < m := (Nat.floor_lt h0).mpr hmlt
    have hmin : min (m - 1) ⌊(m : ℝ) * x i⌋₊ = ⌊(m : ℝ) * x i⌋₊ := by omega
    simp only [eqSpacedBlock, Fin.val_mk, hmin, mem_Icc]
    exact ⟨(div_le_iff₀ hm_pos).mpr (by linarith [Nat.floor_le h0]),
      (le_div_iff₀ hm_pos).mpr (by linarith [Nat.lt_floor_add_one ((m : ℝ) * x i)])⟩

/-- Piecewise-constant approximation error bound `O(m ^ (-α))` for `HolderOnWith C α h [0, 1]`
on an equally-spaced `m`-partition (`DeVore1998`, p. 62). -/
theorem holderApproxError_le {n m : ℕ} (hm : 1 ≤ m) {C α : ℝ≥0} {h : ℝ → ℝ}
    (hh : HolderOnWith C α h (Icc 0 1)) {x : Fin n → ℝ} {block : Fin n → Fin m}
    (hpart : IsEquallySpacedPartition m x block) (i : Fin n) :
    |h (x i) - h ((block i : ℝ) / m)| ≤ (C : ℝ) * (m : ℝ) ^ (-(α : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hx_mem : x i ∈ Icc (0 : ℝ) 1 :=
    ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hm_pos.le) (hpart i).1,
      le_trans (hpart i).2 ((div_le_one hm_pos).mpr (by exact_mod_cast (block i).isLt))⟩
  have hj_mem : ((block i : ℝ) / m) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hm_pos.le,
      (div_le_one hm_pos).mpr (by exact_mod_cast (block i).isLt.le)⟩
  have hdist : dist (x i) ((block i : ℝ) / m) ≤ (m : ℝ)⁻¹ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hpart i).1)]
    have hle := (hpart i).2
    have hsub : ((block i : ℝ) + 1) / m - (block i : ℝ) / m = (m : ℝ)⁻¹ := by
      field_simp [hm_pos.ne']; ring
    linarith
  have hhold := hh.dist_le hx_mem hj_mem
  have hrpow : dist (x i) ((block i : ℝ) / m) ^ (α : ℝ) ≤ ((m : ℝ)⁻¹) ^ (α : ℝ) :=
    Real.rpow_le_rpow dist_nonneg hdist α.coe_nonneg
  rw [← Real.dist_eq]
  calc dist (h (x i)) (h ((block i : ℝ) / m))
      ≤ (C : ℝ) * dist (x i) ((block i : ℝ) / m) ^ (α : ℝ) := hhold
    _ ≤ (C : ℝ) * ((m : ℝ)⁻¹) ^ (α : ℝ) := mul_le_mul_of_nonneg_left hrpow C.coe_nonneg
    _ = (C : ℝ) * (m : ℝ) ^ (-(α : ℝ)) := by
        rw [Real.inv_rpow hm_pos.le, Real.rpow_neg hm_pos.le]

/-! ### General exponential-family joint ratio and log-expectation identities -/

/-- Exact multiplicative factorization relating `trueRegJointPDF` and `localConstJointPDF`. -/
theorem trueRegJointPDF_eq_exp_mul_localConstJointPDF {n m : ℕ} (ν : Measure ℝ) (a : ℝ → ℝ)
    (t x : Fin n → ℝ) (h : ℝ → ℝ) (block : Fin n → Fin m) (γ : Fin m → ℝ) (β : ℝ)
    (y : Fin n → ℝ) :
    trueRegJointPDF ν a t x h β y =
      Real.exp (∑ i : Fin n, ((h (x i) - γ (block i)) * y i -
        (spefLogPartition ν a (semiparamRegNatParam t h x β i) -
          spefLogPartition ν a (localConstNatParam t block γ β i)))) *
      localConstJointPDF ν a t block γ β y := by
  rw [trueRegJointPDF_apply, localConstJointPDF_apply, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [expFamilyPDFReal_apply, Fin.sum_univ_one, spefStat_apply, semiparamRegNatParam_apply,
    localConstNatParam_apply, spefLogPartition_apply]
  rw [mul_left_comm, ← Real.exp_add]
  congr 2; ring

/-- Quotient identity `trueRegJointPDF / localConstJointPDF` on positive-carrier points. -/
theorem trueRegJointPDF_div_localConstJointPDF_eq {n m : ℕ} (ν : Measure ℝ) (a : ℝ → ℝ)
    (t x : Fin n → ℝ) (h : ℝ → ℝ) (block : Fin n → Fin m) (γ : Fin m → ℝ) (β : ℝ)
    {y : Fin n → ℝ} (ha : ∀ i, a (y i) ≠ 0) :
    trueRegJointPDF ν a t x h β y / localConstJointPDF ν a t block γ β y =
      Real.exp (∑ i : Fin n, ((h (x i) - γ (block i)) * y i -
        (spefLogPartition ν a (semiparamRegNatParam t h x β i) -
          spefLogPartition ν a (localConstNatParam t block γ β i)))) := by
  have hne : localConstJointPDF ν a t block γ β y ≠ 0 := by
    rw [localConstJointPDF_apply, Finset.prod_ne_zero_iff]
    exact fun i _ ↦ mul_ne_zero (ha i) (Real.exp_ne_zero _)
  rw [trueRegJointPDF_eq_exp_mul_localConstJointPDF, mul_div_cancel_right₀ _ hne]

private lemma integrable_pi_prod_nonneg {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] {f : Fin n → ℝ → ℝ} (hf_meas : ∀ i, Measurable (f i))
    (hf_nn : ∀ i u, 0 ≤ f i u) (hf_int : ∀ i, Integrable (f i) (μ i)) :
    Integrable (fun y : Fin n → ℝ ↦ ∏ i : Fin n, f i (y i)) (Measure.pi μ) ∧
      ∫ y : Fin n → ℝ, (∏ i : Fin n, f i (y i)) ∂(Measure.pi μ) =
        ∏ i : Fin n, ∫ u : ℝ, f i u ∂(μ i) := by
  have hmeas : Measurable (fun y : Fin n → ℝ ↦ ∏ i : Fin n, f i (y i)) :=
    Finset.measurable_prod Finset.univ fun i _ ↦ (hf_meas i).comp (measurable_pi_apply i)
  have hprod_nn : ∀ y : Fin n → ℝ, 0 ≤ ∏ i : Fin n, f i (y i) :=
    fun y ↦ Finset.prod_nonneg fun i _ ↦ hf_nn i (y i)
  have hlint : ∫⁻ y : Fin n → ℝ, ‖∏ i : Fin n, f i (y i)‖ₑ ∂(Measure.pi μ) =
      ∏ i : Fin n, ENNReal.ofReal (∫ u, f i u ∂(μ i)) := by
    calc ∫⁻ y : Fin n → ℝ, ‖∏ i : Fin n, f i (y i)‖ₑ ∂(Measure.pi μ)
        = ∫⁻ y : Fin n → ℝ, ∏ i : Fin n, ENNReal.ofReal (f i (y i)) ∂(Measure.pi μ) := by
            refine lintegral_congr fun y ↦ ?_
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hprod_nn y),
              ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hf_nn i (y i))]
      _ = ∏ i : Fin n, ∫⁻ u, ENNReal.ofReal (f i u) ∂(μ i) :=
            TauCeti.lintegral_fintype_prod_eq_prod μ fun i ↦ ENNReal.measurable_ofReal.comp
              (hf_meas i)
      _ = ∏ i : Fin n, ENNReal.ofReal (∫ u, f i u ∂(μ i)) :=
            Finset.prod_congr rfl fun i _ ↦ (ofReal_integral_eq_lintegral_ofReal (hf_int i)
              (Eventually.of_forall (hf_nn i))).symm
  refine ⟨⟨hmeas.aestronglyMeasurable, by
      rw [HasFiniteIntegral, hlint]
      exact ENNReal.prod_lt_top (fun _ _ ↦ ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hprod_nn)
      hmeas.aestronglyMeasurable]
  have heq : ∫⁻ y : Fin n → ℝ, ENNReal.ofReal (∏ i : Fin n, f i (y i)) ∂(Measure.pi μ) =
      ENNReal.ofReal (∏ i : Fin n, ∫ u, f i u ∂(μ i)) := by
    calc ∫⁻ y : Fin n → ℝ, ENNReal.ofReal (∏ i : Fin n, f i (y i)) ∂(Measure.pi μ)
        = ∫⁻ y : Fin n → ℝ, ‖∏ i : Fin n, f i (y i)‖ₑ ∂(Measure.pi μ) := by
            refine lintegral_congr fun y ↦ ?_
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hprod_nn y)]
      _ = ∏ i : Fin n, ENNReal.ofReal (∫ u, f i u ∂(μ i)) := hlint
      _ = ENNReal.ofReal (∏ i : Fin n, ∫ u, f i u ∂(μ i)) :=
            (ENNReal.ofReal_prod_of_nonneg fun i _ ↦
              integral_nonneg fun u ↦ hf_nn i u).symm
  rw [heq, ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ integral_nonneg fun u ↦ hf_nn i u)]

/-- Exact joint density ratio log-expectation identity for canonical SPEF regression, recovering
the log-partition second-difference identity corresponding to `propApproxError2` on `(Y₁, …, Yₙ)`.
-/
theorem log_integral_trueRegJointPDF_div_localConstJointPDF_eq {n m : ℕ} {ν : Measure ℝ}
    [SigmaFinite ν] {a : ℝ → ℝ} (ha_meas : Measurable a) (ha_nn : ∀ u, 0 ≤ a u)
    (t x : Fin n → ℝ) (h : ℝ → ℝ) (block : Fin n → Fin m) (γ : Fin m → ℝ) (β : ℝ)
    (hdom : ∀ i, 2 * semiparamRegNatParam t h x β i - localConstNatParam t block γ β i ∈
      spefNaturalDomain ν a) :
    Real.log (∫ y : Fin n → ℝ,
      (trueRegJointPDF ν a t x h β y / localConstJointPDF ν a t block γ β y) *
        trueRegJointPDF ν a t x h β y ∂(Measure.pi fun _ ↦ ν)) =
      ∑ i : Fin n,
        (spefLogPartition ν a (2 * semiparamRegNatParam t h x β i -
            localConstNatParam t block γ β i) -
          2 * spefLogPartition ν a (semiparamRegNatParam t h x β i) +
          spefLogPartition ν a (localConstNatParam t block γ β i)) := by
  let θs (i : Fin n) := semiparamRegNatParam t h x β i
  let θ (i : Fin n) := localConstNatParam t block γ β i
  let θ2 (i : Fin n) := 2 * θs i - θ i
  let c (i : Fin n) := Real.exp (-2 * spefLogPartition ν a (θs i) + spefLogPartition ν a (θ i))
  let g (i : Fin n) (u : ℝ) := c i * expFamilyIntegrand a spefStat (fun _ ↦ θ2 i) u
  have hg_eq : (fun y : Fin n → ℝ ↦
      (trueRegJointPDF ν a t x h β y / localConstJointPDF ν a t block γ β y) *
        trueRegJointPDF ν a t x h β y) = fun y ↦ ∏ i : Fin n, g i (y i) := by
    ext y
    by_cases hzero : ∃ i, a (y i) = 0
    · obtain ⟨i₀, hi₀⟩ := hzero
      have hLHS0 : trueRegJointPDF ν a t x h β y = 0 := by
        rw [trueRegJointPDF_apply, Finset.prod_eq_zero (Finset.mem_univ i₀)]
        rw [expFamilyPDFReal_apply, hi₀, zero_mul]
      have hRHS0 : ∏ i : Fin n, g i (y i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [g, expFamilyIntegrand_apply, hi₀])
      rw [hLHS0, zero_div, zero_mul, hRHS0]
    · push Not at hzero
      rw [trueRegJointPDF_div_localConstJointPDF_eq ν a t x h block γ β hzero,
        trueRegJointPDF_apply, Real.exp_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [g, c, expFamilyPDFReal_apply, expFamilyIntegrand_apply, Fin.sum_univ_one,
        spefStat_apply, spefLogPartition_apply, θs, θ, θ2, semiparamRegNatParam_apply,
        localConstNatParam_apply]
      rw [mul_left_comm, ← Real.exp_add, mul_left_comm (Real.exp _) (a (y i)), ← Real.exp_add]
      congr 2; ring
  have hdom' : ∀ i, Integrable (expFamilyIntegrand a spefStat (fun _ ↦ θ2 i)) ν ∧
      0 < partitionFn ν a spefStat (fun _ ↦ θ2 i) := fun i ↦
    (mem_naturalParamDomain_iff _ _ _ _).mp ((mem_spefNaturalDomain_iff _ _ _).mp (hdom i))
  have hpi := integrable_pi_prod_nonneg (fun _ : Fin n ↦ ν) (f := g)
    (fun i ↦ measurable_const.mul (measurable_expFamilyIntegrand ha_meas measurable_spefStat _))
    (fun i u ↦ mul_nonneg (Real.exp_pos _).le (expFamilyIntegrand_nonneg (ha_nn u)))
    (fun i ↦ (hdom' i).1.const_mul (c i))
  rw [hg_eq, hpi.2]
  have hcoord : ∀ i, ∫ u, g i u ∂ν =
      Real.exp (spefLogPartition ν a (θ2 i) - 2 * spefLogPartition ν a (θs i) +
        spefLogPartition ν a (θ i)) := fun i ↦ by
    rw [show ∫ u, g i u ∂ν = c i * partitionFn ν a spefStat (fun _ ↦ θ2 i) from
      integral_const_mul _ _, ← Real.exp_log (hdom' i).2, ← logPartition_apply,
      ← spefLogPartition_apply, ← Real.exp_add]
    congr 1; ring
  simp_rw [hcoord, ← Real.exp_sum, Real.log_exp]
  rfl

/-- Specialization of `log_integral_trueRegJointPDF_div_localConstJointPDF_eq` to the unit-variance
Gaussian location family, yielding `∑ i, (h (x i) - γ (block i)) ^ 2`. -/
theorem log_integral_trueRegJointPDF_div_localConstJointPDF_gaussianLoc {n m : ℕ}
    (t x : Fin n → ℝ) (h : ℝ → ℝ) (block : Fin n → Fin m) (γ : Fin m → ℝ) (β : ℝ) :
    Real.log (∫ y : Fin n → ℝ,
      (trueRegJointPDF volume gaussianLocCarrier t x h β y /
          localConstJointPDF volume gaussianLocCarrier t block γ β y) *
        trueRegJointPDF volume gaussianLocCarrier t x h β y ∂(Measure.pi fun _ ↦ volume)) =
      ∑ i : Fin n, (h (x i) - γ (block i)) ^ 2 := by
  have ha_meas : Measurable gaussianLocCarrier :=
    measurable_const.mul (Real.continuous_exp.measurable.comp (by fun_prop))
  have ha_nn : ∀ u, 0 ≤ gaussianLocCarrier u := fun u ↦ by
    rw [gaussianLocCarrier_apply]; positivity
  have hdom : ∀ i, 2 * semiparamRegNatParam t h x β i - localConstNatParam t block γ β i ∈
      spefNaturalDomain volume gaussianLocCarrier := fun _ ↦ by
    rw [spefNaturalDomain_gaussianLoc]; trivial
  rw [log_integral_trueRegJointPDF_div_localConstJointPDF_eq ha_meas ha_nn t x h block γ β hdom]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [spefLogPartition_gaussianLoc, semiparamRegNatParam_apply, localConstNatParam_apply]
  ring

/-! ### Exact Gaussian conditional model (`eqCondExp`) and density factorization -/

/-- Partition block `I_j = {i : Fin n | block i = j}`. -/
def partBlock {n m : ℕ} (block : Fin n → Fin m) (j : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ block i = j

@[simp] theorem mem_partBlock_iff {n m : ℕ} (block : Fin n → Fin m) (j : Fin m) (i : Fin n) :
    i ∈ partBlock block j ↔ block i = j := by simp [partBlock]

/-- Treated count `n_{j1} = ∑ i ∈ I_j, t i` in block `I_j`. -/
def gaussTreatedSum {n : ℕ} (t : Fin n → ℝ) (I_j : Finset (Fin n)) : ℝ := ∑ i ∈ I_j, t i

@[simp] theorem gaussTreatedSum_apply {n : ℕ} (t : Fin n → ℝ) (I_j : Finset (Fin n)) :
    gaussTreatedSum t I_j = ∑ i ∈ I_j, t i := by rfl

/-- Control count `n_{j0} = |I_j| - n_{j1}` in block `I_j`. -/
def gaussControlSum {n : ℕ} (t : Fin n → ℝ) (I_j : Finset (Fin n)) : ℝ :=
  (I_j.card : ℝ) - gaussTreatedSum t I_j

@[simp] theorem gaussControlSum_apply {n : ℕ} (t : Fin n → ℝ) (I_j : Finset (Fin n)) :
    gaussControlSum t I_j = (I_j.card : ℝ) - gaussTreatedSum t I_j := by rfl

/-- Real-valued conditional variance `σ_j^2 = n_{j0} * n_{j1} / |I_j|` in block `I_j`. -/
noncomputable def gaussCondVarReal {n : ℕ} (t : Fin n → ℝ) (I_j : Finset (Fin n)) : ℝ :=
  gaussControlSum t I_j * gaussTreatedSum t I_j / (I_j.card : ℝ)

@[simp] theorem gaussCondVarReal_apply {n : ℕ} (t : Fin n → ℝ) (I_j : Finset (Fin n)) :
    gaussCondVarReal t I_j = gaussControlSum t I_j * gaussTreatedSum t I_j / (I_j.card : ℝ) := by
  rfl

/-- Nonnegative conditional variance `σ_j^2 : ℝ≥0` for `gaussianReal` / `gaussianPDFReal`. -/
noncomputable def gaussCondVar {n : ℕ} (t : Fin n → ℝ) (I_j : Finset (Fin n)) : ℝ≥0 :=
  (gaussCondVarReal t I_j).toNNReal

@[simp] theorem gaussCondVar_apply {n : ℕ} (t : Fin n → ℝ) (I_j : Finset (Fin n)) :
    gaussCondVar t I_j = (gaussCondVarReal t I_j).toNNReal := by rfl

/-- Nonnegativity of `gaussCondVarReal` for binary treatments. -/
theorem gaussCondVarReal_nonneg {n : ℕ} {t : Fin n → ℝ} (ht : IsBinaryTreatment t)
    (I_j : Finset (Fin n)) : 0 ≤ gaussCondVarReal t I_j := by
  have h0 : 0 ≤ gaussTreatedSum t I_j :=
    Finset.sum_nonneg fun i _ ↦ by rcases ht i with hi | hi <;> linarith
  have h1 : gaussTreatedSum t I_j ≤ (I_j.card : ℝ) := by
    calc ∑ i ∈ I_j, t i ≤ ∑ _i ∈ I_j, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ by rcases ht i with hi | hi <;> linarith
      _ = (I_j.card : ℝ) := by simp
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr h1) h0) (Nat.cast_nonneg _)

/-- Coercion `(gaussCondVar t I_j : ℝ) = gaussCondVarReal t I_j` under binary treatments. -/
theorem gaussCondVar_coe {n : ℕ} {t : Fin n → ℝ} (ht : IsBinaryTreatment t)
    (I_j : Finset (Fin n)) : (gaussCondVar t I_j : ℝ) = gaussCondVarReal t I_j :=
  Real.coe_toNNReal _ (gaussCondVarReal_nonneg ht I_j)

/-- Treatment-control covariate bias `Δμ_j = ∑ i ∈ I_j, (t i - n_{j1} / |I_j|) * h (x i)`. -/
noncomputable def gaussRegDeltaMu {n : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ)
    (I_j : Finset (Fin n)) : ℝ :=
  ∑ i ∈ I_j, (t i - gaussTreatedSum t I_j / (I_j.card : ℝ)) * h (x i)

@[simp] theorem gaussRegDeltaMu_apply {n : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ)
    (I_j : Finset (Fin n)) :
    gaussRegDeltaMu t x h I_j =
      ∑ i ∈ I_j, (t i - gaussTreatedSum t I_j / (I_j.card : ℝ)) * h (x i) := by rfl

/-- True conditional mean of `V_j` given `S_j = s` under the Gaussian model. -/
noncomputable def gaussPartCondMean {n : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ)
    (I_j : Finset (Fin n)) (β s : ℝ) : ℝ :=
  (gaussTreatedSum t I_j / (I_j.card : ℝ)) * s + gaussCondVarReal t I_j * β +
    gaussRegDeltaMu t x h I_j

@[simp] theorem gaussPartCondMean_apply {n : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ)
    (I_j : Finset (Fin n)) (β s : ℝ) :
    gaussPartCondMean t x h I_j β s =
      (gaussTreatedSum t I_j / (I_j.card : ℝ)) * s + gaussCondVarReal t I_j * β +
        gaussRegDeltaMu t x h I_j := by rfl

/-- Piecewise-constant approximating conditional mean of `V_j` given `S_j = s`, explicitly
independent of `γ_j` (`eqCondExp`). -/
noncomputable def gaussApproxPartCondMean {n : ℕ} (t : Fin n → ℝ) (I_j : Finset (Fin n))
    (β s : ℝ) : ℝ :=
  (gaussTreatedSum t I_j / (I_j.card : ℝ)) * s + gaussCondVarReal t I_j * β

@[simp] theorem gaussApproxPartCondMean_apply {n : ℕ} (t : Fin n → ℝ) (I_j : Finset (Fin n))
    (β s : ℝ) :
    gaussApproxPartCondMean t I_j β s =
      (gaussTreatedSum t I_j / (I_j.card : ℝ)) * s + gaussCondVarReal t I_j * β := by rfl

/-- True conditional density `f^*_{V_j | S_j}(v | s; β, h)` within block `I_j`. -/
noncomputable def gaussPartCondPDF {n : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ)
    (I_j : Finset (Fin n)) (β s v : ℝ) : ℝ :=
  gaussianPDFReal (gaussPartCondMean t x h I_j β s) (gaussCondVar t I_j) v

@[simp] theorem gaussPartCondPDF_apply {n : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ)
    (I_j : Finset (Fin n)) (β s v : ℝ) :
    gaussPartCondPDF t x h I_j β s v =
      gaussianPDFReal (gaussPartCondMean t x h I_j β s) (gaussCondVar t I_j) v := by rfl

/-- Approximating conditional density `f_{V_j | S_j}(v | s; β)` within block `I_j`. -/
noncomputable def gaussApproxPartCondPDF {n : ℕ} (t : Fin n → ℝ) (I_j : Finset (Fin n))
    (β s v : ℝ) : ℝ :=
  gaussianPDFReal (gaussApproxPartCondMean t I_j β s) (gaussCondVar t I_j) v

@[simp] theorem gaussApproxPartCondPDF_apply {n : ℕ} (t : Fin n → ℝ) (I_j : Finset (Fin n))
    (β s v : ℝ) :
    gaussApproxPartCondPDF t I_j β s v =
      gaussianPDFReal (gaussApproxPartCondMean t I_j β s) (gaussCondVar t I_j) v := by rfl

/-- True conditional CDF `F^*_{V_j | S_j}(v | s; β, h)` within block `I_j`. -/
noncomputable def gaussPartCondCDF {n : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ)
    (I_j : Finset (Fin n)) (β s v : ℝ) : ℝ :=
  cdf (gaussianReal (gaussPartCondMean t x h I_j β s) (gaussCondVar t I_j)) v

@[simp] theorem gaussPartCondCDF_apply {n : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ)
    (I_j : Finset (Fin n)) (β s v : ℝ) :
    gaussPartCondCDF t x h I_j β s v =
      cdf (gaussianReal (gaussPartCondMean t x h I_j β s) (gaussCondVar t I_j)) v := by rfl

/-- Approximating conditional CDF `F_{V_j | S_j}(v | s; β)` within block `I_j`. -/
noncomputable def gaussApproxPartCondCDF {n : ℕ} (t : Fin n → ℝ) (I_j : Finset (Fin n))
    (β s v : ℝ) : ℝ :=
  cdf (gaussianReal (gaussApproxPartCondMean t I_j β s) (gaussCondVar t I_j)) v

@[simp] theorem gaussApproxPartCondCDF_apply {n : ℕ} (t : Fin n → ℝ) (I_j : Finset (Fin n))
    (β s v : ℝ) :
    gaussApproxPartCondCDF t I_j β s v =
      cdf (gaussianReal (gaussApproxPartCondMean t I_j β s) (gaussCondVar t I_j)) v := by rfl

/-- Block treated sum statistic `V_j(y) = ∑ i ∈ I_j, t i * y i`. -/
def gaussBlockStatV {n : ℕ} (t : Fin n → ℝ) (I_j : Finset (Fin n)) (y : Fin n → ℝ) : ℝ :=
  ∑ i ∈ I_j, t i * y i

@[simp] theorem gaussBlockStatV_apply {n : ℕ} (t : Fin n → ℝ) (I_j : Finset (Fin n))
    (y : Fin n → ℝ) : gaussBlockStatV t I_j y = ∑ i ∈ I_j, t i * y i := by rfl

/-- Block total sum statistic `S_j(y) = ∑ i ∈ I_j, y i`. -/
def gaussBlockStatS {n : ℕ} (I_j : Finset (Fin n)) (y : Fin n → ℝ) : ℝ := ∑ i ∈ I_j, y i

@[simp] theorem gaussBlockStatS_apply {n : ℕ} (I_j : Finset (Fin n)) (y : Fin n → ℝ) :
    gaussBlockStatS I_j y = ∑ i ∈ I_j, y i := by rfl

/-- Orthogonalized block residual `W_j(y) = V_j(y) - (n_{j1} / |I_j|) * S_j(y)`. -/
noncomputable def gaussBlockResidualW {n : ℕ} (t : Fin n → ℝ) (I_j : Finset (Fin n))
    (y : Fin n → ℝ) : ℝ :=
  gaussBlockStatV t I_j y - (gaussTreatedSum t I_j / (I_j.card : ℝ)) * gaussBlockStatS I_j y

@[simp] theorem gaussBlockResidualW_apply {n : ℕ} (t : Fin n → ℝ) (I_j : Finset (Fin n))
    (y : Fin n → ℝ) :
    gaussBlockResidualW t I_j y =
      gaussBlockStatV t I_j y -
        (gaussTreatedSum t I_j / (I_j.card : ℝ)) * gaussBlockStatS I_j y := by rfl

/-- Scaled conditional log-likelihood `ℓ_m(β)` under the piecewise-constant approximation. -/
noncomputable def gaussScaledCondLogLik {n m : ℕ} (t : Fin n → ℝ) (block : Fin n → Fin m)
    (β : ℝ) (y : Fin n → ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ j : Fin m, Real.log (gaussApproxPartCondPDF t (partBlock block j) β
    (gaussBlockStatS (partBlock block j) y) (gaussBlockStatV t (partBlock block j) y))

theorem gaussScaledCondLogLik_def {n m : ℕ} (t : Fin n → ℝ) (block : Fin n → Fin m) (β : ℝ) :
    gaussScaledCondLogLik t block β = fun y ↦
      (m : ℝ)⁻¹ * ∑ j : Fin m, Real.log (gaussApproxPartCondPDF t (partBlock block j) β
        (gaussBlockStatS (partBlock block j) y) (gaussBlockStatV t (partBlock block j) y)) := by
  rfl

@[simp] theorem gaussScaledCondLogLik_apply {n m : ℕ} (t : Fin n → ℝ) (block : Fin n → Fin m)
    (β : ℝ) (y : Fin n → ℝ) :
    gaussScaledCondLogLik t block β y =
      (m : ℝ)⁻¹ * ∑ j : Fin m, Real.log (gaussApproxPartCondPDF t (partBlock block j) β
        (gaussBlockStatS (partBlock block j) y) (gaussBlockStatV t (partBlock block j) y)) := by
  rfl

/-- Inaccessible true scaled conditional log-likelihood `ℓ_m^*(β; h)`. -/
noncomputable def gaussTrueScaledCondLogLik {n m : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ)
    (block : Fin n → Fin m) (β : ℝ) (y : Fin n → ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ j : Fin m, Real.log (gaussPartCondPDF t x h (partBlock block j) β
    (gaussBlockStatS (partBlock block j) y) (gaussBlockStatV t (partBlock block j) y))

theorem gaussTrueScaledCondLogLik_def {n m : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ)
    (block : Fin n → Fin m) (β : ℝ) :
    gaussTrueScaledCondLogLik t x h block β = fun y ↦
      (m : ℝ)⁻¹ * ∑ j : Fin m, Real.log (gaussPartCondPDF t x h (partBlock block j) β
        (gaussBlockStatS (partBlock block j) y) (gaussBlockStatV t (partBlock block j) y)) := by
  rfl

@[simp] theorem gaussTrueScaledCondLogLik_apply {n m : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ)
    (block : Fin n → Fin m) (β : ℝ) (y : Fin n → ℝ) :
    gaussTrueScaledCondLogLik t x h block β y =
      (m : ℝ)⁻¹ * ∑ j : Fin m, Real.log (gaussPartCondPDF t x h (partBlock block j) β
        (gaussBlockStatS (partBlock block j) y) (gaussBlockStatV t (partBlock block j) y)) := by
  rfl

/-- Conditional probability integral transform replicate `U_j(β) = F_{V_j | S_j}(V_j | S_j; β)`.
-/
noncomputable def gaussCondPIT {n : ℕ} (t : Fin n → ℝ) (I_j : Finset (Fin n)) (β : ℝ)
    (y : Fin n → ℝ) : ℝ :=
  gaussApproxPartCondCDF t I_j β (gaussBlockStatS I_j y) (gaussBlockStatV t I_j y)

theorem gaussCondPIT_def {n : ℕ} (t : Fin n → ℝ) (I_j : Finset (Fin n)) (β : ℝ) :
    gaussCondPIT t I_j β = fun y ↦
      gaussApproxPartCondCDF t I_j β (gaussBlockStatS I_j y) (gaussBlockStatV t I_j y) := by rfl

@[simp] theorem gaussCondPIT_apply {n : ℕ} (t : Fin n → ℝ) (I_j : Finset (Fin n)) (β : ℝ)
    (y : Fin n → ℝ) :
    gaussCondPIT t I_j β y =
      gaussApproxPartCondCDF t I_j β (gaussBlockStatS I_j y) (gaussBlockStatV t I_j y) := by rfl

/-- True conditional probability integral transform replicate
`U_j^*(β) = F^*_{V_j | S_j}(V_j | S_j; β, h)`. -/
noncomputable def gaussTrueCondPIT {n : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ)
    (I_j : Finset (Fin n)) (β : ℝ) (y : Fin n → ℝ) : ℝ :=
  gaussPartCondCDF t x h I_j β (gaussBlockStatS I_j y) (gaussBlockStatV t I_j y)

theorem gaussTrueCondPIT_def {n : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ) (I_j : Finset (Fin n))
    (β : ℝ) :
    gaussTrueCondPIT t x h I_j β = fun y ↦
      gaussPartCondCDF t x h I_j β (gaussBlockStatS I_j y) (gaussBlockStatV t I_j y) := by rfl

@[simp] theorem gaussTrueCondPIT_apply {n : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ)
    (I_j : Finset (Fin n)) (β : ℝ) (y : Fin n → ℝ) :
    gaussTrueCondPIT t x h I_j β y =
      gaussPartCondCDF t x h I_j β (gaussBlockStatS I_j y) (gaussBlockStatV t I_j y) := by rfl

/-- Aggregated Fisher combination statistic `A_m(β) = -2 ∑ j, log U_j(β)`. -/
noncomputable def gaussFisherStat {n m : ℕ} (t : Fin n → ℝ) (block : Fin n → Fin m) (β : ℝ)
    (y : Fin n → ℝ) : ℝ :=
  fisherStatistic (fun j : Fin m ↦ gaussCondPIT t (partBlock block j) β y)

theorem gaussFisherStat_def {n m : ℕ} (t : Fin n → ℝ) (block : Fin n → Fin m) (β : ℝ) :
    gaussFisherStat t block β = fun y ↦
      fisherStatistic (fun j : Fin m ↦ gaussCondPIT t (partBlock block j) β y) := by rfl

@[simp] theorem gaussFisherStat_apply {n m : ℕ} (t : Fin n → ℝ) (block : Fin n → Fin m) (β : ℝ)
    (y : Fin n → ℝ) :
    gaussFisherStat t block β y =
      fisherStatistic (fun j : Fin m ↦ gaussCondPIT t (partBlock block j) β y) := by rfl

/-- True aggregated Fisher combination statistic `A_m^*(β) = -2 ∑ j, log U_j^*(β)`. -/
noncomputable def gaussTrueFisherStat {n m : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ)
    (block : Fin n → Fin m) (β : ℝ) (y : Fin n → ℝ) : ℝ :=
  fisherStatistic (fun j : Fin m ↦ gaussTrueCondPIT t x h (partBlock block j) β y)

theorem gaussTrueFisherStat_def {n m : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ)
    (block : Fin n → Fin m) (β : ℝ) :
    gaussTrueFisherStat t x h block β = fun y ↦
      fisherStatistic (fun j : Fin m ↦ gaussTrueCondPIT t x h (partBlock block j) β y) := by rfl

@[simp] theorem gaussTrueFisherStat_apply {n m : ℕ} (t x : Fin n → ℝ) (h : ℝ → ℝ)
    (block : Fin n → Fin m) (β : ℝ) (y : Fin n → ℝ) :
    gaussTrueFisherStat t x h block β y =
      fisherStatistic (fun j : Fin m ↦ gaussTrueCondPIT t x h (partBlock block j) β y) := by rfl

/-- Exact algebraic factorization of the product of independent Gaussian densities
`N(μ₁, n₁) × N(μ₀, n₀)` at `(v, s - v)` into marginal `S = N(μ₁ + μ₀, n₀ + n₁)` at `s` and
conditional `V | S = s ~ N((n₁ / n) s + (n₀ μ₁ - n₁ μ₀) / n, n₀ n₁ / n)` at `v`. -/
theorem gaussianPDFReal_prod_sum_factorization {n0 n1 : ℝ≥0} (hn0 : n0 ≠ 0) (hn1 : n1 ≠ 0)
    (v s μ1 μ0 : ℝ) :
    gaussianPDFReal μ1 n1 v * gaussianPDFReal μ0 n0 (s - v) =
      gaussianPDFReal (μ1 + μ0) (n0 + n1) s *
        gaussianPDFReal (((n1 : ℝ) / ((n0 : ℝ) + n1)) * s +
            ((n0 : ℝ) * μ1 - (n1 : ℝ) * μ0) / ((n0 : ℝ) + n1))
          (n0 * n1 / (n0 + n1)) v := by
  have hn0_pos : (0 : ℝ) < n0 := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hn0)
  have hn1_pos : (0 : ℝ) < n1 := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hn1)
  have hn_pos : (0 : ℝ) < (n0 : ℝ) + n1 := add_pos hn0_pos hn1_pos
  simp only [gaussianPDFReal_def, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul]
  have hsqrt : Real.sqrt (2 * Real.pi * n1) * Real.sqrt (2 * Real.pi * n0) =
      Real.sqrt (2 * Real.pi * ((n0 : ℝ) + n1)) *
        Real.sqrt (2 * Real.pi * ((n0 : ℝ) * n1 / ((n0 : ℝ) + n1))) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [hn_pos.ne']
  have hexp : -(v - μ1) ^ 2 / (2 * (n1 : ℝ)) + -((s - v) - μ0) ^ 2 / (2 * (n0 : ℝ)) =
      -(s - (μ1 + μ0)) ^ 2 / (2 * ((n0 : ℝ) + n1)) +
        -(v - (((n1 : ℝ) / ((n0 : ℝ) + n1)) * s +
            ((n0 : ℝ) * μ1 - (n1 : ℝ) * μ0) / ((n0 : ℝ) + n1))) ^ 2 /
          (2 * ((n0 : ℝ) * n1 / ((n0 : ℝ) + n1))) := by
    field_simp [hn0_pos.ne', hn1_pos.ne', hn_pos.ne']; ring
  calc ((Real.sqrt (2 * Real.pi * n1))⁻¹ * Real.exp (-(v - μ1) ^ 2 / (2 * n1))) *
        ((Real.sqrt (2 * Real.pi * n0))⁻¹ * Real.exp (-((s - v) - μ0) ^ 2 / (2 * n0)))
      = (Real.sqrt (2 * Real.pi * n1) * Real.sqrt (2 * Real.pi * n0))⁻¹ *
          Real.exp (-(v - μ1) ^ 2 / (2 * n1) + -((s - v) - μ0) ^ 2 / (2 * n0)) := by
            rw [mul_mul_mul_comm, ← mul_inv, ← Real.exp_add]
    _ = (Real.sqrt (2 * Real.pi * ((n0 : ℝ) + n1)) *
            Real.sqrt (2 * Real.pi * ((n0 : ℝ) * n1 / ((n0 : ℝ) + n1))))⁻¹ *
          Real.exp (-(s - (μ1 + μ0)) ^ 2 / (2 * ((n0 : ℝ) + n1)) +
            -(v - (((n1 : ℝ) / ((n0 : ℝ) + n1)) * s +
                ((n0 : ℝ) * μ1 - (n1 : ℝ) * μ0) / ((n0 : ℝ) + n1))) ^ 2 /
              (2 * ((n0 : ℝ) * n1 / ((n0 : ℝ) + n1)))) := by rw [hsqrt, hexp]
    _ = _ := by rw [mul_inv, Real.exp_add, mul_mul_mul_comm]

end Papers.arxiv_2603_27718
