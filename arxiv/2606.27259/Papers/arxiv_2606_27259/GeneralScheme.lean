module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenqi Jiang, Miranda Holmes-Cerfon, "A
   modified Euler-Maruyama method to simulate a one-dimensional sticky diffusion",
   arXiv:2606.27259v1, https://arxiv.org/abs/2606.27259. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27259.Operators
public import Papers.arxiv_2606_27259.SbmScheme

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.MarkovChain.Filtered.Basic
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# General Sticky Diffusion Modified Euler-Maruyama Scheme

Formalizes Sections 4.1–4.3 and the localization/jump-probability lemmas of Appendix A.2 of
`arXiv:2606.27259v1` in Lean under standard Lean axioms, extending the modified Euler-Maruyama
scheme from sticky Brownian motion to 1D sticky diffusions.

## Main declarations

* `diffusionLambda`, `diffusionM`, `diffusionBoundaryLayer`, `diffusionReflectionLayer`,
  `diffusionExtLayer`, `diffusionStepProb`, `diffusionStep`, `diffusionKernel`,
  `diffusionChainLaw`, `hasLaw_diffusionAlgorithm`, `AssumpLocalCoeffReg`, `AssumpLinearGrowth`.
* `lemma_bound_on_drift_diffusion`, `diffusionExtLayer_bounds`,
  `lemma_bound_on_lambda_diffusion`, `lemma_UB_lambda_diffusion`.

## Source correspondence & errata

* `main.tex`, Section 4.1, Section 4.1.2, Section 4.4.1 &
  Appendix A.2 (Algorithm 2, Assumptions 3–4, Lemmas `lemma:bound_on_drift_diffusion`,
  `lemma:bound_on_lambda_diffusion`, `lemma:UB_lambda_diffusion`).
* Source discrepancies: `main.tex` line 2068 prints `S_1` in the display of
  `lemma:UB_lambda_diffusion`
  while introducing constant `C`; both denote the same uniform constant.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Filter Topology Nat

namespace Papers.arxiv_2606_27259

/-! ### Section 1: Boundary-layer probability, layers, and coefficient assumptions -/

/-- State-dependent boundary-layer jump probability `λ(x)` for Algorithm 2. -/
def diffusionLambda (b σ : ℝ → ℝ) (κ h x : ℝ) : ℝ :=
  (((σ x) ^ 2 - 2 * κ * b x) * x ^ 2 + 2 * κ * (σ x) ^ 2 * x + (σ x) ^ 4 * h) /
    (((κ * σ x) / Real.sqrt (3 * h) + (σ x) ^ 2 - 2 * κ * b x) * x ^ 2 +
      (σ x) ^ 3 * κ * Real.sqrt (3 * h) + (σ x) ^ 4 * h)

theorem diffusionLambda_def (b σ : ℝ → ℝ) (κ h x : ℝ) :
    diffusionLambda b σ κ h x =
      (((σ x) ^ 2 - 2 * κ * b x) * x ^ 2 + 2 * κ * (σ x) ^ 2 * x + (σ x) ^ 4 * h) /
        (((κ * σ x) / Real.sqrt (3 * h) + (σ x) ^ 2 - 2 * κ * b x) * x ^ 2 +
          (σ x) ^ 3 * κ * Real.sqrt (3 * h) + (σ x) ^ 4 * h) := rfl

/-- Auxiliary ratio `M(x) = κ σ(x)^2 / (σ(x)^2 - 2 κ b(x))` in the sticky BC expansion. -/
def diffusionM (b σ : ℝ → ℝ) (κ x : ℝ) : ℝ := κ * σ x ^ 2 / (σ x ^ 2 - 2 * κ * b x)

theorem diffusionM_def (b σ : ℝ → ℝ) (κ x : ℝ) :
    diffusionM b σ κ x = κ * σ x ^ 2 / (σ x ^ 2 - 2 * κ * b x) := rfl

/-- State-dependent boundary layer `Ω_b = {x : 0 ≤ x ∧ x ≤ σ(x) √(3h)}`. -/
def diffusionBoundaryLayer (σ : ℝ → ℝ) (h : ℝ) : Set ℝ :=
  {x : ℝ | 0 ≤ x ∧ x ≤ σ x * Real.sqrt (3 * h)}

@[simp, grind =] theorem mem_diffusionBoundaryLayer {σ : ℝ → ℝ} {h x : ℝ} :
    x ∈ diffusionBoundaryLayer σ h ↔ 0 ≤ x ∧ x ≤ σ x * Real.sqrt (3 * h) := Iff.rfl

/-- Negative-drift reflection strip `Ω_r` inside the extended boundary layer. -/
def diffusionReflectionLayer (b σ : ℝ → ℝ) (h : ℝ) : Set ℝ :=
  {x : ℝ | 0 ≤ x ∧ σ x * Real.sqrt (3 * h) < x ∧ x - σ x * Real.sqrt (3 * h) + b x * h ≤ 0}

@[simp, grind =] theorem mem_diffusionReflectionLayer {b σ : ℝ → ℝ} {h x : ℝ} :
    x ∈ diffusionReflectionLayer b σ h ↔
      0 ≤ x ∧ σ x * Real.sqrt (3 * h) < x ∧ x - σ x * Real.sqrt (3 * h) + b x * h ≤ 0 := Iff.rfl

/-- Extended boundary layer `Ω_{br} = Ω_b ∪ Ω_r`. -/
def diffusionExtLayer (b σ : ℝ → ℝ) (h : ℝ) : Set ℝ :=
  diffusionBoundaryLayer σ h ∪ diffusionReflectionLayer b σ h

@[simp, grind =] theorem mem_diffusionExtLayer {b σ : ℝ → ℝ} {h x : ℝ} :
    x ∈ diffusionExtLayer b σ h ↔
      x ∈ diffusionBoundaryLayer σ h ∨ x ∈ diffusionReflectionLayer b σ h := Iff.rfl

theorem diffusionExtLayer_subset_Ici (b σ : ℝ → ℝ) (h : ℝ) :
    diffusionExtLayer b σ h ⊆ Set.Ici (0 : ℝ) := fun _ hx ↦ hx.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1)

/-- Clamped continuation probability used in `diffusionStep` and `diffusionKernel`. -/
def diffusionStepProb (b σ : ℝ → ℝ) (κ h x : ℝ) : ℝ :=
  min (max (diffusionLambda b σ κ h (max x 0)) 0) 1

theorem diffusionStepProb_def (b σ : ℝ → ℝ) (κ h x : ℝ) :
    diffusionStepProb b σ κ h x = min (max (diffusionLambda b σ κ h (max x 0)) 0) 1 := rfl
theorem diffusionStepProb_nonneg (b σ : ℝ → ℝ) (κ h x : ℝ) :
    0 ≤ diffusionStepProb b σ κ h x := le_min (le_max_right _ _) zero_le_one
theorem diffusionStepProb_le_one (b σ : ℝ → ℝ) (κ h x : ℝ) :
    diffusionStepProb b σ κ h x ≤ 1 := min_le_right _ _
theorem diffusionStepProb_eq_lambda {b σ : ℝ → ℝ} {κ h x : ℝ} (hx0 : 0 ≤ x)
    (hlam : diffusionLambda b σ κ h x ∈ Set.Icc 0 1) :
    diffusionStepProb b σ κ h x = diffusionLambda b σ κ h x := by
  rw [diffusionStepProb_def, max_eq_left hx0, max_eq_left hlam.1, min_eq_left hlam.2]

/-- Local coefficient regularity near `0`: `b, σ ∈ C^2([0, r₀])`, `σ(0) > 0`, `σ ≥ σ_* > 0`. -/
def AssumpLocalCoeffReg (b σ : ℝ → ℝ) : Prop :=
  ∃ r₀ > 0, ContDiffOn ℝ 2 b (Set.Icc 0 r₀) ∧ ContDiffOn ℝ 2 σ (Set.Icc 0 r₀) ∧
    0 < σ 0 ∧ ∃ σstar > 0, ∀ x ∈ Set.Icc 0 r₀, σstar ≤ σ x

theorem assumpLocalCoeffReg_def (b σ : ℝ → ℝ) : AssumpLocalCoeffReg b σ ↔
    ∃ r₀ > 0, ContDiffOn ℝ 2 b (Set.Icc 0 r₀) ∧ ContDiffOn ℝ 2 σ (Set.Icc 0 r₀) ∧
      0 < σ 0 ∧ ∃ σstar > 0, ∀ x ∈ Set.Icc 0 r₀, σstar ≤ σ x := Iff.rfl

@[simp, grind =] theorem assumpLocalCoeffReg_iff (b σ : ℝ → ℝ) : AssumpLocalCoeffReg b σ ↔
    ∃ r₀ > 0, ContDiffOn ℝ 2 b (Set.Icc 0 r₀) ∧ ContDiffOn ℝ 2 σ (Set.Icc 0 r₀) ∧
      0 < σ 0 ∧ ∃ σstar > 0, ∀ x ∈ Set.Icc 0 r₀, σstar ≤ σ x := Iff.rfl

/-- Global linear growth of the drift and diffusion coefficients on `[0, ∞)`. -/
def AssumpLinearGrowth (b σ : ℝ → ℝ) : Prop :=
  ∃ L > 0, ∀ x : ℝ, 0 ≤ x → |b x| + |σ x| ≤ L * (1 + x)

theorem assumpLinearGrowth_def (b σ : ℝ → ℝ) :
    AssumpLinearGrowth b σ ↔ ∃ L > 0, ∀ x : ℝ, 0 ≤ x → |b x| + |σ x| ≤ L * (1 + x) := Iff.rfl

@[simp, grind =] theorem assumpLinearGrowth_iff (b σ : ℝ → ℝ) :
    AssumpLinearGrowth b σ ↔ ∃ L > 0, ∀ x : ℝ, 0 ≤ x → |b x| + |σ x| ≤ L * (1 + x) := Iff.rfl

/-! ### Section 2: Transition step, Markov kernel, path law, and integrals -/

private theorem measurable_map_unifStep (h : ℝ) {psi : ℝ → ℝ → ℝ}
    (hpsi : Measurable (Function.uncurry psi)) : Measurable fun x ↦ (unifStep h).map (psi x) := by
  refine Measure.measurable_measure.2 fun s hs ↦ ?_
  have hm : ∀ x, Measurable (psi x) := fun x ↦ hpsi.comp (measurable_const.prodMk measurable_id)
  simp_rw [Measure.map_apply (hm _) hs, show ∀ x, (unifStep h) (psi x ⁻¹' s) =
      ∫⁻ z, s.indicator 1 (psi x z) ∂unifStep h from fun x ↦ by
    rw [← lintegral_indicator_one (hs.preimage (hm x))]
    exact lintegral_congr fun z ↦ by by_cases hz : psi x z ∈ s <;> simp [hz]]
  exact Measurable.lintegral_prod_right ((measurable_const.indicator hs).comp hpsi)

private theorem ae_map_unifStep {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ} (hf : Measurable f)
    {p : ℝ → Prop} (hp : MeasurableSet {y | p y})
    (hpt : ∀ z ∈ Set.Icc (-Real.sqrt (3 * h)) (Real.sqrt (3 * h)), p (f z)) :
    ∀ᵐ y ∂(unifStep h).map f, p y :=
  (ae_map_iff hf.aemeasurable hp).mpr ((ae_mem_Icc_unifStep hh).mono hpt)

private theorem measurable_diffusionStepProb {b σ : ℝ → ℝ}
    (hb : Measurable b) (hσ : Measurable σ) (κ h : ℝ) : Measurable (diffusionStepProb b σ κ h) := by
  have hm : Measurable fun x : ℝ ↦ max x 0 := measurable_id.max measurable_const
  have hb' := hb.comp hm; have hσ' := hσ.comp hm
  have hnum := ((((hσ'.pow_const 2).sub (hb'.const_mul (2 * κ))).mul (hm.pow_const 2)).add
    (((hσ'.pow_const 2).const_mul (2 * κ)).mul hm)).add ((hσ'.pow_const 4).mul_const h)
  have hden := ((((((hσ'.const_mul κ).div_const (Real.sqrt (3 * h))).add (hσ'.pow_const 2)).sub
    (hb'.const_mul (2 * κ))).mul (hm.pow_const 2)).add (((hσ'.pow_const 3).mul_const κ).mul_const
    (Real.sqrt (3 * h)))).add ((hσ'.pow_const 4).mul_const h)
  exact ((hnum.div hden).max measurable_const).min measurable_const

/-- Single-step update map of Algorithm 2 driven by `(Z_k, U_k)`. -/
def diffusionStep (b σ : ℝ → ℝ) (κ h x : ℝ) (zu : ℝ × ℝ) : ℝ :=
  if σ x * Real.sqrt (3 * h) < x then |x + σ x * zu.1 + b x * h|
  else if zu.2 ≤ diffusionStepProb b σ κ h x then |(|x + σ x * zu.1|) + b x * h| else 0

theorem diffusionStep_def (b σ : ℝ → ℝ) (κ h x : ℝ) (zu : ℝ × ℝ) :
    diffusionStep b σ κ h x zu = if σ x * Real.sqrt (3 * h) < x then |x + σ x * zu.1 + b x * h|
      else if zu.2 ≤ diffusionStepProb b σ κ h x then |(|x + σ x * zu.1|) + b x * h| else 0 := rfl

/-- One-step Markov transition kernel of Algorithm 2 for general sticky diffusions. -/
def diffusionKernel (b σ : ℝ → ℝ) (κ h : ℝ) (hb : Measurable b) (hσ : Measurable σ) :
    ProbabilityTheory.Kernel ℝ ℝ where
  toFun x :=
    if σ x * Real.sqrt (3 * h) < x then (unifStep h).map (fun z ↦ |x + σ x * z + b x * h|)
    else ENNReal.ofReal (diffusionStepProb b σ κ h x) •
        (unifStep h).map (fun z ↦ |(|x + σ x * z|) + b x * h|) +
      ENNReal.ofReal (1 - diffusionStepProb b σ κ h x) • Measure.dirac 0
  measurable' := by
    have hm1 := measurable_map_unifStep h (psi := fun x z ↦ |x + σ x * z + b x * h|)
      (continuous_abs.measurable.comp (((measurable_fst.add
        ((hσ.comp measurable_fst).mul measurable_snd))).add
        ((hb.comp measurable_fst).mul measurable_const)))
    have hm2 := measurable_map_unifStep h (psi := fun x z ↦ |(|x + σ x * z|) + b x * h|)
      (continuous_abs.measurable.comp ((continuous_abs.measurable.comp (measurable_fst.add
        ((hσ.comp measurable_fst).mul measurable_snd))).add
        ((hb.comp measurable_fst).mul measurable_const)))
    have hm_p := measurable_diffusionStepProb hb hσ κ h
    refine Measurable.ite (measurableSet_lt (hσ.mul measurable_const) measurable_id) hm1
      (Measure.measurable_measure.2 fun s hs ↦ ?_)
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((ENNReal.measurable_ofReal.comp hm_p).mul ((Measure.measurable_coe hs).comp hm2)).add
      ((ENNReal.measurable_ofReal.comp (measurable_const.sub hm_p)).mul measurable_const)

theorem diffusionKernel_measurable (b σ : ℝ → ℝ) (κ h : ℝ) (hb : Measurable b) (hσ : Measurable σ) :
    Measurable (diffusionKernel b σ κ h hb hσ) := (diffusionKernel b σ κ h hb hσ).measurable

theorem diffusionKernel_apply (b σ : ℝ → ℝ) (κ h : ℝ) (hb : Measurable b) (hσ : Measurable σ)
    (x : ℝ) : diffusionKernel b σ κ h hb hσ x =
      if σ x * Real.sqrt (3 * h) < x then (unifStep h).map (fun z ↦ |x + σ x * z + b x * h|)
      else ENNReal.ofReal (diffusionStepProb b σ κ h x) •
          (unifStep h).map (fun z ↦ |(|x + σ x * z|) + b x * h|) +
        ENNReal.ofReal (1 - diffusionStepProb b σ κ h x) • Measure.dirac 0 := rfl

theorem diffusionKernel_apply_of_gt {b σ : ℝ → ℝ} {κ h : ℝ}
    {hb : Measurable b} {hσ : Measurable σ} {x : ℝ} (hx : σ x * Real.sqrt (3 * h) < x) :
    diffusionKernel b σ κ h hb hσ x = (unifStep h).map (fun z ↦ |x + σ x * z + b x * h|) := by
  rw [diffusionKernel_apply, ite_eq_left hx]

theorem diffusionKernel_apply_of_le {b σ : ℝ → ℝ} {κ h : ℝ} {hb : Measurable b} {hσ : Measurable σ}
    {x : ℝ} (hx : x ∈ diffusionBoundaryLayer σ h) :
    diffusionKernel b σ κ h hb hσ x =
      ENNReal.ofReal (diffusionStepProb b σ κ h x) •
          (unifStep h).map (fun z ↦ |(|x + σ x * z|) + b x * h|) +
        ENNReal.ofReal (1 - diffusionStepProb b σ κ h x) • Measure.dirac 0 := by
  rw [diffusionKernel_apply, ite_eq_right (not_lt.mpr hx.2)]

theorem diffusionKernel_apply_of_inLayer {b σ : ℝ → ℝ} {κ h : ℝ} {hb : Measurable b}
    {hσ : Measurable σ} {x : ℝ} (hx : x ∈ diffusionBoundaryLayer σ h)
    (hlam : diffusionLambda b σ κ h x ∈ Set.Icc 0 1) :
    diffusionKernel b σ κ h hb hσ x =
      ENNReal.ofReal (diffusionLambda b σ κ h x) •
          (unifStep h).map (fun z ↦ |(|x + σ x * z|) + b x * h|) +
        ENNReal.ofReal (1 - diffusionLambda b σ κ h x) • Measure.dirac 0 := by
  rw [diffusionKernel_apply_of_le hx, diffusionStepProb_eq_lambda hx.1 hlam]

/-- For measurable `b, σ` and `h > 0`, `diffusionKernel` is a Markov kernel unconditionally. -/
theorem isMarkovKernel_diffusionKernel {b σ : ℝ → ℝ} {κ h : ℝ}
    (hb : Measurable b) (hσ : Measurable σ) (hh : 0 < h) :
    IsMarkovKernel (diffusionKernel b σ κ h hb hσ) := by
  have _ := isProbabilityMeasure_unifStep hh; refine ⟨fun x ↦ ⟨?_⟩⟩
  by_cases hx : σ x * Real.sqrt (3 * h) < x
  · rw [diffusionKernel_apply_of_gt hx, Measure.map_apply (by fun_prop) .univ]; simp
  · rw [diffusionKernel_apply, ite_eq_right hx, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, Measure.map_apply (by fun_prop) .univ, Set.preimage_univ, measure_univ,
      measure_univ, mul_one, mul_one, ← ENNReal.ofReal_add (diffusionStepProb_nonneg b σ κ h x)
        (sub_nonneg.mpr (diffusionStepProb_le_one b σ κ h x))]
    simp

private theorem ae_diffusionKernel_of_nonneg {b σ : ℝ → ℝ} {κ h : ℝ} (hh : 0 < h)
    {hb : Measurable b} {hσ : Measurable σ} {x : ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (h0 : (0 : ℝ) ∈ S)
    (hgt_m : ∀ z ∈ Set.Icc (-Real.sqrt (3 * h)) (Real.sqrt (3 * h)), |x + σ x * z + b x * h| ∈ S)
    (hle_m : ∀ z ∈ Set.Icc (-Real.sqrt (3 * h)) (Real.sqrt (3 * h)),
      |(|x + σ x * z|) + b x * h| ∈ S) : ∀ᵐ y ∂diffusionKernel b σ κ h hb hσ x, y ∈ S := by
  by_cases hgt : σ x * Real.sqrt (3 * h) < x
  · rw [diffusionKernel_apply_of_gt hgt]; exact ae_map_unifStep hh (by fun_prop) hS hgt_m
  · rw [diffusionKernel_apply, ite_eq_right hgt, ae_iff,
      show {y : ℝ | y ∉ S} = Sᶜ from rfl, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul,
      show ((unifStep h).map (fun z ↦ |(|x + σ x * z|) + b x * h|)) Sᶜ = 0 from
        ae_iff.mp (ae_map_unifStep hh (by fun_prop) hS hle_m),
      Measure.dirac_apply' _ hS.compl, Set.indicator_of_notMem (not_not.mpr h0)]; simp

/-- For measurable `b, σ` and `h > 0`, `diffusionKernel` is supported on `[0, ∞)` everywhere. -/
theorem diffusionKernel_ae_nonneg {b σ : ℝ → ℝ} {κ h : ℝ}
    (hb : Measurable b) (hσ : Measurable σ) (hh : 0 < h) (x : ℝ) :
    ∀ᵐ y ∂diffusionKernel b σ κ h hb hσ x, 0 ≤ y :=
  ae_diffusionKernel_of_nonneg hh measurableSet_Ici le_rfl
    (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ abs_nonneg _)

/-- `diffusionKernel` is supported on `[0, x + |σ x| * √(3h) + |b x| * h]` for `x ≥ 0`. -/
theorem diffusionKernel_ae_mem_Icc {b σ : ℝ → ℝ} {κ h : ℝ}
    (hb : Measurable b) (hσ : Measurable σ) (hh : 0 < h) {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ y ∂diffusionKernel b σ κ h hb hσ x,
      y ∈ Set.Icc 0 (x + |σ x| * Real.sqrt (3 * h) + |b x| * h) := by
  have hB : ∀ z ∈ Set.Icc (-Real.sqrt (3 * h)) (Real.sqrt (3 * h)),
      |x + σ x * z| + |b x * h| ≤ x + |σ x| * Real.sqrt (3 * h) + |b x| * h := fun z hz ↦
    (add_le_add ((abs_add_le x (σ x * z)).trans_eq (by rw [abs_of_nonneg hx, abs_mul]))
      (le_of_eq (by rw [abs_mul, abs_of_pos hh]))).trans (by gcongr; exact abs_le.mpr hz)
  exact ae_diffusionKernel_of_nonneg hh measurableSet_Icc ⟨le_rfl, by positivity⟩
    (fun z hz ↦ ⟨abs_nonneg _, (abs_add_le _ _).trans (hB z hz)⟩)
    (fun z hz ↦ ⟨abs_nonneg _, (abs_add_le _ _).trans (by rw [abs_abs]; exact hB z hz)⟩)

private theorem aesm_of_continuousOn_Ici {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} (hμ : ∀ᵐ y ∂μ, 0 ≤ y) {f : ℝ → E} (hf : ContinuousOn f (Set.Ici 0)) :
    AEStronglyMeasurable f μ :=
  (hf.comp_continuous (continuous_id.max continuous_const) fun y ↦ le_max_right y 0
    ).aestronglyMeasurable.congr (hμ.mono fun y hy ↦ by simp [max_eq_left hy])

/-- Any function continuous on `[0, ∞)` is integrable under `diffusionKernel b σ κ h hb hσ x`
whenever `0 ≤ x` and `0 < h`. -/
theorem integrable_diffusionKernel_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {b σ : ℝ → ℝ} {κ h : ℝ} (hb : Measurable b) (hσ : Measurable σ) (hh : 0 < h)
    {x : ℝ} (hx : 0 ≤ x) {f : ℝ → E} (hf : ContinuousOn f (Set.Ici 0)) :
    Integrable f (diffusionKernel b σ κ h hb hσ x) := by
  have _ := isMarkovKernel_diffusionKernel (κ := κ) hb hσ hh
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.mono fun y (hy : y ∈ Set.Icc 0 (x + |σ x| * Real.sqrt (3 * h) + |b x| * h)) ↦ hy.1)
  exact Integrable.mono' (integrable_const C)
    (aesm_of_continuousOn_Ici (diffusionKernel_ae_nonneg hb hσ hh x) hf)
    ((diffusionKernel_ae_mem_Icc hb hσ hh hx).mono hC)

/-- One-step integral against `diffusionKernel` outside the boundary layer (`σ(x) √(3h) < x`). -/
theorem integral_diffusionKernel_of_gt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b σ : ℝ → ℝ} {κ h : ℝ} (hb : Measurable b) (hσ : Measurable σ)
    (hh : 0 < h) {x : ℝ} (hx : σ x * Real.sqrt (3 * h) < x)
    {f : ℝ → E} (hf : ContinuousOn f (Set.Ici 0)) :
    ∫ y, f y ∂diffusionKernel b σ κ h hb hσ x = (2 * Real.sqrt (3 * h))⁻¹ •
      ∫ z in (-Real.sqrt (3 * h))..Real.sqrt (3 * h), f |x + σ x * z + b x * h| := by
  rw [diffusionKernel_apply_of_gt hx, integral_map (by fun_prop : Measurable fun z ↦
      |x + σ x * z + b x * h|).aemeasurable (aesm_of_continuousOn_Ici
      (ae_map_unifStep hh (by fun_prop) measurableSet_Ici fun _ _ ↦ abs_nonneg _) hf),
    integral_unifStep hh]

/-- One-step integral against `diffusionKernel` on `diffusionBoundaryLayer σ h`. -/
theorem integral_diffusionKernel_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {b σ : ℝ → ℝ} {κ h : ℝ} (hb : Measurable b) (hσ : Measurable σ)
    (hh : 0 < h) {x : ℝ} (hx : x ∈ diffusionBoundaryLayer σ h)
    {f : ℝ → E} (hf : ContinuousOn f (Set.Ici 0)) :
    ∫ y, f y ∂diffusionKernel b σ κ h hb hσ x =
      diffusionStepProb b σ κ h x • ((2 * Real.sqrt (3 * h))⁻¹ •
          ∫ z in (-Real.sqrt (3 * h))..Real.sqrt (3 * h), f |(|x + σ x * z|) + b x * h|) +
        (1 - diffusionStepProb b σ κ h x) • f 0 := by
  have hm_f : Measurable fun z ↦ |(|x + σ x * z|) + b x * h| := by fun_prop
  have haesm := aesm_of_continuousOn_Ici
    (ae_map_unifStep hh hm_f measurableSet_Ici fun _ _ ↦ abs_nonneg _) hf
  have hint : Integrable f ((unifStep h).map (fun z ↦ |(|x + σ x * z|) + b x * h|)) :=
    (integrable_map_measure haesm hm_f.aemeasurable).mpr (integrable_unifStep_of_continuousOn
      (h := h) _ (hf.comp (by fun_prop : Continuous fun z ↦ |(|x + σ x * z|) + b x * h|
        ).continuousOn fun _ _ ↦ abs_nonneg _))
  rw [diffusionKernel_apply_of_le hx, integral_add_measure (hint.smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    integral_smul_measure, integral_map hm_f.aemeasurable haesm, integral_dirac f 0,
    integral_unifStep hh, ENNReal.toReal_ofReal (diffusionStepProb_nonneg b σ κ h x),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (diffusionStepProb_le_one b σ κ h x))]

/-- One-step integral against `diffusionKernel` when `diffusionLambda ∈ [0, 1]`. -/
theorem integral_diffusionKernel_of_inLayer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {b σ : ℝ → ℝ} {κ h : ℝ} (hb : Measurable b) (hσ : Measurable σ)
    (hh : 0 < h) {x : ℝ} (hx : x ∈ diffusionBoundaryLayer σ h)
    (hlam : diffusionLambda b σ κ h x ∈ Set.Icc 0 1) {f : ℝ → E} (hf : ContinuousOn f (Set.Ici 0)) :
    ∫ y, f y ∂diffusionKernel b σ κ h hb hσ x =
      diffusionLambda b σ κ h x • ((2 * Real.sqrt (3 * h))⁻¹ •
          ∫ z in (-Real.sqrt (3 * h))..Real.sqrt (3 * h), f |(|x + σ x * z|) + b x * h|) +
        (1 - diffusionLambda b σ κ h x) • f 0 := by
  rw [integral_diffusionKernel_of_le hb hσ hh hx hf, diffusionStepProb_eq_lambda hx.1 hlam]

/-- Canonical path law of the Algorithm 2 Markov chain started deterministically at `x₀`. -/
def diffusionChainLaw (b σ : ℝ → ℝ) (κ h x₀ : ℝ)
    (hb : Measurable b) (hσ : Measurable σ) (hh : 0 < h) : Measure (ℕ → ℝ) :=
  @TauCeti.Probability.markovChainLaw ℝ _ (Measure.dirac x₀) (diffusionKernel b σ κ h hb hσ)
    (isMarkovKernel_diffusionKernel hb hσ hh)

theorem diffusionChainLaw_def (b σ : ℝ → ℝ) (κ h x₀ : ℝ)
    (hb : Measurable b) (hσ : Measurable σ) (hh : 0 < h) :
    diffusionChainLaw b σ κ h x₀ hb hσ hh =
      @TauCeti.Probability.markovChainLaw ℝ _ (Measure.dirac x₀) (diffusionKernel b σ κ h hb hσ)
        (isMarkovKernel_diffusionKernel hb hσ hh) := rfl

private theorem measurable_uncurry_diffusionStep {b σ : ℝ → ℝ}
    (hb : Measurable b) (hσ : Measurable σ) (κ h : ℝ) :
    Measurable (Function.uncurry (diffusionStep b σ κ h)) :=
  Measurable.ite (measurableSet_lt ((hσ.comp measurable_fst).mul measurable_const) measurable_fst)
    (continuous_abs.measurable.comp ((measurable_fst.add ((hσ.comp measurable_fst).mul
      measurable_snd.fst)).add ((hb.comp measurable_fst).mul measurable_const)))
    (Measurable.ite (measurableSet_le measurable_snd.snd
      ((measurable_diffusionStepProb hb hσ κ h).comp measurable_fst))
      (continuous_abs.measurable.comp ((continuous_abs.measurable.comp (measurable_fst.add
        ((hσ.comp measurable_fst).mul measurable_snd.fst))).add
        ((hb.comp measurable_fst).mul measurable_const))) measurable_const)

private theorem map_prod_diffusionStep {b σ : ℝ → ℝ}
    (hb : Measurable b) (hσ : Measurable σ) {κ h : ℝ} (hh : 0 < h) (x : ℝ) :
    ((unifStep h).prod (TauCeti.Probability.uniformMeasure 0 1)).map (diffusionStep b σ κ h x) =
      diffusionKernel b σ κ h hb hσ x := by
  classical
  have _ := isProbabilityMeasure_unifStep hh
  have _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  have hs : Measurable (diffusionStep b σ κ h x) :=
    (measurable_uncurry_diffusionStep hb hσ κ h).comp (measurable_const.prodMk measurable_id)
  by_cases hgt : σ x * Real.sqrt (3 * h) < x
  · rw [diffusionKernel_apply_of_gt hgt,
      show diffusionStep b σ κ h x = (fun z ↦ |x + σ x * z + b x * h|) ∘ Prod.fst from
        funext fun ⟨z, u⟩ ↦ by simp only [diffusionStep, hgt, ↓reduceIte, Function.comp_apply],
      ← Measure.map_map (by fun_prop : Measurable fun z ↦ |x + σ x * z + b x * h|) measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul]
  · ext A hA; rw [Measure.map_apply hs hA, diffusionKernel_apply, ite_eq_right hgt, add_apply,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Measure.prod_apply_symm (hs hA)]
    set p := diffusionStepProb b σ κ h x
    have hu_le : TauCeti.Probability.uniformMeasure 0 1 (Set.Iic p) = ENNReal.ofReal p := by
      rw [TauCeti.Probability.uniformMeasure_apply, show Set.Iic p ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 p
        from Set.ext fun u ↦ ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1,
          h2.trans (diffusionStepProb_le_one b σ κ h x)⟩⟩, Real.volume_Ioc]; simp
    have hu_gt : TauCeti.Probability.uniformMeasure 0 1 (Set.Iic p)ᶜ = ENNReal.ofReal (1 - p) := by
      rw [measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ, hu_le,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (diffusionStepProb_nonneg b σ κ h x)]
    have hsplit : (fun u : ℝ ↦ unifStep h ((fun z ↦ (z, u)) ⁻¹' (diffusionStep b σ κ h x ⁻¹' A))) =
        fun u ↦ (Set.Iic p).indicator
          (fun _ ↦ ((unifStep h).map fun z ↦ |(|x + σ x * z|) + b x * h|) A) u +
          (Set.Iic p)ᶜ.indicator (fun _ ↦ Measure.dirac 0 A) u := by
      ext u; by_cases hu : u ≤ p
      · rw [Set.indicator_of_mem (show u ∈ Set.Iic p from hu),
          Set.indicator_of_notMem (show u ∉ (Set.Iic p)ᶜ from fun hc ↦ hc hu), add_zero,
          Measure.map_apply (by fun_prop : Measurable fun z ↦ |(|x + σ x * z|) + b x * h|) hA]
        congr 1; ext z; simp only [Set.mem_preimage, diffusionStep, hgt, ↓reduceIte, p, hu]
      · rw [Set.indicator_of_notMem (show u ∉ Set.Iic p from hu),
          Set.indicator_of_mem (show u ∈ (Set.Iic p)ᶜ from hu), zero_add, Measure.dirac_apply' _ hA,
          show (fun z ↦ (z, u)) ⁻¹' (diffusionStep b σ κ h x ⁻¹' A) =
            if (0 : ℝ) ∈ A then Set.univ else ∅ from Set.ext fun z ↦ by
              simp only [Set.mem_preimage, diffusionStep, hgt, ↓reduceIte, p, hu]
              by_cases h0 : (0 : ℝ) ∈ A <;> simp [h0]]
        by_cases h0 : (0 : ℝ) ∈ A <;> simp [h0]
    rw [hsplit, lintegral_add_left (measurable_const.indicator measurableSet_Iic),
      lintegral_indicator measurableSet_Iic, lintegral_indicator measurableSet_Iic.compl,
      lintegral_const, lintegral_const, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
      hu_le, hu_gt]; ring

/-- Path generated by Algorithm 2 from i.i.d. `(Z_k, U_k)` has law `diffusionChainLaw`. -/
theorem hasLaw_diffusionAlgorithm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {b σ : ℝ → ℝ} (hb : Measurable b) (hσ : Measurable σ) {κ h x₀ : ℝ} (hh : 0 < h)
    {Z U : ℕ → Ω → ℝ} (hZ : ∀ k, Measurable (Z k)) (hU : ∀ k, Measurable (U k))
    (hindep : iIndepFun (fun k ω ↦ (Z k ω, U k ω)) P) (hlaw : ∀ k, HasLaw
      (fun ω ↦ (Z k ω, U k ω)) ((unifStep h).prod (TauCeti.Probability.uniformMeasure 0 1)) P) :
    HasLaw (fun ω ↦ TauCeti.Probability.randomizedChain (fun _ ↦ x₀) (diffusionStep b σ κ h)
      (fun k ↦ (Z k ω, U k ω))) (diffusionChainLaw b σ κ h x₀ hb hσ hh) P := by
  have _ := isMarkovKernel_diffusionKernel (κ := κ) hb hσ hh
  have _ := isProbabilityMeasure_unifStep hh
  have _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  rw [diffusionChainLaw_def]
  refine TauCeti.Probability.hasLaw_randomizedChain measurable_const
    (measurable_uncurry_diffusionStep hb hσ κ h) (fun k ↦ (hZ k).prodMk (hU k)) hindep hlaw
    (Measure.dirac x₀) (diffusionKernel b σ κ h hb hσ) ?_ (map_prod_diffusionStep hb hσ hh)
  rw [Measure.map_const, measure_univ, one_smul]

/-- Started from `x₀ ≥ 0`, the Algorithm 2 chain stays almost surely nonnegative. -/
theorem diffusionChainLaw_ae_nonneg {b σ : ℝ → ℝ} {κ h x₀ : ℝ}
    (hb : Measurable b) (hσ : Measurable σ) (hh : 0 < h) (hx₀ : 0 ≤ x₀) :
    ∀ᵐ ω ∂diffusionChainLaw b σ κ h x₀ hb hσ hh, ∀ k : ℕ, 0 ≤ ω k := by
  have _ := isMarkovKernel_diffusionKernel (κ := κ) hb hσ hh
  rw [ae_all_iff]; intro k; rw [ae_iff, ← Set.compl_ofPred]
  change (diffusionChainLaw b σ κ h x₀ hb hσ hh) ((fun ω : ℕ → ℝ ↦ ω k) ⁻¹' (Set.Ici (0 : ℝ))ᶜ) = 0
  rw [← Measure.map_apply (measurable_pi_apply k) measurableSet_Ici.compl]
  induction k with
  | zero => rw [diffusionChainLaw_def, TauCeti.Probability.markovChainLaw_map_eval_zero,
      Measure.dirac_apply' _ measurableSet_Ici.compl]; simp [hx₀]
  | succ n ih =>
    rw [diffusionChainLaw_def, TauCeti.Probability.markovChainLaw_map_eval_succ,
      Measure.bind_apply measurableSet_Ici.compl (diffusionKernel b σ κ h hb hσ).aemeasurable,
      lintegral_eq_zero_iff
        ((diffusionKernel b σ κ h hb hσ).measurable_coe measurableSet_Ici.compl)]
    refine ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) ih)
    by_contra hmem; exact hx (ae_iff.mp (diffusionKernel_ae_nonneg hb hσ hh x))

/-! ### Section 3: Boundary-layer localization and probability bounds -/

private theorem abs_le_max_of_mem_Icc {x a b : ℝ} (hx : x ∈ Set.Icc a b) :
    |x| ≤ max |a| |b| :=
  abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hx.1],
    by linarith [le_abs_self b, le_max_right |a| |b|, hx.2]⟩

private theorem two_bm_sqrt_le {B_M σ₁ h : ℝ} (_hB : 0 ≤ B_M) (hσ₁ : 0 < σ₁) (hh_pos : 0 < h)
    (hh : h < σ₁ ^ 2 / (12 * B_M ^ 2 + 1)) : 2 * B_M * Real.sqrt (3 * h) ≤ σ₁ := by
  have h12 : 12 * B_M ^ 2 * h ≤ σ₁ ^ 2 := (by nlinarith :
    12 * B_M ^ 2 * h ≤ (12 * B_M ^ 2 + 1) * h).trans
    ((mul_le_mul_of_nonneg_left hh.le (by positivity)).trans_eq (by field_simp))
  exact le_of_pow_le_pow_left₀ two_ne_zero hσ₁.le (by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith only [h12, hh_pos])

private theorem contDiffOn_derivWithin_bound {f : ℝ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 r₀)) :
    ∃ D ≥ 0, ∀ y ∈ Set.Icc 0 r₀, |derivWithin f (Set.Icc 0 r₀) y| ≤ D := by
  have hc : ContinuousOn (derivWithin f (Set.Icc 0 r₀)) (Set.Icc 0 r₀) := by
    rw [← iteratedDerivWithin_one]
    exact hf.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc hr₀)
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨max D 0, le_max_right _ _, fun y hy ↦ (hD y hy).trans (le_max_left _ _)⟩

private theorem mvt_on_Icc {f : ℝ → ℝ} {r₀ x : ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 r₀)) (hx0 : 0 < x) (hxr : x ≤ r₀) :
    ∃ c ∈ Set.Ioo 0 x, f x - f 0 = derivWithin f (Set.Icc 0 r₀) c * x := by
  obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope f _ hx0
    (hf.continuousOn.mono (Set.Icc_subset_Icc_right hxr)) fun y hy ↦
      ((hf.differentiableOn (by norm_num)) y ⟨hy.1.le, hy.2.le.trans hxr⟩).hasDerivWithinAt
        |>.hasDerivAt (Filter.mem_of_superset (Ioo_mem_nhds hy.1 (hy.2.trans_le hxr))
          Set.Ioo_subset_Icc_self)
  exact ⟨c, hc, by rw [sub_zero] at hs; exact ((eq_div_iff hx0.ne').mp hs).symm⟩

/-- Localization of the boundary and reflection layers into `[0, r₀]` with uniform coefficient
bounds `b₁ ≤ b x ≤ b₂` and `0 < σ₁ ≤ σ x ≤ σ₂`, plus the `O(√h)` bound `x ≤ σ(0) √(3h) + K h`. -/
theorem lemma_bound_on_drift_diffusion {b σ : ℝ → ℝ}
    (hreg : AssumpLocalCoeffReg b σ) (hlin : AssumpLinearGrowth b σ) :
    ∃ δ > 0, ∃ r₀ > 0, ∃ K ≥ 0, ∃ b₁ b₂ σ₁ σ₂ : ℝ,
      0 < σ₁ ∧ σ₁ ≤ σ₂ ∧ b₁ ≤ b₂ ∧
      ContDiffOn ℝ 2 b (Set.Icc 0 r₀) ∧ ContDiffOn ℝ 2 σ (Set.Icc 0 r₀) ∧
      (∀ y ∈ Set.Icc 0 r₀, b y ∈ Set.Icc b₁ b₂ ∧ σ y ∈ Set.Icc σ₁ σ₂) ∧
      (∀ {h : ℝ}, h ∈ Set.Ioo 0 δ → ∀ {x : ℝ}, 0 ≤ x →
        (x ≤ σ x * Real.sqrt (3 * h) ∨ x - σ x * Real.sqrt (3 * h) + b x * h ≤ 0) →
        x ∈ Set.Icc 0 r₀ ∧ x ≤ σ 0 * Real.sqrt (3 * h) + K * h) := by
  obtain ⟨r₀, hr₀, hb_cd, hσ_cd, _, σstar, hσstar, hσ_ge⟩ := hreg; obtain ⟨L, hL, hgrowth⟩ := hlin
  obtain ⟨Db, hDb, hb_deriv⟩ := contDiffOn_derivWithin_bound hr₀ hb_cd
  obtain ⟨Dσ, hDσ, hσ_deriv⟩ := contDiffOn_derivWithin_bound hr₀ hσ_cd
  have hne : (Set.Icc (0 : ℝ) r₀).Nonempty := Set.nonempty_Icc.mpr hr₀.le
  obtain ⟨xb₁, _, hb_min⟩ := isCompact_Icc.exists_isMinOn hne hb_cd.continuousOn
  obtain ⟨xb₂, hxb₂, hb_max⟩ := isCompact_Icc.exists_isMaxOn hne hb_cd.continuousOn
  obtain ⟨xσ₁, hxσ₁, hσ_min⟩ := isCompact_Icc.exists_isMinOn hne hσ_cd.continuousOn
  obtain ⟨xσ₂, hxσ₂, hσ_max⟩ := isCompact_Icc.exists_isMaxOn hne hσ_cd.continuousOn
  let M₀ := max (2 * L) (2 * (Dσ + Db)) + 1; have hM₀ : 0 < M₀ := by positivity
  let a := min (1 / (2 * M₀)) (r₀ / (4 * L + 1)); have ha_pos : 0 < a := by positivity
  let K := |b 0| + 6 * σ 0 * Dσ + 2 * σ 0 * Db * a + |b 0|
  refine ⟨min (a ^ 2 / 3) (a / 2), by positivity, r₀, hr₀, K, by positivity, b xb₁, b xb₂, σ xσ₁,
    σ xσ₂, lt_of_lt_of_le hσstar (hσ_ge xσ₁ hxσ₁), hσ_min hxσ₂, hb_min hxb₂, hb_cd, hσ_cd,
    fun y hy ↦ ⟨⟨hb_min hy, hb_max hy⟩, ⟨hσ_min hy, hσ_max hy⟩⟩, fun {h} hh {x} hx0 hcond ↦ ?_⟩
  have hh_pos : 0 < h := hh.1
  have hr_le_a : Real.sqrt (3 * h) ≤ a := (Real.sqrt_le_left ha_pos.le).mpr
    ((mul_le_mul_of_nonneg_left (hh.2.le.trans (min_le_left _ _)) (by norm_num)).trans_eq (by ring))
  have hh_le_a : h ≤ a := hh.2.le.trans ((min_le_right _ _).trans (by linarith))
  have ha_M : a ≤ 1 / (2 * M₀) := min_le_left _ _
  have ha_r : a ≤ r₀ / (4 * L + 1) := min_le_right _ _
  have hsum_M : Real.sqrt (3 * h) + h ≤ 1 / M₀ := by
    have h2m : 2 * (1 / (2 * M₀)) = 1 / M₀ := by field_simp [hM₀.ne']
    linarith
  have hL1 : L * (Real.sqrt (3 * h) + h) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hsum_M hL.le).trans ((mul_le_mul_of_nonneg_right
      (by linarith [le_max_left (2 * L) (2 * (Dσ + Db))] : L ≤ M₀ / 2) (by positivity)).trans_eq
      (by field_simp [hM₀.ne']))
  have hL2 : 2 * L * (Real.sqrt (3 * h) + h) ≤ r₀ :=
    ((by nlinarith : 2 * L * (Real.sqrt (3 * h) + h) ≤ 4 * L * (r₀ / (4 * L + 1))).trans_eq
      (by ring)).trans ((mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr
      (by linarith : 4 * L ≤ 4 * L + 1)) hr₀.le).trans_eq (one_mul r₀))
  have hD1 : Dσ * Real.sqrt (3 * h) + Db * h ≤ 1 / 2 :=
    ((by nlinarith : Dσ * Real.sqrt (3 * h) + Db * h ≤ (Dσ + Db) * (1 / (2 * M₀))).trans
      (mul_le_mul_of_nonneg_right (by linarith [le_max_right (2 * L) (2 * (Dσ + Db))] :
        Dσ + Db ≤ M₀ / 2) (by positivity))).trans (by
      rw [show M₀ / 2 * (1 / (2 * M₀)) = 1 / 4 by field_simp [hM₀.ne']; norm_num]; norm_num)
  have hsqrt_nn : 0 ≤ Real.sqrt (3 * h) := Real.sqrt_nonneg _
  have hx_growth : x ≤ L * (1 + x) * (Real.sqrt (3 * h) + h) := by
    have hg := hgrowth x hx0; have hsn : 0 ≤ Real.sqrt (3 * h) + h := add_nonneg hsqrt_nn hh_pos.le
    rcases hcond with h1 | h2
    · exact h1.trans (((mul_le_mul_of_nonneg_right (le_abs_self (σ x)) hsqrt_nn).trans
        ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) hsqrt_nn).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hh_pos.le)
            (by positivity)))).trans (mul_le_mul_of_nonneg_right hg hsn))
    · have hx1 : x ≤ |σ x| * Real.sqrt (3 * h) + |b x| * h := by
        nlinarith [h2, le_abs_self (σ x), neg_le_abs (b x), hsqrt_nn, hh_pos.le]
      have hx2 : |σ x| * Real.sqrt (3 * h) + |b x| * h ≤
          (|b x| + |σ x|) * (Real.sqrt (3 * h) + h) := by
        nlinarith [abs_nonneg (b x), abs_nonneg (σ x), hsqrt_nn, hh_pos.le]
      exact (hx1.trans hx2).trans (mul_le_mul_of_nonneg_right hg hsn)
  have hxr₀ : x ≤ r₀ := (by nlinarith : x ≤ 2 * L * (Real.sqrt (3 * h) + h)).trans hL2
  refine ⟨⟨hx0, hxr₀⟩, ?_⟩; rcases eq_or_lt_of_le hx0 with rfl | hx_pos; · positivity
  obtain ⟨z_x, hz_x, hσ_eq⟩ := mvt_on_Icc hσ_cd hx_pos hxr₀
  obtain ⟨y_x, hy_x, hb_eq⟩ := mvt_on_Icc hb_cd hx_pos hxr₀
  have hσ_val : σ x = σ 0 + derivWithin σ (Set.Icc 0 r₀) z_x * x := by linarith
  have hb_val : b x = b 0 + derivWithin b (Set.Icc 0 r₀) y_x * x := by linarith
  have h1m_σ := mul_le_mul_of_nonneg_right
    (abs_le.mp (hσ_deriv z_x ⟨hz_x.1.le, hz_x.2.le.trans hxr₀⟩)).2 hsqrt_nn
  have h1m_b := mul_le_mul_of_nonneg_right
    (abs_le.mp (hb_deriv y_x ⟨hy_x.1.le, hy_x.2.le.trans hxr₀⟩)).1 hh_pos.le
  have hsq : Real.sqrt (3 * h) ^ 2 = 3 * h := Real.sq_sqrt (by positivity)
  rcases hcond with h1 | h2
  · have hx2 : x ≤ 2 * (σ 0 * Real.sqrt (3 * h)) := by
      have hA : x * (1 - derivWithin σ (Set.Icc 0 r₀) z_x * Real.sqrt (3 * h)) ≤
          σ 0 * Real.sqrt (3 * h) := by
        rw [show x * (1 - derivWithin σ (Set.Icc 0 r₀) z_x * Real.sqrt (3 * h)) =
          x - σ x * Real.sqrt (3 * h) + σ 0 * Real.sqrt (3 * h) from by rw [hσ_val]; ring]
        linarith only [h1]
      nlinarith only [hx_pos, hA, h1m_σ, hD1, mul_nonneg hDb hh_pos.le]
    have hrem : x * derivWithin σ (Set.Icc 0 r₀) z_x * Real.sqrt (3 * h) ≤ 6 * σ 0 * Dσ * h := by
      have h1' : x * derivWithin σ (Set.Icc 0 r₀) z_x * Real.sqrt (3 * h) ≤
          2 * (σ 0 * Real.sqrt (3 * h)) * (Dσ * Real.sqrt (3 * h)) :=
        ((mul_le_mul_of_nonneg_left h1m_σ hx_pos.le).trans_eq' (by ring)).trans
          (mul_le_mul_of_nonneg_right hx2 (mul_nonneg hDσ hsqrt_nn))
      calc x * derivWithin σ (Set.Icc 0 r₀) z_x * Real.sqrt (3 * h)
          ≤ 2 * σ 0 * Dσ * Real.sqrt (3 * h) ^ 2 := by linarith only [h1']
        _ = 6 * σ 0 * Dσ * h := by rw [hsq]; ring
    have hK_ge : 6 * σ 0 * Dσ ≤ K := by
      dsimp only [K]
      linarith [abs_nonneg (b 0), mul_nonneg (by positivity : 0 ≤ 2 * σ 0 * Db) ha_pos.le]
    nlinarith [mul_le_mul_of_nonneg_right hK_ge hh_pos.le]
  · have h_step : x * (1 - derivWithin σ (Set.Icc 0 r₀) z_x * Real.sqrt (3 * h) +
        derivWithin b (Set.Icc 0 r₀) y_x * h) ≤ σ 0 * Real.sqrt (3 * h) - b 0 * h := by
      rw [show x * (1 - derivWithin σ (Set.Icc 0 r₀) z_x * Real.sqrt (3 * h) +
          derivWithin b (Set.Icc 0 r₀) y_x * h) = x - σ x * Real.sqrt (3 * h) + b x * h +
          σ 0 * Real.sqrt (3 * h) - b 0 * h from by rw [hσ_val, hb_val]; ring]
      linarith only [h2]
    have hb0_neg : -b 0 * h ≤ |b 0| * h := mul_le_mul_of_nonneg_right (neg_le_abs (b 0)) hh_pos.le
    have hx_le2 : x ≤ 2 * (σ 0 * Real.sqrt (3 * h) + |b 0| * h) := by
      nlinarith only [hx_pos, h_step, h1m_σ, h1m_b, hD1, hb0_neg]
    have hprod : x * (derivWithin σ (Set.Icc 0 r₀) z_x * Real.sqrt (3 * h) -
        derivWithin b (Set.Icc 0 r₀) y_x * h) ≤ (6 * σ 0 * Dσ + 2 * σ 0 * Db * a + |b 0|) * h :=
      ((mul_le_mul_of_nonneg_left (by nlinarith only [h1m_σ, h1m_b] :
        derivWithin σ (Set.Icc 0 r₀) z_x * Real.sqrt (3 * h) -
          derivWithin b (Set.Icc 0 r₀) y_x * h ≤ Dσ * Real.sqrt (3 * h) + Db * h) hx_pos.le).trans
        (mul_le_mul_of_nonneg_right hx_le2 (by positivity))).trans (by
          rw [show 2 * (σ 0 * Real.sqrt (3 * h) + |b 0| * h) * (Dσ * Real.sqrt (3 * h) + Db * h) =
            2 * σ 0 * Dσ * Real.sqrt (3 * h) ^ 2 + (2 * σ 0 * Db) * Real.sqrt (3 * h) * h +
              2 * |b 0| * h * (Dσ * Real.sqrt (3 * h) + Db * h) by ring, hsq]
          exact (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hr_le_a (by positivity)) hh_pos.le))
            (mul_le_mul_of_nonneg_left hD1 (by positivity))).trans_eq (by ring))
    dsimp only [K]; linarith only [h_step, hprod, hb0_neg, hσ_val, hb_val]

/-- Corollary of `lemma_bound_on_drift_diffusion` for `diffusionExtLayer b σ h = Ω_b ∪ Ω_r`. -/
theorem diffusionExtLayer_bounds {b σ : ℝ → ℝ}
    (hreg : AssumpLocalCoeffReg b σ) (hlin : AssumpLinearGrowth b σ) :
    ∃ δ > 0, ∃ r₀ > 0, ∃ b₁ b₂ σ₁ σ₂ : ℝ,
      0 < σ₁ ∧ σ₁ ≤ σ₂ ∧ b₁ ≤ b₂ ∧
      ContDiffOn ℝ 2 b (Set.Icc 0 r₀) ∧ ContDiffOn ℝ 2 σ (Set.Icc 0 r₀) ∧
      (∀ y ∈ Set.Icc 0 r₀, b y ∈ Set.Icc b₁ b₂ ∧ σ y ∈ Set.Icc σ₁ σ₂) ∧
      (∀ {h : ℝ}, h ∈ Set.Ioo 0 δ → ∀ {x : ℝ}, x ∈ diffusionExtLayer b σ h →
        x ∈ Set.Icc 0 r₀ ∧ b x ∈ Set.Icc b₁ b₂ ∧ σ x ∈ Set.Icc σ₁ σ₂) ∧
      (∀ {h : ℝ}, h ∈ Set.Ioo 0 δ → ∀ {x : ℝ}, x ∈ diffusionBoundaryLayer σ h →
        x ≤ σ₂ * Real.sqrt (3 * h)) := by
  obtain ⟨δ, hδ, r₀, hr₀, _, _, b₁, b₂, σ₁, σ₂, hσ₁, hσ₁₂, hb₁₂, hbcd, hσcd, hbox, hloc⟩ :=
    lemma_bound_on_drift_diffusion hreg hlin
  have hl : ∀ {h : ℝ}, h ∈ Set.Ioo 0 δ → ∀ {x : ℝ}, x ∈ diffusionExtLayer b σ h →
      x ∈ Set.Icc 0 r₀ := fun hh _ hx ↦ hx.elim (fun h1 ↦ (hloc hh h1.1 (Or.inl h1.2)).1)
    (fun h2 ↦ (hloc hh h2.1 (Or.inr h2.2.2)).1)
  refine ⟨δ, hδ, r₀, hr₀, b₁, b₂, σ₁, σ₂, hσ₁, hσ₁₂, hb₁₂, hbcd, hσcd, hbox,
    fun {h} hh {x} hx ↦ ⟨hl hh hx, hbox x (hl hh hx)⟩,
    fun {h} hh {x} hx ↦ hx.2.trans (mul_le_mul_of_nonneg_right (hbox x (hl hh (Or.inl hx))).2.2
      (Real.sqrt_nonneg _))⟩

private theorem one_sub_diffusionLambda (b σ : ℝ → ℝ) {κ h x : ℝ} (hh : 0 < h) :
    1 - diffusionLambda b σ κ h x =
      (((κ * σ x) / Real.sqrt (3 * h)) * (x - σ x * Real.sqrt (3 * h)) ^ 2) /
        (((κ * σ x) / Real.sqrt (3 * h) + (σ x) ^ 2 - 2 * κ * b x) * x ^ 2 +
          (σ x) ^ 3 * κ * Real.sqrt (3 * h) + (σ x) ^ 4 * h) ∨
    (((κ * σ x) / Real.sqrt (3 * h) + (σ x) ^ 2 - 2 * κ * b x) * x ^ 2 +
      (σ x) ^ 3 * κ * Real.sqrt (3 * h) + (σ x) ^ 4 * h) = 0 := by
  by_cases hden : ((κ * σ x) / Real.sqrt (3 * h) + (σ x) ^ 2 - 2 * κ * b x) * x ^ 2 +
      (σ x) ^ 3 * κ * Real.sqrt (3 * h) + (σ x) ^ 4 * h = 0
  · exact Or.inr hden
  · left; rw [diffusionLambda_def, one_sub_div hden]; congr 1
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 3 * h)).ne']
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 3 * h)]

/-- Lower bound on the denominator of `diffusionLambda b σ κ h x` in the boundary layer. -/
theorem diffusionLambda_den_ge {b σ : ℝ → ℝ} {κ B_M σ₁ σ₂ h x : ℝ}
    (hκ : 0 < κ) (hσ₁ : 0 < σ₁) (hh : 0 < h)
    (hbx : |b x| ≤ B_M) (hσx : σ x ∈ Set.Icc σ₁ σ₂) (h2BM : 2 * B_M * Real.sqrt (3 * h) ≤ σ₁) :
    σ₁ ^ 3 * κ * Real.sqrt (3 * h) ≤
      ((κ * σ x) / Real.sqrt (3 * h) + (σ x) ^ 2 - 2 * κ * b x) * x ^ 2 +
        (σ x) ^ 3 * κ * Real.sqrt (3 * h) + (σ x) ^ 4 * h := by
  have hr : 0 < Real.sqrt (3 * h) := Real.sqrt_pos.mpr (by positivity)
  have h2 : 2 * κ * b x ≤ κ * σ x / Real.sqrt (3 * h) := by
    rw [le_div_iff₀ hr]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_le.mp hbx).2
      (by positivity : 0 ≤ 2 * κ)) hr.le).trans ((by nlinarith only [hκ.le, h2BM] :
        2 * κ * B_M * Real.sqrt (3 * h) ≤ κ * σ₁).trans (by gcongr; exact hσx.1))
  have t1 := mul_nonneg (by nlinarith only [h2, sq_nonneg (σ x)] :
    0 ≤ (κ * σ x) / Real.sqrt (3 * h) + (σ x) ^ 2 - 2 * κ * b x) (sq_nonneg x)
  have t2 : σ₁ ^ 3 * κ * Real.sqrt (3 * h) ≤ (σ x) ^ 3 * κ * Real.sqrt (3 * h) := by
    gcongr; exact hσx.1
  linarith only [t1, t2, show 0 ≤ (σ x) ^ 4 * h by positivity]

/-- For `κ > 0`, `diffusionLambda b σ κ h x ∈ [0, 1]` on `diffusionBoundaryLayer σ h`. -/
theorem lemma_bound_on_lambda_diffusion {b σ : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hreg : AssumpLocalCoeffReg b σ) (hlin : AssumpLinearGrowth b σ) :
    ∃ δ > 0, ∀ {h : ℝ}, h ∈ Set.Ioo 0 δ → ∀ {x : ℝ}, x ∈ diffusionBoundaryLayer σ h →
      diffusionLambda b σ κ h x ∈ Set.Icc 0 1 := by
  obtain ⟨δ₀, _, _, _, b₁, b₂, σ₁, σ₂, hσ₁, hσ₁₂, _, _, _, _, hExt, hBnd⟩ :=
    diffusionExtLayer_bounds hreg hlin
  have hσ₂ : 0 < σ₂ := hσ₁.trans_le hσ₁₂; let B_M := max |b₁| |b₂|
  have hB_M : 0 ≤ B_M := le_max_iff.mpr (Or.inl (abs_nonneg _))
  have hden_c : 0 < 2 * B_M * σ₂ + 1 := by positivity
  refine ⟨min δ₀ (σ₁ ^ 4 / (3 * ((2 * B_M * σ₂ + 1) ^ 2))), by positivity, fun {h} hh {x} hx ↦ ?_⟩
  have hh_pos : 0 < h := hh.1
  have hh0 : h ∈ Set.Ioo 0 δ₀ := ⟨hh_pos, hh.2.trans_le (min_le_left _ _)⟩
  obtain ⟨_, hbx, hσx⟩ := hExt hh0 (Or.inl hx); have hbx_abs := abs_le_max_of_mem_Icc hbx
  have hsqrt_pos : 0 < Real.sqrt (3 * h) := Real.sqrt_pos.mpr (by positivity)
  have h_small : (2 * B_M * σ₂ + 1) * Real.sqrt (3 * h) < σ₁ ^ 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hlt3 : 3 * h < 3 * (σ₁ ^ 4 / (3 * (2 * B_M * σ₂ + 1) ^ 2)) :=
      mul_lt_mul_of_pos_left (hh.2.trans_le (min_le_right _ _)) (by norm_num)
    calc (2 * B_M * σ₂ + 1) ^ 2 * (3 * h)
        < (2 * B_M * σ₂ + 1) ^ 2 * (3 * (σ₁ ^ 4 / (3 * (2 * B_M * σ₂ + 1) ^ 2))) :=
          mul_lt_mul_of_pos_left hlt3 (sq_pos_of_pos hden_c)
      _ = (σ₁ ^ 2) ^ 2 := by field_simp [hden_c.ne']
  have h2BM : 2 * B_M * Real.sqrt (3 * h) ≤ σ₁ := by
    have hle : (2 * B_M * σ₂) * Real.sqrt (3 * h) < σ₁ ^ 2 := by nlinarith [hsqrt_pos]
    nlinarith [mul_le_mul_of_nonneg_left hσ₁₂ (by positivity : 0 ≤ 2 * B_M * Real.sqrt (3 * h))]
  have hσ_pos : 0 < σ x := hσ₁.trans_le hσx.1
  have hden_pos : 0 < ((κ * σ x) / Real.sqrt (3 * h) + (σ x) ^ 2 - 2 * κ * b x) * x ^ 2 +
      (σ x) ^ 3 * κ * Real.sqrt (3 * h) + (σ x) ^ 4 * h :=
    lt_of_lt_of_le (by positivity) (diffusionLambda_den_ge hκ hσ₁ hh_pos hbx_abs hσx h2BM)
  have hnum_pos : 0 < ((σ x) ^ 2 - 2 * κ * b x) * x ^ 2 + 2 * κ * (σ x) ^ 2 * x +
      (σ x) ^ 4 * h := by
    by_cases hb_le : 2 * κ * b x ≤ (σ x) ^ 2
    · nlinarith [mul_nonneg (sub_nonneg.mpr hb_le) (sq_nonneg x),
        mul_nonneg (by positivity : 0 ≤ 2 * κ * (σ x) ^ 2) hx.1,
        show 0 < (σ x) ^ 4 * h by positivity]
    · have h1 : (2 * κ * b x - (σ x) ^ 2) * x ≤ 2 * κ * B_M * (σ₂ * Real.sqrt (3 * h)) :=
        mul_le_mul (by nlinarith [(abs_le.mp hbx_abs).2, sq_nonneg (σ x), hκ.le])
          (hBnd hh0 hx) hx.1 (by positivity)
      have h3 : κ * σ₁ ^ 2 ≤ κ * (σ x) ^ 2 := by gcongr; exact hσx.1
      have h_lin : (2 * κ * b x - (σ x) ^ 2) * x ≤ κ * (σ x) ^ 2 := by
        nlinarith [h_small, hsqrt_pos, hκ.le]
      rw [show ((σ x) ^ 2 - 2 * κ * b x) * x ^ 2 + 2 * κ * (σ x) ^ 2 * x + (σ x) ^ 4 * h =
        (σ x) ^ 4 * h + x * (2 * κ * (σ x) ^ 2 - (2 * κ * b x - (σ x) ^ 2) * x) by ring]
      nlinarith [hx.1, sq_pos_of_pos hσ_pos, show 0 < (σ x) ^ 4 * h by positivity]
  refine ⟨div_nonneg hnum_pos.le hden_pos.le, ?_⟩
  rcases one_sub_diffusionLambda b σ (κ := κ) (h := h) (x := x) hh_pos with h1 | h0
  · linarith [show 0 ≤ 1 - diffusionLambda b σ κ h x from
      h1 ▸ div_nonneg (mul_nonneg (div_nonneg (mul_nonneg hκ.le hσ_pos.le) hsqrt_pos.le)
        (sq_nonneg _)) hden_pos.le]
  · exact absurd h0 hden_pos.ne'

/-- Upper bound `0 ≤ λ(x) ≤ S₁ * (x / √h + √h)` on `diffusionBoundaryLayer σ h`. -/
theorem lemma_UB_lambda_diffusion {b σ : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hreg : AssumpLocalCoeffReg b σ) (hlin : AssumpLinearGrowth b σ) :
    ∃ S₁ > 0, ∃ δ > 0, ∀ {h : ℝ}, h ∈ Set.Ioo 0 δ → ∀ {x : ℝ}, x ∈ diffusionBoundaryLayer σ h →
      0 ≤ diffusionLambda b σ κ h x ∧
        diffusionLambda b σ κ h x ≤ S₁ * (x / Real.sqrt h + Real.sqrt h) := by
  obtain ⟨δ₀, _, _, _, b₁, b₂, σ₁, σ₂, hσ₁, hσ₁₂, _, _, _, _, hExt, hBnd⟩ :=
    diffusionExtLayer_bounds hreg hlin
  obtain ⟨δ₁, _, hlam_unit⟩ := lemma_bound_on_lambda_diffusion hκ hreg hlin
  let B_M := max |b₁| |b₂|; have hB_M_nn : 0 ≤ B_M := le_max_iff.mpr (Or.inl (abs_nonneg _))
  have hσ₂_pos : 0 < σ₂ := hσ₁.trans_le hσ₁₂
  let A₁ := 2 * σ₂ ^ 2 / (Real.sqrt 3 * σ₁ ^ 3)
  let A₂ := (4 * σ₂ ^ 4 + 6 * κ * B_M * σ₂ ^ 2) / (Real.sqrt 3 * σ₁ ^ 3 * κ)
  refine ⟨max A₁ A₂, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    min (min δ₀ δ₁) (σ₁ ^ 2 / (12 * B_M ^ 2 + 1)), by positivity, fun {h} hh {x} hx ↦ ?_⟩
  have hh_pos : 0 < h := hh.1
  have hh0 : h ∈ Set.Ioo 0 δ₀ := ⟨hh_pos, hh.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hh1 : h ∈ Set.Ioo 0 δ₁ :=
    ⟨hh_pos, hh.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  refine ⟨(hlam_unit hh1 hx).1, ?_⟩
  obtain ⟨_, hbx, hσx⟩ := hExt hh0 (Or.inl hx); have hbx_abs := abs_le_max_of_mem_Icc hbx
  have hden_ge := diffusionLambda_den_ge hκ hσ₁ hh_pos hbx_abs hσx
    (two_bm_sqrt_le hB_M_nn hσ₁ hh_pos (hh.2.trans_le (min_le_right _ _)))
  have hx2 : x ^ 2 ≤ 3 * σ₂ ^ 2 * h := (pow_le_pow_left₀ hx.1 (hBnd hh0 hx) 2).trans_eq
    (by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring)
  have hnum_le : ((σ x) ^ 2 - 2 * κ * b x) * x ^ 2 + 2 * κ * (σ x) ^ 2 * x + (σ x) ^ 4 * h ≤
      2 * κ * σ₂ ^ 2 * x + (4 * σ₂ ^ 4 + 6 * κ * B_M * σ₂ ^ 2) * h := by
    have hσsq : (σ x) ^ 2 ≤ σ₂ ^ 2 := pow_le_pow_left₀ (hσ₁.le.trans hσx.1) hσx.2 2
    have h1 := mul_le_mul (by nlinarith [neg_le_abs (b x), (abs_le.mp hbx_abs).1, hκ.le, hσsq] :
      (σ x) ^ 2 - 2 * κ * b x ≤ σ₂ ^ 2 + 2 * κ * B_M) hx2 (sq_nonneg x) (by positivity)
    have h2 : 2 * κ * (σ x) ^ 2 * x ≤ 2 * κ * σ₂ ^ 2 * x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσsq (by positivity)) hx.1
    have h3 : (σ x) ^ 4 * h ≤ σ₂ ^ 4 * h :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hσ₁.le.trans hσx.1) hσx.2 4) hh_pos.le
    linarith only [h1, h2, h3]
  have hden_pos : 0 < σ₁ ^ 3 * κ * Real.sqrt (3 * h) := by positivity
  have hsqrt_h : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh_pos
  have hdiv : diffusionLambda b σ κ h x ≤ A₁ * (x / Real.sqrt h) + A₂ * Real.sqrt h := by
    rw [diffusionLambda_def]
    refine ((div_le_div_of_nonneg_right hnum_le (hden_pos.le.trans hden_ge)).trans
      (div_le_div_of_nonneg_left (add_nonneg (mul_nonneg (by positivity) hx.1)
        (mul_nonneg (by positivity) hh_pos.le)) hden_pos hden_ge)).trans_eq (by
      dsimp only [A₁, A₂]; rw [Real.sqrt_mul (by norm_num)]
      field_simp [hκ.ne', hσ₁.ne', hsqrt_h.ne', (Real.sqrt_pos.mpr (by positivity : (0:ℝ)<3)).ne']
      rw [Real.sq_sqrt hh_pos.le])
  nlinarith [hdiv, mul_le_mul_of_nonneg_right (le_max_left A₁ A₂) (div_nonneg hx.1 hsqrt_h.le),
    mul_le_mul_of_nonneg_right (le_max_right A₁ A₂) hsqrt_h.le]

/-! ### Section 4: Chain compact support, one-step conditional expectation, and backward PDE -/

/-- Under linear growth of `(b, σ)`, each coordinate `ω k` under `diffusionChainLaw` is almost
surely supported in a deterministic compact interval `[0, B]`. -/
theorem diffusionChainLaw_exists_ae_mem_Icc {b σ : ℝ → ℝ} {κ h x₀ : ℝ}
    (hb : Measurable b) (hσ : Measurable σ) (hlin : AssumpLinearGrowth b σ)
    (hh : 0 < h) (hx₀ : 0 ≤ x₀) (k : ℕ) :
    ∃ B ≥ 0, ∀ᵐ ω ∂diffusionChainLaw b σ κ h x₀ hb hσ hh, ω k ∈ Set.Icc 0 B := by
  have _ := isMarkovKernel_diffusionKernel (κ := κ) hb hσ hh
  obtain ⟨L, hL, hgrowth⟩ := hlin
  induction k with
  | zero =>
    refine ⟨x₀, hx₀, ?_⟩
    rw [ae_iff, show {ω : ℕ → ℝ | ω 0 ∉ Set.Icc 0 x₀} =
        (fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' (Set.Icc 0 x₀)ᶜ from rfl,
      ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Icc.compl,
      diffusionChainLaw_def, TauCeti.Probability.markovChainLaw_map_eval_zero,
      Measure.dirac_apply' _ measurableSet_Icc.compl]
    simp [hx₀]
  | succ n ih =>
    obtain ⟨B, hB, ihB⟩ := ih
    let B' : ℝ := B + L * (1 + B) * (Real.sqrt (3 * h) + h)
    refine ⟨B', by positivity, ?_⟩
    rw [ae_iff, show {ω : ℕ → ℝ | ω (n + 1) ∉ Set.Icc 0 B'} =
        (fun ω : ℕ → ℝ ↦ ω (n + 1)) ⁻¹' (Set.Icc 0 B')ᶜ from rfl,
      ← Measure.map_apply (measurable_pi_apply (n + 1)) measurableSet_Icc.compl,
      diffusionChainLaw_def, TauCeti.Probability.markovChainLaw_map_eval_succ,
      Measure.bind_apply measurableSet_Icc.compl (diffusionKernel b σ κ h hb hσ).aemeasurable,
      lintegral_eq_zero_iff
        ((diffusionKernel b σ κ h hb hσ).measurable_coe measurableSet_Icc.compl)]
    have ih_map : ∀ᵐ x ∂Measure.map (fun ω : ℕ → ℝ ↦ ω n)
        (TauCeti.Probability.markovChainLaw (Measure.dirac x₀)
          (diffusionKernel b σ κ h hb hσ)), x ∈ Set.Icc 0 B :=
      (ae_map_iff (measurable_pi_apply n).aemeasurable measurableSet_Icc).mpr ihB
    refine ih_map.mono fun x hx ↦ ae_iff.mp ((diffusionKernel_ae_mem_Icc hb hσ hh hx.1).mono
      fun y hy ↦ ⟨hy.1, hy.2.trans ?_⟩)
    have hsn : 0 ≤ Real.sqrt (3 * h) + h := add_nonneg (Real.sqrt_nonneg _) hh.le
    have h1 : |σ x| * Real.sqrt (3 * h) + |b x| * h ≤
        (|b x| + |σ x|) * (Real.sqrt (3 * h) + h) := by
      nlinarith [abs_nonneg (b x), abs_nonneg (σ x), Real.sqrt_nonneg (3 * h), hh.le]
    have h2 : (|b x| + |σ x|) * (Real.sqrt (3 * h) + h) ≤
        L * (1 + B) * (Real.sqrt (3 * h) + h) :=
      mul_le_mul_of_nonneg_right ((hgrowth x hx.1).trans
        (mul_le_mul_of_nonneg_left (by linarith [hx.2] : 1 + x ≤ 1 + B) hL.le)) hsn
    dsimp only [B']; linarith [hx.2, h1, h2]

/-- Under linear growth of `(b, σ)`, any function `g` continuous on `[0, ∞)` is integrable at
step `k` under `diffusionChainLaw`. -/
theorem integrable_diffusionChainLaw_of_continuousOn {b σ : ℝ → ℝ} {κ h x₀ : ℝ}
    (hb : Measurable b) (hσ : Measurable σ) (hlin : AssumpLinearGrowth b σ)
    (hh : 0 < h) (hx₀ : 0 ≤ x₀) (k : ℕ) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0)) :
    Integrable (fun ω ↦ g (ω k)) (diffusionChainLaw b σ κ h x₀ hb hσ hh) := by
  have _ := isMarkovKernel_diffusionKernel (κ := κ) hb hσ hh
  let P := diffusionChainLaw b σ κ h x₀ hb hσ hh
  have _ : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (@TauCeti.Probability.markovChainLaw _ _ _ _ _); infer_instance
  obtain ⟨B, _, hB_ae⟩ := diffusionChainLaw_exists_ae_mem_Icc (κ := κ) hb hσ hlin hh hx₀ k
  let gk : ℝ → ℝ := (Set.Icc 0 B).indicator fun z ↦ g (max z 0)
  have hcont : Continuous fun z : ℝ ↦ g (max z 0) :=
    hg.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _
  obtain ⟨Cb, hCb⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.mono fun z (hz : z ∈ Set.Icc 0 B) ↦ hz.1)
  have hg_int : Integrable (fun ω : ℕ → ℝ ↦ gk (ω k)) P :=
    Integrable.mono' (integrable_const (max Cb 0))
      ((hcont.measurable.indicator measurableSet_Icc).comp
        (measurable_pi_apply k)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by
        dsimp only [gk]
        by_cases hz : ω k ∈ Set.Icc 0 B
        · simp only [Set.indicator_of_mem hz, max_eq_left hz.1]
          exact (hCb (ω k) hz).trans (le_max_left _ _)
        · simp [hz])
  refine hg_int.congr (hB_ae.mono fun ω hω ↦ ?_)
  dsimp only [gk]; rw [Set.indicator_of_mem hω, max_eq_left hω.1]

/-- Under linear growth of `(b, σ)`, the conditional expectation of `g(X_{k+1})` given the history
`Filtration.piLE k` under `diffusionChainLaw` equals `∫ y, g y ∂diffusionKernel ... (X_k)` a.s.
for any `g` continuous on `[0, ∞)`. -/
theorem diffusionChainLaw_condExp_eval_succ {b σ : ℝ → ℝ} {κ h x₀ : ℝ}
    (hb : Measurable b) (hσ : Measurable σ) (hlin : AssumpLinearGrowth b σ)
    (hh : 0 < h) (hx₀ : 0 ≤ x₀) (k : ℕ) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0)) :
    (diffusionChainLaw b σ κ h x₀ hb hσ hh)[fun ω : ℕ → ℝ ↦ g (ω (k + 1)) | Filtration.piLE k]
      =ᵐ[diffusionChainLaw b σ κ h x₀ hb hσ hh]
      fun ω ↦ ∫ y, g y ∂diffusionKernel b σ κ h hb hσ (ω k) := by
  have _ := isMarkovKernel_diffusionKernel (κ := κ) hb hσ hh
  let P := diffusionChainLaw b σ κ h x₀ hb hσ hh
  have _ : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (@TauCeti.Probability.markovChainLaw _ _ _ _ _); infer_instance
  obtain ⟨L, hL, hgrowth⟩ := hlin
  obtain ⟨B0, _, hB0_ae⟩ :=
    diffusionChainLaw_exists_ae_mem_Icc (κ := κ) hb hσ ⟨L, hL, hgrowth⟩ hh hx₀ k
  let B1 : ℝ := B0 + L * (1 + B0) * (Real.sqrt (3 * h) + h)
  let g1 : ℝ → ℝ := (Set.Icc 0 B1).indicator fun z ↦ g (max z 0)
  have hcont : Continuous fun z : ℝ ↦ g (max z 0) :=
    hg.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _
  have hm_g1 : Measurable g1 := hcont.measurable.indicator measurableSet_Icc
  have hbnd_g1 : ∃ C : ℝ, ∀ z, ‖g1 z‖ ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hg.mono fun z (hz : z ∈ Set.Icc 0 B1) ↦ hz.1)
    exact ⟨max C 0, fun z ↦ by
      dsimp only [g1]
      by_cases hz : z ∈ Set.Icc 0 B1
      · simp only [Set.indicator_of_mem hz, max_eq_left hz.1]
        exact (hC z hz).trans (le_max_left _ _)
      · simp [hz]⟩
  have hstep_B1 : ∀ {x : ℝ}, x ∈ Set.Icc 0 B0 →
      ∀ᵐ y ∂diffusionKernel b σ κ h hb hσ x, y ∈ Set.Icc 0 B1 := fun {x} hx ↦
    (diffusionKernel_ae_mem_Icc hb hσ hh hx.1).mono fun y hy ↦ ⟨hy.1, hy.2.trans (by
      have hsn : 0 ≤ Real.sqrt (3 * h) + h := add_nonneg (Real.sqrt_nonneg _) hh.le
      have h1 : |σ x| * Real.sqrt (3 * h) + |b x| * h ≤
          (|b x| + |σ x|) * (Real.sqrt (3 * h) + h) := by
        nlinarith [abs_nonneg (b x), abs_nonneg (σ x), Real.sqrt_nonneg (3 * h), hh.le]
      have h2 := mul_le_mul_of_nonneg_right ((hgrowth x hx.1).trans
        (mul_le_mul_of_nonneg_left (by linarith [hx.2] : 1 + x ≤ 1 + B0) hL.le)) hsn
      dsimp only [B1]; linarith [hx.2, h1, h2])⟩
  have hB1_ae : ∀ᵐ ω ∂P, ω (k + 1) ∈ Set.Icc 0 B1 := by
    rw [ae_iff, show {ω : ℕ → ℝ | ω (k + 1) ∉ Set.Icc 0 B1} =
        (fun ω : ℕ → ℝ ↦ ω (k + 1)) ⁻¹' (Set.Icc 0 B1)ᶜ from rfl,
      ← Measure.map_apply (measurable_pi_apply (k + 1)) measurableSet_Icc.compl]
    change (Measure.map (fun ω : ℕ → ℝ ↦ ω (k + 1))
      (TauCeti.Probability.markovChainLaw (Measure.dirac x₀)
        (diffusionKernel b σ κ h hb hσ))) (Set.Icc 0 B1)ᶜ = 0
    rw [TauCeti.Probability.markovChainLaw_map_eval_succ,
      Measure.bind_apply measurableSet_Icc.compl (diffusionKernel b σ κ h hb hσ).aemeasurable,
      lintegral_eq_zero_iff
        ((diffusionKernel b σ κ h hb hσ).measurable_coe measurableSet_Icc.compl)]
    have ih_map : ∀ᵐ x ∂Measure.map (fun ω : ℕ → ℝ ↦ ω k)
        (TauCeti.Probability.markovChainLaw (Measure.dirac x₀)
          (diffusionKernel b σ κ h hb hσ)), x ∈ Set.Icc 0 B0 :=
      (ae_map_iff (measurable_pi_apply k).aemeasurable measurableSet_Icc).mpr hB0_ae
    exact ih_map.mono fun x hx ↦ ae_iff.mp (hstep_B1 hx)
  have hae_eq : (fun ω : ℕ → ℝ ↦ g (ω (k + 1))) =ᵐ[P] fun ω ↦ g1 (ω (k + 1)) :=
    hB1_ae.mono fun ω h1 ↦ by
      dsimp only [g1]; rw [Set.indicator_of_mem h1, max_eq_left h1.1]
  have hmc := TauCeti.Probability.isMarkovChain_markovChainLaw (Measure.dirac x₀)
    (diffusionKernel b σ κ h hb hσ)
  change P[fun ω : ℕ → ℝ ↦ g (ω (k + 1)) | Filtration.piLE k] =ᵐ[P] _
  refine (condExp_congr_ae hae_eq).trans ((hmc.condExp_eq k g1 hm_g1 hbnd_g1).trans ?_)
  filter_upwards [hB0_ae] with ω h0
  exact integral_congr_ae ((hstep_B1 h0).mono fun y hy ↦ by
    dsimp only [g1]; rw [Set.indicator_of_mem hy, max_eq_left hy.1])

/-- Tower identity for one-step expectations under `diffusionChainLaw`: for any `g` continuous on
`[0, ∞)`, `E[g(X_{k+1})] = E[∫ y, g y ∂diffusionKernel ... (X_k)]`. -/
theorem diffusionChainLaw_integral_eval_succ {b σ : ℝ → ℝ} {κ h x₀ : ℝ}
    (hb : Measurable b) (hσ : Measurable σ) (hlin : AssumpLinearGrowth b σ)
    (hh : 0 < h) (hx₀ : 0 ≤ x₀) (k : ℕ) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0)) :
    ∫ ω, g (ω (k + 1)) ∂diffusionChainLaw b σ κ h x₀ hb hσ hh =
      ∫ ω, (∫ y, g y ∂diffusionKernel b σ κ h hb hσ (ω k))
        ∂diffusionChainLaw b σ κ h x₀ hb hσ hh ∧
    Integrable (fun ω ↦ ∫ y, g y ∂diffusionKernel b σ κ h hb hσ (ω k))
      (diffusionChainLaw b σ κ h x₀ hb hσ hh) := by
  have _ := isMarkovKernel_diffusionKernel (κ := κ) hb hσ hh
  have _ : IsProbabilityMeasure (diffusionChainLaw b σ κ h x₀ hb hσ hh) := by
    change IsProbabilityMeasure (@TauCeti.Probability.markovChainLaw _ _ _ _ _); infer_instance
  have hce := diffusionChainLaw_condExp_eval_succ (κ := κ) hb hσ hlin hh hx₀ k hg
  refine ⟨?_, integrable_condExp.congr hce⟩
  rw [← integral_condExp ((Filtration.piLE (X := fun _ : ℕ ↦ ℝ)).le k)]
  exact integral_congr_ae hce

/-- Classical solution predicate on `[0, T] × [0, ∞)` for the general sticky diffusion backward
Kolmogorov PDE `∂_t u + ℒ u = 0` with sticky boundary condition `stickyBC b σ κ (u t)`, carrying
`C^4` spatial regularity and `C^2` time regularity. -/
def DiffusionBackwardSol (b σ : ℝ → ℝ) (κ T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 4 (u t) (Set.Ici 0)) ∧
  (∀ x ∈ Set.Ici 0, ContDiffOn ℝ 2 (fun t ↦ u t x) (Set.Icc 0 T)) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici 0,
    derivWithin (fun s ↦ u s x) (Set.Icc 0 T) t + generator b σ (u t) x = 0) ∧
  (∀ t ∈ Set.Icc 0 T, stickyBC b σ κ (u t))

/-- Definitional unfolding of `DiffusionBackwardSol`. -/
theorem diffusionBackwardSol_def (b σ : ℝ → ℝ) (κ T : ℝ) (u : ℝ → ℝ → ℝ) :
    DiffusionBackwardSol b σ κ T u ↔
      (∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 4 (u t) (Set.Ici 0)) ∧
      (∀ x ∈ Set.Ici 0, ContDiffOn ℝ 2 (fun t ↦ u t x) (Set.Icc 0 T)) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici 0,
        derivWithin (fun s ↦ u s x) (Set.Icc 0 T) t + generator b σ (u t) x = 0) ∧
      (∀ t ∈ Set.Icc 0 T, stickyBC b σ κ (u t)) := Iff.rfl

/-- `simp` / `grind` characterization of `DiffusionBackwardSol`. -/
@[simp, grind =]
theorem diffusionBackwardSol_iff {b σ : ℝ → ℝ} {κ T : ℝ} {u : ℝ → ℝ → ℝ} :
    DiffusionBackwardSol b σ κ T u ↔
      (∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 4 (u t) (Set.Ici 0)) ∧
      (∀ x ∈ Set.Ici 0, ContDiffOn ℝ 2 (fun t ↦ u t x) (Set.Icc 0 T)) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici 0,
        derivWithin (fun s ↦ u s x) (Set.Icc 0 T) t + generator b σ (u t) x = 0) ∧
      (∀ t ∈ Set.Icc 0 T, stickyBC b σ κ (u t)) := Iff.rfl

/-- Lift `IsBackwardPDESolution` with `C^4` spatial and `C^2` temporal regularity to
`DiffusionBackwardSol`. -/
theorem diffusionBackwardSol_of_isBackwardPDESolution {b σ : ℝ → ℝ} {κ T : ℝ} {phi : ℝ → ℝ}
    {u u_t u_x u_xx : ℝ → ℝ → ℝ}
    (hsol : IsBackwardPDESolution b σ κ T phi u u_t u_x u_xx)
    (hC4 : ∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 4 (u t) (Set.Ici 0))
    (hC2t : ∀ x ∈ Set.Ici 0, ContDiffOn ℝ 2 (fun t ↦ u t x) (Set.Icc 0 T)) :
    DiffusionBackwardSol b σ κ T u := by
  have hu_t : UniqueDiffOn ℝ (Set.Icc 0 T) := uniqueDiffOn_Icc hsol.pos_T
  refine ⟨hC4, hC2t, fun t ht x hx ↦ ?_, fun t ht ↦ hsol.stickyBC_eval ht⟩
  rw [(hsol.hasDerivWithinAt_t t ht x hx).derivWithin (hu_t t ht)]
  exact hsol.pde_generator ht hx

end Papers.arxiv_2606_27259

end
