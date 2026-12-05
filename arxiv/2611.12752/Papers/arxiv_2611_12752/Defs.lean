module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Bertolace, Konstantinos Gatsis,
   Kostas Margellos, "Transport, Entropy, and the Cost of Dependence: Maximum Conditional
   Entropy under Transport Constraints", arXiv:2611.12752 (v1),
   https://arxiv.org/abs/2611.12752. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import TauCeti.InformationTheory.KullbackLeibler.Variational
public import TauCeti.MeasureTheory.OptimalTransport.CTransform.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Tilted
import TauCeti.MeasureTheory.Integral.Gamma

/-!
# Shared Definitions for Transport, Entropy, and the Cost of Dependence

Canonical carriers and shared definitions for formalizing `arXiv:2611.12752v1`:
`ℓₚ` norms and `p`-moments on `ℝᵈ` (`Fin d → ℝ`), perturbation kernels, average and Wasserstein
transport constraints, differential entropy `diffEnt`, conditional differential entropy
`condDiffEnt`, mutual information `jointMutualInfo`, A-MEP/W-MEP values, and `c_α`-transforms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real InformationTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2611_12752

section LpNormAndMoments

variable {d : ℕ}

/-- The `p`-th power of the `ℓₚ` norm on `ℝᵈ`: `∑ i, |x i| ^ p`. -/
def lpVecNormPow (p : ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, |x i| ^ p

theorem lpVecNormPow_def (p : ℝ) (x : Fin d → ℝ) :
    lpVecNormPow p x = ∑ i : Fin d, |x i| ^ p := by
  rw [lpVecNormPow]

@[simp] theorem lpVecNormPow_apply (p : ℝ) (x : Fin d → ℝ) :
    lpVecNormPow p x = ∑ i : Fin d, |x i| ^ p := by
  rw [lpVecNormPow]

/-- The `ℓₚ` norm on `ℝᵈ`: `(∑ i, |x i| ^ p) ^ (1 / p)`. -/
def lpVecNorm (p : ℝ) (x : Fin d → ℝ) : ℝ :=
  (lpVecNormPow p x) ^ (1 / p)

theorem lpVecNorm_def (p : ℝ) (x : Fin d → ℝ) :
    lpVecNorm p x = (lpVecNormPow p x) ^ (1 / p) := by
  rw [lpVecNorm]

@[simp] theorem lpVecNorm_apply (p : ℝ) (x : Fin d → ℝ) :
    lpVecNorm p x = (lpVecNormPow p x) ^ (1 / p) := by
  rw [lpVecNorm]

theorem lpVecNormPow_nonneg (p : ℝ) (x : Fin d → ℝ) : 0 ≤ lpVecNormPow p x := by
  rw [lpVecNormPow_def]
  exact Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p

theorem lpVecNorm_nonneg (p : ℝ) (x : Fin d → ℝ) : 0 ≤ lpVecNorm p x := by
  rw [lpVecNorm_def]
  exact Real.rpow_nonneg (lpVecNormPow_nonneg p x) (1 / p)

theorem lpVecNormPow_zero (p : ℝ) (hp : p ≠ 0) :
    lpVecNormPow p (0 : Fin d → ℝ) = 0 := by
  simp [Real.zero_rpow hp]

theorem lpVecNormPow_neg (p : ℝ) (x : Fin d → ℝ) :
    lpVecNormPow p (-x) = lpVecNormPow p x := by
  simp

theorem lpVecNormPow_sub_comm (p : ℝ) (x v : Fin d → ℝ) :
    lpVecNormPow p (x - v) = lpVecNormPow p (v - x) := by
  rw [← lpVecNormPow_neg p (x - v), neg_sub]

theorem lpVecNormPow_eq_sum_sq (x : Fin d → ℝ) :
    lpVecNormPow 2 x = ∑ i : Fin d, x i ^ 2 := by
  simp

theorem lpVecNormPow_eq_sum_abs (x : Fin d → ℝ) :
    lpVecNormPow 1 x = ∑ i : Fin d, |x i| := by
  simp

theorem lpVecNormPow_fin1 (p : ℝ) (x : Fin 1 → ℝ) :
    lpVecNormPow p x = |x 0| ^ p := by
  simp

theorem lpVecNormPow_rpow_one_div (p : ℝ) (hp : 0 < p) (x : Fin d → ℝ) :
    lpVecNorm p x ^ p = lpVecNormPow p x := by
  rw [lpVecNorm_def, ← Real.rpow_mul (lpVecNormPow_nonneg p x),
    one_div_mul_cancel hp.ne', Real.rpow_one]

@[fun_prop] theorem continuous_lpVecNormPow (p : ℝ) (hp : 0 ≤ p) :
    Continuous (lpVecNormPow p : (Fin d → ℝ) → ℝ) := by
  rw [show (lpVecNormPow p : (Fin d → ℝ) → ℝ) = fun x ↦ ∑ i : Fin d, |x i| ^ p from
    funext (lpVecNormPow_def p)]
  have hsum : ∀ s : Finset (Fin d), Continuous (fun x : Fin d → ℝ ↦ ∑ i ∈ s, |x i| ^ p) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact Continuous.add
          ((continuous_abs.comp (continuous_apply a)).rpow_const fun _ ↦ Or.inr hp) ih
  exact hsum Finset.univ

@[fun_prop] theorem measurable_lpVecNormPow (p : ℝ) :
    Measurable (lpVecNormPow p : (Fin d → ℝ) → ℝ) := by
  rw [show (lpVecNormPow p : (Fin d → ℝ) → ℝ) = fun x ↦ ∑ i : Fin d, |x i| ^ p from
    funext (lpVecNormPow_def p)]
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  exact (continuous_abs.measurable.comp
    (measurable_pi_apply (X := fun _ : Fin d ↦ ℝ) i)).pow_const p

@[fun_prop] theorem measurable_lpVecNorm (p : ℝ) :
    Measurable (lpVecNorm p : (Fin d → ℝ) → ℝ) := by
  rw [show (lpVecNorm p : (Fin d → ℝ) → ℝ) = fun x ↦ (lpVecNormPow p x) ^ (1 / p) from
    funext (lpVecNorm_def p)]
  exact (measurable_lpVecNormPow p).pow_const (1 / p)

theorem norm_toLp_eq_lpVecNorm {p : ℝ} (hp : 1 ≤ p) (x : Fin d → ℝ) :
    ‖WithLp.toLp (ENNReal.ofReal p) x‖ = lpVecNorm p x := by
  have hp0 : 0 < p := by linarith
  have hq : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨hq⟩
  have hqp : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hpos : 0 < (ENNReal.ofReal p).toReal := by rw [hqp]; exact hp0
  rw [PiLp.norm_eq_sum hpos, lpVecNorm_def, lpVecNormPow_def, hqp]
  simp [Real.norm_eq_abs]

theorem norm_toLp_rpow_eq_lpVecNormPow {p : ℝ} (hp : 1 ≤ p) (x : Fin d → ℝ) :
    ‖WithLp.toLp (ENNReal.ofReal p) x‖ ^ p = lpVecNormPow p x := by
  rw [norm_toLp_eq_lpVecNorm hp, lpVecNormPow_rpow_one_div p (by linarith)]

theorem edist_toLp_eq_ofReal_lpVecNorm {p : ℝ} (hp : 1 ≤ p) (x v : Fin d → ℝ) :
    edist (WithLp.toLp (ENNReal.ofReal p) x) (WithLp.toLp (ENNReal.ofReal p) v) =
      ENNReal.ofReal (lpVecNorm p (x - v)) := by
  have hq : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨hq⟩
  rw [edist_dist, dist_eq_norm, ← WithLp.toLp_sub, norm_toLp_eq_lpVecNorm hp]

theorem lpVecNormPow_add_le {p : ℝ} (hp : 0 ≤ p) (x y : Fin d → ℝ) :
    lpVecNormPow p (x + y) ≤ (2 : ℝ) ^ p * (lpVecNormPow p x + lpVecNormPow p y) := by
  simp only [lpVecNormPow_def, Pi.add_apply]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : |x i + y i| ≤ 2 * max |x i| |y i| := by
    calc |x i + y i| ≤ |x i| + |y i| := abs_add_le _ _
      _ ≤ max |x i| |y i| + max |x i| |y i| := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max |x i| |y i| := by ring
  have h2 : |x i + y i| ^ p ≤ (2 * max |x i| |y i|) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) h1 hp
  rw [Real.mul_rpow zero_le_two (le_trans (abs_nonneg _) (le_max_left _ _))] at h2
  refine h2.trans ?_
  rcases le_total |x i| |y i| with hxy | hyx
  · rw [max_eq_right hxy]
    have hnn : 0 ≤ (2 : ℝ) ^ p * |x i| ^ p := by positivity
    linarith
  · rw [max_eq_left hyx]
    have hnn : 0 ≤ (2 : ℝ) ^ p * |y i| ^ p := by positivity
    linarith

theorem lpVecNormPow_sub_le {p : ℝ} (hp : 0 ≤ p) (x v : Fin d → ℝ) :
    lpVecNormPow p (x - v) ≤ (2 : ℝ) ^ p * (lpVecNormPow p x + lpVecNormPow p v) := by
  rw [sub_eq_add_neg, ← lpVecNormPow_neg p v]
  exact lpVecNormPow_add_le hp x (-v)

/-- `μ ∈ 𝒫ₚ(ℝᵈ)`: Borel probability measure with finite `p`-th moment. -/
def HasLpMoment (p : ℝ) (μ : Measure (Fin d → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ Integrable (fun x ↦ lpVecNormPow p x) μ

theorem hasLpMoment_def (p : ℝ) (μ : Measure (Fin d → ℝ)) :
    HasLpMoment p μ ↔ IsProbabilityMeasure μ ∧ Integrable (fun x ↦ lpVecNormPow p x) μ := by
  rw [HasLpMoment]

@[simp] theorem hasLpMoment_iff {p : ℝ} {μ : Measure (Fin d → ℝ)} :
    HasLpMoment p μ ↔ IsProbabilityMeasure μ ∧ Integrable (fun x ↦ lpVecNormPow p x) μ := by
  rw [HasLpMoment]

theorem HasLpMoment.isProbabilityMeasure {p : ℝ} {μ : Measure (Fin d → ℝ)}
    (h : HasLpMoment p μ) : IsProbabilityMeasure μ :=
  (hasLpMoment_iff.mp h).1

theorem HasLpMoment.integrable_lpVecNormPow {p : ℝ} {μ : Measure (Fin d → ℝ)}
    (h : HasLpMoment p μ) : Integrable (fun x ↦ lpVecNormPow p x) μ :=
  (hasLpMoment_iff.mp h).2

/-- A perturbation kernel `κ` belongs to `𝒦ₚ(ℝᵈ)` for nominal `μ` if `κ` is Markov and its
induced `V`-marginal `κ ∘ₘ μ` has finite `p`-th moment. -/
def HasKernelLpMoment (p : ℝ) (μ : Measure (Fin d → ℝ))
    (κ : Kernel (Fin d → ℝ) (Fin d → ℝ)) : Prop :=
  IsMarkovKernel κ ∧ HasLpMoment p (κ ∘ₘ μ)

theorem hasKernelLpMoment_def (p : ℝ) (μ : Measure (Fin d → ℝ))
    (κ : Kernel (Fin d → ℝ) (Fin d → ℝ)) :
    HasKernelLpMoment p μ κ ↔ IsMarkovKernel κ ∧ HasLpMoment p (κ ∘ₘ μ) := by
  rw [HasKernelLpMoment]

@[simp] theorem hasKernelLpMoment_iff {p : ℝ} {μ : Measure (Fin d → ℝ)}
    {κ : Kernel (Fin d → ℝ) (Fin d → ℝ)} :
    HasKernelLpMoment p μ κ ↔ IsMarkovKernel κ ∧ HasLpMoment p (κ ∘ₘ μ) := by
  rw [HasKernelLpMoment]

theorem HasKernelLpMoment.isMarkovKernel {p : ℝ} {μ : Measure (Fin d → ℝ)}
    {κ : Kernel (Fin d → ℝ) (Fin d → ℝ)} (h : HasKernelLpMoment p μ κ) :
    IsMarkovKernel κ :=
  (hasKernelLpMoment_iff.mp h).1

theorem HasKernelLpMoment.hasLpMoment_comp {p : ℝ} {μ : Measure (Fin d → ℝ)}
    {κ : Kernel (Fin d → ℝ) (Fin d → ℝ)} (h : HasKernelLpMoment p μ κ) :
    HasLpMoment p (κ ∘ₘ μ) :=
  (hasKernelLpMoment_iff.mp h).2

/-- Average `p`-th power transport cost `𝔼_{X,V}[‖x - v‖_p^p]`. -/
def avgTransportCost (p : ℝ) (μ : Measure (Fin d → ℝ))
    (κ : Kernel (Fin d → ℝ) (Fin d → ℝ)) : ℝ :=
  ∫ z : (Fin d → ℝ) × (Fin d → ℝ), lpVecNormPow p (z.1 - z.2) ∂(μ ⊗ₘ κ)

theorem avgTransportCost_def (p : ℝ) (μ : Measure (Fin d → ℝ))
    (κ : Kernel (Fin d → ℝ) (Fin d → ℝ)) :
    avgTransportCost p μ κ =
      ∫ z : (Fin d → ℝ) × (Fin d → ℝ), lpVecNormPow p (z.1 - z.2) ∂(μ ⊗ₘ κ) := by
  rw [avgTransportCost]

theorem avgTransportCost_nonneg (p : ℝ) (μ : Measure (Fin d → ℝ))
    (κ : Kernel (Fin d → ℝ) (Fin d → ℝ)) : 0 ≤ avgTransportCost p μ κ := by
  rw [avgTransportCost_def]
  exact integral_nonneg fun _ ↦ lpVecNormPow_nonneg p _

theorem integrable_lpVecNormPow_sub_of_coupling {p : ℝ} (hp : 0 ≤ p)
    {μ ν : Measure (Fin d → ℝ)} {γ : Measure ((Fin d → ℝ) × (Fin d → ℝ))}
    (hγ : TauCeti.IsCoupling γ μ ν) (hμ : HasLpMoment p μ) (hν : HasLpMoment p ν) :
    Integrable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ lpVecNormPow p (z.1 - z.2)) γ := by
  have hμP : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hγP : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have h1 : Integrable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ lpVecNormPow p z.1) γ := by
    have := (integrable_map_measure (measurable_lpVecNormPow p).aestronglyMeasurable
      measurable_fst.aemeasurable).mp (hγ.fst_eq ▸ hμ.integrable_lpVecNormPow)
    simpa [Function.comp_def] using this
  have h2 : Integrable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ lpVecNormPow p z.2) γ := by
    have := (integrable_map_measure (measurable_lpVecNormPow p).aestronglyMeasurable
      measurable_snd.aemeasurable).mp (hγ.snd_eq ▸ hν.integrable_lpVecNormPow)
    simpa [Function.comp_def] using this
  refine ((h1.add h2).const_mul ((2 : ℝ) ^ p)).mono'
    ((measurable_lpVecNormPow p).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (lpVecNormPow_nonneg p _)]
  exact lpVecNormPow_sub_le hp z.1 z.2

theorem integrable_lpVecNormPow_sub_of_hasKernelLpMoment {p : ℝ} (hp : 0 ≤ p)
    {μ : Measure (Fin d → ℝ)} {κ : Kernel (Fin d → ℝ) (Fin d → ℝ)}
    (hμ : HasLpMoment p μ) (hκ : HasKernelLpMoment p μ κ) :
    Integrable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ lpVecNormPow p (z.1 - z.2)) (μ ⊗ₘ κ) := by
  have hμP : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hκM : IsMarkovKernel κ := hκ.isMarkovKernel
  exact integrable_lpVecNormPow_sub_of_coupling hp
    ⟨Measure.fst_compProd μ κ, Measure.snd_compProd μ κ⟩
    hμ hκ.hasLpMoment_comp

theorem hasLpMoment_comp_of_integrable {p : ℝ} (hp : 0 ≤ p)
    {μ : Measure (Fin d → ℝ)} {κ : Kernel (Fin d → ℝ) (Fin d → ℝ)}
    (hμ : HasLpMoment p μ) (hκ : IsMarkovKernel κ)
    (hint : Integrable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
      lpVecNormPow p (z.1 - z.2)) (μ ⊗ₘ κ)) :
    HasLpMoment p (κ ∘ₘ μ) := by
  have hμP : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  refine hasLpMoment_iff.mpr ⟨inferInstance, ?_⟩
  rw [← Measure.snd_compProd μ κ, Measure.snd]
  refine (integrable_map_measure (measurable_lpVecNormPow p).aestronglyMeasurable
    measurable_snd.aemeasurable).mpr ?_
  have h1 : Integrable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ lpVecNormPow p z.1) (μ ⊗ₘ κ) := by
    have hfst : Measure.map Prod.fst (μ ⊗ₘ κ) = μ := by
      change (μ ⊗ₘ κ).fst = μ
      exact Measure.fst_compProd μ κ
    have := (integrable_map_measure (measurable_lpVecNormPow p).aestronglyMeasurable
      measurable_fst.aemeasurable).mp (hfst ▸ hμ.integrable_lpVecNormPow)
    simpa [Function.comp_def] using this
  refine ((h1.add hint).const_mul ((2 : ℝ) ^ p)).mono'
    ((measurable_lpVecNormPow p).comp measurable_snd).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  dsimp only [Function.comp_apply, Pi.add_apply]
  rw [Real.norm_of_nonneg (lpVecNormPow_nonneg p _)]
  calc lpVecNormPow p z.2
      = lpVecNormPow p (z.1 + (z.2 - z.1)) := by rw [add_sub_cancel]
    _ ≤ (2 : ℝ) ^ p * (lpVecNormPow p z.1 + lpVecNormPow p (z.2 - z.1)) :=
        lpVecNormPow_add_le hp z.1 (z.2 - z.1)
    _ = (2 : ℝ) ^ p * (lpVecNormPow p z.1 + lpVecNormPow p (z.1 - z.2)) := by
        rw [lpVecNormPow_sub_comm]

theorem avgTransportCost_eq_integral_integral {p : ℝ} {μ : Measure (Fin d → ℝ)}
    {κ : Kernel (Fin d → ℝ) (Fin d → ℝ)} [IsProbabilityMeasure μ] [IsMarkovKernel κ]
    (hint : Integrable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
      lpVecNormPow p (z.1 - z.2)) (μ ⊗ₘ κ)) :
    avgTransportCost p μ κ = ∫ x, ∫ v, lpVecNormPow p (x - v) ∂(κ x) ∂μ := by
  rw [avgTransportCost_def]
  exact Measure.integral_compProd hint

end LpNormAndMoments

section Wasserstein

variable {d : ℕ}

/-- The `p`-Wasserstein distance on `ℝᵈ` with the `ℓₚ` metric, defined via
`TauCeti.wassersteinEDist` on `PiLp (ENNReal.ofReal p) (Fin d → ℝ)`. -/
def wpDist (p : ℝ) (μ ν : Measure (Fin d → ℝ)) : ℝ≥0∞ :=
  let q := ENNReal.ofReal p
  TauCeti.wassersteinEDist q (μ.map (WithLp.toLp q)) (ν.map (WithLp.toLp q))

theorem wpDist_def (p : ℝ) (μ ν : Measure (Fin d → ℝ)) :
    wpDist p μ ν =
      TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (μ.map (WithLp.toLp (ENNReal.ofReal p)))
        (ν.map (WithLp.toLp (ENNReal.ofReal p))) := by
  rw [wpDist]

theorem wpDist_rpow_eq_transportCost {p : ℝ} (hp : 1 ≤ p) (μ ν : Measure (Fin d → ℝ)) :
    wpDist p μ ν ^ p =
      TauCeti.transportCost (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
        ENNReal.ofReal (lpVecNormPow p (z.1 - z.2))) μ ν := by
  have hp0 : 0 < p := by linarith
  let q := ENNReal.ofReal p
  have hq1 : 1 ≤ q := by simpa [q] using ENNReal.ofReal_le_ofReal hp
  let _ : Fact (1 ≤ q) := ⟨hq1⟩
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hqtop : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hqr : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  have hqeq : ENNReal.ofReal p = q := rfl
  rw [wpDist_def, hqeq]
  conv_lhs => rw [← hqr]
  rw [TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist hq0 hqtop, hqr]
  let e := MeasurableEquiv.toLp q (Fin d → ℝ)
  let eProd := e.prodCongr e
  refine le_antisymm ?_ ?_
  · refine TauCeti.le_transportCost fun γ hγ ↦ ?_
    have hγ' : TauCeti.IsCoupling (γ.map eProd) (μ.map e) (ν.map e) := by
      constructor
      · rw [Measure.fst, Measure.map_map measurable_fst eProd.measurable]
        have : Prod.fst ∘ (eProd : (Fin d → ℝ) × (Fin d → ℝ) → _) = e ∘ Prod.fst := rfl
        rw [this, ← Measure.map_map e.measurable measurable_fst, ← Measure.fst, hγ.fst_eq]
      · rw [Measure.snd, Measure.map_map measurable_snd eProd.measurable]
        have : Prod.snd ∘ (eProd : (Fin d → ℝ) × (Fin d → ℝ) → _) = e ∘ Prod.snd := rfl
        rw [this, ← Measure.map_map e.measurable measurable_snd, ← Measure.snd, hγ.snd_eq]
    refine (TauCeti.transportCost_le_lintegral hγ' _).trans_eq ?_
    rw [lintegral_map (measurable_edist.pow_const p) eProd.measurable]
    refine lintegral_congr fun z ↦ ?_
    change edist (e z.1) (e z.2) ^ p = ENNReal.ofReal (lpVecNormPow p (z.1 - z.2))
    rw [MeasurableEquiv.toLp_apply, MeasurableEquiv.toLp_apply, edist_toLp_eq_ofReal_lpVecNorm hp,
      ENNReal.ofReal_rpow_of_nonneg (lpVecNorm_nonneg p _) hp0.le,
      lpVecNormPow_rpow_one_div p hp0]
  · refine TauCeti.le_transportCost fun γ' hγ' ↦ ?_
    let γ := γ'.map eProd.symm
    have he1 : Measure.map (⇑e.symm) (Measure.map (WithLp.toLp q) μ) = μ := by
      change Measure.map (⇑e.symm) (Measure.map (⇑e) μ) = μ
      exact e.map_symm_map
    have he2 : Measure.map (⇑e.symm) (Measure.map (WithLp.toLp q) ν) = ν := by
      change Measure.map (⇑e.symm) (Measure.map (⇑e) ν) = ν
      exact e.map_symm_map
    have hγ : TauCeti.IsCoupling γ μ ν := by
      constructor
      · rw [Measure.fst, Measure.map_map measurable_fst eProd.symm.measurable]
        have : Prod.fst ∘ (eProd.symm : _ → (Fin d → ℝ) × (Fin d → ℝ)) = e.symm ∘ Prod.fst := rfl
        rw [this, ← Measure.map_map e.symm.measurable measurable_fst, ← Measure.fst, hγ'.fst_eq,
          he1]
      · rw [Measure.snd, Measure.map_map measurable_snd eProd.symm.measurable]
        have : Prod.snd ∘ (eProd.symm : _ → (Fin d → ℝ) × (Fin d → ℝ)) = e.symm ∘ Prod.snd := rfl
        rw [this, ← Measure.map_map e.symm.measurable measurable_snd, ← Measure.snd, hγ'.snd_eq,
          he2]
    refine (TauCeti.transportCost_le_lintegral hγ _).trans_eq ?_
    have hmeas_c : Measurable fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
        ENNReal.ofReal (lpVecNormPow p (z.1 - z.2)) :=
      ((measurable_lpVecNormPow p).comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
    rw [lintegral_map hmeas_c eProd.symm.measurable]
    refine lintegral_congr fun z ↦ ?_
    change ENNReal.ofReal (lpVecNormPow p (e.symm z.1 - e.symm z.2)) = edist z.1 z.2 ^ p
    have hz1 : e (e.symm z.1) = z.1 := e.apply_symm_apply z.1
    have hz2 : e (e.symm z.2) = z.2 := e.apply_symm_apply z.2
    conv_rhs =>
      rw [← hz1, ← hz2, MeasurableEquiv.toLp_apply, MeasurableEquiv.toLp_apply,
        edist_toLp_eq_ofReal_lpVecNorm hp,
        ENNReal.ofReal_rpow_of_nonneg (lpVecNorm_nonneg p _) hp0.le,
        lpVecNormPow_rpow_one_div p hp0]

theorem wpDist_rpow_le_avgTransportCost {p : ℝ} (hp : 1 ≤ p)
    {μ : Measure (Fin d → ℝ)} {κ : Kernel (Fin d → ℝ) (Fin d → ℝ)}
    [IsProbabilityMeasure μ] [IsMarkovKernel κ]
    (hint : Integrable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
      lpVecNormPow p (z.1 - z.2)) (μ ⊗ₘ κ)) :
    wpDist p μ (κ ∘ₘ μ) ^ p ≤ ENNReal.ofReal (avgTransportCost p μ κ) := by
  rw [wpDist_rpow_eq_transportCost hp]
  have hγ : TauCeti.IsCoupling (μ ⊗ₘ κ) μ (κ ∘ₘ μ) :=
    ⟨Measure.fst_compProd μ κ, Measure.snd_compProd μ κ⟩
  refine (TauCeti.transportCost_le_lintegral hγ _).trans_eq ?_
  rw [avgTransportCost_def, ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun z ↦ lpVecNormPow_nonneg p _)]

theorem wpDist_le_of_avgTransportCost_le {p ζ : ℝ} (hp : 1 ≤ p) (hζ : 0 ≤ ζ)
    {μ : Measure (Fin d → ℝ)} {κ : Kernel (Fin d → ℝ) (Fin d → ℝ)}
    [IsProbabilityMeasure μ] [IsMarkovKernel κ]
    (hint : Integrable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
      lpVecNormPow p (z.1 - z.2)) (μ ⊗ₘ κ))
    (hle : avgTransportCost p μ κ ≤ ζ ^ p) :
    wpDist p μ (κ ∘ₘ μ) ≤ ENNReal.ofReal ζ := by
  have hp0 : 0 < p := by linarith
  have h1 : wpDist p μ (κ ∘ₘ μ) ^ p ≤ ENNReal.ofReal (ζ ^ p) :=
    (wpDist_rpow_le_avgTransportCost hp hint).trans (ENNReal.ofReal_le_ofReal hle)
  rw [← ENNReal.ofReal_rpow_of_nonneg hζ hp0.le] at h1
  exact (ENNReal.rpow_le_rpow_iff hp0).mp h1

theorem exists_optimal_coupling_fin {p : ℝ} (hp : 1 ≤ p)
    {μ ν : Measure (Fin d → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ γ : Measure ((Fin d → ℝ) × (Fin d → ℝ)),
      TauCeti.IsCoupling γ μ ν ∧
      ∫⁻ z, ENNReal.ofReal (lpVecNormPow p (z.1 - z.2)) ∂γ = wpDist p μ ν ^ p := by
  have hp0 : 0 < p := by linarith
  let q := ENNReal.ofReal p
  have hq1 : 1 ≤ q := by simpa [q] using ENNReal.ofReal_le_ofReal hp
  let _ : Fact (1 ≤ q) := ⟨hq1⟩
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hqtop : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hqr : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  let e := MeasurableEquiv.toLp q (Fin d → ℝ)
  let eProd := e.prodCongr e
  have hcoup : ∃ γ', TauCeti.IsCoupling γ' (μ.map e) (ν.map e) :=
    ⟨(μ.map e).prod (ν.map e), ⟨Measure.fst_prod, Measure.snd_prod⟩⟩
  obtain ⟨γ', hγ', heq⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    hq0 hqtop (μ.map e) (ν.map e) hcoup
  refine ⟨γ'.map eProd.symm, ?_, ?_⟩
  · constructor
    · rw [Measure.fst, Measure.map_map measurable_fst eProd.symm.measurable]
      have : Prod.fst ∘ (eProd.symm : _ → (Fin d → ℝ) × (Fin d → ℝ)) = e.symm ∘ Prod.fst := rfl
      rw [this, ← Measure.map_map e.symm.measurable measurable_fst, ← Measure.fst, hγ'.fst_eq,
        e.map_symm_map]
    · rw [Measure.snd, Measure.map_map measurable_snd eProd.symm.measurable]
      have : Prod.snd ∘ (eProd.symm : _ → (Fin d → ℝ) × (Fin d → ℝ)) = e.symm ∘ Prod.snd := rfl
      rw [this, ← Measure.map_map e.symm.measurable measurable_snd, ← Measure.snd, hγ'.snd_eq,
        e.map_symm_map]
  · have hmeas_c : Measurable fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
        ENNReal.ofReal (lpVecNormPow p (z.1 - z.2)) :=
      ((measurable_lpVecNormPow p).comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
    rw [lintegral_map hmeas_c eProd.symm.measurable]
    have hcongr : ∫⁻ z, ENNReal.ofReal (lpVecNormPow p (e.symm z.1 - e.symm z.2)) ∂γ' =
        ∫⁻ z, edist z.1 z.2 ^ p ∂γ' := by
      refine lintegral_congr fun z ↦ ?_
      have hz1 : e (e.symm z.1) = z.1 := e.apply_symm_apply z.1
      have hz2 : e (e.symm z.2) = z.2 := e.apply_symm_apply z.2
      conv_rhs =>
        rw [← hz1, ← hz2, MeasurableEquiv.toLp_apply, MeasurableEquiv.toLp_apply,
          edist_toLp_eq_ofReal_lpVecNorm hp,
          ENNReal.ofReal_rpow_of_nonneg (lpVecNorm_nonneg p _) hp0.le,
          lpVecNormPow_rpow_one_div p hp0]
    change (∫⁻ z, ENNReal.ofReal (lpVecNormPow p (e.symm z.1 - e.symm z.2)) ∂γ') = wpDist p μ ν ^ p
    rw [hcongr, ← hqr, ← TauCeti.eLpNorm_rpow_eq_lintegral hq0 hqtop measurable_edist.aemeasurable,
      heq, hqr, wpDist_def]
    rfl

end Wasserstein

section EntropyAndMutualInfo

variable {d : ℕ}

/-- Lebesgue differential entropy `h(μ)` on `ℝᵈ` (`Fin d → ℝ`). -/
def diffEnt (μ : Measure (Fin d → ℝ)) : EReal :=
  InformationTheory.relDiffEntropy volume μ

theorem diffEnt_def (μ : Measure (Fin d → ℝ)) :
    diffEnt μ = InformationTheory.relDiffEntropy volume μ := by
  rw [diffEnt]

@[simp] theorem diffEnt_zero : diffEnt (0 : Measure (Fin d → ℝ)) = 0 := by
  simp [diffEnt_def]

/-- Conditional differential entropy `h(V | X)` of `μ ⊗ₘ κ` relative to `μ ⊗ volume`. -/
def condDiffEnt (μ : Measure (Fin d → ℝ)) (κ : Kernel (Fin d → ℝ) (Fin d → ℝ)) : EReal :=
  InformationTheory.relDiffEntropy (μ.prod volume) (μ ⊗ₘ κ)

theorem condDiffEnt_def (μ : Measure (Fin d → ℝ)) (κ : Kernel (Fin d → ℝ) (Fin d → ℝ)) :
    condDiffEnt μ κ = InformationTheory.relDiffEntropy (μ.prod volume) (μ ⊗ₘ κ) := by
  rw [condDiffEnt]

/-- Mutual information `I(X; V)` under the joint law `μ ⊗ₘ κ`. -/
def jointMutualInfo (μ : Measure (Fin d → ℝ)) (κ : Kernel (Fin d → ℝ) (Fin d → ℝ)) : ℝ≥0∞ :=
  InformationTheory.mutualInfo (μ ⊗ₘ κ)

theorem jointMutualInfo_def (μ : Measure (Fin d → ℝ)) (κ : Kernel (Fin d → ℝ) (Fin d → ℝ)) :
    jointMutualInfo μ κ = InformationTheory.mutualInfo (μ ⊗ₘ κ) := by
  rw [jointMutualInfo]

@[simp] theorem jointMutualInfo_const (μ ν : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    jointMutualInfo μ (Kernel.const (Fin d → ℝ) ν) = 0 := by
  rw [jointMutualInfo_def, Measure.compProd_const, InformationTheory.mutualInfo_prod]

theorem jointMutualInfo_eq_klDiv (μ : Measure (Fin d → ℝ)) (κ : Kernel (Fin d → ℝ) (Fin d → ℝ))
    [IsProbabilityMeasure μ] [IsMarkovKernel κ] :
    jointMutualInfo μ κ = klDiv (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ)) := by
  rw [jointMutualInfo_def, InformationTheory.mutualInfo_def, Measure.fst_compProd,
    Measure.snd_compProd]

theorem jointMutualInfo_eq_lintegral_klDiv (μ : Measure (Fin d → ℝ))
    (κ : Kernel (Fin d → ℝ) (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsMarkovKernel κ] :
    jointMutualInfo μ κ = ∫⁻ x, klDiv (κ x) (κ ∘ₘ μ) ∂μ := by
  rw [jointMutualInfo_eq_klDiv, ← Measure.compProd_const, TauCeti.klDiv_compProd_right]
  rfl

/-- Unconditional product identity: for any probability measures `μ, ν` on `ℝᵈ`,
`relDiffEntropy (μ.prod volume) (μ.prod ν) = diffEnt ν`. -/
theorem condDiffEnt_const (μ ν : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    condDiffEnt μ (Kernel.const (Fin d → ℝ) ν) = diffEnt ν := by
  rw [condDiffEnt_def, Measure.compProd_const, diffEnt_def,
    InformationTheory.relDiffEntropy_def, InformationTheory.relDiffEntropy_def]
  congr 1
  by_cases hν : ν ≪ (volume : Measure (Fin d → ℝ))
  · rw [TauCeti.boltzmannEntropy_of_absolutelyContinuous hν]
    have hprod : μ.prod ν ≪ μ.prod (volume : Measure (Fin d → ℝ)) :=
      Measure.AbsolutelyContinuous.rfl.prod hν
    rw [TauCeti.boltzmannEntropy_of_absolutelyContinuous hprod]
    have hwd : μ.prod ν = (μ.prod (volume : Measure (Fin d → ℝ))).withDensity
        (fun z ↦ ν.rnDeriv volume z.2) := by
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν volume hν]
      have h1 : μ = μ.withDensity (fun _ ↦ 1) := by simp
      conv_lhs => rw [h1]
      rw [MeasureTheory.prod_withDensity measurable_const (Measure.measurable_rnDeriv ν volume)]
      simp
    have hrn : (μ.prod ν).rnDeriv (μ.prod (volume : Measure (Fin d → ℝ))) =ᵐ[μ.prod volume]
        fun z ↦ ν.rnDeriv volume z.2 :=
      hwd ▸ Measure.rnDeriv_withDensity (μ.prod volume)
        ((Measure.measurable_rnDeriv ν volume).comp measurable_snd)
    have hsnd : (μ.prod (volume : Measure (Fin d → ℝ))).map Prod.snd = volume := by
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    let f : (Fin d → ℝ) → ℝ :=
      fun y ↦ (ν.rnDeriv volume y).toReal * Real.log (ν.rnDeriv volume y).toReal
    have hf_meas : Measurable f :=
      (Measure.measurable_rnDeriv ν volume).ennreal_toReal.mul
        ((Measure.measurable_rnDeriv ν volume).ennreal_toReal.log)
    have hmap := TauCeti.potentialEnergy_map hf_meas measurable_snd.aemeasurable
      (ν := μ.prod (volume : Measure (Fin d → ℝ)))
    rw [hsnd] at hmap
    rw [hmap]
    exact TauCeti.potentialEnergy_congr_ae (hrn.mono fun z hz ↦ by simp [f, hz])
  · have hnot : ¬ (μ.prod ν ≪ μ.prod (volume : Measure (Fin d → ℝ))) := fun h ↦ hν <| by
      intro s hs
      have h0 : (μ.prod (volume : Measure (Fin d → ℝ))) (Set.univ ×ˢ s) = 0 := by
        rw [Measure.prod_prod, hs, mul_zero]
      have h1 := h h0
      rwa [Measure.prod_prod, measure_univ, one_mul] at h1
    rw [TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hnot,
      TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hν]

/-- Gibbs-tilted variational formula for `relDiffEntropy`: for any reference `m`,
probability measure `ρ`, and potential `f` with `exp ∘ f ∈ L¹(m)` and `f ∈ L¹(ρ)`,
`relDiffEntropy m ρ = (-(∫ x, f x ∂ρ) + log (∫ x, exp (f x) ∂m) : ℝ) - klDiv ρ (m.tilted f)`. -/
theorem relDiffEntropy_eq_sub_klDiv_tilted {X : Type*} [MeasurableSpace X]
    {m ρ : Measure X} [NeZero m] [IsProbabilityMeasure ρ] {f : X → ℝ}
    (hfm : Integrable (fun x ↦ Real.exp (f x)) m) (hfρ : Integrable f ρ) :
    InformationTheory.relDiffEntropy m ρ =
      ((-(∫ x, f x ∂ρ) + Real.log (∫ x, Real.exp (f x) ∂m) : ℝ) : EReal) -
        (klDiv ρ (m.tilted f) : EReal) := by
  have h := TauCeti.klDiv_tilted_eq_boltzmannEntropy hfm hfρ
  simp only [probReal_univ, one_mul, EReal.coe_one] at h
  set I : ℝ := ∫ x, f x ∂ρ
  set Z : ℝ := Real.log (∫ x, Real.exp (f x) ∂m)
  rw [InformationTheory.relDiffEntropy_def]
  induction hB : TauCeti.boltzmannEntropy m ρ using EReal.rec with
  | bot =>
      rw [hB] at h
      simp only [EReal.bot_sub, EReal.bot_add] at h
      exact absurd h (EReal.coe_ennreal_ne_bot _)
  | top =>
      rw [hB] at h
      rw [← EReal.coe_one, EReal.top_sub_coe, EReal.top_add_coe,
        EReal.top_add_coe, EReal.top_sub_coe] at h
      rw [h, EReal.sub_top]
      simp
  | coe b =>
      rw [hB] at h
      have hK : (klDiv ρ (m.tilted f) : EReal) = ((b - I + Z : ℝ) : EReal) := by
        rw [h]
        simp only [← EReal.coe_one, ← EReal.coe_sub, ← EReal.coe_add]
        congr 1
        ring
      rw [hK]
      simp only [← EReal.coe_sub, ← EReal.coe_neg]
      congr 1
      ring

theorem integral_exp_neg_lpVecNormPow :
    ∫ x : Fin d → ℝ, Real.exp (-lpVecNormPow 1 x) = (2 : ℝ) ^ d := by
  have hrew : (fun x : Fin d → ℝ ↦ Real.exp (-lpVecNormPow 1 x)) =
      fun x ↦ ∏ i : Fin d, Real.exp (-|x i|) := by
    funext x
    rw [lpVecNormPow_eq_sum_abs, ← Finset.sum_neg_distrib, Real.exp_sum]
  rw [hrew, integral_fintype_prod_volume_eq_pow (fun t : ℝ ↦ Real.exp (-|t|))]
  have h1 : ∫ x : ℝ, Real.exp (-|x|) = 2 := by
    have hg := TauCeti.integral_abs_rpow_mul_exp_neg_abs_rpow (p := 1) (q := 0)
      zero_lt_one (by norm_num)
    simpa using hg
  rw [h1, Fintype.card_fin]

theorem integrable_exp_neg_lpVecNormPow :
    Integrable (fun x : Fin d → ℝ ↦ Real.exp (-lpVecNormPow 1 x)) volume := by
  have hrew : (fun x : Fin d → ℝ ↦ Real.exp (-lpVecNormPow 1 x)) =
      fun x ↦ ∏ i : Fin d, Real.exp (-|x i|) := by
    funext x
    rw [lpVecNormPow_eq_sum_abs, ← Finset.sum_neg_distrib, Real.exp_sum]
  rw [hrew]
  have h1 : Integrable (fun x : ℝ ↦ Real.exp (-|x|)) volume := by
    have hg := (TauCeti.integrable_abs_rpow_mul_exp_neg_abs_rpow_iff (p := 1) (q := 0)
      zero_lt_one).mpr (by norm_num)
    simpa using hg
  exact Integrable.fintype_prod fun _ ↦ h1

private theorem integrable_lpVecNormPow_one_of_lp {p : ℝ} (hp : 1 ≤ p)
    {ν : Measure (Fin d → ℝ)} (hν : HasLpMoment p ν) :
    Integrable (fun x ↦ lpVecNormPow 1 x) ν := by
  have hνP : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  refine ((hν.integrable_lpVecNormPow).add (integrable_const (d : ℝ))).mono'
    (measurable_lpVecNormPow 1).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (lpVecNormPow_nonneg 1 _)]
  simp only [Pi.add_apply, lpVecNormPow_def]
  have hterm : ∀ i : Fin d, |x i| ^ (1 : ℝ) ≤ |x i| ^ p + 1 := fun i ↦ by
    rw [Real.rpow_one]
    rcases le_or_gt |x i| 1 with hle | hgt
    · linarith [Real.rpow_nonneg (abs_nonneg (x i)) p]
    · have := Real.rpow_le_rpow_of_exponent_le hgt.le hp
      rw [Real.rpow_one] at this
      linarith
  calc ∑ i : Fin d, |x i| ^ (1 : ℝ) ≤ ∑ i : Fin d, (|x i| ^ p + 1) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (∑ i : Fin d, |x i| ^ p) + (d : ℝ) := by simp [Finset.sum_add_distrib]

/-- Every probability measure with finite `p`-moment (`1 ≤ p`) has `diffEnt ν < ⊤`. -/
theorem diffEnt_lt_top_of_hasLpMoment {p : ℝ} (hp : 1 ≤ p)
    {ν : Measure (Fin d → ℝ)} (hν : HasLpMoment p ν) : diffEnt ν < ⊤ := by
  have hνP : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have h1 := integrable_lpVecNormPow_one_of_lp hp hν
  rw [diffEnt_def, relDiffEntropy_eq_sub_klDiv_tilted integrable_exp_neg_lpVecNormPow h1.neg]
  refine (EReal.sub_le_of_le_add (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _))).trans_lt ?_
  exact EReal.coe_lt_top _

/-- **Exact conditional differential entropy identity** for any perturbation kernel with finite
`p`-moment (`1 ≤ p`): `condDiffEnt μ κ = diffEnt (κ ∘ₘ μ) - jointMutualInfo μ κ`. -/
theorem condDiffEnt_eq_diffEnt_sub_mutualInfo {p : ℝ} (hp : 1 ≤ p)
    {μ : Measure (Fin d → ℝ)} {κ : Kernel (Fin d → ℝ) (Fin d → ℝ)}
    [IsProbabilityMeasure μ] (hκ : HasKernelLpMoment p μ κ) :
    condDiffEnt μ κ = diffEnt (κ ∘ₘ μ) - (jointMutualInfo μ κ : EReal) := by
  have hκM : IsMarkovKernel κ := hκ.isMarkovKernel
  have hν : HasLpMoment p (κ ∘ₘ μ) := hκ.hasLpMoment_comp
  have hνP : IsProbabilityMeasure (κ ∘ₘ μ) := hν.isProbabilityMeasure
  let f : (Fin d → ℝ) → ℝ := fun v ↦ -lpVecNormPow 1 v
  let F : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun z ↦ f z.2
  have hf_vol : Integrable (fun v ↦ Real.exp (f v)) volume := integrable_exp_neg_lpVecNormPow
  have hf_ν : Integrable f (κ ∘ₘ μ) := (integrable_lpVecNormPow_one_of_lp hp hν).neg
  have hF_prod : Integrable (fun z ↦ Real.exp (F z)) (μ.prod volume) := by
    simpa [F] using (integrable_const (1 : ℝ)).mul_prod hf_vol
  have hF_comp : Integrable F (μ ⊗ₘ κ) := by
    rw [← Measure.snd_compProd (μ := μ) (κ := κ), Measure.snd] at hf_ν
    exact (integrable_map_measure hf_ν.aestronglyMeasurable
      measurable_snd.aemeasurable).mp hf_ν
  have hI_F : ∫ z, F z ∂(μ ⊗ₘ κ) = ∫ v, f v ∂(κ ∘ₘ μ) := by
    have hsnd : Measure.map Prod.snd (μ ⊗ₘ κ) = κ ∘ₘ μ := by
      change (μ ⊗ₘ κ).snd = κ ∘ₘ μ
      exact Measure.snd_compProd (μ := μ) (κ := κ)
    dsimp only [F]
    rw [← integral_map measurable_snd.aemeasurable (hsnd ▸ hf_ν.aestronglyMeasurable), hsnd]
  have hZ_F : ∫ z, Real.exp (F z) ∂(μ.prod volume) = ∫ v, Real.exp (f v) ∂volume := by
    have h1 : (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ Real.exp (F z)) =
        fun z ↦ (1 : ℝ) * Real.exp (f z.2) := by funext z; simp [F]
    rw [h1, integral_prod_mul (f := fun _ : Fin d → ℝ ↦ (1 : ℝ))
      (g := fun v ↦ Real.exp (f v))]
    simp
  have htilted : (μ.prod volume).tilted F = μ.prod (volume.tilted f) := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    have hmeas : Measurable fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
        ENNReal.ofReal (Real.exp (F z) / ∫ w, Real.exp (F w) ∂(μ.prod volume)) := by
      refine Measurable.ennreal_ofReal (Measurable.div_const ?_ _)
      exact ((measurable_lpVecNormPow 1).comp measurable_snd).neg.exp
    rw [tilted_apply' _ _ (hs.prod ht), ← Measure.prod_restrict s t,
      lintegral_prod _ hmeas.aemeasurable]
    simp only [F, hZ_F, lintegral_const, Measure.restrict_apply_univ,
      ← tilted_apply' _ _ ht, mul_comm]
  have hne0_vol : NeZero (volume : Measure (Fin d → ℝ)) := inferInstance
  have hne0_prod : NeZero (μ.prod (volume : Measure (Fin d → ℝ))) := ⟨by
    intro h0
    have h1 := congrArg (fun m : Measure ((Fin d → ℝ) × (Fin d → ℝ)) ↦
      m (Set.univ ×ˢ Set.univ)) h0
    rw [Measure.prod_prod, measure_univ, one_mul] at h1
    change (volume : Measure (Fin d → ℝ)) Set.univ = 0 at h1
    exact absurd h1 (Measure.measure_univ_ne_zero.mpr hne0_vol.ne)⟩
  have hprob_tilt : IsProbabilityMeasure (volume.tilted f) := isProbabilityMeasure_tilted hf_vol
  rw [condDiffEnt_def, relDiffEntropy_eq_sub_klDiv_tilted hF_prod hF_comp,
    diffEnt_def, relDiffEntropy_eq_sub_klDiv_tilted hf_vol hf_ν,
    hI_F, hZ_F, htilted]
  have hkl : klDiv (μ ⊗ₘ κ) (μ.prod (volume.tilted f)) =
      jointMutualInfo μ κ + klDiv (κ ∘ₘ μ) (volume.tilted f) := by
    have h1 := InformationTheory.klDiv_fst_prod_eq_mutualInfo_add (μ ⊗ₘ κ) (volume.tilted f)
    rwa [Measure.fst_compProd, Measure.snd_compProd, ← jointMutualInfo_def] at h1
  rw [hkl, EReal.coe_ennreal_add]
  set c : ℝ := -(∫ v, f v ∂(κ ∘ₘ μ)) + Real.log (∫ v, Real.exp (f v) ∂volume)
  set i : ℝ≥0∞ := jointMutualInfo μ κ
  set k : ℝ≥0∞ := klDiv (κ ∘ₘ μ) (volume.tilted f)
  rcases eq_or_ne i ⊤ with hi | hi <;> rcases eq_or_ne k ⊤ with hk | hk
  · simp [hi, hk, EReal.sub_top]
  · simp [hi, EReal.sub_top, EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot k)]
  · have hni' : (i : EReal) ≠ ⊥ := EReal.coe_ennreal_ne_bot i
    simp [hk, EReal.add_top_of_ne_bot hni', EReal.sub_top, EReal.bot_sub]
  · have hi' : (i : EReal) = ((i.toReal : ℝ) : EReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hi]
      rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
    have hk' : (k : EReal) = ((k.toReal : ℝ) : EReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hk]
      rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
    rw [hi', hk']
    simp only [← EReal.coe_sub, ← EReal.coe_add]
    congr 1
    ring

/-- Conditional differential entropy never exceeds marginal differential entropy:
`h(V | X) ≤ h(V)` whenever `1 ≤ p` and `κ` has finite `p`-moment. -/
theorem condDiffEnt_le_diffEnt {p : ℝ} (hp : 1 ≤ p)
    {μ : Measure (Fin d → ℝ)} {κ : Kernel (Fin d → ℝ) (Fin d → ℝ)}
    [IsProbabilityMeasure μ] (hκ : HasKernelLpMoment p μ κ) :
    condDiffEnt μ κ ≤ diffEnt (κ ∘ₘ μ) := by
  rw [condDiffEnt_eq_diffEnt_sub_mutualInfo hp hκ]
  exact EReal.sub_le_of_le_add (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _))

end EntropyAndMutualInfo

section ProblemsAndTransforms

variable {d : ℕ}

/-- The `ℓₚ` distance on `ℝᵈ` (`Fin d → ℝ`): `lpVecNorm p (x - v)`. -/
def lpVecDist (p : ℝ) (x v : Fin d → ℝ) : ℝ :=
  lpVecNorm p (x - v)

theorem lpVecDist_def (p : ℝ) (x v : Fin d → ℝ) :
    lpVecDist p x v = lpVecNorm p (x - v) := by
  rw [lpVecDist]

@[simp] theorem lpVecDist_apply (p : ℝ) (x v : Fin d → ℝ) :
    lpVecDist p x v = lpVecNorm p (x - v) := by
  rw [lpVecDist]

/-- Feasible perturbation kernels for A-MEP: `κ ∈ 𝒦ₚ(ℝᵈ)` with
`𝔼_{X,V}[‖x - v‖_p^p] ≤ ζ^p`. -/
def AvgFeasible (μ : Measure (Fin d → ℝ)) (p ζ : ℝ) :
    Set (Kernel (Fin d → ℝ) (Fin d → ℝ)) :=
  {κ | HasKernelLpMoment p μ κ ∧ avgTransportCost p μ κ ≤ ζ ^ p}

theorem avgFeasible_def (μ : Measure (Fin d → ℝ)) (p ζ : ℝ) :
    AvgFeasible μ p ζ = {κ | HasKernelLpMoment p μ κ ∧ avgTransportCost p μ κ ≤ ζ ^ p} := by
  rw [AvgFeasible]

@[simp] theorem mem_avgFeasible_iff {μ : Measure (Fin d → ℝ)} {p ζ : ℝ}
    {κ : Kernel (Fin d → ℝ) (Fin d → ℝ)} :
    κ ∈ AvgFeasible μ p ζ ↔ HasKernelLpMoment p μ κ ∧ avgTransportCost p μ κ ≤ ζ ^ p := by
  rw [AvgFeasible]; rfl

/-- Feasible marginal distributions for W-MEP: `ν ∈ 𝒫ₚ(ℝᵈ)` with `W_p(μ, ν) ≤ ζ`. -/
def WassFeasible (μ : Measure (Fin d → ℝ)) (p ζ : ℝ) : Set (Measure (Fin d → ℝ)) :=
  {ν | HasLpMoment p ν ∧ wpDist p μ ν ≤ ENNReal.ofReal ζ}

theorem wassFeasible_def (μ : Measure (Fin d → ℝ)) (p ζ : ℝ) :
    WassFeasible μ p ζ = {ν | HasLpMoment p ν ∧ wpDist p μ ν ≤ ENNReal.ofReal ζ} := by
  rw [WassFeasible]

@[simp] theorem mem_wassFeasible_iff {μ : Measure (Fin d → ℝ)} {p ζ : ℝ}
    {ν : Measure (Fin d → ℝ)} :
    ν ∈ WassFeasible μ p ζ ↔ HasLpMoment p ν ∧ wpDist p μ ν ≤ ENNReal.ofReal ζ := by
  rw [WassFeasible]; rfl

/-- Feasible perturbation kernels for W-MEP: `κ ∈ 𝒦ₚ(ℝᵈ)` with `W_p(μ, κ ∘ₘ μ) ≤ ζ`. -/
def WassMarginalFeasible (μ : Measure (Fin d → ℝ)) (p ζ : ℝ) :
    Set (Kernel (Fin d → ℝ) (Fin d → ℝ)) :=
  {κ | HasKernelLpMoment p μ κ ∧ wpDist p μ (κ ∘ₘ μ) ≤ ENNReal.ofReal ζ}

theorem wassMarginalFeasible_def (μ : Measure (Fin d → ℝ)) (p ζ : ℝ) :
    WassMarginalFeasible μ p ζ =
      {κ | HasKernelLpMoment p μ κ ∧ wpDist p μ (κ ∘ₘ μ) ≤ ENNReal.ofReal ζ} := by
  rw [WassMarginalFeasible]

@[simp] theorem mem_wassMarginalFeasible_iff {μ : Measure (Fin d → ℝ)} {p ζ : ℝ}
    {κ : Kernel (Fin d → ℝ) (Fin d → ℝ)} :
    κ ∈ WassMarginalFeasible μ p ζ ↔
      HasKernelLpMoment p μ κ ∧ wpDist p μ (κ ∘ₘ μ) ≤ ENNReal.ofReal ζ := by
  rw [WassMarginalFeasible]; rfl

theorem avgFeasible_subset_wassMarginalFeasible {p ζ : ℝ} (hp : 1 ≤ p) (hζ : 0 ≤ ζ)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment p μ) :
    AvgFeasible μ p ζ ⊆ WassMarginalFeasible μ p ζ := by
  intro κ hκ
  have hμP : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hκM : IsMarkovKernel κ := hκ.1.isMarkovKernel
  refine ⟨hκ.1, wpDist_le_of_avgTransportCost_le hp hζ ?_ hκ.2⟩
  exact integrable_lpVecNormPow_sub_of_hasKernelLpMoment (by linarith) hμ hκ.1

/-- Optimal value `A_ζ` of A-MEP. -/
def amapValue (μ : Measure (Fin d → ℝ)) (p ζ : ℝ) : EReal :=
  ⨆ κ ∈ AvgFeasible μ p ζ, condDiffEnt μ κ

theorem amapValue_def (μ : Measure (Fin d → ℝ)) (p ζ : ℝ) :
    amapValue μ p ζ = ⨆ κ ∈ AvgFeasible μ p ζ, condDiffEnt μ κ := by
  rw [amapValue]

/-- Optimal value `W_ζ` of W-MEP over perturbation kernels. -/
def wmepValue (μ : Measure (Fin d → ℝ)) (p ζ : ℝ) : EReal :=
  ⨆ κ ∈ WassMarginalFeasible μ p ζ, condDiffEnt μ κ

theorem wmepValue_def (μ : Measure (Fin d → ℝ)) (p ζ : ℝ) :
    wmepValue μ p ζ = ⨆ κ ∈ WassMarginalFeasible μ p ζ, condDiffEnt μ κ := by
  rw [wmepValue]

/-- Marginal formulation of `W_ζ`: supremum of `diffEnt ν` over `WassFeasible μ p ζ`. -/
def wmepMarginalValue (μ : Measure (Fin d → ℝ)) (p ζ : ℝ) : EReal :=
  ⨆ ν ∈ WassFeasible μ p ζ, diffEnt ν

theorem wmepMarginalValue_def (μ : Measure (Fin d → ℝ)) (p ζ : ℝ) :
    wmepMarginalValue μ p ζ = ⨆ ν ∈ WassFeasible μ p ζ, diffEnt ν := by
  rw [wmepMarginalValue]

theorem wmepValue_eq_wmepMarginalValue {p ζ : ℝ} (hp : 1 ≤ p)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] :
    wmepValue μ p ζ = wmepMarginalValue μ p ζ := by
  rw [wmepValue_def, wmepMarginalValue_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun κ hκ ↦ ?_
    refine (condDiffEnt_le_diffEnt hp hκ.1).trans ?_
    have hν : κ ∘ₘ μ ∈ WassFeasible μ p ζ := ⟨hκ.1.hasLpMoment_comp, hκ.2⟩
    exact le_trans (le_iSup (fun _ : κ ∘ₘ μ ∈ WassFeasible μ p ζ ↦ diffEnt (κ ∘ₘ μ)) hν)
      (le_iSup (fun ν ↦ ⨆ _ : ν ∈ WassFeasible μ p ζ, diffEnt ν) (κ ∘ₘ μ))
  · refine iSup₂_le fun ν hν ↦ ?_
    have hνP : IsProbabilityMeasure ν := hν.1.isProbabilityMeasure
    let κ := Kernel.const (Fin d → ℝ) ν
    have hcomp : κ ∘ₘ μ = ν := by simp [κ]
    have hfeas : κ ∈ WassMarginalFeasible μ p ζ := by
      refine mem_wassMarginalFeasible_iff.mpr ⟨hasKernelLpMoment_iff.mpr ⟨inferInstance, ?_⟩, ?_⟩
      · simpa [hcomp] using hν.1
      · simpa [hcomp] using hν.2
    rw [← condDiffEnt_const μ ν]
    exact le_trans (le_iSup (fun _ : κ ∈ WassMarginalFeasible μ p ζ ↦ condDiffEnt μ κ) hfeas)
      (le_iSup (fun κ' ↦ ⨆ _ : κ' ∈ WassMarginalFeasible μ p ζ, condDiffEnt μ κ') κ)

theorem amapValue_le_wmepValue {p ζ : ℝ} (hp : 1 ≤ p) (hζ : 0 ≤ ζ)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment p μ) :
    amapValue μ p ζ ≤ wmepValue μ p ζ := by
  rw [amapValue_def, wmepValue_def]
  refine iSup₂_le fun κ hκ ↦ ?_
  have hκ' := avgFeasible_subset_wassMarginalFeasible hp hζ hμ hκ
  exact le_trans (le_iSup (fun _ : κ ∈ WassMarginalFeasible μ p ζ ↦ condDiffEnt μ κ) hκ')
    (le_iSup (fun κ' ↦ ⨆ _ : κ' ∈ WassMarginalFeasible μ p ζ, condDiffEnt μ κ') κ)

/-- Transport cost kernel `c_α(x, v) = α * ‖x - v‖_p^p`. -/
def cAlphaCost (p α : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  α * lpVecNormPow p (z.1 - z.2)

theorem cAlphaCost_def (p α : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    cAlphaCost p α z = α * lpVecNormPow p (z.1 - z.2) := by
  rw [cAlphaCost]

@[simp] theorem cAlphaCost_apply (p α : ℝ) (x v : Fin d → ℝ) :
    cAlphaCost p α (x, v) = α * lpVecNormPow p (x - v) := by
  rw [cAlphaCost]

/-- The `c_α`-transform `φ^{c_α}(x) = inf_{v ∈ ℝᵈ} { α ‖x - v‖_p^p - φ(v) }`. -/
def cAlphaTransform (p α : ℝ) (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ⨅ v : Fin d → ℝ, α * lpVecNormPow p (x - v) - φ v

theorem cAlphaTransform_def (p α : ℝ) (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    cAlphaTransform p α φ x = ⨅ v : Fin d → ℝ, α * lpVecNormPow p (x - v) - φ v := by
  rw [cAlphaTransform]

theorem cAlphaTransform_le (p α : ℝ) {φ : (Fin d → ℝ) → ℝ} (x v : Fin d → ℝ)
    (hbdd : BddBelow (Set.range fun u ↦ α * lpVecNormPow p (x - u) - φ u)) :
    cAlphaTransform p α φ x ≤ α * lpVecNormPow p (x - v) - φ v := by
  rw [cAlphaTransform_def]
  exact ciInf_le hbdd v

end ProblemsAndTransforms

end Papers.arxiv_2611_12752
