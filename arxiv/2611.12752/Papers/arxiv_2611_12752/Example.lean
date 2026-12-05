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

public import Papers.arxiv_2611_12752.Discrete
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.InformationTheory.KullbackLeibler.Tilted
import TauCeti.MeasureTheory.Integral.Gamma

/-!
# Symmetric Two-Point Example

Formalization of `sections/example.tex` from `arXiv:2611.12752v1`:
for `p = 2` on `ℝ` (`Fin 1 → ℝ`) with symmetric nominal `P_X = (1/2) δ_{-a} + (1/2) δ_a` (`a > 0`):
- exact A-MEP optimal Gaussian mixture and optimal value `(1/2) log(2π e ζ²)`;
- reflection symmetry and symmetrization invariance of `W₂²` and `h`, reducing W-MEP to
  `∫ (|v| - a)² dν ≤ ζ²` over symmetric `ν ∈ 𝒫₂(ℝ)`;
- explicit Gibbs solution `p_V^W(v) = Z(α⋆)⁻¹ exp(-α⋆(|v| - a)²)`, partition function
  `Z(α) = √(π/α)(1 + erf(a√α))`, existence of the active multiplier `α⋆ > 0`, exact value
  `W_ζ = log Z(α⋆) + α⋆ ζ²`, and strict entropy gap `Δ_ζ = W_ζ - A_ζ > 0`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real InformationTheory Set Finset
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2611_12752

section TwoPointSetup

/-- Support points `{-a, a}` in `Fin 1 → ℝ`. -/
def twoPointPoints (a : ℝ) : Fin 2 → (Fin 1 → ℝ) :=
  ![fun _ ↦ -a, fun _ ↦ a]

theorem twoPointPoints_def (a : ℝ) :
    twoPointPoints a = ![fun _ ↦ -a, fun _ ↦ a] := by
  rw [twoPointPoints]

@[simp] theorem twoPointPoints_zero (a : ℝ) :
    twoPointPoints a 0 = fun _ ↦ -a := by
  rw [twoPointPoints_def]; rfl

@[simp] theorem twoPointPoints_one (a : ℝ) :
    twoPointPoints a 1 = fun _ ↦ a := by
  rw [twoPointPoints_def]; rfl

theorem twoPointPoints_injective {a : ℝ} (ha : a ≠ 0) :
    Function.Injective (twoPointPoints a) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · have h := congrFun hij 0
    rw [twoPointPoints_def] at h
    simp at h
    exact absurd (by linarith) ha
  · have h := congrFun hij 0
    rw [twoPointPoints_def] at h
    simp at h
    exact absurd (by linarith) ha
  · rfl

/-- Equal probability weights `(1/2, 1/2)`. -/
def twoPointWeights : Fin 2 → ℝ :=
  ![1 / 2, 1 / 2]

theorem twoPointWeights_def :
    twoPointWeights = ![1 / 2, 1 / 2] := by
  rw [twoPointWeights]

@[simp] theorem twoPointWeights_apply (i : Fin 2) :
    twoPointWeights i = 1 / 2 := by
  fin_cases i <;> rw [twoPointWeights_def] <;> rfl

theorem twoPointWeights_pos (i : Fin 2) : 0 < twoPointWeights i := by
  rw [twoPointWeights_apply]
  norm_num

theorem twoPointWeights_sum : ∑ i : Fin 2, twoPointWeights i = 1 := by
  simp

/-- Symmetric two-point nominal law `P_X = (1/2) δ_{-a} + (1/2) δ_a` on `Fin 1 → ℝ`. -/
def twoPointNominal (a : ℝ) : Measure (Fin 1 → ℝ) :=
  discreteNominal (twoPointPoints a) twoPointWeights

theorem twoPointNominal_def (a : ℝ) :
    twoPointNominal a = discreteNominal (twoPointPoints a) twoPointWeights := by
  rw [twoPointNominal]

theorem twoPointNominal_eq_add (a : ℝ) :
    twoPointNominal a =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ : Fin 1 ↦ -a) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ : Fin 1 ↦ a) := by
  rw [twoPointNominal_def, discreteNominal_def, Fin.sum_univ_two, twoPointPoints_zero,
    twoPointPoints_one, twoPointWeights_apply, twoPointWeights_apply,
    ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

theorem twoPointNominal_isProbabilityMeasure (a : ℝ) :
    IsProbabilityMeasure (twoPointNominal a) :=
  discreteNominal_isProbabilityMeasure (twoPointPoints a)
    (fun i ↦ (twoPointWeights_pos i).le) twoPointWeights_sum

theorem twoPointNominal_hasLpMoment {p : ℝ} (hp : 0 ≤ p) (a : ℝ) :
    HasLpMoment p (twoPointNominal a) :=
  discreteNominal_hasLpMoment hp (twoPointPoints a)
    (fun i ↦ (twoPointWeights_pos i).le) twoPointWeights_sum

/-- **A-MEP solution for the symmetric two-point nominal distribution**:
`A_ζ = (1/2) log(2π e ζ²)` and the optimal conditional law is the Gaussian kernel
`κ_A(±a) = 𝒩(±a, ζ²)` inducing `(1/2) 𝒩(-a, ζ²) + (1/2) 𝒩(a, ζ²)`. -/
theorem twoPoint_amep_optimal (a : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    let μ := twoPointNominal a
    let κA := gaussianNoiseKernel 1 ζ
    amapValue μ 2 ζ =
        (((1 / 2 : ℝ) * Real.log (2 * π * Real.exp 1 * ζ ^ 2) : ℝ) : EReal) ∧
      κA ∈ AvgFeasible μ 2 ζ ∧
      condDiffEnt μ κA = amapValue μ 2 ζ ∧
      κA ∘ₘ μ =
        (1 / 2 : ℝ≥0∞) • κA (fun _ ↦ -a) + (1 / 2 : ℝ≥0∞) • κA (fun _ ↦ a) := by
  intro μ κA
  have hμ_mom : HasLpMoment 2 μ := twoPointNominal_hasLpMoment (by norm_num) a
  obtain ⟨hval, hfeas, hcond, _⟩ := amep_l2_optimal (d := 1) hζ hμ_mom
  have hlog : ((1 : ℝ) / 2 + (1 : ℝ) * Real.log (Real.sqrt (2 * π / 1) * ζ)) =
      (1 / 2 : ℝ) * Real.log (2 * π * Real.exp 1 * ζ ^ 2) := by
    have hpos1 : 0 < 2 * π * ζ ^ 2 := by positivity
    have hsqrt : Real.sqrt (2 * π / 1) * ζ = Real.sqrt (2 * π * ζ ^ 2) := by
      rw [div_one]
      conv_lhs => rw [← Real.sqrt_sq hζ.le]
      rw [← Real.sqrt_mul (by positivity)]
    rw [one_mul, hsqrt, Real.log_sqrt hpos1.le]
    have hexp : Real.log (2 * π * Real.exp 1 * ζ ^ 2) =
        Real.log (2 * π * ζ ^ 2) + 1 := by
      rw [show 2 * π * Real.exp 1 * ζ ^ 2 = (2 * π * ζ ^ 2) * Real.exp 1 by ring,
        Real.log_mul hpos1.ne' (Real.exp_ne_zero 1), Real.log_exp]
    linarith
  have hval' : amapValue μ 2 ζ =
      (((1 / 2 : ℝ) * Real.log (2 * π * Real.exp 1 * ζ ^ 2) : ℝ) : EReal) := by
    rw [hval]
    congr 1
    exact_mod_cast hlog
  have hcomp : κA ∘ₘ μ =
      (1 / 2 : ℝ≥0∞) • κA (fun _ ↦ -a) + (1 / 2 : ℝ≥0∞) • κA (fun _ ↦ a) := by
    have _ : IsMarkovKernel κA := (mem_avgFeasible_iff.mp hfeas).1.isMarkovKernel
    rw [show μ = discreteNominal (twoPointPoints a) twoPointWeights from rfl,
      discreteNominal_comp (fun i ↦ (twoPointWeights_pos i).le) twoPointWeights_sum κA,
      Fin.sum_univ_two, twoPointPoints_zero, twoPointPoints_one,
      twoPointWeights_apply, twoPointWeights_apply,
      ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  exact ⟨hval', hfeas, hcond, hcomp⟩

end TwoPointSetup

section Symmetrization

/-- Reflection pushforward `ν ∘ (-·)⁻¹` on `Fin 1 → ℝ`. -/
def reflectMeasure (ν : Measure (Fin 1 → ℝ)) : Measure (Fin 1 → ℝ) :=
  ν.map (fun v ↦ -v)

theorem reflectMeasure_def (ν : Measure (Fin 1 → ℝ)) :
    reflectMeasure ν = ν.map (fun v ↦ -v) := by
  rw [reflectMeasure]

@[simp] theorem reflectMeasure_involutive (ν : Measure (Fin 1 → ℝ)) :
    reflectMeasure (reflectMeasure ν) = ν := by
  rw [reflectMeasure_def, reflectMeasure_def, Measure.map_map measurable_neg measurable_neg]
  simp

theorem reflectMeasure_isProbabilityMeasure (ν : Measure (Fin 1 → ℝ))
    [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (reflectMeasure ν) :=
  ⟨by rw [reflectMeasure_def, Measure.map_apply measurable_neg MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

theorem reflectMeasure_twoPointNominal (a : ℝ) :
    reflectMeasure (twoPointNominal a) = twoPointNominal a := by
  rw [reflectMeasure_def, twoPointNominal_eq_add,
    Measure.map_add _ _ measurable_neg,
    Measure.map_smul _ measurable_neg.aemeasurable,
    Measure.map_smul _ measurable_neg.aemeasurable,
    Measure.map_dirac' measurable_neg (fun _ : Fin 1 ↦ -a),
    Measure.map_dirac' measurable_neg (fun _ : Fin 1 ↦ a)]
  have h1 : (-(fun _ : Fin 1 ↦ -a)) = (fun _ : Fin 1 ↦ a) := funext fun _ ↦ neg_neg a
  have h2 : (-(fun _ : Fin 1 ↦ a)) = (fun _ : Fin 1 ↦ -a) := rfl
  rw [h1, h2, add_comm]

theorem hasLpMoment_reflectMeasure {p : ℝ} {ν : Measure (Fin 1 → ℝ)} :
    HasLpMoment p (reflectMeasure ν) ↔ HasLpMoment p ν := by
  constructor
  · intro h
    have hνP : IsProbabilityMeasure (reflectMeasure ν) := h.isProbabilityMeasure
    have hP : IsProbabilityMeasure ν := by
      rw [← reflectMeasure_involutive ν]
      exact reflectMeasure_isProbabilityMeasure (reflectMeasure ν)
    refine hasLpMoment_iff.mpr ⟨hP, ?_⟩
    have hi := h.integrable_lpVecNormPow
    rw [reflectMeasure_def, integrable_map_measure
      (measurable_lpVecNormPow p).aestronglyMeasurable measurable_neg.aemeasurable] at hi
    simpa [Function.comp_def, lpVecNormPow_neg] using hi
  · intro h
    have hνP := h.isProbabilityMeasure
    have hP := reflectMeasure_isProbabilityMeasure ν
    refine hasLpMoment_iff.mpr ⟨hP, ?_⟩
    rw [reflectMeasure_def, integrable_map_measure
      (measurable_lpVecNormPow p).aestronglyMeasurable measurable_neg.aemeasurable]
    simpa [Function.comp_def, lpVecNormPow_neg] using h.integrable_lpVecNormPow

/-- Reflection invariance of differential entropy: `h(ν ∘ (-·)⁻¹) = h(ν)`. -/
theorem diffEnt_reflectMeasure {p : ℝ} (hp : 1 ≤ p) {ν : Measure (Fin 1 → ℝ)}
    (hν : HasLpMoment p ν) :
    diffEnt (reflectMeasure ν) = diffEnt ν := by
  have hνP := hν.isProbabilityMeasure
  have hrP := reflectMeasure_isProbabilityMeasure ν
  have hν_one : Integrable (fun v : Fin 1 → ℝ ↦ lpVecNormPow 1 v) ν := by
    have hle : ∀ v : Fin 1 → ℝ, lpVecNormPow 1 v ≤ lpVecNormPow p v + 1 := fun v ↦ by
      rw [lpVecNormPow_apply, lpVecNormPow_apply, Fin.sum_univ_one, Fin.sum_univ_one,
        Real.rpow_one]
      rcases le_or_gt |v 0| 1 with h1 | h1
      · linarith [Real.rpow_nonneg (abs_nonneg (v 0)) p]
      · have := Real.rpow_le_rpow_of_exponent_le h1.le hp
        rw [Real.rpow_one] at this
        linarith
    refine ((hν.integrable_lpVecNormPow).add (integrable_const (1 : ℝ))).mono'
      (measurable_lpVecNormPow 1).aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
    rw [Real.norm_of_nonneg (lpVecNormPow_nonneg 1 _)]
    exact hle v
  let e : (Fin 1 → ℝ) ≃ᵐ (Fin 1 → ℝ) := MeasurableEquiv.neg (Fin 1 → ℝ)
  have href : reflectMeasure ν = ν.map e := rfl
  let f : (Fin 1 → ℝ) → ℝ := fun v ↦ -lpVecNormPow 1 v
  have hf_vol : Integrable (fun v ↦ Real.exp (f v)) volume := integrable_exp_neg_lpVecNormPow
  have hf_ν : Integrable f ν := hν_one.neg
  have hf_r : Integrable f (ν.map e) := by
    refine (integrable_map_measure (g := f) ?_ e.measurable.aemeasurable).mpr ?_
    · exact (measurable_lpVecNormPow 1).neg.aestronglyMeasurable
    · exact hf_ν.congr (ae_of_all _ fun v ↦ by simp [f, e])
  have hI : ∫ v, f v ∂(ν.map ⇑e) = ∫ v, f v ∂ν := by
    rw [MeasureTheory.integral_map e.measurable.aemeasurable hf_r.aestronglyMeasurable]
    simp [f, e]
  have htilt : (volume.tilted f).map e = volume.tilted f := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply e.measurable hs, tilted_apply' _ _ (e.measurable hs),
      tilted_apply' _ _ hs]
    have hmp := MeasureTheory.Measure.measurePreserving_neg (volume : Measure (Fin 1 → ℝ))
    have h1 := hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding
      (fun y ↦ ENNReal.ofReal (Real.exp (f y) / ∫ w, Real.exp (f w) ∂volume)) s
    simpa [f, e, lpVecNormPow_neg] using h1
  rw [href, diffEnt_def, diffEnt_def,
    relDiffEntropy_eq_sub_klDiv_tilted hf_vol hf_r,
    relDiffEntropy_eq_sub_klDiv_tilted hf_vol hf_ν, hI]
  conv_lhs => rw [← htilt]
  rw [klDiv_map_measurableEquiv e ν (volume.tilted f)]

theorem wpDist_reflectMeasure {p : ℝ} (hp : 1 ≤ p) (a : ℝ)
    {ν : Measure (Fin 1 → ℝ)} [IsProbabilityMeasure ν] :
    wpDist p (twoPointNominal a) (reflectMeasure ν) = wpDist p (twoPointNominal a) ν := by
  have hp0 : 0 < p := by linarith
  have hμP := twoPointNominal_isProbabilityMeasure a
  have hrP := reflectMeasure_isProbabilityMeasure ν
  have hsym_aux : ∀ (ν₁ ν₂ : Measure (Fin 1 → ℝ)),
      [IsProbabilityMeasure ν₁] → [IsProbabilityMeasure ν₂] →
      wpDist p (reflectMeasure ν₁) (reflectMeasure ν₂) ≤ wpDist p ν₁ ν₂ := by
    intro ν₁ ν₂ _ _
    obtain ⟨γ, hγ, hγ_opt⟩ := exists_optimal_coupling_fin hp (μ := ν₁) (ν := ν₂)
    let negProd : (Fin 1 → ℝ) × (Fin 1 → ℝ) → (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
      fun z ↦ (-z.1, -z.2)
    have hmeas : Measurable negProd := measurable_fst.neg.prodMk measurable_snd.neg
    have hγ' : TauCeti.IsCoupling (γ.map negProd) (reflectMeasure ν₁) (reflectMeasure ν₂) := by
      constructor
      · rw [Measure.fst, Measure.map_map measurable_fst hmeas]
        change γ.map (Neg.neg ∘ Prod.fst) = ν₁.map Neg.neg
        rw [← Measure.map_map measurable_neg measurable_fst, ← Measure.fst, hγ.fst_eq]
      · rw [Measure.snd, Measure.map_map measurable_snd hmeas]
        change γ.map (Neg.neg ∘ Prod.snd) = ν₂.map Neg.neg
        rw [← Measure.map_map measurable_neg measurable_snd, ← Measure.snd, hγ.snd_eq]
    have hcost_eq : ∫⁻ z, ENNReal.ofReal (lpVecNormPow p (z.1 - z.2)) ∂(γ.map negProd) =
        ∫⁻ z, ENNReal.ofReal (lpVecNormPow p (z.1 - z.2)) ∂γ := by
      have hm : Measurable (fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
          ENNReal.ofReal (lpVecNormPow p (z.1 - z.2))) :=
        ((measurable_lpVecNormPow p).comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
      rw [lintegral_map hm hmeas]
      refine lintegral_congr fun z ↦ ?_
      dsimp only [negProd]
      rw [show (-z.1 - -z.2) = -(z.1 - z.2) by abel, lpVecNormPow_neg]
    have hle : wpDist p (reflectMeasure ν₁) (reflectMeasure ν₂) ^ p ≤ wpDist p ν₁ ν₂ ^ p := by
      rw [wpDist_rpow_eq_transportCost hp, ← hγ_opt, ← hcost_eq]
      exact TauCeti.transportCost_le_lintegral hγ' _
    exact (ENNReal.rpow_le_rpow_iff hp0).mp hle
  refine le_antisymm ?_ ?_
  · have h1 := hsym_aux (twoPointNominal a) ν
    rwa [reflectMeasure_twoPointNominal] at h1
  · have h1 := hsym_aux (twoPointNominal a) (reflectMeasure ν)
    rwa [reflectMeasure_twoPointNominal, reflectMeasure_involutive] at h1

/-- Symmetrized mixture `(1/2) ν + (1/2) (ν ∘ (-·)⁻¹)`. -/
def symmetrizeMeasure (ν : Measure (Fin 1 → ℝ)) : Measure (Fin 1 → ℝ) :=
  (1 / 2 : ℝ≥0∞) • ν + (1 / 2 : ℝ≥0∞) • reflectMeasure ν

theorem symmetrizeMeasure_def (ν : Measure (Fin 1 → ℝ)) :
    symmetrizeMeasure ν = (1 / 2 : ℝ≥0∞) • ν + (1 / 2 : ℝ≥0∞) • reflectMeasure ν := by
  rw [symmetrizeMeasure]

theorem reflectMeasure_symmetrizeMeasure (ν : Measure (Fin 1 → ℝ)) :
    reflectMeasure (symmetrizeMeasure ν) = symmetrizeMeasure ν := by
  rw [symmetrizeMeasure_def, reflectMeasure_def,
    Measure.map_add _ _ measurable_neg,
    Measure.map_smul _ measurable_neg.aemeasurable,
    Measure.map_smul _ measurable_neg.aemeasurable,
    ← reflectMeasure_def, ← reflectMeasure_def,
    reflectMeasure_involutive, add_comm]

theorem symmetrizeMeasure_isProbabilityMeasure (ν : Measure (Fin 1 → ℝ))
    [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (symmetrizeMeasure ν) := by
  have hrP := reflectMeasure_isProbabilityMeasure ν
  refine ⟨?_⟩
  simp [symmetrizeMeasure_def, one_div, ENNReal.inv_two_add_inv_two]

theorem symmetrizeMeasure_hasLpMoment {p : ℝ} {ν : Measure (Fin 1 → ℝ)}
    (hν : HasLpMoment p ν) :
    HasLpMoment p (symmetrizeMeasure ν) := by
  have hνP := hν.isProbabilityMeasure
  have hP := symmetrizeMeasure_isProbabilityMeasure ν
  have hr := hasLpMoment_reflectMeasure.mpr hν
  refine hasLpMoment_iff.mpr ⟨hP, ?_⟩
  rw [symmetrizeMeasure_def]
  have htop : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  exact (hν.integrable_lpVecNormPow.smul_measure htop).add_measure
    (hr.integrable_lpVecNormPow.smul_measure htop)

theorem symmetrizeMeasure_mem_wassFeasible {ζ : ℝ} (_hζ : 0 ≤ ζ) (a : ℝ)
    {ν : Measure (Fin 1 → ℝ)} (hν : ν ∈ WassFeasible (twoPointNominal a) 2 ζ) :
    symmetrizeMeasure ν ∈ WassFeasible (twoPointNominal a) 2 ζ := by
  obtain ⟨hν_mom, hν_w⟩ := mem_wassFeasible_iff.mp hν
  have hμP := twoPointNominal_isProbabilityMeasure a
  have hνP := hν_mom.isProbabilityMeasure
  have hr_mom := hasLpMoment_reflectMeasure.mpr hν_mom
  have hrP := hr_mom.isProbabilityMeasure
  have hsym_mom := symmetrizeMeasure_hasLpMoment hν_mom
  have hsymP := hsym_mom.isProbabilityMeasure
  refine mem_wassFeasible_iff.mpr ⟨hsym_mom, ?_⟩
  obtain ⟨γ₁, hγ₁, hγ₁_opt⟩ := exists_optimal_coupling_fin (p := 2) (by norm_num)
    (μ := twoPointNominal a) (ν := ν)
  obtain ⟨γ₂, hγ₂, hγ₂_opt⟩ := exists_optimal_coupling_fin (p := 2) (by norm_num)
    (μ := twoPointNominal a) (ν := reflectMeasure ν)
  let γ : Measure ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
    (1 / 2 : ℝ≥0∞) • γ₁ + (1 / 2 : ℝ≥0∞) • γ₂
  have hγ : TauCeti.IsCoupling γ (twoPointNominal a) (symmetrizeMeasure ν) := by
    constructor
    · rw [Measure.fst, Measure.map_add _ _ measurable_fst,
        Measure.map_smul _ measurable_fst.aemeasurable,
        Measure.map_smul _ measurable_fst.aemeasurable,
        ← Measure.fst, ← Measure.fst,
        hγ₁.fst_eq, hγ₂.fst_eq, ← add_smul, one_div, ENNReal.inv_two_add_inv_two, one_smul]
    · rw [Measure.snd, Measure.map_add _ _ measurable_snd,
        Measure.map_smul _ measurable_snd.aemeasurable,
        Measure.map_smul _ measurable_snd.aemeasurable,
        ← Measure.snd, ← Measure.snd,
        hγ₁.snd_eq, hγ₂.snd_eq, symmetrizeMeasure_def]
  have hr_w : wpDist 2 (twoPointNominal a) (reflectMeasure ν) ≤ ENNReal.ofReal ζ := by
    rw [wpDist_reflectMeasure (by norm_num) a]
    exact hν_w
  have hsq₁ : wpDist 2 (twoPointNominal a) ν ^ (2 : ℝ) ≤ ENNReal.ofReal ζ ^ (2 : ℝ) :=
    ENNReal.rpow_le_rpow hν_w (by norm_num)
  have hsq₂ : wpDist 2 (twoPointNominal a) (reflectMeasure ν) ^ (2 : ℝ) ≤
      ENNReal.ofReal ζ ^ (2 : ℝ) :=
    ENNReal.rpow_le_rpow hr_w (by norm_num)
  have hsq_sym : wpDist 2 (twoPointNominal a) (symmetrizeMeasure ν) ^ (2 : ℝ) ≤
      ENNReal.ofReal ζ ^ (2 : ℝ) := by
    rw [wpDist_rpow_eq_transportCost (by norm_num)]
    refine (TauCeti.transportCost_le_lintegral hγ _).trans ?_
    have hmeas : Measurable (fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        ENNReal.ofReal (lpVecNormPow 2 (z.1 - z.2))) :=
      ((measurable_lpVecNormPow 2).comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
    dsimp only [γ]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      smul_eq_mul, smul_eq_mul, hγ₁_opt, hγ₂_opt]
    calc (1 / 2 : ℝ≥0∞) * wpDist 2 (twoPointNominal a) ν ^ (2 : ℝ) +
          (1 / 2 : ℝ≥0∞) * wpDist 2 (twoPointNominal a) (reflectMeasure ν) ^ (2 : ℝ)
        ≤ (1 / 2 : ℝ≥0∞) * ENNReal.ofReal ζ ^ (2 : ℝ) +
            (1 / 2 : ℝ≥0∞) * ENNReal.ofReal ζ ^ (2 : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hsq₁ zero_le)
            (mul_le_mul_of_nonneg_left hsq₂ zero_le)
      _ = ((1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞)) * ENNReal.ofReal ζ ^ (2 : ℝ) := (add_mul _ _ _).symm
      _ = ENNReal.ofReal ζ ^ (2 : ℝ) := by rw [one_div, ENNReal.inv_two_add_inv_two, one_mul]
  exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp hsq_sym

/-- Symmetrization does not decrease differential entropy (`h(ν) ≤ h((ν + ν ∘ (-·)⁻¹)/2)`). -/
theorem diffEnt_le_diffEnt_symmetrize {ν : Measure (Fin 1 → ℝ)} (hν : HasLpMoment 2 ν) :
    diffEnt ν ≤ diffEnt (symmetrizeMeasure ν) := by
  let x₂ : Fin 2 → (Fin 1 → ℝ) := ![fun _ ↦ 0, fun _ ↦ 1]
  have hx₂ : Function.Injective x₂ := by
    intro i j hij
    have h01 := congrFun hij 0
    fin_cases i <;> fin_cases j <;> simp [x₂] at h01 ⊢
  let P₂ : Fin 2 → Measure (Fin 1 → ℝ) := ![ν, reflectMeasure ν]
  let μ₂ := discreteNominal x₂ twoPointWeights
  let κ₂ := discreteCondKernel x₂ P₂
  have hμ₂P := discreteNominal_isProbabilityMeasure x₂
    (fun i ↦ (twoPointWeights_pos i).le) twoPointWeights_sum
  have hP₂_mom : ∀ i, HasLpMoment 2 (P₂ i) := fun i ↦ by
    fin_cases i
    · exact hν
    · exact hasLpMoment_reflectMeasure.mpr hν
  have hP₂_prob : ∀ i, IsProbabilityMeasure (P₂ i) := fun i ↦ (hP₂_mom i).isProbabilityMeasure
  have _ : IsMarkovKernel κ₂ := isMarkovKernel_discreteCondKernel x₂ P₂
  have hκ₂_mom : HasKernelLpMoment 2 μ₂ κ₂ :=
    (discreteNominal_hasKernelLpMoment_iff (by norm_num) twoPointWeights_pos
      twoPointWeights_sum).mpr fun i ↦ by
      simpa [κ₂, discreteCondKernel_apply_of_injective hx₂ P₂ i] using hP₂_mom i
  have hcomp : κ₂ ∘ₘ μ₂ = symmetrizeMeasure ν := by
    rw [discreteNominal_comp (fun i ↦ (twoPointWeights_pos i).le) twoPointWeights_sum κ₂,
      Fin.sum_univ_two, discreteCondKernel_apply_of_injective hx₂ P₂ 0,
      discreteCondKernel_apply_of_injective hx₂ P₂ 1, twoPointWeights_apply,
      twoPointWeights_apply, symmetrizeMeasure_def]
    simp [P₂]
  have hcond_eq : condDiffEnt μ₂ κ₂ = diffEnt ν := by
    rw [discreteNominal_condDiffEnt (by norm_num) twoPointWeights_pos twoPointWeights_sum hκ₂_mom,
      Fin.sum_univ_two, discreteCondKernel_apply_of_injective hx₂ P₂ 0,
      discreteCondKernel_apply_of_injective hx₂ P₂ 1, twoPointWeights_apply,
      twoPointWeights_apply]
    have hP0 : P₂ 0 = ν := rfl
    have hP1 : P₂ 1 = reflectMeasure ν := rfl
    rw [hP0, hP1, diffEnt_reflectMeasure (by norm_num) hν]
    have hhalf : ((1 / 2 : ℝ) : EReal) * diffEnt ν + ((1 / 2 : ℝ) : EReal) * diffEnt ν =
        diffEnt ν := by
      induction h : diffEnt ν using EReal.rec with
      | bot =>
        have hpos : (0 : ℝ) < 1 / 2 := by norm_num
        rw [EReal.coe_mul_bot_of_pos hpos, EReal.bot_add]
      | top =>
        have hpos : (0 : ℝ) < 1 / 2 := by norm_num
        rw [EReal.coe_mul_top_of_pos hpos]
        rfl
      | coe r =>
        rw [← EReal.coe_mul, ← EReal.coe_add]
        congr 1
        ring
    exact hhalf
  have hle := condDiffEnt_le_diffEnt (by norm_num : (1 : ℝ) ≤ 2) hκ₂_mom
  rwa [hcond_eq, hcomp] at hle

end Symmetrization

section SymmetricReduction

private theorem twoPoint_cost_ineq {a : ℝ} (ha : 0 ≤ a) (v : ℝ) :
    (|v| - a) ^ 2 ≤ (a - v) ^ 2 ∧ (|v| - a) ^ 2 ≤ (-a - v) ^ 2 := by
  rcases abs_cases v with ⟨hv, h0⟩ | ⟨hv, h0⟩
  · rw [hv]
    refine ⟨by rw [show (a - v) ^ 2 = (v - a) ^ 2 by ring], ?_⟩
    nlinarith [mul_nonneg ha h0]
  · rw [hv]
    refine ⟨?_, by rw [show (-a - v) ^ 2 = (-v - a) ^ 2 by ring]⟩
    nlinarith [mul_nonneg ha (neg_nonneg.mpr h0.le)]

private lemma integrable_abs_sub_sq_fin1 (a : ℝ) {ν : Measure (Fin 1 → ℝ)}
    (hν : HasLpMoment 2 ν) :
    Integrable (fun v : Fin 1 → ℝ ↦ (|v 0| - a) ^ 2) ν := by
  have _ := hν.isProbabilityMeasure
  have h1 : Integrable (fun v : Fin 1 → ℝ ↦ 2 * (v 0 ^ 2 + a ^ 2)) ν := by
    have hlp : Integrable (fun v : Fin 1 → ℝ ↦ v 0 ^ 2) ν := by
      simpa [lpVecNormPow_apply, Fin.sum_univ_one] using hν.integrable_lpVecNormPow
    exact (hlp.add (integrable_const (a ^ 2 : ℝ))).const_mul 2
  refine h1.mono' (((continuous_abs.comp (continuous_apply 0)).sub continuous_const).pow
    2).stronglyMeasurable.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_abs (v 0), sq_nonneg (|v 0| + a)]

/-- Lower bound `∫ (|v 0| - a)² dν ≤ W₂²(P_X, ν)` for any `a ≥ 0` and `ν ∈ 𝒫₂(ℝ)`. -/
theorem wpDist_sq_twoPoint_ge {a : ℝ} (ha : 0 ≤ a) {ν : Measure (Fin 1 → ℝ)}
    (hν : HasLpMoment 2 ν) :
    ENNReal.ofReal (∫ v, (|v 0| - a) ^ 2 ∂ν) ≤ wpDist 2 (twoPointNominal a) ν ^ (2 : ℝ) := by
  have hμP := twoPointNominal_isProbabilityMeasure a
  have hνP := hν.isProbabilityMeasure
  obtain ⟨γ, hγ, hγ_opt⟩ := exists_optimal_coupling_fin (p := 2) (by norm_num)
    (μ := twoPointNominal a) (ν := ν)
  have hγP := hγ.isProbabilityMeasure
  let S : Set (Fin 1 → ℝ) := {x | x 0 = -a ∨ x 0 = a}
  have hS_meas : MeasurableSet S :=
    (isClosed_singleton.measurableSet.preimage (measurable_pi_apply 0)).union
      (isClosed_singleton.measurableSet.preimage (measurable_pi_apply 0))
  have hμS : twoPointNominal a Sᶜ = 0 := by
    rw [twoPointNominal_eq_add, FunLike.coe_add, Pi.add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ hS_meas.compl,
      Measure.dirac_apply' _ hS_meas.compl]
    have hm1 : (fun _ : Fin 1 ↦ -a) ∈ S := Or.inl rfl
    have hm2 : (fun _ : Fin 1 ↦ a) ∈ S := Or.inr rfl
    simp [hm1, hm2]
  have hγ_ae : ∀ᵐ z ∂γ, z.1 ∈ S := by
    rw [ae_iff]
    have hpre : {z : (Fin 1 → ℝ) × (Fin 1 → ℝ) | z.1 ∉ S} = Prod.fst ⁻¹' Sᶜ := rfl
    rw [hpre, ← Measure.map_apply measurable_fst hS_meas.compl, ← Measure.fst, hγ.fst_eq]
    exact hμS
  have hint_rhs : Integrable (fun v : Fin 1 → ℝ ↦ (|v 0| - a) ^ 2) ν :=
    integrable_abs_sub_sq_fin1 a hν
  have hmap_snd : γ.map Prod.snd = ν := hγ.snd_eq
  have hint_snd : Integrable (fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (|z.2 0| - a) ^ 2) γ :=
    (integrable_map_measure (μ := γ) (f := Prod.snd)
      (g := fun v : Fin 1 → ℝ ↦ (|v 0| - a) ^ 2)
      (by rw [hmap_snd]; exact hint_rhs.aestronglyMeasurable)
      measurable_snd.aemeasurable).mp (by rw [hmap_snd]; exact hint_rhs)
  have h_eq_snd : ∫ v, (|v 0| - a) ^ 2 ∂ν = ∫ z, (|z.2 0| - a) ^ 2 ∂γ := by
    have hmap := MeasureTheory.integral_map (μ := γ) measurable_snd.aemeasurable
      (by rw [hmap_snd]; exact hint_rhs.aestronglyMeasurable)
    rw [hmap_snd] at hmap
    exact hmap
  have h_lint_le : ∫⁻ z, ENNReal.ofReal ((|z.2 0| - a) ^ 2) ∂γ ≤
      ∫⁻ z, ENNReal.ofReal (lpVecNormPow 2 (z.1 - z.2)) ∂γ := by
    refine lintegral_mono_ae (hγ_ae.mono fun z hz ↦ ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    rw [lpVecNormPow_apply, Fin.sum_univ_one]
    simp only [Real.rpow_two, sq_abs]
    rcases hz with hneg | hpos
    · rw [Pi.sub_apply, hneg]
      exact (twoPoint_cost_ineq ha (z.2 0)).2
    · rw [Pi.sub_apply, hpos]
      exact (twoPoint_cost_ineq ha (z.2 0)).1
  rw [← hγ_opt, h_eq_snd,
    ofReal_integral_eq_lintegral_ofReal hint_snd (ae_of_all _ fun z ↦ sq_nonneg _)]
  exact h_lint_le

/-- Exact 1D transport cost for any symmetric `ν ∈ 𝒫₂(ℝ)`:
`W₂²(P_X, ν) = ∫ (|v 0| - a)² dν` (`sections/example.tex`). -/
theorem wpDist_sq_twoPoint_eq_of_symmetric {a : ℝ} (ha : 0 ≤ a)
    {ν : Measure (Fin 1 → ℝ)} (hν : HasLpMoment 2 ν) (hsym : reflectMeasure ν = ν) :
    wpDist 2 (twoPointNominal a) ν ^ (2 : ℝ) = ENNReal.ofReal (∫ v, (|v 0| - a) ^ 2 ∂ν) := by
  have hμP := twoPointNominal_isProbabilityMeasure a
  have hνP := hν.isProbabilityMeasure
  refine le_antisymm ?_ (wpDist_sq_twoPoint_ge ha hν)
  let pPos : Set (Fin 1 → ℝ) := {v | 0 < v 0}
  let pNeg : Set (Fin 1 → ℝ) := {v | v 0 < 0}
  let pZero : Set (Fin 1 → ℝ) := {v | v 0 = 0}
  have hpPos_m : MeasurableSet pPos := measurableSet_lt measurable_const (measurable_pi_apply 0)
  have hpNeg_m : MeasurableSet pNeg := measurableSet_lt (measurable_pi_apply 0) measurable_const
  have hpZero_m : MeasurableSet pZero :=
    isClosed_singleton.measurableSet.preimage (measurable_pi_apply 0)
  have hsym_pn : ν pNeg = ν pPos := by
    have hpre : (fun v : Fin 1 → ℝ ↦ -v) ⁻¹' pNeg = pPos := by
      ext v; simp [pNeg, pPos]
    conv_lhs => rw [← hsym, reflectMeasure_def, Measure.map_apply measurable_neg hpNeg_m, hpre]
  have hpart : ν pPos + ν pNeg + ν pZero = 1 := by
    have hunion : pPos ∪ pNeg ∪ pZero = Set.univ := by
      ext v
      simp only [pPos, pNeg, pZero, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rcases lt_trichotomy (v 0) 0 with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
      · exact Or.inl (Or.inl h)
    have hd1 : Disjoint pPos pNeg :=
      Set.disjoint_left.mpr fun v h1 h2 ↦ lt_asymm (show (0 : ℝ) < v 0 from h1) h2
    have hd2 : Disjoint (pPos ∪ pNeg) pZero := Set.disjoint_left.mpr fun v h1 h2 ↦ by
      rcases h1 with h | h <;> simp_all [pPos, pNeg, pZero]
    rw [← measure_univ (μ := ν), ← hunion, measure_union hd2 hpZero_m,
      measure_union hd1 hpNeg_m]
  have hpos_half : ν pPos + (1 / 2 : ℝ≥0∞) * ν pZero = 1 / 2 := by
    have hmul2 : (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 1 := by
      rw [one_div]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    have h2 : (2 : ℝ≥0∞) * (ν pPos + (1 / 2 : ℝ≥0∞) * ν pZero) = 1 := by
      calc (2 : ℝ≥0∞) * (ν pPos + (1 / 2 : ℝ≥0∞) * ν pZero)
          = ν pPos + ν pPos + ν pZero := by
            rw [mul_add, two_mul, ← mul_assoc, hmul2, one_mul]
        _ = ν pPos + ν pNeg + ν pZero := by rw [hsym_pn]
        _ = 1 := hpart
    calc ν pPos + (1 / 2 : ℝ≥0∞) * ν pZero
        = (1 / 2 : ℝ≥0∞) * ((2 : ℝ≥0∞) * (ν pPos + (1 / 2 : ℝ≥0∞) * ν pZero)) := by
          rw [← mul_assoc, mul_comm (1 / 2 : ℝ≥0∞) 2, hmul2, one_mul]
      _ = (1 / 2 : ℝ≥0∞) * 1 := by rw [h2]
      _ = 1 / 2 := mul_one _
  have hneg_half : ν pNeg + (1 / 2 : ℝ≥0∞) * ν pZero = 1 / 2 := by
    rw [hsym_pn]; exact hpos_half
  let ptA : Fin 1 → ℝ := fun _ ↦ a
  let ptNegA : Fin 1 → ℝ := fun _ ↦ -a
  let κZ : Kernel (Fin 1 → ℝ) (Fin 1 → ℝ) := Kernel.const (Fin 1 → ℝ)
    ((1 / 2 : ℝ≥0∞) • Measure.dirac ptNegA + (1 / 2 : ℝ≥0∞) • Measure.dirac ptA)
  have _ : IsMarkovKernel κZ := ⟨fun _ ↦ ⟨by
    simp [κZ, one_div, ENNReal.inv_two_add_inv_two]⟩⟩
  let κ₀ : Kernel (Fin 1 → ℝ) (Fin 1 → ℝ) :=
    Kernel.piecewise hpPos_m (Kernel.const (Fin 1 → ℝ) (Measure.dirac ptA))
      (Kernel.piecewise hpNeg_m (Kernel.const (Fin 1 → ℝ) (Measure.dirac ptNegA)) κZ)
  have hκ₀M : IsMarkovKernel κ₀ := inferInstance
  let γ : Measure ((Fin 1 → ℝ) × (Fin 1 → ℝ)) := (ν ⊗ₘ κ₀).map Prod.swap
  have hγ : TauCeti.IsCoupling γ (twoPointNominal a) ν := by
    constructor
    · rw [Measure.fst_map_swap, Measure.snd_compProd]
      refine Measure.ext fun s hs ↦ ?_
      rw [Measure.bind_apply hs κ₀.aemeasurable, twoPointNominal_eq_add]
      have hκ_apply : ∀ v : Fin 1 → ℝ, κ₀ v s =
          pPos.indicator (fun _ ↦ Measure.dirac ptA s) v +
          pNeg.indicator (fun _ ↦ Measure.dirac ptNegA s) v +
          pZero.indicator (fun _ ↦ (1 / 2 : ℝ≥0∞) * Measure.dirac ptNegA s +
            (1 / 2 : ℝ≥0∞) * Measure.dirac ptA s) v := fun v ↦ by
        rcases lt_trichotomy (v 0) 0 with hlt | heq | hgt
        · have hvPos : v ∉ pPos := by simp [pPos]; linarith
          have hvNeg : v ∈ pNeg := hlt
          have hvZero : v ∉ pZero := by simp [pZero]; linarith
          simp [κ₀, Kernel.piecewise_apply, hvPos, hvNeg, hvZero]
        · have hvPos : v ∉ pPos := by simp [pPos, heq]
          have hvNeg : v ∉ pNeg := by simp [pNeg, heq]
          have hvZero : v ∈ pZero := heq
          simp [κ₀, κZ, Kernel.piecewise_apply, hvPos, hvNeg, hvZero, smul_apply, smul_eq_mul]
        · have hvPos : v ∈ pPos := hgt
          have hvNeg : v ∉ pNeg := by simp [pNeg]; linarith
          have hvZero : v ∉ pZero := by simp [pZero]; linarith
          simp [κ₀, Kernel.piecewise_apply, hvPos, hvNeg, hvZero]
      simp_rw [hκ_apply]
      have hm12 : Measurable (fun v : Fin 1 → ℝ ↦
          pPos.indicator (fun _ ↦ Measure.dirac ptA s) v +
          pNeg.indicator (fun _ ↦ Measure.dirac ptNegA s) v) :=
        (measurable_const.indicator hpPos_m).add (measurable_const.indicator hpNeg_m)
      rw [lintegral_add_left hm12,
        lintegral_add_left (measurable_const.indicator hpPos_m),
        lintegral_indicator hpPos_m, lintegral_indicator hpNeg_m, lintegral_indicator hpZero_m,
        setLIntegral_const, setLIntegral_const, setLIntegral_const]
      simp only [FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul, ptA, ptNegA]
      calc Measure.dirac (fun _ ↦ a) s * ν pPos +
            Measure.dirac (fun _ ↦ -a) s * ν pNeg +
            ((1 / 2 : ℝ≥0∞) * Measure.dirac (fun _ ↦ -a) s +
              (1 / 2 : ℝ≥0∞) * Measure.dirac (fun _ ↦ a) s) * ν pZero
          = (ν pNeg + (1 / 2 : ℝ≥0∞) * ν pZero) * Measure.dirac (fun _ ↦ -a) s +
              (ν pPos + (1 / 2 : ℝ≥0∞) * ν pZero) * Measure.dirac (fun _ ↦ a) s := by ring
        _ = (1 / 2 : ℝ≥0∞) * Measure.dirac (fun _ ↦ -a) s +
              (1 / 2 : ℝ≥0∞) * Measure.dirac (fun _ ↦ a) s := by rw [hneg_half, hpos_half]
    · rw [Measure.snd_map_swap]
      exact Measure.fst_compProd ν κ₀
  rw [wpDist_rpow_eq_transportCost (by norm_num)]
  refine (TauCeti.transportCost_le_lintegral hγ _).trans_eq ?_
  have hmeas_c : Measurable (fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
      ENNReal.ofReal (lpVecNormPow 2 (z.1 - z.2))) :=
    ((measurable_lpVecNormPow 2).comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  have hm_swap : Measurable (fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
      ENNReal.ofReal (lpVecNormPow 2 (z.swap.1 - z.swap.2))) :=
    hmeas_c.comp measurable_swap
  dsimp only [γ]
  rw [lintegral_map hmeas_c measurable_swap, Measure.lintegral_compProd hm_swap]
  have hint_v : Integrable (fun v : Fin 1 → ℝ ↦ (|v 0| - a) ^ 2) ν :=
    integrable_abs_sub_sq_fin1 a hν
  rw [ofReal_integral_eq_lintegral_ofReal hint_v (ae_of_all _ fun _ ↦ sq_nonneg _)]
  refine lintegral_congr fun v ↦ ?_
  rcases lt_trichotomy (v 0) 0 with hlt | heq | hgt
  · have hvPos : v ∉ pPos := by simp [pPos]; linarith
    have hvNeg : v ∈ pNeg := hlt
    simp only [κ₀, Kernel.piecewise_apply, hvPos, ↓reduceIte, hvNeg, Kernel.const_apply,
      lintegral_dirac, Prod.fst_swap, Prod.snd_swap, lpVecNormPow_apply, Fin.sum_univ_one,
      Real.rpow_two, sq_abs, Pi.sub_apply, ptNegA]
    rw [abs_of_neg hlt]
    congr 1; ring
  · have hvPos : v ∉ pPos := by simp [pPos, heq]
    have hvNeg : v ∉ pNeg := by simp [pNeg, heq]
    simp only [κ₀, κZ, Kernel.piecewise_apply, hvPos, ↓reduceIte, hvNeg, Kernel.const_apply,
      lintegral_add_measure, lintegral_smul_measure, smul_eq_mul, lintegral_dirac,
      Prod.fst_swap, Prod.snd_swap, lpVecNormPow_apply, Fin.sum_univ_one, Real.rpow_two, sq_abs,
      Pi.sub_apply, ptNegA, ptA, heq]
    have ha1 : (-a - 0) ^ 2 = (|0| - a) ^ 2 := by simp
    have ha2 : (a - 0) ^ 2 = (|0| - a) ^ 2 := by simp
    rw [ha1, ha2, ← add_mul, one_div, ENNReal.inv_two_add_inv_two, one_mul]
  · have hvPos : v ∈ pPos := hgt
    simp only [κ₀, Kernel.piecewise_apply, hvPos, ↓reduceIte, Kernel.const_apply,
      lintegral_dirac, Prod.fst_swap, Prod.snd_swap, lpVecNormPow_apply, Fin.sum_univ_one,
      Real.rpow_two, sq_abs, Pi.sub_apply, ptA]
    rw [abs_of_pos hgt]
    congr 1
    ring

/-- **W-MEP symmetric reduction** (`sections/example.tex`):
`W_ζ` equals the supremum of `h(ν)` over symmetric `ν ∈ 𝒫₂(ℝ)` satisfying
`∫ (|v 0| - a)² dν ≤ ζ²`. -/
theorem wmep_twoPoint_symm_reduction {a ζ : ℝ} (ha : 0 ≤ a) (hζ : 0 ≤ ζ) :
    wmepValue (twoPointNominal a) 2 ζ =
      ⨆ ν ∈ {ν : Measure (Fin 1 → ℝ) |
        HasLpMoment 2 ν ∧ reflectMeasure ν = ν ∧ ∫ v, (|v 0| - a) ^ 2 ∂ν ≤ ζ ^ 2},
        diffEnt ν := by
  have hμP := twoPointNominal_isProbabilityMeasure a
  rw [wmepValue_eq_wmepMarginalValue (by norm_num) _, wmepMarginalValue_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun ν hν ↦ ?_
    have hν_mom := (mem_wassFeasible_iff.mp hν).1
    have hsym_w := symmetrizeMeasure_mem_wassFeasible hζ a hν
    obtain ⟨hsym_mom, hsym_dist⟩ := mem_wassFeasible_iff.mp hsym_w
    have hsym_eq := reflectMeasure_symmetrizeMeasure ν
    have hcost : ∫ v, (|v 0| - a) ^ 2 ∂symmetrizeMeasure ν ≤ ζ ^ 2 := by
      have hsq : wpDist 2 (twoPointNominal a) (symmetrizeMeasure ν) ^ (2 : ℝ) ≤
          ENNReal.ofReal ζ ^ (2 : ℝ) := ENNReal.rpow_le_rpow hsym_dist (by norm_num)
      rw [wpDist_sq_twoPoint_eq_of_symmetric ha hsym_mom hsym_eq,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow hζ] at hsq
      exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg ζ)).mp hsq
    have hmem : symmetrizeMeasure ν ∈ {ν : Measure (Fin 1 → ℝ) |
        HasLpMoment 2 ν ∧ reflectMeasure ν = ν ∧ ∫ v, (|v 0| - a) ^ 2 ∂ν ≤ ζ ^ 2} :=
      ⟨hsym_mom, hsym_eq, hcost⟩
    exact (diffEnt_le_diffEnt_symmetrize hν_mom).trans
      (le_trans (le_iSup (fun _ ↦ diffEnt (symmetrizeMeasure ν)) hmem)
        (le_iSup (fun ν' ↦ ⨆ _ : ν' ∈ _, diffEnt ν') (symmetrizeMeasure ν)))
  · refine iSup₂_le fun ν ⟨hν_mom, hsym, hcost⟩ ↦ ?_
    have hdist : wpDist 2 (twoPointNominal a) ν ≤ ENNReal.ofReal ζ := by
      have hsq : wpDist 2 (twoPointNominal a) ν ^ (2 : ℝ) ≤ ENNReal.ofReal ζ ^ (2 : ℝ) := by
        rw [wpDist_sq_twoPoint_eq_of_symmetric ha hν_mom hsym,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
          ← ENNReal.ofReal_pow hζ]
        exact ENNReal.ofReal_le_ofReal hcost
      exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp hsq
    have hmem : ν ∈ WassFeasible (twoPointNominal a) 2 ζ :=
      mem_wassFeasible_iff.mpr ⟨hν_mom, hdist⟩
    exact le_trans (le_iSup (fun _ ↦ diffEnt ν) hmem)
      (le_iSup (fun ν' ↦ ⨆ _ : ν' ∈ WassFeasible (twoPointNominal a) 2 ζ, diffEnt ν') ν)

end SymmetricReduction

section GibbsSolution

private theorem integral_exp_neg_sq_Ioi :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 2)) = Real.sqrt π / 2 := by
  have hint : Integrable (fun t : ℝ ↦ Real.exp (-(t ^ 2))) volume :=
    (_root_.integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).congr
      (ae_of_all _ fun t ↦ by simp)
  have hfull : ∫ t : ℝ, Real.exp (-(t ^ 2)) = Real.sqrt π := by
    have h1 := TauCeti.integral_abs_rpow_mul_exp_neg_abs_rpow (p := 2) (q := 0)
      (by norm_num) (by norm_num)
    simp only [Real.rpow_zero, one_mul, Real.rpow_two, sq_abs, zero_add] at h1
    rw [h1, Real.Gamma_one_half_eq]
    ring
  have hsp : (∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 2))) +
      ∫ t in Iic (0 : ℝ), Real.exp (-(t ^ 2)) = ∫ t : ℝ, Real.exp (-(t ^ 2)) := by
    simpa [compl_Ioi] using integral_add_compl measurableSet_Ioi hint
  have hIic : ∫ t in Iic (0 : ℝ), Real.exp (-(t ^ 2)) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 2)) := by
    have hpre : (-· : ℝ → ℝ) ⁻¹' Iic (0 : ℝ) = Ici (0 : ℝ) := by ext t; simp
    have hmp := MeasureTheory.Measure.measurePreserving_neg (volume : Measure ℝ)
    have h1 : ∫ t in Iic (0 : ℝ), Real.exp (-(t ^ 2)) =
        ∫ t in Ici (0 : ℝ), Real.exp (-(t ^ 2)) := by
      rw [← hpre, ← hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding]
      simp
    rw [h1, integral_Ici_eq_integral_Ioi]
  linarith [hfull, hsp, hIic]

/-- Partition function `Z(α) = ∫_{ℝ} exp(-α(|v| - a)²) dv` for the symmetric two-point Gibbs
law (`sections/example.tex`). -/
def twoPointPartitionZ (a α : ℝ) : ℝ :=
  ∫ v : Fin 1 → ℝ, Real.exp (-α * (|v 0| - a) ^ 2)

theorem twoPointPartitionZ_def (a α : ℝ) :
    twoPointPartitionZ a α = ∫ v : Fin 1 → ℝ, Real.exp (-α * (|v 0| - a) ^ 2) := by
  rw [twoPointPartitionZ]

private theorem integrable_exp_neg_abs_sub_sq {a α : ℝ} (hα : 0 < α) :
    Integrable (fun v : ℝ ↦ Real.exp (-α * (|v| - a) ^ 2)) volume := by
  have hg1 : Integrable (fun v : ℝ ↦ Real.exp (-α * (v - a) ^ 2)) volume := by
    have h0 : Integrable (fun u : ℝ ↦ Real.exp (-α * u ^ 2)) volume :=
      _root_.integrable_exp_neg_mul_sq hα
    exact h0.comp_sub_right a
  have hg2 : Integrable (fun v : ℝ ↦ Real.exp (-α * (-v - a) ^ 2)) volume := by
    have h0 : Integrable (fun u : ℝ ↦ Real.exp (-α * u ^ 2)) volume :=
      _root_.integrable_exp_neg_mul_sq hα
    exact (h0.comp_sub_right a).comp_neg
  refine (hg1.add hg2).mono' (by fun_prop) (ae_of_all _ fun v ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  simp only [Pi.add_apply]
  rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv]
    linarith [Real.exp_pos (-α * (-v - a) ^ 2)]
  · rw [abs_of_nonpos hv]
    linarith [Real.exp_pos (-α * (v - a) ^ 2)]

private theorem twoPointPartitionZ_eq_real (a α : ℝ) :
    twoPointPartitionZ a α = ∫ v : ℝ, Real.exp (-α * (|v| - a) ^ 2) := by
  rw [twoPointPartitionZ_def]
  have hmp := (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
  exact (hmp.integral_comp' (fun v : Fin 1 → ℝ ↦ Real.exp (-α * (|v 0| - a) ^ 2))).symm

/-- Closed form `Z(α) = √(π / α) (1 + erf(a √α))` (`sections/example.tex`). -/
theorem twoPointPartitionZ_eq_erf {a α : ℝ} (ha : 0 ≤ a) (hα : 0 < α) :
    twoPointPartitionZ a α = Real.sqrt (π / α) * (1 + TauCeti.Real.erf (a * Real.sqrt α)) := by
  rw [twoPointPartitionZ_eq_real]
  have hint : Integrable (fun v : ℝ ↦ Real.exp (-α * (|v| - a) ^ 2)) volume :=
    integrable_exp_neg_abs_sub_sq hα
  have hsplit : ∫ v : ℝ, Real.exp (-α * (|v| - a) ^ 2) =
      (∫ v in Ioi (0 : ℝ), Real.exp (-α * (|v| - a) ^ 2)) +
        ∫ v in Iic (0 : ℝ), Real.exp (-α * (|v| - a) ^ 2) := by
    simpa [compl_Ioi] using (integral_add_compl measurableSet_Ioi hint).symm
  have hIoi_eq : ∫ v in Ioi (0 : ℝ), Real.exp (-α * (|v| - a) ^ 2) =
      ∫ v in Ioi (0 : ℝ), Real.exp (-α * (v - a) ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    rw [abs_of_pos hv]
  have hIic_eq : ∫ v in Iic (0 : ℝ), Real.exp (-α * (|v| - a) ^ 2) =
      ∫ v in Ioi (0 : ℝ), Real.exp (-α * (v - a) ^ 2) := by
    have h1 : ∫ v in Iic (0 : ℝ), Real.exp (-α * (|v| - a) ^ 2) =
        ∫ v in Ici (0 : ℝ), Real.exp (-α * (|v| - a) ^ 2) := by
      have hpre : (-· : ℝ → ℝ) ⁻¹' Iic (0 : ℝ) = Ici (0 : ℝ) := by ext v; simp
      have hmp := MeasureTheory.Measure.measurePreserving_neg (volume : Measure ℝ)
      rw [← hpre, ← hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding]
      simp [abs_neg]
    rw [h1, integral_Ici_eq_integral_Ioi]
    exact hIoi_eq
  have hIoi_eval : ∫ v in Ioi (0 : ℝ), Real.exp (-α * (v - a) ^ 2) =
      (Real.sqrt (π / α) / 2) * (1 + TauCeti.Real.erf (a * Real.sqrt α)) := by
    have hshift : ∫ v in Ioi (0 : ℝ), Real.exp (-α * (v - a) ^ 2) =
        ∫ u in Ioi (-a), Real.exp (-α * u ^ 2) := by
      let e := MeasurableEquiv.subRight a
      have hpre : (fun v : ℝ ↦ v - a) ⁻¹' Ioi (-a) = Ioi (0 : ℝ) := by
        ext v
        simp only [Set.mem_preimage, Set.mem_Ioi]
        constructor <;> intro h <;> linarith
      have hmp := measurePreserving_sub_right (volume : Measure ℝ) a
      have h2 := hmp.setIntegral_preimage_emb e.measurableEmbedding
        (fun u : ℝ ↦ Real.exp (-α * u ^ 2)) (Ioi (-a))
      rw [← hpre]
      exact h2
    have hscale : ∫ u in Ioi (-a), Real.exp (-α * u ^ 2) =
        (1 / Real.sqrt α) * ∫ t in Ioi (-a * Real.sqrt α), Real.exp (-(t ^ 2)) := by
      have hs := Real.sqrt_pos.mpr hα
      have h := MeasureTheory.integral_comp_mul_right_Ioi
        (fun t : ℝ ↦ Real.exp (-(t ^ 2))) (-a) hs
      have heq : (fun u : ℝ ↦ Real.exp (-((u * Real.sqrt α) ^ 2))) =
          fun u : ℝ ↦ Real.exp (-α * u ^ 2) := by
        funext u
        rw [mul_pow, Real.sq_sqrt hα.le]
        ring_nf
      rw [heq] at h
      rw [h, smul_eq_mul, _root_.one_div]
    have hsplit_t : ∫ t in Ioi (-a * Real.sqrt α), Real.exp (-(t ^ 2)) =
        (∫ t in Ioc (-a * Real.sqrt α) 0, Real.exp (-(t ^ 2))) +
          ∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 2)) := by
      have hle : -a * Real.sqrt α ≤ 0 := by
        have := mul_nonneg ha (Real.sqrt_nonneg α)
        linarith
      have hint1 : Integrable (fun t : ℝ ↦ Real.exp (-(t ^ 2))) volume :=
        (_root_.integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).congr
          (ae_of_all _ fun t ↦ by simp)
      have hi1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(t ^ 2))) (Ioc (-a * Real.sqrt α) 0) :=
        hint1.integrableOn
      have hi2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(t ^ 2))) (Ioi (0 : ℝ)) :=
        hint1.integrableOn
      rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi1 hi2,
        Ioc_union_Ioi_eq_Ioi hle]
    have hIoc_eq : ∫ t in Ioc (-a * Real.sqrt α) 0, Real.exp (-(t ^ 2)) =
        ∫ t in (0 : ℝ)..(a * Real.sqrt α), Real.exp (-(t ^ 2)) := by
      have hle : -a * Real.sqrt α ≤ 0 := by
        have := mul_nonneg ha (Real.sqrt_nonneg α)
        linarith
      rw [← intervalIntegral.integral_of_le hle,
        show (-a * Real.sqrt α) = -(a * Real.sqrt α) by ring,
        show (0 : ℝ) = -0 by norm_num, ← intervalIntegral.integral_comp_neg]
      simp
    rw [hshift, hscale, hsplit_t, hIoc_eq, integral_exp_neg_sq_Ioi, TauCeti.Real.erf_def]
    have hsq_pi : (1 / Real.sqrt α) * (Real.sqrt π / 2) = Real.sqrt (π / α) / 2 := by
      rw [Real.sqrt_div (by positivity), _root_.one_div]
      ring
    have hsq_int : (1 / Real.sqrt α) * ∫ t in (0 : ℝ)..(a * Real.sqrt α), Real.exp (-(t ^ 2)) =
        (Real.sqrt (π / α) / 2) *
          ((2 / Real.sqrt π) * ∫ t in (0 : ℝ)..(a * Real.sqrt α), Real.exp (-(t ^ 2))) := by
      have hpi_ne : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      rw [Real.sqrt_div (by positivity), _root_.one_div]
      field_simp [hpi_ne]
    rw [mul_add, hsq_int, hsq_pi]
    ring
  rw [hsplit, hIic_eq, hIoi_eq, hIoi_eval]
  ring

theorem twoPointPartitionZ_pos (a : ℝ) {α : ℝ} (hα : 0 < α) :
    0 < twoPointPartitionZ a α := by
  rw [twoPointPartitionZ_eq_real]
  exact integral_pos_of_integrable_nonneg_ne_zero (x := (0 : ℝ))
    (by fun_prop) (integrable_exp_neg_abs_sub_sq hα)
    (fun _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).ne'

/-- Gibbs probability measure `p_V^W(v) = Z(α)⁻¹ exp(-α(|v 0| - a)²)` on `Fin 1 → ℝ`. -/
def twoPointGibbsMeasure (a α : ℝ) : Measure (Fin 1 → ℝ) :=
  (volume : Measure (Fin 1 → ℝ)).tilted (fun v ↦ -α * (|v 0| - a) ^ 2)

theorem twoPointGibbsMeasure_def (a α : ℝ) :
    twoPointGibbsMeasure a α =
      (volume : Measure (Fin 1 → ℝ)).tilted (fun v ↦ -α * (|v 0| - a) ^ 2) := by
  rw [twoPointGibbsMeasure]

private theorem integrable_exp_gibbs_fin1 (a : ℝ) {α : ℝ} (hα : 0 < α) :
    Integrable (fun v : Fin 1 → ℝ ↦ Real.exp (-α * (|v 0| - a) ^ 2)) volume := by
  have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  exact (hmp.integrable_comp_of_integrable
    (integrable_exp_neg_abs_sub_sq (a := a) hα)).congr (ae_of_all _ fun v ↦ rfl)

theorem twoPointGibbsMeasure_isProbabilityMeasure (a : ℝ) {α : ℝ} (hα : 0 < α) :
    IsProbabilityMeasure (twoPointGibbsMeasure a α) :=
  isProbabilityMeasure_tilted (integrable_exp_gibbs_fin1 a hα)

theorem reflectMeasure_twoPointGibbsMeasure (a : ℝ) {α : ℝ} (_hα : 0 < α) :
    reflectMeasure (twoPointGibbsMeasure a α) = twoPointGibbsMeasure a α := by
  rw [reflectMeasure_def, twoPointGibbsMeasure_def]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply measurable_neg hs, tilted_apply' _ _ (measurable_neg hs),
    tilted_apply' _ _ hs]
  have hmp := MeasureTheory.Measure.measurePreserving_neg (volume : Measure (Fin 1 → ℝ))
  let e : (Fin 1 → ℝ) ≃ᵐ (Fin 1 → ℝ) := MeasurableEquiv.neg (Fin 1 → ℝ)
  have h1 := hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding
    (fun y : Fin 1 → ℝ ↦ ENNReal.ofReal (Real.exp (-α * (|y 0| - a) ^ 2) /
      twoPointPartitionZ a α)) s
  simpa [twoPointPartitionZ_def, e] using h1

private theorem integrable_sq_mul_exp_neg_abs_sub_sq {a α : ℝ} (hα : 0 < α) :
    Integrable (fun v : ℝ ↦ (|v| - a) ^ 2 * Real.exp (-α * (|v| - a) ^ 2)) volume := by
  have h0 : Integrable (fun u : ℝ ↦ u ^ 2 * Real.exp (-α * u ^ 2)) volume := by
    have h1 := _root_.integrable_rpow_mul_exp_neg_mul_sq hα (by norm_num : (-1 : ℝ) < 2)
    simpa [Real.rpow_two] using h1
  have h1 : Integrable (fun v : ℝ ↦ (v - a) ^ 2 * Real.exp (-α * (v - a) ^ 2)) volume :=
    h0.comp_sub_right a
  have h2 : Integrable (fun v : ℝ ↦ (-v - a) ^ 2 * Real.exp (-α * (-v - a) ^ 2)) volume :=
    h1.comp_neg
  refine (h1.add h2).mono' (by fun_prop) (ae_of_all _ fun v ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  simp only [Pi.add_apply]
  rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv]
    linarith [mul_nonneg (sq_nonneg (-v - a)) (Real.exp_pos (-α * (-v - a) ^ 2)).le]
  · rw [abs_of_nonpos hv]
    linarith [mul_nonneg (sq_nonneg (v - a)) (Real.exp_pos (-α * (v - a) ^ 2)).le]

theorem twoPointGibbsMeasure_hasLpMoment (a : ℝ) {α : ℝ} (hα : 0 < α) :
    HasLpMoment 2 (twoPointGibbsMeasure a α) := by
  have hP := twoPointGibbsMeasure_isProbabilityMeasure a hα
  refine hasLpMoment_iff.mpr ⟨hP, ?_⟩
  have hv_int : Integrable (fun v : ℝ ↦ v ^ 2 * Real.exp (-α * (|v| - a) ^ 2)) volume := by
    have hdom : Integrable (fun v : ℝ ↦ (2 * (|v| - a) ^ 2 + 2 * a ^ 2) *
        Real.exp (-α * (|v| - a) ^ 2)) volume := by
      have h1 := (integrable_sq_mul_exp_neg_abs_sub_sq (a := a) hα).const_mul 2
      have h2 := (integrable_exp_neg_abs_sub_sq (a := a) hα).const_mul (2 * a ^ 2)
      exact (h1.add h2).congr (ae_of_all _ fun v ↦ by simp only [Pi.add_apply]; ring)
    refine hdom.mono' (by fun_prop) (ae_of_all _ fun v ↦ ?_)
    have hexp : 0 ≤ Real.exp (-α * (|v| - a) ^ 2) := (Real.exp_pos _).le
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg v) hexp)]
    refine mul_le_mul_of_nonneg_right ?_ hexp
    nlinarith [sq_abs v, sq_nonneg (|v| - 2 * a)]
  have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have hv_fin1 : Integrable (fun v : Fin 1 → ℝ ↦
      Real.exp (-α * (|v 0| - a) ^ 2) • lpVecNormPow 2 v) volume := by
    refine (hmp.integrable_comp_of_integrable hv_int).congr (ae_of_all _ fun v ↦ ?_)
    simp [lpVecNormPow_apply, smul_eq_mul, mul_comm]
  rw [twoPointGibbsMeasure_def,
    integrable_tilted_iff (integrable_exp_gibbs_fin1 a hα)]
  exact hv_fin1

/-- Expected transport cost `E_{p_V^W}[(|v| - a)²]` under the Gibbs law. -/
def twoPointGibbsCost (a α : ℝ) : ℝ :=
  ∫ v : Fin 1 → ℝ, (|v 0| - a) ^ 2 ∂(twoPointGibbsMeasure a α)

theorem twoPointGibbsCost_def (a α : ℝ) :
    twoPointGibbsCost a α = ∫ v : Fin 1 → ℝ, (|v 0| - a) ^ 2 ∂(twoPointGibbsMeasure a α) := by
  rw [twoPointGibbsCost]

theorem twoPointGibbsCost_eq_ratio (a : ℝ) {α : ℝ} :
    twoPointGibbsCost a α =
      (∫ v : ℝ, (|v| - a) ^ 2 * Real.exp (-α * (|v| - a) ^ 2)) / twoPointPartitionZ a α := by
  rw [twoPointGibbsCost_def, twoPointGibbsMeasure_def, integral_tilted]
  have hmp := (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
  have hrew : (fun v : Fin 1 → ℝ ↦
      (Real.exp (-α * (|v 0| - a) ^ 2) / twoPointPartitionZ a α) • (|v 0| - a) ^ 2) =
      fun v ↦ ((|v 0| - a) ^ 2 * Real.exp (-α * (|v 0| - a) ^ 2)) / twoPointPartitionZ a α := by
    funext v; simp [smul_eq_mul]; ring
  rw [← twoPointPartitionZ_def, hrew, integral_div]
  congr 1
  exact (hmp.integral_comp' (fun v : Fin 1 → ℝ ↦
    (|v 0| - a) ^ 2 * Real.exp (-α * (|v 0| - a) ^ 2))).symm

private theorem continuousOn_twoPointGibbsCost {a α₁ α₂ : ℝ} (hα₁ : 0 < α₁) :
    ContinuousOn (twoPointGibbsCost a) (Icc α₁ α₂) := by
  have hnum : ContinuousOn
      (fun α ↦ ∫ v : ℝ, (|v| - a) ^ 2 * Real.exp (-α * (|v| - a) ^ 2)) (Icc α₁ α₂) := by
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun v : ℝ ↦ (|v| - a) ^ 2 * Real.exp (-α₁ * (|v| - a) ^ 2))
      (fun α _ ↦ by fun_prop) (fun α hα ↦ ae_of_all _ fun v ↦ ?_)
      (integrable_sq_mul_exp_neg_abs_sub_sq hα₁)
      (ae_of_all _ fun v ↦ Continuous.continuousOn (by fun_prop))
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    nlinarith [hα.1, sq_nonneg (|v| - a)]
  have hden : ContinuousOn (fun α ↦ twoPointPartitionZ a α) (Icc α₁ α₂) := by
    have h1 : ContinuousOn (fun α ↦ ∫ v : ℝ, Real.exp (-α * (|v| - a) ^ 2)) (Icc α₁ α₂) := by
      refine MeasureTheory.continuousOn_of_dominated
        (bound := fun v : ℝ ↦ Real.exp (-α₁ * (|v| - a) ^ 2))
        (fun α _ ↦ by fun_prop) (fun α hα ↦ ae_of_all _ fun v ↦ ?_)
        (integrable_exp_neg_abs_sub_sq hα₁)
        (ae_of_all _ fun v ↦ Continuous.continuousOn (by fun_prop))
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (by nlinarith [hα.1, sq_nonneg (|v| - a)])
    simpa [twoPointPartitionZ_eq_real] using h1
  have hrew : twoPointGibbsCost a = fun α ↦
      (∫ v : ℝ, (|v| - a) ^ 2 * Real.exp (-α * (|v| - a) ^ 2)) / twoPointPartitionZ a α :=
    funext fun α ↦ twoPointGibbsCost_eq_ratio a
  rw [hrew]
  exact hnum.div hden fun α hα ↦ (twoPointPartitionZ_pos a (lt_of_lt_of_le hα₁ hα.1)).ne'

private theorem integral_sq_exp_neg_mul_sq {α : ℝ} (hα : 0 < α) :
    ∫ u : ℝ, u ^ 2 * Real.exp (-α * u ^ 2) = Real.sqrt (π / α) / (2 * α) := by
  have hs := Real.sqrt_pos.mpr hα
  have hscale : ∫ u : ℝ, u ^ 2 * Real.exp (-α * u ^ 2) =
      (1 / (α * Real.sqrt α)) * ∫ t : ℝ, t ^ 2 * Real.exp (-(t ^ 2)) := by
    have h := MeasureTheory.Measure.integral_comp_mul_right
      (fun t : ℝ ↦ t ^ 2 * Real.exp (-(t ^ 2))) (Real.sqrt α)
    have heq : ∀ u : ℝ, (u * Real.sqrt α) ^ 2 * Real.exp (-((u * Real.sqrt α) ^ 2)) =
        α * (u ^ 2 * Real.exp (-α * u ^ 2)) := fun u ↦ by
      rw [mul_pow, Real.sq_sqrt hα.le, show -(u ^ 2 * α) = -α * u ^ 2 by ring]
      ring
    simp_rw [heq] at h
    rw [integral_const_mul, smul_eq_mul, abs_of_pos (inv_pos.mpr hs)] at h
    have hmul : ∫ t : ℝ, t ^ 2 * Real.exp (-(t ^ 2)) =
        (α * Real.sqrt α) * ∫ u : ℝ, u ^ 2 * Real.exp (-α * u ^ 2) := by
      calc ∫ t : ℝ, t ^ 2 * Real.exp (-(t ^ 2))
          = Real.sqrt α * ((Real.sqrt α)⁻¹ * ∫ t : ℝ, t ^ 2 * Real.exp (-(t ^ 2))) := by
            field_simp [hs.ne']
        _ = Real.sqrt α * (α * ∫ u : ℝ, u ^ 2 * Real.exp (-α * u ^ 2)) := by rw [← h]
        _ = (α * Real.sqrt α) * ∫ u : ℝ, u ^ 2 * Real.exp (-α * u ^ 2) := by ring
    rw [hmul, ← mul_assoc, one_div_mul_cancel (mul_pos hα hs).ne', one_mul]
  have h1 : ∫ t : ℝ, t ^ 2 * Real.exp (-(t ^ 2)) = Real.sqrt π / 2 := by
    have hg := TauCeti.integral_abs_rpow_mul_exp_neg_abs_rpow (p := 2) (q := 2)
      (by norm_num) (by norm_num)
    simp only [Real.rpow_two, sq_abs] at hg
    rw [hg, show ((2 : ℝ) + 1) / 2 = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  rw [hscale, h1, Real.sqrt_div (by positivity)]
  field_simp [hs.ne']

theorem twoPointGibbsCost_ge {a α : ℝ} (ha : 0 ≤ a) (hα : 0 < α) :
    1 / (8 * α) ≤ twoPointGibbsCost a α := by
  rw [twoPointGibbsCost_eq_ratio]
  have hint_num : Integrable (fun v : ℝ ↦ (|v| - a) ^ 2 * Real.exp (-α * (|v| - a) ^ 2))
      volume := integrable_sq_mul_exp_neg_abs_sub_sq hα
  have hnum_ge : Real.sqrt (π / α) / (4 * α) ≤
      ∫ v : ℝ, (|v| - a) ^ 2 * Real.exp (-α * (|v| - a) ^ 2) := by
    have hsub : ∫ v in Ioi a, (|v| - a) ^ 2 * Real.exp (-α * (|v| - a) ^ 2) ≤
        ∫ v : ℝ, (|v| - a) ^ 2 * Real.exp (-α * (|v| - a) ^ 2) :=
      MeasureTheory.integral_mono_measure Measure.restrict_le_self
        (ae_of_all volume fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hint_num
    have hIoi : ∫ v in Ioi a, (|v| - a) ^ 2 * Real.exp (-α * (|v| - a) ^ 2) =
        ∫ u in Ioi (0 : ℝ), u ^ 2 * Real.exp (-α * u ^ 2) := by
      have h1 : ∫ v in Ioi a, (|v| - a) ^ 2 * Real.exp (-α * (|v| - a) ^ 2) =
          ∫ v in Ioi a, (v - a) ^ 2 * Real.exp (-α * (v - a) ^ 2) :=
        setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ by
          rw [abs_of_nonneg (ha.trans hv.le)]
      rw [h1]
      have hpre : (fun v : ℝ ↦ v - a) ⁻¹' Ioi (0 : ℝ) = Ioi a := by ext v; simp
      have hmp := measurePreserving_sub_right (volume : Measure ℝ) a
      have hemb : MeasurableEmbedding (fun v : ℝ ↦ v - a) :=
        (MeasurableEquiv.subRight a).measurableEmbedding
      have h2 := hmp.setIntegral_preimage_emb hemb
        (fun u : ℝ ↦ u ^ 2 * Real.exp (-α * u ^ 2)) (Ioi (0 : ℝ))
      rw [← hpre]
      exact h2
    have heven : ∫ u in Ioi (0 : ℝ), u ^ 2 * Real.exp (-α * u ^ 2) =
        (∫ u : ℝ, u ^ 2 * Real.exp (-α * u ^ 2)) / 2 := by
      have hint0 : Integrable (fun u : ℝ ↦ u ^ 2 * Real.exp (-α * u ^ 2)) volume := by
        have h1 := _root_.integrable_rpow_mul_exp_neg_mul_sq hα (by norm_num : (-1 : ℝ) < 2)
        simpa [Real.rpow_two] using h1
      have hsp : (∫ u in Ioi (0 : ℝ), u ^ 2 * Real.exp (-α * u ^ 2)) +
          ∫ u in Iic (0 : ℝ), u ^ 2 * Real.exp (-α * u ^ 2) =
          ∫ u : ℝ, u ^ 2 * Real.exp (-α * u ^ 2) := by
        simpa [compl_Ioi] using integral_add_compl measurableSet_Ioi hint0
      have hIic : ∫ u in Iic (0 : ℝ), u ^ 2 * Real.exp (-α * u ^ 2) =
          ∫ u in Ioi (0 : ℝ), u ^ 2 * Real.exp (-α * u ^ 2) := by
        have hpre : (-· : ℝ → ℝ) ⁻¹' Iic (0 : ℝ) = Ici (0 : ℝ) := by ext u; simp
        have hmp := MeasureTheory.Measure.measurePreserving_neg (volume : Measure ℝ)
        have h1 : ∫ u in Iic (0 : ℝ), u ^ 2 * Real.exp (-α * u ^ 2) =
            ∫ u in Ici (0 : ℝ), u ^ 2 * Real.exp (-α * u ^ 2) := by
          rw [← hpre, ← hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding]
          simp
        rw [h1, integral_Ici_eq_integral_Ioi]
      linarith [hsp, hIic]
    rw [hIoi, heven, integral_sq_exp_neg_mul_sq hα] at hsub
    calc Real.sqrt (π / α) / (4 * α)
        = Real.sqrt (π / α) / (2 * α) / 2 := by ring
      _ ≤ ∫ v : ℝ, (|v| - a) ^ 2 * Real.exp (-α * (|v| - a) ^ 2) := hsub
  have hZ_le : twoPointPartitionZ a α ≤ 2 * Real.sqrt (π / α) := by
    rw [twoPointPartitionZ_eq_erf ha hα]
    have h1 := TauCeti.Real.erf_le_one (a * Real.sqrt α)
    nlinarith [Real.sqrt_nonneg (π / α)]
  have hZ_pos := twoPointPartitionZ_pos a hα
  calc 1 / (8 * α) = (Real.sqrt (π / α) / (4 * α)) / (2 * Real.sqrt (π / α)) := by
        have hs : Real.sqrt (π / α) ≠ 0 := (Real.sqrt_pos.mpr (div_pos Real.pi_pos hα)).ne'
        field_simp [hs]
        norm_num
    _ ≤ (∫ v : ℝ, (|v| - a) ^ 2 * Real.exp (-α * (|v| - a) ^ 2)) / twoPointPartitionZ a α :=
        div_le_div₀ (by positivity) hnum_ge hZ_pos hZ_le

theorem twoPointGibbsCost_le {a α : ℝ} (ha : 0 ≤ a) (hα : 0 < α) :
    twoPointGibbsCost a α ≤ 1 / α := by
  rw [twoPointGibbsCost_eq_ratio]
  have hint_num : Integrable (fun v : ℝ ↦ (|v| - a) ^ 2 * Real.exp (-α * (|v| - a) ^ 2))
      volume := integrable_sq_mul_exp_neg_abs_sub_sq hα
  have hint0 : Integrable (fun u : ℝ ↦ u ^ 2 * Real.exp (-α * u ^ 2)) volume := by
    have h1 := _root_.integrable_rpow_mul_exp_neg_mul_sq hα (by norm_num : (-1 : ℝ) < 2)
    simpa [Real.rpow_two] using h1
  have hnum_le : ∫ v : ℝ, (|v| - a) ^ 2 * Real.exp (-α * (|v| - a) ^ 2) ≤
      Real.sqrt (π / α) / α := by
    have hsp : (∫ v in Ioi (0 : ℝ), (|v| - a) ^ 2 * Real.exp (-α * (|v| - a) ^ 2)) +
        ∫ v in Iic (0 : ℝ), (|v| - a) ^ 2 * Real.exp (-α * (|v| - a) ^ 2) =
        ∫ v : ℝ, (|v| - a) ^ 2 * Real.exp (-α * (|v| - a) ^ 2) := by
      simpa [compl_Ioi] using integral_add_compl measurableSet_Ioi hint_num
    have hIoi_le : ∫ v in Ioi (0 : ℝ), (|v| - a) ^ 2 * Real.exp (-α * (|v| - a) ^ 2) ≤
        Real.sqrt (π / α) / (2 * α) := by
      have h1 : ∫ v in Ioi (0 : ℝ), (|v| - a) ^ 2 * Real.exp (-α * (|v| - a) ^ 2) =
          ∫ v in Ioi (0 : ℝ), (v - a) ^ 2 * Real.exp (-α * (v - a) ^ 2) :=
        setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ by rw [abs_of_pos hv]
      have hle : ∫ v in Ioi (0 : ℝ), (v - a) ^ 2 * Real.exp (-α * (v - a) ^ 2) ≤
          ∫ v : ℝ, (v - a) ^ 2 * Real.exp (-α * (v - a) ^ 2) :=
        MeasureTheory.integral_mono_measure Measure.restrict_le_self
          (ae_of_all volume fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
          (hint0.comp_sub_right a)
      have heq : ∫ v : ℝ, (v - a) ^ 2 * Real.exp (-α * (v - a) ^ 2) =
          ∫ u : ℝ, u ^ 2 * Real.exp (-α * u ^ 2) :=
        integral_sub_right_eq_self (fun u : ℝ ↦ u ^ 2 * Real.exp (-α * u ^ 2)) a
      rw [h1]
      exact hle.trans_eq (heq.trans (integral_sq_exp_neg_mul_sq hα))
    have hIic_le : ∫ v in Iic (0 : ℝ), (|v| - a) ^ 2 * Real.exp (-α * (|v| - a) ^ 2) ≤
        Real.sqrt (π / α) / (2 * α) := by
      have h1 : ∫ v in Iic (0 : ℝ), (|v| - a) ^ 2 * Real.exp (-α * (|v| - a) ^ 2) =
          ∫ v in Ici (0 : ℝ), (|v| - a) ^ 2 * Real.exp (-α * (|v| - a) ^ 2) := by
        have hpre : (-· : ℝ → ℝ) ⁻¹' Iic (0 : ℝ) = Ici (0 : ℝ) := by ext v; simp
        have hmp := MeasureTheory.Measure.measurePreserving_neg (volume : Measure ℝ)
        rw [← hpre, ← hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding]
        simp
      rw [h1, integral_Ici_eq_integral_Ioi]
      exact hIoi_le
    calc ∫ v : ℝ, (|v| - a) ^ 2 * Real.exp (-α * (|v| - a) ^ 2)
        = (∫ v in Ioi (0 : ℝ), (|v| - a) ^ 2 * Real.exp (-α * (|v| - a) ^ 2)) +
            ∫ v in Iic (0 : ℝ), (|v| - a) ^ 2 * Real.exp (-α * (|v| - a) ^ 2) := hsp.symm
      _ ≤ Real.sqrt (π / α) / (2 * α) + Real.sqrt (π / α) / (2 * α) := add_le_add hIoi_le hIic_le
      _ = Real.sqrt (π / α) / α := by ring
  have hZ_ge : Real.sqrt (π / α) ≤ twoPointPartitionZ a α := by
    rw [twoPointPartitionZ_eq_erf ha hα]
    have h0 := TauCeti.Real.erf_nonneg (mul_nonneg ha (Real.sqrt_nonneg α))
    nlinarith [Real.sqrt_nonneg (π / α)]
  have hs_pos : 0 < Real.sqrt (π / α) := Real.sqrt_pos.mpr (div_pos Real.pi_pos hα)
  calc (∫ v : ℝ, (|v| - a) ^ 2 * Real.exp (-α * (|v| - a) ^ 2)) / twoPointPartitionZ a α
      ≤ (Real.sqrt (π / α) / α) / Real.sqrt (π / α) :=
        div_le_div₀ (by positivity) hnum_le hs_pos hZ_ge
    _ = 1 / α := by
        have hs : Real.sqrt (π / α) ≠ 0 := hs_pos.ne'
        field_simp [hs]

/-- Existence of the active Lagrange multiplier `α⋆ > 0` satisfying `E_{p_V^W}[(|v| - a)²] = ζ²`
for every `a ≥ 0` and `ζ > 0` (`sections/example.tex`). -/
theorem exists_active_multiplier {a ζ : ℝ} (ha : 0 ≤ a) (hζ : 0 < ζ) :
    ∃ α : ℝ, 0 < α ∧ twoPointGibbsCost a α = ζ ^ 2 := by
  let α₁ : ℝ := 1 / (8 * (ζ ^ 2 + 1))
  let α₂ : ℝ := max (2 / ζ ^ 2) (α₁ + 1)
  have hα₁ : 0 < α₁ := by positivity
  have hle : α₁ ≤ α₂ := le_max_of_le_right (by linarith)
  have hα₂ : 0 < α₂ := lt_of_lt_of_le hα₁ hle
  have hc₁ : ζ ^ 2 ≤ twoPointGibbsCost a α₁ := by
    have h1 := twoPointGibbsCost_ge ha hα₁
    have hval : 1 / (8 * α₁) = ζ ^ 2 + 1 := by
      dsimp only [α₁]
      field_simp
    linarith
  have hc₂ : twoPointGibbsCost a α₂ ≤ ζ ^ 2 := by
    have h1 := twoPointGibbsCost_le ha hα₂
    have h2 : 1 / α₂ ≤ ζ ^ 2 / 2 := by
      have hge : 2 / ζ ^ 2 ≤ α₂ := le_max_left _ _
      calc 1 / α₂ ≤ 1 / (2 / ζ ^ 2) := one_div_le_one_div_of_le (by positivity) hge
        _ = ζ ^ 2 / 2 := by field_simp
    linarith [sq_nonneg ζ]
  have hivt := intermediate_value_Icc' hle (continuousOn_twoPointGibbsCost (a := a) hα₁)
  obtain ⟨α, hα_mem, hα_eq⟩ := hivt ⟨hc₂, hc₁⟩
  exact ⟨α, lt_of_lt_of_le hα₁ hα_mem.1, hα_eq⟩

/-- **W-MEP optimal Gibbs marginal and exact value** (`sections/example.tex`):
for `a ≥ 0`, `ζ > 0`, and any active multiplier `α > 0` with `twoPointGibbsCost a α = ζ²`,
`twoPointGibbsMeasure a α` is W-MEP feasible and attains
`W_ζ = log Z(α) + α ζ²`. -/
theorem twoPoint_wmep_optimal {a ζ α : ℝ} (ha : 0 ≤ a) (hζ : 0 < ζ) (hα : 0 < α)
    (hactive : twoPointGibbsCost a α = ζ ^ 2) :
    let νW := twoPointGibbsMeasure a α
    νW ∈ WassFeasible (twoPointNominal a) 2 ζ ∧
      diffEnt νW = ((Real.log (twoPointPartitionZ a α) + α * ζ ^ 2 : ℝ) : EReal) ∧
      wmepValue (twoPointNominal a) 2 ζ =
        ((Real.log (twoPointPartitionZ a α) + α * ζ ^ 2 : ℝ) : EReal) := by
  intro νW
  have hνW_mom : HasLpMoment 2 νW := twoPointGibbsMeasure_hasLpMoment a hα
  have hνW_sym : reflectMeasure νW = νW := reflectMeasure_twoPointGibbsMeasure a hα
  have hνW_feas : νW ∈ WassFeasible (twoPointNominal a) 2 ζ := by
    refine mem_wassFeasible_iff.mpr ⟨hνW_mom, ?_⟩
    have hsq : wpDist 2 (twoPointNominal a) νW ^ (2 : ℝ) ≤ ENNReal.ofReal ζ ^ (2 : ℝ) := by
      rw [wpDist_sq_twoPoint_eq_of_symmetric ha hνW_mom hνW_sym,
        ← twoPointGibbsCost_def, hactive, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        ENNReal.rpow_natCast, ← ENNReal.ofReal_pow hζ.le]
    exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp hsq
  let f : (Fin 1 → ℝ) → ℝ := fun v ↦ -α * (|v 0| - a) ^ 2
  have hf_vol : Integrable (fun v ↦ Real.exp (f v)) volume := integrable_exp_gibbs_fin1 a hα
  have hf_le : ∀ {ν : Measure (Fin 1 → ℝ)}, HasLpMoment 2 ν →
      Integrable f ν ∧
      ∫ v, f v ∂ν = -α * ∫ v, (|v 0| - a) ^ 2 ∂ν := fun {ν} hν ↦ by
    have _ := hν.isProbabilityMeasure
    have hint_c : Integrable (fun v : Fin 1 → ℝ ↦ (|v 0| - a) ^ 2) ν :=
      integrable_abs_sub_sq_fin1 a hν
    refine ⟨hint_c.const_mul (-α), ?_⟩
    exact integral_const_mul (-α) (fun v : Fin 1 → ℝ ↦ (|v 0| - a) ^ 2)
  have hνW_ent : diffEnt νW =
      ((Real.log (twoPointPartitionZ a α) + α * ζ ^ 2 : ℝ) : EReal) := by
    have _ := hνW_mom.isProbabilityMeasure
    obtain ⟨hf_int, hf_eq⟩ := hf_le hνW_mom
    rw [diffEnt_def, relDiffEntropy_eq_sub_klDiv_tilted hf_vol hf_int]
    have htilt : (volume : Measure (Fin 1 → ℝ)).tilted f = νW := rfl
    rw [htilt, klDiv_self, EReal.coe_ennreal_zero, sub_zero, hf_eq,
      ← twoPointGibbsCost_def, hactive]
    dsimp only [f]
    rw [twoPointPartitionZ_def]
    congr 1
    ring
  have hwmep_eq : wmepValue (twoPointNominal a) 2 ζ =
      ((Real.log (twoPointPartitionZ a α) + α * ζ ^ 2 : ℝ) : EReal) := by
    rw [wmep_twoPoint_symm_reduction ha hζ.le]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun ν ⟨hν_mom, _, hcost⟩ ↦ ?_
      have _ := hν_mom.isProbabilityMeasure
      obtain ⟨hf_int, hf_eq⟩ := hf_le hν_mom
      rw [diffEnt_def, relDiffEntropy_eq_sub_klDiv_tilted hf_vol hf_int, hf_eq]
      dsimp only [f]
      have hkl_nonneg : (0 : EReal) ≤
          (klDiv ν ((volume : Measure (Fin 1 → ℝ)).tilted fun v ↦ -α * (|v 0| - a) ^ 2) : EReal) :=
        EReal.coe_ennreal_nonneg _
      have hreal_le : -(-α * ∫ v, (|v 0| - a) ^ 2 ∂ν) +
          Real.log (twoPointPartitionZ a α) ≤ Real.log (twoPointPartitionZ a α) + α * ζ ^ 2 := by
        nlinarith [hα.le]
      rw [twoPointPartitionZ_def a α] at hreal_le
      have hpart : (Real.log (twoPointPartitionZ a α) + α * ζ ^ 2 : ℝ) =
          Real.log (∫ v : Fin 1 → ℝ, Real.exp (-α * (|v 0| - a) ^ 2)) + α * ζ ^ 2 := by
        rw [twoPointPartitionZ_def]
      have hsub_le : (((-(-α * ∫ v, (|v 0| - a) ^ 2 ∂ν) +
            Real.log (∫ v : Fin 1 → ℝ, Real.exp (-α * (|v 0| - a) ^ 2)) : ℝ)) : EReal) -
          (klDiv ν ((volume : Measure (Fin 1 → ℝ)).tilted
            fun v ↦ -α * (|v 0| - a) ^ 2) : EReal) ≤
          (((-(-α * ∫ v, (|v 0| - a) ^ 2 ∂ν) +
            Real.log (∫ v : Fin 1 → ℝ, Real.exp (-α * (|v 0| - a) ^ 2)) : ℝ)) : EReal) := by
        calc (((-(-α * ∫ v, (|v 0| - a) ^ 2 ∂ν) +
                Real.log (∫ v : Fin 1 → ℝ, Real.exp (-α * (|v 0| - a) ^ 2)) : ℝ)) : EReal) -
              (klDiv ν ((volume : Measure (Fin 1 → ℝ)).tilted
                fun v ↦ -α * (|v 0| - a) ^ 2) : EReal)
            ≤ (((-(-α * ∫ v, (|v 0| - a) ^ 2 ∂ν) +
                Real.log (∫ v : Fin 1 → ℝ, Real.exp (-α * (|v 0| - a) ^ 2)) : ℝ)) : EReal) - 0 :=
              EReal.sub_le_sub le_rfl hkl_nonneg
          _ = (((-(-α * ∫ v, (|v 0| - a) ^ 2 ∂ν) +
                Real.log (∫ v : Fin 1 → ℝ, Real.exp (-α * (|v 0| - a) ^ 2)) : ℝ)) : EReal) :=
              sub_zero _
      refine hsub_le.trans ?_
      rw [hpart]
      exact EReal.coe_le_coe_iff.mpr hreal_le
    · have hmem : νW ∈ {ν : Measure (Fin 1 → ℝ) |
          HasLpMoment 2 ν ∧ reflectMeasure ν = ν ∧ ∫ v, (|v 0| - a) ^ 2 ∂ν ≤ ζ ^ 2} :=
        ⟨hνW_mom, hνW_sym, by rw [← twoPointGibbsCost_def, hactive]⟩
      rw [← hνW_ent]
      exact le_trans (le_iSup (fun _ ↦ diffEnt νW) hmem)
        (le_iSup (fun ν' ↦ ⨆ _ : ν' ∈ _, diffEnt ν') νW)
  exact ⟨hνW_feas, hνW_ent, hwmep_eq⟩

/-- **Strict entropy gap** (`sections/example.tex`):
for `a > 0` and `ζ > 0`, `Δ_ζ = W_ζ - A_ζ > 0`, equivalently `A_ζ < W_ζ`. -/
theorem twoPoint_strict_gap {a ζ : ℝ} (ha : 0 < a) (hζ : 0 < ζ) :
    amapValue (twoPointNominal a) 2 ζ < wmepValue (twoPointNominal a) 2 ζ := by
  let μ := twoPointNominal a
  have hμP : IsProbabilityMeasure μ := twoPointNominal_isProbabilityMeasure a
  let κA := gaussianNoiseKernel 1 ζ
  obtain ⟨hval_eq, hκA_feas, hκA_cond, _⟩ := twoPoint_amep_optimal a hζ
  let P_A : Fin 2 → Measure (Fin 1 → ℝ) := fun i ↦ κA (twoPointPoints a i)
  have hκA_mom : HasKernelLpMoment 2 μ κA := (mem_avgFeasible_iff.mp hκA_feas).1
  have _ : IsMarkovKernel κA := hκA_mom.isMarkovKernel
  have hP_mom : ∀ i, HasLpMoment 2 (P_A i) :=
    (discreteNominal_hasKernelLpMoment_iff (by norm_num) twoPointWeights_pos
      twoPointWeights_sum).mp hκA_mom
  have hP_prob : ∀ i, IsProbabilityMeasure (P_A i) := fun i ↦ (hP_mom i).isProbabilityMeasure
  let PbarA : Measure (Fin 1 → ℝ) := ∑ i : Fin 2, ENNReal.ofReal (twoPointWeights i) • P_A i
  have hPbarA_eq : PbarA = κA ∘ₘ μ := by
    dsimp only [PbarA, μ]
    rw [twoPointNominal_def,
      discreteNominal_comp (fun i ↦ (twoPointWeights_pos i).le) twoPointWeights_sum κA]
  have hPbarA_mom : HasLpMoment 2 PbarA := by
    rw [hPbarA_eq]
    exact hκA_mom.hasLpMoment_comp
  have hPbarA_prob : IsProbabilityMeasure PbarA := hPbarA_mom.isProbabilityMeasure
  have hPbarA_wass : PbarA ∈ WassFeasible μ 2 ζ := by
    rw [hPbarA_eq]
    have hmem := avgFeasible_subset_wassMarginalFeasible (by norm_num) hζ.le
      (twoPointNominal_hasLpMoment (by norm_num) a) hκA_feas
    exact mem_wassFeasible_iff.mpr
      ⟨(mem_wassMarginalFeasible_iff.mp hmem).1.hasLpMoment_comp,
        (mem_wassMarginalFeasible_iff.mp hmem).2⟩
  have hPbarA_le_W : diffEnt PbarA ≤ wmepValue μ 2 ζ := by
    rw [wmepValue_eq_wmepMarginalValue (by norm_num) μ, wmepMarginalValue_def]
    exact le_trans (le_iSup (fun _ ↦ diffEnt PbarA) hPbarA_wass)
      (le_iSup (fun ν ↦ ⨆ _ : ν ∈ WassFeasible μ 2 ζ, diffEnt ν) PbarA)
  have hcond_eq : condDiffEnt μ κA =
      ∑ i : Fin 2, (twoPointWeights i : EReal) * diffEnt (P_A i) := by
    dsimp only [μ]
    rw [twoPointNominal_def, discreteNominal_condDiffEnt (by norm_num) twoPointWeights_pos
      twoPointWeights_sum hκA_mom]
  have hP_fin : ∀ i, diffEnt (P_A i) ≠ ⊥ := by
    intro i hbot
    have h1 := hcond_eq
    dsimp only [μ, κA] at h1
    rw [hκA_cond, hval_eq, Fin.sum_univ_two, twoPointWeights_apply 0,
      twoPointWeights_apply 1] at h1
    fin_cases i
    · change diffEnt (P_A 0) = ⊥ at hbot
      rw [hbot, EReal.coe_mul_bot_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        EReal.bot_add] at h1
      exact EReal.coe_ne_bot _ h1
    · change diffEnt (P_A 1) = ⊥ at hbot
      rw [hbot, EReal.coe_mul_bot_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        EReal.add_bot] at h1
      exact EReal.coe_ne_bot _ h1
  have hPbarA_fin : diffEnt PbarA ≠ ⊥ := by
    have hle := condDiffEnt_le_diffEnt (by norm_num : (1 : ℝ) ≤ 2) hκA_mom
    rw [← hPbarA_eq] at hle
    dsimp only [μ, κA] at hle
    rw [hκA_cond, hval_eq] at hle
    intro hbot
    rw [hbot] at hle
    exact absurd hle (not_le_of_gt (EReal.bot_lt_coe _))
  have hne : P_A 0 ≠ PbarA := by
    intro heq
    have h01 : P_A 0 = P_A 1 := by
      have hS : ∀ s : Set (Fin 1 → ℝ), P_A 0 s = PbarA s := fun s ↦ congrArg (fun m ↦ m s) heq
      refine Measure.ext fun s _ ↦ ?_
      have hs := hS s
      simp only [PbarA, Fin.sum_univ_two, FunLike.coe_add, Pi.add_apply,
        smul_apply, smul_eq_mul, twoPointWeights_apply] at hs
      have hfin0 : P_A 0 s ≠ ⊤ := measure_ne_top (P_A 0) s
      have hadd : ENNReal.ofReal (1 / 2) * P_A 0 s + ENNReal.ofReal (1 / 2) * P_A 0 s =
          P_A 0 s := by
        rw [← add_mul, ← two_mul]
        have h2 : ENNReal.ofReal (1 / 2) * (2 : ℝ≥0∞) = 1 := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
        rw [mul_comm (2 : ℝ≥0∞) _, h2, one_mul]
      have hs' := hs
      conv_lhs at hs' => rw [← hadd]
      have hne_top : ENNReal.ofReal (1 / 2) * P_A 0 s ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin0
      have hmul_eq := (ENNReal.add_right_inj hne_top).mp hs'
      have hc0 : ENNReal.ofReal (1 / 2) ≠ 0 := by simp
      exact (ENNReal.mul_right_inj hc0 ENNReal.ofReal_ne_top).mp hmul_eq
    let S : Set (Fin 1 → ℝ) := {v | 0 < v 0 ∧ v 0 < 1}
    have hS_meas : MeasurableSet S :=
      (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
        (measurableSet_lt (measurable_pi_apply 0) measurable_const)
    have hκ_eq := gaussianNoiseKernel_eq_genGaussianKernel (d := 1) hζ
    have hP0_eq : P_A 0 = volume.withDensity (fun v ↦ ENNReal.ofReal
        (genGaussianDensity 1 2 ζ (twoPointPoints a 0) v)) := by
      dsimp only [P_A, κA]
      rw [hκ_eq, genGaussianKernel_apply]
    have hP1_eq : P_A 1 = volume.withDensity (fun v ↦ ENNReal.ofReal
        (genGaussianDensity 1 2 ζ (twoPointPoints a 1) v)) := by
      dsimp only [P_A, κA]
      rw [hκ_eq, genGaussianKernel_apply]
    have hS_eq := congrArg (fun m : Measure (Fin 1 → ℝ) ↦ m S) h01
    rw [hP0_eq, hP1_eq, withDensity_apply _ hS_meas, withDensity_apply _ hS_meas] at hS_eq
    have hlt_dens : ∀ v ∈ S,
        ENNReal.ofReal (genGaussianDensity 1 2 ζ (twoPointPoints a 0) v) <
        ENNReal.ofReal (genGaussianDensity 1 2 ζ (twoPointPoints a 1) v) := by
      intro v hv
      have hc : 0 < amepOptConst 1 2 ζ := amepOptConst_pos (d := 1) (by norm_num) hζ
      have hpos1 : 0 < genGaussianDensity 1 2 ζ (twoPointPoints a 1) v := by
        rw [genGaussianDensity_def]
        exact mul_pos (inv_pos.mpr hc) (Real.exp_pos _)
      refine (ENNReal.ofReal_lt_ofReal_iff hpos1).mpr ?_
      rw [genGaussianDensity_def, genGaussianDensity_def]
      refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (inv_pos.mpr hc)
      have hdiff : lpVecNormPow 2 (twoPointPoints a 1 - v) <
          lpVecNormPow 2 (twoPointPoints a 0 - v) := by
        rw [lpVecNormPow_apply, lpVecNormPow_apply, Fin.sum_univ_one, Fin.sum_univ_one]
        simp only [Real.rpow_two, Pi.sub_apply, twoPointPoints_zero, twoPointPoints_one, sq_abs]
        nlinarith [hv.1, ha]
      have hcoeff : (0 : ℝ) < (1 : ℝ) / (2 * ζ ^ 2) := by positivity
      have := mul_lt_mul_of_pos_left hdiff hcoeff
      simpa using this
    have hS_pos : 0 < volume S := by
      have hpre : S = (⇑(MeasurableEquiv.funUnique (Fin 1) ℝ)) ⁻¹' Set.Ioo (0 : ℝ) 1 := by
        ext v; simp [S, Set.mem_Ioo]
      have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
      have heq : volume S = volume (Set.Ioo (0 : ℝ) 1) := by
        rw [hpre]
        exact hmp.measure_preimage measurableSet_Ioo.nullMeasurableSet
      rw [heq]
      simp [Real.volume_Ioo]
    have hS_lt_top : (∫⁻ v in S, ENNReal.ofReal
        (genGaussianDensity 1 2 ζ (twoPointPoints a 0) v) ∂volume) ≠ ⊤ := by
      have hle1 : (∫⁻ v in S, ENNReal.ofReal
          (genGaussianDensity 1 2 ζ (twoPointPoints a 0) v) ∂volume) ≤ (P_A 0) S := by
        rw [hP0_eq, withDensity_apply _ hS_meas]
      exact (lt_of_le_of_lt hle1 (measure_lt_top (P_A 0) S)).ne
    have hS_ne : (∫⁻ v in S, ENNReal.ofReal
        (genGaussianDensity 1 2 ζ (twoPointPoints a 0) v) ∂volume) <
        (∫⁻ v in S, ENNReal.ofReal
          (genGaussianDensity 1 2 ζ (twoPointPoints a 1) v) ∂volume) := by
      have hfun : (fun v ↦ ENNReal.ofReal (genGaussianDensity 1 2 ζ (twoPointPoints a 1) v)) =
          fun v ↦ ENNReal.ofReal ((amepOptConst 1 2 ζ)⁻¹ *
            Real.exp (-((1 : ℝ) / (2 * ζ ^ 2)) * lpVecNormPow 2 (twoPointPoints a 1 - v))) := by
        funext v
        rw [genGaussianDensity_def]
        norm_num
      have hm1 : Measurable (fun v ↦ ENNReal.ofReal
          (genGaussianDensity 1 2 ζ (twoPointPoints a 1) v)) := by
        rw [hfun]
        exact (((measurable_lpVecNormPow 2).comp
          (measurable_const.sub measurable_id)).const_mul _).exp.const_mul _ |>.ennreal_ofReal
      exact MeasureTheory.setLIntegral_strict_mono hS_meas hS_pos.ne' hm1 hS_lt_top
        (ae_of_all _ hlt_dens)
    exact hS_ne.ne hS_eq
  have hkl_pos : 0 < klDiv (P_A 0) PbarA := by
    by_contra hle
    have h0 : klDiv (P_A 0) PbarA = 0 := le_antisymm (not_lt.mp hle) (by positivity)
    exact hne ((klDiv_eq_zero_iff).mp h0)
  have hjs_pos : (0 : ℝ≥0∞) < weightedJS twoPointWeights P_A := by
    rw [weightedJS_def, Fin.sum_univ_two]
    have h0 : (0 : ℝ≥0∞) < ENNReal.ofReal (twoPointWeights 0) * klDiv (P_A 0) PbarA :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (twoPointWeights_pos 0)).ne' hkl_pos.ne'
    exact lt_of_lt_of_le h0 le_self_add
  have hgap := gap_decomposition (by norm_num : (1 : ℝ) ≤ 2)
    (twoPointPoints_injective ha.ne') twoPointWeights_pos twoPointWeights_sum
    hP_mom hP_fin hPbarA_fin PbarA
  have hA_lt : amapValue μ 2 ζ < diffEnt PbarA := by
    have hjs_eq := hgap.2.1
    change (weightedJS twoPointWeights P_A : EReal) =
      diffEnt PbarA - ∑ i : Fin 2, (twoPointWeights i : EReal) * diffEnt (P_A i) at hjs_eq
    dsimp only [μ, κA] at hcond_eq
    rw [← hcond_eq, hκA_cond, hval_eq] at hjs_eq
    have hPbarA_top : diffEnt PbarA < ⊤ := diffEnt_lt_top_of_hasLpMoment (by norm_num) hPbarA_mom
    have hPbarA_coe : diffEnt PbarA = ((diffEnt PbarA).toReal : EReal) :=
      (EReal.coe_toReal hPbarA_top.ne hPbarA_fin).symm
    have hjs_pos_e : (0 : EReal) < (weightedJS twoPointWeights P_A : EReal) := by
      exact_mod_cast hjs_pos
    rw [hjs_eq, hPbarA_coe, ← EReal.coe_sub, EReal.coe_pos] at hjs_pos_e
    rw [show amapValue μ 2 ζ = amapValue (twoPointNominal a) 2 ζ from rfl,
      hval_eq, hPbarA_coe, EReal.coe_lt_coe_iff]
    linarith
  exact lt_of_lt_of_le hA_lt hPbarA_le_W

end GibbsSolution

end Papers.arxiv_2611_12752

