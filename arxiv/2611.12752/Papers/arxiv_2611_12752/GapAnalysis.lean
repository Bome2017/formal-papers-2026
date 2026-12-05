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

public import Papers.arxiv_2611_12752.AMEP

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import TauCeti.InformationTheory.KullbackLeibler.Tilted

/-!
# Cost of Dependence: Entropy Gap Between A-MEP and W-MEP

Formalization of `sections/gap_analysis.tex` from `arXiv:2611.12752v1`:
marginal equivalence between average-transport and Wasserstein-ball feasible sets
(`proposition:marginal_equivalence`), common average-transport representation of `A_ζ` and `W_ζ`
(`corrollary:common_representation`), the information-gap representation and sandwich bounds
`I_A ≤ Δ ≤ I_W` (`theorem:information_gap`), and explicit Euclidean upper bounds
`Δ ≤ d log(1 + m_p(X) / ζ)` (`corollary:euclidean-gap-bounds`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real InformationTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2611_12752

section MarginalEquivalence

variable {d : ℕ}

/-- **Marginal equivalence** (`proposition:marginal_equivalence`): for any `1 ≤ p`, `0 ≤ ζ`,
nominal distribution `μ ∈ 𝒫ₚ(ℝᵈ)`, and functional `F : Measure (Fin d → ℝ) → EReal`, optimizing
`F (κ ∘ₘ μ)` over `κ ∈ AvgFeasible μ p ζ` yields the same supremum as optimizing `F ν` over
`ν ∈ WassFeasible μ p ζ`. -/
theorem marginal_equivalence {p ζ : ℝ} (hp : 1 ≤ p) (hζ : 0 ≤ ζ)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment p μ)
    (F : Measure (Fin d → ℝ) → EReal) :
    (⨆ κ ∈ AvgFeasible μ p ζ, F (κ ∘ₘ μ)) = ⨆ ν ∈ WassFeasible μ p ζ, F ν := by
  have hp0 : 0 < p := by linarith
  have hμP : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun κ hκ ↦ ?_
    have hκW := avgFeasible_subset_wassMarginalFeasible hp hζ hμ hκ
    have hν : κ ∘ₘ μ ∈ WassFeasible μ p ζ :=
      mem_wassFeasible_iff.mpr ⟨(mem_wassMarginalFeasible_iff.mp hκW).1.hasLpMoment_comp,
        (mem_wassMarginalFeasible_iff.mp hκW).2⟩
    exact le_trans (le_iSup (fun _ : κ ∘ₘ μ ∈ WassFeasible μ p ζ ↦ F (κ ∘ₘ μ)) hν)
      (le_iSup (fun ν ↦ ⨆ _ : ν ∈ WassFeasible μ p ζ, F ν) (κ ∘ₘ μ))
  · refine iSup₂_le fun ν hν ↦ ?_
    have hν_mem := mem_wassFeasible_iff.mp hν
    have hνP : IsProbabilityMeasure ν := hν_mem.1.isProbabilityMeasure
    obtain ⟨γ, hγ, hγ_opt⟩ := exists_optimal_coupling_fin hp (μ := μ) (ν := ν)
    have hγP : IsProbabilityMeasure γ := ⟨by
      have := congrArg (fun m : Measure (Fin d → ℝ) ↦ m Set.univ) hγ.fst_eq
      rwa [Measure.fst_apply MeasurableSet.univ, measure_univ] at this⟩
    let κ : Kernel (Fin d → ℝ) (Fin d → ℝ) := γ.condKernel
    have hκM : IsMarkovKernel κ := Measure.instIsMarkovKernelCondKernel γ
    have hcomp_eq : μ ⊗ₘ κ = γ := by
      have h1 : γ.fst = μ := hγ.fst_eq
      rw [← h1]
      exact γ.disintegrate γ.condKernel
    have hsnd_eq : κ ∘ₘ μ = ν := by
      rw [← Measure.snd_compProd, hcomp_eq]
      exact hγ.snd_eq
    have hcost_lint : ∫⁻ z, ENNReal.ofReal (lpVecNormPow p (z.1 - z.2)) ∂(μ ⊗ₘ κ) ≤
        ENNReal.ofReal (ζ ^ p) := by
      rw [hcomp_eq, hγ_opt, ← ENNReal.ofReal_rpow_of_nonneg hζ hp0.le]
      exact ENNReal.rpow_le_rpow hν_mem.2 hp0.le
    have hint_cost : Integrable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
        lpVecNormPow p (z.1 - z.2)) (μ ⊗ₘ κ) := by
      refine ⟨((measurable_lpVecNormPow p).comp
        (measurable_fst.sub measurable_snd)).aestronglyMeasurable, ?_⟩
      refine lt_of_le_of_lt (le_trans (lintegral_mono fun z ↦ ?_) hcost_lint)
        ENNReal.ofReal_lt_top
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (lpVecNormPow_nonneg p _)]
    have hcost_le : avgTransportCost p μ κ ≤ ζ ^ p := by
      rw [avgTransportCost_def]
      have hof : ENNReal.ofReal (∫ z, lpVecNormPow p (z.1 - z.2) ∂(μ ⊗ₘ κ)) ≤
          ENNReal.ofReal (ζ ^ p) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_cost
          (ae_of_all _ fun z ↦ lpVecNormPow_nonneg p _)]
        exact hcost_lint
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hof
    have hκ_mom : HasKernelLpMoment p μ κ := by
      refine hasKernelLpMoment_iff.mpr ⟨hκM, ?_⟩
      rw [hsnd_eq]
      exact hν_mem.1
    have hκ_feas : κ ∈ AvgFeasible μ p ζ := mem_avgFeasible_iff.mpr ⟨hκ_mom, hcost_le⟩
    rw [← hsnd_eq]
    exact le_trans (le_iSup (fun _ : κ ∈ AvgFeasible μ p ζ ↦ F (κ ∘ₘ μ)) hκ_feas)
      (le_iSup (fun κ' ↦ ⨆ _ : κ' ∈ AvgFeasible μ p ζ, F (κ' ∘ₘ μ)) κ)

/-- Real-valued functional version of `marginal_equivalence`
(`proposition:marginal_equivalence`). -/
theorem marginal_equivalence_real {p ζ : ℝ} (hp : 1 ≤ p) (hζ : 0 ≤ ζ)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment p μ)
    (F : Measure (Fin d → ℝ) → ℝ) :
    (⨆ κ ∈ AvgFeasible μ p ζ, ((F (κ ∘ₘ μ) : ℝ) : EReal)) =
      ⨆ ν ∈ WassFeasible μ p ζ, ((F ν : ℝ) : EReal) :=
  marginal_equivalence hp hζ hμ fun ν ↦ (F ν : EReal)

/-- **Common average-transport representation** (`corrollary:common_representation`):
both `W_ζ` and `A_ζ` are suprema over the same feasible kernel set `AvgFeasible μ p ζ`, with
`W_ζ = sup h(V)`, `A_ζ = sup (h(V) - I(X; V))`, and `A_ζ ≤ W_ζ`. -/
theorem common_representation {p ζ : ℝ} (hp : 1 ≤ p) (hζ : 0 ≤ ζ)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment p μ) :
    wmepValue μ p ζ = (⨆ κ ∈ AvgFeasible μ p ζ, diffEnt (κ ∘ₘ μ)) ∧
      amapValue μ p ζ =
        (⨆ κ ∈ AvgFeasible μ p ζ, diffEnt (κ ∘ₘ μ) - (jointMutualInfo μ κ : EReal)) ∧
      amapValue μ p ζ ≤ wmepValue μ p ζ := by
  have hμP : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hw : wmepValue μ p ζ = ⨆ κ ∈ AvgFeasible μ p ζ, diffEnt (κ ∘ₘ μ) := by
    rw [wmepValue_eq_wmepMarginalValue hp μ, wmepMarginalValue_def,
      marginal_equivalence hp hζ hμ diffEnt]
  have ha : amapValue μ p ζ =
      ⨆ κ ∈ AvgFeasible μ p ζ, diffEnt (κ ∘ₘ μ) - (jointMutualInfo μ κ : EReal) := by
    rw [amapValue_def]
    refine iSup_congr fun κ ↦ iSup_congr fun hκ ↦ ?_
    exact condDiffEnt_eq_diffEnt_sub_mutualInfo hp (mem_avgFeasible_iff.mp hκ).1
  exact ⟨hw, ha, amapValue_le_wmepValue hp hζ hμ⟩

end MarginalEquivalence

section InformationGap

variable {d : ℕ}

/-- Feasible A-MEP kernels that achieve the W-MEP optimal marginal entropy `W_ζ`. -/
def optWInfoSet (μ : Measure (Fin d → ℝ)) (p ζ : ℝ) : Set (Kernel (Fin d → ℝ) (Fin d → ℝ)) :=
  {κ | κ ∈ AvgFeasible μ p ζ ∧ diffEnt (κ ∘ₘ μ) = wmepValue μ p ζ}

theorem optWInfoSet_def (μ : Measure (Fin d → ℝ)) (p ζ : ℝ) :
    optWInfoSet μ p ζ = {κ | κ ∈ AvgFeasible μ p ζ ∧ diffEnt (κ ∘ₘ μ) = wmepValue μ p ζ} := by
  rw [optWInfoSet]

@[simp] theorem mem_optWInfoSet_iff {μ : Measure (Fin d → ℝ)} {p ζ : ℝ}
    {κ : Kernel (Fin d → ℝ) (Fin d → ℝ)} :
    κ ∈ optWInfoSet μ p ζ ↔ κ ∈ AvgFeasible μ p ζ ∧ diffEnt (κ ∘ₘ μ) = wmepValue μ p ζ := by
  rw [optWInfoSet]; rfl

/-- Minimum mutual information `I_W` among feasible kernels inducing an optimal W-MEP marginal. -/
def infInfoW (μ : Measure (Fin d → ℝ)) (p ζ : ℝ) : EReal :=
  ⨅ κ ∈ optWInfoSet μ p ζ, (jointMutualInfo μ κ : EReal)

theorem infInfoW_def (μ : Measure (Fin d → ℝ)) (p ζ : ℝ) :
    infInfoW μ p ζ = ⨅ κ ∈ optWInfoSet μ p ζ, (jointMutualInfo μ κ : EReal) := by
  rw [infInfoW]

/-- **Information-gap representation and bounds** (`theorem:information_gap`):
when A-MEP and W-MEP attain their optimal values at `κA ∈ AvgFeasible μ p ζ` and
`νW ∈ WassFeasible μ p ζ`, the entropy gap `Δ = W_ζ - A_ζ` satisfies
`Δ = (h(V_W) - h(V_A)) + I_A` and `I_A ≤ Δ ≤ I_W`. -/
theorem information_gap [NeZero d] {p ζ : ℝ} (hp : 1 ≤ p) (hζ : 0 < ζ)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment p μ)
    {κA : Kernel (Fin d → ℝ) (Fin d → ℝ)} (hκA : κA ∈ AvgFeasible μ p ζ)
    (hκA_opt : condDiffEnt μ κA = amapValue μ p ζ)
    {νW : Measure (Fin d → ℝ)} (hνW : νW ∈ WassFeasible μ p ζ)
    (hνW_opt : diffEnt νW = wmepValue μ p ζ) :
    let Δ := wmepValue μ p ζ - amapValue μ p ζ
    let I_A : EReal := (jointMutualInfo μ κA : EReal)
    let I_W := infInfoW μ p ζ
    Δ = (diffEnt νW - diffEnt (κA ∘ₘ μ)) + I_A ∧
      I_A ≤ Δ ∧ Δ ≤ I_W := by
  intro Δ I_A I_W
  have hμP : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hκA_mem := mem_avgFeasible_iff.mp hκA
  have hνW_mem := mem_wassFeasible_iff.mp hνW
  have hA_eq : amapValue μ p ζ = ((amepOptVal d p ζ : ℝ) : EReal) :=
    amep_optimal_value hp hζ hμ
  have hA_ne_bot : amapValue μ p ζ ≠ ⊥ := by rw [hA_eq]; exact EReal.coe_ne_bot _
  have hA_ne_top : amapValue μ p ζ ≠ ⊤ := by rw [hA_eq]; exact EReal.coe_ne_top _
  have hκA_comp : κA ∘ₘ μ ∈ WassFeasible μ p ζ := by
    have hW := mem_wassMarginalFeasible_iff.mp
      (avgFeasible_subset_wassMarginalFeasible hp hζ.le hμ hκA)
    exact mem_wassFeasible_iff.mpr ⟨hW.1.hasLpMoment_comp, hW.2⟩
  have hκA_comp_mem := mem_wassFeasible_iff.mp hκA_comp
  have hdiffA_lt_top : diffEnt (κA ∘ₘ μ) < ⊤ := diffEnt_lt_top_of_hasLpMoment hp hκA_comp_mem.1
  have hdiffW_lt_top : diffEnt νW < ⊤ := diffEnt_lt_top_of_hasLpMoment hp hνW_mem.1
  have hA_le_W : amapValue μ p ζ ≤ wmepValue μ p ζ := amapValue_le_wmepValue hp hζ.le hμ
  have hdiffW_ne_bot : diffEnt νW ≠ ⊥ := by
    intro hbot
    rw [← hνW_opt, hbot] at hA_le_W
    exact hA_ne_bot (le_bot_iff.mp hA_le_W)
  have hdiffW_ne_top : diffEnt νW ≠ ⊤ := hdiffW_lt_top.ne
  have hcond_eq := condDiffEnt_eq_diffEnt_sub_mutualInfo hp hκA_mem.1
  have hIA_ne_top : jointMutualInfo μ κA ≠ ⊤ := by
    intro htop
    rw [htop, EReal.coe_ennreal_top, EReal.sub_top] at hcond_eq
    rw [← hκA_opt, hcond_eq] at hA_ne_bot
    exact hA_ne_bot rfl
  have hdiffA_ne_bot : diffEnt (κA ∘ₘ μ) ≠ ⊥ := by
    intro hbot
    rw [hbot, EReal.bot_sub] at hcond_eq
    rw [← hκA_opt, hcond_eq] at hA_ne_bot
    exact hA_ne_bot rfl
  have hdiffA_ne_top : diffEnt (κA ∘ₘ μ) ≠ ⊤ := hdiffA_lt_top.ne
  set a : ℝ := (diffEnt (κA ∘ₘ μ)).toReal
  set w : ℝ := (diffEnt νW).toReal
  set iA : ℝ := (jointMutualInfo μ κA).toReal
  have ha_coe : diffEnt (κA ∘ₘ μ) = (a : EReal) :=
    (EReal.coe_toReal hdiffA_ne_top hdiffA_ne_bot).symm
  have hw_coe : diffEnt νW = (w : EReal) := (EReal.coe_toReal hdiffW_ne_top hdiffW_ne_bot).symm
  have hiA_coe : I_A = (iA : EReal) := (EReal.coe_ennreal_toReal hIA_ne_top).symm
  have hA_coe : amapValue μ p ζ = ((a - iA : ℝ) : EReal) := by
    dsimp only [I_A] at hiA_coe
    rw [← hκA_opt, hcond_eq, ha_coe, hiA_coe, ← EReal.coe_sub]
  have hW_coe : wmepValue μ p ζ = (w : EReal) := by rw [← hνW_opt, hw_coe]
  have hΔ_coe : Δ = ((w - (a - iA) : ℝ) : EReal) := by
    dsimp only [Δ]
    rw [hW_coe, hA_coe, ← EReal.coe_sub]
  have hrep : Δ = (diffEnt νW - diffEnt (κA ∘ₘ μ)) + I_A := by
    rw [hΔ_coe, hw_coe, ha_coe, hiA_coe, ← EReal.coe_sub, ← EReal.coe_add]
    congr 1
    ring
  have ha_le_w : a ≤ w := by
    have hle : diffEnt (κA ∘ₘ μ) ≤ diffEnt νW := by
      rw [hνW_opt, wmepValue_eq_wmepMarginalValue hp μ, wmepMarginalValue_def]
      exact le_trans (le_iSup (fun _ : κA ∘ₘ μ ∈ WassFeasible μ p ζ ↦ diffEnt (κA ∘ₘ μ)) hκA_comp)
        (le_iSup (fun ν ↦ ⨆ _ : ν ∈ WassFeasible μ p ζ, diffEnt ν) (κA ∘ₘ μ))
    rwa [ha_coe, hw_coe, EReal.coe_le_coe_iff] at hle
  have hIA_le : I_A ≤ Δ := by
    rw [hΔ_coe, hiA_coe, EReal.coe_le_coe_iff]
    linarith
  have hle_IW : Δ ≤ I_W := by
    dsimp only [I_W, infInfoW]
    refine le_iInf₂ fun κ hκ ↦ ?_
    have hκ_mem := mem_optWInfoSet_iff.mp hκ
    rcases eq_or_ne (jointMutualInfo μ κ) ⊤ with htop | hfin
    · rw [htop, EReal.coe_ennreal_top]
      exact le_top
    · have hcondκ := condDiffEnt_eq_diffEnt_sub_mutualInfo hp (mem_avgFeasible_iff.mp hκ_mem.1).1
      have hle_A : condDiffEnt μ κ ≤ amapValue μ p ζ := by
        rw [amapValue_def]
        exact le_trans
          (le_iSup (fun _ : κ ∈ AvgFeasible μ p ζ ↦ condDiffEnt μ κ) hκ_mem.1)
          (le_iSup (fun κ' ↦ ⨆ _ : κ' ∈ AvgFeasible μ p ζ, condDiffEnt μ κ') κ)
      rw [hcondκ, hκ_mem.2, hW_coe, hA_coe] at hle_A
      set iκ : ℝ := (jointMutualInfo μ κ).toReal
      have hiκ_coe : (jointMutualInfo μ κ : EReal) = (iκ : EReal) :=
        (EReal.coe_ennreal_toReal hfin).symm
      rw [hiκ_coe, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle_A
      rw [hΔ_coe, hiκ_coe, EReal.coe_le_coe_iff]
      linarith
  exact ⟨hrep, hIA_le, hle_IW⟩

end InformationGap

section EuclideanGapBounds

variable {d : ℕ}

private theorem integrable_lpVecNormPow_one {p : ℝ} (hp : 1 ≤ p)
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

private theorem integrable_lpVecNormPow_sub_const {p : ℝ} (hp : 1 ≤ p)
    {ν : Measure (Fin d → ℝ)} (hν : HasLpMoment p ν) (c : Fin d → ℝ) :
    Integrable (fun x : Fin d → ℝ ↦ lpVecNormPow p (x - c)) ν := by
  have hνP : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hsub : Measurable (fun x : Fin d → ℝ ↦ x - c) := measurable_id.sub_const c
  refine ((hν.integrable_lpVecNormPow.add (integrable_const (lpVecNormPow p c))).const_mul
    ((2 : ℝ) ^ p)).mono' ((measurable_lpVecNormPow p).comp hsub).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  change ‖lpVecNormPow p (x - c)‖ ≤ 2 ^ p * (lpVecNormPow p x + lpVecNormPow p c)
  rw [Real.norm_of_nonneg (lpVecNormPow_nonneg p _), show x - c = x + (-c) by ring]
  simpa only [lpVecNormPow_neg] using lpVecNormPow_add_le (by linarith : (0 : ℝ) ≤ p) x (-c)

/-- Centered `p`-moment radius `m_p(X) = (𝔼[‖X - 𝔼[X]‖_p^p])^{1/p}`
(`corollary:euclidean-gap-bounds`). -/
def lpCenterMoment (d : ℕ) (p : ℝ) (μ : Measure (Fin d → ℝ)) : ℝ :=
  (∫ x : Fin d → ℝ, lpVecNormPow p (x - ∫ y, y ∂μ) ∂μ) ^ (1 / p)

theorem lpCenterMoment_def (d : ℕ) (p : ℝ) (μ : Measure (Fin d → ℝ)) :
    lpCenterMoment d p μ =
      (∫ x : Fin d → ℝ, lpVecNormPow p (x - ∫ y, y ∂μ) ∂μ) ^ (1 / p) := by
  rw [lpCenterMoment]

theorem lpCenterMoment_nonneg (d : ℕ) (p : ℝ) (μ : Measure (Fin d → ℝ)) :
    0 ≤ lpCenterMoment d p μ :=
  Real.rpow_nonneg (integral_nonneg fun _ ↦ lpVecNormPow_nonneg p _) _

/-- Explicit upper bound `B_ζ(X) = d log(1 + m_p(X) / ζ)` (`corollary:euclidean-gap-bounds`). -/
def gapUpperBound (d : ℕ) (p : ℝ) (μ : Measure (Fin d → ℝ)) (ζ : ℝ) : ℝ :=
  (d : ℝ) * Real.log (1 + lpCenterMoment d p μ / ζ)

theorem gapUpperBound_def (d : ℕ) (p : ℝ) (μ : Measure (Fin d → ℝ)) (ζ : ℝ) :
    gapUpperBound d p μ ζ = (d : ℝ) * Real.log (1 + lpCenterMoment d p μ / ζ) := by
  rw [gapUpperBound]

theorem klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le (μ := μ) (ν := ν) e.measurable) ?_
  have h := klDiv_map_le (μ := μ.map e) (ν := ν.map e) e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id,
    Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id] at h

/-- Translation invariance of differential entropy on `ℝᵈ`: `h(ν ∘ (· - c)⁻¹) = h(ν)`. -/
theorem diffEnt_map_sub {p : ℝ} (hp : 1 ≤ p) {ν : Measure (Fin d → ℝ)} (hν : HasLpMoment p ν)
    (c : Fin d → ℝ) :
    diffEnt (ν.map fun v ↦ v - c) = diffEnt ν := by
  have hνP : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let e : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) := Homeomorph.toMeasurableEquiv (Homeomorph.subRight c)
  have he_coe : (⇑e : (Fin d → ℝ) → (Fin d → ℝ)) = fun v ↦ v - c := rfl
  have hmap_eq : (ν.map fun v ↦ v - c) = ν.map (⇑e) := by rw [he_coe]
  have hν_mapP : IsProbabilityMeasure (ν.map e) :=
    ⟨by rw [Measure.map_apply e.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hν_map_mom : HasLpMoment p (ν.map e) := by
    refine hasLpMoment_iff.mpr ⟨hν_mapP, ?_⟩
    rw [integrable_map_measure (measurable_lpVecNormPow p).aestronglyMeasurable
      e.measurable.aemeasurable]
    exact integrable_lpVecNormPow_sub_const hp hν c
  let f : (Fin d → ℝ) → ℝ := fun v ↦ -lpVecNormPow 1 v
  let g : (Fin d → ℝ) → ℝ := fun v ↦ f (v - c)
  have hf_vol : Integrable (fun v ↦ Real.exp (f v)) volume := integrable_exp_neg_lpVecNormPow
  have hg_vol : Integrable (fun v ↦ Real.exp (g v)) volume :=
    (measurePreserving_sub_right volume c).integrable_comp_of_integrable hf_vol
  have hf_map : Integrable f (ν.map e) := (integrable_lpVecNormPow_one hp hν_map_mom).neg
  have hg_ν : Integrable g ν := by
    have h1 :=
      (integrable_map_measure hf_map.aestronglyMeasurable e.measurable.aemeasurable).mp hf_map
    simpa [g, Function.comp_def, he_coe] using h1
  have hZ : ∫ v, Real.exp (g v) ∂volume = ∫ v, Real.exp (f v) ∂volume := by
    have hmp : MeasurePreserving (⇑e) volume volume := measurePreserving_sub_right volume c
    simpa [g, he_coe] using hmp.integral_comp' (fun v ↦ Real.exp (f v))
  have hI : ∫ v, g v ∂ν = ∫ v, f v ∂(ν.map e) := by
    rw [integral_map e.measurable.aemeasurable hf_map.aestronglyMeasurable]
    simp [g, he_coe]
  have htilt : (volume.tilted g).map e = volume.tilted f := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply e.measurable hs, tilted_apply' _ _ (e.measurable hs),
      tilted_apply' _ _ hs, hZ]
    have hmp := measurePreserving_sub_right volume c
    have h1 := hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding
      (fun y ↦ ENNReal.ofReal (Real.exp (f y) / ∫ w, Real.exp (f w) ∂volume)) s
    simpa [g, he_coe] using h1
  rw [hmap_eq, diffEnt_def, diffEnt_def,
    relDiffEntropy_eq_sub_klDiv_tilted hf_vol hf_map,
    relDiffEntropy_eq_sub_klDiv_tilted hg_vol hg_ν,
    hI, hZ, ← htilt, klDiv_map_measurableEquiv e ν (volume.tilted g)]

/-- Minkowski bound for centered `p`-moment under a `W_p`-ball constraint
(`corollary:euclidean-gap-bounds`). -/
theorem minkowski_centered_moment_le {p ζ : ℝ} (hp : 1 ≤ p) (hζ : 0 ≤ ζ)
    {μ ν : Measure (Fin d → ℝ)} (hμ : HasLpMoment p μ) (hν : ν ∈ WassFeasible μ p ζ) :
    ∫ v : Fin d → ℝ, lpVecNormPow p (v - ∫ y, y ∂μ) ∂ν ≤ (ζ + lpCenterMoment d p μ) ^ p := by
  have hp0 : 0 < p := by linarith
  have hμP : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hν_mem := mem_wassFeasible_iff.mp hν
  have hνP : IsProbabilityMeasure ν := hν_mem.1.isProbabilityMeasure
  let c : Fin d → ℝ := ∫ y, y ∂μ
  obtain ⟨γ, hγ, hγ_opt⟩ := exists_optimal_coupling_fin hp (μ := μ) (ν := ν)
  have hγP : IsProbabilityMeasure γ := ⟨by
    have := congrArg (fun m : Measure (Fin d → ℝ) ↦ m Set.univ) hγ.fst_eq
    rwa [Measure.fst_apply MeasurableSet.univ, measure_univ] at this⟩
  let q := ENNReal.ofReal p
  have hq1 : 1 ≤ q := by simpa [q] using ENNReal.ofReal_le_ofReal hp
  let _ : Fact (1 ≤ q) := ⟨hq1⟩
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hqtop : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hqr : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  let f₁ : (Fin d → ℝ) × (Fin d → ℝ) → PiLp q (fun _ : Fin d ↦ ℝ) :=
    fun z ↦ WithLp.toLp q (z.2 - z.1)
  let f₂ : (Fin d → ℝ) × (Fin d → ℝ) → PiLp q (fun _ : Fin d ↦ ℝ) :=
    fun z ↦ WithLp.toLp q (z.1 - c)
  have hf₁_meas : Measurable f₁ :=
    (MeasurableEquiv.toLp q (Fin d → ℝ)).measurable.comp (measurable_snd.sub measurable_fst)
  have hf₂_meas : Measurable f₂ :=
    (MeasurableEquiv.toLp q (Fin d → ℝ)).measurable.comp (measurable_fst.sub measurable_const)
  have hnorm₁ : ∀ z, ‖f₁ z‖ₑ ^ p = ENNReal.ofReal (lpVecNormPow p (z.1 - z.2)) := fun z ↦ by
    have h1 : ‖f₁ z‖ₑ = ENNReal.ofReal (lpVecNorm p (z.1 - z.2)) := by
      have hed := edist_toLp_eq_ofReal_lpVecNorm hp (z.2 - z.1) 0
      change ‖f₁ z‖ₑ = ENNReal.ofReal (lpVecNorm p (z.1 - z.2))
      have hed' : ‖f₁ z‖ₑ = ENNReal.ofReal (lpVecNorm p (z.2 - z.1)) := by
        simpa [f₁, eDist_eq_eNorm_sub] using hed
      rw [hed', lpVecNorm_def, lpVecNorm_def, show z.2 - z.1 = -(z.1 - z.2) by ring,
        lpVecNormPow_neg]
    rw [h1, ENNReal.ofReal_rpow_of_nonneg (lpVecNorm_nonneg p _) hp0.le,
      lpVecNormPow_rpow_one_div p hp0]
  have hnorm₂ : ∀ z, ‖f₂ z‖ₑ ^ p = ENNReal.ofReal (lpVecNormPow p (z.1 - c)) := fun z ↦ by
    have h2 : ‖f₂ z‖ₑ = ENNReal.ofReal (lpVecNorm p (z.1 - c)) := by
      have hed := edist_toLp_eq_ofReal_lpVecNorm hp (z.1 - c) 0
      simpa [f₂, eDist_eq_eNorm_sub] using hed
    rw [h2, ENNReal.ofReal_rpow_of_nonneg (lpVecNorm_nonneg p _) hp0.le,
      lpVecNormPow_rpow_one_div p hp0]
  have hnorm₁₂ : ∀ z, ‖f₁ z + f₂ z‖ₑ ^ p = ENNReal.ofReal (lpVecNormPow p (z.2 - c)) := fun z ↦ by
    have hsum : f₁ z + f₂ z = WithLp.toLp q (z.2 - c) := by
      ext i
      simp [f₁, f₂]
    have h3 : ‖f₁ z + f₂ z‖ₑ = ENNReal.ofReal (lpVecNorm p (z.2 - c)) := by
      rw [hsum]
      have hed := edist_toLp_eq_ofReal_lpVecNorm hp (z.2 - c) 0
      simpa [eDist_eq_eNorm_sub] using hed
    rw [h3, ENNReal.ofReal_rpow_of_nonneg (lpVecNorm_nonneg p _) hp0.le,
      lpVecNormPow_rpow_one_div p hp0]
  have heLp_rpow : ∀ {g : (Fin d → ℝ) × (Fin d → ℝ) → PiLp q (fun _ : Fin d ↦ ℝ)},
      Measurable g → eLpNorm g q γ ^ p = ∫⁻ z, ‖g z‖ₑ ^ p ∂γ := fun {g} hg ↦ by
    rw [eLpNorm_eq_eLpNorm' hq0 hqtop hg.aestronglyMeasurable,
      ← hqr, ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' (ENNReal.toReal_pos hq0 hqtop), hqr]
  have heLp₁ : eLpNorm f₁ q γ = wpDist p μ ν := by
    have hpow : (eLpNorm f₁ q γ) ^ p = wpDist p μ ν ^ p := by
      rw [heLp_rpow hf₁_meas]
      simp_rw [hnorm₁]
      exact hγ_opt
    exact le_antisymm ((ENNReal.rpow_le_rpow_iff hp0).mp hpow.le)
      ((ENNReal.rpow_le_rpow_iff hp0).mp hpow.symm.le)
  have hint_μc : Integrable (fun x : Fin d → ℝ ↦ lpVecNormPow p (x - c)) μ :=
    integrable_lpVecNormPow_sub_const hp hμ c
  have hint_νc : Integrable (fun v : Fin d → ℝ ↦ lpVecNormPow p (v - c)) ν :=
    integrable_lpVecNormPow_sub_const hp hν_mem.1 c
  have heLp₂ : eLpNorm f₂ q γ = ENNReal.ofReal (lpCenterMoment d p μ) := by
    have hpow : (eLpNorm f₂ q γ) ^ p = ENNReal.ofReal (lpCenterMoment d p μ) ^ p := by
      rw [heLp_rpow hf₂_meas]
      simp_rw [hnorm₂]
      have hmap : ∫⁻ z, ENNReal.ofReal (lpVecNormPow p (z.1 - c)) ∂γ =
          ∫⁻ x, ENNReal.ofReal (lpVecNormPow p (x - c)) ∂μ := by
        have h1 : μ = γ.map Prod.fst := hγ.fst_eq.symm
        rw [h1]
        exact (lintegral_map
          (f := fun x ↦ ENNReal.ofReal (lpVecNormPow p (x - c)))
          ((measurable_lpVecNormPow p).comp (measurable_id.sub_const c)).ennreal_ofReal
          measurable_fst).symm
      rw [hmap, ← ofReal_integral_eq_lintegral_ofReal hint_μc
        (ae_of_all _ fun _ ↦ lpVecNormPow_nonneg p _)]
      conv_rhs =>
        rw [ENNReal.ofReal_rpow_of_nonneg (lpCenterMoment_nonneg d p μ) hp0.le,
          lpCenterMoment_def, ← Real.rpow_mul (integral_nonneg fun _ ↦ lpVecNormPow_nonneg p _),
          one_div_mul_cancel hp0.ne', Real.rpow_one]
    exact le_antisymm ((ENNReal.rpow_le_rpow_iff hp0).mp hpow.le)
      ((ENNReal.rpow_le_rpow_iff hp0).mp hpow.symm.le)
  have heLp₁₂ : eLpNorm (f₁ + f₂) q γ ≤ eLpNorm f₁ q γ + eLpNorm f₂ q γ :=
    eLpNorm_add_le hq1
  have hsum_le : eLpNorm (f₁ + f₂) q γ ≤ ENNReal.ofReal (ζ + lpCenterMoment d p μ) := by
    refine heLp₁₂.trans ?_
    rw [heLp₁, heLp₂, ENNReal.ofReal_add hζ (lpCenterMoment_nonneg d p μ)]
    exact add_le_add_left hν_mem.2 _
  have hpow_le : (eLpNorm (f₁ + f₂) q γ) ^ p ≤ ENNReal.ofReal ((ζ + lpCenterMoment d p μ) ^ p) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (add_nonneg hζ (lpCenterMoment_nonneg d p μ)) hp0.le]
    exact ENNReal.rpow_le_rpow hsum_le hp0.le
  rw [heLp_rpow (hf₁_meas.add hf₂_meas)] at hpow_le
  have hnorm_sum : (fun z ↦ ‖(f₁ + f₂) z‖ₑ ^ p) =
      fun z ↦ ENNReal.ofReal (lpVecNormPow p (z.2 - c)) := by
    funext z
    exact hnorm₁₂ z
  rw [hnorm_sum] at hpow_le
  have hmap_ν : ∫⁻ z, ENNReal.ofReal (lpVecNormPow p (z.2 - c)) ∂γ =
      ∫⁻ v, ENNReal.ofReal (lpVecNormPow p (v - c)) ∂ν := by
    have h2 : ν = γ.map Prod.snd := hγ.snd_eq.symm
    rw [h2]
    exact (lintegral_map
      (f := fun v ↦ ENNReal.ofReal (lpVecNormPow p (v - c)))
      ((measurable_lpVecNormPow p).comp (measurable_id.sub_const c)).ennreal_ofReal
      measurable_snd).symm
  rw [hmap_ν, ← ofReal_integral_eq_lintegral_ofReal hint_νc
    (ae_of_all _ fun _ ↦ lpVecNormPow_nonneg p _)] at hpow_le
  have hm := lpCenterMoment_nonneg d p μ
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hpow_le

/-- **Explicit entropy-gap bounds on `ℝᵈ`** (`corollary:euclidean-gap-bounds`):
for `d ≥ 1`, `1 ≤ p`, `0 < ζ`, and `μ ∈ 𝒫ₚ(ℝᵈ)`,
`I(X; X + Z) ≤ Δ ≤ min { I_W, d log(1 + m_p(X) / ζ) } ≤ d log(1 + m_p(X) / ζ)`. -/
theorem euclidean_gap_bounds [NeZero d] {p ζ : ℝ} (hp : 1 ≤ p) (hζ : 0 < ζ)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment p μ) :
    let κA := genGaussianKernel d p ζ
    let Δ := wmepValue μ p ζ - amapValue μ p ζ
    let I_A : EReal := (jointMutualInfo μ κA : EReal)
    let I_W := infInfoW μ p ζ
    let B := gapUpperBound d p μ ζ
    I_A ≤ Δ ∧ Δ ≤ min I_W (B : EReal) ∧ min I_W (B : EReal) ≤ (B : EReal) := by
  intro κA Δ I_A I_W B
  have hp0 : 0 < p := by linarith
  have hμP : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hoptA := amep_optimal_kernel hp hζ hμ
  have hA_val : amapValue μ p ζ = ((amepOptVal d p ζ : ℝ) : EReal) :=
    amep_optimal_value hp hζ hμ
  have hA_ne_bot : amapValue μ p ζ ≠ ⊥ := by rw [hA_val]; exact EReal.coe_ne_bot _
  let r : ℝ := ζ + lpCenterMoment d p μ
  have hr : 0 < r := add_pos_of_pos_of_nonneg hζ (lpCenterMoment_nonneg d p μ)
  let c : Fin d → ℝ := ∫ y, y ∂μ
  have hsub_meas : Measurable (fun v : Fin d → ℝ ↦ v - c) := measurable_id.sub_const c
  have hdir_mom : HasLpMoment p (Measure.dirac (0 : Fin d → ℝ)) :=
    hasLpMoment_iff.mpr ⟨inferInstance,
      integrable_dirac' (measurable_lpVecNormPow p).stronglyMeasurable eNorm_lt_top⟩
  have hW_le : wmepValue μ p ζ ≤ ((amepOptVal d p r : ℝ) : EReal) := by
    rw [wmepValue_eq_wmepMarginalValue hp μ, wmepMarginalValue_def]
    refine iSup₂_le fun ν hν ↦ ?_
    have hν_mem := mem_wassFeasible_iff.mp hν
    have hνP : IsProbabilityMeasure ν := hν_mem.1.isProbabilityMeasure
    let νc : Measure (Fin d → ℝ) := ν.map fun v ↦ v - c
    have hνcP : IsProbabilityMeasure νc :=
      ⟨by rw [Measure.map_apply hsub_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hνc_mom : HasLpMoment p νc := by
      refine hasLpMoment_iff.mpr ⟨hνcP, ?_⟩
      dsimp only [νc]
      rw [integrable_map_measure (measurable_lpVecNormPow p).aestronglyMeasurable
        hsub_meas.aemeasurable]
      exact integrable_lpVecNormPow_sub_const hp hν_mem.1 c
    let κc := Kernel.const (Fin d → ℝ) νc
    have hκc_cost : avgTransportCost p (Measure.dirac 0) κc ≤ r ^ p := by
      rw [avgTransportCost_def, Measure.compProd_const, integral_prod _ ?_]
      · have hdir : ∫ x : Fin d → ℝ,
            (∫ v : Fin d → ℝ, lpVecNormPow p (x - v) ∂νc) ∂Measure.dirac 0 =
            ∫ v : Fin d → ℝ, lpVecNormPow p (0 - v) ∂νc := by
          refine integral_dirac' _ 0 ?_
          have hsm : StronglyMeasurable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
              lpVecNormPow p (z.1 - z.2)) :=
            ((continuous_lpVecNormPow p hp0.le).comp
              (continuous_fst.sub continuous_snd)).stronglyMeasurable
          exact hsm.integral_prod_right'.measurable.stronglyMeasurable
        rw [hdir]
        have h0v : (fun v : Fin d → ℝ ↦ lpVecNormPow p (0 - v)) = fun v ↦ lpVecNormPow p v := by
          funext v; simp
        rw [h0v]
        dsimp only [νc]
        rw [integral_map hsub_meas.aemeasurable (measurable_lpVecNormPow p).aestronglyMeasurable]
        exact minkowski_centered_moment_le hp hζ.le hμ hν
      · exact integrable_lpVecNormPow_sub_of_coupling hp0.le ⟨Measure.fst_prod, Measure.snd_prod⟩
          hdir_mom hνc_mom
    have hκc_feas : κc ∈ AvgFeasible (Measure.dirac 0) p r := by
      refine mem_avgFeasible_iff.mpr ⟨hasKernelLpMoment_iff.mpr ⟨inferInstance, ?_⟩, hκc_cost⟩
      simpa [κc] using hνc_mom
    rw [← diffEnt_map_sub hp hν_mem.1 c, ← condDiffEnt_const (Measure.dirac 0) νc]
    have hle_sup : condDiffEnt (Measure.dirac 0) κc ≤
        amapValue (Measure.dirac (0 : Fin d → ℝ)) p r := by
      rw [amapValue_def]
      exact le_iSup₂_of_le κc hκc_feas le_rfl
    exact hle_sup.trans_eq (amep_optimal_value hp hr hdir_mom)
  have hA_le_W : amapValue μ p ζ ≤ wmepValue μ p ζ := amapValue_le_wmepValue hp hζ.le hμ
  have hW_ne_top : wmepValue μ p ζ ≠ ⊤ := (lt_of_le_of_lt hW_le (EReal.coe_lt_top _)).ne
  have hW_ne_bot : wmepValue μ p ζ ≠ ⊥ := fun hbot ↦ by
    rw [hbot] at hA_le_W; exact hA_ne_bot (le_bot_iff.mp hA_le_W)
  set w : ℝ := (wmepValue μ p ζ).toReal
  have hW_coe : wmepValue μ p ζ = (w : EReal) := (EReal.coe_toReal hW_ne_top hW_ne_bot).symm
  have hκA_comp : κA ∘ₘ μ ∈ WassFeasible μ p ζ := by
    have hW := mem_wassMarginalFeasible_iff.mp
      (avgFeasible_subset_wassMarginalFeasible hp hζ.le hμ hoptA.1)
    exact mem_wassFeasible_iff.mpr ⟨hW.1.hasLpMoment_comp, hW.2⟩
  have hdiffA_lt_top : diffEnt (κA ∘ₘ μ) < ⊤ :=
    diffEnt_lt_top_of_hasLpMoment hp (mem_wassFeasible_iff.mp hκA_comp).1
  have hcond_eq := condDiffEnt_eq_diffEnt_sub_mutualInfo hp (mem_avgFeasible_iff.mp hoptA.1).1
  have hIA_ne_top : jointMutualInfo μ κA ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.coe_ennreal_top, EReal.sub_top] at hcond_eq
    rw [← hoptA.2, hcond_eq] at hA_ne_bot; exact hA_ne_bot rfl
  have hdiffA_ne_bot : diffEnt (κA ∘ₘ μ) ≠ ⊥ := fun hbot ↦ by
    rw [hbot, EReal.bot_sub] at hcond_eq
    rw [← hoptA.2, hcond_eq] at hA_ne_bot; exact hA_ne_bot rfl
  set a : ℝ := (diffEnt (κA ∘ₘ μ)).toReal
  set iA : ℝ := (jointMutualInfo μ κA).toReal
  have ha_coe : diffEnt (κA ∘ₘ μ) = (a : EReal) :=
    (EReal.coe_toReal hdiffA_lt_top.ne hdiffA_ne_bot).symm
  have hiA_coe : I_A = (iA : EReal) := (EReal.coe_ennreal_toReal hIA_ne_top).symm
  have hA_coe : amapValue μ p ζ = ((a - iA : ℝ) : EReal) := by
    dsimp only [I_A] at hiA_coe
    rw [← hoptA.2, hcond_eq, ha_coe, hiA_coe, ← EReal.coe_sub]
  have hΔ_coe : Δ = ((w - (a - iA) : ℝ) : EReal) := by
    dsimp only [Δ]; rw [hW_coe, hA_coe, ← EReal.coe_sub]
  have ha_le_w : a ≤ w := by
    have hle : diffEnt (κA ∘ₘ μ) ≤ wmepValue μ p ζ := by
      rw [wmepValue_eq_wmepMarginalValue hp μ, wmepMarginalValue_def]
      exact le_iSup₂_of_le (κA ∘ₘ μ) hκA_comp le_rfl
    rwa [ha_coe, hW_coe, EReal.coe_le_coe_iff] at hle
  have hIA_le : I_A ≤ Δ := by
    rw [hΔ_coe, hiA_coe, EReal.coe_le_coe_iff]; linarith
  have hle_IW : Δ ≤ I_W := by
    dsimp only [I_W, infInfoW]
    refine le_iInf₂ fun κ hκ ↦ ?_
    have hκ_mem := mem_optWInfoSet_iff.mp hκ
    rcases eq_or_ne (jointMutualInfo μ κ) ⊤ with htop | hfin
    · rw [htop, EReal.coe_ennreal_top]; exact le_top
    · have hcondκ := condDiffEnt_eq_diffEnt_sub_mutualInfo hp (mem_avgFeasible_iff.mp hκ_mem.1).1
      have hle_A : condDiffEnt μ κ ≤ amapValue μ p ζ := by
        rw [amapValue_def]; exact le_iSup₂_of_le κ hκ_mem.1 le_rfl
      rw [hcondκ, hκ_mem.2, hW_coe, hA_coe] at hle_A
      set iκ : ℝ := (jointMutualInfo μ κ).toReal
      have hiκ_coe : (jointMutualInfo μ κ : EReal) = (iκ : EReal) :=
        (EReal.coe_ennreal_toReal hfin).symm
      rw [hiκ_coe, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle_A
      rw [hΔ_coe, hiκ_coe, EReal.coe_le_coe_iff]; linarith
  have hdiff_opt : amepOptVal d p r - amepOptVal d p ζ = B := by
    rw [amepOptVal_def, amepOptVal_def, amepOptConst_def, amepOptConst_def]
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    have hvol_pos : 0 < volLpBall d p := by
      rw [volLpBall_eq hp0]
      have h1 : 0 < Real.Gamma (1 + 1 / p) := Real.Gamma_pos_of_pos (by positivity)
      have h2 : 0 < Real.Gamma (1 + (d : ℝ) / p) := Real.Gamma_pos_of_pos (by positivity)
      positivity
    have hgam_pos : 0 < Real.Gamma ((d : ℝ) / p) := Real.Gamma_pos_of_pos (by positivity)
    set K : ℝ := ((d : ℝ) / p) * volLpBall d p * Real.Gamma ((d : ℝ) / p) *
      (p / d) ^ ((d : ℝ) / p)
    have hK : 0 < K := by positivity
    rw [Real.log_mul hK.ne' (pow_ne_zero d hr.ne'),
      Real.log_mul hK.ne' (pow_ne_zero d hζ.ne'), Real.log_pow, Real.log_pow]
    have hlog_div : (d : ℝ) * Real.log r - (d : ℝ) * Real.log ζ = B := by
      dsimp only [B]
      rw [← mul_sub, ← Real.log_div hr.ne' hζ.ne', gapUpperBound_def]
      congr 2; dsimp only [r]; field_simp [hζ.ne']
    linarith
  have hΔ_le_B : Δ ≤ (B : EReal) := by
    dsimp only [Δ]; rw [hA_val]
    have hle := EReal.sub_le_sub hW_le (le_refl ((amepOptVal d p ζ : ℝ) : EReal))
    rwa [← EReal.coe_sub, hdiff_opt] at hle
  exact ⟨hIA_le, le_min hle_IW hΔ_le_B, min_le_right _ _⟩

/-- The explicit upper bound `B_ζ(X) = d log(1 + m_p(X) / ζ)` is antitone on `(0, ∞)` and tends
to `0` as `ζ → ∞` (`remark` after `corollary:euclidean-gap-bounds`). -/
theorem gapUpperBound_antitone_and_tendsto (d : ℕ) (p : ℝ) (μ : Measure (Fin d → ℝ)) :
    (∀ ⦃ζ₁ ζ₂ : ℝ⦄, 0 < ζ₁ → ζ₁ ≤ ζ₂ → gapUpperBound d p μ ζ₂ ≤ gapUpperBound d p μ ζ₁) ∧
      Tendsto (fun ζ ↦ gapUpperBound d p μ ζ) atTop (nhds 0) := by
  have hm := lpCenterMoment_nonneg d p μ
  refine ⟨fun ζ₁ ζ₂ hζ₁ hle ↦ ?_, ?_⟩
  · have hζ₂ : 0 < ζ₂ := hζ₁.trans_le hle
    rw [gapUpperBound_def, gapUpperBound_def]
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (Nat.cast_nonneg d)
    gcongr
  · have ht : Tendsto (fun ζ : ℝ ↦ (d : ℝ) * Real.log (1 + lpCenterMoment d p μ / ζ))
        atTop (nhds ((d : ℝ) * Real.log (1 + 0))) := by
      refine tendsto_const_nhds.mul (Real.continuousAt_log (by norm_num) |>.tendsto.comp ?_)
      exact tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    simpa [gapUpperBound_def] using ht

/-- When `m_p(X) > 0`, the explicit upper bound `B_ζ(X) = d log(1 + m_p(X) / ζ)` diverges to `+∞`
as `ζ ↓ 0` (`remark` after `corollary:euclidean-gap-bounds`). -/
theorem gapUpperBound_tendsto_nhdsWithin_zero [NeZero d] {p : ℝ} {μ : Measure (Fin d → ℝ)}
    (hm : 0 < lpCenterMoment d p μ) :
    Tendsto (fun ζ ↦ gapUpperBound d p μ ζ) (𝓝[>] 0) atTop := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hdiv : Tendsto (fun ζ : ℝ ↦ lpCenterMoment d p μ / ζ) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hm
  have hadd : Tendsto (fun ζ : ℝ ↦ 1 + lpCenterMoment d p μ / ζ) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_left _ 1 hdiv
  simpa only [gapUpperBound_def, Function.comp_apply] using
    (Real.tendsto_log_atTop.comp hadd).const_mul_atTop hd

/-- For `d ≥ 1`, `1 ≤ p`, and `μ ∈ 𝒫ₚ(ℝᵈ)`, the entropy gap `Δ_ζ = W_ζ - A_ζ` vanishes as
`ζ → ∞` (`remark` after `corollary:euclidean-gap-bounds`). -/
theorem entropyGap_tendsto_zero [NeZero d] {p : ℝ} (hp : 1 ≤ p)
    {μ : Measure (Fin d → ℝ)} (hμ : HasLpMoment p μ) :
    Tendsto (fun ζ ↦ wmepValue μ p ζ - amapValue μ p ζ) atTop (nhds (0 : EReal)) := by
  have hupper : Tendsto (fun ζ ↦ (gapUpperBound d p μ ζ : EReal)) atTop (nhds (0 : EReal)) :=
    (continuous_coe_real_ereal.tendsto 0).comp (gapUpperBound_antitone_and_tendsto d p μ).2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ζ hζ
    exact (EReal.coe_ennreal_nonneg _).trans (euclidean_gap_bounds hp hζ hμ).1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ζ hζ
    have hgb := euclidean_gap_bounds hp hζ hμ; exact hgb.2.1.trans hgb.2.2

/-- Concrete non-vacuity witness instantiating `information_gap` on `Fin 1 → ℝ` with nominal
`μ = δ_0`, `p = 2`, `ζ = 1`, `κA = genGaussianKernel 1 2 1`, and
`νW = Measure.pi (fun _ : Fin 1 ↦ gaussianReal 0 1)`. -/
theorem information_gap_dirac_witness :
    let μ : Measure (Fin 1 → ℝ) := Measure.dirac 0
    let κA : Kernel (Fin 1 → ℝ) (Fin 1 → ℝ) := genGaussianKernel 1 2 1
    let νW : Measure (Fin 1 → ℝ) := Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1
    HasLpMoment 2 μ ∧ κA ∈ AvgFeasible μ 2 1 ∧ condDiffEnt μ κA = amapValue μ 2 1 ∧
      νW ∈ WassFeasible μ 2 1 ∧ diffEnt νW = wmepValue μ 2 1 ∧
      wmepValue μ 2 1 - amapValue μ 2 1 =
        (diffEnt νW - diffEnt (κA ∘ₘ μ)) + (jointMutualInfo μ κA : EReal) ∧
      (jointMutualInfo μ κA : EReal) ≤ wmepValue μ 2 1 - amapValue μ 2 1 ∧
      wmepValue μ 2 1 - amapValue μ 2 1 ≤ infInfoW μ 2 1 := by
  intro μ κA νW
  have hp : (1 : ℝ) ≤ 2 := by norm_num
  have hζ : (0 : ℝ) < 1 := zero_lt_one
  have hμ : HasLpMoment 2 μ :=
    hasLpMoment_iff.mpr ⟨inferInstance,
      integrable_dirac' (measurable_lpVecNormPow 2).stronglyMeasurable eNorm_lt_top⟩
  have hoptA := amep_optimal_kernel (d := 1) hp hζ hμ
  have hconst : amepOptConst 1 2 1 = Real.sqrt (2 * π) := by
    have h1 := amepOptVal_two (d := 1) hζ
    rw [amepOptVal_def] at h1
    have h1' : (1 : ℝ) / 2 + Real.log (amepOptConst 1 2 1) =
        (1 : ℝ) / 2 + Real.log (Real.sqrt (2 * π)) := by simpa using h1
    have hexp := congrArg Real.exp h1'
    have hpos : 0 < amepOptConst 1 2 1 := amepOptConst_pos (d := 1) zero_lt_two hζ
    rw [Real.exp_add, Real.exp_add, Real.exp_log hpos, Real.exp_log (by positivity)] at hexp
    exact mul_left_cancel₀ (Real.exp_ne_zero _) hexp
  have hdens : ∀ v : Fin 1 → ℝ, genGaussianDensity 1 2 1 0 v = gaussianPDFReal 0 1 (v 0) := by
    intro v
    rw [genGaussianDensity_def, gaussianPDFReal_def, hconst, lpVecNormPow_def]
    simp only [Nat.cast_one, mul_one, Pi.sub_apply, Pi.zero_apply, zero_sub, abs_neg,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.rpow_two, sq_abs,
      NNReal.coe_one, sub_zero]
    ring_nf
  have hκA_zero : κA 0 = νW := by
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [genGaussianKernel_apply, withDensity_apply _ (MeasurableSet.univ_pi hs)]
    have hcongr : ∫⁻ v in Set.univ.pi s, ENNReal.ofReal (genGaussianDensity 1 2 1 0 v) ∂volume =
        ∫⁻ v in Set.univ.pi s, gaussianPDF 0 1 (v 0) ∂volume :=
      setLIntegral_congr_fun (MeasurableSet.univ_pi hs) fun v _ ↦ by rw [hdens v, gaussianPDF_def]
    let e := MeasurableEquiv.funUnique (Fin 1) ℝ
    have hpre : e ⁻¹' s 0 = Set.univ.pi s := by ext v; simp [e, Fin.forall_fin_one]
    have hcomp : ∫⁻ v in e ⁻¹' s 0, gaussianPDF 0 1 (v 0) ∂volume =
        ∫⁻ x in s 0, gaussianPDF 0 1 x ∂volume :=
      (volume_preserving_funUnique (Fin 1) ℝ).setLIntegral_comp_preimage_emb
        e.measurableEmbedding (gaussianPDF 0 1) (s 0)
    rw [hcongr, ← hpre, hcomp, Fin.prod_univ_one, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      withDensity_apply _ (hs 0)]
  have hκA_comp : κA ∘ₘ μ = νW := by
    ext s hs
    rw [Measure.bind_apply hs κA.aemeasurable, lintegral_dirac' _ (κA.measurable_coe hs), hκA_zero]
  have hνW_feas : νW ∈ WassFeasible μ 2 1 := by
    have hW := mem_wassMarginalFeasible_iff.mp
      (avgFeasible_subset_wassMarginalFeasible hp hζ.le hμ hoptA.1)
    rw [← hκA_comp]
    exact mem_wassFeasible_iff.mpr ⟨hW.1.hasLpMoment_comp, hW.2⟩
  have hB0 : gapUpperBound 1 2 μ 1 = 0 := by simp [gapUpperBound_def, lpCenterMoment_def, μ]
  have hgb := euclidean_gap_bounds (d := 1) hp hζ hμ
  rw [hB0] at hgb
  have hΔ_le_zero : wmepValue μ 2 1 - amapValue μ 2 1 ≤ 0 := hgb.2.1.trans hgb.2.2
  have hIA0 : (jointMutualInfo μ κA : EReal) = 0 :=
    le_antisymm (hgb.1.trans hΔ_le_zero) (EReal.coe_ennreal_nonneg _)
  have hΔ0 : wmepValue μ 2 1 - amapValue μ 2 1 = 0 := le_antisymm hΔ_le_zero (hIA0 ▸ hgb.1)
  have hA_val : amapValue μ 2 1 = ((amepOptVal 1 2 1 : ℝ) : EReal) :=
    amep_optimal_value (d := 1) hp hζ hμ
  have hA_le_W : amapValue μ 2 1 ≤ wmepValue μ 2 1 := amapValue_le_wmepValue hp hζ.le hμ
  have hW_ne_top : wmepValue μ 2 1 ≠ ⊤ := fun htop ↦ by
    rw [htop, hA_val, EReal.top_sub_coe] at hΔ0; exact EReal.top_ne_zero hΔ0
  have hW_ne_bot : wmepValue μ 2 1 ≠ ⊥ := fun hbot ↦ by
    rw [hbot, hA_val] at hA_le_W; exact EReal.coe_ne_bot _ (le_bot_iff.mp hA_le_W)
  have hW_eq_A : wmepValue μ 2 1 = amapValue μ 2 1 := by
    set w : ℝ := (wmepValue μ 2 1).toReal
    have hw : wmepValue μ 2 1 = (w : EReal) := (EReal.coe_toReal hW_ne_top hW_ne_bot).symm
    rw [hw, hA_val, ← EReal.coe_sub] at hΔ0
    rw [hw, hA_val, sub_eq_zero.mp (EReal.coe_eq_zero.mp hΔ0)]
  have hνW_opt : diffEnt νW = wmepValue μ 2 1 := by
    have hcond := condDiffEnt_eq_diffEnt_sub_mutualInfo hp (mem_avgFeasible_iff.mp hoptA.1).1
    rw [hoptA.2, hκA_comp, hIA0, sub_zero] at hcond
    rw [← hcond, hW_eq_A]
  have hinfo := information_gap hp hζ hμ hoptA.1 hoptA.2 hνW_feas hνW_opt
  exact ⟨hμ, hoptA.1, hoptA.2, hνW_feas, hνW_opt, hinfo.1, hinfo.2.1, hinfo.2.2⟩

end EuclideanGapBounds

end Papers.arxiv_2611_12752
