module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhinav Chakraborty, Subha Maity, "The
   Statistical Cost of Adaptation in Multi-Source Transfer Learning", arXiv:2605.09471 (v1),
   https://arxiv.org/abs/2605.09471v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09471.TwoClusterRisk

import PaperLib.Probability.Moments.SubgaussianTail
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Concrete Product Gaussian Non-Vacuity Witness for Adaptive Two-Cluster Transfer

Provides the joint non-vacuity witness `twoClusterRisk_gaussian_witness` showing that a concrete
5-component independent product Gaussian distribution on `Fin 8 → EuclideanSpace ℝ (Fin 2)`
simultaneously satisfies all hypotheses and conclusions of the two-cluster adaptive MSE and
logarithmic adaptation theorems in `Papers.arxiv_2605_09471.TwoClusterRisk`.

## Main declarations

- `twoClusterRisk_gaussian_witness`: concrete product Gaussian witness at `d = 2, m = 2,
  n_dom = 1, c_bal = 1 / 2, Cτ = 1 / 2, τ = 1, C_m = 1` with `G₁ = {0}`, `μ₁ = 0`, `μ₂ = e₀`,
  and `θ₀Star = 0`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2605_09471

/-- **Genuine concrete product Gaussian non-vacuity witness**: in `d = 2`, `m = 2`, `n_dom = 1`
with distinct clusters `G₁ = {0}` (`μ₁ = 0`), `G₁ᶜ = {1}` (`μ₂ = e₀`), target mean `θ₀Star = 0`,
balance constant `c_bal = 1 / 2`, tail prefactor `Cτ = 1 / 2`, noise scale `τ = 1`, and
`C_m = 1`, the 5-component product Gaussian measure on `Fin 8 → EuclideanSpace ℝ (Fin 2)`
simultaneously satisfies every hypothesis and conclusion of `twoClusterAdaptiveEstimator_mse_le`,
`twoClusterAdaptiveEstimator_mse_le_of_sampleSize`, `twoClusterAdaptiveEstimator_mse_le_benchmark`,
and `twoClusterAdaptiveEstimator_log_adaptation_le`. -/
theorem twoClusterRisk_gaussian_witness :
    let d : ℕ := 2
    let m : ℕ := 2
    let n_dom : ℕ := 1
    let G₁ : Finset (Fin m) := {0}
    let μ₁ : EuclideanSpace ℝ (Fin d) := 0
    let μ₂ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 (1 : ℝ)
    let θ₀Star : EuclideanSpace ℝ (Fin d) := 0
    let θ : Fin m → EuclideanSpace ℝ (Fin d) := fun k ↦ if k ∈ G₁ then μ₁ else μ₂
    let θ_all : Fin 8 → EuclideanSpace ℝ (Fin d) :=
      ![θ₀Star, θ₀Star, θ 0, θ 1, θ 0, θ 1, θ 0, θ 1]
    let Ω := Fin 8 → EuclideanSpace ℝ (Fin d)
    let P : Measure Ω :=
      Measure.pi fun j ↦ multivariateGaussian (θ_all j) (1 : Matrix (Fin d) (Fin d) ℝ)
    let θ₀₁ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ω 0
    let θ₀₂ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ω 1
    let θ₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦ ω ⟨2 + k.1, by omega⟩
    let θ₂ : Fin m → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦ ω ⟨4 + k.1, by omega⟩
    let θ₃ : Fin m → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦ ω ⟨6 + k.1, by omega⟩
    IsProbabilityMeasure P ∧
      (1 / 2 : ℝ) * (m : ℝ) ≤ (twoClusterMinSize m G₁ : ℝ) ∧
      (m : ℝ) ≤ (1 : ℝ) * (d : ℝ) ∧
      μ₁ ≠ μ₂ ∧
      0 < oracleRate d m (twoClusterBiasVec G₁ ‖θ₀Star - μ₁‖ ‖θ₀Star - μ₂‖)
        (fun _ ↦ n_dom) 1 ∧
      Integrable (fun ω ↦ ‖twoClusterAdaptiveEstimator (by norm_num : 1 ≤ d) (θ₀₁ ω) (θ₀₂ ω)
        (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) (fun k ↦ θ₃ k ω) - θ₀Star‖ ^ 2) P ∧
      ∫ ω, ‖twoClusterAdaptiveEstimator (by norm_num : 1 ≤ d) (θ₀₁ ω) (θ₀₂ ω)
          (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) (fun k ↦ θ₃ k ω) - θ₀Star‖ ^ 2 ∂P ≤
        twoClusterRiskConst (1 / 2) (1 / 2) *
          (twoClusterOracleRateMin d m n_dom 1 ‖θ₀Star - μ₁‖ ‖θ₀Star - μ₂‖ +
            ((1 : ℝ) ^ 2 / (n_dom : ℝ)) * twoClusterTildeDelta m d +
            (1 : ℝ) ^ 2 / (n_dom : ℝ)) ∧
      ∫ ω, ‖twoClusterAdaptiveEstimator (by norm_num : 1 ≤ d) (θ₀₁ ω) (θ₀₂ ω)
          (fun k ↦ θ₁ k ω) (fun k ↦ θ₂ k ω) (fun k ↦ θ₃ k ω) - θ₀Star‖ ^ 2 ∂P ≤
        twoClusterLogConst (1 / 2) (1 / 2) 1 * Real.log ((m : ℝ) * (d : ℝ)) *
          oracleRate d m (twoClusterBiasVec G₁ ‖θ₀Star - μ₁‖ ‖θ₀Star - μ₂‖)
            (fun _ ↦ n_dom) 1 := by
  intro d m n_dom G₁ μ₁ μ₂ θ₀Star θ θ_all Ω P θ₀₁ θ₀₂ θ₁ θ₂ θ₃
  have hd : 1 ≤ d := by norm_num [d]
  have hm : 1 ≤ m := by norm_num [m]
  have hn_dom : 1 ≤ n_dom := by norm_num [n_dom]
  have hmin : twoClusterMinSize m G₁ = 1 := by simp [twoClusterMinSize_def, G₁, m]
  have hbal : (1 / 2 : ℝ) * (m : ℝ) ≤ (twoClusterMinSize m G₁ : ℝ) := by
    rw [hmin]; norm_num [m]
  have hm_le : (m : ℝ) ≤ (1 : ℝ) * (d : ℝ) := by norm_num [m, d]
  have hμ_ne : μ₁ ≠ μ₂ := fun heq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp 0) heq
    simp [μ₁, μ₂] at h0
  have horacle_pos : 0 < oracleRate d m (twoClusterBiasVec G₁ ‖θ₀Star - μ₁‖ ‖θ₀Star - μ₂‖)
      (fun _ ↦ n_dom) 1 :=
    oracleRate_pos hd _ (fun _ ↦ hn_dom) zero_lt_one
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let h_ext : Fin 7 → ℝ := fun j ↦ ‖θ_all j.succ - θ_all 0‖
  have hθ_ball : θ_all ∈ biasBall d 7 h_ext := fun j ↦ by simp [h_ext]
  have hP_eq : P = Measure.pi fun j : Fin (7 + 1) ↦ multivariateGaussian (θ_all j)
      (((1 : ℝ) ^ 2 / ((1 : ℕ) : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    dsimp only [P]; congr 1; ext j; norm_num
  have hP_mem : P ∈ transferClass d 7 h_ext (fun _ ↦ 1) 1 (1 / 2) :=
    hP_eq ▸ multivariateGaussian_pi_mem_transferClass hθ_ball zero_lt_one le_rfl (fun _ ↦ le_rfl)
  have hmean_j : ∀ j : Fin 8, ∫ ω, ω j ∂P = θ_all j := fun j ↦ by
    have hmp : MeasurePreserving (Function.eval j) P
        (multivariateGaussian (θ_all j) (1 : Matrix (Fin d) (Fin d) ℝ)) :=
      measurePreserving_eval
        (fun i ↦ multivariateGaussian (θ_all i) (1 : Matrix (Fin d) (Fin d) ℝ)) j
    have heq : (∫ ω, ω j ∂P) = ∫ x, x ∂(P.map (Function.eval j)) :=
      (integral_map (μ := P) (φ := Function.eval j) (f := id)
        (measurable_pi_apply j).aemeasurable aestronglyMeasurable_id).symm
    rw [heq, hmp.map_eq]
    exact integral_id_multivariateGaussian
  have hsubg_j : ∀ j : Fin 8, ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, ω j - θ_all j⟫_ℝ)
        (1 / 2) ((1 : ℝ) / Real.sqrt (n_dom : ℝ)) P := fun j a ha ↦ by
    have hmean_eq :
        (∫ ω' : Fin (7 + 1) → EuclideanSpace ℝ (Fin d), ω' j ∂P) = θ_all j := hmean_j j
    have htail := hasCenteredSubgaussianTail_inner_of_mem_transferClass hP_mem j ha
    simpa only [hmean_eq, show (n_dom : ℝ) = ((1 : ℕ) : ℝ) by rfl] using htail
  have hθ_all_1 : ∀ k : Fin m, θ_all ⟨2 + k.1, by omega⟩ = θ k := fun k ↦ by
    fin_cases k <;> rfl
  have hθ_all_2 : ∀ k : Fin m, θ_all ⟨4 + k.1, by omega⟩ = θ k := fun k ↦ by
    fin_cases k <;> rfl
  have hθ_all_3 : ∀ k : Fin m, θ_all ⟨6 + k.1, by omega⟩ = θ k := fun k ↦ by
    fin_cases k <;> rfl
  have hpi : iIndepFun (fun (j : Fin 8) (ω : Ω) ↦ ω j) P :=
    iIndepFun_pi (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)
  have hindep02 : IndepFun θ₀₂
      (fun ω ↦ (θ₀₁ ω, fun k ↦ θ₁ k ω, fun k ↦ θ₂ k ω, fun k ↦ θ₃ k ω)) P := by
    let S : Finset (Fin 8) := {1}
    let T : Finset (Fin 8) := {0, 2, 3, 4, 5, 6, 7}
    have hfin := hpi.indepFun_finset S T (by decide) (fun j ↦ measurable_pi_apply j)
    let g₁ : (S → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
      fun f ↦ f ⟨1, by decide⟩
    let g₂ : (T → EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d) × (Fin m → EuclideanSpace ℝ (Fin d)) ×
          (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) :=
      fun f ↦ (f ⟨0, by decide⟩,
        fun k ↦ f ⟨⟨2 + k.1, by omega⟩, by fin_cases k <;> decide⟩,
        fun k ↦ f ⟨⟨4 + k.1, by omega⟩, by fin_cases k <;> decide⟩,
        fun k ↦ f ⟨⟨6 + k.1, by omega⟩, by fin_cases k <;> decide⟩)
    exact hfin.comp (measurable_pi_apply _ : Measurable g₁)
      ((measurable_pi_apply _).prodMk ((measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _).prodMk
        ((measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _).prodMk
          (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _))) : Measurable g₂)
  have hindep01_3 : IndepFun (fun ω ↦ (θ₀₁ ω, fun k ↦ θ₃ k ω))
      (fun ω ↦ (fun k ↦ θ₁ k ω, fun k ↦ θ₂ k ω)) P := by
    let S : Finset (Fin 8) := {0, 6, 7}
    let T : Finset (Fin 8) := {2, 3, 4, 5}
    have hfin := hpi.indepFun_finset S T (by decide) (fun j ↦ measurable_pi_apply j)
    let g₁ : (S → EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d) × (Fin m → EuclideanSpace ℝ (Fin d)) :=
      fun f ↦ (f ⟨0, by decide⟩,
        fun k ↦ f ⟨⟨6 + k.1, by omega⟩, by fin_cases k <;> decide⟩)
    let g₂ : (T → EuclideanSpace ℝ (Fin d)) →
        (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → EuclideanSpace ℝ (Fin d)) :=
      fun f ↦ (fun k ↦ f ⟨⟨2 + k.1, by omega⟩, by fin_cases k <;> decide⟩,
        fun k ↦ f ⟨⟨4 + k.1, by omega⟩, by fin_cases k <;> decide⟩)
    exact hfin.comp
      ((measurable_pi_apply _).prodMk (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _) :
        Measurable g₁)
      ((measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _).prodMk
        (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _) : Measurable g₂)
  have hindep12 : IndepFun (fun ω k ↦ θ₁ k ω) (fun ω k ↦ θ₂ k ω) P := by
    let S : Finset (Fin 8) := {2, 3}
    let T : Finset (Fin 8) := {4, 5}
    have hfin := hpi.indepFun_finset S T (by decide) (fun j ↦ measurable_pi_apply j)
    let g₁ : (S → EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d)) :=
      fun f k ↦ f ⟨⟨2 + k.1, by omega⟩, by fin_cases k <;> decide⟩
    let g₂ : (T → EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d)) :=
      fun f k ↦ f ⟨⟨4 + k.1, by omega⟩, by fin_cases k <;> decide⟩
    exact hfin.comp (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _ : Measurable g₁)
      (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _ : Measurable g₂)
  have hindep₁ : iIndepFun (fun k ω ↦ θ₁ k ω - θ k) P := by
    let idx : Fin m → Fin 8 := fun k ↦ ⟨2 + k.1, by omega⟩
    have hinj : Function.Injective idx := fun a b hab ↦
      Fin.ext (by have hv := congrArg Fin.val hab; dsimp [idx] at hv; omega)
    exact (hpi.precomp hinj).comp (fun k x ↦ x - θ k) fun _ ↦ measurable_id.sub measurable_const
  have hindep₃ : iIndepFun (β := fun _ ↦ EuclideanSpace ℝ (Fin d))
      (Fin.cases (fun ω ↦ θ₀₁ ω - θ₀Star) (fun k ω ↦ θ₃ k ω - θ k)) P := by
    let idx : Fin (m + 1) → Fin 8 := Fin.cases 0 (fun k ↦ ⟨6 + k.1, by omega⟩)
    have hinj : Function.Injective idx := fun a b hab ↦ by
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => rfl
        | succ k => have hv := congrArg Fin.val hab; dsimp [idx] at hv; omega
      | succ k =>
        cases b using Fin.cases with
        | zero => have hv := congrArg Fin.val hab; dsimp [idx] at hv; omega
        | succ j =>
          have hv := congrArg Fin.val hab; dsimp [idx] at hv
          exact congrArg Fin.succ (Fin.ext (by omega))
    let sh : Fin (m + 1) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      Fin.cases (fun x ↦ x - θ₀Star) (fun k x ↦ x - θ k)
    have hcomp := (hpi.precomp hinj).comp sh fun i ↦ by
      cases i using Fin.cases <;> exact measurable_id.sub measurable_const
    have heq : (fun i ↦ sh i ∘ fun ω ↦ ω (idx i)) =
        Fin.cases (fun ω ↦ θ₀₁ ω - θ₀Star) (fun k ω ↦ θ₃ k ω - θ k) := by
      ext i ω; cases i using Fin.cases <;> rfl
    rwa [heq] at hcomp
  have hθ₀₁_meas : Measurable θ₀₁ := measurable_pi_apply 0
  have hθ₀₂_meas : Measurable θ₀₂ := measurable_pi_apply 1
  have hθ₁_meas : ∀ k, Measurable (θ₁ k) := fun k ↦ measurable_pi_apply _
  have hθ₂_meas : ∀ k, Measurable (θ₂ k) := fun k ↦ measurable_pi_apply _
  have hθ₃_meas : ∀ k, Measurable (θ₃ k) := fun k ↦ measurable_pi_apply _
  have hsubg₀₁ : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₀₁ ω - θ₀Star⟫_ℝ)
        (1 / 2) ((1 : ℝ) / Real.sqrt (n_dom : ℝ)) P := fun a ha ↦ hsubg_j 0 a ha
  have hsubg₀₂ : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₀₂ ω - θ₀Star⟫_ℝ)
        (1 / 2) ((1 : ℝ) / Real.sqrt (n_dom : ℝ)) P := fun a ha ↦ hsubg_j 1 a ha
  have hsubg₁ : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₁ k ω - θ k⟫_ℝ)
        (1 / 2) ((1 : ℝ) / Real.sqrt (n_dom : ℝ)) P := fun k a ha ↦
    hθ_all_1 k ▸ hsubg_j ⟨2 + k.1, by omega⟩ a ha
  have hsubg₂ : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₂ k ω - θ k⟫_ℝ)
        (1 / 2) ((1 : ℝ) / Real.sqrt (n_dom : ℝ)) P := fun k a ha ↦
    hθ_all_2 k ▸ hsubg_j ⟨4 + k.1, by omega⟩ a ha
  have hsubg₃ : ∀ k (a : EuclideanSpace ℝ (Fin d)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, θ₃ k ω - θ k⟫_ℝ)
        (1 / 2) ((1 : ℝ) / Real.sqrt (n_dom : ℝ)) P := fun k a ha ↦
    hθ_all_3 k ▸ hsubg_j ⟨6 + k.1, by omega⟩ a ha
  obtain ⟨hint_mse, hmse⟩ := twoClusterAdaptiveEstimator_mse_le_of_sampleSize hd hm G₁
    (by norm_num) hbal (μ₁ := μ₁) (μ₂ := μ₂)
    (fun k hk ↦ by simp only [θ, ite_eq_left hk]) (fun k hk ↦ by simp only [θ, ite_eq_right hk])
    hθ₀₁_meas hθ₀₂_meas hθ₁_meas hθ₂_meas hθ₃_meas hindep02 hindep01_3 hindep12 hindep₁ hindep₃
    (by norm_num) zero_lt_one hn_dom hsubg₀₁ hsubg₀₂ hsubg₁ hsubg₂ hsubg₃
  obtain ⟨_, hlog⟩ := twoClusterAdaptiveEstimator_log_adaptation_le hd hm G₁
    (by norm_num) hbal (μ₁ := μ₁) (μ₂ := μ₂)
    (fun k hk ↦ by simp only [θ, ite_eq_left hk]) (fun k hk ↦ by simp only [θ, ite_eq_right hk])
    hθ₀₁_meas hθ₀₂_meas hθ₁_meas hθ₂_meas hθ₃_meas hindep02 hindep01_3 hindep12 hindep₁ hindep₃
    (by norm_num) zero_lt_one hn_dom hsubg₀₁ hsubg₀₂ hsubg₁ hsubg₂ hsubg₃ zero_lt_one hm_le
  exact ⟨hP_prob, hbal, hm_le, hμ_ne, horacle_pos, hint_mse, hmse, hlog⟩

end Papers.arxiv_2605_09471

end
