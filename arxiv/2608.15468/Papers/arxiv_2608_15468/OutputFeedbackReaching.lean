module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Santos, Kurios Iuri Pinheiro de
   Melo Queiroz, Samaherni Morais Dias, Tiago Roux Oliveira, "Multi-Observer Output Feedback
   Stabilization of a Class of Uncertain Nonminimum-Phase Systems", arXiv:2608.15468 (v1),
   https://arxiv.org/abs/2608.15468v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.HurwitzISS
public import Papers.arxiv_2608_15468.MultiObserver
public import Papers.arxiv_2608_15468.NormalForm
public import Papers.arxiv_2608_15468.OutputFeedbackExistence
public import Papers.arxiv_2608_15468.StateFeedbackSMC

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Closed-Loop Observer Error Decay, Gronwall Bounds, and Finite-Time Reaching

Formalization of the Section 4.4 closed-loop observer-error exponential convergence, finite-horizon
plant Gronwall estimates, finite-time sliding-manifold reaching on dominance subintervals, and
post-reaching reduced-order ISS bounds of:

Roberto Santos, Kurios Iuri Pinheiro de Melo Queiroz, Samaherni Morais Dias, and
Tiago Roux Oliveira, *"Multi-Observer Output Feedback Stabilization of a Class of Uncertain
Nonminimum-Phase Systems"*, `arXiv:2608.15468v1` (2026), under standard Lean axioms.

## Main declarations

* `exists_uniform_exp_decay_observer`, `IsOutputFeedbackFilippovSol.exists_exp_decay_observer`:
  trajectory-independent Hurwitz exponential decay constants `(K_L, α_e)` and asymptotic
  convergence `η t - ηHat t → 0` along any closed-loop Filippov trajectory when `A₀ - L * Abar₁`
  is Hurwitz stable.
* `outputFeedback_gronwall_plant_on_interval`: finite-horizon Gronwall norm bound on `(η s, y s)`
  under bounded observer and uncertainty-estimation errors.
* `outputFeedback_reaching_on_subinterval`: finite-time reaching of `slidingVar K (ηHat t) (y t)`
  on `[t₁, T]` once the observer and uncertainty-estimation errors are dominated by
  `|k_p| * c - μ`.
* `IsOutputFeedbackFilippovSol.isLinearCaratheodorySolFrom_eta`,
  `outputFeedback_post_reaching_bound_on_subinterval`: Carathéodory reduced-order internal dynamics
  `η' = (A₀ + B₀ K) η + B₀ s - B₀ K (η - ηHat)` and post-reaching ISS bounds on `‖η s‖` and
  `|y s|`.

## Source correspondence

- Source file: `nonMinimum.tex` (`arXiv:2608.15468v1`).
- Section 4.4 (`Stability Analysis`, `nonMinimum.tex:458-551`), equations `(39)`--`(48)`
  (`\label{eq: lyap}`--`\label{eq: prova}`):
  `exists_uniform_exp_decay_observer`, `IsOutputFeedbackFilippovSol.exists_exp_decay_observer`,
  `outputFeedback_gronwall_plant_on_interval`, `outputFeedback_reaching_on_subinterval`,
  `IsOutputFeedbackFilippovSol.isLinearCaratheodorySolFrom_eta`,
  `outputFeedback_post_reaching_bound_on_subinterval`.

## Formalization Notes

See `README.md#formalization-notes` for the distinction between the ideal reduced-order
observer error dynamics `(η - ηHat)' = (A₀ - L Abar₁)(η - ηHat)` used in the Section 4.4 Lyapunov
proof and the substituted reduced-order observer written in eq. `(33)`.
-/

public section

namespace Papers.arxiv_2608_15468

open Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

/-! ### Section 4.4: Observer Decay, Gronwall Estimates, and Subinterval Reaching -/

section ClosedLoopReaching


private abbrev OFJoint (m : ℕ) :=
  (EuclideanSpace ℝ (Fin m) × ℝ) × (ℝ × EuclideanSpace ℝ (Fin m))

private noncomputable def ofScToEuclid : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun := scalarToEuclid
  map_add' := scalarToEuclid_add
  map_smul' := scalarToEuclid_smul
  cont := continuous_induced_rng.2 (continuous_pi fun _ ↦ continuous_id)

private noncomputable def projEta (m : ℕ) : OFJoint m →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m) × ℝ) (ℝ × EuclideanSpace ℝ (Fin m)))

private noncomputable def projY (m : ℕ) : OFJoint m →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m) × ℝ) (ℝ × EuclideanSpace ℝ (Fin m)))

private noncomputable def projYHat (m : ℕ) : OFJoint m →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m))).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m) × ℝ) (ℝ × EuclideanSpace ℝ (Fin m)))

private noncomputable def projZ (m : ℕ) : OFJoint m →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m))).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m) × ℝ) (ℝ × EuclideanSpace ℝ (Fin m)))

private noncomputable def projErr {m : ℕ} (L : Matrix (Fin m) (Fin 1) ℝ) :
    OFJoint m →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  projEta m - (projZ m + (matCLM L).comp (ofScToEuclid.comp (projY m)))

private noncomputable def projSliding {m : ℕ} (K : Matrix (Fin 1) (Fin m) ℝ)
    (L : Matrix (Fin m) (Fin 1) ℝ) : OFJoint m →L[ℝ] ℝ :=
  projY m - (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
    ((matCLM K).comp (projZ m + (matCLM L).comp (ofScToEuclid.comp (projY m))))

private lemma intervalIntegrable_clm_proj {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E →L[ℝ] F) {v : ℝ → E} {a b : ℝ} (hv : IntervalIntegrable v volume a b) :
    IntervalIntegrable (fun s ↦ P (v s)) volume a b :=
  ⟨P.integrable_comp hv.1, P.integrable_comp hv.2⟩

private lemma isAbsolutelyContinuousOn_clm_proj {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (P : E →L[ℝ] F) {γ : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hγ : ODE.IsAbsolutelyContinuousOn γ a b) :
    ODE.IsAbsolutelyContinuousOn (fun t ↦ P (γ t)) a b := by
  obtain ⟨v, hv, hrep⟩ := hγ
  refine ⟨fun s ↦ P (v s), intervalIntegrable_clm_proj P hv, fun t ht ↦ ?_⟩
  have hsub : Set.uIcc a t ⊆ Set.uIcc a b :=
    Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hab])
  dsimp only
  rw [P.intervalIntegral_comp_comm (hv.mono_set hsub), ← map_add, hrep t ht]

private lemma isAbsolutelyContinuousOn_shift {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : ℝ → E} {t₀ t₁ T : ℝ} (ht₀t₁ : t₀ ≤ t₁) (ht₁T : t₁ ≤ T)
    (hγ : ODE.IsAbsolutelyContinuousOn γ t₀ T) :
    ODE.IsAbsolutelyContinuousOn γ t₁ T := by
  obtain ⟨v, hv, hrep⟩ := hγ
  have ht₀T : t₀ ≤ T := ht₀t₁.trans ht₁T
  have hsub_1 : Set.uIcc t₀ t₁ ⊆ Set.uIcc t₀ T :=
    Set.uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le ht₀t₁ ht₁T)
  have hsub_2 : Set.uIcc t₁ T ⊆ Set.uIcc t₀ T :=
    Set.uIcc_subset_uIcc (mem_uIcc_of_le ht₀t₁ ht₁T) right_mem_uIcc
  refine ⟨v, hv.mono_set hsub_2, fun t ht ↦ ?_⟩
  have hsub_t : Set.uIcc t₁ t ⊆ Set.uIcc t₀ T := by
    rw [uIcc_of_le ht.1, uIcc_of_le ht₀T]
    exact Set.Icc_subset_Icc ht₀t₁ ht.2
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hv.mono_set hsub_1) (hv.mono_set hsub_t)
  rw [hrep t ⟨ht₀t₁.trans ht.1, ht.2⟩, hrep t₁ ⟨ht₀t₁, ht₁T⟩, ← hadj, add_assoc]


private lemma IsOutputFeedbackFilippovSol.isLinearCaratheodorySolFrom_err {m : ℕ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ} {B₀ : Matrix (Fin m) (Fin 1) ℝ}
    {Abar₁ : Matrix (Fin 1) (Fin m) ℝ} {Bbar₁ k_p : ℝ}
    {L : Matrix (Fin m) (Fin 1) ℝ} {K : Matrix (Fin 1) (Fin m) ℝ}
    {ΔA₁ : Matrix (Fin 1) (Fin m) ℝ} {ΔB₁ : ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ → ℝ → ℝ} {d : ℝ → ℝ} {ε t₀ : ℝ}
    {yHat y : ℝ → ℝ} {η Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)}
    (hk_p : k_p ≠ 0)
    (hsol : IsOutputFeedbackFilippovSol A₀ B₀ Abar₁ Bbar₁ k_p L K ΔA₁ ΔB₁ ρ d ε t₀
      yHat y η Z ηHat) :
    ODE.IsLinearCaratheodorySolFrom (matCLM (A₀ - L * Abar₁)) 0 t₀
      (fun t ↦ projErr L ((η t, y t), (yHat t, Z t))) := by
  obtain ⟨hηHat_eq, hinc⟩ := isOutputFeedbackFilippovSol_iff.mp hsol
  let γ : ℝ → OFJoint m := fun t ↦ ((η t, y t), (yHat t, Z t))
  rw [ODE.isLinearCaratheodorySolFrom_iff]
  refine ⟨(projErr L).continuous.comp_continuousOn hinc.1,
    fun T hT ↦ ⟨intervalIntegrable_const, fun t ht ↦ ?_⟩⟩
  obtain ⟨v, hv_int, hrep, hae⟩ := hinc.2 T hT
  have hsub : Set.uIcc t₀ t ⊆ Set.uIcc t₀ T :=
    Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT.le])
  have hcomm := (projErr L).intervalIntegral_comp_comm (hv_int.mono_set hsub)
  have hproj_rep : projErr L (γ t) = projErr L (γ t₀) + ∫ s in t₀..t, projErr L (v s) := by
    have h1 := congrArg (projErr L) (hrep t ht)
    change projErr L (γ t) = projErr L (γ t₀ + ∫ s in t₀..t, v s) at h1
    rw [h1, map_add, hcomm]
  have hae_eq : ∀ᵐ s ∂volume, s ∈ Set.uIoc t₀ t →
      projErr L (v s) =
        matCLM (A₀ - L * Abar₁) (projErr L (γ s)) +
          (0 : ℝ → EuclideanSpace ℝ (Fin m)) s := by
    have hsub_icc : Set.Icc t₀ t ⊆ Set.Icc t₀ T := Set.Icc_subset_Icc_right ht.2
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
      (ae_restrict_of_ae_restrict_of_subset hsub_icc hae)] with s hs hsmem
    have hmem : s ∈ Set.Icc t₀ t := Ioc_subset_Icc_self (uIoc_of_le ht.1 ▸ hsmem)
    rcases hs hmem with ⟨u, _, hveq⟩
    have hy_nom := yDeriv_eq_nominal_add_lumpedUncertainty Abar₁ ΔA₁ Bbar₁ ΔB₁ k_p d
      (η s) (y s) u s hk_p
    have hrow : scalarToEuclid ((matCLM Abar₁ (η s)) 0) = matCLM Abar₁ (η s) :=
      scalarToEuclid_euclidScalar (matCLM Abar₁ (η s))
    have hsc_def : ∀ r : ℝ, ofScToEuclid r = scalarToEuclid r := fun _ ↦ rfl
    dsimp only [projErr, projEta, projZ, projY, γ] at hveq ⊢
    simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hsc_def,
      Pi.zero_apply, add_zero]
    rw [hveq]
    dsimp only
    rw [hy_nom]
    simp only [scalarToEuclid_add, scalarToEuclid_smul, hrow, map_add, map_sub, map_smul,
      matCLM_sub, matCLM_smul, matCLM_mul, sub_apply, smul_apply, ContinuousLinearMap.comp_apply]
    abel
  rw [hproj_rep, intervalIntegral.integral_congr_ae hae_eq]

/-- Trajectory-independent observer-error exponential decay constants `(K_L, α_e)` depending only
on `A₀ - L * Abar₁`: when `A₀ - L * Abar₁` is Hurwitz stable, there exist `K_L, α_e > 0` such that
along every closed-loop output-feedback Filippov trajectory with `k_p ≠ 0`,
`‖η t - ηHat t‖ ≤ K_L * exp(-α_e * (t - t₀)) * ‖η t₀ - ηHat t₀‖` and `η t - ηHat t → 0`. -/
theorem exists_uniform_exp_decay_observer {m : ℕ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ} {Abar₁ : Matrix (Fin 1) (Fin m) ℝ}
    {L : Matrix (Fin m) (Fin 1) ℝ} (hHL : Matrix.IsHurwitzStable (A₀ - L * Abar₁)) :
    ∃ K_L α_e : ℝ, 0 < K_L ∧ 0 < α_e ∧
      ∀ {B₀ : Matrix (Fin m) (Fin 1) ℝ} {Bbar₁ k_p : ℝ} {K : Matrix (Fin 1) (Fin m) ℝ}
        {ΔA₁ : Matrix (Fin 1) (Fin m) ℝ} {ΔB₁ : ℝ}
        {ρ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ → ℝ → ℝ} {d : ℝ → ℝ} {ε t₀ : ℝ}
        {yHat y : ℝ → ℝ} {η Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)},
        k_p ≠ 0 →
        IsOutputFeedbackFilippovSol A₀ B₀ Abar₁ Bbar₁ k_p L K ΔA₁ ΔB₁ ρ d ε t₀
          yHat y η Z ηHat →
        (∀ t ≥ t₀, ‖η t - ηHat t‖ ≤ K_L * Real.exp (-α_e * (t - t₀)) * ‖η t₀ - ηHat t₀‖) ∧
        Tendsto (fun t ↦ η t - ηHat t) atTop (𝓝 0) := by
  have hCLM : (matCLM (A₀ - L * Abar₁)).IsHurwitzStable :=
    (Matrix.isHurwitzStable_toEuclideanCLM_iff (A₀ - L * Abar₁)).mpr hHL
  obtain ⟨K_L, α_e, hKL, hαe, hiss⟩ := ODE.exists_iss_bound_Ici_of_isHurwitzStable hCLM
  refine ⟨K_L, α_e, hKL, hαe, ?_⟩
  intro B₀ Bbar₁ k_p K ΔA₁ ΔB₁ ρ d ε t₀ yHat y η Z ηHat hk_p hsol
  obtain ⟨hηHat_eq, _⟩ := isOutputFeedbackFilippovSol_iff.mp hsol
  have hlin := hsol.isLinearCaratheodorySolFrom_err hk_p
  have hzero : ∀ᵐ s ∂volume.restrict (Ici t₀), ‖(0 : ℝ → EuclideanSpace ℝ (Fin m)) s‖ ≤ 0 :=
    ae_restrict_of_forall_mem measurableSet_Ici fun _ _ ↦ by simp
  have heq : ∀ t ≥ t₀, projErr L ((η t, y t), (yHat t, Z t)) = η t - ηHat t := fun t ht ↦ by
    have hsc_def : ∀ r : ℝ, ofScToEuclid r = scalarToEuclid r := fun _ ↦ rfl
    dsimp only [projErr, projEta, projZ, projY]
    simp [hsc_def, hηHat_eq t ht]
  refine ⟨fun t ht ↦ ?_,
    (ODE.tendsto_zero_of_isLinearCaratheodorySolFrom_of_tendsto_zero hCLM hlin
      tendsto_const_nhds).congr' (by
      filter_upwards [eventually_ge_atTop t₀] with t ht
      exact heq t ht)⟩
  have h := hiss _ 0 t₀ 0 hlin le_rfl hzero t ht
  rw [heq t ht, heq t₀ le_rfl] at h
  simpa only [mul_zero, add_zero] using h

/-- Along any closed-loop output-feedback Filippov trajectory with `k_p ≠ 0` and Hurwitz
`A₀ - L * Abar₁`, the state-estimation error `η(t) - ηHat(t)` decays exponentially to `0`. -/
theorem IsOutputFeedbackFilippovSol.exists_exp_decay_observer {m : ℕ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ} {B₀ : Matrix (Fin m) (Fin 1) ℝ}
    {Abar₁ : Matrix (Fin 1) (Fin m) ℝ} {Bbar₁ k_p : ℝ}
    {L : Matrix (Fin m) (Fin 1) ℝ} {K : Matrix (Fin 1) (Fin m) ℝ}
    {ΔA₁ : Matrix (Fin 1) (Fin m) ℝ} {ΔB₁ : ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ → ℝ → ℝ} {d : ℝ → ℝ} {ε t₀ : ℝ}
    {yHat y : ℝ → ℝ} {η Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)}
    (hk_p : k_p ≠ 0) (hHL : Matrix.IsHurwitzStable (A₀ - L * Abar₁))
    (hsol : IsOutputFeedbackFilippovSol A₀ B₀ Abar₁ Bbar₁ k_p L K ΔA₁ ΔB₁ ρ d ε t₀
      yHat y η Z ηHat) :
    ∃ K_e α_e : ℝ, 0 < K_e ∧ 0 < α_e ∧
      (∀ t ≥ t₀, ‖η t - ηHat t‖ ≤ K_e * Real.exp (-α_e * (t - t₀)) * ‖η t₀ - ηHat t₀‖) ∧
      Tendsto (fun t ↦ η t - ηHat t) atTop (𝓝 0) := by
  obtain ⟨K_L, α_e, hKL, hαe, hunif⟩ := exists_uniform_exp_decay_observer hHL
  obtain ⟨hexp, htend⟩ := hunif hk_p hsol
  exact ⟨K_L, α_e, hKL, hαe, hexp, htend⟩

/-- Finite-horizon Gronwall norm bound on `(η s, y s)` for `s ∈ [t₀, T]` along a closed-loop
output-feedback Filippov trajectory under canonical modulation when `0 < ε` and the estimation
errors `‖η s - ηHat s‖` and `|k_p δ(s) + l(s)|` are bounded on `[t₀, T]`. -/
theorem outputFeedback_gronwall_plant_on_interval {m : ℕ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ} {B₀ : Matrix (Fin m) (Fin 1) ℝ}
    {Abar₁ ΔA₁ : Matrix (Fin 1) (Fin m) ℝ} {Bbar₁ ΔB₁ k_p c : ℝ}
    {L : Matrix (Fin m) (Fin 1) ℝ} {K : Matrix (Fin 1) (Fin m) ℝ}
    {d : ℝ → ℝ} {ε t₀ T : ℝ}
    {yHat y : ℝ → ℝ} {η Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)}
    (hk_p : k_p ≠ 0) (hc : 0 ≤ c) (_hε : 0 < ε) (ht₀T : t₀ < T)
    {M_d M_Δ Z_b E_b : ℝ}
    (hd_le : ∀ t ≥ t₀, |d t| ≤ M_d)
    (hΔA : ‖ΔA₁‖ ≤ M_Δ) (hΔB : |ΔB₁| ≤ M_Δ)
    (hZ_le : ∀ s ∈ Icc t₀ T,
      |k_p * lumpedUncertainty k_p ΔA₁ ΔB₁ d (η s) (y s) s + auxFilterVar ε (yHat s) (y s)| ≤ Z_b)
    (hE_le : ∀ s ∈ Icc t₀ T, ‖η s - ηHat s‖ ≤ E_b)
    (hsol : IsOutputFeedbackFilippovSol A₀ B₀ Abar₁ Bbar₁ k_p L K ΔA₁ ΔB₁
      (canonicalOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_p c) d ε t₀
      yHat y η Z ηHat) :
    let Kg : ℝ := ‖A₀‖ + ‖B₀‖ + 2 * ‖Abar₁‖ + 2 * |Bbar₁| + ‖K * A₀‖ + ‖K * B₀‖ + 4 * M_Δ + 1
    let Bg : ℝ := (‖Abar₁‖ + ‖K * A₀‖) * E_b + Z_b + 2 * |k_p| * M_d + |k_p| * c + 1
    ∀ s ∈ Icc t₀ T,
      ‖(η s, y s)‖ ≤ Real.sqrt 2 *
        Real.sqrt ((‖η t₀‖ ^ 2 + |y t₀| ^ 2 + 1) * Real.exp ((4 * Kg + 2 * Bg) * (T - t₀))) := by
  intro Kg Bg
  obtain ⟨hηHat_eq, hinc⟩ := isOutputFeedbackFilippovSol_iff.mp hsol
  obtain ⟨v, hv_int, hrep, hae⟩ := hinc.2 T ht₀T
  let γ : ℝ → OFJoint m := fun t ↦ ((η t, y t), (yHat t, Z t))
  have hv_η := intervalIntegrable_clm_proj (projEta m) hv_int
  have hv_y := intervalIntegrable_clm_proj (projY m) hv_int
  have hrep_η : ∀ s ∈ Icc t₀ T,
      projEta m (γ s) = projEta m (γ t₀) + ∫ r in t₀..s, projEta m (v r) := fun s hs ↦ by
    have hsub : Set.uIcc t₀ s ⊆ Set.uIcc t₀ T :=
      Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le ht₀T.le])
    have h1 := congrArg (projEta m) (hrep s hs)
    change projEta m (γ s) = projEta m (γ t₀ + ∫ r in t₀..s, v r) at h1
    rw [h1, map_add, (projEta m).intervalIntegral_comp_comm (hv_int.mono_set hsub)]
  have hrep_y : ∀ s ∈ Icc t₀ T,
      projY m (γ s) = projY m (γ t₀) + ∫ r in t₀..s, projY m (v r) := fun s hs ↦ by
    have hsub : Set.uIcc t₀ s ⊆ Set.uIcc t₀ T :=
      Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le ht₀T.le])
    have h1 := congrArg (projY m) (hrep s hs)
    change projY m (γ s) = projY m (γ t₀ + ∫ r in t₀..s, v r) at h1
    rw [h1, map_add, (projY m).intervalIntegral_comp_comm (hv_int.mono_set hsub)]
  obtain ⟨⟨w1, hw1_int, hrw1⟩, _⟩ :=
    ODE.norm_sq_sub_eq_intervalIntegral (γ := fun s ↦ projEta m (γ s)) ht₀T.le hv_η hrep_η
  obtain ⟨⟨w2, hw2_int, hrw2⟩, _⟩ :=
    ODE.norm_sq_sub_eq_intervalIntegral (γ := fun s ↦ projY m (γ s)) ht₀T.le hv_y hrep_y
  let V : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * (‖η s‖ ^ 2 + ‖y s‖ ^ 2 + 1)
  have hV_ac : ODE.IsAbsolutelyContinuousOn V t₀ T := by
    refine ⟨fun s ↦ w1 s + w2 s, hw1_int.add hw2_int, fun s hs ↦ ?_⟩
    have hsub : Set.uIcc t₀ s ⊆ Set.uIcc t₀ T :=
      Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le ht₀T.le])
    rw [intervalIntegral.integral_add (hw1_int.mono_set hsub) (hw2_int.mono_set hsub)]
    dsimp only [V, projEta, projY, γ, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at hrw1 hrw2 ⊢
    linarith [hrw1 s hs, hrw2 s hs]
  have hae1 := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt (γ := fun s ↦ projEta m (γ s))
    ht₀T.le hv_η hrep_η
  have hae2 := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt (γ := fun s ↦ projY m (γ s))
    ht₀T.le hv_y hrep_y
  have hKg_nn : 0 ≤ Kg := by
    have hMΔ_nn : 0 ≤ M_Δ := (norm_nonneg ΔA₁).trans hΔA
    dsimp only [Kg]; positivity
  have hBg_nn : 0 ≤ Bg := by
    have hEb_nn : 0 ≤ E_b := (norm_nonneg _).trans (hE_le t₀ ⟨le_rfl, ht₀T.le⟩)
    have hZb_nn : 0 ≤ Z_b := (abs_nonneg _).trans (hZ_le t₀ ⟨le_rfl, ht₀T.le⟩)
    have hMd_nn : 0 ≤ M_d := (abs_nonneg _).trans (hd_le t₀ le_rfl)
    dsimp only [Bg]; positivity
  have hV_deriv : ∀ᵐ s ∂(volume.restrict (Icc t₀ T)),
      deriv V s ≤ (4 * Kg + 2 * Bg) * V s := by
    filter_upwards [hae1, hae2, hae, ae_restrict_mem measurableSet_Icc] with s hd1 hd2 hmem hs
    dsimp only [projEta, projY, γ, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at hd1 hd2
    rcases hmem with ⟨u, hu_mem, hveq⟩
    obtain ⟨w, hw, hu_eq⟩ := mem_stateFeedbackSetValuedControl_iff.mp hu_mem
    have hw1 : |w| ≤ 1 := (ODE.mem_setValuedSgn_iff.mp hw).1
    have hsgn1 : |ODE.scalarSgn k_p| ≤ 1 :=
      (ODE.mem_setValuedSgn_iff.mp (ODE.scalarSgn_mem_setValuedSgn k_p)).1
    have hv1 : (v s).1.1 = matCLM A₀ (η s) + matCLM B₀ (scalarToEuclid (y s)) :=
      congrArg (fun p : OFJoint m ↦ p.1.1) hveq
    have hv2 : (v s).1.2 = (matCLM (Abar₁ + ΔA₁) (η s)) 0 + (Bbar₁ + ΔB₁) * y s +
        k_p * (u + d s) := congrArg (fun p : OFJoint m ↦ p.1.2) hveq
    have hηHat_s : Z s + matCLM L (scalarToEuclid (y s)) = ηHat s := (hηHat_eq s hs.1).symm
    rw [hηHat_s] at hu_eq
    have hηHat_norm : ‖ηHat s‖ ≤ ‖η s‖ + E_b := by
      have h1 : ‖ηHat s‖ = ‖η s - (η s - ηHat s)‖ := congrArg norm (by abel)
      rw [h1]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (hE_le s hs))
    set δs : ℝ := lumpedUncertainty k_p ΔA₁ ΔB₁ d (η s) (y s) s
    set ls : ℝ := auxFilterVar ε (yHat s) (y s)
    have hδ_le : |k_p * δs| ≤ |k_p| * M_d + M_Δ * ‖η s‖ + M_Δ * |y s| := by
      have hmul : k_p * δs = k_p * d s + ((matCLM ΔA₁ (η s)) 0 + ΔB₁ * y s) := by
        dsimp only [δs]; rw [lumpedUncertainty_apply, mul_add, mul_div_cancel₀ _ hk_p]
      rw [hmul, add_assoc]
      refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_add_le _ _).trans (add_le_add ?_ ?_)))
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hd_le s hs.1) (abs_nonneg k_p)
      · exact (abs_rowMul_le ΔA₁ (η s)).trans
          (mul_le_mul_of_nonneg_right hΔA (norm_nonneg (η s)))
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_right hΔB (abs_nonneg (y s))
    have hl_le : |ls| ≤ Z_b + |k_p| * M_d + M_Δ * ‖η s‖ + M_Δ * |y s| := by
      have htri : |ls| ≤ |k_p * δs + ls| + |k_p * δs| := by
        calc |ls| = |(k_p * δs + ls) - k_p * δs| := by ring_nf
          _ ≤ |k_p * δs + ls| + |k_p * δs| := abs_sub _ _
      linarith [hZ_le s hs]
    have hkpu_le : |k_p * u| ≤ (‖Abar₁‖ + ‖K * A₀‖) * (‖η s‖ + E_b) +
        (|Bbar₁| + ‖K * B₀‖) * |y s| + |ls| + |k_p| * c := by
      set ρ_val : ℝ :=
        canonicalOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_p c s (ηHat s) (y s) ls
      have hρ_nn : 0 ≤ ρ_val := by
        dsimp only [ρ_val]; rw [canonicalOutputFeedbackModulation_apply]; positivity
      have hkpu1 : |k_p * u| ≤ |k_p| * ρ_val := by
        rw [hu_eq]
        have heq : |k_p * (-ODE.scalarSgn k_p * ρ_val * w)| =
            |k_p| * ρ_val * (|ODE.scalarSgn k_p| * |w|) := by
          calc |k_p * (-ODE.scalarSgn k_p * ρ_val * w)|
              = |-(k_p * ODE.scalarSgn k_p * ρ_val * w)| := congrArg abs (by ring)
            _ = |k_p| * |ODE.scalarSgn k_p| * ρ_val * |w| := by
                rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg hρ_nn]
            _ = |k_p| * ρ_val * (|ODE.scalarSgn k_p| * |w|) := by ring
        rw [heq]
        have hprod1 : |ODE.scalarSgn k_p| * |w| ≤ 1 := by
          calc |ODE.scalarSgn k_p| * |w| ≤ 1 * 1 :=
                mul_le_mul hsgn1 hw1 (abs_nonneg w) zero_le_one
            _ = 1 := mul_one 1
        exact (mul_le_mul_of_nonneg_left hprod1 (mul_nonneg (abs_nonneg k_p) hρ_nn)).trans_eq
          (mul_one _)
      have hk_pos : 0 < |k_p| := abs_pos.mpr hk_p
      have hkp_mod : |k_p| * ρ_val =
          (‖Abar₁‖ + ‖K * A₀‖) * ‖ηHat s‖ + (|Bbar₁| + ‖K * B₀‖) * |y s| + |ls| + |k_p| * c := by
        dsimp only [ρ_val]
        rw [canonicalOutputFeedbackModulation_apply, mul_add, mul_div_cancel₀ _ hk_pos.ne']
        ring
      have hη_mul := mul_le_mul_of_nonneg_left hηHat_norm (by positivity : 0 ≤ ‖Abar₁‖ + ‖K * A₀‖)
      linarith
    have hv1_norm : ‖(v s).1.1‖ ≤ ‖A₀‖ * ‖η s‖ + ‖B₀‖ * |y s| := by
      rw [hv1]
      exact (norm_add_le _ _).trans (add_le_add (norm_matCLM_le A₀ (η s))
        (norm_colMulScalar_le B₀ (y s)))
    have hv2_norm : |(v s).1.2| ≤
        (‖Abar₁‖ + M_Δ) * ‖η s‖ + (|Bbar₁| + M_Δ) * |y s| + |k_p * u| + |k_p| * M_d := by
      rw [hv2, matCLM_add, add_apply, PiLp.add_apply, add_mul, mul_add]
      have ha1 : |(matCLM Abar₁ (η s)) 0| ≤ ‖Abar₁‖ * ‖η s‖ := abs_rowMul_le Abar₁ (η s)
      have ha2 : |(matCLM ΔA₁ (η s)) 0| ≤ M_Δ * ‖η s‖ :=
        (abs_rowMul_le ΔA₁ (η s)).trans (mul_le_mul_of_nonneg_right hΔA (norm_nonneg _))
      have hb1 : |Bbar₁ * y s| = |Bbar₁| * |y s| := abs_mul _ _
      have hb2 : |ΔB₁ * y s| ≤ M_Δ * |y s| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hΔB (abs_nonneg _)
      have hd1 : |k_p * d s| ≤ |k_p| * M_d := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hd_le s hs.1) (abs_nonneg _)
      have htri : |(matCLM Abar₁ (η s)) 0 + (matCLM ΔA₁ (η s)) 0 + (Bbar₁ * y s + ΔB₁ * y s) +
          (k_p * u + k_p * d s)| ≤
          |(matCLM Abar₁ (η s)) 0| + |(matCLM ΔA₁ (η s)) 0| + |Bbar₁ * y s| + |ΔB₁ * y s| +
            |k_p * u| + |k_p * d s| := by
        calc |(matCLM Abar₁ (η s)) 0 + (matCLM ΔA₁ (η s)) 0 + (Bbar₁ * y s + ΔB₁ * y s) +
              (k_p * u + k_p * d s)|
            ≤ |(matCLM Abar₁ (η s)) 0 + (matCLM ΔA₁ (η s)) 0 + (Bbar₁ * y s + ΔB₁ * y s)| +
                |k_p * u + k_p * d s| := abs_add_le _ _
          _ ≤ |(matCLM Abar₁ (η s)) 0 + (matCLM ΔA₁ (η s)) 0| + |Bbar₁ * y s + ΔB₁ * y s| +
                (|k_p * u| + |k_p * d s|) := add_le_add (abs_add_le _ _) (abs_add_le _ _)
          _ ≤ _ := by
              have h_1 := abs_add_le ((matCLM Abar₁ (η s)) 0) ((matCLM ΔA₁ (η s)) 0)
              have h_2 := abs_add_le (Bbar₁ * y s) (ΔB₁ * y s)
              linarith
      linarith
    have hnorm_p : max ‖η s‖ |y s| = ‖(η s, y s)‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
    have hη_le_p : ‖η s‖ ≤ ‖(η s, y s)‖ := by rw [← hnorm_p]; exact le_max_left _ _
    have hy_le_p : |y s| ≤ ‖(η s, y s)‖ := by rw [← hnorm_p]; exact le_max_right _ _
    have hv_sum : ‖(v s).1.1‖ + |(v s).1.2| ≤ Kg * ‖(η s, y s)‖ + Bg := by
      have hv12_raw : ‖(v s).1.1‖ + |(v s).1.2| ≤
          (‖A₀‖ + 2 * ‖Abar₁‖ + ‖K * A₀‖ + 2 * M_Δ) * ‖η s‖ +
          (‖B₀‖ + 2 * |Bbar₁| + ‖K * B₀‖ + 2 * M_Δ) * |y s| +
          ((‖Abar₁‖ + ‖K * A₀‖) * E_b + Z_b + 2 * |k_p| * M_d + |k_p| * c) := by
        have h_exp : (‖Abar₁‖ + ‖K * A₀‖) * (‖η s‖ + E_b) =
            (‖Abar₁‖ + ‖K * A₀‖) * ‖η s‖ + (‖Abar₁‖ + ‖K * A₀‖) * E_b := mul_add _ _ _
        linarith
      have hMΔ_nn : 0 ≤ M_Δ := (norm_nonneg ΔA₁).trans hΔA
      have h1 : (‖A₀‖ + 2 * ‖Abar₁‖ + ‖K * A₀‖ + 2 * M_Δ) * ‖η s‖ ≤
          (‖A₀‖ + 2 * ‖Abar₁‖ + ‖K * A₀‖ + 2 * M_Δ) * ‖(η s, y s)‖ :=
        mul_le_mul_of_nonneg_left hη_le_p (by positivity)
      have h2 : (‖B₀‖ + 2 * |Bbar₁| + ‖K * B₀‖ + 2 * M_Δ) * |y s| ≤
          (‖B₀‖ + 2 * |Bbar₁| + ‖K * B₀‖ + 2 * M_Δ) * ‖(η s, y s)‖ :=
        mul_le_mul_of_nonneg_left hy_le_p (by positivity)
      have hsum_K : (‖A₀‖ + 2 * ‖Abar₁‖ + ‖K * A₀‖ + 2 * M_Δ) * ‖(η s, y s)‖ +
          (‖B₀‖ + 2 * |Bbar₁| + ‖K * B₀‖ + 2 * M_Δ) * ‖(η s, y s)‖ ≤ Kg * ‖(η s, y s)‖ := by
        have hcoef : (‖A₀‖ + 2 * ‖Abar₁‖ + ‖K * A₀‖ + 2 * M_Δ) +
            (‖B₀‖ + 2 * |Bbar₁| + ‖K * B₀‖ + 2 * M_Δ) ≤ Kg := by
          dsimp only [Kg]; linarith
        calc (‖A₀‖ + 2 * ‖Abar₁‖ + ‖K * A₀‖ + 2 * M_Δ) * ‖(η s, y s)‖ +
              (‖B₀‖ + 2 * |Bbar₁| + ‖K * B₀‖ + 2 * M_Δ) * ‖(η s, y s)‖
            = ((‖A₀‖ + 2 * ‖Abar₁‖ + ‖K * A₀‖ + 2 * M_Δ) +
                (‖B₀‖ + 2 * |Bbar₁| + ‖K * B₀‖ + 2 * M_Δ)) * ‖(η s, y s)‖ := (add_mul _ _ _).symm
          _ ≤ Kg * ‖(η s, y s)‖ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
      have hsum_B : (‖Abar₁‖ + ‖K * A₀‖) * E_b + Z_b + 2 * |k_p| * M_d + |k_p| * c ≤ Bg := by
        dsimp only [Bg]; linarith
      linarith
    have hsq1 : HasDerivAt (fun r ↦ (1 / 2 : ℝ) * ‖η r‖ ^ 2) (inner ℝ (η s) (v s).1.1) s := by
      convert (hd1.norm_sq.const_mul (1 / 2 : ℝ)).congr_deriv ?_ using 1; ring
    have hsq2 : HasDerivAt (fun r ↦ (1 / 2 : ℝ) * ‖y r‖ ^ 2) (inner ℝ (y s) (v s).1.2) s := by
      convert ((hd2.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv ?_ using 1
      · ext r; simp [Real.norm_eq_abs, sq_abs]
      · simp [mul_comm]; ring
    have hdV : HasDerivAt V (inner ℝ (η s) (v s).1.1 + inner ℝ (y s) (v s).1.2) s := by
      convert (hsq1.fun_add hsq2).add_const (1 / 2 : ℝ) using 1
      ext r; dsimp only [V]; ring
    rw [hdV.deriv]
    have hp1 : inner ℝ (η s) (v s).1.1 ≤ ‖(η s, y s)‖ * ‖(v s).1.1‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hη_le_p (norm_nonneg _))
    have hp2 : inner ℝ (y s) (v s).1.2 ≤ ‖(η s, y s)‖ * |(v s).1.2| := by
      have h := real_inner_le_norm (y s) (v s).1.2
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
      exact h.trans (mul_le_mul_of_nonneg_right hy_le_p (abs_nonneg _))
    have hp_prod : inner ℝ (η s) (v s).1.1 + inner ℝ (y s) (v s).1.2 ≤
        Kg * ‖(η s, y s)‖ ^ 2 + Bg * ‖(η s, y s)‖ := by
      have hmul_sum := mul_le_mul_of_nonneg_left hv_sum (norm_nonneg (η s, y s))
      calc inner ℝ (η s) (v s).1.1 + inner ℝ (y s) (v s).1.2
          ≤ ‖(η s, y s)‖ * (‖(v s).1.1‖ + |(v s).1.2|) := by linarith
        _ ≤ ‖(η s, y s)‖ * (Kg * ‖(η s, y s)‖ + Bg) := hmul_sum
        _ = Kg * ‖(η s, y s)‖ ^ 2 + Bg * ‖(η s, y s)‖ := by ring
    have hsq_p : ‖(η s, y s)‖ ^ 2 ≤ 2 * V s := by
      set ps : ℝ := ‖(η s, y s)‖
      have hp_eq : ps = max ‖η s‖ |y s| := hnorm_p.symm
      rw [hp_eq]; dsimp only [V]
      rcases max_choice ‖η s‖ |y s| with hmax | hmax <;> rw [hmax]
      · linarith [sq_nonneg ‖y s‖]
      · rw [sq_abs, Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg ‖η s‖]
    have hV_nn : 0 ≤ V s := by dsimp only [V]; positivity
    have hp_lin : ‖(η s, y s)‖ ≤ 2 * V s := by
      set ps : ℝ := ‖(η s, y s)‖
      have hhalf : ps ≤ (ps ^ 2 + 1) / 2 := by linarith [sq_nonneg (ps - 1)]
      have hV_lb : (ps ^ 2 + 1) / 2 ≤ V s := by
        have h1 : ps ^ 2 ≤ 2 * V s - 1 := by
          have hp_eq : ps = max ‖η s‖ |y s| := hnorm_p.symm
          rw [hp_eq]; dsimp only [V]
          rcases max_choice ‖η s‖ |y s| with hmax | hmax <;> rw [hmax]
          · linarith [sq_nonneg ‖y s‖]
          · rw [sq_abs, Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg ‖η s‖]
        linarith
      linarith
    have hk1 : Kg * ‖(η s, y s)‖ ^ 2 ≤ Kg * (2 * V s) := mul_le_mul_of_nonneg_left hsq_p hKg_nn
    have hb1 : Bg * ‖(η s, y s)‖ ≤ Bg * (2 * V s) := mul_le_mul_of_nonneg_left hp_lin hBg_nn
    have hKgV : 0 ≤ Kg * V s := mul_nonneg hKg_nn hV_nn
    linarith
  intro s hs
  have hV_le : V s ≤ V t₀ * Real.exp ((4 * Kg + 2 * Bg) * (s - t₀)) := by
    rcases hs.1.eq_or_lt with rfl | hst
    · simp
    · obtain ⟨vV, hvV_int, hV_rep⟩ := hV_ac
      have hsub_u : Set.uIcc t₀ s ⊆ Set.uIcc t₀ T :=
        Set.uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hs.1 hs.2)
      have hV_ac_s : ODE.IsAbsolutelyContinuousOn V t₀ s :=
        ⟨vV, hvV_int.mono_set hsub_u, fun r hr ↦ hV_rep r ⟨hr.1, hr.2.trans hs.2⟩⟩
      have hsub_icc : Set.Icc t₀ s ⊆ Set.Icc t₀ T := Set.Icc_subset_Icc_right hs.2
      have hle := ODE.le_mul_exp_of_isAbsolutelyContinuousOn_Icc_ae_deriv_le
        (ρ := -(4 * Kg + 2 * Bg)) hst.le hV_ac_s
        (by filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_icc hV_deriv] with r hr
            linarith)
      simpa only [neg_neg] using hle
  have hmono : V t₀ * Real.exp ((4 * Kg + 2 * Bg) * (s - t₀)) ≤
      V t₀ * Real.exp ((4 * Kg + 2 * Bg) * (T - t₀)) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by dsimp only [V]; positivity)
    exact mul_le_mul_of_nonneg_left (by linarith [hs.2]) (by positivity)
  have hsq_p : ‖(η s, y s)‖ ^ 2 ≤ 2 * V s := by
    have hnorm_p : max ‖η s‖ |y s| = ‖(η s, y s)‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
    rw [← hnorm_p]; dsimp only [V]
    rcases max_choice ‖η s‖ |y s| with hmax | hmax <;> rw [hmax]
    · linarith [sq_nonneg ‖y s‖]
    · rw [sq_abs, Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg ‖η s‖]
  have hVt0 : 2 * V t₀ = ‖η t₀‖ ^ 2 + |y t₀| ^ 2 + 1 := by
    dsimp only [V]; rw [Real.norm_eq_abs]; ring
  have hsq_final : ‖(η s, y s)‖ ^ 2 ≤
      2 * ((‖η t₀‖ ^ 2 + |y t₀| ^ 2 + 1) * Real.exp ((4 * Kg + 2 * Bg) * (T - t₀))) := by
    have h1 : 2 * V s ≤ (2 * V t₀) * Real.exp ((4 * Kg + 2 * Bg) * (T - t₀)) := by
      calc 2 * V s ≤ 2 * (V t₀ * Real.exp ((4 * Kg + 2 * Bg) * (s - t₀))) := by linarith
        _ ≤ 2 * (V t₀ * Real.exp ((4 * Kg + 2 * Bg) * (T - t₀))) := by linarith
        _ = (2 * V t₀) * Real.exp ((4 * Kg + 2 * Bg) * (T - t₀)) := by ring
    rw [hVt0] at h1
    have hnn : 0 ≤ (‖η t₀‖ ^ 2 + |y t₀| ^ 2 + 1) * Real.exp ((4 * Kg + 2 * Bg) * (T - t₀)) := by
      positivity
    linarith
  calc ‖(η s, y s)‖ = Real.sqrt (‖(η s, y s)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (2 * ((‖η t₀‖ ^ 2 + |y t₀| ^ 2 + 1) *
          Real.exp ((4 * Kg + 2 * Bg) * (T - t₀)))) := Real.sqrt_le_sqrt hsq_final
    _ = Real.sqrt 2 *
          Real.sqrt ((‖η t₀‖ ^ 2 + |y t₀| ^ 2 + 1) * Real.exp ((4 * Kg + 2 * Bg) * (T - t₀))) :=
        Real.sqrt_mul (by norm_num) _

/-- Finite-time reaching of `slidingVar K (ηHat t) (y t) = 0` on `[t₁, T]` along a closed-loop
output-feedback Filippov trajectory whenever `0 < ε` and the observer and uncertainty estimation
errors are dominated by `|k_p| * c - μ` on `[t₁, T]`. -/
theorem outputFeedback_reaching_on_subinterval {m : ℕ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ} {B₀ : Matrix (Fin m) (Fin 1) ℝ}
    {Abar₁ ΔA₁ : Matrix (Fin 1) (Fin m) ℝ} {Bbar₁ ΔB₁ k_p k_min c μ : ℝ}
    {L : Matrix (Fin m) (Fin 1) ℝ} {K : Matrix (Fin 1) (Fin m) ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ → ℝ → ℝ} {d : ℝ → ℝ} {ε t₀ t₁ T : ℝ}
    {yHat y : ℝ → ℝ} {η Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)}
    (hk_min : 0 < k_min) (hk_le : k_min ≤ |k_p|) (_hε : 0 < ε) (hμ : 0 < μ)
    (ht₀t₁ : t₀ ≤ t₁) (ht₁T : t₁ < T)
    (hρ : IsOutputFeedbackModulation A₀ B₀ Abar₁ Bbar₁ K k_min c ρ)
    (hsol : IsOutputFeedbackFilippovSol A₀ B₀ Abar₁ Bbar₁ k_p L K ΔA₁ ΔB₁ ρ d ε t₀
      yHat y η Z ηHat)
    (hdom : ∀ s ∈ Icc t₁ T,
      (‖Abar₁‖ + ‖K * L * Abar₁‖) * ‖η s - ηHat s‖ +
        |k_p * lumpedUncertainty k_p ΔA₁ ΔB₁ d (η s) (y s) s + auxFilterVar ε (yHat s) (y s)| ≤
        |k_p| * c - μ) :
    ∀ t ∈ Icc t₁ T, t₁ + |slidingVar K (ηHat t₁) (y t₁)| / μ ≤ t →
      slidingVar K (ηHat t) (y t) = 0 := by
  have hk_p : k_p ≠ 0 := abs_ne_zero.mp (hk_min.trans_le hk_le).ne'
  obtain ⟨hηHat_eq, hinc⟩ := isOutputFeedbackFilippovSol_iff.mp hsol
  let γ : ℝ → OFJoint m := fun t ↦ ((η t, y t), (yHat t, Z t))
  let s_fn : ℝ → ℝ := fun t ↦ projSliding K L (γ t)
  have hsc_def : ∀ r : ℝ, ofScToEuclid r = scalarToEuclid r := fun _ ↦ rfl
  have hs_eq : ∀ t ≥ t₀, s_fn t = slidingVar K (ηHat t) (y t) := fun t ht ↦ by
    dsimp only [s_fn, projSliding, projY, projZ, γ]
    simp [hsc_def, slidingVar_apply, hηHat_eq t ht]
  have ht₀T : t₀ < T := ht₀t₁.trans_lt ht₁T
  have hs_ac_t₀T : ODE.IsAbsolutelyContinuousOn s_fn t₀ T :=
    isAbsolutelyContinuousOn_clm_proj (projSliding K L) ht₀T.le
      (hinc.isAbsolutelyContinuousOn ht₀T.le)
  have hs_ac : ODE.IsAbsolutelyContinuousOn s_fn t₁ T :=
    isAbsolutelyContinuousOn_shift ht₀t₁ ht₁T.le hs_ac_t₀T
  obtain ⟨vs, hvs_int, hs_rep⟩ := hs_ac
  have hae_inc := (hinc.2 T ht₀T).ae_hasDerivAt_mem ht₀T.le
  have hs_ineq : ∀ᵐ s ∂(volume.restrict (Icc t₁ T)),
      s_fn s * deriv s_fn s ≤ -μ * |s_fn s| := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ht₀t₁) hae_inc,
      ae_restrict_mem measurableSet_Icc] with s ⟨hdγ, u, hu_mem, hveq⟩ hs_mem
    have ht₀s : t₀ ≤ s := ht₀t₁.trans hs_mem.1
    obtain ⟨w, hw, hu_eq⟩ := mem_stateFeedbackSetValuedControl_iff.mp hu_mem
    have hηHat_s : Z s + matCLM L (scalarToEuclid (y s)) = ηHat s := (hηHat_eq s ht₀s).symm
    rw [hηHat_s] at hw hu_eq
    have hds : HasDerivAt s_fn (projSliding K L _) s :=
      (projSliding K L).hasFDerivAt.comp_hasDerivAt s hdγ
    rw [hds.deriv, hveq]
    have hy_nom := yDeriv_eq_nominal_add_lumpedUncertainty Abar₁ ΔA₁ Bbar₁ ΔB₁ k_p d
      (η s) (y s) u s hk_p
    have hrow : scalarToEuclid ((matCLM Abar₁ (η s)) 0) = matCLM Abar₁ (η s) :=
      scalarToEuclid_euclidScalar (matCLM Abar₁ (η s))
    have hproj_val : projSliding K L
        ((matCLM A₀ (η s) + matCLM B₀ (scalarToEuclid (y s)),
          (matCLM (Abar₁ + ΔA₁) (η s)) 0 + (Bbar₁ + ΔB₁) * y s + k_p * (u + d s)),
         ((matCLM Abar₁ (Z s + matCLM L (scalarToEuclid (y s)))) 0 + Bbar₁ * y s + k_p * u -
            (yHat s - y s) / ε,
          matCLM (A₀ - L * Abar₁) (Z s + matCLM L (scalarToEuclid (y s))) +
            matCLM (B₀ - Bbar₁ • L) (scalarToEuclid (y s)) -
            matCLM L (scalarToEuclid (k_p * (u +
              lumpedUncertainty k_p ΔA₁ ΔB₁ d (η s) (y s) s))))) =
        (matCLM Abar₁ (η s)) 0 + Bbar₁ * y s +
          k_p * (u + lumpedUncertainty k_p ΔA₁ ΔB₁ d (η s) (y s) s) -
          (matCLM (K * A₀) (ηHat s)) 0 - (matCLM (K * B₀) (scalarToEuclid (y s))) 0 -
          (matCLM (K * L * Abar₁) (η s - ηHat s)) 0 := by
      dsimp only [projSliding, projY, projZ]
      simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hsc_def,
        PiLp.proj_apply, hηHat_s]
      rw [hy_nom]
      have hz_sum : matCLM (A₀ - L * Abar₁) (ηHat s) +
          matCLM (B₀ - Bbar₁ • L) (scalarToEuclid (y s)) -
          matCLM L (scalarToEuclid (k_p * (u + lumpedUncertainty k_p ΔA₁ ΔB₁ d (η s) (y s) s))) +
          matCLM L (scalarToEuclid ((matCLM Abar₁ (η s)) 0 + Bbar₁ * y s +
            k_p * (u + lumpedUncertainty k_p ΔA₁ ΔB₁ d (η s) (y s) s))) =
          matCLM A₀ (ηHat s) + matCLM B₀ (scalarToEuclid (y s)) +
            matCLM (L * Abar₁) (η s - ηHat s) := by
        simp only [scalarToEuclid_add, scalarToEuclid_smul, hrow, map_add, map_sub, map_smul,
          matCLM_sub, matCLM_smul, matCLM_mul, sub_apply, smul_apply,
          ContinuousLinearMap.comp_apply]
        abel
      rw [hz_sum, map_add, map_add, PiLp.add_apply, PiLp.add_apply, ← matCLM_mul_apply,
        ← matCLM_mul_apply, ← matCLM_mul_apply, ← Matrix.mul_assoc]
      ring
    rw [hproj_val, hs_eq s ht₀s]
    have hdiss := outputFeedback_filippov_dissipation_le K L hk_min hk_le hρ s (η s) (ηHat s)
      (y s) (auxFilterVar ε (yHat s) (y s)) (lumpedUncertainty k_p ΔA₁ ΔB₁ d (η s) (y s) s) hw
    rw [← hu_eq] at hdiss
    have hdom_s := hdom s hs_mem
    have hprod : |slidingVar K (ηHat s) (y s)| *
        (‖Abar₁‖ * ‖η s - ηHat s‖ + ‖K * L * Abar₁‖ * ‖η s - ηHat s‖ +
          |k_p * lumpedUncertainty k_p ΔA₁ ΔB₁ d (η s) (y s) s +
            auxFilterVar ε (yHat s) (y s)|) ≤
        |slidingVar K (ηHat s) (y s)| * (|k_p| * c - μ) := by
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      linarith
    linarith
  have hs_fn_cont : ContinuousOn s_fn (Ici t₀) :=
    (projSliding K L).continuous.comp_continuousOn hinc.1
  have hant : AntitoneOn (fun r ↦ |s_fn r|) (Icc t₁ T) := by
    intro a ha b hb hab
    rcases hab.eq_or_lt with rfl | hab_lt
    · exact le_rfl
    have hab_sub : uIcc a b ⊆ uIcc t₁ T := by
      rw [uIcc_of_le hab_lt.le, uIcc_of_le ht₁T.le]
      exact Icc_subset_Icc ha.1 hb.2
    have hsub_at₁ : uIcc t₁ a ⊆ uIcc t₁ T := by
      rw [uIcc_of_le ha.1, uIcc_of_le ht₁T.le]
      exact Icc_subset_Icc_right ha.2
    have hrep_ab : ∀ r ∈ Icc a b, s_fn r = s_fn a + ∫ u in a..r, vs u := fun r hr ↦ by
      have hsub_ar : uIcc a r ⊆ uIcc t₁ T := by
        rw [uIcc_of_le hr.1, uIcc_of_le ht₁T.le]
        exact Icc_subset_Icc ha.1 (hr.2.trans hb.2)
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hvs_int.mono_set hsub_at₁) (hvs_int.mono_set hsub_ar)
      rw [hs_rep r ⟨ha.1.trans hr.1, hr.2.trans hb.2⟩, hs_rep a ha, ← hadj, add_assoc]
    have hae_vs := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt ht₁T.le hvs_int hs_rep
    have hsq := (ODE.norm_sq_sub_eq_intervalIntegral hab_lt.le (hvs_int.mono_set hab_sub) hrep_ab).2
    have hsub_icc : Icc a b ⊆ Icc t₁ T := Icc_subset_Icc ha.1 hb.2
    have hae_nonpos : ∀ᵐ u ∂(volume.restrict (Icc a b)), inner ℝ (s_fn u) (vs u) ≤ 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_icc hae_vs,
        ae_restrict_of_ae_restrict_of_subset hsub_icc hs_ineq] with u hdu hineq
      rw [real_inner_eq_re_inner, RCLike.re_to_real, RCLike.inner_apply, conj_trivial, mul_comm,
        ← hdu.deriv]
      exact hineq.trans (by linarith [mul_nonneg hμ.le (abs_nonneg (s_fn u))])
    have hint_nonpos : ∫ u in a..b, inner ℝ (s_fn u) (vs u) ≤ 0 := by
      have hint_ab : IntervalIntegrable (fun u ↦ inner ℝ (s_fn u) (vs u)) volume a b := by
        obtain ⟨w, hw, hrw⟩ :=
          (ODE.norm_sq_sub_eq_intervalIntegral hab_lt.le (hvs_int.mono_set hab_sub) hrep_ab).1
        have hae_w : ∀ᵐ u ∂(volume.restrict (Icc a b)), w u = inner ℝ (s_fn u) (vs u) := by
          filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hab_lt.le hw hrw,
            ae_restrict_of_ae_restrict_of_subset hsub_icc hae_vs] with u hdw hdu
          have hsq_d : HasDerivAt (fun r ↦ (1 / 2 : ℝ) * ‖s_fn r‖ ^ 2)
              (inner ℝ (s_fn u) (vs u)) u := by
            convert ((hdu.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv ?_ using 1
            · ext r; simp [Real.norm_eq_abs, sq_abs]
            · simp [mul_comm]; ring
          exact hdw.unique hsq_d
        exact hw.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr <| by
          filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae_w] with u hu humem
          exact hu (Ioc_subset_Icc_self (uIoc_of_le hab_lt.le ▸ humem)))
      rw [← intervalIntegral.integral_zero (a := a) (b := b)]
      exact intervalIntegral.integral_mono_ae_restrict hab_lt.le hint_ab intervalIntegrable_const
        hae_nonpos
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    have hsq_le : |s_fn b| ^ 2 ≤ |s_fn a| ^ 2 := by rw [sq_abs, sq_abs]; linarith
    exact (abs_le_of_sq_le_sq' hsq_le (abs_nonneg (s_fn a))).2
  intro t ht hreach_t
  rw [← hs_eq t (ht₀t₁.trans ht.1)]
  rw [← hs_eq t₁ ht₀t₁] at hreach_t
  by_contra hne
  have hst_pos : 0 < |s_fn t| := abs_pos.mpr hne
  have ht₁_lt : t₁ < t := by
    refine lt_of_le_of_ne ht.1 fun hEq ↦ ?_
    subst hEq
    have h0 : |s_fn t₁| / μ ≤ 0 := by linarith
    have hnn : 0 < |s_fn t₁| / μ := div_pos hst_pos hμ
    linarith
  have hnonzero : ∀ u ∈ Icc t₁ t, s_fn u ≠ 0 := fun u hu hzero ↦ by
    have hle := hant ⟨hu.1, hu.2.trans ht.2⟩ ht hu.2
    dsimp only at hle
    rw [hzero, abs_zero] at hle
    linarith
  have hsub_t : uIcc t₁ t ⊆ uIcc t₁ T :=
    uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le ht.1 ht.2)
  have hvs_int_t : IntervalIntegrable vs volume t₁ t := hvs_int.mono_set hsub_t
  have hs_rep_t : ∀ r ∈ Icc t₁ t, s_fn r = s_fn t₁ + ∫ u in t₁..r, vs u := fun r hr ↦
    hs_rep r ⟨hr.1, hr.2.trans ht.2⟩
  have hae_d := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt ht₁_lt.le hvs_int_t hs_rep_t
  have hderiv_t : ∀ᵐ r ∂(volume.restrict (Icc t₁ t)), s_fn r * deriv s_fn r ≤ -μ * |s_fn r| :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hs_ineq
  have hsub_eq : s_fn t - s_fn t₁ = ∫ u in t₁..t, vs u := by
    linarith [hs_rep_t t ⟨ht₁_lt.le, le_rfl⟩]
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hall_neg : ∀ u ∈ Icc t₁ t, s_fn u < 0 := fun u hu ↦ by
      by_contra hge; push Not at hge
      have hpos_u : 0 < s_fn u := lt_of_le_of_ne hge (hnonzero u hu).symm
      obtain ⟨r, hr, hsr⟩ := intermediate_value_Icc' hu.2
        (hs_fn_cont.mono fun _ hx ↦ ht₀t₁.trans (hu.1.trans hx.1)) ⟨hneg.le, hpos_u.le⟩
      exact hnonzero r ⟨hu.1.trans hr.1, hr.2⟩ hsr
    have hae_ge : ∀ᵐ u ∂(volume.restrict (Icc t₁ t)), μ ≤ vs u := by
      filter_upwards [hae_d, hderiv_t, ae_restrict_mem measurableSet_Icc] with u hdu hineq humem
      have hsu : s_fn u < 0 := hall_neg u humem
      rw [hdu.deriv, abs_of_neg hsu] at hineq; nlinarith
    have hint_ge : μ * (t - t₁) ≤ ∫ u in t₁..t, vs u := by
      have hconst : ∫ _ in t₁..t, μ = μ * (t - t₁) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [← hconst]
      exact intervalIntegral.integral_mono_ae_restrict ht₁_lt.le intervalIntegrable_const
        hvs_int_t hae_ge
    have hst₁_neg : s_fn t₁ < 0 := hall_neg t₁ (left_mem_Icc.mpr ht₁_lt.le)
    rw [abs_of_neg hst₁_neg] at hreach_t
    have hmul : -s_fn t₁ ≤ μ * (t - t₁) :=
      (div_le_iff₀' hμ).mp (by linarith : -s_fn t₁ / μ ≤ t - t₁)
    linarith
  · have hall_pos : ∀ u ∈ Icc t₁ t, 0 < s_fn u := fun u hu ↦ by
      by_contra hle; push Not at hle
      have hneg_u : s_fn u < 0 := lt_of_le_of_ne hle (hnonzero u hu)
      obtain ⟨r, hr, hsr⟩ := intermediate_value_Icc hu.2
        (hs_fn_cont.mono fun _ hx ↦ ht₀t₁.trans (hu.1.trans hx.1)) ⟨hneg_u.le, hpos.le⟩
      exact hnonzero r ⟨hu.1.trans hr.1, hr.2⟩ hsr
    have hae_le : ∀ᵐ u ∂(volume.restrict (Icc t₁ t)), vs u ≤ -μ := by
      filter_upwards [hae_d, hderiv_t, ae_restrict_mem measurableSet_Icc] with u hdu hineq humem
      have hsu : 0 < s_fn u := hall_pos u humem
      rw [hdu.deriv, abs_of_pos hsu] at hineq; nlinarith
    have hint_le : ∫ u in t₁..t, vs u ≤ -μ * (t - t₁) := by
      have hconst : ∫ _ in t₁..t, -μ = -μ * (t - t₁) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [← hconst]
      exact intervalIntegral.integral_mono_ae_restrict ht₁_lt.le hvs_int_t
        intervalIntegrable_const hae_le
    have hst₁_pos : 0 < s_fn t₁ := hall_pos t₁ (left_mem_Icc.mpr ht₁_lt.le)
    rw [abs_of_pos hst₁_pos] at hreach_t
    have hmul : s_fn t₁ ≤ μ * (t - t₁) :=
      (div_le_iff₀' hμ).mp (by linarith : s_fn t₁ / μ ≤ t - t₁)
    linarith

/-- Along any closed-loop output-feedback Filippov trajectory on `[t₀, ∞)`, for every `t₂ ≥ t₀`,
the internal state `η` satisfies the linear Carathéodory equation
`η' = (A₀ + B₀ K) η + B₀ s - B₀ K (η - ηHat)` from `t₂`. -/
theorem IsOutputFeedbackFilippovSol.isLinearCaratheodorySolFrom_eta {m : ℕ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ} {B₀ : Matrix (Fin m) (Fin 1) ℝ}
    {Abar₁ ΔA₁ : Matrix (Fin 1) (Fin m) ℝ} {Bbar₁ ΔB₁ k_p : ℝ}
    {L : Matrix (Fin m) (Fin 1) ℝ} {K : Matrix (Fin 1) (Fin m) ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ → ℝ → ℝ} {d : ℝ → ℝ} {ε t₀ t₂ : ℝ}
    {yHat y : ℝ → ℝ} {η Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)}
    (ht₀t₂ : t₀ ≤ t₂)
    (hsol : IsOutputFeedbackFilippovSol A₀ B₀ Abar₁ Bbar₁ k_p L K ΔA₁ ΔB₁ ρ d ε t₀
      yHat y η Z ηHat) :
    ODE.IsLinearCaratheodorySolFrom (matCLM (A₀ + B₀ * K))
      (fun r ↦ matCLM B₀ (scalarToEuclid (slidingVar K (ηHat r) (y r))) -
        matCLM (B₀ * K) (η r - ηHat r)) t₂ η := by
  obtain ⟨hηHat_eq_sol, hinc⟩ := isOutputFeedbackFilippovSol_iff.mp hsol
  let γ : ℝ → OFJoint m := fun t ↦ ((η t, y t), (yHat t, Z t))
  have hη_cont : ContinuousOn η (Ici t₀) := (projEta m).continuous.comp_continuousOn hinc.1
  have hy_cont : ContinuousOn y (Ici t₀) := (projY m).continuous.comp_continuousOn hinc.1
  have hZ_cont : ContinuousOn Z (Ici t₀) := (projZ m).continuous.comp_continuousOn hinc.1
  have hηHat_cont : ContinuousOn ηHat (Ici t₀) :=
    (hZ_cont.add ((matCLM L).continuous.comp_continuousOn
      (ofScToEuclid.continuous.comp_continuousOn hy_cont))).congr fun r hr ↦ hηHat_eq_sol r hr
  let g_true : ℝ → EuclideanSpace ℝ (Fin m) := fun r ↦
    matCLM B₀ (scalarToEuclid (slidingVar K (ηHat r) (y r))) - matCLM (B₀ * K) (η r - ηHat r)
  have hg_cont : ContinuousOn g_true (Ici t₀) := by
    have hs_cont : ContinuousOn (fun r ↦ slidingVar K (ηHat r) (y r)) (Ici t₀) :=
      (hy_cont.sub (((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp_continuousOn
        ((matCLM K).continuous.comp_continuousOn hηHat_cont)))).congr fun r _ ↦
          slidingVar_apply K (ηHat r) (y r)
    exact ((matCLM B₀).continuous.comp_continuousOn
      (ofScToEuclid.continuous.comp_continuousOn hs_cont)).sub
      ((matCLM (B₀ * K)).continuous.comp_continuousOn (hη_cont.sub hηHat_cont))
  have hy_decomp : ∀ r, y r = slidingVar K (ηHat r) (y r) +
      ((matCLM K (η r)) 0 - (matCLM K (η r - ηHat r)) 0) := fun r ↦ by
    have hsub : ηHat r = η r - (η r - ηHat r) := (sub_sub_cancel _ _).symm
    have hK : (matCLM K (ηHat r)) 0 = (matCLM K (η r)) 0 - (matCLM K (η r - ηHat r)) 0 := by
      conv_lhs => rw [hsub, map_sub, PiLp.sub_apply]
    rw [slidingVar_apply, hK]
    ring
  rw [ODE.isLinearCaratheodorySolFrom_iff]
  refine ⟨hη_cont.mono (Ici_subset_Ici.mpr ht₀t₂), fun T' hT' ↦ ?_⟩
  have hg_int : IntervalIntegrable g_true volume t₂ T' :=
    (hg_cont.mono (Icc_subset_Ici_self.trans
      (Ici_subset_Ici.mpr ht₀t₂))).intervalIntegrable_of_Icc hT'.le
  refine ⟨hg_int, fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr.1 with rfl | hlt_tr
  · simp
  · have ht₀r : t₀ < r := ht₀t₂.trans_lt hlt_tr
    obtain ⟨v, hv_int, hrep, hae⟩ := hinc.2 r ht₀r
    have hv_η := intervalIntegrable_clm_proj (projEta m) hv_int
    have hrep_η : ∀ u ∈ Icc t₀ r, η u = η t₀ + ∫ q in t₀..u, projEta m (v q) := fun u hu ↦ by
      have hsub : uIcc t₀ u ⊆ uIcc t₀ r :=
        uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le ht₀r.le])
      have h1 := congrArg (projEta m) (hrep u hu)
      change η u = projEta m (γ t₀ + ∫ q in t₀..u, v q) at h1
      rwa [map_add, ← (projEta m).intervalIntegral_comp_comm (hv_int.mono_set hsub)] at h1
    have hsub1 : uIcc t₀ t₂ ⊆ uIcc t₀ r :=
      uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le ht₀t₂ hlt_tr.le)
    have hsub2 : uIcc t₂ r ⊆ uIcc t₀ r :=
      uIcc_subset_uIcc (mem_uIcc_of_le ht₀t₂ hlt_tr.le) right_mem_uIcc
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hv_η.mono_set hsub1) (hv_η.mono_set hsub2)
    have hdiff : η r = η t₂ + ∫ q in t₂..r, projEta m (v q) := by
      rw [hrep_η r ⟨ht₀r.le, le_rfl⟩, hrep_η t₂ ⟨ht₀t₂, hlt_tr.le⟩, ← hadj, add_assoc]
    have hae_eq : ∀ᵐ q ∂volume, q ∈ uIoc t₂ r →
        projEta m (v q) = matCLM (A₀ + B₀ * K) (η q) + g_true q := by
      have hsub_icc : Icc t₂ r ⊆ Icc t₀ r := Icc_subset_Icc_left ht₀t₂
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
        (ae_restrict_of_ae_restrict_of_subset hsub_icc hae)] with q hq hqmem
      have hmem_t₂r : q ∈ Icc t₂ r := Ioc_subset_Icc_self (uIoc_of_le hlt_tr.le ▸ hqmem)
      rcases hq hmem_t₂r with ⟨u, _, hveq⟩
      have hv1 : projEta m (v q) = matCLM A₀ (η q) + matCLM B₀ (scalarToEuclid (y q)) :=
        congrArg (fun p : OFJoint m ↦ p.1.1) hveq
      rw [hv1]
      conv_lhs => rw [hy_decomp q]
      dsimp only [g_true]
      rw [scalarToEuclid_add, scalarToEuclid_sub, map_add, map_sub,
        ← euclidScalar_def, scalarToEuclid_euclidScalar, ← euclidScalar_def,
        scalarToEuclid_euclidScalar, ← matCLM_mul_apply, ← matCLM_mul_apply, matCLM_add,
        add_apply]
      abel
    rw [hdiff, intervalIntegral.integral_congr_ae hae_eq]

/-- Post-reaching Hurwitz ISS norm bounds on `‖η s‖` and `|y s|` over `[t₂, T]` once the
sliding manifold `slidingVar K (ηHat s) (y s) = 0` is maintained on `[t₂, T]` under Hurwitz
semigroup decay `‖exp(r (A₀ + B₀ K))‖ ≤ K_K exp(-α_K r)`. -/
theorem outputFeedback_post_reaching_bound_on_subinterval {m : ℕ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ} {B₀ : Matrix (Fin m) (Fin 1) ℝ}
    {Abar₁ ΔA₁ : Matrix (Fin 1) (Fin m) ℝ} {Bbar₁ ΔB₁ k_p : ℝ}
    {L : Matrix (Fin m) (Fin 1) ℝ} {K : Matrix (Fin 1) (Fin m) ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ → ℝ → ℝ} {d : ℝ → ℝ} {ε t₀ t₂ T K_K α_K E_b : ℝ}
    {yHat y : ℝ → ℝ} {η Z ηHat : ℝ → EuclideanSpace ℝ (Fin m)}
    (hK_K : 0 < K_K) (hα_K : 0 < α_K)
    (hdecay : ∀ r : ℝ, 0 ≤ r →
      ‖NormedSpace.exp (r • matCLM (A₀ + B₀ * K))‖ ≤ K_K * Real.exp (-α_K * r))
    (ht₀t₂ : t₀ ≤ t₂) (hEb : 0 ≤ E_b)
    (hE_le : ∀ s ≥ t₂, ‖η s - ηHat s‖ ≤ E_b)
    (hreach : ∀ s ∈ Icc t₂ T, slidingVar K (ηHat s) (y s) = 0)
    (hsol : IsOutputFeedbackFilippovSol A₀ B₀ Abar₁ Bbar₁ k_p L K ΔA₁ ΔB₁ ρ d ε t₀
      yHat y η Z ηHat) :
    ∀ s ∈ Icc t₂ T,
      ‖η s‖ ≤ K_K * ‖η t₂‖ + (K_K / α_K) * (‖B₀ * K‖ * E_b) ∧
      |y s| ≤ ‖K‖ * (K_K * ‖η t₂‖ + (K_K / α_K) * (‖B₀ * K‖ * E_b) + E_b) := by
  have hlin := hsol.isLinearCaratheodorySolFrom_eta ht₀t₂
  intro s hs
  let g_true : ℝ → EuclideanSpace ℝ (Fin m) := fun r ↦
    matCLM B₀ (scalarToEuclid (slidingVar K (ηHat r) (y r))) - matCLM (B₀ * K) (η r - ηHat r)
  have hg_ae : ∀ᵐ q ∂volume.restrict (Icc t₂ s), ‖g_true q‖ ≤ ‖B₀ * K‖ * E_b := by
    refine ae_restrict_of_forall_mem measurableSet_Icc fun q hq ↦ ?_
    dsimp only [g_true]
    rw [hreach q ⟨hq.1, hq.2.trans hs.2⟩, scalarToEuclid_zero, map_zero, zero_sub, norm_neg]
    exact (norm_matCLM_le (B₀ * K) (η q - ηHat q)).trans
      (mul_le_mul_of_nonneg_left (hE_le q hq.1) (norm_nonneg _))
  have hiss_s := ODE.norm_le_iss_of_exp_decay hK_K.le hα_K hdecay hlin hs.1
    (mul_nonneg (norm_nonneg _) hEb) hg_ae
  have hexp_le1 : Real.exp (-α_K * (s - t₂)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα_K.le) (sub_nonneg.mpr hs.1))
  have hη_bound : ‖η s‖ ≤ K_K * ‖η t₂‖ + (K_K / α_K) * (‖B₀ * K‖ * E_b) := by
    have h1 : K_K * Real.exp (-α_K * (s - t₂)) * ‖η t₂‖ ≤ K_K * ‖η t₂‖ := by
      calc K_K * Real.exp (-α_K * (s - t₂)) * ‖η t₂‖
          ≤ K_K * 1 * ‖η t₂‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le1 hK_K.le) (norm_nonneg _)
        _ = K_K * ‖η t₂‖ := by rw [mul_one]
    exact hiss_s.trans (add_le_add_left h1 _)
  refine ⟨hη_bound, ?_⟩
  have hy_eq : y s = (matCLM K (η s)) 0 - (matCLM K (η s - ηHat s)) 0 := by
    have h0 := hreach s hs
    have hsub : ηHat s = η s - (η s - ηHat s) := (sub_sub_cancel _ _).symm
    have hK : (matCLM K (ηHat s)) 0 = (matCLM K (η s)) 0 - (matCLM K (η s - ηHat s)) 0 := by
      conv_lhs => rw [hsub, map_sub, PiLp.sub_apply]
    rw [slidingVar_apply, sub_eq_zero] at h0
    exact h0.trans hK
  rw [hy_eq]
  have hy_tri : |(matCLM K (η s)) 0 - (matCLM K (η s - ηHat s)) 0| ≤
      ‖K‖ * ‖η s‖ + ‖K‖ * ‖η s - ηHat s‖ :=
    (abs_sub _ _).trans (add_le_add (abs_rowMul_le K (η s)) (abs_rowMul_le K (η s - ηHat s)))
  calc |((matCLM K (η s)) 0 - (matCLM K (η s - ηHat s)) 0)|
      ≤ ‖K‖ * ‖η s‖ + ‖K‖ * ‖η s - ηHat s‖ := hy_tri
    _ = ‖K‖ * (‖η s‖ + ‖η s - ηHat s‖) := (mul_add _ _ _).symm
    _ ≤ ‖K‖ * (K_K * ‖η t₂‖ + (K_K / α_K) * (‖B₀ * K‖ * E_b) + E_b) :=
        mul_le_mul_of_nonneg_left (add_le_add hη_bound (hE_le s hs.1)) (norm_nonneg K)

end ClosedLoopReaching

end Papers.arxiv_2608_15468
