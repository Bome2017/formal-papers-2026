module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghav Bongole, Amirreza Zamani, Tobias J.
   Oechtering, Mikael Skoglund, "Lower bounds for Bayesian CVaR in interactive problems with
   local differential privacy", arXiv:2610.28153 (v1), https://arxiv.org/abs/2610.28153.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28153.GeneralizedFano
public import Papers.arxiv_2610_28153.AdaptiveKL
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys

/-!
# Bayesian CVaR Lower Bounds for Non-Private Gaussian Models

This module formalizes the non-private Bayesian Conditional Value-at-Risk (CVaR) lower bounds for
Gaussian mean estimation and `K`-armed Gaussian stochastic bandits under standard Lean axioms:

* Equal-variance univariate and product Gaussian Kullback–Leibler divergence formulas
  (`klDiv_gaussianReal_sq`, `klDiv_gaussianReal_neg_self`, `klDiv_gaussianReal_zero_left_sq`,
  `klDiv_pi_gaussianReal_neg_self`).
* Gaussian mean estimation (`transcriptObs`, `gaussianSampleKernel`, `gaussianSampleJointLaw`,
  `gaussianMeanEstimatorCVaR`): exact pushforward identification between passive ISDM transcripts
  and `Measure.pi` i.i.d. Gaussian product samples, fixed-prior Bayesian CVaR lower bounds over
  both interactive procedures and sample estimators, optimized two-point separation choice
  (`gaussianMeanOptSepSq`, `gaussianMeanOptSep`), sharp logarithmic tail-rate consequences, a
  boundary counterexample as `1 - α` approaches `1 / 8` from below, and finite positive non-vacuity
  bounds.
* `K`-armed Gaussian stochastic bandits: reference excess-loss lower bound under `uniformArmPrior`,
  adaptive reverse-KL chain-rule identity via expected arm pull counts (`armPullCount`) against the
  null reference environment, fixed-prior Bayesian CVaR pseudo-regret lower bounds, optimized gap
  selection (`gaussianBanditOptGapSq`, `gaussianBanditOptGap`), minimax-tail rate consequences, and
  a boundary counterexample near `1 - α = K / (8 * (K - 1))`.
-/

public section

namespace Papers.arxiv_2610_28153

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal

/-! ### 1. Equal-Variance Gaussian Kullback–Leibler Divergence Identities -/

/-- Equal-variance univariate Gaussian Kullback–Leibler divergence formula: for `0 < σ`,
`klDiv 𝒩(m₀, σ²) 𝒩(m₁, σ²) = ENNReal.ofReal ((m₀ - m₁) ^ 2 / (2 * σ ^ 2))`. -/
theorem klDiv_gaussianReal_sq (m₀ m₁ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    klDiv (gaussianReal m₀ ⟨σ ^ 2, sq_nonneg σ⟩) (gaussianReal m₁ ⟨σ ^ 2, sq_nonneg σ⟩) =
      ENNReal.ofReal ((m₀ - m₁) ^ 2 / (2 * σ ^ 2)) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := fun h ↦ pow_ne_zero 2 hσ.ne' (congrArg Subtype.val h)
  change klDiv (gaussianReal m₀ v) (gaussianReal m₁ v) = _
  rw [klDiv_gaussianReal_same_var m₀ m₁ hv]
  rfl

/-- Symmetric two-point Gaussian Kullback–Leibler divergence: for `0 < σ`,
`klDiv 𝒩(-Δ, σ²) 𝒩(Δ, σ²) = ENNReal.ofReal (2 * Δ ^ 2 / σ ^ 2)`. -/
theorem klDiv_gaussianReal_neg_self (Δ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    klDiv (gaussianReal (-Δ) ⟨σ ^ 2, sq_nonneg σ⟩) (gaussianReal Δ ⟨σ ^ 2, sq_nonneg σ⟩) =
      ENNReal.ofReal (2 * Δ ^ 2 / σ ^ 2) := by
  rw [klDiv_gaussianReal_sq (-Δ) Δ hσ]
  congr 1
  ring

/-- Zero-mean-versus-shifted Gaussian Kullback–Leibler divergence: for `0 < σ`,
`klDiv 𝒩(0, σ²) 𝒩(g, σ²) = ENNReal.ofReal (g ^ 2 / (2 * σ ^ 2))`. -/
theorem klDiv_gaussianReal_zero_left_sq (g : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    klDiv (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (gaussianReal g ⟨σ ^ 2, sq_nonneg σ⟩) =
      ENNReal.ofReal (g ^ 2 / (2 * σ ^ 2)) := by
  rw [klDiv_gaussianReal_sq 0 g hσ]
  congr 1
  ring

/-- `n`-fold i.i.d. product Gaussian Kullback–Leibler divergence between `𝒩(-Δ, σ²)^⊗n` and
`𝒩(Δ, σ²)^⊗n` for `0 < σ`. -/
theorem klDiv_pi_gaussianReal_neg_self (n : ℕ) (Δ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    klDiv (Measure.pi fun _ : Fin n ↦ gaussianReal (-Δ) ⟨σ ^ 2, sq_nonneg σ⟩)
        (Measure.pi fun _ : Fin n ↦ gaussianReal Δ ⟨σ ^ 2, sq_nonneg σ⟩) =
      ENNReal.ofReal (2 * (n : ℝ) * Δ ^ 2 / σ ^ 2) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change klDiv (Measure.pi fun _ : Fin n ↦ gaussianReal (-Δ) v)
      (Measure.pi fun _ : Fin n ↦ gaussianReal Δ v) = _
  rw [klDiv_pi_const, Fintype.card_fin, klDiv_gaussianReal_neg_self Δ hσ,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  congr 1
  ring

/-! ### 2. Gaussian Mean Estimation -/

/-- Observation-coordinate projection mapping an `n`-round transcript `Fin n → A × Y` to its
observation vector `Fin n → Y`. -/
def transcriptObs {A Y : Type*} {n : ℕ} (H : Transcript A Y n) : Fin n → Y :=
  fun i ↦ (H i).2

/-- Unapplied definitional equality for `transcriptObs`. -/
theorem transcriptObs_def {A Y : Type*} {n : ℕ} :
    transcriptObs (A := A) (Y := Y) (n := n) = fun H i ↦ (H i).2 := by rfl

@[simp, grind =]
theorem transcriptObs_apply {A Y : Type*} {n : ℕ} (H : Transcript A Y n) (i : Fin n) :
    transcriptObs H i = (H i).2 := by rfl

/-- Measurability of `transcriptObs` on product measurable spaces. -/
theorem measurable_transcriptObs {A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y] {n : ℕ} :
    Measurable (transcriptObs (A := A) (Y := Y) (n := n)) := by
  rw [transcriptObs_def]
  fun_prop

private lemma map_transcriptObs_transcriptKernelAux_gaussianMeanEnv (σ : ℝ) (n : ℕ)
    (alg : ISDMProcedure Unit ℝ n) (θ : ℝ) (k : ℕ) (hk : k ≤ n) :
    (transcriptKernelAux (gaussianMeanEnv σ n) alg k hk θ).map transcriptObs =
      Measure.pi (fun _ : Fin k ↦ gaussianReal θ ⟨σ ^ 2, sq_nonneg σ⟩) := by
  induction k with
  | zero =>
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    change (transcriptKernelAux (gaussianMeanEnv σ n) alg 0 hk θ).map transcriptObs =
      Measure.pi (fun _ : Fin 0 ↦ gaussianReal θ v)
    rw [transcriptKernelAux_zero_apply, Measure.map_dirac' measurable_transcriptObs]
    exact (Measure.pi_of_empty (fun _ : Fin 0 ↦ gaussianReal θ v) (transcriptObs Fin.elim0)).symm
  | succ k ih =>
    set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    let hk' : k ≤ n := Nat.le_of_succ_le hk
    let μk : Measure (History Unit ℝ k) := transcriptKernelAux (gaussianMeanEnv σ n) alg k hk' θ
    let ηk : Kernel (History Unit ℝ k) (Unit × ℝ) :=
      Kernel.sectR (stepKernel (gaussianMeanEnv σ n) alg ⟨k, hk⟩) θ
    let _ : @IsMarkovKernel (ℝ × History Unit ℝ k) (Unit × ℝ) _ _
        (stepKernel (gaussianMeanEnv σ n) alg ⟨k, hk⟩) :=
      isMarkovKernel_stepKernel (gaussianMeanEnv σ n) alg ⟨k, hk⟩
    let _ : @IsMarkovKernel (History Unit ℝ k) Unit _ _ (alg.policy ⟨k, hk⟩) :=
      alg.isMarkovKernel_policy ⟨k, hk⟩
    have hstep_snd : ∀ h : History Unit ℝ k, (ηk h).map Prod.snd = gaussianReal θ v := by
      intro h
      change ((stepKernel (gaussianMeanEnv σ n) alg ⟨k, hk⟩ (θ, h)).map Prod.snd) = _
      rw [stepKernel_apply]
      have hconst : ((gaussianMeanEnv σ n).obsKernel ⟨k, hk⟩).comap
          (fun a : Unit ↦ (θ, (h, a))) (by fun_prop) = Kernel.const Unit (gaussianReal θ v) := by
        ext a s hs
        rw [Kernel.comap_apply, gaussianMeanEnv_obsKernel_apply, Kernel.const_apply]
      rw [hconst, Measure.compProd_const]
      exact Measure.snd_prod
    let snocObs : (Fin k → ℝ) × ℝ ≃ᵐ (Fin (k + 1) → ℝ) :=
      MeasurableEquiv.prodComm.trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)).symm
    have hcomm : transcriptObs ∘ (historySnocEquiv Unit ℝ k) =
        snocObs ∘ Prod.map transcriptObs Prod.snd := by
      funext ⟨h, ay⟩
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [snocObs, transcriptObs_apply]; rfl
      · simp [snocObs, transcriptObs_apply]; rfl
    have hprod : (μk ⊗ₘ ηk).map (Prod.map transcriptObs Prod.snd) =
        (μk.map transcriptObs).prod (gaussianReal θ v) := by
      refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
      have hpre_prod :
          Prod.map (transcriptObs (A := Unit) (Y := ℝ) (n := k)) (Prod.snd (α := Unit)) ⁻¹'
            (s ×ˢ t) = (transcriptObs ⁻¹' s) ×ˢ (Prod.snd ⁻¹' t) := rfl
      rw [Measure.map_apply (measurable_transcriptObs.prodMap measurable_snd) (hs.prod ht),
        hpre_prod, Measure.compProd_apply ((hs.preimage measurable_transcriptObs).prod
          (ht.preimage measurable_snd))]
      have hslice : ∀ h : History Unit ℝ k,
          ηk h (Prod.mk h ⁻¹' ((transcriptObs ⁻¹' s) ×ˢ (Prod.snd ⁻¹' t))) =
            (transcriptObs ⁻¹' s).indicator (fun _ ↦ gaussianReal θ v t) h := by
        intro h
        by_cases hh : h ∈ transcriptObs ⁻¹' s
        · have hpre : Prod.mk h ⁻¹'
              ((transcriptObs (A := Unit) ⁻¹' s) ×ˢ (Prod.snd (α := Unit) ⁻¹' t)) =
              Prod.snd (α := Unit) ⁻¹' t := by
            ext ay; simp [hh]
          rw [hpre, Set.indicator_of_mem hh, ← Measure.map_apply measurable_snd ht, hstep_snd h]
        · have hpre : Prod.mk h ⁻¹'
              ((transcriptObs (A := Unit) ⁻¹' s) ×ˢ (Prod.snd (α := Unit) ⁻¹' t)) = ∅ := by
            ext ay; simp [hh]
          rw [hpre, measure_empty, Set.indicator_of_notMem hh]
      simp_rw [hslice]
      rw [lintegral_indicator (hs.preimage measurable_transcriptObs), setLIntegral_const,
        Measure.map_apply measurable_transcriptObs hs, mul_comm]
    rw [transcriptKernelAux_succ_apply,
      Measure.map_map measurable_transcriptObs (historySnocEquiv Unit ℝ k).measurable,
      hcomm, ← Measure.map_map snocObs.measurable (measurable_transcriptObs.prodMap measurable_snd),
      hprod, ih hk']
    have hmp_comm : MeasurePreserving MeasurableEquiv.prodComm
        ((Measure.pi fun _ : Fin k ↦ gaussianReal θ v).prod (gaussianReal θ v))
        ((gaussianReal θ v).prod (Measure.pi fun _ : Fin k ↦ gaussianReal θ v)) :=
      Measure.measurePreserving_swap
    have hmp_pi := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 1) ↦ gaussianReal θ v) (Fin.last k)).symm
    exact (hmp_pi.comp hmp_comm).map_eq

/-- Under any interactive procedure `alg` in the passive Gaussian mean-estimation environment
`gaussianMeanEnv σ n`, the observation vector `transcriptObs` has law `𝒩(θ, σ²)^⊗n`. -/
theorem map_transcriptObs_transcriptLaw_gaussianMeanEnv (σ : ℝ) (n : ℕ)
    (alg : ISDMProcedure Unit ℝ n) (θ : ℝ) :
    (transcriptLaw (gaussianMeanEnv σ n) alg θ).map transcriptObs =
      Measure.pi (fun _ : Fin n ↦ gaussianReal θ ⟨σ ^ 2, sq_nonneg σ⟩) := by
  rw [transcriptLaw_apply, transcriptKernel_def]
  exact map_transcriptObs_transcriptKernelAux_gaussianMeanEnv σ n alg θ n le_rfl

/-- Markov kernel `θ ↦ 𝒩(θ, σ²)^⊗n` mapping a mean parameter `θ : ℝ` to the `n`-sample i.i.d.
Gaussian product law on `Fin n → ℝ`. -/
noncomputable def gaussianSampleKernel (σ : ℝ) (n : ℕ) : Kernel ℝ (Fin n → ℝ) :=
  (transcriptKernel (gaussianMeanEnv σ n) (constISDMProcedure n ())).map transcriptObs

/-- Definitional equality for `gaussianSampleKernel`. -/
theorem gaussianSampleKernel_def (σ : ℝ) (n : ℕ) :
    gaussianSampleKernel σ n =
      (transcriptKernel (gaussianMeanEnv σ n) (constISDMProcedure n ())).map transcriptObs := by
  rfl

/-- `gaussianSampleKernel σ n` is a Markov kernel. -/
instance isMarkovKernel_gaussianSampleKernel (σ : ℝ) (n : ℕ) :
    IsMarkovKernel (gaussianSampleKernel σ n) := by
  rw [gaussianSampleKernel_def]
  exact Kernel.IsMarkovKernel.map _ measurable_transcriptObs

@[simp, grind =]
theorem gaussianSampleKernel_apply (σ : ℝ) (n : ℕ) (θ : ℝ) :
    gaussianSampleKernel σ n θ =
      Measure.pi (fun _ : Fin n ↦ gaussianReal θ ⟨σ ^ 2, sq_nonneg σ⟩) := by
  rw [gaussianSampleKernel_def, Kernel.map_apply _ measurable_transcriptObs, ← transcriptLaw_apply]
  exact map_transcriptObs_transcriptLaw_gaussianMeanEnv σ n (constISDMProcedure n ()) θ

/-- Joint Bayesian distribution `(twoPointPrior Δ) ⊗ₘ (gaussianSampleKernel σ n)` on
`ℝ × (Fin n → ℝ)` for `n`-sample Gaussian mean estimation under `twoPointPrior Δ`. -/
noncomputable def gaussianSampleJointLaw (Δ σ : ℝ) (n : ℕ) : Measure (ℝ × (Fin n → ℝ)) :=
  (twoPointPrior Δ) ⊗ₘ (gaussianSampleKernel σ n)

/-- Definitional equality for `gaussianSampleJointLaw`. -/
theorem gaussianSampleJointLaw_def (Δ σ : ℝ) (n : ℕ) :
    gaussianSampleJointLaw Δ σ n = (twoPointPrior Δ) ⊗ₘ (gaussianSampleKernel σ n) := by rfl

/-- `gaussianSampleJointLaw Δ σ n` is a probability measure. -/
instance isProbabilityMeasure_gaussianSampleJointLaw (Δ σ : ℝ) (n : ℕ) :
    IsProbabilityMeasure (gaussianSampleJointLaw Δ σ n) := by
  rw [gaussianSampleJointLaw_def]
  infer_instance

@[simp, grind =]
theorem gaussianSampleJointLaw_apply (Δ σ : ℝ) (n : ℕ) {s : Set (ℝ × (Fin n → ℝ))}
    (hs : MeasurableSet s) :
    gaussianSampleJointLaw Δ σ n s =
      ∫⁻ θ, Measure.pi (fun _ : Fin n ↦ gaussianReal θ ⟨σ ^ 2, sq_nonneg σ⟩)
        (Prod.mk θ ⁻¹' s) ∂(twoPointPrior Δ) := by
  rw [gaussianSampleJointLaw_def, Measure.compProd_apply hs]
  refine lintegral_congr fun θ ↦ ?_
  rw [gaussianSampleKernel_apply]

/-- Pushing forward `bayesianJointLaw (twoPointPrior Δ) (gaussianMeanEnv σ n) alg` along
`Prod.map id transcriptObs` yields `gaussianSampleJointLaw Δ σ n` for every procedure `alg`. -/
theorem map_bayesianJointLaw_gaussianMeanEnv (Δ σ : ℝ) (n : ℕ)
    (alg : ISDMProcedure Unit ℝ n) :
    (bayesianJointLaw (twoPointPrior Δ) (gaussianMeanEnv σ n) alg).map
        (Prod.map id transcriptObs) =
      gaussianSampleJointLaw Δ σ n := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_id.prodMap measurable_transcriptObs) hs,
    bayesianJointLaw_apply _ _ _ (hs.preimage (measurable_id.prodMap measurable_transcriptObs)),
    gaussianSampleJointLaw_apply Δ σ n hs]
  refine lintegral_congr fun θ ↦ ?_
  have hpre : Prod.mk θ ⁻¹' (Prod.map id (transcriptObs (A := Unit)) ⁻¹' s) =
      (transcriptObs (A := Unit)) ⁻¹' (Prod.mk θ ⁻¹' s) := rfl
  rw [hpre, ← Measure.map_apply measurable_transcriptObs (hs.preimage measurable_prodMk_left),
    map_transcriptObs_transcriptLaw_gaussianMeanEnv]

/-- Extended `EReal`-valued fixed-prior Bayesian CVaR of squared-error loss `(θ_hat X - θ) ^ 2`
for an `n`-sample estimator `θ_hat : (Fin n → ℝ) → ℝ` under `twoPointPrior Δ` and i.i.d.
`𝒩(θ, σ²)` observations. -/
noncomputable def gaussianMeanEstimatorCVaR (Δ σ α : ℝ) (n : ℕ)
    (θ_hat : (Fin n → ℝ) → ℝ) : EReal :=
  cvarEReal (gaussianSampleJointLaw Δ σ n) α (fun p ↦ (θ_hat p.2 - p.1) ^ 2)

/-- Unapplied definitional equality for `gaussianMeanEstimatorCVaR`. -/
theorem gaussianMeanEstimatorCVaR_def (Δ σ α : ℝ) (n : ℕ) :
    gaussianMeanEstimatorCVaR Δ σ α n =
      fun θ_hat ↦ cvarEReal (gaussianSampleJointLaw Δ σ n) α (fun p ↦ (θ_hat p.2 - p.1) ^ 2) := by
  rfl

@[simp, grind =]
theorem gaussianMeanEstimatorCVaR_apply (Δ σ α : ℝ) (n : ℕ)
    (θ_hat : (Fin n → ℝ) → ℝ) :
    gaussianMeanEstimatorCVaR Δ σ α n θ_hat =
      cvarEReal (gaussianSampleJointLaw Δ σ n) α (fun p ↦ (θ_hat p.2 - p.1) ^ 2) := by rfl

/-- For any measurable sample estimator `θ_hat : (Fin n → ℝ) → ℝ` and any passive procedure `alg`,
`gaussianMeanEstimatorCVaR` equals `bayesianCVaR` of the lifted transcript estimator
`H ↦ θ_hat (transcriptObs H)`. -/
theorem gaussianMeanEstimatorCVaR_eq_bayesianCVaR (Δ σ α : ℝ) (n : ℕ)
    (alg : ISDMProcedure Unit ℝ n) {θ_hat : (Fin n → ℝ) → ℝ} (hθ : Measurable θ_hat) :
    gaussianMeanEstimatorCVaR Δ σ α n θ_hat =
      bayesianCVaR (twoPointPrior Δ) (gaussianMeanEnv σ n) alg α
        (fun p ↦ (θ_hat (transcriptObs p.2) - p.1) ^ 2) := by
  rw [gaussianMeanEstimatorCVaR_apply, bayesianCVaR_apply,
    ← map_bayesianJointLaw_gaussianMeanEnv Δ σ n alg, cvarEReal_apply, cvarEReal_apply]
  congr 1
  funext s
  rw [cvarERealObj_apply, cvarERealObj_apply]
  congr 2
  have hmeas_g : Measurable fun p : ℝ × (Fin n → ℝ) ↦
      ENNReal.ofReal (max ((θ_hat p.2 - p.1) ^ 2 - s) 0) := by fun_prop
  rw [lintegral_map hmeas_g (measurable_id.prodMap measurable_transcriptObs)]
  rfl

/-- Reference excess-loss lower bound under `twoPointPrior Δ` (`0 < Δ`) for the clipped squared
loss `clippedSqLoss Δ`: for any probability measure `Q` on `H`, measurable estimator
`θ_hat : H → ℝ`, and threshold `s ∈ [0, Δ ^ 2]`,
`1 / 2 * (1 - s / Δ ^ 2) ≤ refExcessLoss (twoPointPrior Δ) Q (Δ ^ 2) ... s`. -/
theorem refExcessLoss_twoPointPrior_clippedSqLoss_ge {H : Type*} [MeasurableSpace H]
    (Q : Measure H) [IsProbabilityMeasure Q] {Δ : ℝ} (hΔ : 0 < Δ)
    {θ_hat : H → ℝ} (hθ : Measurable θ_hat) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (Δ ^ 2)) :
    1 / 2 * (1 - s / Δ ^ 2) ≤
      refExcessLoss (twoPointPrior Δ) Q (Δ ^ 2)
        (fun p : ℝ × H ↦ clippedSqLoss Δ p.1 (θ_hat p.2)) s := by
  have hΔ2 : 0 < Δ ^ 2 := sq_pos_of_pos hΔ
  let g : ℝ × H → ℝ := fun p ↦ max (clippedSqLoss Δ p.1 (θ_hat p.2) - s) 0
  have hg_meas : Measurable g :=
    ((measurable_clippedSqLoss Δ).comp
      (measurable_fst.prodMk (hθ.comp measurable_snd))).sub measurable_const |>.sup measurable_const
  have hg_bdd : ∀ p : ℝ × H, 0 ≤ g p ∧ g p ≤ Δ ^ 2 := fun p ↦
    ⟨le_max_right _ _, max_le (by linarith [clippedSqLoss_le_sq Δ p.1 (θ_hat p.2), hs.1]) hΔ2.le⟩
  have hg_int : Integrable g ((twoPointPrior Δ).prod Q) :=
    integrable_of_nonneg_of_le hg_meas.aemeasurable (Filter.Eventually.of_forall hg_bdd)
  rw [refExcessLoss_apply]
  change (Δ ^ 2)⁻¹ * ∫ p, g p ∂((twoPointPrior Δ).prod Q) ≥ _
  rw [integral_prod_symm _ hg_int]
  have hinner : ∀ h : H, (Δ ^ 2 - s) / 2 ≤ ∫ θ, g (θ, h) ∂(twoPointPrior Δ) := by
    intro h
    rw [integral_twoPointPrior]
    have hsep := sub_le_posPart_clippedSqLoss_add Δ (θ_hat h) s
    dsimp [g]
    linarith
  have hslice_int : Integrable (fun h ↦ ∫ θ, g (θ, h) ∂(twoPointPrior Δ)) Q :=
    hg_int.integral_prod_right
  have hint_ge : (Δ ^ 2 - s) / 2 ≤ ∫ h, (∫ θ, g (θ, h) ∂(twoPointPrior Δ)) ∂Q := by
    have hconst : ∫ _ : H, (Δ ^ 2 - s) / 2 ∂Q = (Δ ^ 2 - s) / 2 := by simp [probReal_univ]
    rw [← hconst]
    exact integral_mono (integrable_const _) hslice_int hinner
  have hmul := mul_le_mul_of_nonneg_left hint_ge (inv_nonneg.mpr hΔ2.le)
  have halg : (Δ ^ 2)⁻¹ * ((Δ ^ 2 - s) / 2) = 1 / 2 * (1 - s / Δ ^ 2) := by
    field_simp [hΔ2.ne']
  linarith

/-- Quarter-threshold reference excess-loss lower bound under `twoPointPrior Δ` (`0 < Δ`) on
`s ∈ [0, Δ ^ 2 / 2]`. -/
theorem quarter_le_refExcessLoss_twoPointPrior_clippedSqLoss {H : Type*} [MeasurableSpace H]
    (Q : Measure H) [IsProbabilityMeasure Q] {Δ : ℝ} (hΔ : 0 < Δ)
    {θ_hat : H → ℝ} (hθ : Measurable θ_hat) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (Δ ^ 2 / 2)) :
    (1 / 4 : ℝ) ≤
      refExcessLoss (twoPointPrior Δ) Q (Δ ^ 2)
        (fun p : ℝ × H ↦ clippedSqLoss Δ p.1 (θ_hat p.2)) s := by
  have hΔ2 : 0 < Δ ^ 2 := sq_pos_of_pos hΔ
  have hs' : s ∈ Set.Icc (0 : ℝ) (Δ ^ 2) := ⟨hs.1, by linarith [hs.2]⟩
  have hge := refExcessLoss_twoPointPrior_clippedSqLoss_ge Q hΔ hθ hs'
  have hdiv : s / Δ ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ hΔ2]
    linarith [hs.2]
  linarith

/-- Transcript Kullback–Leibler divergence between models `-Δ` and `Δ` in `gaussianMeanEnv σ n`
under any `n`-round interactive procedure `alg`. -/
theorem klDiv_transcriptLaw_gaussianMeanEnv_neg_self {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (Δ : ℝ)
    (alg : ISDMProcedure Unit ℝ n) :
    klDiv (transcriptLaw (gaussianMeanEnv σ n) alg (-Δ))
        (transcriptLaw (gaussianMeanEnv σ n) alg Δ) =
      ENNReal.ofReal (2 * (n : ℝ) * Δ ^ 2 / σ ^ 2) := by
  rw [klDiv_transcriptLaw_eq_sum]
  have hround : ∀ t : Fin n,
      ∫⁻ H, klDiv ((gaussianMeanEnv σ n).obsKernel t (-Δ, (historyPrefix t.isLt.le H, (H t).1)))
          ((gaussianMeanEnv σ n).obsKernel t (Δ, (historyPrefix t.isLt.le H, (H t).1)))
        ∂(transcriptLaw (gaussianMeanEnv σ n) alg (-Δ)) =
      ENNReal.ofReal (2 * Δ ^ 2 / σ ^ 2) := by
    intro t
    simp_rw [gaussianMeanEnv_obsKernel_apply, klDiv_gaussianReal_neg_self Δ hσ]
    rw [lintegral_const, measure_univ, mul_one]
  simp_rw [hround]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  congr 1
  ring

/-- Prior-averaged reverse-KL budget `(n : ℝ) * Δ ^ 2 / σ ^ 2` under `twoPointPrior Δ` against
reference transcript distribution `transcriptLaw (gaussianMeanEnv σ n) alg (-Δ)`. -/
theorem lintegral_klDiv_gaussianMeanEnv_twoPointPrior {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (Δ : ℝ)
    (alg : ISDMProcedure Unit ℝ n) :
    (∫⁻ θ, klDiv (transcriptLaw (gaussianMeanEnv σ n) alg (-Δ))
        (transcriptLaw (gaussianMeanEnv σ n) alg θ) ∂(twoPointPrior Δ)) =
      ENNReal.ofReal ((n : ℝ) * Δ ^ 2 / σ ^ 2) := by
  rw [lintegral_twoPointPrior, klDiv_self, mul_zero, zero_add,
    klDiv_transcriptLaw_gaussianMeanEnv_neg_self hσ n Δ alg]
  have hhalf : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
    norm_num
  rw [hhalf, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1
  ring

/-- Fixed-prior Bayesian CVaR lower bound for `n`-round Gaussian mean estimation over any
interactive procedure `alg` and measurable transcript estimator `θ_hat` (`0 < Δ`). -/
theorem gaussian_mean_isdm_cvar_fixed_of_pos {σ Δ α : ℝ} (n : ℕ) (hσ : 0 < σ) (hΔ : 0 < Δ)
    (hα : α ∈ Set.Ioo 0 1) (alg : ISDMProcedure Unit ℝ n)
    {θ_hat : Transcript Unit ℝ n → ℝ} (hθ : Measurable θ_hat) :
    ((Δ ^ 2 * min (1 / 2)
        (1 / (16 * (1 - α)) * Real.exp (-4 * (n : ℝ) * Δ ^ 2 / σ ^ 2)) : ℝ) : EReal) ≤
      bayesianCVaR (twoPointPrior Δ) (gaussianMeanEnv σ n) alg α
        (fun p ↦ (θ_hat p.2 - p.1) ^ 2) := by
  have hΔ2 : 0 < Δ ^ 2 := sq_pos_of_pos hΔ
  let ℓ : ℝ × Transcript Unit ℝ n → ℝ := fun p ↦ clippedSqLoss Δ p.1 (θ_hat p.2)
  let L : ℝ × Transcript Unit ℝ n → ℝ := fun p ↦ (θ_hat p.2 - p.1) ^ 2
  have hℓ_meas : Measurable ℓ :=
    (measurable_clippedSqLoss Δ).comp (measurable_fst.prodMk (hθ.comp measurable_snd))
  have hℓ_bdd : ∀ p, 0 ≤ ℓ p ∧ ℓ p ≤ Δ ^ 2 := fun p ↦
    ⟨clippedSqLoss_nonneg Δ p.1 (θ_hat p.2), clippedSqLoss_le_sq Δ p.1 (θ_hat p.2)⟩
  have hℓL : ∀ p, ℓ p ≤ L p := fun p ↦ by
    dsimp [ℓ, L]
    rw [← sqErrorLoss_apply]
    exact clippedSqLoss_le_sqErrorLoss Δ p.1 (θ_hat p.2)
  let Q := transcriptLaw (gaussianMeanEnv σ n) alg (-Δ)
  have href : ∀ s ∈ Set.Icc (0 : ℝ) (Δ ^ 2 / 2),
      (1 / 4 : ℝ) ≤ refExcessLoss (twoPointPrior Δ) Q (Δ ^ 2) ℓ s :=
    fun s hs ↦ quarter_le_refExcessLoss_twoPointPrior_clippedSqLoss Q hΔ hθ hs
  have hB_nn : 0 ≤ (n : ℝ) * Δ ^ 2 / σ ^ 2 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg n) hΔ2.le) (sq_nonneg σ)
  have hB_le : (∫⁻ θ, klDiv Q (transcriptLaw (gaussianMeanEnv σ n) alg θ) ∂(twoPointPrior Δ)) ≤
      ENNReal.ofReal ((n : ℝ) * Δ ^ 2 / σ ^ 2) :=
    (lintegral_klDiv_gaussianMeanEnv_twoPointPrior hσ n Δ alg).le
  have hmain := bayesian_cvar_reverse_kl_quarter_method (gaussianMeanEnv σ n) alg hα hΔ2
    hℓ_meas hℓ_bdd hℓL href hB_nn hB_le
  have hrew : Δ ^ 2 * min (1 / 2)
      (1 / (16 * (1 - α)) * Real.exp (-4 * (n : ℝ) * Δ ^ 2 / σ ^ 2)) =
      min (Δ ^ 2 / 2)
        (Δ ^ 2 / (16 * (1 - α)) * Real.exp (-4 * ((n : ℝ) * Δ ^ 2 / σ ^ 2))) := by
    rw [mul_min_of_nonneg _ _ hΔ2.le]
    congr 1
    · ring
    · have hexp : -4 * (n : ℝ) * Δ ^ 2 / σ ^ 2 = -4 * ((n : ℝ) * Δ ^ 2 / σ ^ 2) := by ring
      rw [hexp]
      ring
  rwa [hrew]

/-- Fixed-prior Bayesian CVaR lower bound for any measurable `n`-sample estimator
`θ_hat : (Fin n → ℝ) → ℝ` under `twoPointPrior Δ` (`Δ ∈ Set.Ioc 0 R`). -/
theorem gaussian_mean_estimator_cvar_fixed {R σ Δ α : ℝ} (n : ℕ) (hσ : 0 < σ)
    (hΔ : Δ ∈ Set.Ioc 0 R) (hα : α ∈ Set.Ioo 0 1)
    {θ_hat : (Fin n → ℝ) → ℝ} (hθ : Measurable θ_hat) :
    ((Δ ^ 2 * min (1 / 2)
        (1 / (16 * (1 - α)) * Real.exp (-4 * (n : ℝ) * Δ ^ 2 / σ ^ 2)) : ℝ) : EReal) ≤
      gaussianMeanEstimatorCVaR Δ σ α n θ_hat := by
  rw [gaussianMeanEstimatorCVaR_eq_bayesianCVaR Δ σ α n (constISDMProcedure n ()) hθ]
  exact gaussian_mean_isdm_cvar_fixed_of_pos n hσ hΔ.1 hα (constISDMProcedure n ())
    (hθ.comp measurable_transcriptObs)

/-- Real-valued Expected Shortfall counterpart of `gaussian_mean_estimator_cvar_fixed` when the
squared-error loss `(θ_hat X - θ) ^ 2` is Bochner integrable under `gaussianSampleJointLaw Δ σ n`.
-/
theorem gaussian_mean_estimator_expectedShortfall_fixed {R σ Δ α : ℝ} (n : ℕ) (hσ : 0 < σ)
    (hΔ : Δ ∈ Set.Ioc 0 R) (hα : α ∈ Set.Ioo 0 1)
    {θ_hat : (Fin n → ℝ) → ℝ} (hθ : Measurable θ_hat)
    (hint : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ (θ_hat p.2 - p.1) ^ 2)
      (gaussianSampleJointLaw Δ σ n)) :
    Δ ^ 2 * min (1 / 2) (1 / (16 * (1 - α)) * Real.exp (-4 * (n : ℝ) * Δ ^ 2 / σ ^ 2)) ≤
      rvExpectedShortfall (gaussianSampleJointLaw Δ σ n) α (fun p ↦ (θ_hat p.2 - p.1) ^ 2) := by
  have h := gaussian_mean_estimator_cvar_fixed n hσ hΔ hα hθ
  rwa [gaussianMeanEstimatorCVaR_apply, cvarEReal_eq_coe_rvExpectedShortfall hα hint,
    EReal.coe_le_coe_iff] at h

/-- Fixed-prior Bayesian CVaR infimum lower bound over all measurable `n`-sample estimators for
Gaussian mean estimation (`Δ ∈ Set.Ioc 0 R`, `α ∈ Set.Ioo 0 1`). -/
theorem gaussian_mean_cvar_fixed {R σ Δ α : ℝ} (n : ℕ) (hσ : 0 < σ)
    (hΔ : Δ ∈ Set.Ioc 0 R) (hα : α ∈ Set.Ioo 0 1) :
    ((Δ ^ 2 * min (1 / 2)
        (1 / (16 * (1 - α)) * Real.exp (-4 * (n : ℝ) * Δ ^ 2 / σ ^ 2)) : ℝ) : EReal) ≤
      ⨅ θ_hat : {f : (Fin n → ℝ) → ℝ // Measurable f},
        gaussianMeanEstimatorCVaR Δ σ α n θ_hat.1 :=
  le_iInf fun θ_hat ↦ gaussian_mean_estimator_cvar_fixed n hσ hΔ hα θ_hat.2

/-- Fixed-prior Bayesian CVaR infimum lower bound over all `n`-round interactive procedures and
measurable transcript estimators for Gaussian mean estimation (`Δ ∈ Set.Ioc 0 R`). -/
theorem gaussian_mean_isdm_cvar_fixed {R σ Δ α : ℝ} (n : ℕ) (hσ : 0 < σ)
    (hΔ : Δ ∈ Set.Ioc 0 R) (hα : α ∈ Set.Ioo 0 1) :
    ((Δ ^ 2 * min (1 / 2)
        (1 / (16 * (1 - α)) * Real.exp (-4 * (n : ℝ) * Δ ^ 2 / σ ^ 2)) : ℝ) : EReal) ≤
      ⨅ p : ISDMProcedure Unit ℝ n × {f : Transcript Unit ℝ n → ℝ // Measurable f},
        bayesianCVaR (twoPointPrior Δ) (gaussianMeanEnv σ n) p.1 α
          (fun q ↦ (p.2.1 q.2 - q.1) ^ 2) :=
  le_iInf fun p ↦ gaussian_mean_isdm_cvar_fixed_of_pos n hσ hΔ.1 hα p.1 p.2.2

/-- Squared separation choice `min (R ^ 2) (σ ^ 2 / (4 * n) * log (1 / (8 * (1 - α))))` for
Gaussian mean estimation. -/
noncomputable def gaussianMeanOptSepSq (R σ : ℝ) (n : ℕ) (α : ℝ) : ℝ :=
  min (R ^ 2) (σ ^ 2 / (4 * (n : ℝ)) * Real.log (1 / (8 * (1 - α))))

/-- Unapplied definitional equality for `gaussianMeanOptSepSq`. -/
theorem gaussianMeanOptSepSq_def (R σ : ℝ) (n : ℕ) :
    gaussianMeanOptSepSq R σ n =
      fun α ↦ min (R ^ 2) (σ ^ 2 / (4 * (n : ℝ)) * Real.log (1 / (8 * (1 - α)))) := by rfl

@[simp, grind =]
theorem gaussianMeanOptSepSq_apply (R σ : ℝ) (n : ℕ) (α : ℝ) :
    gaussianMeanOptSepSq R σ n α =
      min (R ^ 2) (σ ^ 2 / (4 * (n : ℝ)) * Real.log (1 / (8 * (1 - α)))) := by rfl

/-- Separation parameter `√(gaussianMeanOptSepSq R σ n α)` for Gaussian mean estimation. -/
noncomputable def gaussianMeanOptSep (R σ : ℝ) (n : ℕ) (α : ℝ) : ℝ :=
  √(gaussianMeanOptSepSq R σ n α)

/-- Unapplied definitional equality for `gaussianMeanOptSep`. -/
theorem gaussianMeanOptSep_def (R σ : ℝ) (n : ℕ) :
    gaussianMeanOptSep R σ n = fun α ↦ √(gaussianMeanOptSepSq R σ n α) := by rfl

@[simp, grind =]
theorem gaussianMeanOptSep_apply (R σ : ℝ) (n : ℕ) (α : ℝ) :
    gaussianMeanOptSep R σ n α = √(gaussianMeanOptSepSq R σ n α) := by rfl

/-- When `0 < R`, `0 < σ`, `0 < n`, `α ∈ (0, 1)`, and `1 - α < 1 / 8`, the separation choice
`gaussianMeanOptSep R σ n α` belongs to `Set.Ioc 0 R` and its square equals `gaussianMeanOptSepSq`.
-/
theorem gaussianMeanOptSep_mem_Ioc {R σ α : ℝ} {n : ℕ} (hR : 0 < R) (hσ : 0 < σ) (hn : 0 < n)
    (hα : α ∈ Set.Ioo 0 1) (hδ : 1 - α < 1 / 8) :
    gaussianMeanOptSep R σ n α ∈ Set.Ioc 0 R ∧
      (gaussianMeanOptSep R σ n α) ^ 2 = gaussianMeanOptSepSq R σ n α := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hgt1 : 1 < 1 / (8 * (1 - α)) := (one_lt_div (by positivity)).mpr (by linarith)
  have hlog_pos : 0 < Real.log (1 / (8 * (1 - α))) := Real.log_pos hgt1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < gaussianMeanOptSepSq R σ n α := by
    rw [gaussianMeanOptSepSq_apply]; exact lt_min (sq_pos_of_pos hR) (by positivity)
  have hsq_le : gaussianMeanOptSepSq R σ n α ≤ R ^ 2 := min_le_left _ _
  exact ⟨⟨by rw [gaussianMeanOptSep_apply]; exact Real.sqrt_pos.mpr hsq_pos,
    by rw [gaussianMeanOptSep_apply]
       exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq hR.le)⟩,
    by rw [gaussianMeanOptSep_apply]; exact Real.sq_sqrt hsq_pos.le⟩

private lemma exp_neg_ge_inv_of_le_log {u r : ℝ} (hr : 0 < r) (hle : u ≤ Real.log r) :
    r⁻¹ ≤ Real.exp (-u) := by
  rw [← Real.exp_log hr, ← Real.exp_neg]
  exact Real.exp_le_exp.mpr (neg_le_neg hle)

private lemma gaussian_mean_opt_sep_bound_aux {R σ α : ℝ} {n : ℕ} (hR : 0 < R) (hσ : 0 < σ)
    (hn : 0 < n) (hα : α ∈ Set.Ioo 0 1) (hδ : 1 - α < 1 / 8) :
    1 / 2 * min (R ^ 2) (σ ^ 2 / (4 * (n : ℝ)) * Real.log (1 / (8 * (1 - α)))) ≤
      (gaussianMeanOptSep R σ n α) ^ 2 * min (1 / 2)
        (1 / (16 * (1 - α)) *
          Real.exp (-4 * (n : ℝ) * (gaussianMeanOptSep R σ n α) ^ 2 / σ ^ 2)) := by
  obtain ⟨hmem, hsq⟩ := gaussianMeanOptSep_mem_Ioc hR hσ hn hα hδ
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hle_log : 4 * (n : ℝ) * (gaussianMeanOptSep R σ n α) ^ 2 / σ ^ 2 ≤
      Real.log (1 / (8 * (1 - α))) := by
    have h2 : (gaussianMeanOptSep R σ n α) ^ 2 ≤
        σ ^ 2 / (4 * (n : ℝ)) * Real.log (1 / (8 * (1 - α))) := by
      rw [hsq, gaussianMeanOptSepSq_apply]; exact min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ) / σ ^ 2)
    have hsimp : 4 * (n : ℝ) / σ ^ 2 * (σ ^ 2 / (4 * (n : ℝ)) * Real.log (1 / (8 * (1 - α)))) =
        Real.log (1 / (8 * (1 - α))) := by field_simp [hn_pos.ne', hσ2.ne']
    have hlhs : 4 * (n : ℝ) / σ ^ 2 * (gaussianMeanOptSep R σ n α) ^ 2 =
        4 * (n : ℝ) * (gaussianMeanOptSep R σ n α) ^ 2 / σ ^ 2 := by ring
    linarith
  have hexp_ge : 8 * (1 - α) ≤
      Real.exp (-4 * (n : ℝ) * (gaussianMeanOptSep R σ n α) ^ 2 / σ ^ 2) := by
    have h := exp_neg_ge_inv_of_le_log (by positivity : 0 < 1 / (8 * (1 - α))) hle_log
    rwa [one_div, inv_inv, show -(4 * (n : ℝ) * (gaussianMeanOptSep R σ n α) ^ 2 / σ ^ 2) =
      -4 * (n : ℝ) * (gaussianMeanOptSep R σ n α) ^ 2 / σ ^ 2 by ring] at h
  have hbranch : (1 / 2 : ℝ) ≤ 1 / (16 * (1 - α)) *
      Real.exp (-4 * (n : ℝ) * (gaussianMeanOptSep R σ n α) ^ 2 / σ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hexp_ge (by positivity : (0 : ℝ) ≤ 1 / (16 * (1 - α)))
    have h12 : 1 / (16 * (1 - α)) * (8 * (1 - α)) = (1 / 2 : ℝ) := by
      field_simp [h1α.ne']; norm_num
    linarith
  rw [min_eq_left hbranch, hsq, gaussianMeanOptSepSq_apply]
  linarith [sq_nonneg (gaussianMeanOptSep R σ n α), hmem.1]

/-- Optimized separation Bayesian CVaR lower bound over measurable `n`-sample estimators for
Gaussian mean estimation when `1 - α < 1 / 8`. -/
theorem gaussian_mean_cvar_optimized {R σ α : ℝ} {n : ℕ} (hR : 0 < R) (hσ : 0 < σ) (hn : 0 < n)
    (hα : α ∈ Set.Ioo 0 1) (hδ : 1 - α < 1 / 8) :
    ((1 / 2 * min (R ^ 2) (σ ^ 2 / (4 * (n : ℝ)) * Real.log (1 / (8 * (1 - α)))) : ℝ) : EReal) ≤
      ⨅ θ_hat : {f : (Fin n → ℝ) → ℝ // Measurable f},
        gaussianMeanEstimatorCVaR (gaussianMeanOptSep R σ n α) σ α n θ_hat.1 :=
  (EReal.coe_le_coe_iff.mpr (gaussian_mean_opt_sep_bound_aux hR hσ hn hα hδ)).trans
    (gaussian_mean_cvar_fixed n hσ (gaussianMeanOptSep_mem_Ioc hR hσ hn hα hδ).1 hα)

/-- Optimized separation Bayesian CVaR lower bound over interactive procedures and measurable
transcript estimators for Gaussian mean estimation when `1 - α < 1 / 8`. -/
theorem gaussian_mean_isdm_cvar_optimized {R σ α : ℝ} {n : ℕ} (hR : 0 < R) (hσ : 0 < σ)
    (hn : 0 < n) (hα : α ∈ Set.Ioo 0 1) (hδ : 1 - α < 1 / 8) :
    ((1 / 2 * min (R ^ 2) (σ ^ 2 / (4 * (n : ℝ)) * Real.log (1 / (8 * (1 - α)))) : ℝ) : EReal) ≤
      ⨅ p : ISDMProcedure Unit ℝ n × {f : Transcript Unit ℝ n → ℝ // Measurable f},
        bayesianCVaR (twoPointPrior (gaussianMeanOptSep R σ n α)) (gaussianMeanEnv σ n) p.1 α
          (fun q ↦ (p.2.1 q.2 - q.1) ^ 2) :=
  (EReal.coe_le_coe_iff.mpr (gaussian_mean_opt_sep_bound_aux hR hσ hn hα hδ)).trans
    (gaussian_mean_isdm_cvar_fixed n hσ (gaussianMeanOptSep_mem_Ioc hR hσ hn hα hδ).1 hα)

/-- Hard-prior supremum form (`sup_{0 < Δ ≤ R} inf_{θ_hat}`) of the optimized Gaussian mean
estimation Bayesian CVaR lower bound when `1 - α < 1 / 8`. -/
theorem gaussian_mean_cvar_sup_prior_optimized {R σ α : ℝ} {n : ℕ} (hR : 0 < R) (hσ : 0 < σ)
    (hn : 0 < n) (hα : α ∈ Set.Ioo 0 1) (hδ : 1 - α < 1 / 8) :
    ((1 / 2 * min (R ^ 2) (σ ^ 2 / (4 * (n : ℝ)) * Real.log (1 / (8 * (1 - α)))) : ℝ) : EReal) ≤
      ⨆ Δ ∈ Set.Ioc 0 R,
        ⨅ θ_hat : {f : (Fin n → ℝ) → ℝ // Measurable f},
          gaussianMeanEstimatorCVaR Δ σ α n θ_hat.1 :=
  (gaussian_mean_cvar_optimized hR hσ hn hα hδ).trans
    (le_biSup (fun Δ ↦ ⨅ θ_hat : {f : (Fin n → ℝ) → ℝ // Measurable f},
      gaussianMeanEstimatorCVaR Δ σ α n θ_hat.1)
      (gaussianMeanOptSep_mem_Ioc hR hσ hn hα hδ).1)

/-- Sharp universal-constant rate for the explicit separation `gaussianMeanOptSep R σ n α` on the
sub-range `1 - α ≤ 1 / 64`:
`1 / 16 * min (R ^ 2) (σ ^ 2 / n * log (1 / (1 - α))) ≤ inf_{θ_hat} CVaR`. -/
theorem gaussian_mean_cvar_rate_of_le_inv_64 {R σ α : ℝ} {n : ℕ} (hR : 0 < R) (hσ : 0 < σ)
    (hn : 0 < n) (hα : α ∈ Set.Ioo 0 1) (hδ : 1 - α ≤ 1 / 64) :
    ((1 / 16 * min (R ^ 2) (σ ^ 2 / (n : ℝ) * Real.log (1 / (1 - α))) : ℝ) : EReal) ≤
      ⨅ θ_hat : {f : (Fin n → ℝ) → ℝ // Measurable f},
        gaussianMeanEstimatorCVaR (gaussianMeanOptSep R σ n α) σ α n θ_hat.1 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  refine (EReal.coe_le_coe_iff.mpr ?_).trans
    (gaussian_mean_cvar_optimized hR hσ hn hα (by linarith))
  have hsq_le : 1 / (1 - α) ≤ (1 / (8 * (1 - α))) ^ 2 := by
    rw [div_pow, one_pow, div_le_div_iff₀ h1α (sq_pos_of_pos (by positivity))]; nlinarith
  have hlog : Real.log (1 / (1 - α)) ≤ 2 * Real.log (1 / (8 * (1 - α))) := by
    have hle := Real.log_le_log (div_pos one_pos h1α) hsq_le
    rwa [Real.log_pow, Nat.cast_ofNat] at hle
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2 : 1 / 16 * (σ ^ 2 / (n : ℝ) * Real.log (1 / (1 - α))) ≤
      1 / 2 * (σ ^ 2 / (4 * (n : ℝ)) * Real.log (1 / (8 * (1 - α)))) := by
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ σ ^ 2 / (16 * (n : ℝ)))
    have hl : σ ^ 2 / (16 * (n : ℝ)) * Real.log (1 / (1 - α)) =
        1 / 16 * (σ ^ 2 / (n : ℝ) * Real.log (1 / (1 - α))) := by ring
    have hr : σ ^ 2 / (16 * (n : ℝ)) * (2 * Real.log (1 / (8 * (1 - α)))) =
        1 / 2 * (σ ^ 2 / (4 * (n : ℝ)) * Real.log (1 / (8 * (1 - α)))) := by ring
    linarith
  rw [mul_min_of_nonneg _ _ (by norm_num), mul_min_of_nonneg _ _ (by norm_num)]
  exact min_le_min (by nlinarith [sq_nonneg R]) h2

/-- Unconditional hard-prior existence rate on the entire tail-level interval `α ∈ (0, 1)`:
choosing `Δ_tilde = √(min (R ^ 2) (σ ^ 2 / (4 * n) * log (1 / (1 - α)))) ∈ (0, R]` yields
`1 / 64 * min (R ^ 2) (σ ^ 2 / n * log (1 / (1 - α))) ≤ inf_{θ_hat} CVaR` for all `α ∈ (0, 1)`. -/
theorem gaussian_mean_cvar_exists_prior_rate {R σ α : ℝ} {n : ℕ} (hR : 0 < R) (hσ : 0 < σ)
    (hn : 0 < n) (hα : α ∈ Set.Ioo 0 1) :
    ∃ Δ ∈ Set.Ioc 0 R,
      ((1 / 64 * min (R ^ 2) (σ ^ 2 / (n : ℝ) * Real.log (1 / (1 - α))) : ℝ) : EReal) ≤
        ⨅ θ_hat : {f : (Fin n → ℝ) → ℝ // Measurable f},
          gaussianMeanEstimatorCVaR Δ σ α n θ_hat.1 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hlog_pos : 0 < Real.log (1 / (1 - α)) :=
    Real.log_pos ((one_lt_div h1α).mpr (by linarith [hα.1]))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  let s_sq := min (R ^ 2) (σ ^ 2 / (4 * (n : ℝ)) * Real.log (1 / (1 - α)))
  have hs_pos : 0 < s_sq := lt_min (sq_pos_of_pos hR) (by positivity)
  let Δ := √s_sq
  have hΔ_mem : Δ ∈ Set.Ioc 0 R :=
    ⟨Real.sqrt_pos.mpr hs_pos, (Real.sqrt_le_sqrt (min_le_left _ _)).trans_eq (Real.sqrt_sq hR.le)⟩
  have hΔ_sq : Δ ^ 2 = s_sq := Real.sq_sqrt hs_pos.le
  refine ⟨Δ, hΔ_mem, (EReal.coe_le_coe_iff.mpr ?_).trans (gaussian_mean_cvar_fixed n hσ hΔ_mem hα)⟩
  have hle_log : 4 * (n : ℝ) * Δ ^ 2 / σ ^ 2 ≤ Real.log (1 / (1 - α)) := by
    have h2 : Δ ^ 2 ≤ σ ^ 2 / (4 * (n : ℝ)) * Real.log (1 / (1 - α)) := by
      rw [hΔ_sq]; exact min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ) / σ ^ 2)
    have hsimp : 4 * (n : ℝ) / σ ^ 2 * (σ ^ 2 / (4 * (n : ℝ)) * Real.log (1 / (1 - α))) =
        Real.log (1 / (1 - α)) := by field_simp [hn_pos.ne', hσ2.ne']
    have hlhs : 4 * (n : ℝ) / σ ^ 2 * Δ ^ 2 = 4 * (n : ℝ) * Δ ^ 2 / σ ^ 2 := by ring
    linarith
  have hexp_ge : 1 - α ≤ Real.exp (-4 * (n : ℝ) * Δ ^ 2 / σ ^ 2) := by
    have h := exp_neg_ge_inv_of_le_log (div_pos one_pos h1α) hle_log
    rwa [one_div, inv_inv, show -(4 * (n : ℝ) * Δ ^ 2 / σ ^ 2) =
      -4 * (n : ℝ) * Δ ^ 2 / σ ^ 2 by ring] at h
  have hbranch : (1 / 16 : ℝ) ≤
      1 / (16 * (1 - α)) * Real.exp (-4 * (n : ℝ) * Δ ^ 2 / σ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hexp_ge (by positivity : (0 : ℝ) ≤ 1 / (16 * (1 - α)))
    have h16 : 1 / (16 * (1 - α)) * (1 - α) = (1 / 16 : ℝ) := by field_simp [h1α.ne']
    linarith
  have hmin_ge : (1 / 16 : ℝ) ≤
      min (1 / 2) (1 / (16 * (1 - α)) * Real.exp (-4 * (n : ℝ) * Δ ^ 2 / σ ^ 2)) :=
    le_min (by norm_num) hbranch
  have hstep1 : 1 / 16 * s_sq ≤
      Δ ^ 2 * min (1 / 2) (1 / (16 * (1 - α)) * Real.exp (-4 * (n : ℝ) * Δ ^ 2 / σ ^ 2)) := by
    rw [← hΔ_sq]; nlinarith [hs_pos]
  have hstep2 : 1 / 64 * min (R ^ 2) (σ ^ 2 / (n : ℝ) * Real.log (1 / (1 - α))) ≤
      1 / 16 * s_sq := by
    dsimp [s_sq]
    rw [mul_min_of_nonneg _ _ (by norm_num), mul_min_of_nonneg _ _ (by norm_num)]
    refine min_le_min (by nlinarith [sq_nonneg R]) ?_
    exact le_of_eq (by ring)
  exact hstep2.trans hstep1

/-- Under `twoPointPrior Δ`, the constant zero estimator `fun _ ↦ 0` has Bayesian CVaR at most
`((Δ ^ 2 : ℝ) : EReal)`. -/
theorem gaussianMeanEstimatorCVaR_const_zero_le (Δ σ α : ℝ) (n : ℕ) :
    gaussianMeanEstimatorCVaR Δ σ α n (fun _ ↦ 0) ≤ ((Δ ^ 2 : ℝ) : EReal) := by
  rw [gaussianMeanEstimatorCVaR_apply, cvarEReal_apply]
  refine (iInf_le _ (Δ ^ 2)).trans ?_
  rw [cvarERealObj_apply]
  have hzero : ∫⁻ p, ENNReal.ofReal (max (((0 : ℝ) - p.1) ^ 2 - Δ ^ 2) 0)
      ∂(gaussianSampleJointLaw Δ σ n) = 0 := by
    have hmeas : Measurable fun p : ℝ × (Fin n → ℝ) ↦
        ENNReal.ofReal (max (((0 : ℝ) - p.1) ^ 2 - Δ ^ 2) 0) := by fun_prop
    rw [gaussianSampleJointLaw_def, Measure.lintegral_compProd hmeas, lintegral_twoPointPrior]
    simp
  rw [hzero, mul_zero, EReal.coe_ennreal_zero, add_zero]

/-- Boundary counterexample for the explicit separation `gaussianMeanOptSep` as `1 - α → (1 / 8)⁻`:
for `R = 1, σ = 1, n = 1` and **every** positive constant `c > 0`, there exists `α ∈ (0, 1)` with
`1 - α < 1 / 8` at which the optimal Bayesian CVaR under `gaussianMeanOptSep 1 1 1 α` is strictly
smaller than `c * min (1 ^ 2) (1 ^ 2 / 1 * log (1 / (1 - α)))`. -/
theorem gaussianMeanOptSep_not_uniform_rate_on_lt_one_eighth {c : ℝ} (hc : 0 < c) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1, 1 - α < 1 / 8 ∧
      (⨅ θ_hat : {f : (Fin 1 → ℝ) → ℝ // Measurable f},
        gaussianMeanEstimatorCVaR (gaussianMeanOptSep 1 1 1 α) 1 α 1 θ_hat.1) <
        ((c * min ((1 : ℝ) ^ 2)
          ((1 : ℝ) ^ 2 / (1 : ℝ) * Real.log (1 / (1 - α))) : ℝ) : EReal) := by
  have hlog8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  let m := min ((1 : ℝ) ^ 2) ((1 : ℝ) ^ 2 / (1 : ℝ) * Real.log 8)
  have hm : 0 < m := lt_min (by norm_num) (by positivity)
  let u := min (1 : ℝ) (2 * c * m)
  have hu : 0 < u := lt_min one_pos (by positivity)
  let δ := (1 / 8 : ℝ) * Real.exp (-u)
  have hexp_pos : 0 < Real.exp (-u) := Real.exp_pos _
  have hexp_lt1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt8 : δ < 1 / 8 := by dsimp [δ]; nlinarith
  let α := 1 - δ
  have h1α : 1 - α = δ := by ring
  have hα_mem : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩
  refine ⟨α, hα_mem, by linarith, ?_⟩
  have hupper : (⨅ θ_hat : {f : (Fin 1 → ℝ) → ℝ // Measurable f},
      gaussianMeanEstimatorCVaR (gaussianMeanOptSep 1 1 1 α) 1 α 1 θ_hat.1) ≤
      (((gaussianMeanOptSep 1 1 1 α) ^ 2 : ℝ) : EReal) :=
    (iInf_le _ ⟨fun _ ↦ 0, measurable_const⟩).trans
      (gaussianMeanEstimatorCVaR_const_zero_le _ 1 α 1)
  refine hupper.trans_lt (EReal.coe_lt_coe_iff.mpr ?_)
  have hsq := (gaussianMeanOptSep_mem_Ioc one_pos one_pos Nat.one_pos hα_mem (by linarith)).2
  have h8δ_inv : 1 / (8 * (1 - α)) = Real.exp u := by
    rw [h1α]; dsimp [δ]; rw [Real.exp_neg]; field_simp [hexp_pos.ne']
  have hsep_le : (gaussianMeanOptSep 1 1 1 α) ^ 2 ≤ u / 4 := by
    rw [hsq, gaussianMeanOptSepSq_apply, h8δ_inv, Real.log_exp]
    have hrew : (1 : ℝ) ^ 2 / (4 * ((1 : ℕ) : ℝ)) * u = u / 4 := by push_cast; ring
    rw [hrew]; exact min_le_right _ _
  have hlt_cm : (gaussianMeanOptSep 1 1 1 α) ^ 2 < c * m := by
    linarith [min_le_right 1 (2 * c * m), mul_pos hc hm]
  have hm_le : m ≤ min ((1 : ℝ) ^ 2) ((1 : ℝ) ^ 2 / (1 : ℝ) * Real.log (1 / (1 - α))) := by
    refine min_le_min le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact Real.log_le_log (by norm_num) ((le_div_iff₀ (by linarith)).mpr (by linarith))
  exact hlt_cm.trans_le (mul_le_mul_of_nonneg_left hm_le hc.le)

/-- Concrete non-vacuity and finiteness check for Gaussian mean estimation (`R = 1, σ = 1, n = 1,
α = 99 / 100`): the optimal sample-estimator Bayesian CVaR under `gaussianMeanOptSep` is strictly
positive and bounded above by `1` (hence finite). -/
theorem gaussian_mean_cvar_nonvacuous_unit :
    let α : ℝ := 99 / 100
    let Δ : ℝ := gaussianMeanOptSep 1 1 1 α
    (0 : EReal) <
      (⨅ θ_hat : {f : (Fin 1 → ℝ) → ℝ // Measurable f},
        gaussianMeanEstimatorCVaR Δ 1 α 1 θ_hat.1) ∧
    (⨅ θ_hat : {f : (Fin 1 → ℝ) → ℝ // Measurable f},
      gaussianMeanEstimatorCVaR Δ 1 α 1 θ_hat.1) ≤ (1 : EReal) := by
  intro α Δ
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := by dsimp [α]; constructor <;> norm_num
  have hδ : 1 - α < 1 / 8 := by dsimp [α]; norm_num
  obtain ⟨hΔ_mem, _⟩ := gaussianMeanOptSep_mem_Ioc one_pos one_pos Nat.one_pos hα hδ
  refine ⟨?_, ?_⟩
  · have hopt := gaussian_mean_cvar_optimized one_pos one_pos Nat.one_pos hα hδ
    have hlog : 0 < Real.log (1 / (8 * (1 - α))) := Real.log_pos (by dsimp [α]; norm_num)
    have hpos : (0 : ℝ) < 1 / 2 * min ((1 : ℝ) ^ 2)
        ((1 : ℝ) ^ 2 / (4 * ((1 : ℕ) : ℝ)) * Real.log (1 / (8 * (1 - α)))) :=
      mul_pos (by norm_num) (lt_min (by norm_num) (by positivity))
    exact (EReal.coe_pos.mpr hpos).trans_le hopt
  · refine (iInf_le _ ⟨fun _ ↦ 0, measurable_const⟩).trans
      ((gaussianMeanEstimatorCVaR_const_zero_le Δ 1 α 1).trans ?_)
    rw [← EReal.coe_one, EReal.coe_le_coe_iff]
    nlinarith [hΔ_mem.1, hΔ_mem.2]

/-! ### 3. `K`-Armed Gaussian Stochastic Bandits -/

/-- Reference excess-loss lower bound under `uniformArmPrior K` (`0 < K`) for `pseudoRegret g`
(`0 < T`, `0 < g`): for any probability measure `Q` on `Transcript (Fin K) ℝ T` and threshold
`s ∈ [0, T * g]`,
`max (((K : ℝ) - 1) / K - s / (T * g)) 0 ≤ refExcessLoss (uniformArmPrior K) Q (T * g) ... s`. -/
theorem refExcessLoss_uniformArmPrior_pseudoRegret_ge {K T : ℕ} {g s : ℝ}
    (hK : 0 < K) (hT : 0 < T) (hg : 0 < g)
    (Q : Measure (Transcript (Fin K) ℝ T)) [IsProbabilityMeasure Q]
    (hs : s ∈ Set.Icc (0 : ℝ) ((T : ℝ) * g)) :
    max (((K : ℝ) - 1) / (K : ℝ) - s / ((T : ℝ) * g)) 0 ≤
      refExcessLoss (uniformArmPrior K) Q ((T : ℝ) * g) (pseudoRegret g) s := by
  let _ : NeZero K := ⟨hK.ne'⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hTg : 0 < (T : ℝ) * g := mul_pos hT_pos hg
  let u : Fin K × Transcript (Fin K) ℝ T → ℝ := fun p ↦ max (pseudoRegret g p - s) 0
  have hu_meas : Measurable u :=
    ((measurable_pseudoRegret g).sub measurable_const).sup measurable_const
  have hu_bdd : ∀ p, 0 ≤ u p ∧ u p ≤ (T : ℝ) * g := fun p ↦
    ⟨le_max_right _ _, max_le (by linarith [(pseudoRegret_bounds hg.le p).2, hs.1]) hTg.le⟩
  have hu_int : Integrable u ((uniformArmPrior K).prod Q) :=
    integrable_of_nonneg_of_le hu_meas.aemeasurable (Filter.Eventually.of_forall hu_bdd)
  rw [refExcessLoss_apply]
  change ((T : ℝ) * g)⁻¹ * ∫ p, u p ∂((uniformArmPrior K).prod Q) ≥ _
  rw [integral_prod_symm _ hu_int]
  have hinner : ∀ H : Transcript (Fin K) ℝ T,
      max (((K : ℝ) - 1) / (K : ℝ) * g * (T : ℝ) - s) 0 ≤
        ∫ j, u (j, H) ∂(uniformArmPrior K) := by
    intro H
    rw [integral_uniformArmPrior]
    refine max_le ?_ (mul_nonneg (inv_nonneg.mpr hK_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _))
    have hsum_le : ∑ j : Fin K, (pseudoRegret g (j, H) - s) ≤ ∑ j : Fin K, u (j, H) :=
      Finset.sum_le_sum fun j _ ↦ le_max_left _ _
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hK_pos.le)
    have hlhs : (K : ℝ)⁻¹ * ∑ j : Fin K, (pseudoRegret g (j, H) - s) =
        ((K : ℝ) - 1) / (K : ℝ) * g * (T : ℝ) - s := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, avg_pseudoRegret_eq hK g H, inv_mul_cancel_left₀ hK_pos.ne']
    linarith
  have hint_ge : max (((K : ℝ) - 1) / (K : ℝ) * g * (T : ℝ) - s) 0 ≤
      ∫ H, (∫ j, u (j, H) ∂(uniformArmPrior K)) ∂Q := by
    have hconst : ∫ _ : Transcript (Fin K) ℝ T,
        max (((K : ℝ) - 1) / (K : ℝ) * g * (T : ℝ) - s) 0 ∂Q =
        max (((K : ℝ) - 1) / (K : ℝ) * g * (T : ℝ) - s) 0 := by simp [probReal_univ]
    rw [← hconst]
    exact integral_mono (integrable_const _) hu_int.integral_prod_right hinner
  have hmul := mul_le_mul_of_nonneg_left hint_ge (inv_nonneg.mpr hTg.le)
  refine max_le ?_ (mul_nonneg (inv_nonneg.mpr hTg.le)
    (integral_nonneg fun H ↦ (le_max_right _ _).trans (hinner H)))
  have hlin : ((T : ℝ) * g)⁻¹ * (((K : ℝ) - 1) / (K : ℝ) * g * (T : ℝ) - s) =
      ((K : ℝ) - 1) / (K : ℝ) - s / ((T : ℝ) * g) := by field_simp [hTg.ne', hK_pos.ne']
  have hmul1 := mul_le_mul_of_nonneg_left
    (le_max_left (((K : ℝ) - 1) / (K : ℝ) * g * (T : ℝ) - s) 0) (inv_nonneg.mpr hTg.le)
  linarith

/-- Quarter-threshold reference excess-loss lower bound under `uniformArmPrior K` (`2 ≤ K`,
`0 < T`, `0 < g`) on `s ∈ [0, (K - 1) / (2 * K) * T * g]`. -/
theorem quarter_le_refExcessLoss_uniformArmPrior_pseudoRegret {K T : ℕ} {g s : ℝ}
    (hK : 2 ≤ K) (hT : 0 < T) (hg : 0 < g)
    (Q : Measure (Transcript (Fin K) ℝ T)) [IsProbabilityMeasure Q]
    (hs : s ∈ Set.Icc (0 : ℝ) (((K : ℝ) - 1) / (2 * (K : ℝ)) * (T : ℝ) * g)) :
    (1 / 4 : ℝ) ≤ refExcessLoss (uniformArmPrior K) Q ((T : ℝ) * g) (pseudoRegret g) s := by
  have hK0 : 0 < K := by omega
  have hK_real : (2 : ℝ) ≤ (K : ℝ) := Nat.ofNat_le_cast.mpr hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hTg : 0 < (T : ℝ) * g := mul_pos (Nat.cast_pos.mpr hT) hg
  have hcK_le : ((K : ℝ) - 1) / (2 * (K : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hs_full : s ∈ Set.Icc (0 : ℝ) ((T : ℝ) * g) :=
    ⟨hs.1, hs.2.trans (by linarith [mul_le_mul_of_nonneg_right hcK_le hTg.le])⟩
  have hge := refExcessLoss_uniformArmPrior_pseudoRegret_ge hK0 hT hg Q hs_full
  have hs_div : s / ((T : ℝ) * g) ≤ ((K : ℝ) - 1) / (2 * (K : ℝ)) := by
    rw [div_le_iff₀ hTg]; linarith [hs.2]
  have hcK_ge : (1 / 4 : ℝ) ≤ ((K : ℝ) - 1) / (2 * (K : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hdiff : ((K : ℝ) - 1) / (K : ℝ) - ((K : ℝ) - 1) / (2 * (K : ℝ)) =
      ((K : ℝ) - 1) / (2 * (K : ℝ)) := by field_simp [hK_pos.ne']; ring
  exact ((by linarith : (1 / 4 : ℝ) ≤ ((K : ℝ) - 1) / (K : ℝ) - s / ((T : ℝ) * g)).trans
    (le_max_left _ _)).trans hge

private lemma sum_lintegral_finset_aux {ι Ω : Type*} [MeasurableSpace Ω] (s : Finset ι)
    (P : Measure Ω) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    (∑ i ∈ s, ∫⁻ ω, f i ω ∂P) = ∫⁻ ω, (∑ i ∈ s, f i ω) ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, Measurable (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)), ih hs]

/-- Adaptive reverse-KL divergence decomposition between `gaussianNullTranscriptLaw σ alg` and
`transcriptLaw (gaussianBanditEnv K g σ T) alg j` in terms of expected pulls of arm `j`. -/
theorem klDiv_gaussianNullTranscriptLaw_gaussianBanditEnv {K T : ℕ} (g : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (alg : ISDMProcedure (Fin K) ℝ T) (j : Fin K) :
    klDiv (gaussianNullTranscriptLaw σ alg) (transcriptLaw (gaussianBanditEnv K g σ T) alg j) =
      ENNReal.ofReal
        (g ^ 2 / (2 * σ ^ 2) * ∫ H, (armPullCount j H : ℝ) ∂(gaussianNullTranscriptLaw σ alg)) := by
  rw [gaussianNullTranscriptLaw_def, klDiv_transcriptLaw_two_env_eq_sum,
    ← gaussianNullTranscriptLaw_def]
  let Q := gaussianNullTranscriptLaw σ alg
  let c : ℝ≥0∞ := ENNReal.ofReal (g ^ 2 / (2 * σ ^ 2))
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hobs : ∀ (t : Fin T) (H : Transcript (Fin K) ℝ T),
      klDiv ((gaussianNullBanditEnv K σ T).obsKernel t ((), (historyPrefix t.isLt.le H, (H t).1)))
        ((gaussianBanditEnv K g σ T).obsKernel t (j, (historyPrefix t.isLt.le H, (H t).1))) =
      c * (if (H t).1 = j then 1 else 0) := by
    intro t H
    rw [gaussianNullBanditEnv_obsKernel_apply, gaussianBanditEnv_obsKernel_apply,
      gaussianBanditObs_apply]
    split_ifs with haj
    · rw [mul_one]; exact klDiv_gaussianReal_zero_left_sq g hσ
    · change klDiv (gaussianReal 0 v) (gaussianReal 0 v) = c * 0
      rw [mul_zero, klDiv_self]
  simp_rw [hobs]
  have hmeas_ind : ∀ t : Fin T,
      Measurable fun H : Transcript (Fin K) ℝ T ↦
        c * (if (H t).1 = j then (1 : ℝ≥0∞) else 0) := fun t ↦
    measurable_const.mul (Measurable.ite
      ((measurable_fst.comp (measurable_pi_apply t)) (MeasurableSet.singleton j))
      measurable_const measurable_const)
  rw [sum_lintegral_finset_aux Finset.univ Q fun t _ ↦ hmeas_ind t]
  have hsum_ind : ∀ H : Transcript (Fin K) ℝ T,
      (∑ t : Fin T, c * (if (H t).1 = j then (1 : ℝ≥0∞) else 0)) =
        c * ENNReal.ofReal (armPullCount j H : ℝ) := by
    intro H
    rw [← Finset.mul_sum]; congr 1
    rw [ENNReal.ofReal_natCast, armPullCount_apply, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hsum_ind]
  have hcast_meas : Measurable fun H : Transcript (Fin K) ℝ T ↦ (armPullCount j H : ℝ) :=
    (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp (measurable_armPullCount j)
  have hpull_int : Integrable (fun H ↦ (armPullCount j H : ℝ)) Q :=
    integrable_of_nonneg_of_le hcast_meas.aemeasurable
      (Filter.Eventually.of_forall fun H ↦
        ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (armPullCount_le j H)⟩)
  rw [lintegral_const_mul _ hcast_meas.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hpull_int
      (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ g ^ 2 / (2 * σ ^ 2))]

private lemma sum_integral_finset_aux {ι Ω : Type*} [MeasurableSpace Ω] (s : Finset ι)
    (P : Measure Ω) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∑ i ∈ s, ∫ ω, f i ω ∂P) = ∫ ω, (∑ i ∈ s, f i ω) ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, Integrable (f i) P := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
      clear ha hf ih
      induction s using Finset.induction_on with
      | empty => simp
      | insert b t hb iht =>
        simp_rw [Finset.sum_insert hb]
        exact (hs b (Finset.mem_insert_self b t)).add
          (iht fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) hsum_int, ih hs]

/-- Prior-averaged reverse-KL budget `g ^ 2 * T / (2 * K * σ ^ 2)` under `uniformArmPrior K`
against `gaussianNullTranscriptLaw σ alg`. -/
theorem lintegral_klDiv_gaussianNullTranscriptLaw_uniformArmPrior {K T : ℕ} (hK : 0 < K)
    (g : ℝ) {σ : ℝ} (hσ : 0 < σ) (alg : ISDMProcedure (Fin K) ℝ T) :
    (∫⁻ j, klDiv (gaussianNullTranscriptLaw σ alg)
        (transcriptLaw (gaussianBanditEnv K g σ T) alg j) ∂(uniformArmPrior K)) =
      ENNReal.ofReal (g ^ 2 * (T : ℝ) / (2 * (K : ℝ) * σ ^ 2)) := by
  let Q := gaussianNullTranscriptLaw σ alg
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  rw [lintegral_uniformArmPrior]
  simp_rw [klDiv_gaussianNullTranscriptLaw_gaussianBanditEnv g hσ alg]
  have hcast_meas : ∀ j : Fin K,
      Measurable fun H : Transcript (Fin K) ℝ T ↦ (armPullCount j H : ℝ) := fun j ↦
    (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp (measurable_armPullCount j)
  have hpull_int : ∀ j : Fin K, Integrable (fun H ↦ (armPullCount j H : ℝ)) Q := fun j ↦
    integrable_of_nonneg_of_le (hcast_meas j).aemeasurable
      (Filter.Eventually.of_forall fun H ↦
        ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (armPullCount_le j H)⟩)
  have hterm_nn : ∀ j : Fin K, 0 ≤ g ^ 2 / (2 * σ ^ 2) * ∫ H, (armPullCount j H : ℝ) ∂Q :=
    fun j ↦ mul_nonneg (by positivity) (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hterm_nn j, ← Finset.mul_sum,
    sum_integral_finset_aux Finset.univ Q fun j _ ↦ hpull_int j]
  have hsum_T : (∫ H, (∑ j : Fin K, (armPullCount j H : ℝ)) ∂Q) = (T : ℝ) := by
    have hpath : ∀ H : Transcript (Fin K) ℝ T,
        (∑ j : Fin K, (armPullCount j H : ℝ)) = (T : ℝ) := fun H ↦ by
      rw [← Nat.cast_sum, sum_armPullCount]
    simp_rw [hpath]; simp [probReal_univ]
  rw [hsum_T]
  have hK_inv : (((K : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((K : ℝ)⁻¹) := by
    rw [← ENNReal.ofReal_coe_nnreal]; simp
  rw [hK_inv, ← ENNReal.ofReal_mul (inv_nonneg.mpr hK_pos.le)]
  congr 1; field_simp [hK_pos.ne', hσ.ne']

/-- Fixed-prior real-valued Bayesian CVaR lower bound for any `T`-round procedure `alg` in the
`K`-armed Gaussian bandit (`2 ≤ K`, `0 < σ`, `g ∈ Set.Ioc 0 1`, `α ∈ Set.Ioo 0 1`). -/
theorem gaussian_bandit_cvar_fixed_alg {K T : ℕ} {g σ α : ℝ} (hK : 2 ≤ K) (hσ : 0 < σ)
    (hg : g ∈ Set.Ioc 0 1) (hα : α ∈ Set.Ioo 0 1) (alg : ISDMProcedure (Fin K) ℝ T) :
    (T : ℝ) * g * min (((K : ℝ) - 1) / (2 * (K : ℝ)))
        (1 / (16 * (1 - α)) * Real.exp (-2 * g ^ 2 * (T : ℝ) / ((K : ℝ) * σ ^ 2))) ≤
      bayesianCVaRReal (uniformArmPrior K) (gaussianBanditEnv K g σ T) alg α (pseudoRegret g) := by
  have hK0 : 0 < K := by omega
  let _ : NeZero K := ⟨hK0.ne'⟩
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp only [Nat.cast_zero, zero_mul]
    rw [bayesianCVaRReal_apply]
    refine le_rvExpectedShortfall_of_le_on_Icc hα le_rfl (measurable_pseudoRegret g).aemeasurable
      (fun p ↦ ?_) (fun s hs ↦ ?_)
    · have hb := pseudoRegret_bounds hg.1.le p
      exact ⟨hb.1, by simp only [Nat.cast_zero, zero_mul] at hb; exact hb.2⟩
    · have h1α : 0 ≤ (1 - α)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hα.2).le
      have hint_nn : 0 ≤ ∫ p, max (pseudoRegret g p - s) 0
          ∂(bayesianJointLaw (uniformArmPrior K) (gaussianBanditEnv K g σ 0) alg) :=
        integral_nonneg fun _ ↦ le_max_right _ _
      linarith [hs.1, mul_nonneg h1α hint_nn]
  · have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK0
    have hTg : 0 < (T : ℝ) * g := mul_pos hT_pos hg.1
    have hL_bdd := pseudoRegret_bounds (K := K) (T := T) hg.1.le
    have hL_int : Integrable (pseudoRegret g)
        (bayesianJointLaw (uniformArmPrior K) (gaussianBanditEnv K g σ T) alg) :=
      integrable_of_nonneg_of_le (measurable_pseudoRegret g).aemeasurable
        (Filter.Eventually.of_forall hL_bdd)
    let Q := gaussianNullTranscriptLaw σ alg
    have href : ∀ s ∈ Set.Icc (0 : ℝ) (((K : ℝ) - 1) / (2 * (K : ℝ)) * (T : ℝ) * g),
        (1 / 4 : ℝ) ≤ refExcessLoss (uniformArmPrior K) Q ((T : ℝ) * g) (pseudoRegret g) s :=
      fun s hs ↦ quarter_le_refExcessLoss_uniformArmPrior_pseudoRegret hK hT hg.1 Q hs
    let B_bar := g ^ 2 * (T : ℝ) / (2 * (K : ℝ) * σ ^ 2)
    have hB_nn : 0 ≤ B_bar := by dsimp [B_bar]; positivity
    have hB_le : (∫⁻ j, klDiv Q (transcriptLaw (gaussianBanditEnv K g σ T) alg j)
        ∂(uniformArmPrior K)) ≤ ENNReal.ofReal B_bar :=
      (lintegral_klDiv_gaussianNullTranscriptLaw_uniformArmPrior hK0 g hσ alg).le
    have hmain := bayesian_cvar_real_reverse_kl_quarter_method
      (gaussianBanditEnv K g σ T) alg hα hTg (measurable_pseudoRegret g) hL_bdd
      (fun _ ↦ le_rfl) hL_int href hB_nn hB_le
    have hrew : (T : ℝ) * g * min (((K : ℝ) - 1) / (2 * (K : ℝ)))
        (1 / (16 * (1 - α)) * Real.exp (-2 * g ^ 2 * (T : ℝ) / ((K : ℝ) * σ ^ 2))) =
        min (((K : ℝ) - 1) / (2 * (K : ℝ)) * (T : ℝ) * g)
          (((T : ℝ) * g) / (16 * (1 - α)) * Real.exp (-4 * B_bar)) := by
      rw [mul_min_of_nonneg _ _ hTg.le]; congr 1
      · ring
      · have hexp : -2 * g ^ 2 * (T : ℝ) / ((K : ℝ) * σ ^ 2) = -4 * B_bar := by
          dsimp [B_bar]; field_simp [hK_pos.ne', hσ.ne']; ring
        rw [hexp]; ring
    rwa [hrew]

/-- Fixed-prior real-valued Bayesian CVaR infimum lower bound over all `T`-round procedures in the
`K`-armed Gaussian bandit (`2 ≤ K`, `0 < σ`, `g ∈ Set.Ioc 0 1`, `α ∈ Set.Ioo 0 1`). -/
theorem gaussian_bandit_cvar_fixed {K T : ℕ} {g σ α : ℝ} (hK : 2 ≤ K) (hσ : 0 < σ)
    (hg : g ∈ Set.Ioc 0 1) (hα : α ∈ Set.Ioo 0 1) :
    (T : ℝ) * g * min (((K : ℝ) - 1) / (2 * (K : ℝ)))
        (1 / (16 * (1 - α)) * Real.exp (-2 * g ^ 2 * (T : ℝ) / ((K : ℝ) * σ ^ 2))) ≤
      ⨅ alg : ISDMProcedure (Fin K) ℝ T,
        bayesianCVaRReal (uniformArmPrior K) (gaussianBanditEnv K g σ T) alg α
          (pseudoRegret g) := by
  have : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  exact le_ciInf fun alg ↦ gaussian_bandit_cvar_fixed_alg hK hσ hg hα alg

/-- Extended `EReal`-valued `optimalBayesianCVaR` counterpart of `gaussian_bandit_cvar_fixed`. -/
theorem gaussian_bandit_optimalBayesianCVaR_fixed {K T : ℕ} {g σ α : ℝ} (hK : 2 ≤ K) (hσ : 0 < σ)
    (hg : g ∈ Set.Ioc 0 1) (hα : α ∈ Set.Ioo 0 1) :
    (((T : ℝ) * g * min (((K : ℝ) - 1) / (2 * (K : ℝ)))
        (1 / (16 * (1 - α)) * Real.exp (-2 * g ^ 2 * (T : ℝ) / ((K : ℝ) * σ ^ 2))) : ℝ) : EReal) ≤
      optimalBayesianCVaR (uniformArmPrior K) (gaussianBanditEnv K g σ T) α (pseudoRegret g) := by
  have hK0 : 0 < K := by omega
  let _ : NeZero K := ⟨hK0.ne'⟩
  refine le_optimalBayesianCVaR fun alg ↦ ?_
  have hint : Integrable (pseudoRegret g)
      (bayesianJointLaw (uniformArmPrior K) (gaussianBanditEnv K g σ T) alg) :=
    integrable_of_nonneg_of_le (measurable_pseudoRegret g).aemeasurable
      (Filter.Eventually.of_forall (pseudoRegret_bounds hg.1.le))
  rw [bayesianCVaR_eq_coe_bayesianCVaRReal hα hint, EReal.coe_le_coe_iff]
  exact gaussian_bandit_cvar_fixed_alg hK hσ hg hα alg

/-- Squared gap choice `min 1 (K * σ ^ 2 / (2 * T) * log (K / (8 * (K - 1) * (1 - α))))` for the
`K`-armed Gaussian bandit. -/
noncomputable def gaussianBanditOptGapSq (K : ℕ) (σ : ℝ) (T : ℕ) (α : ℝ) : ℝ :=
  min 1 ((K : ℝ) * σ ^ 2 / (2 * (T : ℝ)) *
    Real.log ((K : ℝ) / (8 * ((K : ℝ) - 1) * (1 - α))))

/-- Unapplied definitional equality for `gaussianBanditOptGapSq`. -/
theorem gaussianBanditOptGapSq_def (K : ℕ) (σ : ℝ) (T : ℕ) :
    gaussianBanditOptGapSq K σ T =
      fun α ↦ min 1 ((K : ℝ) * σ ^ 2 / (2 * (T : ℝ)) *
        Real.log ((K : ℝ) / (8 * ((K : ℝ) - 1) * (1 - α)))) := by rfl

@[simp, grind =]
theorem gaussianBanditOptGapSq_apply (K : ℕ) (σ : ℝ) (T : ℕ) (α : ℝ) :
    gaussianBanditOptGapSq K σ T α =
      min 1 ((K : ℝ) * σ ^ 2 / (2 * (T : ℝ)) *
        Real.log ((K : ℝ) / (8 * ((K : ℝ) - 1) * (1 - α)))) := by rfl

/-- Gap parameter `√(gaussianBanditOptGapSq K σ T α)` for the `K`-armed Gaussian bandit. -/
noncomputable def gaussianBanditOptGap (K : ℕ) (σ : ℝ) (T : ℕ) (α : ℝ) : ℝ :=
  √(gaussianBanditOptGapSq K σ T α)

/-- Unapplied definitional equality for `gaussianBanditOptGap`. -/
theorem gaussianBanditOptGap_def (K : ℕ) (σ : ℝ) (T : ℕ) :
    gaussianBanditOptGap K σ T = fun α ↦ √(gaussianBanditOptGapSq K σ T α) := by rfl

@[simp, grind =]
theorem gaussianBanditOptGap_apply (K : ℕ) (σ : ℝ) (T : ℕ) (α : ℝ) :
    gaussianBanditOptGap K σ T α = √(gaussianBanditOptGapSq K σ T α) := by rfl

private lemma bandit_param_pos_aux {K T : ℕ} {α : ℝ} (hK : 2 ≤ K) (hT : 0 < T)
    (hα : α ∈ Set.Ioo 0 1) :
    (2 : ℝ) ≤ (K : ℝ) ∧ 0 < (K : ℝ) - 1 ∧ 0 < (K : ℝ) ∧ 0 < (T : ℝ) ∧ 0 < 1 - α := by
  have hK_real : (2 : ℝ) ≤ (K : ℝ) := Nat.ofNat_le_cast.mpr hK
  exact ⟨hK_real, by linarith, by linarith, Nat.cast_pos.mpr hT, sub_pos.mpr hα.2⟩

/-- When `2 ≤ K`, `0 < T`, `0 < σ`, `α ∈ (0, 1)`, and `1 - α < K / (8 * (K - 1))`, the gap choice
`gaussianBanditOptGap K σ T α` belongs to `Set.Ioc 0 1`, squares to `gaussianBanditOptGapSq`, and
equals `min 1 (σ * √(K / (2 * T)) * √(log (K / (8 * (K - 1) * (1 - α)))))`. -/
theorem gaussianBanditOptGap_mem_Ioc {K T : ℕ} {σ α : ℝ} (hK : 2 ≤ K) (hT : 0 < T) (hσ : 0 < σ)
    (hα : α ∈ Set.Ioo 0 1) (hδ : 1 - α < (K : ℝ) / (8 * ((K : ℝ) - 1))) :
    gaussianBanditOptGap K σ T α ∈ Set.Ioc 0 1 ∧
      (gaussianBanditOptGap K σ T α) ^ 2 = gaussianBanditOptGapSq K σ T α ∧
      gaussianBanditOptGap K σ T α =
        min 1 (σ * √((K : ℝ) / (2 * (T : ℝ))) *
          √(Real.log ((K : ℝ) / (8 * ((K : ℝ) - 1) * (1 - α))))) := by
  obtain ⟨_, hK1_pos, hK_pos, hT_pos, h1α⟩ := bandit_param_pos_aux hK hT hα
  have hgt1 : 1 < (K : ℝ) / (8 * ((K : ℝ) - 1) * (1 - α)) := by
    rw [one_lt_div (by positivity)]
    have hmul := mul_lt_mul_of_pos_left hδ (by positivity : 0 < 8 * ((K : ℝ) - 1))
    have hcancel : 8 * ((K : ℝ) - 1) * ((K : ℝ) / (8 * ((K : ℝ) - 1))) = (K : ℝ) := by
      field_simp [hK1_pos.ne']
    linarith
  have hlog_pos : 0 < Real.log ((K : ℝ) / (8 * ((K : ℝ) - 1) * (1 - α))) := Real.log_pos hgt1
  have hsq_pos : 0 < gaussianBanditOptGapSq K σ T α := by
    rw [gaussianBanditOptGapSq_apply]; exact lt_min one_pos (by positivity)
  have hsq_le : gaussianBanditOptGapSq K σ T α ≤ 1 := min_le_left _ _
  refine ⟨⟨by rw [gaussianBanditOptGap_apply]; exact Real.sqrt_pos.mpr hsq_pos,
    by rw [gaussianBanditOptGap_apply]; exact (Real.sqrt_le_sqrt hsq_le).trans_eq Real.sqrt_one⟩,
    by rw [gaussianBanditOptGap_apply]; exact Real.sq_sqrt hsq_pos.le, ?_⟩
  rw [gaussianBanditOptGap_apply, gaussianBanditOptGapSq_apply]
  let a := (K : ℝ) * σ ^ 2 / (2 * (T : ℝ)) *
    Real.log ((K : ℝ) / (8 * ((K : ℝ) - 1) * (1 - α)))
  have hsqrt_min : √(min 1 a) = min 1 (√a) := by
    rcases le_total 1 a with h1a | ha1
    · rw [min_eq_left h1a, Real.sqrt_one, min_eq_left (Real.one_le_sqrt.mpr h1a)]
    · rw [min_eq_right ha1, min_eq_right (Real.sqrt_le_one.mpr ha1)]
  rw [hsqrt_min]; congr 1
  have ha_rew : a = σ ^ 2 * ((K : ℝ) / (2 * (T : ℝ))) *
      Real.log ((K : ℝ) / (8 * ((K : ℝ) - 1) * (1 - α))) := by dsimp [a]; ring
  rw [ha_rew, Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]

private lemma gaussian_bandit_opt_gap_bound_aux {K T : ℕ} {σ α : ℝ} (hK : 2 ≤ K) (hT : 0 < T)
    (hσ : 0 < σ) (hα : α ∈ Set.Ioo 0 1) (hδ : 1 - α < (K : ℝ) / (8 * ((K : ℝ) - 1))) :
    ((K : ℝ) - 1) / (2 * (K : ℝ)) * (T : ℝ) *
        min 1 (σ * √((K : ℝ) / (2 * (T : ℝ))) *
          √(Real.log ((K : ℝ) / (8 * ((K : ℝ) - 1) * (1 - α))))) ≤
      (T : ℝ) * (gaussianBanditOptGap K σ T α) *
        min (((K : ℝ) - 1) / (2 * (K : ℝ)))
          (1 / (16 * (1 - α)) *
            Real.exp (-2 * (gaussianBanditOptGap K σ T α) ^ 2 * (T : ℝ) / ((K : ℝ) * σ ^ 2))) := by
  obtain ⟨hmem, hsq, hgap_eq⟩ := gaussianBanditOptGap_mem_Ioc hK hT hσ hα hδ
  obtain ⟨_, hK1_pos, hK_pos, hT_pos, h1α⟩ := bandit_param_pos_aux hK hT hα
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  let R_arg := (K : ℝ) / (8 * ((K : ℝ) - 1) * (1 - α))
  have hle_log : 2 * (gaussianBanditOptGap K σ T α) ^ 2 * (T : ℝ) / ((K : ℝ) * σ ^ 2) ≤
      Real.log R_arg := by
    have h2 : (gaussianBanditOptGap K σ T α) ^ 2 ≤
        (K : ℝ) * σ ^ 2 / (2 * (T : ℝ)) * Real.log R_arg := by
      rw [hsq, gaussianBanditOptGapSq_apply]; exact min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left h2
      (by positivity : 0 ≤ 2 * (T : ℝ) / ((K : ℝ) * σ ^ 2))
    have hsimp : 2 * (T : ℝ) / ((K : ℝ) * σ ^ 2) *
        ((K : ℝ) * σ ^ 2 / (2 * (T : ℝ)) * Real.log R_arg) = Real.log R_arg := by
      field_simp [hT_pos.ne', hK_pos.ne', hσ2.ne']
    have hlhs : 2 * (T : ℝ) / ((K : ℝ) * σ ^ 2) * (gaussianBanditOptGap K σ T α) ^ 2 =
        2 * (gaussianBanditOptGap K σ T α) ^ 2 * (T : ℝ) / ((K : ℝ) * σ ^ 2) := by ring
    linarith
  have hexp_ge : R_arg⁻¹ ≤
      Real.exp (-2 * (gaussianBanditOptGap K σ T α) ^ 2 * (T : ℝ) / ((K : ℝ) * σ ^ 2)) := by
    have h := exp_neg_ge_inv_of_le_log (by dsimp [R_arg]; positivity) hle_log
    rwa [show -(2 * (gaussianBanditOptGap K σ T α) ^ 2 * (T : ℝ) / ((K : ℝ) * σ ^ 2)) =
      -2 * (gaussianBanditOptGap K σ T α) ^ 2 * (T : ℝ) / ((K : ℝ) * σ ^ 2) by ring] at h
  have hbranch : ((K : ℝ) - 1) / (2 * (K : ℝ)) ≤
      1 / (16 * (1 - α)) *
        Real.exp (-2 * (gaussianBanditOptGap K σ T α) ^ 2 * (T : ℝ) / ((K : ℝ) * σ ^ 2)) := by
    have hmul := mul_le_mul_of_nonneg_left hexp_ge (by positivity : 0 ≤ 1 / (16 * (1 - α)))
    have hsimp : 1 / (16 * (1 - α)) * R_arg⁻¹ = ((K : ℝ) - 1) / (2 * (K : ℝ)) := by
      dsimp [R_arg]; field_simp [h1α.ne', hK_pos.ne', hK1_pos.ne']; ring
    linarith
  rw [min_eq_left hbranch, ← hgap_eq]
  exact le_of_eq (by ring)

/-- Optimized gap real-valued Bayesian CVaR lower bound for the `K`-armed Gaussian bandit when
`1 - α < K / (8 * (K - 1))`. -/
theorem gaussian_bandit_cvar_optimized {K T : ℕ} {σ α : ℝ} (hK : 2 ≤ K) (hT : 0 < T)
    (hσ : 0 < σ) (hα : α ∈ Set.Ioo 0 1) (hδ : 1 - α < (K : ℝ) / (8 * ((K : ℝ) - 1))) :
    ((K : ℝ) - 1) / (2 * (K : ℝ)) * (T : ℝ) *
        min 1 (σ * √((K : ℝ) / (2 * (T : ℝ))) *
          √(Real.log ((K : ℝ) / (8 * ((K : ℝ) - 1) * (1 - α))))) ≤
      ⨅ alg : ISDMProcedure (Fin K) ℝ T,
        bayesianCVaRReal (uniformArmPrior K)
          (gaussianBanditEnv K (gaussianBanditOptGap K σ T α) σ T) alg α
          (pseudoRegret (gaussianBanditOptGap K σ T α)) :=
  (gaussian_bandit_opt_gap_bound_aux hK hT hσ hα hδ).trans
    (gaussian_bandit_cvar_fixed hK hσ (gaussianBanditOptGap_mem_Ioc hK hT hσ hα hδ).1 hα)

/-- Extended `EReal`-valued `optimalBayesianCVaR` counterpart of `gaussian_bandit_cvar_optimized`.
-/
theorem gaussian_bandit_optimalBayesianCVaR_optimized {K T : ℕ} {σ α : ℝ} (hK : 2 ≤ K)
    (hT : 0 < T) (hσ : 0 < σ) (hα : α ∈ Set.Ioo 0 1)
    (hδ : 1 - α < (K : ℝ) / (8 * ((K : ℝ) - 1))) :
    ((((K : ℝ) - 1) / (2 * (K : ℝ)) * (T : ℝ) *
        min 1 (σ * √((K : ℝ) / (2 * (T : ℝ))) *
          √(Real.log ((K : ℝ) / (8 * ((K : ℝ) - 1) * (1 - α))))) : ℝ) : EReal) ≤
      optimalBayesianCVaR (uniformArmPrior K)
        (gaussianBanditEnv K (gaussianBanditOptGap K σ T α) σ T) α
        (pseudoRegret (gaussianBanditOptGap K σ T α)) :=
  (EReal.coe_le_coe_iff.mpr (gaussian_bandit_opt_gap_bound_aux hK hT hσ hα hδ)).trans
    (gaussian_bandit_optimalBayesianCVaR_fixed hK hσ
      (gaussianBanditOptGap_mem_Ioc hK hT hσ hα hδ).1 hα)

/-- Sharp rate consequence for the explicit gap `gaussianBanditOptGap K σ T α` on the sub-range
`1 - α ≤ (K / (8 * (K - 1))) ^ 2`:
`1 / 8 * min T (σ * √(K * T * log (1 / (1 - α)))) ≤ inf_alg CVaR`. -/
theorem gaussian_bandit_cvar_rate_of_le_sq {K T : ℕ} {σ α : ℝ} (hK : 2 ≤ K) (hT : 0 < T)
    (hσ : 0 < σ) (hα : α ∈ Set.Ioo 0 1)
    (hδ : 1 - α ≤ ((K : ℝ) / (8 * ((K : ℝ) - 1))) ^ 2) :
    1 / 8 * min (T : ℝ) (σ * √((K : ℝ) * (T : ℝ) * Real.log (1 / (1 - α)))) ≤
      ⨅ alg : ISDMProcedure (Fin K) ℝ T,
        bayesianCVaRReal (uniformArmPrior K)
          (gaussianBanditEnv K (gaussianBanditOptGap K σ T α) σ T) alg α
          (pseudoRegret (gaussianBanditOptGap K σ T α)) := by
  have hK_real : (2 : ℝ) ≤ (K : ℝ) := Nat.ofNat_le_cast.mpr hK
  have hK1_pos : 0 < (K : ℝ) - 1 := by linarith
  have hK_pos : 0 < (K : ℝ) := by linarith
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  let τ := (K : ℝ) / (8 * ((K : ℝ) - 1))
  have hτ_pos : 0 < τ := by dsimp [τ]; positivity
  have hτ_le : τ ≤ 1 / 4 := by
    dsimp [τ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine le_trans ?_ (gaussian_bandit_cvar_optimized hK hT hσ hα (by nlinarith))
  have hsq_le : 1 / (1 - α) ≤ ((K : ℝ) / (8 * ((K : ℝ) - 1) * (1 - α))) ^ 2 := by
    have hrew : (K : ℝ) / (8 * ((K : ℝ) - 1) * (1 - α)) = τ / (1 - α) := by
      dsimp [τ]; field_simp [hK1_pos.ne', h1α.ne']
    rw [hrew, div_pow, div_le_div_iff₀ h1α (sq_pos_of_pos h1α)]; nlinarith
  have hlog : 1 / 2 * Real.log (1 / (1 - α)) ≤
      Real.log ((K : ℝ) / (8 * ((K : ℝ) - 1) * (1 - α))) := by
    have hle := Real.log_le_log (div_pos one_pos h1α) hsq_le
    rw [Real.log_pow, Nat.cast_ofNat] at hle; linarith
  have hcK : (1 / 4 : ℝ) ≤ ((K : ℝ) - 1) / (2 * (K : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hlog1_nn : 0 ≤ Real.log (1 / (1 - α)) :=
    Real.log_nonneg ((one_le_div h1α).mpr (by linarith [hα.1]))
  have hsqrt_id : (T : ℝ) * (σ * √((K : ℝ) / (2 * (T : ℝ))) *
      √(1 / 2 * Real.log (1 / (1 - α)))) =
      1 / 2 * (σ * √((K : ℝ) * (T : ℝ) * Real.log (1 / (1 - α)))) := by
    have hlhs_nn : 0 ≤ (T : ℝ) * (σ * √((K : ℝ) / (2 * (T : ℝ))) *
        √(1 / 2 * Real.log (1 / (1 - α)))) := by positivity
    have hrhs_nn : 0 ≤ 1 / 2 * (σ * √((K : ℝ) * (T : ℝ) * Real.log (1 / (1 - α)))) := by
      positivity
    rw [← Real.sqrt_sq hlhs_nn, ← Real.sqrt_sq hrhs_nn]
    congr 1
    calc ((T : ℝ) * (σ * √((K : ℝ) / (2 * (T : ℝ))) * √(1 / 2 * Real.log (1 / (1 - α))))) ^ 2
        = (T : ℝ) ^ 2 * σ ^ 2 * (√((K : ℝ) / (2 * (T : ℝ)))) ^ 2 *
            (√(1 / 2 * Real.log (1 / (1 - α)))) ^ 2 := by ring
      _ = (T : ℝ) ^ 2 * σ ^ 2 * ((K : ℝ) / (2 * (T : ℝ))) *
            (1 / 2 * Real.log (1 / (1 - α))) := by
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      _ = 1 / 4 * σ ^ 2 * ((K : ℝ) * (T : ℝ) * Real.log (1 / (1 - α))) := by
          field_simp [hT_pos.ne']; ring
      _ = 1 / 4 * σ ^ 2 * (√((K : ℝ) * (T : ℝ) * Real.log (1 / (1 - α)))) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]
      _ = (1 / 2 * (σ * √((K : ℝ) * (T : ℝ) * Real.log (1 / (1 - α))))) ^ 2 := by ring
  have hmin_lhs : 1 / 8 * min (T : ℝ) (σ * √((K : ℝ) * (T : ℝ) * Real.log (1 / (1 - α)))) ≤
      1 / 4 * min (T : ℝ) (1 / 2 * (σ * √((K : ℝ) * (T : ℝ) * Real.log (1 / (1 - α))))) := by
    rw [mul_min_of_nonneg _ _ (by norm_num), mul_min_of_nonneg _ _ (by norm_num)]
    exact min_le_min (by linarith) (by linarith)
  refine hmin_lhs.trans ?_
  have h14_le : 1 / 4 * min (T : ℝ)
      (1 / 2 * (σ * √((K : ℝ) * (T : ℝ) * Real.log (1 / (1 - α))))) ≤
      ((K : ℝ) - 1) / (2 * (K : ℝ)) *
        min (T : ℝ) ((T : ℝ) * (σ * √((K : ℝ) / (2 * (T : ℝ))) *
          √(Real.log ((K : ℝ) / (8 * ((K : ℝ) - 1) * (1 - α)))))) := by
    refine mul_le_mul hcK ?_ (le_min hT_pos.le (by positivity)) (by positivity)
    refine min_le_min le_rfl ?_
    rw [← hsqrt_id]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog) (by positivity)) hT_pos.le
  refine h14_le.trans (le_of_eq ?_)
  rw [mul_assoc (((K : ℝ) - 1) / (2 * (K : ℝ))) (T : ℝ),
    mul_min_of_nonneg _ _ hT_pos.le, mul_one]

/-- Unconditional hard-prior existence rate for the `K`-armed Gaussian bandit across **all**
`α ∈ (0, 1)`: choosing `g_tilde = √(min 1 (K * σ ^ 2 / (2 * T) * log (1 / (1 - α)))) ∈ (0, 1]`
yields `1 / (16 * √2) * min T (σ * √(K * T * log (1 / (1 - α)))) ≤ inf_alg CVaR`. -/
theorem gaussian_bandit_cvar_exists_prior_rate {K T : ℕ} {σ α : ℝ} (hK : 2 ≤ K) (hT : 0 < T)
    (hσ : 0 < σ) (hα : α ∈ Set.Ioo 0 1) :
    ∃ g ∈ Set.Ioc 0 1,
      1 / (16 * √2) * min (T : ℝ) (σ * √((K : ℝ) * (T : ℝ) * Real.log (1 / (1 - α)))) ≤
        ⨅ alg : ISDMProcedure (Fin K) ℝ T,
          bayesianCVaRReal (uniformArmPrior K) (gaussianBanditEnv K g σ T) alg α
            (pseudoRegret g) := by
  have hK_real : (2 : ℝ) ≤ (K : ℝ) := Nat.ofNat_le_cast.mpr hK
  have hK_pos : 0 < (K : ℝ) := by linarith
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hlog_pos : 0 < Real.log (1 / (1 - α)) :=
    Real.log_pos ((one_lt_div h1α).mpr (by linarith [hα.1]))
  let a := (K : ℝ) * σ ^ 2 / (2 * (T : ℝ)) * Real.log (1 / (1 - α))
  have ha_pos : 0 < a := by dsimp [a]; positivity
  let g := √(min 1 a)
  have hg_pos : 0 < g := Real.sqrt_pos.mpr (lt_min one_pos ha_pos)
  have hg_mem : g ∈ Set.Ioc 0 1 :=
    ⟨hg_pos, (Real.sqrt_le_sqrt (min_le_left _ _)).trans_eq Real.sqrt_one⟩
  have hg_sq : g ^ 2 = min 1 a := Real.sq_sqrt (lt_min one_pos ha_pos).le
  refine ⟨g, hg_mem, le_trans ?_ (gaussian_bandit_cvar_fixed hK hσ hg_mem hα)⟩
  have hle_log : 2 * g ^ 2 * (T : ℝ) / ((K : ℝ) * σ ^ 2) ≤ Real.log (1 / (1 - α)) := by
    have h2 : g ^ 2 ≤ a := by rw [hg_sq]; exact min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left h2
      (by positivity : 0 ≤ 2 * (T : ℝ) / ((K : ℝ) * σ ^ 2))
    have hsimp : 2 * (T : ℝ) / ((K : ℝ) * σ ^ 2) * a = Real.log (1 / (1 - α)) := by
      dsimp [a]; field_simp [hT_pos.ne', hK_pos.ne', hσ2.ne']
    have hlhs : 2 * (T : ℝ) / ((K : ℝ) * σ ^ 2) * g ^ 2 =
        2 * g ^ 2 * (T : ℝ) / ((K : ℝ) * σ ^ 2) := by ring
    linarith
  have hexp_ge : 1 - α ≤ Real.exp (-2 * g ^ 2 * (T : ℝ) / ((K : ℝ) * σ ^ 2)) := by
    have h := exp_neg_ge_inv_of_le_log (div_pos one_pos h1α) hle_log
    rwa [one_div, inv_inv, show -(2 * g ^ 2 * (T : ℝ) / ((K : ℝ) * σ ^ 2)) =
      -2 * g ^ 2 * (T : ℝ) / ((K : ℝ) * σ ^ 2) by ring] at h
  have hbranch : (1 / 16 : ℝ) ≤
      1 / (16 * (1 - α)) * Real.exp (-2 * g ^ 2 * (T : ℝ) / ((K : ℝ) * σ ^ 2)) := by
    have hmul := mul_le_mul_of_nonneg_left hexp_ge (by positivity : (0 : ℝ) ≤ 1 / (16 * (1 - α)))
    have h16 : 1 / (16 * (1 - α)) * (1 - α) = (1 / 16 : ℝ) := by field_simp [h1α.ne']
    linarith
  have hcK : (1 / 16 : ℝ) ≤ ((K : ℝ) - 1) / (2 * (K : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hmin_ge : (1 / 16 : ℝ) ≤
      min (((K : ℝ) - 1) / (2 * (K : ℝ)))
        (1 / (16 * (1 - α)) * Real.exp (-2 * g ^ 2 * (T : ℝ) / ((K : ℝ) * σ ^ 2))) :=
    le_min hcK hbranch
  have hTg_ge : (1 / 16 : ℝ) * ((T : ℝ) * g) ≤
      (T : ℝ) * g * min (((K : ℝ) - 1) / (2 * (K : ℝ)))
        (1 / (16 * (1 - α)) * Real.exp (-2 * g ^ 2 * (T : ℝ) / ((K : ℝ) * σ ^ 2))) := by
    nlinarith [mul_pos hT_pos hg_pos]
  refine le_trans ?_ hTg_ge
  have hg_min : g = min 1 (√a) := by
    dsimp [g]
    rcases le_total 1 a with h1a | ha1
    · rw [min_eq_left h1a, Real.sqrt_one, min_eq_left (Real.one_le_sqrt.mpr h1a)]
    · rw [min_eq_right ha1, min_eq_right (Real.sqrt_le_one.mpr ha1)]
  have hTa : (T : ℝ) * √a = 1 / √2 * (σ * √((K : ℝ) * (T : ℝ) * Real.log (1 / (1 - α)))) := by
    have hlhs_nn : 0 ≤ (T : ℝ) * √a := by positivity
    have hrhs_nn : 0 ≤ 1 / √2 * (σ * √((K : ℝ) * (T : ℝ) * Real.log (1 / (1 - α)))) := by
      positivity
    rw [← Real.sqrt_sq hlhs_nn, ← Real.sqrt_sq hrhs_nn]
    congr 1
    calc ((T : ℝ) * √a) ^ 2 = (T : ℝ) ^ 2 * (√a) ^ 2 := by ring
      _ = (T : ℝ) ^ 2 * a := by rw [Real.sq_sqrt ha_pos.le]
      _ = 1 / 2 * σ ^ 2 * ((K : ℝ) * (T : ℝ) * Real.log (1 / (1 - α))) := by
          dsimp [a]; field_simp [hT_pos.ne']
      _ = (1 / √2) ^ 2 * σ ^ 2 * (√((K : ℝ) * (T : ℝ) * Real.log (1 / (1 - α)))) ^ 2 := by
          rw [div_pow, one_pow, Real.sq_sqrt two_pos.le, Real.sq_sqrt (by positivity)]
      _ = (1 / √2 * (σ * √((K : ℝ) * (T : ℝ) * Real.log (1 / (1 - α))))) ^ 2 := by ring
  rw [hg_min, mul_min_of_nonneg _ _ hT_pos.le, mul_one, hTa, mul_min_of_nonneg _ _ (by positivity),
    mul_min_of_nonneg _ _ (by norm_num)]
  refine min_le_min ?_ (le_of_eq (by ring))
  have hsqrt2_ge1 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
  exact mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le (by norm_num) (by linarith)) hT_pos.le

/-- Pointwise upper bound `bayesianCVaRReal ... (pseudoRegret g) ≤ T * g` for `0 < K`, `0 ≤ g`,
and `α ∈ (0, 1)`. -/
theorem bayesianCVaRReal_pseudoRegret_le {K T : ℕ} {g σ α : ℝ} (hK : 0 < K) (hg : 0 ≤ g)
    (hα : α ∈ Set.Ioo 0 1) (alg : ISDMProcedure (Fin K) ℝ T) :
    bayesianCVaRReal (uniformArmPrior K) (gaussianBanditEnv K g σ T) alg α (pseudoRegret g) ≤
      (T : ℝ) * g := by
  let _ : NeZero K := ⟨hK.ne'⟩
  have hTg : 0 ≤ (T : ℝ) * g := mul_nonneg (Nat.cast_nonneg T) hg
  have hbdd_loss := pseudoRegret_bounds hg (K := K) (T := T)
  rw [bayesianCVaRReal_apply,
    rvExpectedShortfall_eq_iInf_Icc hα hTg (measurable_pseudoRegret g).aemeasurable hbdd_loss]
  have hbdd_obj : BddBelow (Set.range fun s : Set.Icc (0 : ℝ) ((T : ℝ) * g) ↦
      s.1 + (1 - α)⁻¹ * ∫ p, max (pseudoRegret g p - s.1) 0
        ∂(bayesianJointLaw (uniformArmPrior K) (gaussianBanditEnv K g σ T) alg)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, rfl⟩
    have h1α : 0 ≤ (1 - α)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hα.2).le
    exact add_nonneg s.2.1 (mul_nonneg h1α (integral_nonneg fun _ ↦ le_max_right _ _))
  refine (ciInf_le hbdd_obj ⟨(T : ℝ) * g, hTg, le_rfl⟩).trans ?_
  have hzero : ∀ p : Fin K × Transcript (Fin K) ℝ T,
      max (pseudoRegret g p - (T : ℝ) * g) 0 = 0 :=
    fun p ↦ max_eq_right (sub_nonpos.mpr (hbdd_loss p).2)
  simp_rw [hzero]; simp

/-- Boundary counterexample for `gaussianBanditOptGap` as `1 - α → (K / (8 * (K - 1)))⁻`:
for every `2 ≤ K` (with `T = 1, σ = 1`) and every positive constant `c > 0`, there exists
`α ∈ (0, 1)` satisfying `1 - α < K / (8 * (K - 1))` such that the optimal Bayesian CVaR under
`gaussianBanditOptGap K 1 1 α` is strictly smaller than
`c * min 1 (1 * √(K * 1 * log (1 / (1 - α))))`. -/
theorem gaussianBanditOptGap_not_uniform_rate_near_threshold {K : ℕ} (hK : 2 ≤ K) {c : ℝ}
    (hc : 0 < c) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1, 1 - α < (K : ℝ) / (8 * ((K : ℝ) - 1)) ∧
      (⨅ alg : ISDMProcedure (Fin K) ℝ 1,
        bayesianCVaRReal (uniformArmPrior K)
          (gaussianBanditEnv K (gaussianBanditOptGap K 1 1 α) 1 1) alg α
          (pseudoRegret (gaussianBanditOptGap K 1 1 α))) <
        c * min ((1 : ℕ) : ℝ)
          ((1 : ℝ) * √((K : ℝ) * ((1 : ℕ) : ℝ) * Real.log (1 / (1 - α)))) := by
  have hK0 : 0 < K := by omega
  have hK_real : (2 : ℝ) ≤ (K : ℝ) := Nat.ofNat_le_cast.mpr hK
  have hK1_pos : 0 < (K : ℝ) - 1 := by linarith
  have hK_pos : 0 < (K : ℝ) := by linarith
  let τ := (K : ℝ) / (8 * ((K : ℝ) - 1))
  have hτ_pos : 0 < τ := by dsimp [τ]; positivity
  have hτ_le : τ ≤ 1 / 4 := by
    dsimp [τ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hlogτ : 0 < Real.log (1 / τ) := Real.log_pos ((one_lt_div hτ_pos).mpr (by linarith))
  let m := min ((1 : ℕ) : ℝ) ((1 : ℝ) * √((K : ℝ) * ((1 : ℕ) : ℝ) * Real.log (1 / τ)))
  have hm : 0 < m := lt_min (by norm_num) (by positivity)
  let u := min (1 : ℝ) ((c * m) ^ 2 / (2 * (K : ℝ)))
  have hu : 0 < u := lt_min one_pos (by positivity)
  let δ := τ * Real.exp (-u)
  have hexp_pos : 0 < Real.exp (-u) := Real.exp_pos _
  have hexp_lt1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_τ : δ < τ := by dsimp [δ]; nlinarith
  let α := 1 - δ
  have h1α : 1 - α = δ := by ring
  have hα_mem : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩
  refine ⟨α, hα_mem, by linarith, ?_⟩
  obtain ⟨hg_mem, hg_sq, _⟩ := gaussianBanditOptGap_mem_Ioc hK Nat.one_pos one_pos hα_mem
    (by linarith)
  let alg₀ : ISDMProcedure (Fin K) ℝ 1 := constISDMProcedure 1 ⟨0, hK0⟩
  have hbdd_inf : BddBelow (Set.range fun alg : ISDMProcedure (Fin K) ℝ 1 ↦
      bayesianCVaRReal (uniformArmPrior K)
        (gaussianBanditEnv K (gaussianBanditOptGap K 1 1 α) 1 1) alg α
        (pseudoRegret (gaussianBanditOptGap K 1 1 α))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨alg, rfl⟩
    have hc_nn : 0 ≤ ((1 : ℕ) : ℝ) * gaussianBanditOptGap K 1 1 α *
        min (((K : ℝ) - 1) / (2 * (K : ℝ)))
          (1 / (16 * (1 - α)) * Real.exp (-2 * (gaussianBanditOptGap K 1 1 α) ^ 2 *
            ((1 : ℕ) : ℝ) / ((K : ℝ) * (1 : ℝ) ^ 2))) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hg_mem.1.le)
        (le_min (div_nonneg hK1_pos.le (by positivity))
          (mul_nonneg (div_nonneg zero_le_one
            (mul_nonneg (by norm_num) (sub_pos.mpr hα_mem.2).le)) (Real.exp_pos _).le))
    exact hc_nn.trans (gaussian_bandit_cvar_fixed_alg hK one_pos hg_mem hα_mem alg)
  have hupper : (⨅ alg : ISDMProcedure (Fin K) ℝ 1,
      bayesianCVaRReal (uniformArmPrior K)
        (gaussianBanditEnv K (gaussianBanditOptGap K 1 1 α) 1 1) alg α
        (pseudoRegret (gaussianBanditOptGap K 1 1 α))) ≤
      gaussianBanditOptGap K 1 1 α := by
    refine (ciInf_le hbdd_inf alg₀).trans ?_
    simpa using bayesianCVaRReal_pseudoRegret_le (σ := 1) hK0 hg_mem.1.le hα_mem alg₀
  have hratio : (K : ℝ) / (8 * ((K : ℝ) - 1) * (1 - α)) = Real.exp u := by
    rw [h1α]; dsimp [δ, τ]; rw [Real.exp_neg]; field_simp [hK1_pos.ne', hexp_pos.ne']
  have hg_sq_le : (gaussianBanditOptGap K 1 1 α) ^ 2 ≤ (K : ℝ) / 2 * u := by
    rw [hg_sq, gaussianBanditOptGapSq_apply, hratio, Real.log_exp]
    have hrew : (K : ℝ) * (1 : ℝ) ^ 2 / (2 * ((1 : ℕ) : ℝ)) * u = (K : ℝ) / 2 * u := by
      push_cast; ring
    rw [hrew]; exact min_le_right _ _
  have hg_sq_lt : (gaussianBanditOptGap K 1 1 α) ^ 2 < (c * m) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (min_le_right 1 ((c * m) ^ 2 / (2 * (K : ℝ))))
      (by positivity : 0 ≤ (K : ℝ) / 2)
    have hsimp : (K : ℝ) / 2 * ((c * m) ^ 2 / (2 * (K : ℝ))) = (c * m) ^ 2 / 4 := by
      field_simp [hK_pos.ne']; ring
    linarith [sq_pos_of_pos (mul_pos hc hm)]
  have hg_lt_cm : gaussianBanditOptGap K 1 1 α < c * m := by
    nlinarith [hg_mem.1, mul_pos hc hm]
  have hm_le : m ≤ min ((1 : ℕ) : ℝ)
      ((1 : ℝ) * √((K : ℝ) * ((1 : ℕ) : ℝ) * Real.log (1 / (1 - α)))) := by
    refine min_le_min le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_one)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.log_le_log (div_pos one_pos hτ_pos)
      (one_div_le_one_div_of_le (by linarith) (by linarith))
  exact (hupper.trans_lt hg_lt_cm).trans_le (mul_le_mul_of_nonneg_left hm_le hc.le)

end Papers.arxiv_2610_28153
