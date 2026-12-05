module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahito Hayashi, Ayanava Dasgupta, Naqueeb
   Ahmad Warsi, "Haar-Bayesian Pure-State Prediction under Relative-Entropy Loss:
   Arbitrary-Effect Reduction and Global Optimality", arXiv:2609.10072 (v1),
   https://arxiv.org/abs/2609.10072v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2609_10072.PosteriorBayes

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Matrix.PEquiv
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Topology.Instances.Matrix

/-!
# Covariant Decisions, Depolarizing Symmetry, and Equivariant Coarse-Graining

Formalizes unitary covariance of observation models and posterior predictive states, the
ray-stabilizer Schur lemma for expected covariant decisions, risk increase and relative-entropy gap
under equivariant coarse-graining, ray-valued coarse posteriors, and posterior overlap vs. purity
loss for `arXiv:2609.10072v1` (Subsection 3.2), under standard Lean axioms.

## Source correspondence

- `main.tex`: Subsection `subsec:covariant_expected_decision`
  (L899-1227).

## Formalization Notes

None.
-/

public section
noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory Topology Filter
open scoped ENNReal Kronecker ComplexOrder InnerProductSpace LinearAlgebra.Projectivization

namespace Papers.arxiv_2609_10072

/-! ### 1. Matrix-expectation helpers and covariance of observation models -/
section Helpers
private lemma reTr_meas {ι α : Type*} [Fintype ι] [MeasurableSpace α] {F G : α → Matrix ι ι ℂ}
    (hF : Measurable F) (hG : Measurable G) : Measurable (fun a ↦ RCLike.re (F a * G a).trace) :=
  RCLike.continuous_re.measurable.comp
    ((Continuous.matrix_trace continuous_id).measurable.comp (hF.mul hG))
private lemma reTr_int {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {F G : α → Matrix ι ι ℂ} (hF : Measurable F) (hG : Measurable G)
    {CF CG : ℝ} (hCF : 0 ≤ CF) (hFbd : ∀ x i j, ‖F x i j‖ ≤ CF)
    (hGbd : ∀ x i j, ‖G x i j‖ ≤ CG) : Integrable (fun x ↦ RCLike.re (F x * G x).trace) μ :=
  .of_bound (reTr_meas hF hG).aestronglyMeasurable (CF * CG * (Fintype.card ι : ℝ) ^ 2)
    (.of_forall fun x ↦ (Complex.abs_re_le_norm _).trans <| by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).trans_le (mul_le_mul (hFbd x i j)
          (hGbd x j i) (norm_nonneg _) hCF))).trans_eq (by simp [nsmul_eq_mul]; ring)))
private lemma conj_cancel_of_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] {U V : Matrix ι ι ℂ}
    (hUV : U * V = 1) (A : Matrix ι ι ℂ) : U * (V * A * U) * V = A := by
  simp only [← Matrix.mul_assoc, hUV, one_mul]; rw [Matrix.mul_assoc, hUV, mul_one]
private lemma trace_unitary_conj_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Matrix.unitaryGroup ι ℂ) (A B : Matrix ι ι ℂ) :
    ((g : Matrix ι ι ℂ) * A * (g : Matrix ι ι ℂ)ᴴ *
      ((g : Matrix ι ι ℂ) * B * (g : Matrix ι ι ℂ)ᴴ)).trace = (A * B).trace := by
  have hg : (g : Matrix ι ι ℂ)ᴴ * g = 1 := Unitary.coe_star_mul_self g
  rw [show (g : Matrix ι ι ℂ) * A * (g : Matrix ι ι ℂ)ᴴ * ((g : Matrix ι ι ℂ) * B *
      (g : Matrix ι ι ℂ)ᴴ) = g * (A * ((g : Matrix ι ι ℂ)ᴴ * g) * B) * (g : Matrix ι ι ℂ)ᴴ by
    simp only [Matrix.mul_assoc], hg, mul_one, Matrix.trace_conj_of_conjTranspose_mul_self hg]
private lemma mul_matrixExpectation_mul {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} {F : α → Matrix ι ι ℂ} (hint : ∀ i j, Integrable (fun a ↦ F a i j) μ)
    (A B : Matrix ι ι ℂ) :
    A * matrixExpectation μ F * B = matrixExpectation μ (fun a ↦ A * F a * B) := by
  ext i j; simp only [Matrix.mul_apply, matrixExpectation_apply]
  have h1 (k) : (∑ l, A i l * ∫ a, F a l k ∂μ) = ∫ a, ∑ l, A i l * F a l k ∂μ := by
    simp_rw [← integral_const_mul]
    exact (integral_finsetSum _ fun l _ ↦ (hint l k).const_mul _).symm
  simp_rw [h1, ← integral_mul_const]; exact (integral_finsetSum _ fun k _ ↦
    (integrable_finsetSum _ fun l _ ↦ (hint l k).const_mul _).mul_const _).symm
section
variable {ι 𝓧 : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace 𝓧]
private lemma pm_meas (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) :
    Measurable (posteriorPredictiveMatrix n M) :=
  (funext fun x ↦ (coe_posteriorPredictiveState n M x).symm) ▸
    measurable_subtype_coe.comp (measurable_posteriorPredictiveState n M)
private lemma pm_int (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) {ν : Measure 𝓧} [IsFiniteMeasure ν]
    (i j : ι) : Integrable (fun x ↦ posteriorPredictiveMatrix n M x i j) ν :=
  integrable_densityMatrix_entry (pm_meas n M) (posteriorPredictiveMatrix_isDensityMatrix n M) i j
private lemma pm_bd (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (x : 𝓧) (i j : ι) :
    ‖posteriorPredictiveMatrix n M x i j‖ ≤ 2 :=
  densityMatrix_entry_norm_le_two (posteriorPredictiveMatrix_isDensityMatrix n M x) i j
private theorem setIntegral_posteriorPredictiveMatrix_entry (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    {B : Set 𝓧} (hB : MeasurableSet B) (i j : ι) :
    ∫ x in B, posteriorPredictiveMatrix n M x i j ∂priorOutcomeMeasure n M =
      ∫ φ, ((outcomeKernel n M φ).real B : ℂ) * pureState φ i j
        ∂haarPureStateMeasure (ι := ι) := by
  have h1 : ∫ w in B ×ˢ Set.univ, pureState w.2 i j
      ∂(priorOutcomeMeasure n M ⊗ₘ posteriorKernel n M) =
      ∫ x in B, posteriorPredictiveMatrix n M x i j ∂priorOutcomeMeasure n M := by
    rw [Measure.setIntegral_compProd (f := fun w : 𝓧 × ℙ ℂ (ι → ℂ) ↦ pureState w.2 i j) hB
      .univ (integrable_densityMatrix_entry (measurable_pureState.comp measurable_snd)
        (fun _ ↦ pureState_isDensityMatrix _) i j).integrableOn]
    exact setIntegral_congr_fun hB fun x _ ↦ by
      simp [posteriorPredictiveMatrix_def, matrixExpectation_apply, Measure.restrict_univ]
  rw [← h1, compProd_priorOutcomeMeasure_posteriorKernel, setIntegral_map
    (f := fun w : 𝓧 × ℙ ℂ (ι → ℂ) ↦ pureState w.2 i j) (hB.prod .univ)
    (measurable_pureState.comp measurable_snd).eval_matrix.aestronglyMeasurable
    measurable_swap.aemeasurable, show Prod.swap ⁻¹' (B ×ˢ Set.univ) = Set.univ ×ˢ B by
      ext ⟨_, _⟩; simp, jointLaw_def]; simp only [Prod.snd_swap]
  rw [Measure.setIntegral_compProd (f := fun z : ℙ ℂ (ι → ℂ) × 𝓧 ↦ pureState z.1 i j) .univ hB
    (integrable_densityMatrix_entry (measurable_pureState.comp measurable_fst)
      (fun _ ↦ pureState_isDensityMatrix _) i j).integrableOn]
  simp [Complex.real_smul, Measure.real_def, Measure.restrict_univ]
private lemma ae_posteriorPredictiveMatrix_map_eq (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    (g : Matrix.unitaryGroup ι ℂ) (e : 𝓧 ≃ᵐ 𝓧)
    (hcov : ∀ φ, (outcomeKernel n M φ).map e = outcomeKernel n M (unitaryRaySmul g φ))
    (hmap_p : (priorOutcomeMeasure n M).map e = priorOutcomeMeasure n M) :
    ∀ᵐ x ∂priorOutcomeMeasure n M, posteriorPredictiveMatrix n M (e x) =
      (g : Matrix ι ι ℂ) * posteriorPredictiveMatrix n M x * (g : Matrix ι ι ℂ)ᴴ := by
  let U : Matrix ι ι ℂ := g; let pm := posteriorPredictiveMatrix n M
  let μ := priorOutcomeMeasure n M
  have hm_ker (S : Set 𝓧) (hS : MeasurableSet S) (a b : ι) :
      Measurable fun φ ↦ ((outcomeKernel n M φ).real S : ℂ) * pureState φ a b :=
    (Complex.continuous_ofReal.measurable.comp
      ((outcomeKernel n M).measurable_coe hS).ennreal_toReal).mul measurable_pureState.eval_matrix
  have hentry (i j : ι) : (fun x ↦ pm (e x) i j) =ᵐ[μ] fun x ↦ (U * pm x * Uᴴ) i j := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
      ((hmap_p.symm ▸ pm_int n M (ν := priorOutcomeMeasure n M) i j).comp_measurable e.measurable)
      (integrable_densityMatrix_entry (((continuous_const.mul continuous_id).mul
        continuous_const).measurable.comp (pm_meas n M)) (fun x ↦
          (posteriorPredictiveMatrix_isDensityMatrix n M x).conj_of_conjTranspose_mul_self
            (Unitary.coe_star_mul_self g)) i j) fun B hB _ ↦ ?_
    let C := e.symm ⁻¹' B; have hC := e.symm.measurable hB
    have hpre : e ⁻¹' C = B := by ext; simp [C]
    conv_lhs => rw [← hpre, ← setIntegral_map hC (pm_meas n M).eval_matrix.aestronglyMeasurable
      e.measurable.aemeasurable, hmap_p, setIntegral_posteriorPredictiveMatrix_entry n M hC i j,
      ← map_unitaryRaySmul_haarPureStateMeasure g, integral_map
        (measurable_unitaryRaySmul_const g).aemeasurable (hm_ker C hC i j).aestronglyMeasurable]
    rw [← matrixExpectation_apply (μ.restrict B) (F := fun x ↦ U * pm x * Uᴴ),
      ← mul_matrixExpectation_mul (fun a b ↦ (pm_int n M a b).integrableOn) U Uᴴ,
      show matrixExpectation (μ.restrict B) pm = matrixExpectation (haarPureStateMeasure (ι := ι))
        fun φ ↦ ((outcomeKernel n M φ).real B : ℂ) • pureState φ by
          ext a b; simpa [matrixExpectation_apply] using
            setIntegral_posteriorPredictiveMatrix_entry n M hB a b,
      mul_matrixExpectation_mul (F := fun φ ↦ ((outcomeKernel n M φ).real B : ℂ) • pureState φ)
        (fun a b ↦ .of_bound (by simpa [Matrix.smul_apply] using
          (hm_ker B hB a b).aestronglyMeasurable) 2 (.of_forall fun φ ↦ by
          rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg measureReal_nonneg]
          exact (mul_le_of_le_one_left (norm_nonneg _) measureReal_le_one).trans
            (densityMatrix_entry_norm_le_two (pureState_isDensityMatrix φ) a b))) U Uᴴ,
      matrixExpectation_apply]
    refine integral_congr_ae (.of_forall fun φ ↦ ?_)
    dsimp only; rw [← hcov φ, Measure.real_def, Measure.map_apply e.measurable hC, hpre,
      ← Measure.real_def, pureState_unitaryRaySmul]; simp [U]
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hentry i j] with x hx
  ext i j; exact hx i j
private lemma map_priorOutcomeMeasure_eq (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    (g : Matrix.unitaryGroup ι ℂ) {act : 𝓧 → 𝓧} (hm : Measurable act) (hcov : ∀ φ : ℙ ℂ (ι → ℂ),
      (outcomeKernel n M φ).map act = outcomeKernel n M (unitaryRaySmul g φ)) :
    (priorOutcomeMeasure n M).map act = priorOutcomeMeasure n M := by
  ext B hB; rw [Measure.map_apply hm hB, priorOutcomeMeasure_apply n M (hm hB),
    priorOutcomeMeasure_apply n M hB, show (fun φ ↦ outcomeKernel n M φ (act ⁻¹' B)) =
      fun φ ↦ outcomeKernel n M (unitaryRaySmul g φ) B from funext fun φ ↦ by
        rw [← Measure.map_apply hm hB, hcov φ], ← lintegral_map
      ((outcomeKernel n M).measurable_coe hB) (measurable_unitaryRaySmul_const g),
    map_unitaryRaySmul_haarPureStateMeasure]
end
end Helpers
section Covariance
variable {ι 𝓧 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝓧]
omit [MeasurableSpace 𝓧] in
private lemma smul_image_eq_preimage [MulAction (Matrix.unitaryGroup ι ℂ) 𝓧]
    (g : Matrix.unitaryGroup ι ℂ) (B : Set 𝓧) :
    (fun x : 𝓧 ↦ g • x) '' B = (fun x : 𝓧 ↦ g⁻¹ • x) ⁻¹' B := by
  ext x; exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun hx ↦ ⟨g⁻¹ • x, hx, by simp⟩⟩
/-- The `n`-fold tensor unitary matrix `U_g^{\otimes n}` acting on `Fin n → ι`. -/
def nCopyUnitary (n : ℕ) (g : Matrix.unitaryGroup ι ℂ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  Matrix.piKronecker fun _ : Fin n ↦ (g : Matrix ι ι ℂ)
theorem nCopyUnitary_def (n : ℕ) (g : Matrix.unitaryGroup ι ℂ) :
    nCopyUnitary n g = Matrix.piKronecker fun _ : Fin n ↦ (g : Matrix ι ι ℂ) := by rfl
/-- A POVM `M` on `𝓧` is covariant under `U(ι)` if preimages satisfy
`M ((g • ·)⁻¹ B) = (U_g^{\otimes n})ᴴ * M(B) * U_g^{\otimes n}` for every measurable `B`. -/
def IsCovariantPOVM (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) [SMul (Matrix.unitaryGroup ι ℂ) 𝓧] : Prop :=
  ∀ (g : Matrix.unitaryGroup ι ℂ) {B : Set 𝓧}, MeasurableSet B →
    M ((fun x ↦ g • x) ⁻¹' B) = (nCopyUnitary n g)ᴴ * M B * nCopyUnitary n g
theorem isCovariantPOVM_def (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) [SMul (Matrix.unitaryGroup ι ℂ) 𝓧] :
    IsCovariantPOVM n M ↔ ∀ (g : Matrix.unitaryGroup ι ℂ) {B : Set 𝓧}, MeasurableSet B →
      M ((fun x ↦ g • x) ⁻¹' B) = (nCopyUnitary n g)ᴴ * M B * nCopyUnitary n g := Iff.rfl
theorem IsCovariantPOVM.image_eq {n : ℕ} {M : POVM 𝓧 (Fin n → ι)}
    [MulAction (Matrix.unitaryGroup ι ℂ) 𝓧] (hcov : IsCovariantPOVM n M)
    (g : Matrix.unitaryGroup ι ℂ) {B : Set 𝓧} (hB : MeasurableSet B) :
    M ((fun x ↦ g • x) '' B) = nCopyUnitary n g * M B * (nCopyUnitary n g)ᴴ := by
  rw [smul_image_eq_preimage, hcov g⁻¹ hB, show nCopyUnitary n g⁻¹ = (nCopyUnitary n g)ᴴ by
    simp only [nCopyUnitary_def, Matrix.piKronecker_conjTranspose]; rfl,
    conjTranspose_conjTranspose]
/-- Observation-model covariance `p_M(d(gx) | gψ) = p_M(dx | ψ)`
(`main.tex` `eq:covariant_observation_model_expected_decision`). -/
def IsCovariantObservationModel (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    [SMul (Matrix.unitaryGroup ι ℂ) 𝓧] : Prop :=
  ∀ (g : Matrix.unitaryGroup ι ℂ) (φ : ℙ ℂ (ι → ℂ)),
    (outcomeKernel n M φ).map (fun x ↦ g • x) = outcomeKernel n M (unitaryRaySmul g φ)
theorem isCovariantObservationModel_def (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    [SMul (Matrix.unitaryGroup ι ℂ) 𝓧] :
    IsCovariantObservationModel n M ↔ ∀ (g : Matrix.unitaryGroup ι ℂ) (φ : ℙ ℂ (ι → ℂ)),
      (outcomeKernel n M φ).map (fun x ↦ g • x) = outcomeKernel n M (unitaryRaySmul g φ) := Iff.rfl
theorem IsCovariantPOVM.isCovariantObservationModel {n : ℕ} {M : POVM 𝓧 (Fin n → ι)}
    [SMul (Matrix.unitaryGroup ι ℂ) 𝓧] (hcov : IsCovariantPOVM n M)
    (hact : ∀ g : Matrix.unitaryGroup ι ℂ, Measurable (fun x : 𝓧 ↦ g • x)) :
    IsCovariantObservationModel n M := fun g φ ↦ by
  ext B hB
  rw [Measure.map_apply (hact g) hB, outcomeKernel_apply_set _ _ _ (hact g hB),
    outcomeKernel_apply_set _ _ _ hB, hcov g hB, nCopyPureState_unitaryRaySmul, nCopyUnitary_def]
  congr 2; set P := Matrix.piKronecker fun _ : Fin n ↦ (g : Matrix ι ι ℂ)
  rw [show nCopyPureState n φ * (Pᴴ * M B * P) = (nCopyPureState n φ * (Pᴴ * M B)) * P by
    simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
theorem IsCovariantObservationModel.apply_set {n : ℕ} {M : POVM 𝓧 (Fin n → ι)}
    [MulAction (Matrix.unitaryGroup ι ℂ) 𝓧] (hcov : IsCovariantObservationModel n M)
    (hact : ∀ g : Matrix.unitaryGroup ι ℂ, Measurable (fun x : 𝓧 ↦ g • x))
    (g : Matrix.unitaryGroup ι ℂ) (φ : ℙ ℂ (ι → ℂ)) {B : Set 𝓧} (hB : MeasurableSet B) :
    outcomeKernel n M (unitaryRaySmul g φ) ((fun x ↦ g • x) '' B) = outcomeKernel n M φ B := by
  rw [← hcov g φ, Measure.map_apply (hact g) (smul_image_eq_preimage g B ▸ hact g⁻¹ hB),
    Set.preimage_image_eq B fun _ _ h ↦ by simpa using congrArg (g⁻¹ • ·) h]
/-- Pointwise covariance `σ(gx) = U_g σ(x) U_g†` of a state-valued decision rule
(`main.tex` `eq:pointwise_covariant_decision_rule`). -/
def IsPointwiseCovariantState [SMul (Matrix.unitaryGroup ι ℂ) 𝓧] (σ : 𝓧 → DensityState ι) :
    Prop :=
  ∀ (g : Matrix.unitaryGroup ι ℂ) (x : 𝓧), σ (g • x) = unitaryDensitySmul g (σ x)
omit [MeasurableSpace 𝓧] in
theorem isPointwiseCovariantState_def [SMul (Matrix.unitaryGroup ι ℂ) 𝓧]
    (σ : 𝓧 → DensityState ι) :
    IsPointwiseCovariantState σ ↔ ∀ (g : Matrix.unitaryGroup ι ℂ) (x : 𝓧),
      σ (g • x) = unitaryDensitySmul g (σ x) := Iff.rfl
/-- Input-fixed expected announced state `E_{X | ψ}[σ(X)]`
(`main.tex` `eq:expected_announced_state_fixed_input`). -/
def expectedAnnouncedState (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    (σ : 𝓧 → DensityState ι) (hσ : Measurable σ) (ψ : ℙ ℂ (ι → ℂ)) : DensityState ι :=
  densityExpectation (outcomeKernel n M ψ) σ hσ
theorem expectedAnnouncedState_def (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    (σ : 𝓧 → DensityState ι) (hσ : Measurable σ) (ψ : ℙ ℂ (ι → ℂ)) :
    expectedAnnouncedState n M σ hσ ψ = densityExpectation (outcomeKernel n M ψ) σ hσ := by rfl
/-- Covariance of the input-fixed expected announced state
(`main.tex` `eq:expected_decision_covariance_proof`). -/
theorem expectedAnnouncedState_unitaryRaySmul {n : ℕ} {M : POVM 𝓧 (Fin n → ι)}
    [SMul (Matrix.unitaryGroup ι ℂ) 𝓧] (hcov : IsCovariantObservationModel n M)
    (hact : ∀ g : Matrix.unitaryGroup ι ℂ, Measurable (fun x : 𝓧 ↦ g • x))
    {σ : 𝓧 → DensityState ι} (hσ : Measurable σ) (hσ_cov : IsPointwiseCovariantState σ)
    (g : Matrix.unitaryGroup ι ℂ) (ψ : ℙ ℂ (ι → ℂ)) :
    expectedAnnouncedState n M σ hσ (unitaryRaySmul g ψ) =
      unitaryDensitySmul g (expectedAnnouncedState n M σ hσ ψ) := by
  ext i j; simp only [expectedAnnouncedState_def, coe_densityExpectation, coe_unitaryDensitySmul]
  have hσm : Measurable (fun a ↦ (σ a : Matrix ι ι ℂ)) := measurable_subtype_coe.comp hσ
  rw [mul_matrixExpectation_mul (integrable_densityMatrix_entry (μ := outcomeKernel n M ψ)
      hσm fun x ↦ (σ x).2), matrixExpectation_apply, matrixExpectation_apply, ← hcov g ψ,
    integral_map (f := fun x ↦ (σ x : Matrix ι ι ℂ) i j) (hact g).aemeasurable
      hσm.eval_matrix.aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [hσ_cov g x, coe_unitaryDensitySmul])
/-- For every measurement `M` and every pure ray `φ`,
`outcomeKernel n M φ ≪ priorOutcomeMeasure n M`. -/
theorem outcomeKernel_absolutelyContinuous_priorOutcomeMeasure [Nonempty ι] (n : ℕ)
    (M : POVM 𝓧 (Fin n → ι)) (φ : ℙ ℂ (ι → ℂ)) :
    outcomeKernel n M φ ≪ priorOutcomeMeasure n M := by
  rw [Measure.AbsolutelyContinuous]; intro B hp0
  obtain ⟨C, hCB, hCm, hC0⟩ := exists_measurable_superset_of_null hp0
  refine measure_mono_null hCB ?_; by_contra hne
  rw [priorOutcomeMeasure_apply n M hCm,
    lintegral_eq_zero_iff ((outcomeKernel n M).measurable_coe hCm)] at hC0
  let S : Set (ℙ ℂ (ι → ℂ)) := {ψ | 0 < RCLike.re (nCopyPureState n ψ * M C).trace}
  have hpos : φ ∈ S := lt_of_not_ge fun hle ↦ hne <| by
    rw [outcomeKernel_apply_set n M φ hCm, ENNReal.ofReal_of_nonpos hle]
  have horb : Continuous (fun g : Matrix.unitaryGroup ι ℂ ↦ unitaryRaySmul g φ) :=
    continuous_unitaryRaySmul.comp (continuous_id.prodMk continuous_const)
  have hS : IsOpen S := isOpen_lt continuous_const (RCLike.continuous_re.comp
    (Continuous.matrix_trace ((continuous_nCopyPureState n).mul continuous_const)))
  have hU_pos : 0 < haarPureStateMeasure (ι := ι) S := by
    rw [haarPureStateMeasure_eq_map φ, Measure.map_apply horb.measurable hS.measurableSet]
    exact (hS.preimage horb).measure_pos _ ⟨1, by simpa [S, unitaryRaySmul_one] using hpos⟩
  exact hU_pos.ne' (measure_mono_null (show S ⊆ {ψ | outcomeKernel n M ψ C ≠ 0} from
    fun ψ hψ h0 ↦ not_le_of_gt hψ (by
      rwa [outcomeKernel_apply_set n M ψ hCm, ENNReal.ofReal_eq_zero] at h0)) (ae_iff.mp hC0))
theorem map_priorOutcomeMeasure_of_covariant [Nonempty ι] {n : ℕ} {M : POVM 𝓧 (Fin n → ι)}
    [SMul (Matrix.unitaryGroup ι ℂ) 𝓧] (hcov : IsCovariantObservationModel n M)
    (hact : ∀ g : Matrix.unitaryGroup ι ℂ, Measurable (fun x : 𝓧 ↦ g • x))
    (g : Matrix.unitaryGroup ι ℂ) :
    (priorOutcomeMeasure n M).map (fun x ↦ g • x) = priorOutcomeMeasure n M :=
  map_priorOutcomeMeasure_eq n M g (hact g) (hcov g)
/-- Pointwise covariance `ρ_M(gx) = U_g ρ_M(x) U_g†` holding `p_M`-a.e. for a covariant
observation model (`main.tex` `eq:posterior_state_pointwise_covariance`). -/
theorem ae_posteriorPredictiveMatrix_smul [Nonempty ι] {n : ℕ} {M : POVM 𝓧 (Fin n → ι)}
    [MulAction (Matrix.unitaryGroup ι ℂ) 𝓧] (hcov : IsCovariantObservationModel n M)
    (hact : ∀ g : Matrix.unitaryGroup ι ℂ, Measurable (fun x : 𝓧 ↦ g • x))
    (g : Matrix.unitaryGroup ι ℂ) :
    ∀ᵐ x ∂priorOutcomeMeasure n M, posteriorPredictiveMatrix n M (g • x) =
      (g : Matrix ι ι ℂ) * posteriorPredictiveMatrix n M x * (g : Matrix ι ι ℂ)ᴴ :=
  ae_posteriorPredictiveMatrix_map_eq n M g
    ⟨⟨(g • ·), (g⁻¹ • ·), fun x ↦ by simp, fun x ↦ by simp⟩, hact g, hact g⁻¹⟩
    (hcov g) (map_priorOutcomeMeasure_of_covariant hcov hact g)
theorem ae_posteriorPredictiveState_smul [Nonempty ι] {n : ℕ} {M : POVM 𝓧 (Fin n → ι)}
    [MulAction (Matrix.unitaryGroup ι ℂ) 𝓧] (hcov : IsCovariantObservationModel n M)
    (hact : ∀ g : Matrix.unitaryGroup ι ℂ, Measurable (fun x : 𝓧 ↦ g • x))
    (g : Matrix.unitaryGroup ι ℂ) :
    ∀ᵐ x ∂priorOutcomeMeasure n M, posteriorPredictiveState n M (g • x) =
      unitaryDensitySmul g (posteriorPredictiveState n M x) :=
  (ae_posteriorPredictiveMatrix_smul hcov hact g).mono fun _ hx ↦ Subtype.ext
    (by simpa only [coe_posteriorPredictiveState, coe_unitaryDensitySmul] using hx)
end Covariance

/-! ### 2. Ray-stabilizer Schur lemma and expected covariant decision -/

section RayStabilizerSchur
private lemma posSemidef_one_sub_pureState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : ℙ ℂ (ι → ℂ)) : (1 - pureState ψ).PosSemidef :=
  (show (1 - pureState ψ)ᴴ * (1 - pureState ψ) = 1 - pureState ψ by
    simp [(pureState_isHermitian ψ).eq, mul_sub, sub_mul]) ▸ posSemidef_conjTranspose_mul_self _
private lemma re_trace_pureState_mul_mem_Icc {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ}
    (hA : A.IsDensityMatrix) (ψ : ℙ ℂ (ι → ℂ)) :
    0 ≤ RCLike.re (pureState ψ * A).trace ∧ RCLike.re (pureState ψ * A).trace ≤ 1 := by
  classical
  have h := re_trace_mul_posSemidef_nonneg (posSemidef_one_sub_pureState ψ) hA.posSemidef
  simp only [sub_mul, trace_sub, one_mul, hA.trace, map_sub, RCLike.one_re] at h
  exact ⟨re_trace_mul_posSemidef_nonneg (pureState_posSemidef ψ) hA.posSemidef, by linarith⟩
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [Fintype ι] in
private lemma swapPerm_conjTranspose (i j : ι) :
    ((Equiv.swap i j).toPEquiv.toMatrix : Matrix ι ι ℂ)ᴴ = (Equiv.swap i j).toPEquiv.toMatrix := by
  nth_rw 2 [← Equiv.symm_swap i j]; rw [Equiv.toPEquiv_symm, PEquiv.toMatrix_symm]
  ext a b; simp [PEquiv.toMatrix_apply]
private def pureBasisRay (i₀ : ι) : ℙ ℂ (ι → ℂ) :=
  Projectivization.mk ℂ (Pi.single i₀ (1 : ℂ)) fun h ↦ by simpa using congrFun h i₀
private lemma pureState_pureBasisRay (i₀ : ι) :
    pureState (pureBasisRay i₀) = diagonal fun k ↦ if k = i₀ then (1 : ℂ) else 0 := by
  rw [pureBasisRay, pureState_mk]; ext a b
  simp [TauCeti.rankOneHermitianProjector_apply, dotProduct, Pi.single_apply, diagonal_apply]
  split_ifs <;> simp_all
private lemma unitary_conj_diag_depolarizing {g : Matrix.unitaryGroup ι ℂ} {i₀ : ι}
    {ψ : ℙ ℂ (ι → ℂ)} (hg : unitaryRaySmul g (pureBasisRay i₀) = ψ) (r b : ℝ) :
    (g : Matrix ι ι ℂ) * (diagonal fun k ↦ ((if k = i₀ then r else b : ℝ) : ℂ)) *
      (g : Matrix ι ι ℂ)ᴴ = (r : ℂ) • pureState ψ + (b : ℂ) • (1 - pureState ψ) := by
  have hψ : pureState ψ = (g : Matrix ι ι ℂ) * pureState (pureBasisRay i₀) *
      (g : Matrix ι ι ℂ)ᴴ := by rw [← hg, pureState_unitaryRaySmul]
  have hg_mul : (g : Matrix ι ι ℂ) * (g : Matrix ι ι ℂ)ᴴ = 1 := Unitary.coe_mul_star_self g
  rw [show diagonal (fun k ↦ ((if k = i₀ then r else b : ℝ) : ℂ)) = (r : ℂ) •
      pureState (pureBasisRay i₀) + (b : ℂ) • (1 - pureState (pureBasisRay i₀)) from by
    rw [pureState_pureBasisRay]; ext a c; rcases eq_or_ne a c with rfl | hac <;>
      [by_cases ha : a = i₀; skip] <;> simp [*], mul_add, add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, ← hψ, mul_sub, sub_mul, mul_one, hg_mul,
    ← hψ]
/-- **Ray-stabilizer Schur lemma**: any Hermitian trace-one matrix `A` commuting with the unitary
stabilizer of a ray `ψ` has the two equivalent depolarizing forms in dimension `d ≥ 2`. -/
theorem eq_depolarizing_of_unitaryRaySmul_stabilizer [Nonempty ι] (hd : 2 ≤ Fintype.card ι)
    {A : Matrix ι ι ℂ} (hA_herm : A.IsHermitian) (hA_tr : A.trace = 1) (ψ : ℙ ℂ (ι → ℂ))
    (hstab : ∀ h : Matrix.unitaryGroup ι ℂ, unitaryRaySmul h ψ = ψ →
      (h : Matrix ι ι ℂ) * A * (h : Matrix ι ι ℂ)ᴴ = A) :
    let τ := RCLike.re (pureState ψ * A).trace
    let β := (Fintype.card ι : ℝ) * (1 - τ) / ((Fintype.card ι : ℝ) - 1)
    let α := 1 - β
    A = (τ : ℂ) • pureState ψ +
        (((1 - τ) / ((Fintype.card ι : ℝ) - 1) : ℝ) : ℂ) • (1 - pureState ψ) ∧
      A = (α : ℂ) • pureState ψ +
        (β : ℂ) • (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) ∧
      α + β = 1 ∧ τ = α + β / (Fintype.card ι : ℝ) := by
  have hd1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    linarith [show (2 : ℝ) ≤ Fintype.card ι from Nat.cast_le.mpr hd]
  have hd0 : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  obtain ⟨i₀⟩ := ‹Nonempty ι›; let φ₀ := pureBasisRay i₀; have hφ₀ := pureState_pureBasisRay i₀
  obtain ⟨g, hg⟩ := exists_unitaryRaySmul_eq φ₀ ψ; let U : Matrix ι ι ℂ := g
  have hU_star : Uᴴ * U = 1 := Unitary.coe_star_mul_self g
  have hU_mul : U * Uᴴ = 1 := Unitary.coe_mul_star_self g
  let B : Matrix ι ι ℂ := Uᴴ * A * U
  have hA_rec : A = U * B * Uᴴ := (conj_cancel_of_mul_self hU_mul A).symm
  have hB_herm : B.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hA_herm.eq, ← Matrix.mul_assoc]
  have hcomm_B (k : Matrix.unitaryGroup ι ℂ) (hk : unitaryRaySmul k φ₀ = φ₀) :
      (k : Matrix ι ι ℂ) * B = B * k := by
    let G := g * k * g⁻¹
    have hc : (k : Matrix ι ι ℂ) * B * (k : Matrix ι ι ℂ)ᴴ = B := by
      rw [show (k : Matrix ι ι ℂ) * B * (k : Matrix ι ι ℂ)ᴴ =
          Uᴴ * ((G : Matrix ι ι ℂ) * A * (G : Matrix ι ι ℂ)ᴴ) * U by
        simp only [B, show (G : Matrix ι ι ℂ) = U * k * Uᴴ from rfl, conjTranspose_mul,
          conjTranspose_conjTranspose, Matrix.mul_assoc, hU_star, mul_one]
        simp only [← Matrix.mul_assoc, hU_star, one_mul], hstab G (by
          rw [← hg, unitaryRaySmul_mul, unitaryRaySmul_mul, unitaryRaySmul_inv_self, hk])]
    rw [← mul_one ((k : Matrix ι ι ℂ) * B), ← Unitary.coe_star_mul_self k, star_eq_conjTranspose,
      ← Matrix.mul_assoc ((k : Matrix ι ι ℂ) * B), hc]
  have hoff (i j : ι) (hij : i ≠ j) : B i j = 0 := by
    let D : Matrix.unitaryGroup ι ℂ := ⟨diagonal fun x ↦ if x = i then (-1 : ℂ) else 1, by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
        diagonal_mul_diagonal]
      ext a b; rcases eq_or_ne a b with rfl | hab <;> [by_cases ha : a = i; skip] <;> simp [*]⟩
    have hD_stab : unitaryRaySmul D φ₀ = φ₀ := pureState_injective (by
      rw [pureState_unitaryRaySmul, hφ₀, show (D : Matrix ι ι ℂ)ᴴ = D from by
        rw [diagonal_conjTranspose]; congr 1; ext x; by_cases hx : x = i <;> simp [hx]]
      simp only [D, diagonal_mul_diagonal]; congr 1; ext k
      rcases eq_or_ne k i₀ with rfl | _ <;> rcases eq_or_ne k i with rfl | _ <;> simp [*])
    have hD := congrFun (congrFun (hcomm_B D hD_stab) i) j
    simp only [D, diagonal_mul, mul_diagonal, ↓reduceIte, neg_one_mul, hij.symm, mul_one] at hD
    exact (mul_eq_zero.mp (by linear_combination -hD : (2 : ℂ) * B i j = 0)).resolve_left
      two_ne_zero
  have hdiag (i j : ι) (hi : i ≠ i₀) (hj : j ≠ i₀) : B j j = B i i := by
    let P : Matrix.unitaryGroup ι ℂ := ⟨(Equiv.swap i j).toPEquiv.toMatrix, by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, swapPerm_conjTranspose]; nth_rw 1
        [← Equiv.symm_swap i j]; rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans,
        Equiv.symm_trans_self, Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]⟩
    have hP_stab : unitaryRaySmul P φ₀ = φ₀ := pureState_injective (by
      rw [pureState_unitaryRaySmul, hφ₀, swapPerm_conjTranspose, PEquiv.toMatrix_toPEquiv_mul,
        PEquiv.mul_toMatrix_toPEquiv]
      ext a b; rcases eq_or_ne a b with rfl | hab
      · simp [submatrix_apply, show Equiv.swap i j a = i₀ ↔ a = i₀ from by
          nth_rw 1 [← Equiv.swap_apply_of_ne_of_ne hi.symm hj.symm]
          exact (Equiv.swap i j).injective.eq_iff]
      · simp [submatrix_apply, diagonal_apply_ne _ ((Equiv.swap i j).injective.ne hab),
          diagonal_apply_ne _ hab])
    simpa only [P, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, submatrix_apply,
      id_eq, Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right] using
      congrFun (congrFun (hcomm_B P hP_stab) i) j
  have hτ_eq : (pureState ψ * A).trace = B i₀ i₀ := by
    rw [← hg, pureState_unitaryRaySmul, hA_rec, show U * pureState φ₀ * Uᴴ * (U * B * Uᴴ) =
        U * (pureState φ₀ * (Uᴴ * U) * B) * Uᴴ by simp only [Matrix.mul_assoc],
      hU_star, mul_one, trace_conj_of_conjTranspose_mul_self hU_star, hφ₀, trace,
      Finset.sum_eq_single i₀] <;> simp +contextual
  let τ := RCLike.re (pureState ψ * A).trace
  have hB_i₀ : B i₀ i₀ = (τ : ℂ) := Complex.ext (by simp [τ, hτ_eq])
    (Complex.conj_eq_iff_im.mp (by simpa using hB_herm.apply i₀ i₀))
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨j₀, hj₀⟩ := exists_ne i₀; let b := (B j₀ j₀).re
  have hB_off (i : ι) (hi : i ≠ i₀) : B i i = (b : ℂ) := (hdiag j₀ i hj₀ hi).symm ▸
    Complex.ext rfl (Complex.conj_eq_iff_im.mp (by simpa using hB_herm.apply j₀ j₀))
  have hB_diag : B = diagonal fun k ↦ ((if k = i₀ then τ else b : ℝ) : ℂ) := by
    ext i j; by_cases hij : i = j
    · subst hij; by_cases hi : i = i₀ <;> simp [hB_i₀, hB_off, hi]
    · simp [hoff i j hij, hij]
  have hb_eq : b = (1 - τ) / ((Fintype.card ι : ℝ) - 1) := by
    have hre := congrArg Complex.re <| (by rw [trace_mul_cycle, hU_mul, one_mul, hA_tr] :
        B.trace = 1) ▸ show B.trace = (τ : ℂ) + ((Fintype.card ι : ℂ) - 1) * b by
      rw [hB_diag, trace_diagonal, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      simp only [↓reduceIte, Finset.sum_congr rfl fun x hx ↦
          congrArg Complex.ofReal (ite_eq_right_iff.mpr fun h ↦ absurd h
            (Finset.mem_erase.mp hx).1), Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ Fintype.card ι), Nat.cast_one]
    simp only [Complex.one_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.sub_re,
      Complex.natCast_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
    field_simp [hd1]; linarith
  have hA1 : A = (τ : ℂ) • pureState ψ +
      (((1 - τ) / ((Fintype.card ι : ℝ) - 1) : ℝ) : ℂ) • (1 - pureState ψ) := by
    rw [hA_rec, hB_diag, hb_eq, unitary_conj_diag_depolarizing hg]
  let β := (Fintype.card ι : ℝ) * (1 - τ) / ((Fintype.card ι : ℝ) - 1); let α := 1 - β
  refine ⟨hA1, ?_, sub_add_cancel 1 β, by field_simp [hd1, hd0]; ring⟩
  conv_lhs => rw [hA1]
  rw [smul_smul, ← Complex.ofReal_mul, show β * (Fintype.card ι : ℝ)⁻¹ =
      (1 - τ) / ((Fintype.card ι : ℝ) - 1) by dsimp [β]; field_simp [hd1, hd0],
    smul_sub, ← add_sub_assoc, add_sub_right_comm, ← sub_smul, ← Complex.ofReal_sub,
    show τ - (1 - τ) / ((Fintype.card ι : ℝ) - 1) = α by dsimp [α, β]; field_simp [hd1]; ring]
/-- **Lemma (Depolarizing form of the expected decision)**
(`lem:depolarizing_form_expectation_general`): for any covariant observation model and pointwise
covariant decision rule `σ`, the input-fixed expected announced state has the ray-independent
depolarizing representations. -/
theorem lem_depolarizing_form_expectation_general {𝓧 : Type*} [Nonempty ι]
    (hd : 2 ≤ Fintype.card ι) [MeasurableSpace 𝓧] [SMul (Matrix.unitaryGroup ι ℂ) 𝓧] {n : ℕ}
    {M : POVM 𝓧 (Fin n → ι)} (hcov : IsCovariantObservationModel n M)
    (hact : ∀ g : Matrix.unitaryGroup ι ℂ, Measurable (fun x : 𝓧 ↦ g • x))
    {σ : 𝓧 → DensityState ι} (hσ : Measurable σ) (hσ_cov : IsPointwiseCovariantState σ) :
    ∃ τ α β : ℝ, 0 ≤ τ ∧ τ ≤ 1 ∧ α + β = 1 ∧ τ = α + β / (Fintype.card ι : ℝ) ∧
      ∀ ψ : ℙ ℂ (ι → ℂ),
        τ = RCLike.re (pureState ψ * (expectedAnnouncedState n M σ hσ ψ : Matrix ι ι ℂ)).trace ∧
        (expectedAnnouncedState n M σ hσ ψ : Matrix ι ι ℂ) = (τ : ℂ) • pureState ψ +
          (((1 - τ) / ((Fintype.card ι : ℝ) - 1) : ℝ) : ℂ) • (1 - pureState ψ) ∧
        (expectedAnnouncedState n M σ hσ ψ : Matrix ι ι ℂ) = (α : ℂ) • pureState ψ +
          (β : ℂ) • (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
  let ψ₀ : ℙ ℂ (ι → ℂ) := Classical.arbitrary _
  let τ := RCLike.re (pureState ψ₀ * (expectedAnnouncedState n M σ hσ ψ₀ : Matrix ι ι ℂ)).trace
  obtain ⟨hτ0, hτ1⟩ := re_trace_pureState_mul_mem_Icc (expectedAnnouncedState n M σ hσ ψ₀).2 ψ₀
  have hstab (ψ) : ∀ h : Matrix.unitaryGroup ι ℂ, unitaryRaySmul h ψ = ψ →
      (h : Matrix ι ι ℂ) * (expectedAnnouncedState n M σ hσ ψ : Matrix ι ι ℂ) *
        (h : Matrix ι ι ℂ)ᴴ = expectedAnnouncedState n M σ hσ ψ := fun h hh ↦ by
    rw [← coe_unitaryDensitySmul, ← expectedAnnouncedState_unitaryRaySmul hcov hact hσ hσ_cov h ψ,
      hh]
  have h₀ := eq_depolarizing_of_unitaryRaySmul_stabilizer hd
    (expectedAnnouncedState n M σ hσ ψ₀).2.isHermitian
    (expectedAnnouncedState n M σ hσ ψ₀).2.trace ψ₀ (hstab ψ₀)
  refine ⟨τ, _, _, hτ0, hτ1, h₀.2.2.1, h₀.2.2.2, fun ψ ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_unitaryRaySmul_eq ψ₀ ψ
  have hτ_ψ : RCLike.re (pureState ψ *
      (expectedAnnouncedState n M σ hσ ψ : Matrix ι ι ℂ)).trace = τ := by
    rw [← hg, expectedAnnouncedState_unitaryRaySmul hcov hact hσ hσ_cov g ψ₀,
      coe_unitaryDensitySmul, pureState_unitaryRaySmul, trace_unitary_conj_mul]
  have hψ := eq_depolarizing_of_unitaryRaySmul_stabilizer hd
    (expectedAnnouncedState n M σ hσ ψ).2.isHermitian
    (expectedAnnouncedState n M σ hσ ψ).2.trace ψ (hstab ψ)
  rw [hτ_ψ] at hψ; exact ⟨hτ_ψ.symm, hψ.1, hψ.2.1⟩
end RayStabilizerSchur

/-! ### 3. Equivariant coarse-graining risk increase and relative-entropy gap -/

section CoarseGrainingRisk
variable {ι 𝓧 𝓨 : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
/-- Push-forward coarse-grained measurement `M_T(B) = M(T⁻¹ B)`. -/
abbrev coarseGrainedPOVM {n : ℕ} (M : POVM 𝓧 (Fin n → ι)) (T : 𝓧 → 𝓨) (hT : Measurable T) :
    POVM 𝓨 (Fin n → ι) := pushforwardPOVM M T hT
theorem setIntegral_posteriorPredictiveMatrix_preimage (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    (T : 𝓧 → 𝓨) (hT : Measurable T) {B : Set 𝓨} (hB : MeasurableSet B) (i j : ι) :
    ∫ x in T ⁻¹' B, posteriorPredictiveMatrix n M x i j ∂priorOutcomeMeasure n M =
      ∫ x in T ⁻¹' B, posteriorPredictiveMatrix n (pushforwardPOVM M T hT) (T x) i j
        ∂priorOutcomeMeasure n M := by
  let M_T := pushforwardPOVM M T hT
  have hs : ∫ x in T ⁻¹' B, posteriorPredictiveMatrix n M_T (T x) i j ∂priorOutcomeMeasure n M =
      ∫ y in B, posteriorPredictiveMatrix n M_T y i j ∂priorOutcomeMeasure n M_T := by
    rw [priorOutcomeMeasure_pushforwardPOVM, setIntegral_map hB
      (pm_meas n M_T).eval_matrix.aestronglyMeasurable hT.aemeasurable]
  rw [setIntegral_posteriorPredictiveMatrix_entry n M (hT hB) i j, hs,
    setIntegral_posteriorPredictiveMatrix_entry n M_T hB i j]
  exact integral_congr_ae (.of_forall fun φ ↦ by
    dsimp only; rw [outcomeKernel_pushforwardPOVM, Kernel.map_apply _ hT]
    simp only [Measure.real_def, Measure.map_apply hT hB])
/-- Entrywise conditional-expectation representation
`ρ_{M_T}(T x) = E[ρ_M(X) | σ(T)]`
(`main.tex` `eq:coarse_posterior_state_conditional_expectation`). -/
theorem posteriorPredictiveMatrix_coarse_ae_eq_condExp (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    (T : 𝓧 → 𝓨) (hT : Measurable T) (i j : ι) :
    (fun x ↦ posteriorPredictiveMatrix n (pushforwardPOVM M T hT) (T x) i j)
      =ᵐ[priorOutcomeMeasure n M]
        (priorOutcomeMeasure n M)[fun x ↦ posteriorPredictiveMatrix n M x i j |
          MeasurableSpace.comap T ‹MeasurableSpace 𝓨›] := by
  let M_T := pushforwardPOVM M T hT
  refine ae_eq_condExp_of_forall_setIntegral_eq hT.comap_le (pm_int n M i j)
    (fun _ _ _ ↦ ((priorOutcomeMeasure_pushforwardPOVM n M T hT ▸
      pm_int n M_T (ν := priorOutcomeMeasure n M_T) i j).comp_measurable hT).integrableOn)
    (fun s hs _ ↦ let ⟨B, hB, hBs⟩ := MeasurableSpace.measurableSet_comap.mp hs
      hBs ▸ (setIntegral_posteriorPredictiveMatrix_preimage n M T hT hB i j).symm)
    ((pm_meas n M_T).eval_matrix.comp (measurable_iff_comap_le.mpr le_rfl)).aestronglyMeasurable
private lemma integral_re_trace_pm_mul_eq_coarse (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    (T : 𝓧 → 𝓨) (hT : Measurable T) {F : 𝓨 → Matrix ι ι ℂ} (hF : Measurable F)
    {C : ℝ} (hF_bd : ∀ y i j, ‖F y i j‖ ≤ C) :
    ∫ x, RCLike.re (posteriorPredictiveMatrix n M x * F (T x)).trace ∂priorOutcomeMeasure n M =
      ∫ x, RCLike.re (posteriorPredictiveMatrix n (pushforwardPOVM M T hT) (T x) *
        F (T x)).trace ∂priorOutcomeMeasure n M := by
  let M_T := pushforwardPOVM M T hT
  have hbd (z : ℙ ℂ (ι → ℂ)) := densityMatrix_entry_norm_le_two (pureState_isDensityMatrix z)
  have h1 := input_first_eq_output_first n M (reTr_int (measurable_pureState.comp measurable_fst)
    ((hF.comp hT).comp measurable_snd) zero_le_two (fun z ↦ hbd z.1) fun z ↦ hF_bd (T z.2))
  have h2 := input_first_eq_output_first n M_T (reTr_int (measurable_pureState.comp measurable_fst)
    (hF.comp measurable_snd) zero_le_two (fun w ↦ hbd w.1) fun w ↦ hF_bd w.2)
  dsimp only [Function.comp_def] at h1 h2
  rw [← integral_map hT.aemeasurable (reTr_meas (pm_meas n M_T) hF).aestronglyMeasurable,
    ← priorOutcomeMeasure_pushforwardPOVM n M T hT]
  change (∫ x, RCLike.re (posteriorPredictiveMatrix n M x * F (T x)).trace
      ∂priorOutcomeMeasure n M) =
    ∫ y, RCLike.re (posteriorPredictiveMatrix n M_T y * F y).trace ∂priorOutcomeMeasure n M_T
  simp_rw [← coe_posteriorPredictiveState, re_trace_posteriorPredictiveState_mul]
  rw [← h1, ← h2]; refine integral_congr_ae (.of_forall fun φ ↦ ?_)
  dsimp only; rw [outcomeKernel_pushforwardPOVM, Kernel.map_apply _ hT,
    integral_map hT.aemeasurable (reTr_meas measurable_const hF).aestronglyMeasurable]
omit [Nonempty ι] [DecidableEq ι] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨] in
private lemma isStarProjection_entry_norm_le_one {P : Matrix ι ι ℂ} (hP : IsStarProjection P)
    (i j : ι) : ‖P i j‖ ≤ 1 := by
  have hmul : Pᴴ * P = P := by
    change star P * P = P; rw [hP.isSelfAdjoint.star_eq, hP.isIdempotentElem]
  have hbd (a b : ι) : ‖P a b‖ ^ 2 ≤ ‖P b b‖ := (Finset.single_le_sum
    (f := fun l ↦ ‖P l b‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)).trans
    ((show ∑ l : ι, ‖P l b‖ ^ 2 = (P b b).re by
      simpa [Matrix.mul_apply, conjTranspose_apply, Complex.conj_mul', ← Complex.ofReal_pow] using
        congrArg Complex.re (congrFun (congrFun hmul b) b)).symm ▸ Complex.re_le_norm _)
  have hjj : ‖P j j‖ ≤ 1 := by nlinarith [hbd j j, norm_nonneg (P j j)]
  nlinarith [hbd i j, hjj, norm_nonneg (P i j)]
/-- `p_M`-a.e. kernel inclusion `ker ρ_{M_T}(T x) ⊆ ker ρ_M(x)` for any measurable statistic `T`.
-/
theorem ae_ker_le_posteriorPredictiveMatrix_coarse (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    (T : 𝓧 → 𝓨) (hT : Measurable T) :
    ∀ᵐ x ∂priorOutcomeMeasure n M,
      LinearMap.ker (posteriorPredictiveMatrix n (pushforwardPOVM M T hT) (T x)).mulVecLin ≤
        LinearMap.ker (posteriorPredictiveMatrix n M x).mulVecLin := by
  let M_T := pushforwardPOVM M T hT
  let F : 𝓨 → Matrix ι ι ℂ := fun y ↦ kerProjector (posteriorPredictiveMatrix n M_T y)
  have hF_m : Measurable F := measurable_kerProjector.comp (pm_meas n M_T)
  have hF_bd (y i j) : ‖F y i j‖ ≤ 1 :=
    isStarProjection_entry_norm_le_one kerProjector_isStarProjection i j
  have heq := integral_re_trace_pm_mul_eq_coarse n M T hT hF_m hF_bd
  rw [integral_eq_zero_of_ae (.of_forall fun x ↦ (ker_le_iff_re_trace_mul_kerProjector_eq_zero
    (posteriorPredictiveMatrix_isDensityMatrix n M_T (T x)).posSemidef
    (posteriorPredictiveMatrix_isDensityMatrix n M_T (T x)).posSemidef).mp le_rfl)] at heq
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x ↦ re_trace_mul_posSemidef_nonneg
    (posteriorPredictiveMatrix_isDensityMatrix n M x).posSemidef (kerProjector_posSemidef _))
    (reTr_int (pm_meas n M) (hF_m.comp hT) zero_le_two (pm_bd n M)
      fun x ↦ hF_bd (T x))).mp heq] with x hx
  exact (ker_le_iff_re_trace_mul_kerProjector_eq_zero
    (posteriorPredictiveMatrix_isDensityMatrix n M x).posSemidef
    (posteriorPredictiveMatrix_isDensityMatrix n M_T (T x)).posSemidef).mpr hx
private def logTruncSet (ρ : 𝓨 → Matrix ι ι ℂ) (k : ℕ) : Set 𝓨 :=
  {y : 𝓨 | ∀ i j : ι, ‖cfc Real.log (ρ y) i j‖ ≤ (k : ℝ)}
omit [Nonempty ι] in
private lemma measurableSet_logTruncSet {ρ : 𝓨 → Matrix ι ι ℂ} (hρ : Measurable ρ) (k : ℕ) :
    MeasurableSet (logTruncSet ρ k) := by
  rw [show logTruncSet ρ k = ⋂ p : ι × ι, (fun y ↦ ‖cfc Real.log (ρ y) p.1 p.2‖) ⁻¹'
    Set.Iic (k : ℝ) by ext y; simp [logTruncSet]]
  exact .iInter fun p ↦ measurableSet_Iic.preimage (measurable_cfc_log.comp hρ).eval_matrix.norm
private lemma integrable_vonNeumannEntropy_coarse (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    (T : 𝓧 → 𝓨) (hT : Measurable T) :
    Integrable (fun x ↦ (posteriorPredictiveMatrix n (pushforwardPOVM M T hT)
      (T x)).vonNeumannEntropy) (priorOutcomeMeasure n M) := by
  simpa only [← coe_posteriorPredictiveState] using (priorOutcomeMeasure_pushforwardPOVM n M T hT
    ▸ integrable_vonNeumannEntropy_posteriorPredictiveState n
      (pushforwardPOVM M T hT)).comp_measurable hT
private lemma lintegral_matrixReLoss_restrict_eq (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    (T : 𝓧 → 𝓨) (hT : Measurable T) (k : ℕ)
    (hker : ∀ᵐ x ∂priorOutcomeMeasure n M,
      LinearMap.ker (posteriorPredictiveMatrix n (pushforwardPOVM M T hT) (T x)).mulVecLin ≤
        LinearMap.ker (posteriorPredictiveMatrix n M x).mulVecLin) :
    let M_T := pushforwardPOVM M T hT
    let Ek := T ⁻¹' logTruncSet (posteriorPredictiveMatrix n M_T) k
    let S₁ := fun x ↦ (posteriorPredictiveMatrix n M x).vonNeumannEntropy
    let S₂ := fun x ↦ (posteriorPredictiveMatrix n M_T (T x)).vonNeumannEntropy
    ∫⁻ x in Ek, matrixReLoss (posteriorPredictiveMatrix n M x)
        (posteriorPredictiveMatrix n M_T (T x)) ∂priorOutcomeMeasure n M =
      ENNReal.ofReal (∫ x in Ek, (S₂ x - S₁ x) ∂priorOutcomeMeasure n M) ∧
      0 ≤ ∫ x in Ek, (S₂ x - S₁ x) ∂priorOutcomeMeasure n M := by
  classical
  intro M_T Ek S₁ S₂; let μ := priorOutcomeMeasure n M; let pm := posteriorPredictiveMatrix n M
  let pmT := posteriorPredictiveMatrix n M_T; let Fk := logTruncSet pmT k
  have hFk := measurableSet_logTruncSet (pm_meas n M_T) k; have hEk := hT hFk
  let g : 𝓨 → Matrix ι ι ℂ := fun y ↦ if y ∈ Fk then cfc Real.log (pmT y) else 0
  have hg_m : Measurable g := .ite hFk (measurable_cfc_log.comp (pm_meas n M_T)) measurable_const
  have hg_bd (y i j) : ‖g y i j‖ ≤ (k : ℝ) := by
    dsimp [g]; split_ifs with hy <;> [exact hy i j; simp]
  have hint_g1 : Integrable (fun x ↦ RCLike.re (pm x * g (T x)).trace) μ :=
    reTr_int (pm_meas n M) (hg_m.comp hT) zero_le_two (pm_bd n M) fun x ↦ hg_bd (T x)
  have hS₁ : Integrable S₁ μ := by simpa only [S₁, pm, ← coe_posteriorPredictiveState] using
    integrable_vonNeumannEntropy_posteriorPredictiveState n M
  have hg_int_eq : ∫ x in Ek, RCLike.re (pm x * g (T x)).trace ∂μ = -∫ x in Ek, S₂ x ∂μ := by
    rw [← integral_indicator hEk, show Ek.indicator (fun x ↦ RCLike.re (pm x * g (T x)).trace) =
        fun x ↦ RCLike.re (pm x * g (T x)).trace from funext fun x ↦ by
          simp only [Set.indicator, Ek, Set.mem_preimage, Fk, pmT, g]; split_ifs <;> simp,
      integral_re_trace_pm_mul_eq_coarse n M T hT hg_m hg_bd, ← integral_neg,
      ← integral_indicator hEk]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [Set.indicator, Set.mem_preimage, Fk, pmT, g, S₂]; split_ifs
    · exact (neg_eq_iff_eq_neg.mpr (posteriorPredictiveMatrix_isDensityMatrix n M_T
        (T x)).isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log).symm
    · simp
  let d : 𝓧 → ℝ := fun x ↦ -S₁ x - RCLike.re (pm x * cfc Real.log (pmT (T x))).trace
  have hd_on : d =ᵐ[μ.restrict Ek] fun x ↦ -S₁ x - RCLike.re (pm x * g (T x)).trace :=
    ae_restrict_of_forall_mem hEk fun x hx ↦ by
      dsimp only [d, g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (show T x ∈ Fk from hx) h]
  have hd_nn : 0 ≤ᵐ[μ.restrict Ek] d := (ae_restrict_of_ae hker).mono fun x hx ↦
    EReal.coe_nonneg.mp <| (posteriorPredictiveMatrix_isDensityMatrix n M
      x).isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hx ▸
      (posteriorPredictiveMatrix_isDensityMatrix n M x).relativeEntropy_nonneg
        (posteriorPredictiveMatrix_isDensityMatrix n M_T (T x))
  have hd_int : ∫ x in Ek, d x ∂μ = ∫ x in Ek, (S₂ x - S₁ x) ∂μ := by
    rw [integral_congr_ae hd_on, integral_sub (f := fun x ↦ -S₁ x) hS₁.neg.integrableOn
        hint_g1.integrableOn, integral_neg, hg_int_eq, sub_neg_eq_add,
      integral_sub (integrable_vonNeumannEntropy_coarse n M T hT).integrableOn hS₁.integrableOn]
    ring
  refine ⟨?_, hd_int ▸ integral_nonneg_of_ae hd_nn⟩
  rw [lintegral_congr_ae ((ae_restrict_of_ae hker).mono fun x hx ↦ matrixReLoss_of_ker_le
    (posteriorPredictiveMatrix_isDensityMatrix n M x).isHermitian hx),
    ← ofReal_integral_eq_lintegral_ofReal
      (((hS₁.neg.sub hint_g1).integrableOn (s := Ek)).congr hd_on.symm) hd_nn, hd_int]
/-- **Proposition (Risk increase under equivariant coarse-graining)**
(`prop:risk_increase_under_orbit_coarse_graining`): for every measurable map `T : 𝓧 → 𝓨`,
coarse-graining increases the posterior-entropy risk by `E_X D(ρ_M(X) ‖ ρ_{M_T}(T(X)))`. -/
theorem prop_risk_increase_under_orbit_coarse_graining (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    (T : 𝓧 → 𝓨) (hT : Measurable T) :
    optimizedEntropyRisk n M ≤ optimizedEntropyRisk n (pushforwardPOVM M T hT) ∧
      ENNReal.ofReal (optimizedEntropyRisk n (pushforwardPOVM M T hT) -
          optimizedEntropyRisk n M) =
        ∫⁻ x, matrixReLoss (posteriorPredictiveMatrix n M x)
            (posteriorPredictiveMatrix n (pushforwardPOVM M T hT) (T x))
          ∂priorOutcomeMeasure n M ∧
      optimizedEntropyRisk n (pushforwardPOVM M T hT) - optimizedEntropyRisk n M =
        ∫ x, (Matrix.relativeEntropy (posteriorPredictiveMatrix n M x)
            (posteriorPredictiveMatrix n (pushforwardPOVM M T hT) (T x))).toReal
          ∂priorOutcomeMeasure n M := by
  let M_T := pushforwardPOVM M T hT; let μ := priorOutcomeMeasure n M
  let pm := posteriorPredictiveMatrix n M; let pmT := posteriorPredictiveMatrix n M_T
  let E : ℕ → Set 𝓧 := fun k ↦ T ⁻¹' logTruncSet pmT k
  have hE_m (k) : MeasurableSet (E k) := hT (measurableSet_logTruncSet (pm_meas n M_T) k)
  have hE_mono : Monotone E := fun _ _ hk _ hx i j ↦ (hx i j).trans (Nat.cast_le.mpr hk)
  have hE_union : ⋃ k : ℕ, E k = Set.univ := Set.iUnion_eq_univ_iff.mpr fun x ↦
    let ⟨k, hk⟩ := exists_nat_ge (∑ p : ι × ι, ‖cfc Real.log (pmT (T x)) p.1 p.2‖)
    ⟨k, fun i j ↦ (Finset.single_le_sum (f := fun p : ι × ι ↦ ‖cfc Real.log (pmT (T x)) p.1 p.2‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (i, j))).trans hk⟩
  let loss : 𝓧 → ℝ≥0∞ := fun x ↦ matrixReLoss (pm x) (pmT (T x))
  have hloss_m : Measurable loss := by
    have h : Measurable fun x ↦ matrixReLoss (posteriorPredictiveState n M x : Matrix ι ι ℂ)
        (posteriorPredictiveState n M_T (T x) : Matrix ι ι ℂ) :=
      measurable_matrixReLoss_densityState.comp ((measurable_posteriorPredictiveState n M).prodMk
        ((measurable_posteriorPredictiveState n M_T).comp hT))
    simpa only [coe_posteriorPredictiveState] using h
  let S₁ : 𝓧 → ℝ := fun x ↦ (pm x).vonNeumannEntropy
  let S₂ : 𝓧 → ℝ := fun x ↦ (pmT (T x)).vonNeumannEntropy
  have hS₁_int : Integrable S₁ μ := by simpa only [S₁, pm, ← coe_posteriorPredictiveState] using
    integrable_vonNeumannEntropy_posteriorPredictiveState n M
  have hgap_k := fun k ↦ lintegral_matrixReLoss_restrict_eq n M T hT k
    (ae_ker_le_posteriorPredictiveMatrix_coarse n M T hT)
  have htend : Tendsto (fun k ↦ ∫ x in E k, (S₂ x - S₁ x) ∂μ) atTop
      (𝓝 (optimizedEntropyRisk n M_T - optimizedEntropyRisk n M)) := by
    have hlim := tendsto_setIntegral_of_monotone hE_m hE_mono
      ((integrable_vonNeumannEntropy_coarse n M T hT).sub hS₁_int).integrableOn
    rw [hE_union, Measure.restrict_univ, show S₂ - S₁ = fun x ↦ S₂ x - S₁ x from rfl,
      integral_sub (integrable_vonNeumannEntropy_coarse n M T hT) hS₁_int,
      show ∫ x, S₂ x ∂μ = optimizedEntropyRisk n M_T by
        rw [optimizedEntropyRisk_def, priorOutcomeMeasure_pushforwardPOVM n M T hT, integral_map
          hT.aemeasurable (measurable_vonNeumannEntropy_posteriorPredictiveState n
            M_T).aestronglyMeasurable]
        simp [S₂, pmT, μ, ← coe_posteriorPredictiveState]] at hlim
    simpa [S₁, pm, μ, optimizedEntropyRisk_def, ← coe_posteriorPredictiveState] using hlim
  have hle : optimizedEntropyRisk n M ≤ optimizedEntropyRisk n M_T := by
    have := ge_of_tendsto htend (.of_forall fun k ↦ (hgap_k k).2); linarith
  have hgap_enn : ENNReal.ofReal (optimizedEntropyRisk n M_T - optimizedEntropyRisk n M) =
      ∫⁻ x, loss x ∂μ := by
    have ht2 : Tendsto (fun k ↦ ∫⁻ x in E k, loss x ∂μ) atTop (𝓝 (∫⁻ x, loss x ∂μ)) := by
      rw [show ∫⁻ x, loss x ∂μ = ⨆ k, ∫⁻ x in E k, loss x ∂μ from by
        simp_rw [← lintegral_indicator (hE_m _)]
        rw [← lintegral_iSup (fun k ↦ hloss_m.indicator (hE_m k)) fun _ _ hk ↦
          Set.indicator_le_indicator_of_subset (hE_mono hk) fun _ ↦ bot_le]
        congr 1; ext x; obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp (hE_union ▸ Set.mem_univ x)
        exact le_antisymm (le_iSup_of_le k₀ (by simp [hk₀])) (iSup_le fun k ↦
          Set.indicator_le_self _ _ _)]
      exact tendsto_atTop_iSup fun _ _ hk ↦ lintegral_mono_set (hE_mono hk)
    rw [show (fun k ↦ ∫⁻ x in E k, loss x ∂μ) = fun k ↦ ENNReal.ofReal (∫ x in E k,
      (S₂ x - S₁ x) ∂μ) from funext fun k ↦ (hgap_k k).1] at ht2
    exact tendsto_nhds_unique (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend) ht2
  have hlt : ∫⁻ x, loss x ∂μ ≠ ∞ := hgap_enn ▸ ENNReal.ofReal_ne_top
  have hofR : ENNReal.ofReal (∫ x, (loss x).toReal ∂μ) = ∫⁻ x, loss x ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_toReal_of_lintegral_ne_top
        hloss_m.aemeasurable hlt) (.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
    exact lintegral_congr_ae ((ae_lt_top hloss_m hlt).mono fun _ hx ↦ ENNReal.ofReal_toReal hx.ne)
  refine ⟨hle, hgap_enn, ((ENNReal.ofReal_eq_ofReal_iff (sub_nonneg.mpr hle)
      (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)).mp (hgap_enn.trans hofR.symm)) ▸
    integral_congr_ae (.of_forall fun x ↦ ?_)⟩
  dsimp only [loss]; rw [matrixReLoss_def]
  have hnn := (posteriorPredictiveMatrix_isDensityMatrix n M x).relativeEntropy_nonneg
    (posteriorPredictiveMatrix_isDensityMatrix n M_T (T x))
  generalize Matrix.relativeEntropy (pm x) (pmT (T x)) = e at hnn ⊢
  cases e using EReal.rec <;> simp_all
end CoarseGrainingRisk

/-! ### 4. Ray-valued coarse posterior, depolarizing entropy, and purity loss -/
section RayCoarsePosterior
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Depolarizing entropy function `h_d(r) = -r log r - (1 - r) log((1 - r)/(d - 1))`
(`main.tex` `eq:h_d_lambda_definition`). -/
def rayDepolarizingEntropy (d : ℕ) (r : ℝ) : ℝ :=
  -r * Real.log r - (1 - r) * Real.log ((1 - r) / ((d : ℝ) - 1))
theorem rayDepolarizingEntropy_def (d : ℕ) (r : ℝ) :
    rayDepolarizingEntropy d r =
      -r * Real.log r - (1 - r) * Real.log ((1 - r) / ((d : ℝ) - 1)) := by rfl
private lemma vonNeumannEntropy_diagonal_ofReal (f : ι → ℝ) :
    (diagonal fun k : ι ↦ (f k : ℂ)).vonNeumannEntropy = ∑ k : ι, Real.negMulLog (f k) := by
  have hD : (diagonal fun k : ι ↦ (f k : ℂ)).IsHermitian := by
    ext i j; by_cases hij : i = j <;> simp [hij, eq_comm]
  have h1 := hD.roots_charpoly_eq_eigenvalues
  rw [Matrix.charpoly_diagonal, Polynomial.roots_prod _ Finset.univ
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _)] at h1
  have hr : Multiset.map hD.eigenvalues Finset.univ.val = Multiset.map f Finset.univ.val := by
    simpa [Multiset.map_map, Function.comp_def] using congrArg (Multiset.map Complex.re) h1.symm
  rw [hD.vonNeumannEntropy_eq_sum_negMulLog, Finset.sum_eq_multiset_sum,
    Finset.sum_eq_multiset_sum]
  change (Multiset.map (Real.negMulLog ∘ hD.eigenvalues) Finset.univ.val).sum =
    (Multiset.map (Real.negMulLog ∘ f) Finset.univ.val).sum
  rw [← Multiset.map_map, ← Multiset.map_map, hr]
theorem isDensityMatrix_depolarizing (hd : 2 ≤ Fintype.card ι)
    (ψ : ℙ ℂ (ι → ℂ)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ((r : ℂ) • pureState ψ +
      (((1 - r) / ((Fintype.card ι : ℝ) - 1) : ℝ) : ℂ) • (1 - pureState ψ)).IsDensityMatrix := by
  have hd1 : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ Fintype.card ι from Nat.cast_le.mpr hd]
  refine Matrix.isDensityMatrix_iff.mpr ⟨((pureState_posSemidef ψ).smul
    (Complex.zero_le_real.mpr hr0)).add ((posSemidef_one_sub_pureState ψ).smul
      (Complex.zero_le_real.mpr (div_nonneg (sub_nonneg.mpr hr1) hd1.le))), ?_⟩
  simp only [trace_add, trace_smul, pureState_trace, trace_sub, trace_one, smul_eq_mul, mul_one]
  norm_cast; field_simp [hd1.ne']; ring
/-- Entropy `S(r ρ_ψ + ((1-r)/(d-1)) (I - ρ_ψ)) = h_d(r)` for `d ≥ 2`
(`main.tex` `eq:h_d_lambda_definition`). -/
theorem vonNeumannEntropy_depolarizing [Nonempty ι] (hd : 2 ≤ Fintype.card ι)
    (ψ : ℙ ℂ (ι → ℂ)) (r : ℝ) :
    ((r : ℂ) • pureState ψ +
      (((1 - r) / ((Fintype.card ι : ℝ) - 1) : ℝ) : ℂ) • (1 - pureState ψ)).vonNeumannEntropy =
        rayDepolarizingEntropy (Fintype.card ι) r := by
  have hd1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    linarith [show (2 : ℝ) ≤ Fintype.card ι from Nat.cast_le.mpr hd]
  obtain ⟨i₀⟩ := ‹Nonempty ι›; obtain ⟨g, hg⟩ := exists_unitaryRaySmul_eq (pureBasisRay i₀) ψ
  rw [← unitary_conj_diag_depolarizing hg r ((1 - r) / ((Fintype.card ι : ℝ) - 1)),
    Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self (Unitary.coe_star_mul_self g),
    vonNeumannEntropy_diagonal_ofReal, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_congr rfl fun k hk ↦ congrArg
      Real.negMulLog (ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hk).1),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, nsmul_eq_mul,
    Nat.cast_sub (by omega), Nat.cast_one, Real.negMulLog, Real.negMulLog,
    rayDepolarizingEntropy_def]
  field_simp [hd1]; ring
/-- Uniqueness of a `U(ι)`-invariant probability measure on projective rays `ℙ ℂ (ι → ℂ)`. -/
theorem eq_haarPureStateMeasure_of_invariant [Nonempty ι] (μ : Measure (ℙ ℂ (ι → ℂ)))
    [IsProbabilityMeasure μ]
    (hinv : ∀ g : Matrix.unitaryGroup ι ℂ, μ.map (unitaryRaySmul g) = μ) :
    μ = haarPureStateMeasure (ι := ι) := by
  ext B hB; let haarG := TauCeti.haarProb (Matrix.unitaryGroup ι ℂ)
  have hc1 (g) : ∫⁻ φ, B.indicator 1 (unitaryRaySmul g φ) ∂μ = μ B := by
    rw [← lintegral_map (measurable_one.indicator hB) (measurable_unitaryRaySmul_const g), hinv g,
      lintegral_indicator_one hB]
  have hc2 (φ) : ∫⁻ g, B.indicator 1 (unitaryRaySmul g φ) ∂haarG =
      haarPureStateMeasure (ι := ι) B := by
    have hm : Measurable (fun g : Matrix.unitaryGroup ι ℂ ↦ unitaryRaySmul g φ) :=
      (continuous_unitaryRaySmul.comp (continuous_id.prodMk continuous_const)).measurable
    rw [← lintegral_map (measurable_one.indicator hB) hm, ← haarPureStateMeasure_eq_map φ,
      lintegral_indicator_one hB]
  calc μ B = ∫⁻ g, ∫⁻ φ, B.indicator 1 (unitaryRaySmul g φ) ∂μ ∂haarG := by
        simp_rw [hc1, lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ φ, ∫⁻ g, B.indicator 1 (unitaryRaySmul g φ) ∂haarG ∂μ := lintegral_lintegral_swap
        ((measurable_one.indicator hB).comp measurable_unitaryRaySmul).aemeasurable
    _ = haarPureStateMeasure (ι := ι) B := by simp_rw [hc2, lintegral_const, measure_univ, mul_one]
/-- For any ray-covariant observation model on `ℙ ℂ (ι → ℂ)`, the prior outcome marginal equals
`haarPureStateMeasure`. -/
theorem priorOutcomeMeasure_eq_haarPureStateMeasure_of_covariant [Nonempty ι] (n : ℕ)
    (M_T : POVM (ℙ ℂ (ι → ℂ)) (Fin n → ι))
    (hcov : ∀ (g : Matrix.unitaryGroup ι ℂ) (φ : ℙ ℂ (ι → ℂ)),
      (outcomeKernel n M_T φ).map (unitaryRaySmul g) = outcomeKernel n M_T (unitaryRaySmul g φ)) :
    priorOutcomeMeasure n M_T = haarPureStateMeasure (ι := ι) :=
  eq_haarPureStateMeasure_of_invariant (priorOutcomeMeasure n M_T) fun g ↦
    map_priorOutcomeMeasure_eq n M_T g (measurable_unitaryRaySmul_const g) (hcov g)
/-- Equivariant coarse-graining along `T : 𝓧 → ℙ ℂ (ι → ℂ)` preserves observation covariance. -/
theorem outcomeKernel_pushforwardPOVM_covariant_ray {𝓧 : Type*} [MeasurableSpace 𝓧]
    [SMul (Matrix.unitaryGroup ι ℂ) 𝓧] {n : ℕ} {M : POVM 𝓧 (Fin n → ι)}
    (hcov : IsCovariantObservationModel n M)
    (hact : ∀ g : Matrix.unitaryGroup ι ℂ, Measurable (fun x : 𝓧 ↦ g • x))
    {T : 𝓧 → ℙ ℂ (ι → ℂ)} (hT : Measurable T)
    (hTeq : ∀ (g : Matrix.unitaryGroup ι ℂ) (x : 𝓧), T (g • x) = unitaryRaySmul g (T x))
    (g : Matrix.unitaryGroup ι ℂ) (φ : ℙ ℂ (ι → ℂ)) :
    (outcomeKernel n (pushforwardPOVM M T hT) φ).map (unitaryRaySmul g) =
      outcomeKernel n (pushforwardPOVM M T hT) (unitaryRaySmul g φ) := by
  rw [outcomeKernel_pushforwardPOVM, Kernel.map_apply _ hT, Kernel.map_apply _ hT,
    Measure.map_map (measurable_unitaryRaySmul_const g) hT, show unitaryRaySmul g ∘ T =
      T ∘ (fun x ↦ g • x) from funext fun x ↦ (hTeq g x).symm, ← Measure.map_map hT (hact g),
    hcov g φ]
/-- Purity function `p_d(r) = r^2 + (1 - r)^2 / (d - 1)` of a depolarizing state
(`main.tex` `eq:coarse_posterior_overlap_as_fidelity_function`). -/
def rayDepolarizingPurity (d : ℕ) (r : ℝ) : ℝ := r ^ 2 + (1 - r) ^ 2 / ((d : ℝ) - 1)
theorem rayDepolarizingPurity_def (d : ℕ) (r : ℝ) :
    rayDepolarizingPurity d r = r ^ 2 + (1 - r) ^ 2 / ((d : ℝ) - 1) := by rfl
theorem purity_depolarizing (hd : 2 ≤ Fintype.card ι) (ψ : ℙ ℂ (ι → ℂ)) (r : ℝ) :
    ((r : ℂ) • pureState ψ +
      (((1 - r) / ((Fintype.card ι : ℝ) - 1) : ℝ) : ℂ) • (1 - pureState ψ)).purity =
        rayDepolarizingPurity (Fintype.card ι) r := by
  have hd1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    linarith [show (2 : ℝ) ≤ Fintype.card ι from Nat.cast_le.mpr hd]
  let b := (1 - r) / ((Fintype.card ι : ℝ) - 1)
  have hsq : ((r : ℂ) • pureState ψ + (b : ℂ) • (1 - pureState ψ)) ^ 2 =
      ((r : ℂ) ^ 2) • pureState ψ + ((b : ℂ) ^ 2) • (1 - pureState ψ) := by
    simp only [sq, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      pureState_mul_self, mul_sub, sub_mul, mul_one, one_mul, sub_self, sub_zero, smul_zero,
      add_zero, zero_add]
  rw [Matrix.purity_def, ← sq, hsq, trace_add, trace_smul, trace_smul, pureState_trace,
    trace_sub, trace_one, pureState_trace, smul_eq_mul, smul_eq_mul, mul_one,
    show RCLike.re (((r : ℂ) ^ 2) + ((b : ℂ) ^ 2) * ((Fintype.card ι : ℂ) - 1)) =
      r ^ 2 + b ^ 2 * ((Fintype.card ι : ℝ) - 1) by simp [← Complex.ofReal_pow],
    rayDepolarizingPurity_def]
  dsimp only [b]; field_simp [hd1]
section RayHaarAveraging
variable [Nonempty ι] (n : ℕ) (M_T : POVM (ℙ ℂ (ι → ℂ)) (Fin n → ι))
private lemma measurable_conj_pm_prod :
    Measurable fun p : Matrix.unitaryGroup ι ℂ × ℙ ℂ (ι → ℂ) ↦ (p.1 : Matrix ι ι ℂ)ᴴ *
      posteriorPredictiveMatrix n M_T (unitaryRaySmul p.1 p.2) * (p.1 : Matrix ι ι ℂ) :=
  ((continuous_subtype_val.matrix_conjTranspose.comp continuous_fst).measurable.mul
    ((pm_meas n M_T).comp measurable_unitaryRaySmul)).mul
    (continuous_subtype_val.comp continuous_fst).measurable
private lemma measurable_conj_pm (y : ℙ ℂ (ι → ℂ)) :
    Measurable fun g : Matrix.unitaryGroup ι ℂ ↦ (g : Matrix ι ι ℂ)ᴴ *
      posteriorPredictiveMatrix n M_T (unitaryRaySmul g y) * (g : Matrix ι ι ℂ) :=
  (continuous_subtype_val.matrix_conjTranspose.measurable.mul ((pm_meas n M_T).comp
    (continuous_unitaryRaySmul.comp (continuous_id.prodMk continuous_const)).measurable)).mul
    continuous_subtype_val.measurable
private def haarAveragedPosterior (y : ℙ ℂ (ι → ℂ)) : Matrix ι ι ℂ :=
  matrixExpectation (TauCeti.haarProb (Matrix.unitaryGroup ι ℂ)) fun g ↦
    (g : Matrix ι ι ℂ)ᴴ * posteriorPredictiveMatrix n M_T (unitaryRaySmul g y) * (g : Matrix ι ι ℂ)
private lemma conj_pm_isDM (g : Matrix.unitaryGroup ι ℂ) (y : ℙ ℂ (ι → ℂ)) :
    ((g : Matrix ι ι ℂ)ᴴ * posteriorPredictiveMatrix n M_T (unitaryRaySmul g y) *
      (g : Matrix ι ι ℂ)).IsDensityMatrix := by
  have h := (posteriorPredictiveState n M_T (unitaryRaySmul g y)).2.conj_of_conjTranspose_mul_self
    (by rw [Matrix.conjTranspose_conjTranspose]; exact Unitary.coe_mul_star_self g)
  rwa [Matrix.conjTranspose_conjTranspose, coe_posteriorPredictiveState] at h
private lemma haarAveragedPosterior_isDensityMatrix (y : ℙ ℂ (ι → ℂ)) :
    (haarAveragedPosterior n M_T y).IsDensityMatrix :=
  matrixExpectation_isDensityMatrix (TauCeti.haarProb (Matrix.unitaryGroup ι ℂ))
    (measurable_conj_pm n M_T y) (conj_pm_isDM n M_T · y)
private lemma measurable_haarAveragedPosterior : Measurable (haarAveragedPosterior n M_T) :=
  Measurable.of_eval_matrix _ fun i j ↦ by
    simpa [haarAveragedPosterior, matrixExpectation_apply] using
      ((measurable_conj_pm_prod n M_T).eval_matrix (i := i)
        (j := j)).stronglyMeasurable.integral_prod_left.measurable
private lemma haarAveragedPosterior_unitaryRaySmul (h : Matrix.unitaryGroup ι ℂ)
    (y : ℙ ℂ (ι → ℂ)) : haarAveragedPosterior n M_T (unitaryRaySmul h y) =
      (h : Matrix ι ι ℂ) * haarAveragedPosterior n M_T y * (h : Matrix ι ι ℂ)ᴴ := by
  let F : Matrix.unitaryGroup ι ℂ → Matrix ι ι ℂ := fun g ↦
    (g : Matrix ι ι ℂ)ᴴ * posteriorPredictiveMatrix n M_T (unitaryRaySmul g y) * g
  rw [haarAveragedPosterior, haarAveragedPosterior, mul_matrixExpectation_mul
    (integrable_densityMatrix_entry (μ := TauCeti.haarProb (Matrix.unitaryGroup ι ℂ))
      (measurable_conj_pm n M_T y) (conj_pm_isDM n M_T · y)) _ _]
  ext i j; simp only [matrixExpectation_apply]
  rw [show (fun g : Matrix.unitaryGroup ι ℂ ↦ ((g : Matrix ι ι ℂ)ᴴ * posteriorPredictiveMatrix n
        M_T (unitaryRaySmul g (unitaryRaySmul h y)) * g) i j) =
      fun g ↦ ((h : Matrix ι ι ℂ) * F (g * h) * (h : Matrix ι ι ℂ)ᴴ) i j from funext fun g ↦ by
        dsimp only [F]; rw [← unitaryRaySmul_mul, show ((g * h : Matrix.unitaryGroup ι ℂ) :
          Matrix ι ι ℂ) = (g : Matrix ι ι ℂ) * h from rfl, conjTranspose_mul,
          ← one_mul ((g : Matrix ι ι ℂ)ᴴ * _ * g), ← mul_one ((1 : Matrix ι ι ℂ) * _),
          ← Unitary.coe_mul_star_self h, show ((star h : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) =
          (h : Matrix ι ι ℂ)ᴴ from rfl]; simp only [Matrix.mul_assoc]]
  exact integral_mul_right_eq_self (fun g ↦ ((h : Matrix ι ι ℂ) * F g * (h : Matrix ι ι ℂ)ᴴ) i j) h
private lemma haarAveragedPosterior_ae_eq
    (hcov : ∀ (g : Matrix.unitaryGroup ι ℂ) (φ : ℙ ℂ (ι → ℂ)),
      (outcomeKernel n M_T φ).map (unitaryRaySmul g) = outcomeKernel n M_T (unitaryRaySmul g φ)) :
    haarAveragedPosterior n M_T =ᵐ[haarPureStateMeasure (ι := ι)]
      posteriorPredictiveMatrix n M_T := by
  let haarG := TauCeti.haarProb (Matrix.unitaryGroup ι ℂ)
  have hp_eq := priorOutcomeMeasure_eq_haarPureStateMeasure_of_covariant n M_T hcov
  have hae_g (g : Matrix.unitaryGroup ι ℂ) : ∀ᵐ y ∂haarPureStateMeasure (ι := ι),
      (g : Matrix ι ι ℂ)ᴴ * posteriorPredictiveMatrix n M_T (unitaryRaySmul g y) *
        (g : Matrix ι ι ℂ) = posteriorPredictiveMatrix n M_T y :=
    (hp_eq ▸ ae_posteriorPredictiveMatrix_map_eq n M_T g ⟨⟨unitaryRaySmul g, unitaryRaySmul g⁻¹,
      unitaryRaySmul_inv_self g, unitaryRaySmul_self_inv g⟩, measurable_unitaryRaySmul_const g,
      measurable_unitaryRaySmul_const g⁻¹⟩ (hcov g)
      (hp_eq.symm ▸ map_unitaryRaySmul_haarPureStateMeasure g)).mono fun y hy ↦
        (congrArg (fun M ↦ (g : Matrix ι ι ℂ)ᴴ * M * g) hy).trans
          (conj_cancel_of_mul_self (Unitary.coe_star_mul_self g) _)
  filter_upwards [(Measure.ae_ae_comm (μ := haarG) (ν := haarPureStateMeasure (ι := ι))
    (measurableSet_eq_fun (measurable_conj_pm_prod n M_T)
      ((pm_meas n M_T).comp measurable_snd))).mp (.of_forall hae_g)] with y hy
  ext i j; rw [haarAveragedPosterior, matrixExpectation_apply,
    integral_congr_ae (hy.mono fun g hg ↦ congrFun (congrFun hg i) j), integral_const]; simp [haarG]
end RayHaarAveraging
private lemma mean_purity_eq_jointAvg_fidelity {𝓧 : Type*} [Nonempty ι] [MeasurableSpace 𝓧]
    (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) :
    ∫ x, (posteriorPredictiveMatrix n M x).purity ∂priorOutcomeMeasure n M =
      jointAvg n M (fidelityPerformance (posteriorPredictiveState n M)) := by
  rw [(lem_input_output_average_identity n M
    (integrable_fidelityPerformance (measurable_posteriorPredictiveState n M))).2]
  exact integral_congr_ae (.of_forall fun x ↦ by
    simp_rw [outputFixedAvg_def, fidelityPerformance_def, Matrix.purity_def]
    rw [← coe_posteriorPredictiveState, ← re_trace_posteriorPredictiveState_mul,
      Matrix.trace_mul_comm])
/-- **Depolarizing form of ray-valued covariant coarse posteriors**: for a covariant measurement
`M_T` on `ℙ ℂ (ι → ℂ)` in dimension `d ≥ 2`, there is a constant `r_T ∈ [0, 1]` giving the
depolarizing posterior, entropy `R(M_T) = h_d(r_T)`, fidelity representation, purity `p_d(r_T)`,
and input-fixed purity identity. -/
theorem coarse_ray_posterior_depolarizing_form [Nonempty ι] (hd : 2 ≤ Fintype.card ι) (n : ℕ)
    (M_T : POVM (ℙ ℂ (ι → ℂ)) (Fin n → ι))
    (hcov : ∀ (g : Matrix.unitaryGroup ι ℂ) (φ : ℙ ℂ (ι → ℂ)),
      (outcomeKernel n M_T φ).map (unitaryRaySmul g) = outcomeKernel n M_T (unitaryRaySmul g φ)) :
    ∃ r_T : ℝ, 0 ≤ r_T ∧ r_T ≤ 1 ∧
      priorOutcomeMeasure n M_T = haarPureStateMeasure (ι := ι) ∧
      (∀ᵐ y ∂priorOutcomeMeasure n M_T,
        posteriorPredictiveMatrix n M_T y = (r_T : ℂ) • pureState y +
          (((1 - r_T) / ((Fintype.card ι : ℝ) - 1) : ℝ) : ℂ) • (1 - pureState y)) ∧
      optimizedEntropyRisk n M_T = rayDepolarizingEntropy (Fintype.card ι) r_T ∧
      (∀ᵐ y ∂priorOutcomeMeasure n M_T,
        r_T = ∫ φ, pureFidelity φ y ∂posteriorKernel n M_T y) ∧
      (∀ᵐ y ∂priorOutcomeMeasure n M_T,
        (posteriorPredictiveMatrix n M_T y).purity =
          rayDepolarizingPurity (Fintype.card ι) r_T) ∧
      (∀ ψ_star : ℙ ℂ (ι → ℂ),
        ∫ y, (posteriorPredictiveMatrix n M_T y).purity ∂priorOutcomeMeasure n M_T =
          jointAvg n M_T (fidelityPerformance (posteriorPredictiveState n M_T)) ∧
        jointAvg n M_T (fidelityPerformance (posteriorPredictiveState n M_T)) =
          ∫ y, RCLike.re (pureState ψ_star * posteriorPredictiveMatrix n M_T y).trace
            ∂outcomeKernel n M_T ψ_star) := by
  have hp_eq := priorOutcomeMeasure_eq_haarPureStateMeasure_of_covariant n M_T hcov
  let y₀ : ℙ ℂ (ι → ℂ) := Classical.arbitrary _
  let r_T := RCLike.re (pureState y₀ * haarAveragedPosterior n M_T y₀).trace
  obtain ⟨hr0, hr1⟩ :=
    re_trace_pureState_mul_mem_Icc (haarAveragedPosterior_isDensityMatrix n M_T y₀) y₀
  have hr_eq (y) : RCLike.re (pureState y * haarAveragedPosterior n M_T y).trace = r_T := by
    obtain ⟨g, hg⟩ := exists_unitaryRaySmul_eq y₀ y
    rw [← hg, pureState_unitaryRaySmul, haarAveragedPosterior_unitaryRaySmul,
      trace_unitary_conj_mul]
  have hρ₀_ae := haarAveragedPosterior_ae_eq n M_T hcov
  have hρ₁_dep : ∀ᵐ y ∂priorOutcomeMeasure n M_T,
      posteriorPredictiveMatrix n M_T y = (r_T : ℂ) • pureState y +
        (((1 - r_T) / ((Fintype.card ι : ℝ) - 1) : ℝ) : ℂ) • (1 - pureState y) :=
    hp_eq ▸ hρ₀_ae.mono fun y hy ↦ by
      have hsch := eq_depolarizing_of_unitaryRaySmul_stabilizer hd
        (haarAveragedPosterior_isDensityMatrix n M_T y).isHermitian
        (haarAveragedPosterior_isDensityMatrix n M_T y).trace y fun h hh ↦ by
          rw [← haarAveragedPosterior_unitaryRaySmul, hh]
      rw [hr_eq y, hy] at hsch; exact hsch.1
  have hS_ae : (fun y ↦ (posteriorPredictiveState n M_T y : Matrix ι ι ℂ).vonNeumannEntropy)
      =ᵐ[priorOutcomeMeasure n M_T] fun _ ↦ rayDepolarizingEntropy (Fintype.card ι) r_T :=
    hρ₁_dep.mono fun y hy ↦ by
      dsimp only; rw [coe_posteriorPredictiveState, hy, vonNeumannEntropy_depolarizing hd y r_T]
  refine ⟨r_T, hr0, hr1, hp_eq, hρ₁_dep, by
      rw [optimizedEntropyRisk_def, integral_congr_ae hS_ae, integral_const]; simp [hp_eq],
    hp_eq ▸ hρ₀_ae.mono fun y hy ↦ by
      rw [← hr_eq y, hy, ← coe_posteriorPredictiveState, Matrix.trace_mul_comm,
        re_trace_posteriorPredictiveState_mul]
      exact integral_congr_ae (.of_forall fun φ ↦ (pureFidelity_def φ y).symm),
    hρ₁_dep.mono fun y hy ↦ by rw [hy, purity_depolarizing hd y r_T],
    fun ψ_star ↦ ⟨mean_purity_eq_jointAvg_fidelity n M_T, ?_⟩⟩
  let ρ₀S : ℙ ℂ (ι → ℂ) → DensityState ι :=
    fun y ↦ ⟨haarAveragedPosterior n M_T y, haarAveragedPosterior_isDensityMatrix n M_T y⟩
  have hρ₀_meas := measurable_haarAveragedPosterior n M_T
  have hio := lem_input_output_average_identity n M_T
    (integrable_fidelityPerformance (hρ₀_meas.subtype_mk : Measurable ρ₀S))
  have havg_out : jointAvg n M_T (fidelityPerformance ρ₀S) =
      ∫ y, (posteriorPredictiveMatrix n M_T y).purity ∂priorOutcomeMeasure n M_T := by
    rw [hio.2]; refine integral_congr_ae (hp_eq ▸ hρ₀_ae.mono fun y hy ↦ ?_)
    rw [outputFixedAvg_def, show ∫ φ, fidelityPerformance ρ₀S (φ, y) ∂posteriorKernel n M_T y =
        RCLike.re (posteriorPredictiveMatrix n M_T y * haarAveragedPosterior n M_T y).trace by
      simp_rw [fidelityPerformance_def]; rw [← coe_posteriorPredictiveState,
        ← re_trace_posteriorPredictiveState_mul, Matrix.trace_mul_comm], hy, ← Matrix.purity_def]
  have havg_in : jointAvg n M_T (fidelityPerformance ρ₀S) =
      ∫ y, RCLike.re (pureState ψ_star * haarAveragedPosterior n M_T y).trace
        ∂outcomeKernel n M_T ψ_star := by
    rw [hio.1, show (fun φ ↦ inputFixedAvg n M_T (fidelityPerformance ρ₀S) φ) = fun _ ↦
        ∫ y, RCLike.re (pureState ψ_star * haarAveragedPosterior n M_T y).trace
          ∂outcomeKernel n M_T ψ_star from funext fun ψ ↦ by
        obtain ⟨g, hg⟩ := exists_unitaryRaySmul_eq ψ_star ψ
        rw [inputFixedAvg_def, ← hg, ← hcov g ψ_star]; simp_rw [fidelityPerformance_def]
        rw [integral_map (measurable_unitaryRaySmul_const g).aemeasurable (reTr_meas
          (measurable_const (a := pureState (unitaryRaySmul g ψ_star)))
          hρ₀_meas).aestronglyMeasurable]
        exact integral_congr_ae (.of_forall fun y ↦ by
          dsimp only; rw [pureState_unitaryRaySmul, haarAveragedPosterior_unitaryRaySmul,
            trace_unitary_conj_mul]), integral_const]; simp
  rw [← mean_purity_eq_jointAvg_fidelity n M_T, ← havg_out, havg_in]
  exact integral_congr_ae (((outcomeKernel_absolutelyContinuous_priorOutcomeMeasure n M_T
    ψ_star).ae_eq (hp_eq ▸ hρ₀_ae)).mono fun y hy ↦ by dsimp only; rw [hy])
/-- Upper bound `R(M) ≤ R(M_T) = h_d(r_T)` for equivariant ray-valued coarse-graining
(`main.tex` `eq:fine_risk_upper_bounded_by_coarse_lambda_entropy`). -/
theorem fine_risk_le_coarse_rayDepolarizingEntropy {𝓧 : Type*} [MeasurableSpace 𝓧]
    [Nonempty ι] (hd : 2 ≤ Fintype.card ι) [SMul (Matrix.unitaryGroup ι ℂ) 𝓧]
    {n : ℕ} {M : POVM 𝓧 (Fin n → ι)} (hcov : IsCovariantObservationModel n M)
    (hact : ∀ g : Matrix.unitaryGroup ι ℂ, Measurable (fun x : 𝓧 ↦ g • x))
    {T : 𝓧 → ℙ ℂ (ι → ℂ)} (hT : Measurable T)
    (hTeq : ∀ (g : Matrix.unitaryGroup ι ℂ) (x : 𝓧), T (g • x) = unitaryRaySmul g (T x)) :
    ∃ r_T : ℝ, 0 ≤ r_T ∧ r_T ≤ 1 ∧
      optimizedEntropyRisk n M ≤ optimizedEntropyRisk n (pushforwardPOVM M T hT) ∧
      optimizedEntropyRisk n (pushforwardPOVM M T hT) =
        rayDepolarizingEntropy (Fintype.card ι) r_T :=
  let ⟨r_T, hr0, hr1, _, _, hrisk, _⟩ := coarse_ray_posterior_depolarizing_form hd n
    (pushforwardPOVM M T hT) (outcomeKernel_pushforwardPOVM_covariant_ray hcov hact hT hTeq)
  ⟨r_T, hr0, hr1, (prop_risk_increase_under_orbit_coarse_graining n M T hT).1, hrisk⟩
end RayCoarsePosterior

/-! ### 5. Posterior overlap, purity loss under coarse-graining, and monotonicity -/
section PosteriorOverlap
variable {ι 𝓧 𝓨 : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
/-- Posterior-overlap functional `𝒫(M) = E_{Φ,X}[Tr(ρ_Φ ρ_M(X))]`
(`main.tex` `eq:posterior_overlap_functional_definition`). -/
def posteriorOverlap (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) : ℝ :=
  jointAvg n M (fidelityPerformance (posteriorPredictiveState n M))
theorem posteriorOverlap_def (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) :
    posteriorOverlap n M =
      jointAvg n M (fidelityPerformance (posteriorPredictiveState n M)) := by rfl
/-- `𝒫(M) = E_X Tr[ρ_M(X)^2]` (`main.tex` `eq:posterior_overlap_equals_mean_purity`). -/
theorem posteriorOverlap_eq_mean_purity (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) :
    posteriorOverlap n M =
      ∫ x, (posteriorPredictiveMatrix n M x).purity ∂priorOutcomeMeasure n M :=
  (mean_purity_eq_jointAvg_fidelity n M).symm
/-- **Proposition (Purity loss under coarse-graining)**
(`prop:purity_loss_under_coarse_graining`): for every measurable statistic `T`, `𝒫(M_T) ≤ 𝒫(M)` and
`𝒫(M) - 𝒫(M_T) = E_X Tr[(ρ_M(X) - ρ_{M_T}(T(X)))^2]`. -/
theorem prop_purity_loss_under_coarse_graining (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    (T : 𝓧 → 𝓨) (hT : Measurable T) :
    posteriorOverlap n (pushforwardPOVM M T hT) ≤ posteriorOverlap n M ∧
      posteriorOverlap n M - posteriorOverlap n (pushforwardPOVM M T hT) =
        ∫ x, RCLike.re (((posteriorPredictiveMatrix n M x -
            posteriorPredictiveMatrix n (pushforwardPOVM M T hT) (T x)) ^ 2).trace)
          ∂priorOutcomeMeasure n M := by
  let M_T := pushforwardPOVM M T hT; let A := posteriorPredictiveMatrix n M
  let B := fun x ↦ posteriorPredictiveMatrix n M_T (T x); let μ := priorOutcomeMeasure n M
  have h1 := pm_meas n M; have h2 := pm_meas n M_T
  have hint11 : Integrable (fun x ↦ RCLike.re (A x * A x).trace) μ :=
    reTr_int h1 h1 zero_le_two (pm_bd n M) (pm_bd n M)
  have hint12 : Integrable (fun x ↦ RCLike.re (A x * B x).trace) μ :=
    reTr_int h1 (h2.comp hT) zero_le_two (pm_bd n M) fun x ↦ pm_bd n M_T (T x)
  have hint22 : Integrable (fun x ↦ RCLike.re (B x * B x).trace) μ :=
    reTr_int (h2.comp hT) (h2.comp hT) zero_le_two (fun x ↦ pm_bd n M_T (T x))
      fun x ↦ pm_bd n M_T (T x)
  have hexp (x) : RCLike.re (((A x - B x) ^ 2).trace) = RCLike.re (A x * A x).trace -
      2 * RCLike.re (A x * B x).trace + RCLike.re (B x * B x).trace := by
    rw [show (A x - B x) ^ 2 = A x * A x - A x * B x - B x * A x + B x * B x from by
        rw [sq, sub_mul, mul_sub, mul_sub]; abel,
      trace_add, trace_sub, trace_sub, trace_mul_comm (B x) (A x)]
    simp only [map_add, map_sub]; ring
  have hgap : posteriorOverlap n M - posteriorOverlap n M_T =
      ∫ x, RCLike.re (((A x - B x) ^ 2).trace) ∂μ := by
    simp_rw [hexp]
    rw [integral_add (f := fun x ↦ RCLike.re (A x * A x).trace - 2 * RCLike.re (A x * B x).trace)
        (hint11.sub (hint12.const_mul 2)) hint22, integral_sub hint11 (hint12.const_mul 2),
      integral_const_mul, integral_re_trace_pm_mul_eq_coarse n M T hT h2 (pm_bd n M_T),
      posteriorOverlap_eq_mean_purity, posteriorOverlap_eq_mean_purity,
      priorOutcomeMeasure_pushforwardPOVM n M T hT]
    simp_rw [Matrix.purity_def]
    rw [← integral_map hT.aemeasurable (reTr_meas h2 h2).aestronglyMeasurable]; linarith
  have h0 : 0 ≤ ∫ x, RCLike.re (((A x - B x) ^ 2).trace) ∂μ := integral_nonneg fun x ↦ by
    have hΔ : (A x - B x).IsHermitian := (posteriorPredictiveMatrix_isDensityMatrix n M
      x).isHermitian.sub (posteriorPredictiveMatrix_isDensityMatrix n M_T (T x)).isHermitian
    simpa [mul_one, hΔ.eq, ← sq] using re_trace_mul_posSemidef_nonneg
      (Matrix.posSemidef_conjTranspose_mul_self (A x - B x)) Matrix.PosSemidef.one
  exact ⟨by linarith, hgap⟩
omit [Nonempty ι] [DecidableEq ι] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨] in
/-- Derivative `p_d'(r) = 2(dr - 1)/(d - 1)` for `d ≥ 2`
(`main.tex` `eq:coarse_purity_fidelity_monotonicity_derivative`). -/
theorem hasDerivAt_rayDepolarizingPurity {d : ℕ} (hd : 2 ≤ d) (r : ℝ) :
    HasDerivAt (rayDepolarizingPurity d) (2 * ((d : ℝ) * r - 1) / ((d : ℝ) - 1)) r := by
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ d from Nat.cast_le.mpr hd]
  rw [show rayDepolarizingPurity d = fun t ↦ t ^ 2 + (1 - t) ^ 2 / ((d : ℝ) - 1) from
    funext (rayDepolarizingPurity_def d)]
  exact (((hasDerivAt_id r).fun_pow 2).add
    ((((hasDerivAt_id r).const_sub 1).fun_pow 2).div_const ((d : ℝ) - 1))).congr_deriv
    (by simp only [id_eq]; norm_num; field_simp [hd1]; ring)
omit [Nonempty ι] [DecidableEq ι] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨] in
/-- `p_d(r)` is strictly increasing on `[1/d, ∞)` for `d ≥ 2`. -/
theorem strictMonoOn_rayDepolarizingPurity {d : ℕ} (hd : 2 ≤ d) :
    StrictMonoOn (rayDepolarizingPurity d) (Set.Ici ((d : ℝ)⁻¹)) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ d from Nat.cast_le.mpr hd]
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (Continuous.continuousOn (by
    rw [show rayDepolarizingPurity d = fun r ↦ r ^ 2 + (1 - r) ^ 2 / ((d : ℝ) - 1) from
      funext (rayDepolarizingPurity_def d)]; fun_prop)) fun r hr ↦ ?_
  rw [interior_Ici] at hr; rw [(hasDerivAt_rayDepolarizingPurity hd r).deriv]
  exact div_pos (mul_pos two_pos
    (sub_pos.mpr ((inv_lt_iff_one_lt_mul₀' (by positivity)).mp hr))) hd1
/-- `𝒫(M_T) = p_d(r_T)` for any ray-valued covariant coarse measurement `M_T` in dimension
`d ≥ 2` (`main.tex` `eq:coarse_posterior_overlap_as_fidelity_function`). -/
theorem posteriorOverlap_eq_rayDepolarizingPurity (hd : 2 ≤ Fintype.card ι) (n : ℕ)
    (M_T : POVM (ℙ ℂ (ι → ℂ)) (Fin n → ι))
    (hcov : ∀ (g : Matrix.unitaryGroup ι ℂ) (φ : ℙ ℂ (ι → ℂ)),
      (outcomeKernel n M_T φ).map (unitaryRaySmul g) = outcomeKernel n M_T (unitaryRaySmul g φ)) :
    ∃ r_T : ℝ, 0 ≤ r_T ∧ r_T ≤ 1 ∧
      posteriorOverlap n M_T = rayDepolarizingPurity (Fintype.card ι) r_T :=
  let ⟨r_T, hr0, hr1, hp_eq, _, _, _, hpur_ae, _⟩ :=
    coarse_ray_posterior_depolarizing_form hd n M_T hcov
  ⟨r_T, hr0, hr1, by
    rw [posteriorOverlap_eq_mean_purity, integral_congr_ae hpur_ae, integral_const]; simp [hp_eq]⟩
end PosteriorOverlap
end Papers.arxiv_2609_10072
