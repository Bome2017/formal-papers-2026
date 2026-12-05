module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asger Waagepetersen, Asbjørn Risom, Niels
   Richard Hansen, Anton Rask Lundborg, "Outcome-adapted Automatic Debiased Machine Learning",
   arXiv:2607.03351 (v1), https://arxiv.org/abs/2607.03351v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03351.RepresentationError
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Sure Screening Coverage, Outcome-Adapted Neural Networks, and RieszNet

Formalizes uniform coverage under Corollary 2 (`\label{cor-var-select}`,
`\eqref{eq:uniform-SURE}`), a linear-index sure-screening witness, and Section 5
(`\label{sec:neural_nets}`, Figures 1 and 3, group LASSO
sparsity/convexity, empirical and population Riesz loss identities, TMLE expansion, and RieszNet
Hypotheses 1–2) of *Outcome-adapted Automatic Debiased Machine Learning* (`arXiv:2607.03351v1`),
under standard Lean axioms.

## Main declarations

- Sure screening: `cor_var_select_coverage`, `exists_varSelect_sureScreening_witness`.
- Architecture: `NeuralLayer`, `FeedforwardNet`, `LinearOutputLayer`, `BranchHead`,
  `SharedTrunkNet`.
- Losses & theorems: `empAvg`, `empMseLoss`, `empRieszLoss`, `empGroupLassoPenalty`,
  `empOutcomeAdaptedLoss`, `tmleModifiedFn`, `empTmleLoss`, `empRieszNetLoss`,
  `empGroupLassoPenalty_eq_zero_iff`, `convexOn_empGroupLassoPenalty`,
  `convexOn_empMseLoss_linearHead`, `empRieszLoss_eq_sq_error_sub`,
  `rieszPopLoss_pushMeasure_eq_sq_error_sub`, `empTmleLoss_eq_expansion`,
  `rieszNetLoss_tradeoff_at_zero`, `rieszNetLoss_eq_mse_of_zero_riesz_zero_eps`,
  `exists_sharedTrunkNet_witness`.
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped MeasureTheory ProbabilityTheory ENNReal NNReal Topology
namespace Papers.arxiv_2607_03351

/-! ### 1. Corollary 2 Uniform Coverage and Linear-Index Sure-Screening Witness -/
section SureScreeningCoverageAndWitness
/-- Uniform $(1-t)$ coverage for $\psi(P)$ under uniform sure screening
(`\eqref{eq:uniform-SURE}`). -/
theorem cor_var_select_coverage {d : ℕ} {Ω : ℕ → Type*}
    {𝒜₁ : (n : ℕ) → MeasurableSpace (Ω n)} [∀ n, MeasurableSpace (Ω n)]
    {calP : Set (Measure ((Fin d → ℝ) × ℝ))}
    (M : ((Fin d → ℝ) → ℝ) → ((Fin d → ℝ) → ℝ)) [IsAutoDMLOperator calP M]
    (hM_unif : IsUniformMeanSqCont calP M) {calH : Set (Finset (Fin d))}
    {repOp : Finset (Fin d) → ((Fin d → ℝ) → ℝ) → ((Fin d → ℝ) → ℝ)}
    {Pbg : (n : ℕ) → Measure ((Fin d → ℝ) × ℝ) → Measure (Ω n)} {κ' : ℕ → Type*}
    {I₁ I₂ : (n : ℕ) → Finset (κ' n)} {data : (n : ℕ) → κ' n → Ω n → (Fin d → ℝ) × ℝ}
    {SHat : (n : ℕ) → Ω n → Finset (Fin d)}
    {gammaHat alphaHat : (n : ℕ) → Ω n → (Fin d → ℝ) → ℝ}
    (hA : AssumpAsymptotics calP M calH coordProj repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data SHat
      gammaHat alphaHat)
    (β : Measure ((Fin d → ℝ) × ℝ) → Fin d → ℝ) (η : Measure ((Fin d → ℝ) × ℝ) → ℝ → ℝ)
    (hreg : ∀ P ∈ calP, ∀ [IsFiniteMeasure P],
      regressionFn P =ᵐ[marginalX P] fun x ↦ η P (∑ i, β P i * x i))
    (hrep_all : ∀ S : Finset (Fin d), IsPermissibleRep M (coordProj S) (repOp S))
    (hS_meas : ∀ n, ∀ P ∈ calP, MeasurableSet {ω : Ω n | varSupport β P ⊆ SHat n ω})
    (hSURE : Tendsto (fun n ↦ sInf ((fun P : Measure ((Fin d → ℝ) × ℝ) ↦
      (Pbg n P).real {ω | varSupport β P ⊆ SHat n ω}) '' calP)) atTop (𝓝 1))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let q : ℝ := stdNormalQuantile (1 - t / 2)
    Tendsto (fun n ↦ sSup ((fun P : Measure ((Fin d → ℝ) × ℝ) ↦ |(Pbg n P).real {ω |
      condAutoDMLFunctional M P ∈ Set.Icc
        (oaPsiHat (repOp (SHat n ω)) (I₂ n) (coordProj (SHat n ω)) (gammaHat n ω)
            (alphaHat n ω) (fun i ↦ data n i ω) - q * √(oaVHat (repOp (SHat n ω)) (I₂ n)
            (coordProj (SHat n ω)) (gammaHat n ω) (alphaHat n ω) (fun i ↦ data n i ω) /
            ((I₂ n).card : ℝ)))
        (oaPsiHat (repOp (SHat n ω)) (I₂ n) (coordProj (SHat n ω)) (gammaHat n ω)
            (alphaHat n ω) (fun i ↦ data n i ω) + q * √(oaVHat (repOp (SHat n ω)) (I₂ n)
            (coordProj (SHat n ω)) (gammaHat n ω) (alphaHat n ω) (fun i ↦ data n i ω) /
            ((I₂ n).card : ℝ)))} - (1 - t)|) '' calP)) atTop (𝓝 0) := by
  have hpos_gt (n : ℕ) : 0 < ((max n 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  have hoP := cor_var_select_oP M hA.model_mem β η hreg repOp hrep_all Pbg hA.isProb_bg SHat
    hS_meas hSURE (a := fun n ↦ ((max n 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) hpos_gt
  exact unif_coverage_of_repError_oP M hM_unif hA (hoP.of_rate_le hA.isProb_bg one_pos
    (.of_forall fun n ↦ (hpos_gt n).ne') (eventually_ge_atTop 1 |>.mono fun n hn ↦
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _).ne')
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ by rw [Nat.max_eq_left hn, one_mul])) ht0 ht1

private def vUpd0 (c : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ := fun i ↦ if i = 0 then c else x i
private def vAtom (θ : ℝ) (b : Bool × Bool) : (Fin 2 → ℝ) × ℝ :=
  (fun i ↦ if i = 0 then cond b.1 (1 : ℝ) 0 else 0, θ * cond b.1 1 0 + cond b.2 1 (-1))
private def vP (θ : ℝ) : Measure ((Fin 2 → ℝ) × ℝ) :=
  Measure.sum fun b : Bool × Bool ↦ (4⁻¹ : ℝ≥0∞) • .dirac (vAtom θ b)
private def vCalP : Set (Measure ((Fin 2 → ℝ) × ℝ)) := vP '' Set.Icc (1 : ℝ) 2
private def vM (ν : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ := ν (vUpd0 1 x) - ν (vUpd0 0 x)
private def vRepOp (S : Finset (Fin 2)) (η : (Fin 2 → ℝ) → ℝ) (z : Fin 2 → ℝ) : ℝ :=
  if (0 : Fin 2) ∈ S then vM η z else 0
private def vBeta (P : Measure ((Fin 2 → ℝ) × ℝ)) (i : Fin 2) : ℝ :=
  if i = 0 then 2 * ∫ p, p.2 ∂P else 0
private def vThetaHat (n : ℕ) (ω : Fin n → (Fin 2 → ℝ) × ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, 2 * (ω i).1 0 * (ω i).2
private def vSHat (n : ℕ) (ω : Fin n → (Fin 2 → ℝ) × ℝ) : Finset (Fin 2) :=
  if 1 / 2 ≤ |vThetaHat n ω| then {0} else ∅

private lemma vP_isProb (θ : ℝ) : IsProbabilityMeasure (vP θ) :=
  HasSum.isProbabilityMeasure_sum_dirac_ennreal <| by
    convert hasSum_fintype (fun _ : Bool × Bool ↦ (4⁻¹ : ℝ≥0∞))
    simp [Fintype.card_prod, nsmul_eq_mul, ENNReal.mul_inv_cancel]
private lemma vP_integrable (θ : ℝ) (f : (Fin 2 → ℝ) × ℝ → ℝ) : Integrable f (vP θ) :=
  integrable_sum_dirac (fun _ ↦ by norm_num) (hasSum_fintype _).summable
private lemma vP_integral (θ : ℝ) (f : (Fin 2 → ℝ) × ℝ → ℝ) :
    ∫ p, f p ∂(vP θ) = (4 : ℝ)⁻¹ * ∑ b : Bool × Bool, f (vAtom θ b) := by
  rw [vP, integral_sum_dirac (fun _ ↦ by norm_num), tsum_fintype]; simp [← Finset.mul_sum]
private lemma vP_integral_snd (θ : ℝ) : ∫ p, p.2 ∂(vP θ) = θ / 2 := by
  rw [vP_integral]; simp [Fintype.sum_prod_type, vAtom]; ring
private lemma vP_ae_iff (θ : ℝ) {Q : (Fin 2 → ℝ) × ℝ → Prop} :
    (∀ᵐ p ∂(vP θ), Q p) ↔ ∀ b : Bool × Bool, Q (vAtom θ b) := by
  rw [vP, Measure.ae_sum_iff]; simp [show (4⁻¹ : ℝ≥0∞) ≠ 0 by norm_num]
private lemma vM_measurable {ν : (Fin 2 → ℝ) → ℝ} (hν : Measurable ν) : Measurable (vM ν) := by
  have hu (c : ℝ) : Measurable (vUpd0 c) := measurable_pi_iff.mpr fun i ↦ by
    by_cases hi : i = 0 <;> simp [vUpd0, hi, measurable_const, measurable_pi_apply]
  exact (hν.comp (hu 1)).sub (hν.comp (hu 0))

private lemma vRep_permissible (S : Finset (Fin 2)) :
    IsPermissibleRep vM (coordProj S) (vRepOp S) := by
  refine (isPermissibleRep_iff ..).mpr ⟨measurable_coordProj S, fun η hη ↦ ?_, fun η _ x ↦ ?_⟩
  · by_cases h0 : (0 : Fin 2) ∈ S
    · rw [show vRepOp S η = vM η from funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
      exact vM_measurable hη
    · rw [show vRepOp S η = 0 from funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h h0]
      exact measurable_const
  · by_cases h0 : (0 : Fin 2) ∈ S
    · have hc (c : ℝ) : vUpd0 c (coordProj S x) = coordProj S (vUpd0 c x) := by
        ext i; by_cases hi : i = 0 <;> simp [vUpd0, hi, h0]
      simp [vRepOp, h0, vM, hc]
    · have h0' : coordProj S (vUpd0 1 x) = coordProj S (vUpd0 0 x) := by
        ext i; by_cases hi : i = 0 <;> simp [vUpd0, hi, h0]
      simp [vRepOp, h0, vM, h0']
private lemma vM_msq_bound (θ : ℝ) {ν : (Fin 2 → ℝ) → ℝ} (hνm : Measurable ν) :
    MemLp (vM ν) 2 (marginalX (vP θ)) ∧
      ∫ x, (vM ν x) ^ 2 ∂(marginalX (vP θ)) ≤ 4 * ∫ x, (ν x) ^ 2 ∂(marginalX (vP θ)) := by
  have hm := vM_measurable hνm
  rw [marginalX_def, memLp_map_measure_iff hm.aestronglyMeasurable measurable_fst.aemeasurable,
    integral_map measurable_fst.aemeasurable (hm.pow_const 2).aestronglyMeasurable,
    integral_map measurable_fst.aemeasurable (hνm.pow_const 2).aestronglyMeasurable,
    vP_integral, vP_integral]
  refine ⟨(memLp_two_iff_integrable_sq (hm.comp measurable_fst).aestronglyMeasurable).mpr
    (vP_integrable θ _), ?_⟩
  let f := fun a : ℝ ↦ ν (fun i : Fin 2 ↦ if i = 0 then a else 0)
  have hu (c : ℝ) (a b : Bool) :
      vUpd0 c (vAtom θ (a, b)).1 = fun i : Fin 2 ↦ if i = 0 then c else 0 := by
    ext i; by_cases hi : i = 0 <;> simp [vUpd0, vAtom, hi]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, vM, hu]
  simp only [vAtom, Bool.cond_true, Bool.cond_false]; nlinarith [sq_nonneg (f 1 + f 0)]
private lemma vP_condExp_snd_ae (θ : ℝ) :
    (vP θ)[Prod.snd | (inferInstance : MeasurableSpace (Fin 2 → ℝ)).comap Prod.fst] =ᵐ[vP θ]
      fun p ↦ θ * p.1 0 := by
  have := vP_isProb θ
  let m : MeasurableSpace ((Fin 2 → ℝ) × ℝ) :=
    (inferInstance : MeasurableSpace (Fin 2 → ℝ)).comap Prod.fst
  have hmCov : m ≤ Prod.instMeasurableSpace := measurable_fst.comap_le
  have hsm : StronglyMeasurable[m] (fun p : (Fin 2 → ℝ) × ℝ ↦ θ * p.1 0) :=
    (measurable_const.mul (measurable_pi_apply 0)).stronglyMeasurable.comp_measurable
      (comap_measurable Prod.fst)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmCov (vP_integrable θ _) (fun _ _ _ ↦
    (vP_integrable θ _).integrableOn) (fun s hs _ ↦ ?_) hsm.aestronglyMeasurable).symm
  have hs_m := hmCov _ hs; rcases MeasurableSpace.measurableSet_comap.mp hs with ⟨t, _, rfl⟩
  rw [← integral_indicator hs_m, ← integral_indicator hs_m, vP_integral, vP_integral]; congr 1
  simp only [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun b1 _ ↦ ?_
  have hft : (vAtom θ (b1, true)).1 = (vAtom θ (b1, false)).1 := rfl
  simp only [Fintype.sum_bool]
  by_cases hmem : (vAtom θ (b1, false)).1 ∈ t
  · have hmem' : (vAtom θ (b1, true)).1 ∈ t := hft ▸ hmem
    simp only [Set.indicator_of_mem (Set.mem_preimage.mpr hmem'),
      Set.indicator_of_mem (Set.mem_preimage.mpr hmem)]
    simp [vAtom]; ring
  · have hmem' : (vAtom θ (b1, true)).1 ∉ t := hft ▸ hmem
    simp only [Set.indicator_of_notMem (mt Set.mem_preimage.mp hmem'),
      Set.indicator_of_notMem (mt Set.mem_preimage.mp hmem)]
private lemma vSURE_prob_lb {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : θ ∈ Set.Icc (1 : ℝ) 2)
    (hS_eq : varSupport vBeta (vP θ) = {0}) (hS_meas : MeasurableSet
      {ω : Fin n → (Fin 2 → ℝ) × ℝ | varSupport vBeta (vP θ) ⊆ vSHat n ω}) :
    1 - 144 / (n : ℝ) ≤ (Measure.pi fun _ : Fin n ↦ vP θ).real
      {ω | varSupport vBeta (vP θ) ⊆ vSHat n ω} := by
  have := vP_isProb θ; let μ : Measure (Fin n → (Fin 2 → ℝ) × ℝ) := Measure.pi fun _ ↦ vP θ
  let g (p : (Fin 2 → ℝ) × ℝ) : ℝ := 2 * p.1 0 * p.2
  have hg_m : Measurable g :=
    (measurable_const.mul ((measurable_pi_apply 0).comp measurable_fst)).mul measurable_snd
  have hpi_int (i : Fin n) {f : (Fin 2 → ℝ) × ℝ → ℝ} (hf : Measurable f) :
      ∫ ω, f (ω i) ∂μ = ∫ p, f p ∂(vP θ) := by
    rw [← integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable,
      (measurePreserving_eval (fun _ : Fin n ↦ vP θ) i).map_eq]
  let X (i : Fin n) (ω : Fin n → (Fin 2 → ℝ) × ℝ) := g (ω i)
  have hX_lp (i) : MemLp (X i) 2 μ := (memLp_map_measure_iff hg_m.aestronglyMeasurable
    (measurable_pi_apply i).aemeasurable).mp (by rw [(measurePreserving_eval _ i).map_eq]; exact
      (memLp_two_iff_integrable_sq hg_m.aestronglyMeasurable).mpr (vP_integrable θ _))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hS_mean : μ[vThetaHat n] = θ := by
    have hg : ∫ p, g p ∂(vP θ) = θ := by
      rw [vP_integral]; simp [g, Fintype.sum_prod_type, vAtom]; ring
    rw [← hg, show vThetaHat n = fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, X i ω from rfl,
      integral_const_mul, integral_finsetSum _ fun i _ ↦ (hX_lp i).integrable one_le_two,
      Finset.sum_congr rfl fun i _ ↦ hpi_int i hg_m, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']
  have hS_var : Var[vThetaHat n; μ] ≤ 36 / n := by
    change Var[fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, X i ω; μ] ≤ 36 / n
    rw [variance_const_mul, show (fun ω ↦ ∑ i : Fin n, X i ω) = ∑ i : Fin n, X i from
      funext fun _ ↦ by simp, IndepFun.variance_sum (fun i _ ↦ hX_lp i) fun _ _ _ _ hij ↦
      ((iIndepFun_pi (X := fun (_ : Fin n) ↦ id) fun _ ↦ aemeasurable_id).comp
        (fun _ ↦ g) fun _ ↦ hg_m).indepFun hij]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      (variance_le_expectation_sq (hX_lp i).aestronglyMeasurable).trans <|
        (hpi_int i (hg_m.pow_const 2)).trans_le <| (integral_mono_ae (vP_integrable θ _)
          (integrable_const 36) ((vP_ae_iff θ).mpr fun ⟨b1, b2⟩ ↦ by cases b1 <;> cases b2 <;>
            simp [g, vAtom] <;> nlinarith [hθ.1, hθ.2])).trans_eq
          (by rw [integral_const, probReal_univ, one_smul])) (sq_nonneg _)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hn_pos.ne']
  have hsub_fail : ({ω | varSupport vBeta (vP θ) ⊆ vSHat n ω})ᶜ ⊆
      {ω | 1 / 2 ≤ |vThetaHat n ω - θ|} := fun ω hω ↦ by
    have hlt : |vThetaHat n ω| < 1 / 2 := not_le.mp fun hge ↦ hω <| by
      simp only [Set.mem_ofPred_eq, hS_eq, vSHat, hge, ↓reduceIte]; exact Subset.rfl
    rw [Set.mem_ofPred_eq, abs_sub_comm]; linarith [abs_sub_abs_le_abs_sub θ (vThetaHat n ω),
      abs_of_nonneg (by linarith [hθ.1] : 0 ≤ θ), hθ.1]
  have hfail_le : μ.real ({ω | varSupport vBeta (vP θ) ⊆ vSHat n ω})ᶜ ≤ 144 / n :=
    ((ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne ((measure_mono hsub_fail).trans
      (hS_mean ▸ meas_ge_le_variance_div_sq ((memLp_finsetSum Finset.univ fun i _ ↦
        hX_lp i).const_mul _) (by norm_num : (0 : ℝ) < 1 / 2)))).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ μ) (by norm_num)))).trans
      ((div_le_div_of_nonneg_right hS_var (by norm_num)).trans_eq (by ring))
  rw [measureReal_compl hS_meas, probReal_univ] at hfail_le; linarith

/-- Concrete non-degenerate linear-index model witness on `Fin 2 → ℝ` satisfying
`IsUniformMeanSqCont`, permissibility of every `coordProj S`, data-dependent screening `SHat`
with `varSupport β P = {0}`, `\eqref{eq:uniform-SURE}`, and `cor_var_select_oP`. -/
theorem exists_varSelect_sureScreening_witness :
    ∃ (calP : Set (Measure ((Fin 2 → ℝ) × ℝ)))
      (M : ((Fin 2 → ℝ) → ℝ) → ((Fin 2 → ℝ) → ℝ)) (_ : IsAutoDMLOperator calP M)
      (β : Measure ((Fin 2 → ℝ) × ℝ) → Fin 2 → ℝ) (η : Measure ((Fin 2 → ℝ) × ℝ) → ℝ → ℝ)
      (repOp : Finset (Fin 2) → ((Fin 2 → ℝ) → ℝ) → ((Fin 2 → ℝ) → ℝ))
      (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n))
      (Pbg : (n : ℕ) → Measure ((Fin 2 → ℝ) × ℝ) → Measure (Ω n))
      (SHat : (n : ℕ) → Ω n → Finset (Fin 2)),
      calP.Infinite ∧ calP ⊆ l2OutcomeModel (Fin 2 → ℝ) ∧ IsUniformMeanSqCont calP M ∧
      (∀ P ∈ calP, ∀ [IsFiniteMeasure P],
        regressionFn P =ᵐ[marginalX P] fun x ↦ η P (∑ i, β P i * x i)) ∧
      (∀ P ∈ calP, varSupport β P = {0}) ∧
      (∀ S : Finset (Fin 2), IsPermissibleRep M (coordProj S) (repOp S)) ∧
      (∀ n, ∀ P ∈ calP, IsProbabilityMeasure (Pbg n P)) ∧
      (∃ ω₀ ω₁ : Ω 2, SHat 2 ω₀ ≠ SHat 2 ω₁ ∧
        (∀ P ∈ calP, varSupport β P ⊆ SHat 2 ω₀) ∧
        (∀ P ∈ calP, ¬ varSupport β P ⊆ SHat 2 ω₁)) ∧
      (∀ n, ∀ P ∈ calP, MeasurableSet {ω : Ω n | varSupport β P ⊆ SHat n ω}) ∧
      Tendsto (fun n ↦ sInf ((fun P : Measure ((Fin 2 → ℝ) × ℝ) ↦
        (Pbg n P).real {ω | varSupport β P ⊆ SHat n ω}) '' calP)) atTop (𝓝 1) ∧
      ∀ (a : ℕ → ℝ), (∀ n, 0 < a n) → TendstoInProbUnifOn calP Pbg (fun n P ω ↦
        condRepFunctional coordProj repOp (SHat n) P ω - condAutoDMLFunctional M P) a := by
  let hM : IsAutoDMLOperator vCalP vM :=
    { measurable_map := fun _ ↦ vM_measurable
      add_ae := fun _ _ _ _ _ _ _ _ ↦ Eventually.of_forall fun _ ↦ by simp [vM]; ring
      smul_ae := fun _ _ _ _ _ _ ↦ Eventually.of_forall fun _ ↦ by simp [vM]; ring
      exists_msq_bound := fun _ ⟨θ, _, e⟩ ↦ e ▸ ⟨4, by norm_num, fun _ h _ ↦ vM_msq_bound θ h⟩ }
  let Pbg (n : ℕ) (P : Measure ((Fin 2 → ℝ) × ℝ)) : Measure (Fin n → (Fin 2 → ℝ) × ℝ) :=
    Measure.pi fun _ : Fin n ↦ P
  have hprob_bg (n : ℕ) : ∀ P ∈ vCalP, IsProbabilityMeasure (Pbg n P) := fun P ⟨θ, _, e⟩ ↦ by
    have := vP_isProb θ; exact e ▸ Measure.pi.instIsProbabilityMeasure _
  have hS_eq (θ : ℝ) (hθ : θ ∈ Set.Icc (1 : ℝ) 2) : varSupport vBeta (vP θ) = {0} := by
    ext i; fin_cases i <;> simp [vBeta, vP_integral_snd]; linarith [hθ.1]
  have hreg : ∀ P ∈ vCalP, ∀ [IsFiniteMeasure P],
      regressionFn P =ᵐ[marginalX P] fun x ↦ id (∑ i, vBeta P i * x i) := by
    rintro _ ⟨θ, hθ, rfl⟩ _; have := vP_isProb θ
    have hae := (condExp_snd_ae_eq_regressionFn (vP θ) (vP_integrable θ _)).symm.trans
      (vP_condExp_snd_ae θ)
    rw [marginalX_def]; refine (ae_map_iff measurable_fst.aemeasurable (measurableSet_eq_fun
      (measurable_regressionFn _) (Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul (measurable_pi_apply i)))).mpr (hae.mono fun p hp ↦ ?_)
    dsimp only at hp ⊢; rw [hp, Fin.sum_univ_two]
    simp [vBeta, vP_integral_snd, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hS_meas : ∀ n, ∀ P ∈ vCalP,
      MeasurableSet {ω : Fin n → (Fin 2 → ℝ) × ℝ | varSupport vBeta P ⊆ vSHat n ω} := by
    rintro n _ ⟨θ, hθ, rfl⟩
    rw [show {ω | varSupport vBeta (vP θ) ⊆ vSHat n ω} = {ω | 1 / 2 ≤ |vThetaHat n ω|} from by
      ext ω; rw [hS_eq θ hθ]; simp only [vSHat, Set.mem_ofPred_eq]
      split_ifs with h <;> [exact iff_of_true Subset.rfl h; exact iff_of_false (by simp) h]]
    exact (by simp only [vThetaHat]; fun_prop :
      Measurable fun ω : Fin n → (Fin 2 → ℝ) × ℝ ↦ |vThetaHat n ω|) measurableSet_Ici
  have hSURE : Tendsto (fun n ↦ sInf ((fun P : Measure ((Fin 2 → ℝ) × ℝ) ↦
      (Pbg n P).real {ω | varSupport vBeta P ⊆ vSHat n ω}) '' vCalP)) atTop (𝓝 1) := by
    let s (n : ℕ) := sInf ((fun P : Measure ((Fin 2 → ℝ) × ℝ) ↦
      (Pbg n P).real {ω | varSupport vBeta P ⊆ vSHat n ω}) '' vCalP)
    rw [Metric.tendsto_atTop]; intro ε hε; refine ⟨max 1 (Nat.ceil (144 / ε) + 1), fun n hn ↦ ?_⟩
    have hv1 : vP 1 ∈ vCalP := ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩
    have h_lb : 1 - 144 / (n : ℝ) ≤ s n := by
      refine le_csInf ⟨_, ⟨vP 1, hv1, rfl⟩⟩ ?_; rintro _ ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
      exact vSURE_prob_lb ((le_max_left _ _).trans hn) hθ (hS_eq θ hθ) (hS_meas n _ ⟨θ, hθ, rfl⟩)
    have h_le1 : s n ≤ 1 := have := hprob_bg n (vP 1) hv1
      (csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact measureReal_nonneg⟩
        (Set.mem_image_of_mem _ hv1)).trans measureReal_le_one
    have h144 : 144 / (n : ℝ) < ε := (div_lt_iff₀ (Nat.cast_pos.mpr
      (by have := (le_max_left _ _).trans hn; omega))).mpr <| by
      have hlt : 144 / ε < n := lt_of_le_of_lt (Nat.le_ceil _)
        (by exact_mod_cast (Nat.lt_of_succ_le (le_trans (le_max_right _ _) hn)))
      linarith [(div_lt_iff₀ hε).mp hlt]
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h_le1)]; linarith
  have hcalP_inf : vCalP.Infinite := (Set.Icc_infinite (by norm_num : (1 : ℝ) < 2)).image
    fun a _ b _ hab ↦ by simpa [vP_integral_snd] using congrArg (fun μ ↦ ∫ p, p.2 ∂μ) hab
  have hmodel : vCalP ⊆ l2OutcomeModel (Fin 2 → ℝ) := fun _ ⟨θ, _, e⟩ ↦
    e ▸ ⟨vP_isProb θ, (memLp_two_iff_integrable_sq measurable_snd.aestronglyMeasurable).mpr
      (vP_integrable θ _)⟩
  have hunif : IsUniformMeanSqCont vCalP vM := (isUniformMeanSqCont_def _ _).mpr
    ⟨4, by norm_num, fun _ ⟨θ, _, e⟩ _ hνm _ ↦ e ▸ vM_msq_bound θ hνm⟩
  refine ⟨vCalP, vM, hM, vBeta, fun _ ↦ id, vRepOp, fun n ↦ Fin n → (Fin 2 → ℝ) × ℝ,
    fun _ ↦ MeasurableSpace.pi, Pbg, vSHat, hcalP_inf, hmodel, hunif, hreg,
    fun _ ⟨θ, hθ, e⟩ ↦ e ▸ hS_eq θ hθ, vRep_permissible, hprob_bg,
    ⟨fun _ ↦ (fun i ↦ if i = 0 then 1 else 0, 1), fun _ ↦ (fun _ ↦ 0, 0), ?_⟩,
    hS_meas, hSURE, fun a ha ↦ cor_var_select_oP vM hmodel vBeta (fun _ ↦ id) hreg vRepOp
      vRep_permissible Pbg hprob_bg vSHat hS_meas hSURE ha⟩
  refine ⟨by simp [vSHat, vThetaHat]; norm_num, fun _ ⟨θ, hθ, e⟩ ↦ ?_,
    fun _ ⟨θ, hθ, e⟩ ↦ ?_⟩ <;> [rw [← e, hS_eq θ hθ]; rw [← e, hS_eq θ hθ]] <;>
    (simp [vSHat, vThetaHat]; norm_num)
end SureScreeningCoverageAndWitness

/-! ### 2. Outcome-Adapted Neural Networks (`\label{sec:neural_nets}`, Figures 1 and 3) -/
section NeuralNetworkArchitecture
/-- Single feedforward neural network layer from `ℝ^{m_in}` to `ℝ^{m_out}`. -/
structure NeuralLayer (m_in m_out : ℕ) where
  /-- Layer weight matrix. -/ weights : Fin m_out → Fin m_in → ℝ
  /-- Layer bias vector. -/ bias : Fin m_out → ℝ
  /-- Elementwise activation function. -/ act : ℝ → ℝ

/-- Layer evaluation $x \mapsto \sigma(b + W x)$ applied coordinatewise. -/
def NeuralLayer.eval {m_in m_out : ℕ} (L : NeuralLayer m_in m_out) (x : Fin m_in → ℝ) :
    Fin m_out → ℝ := fun j ↦ L.act (L.bias j + ∑ k, L.weights j k * x k)
@[simp] theorem NeuralLayer.eval_apply {m_in m_out : ℕ} (L : NeuralLayer m_in m_out)
    (x : Fin m_in → ℝ) (j : Fin m_out) :
    L.eval x j = L.act (L.bias j + ∑ k, L.weights j k * x k) := by rfl

/-- Incoming edge weight vector $\tilde{w}_j \in \mathbb{R}^{m_{\mathrm{in}}}$ to neuron `j`. -/
def NeuralLayer.incomingVec {m_in m_out : ℕ} (L : NeuralLayer m_in m_out) (j : Fin m_out) :
    EuclideanSpace ℝ (Fin m_in) := WithLp.toLp 2 (L.weights j)
@[simp] theorem NeuralLayer.incomingVec_apply {m_in m_out : ℕ} (L : NeuralLayer m_in m_out)
    (j : Fin m_out) (k : Fin m_in) : L.incomingVec j k = L.weights j k := by rfl

theorem NeuralLayer.measurable_eval {m_in m_out : ℕ} (L : NeuralLayer m_in m_out)
    (hact : Measurable L.act) : Measurable L.eval :=
  measurable_pi_iff.mpr fun _ ↦ hact.comp (measurable_const.add (Finset.measurable_sum Finset.univ
    fun k _ ↦ measurable_const.mul (measurable_pi_apply k)))
theorem NeuralLayer.norm_incomingVec_eq_zero_iff {m_in m_out : ℕ} (L : NeuralLayer m_in m_out)
    (j : Fin m_out) : ‖L.incomingVec j‖ = 0 ↔ L.weights j = 0 := by
  rw [norm_eq_zero]; refine ⟨fun h ↦ funext fun k ↦ ?_, fun h ↦ by ext k; simp [h]⟩
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin m_in) ↦ v k) h
theorem NeuralLayer.eval_const_of_norm_incomingVec_eq_zero {m_in m_out : ℕ}
    (L : NeuralLayer m_in m_out) {j : Fin m_out} (hw : ‖L.incomingVec j‖ = 0)
    (x₁ x₂ : Fin m_in → ℝ) : L.eval x₁ j = L.eval x₂ j := by
  simp [NeuralLayer.eval_apply, (L.norm_incomingVec_eq_zero_iff j).mp hw]
theorem NeuralLayer.eval_eq_zero_of_norm_incomingVec_eq_zero {m_in m_out : ℕ}
    (L : NeuralLayer m_in m_out) {j : Fin m_out} (hw : ‖L.incomingVec j‖ = 0)
    (hb : L.act (L.bias j) = 0) (x : Fin m_in → ℝ) : L.eval x j = 0 := by
  simp [NeuralLayer.eval_apply, (L.norm_incomingVec_eq_zero_iff j).mp hw, hb]

/-- Arbitrary-depth feedforward neural network (0 or more `NeuralLayer`s). -/
inductive FeedforwardNet : ℕ → ℕ → Type
  | id (d : ℕ) : FeedforwardNet d d
  | comp {m_in m_mid m_out : ℕ} (prev : FeedforwardNet m_in m_mid)
      (last : NeuralLayer m_mid m_out) : FeedforwardNet m_in m_out
/-- Forward evaluation of a `FeedforwardNet`. -/
@[expose] def FeedforwardNet.eval : {m_in m_out : ℕ} → FeedforwardNet m_in m_out →
    (Fin m_in → ℝ) → Fin m_out → ℝ
  | _, _, .id _ => _root_.id
  | _, _, .comp prev last => last.eval ∘ prev.eval
/-- Predicate that every layer activation in a `FeedforwardNet` is measurable. -/
@[expose] def FeedforwardNet.AllMeasurable : {m_in m_out : ℕ} → FeedforwardNet m_in m_out → Prop
  | _, _, .id _ => True
  | _, _, .comp prev last => prev.AllMeasurable ∧ Measurable last.act
theorem FeedforwardNet.measurable_eval : ∀ {m_in m_out : ℕ} (net : FeedforwardNet m_in m_out),
    net.AllMeasurable → Measurable net.eval
  | _, _, .id _, _ => by simp only [FeedforwardNet.eval]; exact measurable_id
  | _, _, .comp prev last, h => by
    simp only [FeedforwardNet.AllMeasurable] at h
    simpa only [FeedforwardNet.eval] using (last.measurable_eval h.2).comp
      (prev.measurable_eval h.1)

/-- Linear scalar output layer $z \mapsto b + w^\top z$ (Figures 1 and 3). -/
structure LinearOutputLayer (m_in : ℕ) where
  /-- Output weight vector. -/ weights : Fin m_in → ℝ
  /-- Output scalar bias. -/ bias : ℝ
/-- Forward evaluation $x \mapsto b + w^\top x$ of a `LinearOutputLayer`. -/
def LinearOutputLayer.eval {m_in : ℕ} (L : LinearOutputLayer m_in) (x : Fin m_in → ℝ) : ℝ :=
  L.bias + ∑ k, L.weights k * x k
@[simp] theorem LinearOutputLayer.eval_apply {m_in : ℕ} (L : LinearOutputLayer m_in)
    (x : Fin m_in → ℝ) : L.eval x = L.bias + ∑ k, L.weights k * x k := by rfl
theorem LinearOutputLayer.measurable_eval {m_in : ℕ} (L : LinearOutputLayer m_in) :
    Measurable L.eval := measurable_const.add
  (Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul (measurable_pi_apply k))

/-- Outcome or Riesz branch of arbitrary hidden depth followed by a linear output layer. -/
structure BranchHead (q : ℕ) where
  /-- Final hidden layer width. -/ hiddenDim : ℕ
  /-- Hidden feedforward subnetwork. -/ hidden : FeedforwardNet q hiddenDim
  /-- Linear scalar output layer. -/ out : LinearOutputLayer hiddenDim
/-- Forward evaluation of a `BranchHead` on latent representation $z$. -/
def BranchHead.eval {q : ℕ} (B : BranchHead q) (z : Fin q → ℝ) : ℝ := B.out.eval (B.hidden.eval z)
/-- Predicate that all hidden activations of a `BranchHead` are measurable. -/
@[expose] def BranchHead.AllMeasurable {q : ℕ} (B : BranchHead q) : Prop := B.hidden.AllMeasurable
theorem BranchHead.measurable_eval {q : ℕ} (B : BranchHead q) (hm : B.AllMeasurable) :
    Measurable B.eval := B.out.measurable_eval.comp (B.hidden.measurable_eval hm)

/-- Shared-trunk neural network architecture (Figures 1 and 3): shared trunk producing
representation $Z \in \mathbb{R}^q$ via final layer `trunkOut`, followed by outcome branch
$\eta_\gamma$ and Riesz branch $\eta_\alpha$, each with a linear output layer. -/
structure SharedTrunkNet (d prevDim q : ℕ) where
  /-- Shared trunk prefix layers. -/ trunkPre : FeedforwardNet d prevDim
  /-- Final shared trunk layer. -/ trunkOut : NeuralLayer prevDim q
  /-- Outcome branch subnetwork. -/ outcomeBranch : BranchHead q
  /-- Riesz representer branch subnetwork. -/ rieszBranch : BranchHead q
/-- Shared trunk representation map $h : \mathbb{R}^d \to \mathbb{R}^q$. -/
def SharedTrunkNet.trunkMap {d prevDim q : ℕ} (N : SharedTrunkNet d prevDim q)
    (x : Fin d → ℝ) : Fin q → ℝ := N.trunkOut.eval (N.trunkPre.eval x)
/-- Outcome head $\eta_\gamma : \mathbb{R}^q \to \mathbb{R}$. -/
def SharedTrunkNet.outcomeHead {d prevDim q : ℕ} (N : SharedTrunkNet d prevDim q)
    (z : Fin q → ℝ) : ℝ := N.outcomeBranch.eval z
/-- Riesz head $\eta_\alpha : \mathbb{R}^q \to \mathbb{R}$. -/
def SharedTrunkNet.rieszHead {d prevDim q : ℕ} (N : SharedTrunkNet d prevDim q)
    (z : Fin q → ℝ) : ℝ := N.rieszBranch.eval z
/-- Full outcome predictor $\gamma = \eta_\gamma \circ h$. -/
def SharedTrunkNet.gammaFn {d prevDim q : ℕ} (N : SharedTrunkNet d prevDim q)
    (x : Fin d → ℝ) : ℝ := N.outcomeHead (N.trunkMap x)
/-- Full Riesz representer $\alpha = \eta_\alpha \circ h$. -/
def SharedTrunkNet.alphaFn {d prevDim q : ℕ} (N : SharedTrunkNet d prevDim q)
    (x : Fin d → ℝ) : ℝ := N.rieszHead (N.trunkMap x)
/-- Incoming weight vector $\tilde{w}_j$ to the $j$-th neuron of `trunkOut`. -/
def SharedTrunkNet.incomingWeights {d prevDim q : ℕ} (N : SharedTrunkNet d prevDim q)
    (j : Fin q) : EuclideanSpace ℝ (Fin prevDim) := N.trunkOut.incomingVec j
theorem SharedTrunkNet.incomingWeights_def {d prevDim q : ℕ} (N : SharedTrunkNet d prevDim q)
    (j : Fin q) : N.incomingWeights j = N.trunkOut.incomingVec j := by rfl
theorem SharedTrunkNet.norm_incomingWeights_eq_zero_iff {d prevDim q : ℕ}
    (N : SharedTrunkNet d prevDim q) (j : Fin q) :
    ‖N.incomingWeights j‖ = 0 ↔ N.trunkOut.weights j = 0 :=
  N.trunkOut.norm_incomingVec_eq_zero_iff j
/-- Predicate that all activation functions in `N` are measurable. -/
@[expose] def SharedTrunkNet.AllMeasurable {d prevDim q : ℕ} (N : SharedTrunkNet d prevDim q) :
    Prop := N.trunkPre.AllMeasurable ∧ Measurable N.trunkOut.act ∧ N.outcomeBranch.AllMeasurable ∧
  N.rieszBranch.AllMeasurable
/-- Set of active representation neurons with nonzero incoming weights. -/
def SharedTrunkNet.activeNeurons {d prevDim q : ℕ} (N : SharedTrunkNet d prevDim q) :
    Finset (Fin q) := by classical exact Finset.univ.filter fun j ↦ ‖N.incomingWeights j‖ ≠ 0
@[simp] theorem SharedTrunkNet.mem_activeNeurons_iff {d prevDim q : ℕ}
    (N : SharedTrunkNet d prevDim q) (j : Fin q) :
    j ∈ N.activeNeurons ↔ ‖N.incomingWeights j‖ ≠ 0 := by
  classical simp [SharedTrunkNet.activeNeurons]
theorem SharedTrunkNet.measurable_trunkMap {d prevDim q : ℕ} (N : SharedTrunkNet d prevDim q)
    (hm : N.AllMeasurable) : Measurable N.trunkMap :=
  (N.trunkOut.measurable_eval hm.2.1).comp (N.trunkPre.measurable_eval hm.1)
theorem SharedTrunkNet.measurable_gammaFn {d prevDim q : ℕ} (N : SharedTrunkNet d prevDim q)
    (hm : N.AllMeasurable) : Measurable N.gammaFn :=
  (N.outcomeBranch.measurable_eval hm.2.2.1).comp (N.measurable_trunkMap hm)
theorem SharedTrunkNet.measurable_alphaFn {d prevDim q : ℕ} (N : SharedTrunkNet d prevDim q)
    (hm : N.AllMeasurable) : Measurable N.alphaFn :=
  (N.rieszBranch.measurable_eval hm.2.2.2).comp (N.measurable_trunkMap hm)

/-- Adaptive dimensionality reduction: zeroed incoming weights prune coordinates of $Z$ via
`coordProj (N.activeNeurons)`. -/
theorem SharedTrunkNet.coordProj_activeNeurons_trunkMap {d prevDim q : ℕ}
    (N : SharedTrunkNet d prevDim q)
    (hbias : ∀ j, ‖N.incomingWeights j‖ = 0 → N.trunkOut.act (N.trunkOut.bias j) = 0)
    (x : Fin d → ℝ) : coordProj N.activeNeurons (N.trunkMap x) = N.trunkMap x := by
  ext j; by_cases hj : j ∈ N.activeNeurons
  · simp [hj]
  · have hw0 : ‖N.incomingWeights j‖ = 0 := by simpa using hj
    simpa [hj, SharedTrunkNet.trunkMap] using
      (N.trunkOut.eval_eq_zero_of_norm_incomingVec_eq_zero hw0 (hbias j hw0) _).symm
end NeuralNetworkArchitecture

/-! ### 3. Empirical Losses, Group LASSO, Riesz Loss, TMLE, and RieszNet -/
section EmpiricalLossesAndRieszNet
/-- Empirical average $\frac{1}{|I|} \sum_{i \in I} f(i)$. -/
def empAvg {ι : Type*} (I : Finset ι) (f : ι → ℝ) : ℝ := (I.card : ℝ)⁻¹ * ∑ i ∈ I, f i
theorem empAvg_def {ι : Type*} (I : Finset ι) (f : ι → ℝ) :
    empAvg I f = (I.card : ℝ)⁻¹ * ∑ i ∈ I, f i := by rfl
theorem empAvg_add {ι : Type*} (I : Finset ι) (f g : ι → ℝ) :
    empAvg I (fun i ↦ f i + g i) = empAvg I f + empAvg I g := by
  simp only [empAvg_def, Finset.sum_add_distrib, mul_add]
theorem empAvg_sub {ι : Type*} (I : Finset ι) (f g : ι → ℝ) :
    empAvg I (fun i ↦ f i - g i) = empAvg I f - empAvg I g := by
  simp only [empAvg_def, Finset.sum_sub_distrib, mul_sub]
theorem empAvg_const_mul {ι : Type*} (I : Finset ι) (c : ℝ) (f : ι → ℝ) :
    empAvg I (fun i ↦ c * f i) = c * empAvg I f := by
  simp only [empAvg_def, ← Finset.mul_sum]; ring
theorem empAvg_nonneg {ι : Type*} (I : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ I, 0 ≤ f i) :
    0 ≤ empAvg I f := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg hf)
/-- Empirical mean-square error loss $\frac{1}{|I|} \sum_{i \in I} (Y_i - \gamma(X_i))^2$. -/
def empMseLoss {𝒳 ι : Type*} (I : Finset ι) (sample : ι → 𝒳 × ℝ) (γ : 𝒳 → ℝ) : ℝ :=
  empAvg I fun i ↦ ((sample i).2 - γ (sample i).1) ^ 2
theorem empMseLoss_def {𝒳 ι : Type*} (I : Finset ι) (sample : ι → 𝒳 × ℝ) (γ : 𝒳 → ℝ) :
    empMseLoss I sample γ = empAvg I fun i ↦ ((sample i).2 - γ (sample i).1) ^ 2 := by rfl
/-- Empirical Riesz loss $\frac{1}{|I|} \sum_{i \in I}
(\eta_\alpha(h(X_i))^2 - 2 m_h(h(X_i), \eta_\alpha))$. -/
def empRieszLoss {𝒳 𝒵 ι : Type*} (I : Finset ι) (Mh : (𝒵 → ℝ) → (𝒵 → ℝ)) (h : 𝒳 → 𝒵)
    (sample : ι → 𝒳 × ℝ) (ηα : 𝒵 → ℝ) : ℝ :=
  empAvg I fun i ↦ ηα (h (sample i).1) ^ 2 - 2 * Mh ηα (h (sample i).1)
theorem empRieszLoss_def {𝒳 𝒵 ι : Type*} (I : Finset ι) (Mh : (𝒵 → ℝ) → (𝒵 → ℝ))
    (h : 𝒳 → 𝒵) (sample : ι → 𝒳 × ℝ) (ηα : 𝒵 → ℝ) : empRieszLoss I Mh h sample ηα =
      empAvg I fun i ↦ ηα (h (sample i).1) ^ 2 - 2 * Mh ηα (h (sample i).1) := by rfl
/-- Group LASSO penalty $\lambda \sum_{j=1}^q \|\tilde{w}_j\|_2$ on incoming weights of $Z$. -/
def empGroupLassoPenalty {prevDim q : ℕ} (lam : ℝ)
    (W : Fin q → EuclideanSpace ℝ (Fin prevDim)) : ℝ := lam * ∑ j : Fin q, ‖W j‖
theorem empGroupLassoPenalty_def {prevDim q : ℕ} (lam : ℝ)
    (W : Fin q → EuclideanSpace ℝ (Fin prevDim)) :
    empGroupLassoPenalty lam W = lam * ∑ j : Fin q, ‖W j‖ := by rfl
/-- Outcome-adapted step-1 objective $\ell_{\mathrm{MSE}}(\eta_\gamma, h) + \lambda \sum_j
\|\tilde{w}_j\|_2$. -/
def empOutcomeAdaptedLoss {d prevDim q ι : ℕ} (I : Finset (Fin ι))
    (sample : Fin ι → (Fin d → ℝ) × ℝ) (lam : ℝ) (N : SharedTrunkNet d prevDim q) : ℝ :=
  empMseLoss I sample N.gammaFn + empGroupLassoPenalty lam N.incomingWeights
theorem empOutcomeAdaptedLoss_def {d prevDim q ι : ℕ} (I : Finset (Fin ι))
    (sample : Fin ι → (Fin d → ℝ) × ℝ) (lam : ℝ) (N : SharedTrunkNet d prevDim q) :
    empOutcomeAdaptedLoss I sample lam N =
      empMseLoss I sample N.gammaFn + empGroupLassoPenalty lam N.incomingWeights := by rfl
/-- TMLE-modified outcome prediction $\tilde{\gamma}(x) = \gamma(x) + \varepsilon \alpha(x)$. -/
def tmleModifiedFn {𝒳 : Type*} (γ α : 𝒳 → ℝ) (ε : ℝ) (x : 𝒳) : ℝ := γ x + ε * α x
theorem tmleModifiedFn_def {𝒳 : Type*} (γ α : 𝒳 → ℝ) (ε : ℝ) :
    tmleModifiedFn γ α ε = fun x ↦ γ x + ε * α x := by rfl
@[simp] theorem tmleModifiedFn_apply {𝒳 : Type*} (γ α : 𝒳 → ℝ) (ε : ℝ) (x : 𝒳) :
    tmleModifiedFn γ α ε x = γ x + ε * α x := by rfl
theorem tmleModifiedFn_zero {𝒳 : Type*} (γ α : 𝒳 → ℝ) : tmleModifiedFn γ α 0 = γ := by ext; simp
/-- Empirical TMLE loss $\frac{1}{|I|} \sum_{i \in I} (Y_i - \tilde{\gamma}(X_i))^2$. -/
def empTmleLoss {𝒳 ι : Type*} (I : Finset ι) (sample : ι → 𝒳 × ℝ)
    (γ α : 𝒳 → ℝ) (ε : ℝ) : ℝ := empMseLoss I sample (tmleModifiedFn γ α ε)
theorem empTmleLoss_def {𝒳 ι : Type*} (I : Finset ι) (sample : ι → 𝒳 × ℝ) (γ α : 𝒳 → ℝ)
    (ε : ℝ) : empTmleLoss I sample γ α ε = empMseLoss I sample (tmleModifiedFn γ α ε) := by rfl
/-- Combined RieszNet objective $\lambda_{\mathrm{MSE}} \ell_{\mathrm{MSE}} +
\lambda_{\mathrm{Riesz}} \ell_{\mathrm{Riesz}} + \lambda_{\mathrm{TMLE}} \ell_{\mathrm{TMLE}}$. -/
def empRieszNetLoss {𝒳 𝒵 ι : Type*} (I : Finset ι) (Mh : (𝒵 → ℝ) → (𝒵 → ℝ)) (h : 𝒳 → 𝒵)
    (sample : ι → 𝒳 × ℝ) (ηγ ηα : 𝒵 → ℝ) (ε lamMSE lamRiesz lamTMLE : ℝ) : ℝ :=
  lamMSE * empMseLoss I sample (ηγ ∘ h) + lamRiesz * empRieszLoss I Mh h sample ηα +
    lamTMLE * empTmleLoss I sample (ηγ ∘ h) (ηα ∘ h) ε
theorem empRieszNetLoss_def {𝒳 𝒵 ι : Type*} (I : Finset ι) (Mh : (𝒵 → ℝ) → (𝒵 → ℝ))
    (h : 𝒳 → 𝒵) (sample : ι → 𝒳 × ℝ) (ηγ ηα : 𝒵 → ℝ) (ε lamMSE lamRiesz lamTMLE : ℝ) :
    empRieszNetLoss I Mh h sample ηγ ηα ε lamMSE lamRiesz lamTMLE = lamMSE * empMseLoss I sample
      (ηγ ∘ h) + lamRiesz * empRieszLoss I Mh h sample ηα +
        lamTMLE * empTmleLoss I sample (ηγ ∘ h) (ηα ∘ h) ε := by rfl
end EmpiricalLossesAndRieszNet

/-! ### 4. Group LASSO Sparsity/Convexity, Riesz Loss, TMLE, and RieszNet Theorems -/
section NeuralNetTheorems
theorem empGroupLassoPenalty_nonneg {prevDim q : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (W : Fin q → EuclideanSpace ℝ (Fin prevDim)) : 0 ≤ empGroupLassoPenalty lam W :=
  mul_nonneg hlam (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
theorem empGroupLassoPenalty_eq_zero_iff {prevDim q : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (W : Fin q → EuclideanSpace ℝ (Fin prevDim)) :
    empGroupLassoPenalty lam W = 0 ↔ ∀ j : Fin q, W j = 0 := by
  rw [empGroupLassoPenalty_def, mul_eq_zero, or_iff_right hlam.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _]; simp [norm_eq_zero]
theorem empGroupLassoPenalty_net_eq_zero_iff {d prevDim q : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (N : SharedTrunkNet d prevDim q) :
    empGroupLassoPenalty lam N.incomingWeights = 0 ↔ ∀ j : Fin q, N.trunkOut.weights j = 0 :=
  (empGroupLassoPenalty_eq_zero_iff hlam _).trans <|
    forall_congr' fun j ↦ by rw [← N.norm_incomingWeights_eq_zero_iff j, norm_eq_zero]

theorem convexOn_empGroupLassoPenalty {prevDim q : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (empGroupLassoPenalty lam :
      (Fin q → EuclideanSpace ℝ (Fin prevDim)) → ℝ) := by
  refine ⟨convex_univ, fun W₁ _ W₂ _ a b ha hb _ ↦ ?_⟩
  simp only [empGroupLassoPenalty_def, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ (norm_add_le _ _).trans (by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])) hlam).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

theorem convexOn_empMseLoss_linearHead {𝒳 ι : Type*} {q : ℕ} (I : Finset ι)
    (sample : ι → 𝒳 × ℝ) (h : 𝒳 → Fin q → ℝ) :
    ConvexOn ℝ Set.univ (fun p : ℝ × (Fin q → ℝ) ↦
      empMseLoss I sample fun x ↦ p.1 + ∑ j, p.2 j * h x j) := by
  refine ⟨convex_univ, fun ⟨b₁, w₁⟩ _ ⟨b₂, w₂⟩ _ a b ha hb hab ↦ ?_⟩
  simp only [empMseLoss_def, empAvg_def, smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Pi.add_apply, Pi.smul_apply]
  have hterm : ∀ i ∈ I, ((sample i).2 - (a * b₁ + b * b₂ +
      ∑ j, (a * w₁ j + b * w₂ j) * h (sample i).1 j)) ^ 2 ≤
      a * ((sample i).2 - (b₁ + ∑ j, w₁ j * h (sample i).1 j)) ^ 2 +
        b * ((sample i).2 - (b₂ + ∑ j, w₂ j * h (sample i).1 j)) ^ 2 := fun i _ ↦ by
    have hr : (sample i).2 - (a * b₁ + b * b₂ + ∑ j, (a * w₁ j + b * w₂ j) * h (sample i).1 j) =
        a * ((sample i).2 - (b₁ + ∑ j, w₁ j * h (sample i).1 j)) +
        b * ((sample i).2 - (b₂ + ∑ j, w₂ j * h (sample i).1 j)) := by
      simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      nth_rw 1 [← mul_one (sample i).2, ← hab]; ring
    rw [hr]; nlinarith [mul_nonneg ha hb, sq_nonneg ((b₁ + ∑ j, w₁ j * h (sample i).1 j) -
      (b₂ + ∑ j, w₂ j * h (sample i).1 j)), hab]
  have hsum_le := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
  exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (by ring)

/-- Empirical Riesz loss quadratic decomposition given an empirical Riesz representer `α₀`. -/
theorem empRieszLoss_eq_sq_error_sub {𝒳 𝒵 ι : Type*} (I : Finset ι)
    (Mh : (𝒵 → ℝ) → (𝒵 → ℝ)) (h : 𝒳 → 𝒵) (sample : ι → 𝒳 × ℝ) {ηα α₀ : 𝒵 → ℝ}
    (hriesz : empAvg I (fun i ↦ Mh ηα (h (sample i).1)) =
      empAvg I (fun i ↦ α₀ (h (sample i).1) * ηα (h (sample i).1))) :
    empRieszLoss I Mh h sample ηα =
      empAvg I (fun i ↦ (ηα (h (sample i).1) - α₀ (h (sample i).1)) ^ 2) -
        empAvg I (fun i ↦ α₀ (h (sample i).1) ^ 2) := by
  rw [empRieszLoss_def, empAvg_sub, empAvg_const_mul, hriesz]
  simp only [sub_sq, mul_assoc, mul_comm (ηα (h _)) (α₀ (h _)), empAvg_add, empAvg_sub,
    empAvg_const_mul]; ring
theorem empRieszLoss_min_of_rieszEq {𝒳 𝒵 ι : Type*} (I : Finset ι)
    (Mh : (𝒵 → ℝ) → (𝒵 → ℝ)) (h : 𝒳 → 𝒵) (sample : ι → 𝒳 × ℝ) {ηα α₀ : 𝒵 → ℝ}
    (hriesz₁ : empAvg I (fun i ↦ Mh ηα (h (sample i).1)) =
      empAvg I (fun i ↦ α₀ (h (sample i).1) * ηα (h (sample i).1)))
    (hriesz₀ : empAvg I (fun i ↦ Mh α₀ (h (sample i).1)) =
      empAvg I (fun i ↦ α₀ (h (sample i).1) ^ 2)) :
    empRieszLoss I Mh h sample ηα - empRieszLoss I Mh h sample α₀ =
      empAvg I (fun i ↦ (ηα (h (sample i).1) - α₀ (h (sample i).1)) ^ 2) ∧
      empRieszLoss I Mh h sample α₀ ≤ empRieszLoss I Mh h sample ηα := by
  rw [empRieszLoss_eq_sq_error_sub I Mh h sample hriesz₁, show empRieszLoss I Mh h sample α₀ =
    -empAvg I (fun i ↦ α₀ (h (sample i).1) ^ 2) from by
      rw [empRieszLoss_def, empAvg_sub, empAvg_const_mul, hriesz₀]; ring]
  refine ⟨by ring, ?_⟩
  linarith [empAvg_nonneg I (f := fun i ↦ (ηα (h (sample i).1) - α₀ (h (sample i).1)) ^ 2)
    fun _ _ ↦ sq_nonneg _]

/-- Population link for Section 5's Riesz loss: on `pushMeasure h P`, `rieszPopLoss Mh` equals
`rieszPopLoss M` on `ηα ∘ h`. -/
theorem rieszPopLoss_pushMeasure_eq {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    (M : (𝒳 → ℝ) → (𝒳 → ℝ)) {Mh : (𝒵 → ℝ) → (𝒵 → ℝ)} {h : 𝒳 → 𝒵}
    (hrep : IsPermissibleRep M h Mh) (P : Measure (𝒳 × ℝ)) {ηα : 𝒵 → ℝ} (hη : Measurable ηα) :
    rieszPopLoss Mh (pushMeasure h P) ηα = rieszPopLoss M P (ηα ∘ h) := by
  rw [rieszPopLoss_def, integral_pushMeasure_fst hrep.measurable_h (f := fun z ↦ ηα z ^ 2 -
    2 * Mh ηα z) ((hη.pow_const 2).sub (measurable_const.mul (hrep.measurable_map hη))),
    rieszPopLoss_def]
  exact integral_congr_ae (Eventually.of_forall fun p ↦ by simp [hrep.comp_apply hη p.1])

/-- Population quadratic decomposition of Section 5's Riesz loss via `alphaRep` (Section 3). -/
theorem rieszPopLoss_pushMeasure_eq_sq_error_sub {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒵] {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [IsAutoDMLOperator calP M] {Mh : (𝒵 → ℝ) → (𝒵 → ℝ)} {h : 𝒳 → 𝒵}
    (hrep : IsPermissibleRep M h Mh) {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP)
    (hY : P ∈ l2OutcomeModel 𝒳) {ηα : 𝒵 → ℝ} (hη : Measurable ηα)
    (hη_lp : MemLp ηα 2 (marginalX (pushMeasure h P))) :
    rieszPopLoss Mh (pushMeasure h P) ηα =
      ∫ p : 𝒳 × ℝ, (ηα (h p.1) - alphaRep M hP hY.1 h (h p.1)) ^ 2 ∂P -
        ∫ p : 𝒳 × ℝ, alphaRep M hP hY.1 h (h p.1) ^ 2 ∂P := by
  have : IsProbabilityMeasure P := hY.1
  have : IsAutoDMLOperator (pushModel h calP) Mh := prop_rep_functional_operator M Mh h hrep
  have hPZ : pushMeasure h P ∈ pushModel h calP := (mem_pushModel_iff).mpr ⟨P, hP, rfl⟩
  have hprobZ : IsProbabilityMeasure (pushMeasure h P) := inferInstance
  have hae := ae_of_ae_map measurable_fst.aemeasurable
    (prop_rep_functional_rieszRep M Mh h hrep hP hY hPZ hprobZ)
  rw [rieszPopLoss_eq_sq_error_sub Mh hPZ (P := pushMeasure h P) hη hη_lp,
    integral_congr_ae (hae.mono fun q hq ↦ congrArg (fun t ↦ (ηα q.1 - t) ^ 2) hq),
    integral_congr_ae (hae.mono fun q hq ↦ congrArg (· ^ 2) hq),
    integral_pushMeasure_fst hrep.measurable_h (P := P)
      (f := fun z ↦ (ηα z - alphaRep M hP hY.1 h z) ^ 2)
      ((hη.sub (measurable_alphaRep M hP hY.1 h)).pow_const 2),
    integral_pushMeasure_fst hrep.measurable_h (P := P)
      (f := fun z ↦ alphaRep M hP hY.1 h z ^ 2) ((measurable_alphaRep M hP hY.1 h).pow_const 2)]

theorem empTmleLoss_zero {𝒳 ι : Type*} (I : Finset ι) (sample : ι → 𝒳 × ℝ)
    (γ α : 𝒳 → ℝ) : empTmleLoss I sample γ α 0 = empMseLoss I sample γ := by
  rw [empTmleLoss_def, tmleModifiedFn_zero]
/-- Exact quadratic expansion of `empTmleLoss` in $\varepsilon$. -/
theorem empTmleLoss_eq_expansion {𝒳 ι : Type*} (I : Finset ι) (sample : ι → 𝒳 × ℝ)
    (γ α : 𝒳 → ℝ) (ε : ℝ) :
    empTmleLoss I sample γ α ε = empMseLoss I sample γ -
      2 * ε * empAvg I (fun i ↦ α (sample i).1 * ((sample i).2 - γ (sample i).1)) +
      ε ^ 2 * empAvg I (fun i ↦ α (sample i).1 ^ 2) := by
  rw [empTmleLoss_def, empMseLoss_def]
  simp only [tmleModifiedFn_apply, show ∀ y g a : ℝ, (y - (g + ε * a)) ^ 2 =
    ((y - g) ^ 2 - 2 * ε * (a * (y - g))) + ε ^ 2 * a ^ 2 from fun _ _ _ ↦ by ring,
    empAvg_add, empAvg_sub, empAvg_const_mul]; rfl
theorem empRieszNetLoss_eq_add_tmle {𝒳 𝒵 ι : Type*} (I : Finset ι) (Mh : (𝒵 → ℝ) → (𝒵 → ℝ))
    (h : 𝒳 → 𝒵) (sample : ι → 𝒳 × ℝ) (ηγ ηα : 𝒵 → ℝ) (ε lamMSE lamRiesz lamTMLE : ℝ) :
    empRieszNetLoss I Mh h sample ηγ ηα ε lamMSE lamRiesz lamTMLE =
      (lamMSE + lamTMLE) * empMseLoss I sample (ηγ ∘ h) +
        lamRiesz * empRieszLoss I Mh h sample ηα +
        lamTMLE * (-2 * ε * empAvg I (fun i ↦ (ηα ∘ h) (sample i).1 *
            ((sample i).2 - (ηγ ∘ h) (sample i).1)) +
          ε ^ 2 * empAvg I (fun i ↦ (ηα ∘ h) (sample i).1 ^ 2)) := by
  rw [empRieszNetLoss_def, empTmleLoss_eq_expansion]; ring

/-- **RieszNet Hypothesis 2**: at $\varepsilon = 0$, the RieszNet loss
depends on $(\lambda_{\mathrm{MSE}}, \lambda_{\mathrm{TMLE}})$ solely through
$\lambda_{\mathrm{MSE}} + \lambda_{\mathrm{TMLE}}$. -/
theorem rieszNetLoss_tradeoff_at_zero {𝒳 𝒵 ι : Type*} (I : Finset ι) (Mh : (𝒵 → ℝ) → (𝒵 → ℝ))
    (h : 𝒳 → 𝒵) (sample : ι → 𝒳 × ℝ) (ηγ ηα : 𝒵 → ℝ)
    {lamMSE lamTMLE lamMSE' lamTMLE' lamRiesz : ℝ}
    (hsum : lamMSE + lamTMLE = lamMSE' + lamTMLE') :
    empRieszNetLoss I Mh h sample ηγ ηα 0 lamMSE lamRiesz lamTMLE =
      empRieszNetLoss I Mh h sample ηγ ηα 0 lamMSE' lamRiesz lamTMLE' := by
  simp only [empRieszNetLoss_eq_add_tmle, hsum]; ring

/-- **RieszNet Hypothesis 1**: when $\lambda_{\mathrm{Riesz}} = 0$ and
$\varepsilon = 0$, `empRieszNetLoss` reduces to `(lamMSE + lamTMLE) * empMseLoss`. -/
theorem rieszNetLoss_eq_mse_of_zero_riesz_zero_eps {𝒳 𝒵 ι : Type*} (I : Finset ι)
    (Mh : (𝒵 → ℝ) → (𝒵 → ℝ)) (h : 𝒳 → 𝒵) (sample : ι → 𝒳 × ℝ) (ηγ ηα : 𝒵 → ℝ)
    (lamMSE lamTMLE : ℝ) :
    empRieszNetLoss I Mh h sample ηγ ηα 0 lamMSE 0 lamTMLE =
      (lamMSE + lamTMLE) * empMseLoss I sample (ηγ ∘ h) := by
  rw [empRieszNetLoss_eq_add_tmle]; ring
theorem rieszNetLoss_minimizer_iff_mse_minimizer {𝒳 𝒵 ι : Type*} (I : Finset ι)
    (Mh : (𝒵 → ℝ) → (𝒵 → ℝ)) (h : 𝒳 → 𝒵) (sample : ι → 𝒳 × ℝ) (ηγ ηα : 𝒵 → ℝ)
    {lamMSE lamTMLE : ℝ} (hpos : 0 < lamMSE + lamTMLE) (C : ((𝒵 → ℝ) × (𝒳 → 𝒵)) → Prop) :
    (∀ η' h', C (η', h') → empRieszNetLoss I Mh h sample ηγ ηα 0 lamMSE 0 lamTMLE ≤
        empRieszNetLoss I Mh h' sample η' ηα 0 lamMSE 0 lamTMLE) ↔
      (∀ η' h', C (η', h') → empMseLoss I sample (ηγ ∘ h) ≤ empMseLoss I sample (η' ∘ h')) := by
  simp only [rieszNetLoss_eq_mse_of_zero_riesz_zero_eps, mul_le_mul_iff_right₀ hpos]

/-- Concrete non-trivial `SharedTrunkNet` witness with two trunk layers, one active neuron (`0`),
one group-LASSO-pruned neuron (`1`), and linear outcome/Riesz heads. -/
theorem exists_sharedTrunkNet_witness :
    ∃ (N : SharedTrunkNet 2 2 2) (sample : Fin 2 → (Fin 2 → ℝ) × ℝ),
      N.AllMeasurable ∧ N.incomingWeights 0 ≠ 0 ∧ N.incomingWeights 1 = 0 ∧
      N.activeNeurons = {0} ∧ (∀ x, coordProj N.activeNeurons (N.trunkMap x) = N.trunkMap x) ∧
      0 < empGroupLassoPenalty 1 N.incomingWeights ∧
      empOutcomeAdaptedLoss Finset.univ sample 1 N =
        empMseLoss Finset.univ sample N.gammaFn + empGroupLassoPenalty 1 N.incomingWeights := by
  let L1 : NeuralLayer 2 2 := ⟨fun i k ↦ if i = 0 ∧ k = 0 then 1 else 0, fun _ ↦ 0, (· ^ 2)⟩
  let N : SharedTrunkNet 2 2 2 :=
    { trunkPre := .comp (.id 2) ⟨fun i k ↦ if i = k then 1 else 0, fun _ ↦ 0, (max · 0)⟩
      trunkOut := L1
      outcomeBranch := ⟨2, .id 2, ⟨fun i ↦ if i = 0 then 1 else 0, 0⟩⟩
      rieszBranch := ⟨2, .id 2, ⟨fun i ↦ if i = 0 then 1 else 0, 0⟩⟩ }
  have hm : N.AllMeasurable := by
    simp only [N, SharedTrunkNet.AllMeasurable, BranchHead.AllMeasurable,
      FeedforwardNet.AllMeasurable]
    exact ⟨⟨trivial, measurable_id.max measurable_const⟩, measurable_id.pow_const 2,
      trivial, trivial⟩
  have hw0 : N.incomingWeights 0 ≠ 0 := fun h ↦ by
    simpa [N, L1, SharedTrunkNet.incomingWeights] using congrArg
      (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have hw1 : N.incomingWeights 1 = 0 := by ext k; simp [N, L1, SharedTrunkNet.incomingWeights]
  have hact : N.activeNeurons = {0} := by ext j; fin_cases j <;> simp [hw0, hw1]
  refine ⟨N, fun i ↦ if i = 0 then (![1, 0], 1) else (![0, 1], 0), hm, hw0, hw1, hact,
    fun x ↦ N.coordProj_activeNeurons_trunkMap (fun j hj ↦ by
      fin_cases j; exacts [False.elim (hw0 (norm_eq_zero.mp hj)), by simp [N, L1]]) x, ?_, rfl⟩
  rw [empGroupLassoPenalty_def, one_mul, Fin.sum_univ_two]
  linarith [norm_pos_iff.mpr hw0, norm_nonneg (N.incomingWeights 1)]
end NeuralNetTheorems
end Papers.arxiv_2607_03351
