module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Han, Vicki Modisette, Ting Li, Akidul
   Haque, "Empirical-Bayes Elastic-Net Computation for Exponential Random Graph Models",
   arXiv:2608.25280 (v1), https://arxiv.org/abs/2608.25280. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25280.CompactDomainDefs
public import Papers.arxiv_2608_25280.GaussianAndAuxKernel
public import PaperLib.Probability.Coupling.DriftDoeblinErgodicity

import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Compact-Domain Algorithm 1 Contraction, Invariance, and Perturbation Bounds

Formalizes compact-domain Algorithm 1, Theorem 3, uniform Doeblin minorization and unconditional
Dobrushin contraction $\tau(P_{\mathrm{box}}) < 1$, and the sharp $H$-chain Proposition 2 from
Section 3 of
`arXiv:2608.25280v1` on `Fin H → BoxChainState p R δ T`. The genuine $3$-node ERGM non-vacuity
witness appears in `CompactDomainWitness.lean`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2608_25280

/-! ### 1. Truncated Algorithm 1 Invariance and One-Step Perturbation Bound -/

private lemma trunc_gen_exchange_flux_symm {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {π_prior : (Fin p → ℝ) → ℝ} (hπ : ∀ θ, 0 < π_prior θ)
    {q : (Fin p → ℝ) → (Fin p → ℝ) → ℝ} (hq_nn : ∀ θ θ', 0 ≤ q θ θ')
    (hq_symm : ∀ θ θ', q θ θ' = q θ' θ) (θ θ' : Fin p → ℝ) :
    (ergmProb s θ y * π_prior θ) * q θ θ' *
        genAuxExpectedAcceptProb s y π_prior q (fun u v ↦ ergmProb s u v) θ θ' =
      (ergmProb s θ' y * π_prior θ') * q θ' θ *
        genAuxExpectedAcceptProb s y π_prior q (fun u v ↦ ergmProb s u v) θ' θ := by
  have hterm : ∀ u v : Fin p → ℝ, ∀ y' : 𝒴, (ergmProb s u y * π_prior u) * q u v *
        (ergmProb s v y' * exchangeAcceptProb s y y' π_prior q u v) =
      min ((ergmProb s u y * π_prior u) * q u v * ergmProb s v y')
        ((ergmProb s v y * π_prior v) * q v u * ergmProb s u y') := fun u v y' ↦ by
    rw [← mul_assoc, exchangeAcceptProb_def, exchangeRatio_def, mul_min_of_nonneg _ _
      (mul_nonneg (mul_nonneg (mul_nonneg (ergmProb_pos s u y).le (hπ u).le) (hq_nn u v))
        (ergmProb_pos s v y').le), mul_one]
    congr 1; rcases eq_or_lt_of_le (hq_nn u v) with hq0 | hq_pos
    · simp [← hq0, ← hq_symm u v]
    · have hZu := ergmPartition_ne_zero s u; have hZv := ergmPartition_ne_zero s v
      have hexp : Real.exp (dotProduct (u - v) (s y' - s y)) * Real.exp (dotProduct u (s y)) *
            Real.exp (dotProduct v (s y')) =
          Real.exp (dotProduct v (s y)) * Real.exp (dotProduct u (s y')) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, sub_dotProduct, dotProduct_sub,
          dotProduct_sub]; congr 1; ring
      simp only [ergmProb_def]
      calc _ = (Real.exp (dotProduct (u - v) (s y' - s y)) * Real.exp (dotProduct u (s y)) *
              Real.exp (dotProduct v (s y'))) * π_prior v * q v u /
              (ergmPartition s u * ergmPartition s v) := by
            field_simp [hZu, hZv, (hπ u).ne', hq_pos.ne']
        _ = _ := by rw [hexp]; field_simp [hZu, hZv]
  simp_rw [genAuxExpectedAcceptProb_def, Finset.mul_sum, hterm]
  exact Finset.sum_congr rfl fun _ _ ↦ min_comm _ _

/-- Joint measurability of the truncated stage-1 expected exchange acceptance probability on
`BoxTheta p R × BoxTheta p R`. -/
theorem measurable_truncExchangeAccept_pair {𝒴 : Type*} [Fintype 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) (lam2 γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ : Measurable φ)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (R : ℝ) (t_h : Fin p → ℝ) (θpop : Fin H → Fin p → ℝ) (h : Fin H) :
    Measurable (Function.uncurry fun θ θ' : BoxTheta p R ↦
      ENNReal.ofReal (genAuxExpectedAcceptProb s y (condGaussPrior lam2 t_h)
        (popDEProposalDensity γ φ θpop h) μ_aux θ.1 θ'.1)) := by
  refine ENNReal.measurable_ofReal.comp ?_
  have hm1 : Measurable fun r : BoxTheta p R × BoxTheta p R ↦ r.1.1 :=
    measurable_subtype_coe.comp measurable_fst
  have hm2 : Measurable fun r : BoxTheta p R × BoxTheta p R ↦ r.2.1 :=
    measurable_subtype_coe.comp measurable_snd
  have hq := (measurable_popDEProposalDensity_box γ hφ θpop h).comp (hm1.prodMk hm2)
  have hq_rev := (measurable_popDEProposalDensity_box γ hφ θpop h).comp (hm2.prodMk hm1)
  change Measurable fun r : BoxTheta p R × BoxTheta p R ↦ genAuxExpectedAcceptProb s y
    (condGaussPrior lam2 t_h) (popDEProposalDensity γ φ θpop h) μ_aux r.1.1 r.2.1
  simp_rw [genAuxExpectedAcceptProb_def, exchangeAcceptProb_def, exchangeRatio_def]
  exact Finset.measurable_sum Finset.univ fun y' _ ↦ ((hμ y').comp hm2).mul (measurable_const.min
    (((Real.continuous_exp.measurable.comp ((Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_pi_apply j).mul measurable_const).comp (hm1.sub hm2))).mul
      (((continuous_condGaussPrior lam2 t_h).measurable.comp hm2).div
        ((continuous_condGaussPrior lam2 t_h).measurable.comp hm1))).mul (hq_rev.div hq)))

/-- Detailed balance of ideal `truncStageOneCondKernel` with respect to
`truncCondThetaKernel s y lam2 R δ T t_h`. -/
theorem isReversible_truncStageOneCondKernel {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam2 : ℝ} (hlam2 : 0 < lam2) (hH : 3 ≤ H) (γ : ℝ)
    {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    (hφ_symm : ∀ u : Fin p → ℝ, φ (-u) = φ u) (R δ T : ℝ) (h : Fin H)
    (z : Fin H → BoxChainState p R δ T) (t_h : BoxLatent p δ T) :
    (truncStageOneCondKernel s y lam2 γ hφ_meas (fun θ' y' ↦ ergmProb s θ' y') R δ T h z
      t_h).IsReversible (truncCondThetaKernel s y lam2 R δ T t_h) := by
  let θpop := fun i ↦ (z i).1.1; let q := popDEProposalDensity γ φ θpop h
  let w : BoxTheta p R → ℝ := fun θ ↦ ergmProb s θ.1 y * condGaussPrior lam2 t_h.1 θ.1
  let α : BoxTheta p R → BoxTheta p R → ℝ≥0∞ := fun θ θ' ↦ ENNReal.ofReal
    (genAuxExpectedAcceptProb s y (condGaussPrior lam2 t_h.1) q (fun u v ↦ ergmProb s u v)
      θ.1 θ'.1)
  have hαE := measurable_truncExchangeAccept_pair s y lam2 γ hφ_meas
    (fun y' ↦ (continuous_ergmProb s y').measurable) R t_h.1 θpop h
  have hwE : Measurable fun θ : BoxTheta p R ↦ ENNReal.ofReal (w θ) :=
    ENNReal.measurable_ofReal.comp
      (((continuous_ergmProb s y).measurable.comp measurable_subtype_coe).mul
        ((continuous_condGaussPrior lam2 t_h.1).measurable.comp measurable_subtype_coe))
  have hqE : Measurable fun r : BoxTheta p R × BoxTheta p R ↦ ENNReal.ofReal (q r.1.1 r.2.1) :=
    ENNReal.measurable_ofReal.comp ((measurable_popDEProposalDensity_box γ hφ_meas θpop h).comp
      ((measurable_subtype_coe.comp measurable_fst).prodMk
        (measurable_subtype_coe.comp measurable_snd)))
  have := isMarkovKernel_truncBoxProposalKernel R hH γ hφ_meas hφ_nn hφ_int hφ_one θpop h
  rw [truncCondThetaKernel_apply, ProbabilityTheory.normalizedDensityMeasure_def]
  refine isReversible_smul_measure ?_ _; rw [truncStageOneCondKernel_def]
  refine isReversible_acceptRejectKernel_of_accepted hαE fun A B hA hB ↦ ?_
  have hm_int : ∀ S : Set (BoxTheta p R), Measurable fun θ : BoxTheta p R ↦
      ∫⁻ θ' in S, ENNReal.ofReal (q θ.1 θ'.1) * α θ θ' ∂(boxThetaVol p R) :=
    fun S ↦ (hqE.mul hαE).lintegral_prod_right' (ν := (boxThetaVol p R).restrict S)
  have hstep : ∀ S, MeasurableSet S → ∀ θ : BoxTheta p R,
      (∫⁻ θ' in S, α θ θ' ∂(truncBoxProposalKernel R γ hφ_meas θpop h θ)) =
      (∫⁻ θ' in S, ENNReal.ofReal (q θ.1 θ'.1) * α θ θ' ∂(boxThetaVol p R)) + S.indicator
        (fun x ↦ (1 - ∫⁻ θ', ENNReal.ofReal (q x.1 θ'.1) ∂(boxThetaVol p R)) * α x x) θ :=
    fun S hS θ ↦ by rw [setLIntegral_truncBoxProposal R γ hφ_meas θpop h θ hS hαE.of_uncurry_left]
                    congr 1; dsimp only [q, α]; by_cases hθ : θ ∈ S <;> simp [hθ]
  rw [lintegral_congr (hstep B hB), lintegral_congr (hstep A hA),
    lintegral_add_left (hm_int B), lintegral_add_left (hm_int A)]
  congr 1
  · rw [setLIntegral_withDensity_eq_setLIntegral_mul (boxThetaVol p R) hwE (hm_int B) hA,
      setLIntegral_withDensity_eq_setLIntegral_mul (boxThetaVol p R) hwE (hm_int A) hB]
    simp only [Pi.mul_apply]
    let F : BoxTheta p R → BoxTheta p R → ℝ≥0∞ :=
      fun θ θ' ↦ ENNReal.ofReal (w θ) * ENNReal.ofReal (q θ.1 θ'.1) * α θ θ'
    have hpull : ∀ S T : Set (BoxTheta p R), (∫⁻ θ in S, ENNReal.ofReal (w θ) *
          ∫⁻ θ' in T, ENNReal.ofReal (q θ.1 θ'.1) * α θ θ' ∂(boxThetaVol p R) ∂(boxThetaVol p R)) =
        ∫⁻ θ in S, ∫⁻ θ' in T, F θ θ' ∂(boxThetaVol p R) ∂(boxThetaVol p R) :=
      fun S T ↦ lintegral_congr fun θ ↦ by
        rw [← lintegral_const_mul (ENNReal.ofReal (w θ)) (show Measurable fun θ' : BoxTheta p R ↦
          ENNReal.ofReal (q θ.1 θ'.1) * α θ θ' from
          (hqE.comp (measurable_const.prodMk measurable_id)).mul hαE.of_uncurry_left)]
        exact lintegral_congr fun θ' ↦ (mul_assoc _ _ _).symm
    have hsymm : ∀ θ θ' : BoxTheta p R, F θ θ' = F θ' θ := fun θ θ' ↦ by
      have hw := mul_nonneg (ergmProb_pos s θ.1 y).le (condGaussPrior_pos hlam2 t_h.1 θ.1).le
      have hw' := mul_nonneg (ergmProb_pos s θ'.1 y).le (condGaussPrior_pos hlam2 t_h.1 θ'.1).le
      dsimp only [F, α, w]; rw [← ENNReal.ofReal_mul hw, ← ENNReal.ofReal_mul (mul_nonneg hw
        (popDEProposalDensity_nonneg γ hφ_nn θpop h θ.1 θ'.1)), ← ENNReal.ofReal_mul hw',
        ← ENNReal.ofReal_mul (mul_nonneg hw' (popDEProposalDensity_nonneg γ hφ_nn θpop h _ _)),
        trunc_gen_exchange_flux_symm s y (condGaussPrior_pos hlam2 t_h.1)
          (popDEProposalDensity_nonneg γ hφ_nn θpop h) (popDEProposalDensity_symm γ hφ_symm θpop h)]
    rw [hpull A B, hpull B A, lintegral_congr fun θ ↦ lintegral_congr fun θ' ↦ hsymm θ θ']
    exact lintegral_lintegral_swap ((((hwE.comp measurable_snd).mul (hqE.comp measurable_swap)).mul
      (hαE.comp measurable_swap)).aemeasurable)
  · rw [← lintegral_indicator hA, ← lintegral_indicator hB]; congr 1; ext θ
    by_cases hθA : θ ∈ A <;> by_cases hθB : θ ∈ B <;> simp [hθA, hθB]

/-- Compact-domain $H$-chain Algorithm 1 population exchange–Gibbs kernel on
`Fin H → BoxChainState p R δ T` with auxiliary law `μ_aux`. -/
def truncPopExchangeGibbsKernel {𝒴 : Type*} [Fintype 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_aux θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_aux θ' y' = 1)
    (R : ℝ) {δ T : ℝ} (hδ : 0 < δ) (hδT : 1 + δ < T) :
    Kernel (Fin H → BoxChainState p R δ T) (Fin H → BoxChainState p R δ T) :=
  have := isMarkovKernel_truncPopChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int
    hφ_one hμ_meas hμ_nn hμ_sum R hδ hδT
  sequentialPopKernel (truncPopChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
    hμ_meas hμ_nn hμ_sum R hδ hδT) (measurable_truncPopChainSliceKernel_diag s y hlam1 hlam2 hH γ
    hφ_meas hφ_nn hφ_int hφ_one hμ_meas hμ_nn hμ_sum R hδ hδT) (List.finRange H)

theorem truncPopExchangeGibbsKernel_def {𝒴 : Type*} [Fintype 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_aux θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_aux θ' y' = 1)
    (R : ℝ) {δ T : ℝ} (hδ : 0 < δ) (hδT : 1 + δ < T) :
    truncPopExchangeGibbsKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
        hμ_meas hμ_nn hμ_sum R hδ hδT =
      @sequentialPopKernel H (BoxChainState p R δ T) _
        (truncPopChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
          hμ_meas hμ_nn hμ_sum R hδ hδT)
        (isMarkovKernel_truncPopChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
          hμ_meas hμ_nn hμ_sum R hδ hδT)
        (measurable_truncPopChainSliceKernel_diag s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
          hμ_meas hμ_nn hμ_sum R hδ hδT) (List.finRange H) := by
  rw [truncPopExchangeGibbsKernel]

/-- Compact-domain ideal $H$-chain Algorithm 1 population exchange–Gibbs kernel on
`Fin H → BoxChainState p R δ T`. -/
def idealTruncPopExchangeGibbsKernel {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    (R : ℝ) {δ T : ℝ} (hδ : 0 < δ) (hδT : 1 + δ < T) :
    Kernel (Fin H → BoxChainState p R δ T) (Fin H → BoxChainState p R δ T) :=
  truncPopExchangeGibbsKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
    (fun y' ↦ (continuous_ergmProb s y').measurable)
    (fun θ' y' ↦ (ergmProb_pos s θ' y').le) (fun θ' ↦ sum_ergmProb s θ') R hδ hδT

theorem idealTruncPopExchangeGibbsKernel_def {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    (R : ℝ) {δ T : ℝ} (hδ : 0 < δ) (hδT : 1 + δ < T) :
    idealTruncPopExchangeGibbsKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one R hδ hδT =
      truncPopExchangeGibbsKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
        (fun y' ↦ (continuous_ergmProb s y').measurable)
        (fun θ' y' ↦ (ergmProb_pos s θ' y').le) (fun θ' ↦ sum_ergmProb s θ') R hδ hδT := by
  rw [idealTruncPopExchangeGibbsKernel]

instance isMarkovKernel_truncPopExchangeGibbsKernel {𝒴 : Type*} [Fintype 𝒴]
    {p H : ℕ} (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_aux θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_aux θ' y' = 1)
    (R : ℝ) {δ T : ℝ} (hδ : 0 < δ) (hδT : 1 + δ < T) :
    IsMarkovKernel (truncPopExchangeGibbsKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
      hμ_meas hμ_nn hμ_sum R hδ hδT) := by
  have := isMarkovKernel_truncPopChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int
    hφ_one hμ_meas hμ_nn hμ_sum R hδ hδT
  rw [truncPopExchangeGibbsKernel_def]; exact isMarkovKernel_sequentialPopKernel _ _ _

instance isMarkovKernel_idealTruncPopExchangeGibbsKernel {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    {p H : ℕ} (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    (R : ℝ) {δ T : ℝ} (hδ : 0 < δ) (hδT : 1 + δ < T) :
    IsMarkovKernel (idealTruncPopExchangeGibbsKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn
      hφ_int hφ_one R hδ hδT) :=
  isMarkovKernel_truncPopExchangeGibbsKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
    (fun y' ↦ (continuous_ergmProb s y').measurable)
    (fun θ' y' ↦ (ergmProb_pos s θ' y').le) (fun θ' ↦ sum_ergmProb s θ') R hδ hδT

private lemma measurable_update_box {H : ℕ} {E : Type*} [MeasurableSpace E]
    (z : Fin H → E) (j : Fin H) : Measurable (Function.update z j) :=
  measurable_pi_iff.mpr fun i ↦ if hi : i = j then by
      subst hi; simp only [Function.update_self]; exact measurable_id
    else by simp [hi]

private lemma box_sequentialPopKernel_map_eval_of_notMem {H : ℕ} {E : Type*} [MeasurableSpace E]
    (κs : ∀ _ : Fin H, (Fin H → E) → Kernel E E) [∀ h z, IsMarkovKernel (κs h z)]
    (hκs : ∀ h : Fin H, Measurable (fun z : Fin H → E ↦ κs h z (z h))) :
    ∀ {L : List (Fin H)} {k : Fin H} (_ : k ∉ L) (z : Fin H → E),
      (sequentialPopKernel κs hκs L z).map (fun w ↦ w k) = Measure.dirac (z k)
  | [], k, _, z => by
      rw [sequentialPopKernel_nil, Kernel.id_apply, Measure.map_dirac' (measurable_pi_apply k)]
  | j :: js, k, hk, z => by
      have hkj : k ≠ j := fun h ↦ hk (h ▸ List.mem_cons_self)
      have := isMarkovKernel_coordUpdateKernel j (κs j) (hκs j)
      have := isMarkovKernel_sequentialPopKernel κs hκs js; ext S hS
      rw [sequentialPopKernel_cons, Kernel.comp_apply, Measure.map_apply (measurable_pi_apply k) hS,
        Measure.bind_apply ((measurable_pi_apply k) hS)
          (sequentialPopKernel κs hκs js).aemeasurable,
        coordUpdateKernel_apply, lintegral_map ((sequentialPopKernel κs hκs js).measurable_coe
          ((measurable_pi_apply k) hS)) (measurable_update_box z j)]
      simp_rw [show ∀ x : E, sequentialPopKernel κs hκs js (Function.update z j x)
          ((fun w : Fin H → E ↦ w k) ⁻¹' S) = Measure.dirac (z k) S from fun x ↦ by
        rw [← Measure.map_apply (measurable_pi_apply k) hS,
          box_sequentialPopKernel_map_eval_of_notMem κs hκs (fun h ↦ hk (List.mem_cons_of_mem j h)),
          Function.update_of_ne hkj], lintegral_const, measure_univ, mul_one]

private lemma box_sequentialPopKernel_first_coord_apply {H : ℕ} {E : Type*} [MeasurableSpace E]
    (κs : ∀ _ : Fin H, (Fin H → E) → Kernel E E) [∀ h z, IsMarkovKernel (κs h z)]
    (hκs : ∀ h : Fin H, Measurable (fun z : Fin H → E ↦ κs h z (z h)))
    {k : Fin H} {hs : List (Fin H)} (hk : k ∉ hs) (z : Fin H → E)
    {A : Set E} (hA : MeasurableSet A) :
    sequentialPopKernel κs hκs (k :: hs) z {w : Fin H → E | w k ∈ A} = κs k z (z k) A := by
  have := isMarkovKernel_sequentialPopKernel κs hκs hs
  rw [sequentialPopKernel_cons, Kernel.comp_apply]
  change (sequentialPopKernel κs hκs hs ∘ₘ coordUpdateKernel k (κs k) (hκs k) z)
    ((fun w : Fin H → E ↦ w k) ⁻¹' A) = _
  rw [Measure.bind_apply (hA.preimage (measurable_pi_apply k))
      (sequentialPopKernel κs hκs hs).aemeasurable, coordUpdateKernel_apply,
    lintegral_map ((sequentialPopKernel κs hκs hs).measurable_coe
      (hA.preimage (measurable_pi_apply k))) (measurable_update_box z k)]
  simp_rw [show ∀ x : E, sequentialPopKernel κs hκs hs (Function.update z k x)
      ((fun w ↦ w k) ⁻¹' A) = A.indicator (1 : E → ℝ≥0∞) x from fun x ↦ by
    rw [← Measure.map_apply (measurable_pi_apply k) hA,
      box_sequentialPopKernel_map_eval_of_notMem κs hκs hk _, Function.update_self,
      Measure.dirac_apply' _ hA], lintegral_indicator hA]
  simp only [Pi.one_apply, setLIntegral_one]

private lemma finRange_eq_head_cons_box {H : ℕ} (hH : 0 < H) :
    List.finRange H = ⟨0, hH⟩ :: (List.finRange H).tail ∧ ⟨0, hH⟩ ∉ (List.finRange H).tail := by
  have h0 : (List.finRange H)[0]? = some ⟨0, hH⟩ := by simp [hH]
  cases hfr : List.finRange H with
  | nil => simp [hfr] at h0
  | cons _ _ =>
      rw [hfr, List.getElem?_cons_zero, Option.some.injEq] at h0
      have hnd := List.nodup_finRange H; rw [hfr, h0, List.nodup_cons] at hnd
      exact ⟨by simp [h0], hnd.1⟩

theorem truncPopExchangeGibbsKernel_head_apply {𝒴 : Type*} [Fintype 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_aux θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_aux θ' y' = 1)
    (R : ℝ) {δ T : ℝ} (hδ : 0 < δ) (hδT : 1 + δ < T)
    (z : Fin H → BoxChainState p R δ T) {S : Set (BoxTheta p R)} (hS : MeasurableSet S) :
    truncPopExchangeGibbsKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
        hμ_meas hμ_nn hμ_sum R hδ hδT z {w | (w ⟨0, by omega⟩).1 ∈ S} =
      truncStageOneCondKernel s y lam2 γ hφ_meas μ_aux R δ T ⟨0, by omega⟩ z
        (z ⟨0, by omega⟩).2 (z ⟨0, by omega⟩).1 S := by
  have := isMarkovKernel_truncPopChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int
    hφ_one hμ_meas hμ_nn hμ_sum R hδ hδT
  obtain ⟨hcons, hnot⟩ := finRange_eq_head_cons_box (by omega : 0 < H)
  rw [truncPopExchangeGibbsKernel_def, hcons]
  exact (box_sequentialPopKernel_first_coord_apply _ _ hnot z (hS.preimage measurable_fst)).trans
    (by rw [← Measure.map_apply measurable_fst hS, truncPopChainSliceKernel_map_fst])

theorem idealTruncPopExchangeGibbsKernel_head_apply {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    {p H : ℕ} (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    (R : ℝ) {δ T : ℝ} (hδ : 0 < δ) (hδT : 1 + δ < T)
    (z : Fin H → BoxChainState p R δ T) {S : Set (BoxTheta p R)} (hS : MeasurableSet S) :
    idealTruncPopExchangeGibbsKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
        R hδ hδT z {w | (w ⟨0, by omega⟩).1 ∈ S} =
      truncStageOneCondKernel s y lam2 γ hφ_meas (fun θ' y' ↦ ergmProb s θ' y') R δ T
        ⟨0, by omega⟩ z (z ⟨0, by omega⟩).2 (z ⟨0, by omega⟩).1 S :=
  truncPopExchangeGibbsKernel_head_apply s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
    (fun y' ↦ (continuous_ergmProb s y').measurable)
    (fun θ' y' ↦ (ergmProb_pos s θ' y').le) (fun θ' ↦ sum_ergmProb s θ') R hδ hδT z hS

/-- **Theorem 3** (`\label{thm:ideal-population-invariance}`, compact-domain Algorithm 1):
for $\lambda_1, \lambda_2 > 0$, $H \ge 3$, symmetric $\varphi$, and box bounds $R > 0$,
$\delta > 0$, $1 + \delta < T$, `idealTruncPopExchangeGibbsKernel` leaves the $H$-fold product
truncated augmented posterior invariant. -/
theorem theorem_ideal_truncPop_invariance {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    (hφ_symm : ∀ u : Fin p → ℝ, φ (-u) = φ u)
    {R δ T : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hδT : 1 + δ < T) :
    (idealTruncPopExchangeGibbsKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
        R hδ hδT).Invariant
      (Measure.pi fun _ : Fin H ↦ truncErgmAugPosteriorMeasure s y lam1 lam2 R δ T) := by
  let hμm := fun y' ↦ (continuous_ergmProb s y').measurable
  let hμn := fun θ' y' ↦ (ergmProb_pos s θ' y').le; let hμs := fun θ' ↦ sum_ergmProb s θ'
  have := isProbabilityMeasure_truncErgmAugPosteriorMeasure s y hlam1 hlam2 hR hδ hδT
  have := isMarkovKernel_truncPopChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int
    hφ_one hμm hμn hμs R hδ hδT
  have hindep : ∀ (h : Fin H) (z : Fin H → BoxChainState p R δ T) (x : BoxChainState p R δ T),
      truncPopChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one hμm hμn hμs
        R hδ hδT h (Function.update z h x) =
      truncPopChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one hμm hμn hμs
        R hδ hδT h z := fun h z x ↦ by
    have hfn : popDEProposalDensity γ φ (fun i ↦ ((Function.update z h x) i).1.1) h =
        popDEProposalDensity γ φ (fun i ↦ (z i).1.1) h := by
      ext θh θh'; rw [popDEProposalDensity_def, popDEProposalDensity_def]
      refine congrArg _ (Finset.sum_congr rfl fun q hq ↦ ?_); rw [mem_admissiblePairs] at hq
      rw [Function.update_of_ne hq.2.1, Function.update_of_ne hq.2.2]
    have hprop_k : truncBoxProposalKernel R γ hφ_meas (fun i ↦ ((Function.update z h x) i).1.1) h =
        truncBoxProposalKernel R γ hφ_meas (fun i ↦ (z i).1.1) h := by
      ext θ A hA; simp only [truncBoxProposalKernel_apply, hfn]
    have hcond_eq : truncStageOneCondKernel s y lam2 γ hφ_meas (fun θ' y' ↦ ergmProb s θ' y')
          R δ T h (Function.update z h x) =
        truncStageOneCondKernel s y lam2 γ hφ_meas (fun θ' y' ↦ ergmProb s θ' y') R δ T h z := by
      ext t_h θ_h S hS; simp only [truncStageOneCondKernel_def, hfn, hprop_k]
    simp_rw [truncPopChainSliceKernel_def, hcond_eq]
  have hinv_slice : ∀ (h : Fin H) (z : Fin H → BoxChainState p R δ T),
      (truncPopChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one hμm hμn hμs
        R hδ hδT h z).Invariant (truncErgmAugPosteriorMeasure s y lam1 lam2 R δ T) := fun h z ↦ by
    have := isMarkovKernel_truncStageOneCondKernel s y lam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
      hμm hμn hμs R δ T h z
    have := isMarkovKernel_const_truncCondLatentKernel (p := p) hlam1 hlam2 R hδ hδT
    have := isMarkovKernel_truncCondLatentKernel (p := p) hlam1 hlam2 R hδ hδT
    have := isProbabilityMeasure_truncLatentMarginal s y hlam1 hlam2 hR hδ hδT
    have := isMarkovKernel_truncCondThetaKernel s y hlam2 hR hδ (T := T)
    have := isProbabilityMeasure_truncThetaMarginal s y hlam1 hlam2 hR hδ hδT
    have h1 : (stageOneThetaKernel (truncStageOneCondKernel s y lam2 γ hφ_meas
        (fun θ' y' ↦ ergmProb s θ' y') R δ T h z) (measurable_truncStageOneCondKernel_uncurry
        s y lam2 hH γ hφ_meas hφ_nn hφ_int hφ_one hμm R δ T h z)).Invariant
        (truncErgmAugPosteriorMeasure s y lam1 lam2 R δ T) := by
      rw [truncErgmAugPosteriorMeasure_eq_swap_compProd s y hlam1 hlam2 hR hδ hδT]
      exact invariant_stageOneThetaKernel _ fun t_h ↦ (isReversible_truncStageOneCondKernel s y
        hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one hφ_symm R δ T h z t_h).invariant
    have h2 : (stageTwoLatentKernel (fun θ ↦ Kernel.const (BoxLatent p δ T)
        (truncCondLatentKernel (p := p) lam1 lam2 R δ T θ))
        (measurable_uncurry_truncCondLatentKernel lam1 lam2 R δ T)).Invariant
        (truncErgmAugPosteriorMeasure s y lam1 lam2 R δ T) := by
      rw [truncErgmAugPosteriorMeasure_eq_compProd s y hlam1 hlam2 hR hδ hδT]
      refine invariant_stageTwoLatentKernel _ fun θ ↦ ?_; dsimp only [Kernel.Invariant]; ext A hA
      rw [Measure.bind_apply hA (Kernel.const _ _).aemeasurable]; simp_rw [Kernel.const_apply]
      rw [lintegral_const, measure_univ, mul_one]
    rw [truncPopChainSliceKernel_def]; exact invariant_singleChainGibbsKernel _ _ h1 h2
  rw [idealTruncPopExchangeGibbsKernel_def, truncPopExchangeGibbsKernel_def]
  exact invariant_sequentialPopKernel_pi _ _ hindep hinv_slice (List.finRange H)

private lemma truncStageOneCondKernel_perturbation_le {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam2 : ℝ} (hlam2 : 0 < lam2) (hH : 3 ≤ H) (γ : ℝ)
    {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    {μ_L : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_L θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_L θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_L θ' y' = 1)
    (R δ T : ℝ) {ε_L : ℝ} (hε : 0 ≤ ε_L)
    (htv_aux : ∀ θ' : BoxTheta p R,
      let P_L_aux : Measure 𝒴 := (PMF.ofFintype (fun y' ↦ ENNReal.ofReal (μ_L θ'.1 y')) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun y' _ ↦ hμ_nn θ'.1 y'), hμ_sum θ'.1,
          ENNReal.ofReal_one])).toMeasure
      tvDist P_L_aux (ergmMeasure s θ'.1) ≤ ε_L)
    (h : Fin H) (z : Fin H → BoxChainState p R δ T) :
    tvDist (truncStageOneCondKernel s y lam2 γ hφ_meas μ_L R δ T h z (z h).2 (z h).1)
      (truncStageOneCondKernel s y lam2 γ hφ_meas (fun θ' y' ↦ ergmProb s θ' y') R δ T h z
        (z h).2 (z h).1) ≤ ε_L := by
  let μ_id := fun θ' y' ↦ ergmProb s θ' y'
  have hμ_id_m := fun y' ↦ (continuous_ergmProb s y').measurable
  have hμ_id_nn := fun θ' y' ↦ (ergmProb_pos s θ' y').le; have hμ_id_s := fun θ' ↦ sum_ergmProb s θ'
  let θpop := fun i ↦ (z i).1.1; let q := popDEProposalDensity γ φ θpop h
  have := isMarkovKernel_truncBoxProposalKernel R hH γ hφ_meas hφ_nn hφ_int hφ_one θpop h
  have hα₁ := measurable_truncExchangeAccept_pair s y lam2 γ hφ_meas hμ_meas R (z h).2.1 θpop h
  have hα₂ := measurable_truncExchangeAccept_pair s y lam2 γ hφ_meas hμ_id_m R (z h).2.1 θpop h
  have hdiff : ∀ θ θ' : BoxTheta p R, |(ENNReal.ofReal (genAuxExpectedAcceptProb s y
      (condGaussPrior lam2 (z h).2.1) q μ_L θ.1 θ'.1)).toReal - (ENNReal.ofReal
      (genAuxExpectedAcceptProb s y (condGaussPrior lam2 (z h).2.1) q μ_id θ.1 θ'.1)).toReal| ≤
      ε_L / 2 := fun θ θ' ↦ by
    have hcp := condGaussPrior_pos hlam2 (z h).2.1
    have hqn := popDEProposalDensity_nonneg γ hφ_nn θpop h
    rw [ENNReal.toReal_ofReal (genAuxExpectedAcceptProb_nonneg s y hcp hqn hμ_nn _ _),
      ENNReal.toReal_ofReal (genAuxExpectedAcceptProb_nonneg s y hcp hqn hμ_id_nn _ _)]
    have hbd := abs_sum_mul_sub_le_half_tvDist (hμ_nn θ'.1) (hμ_sum θ'.1) (hμ_id_nn θ'.1)
      (hμ_id_s θ'.1) (fun y' ↦ exchangeAcceptProb_nonneg s y y' (hcp θ.1).le (hcp θ'.1).le
        (hqn _ _) (hqn _ _))
      (fun y' ↦ exchangeAcceptProb_le_one s y y' (condGaussPrior lam2 (z h).2.1) q θ.1 θ'.1)
    have heq : (PMF.ofFintype (fun y' ↦ ENNReal.ofReal (μ_id θ'.1 y')) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun y' _ ↦ hμ_id_nn θ'.1 y'), hμ_id_s θ'.1,
          ENNReal.ofReal_one])).toMeasure = ergmMeasure s θ'.1 := rfl
    rw [heq] at hbd; exact hbd.trans (by linarith [htv_aux θ'])
  rw [truncStageOneCondKernel_def, truncStageOneCondKernel_def]
  exact (tvDist_acceptRejectKernel_le _ hα₁ hα₂
    (fun _ _ ↦ ENNReal.ofReal_le_one.mpr (genAuxExpectedAcceptProb_le_one s y _ _ hμ_nn hμ_sum _ _))
    (fun _ _ ↦ ENNReal.ofReal_le_one.mpr
      (genAuxExpectedAcceptProb_le_one s y _ _ hμ_id_nn hμ_id_s _ _))
    (by positivity) hdiff (z h).1).trans_eq (by ring)

/-- **Proposition 2** (`\label{prop:auxiliary-perturbation}`, compact-domain sharp $H$-chain
one-step bound): $\mathrm{tvDist}(P_{L,\mathrm{box}}(z), P_{\mathrm{box}}(z)) \le H\,\varepsilon_L$.
-/
theorem prop_auxiliary_perturbation_one_step_trunc {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {φ : (Fin p → ℝ) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (hφ_one : ∫ u : Fin p → ℝ, φ u = 1)
    {μ_L : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_L θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_L θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_L θ' y' = 1)
    (R : ℝ) {δ T : ℝ} (hδ : 0 < δ) (hδT : 1 + δ < T) {ε_L : ℝ} (hε : 0 ≤ ε_L)
    (htv_aux : ∀ θ' : BoxTheta p R,
      let P_L_aux : Measure 𝒴 := (PMF.ofFintype (fun y' ↦ ENNReal.ofReal (μ_L θ'.1 y')) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun y' _ ↦ hμ_nn θ'.1 y'), hμ_sum θ'.1,
          ENNReal.ofReal_one])).toMeasure
      tvDist P_L_aux (ergmMeasure s θ'.1) ≤ ε_L) (z : Fin H → BoxChainState p R δ T) :
    tvDist
      (truncPopExchangeGibbsKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
        hμ_meas hμ_nn hμ_sum R hδ hδT z)
      (idealTruncPopExchangeGibbsKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
        R hδ hδT z) ≤ (H : ℝ) * ε_L := by
  let hμm := fun y' ↦ (continuous_ergmProb s y').measurable
  let hμn := fun θ' y' ↦ (ergmProb_pos s θ' y').le; let hμs := fun θ' ↦ sum_ergmProb s θ'
  have := isMarkovKernel_truncPopChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int
    hφ_one hμ_meas hμ_nn hμ_sum R hδ hδT
  have := isMarkovKernel_truncPopChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int
    hφ_one hμm hμn hμs R hδ hδT
  have := isMarkovKernel_const_truncCondLatentKernel (p := p) hlam1 hlam2 R hδ hδT
  have hslice_pert : ∀ (h : Fin H) (z : Fin H → BoxChainState p R δ T),
      tvDist (truncPopChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
          hμ_meas hμ_nn hμ_sum R hδ hδT h z (z h))
        (truncPopChainSliceKernel s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
          hμm hμn hμs R hδ hδT h z (z h)) ≤ ε_L := fun h z ↦ by
    have := isMarkovKernel_truncStageOneCondKernel s y lam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
      hμ_meas hμ_nn hμ_sum R δ T h z
    have := isMarkovKernel_truncStageOneCondKernel s y lam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
      hμm hμn hμs R δ T h z
    let K2 := stageTwoLatentKernel (fun θ ↦ Kernel.const (BoxLatent p δ T)
      (truncCondLatentKernel (p := p) lam1 lam2 R δ T θ))
      (measurable_uncurry_truncCondLatentKernel lam1 lam2 R δ T)
    have : IsMarkovKernel K2 := isMarkovKernel_stageTwoLatentKernel _ _
    have h1_tv := (tvDist_map_le _ _ (measurable_id.prodMk measurable_const :
        Measurable fun θ' : BoxTheta p R ↦ (θ', (z h).2))).trans
      (truncStageOneCondKernel_perturbation_le s y hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
        hμ_meas hμ_nn hμ_sum R δ T hε htv_aux h z)
    rw [truncPopChainSliceKernel_def, truncPopChainSliceKernel_def, singleChainGibbsKernel_def,
      singleChainGibbsKernel_def, Kernel.comp_apply, Kernel.comp_apply, stageOneThetaKernel_apply,
      stageOneThetaKernel_apply]
    exact (ProbabilityTheory.tvDist_comp_le K2 (by simp)).trans h1_tv
  rw [idealTruncPopExchangeGibbsKernel_def, truncPopExchangeGibbsKernel_def,
    truncPopExchangeGibbsKernel_def]
  have hbd := tvDist_sequentialPopKernel_le _ _
    (measurable_truncPopChainSliceKernel_diag s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
      hμ_meas hμ_nn hμ_sum R hδ hδT)
    (measurable_truncPopChainSliceKernel_diag s y hlam1 hlam2 hH γ hφ_meas hφ_nn hφ_int hφ_one
      hμm hμn hμs R hδ hδT) hε hslice_pert (List.finRange H) z
  rwa [List.length_finRange] at hbd

/-! ### 2. General Sequential Sweep Doeblin Minorization -/

private def fillFromList {H : ℕ} {E : Type*} (L : List (Fin H)) (z w : Fin H → E) : Fin H → E :=
  fun i ↦ if i ∈ L then w i else z i

private lemma measurable_fillFromList {H : ℕ} {E : Type*} [MeasurableSpace E]
    (L : List (Fin H)) (z : Fin H → E) : Measurable (fillFromList L z) :=
  measurable_pi_iff.mpr fun i ↦ by
    by_cases hi : i ∈ L <;> simp [fillFromList, hi, measurable_pi_apply, measurable_const]

private lemma measurable_update_pair {H : ℕ} {E : Type*} [MeasurableSpace E] (h : Fin H) :
    Measurable (fun q : E × (Fin H → E) ↦ Function.update q.2 h q.1) :=
  measurable_pi_iff.mpr fun i ↦ if hi : i = h then by
      subst hi; simp only [Function.update_self]; exact measurable_fst
    else by simp_rw [Function.update_of_ne hi]; exact (measurable_pi_apply i).comp measurable_snd

private lemma pi_map_update_eq {H : ℕ} {E : Type*} [MeasurableSpace E]
    (ν₀ : Measure E) [IsProbabilityMeasure ν₀] (h : Fin H) :
    (ν₀.prod (Measure.pi fun _ : Fin H ↦ ν₀)).map
        (fun q : E × (Fin H → E) ↦ Function.update q.2 h q.1) =
      Measure.pi fun _ : Fin H ↦ ν₀ := by
  let Piν := Measure.pi fun _ : Fin H ↦ ν₀
  let Φ : E × (Fin H → E) → (Fin H → E) := fun q ↦ Function.update q.2 h q.1
  have hΦ : Measurable Φ := measurable_update_pair h
  have : IsProbabilityMeasure ((ν₀.prod Piν).map Φ) :=
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).mpr inferInstance
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hpre : Φ ⁻¹' Set.univ.pi s =
      s h ×ˢ Set.univ.pi (fun i : Fin H ↦ if i = h then Set.univ else s i) := by
    ext ⟨x, w⟩; simp only [mem_preimage, mem_univ_pi, mem_prod, Φ]
    refine ⟨fun hall ↦ ⟨by simpa using hall h, fun i ↦ ?_⟩, fun ⟨hx, hw⟩ i ↦ ?_⟩
    · by_cases hi : i = h <;> [simp [hi]; (simp only [hi, ↓reduceIte]; simpa [hi] using hall i)]
    · by_cases hi : i = h <;> [ (subst hi; simpa using hx); simpa [hi] using hw i ]
  rw [Measure.map_apply hΦ (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ ν₀ (s i)) (Finset.mem_univ h)]
  congr 1; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ h)]
  simp only [ite_true, measure_univ, one_mul]
  exact Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]

private lemma sequentialPopKernel_minorize_list {H : ℕ} {E : Type*} [MeasurableSpace E]
    (κs : ∀ _ : Fin H, (Fin H → E) → Kernel E E) [∀ h z, IsMarkovKernel (κs h z)]
    (hκs : ∀ h : Fin H, Measurable (fun z : Fin H → E ↦ κs h z (z h)))
    {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (hmin : ∀ (h : Fin H) (z : Fin H → E) {A : Set E},
      MeasurableSet A → ENNReal.ofReal ε₀ * ν₀ A ≤ κs h z (z h) A) :
    ∀ {L : List (Fin H)}, L.Nodup →
      ∀ (z : Fin H → E) {B : Set (Fin H → E)}, MeasurableSet B →
        ENNReal.ofReal (ε₀ ^ L.length) *
            ((Measure.pi fun _ : Fin H ↦ ν₀).map (fillFromList L z)) B ≤
          sequentialPopKernel κs hκs L z B
  | [], _, z, B, _hB => by
      have hc : fillFromList ([] : List (Fin H)) z = fun _ ↦ z := by ext w i; simp [fillFromList]
      rw [List.length_nil, pow_zero, ENNReal.ofReal_one, one_mul, hc, Measure.map_const,
        measure_univ, one_smul, sequentialPopKernel_nil, Kernel.id_apply]
  | h :: hs, hnd, z, B, hB => by
      rw [List.nodup_cons] at hnd; have hh_not := hnd.1; have hhs_nd := hnd.2
      have := isMarkovKernel_sequentialPopKernel κs hκs hs
      let Piν := Measure.pi fun _ : Fin H ↦ ν₀; let f := B.indicator (fun _ ↦ (1 : ℝ≥0∞))
      have hle_meas : ENNReal.ofReal ε₀ • ν₀ ≤ κs h z (z h) := Measure.le_iff.2 fun A hA ↦ by
        simpa only [_root_.smul_apply, smul_eq_mul] using hmin h z hA
      have hmap_rew : ∀ x : E, (Piν.map (fillFromList hs (Function.update z h x))) B =
            ∫⁻ w : Fin H → E, f (fillFromList (h :: hs) z (Function.update w h x)) ∂Piν :=
        fun x ↦ by
          rw [← setLIntegral_one, ← lintegral_indicator hB,
            lintegral_map (measurable_const.indicator hB) (measurable_fillFromList hs _)]
          refine lintegral_congr fun w ↦ congrArg f ?_; ext i; by_cases hi : i ∈ hs
          · simp [fillFromList, hi, show i ≠ h from fun heq ↦ hh_not (heq ▸ hi)]
          · by_cases hih : i = h <;> [ (subst hih; simp [fillFromList, hh_not]);
              simp [fillFromList, hi, hih] ]
      have hF_meas : Measurable fun q : E × (Fin H → E) ↦
          f (fillFromList (h :: hs) z (Function.update q.2 h q.1)) :=
        (measurable_const.indicator hB).comp
          ((measurable_fillFromList (h :: hs) z).comp (measurable_update_pair h))
      have hmap_eq : (∫⁻ x : E, (Piν.map (fillFromList hs (Function.update z h x))) B ∂ν₀) =
          (Piν.map (fillFromList (h :: hs) z)) B := by
        have hprod_eq : (∫⁻ q : E × (Fin H → E),
              f (fillFromList (h :: hs) z (Function.update q.2 h q.1)) ∂(ν₀.prod Piν)) =
            ∫⁻ w : Fin H → E, f (fillFromList (h :: hs) z w) ∂Piν := by
          change (∫⁻ q : E × (Fin H → E), (f ∘ fillFromList (h :: hs) z)
            (Function.update q.2 h q.1) ∂(ν₀.prod Piν)) = _
          rw [← lintegral_map ((measurable_const.indicator hB).comp (measurable_fillFromList
            (h :: hs) z)) (measurable_update_pair h), pi_map_update_eq]; rfl
        simp_rw [hmap_rew]; rw [← lintegral_prod _ hF_meas.aemeasurable, hprod_eq,
          ← lintegral_map (measurable_const.indicator hB) (measurable_fillFromList (h :: hs) z),
          lintegral_indicator hB, setLIntegral_one]
      calc ENNReal.ofReal (ε₀ ^ (h :: hs).length) * (Piν.map (fillFromList (h :: hs) z)) B
        _ = ENNReal.ofReal ε₀ * ∫⁻ x : E, ENNReal.ofReal (ε₀ ^ hs.length) *
              (Piν.map (fillFromList hs (Function.update z h x))) B ∂ν₀ := by
            rw [List.length_cons, pow_succ', ENNReal.ofReal_mul hε₀, ← hmap_eq, mul_assoc,
              lintegral_const_mul _ (by rw [funext hmap_rew]; exact hF_meas.lintegral_prod_right')]
        _ ≤ ENNReal.ofReal ε₀ *
              ∫⁻ x : E, sequentialPopKernel κs hκs hs (Function.update z h x) B ∂ν₀ :=
            mul_le_mul_right (lintegral_mono fun x ↦
              sequentialPopKernel_minorize_list κs hκs hε₀ ν₀ hmin hhs_nd _ hB) _
        _ ≤ sequentialPopKernel κs hκs (h :: hs) z B := by
            rw [← smul_eq_mul, ← lintegral_smul_measure, sequentialPopKernel_cons,
              Kernel.comp_apply,
              Measure.bind_apply hB (sequentialPopKernel κs hκs hs).aemeasurable,
              coordUpdateKernel_apply, lintegral_map
              ((sequentialPopKernel κs hκs hs).measurable_coe hB) (measurable_update_box z h)]
            exact MeasureTheory.lintegral_mono_fn' hle_meas fun _ ↦ le_rfl

/-- General global Doeblin minorization for sequential $H$-chain coordinate-update sweeps
`sequentialPopKernel κs hκs (List.finRange H)` whenever each coordinate slice kernel is uniformly
minorized by `ε₀ • ν₀`. -/
theorem isDoeblinMinorized_sequentialPopKernel {H : ℕ} {E : Type*} [MeasurableSpace E]
    (κs : ∀ _ : Fin H, (Fin H → E) → Kernel E E) [∀ h z, IsMarkovKernel (κs h z)]
    (hκs : ∀ h : Fin H, Measurable (fun z : Fin H → E ↦ κs h z (z h)))
    {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (hmin : ∀ (h : Fin H) (z : Fin H → E) {A : Set E},
      MeasurableSet A → ENNReal.ofReal ε₀ * ν₀ A ≤ κs h z (z h) A) :
    IsDoeblinMinorized (sequentialPopKernel κs hκs (List.finRange H)) (ε₀ ^ H)
      (Measure.pi fun _ : Fin H ↦ ν₀) := by
  refine isDoeblinMinorized_iff.mpr ⟨pow_nonneg hε₀ H, inferInstance, fun z B hB ↦ ?_⟩
  have hbd := sequentialPopKernel_minorize_list κs hκs hε₀ ν₀ hmin (List.nodup_finRange H) z hB
  have hfill : fillFromList (List.finRange H) z = id := by
    ext w i; simp [fillFromList, List.mem_finRange]
  rwa [List.length_finRange, hfill, Measure.map_id] at hbd

/-! ### 3. Uniform Doeblin Minorization, $\tau(P_{\mathrm{box}}) < 1$, and Stationary Bound -/

private lemma abs_inner_toEuclideanLin_le {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    {B : ℝ} (hB : 0 ≤ B) {u : Fin p → ℝ} (hu : ∀ j, |u j| ≤ B) :
    |inner ℝ (MeasurableEquiv.toLp 2 (Fin p → ℝ) u)
        (Matrix.toEuclideanLin M (MeasurableEquiv.toLp 2 (Fin p → ℝ) u))| ≤
      (∑ i : Fin p, ∑ j : Fin p, |M i j|) * B ^ 2 := by
  let x := MeasurableEquiv.toLp 2 (Fin p → ℝ) u
  have hinner : inner ℝ x (Matrix.toEuclideanLin M x) = ∑ i, ∑ j, (M i j * u j) * u i := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmv : ((Matrix.toLpLin 2 2 M) x).ofLp i = ∑ j : Fin p, M i j * u j := by
      change Matrix.mulVec M u i = _; simp [Matrix.mulVec, dotProduct]
    change ((Matrix.toLpLin 2 2 M) x).ofLp i * x.ofLp i = _; rw [hmv, Finset.sum_mul]; rfl
  rw [hinner, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, abs_mul, sq, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hu j) (abs_nonneg _)) (hu i) (abs_nonneg _)
    (mul_nonneg (abs_nonneg _) hB)

private lemma gaussianInnovation_box_bounds {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) {B : ℝ} (hB : 0 ≤ B) {u : Fin p → ℝ} (hu : ∀ j, |u j| ≤ B) :
    let c0 := (2 * Real.pi) ^ (-(p : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
    let qn := (∑ i : Fin p, ∑ j : Fin p, |S⁻¹ i j|) * B ^ 2
    c0 * Real.exp (-qn / 2) ≤ gaussianInnovationDensity S u ∧
      gaussianInnovationDensity S u ≤ c0 * Real.exp (qn / 2) := by
  intro c0 qn; have hdet := hS.det_pos; have hc0 : 0 ≤ c0 := by positivity
  have hpair := abs_le.mp (abs_inner_toEuclideanLin_le S⁻¹ hB hu)
  rw [gaussianInnovationDensity_def, TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only; simp only [sub_zero, Fintype.card_fin]
  exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hc0,
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hc0⟩

private lemma popDEProposalDensity_box_bounds {p H : ℕ} (hH : 3 ≤ H) (γ : ℝ)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) {R : ℝ} (_hR : 0 < R)
    (θpop : Fin H → BoxTheta p R) (h : Fin H) (θ θ' : BoxTheta p R) :
    let B := 2 * (1 + |γ|) * R
    let c0 := (2 * Real.pi) ^ (-(p : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
    let qn := (∑ i : Fin p, ∑ j : Fin p, |S⁻¹ i j|) * B ^ 2
    c0 * Real.exp (-qn / 2) ≤
        popDEProposalDensity γ (gaussianInnovationDensity S) (fun i ↦ (θpop i).1) h θ.1 θ'.1 ∧
      popDEProposalDensity γ (gaussianInnovationDensity S) (fun i ↦ (θpop i).1) h θ.1 θ'.1 ≤
        c0 * Real.exp (qn / 2) := by
  intro B c0 qn; have hB : 0 ≤ B := by positivity
  have hcard : (0 : ℝ) < (admissiblePairs H h).card :=
    Nat.cast_pos.mpr (admissiblePairs_nonempty hH h).card_pos
  have hu : ∀ q ∈ admissiblePairs H h, ∀ j : Fin p,
      |(θ'.1 - θ.1 - γ • ((θpop q.1).1 - (θpop q.2).1)) j| ≤ B := fun q _ j ↦ by
    have h1 := θ'.2 j; have h2 := θ.2 j; have h3 := (θpop q.1).2 j; have h4 := (θpop q.2).2 j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h12 : |θ'.1 j - θ.1 j| ≤ 2 * R := (abs_sub (θ'.1 j) (θ.1 j)).trans (by linarith)
    have h34 : |γ * ((θpop q.1).1 j - (θpop q.2).1 j)| ≤ |γ| * (2 * R) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        ((abs_sub ((θpop q.1).1 j) ((θpop q.2).1 j)).trans (by linarith)) (abs_nonneg _)
    exact (abs_sub (θ'.1 j - θ.1 j) _).trans ((add_le_add h12 h34).trans_eq
      (by dsimp only [B]; ring))
  rw [popDEProposalDensity_def]
  have hsc : ∀ c : ℝ, ((admissiblePairs H h).card : ℝ)⁻¹ * ∑ _q ∈ admissiblePairs H h, c = c :=
    fun c ↦ by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul]
  exact ⟨(hsc _).symm.trans_le (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q hq ↦
      (gaussianInnovation_box_bounds hS hB (hu q hq)).1) (inv_nonneg.mpr hcard.le)),
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q hq ↦
      (gaussianInnovation_box_bounds hS hB (hu q hq)).2) (inv_nonneg.mpr hcard.le)).trans_eq
      (hsc _)⟩

private lemma condGaussPrior_box_ratio_ge {p : ℕ} {lam2 R δ T : ℝ} (hlam2 : 0 < lam2)
    (_hR : 0 < R) (hδ : 0 < δ) (hδT : 1 + δ < T) (t : BoxLatent p δ T) (θ θ' : BoxTheta p R) :
    Real.exp (-((p : ℝ) * (T * lam2 / δ * R ^ 2))) ≤
      condGaussPrior lam2 t.1 θ'.1 / condGaussPrior lam2 t.1 θ.1 := by
  have hT : 0 < T := by linarith
  have h1d : ∀ j : Fin p, Real.exp (-(T * lam2 / δ * R ^ 2)) ≤
      condGaussPrior1D lam2 (t.1 j) (θ'.1 j) / condGaussPrior1D lam2 (t.1 j) (θ.1 j) := fun j ↦ by
    have ht := t.2 j; have ht1 : 1 < t.1 j := by linarith
    rw [condGaussPrior1D_of_one_lt lam2 ht1 _, condGaussPrior1D_of_one_lt lam2 ht1 _,
      mul_div_mul_left _ _ (Real.sqrt_pos.mpr (by positivity)).ne', ← Real.exp_sub]
    have hcoef : t.1 j * lam2 / (t.1 j - 1) ≤ T * lam2 / δ :=
      div_le_div₀ (by positivity : 0 ≤ T * lam2)
        (mul_le_mul_of_nonneg_right ht.2 hlam2.le) hδ (by linarith)
    have hsq' : (θ'.1 j) ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs (θ'.1 j)]; exact pow_le_pow_left₀ (abs_nonneg _) (θ'.2 j) 2
    have hp1 := mul_le_mul hcoef hsq' (sq_nonneg _) (by positivity)
    exact Real.exp_le_exp.mpr
      (by nlinarith [sq_nonneg (θ.1 j), show 0 ≤ (t.1 j * lam2) / (t.1 j - 1) by positivity])
  rw [condGaussPrior_def, condGaussPrior_def, ← Finset.prod_div_distrib]
  exact (by rw [← Real.exp_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring_nf :
    Real.exp (-((p : ℝ) * (T * lam2 / δ * R ^ 2))) = ∏ _j : Fin p,
      Real.exp (-(T * lam2 / δ * R ^ 2))).trans_le
    (Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun j _ ↦ h1d j)

private lemma genAuxExpectedAcceptProb_box_ge {𝒴 : Type*} [Fintype 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam2 : ℝ} (hlam2 : 0 < lam2) (hH : 3 ≤ H) (γ : ℝ)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ}
    (hμ_nn : ∀ θ' y', 0 ≤ μ_aux θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_aux θ' y' = 1)
    {R δ T : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hδT : 1 + δ < T)
    (θpop : Fin H → BoxTheta p R) (h : Fin H) (t_h : BoxLatent p δ T) (θ θ' : BoxTheta p R) :
    let B := 2 * (1 + |γ|) * R; let qn := (∑ i : Fin p, ∑ j : Fin p, |S⁻¹ i j|) * B ^ 2
    let statSum := ∑ y' : 𝒴, ∑ j : Fin p, |s y' j - s y j|
    let c_acc := Real.exp (-(2 * R * statSum + (p : ℝ) * (T * lam2 / δ * R ^ 2) + qn))
    c_acc ≤ genAuxExpectedAcceptProb s y (condGaussPrior lam2 t_h.1)
      (popDEProposalDensity γ (gaussianInnovationDensity S) (fun i ↦ (θpop i).1) h)
      μ_aux θ.1 θ'.1 := by
  intro B qn statSum c_acc
  have hT : 0 < T := by linarith
  have hdet := hS.det_pos; have hB : 0 ≤ B := by positivity
  have hqn : 0 ≤ qn := by positivity
  have hstat : 0 ≤ statSum := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hc_le_one : c_acc ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  let c0 := (2 * Real.pi) ^ (-(p : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  let q := popDEProposalDensity γ (gaussianInnovationDensity S) (fun i ↦ (θpop i).1) h
  have hc0_pos : 0 < c0 := by dsimp only [c0]; positivity
  have h3 : Real.exp (-qn) ≤ q θ'.1 θ.1 / q θ.1 θ'.1 :=
    (by rw [mul_div_mul_left _ _ hc0_pos.ne', ← Real.exp_sub]; congr 1; ring :
      Real.exp (-qn) = (c0 * Real.exp (-qn / 2)) / (c0 * Real.exp (qn / 2))).trans_le (div_le_div₀
      (popDEProposalDensity_nonneg γ (gaussianInnovationDensity_nonneg S) _ h _ _)
      (popDEProposalDensity_box_bounds hH γ hS hR θpop h θ' θ).1 (lt_of_lt_of_le (mul_pos hc0_pos
      (Real.exp_pos _)) (popDEProposalDensity_box_bounds hH γ hS hR θpop h θ θ').1)
      (popDEProposalDensity_box_bounds hH γ hS hR θpop h θ θ').2)
  have hacc_y' : ∀ y' : 𝒴,
      c_acc ≤ exchangeAcceptProb s y y' (condGaussPrior lam2 t_h.1) q θ.1 θ'.1 := fun y' ↦ by
    rw [exchangeAcceptProb_def, le_min_iff]; refine ⟨hc_le_one, ?_⟩; rw [exchangeRatio_def]
    have habs : |dotProduct (θ.1 - θ'.1) (s y' - s y)| ≤ 2 * R * statSum :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
          (by linarith [θ.2 j, θ'.2 j])) (abs_nonneg _)).trans ((by rw [← Finset.mul_sum] :
        (∑ j : Fin p, (2 * R) * |s y' j - s y j|) = 2 * R * ∑ j : Fin p, |s y' j - s y j|).trans_le
        (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun z ↦ ∑ j : Fin p, |s z j - s y j|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ y'))
          (by positivity))))
    exact ((by dsimp only [c_acc]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring :
      c_acc = Real.exp (-(2 * R * statSum)) * Real.exp (-((p : ℝ) * (T * lam2 / δ * R ^ 2))) *
        Real.exp (-qn))).trans_le (mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr (abs_le.mp habs).1)
      (condGaussPrior_box_ratio_ge hlam2 hR hδ hδT t_h θ θ')
      (Real.exp_pos _).le (Real.exp_pos _).le)
      h3 (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (div_nonneg (condGaussPrior_pos
      hlam2 t_h.1 _).le (condGaussPrior_pos hlam2 t_h.1 _).le)))
  rw [genAuxExpectedAcceptProb_def]
  exact (by rw [← Finset.sum_mul, hμ_sum θ'.1, one_mul] :
      c_acc = ∑ y' : 𝒴, μ_aux θ'.1 y' * c_acc).trans_le
    (Finset.sum_le_sum fun y' _ ↦ mul_le_mul_of_nonneg_left (hacc_y' y') (hμ_nn θ'.1 y'))

private lemma truncStageOneCondKernel_ge_unif {𝒴 : Type*} [Fintype 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam2 : ℝ} (hlam2 : 0 < lam2) (hH : 3 ≤ H) (γ : ℝ)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_aux θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_aux θ' y' = 1)
    {R δ T : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hδT : 1 + δ < T) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ (h : Fin H) (z : Fin H → BoxChainState p R δ T)
        (t_h : BoxLatent p δ T) (θ : BoxTheta p R) {A : Set (BoxTheta p R)}, MeasurableSet A →
        ENNReal.ofReal ε₁ * unifBoxTheta p R A ≤ truncStageOneCondKernel s y lam2 γ
          (measurable_gaussianInnovationDensity S) μ_aux R δ T h z t_h θ A := by
  let B := 2 * (1 + |γ|) * R; let c0 := (2 * Real.pi) ^ (-(p : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  let qn := (∑ i : Fin p, ∑ j : Fin p, |S⁻¹ i j|) * B ^ 2
  let statSum := ∑ y' : 𝒴, ∑ j : Fin p, |s y' j - s y j|
  let c_acc := Real.exp (-(2 * R * statSum + (p : ℝ) * (T * lam2 / δ * R ^ 2) + qn))
  let c_φ := c0 * Real.exp (-qn / 2); let ε₁ := c_acc * c_φ * (2 * R) ^ p
  have hdet := hS.det_pos; have hc_acc : 0 ≤ c_acc := (Real.exp_pos _).le
  have hc_φ : 0 ≤ c_φ := mul_nonneg (by dsimp only [c0]; positivity) (Real.exp_pos _).le
  refine ⟨ε₁, by dsimp only [ε₁, c_acc, c_φ, c0]; positivity, fun h z t_h θ {A} hA ↦ ?_⟩
  have := isMarkovKernel_truncBoxProposalKernel R hH γ (measurable_gaussianInnovationDensity S)
    (gaussianInnovationDensity_nonneg S) (integrable_gaussianInnovationDensity hS)
    (integral_gaussianInnovationDensity_eq_one hS) (fun i ↦ (z i).1.1) h
  have hα_p := measurable_truncExchangeAccept_pair s y lam2 γ
    (measurable_gaussianInnovationDensity S) hμ_meas R t_h.1 (fun i ↦ (z i).1.1) h
  rw [truncStageOneCondKernel_def, acceptRejectKernel_apply' _ hα_p θ hA]
  refine le_trans ?_ le_self_add
  calc ENNReal.ofReal ε₁ * unifBoxTheta p R A
    _ = ∫⁻ _θ' in A, ENNReal.ofReal c_acc * ENNReal.ofReal c_φ ∂(boxThetaVol p R) := by
        change ENNReal.ofReal ((c_acc * c_φ) * (2 * R) ^ p) * unifBoxTheta p R A = _
        rw [ENNReal.ofReal_mul (mul_nonneg hc_acc hc_φ), mul_assoc, unifBoxTheta_def, smul_apply,
          smul_eq_mul, ← boxThetaVol_univ p hR.le, ENNReal.mul_inv_cancel_left
          (boxThetaVol_univ_pos p hR).ne' (measure_ne_top _ _), setLIntegral_const,
          ENNReal.ofReal_mul hc_acc]
    _ ≤ ∫⁻ θ' in A, ENNReal.ofReal (popDEProposalDensity γ (gaussianInnovationDensity S)
            (fun i ↦ (z i).1.1) h θ.1 θ'.1) * ENNReal.ofReal (genAuxExpectedAcceptProb s y
            (condGaussPrior lam2 t_h.1) (popDEProposalDensity γ (gaussianInnovationDensity S)
            (fun i ↦ (z i).1.1) h) μ_aux θ.1 θ'.1) ∂(boxThetaVol p R) := lintegral_mono fun θ' ↦ by
        rw [mul_comm (ENNReal.ofReal c_acc)]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (popDEProposalDensity_box_bounds hH γ hS hR
          (fun i ↦ (z i).1) h θ θ').1) (ENNReal.ofReal_le_ofReal (genAuxExpectedAcceptProb_box_ge
          s y hlam2 hH γ hS hμ_nn hμ_sum hR hδ hδT (fun i ↦ (z i).1) h t_h θ θ'))
    _ ≤ _ := by rw [setLIntegral_truncBoxProposal R γ (measurable_gaussianInnovationDensity S) _ h θ
        hA hα_p.of_uncurry_left]; exact le_self_add

/-- Uniform positive lower bound for `condLatentScaleDensity` on the compact box
`BoxTheta p R × BoxLatent p δ T`. -/
theorem condLatentScaleDensity_box_ge {p : ℕ} {lam1 lam2 R δ T : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (hδ : 0 < δ) (hδT : 1 + δ < T)
    (θ : BoxTheta p R) (t : BoxLatent p δ T) :
    let c_w_lo := (T - 1) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-(lam2 * T / δ * R ^ 2) - (lam1 ^ 2 / (4 * lam2)) * T)
    let c_1d := c_w_lo / condLatentNorm1D lam1 lam2 0
    0 < c_1d ∧ c_1d ^ p ≤ condLatentScaleDensity lam1 lam2 θ.1 t.1 := by
  intro c_w_lo c_1d
  have hT : 0 < T := by linarith
  have hT1 : 0 < T - 1 := by linarith
  have hc_w_pos : 0 < c_w_lo := mul_pos (Real.rpow_pos_of_pos hT1 _) (Real.exp_pos _)
  have hc_1d_pos : 0 < c_1d := div_pos hc_w_pos (condLatentNorm1D_pos hlam1 hlam2 0)
  refine ⟨hc_1d_pos, ?_⟩; rw [condLatentScaleDensity_def]
  refine (by simp [Finset.prod_const] : c_1d ^ p = ∏ _j : Fin p, c_1d).trans_le
    (Finset.prod_le_prod₀ (fun _ _ ↦ hc_1d_pos.le) fun j _ ↦ ?_)
  have ht := t.2 j; have ht1 : 1 < t.1 j := by linarith
  have hsub_pos : 0 < t.1 j - 1 := by linarith
  have hw_ge : c_w_lo ≤ condLatentWeight1D lam1 lam2 (θ.1 j) (t.1 j) := by
    rw [condLatentWeight1D_def]; simp only [ht1, ↓reduceIte]
    have hrpow : (T - 1) ^ (-(1 / 2 : ℝ)) ≤ (t.1 j - 1) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hT1.le, Real.rpow_neg hsub_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hsub_pos _)
        (Real.rpow_le_rpow hsub_pos.le (by linarith) (by norm_num))
    have hcoef : lam2 * t.1 j / (t.1 j - 1) ≤ lam2 * T / δ :=
      div_le_div₀ (by positivity : 0 ≤ lam2 * T)
        (mul_le_mul_of_nonneg_left ht.2 hlam2.le) hδ (by linarith)
    have hsq : (θ.1 j) ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs (θ.1 j)]; exact pow_le_pow_left₀ (abs_nonneg _) (θ.2 j) 2
    have hm1 := mul_le_mul hcoef hsq (sq_nonneg _) (by positivity)
    have hm2 := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ lam1 ^ 2 / (4 * lam2) by positivity)
    exact mul_le_mul hrpow (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
      (Real.rpow_nonneg hsub_pos.le _)
  have hden_le : condLatentNorm1D lam1 lam2 (θ.1 j) ≤ condLatentNorm1D lam1 lam2 0 := by
    rw [condLatentNorm1D_def, condLatentNorm1D_def, elasticNetPrior1D_def, elasticNetPrior1D_def]
    have hpi := Real.sqrt_pos.mpr Real.pi_pos
    have hgam := (Real.upperIncompleteGamma_pos_of_pos_right (s := 1 / 2) (by positivity :
      0 < lam1 ^ 2 / (4 * lam2))).le
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (elasticNetNormConst_pos hlam1 hlam2).le) (div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      hpi.le) hgam) hlam1.le)
    simp only [abs_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero]
    nlinarith [mul_nonneg hlam1.le (abs_nonneg (θ.1 j)), mul_nonneg hlam2.le (sq_nonneg (θ.1 j))]
  rw [condLatentScaleDensity1D_def]
  exact div_le_div₀ (hc_w_pos.le.trans hw_ge) hw_ge (condLatentNorm1D_pos hlam1 hlam2 _) hden_le

private lemma truncCondLatentKernel_ge_unif {p : ℕ} {lam1 lam2 R δ T : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (_hR : 0 < R) (hδ : 0 < δ) (hδT : 1 + δ < T) :
    ∃ ε₂ : ℝ, 0 < ε₂ ∧ ∀ (θ : BoxTheta p R) {B : Set (BoxLatent p δ T)}, MeasurableSet B →
        ENNReal.ofReal ε₂ * unifBoxLatent p δ T B ≤
          truncCondLatentKernel (p := p) lam1 lam2 R δ T θ B := by
  let c_1d := ((T - 1) ^ (-(1 / 2 : ℝ)) *
    Real.exp (-(lam2 * T / δ * R ^ 2) - (lam1 ^ 2 / (4 * lam2)) * T)) / condLatentNorm1D lam1 lam2 0
  let ε₂ := c_1d ^ p * (T - (1 + δ)) ^ p; have hT1 : 0 < T - 1 := by linarith
  have hc_1d_pos : 0 < c_1d := div_pos (mul_pos (Real.rpow_pos_of_pos hT1 _) (Real.exp_pos _))
    (condLatentNorm1D_pos hlam1 hlam2 0)
  refine ⟨ε₂, mul_pos (pow_pos hc_1d_pos p) (pow_pos (sub_pos.mpr hδT) p), fun θ {B} hB ↦ ?_⟩
  have hZ_le : (∫⁻ t : BoxLatent p δ T,
      ENNReal.ofReal (condLatentScaleDensity lam1 lam2 θ.1 t.1) ∂(boxLatentVol p δ T)) ≤ 1 := by
    rw [boxLatentVol_def, lintegral_subtype_comap (measurableSet_boxLatent p δ T)
      (f := fun t ↦ ENNReal.ofReal (condLatentScaleDensity lam1 lam2 θ.1 t))]
    exact (setLIntegral_le_lintegral _ _).trans_eq (by rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_condLatentScaleDensity hlam1 hlam2 _) (Eventually.of_forall
      (condLatentScaleDensity_nonneg hlam1 hlam2 θ.1)), integral_condLatentScaleDensity_eq_one
      hlam1 hlam2 θ.1, ENNReal.ofReal_one])
  rw [truncCondLatentKernel_apply, ProbabilityTheory.normalizedDensityMeasure_apply _ _ hB]
  exact ((by dsimp only [ε₂]; rw [ENNReal.ofReal_mul (pow_nonneg hc_1d_pos.le p), mul_assoc,
    unifBoxLatent_def, smul_apply, smul_eq_mul, ← boxLatentVol_univ p hδT.le,
    ENNReal.mul_inv_cancel_left (boxLatentVol_univ_pos p hδT).ne' (measure_ne_top _ _),
    setLIntegral_const, one_mul] : ENNReal.ofReal ε₂ * unifBoxLatent p δ T B =
    1 * ∫⁻ _t in B, ENNReal.ofReal (c_1d ^ p) ∂(boxLatentVol p δ T))).trans_le (mul_le_mul'
    (inv_one.symm.trans_le (ENNReal.inv_le_inv.mpr hZ_le)) (lintegral_mono fun t ↦
    ENNReal.ofReal_le_ofReal (condLatentScaleDensity_box_ge hlam1 hlam2 hδ hδT θ t).2))

private lemma truncPopChainSliceKernel_ge_unif {𝒴 : Type*} [Fintype 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_aux θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_aux θ' y' = 1)
    {R δ T : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hδT : 1 + δ < T) :
    ∃ ε_s : ℝ, 0 < ε_s ∧ ∀ (h : Fin H) (z : Fin H → BoxChainState p R δ T)
        {B : Set (BoxChainState p R δ T)}, MeasurableSet B →
        ENNReal.ofReal ε_s * ((unifBoxTheta p R).prod (unifBoxLatent p δ T)) B ≤
          truncPopChainSliceKernel s y hlam1 hlam2 hH γ (measurable_gaussianInnovationDensity S)
            (gaussianInnovationDensity_nonneg S) (integrable_gaussianInnovationDensity hS)
            (integral_gaussianInnovationDensity_eq_one hS) hμ_meas hμ_nn hμ_sum R hδ hδT h z
            (z h) B := by
  obtain ⟨ε₁, hε₁, h1⟩ := truncStageOneCondKernel_ge_unif s y hlam2 hH γ hS hμ_meas hμ_nn hμ_sum
    hR hδ hδT
  obtain ⟨ε₂, hε₂, h2⟩ := truncCondLatentKernel_ge_unif (p := p) hlam1 hlam2 hR hδ hδT
  have := isProbabilityMeasure_unifBoxTheta p hR; have := isProbabilityMeasure_unifBoxLatent p hδT
  refine ⟨ε₁ * ε₂, mul_pos hε₁ hε₂, fun h z {B} hB ↦ ?_⟩
  have := isMarkovKernel_truncStageOneCondKernel s y lam2 hH γ (measurable_gaussianInnovationDensity
    S) (gaussianInnovationDensity_nonneg S) (integrable_gaussianInnovationDensity hS)
    (integral_gaussianInnovationDensity_eq_one hS) hμ_meas hμ_nn hμ_sum R δ T h z
  have := isMarkovKernel_const_truncCondLatentKernel (p := p) hlam1 hlam2 R hδ hδT
  let K2 := stageTwoLatentKernel (fun θ ↦ Kernel.const (BoxLatent p δ T) (truncCondLatentKernel
    (p := p) lam1 lam2 R δ T θ)) (measurable_uncurry_truncCondLatentKernel lam1 lam2 R δ T)
  have : IsMarkovKernel K2 := isMarkovKernel_stageTwoLatentKernel _ _
  have h1_meas : ENNReal.ofReal ε₁ • unifBoxTheta p R ≤ truncStageOneCondKernel s y lam2 γ
      (measurable_gaussianInnovationDensity S) μ_aux R δ T h z (z h).2 (z h).1 :=
    Measure.le_iff.2 fun A hA ↦ by simpa [_root_.smul_apply, smul_eq_mul] using h1 h z _ _ hA
  rw [truncPopChainSliceKernel_def, singleChainGibbsKernel_def, Kernel.comp_apply,
    Measure.bind_apply hB K2.aemeasurable, stageOneThetaKernel_apply,
    lintegral_map (K2.measurable_coe hB) measurable_prodMk_right]
  refine (by rw [ENNReal.ofReal_mul hε₁.le, Measure.prod_apply hB, mul_assoc, ← lintegral_const_mul
    _ (measurable_measure_prodMk_left hB), ← smul_eq_mul, ← lintegral_smul_measure] :
    ENNReal.ofReal (ε₁ * ε₂) * ((unifBoxTheta p R).prod (unifBoxLatent p δ T)) B = ∫⁻ θ',
    ENNReal.ofReal ε₂ * unifBoxLatent p δ T (Prod.mk θ' ⁻¹' B) ∂(ENNReal.ofReal ε₁ •
    unifBoxTheta p R)).trans_le ?_
  have hmono : (∫⁻ θ' : BoxTheta p R, ENNReal.ofReal ε₂ *
      unifBoxLatent p δ T (Prod.mk θ' ⁻¹' B) ∂(ENNReal.ofReal ε₁ • unifBoxTheta p R)) ≤
      ∫⁻ θ' : BoxTheta p R, K2 (θ', (z h).2) B ∂(ENNReal.ofReal ε₁ • unifBoxTheta p R) := by
    refine lintegral_mono fun θ' ↦ ?_
    dsimp only [K2]
    rw [stageTwoLatentKernel_apply, Kernel.const_apply, Measure.map_apply measurable_prodMk_left hB]
    exact h2 θ' (hB.preimage measurable_prodMk_left)
  exact hmono.trans (MeasureTheory.lintegral_mono_fn' h1_meas fun _ ↦ le_rfl)

/-- Uniform global Doeblin minorization of `truncPopExchangeGibbsKernel` on `Fin H → BoxChainState`
under multivariate Gaussian innovations $\epsilon \sim N_p(0, S)$ with $S \succ 0$. -/
theorem isDoeblinMinorized_truncPopExchangeGibbsKernel {𝒴 : Type*} [Fintype 𝒴]
    {p H : ℕ} (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_aux θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_aux θ' y' = 1)
    {R δ T : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hδT : 1 + δ < T) :
    ∃ ε : ℝ, 0 < ε ∧
      IsDoeblinMinorized
        (truncPopExchangeGibbsKernel s y hlam1 hlam2 hH γ (measurable_gaussianInnovationDensity S)
          (gaussianInnovationDensity_nonneg S) (integrable_gaussianInnovationDensity hS)
          (integral_gaussianInnovationDensity_eq_one hS) hμ_meas hμ_nn hμ_sum R hδ hδT)
        ε (Measure.pi fun _ : Fin H ↦ (unifBoxTheta p R).prod (unifBoxLatent p δ T)) := by
  obtain ⟨ε_s, hε_s, hmin⟩ := truncPopChainSliceKernel_ge_unif s y hlam1 hlam2 hH γ hS
    hμ_meas hμ_nn hμ_sum hR hδ hδT
  have := isProbabilityMeasure_unifBoxTheta p hR; have := isProbabilityMeasure_unifBoxLatent p hδT
  have := isMarkovKernel_truncPopChainSliceKernel s y hlam1 hlam2 hH γ
    (measurable_gaussianInnovationDensity S) (gaussianInnovationDensity_nonneg S)
    (integrable_gaussianInnovationDensity hS) (integral_gaussianInnovationDensity_eq_one hS)
    hμ_meas hμ_nn hμ_sum R hδ hδT
  refine ⟨ε_s ^ H, pow_pos hε_s H, ?_⟩; rw [truncPopExchangeGibbsKernel_def]
  exact isDoeblinMinorized_sequentialPopKernel _ _ hε_s.le _ hmin

/-- Uniform global Doeblin minorization of `idealTruncPopExchangeGibbsKernel` under $S \succ 0$. -/
theorem isDoeblinMinorized_idealTruncPopExchangeGibbsKernel {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    {p H : ℕ} (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    {R δ T : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hδT : 1 + δ < T) :
    ∃ ε : ℝ, 0 < ε ∧
      IsDoeblinMinorized
        (idealTruncPopExchangeGibbsKernel s y hlam1 hlam2 hH γ
          (measurable_gaussianInnovationDensity S) (gaussianInnovationDensity_nonneg S)
          (integrable_gaussianInnovationDensity hS)
          (integral_gaussianInnovationDensity_eq_one hS) R hδ hδT)
        ε (Measure.pi fun _ : Fin H ↦ (unifBoxTheta p R).prod (unifBoxLatent p δ T)) :=
  isDoeblinMinorized_truncPopExchangeGibbsKernel s y hlam1 hlam2 hH γ hS
    (fun y' ↦ (continuous_ergmProb s y').measurable)
    (fun θ' y' ↦ (ergmProb_pos s θ' y').le) (fun θ' ↦ sum_ergmProb s θ') hR hδ hδT

/-- Unconditional Dobrushin contraction $\tau(P_{\mathrm{box}}) < 1$ on the compact box for
Algorithm 1 with multivariate Gaussian innovations $S \succ 0$. -/
theorem dobrushinCoeff_idealTruncPopExchangeGibbsKernel_lt_one {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    {p H : ℕ} (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    {R δ T : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hδT : 1 + δ < T) :
    ProbabilityTheory.dobrushinCoeff
        (idealTruncPopExchangeGibbsKernel s y hlam1 hlam2 hH γ
          (measurable_gaussianInnovationDensity S) (gaussianInnovationDensity_nonneg S)
          (integrable_gaussianInnovationDensity hS)
          (integral_gaussianInnovationDensity_eq_one hS) R hδ hδT) < 1 := by
  have : Nonempty (Fin H → BoxChainState p R δ T) :=
    ⟨fun _ ↦ Classical.choice (boxChainState_nonempty hR.le hδT.le)⟩
  obtain ⟨_, _, hdoeb⟩ := isDoeblinMinorized_idealTruncPopExchangeGibbsKernel s y hlam1 hlam2 hH γ
    hS hR hδ hδT
  exact lt_of_le_of_lt hdoeb.dobrushinCoeff_le (by linarith)

/-- Existence and uniqueness of the stationary probability measure of `truncPopExchangeGibbsKernel`
on the compact box under $S \succ 0$. -/
theorem existsUnique_invariant_truncPopExchangeGibbsKernel {𝒴 : Type*} [Fintype 𝒴]
    {p H : ℕ} (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    {μ_aux : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_aux θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_aux θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_aux θ' y' = 1)
    {R δ T : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hδT : 1 + δ < T) :
    ∃! PiL : Measure (Fin H → BoxChainState p R δ T),
      IsProbabilityMeasure PiL ∧
        (truncPopExchangeGibbsKernel s y hlam1 hlam2 hH γ
          (measurable_gaussianInnovationDensity S) (gaussianInnovationDensity_nonneg S)
          (integrable_gaussianInnovationDensity hS)
          (integral_gaussianInnovationDensity_eq_one hS)
          hμ_meas hμ_nn hμ_sum R hδ hδT).Invariant PiL := by
  have : Nonempty (Fin H → BoxChainState p R δ T) :=
    ⟨fun _ ↦ Classical.choice (boxChainState_nonempty hR.le hδT.le)⟩
  obtain ⟨_, hε, hdoeb⟩ := isDoeblinMinorized_truncPopExchangeGibbsKernel s y hlam1 hlam2 hH γ hS
    hμ_meas hμ_nn hμ_sum hR hδ hδT
  exact hdoeb.exists_unique_invariant_probabilityMeasure hε

/-- **Proposition 2** (`\label{prop:auxiliary-perturbation}`, compact-domain sharp stationary
perturbation bound): $\mathrm{tvDist}(\Pi_{L,\mathrm{box}}, \Pi_{H,\mathrm{box}}) \le
\frac{H\,\varepsilon_L}{1 - \tau(P_{\mathrm{box}})}$. -/
theorem prop_auxiliary_perturbation_stationary_trunc {𝒴 : Type*} [Fintype 𝒴] [Nonempty 𝒴]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    {μ_L : (Fin p → ℝ) → 𝒴 → ℝ} (hμ_meas : ∀ y', Measurable (fun θ' ↦ μ_L θ' y'))
    (hμ_nn : ∀ θ' y', 0 ≤ μ_L θ' y') (hμ_sum : ∀ θ', ∑ y' : 𝒴, μ_L θ' y' = 1)
    {R δ T : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hδT : 1 + δ < T)
    {ε_L : ℝ} (hε : 0 ≤ ε_L)
    (htv_aux : ∀ θ' : BoxTheta p R,
      let P_L_aux : Measure 𝒴 := (PMF.ofFintype (fun y' ↦ ENNReal.ofReal (μ_L θ'.1 y')) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun y' _ ↦ hμ_nn θ'.1 y'), hμ_sum θ'.1,
          ENNReal.ofReal_one])).toMeasure
      tvDist P_L_aux (ergmMeasure s θ'.1) ≤ ε_L)
    {PiL PiH : Measure (Fin H → BoxChainState p R δ T)}
    [IsProbabilityMeasure PiL] [IsProbabilityMeasure PiH]
    (hinv_L : (truncPopExchangeGibbsKernel s y hlam1 hlam2 hH γ
      (measurable_gaussianInnovationDensity S) (gaussianInnovationDensity_nonneg S)
      (integrable_gaussianInnovationDensity hS) (integral_gaussianInnovationDensity_eq_one hS)
      hμ_meas hμ_nn hμ_sum R hδ hδT).Invariant PiL)
    (hinv_H : (idealTruncPopExchangeGibbsKernel s y hlam1 hlam2 hH γ
      (measurable_gaussianInnovationDensity S) (gaussianInnovationDensity_nonneg S)
      (integrable_gaussianInnovationDensity hS)
      (integral_gaussianInnovationDensity_eq_one hS) R hδ hδT).Invariant PiH) :
    tvDist PiL PiH ≤ ((H : ℝ) * ε_L) /
      (1 - ProbabilityTheory.dobrushinCoeff
        (idealTruncPopExchangeGibbsKernel s y hlam1 hlam2 hH γ
          (measurable_gaussianInnovationDensity S) (gaussianInnovationDensity_nonneg S)
          (integrable_gaussianInnovationDensity hS)
          (integral_gaussianInnovationDensity_eq_one hS) R hδ hδT)) :=
  tvDist_invariant_le_of_kernel_perturbation hinv_H hinv_L (mul_nonneg (Nat.cast_nonneg H) hε)
    (prop_auxiliary_perturbation_one_step_trunc s y hlam1 hlam2 hH γ
      (measurable_gaussianInnovationDensity S) (gaussianInnovationDensity_nonneg S)
      (integrable_gaussianInnovationDensity hS) (integral_gaussianInnovationDensity_eq_one hS)
      hμ_meas hμ_nn hμ_sum R hδ hδT hε htv_aux)
    (dobrushinCoeff_idealTruncPopExchangeGibbsKernel_lt_one s y hlam1 hlam2 hH γ hS hR hδ hδT)

/-- **Proposition 2** (`\label{prop:auxiliary-perturbation}`, compact-domain literal $L$-step
auxiliary ERGM kernel power stationary bound): specialization of
`prop_auxiliary_perturbation_stationary_trunc` to $\mu_L(\theta') = K_{\theta'}^L(x_0(\theta'),
\cdot)$ (`auxLawFromKernel K_aux L x₀`). -/
theorem prop_auxiliary_perturbation_stationary_trunc_kernel {𝒴 : Type*} [Fintype 𝒴]
    [Nonempty 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] {p H : ℕ}
    (s : 𝒴 → Fin p → ℝ) (y : 𝒴) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hH : 3 ≤ H) (γ : ℝ) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (K_aux : (Fin p → ℝ) → Kernel 𝒴 𝒴) [∀ θ', IsMarkovKernel (K_aux θ')]
    (hK_meas : ∀ x y' : 𝒴, Measurable (fun θ' ↦ K_aux θ' x {y'}))
    (L : ℕ) {x₀ : (Fin p → ℝ) → 𝒴} (hx₀ : Measurable x₀)
    {R δ T : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hδT : 1 + δ < T)
    {ε_L : ℝ} (hε : 0 ≤ ε_L)
    (htv_kernel : ∀ (θ' : BoxTheta p R) (x : 𝒴),
      tvDist ((K_aux θ'.1 ^ L) x) (ergmMeasure s θ'.1) ≤ ε_L)
    {PiL : Measure (Fin H → BoxChainState p R δ T)} [IsProbabilityMeasure PiL]
    (hinv_L : (truncPopExchangeGibbsKernel s y hlam1 hlam2 hH γ
      (measurable_gaussianInnovationDensity S) (gaussianInnovationDensity_nonneg S)
      (integrable_gaussianInnovationDensity hS) (integral_gaussianInnovationDensity_eq_one hS)
      (measurable_auxLawFromKernel K_aux hK_meas L hx₀)
      (auxLawFromKernel_nonneg K_aux L x₀) (auxLawFromKernel_sum K_aux L x₀)
      R hδ hδT).Invariant PiL) :
    tvDist PiL
        (Measure.pi fun _ : Fin H ↦ truncErgmAugPosteriorMeasure s y lam1 lam2 R δ T) ≤
      ((H : ℝ) * ε_L) /
        (1 - ProbabilityTheory.dobrushinCoeff
          (idealTruncPopExchangeGibbsKernel s y hlam1 hlam2 hH γ
            (measurable_gaussianInnovationDensity S) (gaussianInnovationDensity_nonneg S)
            (integrable_gaussianInnovationDensity hS)
            (integral_gaussianInnovationDensity_eq_one hS) R hδ hδT)) := by
  have : IsProbabilityMeasure (truncErgmAugPosteriorMeasure s y lam1 lam2 R δ T) :=
    isProbabilityMeasure_truncErgmAugPosteriorMeasure s y hlam1 hlam2 hR hδ hδT
  exact prop_auxiliary_perturbation_stationary_trunc s y hlam1 hlam2 hH γ hS
    (measurable_auxLawFromKernel K_aux hK_meas L hx₀)
    (auxLawFromKernel_nonneg K_aux L x₀) (auxLawFromKernel_sum K_aux L x₀) hR hδ hδT hε
    (fun θ' ↦ by
      dsimp only
      rw [pmf_auxLawFromKernel_eq K_aux L x₀ θ'.1]
      exact htv_kernel θ' (x₀ θ'.1))
    hinv_L
    (theorem_ideal_truncPop_invariance s y hlam1 hlam2 hH γ
      (measurable_gaussianInnovationDensity S) (gaussianInnovationDensity_nonneg S)
      (integrable_gaussianInnovationDensity hS) (integral_gaussianInnovationDensity_eq_one hS)
      (gaussianInnovationDensity_symm S) hR hδ hδT)

end Papers.arxiv_2608_25280

end

