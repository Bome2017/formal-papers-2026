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

public import Papers.arxiv_2607_03351.Basic
public import Papers.arxiv_2607_03351.CovariateRep
public import Papers.arxiv_2607_03351.UniformNotations
public import Papers.arxiv_2607_03351.SamplingErrorSetup
public import PaperLib.Probability.Cdf.QuantileConvergence
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Moments.ConditionalCovariance
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2607_03351.UniformWLLN
import Papers.arxiv_2607_03351.UniformAsymptotics
import TauCeti.Probability.Independence.CondExp

/-!
# Sampling Error Asymptotics: Lemma 3, Theorem 3, Corollary 1, and Non-Vacuity Witness

Formalizes the asymptotic linearity and uniform inference results for the sample-split
outcome-adapted AutoDML estimator from Section 4.2 and Appendix A.3
of *Outcome-adapted Automatic Debiased Machine Learning* (`arXiv:2607.03351v1`), together with a
concrete joint non-vacuity witness for Assumptions 1 and 2, all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_03351.repEstimatingFn`: true representation estimating function
  $\varphi_{h,P}(h(X), Y)$.
- `Papers.arxiv_2607_03351.lem_asymptotic_linearity_psi`,
  `Papers.arxiv_2607_03351.lem_asymptotic_linearity_var`,
  `Papers.arxiv_2607_03351.lem_asymptotic_linearity`: Lemma 3.
- `Papers.arxiv_2607_03351.thm_inferens_dist`,
  `Papers.arxiv_2607_03351.thm_inferens_var`,
  `Papers.arxiv_2607_03351.thm_inferens`: Theorem 3.
- `Papers.arxiv_2607_03351.corr_inference_dist`,
  `Papers.arxiv_2607_03351.corr_inference_coverage`,
  `Papers.arxiv_2607_03351.corr_inference`: Corollary 1.
- `Papers.arxiv_2607_03351.exists_assumpAsymptotics_witness`: joint non-vacuity witness
  satisfying `IsUniformMeanSqCont` and `AssumpAsymptotics` on a non-degenerate family.

## Source correspondence

- `\label{lem-asymptotic linearity_alt}`: `lem_asymptotic_linearity_psi`,
  `lem_asymptotic_linearity_var`, `lem_asymptotic_linearity`.
- `\label{thm-inferens}`: `thm_inferens_dist`, `thm_inferens_var`, `thm_inferens`.
- `\label{corr-inference}`: `corr_inference_dist`, `corr_inference_coverage`, `corr_inference`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped MeasureTheory ProbabilityTheory ENNReal NNReal Topology

namespace Papers.arxiv_2607_03351

/-! ### 1. Representation Estimating Function and Conditional WLLN Bridges -/

section RepEstimatingFnAndBridges

variable {𝒳 𝒵 H : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]

/-- True representation-level estimating function
$\varphi_{h,P}(h(x), y) = \varphi_h(h(x), y, \gamma_{h,P}, \alpha_{h,P}, \psi_h(P))$, totalized
to `0` outside `calP` or non-probability measures. -/
def repEstimatingFn (calP : Set (Measure (𝒳 × ℝ))) (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [IsAutoDMLOperator calP M] (rep : H → 𝒳 → 𝒵) (repOp : H → (𝒵 → ℝ) → (𝒵 → ℝ))
    (h : H) (P : Measure (𝒳 × ℝ)) (p : 𝒳 × ℝ) : ℝ := by
  classical
  exact if hP : P ∈ calP then if hprob : IsProbabilityMeasure P then
    estimatingFn (repOp h) (gammaRep P (rep h)) (alphaRep M hP hprob (rep h))
      (repFunctional (repOp h) (rep h) P) (rep h p.1, p.2)
  else 0 else 0

theorem repEstimatingFn_def (calP : Set (Measure (𝒳 × ℝ))) (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [IsAutoDMLOperator calP M] (rep : H → 𝒳 → 𝒵) (repOp : H → (𝒵 → ℝ) → (𝒵 → ℝ))
    (h : H) (P : Measure (𝒳 × ℝ)) (p : 𝒳 × ℝ) :
    repEstimatingFn calP M rep repOp h P p = by
      classical
      exact if hP : P ∈ calP then if hprob : IsProbabilityMeasure P then
        estimatingFn (repOp h) (gammaRep P (rep h)) (alphaRep M hP hprob (rep h))
          (repFunctional (repOp h) (rep h) P) (rep h p.1, p.2)
      else 0 else 0 := by rfl

@[simp]
theorem repEstimatingFn_of_mem (calP : Set (Measure (𝒳 × ℝ))) (M : (𝒳 → ℝ) → (𝒳 → ℝ))
    [IsAutoDMLOperator calP M] (rep : H → 𝒳 → 𝒵) (repOp : H → (𝒵 → ℝ) → (𝒵 → ℝ))
    (h : H) {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP) (hprob : IsProbabilityMeasure P)
    (p : 𝒳 × ℝ) :
    repEstimatingFn calP M rep repOp h P p =
      estimatingFn (repOp h) (gammaRep P (rep h)) (alphaRep M hP hprob (rep h))
        (repFunctional (repOp h) (rep h) P) (rep h p.1, p.2) := by
  classical simp [repEstimatingFn_def, hP, hprob]

private lemma rpow_two_le_one_add {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : x ^ 2 ≤ 1 + |x| ^ (2 + δ) := by
  rw [← sq_abs]; rcases le_or_gt |x| 1 with _ | hgt
  · linarith [show |x| ^ 2 ≤ 1 by nlinarith [abs_nonneg x],
      Real.rpow_nonneg (abs_nonneg x) (2 + δ)]
  · rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le hgt.le (by norm_num; linarith)).trans
      (le_add_of_nonneg_left zero_le_one)
private lemma tendstoInProbUnifOn_eventually_mono {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ι : Type*} {S : Set ι} {P : (n : ℕ) → ι → Measure (Ω n)}
    (hprob : ∀ n, ∀ θ ∈ S, IsProbabilityMeasure (P n θ)) {T T' : (n : ℕ) → ι → Ω n → ℝ}
    {c : ℝ} (hc : 0 < c) (hT : TendstoInProbUnifOn S P T (fun _ ↦ 1))
    (hle : ∀ᶠ n in atTop, ∀ θ ∈ S, ∀ᵐ ω ∂(P n θ), |T' n θ ω| ≤ c * |T n θ ω|) :
    TendstoInProbUnifOn S P T' (fun _ ↦ 1) := by
  rw [tendstoInProbUnifOn_one_iff hprob] at hT ⊢; intro ε hε η hη
  obtain ⟨N₀, hN₀⟩ := hT (ε / c) (div_pos hε hc) η hη; obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hle
  refine ⟨max N₀ N₁, fun n hn θ hθ ↦ ?_⟩; have := hprob n θ hθ
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ((hN₁ n (le_trans
    (le_max_right _ _) hn) θ hθ).mono fun _ hω (hlt : ε < _) ↦ (div_lt_iff₀' hc).mpr
    (hlt.trans_le hω)))).trans_lt (hN₀ n (le_trans (le_max_left _ _) hn) θ hθ)
private lemma measurable_prod_mk {α β γ : Type*} (mα : MeasurableSpace α) (mβ : MeasurableSpace β)
    (mγ : MeasurableSpace γ) {f : α → β} {g : α → γ} (hf : @Measurable α β mα mβ f)
    (hg : @Measurable α γ mα mγ g) : @Measurable α (β × γ) mα (mβ.prod mγ) (fun a ↦ (f a, g a)) :=
  hf.prodMk hg
private lemma measurable_abs_rpow {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) {r : ℝ} (hr : 0 ≤ r) : Measurable (fun p ↦ |f p| ^ r) :=
  (continuous_abs.rpow_const fun _ ↦ Or.inr hr).measurable.comp hf
private lemma integral_pi_eval {ι α : Type*} [Fintype ι] [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] (i : ι) {g : α → ℝ} (hg : Measurable g) :
    ∫ x : ι → α, g (x i) ∂(Measure.pi fun _ ↦ P) = ∫ p, g p ∂P := by
  rw [← integral_map (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable,
    (measurePreserving_eval (fun _ : ι ↦ P) i).map_eq]
private lemma memLp_pi_eval {ι α : Type*} [Fintype ι] [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] (i : ι) {g : α → ℝ} (hg : Measurable g) (_ : MemLp g 2 P) :
    MemLp (fun x : ι → α ↦ g (x i)) 2 (Measure.pi fun _ ↦ P) :=
  (memLp_map_measure_iff hg.aestronglyMeasurable (measurable_pi_apply i).aemeasurable).mp
    (by rwa [(measurePreserving_eval (fun _ : ι ↦ P) i).map_eq])
private lemma integrable_pi_eval {ι α : Type*} [Fintype ι] [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] (i : ι) {g : α → ℝ} (hg : Measurable g) (_ : Integrable g P) :
    Integrable (fun x : ι → α ↦ g (x i)) (Measure.pi fun _ ↦ P) :=
  (integrable_map_measure hg.aestronglyMeasurable (measurable_pi_apply i).aemeasurable).mp
    (by rwa [(measurePreserving_eval (fun _ : ι ↦ P) i).map_eq])
private lemma pairwise_indepFun_pi_comp {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P] (s : Finset ι) {g : α → ℝ} (hg : Measurable g) :
    Set.Pairwise ↑s fun i j ↦ (fun x : ι → α ↦ g (x i)) ⟂ᵢ[Measure.pi fun _ ↦ P]
      (fun x ↦ g (x j)) := fun _ _ _ _ hij ↦ ((iIndepFun_pi (X := fun (_ : ι) ↦ (id : α → α))
  fun _ ↦ aemeasurable_id).comp (fun _ ↦ g) fun _ ↦ hg).indepFun hij
private lemma isProb_pi_prod {calP : Set (Measure (𝒳 × ℝ))} {calH : Set H} {κ' : ℕ → Type*}
    {I₂ : (n : ℕ) → Finset (κ' n)} (hprob : ∀ P ∈ calP, IsProbabilityMeasure P) (n : ℕ)
    (ph : Measure (𝒳 × ℝ) × H) (hph : ph ∈ calP ×ˢ calH) :
    IsProbabilityMeasure (Measure.pi (fun _ : I₂ n ↦ ph.1)) :=
  have := hprob ph.1 hph.1; Measure.pi.instIsProbabilityMeasure _
private lemma measurable_repEstimatingFn_fixed {calP : Set (Measure (𝒳 × ℝ))}
    {M : (𝒳 → ℝ) → (𝒳 → ℝ)} [IsAutoDMLOperator calP M] {rep : H → 𝒳 → 𝒵}
    {repOp : H → (𝒵 → ℝ) → (𝒵 → ℝ)} {h : H} {P : Measure (𝒳 × ℝ)}
    (hrep : IsPermissibleRep M (rep h) (repOp h)) :
    Measurable (repEstimatingFn calP M rep repOp h P) := by
  by_cases hP : P ∈ calP <;> by_cases hprob : IsProbabilityMeasure P
  · have hh := hrep.measurable_h.comp (measurable_fst : Measurable (Prod.fst : 𝒳 × ℝ → 𝒳))
    rw [show repEstimatingFn calP M rep repOp h P = fun p : 𝒳 × ℝ ↦ repOp h (gammaRep P (rep h))
        (rep h p.1) + alphaRep M hP hprob (rep h) (rep h p.1) *
          (p.2 - gammaRep P (rep h) (rep h p.1)) - repFunctional (repOp h) (rep h) P from
      funext fun p ↦ by rw [repEstimatingFn_of_mem _ _ _ _ _ hP hprob, estimatingFn_apply]]
    exact (((hrep.measurable_map (measurable_gammaRep P (rep h))).comp hh).add
      (((measurable_alphaRep M hP hprob (rep h)).comp hh).mul (measurable_snd.sub
        ((measurable_gammaRep P (rep h)).comp hh)))).sub measurable_const
  all_goals exact (show repEstimatingFn calP M rep repOp h P = 0 from funext fun _ ↦ by
    classical simp [repEstimatingFn_def, hP, hprob]) ▸ measurable_const
private lemma integral_repEstimatingFn_eq_zero {calP : Set (Measure (𝒳 × ℝ))}
    {M : (𝒳 → ℝ) → (𝒳 → ℝ)} [IsAutoDMLOperator calP M] {rep : H → 𝒳 → 𝒵}
    {repOp : H → (𝒵 → ℝ) → (𝒵 → ℝ)} {h : H} (hrep : IsPermissibleRep M (rep h) (repOp h))
    {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP) (hprob : IsProbabilityMeasure P)
    (hY : MemLp Prod.snd 2 P) : ∫ p : 𝒳 × ℝ, repEstimatingFn calP M rep repOp h P p ∂P = 0 := by
  have hh := hrep.measurable_h; have hγm := measurable_gammaRep P (rep h)
  have hαm := measurable_alphaRep M hP hprob (rep h)
  have := prop_rep_functional_operator (calP := calP) M (repOp h) (rep h) hrep
  simp_rw [repEstimatingFn_of_mem calP M rep repOp h hP hprob, repFunctional_def]
  rw [← integral_pushMeasure hh (by rw [estimatingFn_def]; exact ((((hrep.measurable_map
    hγm).comp measurable_fst).add ((hαm.comp measurable_fst).mul (measurable_snd.sub
      (hγm.comp measurable_fst)))).sub measurable_const).aestronglyMeasurable)]
  exact doubleRobustness (repOp h) (pushMeasure_mem_pushModel hP) (memLp_snd_pushMeasure hh hY)
    hγm (memLp_gammaRep hh hY) hαm (memLp_alphaRep M hP hprob (rep h) hh)
    (Or.inl (Eventually.of_forall fun z ↦ congrFun (gammaRep_def P (rep h)) z))
private lemma repEstimatingFn_sq_integral_eq {calP : Set (Measure (𝒳 × ℝ))}
    {M : (𝒳 → ℝ) → (𝒳 → ℝ)} [IsAutoDMLOperator calP M] {rep : H → 𝒳 → 𝒵}
    {repOp : H → (𝒵 → ℝ) → (𝒵 → ℝ)} (h : H) {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP)
    (hprob : IsProbabilityMeasure P) :
    ∫ p : 𝒳 × ℝ, repEstimatingFn calP M rep repOp h P p ^ 2 ∂P =
      asymptoticVarRep M (repOp h) (rep h) hP hprob := by
  rw [asymptoticVarRep_def]; simp_rw [repEstimatingFn_of_mem calP M rep repOp h hP hprob]

end RepEstimatingFnAndBridges

section SampleSplitCore

variable {𝒳 𝒵 H : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
  {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ)) [IsAutoDMLOperator calP M]
  {calH : Set H} {rep : H → 𝒳 → 𝒵} {repOp : H → (𝒵 → ℝ) → (𝒵 → ℝ)} {Ω : ℕ → Type*}
  {𝒜₁ : (n : ℕ) → MeasurableSpace (Ω n)} [mΩ : ∀ n, MeasurableSpace (Ω n)]
  {Pbg : (n : ℕ) → Measure (𝒳 × ℝ) → Measure (Ω n)} {κ' : ℕ → Type*}
  {I₁ I₂ : (n : ℕ) → Finset (κ' n)} {data : (n : ℕ) → κ' n → Ω n → 𝒳 × ℝ}
  {hHat : (n : ℕ) → Ω n → H} {gammaHat alphaHat : (n : ℕ) → Ω n → 𝒵 → ℝ}

private lemma phi_moment_and_var_le (hM_unif : IsUniformMeanSqCont calP M)
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 ≤ B ∧ ∀ P (hP : P ∈ calP) (hprob : IsProbabilityMeasure P),
      ∀ h ∈ calH, Integrable (fun p ↦ |repEstimatingFn calP M rep repOp h P p| ^ (2 + δ)) P ∧
        ∫ p, |repEstimatingFn calP M rep repOp h P p| ^ (2 + δ) ∂P ≤ B ∧
        MemLp (repEstimatingFn calP M rep repOp h P) 2 P ∧
        asymptoticVarRep M (repOp h) (rep h) hP hprob ≤ 1 + B := by
  obtain ⟨⟨δ, B, hδ, hB0, hB⟩, _⟩ := lemma_asymp_alt M hM_unif hA
  refine ⟨δ, B, hδ, hB0, fun P hP hprob h hh ↦ ?_⟩; obtain ⟨hi, hle⟩ := hB P hP hprob h hh
  simp only [← repEstimatingFn_of_mem calP M rep repOp h hP hprob] at hi hle
  have hm := measurable_repEstimatingFn_fixed (calP := calP) (M := M) (P := P)
    (hA.permissible_rep h hh)
  have hsq : Integrable (fun p : 𝒳 × ℝ ↦ repEstimatingFn calP M rep repOp h P p ^ 2) P :=
    ((integrable_const 1).add hi).mono' (hm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ (Real.norm_of_nonneg (sq_nonneg _)).symm ▸
        rpow_two_le_one_add hδ _)
  have hm1 := integral_mono hsq ((integrable_const 1).add hi) fun _ ↦ rpow_two_le_one_add hδ _
  simp only [Pi.add_apply, integral_add (integrable_const 1) hi, integral_const, probReal_univ,
    one_smul] at hm1
  exact ⟨hi, hle, (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hsq,
    by rw [← repEstimatingFn_sq_integral_eq h hP hprob]; linarith⟩
private lemma measurable_repEstimatingFn_prod
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat)
    (n : ℕ) {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP) :
    @Measurable (Ω n × (𝒳 × ℝ)) ℝ ((𝒜₁ n).prod inferInstance) inferInstance
      (fun q ↦ repEstimatingFn calP M rep repOp (hHat n q.1) P q.2) := by
  have hprob := (hA.model_mem hP).1
  have hrep_m : @Measurable (Ω n × (𝒳 × ℝ)) (Ω n × 𝒵) ((𝒜₁ n).prod inferInstance)
      ((𝒜₁ n).prod inferInstance) (fun q ↦ (q.1, rep (hHat n q.1) q.2.1)) :=
    measurable_prod_mk _ (𝒜₁ n) inferInstance measurable_fst ((hA.measurable_rep_hHat n).comp <|
      measurable_prod_mk _ (𝒜₁ n) inferInstance measurable_fst
        (measurable_fst.comp measurable_snd))
  simp_rw [repEstimatingFn_of_mem _ _ _ _ _ hP hprob, estimatingFn_apply,
    ← condRepFunctional_apply]
  exact (((hA.measurable_repOp_gammaRep_hHat n P hP).comp hrep_m).add
    (((hA.measurable_alphaRep_hHat n P hP hprob).comp hrep_m).mul ((measurable_snd.comp
      measurable_snd).sub ((hA.measurable_gammaRep_hHat n P hP).comp hrep_m)))).sub
    ((hA.measurable_condRepFunctional n hP).comp measurable_fst)
private lemma measurable_repEstimatingFn_eval_pi
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat)
    (n : ℕ) {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP) (i : I₂ n) :
    @Measurable (Ω n × (I₂ n → 𝒳 × ℝ)) ℝ ((𝒜₁ n).prod inferInstance) inferInstance
      (fun q ↦ repEstimatingFn calP M rep repOp (hHat n q.1) P (q.2 i)) :=
  (measurable_repEstimatingFn_prod M hA n hP).comp <|
    measurable_prod_mk ((𝒜₁ n).prod inferInstance) (𝒜₁ n) inferInstance measurable_fst
      ((measurable_pi_apply i).comp measurable_snd)
private lemma measurable_condAsymptoticVarRep
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat)
    (n : ℕ) {P : Measure (𝒳 × ℝ)} (hP : P ∈ calP) : @Measurable (Ω n) ℝ (𝒜₁ n) inferInstance
      (condAsymptoticVarRep calP M rep repOp (hHat n) P) := by
  have hprob := (hA.model_mem hP).1
  rw [show condAsymptoticVarRep calP M rep repOp (hHat n) P = fun ω ↦ ∫ p : 𝒳 × ℝ,
      repEstimatingFn calP M rep repOp (hHat n ω) P p ^ 2 ∂P from funext fun _ ↦ by
    rw [condAsymptoticVarRep_of_mem _ _ _ _ _ hP hprob,
      ← repEstimatingFn_sq_integral_eq _ hP hprob]]
  exact (@StronglyMeasurable.integral_prod_right' (Ω n) (𝒳 × ℝ) ℝ (𝒜₁ n) inferInstance P _ _ _ _
    ((measurable_repEstimatingFn_prod M hA n hP).pow_const 2).stronglyMeasurable).measurable
private lemma measurable_oaEstimand
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat)
    (n : ℕ) {i : κ' n} (hi : i ∈ I₂ n) :
    Measurable (fun ω : Ω n ↦ repOp (hHat n ω) (gammaHat n ω) (rep (hHat n ω) (data n i ω).1) +
      alphaHat n ω (rep (hHat n ω) (data n i ω).1) *
        ((data n i ω).2 - gammaHat n ω (rep (hHat n ω) (data n i ω).1))) := by
  have hsub := hA.sub_sigma n; have hdata := hA.measurable_data n i hi
  have hz : Measurable (fun ω : Ω n ↦ (ω, rep (hHat n ω) (data n i ω).1)) :=
    measurable_id.prodMk ((hA.measurable_rep_hHat n).comp <| measurable_prod_mk (mΩ n) (𝒜₁ n)
      inferInstance (measurable_id.mono hsub le_rfl) (measurable_fst.comp hdata))
  have hm := fun {F : (Ω n × 𝒵) → ℝ} (hF : @Measurable (Ω n × 𝒵) ℝ ((𝒜₁ n).prod inferInstance)
    inferInstance F) ↦ (hF.mono (MeasurableSpace.prod_mono hsub le_rfl) le_rfl).comp hz
  exact (hm (hA.measurable_repOp_gammaHat n)).add ((hm (hA.measurable_alphaHat n)).mul
    ((measurable_snd.comp hdata).sub (hm (hA.measurable_gammaHat n))))
private lemma measurable_oaPsiHat
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat)
    (n : ℕ) : Measurable (fun ω : Ω n ↦ oaPsiHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω))
      (gammaHat n ω) (alphaHat n ω) (fun i ↦ data n i ω)) := by
  simp only [oaPsiHat_def]; exact measurable_const.mul (Finset.measurable_sum (I₂ n) fun _ hi ↦
    measurable_oaEstimand M hA n hi)
private lemma measurable_oaVHat
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat)
    (n : ℕ) : Measurable (fun ω : Ω n ↦ oaVHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω))
      (gammaHat n ω) (alphaHat n ω) (fun i ↦ data n i ω)) := by
  simp only [oaVHat_def, estimatingFn_apply]
  exact measurable_const.mul (Finset.measurable_sum (I₂ n) fun _ hi ↦
    ((measurable_oaEstimand M hA n hi).sub (measurable_oaPsiHat M hA n)).pow_const 2)
private lemma disintegrate_pi_oP
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat)
    {F : (n : ℕ) → Measure (𝒳 × ℝ) → H → (I₂ n → 𝒳 × ℝ) → ℝ}
    (hF_m : ∀ n, ∀ P ∈ calP, @Measurable (Ω n × (I₂ n → 𝒳 × ℝ)) ℝ ((𝒜₁ n).prod inferInstance)
      inferInstance (fun q ↦ F n P (hHat n q.1) q.2))
    (hF_oP : TendstoInProbUnifOn (calP ×ˢ calH) (fun n ph ↦ Measure.pi (fun _ : I₂ n ↦ ph.1))
      (fun n ph x ↦ F n ph.1 ph.2 x) (fun _ ↦ 1)) : TendstoInProbUnifOn calP Pbg
      (fun n P ω ↦ F n P (hHat n ω) (fun i : I₂ n ↦ data n i.1 ω)) (fun _ ↦ 1) := by
  rw [tendstoInProbUnifOn_one_iff (isProb_pi_prod (calH := calH) (I₂ := I₂) fun P hP ↦
    (hA.model_mem hP).1)] at hF_oP; rw [tendstoInProbUnifOn_one_iff hA.isProb_bg]; intro ε hε η hη
  obtain ⟨N, hN⟩ := hF_oP ε hε (η / 2) (half_pos hη); refine ⟨N, fun n hn P hP ↦ ?_⟩
  have := (hA.model_mem hP).1; have := hA.isProb_bg n P hP
  have hdis := abs_measureReal_sub_le_of_indep_pi (hA.sub_sigma n) (hA.measurable_data n)
    (hA.hasLaw_data n P hP) (hA.iIndep_data n P hP) (hA.indep_split n P hP)
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hF_m n P hP))) fun ω ↦ by
      rw [sub_zero, abs_of_nonneg measureReal_nonneg]
      exact (hN n hn (P, hHat n ω) ⟨hP, hA.hHat_mem n ω⟩).le
  rw [sub_zero, abs_of_nonneg measureReal_nonneg] at hdis; exact hdis.trans_lt (half_lt_self hη)
private lemma avg_phi_sub_zero_oP (hM_unif : IsUniformMeanSqCont calP M)
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat) :
    TendstoInProbUnifOn calP Pbg (fun n P ω ↦ ((I₂ n).card : ℝ)⁻¹ * ∑ i ∈ I₂ n,
      repEstimatingFn calP M rep repOp (hHat n ω) P (data n i ω)) (fun _ ↦ 1) := by
  obtain ⟨_, B, _, _, hmom⟩ := phi_moment_and_var_le M hM_unif hA
  let φ := repEstimatingFn calP M rep repOp
  have hmfn : ∀ P h, h ∈ calH → Measurable (φ h P) := fun _ _ hh ↦
    measurable_repEstimatingFn_fixed (hA.permissible_rep _ hh)
  let F (n : ℕ) (P : Measure (𝒳 × ℝ)) (h : H) (x : I₂ n → 𝒳 × ℝ) :=
    ((I₂ n).card : ℝ)⁻¹ * ∑ i : I₂ n, φ h P (x i)
  refine (disintegrate_pi_oP M hA (F := F) (fun n P hP ↦ measurable_const.mul
    (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_repEstimatingFn_eval_pi M hA n hP i)) <| by
      simpa only [F, Finset.card_univ, Fintype.card_coe] using
        tendstoInProbUnifOn_finset_avg_of_sq_bound (S := calP ×ˢ calH) (P := fun n ph ↦
          Measure.pi (fun _ : I₂ n ↦ ph.1)) (isProb_pi_prod (calH := calH) (I₂ := I₂) fun P hP ↦
          (hA.model_mem hP).1) (by simpa using hA.I₂_tendsto) (I₂ := fun _ ↦
          (Finset.univ : Finset (I₂ _))) (W := fun _ ph i x ↦ φ ph.2 ph.1 (x i))
          (fun _ ⟨P, h⟩ ⟨hP, hh⟩ i _ ↦ have := (hA.model_mem hP).1; memLp_pi_eval i (hmfn P h hh)
            (hmom P hP (hA.model_mem hP).1 h hh).2.2.1) (fun _ ⟨P, h⟩ ⟨hP, hh⟩ ↦
            have := (hA.model_mem hP).1; pairwise_indepFun_pi_comp Finset.univ (hmfn P h hh))
          (fun _ ⟨P, h⟩ ⟨hP, hh⟩ i _ ↦ have hp := (hA.model_mem hP).1; (integral_pi_eval i
            (hmfn P h hh)).trans (integral_repEstimatingFn_eq_zero (hA.permissible_rep h hh) hP hp
            (hA.model_mem hP).2)) (M := 1 + B) fun _ ⟨P, h⟩ ⟨hP, hh⟩ i _ ↦ by
            have hp := (hA.model_mem hP).1; dsimp only [φ]
            rw [integral_pi_eval i ((hmfn P h hh).pow_const 2),
              repEstimatingFn_sq_integral_eq h hP hp]; exact (hmom P hP hp h hh).2.2.2).mono
    hA.isProb_bg one_pos fun n P _ ω ↦ by dsimp only [F]; rw [one_mul, ← Finset.sum_coe_sort _]
private lemma avg_phi_sq_sub_var_oP (hM_unif : IsUniformMeanSqCont calP M)
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat) :
    TendstoInProbUnifOn calP Pbg (fun n P ω ↦ ((I₂ n).card : ℝ)⁻¹ * ∑ i ∈ I₂ n,
      (repEstimatingFn calP M rep repOp (hHat n ω) P (data n i ω)) ^ 2 -
        condAsymptoticVarRep calP M rep repOp (hHat n) P ω) (fun _ ↦ 1) := by
  obtain ⟨δ, B, hδ, _, hmom⟩ := phi_moment_and_var_le M hM_unif hA
  let δ' : ℝ := δ / 2; have hδ' : 0 < δ' := half_pos hδ
  let g (P : Measure (𝒳 × ℝ)) (h : H) (p : 𝒳 × ℝ) := repEstimatingFn calP M rep repOp h P p ^ 2
    - condAsymptoticVarRep calP M rep repOp (fun _ : Unit ↦ h) P ()
  have hg : ∀ P (hP : P ∈ calP) h (_ : h ∈ calH), Measurable (g P h) ∧ ∫ p, g P h p ∂P = 0 ∧
      Integrable (fun p ↦ |g P h p| ^ (1 + δ')) P ∧
      ∫ p, |g P h p| ^ (1 + δ') ∂P ≤ (2 : ℝ) ^ δ' * (B + (1 + B) ^ (1 + δ')) := by
    intro P hP h hh; have hp := (hA.model_mem hP).1
    obtain ⟨hpi, _, hlp, hVl⟩ := hmom P hP hp h hh; let φ := repEstimatingFn calP M rep repOp h P
    let V := asymptoticVarRep M (repOp h) (rep h) hP hp
    have hgm : Measurable (g P h) := ((measurable_repEstimatingFn_fixed
      (hA.permissible_rep h hh)).pow_const 2).sub measurable_const
    have hdom (p) : |g P h p| ^ (1 + δ') ≤ (2 : ℝ) ^ δ' * (|φ p| ^ (2 + δ) + |V| ^ (1 + δ')) := by
      have hn := NNReal.rpow_add_le_mul_rpow_add_rpow
        (Real.nnabs (φ p ^ 2)) (Real.nnabs (-V)) (p := 1 + δ') (by linarith)
      simp only [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_rpow,
        NNReal.coe_ofNat, Real.coe_nnabs, add_sub_cancel_left] at hn
      rw [show |φ p ^ 2| ^ (1 + δ') = |φ p| ^ (2 + δ) by
        rw [abs_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; congr 1; simp; ring]
        at hn
      simpa only [g, φ, V, condAsymptoticVarRep_of_mem _ _ _ _ _ hP hp, sub_eq_add_neg, abs_neg]
        using (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ (-V)) (by linarith)).trans hn
    have hgi : Integrable (fun p ↦ |g P h p| ^ (1 + δ')) P := ((hpi.add
      (integrable_const _)).const_mul ((2 : ℝ) ^ δ')).mono'
      (measurable_abs_rpow hgm (by linarith)).aestronglyMeasurable (Eventually.of_forall
        fun p ↦ (Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)).symm ▸ hdom p)
    have hVn := asymptoticVarRep_nonneg M (repOp h) (rep h) hP hp
    refine ⟨hgm, ?_, hgi, (integral_mono hgi ((hpi.add (integrable_const _)).const_mul _) fun p ↦
      (hdom p).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ((abs_of_nonneg hVn).symm ▸
        Real.rpow_le_rpow hVn hVl (by linarith))) (by positivity))).trans ?_⟩
    · simp only [g, condAsymptoticVarRep_of_mem _ _ _ _ _ hP hp]
      rw [integral_sub hlp.integrable_sq (integrable_const _), integral_const, probReal_univ,
        one_smul, repEstimatingFn_sq_integral_eq h hP hp, sub_self]
    · simp only [Pi.add_apply, integral_const_mul, integral_add hpi (integrable_const _),
        integral_const, probReal_univ, one_smul]; gcongr
  let F (n : ℕ) (P : Measure (𝒳 × ℝ)) (h : H) (x : I₂ n → 𝒳 × ℝ) :=
    ((I₂ n).card : ℝ)⁻¹ * ∑ i : I₂ n, g P h (x i)
  refine tendstoInProbUnifOn_eventually_mono hA.isProb_bg one_pos (disintegrate_pi_oP M hA (F := F)
    (fun n P hP ↦ measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      ((measurable_repEstimatingFn_eval_pi M hA n hP i).pow_const 2).sub <| (show (fun q : Ω n ×
          (I₂ n → 𝒳 × ℝ) ↦ condAsymptoticVarRep calP M rep repOp (fun _ : Unit ↦ hHat n q.1) P ())
          = fun q ↦ condAsymptoticVarRep calP M rep repOp (hHat n) P q.1 from funext fun q ↦ by
        simp [condAsymptoticVarRep_of_mem _ _ _ _ _ hP (hA.model_mem hP).1]) ▸
        ((measurable_condAsymptoticVarRep M hA n hP).comp measurable_fst))) <| by
      simpa only [F, Finset.card_univ, Fintype.card_coe] using
        tendstoInProbUnifOn_finset_avg_of_rpow_bound (S := calP ×ˢ calH) (P := fun n ph ↦
          Measure.pi (fun _ : I₂ n ↦ ph.1)) (isProb_pi_prod (calH := calH) (I₂ := I₂) fun P hP ↦
          (hA.model_mem hP).1) (by simpa using hA.I₂_tendsto) (I₂ := fun _ ↦
          (Finset.univ : Finset (I₂ _))) (W := fun _ ph i x ↦ g ph.1 ph.2 (x i))
          (fun _ ⟨P, h⟩ ⟨hP, hh⟩ i _ ↦ ((hg P hP h hh).1.comp
            (measurable_pi_apply i)).aestronglyMeasurable) (fun _ ⟨P, h⟩ ⟨hP, hh⟩ ↦
            have := (hA.model_mem hP).1; pairwise_indepFun_pi_comp Finset.univ (hg P hP h hh).1)
          (fun _ ⟨P, h⟩ ⟨hP, hh⟩ i _ ↦ have := (hA.model_mem hP).1; (integral_pi_eval i
            (hg P hP h hh).1).trans (hg P hP h hh).2.1) hδ' (fun _ ⟨P, h⟩ ⟨hP, hh⟩ i _ ↦
            have := (hA.model_mem hP).1; integrable_pi_eval i
              (measurable_abs_rpow (hg P hP h hh).1 (by linarith)) (hg P hP h hh).2.2.1)
          (fun _ ⟨P, h⟩ ⟨hP, hh⟩ i _ ↦ have := (hA.model_mem hP).1; (integral_pi_eval i
            (measurable_abs_rpow (hg P hP h hh).1 (by linarith))).trans_le
              (hg P hP h hh).2.2.2)) ?_
  filter_upwards [hA.I₂_tendsto.eventually_ge_atTop 1] with n _ P hP
  have hc0 : (0 : ℝ) < (I₂ n).card := Nat.cast_pos.mpr (by omega)
  refine Eventually.of_forall fun ω ↦ le_of_eq <| by
    rw [one_mul]; refine congrArg abs ?_; dsimp only [F, g]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hc0.ne', ← Finset.sum_coe_sort (I₂ n)]
    simp only [condAsymptoticVarRep_of_mem _ _ _ _ _ hP (hA.model_mem hP).1]

/-! ### 2. Lemma 3: Asymptotic Linearity -/

private lemma integral_rPhi_sub_condExp_sq_le
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P] {f : 𝒳 × ℝ → ℝ} (hf : MemLp f 2 P) :
    ∫ p : 𝒳 × ℝ, (f p - ∫ q : 𝒳 × ℝ, f q ∂P) ^ 2 ∂P ≤ ∫ p : 𝒳 × ℝ, f p ^ 2 ∂P := by
  let m := ∫ q : 𝒳 × ℝ, f q ∂P
  have h1 : Integrable (fun p ↦ 2 * m * f p) P := (hf.integrable one_le_two).const_mul (2 * m)
  have h2 : Integrable (fun p ↦ 2 * m * f p - m ^ 2) P := h1.sub (integrable_const _)
  rw [show (fun p : 𝒳 × ℝ ↦ (f p - m) ^ 2) = fun p ↦ f p ^ 2 - (2 * m * f p - m ^ 2) from
    funext fun _ ↦ by ring, integral_sub hf.integrable_sq h2, integral_sub h1
    (integrable_const (m ^ 2)), integral_const_mul, integral_const, probReal_univ, one_smul]
  nlinarith [sq_nonneg m]
private lemma rPhi_trunc_oP (hM_unif : IsUniformMeanSqCont calP M)
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat)
    {T : (n : ℕ) → Measure (𝒳 × ℝ) → Ω n → ℝ} (hT_trunc : TendstoInProbUnifOn calP Pbg
      (fun n P ω ↦ {ω' | rPhiSqCondExp calP M rep repOp (hHat n) (gammaHat n) (alphaHat n) P
        ω' ≤ 1}.indicator 1 ω * T n P ω) (fun _ ↦ 1)) : TendstoInProbUnifOn calP Pbg T
      (fun _ ↦ 1) := by
  rw [tendstoInProbUnifOn_one_iff hA.isProb_bg] at hT_trunc ⊢; intro ε hε η hη
  obtain ⟨N₁, hN₁⟩ := hT_trunc ε hε (η / 2) (half_pos hη)
  obtain ⟨N₂, hN₂⟩ := (tendstoInProbUnifOn_one_iff hA.isProb_bg).mp
    (lemma_asymp_alt_rPhi_sq M hM_unif hA) 1 one_pos (η / 2) (half_pos hη)
  refine ⟨max N₁ N₂, fun n hn P hP ↦ ?_⟩; have := hA.isProb_bg n P hP
  let rSq := rPhiSqCondExp calP M rep repOp (hHat n) (gammaHat n) (alphaHat n) P
  refine (lt_of_le_of_lt ((measureReal_mono (μ := Pbg n P) (show {ω : Ω n | ε < |T n P ω|} ⊆
      {ω | ε < |{ω' | rSq ω' ≤ 1}.indicator 1 ω * T n P ω|} ∪ {ω | 1 < |rSq ω|} from fun ω hω ↦
      (em (rSq ω ≤ 1)).elim (fun hm ↦ Or.inl (by simpa [rSq, hm] using hω)) fun hm ↦ Or.inr
        ((lt_of_not_ge hm).trans_le (le_abs_self _)))).trans (measureReal_union_le _ _)) ?_)
  linarith [hN₁ n ((le_max_left _ _).trans hn) P hP, hN₂ n ((le_max_right _ _).trans hn) P hP]
private lemma inv_card_sum_le_const {α : Type*} (s : Finset α) {f : α → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ i ∈ s, f i ≤ c) : (s.card : ℝ)⁻¹ * ∑ i ∈ s, f i ≤ c :=
  (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hf) (inv_nonneg.mpr (Nat.cast_nonneg _))).trans
    (by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
        by_cases hc0 : (s.card : ℝ) = 0 <;> simp [hc0, hc])
private lemma condExp_inv_card_sum {Ω' ι κ : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}
    {m : MeasurableSpace Ω'} (s : Finset κ) (t : Finset ι) (f : ι → Ω' → ℝ)
    (hf : ∀ x ∈ t, Integrable (f x) μ) : μ[fun ω ↦ (s.card : ℝ)⁻¹ * ∑ x ∈ t, f x ω | m] =ᵐ[μ]
      fun ω ↦ (s.card : ℝ)⁻¹ * ∑ x ∈ t, μ[f x | m] ω := by
  rw [show (fun ω ↦ (s.card : ℝ)⁻¹ * ∑ x ∈ t, f x ω) = (s.card : ℝ)⁻¹ • ∑ x ∈ t, f x from
    funext fun _ ↦ by simp]
  filter_upwards [condExp_smul (s.card : ℝ)⁻¹ (∑ x ∈ t, f x) m, condExp_finsetSum hf m]
    with ω h1 h2; simp only [Pi.smul_apply, smul_eq_mul] at h1; rw [h1, h2, Finset.sum_apply]
private lemma rPhi_trunc_props (hM_unif : IsUniformMeanSqCont calP M)
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat)
    {sub : (n : ℕ) → Measure (𝒳 × ℝ) → Ω n → ℝ} (hsub_m : ∀ n, ∀ {P : Measure (𝒳 × ℝ)},
      P ∈ calP → @Measurable (Ω n) ℝ (𝒜₁ n) inferInstance (sub n P))
    (hsub_L2 : ∀ n, ∀ {P : Measure (𝒳 × ℝ)} (_hP : P ∈ calP) (ω : Ω n),
      MemLp (rPhi calP M rep repOp (hHat n) (gammaHat n) (alphaHat n) P ω) 2 P → ∫ p : 𝒳 × ℝ,
        (rPhi calP M rep repOp (hHat n) (gammaHat n) (alphaHat n) P ω p - sub n P ω) ^ 2 ∂P ≤
        rPhiSqCondExp calP M rep repOp (hHat n) (gammaHat n) (alphaHat n) P ω) :
    let B (n : ℕ) (P : Measure (𝒳 × ℝ)) :=
      {ω : Ω n | rPhiSqCondExp calP M rep repOp (hHat n) (gammaHat n) (alphaHat n) P ω ≤ 1}
    let U (n : ℕ) (P : Measure (𝒳 × ℝ)) (i : κ' n) (ω : Ω n) := (B n P).indicator 1 ω *
      (rPhi calP M rep repOp (hHat n) (gammaHat n) (alphaHat n) P ω (data n i ω) - sub n P ω)
    ∀ n, ∀ {P : Measure (𝒳 × ℝ)} (_hP : P ∈ calP), ∀ i ∈ I₂ n, MemLp (U n P i) 2 (Pbg n P) ∧
      ((Pbg n P)[U n P i | 𝒜₁ n] =ᵐ[Pbg n P] fun ω ↦ (B n P).indicator 1 ω *
        (rPhiCondExp calP M rep repOp (hHat n) (gammaHat n) (alphaHat n) P ω - sub n P ω)) ∧
      ((Pbg n P)[fun ω ↦ U n P i ω ^ 2 | 𝒜₁ n] ≤ᵐ[Pbg n P]
        rPhiSqCondExp calP M rep repOp (hHat n) (gammaHat n) (alphaHat n) P) ∧
      StronglyMeasurable[𝒜₁ n ⊔ (inferInstance : MeasurableSpace (𝒳 × ℝ)).comap (data n i)]
        (U n P i) := by
  obtain ⟨_, _, hκ⟩ := hM_unif.rep_bound (𝒵 := 𝒵); obtain ⟨_, _, _, hreg⟩ := hA.exists_reg_bounds
  intro B U n P hP i hi; have := (hA.model_mem hP).1; have := hA.isProb_bg n P hP
  have hB_m : MeasurableSet[𝒜₁ n] (B n P) := (hA.measurable_rPhiSqCondExp n hP) measurableSet_Iic
  let f (ω : Ω n) (p : 𝒳 × ℝ) :=
    rPhi calP M rep repOp (hHat n) (gammaHat n) (alphaHat n) P ω p - sub n P ω
  have hf_m : @Measurable (Ω n × (𝒳 × ℝ)) ℝ ((𝒜₁ n).prod inferInstance) inferInstance
      (Function.uncurry f) :=
    (hA.measurable_rPhi_prod n hP).sub ((hsub_m n hP).comp measurable_fst)
  have hr := fun ω ↦ (memLp_rPhi_and_sq_le M hA hκ hreg n hP ω).1
  have hL2 : ∀ ω ∈ B n P, MemLp (f ω) 2 P ∧ ∫ p : 𝒳 × ℝ, (f ω p) ^ 2 ∂P ≤ 1 := fun ω hω ↦
    ⟨(hr ω).sub (memLp_const _), (hsub_L2 n hP ω (hr ω)).trans hω⟩
  obtain ⟨hce1, hce2⟩ := condExp_ind_mul_ae_eq_integral_of_indep (hA.sub_sigma n)
    (hA.measurable_data n i hi) (hA.hasLaw_data n P hP i hi) (hA.indep_data_eval n hP hi)
    hB_m hf_m zero_le_one hL2
  refine ⟨memLp_ind_mul_of_indep (hA.sub_sigma n) (hA.measurable_data n i hi)
      (hA.hasLaw_data n P hP i hi) (hA.indep_data_eval n hP hi) hB_m hf_m zero_le_one hL2,
    hce1.trans (Eventually.of_forall fun ω ↦ by dsimp only [f]; rw [integral_sub
      ((hr ω).integrable one_le_two) (integrable_const _), integral_const, probReal_univ,
      one_smul, ← rPhiCondExp_def]),
    hce2.mono fun ω hω ↦ by
      dsimp only at hω ⊢; rw [hω]; by_cases hm : ω ∈ B n P <;>
        [simpa [hm, f] using hsub_L2 n hP ω (hr ω); simpa [hm] using rPhiSqCondExp_nonneg ..],
    (((measurable_const.indicator hB_m).mono le_sup_left le_rfl).mul (((hA.measurable_rPhi_prod n
      hP).comp (measurable_prod_mk (𝒜₁ n ⊔ (inferInstance : MeasurableSpace (𝒳 × ℝ)).comap
        (data n i)) (𝒜₁ n) inferInstance ((@measurable_id (Ω n) (𝒜₁ n)).mono le_sup_left le_rfl)
        ((comap_measurable (data n i)).mono le_sup_right le_rfl))).sub
      ((hsub_m n hP).mono le_sup_left le_rfl))).stronglyMeasurable⟩
private lemma lem_asymptotic_linearity_psi_scaled (hM_unif : IsUniformMeanSqCont calP M)
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat) :
    TendstoInProbUnifOn calP Pbg (fun n P ω ↦ √((I₂ n).card : ℝ) *
      ((oaPsiHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω)) (gammaHat n ω) (alphaHat n ω)
          (fun i ↦ data n i ω) - condRepFunctional rep repOp (hHat n) P ω) -
       ((I₂ n).card : ℝ)⁻¹ * ∑ i ∈ I₂ n, repEstimatingFn calP M rep repOp (hHat n ω) P
         (data n i ω))) (fun _ ↦ 1) := by
  let sub (n : ℕ) := rPhiCondExp calP M rep repOp (hHat n) (gammaHat n) (alphaHat n)
  let φr (n : ℕ) := rPhi calP M rep repOp (hHat n) (gammaHat n) (alphaHat n)
  have hU_raw := rPhi_trunc_props M hM_unif hA (sub := sub)
    (fun n {P} hP ↦ hA.measurable_rPhiCondExp n hP) fun n {P} hP ω hr ↦ by
      have := (hA.model_mem hP).1; dsimp only [sub]
      rw [rPhiCondExp_def, rPhiSqCondExp_def]; exact integral_rPhi_sub_condExp_sq_le hr
  let B (n : ℕ) (P : Measure (𝒳 × ℝ)) :=
    {ω : Ω n | rPhiSqCondExp calP M rep repOp (hHat n) (gammaHat n) (alphaHat n) P ω ≤ 1}
  let U (n : ℕ) (P : Measure (𝒳 × ℝ)) (i : κ' n) (ω : Ω n) :=
    (B n P).indicator 1 ω * (φr n P ω (data n i ω) - sub n P ω)
  let R₁_trunc (n : ℕ) (P : Measure (𝒳 × ℝ)) (ω : Ω n) :=
    (√((I₂ n).card : ℝ))⁻¹ * ∑ i ∈ I₂ n, U n P i ω
  have hR₁_trunc_cond : TendstoInProbUnifOn calP Pbg
      (fun n P ↦ (Pbg n P)[fun ω ↦ R₁_trunc n P ω ^ 2 | 𝒜₁ n]) (fun _ ↦ 1) := by
    refine (lemma_asymp_alt_rPhi_sq M hM_unif hA).mono_ae hA.isProb_bg one_pos fun n P hP ↦ ?_
    have hprob_bg := hA.isProb_bg n P hP
    have h_int : ∀ i ∈ I₂ n, ∀ j ∈ I₂ n, Integrable (fun ω ↦ U n P i ω * U n P j ω) (Pbg n P) :=
      fun i hi j hj ↦ (hU_raw n hP i hi).1.integrable_mul (hU_raw n hP j hj).1
    have h_cross : ∀ i ∈ I₂ n, ∀ j ∈ I₂ n, i ≠ j →
        (Pbg n P)[fun ω ↦ U n P i ω * U n P j ω | 𝒜₁ n] =ᵐ[Pbg n P] 0 := fun i hi j hj hij ↦ by
      let mᵢ := 𝒜₁ n ⊔ (inferInstance : MeasurableSpace (𝒳 × ℝ)).comap (data n i)
      have hm_i : mᵢ ≤ mΩ n := sup_le (hA.sub_sigma n) (hA.measurable_data n i hi).comap_le
      have hUj := (hU_raw n hP j hj).1.integrable one_le_two
      refine (condExp_condExp_of_le le_sup_left hm_i).symm.trans ((condExp_congr_ae ?_).trans
        (condExp_zero (μ := Pbg n P) (m := 𝒜₁ n)).eventuallyEq)
      filter_upwards [condExp_mul_of_stronglyMeasurable_left (m := mᵢ) (hU_raw n hP i hi).2.2.2
        (h_int i hi j hj) hUj, Indep.condExp_eq_of_le_of_stronglyMeasurable_sup
          (indep_sup_data_of_indep_split (mΩ := mΩ n) (hA.sub_sigma n) (hA.measurable_data n)
            (hA.iIndep_data n P hP) (hA.indep_split n P hP) (i := ⟨i, hi⟩) (j := ⟨j, hj⟩)
            fun h ↦ hij (congrArg Subtype.val h)) le_sup_left hm_i
          (hA.measurable_data n j hj).comap_le (hU_raw n hP j hj).2.2.2 hUj,
        (hU_raw n hP j hj).2.1] with ω hp hd h0
      change (Pbg n P)[U n P i * U n P j | mᵢ] ω = 0; simp only [Pi.mul_apply] at hp hd
      rw [hp, hd, (by simpa [sub] using h0 : (Pbg n P)[U n P j | 𝒜₁ n] ω = 0), mul_zero]
    have hce_expand : (Pbg n P)[fun ω ↦ R₁_trunc n P ω ^ 2 | 𝒜₁ n] =ᵐ[Pbg n P] fun ω ↦
        ((I₂ n).card : ℝ)⁻¹ * ∑ i ∈ I₂ n, ∑ j ∈ I₂ n,
          (Pbg n P)[fun ω' ↦ U n P i ω' * U n P j ω' | 𝒜₁ n] ω := by
      rw [show (fun ω : Ω n ↦ R₁_trunc n P ω ^ 2) = fun ω ↦ ((I₂ n).card : ℝ)⁻¹ *
          ∑ p ∈ I₂ n ×ˢ I₂ n, U n P p.1 ω * U n P p.2 ω from funext fun ω ↦ by
        dsimp only [R₁_trunc]; rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), sq,
          Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']]
      exact (condExp_inv_card_sum (I₂ n) (I₂ n ×ˢ I₂ n) _ fun p hp ↦ h_int p.1
        (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2).trans
        (Eventually.of_forall fun ω ↦ by dsimp only; rw [Finset.sum_product' (f := fun i j ↦
          (Pbg n P)[fun ω' ↦ U n P i ω' * U n P j ω' | 𝒜₁ n] ω)])
    filter_upwards [condExp_nonneg (μ := Pbg n P) (m := 𝒜₁ n) (Eventually.of_forall fun ω ↦
        sq_nonneg (R₁_trunc n P ω)), hce_expand, (Filter.eventually_all_finset (I₂ n)).mpr fun i
        hi ↦ (Filter.eventually_all_finset (I₂ n)).mpr fun j hj ↦ (em (i = j)).elim (fun hij ↦
        Eventually.of_forall fun _ h ↦ absurd hij h) (fun hij ↦ (h_cross i hi j hj hij).mono
        fun _ h _ ↦ h), (Filter.eventually_all_finset (I₂ n)).mpr fun i hi ↦
        (hU_raw n hP i hi).2.2.1] with ω hnn hexp hcr hdg
    rw [Pi.zero_apply] at hnn; rw [one_mul, abs_of_nonneg hnn,
      abs_of_nonneg (rPhiSqCondExp_nonneg ..), hexp]
    refine inv_card_sum_le_const (I₂ n) (rPhiSqCondExp_nonneg ..) fun i hi ↦ ?_
    rw [Finset.sum_eq_single i (fun j hj hij ↦ hcr i hi j hj hij.symm) (fun hni ↦ absurd hi hni)]
    simpa only [sq] using hdg i hi
  let R₁ (n : ℕ) (P : Measure (𝒳 × ℝ)) (ω : Ω n) :=
    (√((I₂ n).card : ℝ))⁻¹ * ∑ i ∈ I₂ n, (φr n P ω (data n i ω) - sub n P ω)
  have hR₁ := rPhi_trunc_oP M hM_unif hA (T := R₁) <| (show (fun n P ω ↦ (B n P).indicator 1 ω *
      R₁ n P ω) = R₁_trunc from by
    ext n P ω; dsimp only [R₁_trunc, R₁, U]; rw [← Finset.mul_sum]; ring) ▸
    tendstoInProbUnifOn_of_condExp_sq hA.isProb_bg (fun n _ _ ↦ hA.sub_sigma n)
      (fun n P hP ↦ (memLp_finsetSum (I₂ n) fun i hi ↦ (hU_raw n hP i hi).1).const_mul _)
      hR₁_trunc_cond
  have hR₂ : TendstoInProbUnifOn calP Pbg (fun n P ω ↦ √((I₂ n).card : ℝ) * sub n P ω)
      (fun _ ↦ 1) := tendstoInProbUnifOn_eventually_mono hA.isProb_bg one_pos
    (lemma_asymp_alt_rPhi_mean M hM_unif hA) <| hA.I₂_le.mono fun n hle P _ ↦
      Eventually.of_forall fun ω ↦ by
        simp only [one_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle) (abs_nonneg _)
  refine tendstoInProbUnifOn_eventually_mono hA.isProb_bg one_pos (hR₁.add hA.isProb_bg hR₂) ?_
  filter_upwards [hA.I₂_tendsto.eventually_ge_atTop 1] with n hn P hP
  have hprob := (hA.model_mem hP).1; have hI₂ : (I₂ n).Nonempty := Finset.card_pos.mp (by omega)
  have hc0 : (0 : ℝ) < (I₂ n).card := Nat.cast_pos.mpr (by omega)
  have hsq := Real.mul_self_sqrt hc0.le; have hs0 := (Real.sqrt_pos.mpr hc0).ne'
  refine Eventually.of_forall fun ω ↦ le_of_eq ?_; rw [one_mul]; refine congrArg abs ?_
  have hsum_eq : ∑ i ∈ I₂ n, (estimatingFn (repOp (hHat n ω)) (gammaHat n ω) (alphaHat n ω)
      (repFunctional (repOp (hHat n ω)) (rep (hHat n ω)) P) (rep (hHat n ω) (data n i ω).1,
        (data n i ω).2) - repEstimatingFn calP M rep repOp (hHat n ω) P (data n i ω)) =
    ∑ i ∈ I₂ n, φr n P ω (data n i ω) := Finset.sum_congr rfl fun i _ ↦ by
    dsimp only [φr]; rw [repEstimatingFn_of_mem _ _ _ _ _ hP hprob,
      rPhi_of_mem _ _ _ _ _ _ _ hP hprob]
  dsimp only [R₁]; rw [condRepFunctional_apply, oaPsiHat_sub_eq_avg _ hI₂ _ _ _ _
    (repFunctional (repOp (hHat n ω)) (rep (hHat n ω)) P), ← mul_sub, ← Finset.sum_sub_distrib,
    hsum_eq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    show √((I₂ n).card : ℝ) * ((I₂ n).card : ℝ)⁻¹ = (√((I₂ n).card : ℝ))⁻¹ by
      nth_rw 2 [← hsq]; field_simp [hs0], mul_sub, ← mul_assoc,
    show (√((I₂ n).card : ℝ))⁻¹ * ((I₂ n).card : ℝ) = √((I₂ n).card : ℝ) by
      nth_rw 2 [← hsq]; field_simp [hs0], sub_add_cancel]

/-- **Lemma 3, part 1** (`\label{lem-asymptotic linearity_alt}`, `\eqref{point_asymp_linear_alt}`):
asymptotic linearity of the point estimator $\hat{\psi} - \psi_{\hat{h}}(P)$ at rate
$o_{\mathcal{P}}(n^{-1/2})$. -/
theorem lem_asymptotic_linearity_psi (hM_unif : IsUniformMeanSqCont calP M)
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat) :
    TendstoInProbUnifOn calP Pbg
      (fun n P ω ↦
        (oaPsiHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω)) (gammaHat n ω) (alphaHat n ω)
            (fun i ↦ data n i ω) -
          condRepFunctional rep repOp (hHat n) P ω) -
         ((I₂ n).card : ℝ)⁻¹ * ∑ i ∈ I₂ n,
           repEstimatingFn calP M rep repOp (hHat n ω) P (data n i ω))
      (fun n ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨ρ, hρ0, hρ⟩ := hA.I₂_prop
  refine (tendstoInProbUnifOn_iff_inv_mul.mpr <| by
    simpa only [inv_inv] using lem_asymptotic_linearity_psi_scaled M hM_unif hA).of_rate_le
    hA.isProb_bg (c := (√ρ)⁻¹) (inv_pos.mpr (Real.sqrt_pos.mpr hρ0))
    (hA.I₂_tendsto.eventually_ge_atTop 1 |>.mono fun n hn ↦
      inv_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne')
    (eventually_ge_atTop 1 |>.mono fun n hn ↦
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _).ne') ?_
  filter_upwards [hA.I₂_tendsto.eventually_ge_atTop 1, eventually_ge_atTop 1, hρ] with n _ _ hρn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hc0 : (0 : ℝ) < (I₂ n).card := Nat.cast_pos.mpr (by omega)
  rw [abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hc0)), abs_of_pos (Real.rpow_pos_of_pos hn_pos
    _), Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, ← mul_inv, ← Real.sqrt_mul hρ0.le,
    inv_le_inv₀ (Real.sqrt_pos.mpr hc0) (Real.sqrt_pos.mpr (mul_pos hρ0 hn_pos))]
  exact Real.sqrt_le_sqrt hρn

private lemma lem_asymp_var_R3 (hM_unif : IsUniformMeanSqCont calP M)
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat) :
    TendstoInProbUnifOn calP Pbg (fun n P ω ↦ ((I₂ n).card : ℝ)⁻¹ * ∑ i ∈ I₂ n,
      rPhi calP M rep repOp (hHat n) (gammaHat n) (alphaHat n) P ω (data n i ω) ^ 2)
      (fun _ ↦ 1) := by
  let φr (n : ℕ) := rPhi calP M rep repOp (hHat n) (gammaHat n) (alphaHat n)
  have hU_raw := rPhi_trunc_props M hM_unif hA (sub := fun _ _ _ ↦ (0 : ℝ))
    (fun _ _ _ ↦ measurable_const) (fun _ _ _ _ _ ↦ by simp [rPhiSqCondExp_def])
  let B_set (n : ℕ) (P : Measure (𝒳 × ℝ)) :=
    {ω : Ω n | rPhiSqCondExp calP M rep repOp (hHat n) (gammaHat n) (alphaHat n) P ω ≤ 1}
  let U (n : ℕ) (P : Measure (𝒳 × ℝ)) (i : κ' n) (ω : Ω n) :=
    (B_set n P).indicator 1 ω * (φr n P ω (data n i ω) - 0)
  let R₃ (n : ℕ) (P : Measure (𝒳 × ℝ)) (ω : Ω n) :=
    ((I₂ n).card : ℝ)⁻¹ * ∑ i ∈ I₂ n, φr n P ω (data n i ω) ^ 2
  let R₃_trunc (n : ℕ) (P : Measure (𝒳 × ℝ)) (ω : Ω n) := (B_set n P).indicator 1 ω * R₃ n P ω
  have hR₃_rew : ∀ n P, R₃_trunc n P = fun ω ↦ ((I₂ n).card : ℝ)⁻¹ *
      ∑ i ∈ I₂ n, U n P i ω ^ 2 := fun n P ↦ funext fun ω ↦ by
    simp only [R₃_trunc, R₃, U, sub_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hm : ω ∈ B_set n P <;> simp [hm]
  refine rPhi_trunc_oP M hM_unif hA (T := R₃) <| tendstoInProbUnifOn_of_condExp_abs hA.isProb_bg
    (fun n _ _ ↦ hA.sub_sigma n) (fun n P hP ↦ by
      have := hA.isProb_bg n P hP; change Integrable (R₃_trunc n P) (Pbg n P); rw [hR₃_rew n P]
      exact (integrable_finsetSum (I₂ n) fun i hi ↦
        (hU_raw n hP i hi).1.integrable_sq).const_mul _)
    ((lemma_asymp_alt_rPhi_sq M hM_unif hA).mono_ae hA.isProb_bg one_pos fun n P hP ↦ ?_)
  have hprob_bg := hA.isProb_bg n P hP
  have h_abs : (fun ω ↦ |R₃_trunc n P ω|) = fun ω ↦ ((I₂ n).card : ℝ)⁻¹ * ∑ i ∈ I₂ n,
      U n P i ω ^ 2 := (funext fun ω ↦ abs_of_nonneg (show 0 ≤ R₃_trunc n P ω from mul_nonneg
    (Set.indicator_apply_nonneg fun _ ↦ zero_le_one) (by positivity))).trans (hR₃_rew n P)
  filter_upwards [condExp_nonneg (μ := Pbg n P) (m := 𝒜₁ n) (Eventually.of_forall fun ω ↦
      abs_nonneg (R₃_trunc n P ω)), (condExp_congr_ae (Eventually.of_forall
      (congrFun h_abs))).trans (condExp_inv_card_sum (I₂ n) (I₂ n) (fun i ω ↦ U n P i ω ^ 2)
      fun i hi ↦ (hU_raw n hP i hi).1.integrable_sq), (Filter.eventually_all_finset (I₂ n)).mpr
      fun i hi ↦ (hU_raw n hP i hi).2.2.1] with ω hnn hsum h3
  rw [Pi.zero_apply] at hnn; rw [one_mul, abs_of_nonneg hnn,
    abs_of_nonneg (rPhiSqCondExp_nonneg ..), hsum]
  exact inv_card_sum_le_const (I₂ n) (rPhiSqCondExp_nonneg ..) h3

/-- **Lemma 3, part 2** (`\label{lem-asymptotic linearity_alt}`, `\eqref{var_asymp_linear_alt}`):
asymptotic linearity of the variance estimator $\hat{V}$. -/
theorem lem_asymptotic_linearity_var (hM_unif : IsUniformMeanSqCont calP M)
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat) :
    TendstoInProbUnifOn calP Pbg
      (fun n P ω ↦
        oaVHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω)) (gammaHat n ω) (alphaHat n ω)
            (fun i ↦ data n i ω) -
          ((I₂ n).card : ℝ)⁻¹ * ∑ i ∈ I₂ n,
            (repEstimatingFn calP M rep repOp (hHat n ω) P (data n i ω)) ^ 2)
      (fun _ ↦ 1) := by
  obtain ⟨_, B, _, _, hmom⟩ := phi_moment_and_var_le M hM_unif hA
  let φ := repEstimatingFn calP M rep repOp
  let φr (n : ℕ) := rPhi calP M rep repOp (hHat n) (gammaHat n) (alphaHat n)
  let R₃ (n : ℕ) (P : Measure (𝒳 × ℝ)) (ω : Ω n) :=
    ((I₂ n).card : ℝ)⁻¹ * ∑ i ∈ I₂ n, φr n P ω (data n i ω) ^ 2
  let A₂ (n : ℕ) (P : Measure (𝒳 × ℝ)) (ω : Ω n) :=
    ((I₂ n).card : ℝ)⁻¹ * ∑ i ∈ I₂ n, (φ (hHat n ω) P (data n i ω)) ^ 2
  let R₄ (n : ℕ) (P : Measure (𝒳 × ℝ)) (ω : Ω n) :=
    ((I₂ n).card : ℝ)⁻¹ * ∑ i ∈ I₂ n, φr n P ω (data n i ω) * φ (hHat n ω) P (data n i ω)
  have hR₃ := lem_asymp_var_R3 M hM_unif hA
  have hR₃V : TendstoInProbUnifOn calP Pbg (fun n P ω ↦ R₃ n P ω * condAsymptoticVarRep calP M
      rep repOp (hHat n) P ω) (fun _ ↦ 1) := hR₃.mono hA.isProb_bg (c := 1 + B) (by positivity)
    fun n P hP ω ↦ by
      have hp := (hA.model_mem hP).1; rw [abs_mul, mul_comm (1 + B), condAsymptoticVarRep_of_mem
        _ _ _ _ _ hP hp, abs_of_nonneg (asymptoticVarRep_nonneg _ _ _ hP hp)]
      exact mul_le_mul_of_nonneg_left (hmom P hP hp (hHat n ω) (hA.hHat_mem n ω)).2.2.2
        (abs_nonneg _)
  have hR₃A₂ : TendstoInProbUnifOn calP Pbg (fun n P ω ↦ R₃ n P ω * A₂ n P ω) (fun _ ↦ 1) := by
    dsimp only [R₃, A₂, φr, φ] at hR₃V ⊢; simpa only [← mul_add, sub_add_cancel] using
      (hR₃.mul hA.isProb_bg (avg_phi_sq_sub_var_oP M hM_unif hA)).add hA.isProb_bg hR₃V
  have hR₄_sq : TendstoInProbUnifOn calP Pbg (fun n P ω ↦ √(R₃ n P ω * A₂ n P ω)) (fun _ ↦ 1) :=
    by simpa only [sub_zero, Real.sqrt_zero] using tendstoInProbUnifOn_comp_sub_of_continuousAt
        hA.isProb_bg (a := 0) Real.continuous_sqrt.continuousAt
        (by simpa only [sub_zero] using hR₃A₂)
  have hR₄ : TendstoInProbUnifOn calP Pbg R₄ (fun _ ↦ 1) :=
    hR₄_sq.mono hA.isProb_bg one_pos fun n P _ ω ↦ by
      have hsr := Real.sqrt_le_sqrt (show R₄ n P ω ^ 2 ≤ R₃ n P ω * A₂ n P ω by
        dsimp only [R₄, R₃, A₂]; rw [mul_pow]; exact (mul_le_mul_of_nonneg_left
          (Finset.sum_mul_sq_le_sq_mul_sq (I₂ n) (fun i ↦ φr n P ω (data n i ω))
            (fun i ↦ φ (hHat n ω) P (data n i ω))) (sq_nonneg _)).trans_eq (by ring))
      rw [Real.sqrt_sq_eq_abs] at hsr; rw [one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hsr
  let d (n : ℕ) (P : Measure (𝒳 × ℝ)) (ω : Ω n) := oaPsiHat (repOp (hHat n ω)) (I₂ n)
    (rep (hHat n ω)) (gammaHat n ω) (alphaHat n ω) (fun i ↦ data n i ω) -
    condRepFunctional rep repOp (hHat n) P ω
  have hd₁ : TendstoInProbUnifOn calP Pbg (fun n P ω ↦ d n P ω -
      ((I₂ n).card : ℝ)⁻¹ * ∑ i ∈ I₂ n, φ (hHat n ω) P (data n i ω)) (fun _ ↦ 1) :=
    tendstoInProbUnifOn_eventually_mono hA.isProb_bg one_pos (lem_asymptotic_linearity_psi_scaled
      M hM_unif hA) <| (hA.I₂_tendsto.eventually_ge_atTop 1).mono fun n hn P _ ↦
      Eventually.of_forall fun ω ↦ by
        rw [one_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_sqrt.mpr (by exact_mod_cast hn))
  have hd : TendstoInProbUnifOn calP Pbg d (fun _ ↦ 1) := by
    simpa only [φ, sub_add_cancel] using hd₁.add hA.isProb_bg (avg_phi_sub_zero_oP M hM_unif hA)
  refine tendstoInProbUnifOn_eventually_mono hA.isProb_bg one_pos ((hR₃.add hA.isProb_bg
    (hR₄.const_mul hA.isProb_bg 2)).sub hA.isProb_bg (by
      simpa only [← sq] using hd.mul hA.isProb_bg hd)) ?_
  filter_upwards [hA.I₂_tendsto.eventually_ge_atTop 1] with n hn P hP
  have hp := (hA.model_mem hP).1; have hI₂ : (I₂ n).Nonempty := Finset.card_pos.mp (by omega)
  refine Eventually.of_forall fun ω ↦ le_of_eq <| by
    rw [one_mul]; congr 1; dsimp only [A₂, R₃, R₄, d, φ, φr]
    rw [oaVHat_eq_sum_sq_sub _ hI₂ _ _ _ _ (gammaRep P (rep (hHat n ω)))
      (alphaRep M hP hp (rep (hHat n ω))) (repFunctional (repOp (hHat n ω)) (rep (hHat n ω)) P),
      condRepFunctional_apply]
    simp only [repEstimatingFn_of_mem _ _ _ _ _ hP hp, rPhi_of_mem _ _ _ _ _ _ _ hP hp]; ring

/-- **Lemma 3**: asymptotic linearity of both
$\hat{\psi} - \psi_{\hat{h}}(P)$ and $\hat{V}$. -/
theorem lem_asymptotic_linearity (hM_unif : IsUniformMeanSqCont calP M)
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat) :
    TendstoInProbUnifOn calP Pbg
      (fun n P ω ↦
        (oaPsiHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω)) (gammaHat n ω) (alphaHat n ω)
            (fun i ↦ data n i ω) -
          condRepFunctional rep repOp (hHat n) P ω) -
         ((I₂ n).card : ℝ)⁻¹ * ∑ i ∈ I₂ n,
           repEstimatingFn calP M rep repOp (hHat n ω) P (data n i ω))
      (fun n ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    TendstoInProbUnifOn calP Pbg
      (fun n P ω ↦
        oaVHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω)) (gammaHat n ω) (alphaHat n ω)
            (fun i ↦ data n i ω) -
          ((I₂ n).card : ℝ)⁻¹ * ∑ i ∈ I₂ n,
            (repEstimatingFn calP M rep repOp (hHat n ω) P (data n i ω)) ^ 2)
      (fun _ ↦ 1) :=
  ⟨lem_asymptotic_linearity_psi M hM_unif hA, lem_asymptotic_linearity_var M hM_unif hA⟩

/-! ### 3. Theorem 3 and Corollary 1 -/

/-- **Theorem 3, part 1**: uniform Gaussian convergence of the Studentized
point estimator $(V_{\hat{h},P}/|I_2|)^{-1/2}(\hat{\psi} - \psi_{\hat{h}}(P))
\stackrel{d/\mathcal{P}}{\to} \mathcal{N}(0, 1)$. -/
theorem thm_inferens_dist (hM_unif : IsUniformMeanSqCont calP M)
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat) :
    TendstoInDistGaussianUnifOn calP Pbg
      (fun n P ω ↦
        (√(condAsymptoticVarRep calP M rep repOp (hHat n) P ω / ((I₂ n).card : ℝ)))⁻¹ *
          (oaPsiHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω)) (gammaHat n ω) (alphaHat n ω)
              (fun i ↦ data n i ω) -
            condRepFunctional rep repOp (hHat n) P ω)) := by
  obtain ⟨δ, _, hδ, _, hmom⟩ := phi_moment_and_var_le M hM_unif hA
  obtain ⟨_, _, c, hreg⟩ := hA.exists_reg_bounds; rw [assumpRegBounds_iff] at hreg
  have hc : 0 < c := hreg.2.2.1
  have hprob_pi := isProb_pi_prod (calH := calH) (I₂ := I₂) fun P hP ↦ (hA.model_mem hP).1
  let φ := repEstimatingFn calP M rep repOp
  let Vrep (n : ℕ) := condAsymptoticVarRep calP M rep repOp (hHat n)
  let W (n : ℕ) (ph : Measure (𝒳 × ℝ) × H) (i : I₂ n) (x : I₂ n → 𝒳 × ℝ) := φ ph.2 ph.1 (x i)
  let V (_ : ℕ) (ph : Measure (𝒳 × ℝ) × H) :=
    condAsymptoticVarRep calP M rep repOp (fun _ : Unit ↦ ph.2) ph.1 ()
  have hmfn : ∀ P h, h ∈ calH → Measurable (φ h P) := fun _ _ hh ↦
    measurable_repEstimatingFn_fixed (hA.permissible_rep _ hh)
  have hpm : ∀ {P} {h : H}, h ∈ calH → Measurable (fun p ↦ |φ h P p| ^ (2 + δ)) := fun hh ↦
    measurable_abs_rpow (hmfn _ _ hh) (by linarith)
  have hclt := (tendstoInDistGaussianUnifOn_iff hprob_pi).mp <|
    tendstoInDistGaussianUnifOn_finset_avg_of_const_var (S := calP ×ˢ calH) (P := fun n ph ↦
      Measure.pi (fun _ : I₂ n ↦ ph.1)) hprob_pi (by simpa using hA.I₂_tendsto) (I₂ := fun _ ↦
      (Finset.univ : Finset (I₂ _))) (W := W) (V := V) (fun n ⟨P, h⟩ ⟨_, hh⟩ i _ ↦
      ((hmfn P h hh).comp (measurable_pi_apply i)).aemeasurable) (fun n ⟨P, h⟩ ⟨hP, hh⟩ ↦
      have := (hA.model_mem hP).1; ((iIndepFun_pi (μ := fun _ : I₂ n ↦ P) (X := fun _ ↦ id)
        fun _ ↦ aemeasurable_id).comp (fun _ ↦ φ h P) fun _ ↦ hmfn P h hh).precomp
        (g := (Subtype.val : Finset.univ → I₂ n)) Subtype.val_injective)
      (fun n ⟨P, h⟩ ⟨hP, hh⟩ i _ ↦ have hp := (hA.model_mem hP).1; (integral_pi_eval i
        (hmfn P h hh)).trans (integral_repEstimatingFn_eq_zero (hA.permissible_rep h hh) hP hp
        (hA.model_mem hP).2)) hδ hc (fun n ⟨P, h⟩ ⟨hP, hh⟩ i _ ↦ have := (hA.model_mem hP).1;
        integrable_pi_eval i (hpm hh) (hmom P hP (hA.model_mem hP).1 h hh).1)
      (fun n ⟨P, h⟩ ⟨hP, hh⟩ i _ ↦ by have hp := (hA.model_mem hP).1; rw [integral_pi_eval i
        ((hmfn P h hh).pow_const 2), repEstimatingFn_sq_integral_eq h hP hp]; simp [V,
        condAsymptoticVarRep_of_mem _ _ _ _ _ hP hp]) (fun n ⟨P, h⟩ ⟨hP, hh⟩ ↦ by
        have hp := (hA.model_mem hP).1; simpa [V, condAsymptoticVarRep_of_mem _ _ _ _ _ hP hp]
          using (hreg.2.2.2.2.1 P hP hp h hh).1) (fun n ⟨P, h⟩ ⟨hP, hh⟩ i _ ↦
        have hp := (hA.model_mem hP).1; (integral_pi_eval i (hpm hh)).trans_le
          (hmom P hP hp h hh).2.1)
  let T_main (n : ℕ) (P : Measure (𝒳 × ℝ)) (ω : Ω n) := (√(Vrep n P ω / ((I₂ n).card : ℝ)))⁻¹ *
    (((I₂ n).card : ℝ)⁻¹ * ∑ i ∈ I₂ n, φ (hHat n ω) P (data n i ω))
  have hT_main : TendstoInDistGaussianUnifOn calP Pbg T_main := by
    rw [tendstoInDistGaussianUnifOn_iff hA.isProb_bg]; intro ε hε
    obtain ⟨N, hN⟩ := hclt (ε / 2) (half_pos hε); refine ⟨N, fun n hn P hP t ↦ ?_⟩
    have hp := (hA.model_mem hP).1; have := hA.isProb_bg n P hP
    let F : Ω n × (I₂ n → 𝒳 × ℝ) → ℝ := fun q ↦ (√(Vrep n P q.1 / ((I₂ n).card : ℝ)))⁻¹ *
      (((I₂ n).card : ℝ)⁻¹ * ∑ i : I₂ n, φ (hHat n q.1) P (q.2 i))
    have hF_m : @Measurable (Ω n × (I₂ n → 𝒳 × ℝ)) ℝ ((𝒜₁ n).prod inferInstance)
        inferInstance F := ((((measurable_condAsymptoticVarRep M hA n hP).comp
      measurable_fst).div_const _).sqrt.inv).mul (measurable_const.mul (Finset.measurable_sum
        Finset.univ fun i _ ↦ measurable_repEstimatingFn_eval_pi M hA n hP i))
    rw [show {ω : Ω n | T_main n P ω ≤ t} = {ω | (ω, fun i : I₂ n ↦ data n i.1 ω) ∈ {q | F q ≤ t}}
      from by ext ω; simp only [F, T_main, Set.mem_ofPred_eq]; rw [← Finset.sum_coe_sort (I₂ n)]]
    refine (abs_measureReal_sub_le_of_indep_pi (hA.sub_sigma n) (hA.measurable_data n)
      (hA.hasLaw_data n P hP) (hA.iIndep_data n P hP) (hA.indep_split n P hP)
      (measurableSet_le hF_m measurable_const) (c := cdf (gaussianReal 0 1) t) (ε := ε / 2)
      fun ω ↦ ?_).trans_lt (half_lt_self hε)
    convert (hN n hn (P, hHat n ω) ⟨hP, hA.hHat_mem n ω⟩ t).le using 4
    ext x; simp [F, W, V, Vrep, condAsymptoticVarRep_of_mem _ _ _ _ _ hP hp]
  let R_rem (n : ℕ) (P : Measure (𝒳 × ℝ)) (ω : Ω n) := (√(Vrep n P ω / ((I₂ n).card : ℝ)))⁻¹ *
    ((oaPsiHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω)) (gammaHat n ω) (alphaHat n ω)
      (fun i ↦ data n i ω) - condRepFunctional rep repOp (hHat n) P ω) -
      ((I₂ n).card : ℝ)⁻¹ * ∑ i ∈ I₂ n, φ (hHat n ω) P (data n i ω))
  have hR_rem : TendstoInProbUnifOn calP Pbg R_rem (fun _ ↦ 1) := by
    refine tendstoInProbUnifOn_eventually_mono hA.isProb_bg (inv_pos.mpr (Real.sqrt_pos.mpr hc))
      (lem_asymptotic_linearity_psi_scaled M hM_unif hA) ?_
    filter_upwards [hA.I₂_tendsto.eventually_ge_atTop 1] with n _ P hP
    have hp := (hA.model_mem hP).1; refine Eventually.of_forall fun ω ↦ ?_
    have hV_lb' := (hreg.2.2.2.2.1 P hP hp (hHat n ω) (hA.hHat_mem n ω)).1
    rw [← condAsymptoticVarRep_of_mem calP M rep repOp (hHat n) hP hp] at hV_lb'
    have hV_pos := hc.trans_le hV_lb'; dsimp only [R_rem]
    rw [Real.sqrt_div hV_pos.le, inv_div, div_eq_mul_inv, mul_comm (√((I₂ n).card : ℝ)),
      mul_assoc, abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hV_pos))]
    exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (Real.sqrt_pos.mpr hV_pos)
      (Real.sqrt_pos.mpr hc)).mpr (Real.sqrt_le_sqrt hV_lb')) (abs_nonneg _)
  convert tendstoInDistGaussianUnifOn_add hA.isProb_bg hT_main hR_rem using 1
  ext; dsimp only [T_main, R_rem, φ, Vrep]; ring

/-- **Theorem 3, part 2**: uniform consistency of the variance estimator
$\hat{V} = V_{\hat{h},P} + o_{\mathcal{P}}(1)$. -/
theorem thm_inferens_var (hM_unif : IsUniformMeanSqCont calP M)
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat) :
    TendstoInProbUnifOn calP Pbg
      (fun n P ω ↦
        oaVHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω)) (gammaHat n ω) (alphaHat n ω)
            (fun i ↦ data n i ω) -
          condAsymptoticVarRep calP M rep repOp (hHat n) P ω)
      (fun _ ↦ 1) := by
  simpa only [sub_add_sub_cancel] using
    (lem_asymptotic_linearity_var M hM_unif hA).add hA.isProb_bg
      (avg_phi_sq_sub_var_oP M hM_unif hA)

/-- **Theorem 3**: combined uniform Gaussian limit and variance
consistency for the sample-split outcome-adapted AutoDML estimator. -/
theorem thm_inferens (hM_unif : IsUniformMeanSqCont calP M)
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat) :
    TendstoInDistGaussianUnifOn calP Pbg
      (fun n P ω ↦
        (√(condAsymptoticVarRep calP M rep repOp (hHat n) P ω / ((I₂ n).card : ℝ)))⁻¹ *
          (oaPsiHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω)) (gammaHat n ω) (alphaHat n ω)
              (fun i ↦ data n i ω) -
            condRepFunctional rep repOp (hHat n) P ω)) ∧
    TendstoInProbUnifOn calP Pbg
      (fun n P ω ↦
        oaVHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω)) (gammaHat n ω) (alphaHat n ω)
            (fun i ↦ data n i ω) -
          condAsymptoticVarRep calP M rep repOp (hHat n) P ω)
      (fun _ ↦ 1) :=
  ⟨thm_inferens_dist M hM_unif hA, thm_inferens_var M hM_unif hA⟩

/-- **Corollary 1, part 1**: uniform Gaussian convergence of the
plug-in Studentized estimator $(\hat{V}/|I_2|)^{-1/2}(\hat{\psi} - \psi_{\hat{h}}(P))
\stackrel{d/\mathcal{P}}{\to} \mathcal{N}(0, 1)$. -/
theorem corr_inference_dist (hM_unif : IsUniformMeanSqCont calP M)
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat) :
    TendstoInDistGaussianUnifOn calP Pbg
      (fun n P ω ↦
        (√(oaVHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω)) (gammaHat n ω) (alphaHat n ω)
            (fun i ↦ data n i ω) / ((I₂ n).card : ℝ)))⁻¹ *
          (oaPsiHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω)) (gammaHat n ω) (alphaHat n ω)
              (fun i ↦ data n i ω) -
            condRepFunctional rep repOp (hHat n) P ω)) := by
  obtain ⟨c, hc, hV_lb⟩ := lemma_asymp_alt_var_lb M hA
  let Vrep (n : ℕ) := condAsymptoticVarRep calP M rep repOp (hHat n)
  let VHat (n : ℕ) (ω : Ω n) := oaVHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω))
    (gammaHat n ω) (alphaHat n ω) (fun i ↦ data n i ω)
  let psiHat (n : ℕ) (ω : Ω n) := oaPsiHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω))
    (gammaHat n ω) (alphaHat n ω) (fun i ↦ data n i ω)
  let S' (n : ℕ) (P : Measure (𝒳 × ℝ)) (ω : Ω n) := √(VHat n ω / Vrep n P ω)
  rw [tendstoInDistGaussianUnifOn_iff hA.isProb_bg]; intro ε hε
  obtain ⟨N, hN⟩ := (tendstoInDistGaussianUnifOn_iff hA.isProb_bg).mp
    (tendstoInDistGaussianUnifOn_div_of_tendsto_one hA.isProb_bg (thm_inferens_dist M hM_unif hA)
      (by
        simpa only [Real.sqrt_one] using tendstoInProbUnifOn_comp_sub_of_continuousAt hA.isProb_bg
          (a := 1) Real.continuous_sqrt.continuousAt ((thm_inferens_var M hM_unif hA).mono
          hA.isProb_bg (inv_pos.mpr hc) fun n P hP ω ↦ by
            have hVp := hc.trans_le (hV_lb n P hP ω)
            rw [show VHat n ω / Vrep n P ω - 1 = (VHat n ω - Vrep n P ω) / Vrep n P ω by
                dsimp only [Vrep]; field_simp [hVp.ne'], abs_div, abs_of_pos hVp, div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ hVp hc).mpr (hV_lb n P hP ω))
              (abs_nonneg _)))) ε hε
  refine ⟨N, fun n hn P hP t ↦ ?_⟩
  rw [show {ω : Ω n | (√(VHat n ω / ((I₂ n).card : ℝ)))⁻¹ * (psiHat n ω -
      condRepFunctional rep repOp (hHat n) P ω) ≤ t} = {ω : Ω n | ((√(Vrep n P ω /
      ((I₂ n).card : ℝ)))⁻¹ * (psiHat n ω - condRepFunctional rep repOp (hHat n) P ω)) /
      S' n P ω ≤ t} from by
    ext ω; simp only [Set.mem_ofPred_eq]; refine iff_of_eq (congrArg (· ≤ t) ?_)
    dsimp only [S', Vrep]; have hVp := hc.trans_le (hV_lb n P hP ω)
    have hv_nn : 0 ≤ VHat n ω := oaVHat_nonneg ..; by_cases hv0 : VHat n ω = 0; · simp [hv0]
    by_cases hm0 : ((I₂ n).card : ℝ) = 0; · simp [hm0]
    rw [Real.sqrt_div hv_nn, Real.sqrt_div hVp.le, Real.sqrt_div hv_nn]
    field_simp [(Real.sqrt_pos.mpr (lt_of_le_of_ne hv_nn (Ne.symm hv0))).ne',
      (Real.sqrt_pos.mpr hVp).ne',
      (Real.sqrt_pos.mpr (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hm0))).ne']]
  exact hN n hn P hP t

/-- **Corollary 1, part 2**: uniform asymptotic validity of the
$(1 - t)$ confidence interval
$\hat{\psi} \pm q_{1-t/2}(\hat{V}/|I_2|)^{1/2}$. -/
theorem corr_inference_coverage (hM_unif : IsUniformMeanSqCont calP M)
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let q : ℝ := stdNormalQuantile (1 - t / 2)
    Tendsto
      (fun n ↦ sSup ((fun P : Measure (𝒳 × ℝ) ↦
        |(Pbg n P).real {ω |
            condRepFunctional rep repOp (hHat n) P ω ∈
              Set.Icc
                (oaPsiHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω)) (gammaHat n ω) (alphaHat n ω)
                    (fun i ↦ data n i ω) -
                  q * √(oaVHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω)) (gammaHat n ω)
                    (alphaHat n ω) (fun i ↦ data n i ω) / ((I₂ n).card : ℝ)))
                (oaPsiHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω)) (gammaHat n ω) (alphaHat n ω)
                    (fun i ↦ data n i ω) +
                  q * √(oaVHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω)) (gammaHat n ω)
                    (alphaHat n ω) (fun i ↦ data n i ω) / ((I₂ n).card : ℝ)))} -
          (1 - t)|) '' calP))
      atTop (𝓝 0) := by
  intro q
  let psiHat (n : ℕ) (ω : Ω n) := oaPsiHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω))
    (gammaHat n ω) (alphaHat n ω) (fun i ↦ data n i ω)
  let VHat (n : ℕ) (ω : Ω n) := oaVHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω))
    (gammaHat n ω) (alphaHat n ω) (fun i ↦ data n i ω)
  let σ (n : ℕ) (ω : Ω n) := √(VHat n ω / ((I₂ n).card : ℝ))
  let Z (n : ℕ) (P : Measure (𝒳 × ℝ)) (ω : Ω n) :=
    (σ n ω)⁻¹ * (psiHat n ω - condRepFunctional rep repOp (hHat n) P ω)
  have hcov := tendsto_unif_gaussian_quantile_coverage_on hA.isProb_bg (fun n P hP ↦
    ((((measurable_oaVHat M hA n).div_const _).sqrt.inv).mul ((measurable_oaPsiHat M hA n).sub
      ((hA.measurable_condRepFunctional n hP).mono (hA.sub_sigma n) le_rfl))).aemeasurable)
    (corr_inference_dist M hM_unif hA) ht0 ht1
  obtain ⟨c, hc, hV_lb⟩ := lemma_asymp_alt_var_lb M hA
  have hvar_oP := (tendstoInProbUnifOn_one_iff hA.isProb_bg).mp (thm_inferens_var M hM_unif hA)
  rw [Metric.tendsto_atTop] at hcov ⊢; intro ε hε
  obtain ⟨N₁, hN₁⟩ := hcov (ε / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hvar_oP (c / 2) (half_pos hc) (ε / 3) (by positivity)
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp (hA.I₂_tendsto.eventually_ge_atTop 1)
  refine ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sSup_nonneg
    (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _))]
  rcases calP.eq_empty_or_nonempty with rfl | hcalP; · simp [hε]
  refine (csSup_le (hcalP.image _) ?_).trans_lt (show 2 * ε / 3 < ε by linarith)
  rintro _ ⟨P, hP, rfl⟩; have := hA.isProb_bg n P hP
  have hcp : (0 : ℝ) < (I₂ n).card := Nat.cast_pos.mpr
    (by have := hN₃ n (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)); omega)
  let D := {ω : Ω n | c / 2 < |VHat n ω - condAsymptoticVarRep calP M rep repOp (hHat n) P ω|}
  let E_ci := {ω : Ω n | condRepFunctional rep repOp (hHat n) P ω ∈
    Set.Icc (psiHat n ω - q * σ n ω) (psiHat n ω + q * σ n ω)}
  let E_Z := {ω : Ω n | -q ≤ Z n P ω ∧ Z n P ω ≤ q}
  have h0D (ω : Ω n) (hσ0 : σ n ω = 0) : ω ∈ D := by
    have hsq0 := congrArg (· ^ 2) hσ0; dsimp only [σ] at hsq0
    rw [Real.sq_sqrt (div_nonneg (oaVHat_nonneg ..) hcp.le), zero_pow two_ne_zero,
      div_eq_zero_iff] at hsq0
    simp only [D, VHat, Set.mem_ofPred_eq]; rw [hsq0.resolve_right hcp.ne', zero_sub, abs_neg,
      abs_of_pos (hc.trans_le (hV_lb n P hP ω))]; linarith [hV_lb n P hP ω, hc]
  have h_pos (ω : Ω n) (hσ : 0 < σ n ω) : ω ∈ E_ci ↔ ω ∈ E_Z := by
    simp only [E_ci, E_Z, Z, Set.mem_ofPred_eq, Set.mem_Icc, ← div_eq_inv_mul, le_div_iff₀ hσ,
      div_le_iff₀ hσ]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hZ_lt : |(Pbg n P).real E_Z - (1 - t)| < ε / 3 := by
    have hc1 := hN₁ n (le_trans (le_max_left _ _) hn); rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _))] at hc1
    have hbdd : BddAbove ((fun P' : Measure (𝒳 × ℝ) ↦
        |(Pbg n P').real {ω | -q ≤ Z n P' ω ∧ Z n P' ω ≤ q} - (1 - t)|) '' calP) := ⟨1, by
      rintro _ ⟨P', hP', rfl⟩; have := hA.isProb_bg n P' hP'
      let E' := {ω : Ω n | -q ≤ Z n P' ω ∧ Z n P' ω ≤ q}
      exact abs_sub_le_iff.mpr ⟨by linarith [measureReal_le_one (μ := Pbg n P') (s := E')],
        by linarith [measureReal_nonneg (μ := Pbg n P') (s := E')]⟩⟩
    exact (le_csSup hbdd ⟨P, hP, rfl⟩).trans_lt (by
      simpa only [Z, psiHat, σ, VHat, q, Pi.mul_apply, Pi.inv_apply, Pi.sub_apply] using hc1)
  have hsub {A B : Set (Ω n)} (hAB : ∀ ω, 0 < σ n ω → (ω ∈ A ↔ ω ∈ B)) :
      (Pbg n P).real A ≤ (Pbg n P).real B + (Pbg n P).real D :=
    (measureReal_mono (μ := Pbg n P) (show A ⊆ B ∪ D from fun ω hω ↦
      (eq_or_lt_of_le (Real.sqrt_nonneg _)).elim (fun h0 ↦ Or.inr (h0D ω h0.symm))
        fun hp ↦ Or.inl ((hAB ω hp).mp hω))).trans (measureReal_union_le _ _)
  have hdiff_le : |(Pbg n P).real E_ci - (Pbg n P).real E_Z| ≤ (Pbg n P).real D :=
    abs_sub_le_iff.mpr ⟨by linarith [hsub h_pos], by linarith [hsub fun ω hp ↦ (h_pos ω hp).symm]⟩
  linarith [abs_sub_le ((Pbg n P).real E_ci) ((Pbg n P).real E_Z) (1 - t), hdiff_le,
    hN₂ n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)) P hP]

/-- **Corollary 1**: combined plug-in Studentized Gaussian limit and
uniform confidence interval coverage. -/
theorem corr_inference (hM_unif : IsUniformMeanSqCont calP M)
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat) :
    TendstoInDistGaussianUnifOn calP Pbg
      (fun n P ω ↦
        (√(oaVHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω)) (gammaHat n ω) (alphaHat n ω)
            (fun i ↦ data n i ω) / ((I₂ n).card : ℝ)))⁻¹ *
          (oaPsiHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω)) (gammaHat n ω) (alphaHat n ω)
              (fun i ↦ data n i ω) -
            condRepFunctional rep repOp (hHat n) P ω)) ∧
    ∀ {t : ℝ}, 0 < t → t < 1 →
      let q : ℝ := stdNormalQuantile (1 - t / 2)
      Tendsto
        (fun n ↦ sSup ((fun P : Measure (𝒳 × ℝ) ↦
          |(Pbg n P).real {ω |
              condRepFunctional rep repOp (hHat n) P ω ∈
                Set.Icc
                  (oaPsiHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω)) (gammaHat n ω)
                      (alphaHat n ω) (fun i ↦ data n i ω) -
                    q * √(oaVHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω)) (gammaHat n ω)
                      (alphaHat n ω) (fun i ↦ data n i ω) / ((I₂ n).card : ℝ)))
                  (oaPsiHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω)) (gammaHat n ω)
                      (alphaHat n ω) (fun i ↦ data n i ω) +
                    q * √(oaVHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω)) (gammaHat n ω)
                      (alphaHat n ω) (fun i ↦ data n i ω) / ((I₂ n).card : ℝ)))} -
            (1 - t)|) '' calP))
        atTop (𝓝 0) :=
  ⟨corr_inference_dist M hM_unif hA, fun ht0 ht1 ↦ corr_inference_coverage M hM_unif hA ht0 ht1⟩

end SampleSplitCore

/-! ### 4. Joint Non-Vacuity Witness for Assumptions 1 and 2 -/

section NonVacuityWitness

private def wBit (b : Bool) : ℝ := cond b 1 0
private def wSign (b : Bool) : ℝ := cond b 1 (-1)
private def wRep (h : Bool) (x : ℝ × ℝ) : ℝ × ℝ := if h then x else (x.1, 0)
private def wM (ν : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := ν (1, x.2) - ν (0, x.2)
private def wAtom (θ : ℝ) (b : Bool × Bool × Bool) : (ℝ × ℝ) × ℝ :=
  ((wBit b.1, wBit b.2.1), θ * wBit b.1 + wSign b.2.2)
private def wP (θ : ℝ) : Measure ((ℝ × ℝ) × ℝ) :=
  Measure.sum fun b : Bool × Bool × Bool ↦ (8⁻¹ : ℝ≥0∞) • .dirac (wAtom θ b)
private def wCalP : Set (Measure ((ℝ × ℝ) × ℝ)) := wP '' Set.Icc (1 : ℝ) 2

private lemma wP_isProb (θ : ℝ) : IsProbabilityMeasure (wP θ) :=
  HasSum.isProbabilityMeasure_sum_dirac_ennreal <| by
    convert hasSum_fintype (fun _ : Bool × Bool × Bool ↦ (8⁻¹ : ℝ≥0∞))
    simp [Fintype.card_prod, nsmul_eq_mul, ENNReal.mul_inv_cancel]
private lemma wP_integrable (θ : ℝ) (f : (ℝ × ℝ) × ℝ → ℝ) : Integrable f (wP θ) :=
  integrable_sum_dirac (fun _ ↦ by norm_num) (hasSum_fintype _).summable
private lemma wP_integral (θ : ℝ) (f : (ℝ × ℝ) × ℝ → ℝ) :
    ∫ p, f p ∂(wP θ) = (8 : ℝ)⁻¹ * ∑ b : Bool × Bool × Bool, f (wAtom θ b) := by
  rw [wP, integral_sum_dirac (fun _ ↦ by norm_num), tsum_fintype]; simp [← Finset.mul_sum]
private lemma wP_ae_iff (θ : ℝ) {Q : (ℝ × ℝ) × ℝ → Prop} :
    (∀ᵐ p ∂(wP θ), Q p) ↔ ∀ b : Bool × Bool × Bool, Q (wAtom θ b) := by
  rw [wP, Measure.ae_sum_iff]; simp [show (8⁻¹ : ℝ≥0∞) ≠ 0 by norm_num]
private lemma wIntegral_le_const (θ : ℝ) {f : (ℝ × ℝ) × ℝ → ℝ} {c : ℝ}
    (hf : ∀ b, f (wAtom θ b) ≤ c) : ∫ p, f p ∂(wP θ) ≤ c := have := wP_isProb θ
  (integral_mono_ae (wP_integrable θ _) (integrable_const c) ((wP_ae_iff θ).mpr hf)).trans_eq
    (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
private lemma wP_integral_snd (θ : ℝ) : ∫ p, p.2 ∂(wP θ) = θ / 2 := by
  rw [wP_integral]; simp [Fintype.sum_prod_type, wAtom, wBit, wSign]; ring
private lemma wP_mem_l2 (θ : ℝ) : wP θ ∈ l2OutcomeModel (ℝ × ℝ) := ⟨wP_isProb θ,
  (memLp_two_iff_integrable_sq measurable_snd.aestronglyMeasurable).mpr (wP_integrable θ _)⟩
private lemma wRep_permissible (h : Bool) : IsPermissibleRep wM (wRep h) wM :=
  (isPermissibleRep_iff ..).mpr ⟨by cases h <;> [exact measurable_fst.prodMk measurable_const;
    exact measurable_id], fun _ hη ↦ (hη.comp (by fun_prop)).sub (hη.comp (by fun_prop)),
    fun _ _ _ ↦ by cases h <;> rfl⟩
private lemma wM_msq_bound (θ : ℝ) {ν : ℝ × ℝ → ℝ} (hνm : Measurable ν) :
    MemLp (wM ν) 2 (marginalX (wP θ)) ∧
      ∫ x, (wM ν x) ^ 2 ∂(marginalX (wP θ)) ≤ 4 * ∫ x, (ν x) ^ 2 ∂(marginalX (wP θ)) := by
  have hm := (wRep_permissible true).measurable_map hνm
  rw [marginalX_def, memLp_map_measure_iff hm.aestronglyMeasurable measurable_fst.aemeasurable,
    integral_map measurable_fst.aemeasurable (hm.pow_const 2).aestronglyMeasurable,
    integral_map measurable_fst.aemeasurable (hνm.pow_const 2).aestronglyMeasurable,
    wP_integral, wP_integral]
  refine ⟨(memLp_two_iff_integrable_sq (hm.comp measurable_fst).aestronglyMeasurable).mpr
    (wP_integrable θ _), ?_⟩
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, wAtom, wBit, wM, Bool.cond_false,
    Bool.cond_true]; nlinarith [sq_nonneg (ν (1, 0) + ν (0, 0)), sq_nonneg (ν (1, 1) + ν (0, 1))]
private lemma wM_isAutoDML : IsAutoDMLOperator wCalP wM where
  measurable_map _ hν := (wRep_permissible true).measurable_map hν
  add_ae _ _ _ _ _ _ _ _ := Eventually.of_forall fun _ ↦ by simp [wM]; ring
  smul_ae _ _ _ _ _ _ := Eventually.of_forall fun _ ↦ by simp [wM]; ring
  exists_msq_bound _ := by rintro ⟨θ, _, rfl⟩; exact ⟨4, by simp, fun _ h _ ↦ wM_msq_bound θ h⟩
private lemma wAlphaRep_atom {θ : ℝ} (hP : wP θ ∈ wCalP) (hprob : IsProbabilityMeasure (wP θ))
    (h : Bool) (b : Bool × Bool × Bool) :
    @alphaRep (ℝ × ℝ) (ℝ × ℝ) _ _ wCalP wM wM_isAutoDML (wP θ) hP hprob (wRep h)
      (wRep h (wAtom θ b).1) = 2 * (2 * wBit b.1 - 1) := by
  have := wM_isAutoDML; have := wP_isProb θ; let α₀ : ℝ × ℝ → ℝ := fun x ↦ 2 * (2 * x.1 - 1)
  have hα₀_m : Measurable α₀ := by measurability
  have hriesz_ae : (fun p : (ℝ × ℝ) × ℝ ↦ rieszRep wM hP hprob p.1) =ᵐ[wP θ] fun p ↦
      2 * (2 * (wRep h p.1).1 - 1) := (ae_of_ae_map measurable_fst.aemeasurable
    (rieszRep_ae_eq_of_spec wM hP (wP_mem_l2 θ) hα₀_m ((memLp_map_measure_iff
      hα₀_m.aestronglyMeasurable measurable_fst.aemeasurable).mpr <| (memLp_two_iff_integrable_sq
        (hα₀_m.comp measurable_fst).aestronglyMeasurable).mpr (wP_integrable θ _)) fun _ _ _ ↦ by
      rw [wP_integral, wP_integral]; simp [α₀, Fintype.sum_prod_type, wAtom, wBit, wM]
      ring)).mono fun p hp ↦ by
    dsimp only at hp ⊢; rw [Subsingleton.elim hprob (mem_l2OutcomeModel_iff.mp (wP_mem_l2 θ)).1,
      ← hp]; cases h <;> rfl
  have h_ae := (condExp_rieszRep_ae_eq_alphaRep wM hP hprob
    (wRep_permissible h).measurable_h).symm.trans ((condExp_congr_ae hriesz_ae).trans
    (Eventually.of_forall fun p ↦ congrFun (condExp_of_stronglyMeasurable
      (((wRep_permissible h).measurable_h.comp measurable_fst).comap_le)
      (hα₀_m.stronglyMeasurable.comp_measurable (comap_measurable _)) (wP_integrable θ _)) p))
  cases h <;> exact (wP_ae_iff θ).mp h_ae b
private lemma wCondExp_snd_ae (θ : ℝ) (h : Bool) : (wP θ)[Prod.snd |
    Prod.instMeasurableSpace.comap (fun p : (ℝ × ℝ) × ℝ ↦ wRep h p.1)] =ᵐ[wP θ]
    fun p ↦ θ * p.1.1 := by
  have := wP_isProb θ; let m := Prod.instMeasurableSpace.comap (fun p : (ℝ × ℝ) × ℝ ↦ wRep h p.1)
  have hmCov : m ≤ Prod.instMeasurableSpace :=
    ((wRep_permissible h).measurable_h.comp measurable_fst).comap_le
  have hsm : StronglyMeasurable[m] (fun p ↦ θ * p.1.1) := (show (fun p : (ℝ × ℝ) × ℝ ↦
      θ * p.1.1) = (fun x : ℝ × ℝ ↦ θ * x.1) ∘ (fun p : (ℝ × ℝ) × ℝ ↦ wRep h p.1) from
    funext fun _ ↦ by cases h <;> rfl) ▸ (measurable_const.mul
    measurable_fst).stronglyMeasurable.comp_measurable (comap_measurable _)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmCov (wP_integrable θ _) (fun _ _ _ ↦
    (wP_integrable θ _).integrableOn) (fun s hs _ ↦ ?_) hsm.aestronglyMeasurable).symm
  have hs_m := hmCov _ hs; rcases MeasurableSpace.measurableSet_comap.mp hs with ⟨t, _, rfl⟩
  rw [← integral_indicator hs_m, ← integral_indicator hs_m, wP_integral, wP_integral]; congr 1
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b1 _ ↦ Finset.sum_congr rfl fun b2 _ ↦ ?_
  by_cases hmem : wRep h (wBit b1, wBit b2) ∈ t <;> simp [wAtom, wSign, hmem]; ring
private lemma wGammaRep_atom (θ : ℝ) [IsProbabilityMeasure (wP θ)] (h : Bool)
    (b : Bool × Bool × Bool) : gammaRep (wP θ) (wRep h) (wRep h (wAtom θ b).1) = θ * wBit b.1 :=
  ((wP_ae_iff θ).mp ((condExp_snd_ae_eq_gammaRep (wRep_permissible h).measurable_h
    (wP_integrable θ _)).symm.trans (wCondExp_snd_ae θ h))) b
private lemma wM_gammaRep_atom (θ : ℝ) [IsProbabilityMeasure (wP θ)] (h : Bool)
    (b : Bool × Bool × Bool) : wM (gammaRep (wP θ) (wRep h)) (wRep h (wAtom θ b).1) = θ := by
  rcases b with ⟨b1, b2, _⟩
  rw [wM, show (wRep h (wAtom θ (b1, b2, _)).1).2 = (wRep h (wAtom θ (b1, b2, false)).1).2 from by
      cases h <;> rfl,
    show (1, (wRep h (wAtom θ (b1, b2, false)).1).2) = wRep h (wAtom θ (true, h && b2, false)).1
      from by cases h <;> cases b2 <;> rfl,
    show (0, (wRep h (wAtom θ (b1, b2, false)).1).2) = wRep h (wAtom θ (false, h && b2, false)).1
      from by cases h <;> cases b2 <;> rfl, wGammaRep_atom, wGammaRep_atom]; simp [wBit]
private lemma wRepFunctional_eq (θ : ℝ) [IsProbabilityMeasure (wP θ)] (h : Bool) :
    repFunctional wM (wRep h) (wP θ) = θ := by
  rw [repFunctional_def, autoDMLFunctional_def, ← gammaRep_def, integral_pushMeasure_fst
    (wRep_permissible h).measurable_h ((wRep_permissible h).measurable_map
      (measurable_gammaRep (wP θ) (wRep h))), integral_congr_ae (g := fun _ ↦ θ)
      ((wP_ae_iff θ).mpr (wM_gammaRep_atom θ h)), integral_const, probReal_univ, one_smul]
private def wI1 (n : ℕ) : Finset (Fin n) := Finset.univ.map
  ⟨fun i : Fin (n / 2) ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
private def wI2 (n : ℕ) : Finset (Fin n) := Finset.univ.map
  ⟨fun i : Fin (n - n / 2) ↦ ⟨n / 2 + i.1, by omega⟩,
    fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩
private def wPbg (n : ℕ) (P : Measure ((ℝ × ℝ) × ℝ)) := Measure.pi (fun _ : Fin n ↦ P)
private def wHHat (n : ℕ) (ω : Fin n → (ℝ × ℝ) × ℝ) : Bool :=
  if _ : 0 < n / 2 then if (ω ⟨0, by omega⟩).1.2 = 1 then true else false else false
private def wThetaHat (n : ℕ) (ω : Fin n → (ℝ × ℝ) × ℝ) : ℝ :=
  ((wI1 n).card : ℝ)⁻¹ * ∑ i ∈ wI1 n, 2 * (ω i).1.1 * (ω i).2
private def wUBar (n : ℕ) (ω : Fin n → (ℝ × ℝ) × ℝ) : ℝ :=
  ((wI1 n).card : ℝ)⁻¹ * ∑ i ∈ wI1 n, (2 * (ω i).1.1 - 1)
private def wGammaHat (n : ℕ) (ω : Fin n → (ℝ × ℝ) × ℝ) (z : ℝ × ℝ) : ℝ := wThetaHat n ω * z.1
private def wAlphaHat (n : ℕ) (ω : Fin n → (ℝ × ℝ) × ℝ) (z : ℝ × ℝ) : ℝ :=
  2 * (2 * z.1 - 1) + max (-1) (min 1 (wUBar n ω))
private def wCoordProj (n : ℕ) (ω : Fin n → (ℝ × ℝ) × ℝ) (j : wI1 n) : (ℝ × ℝ) × ℝ := ω j.1
private abbrev wSigma (n : ℕ) := MeasurableSpace.pi.comap (wCoordProj n)
private lemma wPbg_isProb (n : ℕ) {P : Measure ((ℝ × ℝ) × ℝ)} (hP : P ∈ wCalP) :
    IsProbabilityMeasure (wPbg n P) :=
  have ⟨θ, _, e⟩ := hP; have := wP_isProb θ; e ▸ Measure.pi.instIsProbabilityMeasure _
private lemma wDisjoint_I1_I2 (n : ℕ) : Disjoint (wI1 n) (wI2 n) :=
  Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [wI1, wI2, Finset.mem_map, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨⟨a, _⟩, ha⟩ := h1; obtain ⟨⟨b, _⟩, hb⟩ := h2
    have ha' : a = i.1 := congrArg Fin.val ha; have hb' : n / 2 + b = i.1 := congrArg Fin.val hb
    omega
private lemma wIndep_split (n : ℕ) (θ : ℝ) :
    Indep (wSigma n) (MeasurableSpace.pi.comap (fun ω (i : wI2 n) ↦ ω i.1)) (wPbg n (wP θ)) := by
  have := wP_isProb θ
  have hcomap (s : Finset (Fin n)) : MeasurableSpace.pi.comap (fun ω (i : s) ↦ ω i.1) =
      ⨆ i ∈ (s : Set (Fin n)), MeasurableSpace.comap (fun ω : Fin n → (ℝ × ℝ) × ℝ ↦ ω i)
        inferInstance := by
    rw [MeasurableSpace.comap_process_pi (fun (i : s) (ω : Fin n → (ℝ × ℝ) × ℝ) ↦ ω i.1)]
    exact le_antisymm (iSup_le fun i ↦ le_iSup₂ (f := fun j _ ↦ MeasurableSpace.comap
      (fun ω : Fin n → (ℝ × ℝ) × ℝ ↦ ω j) inferInstance) i.1 i.2) (iSup₂_le fun i hi ↦ le_iSup
      (fun j : s ↦ MeasurableSpace.comap (fun ω : Fin n → (ℝ × ℝ) × ℝ ↦ ω j.1) inferInstance)
      ⟨i, hi⟩)
  change Indep (MeasurableSpace.pi.comap (fun ω (i : wI1 n) ↦ ω i.1)) _ (Measure.pi _)
  rw [hcomap (wI1 n), hcomap (wI2 n)]
  exact indep_iSup_of_disjoint (fun i ↦ (measurable_pi_apply i).comap_le) (iIndepFun_pi
    (μ := fun _ : Fin n ↦ wP θ) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).iIndep
    (Finset.disjoint_coe.mpr (wDisjoint_I1_I2 n))
private lemma wCoord_m (n : ℕ) {i : Fin n} (hi : i ∈ wI1 n) :
    @Measurable (Fin n → (ℝ × ℝ) × ℝ) ((ℝ × ℝ) × ℝ) (wSigma n) inferInstance (fun ω ↦ ω i) :=
  (measurable_pi_apply (⟨i, hi⟩ : wI1 n)).comp (comap_measurable (wCoordProj n))
private lemma wHHat_m (n : ℕ) :
    @Measurable (Fin n → (ℝ × ℝ) × ℝ) Bool (wSigma n) inferInstance (wHHat n) := by
  unfold wHHat; by_cases h0 : 0 < n / 2 <;> simp only [h0, ↓reduceDIte]
  · exact Measurable.ite ((measurable_snd.comp (measurable_fst.comp (wCoord_m n
      (Finset.mem_map.mpr ⟨⟨0, h0⟩, Finset.mem_univ _, rfl⟩)))) (measurableSet_singleton 1))
      measurable_const measurable_const
  · exact measurable_const
private lemma wThetaHat_m (n : ℕ) :
    @Measurable (Fin n → (ℝ × ℝ) × ℝ) ℝ (wSigma n) inferInstance (wThetaHat n) :=
  measurable_const.mul (Finset.measurable_sum (wI1 n) fun _ hi ↦ (measurable_const.mul
    (measurable_fst.comp (measurable_fst.comp (wCoord_m n hi)))).mul
    (measurable_snd.comp (wCoord_m n hi)))
private lemma wUBar_m (n : ℕ) :
    @Measurable (Fin n → (ℝ × ℝ) × ℝ) ℝ (wSigma n) inferInstance (wUBar n) :=
  measurable_const.mul (Finset.measurable_sum (wI1 n) fun _ hi ↦ (measurable_const.mul
    (measurable_fst.comp (measurable_fst.comp (wCoord_m n hi)))).sub measurable_const)
private lemma wRate_sq (n : ℕ) (hn : (0 : ℝ) < n) :
    ((n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = (√(n : ℝ))⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le, show (-(1 / 4 : ℝ) * (2 : ℕ)) = -(1 / 2) by
    norm_num, Real.rpow_neg hn.le, Real.sqrt_eq_rpow]
private lemma wAvg_rate_oP {g : (ℝ × ℝ) × ℝ → ℝ} (hg_m : Measurable g)
    (hb : ∀ θ ∈ Set.Icc (1 : ℝ) 2, ∀ b : Bool × Bool × Bool, (g (wAtom θ b)) ^ 2 ≤ 36) :
    TendstoInProbUnifOn wCalP wPbg (fun n P ω ↦ (((wI1 n).card : ℝ)⁻¹ * ∑ i ∈ wI1 n, g (ω i) -
      ∫ p, g p ∂P) / (n : ℝ) ^ (-(1 / 4 : ℝ))) (fun _ ↦ 1) := by
  rw [tendstoInProbUnifOn_one_iff fun n P hP ↦ wPbg_isProb n hP]; intro ε hε η hη
  refine ⟨max 2 (Nat.ceil ((108 / (ε ^ 2 * η)) ^ 2) + 1), fun n hn P hP ↦ ?_⟩
  rcases hP with ⟨θ, hθ, rfl⟩; have := wP_isProb θ; let μ := Measure.pi (fun _ : Fin n ↦ wP θ)
  have h2 : 2 ≤ n := (le_max_left _ _).trans hn; have hce : (wI1 n).card = n / 2 := by simp [wI1]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcp : (0 : ℝ) < (wI1 n).card := hce ▸ Nat.cast_pos.mpr (by omega)
  let X (i : Fin n) (ω : Fin n → (ℝ × ℝ) × ℝ) := g (ω i)
  let S (ω : Fin n → (ℝ × ℝ) × ℝ) := ((wI1 n).card : ℝ)⁻¹ * ∑ i ∈ wI1 n, X i ω
  have hX_lp (i) : MemLp (X i) 2 μ := memLp_pi_eval i hg_m
    ((memLp_two_iff_integrable_sq hg_m.aestronglyMeasurable).mpr (wP_integrable θ _))
  have hS_mean : μ[S] = ∫ p, g p ∂(wP θ) := by rw [integral_const_mul, integral_finsetSum _ fun i
    _ ↦ (hX_lp i).integrable one_le_two, Finset.sum_congr rfl fun i _ ↦ integral_pi_eval i hg_m,
    Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcp.ne']
  have hS_var : Var[S; μ] ≤ 108 / n := by
    have h1 : ((wI1 n).card : ℝ)⁻¹ ^ 2 * ∑ i ∈ wI1 n, Var[X i; μ] ≤ 36 / (wI1 n).card :=
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (variance_le_expectation_sq
        (hX_lp i).aestronglyMeasurable).trans ((integral_pi_eval i (hg_m.pow_const 2)).trans_le
        (wIntegral_le_const θ (hb θ hθ)))) (sq_nonneg _)).trans_eq (by
        rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hcp.ne'])
    dsimp only [S]; rw [variance_const_mul, show (fun ω ↦ ∑ i ∈ wI1 n, X i ω) = ∑ i ∈ wI1 n, X i
        from funext fun _ ↦ by simp, IndepFun.variance_sum (fun i _ ↦ hX_lp i)
        (pairwise_indepFun_pi_comp (wI1 n) hg_m)]
    exact h1.trans ((div_le_div_iff₀ hcp hn_pos).mpr (by
      rw [hce]; exact_mod_cast (by omega : 36 * n ≤ 108 * (n / 2))))
  let a : ℝ := (n : ℝ) ^ (-(1 / 4 : ℝ)); have ha_pos : 0 < a := Real.rpow_pos_of_pos hn_pos _
  have hreal : μ.real {ω | ε < |(S ω - ∫ p, g p ∂(wP θ)) / a|} ≤ Var[S; μ] / (ε * a) ^ 2 :=
    (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne ((measure_mono fun ω hω ↦ by
      rw [Set.mem_ofPred_eq, abs_div, abs_of_pos ha_pos, lt_div_iff₀ ha_pos] at hω; exact hω.le
      ).trans (hS_mean ▸ meas_ge_le_variance_div_sq ((memLp_finsetSum (wI1 n) fun i _ ↦
        hX_lp i).const_mul _) (mul_pos hε ha_pos)))).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg S μ) (sq_nonneg _)))
  have hsqrt_gt : 108 / (ε ^ 2 * η) < √(n : ℝ) := Real.lt_sqrt_of_sq_lt (lt_of_le_of_lt
    (Nat.le_ceil _) (by exact_mod_cast (Nat.lt_of_succ_le (le_trans (le_max_right _ _) hn))))
  refine hreal.trans_lt ((div_le_div_of_nonneg_right hS_var (by positivity)).trans_lt ?_)
  dsimp only [a]; rw [mul_pow, wRate_sq n hn_pos, show (108 / (n : ℝ)) / (ε ^ 2 * (√(n : ℝ))⁻¹) =
      108 / (ε ^ 2 * √(n : ℝ)) by nth_rw 1 [← Real.mul_self_sqrt hn_pos.le]; field_simp
      [(Real.sqrt_pos.mpr hn_pos).ne'], div_lt_iff₀ (by positivity)]
  linarith [(div_lt_iff₀ (mul_pos (sq_pos_of_pos hε) hη)).mp hsqrt_gt]
private lemma wTheta_int (θ : ℝ) : ∫ p, 2 * p.1.1 * p.2 ∂(wP θ) = θ := by
  rw [wP_integral]; simp [Fintype.sum_prod_type, wAtom, wBit, wSign]; ring
private lemma wHrGamma_le (n : ℕ) {θ : ℝ} (_ : wP θ ∈ wCalP) (ω : Fin n → (ℝ × ℝ) × ℝ) :
    rGammaSqCondExp wRep (wHHat n) (wGammaHat n) (wP θ) ω ≤ (wThetaHat n ω - θ) ^ 2 := by
  have := wP_isProb θ; rw [rGammaSqCondExp_of_isFinite]; refine wIntegral_le_const θ fun b ↦ ?_
  rw [wGammaHat, wGammaRep_atom, show (wRep (wHHat n ω) (wAtom θ b).1).1 = wBit b.1 from by
    cases wHHat n ω <;> rfl, ← sub_mul, mul_pow]; cases b.1 <;> simp [wBit, sq_nonneg]
private lemma wHrAlpha_le (n : ℕ) {θ : ℝ} (hP : wP θ ∈ wCalP) (ω : Fin n → (ℝ × ℝ) × ℝ) :
    @rAlphaSqCondExp (ℝ × ℝ) (ℝ × ℝ) Bool (Fin n → (ℝ × ℝ) × ℝ) _ _ wCalP wM wM_isAutoDML
      wRep (wHHat n) (wAlphaHat n) (wP θ) ω ≤ (wUBar n ω) ^ 2 := by
  have := wM_isAutoDML; have hprob := wP_isProb θ; rw [rAlphaSqCondExp_of_mem _ _ _ _ _ hP hprob]
  refine wIntegral_le_const θ fun b ↦ ?_
  rw [wAlphaHat, wAlphaRep_atom hP hprob, show (wRep (wHHat n ω) (wAtom θ b).1).1 = wBit b.1
    by cases wHHat n ω <;> rfl, add_sub_cancel_left, sq_le_sq, abs_le]
  exact ⟨le_max_of_le_right (le_min (by linarith [abs_nonneg (wUBar n ω)]) (neg_abs_le _)),
    max_le (by linarith [abs_nonneg (wUBar n ω)]) ((min_le_right _ _).trans (le_abs_self _))⟩
private lemma wTheta_rate_oP : TendstoInProbUnifOn wCalP wPbg
    (fun n P ω ↦ (wThetaHat n ω - ∫ p, 2 * p.1.1 * p.2 ∂P) / (n : ℝ) ^ (-(1 / 4 : ℝ)))
    (fun _ ↦ 1) := wAvg_rate_oP (g := fun p : (ℝ × ℝ) × ℝ ↦ 2 * p.1.1 * p.2) (by measurability)
  fun _ ⟨h1, h2⟩ ⟨b1, b2, b3⟩ ↦ by cases b1 <;> cases b2 <;> cases b3 <;>
    simp [wAtom, wBit, wSign] <;> nlinarith
private lemma wUBar_rate_oP : TendstoInProbUnifOn wCalP wPbg
    (fun n _ ω ↦ wUBar n ω / (n : ℝ) ^ (-(1 / 4 : ℝ))) (fun _ ↦ 1) :=
  (wAvg_rate_oP (g := fun p : (ℝ × ℝ) × ℝ ↦ 2 * p.1.1 - 1) (by measurability) fun _ _
    ⟨b1, _, _⟩ ↦ by cases b1 <;> simp [wAtom, wBit]; norm_num).mono (fun n _ ↦ wPbg_isProb n)
    one_pos (by rintro _ _ ⟨θ, _, rfl⟩ ω; rw [wUBar, show ∫ p, (2 * p.1.1 - 1) ∂(wP θ) = 0 from by
      rw [wP_integral]; simp [Fintype.sum_prod_type, wAtom, wBit]; norm_num, sub_zero, one_mul])
private lemma wSq_rate_oP {T U : (n : ℕ) → Measure ((ℝ × ℝ) × ℝ) → (Fin n → (ℝ × ℝ) × ℝ) → ℝ}
    (hnn : ∀ n P ω, 0 ≤ T n P ω) (hle : ∀ n, ∀ P ∈ wCalP, ∀ ω, T n P ω ≤ U n P ω ^ 2)
    (hU : TendstoInProbUnifOn wCalP wPbg (fun n P ω ↦ U n P ω / (n : ℝ) ^ (-(1 / 4 : ℝ)))
      (fun _ ↦ 1)) : TendstoInProbUnifOn wCalP wPbg T (fun _ ↦ 1) := by
  have hprob : ∀ n, ∀ P ∈ wCalP, IsProbabilityMeasure (wPbg n P) := fun n _ hP ↦ wPbg_isProb n hP
  refine tendstoInProbUnifOn_eventually_mono hprob one_pos (hU.mul hprob hU) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn P hP
  have ha_pos : 0 < (n : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
  refine Eventually.of_forall fun ω ↦ ?_; rw [one_mul, abs_of_nonneg (hnn n P ω), abs_mul, ← sq,
    abs_div, abs_of_pos ha_pos, div_pow, sq_abs]
  exact (hle n P hP ω).trans ((le_div_iff₀ (sq_pos_of_pos ha_pos)).mpr (mul_le_of_le_one_right
    (sq_nonneg _) (pow_le_one₀ ha_pos.le (Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast hn) (by norm_num)))))
private lemma wWitness_regBounds :
    @AssumpRegBounds (ℝ × ℝ) (ℝ × ℝ) Bool _ _ wCalP wM wM_isAutoDML Set.univ wRep (fun _ ↦ wM)
      (fun n ↦ Fin n → (ℝ × ℝ) × ℝ) wHHat wAlphaHat 27 1 1 := by
  have := wM_isAutoDML; rw [assumpRegBounds_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rintro _ ⟨θ, ⟨h1, h2⟩, rfl⟩; have := wP_isProb θ
    refine ⟨wP_integrable θ _, wIntegral_le_const θ fun ⟨b1, _, b3⟩ ↦ ?_⟩
    have hbd : |θ * wBit b1 + wSign b3| ≤ 3 := by
      cases b1 <;> cases b3 <;> simp only [wBit, wSign, Bool.cond_true, Bool.cond_false] <;>
        rw [abs_le] <;> exact ⟨by linarith, by linarith⟩
    simpa only [wAtom, show (2 + 1 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
      (pow_le_pow_left₀ (abs_nonneg _) hbd 3).trans_eq (by norm_num)
  · rintro _ ⟨θ, hθ, rfl⟩ hprob h _; have hP : wP θ ∈ wCalP := ⟨θ, hθ, rfl⟩
    let m := Prod.instMeasurableSpace.comap (fun q : (ℝ × ℝ) × ℝ ↦ wRep h q.1)
    have hmCov : m ≤ Prod.instMeasurableSpace :=
      ((wRep_permissible h).measurable_h.comp measurable_fst).comap_le
    have h_in : (fun p : (ℝ × ℝ) × ℝ ↦ (p.2 - (wP θ)[Prod.snd | m] p) ^ 2) =ᵐ[wP θ]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [wCondExp_snd_ae θ h, show (fun p : (ℝ × ℝ) × ℝ ↦ (p.2 - θ * p.1.1) ^ 2)
          =ᵐ[wP θ] fun _ ↦ (1 : ℝ) from (wP_ae_iff θ).mpr fun ⟨_, _, b3⟩ ↦ by
        cases b3 <;> simp [wAtom, wSign]] with p h1 hp2; rw [h1]; exact hp2
    have hcv : (fun p : (ℝ × ℝ) × ℝ ↦ Var[Prod.snd; wP θ | m] p) =ᵐ[wP θ] fun _ ↦ 1 :=
      (condExp_congr_ae h_in).trans (Eventually.of_forall <| congrFun (condExp_const hmCov 1))
    have hV : asymptoticVarRep wM wM (wRep h) hP hprob = 4 := by
      rw [asymptoticVarRep_def, integral_congr_ae (g := fun _ ↦ (4 : ℝ)) ((wP_ae_iff θ).mpr fun
        ⟨b1, _, b3⟩ ↦ by simp only [estimatingFn_apply, wM_gammaRep_atom,
          wAlphaRep_atom hP hprob, wGammaRep_atom, wRepFunctional_eq]; cases b1 <;> cases b3 <;>
          simp [wAtom, wBit, wSign] <;> norm_num), integral_const, probReal_univ, one_smul]
    refine ⟨by linarith, (wP_ae_iff θ).mpr fun ⟨b1, _, _⟩ ↦ by
        rw [wAlphaRep_atom hP hprob]; cases b1 <;> simp [wBit] <;> norm_num,
      hcv.mono fun _ h1 ↦ by linarith, wP_integrable θ _,
      (wIntegral_le_const θ (c := 0) fun _ ↦ ?_).trans (by norm_num)⟩
    rw [wM_gammaRep_atom, wRepFunctional_eq, sub_self, abs_zero, Real.zero_rpow (by norm_num)]
  · rintro n _ ⟨θ, _, rfl⟩ ω; exact (wP_ae_iff θ).mpr fun ⟨b1, _, _⟩ ↦ by
      rw [wAlphaHat, show (wRep (wHHat n ω) (wAtom θ _).1).1 = wBit b1 from by
        cases wHHat n ω <;> rfl]
      have hcl : |max (-1) (min 1 (wUBar n ω))| ≤ 1 := abs_le.mpr ⟨by simp, by simp⟩
      have h2 : |2 * (2 * wBit b1 - 1)| ≤ 2 := by cases b1 <;> simp [wBit]; norm_num
      linarith [abs_add_le (2 * (2 * wBit b1 - 1)) (max (-1) (min 1 (wUBar n ω)))]

/-- Joint non-vacuity witness showing that `IsUniformMeanSqCont` and `AssumpAsymptotics` hold
simultaneously on a non-degenerate infinite statistical model `calP` and non-trivial `calH`. -/
theorem exists_assumpAsymptotics_witness :
    ∃ (𝒳 𝒵 H : Type) (_ : MeasurableSpace 𝒳) (_ : MeasurableSpace 𝒵)
      (calP : Set (Measure (𝒳 × ℝ))) (M : (𝒳 → ℝ) → (𝒳 → ℝ)) (_ : IsAutoDMLOperator calP M)
      (calH : Set H) (rep : H → 𝒳 → 𝒵) (repOp : H → (𝒵 → ℝ) → (𝒵 → ℝ)) (Ω : ℕ → Type)
      (𝒜₁ : (n : ℕ) → MeasurableSpace (Ω n)) (mΩ : ∀ n, MeasurableSpace (Ω n))
      (Pbg : (n : ℕ) → Measure (𝒳 × ℝ) → Measure (Ω n)) (κ' : ℕ → Type)
      (I₁ I₂ : (n : ℕ) → Finset (κ' n)) (data : (n : ℕ) → κ' n → Ω n → 𝒳 × ℝ)
      (hHat : (n : ℕ) → Ω n → H) (gammaHat alphaHat : (n : ℕ) → Ω n → 𝒵 → ℝ),
      calP.Infinite ∧ (∃ h₁ ∈ calH, ∃ h₂ ∈ calH, h₁ ≠ h₂) ∧
      (∃ ω₀ ω₁ : Ω 2, hHat 2 ω₀ ≠ hHat 2 ω₁) ∧
      IsUniformMeanSqCont calP M ∧
      @AssumpAsymptotics 𝒳 𝒵 H _ _ calP M _ calH rep repOp Ω 𝒜₁ mΩ Pbg κ' I₁ I₂ data
        hHat gammaHat alphaHat := by
  have := wM_isAutoDML; have hmrep := fun h ↦ (wRep_permissible h).measurable_h
  refine ⟨ℝ × ℝ, ℝ × ℝ, Bool, inferInstance, inferInstance, wCalP, wM, wM_isAutoDML, Set.univ,
    wRep, fun _ ↦ wM, fun n ↦ Fin n → (ℝ × ℝ) × ℝ, wSigma, fun _ ↦ MeasurableSpace.pi, wPbg,
    fun n ↦ Fin n, wI1, wI2, fun _ i ω ↦ ω i, wHHat, wGammaHat, wAlphaHat, ?_,
    ⟨true, trivial, false, trivial, by decide⟩, ⟨fun _ ↦ ((1, 1), 1), fun _ ↦ ((1, 0), 1),
      by simp [wHHat]⟩, (isUniformMeanSqCont_def _ _).mpr ⟨4, by norm_num, fun _ hP ν hνm _ ↦
        have ⟨θ, _, e⟩ := hP; e ▸ wM_msq_bound θ hνm⟩, ?_⟩
  · exact (Set.Icc_infinite (by norm_num : (1 : ℝ) < 2)).image fun a _ b _ hab ↦ by
      simpa [wP_integral_snd] using congrArg (fun μ ↦ ∫ p, p.2 ∂μ) hab
  · refine ⟨fun _ hP ↦ by rcases hP with ⟨θ, _, rfl⟩; exact wP_mem_l2 θ,
      fun h _ ↦ wRep_permissible h, fun n _ hP ↦ wPbg_isProb n hP, wDisjoint_I1_I2,
      tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by simp [wI2]; omega⟩,
      Eventually.of_forall fun n ↦ by simp [wI2],
      ⟨1 / 2, by norm_num, (eventually_ge_atTop 2).mono fun n hn ↦ by
        simp [wI2]; linarith [(by exact_mod_cast (by omega : n ≤ 2 * (n - n / 2)) :
          (n : ℝ) ≤ 2 * (n - n / 2 : ℕ))]⟩,
      fun n ↦ (Measurable.of_eval fun i : wI1 n ↦ measurable_pi_apply i.1).comap_le,
      fun _ i _ ↦ measurable_pi_apply i,
      fun n _ hP i _ ↦ have ⟨θ, _, e⟩ := hP; have := wP_isProb θ; e ▸
        ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩,
      fun n _ hP ↦ have ⟨θ, _, e⟩ := hP; have := wP_isProb θ; e ▸ (iIndepFun_pi
        (μ := fun _ : Fin n ↦ wP θ) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).precomp
        (g := (Subtype.val : wI2 n → Fin n)) Subtype.val_injective,
      fun n _ hP ↦ by rcases hP with ⟨θ, _, rfl⟩; exact wIndep_split n θ, fun _ _ ↦ trivial,
      fun n ↦ measurable_uncurry_comp_of_countable (wHHat_m n) hmrep,
      fun n ↦ (wThetaHat_m n |>.comp measurable_fst).mul (measurable_fst.comp measurable_snd),
      fun n ↦ (measurable_const.mul ((measurable_const.mul (measurable_fst.comp
        measurable_snd)).sub measurable_const)).add (measurable_const.max (measurable_const.min
        ((wUBar_m n).comp measurable_fst))),
      fun n ↦ by
        simp only [wM, wGammaHat, mul_one, mul_zero, sub_zero]; exact (wThetaHat_m n).comp
          measurable_fst,
      fun n P _ _ ↦ measurable_uncurry_comp_of_countable (wHHat_m n) fun h ↦
        measurable_gammaRep P (wRep h),
      fun n P hP hprob ↦ measurable_uncurry_comp_of_countable (wHHat_m n) fun h ↦
        measurable_alphaRep wM hP hprob (wRep h),
      fun n P _ _ ↦ measurable_uncurry_comp_of_countable (wHHat_m n) fun h ↦
        (wRep_permissible h).measurable_map (measurable_gammaRep P (wRep h)),
      ?_, ⟨27, 1, 1, wWitness_regBounds⟩, wSq_rate_oP (fun _ _ _ ↦ rGammaSqCondExp_nonneg ..) (by
        rintro n _ ⟨θ, hθ, rfl⟩ ω; rw [wTheta_int]; exact wHrGamma_le n ⟨θ, hθ, rfl⟩ ω)
        wTheta_rate_oP, wSq_rate_oP (fun _ _ _ ↦ rAlphaSqCondExp_nonneg ..) (by
        rintro n _ ⟨θ, hθ, rfl⟩ ω; exact wHrAlpha_le n ⟨θ, hθ, rfl⟩ ω) wUBar_rate_oP, ?_⟩
    · rintro n ω _ ⟨θ, _, rfl⟩; have hgm : Measurable (wGammaHat n ω) :=
        measurable_const.mul measurable_fst
      rw [marginalX_pushMeasure (hmrep _), marginalX_def, Measure.map_map (hmrep _)
        measurable_fst, memLp_map_measure_iff hgm.aestronglyMeasurable
        ((hmrep _).comp measurable_fst).aemeasurable]
      exact (memLp_two_iff_integrable_sq (hgm.comp ((hmrep _).comp
        measurable_fst)).aestronglyMeasurable).mpr (wP_integrable θ _)
    · refine tendstoInProbUnifOn_eventually_mono (fun n _ hP ↦ wPbg_isProb n hP) one_pos
        (wUBar_rate_oP.mul (fun n _ hP ↦ wPbg_isProb n hP) wTheta_rate_oP) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn P hP; rcases hP with ⟨θ, hθ, rfl⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      refine Eventually.of_forall fun ω ↦ ?_; rw [abs_of_nonneg (by positivity), mul_assoc]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul ((Real.sqrt_le_sqrt (wHrAlpha_le n
        ⟨θ, hθ, rfl⟩ ω)).trans_eq (Real.sqrt_sq_eq_abs _)) ((Real.sqrt_le_sqrt (wHrGamma_le n
        ⟨θ, hθ, rfl⟩ ω)).trans_eq (Real.sqrt_sq_eq_abs _)) (by positivity) (abs_nonneg _))
        (Real.sqrt_nonneg (n : ℝ))).trans_eq ?_
      rw [one_mul, abs_mul, abs_div, abs_div, abs_of_pos (Real.rpow_pos_of_pos hn_pos _),
        div_mul_div_comm, ← sq, wRate_sq n hn_pos, div_inv_eq_mul, wTheta_int]; ring

end NonVacuityWitness

end Papers.arxiv_2607_03351
