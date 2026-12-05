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
public import Papers.arxiv_2607_03351.UniformWLLN
public import Papers.arxiv_2607_03351.UniformAsymptotics
public import Papers.arxiv_2607_03351.SamplingErrorSetup
public import Papers.arxiv_2607_03351.SamplingError
public import PaperLib.Probability.Cdf.QuantileConvergence

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Representation Error, Uniform Coverage, and Uniform Sure Screening

Formalizes Section 4.1 error decomposition and Section 4.3 (`Proposition 3`
/ `\label{thm-rep-error}`, uniform coverage under `\eqref{eq-representation convergence rate}`, and
`Corollary 2` / `\label{cor-var-select}` / `\eqref{eq:uniform-SURE}`) of *Outcome-adapted Automatic
Debiased Machine Learning* (`arXiv:2607.03351v1`), under standard Lean axioms.

## Main declarations

- `repError_decomposition`, `oa_error_decomposition`, `condAutoDMLFunctional`, `repSqErrorCondExp`.
- `thm_rep_error`, `thm_rep_error_cond`, `condExp_repSqError_ae_eq`.
- `repError_oP_of_rate`, `unif_studentized_dist_of_repError_oP`,
  `unif_studentized_dist_of_rep_rate`, `unif_coverage_of_repError_oP`,
  `unif_coverage_of_rep_rate`.
- `coordProj`, `varSupport`, `gammaRep_coordProj_ae_eq`, `repFunctional_coordProj_eq`,
  `cor_var_select_prob_le`, `cor_var_select_sup_le`, `cor_var_select_oP`
  (`\label{cor-var-select}`, `\eqref{eq:uniform-SURE}`).

## Source correspondence

- `\label{sec-asymp}`: `repError_decomposition`, `oa_error_decomposition`.
- `\label{thm-rep-error}`: `thm_rep_error`, `thm_rep_error_cond`, `condExp_repSqError_ae_eq`.
- `\eqref{eq-representation convergence rate}`: `repError_oP_of_rate`,
  `unif_studentized_dist_of_rep_rate`, `unif_coverage_of_rep_rate`.
- `\label{cor-var-select}`, `\eqref{eq:uniform-SURE}`: `coordProj`, `varSupport`,
  `gammaRep_coordProj_ae_eq`, `repFunctional_coordProj_eq`, `cor_var_select_*`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped MeasureTheory ProbabilityTheory ENNReal NNReal Topology

namespace Papers.arxiv_2607_03351

/-! ### 1. Error Decomposition (Section 4.1) and Totalized Maps -/

section ErrorDecomposition

/-- Decomposition of $\hat{\psi} - \psi(P)$ into sampling error and representation error. -/
theorem repError_decomposition {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    (M : (𝒳 → ℝ) → (𝒳 → ℝ)) (Mh : (𝒵 → ℝ) → (𝒵 → ℝ)) (h : 𝒳 → 𝒵)
    (P : Measure (𝒳 × ℝ)) [IsFiniteMeasure P] (psiHat : ℝ) :
    psiHat - autoDMLFunctional M P =
      (psiHat - repFunctional Mh h P) + (repFunctional Mh h P - autoDMLFunctional M P) := by ring

/-- Sample-split error decomposition for `oaPsiHat`. -/
theorem oa_error_decomposition {𝒳 𝒵 H Ω ι : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    (M : (𝒳 → ℝ) → (𝒳 → ℝ)) (rep : H → 𝒳 → 𝒵) (repOp : H → (𝒵 → ℝ) → (𝒵 → ℝ))
    (I₂ : Finset ι) (hHat : Ω → H) (gammaHat alphaHat : Ω → 𝒵 → ℝ)
    (sample : ι → 𝒳 × ℝ) (P : Measure (𝒳 × ℝ)) [IsFiniteMeasure P] (ω : Ω) :
    oaPsiHat (repOp (hHat ω)) I₂ (rep (hHat ω)) (gammaHat ω) (alphaHat ω) sample -
        autoDMLFunctional M P =
      (oaPsiHat (repOp (hHat ω)) I₂ (rep (hHat ω)) (gammaHat ω) (alphaHat ω) sample -
          condRepFunctional rep repOp hHat P ω) +
        (condRepFunctional rep repOp hHat P ω - autoDMLFunctional M P) := by ring

/-- Totalized AutoDML functional equal to `autoDMLFunctional M P` on finite measures. -/
def condAutoDMLFunctional {𝒳 : Type*} [MeasurableSpace 𝒳]
    (M : (𝒳 → ℝ) → (𝒳 → ℝ)) (P : Measure (𝒳 × ℝ)) : ℝ := by
  classical exact if _ : IsFiniteMeasure P then autoDMLFunctional M P else 0

@[simp]
theorem condAutoDMLFunctional_apply {𝒳 : Type*} [MeasurableSpace 𝒳]
    (M : (𝒳 → ℝ) → (𝒳 → ℝ)) (P : Measure (𝒳 × ℝ)) [hfin : IsFiniteMeasure P] :
    condAutoDMLFunctional M P = autoDMLFunctional M P := by simp [condAutoDMLFunctional, hfin]

/-- Totalized conditional-on-$D_1$ squared representation error
$\mathbb{E}_P[(\gamma_{\hat{h},P}(\hat{h}(X)) - \gamma_P(X))^2 \mid D_1]$. -/
def repSqErrorCondExp {𝒳 𝒵 H Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    (rep : H → 𝒳 → 𝒵) (hHat : Ω → H) (P : Measure (𝒳 × ℝ)) (ω : Ω) : ℝ := by
  classical
  exact if _ : IsFiniteMeasure P then
    ∫ x, (gammaRep P (rep (hHat ω)) (rep (hHat ω) x) - regressionFn P x) ^ 2 ∂(marginalX P)
  else 0

@[simp]
theorem repSqErrorCondExp_apply {𝒳 𝒵 H Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    (rep : H → 𝒳 → 𝒵) (hHat : Ω → H) (P : Measure (𝒳 × ℝ)) [hfin : IsFiniteMeasure P]
    (ω : Ω) :
    repSqErrorCondExp rep hHat P ω =
      ∫ x, (gammaRep P (rep (hHat ω)) (rep (hHat ω) x) - regressionFn P x) ^ 2
        ∂(marginalX P) := by simp [repSqErrorCondExp, hfin]

end ErrorDecomposition

/-! ### 2. Proposition 3: Representation Error Bound -/

section RepresentationErrorBound

private lemma abs_integral_le_sqrt_integral_sq {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {f : 𝒳 → ℝ} (hf : MemLp f 2 μ) :
    |∫ x, f x ∂μ| ≤ √(∫ x, (f x) ^ 2 ∂μ) := by
  let m : ℝ := ∫ x, f x ∂μ; have h1 := hf.integrable one_le_two; have h2 := hf.integrable_sq
  have hnn : 0 ≤ ∫ x, (f x - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have ha := integral_add (h2.sub (h1.const_mul (2 * m))) (integrable_const (m ^ 2))
  have hs := integral_sub h2 (h1.const_mul (2 * m))
  dsimp only [Pi.sub_apply, Pi.add_apply] at ha hs
  rw [show (fun x ↦ (f x - m) ^ 2) = fun x ↦ (f x ^ 2 - 2 * m * f x) + m ^ 2 from
    funext fun _ ↦ by ring, ha, hs, integral_const_mul, integral_const, probReal_univ, one_smul]
    at hnn
  have hsq : m ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
    change 0 ≤ ∫ x, f x ^ 2 ∂μ - 2 * m * m + m ^ 2 at hnn; linarith
  simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq

/-- **Proposition 3**: for `P ∈ calP ∩ l2OutcomeModel 𝒳`, permissible
`(h, Mh)`, and mean-square bound `κ_P ≥ 0`,
$|\psi_h(P) - \psi(P)| \le \kappa_P^{1/2}
\mathbb{E}_P[(\gamma_{h,P}(h(X)) - \gamma_P(X))^2]^{1/2}$. -/
theorem thm_rep_error {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ)) [hM : IsAutoDMLOperator calP M]
    {P : Measure (𝒳 × ℝ)} [IsFiniteMeasure P] (hP : P ∈ calP) (hY : P ∈ l2OutcomeModel 𝒳)
    {h : 𝒳 → 𝒵} {Mh : (𝒵 → ℝ) → (𝒵 → ℝ)} (hrep : IsPermissibleRep M h Mh)
    {κ_P : ℝ} (hκ0 : 0 ≤ κ_P)
    (hκ : ∀ ν : 𝒳 → ℝ, Measurable ν → MemLp ν 2 (marginalX P) →
      MemLp (M ν) 2 (marginalX P) ∧
        ∫ x, (M ν x) ^ 2 ∂(marginalX P) ≤ κ_P * ∫ x, (ν x) ^ 2 ∂(marginalX P)) :
    |repFunctional Mh h P - autoDMLFunctional M P| ≤
      √κ_P * √(∫ x, (gammaRep P h (h x) - regressionFn P x) ^ 2 ∂(marginalX P)) := by
  have hprob : IsProbabilityMeasure P := hY.1; have hh := hrep.measurable_h
  have hγh_m := (measurable_gammaRep P h).comp hh
  have hγh_lp := (memLp_marginalX_pushMeasure_iff hh
    (measurable_gammaRep P h).aestronglyMeasurable).mp (memLp_gammaRep hh hY.2)
  have hγ_m := measurable_regressionFn P; have hγ_lp := memLp_regressionFn hY.2
  have hrep_int : repFunctional Mh h P = ∫ x, M (gammaRep P h ∘ h) x ∂(marginalX P) := by
    rw [repFunctional_def, autoDMLFunctional_def, ← gammaRep_def, integral_pushMeasure_fst hh
      (hrep.measurable_map (measurable_gammaRep P h)), integral_congr_ae (Eventually.of_forall
      fun p : 𝒳 × ℝ ↦ hrep.comp_apply (measurable_gammaRep P h) p.1), marginalX_def,
      integral_map measurable_fst.aemeasurable (hM.measurable_map _ hγh_m).aestronglyMeasurable]
  have hlin := hM.linear_ae hP hγh_m hγh_lp hγ_m hγ_lp 1 (-1)
  rw [show (1 : ℝ) • (gammaRep P h ∘ h) + (-1 : ℝ) • regressionFn P =
    gammaRep P h ∘ h - regressionFn P from funext fun _ ↦ by simp [sub_eq_add_neg]] at hlin
  have hdiff_eq : repFunctional Mh h P - autoDMLFunctional M P =
      ∫ x, M (gammaRep P h ∘ h - regressionFn P) x ∂(marginalX P) := by
    rw [hrep_int, autoDMLFunctional_eq_integral_marginalX (calP := calP) M, ← integral_sub
      ((hM.memLp_apply hP hγh_m hγh_lp).integrable one_le_two)
      ((hM.memLp_apply hP hγ_m hγ_lp).integrable one_le_two)]
    refine (integral_congr_ae ?_).symm; filter_upwards [hlin] with x hx
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, neg_mul] at hx; linarith
  obtain ⟨hMdiff_lp, hMdiff_sq⟩ :=
    hκ (gammaRep P h ∘ h - regressionFn P) (hγh_m.sub hγ_m) (hγh_lp.sub hγ_lp)
  rw [hdiff_eq, ← Real.sqrt_mul hκ0]
  exact (abs_integral_le_sqrt_integral_sq hMdiff_lp).trans
    (Real.sqrt_le_sqrt (by simpa only [Pi.sub_apply, Function.comp_apply] using hMdiff_sq))

/-- Conditional-on-$D_1$ version of Proposition 3. -/
theorem thm_rep_error_cond {𝒳 𝒵 H Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ)) [IsAutoDMLOperator calP M]
    {P : Measure (𝒳 × ℝ)} [IsFiniteMeasure P] (hP : P ∈ calP) (hY : P ∈ l2OutcomeModel 𝒳)
    {rep : H → 𝒳 → 𝒵} {repOp : H → (𝒵 → ℝ) → (𝒵 → ℝ)} {hHat : Ω → H} (ω : Ω)
    (hrep : IsPermissibleRep M (rep (hHat ω)) (repOp (hHat ω)))
    {κ_P : ℝ} (hκ0 : 0 ≤ κ_P)
    (hκ : ∀ ν : 𝒳 → ℝ, Measurable ν → MemLp ν 2 (marginalX P) →
      MemLp (M ν) 2 (marginalX P) ∧
        ∫ x, (M ν x) ^ 2 ∂(marginalX P) ≤ κ_P * ∫ x, (ν x) ^ 2 ∂(marginalX P)) :
    |condRepFunctional rep repOp hHat P ω - autoDMLFunctional M P| ≤
      √κ_P * √(∫ x, (gammaRep P (rep (hHat ω)) (rep (hHat ω) x) -
        regressionFn P x) ^ 2 ∂(marginalX P)) := by
  rw [condRepFunctional_apply]; exact thm_rep_error M hP hY hrep hκ0 hκ

end RepresentationErrorBound

/-! ### 3. Conditional Error Identity and Uniform Coverage -/

section UniformCoverageWithRepError

variable {𝒳 𝒵 H : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
  {calP : Set (Measure (𝒳 × ℝ))} (M : (𝒳 → ℝ) → (𝒳 → ℝ)) [IsAutoDMLOperator calP M]
  {calH : Set H} {rep : H → 𝒳 → 𝒵} {repOp : H → (𝒵 → ℝ) → (𝒵 → ℝ)} {Ω : ℕ → Type*}
  {𝒜₁ : (n : ℕ) → MeasurableSpace (Ω n)} [∀ n, MeasurableSpace (Ω n)]
  {Pbg : (n : ℕ) → Measure (𝒳 × ℝ) → Measure (Ω n)} {κ' : ℕ → Type*}
  {I₁ I₂ : (n : ℕ) → Finset (κ' n)} {data : (n : ℕ) → κ' n → Ω n → 𝒳 × ℝ}
  {hHat : (n : ℕ) → Ω n → H} {gammaHat alphaHat : (n : ℕ) → Ω n → 𝒵 → ℝ}

/-- Conditional expectation given `𝒜₁ n` of
$(\gamma_{\hat{h},P}(\hat{h}(X_i)) - \gamma_P(X_i))^2$ for `i ∈ I₂ n` equals the
$P_X$-integral in Proposition 3. -/
theorem condExp_repSqError_ae_eq
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat)
    (n : ℕ) {P : Measure (𝒳 × ℝ)} [IsFiniteMeasure P] (hP : P ∈ calP)
    {i : κ' n} (hi : i ∈ I₂ n) :
    (Pbg n P)[fun ω ↦ (gammaRep P (rep (hHat n ω)) (rep (hHat n ω) (data n i ω).1) -
        regressionFn P (data n i ω).1) ^ 2 | 𝒜₁ n] =ᵐ[Pbg n P]
      fun ω ↦ ∫ x, (gammaRep P (rep (hHat n ω)) (rep (hHat n ω) x) -
        regressionFn P x) ^ 2 ∂(marginalX P) := by
  have hprob : IsProbabilityMeasure P := (hA.model_mem hP).1
  have hprob_bg : IsProbabilityMeasure (Pbg n P) := hA.isProb_bg n P hP
  have hY2 : MemLp Prod.snd 2 P := (hA.model_mem hP).2
  let g : Ω n → 𝒳 × ℝ → ℝ := fun ω p ↦
    gammaRep P (rep (hHat n ω)) (rep (hHat n ω) p.1) - regressionFn P p.1
  have hg_m : @Measurable (Ω n × (𝒳 × ℝ)) ℝ ((𝒜₁ n).prod inferInstance) inferInstance
      (Function.uncurry g) :=
    ((hA.measurable_gammaRep_hHat n P hP).comp <| measurable_fst.prodMk
      ((hA.measurable_rep_hHat n).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).sub
      ((measurable_regressionFn P).comp (measurable_fst.comp measurable_snd))
  have hL2 : ∀ ω ∈ (Set.univ : Set (Ω n)), MemLp (g ω) 2 P ∧
      ∫ p : 𝒳 × ℝ, (g ω p) ^ 2 ∂P ≤ 4 * ∫ p : 𝒳 × ℝ, p.2 ^ 2 ∂P := fun ω _ ↦ by
    have hh := (hA.permissible_rep (hHat n ω) (hA.hHat_mem n ω)).measurable_h
    have h1_ae := condExp_snd_ae_eq_gammaRep hh (hY2.integrable one_le_two)
    have h2_ae := condExp_snd_ae_eq_regressionFn P (hY2.integrable one_le_two)
    have h1_lp : MemLp (fun p : 𝒳 × ℝ ↦ gammaRep P (rep (hHat n ω)) (rep (hHat n ω) p.1)) 2 P :=
      (hY2.condExp one_le_two).ae_eq h1_ae
    have h2_lp : MemLp (fun p : 𝒳 × ℝ ↦ regressionFn P p.1) 2 P :=
      (hY2.condExp one_le_two).ae_eq h2_ae
    have hce_le {m : MeasurableSpace (𝒳 × ℝ)} (hm : m ≤ Prod.instMeasurableSpace)
        {f : 𝒳 × ℝ → ℝ} (hf : P[Prod.snd | m] =ᵐ[P] f) (hflp : MemLp f 2 P) :
        ∫ p : 𝒳 × ℝ, f p ^ 2 ∂P ≤ ∫ p : 𝒳 × ℝ, p.2 ^ 2 ∂P := by
      have hj := Integrable.norm_condExp_rpow_le (m := m) (f := Prod.snd) (p := (2 : ℝ))
        one_le_two (by simpa only [Real.norm_eq_abs, sq_abs, Real.rpow_two] using hY2.integrable_sq)
      refine (integral_mono_ae hflp.integrable_sq integrable_condExp ?_).trans_eq
        (integral_condExp hm)
      filter_upwards [hf, hj] with p hp hjp
      simpa only [← hp, Real.norm_eq_abs, sq_abs, Real.rpow_two] using hjp
    have h1_le := hce_le ((hh.comp measurable_fst).comap_le) h1_ae h1_lp
    have h2_le := hce_le measurable_fst.comap_le h2_ae h2_lp
    have hpt : ∫ p : 𝒳 × ℝ, (g ω p) ^ 2 ∂P ≤ ∫ p : 𝒳 × ℝ, 2 * gammaRep P (rep (hHat n ω))
        (rep (hHat n ω) p.1) ^ 2 + 2 * regressionFn P p.1 ^ 2 ∂P :=
      integral_mono (h1_lp.sub h2_lp).integrable_sq
        ((h1_lp.integrable_sq.const_mul 2).add (h2_lp.integrable_sq.const_mul 2)) fun p ↦ by
        dsimp only [g, Pi.add_apply, Pi.sub_apply]
        nlinarith [sq_nonneg (gammaRep P (rep (hHat n ω)) (rep (hHat n ω) p.1) +
          regressionFn P p.1)]
    have hadd := integral_add (h1_lp.integrable_sq.const_mul 2) (h2_lp.integrable_sq.const_mul 2)
    simp only [integral_const_mul] at hadd
    exact ⟨h1_lp.sub h2_lp, hpt.trans (by rw [hadd]; linarith)⟩
  have hint : Integrable (fun ω ↦ (g ω (data n i ω)) ^ 2) (Pbg n P) := by
    simpa only [Set.indicator_univ, Pi.one_apply, one_mul] using
      (memLp_ind_mul_of_indep (hA.sub_sigma n) (hA.measurable_data n i hi)
        (hA.hasLaw_data n P hP i hi) (hA.indep_data_eval n hP hi) (@MeasurableSet.univ (Ω n)
        (𝒜₁ n)) hg_m (R := 4 * ∫ p : 𝒳 × ℝ, p.2 ^ 2 ∂P) (by positivity) hL2).integrable_sq
  refine (hA.condExp_eval_ae_eq_integral n hP hi (f := fun ω p ↦ g ω p ^ 2)
    (hg_m.pow_const 2) hint).trans (Eventually.of_forall fun ω ↦ ?_)
  have hh := (hA.permissible_rep (hHat n ω) (hA.hHat_mem n ω)).measurable_h
  have hm : Measurable (fun x : 𝒳 ↦ (gammaRep P (rep (hHat n ω)) (rep (hHat n ω) x) -
      regressionFn P x) ^ 2) :=
    (((measurable_gammaRep P _).comp hh).sub (measurable_regressionFn P)).pow_const 2
  exact (integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable).symm.trans
    (by simp [marginalX_def])

private lemma measurable_oaEstimand'
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat)
    (n : ℕ) {i : κ' n} (hi : i ∈ I₂ n) :
    Measurable (fun ω : Ω n ↦ repOp (hHat n ω) (gammaHat n ω) (rep (hHat n ω) (data n i ω).1) +
      alphaHat n ω (rep (hHat n ω) (data n i ω).1) *
        ((data n i ω).2 - gammaHat n ω (rep (hHat n ω) (data n i ω).1))) := by
  have hsub := hA.sub_sigma n; have hdata := hA.measurable_data n i hi
  have hz : Measurable (fun ω : Ω n ↦ (ω, rep (hHat n ω) (data n i ω).1)) :=
    measurable_id.prodMk ((hA.measurable_rep_hHat n).comp <|
      (measurable_id.mono hsub le_rfl).prodMk (measurable_fst.comp hdata))
  have hm {F : (Ω n × 𝒵) → ℝ} (hF : @Measurable (Ω n × 𝒵) ℝ
      ((𝒜₁ n).prod inferInstance) inferInstance F) :=
    (hF.mono (MeasurableSpace.prod_mono hsub le_rfl) le_rfl).comp hz
  exact (hm (hA.measurable_repOp_gammaHat n)).add ((hm (hA.measurable_alphaHat n)).mul
    ((measurable_snd.comp hdata).sub (hm (hA.measurable_gammaHat n))))

private lemma measurable_oaPsiHat'
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat)
    (n : ℕ) : Measurable (fun ω : Ω n ↦ oaPsiHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω))
      (gammaHat n ω) (alphaHat n ω) (fun i ↦ data n i ω)) := by
  simp only [oaPsiHat_def]; exact measurable_const.mul
    (Finset.measurable_sum (I₂ n) fun _ hi ↦ measurable_oaEstimand' M hA n hi)

private lemma measurable_oaVHat'
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat)
    (n : ℕ) : Measurable (fun ω : Ω n ↦ oaVHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω))
      (gammaHat n ω) (alphaHat n ω) (fun i ↦ data n i ω)) := by
  simp only [oaVHat_def, estimatingFn_apply]
  exact measurable_const.mul (Finset.measurable_sum (I₂ n) fun _ hi ↦
    ((measurable_oaEstimand' M hA n hi).sub (measurable_oaPsiHat' M hA n)).pow_const 2)

/-- From `\eqref{eq-representation convergence rate}`, uniform mean-square continuity, and
Proposition 3, the representation error is $o_{\mathcal{P}}(n^{-1/2})$. -/
theorem repError_oP_of_rate (hM_unif : IsUniformMeanSqCont calP M)
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat)
    (hrep_rate : TendstoInProbUnifOn calP Pbg
      (fun n P ω ↦ √(repSqErrorCondExp rep (hHat n) P ω)) (fun n ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)))) :
    TendstoInProbUnifOn calP Pbg
      (fun n P ω ↦ condRepFunctional rep repOp (hHat n) P ω - condAutoDMLFunctional M P)
      (fun n ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  rw [isUniformMeanSqCont_def] at hM_unif; obtain ⟨κ, hκ0, hκ⟩ := hM_unif
  refine hrep_rate.mono hA.isProb_bg (Real.sqrt_pos.mpr hκ0) fun n P hP ω ↦ ?_
  have : IsProbabilityMeasure P := (hA.model_mem hP).1
  simpa only [condAutoDMLFunctional_apply, repSqErrorCondExp_apply,
    abs_of_nonneg (Real.sqrt_nonneg _)] using thm_rep_error_cond M hP (hA.model_mem hP)
      (hHat := hHat n) ω (hA.permissible_rep _ (hA.hHat_mem n ω)) hκ0.le (hκ P hP)

/-- Uniform Gaussian convergence of the plug-in Studentized estimator centered at $\psi(P)$
whenever the representation error is $o_{\mathcal{P}}(n^{-1/2})$. -/
theorem unif_studentized_dist_of_repError_oP (hM_unif : IsUniformMeanSqCont calP M)
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat)
    (hrep_oP : TendstoInProbUnifOn calP Pbg
      (fun n P ω ↦ condRepFunctional rep repOp (hHat n) P ω - condAutoDMLFunctional M P)
      (fun n ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)))) :
    TendstoInDistGaussianUnifOn calP Pbg (fun n P ω ↦
      (√(oaVHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω)) (gammaHat n ω) (alphaHat n ω)
          (fun i ↦ data n i ω) / ((I₂ n).card : ℝ)))⁻¹ *
        (oaPsiHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω)) (gammaHat n ω) (alphaHat n ω)
            (fun i ↦ data n i ω) - condAutoDMLFunctional M P)) := by
  obtain ⟨c, hc, hV_lb⟩ := lemma_asymp_alt_var_lb M hA
  let VHat (n : ℕ) (ω : Ω n) := oaVHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω))
    (gammaHat n ω) (alphaHat n ω) (fun i ↦ data n i ω)
  let σ (n : ℕ) (ω : Ω n) := √(VHat n ω / ((I₂ n).card : ℝ))
  let R (n : ℕ) (P : Measure (𝒳 × ℝ)) (ω : Ω n) :=
    (σ n ω)⁻¹ * (condRepFunctional rep repOp (hHat n) P ω - condAutoDMLFunctional M P)
  have hR_oP : TendstoInProbUnifOn calP Pbg R (fun _ ↦ 1) := by
    rw [tendstoInProbUnifOn_one_iff hA.isProb_bg]; intro ε hε η hη
    obtain ⟨N₁, hN₁⟩ := ((tendstoInProbUnifOn_one_iff hA.isProb_bg).mp
      (thm_inferens_var M hM_unif hA)) (c / 2) (half_pos hc) (η / 2) (half_pos hη)
    obtain ⟨N₂, hN₂⟩ := ((tendstoInProbUnifOn_iff hA.isProb_bg).mp hrep_oP)
      (ε * √(c / 2)) (mul_pos hε (Real.sqrt_pos.mpr (half_pos hc))) (η / 2) (half_pos hη)
    obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp
      ((hA.I₂_tendsto.eventually_ge_atTop 1).and (hA.I₂_le.and (eventually_ge_atTop 1)))
    refine ⟨max N₁ (max N₂ N₃), fun n hn P hP ↦ ?_⟩; have := hA.isProb_bg n P hP
    obtain ⟨_, hI₂_le_n, hn1⟩ := hN₃ n ((le_max_right _ _).trans (le_max_right _ _) |>.trans hn)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hc_pos : (0 : ℝ) < (I₂ n).card := Nat.cast_pos.mpr (by omega)
    let D := {ω : Ω n | c / 2 < |VHat n ω - condAsymptoticVarRep calP M rep repOp (hHat n) P ω|}
    let E := {ω : Ω n | ε * √(c / 2) < |(condRepFunctional rep repOp (hHat n) P ω -
      condAutoDMLFunctional M P) / (n : ℝ) ^ (-(1 / 2 : ℝ))|}
    have hsub : {ω : Ω n | ε < |R n P ω|} ⊆ D ∪ E := fun ω hω ↦ by
      by_cases hωD : ω ∈ D; · exact Or.inl hωD
      refine Or.inr ?_; dsimp only [D, Set.mem_ofPred_eq] at hωD
      have hV_half : c / 2 ≤ VHat n ω := by linarith [(abs_le.mp (not_lt.mp hωD)).1, hV_lb n P hP ω]
      have hσ_lb : √(c / 2) * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ σ n ω := by
        rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow (n : ℝ), ← div_eq_mul_inv,
          ← Real.sqrt_div (half_pos hc).le]
        exact Real.sqrt_le_sqrt <| (div_le_div_of_nonneg_right hV_half hn_pos.le).trans
          (div_le_div_of_nonneg_left (oaVHat_nonneg ..) hc_pos hI₂_le_n)
      have hσ_pos :=
        mul_pos (Real.sqrt_pos.mpr (half_pos hc)) (Real.rpow_pos_of_pos hn_pos (-(1 / 2 : ℝ)))
      have hR_le : |R n P ω| ≤ (√(c / 2))⁻¹ * |(condRepFunctional rep repOp (hHat n) P ω -
          condAutoDMLFunctional M P) / (n : ℝ) ^ (-(1 / 2 : ℝ))| := by
        calc |R n P ω| = (σ n ω)⁻¹ * |condRepFunctional rep repOp (hHat n) P ω -
                condAutoDMLFunctional M P| := by
                rw [show R n P ω = _ from rfl, abs_mul,
                  abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
          _ ≤ (√(c / 2) * (n : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * |condRepFunctional rep repOp (hHat n) P ω -
                condAutoDMLFunctional M P| := mul_le_mul_of_nonneg_right
                ((inv_le_inv₀ (hσ_pos.trans_le hσ_lb) hσ_pos).mpr hσ_lb) (abs_nonneg _)
          _ = _ := by rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hn_pos (-(1 / 2 : ℝ))),
              mul_inv, div_eq_mul_inv]; ring
      exact (lt_div_iff₀ (Real.sqrt_pos.mpr (half_pos hc))).mp
        (by rw [div_eq_inv_mul]; exact lt_of_lt_of_le hω hR_le)
    exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt (by
      linarith [hN₁ n (le_trans (le_max_left _ _) hn) P hP,
        hN₂ n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)) P hP])
  convert tendstoInDistGaussianUnifOn_add hA.isProb_bg (corr_inference_dist M hM_unif hA) hR_oP
    using 1
  ext n P ω; dsimp only [VHat, σ, R]; ring

/-- Uniform Gaussian convergence of the plug-in Studentized estimator centered at $\psi(P)$ under
`\eqref{eq-representation convergence rate}`. -/
theorem unif_studentized_dist_of_rep_rate (hM_unif : IsUniformMeanSqCont calP M)
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat)
    (hrep_rate : TendstoInProbUnifOn calP Pbg
      (fun n P ω ↦ √(repSqErrorCondExp rep (hHat n) P ω)) (fun n ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)))) :
    TendstoInDistGaussianUnifOn calP Pbg (fun n P ω ↦
      (√(oaVHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω)) (gammaHat n ω) (alphaHat n ω)
          (fun i ↦ data n i ω) / ((I₂ n).card : ℝ)))⁻¹ *
        (oaPsiHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω)) (gammaHat n ω) (alphaHat n ω)
            (fun i ↦ data n i ω) - condAutoDMLFunctional M P)) :=
  unif_studentized_dist_of_repError_oP M hM_unif hA (repError_oP_of_rate M hM_unif hA hrep_rate)

/-- Uniform $(1-t)$ confidence interval coverage for $\psi(P)$ whenever the representation error
is $o_{\mathcal{P}}(n^{-1/2})$. -/
theorem unif_coverage_of_repError_oP (hM_unif : IsUniformMeanSqCont calP M)
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat)
    (hrep_oP : TendstoInProbUnifOn calP Pbg
      (fun n P ω ↦ condRepFunctional rep repOp (hHat n) P ω - condAutoDMLFunctional M P)
      (fun n ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let q : ℝ := stdNormalQuantile (1 - t / 2)
    Tendsto (fun n ↦ sSup ((fun P : Measure (𝒳 × ℝ) ↦ |(Pbg n P).real {ω |
      condAutoDMLFunctional M P ∈ Set.Icc
        (oaPsiHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω)) (gammaHat n ω) (alphaHat n ω)
            (fun i ↦ data n i ω) - q * √(oaVHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω))
            (gammaHat n ω) (alphaHat n ω) (fun i ↦ data n i ω) / ((I₂ n).card : ℝ)))
        (oaPsiHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω)) (gammaHat n ω) (alphaHat n ω)
            (fun i ↦ data n i ω) + q * √(oaVHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω))
            (gammaHat n ω) (alphaHat n ω) (fun i ↦ data n i ω) / ((I₂ n).card : ℝ)))} -
      (1 - t)|) '' calP)) atTop (𝓝 0) := by
  intro q
  let psiHat (n : ℕ) (ω : Ω n) := oaPsiHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω))
    (gammaHat n ω) (alphaHat n ω) (fun i ↦ data n i ω)
  let VHat (n : ℕ) (ω : Ω n) := oaVHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω))
    (gammaHat n ω) (alphaHat n ω) (fun i ↦ data n i ω)
  let σ (n : ℕ) (ω : Ω n) := √(VHat n ω / ((I₂ n).card : ℝ))
  let Z (n : ℕ) (P : Measure (𝒳 × ℝ)) (ω : Ω n) :=
    (σ n ω)⁻¹ * (psiHat n ω - condAutoDMLFunctional M P)
  have hcov := tendsto_unif_gaussian_quantile_coverage_on hA.isProb_bg (fun n _ _ ↦
    ((((measurable_oaVHat' M hA n).div_const _).sqrt.inv).mul
      ((measurable_oaPsiHat' M hA n).sub measurable_const)).aemeasurable)
    (unif_studentized_dist_of_repError_oP M hM_unif hA hrep_oP) ht0 ht1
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
  let E_ci := {ω : Ω n | condAutoDMLFunctional M P ∈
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
      have hle1 : (Pbg n P').real {ω : Ω n | -q ≤ Z n P' ω ∧ Z n P' ω ≤ q} ≤ 1 := measureReal_le_one
      have hnn : 0 ≤ (Pbg n P').real {ω : Ω n | -q ≤ Z n P' ω ∧ Z n P' ω ≤ q} := measureReal_nonneg
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩⟩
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

/-- Uniform $(1-t)$ confidence interval coverage for $\psi(P)$ under
`\eqref{eq-representation convergence rate}` (Section 4.3). -/
theorem unif_coverage_of_rep_rate (hM_unif : IsUniformMeanSqCont calP M)
    (hA : AssumpAsymptotics calP M calH rep repOp Ω 𝒜₁ Pbg κ' I₁ I₂ data hHat gammaHat alphaHat)
    (hrep_rate : TendstoInProbUnifOn calP Pbg
      (fun n P ω ↦ √(repSqErrorCondExp rep (hHat n) P ω)) (fun n ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let q : ℝ := stdNormalQuantile (1 - t / 2)
    Tendsto (fun n ↦ sSup ((fun P : Measure (𝒳 × ℝ) ↦ |(Pbg n P).real {ω |
      condAutoDMLFunctional M P ∈ Set.Icc
        (oaPsiHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω)) (gammaHat n ω) (alphaHat n ω)
            (fun i ↦ data n i ω) - q * √(oaVHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω))
            (gammaHat n ω) (alphaHat n ω) (fun i ↦ data n i ω) / ((I₂ n).card : ℝ)))
        (oaPsiHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω)) (gammaHat n ω) (alphaHat n ω)
            (fun i ↦ data n i ω) + q * √(oaVHat (repOp (hHat n ω)) (I₂ n) (rep (hHat n ω))
            (gammaHat n ω) (alphaHat n ω) (fun i ↦ data n i ω) / ((I₂ n).card : ℝ)))} -
      (1 - t)|) '' calP)) atTop (𝓝 0) :=
  unif_coverage_of_repError_oP M hM_unif hA (repError_oP_of_rate M hM_unif hA hrep_rate) ht0 ht1

end UniformCoverageWithRepError

/-! ### 4. Corollary 2: Variable Selection and Uniform Sure Screening -/

section VariableSelectionAndSureScreening

/-- Coordinate projection on `Fin d → ℝ` retaining coordinates in `S : Finset (Fin d)`. -/
def coordProj {d : ℕ} (S : Finset (Fin d)) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ if i ∈ S then x i else 0

theorem coordProj_def {d : ℕ} (S : Finset (Fin d)) (x : Fin d → ℝ) :
    coordProj S x = fun i ↦ if i ∈ S then x i else 0 := by rfl

@[simp, grind =]
theorem coordProj_apply {d : ℕ} (S : Finset (Fin d)) (x : Fin d → ℝ) (i : Fin d) :
    coordProj S x i = if i ∈ S then x i else 0 := by rfl

@[fun_prop]
theorem measurable_coordProj {d : ℕ} (S : Finset (Fin d)) : Measurable (coordProj S) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases hi : i ∈ S <;> simp [hi, measurable_pi_apply, measurable_const]

theorem coordProj_idem {d : ℕ} (S : Finset (Fin d)) (x : Fin d → ℝ) :
    coordProj S (coordProj S x) = coordProj S x := by
  ext i; by_cases hi : i ∈ S <;> simp [hi]

theorem coordProj_comp_of_subset {d : ℕ} {S T : Finset (Fin d)} (hST : S ⊆ T) (x : Fin d → ℝ) :
    coordProj S (coordProj T x) = coordProj S x := by
  ext i; by_cases hi : i ∈ S <;> simp [hi, show i ∈ S → i ∈ T from fun h ↦ hST h]

/-- Active support $S(P) = \{i \in \{1, \ldots, d\} : \beta_{P, i} \neq 0\}$. -/
def varSupport {d : ℕ} (β : Measure ((Fin d → ℝ) × ℝ) → Fin d → ℝ)
    (P : Measure ((Fin d → ℝ) × ℝ)) : Finset (Fin d) :=
  Finset.univ.filter fun i ↦ β P i ≠ 0

theorem varSupport_def {d : ℕ} (β : Measure ((Fin d → ℝ) × ℝ) → Fin d → ℝ)
    (P : Measure ((Fin d → ℝ) × ℝ)) :
    varSupport β P = Finset.univ.filter fun i ↦ β P i ≠ 0 := by rfl

@[simp]
theorem mem_varSupport_iff {d : ℕ} (β : Measure ((Fin d → ℝ) × ℝ) → Fin d → ℝ)
    (P : Measure ((Fin d → ℝ) × ℝ)) (i : Fin d) : i ∈ varSupport β P ↔ β P i ≠ 0 := by
  simp [varSupport_def]

private lemma linearIndex_sum_coordProj_eq {d : ℕ} {β : Fin d → ℝ} {S : Finset (Fin d)}
    (hsub : (Finset.univ.filter fun i ↦ β i ≠ 0) ⊆ S) (x : Fin d → ℝ) :
    ∑ i : Fin d, β i * coordProj S x i = ∑ i : Fin d, β i * x i := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hi : i ∈ S
  · simp [hi]
  · simp [hi, not_not.mp fun hne ↦ hi (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))]

private lemma exists_measurable_index_fn_ae_eq {d : ℕ} {P : Measure ((Fin d → ℝ) × ℝ)}
    [IsProbabilityMeasure P] {β : Fin d → ℝ} {η : ℝ → ℝ}
    (hreg : regressionFn P =ᵐ[marginalX P] fun x ↦ η (∑ i, β i * x i)) :
    ∃ φ : ℝ → ℝ, Measurable φ ∧ regressionFn P =ᵐ[marginalX P] fun x ↦ φ (∑ i, β i * x i) := by
  let μ := marginalX P; let L : (Fin d → ℝ) → ℝ := fun x ↦ ∑ i, β i * x i
  have hL_m : Measurable L :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
  obtain ⟨B, hsub_B, hB_m, hB_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hreg)
  let κ : Kernel ℝ (Fin d → ℝ) := condDistrib id L μ
  let E : Set (ℝ × (Fin d → ℝ)) := {p | p.1 = L p.2}ᶜ ∪ Set.univ ×ˢ B
  have hE_m : MeasurableSet E := (measurableSet_eq_fun measurable_fst
    (hL_m.comp measurable_snd)).compl.union (MeasurableSet.univ.prod hB_m)
  have hae_null : ∀ᵐ t ∂(μ.map L), κ t (Prod.mk t ⁻¹' E) = 0 :=
    (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hE_m)).mp (by
      rw [← Measure.compProd_apply hE_m, compProd_map_condDistrib hL_m.aemeasurable
        aemeasurable_id, Measure.map_apply (hL_m.prodMk measurable_id) hE_m,
        show (fun x : Fin d → ℝ ↦ (L x, id x)) ⁻¹' E = B from by ext x; simp [E], hB_zero])
  let φ : ℝ → ℝ := fun t ↦ ∫ y : Fin d → ℝ, regressionFn P y ∂(κ t)
  have hφ_ae_map : ∀ᵐ t ∂(μ.map L), φ t = η t := by
    filter_upwards [hae_null] with t ht
    have hae_y : ∀ᵐ y ∂(κ t), t = L y ∧ y ∉ B := by
      rw [ae_iff, show {y : Fin d → ℝ | ¬ (t = L y ∧ y ∉ B)} = Prod.mk t ⁻¹' E from by
        ext y; simp [E, imp_iff_not_or]]; exact ht
    have hae_reg : (fun y : Fin d → ℝ ↦ regressionFn P y) =ᵐ[κ t] fun _ ↦ η t := by
      filter_upwards [hae_y] with y ⟨htL, hyB⟩
      rw [show regressionFn P y = η (L y) from not_not.mp fun hne ↦ hyB (hsub_B hne), ← htL]
    have : IsProbabilityMeasure (κ t) := IsMarkovKernel.isProbabilityMeasure t
    rw [show φ t = ∫ y, regressionFn P y ∂(κ t) from rfl, integral_congr_ae hae_reg,
      integral_const, probReal_univ, one_smul]
  have hφ_ae : (fun x ↦ φ (∑ i, β i * x i)) =ᵐ[marginalX P] fun x ↦ η (∑ i, β i * x i) :=
    ae_of_ae_map hL_m.aemeasurable hφ_ae_map
  exact ⟨φ, ((measurable_regressionFn P).comp measurable_snd).stronglyMeasurable
    |>.integral_condDistrib.measurable, hreg.trans hφ_ae.symm⟩

/-- Under $\gamma_P(x) = \eta_P(\beta_P^\top x)$, whenever `varSupport β P ⊆ S`,
$\gamma_{\mathrm{proj}_S, P}(\mathrm{proj}_S(x)) = \gamma_P(x)$ $P_X$-a.e. -/
theorem gammaRep_coordProj_ae_eq {d : ℕ} {β : Measure ((Fin d → ℝ) × ℝ) → Fin d → ℝ}
    {η : Measure ((Fin d → ℝ) × ℝ) → ℝ → ℝ} {P : Measure ((Fin d → ℝ) × ℝ)}
    [IsFiniteMeasure P] (hY : P ∈ l2OutcomeModel (Fin d → ℝ))
    (hreg : regressionFn P =ᵐ[marginalX P] fun x ↦ η P (∑ i, β P i * x i))
    {S : Finset (Fin d)} (hsub : varSupport β P ⊆ S) :
    (fun x : Fin d → ℝ ↦ gammaRep P (coordProj S) (coordProj S x)) =ᵐ[marginalX P]
      regressionFn P := by
  have hprob : IsProbabilityMeasure P := hY.1
  obtain ⟨φ, hφ_m, hφ_ae⟩ := exists_measurable_index_fn_ae_eq hreg
  let h := coordProj S; have hh := measurable_coordProj S
  let mS : MeasurableSpace ((Fin d → ℝ) × ℝ) :=
    (inferInstance : MeasurableSpace (Fin d → ℝ)).comap fun p ↦ h p.1
  have hmS_le_X : mS ≤ (inferInstance : MeasurableSpace (Fin d → ℝ)).comap Prod.fst := by
    change MeasurableSpace.comap (h ∘ Prod.fst) inferInstance ≤ MeasurableSpace.comap Prod.fst _
    rw [← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hh.comap_le
  have hL_m : Measurable (fun z : Fin d → ℝ ↦ φ (∑ i, β P i * z i)) := hφ_m.comp
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_pi_apply i))
  have hg_P : (fun p : (Fin d → ℝ) × ℝ ↦ regressionFn P p.1) =ᵐ[P]
      fun p ↦ φ (∑ i, β P i * (h p.1) i) := by
    rw [← show (fun p : (Fin d → ℝ) × ℝ ↦ φ (∑ i, β P i * p.1 i)) = fun p ↦
        φ (∑ i, β P i * (h p.1) i) from funext fun p ↦ congrArg φ
      (linearIndex_sum_coordProj_eq (by simpa [varSupport_def] using hsub) p.1).symm]
    exact ae_of_ae_map measurable_fst.aemeasurable hφ_ae
  have hsm : StronglyMeasurable[mS] (fun p : (Fin d → ℝ) × ℝ ↦ φ (∑ i, β P i * (h p.1) i)) :=
    hL_m.stronglyMeasurable.comp_measurable (comap_measurable _)
  have hint_reg : Integrable (fun p : (Fin d → ℝ) × ℝ ↦ regressionFn P p.1) P :=
    (integrable_map_measure (measurable_regressionFn P).aestronglyMeasurable
      measurable_fst.aemeasurable).mp (by simpa [marginalX_def] using
        (memLp_regressionFn hY.2).integrable one_le_two)
  have hcond_eq : (fun p : (Fin d → ℝ) × ℝ ↦ gammaRep P h (h p.1)) =ᵐ[P]
      fun p ↦ regressionFn P p.1 := by
    filter_upwards [condExp_snd_ae_eq_gammaRep (P := P) hh (hY.2.integrable one_le_two),
      (condExp_condExp_of_le (μ := P) (f := Prod.snd) hmS_le_X measurable_fst.comap_le).symm,
      condExp_congr_ae (m := mS)
        ((condExp_snd_ae_eq_regressionFn P (hY.2.integrable one_le_two)).trans hg_P), hg_P]
      with p hp1 hp2 hp3 hp4
    rw [← hp1, hp2, hp3, congrFun (condExp_of_stronglyMeasurable
      (hmS_le_X.trans measurable_fst.comap_le) hsm (hint_reg.congr hg_P)) p, ← hp4]
  rw [marginalX_def]; exact (ae_map_iff measurable_fst.aemeasurable
    (measurableSet_eq_fun ((measurable_gammaRep P h).comp hh) (measurable_regressionFn P))).mpr
    hcond_eq

/-- Under `varSupport β P ⊆ S` and permissibility of `coordProj S`,
`repFunctional Mh (coordProj S) P = autoDMLFunctional M P`. -/
theorem repFunctional_coordProj_eq {d : ℕ} {calP : Set (Measure ((Fin d → ℝ) × ℝ))}
    (M : ((Fin d → ℝ) → ℝ) → ((Fin d → ℝ) → ℝ)) [IsAutoDMLOperator calP M]
    {β : Measure ((Fin d → ℝ) × ℝ) → Fin d → ℝ} {η : Measure ((Fin d → ℝ) × ℝ) → ℝ → ℝ}
    {P : Measure ((Fin d → ℝ) × ℝ)} [IsFiniteMeasure P] (hP : P ∈ calP)
    (hY : P ∈ l2OutcomeModel (Fin d → ℝ))
    (hreg : regressionFn P =ᵐ[marginalX P] fun x ↦ η P (∑ i, β P i * x i))
    {S : Finset (Fin d)} (hsub : varSupport β P ⊆ S)
    {Mh : ((Fin d → ℝ) → ℝ) → ((Fin d → ℝ) → ℝ)} (hrep : IsPermissibleRep M (coordProj S) Mh) :
    repFunctional Mh (coordProj S) P = autoDMLFunctional M P :=
  have : IsProbabilityMeasure P := hY.1
  prop_rep_functional_eq M Mh (coordProj S) hrep hP hY.2
    (Or.inl (ae_of_ae_map measurable_fst.aemeasurable (gammaRep_coordProj_ae_eq hY hreg hsub)))

/-- Event-level bound in **Corollary 2**. -/
theorem cor_var_select_prob_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {calP : Set (Measure ((Fin d → ℝ) × ℝ))}
    (M : ((Fin d → ℝ) → ℝ) → ((Fin d → ℝ) → ℝ)) [IsAutoDMLOperator calP M]
    (β : Measure ((Fin d → ℝ) × ℝ) → Fin d → ℝ) (η : Measure ((Fin d → ℝ) × ℝ) → ℝ → ℝ)
    (repOp : Finset (Fin d) → ((Fin d → ℝ) → ℝ) → ((Fin d → ℝ) → ℝ))
    (hrep : ∀ S : Finset (Fin d), IsPermissibleRep M (coordProj S) (repOp S))
    {P : Measure ((Fin d → ℝ) × ℝ)} [IsFiniteMeasure P] (hP : P ∈ calP)
    (hY : P ∈ l2OutcomeModel (Fin d → ℝ))
    (hreg : regressionFn P =ᵐ[marginalX P] fun x ↦ η P (∑ i, β P i * x i))
    {μ : Measure Ω} [IsProbabilityMeasure μ] {SHat : Ω → Finset (Fin d)}
    (hS_meas : MeasurableSet {ω : Ω | varSupport β P ⊆ SHat ω}) :
    μ.real {ω | condRepFunctional coordProj repOp SHat P ω ≠ condAutoDMLFunctional M P} ≤
      1 - μ.real {ω | varSupport β P ⊆ SHat ω} := by
  have hsub : {ω : Ω | condRepFunctional coordProj repOp SHat P ω ≠ condAutoDMLFunctional M P} ⊆
      ({ω : Ω | varSupport β P ⊆ SHat ω})ᶜ := fun ω hne hinc ↦ by
    apply hne; rw [condRepFunctional_apply, condAutoDMLFunctional_apply]
    exact repFunctional_coordProj_eq M hP hY hreg hinc (hrep (SHat ω))
  exact (measureReal_mono hsub).trans_eq (by rw [measureReal_compl hS_meas, probReal_univ])

/-- **Corollary 2, part 1**:
$\sup_{P \in \mathcal{P}} \mathbb{P}_P(\psi_{\hat{h}}(P) \neq \psi(P)) \le
1 - \inf_{P \in \mathcal{P}} \mathbb{P}_P(S(P) \subseteq \hat{S})$. -/
theorem cor_var_select_sup_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {calP : Set (Measure ((Fin d → ℝ) × ℝ))}
    (M : ((Fin d → ℝ) → ℝ) → ((Fin d → ℝ) → ℝ)) [IsAutoDMLOperator calP M]
    (hmodel : calP ⊆ l2OutcomeModel (Fin d → ℝ))
    (β : Measure ((Fin d → ℝ) × ℝ) → Fin d → ℝ) (η : Measure ((Fin d → ℝ) × ℝ) → ℝ → ℝ)
    (hreg : ∀ P ∈ calP, ∀ [IsFiniteMeasure P],
      regressionFn P =ᵐ[marginalX P] fun x ↦ η P (∑ i, β P i * x i))
    (repOp : Finset (Fin d) → ((Fin d → ℝ) → ℝ) → ((Fin d → ℝ) → ℝ))
    (hrep : ∀ S : Finset (Fin d), IsPermissibleRep M (coordProj S) (repOp S))
    (μ : Measure ((Fin d → ℝ) × ℝ) → Measure Ω) (hprob : ∀ P ∈ calP, IsProbabilityMeasure (μ P))
    (SHat : Ω → Finset (Fin d))
    (hS_meas : ∀ P ∈ calP, MeasurableSet {ω : Ω | varSupport β P ⊆ SHat ω}) :
    sSup ((fun P : Measure ((Fin d → ℝ) × ℝ) ↦
        (μ P).real {ω | condRepFunctional coordProj repOp SHat P ω ≠
          condAutoDMLFunctional M P}) '' calP) ≤
      1 - sInf ((fun P : Measure ((Fin d → ℝ) × ℝ) ↦
        (μ P).real {ω | varSupport β P ⊆ SHat ω}) '' calP) := by
  rcases calP.eq_empty_or_nonempty with rfl | hne; · simp
  refine csSup_le (hne.image _) ?_; rintro _ ⟨P, hP, rfl⟩
  have := hprob P hP; have : IsProbabilityMeasure P := (hmodel hP).1
  have hpt := cor_var_select_prob_le (μ := μ P) M β η repOp hrep hP (hmodel hP) (hreg P hP)
    (hS_meas P hP)
  have hinf := csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact measureReal_nonneg⟩
    (Set.mem_image_of_mem (fun P' : Measure ((Fin d → ℝ) × ℝ) ↦
      (μ P').real {ω | varSupport β P' ⊆ SHat ω}) hP)
  dsimp only at hinf ⊢; linarith

/-- **Corollary 2, part 2** (`\label{cor-var-select}`, `\eqref{eq:uniform-SURE}`):
under uniform sure screening, $|\psi_{\hat{h}}(P) - \psi(P)| = o_{\mathcal{P}}(a_n)$ for every
positive sequence $a_n > 0$. -/
theorem cor_var_select_oP {d : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {calP : Set (Measure ((Fin d → ℝ) × ℝ))}
    (M : ((Fin d → ℝ) → ℝ) → ((Fin d → ℝ) → ℝ)) [IsAutoDMLOperator calP M]
    (hmodel : calP ⊆ l2OutcomeModel (Fin d → ℝ))
    (β : Measure ((Fin d → ℝ) × ℝ) → Fin d → ℝ) (η : Measure ((Fin d → ℝ) × ℝ) → ℝ → ℝ)
    (hreg : ∀ P ∈ calP, ∀ [IsFiniteMeasure P],
      regressionFn P =ᵐ[marginalX P] fun x ↦ η P (∑ i, β P i * x i))
    (repOp : Finset (Fin d) → ((Fin d → ℝ) → ℝ) → ((Fin d → ℝ) → ℝ))
    (hrep : ∀ S : Finset (Fin d), IsPermissibleRep M (coordProj S) (repOp S))
    (Pbg : (n : ℕ) → Measure ((Fin d → ℝ) × ℝ) → Measure (Ω n))
    (hprob : ∀ n, ∀ P ∈ calP, IsProbabilityMeasure (Pbg n P))
    (SHat : (n : ℕ) → Ω n → Finset (Fin d))
    (hS_meas : ∀ n, ∀ P ∈ calP, MeasurableSet {ω : Ω n | varSupport β P ⊆ SHat n ω})
    (hSURE : Tendsto (fun n ↦ sInf ((fun P : Measure ((Fin d → ℝ) × ℝ) ↦
      (Pbg n P).real {ω | varSupport β P ⊆ SHat n ω}) '' calP)) atTop (𝓝 1))
    {a : ℕ → ℝ} (_ha : ∀ n, 0 < a n) :
    TendstoInProbUnifOn calP Pbg (fun n P ω ↦
      condRepFunctional coordProj repOp (SHat n) P ω - condAutoDMLFunctional M P) a := by
  rw [tendstoInProbUnifOn_iff hprob]; intro ε hε η' hη'
  have h1_sub : Tendsto (fun n ↦ 1 - sInf ((fun P : Measure ((Fin d → ℝ) × ℝ) ↦
      (Pbg n P).real {ω | varSupport β P ⊆ SHat n ω}) '' calP)) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hSURE
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h1_sub η' hη'
  refine ⟨N, fun n hn P hP ↦ ?_⟩; have := hprob n P hP
  have h_sub : {ω : Ω n | ε < |(condRepFunctional coordProj repOp (SHat n) P ω -
      condAutoDMLFunctional M P) / a n|} ⊆ {ω : Ω n |
      condRepFunctional coordProj repOp (SHat n) P ω ≠ condAutoDMLFunctional M P} :=
    fun ω hω h_eq ↦ lt_irrefl (0 : ℝ) (hε.trans (by simpa [h_eq] using hω))
  have hbdd : BddAbove ((fun P' : Measure ((Fin d → ℝ) × ℝ) ↦ (Pbg n P').real {ω : Ω n |
      condRepFunctional coordProj repOp (SHat n) P' ω ≠ condAutoDMLFunctional M P'}) '' calP) :=
    ⟨1, by rintro _ ⟨P', hP', rfl⟩; have := hprob n P' hP'; exact measureReal_le_one⟩
  have hle_sup := le_csSup hbdd ⟨P, hP, rfl⟩; dsimp only at hle_sup
  have h_nn : 0 ≤ 1 - sInf ((fun P' : Measure ((Fin d → ℝ) × ℝ) ↦
      (Pbg n P').real {ω | varSupport β P' ⊆ SHat n ω}) '' calP) := by
    rcases calP.eq_empty_or_nonempty with rfl | ⟨P₀, hP₀⟩
    · simp
    · have := hprob n P₀ hP₀
      have hbdd' : BddBelow ((fun P' : Measure ((Fin d → ℝ) × ℝ) ↦
          (Pbg n P').real {ω | varSupport β P' ⊆ SHat n ω}) '' calP) :=
        ⟨0, by rintro _ ⟨_, _, rfl⟩; exact measureReal_nonneg⟩
      linarith [(csInf_le hbdd' ⟨P₀, hP₀, rfl⟩).trans measureReal_le_one]
  have hdist := hN n hn; rw [Real.dist_eq, sub_zero, abs_of_nonneg h_nn] at hdist
  exact ((measureReal_mono h_sub).trans (hle_sup.trans (cor_var_select_sup_le M hmodel β η
    hreg repOp hrep (Pbg n) (hprob n) (SHat n) (hS_meas n)))).trans_lt hdist

end VariableSelectionAndSureScreening

end Papers.arxiv_2607_03351
