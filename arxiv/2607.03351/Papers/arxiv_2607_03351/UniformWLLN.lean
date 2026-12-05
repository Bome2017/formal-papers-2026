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

public import Papers.arxiv_2607_03351.UniformNotations
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Moments.ConditionalCovariance
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Independence.CondExp

/-!
# Uniform Continuous Mapping, Conditional Convergence, and Uniform WLLN

This module formalizes Appendix A.2 and the Shah–Peters (2020)
uniform weak law of large numbers used in Appendix A.3 of *Outcome-adapted Automatic Debiased
Machine Learning* (`arXiv:2607.03351v1`), all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_03351.tendstoInProbUnifOn_mul_of_abs_le`,
  `Papers.arxiv_2607_03351.tendstoInProbUnif_mul_of_abs_le`,
  `Papers.arxiv_2607_03351.tendstoInProbUnifDep_mul_of_abs_le`,
  `Papers.arxiv_2607_03351.tendstoInProbUnifOn_comp_sub_of_continuousAt`,
  `Papers.arxiv_2607_03351.tendstoInProbUnif_comp_sub_of_continuousAt`,
  `Papers.arxiv_2607_03351.tendstoInProbUnifDep_comp_sub_of_continuousAt`: uniform continuous
  mapping lemmas.
- `Papers.arxiv_2607_03351.tendstoInProbUnifOn_of_condExp_abs`,
  `Papers.arxiv_2607_03351.tendstoInProbUnifOn_of_condExp_sq`,
  `Papers.arxiv_2607_03351.tendstoInProbUnif_of_condExp_abs`,
  `Papers.arxiv_2607_03351.tendstoInProbUnif_of_condExp_sq`,
  `Papers.arxiv_2607_03351.tendstoInProbUnifDep_of_condExp_abs`,
  `Papers.arxiv_2607_03351.tendstoInProbUnifDep_of_condExp_sq`: conditional convergence in
  probability in $L^1$ and $L^2$.
- `Papers.arxiv_2607_03351.condExp_comp_prodMk_ae_eq_integral_of_indepFun`: conditional
  expectation of a function of two independent random variables.
- `Papers.arxiv_2607_03351.tendstoInProbUnifOn_finset_avg_of_sq_bound`,
  `Papers.arxiv_2607_03351.tendstoInProbUnifDep_finset_avg_of_sq_bound`,
  `Papers.arxiv_2607_03351.tendstoInProbUnifIdx_finset_avg_of_sq_bound`,
  `Papers.arxiv_2607_03351.tendstoInProbUnifOn_finset_avg_of_rpow_bound`,
  `Papers.arxiv_2607_03351.tendstoInProbUnifDep_finset_avg_of_rpow_bound`,
  `Papers.arxiv_2607_03351.tendstoInProbUnifIdx_finset_avg_of_rpow_bound`: uniform WLLN in
  $L^2$ and $L^{1+\delta}$ ($\delta > 0$).

## Source correspondence

- `\label{lemma: unif-cont-mapping}`: `tendstoInProbUnif_mul_of_abs_le`,
  `tendstoInProbUnif_comp_sub_of_continuousAt`.
- `\label{lemma-conditional-convergence-in-prob}`: `tendstoInProbUnif_of_condExp_abs`,
  `tendstoInProbUnif_of_condExp_sq`, `tendstoInProbUnifDep_of_condExp_abs`,
  `tendstoInProbUnifDep_of_condExp_sq`.
- `\label{lemma:cond_exp_independent}`: `condExp_comp_prodMk_ae_eq_integral_of_indepFun`.
- Uniform WLLN (used in Appendix A.3): `tendstoInProbUnifOn_finset_avg_of_sq_bound`,
  `tendstoInProbUnifOn_finset_avg_of_rpow_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped MeasureTheory ProbabilityTheory ENNReal NNReal Topology

namespace Papers.arxiv_2607_03351

/-! ### 3. Uniform Continuous Mapping -/

section UniformContMapping

/-- Uniform continuous mapping, bounded multiplier form (`TendstoInProbUnifOn`): if `X = o_P(1)`
and `|A n θ ω| ≤ c` uniformly for some `c > 0`, then `A * X = o_P(1)`. -/
theorem tendstoInProbUnifOn_mul_of_abs_le {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ι : Type*} {S : Set ι} {P : (n : ℕ) → ι → Measure (Ω n)}
    (hprob : ∀ n, ∀ θ ∈ S, IsProbabilityMeasure (P n θ))
    {X : (n : ℕ) → ι → Ω n → ℝ} {A : (n : ℕ) → ι → Ω n → ℝ} {c : ℝ} (hc : 0 < c)
    (hX : TendstoInProbUnifOn S P X (fun _ ↦ 1))
    (hA : ∀ n, ∀ θ ∈ S, ∀ ω, |A n θ ω| ≤ c) :
    TendstoInProbUnifOn S P (fun n θ ω ↦ A n θ ω * X n θ ω) (fun _ ↦ 1) :=
  hX.mono hprob hc fun n θ hθ ω ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hA n θ hθ ω) (abs_nonneg _)

/-- Uniform continuous mapping, bounded multiplier form on a fixed space: if `X_n = o_P(1)` and
`|A_{n,P}(ω)| ≤ c` uniformly for `c > 0`, then `A_{n,P} X_n = o_P(1)`. -/
theorem tendstoInProbUnif_mul_of_abs_le {Ω : Type*} [MeasurableSpace Ω]
    {calP : Set (Measure Ω)} (hprob : ∀ P ∈ calP, IsProbabilityMeasure P)
    {X : ℕ → Ω → ℝ} {A : ℕ → Measure Ω → Ω → ℝ} {c : ℝ} (hc : 0 < c)
    (hX : TendstoInProbUnif calP X (fun _ ↦ 1))
    (hA : ∀ n, ∀ P ∈ calP, ∀ ω, |A n P ω| ≤ c) :
    TendstoInProbUnifDep calP (fun P n ω ↦ A n P ω * X n ω) (fun _ ↦ 1) :=
  tendstoInProbUnifOn_mul_of_abs_le (fun _ P hP ↦ hprob P hP) hc hX
    (fun n P hP ω ↦ hA n P hP ω)

/-- Uniform continuous mapping, parameter-dependent bounded multiplier form: if `X_{n,P} = o_P(1)`
and `|A_{n,P}(ω)| ≤ c` uniformly for `c > 0`, then `A_{n,P} X_{n,P} = o_P(1)`. -/
theorem tendstoInProbUnifDep_mul_of_abs_le {Ω : Type*} [MeasurableSpace Ω]
    {calP : Set (Measure Ω)} (hprob : ∀ P ∈ calP, IsProbabilityMeasure P)
    {X : Measure Ω → ℕ → Ω → ℝ} {A : ℕ → Measure Ω → Ω → ℝ} {c : ℝ} (hc : 0 < c)
    (hX : TendstoInProbUnifDep calP X (fun _ ↦ 1))
    (hA : ∀ n, ∀ P ∈ calP, ∀ ω, |A n P ω| ≤ c) :
    TendstoInProbUnifDep calP (fun P n ω ↦ A n P ω * X P n ω) (fun _ ↦ 1) :=
  tendstoInProbUnifOn_mul_of_abs_le (fun _ P hP ↦ hprob P hP) hc hX
    (fun n P hP ω ↦ hA n P hP ω)

/-- Uniform continuous mapping, continuous-at-limit form (`TendstoInProbUnifOn`): if
`X - a = o_P(1)` and `h : ℝ → ℝ` is continuous at `a`, then `h(X) - h(a) = o_P(1)`. -/
theorem tendstoInProbUnifOn_comp_sub_of_continuousAt {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {ι : Type*} {S : Set ι} {P : (n : ℕ) → ι → Measure (Ω n)}
    (hprob : ∀ n, ∀ θ ∈ S, IsProbabilityMeasure (P n θ))
    {X : (n : ℕ) → ι → Ω n → ℝ} {a : ℝ} {h : ℝ → ℝ} (hh : ContinuousAt h a)
    (hX : TendstoInProbUnifOn S P (fun n θ ω ↦ X n θ ω - a) (fun _ ↦ 1)) :
    TendstoInProbUnifOn S P (fun n θ ω ↦ h (X n θ ω) - h a) (fun _ ↦ 1) := by
  rw [tendstoInProbUnifOn_one_iff hprob] at hX ⊢
  intro ε hε η hη
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hh ε hε
  obtain ⟨N, hN⟩ := hX (δ / 2) (half_pos hδ_pos) η hη
  refine ⟨N, fun n hn θ hθ ↦ ?_⟩
  have := hprob n θ hθ
  have hsub : {ω | ε < |h (X n θ ω) - h a|} ⊆ {ω | δ / 2 < |X n θ ω - a|} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    by_contra! hle
    have hlt_dist : dist (X n θ ω) a < δ := by
      rw [Real.dist_eq]; exact hle.trans_lt (half_lt_self hδ_pos)
    have h_img : dist (h (X n θ ω)) (h a) < ε := hδ hlt_dist
    rw [Real.dist_eq] at h_img
    linarith
  exact (measureReal_mono hsub).trans_lt (hN n hn θ hθ)

/-- Uniform continuous mapping, fixed-space form: if `X_n - a = o_P(1)` and `h : ℝ → ℝ` is
continuous at `a`, then `h(X_n) - h(a) = o_P(1)`. -/
theorem tendstoInProbUnif_comp_sub_of_continuousAt {Ω : Type*} [MeasurableSpace Ω]
    {calP : Set (Measure Ω)} (hprob : ∀ P ∈ calP, IsProbabilityMeasure P)
    {X : ℕ → Ω → ℝ} {a : ℝ} {h : ℝ → ℝ} (hh : ContinuousAt h a)
    (hX : TendstoInProbUnif calP (fun n ω ↦ X n ω - a) (fun _ ↦ 1)) :
    TendstoInProbUnif calP (fun n ω ↦ h (X n ω) - h a) (fun _ ↦ 1) :=
  tendstoInProbUnifOn_comp_sub_of_continuousAt (fun _ P hP ↦ hprob P hP) hh hX

/-- Uniform continuous mapping, parameter-dependent fixed-space form: if `X_{n,P} - a = o_P(1)`
and `h : ℝ → ℝ` is continuous at `a`, then `h(X_{n,P}) - h(a) = o_P(1)`. -/
theorem tendstoInProbUnifDep_comp_sub_of_continuousAt {Ω : Type*} [MeasurableSpace Ω]
    {calP : Set (Measure Ω)} (hprob : ∀ P ∈ calP, IsProbabilityMeasure P)
    {X : Measure Ω → ℕ → Ω → ℝ} {a : ℝ} {h : ℝ → ℝ} (hh : ContinuousAt h a)
    (hX : TendstoInProbUnifDep calP (fun P n ω ↦ X P n ω - a) (fun _ ↦ 1)) :
    TendstoInProbUnifDep calP (fun P n ω ↦ h (X P n ω) - h a) (fun _ ↦ 1) :=
  tendstoInProbUnifOn_comp_sub_of_continuousAt (fun _ P hP ↦ hprob P hP) hh hX

end UniformContMapping

/-! ### 4. Conditional Convergence in Probability -/

section ConditionalConvergenceInProb

/-- Conditional convergence in probability (`L¹` form on `TendstoInProbUnifOn`): if
`E_P[|X_n| | 𝒜_n] = o_P(1)`, then `X_n = o_P(1)`. -/
theorem tendstoInProbUnifOn_of_condExp_abs {Ω : ℕ → Type*} [mΩ : ∀ n, MeasurableSpace (Ω n)]
    {ι : Type*} {S : Set ι} {P : (n : ℕ) → ι → Measure (Ω n)}
    (hprob : ∀ n, ∀ θ ∈ S, IsProbabilityMeasure (P n θ))
    {𝒜 : (n : ℕ) → ι → MeasurableSpace (Ω n)} (hm : ∀ n, ∀ θ ∈ S, 𝒜 n θ ≤ mΩ n)
    {X : (n : ℕ) → ι → Ω n → ℝ} (hint : ∀ n, ∀ θ ∈ S, Integrable (X n θ) (P n θ))
    (hcond : TendstoInProbUnifOn S P (fun n θ ↦ (P n θ)[fun ω ↦ |X n θ ω| | 𝒜 n θ])
      (fun _ ↦ 1)) :
    TendstoInProbUnifOn S P X (fun _ ↦ 1) := by
  rw [tendstoInProbUnifOn_one_iff hprob] at hcond ⊢
  intro ε hε η hη
  let δ : ℝ := ε * η / 2
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := hcond δ hδ_pos (η / 2) (half_pos hη)
  refine ⟨N, fun n hn θ hθ ↦ ?_⟩
  have := hprob n θ hθ
  let μ : Measure (Ω n) := P n θ
  let f : Ω n → ℝ := fun ω ↦ |X n θ ω|
  let ce : Ω n → ℝ := μ[f | 𝒜 n θ]
  let E : Set (Ω n) := {ω | ε < |X n θ ω|}
  let B : Set (Ω n) := {ω | δ < |ce ω|}
  let B' : Set (Ω n) := {ω | ce ω ≤ δ}
  have hf_int : Integrable f μ := (hint n θ hθ).abs
  have hce_meas : Measurable[𝒜 n θ] ce := stronglyMeasurable_condExp.measurable
  have hB'_meas : MeasurableSet[𝒜 n θ] B' := hce_meas measurableSet_Iic
  have hE_null : NullMeasurableSet E μ :=
    nullMeasurableSet_lt aemeasurable_const hf_int.aestronglyMeasurable.aemeasurable
  have hEB'_null : NullMeasurableSet (E ∩ B') μ :=
    hE_null.inter (hm n θ hθ _ hB'_meas).nullMeasurableSet
  have hsub_union : E ⊆ (E ∩ B') ∪ B := by
    intro ω hω
    by_cases hωB' : ω ∈ B'
    · exact Or.inl ⟨hω, hωB'⟩
    · refine Or.inr ?_
      have hgt : δ < ce ω := lt_of_not_ge hωB'
      exact hgt.trans_le (le_abs_self _)
  have hEB'_le : ε * μ.real (E ∩ B') ≤ δ := by
    calc ε * μ.real (E ∩ B')
        = ∫ _ in E ∩ B', ε ∂μ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in E ∩ B', f ω ∂μ :=
          setIntegral_mono_on₀ integrableOn_const hf_int.integrableOn hEB'_null fun ω hω ↦
            (hω.1 : ε < f ω).le
      _ ≤ ∫ ω in B', f ω ∂μ :=
          setIntegral_mono_set hf_int.integrableOn (ae_of_all _ fun ω ↦ abs_nonneg _)
            (Eventually.of_forall Set.inter_subset_right)
      _ = ∫ ω in B', ce ω ∂μ :=
          (setIntegral_condExp (hm n θ hθ) hf_int hB'_meas).symm
      _ ≤ ∫ _ in B', δ ∂μ :=
          setIntegral_mono_on (integrable_condExp.integrableOn) integrableOn_const
            (hm n θ hθ _ hB'_meas) fun ω hω ↦ hω
      _ = δ * μ.real B' := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ δ := mul_le_of_le_one_right hδ_pos.le measureReal_le_one
  have hEB'_div : μ.real (E ∩ B') ≤ η / 2 := by
    calc μ.real (E ∩ B') ≤ δ / ε := (le_div_iff₀' hε).mpr hEB'_le
      _ = η / 2 := by dsimp [δ]; field_simp [hε.ne']
  have hB_lt : μ.real B < η / 2 := hN n hn θ hθ
  have h_tot : μ.real E ≤ μ.real (E ∩ B') + μ.real B :=
    (measureReal_mono hsub_union).trans (measureReal_union_le _ _)
  linarith

/-- Conditional convergence in probability (`L²` form on `TendstoInProbUnifOn`): if
`E_P[X_n² | 𝒜_n] = o_P(1)`, then `X_n = o_P(1)`. -/
theorem tendstoInProbUnifOn_of_condExp_sq {Ω : ℕ → Type*} [mΩ : ∀ n, MeasurableSpace (Ω n)]
    {ι : Type*} {S : Set ι} {P : (n : ℕ) → ι → Measure (Ω n)}
    (hprob : ∀ n, ∀ θ ∈ S, IsProbabilityMeasure (P n θ))
    {𝒜 : (n : ℕ) → ι → MeasurableSpace (Ω n)} (hm : ∀ n, ∀ θ ∈ S, 𝒜 n θ ≤ mΩ n)
    {X : (n : ℕ) → ι → Ω n → ℝ} (hLp : ∀ n, ∀ θ ∈ S, MemLp (X n θ) 2 (P n θ))
    (hcond : TendstoInProbUnifOn S P (fun n θ ↦ (P n θ)[fun ω ↦ X n θ ω ^ 2 | 𝒜 n θ])
      (fun _ ↦ 1)) :
    TendstoInProbUnifOn S P X (fun _ ↦ 1) := by
  have hint : ∀ n, ∀ θ ∈ S, Integrable (X n θ) (P n θ) := fun n θ hθ ↦ by
    have := hprob n θ hθ
    exact (hLp n θ hθ).integrable one_le_two
  refine tendstoInProbUnifOn_of_condExp_abs hprob hm hint ?_
  have hsqrt : TendstoInProbUnifOn S P
      (fun n θ ω ↦ √((P n θ)[fun ω' ↦ X n θ ω' ^ 2 | 𝒜 n θ] ω)) (fun _ ↦ 1) := by
    have hcont : ContinuousAt Real.sqrt 0 := Real.continuous_sqrt.continuousAt
    simpa only [sub_zero, Real.sqrt_zero] using
      tendstoInProbUnifOn_comp_sub_of_continuousAt hprob (a := 0) hcont
        (by simpa only [sub_zero] using hcond)
  refine hsqrt.mono_ae hprob one_pos fun n θ hθ ↦ ?_
  have := hprob n θ hθ
  have hXabs : MemLp (fun ω ↦ |X n θ ω|) 2 (P n θ) := (hLp n θ hθ).abs
  have hvar_nn : 0 ≤ᵐ[P n θ] Var[fun ω ↦ |X n θ ω|; P n θ | 𝒜 n θ] :=
    condVar_nonneg (𝒜 n θ) _ (P n θ)
  have hcov := condCov_ae_eq_condExp_mul_sub_mul_condExp (hm n θ hθ) hXabs hXabs
  have hce_nn : 0 ≤ᵐ[P n θ] (P n θ)[fun ω ↦ |X n θ ω| | 𝒜 n θ] :=
    condExp_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
  have hmul_sq : ((fun ω ↦ |X n θ ω|) * fun ω ↦ |X n θ ω|) = fun ω ↦ X n θ ω ^ 2 := by
    ext ω; dsimp only [Pi.mul_apply]; rw [← sq, sq_abs]
  filter_upwards [hvar_nn, hcov, hce_nn] with ω hv hc hnn
  simp only [Pi.zero_apply, Pi.sub_apply, Pi.mul_apply] at hv hc hnn
  rw [← condCov_self (𝒜 n θ) _ (P n θ), hc, hmul_sq] at hv
  have hsq_le : (P n θ)[fun ω' ↦ |X n θ ω'| | 𝒜 n θ] ω ^ 2 ≤
      (P n θ)[fun ω' ↦ X n θ ω' ^ 2 | 𝒜 n θ] ω := by nlinarith
  have hle_sqrt := Real.le_sqrt_of_sq_le hsq_le
  simpa only [one_mul, abs_of_nonneg hnn, abs_of_nonneg (Real.sqrt_nonneg _)] using hle_sqrt

/-- Conditional convergence in probability (`L¹` form on `TendstoInProbUnif`). -/
theorem tendstoInProbUnif_of_condExp_abs {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {calP : Set (Measure Ω)} (hprob : ∀ P ∈ calP, IsProbabilityMeasure P)
    {𝒜 : ℕ → MeasurableSpace Ω} (hm : ∀ n, 𝒜 n ≤ mΩ)
    {X : ℕ → Ω → ℝ} (hint : ∀ n, ∀ P ∈ calP, Integrable (X n) P)
    (hcond : TendstoInProbUnifDep calP (fun P n ↦ P[fun ω ↦ |X n ω| | 𝒜 n]) (fun _ ↦ 1)) :
    TendstoInProbUnif calP X (fun _ ↦ 1) :=
  tendstoInProbUnifOn_of_condExp_abs (fun _ P hP ↦ hprob P hP) (fun n _ _ ↦ hm n) hint hcond

/-- Conditional convergence in probability (`L²` form on `TendstoInProbUnif`). -/
theorem tendstoInProbUnif_of_condExp_sq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {calP : Set (Measure Ω)} (hprob : ∀ P ∈ calP, IsProbabilityMeasure P)
    {𝒜 : ℕ → MeasurableSpace Ω} (hm : ∀ n, 𝒜 n ≤ mΩ)
    {X : ℕ → Ω → ℝ} (hLp : ∀ n, ∀ P ∈ calP, MemLp (X n) 2 P)
    (hcond : TendstoInProbUnifDep calP (fun P n ↦ P[fun ω ↦ X n ω ^ 2 | 𝒜 n]) (fun _ ↦ 1)) :
    TendstoInProbUnif calP X (fun _ ↦ 1) :=
  tendstoInProbUnifOn_of_condExp_sq (fun _ P hP ↦ hprob P hP) (fun n _ _ ↦ hm n) hLp hcond

/-- Parameter-dependent conditional convergence in probability (`L¹` form). -/
theorem tendstoInProbUnifDep_of_condExp_abs {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {calP : Set (Measure Ω)} (hprob : ∀ P ∈ calP, IsProbabilityMeasure P)
    {𝒜 : ℕ → MeasurableSpace Ω} (hm : ∀ n, 𝒜 n ≤ mΩ)
    {X : Measure Ω → ℕ → Ω → ℝ} (hint : ∀ n, ∀ P ∈ calP, Integrable (X P n) P)
    (hcond : TendstoInProbUnifDep calP (fun P n ↦ P[fun ω ↦ |X P n ω| | 𝒜 n]) (fun _ ↦ 1)) :
    TendstoInProbUnifDep calP X (fun _ ↦ 1) :=
  tendstoInProbUnifOn_of_condExp_abs (fun _ P hP ↦ hprob P hP) (fun n _ _ ↦ hm n) hint hcond

/-- Parameter-dependent conditional convergence in probability (`L²` form). -/
theorem tendstoInProbUnifDep_of_condExp_sq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {calP : Set (Measure Ω)} (hprob : ∀ P ∈ calP, IsProbabilityMeasure P)
    {𝒜 : ℕ → MeasurableSpace Ω} (hm : ∀ n, 𝒜 n ≤ mΩ)
    {X : Measure Ω → ℕ → Ω → ℝ} (hLp : ∀ n, ∀ P ∈ calP, MemLp (X P n) 2 P)
    (hcond : TendstoInProbUnifDep calP (fun P n ↦ P[fun ω ↦ X P n ω ^ 2 | 𝒜 n]) (fun _ ↦ 1)) :
    TendstoInProbUnifDep calP X (fun _ ↦ 1) :=
  tendstoInProbUnifOn_of_condExp_sq (fun _ P hP ↦ hprob P hP) (fun n _ _ ↦ hm n) hLp hcond

end ConditionalConvergenceInProb

/-! ### 5. Conditional Expectation of Independent Variables -/

section CondExpIndependent

/-- Conditional expectation of a function of two independent random variables: if `X : Ω → 𝒳` and
`Y : Ω → 𝒴` are independent under `P` and `φ (X, Y)` is `P`-integrable, then
`P[φ(X, Y) | Y] =ᵐ[P] fun ω ↦ ∫ ω', φ (X ω', Y ω) ∂P`. -/
theorem condExp_comp_prodMk_ae_eq_integral_of_indepFun
    {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [m𝒴 : MeasurableSpace 𝒴]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} {Y : Ω → 𝒴}
    (hX : Measurable X) (hY : Measurable Y) (hindep : IndepFun X Y P)
    {φ : 𝒳 × 𝒴 → ℝ} (hφ : Measurable φ)
    (hint : Integrable (fun ω ↦ φ (X ω, Y ω)) P) :
    P[fun ω ↦ φ (X ω, Y ω) | m𝒴.comap Y] =ᵐ[P]
      fun ω ↦ ∫ ω', φ (X ω', Y ω) ∂P := by
  let f : 𝒴 × 𝒳 → ℝ := fun p ↦ φ (p.2, p.1)
  have hf : StronglyMeasurable f := (hφ.comp measurable_swap).stronglyMeasurable
  have hind : Indep (‹MeasurableSpace 𝒳›.comap X) (m𝒴.comap Y) P :=
    (IndepFun_iff_Indep X Y P).mp hindep
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (μ := P) (m := m𝒴.comap Y) hY.comap_le (comap_measurable Y) hX hind hf hint
  refine hce.trans (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [f]
  have hφ_meas : Measurable (fun x : 𝒳 ↦ φ (x, Y ω)) :=
    hφ.comp (measurable_id.prodMk measurable_const)
  exact integral_map hX.aemeasurable hφ_meas.aestronglyMeasurable

end CondExpIndependent

/-! ### 6. Uniform Weak Law of Large Numbers (Shah–Peters 2020) -/

section UniformWLLN

/-- Uniform weak law of large numbers ($L^2$ Chebyshev form): sample averages of pairwise
independent mean-zero random variables with uniformly bounded second moments converge to `0`
in probability uniformly over `θ ∈ S`. -/
theorem tendstoInProbUnifOn_finset_avg_of_sq_bound {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ι : Type*} {S : Set ι} {P : (n : ℕ) → ι → Measure (Ω n)}
    (hprob : ∀ n, ∀ θ ∈ S, IsProbabilityMeasure (P n θ))
    {κ : ℕ → Type*} {I₂ : (n : ℕ) → Finset (κ n)}
    (hI : Tendsto (fun n ↦ (I₂ n).card) atTop atTop)
    {W : (n : ℕ) → ι → κ n → Ω n → ℝ}
    (hLp : ∀ n, ∀ θ ∈ S, ∀ i ∈ I₂ n, MemLp (W n θ i) 2 (P n θ))
    (hind : ∀ n, ∀ θ ∈ S, Set.Pairwise ↑(I₂ n) fun i j ↦ (W n θ i) ⟂ᵢ[P n θ] (W n θ j))
    (hmean : ∀ n, ∀ θ ∈ S, ∀ i ∈ I₂ n, ∫ ω, W n θ i ω ∂(P n θ) = 0)
    {M : ℝ} (hM : ∀ n, ∀ θ ∈ S, ∀ i ∈ I₂ n, ∫ ω, W n θ i ω ^ 2 ∂(P n θ) ≤ M) :
    TendstoInProbUnifOn S P
      (fun n θ ω ↦ ((I₂ n).card : ℝ)⁻¹ * ∑ i ∈ I₂ n, W n θ i ω) (fun _ ↦ 1) := by
  rw [tendstoInProbUnifOn_one_iff hprob]
  intro ε hε η hη
  have hcard_real : Tendsto (fun n ↦ ((I₂ n).card : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hI
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hI.eventually_ge_atTop 1)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (hcard_real.eventually_gt_atTop ((max M 1) / (η * ε ^ 2)))
  refine ⟨max N₁ N₂, fun n hn θ hθ ↦ ?_⟩
  have := hprob n θ hθ
  have hcard_pos : (0 : ℝ) < (I₂ n).card := by
    have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
    exact Nat.cast_pos.mpr (by omega)
  have hcard_gt := hN₂ n (le_trans (le_max_right _ _) hn)
  let avg : Ω n → ℝ := fun ω ↦ ((I₂ n).card : ℝ)⁻¹ * ∑ i ∈ I₂ n, W n θ i ω
  have havg_lp : MemLp avg 2 (P n θ) :=
    (memLp_finsetSum (I₂ n) (fun i hi ↦ hLp n θ hθ i hi)).const_mul _
  have havg_mean : (P n θ)[avg] = 0 := by
    dsimp [avg]
    rw [integral_const_mul, integral_finsetSum (I₂ n)
      (fun i hi ↦ (hLp n θ hθ i hi).integrable one_le_two),
      Finset.sum_eq_zero (fun i hi ↦ hmean n θ hθ i hi), mul_zero]
  have hsum_var : Var[∑ i ∈ I₂ n, W n θ i; P n θ] = ∑ i ∈ I₂ n, Var[W n θ i; P n θ] :=
    IndepFun.variance_sum (fun i hi ↦ hLp n θ hθ i hi) (hind n θ hθ)
  have hvar_avg : Var[avg; P n θ] ≤ max M 1 / ((I₂ n).card : ℝ) := by
    have h1 : Var[avg; P n θ] = ((I₂ n).card : ℝ)⁻¹ ^ 2 * ∑ i ∈ I₂ n, Var[W n θ i; P n θ] := by
      rw [← hsum_var, ← variance_const_mul ((I₂ n).card : ℝ)⁻¹]
      congr 1; ext ω; simp [avg]
    have h2 : ∑ i ∈ I₂ n, Var[W n θ i; P n θ] ≤ ((I₂ n).card : ℝ) * max M 1 := by
      calc ∑ i ∈ I₂ n, Var[W n θ i; P n θ]
          ≤ ∑ i ∈ I₂ n, ∫ ω, W n θ i ω ^ 2 ∂(P n θ) := Finset.sum_le_sum fun i hi ↦
            variance_le_expectation_sq (hLp n θ hθ i hi).aestronglyMeasurable
        _ ≤ ∑ _ ∈ I₂ n, max M 1 :=
            Finset.sum_le_sum fun i hi ↦ (hM n θ hθ i hi).trans (le_max_left M 1)
        _ = ((I₂ n).card : ℝ) * max M 1 := by simp [nsmul_eq_mul]
    rw [h1]
    calc ((I₂ n).card : ℝ)⁻¹ ^ 2 * ∑ i ∈ I₂ n, Var[W n θ i; P n θ]
        ≤ ((I₂ n).card : ℝ)⁻¹ ^ 2 * (((I₂ n).card : ℝ) * max M 1) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = max M 1 / ((I₂ n).card : ℝ) := by
          rw [inv_pow, div_eq_mul_inv]; field_simp [hcard_pos.ne']
  have hcheb := meas_ge_le_variance_div_sq havg_lp hε
  have hreal_cheb : (P n θ).real {ω | ε < |avg ω|} ≤ Var[avg; P n θ] / ε ^ 2 := by
    have hsub : {ω | ε < |avg ω|} ⊆ {ω | ε ≤ |avg ω - (P n θ)[avg]|} := by
      intro ω hω; rw [mem_ofPred_eq] at hω ⊢; rw [havg_mean, sub_zero]; exact hω.le
    calc (P n θ).real {ω | ε < |avg ω|}
        ≤ (P n θ).real {ω | ε ≤ |avg ω - (P n θ)[avg]|} := measureReal_mono hsub
      _ ≤ (ENNReal.ofReal (Var[avg; P n θ] / ε ^ 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hcheb
      _ = Var[avg; P n θ] / ε ^ 2 :=
          ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
  calc (P n θ).real {ω | ε < |avg ω|} ≤ Var[avg; P n θ] / ε ^ 2 := hreal_cheb
    _ ≤ (max M 1 / ((I₂ n).card : ℝ)) / ε ^ 2 := div_le_div_of_nonneg_right hvar_avg (sq_nonneg _)
    _ = (max M 1 / (η * ε ^ 2)) / ((I₂ n).card : ℝ) * η := by
        field_simp [hη.ne', hε.ne', hcard_pos.ne']
    _ < 1 * η := mul_lt_mul_of_pos_right ((div_lt_one hcard_pos).mpr hcard_gt) hη
    _ = η := one_mul η

/-- Parameter-dependent uniform weak law of large numbers ($L^2$ Chebyshev form). -/
theorem tendstoInProbUnifDep_finset_avg_of_sq_bound {Ω : Type*} [MeasurableSpace Ω]
    {calP : Set (Measure Ω)} (hprob : ∀ P ∈ calP, IsProbabilityMeasure P)
    {κ : ℕ → Type*} {I₂ : (n : ℕ) → Finset (κ n)}
    (hI : Tendsto (fun n ↦ (I₂ n).card) atTop atTop)
    {W : (n : ℕ) → Measure Ω → κ n → Ω → ℝ}
    (hLp : ∀ n, ∀ P ∈ calP, ∀ i ∈ I₂ n, MemLp (W n P i) 2 P)
    (hind : ∀ n, ∀ P ∈ calP, Set.Pairwise ↑(I₂ n) fun i j ↦ (W n P i) ⟂ᵢ[P] (W n P j))
    (hmean : ∀ n, ∀ P ∈ calP, ∀ i ∈ I₂ n, ∫ ω, W n P i ω ∂P = 0)
    {M : ℝ} (hM : ∀ n, ∀ P ∈ calP, ∀ i ∈ I₂ n, ∫ ω, W n P i ω ^ 2 ∂P ≤ M) :
    TendstoInProbUnifDep calP
      (fun P n ω ↦ ((I₂ n).card : ℝ)⁻¹ * ∑ i ∈ I₂ n, W n P i ω) (fun _ ↦ 1) :=
  tendstoInProbUnifOn_finset_avg_of_sq_bound (S := calP) (P := fun _ P ↦ P)
    (fun _ P hP ↦ hprob P hP) hI hLp hind hmean hM

/-- Joint fixed-space uniform weak law of large numbers ($L^2$ Chebyshev form). -/
theorem tendstoInProbUnifIdx_finset_avg_of_sq_bound {Ω H : Type*} [MeasurableSpace Ω]
    {calP : Set (Measure Ω)} (hprob : ∀ P ∈ calP, IsProbabilityMeasure P) {calH : Set H}
    {κ : ℕ → Type*} {I₂ : (n : ℕ) → Finset (κ n)}
    (hI : Tendsto (fun n ↦ (I₂ n).card) atTop atTop)
    {W : (n : ℕ) → Measure Ω → H → κ n → Ω → ℝ}
    (hLp : ∀ n, ∀ P ∈ calP, ∀ h ∈ calH, ∀ i ∈ I₂ n, MemLp (W n P h i) 2 P)
    (hind : ∀ n, ∀ P ∈ calP, ∀ h ∈ calH,
      Set.Pairwise ↑(I₂ n) fun i j ↦ (W n P h i) ⟂ᵢ[P] (W n P h j))
    (hmean : ∀ n, ∀ P ∈ calP, ∀ h ∈ calH, ∀ i ∈ I₂ n, ∫ ω, W n P h i ω ∂P = 0)
    {M : ℝ} (hM : ∀ n, ∀ P ∈ calP, ∀ h ∈ calH, ∀ i ∈ I₂ n, ∫ ω, W n P h i ω ^ 2 ∂P ≤ M) :
    TendstoInProbUnifIdx calP calH
      (fun P h n ω ↦ ((I₂ n).card : ℝ)⁻¹ * ∑ i ∈ I₂ n, W n P h i ω) (fun _ ↦ 1) :=
  tendstoInProbUnifOn_finset_avg_of_sq_bound (S := calP ×ˢ calH) (fun _ ph hph ↦ hprob ph.1 hph.1)
    hI (fun n ph hph i hi ↦ hLp n ph.1 hph.1 ph.2 hph.2 i hi)
    (fun n ph hph ↦ hind n ph.1 hph.1 ph.2 hph.2)
    (fun n ph hph i hi ↦ hmean n ph.1 hph.1 ph.2 hph.2 i hi)
    (fun n ph hph i hi ↦ hM n ph.1 hph.1 ph.2 hph.2 i hi)

private lemma abs_le_one_add_rpow_one_add {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    |x| ≤ 1 + |x| ^ (1 + δ) := by
  rcases le_or_gt |x| 1 with hle | hgt
  · linarith [Real.rpow_nonneg (abs_nonneg x) (1 + δ)]
  · have hr := Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith : (1 : ℝ) ≤ 1 + δ)
    rw [Real.rpow_one] at hr; linarith

/-- Uniform weak law of large numbers ($L^{1+\delta}$ truncation form, for any $\delta > 0$):
sample averages of pairwise independent mean-zero random variables with uniformly bounded
$(1+\delta)$-th absolute moments converge to `0` in probability uniformly over `θ ∈ S`. -/
theorem tendstoInProbUnifOn_finset_avg_of_rpow_bound {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ι : Type*} {S : Set ι} {P : (n : ℕ) → ι → Measure (Ω n)}
    (hprob : ∀ n, ∀ θ ∈ S, IsProbabilityMeasure (P n θ))
    {κ : ℕ → Type*} {I₂ : (n : ℕ) → Finset (κ n)}
    (hI : Tendsto (fun n ↦ (I₂ n).card) atTop atTop)
    {W : (n : ℕ) → ι → κ n → Ω n → ℝ}
    (hW : ∀ n, ∀ θ ∈ S, ∀ i ∈ I₂ n, AEStronglyMeasurable (W n θ i) (P n θ))
    (hind : ∀ n, ∀ θ ∈ S, Set.Pairwise ↑(I₂ n) fun i j ↦ (W n θ i) ⟂ᵢ[P n θ] (W n θ j))
    (hmean : ∀ n, ∀ θ ∈ S, ∀ i ∈ I₂ n, ∫ ω, W n θ i ω ∂(P n θ) = 0)
    {δ M : ℝ} (hδ : 0 < δ)
    (hint : ∀ n, ∀ θ ∈ S, ∀ i ∈ I₂ n, Integrable (fun ω ↦ |W n θ i ω| ^ (1 + δ)) (P n θ))
    (hM : ∀ n, ∀ θ ∈ S, ∀ i ∈ I₂ n, ∫ ω, |W n θ i ω| ^ (1 + δ) ∂(P n θ) ≤ M) :
    TendstoInProbUnifOn S P
      (fun n θ ω ↦ ((I₂ n).card : ℝ)⁻¹ * ∑ i ∈ I₂ n, W n θ i ω) (fun _ ↦ 1) := by
  rw [tendstoInProbUnifOn_one_iff hprob]
  intro ε hε η hη
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hrpow_top : Tendsto (fun R : ℝ ↦ R ^ δ) atTop atTop := tendsto_rpow_atTop hδ
  obtain ⟨R, hR_ge1, hR_lt⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hrpow_top.eventually_gt_atTop (8 * M' / (ε * min 1 η)))).exists
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  have hR_pow_pos : 0 < R ^ δ := Real.rpow_pos_of_pos hR_pos δ
  have hmin_pos : 0 < min 1 η := lt_min zero_lt_one hη
  have hMR_lt_eps : M' / R ^ δ < ε / 4 := by
    have h1 : 4 * M' / ε < R ^ δ := (div_le_div₀ (by positivity) (by nlinarith) (by positivity)
      (mul_le_of_le_one_right hε.le (min_le_left 1 η))).trans_lt hR_lt
    rw [div_lt_iff₀ hR_pow_pos]; rw [div_lt_iff₀ hε] at h1; linarith
  have hMR_lt_tail : (4 / ε) * (M' / R ^ δ) < η / 2 := by
    have h2 : 8 * M' / (ε * η) < R ^ δ := (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (mul_le_mul_of_nonneg_left (min_le_right 1 η) hε.le)).trans_lt hR_lt
    rw [div_lt_iff₀ (by positivity : 0 < ε * η)] at h2
    calc (4 / ε) * (M' / R ^ δ) = (4 * M') / (ε * R ^ δ) := by ring
      _ < η / 2 := by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  have hcard_real : Tendsto (fun n ↦ ((I₂ n).card : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hI
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hI.eventually_ge_atTop 1)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (hcard_real.eventually_gt_atTop (32 * R ^ 2 / (η * ε ^ 2)))
  refine ⟨max N₁ N₂, fun n hn θ hθ ↦ ?_⟩
  have := hprob n θ hθ
  have hcard_pos : (0 : ℝ) < (I₂ n).card := by
    have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
    exact Nat.cast_pos.mpr (by omega)
  have hcard_gt := hN₂ n (le_trans (le_max_right _ _) hn)
  let m : ℝ := (I₂ n).card
  let trunc : ℝ → ℝ := fun x ↦ if |x| ≤ R then x else 0
  have htrunc_meas : Measurable trunc :=
    measurable_id.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const
  let U : κ n → Ω n → ℝ := fun i ω ↦ trunc (W n θ i ω)
  let V : κ n → Ω n → ℝ := fun i ω ↦ W n θ i ω - U i ω
  have hW_int : ∀ i ∈ I₂ n, Integrable (W n θ i) (P n θ) := fun i hi ↦
    ((integrable_const (1 : ℝ)).add (hint n θ hθ i hi)).mono' (hW n θ hθ i hi)
      (ae_of_all _ fun ω ↦ by
        simp only [Pi.add_apply, Real.norm_eq_abs]
        exact abs_le_one_add_rpow_one_add hδ (W n θ i ω))
  have hU_bdd : ∀ i ω, |U i ω| ≤ R := fun i ω ↦ by
    dsimp [U, trunc]; split_ifs with hle
    · exact hle
    · simp [hR_pos.le]
  have hU_lp : ∀ i ∈ I₂ n, MemLp (U i) 2 (P n θ) := fun i hi ↦
    memLp_of_bounded (ae_of_all _ fun ω ↦ abs_le.mp (hU_bdd i ω))
      (htrunc_meas.comp_aemeasurable (hW n θ hθ i hi).aemeasurable).aestronglyMeasurable 2
  have hU_ind : Set.Pairwise ↑(I₂ n) fun i j ↦ (U i) ⟂ᵢ[P n θ] (U j) := fun i hi j hj hij ↦
    (hind n θ hθ hi hj hij).comp htrunc_meas htrunc_meas
  have hV_le : ∀ i ω, |V i ω| ≤ |W n θ i ω| ^ (1 + δ) / R ^ δ := fun i ω ↦ by
    dsimp [V, U, trunc]; split_ifs with hle
    · simp only [sub_self, abs_zero]
      exact div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hR_pow_pos.le
    · simp only [sub_zero]
      have hgt : R < |W n θ i ω| := not_le.mp hle
      have hr1 : 1 ≤ |W n θ i ω| ^ δ / R ^ δ := by
        rw [← Real.div_rpow (abs_nonneg _) hR_pos.le]
        exact Real.one_le_rpow ((one_le_div hR_pos).mpr hgt.le) hδ.le
      calc |W n θ i ω| = |W n θ i ω| * 1 := (mul_one _).symm
        _ ≤ |W n θ i ω| * (|W n θ i ω| ^ δ / R ^ δ) :=
            mul_le_mul_of_nonneg_left hr1 (abs_nonneg _)
        _ = |W n θ i ω| ^ (1 + δ) / R ^ δ := by
            rw [mul_div_assoc', Real.rpow_add (hR_pos.trans hgt), Real.rpow_one]
  have hV_int : ∀ i ∈ I₂ n, Integrable (V i) (P n θ) := fun i hi ↦
    (hW_int i hi).sub ((hU_lp i hi).integrable one_le_two)
  have hV_abs_int : ∀ i ∈ I₂ n, ∫ ω, |V i ω| ∂(P n θ) ≤ M' / R ^ δ := fun i hi ↦ by
    calc ∫ ω, |V i ω| ∂(P n θ)
        ≤ ∫ ω, |W n θ i ω| ^ (1 + δ) / R ^ δ ∂(P n θ) :=
          integral_mono (hV_int i hi).abs ((hint n θ hθ i hi).div_const _) (hV_le i)
      _ = (∫ ω, |W n θ i ω| ^ (1 + δ) ∂(P n θ)) / R ^ δ := integral_div _ _
      _ ≤ M' / R ^ δ :=
          div_le_div_of_nonneg_right ((hM n θ hθ i hi).trans (le_max_left M 1)) hR_pow_pos.le
  have hU_mean_eq : ∀ i ∈ I₂ n, ∫ ω, U i ω ∂(P n θ) = -∫ ω, V i ω ∂(P n θ) := fun i hi ↦ by
    have hsub := integral_sub (hW_int i hi) ((hU_lp i hi).integrable one_le_two)
    change ∫ ω, V i ω ∂(P n θ) = ∫ ω, W n θ i ω ∂(P n θ) - ∫ ω, U i ω ∂(P n θ) at hsub
    rw [hmean n θ hθ i hi, zero_sub] at hsub; linarith
  have h_avgU_mean_le : |m⁻¹ * ∑ i ∈ I₂ n, ∫ ω, U i ω ∂(P n θ)| < ε / 4 := by
    have hsum : ∑ i ∈ I₂ n, |∫ ω, V i ω ∂(P n θ)| ≤ m * (M' / R ^ δ) := by
      calc ∑ i ∈ I₂ n, |∫ ω, V i ω ∂(P n θ)|
          ≤ ∑ i ∈ I₂ n, ∫ ω, |V i ω| ∂(P n θ) := Finset.sum_le_sum fun i _ ↦ by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (V i)
        _ ≤ ∑ _ ∈ I₂ n, M' / R ^ δ := Finset.sum_le_sum hV_abs_int
        _ = m * (M' / R ^ δ) := by simp [m, nsmul_eq_mul]
    calc |m⁻¹ * ∑ i ∈ I₂ n, ∫ ω, U i ω ∂(P n θ)|
        = m⁻¹ * |∑ i ∈ I₂ n, (-∫ ω, V i ω ∂(P n θ))| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
          congr 2; exact Finset.sum_congr rfl hU_mean_eq
      _ ≤ m⁻¹ * ∑ i ∈ I₂ n, |∫ ω, V i ω ∂(P n θ)| := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hcard_pos.le)
          simpa only [abs_neg] using
            Finset.abs_sum_le_sum_abs (fun i ↦ -∫ ω, V i ω ∂(P n θ)) (I₂ n)
      _ ≤ m⁻¹ * (m * (M' / R ^ δ)) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard_pos.le)
      _ = M' / R ^ δ := inv_mul_cancel_left₀ hcard_pos.ne' _
      _ < ε / 4 := hMR_lt_eps
  let avgW : Ω n → ℝ := fun ω ↦ m⁻¹ * ∑ i ∈ I₂ n, W n θ i ω
  let avgU : Ω n → ℝ := fun ω ↦ m⁻¹ * ∑ i ∈ I₂ n, U i ω
  let avgV : Ω n → ℝ := fun ω ↦ m⁻¹ * ∑ i ∈ I₂ n, V i ω
  have h_avgU_prob : (P n θ).real {ω | ε / 4 ≤ |avgU ω - (P n θ)[avgU]|} < η / 2 := by
    have havgU_lp : MemLp avgU 2 (P n θ) := (memLp_finsetSum (I₂ n) hU_lp).const_mul _
    have hvar_sum : Var[∑ i ∈ I₂ n, U i; P n θ] = ∑ i ∈ I₂ n, Var[U i; P n θ] :=
      IndepFun.variance_sum hU_lp hU_ind
    have hvar_avgU : Var[avgU; P n θ] ≤ R ^ 2 / m := by
      have h1 : Var[avgU; P n θ] = m⁻¹ ^ 2 * ∑ i ∈ I₂ n, Var[U i; P n θ] := by
        rw [← hvar_sum, ← variance_const_mul m⁻¹]; congr 1; ext ω; simp [avgU]
      have h2 : ∑ i ∈ I₂ n, Var[U i; P n θ] ≤ m * R ^ 2 := by
        calc ∑ i ∈ I₂ n, Var[U i; P n θ] ≤ ∑ i ∈ I₂ n, ∫ ω, U i ω ^ 2 ∂(P n θ) :=
              Finset.sum_le_sum fun i hi ↦
                variance_le_expectation_sq (hU_lp i hi).aestronglyMeasurable
          _ ≤ ∑ _ ∈ I₂ n, R ^ 2 := Finset.sum_le_sum fun i hi ↦
              (integral_mono (hU_lp i hi).integrable_sq (integrable_const (R ^ 2)) fun ω ↦ by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hU_bdd i ω) 2).trans_eq
                (by simp [probReal_univ])
          _ = m * R ^ 2 := by simp [m, nsmul_eq_mul]
      calc Var[avgU; P n θ] = m⁻¹ ^ 2 * ∑ i ∈ I₂ n, Var[U i; P n θ] := h1
        _ ≤ m⁻¹ ^ 2 * (m * R ^ 2) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = R ^ 2 / m := by rw [inv_pow, div_eq_mul_inv]; field_simp [hcard_pos.ne']
    have hreal : (P n θ).real {ω | ε / 4 ≤ |avgU ω - (P n θ)[avgU]|} ≤
        Var[avgU; P n θ] / (ε / 4) ^ 2 :=
      (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne
        (meas_ge_le_variance_div_sq havgU_lp (by positivity : 0 < ε / 4))).trans_eq
        (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))
    calc (P n θ).real {ω | ε / 4 ≤ |avgU ω - (P n θ)[avgU]|}
        ≤ Var[avgU; P n θ] / (ε / 4) ^ 2 := hreal
      _ ≤ (R ^ 2 / m) / (ε / 4) ^ 2 := div_le_div_of_nonneg_right hvar_avgU (sq_nonneg _)
      _ = (32 * R ^ 2 / (η * ε ^ 2)) / m * (η / 2) := by
          field_simp [hη.ne', hε.ne', hcard_pos.ne']; norm_num
      _ < 1 * (η / 2) :=
          mul_lt_mul_of_pos_right ((div_lt_one hcard_pos).mpr hcard_gt) (half_pos hη)
      _ = η / 2 := one_mul _
  have h_avgV_prob : (P n θ).real {ω | ε / 4 ≤ |avgV ω|} < η / 2 := by
    have havgV_int : Integrable avgV (P n θ) := (integrable_finsetSum _ hV_int).const_mul _
    have hreal_mk := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω ↦ abs_nonneg (avgV ω)) havgV_int.abs (ε / 4)
    have hpt : ∀ ω, |avgV ω| ≤ m⁻¹ * ∑ i ∈ I₂ n, |V i ω| := fun ω ↦ by
      dsimp [avgV]; rw [abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
        (inv_nonneg.mpr hcard_pos.le)
    have hint_avgV : ∫ ω, |avgV ω| ∂(P n θ) ≤ M' / R ^ δ := by
      calc ∫ ω, |avgV ω| ∂(P n θ)
          ≤ ∫ ω, m⁻¹ * ∑ i ∈ I₂ n, |V i ω| ∂(P n θ) := integral_mono havgV_int.abs
            ((integrable_finsetSum _ fun i hi ↦ (hV_int i hi).abs).const_mul _) hpt
        _ = m⁻¹ * ∑ i ∈ I₂ n, ∫ ω, |V i ω| ∂(P n θ) := by
            rw [integral_const_mul, integral_finsetSum _ fun i hi ↦ (hV_int i hi).abs]
        _ ≤ m⁻¹ * (m * (M' / R ^ δ)) := mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum hV_abs_int).trans_eq (by simp [m, nsmul_eq_mul]))
            (inv_nonneg.mpr hcard_pos.le)
        _ = M' / R ^ δ := inv_mul_cancel_left₀ hcard_pos.ne' _
    have hle_div : (P n θ).real {ω | ε / 4 ≤ |avgV ω|} ≤ (4 / ε) * (M' / R ^ δ) := by
      have := (le_div_iff₀' (by positivity : 0 < ε / 4)).mpr (hreal_mk.trans hint_avgV)
      linarith [show (M' / R ^ δ) / (ε / 4) = (4 / ε) * (M' / R ^ δ) by ring]
    exact hle_div.trans_lt hMR_lt_tail
  have hsub : {ω | ε < |avgW ω|} ⊆
      {ω | ε / 4 ≤ |avgU ω - (P n θ)[avgU]|} ∪ {ω | ε / 4 ≤ |avgV ω|} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union] at hω ⊢
    by_contra! hlt
    have havgU_exp : (P n θ)[avgU] = m⁻¹ * ∑ i ∈ I₂ n, ∫ ω', U i ω' ∂(P n θ) := by
      dsimp [avgU]
      rw [integral_const_mul, integral_finsetSum _ fun i hi ↦ (hU_lp i hi).integrable one_le_two]
    have hsplit : avgW ω = (avgU ω - (P n θ)[avgU]) + avgV ω + (P n θ)[avgU] := by
      have hUV : avgU ω + avgV ω = avgW ω := by
        dsimp [avgW, avgU, avgV, V]
        rw [← mul_add, ← Finset.sum_add_distrib]; congr 2; ext i; ring
      linarith
    have htri : |avgW ω| ≤ |avgU ω - (P n θ)[avgU]| + |avgV ω| + |(P n θ)[avgU]| := by
      rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have h_mean_lt : |(P n θ)[avgU]| < ε / 4 := havgU_exp ▸ h_avgU_mean_le
    linarith [hlt.1, hlt.2, h_mean_lt]
  have htot : (P n θ).real {ω | ε < |avgW ω|} ≤
      (P n θ).real {ω | ε / 4 ≤ |avgU ω - (P n θ)[avgU]|} +
        (P n θ).real {ω | ε / 4 ≤ |avgV ω|} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  linarith

/-- Parameter-dependent uniform weak law of large numbers ($L^{1+\delta}$ truncation form). -/
theorem tendstoInProbUnifDep_finset_avg_of_rpow_bound {Ω : Type*} [MeasurableSpace Ω]
    {calP : Set (Measure Ω)} (hprob : ∀ P ∈ calP, IsProbabilityMeasure P)
    {κ : ℕ → Type*} {I₂ : (n : ℕ) → Finset (κ n)}
    (hI : Tendsto (fun n ↦ (I₂ n).card) atTop atTop)
    {W : (n : ℕ) → Measure Ω → κ n → Ω → ℝ}
    (hW : ∀ n, ∀ P ∈ calP, ∀ i ∈ I₂ n, AEStronglyMeasurable (W n P i) P)
    (hind : ∀ n, ∀ P ∈ calP, Set.Pairwise ↑(I₂ n) fun i j ↦ (W n P i) ⟂ᵢ[P] (W n P j))
    (hmean : ∀ n, ∀ P ∈ calP, ∀ i ∈ I₂ n, ∫ ω, W n P i ω ∂P = 0)
    {δ M : ℝ} (hδ : 0 < δ)
    (hint : ∀ n, ∀ P ∈ calP, ∀ i ∈ I₂ n, Integrable (fun ω ↦ |W n P i ω| ^ (1 + δ)) P)
    (hM : ∀ n, ∀ P ∈ calP, ∀ i ∈ I₂ n, ∫ ω, |W n P i ω| ^ (1 + δ) ∂P ≤ M) :
    TendstoInProbUnifDep calP
      (fun P n ω ↦ ((I₂ n).card : ℝ)⁻¹ * ∑ i ∈ I₂ n, W n P i ω) (fun _ ↦ 1) :=
  tendstoInProbUnifOn_finset_avg_of_rpow_bound (S := calP) (P := fun _ P ↦ P)
    (fun _ P hP ↦ hprob P hP) hI hW hind hmean hδ hint hM

/-- Joint fixed-space uniform weak law of large numbers over `(P, h) ∈ calP ×ˢ calH`
($L^{1+\delta}$ form). -/
theorem tendstoInProbUnifIdx_finset_avg_of_rpow_bound {Ω H : Type*} [MeasurableSpace Ω]
    {calP : Set (Measure Ω)} (hprob : ∀ P ∈ calP, IsProbabilityMeasure P) {calH : Set H}
    {κ : ℕ → Type*} {I₂ : (n : ℕ) → Finset (κ n)}
    (hI : Tendsto (fun n ↦ (I₂ n).card) atTop atTop)
    {W : (n : ℕ) → Measure Ω → H → κ n → Ω → ℝ}
    (hW : ∀ n, ∀ P ∈ calP, ∀ h ∈ calH, ∀ i ∈ I₂ n, AEStronglyMeasurable (W n P h i) P)
    (hind : ∀ n, ∀ P ∈ calP, ∀ h ∈ calH,
      Set.Pairwise ↑(I₂ n) fun i j ↦ (W n P h i) ⟂ᵢ[P] (W n P h j))
    (hmean : ∀ n, ∀ P ∈ calP, ∀ h ∈ calH, ∀ i ∈ I₂ n, ∫ ω, W n P h i ω ∂P = 0)
    {δ M : ℝ} (hδ : 0 < δ)
    (hint : ∀ n, ∀ P ∈ calP, ∀ h ∈ calH, ∀ i ∈ I₂ n,
      Integrable (fun ω ↦ |W n P h i ω| ^ (1 + δ)) P)
    (hM : ∀ n, ∀ P ∈ calP, ∀ h ∈ calH, ∀ i ∈ I₂ n, ∫ ω, |W n P h i ω| ^ (1 + δ) ∂P ≤ M) :
    TendstoInProbUnifIdx calP calH
      (fun P h n ω ↦ ((I₂ n).card : ℝ)⁻¹ * ∑ i ∈ I₂ n, W n P h i ω) (fun _ ↦ 1) :=
  tendstoInProbUnifOn_finset_avg_of_rpow_bound (S := calP ×ˢ calH)
    (fun _ ph hph ↦ hprob ph.1 hph.1)
    hI (fun n ph hph i hi ↦ hW n ph.1 hph.1 ph.2 hph.2 i hi)
    (fun n ph hph ↦ hind n ph.1 hph.1 ph.2 hph.2)
    (fun n ph hph i hi ↦ hmean n ph.1 hph.1 ph.2 hph.2 i hi)
    hδ (fun n ph hph i hi ↦ hint n ph.1 hph.1 ph.2 hph.2 i hi)
    (fun n ph hph i hi ↦ hM n ph.1 hph.1 ph.2 hph.2 i hi)

end UniformWLLN

end Papers.arxiv_2607_03351
