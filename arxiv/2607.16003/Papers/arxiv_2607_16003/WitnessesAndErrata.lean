module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lionel Tondji, Abakar A. Mahamat, and
   Idriss Tondji, "Accelerated Exact Recovery from Noisy Data via Averaging and Noise-Aware
   Adaptive Bregman-Kaczmarz", arXiv:2607.16003 (v1), https://arxiv.org/abs/2607.16003. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md. -/

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2607_16003.MainConvergence

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Canonical Product-Space Witness and Formalization-Note Counterexamples (`arXiv:2607.16003`)

This module constructs a reusable canonical `Measure.infinitePi` stochastic process realizing
`Papers.arxiv_2607_16003.AABKStepAssumptions`, establishes a joint non-degenerate sparse
intended-domain satisfiability witness (`3 × 2` system with $\lambda = 1$, non-uniform noise,
optimal noise-aware weights, batch size $\tau = 2$, exact convergence, and batch-size
monotonicity), and formalizes concrete counterexamples on genuine carriers satisfying all standing
paper hypotheses for the statement discrepancies in `arXiv:2607.16003v1`.

## Main declarations

- **Canonical `Measure.infinitePi` process constructor**:
  `Papers.arxiv_2607_16003.stepAtomPMF`, `Papers.arxiv_2607_16003.stepAtomPMF_def`,
  `Papers.arxiv_2607_16003.stepAtomPMF_apply`, `Papers.arxiv_2607_16003.aabkProcessMeasure`,
  `Papers.arxiv_2607_16003.aabkProcessMeasure_def`,
  `Papers.arxiv_2607_16003.instIsProbabilityMeasureAabkProcessMeasure`,
  `Papers.arxiv_2607_16003.aabkProcessFiltration`,
  `Papers.arxiv_2607_16003.aabkProcessFiltration_def`,
  `Papers.arxiv_2607_16003.aabkProcessFiltration_apply`,
  `Papers.arxiv_2607_16003.aabkProcessIndex`, `Papers.arxiv_2607_16003.aabkProcessIndex_def`,
  `Papers.arxiv_2607_16003.aabkProcessIndex_apply`, `Papers.arxiv_2607_16003.aabkProcessNoise`,
  `Papers.arxiv_2607_16003.aabkProcessNoise_def`,
  `Papers.arxiv_2607_16003.aabkProcessNoise_apply`,
  `Papers.arxiv_2607_16003.mkAABKStepAssumptions`, `Papers.arxiv_2607_16003.mkAABKProcess`.
- **Non-degenerate intended-domain witness**:
  `Papers.arxiv_2607_16003.aabk_sparse_intended_domain_witness`.
- **Formalization-note counterexamples**:
  `Papers.arxiv_2607_16003.erratum_corAsymp_lambert_equality_counterexample`,
  `Papers.arxiv_2607_16003.erratum_corAsymp_vanishing_exp_counterexample`,
  `Papers.arxiv_2607_16003.erratum_corAsymp_boundary_eta_counterexample`,
  `Papers.arxiv_2607_16003.erratum_appE_else_branch_counterexample`,
  `Papers.arxiv_2607_16003.erratum_lemDescent_inadmissible_step_counterexample`,
  `Papers.arxiv_2607_16003.erratum_lemDescent_outside_range_counterexample`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.16003v1`):
- Section 2.1–2.4, Section 3 (`\label{eq:spf}`, `\label{ass:errorbound}`), and Section 4.2
  (`\label{thm:main}`, `\label{prop:taumono}`(3), `\label{cor:optimal}`):
  `mkAABKStepAssumptions`, `mkAABKProcess`, `aabk_sparse_intended_domain_witness`.
- Section 2.5 (`\label{cor:asymp}`, lines 427–440) and Appendix E (`\label{sec:app-cor-asymp}`,
  lines 1429–1501): `erratum_corAsymp_lambert_equality_counterexample`,
  `erratum_corAsymp_vanishing_exp_counterexample`, `erratum_corAsymp_boundary_eta_counterexample`,
  `erratum_appE_else_branch_counterexample`.
- Section 4.2 (`\label{lem:descent}`, lines 602–610) and Appendix B.6 (line 1283):
  `erratum_lemDescent_inadmissible_step_counterexample`,
  `erratum_lemDescent_outside_range_counterexample`.

## Formalization notes

Together with `specMax_aabkMatrix_uniform_const_rank_one_fin_two` and
`noiseConst_noiseOpt_lt_uniform_equal_noise_fin_two` in `SpectralAndWeights`, this module
provides Lean counterexamples on genuine carriers for the statement discrepancies in
`arXiv:2607.16003v1`:
1. In `\label{cor:asymp}` (line 427), the Lambert-$W_0$ formula for `h(k)` is an upper bound
   (`≤`), strictly loose for `k ≥ 1` (`erratum_corAsymp_lambert_equality_counterexample`).
2. In `\label{cor:asymp}`(1) (lines 433–438) and Appendix E (lines 1453, 1477), replacing `h(k)`
   by its Lambert-$W_0$ upper bound yields leading vanishing-noise term `‖A‖_F^2 exp(-α γ k /
   (4 σ_{\max}(T))) D_f`, whereas the exact limit of `h(k)` as `σ → 0` is
   `‖A‖_F^2 (1 - α γ / (4 σ_{\max}(T)))^k D_f` (`erratum_corAsymp_vanishing_exp_counterexample`).
3. In `\label{cor:asymp}`(1) (line 439), `\eta_k → 1 / (2 σ_{\max}(T))` holds for `k ≥ 1`
   under the strict bound `α γ < 4 σ_{\max}(T)`; at the boundary `α γ = 4 σ_{\max}(T)`,
   `\eta_1 → 1 / (4 σ_{\max}(T))` (`erratum_corAsymp_boundary_eta_counterexample`).
4. In Appendix E (lines 1498–1501), the non-uniform "Else" branch assumes
   `\mathrm{Tr}(W Σ) = α (\sum_i σ_i ‖a_i‖)^2 / ‖A‖_F^2`, which holds for optimal weights but not
   for general admissible couplings `W ≠ α I` (`erratum_appE_else_branch_counterexample`).
5. In `\label{lem:descent}` (lines 602–610), two implicit hypotheses are required: step-size
   admissibility `0 ≤ η_k ≤ 1 / σ_{\max}(T)` (`erratum_lemDescent_inadmissible_step_counterexample`)
   and dual initialization `x_0^* ∈ \mathcal{R}(A^\top)`
   (`erratum_lemDescent_outside_range_counterexample`, which also prevents convergence to `\hat{x}`
   in `\label{thm:main}`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped Matrix NNReal InnerProductSpace ENNReal

namespace Papers.arxiv_2607_16003

/-! ### 1. Canonical `Measure.infinitePi` AABK Process Constructor -/

section CanonicalProcess

/-- Single-draw step-atom probability mass function on `Fin m × Bool` assigning probability
`p i / 2` to index `i` and Rademacher sign bit `b ∈ Bool`. -/
noncomputable def stepAtomPMF {m : ℕ} (p : Fin m → ℝ) (hp_nn : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : Fin m, p i = 1) : PMF (Fin m × Bool) :=
  PMF.ofFintype (fun ab : Fin m × Bool ↦ ENNReal.ofReal (p ab.1 / 2)) (by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool,
      ← ENNReal.ofReal_add (div_nonneg (hp_nn _) zero_le_two) (div_nonneg (hp_nn _) zero_le_two),
      add_halves]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp_nn i), hp_sum, ENNReal.ofReal_one])

/-- Definitional formula for `Papers.arxiv_2607_16003.stepAtomPMF`. -/
theorem stepAtomPMF_def {m : ℕ} (p : Fin m → ℝ) (hp_nn : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : Fin m, p i = 1) :
    stepAtomPMF p hp_nn hp_sum =
      PMF.ofFintype (fun ab : Fin m × Bool ↦ ENNReal.ofReal (p ab.1 / 2)) (by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_bool,
          ← ENNReal.ofReal_add (div_nonneg (hp_nn _) zero_le_two)
            (div_nonneg (hp_nn _) zero_le_two),
          add_halves]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp_nn i), hp_sum, ENNReal.ofReal_one]) :=
  rfl

/-- Pointwise mass evaluation of `Papers.arxiv_2607_16003.stepAtomPMF`. -/
@[simp, grind =]
theorem stepAtomPMF_apply {m : ℕ} (p : Fin m → ℝ) (hp_nn : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : Fin m, p i = 1) (ab : Fin m × Bool) :
    stepAtomPMF p hp_nn hp_sum ab = ENNReal.ofReal (p ab.1 / 2) :=
  PMF.ofFintype_apply _ _

/-- Canonical infinite-product probability measure on `(ℕ × Fin τ) → (Fin m × Bool)` realizing
i.i.d. AABK batch index draws with law `p` and symmetric `±1` Rademacher noise signs. -/
noncomputable def aabkProcessMeasure {m : ℕ} (τ : ℕ) (p : Fin m → ℝ)
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin m, p i = 1) :
    Measure ((ℕ × Fin τ) → (Fin m × Bool)) :=
  Measure.infinitePi (fun _ : ℕ × Fin τ ↦ (stepAtomPMF p hp_nn hp_sum).toMeasure)

/-- Definitional formula for `Papers.arxiv_2607_16003.aabkProcessMeasure`. -/
theorem aabkProcessMeasure_def {m : ℕ} (τ : ℕ) (p : Fin m → ℝ)
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin m, p i = 1) :
    aabkProcessMeasure τ p hp_nn hp_sum =
      Measure.infinitePi (fun _ : ℕ × Fin τ ↦ (stepAtomPMF p hp_nn hp_sum).toMeasure) :=
  rfl

/-- `Papers.arxiv_2607_16003.aabkProcessMeasure` is a probability measure. -/
instance instIsProbabilityMeasureAabkProcessMeasure {m : ℕ} (τ : ℕ) (p : Fin m → ℝ)
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin m, p i = 1) :
    IsProbabilityMeasure (aabkProcessMeasure τ p hp_nn hp_sum) := by
  rw [aabkProcessMeasure_def]
  infer_instance

/-- Natural history filtration on `(ℕ × Fin τ) → (Fin m × Bool)` generated by coordinates
`(t, j)` with `t < k`. -/
noncomputable def aabkProcessFiltration (m τ : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace ((ℕ × Fin τ) → (Fin m × Bool))) where
  seq k := MeasurableSpace.comap
    (fun (ω : (ℕ × Fin τ) → (Fin m × Bool)) (s : {t : ℕ // t < k} × Fin τ) ↦ ω (s.1.1, s.2))
    inferInstance
  mono' k₁ k₂ hk := by
    dsimp only
    let proj : ({t : ℕ // t < k₂} × Fin τ → Fin m × Bool) →
        ({t : ℕ // t < k₁} × Fin τ → Fin m × Bool) :=
      fun f s ↦ f (⟨s.1.1, lt_of_lt_of_le s.1.2 hk⟩, s.2)
    have hproj : Measurable proj := Measurable.of_eval fun s ↦ measurable_pi_apply _
    rw [show (fun (ω : (ℕ × Fin τ) → (Fin m × Bool)) (s : {t : ℕ // t < k₁} × Fin τ) ↦
          ω (s.1.1, s.2)) =
        proj ∘ (fun ω (s : {t : ℕ // t < k₂} × Fin τ) ↦ ω (s.1.1, s.2)) from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hproj.comap_le
  le' k := (Measurable.of_eval fun (s : {t : ℕ // t < k} × Fin τ) ↦
    measurable_pi_apply (s.1.1, s.2)).comap_le

/-- Definitional formula for `Papers.arxiv_2607_16003.aabkProcessFiltration`. -/
theorem aabkProcessFiltration_def (m τ k : ℕ) :
    (aabkProcessFiltration m τ) k = MeasurableSpace.comap
      (fun (ω : (ℕ × Fin τ) → (Fin m × Bool)) (s : {t : ℕ // t < k} × Fin τ) ↦ ω (s.1.1, s.2))
      inferInstance :=
  rfl

/-- Evaluation of `Papers.arxiv_2607_16003.aabkProcessFiltration` at step `k`. -/
@[simp, grind =]
theorem aabkProcessFiltration_apply (m τ k : ℕ) :
    aabkProcessFiltration m τ k = MeasurableSpace.comap
      (fun (ω : (ℕ × Fin τ) → (Fin m × Bool)) (s : {t : ℕ // t < k} × Fin τ) ↦ ω (s.1.1, s.2))
      inferInstance :=
  rfl

/-- Row-index random variable `I k j ω = (ω (k, j)).1` on the canonical product space. -/
def aabkProcessIndex (m τ : ℕ) (k : ℕ) (j : Fin τ)
    (ω : (ℕ × Fin τ) → (Fin m × Bool)) : Fin m :=
  (ω (k, j)).1

/-- Definitional formula for `Papers.arxiv_2607_16003.aabkProcessIndex`. -/
theorem aabkProcessIndex_def (m τ k : ℕ) (j : Fin τ) (ω : (ℕ × Fin τ) → (Fin m × Bool)) :
    aabkProcessIndex m τ k j ω = (ω (k, j)).1 :=
  rfl

/-- Evaluation of `Papers.arxiv_2607_16003.aabkProcessIndex`. -/
@[simp, grind =]
theorem aabkProcessIndex_apply (m τ k : ℕ) (j : Fin τ) (ω : (ℕ × Fin τ) → (Fin m × Bool)) :
    aabkProcessIndex m τ k j ω = (ω (k, j)).1 :=
  rfl

/-- Rademacher streaming noise `ε k j ω = (if (ω (k, j)).2 then 1 else -1) * σ (I k j ω)` on
the canonical product space. -/
def aabkProcessNoise {m : ℕ} (τ : ℕ) (σ : Fin m → ℝ) (k : ℕ) (j : Fin τ)
    (ω : (ℕ × Fin τ) → (Fin m × Bool)) : ℝ :=
  (if (ω (k, j)).2 then (1 : ℝ) else -1) * σ (aabkProcessIndex m τ k j ω)

/-- Definitional formula for `Papers.arxiv_2607_16003.aabkProcessNoise`. -/
theorem aabkProcessNoise_def {m : ℕ} (τ : ℕ) (σ : Fin m → ℝ) (k : ℕ) (j : Fin τ)
    (ω : (ℕ × Fin τ) → (Fin m × Bool)) :
    aabkProcessNoise τ σ k j ω =
      (if (ω (k, j)).2 then (1 : ℝ) else -1) * σ (aabkProcessIndex m τ k j ω) :=
  rfl

/-- Evaluation of `Papers.arxiv_2607_16003.aabkProcessNoise`. -/
@[simp, grind =]
theorem aabkProcessNoise_apply {m : ℕ} (τ : ℕ) (σ : Fin m → ℝ) (k : ℕ) (j : Fin τ)
    (ω : (ℕ × Fin τ) → (Fin m × Bool)) :
    aabkProcessNoise τ σ k j ω =
      (if (ω (k, j)).2 then (1 : ℝ) else -1) * σ (aabkProcessIndex m τ k j ω) :=
  rfl

private lemma aabkProcessMeasure_eval_apply {m τ : ℕ} (p : Fin m → ℝ)
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin m, p i = 1) (k : ℕ) (j : Fin τ)
    (S : Set (Fin m × Bool)) :
    aabkProcessMeasure τ p hp_nn hp_sum ((fun ω ↦ ω (k, j)) ⁻¹' S) =
      ∑ ab : Fin m × Bool, S.indicator (fun ab ↦ ENNReal.ofReal (p ab.1 / 2)) ab := by
  have hS : MeasurableSet S := MeasurableSet.of_discrete
  rw [aabkProcessMeasure_def, ← Measure.map_apply (measurable_pi_apply (k, j)) hS,
    Measure.infinitePi_map_eval, PMF.toMeasure_apply_fintype]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  by_cases h : ab ∈ S <;> simp [Set.indicator, h]

private lemma aabkProcessMeasure_eval_fst {m τ : ℕ} (p : Fin m → ℝ)
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin m, p i = 1) (k : ℕ) (j : Fin τ) (i : Fin m) :
    aabkProcessMeasure τ p hp_nn hp_sum ((fun ω ↦ (ω (k, j)).1) ⁻¹' {i}) =
      ENNReal.ofReal (p i) := by
  rw [show (fun ω : (ℕ × Fin τ) → (Fin m × Bool) ↦ (ω (k, j)).1) ⁻¹' {i} =
      (fun ω ↦ ω (k, j)) ⁻¹' (Prod.fst ⁻¹' {i}) from rfl,
    aabkProcessMeasure_eval_apply, Fintype.sum_prod_type]
  have hinner : ∀ a : Fin m,
      (∑ b : Bool, (Prod.fst ⁻¹' ({i} : Set (Fin m))).indicator
        (fun ab : Fin m × Bool ↦ ENNReal.ofReal (p ab.1 / 2)) (a, b)) =
        if a = i then ENNReal.ofReal (p i) else 0 := fun a ↦ by
    rw [Fintype.sum_bool]
    by_cases ha : a = i
    · subst ha
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.indicator_of_mem, ↓reduceIte]
      rw [← ENNReal.ofReal_add (div_nonneg (hp_nn a) zero_le_two)
        (div_nonneg (hp_nn a) zero_le_two), add_halves]
    · simp [ha]
  simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ]
  simp

private lemma aabkProcessMeasure_eval_snd {m τ : ℕ} (p : Fin m → ℝ)
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin m, p i = 1) (k : ℕ) (j : Fin τ) (b₀ : Bool) :
    aabkProcessMeasure τ p hp_nn hp_sum ((fun ω ↦ (ω (k, j)).2) ⁻¹' {b₀}) =
      ENNReal.ofReal (1 / 2) := by
  rw [show (fun ω : (ℕ × Fin τ) → (Fin m × Bool) ↦ (ω (k, j)).2) ⁻¹' {b₀} =
      (fun ω ↦ ω (k, j)) ⁻¹' (Prod.snd ⁻¹' {b₀}) from rfl,
    aabkProcessMeasure_eval_apply, Fintype.sum_prod_type]
  have hinner : ∀ a : Fin m,
      (∑ b : Bool, (Prod.snd ⁻¹' ({b₀} : Set Bool)).indicator
        (fun ab : Fin m × Bool ↦ ENNReal.ofReal (p ab.1 / 2)) (a, b)) =
        ENNReal.ofReal (p a / 2) := fun a ↦ by
    rw [Fintype.sum_bool]
    cases b₀ <;> simp
  simp_rw [hinner, ← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ div_nonneg (hp_nn a) zero_le_two),
    ← Finset.sum_div, hp_sum]

private lemma aabkProcess_iIndepFun_eval {m τ : ℕ} (p : Fin m → ℝ)
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin m, p i = 1) (k : ℕ) :
    iIndepFun (fun (j : Fin τ) (ω : (ℕ × Fin τ) → (Fin m × Bool)) ↦ ω (k, j))
      (aabkProcessMeasure τ p hp_nn hp_sum) := by
  rw [aabkProcessMeasure_def]
  exact (TauCeti.Probability.iIndepFun_eval_infinitePi
    (fun _ : ℕ × Fin τ ↦ (stepAtomPMF p hp_nn hp_sum).toMeasure)).precomp
    (g := fun j : Fin τ ↦ (k, j)) fun j₁ j₂ h ↦ (Prod.mk.inj h).2

private lemma aabkProcess_indepFun_index_coin {m τ : ℕ} (p : Fin m → ℝ)
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin m, p i = 1) (k : ℕ) :
    IndepFun
      (fun (ω : (ℕ × Fin τ) → (Fin m × Bool)) (l : Fin τ) ↦ aabkProcessIndex m τ k l ω)
      (fun (ω : (ℕ × Fin τ) → (Fin m × Bool)) (l : Fin τ) ↦ (ω (k, l)).2)
      (aabkProcessMeasure τ p hp_nn hp_sum) := by
  let μ := aabkProcessMeasure τ p hp_nn hp_sum
  let Ivec : ((ℕ × Fin τ) → (Fin m × Bool)) → (Fin τ → Fin m) :=
    fun ω l ↦ aabkProcessIndex m τ k l ω
  let B : ((ℕ × Fin τ) → (Fin m × Bool)) → (Fin τ → Bool) := fun ω l ↦ (ω (k, l)).2
  have hIvec_meas : Measurable Ivec :=
    Measurable.of_eval fun l ↦ measurable_fst.comp (measurable_pi_apply (k, l))
  have hB_meas : Measurable B :=
    Measurable.of_eval fun l ↦ measurable_snd.comp (measurable_pi_apply (k, l))
  have hX := aabkProcess_iIndepFun_eval (τ := τ) p hp_nn hp_sum k
  have hX_meas : ∀ j : Fin τ, Measurable (fun ω : (ℕ × Fin τ) → (Fin m × Bool) ↦ ω (k, j)) :=
    fun j ↦ measurable_pi_apply (k, j)
  have hI_singleton : ∀ idx : Fin τ → Fin m,
      μ (Ivec ⁻¹' {idx}) = ∏ j : Fin τ, ENNReal.ofReal (p (idx j)) := fun idx ↦ by
    have hpre : Ivec ⁻¹' {idx} =
        ⋂ j ∈ (Finset.univ : Finset (Fin τ)),
          (fun ω ↦ ω (k, j)) ⁻¹' (Prod.fst ⁻¹' {idx j}) := by
      ext ω; simp [Ivec, funext_iff]
    rw [hpre, (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hX) Finset.univ
      (fun j _ ↦ MeasurableSet.of_discrete)]
    exact Finset.prod_congr rfl fun j _ ↦ aabkProcessMeasure_eval_fst p hp_nn hp_sum k j (idx j)
  have hB_singleton : ∀ bs : Fin τ → Bool,
      μ (B ⁻¹' {bs}) = ∏ _j : Fin τ, ENNReal.ofReal (1 / 2) := fun bs ↦ by
    have hpre : B ⁻¹' {bs} =
        ⋂ j ∈ (Finset.univ : Finset (Fin τ)),
          (fun ω ↦ ω (k, j)) ⁻¹' (Prod.snd ⁻¹' {bs j}) := by
      ext ω; simp [B, funext_iff]
    rw [hpre, (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hX) Finset.univ
      (fun j _ ↦ MeasurableSet.of_discrete)]
    exact Finset.prod_congr rfl fun j _ ↦ aabkProcessMeasure_eval_snd p hp_nn hp_sum k j (bs j)
  have hIB_singleton : ∀ (idx : Fin τ → Fin m) (bs : Fin τ → Bool),
      μ (Ivec ⁻¹' {idx} ∩ B ⁻¹' {bs}) = μ (Ivec ⁻¹' {idx}) * μ (B ⁻¹' {bs}) := fun idx bs ↦ by
    have hpre : Ivec ⁻¹' {idx} ∩ B ⁻¹' {bs} =
        ⋂ j ∈ (Finset.univ : Finset (Fin τ)),
          (fun ω ↦ ω (k, j)) ⁻¹' {(idx j, bs j)} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter,
        Finset.mem_univ, forall_const, Ivec, B, aabkProcessIndex_apply, funext_iff]
      exact ⟨fun ⟨h1, h2⟩ j ↦ Prod.ext (h1 j) (h2 j),
        fun h ↦ ⟨fun j ↦ (h j) ▸ rfl, fun j ↦ (h j) ▸ rfl⟩⟩
    rw [hpre, (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hX) Finset.univ
      (fun j _ ↦ MeasurableSet.of_discrete), hI_singleton idx, hB_singleton bs,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [aabkProcessMeasure_eval_apply, ← ENNReal.ofReal_mul (hp_nn (idx j))]
    simp [Set.indicator, div_eq_mul_inv]
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  classical
  have hs_eq : Ivec ⁻¹' s = ⋃ idx ∈ s.toFinset, Ivec ⁻¹' {idx} := by
    ext ω; simp
  have ht_eq : B ⁻¹' t = ⋃ bs ∈ t.toFinset, B ⁻¹' {bs} := by
    ext ω; simp
  have hst_eq : Ivec ⁻¹' s ∩ B ⁻¹' t =
      ⋃ q ∈ s.toFinset ×ˢ t.toFinset, (Ivec ⁻¹' {q.1} ∩ B ⁻¹' {q.2}) := by
    ext ω; simp
  have hI_sum : μ (Ivec ⁻¹' s) = ∑ idx ∈ s.toFinset, μ (Ivec ⁻¹' {idx}) := by
    rw [hs_eq, measure_biUnion_finset]
    · intro idx₁ _ idx₂ _ hne
      exact Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (Eq.trans h1.symm h2)
    · intro idx _; exact hIvec_meas (MeasurableSet.singleton idx)
  have hB_sum : μ (B ⁻¹' t) = ∑ bs ∈ t.toFinset, μ (B ⁻¹' {bs}) := by
    rw [ht_eq, measure_biUnion_finset]
    · intro bs₁ _ bs₂ _ hne
      exact Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (Eq.trans h1.symm h2)
    · intro bs _; exact hB_meas (MeasurableSet.singleton bs)
  have hIB_sum : μ (Ivec ⁻¹' s ∩ B ⁻¹' t) =
      ∑ q ∈ s.toFinset ×ˢ t.toFinset, μ (Ivec ⁻¹' {q.1} ∩ B ⁻¹' {q.2}) := by
    rw [hst_eq, measure_biUnion_finset]
    · intro q₁ _ q₂ _ hne
      refine Set.disjoint_left.mpr fun ω ⟨h1a, h1b⟩ ⟨h2a, h2b⟩ ↦ hne ?_
      exact Prod.ext (Eq.trans h1a.symm h2a) (Eq.trans h1b.symm h2b)
    · intro q _
      exact (hIvec_meas (MeasurableSet.singleton q.1)).inter (hB_meas (MeasurableSet.singleton q.2))
  rw [hIB_sum, hI_sum, hB_sum,
    Finset.sum_product (f := fun q : (Fin τ → Fin m) × (Fin τ → Bool) ↦
      μ (Ivec ⁻¹' {q.1} ∩ B ⁻¹' {q.2}))]
  simp_rw [hIB_singleton]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

private lemma aabkProcess_integral_coin_eq_zero {m τ : ℕ} (p : Fin m → ℝ)
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin m, p i = 1) (k : ℕ) (j : Fin τ) :
    ∫ ω : (ℕ × Fin τ) → (Fin m × Bool), (if (ω (k, j)).2 then (1 : ℝ) else -1)
      ∂(aabkProcessMeasure τ p hp_nn hp_sum) = 0 := by
  let μ := aabkProcessMeasure τ p hp_nn hp_sum
  let bRV : ((ℕ × Fin τ) → (Fin m × Bool)) → Bool := fun ω ↦ (ω (k, j)).2
  have hbRV : Measurable bRV := measurable_snd.comp (measurable_pi_apply (k, j))
  have hdec : (fun ω ↦ if (ω (k, j)).2 then (1 : ℝ) else -1) =
      fun ω ↦ (bRV ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) ω +
        (bRV ⁻¹' {false}).indicator (fun _ ↦ (-1 : ℝ)) ω := by
    ext ω
    cases h : (ω (k, j)).2 <;> simp [bRV, h]
  rw [hdec, integral_add
      ((integrable_const (1 : ℝ)).indicator (hbRV (measurableSet_singleton true)))
      ((integrable_const (-1 : ℝ)).indicator (hbRV (measurableSet_singleton false))),
    integral_indicator_const (1 : ℝ) (hbRV (measurableSet_singleton true)),
    integral_indicator_const (-1 : ℝ) (hbRV (measurableSet_singleton false)),
    measureReal_def, measureReal_def,
    aabkProcessMeasure_eval_snd p hp_nn hp_sum k j true,
    aabkProcessMeasure_eval_snd p hp_nn hp_sum k j false,
    ENNReal.toReal_ofReal (by norm_num)]
  norm_num

private lemma aabkProcessNoise_memLp {m τ : ℕ} (p σ : Fin m → ℝ)
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin m, p i = 1) (k : ℕ) (j : Fin τ) :
    MemLp (aabkProcessNoise τ σ k j) 2 (aabkProcessMeasure τ p hp_nn hp_sum) := by
  have hmeas : Measurable (aabkProcessNoise τ σ k j) :=
    Measurable.of_discrete (f := fun ab : Fin m × Bool ↦
      (if ab.2 then (1 : ℝ) else -1) * σ ab.1) |>.comp (measurable_pi_apply (k, j))
  refine MemLp.of_bound hmeas.stronglyMeasurable.aestronglyMeasurable (∑ i : Fin m, |σ i|)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, aabkProcessNoise_apply, abs_mul]
  have hc : |if (ω (k, j)).2 then (1 : ℝ) else -1| = 1 := by
    cases (ω (k, j)).2 <;> norm_num
  rw [hc, one_mul]
  exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (σ i))
    (Finset.mem_univ (aabkProcessIndex m τ k j ω))

private lemma stronglyMeasurable_comap_discrete {Ω β : Type*} [MeasurableSpace β]
    [DiscreteMeasurableSpace β] (g : Ω → β) (f : β → ℝ) :
    StronglyMeasurable[MeasurableSpace.comap g inferInstance] (fun ω ↦ f (g ω)) := by
  have hm : Measurable[MeasurableSpace.comap g inferInstance] (fun ω ↦ f (g ω)) :=
    (Measurable.of_discrete (f := f)).comp (comap_measurable g)
  exact hm.stronglyMeasurable

/-- Realization of `AABKStepAssumptions` on the canonical `Measure.infinitePi`
product space for arbitrary `m τ : ℕ`, probability vector `p`, and noise levels `σ`. -/
theorem mkAABKStepAssumptions {m τ : ℕ} (p σ : Fin m → ℝ)
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin m, p i = 1) :
    AABKStepAssumptions (aabkProcessMeasure τ p hp_nn hp_sum) (aabkProcessFiltration m τ)
      p σ (aabkProcessIndex m τ) (aabkProcessNoise τ σ) := by
  let μ := aabkProcessMeasure τ p hp_nn hp_sum
  let ℱ := aabkProcessFiltration m τ
  let I := aabkProcessIndex m τ
  let ε := aabkProcessNoise τ σ
  have hI_glob : ∀ k j, Measurable (I k j) := fun k j ↦
    measurable_fst.comp (measurable_pi_apply (k, j))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k j
    let s₀ : {t : ℕ // t < k + 1} × Fin τ := (⟨k, Nat.lt_succ_self k⟩, j)
    rw [aabkProcessFiltration_apply]
    change Measurable[MeasurableSpace.comap
        (fun (ω : (ℕ × Fin τ) → (Fin m × Bool)) (s : {t : ℕ // t < k + 1} × Fin τ) ↦
          ω (s.1.1, s.2)) inferInstance]
      ((fun (f : {t : ℕ // t < k + 1} × Fin τ → Fin m × Bool) ↦ (f s₀).1) ∘
        fun ω s ↦ ω (s.1.1, s.2))
    exact (measurable_fst.comp (measurable_pi_apply s₀)).comp (comap_measurable _)
  · intro k j
    let s₀ : {t : ℕ // t < k + 1} × Fin τ := (⟨k, Nat.lt_succ_self k⟩, j)
    rw [aabkProcessFiltration_apply]
    change Measurable[MeasurableSpace.comap
        (fun (ω : (ℕ × Fin τ) → (Fin m × Bool)) (s : {t : ℕ // t < k + 1} × Fin τ) ↦
          ω (s.1.1, s.2)) inferInstance]
      ((fun (f : {t : ℕ // t < k + 1} × Fin τ → Fin m × Bool) ↦
          (if (f s₀).2 then (1 : ℝ) else -1) * σ (f s₀).1) ∘
        fun ω s ↦ ω (s.1.1, s.2))
    exact (Measurable.of_discrete (f := fun ab : Fin m × Bool ↦
      (if ab.2 then (1 : ℝ) else -1) * σ ab.1) |>.comp (measurable_pi_apply s₀)).comp
      (comap_measurable _)
  · intro k
    let S : Set (ℕ × Fin τ) := {x | x.1 = k}
    let T : Set (ℕ × Fin τ) := {x | x.1 < k}
    have hST : Disjoint S T := Set.disjoint_left.mpr fun x hxS hxT ↦ by
      have hx1 : x.1 = k := hxS
      have hx2 : x.1 < k := hxT
      exact Nat.lt_irrefl k (hx1 ▸ hx2)
    have hind : IndepFun (fun ω : (ℕ × Fin τ) → (Fin m × Bool) ↦ S.domRestrict ω)
        (fun ω ↦ T.domRestrict ω) μ := by
      rw [show μ = aabkProcessMeasure τ p hp_nn hp_sum from rfl, aabkProcessMeasure_def]
      exact TauCeti.Probability.indepFun_domRestrict_infinitePi
        (fun _ : ℕ × Fin τ ↦ (stepAtomPMF p hp_nn hp_sum).toMeasure) hST
    let φ : (S → Fin m × Bool) → (Fin τ → Fin m × ℝ) := fun f j ↦
      let ab := f ⟨(k, j), rfl⟩
      (ab.1, (if ab.2 then (1 : ℝ) else -1) * σ ab.1)
    let ψ : (T → Fin m × Bool) → ({t : ℕ // t < k} × Fin τ → Fin m × Bool) := fun g s ↦
      g ⟨(s.1.1, s.2), s.1.2⟩
    have hφ : Measurable φ := Measurable.of_eval fun j ↦
      (measurable_fst.comp (measurable_pi_apply (⟨(k, j), rfl⟩ : S))).prodMk
        (Measurable.of_discrete (f := fun ab : Fin m × Bool ↦
          (if ab.2 then (1 : ℝ) else -1) * σ ab.1) |>.comp
            (measurable_pi_apply (⟨(k, j), rfl⟩ : S)))
    have hψ : Measurable ψ := Measurable.of_eval fun s ↦ measurable_pi_apply _
    have hpair_eq : (fun ω (j : Fin τ) ↦ (I k j ω, ε k j ω)) = φ ∘ S.domRestrict := rfl
    have hpast_eq : (fun (ω : (ℕ × Fin τ) → (Fin m × Bool)) (s : {t : ℕ // t < k} × Fin τ) ↦
        ω (s.1.1, s.2)) = ψ ∘ T.domRestrict := rfl
    have hleL : MeasurableSpace.comap (fun ω (j : Fin τ) ↦ (I k j ω, ε k j ω)) inferInstance ≤
        MeasurableSpace.comap S.domRestrict inferInstance := by
      rw [hpair_eq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hφ.comap_le
    have hleR : ℱ k ≤ MeasurableSpace.comap T.domRestrict inferInstance := by
      dsimp only [ℱ]
      rw [aabkProcessFiltration_apply, hpast_eq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hψ.comap_le
    exact indep_of_indep_of_le_right
      (indep_of_indep_of_le_left ((IndepFun_iff_Indep _ _ _).mp hind) hleL) hleR
  · intro k
    exact (aabkProcess_iIndepFun_eval p hp_nn hp_sum k).comp (fun _ ↦ Prod.fst)
      (fun _ ↦ measurable_fst)
  · intro k j i
    rw [measureReal_def, show I k j ⁻¹' {i} = (fun ω ↦ (ω (k, j)).1) ⁻¹' {i} from rfl,
      aabkProcessMeasure_eval_fst p hp_nn hp_sum k j i, ENNReal.toReal_ofReal (hp_nn i)]
  · intro k j
    exact aabkProcessNoise_memLp p σ hp_nn hp_sum k j
  · intro k j
    let fI : ((ℕ × Fin τ) → (Fin m × Bool)) → (Fin τ → Fin m) := fun ω l ↦ I k l ω
    let fB : ((ℕ × Fin τ) → (Fin m × Bool)) → (Fin τ → Bool) := fun ω l ↦ (ω (k, l)).2
    have hmI_le : MeasurableSpace.comap fI inferInstance ≤ MeasurableSpace.pi :=
      (Measurable.of_eval (hI_glob k)).comap_le
    have hmB_le : MeasurableSpace.comap fB inferInstance ≤ MeasurableSpace.pi :=
      (Measurable.of_eval fun l ↦ measurable_snd.comp (measurable_pi_apply (k, l))).comap_le
    have hindep_BI : Indep (MeasurableSpace.comap fB inferInstance)
        (MeasurableSpace.comap fI inferInstance) μ :=
      (IndepFun_iff_Indep _ _ _).mp (aabkProcess_indepFun_index_coin p hp_nn hp_sum k).symm
    let ξ : ((ℕ × Fin τ) → (Fin m × Bool)) → ℝ := fun ω ↦ if (ω (k, j)).2 then (1 : ℝ) else -1
    let g : ((ℕ × Fin τ) → (Fin m × Bool)) → ℝ := fun ω ↦ σ (I k j ω)
    have hξ_sm : StronglyMeasurable[MeasurableSpace.comap fB inferInstance] ξ :=
      stronglyMeasurable_comap_discrete fB (fun bs : Fin τ → Bool ↦ if bs j then (1 : ℝ) else -1)
    have hg_sm : StronglyMeasurable[MeasurableSpace.comap fI inferInstance] g :=
      stronglyMeasurable_comap_discrete fI (fun idx : Fin τ → Fin m ↦ σ (idx j))
    have hξ_int : Integrable ξ μ := Integrable.of_bound
      (hξ_sm.mono hmB_le).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by dsimp only [ξ]; cases (ω (k, j)).2 <;> norm_num)
    have hε_eq : ε k j = ξ * g := rfl
    have hpull := condExp_mul_of_stronglyMeasurable_right hg_sm
      ((aabkProcessNoise_memLp p σ hp_nn hp_sum k j).integrable one_le_two) hξ_int
    have hce_ξ := condExp_indep_eq hmB_le hmI_le hξ_sm hindep_BI
    change μ[ε k j | MeasurableSpace.comap fI inferInstance] =ᵐ[μ] 0
    rw [hε_eq]
    filter_upwards [hpull, hce_ξ] with ω h1 h2
    simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢
    rw [h1, h2, aabkProcess_integral_coin_eq_zero p hp_nn hp_sum k j, zero_mul]
  · intro k j
    let fI : ((ℕ × Fin τ) → (Fin m × Bool)) → (Fin τ → Fin m) := fun ω l ↦ I k l ω
    have hmI_le : MeasurableSpace.comap fI inferInstance ≤ MeasurableSpace.pi :=
      (Measurable.of_eval (hI_glob k)).comap_le
    have hsq_eq : (fun ω ↦ (ε k j ω) ^ 2) = fun ω ↦ (σ (I k j ω)) ^ 2 := by
      ext ω
      dsimp only [ε]
      rw [aabkProcessNoise_apply]
      cases (ω (k, j)).2 <;> simp [I]
    have hsm : StronglyMeasurable[MeasurableSpace.comap fI inferInstance]
        (fun ω ↦ (σ (I k j ω)) ^ 2) :=
      stronglyMeasurable_comap_discrete fI (fun idx : Fin τ → Fin m ↦ (σ (idx j)) ^ 2)
    change μ[fun ω ↦ (ε k j ω) ^ 2 | MeasurableSpace.comap fI inferInstance] =ᵐ[μ]
      fun ω ↦ (σ (I k j ω)) ^ 2
    rw [hsq_eq, condExp_of_stronglyMeasurable hmI_le hsm]
    refine MemLp.integrable one_le_two ?_
    exact MemLp.of_bound ((hsm.mono hmI_le).aestronglyMeasurable)
      (∑ i : Fin m, (σ i) ^ 2) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (σ i)) (Finset.mem_univ (I k j ω)))
  · intro k j l hjl
    let fI : ((ℕ × Fin τ) → (Fin m × Bool)) → (Fin τ → Fin m) := fun ω r ↦ I k r ω
    let fB : ((ℕ × Fin τ) → (Fin m × Bool)) → (Fin τ → Bool) := fun ω r ↦ (ω (k, r)).2
    have hmI_le : MeasurableSpace.comap fI inferInstance ≤ MeasurableSpace.pi :=
      (Measurable.of_eval (hI_glob k)).comap_le
    have hmB_le : MeasurableSpace.comap fB inferInstance ≤ MeasurableSpace.pi :=
      (Measurable.of_eval fun r ↦ measurable_snd.comp (measurable_pi_apply (k, r))).comap_le
    have hindep_BI : Indep (MeasurableSpace.comap fB inferInstance)
        (MeasurableSpace.comap fI inferInstance) μ :=
      (IndepFun_iff_Indep _ _ _).mp (aabkProcess_indepFun_index_coin p hp_nn hp_sum k).symm
    let ξ₁ : ((ℕ × Fin τ) → (Fin m × Bool)) → ℝ := fun ω ↦ if (ω (k, j)).2 then (1 : ℝ) else -1
    let ξ₂ : ((ℕ × Fin τ) → (Fin m × Bool)) → ℝ := fun ω ↦ if (ω (k, l)).2 then (1 : ℝ) else -1
    let ξ : ((ℕ × Fin τ) → (Fin m × Bool)) → ℝ := fun ω ↦ ξ₁ ω * ξ₂ ω
    let g : ((ℕ × Fin τ) → (Fin m × Bool)) → ℝ := fun ω ↦ σ (I k j ω) * σ (I k l ω)
    have hξ_sm : StronglyMeasurable[MeasurableSpace.comap fB inferInstance] ξ :=
      stronglyMeasurable_comap_discrete fB
        (fun bs : Fin τ → Bool ↦ (if bs j then (1 : ℝ) else -1) * (if bs l then (1 : ℝ) else -1))
    have hg_sm : StronglyMeasurable[MeasurableSpace.comap fI inferInstance] g :=
      stronglyMeasurable_comap_discrete fI (fun idx : Fin τ → Fin m ↦ σ (idx j) * σ (idx l))
    have hξ_int : Integrable ξ μ := Integrable.of_bound
      (hξ_sm.mono hmB_le).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
        dsimp only [ξ, ξ₁, ξ₂]
        cases (ω (k, j)).2 <;> cases (ω (k, l)).2 <;> norm_num)
    have hB_indep : iIndepFun (fun r (ω : (ℕ × Fin τ) → (Fin m × Bool)) ↦ (ω (k, r)).2) μ :=
      (aabkProcess_iIndepFun_eval p hp_nn hp_sum k).comp (fun _ ↦ Prod.snd)
        (fun _ ↦ measurable_snd)
    have hξ₁₂_indep : IndepFun ξ₁ ξ₂ μ :=
      (hB_indep.indepFun hjl).comp
        (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else -1))
        (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else -1))
    have hint_ξ : ∫ ω, ξ ω ∂μ = 0 := by
      have hξ₁_sm : StronglyMeasurable ξ₁ :=
        (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else -1) |>.comp
          (measurable_snd.comp (measurable_pi_apply (k, j)))).stronglyMeasurable
      have hξ₂_sm : StronglyMeasurable ξ₂ :=
        (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else -1) |>.comp
          (measurable_snd.comp (measurable_pi_apply (k, l)))).stronglyMeasurable
      rw [show ∫ ω, ξ ω ∂μ = (∫ ω, ξ₁ ω ∂μ) * ∫ ω, ξ₂ ω ∂μ from
          IndepFun.integral_fun_mul_eq_mul_integral hξ₁₂_indep hξ₁_sm.aestronglyMeasurable
            hξ₂_sm.aestronglyMeasurable,
        aabkProcess_integral_coin_eq_zero p hp_nn hp_sum k j, zero_mul]
    have hprod_eq : (fun ω ↦ ε k j ω * ε k l ω) = ξ * g := by
      ext ω
      simp only [Pi.mul_apply, ε, aabkProcessNoise_apply, ξ, ξ₁, ξ₂, g]
      ring
    have hprod_int : Integrable (ξ * g) μ := by
      rw [← hprod_eq]
      exact (aabkProcessNoise_memLp p σ hp_nn hp_sum k j).integrable_mul
        (aabkProcessNoise_memLp p σ hp_nn hp_sum k l)
    have hpull := condExp_mul_of_stronglyMeasurable_right hg_sm hprod_int hξ_int
    have hce_ξ := condExp_indep_eq hmB_le hmI_le hξ_sm hindep_BI
    change μ[fun ω ↦ ε k j ω * ε k l ω | MeasurableSpace.comap fI inferInstance] =ᵐ[μ] 0
    rw [hprod_eq]
    filter_upwards [hpull, hce_ξ] with ω h1 h2
    simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢
    rw [h1, h2, hint_ξ, zero_mul]

/-- Existence of a canonical probability space, filtration, batch-index process, and streaming
noise satisfying `Papers.arxiv_2607_16003.AABKStepAssumptions`. -/
theorem mkAABKProcess {m τ : ℕ} (p σ : Fin m → ℝ)
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin m, p i = 1) :
    ∃ (Ω : Type) (m₀ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ m₀) (I : ℕ → Fin τ → Ω → Fin m) (ε : ℕ → Fin τ → Ω → ℝ),
      AABKStepAssumptions μ ℱ p σ I ε :=
  ⟨_, _, aabkProcessMeasure τ p hp_nn hp_sum, inferInstance,
    aabkProcessFiltration m τ, aabkProcessIndex m τ, aabkProcessNoise τ σ,
    mkAABKStepAssumptions p σ hp_nn hp_sum⟩

end CanonicalProcess

/-! ### 2. Non-Degenerate Intended-Domain Witness -/

section IntendedDomainWitness

private lemma bregmanDist_sparseL1L2_one_fin_two_le
    {x xStar : EuclideanSpace ℝ (Fin 2)} (hx : xStar ∈ subdiff (sparseL1L2 1) x) :
    let xHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    bregmanDist (sparseL1L2 1) xStar x xHat ≤ (5 / 2) * ‖x - xHat‖ ^ 2 := by
  dsimp only
  let xHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hx_eq : x = EuclideanSpace.softThreshold 1 xStar := by
    have hg := gradient_fConj_eq_of_mem_subdiff zero_lt_one
      (strongConvexOn_sparseL1L2 (n := 2) zero_le_one) (continuous_sparseL1L2 1) hx
    rw [gradient_fConj_sparseL1L2 zero_le_one] at hg
    exact hg.symm
  have hx0 : x 0 = Real.softThreshold 1 (xStar 0) := by
    simpa only [EuclideanSpace.softThreshold_apply] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hx_eq
  have hx1 : x 1 = Real.softThreshold 1 (xStar 1) := by
    simpa only [EuclideanSpace.softThreshold_apply] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hx_eq
  have hcoord0 :
      (1 + 1 / 2 * (1 : ℝ) ^ 2) - (|x 0| + 1 / 2 * x 0 ^ 2) - xStar 0 * (1 - x 0) ≤
        (5 / 2) * (x 0 - 1) ^ 2 := by
    rw [hx0]
    rcases le_or_gt |xStar 0| 1 with h_le | h_gt
    · rw [Real.softThreshold_of_abs_le h_le]
      obtain ⟨hl, _⟩ := abs_le.mp h_le
      norm_num
      linarith
    · rcases lt_abs.mp h_gt with hp | hn
      · rw [Real.softThreshold_of_ge zero_le_one hp.le]
        rw [abs_of_nonneg (by linarith)]
        nlinarith [sq_nonneg (xStar 0 - 2)]
      · have hneg : xStar 0 ≤ -1 := by linarith
        rw [Real.softThreshold_of_le_neg zero_le_one hneg]
        rw [abs_of_nonpos (by linarith)]
        have hlt : xStar 0 < -1 := by linarith
        nlinarith [sq_nonneg (xStar 0)]
  have hcoord1 :
      (0 + 1 / 2 * (0 : ℝ) ^ 2) - (|x 1| + 1 / 2 * x 1 ^ 2) - xStar 1 * (0 - x 1) ≤
        (5 / 2) * (x 1 - 0) ^ 2 := by
    rw [hx1]
    rcases le_or_gt |xStar 1| 1 with h_le | h_gt
    · rw [Real.softThreshold_of_abs_le h_le]
      norm_num
    · rcases lt_abs.mp h_gt with hp | hn
      · rw [Real.softThreshold_of_ge zero_le_one hp.le, abs_of_nonneg (by linarith)]
        nlinarith [sq_nonneg (xStar 1 - 1)]
      · have hneg : xStar 1 ≤ -1 := by linarith
        rw [Real.softThreshold_of_le_neg zero_le_one hneg, abs_of_nonpos (by linarith)]
        nlinarith [sq_nonneg (xStar 1 + 1)]
  rw [bregmanDist_def, sparseL1L2_def, sparseL1L2_def, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply]
  simp only [Fin.sum_univ_two, one_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_one, abs_zero, RCLike.inner_apply,
    conj_trivial, WithLp.ofLp_sub, Pi.sub_apply]
  linarith

private lemma specMax_sq_witness_matrix_lt :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else 0)
      else if i = 1 then (if j = 0 then 0 else 2)
      else 1
    specMax A ^ 2 < frobNormSq A := by
  dsimp only
  let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0)
    else if i = 1 then (if j = 0 then 0 else 2)
    else 1
  have hfrob : frobNormSq A = 7 := by
    rw [frobNormSq_eq_sum_sq, Fin.sum_univ_three]
    simp only [Fin.sum_univ_two, A, Matrix.of_apply]
    norm_num
  have hlin_bd : ∀ v : EuclideanSpace ℝ (Fin 2), ‖A.toEuclideanLin v‖ ≤ Real.sqrt 6 * ‖v‖ := by
    intro v
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 6) (norm_nonneg v)),
      mul_pow, Real.sq_sqrt (by norm_num)]
    have hnorm_v : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hnorm_Av : ‖A.toEuclideanLin v‖ ^ 2 = 2 * v 0 ^ 2 + 2 * v 0 * v 1 + 5 * v 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, A, Matrix.of_apply]
      norm_num
      ring
    rw [hnorm_v, hnorm_Av]
    nlinarith [sq_nonneg (4 * v 0 - v 1)]
  have hspec_le : specMax A ≤ Real.sqrt 6 := by
    open scoped Matrix.Norms.L2Operator in
    rw [specMax_def, Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 6) fun v ↦ ?_
    simpa only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap'] using hlin_bd v
  have hspec_sq : specMax A ^ 2 ≤ 6 := by
    have h1 := pow_le_pow_left₀ (specMax_nonneg A) hspec_le 2
    rwa [Real.sq_sqrt (by norm_num)] at h1
  linarith

/-- Non-degenerate intended-domain joint satisfiability witness on a concrete `3 × 2` system
with sparse potential `f = sparseL1L2 1` (`λ = 1`), non-uniform noise `σ = ![1, 2, 3]`,
optimal noise-aware weights and probabilities, batch size `τ = 2`, and canonical
`Measure.infinitePi` stochastic process: verifies all standing assumptions, `1 < stableRank A`,
strict noise-constant improvement over uniform weighting, every convergence conclusion of
`aabk_convergence`, and batch-size monotonicity `aabk_mse_le_mono_noiseOpt` from `τ₁ = 1` to
`τ₂ = 2`. -/
theorem aabk_sparse_intended_domain_witness :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else 0)
      else if i = 1 then (if j = 0 then 0 else 2)
      else 1
    let xHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let b : EuclideanSpace ℝ (Fin 3) := A.toEuclideanLin xHat
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := sparseL1L2 1
    let σ : Fin 3 → ℝ := ![1, 2, 3]
    let α : ℝ := 1
    let τ : ℕ := 2
    let p : Fin 3 → ℝ := noiseOptProb A σ
    let w : Fin 3 → ℝ := noiseOptWeight A σ α
    let x₀Star : EuclideanSpace ℝ (Fin 2) := 0
    let x₀ : EuclideanSpace ℝ (Fin 2) := gradient (fConj f) x₀Star
    let θ : ℝ := 2 / 5
    let γ : ℝ := θ / frobNormSq A
    let C : ℝ := noiseConst p w A σ
    let U : ℝ := specMax (aabkMatrix A w α τ)
    let β₀ : ℝ := (τ : ℝ) * bregmanDist f x₀Star x₀ xHat / C
    let η : ℕ → ℝ := etaOpt α γ U β₀
    let β : ℕ → ℝ := betaSeq α γ U β₀
    let hp : ∀ i, 0 ≤ p i := (isCoupling_noiseOpt (m := 3) (n := 2) (A := A) (σ := σ) (α := α)
      (fun i h0 ↦ by
        fin_cases i
        · have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [A] at h
        · have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0; simp [A] at h
        · have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [A] at h)
      (fun i ↦ by fin_cases i <;> norm_num [σ]) zero_lt_one).prob_nonneg
    let hpsum : ∑ i : Fin 3, p i = 1 := (isCoupling_noiseOpt (m := 3) (n := 2) (A := A) (σ := σ)
      (α := α)
      (fun i h0 ↦ by
        fin_cases i
        · have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [A] at h
        · have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0; simp [A] at h
        · have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [A] at h)
      (fun i ↦ by fin_cases i <;> norm_num [σ]) zero_lt_one).sum_prob
    let μ := aabkProcessMeasure τ p hp hpsum
    let ℱ := aabkProcessFiltration 3 τ
    let I := aabkProcessIndex 3 τ
    let ε := aabkProcessNoise τ σ
    let xStar : ℕ → ((ℕ × Fin τ) → (Fin 3 × Bool)) → EuclideanSpace ℝ (Fin 2) := fun k ω ↦
      aabkDualIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k
    let x : ℕ → ((ℕ × Fin τ) → (Fin 3 × Bool)) → EuclideanSpace ℝ (Fin 2) := fun k ω ↦
      aabkPrimalIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k
    let Uub : ℕ → ℝ := aabkSpectralUpperBound A w α
    let D₀ : ℝ := bregmanDist f x₀Star x₀ xHat
    let ηub : ℕ → ℝ := etaOpt α γ (Uub τ) ((τ : ℝ) * D₀ / C)
    let xub : ℕ → ((ℕ × Fin τ) → (Fin 3 × Bool)) → EuclideanSpace ℝ (Fin 2) := fun t ω ↦
      aabkPrimalIter A b w f x₀Star (fun s j ↦ I s j ω) (fun s j ↦ ε s j ω) ηub t
    (∀ i, rowVec A i ≠ 0) ∧ ‖rowVec A 0‖ < ‖rowVec A 1‖ ∧ IsCoupling A p w 1 ∧
      1 < stableRank A ∧
      noiseConst p w A σ <
        noiseConst (fun i ↦ ‖rowVec A i‖ ^ 2 / frobNormSq A) (fun _ ↦ 1) A σ ∧
      StrongConvexOn Set.univ 1 f ∧ HasBregmanErrorBound A b f xHat θ ∧
      x₀Star ∈ LinearMap.range Aᵀ.toEuclideanLin ∧ x₀ ≠ xHat ∧
      AABKStepAssumptions μ ℱ p σ I ε ∧
      0 < C ∧ 0 < β₀ ∧
      (∀ k, ∫ ω, bregmanDist f (xStar k ω) (x k ω) xHat ∂μ ≤ (C / (τ : ℝ)) * β k) ∧
      (∀ k, ∫ ω, ‖x k ω - xHat‖ ^ 2 ∂μ ≤ (2 * C / (τ : ℝ)) * β k) ∧
      (∀ k, ∫ ω, ‖x k ω - xHat‖ ^ 2 ∂μ ≤ 2 * hSeq α γ U β₀
        (Matrix.diagonal w * Matrix.diagonal (fun i ↦ σ i ^ 2)).trace τ k / frobNormSq A) ∧
      Antitone β ∧ StrictAnti β ∧ Tendsto β atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ ω, ‖x k ω - xHat‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ ω, ‖x k ω - xHat‖ ∂μ) atTop (𝓝 0) ∧
      ∀ k, ∫ ω, ‖xub k ω - xHat‖ ^ 2 ∂μ ≤
        (2 * C / (1 : ℕ)) * betaSeq α γ (Uub 1) ((1 : ℕ) * D₀ / C) k := by
  dsimp only
  let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0)
    else if i = 1 then (if j = 0 then 0 else 2)
    else 1
  let xHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let b : EuclideanSpace ℝ (Fin 3) := A.toEuclideanLin xHat
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := sparseL1L2 1
  let σ : Fin 3 → ℝ := ![1, 2, 3]
  have hrow : ∀ i : Fin 3, rowVec A i ≠ 0 := fun i h0 ↦ by
    fin_cases i
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
      simp [A] at h0
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
      simp [A] at h0
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
      simp [A] at h0
  have hσ : ∀ i : Fin 3, 0 < σ i := fun i ↦ by fin_cases i <;> norm_num [σ]
  have hn0 : ‖rowVec A 0‖ = 1 := by
    have hsq : ‖rowVec A 0‖ ^ 2 = 1 ^ 2 := by
      rw [norm_rowVec_sq, Fin.sum_univ_two]; simp [A]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hn1 : ‖rowVec A 1‖ = 2 := by
    have hsq : ‖rowVec A 1‖ ^ 2 = 2 ^ 2 := by
      rw [norm_rowVec_sq, Fin.sum_univ_two]; simp [A]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_two).mp hsq
  have hn2_sq : ‖rowVec A 2‖ ^ 2 = 2 := by
    rw [norm_rowVec_sq, Fin.sum_univ_two]; simp [A]; norm_num
  have hnorms_lt : ‖rowVec A 0‖ < ‖rowVec A 1‖ := by linarith
  have hcoup : IsCoupling A (noiseOptProb A σ) (noiseOptWeight A σ 1) 1 :=
    isCoupling_noiseOpt hrow hσ zero_lt_one
  have hA_ne : A ≠ 0 := ne_zero_of_forall_rowVec_ne_zero hrow
  have hsr : 1 < stableRank A := by
    rw [stableRank_def, one_lt_div (sq_pos_of_pos (specMax_pos hA_ne))]
    exact specMax_sq_witness_matrix_lt
  have hnoise_lt : noiseConst (noiseOptProb A σ) (noiseOptWeight A σ 1) A σ <
      noiseConst (fun i ↦ ‖rowVec A i‖ ^ 2 / frobNormSq A) (fun _ ↦ 1) A σ := by
    have hle := noiseConst_noiseOpt_le_uniform hrow (fun i ↦ (hσ i).le) 1
    refine hle.lt_of_ne fun heq ↦ ?_
    obtain ⟨c, _, hc⟩ := (noiseConst_noiseOpt_eq_uniform_iff hrow (fun i ↦ (hσ i).le)
      zero_lt_one).mp heq
    have hc0 : c = 1 := by
      have h0 := hc 0
      rw [hn0, mul_one] at h0
      simpa [σ] using h0.symm
    have h2 := hc 2
    rw [hc0, one_mul] at h2
    have h2_sq : (σ 2) ^ 2 = ‖rowVec A 2‖ ^ 2 := congrArg (· ^ 2) h2
    rw [hn2_sq] at h2_sq
    norm_num [σ] at h2_sq
  have hf : StrongConvexOn Set.univ 1 f := strongConvexOn_sparseL1L2 (n := 2) zero_le_one
  have heb : HasBregmanErrorBound A b f xHat (2 / 5) := by
    refine ⟨by norm_num, fun x xStar hx _ ↦ ?_⟩
    have hD := bregmanDist_sparseL1L2_one_fin_two_le hx
    have hnorm_le : ‖x - xHat‖ ^ 2 ≤ ‖A.toEuclideanLin x - b‖ ^ 2 := by
      have hxHat_lin : b = A.toEuclideanLin xHat := rfl
      rw [hxHat_lin, ← map_sub, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_three]
      simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, Matrix.of_apply]
      norm_num
      nlinarith [sq_nonneg ((x - xHat) 0 + (x - xHat) 1)]
    linarith
  have hx₀Star : (0 : EuclideanSpace ℝ (Fin 2)) ∈ LinearMap.range Aᵀ.toEuclideanLin :=
    Submodule.zero_mem _
  have hx₀_eq : gradient (fConj f) 0 = 0 := by
    rw [gradient_fConj_sparseL1L2 zero_le_one, EuclideanSpace.softThreshold_zero_right_of_nonneg
      zero_le_one]
  have hx₀_ne : gradient (fConj f) 0 ≠ xHat := by
    intro h0
    rw [hx₀_eq] at h0
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [xHat] at h00
  have hstep := mkAABKStepAssumptions (τ := 2) (noiseOptProb A σ) σ hcoup.prob_nonneg hcoup.sum_prob
  have hconv := aabk_convergence (by omega : 0 < 2) hcoup hrow ⟨0, hσ 0⟩ hf rfl heb hx₀Star hstep
  obtain ⟨hC, _, hβ₀_pos, hbreg, hmse, hmse_h, hant, hstrict, hβ_lim, hmse_lim, hl1_lim⟩ := hconv
  have hmono : ∀ k, _ ≤ _ := fun k ↦ aabk_mse_le_mono_noiseOpt (τ₁ := 1) (τ₂ := 2) (by omega)
    (by omega) hrow hσ zero_lt_one hf rfl heb hx₀Star hstep k
  exact ⟨hrow, hnorms_lt, hcoup, hsr, hnoise_lt, hf, heb, hx₀Star, hx₀_ne, hstep, hC,
    hβ₀_pos hx₀_ne, hbreg, hmse, hmse_h, hant, hstrict hx₀_ne, hβ_lim, hmse_lim, hl1_lim, hmono⟩

end IntendedDomainWitness

/-! ### 3. Formalization-Note Counterexamples on Genuine Carriers -/

section ErrataCounterexamples

private lemma finOne_row_ne_zero :
    ∀ i : Fin 1, rowVec (1 : Matrix (Fin 1) (Fin 1) ℝ) i ≠ 0 := fun i h0 ↦ by
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
  fin_cases i
  simp at hi

private lemma finOne_frobNormSq :
    frobNormSq (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
  rw [frobNormSq_eq_sum_sq]
  simp

private lemma finOne_specMax_aabkMatrix :
    specMax (aabkMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1) 1 1) = 1 / 2 := by
  rw [specMax_aabkMatrix_uniform one_pos zero_le_one one_ne_zero]
  norm_num

private lemma finOne_errorBound_one :
    HasBregmanErrorBound (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (sparseL1L2 0) 0 1 := by
  refine ⟨zero_lt_one, fun x xStar hx hmem ↦ ?_⟩
  have h2 := (hasBregmanErrorBound_one_half_norm_sq (0 : EuclideanSpace ℝ (Fin 1))).bound hx hmem
  have hnn : 0 ≤ bregmanDist (sparseL1L2 0) xStar x 0 := bregmanDist_nonneg hx 0
  linarith

private lemma bregmanDist_sparseL1L2_zero {n : ℕ} (xStar : EuclideanSpace ℝ (Fin n)) :
    bregmanDist (sparseL1L2 0) xStar (gradient (fConj (sparseL1L2 0)) xStar) 0 =
      (1 / 2) * ‖xStar‖ ^ 2 := by
  rw [gradient_fConj_sparseL1L2 le_rfl, EuclideanSpace.softThreshold_zero_left,
    bregmanDist_def, sparseL1L2_zero, sparseL1L2_def, zero_sub, zero_sub, inner_neg_right,
    real_inner_self_eq_norm_sq]
  ring

/-- Counterexample to equality in the Lambert-$W_0$ formula of `\label{cor:asymp}` (line 427):
on a `1 × 1` system satisfying all standing assumptions (`θ = 1`, `α = 1`, `τ = 1`,
`σ = ![1]`, `β₀ = 1`), `h(1) = 3 / 4 < lambertHBound ... 1`, so `h(1) ≠ lambertHBound ... 1`. -/
theorem erratum_corAsymp_lambert_equality_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 1) := 0
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := sparseL1L2 0
    let xHat : EuclideanSpace ℝ (Fin 1) := 0
    let α : ℝ := 1
    let τ : ℕ := 1
    let w : Fin 1 → ℝ := ![1]
    let p : Fin 1 → ℝ := ![1]
    let σ : Fin 1 → ℝ := ![1]
    let θ : ℝ := 1
    let γ : ℝ := θ / frobNormSq A
    let x₀Star : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![Real.sqrt 2]
    let x₀ : EuclideanSpace ℝ (Fin 1) := gradient (fConj f) x₀Star
    let C : ℝ := noiseConst p w A σ
    let U : ℝ := specMax (aabkMatrix A w α τ)
    let β₀ : ℝ := (τ : ℝ) * bregmanDist f x₀Star x₀ xHat / C
    let trWSigma : ℝ := (Matrix.diagonal w * Matrix.diagonal (fun i ↦ σ i ^ 2)).trace
    (∀ i, rowVec A i ≠ 0) ∧ (∀ i, 0 < σ i) ∧ IsCoupling A p w α ∧
      StrongConvexOn Set.univ 1 f ∧ A.toEuclideanLin xHat = b ∧
      HasBregmanErrorBound A b f xHat θ ∧
      x₀Star ∈ LinearMap.range Aᵀ.toEuclideanLin ∧
      γ = 1 ∧ U = 1 / 2 ∧ β₀ = 1 ∧ trWSigma = 1 ∧
      hSeq 1 1 (1 / 2) 1 1 1 1 = 3 / 4 ∧
      hSeq 1 1 (1 / 2) 1 1 1 1 < lambertHBound 1 1 (1 / 2) 1 1 1 1 ∧
      hSeq 1 1 (1 / 2) 1 1 1 1 ≠ lambertHBound 1 1 (1 / 2) 1 1 1 1 := by
  dsimp only
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := sparseL1L2 0
  let w : Fin 1 → ℝ := ![1]
  let p : Fin 1 → ℝ := ![1]
  let σ : Fin 1 → ℝ := ![1]
  let x₀Star : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![Real.sqrt 2]
  have hw_eq : w = fun _ ↦ 1 := by ext i; fin_cases i; rfl
  have hp_eq : p = fun i ↦ ‖rowVec A i‖ ^ 2 / frobNormSq A := by
    ext i; fin_cases i
    rw [finOne_frobNormSq, norm_rowVec_sq]
    simp [p, A]
  have hcoup : IsCoupling A p w 1 := by
    rw [hw_eq, hp_eq]
    exact isCoupling_uniform finOne_row_ne_zero zero_lt_one
  have hU : specMax (aabkMatrix A w 1 1) = 1 / 2 := by
    rw [hw_eq]; exact finOne_specMax_aabkMatrix
  have hC : noiseConst p w A σ = 1 := by
    rw [noiseConst_def, Fin.sum_univ_one, norm_rowVec_sq]
    simp [p, w, σ, A]
  have hD₀ : bregmanDist f x₀Star (gradient (fConj f) x₀Star) 0 = 1 := by
    rw [bregmanDist_sparseL1L2_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    simp [x₀Star, Real.sq_sqrt zero_le_two]
  have hβ₀ : ((1 : ℕ) : ℝ) * bregmanDist f x₀Star (gradient (fConj f) x₀Star) 0 /
      noiseConst p w A σ = 1 := by
    rw [hD₀, hC]; norm_num
  have htr : (Matrix.diagonal w * Matrix.diagonal (fun i ↦ σ i ^ 2)).trace = 1 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_one]
    simp [w, σ]
  have h_eq : hSeq 1 1 (1 / 2) 1 1 1 1 = 3 / 4 := by
    rw [hSeq_def, betaSeq_succ, betaSeq_zero]
    norm_num
  have h_lt : hSeq 1 1 (1 / 2) 1 1 1 1 < lambertHBound 1 1 (1 / 2) 1 1 1 1 := by
    have hlt := betaSeq_lt_lambertBetaBound_of_pos zero_lt_one zero_lt_one
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) zero_lt_one (k := 1) one_pos
    rw [hSeq_def, lambertHBound_def]
    rw [lambertBetaBound_def] at hlt
    simpa only [one_mul, Nat.cast_one, div_one] using hlt
  refine ⟨finOne_row_ne_zero, fun i ↦ by fin_cases i; exact zero_lt_one, hcoup,
    strongConvexOn_sparseL1L2 le_rfl, map_zero _, finOne_errorBound_one,
    ⟨x₀Star, by ext i; fin_cases i; simp [x₀Star, Matrix.toEuclideanLin]⟩,
    by rw [finOne_frobNormSq]; norm_num, hU, hβ₀, htr, h_eq, h_lt, h_lt.ne⟩

/-- Counterexample to the vanishing-noise exponential leading term in `\label{cor:asymp}`(1)
(lines 433–438) and Appendix E (lines 1453, 1477): with `α = 1, γ = 1, U = 1/2, frobSq = 1,
D₀ = 1, τ = 1`, `hVanishing ... δ 1 → 1 / 2 < Real.exp (-1 / 2)` as `δ → 0^+`, so
`hVanishing ... δ 1 - 1 * Real.exp (-1 * 1 * 1 / (4 * (1 / 2))) * 1` does not tend to `0`. -/
theorem erratum_corAsymp_vanishing_exp_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    HasBregmanErrorBound A 0 (sparseL1L2 0) 0 1 ∧
      frobNormSq A = 1 ∧
      specMax (aabkMatrix A (fun _ ↦ 1) 1 1) = 1 / 2 ∧
      ¬ Tendsto (fun δ ↦ hVanishing 1 1 (1 / 2) 1 1 1 δ 1 -
          1 * Real.exp (-1 * 1 * 1 / (4 * (1 / 2))) * 1) (𝓝[>] 0) (𝓝 0) := by
  dsimp only
  refine ⟨finOne_errorBound_one, finOne_frobNormSq, finOne_specMax_aabkMatrix, fun hlim ↦ ?_⟩
  have hexact := tendsto_hVanishing zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) zero_lt_one zero_lt_one one_pos 1
  have hsub : Tendsto (fun δ ↦ hVanishing 1 1 (1 / 2) 1 1 1 δ 1 -
      1 * Real.exp (-1 * 1 * 1 / (4 * (1 / 2))) * 1) (𝓝[>] 0)
      (𝓝 (1 * (1 - 1 * 1 / (4 * (1 / 2))) ^ 1 * 1 -
        1 * Real.exp (-1 * 1 * 1 / (4 * (1 / 2))) * 1)) :=
    hexact.sub_const _
  have heq := tendsto_nhds_unique hsub hlim
  have h_exp : 1 / 2 < Real.exp (-1 / 2 : ℝ) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
  have heq' : (1 / 2 : ℝ) = Real.exp (-1 / 2 : ℝ) := by
    linarith [show 1 * (1 - 1 * 1 / (4 * (1 / 2))) ^ (1 : ℕ) * 1 = (1 / 2 : ℝ) by norm_num,
      show 1 * Real.exp (-1 * 1 * 1 / (4 * (1 / 2))) * 1 = Real.exp (-1 / 2 : ℝ) by ring_nf]
  linarith

/-- Counterexample to the unconditional vanishing-noise step-size limit `\eta_k → 1 / (2 U)` in
`\label{cor:asymp}`(1) (line 439): at the boundary `θ = 2` (`α = 1, γ = 2, U = 1 / 2`, so
`α * γ = 4 * U`), `etaOpt 1 2 (1/2) (1 / δ) 1 → 1 / 2 ≠ 1 = 1 / (2 * (1 / 2))` as `δ → 0^+`. -/
theorem erratum_corAsymp_boundary_eta_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    HasBregmanErrorBound A 0 (sparseL1L2 0) 0 2 ∧
      frobNormSq A = 1 ∧
      specMax (aabkMatrix A (fun _ ↦ 1) 1 1) = 1 / 2 ∧
      Tendsto (fun δ ↦ etaOpt 1 2 (1 / 2) (1 / δ) 1) (𝓝[>] 0) (𝓝 (1 / 2)) ∧
      ¬ Tendsto (fun δ ↦ etaOpt 1 2 (1 / 2) (1 / δ) 1) (𝓝[>] 0) (𝓝 (1 / (2 * (1 / 2)))) := by
  dsimp only
  have hlim := tendsto_etaOpt_vanishing_boundary zero_lt_one (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) zero_lt_one zero_lt_one one_pos 1
  have hlim' : Tendsto (fun δ ↦ etaOpt 1 2 (1 / 2) (1 / δ) 1) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    simpa only [Nat.cast_one, mul_one, one_mul, show 1 / (2 * (1 / 2 : ℝ) * ((1 : ℝ) + 1)) = 1 / 2
      by norm_num] using hlim
  refine ⟨hasBregmanErrorBound_one_half_norm_sq 0, finOne_frobNormSq, finOne_specMax_aabkMatrix,
    hlim', fun hbad ↦ ?_⟩
  have heq := tendsto_nhds_unique hlim' hbad
  norm_num at heq

/-- Counterexample to Appendix E's "Else" branch assumption (lines 1498–1501): on the `2 × 1`
matrix with row norms `1` and `2`, `σ = ![1, 1]`, `α = 1`, the admissible coupling
`p = ![1/2, 1/2]`, `w = ![2/5, 8/5]` satisfies `IsCoupling A p w 1` and `w ≠ fun _ ↦ 1`, yet
`\mathrm{Tr}(W Σ) = 2 ≠ 9 / 5 = α (∑ σ_i ‖a_i‖)^2 / ‖A‖_F^2`. -/
theorem erratum_appE_else_branch_counterexample :
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 2
    let σ : Fin 2 → ℝ := ![1, 1]
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let w : Fin 2 → ℝ := ![2 / 5, 8 / 5]
    (∀ i, rowVec A i ≠ 0) ∧ (∀ i, 0 < σ i) ∧ IsCoupling A p w 1 ∧ w ≠ (fun _ ↦ 1) ∧
      (Matrix.diagonal w * Matrix.diagonal (fun i ↦ σ i ^ 2)).trace = 2 ∧
      1 * (∑ i : Fin 2, σ i * ‖rowVec A i‖) ^ 2 / frobNormSq A = 9 / 5 ∧
      (Matrix.diagonal w * Matrix.diagonal (fun i ↦ σ i ^ 2)).trace ≠
        1 * (∑ i : Fin 2, σ i * ‖rowVec A i‖) ^ 2 / frobNormSq A := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 2
  let σ : Fin 2 → ℝ := ![1, 1]
  let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let w : Fin 2 → ℝ := ![2 / 5, 8 / 5]
  have hrow : ∀ i : Fin 2, rowVec A i ≠ 0 := fun i h0 ↦ by
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    fin_cases i <;> simp [A] at hi
  have hn0 : ‖rowVec A 0‖ = 1 := by
    have hsq : ‖rowVec A 0‖ ^ 2 = 1 ^ 2 := by rw [norm_rowVec_sq]; simp [A]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hn1 : ‖rowVec A 1‖ = 2 := by
    have hsq : ‖rowVec A 1‖ ^ 2 = 2 ^ 2 := by rw [norm_rowVec_sq]; simp [A]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_two).mp hsq
  have hfrob : frobNormSq A = 5 := by
    rw [frobNormSq_def, Fin.sum_univ_two, hn0, hn1]; norm_num
  have hcoup : IsCoupling A p w 1 := by
    refine ⟨zero_lt_one, fun i ↦ by fin_cases i <;> norm_num [p],
      by simp [Fin.sum_univ_two, p]; norm_num,
      fun i ↦ by fin_cases i <;> norm_num [w], fun i ↦ ?_⟩
    fin_cases i <;> dsimp
    · rw [hfrob, show ‖rowVec A 0‖ ^ 2 = 1 by rw [hn0]; norm_num]; norm_num [p, w]
    · rw [hfrob, show ‖rowVec A 1‖ ^ 2 = 4 by rw [hn1]; norm_num]; norm_num [p, w]
  have hw_ne : w ≠ fun _ ↦ 1 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [w] at h0
  have htr : (Matrix.diagonal w * Matrix.diagonal (fun i ↦ σ i ^ 2)).trace = 2 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]
    norm_num [w, σ]
  have hopt_expr : 1 * (∑ i : Fin 2, σ i * ‖rowVec A i‖) ^ 2 / frobNormSq A = 9 / 5 := by
    rw [Fin.sum_univ_two, hn0, hn1, hfrob]
    norm_num [σ]
  refine ⟨hrow, fun i ↦ by fin_cases i <;> norm_num [σ], hcoup, hw_ne, htr, hopt_expr, ?_⟩
  rw [htr, hopt_expr]; norm_num

/-- Counterexample showing step-size admissibility `η_k ≤ 1 / σ_{\max}(T)` is essential in
`\label{lem:descent}` (lines 602–610): on a `1 × 1` system satisfying all standing assumptions
with `θ = 1, α = 1, τ = 1, x₀Star = ![1]` and `η_0 = 3 > 2 = 1 / σ_{\max}(T)`, the expected
Bregman distance at `k = 1` equals `26 / 4`, strictly exceeding the lemma's RHS `23 / 4`. -/
theorem erratum_lemDescent_inadmissible_step_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 1) := 0
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := sparseL1L2 0
    let xHat : EuclideanSpace ℝ (Fin 1) := 0
    let θ : ℝ := 1
    let α : ℝ := 1
    let τ : ℕ := 1
    let p : Fin 1 → ℝ := ![1]
    let w : Fin 1 → ℝ := ![1]
    let σ : Fin 1 → ℝ := ![1]
    let x₀Star : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let η : ℕ → ℝ := fun _ ↦ 3
    let hp : ∀ i, 0 ≤ p i := fun i ↦ by fin_cases i; norm_num [p]
    let hpsum : ∑ i : Fin 1, p i = 1 := by simp [p]
    let μ := aabkProcessMeasure τ p hp hpsum
    let ℱ := aabkProcessFiltration 1 τ
    let I := aabkProcessIndex 1 τ
    let ε := aabkProcessNoise τ σ
    let xStar : ℕ → ((ℕ × Fin τ) → (Fin 1 × Bool)) → EuclideanSpace ℝ (Fin 1) := fun k ω ↦
      aabkDualIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k
    let x : ℕ → ((ℕ × Fin τ) → (Fin 1 × Bool)) → EuclideanSpace ℝ (Fin 1) := fun k ω ↦
      aabkPrimalIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k
    let T := aabkMatrix A w α τ
    (∀ i, rowVec A i ≠ 0) ∧ (∀ i, 0 < σ i) ∧ IsCoupling A p w α ∧
      HasBregmanErrorBound A b f xHat θ ∧ x₀Star ∈ LinearMap.range Aᵀ.toEuclideanLin ∧
      AABKStepAssumptions μ ℱ p σ I ε ∧
      1 / specMax T < η 0 ∧
      (1 - (θ / frobNormSq A) * α * η 0 * (1 - η 0 * specMax T)) *
          (∫ ω, bregmanDist f (xStar 0 ω) (x 0 ω) xHat ∂μ) +
        (η 0 ^ 2 / (2 * (τ : ℝ))) * noiseConst p w A σ = 23 / 4 ∧
      ∫ ω, bregmanDist f (xStar 1 ω) (x 1 ω) xHat ∂μ = 26 / 4 ∧
      (1 - (θ / frobNormSq A) * α * η 0 * (1 - η 0 * specMax T)) *
          (∫ ω, bregmanDist f (xStar 0 ω) (x 0 ω) xHat ∂μ) +
        (η 0 ^ 2 / (2 * (τ : ℝ))) * noiseConst p w A σ <
        ∫ ω, bregmanDist f (xStar 1 ω) (x 1 ω) xHat ∂μ := by
  dsimp only
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let b : EuclideanSpace ℝ (Fin 1) := 0
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := sparseL1L2 0
  let xHat : EuclideanSpace ℝ (Fin 1) := 0
  let p : Fin 1 → ℝ := ![1]
  let w : Fin 1 → ℝ := ![1]
  let σ : Fin 1 → ℝ := ![1]
  let x₀Star : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let η : ℕ → ℝ := fun _ ↦ 3
  have hw_eq : w = fun _ ↦ 1 := by ext i; fin_cases i; rfl
  have hp_eq : p = fun i ↦ ‖rowVec A i‖ ^ 2 / frobNormSq A := by
    ext i; fin_cases i; rw [finOne_frobNormSq, norm_rowVec_sq]; simp [p, A]
  have hcoup : IsCoupling A p w 1 := by
    rw [hw_eq, hp_eq]; exact isCoupling_uniform finOne_row_ne_zero zero_lt_one
  have hT : specMax (aabkMatrix A w 1 1) = 1 / 2 := by
    rw [hw_eq]; exact finOne_specMax_aabkMatrix
  have hC : noiseConst p w A σ = 1 := by
    rw [noiseConst_def, Fin.sum_univ_one, norm_rowVec_sq]; simp [p, w, σ, A]
  let hp : ∀ i, 0 ≤ p i := hcoup.prob_nonneg
  let hpsum : ∑ i : Fin 1, p i = 1 := hcoup.sum_prob
  let μ := aabkProcessMeasure 1 p hp hpsum
  have hstep := mkAABKStepAssumptions (τ := 1) p σ hp hpsum
  have hD0_val : bregmanDist f x₀Star (gradient (fConj f) x₀Star) 0 = 1 / 2 := by
    rw [bregmanDist_sparseL1L2_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    simp [x₀Star]
  have hint0 : ∫ ω, bregmanDist f
      (aabkDualIter A b w f x₀Star (fun t j ↦ aabkProcessIndex 1 1 t j ω)
        (fun t j ↦ aabkProcessNoise 1 σ t j ω) η 0)
      (aabkPrimalIter A b w f x₀Star (fun t j ↦ aabkProcessIndex 1 1 t j ω)
        (fun t j ↦ aabkProcessNoise 1 σ t j ω) η 0) xHat ∂μ = 1 / 2 := by
    simp only [aabkDualIter_zero, aabkPrimalIter_zero, integral_const, probReal_univ, one_smul]
    exact hD0_val
  have hrhs : (1 - (1 / frobNormSq A) * 1 * η 0 * (1 - η 0 * specMax (aabkMatrix A w 1 1))) *
      (∫ ω, bregmanDist f
        (aabkDualIter A b w f x₀Star (fun t j ↦ aabkProcessIndex 1 1 t j ω)
          (fun t j ↦ aabkProcessNoise 1 σ t j ω) η 0)
        (aabkPrimalIter A b w f x₀Star (fun t j ↦ aabkProcessIndex 1 1 t j ω)
          (fun t j ↦ aabkProcessNoise 1 σ t j ω) η 0) xHat ∂μ) +
      (η 0 ^ 2 / (2 * (1 : ℕ))) * noiseConst p w A σ = 23 / 4 := by
    rw [hint0, finOne_frobNormSq, hT, hC]
    norm_num [η]
  have hx1_pt : ∀ ω : (ℕ × Fin 1) → (Fin 1 × Bool),
      bregmanDist f
        (aabkDualIter A b w f x₀Star (fun t j ↦ aabkProcessIndex 1 1 t j ω)
          (fun t j ↦ aabkProcessNoise 1 σ t j ω) η 1)
        (aabkPrimalIter A b w f x₀Star (fun t j ↦ aabkProcessIndex 1 1 t j ω)
          (fun t j ↦ aabkProcessNoise 1 σ t j ω) η 1) xHat =
        1 / 2 + ((fun ω' : (ℕ × Fin 1) → (Fin 1 × Bool) ↦ (ω' (0, 0)).2) ⁻¹' {false}).indicator
          (fun _ ↦ (12 : ℝ)) ω := fun ω ↦ by
    rw [aabkPrimalIter_succ, bregmanDist_sparseL1L2_zero, aabkDualIter_succ, aabkDualIter_zero,
      aabkPrimalIter_zero, gradient_fConj_sparseL1L2 le_rfl, EuclideanSpace.softThreshold_zero_left,
      aabkStepDir_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    have hidx0 : aabkProcessIndex 1 1 0 0 ω = 0 := Fin.eq_zero _
    have hn_sq : ‖rowVec A 0‖ ^ 2 = 1 := by rw [norm_rowVec_sq]; simp [A]
    have h_inner : ⟪rowVec A 0, x₀Star⟫_ℝ = 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [rowVec_apply, x₀Star, A]
    simp only [Fin.sum_univ_one, hidx0, hn_sq, h_inner, aabkProcessNoise_apply,
      Nat.cast_one, inv_one, one_smul, div_one]
    cases hb : (ω (0, 0)).2 <;> simp [hb, Set.indicator, σ, w, b, x₀Star, A, η]; norm_num
  have hint1 : ∫ ω, bregmanDist f
      (aabkDualIter A b w f x₀Star (fun t j ↦ aabkProcessIndex 1 1 t j ω)
        (fun t j ↦ aabkProcessNoise 1 σ t j ω) η 1)
      (aabkPrimalIter A b w f x₀Star (fun t j ↦ aabkProcessIndex 1 1 t j ω)
        (fun t j ↦ aabkProcessNoise 1 σ t j ω) η 1) xHat ∂μ = 26 / 4 := by
    simp_rw [hx1_pt]
    have hb_meas : Measurable (fun ω' : (ℕ × Fin 1) → (Fin 1 × Bool) ↦ (ω' (0, 0)).2) :=
      measurable_snd.comp (measurable_pi_apply (0, 0))
    rw [integral_add (integrable_const _)
        ((integrable_const (12 : ℝ)).indicator (hb_meas (measurableSet_singleton false))),
      integral_const, probReal_univ, one_smul,
      integral_indicator_const (12 : ℝ) (hb_meas (measurableSet_singleton false)),
      measureReal_def, aabkProcessMeasure_eval_snd p hp hpsum 0 0 false,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  refine ⟨finOne_row_ne_zero, fun i ↦ by fin_cases i; exact zero_lt_one, hcoup,
    finOne_errorBound_one, ⟨x₀Star, by ext i; fin_cases i; simp [x₀Star, Matrix.toEuclideanLin]⟩,
    hstep, ?_, hrhs, hint1, ?_⟩
  · rw [hT]; norm_num [η]
  · rw [hrhs, hint1]; norm_num

/-- Counterexample showing dual initialization `x₀Star ∈ LinearMap.range Aᵀ.toEuclideanLin` is
essential in both `\label{lem:descent}` (lines 602–610) and `\label{thm:main}` (lines 322–336):
on `m = 1, n = 2`, `A = Matrix.of ![![1, 0]]`, `f = sparseL1L2 0`, `θ = 2`, `α = 1`, `τ = 1`,
`x₀Star = (0, 1) ∉ range Aᵀ`, and admissible step `η = fun _ ↦ 1 ≤ 2 = 1 / σ_{\max}(T)`,
the expected Bregman distance at `k = 1` strictly exceeds `lem:descent`'s RHS `0 + 1/2 = 1/2`,
and `1 ≤ ‖x_k(ω) - xHat‖^2` pointwise for all `k, ω`, preventing `E[‖x_k - xHat‖^2] → 0`. -/
theorem erratum_lemDescent_outside_range_counterexample :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let b : EuclideanSpace ℝ (Fin 1) := 0
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := sparseL1L2 0
    let xHat : EuclideanSpace ℝ (Fin 2) := 0
    let θ : ℝ := 2
    let α : ℝ := 1
    let τ : ℕ := 1
    let p : Fin 1 → ℝ := ![1]
    let w : Fin 1 → ℝ := ![1]
    let σ : Fin 1 → ℝ := ![1]
    let x₀Star : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let η : ℕ → ℝ := fun _ ↦ 1
    let hp : ∀ i, 0 ≤ p i := fun i ↦ by fin_cases i; norm_num [p]
    let hpsum : ∑ i : Fin 1, p i = 1 := by simp [p]
    let μ := aabkProcessMeasure τ p hp hpsum
    let ℱ := aabkProcessFiltration 1 τ
    let I := aabkProcessIndex 1 τ
    let ε := aabkProcessNoise τ σ
    let xStar : ℕ → ((ℕ × Fin τ) → (Fin 1 × Bool)) → EuclideanSpace ℝ (Fin 2) := fun k ω ↦
      aabkDualIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k
    let x : ℕ → ((ℕ × Fin τ) → (Fin 1 × Bool)) → EuclideanSpace ℝ (Fin 2) := fun k ω ↦
      aabkPrimalIter A b w f x₀Star (fun t j ↦ I t j ω) (fun t j ↦ ε t j ω) η k
    let T := aabkMatrix A w α τ
    (∀ i, rowVec A i ≠ 0) ∧ (∀ i, 0 < σ i) ∧ IsCoupling A p w α ∧
      HasBregmanErrorBound A b f xHat θ ∧ x₀Star ∉ LinearMap.range Aᵀ.toEuclideanLin ∧
      AABKStepAssumptions μ ℱ p σ I ε ∧ η 0 ≤ 1 / specMax T ∧
      (1 - (θ / frobNormSq A) * α * η 0 * (1 - η 0 * specMax T)) *
          (∫ ω, bregmanDist f (xStar 0 ω) (x 0 ω) xHat ∂μ) +
        (η 0 ^ 2 / (2 * (τ : ℝ))) * noiseConst p w A σ = 1 / 2 ∧
      1 / 2 < ∫ ω, bregmanDist f (xStar 1 ω) (x 1 ω) xHat ∂μ ∧
      (∀ k ω, 1 ≤ ‖x k ω - xHat‖ ^ 2) ∧
      ¬ Tendsto (fun k ↦ ∫ ω, ‖x k ω - xHat‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  dsimp only
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let b : EuclideanSpace ℝ (Fin 1) := 0
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := sparseL1L2 0
  let xHat : EuclideanSpace ℝ (Fin 2) := 0
  let p : Fin 1 → ℝ := ![1]
  let w : Fin 1 → ℝ := ![1]
  let σ : Fin 1 → ℝ := ![1]
  let x₀Star : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let η : ℕ → ℝ := fun _ ↦ 1
  have hrow : ∀ i : Fin 1, rowVec A i ≠ 0 := fun i h0 ↦ by
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    fin_cases i; simp [A] at hi
  have hfrob : frobNormSq A = 1 := by
    rw [frobNormSq_eq_sum_sq, Fin.sum_univ_one, Fin.sum_univ_two]; simp [A]
  have hw_eq : w = fun _ ↦ 1 := by ext i; fin_cases i; rfl
  have hp_eq : p = fun i ↦ ‖rowVec A i‖ ^ 2 / frobNormSq A := by
    ext i; fin_cases i; rw [hfrob, norm_rowVec_sq, Fin.sum_univ_two]; simp [p, A]
  have hcoup : IsCoupling A p w 1 := by
    rw [hw_eq, hp_eq]; exact isCoupling_uniform hrow zero_lt_one
  have hA_ne : A ≠ 0 := ne_zero_of_forall_rowVec_ne_zero hrow
  have hT : specMax (aabkMatrix A w 1 1) = 1 / 2 := by
    rw [hw_eq, specMax_aabkMatrix_uniform one_pos zero_le_one hA_ne]; norm_num
  have hC : noiseConst p w A σ = 1 := by
    rw [noiseConst_def, Fin.sum_univ_one, norm_rowVec_sq, Fin.sum_univ_two]; simp [p, w, σ, A]
  have heb : HasBregmanErrorBound A b f xHat 2 := by
    refine ⟨zero_lt_two, fun x xStar hx hmem ↦ ?_⟩
    have hx_eq : x = xStar := by
      have hg := gradient_fConj_eq_of_mem_subdiff zero_lt_one
        (strongConvexOn_sparseL1L2 (n := 2) le_rfl) (continuous_sparseL1L2 0) hx
      rw [gradient_fConj_sparseL1L2 le_rfl, EuclideanSpace.softThreshold_zero_left] at hg
      exact hg.symm
    obtain ⟨z, hz⟩ := hmem
    have hx1 : x 1 = 0 := by
      rw [hx_eq, ← hz]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, A]
    dsimp only [f, xHat]
    rw [← hx_eq, bregmanDist_def, sparseL1L2_def, sparseL1L2_def, zero_sub,
      inner_neg_right, real_inner_self_eq_norm_sq]
    simp_rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_one]
    simp only [zero_mul, zero_add, hx1, sq, mul_zero, add_zero, sub_zero, b,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, A, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_mul,
      WithLp.ofLp_zero, Pi.zero_apply, abs_zero]
    norm_num
    linarith
  have hx₀_out : x₀Star ∉ LinearMap.range Aᵀ.toEuclideanLin := by
    rintro ⟨z, hz⟩
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hz
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, A, x₀Star] at h1
  let hp : ∀ i, 0 ≤ p i := hcoup.prob_nonneg
  let hpsum : ∑ i : Fin 1, p i = 1 := hcoup.sum_prob
  let μ := aabkProcessMeasure 1 p hp hpsum
  have hstep := mkAABKStepAssumptions (τ := 1) p σ hp hpsum
  have hrhs : (1 - (2 / frobNormSq A) * 1 * η 0 * (1 - η 0 * specMax (aabkMatrix A w 1 1))) *
      (∫ ω, bregmanDist f
        (aabkDualIter A b w f x₀Star (fun t j ↦ aabkProcessIndex 1 1 t j ω)
          (fun t j ↦ aabkProcessNoise 1 σ t j ω) η 0)
        (aabkPrimalIter A b w f x₀Star (fun t j ↦ aabkProcessIndex 1 1 t j ω)
          (fun t j ↦ aabkProcessNoise 1 σ t j ω) η 0) xHat ∂μ) +
      (η 0 ^ 2 / (2 * (1 : ℕ))) * noiseConst p w A σ = 1 / 2 := by
    rw [hfrob, hT, hC]; norm_num [η]
  have hx_coord1 : ∀ (k : ℕ) (ω : (ℕ × Fin 1) → (Fin 1 × Bool)),
      aabkDualIter A b w f x₀Star (fun t j ↦ aabkProcessIndex 1 1 t j ω)
        (fun t j ↦ aabkProcessNoise 1 σ t j ω) η k 1 = 1 := fun k ω ↦ by
    induction k with
    | zero => simp [aabkDualIter_zero, x₀Star]
    | succ k ih =>
      rw [aabkDualIter_succ, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, aabkStepDir_def, Fin.sum_univ_one]
      have hrow1 : rowVec A (aabkProcessIndex 1 1 k 0 ω) 1 = 0 := by simp [rowVec_apply, A]
      rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, hrow1]
      simp only [mul_zero, sub_zero]
      exact ih
  have hnorm_ge : ∀ (k : ℕ) (ω : (ℕ × Fin 1) → (Fin 1 × Bool)),
      1 ≤ ‖aabkPrimalIter A b w f x₀Star (fun t j ↦ aabkProcessIndex 1 1 t j ω)
        (fun t j ↦ aabkProcessNoise 1 σ t j ω) η k - xHat‖ ^ 2 := fun k ω ↦ by
    rw [aabkPrimalIter_def, gradient_fConj_sparseL1L2 le_rfl,
      EuclideanSpace.softThreshold_zero_left, sub_zero, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, hx_coord1 k ω]
    linarith [sq_nonneg (aabkDualIter A b w f x₀Star (fun t j ↦ aabkProcessIndex 1 1 t j ω)
      (fun t j ↦ aabkProcessNoise 1 σ t j ω) η k 0)]
  have hD1_pt : ∀ ω : (ℕ × Fin 1) → (Fin 1 × Bool),
      bregmanDist f
        (aabkDualIter A b w f x₀Star (fun t j ↦ aabkProcessIndex 1 1 t j ω)
          (fun t j ↦ aabkProcessNoise 1 σ t j ω) η 1)
        (aabkPrimalIter A b w f x₀Star (fun t j ↦ aabkProcessIndex 1 1 t j ω)
          (fun t j ↦ aabkProcessNoise 1 σ t j ω) η 1) xHat = 1 := fun ω ↦ by
    rw [aabkPrimalIter_succ, bregmanDist_sparseL1L2_zero, aabkDualIter_succ, aabkDualIter_zero,
      aabkPrimalIter_zero, gradient_fConj_sparseL1L2 le_rfl, EuclideanSpace.softThreshold_zero_left,
      aabkStepDir_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hidx0 : aabkProcessIndex 1 1 0 0 ω = 0 := Fin.eq_zero _
    have hn_sq : ‖rowVec A 0‖ ^ 2 = 1 := by
      rw [norm_rowVec_sq, Fin.sum_univ_two]; simp [A]
    have h_inner : ⟪rowVec A 0, x₀Star⟫_ℝ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [rowVec_apply, x₀Star, A]
    simp only [Fin.sum_univ_one, hidx0, hn_sq, h_inner, aabkProcessNoise_apply,
      Nat.cast_one, inv_one, one_smul, div_one]
    cases hb : (ω (0, 0)).2 <;> simp [σ, w, b, x₀Star, A, η] <;> norm_num
  have hD1_gt : 1 / 2 < ∫ ω, bregmanDist f
      (aabkDualIter A b w f x₀Star (fun t j ↦ aabkProcessIndex 1 1 t j ω)
        (fun t j ↦ aabkProcessNoise 1 σ t j ω) η 1)
      (aabkPrimalIter A b w f x₀Star (fun t j ↦ aabkProcessIndex 1 1 t j ω)
        (fun t j ↦ aabkProcessNoise 1 σ t j ω) η 1) xHat ∂μ := by
    simp_rw [hD1_pt]
    rw [integral_const, probReal_univ, one_smul]
    norm_num
  have hno_tendsto : ¬ Tendsto (fun k ↦ ∫ ω, ‖aabkPrimalIter A b w f x₀Star
      (fun t j ↦ aabkProcessIndex 1 1 t j ω) (fun t j ↦ aabkProcessNoise 1 σ t j ω) η k -
      xHat‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    intro hlim
    have hge : ∀ k, (1 : ℝ) ≤ ∫ ω, ‖aabkPrimalIter A b w f x₀Star
        (fun t j ↦ aabkProcessIndex 1 1 t j ω) (fun t j ↦ aabkProcessNoise 1 σ t j ω) η k -
        xHat‖ ^ 2 ∂μ := fun k ↦ by
      have hint_sq : Integrable (fun ω ↦ ‖aabkPrimalIter A b w f x₀Star
          (fun t j ↦ aabkProcessIndex 1 1 t j ω) (fun t j ↦ aabkProcessNoise 1 σ t j ω) η k -
          xHat‖ ^ 2) μ := by
        have hm := (memLp_aabkPrimalIter A b w (strongConvexOn_sparseL1L2 le_rfl) x₀Star hstep η
          k).sub (memLp_const xHat)
        exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
      calc (1 : ℝ) = ∫ _ : (ℕ × Fin 1) → (Fin 1 × Bool), (1 : ℝ) ∂μ := by
            rw [integral_const, probReal_univ, one_smul]
        _ ≤ _ := integral_mono (integrable_const _) hint_sq (hnorm_ge k)
    have h1_le_0 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      (Eventually.of_forall hge)
    norm_num at h1_le_0
  refine ⟨hrow, fun i ↦ by fin_cases i; exact zero_lt_one, hcoup, heb, hx₀_out, hstep, ?_,
    hrhs, hD1_gt, hnorm_ge, hno_tendsto⟩
  rw [hT]; norm_num [η]

end ErrataCounterexamples

end Papers.arxiv_2607_16003
