module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Su, Jun Li, "Pipelined Gradient
   Coding", arXiv:2607.20739 (v1), https://arxiv.org/abs/2607.20739. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2607_20739.PipelineTrajectories

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pipelined Gradient Coding with Fractional Repetition: Convergence Analysis

Formalizes the convergence analysis of Pipelined Gradient Coding with Fractional Repetition
(PGC-FR) from Section IV-B and Appendices A, B, and C of `arXiv:2607.20739v1`, stated on
canonical real inner product spaces (`InnerProductSpace ℝ E` and `EuclideanSpace ℝ (Fin p)`),
`StrongConvexOn Set.univ λ F`, `TauCeti.HasLipschitzGrad L F gradF`, and probability measures
`[IsProbabilityMeasure P]`.

## Main declarations

* `Papers.arxiv_2607_20739.lemma_fr1_per_partition`,
  `Papers.arxiv_2607_20739.lemma_fr1_per_partition_of_integral_eq`,
  `Papers.arxiv_2607_20739.lemma_fr1_averaged`,
  `Papers.arxiv_2607_20739.lemma_fr1_uniform_staleness`,
  `Papers.arxiv_2607_20739.lemma_fr1_counterexample`: per-partition, averaged, and
  uniform-staleness forms of Lemma 1 (, Appendix A ), plus
  a deterministic counterexample to the literal printed display with `ˆg^{(t)}` and free index `i`.
* `Papers.arxiv_2607_20739.second_moment_sum_le_card_add_xi_of_nonpos`,
  `Papers.arxiv_2607_20739.second_moment_sum_le_card_add_xi`,
  `Papers.arxiv_2607_20739.lemma_fr2_of_nonpos`, `Papers.arxiv_2607_20739.lemma_fr2`,
  `Papers.arxiv_2607_20739.lemma_fr2_of_integral_eq`,
  `Papers.arxiv_2607_20739.lemma_fr2_estimator_of_nonpos`,
  `Papers.arxiv_2607_20739.lemma_fr2_estimator`: second-moment bound
  `𝔼[‖∑_{i=0}^{n-1} g_i^{(s(t,i))}‖^2] ≤ (n + ξ) ∑_{i=0}^{n-1} 𝔼[‖∇F(β^{(s(t,i))})‖^2]` of
  Lemma 2 (, Appendix B ), including non-positive cross-term
  forms valid under gradient reuse.
* `Papers.arxiv_2607_20739.theorem_fr_one_step_descent_of_eff`,
  `Papers.arxiv_2607_20739.theorem_fr_one_step_descent`,
  `Papers.arxiv_2607_20739.theorem_fr_general_lr_of_eff`,
  `Papers.arxiv_2607_20739.theorem_fr_general_lr_of_kappa`,
  `Papers.arxiv_2607_20739.theorem_fr_general_lr`,
  `Papers.arxiv_2607_20739.theorem_fr`: one-step smoothness descent and geometric convergence of
  Theorem 1 (, Appendix C ).

(Unconditional `iIndepFun` stochastic-oracle trajectories for PGC-FR (`c = 1, 2`) live in
`Papers.arxiv_2607_20739.FractionalRepetitionTrajectories`, and genuine `Measure.infinitePi`
counterexamples live in `Papers.arxiv_2607_20739.TrajectoryCounterexamples`.)

## Source correspondence

From `preprint.tex` (`arXiv:2607.20739v1`):

* Section IV-B (, lines 142–175):
  -  (lines 144–152) and Appendix A (, lines 346–356):
    `lemma_fr1_per_partition`, `lemma_fr1_per_partition_of_integral_eq`, `lemma_fr1_averaged`,
    `lemma_fr1_uniform_staleness`, `lemma_fr1_counterexample`.
  -  (lines 156–162) and Appendix B (, lines 358–363):
    `lemma_fr2_of_nonpos`, `lemma_fr2`, `lemma_fr2_of_integral_eq`,
    `lemma_fr2_estimator_of_nonpos`, `lemma_fr2_estimator`.
  -  (lines 166–172) and Appendix C (, lines 365–390):
    `theorem_fr_one_step_descent_of_eff`, `theorem_fr_one_step_descent`,
    `theorem_fr_general_lr_of_eff`, `theorem_fr_general_lr_of_kappa`,
    `theorem_fr_general_lr`, `theorem_fr`.

## Source notes

1. In Lemma 1 (, `preprint.tex:144-152`) and Appendix A (`preprint.tex:349-356`),
   the displayed formula writes the aggregated estimator `ˆg^{(t)}` in place of the individual
   partition gradient `g_i^{(s(t,i))}` while leaving the partition index `i` free on the right-hand
   side (`∇F(β^{(s(t,i))})`). Furthermore, for pipelining depth `c ≥ 2`, reused stale gradient noise
   `δ_i^{(s(t,i))}` correlates negatively with `∇F(β^{(t)})` via convex smoothness rather than
   having zero cross expectation. We prove `lemma_fr1_counterexample` and relax the cross-term
   hypotheses cleanly here; unconditional `c = 1, 2` trajectory proofs live in
   `FractionalRepetitionTrajectories.lean` and `Measure.infinitePi` counterexamples in
   `TrajectoryCounterexamples.lean`.
2. In Theorem 1 (, `preprint.tex:166-172`) and Appendix C
   (`preprint.tex:379-383`), substituting `η ≤ 1 / (n L (n + ξ))` into a negated descent term
   is valid only at the threshold `η = 1 / (n L (n + ξ))`; general step sizes `0 ≤ η ≤
   1 / (n L (n + ξ))` satisfy rate `(1 - η λ (1 - γ))^t` (`theorem_fr_general_lr`).
-/

public section

namespace Papers.arxiv_2607_20739

open Finset MeasureTheory Set
open scoped RealInnerProductSpace

/-! ### Inner-Product and Bochner-Sum Helpers -/

section InnerAndSumHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise inner-product square completion keeping `u` unsplit in the cross term:
`‖u - x‖ ^ 2 = ‖u - m‖ ^ 2 - ‖m‖ ^ 2 + ‖x‖ ^ 2 - 2 * ⟪u, x - m⟫`. -/
theorem norm_sub_sq_decomp_single (u m x : E) :
    ‖u - x‖ ^ 2 = ‖u - m‖ ^ 2 - ‖m‖ ^ 2 + ‖x‖ ^ 2 - 2 * ⟪u, x - m⟫ := by
  have h1 := norm_sub_sq_decomp u m x
  have h2 : ⟪u - m, x - m⟫ + ⟪m, x - m⟫ = ⟪u, x - m⟫ := by
    rw [← inner_add_left]
    simp
  linarith

/-- Pointwise expansion of `‖∑_{i ∈ S} x_i‖ ^ 2` around `m_i` with `δ_i = x_i - m_i`:
`‖∑ x_i‖ ^ 2 = ‖∑ m_i‖ ^ 2 + (∑ ‖δ_i‖ ^ 2) + (∑_{i ∈ S} ∑_{j ∈ S.erase i} ⟪δ_i, δ_j⟫) +
2 * ∑_{i ∈ S} ⟪∑_{k ∈ S} m_k, δ_i⟫`. -/
theorem norm_sum_sq_add_cross_decomp {ι : Type*} [DecidableEq ι] (S : Finset ι) (x m : ι → E) :
    ‖∑ i ∈ S, x i‖ ^ 2 =
      ‖∑ i ∈ S, m i‖ ^ 2 +
        (∑ i ∈ S, ‖x i - m i‖ ^ 2) +
        (∑ i ∈ S, ∑ j ∈ S.erase i, ⟪x i - m i, x j - m j⟫) +
        2 * ∑ i ∈ S, ⟪∑ k ∈ S, m k, x i - m i⟫ := by
  set δ : ι → E := fun i ↦ x i - m i
  have hx : ∑ i ∈ S, x i = (∑ i ∈ S, m i) + ∑ i ∈ S, δ i := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    dsimp [δ]; abel
  have hδ_sq :
      ‖∑ i ∈ S, δ i‖ ^ 2 =
        (∑ i ∈ S, ‖δ i‖ ^ 2) + ∑ i ∈ S, ∑ j ∈ S.erase i, ⟪δ i, δ j⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum]
    have hsplit :
        ∀ i ∈ S,
          ∑ j ∈ S, ⟪δ i, δ j⟫ = ‖δ i‖ ^ 2 + ∑ j ∈ S.erase i, ⟪δ i, δ j⟫ := by
      intro i hi
      rw [← add_sum_erase S _ hi, real_inner_self_eq_norm_sq]
    rw [sum_congr rfl hsplit, sum_add_distrib]
  rw [hx, norm_add_sq_real, hδ_sq, inner_sum]
  ring

end InnerAndSumHelpers

section BochnerSumHelpers

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Finite sums of integrable vector-valued functions are integrable. -/
theorem integrable_sum_finset {ι F : Type*} [NormedAddCommGroup F] (S : Finset ι)
    {f : ι → Ω → F} (hf : ∀ i ∈ S, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ S, f i ω) P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : Integrable (f a) P := hf a (mem_insert_self a s)
    have h2 : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P :=
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)
    have hrew : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact sum_insert ha
    rw [hrew]
    exact h1.add h2

/-- Bochner integral commutes with finite sums of integrable functions. -/
theorem integral_sum_finset {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Finset ι) {f : ι → Ω → F} (hf : ∀ i ∈ S, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ S, f i ω) ∂P = ∑ i ∈ S, ∫ ω, f i ω ∂P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : Integrable (f a) P := hf a (mem_insert_self a s)
    have h2 : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P :=
      integrable_sum_finset s fun i hi ↦ hf i (mem_insert_of_mem hi)
    have hrew : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact sum_insert ha
    rw [hrew, integral_add h1 h2, sum_insert ha, ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

/-- Pointwise-addition wrapper for `Integrable.add`. -/
private lemma integrable_add_fn {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) :
    Integrable (fun ω ↦ f ω + g ω) P :=
  hf.add hg

/-- Pointwise-subtraction wrapper for `Integrable.sub`. -/
private lemma integrable_sub_fn {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) :
    Integrable (fun ω ↦ f ω - g ω) P :=
  hf.sub hg

/-- Pointwise-addition linearity of the integral. -/
private lemma integral_add_fn {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) :
    (∫ ω, (f ω + g ω) ∂P) = (∫ ω, f ω ∂P) + ∫ ω, g ω ∂P :=
  integral_add hf hg

/-- Pointwise-subtraction linearity of the integral. -/
private lemma integral_sub_fn {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) :
    (∫ ω, (f ω - g ω) ∂P) = (∫ ω, f ω ∂P) - ∫ ω, g ω ∂P :=
  integral_sub hf hg

/-- Bochner-expectation orthogonality bridge: if `∫ ω, X ω ∂P = m` on a complete real inner product
space, then `∫ ω, ⟪u, X ω - m⟫ ∂P = 0` for any deterministic vector `u : E`. -/
theorem integral_inner_sub_eq_zero_of_integral_eq [IsProbabilityMeasure P] [CompleteSpace E]
    {X : Ω → E} {m : E} (u : E) (hX : Integrable X P) (hmean : ∫ ω, X ω ∂P = m) :
    ∫ ω, ⟪u, X ω - m⟫ ∂P = 0 := by
  have hsub : Integrable (fun ω ↦ X ω - m) P := hX.sub (integrable_const m)
  have hcomm :
      ∫ ω, (innerSL ℝ u) (X ω - m) ∂P = (innerSL ℝ u) (∫ ω, (X ω - m) ∂P) :=
    ContinuousLinearMap.integral_comp_comm (innerSL ℝ u) hsub
  simpa [innerSL_apply_apply, integral_sub hX (integrable_const m), integral_const,
    probReal_univ, hmean] using hcomm

end BochnerSumHelpers

/-! ### Section IV-B & Appendices A–C: PGC-FR Lemmas 1–2 and Theorem 1 -/

section PGCFRConvergence

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Lemma 1 (, Appendix A  — per-partition form):** For any
random gradient evaluation `g_i^{(s(t,i))}` with mean `∇F(β^{(s(t,i))})` conditionally orthogonal
to `∇F(β^{(t)})` and `∇F(β^{(s(t,i))})`,
`𝔼[‖∇F(β^{(t)}) - g_i^{(s(t,i))}‖^2] = 𝔼[‖∇F(β^{(t)}) - ∇F(β^{(s(t,i))})‖^2] -
𝔼[‖∇F(β^{(s(t,i))})‖^2] + 𝔼[‖g_i^{(s(t,i))}‖^2]`. -/
theorem lemma_fr1_per_partition {u m X : Ω → E}
    (h_um : Integrable (fun ω ↦ ‖u ω - m ω‖ ^ 2) P)
    (h_m : Integrable (fun ω ↦ ‖m ω‖ ^ 2) P)
    (h_X : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P)
    (h_c1 : Integrable (fun ω ↦ ⟪u ω - m ω, X ω - m ω⟫) P)
    (h_c2 : Integrable (fun ω ↦ ⟪m ω, X ω - m ω⟫) P)
    (horth1 : ∫ ω, ⟪u ω - m ω, X ω - m ω⟫ ∂P = 0)
    (horth2 : ∫ ω, ⟪m ω, X ω - m ω⟫ ∂P = 0) :
    ∫ ω, ‖u ω - X ω‖ ^ 2 ∂P =
      (∫ ω, ‖u ω - m ω‖ ^ 2 ∂P) - (∫ ω, ‖m ω‖ ^ 2 ∂P) + ∫ ω, ‖X ω‖ ^ 2 ∂P := by
  have hrew :
      (fun ω ↦ ‖u ω - X ω‖ ^ 2) =
        fun ω ↦
          ((‖u ω - m ω‖ ^ 2 - ‖m ω‖ ^ 2 + ‖X ω‖ ^ 2) -
            2 * ⟪u ω - m ω, X ω - m ω⟫) - 2 * ⟪m ω, X ω - m ω⟫ := by
    ext ω
    exact norm_sub_sq_decomp (u ω) (m ω) (X ω)
  have h12 : Integrable (fun ω ↦ ‖u ω - m ω‖ ^ 2 - ‖m ω‖ ^ 2) P :=
    integrable_sub_fn h_um h_m
  have h123 : Integrable (fun ω ↦ ‖u ω - m ω‖ ^ 2 - ‖m ω‖ ^ 2 + ‖X ω‖ ^ 2) P :=
    integrable_add_fn h12 h_X
  have h1234 :
      Integrable (fun ω ↦
        (‖u ω - m ω‖ ^ 2 - ‖m ω‖ ^ 2 + ‖X ω‖ ^ 2) - 2 * ⟪u ω - m ω, X ω - m ω⟫) P :=
    integrable_sub_fn h123 (h_c1.const_mul 2)
  rw [hrew, integral_sub_fn h1234 (h_c2.const_mul 2), integral_sub_fn h123 (h_c1.const_mul 2),
    integral_add_fn h12 h_X, integral_sub_fn h_um h_m,
    integral_const_mul, integral_const_mul, horth1, horth2]
  ring

/-- **Lemma 1 ( — Bochner-expectation form on deterministic/conditioned
iterates):** When `∫ ω, g_i(ω) ∂P = gradF (β_s)`,
`𝔼[‖∇F(β_t) - g_i‖^2] = ‖∇F(β_t) - ∇F(β_s)‖^2 - ‖∇F(β_s)‖^2 + 𝔼[‖g_i‖^2]`. -/
theorem lemma_fr1_per_partition_of_integral_eq [IsProbabilityMeasure P] [CompleteSpace E]
    {gradF : E → E} (β_t β_s : E) {g_i : Ω → E} (hg_int : Integrable g_i P)
    (hg_sq : Integrable (fun ω ↦ ‖g_i ω‖ ^ 2) P)
    (hunbiased : ∫ ω, g_i ω ∂P = gradF β_s) :
    ∫ ω, ‖gradF β_t - g_i ω‖ ^ 2 ∂P =
      ‖gradF β_t - gradF β_s‖ ^ 2 - ‖gradF β_s‖ ^ 2 + ∫ ω, ‖g_i ω‖ ^ 2 ∂P := by
  have hsub : Integrable (fun ω ↦ g_i ω - gradF β_s) P :=
    hg_int.sub (integrable_const (gradF β_s))
  have hc1 : Integrable (fun ω ↦ ⟪gradF β_t - gradF β_s, g_i ω - gradF β_s⟫) P :=
    (innerSL ℝ (gradF β_t - gradF β_s)).integrable_comp hsub
  have hc2 : Integrable (fun ω ↦ ⟪gradF β_s, g_i ω - gradF β_s⟫) P :=
    (innerSL ℝ (gradF β_s)).integrable_comp hsub
  have horth1 := integral_inner_sub_eq_zero_of_integral_eq (gradF β_t - gradF β_s) hg_int hunbiased
  have horth2 := integral_inner_sub_eq_zero_of_integral_eq (gradF β_s) hg_int hunbiased
  have hmain := lemma_fr1_per_partition (u := fun _ ↦ gradF β_t) (m := fun _ ↦ gradF β_s)
    (X := g_i) (integrable_const _) (integrable_const _) hg_sq hc1 hc2 horth1 horth2
  simpa [integral_const, probReal_univ] using hmain

/-- **Lemma 1 ( — averaged estimator form):** For the aggregated PGC-FR estimator
`ˆg^{(t)} = (1 / n) • ∑_{i=0}^{n-1} g_i^{(s(t,i))}` with mean
`¯∇^{(t)} = (1 / n) • ∑_{i=0}^{n-1} ∇F(β^{(s(t,i))})`,
`𝔼[‖∇F(β^{(t)}) - ˆg^{(t)}‖^2] = 𝔼[‖∇F(β^{(t)}) - ¯∇^{(t)}‖^2] - 𝔼[‖¯∇^{(t)}‖^2] + 𝔼[‖ˆg^{(t)}‖^2]`.
-/
theorem lemma_fr1_averaged [IsProbabilityMeasure P] [CompleteSpace E] {n : ℕ} {gradF : E → E}
    (β_t : E) (β_s : ℕ → E) {g : ℕ → Ω → E}
    (hg_int : ∀ i ∈ range n, Integrable (g i) P)
    (hhat_sq : Integrable (fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ i ∈ range n, g i ω‖ ^ 2) P)
    (hunbiased : ∀ i ∈ range n, ∫ ω, g i ω ∂P = gradF (β_s i)) :
    let gHat : Ω → E := fun ω ↦ (n : ℝ)⁻¹ • ∑ i ∈ range n, g i ω
    let gradBar : E := (n : ℝ)⁻¹ • ∑ i ∈ range n, gradF (β_s i)
    ∫ ω, ‖gradF β_t - gHat ω‖ ^ 2 ∂P =
      ‖gradF β_t - gradBar‖ ^ 2 - ‖gradBar‖ ^ 2 + ∫ ω, ‖gHat ω‖ ^ 2 ∂P := by
  intro gHat gradBar
  have hsum_int : Integrable (fun ω ↦ ∑ i ∈ range n, g i ω) P :=
    integrable_sum_finset (range n) hg_int
  have hhat_int : Integrable gHat P := hsum_int.smul (n : ℝ)⁻¹
  have hhat_mean : ∫ ω, gHat ω ∂P = gradBar := by
    dsimp [gHat, gradBar]
    rw [integral_smul, integral_sum_finset (range n) hg_int]
    congr 1
    exact sum_congr rfl hunbiased
  have hsub : Integrable (fun ω ↦ gHat ω - gradBar) P := hhat_int.sub (integrable_const gradBar)
  have hc1 : Integrable (fun ω ↦ ⟪gradF β_t - gradBar, gHat ω - gradBar⟫) P :=
    (innerSL ℝ (gradF β_t - gradBar)).integrable_comp hsub
  have hc2 : Integrable (fun ω ↦ ⟪gradBar, gHat ω - gradBar⟫) P :=
    (innerSL ℝ gradBar).integrable_comp hsub
  have horth1 := integral_inner_sub_eq_zero_of_integral_eq (gradF β_t - gradBar) hhat_int hhat_mean
  have horth2 := integral_inner_sub_eq_zero_of_integral_eq gradBar hhat_int hhat_mean
  have hmain := lemma_fr1_per_partition (u := fun _ ↦ gradF β_t) (m := fun _ ↦ gradBar)
    (X := gHat) (integrable_const _) (integrable_const _) hhat_sq hc1 hc2 horth1 horth2
  simpa [integral_const, probReal_univ] using hmain

/-- **Lemma 1 ( — uniform-staleness special case):** When all partitions share a
common evaluation gradient `gradF (β_s i) = gradF β_s0`, the literal printed identity of Lemma 1
holds for `ˆg^{(t)}`. -/
theorem lemma_fr1_uniform_staleness [IsProbabilityMeasure P] [CompleteSpace E] {n : ℕ}
    (hn : 0 < n) {gradF : E → E} (β_t β_s0 : E) {g : ℕ → Ω → E}
    (hg_int : ∀ i ∈ range n, Integrable (g i) P)
    (hhat_sq : Integrable (fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ i ∈ range n, g i ω‖ ^ 2) P)
    (hunbiased : ∀ i ∈ range n, ∫ ω, g i ω ∂P = gradF β_s0) :
    let gHat : Ω → E := fun ω ↦ (n : ℝ)⁻¹ • ∑ i ∈ range n, g i ω
    ∫ ω, ‖gradF β_t - gHat ω‖ ^ 2 ∂P =
      ‖gradF β_t - gradF β_s0‖ ^ 2 - ‖gradF β_s0‖ ^ 2 + ∫ ω, ‖gHat ω‖ ^ 2 ∂P := by
  intro gHat
  have havg := lemma_fr1_averaged β_t (fun _ ↦ β_s0) hg_int hhat_sq hunbiased
  dsimp only at havg
  have hbar : (n : ℝ)⁻¹ • ∑ _i ∈ range n, gradF β_s0 = gradF β_s0 := by
    rw [sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), one_smul]
  rw [hbar] at havg
  exact havg

/-- **Counterexample to the literal printed display of Lemma 1:** On
`EuclideanSpace ℝ (Fin 1)` with `n = 2, c = 2`, `1`-strongly convex and `1`-smooth objective
`F(β) = (1 / 2) ‖β‖ ^ 2` (`∇F(β) = β`), deterministic unbiased gradients `g_i^{(s)} = ∇F(β^{(s)})`,
and two distinct pipeline evaluation iterates `β^{(s(t, 0))} = 0` and `β^{(s(t, 1))} = 1` at
current iterate `β^{(t)} = 1`, the literal printed formula of Lemma 1 (with `ˆg^{(t)}` and free
index `i = 0`) evaluates to `1 / 4` on the left-hand side and `5 / 4` on the right-hand side. -/
theorem lemma_fr1_counterexample :
    let E1 := EuclideanSpace ℝ (Fin 1)
    let F : E1 → ℝ := fun β ↦ (1 / 2 : ℝ) * ‖β‖ ^ 2
    let gradF : E1 → E1 := id
    let β_t : E1 := EuclideanSpace.single 0 1
    let β_s : Fin 2 → E1 := ![EuclideanSpace.single 0 0, EuclideanSpace.single 0 1]
    let gHat : E1 := (2 : ℝ)⁻¹ • (gradF (β_s 0) + gradF (β_s 1))
    StrongConvexOn univ 1 F ∧
      TauCeti.HasLipschitzGrad 1 F gradF ∧
      ‖gradF β_t - gHat‖ ^ 2 ≠
        ‖gradF β_t - gradF (β_s 0)‖ ^ 2 - ‖gradF (β_s 0)‖ ^ 2 + ‖gHat‖ ^ 2 := by
  refine ⟨strongConvexOn_half_mul_norm_sq (E := EuclideanSpace ℝ (Fin 1)) 1,
    hasLipschitzGrad_half_mul_norm_sq_one (E := EuclideanSpace ℝ (Fin 1)), ?_⟩
  intro h_eq
  have hnorm1 : ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ = 1 := by
    simp [PiLp.norm_single]
  have hzero : EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = 0 := by
    ext i; fin_cases i; simp
  have hsub :
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ) -
        (2 : ℝ)⁻¹ • (0 + EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
        (2 : ℝ)⁻¹ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext i; fin_cases i; simp; ring
  dsimp only [id, Matrix.cons_val_zero, Matrix.cons_val_one] at h_eq
  rw [hzero] at h_eq
  rw [hsub, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg (by positivity), hnorm1,
    norm_zero] at h_eq
  norm_num at h_eq

/-- General finite-sum second-moment bound under non-positive total cross expectations:
if `∑_{i≠j} 𝔼[⟪δ_i, δ_j⟫] ≤ 0`, `∑_i 𝔼[⟪∑_k m_k, δ_i⟫] ≤ 0`, and
`𝔼[‖X_i - m_i‖^2] ≤ ξ * 𝔼[‖m_i‖^2]`, then
`𝔼[‖∑_{i ∈ S} X_i‖^2] ≤ (|S| + ξ) * ∑_{i ∈ S} 𝔼[‖m_i‖^2]`. -/
theorem second_moment_sum_le_card_add_xi_of_nonpos {ι : Type*} [DecidableEq ι] (S : Finset ι)
    {X m : ι → Ω → E} {ξ : ℝ}
    (hm_sq : ∀ i ∈ S, Integrable (fun ω ↦ ‖m i ω‖ ^ 2) P)
    (hδ_sq : ∀ i ∈ S, Integrable (fun ω ↦ ‖X i ω - m i ω‖ ^ 2) P)
    (hsum_m_sq : Integrable (fun ω ↦ ‖∑ i ∈ S, m i ω‖ ^ 2) P)
    (hcross_δ_sum :
      Integrable (fun ω ↦ ∑ i ∈ S, ∑ j ∈ S.erase i, ⟪X i ω - m i ω, X j ω - m j ω⟫) P ∧
        ∫ ω, (∑ i ∈ S, ∑ j ∈ S.erase i, ⟪X i ω - m i ω, X j ω - m j ω⟫) ∂P ≤ 0)
    (hcross_m_sum :
      Integrable (fun ω ↦ ∑ i ∈ S, ⟪∑ k ∈ S, m k ω, X i ω - m i ω⟫) P ∧
        ∫ ω, (∑ i ∈ S, ⟪∑ k ∈ S, m k ω, X i ω - m i ω⟫) ∂P ≤ 0)
    (hvar : ∀ i ∈ S, ∫ ω, ‖X i ω - m i ω‖ ^ 2 ∂P ≤ ξ * ∫ ω, ‖m i ω‖ ^ 2 ∂P) :
    ∫ ω, ‖∑ i ∈ S, X i ω‖ ^ 2 ∂P ≤
      ((S.card : ℝ) + ξ) * ∑ i ∈ S, ∫ ω, ‖m i ω‖ ^ 2 ∂P := by
  have hrew :
      (fun ω ↦ ‖∑ i ∈ S, X i ω‖ ^ 2) =
        fun ω ↦
          ((‖∑ i ∈ S, m i ω‖ ^ 2 + ∑ i ∈ S, ‖X i ω - m i ω‖ ^ 2) +
            ∑ i ∈ S, ∑ j ∈ S.erase i, ⟪X i ω - m i ω, X j ω - m j ω⟫) +
          2 * ∑ i ∈ S, ⟪∑ k ∈ S, m k ω, X i ω - m i ω⟫ := by
    ext ω
    exact norm_sum_sq_add_cross_decomp S (fun i ↦ X i ω) (fun i ↦ m i ω)
  have hint_δ : Integrable (fun ω ↦ ∑ i ∈ S, ‖X i ω - m i ω‖ ^ 2) P :=
    integrable_sum_finset S hδ_sq
  have h12 : Integrable (fun ω ↦ ‖∑ i ∈ S, m i ω‖ ^ 2 + ∑ i ∈ S, ‖X i ω - m i ω‖ ^ 2) P :=
    integrable_add_fn hsum_m_sq hint_δ
  have h123 :
      Integrable (fun ω ↦
        (‖∑ i ∈ S, m i ω‖ ^ 2 + ∑ i ∈ S, ‖X i ω - m i ω‖ ^ 2) +
          ∑ i ∈ S, ∑ j ∈ S.erase i, ⟪X i ω - m i ω, X j ω - m j ω⟫) P :=
    integrable_add_fn h12 hcross_δ_sum.1
  have hexp :
      ∫ ω, ‖∑ i ∈ S, X i ω‖ ^ 2 ∂P ≤
        (∫ ω, ‖∑ i ∈ S, m i ω‖ ^ 2 ∂P) + ∑ i ∈ S, ∫ ω, ‖X i ω - m i ω‖ ^ 2 ∂P := by
    rw [hrew, integral_add_fn h123 (hcross_m_sum.1.const_mul 2),
      integral_add_fn h12 hcross_δ_sum.1, integral_add_fn hsum_m_sq hint_δ,
      integral_sum_finset S hδ_sq, integral_const_mul]
    linarith [hcross_δ_sum.2, hcross_m_sum.2]
  have hcs :
      ∫ ω, ‖∑ i ∈ S, m i ω‖ ^ 2 ∂P ≤ (S.card : ℝ) * ∑ i ∈ S, ∫ ω, ‖m i ω‖ ^ 2 ∂P := by
    calc ∫ ω, ‖∑ i ∈ S, m i ω‖ ^ 2 ∂P
        ≤ ∫ ω, ((S.card : ℝ) * ∑ i ∈ S, ‖m i ω‖ ^ 2) ∂P :=
          integral_mono hsum_m_sq ((integrable_sum_finset S hm_sq).const_mul _)
            fun ω ↦ norm_sum_sq_le_card_mul_sum_norm_sq S (fun i ↦ m i ω)
      _ = (S.card : ℝ) * ∑ i ∈ S, ∫ ω, ‖m i ω‖ ^ 2 ∂P := by
          rw [integral_const_mul, integral_sum_finset S hm_sq]
  have hvar_sum :
      ∑ i ∈ S, ∫ ω, ‖X i ω - m i ω‖ ^ 2 ∂P ≤ ξ * ∑ i ∈ S, ∫ ω, ‖m i ω‖ ^ 2 ∂P := by
    rw [mul_sum]
    exact sum_le_sum hvar
  linarith

/-- General finite-sum second-moment bound underlying Lemma 2 and Lemma 4: if `X_i` has
conditionally uncorrelated zero-mean errors `X_i - m_i`
satisfying `𝔼[‖X_i - m_i‖^2] ≤ ξ * 𝔼[‖m_i‖^2]`, then
`𝔼[‖∑_{i ∈ S} X_i‖^2] ≤ (|S| + ξ) * ∑_{i ∈ S} 𝔼[‖m_i‖^2]`. -/
theorem second_moment_sum_le_card_add_xi {ι : Type*} [DecidableEq ι] (S : Finset ι)
    {X m : ι → Ω → E} {ξ : ℝ}
    (hm_sq : ∀ i ∈ S, Integrable (fun ω ↦ ‖m i ω‖ ^ 2) P)
    (hδ_sq : ∀ i ∈ S, Integrable (fun ω ↦ ‖X i ω - m i ω‖ ^ 2) P)
    (hsum_m_sq : Integrable (fun ω ↦ ‖∑ i ∈ S, m i ω‖ ^ 2) P)
    (hcross_δ : ∀ i ∈ S, ∀ j ∈ S.erase i,
      Integrable (fun ω ↦ ⟪X i ω - m i ω, X j ω - m j ω⟫) P ∧
        ∫ ω, ⟪X i ω - m i ω, X j ω - m j ω⟫ ∂P = 0)
    (hcross_m : ∀ i ∈ S,
      Integrable (fun ω ↦ ⟪∑ k ∈ S, m k ω, X i ω - m i ω⟫) P ∧
        ∫ ω, ⟪∑ k ∈ S, m k ω, X i ω - m i ω⟫ ∂P = 0)
    (hvar : ∀ i ∈ S, ∫ ω, ‖X i ω - m i ω‖ ^ 2 ∂P ≤ ξ * ∫ ω, ‖m i ω‖ ^ 2 ∂P) :
    ∫ ω, ‖∑ i ∈ S, X i ω‖ ^ 2 ∂P ≤
      ((S.card : ℝ) + ξ) * ∑ i ∈ S, ∫ ω, ‖m i ω‖ ^ 2 ∂P := by
  refine second_moment_sum_le_card_add_xi_of_nonpos S hm_sq hδ_sq hsum_m_sq ?_ ?_ hvar
  · refine ⟨integrable_sum_finset S fun i hi ↦
      integrable_sum_finset (S.erase i) fun j hj ↦ (hcross_δ i hi j hj).1, ?_⟩
    rw [integral_sum_finset S fun i hi ↦
      integrable_sum_finset (S.erase i) fun j hj ↦ (hcross_δ i hi j hj).1]
    exact le_of_eq (sum_eq_zero fun i hi ↦ by
      rw [integral_sum_finset (S.erase i) fun j hj ↦ (hcross_δ i hi j hj).1]
      exact sum_eq_zero fun j hj ↦ (hcross_δ i hi j hj).2)
  · refine ⟨integrable_sum_finset S fun i hi ↦ (hcross_m i hi).1, ?_⟩
    rw [integral_sum_finset S fun i hi ↦ (hcross_m i hi).1]
    exact le_of_eq (sum_eq_zero fun i hi ↦ (hcross_m i hi).2)

/-- **Lemma 2 ( — non-positive cross-term form valid under gradient reuse):**
`𝔼[‖∑_{i=0}^{n-1} g_i‖^2] ≤ (n + ξ) * ∑_{i=0}^{n-1} 𝔼[‖m_i‖^2]` whenever the total noise-noise
and signal-noise cross expectations are non-positive. -/
theorem lemma_fr2_of_nonpos {n : ℕ} {g m : ℕ → Ω → E} {ξ : ℝ}
    (hm_sq : ∀ i ∈ range n, Integrable (fun ω ↦ ‖m i ω‖ ^ 2) P)
    (hδ_sq : ∀ i ∈ range n, Integrable (fun ω ↦ ‖g i ω - m i ω‖ ^ 2) P)
    (hsum_m_sq : Integrable (fun ω ↦ ‖∑ i ∈ range n, m i ω‖ ^ 2) P)
    (hcross_δ_sum :
      Integrable (fun ω ↦ ∑ i ∈ range n, ∑ j ∈ (range n).erase i,
        ⟪g i ω - m i ω, g j ω - m j ω⟫) P ∧
        ∫ ω, (∑ i ∈ range n, ∑ j ∈ (range n).erase i,
          ⟪g i ω - m i ω, g j ω - m j ω⟫) ∂P ≤ 0)
    (hcross_m_sum :
      Integrable (fun ω ↦ ∑ i ∈ range n, ⟪∑ k ∈ range n, m k ω, g i ω - m i ω⟫) P ∧
        ∫ ω, (∑ i ∈ range n, ⟪∑ k ∈ range n, m k ω, g i ω - m i ω⟫) ∂P ≤ 0)
    (hvar : ∀ i ∈ range n, ∫ ω, ‖g i ω - m i ω‖ ^ 2 ∂P ≤ ξ * ∫ ω, ‖m i ω‖ ^ 2 ∂P) :
    ∫ ω, ‖∑ i ∈ range n, g i ω‖ ^ 2 ∂P ≤
      ((n : ℝ) + ξ) * ∑ i ∈ range n, ∫ ω, ‖m i ω‖ ^ 2 ∂P := by
  simpa [card_range] using
    second_moment_sum_le_card_add_xi_of_nonpos (range n) hm_sq hδ_sq hsum_m_sq
      hcross_δ_sum hcross_m_sum hvar

/-- **Lemma 2 (, Appendix B ):** Under the relative variance
bound `𝔼[‖g_i^{(s(t,i))} - ∇F(β^{(s(t,i))})‖^2] ≤ ξ * 𝔼[‖∇F(β^{(s(t,i))})‖^2]` and pairwise
uncorrelated zero-mean gradient noise across partitions `i ∈ range n`,
`𝔼[‖∑_{i=0}^{n-1} g_i^{(s(t,i))}‖^2] ≤ (n + ξ) * ∑_{i=0}^{n-1} 𝔼[‖∇F(β^{(s(t,i))})‖^2]`. -/
theorem lemma_fr2 {n : ℕ} {g m : ℕ → Ω → E} {ξ : ℝ}
    (hm_sq : ∀ i ∈ range n, Integrable (fun ω ↦ ‖m i ω‖ ^ 2) P)
    (hδ_sq : ∀ i ∈ range n, Integrable (fun ω ↦ ‖g i ω - m i ω‖ ^ 2) P)
    (hsum_m_sq : Integrable (fun ω ↦ ‖∑ i ∈ range n, m i ω‖ ^ 2) P)
    (hcross_δ : ∀ i ∈ range n, ∀ j ∈ (range n).erase i,
      Integrable (fun ω ↦ ⟪g i ω - m i ω, g j ω - m j ω⟫) P ∧
        ∫ ω, ⟪g i ω - m i ω, g j ω - m j ω⟫ ∂P = 0)
    (hcross_m : ∀ i ∈ range n,
      Integrable (fun ω ↦ ⟪∑ k ∈ range n, m k ω, g i ω - m i ω⟫) P ∧
        ∫ ω, ⟪∑ k ∈ range n, m k ω, g i ω - m i ω⟫ ∂P = 0)
    (hvar : ∀ i ∈ range n, ∫ ω, ‖g i ω - m i ω‖ ^ 2 ∂P ≤ ξ * ∫ ω, ‖m i ω‖ ^ 2 ∂P) :
    ∫ ω, ‖∑ i ∈ range n, g i ω‖ ^ 2 ∂P ≤
      ((n : ℝ) + ξ) * ∑ i ∈ range n, ∫ ω, ‖m i ω‖ ^ 2 ∂P := by
  simpa [card_range] using
    second_moment_sum_le_card_add_xi (range n) hm_sq hδ_sq hsum_m_sq hcross_δ hcross_m hvar

/-- **Lemma 2 ( — Bochner-expectation form on deterministic/conditioned
iterates):** When `∫ ω, g i ω ∂P = gradF (β_s i)` and distinct partition noises are uncorrelated,
`𝔼[‖∑_{i=0}^{n-1} g_i‖^2] ≤ (n + ξ) * ∑_{i=0}^{n-1} ‖∇F(β^{(s(t,i))})‖^2`. -/
theorem lemma_fr2_of_integral_eq [IsProbabilityMeasure P] [CompleteSpace E] {n : ℕ}
    {gradF : E → E} (β_s : ℕ → E) {g : ℕ → Ω → E} {ξ : ℝ}
    (hg_int : ∀ i ∈ range n, Integrable (g i) P)
    (hδ_sq : ∀ i ∈ range n, Integrable (fun ω ↦ ‖g i ω - gradF (β_s i)‖ ^ 2) P)
    (hunbiased : ∀ i ∈ range n, ∫ ω, g i ω ∂P = gradF (β_s i))
    (hcross_δ : ∀ i ∈ range n, ∀ j ∈ (range n).erase i,
      Integrable (fun ω ↦ ⟪g i ω - gradF (β_s i), g j ω - gradF (β_s j)⟫) P ∧
        ∫ ω, ⟪g i ω - gradF (β_s i), g j ω - gradF (β_s j)⟫ ∂P = 0)
    (hvar : ∀ i ∈ range n, ∫ ω, ‖g i ω - gradF (β_s i)‖ ^ 2 ∂P ≤ ξ * ‖gradF (β_s i)‖ ^ 2) :
    ∫ ω, ‖∑ i ∈ range n, g i ω‖ ^ 2 ∂P ≤
      ((n : ℝ) + ξ) * ∑ i ∈ range n, ‖gradF (β_s i)‖ ^ 2 := by
  let m : ℕ → Ω → E := fun i _ ↦ gradF (β_s i)
  have hcross_m :
      ∀ i ∈ range n,
        Integrable (fun ω ↦ ⟪∑ k ∈ range n, m k ω, g i ω - m i ω⟫) P ∧
          ∫ ω, ⟪∑ k ∈ range n, m k ω, g i ω - m i ω⟫ ∂P = 0 := by
    intro i hi
    have hsub : Integrable (fun ω ↦ g i ω - gradF (β_s i)) P :=
      (hg_int i hi).sub (integrable_const _)
    refine ⟨(innerSL ℝ (∑ k ∈ range n, gradF (β_s k))).integrable_comp hsub,
      integral_inner_sub_eq_zero_of_integral_eq (∑ k ∈ range n, gradF (β_s k))
        (hg_int i hi) (hunbiased i hi)⟩
  have hvar' : ∀ i ∈ range n, ∫ ω, ‖g i ω - m i ω‖ ^ 2 ∂P ≤ ξ * ∫ ω, ‖m i ω‖ ^ 2 ∂P := by
    intro i hi
    simpa [m, integral_const, probReal_univ] using hvar i hi
  have hm_sq : ∀ i ∈ range n, Integrable (fun ω ↦ ‖m i ω‖ ^ 2) P :=
    fun i _ ↦ integrable_const (‖gradF (β_s i)‖ ^ 2)
  have hsum_const : Integrable (fun ω : Ω ↦ ‖∑ i ∈ range n, m i ω‖ ^ 2) P :=
    integrable_const (‖∑ i ∈ range n, gradF (β_s i)‖ ^ 2)
  have hmain := lemma_fr2 (m := m) (g := g) hm_sq hδ_sq
    hsum_const hcross_δ hcross_m hvar'
  simpa [m, integral_const, probReal_univ] using hmain

/-- Rescaled second-moment bound for the PGC-FR estimator under non-positive cross expectations. -/
theorem lemma_fr2_estimator_of_nonpos {n : ℕ} {g m : ℕ → Ω → E} {ξ : ℝ}
    (hm_sq : ∀ i ∈ range n, Integrable (fun ω ↦ ‖m i ω‖ ^ 2) P)
    (hδ_sq : ∀ i ∈ range n, Integrable (fun ω ↦ ‖g i ω - m i ω‖ ^ 2) P)
    (hsum_m_sq : Integrable (fun ω ↦ ‖∑ i ∈ range n, m i ω‖ ^ 2) P)
    (hcross_δ_sum :
      Integrable (fun ω ↦ ∑ i ∈ range n, ∑ j ∈ (range n).erase i,
        ⟪g i ω - m i ω, g j ω - m j ω⟫) P ∧
        ∫ ω, (∑ i ∈ range n, ∑ j ∈ (range n).erase i,
          ⟪g i ω - m i ω, g j ω - m j ω⟫) ∂P ≤ 0)
    (hcross_m_sum :
      Integrable (fun ω ↦ ∑ i ∈ range n, ⟪∑ k ∈ range n, m k ω, g i ω - m i ω⟫) P ∧
        ∫ ω, (∑ i ∈ range n, ⟪∑ k ∈ range n, m k ω, g i ω - m i ω⟫) ∂P ≤ 0)
    (hvar : ∀ i ∈ range n, ∫ ω, ‖g i ω - m i ω‖ ^ 2 ∂P ≤ ξ * ∫ ω, ‖m i ω‖ ^ 2 ∂P) :
    ∫ ω, ‖(n : ℝ)⁻¹ • ∑ i ∈ range n, g i ω‖ ^ 2 ∂P ≤
      (((n : ℝ) + ξ) / (n : ℝ) ^ 2) * ∑ i ∈ range n, ∫ ω, ‖m i ω‖ ^ 2 ∂P := by
  have hrew :
      (fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ i ∈ range n, g i ω‖ ^ 2) =
        fun ω ↦ ((n : ℝ) ^ 2)⁻¹ * ‖∑ i ∈ range n, g i ω‖ ^ 2 := by
    ext ω
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)), mul_pow, inv_pow]
  rw [hrew, integral_const_mul]
  have hmul := mul_le_mul_of_nonneg_left
    (lemma_fr2_of_nonpos hm_sq hδ_sq hsum_m_sq hcross_δ_sum hcross_m_sum hvar)
    (inv_nonneg.2 (sq_nonneg (n : ℝ)))
  linarith [show ((n : ℝ) ^ 2)⁻¹ * (((n : ℝ) + ξ) * ∑ i ∈ range n, ∫ ω, ‖m i ω‖ ^ 2 ∂P) =
    (((n : ℝ) + ξ) / (n : ℝ) ^ 2) * ∑ i ∈ range n, ∫ ω, ‖m i ω‖ ^ 2 ∂P by ring]

/-- Rescaled second-moment bound for the PGC-FR estimator
`ˆg^{(t)} = (1 / n) • ∑_{i=0}^{n-1} g_i^{(s(t,i))}` derived from Lemma 2. -/
theorem lemma_fr2_estimator {n : ℕ} {g m : ℕ → Ω → E} {ξ : ℝ}
    (hm_sq : ∀ i ∈ range n, Integrable (fun ω ↦ ‖m i ω‖ ^ 2) P)
    (hδ_sq : ∀ i ∈ range n, Integrable (fun ω ↦ ‖g i ω - m i ω‖ ^ 2) P)
    (hsum_m_sq : Integrable (fun ω ↦ ‖∑ i ∈ range n, m i ω‖ ^ 2) P)
    (hcross_δ : ∀ i ∈ range n, ∀ j ∈ (range n).erase i,
      Integrable (fun ω ↦ ⟪g i ω - m i ω, g j ω - m j ω⟫) P ∧
        ∫ ω, ⟪g i ω - m i ω, g j ω - m j ω⟫ ∂P = 0)
    (hcross_m : ∀ i ∈ range n,
      Integrable (fun ω ↦ ⟪∑ k ∈ range n, m k ω, g i ω - m i ω⟫) P ∧
        ∫ ω, ⟪∑ k ∈ range n, m k ω, g i ω - m i ω⟫ ∂P = 0)
    (hvar : ∀ i ∈ range n, ∫ ω, ‖g i ω - m i ω‖ ^ 2 ∂P ≤ ξ * ∫ ω, ‖m i ω‖ ^ 2 ∂P) :
    ∫ ω, ‖(n : ℝ)⁻¹ • ∑ i ∈ range n, g i ω‖ ^ 2 ∂P ≤
      (((n : ℝ) + ξ) / (n : ℝ) ^ 2) * ∑ i ∈ range n, ∫ ω, ‖m i ω‖ ^ 2 ∂P := by
  have hrew :
      (fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ i ∈ range n, g i ω‖ ^ 2) =
        fun ω ↦ ((n : ℝ) ^ 2)⁻¹ * ‖∑ i ∈ range n, g i ω‖ ^ 2 := by
    ext ω
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)), mul_pow, inv_pow]
  rw [hrew, integral_const_mul]
  have hmul := mul_le_mul_of_nonneg_left
    (lemma_fr2 hm_sq hδ_sq hsum_m_sq hcross_δ hcross_m hvar)
    (inv_nonneg.2 (sq_nonneg (n : ℝ)))
  linarith [show ((n : ℝ) ^ 2)⁻¹ * (((n : ℝ) + ξ) * ∑ i ∈ range n, ∫ ω, ‖m i ω‖ ^ 2 ∂P) =
    (((n : ℝ) + ξ) / (n : ℝ) ^ 2) * ∑ i ∈ range n, ∫ ω, ‖m i ω‖ ^ 2 ∂P by ring]

/-- **Appendix C one-step expected descent inequality (, lines 371–383),
effective second-moment form:** given an estimator second-moment bound
`𝔼[‖ˆg^{(t)}‖^2] ≤ ((n + ξ_eff) / n^2) ∑_i 𝔼[‖∇F(β^{(s(t,i))})‖^2]`, staleness bound `γ`,
variance bound `ξ`, and leave-one-out lower bound `κ`, the update
`β^{(t+1)} = β^{(t)} - η • ˆg^{(t)}` satisfies
`𝔼[F(β^{(t+1)})] ≤ 𝔼[F(β^{(t)})] - (η (1 - γ) / 2) * 𝔼[‖∇F(β^{(t)})‖^2] -
(η / (2 n)) * (1 - L η (n + ξ_eff + 2 κ ξ) / n) * ∑_{i=0}^{n-1} 𝔼[‖∇F(β^{(s(t,i))})‖^2]`. -/
theorem theorem_fr_one_step_descent_of_eff {n : ℕ} (hn : 0 < n) {L η ξ ξ_eff γ κ : ℝ}
    (hη : 0 ≤ η) (hκ : 0 ≤ κ) {F : E → ℝ} {gradF : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {β_t : Ω → E} {β_s g : ℕ → Ω → E}
    (hF_t : Integrable (fun ω ↦ F (β_t ω)) P)
    (hF_next : Integrable (fun ω ↦ F (β_t ω - η • ((n : ℝ)⁻¹ • ∑ i ∈ range n, g i ω))) P)
    (hgrad_t_sq : Integrable (fun ω ↦ ‖gradF (β_t ω)‖ ^ 2) P)
    (hgrad_s_sq : ∀ i ∈ range n, Integrable (fun ω ↦ ‖gradF (β_s i ω)‖ ^ 2) P)
    (hg_sq : ∀ i ∈ range n, Integrable (fun ω ↦ ‖g i ω‖ ^ 2) P)
    (hdiff_s_sq : ∀ i ∈ range n, Integrable (fun ω ↦ ‖gradF (β_t ω) - gradF (β_s i ω)‖ ^ 2) P)
    (hhat_sq : Integrable (fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ i ∈ range n, g i ω‖ ^ 2) P)
    (hhat_var :
      ∫ ω, ‖(n : ℝ)⁻¹ • ∑ i ∈ range n, g i ω‖ ^ 2 ∂P ≤
        (((n : ℝ) + ξ_eff) / (n : ℝ) ^ 2) * ∑ i ∈ range n, ∫ ω, ‖gradF (β_s i ω)‖ ^ 2 ∂P)
    (hcross_t :
      (∀ i ∈ range n, Integrable (fun ω ↦ ⟪gradF (β_t ω), g i ω - gradF (β_s i ω)⟫) P) ∧
        -((κ * L * η / (n : ℝ)) *
            ∑ i ∈ range n, ∫ ω, ‖g i ω - gradF (β_s i ω)‖ ^ 2 ∂P) ≤
          ∑ i ∈ range n, ∫ ω, ⟪gradF (β_t ω), g i ω - gradF (β_s i ω)⟫ ∂P)
    (hvar : ∀ i ∈ range n,
      ∫ ω, ‖g i ω - gradF (β_s i ω)‖ ^ 2 ∂P ≤ ξ * ∫ ω, ‖gradF (β_s i ω)‖ ^ 2 ∂P)
    (hstale : ∀ i ∈ range n,
      ∫ ω, ‖gradF (β_t ω) - gradF (β_s i ω)‖ ^ 2 ∂P ≤ γ * ∫ ω, ‖gradF (β_t ω)‖ ^ 2 ∂P) :
    ∫ ω, F (β_t ω - η • ((n : ℝ)⁻¹ • ∑ i ∈ range n, g i ω)) ∂P ≤
      (∫ ω, F (β_t ω) ∂P) - (η * (1 - γ) / 2) * (∫ ω, ‖gradF (β_t ω)‖ ^ 2 ∂P) -
        (η / (2 * (n : ℝ))) * (1 - L * η * ((n : ℝ) + ξ_eff + 2 * κ * ξ) / (n : ℝ)) *
          ∑ i ∈ range n, ∫ ω, ‖gradF (β_s i ω)‖ ^ 2 ∂P := by
  set gHat : Ω → E := fun ω ↦ (n : ℝ)⁻¹ • ∑ i ∈ range n, g i ω
  have hn_card : (range n).card = n := card_range n
  have hn_pos : 0 < (range n).card := by simpa [hn_card] using hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hdiff_g_int : ∀ i ∈ range n, Integrable (fun ω ↦ ‖gradF (β_t ω) - g i ω‖ ^ 2) P := by
    intro i hi
    have hrew :
        (fun ω ↦ ‖gradF (β_t ω) - g i ω‖ ^ 2) =
          fun ω ↦
            (‖gradF (β_t ω) - gradF (β_s i ω)‖ ^ 2 - ‖gradF (β_s i ω)‖ ^ 2 + ‖g i ω‖ ^ 2) -
              2 * ⟪gradF (β_t ω), g i ω - gradF (β_s i ω)⟫ := by
      ext ω
      exact norm_sub_sq_decomp_single (gradF (β_t ω)) (gradF (β_s i ω)) (g i ω)
    rw [hrew]
    exact integrable_sub_fn
      (integrable_add_fn (integrable_sub_fn (hdiff_s_sq i hi) (hgrad_s_sq i hi)) (hg_sq i hi))
      ((hcross_t.1 i hi).const_mul 2)
  have hpt :
      ∀ ω,
        F (β_t ω - η • gHat ω) ≤
          F (β_t ω) - (η / 2) * ‖gradF (β_t ω)‖ ^ 2 -
            (η / (2 * (n : ℝ))) * (∑ i ∈ range n, ‖g i ω‖ ^ 2) +
            (η / (2 * (n : ℝ))) * (∑ i ∈ range n, ‖gradF (β_t ω) - g i ω‖ ^ 2) +
            (L * η ^ 2 / 2) * ‖gHat ω‖ ^ 2 := by
    intro ω
    have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq (β_t ω) (β_t ω - η • gHat ω)
    have hsub : (β_t ω - η • gHat ω) - β_t ω = -(η • gHat ω) := by abel
    rw [hsub] at hdesc
    have hpol := avg_step_polarization (range n) hn_pos η L (gradF (β_t ω)) (fun i ↦ g i ω)
    simp only [hn_card] at hpol
    linarith
  have hi1 : Integrable (fun ω ↦ F (β_t ω) - (η / 2) * ‖gradF (β_t ω)‖ ^ 2) P :=
    integrable_sub_fn hF_t (hgrad_t_sq.const_mul _)
  have hi2 :
      Integrable (fun ω ↦
        F (β_t ω) - (η / 2) * ‖gradF (β_t ω)‖ ^ 2 -
          (η / (2 * (n : ℝ))) * (∑ i ∈ range n, ‖g i ω‖ ^ 2)) P :=
    integrable_sub_fn hi1 ((integrable_sum_finset (range n) hg_sq).const_mul _)
  have hi3 :
      Integrable (fun ω ↦
        F (β_t ω) - (η / 2) * ‖gradF (β_t ω)‖ ^ 2 -
          (η / (2 * (n : ℝ))) * (∑ i ∈ range n, ‖g i ω‖ ^ 2) +
          (η / (2 * (n : ℝ))) * (∑ i ∈ range n, ‖gradF (β_t ω) - g i ω‖ ^ 2)) P :=
    integrable_add_fn hi2 ((integrable_sum_finset (range n) hdiff_g_int).const_mul _)
  have hint_rhs :
      Integrable (fun ω ↦
        F (β_t ω) - (η / 2) * ‖gradF (β_t ω)‖ ^ 2 -
          (η / (2 * (n : ℝ))) * (∑ i ∈ range n, ‖g i ω‖ ^ 2) +
          (η / (2 * (n : ℝ))) * (∑ i ∈ range n, ‖gradF (β_t ω) - g i ω‖ ^ 2) +
          (L * η ^ 2 / 2) * ‖gHat ω‖ ^ 2) P :=
    integrable_add_fn hi3 (hhat_sq.const_mul _)
  have hint_step := integral_mono hF_next hint_rhs hpt
  rw [integral_add_fn hi3 (hhat_sq.const_mul _),
    integral_add_fn hi2 ((integrable_sum_finset (range n) hdiff_g_int).const_mul _),
    integral_sub_fn hi1 ((integrable_sum_finset (range n) hg_sq).const_mul _),
    integral_sub_fn hF_t (hgrad_t_sq.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sum_finset (range n) hg_sq, integral_sum_finset (range n) hdiff_g_int] at hint_step
  have hpart :
      ∀ i ∈ range n,
        ∫ ω, ‖gradF (β_t ω) - g i ω‖ ^ 2 ∂P =
          (∫ ω, ‖gradF (β_t ω) - gradF (β_s i ω)‖ ^ 2 ∂P) -
            (∫ ω, ‖gradF (β_s i ω)‖ ^ 2 ∂P) + (∫ ω, ‖g i ω‖ ^ 2 ∂P) -
            2 * ∫ ω, ⟪gradF (β_t ω), g i ω - gradF (β_s i ω)⟫ ∂P := by
    intro i hi
    have hrew :
        (fun ω ↦ ‖gradF (β_t ω) - g i ω‖ ^ 2) =
          fun ω ↦
            (‖gradF (β_t ω) - gradF (β_s i ω)‖ ^ 2 - ‖gradF (β_s i ω)‖ ^ 2 + ‖g i ω‖ ^ 2) -
              2 * ⟪gradF (β_t ω), g i ω - gradF (β_s i ω)⟫ := by
      ext ω
      exact norm_sub_sq_decomp_single (gradF (β_t ω)) (gradF (β_s i ω)) (g i ω)
    have ha := integrable_sub_fn (hdiff_s_sq i hi) (hgrad_s_sq i hi)
    have hb := integrable_add_fn ha (hg_sq i hi)
    rw [hrew, integral_sub_fn hb ((hcross_t.1 i hi).const_mul 2),
      integral_add_fn ha (hg_sq i hi), integral_sub_fn (hdiff_s_sq i hi) (hgrad_s_sq i hi),
      integral_const_mul]
  have hsum_part :
      ∑ i ∈ range n, ∫ ω, ‖gradF (β_t ω) - g i ω‖ ^ 2 ∂P =
        (∑ i ∈ range n, ∫ ω, ‖gradF (β_t ω) - gradF (β_s i ω)‖ ^ 2 ∂P) -
          (∑ i ∈ range n, ∫ ω, ‖gradF (β_s i ω)‖ ^ 2 ∂P) +
          (∑ i ∈ range n, ∫ ω, ‖g i ω‖ ^ 2 ∂P) -
          2 * ∑ i ∈ range n, ∫ ω, ⟪gradF (β_t ω), g i ω - gradF (β_s i ω)⟫ ∂P := by
    rw [sum_congr rfl hpart, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  have hL : 0 ≤ L := hsmooth.nonneg
  have hvar_sum :
      ∑ i ∈ range n, ∫ ω, ‖g i ω - gradF (β_s i ω)‖ ^ 2 ∂P ≤
        ξ * ∑ i ∈ range n, ∫ ω, ‖gradF (β_s i ω)‖ ^ 2 ∂P := by
    rw [mul_sum]
    exact sum_le_sum hvar
  have hloo_bound :
      -2 * ∑ i ∈ range n, ∫ ω, ⟪gradF (β_t ω), g i ω - gradF (β_s i ω)⟫ ∂P ≤
        2 * (κ * L * η / (n : ℝ)) *
          (ξ * ∑ i ∈ range n, ∫ ω, ‖gradF (β_s i ω)‖ ^ 2 ∂P) := by
    have hc_nonneg : 0 ≤ 2 * (κ * L * η / (n : ℝ)) := by positivity
    have h1 :
        -2 * ∑ i ∈ range n, ∫ ω, ⟪gradF (β_t ω), g i ω - gradF (β_s i ω)⟫ ∂P ≤
          2 * (κ * L * η / (n : ℝ)) *
            ∑ i ∈ range n, ∫ ω, ‖g i ω - gradF (β_s i ω)‖ ^ 2 ∂P := by
      linarith [hcross_t.2]
    exact h1.trans (mul_le_mul_of_nonneg_left hvar_sum hc_nonneg)
  have hsum_stale :
      ∑ i ∈ range n, ∫ ω, ‖gradF (β_t ω) - gradF (β_s i ω)‖ ^ 2 ∂P ≤
        (n : ℝ) * γ * ∫ ω, ‖gradF (β_t ω)‖ ^ 2 ∂P := by
    calc ∑ i ∈ range n, ∫ ω, ‖gradF (β_t ω) - gradF (β_s i ω)‖ ^ 2 ∂P
        ≤ ∑ _i ∈ range n, (γ * ∫ ω, ‖gradF (β_t ω)‖ ^ 2 ∂P) := sum_le_sum hstale
      _ = (n : ℝ) * γ * ∫ ω, ‖gradF (β_t ω)‖ ^ 2 ∂P := by
          rw [sum_const, card_range, nsmul_eq_mul]; ring
  have hη_div_nonneg : 0 ≤ η / (2 * (n : ℝ)) := by positivity
  have hLη_nonneg : 0 ≤ L * η ^ 2 / 2 := by positivity
  have hmul_sum :
      (η / (2 * (n : ℝ))) * (∑ i ∈ range n, ∫ ω, ‖gradF (β_t ω) - g i ω‖ ^ 2 ∂P) ≤
        (η / (2 * (n : ℝ))) *
          ((n : ℝ) * γ * (∫ ω, ‖gradF (β_t ω)‖ ^ 2 ∂P) -
            (∑ i ∈ range n, ∫ ω, ‖gradF (β_s i ω)‖ ^ 2 ∂P) +
            (∑ i ∈ range n, ∫ ω, ‖g i ω‖ ^ 2 ∂P) +
            2 * (κ * L * η / (n : ℝ)) *
              (ξ * ∑ i ∈ range n, ∫ ω, ‖gradF (β_s i ω)‖ ^ 2 ∂P)) := by
    refine mul_le_mul_of_nonneg_left ?_ hη_div_nonneg
    rw [hsum_part]
    linarith [hsum_stale, hloo_bound]
  have hmul_hat := mul_le_mul_of_nonneg_left hhat_var hLη_nonneg
  have halg :
      (∫ ω, F (β_t ω) ∂P) - η / 2 * (∫ ω, ‖gradF (β_t ω)‖ ^ 2 ∂P) -
        η / (2 * (n : ℝ)) * (∑ i ∈ range n, ∫ ω, ‖g i ω‖ ^ 2 ∂P) +
        η / (2 * (n : ℝ)) *
          ((n : ℝ) * γ * (∫ ω, ‖gradF (β_t ω)‖ ^ 2 ∂P) -
            (∑ i ∈ range n, ∫ ω, ‖gradF (β_s i ω)‖ ^ 2 ∂P) +
            (∑ i ∈ range n, ∫ ω, ‖g i ω‖ ^ 2 ∂P) +
            2 * (κ * L * η / (n : ℝ)) *
              (ξ * ∑ i ∈ range n, ∫ ω, ‖gradF (β_s i ω)‖ ^ 2 ∂P)) +
        L * η ^ 2 / 2 *
          ((((n : ℝ) + ξ_eff) / (n : ℝ) ^ 2) * ∑ i ∈ range n, ∫ ω, ‖gradF (β_s i ω)‖ ^ 2 ∂P) =
      (∫ ω, F (β_t ω) ∂P) - (η * (1 - γ) / 2) * (∫ ω, ‖gradF (β_t ω)‖ ^ 2 ∂P) -
        (η / (2 * (n : ℝ))) * (1 - L * η * ((n : ℝ) + ξ_eff + 2 * κ * ξ) / (n : ℝ)) *
          ∑ i ∈ range n, ∫ ω, ‖gradF (β_s i ω)‖ ^ 2 ∂P := by
    field_simp
    ring
  linarith

/-- **Appendix C one-step expected descent inequality (, lines 371–383),
generalized to allow leave-one-out gradient-noise correlation bounded by `κ * L * η / n`:**
under `L`-smoothness of `F`, non-positive total Lemma 2 cross expectations, variance bound `ξ`,
staleness bound `γ`, and leave-one-out lower bound
`-((κ * L * η / n) * ∑_i 𝔼[‖δ_i‖^2]) ≤ ∑_i 𝔼[⟪∇F(β_t), δ_i⟫]`,
the PGC-FR update `β^{(t+1)} = β^{(t)} - η • ˆg^{(t)}` satisfies
`𝔼[F(β^{(t+1)})] ≤ 𝔼[F(β^{(t)})] - (η (1 - γ) / 2) * 𝔼[‖∇F(β^{(t)})‖^2] -
(η / (2 n)) * (1 - L η (n + (1 + 2 κ) ξ) / n) * ∑_{i=0}^{n-1} 𝔼[‖∇F(β^{(s(t,i))})‖^2]`. -/
theorem theorem_fr_one_step_descent {n : ℕ} (hn : 0 < n) {L η ξ γ κ : ℝ} (hη : 0 ≤ η)
    (hκ : 0 ≤ κ) {F : E → ℝ} {gradF : E → E} (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {β_t : Ω → E} {β_s g : ℕ → Ω → E}
    (hF_t : Integrable (fun ω ↦ F (β_t ω)) P)
    (hF_next : Integrable (fun ω ↦ F (β_t ω - η • ((n : ℝ)⁻¹ • ∑ i ∈ range n, g i ω))) P)
    (hgrad_t_sq : Integrable (fun ω ↦ ‖gradF (β_t ω)‖ ^ 2) P)
    (hgrad_s_sq : ∀ i ∈ range n, Integrable (fun ω ↦ ‖gradF (β_s i ω)‖ ^ 2) P)
    (hg_sq : ∀ i ∈ range n, Integrable (fun ω ↦ ‖g i ω‖ ^ 2) P)
    (hdiff_s_sq : ∀ i ∈ range n, Integrable (fun ω ↦ ‖gradF (β_t ω) - gradF (β_s i ω)‖ ^ 2) P)
    (hδ_sq : ∀ i ∈ range n, Integrable (fun ω ↦ ‖g i ω - gradF (β_s i ω)‖ ^ 2) P)
    (hsum_m_sq : Integrable (fun ω ↦ ‖∑ i ∈ range n, gradF (β_s i ω)‖ ^ 2) P)
    (hhat_sq : Integrable (fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ i ∈ range n, g i ω‖ ^ 2) P)
    (hcross_t :
      (∀ i ∈ range n, Integrable (fun ω ↦ ⟪gradF (β_t ω), g i ω - gradF (β_s i ω)⟫) P) ∧
        -((κ * L * η / (n : ℝ)) *
            ∑ i ∈ range n, ∫ ω, ‖g i ω - gradF (β_s i ω)‖ ^ 2 ∂P) ≤
          ∑ i ∈ range n, ∫ ω, ⟪gradF (β_t ω), g i ω - gradF (β_s i ω)⟫ ∂P)
    (hcross_δ_sum :
      Integrable (fun ω ↦ ∑ i ∈ range n, ∑ j ∈ (range n).erase i,
        ⟪g i ω - gradF (β_s i ω), g j ω - gradF (β_s j ω)⟫) P ∧
        ∫ ω, (∑ i ∈ range n, ∑ j ∈ (range n).erase i,
          ⟪g i ω - gradF (β_s i ω), g j ω - gradF (β_s j ω)⟫) ∂P ≤ 0)
    (hcross_m_sum :
      Integrable (fun ω ↦ ∑ i ∈ range n,
        ⟪∑ k ∈ range n, gradF (β_s k ω), g i ω - gradF (β_s i ω)⟫) P ∧
        ∫ ω, (∑ i ∈ range n,
          ⟪∑ k ∈ range n, gradF (β_s k ω), g i ω - gradF (β_s i ω)⟫) ∂P ≤ 0)
    (hvar : ∀ i ∈ range n,
      ∫ ω, ‖g i ω - gradF (β_s i ω)‖ ^ 2 ∂P ≤ ξ * ∫ ω, ‖gradF (β_s i ω)‖ ^ 2 ∂P)
    (hstale : ∀ i ∈ range n,
      ∫ ω, ‖gradF (β_t ω) - gradF (β_s i ω)‖ ^ 2 ∂P ≤ γ * ∫ ω, ‖gradF (β_t ω)‖ ^ 2 ∂P) :
    let gHat : Ω → E := fun ω ↦ (n : ℝ)⁻¹ • ∑ i ∈ range n, g i ω
    ∫ ω, F (β_t ω - η • gHat ω) ∂P ≤
      (∫ ω, F (β_t ω) ∂P) - (η * (1 - γ) / 2) * (∫ ω, ‖gradF (β_t ω)‖ ^ 2 ∂P) -
        (η / (2 * (n : ℝ))) * (1 - L * η * ((n : ℝ) + (1 + 2 * κ) * ξ) / (n : ℝ)) *
          ∑ i ∈ range n, ∫ ω, ‖gradF (β_s i ω)‖ ^ 2 ∂P := by
  have hhat_var := lemma_fr2_estimator_of_nonpos hgrad_s_sq hδ_sq hsum_m_sq
    hcross_δ_sum hcross_m_sum hvar
  have heff := theorem_fr_one_step_descent_of_eff hn hη hκ hsmooth hF_t hF_next hgrad_t_sq
    hgrad_s_sq hg_sq hdiff_s_sq hhat_sq hhat_var hcross_t hvar hstale
  simpa only [show (n : ℝ) + ξ + 2 * κ * ξ = (n : ℝ) + (1 + 2 * κ) * ξ by ring] using heff

/-- **Theorem 1 ( — general `ξ_eff` and `κ` form):** proves the geometric
contraction bound `(1 - η * lam * (1 - γ)) ^ t * (F β₀ - F βStar)` for
`0 ≤ η ≤ 1 / (n * L * (n + ξ))` whenever `n + ξ_eff + 2 * κ * ξ ≤ n ^ 2 * (n + ξ)`. -/
theorem theorem_fr_general_lr_of_eff [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {lam L ξ ξ_eff γ η κ : ℝ}
    (hlam : 0 < lam) (hL : 0 < L) (hξ0 : 0 ≤ ξ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hη0 : 0 ≤ η) (hκ0 : 0 ≤ κ)
    (hη_le : η ≤ 1 / ((n : ℝ) * L * ((n : ℝ) + ξ)))
    (hκ_bd : (n : ℝ) + ξ_eff + 2 * κ * ξ ≤ (n : ℝ) ^ 2 * ((n : ℝ) + ξ))
    {F : E → ℝ} {gradF : E → E} {βStar β₀ : E}
    (hconv : StrongConvexOn univ lam F) (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {β : ℕ → Ω → E} {s : ℕ → ℕ → ℕ} {g : ℕ → ℕ → Ω → E}
    (hβ0 : ∀ ω, β 0 ω = β₀)
    (hstep : ∀ t ω, β (t + 1) ω = β t ω - η • ((n : ℝ)⁻¹ • ∑ i ∈ range n, g (s t i) i ω))
    (hF_int : ∀ t, Integrable (fun ω ↦ F (β t ω)) P)
    (hgrad_sq : ∀ t, Integrable (fun ω ↦ ‖gradF (β t ω)‖ ^ 2) P)
    (hg_sq : ∀ t, ∀ i ∈ range n, Integrable (fun ω ↦ ‖g (s t i) i ω‖ ^ 2) P)
    (hdiff_s_sq : ∀ t, ∀ i ∈ range n,
      Integrable (fun ω ↦ ‖gradF (β t ω) - gradF (β (s t i) ω)‖ ^ 2) P)
    (hhat_sq : ∀ t, Integrable (fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ i ∈ range n, g (s t i) i ω‖ ^ 2) P)
    (hhat_var : ∀ t,
      ∫ ω, ‖(n : ℝ)⁻¹ • ∑ i ∈ range n, g (s t i) i ω‖ ^ 2 ∂P ≤
        (((n : ℝ) + ξ_eff) / (n : ℝ) ^ 2) *
          ∑ i ∈ range n, ∫ ω, ‖gradF (β (s t i) ω)‖ ^ 2 ∂P)
    (hcross_t : ∀ t,
      (∀ i ∈ range n,
        Integrable (fun ω ↦ ⟪gradF (β t ω), g (s t i) i ω - gradF (β (s t i) ω)⟫) P) ∧
        -((κ * L * η / (n : ℝ)) *
            ∑ i ∈ range n, ∫ ω, ‖g (s t i) i ω - gradF (β (s t i) ω)‖ ^ 2 ∂P) ≤
          ∑ i ∈ range n, ∫ ω, ⟪gradF (β t ω), g (s t i) i ω - gradF (β (s t i) ω)⟫ ∂P)
    (hvar : ∀ t, ∀ i ∈ range n,
      ∫ ω, ‖g (s t i) i ω - gradF (β (s t i) ω)‖ ^ 2 ∂P ≤
        ξ * ∫ ω, ‖gradF (β (s t i) ω)‖ ^ 2 ∂P)
    (hstale : ∀ t, ∀ i ∈ range n,
      ∫ ω, ‖gradF (β t ω) - gradF (β (s t i) ω)‖ ^ 2 ∂P ≤
        γ * ∫ ω, ‖gradF (β t ω)‖ ^ 2 ∂P)
    (t : ℕ) :
    (∫ ω, F (β t ω) ∂P) - F βStar ≤
      (1 - η * lam * (1 - γ)) ^ t * (F β₀ - F βStar) := by
  by_cases hsub : Subsingleton E
  · have hconst : ∀ ω, F (β t ω) = F βStar := fun ω ↦
      congrArg F (Subsingleton.elim (β t ω) βStar)
    have h0 : F β₀ = F βStar := congrArg F (Subsingleton.elim β₀ βStar)
    simp [hconst, h0, integral_const, probReal_univ]
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.1 hsub
    have hlamL : lam ≤ L := hconv.le_of_hasLipschitzGrad hsmooth
    have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 hn
    have hnξ_pos : 0 < (n : ℝ) + ξ := by linarith
    have hden_pos : 0 < (n : ℝ) * L * ((n : ℝ) + ξ) := by positivity
    have hcoeff_nonneg :
        0 ≤ 1 - L * η * ((n : ℝ) + ξ_eff + 2 * κ * ξ) / (n : ℝ) := by
      by_cases hneg : 0 ≤ (n : ℝ) + ξ_eff + 2 * κ * ξ
      · have h1 :
            L * η * ((n : ℝ) + ξ_eff + 2 * κ * ξ) ≤
              ((n : ℝ) + ξ_eff + 2 * κ * ξ) / ((n : ℝ) * ((n : ℝ) + ξ)) := by
          have hmul := mul_le_mul_of_nonneg_right hη_le
            (mul_nonneg hL.le hneg : 0 ≤ L * ((n : ℝ) + ξ_eff + 2 * κ * ξ))
          have hL_ne : L ≠ 0 := hL.ne'
          have hnξ_ne : (n : ℝ) + ξ ≠ 0 := hnξ_pos.ne'
          have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
          have hrew :
              1 / ((n : ℝ) * L * ((n : ℝ) + ξ)) * (L * ((n : ℝ) + ξ_eff + 2 * κ * ξ)) =
                ((n : ℝ) + ξ_eff + 2 * κ * ξ) / ((n : ℝ) * ((n : ℝ) + ξ)) := by
            field_simp
          linarith
        have h2 :
            ((n : ℝ) + ξ_eff + 2 * κ * ξ) / ((n : ℝ) * ((n : ℝ) + ξ)) ≤ (n : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          linarith [show (n : ℝ) * ((n : ℝ) * ((n : ℝ) + ξ)) = (n : ℝ) ^ 2 * ((n : ℝ) + ξ) by ring]
        have hdiv : L * η * ((n : ℝ) + ξ_eff + 2 * κ * ξ) / (n : ℝ) ≤ 1 :=
          (div_le_one hn_pos).2 (h1.trans h2)
        linarith
      · have hmul_nonpos : L * η * ((n : ℝ) + ξ_eff + 2 * κ * ξ) / (n : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hL.le hη0) (le_of_not_ge hneg)) hn_pos.le
        linarith
    have hfactor_nonneg : 0 ≤ 1 - η * lam * (1 - γ) := by
      have h1γ_nonneg : 0 ≤ 1 - γ := by linarith
      have h1 : η * lam * (1 - γ) ≤ η * lam * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : η * lam ≤ η * L := mul_le_mul_of_nonneg_left hlamL hη0
      have h3 : η * L ≤ 1 := by
        have hden_ge : L ≤ (n : ℝ) * L * ((n : ℝ) + ξ) := by
          have : 1 ≤ (n : ℝ) * ((n : ℝ) + ξ) := by nlinarith
          nlinarith
        have hηL : η * L ≤ L / ((n : ℝ) * L * ((n : ℝ) + ξ)) := by
          have := mul_le_mul_of_nonneg_right hη_le hL.le
          simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
        have hdiv_le : L / ((n : ℝ) * L * ((n : ℝ) + ξ)) ≤ 1 :=
          (div_le_one hden_pos).2 hden_ge
        linarith
      linarith
    induction t with
    | zero =>
      simp [hβ0, integral_const, probReal_univ]
    | succ t ih =>
      have hF_next :
          Integrable (fun ω ↦ F (β t ω - η • ((n : ℝ)⁻¹ • ∑ i ∈ range n, g (s t i) i ω))) P := by
        simpa [← hstep t] using hF_int (t + 1)
      have hone_step := theorem_fr_one_step_descent_of_eff hn hη0 hκ0 hsmooth (hF_int t) hF_next
        (hgrad_sq t) (fun i _ ↦ hgrad_sq (s t i)) (hg_sq t) (hdiff_s_sq t) (hhat_sq t)
        (hhat_var t) (hcross_t t) (hvar t) (hstale t)
      have hrew_next :
          (∫ ω, F (β (t + 1) ω) ∂P) =
            ∫ ω, F (β t ω - η • ((n : ℝ)⁻¹ • ∑ i ∈ range n, g (s t i) i ω)) ∂P := by
        congr 1; ext ω; rw [hstep t ω]
      rw [hrew_next]
      have hsum_nonneg : 0 ≤ ∑ i ∈ range n, ∫ ω, ‖gradF (β (s t i) ω)‖ ^ 2 ∂P :=
        sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      have hdrop :
          0 ≤ (η / (2 * (n : ℝ))) * (1 - L * η * ((n : ℝ) + ξ_eff + 2 * κ * ξ) / (n : ℝ)) *
            ∑ i ∈ range n, ∫ ω, ‖gradF (β (s t i) ω)‖ ^ 2 ∂P := by
        positivity
      have hpl :
          2 * lam * ((∫ ω, F (β t ω) ∂P) - F βStar) ≤ ∫ ω, ‖gradF (β t ω)‖ ^ 2 ∂P := by
        have hpt_pl : ∀ ω, 2 * lam * (F (β t ω) - F βStar) ≤ ‖gradF (β t ω)‖ ^ 2 := fun ω ↦
          two_mul_sub_le_norm_grad_sq_of_strongConvexOn hlam hconv hsmooth.hasFDerivAt (β t ω) βStar
        have hint_lhs : Integrable (fun ω ↦ 2 * lam * (F (β t ω) - F βStar)) P :=
          ((hF_int t).sub (integrable_const _)).const_mul (2 * lam)
        have hmono := integral_mono hint_lhs (hgrad_sq t) hpt_pl
        simpa [integral_const_mul, integral_sub (hF_int t) (integrable_const _),
          integral_const, probReal_univ] using hmono
      have h1γ : 0 ≤ η * (1 - γ) / 2 := by
        have : 0 ≤ 1 - γ := by linarith
        positivity
      have hpl_scaled := mul_le_mul_of_nonneg_left hpl h1γ
      have hstep_gap :
          (∫ ω, F (β t ω - η • ((n : ℝ)⁻¹ • ∑ i ∈ range n, g (s t i) i ω)) ∂P) - F βStar ≤
            (1 - η * lam * (1 - γ)) * ((∫ ω, F (β t ω) ∂P) - F βStar) := by
        linarith
      calc (∫ ω, F (β t ω - η • ((n : ℝ)⁻¹ • ∑ i ∈ range n, g (s t i) i ω)) ∂P) - F βStar
          ≤ (1 - η * lam * (1 - γ)) * ((∫ ω, F (β t ω) ∂P) - F βStar) := hstep_gap
        _ ≤ (1 - η * lam * (1 - γ)) * ((1 - η * lam * (1 - γ)) ^ t * (F β₀ - F βStar)) :=
            mul_le_mul_of_nonneg_left ih hfactor_nonneg
        _ = (1 - η * lam * (1 - γ)) ^ (t + 1) * (F β₀ - F βStar) := by
            rw [pow_succ']; ring

/-- **Theorem 1 ( — general `κ` form):** proves the geometric contraction bound
`(1 - η * lam * (1 - γ)) ^ t * (F β₀ - F βStar)` for `0 ≤ ξ`,
`0 ≤ η ≤ 1 / (n * L * (n + ξ))`, and arbitrary `βStar : E` whenever
`n + (1 + 2 * κ) * ξ ≤ n ^ 2 * (n + ξ)`. -/
theorem theorem_fr_general_lr_of_kappa [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {lam L ξ γ η κ : ℝ}
    (hlam : 0 < lam) (hL : 0 < L) (hξ0 : 0 ≤ ξ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hη0 : 0 ≤ η) (hκ0 : 0 ≤ κ)
    (hη_le : η ≤ 1 / ((n : ℝ) * L * ((n : ℝ) + ξ)))
    (hκ_bd : (n : ℝ) + (1 + 2 * κ) * ξ ≤ (n : ℝ) ^ 2 * ((n : ℝ) + ξ))
    {F : E → ℝ} {gradF : E → E} {βStar β₀ : E}
    (hconv : StrongConvexOn univ lam F) (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {β : ℕ → Ω → E} {s : ℕ → ℕ → ℕ} {g : ℕ → ℕ → Ω → E}
    (hβ0 : ∀ ω, β 0 ω = β₀)
    (hstep : ∀ t ω, β (t + 1) ω = β t ω - η • ((n : ℝ)⁻¹ • ∑ i ∈ range n, g (s t i) i ω))
    (hF_int : ∀ t, Integrable (fun ω ↦ F (β t ω)) P)
    (hgrad_sq : ∀ t, Integrable (fun ω ↦ ‖gradF (β t ω)‖ ^ 2) P)
    (hg_sq : ∀ t, ∀ i ∈ range n, Integrable (fun ω ↦ ‖g (s t i) i ω‖ ^ 2) P)
    (hdiff_s_sq : ∀ t, ∀ i ∈ range n,
      Integrable (fun ω ↦ ‖gradF (β t ω) - gradF (β (s t i) ω)‖ ^ 2) P)
    (hδ_sq : ∀ t, ∀ i ∈ range n,
      Integrable (fun ω ↦ ‖g (s t i) i ω - gradF (β (s t i) ω)‖ ^ 2) P)
    (hsum_m_sq : ∀ t, Integrable (fun ω ↦ ‖∑ i ∈ range n, gradF (β (s t i) ω)‖ ^ 2) P)
    (hhat_sq : ∀ t, Integrable (fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ i ∈ range n, g (s t i) i ω‖ ^ 2) P)
    (hcross_t : ∀ t,
      (∀ i ∈ range n,
        Integrable (fun ω ↦ ⟪gradF (β t ω), g (s t i) i ω - gradF (β (s t i) ω)⟫) P) ∧
        -((κ * L * η / (n : ℝ)) *
            ∑ i ∈ range n, ∫ ω, ‖g (s t i) i ω - gradF (β (s t i) ω)‖ ^ 2 ∂P) ≤
          ∑ i ∈ range n, ∫ ω, ⟪gradF (β t ω), g (s t i) i ω - gradF (β (s t i) ω)⟫ ∂P)
    (hcross_δ_sum : ∀ t,
      Integrable (fun ω ↦ ∑ i ∈ range n, ∑ j ∈ (range n).erase i,
        ⟪g (s t i) i ω - gradF (β (s t i) ω), g (s t j) j ω - gradF (β (s t j) ω)⟫) P ∧
        ∫ ω, (∑ i ∈ range n, ∑ j ∈ (range n).erase i,
          ⟪g (s t i) i ω - gradF (β (s t i) ω), g (s t j) j ω - gradF (β (s t j) ω)⟫) ∂P ≤ 0)
    (hcross_m_sum : ∀ t,
      Integrable (fun ω ↦ ∑ i ∈ range n,
        ⟪∑ k ∈ range n, gradF (β (s t k) ω), g (s t i) i ω - gradF (β (s t i) ω)⟫) P ∧
        ∫ ω, (∑ i ∈ range n,
          ⟪∑ k ∈ range n, gradF (β (s t k) ω), g (s t i) i ω - gradF (β (s t i) ω)⟫) ∂P ≤ 0)
    (hvar : ∀ t, ∀ i ∈ range n,
      ∫ ω, ‖g (s t i) i ω - gradF (β (s t i) ω)‖ ^ 2 ∂P ≤
        ξ * ∫ ω, ‖gradF (β (s t i) ω)‖ ^ 2 ∂P)
    (hstale : ∀ t, ∀ i ∈ range n,
      ∫ ω, ‖gradF (β t ω) - gradF (β (s t i) ω)‖ ^ 2 ∂P ≤
        γ * ∫ ω, ‖gradF (β t ω)‖ ^ 2 ∂P)
    (t : ℕ) :
    (∫ ω, F (β t ω) ∂P) - F βStar ≤
      (1 - η * lam * (1 - γ)) ^ t * (F β₀ - F βStar) := by
  have hhat_var :
      ∀ k,
        ∫ ω, ‖(n : ℝ)⁻¹ • ∑ i ∈ range n, g (s k i) i ω‖ ^ 2 ∂P ≤
          (((n : ℝ) + ξ) / (n : ℝ) ^ 2) *
            ∑ i ∈ range n, ∫ ω, ‖gradF (β (s k i) ω)‖ ^ 2 ∂P :=
    fun k ↦ lemma_fr2_estimator_of_nonpos (fun i _ ↦ hgrad_sq (s k i)) (hδ_sq k) (hsum_m_sq k)
      (hcross_δ_sum k) (hcross_m_sum k) (hvar k)
  have hκ_bd' : (n : ℝ) + ξ + 2 * κ * ξ ≤ (n : ℝ) ^ 2 * ((n : ℝ) + ξ) := by
    linarith [hκ_bd]
  exact theorem_fr_general_lr_of_eff hn hlam hL hξ0 hγ0 hγ1 hη0 hκ0 hη_le hκ_bd'
    hconv hsmooth hβ0 hstep hF_int hgrad_sq hg_sq hdiff_s_sq hhat_sq hhat_var
    hcross_t hvar hstale t

/-- **Theorem 1 (, Appendix C  — general learning-rate form
for `n ≥ 2`):** Under `lam`-strong convexity (`0 < lam`), `L`-smoothness (`0 < L`), relative
variance bound `0 ≤ ξ`, staleness bound `γ ∈ [0, 1)`, non-positive Lemma 2 cross expectations,
and the leave-one-out gradient-noise bound (`κ = 1`), for any learning rate
`0 ≤ η ≤ 1 / (n * L * (n + ξ))` and arbitrary `β^* : E`, the PGC-FR iterates satisfy
`𝔼[F(β^{(t)})] - F(β^*) ≤ (1 - η * lam * (1 - γ)) ^ t * (F(β^{(0)}) - F(β^*))`. -/
theorem theorem_fr_general_lr [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n) {lam L ξ γ η : ℝ}
    (hlam : 0 < lam) (hL : 0 < L) (hξ0 : 0 ≤ ξ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hη0 : 0 ≤ η)
    (hη_le : η ≤ 1 / ((n : ℝ) * L * ((n : ℝ) + ξ)))
    {F : E → ℝ} {gradF : E → E} {βStar β₀ : E}
    (hconv : StrongConvexOn univ lam F) (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {β : ℕ → Ω → E} {s : ℕ → ℕ → ℕ} {g : ℕ → ℕ → Ω → E}
    (hβ0 : ∀ ω, β 0 ω = β₀)
    (hstep : ∀ t ω, β (t + 1) ω = β t ω - η • ((n : ℝ)⁻¹ • ∑ i ∈ range n, g (s t i) i ω))
    (hF_int : ∀ t, Integrable (fun ω ↦ F (β t ω)) P)
    (hgrad_sq : ∀ t, Integrable (fun ω ↦ ‖gradF (β t ω)‖ ^ 2) P)
    (hg_sq : ∀ t, ∀ i ∈ range n, Integrable (fun ω ↦ ‖g (s t i) i ω‖ ^ 2) P)
    (hdiff_s_sq : ∀ t, ∀ i ∈ range n,
      Integrable (fun ω ↦ ‖gradF (β t ω) - gradF (β (s t i) ω)‖ ^ 2) P)
    (hδ_sq : ∀ t, ∀ i ∈ range n,
      Integrable (fun ω ↦ ‖g (s t i) i ω - gradF (β (s t i) ω)‖ ^ 2) P)
    (hsum_m_sq : ∀ t, Integrable (fun ω ↦ ‖∑ i ∈ range n, gradF (β (s t i) ω)‖ ^ 2) P)
    (hhat_sq : ∀ t, Integrable (fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ i ∈ range n, g (s t i) i ω‖ ^ 2) P)
    (hcross_t : ∀ t,
      (∀ i ∈ range n,
        Integrable (fun ω ↦ ⟪gradF (β t ω), g (s t i) i ω - gradF (β (s t i) ω)⟫) P) ∧
        -((1 * L * η / (n : ℝ)) *
            ∑ i ∈ range n, ∫ ω, ‖g (s t i) i ω - gradF (β (s t i) ω)‖ ^ 2 ∂P) ≤
          ∑ i ∈ range n, ∫ ω, ⟪gradF (β t ω), g (s t i) i ω - gradF (β (s t i) ω)⟫ ∂P)
    (hcross_δ_sum : ∀ t,
      Integrable (fun ω ↦ ∑ i ∈ range n, ∑ j ∈ (range n).erase i,
        ⟪g (s t i) i ω - gradF (β (s t i) ω), g (s t j) j ω - gradF (β (s t j) ω)⟫) P ∧
        ∫ ω, (∑ i ∈ range n, ∑ j ∈ (range n).erase i,
          ⟪g (s t i) i ω - gradF (β (s t i) ω), g (s t j) j ω - gradF (β (s t j) ω)⟫) ∂P ≤ 0)
    (hcross_m_sum : ∀ t,
      Integrable (fun ω ↦ ∑ i ∈ range n,
        ⟪∑ k ∈ range n, gradF (β (s t k) ω), g (s t i) i ω - gradF (β (s t i) ω)⟫) P ∧
        ∫ ω, (∑ i ∈ range n,
          ⟪∑ k ∈ range n, gradF (β (s t k) ω), g (s t i) i ω - gradF (β (s t i) ω)⟫) ∂P ≤ 0)
    (hvar : ∀ t, ∀ i ∈ range n,
      ∫ ω, ‖g (s t i) i ω - gradF (β (s t i) ω)‖ ^ 2 ∂P ≤
        ξ * ∫ ω, ‖gradF (β (s t i) ω)‖ ^ 2 ∂P)
    (hstale : ∀ t, ∀ i ∈ range n,
      ∫ ω, ‖gradF (β t ω) - gradF (β (s t i) ω)‖ ^ 2 ∂P ≤
        γ * ∫ ω, ‖gradF (β t ω)‖ ^ 2 ∂P)
    (t : ℕ) :
    (∫ ω, F (β t ω) ∂P) - F βStar ≤
      (1 - η * lam * (1 - γ)) ^ t * (F β₀ - F βStar) := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_sq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hκ_bd : (n : ℝ) + (1 + 2 * (1 : ℝ)) * ξ ≤ (n : ℝ) ^ 2 * ((n : ℝ) + ξ) := by
    nlinarith
  exact theorem_fr_general_lr_of_kappa (by omega : 0 < n) hlam hL hξ0 hγ0 hγ1 hη0
    zero_le_one hη_le hκ_bd hconv hsmooth hβ0 hstep hF_int hgrad_sq hg_sq hdiff_s_sq
    hδ_sq hsum_m_sq hhat_sq hcross_t hcross_δ_sum hcross_m_sum hvar hstale t

/-- **Theorem 1 (, Appendix C  — threshold learning-rate
bound for `n ≥ 2`):** At `η = 1 / (n * L * (n + ξ))` (for `0 ≤ ξ` and arbitrary `β^* : E`),
the PGC-FR iterates satisfy
`𝔼[F(β^{(t)})] - F(β^*) ≤ (1 - lam * (1 - γ) / (n * L * (n + ξ))) ^ t * (F(β^{(0)}) - F(β^*))`.
-/
theorem theorem_fr [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n) {lam L ξ γ η : ℝ}
    (hlam : 0 < lam) (hL : 0 < L) (hξ0 : 0 ≤ ξ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hη_eq : η = 1 / ((n : ℝ) * L * ((n : ℝ) + ξ)))
    {F : E → ℝ} {gradF : E → E} {βStar β₀ : E}
    (hconv : StrongConvexOn univ lam F) (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {β : ℕ → Ω → E} {s : ℕ → ℕ → ℕ} {g : ℕ → ℕ → Ω → E}
    (hβ0 : ∀ ω, β 0 ω = β₀)
    (hstep : ∀ t ω, β (t + 1) ω = β t ω - η • ((n : ℝ)⁻¹ • ∑ i ∈ range n, g (s t i) i ω))
    (hF_int : ∀ t, Integrable (fun ω ↦ F (β t ω)) P)
    (hgrad_sq : ∀ t, Integrable (fun ω ↦ ‖gradF (β t ω)‖ ^ 2) P)
    (hg_sq : ∀ t, ∀ i ∈ range n, Integrable (fun ω ↦ ‖g (s t i) i ω‖ ^ 2) P)
    (hdiff_s_sq : ∀ t, ∀ i ∈ range n,
      Integrable (fun ω ↦ ‖gradF (β t ω) - gradF (β (s t i) ω)‖ ^ 2) P)
    (hδ_sq : ∀ t, ∀ i ∈ range n,
      Integrable (fun ω ↦ ‖g (s t i) i ω - gradF (β (s t i) ω)‖ ^ 2) P)
    (hsum_m_sq : ∀ t, Integrable (fun ω ↦ ‖∑ i ∈ range n, gradF (β (s t i) ω)‖ ^ 2) P)
    (hhat_sq : ∀ t, Integrable (fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ i ∈ range n, g (s t i) i ω‖ ^ 2) P)
    (hcross_t : ∀ t,
      (∀ i ∈ range n,
        Integrable (fun ω ↦ ⟪gradF (β t ω), g (s t i) i ω - gradF (β (s t i) ω)⟫) P) ∧
        -((1 * L * η / (n : ℝ)) *
            ∑ i ∈ range n, ∫ ω, ‖g (s t i) i ω - gradF (β (s t i) ω)‖ ^ 2 ∂P) ≤
          ∑ i ∈ range n, ∫ ω, ⟪gradF (β t ω), g (s t i) i ω - gradF (β (s t i) ω)⟫ ∂P)
    (hcross_δ_sum : ∀ t,
      Integrable (fun ω ↦ ∑ i ∈ range n, ∑ j ∈ (range n).erase i,
        ⟪g (s t i) i ω - gradF (β (s t i) ω), g (s t j) j ω - gradF (β (s t j) ω)⟫) P ∧
        ∫ ω, (∑ i ∈ range n, ∑ j ∈ (range n).erase i,
          ⟪g (s t i) i ω - gradF (β (s t i) ω), g (s t j) j ω - gradF (β (s t j) ω)⟫) ∂P ≤ 0)
    (hcross_m_sum : ∀ t,
      Integrable (fun ω ↦ ∑ i ∈ range n,
        ⟪∑ k ∈ range n, gradF (β (s t k) ω), g (s t i) i ω - gradF (β (s t i) ω)⟫) P ∧
        ∫ ω, (∑ i ∈ range n,
          ⟪∑ k ∈ range n, gradF (β (s t k) ω), g (s t i) i ω - gradF (β (s t i) ω)⟫) ∂P ≤ 0)
    (hvar : ∀ t, ∀ i ∈ range n,
      ∫ ω, ‖g (s t i) i ω - gradF (β (s t i) ω)‖ ^ 2 ∂P ≤
        ξ * ∫ ω, ‖gradF (β (s t i) ω)‖ ^ 2 ∂P)
    (hstale : ∀ t, ∀ i ∈ range n,
      ∫ ω, ‖gradF (β t ω) - gradF (β (s t i) ω)‖ ^ 2 ∂P ≤
        γ * ∫ ω, ‖gradF (β t ω)‖ ^ 2 ∂P)
    (t : ℕ) :
    (∫ ω, F (β t ω) ∂P) - F βStar ≤
      (1 - lam * (1 - γ) / ((n : ℝ) * L * ((n : ℝ) + ξ))) ^ t * (F β₀ - F βStar) := by
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hη0 : 0 ≤ η := by rw [hη_eq]; positivity
  have hgen := theorem_fr_general_lr (βStar := βStar) hn hlam hL hξ0 hγ0 hγ1 hη0 hη_eq.le
    hconv hsmooth hβ0 hstep hF_int hgrad_sq hg_sq hdiff_s_sq hδ_sq hsum_m_sq hhat_sq hcross_t
    hcross_δ_sum hcross_m_sum hvar hstale t
  have hrate :
      1 - η * lam * (1 - γ) = 1 - lam * (1 - γ) / ((n : ℝ) * L * ((n : ℝ) + ξ)) := by
    rw [hη_eq]
    ring
  rwa [hrate] at hgen

end PGCFRConvergence

end Papers.arxiv_2607_20739
