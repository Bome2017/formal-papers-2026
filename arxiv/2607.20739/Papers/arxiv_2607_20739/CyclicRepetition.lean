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
public import Papers.arxiv_2607_20739.FractionalRepetition

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pipelined Gradient Coding with Cyclic Repetition: Convergence Analysis and Rate Comparison

Formalizes the convergence analysis of Pipelined Gradient Coding with Cyclic Repetition (PGC-CR)
from Section V-C, Section VI-C, and Appendices D, E, and F of `arXiv:2607.20739v1`.

## Main declarations

* `Papers.arxiv_2607_20739.pgcCrAvgTrueGrad`: averaged stale true gradient
  `¯∇^{(t)} = (1 / (n c)) • ∑_{i=0}^{n-1} ∑_{j=0}^{c-1} ∇F(β^{(s(t,i,j))})`.
* `Papers.arxiv_2607_20739.lemma_cr1`, `Papers.arxiv_2607_20739.lemma_cr1_of_integral_eq`,
  `Papers.arxiv_2607_20739.lemma_cr1_with_straggler_variance`: gradient estimation error
  decomposition of Lemma 3 and Appendix D.
* `Papers.arxiv_2607_20739.lemma_cr2_of_nonpos`, `Papers.arxiv_2607_20739.lemma_cr2`,
  `Papers.arxiv_2607_20739.lemma_cr2_of_integral_eq`,
  `Papers.arxiv_2607_20739.lemma_cr2_estimator_of_nonpos`,
  `lemma_cr2_estimator`: double-sum second-moment bound of Lemma 4 and Appendix E, including
  non-positive cross-term
  forms valid under gradient reuse.
* `Papers.arxiv_2607_20739.theorem_cr_decoded_one_step_descent`,
  `Papers.arxiv_2607_20739.theorem_cr_decoded_general_lr`,
  `Papers.arxiv_2607_20739.theorem_cr_per_eval_general_lr_of_kappa`,
  `Papers.arxiv_2607_20739.theorem_cr_of_per_eval_staleness`: one-step descent and geometric
  convergence of Theorem 2 (, Appendix F ) without `hbar_lb`
  under per-evaluation staleness and decoded straggler-subset estimators `ˆg^{(t)}` (with
  `theorem_cr_real_decoded_*` in `CyclicRepetitionConvergence.lean` and
  `CyclicRepetitionGeneral.lean`).
* `Papers.arxiv_2607_20739.pgcCr_contraction_le_pgcFr`,
  `Papers.arxiv_2607_20739.pgcCr_contraction_lt_pgcFr`: Section VI-C contraction factor
  comparison showing PGC-CR contracts faster than PGC-FR whenever `c ≤ n` (`c < n` strict).

(Unconditional `iIndepFun` stochastic-oracle + random-straggler trajectories for PGC-CR live in
`Papers.arxiv_2607_20739.CyclicRepetitionTrajectories`, and `Measure.infinitePi` counterexamples
and joint non-vacuity live in `Papers.arxiv_2607_20739.TrajectoryCounterexamples`.)

## Source correspondence

From `preprint.tex` (`arXiv:2607.20739v1`):

* Section V-C (, lines 228–268):
  -  (lines 233–240) and Appendix D (, lines 392–408):
    `pgcCrAvgTrueGrad`, `lemma_cr1`, `lemma_cr1_of_integral_eq`,
    `lemma_cr1_with_straggler_variance`.
  -  (lines 244–251) and Appendix E (, lines 410–423):
    `lemma_cr2_of_nonpos`, `lemma_cr2`, `lemma_cr2_of_integral_eq`,
    `lemma_cr2_estimator_of_nonpos`, `lemma_cr2_estimator`.
  -  (lines 255–263) and Appendix F (, lines 425–452):
    `theorem_cr_decoded_one_step_descent`, `theorem_cr_decoded_general_lr`,
    `theorem_cr_per_eval_general_lr_of_kappa`, `theorem_cr_of_per_eval_staleness` (plus
    `theorem_cr_real_decoded_*` in `CyclicRepetitionConvergence.lean` and
    `CyclicRepetitionGeneral.lean`).
* Section VI-C (, line 335):
  `pgcCr_contraction_le_pgcFr`, `pgcCr_contraction_lt_pgcFr`.

## Source notes

1. In Appendix F (, `preprint.tex:439-448`), the upper bound
   `𝔼[‖¯∇^{(t)}‖^2] ≤ (1 / (n c)) ∑_{i,j} 𝔼[‖∇F(β^{(s(t,i,j))})‖^2]` is applied to the negated
   term `-(η / 2) 𝔼[‖¯∇^{(t)}‖^2]`, whereas the descent step uses the lower bound
   `(1 / (n^2 c^2)) ∑_{i,j} 𝔼[‖∇F(β^{(s(t,i,j))})‖^2] ≤ 𝔼[‖¯∇^{(t)}‖^2]` (which does not hold
   in general under averaged staleness when stale gradients cancel). We formalize Theorem 2
   without any such lower bound via `theorem_cr_decoded_one_step_descent`,
   `theorem_cr_decoded_general_lr`, `theorem_cr_per_eval_general_lr_of_kappa`, and
   `theorem_cr_of_per_eval_staleness`, plus `theorem_cr_real_decoded_*` in
   `CyclicRepetitionConvergence.lean` and `CyclicRepetitionGeneral.lean` (over decoded straggler
   trajectories in `CyclicRepetitionTrajectories.lean`).
2. Appendix F (`preprint.tex:448-449`) substitutes `η = 1 / (L (n c + ξ))` into a negated
   descent term; general `0 ≤ η ≤ 1 / (L (n c + ξ))` satisfies rate `(1 - η λ (1 - γ))^t`.
   Counterexamples illustrating both cases live in `TrajectoryCounterexamples.lean`.
3. Lemma 3 (, `preprint.tex:233-240`), Appendix D (,
   `preprint.tex:392-408`), and Appendix F (, `preprint.tex:439-442`) state
   `𝔼[‖∇F(β^{(t)}) - ˆg^{(t)}‖^2] = 𝔼[‖∇F(β^{(t)}) - ¯∇^{(t)}‖^2] - 𝔼[‖¯∇^{(t)}‖^2] +
   𝔼[‖¯g^{(t)}‖^2]` for the straggler-decoded estimator `ˆg^{(t)}`, and substitute
   `𝔼[‖ˆg^{(t)}‖^2] = 𝔼[‖¯g^{(t)}‖^2]`, omitting the straggler-sampling variance
   `𝔼[‖ˆg^{(t)} - ¯g^{(t)}‖^2]` (`lemma_cr1_with_straggler_variance`,
   `lemma_cr1_counterexample` in `CyclicRepetitionCounterexample.lean`). Notice that Theorem 2's
   convergence rate nevertheless remains valid for the real decoded estimator `ˆg^{(t)}` under
   per-evaluation staleness (`theorem_cr_real_decoded_c1` / `_c2` in
   `CyclicRepetitionConvergence.lean`).
-/

public section

namespace Papers.arxiv_2607_20739

open Finset MeasureTheory Set
open scoped RealInnerProductSpace

/-! ### Section V-C & Appendices D–F: PGC-CR Lemmas 3–4 and Theorem 2 -/

section PGCCRAvgTrueGrad

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Averaged stale true gradient
`¯∇^{(t)} = (1 / (n c)) • ∑_{i=0}^{n-1} ∑_{j=0}^{c-1} ∇F(β^{(s(t,i,j))})` defined in Section V-C
(`preprint.tex:231, 257`). -/
noncomputable def pgcCrAvgTrueGrad (n c : ℕ) (gradF : E → E) (s : ℕ → ℕ → ℕ) (β : ℕ → E) : E :=
  ((n * c : ℕ) : ℝ)⁻¹ • ∑ i ∈ range n, ∑ j ∈ range c, gradF (β (s i j))

theorem pgcCrAvgTrueGrad_def (n c : ℕ) (gradF : E → E) (s : ℕ → ℕ → ℕ) (β : ℕ → E) :
    pgcCrAvgTrueGrad n c gradF s β =
      ((n * c : ℕ) : ℝ)⁻¹ • ∑ i ∈ range n, ∑ j ∈ range c, gradF (β (s i j)) := by
  rfl

@[simp, grind =]
theorem pgcCrAvgTrueGrad_zero_workers (c : ℕ) (gradF : E → E) (s : ℕ → ℕ → ℕ) (β : ℕ → E) :
    pgcCrAvgTrueGrad 0 c gradF s β = 0 := by
  simp [pgcCrAvgTrueGrad_def]

@[simp, grind =]
theorem pgcCrAvgTrueGrad_zero_parts (n : ℕ) (gradF : E → E) (s : ℕ → ℕ → ℕ) (β : ℕ → E) :
    pgcCrAvgTrueGrad n 0 gradF s β = 0 := by
  simp [pgcCrAvgTrueGrad_def]

end PGCCRAvgTrueGrad

section PGCCRConvergence

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Lemma 3 (, Appendix D ):** For the PGC-CR estimator
with mean `¯∇^{(t)}` conditionally orthogonal to `∇F(β^{(t)})` and `¯∇^{(t)}`,
`𝔼[‖∇F(β^{(t)}) - ¯g^{(t)}‖^2] = 𝔼[‖∇F(β^{(t)}) - ¯∇^{(t)}‖^2] - 𝔼[‖¯∇^{(t)}‖^2] +
𝔼[‖¯g^{(t)}‖^2]`. -/
theorem lemma_cr1 {grad_t gradBar gBar : Ω → E}
    (h_diff : Integrable (fun ω ↦ ‖grad_t ω - gradBar ω‖ ^ 2) P)
    (h_bar : Integrable (fun ω ↦ ‖gradBar ω‖ ^ 2) P)
    (h_g : Integrable (fun ω ↦ ‖gBar ω‖ ^ 2) P)
    (h_c1 : Integrable (fun ω ↦ ⟪grad_t ω - gradBar ω, gBar ω - gradBar ω⟫) P)
    (h_c2 : Integrable (fun ω ↦ ⟪gradBar ω, gBar ω - gradBar ω⟫) P)
    (horth1 : ∫ ω, ⟪grad_t ω - gradBar ω, gBar ω - gradBar ω⟫ ∂P = 0)
    (horth2 : ∫ ω, ⟪gradBar ω, gBar ω - gradBar ω⟫ ∂P = 0) :
    ∫ ω, ‖grad_t ω - gBar ω‖ ^ 2 ∂P =
      (∫ ω, ‖grad_t ω - gradBar ω‖ ^ 2 ∂P) -
        (∫ ω, ‖gradBar ω‖ ^ 2 ∂P) + ∫ ω, ‖gBar ω‖ ^ 2 ∂P :=
  lemma_fr1_per_partition h_diff h_bar h_g h_c1 h_c2 horth1 horth2

/-- **Lemma 3 ( — Bochner-expectation form on deterministic/conditioned
iterates):** If `∫ ω, g i j ω ∂P = gradF (β (s i j))` for all `i < n` and `j < c`, then for
`¯g^{(t)} = (1 / (n c)) • ∑_{i=0}^{n-1} ∑_{j=0}^{c-1} g_i^{(s(t,i,j))}` and
`¯∇^{(t)} = (1 / (n c)) • ∑_{i=0}^{n-1} ∑_{j=0}^{c-1} ∇F(β^{(s(t,i,j))})`,
`𝔼[‖∇F(β^{(t)}) - ¯g^{(t)}‖^2] = ‖∇F(β^{(t)}) - ¯∇^{(t)}‖^2 - ‖¯∇^{(t)}‖^2 + 𝔼[‖¯g^{(t)}‖^2]`. -/
theorem lemma_cr1_of_integral_eq [IsProbabilityMeasure P] [CompleteSpace E] {n c : ℕ}
    {gradF : E → E} (β_t : E) (s : ℕ → ℕ → ℕ) (β : ℕ → E) {g : ℕ → ℕ → Ω → E}
    (hg_int : ∀ i ∈ range n, ∀ j ∈ range c, Integrable (g i j) P)
    (hgBar_sq : Integrable
      (fun ω ↦ ‖((n * c : ℕ) : ℝ)⁻¹ • ∑ i ∈ range n, ∑ j ∈ range c, g i j ω‖ ^ 2) P)
    (hunbiased : ∀ i ∈ range n, ∀ j ∈ range c, ∫ ω, g i j ω ∂P = gradF (β (s i j))) :
    let gBar : Ω → E := fun ω ↦ ((n * c : ℕ) : ℝ)⁻¹ • ∑ i ∈ range n, ∑ j ∈ range c, g i j ω
    let gradBar : E := pgcCrAvgTrueGrad n c gradF s β
    ∫ ω, ‖gradF β_t - gBar ω‖ ^ 2 ∂P =
      ‖gradF β_t - gradBar‖ ^ 2 - ‖gradBar‖ ^ 2 + ∫ ω, ‖gBar ω‖ ^ 2 ∂P := by
  intro gBar gradBar
  have hinner_int : ∀ i ∈ range n, Integrable (fun ω ↦ ∑ j ∈ range c, g i j ω) P :=
    fun i hi ↦ integrable_sum_finset (range c) (hg_int i hi)
  have hsum_int : Integrable (fun ω ↦ ∑ i ∈ range n, ∑ j ∈ range c, g i j ω) P :=
    integrable_sum_finset (range n) hinner_int
  have hgBar_int : Integrable gBar P := hsum_int.smul ((n * c : ℕ) : ℝ)⁻¹
  have hgBar_mean : ∫ ω, gBar ω ∂P = gradBar := by
    dsimp [gBar, gradBar, pgcCrAvgTrueGrad]
    rw [integral_smul, integral_sum_finset (range n) hinner_int]
    congr 1
    refine sum_congr rfl fun i hi ↦ ?_
    rw [integral_sum_finset (range c) (hg_int i hi)]
    exact sum_congr rfl (hunbiased i hi)
  have hsub : Integrable (fun ω ↦ gBar ω - gradBar) P :=
    hgBar_int.sub (integrable_const gradBar)
  have hc1 : Integrable (fun ω ↦ ⟪gradF β_t - gradBar, gBar ω - gradBar⟫) P :=
    (innerSL ℝ (gradF β_t - gradBar)).integrable_comp hsub
  have hc2 : Integrable (fun ω ↦ ⟪gradBar, gBar ω - gradBar⟫) P :=
    (innerSL ℝ gradBar).integrable_comp hsub
  have horth1 := integral_inner_sub_eq_zero_of_integral_eq (gradF β_t - gradBar)
    hgBar_int hgBar_mean
  have horth2 := integral_inner_sub_eq_zero_of_integral_eq gradBar hgBar_int hgBar_mean
  have hmain := lemma_cr1 (grad_t := fun _ ↦ gradF β_t) (gradBar := fun _ ↦ gradBar)
    (gBar := gBar) (integrable_const _) (integrable_const _) hgBar_sq hc1 hc2 horth1 horth2
  simpa [integral_const, probReal_univ] using hmain

/-- General straggler-variance extension of Lemma 3: if `ˆg^{(t)}` is an
unbiased straggler-subset estimator of `¯g^{(t)}` (`𝔼[⟨¯g^{(t)}, ˆg^{(t)} - ¯g^{(t)}⟩] = 0` and
`𝔼[⟨∇F(β^{(t)}) - ¯∇^{(t)}, ˆg^{(t)} - ¯∇^{(t)}⟩] = 0`), then
`𝔼[‖∇F(β^{(t)}) - ˆg^{(t)}‖^2] = 𝔼[‖∇F(β^{(t)}) - ¯∇^{(t)}‖^2] - 𝔼[‖¯∇^{(t)}‖^2] +
𝔼[‖¯g^{(t)}‖^2] + 𝔼[‖ˆg^{(t)} - ¯g^{(t)}‖^2]`. -/
theorem lemma_cr1_with_straggler_variance {grad_t gradBar gBar gHat : Ω → E}
    (h_diff : Integrable (fun ω ↦ ‖grad_t ω - gradBar ω‖ ^ 2) P)
    (h_bar : Integrable (fun ω ↦ ‖gradBar ω‖ ^ 2) P)
    (h_gBar : Integrable (fun ω ↦ ‖gBar ω‖ ^ 2) P)
    (h_var : Integrable (fun ω ↦ ‖gHat ω - gBar ω‖ ^ 2) P)
    (h_c1 : Integrable (fun ω ↦ ⟪grad_t ω - gradBar ω, gHat ω - gradBar ω⟫) P)
    (h_c2 : Integrable (fun ω ↦ ⟪gradBar ω, gHat ω - gradBar ω⟫) P)
    (h_c3 : Integrable (fun ω ↦ ⟪gBar ω, gHat ω - gBar ω⟫) P)
    (horth1 : ∫ ω, ⟪grad_t ω - gradBar ω, gHat ω - gradBar ω⟫ ∂P = 0)
    (horth2 : ∫ ω, ⟪gradBar ω, gHat ω - gradBar ω⟫ ∂P = 0)
    (horth3 : ∫ ω, ⟪gBar ω, gHat ω - gBar ω⟫ ∂P = 0) :
    ∫ ω, ‖grad_t ω - gHat ω‖ ^ 2 ∂P =
      (∫ ω, ‖grad_t ω - gradBar ω‖ ^ 2 ∂P) -
        (∫ ω, ‖gradBar ω‖ ^ 2 ∂P) +
        (∫ ω, ‖gBar ω‖ ^ 2 ∂P) +
        ∫ ω, ‖gHat ω - gBar ω‖ ^ 2 ∂P := by
  have hhat_decomp :
      (fun ω ↦ ‖gHat ω‖ ^ 2) =
        fun ω ↦ (‖gBar ω‖ ^ 2 + ‖gHat ω - gBar ω‖ ^ 2) + 2 * ⟪gBar ω, gHat ω - gBar ω⟫ := by
    ext ω
    have h1 : gHat ω = gBar ω + (gHat ω - gBar ω) := by abel
    conv_lhs => rw [h1]
    rw [norm_add_sq_real]
    ring
  have h12 : Integrable (fun ω ↦ ‖gBar ω‖ ^ 2 + ‖gHat ω - gBar ω‖ ^ 2) P :=
    h_gBar.add h_var
  have h_gHat : Integrable (fun ω ↦ ‖gHat ω‖ ^ 2) P := by
    rw [hhat_decomp]
    exact h12.add (h_c3.const_mul 2)
  have hbase := lemma_cr1 h_diff h_bar h_gHat h_c1 h_c2 horth1 horth2
  have hhat_int :
      ∫ ω, ‖gHat ω‖ ^ 2 ∂P =
        (∫ ω, ‖gBar ω‖ ^ 2 ∂P) + ∫ ω, ‖gHat ω - gBar ω‖ ^ 2 ∂P := by
    rw [hhat_decomp, integral_add h12 (h_c3.const_mul 2),
      integral_add h_gBar h_var, integral_const_mul, horth3]
    ring
  linarith

/-- **Lemma 4 ( — non-positive cross-term form valid under gradient reuse):**
`𝔼[‖∑_{i=0}^{n-1} ∑_{j=0}^{c-1} g_{i,j}‖^2] ≤ (n c + ξ) * ∑_{i,j} 𝔼[‖m_{i,j}‖^2]` whenever total
noise-noise and signal-noise cross expectations are non-positive. -/
theorem lemma_cr2_of_nonpos {n c : ℕ} {g m : ℕ × ℕ → Ω → E} {ξ : ℝ}
    (hm_sq : ∀ p ∈ range n ×ˢ range c, Integrable (fun ω ↦ ‖m p ω‖ ^ 2) P)
    (hδ_sq : ∀ p ∈ range n ×ˢ range c, Integrable (fun ω ↦ ‖g p ω - m p ω‖ ^ 2) P)
    (hsum_m_sq : Integrable (fun ω ↦ ‖∑ p ∈ range n ×ˢ range c, m p ω‖ ^ 2) P)
    (hcross_δ_sum :
      Integrable (fun ω ↦ ∑ p ∈ range n ×ˢ range c, ∑ q ∈ (range n ×ˢ range c).erase p,
        ⟪g p ω - m p ω, g q ω - m q ω⟫) P ∧
        ∫ ω, (∑ p ∈ range n ×ˢ range c, ∑ q ∈ (range n ×ˢ range c).erase p,
          ⟪g p ω - m p ω, g q ω - m q ω⟫) ∂P ≤ 0)
    (hcross_m_sum :
      Integrable (fun ω ↦ ∑ p ∈ range n ×ˢ range c,
        ⟪∑ r ∈ range n ×ˢ range c, m r ω, g p ω - m p ω⟫) P ∧
        ∫ ω, (∑ p ∈ range n ×ˢ range c,
          ⟪∑ r ∈ range n ×ˢ range c, m r ω, g p ω - m p ω⟫) ∂P ≤ 0)
    (hvar : ∀ p ∈ range n ×ˢ range c,
      ∫ ω, ‖g p ω - m p ω‖ ^ 2 ∂P ≤ ξ * ∫ ω, ‖m p ω‖ ^ 2 ∂P) :
    ∫ ω, ‖∑ i ∈ range n, ∑ j ∈ range c, g (i, j) ω‖ ^ 2 ∂P ≤
      ((n * c : ℕ) + ξ) * ∑ i ∈ range n, ∑ j ∈ range c, ∫ ω, ‖m (i, j) ω‖ ^ 2 ∂P := by
  have hprod := second_moment_sum_le_card_add_xi_of_nonpos (range n ×ˢ range c)
    hm_sq hδ_sq hsum_m_sq hcross_δ_sum hcross_m_sum hvar
  simpa [card_product, card_range, ← sum_product'] using hprod

/-- **Lemma 4 (, Appendix E ):** Under the relative variance
bound `𝔼[‖g_i^{(s(t,i,j))} - ∇F(β^{(s(t,i,j))})‖^2] ≤ ξ * 𝔼[‖∇F(β^{(s(t,i,j))})‖^2]` and pairwise
uncorrelated zero-mean gradient noise across evaluations `(i, j) ∈ range n ×ˢ range c`,
`𝔼[‖∑_{i=0}^{n-1} ∑_{j=0}^{c-1} g_i^{(s(t,i,j))}‖^2] ≤
(n c + ξ) * ∑_{i=0}^{n-1} ∑_{j=0}^{c-1} 𝔼[‖∇F(β^{(s(t,i,j))})‖^2]`. -/
theorem lemma_cr2 {n c : ℕ} {g m : ℕ × ℕ → Ω → E} {ξ : ℝ}
    (hm_sq : ∀ p ∈ range n ×ˢ range c, Integrable (fun ω ↦ ‖m p ω‖ ^ 2) P)
    (hδ_sq : ∀ p ∈ range n ×ˢ range c, Integrable (fun ω ↦ ‖g p ω - m p ω‖ ^ 2) P)
    (hsum_m_sq : Integrable (fun ω ↦ ‖∑ p ∈ range n ×ˢ range c, m p ω‖ ^ 2) P)
    (hcross_δ : ∀ p ∈ range n ×ˢ range c, ∀ q ∈ (range n ×ˢ range c).erase p,
      Integrable (fun ω ↦ ⟪g p ω - m p ω, g q ω - m q ω⟫) P ∧
        ∫ ω, ⟪g p ω - m p ω, g q ω - m q ω⟫ ∂P = 0)
    (hcross_m : ∀ p ∈ range n ×ˢ range c,
      Integrable (fun ω ↦ ⟪∑ r ∈ range n ×ˢ range c, m r ω, g p ω - m p ω⟫) P ∧
        ∫ ω, ⟪∑ r ∈ range n ×ˢ range c, m r ω, g p ω - m p ω⟫ ∂P = 0)
    (hvar : ∀ p ∈ range n ×ˢ range c,
      ∫ ω, ‖g p ω - m p ω‖ ^ 2 ∂P ≤ ξ * ∫ ω, ‖m p ω‖ ^ 2 ∂P) :
    ∫ ω, ‖∑ i ∈ range n, ∑ j ∈ range c, g (i, j) ω‖ ^ 2 ∂P ≤
      ((n * c : ℕ) + ξ) * ∑ i ∈ range n, ∑ j ∈ range c, ∫ ω, ‖m (i, j) ω‖ ^ 2 ∂P := by
  have hprod := second_moment_sum_le_card_add_xi (range n ×ˢ range c)
    hm_sq hδ_sq hsum_m_sq hcross_δ hcross_m hvar
  simpa [card_product, card_range, ← sum_product'] using hprod

/-- **Lemma 4 ( — Bochner-expectation form on deterministic/conditioned
iterates):** When `∫ ω, g (i, j) ω ∂P = gradF (β_s (i, j))` and distinct evaluation noises are
uncorrelated,
`𝔼[‖∑_{i=0}^{n-1} ∑_{j=0}^{c-1} g_{i,j}‖^2] ≤
(n c + ξ) * ∑_{i=0}^{n-1} ∑_{j=0}^{c-1} ‖∇F(β^{(s(t,i,j))})‖^2`. -/
theorem lemma_cr2_of_integral_eq [IsProbabilityMeasure P] [CompleteSpace E] {n c : ℕ}
    {gradF : E → E} (β_s : ℕ × ℕ → E) {g : ℕ × ℕ → Ω → E} {ξ : ℝ}
    (hg_int : ∀ p ∈ range n ×ˢ range c, Integrable (g p) P)
    (hδ_sq : ∀ p ∈ range n ×ˢ range c, Integrable (fun ω ↦ ‖g p ω - gradF (β_s p)‖ ^ 2) P)
    (hunbiased : ∀ p ∈ range n ×ˢ range c, ∫ ω, g p ω ∂P = gradF (β_s p))
    (hcross_δ : ∀ p ∈ range n ×ˢ range c, ∀ q ∈ (range n ×ˢ range c).erase p,
      Integrable (fun ω ↦ ⟪g p ω - gradF (β_s p), g q ω - gradF (β_s q)⟫) P ∧
        ∫ ω, ⟪g p ω - gradF (β_s p), g q ω - gradF (β_s q)⟫ ∂P = 0)
    (hvar : ∀ p ∈ range n ×ˢ range c,
      ∫ ω, ‖g p ω - gradF (β_s p)‖ ^ 2 ∂P ≤ ξ * ‖gradF (β_s p)‖ ^ 2) :
    ∫ ω, ‖∑ i ∈ range n, ∑ j ∈ range c, g (i, j) ω‖ ^ 2 ∂P ≤
      ((n * c : ℕ) + ξ) * ∑ i ∈ range n, ∑ j ∈ range c, ‖gradF (β_s (i, j))‖ ^ 2 := by
  let m : ℕ × ℕ → Ω → E := fun p _ ↦ gradF (β_s p)
  have hcross_m :
      ∀ p ∈ range n ×ˢ range c,
        Integrable (fun ω ↦ ⟪∑ r ∈ range n ×ˢ range c, m r ω, g p ω - m p ω⟫) P ∧
          ∫ ω, ⟪∑ r ∈ range n ×ˢ range c, m r ω, g p ω - m p ω⟫ ∂P = 0 := by
    intro p hp
    have hsub : Integrable (fun ω ↦ g p ω - gradF (β_s p)) P :=
      (hg_int p hp).sub (integrable_const _)
    refine ⟨(innerSL ℝ (∑ r ∈ range n ×ˢ range c, gradF (β_s r))).integrable_comp hsub,
      integral_inner_sub_eq_zero_of_integral_eq
        (∑ r ∈ range n ×ˢ range c, gradF (β_s r)) (hg_int p hp) (hunbiased p hp)⟩
  have hvar' :
      ∀ p ∈ range n ×ˢ range c,
        ∫ ω, ‖g p ω - m p ω‖ ^ 2 ∂P ≤ ξ * ∫ ω, ‖m p ω‖ ^ 2 ∂P := by
    intro p hp
    simpa [m, integral_const, probReal_univ] using hvar p hp
  have hm_sq : ∀ p ∈ range n ×ˢ range c, Integrable (fun ω ↦ ‖m p ω‖ ^ 2) P :=
    fun p _ ↦ integrable_const (‖gradF (β_s p)‖ ^ 2)
  have hsum_const : Integrable (fun ω : Ω ↦ ‖∑ p ∈ range n ×ˢ range c, m p ω‖ ^ 2) P :=
    integrable_const (‖∑ p ∈ range n ×ˢ range c, gradF (β_s p)‖ ^ 2)
  have hmain := lemma_cr2 (m := m) (g := g) hm_sq hδ_sq
    hsum_const hcross_δ hcross_m hvar'
  simpa [m, integral_const, probReal_univ] using hmain

/-- Rescaled second-moment bound for the averaged PGC-CR estimator `¯g^{(t)}` under non-positive
cross expectations. -/
theorem lemma_cr2_estimator_of_nonpos {n c : ℕ} {g m : ℕ × ℕ → Ω → E} {ξ : ℝ}
    (hm_sq : ∀ p ∈ range n ×ˢ range c, Integrable (fun ω ↦ ‖m p ω‖ ^ 2) P)
    (hδ_sq : ∀ p ∈ range n ×ˢ range c, Integrable (fun ω ↦ ‖g p ω - m p ω‖ ^ 2) P)
    (hsum_m_sq : Integrable (fun ω ↦ ‖∑ p ∈ range n ×ˢ range c, m p ω‖ ^ 2) P)
    (hcross_δ_sum :
      Integrable (fun ω ↦ ∑ p ∈ range n ×ˢ range c, ∑ q ∈ (range n ×ˢ range c).erase p,
        ⟪g p ω - m p ω, g q ω - m q ω⟫) P ∧
        ∫ ω, (∑ p ∈ range n ×ˢ range c, ∑ q ∈ (range n ×ˢ range c).erase p,
          ⟪g p ω - m p ω, g q ω - m q ω⟫) ∂P ≤ 0)
    (hcross_m_sum :
      Integrable (fun ω ↦ ∑ p ∈ range n ×ˢ range c,
        ⟪∑ r ∈ range n ×ˢ range c, m r ω, g p ω - m p ω⟫) P ∧
        ∫ ω, (∑ p ∈ range n ×ˢ range c,
          ⟪∑ r ∈ range n ×ˢ range c, m r ω, g p ω - m p ω⟫) ∂P ≤ 0)
    (hvar : ∀ p ∈ range n ×ˢ range c,
      ∫ ω, ‖g p ω - m p ω‖ ^ 2 ∂P ≤ ξ * ∫ ω, ‖m p ω‖ ^ 2 ∂P) :
    ∫ ω, ‖((n * c : ℕ) : ℝ)⁻¹ • ∑ i ∈ range n, ∑ j ∈ range c, g (i, j) ω‖ ^ 2 ∂P ≤
      ((((n * c : ℕ) : ℝ) + ξ) / ((n * c : ℕ) : ℝ) ^ 2) *
        ∑ i ∈ range n, ∑ j ∈ range c, ∫ ω, ‖m (i, j) ω‖ ^ 2 ∂P := by
  have hrew :
      (fun ω ↦ ‖((n * c : ℕ) : ℝ)⁻¹ • ∑ i ∈ range n, ∑ j ∈ range c, g (i, j) ω‖ ^ 2) =
        fun ω ↦ (((n * c : ℕ) : ℝ) ^ 2)⁻¹ *
          ‖∑ i ∈ range n, ∑ j ∈ range c, g (i, j) ω‖ ^ 2 := by
    ext ω
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)), mul_pow, inv_pow]
  rw [hrew, integral_const_mul]
  have hmul := mul_le_mul_of_nonneg_left
    (lemma_cr2_of_nonpos hm_sq hδ_sq hsum_m_sq hcross_δ_sum hcross_m_sum hvar)
    (inv_nonneg.2 (sq_nonneg ((n * c : ℕ) : ℝ)))
  linarith [show (((n * c : ℕ) : ℝ) ^ 2)⁻¹ *
      ((((n * c : ℕ) : ℝ) + ξ) * ∑ i ∈ range n, ∑ j ∈ range c, ∫ ω, ‖m (i, j) ω‖ ^ 2 ∂P) =
    ((((n * c : ℕ) : ℝ) + ξ) / ((n * c : ℕ) : ℝ) ^ 2) *
      ∑ i ∈ range n, ∑ j ∈ range c, ∫ ω, ‖m (i, j) ω‖ ^ 2 ∂P by ring]

/-- Rescaled second-moment bound for the PGC-CR estimator
`¯g^{(t)} = (1 / (n c)) • ∑_{i=0}^{n-1} ∑_{j=0}^{c-1} g_i^{(s(t,i,j))}` derived from Lemma 4
(, Appendix F line 442). -/
theorem lemma_cr2_estimator {n c : ℕ} {g m : ℕ × ℕ → Ω → E} {ξ : ℝ}
    (hm_sq : ∀ p ∈ range n ×ˢ range c, Integrable (fun ω ↦ ‖m p ω‖ ^ 2) P)
    (hδ_sq : ∀ p ∈ range n ×ˢ range c, Integrable (fun ω ↦ ‖g p ω - m p ω‖ ^ 2) P)
    (hsum_m_sq : Integrable (fun ω ↦ ‖∑ p ∈ range n ×ˢ range c, m p ω‖ ^ 2) P)
    (hcross_δ : ∀ p ∈ range n ×ˢ range c, ∀ q ∈ (range n ×ˢ range c).erase p,
      Integrable (fun ω ↦ ⟪g p ω - m p ω, g q ω - m q ω⟫) P ∧
        ∫ ω, ⟪g p ω - m p ω, g q ω - m q ω⟫ ∂P = 0)
    (hcross_m : ∀ p ∈ range n ×ˢ range c,
      Integrable (fun ω ↦ ⟪∑ r ∈ range n ×ˢ range c, m r ω, g p ω - m p ω⟫) P ∧
        ∫ ω, ⟪∑ r ∈ range n ×ˢ range c, m r ω, g p ω - m p ω⟫ ∂P = 0)
    (hvar : ∀ p ∈ range n ×ˢ range c,
      ∫ ω, ‖g p ω - m p ω‖ ^ 2 ∂P ≤ ξ * ∫ ω, ‖m p ω‖ ^ 2 ∂P) :
    ∫ ω, ‖((n * c : ℕ) : ℝ)⁻¹ • ∑ i ∈ range n, ∑ j ∈ range c, g (i, j) ω‖ ^ 2 ∂P ≤
      ((((n * c : ℕ) : ℝ) + ξ) / ((n * c : ℕ) : ℝ) ^ 2) *
        ∑ i ∈ range n, ∑ j ∈ range c, ∫ ω, ‖m (i, j) ω‖ ^ 2 ∂P := by
  have hrew :
      (fun ω ↦ ‖((n * c : ℕ) : ℝ)⁻¹ • ∑ i ∈ range n, ∑ j ∈ range c, g (i, j) ω‖ ^ 2) =
        fun ω ↦ (((n * c : ℕ) : ℝ) ^ 2)⁻¹ *
          ‖∑ i ∈ range n, ∑ j ∈ range c, g (i, j) ω‖ ^ 2 := by
    ext ω
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)), mul_pow, inv_pow]
  rw [hrew, integral_const_mul]
  have hmul := mul_le_mul_of_nonneg_left
    (lemma_cr2 hm_sq hδ_sq hsum_m_sq hcross_δ hcross_m hvar)
    (inv_nonneg.2 (sq_nonneg ((n * c : ℕ) : ℝ)))
  linarith [show (((n * c : ℕ) : ℝ) ^ 2)⁻¹ *
      ((((n * c : ℕ) : ℝ) + ξ) * ∑ i ∈ range n, ∑ j ∈ range c, ∫ ω, ‖m (i, j) ω‖ ^ 2 ∂P) =
    ((((n * c : ℕ) : ℝ) + ξ) / ((n * c : ℕ) : ℝ) ^ 2) *
      ∑ i ∈ range n, ∑ j ∈ range c, ∫ ω, ‖m (i, j) ω‖ ^ 2 ∂P by ring]

/-- **One-step descent for general decoded PGC-CR estimators `gHat`:** given unbiased alignment
`𝔼[⟪∇F(β_t), gHat⟫] = 𝔼[⟪∇F(β_t), gBar⟫]`, second-moment bound `ξ_eff`, leave-one-out gradient-noise
bound `κ`, variance `ξ`, and per-evaluation staleness `γ`, the update `β_t - η • gHat` satisfies
`𝔼[F(β_t - η • gHat)] ≤ 𝔼[F(β_t)] - (η (1 - γ) / 2) 𝔼[‖∇F(β_t)‖^2] -
(η / (2 N)) (1 - L η (N + ξ_eff + 2 κ ξ) / N) ∑_k 𝔼[‖∇F(β_{s_k})‖^2]`. -/
theorem theorem_cr_decoded_one_step_descent {N : ℕ} (hN : 0 < N)
    {L η ξ ξ_eff γ κ : ℝ} (hη : 0 ≤ η) (hκ : 0 ≤ κ)
    {F : E → ℝ} {gradF : E → E} (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {β_t gHat : Ω → E} {β_s g : ℕ → Ω → E}
    (hF_t : Integrable (fun ω ↦ F (β_t ω)) P)
    (hF_next : Integrable (fun ω ↦ F (β_t ω - η • gHat ω)) P)
    (hgrad_t_sq : Integrable (fun ω ↦ ‖gradF (β_t ω)‖ ^ 2) P)
    (hgrad_s_sq : ∀ k ∈ range N, Integrable (fun ω ↦ ‖gradF (β_s k ω)‖ ^ 2) P)
    (hg_sq : ∀ k ∈ range N, Integrable (fun ω ↦ ‖g k ω‖ ^ 2) P)
    (hdiff_s_sq : ∀ k ∈ range N, Integrable (fun ω ↦ ‖gradF (β_t ω) - gradF (β_s k ω)‖ ^ 2) P)
    (hhat_sq : Integrable (fun ω ↦ ‖gHat ω‖ ^ 2) P)
    (hgHat_unbiased :
      Integrable (fun ω ↦ ⟪gradF (β_t ω), gHat ω⟫) P ∧
        Integrable (fun ω ↦ ⟪gradF (β_t ω), (N : ℝ)⁻¹ • ∑ k ∈ range N, g k ω⟫) P ∧
        ∫ ω, ⟪gradF (β_t ω), gHat ω⟫ ∂P =
          ∫ ω, ⟪gradF (β_t ω), (N : ℝ)⁻¹ • ∑ k ∈ range N, g k ω⟫ ∂P)
    (hhat_var :
      ∫ ω, ‖gHat ω‖ ^ 2 ∂P ≤
        (((N : ℝ) + ξ_eff) / (N : ℝ) ^ 2) * ∑ k ∈ range N, ∫ ω, ‖gradF (β_s k ω)‖ ^ 2 ∂P)
    (hcross_t :
      (∀ k ∈ range N, Integrable (fun ω ↦ ⟪gradF (β_t ω), g k ω - gradF (β_s k ω)⟫) P) ∧
        -((κ * L * η / (N : ℝ)) *
            ∑ k ∈ range N, ∫ ω, ‖g k ω - gradF (β_s k ω)‖ ^ 2 ∂P) ≤
          ∑ k ∈ range N, ∫ ω, ⟪gradF (β_t ω), g k ω - gradF (β_s k ω)⟫ ∂P)
    (hvar : ∀ k ∈ range N,
      ∫ ω, ‖g k ω - gradF (β_s k ω)‖ ^ 2 ∂P ≤ ξ * ∫ ω, ‖gradF (β_s k ω)‖ ^ 2 ∂P)
    (hstale : ∀ k ∈ range N,
      ∫ ω, ‖gradF (β_t ω) - gradF (β_s k ω)‖ ^ 2 ∂P ≤ γ * ∫ ω, ‖gradF (β_t ω)‖ ^ 2 ∂P) :
    ∫ ω, F (β_t ω - η • gHat ω) ∂P ≤
      (∫ ω, F (β_t ω) ∂P) - (η * (1 - γ) / 2) * (∫ ω, ‖gradF (β_t ω)‖ ^ 2 ∂P) -
        (η / (2 * (N : ℝ))) * (1 - L * η * ((N : ℝ) + ξ_eff + 2 * κ * ξ) / (N : ℝ)) *
          ∑ k ∈ range N, ∫ ω, ‖gradF (β_s k ω)‖ ^ 2 ∂P := by
  set gBar : Ω → E := fun ω ↦ (N : ℝ)⁻¹ • ∑ k ∈ range N, g k ω
  have hN_card : (range N).card = N := card_range N
  have hN_pos : 0 < (range N).card := by simpa [hN_card] using hN
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hdiff_g_int : ∀ k ∈ range N, Integrable (fun ω ↦ ‖gradF (β_t ω) - g k ω‖ ^ 2) P := by
    intro k hk
    have hrew :
        (fun ω ↦ ‖gradF (β_t ω) - g k ω‖ ^ 2) =
          fun ω ↦
            (‖gradF (β_t ω) - gradF (β_s k ω)‖ ^ 2 - ‖gradF (β_s k ω)‖ ^ 2 + ‖g k ω‖ ^ 2) -
              2 * ⟪gradF (β_t ω), g k ω - gradF (β_s k ω)⟫ := by
      ext ω
      exact norm_sub_sq_decomp_single (gradF (β_t ω)) (gradF (β_s k ω)) (g k ω)
    rw [hrew]
    exact (((hdiff_s_sq k hk).sub (hgrad_s_sq k hk)).add (hg_sq k hk)).sub
      ((hcross_t.1 k hk).const_mul 2)
  have hpt_smooth :
      ∀ ω,
        F (β_t ω - η • gHat ω) ≤
          F (β_t ω) - η * ⟪gradF (β_t ω), gHat ω⟫ + (L * η ^ 2 / 2) * ‖gHat ω‖ ^ 2 := by
    intro ω
    have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq (β_t ω) (β_t ω - η • gHat ω)
    have hsub : (β_t ω - η • gHat ω) - β_t ω = -(η • gHat ω) := by abel
    have hinn : ⟪gradF (β_t ω), -(η • gHat ω)⟫ = -(η * ⟪gradF (β_t ω), gHat ω⟫) := by
      rw [inner_neg_right, real_inner_smul_right]
    have hnorm : ‖-(η • gHat ω)‖ ^ 2 = η ^ 2 * ‖gHat ω‖ ^ 2 := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hsub, hinn, hnorm] at hdesc
    linarith
  have hi1 : Integrable (fun ω ↦ F (β_t ω) - η * ⟪gradF (β_t ω), gHat ω⟫) P :=
    hF_t.sub (hgHat_unbiased.1.const_mul η)
  have hi2 :
      Integrable (fun ω ↦
        F (β_t ω) - η * ⟪gradF (β_t ω), gHat ω⟫ + (L * η ^ 2 / 2) * ‖gHat ω‖ ^ 2) P :=
    hi1.add (hhat_sq.const_mul _)
  have hint_step := integral_mono hF_next hi2 hpt_smooth
  rw [integral_add hi1 (hhat_sq.const_mul _),
    integral_sub hF_t (hgHat_unbiased.1.const_mul η),
    integral_const_mul, integral_const_mul, hgHat_unbiased.2.2] at hint_step
  have hpol_int :
      Integrable (fun ω ↦ ⟪gradF (β_t ω), -(η • gBar ω)⟫) P ∧
        ∫ ω, ⟪gradF (β_t ω), -(η • gBar ω)⟫ ∂P =
          -(η / 2) * (∫ ω, ‖gradF (β_t ω)‖ ^ 2 ∂P) -
            (η / (2 * (N : ℝ))) * (∑ k ∈ range N, ∫ ω, ‖g k ω‖ ^ 2 ∂P) +
            (η / (2 * (N : ℝ))) * ∑ k ∈ range N, ∫ ω, ‖gradF (β_t ω) - g k ω‖ ^ 2 ∂P := by
    have hpt_pol :
        ∀ ω,
          ⟪gradF (β_t ω), -(η • gBar ω)⟫ =
            -(η / 2) * ‖gradF (β_t ω)‖ ^ 2 -
              (η / (2 * (N : ℝ))) * (∑ k ∈ range N, ‖g k ω‖ ^ 2) +
              (η / (2 * (N : ℝ))) * ∑ k ∈ range N, ‖gradF (β_t ω) - g k ω‖ ^ 2 := by
      intro ω
      have hpol := avg_step_polarization (range N) hN_pos η 0 (gradF (β_t ω)) (fun k ↦ g k ω)
      simp only [hN_card, zero_mul, zero_div, add_zero] at hpol
      exact hpol
    have hp1 : Integrable (fun ω ↦ -(η / 2) * ‖gradF (β_t ω)‖ ^ 2) P :=
      hgrad_t_sq.const_mul _
    have hp2 :
        Integrable (fun ω ↦
          -(η / 2) * ‖gradF (β_t ω)‖ ^ 2 -
            (η / (2 * (N : ℝ))) * ∑ k ∈ range N, ‖g k ω‖ ^ 2) P :=
      hp1.sub ((integrable_sum_finset (range N) hg_sq).const_mul _)
    have hp3 :
        Integrable (fun ω ↦
          -(η / 2) * ‖gradF (β_t ω)‖ ^ 2 -
            (η / (2 * (N : ℝ))) * (∑ k ∈ range N, ‖g k ω‖ ^ 2) +
            (η / (2 * (N : ℝ))) * ∑ k ∈ range N, ‖gradF (β_t ω) - g k ω‖ ^ 2) P :=
      hp2.add ((integrable_sum_finset (range N) hdiff_g_int).const_mul _)
    have hfun :
        (fun ω ↦ ⟪gradF (β_t ω), -(η • gBar ω)⟫) =
          fun ω ↦
            -(η / 2) * ‖gradF (β_t ω)‖ ^ 2 -
              (η / (2 * (N : ℝ))) * (∑ k ∈ range N, ‖g k ω‖ ^ 2) +
              (η / (2 * (N : ℝ))) * ∑ k ∈ range N, ‖gradF (β_t ω) - g k ω‖ ^ 2 :=
      funext hpt_pol
    refine ⟨hfun ▸ hp3, ?_⟩
    rw [hfun, integral_add hp2 ((integrable_sum_finset (range N) hdiff_g_int).const_mul _),
      integral_sub hp1 ((integrable_sum_finset (range N) hg_sq).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_sum_finset (range N) hg_sq, integral_sum_finset (range N) hdiff_g_int]
  have hbar_align :
      -(η * ∫ ω, ⟪gradF (β_t ω), gBar ω⟫ ∂P) = ∫ ω, ⟪gradF (β_t ω), -(η • gBar ω)⟫ ∂P := by
    have hrew :
        (fun ω ↦ ⟪gradF (β_t ω), -(η • gBar ω)⟫) =
          fun ω ↦ -(η * ⟪gradF (β_t ω), gBar ω⟫) := by
      ext ω; rw [inner_neg_right, real_inner_smul_right]
    rw [hrew, integral_neg, integral_const_mul]
  have hpart :
      ∀ k ∈ range N,
        ∫ ω, ‖gradF (β_t ω) - g k ω‖ ^ 2 ∂P =
          (∫ ω, ‖gradF (β_t ω) - gradF (β_s k ω)‖ ^ 2 ∂P) -
            (∫ ω, ‖gradF (β_s k ω)‖ ^ 2 ∂P) + (∫ ω, ‖g k ω‖ ^ 2 ∂P) -
            2 * ∫ ω, ⟪gradF (β_t ω), g k ω - gradF (β_s k ω)⟫ ∂P := by
    intro k hk
    have hrew :
        (fun ω ↦ ‖gradF (β_t ω) - g k ω‖ ^ 2) =
          fun ω ↦
            (‖gradF (β_t ω) - gradF (β_s k ω)‖ ^ 2 - ‖gradF (β_s k ω)‖ ^ 2 + ‖g k ω‖ ^ 2) -
              2 * ⟪gradF (β_t ω), g k ω - gradF (β_s k ω)⟫ := by
      ext ω
      exact norm_sub_sq_decomp_single (gradF (β_t ω)) (gradF (β_s k ω)) (g k ω)
    have ha :
        Integrable (fun ω ↦ ‖gradF (β_t ω) - gradF (β_s k ω)‖ ^ 2 -
          ‖gradF (β_s k ω)‖ ^ 2) P :=
      (hdiff_s_sq k hk).sub (hgrad_s_sq k hk)
    have hb :
        Integrable (fun ω ↦ ‖gradF (β_t ω) - gradF (β_s k ω)‖ ^ 2 -
          ‖gradF (β_s k ω)‖ ^ 2 + ‖g k ω‖ ^ 2) P :=
      ha.add (hg_sq k hk)
    rw [hrew, integral_sub hb ((hcross_t.1 k hk).const_mul 2),
      integral_add ha (hg_sq k hk), integral_sub (hdiff_s_sq k hk) (hgrad_s_sq k hk),
      integral_const_mul]
  have hsum_part :
      ∑ k ∈ range N, ∫ ω, ‖gradF (β_t ω) - g k ω‖ ^ 2 ∂P =
        (∑ k ∈ range N, ∫ ω, ‖gradF (β_t ω) - gradF (β_s k ω)‖ ^ 2 ∂P) -
          (∑ k ∈ range N, ∫ ω, ‖gradF (β_s k ω)‖ ^ 2 ∂P) +
          (∑ k ∈ range N, ∫ ω, ‖g k ω‖ ^ 2 ∂P) -
          2 * ∑ k ∈ range N, ∫ ω, ⟪gradF (β_t ω), g k ω - gradF (β_s k ω)⟫ ∂P := by
    rw [sum_congr rfl hpart, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  have hL : 0 ≤ L := hsmooth.nonneg
  have hvar_sum :
      ∑ k ∈ range N, ∫ ω, ‖g k ω - gradF (β_s k ω)‖ ^ 2 ∂P ≤
        ξ * ∑ k ∈ range N, ∫ ω, ‖gradF (β_s k ω)‖ ^ 2 ∂P := by
    rw [mul_sum]
    exact sum_le_sum hvar
  have hloo_bound :
      -2 * ∑ k ∈ range N, ∫ ω, ⟪gradF (β_t ω), g k ω - gradF (β_s k ω)⟫ ∂P ≤
        2 * (κ * L * η / (N : ℝ)) *
          (ξ * ∑ k ∈ range N, ∫ ω, ‖gradF (β_s k ω)‖ ^ 2 ∂P) := by
    have hc_nonneg : 0 ≤ 2 * (κ * L * η / (N : ℝ)) := by positivity
    have h1 :
        -2 * ∑ k ∈ range N, ∫ ω, ⟪gradF (β_t ω), g k ω - gradF (β_s k ω)⟫ ∂P ≤
          2 * (κ * L * η / (N : ℝ)) *
            ∑ k ∈ range N, ∫ ω, ‖g k ω - gradF (β_s k ω)‖ ^ 2 ∂P := by
      linarith [hcross_t.2]
    exact h1.trans (mul_le_mul_of_nonneg_left hvar_sum hc_nonneg)
  have hsum_stale :
      ∑ k ∈ range N, ∫ ω, ‖gradF (β_t ω) - gradF (β_s k ω)‖ ^ 2 ∂P ≤
        (N : ℝ) * γ * ∫ ω, ‖gradF (β_t ω)‖ ^ 2 ∂P := by
    calc ∑ k ∈ range N, ∫ ω, ‖gradF (β_t ω) - gradF (β_s k ω)‖ ^ 2 ∂P
        ≤ ∑ _k ∈ range N, (γ * ∫ ω, ‖gradF (β_t ω)‖ ^ 2 ∂P) := sum_le_sum hstale
      _ = (N : ℝ) * γ * ∫ ω, ‖gradF (β_t ω)‖ ^ 2 ∂P := by
          rw [sum_const, card_range, nsmul_eq_mul]; ring
  have hη_div_nonneg : 0 ≤ η / (2 * (N : ℝ)) := by positivity
  have hLη_nonneg : 0 ≤ L * η ^ 2 / 2 := by positivity
  have hmul_sum :
      (η / (2 * (N : ℝ))) * (∑ k ∈ range N, ∫ ω, ‖gradF (β_t ω) - g k ω‖ ^ 2 ∂P) ≤
        (η / (2 * (N : ℝ))) *
          ((N : ℝ) * γ * (∫ ω, ‖gradF (β_t ω)‖ ^ 2 ∂P) -
            (∑ k ∈ range N, ∫ ω, ‖gradF (β_s k ω)‖ ^ 2 ∂P) +
            (∑ k ∈ range N, ∫ ω, ‖g k ω‖ ^ 2 ∂P) +
            2 * (κ * L * η / (N : ℝ)) *
              (ξ * ∑ k ∈ range N, ∫ ω, ‖gradF (β_s k ω)‖ ^ 2 ∂P)) := by
    refine mul_le_mul_of_nonneg_left ?_ hη_div_nonneg
    rw [hsum_part]
    linarith [hsum_stale, hloo_bound]
  have hmul_hat := mul_le_mul_of_nonneg_left hhat_var hLη_nonneg
  have halg :
      (∫ ω, F (β_t ω) ∂P) +
        (-(η / 2) * (∫ ω, ‖gradF (β_t ω)‖ ^ 2 ∂P) -
          η / (2 * (N : ℝ)) * (∑ k ∈ range N, ∫ ω, ‖g k ω‖ ^ 2 ∂P) +
          η / (2 * (N : ℝ)) *
            ((N : ℝ) * γ * (∫ ω, ‖gradF (β_t ω)‖ ^ 2 ∂P) -
              (∑ k ∈ range N, ∫ ω, ‖gradF (β_s k ω)‖ ^ 2 ∂P) +
              (∑ k ∈ range N, ∫ ω, ‖g k ω‖ ^ 2 ∂P) +
              2 * (κ * L * η / (N : ℝ)) *
                (ξ * ∑ k ∈ range N, ∫ ω, ‖gradF (β_s k ω)‖ ^ 2 ∂P))) +
        L * η ^ 2 / 2 *
          ((((N : ℝ) + ξ_eff) / (N : ℝ) ^ 2) * ∑ k ∈ range N, ∫ ω, ‖gradF (β_s k ω)‖ ^ 2 ∂P) =
      (∫ ω, F (β_t ω) ∂P) - (η * (1 - γ) / 2) * (∫ ω, ‖gradF (β_t ω)‖ ^ 2 ∂P) -
        (η / (2 * (N : ℝ))) * (1 - L * η * ((N : ℝ) + ξ_eff + 2 * κ * ξ) / (N : ℝ)) *
          ∑ k ∈ range N, ∫ ω, ‖gradF (β_s k ω)‖ ^ 2 ∂P := by
    field_simp
    ring
  linarith

/-- **General learning-rate geometric convergence for decoded PGC-CR estimators `gHat`:** under
strong convexity `0 < lam`, `L`-smoothness `0 < L`, `0 ≤ η ≤ 1 / (L * (N + ξ))`, and the step-size
compatibility condition `N + ξ_eff + 2 κ ξ ≤ N * (N + ξ)`, `β (t + 1) = β t - η • gHat t`
satisfies `(∫ ω, F (β t ω) ∂P) - F βStar ≤ (1 - η * lam * (1 - γ)) ^ t * (F β₀ - F βStar)`. -/
theorem theorem_cr_decoded_general_lr [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N)
    {lam L ξ ξ_eff γ η κ : ℝ}
    (hlam : 0 < lam) (hL : 0 < L) (hξ0 : 0 ≤ ξ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hη0 : 0 ≤ η) (hκ0 : 0 ≤ κ)
    (hη_le : η ≤ 1 / (L * ((N : ℝ) + ξ)))
    (hκ_bd : (N : ℝ) + ξ_eff + 2 * κ * ξ ≤ (N : ℝ) * ((N : ℝ) + ξ))
    {F : E → ℝ} {gradF : E → E} {βStar β₀ : E}
    (hconv : StrongConvexOn univ lam F) (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {β : ℕ → Ω → E} {s : ℕ → ℕ → ℕ} {g : ℕ → ℕ → Ω → E} {gHat : ℕ → Ω → E}
    (hβ0 : ∀ ω, β 0 ω = β₀)
    (hstep : ∀ t ω, β (t + 1) ω = β t ω - η • gHat t ω)
    (hF_int : ∀ t, Integrable (fun ω ↦ F (β t ω)) P)
    (hgrad_sq : ∀ t, Integrable (fun ω ↦ ‖gradF (β t ω)‖ ^ 2) P)
    (hg_sq : ∀ t, ∀ k ∈ range N, Integrable (fun ω ↦ ‖g (s t k) k ω‖ ^ 2) P)
    (hdiff_s_sq : ∀ t, ∀ k ∈ range N,
      Integrable (fun ω ↦ ‖gradF (β t ω) - gradF (β (s t k) ω)‖ ^ 2) P)
    (hhat_sq : ∀ t, Integrable (fun ω ↦ ‖gHat t ω‖ ^ 2) P)
    (hgHat_unbiased : ∀ t,
      Integrable (fun ω ↦ ⟪gradF (β t ω), gHat t ω⟫) P ∧
        Integrable (fun ω ↦ ⟪gradF (β t ω), (N : ℝ)⁻¹ • ∑ k ∈ range N, g (s t k) k ω⟫) P ∧
        ∫ ω, ⟪gradF (β t ω), gHat t ω⟫ ∂P =
          ∫ ω, ⟪gradF (β t ω), (N : ℝ)⁻¹ • ∑ k ∈ range N, g (s t k) k ω⟫ ∂P)
    (hhat_var : ∀ t,
      ∫ ω, ‖gHat t ω‖ ^ 2 ∂P ≤
        (((N : ℝ) + ξ_eff) / (N : ℝ) ^ 2) *
          ∑ k ∈ range N, ∫ ω, ‖gradF (β (s t k) ω)‖ ^ 2 ∂P)
    (hcross_t : ∀ t,
      (∀ k ∈ range N,
        Integrable (fun ω ↦ ⟪gradF (β t ω), g (s t k) k ω - gradF (β (s t k) ω)⟫) P) ∧
        -((κ * L * η / (N : ℝ)) *
            ∑ k ∈ range N, ∫ ω, ‖g (s t k) k ω - gradF (β (s t k) ω)‖ ^ 2 ∂P) ≤
          ∑ k ∈ range N, ∫ ω, ⟪gradF (β t ω), g (s t k) k ω - gradF (β (s t k) ω)⟫ ∂P)
    (hvar : ∀ t, ∀ k ∈ range N,
      ∫ ω, ‖g (s t k) k ω - gradF (β (s t k) ω)‖ ^ 2 ∂P ≤
        ξ * ∫ ω, ‖gradF (β (s t k) ω)‖ ^ 2 ∂P)
    (hstale : ∀ t, ∀ k ∈ range N,
      ∫ ω, ‖gradF (β t ω) - gradF (β (s t k) ω)‖ ^ 2 ∂P ≤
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
    have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.2 hN
    have hN_real : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.2 hN
    have hNξ_pos : 0 < (N : ℝ) + ξ := by linarith
    have hden_pos : 0 < L * ((N : ℝ) + ξ) := by positivity
    have hcoeff_nonneg :
        0 ≤ 1 - L * η * ((N : ℝ) + ξ_eff + 2 * κ * ξ) / (N : ℝ) := by
      by_cases hneg : 0 ≤ (N : ℝ) + ξ_eff + 2 * κ * ξ
      · have h1 :
            L * η * ((N : ℝ) + ξ_eff + 2 * κ * ξ) ≤
              ((N : ℝ) + ξ_eff + 2 * κ * ξ) / ((N : ℝ) + ξ) := by
          have hmul := mul_le_mul_of_nonneg_right hη_le
            (mul_nonneg hL.le hneg : 0 ≤ L * ((N : ℝ) + ξ_eff + 2 * κ * ξ))
          have hL_ne : L ≠ 0 := hL.ne'
          have hNξ_ne : (N : ℝ) + ξ ≠ 0 := hNξ_pos.ne'
          have hrew :
              1 / (L * ((N : ℝ) + ξ)) * (L * ((N : ℝ) + ξ_eff + 2 * κ * ξ)) =
                ((N : ℝ) + ξ_eff + 2 * κ * ξ) / ((N : ℝ) + ξ) := by
            field_simp
          linarith
        have h2 : ((N : ℝ) + ξ_eff + 2 * κ * ξ) / ((N : ℝ) + ξ) ≤ (N : ℝ) :=
          (div_le_iff₀ hNξ_pos).2 hκ_bd
        have hdiv : L * η * ((N : ℝ) + ξ_eff + 2 * κ * ξ) / (N : ℝ) ≤ 1 :=
          (div_le_one hN_pos).2 (h1.trans h2)
        linarith
      · have hmul_nonpos : L * η * ((N : ℝ) + ξ_eff + 2 * κ * ξ) / (N : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hL.le hη0) (le_of_not_ge hneg)) hN_pos.le
        linarith
    have hfactor_nonneg : 0 ≤ 1 - η * lam * (1 - γ) := by
      have h1γ_nn : 0 ≤ 1 - γ := by linarith
      have h1 : η * lam * (1 - γ) ≤ η * lam * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : η * lam ≤ η * L := mul_le_mul_of_nonneg_left hlamL hη0
      have h3 : η * L ≤ 1 := by
        have hden_ge : L ≤ L * ((N : ℝ) + ξ) := by nlinarith
        have hηL : η * L ≤ L / (L * ((N : ℝ) + ξ)) := by
          have := mul_le_mul_of_nonneg_right hη_le hL.le
          simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
        have hdiv_le : L / (L * ((N : ℝ) + ξ)) ≤ 1 := (div_le_one hden_pos).2 hden_ge
        linarith
      linarith
    induction t with
    | zero =>
      simp [hβ0, integral_const, probReal_univ]
    | succ t ih =>
      have hF_next : Integrable (fun ω ↦ F (β t ω - η • gHat t ω)) P := by
        simpa [← hstep t] using hF_int (t + 1)
      have hone_step := theorem_cr_decoded_one_step_descent hN hη0 hκ0 hsmooth (hF_int t)
        hF_next (hgrad_sq t) (fun k _ ↦ hgrad_sq (s t k)) (hg_sq t) (hdiff_s_sq t)
        (hhat_sq t) (hgHat_unbiased t) (hhat_var t) (hcross_t t) (hvar t) (hstale t)
      have hrew_next :
          (∫ ω, F (β (t + 1) ω) ∂P) = ∫ ω, F (β t ω - η • gHat t ω) ∂P := by
        congr 1; ext ω; rw [hstep t ω]
      rw [hrew_next]
      have hsum_nonneg : 0 ≤ ∑ k ∈ range N, ∫ ω, ‖gradF (β (s t k) ω)‖ ^ 2 ∂P :=
        sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      have hdrop :
          0 ≤ (η / (2 * (N : ℝ))) *
            (1 - L * η * ((N : ℝ) + ξ_eff + 2 * κ * ξ) / (N : ℝ)) *
            ∑ k ∈ range N, ∫ ω, ‖gradF (β (s t k) ω)‖ ^ 2 ∂P := by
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
          (∫ ω, F (β t ω - η • gHat t ω) ∂P) - F βStar ≤
            (1 - η * lam * (1 - γ)) * ((∫ ω, F (β t ω) ∂P) - F βStar) := by
        linarith
      calc (∫ ω, F (β t ω - η • gHat t ω) ∂P) - F βStar
          ≤ (1 - η * lam * (1 - γ)) * ((∫ ω, F (β t ω) ∂P) - F βStar) := hstep_gap
        _ ≤ (1 - η * lam * (1 - γ)) * ((1 - η * lam * (1 - γ)) ^ t * (F β₀ - F βStar)) :=
            mul_le_mul_of_nonneg_left ih hfactor_nonneg
        _ = (1 - η * lam * (1 - γ)) ^ (t + 1) * (F β₀ - F βStar) := by
            rw [pow_succ']; ring

/-- **Theorem 2 ( — per-evaluation staleness, general `η` and `κ`):**
when the staleness bound holds per evaluation `(i, j)` (`k ∈ range (n * c)`), PGC-CR with
non-positive Lemma 2 cross terms and leave-one-out bound `κ` converges at rate
`(1 - η * lam * (1 - γ)) ^ t` whenever `n * c + (1 + 2 κ) ξ ≤ (n * c) (n * c + ξ)`. -/
theorem theorem_cr_per_eval_general_lr_of_kappa [IsProbabilityMeasure P] {n c : ℕ}
    (hn : 0 < n) (hc : 0 < c) {lam L ξ γ η κ : ℝ}
    (hlam : 0 < lam) (hL : 0 < L) (hξ0 : 0 ≤ ξ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hη0 : 0 ≤ η) (hκ0 : 0 ≤ κ)
    (hη_le : η ≤ 1 / (L * (((n * c : ℕ) : ℝ) + ξ)))
    (hκ_bd : ((n * c : ℕ) : ℝ) + (1 + 2 * κ) * ξ ≤
      ((n * c : ℕ) : ℝ) * (((n * c : ℕ) : ℝ) + ξ))
    {F : E → ℝ} {gradF : E → E} {βStar β₀ : E}
    (hconv : StrongConvexOn univ lam F) (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {β : ℕ → Ω → E} {s : ℕ → ℕ → ℕ} {g : ℕ → ℕ → Ω → E}
    (hβ0 : ∀ ω, β 0 ω = β₀)
    (hstep : ∀ t ω,
      β (t + 1) ω = β t ω - η • (((n * c : ℕ) : ℝ)⁻¹ • ∑ k ∈ range (n * c), g (s t k) k ω))
    (hF_int : ∀ t, Integrable (fun ω ↦ F (β t ω)) P)
    (hgrad_sq : ∀ t, Integrable (fun ω ↦ ‖gradF (β t ω)‖ ^ 2) P)
    (hg_sq : ∀ t, ∀ k ∈ range (n * c), Integrable (fun ω ↦ ‖g (s t k) k ω‖ ^ 2) P)
    (hdiff_s_sq : ∀ t, ∀ k ∈ range (n * c),
      Integrable (fun ω ↦ ‖gradF (β t ω) - gradF (β (s t k) ω)‖ ^ 2) P)
    (hδ_sq : ∀ t, ∀ k ∈ range (n * c),
      Integrable (fun ω ↦ ‖g (s t k) k ω - gradF (β (s t k) ω)‖ ^ 2) P)
    (hsum_m_sq : ∀ t, Integrable (fun ω ↦ ‖∑ k ∈ range (n * c), gradF (β (s t k) ω)‖ ^ 2) P)
    (hhat_sq : ∀ t,
      Integrable (fun ω ↦ ‖((n * c : ℕ) : ℝ)⁻¹ • ∑ k ∈ range (n * c), g (s t k) k ω‖ ^ 2) P)
    (hcross_t : ∀ t,
      (∀ k ∈ range (n * c),
        Integrable (fun ω ↦ ⟪gradF (β t ω), g (s t k) k ω - gradF (β (s t k) ω)⟫) P) ∧
        -((κ * L * η / ((n * c : ℕ) : ℝ)) *
            ∑ k ∈ range (n * c), ∫ ω, ‖g (s t k) k ω - gradF (β (s t k) ω)‖ ^ 2 ∂P) ≤
          ∑ k ∈ range (n * c), ∫ ω, ⟪gradF (β t ω), g (s t k) k ω - gradF (β (s t k) ω)⟫ ∂P)
    (hcross_δ_sum : ∀ t,
      Integrable (fun ω ↦ ∑ k ∈ range (n * c), ∑ l ∈ (range (n * c)).erase k,
        ⟪g (s t k) k ω - gradF (β (s t k) ω), g (s t l) l ω - gradF (β (s t l) ω)⟫) P ∧
        ∫ ω, (∑ k ∈ range (n * c), ∑ l ∈ (range (n * c)).erase k,
          ⟪g (s t k) k ω - gradF (β (s t k) ω), g (s t l) l ω - gradF (β (s t l) ω)⟫) ∂P ≤ 0)
    (hcross_m_sum : ∀ t,
      Integrable (fun ω ↦ ∑ k ∈ range (n * c),
        ⟪∑ r ∈ range (n * c), gradF (β (s t r) ω), g (s t k) k ω - gradF (β (s t k) ω)⟫) P ∧
        ∫ ω, (∑ k ∈ range (n * c),
          ⟪∑ r ∈ range (n * c), gradF (β (s t r) ω), g (s t k) k ω - gradF (β (s t k) ω)⟫) ∂P ≤ 0)
    (hvar : ∀ t, ∀ k ∈ range (n * c),
      ∫ ω, ‖g (s t k) k ω - gradF (β (s t k) ω)‖ ^ 2 ∂P ≤
        ξ * ∫ ω, ‖gradF (β (s t k) ω)‖ ^ 2 ∂P)
    (hstale : ∀ t, ∀ k ∈ range (n * c),
      ∫ ω, ‖gradF (β t ω) - gradF (β (s t k) ω)‖ ^ 2 ∂P ≤
        γ * ∫ ω, ‖gradF (β t ω)‖ ^ 2 ∂P)
    (t : ℕ) :
    (∫ ω, F (β t ω) ∂P) - F βStar ≤
      (1 - η * lam * (1 - γ)) ^ t * (F β₀ - F βStar) := by
  let gHat : ℕ → Ω → E := fun t ω ↦ ((n * c : ℕ) : ℝ)⁻¹ • ∑ k ∈ range (n * c), g (s t k) k ω
  have hgHat_unbiased :
      ∀ k,
        Integrable (fun ω ↦ ⟪gradF (β k ω), gHat k ω⟫) P ∧
          Integrable (fun ω ↦ ⟪gradF (β k ω), ((n * c : ℕ) : ℝ)⁻¹ •
            ∑ j ∈ range (n * c), g (s k j) j ω⟫) P ∧
          ∫ ω, ⟪gradF (β k ω), gHat k ω⟫ ∂P =
            ∫ ω, ⟪gradF (β k ω), ((n * c : ℕ) : ℝ)⁻¹ •
              ∑ j ∈ range (n * c), g (s k j) j ω⟫ ∂P := by
    intro k
    have hint : Integrable (fun ω ↦ ⟪gradF (β k ω), gHat k ω⟫) P := by
      have hterm : ∀ j ∈ range (n * c), Integrable (fun ω ↦ ⟪gradF (β k ω), g (s k j) j ω⟫) P := by
        intro j hj
        have h1 := (hcross_t k).1 j hj
        have h2 : Integrable (fun ω ↦ ⟪gradF (β k ω), gradF (β (s k j) ω)⟫) P := by
          have hrew :
              (fun ω ↦ ⟪gradF (β k ω), gradF (β (s k j) ω)⟫) =
                fun ω ↦ (1 / 2 : ℝ) * (‖gradF (β k ω)‖ ^ 2 + ‖gradF (β (s k j) ω)‖ ^ 2 -
                  ‖gradF (β k ω) - gradF (β (s k j) ω)‖ ^ 2) := by
            ext ω; rw [norm_sub_sq_real]; ring
          rw [hrew]
          exact (((hgrad_sq k).add (hgrad_sq (s k j))).sub (hdiff_s_sq k j hj)).const_mul _
        have heq :
            (fun ω ↦ ⟪gradF (β k ω), g (s k j) j ω⟫) =
              fun ω ↦ ⟪gradF (β k ω), g (s k j) j ω - gradF (β (s k j) ω)⟫ +
                ⟪gradF (β k ω), gradF (β (s k j) ω)⟫ := by
          ext ω
          rw [← inner_add_right, sub_add_cancel]
        rw [heq]
        exact h1.add h2
      have hrew :
          (fun ω ↦ ⟪gradF (β k ω), gHat k ω⟫) =
            fun ω ↦ ((n * c : ℕ) : ℝ)⁻¹ * ∑ j ∈ range (n * c), ⟪gradF (β k ω), g (s k j) j ω⟫ := by
        ext ω
        dsimp [gHat]
        rw [real_inner_smul_right, inner_sum]
      rw [hrew]
      exact (integrable_sum_finset (range (n * c)) hterm).const_mul _
    exact ⟨hint, hint, rfl⟩
  have hhat_var :
      ∀ k,
        ∫ ω, ‖gHat k ω‖ ^ 2 ∂P ≤
          ((((n * c : ℕ) : ℝ) + ξ) / ((n * c : ℕ) : ℝ) ^ 2) *
            ∑ j ∈ range (n * c), ∫ ω, ‖gradF (β (s k j) ω)‖ ^ 2 ∂P :=
    fun k ↦ lemma_fr2_estimator_of_nonpos (fun j _ ↦ hgrad_sq (s k j)) (hδ_sq k) (hsum_m_sq k)
      (hcross_δ_sum k) (hcross_m_sum k) (hvar k)
  have hκ_bd' :
      ((n * c : ℕ) : ℝ) + ξ + 2 * κ * ξ ≤
        ((n * c : ℕ) : ℝ) * (((n * c : ℕ) : ℝ) + ξ) := by
    linarith [hκ_bd]
  exact theorem_cr_decoded_general_lr (Nat.mul_pos hn hc) hlam hL hξ0 hγ0 hγ1 hη0 hκ0
    hη_le hκ_bd' hconv hsmooth hβ0 hstep hF_int hgrad_sq hg_sq hdiff_s_sq hhat_sq
    hgHat_unbiased hhat_var hcross_t hvar hstale t

/-- **Theorem 2 ( — per-evaluation staleness formulation for `2 ≤ n * c`):**
when the staleness bound holds per evaluation `(i, j)` (`k ∈ range (n * c)`), with `0 ≤ ξ < 1`,
non-positive Lemma 2 cross terms, and leave-one-out correlation (`κ = 1`), the PGC-CR geometric
convergence bound holds at `η = 1 / (L * (n * c + ξ))` without requiring any lower bound on
`𝔼[‖¯∇^{(t)}‖^2]`. -/
theorem theorem_cr_of_per_eval_staleness [IsProbabilityMeasure P] {n c : ℕ}
    (hnc : 2 ≤ n * c) {lam L ξ γ η : ℝ}
    (hlam : 0 < lam) (hL : 0 < L) (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hη_eq : η = 1 / (L * (((n * c : ℕ) : ℝ) + ξ)))
    {F : E → ℝ} {gradF : E → E} {βStar β₀ : E}
    (hconv : StrongConvexOn univ lam F) (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {β : ℕ → Ω → E} {s : ℕ → ℕ → ℕ} {g : ℕ → ℕ → Ω → E}
    (hβ0 : ∀ ω, β 0 ω = β₀)
    (hstep : ∀ t ω,
      β (t + 1) ω = β t ω - η • (((n * c : ℕ) : ℝ)⁻¹ • ∑ k ∈ range (n * c), g (s t k) k ω))
    (hF_int : ∀ t, Integrable (fun ω ↦ F (β t ω)) P)
    (hgrad_sq : ∀ t, Integrable (fun ω ↦ ‖gradF (β t ω)‖ ^ 2) P)
    (hg_sq : ∀ t, ∀ k ∈ range (n * c), Integrable (fun ω ↦ ‖g (s t k) k ω‖ ^ 2) P)
    (hdiff_s_sq : ∀ t, ∀ k ∈ range (n * c),
      Integrable (fun ω ↦ ‖gradF (β t ω) - gradF (β (s t k) ω)‖ ^ 2) P)
    (hδ_sq : ∀ t, ∀ k ∈ range (n * c),
      Integrable (fun ω ↦ ‖g (s t k) k ω - gradF (β (s t k) ω)‖ ^ 2) P)
    (hsum_m_sq : ∀ t, Integrable (fun ω ↦ ‖∑ k ∈ range (n * c), gradF (β (s t k) ω)‖ ^ 2) P)
    (hhat_sq : ∀ t,
      Integrable (fun ω ↦ ‖((n * c : ℕ) : ℝ)⁻¹ • ∑ k ∈ range (n * c), g (s t k) k ω‖ ^ 2) P)
    (hcross_t : ∀ t,
      (∀ k ∈ range (n * c),
        Integrable (fun ω ↦ ⟪gradF (β t ω), g (s t k) k ω - gradF (β (s t k) ω)⟫) P) ∧
        -((1 * L * η / ((n * c : ℕ) : ℝ)) *
            ∑ k ∈ range (n * c), ∫ ω, ‖g (s t k) k ω - gradF (β (s t k) ω)‖ ^ 2 ∂P) ≤
          ∑ k ∈ range (n * c), ∫ ω, ⟪gradF (β t ω), g (s t k) k ω - gradF (β (s t k) ω)⟫ ∂P)
    (hcross_δ_sum : ∀ t,
      Integrable (fun ω ↦ ∑ k ∈ range (n * c), ∑ l ∈ (range (n * c)).erase k,
        ⟪g (s t k) k ω - gradF (β (s t k) ω), g (s t l) l ω - gradF (β (s t l) ω)⟫) P ∧
        ∫ ω, (∑ k ∈ range (n * c), ∑ l ∈ (range (n * c)).erase k,
          ⟪g (s t k) k ω - gradF (β (s t k) ω), g (s t l) l ω - gradF (β (s t l) ω)⟫) ∂P ≤ 0)
    (hcross_m_sum : ∀ t,
      Integrable (fun ω ↦ ∑ k ∈ range (n * c),
        ⟪∑ r ∈ range (n * c), gradF (β (s t r) ω), g (s t k) k ω - gradF (β (s t k) ω)⟫) P ∧
        ∫ ω, (∑ k ∈ range (n * c),
          ⟪∑ r ∈ range (n * c), gradF (β (s t r) ω), g (s t k) k ω - gradF (β (s t k) ω)⟫) ∂P ≤ 0)
    (hvar : ∀ t, ∀ k ∈ range (n * c),
      ∫ ω, ‖g (s t k) k ω - gradF (β (s t k) ω)‖ ^ 2 ∂P ≤
        ξ * ∫ ω, ‖gradF (β (s t k) ω)‖ ^ 2 ∂P)
    (hstale : ∀ t, ∀ k ∈ range (n * c),
      ∫ ω, ‖gradF (β t ω) - gradF (β (s t k) ω)‖ ^ 2 ∂P ≤
        γ * ∫ ω, ‖gradF (β t ω)‖ ^ 2 ∂P)
    (t : ℕ) :
    (∫ ω, F (β t ω) ∂P) - F βStar ≤
      (1 - lam * (1 - γ) / (L * (((n * c : ℕ) : ℝ) + ξ))) ^ t * (F β₀ - F βStar) := by
  have hn : 0 < n := Nat.pos_of_mul_pos_right (by omega : 0 < n * c)
  have hc : 0 < c := Nat.pos_of_mul_pos_left (by omega : 0 < n * c)
  have hnc_real : (2 : ℝ) ≤ ((n * c : ℕ) : ℝ) := by exact_mod_cast hnc
  have hη0 : 0 ≤ η := by rw [hη_eq]; positivity
  have hκ_bd :
      ((n * c : ℕ) : ℝ) + (1 + 2 * (1 : ℝ)) * ξ ≤
        ((n * c : ℕ) : ℝ) * (((n * c : ℕ) : ℝ) + ξ) := by
    nlinarith
  have hgen := theorem_cr_per_eval_general_lr_of_kappa (βStar := βStar) hn hc hlam hL hξ0 hγ0
    hγ1 hη0 zero_le_one hη_eq.le hκ_bd hconv hsmooth hβ0 hstep hF_int hgrad_sq hg_sq
    hdiff_s_sq hδ_sq hsum_m_sq hhat_sq hcross_t hcross_δ_sum hcross_m_sum hvar hstale t
  have hrate :
      1 - η * lam * (1 - γ) = 1 - lam * (1 - γ) / (L * (((n * c : ℕ) : ℝ) + ξ)) := by
    rw [hη_eq]
    ring
  rwa [hrate] at hgen

end PGCCRConvergence

/-! ### Section VI-C: Contraction Factor Comparison (PGC-CR vs. PGC-FR) -/

section RateComparison

/-- **Section VI-C contraction factor comparison (`preprint.tex:335`):** Whenever `0 < n`,
`0 < c`, `c ≤ n`, `0 ≤ lam`, `0 < L`, `0 ≤ ξ`, and `γ ≤ 1`, the PGC-CR contraction factor
`1 - lam * (1 - γ) / (L * (n * c + ξ))` in Theorem 2 is at most the PGC-FR contraction factor
`1 - lam * (1 - γ) / (n * L * (n + ξ))` in Theorem 1. -/
theorem pgcCr_contraction_le_pgcFr {n c : ℕ} (hn : 0 < n) (hc : 0 < c) (hcn : c ≤ n)
    {lam L ξ γ : ℝ} (hlam : 0 ≤ lam) (hL : 0 < L) (hξ : 0 ≤ ξ) (hγ : γ ≤ 1) :
    1 - lam * (1 - γ) / (L * (((n * c : ℕ) : ℝ) + ξ)) ≤
      1 - lam * (1 - γ) / ((n : ℝ) * L * ((n : ℝ) + ξ)) := by
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
  have hnc_pos : 0 < ((n * c : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos hn hc)
  have hcn_real : (c : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hcn
  have hden_cr_pos : 0 < L * (((n * c : ℕ) : ℝ) + ξ) := by positivity
  have hquad : ((n * c : ℕ) : ℝ) + ξ ≤ (n : ℝ) * ((n : ℝ) + ξ) := by
    push_cast
    nlinarith
  have hden_le : L * (((n * c : ℕ) : ℝ) + ξ) ≤ (n : ℝ) * L * ((n : ℝ) + ξ) := by
    have hmul := mul_le_mul_of_nonneg_left hquad hL.le
    linarith
  have hnum_nonneg : 0 ≤ lam * (1 - γ) := by
    have : 0 ≤ 1 - γ := by linarith
    positivity
  have hdiv :
      lam * (1 - γ) / ((n : ℝ) * L * ((n : ℝ) + ξ)) ≤
        lam * (1 - γ) / (L * (((n * c : ℕ) : ℝ) + ξ)) :=
    div_le_div_of_nonneg_left hnum_nonneg hden_cr_pos hden_le
  linarith

/-- Strict contraction rate advantage of PGC-CR over PGC-FR whenever `c < n`, `0 < lam`, `0 < L`,
`0 ≤ ξ`, and `γ < 1`. -/
theorem pgcCr_contraction_lt_pgcFr {n c : ℕ} (hc : 0 < c) (hcn : c < n)
    {lam L ξ γ : ℝ} (hlam : 0 < lam) (hL : 0 < L) (hξ : 0 ≤ ξ) (hγ : γ < 1) :
    1 - lam * (1 - γ) / (L * (((n * c : ℕ) : ℝ) + ξ)) <
      1 - lam * (1 - γ) / ((n : ℝ) * L * ((n : ℝ) + ξ)) := by
  have hn : 0 < n := Nat.lt_trans hc hcn
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
  have hnc_pos : 0 < ((n * c : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos hn hc)
  have hcn_real : (c : ℝ) < (n : ℝ) := Nat.cast_lt.2 hcn
  have hden_cr_pos : 0 < L * (((n * c : ℕ) : ℝ) + ξ) := by positivity
  have hquad : ((n * c : ℕ) : ℝ) + ξ < (n : ℝ) * ((n : ℝ) + ξ) := by
    push_cast
    nlinarith
  have hden_lt : L * (((n * c : ℕ) : ℝ) + ξ) < (n : ℝ) * L * ((n : ℝ) + ξ) := by
    have hmul := mul_lt_mul_of_pos_left hquad hL
    linarith
  have hnum_pos : 0 < lam * (1 - γ) := by
    have : 0 < 1 - γ := by linarith
    positivity
  have hdiv :
      lam * (1 - γ) / ((n : ℝ) * L * ((n : ℝ) + ξ)) <
        lam * (1 - γ) / (L * (((n * c : ℕ) : ℝ) + ξ)) :=
    div_lt_div_of_pos_left hnum_pos hden_cr_pos hden_lt
  linarith

end RateComparison

end Papers.arxiv_2607_20739
