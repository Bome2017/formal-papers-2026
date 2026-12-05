module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
James Tian, "Random Frame Decompositions from Weighted Residual Flows", arXiv:2601.00349
(2026-01-01), https://arxiv.org/abs/2601.00349. Original paper copyright (c) 2026 James Tian,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Analysis.PositiveTrace
public import Papers.arxiv_2601_00349.EnergyTree

/-!
# Trace-Biased WR Path Measure and Trace Extinction

This module formalizes the trace-biased weighted residual (WR) path measure `ν^tr`, the trace
supermartingale `T_n(ω) := re tr(R_{ω|_n})`, and the almost-sure trace extinction theorem for
trace-class positive operators `R₀` on a complex Hilbert space `H`:

1. **Trace-biased transition probabilities and path measure**:
   `Papers.arxiv_2601_00349.wrTraceWeight`, `Papers.arxiv_2601_00349.wrTraceTotal`,
   `Papers.arxiv_2601_00349.IsTraceAlive`, `Papers.arxiv_2601_00349.wrTraceProb`, and
   `Papers.arxiv_2601_00349.wrTraceMeasure` construct the Ionescu–Tulcea Borel probability measure
   `ν^tr` on `ℕ → Fin m` obtained by normalizing `re tr(D_{wj})` at trace-alive nodes
   (`S_w^tr > 0`) and falling back to a fixed reference probability vector `q` at trace-dead nodes
   (`S_w^tr = 0`).
2. **Trace supermartingale and extinction**:
   `Papers.arxiv_2601_00349.wrTraceProcess` defines `T_n(ω) := re tr(R_{ω|_n})`, establishes its
   nonnegativity, boundedness `T_n ≤ re tr(R₀)`, pathwise antitone decay, pointwise convergence to
   `re tr(R_∞(ω))`, adaptedness to `ProbabilityTheory.prefixFiltration (Fin m)`, integrability,
   and the supermartingale property under `ν^tr`. Under uniform leakage `HasLeakage R₀ P α`,
   one-step conditional contraction `E[T_{n+1} | ℱ_n] ≤ (1 - α / m) T_n` yields geometric decay
   `E[T_n] ≤ (1 - α / m)^n tr(R₀)`, `L¹(ν^tr)` and almost-sure convergence, and almost-sure
   operator extinction `R_∞(ω) = 0`.

## Main declarations

* `Papers.arxiv_2601_00349.wrTraceWeight`, `Papers.arxiv_2601_00349.wrTraceWeight_def`,
  `Papers.arxiv_2601_00349.wrTraceWeight_nonneg`.
* `Papers.arxiv_2601_00349.wrTraceTotal`, `Papers.arxiv_2601_00349.wrTraceTotal_def`,
  `Papers.arxiv_2601_00349.wrTraceTotal_nonneg`,
  `Papers.arxiv_2601_00349.wrTraceTotal_eq_re_operatorTrace_sum`.
* `Papers.arxiv_2601_00349.IsTraceAlive`, `Papers.arxiv_2601_00349.isTraceAlive_def`,
  `Papers.arxiv_2601_00349.isTraceAlive_iff`.
* `Papers.arxiv_2601_00349.wrTraceProb`, `Papers.arxiv_2601_00349.wrTraceProb_def`,
  `Papers.arxiv_2601_00349.wrTraceProb_of_isTraceAlive`,
  `Papers.arxiv_2601_00349.wrTraceProb_of_not_isTraceAlive`,
  `Papers.arxiv_2601_00349.wrTraceProb_nonneg`,
  `Papers.arxiv_2601_00349.sum_wrTraceProb_eq_one`.
* `Papers.arxiv_2601_00349.wrTraceMeasure`,
  `Papers.arxiv_2601_00349.instIsProbabilityMeasure_wrTraceMeasure`,
  `Papers.arxiv_2601_00349.wrTraceMeasure_wordCylinder`,
  `Papers.arxiv_2601_00349.wrTraceMeasure_real_wordCylinder`,
  `Papers.arxiv_2601_00349.eq_wrTraceMeasure_of_forall_wordCylinder`,
  `Papers.arxiv_2601_00349.eq_wrTraceMeasure_of_borel_forall_wordCylinder`,
  `Papers.arxiv_2601_00349.wrTraceMeasure_wordCylinder_eq_sum`.
* `Papers.arxiv_2601_00349.wrTraceProcess`, `Papers.arxiv_2601_00349.wrTraceProcess_def`,
  `Papers.arxiv_2601_00349.wrTraceProcess_zero`,
  `Papers.arxiv_2601_00349.wrTraceProcess_nonneg`,
  `Papers.arxiv_2601_00349.wrTraceProcess_le_init`,
  `Papers.arxiv_2601_00349.wrTraceProcess_antitone`,
  `Papers.arxiv_2601_00349.tendsto_wrTraceProcess`,
  `Papers.arxiv_2601_00349.stronglyMeasurable_wrTraceProcess`,
  `Papers.arxiv_2601_00349.integrable_wrTraceProcess`.
* `Papers.arxiv_2601_00349.condExp_wrTraceProcess_succ_le`,
  `Papers.arxiv_2601_00349.supermartingale_wrTraceProcess`,
  `Papers.arxiv_2601_00349.integral_wrTraceProcess_succ_le`,
  `Papers.arxiv_2601_00349.integral_wrTraceProcess_le`,
  `Papers.arxiv_2601_00349.tendsto_wrTraceProcess_ae_and_L1`,
  `Papers.arxiv_2601_00349.ae_wrLimit_eq_zero_wrTraceMeasure`,
  `Papers.arxiv_2601_00349.thm_7_1_trace_extinction`,
  `Papers.arxiv_2601_00349.thm_7_1_trace_extinction_explicit`,
  `Papers.arxiv_2601_00349.exists_wrTraceMeasure_extinction_witness`.

## Source correspondence

Corresponds to `wr-frame.tex` (`arXiv:2601.00349`):
*  (Section 7.1): `wrTraceWeight`, `wrTraceTotal`,
  `wrTraceTotal_eq_re_operatorTrace_sum`, `IsTraceAlive`, `wrTraceProb`, `wrTraceProb_nonneg`,
  `sum_wrTraceProb_eq_one`, `wrTraceMeasure`, `instIsProbabilityMeasure_wrTraceMeasure`,
  `wrTraceMeasure_wordCylinder`, `wrTraceMeasure_real_wordCylinder`,
  `eq_wrTraceMeasure_of_forall_wordCylinder`, `eq_wrTraceMeasure_of_borel_forall_wordCylinder`,
  `wrTraceMeasure_wordCylinder_eq_sum`.
*  (Section 7.2, ): `wrTraceProcess`, `wrTraceProcess_nonneg`,
  `wrTraceProcess_le_init`, `wrTraceProcess_antitone`, `tendsto_wrTraceProcess`,
  `stronglyMeasurable_wrTraceProcess`, `integrable_wrTraceProcess`,
  `condExp_wrTraceProcess_succ_le`, `supermartingale_wrTraceProcess`,
  `integral_wrTraceProcess_succ_le`, `integral_wrTraceProcess_le`,
  `tendsto_wrTraceProcess_ae_and_L1`, `ae_wrLimit_eq_zero_wrTraceMeasure`,
  `thm_7_1_trace_extinction`, `thm_7_1_trace_extinction_explicit`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_00349

open Filter MeasureTheory Topology
open scoped ENNReal InnerProduct InnerProductSpace NNReal ProbabilityTheory lp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### 1. Trace-Biased Transition Probabilities and Path Measure -/

section TraceMeasure

variable {m : ℕ}

/-- The trace-dissipated weight `s_{wj}^{\mathrm{tr}} := \mathrm{re}\,\mathrm{tr}(D_{wj})` leaving
node `w` along channel `j`. -/
noncomputable def wrTraceWeight (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (w : List (Fin m)) (j : Fin m) : ℝ :=
  RCLike.re (wrDissipated R₀ P w j).operatorTrace

/-- Definitional unfolding of `Papers.arxiv_2601_00349.wrTraceWeight`. -/
theorem wrTraceWeight_def (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (w : List (Fin m)) (j : Fin m) :
    wrTraceWeight R₀ P w j = RCLike.re (wrDissipated R₀ P w j).operatorTrace := rfl

/-- Every trace-dissipated weight `wrTraceWeight R₀ P w j` is nonnegative when `P j` is a star
projection. -/
theorem wrTraceWeight_nonneg (R₀ : H →L[ℂ] H) {P : Fin m → (H →L[ℂ] H)}
    (w : List (Fin m)) {j : Fin m} (hPj : IsStarProjection (P j)) :
    0 ≤ wrTraceWeight R₀ P w j := by
  rw [wrTraceWeight_def]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (wrDissipated_nonneg R₀ w hPj)).re_operatorTrace_nonneg

/-- The total trace-dissipated weight `S_w^{\mathrm{tr}} := \sum_j s_{wj}^{\mathrm{tr}}` leaving
node `w`. -/
noncomputable def wrTraceTotal (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (w : List (Fin m)) : ℝ :=
  ∑ j, wrTraceWeight R₀ P w j

/-- Definitional unfolding of `Papers.arxiv_2601_00349.wrTraceTotal`. -/
theorem wrTraceTotal_def (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (w : List (Fin m)) :
    wrTraceTotal R₀ P w = ∑ j, wrTraceWeight R₀ P w j := rfl

/-- The total trace-dissipated weight `wrTraceTotal R₀ P w` is nonnegative when every `P j` is a
star projection. -/
theorem wrTraceTotal_nonneg (R₀ : H →L[ℂ] H) {P : Fin m → (H →L[ℂ] H)}
    (hP : ∀ j, IsStarProjection (P j)) (w : List (Fin m)) :
    0 ≤ wrTraceTotal R₀ P w :=
  Finset.sum_nonneg fun j _ ↦ wrTraceWeight_nonneg R₀ w (hP j)

private lemma wrResidual_mem_traceClass {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hR₀_tc : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (w : List (Fin m)) :
    wrResidual R₀ P w ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
  ContinuousLinearMap.mem_traceClass_of_nonneg_of_le (wrResidual_nonneg hR₀ hP w)
    (wrResidual_le_init hR₀ hP w) hR₀_tc

private lemma wrDissipated_mem_traceClass {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hR₀_tc : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (w : List (Fin m)) (j : Fin m) :
    wrDissipated R₀ P w j ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
  ContinuousLinearMap.mem_traceClass_of_nonneg_of_le (wrDissipated_nonneg R₀ w (hP j))
    ((wrDissipated_le hR₀ hP w j).trans (wrResidual_le_init hR₀ hP w)) hR₀_tc

/-- When `0 ≤ R₀` is trace class and each `P j` is a star projection, the total trace-dissipated
weight `wrTraceTotal R₀ P w` equals the trace of `R_w^{1/2} (\sum_j P_j) R_w^{1/2}`. -/
theorem wrTraceTotal_eq_re_operatorTrace_sum {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hR₀_tc : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (w : List (Fin m)) :
    wrTraceTotal R₀ P w =
      RCLike.re ((wrResidual R₀ P w).posSqrt ∘L (∑ j, P j) ∘L
        (wrResidual R₀ P w).posSqrt).operatorTrace := by
  have hsum_op :
      (wrResidual R₀ P w).posSqrt ∘L (∑ j, P j) ∘L (wrResidual R₀ P w).posSqrt =
        ∑ j, wrDissipated R₀ P w j := by
    ext x
    simp [wrDissipated_def]
  let b₀ := (exists_hilbertBasis ℂ H).choose_spec.choose
  have hdiag (j : Fin m) : (wrDissipated R₀ P w j).HasSummableDiagonalTrace b₀ :=
    ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
      (wrDissipated_mem_traceClass hR₀ hP hR₀_tc w j) b₀
  rw [hsum_op, ContinuousLinearMap.operatorTrace_finset_sum fun j _ ↦ hdiag j, map_sum,
    wrTraceTotal_def]
  rfl

/-- Predicate stating that node `w` is trace-alive (`0 < wrTraceTotal R₀ P w`). -/
def IsTraceAlive (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (w : List (Fin m)) : Prop :=
  0 < wrTraceTotal R₀ P w

/-- Definitional unfolding of `Papers.arxiv_2601_00349.IsTraceAlive`. -/
theorem isTraceAlive_def (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (w : List (Fin m)) :
    IsTraceAlive R₀ P w = (0 < wrTraceTotal R₀ P w) := rfl

/-- Characterization of `IsTraceAlive R₀ P w`. -/
@[simp, grind =]
theorem isTraceAlive_iff (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (w : List (Fin m)) :
    IsTraceAlive R₀ P w ↔ 0 < wrTraceTotal R₀ P w := Iff.rfl

/-- Trace-biased transition probability `p^{\mathrm{tr}}(j \mid w)` from node `w` to child `j`,
normalizing `wrTraceWeight R₀ P w j` at trace-alive nodes and defaulting to `q j` at trace-dead
nodes. -/
noncomputable def wrTraceProb (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (q : Fin m → ℝ) (w : List (Fin m)) (j : Fin m) : ℝ :=
  if 0 < wrTraceTotal R₀ P w then wrTraceWeight R₀ P w j / wrTraceTotal R₀ P w else q j

/-- Definitional unfolding of `Papers.arxiv_2601_00349.wrTraceProb`. -/
theorem wrTraceProb_def (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (q : Fin m → ℝ) (w : List (Fin m)) (j : Fin m) :
    wrTraceProb R₀ P q w j =
      if 0 < wrTraceTotal R₀ P w then wrTraceWeight R₀ P w j / wrTraceTotal R₀ P w else q j :=
  rfl

/-- Evaluation of `wrTraceProb` at a trace-alive node. -/
theorem wrTraceProb_of_isTraceAlive {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    {q : Fin m → ℝ} {w : List (Fin m)} (hw : IsTraceAlive R₀ P w) (j : Fin m) :
    wrTraceProb R₀ P q w j = wrTraceWeight R₀ P w j / wrTraceTotal R₀ P w := by
  rw [wrTraceProb_def, ite_eq_left (isTraceAlive_iff R₀ P w |>.mp hw)]

/-- Evaluation of `wrTraceProb` at a trace-dead node. -/
theorem wrTraceProb_of_not_isTraceAlive {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    {q : Fin m → ℝ} {w : List (Fin m)} (hw : ¬ IsTraceAlive R₀ P w) (j : Fin m) :
    wrTraceProb R₀ P q w j = q j := by
  rw [wrTraceProb_def, ite_eq_right ((not_congr (isTraceAlive_iff R₀ P w)).mp hw)]

/-- Every trace-biased transition probability `wrTraceProb R₀ P q w j` is nonnegative when every
`P k` is a star projection and every `q k ≥ 0`. -/
theorem wrTraceProb_nonneg (R₀ : H →L[ℂ] H) {P : Fin m → (H →L[ℂ] H)} {q : Fin m → ℝ}
    (hP : ∀ j, IsStarProjection (P j)) (hq_nonneg : ∀ j, 0 ≤ q j)
    (w : List (Fin m)) (j : Fin m) : 0 ≤ wrTraceProb R₀ P q w j := by
  rw [wrTraceProb_def]
  split_ifs with hS
  · exact div_nonneg (wrTraceWeight_nonneg R₀ w (hP j)) hS.le
  · exact hq_nonneg j

/-- At every node `w`, the trace-biased transition probabilities sum to `1`. -/
theorem sum_wrTraceProb_eq_one (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) {q : Fin m → ℝ}
    (hq_sum : ∑ j, q j = 1) (w : List (Fin m)) : ∑ j, wrTraceProb R₀ P q w j = 1 := by
  simp only [wrTraceProb_def]
  split_ifs with hS
  · rw [← Finset.sum_div, ← wrTraceTotal_def, div_self hS.ne']
  · exact hq_sum

/-- The trace-biased WR path measure `ν^{\mathrm{tr}}` on `ℕ → Fin m`, constructed as the
Ionescu–Tulcea tree-indexed Markov path measure of `wrTraceProb R₀ P q`. -/
noncomputable def wrTraceMeasure (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (q : Fin m → ℝ) (hP : ∀ j, IsStarProjection (P j)) (hq_nonneg : ∀ j, 0 ≤ q j)
    (hq_sum : ∑ j, q j = 1) : Measure (ℕ → Fin m) :=
  ProbabilityTheory.treePathMeasure (wrTraceProb R₀ P q)
    (wrTraceProb_nonneg R₀ hP hq_nonneg) (sum_wrTraceProb_eq_one R₀ P hq_sum)

/-- The trace-biased WR path measure `wrTraceMeasure` is a probability measure. -/
instance instIsProbabilityMeasure_wrTraceMeasure (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (q : Fin m → ℝ) (hP : ∀ j, IsStarProjection (P j)) (hq_nonneg : ∀ j, 0 ≤ q j)
    (hq_sum : ∑ j, q j = 1) :
    IsProbabilityMeasure (wrTraceMeasure R₀ P q hP hq_nonneg hq_sum) := by
  rw [wrTraceMeasure]
  infer_instance

/-- Exact extended-real mass of a word cylinder under `wrTraceMeasure`. -/
theorem wrTraceMeasure_wordCylinder (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (q : Fin m → ℝ) (hP : ∀ j, IsStarProjection (P j)) (hq_nonneg : ∀ j, 0 ≤ q j)
    (hq_sum : ∑ j, q j = 1) (w : List (Fin m)) :
    wrTraceMeasure R₀ P q hP hq_nonneg hq_sum (ProbabilityTheory.wordCylinder w) =
      ENNReal.ofReal (ProbabilityTheory.wordWeight (wrTraceProb R₀ P q) w) :=
  ProbabilityTheory.treePathMeasure_wordCylinder _ _ _ w

/-- Real-valued probability of a word cylinder under `wrTraceMeasure`. -/
theorem wrTraceMeasure_real_wordCylinder (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (q : Fin m → ℝ) (hP : ∀ j, IsStarProjection (P j)) (hq_nonneg : ∀ j, 0 ≤ q j)
    (hq_sum : ∑ j, q j = 1) (w : List (Fin m)) :
    (wrTraceMeasure R₀ P q hP hq_nonneg hq_sum).real (ProbabilityTheory.wordCylinder w) =
      ProbabilityTheory.wordWeight (wrTraceProb R₀ P q) w :=
  ProbabilityTheory.treePathMeasure_real_wordCylinder _ _ _ w

/-- Uniqueness of `wrTraceMeasure`: any measure on `ℕ → Fin m` matching the trace-biased cylinder
weights on every `ProbabilityTheory.wordCylinder w` equals `wrTraceMeasure`. -/
theorem eq_wrTraceMeasure_of_forall_wordCylinder (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (q : Fin m → ℝ) (hP : ∀ j, IsStarProjection (P j)) (hq_nonneg : ∀ j, 0 ≤ q j)
    (hq_sum : ∑ j, q j = 1) {μ : Measure (ℕ → Fin m)}
    (hμ : ∀ w : List (Fin m),
      μ (ProbabilityTheory.wordCylinder w) =
        ENNReal.ofReal (ProbabilityTheory.wordWeight (wrTraceProb R₀ P q) w)) :
    μ = wrTraceMeasure R₀ P q hP hq_nonneg hq_sum :=
  ProbabilityTheory.eq_treePathMeasure_of_forall_wordCylinder _ _ hμ

private lemma subst_measure_apply {α : Type*} {m₁ m₂ : MeasurableSpace α} (hm : m₁ = m₂)
    (μ : @Measure α m₁) (s : Set α) : (hm ▸ μ) s = μ s := by
  subst hm
  rfl

/-- Uniqueness of `wrTraceMeasure` with respect to the explicit Borel σ-algebra `borel (ℕ → Fin m)`
via `ProbabilityTheory.borel_eq_pi_of_finite_discrete`. -/
theorem eq_wrTraceMeasure_of_borel_forall_wordCylinder (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (q : Fin m → ℝ) (hP : ∀ j, IsStarProjection (P j)) (hq_nonneg : ∀ j, 0 ≤ q j)
    (hq_sum : ∑ j, q j = 1) (μ : @Measure (ℕ → Fin m) (borel (ℕ → Fin m)))
    (hμ : ∀ w : List (Fin m),
      μ (ProbabilityTheory.wordCylinder w) =
        ENNReal.ofReal (ProbabilityTheory.wordWeight (wrTraceProb R₀ P q) w)) :
    ∀ s : Set (ℕ → Fin m), μ s = wrTraceMeasure R₀ P q hP hq_nonneg hq_sum s := by
  have hm : borel (ℕ → Fin m) = MeasurableSpace.pi :=
    ProbabilityTheory.borel_eq_pi_of_finite_discrete (Fin m)
  have heq : (hm ▸ μ) = wrTraceMeasure R₀ P q hP hq_nonneg hq_sum :=
    eq_wrTraceMeasure_of_forall_wordCylinder R₀ P q hP hq_nonneg hq_sum fun w ↦ by
      rw [subst_measure_apply, hμ w]
  intro s
  rw [← subst_measure_apply hm μ s, heq]

/-- Cylinder consistency for `wrTraceMeasure`: `ν^tr([w]) = ∑ j, ν^tr([wj])`. -/
theorem wrTraceMeasure_wordCylinder_eq_sum (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (q : Fin m → ℝ) (hP : ∀ j, IsStarProjection (P j)) (hq_nonneg : ∀ j, 0 ≤ q j)
    (hq_sum : ∑ j, q j = 1) (w : List (Fin m)) :
    wrTraceMeasure R₀ P q hP hq_nonneg hq_sum (ProbabilityTheory.wordCylinder w) =
      ∑ j : Fin m,
        wrTraceMeasure R₀ P q hP hq_nonneg hq_sum (ProbabilityTheory.wordCylinder (w ++ [j])) := by
  simp_rw [wrTraceMeasure_wordCylinder, ProbabilityTheory.wordWeight_append_singleton,
    ENNReal.ofReal_mul (ProbabilityTheory.wordWeight_nonneg
      (wrTraceProb_nonneg R₀ hP hq_nonneg) w), ← Finset.mul_sum,
    ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ wrTraceProb_nonneg R₀ hP hq_nonneg w j),
    sum_wrTraceProb_eq_one R₀ P hq_sum w, ENNReal.ofReal_one, mul_one]

end TraceMeasure

/-! ### 2. Trace Supermartingale and Trace Extinction -/

section TraceExtinction

variable {m : ℕ}

/-- The trace process `T_n(ω) := \mathrm{re}\,\mathrm{tr}(R_{ω|_n})` along infinite branches
`ω : ℕ → Fin m`. -/
noncomputable def wrTraceProcess (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (n : ℕ) (ω : ℕ → Fin m) : ℝ :=
  RCLike.re (wrBranchResidual R₀ P ω n).operatorTrace

/-- Definitional unfolding of `Papers.arxiv_2601_00349.wrTraceProcess`. -/
theorem wrTraceProcess_def (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (n : ℕ) (ω : ℕ → Fin m) :
    wrTraceProcess R₀ P n ω = RCLike.re (wrBranchResidual R₀ P ω n).operatorTrace := rfl

/-- At time `0`, `wrTraceProcess R₀ P 0 ω` equals `RCLike.re R₀.operatorTrace`. -/
@[simp, grind =]
theorem wrTraceProcess_zero (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H)) (ω : ℕ → Fin m) :
    wrTraceProcess R₀ P 0 ω = RCLike.re R₀.operatorTrace := by
  rw [wrTraceProcess_def, wrBranchResidual_zero]

/-- Every value `wrTraceProcess R₀ P n ω` is nonnegative when `0 ≤ R₀` and every `P j` is a star
projection. -/
theorem wrTraceProcess_nonneg {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j)) (n : ℕ) (ω : ℕ → Fin m) :
    0 ≤ wrTraceProcess R₀ P n ω := by
  rw [wrTraceProcess_def]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (wrBranchResidual_nonneg hR₀ hP ω n)).re_operatorTrace_nonneg

/-- Along every branch `ω`, the trace sequence `n ↦ wrTraceProcess R₀ P n ω` is antitone when
`0 ≤ R₀` is trace class and each `P j` is a star projection. -/
theorem wrTraceProcess_antitone {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hR₀_tc : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (ω : ℕ → Fin m) : Antitone (fun n ↦ wrTraceProcess R₀ P n ω) := by
  intro a b hab
  dsimp only
  rw [wrTraceProcess_def, wrTraceProcess_def]
  have ha_tc :
      wrBranchResidual R₀ P ω a ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    ContinuousLinearMap.mem_traceClass_of_nonneg_of_le
      (wrBranchResidual_nonneg hR₀ hP ω a) (wrBranchResidual_le_init hR₀ hP ω a) hR₀_tc
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (wrBranchResidual_nonneg hR₀ hP ω b)).re_operatorTrace_le_of_le
      (wrBranchResidual_antitone hR₀ hP ω hab) ha_tc

/-- Every value `wrTraceProcess R₀ P n ω` is bounded above by `RCLike.re R₀.operatorTrace` when
`0 ≤ R₀` is trace class and each `P j` is a star projection. -/
theorem wrTraceProcess_le_init {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hR₀_tc : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (n : ℕ) (ω : ℕ → Fin m) :
    wrTraceProcess R₀ P n ω ≤ RCLike.re R₀.operatorTrace := by
  simpa using wrTraceProcess_antitone hR₀ hP hR₀_tc ω (Nat.zero_le n)

/-- Pointwise convergence of the trace process `n ↦ wrTraceProcess R₀ P n ω` to
`RCLike.re (wrLimit R₀ P ω).operatorTrace` for every branch `ω`. -/
theorem tendsto_wrTraceProcess {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hR₀_tc : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (ω : ℕ → Fin m) :
    Tendsto (fun n ↦ wrTraceProcess R₀ P n ω) atTop
      (𝓝 (RCLike.re (wrLimit R₀ P ω).operatorTrace)) := by
  have hR0 :
      wrBranchResidual R₀ P ω 0 ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
    simpa [wrBranchResidual_zero] using hR₀_tc
  exact (ContinuousLinearMap.tendsto_re_operatorTrace_of_antitone_sot
    (wrBranchResidual_antitone hR₀ hP ω) (wrBranchResidual_nonneg hR₀ hP ω) hR0
    (tendsto_wrBranchResidual_sot hR₀ hP ω)).congr fun n ↦ rfl

private lemma wrTraceProcess_eq_comp_prefixList (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (n : ℕ) :
    wrTraceProcess R₀ P n =
      fun ω ↦ RCLike.re (wrResidual R₀ P (ProbabilityTheory.prefixList n ω)).operatorTrace := by
  ext ω
  rw [wrTraceProcess_def, wrBranchResidual_def]

/-- `wrTraceProcess R₀ P n` is strongly measurable with respect to the `n`-th prefix σ-algebra
`ProbabilityTheory.prefixFiltration (Fin m) n`. -/
theorem stronglyMeasurable_wrTraceProcess (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (n : ℕ) :
    StronglyMeasurable[ProbabilityTheory.prefixFiltration (Fin m) n] (wrTraceProcess R₀ P n) := by
  rw [wrTraceProcess_eq_comp_prefixList]
  exact ProbabilityTheory.stronglyMeasurable_comp_prefixList n
    (fun w ↦ RCLike.re (wrResidual R₀ P w).operatorTrace)

private lemma nonempty_fin_of_sum_eq_one {q : Fin m → ℝ} (hq_sum : ∑ j, q j = 1) :
    Nonempty (Fin m) := by
  by_contra hE
  rw [not_nonempty_iff] at hE
  simp at hq_sum

private lemma pos_natCast_of_sum_eq_one {q : Fin m → ℝ} (hq_sum : ∑ j, q j = 1) :
    (0 : ℝ) < (m : ℝ) := by
  refine Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun hm ↦ ?_)
  subst hm
  simp at hq_sum

private lemma wrTraceProcess_eq_zero_of_init_zero {P : Fin m → (H →L[ℂ] H)}
    (hP : ∀ j, IsStarProjection (P j)) (n : ℕ) (ω : ℕ → Fin m) :
    wrTraceProcess (0 : H →L[ℂ] H) P n ω = 0 := by
  have h0 : (0 : H →L[ℂ] H) ≤ 0 := le_rfl
  have h0_tc : (0 : H →L[ℂ] H) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    Submodule.zero_mem _
  have hnn := wrTraceProcess_nonneg h0 hP n ω
  have hle := wrTraceProcess_le_init h0 hP h0_tc n ω
  simp only [ContinuousLinearMap.operatorTrace_zero, map_zero] at hle
  linarith

/-- `wrTraceProcess R₀ P n` is integrable under `wrTraceMeasure`. -/
theorem integrable_wrTraceProcess (R₀ : H →L[ℂ] H) (P : Fin m → (H →L[ℂ] H))
    (q : Fin m → ℝ) (hP : ∀ j, IsStarProjection (P j)) (hq_nonneg : ∀ j, 0 ≤ q j)
    (hq_sum : ∑ j, q j = 1) (n : ℕ) :
    Integrable (wrTraceProcess R₀ P n) (wrTraceMeasure R₀ P q hP hq_nonneg hq_sum) := by
  have hm_ne : Nonempty (Fin m) := nonempty_fin_of_sum_eq_one hq_sum
  have hsm : StronglyMeasurable (wrTraceProcess R₀ P n) :=
    (stronglyMeasurable_wrTraceProcess R₀ P n).mono
      ((ProbabilityTheory.prefixFiltration (Fin m)).le n)
  let g : List (Fin m) → ℝ := fun w ↦ RCLike.re (wrResidual R₀ P w).operatorTrace
  let M : ℝ := Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr
      ⟨⟨ProbabilityTheory.prefixList n (fun _ ↦ Classical.arbitrary (Fin m)),
        ProbabilityTheory.length_prefixList n _⟩⟩)
    (fun w : {w : List (Fin m) // w.length = n} ↦ ‖g w.1‖)
  refine Integrable.of_bound hsm.aestronglyMeasurable M (Eventually.of_forall fun ω ↦ ?_)
  have hval : wrTraceProcess R₀ P n ω =
      g (ProbabilityTheory.prefixList n ω) := by
    rw [wrTraceProcess_def, wrBranchResidual_def]
  rw [hval]
  exact Finset.le_sup' (fun w : {w : List (Fin m) // w.length = n} ↦ ‖g w.1‖)
    (Finset.mem_univ ⟨ProbabilityTheory.prefixList n ω, ProbabilityTheory.length_prefixList n ω⟩)

private lemma re_operatorTrace_wrResidual_append_singleton {R₀ : H →L[ℂ] H}
    {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hR₀_tc : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (w : List (Fin m)) (j : Fin m) :
    RCLike.re (wrResidual R₀ P (w ++ [j])).operatorTrace =
      RCLike.re (wrResidual R₀ P w).operatorTrace - wrTraceWeight R₀ P w j := by
  have hsub := wrResidual_sub_append_singleton hR₀ hP w j
  have heq : wrResidual R₀ P w = wrResidual R₀ P (w ++ [j]) + wrDissipated R₀ P w j := by
    rw [← hsub]
    abel
  have h1 := wrResidual_mem_traceClass hR₀ hP hR₀_tc (w ++ [j])
  have h2 := wrDissipated_mem_traceClass hR₀ hP hR₀_tc w j
  have htr : (wrResidual R₀ P w).operatorTrace =
      (wrResidual R₀ P (w ++ [j])).operatorTrace + (wrDissipated R₀ P w j).operatorTrace := by
    rw [← ContinuousLinearMap.operatorTrace_add_of_mem_traceClass h1 h2, ← heq]
  have hre := congrArg (RCLike.re (K := ℂ)) htr
  rw [map_add, ← wrTraceWeight_def] at hre
  linarith

private lemma le_wrTraceTotal_of_hasLeakage {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)} {α : ℝ}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hR₀_tc : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (hLeak : HasLeakage R₀ P α) (w : List (Fin m)) :
    α * RCLike.re (wrResidual R₀ P w).operatorTrace ≤ wrTraceTotal R₀ P w := by
  have hsub : (wrResidual R₀ P w).posSqrt.range.topologicalClosure ≤ wrInitialSupport R₀ :=
    Submodule.topologicalClosure_minimal
      (s := (wrResidual R₀ P w).posSqrt.range) (t := wrInitialSupport R₀)
      (by
        rintro _ ⟨x, rfl⟩
        exact wrResidual_posSqrt_apply_mem_wrInitialSupport hR₀ hP w x)
      (by
        rw [wrInitialSupport_def]
        exact R₀.posSqrt.range.isClosed_topologicalClosure)
  have hquad : ∀ v ∈ (wrResidual R₀ P w).posSqrt.range.topologicalClosure,
      α * ‖v‖ ^ 2 ≤ ∑ j, RCLike.re ⟪v, P j v⟫_ℂ := fun v hv ↦
    ((hasLeakage_iff R₀ P α).mp hLeak).2 v (hsub hv)
  have hge := ContinuousLinearMap.re_operatorTrace_conj_posSqrt_proj_sum_ge P
    (wrResidual_nonneg hR₀ hP w) (wrResidual_mem_traceClass hR₀ hP hR₀_tc w) hquad
  simpa only [wrTraceTotal_def, wrTraceWeight_def, wrDissipated_def] using hge

private lemma wrTraceTotal_le_mul_re_operatorTrace {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hR₀_tc : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (w : List (Fin m)) :
    wrTraceTotal R₀ P w ≤ (m : ℝ) * RCLike.re (wrResidual R₀ P w).operatorTrace := by
  have hle_j (j : Fin m) :
      wrTraceWeight R₀ P w j ≤ RCLike.re (wrResidual R₀ P w).operatorTrace := by
    rw [wrTraceWeight_def]
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (wrDissipated_nonneg R₀ w (hP j))).re_operatorTrace_le_of_le
      (wrDissipated_le hR₀ hP w j) (wrResidual_mem_traceClass hR₀ hP hR₀_tc w)
  calc wrTraceTotal R₀ P w
      = ∑ j : Fin m, wrTraceWeight R₀ P w j := wrTraceTotal_def R₀ P w
    _ ≤ ∑ _j : Fin m, RCLike.re (wrResidual R₀ P w).operatorTrace :=
        Finset.sum_le_sum fun j _ ↦ hle_j j
    _ = (m : ℝ) * RCLike.re (wrResidual R₀ P w).operatorTrace := by simp

private lemma sum_wrTraceProb_mul_re_operatorTrace_le {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    {q : Fin m → ℝ} {α : ℝ} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hR₀_tc : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (hq_sum : ∑ j, q j = 1) (hLeak : HasLeakage R₀ P α) (w : List (Fin m)) :
    ∑ j : Fin m, wrTraceProb R₀ P q w j *
        RCLike.re (wrResidual R₀ P (w ++ [j])).operatorTrace ≤
      (1 - α / (m : ℝ)) * RCLike.re (wrResidual R₀ P w).operatorTrace := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := pos_natCast_of_sum_eq_one hq_sum
  set A : ℝ := RCLike.re (wrResidual R₀ P w).operatorTrace
  set s : Fin m → ℝ := fun j ↦ wrTraceWeight R₀ P w j
  set S : ℝ := wrTraceTotal R₀ P w
  have hA_nn : 0 ≤ A :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (wrResidual_nonneg hR₀ hP w)).re_operatorTrace_nonneg
  have hleak_w : α * A ≤ S := le_wrTraceTotal_of_hasLeakage hR₀ hP hR₀_tc hLeak w
  have hα_pos : 0 < α := ((hasLeakage_iff R₀ P α).mp hLeak).1
  by_cases hS : 0 < S
  · have hS_le_mA : S ≤ (m : ℝ) * A :=
      wrTraceTotal_le_mul_re_operatorTrace hR₀ hP hR₀_tc w
    have hA_pos : 0 < A := by
      by_contra hA_le
      have hnonpos : (m : ℝ) * A ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm_pos.le (not_lt.mp hA_le)
      linarith
    have hcs : S ^ 2 ≤ (m : ℝ) * ∑ j : Fin m, s j ^ 2 := by
      simpa [S, wrTraceTotal_def] using
        (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m))) (f := s))
    have hsq_ge : S ^ 2 / ((m : ℝ) * S) ≤ (∑ j : Fin m, s j ^ 2) / S := by
      rw [div_le_div_iff₀ (mul_pos hm_pos hS) hS]
      nlinarith [hcs, hS]
    have hS_div_m : S / (m : ℝ) ≤ (∑ j : Fin m, s j ^ 2) / S := by
      have heq : S ^ 2 / ((m : ℝ) * S) = S / (m : ℝ) := by
        field_simp [hS.ne', hm_pos.ne']
      rwa [heq] at hsq_ge
    have hterm (j : Fin m) :
        wrTraceProb R₀ P q w j * RCLike.re (wrResidual R₀ P (w ++ [j])).operatorTrace =
          (s j / S) * A - s j ^ 2 / S := by
      rw [wrTraceProb_def, ite_eq_left hS,
        re_operatorTrace_wrResidual_append_singleton hR₀ hP hR₀_tc]
      change (s j / S) * (A - s j) = (s j / S) * A - s j ^ 2 / S
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div]
    change (S / S) * A - (∑ j : Fin m, s j ^ 2) / S ≤ (1 - α / (m : ℝ)) * A
    rw [div_self hS.ne', one_mul]
    have hdiv_le : α * A / (m : ℝ) ≤ S / (m : ℝ) :=
      div_le_div_of_nonneg_right hleak_w hm_pos.le
    calc A - (∑ j : Fin m, s j ^ 2) / S
        ≤ A - S / (m : ℝ) := sub_le_sub_left hS_div_m A
      _ ≤ A - α * A / (m : ℝ) := sub_le_sub_left hdiv_le A
      _ = (1 - α / (m : ℝ)) * A := by ring
  · have hS_le : S ≤ 0 := not_lt.mp hS
    have hA_eq : A = 0 := by
      have hαA_le : α * A ≤ 0 := hleak_w.trans hS_le
      have hαA_nn : 0 ≤ α * A := mul_nonneg hα_pos.le hA_nn
      exact (mul_eq_zero.mp (le_antisymm hαA_le hαA_nn)).resolve_left hα_pos.ne'
    have hchild_eq (j : Fin m) :
        RCLike.re (wrResidual R₀ P (w ++ [j])).operatorTrace = 0 := by
      have hnn : 0 ≤ RCLike.re (wrResidual R₀ P (w ++ [j])).operatorTrace :=
        (ContinuousLinearMap.nonneg_iff_isPositive.mp
          (wrResidual_nonneg hR₀ hP (w ++ [j]))).re_operatorTrace_nonneg
      have hle : RCLike.re (wrResidual R₀ P (w ++ [j])).operatorTrace ≤ A :=
        (ContinuousLinearMap.nonneg_iff_isPositive.mp
          (wrResidual_nonneg hR₀ hP (w ++ [j]))).re_operatorTrace_le_of_le
          (wrResidual_append_singleton_le hR₀ hP w j)
          (wrResidual_mem_traceClass hR₀ hP hR₀_tc w)
      linarith
    simp_rw [hchild_eq, hA_eq]
    simp

/-- **One-step conditional contraction** for the trace process under uniform leakage `HasLeakage`:
`ν^tr[T_{n+1} | ℱ_n] ≤ (1 - α / m) T_n` almost surely. -/
theorem condExp_wrTraceProcess_succ_le {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    {q : Fin m → ℝ} {α : ℝ} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hR₀_tc : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (hLeak : HasLeakage R₀ P α) (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1)
    (n : ℕ) :
    (wrTraceMeasure R₀ P q hP hq_nonneg hq_sum)[wrTraceProcess R₀ P (n + 1) |
        ProbabilityTheory.prefixFiltration (Fin m) n]
      ≤ᵐ[wrTraceMeasure R₀ P q hP hq_nonneg hq_sum]
        fun ω ↦ (1 - α / (m : ℝ)) * wrTraceProcess R₀ P n ω := by
  have hcond := ProbabilityTheory.condExp_comp_prefixList_succ (wrTraceProb R₀ P q)
    (wrTraceProb_nonneg R₀ hP hq_nonneg) (sum_wrTraceProb_eq_one R₀ P hq_sum) n
    (fun w ↦ RCLike.re (wrResidual R₀ P w).operatorTrace)
  have hcongr :
      (fun ω ↦ RCLike.re (wrResidual R₀ P (ProbabilityTheory.prefixList (n + 1) ω)).operatorTrace) =
        wrTraceProcess R₀ P (n + 1) := (wrTraceProcess_eq_comp_prefixList R₀ P (n + 1)).symm
  change (wrTraceMeasure R₀ P q hP hq_nonneg hq_sum)[
      fun ω ↦ RCLike.re (wrResidual R₀ P (ProbabilityTheory.prefixList (n + 1) ω)).operatorTrace |
      ProbabilityTheory.prefixFiltration (Fin m) n] =ᵐ[wrTraceMeasure R₀ P q hP hq_nonneg hq_sum] _
    at hcond
  rw [hcongr] at hcond
  filter_upwards [hcond] with ω hω
  rw [hω, wrTraceProcess_def, wrBranchResidual_def]
  exact sum_wrTraceProb_mul_re_operatorTrace_le hR₀ hP hR₀_tc hq_sum hLeak
    (ProbabilityTheory.prefixList n ω)

/-- The trace process `wrTraceProcess R₀ P` is a supermartingale with respect to the
canonical prefix filtration and the trace-biased WR path measure `wrTraceMeasure`. -/
theorem supermartingale_wrTraceProcess {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    {q : Fin m → ℝ} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hR₀_tc : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    Supermartingale (wrTraceProcess R₀ P) (ProbabilityTheory.prefixFiltration (Fin m))
      (wrTraceMeasure R₀ P q hP hq_nonneg hq_sum) := by
  let μ := wrTraceMeasure R₀ P q hP hq_nonneg hq_sum
  let ℱ := ProbabilityTheory.prefixFiltration (Fin m)
  refine supermartingale_nat (fun n ↦ stronglyMeasurable_wrTraceProcess R₀ P n)
    (fun n ↦ integrable_wrTraceProcess R₀ P q hP hq_nonneg hq_sum n) fun n ↦ ?_
  have hmono : μ[wrTraceProcess R₀ P (n + 1) | ℱ n] ≤ᵐ[μ] μ[wrTraceProcess R₀ P n | ℱ n] :=
    condExp_mono (integrable_wrTraceProcess R₀ P q hP hq_nonneg hq_sum (n + 1))
      (integrable_wrTraceProcess R₀ P q hP hq_nonneg hq_sum n)
      (Eventually.of_forall fun ω ↦ wrTraceProcess_antitone hR₀ hP hR₀_tc ω (Nat.le_succ n))
  have hself : μ[wrTraceProcess R₀ P n | ℱ n] = wrTraceProcess R₀ P n :=
    condExp_of_stronglyMeasurable (ℱ.le n) (stronglyMeasurable_wrTraceProcess R₀ P n)
      (integrable_wrTraceProcess R₀ P q hP hq_nonneg hq_sum n)
  exact hmono.trans_eq (EventuallyEq.of_eq hself)

/-- One-step expectation contraction `E[T_{n+1}] ≤ (1 - α / m) E[T_n]` under `HasLeakage`. -/
theorem integral_wrTraceProcess_succ_le {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    {q : Fin m → ℝ} {α : ℝ} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hR₀_tc : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (hLeak : HasLeakage R₀ P α) (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1)
    (n : ℕ) :
    ∫ ω, wrTraceProcess R₀ P (n + 1) ω ∂(wrTraceMeasure R₀ P q hP hq_nonneg hq_sum) ≤
      (1 - α / (m : ℝ)) *
        ∫ ω, wrTraceProcess R₀ P n ω ∂(wrTraceMeasure R₀ P q hP hq_nonneg hq_sum) := by
  let μ := wrTraceMeasure R₀ P q hP hq_nonneg hq_sum
  let ℱ := ProbabilityTheory.prefixFiltration (Fin m)
  have hle := condExp_wrTraceProcess_succ_le hR₀ hP hR₀_tc hLeak hq_nonneg hq_sum n
  have hint_rhs : Integrable (fun ω ↦ (1 - α / (m : ℝ)) * wrTraceProcess R₀ P n ω) μ :=
    (integrable_wrTraceProcess R₀ P q hP hq_nonneg hq_sum n).const_mul _
  have hint_mono := integral_mono_ae integrable_condExp hint_rhs hle
  rwa [integral_condExp (ℱ.le n), integral_const_mul] at hint_mono

/-- Geometric expectation decay `E[T_n] ≤ (1 - α / m)^n re tr(R₀)` under `HasLeakage`. -/
theorem integral_wrTraceProcess_le {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    {q : Fin m → ℝ} {α : ℝ} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hR₀_tc : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (hLeak : HasLeakage R₀ P α) (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1)
    (n : ℕ) :
    ∫ ω, wrTraceProcess R₀ P n ω ∂(wrTraceMeasure R₀ P q hP hq_nonneg hq_sum) ≤
      (1 - α / (m : ℝ)) ^ n * RCLike.re R₀.operatorTrace := by
  let μ := wrTraceMeasure R₀ P q hP hq_nonneg hq_sum
  by_cases hne : R₀ = 0
  · subst hne
    simp [wrTraceProcess_eq_zero_of_init_zero hP n]
  · have hm_pos : (0 : ℝ) < (m : ℝ) := pos_natCast_of_sum_eq_one hq_sum
    have hα_le : α ≤ (m : ℝ) := HasLeakage.le_natCast hR₀ hne hP hLeak
    have hc_nn : 0 ≤ 1 - α / (m : ℝ) := by
      rw [sub_nonneg, div_le_one hm_pos]
      exact hα_le
    induction n with
    | zero =>
      simp [wrTraceProcess_zero, integral_const, probReal_univ]
    | succ n ih =>
      calc ∫ ω, wrTraceProcess R₀ P (n + 1) ω ∂μ
          ≤ (1 - α / (m : ℝ)) * ∫ ω, wrTraceProcess R₀ P n ω ∂μ :=
            integral_wrTraceProcess_succ_le hR₀ hP hR₀_tc hLeak hq_nonneg hq_sum n
        _ ≤ (1 - α / (m : ℝ)) * ((1 - α / (m : ℝ)) ^ n * RCLike.re R₀.operatorTrace) :=
            mul_le_mul_of_nonneg_left ih hc_nn
        _ = (1 - α / (m : ℝ)) ^ (n + 1) * RCLike.re R₀.operatorTrace := by
            rw [pow_succ', mul_assoc]

private lemma stronglyMeasurable_re_operatorTrace_wrLimit {R₀ : H →L[ℂ] H}
    {P : Fin m → (H →L[ℂ] H)} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hR₀_tc : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :
    StronglyMeasurable[⨆ n, ProbabilityTheory.prefixFiltration (Fin m) n]
      (fun ω ↦ RCLike.re (wrLimit R₀ P ω).operatorTrace) :=
  stronglyMeasurable_of_tendsto atTop
    (fun n ↦ (stronglyMeasurable_wrTraceProcess R₀ P n).mono
      (le_iSup (ProbabilityTheory.prefixFiltration (Fin m)) n))
    (tendsto_pi_nhds.mpr (tendsto_wrTraceProcess hR₀ hP hR₀_tc))

private lemma uniformIntegrable_neg_wrTraceProcess {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    {q : Fin m → ℝ} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hR₀_tc : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    UniformIntegrable (-(wrTraceProcess R₀ P)) 1
      (wrTraceMeasure R₀ P q hP hq_nonneg hq_sum) := by
  let μ := wrTraceMeasure R₀ P q hP hq_nonneg hq_sum
  refine uniformIntegrable_of (p := 1) le_rfl ENNReal.one_ne_top (fun n ↦ ?_) fun ε hε ↦ ?_
  · exact ((stronglyMeasurable_wrTraceProcess R₀ P n).neg.mono
      ((ProbabilityTheory.prefixFiltration (Fin m)).le n)).aestronglyMeasurable
  · let C : ℝ≥0 := (RCLike.re R₀.operatorTrace).toNNReal + 1
    refine ⟨C, fun n ↦ ?_⟩
    have hempty : {ω : ℕ → Fin m | C ≤ ‖(-wrTraceProcess R₀ P) n ω‖₊} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
        Pi.neg_apply, nnNorm_neg]
      have hnn := wrTraceProcess_nonneg hR₀ hP n ω
      have hle := wrTraceProcess_le_init hR₀ hP hR₀_tc n ω
      rw [← NNReal.coe_lt_coe, coe_nnNorm, Real.norm_of_nonneg hnn]
      have htr_nn : 0 ≤ RCLike.re R₀.operatorTrace :=
        (ContinuousLinearMap.nonneg_iff_isPositive.mp hR₀).re_operatorTrace_nonneg
      have hC_val : (C : ℝ) = RCLike.re R₀.operatorTrace + 1 := by
        change ((Real.toNNReal (RCLike.re R₀.operatorTrace) + 1 : ℝ≥0) : ℝ) = _
        rw [NNReal.coe_add, Real.coe_toNNReal _ htr_nn, NNReal.coe_one]
      linarith
    rw [hempty, Set.indicator_empty]
    change eLpNorm (0 : (ℕ → Fin m) → ℝ) 1 μ ≤ ε
    rw [eLpNorm_zero]
    exact zero_le

/-- **Almost sure and `L¹(ν^tr)` convergence** of the trace process `T_n` to
`RCLike.re (wrLimit R₀ P ·).operatorTrace`. -/
theorem tendsto_wrTraceProcess_ae_and_L1 {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    {q : Fin m → ℝ} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hR₀_tc : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    (∀ᵐ ω ∂(wrTraceMeasure R₀ P q hP hq_nonneg hq_sum),
        Tendsto (fun n ↦ wrTraceProcess R₀ P n ω) atTop
          (𝓝 (RCLike.re (wrLimit R₀ P ω).operatorTrace))) ∧
      Tendsto (fun n ↦ eLpNorm
          (fun ω ↦ wrTraceProcess R₀ P n ω - RCLike.re (wrLimit R₀ P ω).operatorTrace) 1
          (wrTraceMeasure R₀ P q hP hq_nonneg hq_sum))
        atTop (𝓝 0) := by
  let μ := wrTraceMeasure R₀ P q hP hq_nonneg hq_sum
  let ℱ := ProbabilityTheory.prefixFiltration (Fin m)
  refine ⟨Eventually.of_forall (tendsto_wrTraceProcess hR₀ hP hR₀_tc), ?_⟩
  have hsub : Submartingale (-wrTraceProcess R₀ P) ℱ μ :=
    (supermartingale_wrTraceProcess hR₀ hP hR₀_tc hq_nonneg hq_sum).neg
  have hunif : UniformIntegrable (-wrTraceProcess R₀ P) 1 μ :=
    uniformIntegrable_neg_wrTraceProcess hR₀ hP hR₀_tc hq_nonneg hq_sum
  have hlim_conv := hsub.tendsto_eLpNorm_one_limitProcess hunif
  have hlim_eq : ℱ.limitProcess (-wrTraceProcess R₀ P) μ =ᵐ[μ]
      fun ω ↦ -RCLike.re (wrLimit R₀ P ω).operatorTrace :=
    ℱ.limitProcess_ae_eq
      (stronglyMeasurable_re_operatorTrace_wrLimit hR₀ hP hR₀_tc).neg
      (Eventually.of_forall fun ω ↦ (tendsto_wrTraceProcess hR₀ hP hR₀_tc ω).neg)
  refine hlim_conv.congr fun n ↦ ?_
  rw [← eLpNorm_neg]
  refine eLpNorm_congr_ae ?_
  filter_upwards [hlim_eq] with ω hω
  simp only [Pi.neg_apply, Pi.sub_apply, hω]
  ring

private lemma integrable_re_operatorTrace_wrLimit {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    {q : Fin m → ℝ} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hR₀_tc : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    Integrable (fun ω ↦ RCLike.re (wrLimit R₀ P ω).operatorTrace)
      (wrTraceMeasure R₀ P q hP hq_nonneg hq_sum) := by
  have hsm : StronglyMeasurable (fun ω ↦ RCLike.re (wrLimit R₀ P ω).operatorTrace) :=
    (stronglyMeasurable_re_operatorTrace_wrLimit hR₀ hP hR₀_tc).mono
      (iSup_le (ProbabilityTheory.prefixFiltration (Fin m)).le)
  refine Integrable.of_bound hsm.aestronglyMeasurable (RCLike.re R₀.operatorTrace)
    (Eventually.of_forall fun ω ↦ ?_)
  have hnn : 0 ≤ RCLike.re (wrLimit R₀ P ω).operatorTrace :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (wrLimit_nonneg hR₀ hP ω)).re_operatorTrace_nonneg
  have hle : RCLike.re (wrLimit R₀ P ω).operatorTrace ≤ RCLike.re R₀.operatorTrace :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (wrLimit_nonneg hR₀ hP ω)).re_operatorTrace_le_of_le
      (wrLimit_le_init hR₀ hP ω) hR₀_tc
  rw [Real.norm_of_nonneg hnn]
  exact hle

/-- **Almost-sure operator extinction** under the trace-biased WR path measure `ν^tr`: assuming
uniform leakage `HasLeakage R₀ P α`, `R_∞(ω) = 0` and `re tr(R_∞(ω)) = 0` for `ν^tr`-almost every
branch `ω`. -/
theorem ae_wrLimit_eq_zero_wrTraceMeasure {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    {q : Fin m → ℝ} {α : ℝ} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hR₀_tc : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (hLeak : HasLeakage R₀ P α) (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    ∀ᵐ ω ∂(wrTraceMeasure R₀ P q hP hq_nonneg hq_sum),
      RCLike.re (wrLimit R₀ P ω).operatorTrace = 0 ∧ wrLimit R₀ P ω = 0 := by
  let μ := wrTraceMeasure R₀ P q hP hq_nonneg hq_sum
  have hlim_tc (ω : ℕ → Fin m) :
      wrLimit R₀ P ω ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    ContinuousLinearMap.mem_traceClass_of_nonneg_of_le (wrLimit_nonneg hR₀ hP ω)
      (wrLimit_le_init hR₀ hP ω) hR₀_tc
  have hae_tr : ∀ᵐ ω ∂μ, RCLike.re (wrLimit R₀ P ω).operatorTrace = 0 := by
    by_cases hne : R₀ = 0
    · subst hne
      refine Eventually.of_forall fun ω ↦ ?_
      have hnn := (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (wrLimit_nonneg hR₀ hP ω)).re_operatorTrace_nonneg
      have hle := (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (wrLimit_nonneg hR₀ hP ω)).re_operatorTrace_le_of_le
        (wrLimit_le_init hR₀ hP ω) hR₀_tc
      simp only [ContinuousLinearMap.operatorTrace_zero, map_zero] at hle
      linarith
    · have hm_pos : (0 : ℝ) < (m : ℝ) := pos_natCast_of_sum_eq_one hq_sum
      have hα_pos : 0 < α := ((hasLeakage_iff R₀ P α).mp hLeak).1
      have hα_le : α ≤ (m : ℝ) := HasLeakage.le_natCast hR₀ hne hP hLeak
      have hc_nn : 0 ≤ 1 - α / (m : ℝ) := by
        rw [sub_nonneg, div_le_one hm_pos]
        exact hα_le
      have hc_lt : 1 - α / (m : ℝ) < 1 := sub_lt_self 1 (div_pos hα_pos hm_pos)
      have hint_lim : Integrable (fun ω ↦ RCLike.re (wrLimit R₀ P ω).operatorTrace) μ :=
        integrable_re_operatorTrace_wrLimit hR₀ hP hR₀_tc hq_nonneg hq_sum
      have hL1 := (tendsto_wrTraceProcess_ae_and_L1 hR₀ hP hR₀_tc hq_nonneg hq_sum).2
      have hnorm_tend : Tendsto (fun n ↦
          ∫ ω, ‖wrTraceProcess R₀ P n ω - RCLike.re (wrLimit R₀ P ω).operatorTrace‖ ∂μ)
          atTop (𝓝 0) := by
        have htoReal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL1
        simp only [ENNReal.toReal_zero] at htoReal
        refine htoReal.congr fun n ↦ ?_
        have hdiff_int :
            Integrable (wrTraceProcess R₀ P n - fun ω ↦ RCLike.re (wrLimit R₀ P ω).operatorTrace)
              μ :=
          (integrable_wrTraceProcess R₀ P q hP hq_nonneg hq_sum n).sub hint_lim
        change (eLpNorm (wrTraceProcess R₀ P n -
            fun ω ↦ RCLike.re (wrLimit R₀ P ω).operatorTrace) 1 μ).toReal =
          ∫ ω, ‖(wrTraceProcess R₀ P n -
            fun ω ↦ RCLike.re (wrLimit R₀ P ω).operatorTrace) ω‖ ∂μ
        rw [eLpNorm_one_eq_lintegral_eNorm hdiff_int.aestronglyMeasurable,
          ← integral_norm_eq_lintegral_eNorm hdiff_int.aestronglyMeasurable]
      have hint_tend : Tendsto (fun n ↦ ∫ ω, wrTraceProcess R₀ P n ω ∂μ) atTop
          (𝓝 (∫ ω, RCLike.re (wrLimit R₀ P ω).operatorTrace ∂μ)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm_tend
          (fun _ ↦ norm_nonneg _) fun n ↦ ?_
        rw [← integral_sub (integrable_wrTraceProcess R₀ P q hP hq_nonneg hq_sum n) hint_lim]
        exact norm_integral_le_integral_norm _
      have hgeom : Tendsto (fun n ↦ (1 - α / (m : ℝ)) ^ n * RCLike.re R₀.operatorTrace) atTop
          (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc_nn hc_lt).mul_const
          (RCLike.re R₀.operatorTrace)
      have hint_zero : ∫ ω, RCLike.re (wrLimit R₀ P ω).operatorTrace ∂μ = 0 := by
        have hint_nn (n : ℕ) : 0 ≤ ∫ ω, wrTraceProcess R₀ P n ω ∂μ :=
          integral_nonneg (wrTraceProcess_nonneg hR₀ hP n)
        have hsqueeze : Tendsto (fun n ↦ ∫ ω, wrTraceProcess R₀ P n ω ∂μ) atTop (𝓝 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom hint_nn
            (integral_wrTraceProcess_le hR₀ hP hR₀_tc hLeak hq_nonneg hq_sum)
        exact tendsto_nhds_unique hint_tend hsqueeze
      exact (integral_eq_zero_iff_of_nonneg (fun ω ↦
        (ContinuousLinearMap.nonneg_iff_isPositive.mp
          (wrLimit_nonneg hR₀ hP ω)).re_operatorTrace_nonneg) hint_lim).mp hint_zero
  filter_upwards [hae_tr] with ω hω
  exact ⟨hω, ((ContinuousLinearMap.nonneg_iff_isPositive.mp
    (wrLimit_nonneg hR₀ hP ω)).re_operatorTrace_eq_zero_iff (hlim_tc ω)).mp hω⟩

/-- **Trace supermartingale and extinction theorem (explicit contraction rate)**: when `R₀ ≠ 0`,
under uniform leakage `HasLeakage R₀ P α`, the trace process `T_n` is a bounded nonnegative
supermartingale under `ν^tr` with explicit contraction factor `c := 1 - α / m ∈ [0, 1)`, decaying
in expectation at rate `c^n` and converging `ν^tr`-almost surely to `0` (`R_∞(ω) = 0`). -/
theorem thm_7_1_trace_extinction_explicit {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    {q : Fin m → ℝ} {α : ℝ} (hR₀ : 0 ≤ R₀) (hne : R₀ ≠ 0) (hP : ∀ j, IsStarProjection (P j))
    (hR₀_tc : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (hLeak : HasLeakage R₀ P α) (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    0 ≤ 1 - α / (m : ℝ) ∧ 1 - α / (m : ℝ) < 1 ∧
      Supermartingale (wrTraceProcess R₀ P) (ProbabilityTheory.prefixFiltration (Fin m))
        (wrTraceMeasure R₀ P q hP hq_nonneg hq_sum) ∧
      (∀ n : ℕ,
        ∫ ω, wrTraceProcess R₀ P (n + 1) ω ∂(wrTraceMeasure R₀ P q hP hq_nonneg hq_sum) ≤
          (1 - α / (m : ℝ)) *
            ∫ ω, wrTraceProcess R₀ P n ω ∂(wrTraceMeasure R₀ P q hP hq_nonneg hq_sum)) ∧
      (∀ n : ℕ,
        ∫ ω, wrTraceProcess R₀ P n ω ∂(wrTraceMeasure R₀ P q hP hq_nonneg hq_sum) ≤
          (1 - α / (m : ℝ)) ^ n * RCLike.re R₀.operatorTrace) ∧
      (∀ᵐ ω ∂(wrTraceMeasure R₀ P q hP hq_nonneg hq_sum),
        Tendsto (fun n ↦ wrTraceProcess R₀ P n ω) atTop
            (𝓝 (RCLike.re (wrLimit R₀ P ω).operatorTrace)) ∧
          RCLike.re (wrLimit R₀ P ω).operatorTrace = 0 ∧
          wrLimit R₀ P ω = 0) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := pos_natCast_of_sum_eq_one hq_sum
  have hα_pos : 0 < α := ((hasLeakage_iff R₀ P α).mp hLeak).1
  have hα_le : α ≤ (m : ℝ) := HasLeakage.le_natCast hR₀ hne hP hLeak
  have hc_nn : 0 ≤ 1 - α / (m : ℝ) := by
    rw [sub_nonneg, div_le_one hm_pos]
    exact hα_le
  have hc_lt : 1 - α / (m : ℝ) < 1 := sub_lt_self 1 (div_pos hα_pos hm_pos)
  refine ⟨hc_nn, hc_lt,
    supermartingale_wrTraceProcess hR₀ hP hR₀_tc hq_nonneg hq_sum,
    integral_wrTraceProcess_succ_le hR₀ hP hR₀_tc hLeak hq_nonneg hq_sum,
    integral_wrTraceProcess_le hR₀ hP hR₀_tc hLeak hq_nonneg hq_sum, ?_⟩
  filter_upwards [(tendsto_wrTraceProcess_ae_and_L1 hR₀ hP hR₀_tc hq_nonneg hq_sum).1,
    ae_wrLimit_eq_zero_wrTraceMeasure hR₀ hP hR₀_tc hLeak hq_nonneg hq_sum] with ω ht ⟨htr, hop⟩
  exact ⟨ht, htr, hop⟩

/-- **Trace supermartingale and extinction theorem**: assuming `0 ≤ R₀` is trace class and the
projections satisfy a uniform leakage condition `∃ α, HasLeakage R₀ P α`, there exists `0 ≤ c < 1`
such that `T_n` is a bounded nonnegative supermartingale under `ν^tr` satisfying geometric
expectation decay `E[T_n] ≤ c^n re tr(R₀)` and almost-sure operator extinction `R_∞(ω) = 0`. -/
theorem thm_7_1_trace_extinction {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    {q : Fin m → ℝ} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hR₀_tc : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (hLeak : ∃ α, HasLeakage R₀ P α) (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
      Supermartingale (wrTraceProcess R₀ P) (ProbabilityTheory.prefixFiltration (Fin m))
        (wrTraceMeasure R₀ P q hP hq_nonneg hq_sum) ∧
      (∀ n : ℕ,
        ∫ ω, wrTraceProcess R₀ P (n + 1) ω ∂(wrTraceMeasure R₀ P q hP hq_nonneg hq_sum) ≤
          c * ∫ ω, wrTraceProcess R₀ P n ω ∂(wrTraceMeasure R₀ P q hP hq_nonneg hq_sum)) ∧
      (∀ n : ℕ,
        ∫ ω, wrTraceProcess R₀ P n ω ∂(wrTraceMeasure R₀ P q hP hq_nonneg hq_sum) ≤
          c ^ n * RCLike.re R₀.operatorTrace) ∧
      (∀ᵐ ω ∂(wrTraceMeasure R₀ P q hP hq_nonneg hq_sum),
        Tendsto (fun n ↦ wrTraceProcess R₀ P n ω) atTop
            (𝓝 (RCLike.re (wrLimit R₀ P ω).operatorTrace)) ∧
          RCLike.re (wrLimit R₀ P ω).operatorTrace = 0 ∧
          wrLimit R₀ P ω = 0) := by
  obtain ⟨α, hα⟩ := hLeak
  by_cases hne : R₀ = 0
  · subst hne
    refine ⟨0, le_rfl, one_pos,
      supermartingale_wrTraceProcess hR₀ hP hR₀_tc hq_nonneg hq_sum, ?_, ?_, ?_⟩
    · intro n
      simp [wrTraceProcess_eq_zero_of_init_zero hP]
    · intro n
      simp [wrTraceProcess_eq_zero_of_init_zero hP]
    · filter_upwards [(tendsto_wrTraceProcess_ae_and_L1 hR₀ hP hR₀_tc hq_nonneg hq_sum).1,
        ae_wrLimit_eq_zero_wrTraceMeasure hR₀ hP hR₀_tc hα hq_nonneg hq_sum] with ω ht ⟨htr, hop⟩
      exact ⟨ht, htr, hop⟩
  · exact ⟨1 - α / (m : ℝ),
      thm_7_1_trace_extinction_explicit hR₀ hne hP hR₀_tc hα hq_nonneg hq_sum⟩

end TraceExtinction

/-- **Infinite-dimensional non-vacuity witness on `ℓ²(ℕ, ℂ)`**: the geometric diagonal
trace-class operator `D` (`ev n = 2⁻ⁿ`) with complementary orthogonal projections onto `ℂ u₀` and
`(ℂ u₀)ᗮ` satisfies `0 ≤ D`, `D ≠ 0`, `D ∈ traceClass`, `HasLeakage D P 1`,
`wrTraceTotal D P [] = 2`, geometric expectation decay with explicit rate `c = 1 / 2`, and
almost-sure operator extinction `wrLimit D P ω = 0` under `wrTraceMeasure`. -/
theorem exists_wrTraceMeasure_extinction_witness :
    ∃ (D : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ))
      (P : Fin 2 → (ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ))) (q : Fin 2 → ℝ)
      (hP : ∀ j, IsStarProjection (P j)) (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1),
      0 ≤ D ∧
        D ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
          ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)).finiteSubmodule ∧
        D ≠ 0 ∧ P 0 ≠ 0 ∧ P 1 ≠ 0 ∧ HasLeakage D P 1 ∧ wrTraceTotal D P [] = 2 ∧
        (∀ n : ℕ,
          ∫ ω, wrTraceProcess D P n ω ∂(wrTraceMeasure D P q hP hq_nonneg hq_sum) ≤
            (1 / 2 : ℝ) ^ n * RCLike.re D.operatorTrace) ∧
        (∀ᵐ ω ∂(wrTraceMeasure D P q hP hq_nonneg hq_sum), wrLimit D P ω = 0) := by
  obtain ⟨D, _, u, hD_pos, hD_tc, hD_tr, _, _, _, _, _, _, hu_ortho, _, _⟩ :=
    ContinuousLinearMap.exists_pos_traceClass_diagonal_witness
  let U : Submodule ℂ ℓ^2(ℕ, ℂ) := Submodule.span ℂ {u 0}
  let P : Fin 2 → (ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)) :=
    Fin.cons U.starProjection (Fin.cons Uᗮ.starProjection finZeroElim)
  have hP : ∀ j, IsStarProjection (P j) := fun j ↦ by
    fin_cases j <;> simp [P]
  have hsum_proj : P 0 + P 1 = 1 := by
    ext x
    simp [P]
  have hD_ne : D ≠ 0 := by
    intro h0
    have htr := congrArg ContinuousLinearMap.operatorTrace h0
    rw [hD_tr, ContinuousLinearMap.operatorTrace_zero] at htr
    norm_num at htr
  have hP0_ne : P 0 ≠ 0 := by
    intro h0
    have hu0_mem : u 0 ∈ U := Submodule.subset_span (Set.mem_singleton _)
    have hp0 : U.starProjection (u 0) = u 0 := U.starProjection_eq_self_iff.mpr hu0_mem
    have hnorm := hu_ortho.1 0
    have hval := congr($h0 (u 0))
    simp only [P, Fin.cons_zero, hp0, zero_apply] at hval
    rw [hval, norm_zero] at hnorm
    norm_num at hnorm
  have hP1_ne : P 1 ≠ 0 := by
    intro h1
    have hu1_mem : u 1 ∈ Uᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact hu_ortho.2 (by decide)
    have hp1 : Uᗮ.starProjection (u 1) = u 1 := Uᗮ.starProjection_eq_self_iff.mpr hu1_mem
    have hnorm := hu_ortho.1 1
    have hval := congr($h1 (u 1))
    simp only [P, Fin.cons_one, Fin.cons_zero, hp1, zero_apply] at hval
    rw [hval, norm_zero] at hnorm
    norm_num at hnorm
  have hleak : HasLeakage D P 1 := by
    rw [hasLeakage_iff]
    refine ⟨one_pos, fun v _ ↦ ?_⟩
    rw [Fin.sum_univ_two, one_mul, ← map_add, ← inner_add_right, ← add_apply,
      hsum_proj, one_apply_eq_self, inner_self_eq_norm_sq]
  let q : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hq_nonneg : ∀ j, 0 ≤ q j := fun _ ↦ by norm_num [q]
  have hq_sum : ∑ j, q j = 1 := by norm_num [q, Fin.sum_univ_two]
  have htot : wrTraceTotal D P [] = 2 := by
    rw [wrTraceTotal_eq_re_operatorTrace_sum hD_pos hP hD_tc [], wrResidual_nil,
      Fin.sum_univ_two, hsum_proj,
      show (1 : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)) ∘L D.posSqrt = D.posSqrt from one_mul _,
      ContinuousLinearMap.posSqrt_comp_posSqrt hD_pos, hD_tr]
    simp
  have hthm := thm_7_1_trace_extinction_explicit hD_pos hD_ne hP hD_tc hleak hq_nonneg hq_sum
  have hhalf : (1 : ℝ) - 1 / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
  refine ⟨D, P, q, hP, hq_nonneg, hq_sum, hD_pos, hD_tc, hD_ne, hP0_ne, hP1_ne, hleak, htot,
    ?_, ?_⟩
  · simpa only [hhalf] using hthm.2.2.2.2.1
  · filter_upwards [hthm.2.2.2.2.2] with ω ⟨_, _, hlim⟩
    exact hlim

end Papers.arxiv_2601_00349
