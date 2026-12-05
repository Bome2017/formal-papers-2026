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
public import Papers.arxiv_2607_20739.OracleFubini

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pipelined Gradient Coding with Fractional Repetition: Genuine `iIndepFun` Trajectories

Constructs the genuine stochastic-oracle PGC-FR iterate trajectory `pgcFrTraj` driven by a
jointly independent (`ProbabilityTheory.iIndepFun`) family of partition oracle noises `Z s i`
without `[SecondCountableTopology E]` on the parameter space `E`, and proves Lemma 2 and Theorem
1 unconditionally for `c = 1` and
`c = 2` (using leave-one-out convex monotonicity + Lipschitz bounds for reused stale gradients).

## Main declarations

* `Papers.arxiv_2607_20739.pgcFrTraj`: recursive stochastic PGC-FR trajectory
  `β^{(t+1)} = β^{(t)} - η • (1 / n) • ∑_{i < n} G_i(β^{(s(t,i))}, Z_{s(t,i), i})`.
* `Papers.arxiv_2607_20739.pgcFrTraj_succ_eq_decode`: links `pgcFrTraj` directly to Section IV-A
  group decoding `pgcFrWorkerGrad` (`pgcFrDecode_eq_pgcFrEstimator`) when `n = m * c`.
* `Papers.arxiv_2607_20739.pgcFrTraj_stronglyMeasurable_factor`,
  `Papers.arxiv_2607_20739.pgcFrTraj_memLp`,
  `Papers.arxiv_2607_20739.pgcFrEval_memLp_and_var`: `TauCeti.Probability.blockSigma`
  measurability, `MemLp _ 2 P` closure, and Fubini conditional noise variance bounds for all
  `0 < c` and `t : ℕ`.
* `Papers.arxiv_2607_20739.pgcFr_cross_delta_eq_zero`: zero pairwise cross-expectation between
  distinct partition gradient noises `δ_i^{(s(t,i))}` and `δ_j^{(s(t,j))}` for all `0 < c`.
* `Papers.arxiv_2607_20739.lemma_fr2_iIndepFun_c1`,
  `Papers.arxiv_2607_20739.lemma_fr2_iIndepFun_c2`: unconditional Lemma 2
  on genuine `iIndepFun` PGC-FR trajectories for `c = 1` and `c = 2`.
* `Papers.arxiv_2607_20739.theorem_fr_iIndepFun_c1_general_lr`,
  `Papers.arxiv_2607_20739.theorem_fr_iIndepFun_c1`,
  `Papers.arxiv_2607_20739.theorem_fr_iIndepFun_c2_general_lr`,
  `theorem_fr_iIndepFun_c2`: unconditional Theorem 1 geometric convergence bounds on genuine
  `iIndepFun` PGC-FR trajectories.

## Source correspondence

From `preprint.tex` (`arXiv:2607.20739v1`):

* Section IV-A & Section IV-B:
  unconditional `iIndepFun` instantiation of the PGC-FR trajectory (`pgcFrTraj`) under Section
  IV-B's unbiasedness, variance (`0 ≤ ξ`), and staleness (`γ < 1`) assumptions, handling
  negative gradient-noise correlation under `c = 2` staleness reuse via Appendix C / leave-one-out
  convexity (`κ = 1`).
-/

public section

namespace Papers.arxiv_2607_20739

open Finset MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

/-! ### Recursive `iIndepFun` PGC-FR Trajectory -/

section PGCFRTrajectory

variable {Ω Ωs E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Recursive PGC-FR iterate trajectory `β^{(t)}` driven by partition stochastic gradient oracles
`G i` and noise array `Z s i`:
`β^{(t+1)} = β^{(t)} - η • (n⁻¹ • ∑_{i ∈ range n} G i (β^{(pgcFrEvalStep c t i)})` at noise
sample `Z (pgcFrEvalStep c t i) i`. -/
noncomputable def pgcFrTraj (n c : ℕ) (η : ℝ) (β₀ : E) (G : ℕ → E → Ωs → E)
    (Z : ℕ → ℕ → Ω → Ωs) : ℕ → Ω → E
  | 0, _ => β₀
  | t + 1, ω =>
      pgcFrTraj n c η β₀ G Z t ω -
        η • ((n : ℝ)⁻¹ • ∑ i ∈ range n,
          let s := pgcFrEvalStep c t i
          G i (pgcFrTraj n c η β₀ G Z s ω) (Z s i ω))
termination_by t => t
decreasing_by
  all_goals first | decreasing_trivial | exact Nat.lt_succ_of_le (pgcFrEvalStep_le c t i)

@[simp, grind =]
theorem pgcFrTraj_zero (n c : ℕ) (η : ℝ) (β₀ : E) (G : ℕ → E → Ωs → E)
    (Z : ℕ → ℕ → Ω → Ωs) (ω : Ω) :
    pgcFrTraj n c η β₀ G Z 0 ω = β₀ := by
  rw [pgcFrTraj]

theorem pgcFrTraj_succ (n c : ℕ) (η : ℝ) (β₀ : E) (G : ℕ → E → Ωs → E)
    (Z : ℕ → ℕ → Ω → Ωs) (t : ℕ) (ω : Ω) :
    pgcFrTraj n c η β₀ G Z (t + 1) ω =
      pgcFrTraj n c η β₀ G Z t ω -
        η • ((n : ℝ)⁻¹ • ∑ i ∈ range n,
          G i (pgcFrTraj n c η β₀ G Z (pgcFrEvalStep c t i) ω)
            (Z (pgcFrEvalStep c t i) i ω)) := by
  rw [pgcFrTraj]

/-- Every step of `pgcFrTraj` with `n = m * c` (`0 < c`) coincides with Section IV-A decoding
over any non-straggling worker representatives `w j` with `frGroup c (w j) = j`. -/
theorem pgcFrTraj_succ_eq_decode {m c : ℕ} (hc : 0 < c) (η : ℝ) (β₀ : E)
    (G : ℕ → E → Ωs → E) (Z : ℕ → ℕ → Ω → Ωs) (t : ℕ) (ω : Ω)
    (w : ℕ → ℕ) (hw : ∀ j < m, frGroup c (w j) = j) :
    pgcFrTraj (m * c) c η β₀ G Z (t + 1) ω =
      pgcFrTraj (m * c) c η β₀ G Z t ω -
        η • (((m * c : ℕ) : ℝ)⁻¹ • ∑ j ∈ range m,
          pgcFrWorkerGrad c t
            (fun step i ↦ G i (pgcFrTraj (m * c) c η β₀ G Z step ω) (Z step i ω)) (w j)) := by
  rw [pgcFrTraj_succ, pgcFrDecode_eq_pgcFrEstimator hc _ w hw, pgcFrEstimator_def]

end PGCFRTrajectory

/-! ### Block-Sigma Measurability, `MemLp`, and Unbiasedness/Cross Terms -/

section PGCFRStochastic

variable {Ω Ωs E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace Ωs] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]

private abbrev frPrefix (t : ℕ) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ | p.1 < t}

private lemma frPrefix_mono {s t : ℕ} (hst : s ≤ t) : frPrefix s ⊆ frPrefix t :=
  fun _ hp ↦ lt_of_lt_of_le hp hst

private lemma pair_not_mem_frPrefix (t i : ℕ) : (t, i) ∉ frPrefix t :=
  Nat.lt_irrefl t

omit [IsProbabilityMeasure P] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] in
private lemma memLp_sum_finset {ι : Type*} (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have ha_L2 : MemLp (f a) 2 P := hf a (mem_insert_self a s)
    have hs_L2 : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P :=
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)
    have hrew :
        (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω :=
      funext fun _ ↦ sum_insert ha
    rw [hrew]
    exact ha_L2.add hs_L2

omit [MeasurableSpace Ω] [CompleteSpace E] in
/-- `pgcFrTraj ... t` is strongly measurable with respect to the past-noise sigma-algebra
`TauCeti.Probability.blockSigma (fun p : ℕ × ℕ ↦ Z p.1 p.2) {p | p.1 < t}`. -/
theorem pgcFrTraj_stronglyMeasurable_factor {n c : ℕ} (η : ℝ) (β₀ : E)
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (Z : ℕ → ℕ → Ω → Ωs) (t : ℕ) :
    StronglyMeasurable[TauCeti.Probability.blockSigma (fun p : ℕ × ℕ ↦ Z p.1 p.2)
      {p : ℕ × ℕ | p.1 < t}] (pgcFrTraj n c η β₀ G Z t) := by
  let Zp : ℕ × ℕ → Ω → Ωs := fun p ↦ Z p.1 p.2
  change StronglyMeasurable[TauCeti.Probability.blockSigma Zp (frPrefix t)]
    (pgcFrTraj n c η β₀ G Z t)
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero =>
      have hzero : pgcFrTraj n c η β₀ G Z 0 = fun _ ↦ β₀ :=
        funext (pgcFrTraj_zero n c η β₀ G Z)
      rw [hzero]
      exact stronglyMeasurable_const
    | succ u =>
      have hu_sm :
          StronglyMeasurable[TauCeti.Probability.blockSigma Zp (frPrefix (u + 1))]
            (pgcFrTraj n c η β₀ G Z u) :=
        (ih u (Nat.lt_succ_self u)).mono
          (TauCeti.Probability.blockSigma_mono (frPrefix_mono (Nat.le_succ u)))
      have hterm_sm :
          ∀ i ∈ range n,
            StronglyMeasurable[TauCeti.Probability.blockSigma Zp (frPrefix (u + 1))]
              (fun ω ↦ G i (pgcFrTraj n c η β₀ G Z (pgcFrEvalStep c u i) ω)
                (Z (pgcFrEvalStep c u i) i ω)) := by
        intro i _
        set s := pgcFrEvalStep c u i
        have hs_le : s ≤ u := pgcFrEvalStep_le c u i
        have hs_lt : s < u + 1 := Nat.lt_succ_of_le hs_le
        have hβs_sm :
            StronglyMeasurable[TauCeti.Probability.blockSigma Zp (frPrefix (u + 1))]
              (pgcFrTraj n c η β₀ G Z s) :=
          (ih s hs_lt).mono (TauCeti.Probability.blockSigma_mono (frPrefix_mono hs_lt.le))
        have hZ_meas :
            Measurable[TauCeti.Probability.blockSigma Zp (frPrefix (u + 1))]
              (Z s i) :=
          TauCeti.Probability.measurable_blockSigma_of_mem (Z := Zp) (i := (s, i)) hs_lt
        exact (hG_sm i).comp_measurable (hβs_sm.measurable.prodMk hZ_meas)
      have hsum_sm :
          StronglyMeasurable[TauCeti.Probability.blockSigma Zp (frPrefix (u + 1))]
            (fun ω ↦ ∑ i ∈ range n, G i (pgcFrTraj n c η β₀ G Z (pgcFrEvalStep c u i) ω)
              (Z (pgcFrEvalStep c u i) i ω)) :=
        Finset.stronglyMeasurable_fun_sum
          (m := TauCeti.Probability.blockSigma Zp (frPrefix (u + 1)))
          (f := fun i ω ↦ G i (pgcFrTraj n c η β₀ G Z (pgcFrEvalStep c u i) ω)
            (Z (pgcFrEvalStep c u i) i ω))
          (range n) hterm_sm
      have hstep_sm :
          StronglyMeasurable[TauCeti.Probability.blockSigma Zp (frPrefix (u + 1))]
            (fun ω ↦ pgcFrTraj n c η β₀ G Z u ω -
              η • ((n : ℝ)⁻¹ • ∑ i ∈ range n,
                G i (pgcFrTraj n c η β₀ G Z (pgcFrEvalStep c u i) ω)
                  (Z (pgcFrEvalStep c u i) i ω))) :=
        hu_sm.sub ((hsum_sm.const_smul _).const_smul _)
      have hrew :
          pgcFrTraj n c η β₀ G Z (u + 1) =
            fun ω ↦ pgcFrTraj n c η β₀ G Z u ω -
              η • ((n : ℝ)⁻¹ • ∑ i ∈ range n,
                G i (pgcFrTraj n c η β₀ G Z (pgcFrEvalStep c u i) ω)
                  (Z (pgcFrEvalStep c u i) i ω)) :=
        funext (pgcFrTraj_succ n c η β₀ G Z u)
      simpa only [hrew] using hstep_sm

omit [CompleteSpace E] in
private lemma pgcFr_eval_memLp_aux {n c : ℕ} {L ξ : ℝ} {F : E → ℝ} {gradF : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {μ : ℕ → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
    (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
    {Z : ℕ → ℕ → Ω → Ωs}
    (hZ_meas : ∀ step i, Measurable (Z step i))
    (hZ_map : ∀ step i, P.map (Z step i) = μ i)
    (hZ_indep : iIndepFun (fun p : ℕ × ℕ ↦ Z p.1 p.2) P)
    {η : ℝ} {β₀ : E} (t : ℕ) :
    MemLp (pgcFrTraj n c η β₀ G Z t) 2 P := by
  let Zp : ℕ × ℕ → Ω → Ωs := fun p ↦ Z p.1 p.2
  have hZp_meas : ∀ p : ℕ × ℕ, Measurable (Zp p) := fun p ↦ hZ_meas p.1 p.2
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero =>
      have hzero : pgcFrTraj n c η β₀ G Z 0 = fun _ ↦ β₀ :=
        funext (pgcFrTraj_zero n c η β₀ G Z)
      rw [hzero]
      exact memLp_const β₀
    | succ u =>
      have hu_L2 : MemLp (pgcFrTraj n c η β₀ G Z u) 2 P := ih u (Nat.lt_succ_self u)
      have hterm_L2 :
          ∀ i ∈ range n,
            MemLp (fun ω ↦ G i (pgcFrTraj n c η β₀ G Z (pgcFrEvalStep c u i) ω)
              (Z (pgcFrEvalStep c u i) i ω)) 2 P := by
        intro i _
        set s := pgcFrEvalStep c u i
        have hs_lt : s < u + 1 := Nat.lt_succ_of_le (pgcFrEvalStep_le c u i)
        have hβs_L2 : MemLp (pgcFrTraj n c η β₀ G Z s) 2 P := ih s hs_lt
        have hβs_sm : StronglyMeasurable (pgcFrTraj n c η β₀ G Z s) :=
          (pgcFrTraj_stronglyMeasurable_factor η β₀ hG_sm Z s).mono
            (TauCeti.Probability.blockSigma_le _ fun p _ ↦ hZp_meas p)
        have hgrad_L2 : MemLp (fun ω ↦ gradF (pgcFrTraj n c η β₀ G Z s ω)) 2 P :=
          memLp_grad_of_hasLipschitzGrad hsmooth hβs_L2
        have hind : IndepFun (pgcFrTraj n c η β₀ G Z s) (Z s i) P :=
          indepFun_blockSigma_singleton hZ_indep hZp_meas (pair_not_mem_frPrefix s i)
            (pgcFrTraj_stronglyMeasurable_factor η β₀ hG_sm Z s).measurable
        exact (memLp_and_var_oracle_noise (hG_sm i) hsmooth.continuous_grad (hG_memLp i)
          (hG_var i) hβs_sm hgrad_L2 (hZ_meas s i) (hZ_map s i) hind).1
      have hsum_L2 :
          MemLp (fun ω ↦ ∑ i ∈ range n,
            G i (pgcFrTraj n c η β₀ G Z (pgcFrEvalStep c u i) ω)
              (Z (pgcFrEvalStep c u i) i ω)) 2 P :=
        memLp_sum_finset (range n) hterm_L2
      have hrew :
          pgcFrTraj n c η β₀ G Z (u + 1) =
            fun ω ↦ pgcFrTraj n c η β₀ G Z u ω -
              η • ((n : ℝ)⁻¹ • ∑ i ∈ range n,
                G i (pgcFrTraj n c η β₀ G Z (pgcFrEvalStep c u i) ω)
                  (Z (pgcFrEvalStep c u i) i ω)) :=
        funext (pgcFrTraj_succ n c η β₀ G Z u)
      rw [hrew]
      exact hu_L2.sub ((hsum_L2.const_smul _).const_smul _)

omit [CompleteSpace E] in
/-- Square integrability (`MemLp _ 2 P`) of every PGC-FR iterate `pgcFrTraj ... t`. -/
theorem pgcFrTraj_memLp {n c : ℕ} {L ξ : ℝ} {F : E → ℝ} {gradF : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {μ : ℕ → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
    (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
    {Z : ℕ → ℕ → Ω → Ωs}
    (hZ_meas : ∀ step i, Measurable (Z step i))
    (hZ_map : ∀ step i, P.map (Z step i) = μ i)
    (hZ_indep : iIndepFun (fun p : ℕ × ℕ ↦ Z p.1 p.2) P)
    (η : ℝ) (β₀ : E) (t : ℕ) :
    MemLp (pgcFrTraj n c η β₀ G Z t) 2 P :=
  pgcFr_eval_memLp_aux hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hZ_indep t

omit [CompleteSpace E] in
/-- `MemLp _ 2 P` and conditional Fubini variance bound for each stale stochastic gradient call in
`pgcFrTraj` at any step `t : ℕ` and any pipelining depth `c : ℕ`. -/
theorem pgcFrEval_memLp_and_var {n c : ℕ} {L ξ : ℝ} {F : E → ℝ} {gradF : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {μ : ℕ → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
    (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
    {Z : ℕ → ℕ → Ω → Ωs}
    (hZ_meas : ∀ step i, Measurable (Z step i))
    (hZ_map : ∀ step i, P.map (Z step i) = μ i)
    (hZ_indep : iIndepFun (fun p : ℕ × ℕ ↦ Z p.1 p.2) P)
    (η : ℝ) (β₀ : E) (t i : ℕ) :
    let β := pgcFrTraj n c η β₀ G Z
    let s := pgcFrEvalStep c t i
    let g : Ω → E := fun ω ↦ G i (β s ω) (Z s i ω)
    MemLp g 2 P ∧
      MemLp (fun ω ↦ g ω - gradF (β s ω)) 2 P ∧
      ∫ ω, ‖g ω - gradF (β s ω)‖ ^ 2 ∂P ≤ ξ * ∫ ω, ‖gradF (β s ω)‖ ^ 2 ∂P := by
  dsimp only
  set β := pgcFrTraj n c η β₀ G Z
  set s := pgcFrEvalStep c t i
  let Zp : ℕ × ℕ → Ω → Ωs := fun p ↦ Z p.1 p.2
  have hZp_meas : ∀ p : ℕ × ℕ, Measurable (Zp p) := fun p ↦ hZ_meas p.1 p.2
  have hβs_L2 : MemLp (β s) 2 P :=
    pgcFrTraj_memLp hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hZ_indep η β₀ s
  have hβs_sm : StronglyMeasurable (β s) :=
    (pgcFrTraj_stronglyMeasurable_factor η β₀ hG_sm Z s).mono
      (TauCeti.Probability.blockSigma_le _ fun p _ ↦ hZp_meas p)
  have hgrad_L2 : MemLp (fun ω ↦ gradF (β s ω)) 2 P :=
    memLp_grad_of_hasLipschitzGrad hsmooth hβs_L2
  have hind : IndepFun (β s) (Z s i) P :=
    indepFun_blockSigma_singleton hZ_indep hZp_meas (pair_not_mem_frPrefix s i)
      (pgcFrTraj_stronglyMeasurable_factor η β₀ hG_sm Z s).measurable
  exact memLp_and_var_oracle_noise (hG_sm i) hsmooth.continuous_grad (hG_memLp i)
    (hG_var i) hβs_sm hgrad_L2 (hZ_meas s i) (hZ_map s i) hind

/-- Pairwise gradient-noise orthogonality across distinct partitions `i₁ ≠ i₂` for `pgcFrTraj` at
any step `t` and any pipelining depth `c : ℕ`. -/
theorem pgcFr_cross_delta_eq_zero {n c : ℕ} {L ξ : ℝ} {F : E → ℝ} {gradF : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {μ : ℕ → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
    (hG_mean : ∀ i (y : E), ∫ z, G i y z ∂(μ i) = gradF y)
    (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
    {Z : ℕ → ℕ → Ω → Ωs}
    (hZ_meas : ∀ step i, Measurable (Z step i))
    (hZ_map : ∀ step i, P.map (Z step i) = μ i)
    (hZ_indep : iIndepFun (fun p : ℕ × ℕ ↦ Z p.1 p.2) P)
    (η : ℝ) (β₀ : E) (t : ℕ) {i₁ i₂ : ℕ} (hne : i₁ ≠ i₂) :
    let β := pgcFrTraj n c η β₀ G Z
    let s := pgcFrEvalStep c t
    let δ : ℕ → Ω → E := fun i ω ↦ G i (β (s i) ω) (Z (s i) i ω) - gradF (β (s i) ω)
    Integrable (fun ω ↦ ⟪δ i₁ ω, δ i₂ ω⟫) P ∧
      ∫ ω, ⟪δ i₁ ω, δ i₂ ω⟫ ∂P = 0 := by
  dsimp only
  set β := pgcFrTraj n c η β₀ G Z
  set s := pgcFrEvalStep c t
  let δ : ℕ → Ω → E := fun i ω ↦ G i (β (s i) ω) (Z (s i) i ω) - gradF (β (s i) ω)
  let Zp : ℕ × ℕ → Ω → Ωs := fun p ↦ Z p.1 p.2
  have hZp_meas : ∀ p : ℕ × ℕ, Measurable (Zp p) := fun p ↦ hZ_meas p.1 p.2
  have hδ1 : MemLp (δ i₁) 2 P :=
    (pgcFrEval_memLp_and_var hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hZ_indep η β₀ t i₁).2.1
  have hδ2 : MemLp (δ i₂) 2 P :=
    (pgcFrEval_memLp_and_var hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hZ_indep η β₀ t i₂).2.1
  refine ⟨integrable_inner_of_memLp hδ1 hδ2, ?_⟩
  have hpair :
      ∀ {a b : ℕ}, a ≠ b → s a ≤ s b →
        ∫ ω, ⟪δ a ω, δ b ω⟫ ∂P = 0 := by
    intro a b hab hs_le
    let S : Set (ℕ × ℕ) := frPrefix (s b) ∪ {(s a, a)}
    have hnot : (s b, b) ∉ S := by
      intro hmem
      rcases hmem with h1 | h2
      · exact pair_not_mem_frPrefix (s b) b h1
      · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h2
        exact hab h2.2.symm
    have hβa_sm : StronglyMeasurable[TauCeti.Probability.blockSigma Zp S] (β (s a)) :=
      (pgcFrTraj_stronglyMeasurable_factor η β₀ hG_sm Z (s a)).mono
        (TauCeti.Probability.blockSigma_mono
          ((frPrefix_mono hs_le).trans Set.subset_union_left))
    have hZ_a_meas : Measurable[TauCeti.Probability.blockSigma Zp S] (Z (s a) a) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (Z := Zp) (i := (s a, a))
        (Set.mem_union_right _ (Set.mem_singleton _))
    have hδa_sm_S : StronglyMeasurable[TauCeti.Probability.blockSigma Zp S] (δ a) :=
      ((hG_sm a).comp_measurable (hβa_sm.measurable.prodMk hZ_a_meas)).sub
        (hsmooth.continuous_grad.comp_stronglyMeasurable hβa_sm)
    have hβb_sm_S : StronglyMeasurable[TauCeti.Probability.blockSigma Zp S] (β (s b)) :=
      (pgcFrTraj_stronglyMeasurable_factor η β₀ hG_sm Z (s b)).mono
        (TauCeti.Probability.blockSigma_mono Set.subset_union_left)
    have hind : IndepFun (fun ω ↦ (δ a ω, β (s b) ω)) (Z (s b) b) P :=
      indepFun_blockSigma_singleton hZ_indep hZp_meas hnot
        (hδa_sm_S.measurable.prodMk hβb_sm_S.measurable)
    have hδa_sm : StronglyMeasurable (δ a) :=
      hδa_sm_S.mono (TauCeti.Probability.blockSigma_le _ fun p _ ↦ hZp_meas p)
    have hβb_sm : StronglyMeasurable (β (s b)) :=
      hβb_sm_S.mono (TauCeti.Probability.blockSigma_le _ fun p _ ↦ hZp_meas p)
    have hδa_L2 : MemLp (δ a) 2 P :=
      (pgcFrEval_memLp_and_var hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hZ_indep η β₀ t a).2.1
    have hδb_L2 : MemLp (δ b) 2 P :=
      (pgcFrEval_memLp_and_var hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hZ_indep η β₀ t b).2.1
    exact integral_inner_oracle_noise_zero (hG_sm b) hsmooth.continuous_grad (hG_memLp b)
      (hG_mean b) hδa_sm hβb_sm hδa_L2 hδb_L2 (hZ_meas (s b) b) (hZ_map (s b) b) hind
  rcases le_total (s i₁) (s i₂) with h12 | h21
  · exact hpair hne h12
  · have hswap :
        ∫ ω, ⟪δ i₁ ω, δ i₂ ω⟫ ∂P = ∫ ω, ⟪δ i₂ ω, δ i₁ ω⟫ ∂P := by
      congr 1; ext ω; exact real_inner_comm _ _
    rw [hswap]
    exact hpair hne.symm h21

private lemma fr_eval_grad_inner_zero {n c : ℕ} {L ξ : ℝ} {F : E → ℝ} {gradF : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {μ : ℕ → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
    (hG_mean : ∀ i (y : E), ∫ z, G i y z ∂(μ i) = gradF y)
    (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
    {Z : ℕ → ℕ → Ω → Ωs}
    (hZ_meas : ∀ step i, Measurable (Z step i))
    (hZ_map : ∀ step i, P.map (Z step i) = μ i)
    (hZ_indep : iIndepFun (fun p : ℕ × ℕ ↦ Z p.1 p.2) P)
    (η : ℝ) (β₀ : E) (t u i : ℕ) (hu_le : u ≤ pgcFrEvalStep c t i) :
    let β := pgcFrTraj n c η β₀ G Z
    let s := pgcFrEvalStep c t i
    let δ : Ω → E := fun ω ↦ G i (β s ω) (Z s i ω) - gradF (β s ω)
    Integrable (fun ω ↦ ⟪gradF (β u ω), δ ω⟫) P ∧
      ∫ ω, ⟪gradF (β u ω), δ ω⟫ ∂P = 0 := by
  dsimp only
  set β := pgcFrTraj n c η β₀ G Z
  set s := pgcFrEvalStep c t i
  let δ : Ω → E := fun ω ↦ G i (β s ω) (Z s i ω) - gradF (β s ω)
  let Zp : ℕ × ℕ → Ω → Ωs := fun p ↦ Z p.1 p.2
  have hZp_meas : ∀ p : ℕ × ℕ, Measurable (Zp p) := fun p ↦ hZ_meas p.1 p.2
  have hβu_L2 : MemLp (β u) 2 P :=
    pgcFrTraj_memLp hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hZ_indep η β₀ u
  have hgu_L2 : MemLp (fun ω ↦ gradF (β u ω)) 2 P := memLp_grad_of_hasLipschitzGrad hsmooth hβu_L2
  have hδ_L2 : MemLp δ 2 P :=
    (pgcFrEval_memLp_and_var hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hZ_indep η β₀ t i).2.1
  refine ⟨integrable_inner_of_memLp hgu_L2 hδ_L2, ?_⟩
  have hβu_sm_S :
      StronglyMeasurable[TauCeti.Probability.blockSigma Zp (frPrefix s)] (β u) :=
    (pgcFrTraj_stronglyMeasurable_factor η β₀ hG_sm Z u).mono
      (TauCeti.Probability.blockSigma_mono (frPrefix_mono hu_le))
  have hgu_sm_S :
      StronglyMeasurable[TauCeti.Probability.blockSigma Zp (frPrefix s)] (fun ω ↦ gradF (β u ω)) :=
    hsmooth.continuous_grad.comp_stronglyMeasurable hβu_sm_S
  have hβs_sm_S :
      StronglyMeasurable[TauCeti.Probability.blockSigma Zp (frPrefix s)] (β s) :=
    pgcFrTraj_stronglyMeasurable_factor η β₀ hG_sm Z s
  have hind : IndepFun (fun ω ↦ (gradF (β u ω), β s ω)) (Z s i) P :=
    indepFun_blockSigma_singleton hZ_indep hZp_meas (pair_not_mem_frPrefix s i)
      (hgu_sm_S.measurable.prodMk hβs_sm_S.measurable)
  have hgu_sm : StronglyMeasurable (fun ω ↦ gradF (β u ω)) :=
    hgu_sm_S.mono (TauCeti.Probability.blockSigma_le _ fun p _ ↦ hZp_meas p)
  have hβs_sm : StronglyMeasurable (β s) :=
    hβs_sm_S.mono (TauCeti.Probability.blockSigma_le _ fun p _ ↦ hZp_meas p)
  exact integral_inner_oracle_noise_zero (hG_sm i) hsmooth.continuous_grad (hG_memLp i)
    (hG_mean i) hgu_sm hβs_sm hgu_L2 hδ_L2 (hZ_meas s i) (hZ_map s i) hind

private lemma pgcFrEvalStep_one_eq (t i : ℕ) : pgcFrEvalStep 1 t i = t := by
  rw [pgcFrEvalStep_def, pgcSlot_def]
  simp

private lemma pgcFrEvalStep_two_cases (t i : ℕ) :
    pgcFrEvalStep 2 t i = t ∨ (∃ u, t = u + 1 ∧ pgcFrEvalStep 2 (u + 1) i = u) := by
  rw [pgcFrEvalStep_def]
  have hlt : pgcSlot 2 t (i % 2) < 2 := by
    rw [pgcSlot_def]
    have h0 : 0 ≤ ((t : ℤ) - 1 - (i % 2 : ℕ)) % 2 := Int.emod_nonneg _ (by norm_num)
    have h2 : ((t : ℤ) - 1 - (i % 2 : ℕ)) % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
    omega
  cases t with
  | zero =>
    left
    simp
  | succ u =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h0 | h1
    · left
      have : pgcSlot 2 (u + 1) (i % 2) = 0 := by omega
      simp [this]
    · right
      exact ⟨u, rfl, by simp [pgcFrEvalStep_def, h1]⟩

private lemma pgcFrEvalStep_two_prev {u i : ℕ} (h : pgcFrEvalStep 2 (u + 1) i = u) :
    pgcFrEvalStep 2 u i = u := by
  cases u with
  | zero =>
    exact pgcFrEvalStep_le 2 0 i |> Nat.le_zero.1
  | succ v =>
    have hslot1 : pgcSlot 2 (v + 1 + 1) (i % 2) = 1 := by
      rw [pgcFrEvalStep_def] at h
      have hlt : pgcSlot 2 (v + 1 + 1) (i % 2) < 2 := by
        rw [pgcSlot_def]
        have hmod :
            (((v + 1 + 1 : ℕ) : ℤ) - 1 - ((i % 2 : ℕ) : ℤ)) % (2 : ℤ) < 2 :=
          Int.emod_lt_of_pos _ (by norm_num : (0 : ℤ) < 2)
        omega
      omega
    have hdiff :
        (((v + 1 : ℕ) : ℤ) - 1 - ((i % 2 : ℕ) : ℤ)) =
          (((v + 1 + 1 : ℕ) : ℤ) - 1 - ((i % 2 : ℕ) : ℤ)) - 1 := by
      push_cast
      ring
    have hslot0 : pgcSlot 2 (v + 1) (i % 2) = 0 := by
      rw [pgcSlot_def] at hslot1 ⊢
      have hlt1 : (((v + 1 + 1 : ℕ) : ℤ) - 1 - ((i % 2 : ℕ) : ℤ)) % (2 : ℤ) = 1 := by
        have h0 : 0 ≤ (((v + 1 + 1 : ℕ) : ℤ) - 1 - ((i % 2 : ℕ) : ℤ)) % (2 : ℤ) :=
          Int.emod_nonneg _ (by norm_num : (2 : ℤ) ≠ 0)
        have h2 : (((v + 1 + 1 : ℕ) : ℤ) - 1 - ((i % 2 : ℕ) : ℤ)) % (2 : ℤ) < 2 :=
          Int.emod_lt_of_pos _ (by norm_num : (0 : ℤ) < 2)
        omega
      have hlt0 : (((v + 1 : ℕ) : ℤ) - 1 - ((i % 2 : ℕ) : ℤ)) % (2 : ℤ) = 0 := by
        rw [hdiff, Int.sub_emod, hlt1]
        norm_num
      omega
    rw [pgcFrEvalStep_def, hslot0]
    simp

private lemma fr_c2_loo_inner_bounds {n : ℕ} {lam L ξ η : ℝ}
    (hlam : 0 ≤ lam) (hη : 0 ≤ η) {F : E → ℝ} {gradF : E → E}
    (hconv : StrongConvexOn univ lam F) (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {μ : ℕ → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
    (hG_mean : ∀ i (y : E), ∫ z, G i y z ∂(μ i) = gradF y)
    (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
    {Z : ℕ → ℕ → Ω → Ωs}
    (hZ_meas : ∀ step i, Measurable (Z step i))
    (hZ_map : ∀ step i, P.map (Z step i) = μ i)
    (hZ_indep : iIndepFun (fun p : ℕ × ℕ ↦ Z p.1 p.2) P)
    (β₀ : E) (u : ℕ) {i : ℕ} (hi : i ∈ range n) (hs_prev : pgcFrEvalStep 2 (u + 1) i = u) :
    let β := pgcFrTraj n 2 η β₀ G Z
    let δ : Ω → E := fun ω ↦ G i (β u ω) (Z u i ω) - gradF (β u ω)
    Integrable (fun ω ↦ ⟪gradF (β (u + 1) ω), δ ω⟫) P ∧
      -(L * (η / (n : ℝ)) * ∫ ω, ‖δ ω‖ ^ 2 ∂P) ≤ ∫ ω, ⟪gradF (β (u + 1) ω), δ ω⟫ ∂P ∧
      ∫ ω, ⟪gradF (β (u + 1) ω), δ ω⟫ ∂P ≤ 0 := by
  dsimp only
  set β := pgcFrTraj n 2 η β₀ G Z
  let δ : Ω → E := fun ω ↦ G i (β u ω) (Z u i ω) - gradF (β u ω)
  let Zp : ℕ × ℕ → Ω → Ωs := fun p ↦ Z p.1 p.2
  have hZp_meas : ∀ p : ℕ × ℕ, Measurable (Zp p) := fun p ↦ hZ_meas p.1 p.2
  have hβ1_L2 : MemLp (β (u + 1)) 2 P :=
    pgcFrTraj_memLp hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hZ_indep η β₀ (u + 1)
  have hg1_L2 : MemLp (fun ω ↦ gradF (β (u + 1) ω)) 2 P :=
    memLp_grad_of_hasLipschitzGrad hsmooth hβ1_L2
  have hδ_L2 : MemLp δ 2 P := by
    have h := pgcFrEval_memLp_and_var (n := n) (c := 2) hsmooth hG_sm hG_memLp hG_var hZ_meas
      hZ_map hZ_indep η β₀ (u + 1) i
    dsimp only at h
    simpa [hs_prev, β, δ] using h.2.1
  have hint_main : Integrable (fun ω ↦ ⟪gradF (β (u + 1) ω), δ ω⟫) P :=
    integrable_inner_of_memLp hg1_L2 hδ_L2
  have hsu_eq : pgcFrEvalStep 2 u i = u := pgcFrEvalStep_two_prev hs_prev
  let x_base : Ω → E := fun ω ↦
    β u ω - (η / (n : ℝ)) • (gradF (β u ω) +
      ∑ j ∈ (range n).erase i,
        G j (β (pgcFrEvalStep 2 u j) ω) (Z (pgcFrEvalStep 2 u j) j ω))
  have hx_eq : ∀ ω, x_base ω - (η / (n : ℝ)) • δ ω = β (u + 1) ω := by
    intro ω
    dsimp only [β]
    rw [pgcFrTraj_succ]
    have hsplit := add_sum_erase (range n)
      (fun j ↦ G j (pgcFrTraj n 2 η β₀ G Z (pgcFrEvalStep 2 u j) ω)
        (Z (pgcFrEvalStep 2 u j) j ω)) hi
    have hrew_sum :
        (η / (n : ℝ)) • (gradF (pgcFrTraj n 2 η β₀ G Z u ω) +
            ∑ j ∈ (range n).erase i,
              G j (pgcFrTraj n 2 η β₀ G Z (pgcFrEvalStep 2 u j) ω)
                (Z (pgcFrEvalStep 2 u j) j ω)) +
          (η / (n : ℝ)) • (G i (pgcFrTraj n 2 η β₀ G Z u ω) (Z u i ω) -
            gradF (pgcFrTraj n 2 η β₀ G Z u ω)) =
          η • ((n : ℝ)⁻¹ • (G i (pgcFrTraj n 2 η β₀ G Z u ω) (Z u i ω) +
            ∑ j ∈ (range n).erase i,
              G j (pgcFrTraj n 2 η β₀ G Z (pgcFrEvalStep 2 u j) ω)
                (Z (pgcFrEvalStep 2 u j) j ω))) := by
      rw [div_eq_mul_inv, ← smul_add, ← smul_smul]
      congr 2
      abel
    dsimp only [x_base, δ, β]
    rw [← hsplit, hsu_eq, sub_sub, hrew_sum]
  let S_loo : Set (ℕ × ℕ) := frPrefix (u + 1) \ {(u, i)}
  have hnot_ui : (u, i) ∉ S_loo := fun h ↦ h.2 (Set.mem_singleton _)
  have hpref_sub : frPrefix u ⊆ S_loo := by
    intro p hp
    refine ⟨lt_trans hp (Nat.lt_succ_self u), ?_⟩
    intro heq
    rw [Set.mem_singleton_iff] at heq
    rw [heq] at hp
    exact pair_not_mem_frPrefix u i hp
  have hβu_sm_loo : StronglyMeasurable[TauCeti.Probability.blockSigma Zp S_loo] (β u) :=
    (pgcFrTraj_stronglyMeasurable_factor η β₀ hG_sm Z u).mono
      (TauCeti.Probability.blockSigma_mono hpref_sub)
  have hterm_sm_loo :
      ∀ j ∈ (range n).erase i,
        StronglyMeasurable[TauCeti.Probability.blockSigma Zp S_loo]
          (fun ω ↦ G j (β (pgcFrEvalStep 2 u j) ω) (Z (pgcFrEvalStep 2 u j) j ω)) := by
    intro j hj
    have hj_ne : j ≠ i := (mem_erase.1 hj).1
    set sj := pgcFrEvalStep 2 u j
    have hsj_lt : sj < u + 1 := Nat.lt_succ_of_le (pgcFrEvalStep_le 2 u j)
    have hmem_loo : (sj, j) ∈ S_loo := by
      refine ⟨hsj_lt, ?_⟩
      intro heq
      rw [Set.mem_singleton_iff, Prod.mk.injEq] at heq
      exact hj_ne heq.2
    have hβsj_sm :
        StronglyMeasurable[TauCeti.Probability.blockSigma Zp S_loo] (β sj) :=
      (pgcFrTraj_stronglyMeasurable_factor η β₀ hG_sm Z sj).mono
        (TauCeti.Probability.blockSigma_mono ((frPrefix_mono (pgcFrEvalStep_le 2 u j)).trans
          hpref_sub))
    have hZj_meas : Measurable[TauCeti.Probability.blockSigma Zp S_loo] (Z sj j) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (Z := Zp) (i := (sj, j)) hmem_loo
    exact (hG_sm j).comp_measurable (hβsj_sm.measurable.prodMk hZj_meas)
  have hx_base_sm_loo :
      StronglyMeasurable[TauCeti.Probability.blockSigma Zp S_loo] x_base := by
    have hsum := Finset.stronglyMeasurable_fun_sum
      (m := TauCeti.Probability.blockSigma Zp S_loo)
      (f := fun j ω ↦ G j (β (pgcFrEvalStep 2 u j) ω) (Z (pgcFrEvalStep 2 u j) j ω))
      ((range n).erase i) hterm_sm_loo
    have hgrad_sm :
        StronglyMeasurable[TauCeti.Probability.blockSigma Zp S_loo] (fun ω ↦ gradF (β u ω)) :=
      hsmooth.continuous_grad.comp_stronglyMeasurable hβu_sm_loo
    exact hβu_sm_loo.sub ((hgrad_sm.add hsum).const_smul _)
  have hx_base_sm : StronglyMeasurable x_base :=
    hx_base_sm_loo.mono (TauCeti.Probability.blockSigma_le _ fun p _ ↦ hZp_meas p)
  have hβu_sm : StronglyMeasurable (β u) :=
    hβu_sm_loo.mono (TauCeti.Probability.blockSigma_le _ fun p _ ↦ hZp_meas p)
  have hx_base_L2 : MemLp x_base 2 P := by
    have hrew : x_base = fun ω ↦ β (u + 1) ω + (η / (n : ℝ)) • δ ω :=
      funext fun ω ↦ by rw [← hx_eq ω]; abel
    rw [hrew]
    exact hβ1_L2.add (hδ_L2.const_smul _)
  have hind_Z : IndepFun (fun ω ↦ (x_base ω, β u ω)) (Z u i) P :=
    indepFun_blockSigma_singleton hZ_indep hZp_meas hnot_ui
      (hx_base_sm_loo.measurable.prodMk hβu_sm_loo.measurable)
  have hwδ : MemLp (fun ω ↦ (η / (n : ℝ)) • δ ω) 2 P := hδ_L2.const_smul _
  have hconv_weak : ConvexOn ℝ univ F :=
    UniformConvexOn.convexOn hconv (fun _ ↦ by positivity)
  have hbounds := integral_inner_grad_oracle_noise_bounds_of_loo hconv_weak hsmooth
    (hG_sm i) (hG_memLp i) (hG_mean i) hx_base_sm hx_base_L2 hβu_sm
    (fun _ ↦ div_nonneg hη (Nat.cast_nonneg n)) (integrable_const _) hwδ hδ_L2
    (hZ_meas u i) (hZ_map u i) hind_Z (indepFun_const_left (η / (n : ℝ)) _)
  dsimp only at hbounds
  have hrew_int :
      (∫ ω, ⟪gradF (x_base ω - (η / (n : ℝ)) • δ ω), δ ω⟫ ∂P) =
        ∫ ω, ⟪gradF (β (u + 1) ω), δ ω⟫ ∂P := by
    congr 1; ext ω; rw [hx_eq ω]
  have hconst_w : ∫ _ : Ω, η / (n : ℝ) ∂P = η / (n : ℝ) := by
    simp [integral_const, probReal_univ]
  rw [hrew_int, hconst_w] at hbounds
  exact ⟨hint_main, hbounds.1, hbounds.2⟩

end PGCFRStochastic

/-! ### Unconditional Lemma 2 and Theorem 1 for `c = 1` and `c = 2` on `iIndepFun` Trajectories -/

section PGCFRMainResults

variable {Ω Ωs E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace Ωs] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Lemma 2 for genuine `iIndepFun` PGC-FR trajectories (`c = 1`):**
without smoothness or convexity hypotheses (matching ,
`preprint.tex:156-162`), under continuous `gradF`,
`MemLp (fun ω ↦ gradF (pgcFrTraj n 1 η β₀ G Z t ω)) 2 P`, and zero-mean partition oracles `G_i`
with relative variance bound `ξ` (where `pgcFrEvalStep 1 t i = t`),
`𝔼[‖∑_{i=0}^{n-1} g_i^{(t)}‖^2] ≤ (n + ξ) ∑_{i=0}^{n-1} 𝔼[‖∇F(β^{(t)})‖^2]`. -/
theorem lemma_fr2_iIndepFun_c1 {n : ℕ} {ξ η : ℝ}
    {gradF : E → E} (hgrad_cont : Continuous gradF)
    {μ : ℕ → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
    (hG_mean : ∀ i (y : E), ∫ z, G i y z ∂(μ i) = gradF y)
    (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
    {Z : ℕ → ℕ → Ω → Ωs}
    (hZ_meas : ∀ step i, Measurable (Z step i))
    (hZ_map : ∀ step i, P.map (Z step i) = μ i)
    (hZ_indep : iIndepFun (fun p : ℕ × ℕ ↦ Z p.1 p.2) P)
    (β₀ : E) (t : ℕ)
    (hgrad_L2 : MemLp (fun ω ↦ gradF (pgcFrTraj n 1 η β₀ G Z t ω)) 2 P) :
    let β := pgcFrTraj n 1 η β₀ G Z
    ∫ ω, ‖∑ i ∈ range n, G i (β t ω) (Z t i ω)‖ ^ 2 ∂P ≤
      ((n : ℝ) + ξ) * ∑ _i ∈ range n, ∫ ω, ‖gradF (β t ω)‖ ^ 2 ∂P := by
  dsimp only
  set β := pgcFrTraj n 1 η β₀ G Z
  let g : ℕ → Ω → E := fun i ω ↦ G i (β t ω) (Z t i ω)
  let m : ℕ → Ω → E := fun _ ω ↦ gradF (β t ω)
  let Zp : ℕ × ℕ → Ω → Ωs := fun p ↦ Z p.1 p.2
  have hZp_meas : ∀ p : ℕ × ℕ, Measurable (Zp p) := fun p ↦ hZ_meas p.1 p.2
  have hβ_sm_pref :
      StronglyMeasurable[TauCeti.Probability.blockSigma Zp (frPrefix t)] (β t) :=
    pgcFrTraj_stronglyMeasurable_factor η β₀ hG_sm Z t
  have hβ_sm : StronglyMeasurable (β t) :=
    hβ_sm_pref.mono (TauCeti.Probability.blockSigma_le _ fun p _ ↦ hZp_meas p)
  have horacle : ∀ i,
      MemLp (g i) 2 P ∧ MemLp (fun ω ↦ g i ω - m i ω) 2 P ∧
        ∫ ω, ‖g i ω - m i ω‖ ^ 2 ∂P ≤ ξ * ∫ ω, ‖m i ω‖ ^ 2 ∂P := fun i ↦
    memLp_and_var_oracle_noise (hG_sm i) hgrad_cont (hG_memLp i) (hG_var i) hβ_sm hgrad_L2
      (hZ_meas t i) (hZ_map t i)
      (indepFun_blockSigma_singleton hZ_indep hZp_meas (pair_not_mem_frPrefix t i)
        hβ_sm_pref.measurable)
  have hm_sq : ∀ i ∈ range n, Integrable (fun ω ↦ ‖m i ω‖ ^ 2) P :=
    fun _ _ ↦ hgrad_L2.integrable_norm_pow (by norm_num)
  have hδ_sq : ∀ i ∈ range n, Integrable (fun ω ↦ ‖g i ω - m i ω‖ ^ 2) P :=
    fun i _ ↦ (horacle i).2.1.integrable_norm_pow (by norm_num)
  have hsum_m_sq : Integrable (fun ω ↦ ‖∑ i ∈ range n, m i ω‖ ^ 2) P :=
    (memLp_sum_finset (range n) fun _ _ ↦ hgrad_L2).integrable_norm_pow (by norm_num)
  have hcross_δ :
      ∀ i ∈ range n, ∀ j ∈ (range n).erase i,
        Integrable (fun ω ↦ ⟪g i ω - m i ω, g j ω - m j ω⟫) P ∧
          ∫ ω, ⟪g i ω - m i ω, g j ω - m j ω⟫ ∂P = 0 := by
    intro i _ j hj
    have hne : i ≠ j := (mem_erase.1 hj).1.symm
    let S : Set (ℕ × ℕ) := frPrefix t ∪ {(t, i)}
    have hnot : (t, j) ∉ S := by
      intro hmem
      rcases hmem with h1 | h2
      · exact pair_not_mem_frPrefix t j h1
      · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h2
        exact hne h2.2.symm
    have hβ_sm_S : StronglyMeasurable[TauCeti.Probability.blockSigma Zp S] (β t) :=
      hβ_sm_pref.mono (TauCeti.Probability.blockSigma_mono Set.subset_union_left)
    have hZ_i_meas : Measurable[TauCeti.Probability.blockSigma Zp S] (Z t i) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (Z := Zp) (i := (t, i))
        (Set.mem_union_right _ (Set.mem_singleton _))
    have hδi_sm_S :
        StronglyMeasurable[TauCeti.Probability.blockSigma Zp S] (fun ω ↦ g i ω - m i ω) :=
      ((hG_sm i).comp_measurable (hβ_sm_S.measurable.prodMk hZ_i_meas)).sub
        (hgrad_cont.comp_stronglyMeasurable hβ_sm_S)
    have hδi_sm : StronglyMeasurable (fun ω ↦ g i ω - m i ω) :=
      hδi_sm_S.mono (TauCeti.Probability.blockSigma_le _ fun p _ ↦ hZp_meas p)
    have hind : IndepFun (fun ω ↦ (g i ω - m i ω, β t ω)) (Z t j) P :=
      indepFun_blockSigma_singleton hZ_indep hZp_meas hnot
        (hδi_sm_S.measurable.prodMk hβ_sm_S.measurable)
    refine ⟨integrable_inner_of_memLp (horacle i).2.1 (horacle j).2.1, ?_⟩
    exact integral_inner_oracle_noise_zero (hG_sm j) hgrad_cont (hG_memLp j) (hG_mean j)
      hδi_sm hβ_sm (horacle i).2.1 (horacle j).2.1 (hZ_meas t j) (hZ_map t j) hind
  have hcross_m :
      ∀ i ∈ range n,
        Integrable (fun ω ↦ ⟪∑ k ∈ range n, m k ω, g i ω - m i ω⟫) P ∧
          ∫ ω, ⟪∑ k ∈ range n, m k ω, g i ω - m i ω⟫ ∂P = 0 := by
    intro i _
    have hm_sm_pref :
        StronglyMeasurable[TauCeti.Probability.blockSigma Zp (frPrefix t)]
          (fun ω ↦ gradF (β t ω)) :=
      hgrad_cont.comp_stronglyMeasurable hβ_sm_pref
    have hm_sm : StronglyMeasurable (fun ω ↦ gradF (β t ω)) :=
      hgrad_cont.comp_stronglyMeasurable hβ_sm
    have hind : IndepFun (fun ω ↦ (gradF (β t ω), β t ω)) (Z t i) P :=
      indepFun_blockSigma_singleton hZ_indep hZp_meas (pair_not_mem_frPrefix t i)
        (hm_sm_pref.measurable.prodMk hβ_sm_pref.measurable)
    have hpair_int : Integrable (fun ω ↦ ⟪gradF (β t ω), g i ω - m i ω⟫) P :=
      integrable_inner_of_memLp hgrad_L2 (horacle i).2.1
    have hpair_zero : ∫ ω, ⟪gradF (β t ω), g i ω - m i ω⟫ ∂P = 0 :=
      integral_inner_oracle_noise_zero (hG_sm i) hgrad_cont (hG_memLp i) (hG_mean i)
        hm_sm hβ_sm hgrad_L2 (horacle i).2.1 (hZ_meas t i) (hZ_map t i) hind
    have hsum_int :
        Integrable (fun ω ↦ ∑ _k ∈ range n, ⟪gradF (β t ω), g i ω - m i ω⟫) P :=
      integrable_sum_finset (range n) fun _ _ ↦ hpair_int
    have hrew :
        (fun ω ↦ ⟪∑ k ∈ range n, m k ω, g i ω - m i ω⟫) =
          fun ω ↦ ∑ _k ∈ range n, ⟪gradF (β t ω), g i ω - m i ω⟫ := by
      ext ω
      dsimp only [m]
      exact sum_inner (range n) (fun _ ↦ gradF (β t ω)) (g i ω - gradF (β t ω))
    refine ⟨hrew ▸ hsum_int, ?_⟩
    rw [hrew, integral_sum_finset (range n) fun _ _ ↦ hpair_int]
    exact sum_eq_zero fun _ _ ↦ hpair_zero
  have hvar : ∀ i ∈ range n, ∫ ω, ‖g i ω - m i ω‖ ^ 2 ∂P ≤ ξ * ∫ ω, ‖m i ω‖ ^ 2 ∂P :=
    fun i _ ↦ (horacle i).2.2
  exact lemma_fr2 hm_sq hδ_sq hsum_m_sq hcross_δ hcross_m hvar

/-- **Lemma 2 for genuine `iIndepFun` PGC-FR trajectories (`c = 2`):**
for `c = 2`, Appendix B's variance identity (, `preprint.tex:363`) fails even
for convex smooth `F`, and literal Lemma 2 (, `preprint.tex:160`) fails
without convexity / `0 ≤ η` (disproved by `lemma_fr2_app_b_counterexample` and documented in
`Papers/arxiv_2607_20739/README.md` `## Formalization Notes`). Accordingly, `(hlam : 0 ≤ lam)`,
`(hη : 0 ≤ η)`, `hconv`, and `hsmooth` repair `c = 2` via leave-one-out convex monotonicity,
making the total cross expectations non-positive so `lemma_fr2_of_nonpos` yields
`𝔼[‖∑_{i=0}^{n-1} g_i^{(s(t,i))}‖^2] ≤ (n + ξ) ∑_{i=0}^{n-1} 𝔼[‖∇F(β^{(s(t,i))})‖^2]`. -/
theorem lemma_fr2_iIndepFun_c2 {n : ℕ} {lam L ξ η : ℝ}
    (hlam : 0 ≤ lam) (hη : 0 ≤ η) {F : E → ℝ} {gradF : E → E}
    (hconv : StrongConvexOn univ lam F) (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {μ : ℕ → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
    (hG_mean : ∀ i (y : E), ∫ z, G i y z ∂(μ i) = gradF y)
    (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
    {Z : ℕ → ℕ → Ω → Ωs}
    (hZ_meas : ∀ step i, Measurable (Z step i))
    (hZ_map : ∀ step i, P.map (Z step i) = μ i)
    (hZ_indep : iIndepFun (fun p : ℕ × ℕ ↦ Z p.1 p.2) P)
    (β₀ : E) (t : ℕ) :
    let β := pgcFrTraj n 2 η β₀ G Z
    let s := pgcFrEvalStep 2 t
    ∫ ω, ‖∑ i ∈ range n, G i (β (s i) ω) (Z (s i) i ω)‖ ^ 2 ∂P ≤
      ((n : ℝ) + ξ) * ∑ i ∈ range n, ∫ ω, ‖gradF (β (s i) ω)‖ ^ 2 ∂P := by
  dsimp only
  set β := pgcFrTraj n 2 η β₀ G Z
  set s := pgcFrEvalStep 2 t
  let g : ℕ → Ω → E := fun i ω ↦ G i (β (s i) ω) (Z (s i) i ω)
  let m : ℕ → Ω → E := fun i ω ↦ gradF (β (s i) ω)
  have hm_L2 : ∀ i, MemLp (m i) 2 P := fun i ↦
    memLp_grad_of_hasLipschitzGrad hsmooth
      (pgcFrTraj_memLp (n := n) (c := 2) hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hZ_indep
        η β₀ (s i))
  have hm_sq : ∀ i ∈ range n, Integrable (fun ω ↦ ‖m i ω‖ ^ 2) P :=
    fun i _ ↦ (hm_L2 i).integrable_norm_pow (by norm_num)
  have hδ_sq : ∀ i ∈ range n, Integrable (fun ω ↦ ‖g i ω - m i ω‖ ^ 2) P := fun i _ ↦
    (pgcFrEval_memLp_and_var (n := n) (c := 2) hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map
      hZ_indep η β₀ t i).2.1.integrable_norm_pow (by norm_num)
  have hsum_m_sq : Integrable (fun ω ↦ ‖∑ i ∈ range n, m i ω‖ ^ 2) P :=
    (memLp_sum_finset (range n) fun i _ ↦ hm_L2 i).integrable_norm_pow (by norm_num)
  have hcross_δ :
      ∀ i ∈ range n, ∀ j ∈ (range n).erase i,
        Integrable (fun ω ↦ ⟪g i ω - m i ω, g j ω - m j ω⟫) P ∧
          ∫ ω, ⟪g i ω - m i ω, g j ω - m j ω⟫ ∂P = 0 :=
    fun i _ j hj ↦ pgcFr_cross_delta_eq_zero hsmooth hG_sm hG_memLp hG_mean hG_var hZ_meas
      hZ_map hZ_indep η β₀ t (mem_erase.1 hj).1.symm
  have hcross_δ_sum :
      Integrable (fun ω ↦ ∑ i ∈ range n, ∑ j ∈ (range n).erase i,
        ⟪g i ω - m i ω, g j ω - m j ω⟫) P ∧
        ∫ ω, (∑ i ∈ range n, ∑ j ∈ (range n).erase i,
          ⟪g i ω - m i ω, g j ω - m j ω⟫) ∂P ≤ 0 := by
    refine ⟨integrable_sum_finset (range n) fun i hi ↦
      integrable_sum_finset ((range n).erase i) fun j hj ↦ (hcross_δ i hi j hj).1, ?_⟩
    rw [integral_sum_finset (range n) fun i hi ↦
      integrable_sum_finset ((range n).erase i) fun j hj ↦ (hcross_δ i hi j hj).1]
    refine le_of_eq (sum_eq_zero fun i hi ↦ ?_)
    rw [integral_sum_finset ((range n).erase i) fun j hj ↦ (hcross_δ i hi j hj).1]
    exact sum_eq_zero fun j hj ↦ (hcross_δ i hi j hj).2
  have hpair_m :
      ∀ k ∈ range n, ∀ i ∈ range n,
        Integrable (fun ω ↦ ⟪m k ω, g i ω - m i ω⟫) P ∧
          ∫ ω, ⟪m k ω, g i ω - m i ω⟫ ∂P ≤ 0 := by
    intro k _ i hi
    rcases le_or_gt (s k) (s i) with hle | hgt
    · have h := fr_eval_grad_inner_zero (n := n) (c := 2) hsmooth hG_sm hG_memLp hG_mean hG_var
        hZ_meas hZ_map hZ_indep η β₀ t (s k) i hle
      exact ⟨h.1, le_of_eq h.2⟩
    · rcases pgcFrEvalStep_two_cases t k with hkt | ⟨u, rfl, hku⟩
      · rcases pgcFrEvalStep_two_cases t i with hit | ⟨u, ht_eq, hiu⟩
        · dsimp only [s] at hgt
          omega
        · subst ht_eq
          have h := fr_c2_loo_inner_bounds hlam hη hconv hsmooth hG_sm hG_memLp hG_mean
            hG_var hZ_meas hZ_map hZ_indep β₀ u hi hiu
          dsimp only at h
          have hrew : s k = u + 1 := hkt
          simpa only [m, g, s, hrew, hiu] using ⟨h.1, h.2.2⟩
      · rcases pgcFrEvalStep_two_cases (u + 1) i with hit | ⟨u', hu_eq, hiu⟩
        · dsimp only [s] at hgt
          have hsk_le : pgcFrEvalStep 2 (u + 1) k ≤ u + 1 := pgcFrEvalStep_le 2 (u + 1) k
          omega
        · have hu' : u = u' := Nat.succ.inj hu_eq
          subst hu'
          have h := fr_c2_loo_inner_bounds hlam hη hconv hsmooth hG_sm hG_memLp hG_mean
            hG_var hZ_meas hZ_map hZ_indep β₀ u hi hiu
          dsimp only at h
          dsimp only [s] at hgt
          have hsk_le : s k ≤ u + 1 := pgcFrEvalStep_le 2 (u + 1) k
          have hsk_eq : s k = u + 1 := by
            dsimp only [s]
            rw [hiu] at hgt
            omega
          simpa only [m, g, s, hsk_eq, hiu] using ⟨h.1, h.2.2⟩
  have hcross_m_sum :
      Integrable (fun ω ↦ ∑ i ∈ range n, ⟪∑ k ∈ range n, m k ω, g i ω - m i ω⟫) P ∧
        ∫ ω, (∑ i ∈ range n, ⟪∑ k ∈ range n, m k ω, g i ω - m i ω⟫) ∂P ≤ 0 := by
    have hterm_int : ∀ i ∈ range n, Integrable (fun ω ↦ ⟪∑ k ∈ range n, m k ω, g i ω - m i ω⟫) P :=
      fun i hi ↦ (integrable_sum_finset (range n) fun k hk ↦ (hpair_m k hk i hi).1).congr
        (Filter.Eventually.of_forall fun ω ↦ (sum_inner (range n) (fun k ↦ m k ω) _).symm)
    refine ⟨integrable_sum_finset (range n) hterm_int, ?_⟩
    rw [integral_sum_finset (range n) hterm_int]
    refine sum_nonpos fun i hi ↦ ?_
    have hrew :
        (fun ω ↦ ⟪∑ k ∈ range n, m k ω, g i ω - m i ω⟫) =
          fun ω ↦ ∑ k ∈ range n, ⟪m k ω, g i ω - m i ω⟫ :=
      funext fun ω ↦ by rw [sum_inner]
    rw [hrew, integral_sum_finset (range n) fun k hk ↦ (hpair_m k hk i hi).1]
    exact sum_nonpos fun k hk ↦ (hpair_m k hk i hi).2
  have hvar : ∀ i ∈ range n, ∫ ω, ‖g i ω - m i ω‖ ^ 2 ∂P ≤ ξ * ∫ ω, ‖m i ω‖ ^ 2 ∂P :=
    fun i _ ↦ (pgcFrEval_memLp_and_var hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hZ_indep
      η β₀ t i).2.2
  exact lemma_fr2_of_nonpos hm_sq hδ_sq hsum_m_sq hcross_δ_sum hcross_m_sum hvar

/-- **Theorem 1 for genuine `iIndepFun` PGC-FR trajectories (`c = 1`):**
under strong convexity (`0 < lam`), `L`-smoothness (`0 < L`), variance bound `0 ≤ ξ`,
staleness bound `γ ∈ [0, 1)`, and any learning rate `0 ≤ η ≤ 1 / (n * L * (n + ξ))`,
`pgcFrTraj n 1 η β₀ G Z` contracts geometrically at rate `(1 - η * lam * (1 - γ))^t`. -/
theorem theorem_fr_iIndepFun_c1_general_lr {n : ℕ} (hn : 0 < n) {lam L ξ γ η : ℝ}
    (hlam : 0 < lam) (hL : 0 < L) (hξ0 : 0 ≤ ξ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hη0 : 0 ≤ η)
    (hη_le : η ≤ 1 / ((n : ℝ) * L * ((n : ℝ) + ξ)))
    {F : E → ℝ} {gradF : E → E} {βStar β₀ : E}
    (hconv : StrongConvexOn univ lam F) (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hmin : IsMinOn F univ βStar)
    {μ : ℕ → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
    (hG_mean : ∀ i (y : E), ∫ z, G i y z ∂(μ i) = gradF y)
    (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
    {Z : ℕ → ℕ → Ω → Ωs}
    (hZ_meas : ∀ step i, Measurable (Z step i))
    (hZ_map : ∀ step i, P.map (Z step i) = μ i)
    (hZ_indep : iIndepFun (fun p : ℕ × ℕ ↦ Z p.1 p.2) P)
    (hstale : ∀ t, ∀ i ∈ range n,
      let β := pgcFrTraj n 1 η β₀ G Z
      ∫ ω, ‖gradF (β t ω) - gradF (β (pgcFrEvalStep 1 t i) ω)‖ ^ 2 ∂P ≤
        γ * ∫ ω, ‖gradF (β t ω)‖ ^ 2 ∂P)
    (t : ℕ) :
    (∫ ω, F (pgcFrTraj n 1 η β₀ G Z t ω) ∂P) - F βStar ≤
      (1 - η * lam * (1 - γ)) ^ t * (F β₀ - F βStar) := by
  set β := pgcFrTraj n 1 η β₀ G Z
  let g : ℕ → ℕ → Ω → E := fun step i ω ↦ G i (β step ω) (Z step i ω)
  have hβ_L2 : ∀ k, MemLp (β k) 2 P := fun k ↦
    pgcFrTraj_memLp hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hZ_indep η β₀ k
  have hm_L2 : ∀ k, MemLp (fun ω ↦ gradF (β k ω)) 2 P := fun k ↦
    memLp_grad_of_hasLipschitzGrad hsmooth (hβ_L2 k)
  have hF_sub_int : ∀ k, Integrable (fun ω ↦ F (β k ω) - F βStar) P := fun k ↦
    integrable_sub_of_hasLipschitzGrad_memLp hsmooth hmin (hβ_L2 k)
  have hF_int : ∀ k, Integrable (fun ω ↦ F (β k ω)) P := fun k ↦
    ((hF_sub_int k).add (integrable_const (F βStar))).congr
      (Filter.Eventually.of_forall fun ω ↦ sub_add_cancel _ _)
  have hgrad_sq : ∀ k, Integrable (fun ω ↦ ‖gradF (β k ω)‖ ^ 2) P := fun k ↦
    (hm_L2 k).integrable_norm_pow (by norm_num)
  have hg_L2 : ∀ k, ∀ i ∈ range n, MemLp (g (pgcFrEvalStep 1 k i) i) 2 P := fun k i _ ↦
    (pgcFrEval_memLp_and_var hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hZ_indep η β₀ k i).1
  have hg_sq : ∀ k, ∀ i ∈ range n, Integrable (fun ω ↦ ‖g (pgcFrEvalStep 1 k i) i ω‖ ^ 2) P :=
    fun k i hi ↦ (hg_L2 k i hi).integrable_norm_pow (by norm_num)
  have hdiff_s_sq :
      ∀ k, ∀ i ∈ range n,
        Integrable (fun ω ↦ ‖gradF (β k ω) - gradF (β (pgcFrEvalStep 1 k i) ω)‖ ^ 2) P :=
    fun k i _ ↦ ((hm_L2 k).sub (hm_L2 _)).integrable_norm_pow (by norm_num)
  have hδ_sq :
      ∀ k, ∀ i ∈ range n,
        Integrable (fun ω ↦
          ‖g (pgcFrEvalStep 1 k i) i ω - gradF (β (pgcFrEvalStep 1 k i) ω)‖ ^ 2) P :=
    fun k i _ ↦ (pgcFrEval_memLp_and_var hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hZ_indep
      η β₀ k i).2.1.integrable_norm_pow (by norm_num)
  have hsum_m_sq :
      ∀ k, Integrable (fun ω ↦ ‖∑ i ∈ range n, gradF (β (pgcFrEvalStep 1 k i) ω)‖ ^ 2) P :=
    fun k ↦ (memLp_sum_finset (range n) fun i _ ↦ hm_L2 _).integrable_norm_pow (by norm_num)
  have hhat_sq :
      ∀ k, Integrable
        (fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ i ∈ range n, g (pgcFrEvalStep 1 k i) i ω‖ ^ 2) P :=
    fun k ↦ ((memLp_sum_finset (range n) (hg_L2 k)).const_smul _).integrable_norm_pow
      (by norm_num)
  have hcross_t :
      ∀ k,
        (∀ i ∈ range n,
          Integrable (fun ω ↦ ⟪gradF (β k ω),
            g (pgcFrEvalStep 1 k i) i ω - gradF (β (pgcFrEvalStep 1 k i) ω)⟫) P) ∧
          -((0 * L * η / (n : ℝ)) *
              ∑ i ∈ range n, ∫ ω,
                ‖g (pgcFrEvalStep 1 k i) i ω - gradF (β (pgcFrEvalStep 1 k i) ω)‖ ^ 2 ∂P) ≤
            ∑ i ∈ range n, ∫ ω, ⟪gradF (β k ω),
              g (pgcFrEvalStep 1 k i) i ω - gradF (β (pgcFrEvalStep 1 k i) ω)⟫ ∂P := by
    intro k
    have hpair :
        ∀ i ∈ range n,
          Integrable (fun ω ↦ ⟪gradF (β k ω),
            g (pgcFrEvalStep 1 k i) i ω - gradF (β (pgcFrEvalStep 1 k i) ω)⟫) P ∧
            ∫ ω, ⟪gradF (β k ω),
              g (pgcFrEvalStep 1 k i) i ω - gradF (β (pgcFrEvalStep 1 k i) ω)⟫ ∂P = 0 := by
      intro i _
      exact fr_eval_grad_inner_zero (n := n) (c := 1) hsmooth hG_sm hG_memLp hG_mean hG_var
        hZ_meas hZ_map hZ_indep η β₀ k k i (pgcFrEvalStep_one_eq k i).ge
    refine ⟨fun i hi ↦ (hpair i hi).1, ?_⟩
    rw [sum_eq_zero fun i hi ↦ (hpair i hi).2]
    ring_nf
    exact le_rfl
  have hcross_δ_sum :
      ∀ k,
        Integrable (fun ω ↦ ∑ i ∈ range n, ∑ j ∈ (range n).erase i,
          ⟪g (pgcFrEvalStep 1 k i) i ω - gradF (β (pgcFrEvalStep 1 k i) ω),
            g (pgcFrEvalStep 1 k j) j ω - gradF (β (pgcFrEvalStep 1 k j) ω)⟫) P ∧
          ∫ ω, (∑ i ∈ range n, ∑ j ∈ (range n).erase i,
            ⟪g (pgcFrEvalStep 1 k i) i ω - gradF (β (pgcFrEvalStep 1 k i) ω),
              g (pgcFrEvalStep 1 k j) j ω - gradF (β (pgcFrEvalStep 1 k j) ω)⟫) ∂P ≤ 0 := by
    intro k
    have hpair :
        ∀ i ∈ range n, ∀ j ∈ (range n).erase i,
          Integrable (fun ω ↦
            ⟪g (pgcFrEvalStep 1 k i) i ω - gradF (β (pgcFrEvalStep 1 k i) ω),
              g (pgcFrEvalStep 1 k j) j ω - gradF (β (pgcFrEvalStep 1 k j) ω)⟫) P ∧
            ∫ ω, ⟪g (pgcFrEvalStep 1 k i) i ω - gradF (β (pgcFrEvalStep 1 k i) ω),
              g (pgcFrEvalStep 1 k j) j ω - gradF (β (pgcFrEvalStep 1 k j) ω)⟫ ∂P = 0 :=
      fun i _ j hj ↦ pgcFr_cross_delta_eq_zero hsmooth hG_sm hG_memLp hG_mean hG_var hZ_meas
        hZ_map hZ_indep η β₀ k (mem_erase.1 hj).1.symm
    refine ⟨integrable_sum_finset (range n) fun i hi ↦
      integrable_sum_finset ((range n).erase i) fun j hj ↦ (hpair i hi j hj).1, ?_⟩
    rw [integral_sum_finset (range n) fun i hi ↦
      integrable_sum_finset ((range n).erase i) fun j hj ↦ (hpair i hi j hj).1]
    refine le_of_eq (sum_eq_zero fun i hi ↦ ?_)
    rw [integral_sum_finset ((range n).erase i) fun j hj ↦ (hpair i hi j hj).1]
    exact sum_eq_zero fun j hj ↦ (hpair i hi j hj).2
  have hcross_m_sum :
      ∀ k,
        Integrable (fun ω ↦ ∑ i ∈ range n,
          ⟪∑ m' ∈ range n, gradF (β (pgcFrEvalStep 1 k m') ω),
            g (pgcFrEvalStep 1 k i) i ω - gradF (β (pgcFrEvalStep 1 k i) ω)⟫) P ∧
          ∫ ω, (∑ i ∈ range n,
            ⟪∑ m' ∈ range n, gradF (β (pgcFrEvalStep 1 k m') ω),
              g (pgcFrEvalStep 1 k i) i ω - gradF (β (pgcFrEvalStep 1 k i) ω)⟫) ∂P ≤ 0 := by
    intro k
    have hpair :
        ∀ i ∈ range n,
          Integrable (fun ω ↦ ⟪gradF (β k ω),
            g (pgcFrEvalStep 1 k i) i ω - gradF (β (pgcFrEvalStep 1 k i) ω)⟫) P ∧
            ∫ ω, ⟪gradF (β k ω),
              g (pgcFrEvalStep 1 k i) i ω - gradF (β (pgcFrEvalStep 1 k i) ω)⟫ ∂P = 0 :=
      fun i _ ↦ fr_eval_grad_inner_zero (n := n) (c := 1) hsmooth hG_sm hG_memLp hG_mean hG_var
        hZ_meas hZ_map hZ_indep η β₀ k k i (pgcFrEvalStep_one_eq k i).ge
    have hterm_int :
        ∀ i ∈ range n,
          Integrable (fun ω ↦ ⟪∑ m' ∈ range n, gradF (β (pgcFrEvalStep 1 k m') ω),
            g (pgcFrEvalStep 1 k i) i ω - gradF (β (pgcFrEvalStep 1 k i) ω)⟫) P := by
      intro i hi
      refine (integrable_sum_finset (range n) fun _ _ ↦ (hpair i hi).1).congr ?_
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      simp_rw [pgcFrEvalStep_one_eq]
      exact (sum_inner (range n) (fun _ ↦ gradF (β k ω))
        (g k i ω - gradF (β k ω))).symm
    refine ⟨integrable_sum_finset (range n) hterm_int, ?_⟩
    rw [integral_sum_finset (range n) hterm_int]
    refine le_of_eq (sum_eq_zero fun i hi ↦ ?_)
    have hrew :
        (fun ω ↦ ⟪∑ m' ∈ range n, gradF (β (pgcFrEvalStep 1 k m') ω),
          g (pgcFrEvalStep 1 k i) i ω - gradF (β (pgcFrEvalStep 1 k i) ω)⟫) =
          fun ω ↦ ∑ _m' ∈ range n, ⟪gradF (β k ω),
            g (pgcFrEvalStep 1 k i) i ω - gradF (β (pgcFrEvalStep 1 k i) ω)⟫ := by
      ext ω
      simp_rw [pgcFrEvalStep_one_eq]
      exact sum_inner _ _ _
    rw [hrew, integral_sum_finset (range n) fun _ _ ↦ (hpair i hi).1]
    exact sum_eq_zero fun _ _ ↦ (hpair i hi).2
  have hvar :
      ∀ k, ∀ i ∈ range n,
        ∫ ω, ‖g (pgcFrEvalStep 1 k i) i ω - gradF (β (pgcFrEvalStep 1 k i) ω)‖ ^ 2 ∂P ≤
          ξ * ∫ ω, ‖gradF (β (pgcFrEvalStep 1 k i) ω)‖ ^ 2 ∂P :=
    fun k i _ ↦ (pgcFrEval_memLp_and_var hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hZ_indep
      η β₀ k i).2.2
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
  have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have h2 : ξ ≤ (n : ℝ) ^ 2 * ξ := by nlinarith [show (1 : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith]
  have hκ_bd : (n : ℝ) + (1 + 2 * (0 : ℝ)) * ξ ≤ (n : ℝ) ^ 2 * ((n : ℝ) + ξ) := by
    nlinarith
  exact theorem_fr_general_lr_of_kappa (βStar := βStar) hn hlam hL hξ0 hγ0 hγ1 hη0 le_rfl
    hη_le hκ_bd hconv hsmooth (pgcFrTraj_zero n 1 η β₀ G Z) (pgcFrTraj_succ n 1 η β₀ G Z)
    hF_int hgrad_sq hg_sq hdiff_s_sq hδ_sq hsum_m_sq hhat_sq hcross_t hcross_δ_sum
    hcross_m_sum hvar hstale t

/-- **Theorem 1 for genuine `iIndepFun` PGC-FR trajectories (`c = 1`,
threshold learning rate `η = 1 / (n * L * (n + ξ))`):** for `0 ≤ ξ`, `pgcFrTraj n 1 η β₀ G Z`
satisfies `(∫ ω, F (β t ω) ∂P) - F βStar ≤
(1 - lam * (1 - γ) / (n * L * (n + ξ))) ^ t * (F β₀ - F βStar)`. -/
theorem theorem_fr_iIndepFun_c1 {n : ℕ} (hn : 0 < n) {lam L ξ γ η : ℝ}
    (hlam : 0 < lam) (hL : 0 < L) (hξ0 : 0 ≤ ξ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hη_eq : η = 1 / ((n : ℝ) * L * ((n : ℝ) + ξ)))
    {F : E → ℝ} {gradF : E → E} {βStar β₀ : E}
    (hconv : StrongConvexOn univ lam F) (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hmin : IsMinOn F univ βStar)
    {μ : ℕ → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
    (hG_mean : ∀ i (y : E), ∫ z, G i y z ∂(μ i) = gradF y)
    (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
    {Z : ℕ → ℕ → Ω → Ωs}
    (hZ_meas : ∀ step i, Measurable (Z step i))
    (hZ_map : ∀ step i, P.map (Z step i) = μ i)
    (hZ_indep : iIndepFun (fun p : ℕ × ℕ ↦ Z p.1 p.2) P)
    (hstale : ∀ t, ∀ i ∈ range n,
      let β := pgcFrTraj n 1 η β₀ G Z
      ∫ ω, ‖gradF (β t ω) - gradF (β (pgcFrEvalStep 1 t i) ω)‖ ^ 2 ∂P ≤
        γ * ∫ ω, ‖gradF (β t ω)‖ ^ 2 ∂P)
    (t : ℕ) :
    (∫ ω, F (pgcFrTraj n 1 η β₀ G Z t ω) ∂P) - F βStar ≤
      (1 - lam * (1 - γ) / ((n : ℝ) * L * ((n : ℝ) + ξ))) ^ t * (F β₀ - F βStar) := by
  have hη0 : 0 ≤ η := by rw [hη_eq]; positivity
  have hgen := theorem_fr_iIndepFun_c1_general_lr hn hlam hL hξ0 hγ0 hγ1 hη0 hη_eq.le
    hconv hsmooth hmin hG_sm hG_memLp hG_mean hG_var hZ_meas hZ_map hZ_indep hstale t
  have hrate :
      1 - η * lam * (1 - γ) = 1 - lam * (1 - γ) / ((n : ℝ) * L * ((n : ℝ) + ξ)) := by
    rw [hη_eq]
    ring
  rwa [hrate] at hgen

/-- **Theorem 1 for genuine `iIndepFun` PGC-FR trajectories (`c = 2`,
general learning rate):** for `2 ≤ n`, `0 ≤ ξ`, and `0 ≤ η ≤ 1 / (n * L * (n + ξ))`,
`pgcFrTraj n 2 η β₀ G Z` satisfies
`(∫ ω, F (β t ω) ∂P) - F βStar ≤ (1 - η * lam * (1 - γ)) ^ t * (F β₀ - F βStar)`. -/
theorem theorem_fr_iIndepFun_c2_general_lr {n : ℕ} (hn : 2 ≤ n) {lam L ξ γ η : ℝ}
    (hlam : 0 < lam) (hL : 0 < L) (hξ0 : 0 ≤ ξ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hη0 : 0 ≤ η)
    (hη_le : η ≤ 1 / ((n : ℝ) * L * ((n : ℝ) + ξ)))
    {F : E → ℝ} {gradF : E → E} {βStar β₀ : E}
    (hconv : StrongConvexOn univ lam F) (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hmin : IsMinOn F univ βStar)
    {μ : ℕ → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
    (hG_mean : ∀ i (y : E), ∫ z, G i y z ∂(μ i) = gradF y)
    (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
    {Z : ℕ → ℕ → Ω → Ωs}
    (hZ_meas : ∀ step i, Measurable (Z step i))
    (hZ_map : ∀ step i, P.map (Z step i) = μ i)
    (hZ_indep : iIndepFun (fun p : ℕ × ℕ ↦ Z p.1 p.2) P)
    (hstale : ∀ t, ∀ i ∈ range n,
      let β := pgcFrTraj n 2 η β₀ G Z
      ∫ ω, ‖gradF (β t ω) - gradF (β (pgcFrEvalStep 2 t i) ω)‖ ^ 2 ∂P ≤
        γ * ∫ ω, ‖gradF (β t ω)‖ ^ 2 ∂P)
    (t : ℕ) :
    (∫ ω, F (pgcFrTraj n 2 η β₀ G Z t ω) ∂P) - F βStar ≤
      (1 - η * lam * (1 - γ)) ^ t * (F β₀ - F βStar) := by
  set β := pgcFrTraj n 2 η β₀ G Z
  let g : ℕ → ℕ → Ω → E := fun step i ω ↦ G i (β step ω) (Z step i ω)
  have hβ_L2 : ∀ k, MemLp (β k) 2 P := fun k ↦
    pgcFrTraj_memLp hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hZ_indep η β₀ k
  have hm_L2 : ∀ k, MemLp (fun ω ↦ gradF (β k ω)) 2 P := fun k ↦
    memLp_grad_of_hasLipschitzGrad hsmooth (hβ_L2 k)
  have hF_sub_int : ∀ k, Integrable (fun ω ↦ F (β k ω) - F βStar) P := fun k ↦
    integrable_sub_of_hasLipschitzGrad_memLp hsmooth hmin (hβ_L2 k)
  have hF_int : ∀ k, Integrable (fun ω ↦ F (β k ω)) P := fun k ↦
    ((hF_sub_int k).add (integrable_const (F βStar))).congr
      (Filter.Eventually.of_forall fun ω ↦ sub_add_cancel _ _)
  have hgrad_sq : ∀ k, Integrable (fun ω ↦ ‖gradF (β k ω)‖ ^ 2) P := fun k ↦
    (hm_L2 k).integrable_norm_pow (by norm_num)
  have hg_L2 : ∀ k, ∀ i ∈ range n, MemLp (g (pgcFrEvalStep 2 k i) i) 2 P := fun k i _ ↦
    (pgcFrEval_memLp_and_var hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hZ_indep η β₀ k i).1
  have hg_sq : ∀ k, ∀ i ∈ range n, Integrable (fun ω ↦ ‖g (pgcFrEvalStep 2 k i) i ω‖ ^ 2) P :=
    fun k i hi ↦ (hg_L2 k i hi).integrable_norm_pow (by norm_num)
  have hdiff_s_sq :
      ∀ k, ∀ i ∈ range n,
        Integrable (fun ω ↦ ‖gradF (β k ω) - gradF (β (pgcFrEvalStep 2 k i) ω)‖ ^ 2) P :=
    fun k i _ ↦ ((hm_L2 k).sub (hm_L2 _)).integrable_norm_pow (by norm_num)
  have hδ_sq :
      ∀ k, ∀ i ∈ range n,
        Integrable (fun ω ↦
          ‖g (pgcFrEvalStep 2 k i) i ω - gradF (β (pgcFrEvalStep 2 k i) ω)‖ ^ 2) P :=
    fun k i _ ↦ (pgcFrEval_memLp_and_var hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hZ_indep
      η β₀ k i).2.1.integrable_norm_pow (by norm_num)
  have hsum_m_sq :
      ∀ k, Integrable (fun ω ↦ ‖∑ i ∈ range n, gradF (β (pgcFrEvalStep 2 k i) ω)‖ ^ 2) P :=
    fun k ↦ (memLp_sum_finset (range n) fun i _ ↦ hm_L2 _).integrable_norm_pow (by norm_num)
  have hhat_sq :
      ∀ k, Integrable
        (fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ i ∈ range n, g (pgcFrEvalStep 2 k i) i ω‖ ^ 2) P :=
    fun k ↦ ((memLp_sum_finset (range n) (hg_L2 k)).const_smul _).integrable_norm_pow
      (by norm_num)
  have hcross_term_bounds :
      ∀ k u, ∀ i ∈ range n, pgcFrEvalStep 2 k i ≤ u → u ≤ k →
        Integrable (fun ω ↦ ⟪gradF (β u ω),
          g (pgcFrEvalStep 2 k i) i ω - gradF (β (pgcFrEvalStep 2 k i) ω)⟫) P ∧
          -((1 * L * η / (n : ℝ)) *
              ∫ ω, ‖g (pgcFrEvalStep 2 k i) i ω - gradF (β (pgcFrEvalStep 2 k i) ω)‖ ^ 2 ∂P) ≤
            ∫ ω, ⟪gradF (β u ω),
              g (pgcFrEvalStep 2 k i) i ω - gradF (β (pgcFrEvalStep 2 k i) ω)⟫ ∂P ∧
          ∫ ω, ⟪gradF (β u ω),
            g (pgcFrEvalStep 2 k i) i ω - gradF (β (pgcFrEvalStep 2 k i) ω)⟫ ∂P ≤ 0 := by
    intro k u i hi _ huk
    rcases le_or_gt u (pgcFrEvalStep 2 k i) with hle | hgt
    · have h := fr_eval_grad_inner_zero (n := n) (c := 2) hsmooth hG_sm hG_memLp hG_mean hG_var
        hZ_meas hZ_map hZ_indep η β₀ k u i hle
      refine ⟨h.1, ?_, le_of_eq h.2⟩
      rw [h.2]
      have hsq : 0 ≤ ∫ ω, ‖g (pgcFrEvalStep 2 k i) i ω -
          gradF (β (pgcFrEvalStep 2 k i) ω)‖ ^ 2 ∂P :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hcoeff : 0 ≤ 1 * L * η / (n : ℝ) := by positivity
      linarith [mul_nonneg hcoeff hsq]
    · rcases pgcFrEvalStep_two_cases k i with hkt | ⟨v, hk_eq, hiv⟩
      · omega
      · subst hk_eq
        have hu_eq : u = v + 1 := by omega
        subst hu_eq
        have h := fr_c2_loo_inner_bounds hlam.le hη0 hconv hsmooth hG_sm hG_memLp hG_mean
          hG_var hZ_meas hZ_map hZ_indep β₀ v hi hiv
        dsimp only at h
        simpa only [g, β, hiv, one_mul, mul_div_assoc] using h
  have hcross_t :
      ∀ k,
        (∀ i ∈ range n,
          Integrable (fun ω ↦ ⟪gradF (β k ω),
            g (pgcFrEvalStep 2 k i) i ω - gradF (β (pgcFrEvalStep 2 k i) ω)⟫) P) ∧
          -((1 * L * η / (n : ℝ)) *
              ∑ i ∈ range n, ∫ ω,
                ‖g (pgcFrEvalStep 2 k i) i ω - gradF (β (pgcFrEvalStep 2 k i) ω)‖ ^ 2 ∂P) ≤
            ∑ i ∈ range n, ∫ ω, ⟪gradF (β k ω),
              g (pgcFrEvalStep 2 k i) i ω - gradF (β (pgcFrEvalStep 2 k i) ω)⟫ ∂P := by
    intro k
    refine ⟨fun i hi ↦ (hcross_term_bounds k k i hi (pgcFrEvalStep_le 2 k i) le_rfl).1, ?_⟩
    rw [mul_sum]
    calc -∑ i ∈ range n, (1 * L * η / (n : ℝ)) *
            ∫ ω, ‖g (pgcFrEvalStep 2 k i) i ω - gradF (β (pgcFrEvalStep 2 k i) ω)‖ ^ 2 ∂P
        = ∑ i ∈ range n, -((1 * L * η / (n : ℝ)) *
            ∫ ω, ‖g (pgcFrEvalStep 2 k i) i ω - gradF (β (pgcFrEvalStep 2 k i) ω)‖ ^ 2 ∂P) := by
          rw [sum_neg_distrib]
      _ ≤ ∑ i ∈ range n, ∫ ω, ⟪gradF (β k ω),
            g (pgcFrEvalStep 2 k i) i ω - gradF (β (pgcFrEvalStep 2 k i) ω)⟫ ∂P :=
          sum_le_sum fun i hi ↦
            (hcross_term_bounds k k i hi (pgcFrEvalStep_le 2 k i) le_rfl).2.1
  have hcross_δ_sum :
      ∀ k,
        Integrable (fun ω ↦ ∑ i ∈ range n, ∑ j ∈ (range n).erase i,
          ⟪g (pgcFrEvalStep 2 k i) i ω - gradF (β (pgcFrEvalStep 2 k i) ω),
            g (pgcFrEvalStep 2 k j) j ω - gradF (β (pgcFrEvalStep 2 k j) ω)⟫) P ∧
          ∫ ω, (∑ i ∈ range n, ∑ j ∈ (range n).erase i,
            ⟪g (pgcFrEvalStep 2 k i) i ω - gradF (β (pgcFrEvalStep 2 k i) ω),
              g (pgcFrEvalStep 2 k j) j ω - gradF (β (pgcFrEvalStep 2 k j) ω)⟫) ∂P ≤ 0 := by
    intro k
    have hpair :
        ∀ i ∈ range n, ∀ j ∈ (range n).erase i,
          Integrable (fun ω ↦
            ⟪g (pgcFrEvalStep 2 k i) i ω - gradF (β (pgcFrEvalStep 2 k i) ω),
              g (pgcFrEvalStep 2 k j) j ω - gradF (β (pgcFrEvalStep 2 k j) ω)⟫) P ∧
            ∫ ω, ⟪g (pgcFrEvalStep 2 k i) i ω - gradF (β (pgcFrEvalStep 2 k i) ω),
              g (pgcFrEvalStep 2 k j) j ω - gradF (β (pgcFrEvalStep 2 k j) ω)⟫ ∂P = 0 :=
      fun i _ j hj ↦ pgcFr_cross_delta_eq_zero hsmooth hG_sm hG_memLp hG_mean hG_var hZ_meas
        hZ_map hZ_indep η β₀ k (mem_erase.1 hj).1.symm
    refine ⟨integrable_sum_finset (range n) fun i hi ↦
      integrable_sum_finset ((range n).erase i) fun j hj ↦ (hpair i hi j hj).1, ?_⟩
    rw [integral_sum_finset (range n) fun i hi ↦
      integrable_sum_finset ((range n).erase i) fun j hj ↦ (hpair i hi j hj).1]
    refine le_of_eq (sum_eq_zero fun i hi ↦ ?_)
    rw [integral_sum_finset ((range n).erase i) fun j hj ↦ (hpair i hi j hj).1]
    exact sum_eq_zero fun j hj ↦ (hpair i hi j hj).2
  have hcross_m_sum :
      ∀ k,
        Integrable (fun ω ↦ ∑ i ∈ range n,
          ⟪∑ m' ∈ range n, gradF (β (pgcFrEvalStep 2 k m') ω),
            g (pgcFrEvalStep 2 k i) i ω - gradF (β (pgcFrEvalStep 2 k i) ω)⟫) P ∧
          ∫ ω, (∑ i ∈ range n,
            ⟪∑ m' ∈ range n, gradF (β (pgcFrEvalStep 2 k m') ω),
              g (pgcFrEvalStep 2 k i) i ω - gradF (β (pgcFrEvalStep 2 k i) ω)⟫) ∂P ≤ 0 := by
    intro k
    have hpair :
        ∀ m' ∈ range n, ∀ i ∈ range n,
          Integrable (fun ω ↦ ⟪gradF (β (pgcFrEvalStep 2 k m') ω),
            g (pgcFrEvalStep 2 k i) i ω - gradF (β (pgcFrEvalStep 2 k i) ω)⟫) P ∧
            ∫ ω, ⟪gradF (β (pgcFrEvalStep 2 k m') ω),
              g (pgcFrEvalStep 2 k i) i ω - gradF (β (pgcFrEvalStep 2 k i) ω)⟫ ∂P ≤ 0 := by
      intro m' _ i hi
      rcases le_or_gt (pgcFrEvalStep 2 k m') (pgcFrEvalStep 2 k i) with hle | hgt
      · have h := fr_eval_grad_inner_zero (n := n) (c := 2) hsmooth hG_sm hG_memLp hG_mean hG_var
          hZ_meas hZ_map hZ_indep η β₀ k (pgcFrEvalStep 2 k m') i hle
        exact ⟨h.1, le_of_eq h.2⟩
      · have h := hcross_term_bounds k (pgcFrEvalStep 2 k m') i hi hgt.le (pgcFrEvalStep_le 2 k m')
        exact ⟨h.1, h.2.2⟩
    have hterm_int :
        ∀ i ∈ range n,
          Integrable (fun ω ↦ ⟪∑ m' ∈ range n, gradF (β (pgcFrEvalStep 2 k m') ω),
            g (pgcFrEvalStep 2 k i) i ω - gradF (β (pgcFrEvalStep 2 k i) ω)⟫) P := by
      intro i hi
      refine (integrable_sum_finset (range n) fun m' hm' ↦ (hpair m' hm' i hi).1).congr ?_
      exact Filter.Eventually.of_forall fun ω ↦ by simp [sum_inner]
    refine ⟨integrable_sum_finset (range n) hterm_int, ?_⟩
    rw [integral_sum_finset (range n) hterm_int]
    refine sum_nonpos fun i hi ↦ ?_
    have hrew :
        (fun ω ↦ ⟪∑ m' ∈ range n, gradF (β (pgcFrEvalStep 2 k m') ω),
          g (pgcFrEvalStep 2 k i) i ω - gradF (β (pgcFrEvalStep 2 k i) ω)⟫) =
          fun ω ↦ ∑ m' ∈ range n, ⟪gradF (β (pgcFrEvalStep 2 k m') ω),
            g (pgcFrEvalStep 2 k i) i ω - gradF (β (pgcFrEvalStep 2 k i) ω)⟫ :=
      funext fun ω ↦ by simp [sum_inner]
    rw [hrew, integral_sum_finset (range n) fun m' hm' ↦ (hpair m' hm' i hi).1]
    exact sum_nonpos fun m' hm' ↦ (hpair m' hm' i hi).2
  have hvar :
      ∀ k, ∀ i ∈ range n,
        ∫ ω, ‖g (pgcFrEvalStep 2 k i) i ω - gradF (β (pgcFrEvalStep 2 k i) ω)‖ ^ 2 ∂P ≤
          ξ * ∫ ω, ‖gradF (β (pgcFrEvalStep 2 k i) ω)‖ ^ 2 ∂P :=
    fun k i _ ↦ (pgcFrEval_memLp_and_var hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hZ_indep
      η β₀ k i).2.2
  exact theorem_fr_general_lr (βStar := βStar) hn hlam hL hξ0 hγ0 hγ1 hη0 hη_le
    hconv hsmooth (pgcFrTraj_zero n 2 η β₀ G Z) (pgcFrTraj_succ n 2 η β₀ G Z)
    hF_int hgrad_sq hg_sq hdiff_s_sq hδ_sq hsum_m_sq hhat_sq hcross_t hcross_δ_sum
    hcross_m_sum hvar hstale t

/-- **Theorem 1 for genuine `iIndepFun` PGC-FR trajectories (`c = 2`,
threshold learning rate `η = 1 / (n * L * (n + ξ))`):** for `2 ≤ n` and `0 ≤ ξ`,
`pgcFrTraj n 2 η β₀ G Z` satisfies
`(∫ ω, F (β t ω) ∂P) - F βStar ≤ (1 - lam * (1 - γ) / (n * L * (n + ξ))) ^ t * (F β₀ - F βStar)`.
-/
theorem theorem_fr_iIndepFun_c2 {n : ℕ} (hn : 2 ≤ n) {lam L ξ γ η : ℝ}
    (hlam : 0 < lam) (hL : 0 < L) (hξ0 : 0 ≤ ξ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hη_eq : η = 1 / ((n : ℝ) * L * ((n : ℝ) + ξ)))
    {F : E → ℝ} {gradF : E → E} {βStar β₀ : E}
    (hconv : StrongConvexOn univ lam F) (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hmin : IsMinOn F univ βStar)
    {μ : ℕ → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
    (hG_mean : ∀ i (y : E), ∫ z, G i y z ∂(μ i) = gradF y)
    (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
    {Z : ℕ → ℕ → Ω → Ωs}
    (hZ_meas : ∀ step i, Measurable (Z step i))
    (hZ_map : ∀ step i, P.map (Z step i) = μ i)
    (hZ_indep : iIndepFun (fun p : ℕ × ℕ ↦ Z p.1 p.2) P)
    (hstale : ∀ t, ∀ i ∈ range n,
      let β := pgcFrTraj n 2 η β₀ G Z
      ∫ ω, ‖gradF (β t ω) - gradF (β (pgcFrEvalStep 2 t i) ω)‖ ^ 2 ∂P ≤
        γ * ∫ ω, ‖gradF (β t ω)‖ ^ 2 ∂P)
    (t : ℕ) :
    (∫ ω, F (pgcFrTraj n 2 η β₀ G Z t ω) ∂P) - F βStar ≤
      (1 - lam * (1 - γ) / ((n : ℝ) * L * ((n : ℝ) + ξ))) ^ t * (F β₀ - F βStar) := by
  have hη0 : 0 ≤ η := by rw [hη_eq]; positivity
  have hgen := theorem_fr_iIndepFun_c2_general_lr hn hlam hL hξ0 hγ0 hγ1 hη0 hη_eq.le
    hconv hsmooth hmin hG_sm hG_memLp hG_mean hG_var hZ_meas hZ_map hZ_indep hstale t
  have hrate :
      1 - η * lam * (1 - γ) = 1 - lam * (1 - γ) / ((n : ℝ) * L * ((n : ℝ) + ξ)) := by
    rw [hη_eq]
    ring
  rwa [hrate] at hgen

end PGCFRMainResults

end Papers.arxiv_2607_20739
