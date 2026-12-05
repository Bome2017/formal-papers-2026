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
public import Papers.arxiv_2607_20739.FractionalRepetitionTrajectories

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pipelined Gradient Coding with Fractional Repetition: General `c ≤ n` Convergence

Proves unconditional geometric convergence of genuine `ProbabilityTheory.iIndepFun` PGC-FR
trajectories (`pgcFrTraj`) for all `2 ≤ n` and `1 ≤ c ≤ n` (as well as all `0 < n`, `0 < c`,
`c ∣ n`, and decoded worker-representative trajectories) without `[SecondCountableTopology E]`.

## Main declarations

* `Papers.arxiv_2607_20739.pgcFrDecodedTraj`: decoded PGC-FR trajectory driven by group
  representatives `w t j` from non-straggling subsets `J t`.
* `Papers.arxiv_2607_20739.theorem_fr_iIndepFun_general_lr`: unconditional Theorem 1 bound for
  `pgcFrTraj` for all `2 ≤ n`, `1 ≤ c ≤ n`, and `0 ≤ η ≤ 1 / (n * L * (n + ξ))`.
* `Papers.arxiv_2607_20739.theorem_fr_iIndepFun_general`: unconditional Theorem 1 bound at the
  threshold step size `η = 1 / (n * L * (n + ξ))`.
* `Papers.arxiv_2607_20739.theorem_fr_iIndepFun_div_general_lr`,
  `Papers.arxiv_2607_20739.theorem_fr_iIndepFun_div`: unconditional Theorem 1 bounds for all
  `0 < n`, `0 < c`, `c ∣ n`.
* `Papers.arxiv_2607_20739.theorem_fr_iIndepFun_decoded_div`: unconditional Theorem 1 bound for
  decoded group-representative PGC-FR trajectories with `n = m * c` (`0 < m`, `0 < c`).

## Source correspondence

From `preprint.tex` (`arXiv:2607.20739v1`):

* Section IV-A & Section IV-B (,
  Appendix C ): extends the `c = 1, 2` `iIndepFun` convergence proofs of
  `FractionalRepetitionTrajectories.lean` to arbitrary pipeline depth `1 ≤ c ≤ n` (`2 ≤ n`) and
  all divisible `0 < n, 0 < c, c ∣ n` via `S_t`-zeroed leave-one-out trajectories and $L^2$
  stability.
-/

public section

namespace Papers.arxiv_2607_20739

open Finset MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

/-! ### Decoded Representative Trajectory -/

section PGCFRDecodedTraj

variable {Ω Ωs E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Recursive decoded PGC-FR trajectory driven by non-straggling group representatives
`w t j` (`j < m`) at each step `t` when `n = m * c`. -/
noncomputable def pgcFrDecodedTraj (m c : ℕ) (η : ℝ) (β₀ : E) (G : ℕ → E → Ωs → E)
    (Z : ℕ → ℕ → Ω → Ωs) (w : ℕ → ℕ → ℕ) : ℕ → Ω → E
  | 0, _ => β₀
  | t + 1, ω =>
      pgcFrDecodedTraj m c η β₀ G Z w t ω -
        η • (((m * c : ℕ) : ℝ)⁻¹ • ∑ j ∈ range m,
          pgcFrWorkerGrad c t
            (fun step i ↦
              if _h : step ≤ t then
                G i (pgcFrDecodedTraj m c η β₀ G Z w step ω) (Z step i ω)
              else 0)
            (w t j))
termination_by t => t

@[simp, grind =]
theorem pgcFrDecodedTraj_zero (m c : ℕ) (η : ℝ) (β₀ : E) (G : ℕ → E → Ωs → E)
    (Z : ℕ → ℕ → Ω → Ωs) (w : ℕ → ℕ → ℕ) (ω : Ω) :
    pgcFrDecodedTraj m c η β₀ G Z w 0 ω = β₀ := by
  rw [pgcFrDecodedTraj]

omit [InnerProductSpace ℝ E] in
private lemma pgcFrWorkerGrad_congr {c t : ℕ} {g₁ g₂ : ℕ → ℕ → E}
    (hg : ∀ step ≤ t, ∀ i, g₁ step i = g₂ step i) (j : ℕ) :
    pgcFrWorkerGrad c t g₁ j = pgcFrWorkerGrad c t g₂ j := by
  simp only [pgcFrWorkerGrad_def]
  refine sum_congr rfl fun l _ ↦ ?_
  exact hg (t - l) (Nat.sub_le t l) _

theorem pgcFrDecodedTraj_succ (m c : ℕ) (η : ℝ) (β₀ : E) (G : ℕ → E → Ωs → E)
    (Z : ℕ → ℕ → Ω → Ωs) (w : ℕ → ℕ → ℕ) (t : ℕ) (ω : Ω) :
    pgcFrDecodedTraj m c η β₀ G Z w (t + 1) ω =
      pgcFrDecodedTraj m c η β₀ G Z w t ω -
        η • (((m * c : ℕ) : ℝ)⁻¹ • ∑ j ∈ range m,
          pgcFrWorkerGrad c t
            (fun step i ↦ G i (pgcFrDecodedTraj m c η β₀ G Z w step ω) (Z step i ω))
            (w t j)) := by
  rw [pgcFrDecodedTraj]
  congr 3
  refine sum_congr rfl fun j _ ↦ ?_
  refine pgcFrWorkerGrad_congr (fun step hstep i ↦ ?_) (w t j)
  simp [hstep]

/-- Pointwise equivalence between the decoded trajectory `pgcFrDecodedTraj` and `pgcFrTraj`
under valid group-representative selections `w` (`frGroup c (w t j) = j` for `j < m`). -/
theorem pgcFrDecodedTraj_eq_pgcFrTraj {m c : ℕ} (hc : 0 < c) (η : ℝ) (β₀ : E)
    (G : ℕ → E → Ωs → E) (Z : ℕ → ℕ → Ω → Ωs) (w : ℕ → ℕ → ℕ)
    (hw : ∀ t, ∀ j < m, frGroup c (w t j) = j) (t : ℕ) (ω : Ω) :
    pgcFrDecodedTraj m c η β₀ G Z w t ω = pgcFrTraj (m * c) c η β₀ G Z t ω := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero => simp
    | succ u =>
      rw [pgcFrDecodedTraj_succ, ih u (Nat.lt_succ_self u)]
      have hsum :
          ∑ j ∈ range m,
              pgcFrWorkerGrad c u
                (fun step i ↦ G i (pgcFrDecodedTraj m c η β₀ G Z w step ω) (Z step i ω))
                (w u j) =
            ∑ j ∈ range m,
              pgcFrWorkerGrad c u
                (fun step i ↦ G i (pgcFrTraj (m * c) c η β₀ G Z step ω) (Z step i ω))
                (w u j) := by
        refine sum_congr rfl fun j _ ↦ ?_
        refine pgcFrWorkerGrad_congr (fun step hstep i ↦ ?_) (w u j)
        rw [ih step (Nat.lt_succ_of_le hstep)]
      rw [hsum, ← pgcFrTraj_succ_eq_decode hc η β₀ G Z u ω (w u) (hw u)]

end PGCFRDecodedTraj

/-! ### $S_t$-Zeroed Leave-One-Out Trajectory and Active Closure -/

section PGCFRZeroTrajectory

variable {Ω Ωs E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace Ωs] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]

private abbrev frPrefixGen (t : ℕ) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ | p.1 < t}

private lemma frPrefixGen_mono {s t : ℕ} (hst : s ≤ t) : frPrefixGen s ⊆ frPrefixGen t :=
  fun _ hp ↦ lt_of_lt_of_le hp hst

private lemma pair_not_mem_frPrefixGen (t i : ℕ) : (t, i) ∉ frPrefixGen t :=
  Nat.lt_irrefl t

omit [IsProbabilityMeasure P] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] in
private lemma memLp_sum_finsetGen {ι : Type*} (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_L2 : MemLp (f a) 2 P := hf a (mem_insert_self a s)
    have hs_L2 : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P :=
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)
    have hrew : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω :=
      funext fun _ ↦ sum_insert ha
    rw [hrew]
    exact ha_L2.add hs_L2

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] in
/-- Auxiliary trajectory obtained from `pgcFrTraj` by zeroing out all partition oracle noises at
the step-`t` evaluation pairs `(pgcFrEvalStep c t i, i)` (replacing `G i ... (Z s i ω)` by
`gradF ...` whenever `s = pgcFrEvalStep c t i`). -/
private noncomputable def pgcFrZeroTraj (n c t : ℕ) (η : ℝ) (β₀ : E) (gradF : E → E)
    (G : ℕ → E → Ωs → E) (Z : ℕ → ℕ → Ω → Ωs) : ℕ → Ω → E
  | 0, _ => β₀
  | u + 1, ω =>
      pgcFrZeroTraj n c t η β₀ gradF G Z u ω -
        η • ((n : ℝ)⁻¹ • ∑ i ∈ range n,
          let s := pgcFrEvalStep c u i
          if s = pgcFrEvalStep c t i then gradF (pgcFrZeroTraj n c t η β₀ gradF G Z s ω)
          else G i (pgcFrZeroTraj n c t η β₀ gradF G Z s ω) (Z s i ω))
termination_by u => u
decreasing_by
  all_goals first | decreasing_trivial | exact Nat.lt_succ_of_le (pgcFrEvalStep_le c u i)

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] [MeasurableSpace Ωs] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] in
private lemma pgcFrZeroTraj_zero (n c t : ℕ) (η : ℝ) (β₀ : E) (gradF : E → E)
    (G : ℕ → E → Ωs → E) (Z : ℕ → ℕ → Ω → Ωs) (ω : Ω) :
    pgcFrZeroTraj n c t η β₀ gradF G Z 0 ω = β₀ := by
  rw [pgcFrZeroTraj]

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] [MeasurableSpace Ωs] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] in
private lemma pgcFrZeroTraj_succ (n c t : ℕ) (η : ℝ) (β₀ : E) (gradF : E → E)
    (G : ℕ → E → Ωs → E) (Z : ℕ → ℕ → Ω → Ωs) (u : ℕ) (ω : Ω) :
    pgcFrZeroTraj n c t η β₀ gradF G Z (u + 1) ω =
      pgcFrZeroTraj n c t η β₀ gradF G Z u ω -
        η • ((n : ℝ)⁻¹ • ∑ i ∈ range n,
          let s := pgcFrEvalStep c u i
          if s = pgcFrEvalStep c t i then gradF (pgcFrZeroTraj n c t η β₀ gradF G Z s ω)
          else G i (pgcFrZeroTraj n c t η β₀ gradF G Z s ω) (Z s i ω)) := by
  rw [pgcFrZeroTraj]

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] [CompleteSpace E] in
private lemma pgcFrZeroTraj_stronglyMeasurable_factor {n c t : ℕ} (η : ℝ) (β₀ : E)
    {gradF : E → E} (hgrad_cont : Continuous gradF)
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (Z : ℕ → ℕ → Ω → Ωs) (u : ℕ) :
    StronglyMeasurable[TauCeti.Probability.blockSigma (fun p : ℕ × ℕ ↦ Z p.1 p.2)
      (frPrefixGen u \ {p : ℕ × ℕ | p.1 = pgcFrEvalStep c t p.2})]
      (pgcFrZeroTraj n c t η β₀ gradF G Z u) := by
  let Zp : ℕ × ℕ → Ω → Ωs := fun p ↦ Z p.1 p.2
  let ex : Set (ℕ × ℕ) := {p : ℕ × ℕ | p.1 = pgcFrEvalStep c t p.2}
  change StronglyMeasurable[TauCeti.Probability.blockSigma Zp (frPrefixGen u \ ex)]
    (pgcFrZeroTraj n c t η β₀ gradF G Z u)
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    cases u with
    | zero =>
      have hzero : pgcFrZeroTraj n c t η β₀ gradF G Z 0 = fun _ ↦ β₀ :=
        funext (pgcFrZeroTraj_zero n c t η β₀ gradF G Z)
      rw [hzero]
      exact stronglyMeasurable_const
    | succ v =>
      let mS := TauCeti.Probability.blockSigma Zp (frPrefixGen (v + 1) \ ex)
      let stepTerm : ℕ → Ω → E := fun i ω ↦
        let s := pgcFrEvalStep c v i
        if s = pgcFrEvalStep c t i then gradF (pgcFrZeroTraj n c t η β₀ gradF G Z s ω)
        else G i (pgcFrZeroTraj n c t η β₀ gradF G Z s ω) (Z s i ω)
      have hv_sm : StronglyMeasurable[mS] (pgcFrZeroTraj n c t η β₀ gradF G Z v) :=
        (ih v (Nat.lt_succ_self v)).mono
          (TauCeti.Probability.blockSigma_mono
            (Set.sdiff_subset_sdiff_left (frPrefixGen_mono (Nat.le_succ v))))
      have hterm_sm : ∀ i ∈ range n, StronglyMeasurable[mS] (stepTerm i) := by
        intro i _
        set s := pgcFrEvalStep c v i
        have hs_lt : s < v + 1 := Nat.lt_succ_of_le (pgcFrEvalStep_le c v i)
        have hβs_sm : StronglyMeasurable[mS] (pgcFrZeroTraj n c t η β₀ gradF G Z s) :=
          (ih s hs_lt).mono
            (TauCeti.Probability.blockSigma_mono
              (Set.sdiff_subset_sdiff_left (frPrefixGen_mono hs_lt.le)))
        by_cases hst : s = pgcFrEvalStep c t i
        · have hg_sm := hgrad_cont.comp_stronglyMeasurable hβs_sm
          dsimp only [stepTerm]
          split_ifs with hst'
          · exact hg_sm
          · exact absurd hst hst'
        · dsimp only [stepTerm]
          split_ifs with hst'
          · exact absurd hst' hst
          · have hZ_meas : Measurable[mS] (Z s i) :=
              TauCeti.Probability.measurable_blockSigma_of_mem (Z := Zp) (i := (s, i))
                ⟨hs_lt, hst⟩
            exact (hG_sm i).comp_measurable (hβs_sm.measurable.prodMk hZ_meas)
      have hsum_sm : StronglyMeasurable[mS] (fun ω ↦ ∑ i ∈ range n, stepTerm i ω) :=
        Finset.stronglyMeasurable_fun_sum (m := mS) (f := stepTerm) (range n) hterm_sm
      have hrew :
          pgcFrZeroTraj n c t η β₀ gradF G Z (v + 1) =
            fun ω ↦ pgcFrZeroTraj n c t η β₀ gradF G Z v ω -
              η • ((n : ℝ)⁻¹ • ∑ i ∈ range n, stepTerm i ω) :=
        funext (pgcFrZeroTraj_succ n c t η β₀ gradF G Z v)
      rw [hrew]
      exact hv_sm.sub ((hsum_sm.const_smul _).const_smul _)

omit [CompleteSpace E] in
private lemma pgcFrZeroTraj_memLp {n c t : ℕ} {L ξ : ℝ} {F : E → ℝ} {gradF : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {μ : ℕ → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
    (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
    {Z : ℕ → ℕ → Ω → Ωs}
    (hZ_meas : ∀ step i, Measurable (Z step i))
    (hZ_map : ∀ step i, P.map (Z step i) = μ i)
    (hZ_indep : iIndepFun (fun p : ℕ × ℕ ↦ Z p.1 p.2) P)
    (η : ℝ) (β₀ : E) (u : ℕ) :
    MemLp (pgcFrZeroTraj n c t η β₀ gradF G Z u) 2 P := by
  let Zp : ℕ × ℕ → Ω → Ωs := fun p ↦ Z p.1 p.2
  have hZp_meas : ∀ p : ℕ × ℕ, Measurable (Zp p) := fun p ↦ hZ_meas p.1 p.2
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    cases u with
    | zero =>
      have hzero : pgcFrZeroTraj n c t η β₀ gradF G Z 0 = fun _ ↦ β₀ :=
        funext (pgcFrZeroTraj_zero n c t η β₀ gradF G Z)
      rw [hzero]
      exact memLp_const β₀
    | succ v =>
      have hv_L2 : MemLp (pgcFrZeroTraj n c t η β₀ gradF G Z v) 2 P :=
        ih v (Nat.lt_succ_self v)
      have hterm_L2 :
          ∀ i ∈ range n,
            MemLp (fun ω ↦
              let s := pgcFrEvalStep c v i
              if s = pgcFrEvalStep c t i then
                gradF (pgcFrZeroTraj n c t η β₀ gradF G Z s ω)
              else G i (pgcFrZeroTraj n c t η β₀ gradF G Z s ω) (Z s i ω)) 2 P := by
        intro i _
        set s := pgcFrEvalStep c v i
        have hs_lt : s < v + 1 := Nat.lt_succ_of_le (pgcFrEvalStep_le c v i)
        have hβs_L2 : MemLp (pgcFrZeroTraj n c t η β₀ gradF G Z s) 2 P := ih s hs_lt
        have hgrad_L2 : MemLp (fun ω ↦ gradF (pgcFrZeroTraj n c t η β₀ gradF G Z s ω)) 2 P :=
          memLp_grad_of_hasLipschitzGrad hsmooth hβs_L2
        by_cases hst : s = pgcFrEvalStep c t i
        · simpa only [hst, ↓reduceIte] using hgrad_L2
        · simp only [hst, ↓reduceIte]
          have hβs_sm_fac :=
            pgcFrZeroTraj_stronglyMeasurable_factor (n := n) (c := c) (t := t) η β₀
              hsmooth.continuous_grad hG_sm Z s
          have hβs_sm : StronglyMeasurable (pgcFrZeroTraj n c t η β₀ gradF G Z s) :=
            hβs_sm_fac.mono (TauCeti.Probability.blockSigma_le _ fun p _ ↦ hZp_meas p)
          have hnot : (s, i) ∉ frPrefixGen s \ {p : ℕ × ℕ | p.1 = pgcFrEvalStep c t p.2} :=
            fun h ↦ pair_not_mem_frPrefixGen s i h.1
          have hind : IndepFun (pgcFrZeroTraj n c t η β₀ gradF G Z s) (Z s i) P :=
            indepFun_blockSigma_singleton hZ_indep hZp_meas hnot hβs_sm_fac.measurable
          exact (memLp_and_var_oracle_noise (hG_sm i) hsmooth.continuous_grad (hG_memLp i)
            (hG_var i) hβs_sm hgrad_L2 (hZ_meas s i) (hZ_map s i) hind).1
      have hsum_L2 := memLp_sum_finsetGen (range n) hterm_L2
      have hrew :
          pgcFrZeroTraj n c t η β₀ gradF G Z (v + 1) =
            fun ω ↦ pgcFrZeroTraj n c t η β₀ gradF G Z v ω -
              η • ((n : ℝ)⁻¹ • ∑ i ∈ range n,
                let s := pgcFrEvalStep c v i
                if s = pgcFrEvalStep c t i then
                  gradF (pgcFrZeroTraj n c t η β₀ gradF G Z s ω)
                else G i (pgcFrZeroTraj n c t η β₀ gradF G Z s ω) (Z s i ω)) :=
        funext (pgcFrZeroTraj_succ n c t η β₀ gradF G Z v)
      rw [hrew]
      exact hv_L2.sub ((hsum_L2.const_smul _).const_smul _)

private lemma fr_zero_grad_inner_zero {n c : ℕ} {L ξ : ℝ} {F : E → ℝ} {gradF : E → E}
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
    (η : ℝ) (β₀ : E) (t u k : ℕ) :
    let β := pgcFrTraj n c η β₀ G Z
    let β_zero := pgcFrZeroTraj n c t η β₀ gradF G Z
    let sk := pgcFrEvalStep c t k
    let δ : Ω → E := fun ω ↦ G k (β sk ω) (Z sk k ω) - gradF (β sk ω)
    Integrable (fun ω ↦ ⟪gradF (β_zero u ω), δ ω⟫) P ∧
      ∫ ω, ⟪gradF (β_zero u ω), δ ω⟫ ∂P = 0 := by
  dsimp only
  set β := pgcFrTraj n c η β₀ G Z
  set β_zero := pgcFrZeroTraj n c t η β₀ gradF G Z
  set sk := pgcFrEvalStep c t k
  let δ : Ω → E := fun ω ↦ G k (β sk ω) (Z sk k ω) - gradF (β sk ω)
  let Zp : ℕ × ℕ → Ω → Ωs := fun p ↦ Z p.1 p.2
  have hZp_meas : ∀ p : ℕ × ℕ, Measurable (Zp p) := fun p ↦ hZ_meas p.1 p.2
  have hβu_L2 : MemLp (β_zero u) 2 P :=
    pgcFrZeroTraj_memLp hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hZ_indep η β₀ u
  have hgu_L2 : MemLp (fun ω ↦ gradF (β_zero u ω)) 2 P :=
    memLp_grad_of_hasLipschitzGrad hsmooth hβu_L2
  have hδ_L2 : MemLp δ 2 P :=
    (pgcFrEval_memLp_and_var hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hZ_indep η β₀ t k).2.1
  refine ⟨integrable_inner_of_memLp hgu_L2 hδ_L2, ?_⟩
  let ex : Set (ℕ × ℕ) := {p : ℕ × ℕ | p.1 = pgcFrEvalStep c t p.2}
  let T : Set (ℕ × ℕ) := (frPrefixGen u \ ex) ∪ frPrefixGen sk
  have hnot : (sk, k) ∉ T := by
    rintro (h1 | h2)
    · exact h1.2 rfl
    · exact pair_not_mem_frPrefixGen sk k h2
  have hβu_sm_T : StronglyMeasurable[TauCeti.Probability.blockSigma Zp T] (β_zero u) :=
    (pgcFrZeroTraj_stronglyMeasurable_factor η β₀ hsmooth.continuous_grad hG_sm Z u).mono
      (TauCeti.Probability.blockSigma_mono Set.subset_union_left)
  have hgu_sm_T :
      StronglyMeasurable[TauCeti.Probability.blockSigma Zp T] (fun ω ↦ gradF (β_zero u ω)) :=
    hsmooth.continuous_grad.comp_stronglyMeasurable hβu_sm_T
  have hβs_sm_T : StronglyMeasurable[TauCeti.Probability.blockSigma Zp T] (β sk) :=
    (pgcFrTraj_stronglyMeasurable_factor η β₀ hG_sm Z sk).mono
      (TauCeti.Probability.blockSigma_mono Set.subset_union_right)
  have hind : IndepFun (fun ω ↦ (gradF (β_zero u ω), β sk ω)) (Z sk k) P :=
    indepFun_blockSigma_singleton hZ_indep hZp_meas hnot
      (hgu_sm_T.measurable.prodMk hβs_sm_T.measurable)
  have hgu_sm : StronglyMeasurable (fun ω ↦ gradF (β_zero u ω)) :=
    hgu_sm_T.mono (TauCeti.Probability.blockSigma_le _ fun p _ ↦ hZp_meas p)
  have hβs_sm : StronglyMeasurable (β sk) :=
    hβs_sm_T.mono (TauCeti.Probability.blockSigma_le _ fun p _ ↦ hZp_meas p)
  exact integral_inner_oracle_noise_zero (hG_sm k) hsmooth.continuous_grad (hG_memLp k)
    (hG_mean k) hgu_sm hβs_sm hgu_L2 hδ_L2 (hZ_meas sk k) (hZ_map sk k) hind

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] [MeasurableSpace Ωs] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] in
private lemma pgcFrZeroTraj_eq_pgcFrTraj_le {n c t : ℕ} (hc : 0 < c) (η : ℝ) (β₀ : E)
    (gradF : E → E) (G : ℕ → E → Ωs → E) (Z : ℕ → ℕ → Ω → Ωs)
    {v : ℕ} (hv : v ≤ t - (c - 1)) (ω : Ω) :
    pgcFrZeroTraj n c t η β₀ gradF G Z v ω = pgcFrTraj n c η β₀ G Z v ω := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    cases v with
    | zero =>
      rw [pgcFrZeroTraj_zero, pgcFrTraj_zero]
    | succ u =>
      have hu_le : u ≤ t - (c - 1) := Nat.le_of_succ_le hv
      rw [pgcFrZeroTraj_succ, pgcFrTraj_succ, ih u (Nat.lt_succ_self u) hu_le]
      congr 3
      refine sum_congr rfl fun i _ ↦ ?_
      set s := pgcFrEvalStep c u i
      have hs_le : s ≤ u := pgcFrEvalStep_le c u i
      have hs_lt_sub : s < t - (c - 1) := Nat.lt_of_le_of_lt hs_le hv
      have hge := pgcFrEvalStep_ge_sub hc t i
      have hne : s ≠ pgcFrEvalStep c t i := by omega
      simp only [hne, ↓reduceIte]
      rw [ih s (Nat.lt_succ_of_le hs_le) hs_lt_sub.le]

private lemma pgcSlot_emod_eq {c : ℕ} (hc : 0 < c) (t l : ℕ) :
    ((pgcSlot c t l : ℕ) : ℤ) % (c : ℤ) = ((t : ℤ) - 1 - (l : ℤ)) % (c : ℤ) := by
  rw [pgcSlot_def]
  have hc_pos : (0 : ℤ) < (c : ℤ) := Int.natCast_pos.2 hc
  have hnonneg : 0 ≤ ((t : ℤ) - 1 - (l : ℤ)) % (c : ℤ) := Int.emod_nonneg _ hc_pos.ne'
  rw [Int.toNat_of_nonneg hnonneg, Int.emod_emod]

private lemma pgcSlot_lt_gen {c : ℕ} (hc : 0 < c) (t l : ℕ) : pgcSlot c t l < c := by
  rw [pgcSlot_def]
  have hc_pos : (0 : ℤ) < (c : ℤ) := Int.natCast_pos.2 hc
  have hnonneg : 0 ≤ ((t : ℤ) - 1 - (l : ℤ)) % (c : ℤ) := Int.emod_nonneg _ hc_pos.ne'
  have hlt : ((t : ℤ) - 1 - (l : ℤ)) % (c : ℤ) < (c : ℤ) := Int.emod_lt_of_pos _ hc_pos
  omega

private lemma pgcFrEvalStep_active_closure {c t u i : ℕ} (hc : 1 ≤ c)
    (hu_ge : t - (c - 1) ≤ u) (hu_lt : u < t) :
    let v := pgcFrEvalStep c u i
    v = pgcFrEvalStep c t i ∨ v < t - (c - 1) ∨ (v = 0 ∧ t - (c - 1) = 0) := by
  dsimp only
  set d : ℕ := pgcSlot c t (i % c)
  set d' : ℕ := pgcSlot c u (i % c)
  have hd_lt : d < c := pgcSlot_lt_gen hc t (i % c)
  have hd'_lt : d' < c := pgcSlot_lt_gen hc u (i % c)
  have hmod_t : (d : ℤ) % (c : ℤ) = ((t : ℤ) - 1 - ((i % c : ℕ) : ℤ)) % (c : ℤ) :=
    pgcSlot_emod_eq hc t (i % c)
  have hmod_u : (d' : ℤ) % (c : ℤ) = ((u : ℤ) - 1 - ((i % c : ℕ) : ℤ)) % (c : ℤ) :=
    pgcSlot_emod_eq hc u (i % c)
  have hzero_mod : (((t : ℤ) - (d : ℤ)) - ((u : ℤ) - (d' : ℤ))) % (c : ℤ) = 0 := by
    have hdiff :
        ((t : ℤ) - (d : ℤ)) - ((u : ℤ) - (d' : ℤ)) =
          ((t : ℤ) - 1 - ((i % c : ℕ) : ℤ) - (d : ℤ)) -
            ((u : ℤ) - 1 - ((i % c : ℕ) : ℤ) - (d' : ℤ)) := by
      ring
    rw [hdiff, Int.sub_emod]
    have h1 : (((t : ℤ) - 1 - ((i % c : ℕ) : ℤ)) - (d : ℤ)) % (c : ℤ) = 0 := by
      rw [Int.sub_emod, ← hmod_t, sub_self, Int.zero_emod]
    have h2 : (((u : ℤ) - 1 - ((i % c : ℕ) : ℤ)) - (d' : ℤ)) % (c : ℤ) = 0 := by
      rw [Int.sub_emod, ← hmod_u, sub_self, Int.zero_emod]
    rw [h1, h2]
    simp
  rcases Int.dvd_of_emod_eq_zero hzero_mod with ⟨k, hk⟩
  have hk_cases : k = 0 ∨ k = 1 := by
    have hlt_c : -((c : ℤ)) < (c : ℤ) * k := by omega
    have hgt_c : (c : ℤ) * k < 2 * (c : ℤ) := by omega
    have hk_gt : -1 < k := by nlinarith
    have hk_lt : k < 2 := by nlinarith
    omega
  rw [pgcFrEvalStep_def, pgcFrEvalStep_def]
  change u - d' = t - d ∨ u - d' < t - (c - 1) ∨ (u - d' = 0 ∧ t - (c - 1) = 0)
  rcases hk_cases with rfl | rfl
  · left
    omega
  · right
    omega

end PGCFRZeroTrajectory

/-! ### $L^2$ Stability Between `pgcFrTraj` and `pgcFrZeroTraj` -/

section PGCFRL2Stability

variable {Ω Ωs E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace Ωs] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]

private lemma fr_sum_delta_l2Norm_eq_and_le {n c : ℕ} {L ξ : ℝ} {F : E → ℝ} {gradF : E → E}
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
    (η : ℝ) (β₀ : E) (t : ℕ) {A : Finset ℕ} (hA : A ⊆ range n) :
    let β := pgcFrTraj n c η β₀ G Z
    let s := pgcFrEvalStep c t
    let δ : ℕ → Ω → E := fun i ω ↦ G i (β (s i) ω) (Z (s i) i ω) - gradF (β (s i) ω)
    let R : ℝ := Real.sqrt (∑ i ∈ range n, ∫ ω, ‖δ i ω‖ ^ 2 ∂P)
    ∫ ω, ‖∑ i ∈ A, δ i ω‖ ^ 2 ∂P = ∑ i ∈ A, ∫ ω, ‖δ i ω‖ ^ 2 ∂P ∧
      l2Norm P (fun ω ↦ ∑ i ∈ A, δ i ω) ≤ R := by
  dsimp only
  set β := pgcFrTraj n c η β₀ G Z
  set s := pgcFrEvalStep c t
  let δ : ℕ → Ω → E := fun i ω ↦ G i (β (s i) ω) (Z (s i) i ω) - gradF (β (s i) ω)
  let R : ℝ := Real.sqrt (∑ i ∈ range n, ∫ ω, ‖δ i ω‖ ^ 2 ∂P)
  have hδ_L2 : ∀ i, MemLp (δ i) 2 P := fun i ↦
    (pgcFrEval_memLp_and_var hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hZ_indep η β₀ t i).2.1
  have hδ_sq : ∀ i ∈ A, Integrable (fun ω ↦ ‖δ i ω‖ ^ 2) P :=
    fun i _ ↦ (hδ_L2 i).integrable_norm_pow (by norm_num)
  have hcross_pair :
      ∀ i ∈ A, ∀ j ∈ A.erase i,
        Integrable (fun ω ↦ ⟪δ i ω, δ j ω⟫) P ∧ ∫ ω, ⟪δ i ω, δ j ω⟫ ∂P = 0 := by
    intro i _ j hj
    exact pgcFr_cross_delta_eq_zero hsmooth hG_sm hG_memLp hG_mean hG_var hZ_meas hZ_map
      hZ_indep η β₀ t (mem_erase.1 hj).1.symm
  have hcross_int :
      Integrable (fun ω ↦ ∑ i ∈ A, ∑ j ∈ A.erase i, ⟪δ i ω, δ j ω⟫) P :=
    integrable_sum_finset A fun i hi ↦
      integrable_sum_finset (A.erase i) fun j hj ↦ (hcross_pair i hi j hj).1
  have hcross_zero :
      ∫ ω, (∑ i ∈ A, ∑ j ∈ A.erase i, ⟪δ i ω, δ j ω⟫) ∂P = 0 := by
    rw [integral_sum_finset A fun i hi ↦
      integrable_sum_finset (A.erase i) fun j hj ↦ (hcross_pair i hi j hj).1]
    refine sum_eq_zero fun i hi ↦ ?_
    rw [integral_sum_finset (A.erase i) fun j hj ↦ (hcross_pair i hi j hj).1]
    exact sum_eq_zero fun j hj ↦ (hcross_pair i hi j hj).2
  have hrew :
      (fun ω ↦ ‖∑ i ∈ A, δ i ω‖ ^ 2) =
        fun ω ↦ (∑ i ∈ A, ‖δ i ω‖ ^ 2) + ∑ i ∈ A, ∑ j ∈ A.erase i, ⟪δ i ω, δ j ω⟫ := by
    ext ω
    have hdec := norm_sum_sq_add_cross_decomp A (fun i ↦ δ i ω) (fun _ ↦ (0 : E))
    simp only [sub_zero, sum_const_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add, inner_zero_left, mul_zero, add_zero] at hdec
    exact hdec
  have hint_eq : ∫ ω, ‖∑ i ∈ A, δ i ω‖ ^ 2 ∂P = ∑ i ∈ A, ∫ ω, ‖δ i ω‖ ^ 2 ∂P := by
    rw [hrew, integral_add (integrable_sum_finset A hδ_sq) hcross_int,
      integral_sum_finset A hδ_sq, hcross_zero, add_zero]
  refine ⟨hint_eq, ?_⟩
  rw [l2Norm_def, hint_eq]
  refine Real.sqrt_le_sqrt ?_
  exact sum_le_sum_of_subset_of_nonneg hA fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

private lemma fr_zero_l2Norm_diff_le {n c : ℕ} (hn : 0 < n) (hc : 1 ≤ c) {L ξ η : ℝ}
    (hη : 0 ≤ η) {F : E → ℝ} {gradF : E → E}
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
    (β₀ : E) (t m : ℕ) (hm : t - (c - 1) + m ≤ t) :
    let β := pgcFrTraj n c η β₀ G Z
    let β_zero := pgcFrZeroTraj n c t η β₀ gradF G Z
    let δ : ℕ → Ω → E := fun i ω ↦
      G i (β (pgcFrEvalStep c t i) ω) (Z (pgcFrEvalStep c t i) i ω) -
        gradF (β (pgcFrEvalStep c t i) ω)
    let R : ℝ := Real.sqrt (∑ i ∈ range n, ∫ ω, ‖δ i ω‖ ^ 2 ∂P)
    l2Norm P (fun ω ↦ β (t - (c - 1) + m) ω - β_zero (t - (c - 1) + m) ω) ≤
      (∑ j ∈ range m, (1 + L * η) ^ j) * (η / (n : ℝ)) * R := by
  dsimp only
  set β := pgcFrTraj n c η β₀ G Z
  set β_zero := pgcFrZeroTraj n c t η β₀ gradF G Z
  set t₀ : ℕ := t - (c - 1)
  let δ : ℕ → Ω → E := fun i ω ↦
    G i (β (pgcFrEvalStep c t i) ω) (Z (pgcFrEvalStep c t i) i ω) -
      gradF (β (pgcFrEvalStep c t i) ω)
  let R : ℝ := Real.sqrt (∑ i ∈ range n, ∫ ω, ‖δ i ω‖ ^ 2 ∂P)
  have hL : 0 ≤ L := hsmooth.nonneg
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hβ_L2 : ∀ k, MemLp (β k) 2 P := fun k ↦
    pgcFrTraj_memLp hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hZ_indep η β₀ k
  have hβz_L2 : ∀ k, MemLp (β_zero k) 2 P := fun k ↦
    pgcFrZeroTraj_memLp hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hZ_indep η β₀ k
  have hδ_L2 : ∀ i, MemLp (δ i) 2 P := fun i ↦
    (pgcFrEval_memLp_and_var hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hZ_indep η β₀ t i).2.1
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      have hzero : (fun ω ↦ β (t₀ + 0) ω - β_zero (t₀ + 0) ω) = 0 := by
        ext ω
        simp [β, β_zero, t₀, pgcFrZeroTraj_eq_pgcFrTraj_le hc η β₀ gradF G Z le_rfl]
      rw [hzero, l2Norm_zero]
      simp
    | succ k =>
      set u : ℕ := t₀ + k
      have hu_ge : t₀ ≤ u := Nat.le_add_right t₀ k
      have hu_lt : u < t := by omega
      have ih_k :
          l2Norm P (fun ω ↦ β u ω - β_zero u ω) ≤
            (∑ j ∈ range k, (1 + L * η) ^ j) * (η / (n : ℝ)) * R :=
        ih k (Nat.lt_succ_self k) (by omega)
      let A : Finset ℕ := (range n).filter (fun i ↦ pgcFrEvalStep c u i = pgcFrEvalStep c t i)
      have hA_sub : A ⊆ range n := filter_subset _ _
      have hdiff_eq :
          ∀ ω,
            (β (u + 1) ω - β_zero (u + 1) ω) =
              (β u ω - β_zero u ω) -
                (η / (n : ℝ)) •
                  ∑ i ∈ A, (gradF (β (pgcFrEvalStep c u i) ω) -
                    gradF (β_zero (pgcFrEvalStep c u i) ω)) -
                (η / (n : ℝ)) • ∑ i ∈ A, δ i ω := by
        intro ω
        let gR : ℕ → E := fun i ↦
          G i (β (pgcFrEvalStep c u i) ω) (Z (pgcFrEvalStep c u i) i ω)
        let gZ : ℕ → E := fun i ↦
          let s := pgcFrEvalStep c u i
          if s = pgcFrEvalStep c t i then gradF (β_zero s ω)
          else G i (β_zero s ω) (Z s i ω)
        have hsum_terms :
            (∑ i ∈ range n, (gR i - gZ i)) =
              (∑ i ∈ A, (gradF (β (pgcFrEvalStep c u i) ω) -
                gradF (β_zero (pgcFrEvalStep c u i) ω))) + ∑ i ∈ A, δ i ω := by
          rw [← sum_add_distrib, ← sum_filter_add_sum_filter_not (range n)
            (fun i ↦ pgcFrEvalStep c u i = pgcFrEvalStep c t i)]
          have hnot_zero :
              ∑ i ∈ (range n).filter (fun i ↦ ¬ pgcFrEvalStep c u i = pgcFrEvalStep c t i),
                (gR i - gZ i) = 0 := by
            refine sum_eq_zero fun i hi ↦ ?_
            have hne : pgcFrEvalStep c u i ≠ pgcFrEvalStep c t i := (mem_filter.1 hi).2
            have hv_le : pgcFrEvalStep c u i ≤ t₀ := by
              rcases pgcFrEvalStep_active_closure (i := i) hc hu_ge hu_lt with h1 | h2 | h3
              · exact absurd h1 hne
              · exact h2.le
              · exact h3.1 ▸ Nat.zero_le _
            have hβ_eq := pgcFrZeroTraj_eq_pgcFrTraj_le (n := n) hc η β₀ gradF G Z hv_le ω
            simp only [gR, gZ, hne, ↓reduceIte, β, β_zero, hβ_eq, sub_self]
          rw [hnot_zero, add_zero]
          refine sum_congr rfl fun i hi ↦ ?_
          have heq : pgcFrEvalStep c u i = pgcFrEvalStep c t i := (mem_filter.1 hi).2
          simp only [gR, gZ, heq, ↓reduceIte, δ, β]
          abel
        have hsc : ∀ v : E, η • ((n : ℝ)⁻¹ • v) = (η / (n : ℝ)) • v := fun v ↦ by
          rw [smul_smul, div_eq_mul_inv]
        have hstep_sub :
            (β u ω - η • ((n : ℝ)⁻¹ • ∑ i ∈ range n, gR i)) -
              (β_zero u ω - η • ((n : ℝ)⁻¹ • ∑ i ∈ range n, gZ i)) =
              (β u ω - β_zero u ω) - (η / (n : ℝ)) • ∑ i ∈ range n, (gR i - gZ i) := by
          rw [hsc, hsc, sub_sub_sub_comm, ← smul_sub, ← sum_sub_distrib]
        dsimp only [β, β_zero]
        rw [pgcFrTraj_succ, pgcFrZeroTraj_succ]
        change (β u ω - η • ((n : ℝ)⁻¹ • ∑ i ∈ range n, gR i)) -
            (β_zero u ω - η • ((n : ℝ)⁻¹ • ∑ i ∈ range n, gZ i)) = _
        rw [hstep_sub, hsum_terms, smul_add]
        abel
      have hgrad_diff_L2 :
          ∀ i ∈ A,
            MemLp (fun ω ↦ gradF (β (pgcFrEvalStep c u i) ω) -
              gradF (β_zero (pgcFrEvalStep c u i) ω)) 2 P := fun i _ ↦
        (memLp_grad_of_hasLipschitzGrad hsmooth (hβ_L2 _)).sub
          (memLp_grad_of_hasLipschitzGrad hsmooth (hβz_L2 _))
      let T1 : Ω → E := fun ω ↦ (η / (n : ℝ)) •
        ∑ i ∈ A, (gradF (β (pgcFrEvalStep c u i) ω) - gradF (β_zero (pgcFrEvalStep c u i) ω))
      let T2 : Ω → E := fun ω ↦ (η / (n : ℝ)) • ∑ i ∈ A, δ i ω
      let B0 : Ω → E := fun ω ↦ β u ω - β_zero u ω
      have hterm1_L2 : MemLp T1 2 P := (memLp_sum_finsetGen A hgrad_diff_L2).const_smul _
      have hterm2_L2 : MemLp T2 2 P := (memLp_sum_finsetGen A fun i _ ↦ hδ_L2 i).const_smul _
      have hbase_L2 : MemLp B0 2 P := (hβ_L2 u).sub (hβz_L2 u)
      have hrew_fn : (fun ω ↦ β (u + 1) ω - β_zero (u + 1) ω) =
          fun ω ↦ (B0 ω - T1 ω) - T2 ω := funext hdiff_eq
      have htri1 :
          l2Norm P (fun ω ↦ β (u + 1) ω - β_zero (u + 1) ω) ≤
            l2Norm P B0 + l2Norm P T1 + l2Norm P T2 := by
        rw [hrew_fn]
        have h1 := l2Norm_sub_le
          (show MemLp (fun ω ↦ B0 ω - T1 ω) 2 P from hbase_L2.sub hterm1_L2) hterm2_L2
        have h2 := l2Norm_sub_le hbase_L2 hterm1_L2
        linarith
      have hterm1_bound :
          l2Norm P T1 ≤
            (L * η) * ((∑ j ∈ range k, (1 + L * η) ^ j) * (η / (n : ℝ)) * R) := by
        dsimp only [T1]
        rw [l2Norm_const_smul, abs_of_nonneg (div_nonneg hη (Nat.cast_nonneg n))]
        have hsum_tri := l2Norm_sum_le A hgrad_diff_L2
        have hitem :
            ∀ i ∈ A,
              l2Norm P (fun ω ↦ gradF (β (pgcFrEvalStep c u i) ω) -
                gradF (β_zero (pgcFrEvalStep c u i) ω)) ≤
                L * ((∑ j ∈ range k, (1 + L * η) ^ j) * (η / (n : ℝ)) * R) := by
          intro i _
          set v : ℕ := pgcFrEvalStep c u i
          have hv_le : v ≤ u := pgcFrEvalStep_le c u i
          have hlip := l2Norm_grad_sub_le_of_hasLipschitzGrad hsmooth (hβ_L2 v) (hβz_L2 v)
          refine hlip.trans (mul_le_mul_of_nonneg_left ?_ hL)
          by_cases hv_t0 : v ≤ t₀
          · have hzero : (fun ω ↦ β v ω - β_zero v ω) = 0 := by
              ext ω
              simp [β, β_zero, pgcFrZeroTraj_eq_pgcFrTraj_le hc η β₀ gradF G Z hv_t0]
            rw [hzero, l2Norm_zero]
            have hsum_nn : 0 ≤ ∑ j ∈ range k, (1 + L * η) ^ j :=
              sum_nonneg fun _ _ ↦ pow_nonneg (by nlinarith) _
            exact mul_nonneg (mul_nonneg hsum_nn (div_nonneg hη (Nat.cast_nonneg n))) hR
          · set r : ℕ := v - t₀
            have hr_lt : r < k + 1 := by omega
            have hv_eq : t₀ + r = v := by omega
            have ih_r := ih r hr_lt (by omega)
            rw [hv_eq] at ih_r
            refine ih_r.trans ?_
            have hsum_mono :
                ∑ j ∈ range r, (1 + L * η) ^ j ≤ ∑ j ∈ range k, (1 + L * η) ^ j :=
              sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
                fun _ _ _ ↦ pow_nonneg (by nlinarith) _
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hsum_mono (div_nonneg hη (Nat.cast_nonneg n))) hR
        have hsum_nn : 0 ≤ ∑ j ∈ range k, (1 + L * η) ^ j :=
          sum_nonneg fun _ _ ↦ pow_nonneg (by nlinarith) _
        have hfac_nn : 0 ≤ L * ((∑ j ∈ range k, (1 + L * η) ^ j) * (η / (n : ℝ)) * R) :=
          mul_nonneg hL (mul_nonneg (mul_nonneg hsum_nn (div_nonneg hη (Nat.cast_nonneg n))) hR)
        have hcard : (A.card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (Finset.card_le_card hA_sub).trans_eq (card_range n)
        have hsum_bd :
            ∑ i ∈ A,
                l2Norm P (fun ω ↦ gradF (β (pgcFrEvalStep c u i) ω) -
                  gradF (β_zero (pgcFrEvalStep c u i) ω)) ≤
              (n : ℝ) * (L * ((∑ j ∈ range k, (1 + L * η) ^ j) * (η / (n : ℝ)) * R)) :=
          (sum_le_sum hitem).trans (by
            rw [sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hcard hfac_nn)
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
        have hmul_tri := mul_le_mul_of_nonneg_left (hsum_tri.trans hsum_bd)
          (div_nonneg hη (Nat.cast_nonneg n))
        calc (η / (n : ℝ)) *
              l2Norm P (fun ω ↦ ∑ i ∈ A, (gradF (β (pgcFrEvalStep c u i) ω) -
                gradF (β_zero (pgcFrEvalStep c u i) ω)))
            ≤ (η / (n : ℝ)) *
                ((n : ℝ) * (L * ((∑ j ∈ range k, (1 + L * η) ^ j) * (η / (n : ℝ)) * R))) :=
              hmul_tri
          _ = (L * η) * ((∑ j ∈ range k, (1 + L * η) ^ j) * (η / (n : ℝ)) * R) := by
              rw [← mul_assoc (η / (n : ℝ)) (n : ℝ) _, div_mul_cancel₀ η hn_ne]
              ring
      have hterm2_bound : l2Norm P T2 ≤ (η / (n : ℝ)) * R := by
        dsimp only [T2]
        rw [l2Norm_const_smul, abs_of_nonneg (div_nonneg hη (Nat.cast_nonneg n))]
        have hδ_le :=
          (fr_sum_delta_l2Norm_eq_and_le (c := c) hsmooth hG_sm hG_memLp hG_mean hG_var hZ_meas
            hZ_map hZ_indep η β₀ t hA_sub).2
        exact mul_le_mul_of_nonneg_left hδ_le (div_nonneg hη (Nat.cast_nonneg n))
      have halg :
          (∑ j ∈ range k, (1 + L * η) ^ j) * (η / (n : ℝ)) * R +
              (L * η) * ((∑ j ∈ range k, (1 + L * η) ^ j) * (η / (n : ℝ)) * R) +
              (η / (n : ℝ)) * R =
            (∑ j ∈ range (k + 1), (1 + L * η) ^ j) * (η / (n : ℝ)) * R := by
        have hgeom :
            (1 + L * η) * (∑ j ∈ range k, (1 + L * η) ^ j) + 1 =
              ∑ j ∈ range (k + 1), (1 + L * η) ^ j := by
          rw [mul_sum]
          have hpow :
              ∑ j ∈ range k, (1 + L * η) * (1 + L * η) ^ j =
                ∑ j ∈ range k, (1 + L * η) ^ (j + 1) :=
            sum_congr rfl fun j _ ↦ by rw [pow_succ']
          rw [hpow, sum_range_succ', pow_zero, add_comm]
        rw [← hgeom]
        ring
      change l2Norm P (fun ω ↦ β (u + 1) ω - β_zero (u + 1) ω) ≤
        (∑ j ∈ range (k + 1), (1 + L * η) ^ j) * (η / (n : ℝ)) * R
      linarith

private lemma fr_zero_l2Norm_diff_le_sharp {n c : ℕ} (hn : 2 ≤ n) (hc1 : 1 ≤ c) (hcn : c ≤ n)
    {L ξ η : ℝ} (hL : 0 ≤ L) (hη : 0 ≤ η) (hξ0 : 0 ≤ ξ)
    (hLη : L * η ≤ 1 / ((n : ℝ) * ((n : ℝ) + ξ)))
    {F : E → ℝ} {gradF : E → E} (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {μ : ℕ → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
    (hG_mean : ∀ i (y : E), ∫ z, G i y z ∂(μ i) = gradF y)
    (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
    {Z : ℕ → ℕ → Ω → Ωs}
    (hZ_meas : ∀ step i, Measurable (Z step i))
    (hZ_map : ∀ step i, P.map (Z step i) = μ i)
    (hZ_indep : iIndepFun (fun p : ℕ × ℕ ↦ Z p.1 p.2) P)
    (β₀ : E) (t u : ℕ) (hu : u ≤ t) :
    let β := pgcFrTraj n c η β₀ G Z
    let β_zero := pgcFrZeroTraj n c t η β₀ gradF G Z
    let δ : ℕ → Ω → E := fun i ω ↦
      G i (β (pgcFrEvalStep c t i) ω) (Z (pgcFrEvalStep c t i) i ω) -
        gradF (β (pgcFrEvalStep c t i) ω)
    let R : ℝ := Real.sqrt (∑ i ∈ range n, ∫ ω, ‖δ i ω‖ ^ 2 ∂P)
    let K : ℝ :=
      if c ≤ 2 then ((c - 1 : ℕ) : ℝ) else if c ≤ 4 then (c : ℝ) else 2 * ((c - 1 : ℕ) : ℝ)
    l2Norm P (fun ω ↦ β u ω - β_zero u ω) ≤ K * (η / (n : ℝ)) * R := by
  dsimp only
  set β := pgcFrTraj n c η β₀ G Z
  set β_zero := pgcFrZeroTraj n c t η β₀ gradF G Z
  let δ : ℕ → Ω → E := fun i ω ↦
    G i (β (pgcFrEvalStep c t i) ω) (Z (pgcFrEvalStep c t i) i ω) -
      gradF (β (pgcFrEvalStep c t i) ω)
  let R : ℝ := Real.sqrt (∑ i ∈ range n, ∫ ω, ‖δ i ω‖ ^ 2 ∂P)
  let K : ℝ :=
    if c ≤ 2 then ((c - 1 : ℕ) : ℝ) else if c ≤ 4 then (c : ℝ) else 2 * ((c - 1 : ℕ) : ℝ)
  have hK_nn : 0 ≤ K := by dsimp [K]; split_ifs <;> positivity
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.2 hc1
  have hden_ge : (c : ℝ) ≤ (n : ℝ) * ((n : ℝ) + ξ) := by
    have hcn_r : (c : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcn
    have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hLη_inv : L * η ≤ (c : ℝ)⁻¹ :=
    hLη.trans (by rw [one_div]; exact inv_anti₀ hc_pos hden_ge)
  have hsharp := sum_range_one_add_pow_le_sharp hc1 (mul_nonneg hL hη) hLη_inv
  change ∑ m ∈ range (c - 1), (1 + L * η) ^ m ≤ K at hsharp
  by_cases hu_t0 : u ≤ t - (c - 1)
  · have hzero : (fun ω ↦ β u ω - β_zero u ω) = 0 := by
      ext ω
      simp [β, β_zero, pgcFrZeroTraj_eq_pgcFrTraj_le hc1 η β₀ gradF G Z hu_t0]
    rw [hzero, l2Norm_zero]
    exact mul_nonneg (mul_nonneg hK_nn (div_nonneg hη (Nat.cast_nonneg n))) hR_nn
  · set m : ℕ := u - (t - (c - 1))
    have hm_le_c : m ≤ c - 1 := by omega
    have hu_eq : t - (c - 1) + m = u := by omega
    have hstab := fr_zero_l2Norm_diff_le (by omega : 0 < n) hc1 hη hsmooth hG_sm hG_memLp
      hG_mean hG_var hZ_meas hZ_map hZ_indep β₀ t m (by omega)
    rw [hu_eq] at hstab
    refine hstab.trans ?_
    have hsum_le : ∑ j ∈ range m, (1 + L * η) ^ j ≤ K :=
      (sum_le_sum_of_subset_of_nonneg (range_mono hm_le_c)
        fun _ _ _ ↦ pow_nonneg (by nlinarith) _).trans hsharp
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsum_le (div_nonneg hη (Nat.cast_nonneg n))) hR_nn

private lemma fr_general_grad_delta_abs_inner_le {n c : ℕ} (hn : 2 ≤ n) (hc1 : 1 ≤ c)
    (hcn : c ≤ n) {L ξ η : ℝ} (hL : 0 ≤ L) (hη : 0 ≤ η) (hξ0 : 0 ≤ ξ)
    (hLη : L * η ≤ 1 / ((n : ℝ) * ((n : ℝ) + ξ)))
    {F : E → ℝ} {gradF : E → E} (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {μ : ℕ → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
    (hG_mean : ∀ i (y : E), ∫ z, G i y z ∂(μ i) = gradF y)
    (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
    {Z : ℕ → ℕ → Ω → Ωs}
    (hZ_meas : ∀ step i, Measurable (Z step i))
    (hZ_map : ∀ step i, P.map (Z step i) = μ i)
    (hZ_indep : iIndepFun (fun p : ℕ × ℕ ↦ Z p.1 p.2) P)
    (β₀ : E) (t u : ℕ) (hu : u ≤ t) :
    let β := pgcFrTraj n c η β₀ G Z
    let δ : ℕ → Ω → E := fun i ω ↦
      G i (β (pgcFrEvalStep c t i) ω) (Z (pgcFrEvalStep c t i) i ω) -
        gradF (β (pgcFrEvalStep c t i) ω)
    let K : ℝ :=
      if c ≤ 2 then ((c - 1 : ℕ) : ℝ) else if c ≤ 4 then (c : ℝ) else 2 * ((c - 1 : ℕ) : ℝ)
    Integrable (fun ω ↦ ⟪gradF (β u ω), ∑ i ∈ range n, δ i ω⟫) P ∧
      |∫ ω, ⟪gradF (β u ω), ∑ i ∈ range n, δ i ω⟫ ∂P| ≤
        (K * L * η / (n : ℝ)) * ∑ i ∈ range n, ∫ ω, ‖δ i ω‖ ^ 2 ∂P := by
  dsimp only
  set β := pgcFrTraj n c η β₀ G Z
  set βz := pgcFrZeroTraj n c t η β₀ gradF G Z
  let δ : ℕ → Ω → E := fun i ω ↦
    G i (β (pgcFrEvalStep c t i) ω) (Z (pgcFrEvalStep c t i) i ω) -
      gradF (β (pgcFrEvalStep c t i) ω)
  let Δ : Ω → E := fun ω ↦ ∑ i ∈ range n, δ i ω
  let R : ℝ := Real.sqrt (∑ i ∈ range n, ∫ ω, ‖δ i ω‖ ^ 2 ∂P)
  let K : ℝ :=
    if c ≤ 2 then ((c - 1 : ℕ) : ℝ) else if c ≤ 4 then (c : ℝ) else 2 * ((c - 1 : ℕ) : ℝ)
  have hβu_L2 : MemLp (β u) 2 P :=
    pgcFrTraj_memLp hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hZ_indep η β₀ u
  have hβzu_L2 : MemLp (βz u) 2 P :=
    pgcFrZeroTraj_memLp hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hZ_indep η β₀ u
  have hgu_L2 : MemLp (fun ω ↦ gradF (β u ω)) 2 P :=
    memLp_grad_of_hasLipschitzGrad hsmooth hβu_L2
  have hgzu_L2 : MemLp (fun ω ↦ gradF (βz u ω)) 2 P :=
    memLp_grad_of_hasLipschitzGrad hsmooth hβzu_L2
  have hδ_L2 : ∀ i, MemLp (δ i) 2 P := fun i ↦
    (pgcFrEval_memLp_and_var hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hZ_indep η β₀ t i).2.1
  have hΔ_L2 : MemLp Δ 2 P := memLp_sum_finsetGen (range n) fun i _ ↦ hδ_L2 i
  refine ⟨integrable_inner_of_memLp hgu_L2 hΔ_L2, ?_⟩
  have hdiff_L2 : MemLp (fun ω ↦ gradF (β u ω) - gradF (βz u ω)) 2 P := hgu_L2.sub hgzu_L2
  have hzero_pair :
      ∀ i ∈ range n,
        Integrable (fun ω ↦ ⟪gradF (βz u ω), δ i ω⟫) P ∧
          ∫ ω, ⟪gradF (βz u ω), δ i ω⟫ ∂P = 0 := fun i _ ↦
    fr_zero_grad_inner_zero hsmooth hG_sm hG_memLp hG_mean hG_var hZ_meas hZ_map hZ_indep
      η β₀ t u i
  have hzero_sum : ∫ ω, ⟪gradF (βz u ω), Δ ω⟫ ∂P = 0 := by
    have hpt :
        (fun ω ↦ ⟪gradF (βz u ω), Δ ω⟫) =
          fun ω ↦ ∑ i ∈ range n, ⟪gradF (βz u ω), δ i ω⟫ := by
      ext ω; exact inner_sum _ _ _
    rw [hpt, integral_sum_finset (range n) fun i hi ↦ (hzero_pair i hi).1]
    exact sum_eq_zero fun i hi ↦ (hzero_pair i hi).2
  have hdiff_eq :
      ∫ ω, ⟪gradF (β u ω), Δ ω⟫ ∂P =
        ∫ ω, ⟪gradF (β u ω) - gradF (βz u ω), Δ ω⟫ ∂P := by
    have hpt :
        (fun ω ↦ ⟪gradF (β u ω), Δ ω⟫) =
          fun ω ↦ ⟪gradF (β u ω) - gradF (βz u ω), Δ ω⟫ + ⟪gradF (βz u ω), Δ ω⟫ := by
      ext ω; rw [inner_sub_left]; ring
    rw [hpt, integral_add (integrable_inner_of_memLp hdiff_L2 hΔ_L2)
      (integrable_inner_of_memLp hgzu_L2 hΔ_L2), hzero_sum, add_zero]
  have hΔ_norm : l2Norm P Δ = R := by
    rw [l2Norm_def]
    congr 1
    exact (fr_sum_delta_l2Norm_eq_and_le hsmooth hG_sm hG_memLp hG_mean hG_var hZ_meas hZ_map
      hZ_indep η β₀ t Finset.Subset.rfl).1
  have hlip := l2Norm_grad_sub_le_of_hasLipschitzGrad hsmooth hβu_L2 hβzu_L2
  have hstab := fr_zero_l2Norm_diff_le_sharp hn hc1 hcn hL hη hξ0 hLη hsmooth hG_sm hG_memLp
    hG_mean hG_var hZ_meas hZ_map hZ_indep β₀ t u hu
  have hdiff_bd :
      l2Norm P (fun ω ↦ gradF (β u ω) - gradF (βz u ω)) ≤ (K * L * η / (n : ℝ)) * R := by
    calc l2Norm P (fun ω ↦ gradF (β u ω) - gradF (βz u ω))
        ≤ L * l2Norm P (fun ω ↦ β u ω - βz u ω) := hlip
      _ ≤ L * (K * (η / (n : ℝ)) * R) := mul_le_mul_of_nonneg_left hstab hL
      _ = (K * L * η / (n : ℝ)) * R := by ring
  have hcs := abs_integral_inner_le_l2Norm_mul hdiff_L2 hΔ_L2
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = ∑ i ∈ range n, ∫ ω, ‖δ i ω‖ ^ 2 ∂P :=
    Real.sq_sqrt (sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  rw [hdiff_eq]
  calc |∫ ω, ⟪gradF (β u ω) - gradF (βz u ω), Δ ω⟫ ∂P|
      ≤ l2Norm P (fun ω ↦ gradF (β u ω) - gradF (βz u ω)) * l2Norm P Δ := hcs
    _ ≤ ((K * L * η / (n : ℝ)) * R) * R := by
        rw [hΔ_norm]
        exact mul_le_mul_of_nonneg_right hdiff_bd hR_nn
    _ = (K * L * η / (n : ℝ)) * ∑ i ∈ range n, ∫ ω, ‖δ i ω‖ ^ 2 ∂P := by
        rw [← hR_sq]; ring

private lemma fr_general_kappa_bound {n c : ℕ} (hn : 2 ≤ n) (hc1 : 1 ≤ c) (hcn : c ≤ n)
    {L η ξ : ℝ} (hL : 0 ≤ L) (hη : 0 ≤ η) (hξ0 : 0 ≤ ξ)
    (hLη : L * η ≤ 1 / ((n : ℝ) * ((n : ℝ) + ξ))) :
    let K : ℝ :=
      if c ≤ 2 then ((c - 1 : ℕ) : ℝ) else if c ≤ 4 then (c : ℝ) else 2 * ((c - 1 : ℕ) : ℝ)
    let ξ_eff : ℝ := (1 + 2 * K * L * η) * ξ
    (n : ℝ) + ξ_eff + 2 * K * ξ ≤ (n : ℝ) ^ 2 * ((n : ℝ) + ξ) := by
  dsimp only
  set K : ℝ :=
    if c ≤ 2 then ((c - 1 : ℕ) : ℝ) else if c ≤ 4 then (c : ℝ) else 2 * ((c - 1 : ℕ) : ℝ)
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2K_bd : 2 * K * (1 + L * η) ≤ (n : ℝ) ^ 2 - 1 := by
    by_cases hc2 : c ≤ 2
    · have hden : (4 : ℝ) ≤ (n : ℝ) * ((n : ℝ) + ξ) := by nlinarith
      have hLη4 : L * η ≤ 1 / 4 := hLη.trans (one_div_le_one_div_of_le (by norm_num) hden)
      dsimp only [K]
      simp only [hc2, ↓reduceIte]
      rcases show c = 1 ∨ c = 2 by omega with rfl | rfl
      · simp; nlinarith
      · norm_num; nlinarith
    · by_cases hc4 : c ≤ 4
      · dsimp only [K]
        simp only [hc2, hc4, ↓reduceIte]
        rcases show c = 3 ∨ c = 4 by omega with rfl | rfl
        · have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcn
          have hden : (9 : ℝ) ≤ (n : ℝ) * ((n : ℝ) + ξ) := by nlinarith
          have hLη9 : L * η ≤ 1 / 9 := hLη.trans (one_div_le_one_div_of_le (by norm_num) hden)
          norm_num; nlinarith
        · have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcn
          have hden : (16 : ℝ) ≤ (n : ℝ) * ((n : ℝ) + ξ) := by nlinarith
          have hLη16 : L * η ≤ 1 / 16 := hLη.trans (one_div_le_one_div_of_le (by norm_num) hden)
          norm_num; nlinarith
      · have hden : (4 : ℝ) ≤ (n : ℝ) * ((n : ℝ) + ξ) := by nlinarith
        have hLη4 : L * η ≤ 1 / 4 := hLη.trans (one_div_le_one_div_of_le (by norm_num) hden)
        have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 5 ≤ n by omega)
        have hc1_r : ((c - 1 : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
          rw [Nat.cast_sub hc1, Nat.cast_one]
          have hcn_r : (c : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcn
          linarith
        dsimp only [K]
        simp only [hc2, hc4, ↓reduceIte]
        have hLη_nn : 0 ≤ 1 + L * η := by nlinarith
        calc 2 * (2 * ((c - 1 : ℕ) : ℝ)) * (1 + L * η)
            ≤ 2 * (2 * ((n : ℝ) - 1)) * (1 + L * η) := by nlinarith
          _ ≤ 2 * (2 * ((n : ℝ) - 1)) * (1 + 1 / 4) := by nlinarith
          _ = 5 * ((n : ℝ) - 1) := by ring
          _ ≤ (n : ℝ) ^ 2 - 1 := by nlinarith
  have hmul_ξ := mul_le_mul_of_nonneg_right h2K_bd hξ0
  have hn3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
  nlinarith

end PGCFRL2Stability

/-! ### Unconditional Theorem 1 for All `2 ≤ n, 1 ≤ c ≤ n` and `0 < n, 0 < c, c ∣ n` -/

section PGCFRGeneralMain

variable {Ω Ωs E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace Ωs] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Theorem 1 (, Appendix C ) for genuine `iIndepFun`
PGC-FR trajectories for ALL `2 ≤ n` and `1 ≤ c ≤ n` (general learning rate):**
under `lam`-strong convexity (`0 < lam`), `L`-smoothness (`0 < L`), variance bound `0 ≤ ξ`,
staleness bound `γ ∈ [0, 1)`, and any learning rate `0 ≤ η ≤ 1 / (n * L * (n + ξ))`,
`pgcFrTraj n c η β₀ G Z` satisfies
`(∫ ω, F (pgcFrTraj n c η β₀ G Z t ω) ∂P) - F βStar ≤
  (1 - η * lam * (1 - γ)) ^ t * (F β₀ - F βStar)`. -/
theorem theorem_fr_iIndepFun_general_lr {n c : ℕ} (hn : 2 ≤ n) (hc1 : 1 ≤ c) (hcn : c ≤ n)
    {lam L ξ γ η : ℝ} (hlam : 0 < lam) (hL : 0 < L) (hξ0 : 0 ≤ ξ)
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
      let β := pgcFrTraj n c η β₀ G Z
      ∫ ω, ‖gradF (β t ω) - gradF (β (pgcFrEvalStep c t i) ω)‖ ^ 2 ∂P ≤
        γ * ∫ ω, ‖gradF (β t ω)‖ ^ 2 ∂P)
    (t : ℕ) :
    (∫ ω, F (pgcFrTraj n c η β₀ G Z t ω) ∂P) - F βStar ≤
      (1 - η * lam * (1 - γ)) ^ t * (F β₀ - F βStar) := by
  set β := pgcFrTraj n c η β₀ G Z
  let g : ℕ → ℕ → Ω → E := fun step i ω ↦ G i (β step ω) (Z step i ω)
  let K : ℝ :=
    if c ≤ 2 then ((c - 1 : ℕ) : ℝ) else if c ≤ 4 then (c : ℝ) else 2 * ((c - 1 : ℕ) : ℝ)
  let ξ_eff : ℝ := (1 + 2 * K * L * η) * ξ
  have hK0 : 0 ≤ K := by dsimp [K]; split_ifs <;> positivity
  have hLη : L * η ≤ 1 / ((n : ℝ) * ((n : ℝ) + ξ)) := by
    have hmul := mul_le_mul_of_nonneg_left hη_le hL.le
    have hL_ne : L ≠ 0 := hL.ne'
    have hnξ_pos : (0 : ℝ) < (n : ℝ) + ξ := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hrew : L * (1 / ((n : ℝ) * L * ((n : ℝ) + ξ))) = 1 / ((n : ℝ) * ((n : ℝ) + ξ)) := by
      field_simp
    rwa [hrew] at hmul
  have hκ_bd := fr_general_kappa_bound hn hc1 hcn hL.le hη0 hξ0 hLη
  have hβ_L2 : ∀ k, MemLp (β k) 2 P := fun k ↦
    pgcFrTraj_memLp hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hZ_indep η β₀ k
  have hm_L2 : ∀ k, MemLp (fun ω ↦ gradF (β k ω)) 2 P := fun k ↦
    memLp_grad_of_hasLipschitzGrad hsmooth (hβ_L2 k)
  have hF_int : ∀ k, Integrable (fun ω ↦ F (β k ω)) P := fun k ↦
    ((integrable_sub_of_hasLipschitzGrad_memLp hsmooth hmin (hβ_L2 k)).add
      (integrable_const (F βStar))).congr (Filter.Eventually.of_forall fun ω ↦ sub_add_cancel _ _)
  have hgrad_sq : ∀ k, Integrable (fun ω ↦ ‖gradF (β k ω)‖ ^ 2) P := fun k ↦
    (hm_L2 k).integrable_norm_pow (by norm_num)
  have hg_L2 : ∀ k, ∀ i ∈ range n, MemLp (g (pgcFrEvalStep c k i) i) 2 P := fun k i _ ↦
    (pgcFrEval_memLp_and_var hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hZ_indep η β₀ k i).1
  have hg_sq : ∀ k, ∀ i ∈ range n, Integrable (fun ω ↦ ‖g (pgcFrEvalStep c k i) i ω‖ ^ 2) P :=
    fun k i hi ↦ (hg_L2 k i hi).integrable_norm_pow (by norm_num)
  have hdiff_s_sq :
      ∀ k, ∀ i ∈ range n,
        Integrable (fun ω ↦ ‖gradF (β k ω) - gradF (β (pgcFrEvalStep c k i) ω)‖ ^ 2) P :=
    fun k i _ ↦ ((hm_L2 k).sub (hm_L2 _)).integrable_norm_pow (by norm_num)
  have hhat_sq :
      ∀ k, Integrable
        (fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ i ∈ range n, g (pgcFrEvalStep c k i) i ω‖ ^ 2) P :=
    fun k ↦ ((memLp_sum_finsetGen (range n) (hg_L2 k)).const_smul _).integrable_norm_pow
      (by norm_num)
  have hvar :
      ∀ k, ∀ i ∈ range n,
        ∫ ω, ‖g (pgcFrEvalStep c k i) i ω - gradF (β (pgcFrEvalStep c k i) ω)‖ ^ 2 ∂P ≤
          ξ * ∫ ω, ‖gradF (β (pgcFrEvalStep c k i) ω)‖ ^ 2 ∂P :=
    fun k i _ ↦ (pgcFrEval_memLp_and_var hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hZ_indep
      η β₀ k i).2.2
  have hcross_t :
      ∀ k,
        (∀ i ∈ range n,
          Integrable (fun ω ↦ ⟪gradF (β k ω),
            g (pgcFrEvalStep c k i) i ω - gradF (β (pgcFrEvalStep c k i) ω)⟫) P) ∧
          -((K * L * η / (n : ℝ)) *
              ∑ i ∈ range n, ∫ ω,
                ‖g (pgcFrEvalStep c k i) i ω - gradF (β (pgcFrEvalStep c k i) ω)‖ ^ 2 ∂P) ≤
            ∑ i ∈ range n, ∫ ω, ⟪gradF (β k ω),
              g (pgcFrEvalStep c k i) i ω - gradF (β (pgcFrEvalStep c k i) ω)⟫ ∂P := by
    intro k
    let δ : ℕ → Ω → E := fun i ω ↦
      g (pgcFrEvalStep c k i) i ω - gradF (β (pgcFrEvalStep c k i) ω)
    have hδ_L2 : ∀ i, MemLp (δ i) 2 P := fun i ↦
      (pgcFrEval_memLp_and_var hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hZ_indep η β₀ k i).2.1
    have hint : ∀ i ∈ range n, Integrable (fun ω ↦ ⟪gradF (β k ω), δ i ω⟫) P :=
      fun i _ ↦ integrable_inner_of_memLp (hm_L2 k) (hδ_L2 i)
    refine ⟨hint, ?_⟩
    have hsum_eq :
        ∑ i ∈ range n, ∫ ω, ⟪gradF (β k ω), δ i ω⟫ ∂P =
          ∫ ω, ⟪gradF (β k ω), ∑ i ∈ range n, δ i ω⟫ ∂P := by
      rw [← integral_sum_finset (range n) hint]
      congr 1; ext ω; rw [← inner_sum]
    have habs := (fr_general_grad_delta_abs_inner_le hn hc1 hcn hL.le hη0 hξ0 hLη hsmooth
      hG_sm hG_memLp hG_mean hG_var hZ_meas hZ_map hZ_indep β₀ k k le_rfl).2
    rw [hsum_eq]
    exact (abs_le.1 habs).1
  have hhat_var :
      ∀ k,
        ∫ ω, ‖(n : ℝ)⁻¹ • ∑ i ∈ range n, g (pgcFrEvalStep c k i) i ω‖ ^ 2 ∂P ≤
          (((n : ℝ) + ξ_eff) / (n : ℝ) ^ 2) *
            ∑ i ∈ range n, ∫ ω, ‖gradF (β (pgcFrEvalStep c k i) ω)‖ ^ 2 ∂P := by
    intro k
    let s := pgcFrEvalStep c k
    let X : ℕ → Ω → E := fun i ω ↦ g (s i) i ω
    let m : ℕ → Ω → E := fun i ω ↦ gradF (β (s i) ω)
    let δ : ℕ → Ω → E := fun i ω ↦ X i ω - m i ω
    let Δ : Ω → E := fun ω ↦ ∑ i ∈ range n, δ i ω
    let Sδ : ℝ := ∑ i ∈ range n, ∫ ω, ‖δ i ω‖ ^ 2 ∂P
    have hm_L2_i : ∀ i, MemLp (m i) 2 P := fun i ↦ hm_L2 (s i)
    have hδ_L2 : ∀ i, MemLp (δ i) 2 P := fun i ↦
      (pgcFrEval_memLp_and_var hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hZ_indep η β₀ k i).2.1
    have hΔ_L2 : MemLp Δ 2 P := memLp_sum_finsetGen (range n) fun i _ ↦ hδ_L2 i
    have hm_sum_sq : Integrable (fun ω ↦ ‖∑ i ∈ range n, m i ω‖ ^ 2) P :=
      (memLp_sum_finsetGen (range n) fun i _ ↦ hm_L2_i i).integrable_norm_pow (by norm_num)
    have hδ_sq_int : Integrable (fun ω ↦ ∑ i ∈ range n, ‖δ i ω‖ ^ 2) P :=
      integrable_sum_finset (range n) fun i _ ↦ (hδ_L2 i).integrable_norm_pow (by norm_num)
    have hcross_δ_pair : ∀ i ∈ range n, ∀ j ∈ (range n).erase i,
        Integrable (fun ω ↦ ⟪δ i ω, δ j ω⟫) P ∧ ∫ ω, ⟪δ i ω, δ j ω⟫ ∂P = 0 :=
      fun i _ j hj ↦ pgcFr_cross_delta_eq_zero hsmooth hG_sm hG_memLp hG_mean hG_var hZ_meas
        hZ_map hZ_indep η β₀ k (mem_erase.1 hj).1.symm
    have hcross_δ_int :
        Integrable (fun ω ↦ ∑ i ∈ range n, ∑ j ∈ (range n).erase i, ⟪δ i ω, δ j ω⟫) P :=
      integrable_sum_finset (range n) fun i hi ↦
        integrable_sum_finset ((range n).erase i) fun j hj ↦ (hcross_δ_pair i hi j hj).1
    have hcross_δ_zero :
        ∫ ω, (∑ i ∈ range n, ∑ j ∈ (range n).erase i, ⟪δ i ω, δ j ω⟫) ∂P = 0 := by
      rw [integral_sum_finset (range n) fun i hi ↦
        integrable_sum_finset ((range n).erase i) fun j hj ↦ (hcross_δ_pair i hi j hj).1]
      exact sum_eq_zero fun i hi ↦ by
        rw [integral_sum_finset ((range n).erase i) fun j hj ↦ (hcross_δ_pair i hi j hj).1]
        exact sum_eq_zero fun j hj ↦ (hcross_δ_pair i hi j hj).2
    have hmΔ_int : ∀ j ∈ range n, Integrable (fun ω ↦ ⟪m j ω, Δ ω⟫) P :=
      fun j _ ↦ integrable_inner_of_memLp (hm_L2_i j) hΔ_L2
    have hrew_m : (fun ω ↦ ∑ i ∈ range n, ⟪∑ j ∈ range n, m j ω, δ i ω⟫) =
        fun ω ↦ ∑ j ∈ range n, ⟪m j ω, Δ ω⟫ := by ext ω; rw [← inner_sum, sum_inner]
    have hcross_m_int : Integrable (fun ω ↦ ∑ i ∈ range n, ⟪∑ j ∈ range n, m j ω, δ i ω⟫) P :=
      hrew_m ▸ integrable_sum_finset (range n) hmΔ_int
    have hrew_sum : (fun ω ↦ ‖∑ i ∈ range n, X i ω‖ ^ 2) =
        fun ω ↦ ((‖∑ i ∈ range n, m i ω‖ ^ 2 + ∑ i ∈ range n, ‖δ i ω‖ ^ 2) +
          ∑ i ∈ range n, ∑ j ∈ (range n).erase i, ⟪δ i ω, δ j ω⟫) +
          2 * ∑ i ∈ range n, ⟪∑ j ∈ range n, m j ω, δ i ω⟫ := by
      ext ω; exact norm_sum_sq_add_cross_decomp (range n) (fun i ↦ X i ω) (fun i ↦ m i ω)
    have hcross_m_bd :
        ∫ ω, (∑ i ∈ range n, ⟪∑ j ∈ range n, m j ω, δ i ω⟫) ∂P ≤ (K * L * η) * Sδ := by
      rw [hrew_m, integral_sum_finset (range n) hmΔ_int]
      have hterm : ∀ j ∈ range n, ∫ ω, ⟪m j ω, Δ ω⟫ ∂P ≤ (K * L * η / (n : ℝ)) * Sδ :=
        fun j _ ↦ (le_abs_self _).trans (fr_general_grad_delta_abs_inner_le hn hc1 hcn hL.le hη0
          hξ0 hLη hsmooth hG_sm hG_memLp hG_mean hG_var hZ_meas hZ_map hZ_indep β₀ k (s j)
          (pgcFrEvalStep_le c k j)).2
      have hsum_le := (sum_le_sum hterm).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul])
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have halg : (n : ℝ) * ((K * L * η / (n : ℝ)) * Sδ) = (K * L * η) * Sδ := by field_simp
      linarith
    have hcs_m : ∫ ω, ‖∑ i ∈ range n, m i ω‖ ^ 2 ∂P ≤
        (n : ℝ) * ∑ i ∈ range n, ∫ ω, ‖m i ω‖ ^ 2 ∂P := by
      have hm_sq_i : ∀ i ∈ range n, Integrable (fun ω ↦ ‖m i ω‖ ^ 2) P := fun i _ ↦ hgrad_sq (s i)
      calc ∫ ω, ‖∑ i ∈ range n, m i ω‖ ^ 2 ∂P
          ≤ ∫ ω, ((n : ℝ) * ∑ i ∈ range n, ‖m i ω‖ ^ 2) ∂P :=
            integral_mono hm_sum_sq ((integrable_sum_finset (range n) hm_sq_i).const_mul _)
              fun ω ↦ by
                simpa [card_range] using norm_sum_sq_le_card_mul_sum_norm_sq (range n)
                  (fun i ↦ m i ω)
        _ = (n : ℝ) * ∑ i ∈ range n, ∫ ω, ‖m i ω‖ ^ 2 ∂P := by
            rw [integral_const_mul, integral_sum_finset (range n) hm_sq_i]
    have hSδ_var : Sδ ≤ ξ * ∑ i ∈ range n, ∫ ω, ‖m i ω‖ ^ 2 ∂P := by
      rw [mul_sum]; exact sum_le_sum (hvar k)
    have hfac_nn : 0 ≤ 1 + 2 * K * L * η := by
      have := mul_nonneg (mul_nonneg hK0 hL.le) hη0; linarith
    have hsum_X_bd : ∫ ω, ‖∑ i ∈ range n, X i ω‖ ^ 2 ∂P ≤
        ((n : ℝ) + ξ_eff) * ∑ i ∈ range n, ∫ ω, ‖m i ω‖ ^ 2 ∂P := by
      have hδ_sum_int : ∫ ω, (∑ i ∈ range n, ‖δ i ω‖ ^ 2) ∂P = Sδ :=
        integral_sum_finset (range n) fun i _ ↦ (hδ_L2 i).integrable_norm_pow (by norm_num)
      have h12 :
          Integrable (fun ω ↦ ‖∑ i ∈ range n, m i ω‖ ^ 2 + ∑ i ∈ range n, ‖δ i ω‖ ^ 2) P :=
        hm_sum_sq.add hδ_sq_int
      have h123 :
          Integrable (fun ω ↦ (‖∑ i ∈ range n, m i ω‖ ^ 2 + ∑ i ∈ range n, ‖δ i ω‖ ^ 2) +
            ∑ i ∈ range n, ∑ j ∈ (range n).erase i, ⟪δ i ω, δ j ω⟫) P :=
        h12.add hcross_δ_int
      have hint_eq : ∫ ω, ‖∑ i ∈ range n, X i ω‖ ^ 2 ∂P =
          (∫ ω, ‖∑ i ∈ range n, m i ω‖ ^ 2 ∂P) + Sδ +
            2 * ∫ ω, (∑ i ∈ range n, ⟪∑ j ∈ range n, m j ω, δ i ω⟫) ∂P := by
        rw [hrew_sum, integral_add h123 (hcross_m_int.const_mul 2),
          integral_add h12 hcross_δ_int, integral_add hm_sum_sq hδ_sq_int,
          hδ_sum_int, hcross_δ_zero, integral_const_mul]
        ring
      have hSδ_scaled :
          (1 + 2 * K * L * η) * Sδ ≤ ξ_eff * ∑ i ∈ range n, ∫ ω, ‖m i ω‖ ^ 2 ∂P := by
        have hmul := mul_le_mul_of_nonneg_left hSδ_var hfac_nn
        dsimp only [ξ_eff]
        linarith [show (1 + 2 * K * L * η) * (ξ * ∑ i ∈ range n, ∫ ω, ‖m i ω‖ ^ 2 ∂P) =
          (1 + 2 * K * L * η) * ξ * ∑ i ∈ range n, ∫ ω, ‖m i ω‖ ^ 2 ∂P by ring]
      linarith
    have hrew_norm : (fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ i ∈ range n, X i ω‖ ^ 2) =
        fun ω ↦ ((n : ℝ) ^ 2)⁻¹ * ‖∑ i ∈ range n, X i ω‖ ^ 2 := by
      ext ω; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)), mul_pow,
        inv_pow]
    rw [hrew_norm, integral_const_mul]
    have hmul := mul_le_mul_of_nonneg_left hsum_X_bd (inv_nonneg.2 (sq_nonneg (n : ℝ)))
    linarith [show ((n : ℝ) ^ 2)⁻¹ * (((n : ℝ) + ξ_eff) * ∑ i ∈ range n, ∫ ω, ‖m i ω‖ ^ 2 ∂P) =
      (((n : ℝ) + ξ_eff) / (n : ℝ) ^ 2) * ∑ i ∈ range n, ∫ ω, ‖m i ω‖ ^ 2 ∂P by ring]
  exact theorem_fr_general_lr_of_eff (by omega : 0 < n) hlam hL hξ0 hγ0 hγ1 hη0 hK0
    hη_le hκ_bd hconv hsmooth (pgcFrTraj_zero n c η β₀ G Z) (pgcFrTraj_succ n c η β₀ G Z)
    hF_int hgrad_sq hg_sq hdiff_s_sq hhat_sq hhat_var hcross_t hvar hstale t

/-- **Theorem 1 (, Appendix C ) for genuine `iIndepFun`
PGC-FR trajectories for ALL `2 ≤ n` and `1 ≤ c ≤ n` (threshold learning rate):**
for `0 ≤ ξ` and `η = 1 / (n * L * (n + ξ))`, `pgcFrTraj n c η β₀ G Z` satisfies
`(∫ ω, F (pgcFrTraj n c η β₀ G Z t ω) ∂P) - F βStar ≤
  (1 - lam * (1 - γ) / (n * L * (n + ξ))) ^ t * (F β₀ - F βStar)`. -/
theorem theorem_fr_iIndepFun_general {n c : ℕ} (hn : 2 ≤ n) (hc1 : 1 ≤ c) (hcn : c ≤ n)
    {lam L ξ γ η : ℝ} (hlam : 0 < lam) (hL : 0 < L) (hξ0 : 0 ≤ ξ)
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
      let β := pgcFrTraj n c η β₀ G Z
      ∫ ω, ‖gradF (β t ω) - gradF (β (pgcFrEvalStep c t i) ω)‖ ^ 2 ∂P ≤
        γ * ∫ ω, ‖gradF (β t ω)‖ ^ 2 ∂P)
    (t : ℕ) :
    (∫ ω, F (pgcFrTraj n c η β₀ G Z t ω) ∂P) - F βStar ≤
      (1 - lam * (1 - γ) / ((n : ℝ) * L * ((n : ℝ) + ξ))) ^ t * (F β₀ - F βStar) := by
  have hη0 : 0 ≤ η := by rw [hη_eq]; positivity
  have hgen := theorem_fr_iIndepFun_general_lr hn hc1 hcn hlam hL hξ0 hγ0 hγ1 hη0 hη_eq.le
    hconv hsmooth hmin hG_sm hG_memLp hG_mean hG_var hZ_meas hZ_map hZ_indep hstale t
  have hrate :
      1 - η * lam * (1 - γ) = 1 - lam * (1 - γ) / ((n : ℝ) * L * ((n : ℝ) + ξ)) := by
    rw [hη_eq]
    ring
  rwa [hrate] at hgen

/-- **Theorem 1 for genuine `iIndepFun` PGC-FR trajectories for ALL
`0 < n`, `0 < c` with `c ∣ n` (general learning rate, `0 ≤ ξ`):** combines the `n = 1, c = 1`
case with `theorem_fr_iIndepFun_general_lr` for `2 ≤ n`. -/
theorem theorem_fr_iIndepFun_div_general_lr {n c : ℕ} (hn : 0 < n) (hc : 0 < c) (hdiv : c ∣ n)
    {lam L ξ γ η : ℝ} (hlam : 0 < lam) (hL : 0 < L) (hξ0 : 0 ≤ ξ)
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
      let β := pgcFrTraj n c η β₀ G Z
      ∫ ω, ‖gradF (β t ω) - gradF (β (pgcFrEvalStep c t i) ω)‖ ^ 2 ∂P ≤
        γ * ∫ ω, ‖gradF (β t ω)‖ ^ 2 ∂P)
    (t : ℕ) :
    (∫ ω, F (pgcFrTraj n c η β₀ G Z t ω) ∂P) - F βStar ≤
      (1 - η * lam * (1 - γ)) ^ t * (F β₀ - F βStar) := by
  have hcn : c ≤ n := Nat.le_of_dvd hn hdiv
  rcases show n = 1 ∨ 2 ≤ n by omega with rfl | hn2
  · have hc1 : c = 1 := by omega
    subst hc1
    exact theorem_fr_iIndepFun_c1_general_lr one_pos hlam hL hξ0 hγ0 hγ1 hη0 hη_le hconv
      hsmooth hmin hG_sm hG_memLp hG_mean hG_var hZ_meas hZ_map hZ_indep hstale t
  · exact theorem_fr_iIndepFun_general_lr hn2 hc hcn hlam hL hξ0 hγ0 hγ1 hη0 hη_le hconv
      hsmooth hmin hG_sm hG_memLp hG_mean hG_var hZ_meas hZ_map hZ_indep hstale t

/-- **Theorem 1 for genuine `iIndepFun` PGC-FR trajectories for ALL
`0 < n`, `0 < c` with `c ∣ n` (`0 ≤ ξ`, threshold `η = 1 / (n * L * (n + ξ))`).** -/
theorem theorem_fr_iIndepFun_div {n c : ℕ} (hn : 0 < n) (hc : 0 < c) (hdiv : c ∣ n)
    {lam L ξ γ η : ℝ} (hlam : 0 < lam) (hL : 0 < L) (hξ0 : 0 ≤ ξ)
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
      let β := pgcFrTraj n c η β₀ G Z
      ∫ ω, ‖gradF (β t ω) - gradF (β (pgcFrEvalStep c t i) ω)‖ ^ 2 ∂P ≤
        γ * ∫ ω, ‖gradF (β t ω)‖ ^ 2 ∂P)
    (t : ℕ) :
    (∫ ω, F (pgcFrTraj n c η β₀ G Z t ω) ∂P) - F βStar ≤
      (1 - lam * (1 - γ) / ((n : ℝ) * L * ((n : ℝ) + ξ))) ^ t * (F β₀ - F βStar) := by
  have hη0 : 0 ≤ η := by rw [hη_eq]; positivity
  have hgen := theorem_fr_iIndepFun_div_general_lr hn hc hdiv hlam hL hξ0 hγ0 hγ1 hη0 hη_eq.le
    hconv hsmooth hmin hG_sm hG_memLp hG_mean hG_var hZ_meas hZ_map hZ_indep hstale t
  have hrate :
      1 - η * lam * (1 - γ) = 1 - lam * (1 - γ) / ((n : ℝ) * L * ((n : ℝ) + ξ)) := by
    rw [hη_eq]
    ring
  rwa [hrate] at hgen

/-- **Decoded Theorem 1 for genuine `iIndepFun` PGC-FR trajectories with
`n = m * c` (`0 < m`, `0 < c`, `0 ≤ ξ`, general learning rate):** for any sequence
`J : ℕ → Finset ℕ` of non-straggling worker sets with `J t ⊆ range (m * c)` and
`m * c - (c - 1) ≤ (J t).card`, there exist per-group non-straggling representatives
`w : ℕ → ℕ → ℕ` whose decoded PGC-FR trajectory equals `pgcFrTraj (m * c) c η β₀ G Z` and
satisfies the geometric Theorem 1 convergence bound. -/
theorem theorem_fr_iIndepFun_decoded_div_general_lr {m c : ℕ} (hm : 0 < m) (hc : 0 < c)
    {J : ℕ → Finset ℕ} (hJ_sub : ∀ t, J t ⊆ range (m * c))
    (hJ_card : ∀ t, m * c - (c - 1) ≤ (J t).card)
    {lam L ξ γ η : ℝ} (hlam : 0 < lam) (hL : 0 < L) (hξ0 : 0 ≤ ξ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hη0 : 0 ≤ η)
    (hη_le : η ≤ 1 / (((m * c : ℕ) : ℝ) * L * (((m * c : ℕ) : ℝ) + ξ)))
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
    (hstale : ∀ t, ∀ i ∈ range (m * c),
      let β := pgcFrTraj (m * c) c η β₀ G Z
      ∫ ω, ‖gradF (β t ω) - gradF (β (pgcFrEvalStep c t i) ω)‖ ^ 2 ∂P ≤
        γ * ∫ ω, ‖gradF (β t ω)‖ ^ 2 ∂P) :
    ∃ w : ℕ → ℕ → ℕ,
      (∀ t, ∀ j < m, w t j ∈ J t ∧ frGroup c (w t j) = j) ∧
      (∀ t ω, pgcFrDecodedTraj m c η β₀ G Z w t ω = pgcFrTraj (m * c) c η β₀ G Z t ω) ∧
      (∀ t, (∫ ω, F (pgcFrDecodedTraj m c η β₀ G Z w t ω) ∂P) - F βStar ≤
        (1 - η * lam * (1 - γ)) ^ t * (F β₀ - F βStar)) := by
  classical
  have hc_eq : gcPartCount (c - 1) = c := by rw [gcPartCount_def]; omega
  have hex : ∀ t, ∀ j < m, ∃ i ∈ J t, frGroup c i = j := by
    intro t j hj
    have hsub : J t ⊆ range (m * gcPartCount (c - 1)) := by simpa [hc_eq] using hJ_sub t
    have hcard : m * gcPartCount (c - 1) - (c - 1) ≤ (J t).card := by
      simpa [hc_eq] using hJ_card t
    simpa [hc_eq] using exists_nonStraggler_in_frGroup hsub hcard hj
  let w : ℕ → ℕ → ℕ := fun t j ↦
    if hj : j < m then Classical.choose (hex t j hj) else 0
  have hw_spec : ∀ t, ∀ j < m, w t j ∈ J t ∧ frGroup c (w t j) = j := by
    intro t j hj
    simp only [w, hj, ↓reduceDIte]
    exact Classical.choose_spec (hex t j hj)
  have htraj :
      ∀ t ω, pgcFrDecodedTraj m c η β₀ G Z w t ω = pgcFrTraj (m * c) c η β₀ G Z t ω :=
    fun t ω ↦ pgcFrDecodedTraj_eq_pgcFrTraj hc η β₀ G Z w (fun t j hj ↦ (hw_spec t j hj).2) t ω
  refine ⟨w, hw_spec, htraj, fun t ↦ ?_⟩
  have hrew :
      (∫ ω, F (pgcFrDecodedTraj m c η β₀ G Z w t ω) ∂P) =
        ∫ ω, F (pgcFrTraj (m * c) c η β₀ G Z t ω) ∂P := by
    congr 1; ext ω; rw [htraj t ω]
  rw [hrew]
  exact theorem_fr_iIndepFun_div_general_lr (Nat.mul_pos hm hc) hc (dvd_mul_left c m)
    hlam hL hξ0 hγ0 hγ1 hη0 hη_le hconv hsmooth hmin hG_sm hG_memLp hG_mean hG_var
    hZ_meas hZ_map hZ_indep hstale t

/-- **Decoded Theorem 1 for genuine `iIndepFun` PGC-FR trajectories with
`n = m * c` (`0 < m`, `0 < c`, `0 ≤ ξ`, threshold learning rate):** for any sequence
`J : ℕ → Finset ℕ` of non-straggling worker sets with `J t ⊆ range (m * c)` and
`m * c - (c - 1) ≤ (J t).card`, there exist per-group non-straggling representatives
`w : ℕ → ℕ → ℕ` whose decoded PGC-FR trajectory equals `pgcFrTraj (m * c) c η β₀ G Z` and
satisfies the geometric Theorem 1 convergence bound. -/
theorem theorem_fr_iIndepFun_decoded_div {m c : ℕ} (hm : 0 < m) (hc : 0 < c)
    {J : ℕ → Finset ℕ} (hJ_sub : ∀ t, J t ⊆ range (m * c))
    (hJ_card : ∀ t, m * c - (c - 1) ≤ (J t).card)
    {lam L ξ γ η : ℝ} (hlam : 0 < lam) (hL : 0 < L) (hξ0 : 0 ≤ ξ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hη_eq : η = 1 / (((m * c : ℕ) : ℝ) * L * (((m * c : ℕ) : ℝ) + ξ)))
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
    (hstale : ∀ t, ∀ i ∈ range (m * c),
      let β := pgcFrTraj (m * c) c η β₀ G Z
      ∫ ω, ‖gradF (β t ω) - gradF (β (pgcFrEvalStep c t i) ω)‖ ^ 2 ∂P ≤
        γ * ∫ ω, ‖gradF (β t ω)‖ ^ 2 ∂P) :
    ∃ w : ℕ → ℕ → ℕ,
      (∀ t, ∀ j < m, w t j ∈ J t ∧ frGroup c (w t j) = j) ∧
      (∀ t ω, pgcFrDecodedTraj m c η β₀ G Z w t ω = pgcFrTraj (m * c) c η β₀ G Z t ω) ∧
      (∀ t, (∫ ω, F (pgcFrDecodedTraj m c η β₀ G Z w t ω) ∂P) - F βStar ≤
        (1 - lam * (1 - γ) / (((m * c : ℕ) : ℝ) * L * (((m * c : ℕ) : ℝ) + ξ))) ^ t *
          (F β₀ - F βStar)) := by
  have hη0 : 0 ≤ η := by rw [hη_eq]; positivity
  rcases theorem_fr_iIndepFun_decoded_div_general_lr hm hc hJ_sub hJ_card hlam hL hξ0 hγ0 hγ1
      hη0 hη_eq.le hconv hsmooth hmin hG_sm hG_memLp hG_mean hG_var hZ_meas hZ_map hZ_indep hstale
    with ⟨w, hw_spec, htraj, hbd⟩
  have hrate :
      1 - η * lam * (1 - γ) =
        1 - lam * (1 - γ) / (((m * c : ℕ) : ℝ) * L * (((m * c : ℕ) : ℝ) + ξ)) := by
    rw [hη_eq]
    ring
  refine ⟨w, hw_spec, htraj, fun t ↦ ?_⟩
  simpa only [hrate] using hbd t

end PGCFRGeneralMain

end Papers.arxiv_2607_20739
