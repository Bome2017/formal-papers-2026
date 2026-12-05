module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhirun Zheng, Yiqin Deng, Phone Lin,
   Yuguang Fang, "More Interactions Make Communications More Efficient: A Directed Information
   Bottleneck Approach to Task-Oriented Communication", arXiv:2610.16328 (v1),
   https://arxiv.org/abs/2610.16328. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16328.DataProcessing

/-!
# Variational Directed Information Bottleneck Upper Bound and State-Space Unrolling

Formalizes Section IV (`se:VDIBforSe`), Section V-B (`sec:VDIT_ISC`), and Appendix B
(`app:theorem_2`) of `arXiv:2610.16328v1`:
- Conditional entropy reformulation of the DIB objective (Eqs. 18–20).
- Theorem 2 (`them:bound_DIB`, Appendix B `app:theorem_2`): variational upper bound
  $\mathcal{L}_{\mathrm{DIB}} \le \mathcal{L}_{\mathrm{VDIB}}$ for all $\beta \ge 0$, proved via
  the exact conditional-entropy chain rule identity and Gibbs' inequality for the autoregressive
  prior $r_\psi$, causal encoder $\mathcal{A}_\theta$, and variational decoder $\mathcal{B}_\phi$.
- Unbiasedness of the Monte Carlo estimator of $\mathcal{L}_{\mathrm{VDIB}}$ (Eq. 24).
- Explicit causal linear convolution unrolling of the Mamba state-space memory recurrences
  (Eqs. 26–27 and Eqs. 32–33).
- Joint non-vacuity and strict-separation witness on correlated binary streaming processes.

## Main declarations

- `dibObjective_eq_sum_condEntropy`, `condProbReal`, `condProbReal_def`.
- `condEntropy_rx_le_neg_expect_log_prior`, `condEntropy_rx_given_src_eq_neg_expect_log_enc`,
  `condEntropy_rx_given_target_sub_le`.
- `dibObjective_le_vdibObjective`, `expectation_vdibMonteCarloEstimator_eq`.
- `ssmMemoryUpdate_eq_sum`, `ssmOutput_eq_sum`, `exists_strict_dib_chain_witness`.

## Source correspondence

In `Semantic_Communication_for_Streaming.tex` (`arXiv:2610.16328v1`):
- Eqs. (18)–(20) (Section IV): `dibObjective_eq_sum_condEntropy`.
- Theorem 2 (`\label{them:bound_DIB}`, Eq. (21) `\label{eq:VDIB}`) & Appendix B
  (`\label{app:theorem_2}`): `condEntropy_rx_le_neg_expect_log_prior`,
  `condEntropy_rx_given_src_eq_neg_expect_log_enc`, `condEntropy_rx_given_target_sub_le`,
  `dibObjective_le_vdibObjective`.
- Eq. (24) (`\label{eq:Monte_Carlo_sampling}`): `expectation_vdibMonteCarloEstimator_eq`.
- Eqs. (26)–(27) (`\label{eq:mamba_memory_updata}`, `\label{eq:mamba_temporal_sematic_updata}`) &
  Eqs. (32)–(33) (`\label{eq:mamba_decoder_mmemory}`, `\label{eq:mamba_decoder}`):
  `ssmMemoryUpdate_eq_sum`, `ssmOutput_eq_sum`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2610_16328

section DIBEntropyReformulation

variable {Ω Y X Zhat : Type*} [MeasurableSpace Ω]
  [Fintype Y] [Fintype X] [Fintype Zhat]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Zhat] [MeasurableSingletonClass Zhat]

/-- Conditional entropy representation of the DIB minimization objective (Section IV, Eq. 19):
$\mathcal{L}_{\mathrm{DIB}} = \sum_{k=0}^{n-1}
  \bigl((\beta - 1) H(\widehat{Z}_k \mid \widehat{Z}^k) +
  H(\widehat{Z}_k \mid Y^{k+1}, \widehat{Z}^k) -
  \beta H(\widehat{Z}_k \mid X^{k+1}, \widehat{Z}^k)\bigr)$. -/
theorem dibObjective_eq_sum_condEntropy
    {Y_seq : ℕ → Ω → Y} {X_seq : ℕ → Ω → X} {Zhat_seq : ℕ → Ω → Zhat}
    {n : ℕ} {β : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : ∀ i < n, AEMeasurable (Y_seq i) P)
    (hX : ∀ i < n, AEMeasurable (X_seq i) P)
    (hZhat : ∀ i < n, AEMeasurable (Zhat_seq i) P) :
    dibObjective Y_seq X_seq Zhat_seq n β P =
      ∑ k ∈ Finset.range n,
        ((β - 1) * condEntropyRVReal (Zhat_seq k) (prefixTuple Zhat_seq k) P +
          condEntropyRVReal (Zhat_seq k)
            (fun ω ↦ (prefixTuple Y_seq (k + 1) ω, prefixTuple Zhat_seq k ω)) P -
          β * condEntropyRVReal (Zhat_seq k)
            (fun ω ↦ (prefixTuple X_seq (k + 1) ω, prefixTuple Zhat_seq k ω)) P) := by
  rw [dibObjective_def,
    directedInfo_eq_sum_condEntropy hY hZhat,
    directedInfo_eq_sum_condEntropy hX hZhat,
    Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

end DIBEntropyReformulation

section VariationalBoundTheorem2

variable {Ω Y X Zhat : Type*} [MeasurableSpace Ω]
  [Fintype Y] [Fintype X] [Fintype Zhat]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Zhat] [MeasurableSingletonClass Zhat]

/-- Conditional probability $P(U = u \mid V = v)$ defined via the pushforward law of `(U, V)`. -/
@[expose] def condProbReal {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (U : Ω → α) (V : Ω → β) (P : Measure Ω) (u : α) (v : β) : ℝ :=
  (P.map fun ω ↦ (U ω, V ω)).real {(u, v)} / (P.map V).real {v}

/-- Definitional unfolding of `condProbReal`. -/
lemma condProbReal_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (U : Ω → α) (V : Ω → β) (P : Measure Ω) (u : α) (v : β) :
    condProbReal U V P u v =
      (P.map fun ω ↦ (U ω, V ω)).real {(u, v)} / (P.map V).real {v} := rfl

private lemma sum_joint_real_eq_marg {α β : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    {U : Ω → α} {V : Ω → β} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (v : β) :
    ∑ u : α, (P.map fun ω ↦ (U ω, V ω)).real {(u, v)} = (P.map V).real {v} := by
  set ρ := P.map fun ω ↦ (U ω, V ω)
  have hsnd : ρ.snd = P.map V := Measure.snd_map_prodMk₀ hU hV
  rw [← hsnd, Measure.real, Measure.snd_apply (measurableSet_singleton v),
    show Prod.snd ⁻¹' ({v} : Set β) =
      ((Finset.univ ×ˢ ({v} : Finset β) : Finset (α × β)) : Set (α × β)) by
      ext ⟨u', v'⟩; simp [eq_comm],
    ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _,
    Finset.sum_product_right, Finset.sum_singleton]
  rfl

private lemma integral_pair_eq_sum_real {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {U : Ω → α} {V : Ω → β} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (f : α → β → ℝ) :
    (∫ ω, f (U ω) (V ω) ∂P) =
      ∑ v : β, ∑ u : α, (P.map fun ω ↦ (U ω, V ω)).real {(u, v)} * f u v := by
  have hf : Measurable (fun p : α × β ↦ f p.1 p.2) := Measurable.of_discrete
  have hint : Integrable (fun p : α × β ↦ f p.1 p.2) (P.map fun ω ↦ (U ω, V ω)) :=
    ⟨hf.aestronglyMeasurable, .of_finite⟩
  rw [← integral_map (hU.prodMk hV) hf.aestronglyMeasurable,
    integral_fintype hint, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [smul_eq_mul, Measure.real]

private lemma condEntropyRVReal_eq_neg_integral_log_condProb {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {U : Ω → α} {V : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyRVReal U V P =
      -∫ ω, Real.log (condProbReal U V P (U ω) (V ω)) ∂P := by
  set ρ := P.map fun ω ↦ (U ω, V ω)
  have hsnd : ρ.snd = P.map V := Measure.snd_map_prodMk₀ hU hV
  rw [condEntropyRVReal_def, condEntropyReal_def,
    integral_pair_eq_sum_real hU hV (fun u v ↦ Real.log (condProbReal U V P u v)),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [hsnd, condProbReal_def]
  by_cases hjoint : ρ.real {(u, v)} = 0
  · rw [hjoint, zero_mul, zero_mul, neg_zero]
  · have hjoint_pos : 0 < ρ.real {(u, v)} :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm hjoint)
    have hmarg_ge : ρ.real {(u, v)} ≤ (P.map V).real {v} := by
      rw [← sum_joint_real_eq_marg hU hV v]
      exact Finset.single_le_sum (f := fun u' ↦ ρ.real {(u', v)})
        (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ u)
    have hmarg_pos : 0 < (P.map V).real {v} := lt_of_lt_of_le hjoint_pos hmarg_ge
    rw [show (P.map V).real {v} / ρ.real {(u, v)} = (ρ.real {(u, v)} / (P.map V).real {v})⁻¹ by
      rw [inv_div], Real.log_inv]
    ring

private lemma condEntropyRVReal_le_neg_integral_log {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {U : Ω → α} {V : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    {q : β → α → ℝ} (hq_pos : ∀ v u, 0 < q v u) (hq_sum : ∀ v, ∑ u : α, q v u ≤ 1) :
    condEntropyRVReal U V P ≤ -∫ ω, Real.log (q (V ω) (U ω)) ∂P := by
  set ρ := P.map fun ω ↦ (U ω, V ω)
  rw [condEntropyRVReal_eq_neg_integral_log_condProb hU hV,
    integral_pair_eq_sum_real hU hV (fun u v ↦ Real.log (condProbReal U V P u v)),
    integral_pair_eq_sum_real hU hV (fun u v ↦ Real.log (q v u)),
    neg_le_neg_iff]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  by_cases hmarg : (P.map V).real {v} = 0
  · have hzero : ∀ u : α, ρ.real {(u, v)} = 0 := fun u ↦ by
      refine le_antisymm ?_ measureReal_nonneg
      calc
        ρ.real {(u, v)} ≤ ∑ u' : α, ρ.real {(u', v)} :=
          Finset.single_le_sum (f := fun u' ↦ ρ.real {(u', v)})
            (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ u)
        _ = (P.map V).real {v} := sum_joint_real_eq_marg hU hV v
        _ = 0 := hmarg
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [hzero u, zero_mul, zero_mul]
  · have hmarg_pos : 0 < (P.map V).real {v} :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm hmarg)
    have hstep : ∑ u : α,
        (ρ.real {(u, v)} - (P.map V).real {v} * q v u) ≤
        ∑ u : α, ρ.real {(u, v)} *
          (Real.log (condProbReal U V P u v) - Real.log (q v u)) := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      by_cases hjoint : ρ.real {(u, v)} = 0
      · rw [hjoint, zero_sub, zero_mul]
        exact neg_nonpos.2 (mul_nonneg hmarg_pos.le (hq_pos v u).le)
      · have hjoint_pos : 0 < ρ.real {(u, v)} :=
          lt_of_le_of_ne measureReal_nonneg (Ne.symm hjoint)
        have hcp_pos : 0 < condProbReal U V P u v :=
          div_pos hjoint_pos hmarg_pos
        have hratio_pos : 0 < q v u / condProbReal U V P u v :=
          div_pos (hq_pos v u) hcp_pos
        have hlog := Real.log_le_sub_one_of_pos hratio_pos
        rw [Real.log_div (hq_pos v u).ne' hcp_pos.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hjoint_pos.le
        have hcp_mul : ρ.real {(u, v)} * (q v u / condProbReal U V P u v) =
            (P.map V).real {v} * q v u := by
          rw [condProbReal_def]
          have hjoint_ne : (P.map fun ω ↦ (U ω, V ω)).real {(u, v)} ≠ 0 := hjoint_pos.ne'
          field_simp [hjoint_ne, hmarg_pos.ne']
          exact mul_comm _ _
        linarith
    have hlhs : 0 ≤ ∑ u : α, (ρ.real {(u, v)} - (P.map V).real {v} * q v u) := by
      rw [Finset.sum_sub_distrib, sum_joint_real_eq_marg hU hV v, ← Finset.mul_sum]
      nlinarith [hq_sum v]
    have hrhs : ∑ u : α, ρ.real {(u, v)} *
        (Real.log (condProbReal U V P u v) - Real.log (q v u)) =
        (∑ u : α, ρ.real {(u, v)} * Real.log (condProbReal U V P u v)) -
          (∑ u : α, ρ.real {(u, v)} * Real.log (q v u)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ by ring
    linarith

/-- Appendix B, Eq. (53): Conditional entropy of $\widehat{Z}_k$ given $\widehat{Z}^k$ is
upper-bounded by the cross-entropy against the autoregressive prior $r_\psi$:
$H(\widehat{Z}_k \mid \widehat{Z}^k) \le
  -\mathbb{E}_P[\log r_\psi(\widehat{Z}_k \mid \widehat{Z}^k)]$. -/
theorem condEntropy_rx_le_neg_expect_log_prior
    {Zhat_seq : ℕ → Ω → Zhat} {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZhat : ∀ i ≤ k, AEMeasurable (Zhat_seq i) P)
    {priorR : (Fin k → Zhat) → Zhat → ℝ}
    (hr_pos : ∀ zpref z, 0 < priorR zpref z)
    (hr_sum : ∀ zpref, ∑ z : Zhat, priorR zpref z ≤ 1) :
    condEntropyRVReal (Zhat_seq k) (prefixTuple Zhat_seq k) P ≤
      -∫ ω, Real.log (priorR (prefixTuple Zhat_seq k ω) (Zhat_seq k ω)) ∂P :=
  condEntropyRVReal_le_neg_integral_log
    (hZhat k le_rfl)
    (aemeasurable_prefixTuple fun i hi ↦ hZhat i (by omega))
    hr_pos hr_sum

/-- Appendix B, Eq. (56): When the causal semantic encoder $\mathcal{A}_\theta$ realizes the
conditional distribution $P(\widehat{Z}_k \mid X^{k+1}, \widehat{Z}^k)$,
$H(\widehat{Z}_k \mid X^{k+1}, \widehat{Z}^k) =
  -\mathbb{E}_P[\log \mathcal{A}_\theta(\widehat{Z}_k \mid X^{k+1}, \widehat{Z}^k)]$. -/
theorem condEntropy_rx_given_src_eq_neg_expect_log_enc
    {X_seq : ℕ → Ω → X} {Zhat_seq : ℕ → Ω → Zhat} {k : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i ≤ k, AEMeasurable (X_seq i) P)
    (hZhat : ∀ i ≤ k, AEMeasurable (Zhat_seq i) P)
    {encA : (Fin (k + 1) → X) → (Fin k → Zhat) → Zhat → ℝ}
    (henc_eq : ∀ ω,
      encA (prefixTuple X_seq (k + 1) ω) (prefixTuple Zhat_seq k ω) (Zhat_seq k ω) =
        condProbReal (Zhat_seq k)
          (fun ω' ↦ (prefixTuple X_seq (k + 1) ω', prefixTuple Zhat_seq k ω')) P
          (Zhat_seq k ω) (prefixTuple X_seq (k + 1) ω, prefixTuple Zhat_seq k ω)) :
    condEntropyRVReal (Zhat_seq k)
        (fun ω ↦ (prefixTuple X_seq (k + 1) ω, prefixTuple Zhat_seq k ω)) P =
      -∫ ω, Real.log
        (encA (prefixTuple X_seq (k + 1) ω) (prefixTuple Zhat_seq k ω) (Zhat_seq k ω)) ∂P := by
  rw [condEntropyRVReal_eq_neg_integral_log_condProb
    (hZhat k le_rfl)
    ((aemeasurable_prefixTuple fun i hi ↦ hX i (by omega)).prodMk
      (aemeasurable_prefixTuple fun i hi ↦ hZhat i (by omega)))]
  congr 2
  ext ω
  rw [henc_eq ω]

/-- Appendix B, Eqs. (59)–(62): Under the target sufficiency conditional independence
$Y_k \perp\!\!\!\perp Y^k \mid \widehat{Z}^{k+1}$,
$H(\widehat{Z}_k \mid Y^{k+1}, \widehat{Z}^k) - H(\widehat{Z}_k \mid \widehat{Z}^k) \le
  -\mathbb{E}_P[\log \mathcal{B}_\phi(Y_k \mid \widehat{Z}^{k+1})]$. -/
theorem condEntropy_rx_given_target_sub_le
    {Y_seq : ℕ → Ω → Y} {Zhat_seq : ℕ → Ω → Zhat} {k : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : ∀ i ≤ k, AEMeasurable (Y_seq i) P)
    (hZhat : ∀ i ≤ k, AEMeasurable (Zhat_seq i) P)
    (hsuff : condMutualInfoRVReal (Y_seq k) (prefixTuple Y_seq k)
      (prefixTuple Zhat_seq (k + 1)) P = 0)
    {decB : (Fin (k + 1) → Zhat) → Y → ℝ}
    (hdec_pos : ∀ zpref1 y, 0 < decB zpref1 y)
    (hdec_sum : ∀ zpref1, ∑ y : Y, decB zpref1 y ≤ 1) :
    condEntropyRVReal (Zhat_seq k)
        (fun ω ↦ (prefixTuple Y_seq (k + 1) ω, prefixTuple Zhat_seq k ω)) P -
      condEntropyRVReal (Zhat_seq k) (prefixTuple Zhat_seq k) P ≤
      -∫ ω, Real.log (decB (prefixTuple Zhat_seq (k + 1) ω) (Y_seq k ω)) ∂P := by
  have hYk := hY k le_rfl
  have hYpref : AEMeasurable (prefixTuple Y_seq k) P :=
    aemeasurable_prefixTuple (k := k) fun i hi ↦ hY i (by omega)
  have hYk1 : AEMeasurable (prefixTuple Y_seq (k + 1)) P :=
    aemeasurable_prefixTuple (k := k + 1) fun i hi ↦ hY i (by omega)
  have hZhatk := hZhat k le_rfl
  have hZhatpref : AEMeasurable (prefixTuple Zhat_seq k) P :=
    aemeasurable_prefixTuple (k := k) fun i hi ↦ hZhat i (by omega)
  have hZhatk1 : AEMeasurable (prefixTuple Zhat_seq (k + 1)) P :=
    aemeasurable_prefixTuple (k := k + 1) fun i hi ↦ hZhat i (by omega)
  have hpair1 : condEntropyRVReal (fun ω ↦ (prefixTuple Y_seq (k + 1) ω, Zhat_seq k ω))
      (prefixTuple Zhat_seq k) P =
      condEntropyRVReal (Zhat_seq k) (prefixTuple Zhat_seq k) P +
        condEntropyRVReal (prefixTuple Y_seq (k + 1))
          (fun ω ↦ (Zhat_seq k ω, prefixTuple Zhat_seq k ω)) P :=
    condEntropyRVReal_prod_left hYk1 hZhatk hZhatpref
  have hpair2 : condEntropyRVReal (fun ω ↦ (prefixTuple Y_seq (k + 1) ω, Zhat_seq k ω))
      (prefixTuple Zhat_seq k) P =
      condEntropyRVReal (prefixTuple Y_seq (k + 1)) (prefixTuple Zhat_seq k) P +
        condEntropyRVReal (Zhat_seq k)
          (fun ω ↦ (prefixTuple Y_seq (k + 1) ω, prefixTuple Zhat_seq k ω)) P := by
    have hcomm : condEntropyRVReal (fun ω ↦ (prefixTuple Y_seq (k + 1) ω, Zhat_seq k ω))
        (prefixTuple Zhat_seq k) P =
        condEntropyRVReal (fun ω ↦ (Zhat_seq k ω, prefixTuple Y_seq (k + 1) ω))
          (prefixTuple Zhat_seq k) P := by
      change condEntropyRVReal (fun ω ↦ (prefixTuple Y_seq (k + 1) ω, Zhat_seq k ω))
        (prefixTuple Zhat_seq k) P =
        condEntropyRVReal (MeasurableEquiv.prodComm ∘
          fun ω ↦ (prefixTuple Y_seq (k + 1) ω, Zhat_seq k ω)) (prefixTuple Zhat_seq k) P
      exact (condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm
        (hYk1.prodMk hZhatk) hZhatpref).symm
    rw [hcomm]
    exact condEntropyRVReal_prod_left hZhatk hYk1 hZhatpref
  have hZhat_comp : prefixTuple Zhat_seq (k + 1) =
      (prefixTupleSuccEquiv Zhat k).symm ∘ fun ω ↦ (Zhat_seq k ω, prefixTuple Zhat_seq k ω) := by
    ext ω j
    exact congrArg (fun f ↦ f j)
      (((prefixTupleSuccEquiv Zhat k).symm_apply_eq).2
        (prefixTupleSuccEquiv_prefixTuple Zhat_seq k ω).symm).symm
  have hY_comp : prefixTuple Y_seq (k + 1) =
      (prefixTupleSuccEquiv Y k).symm ∘ fun ω ↦ (Y_seq k ω, prefixTuple Y_seq k ω) := by
    ext ω j
    exact congrArg (fun f ↦ f j)
      (((prefixTupleSuccEquiv Y k).symm_apply_eq).2
        (prefixTupleSuccEquiv_prefixTuple Y_seq k ω).symm).symm
  have hYk1_given_Zhatk1 : condEntropyRVReal (prefixTuple Y_seq (k + 1))
      (fun ω ↦ (Zhat_seq k ω, prefixTuple Zhat_seq k ω)) P =
      condEntropyRVReal (prefixTuple Y_seq (k + 1)) (prefixTuple Zhat_seq (k + 1)) P := by
    rw [hZhat_comp]
    exact (condEntropyRVReal_comp_equiv_right (prefixTupleSuccEquiv Zhat k).symm hYk1
      (hZhatk.prodMk hZhatpref)).symm
  have hYk1_split : condEntropyRVReal (prefixTuple Y_seq (k + 1)) (prefixTuple Zhat_seq (k + 1)) P =
      condEntropyRVReal (prefixTuple Y_seq k) (prefixTuple Zhat_seq (k + 1)) P +
        condEntropyRVReal (Y_seq k)
          (fun ω ↦ (prefixTuple Y_seq k ω, prefixTuple Zhat_seq (k + 1) ω)) P := by
    rw [hY_comp, condEntropyRVReal_comp_equiv_left (prefixTupleSuccEquiv Y k).symm
      (hYk.prodMk hYpref) hZhatk1]
    exact condEntropyRVReal_prod_left hYk hYpref hZhatk1
  have hYk1_prior_split : condEntropyRVReal (prefixTuple Y_seq (k + 1)) (prefixTuple Zhat_seq k) P =
      condEntropyRVReal (prefixTuple Y_seq k) (prefixTuple Zhat_seq k) P +
        condEntropyRVReal (Y_seq k)
          (fun ω ↦ (prefixTuple Y_seq k ω, prefixTuple Zhat_seq k ω)) P := by
    rw [hY_comp, condEntropyRVReal_comp_equiv_left (prefixTupleSuccEquiv Y k).symm
      (hYk.prodMk hYpref) hZhatpref]
    exact condEntropyRVReal_prod_left hYk hYpref hZhatpref
  have hsuff_eq : condEntropyRVReal (Y_seq k)
      (fun ω ↦ (prefixTuple Y_seq k ω, prefixTuple Zhat_seq (k + 1) ω)) P =
      condEntropyRVReal (Y_seq k) (prefixTuple Zhat_seq (k + 1)) P := by
    rw [condMutualInfoRVReal_eq_cond_sub hYk hYpref hZhatk1] at hsuff
    linarith
  have hmono_Ypref : condEntropyRVReal (prefixTuple Y_seq k) (prefixTuple Zhat_seq (k + 1)) P ≤
      condEntropyRVReal (prefixTuple Y_seq k) (prefixTuple Zhat_seq k) P := by
    rw [hZhat_comp, condEntropyRVReal_comp_equiv_right (prefixTupleSuccEquiv Zhat k).symm hYpref
      (hZhatk.prodMk hZhatpref)]
    exact condEntropyRVReal_prod_right_le hYpref hZhatk hZhatpref
  have hnonneg_Yk : 0 ≤ condEntropyRVReal (Y_seq k)
      (fun ω ↦ (prefixTuple Y_seq k ω, prefixTuple Zhat_seq k ω)) P :=
    condEntropyRVReal_nonneg _ _ _
  have hgibbs : condEntropyRVReal (Y_seq k) (prefixTuple Zhat_seq (k + 1)) P ≤
      -∫ ω, Real.log (decB (prefixTuple Zhat_seq (k + 1) ω) (Y_seq k ω)) ∂P :=
    condEntropyRVReal_le_neg_integral_log hYk hZhatk1 hdec_pos hdec_sum
  linarith

/-- **Theorem 2 (Variational Upper Bound on the DIB Objective, Eq. 21)**:
For any $\beta \ge 0$, causal semantic encoder $\mathcal{A}_\theta$, variational decoder
$\mathcal{B}_\phi$, and autoregressive prior $r_\psi$,
$$\mathcal{L}_{\mathrm{DIB}} \le \mathcal{L}_{\mathrm{VDIB}}.$$ -/
theorem dibObjective_le_vdibObjective
    {Y_seq : ℕ → Ω → Y} {X_seq : ℕ → Ω → X} {Zhat_seq : ℕ → Ω → Zhat}
    {n : ℕ} {β : ℝ} (hβ : 0 ≤ β) {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : ∀ i < n, AEMeasurable (Y_seq i) P)
    (hX : ∀ i < n, AEMeasurable (X_seq i) P)
    (hZhat : ∀ i < n, AEMeasurable (Zhat_seq i) P)
    (hsuff : ∀ k < n, condMutualInfoRVReal (Y_seq k) (prefixTuple Y_seq k)
      (prefixTuple Zhat_seq (k + 1)) P = 0)
    {encA : ∀ k : ℕ, (Fin (k + 1) → X) → (Fin k → Zhat) → Zhat → ℝ}
    {decB : ∀ k : ℕ, (Fin (k + 1) → Zhat) → Y → ℝ}
    {priorR : ∀ k : ℕ, (Fin k → Zhat) → Zhat → ℝ}
    (henc_eq : ∀ k < n, ∀ ω,
      encA k (prefixTuple X_seq (k + 1) ω) (prefixTuple Zhat_seq k ω) (Zhat_seq k ω) =
        condProbReal (Zhat_seq k)
          (fun ω' ↦ (prefixTuple X_seq (k + 1) ω', prefixTuple Zhat_seq k ω')) P
          (Zhat_seq k ω) (prefixTuple X_seq (k + 1) ω, prefixTuple Zhat_seq k ω))
    (hdec_pos : ∀ k < n, ∀ zpref1 y, 0 < decB k zpref1 y)
    (hdec_sum : ∀ k < n, ∀ zpref1, ∑ y : Y, decB k zpref1 y ≤ 1)
    (hr_pos : ∀ k < n, ∀ zpref z, 0 < priorR k zpref z)
    (hr_sum : ∀ k < n, ∀ zpref, ∑ z : Zhat, priorR k zpref z ≤ 1) :
    dibObjective Y_seq X_seq Zhat_seq n β P ≤
      vdibObjective Y_seq X_seq Zhat_seq encA decB priorR n β P := by
  rw [dibObjective_eq_sum_condEntropy hY hX hZhat, vdibObjective_def]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hY_k : ∀ i ≤ k, AEMeasurable (Y_seq i) P := fun i hi ↦ hY i (by omega)
  have hX_k : ∀ i ≤ k, AEMeasurable (X_seq i) P := fun i hi ↦ hX i (by omega)
  have hZhat_k : ∀ i ≤ k, AEMeasurable (Zhat_seq i) P := fun i hi ↦ hZhat i (by omega)
  have h1 := condEntropy_rx_given_target_sub_le hY_k hZhat_k (hsuff k hk)
    (hdec_pos k hk) (hdec_sum k hk)
  have h2 := condEntropy_rx_le_neg_expect_log_prior hZhat_k (hr_pos k hk) (hr_sum k hk)
  have h3 := condEntropy_rx_given_src_eq_neg_expect_log_enc hX_k hZhat_k (henc_eq k hk)
  have hint_log : (∫ ω, Real.log
      (encA k (prefixTuple X_seq (k + 1) ω) (prefixTuple Zhat_seq k ω) (Zhat_seq k ω) /
        priorR k (prefixTuple Zhat_seq k ω) (Zhat_seq k ω)) ∂P) =
      (∫ ω, Real.log
        (encA k (prefixTuple X_seq (k + 1) ω) (prefixTuple Zhat_seq k ω) (Zhat_seq k ω)) ∂P) -
      (∫ ω, Real.log
        (priorR k (prefixTuple Zhat_seq k ω) (Zhat_seq k ω)) ∂P) := by
    let U : Ω → Zhat := Zhat_seq k
    let V : Ω → (Fin (k + 1) → X) × (Fin k → Zhat) :=
      fun ω ↦ (prefixTuple X_seq (k + 1) ω, prefixTuple Zhat_seq k ω)
    have hUk : AEMeasurable U P := hZhat_k k le_rfl
    have hVk : AEMeasurable V P :=
      (aemeasurable_prefixTuple (k := k + 1) fun i hi ↦ hX_k i (Nat.lt_succ_iff.1 hi)).prodMk
        (aemeasurable_prefixTuple (k := k) fun i hi ↦ hZhat_k i hi.le)
    rw [integral_pair_eq_sum_real hUk hVk
        (fun u v ↦ Real.log (encA k v.1 v.2 u / priorR k v.2 u)),
      integral_pair_eq_sum_real hUk hVk (fun u v ↦ Real.log (encA k v.1 v.2 u)),
      integral_pair_eq_sum_real hUk hVk (fun u v ↦ Real.log (priorR k v.2 u)),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    set ρ := P.map fun ω ↦ (U ω, V ω)
    by_cases hjoint : ρ.real {(u, v)} = 0
    · rw [hjoint, zero_mul, zero_mul, zero_mul, sub_zero]
    · have hjoint_pos : 0 < ρ.real {(u, v)} :=
        lt_of_le_of_ne measureReal_nonneg (Ne.symm hjoint)
      have hmeas_ne : ρ {(u, v)} ≠ 0 := by
        intro hz
        apply hjoint
        simp [Measure.real, hz]
      have hexists : ∃ ω : Ω, (U ω, V ω) = (u, v) := by
        by_contra hnone
        push Not at hnone
        have hae : ∀ᵐ x ∂ρ, x ≠ (u, v) :=
          (MeasureTheory.ae_map_iff (hUk.prodMk hVk)
            (measurableSet_singleton (u, v)).compl).2 (Filter.Eventually.of_forall hnone)
        have hsing : ρ {(u, v)} = 0 := by
          have hset : ({a : Zhat × ((Fin (k + 1) → X) × (Fin k → Zhat)) | ¬a ≠ (u, v)} : Set _) =
              {(u, v)} := by
            ext x; simp
          simpa [hset] using MeasureTheory.ae_iff.1 hae
        exact hmeas_ne hsing
      obtain ⟨ω, hω⟩ := hexists
      have hUω : U ω = u := congrArg Prod.fst hω
      have hVω : V ω = v := congrArg Prod.snd hω
      have henc_val : encA k v.1 v.2 u = condProbReal U V P u v := by
        have h := henc_eq k hk ω
        dsimp only [U, V] at hUω hVω ⊢
        rw [← hUω, ← hVω]
        exact h
      have hmarg_ge : ρ.real {(u, v)} ≤ (P.map V).real {v} := by
        rw [← sum_joint_real_eq_marg hUk hVk v]
        exact Finset.single_le_sum (f := fun u' ↦ ρ.real {(u', v)})
          (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ u)
      have hmarg_pos : 0 < (P.map V).real {v} := lt_of_lt_of_le hjoint_pos hmarg_ge
      have henc_pos : 0 < encA k v.1 v.2 u := by
        rw [henc_val, condProbReal_def]
        exact div_pos hjoint_pos hmarg_pos
      rw [Real.log_div henc_pos.ne' (hr_pos k hk v.2 u).ne']
      ring
  have hbeta_term : β * (condEntropyRVReal (Zhat_seq k) (prefixTuple Zhat_seq k) P -
      condEntropyRVReal (Zhat_seq k)
        (fun ω ↦ (prefixTuple X_seq (k + 1) ω, prefixTuple Zhat_seq k ω)) P) ≤
      β * ∫ ω, Real.log
        (encA k (prefixTuple X_seq (k + 1) ω) (prefixTuple Zhat_seq k ω) (Zhat_seq k ω) /
          priorR k (prefixTuple Zhat_seq k ω) (Zhat_seq k ω)) ∂P := by
    refine mul_le_mul_of_nonneg_left ?_ hβ
    linarith
  have hterm : (β - 1) * condEntropyRVReal (Zhat_seq k) (prefixTuple Zhat_seq k) P +
      condEntropyRVReal (Zhat_seq k)
        (fun ω ↦ (prefixTuple Y_seq (k + 1) ω, prefixTuple Zhat_seq k ω)) P -
      β * condEntropyRVReal (Zhat_seq k)
        (fun ω ↦ (prefixTuple X_seq (k + 1) ω, prefixTuple Zhat_seq k ω)) P =
      (condEntropyRVReal (Zhat_seq k)
          (fun ω ↦ (prefixTuple Y_seq (k + 1) ω, prefixTuple Zhat_seq k ω)) P -
        condEntropyRVReal (Zhat_seq k) (prefixTuple Zhat_seq k) P) +
      β * (condEntropyRVReal (Zhat_seq k) (prefixTuple Zhat_seq k) P -
        condEntropyRVReal (Zhat_seq k)
          (fun ω ↦ (prefixTuple X_seq (k + 1) ω, prefixTuple Zhat_seq k ω)) P) := by ring
  rw [hterm]
  rw [integral_neg]
  exact add_le_add h1 hbeta_term

end VariationalBoundTheorem2

section MonteCarloAndStateSpace

variable {Ω Y X Zhat : Type*} [MeasurableSpace Ω]

/-- **Unbiasedness of the Monte Carlo Estimator of $\mathcal{L}_{\mathrm{VDIB}}$ (Eq. 24)**:
when `0 < N`, `0 < M`, and every sample tuple `(xSample i, ySample i, zhatSample i j)` is
identically distributed with `(X_seq, Y_seq, Zhat_seq)` under `P`, the expectation of
`vdibMonteCarloEstimator` equals `vdibObjective`. -/
theorem expectation_vdibMonteCarloEstimator_eq
    {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {P : Measure Ω}
    {Y_seq : ℕ → Ω → Y} {X_seq : ℕ → Ω → X} {Zhat_seq : ℕ → Ω → Zhat}
    {xSample : Fin N → Ω → ℕ → X} {ySample : Fin N → Ω → ℕ → Y}
    {zhatSample : Fin N → Fin M → Ω → ℕ → Zhat}
    (encA : ∀ k : ℕ, (Fin (k + 1) → X) → (Fin k → Zhat) → Zhat → ℝ)
    (decB : ∀ k : ℕ, (Fin (k + 1) → Zhat) → Y → ℝ)
    (priorR : ∀ k : ℕ, (Fin k → Zhat) → Zhat → ℝ)
    (n : ℕ) (β : ℝ)
    (hint : ∀ (k : ℕ) (i : Fin N) (j : Fin M),
      Integrable (fun ω ↦
        -Real.log (decB k (fun t : Fin (k + 1) ↦ zhatSample i j ω t.1) (ySample i ω k)) +
          β * Real.log
            (encA k (fun t : Fin (k + 1) ↦ xSample i ω t.1)
              (fun t : Fin k ↦ zhatSample i j ω t.1) (zhatSample i j ω k) /
              priorR k (fun t : Fin k ↦ zhatSample i j ω t.1) (zhatSample i j ω k))) P)
    (hid : ∀ (k : ℕ) (i : Fin N) (j : Fin M),
      (∫ ω,
        (-Real.log (decB k (fun t : Fin (k + 1) ↦ zhatSample i j ω t.1) (ySample i ω k)) +
          β * Real.log
            (encA k (fun t : Fin (k + 1) ↦ xSample i ω t.1)
              (fun t : Fin k ↦ zhatSample i j ω t.1) (zhatSample i j ω k) /
              priorR k (fun t : Fin k ↦ zhatSample i j ω t.1) (zhatSample i j ω k))) ∂P) =
      (∫ ω, -Real.log (decB k (prefixTuple Zhat_seq (k + 1) ω) (Y_seq k ω)) ∂P +
        β * ∫ ω, Real.log
          (encA k (prefixTuple X_seq (k + 1) ω) (prefixTuple Zhat_seq k ω) (Zhat_seq k ω) /
            priorR k (prefixTuple Zhat_seq k ω) (Zhat_seq k ω)) ∂P)) :
    (∫ ω, vdibMonteCarloEstimator
      (fun i ↦ xSample i ω) (fun i ↦ ySample i ω) (fun i j ↦ zhatSample i j ω)
      encA decB priorR n β ∂P) =
      vdibObjective Y_seq X_seq Zhat_seq encA decB priorR n β P := by
  simp_rw [vdibMonteCarloEstimator_def, vdibObjective_def]
  rw [integral_const_mul]
  have hsum_int :
      (∫ ω, ∑ k ∈ Finset.range n, ∑ i : Fin N, ∑ j : Fin M,
        (-Real.log (decB k (fun t : Fin (k + 1) ↦ zhatSample i j ω t.1) (ySample i ω k)) +
          β * Real.log
            (encA k (fun t : Fin (k + 1) ↦ xSample i ω t.1)
              (fun t : Fin k ↦ zhatSample i j ω t.1) (zhatSample i j ω k) /
              priorR k (fun t : Fin k ↦ zhatSample i j ω t.1) (zhatSample i j ω k))) ∂P) =
      ∑ k ∈ Finset.range n, ∑ i : Fin N, ∑ j : Fin M,
        ∫ ω,
          (-Real.log (decB k (fun t : Fin (k + 1) ↦ zhatSample i j ω t.1) (ySample i ω k)) +
            β * Real.log
              (encA k (fun t : Fin (k + 1) ↦ xSample i ω t.1)
                (fun t : Fin k ↦ zhatSample i j ω t.1) (zhatSample i j ω k) /
                priorR k (fun t : Fin k ↦ zhatSample i j ω t.1) (zhatSample i j ω k))) ∂P := by
    rw [integral_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ hint k i j]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hint k i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact integral_finsetSum _ fun j _ ↦ hint k i j
  rw [hsum_int]
  simp_rw [hid, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  field_simp [hN_ne, hM_ne]

/-- **Causal Linear Convolution Unrolling of Mamba State-Space Memory (Eqs. 26 & 32)**:
The linear recurrence $m_0 = 0$, $m_{k+1} = A m_k + B u_k$ unrolls explicitly to
$$m_k = \sum_{j=0}^{k-1} A^{k - 1 - j} B u_j.$$ -/
theorem ssmMemoryUpdate_eq_sum {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) (k : ℕ) :
    ssmMemoryUpdate A B u k =
      ∑ j ∈ Finset.range k, (A ^ (k - 1 - j)).mulVec (B.mulVec (u j)) := by
  induction k with
  | zero => simp
  | succ r ih =>
    rw [ssmMemoryUpdate_succ, ih, Matrix.mulVec_sum, Finset.sum_range_succ,
      Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mulVec]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hexp : r - j = (r - 1 - j) + 1 := by omega
    rw [hexp, pow_succ', Matrix.mulVec_mulVec]

/-- **Causal Linear Convolution Unrolling of Mamba State-Space Output (Eqs. 27 & 33)**:
The state-space readout $y_k = C m_{k+1}$ unrolls explicitly to
$$y_k = \sum_{j=0}^{k} C A^{k - j} B u_j.$$ -/
theorem ssmOutput_eq_sum {d m p : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin d) ℝ) (u : ℕ → Fin m → ℝ) (k : ℕ) :
    ssmOutput C (ssmMemoryUpdate A B u) k =
      ∑ j ∈ Finset.range (k + 1), C.mulVec ((A ^ (k - j)).mulVec (B.mulVec (u j))) := by
  rw [ssmOutput_def, ssmMemoryUpdate_eq_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.add_sub_cancel]

end MonteCarloAndStateSpace

section NonVacuityWitness

private def witnessPairMeasure : Measure (Bool × Bool) :=
  uniformBoolMeasure.prod uniformBoolMeasure

private instance instIsProbWitnessPairMeasure : IsProbabilityMeasure witnessPairMeasure := by
  dsimp [witnessPairMeasure]; infer_instance

private def witnessTargetSeq : ℕ → Bool × Bool → Bool
  | 0, ω => ω.1
  | _ + 1, _ => false

private def witnessChanSeq : ℕ → Bool × Bool → Bool
  | 0, ω => ω.1
  | _ + 1, ω => ω.2

private lemma witness_shannonEntropy_fst :
    shannonEntropyRVReal (fun ω : Bool × Bool ↦ ω.1) witnessPairMeasure = Real.log 2 := by
  have hfst : witnessPairMeasure.map (fun ω : Bool × Bool ↦ ω.1) = uniformBoolMeasure := by
    change (uniformBoolMeasure.prod uniformBoolMeasure).map Prod.fst = uniformBoolMeasure
    exact Measure.fst_prod
  rw [shannonEntropyRVReal_def, hfst, shannonEntropyReal_def, Fintype.sum_bool]
  simp only [Measure.real, uniformBoolMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    Real.negMulLog, Real.log_inv]
  ring

private lemma witness_shannonEntropy_snd :
    shannonEntropyRVReal (fun ω : Bool × Bool ↦ ω.2) witnessPairMeasure = Real.log 2 := by
  have hsnd : witnessPairMeasure.map (fun ω : Bool × Bool ↦ ω.2) = uniformBoolMeasure := by
    change (uniformBoolMeasure.prod uniformBoolMeasure).map Prod.snd = uniformBoolMeasure
    exact Measure.snd_prod
  rw [shannonEntropyRVReal_def, hsnd, shannonEntropyReal_def, Fintype.sum_bool]
  simp only [Measure.real, uniformBoolMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    Real.negMulLog, Real.log_inv]
  ring

private lemma witness_prefix0_const (S : ℕ → Bool × Bool → Bool) :
    prefixTuple S 0 = fun _ : Bool × Bool ↦ (fun i : Fin 0 ↦ (Fin.elim0 i : Bool)) := by
  ext ω i; exact Fin.elim0 i

private lemma witness_prefix1_fst :
    prefixTuple witnessChanSeq 1 =
      (MeasurableEquiv.funUnique (Fin 1) Bool).symm ∘ (fun ω : Bool × Bool ↦ ω.1) := by
  ext ω i; fin_cases i; rfl

/-- **Joint non-vacuity and strict-separation witness for Theorem 1**:
there exists a non-degenerate binary streaming process `(Y, X, Z, \widehat{Z})` over `n = 2`
steps satisfying `IsCausalCommChain` with strict directed information inequalities
$0 < I(Y^2 \to \widehat{Z}^2) < I(X^2 \to \widehat{Z}^2) < 2 \cdot C$. -/
theorem exists_strict_dib_chain_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y_seq X_seq Z_seq Zhat_seq : ℕ → Ω → Bool) (C : ℝ),
      (∀ i < 2, Measurable (Y_seq i)) ∧
      (∀ i < 2, Measurable (X_seq i)) ∧
      (∀ i < 2, Measurable (Z_seq i)) ∧
      (∀ i < 2, Measurable (Zhat_seq i)) ∧
      IsCausalCommChain Y_seq X_seq Z_seq Zhat_seq 2 P ∧
      (∀ k < 2, (mutualInfoRV (Zhat_seq k) (Z_seq k) P).toReal ≤ C) ∧
      0 < directedInfoRVReal Y_seq Zhat_seq 2 P ∧
      directedInfoRVReal Y_seq Zhat_seq 2 P < directedInfoRVReal X_seq Zhat_seq 2 P ∧
      directedInfoRVReal X_seq Zhat_seq 2 P < 2 * C := by
  have hY : ∀ i < 2, Measurable (witnessTargetSeq i) := by
    intro i hi; rcases i with _ | _ | i <;> [exact measurable_fst; exact measurable_const; omega]
  have hC : ∀ i < 2, Measurable (witnessChanSeq i) := by
    intro i hi; rcases i with _ | _ | i <;> [exact measurable_fst; exact measurable_snd; omega]
  have hC0eq : witnessChanSeq 0 = fun ω : Bool × Bool ↦ ω.1 := rfl
  have hC1eq : witnessChanSeq 1 = fun ω : Bool × Bool ↦ ω.2 := rfl
  have hC0a : AEMeasurable (witnessChanSeq 0) witnessPairMeasure :=
    (hC 0 (by omega)).aemeasurable
  have hC1a : AEMeasurable (witnessChanSeq 1) witnessPairMeasure :=
    (hC 1 (by omega)).aemeasurable
  have hYp1 : AEMeasurable (prefixTuple witnessTargetSeq 1) witnessPairMeasure :=
    aemeasurable_prefixTuple (k := 1) fun i hi ↦ (hY i (by omega)).aemeasurable
  have hYp2 : AEMeasurable (prefixTuple witnessTargetSeq 2) witnessPairMeasure :=
    aemeasurable_prefixTuple (k := 2) fun i hi ↦ (hY i (by omega)).aemeasurable
  have hCp0 : AEMeasurable (prefixTuple witnessChanSeq 0) witnessPairMeasure :=
    aemeasurable_prefixTuple (k := 0) fun i hi ↦ by omega
  have hCp1 : AEMeasurable (prefixTuple witnessChanSeq 1) witnessPairMeasure :=
    aemeasurable_prefixTuple (k := 1) fun i hi ↦ (hC i (by omega)).aemeasurable
  have hCp2 : AEMeasurable (prefixTuple witnessChanSeq 2) witnessPairMeasure :=
    aemeasurable_prefixTuple (k := 2) fun i hi ↦ (hC i (by omega)).aemeasurable
  have hchain : IsCausalCommChain witnessTargetSeq witnessChanSeq witnessChanSeq witnessChanSeq 2
      witnessPairMeasure := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk
      rcases k with _ | _ | k
      · rw [condMutualInfoRVReal_comm hYp1 hC0a (hCp1.prodMk hCp0),
          condMutualInfoRVReal_eq_cond_sub hC0a hYp1 (hCp1.prodMk hCp0)]
        have h1 : condEntropyRVReal (witnessChanSeq 0)
            (fun ω ↦ (prefixTuple witnessChanSeq 1 ω, prefixTuple witnessChanSeq 0 ω))
            witnessPairMeasure = 0 := by
          let g : (Fin 1 → Bool) × (Fin 0 → Bool) → Bool :=
            fun p ↦ p.1 (⟨0, by omega⟩ : Fin 1)
          have hf : witnessChanSeq 0 =
              g ∘ fun ω ↦ (prefixTuple witnessChanSeq 1 ω, prefixTuple witnessChanSeq 0 ω) := rfl
          rw [hf]
          exact condEntropyRVReal_comp_self (g := g)
            ((measurable_pi_apply (⟨0, by omega⟩ : Fin 1)).comp measurable_fst)
            (hCp1.prodMk hCp0)
        have h2 : condEntropyRVReal (witnessChanSeq 0)
            (fun ω ↦ (prefixTuple witnessTargetSeq 1 ω,
              (prefixTuple witnessChanSeq 1 ω, prefixTuple witnessChanSeq 0 ω)))
            witnessPairMeasure = 0 := by
          let g : (Fin 1 → Bool) × ((Fin 1 → Bool) × (Fin 0 → Bool)) → Bool :=
            fun p ↦ p.2.1 (⟨0, by omega⟩ : Fin 1)
          have hf : witnessChanSeq 0 =
              g ∘ fun ω ↦ (prefixTuple witnessTargetSeq 1 ω,
                (prefixTuple witnessChanSeq 1 ω, prefixTuple witnessChanSeq 0 ω)) := rfl
          rw [hf]
          exact condEntropyRVReal_comp_self (g := g)
            ((measurable_pi_apply (⟨0, by omega⟩ : Fin 1)).comp
              (measurable_fst.comp measurable_snd))
            (hYp1.prodMk (hCp1.prodMk hCp0))
        rw [h1, h2, sub_self]
      · rw [condMutualInfoRVReal_comm hYp2 hC1a (hCp2.prodMk hCp1),
          condMutualInfoRVReal_eq_cond_sub hC1a hYp2 (hCp2.prodMk hCp1)]
        have h1 : condEntropyRVReal (witnessChanSeq 1)
            (fun ω ↦ (prefixTuple witnessChanSeq 2 ω, prefixTuple witnessChanSeq 1 ω))
            witnessPairMeasure = 0 := by
          let g : (Fin 2 → Bool) × (Fin 1 → Bool) → Bool :=
            fun p ↦ p.1 (⟨1, by omega⟩ : Fin 2)
          have hf : witnessChanSeq 1 =
              g ∘ fun ω ↦ (prefixTuple witnessChanSeq 2 ω, prefixTuple witnessChanSeq 1 ω) := rfl
          rw [hf]
          exact condEntropyRVReal_comp_self (g := g)
            ((measurable_pi_apply (⟨1, by omega⟩ : Fin 2)).comp measurable_fst)
            (hCp2.prodMk hCp1)
        have h2 : condEntropyRVReal (witnessChanSeq 1)
            (fun ω ↦ (prefixTuple witnessTargetSeq 2 ω,
              (prefixTuple witnessChanSeq 2 ω, prefixTuple witnessChanSeq 1 ω)))
            witnessPairMeasure = 0 := by
          let g : (Fin 2 → Bool) × ((Fin 2 → Bool) × (Fin 1 → Bool)) → Bool :=
            fun p ↦ p.2.1 (⟨1, by omega⟩ : Fin 2)
          have hf : witnessChanSeq 1 =
              g ∘ fun ω ↦ (prefixTuple witnessTargetSeq 2 ω,
                (prefixTuple witnessChanSeq 2 ω, prefixTuple witnessChanSeq 1 ω)) := rfl
          rw [hf]
          exact condEntropyRVReal_comp_self (g := g)
            ((measurable_pi_apply (⟨1, by omega⟩ : Fin 2)).comp
              (measurable_fst.comp measurable_snd))
            (hYp2.prodMk (hCp2.prodMk hCp1))
        rw [h1, h2, sub_self]
      · omega
    · intro k hk
      rcases k with _ | _ | k
      · rw [condMutualInfoRVReal_comm hCp1 hC0a (hCp1.prodMk hCp0),
          condMutualInfoRVReal_eq_cond_sub hC0a hCp1 (hCp1.prodMk hCp0)]
        have h1 : condEntropyRVReal (witnessChanSeq 0)
            (fun ω ↦ (prefixTuple witnessChanSeq 1 ω, prefixTuple witnessChanSeq 0 ω))
            witnessPairMeasure = 0 := by
          let g : (Fin 1 → Bool) × (Fin 0 → Bool) → Bool :=
            fun p ↦ p.1 (⟨0, by omega⟩ : Fin 1)
          have hf : witnessChanSeq 0 =
              g ∘ fun ω ↦ (prefixTuple witnessChanSeq 1 ω, prefixTuple witnessChanSeq 0 ω) := rfl
          rw [hf]
          exact condEntropyRVReal_comp_self (g := g)
            ((measurable_pi_apply (⟨0, by omega⟩ : Fin 1)).comp measurable_fst)
            (hCp1.prodMk hCp0)
        have h2 : condEntropyRVReal (witnessChanSeq 0)
            (fun ω ↦ (prefixTuple witnessChanSeq 1 ω,
              (prefixTuple witnessChanSeq 1 ω, prefixTuple witnessChanSeq 0 ω)))
            witnessPairMeasure = 0 := by
          let g : (Fin 1 → Bool) × ((Fin 1 → Bool) × (Fin 0 → Bool)) → Bool :=
            fun p ↦ p.2.1 (⟨0, by omega⟩ : Fin 1)
          have hf : witnessChanSeq 0 =
              g ∘ fun ω ↦ (prefixTuple witnessChanSeq 1 ω,
                (prefixTuple witnessChanSeq 1 ω, prefixTuple witnessChanSeq 0 ω)) := rfl
          rw [hf]
          exact condEntropyRVReal_comp_self (g := g)
            ((measurable_pi_apply (⟨0, by omega⟩ : Fin 1)).comp
              (measurable_fst.comp measurable_snd))
            (hCp1.prodMk (hCp1.prodMk hCp0))
        rw [h1, h2, sub_self]
      · rw [condMutualInfoRVReal_comm hCp2 hC1a (hCp2.prodMk hCp1),
          condMutualInfoRVReal_eq_cond_sub hC1a hCp2 (hCp2.prodMk hCp1)]
        have h1 : condEntropyRVReal (witnessChanSeq 1)
            (fun ω ↦ (prefixTuple witnessChanSeq 2 ω, prefixTuple witnessChanSeq 1 ω))
            witnessPairMeasure = 0 := by
          let g : (Fin 2 → Bool) × (Fin 1 → Bool) → Bool :=
            fun p ↦ p.1 (⟨1, by omega⟩ : Fin 2)
          have hf : witnessChanSeq 1 =
              g ∘ fun ω ↦ (prefixTuple witnessChanSeq 2 ω, prefixTuple witnessChanSeq 1 ω) := rfl
          rw [hf]
          exact condEntropyRVReal_comp_self (g := g)
            ((measurable_pi_apply (⟨1, by omega⟩ : Fin 2)).comp measurable_fst)
            (hCp2.prodMk hCp1)
        have h2 : condEntropyRVReal (witnessChanSeq 1)
            (fun ω ↦ (prefixTuple witnessChanSeq 2 ω,
              (prefixTuple witnessChanSeq 2 ω, prefixTuple witnessChanSeq 1 ω)))
            witnessPairMeasure = 0 := by
          let g : (Fin 2 → Bool) × ((Fin 2 → Bool) × (Fin 1 → Bool)) → Bool :=
            fun p ↦ p.2.1 (⟨1, by omega⟩ : Fin 2)
          have hf : witnessChanSeq 1 =
              g ∘ fun ω ↦ (prefixTuple witnessChanSeq 2 ω,
                (prefixTuple witnessChanSeq 2 ω, prefixTuple witnessChanSeq 1 ω)) := rfl
          rw [hf]
          exact condEntropyRVReal_comp_self (g := g)
            ((measurable_pi_apply (⟨1, by omega⟩ : Fin 2)).comp
              (measurable_fst.comp measurable_snd))
            (hCp2.prodMk (hCp2.prodMk hCp1))
        rw [h1, h2, sub_self]
      · omega
    · intro k hk
      rcases k with _ | _ | k
      · rw [condMutualInfoRVReal_comm hCp0 hC0a (hC0a.prodMk hCp0),
          condMutualInfoRVReal_eq_cond_sub hC0a hCp0 (hC0a.prodMk hCp0)]
        have h1 : condEntropyRVReal (witnessChanSeq 0)
            (fun ω ↦ (witnessChanSeq 0 ω, prefixTuple witnessChanSeq 0 ω))
            witnessPairMeasure = 0 := by
          let g : Bool × (Fin 0 → Bool) → Bool := fun p ↦ p.1
          have hf : witnessChanSeq 0 =
              g ∘ fun ω ↦ (witnessChanSeq 0 ω, prefixTuple witnessChanSeq 0 ω) := rfl
          rw [hf]
          exact condEntropyRVReal_comp_self (g := g) measurable_fst (hC0a.prodMk hCp0)
        have h2 : condEntropyRVReal (witnessChanSeq 0)
            (fun ω ↦ (prefixTuple witnessChanSeq 0 ω,
              (witnessChanSeq 0 ω, prefixTuple witnessChanSeq 0 ω)))
            witnessPairMeasure = 0 := by
          let g : (Fin 0 → Bool) × (Bool × (Fin 0 → Bool)) → Bool := fun p ↦ p.2.1
          have hf : witnessChanSeq 0 =
              g ∘ fun ω ↦ (prefixTuple witnessChanSeq 0 ω,
                (witnessChanSeq 0 ω, prefixTuple witnessChanSeq 0 ω)) := rfl
          rw [hf]
          exact condEntropyRVReal_comp_self (g := g)
            (measurable_fst.comp measurable_snd) (hCp0.prodMk (hC0a.prodMk hCp0))
        rw [h1, h2, sub_self]
      · rw [condMutualInfoRVReal_comm hCp1 hC1a (hC1a.prodMk hCp1),
          condMutualInfoRVReal_eq_cond_sub hC1a hCp1 (hC1a.prodMk hCp1)]
        have h1 : condEntropyRVReal (witnessChanSeq 1)
            (fun ω ↦ (witnessChanSeq 1 ω, prefixTuple witnessChanSeq 1 ω))
            witnessPairMeasure = 0 := by
          let g : Bool × (Fin 1 → Bool) → Bool := fun p ↦ p.1
          have hf : witnessChanSeq 1 =
              g ∘ fun ω ↦ (witnessChanSeq 1 ω, prefixTuple witnessChanSeq 1 ω) := rfl
          rw [hf]
          exact condEntropyRVReal_comp_self (g := g) measurable_fst (hC1a.prodMk hCp1)
        have h2 : condEntropyRVReal (witnessChanSeq 1)
            (fun ω ↦ (prefixTuple witnessChanSeq 1 ω,
              (witnessChanSeq 1 ω, prefixTuple witnessChanSeq 1 ω)))
            witnessPairMeasure = 0 := by
          let g : (Fin 1 → Bool) × (Bool × (Fin 1 → Bool)) → Bool := fun p ↦ p.2.1
          have hf : witnessChanSeq 1 =
              g ∘ fun ω ↦ (prefixTuple witnessChanSeq 1 ω,
                (witnessChanSeq 1 ω, prefixTuple witnessChanSeq 1 ω)) := rfl
          rw [hf]
          exact condEntropyRVReal_comp_self (g := g)
            (measurable_fst.comp measurable_snd) (hCp1.prodMk (hC1a.prodMk hCp1))
        rw [h1, h2, sub_self]
      · omega
    · intro k hk
      rcases k with _ | _ | k
      · rw [condMutualInfoRVReal_comm hCp0 hC0a hC0a,
          condMutualInfoRVReal_eq_cond_sub hC0a hCp0 hC0a]
        have h1 : condEntropyRVReal (witnessChanSeq 0) (witnessChanSeq 0) witnessPairMeasure = 0 :=
          condEntropyRVReal_comp_self (g := id) measurable_id hC0a
        have h2 : condEntropyRVReal (witnessChanSeq 0)
            (fun ω ↦ (prefixTuple witnessChanSeq 0 ω, witnessChanSeq 0 ω))
            witnessPairMeasure = 0 := by
          let g : (Fin 0 → Bool) × Bool → Bool := fun p ↦ p.2
          have hf : witnessChanSeq 0 =
              g ∘ fun ω ↦ (prefixTuple witnessChanSeq 0 ω, witnessChanSeq 0 ω) := rfl
          rw [hf]
          exact condEntropyRVReal_comp_self (g := g) measurable_snd (hCp0.prodMk hC0a)
        rw [h1, h2, sub_self]
      · rw [condMutualInfoRVReal_comm hCp1 hC1a hC1a,
          condMutualInfoRVReal_eq_cond_sub hC1a hCp1 hC1a]
        have h1 : condEntropyRVReal (witnessChanSeq 1) (witnessChanSeq 1) witnessPairMeasure = 0 :=
          condEntropyRVReal_comp_self (g := id) measurable_id hC1a
        have h2 : condEntropyRVReal (witnessChanSeq 1)
            (fun ω ↦ (prefixTuple witnessChanSeq 1 ω, witnessChanSeq 1 ω))
            witnessPairMeasure = 0 := by
          let g : (Fin 1 → Bool) × Bool → Bool := fun p ↦ p.2
          have hf : witnessChanSeq 1 =
              g ∘ fun ω ↦ (prefixTuple witnessChanSeq 1 ω, witnessChanSeq 1 ω) := rfl
          rw [hf]
          exact condEntropyRVReal_comp_self (g := g) measurable_snd (hCp1.prodMk hC1a)
        rw [h1, h2, sub_self]
      · omega
  have h1_a_val : condEntropyRVReal (witnessChanSeq 1) (prefixTuple witnessChanSeq 1)
      witnessPairMeasure = Real.log 2 := by
    rw [witness_prefix1_fst, hC1eq,
      condEntropyRVReal_comp_equiv_right (MeasurableEquiv.funUnique (Fin 1) Bool).symm
        measurable_snd.aemeasurable measurable_fst.aemeasurable,
      condEntropyRVReal_def]
    have hmap : witnessPairMeasure.map (fun ω : Bool × Bool ↦ (ω.2, ω.1)) =
        uniformBoolMeasure.prod uniformBoolMeasure := by
      change witnessPairMeasure.map Prod.swap = uniformBoolMeasure.prod uniformBoolMeasure
      exact Measure.prod_swap
    rw [hmap, condEntropyReal_prod, shannonEntropyReal_def, Fintype.sum_bool]
    simp only [Measure.real, uniformBoolMeasure_singleton, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, Real.negMulLog, Real.log_inv]
    ring
  have hY_dir : directedInfoRVReal witnessTargetSeq witnessChanSeq 2 witnessPairMeasure =
      Real.log 2 := by
    rw [directedInfo_eq_sum_condEntropy
      (fun i hi ↦ (hY i hi).aemeasurable) (fun i hi ↦ (hC i hi).aemeasurable),
      Finset.sum_range_succ, Finset.sum_range_one]
    have h0_a : condEntropyRVReal (witnessChanSeq 0) (prefixTuple witnessChanSeq 0)
        witnessPairMeasure = Real.log 2 := by
      rw [witness_prefix0_const, condEntropyRVReal_const_right _ hC0a, hC0eq]
      exact witness_shannonEntropy_fst
    have h0_b : condEntropyRVReal (witnessChanSeq 0)
        (fun ω ↦ (prefixTuple witnessTargetSeq 1 ω, prefixTuple witnessChanSeq 0 ω))
        witnessPairMeasure = 0 := by
      let g : (Fin 1 → Bool) × (Fin 0 → Bool) → Bool := fun p ↦ p.1 (⟨0, by omega⟩ : Fin 1)
      have hf : witnessChanSeq 0 =
          g ∘ fun ω ↦ (prefixTuple witnessTargetSeq 1 ω, prefixTuple witnessChanSeq 0 ω) := rfl
      rw [hf]
      exact condEntropyRVReal_comp_self (g := g)
        ((measurable_pi_apply (⟨0, by omega⟩ : Fin 1)).comp measurable_fst)
        (hYp1.prodMk hCp0)
    have h1_b : condEntropyRVReal (witnessChanSeq 1)
        (fun ω ↦ (prefixTuple witnessTargetSeq 2 ω, prefixTuple witnessChanSeq 1 ω))
        witnessPairMeasure = Real.log 2 := by
      have heq_fn : (fun ω : Bool × Bool ↦
          (prefixTuple witnessTargetSeq 2 ω, prefixTuple witnessChanSeq 1 ω)) =
          (fun b : Bool ↦ ((fun i : Fin 2 ↦ if i.1 = 0 then b else false),
            (MeasurableEquiv.funUnique (Fin 1) Bool).symm b)) ∘ (fun ω : Bool × Bool ↦ ω.1) := by
        funext ω
        refine Prod.ext ?_ ?_
        · ext i; fin_cases i <;> rfl
        · ext i; fin_cases i; rfl
      have hge : Real.log 2 ≤ condEntropyRVReal (witnessChanSeq 1)
          (fun ω ↦ (prefixTuple witnessTargetSeq 2 ω, prefixTuple witnessChanSeq 1 ω))
          witnessPairMeasure := by
        let f : Bool → (Fin 2 → Bool) × (Fin 1 → Bool) := fun b ↦
          ((fun i : Fin 2 ↦ if i.1 = 0 then b else false),
            (MeasurableEquiv.funUnique (Fin 1) Bool).symm b)
        have hf_meas : Measurable f := Measurable.of_discrete
        have hcomp_fst : (fun ω : Bool × Bool ↦ ω.1) =
            (fun p : (Fin 2 → Bool) × (Fin 1 → Bool) ↦ p.2 (⟨0, by omega⟩ : Fin 1)) ∘
              fun ω ↦ (prefixTuple witnessTargetSeq 2 ω, prefixTuple witnessChanSeq 1 ω) := by
          funext ω; rfl
        have hstep1 := condEntropyRVReal_le_comp_right hC1a measurable_fst.aemeasurable hf_meas
        rw [← heq_fn] at hstep1
        have hcond_indep : condEntropyRVReal (witnessChanSeq 1) (fun ω : Bool × Bool ↦ ω.1)
            witnessPairMeasure = Real.log 2 := by
          rw [hC1eq, condEntropyRVReal_def]
          have hmap : witnessPairMeasure.map (fun ω : Bool × Bool ↦ (ω.2, ω.1)) =
              uniformBoolMeasure.prod uniformBoolMeasure := by
            change witnessPairMeasure.map Prod.swap = uniformBoolMeasure.prod uniformBoolMeasure
            exact Measure.prod_swap
          rw [hmap, condEntropyReal_prod, shannonEntropyReal_def, Fintype.sum_bool]
          simp only [Measure.real, uniformBoolMeasure_singleton, ENNReal.toReal_inv,
            ENNReal.toReal_ofNat, Real.negMulLog, Real.log_inv]
          ring
        linarith
      have hle : condEntropyRVReal (witnessChanSeq 1)
          (fun ω ↦ (prefixTuple witnessTargetSeq 2 ω, prefixTuple witnessChanSeq 1 ω))
          witnessPairMeasure ≤ Real.log 2 := by
        have h1 := condEntropyRVReal_prod_right_le hC1a hYp2 hCp1
        linarith [h1_a_val]
      linarith
    linarith [h1_a_val]
  have hX_dir : directedInfoRVReal witnessChanSeq witnessChanSeq 2 witnessPairMeasure =
      2 * Real.log 2 := by
    rw [directedInfo_eq_sum_condEntropy
      (fun i hi ↦ (hC i hi).aemeasurable) (fun i hi ↦ (hC i hi).aemeasurable),
      Finset.sum_range_succ, Finset.sum_range_one]
    have h0_a : condEntropyRVReal (witnessChanSeq 0) (prefixTuple witnessChanSeq 0)
        witnessPairMeasure = Real.log 2 := by
      rw [witness_prefix0_const, condEntropyRVReal_const_right _ hC0a, hC0eq]
      exact witness_shannonEntropy_fst
    have h0_b : condEntropyRVReal (witnessChanSeq 0)
        (fun ω ↦ (prefixTuple witnessChanSeq 1 ω, prefixTuple witnessChanSeq 0 ω))
        witnessPairMeasure = 0 := by
      let g : (Fin 1 → Bool) × (Fin 0 → Bool) → Bool := fun p ↦ p.1 (⟨0, by omega⟩ : Fin 1)
      have hf : witnessChanSeq 0 =
          g ∘ fun ω ↦ (prefixTuple witnessChanSeq 1 ω, prefixTuple witnessChanSeq 0 ω) := rfl
      rw [hf]
      exact condEntropyRVReal_comp_self (g := g)
        ((measurable_pi_apply (⟨0, by omega⟩ : Fin 1)).comp measurable_fst)
        (hCp1.prodMk hCp0)
    have h1_b : condEntropyRVReal (witnessChanSeq 1)
        (fun ω ↦ (prefixTuple witnessChanSeq 2 ω, prefixTuple witnessChanSeq 1 ω))
        witnessPairMeasure = 0 := by
      let g : (Fin 2 → Bool) × (Fin 1 → Bool) → Bool := fun p ↦ p.1 (⟨1, by omega⟩ : Fin 2)
      have hf : witnessChanSeq 1 =
          g ∘ fun ω ↦ (prefixTuple witnessChanSeq 2 ω, prefixTuple witnessChanSeq 1 ω) := rfl
      rw [hf]
      exact condEntropyRVReal_comp_self (g := g)
        ((measurable_pi_apply (⟨1, by omega⟩ : Fin 2)).comp measurable_fst)
        (hCp2.prodMk hCp1)
    linarith [h1_a_val]
  have hcap : ∀ k < 2,
      (mutualInfoRV (witnessChanSeq k) (witnessChanSeq k) witnessPairMeasure).toReal ≤
        Real.log 4 := by
    intro k hk
    rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      (hC k hk).aemeasurable (hC k hk).aemeasurable]
    have hzero : condEntropyRVReal (witnessChanSeq k) (witnessChanSeq k) witnessPairMeasure = 0 :=
      condEntropyRVReal_comp_self (g := id) measurable_id (hC k hk).aemeasurable
    rw [hzero, sub_zero]
    have hmi_le : shannonEntropyRVReal (witnessChanSeq k) witnessPairMeasure ≤ Real.log 2 := by
      rcases k with _ | _ | k
      · rw [hC0eq, witness_shannonEntropy_fst]
      · rw [hC1eq, witness_shannonEntropy_snd]
      · omega
    have hlog24 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    linarith
  refine ⟨Bool × Bool, inferInstance, witnessPairMeasure, inferInstance,
    witnessTargetSeq, witnessChanSeq, witnessChanSeq, witnessChanSeq, Real.log 4,
    hY, hC, hC, hC, hchain, hcap, ?_, ?_, ?_⟩
  · rw [hY_dir]; exact Real.log_pos one_lt_two
  · rw [hY_dir, hX_dir]; linarith [Real.log_pos one_lt_two]
  · rw [hX_dir]
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [h4]; linarith [Real.log_pos one_lt_two]

end NonVacuityWitness

end Papers.arxiv_2610_16328
