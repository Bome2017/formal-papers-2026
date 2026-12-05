module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuoqing Song, Haotian Xu, Xikun Zhang,
   Lidong Bing, "Bellman Policy Optimization", arXiv:2609.15987 (v1),
   https://arxiv.org/abs/2609.15987v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_15987.Preliminaries
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-!
# Critic-Free Policy Mirror Descent and Trajectory-Level Residual Minimization

This module formalizes Sections 2.5 and 3.1, Theorem 1 (`thm:delta2`), and Appendix A.1 of
*Bellman Policy Optimization* (`arXiv:2609.15987v1`): unrestricted `EReal`-valued Policy Mirror
Descent (`pmdObjective`, `pmdOptPolicy`), advantage-based PMD (`advPmdObjective`,
`advPmdOptPolicy`), extended-real trajectory residuals (`trajectoryResidualEReal`) and the
`ℝ≥0∞`-valued critic-free objective (`criticFreeObjective`), stopped martingale analysis
(`stoppedResidual`, `martingalePartialSum`), Theorem 1 (`criticFree_minimizer_eq_advPmdOptPolicy`),
and a concrete non-degenerate intended-domain and infinity-penalty witness on `Fin 3`.

All results in this module are proved under standard Lean axioms.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_15987

variable {V : Type*}

private theorem coe_ennreal_ofReal_eq_coe {r : ℝ} (hr : 0 ≤ r) :
    ((ENNReal.ofReal r : ENNReal) : EReal) = (r : EReal) := by
  rw [← EReal.toENNReal_eq_toENNReal (EReal.coe_ennreal_nonneg _) (EReal.coe_nonneg.mpr hr),
    EReal.toENNReal_coe, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]

private theorem sub_inv_mul_pmfKL_of_not_sub {η : ℝ} (hη : 0 < η) (r : ℝ) {p q : PMF V}
    (hns : ¬ p.support ⊆ q.support) :
    (r : EReal) - ((1 / η : ℝ) : EReal) * (pmfKL p q : EReal) = ⊥ := by
  rw [pmfKL_eq_top_of_not_support_subset hns, EReal.coe_ennreal_top,
    EReal.coe_mul_top_of_pos (one_div_pos.mpr hη), EReal.sub_top]

/-! ### 1. Unrestricted Policy Mirror Descent -/

section PMD
variable [Fintype V] (μ : Policy V) (η : ℝ) (f : State V → V → ℝ)

/-- Unrestricted `EReal`-valued PMD objective `E_p[f(s, ·)] - (1 / η) D_KL(p ‖ μ(· | s))`. -/
noncomputable def pmdObjective (s : State V) (p : PMF V) : EReal :=
  (expectPMF p (f s) : EReal) - ((1 / η : ℝ) : EReal) * (pmfKL p (μ s) : EReal)
/-- Unfolding lemma for `pmdObjective`. -/
theorem pmdObjective_def (s : State V) (p : PMF V) : pmdObjective μ η f s p =
    (expectPMF p (f s) : EReal) - ((1 / η : ℝ) : EReal) * (pmfKL p (μ s) : EReal) := by
  rw [pmdObjective]
/-- Partition function `Z(s) = E_{y' ~ μ(· | s)}[exp(η f(s, y'))]` of the PMD update. -/
noncomputable def pmdPartitionFn (s : State V) : ℝ :=
  expectPMF (μ s) (fun y' ↦ Real.exp (η * f s y'))
/-- Unfolding lemma for `pmdPartitionFn`. -/
theorem pmdPartitionFn_def (s : State V) :
    pmdPartitionFn μ η f s = expectPMF (μ s) (fun y' ↦ Real.exp (η * f s y')) := by
  rw [pmdPartitionFn]
/-- The PMD partition function is strictly positive at every state. -/
theorem pmdPartitionFn_pos (s : State V) : 0 < pmdPartitionFn μ η f s := by
  rw [pmdPartitionFn_def, expectPMF_def]; obtain ⟨v₀, hv₀⟩ := (μ s).support_nonempty
  exact Finset.sum_pos' (fun _ _ ↦ mul_nonneg (pmf_toReal_nonneg _ _) (Real.exp_pos _).le)
    ⟨v₀, Finset.mem_univ v₀,
      mul_pos ((pmf_mem_support_iff_toReal_pos _ _).mp hv₀) (Real.exp_pos _)⟩
/-- Closed-form Boltzmann optimal policy `π^+(a | s) ∝ μ(a | s) exp(η f(s, a))` for PMD. -/
noncomputable def pmdOptPolicy : Policy V :=
  fun s ↦ pmfOfReal (fun v ↦ (μ s v).toReal * Real.exp (η * f s v) / pmdPartitionFn μ η f s)
    (fun _ ↦ div_nonneg (mul_nonneg (pmf_toReal_nonneg _ _) (Real.exp_pos _).le)
      (pmdPartitionFn_pos μ η f s).le)
    (by rw [← Finset.sum_div, ← expectPMF_def, ← pmdPartitionFn_def,
      div_self (pmdPartitionFn_pos μ η f s).ne'])
/-- Real-valued pointwise mass of the optimal PMD policy. -/
theorem pmdOptPolicy_toReal (s : State V) (v : V) : (pmdOptPolicy μ η f s v).toReal =
    (μ s v).toReal * Real.exp (η * f s v) / pmdPartitionFn μ η f s := by
  rw [pmdOptPolicy, pmfOfReal_toReal]
/-- Positivity of mass under `pmdOptPolicy` is equivalent to positivity under `μ`. -/
theorem pmdOptPolicy_pos_iff (s : State V) (v : V) :
    0 < (pmdOptPolicy μ η f s v).toReal ↔ 0 < (μ s v).toReal := by
  rw [pmdOptPolicy_toReal, div_pos_iff_of_pos_right (pmdPartitionFn_pos μ η f s),
    mul_pos_iff_of_pos_right (Real.exp_pos _)]
/-- Zero mass under `pmdOptPolicy` is equivalent to zero mass under `μ`. -/
theorem pmdOptPolicy_eq_zero_iff (s : State V) (v : V) :
    pmdOptPolicy μ η f s v = 0 ↔ μ s v = 0 := by
  simp only [← pmf_toReal_eq_zero_iff, pmdOptPolicy_toReal, div_eq_zero_iff, mul_eq_zero,
    (pmdPartitionFn_pos μ η f s).ne', (Real.exp_pos _).ne', or_false]
/-- The support of `pmdOptPolicy` coincides with the support of `μ` at every state. -/
theorem pmdOptPolicy_support_eq (s : State V) :
    (pmdOptPolicy μ η f s).support = (μ s).support := by
  ext v; simp [PMF.mem_support_iff, pmdOptPolicy_eq_zero_iff]
/-- The optimal PMD policy is absolutely continuous with respect to `μ`. -/
theorem pmdOptPolicy_absContinuous : (pmdOptPolicy μ η f).AbsContinuous μ :=
  (Policy.absContinuous_def _ _).mpr fun s ↦ (pmdOptPolicy_support_eq μ η f s).subset
/-- The reference policy `μ` is absolutely continuous with respect to `pmdOptPolicy`. -/
theorem absContinuous_pmdOptPolicy : μ.AbsContinuous (pmdOptPolicy μ η f) :=
  (Policy.absContinuous_def _ _).mpr fun s ↦ (pmdOptPolicy_support_eq μ η f s).symm.subset
/-- Adding a state-only function `c s` multiplies `pmdPartitionFn` by `exp(η c s)`. -/
theorem pmdPartitionFn_add_state_fn (c : State V → ℝ) (s : State V) :
    pmdPartitionFn μ η (fun s' a ↦ f s' a + c s') s =
      Real.exp (η * c s) * pmdPartitionFn μ η f s := by
  rw [pmdPartitionFn_def, pmdPartitionFn_def, ← expectPMF_smul]
  exact expectPMF_congr (μ s) fun _ _ ↦ by rw [mul_add, Real.exp_add, mul_comm]
/-- Adding a state-only baseline `c s` leaves the optimal PMD policy invariant. -/
theorem pmdOptPolicy_add_state_fn (c : State V → ℝ) :
    pmdOptPolicy μ η (fun s a ↦ f s a + c s) = pmdOptPolicy μ η f := by
  funext s; refine pmf_ext_toReal fun v ↦ ?_
  rw [pmdOptPolicy_toReal, pmdOptPolicy_toReal, pmdPartitionFn_add_state_fn, mul_add, Real.exp_add]
  have hexp := (Real.exp_pos (η * c s)).ne'; have hZ := (pmdPartitionFn_pos μ η f s).ne'
  field_simp [hexp, hZ]

private theorem pmfKLReal_pmdOptPolicy_eq (s : State V) {p : PMF V}
    (hsub : p.support ⊆ (μ s).support) : pmfKLReal p (pmdOptPolicy μ η f s) =
      pmfKLReal p (μ s) - η * expectPMF p (f s) + Real.log (pmdPartitionFn μ η f s) := by
  have hZ := pmdPartitionFn_pos μ η f s
  rw [pmfKLReal_eq_sum, pmfKLReal_eq_sum, expectPMF_def, Finset.mul_sum,
    show Real.log (pmdPartitionFn μ η f s) =
      ∑ v : V, (p v).toReal * Real.log (pmdPartitionFn μ η f s) by
      rw [← Finset.sum_mul, p.sum_toReal_eq_one, one_mul],
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hp : p v = 0
  · simp [(pmf_toReal_eq_zero_iff p v).mpr hp]
  · have hp_pos := (pmf_toReal_pos_iff p v).mpr hp
    have hμ_pos := (pmf_mem_support_iff_toReal_pos (μ s) v).mp (hsub ((p.mem_support_iff v).mpr hp))
    rw [Real.log_div hp_pos.ne' ((pmdOptPolicy_pos_iff μ η f s v).mpr hμ_pos).ne',
      pmdOptPolicy_toReal, Real.log_div (mul_pos hμ_pos (Real.exp_pos _)).ne' hZ.ne',
      Real.log_mul hμ_pos.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_div hp_pos.ne' hμ_pos.ne']; ring

/-- Exact variational decomposition of the unrestricted `EReal`-valued PMD objective in terms of
the log-partition function and KL divergence to the optimal PMD policy. -/
theorem pmdObjective_eq_log_partition_sub_pmfKL {η : ℝ} (hη : 0 < η) (s : State V) (p : PMF V) :
    pmdObjective μ η f s p = (((1 / η) * Real.log (pmdPartitionFn μ η f s) : ℝ) : EReal) -
      ((1 / η : ℝ) : EReal) * (pmfKL p (pmdOptPolicy μ η f s) : EReal) := by
  rw [pmdObjective_def]
  by_cases hsub : p.support ⊆ (μ s).support
  · have hsub' : p.support ⊆ (pmdOptPolicy μ η f s).support := by rwa [pmdOptPolicy_support_eq]
    rw [pmfKL_eq_ofReal_pmfKLReal hsub, pmfKL_eq_ofReal_pmfKLReal hsub',
      coe_ennreal_ofReal_eq_coe (pmfKLReal_nonneg hsub),
      coe_ennreal_ofReal_eq_coe (pmfKLReal_nonneg hsub'),
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_sub]
    congr 1; have hkl := pmfKLReal_pmdOptPolicy_eq μ η f s hsub
    have hηne := hη.ne'; field_simp [hηne] at hkl ⊢; linarith
  · have hsub' : ¬ p.support ⊆ (pmdOptPolicy μ η f s).support := by rwa [pmdOptPolicy_support_eq]
    rw [sub_inv_mul_pmfKL_of_not_sub hη _ hsub, sub_inv_mul_pmfKL_of_not_sub hη _ hsub']

/-- The PMD objective evaluated at `pmdOptPolicy` equals `(1 / η) log Z(s)`. -/
theorem pmdObjective_pmdOptPolicy {η : ℝ} (hη : 0 < η) (s : State V) :
    pmdObjective μ η f s (pmdOptPolicy μ η f s) =
      (((1 / η) * Real.log (pmdPartitionFn μ η f s) : ℝ) : EReal) := by
  rw [pmdObjective_eq_log_partition_sub_pmfKL μ f hη s (pmdOptPolicy μ η f s),
    pmfKL_self, EReal.coe_ennreal_zero, mul_zero, sub_zero]

/-- Unrestricted optimality of `pmdOptPolicy`: it maximizes `pmdObjective` over all `p : PMF V`. -/
theorem pmdObjective_le_pmdOptPolicy {η : ℝ} (hη : 0 < η) (s : State V) (p : PMF V) :
    pmdObjective μ η f s p ≤ pmdObjective μ η f s (pmdOptPolicy μ η f s) := by
  rw [pmdObjective_eq_log_partition_sub_pmfKL μ f hη s p, pmdObjective_pmdOptPolicy μ f hη s]
  by_cases hsub : p.support ⊆ (pmdOptPolicy μ η f s).support
  · rw [pmfKL_eq_ofReal_pmfKLReal hsub, coe_ennreal_ofReal_eq_coe (pmfKLReal_nonneg hsub),
      ← EReal.coe_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith [mul_nonneg (one_div_pos.mpr hη).le (pmfKLReal_nonneg hsub)]
  · rw [sub_inv_mul_pmfKL_of_not_sub hη _ hsub]; exact bot_le

/-- Unrestricted uniqueness of the PMD maximizer over all `p : PMF V`. -/
theorem pmdObjective_eq_pmdOptPolicy_iff {η : ℝ} (hη : 0 < η) (s : State V) (p : PMF V) :
    pmdObjective μ η f s p = pmdObjective μ η f s (pmdOptPolicy μ η f s) ↔
      p = pmdOptPolicy μ η f s := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  rw [pmdObjective_eq_log_partition_sub_pmfKL μ f hη s p,
    pmdObjective_pmdOptPolicy μ f hη s] at heq
  by_cases hsub : p.support ⊆ (pmdOptPolicy μ η f s).support
  · rw [pmfKL_eq_ofReal_pmfKLReal hsub, coe_ennreal_ofReal_eq_coe (pmfKLReal_nonneg hsub),
      ← EReal.coe_mul, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at heq
    have hmul : (1 / η) * pmfKLReal p (pmdOptPolicy μ η f s) = 0 := by linarith
    exact (pmfKLReal_eq_zero_iff hsub).mp
      ((mul_eq_zero.mp hmul).resolve_left (one_div_pos.mpr hη).ne')
  · rw [sub_inv_mul_pmfKL_of_not_sub hη _ hsub] at heq; exact (EReal.bot_ne_coe _ heq).elim

end PMD

/-! ### 2. Advantage-Based Policy Mirror Descent -/

section AdvPMD
variable [Fintype V] (R : List V → List V → ℝ) (eos : V) (T_max : ℕ) (μ : Policy V) (η : ℝ)

/-- The advantage-based Policy Mirror Descent objective at state `s`. -/
noncomputable def advPmdObjective (s : State V) (p : PMF V) : EReal :=
  pmdObjective μ η (advantageFn R eos T_max μ) s p
/-- Unfolding lemma for `advPmdObjective`. -/
theorem advPmdObjective_def (s : State V) (p : PMF V) : advPmdObjective R eos T_max μ η s p =
    pmdObjective μ η (advantageFn R eos T_max μ) s p := by rw [advPmdObjective]
/-- Partition function `Z^A(s) = E_{a ~ μ(· | s)}[exp(η A^μ(s, a))]` for advantage-based PMD. -/
noncomputable def advPmdPartitionFn (s : State V) : ℝ :=
  pmdPartitionFn μ η (advantageFn R eos T_max μ) s
/-- Unfolding lemma for `advPmdPartitionFn`. -/
theorem advPmdPartitionFn_def (s : State V) : advPmdPartitionFn R eos T_max μ η s =
    pmdPartitionFn μ η (advantageFn R eos T_max μ) s := by rw [advPmdPartitionFn]
/-- Positivity of the advantage-based PMD partition function. -/
theorem advPmdPartitionFn_pos (s : State V) : 0 < advPmdPartitionFn R eos T_max μ η s := by
  rw [advPmdPartitionFn_def]; exact pmdPartitionFn_pos _ _ _ _
/-- Closed-form optimal policy `π^+` of advantage-based Policy Mirror Descent. -/
noncomputable def advPmdOptPolicy : Policy V := pmdOptPolicy μ η (advantageFn R eos T_max μ)
/-- Unfolding lemma for `advPmdOptPolicy`. -/
theorem advPmdOptPolicy_def : advPmdOptPolicy R eos T_max μ η =
    pmdOptPolicy μ η (advantageFn R eos T_max μ) := by rw [advPmdOptPolicy]
/-- Real-valued pointwise mass of `advPmdOptPolicy`. -/
theorem advPmdOptPolicy_toReal (s : State V) (a : V) :
    (advPmdOptPolicy R eos T_max μ η s a).toReal = (μ s a).toReal *
      Real.exp (η * advantageFn R eos T_max μ s a) / advPmdPartitionFn R eos T_max μ η s := by
  rw [advPmdOptPolicy_def, advPmdPartitionFn_def, pmdOptPolicy_toReal]
/-- Action-value PMD and advantage-based PMD yield the identical optimal policy. -/
theorem pmdOptPolicy_actionValueFn_eq_advPmdOptPolicy :
    pmdOptPolicy μ η (actionValueFn R eos T_max μ) = advPmdOptPolicy R eos T_max μ η := by
  rw [show actionValueFn R eos T_max μ =
      fun s a ↦ advantageFn R eos T_max μ s a + valueFn R eos T_max μ s from
      funext fun _ ↦ funext fun _ ↦ by rw [advantageFn_def]; ring,
    advPmdOptPolicy_def, pmdOptPolicy_add_state_fn]
/-- Log-ratio optimality identity for `advPmdOptPolicy` at every token in the support of `μ s`. -/
theorem log_advPmdOptPolicy_sub_eq_zero {s : State V} {a : V} (hμ : 0 < (μ s a).toReal) :
    η * advantageFn R eos T_max μ s a -
      Real.log ((advPmdOptPolicy R eos T_max μ η s a).toReal / (μ s a).toReal) -
      Real.log (advPmdPartitionFn R eos T_max μ η s) = 0 := by
  have hZ := advPmdPartitionFn_pos R eos T_max μ η s
  rw [show (advPmdOptPolicy R eos T_max μ η s a).toReal / (μ s a).toReal =
      Real.exp (η * advantageFn R eos T_max μ s a) / advPmdPartitionFn R eos T_max μ η s by
      rw [advPmdOptPolicy_toReal]; field_simp [hμ.ne', hZ.ne'],
    Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]; ring

/-- Log-partition function identity: at every non-terminal state `s`,
`log Z^A(s) = D_KL(μ(· | s) ‖ π^+(· | s))`. -/
theorem log_advPmdPartitionFn_eq_pmfKLReal {s : State V} (hs : ¬ s.isTerminal eos T_max) :
    Real.log (advPmdPartitionFn R eos T_max μ η s) =
      pmfKLReal (μ s) (advPmdOptPolicy R eos T_max μ η s) := by
  rw [pmfKLReal_eq_sum]
  simp_rw [show ∀ a : V, (μ s a).toReal *
      Real.log ((μ s a).toReal / (advPmdOptPolicy R eos T_max μ η s a).toReal) =
      (μ s a).toReal * Real.log (advPmdPartitionFn R eos T_max μ η s) -
        η * ((μ s a).toReal * advantageFn R eos T_max μ s a) from fun a ↦ by
    by_cases hμ : μ s a = 0
    · simp [(pmf_toReal_eq_zero_iff (μ s) a).mpr hμ]
    · have hμ_pos := (pmf_toReal_pos_iff (μ s) a).mpr hμ
      have hopt_pos : 0 < (advPmdOptPolicy R eos T_max μ η s a).toReal := by
        rw [advPmdOptPolicy_def]; exact (pmdOptPolicy_pos_iff μ η _ s a).mpr hμ_pos
      have hlog := log_advPmdOptPolicy_sub_eq_zero R eos T_max μ η hμ_pos
      rw [Real.log_div hopt_pos.ne' hμ_pos.ne'] at hlog
      rw [Real.log_div hμ_pos.ne' hopt_pos.ne']; nlinarith]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, (μ s).sum_toReal_eq_one,
    one_mul, sum_advantageFn_eq_zero R eos T_max μ hs, mul_zero, sub_zero]

/-- Eliminated-partition-function optimality condition for `advPmdOptPolicy` at every
non-terminal state `s` and supported token `a`. -/
theorem pmd_kl_optimality_condition {s : State V} (hs : ¬ s.isTerminal eos T_max) {a : V}
    (hμ : 0 < (μ s a).toReal) : η * advantageFn R eos T_max μ s a =
      Real.log ((advPmdOptPolicy R eos T_max μ η s a).toReal / (μ s a).toReal) +
        pmfKLReal (μ s) (advPmdOptPolicy R eos T_max μ η s) := by
  linarith [log_advPmdOptPolicy_sub_eq_zero R eos T_max μ η hμ,
    log_advPmdPartitionFn_eq_pmfKLReal R eos T_max μ η hs]

/-- The token-level PMD residual vanishes for `advPmdOptPolicy` on all supported transitions. -/
theorem tokenResidual_advPmdOptPolicy_eq_zero {s : State V} (hs : ¬ s.isTerminal eos T_max) {a : V}
    (hμ : 0 < (μ s a).toReal) :
    tokenResidual R eos T_max η (advPmdOptPolicy R eos T_max μ η) μ s a = 0 := by
  rw [tokenResidual_def, pmd_kl_optimality_condition R eos T_max μ η hs hμ, sub_self]

/-- The trajectory-level PMD residual vanishes for `advPmdOptPolicy` along every response in
`suppResponses μ eos T_max x`. -/
theorem trajectoryResidual_advPmdOptPolicy_eq_zero (x : List V) {y : List V}
    (hy : y ∈ suppResponses μ eos T_max x) :
    trajectoryResidual R eos T_max η x y (advPmdOptPolicy R eos T_max μ η) μ = 0 := by
  rw [mem_suppResponses_iff] at hy
  rw [trajectoryResidual_eq_sum_tokenResidual R eos T_max η _ μ hy.1 x]
  exact Finset.sum_eq_zero fun t _ ↦ tokenResidual_advPmdOptPolicy_eq_zero R eos T_max μ η
    (not_isTerminal_atStep_of_mem_validResponses hy.1 x t.2)
    ((completionProb_initial_pos_iff μ x y).mp hy.2 t)

end AdvPMD

/-! ### 3. Extended-Real Trajectory Residual and `ℝ≥0∞` Critic-Free Objective -/

/-- Extended-real step penalty `log(π(a | s) / μ(a | s)) + D_KL(μ(· | s) ‖ π(· | s))` in `EReal`. -/
noncomputable def stepLogPlusKL (π μ : Policy V) (s : State V) (a : V) : EReal :=
  ENNReal.log (π s a / μ s a) + (pmfKL (μ s) (π s) : EReal)
/-- Unfolding lemma for `stepLogPlusKL`. -/
theorem stepLogPlusKL_def (π μ : Policy V) (s : State V) (a : V) :
    stepLogPlusKL π μ s a = ENNReal.log (π s a / μ s a) + (pmfKL (μ s) (π s) : EReal) := by
  rw [stepLogPlusKL]
/-- Extended-nonnegative square `z^2` of an `EReal` quantity, mapping `±∞` to `⊤`. -/
noncomputable def erealSq (z : EReal) : ENNReal := (z * z).toENNReal
/-- Unfolding lemma for `erealSq`. -/
theorem erealSq_def (z : EReal) : erealSq z = (z * z).toENNReal := by rw [erealSq]
/-- On a real coercion, `erealSq` equals `ENNReal.ofReal (r ^ 2)`. -/
@[simp] theorem erealSq_coe (r : ℝ) : erealSq (r : EReal) = ENNReal.ofReal (r ^ 2) := by
  rw [erealSq_def, ← EReal.coe_mul, ← sq, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _),
    EReal.toReal_coe]
/-- The square of `0 : EReal` is `0 : ENNReal`. -/
@[simp] theorem erealSq_zero : erealSq 0 = 0 := by rw [← EReal.coe_zero, erealSq_coe]; simp
/-- The square of `⊤ : EReal` is `⊤ : ENNReal`. -/
@[simp] theorem erealSq_top : erealSq ⊤ = ⊤ := by
  rw [erealSq_def, EReal.top_mul_top, EReal.toENNReal_top]
/-- The square of `⊥ : EReal` is `⊤ : ENNReal`. -/
@[simp] theorem erealSq_bot : erealSq ⊥ = ⊤ := by
  rw [erealSq_def, EReal.bot_mul_bot, EReal.toENNReal_top]
/-- An extended-real square vanishes if and only if the underlying extended real is zero. -/
theorem erealSq_eq_zero_iff (z : EReal) : erealSq z = 0 ↔ z = 0 := by
  induction z using EReal.rec with
  | bot | top => simp
  | coe r => rw [erealSq_coe, ENNReal.ofReal_eq_zero, sq_nonpos_iff, EReal.coe_eq_zero]

private theorem ennreal_log_ratio_eq_coe {π μ : Policy V} {s : State V} {a : V}
    (hπ : π s a ≠ 0) (hμ : μ s a ≠ 0) :
    ENNReal.log (π s a / μ s a) = (Real.log ((π s a).toReal / (μ s a).toReal) : EReal) := by
  have h0 : π s a / μ s a ≠ 0 := by
    rw [ne_eq, ENNReal.div_eq_zero_iff]; push Not; exact ⟨hπ, (μ s).apply_ne_top a⟩
  rw [ENNReal.log_pos_real h0 (ENNReal.div_ne_top ((π s).apply_ne_top a) hμ), ENNReal.toReal_div]

private theorem ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ((∑ i ∈ s, g i : ℝ) : EReal) = ∑ i ∈ s, (g i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private theorem completionProb_pos_step {π : Policy V} {s : State V} {z : List V}
    (hz : 0 < completionProb π s z) (m : Fin z.length) :
    0 < (π ⟨s.prompt, s.prefixTokens ++ z.take m.1⟩ (z[m.1]'m.2)).toReal := by
  induction z generalizing s with
  | nil => exact (Nat.not_lt_zero _ m.2).elim
  | cons a z' ih =>
    rw [completionProb_cons] at hz
    have ha : 0 < (π s a).toReal := lt_of_le_of_ne (pmf_toReal_nonneg _ _)
      fun h ↦ lt_irrefl (0 : ℝ) (by rwa [← h, zero_mul] at hz)
    have hz' : 0 < completionProb π (s.step a) z' := lt_of_le_of_ne (completionProb_nonneg _ _ _)
      fun h ↦ lt_irrefl (0 : ℝ) (by rwa [← h, mul_zero] at hz)
    rcases m with ⟨_ | m', hm⟩
    · simpa using ha
    · simpa [State.step_prefixTokens, List.append_assoc] using
        ih hz' ⟨m', Nat.lt_of_succ_lt_succ hm⟩

private theorem finset_sum_ereal_eq_top {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hne_bot : ∀ i ∈ s, f i ≠ ⊥) (htop : ∃ i ∈ s, f i = ⊤) : ∑ i ∈ s, f i = ⊤ := by
  classical
  rcases htop with ⟨i₀, hi₀, hfi₀⟩; rw [← Finset.add_sum_erase s f hi₀, hfi₀]
  have hgen : ∀ t : Finset ι, (∀ i ∈ t, f i ≠ ⊥) → ∑ i ∈ t, f i ≠ ⊥ := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | insert a t ha ih =>
      intro ht; rw [Finset.sum_insert ha]
      exact EReal.add_ne_bot_iff.mpr
        ⟨ht a (Finset.mem_insert_self a t), ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)⟩
  exact EReal.top_add_of_ne_bot (hgen _ fun i hi ↦ hne_bot i (Finset.mem_of_mem_erase hi))

section CriticFree
variable [Fintype V]

/-- Extended-real trajectory-level PMD residual `δ(x, y; π, μ)` in `EReal`. -/
noncomputable def trajectoryResidualEReal (R : List V → List V → ℝ) (eos : V)
    (T_max : ℕ) (η : ℝ) (x y : List V) (π μ : Policy V) : EReal :=
  ((η * (R x y - valueFn R eos T_max μ (State.initial x)) : ℝ) : EReal) -
    ∑ t : Fin y.length, stepLogPlusKL π μ (State.atStep x y t.1) (y[t.1]'t.2)
/-- Unfolding lemma for `trajectoryResidualEReal`. -/
theorem trajectoryResidualEReal_def (R : List V → List V → ℝ) (eos : V) (T_max : ℕ)
    (η : ℝ) (x y : List V) (π μ : Policy V) : trajectoryResidualEReal R eos T_max η x y π μ =
      ((η * (R x y - valueFn R eos T_max μ (State.initial x)) : ℝ) : EReal) -
        ∑ t : Fin y.length, stepLogPlusKL π μ (State.atStep x y t.1) (y[t.1]'t.2) := by
  rw [trajectoryResidualEReal]
/-- The `ℝ≥0∞`-valued critic-free PMD objective `L(π; μ)` averaged over prompts `D` and
rollouts from `μ`. -/
noncomputable def criticFreeObjective (D : Finset (List V))
    (R : List V → List V → ℝ) (eos : V) (T_max : ℕ) (η : ℝ) (φ : List V → ℝ)
    (μ π : Policy V) : ENNReal :=
  (∑ x ∈ D, ∑ y ∈ validResponses eos T_max,
    ENNReal.ofReal (completionProb μ (State.initial x) y) *
      (ENNReal.ofReal (φ x) * erealSq (trajectoryResidualEReal R eos T_max η x y π μ) /
        ENNReal.ofReal (2 * η))) / (D.card : ENNReal)
/-- Unfolding lemma for `criticFreeObjective`. -/
theorem criticFreeObjective_def (D : Finset (List V)) (R : List V → List V → ℝ)
    (eos : V) (T_max : ℕ) (η : ℝ) (φ : List V → ℝ) (μ π : Policy V) :
    criticFreeObjective D R eos T_max η φ μ π =
      (∑ x ∈ D, ∑ y ∈ validResponses eos T_max,
        ENNReal.ofReal (completionProb μ (State.initial x) y) *
          (ENNReal.ofReal (φ x) * erealSq (trajectoryResidualEReal R eos T_max η x y π μ) /
            ENNReal.ofReal (2 * η))) / (D.card : ENNReal) := by rw [criticFreeObjective]

/-- When every step along `y` has nonzero `μ`-probability and satisfies reverse support inclusion
`(μ s_t).support ⊆ (π s_t).support`, `trajectoryResidualEReal` equals `trajectoryResidual`. -/
theorem trajectoryResidualEReal_eq_coe_of_support (R : List V → List V → ℝ)
    (eos : V) (T_max : ℕ) (η : ℝ) (x y : List V) (π μ : Policy V)
    (hμ : ∀ t : Fin y.length, μ (State.atStep x y t.1) (y[t.1]'t.2) ≠ 0)
    (hsub : ∀ t : Fin y.length,
      (μ (State.atStep x y t.1)).support ⊆ (π (State.atStep x y t.1)).support) :
    trajectoryResidualEReal R eos T_max η x y π μ =
      (trajectoryResidual R eos T_max η x y π μ : EReal) := by
  rw [trajectoryResidualEReal_def, trajectoryResidual_def, EReal.coe_sub, ereal_coe_finset_sum]
  congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hπ : π (State.atStep x y t.1) (y[t.1]'t.2) ≠ 0 :=
    ((π _).mem_support_iff _).mp (hsub t (((μ _).mem_support_iff _).mpr (hμ t)))
  rw [stepLogPlusKL_def, ennreal_log_ratio_eq_coe hπ (hμ t),
    pmfKL_eq_ofReal_pmfKLReal (hsub t), coe_ennreal_ofReal_eq_coe (pmfKLReal_nonneg (hsub t)),
    ← EReal.coe_add]

private theorem criticFreeObjective_eq_zero_of_rev_ac_and_traj {D : Finset (List V)}
    {R : List V → List V → ℝ} {eos : V} {T_max : ℕ} {η : ℝ} (hη : 0 < η) {φ : List V → ℝ}
    {μ π : Policy V}
    (hrev : ∀ x ∈ D, ∀ s : State V, IsReachableState μ eos T_max x s →
      (μ s).support ⊆ (π s).support)
    (htraj : ∀ x ∈ D, ∀ y ∈ suppResponses μ eos T_max x,
      trajectoryResidual R eos T_max η x y π μ = 0) :
    criticFreeObjective D R eos T_max η φ μ π = 0 := by
  have h2η : ENNReal.ofReal (2 * η) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  rw [criticFreeObjective_def, show ∑ x ∈ D, ∑ y ∈ validResponses eos T_max,
      ENNReal.ofReal (completionProb μ (State.initial x) y) *
        (ENNReal.ofReal (φ x) * erealSq (trajectoryResidualEReal R eos T_max η x y π μ) /
          ENNReal.ofReal (2 * η)) = 0 from
    Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ by
      by_cases hp : completionProb μ (State.initial x) y = 0
      · simp [hp]
      · have hpos := lt_of_le_of_ne (completionProb_nonneg μ (State.initial x) y) (Ne.symm hp)
        have hsupp := (mem_suppResponses_iff μ eos T_max x y).mpr ⟨hy, hpos⟩
        rw [trajectoryResidualEReal_eq_coe_of_support R eos T_max η x y π μ
            (fun t ↦ (pmf_toReal_pos_iff _ _).mp ((completionProb_initial_pos_iff μ x y).mp hpos t))
            (fun t ↦ hrev x hx _ ((isReachableState_def _ _ _ _ _).mpr ⟨y, hsupp, t, rfl⟩)),
          htraj x hx y hsupp, EReal.coe_zero, erealSq_zero, mul_zero,
          ← (ENNReal.eq_div_iff h2η ENNReal.ofReal_ne_top).mpr (mul_zero _), mul_zero],
    ENNReal.zero_div]

/-- The advantage-based optimal PMD policy achieves zero critic-free objective. -/
theorem criticFreeObjective_advPmdOptPolicy (D : Finset (List V))
    (R : List V → List V → ℝ) (eos : V) (T_max : ℕ) {η : ℝ} (hη : 0 < η)
    (φ : List V → ℝ) (μ : Policy V) :
    criticFreeObjective D R eos T_max η φ μ (advPmdOptPolicy R eos T_max μ η) = 0 := by
  refine criticFreeObjective_eq_zero_of_rev_ac_and_traj hη ?_
    (fun x _ _ hy ↦ trajectoryResidual_advPmdOptPolicy_eq_zero R eos T_max μ η x hy)
  intro _ _ s _; rw [advPmdOptPolicy_def]
  exact (Policy.absContinuous_def _ _).mp (absContinuous_pmdOptPolicy μ η _) s

private theorem reachable_of_nonterm_prefix {μ : Policy V} {eos : V} {T_max : ℕ}
    {x pref : List V} (hterm : ¬ isTerminalPrefix eos T_max pref)
    (hpref_nt : ∀ i < pref.length, ¬ isTerminalPrefix eos T_max (pref.take i))
    (hpref_pos : 0 < completionProb μ (State.initial x) pref) :
    IsReachableState μ eos T_max x ⟨x, pref⟩ := by
  rcases exists_mem_validCompletions_completionProb_pos μ eos T_max ⟨x, pref⟩ with ⟨z, hz, hz_pos⟩
  have hz_pos_len : 0 < z.length := List.length_pos_iff.mpr fun hnil ↦
    hterm (by simpa [hnil] using isTerminalPrefix_append_of_mem_validCompletions hz)
  exact (isReachableState_def μ eos T_max x ⟨x, pref⟩).mpr
    ⟨pref ++ z, (mem_suppResponses_iff μ eos T_max x _).mpr
      ⟨by rw [validResponses_def]; exact append_mem_validCompletions_of_not_isTerminalPrefix
            (pref := []) (by simpa using hpref_nt) (by simpa using hz),
       by rw [completionProb_append]; exact mul_pos hpref_pos (by simpa using hz_pos)⟩,
      ⟨pref.length, by rw [List.length_append]; omega⟩,
      by simpa using (State.atStep_append_right x pref z 0).symm⟩

/-- Finiteness of `criticFreeObjective` automatically enforces reverse absolute continuity
`(μ s).support ⊆ (π s).support` on every state reachable from prompts in `D`. -/
theorem reverse_ac_on_reachableStates_of_criticFreeObjective_ne_top
    {D : Finset (List V)} (hD : D.Nonempty) (R : List V → List V → ℝ) (eos : V) (T_max : ℕ)
    {η : ℝ} (hη : 0 < η) {φ : List V → ℝ} (hφ : ∀ x ∈ D, 0 < φ x) (μ π : Policy V)
    (hac : π.AbsContinuous μ) (hfin : criticFreeObjective D R eos T_max η φ μ π ≠ ⊤) :
    ∀ x ∈ D, ∀ s : State V, IsReachableState μ eos T_max x s →
      (μ s).support ⊆ (π s).support := by
  classical
  intro x hx; by_contra hbad; push Not at hbad
  have hex_k : ∃ k : ℕ, ∃ s : State V, s.prefixTokens.length = k ∧
      IsReachableState μ eos T_max x s ∧ ¬ (μ s).support ⊆ (π s).support :=
    let ⟨s₁, hs₁, hns₁⟩ := hbad; ⟨s₁.prefixTokens.length, s₁, rfl, hs₁, hns₁⟩
  rcases Nat.find_spec hex_k with ⟨s₀, hlen₀, hs₀_reach, hs₀_not_sub⟩
  let pref : List V := s₀.prefixTokens
  rcases exists_mem_validCompletions_completionProb_pos π eos T_max s₀ with ⟨z, hz_valid, hz_πpos⟩
  have hz_len_pos : 0 < z.length := List.length_pos_iff.mpr fun hnil ↦
    hs₀_reach.not_isTerminal ((State.isTerminal_def s₀ eos T_max).mpr
      (by simpa [hnil, pref] using isTerminalPrefix_append_of_mem_validCompletions hz_valid))
  let y : List V := pref ++ z
  have hy_valid : y ∈ validResponses eos T_max := by
    rw [validResponses_def]; exact append_mem_validCompletions_of_not_isTerminalPrefix
      (fun i hi ↦ by simpa [State.isTerminal_def] using
        (hs₀_reach.take_isReachableState (le_of_lt hi)).not_isTerminal)
      (by simpa [pref] using hz_valid)
  have hy_μpos : 0 < completionProb μ (State.initial x) y := by
    dsimp only [y]; rw [completionProb_append,
      show (⟨(State.initial x).prompt, (State.initial x).prefixTokens ++ pref⟩ : State V) = s₀ from
        State.ext (by simp [hs₀_reach.prompt_eq]) (by simp [pref])]
    exact mul_pos hs₀_reach.completionProb_prefixTokens_pos
      (completionProb_pos_of_absContinuous_inv hac s₀ z hz_πpos)
  have hstep_pos : ∀ t : Fin y.length,
      π (State.atStep x y t.1) (y[t.1]'t.2) ≠ 0 ∧ μ (State.atStep x y t.1) (y[t.1]'t.2) ≠ 0 := by
    intro t; by_cases ht : t.1 < pref.length
    · have hst : State.atStep x y t.1 = ⟨x, pref.take t.1⟩ := by
        dsimp only [y]; rw [State.atStep_append_left x pref z t.1 (le_of_lt ht)]
        exact State.ext (by simp) (by simp [prefixLt_def])
      have hμ_ne :=
        (pmf_toReal_pos_iff _ _).mp ((completionProb_initial_pos_iff μ x y).mp hy_μpos t)
      have hsub_t : (μ (State.atStep x y t.1)).support ⊆ (π (State.atStep x y t.1)).support := by
        by_contra hns; exact Nat.find_min hex_k (lt_of_lt_of_eq ht hlen₀)
          ⟨_, by rw [hst]; simp [Nat.min_eq_left (le_of_lt ht)],
            by rw [hst]; exact hs₀_reach.take_isReachableState (le_of_lt ht), hns⟩
      exact ⟨((π _).mem_support_iff _).mp (hsub_t (((μ _).mem_support_iff _).mpr hμ_ne)), hμ_ne⟩
    · have hle : pref.length ≤ t.1 := Nat.le_of_not_lt ht
      have hπ_pos : 0 < (π (State.atStep x y t.1) (y[t.1]'t.2)).toReal := by
        rw [show State.atStep x y t.1 =
              ⟨s₀.prompt, s₀.prefixTokens ++ z.take (t.1 - pref.length)⟩ by
            dsimp only [y]; rw [(Nat.add_sub_of_le hle).symm, State.atStep_append_right x pref z _]
            exact State.ext hs₀_reach.prompt_eq.symm (by simp [prefixLt_def, pref]),
          List.getElem_append_right hle]
        exact completionProb_pos_step hz_πpos
          ⟨_, by have : y.length = pref.length + z.length := List.length_append; omega⟩
      exact ⟨(pmf_toReal_pos_iff _ _).mp hπ_pos,
        (pmf_toReal_pos_iff _ _).mp (Policy.pos_of_pos_of_absContinuous hac hπ_pos)⟩
  let t₀ : Fin y.length := ⟨pref.length, by dsimp only [y]; rw [List.length_append]; omega⟩
  have hres_bot : trajectoryResidualEReal R eos T_max η x y π μ = ⊥ := by
    rw [trajectoryResidualEReal_def, finset_sum_ereal_eq_top Finset.univ _
      (fun t _ ↦ by
        rw [stepLogPlusKL_def, ennreal_log_ratio_eq_coe (hstep_pos t).1 (hstep_pos t).2]
        exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, EReal.coe_ennreal_ne_bot _⟩)
      ⟨t₀, Finset.mem_univ t₀, by
        have hs₀_eq : s₀ = ⟨x, pref⟩ := State.ext hs₀_reach.prompt_eq rfl
        rw [stepLogPlusKL_def, ennreal_log_ratio_eq_coe (hstep_pos t₀).1 (hstep_pos t₀).2,
          show State.atStep x y t₀.1 = s₀ by
            dsimp only [t₀, y]; simpa [hs₀_eq] using State.atStep_append_right x pref z 0,
          pmfKL_eq_top_of_not_support_subset hs₀_not_sub, EReal.coe_ennreal_top,
          EReal.coe_add_top]⟩, EReal.sub_top]
  let term (x' y' : List V) : ENNReal := ENNReal.ofReal (completionProb μ (State.initial x') y') *
    (ENNReal.ofReal (φ x') * erealSq (trajectoryResidualEReal R eos T_max η x' y' π μ) /
      ENNReal.ofReal (2 * η))
  have h2η : ENNReal.ofReal (2 * η) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hterm_top : term x y = ⊤ := by
    dsimp only [term]
    rw [hres_bot, erealSq_bot, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hφ x hx)).ne',
      ← (ENNReal.eq_div_iff h2η ENNReal.ofReal_ne_top).mpr (ENNReal.mul_top h2η),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hy_μpos).ne']
  have houter_top : ∑ x' ∈ D, ∑ y' ∈ validResponses eos T_max, term x' y' = ⊤ :=
    top_unique <| (top_unique <| hterm_top ▸ Finset.single_le_sum (f := term x)
      (fun _ _ ↦ bot_le) hy_valid) ▸ Finset.single_le_sum
      (f := fun x' ↦ ∑ y' ∈ validResponses eos T_max, term x' y') (fun _ _ ↦ bot_le) hx
  have hD_ne : (D.card : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hD.card_pos.ne'
  exact hfin <| by
    rw [criticFreeObjective_def]
    exact ((ENNReal.eq_div_iff hD_ne (ENNReal.natCast_ne_top _)).mpr
      ((ENNReal.mul_top hD_ne).trans houter_top.symm)).symm

/-- Exact characterization of when `criticFreeObjective` vanishes: reverse support inclusion holds
on all reachable states and every supported trajectory residual is zero. -/
theorem criticFreeObjective_eq_zero_iff_reverse_ac_and_trajectoryResidual_eq_zero
    {D : Finset (List V)} (hD : D.Nonempty) (R : List V → List V → ℝ) (eos : V) (T_max : ℕ)
    {η : ℝ} (hη : 0 < η) {φ : List V → ℝ} (hφ : ∀ x ∈ D, 0 < φ x) (μ π : Policy V)
    (hac : π.AbsContinuous μ) :
    criticFreeObjective D R eos T_max η φ μ π = 0 ↔
      (∀ x ∈ D, ∀ s : State V, IsReachableState μ eos T_max x s →
        (μ s).support ⊆ (π s).support) ∧
      (∀ x ∈ D, ∀ y ∈ suppResponses μ eos T_max x,
        trajectoryResidual R eos T_max η x y π μ = 0) := by
  refine ⟨fun hzero ↦ ?_,
    fun ⟨hrev, htraj⟩ ↦ criticFreeObjective_eq_zero_of_rev_ac_and_traj hη hrev htraj⟩
  have hrev := reverse_ac_on_reachableStates_of_criticFreeObjective_ne_top hD R eos T_max hη hφ
    μ π hac (by rw [hzero]; exact ENNReal.zero_ne_top)
  refine ⟨hrev, fun x hx y hy ↦ ?_⟩
  rw [criticFreeObjective_def, ENNReal.div_eq_zero_iff] at hzero
  have hsupp := (mem_suppResponses_iff μ eos T_max x y).mp hy
  have hsq0 := (mul_eq_zero.mp ((ENNReal.div_eq_zero_iff.mp ((mul_eq_zero.mp
    ((Finset.sum_eq_zero_iff.mp ((Finset.sum_eq_zero_iff.mp
      (hzero.resolve_right (ENNReal.natCast_ne_top _))) x hx)) y hsupp.1)).resolve_left
      (ENNReal.ofReal_pos.mpr hsupp.2).ne')).resolve_right ENNReal.ofReal_ne_top)).resolve_left
    (ENNReal.ofReal_pos.mpr (hφ x hx)).ne'
  rw [trajectoryResidualEReal_eq_coe_of_support R eos T_max η x y π μ
    (fun t ↦ (pmf_toReal_pos_iff _ _).mp ((completionProb_initial_pos_iff μ x y).mp hsupp.2 t))
    (fun t ↦ hrev x hx _ ((isReachableState_def _ _ _ _ _).mpr ⟨y, hy, t, rfl⟩)),
    erealSq_eq_zero_iff, EReal.coe_eq_zero] at hsq0
  exact hsq0

end CriticFree

/-! ### 4. Stopped Martingale Process -/

private theorem not_isTerminalPrefix_take_append_singleton {eos : V} {T_max : ℕ} {pref : List V}
    {a : V} (hpref_nt : ∀ i < pref.length, ¬ isTerminalPrefix eos T_max (pref.take i))
    (hterm : ¬ isTerminalPrefix eos T_max pref) :
    ∀ i < (pref ++ [a]).length, ¬ isTerminalPrefix eos T_max ((pref ++ [a]).take i) := fun i hi ↦ by
  by_cases hip : i < pref.length
  · rw [List.take_append_of_le_length (le_of_lt hip)]; exact hpref_nt i hip
  · have hi_eq : i = pref.length := by simp at hi; omega
    simpa [hi_eq] using hterm

section Martingale
variable [Fintype V] (R : List V → List V → ℝ) (eos : V) (T_max : ℕ) (η : ℝ) (π μ : Policy V)

/-- Stopped token-level residual `D_t`: `tokenResidual` for `t < y.length` and `0` thereafter. -/
noncomputable def stoppedResidual (x y : List V) (t : ℕ) : ℝ :=
  if ht : t < y.length then tokenResidual R eos T_max η π μ (State.atStep x y t) (y[t]'ht) else 0
/-- Unfolding lemma for `stoppedResidual`. -/
theorem stoppedResidual_def (x y : List V) (t : ℕ) : stoppedResidual R eos T_max η π μ x y t =
    if ht : t < y.length then tokenResidual R eos T_max η π μ (State.atStep x y t) (y[t]'ht)
    else 0 := by rw [stoppedResidual]
/-- The stopped martingale partial sum `M_n = ∑_{t < n} D_t`. -/
noncomputable def martingalePartialSum (x y : List V) (n : ℕ) : ℝ :=
  ∑ t ∈ Finset.range n, stoppedResidual R eos T_max η π μ x y t
/-- Unfolding lemma for `martingalePartialSum`. -/
theorem martingalePartialSum_def (x y : List V) (n : ℕ) :
    martingalePartialSum R eos T_max η π μ x y n =
      ∑ t ∈ Finset.range n, stoppedResidual R eos T_max η π μ x y t := by rw [martingalePartialSum]
/-- The martingale partial sum at step `0` is `0`. -/
@[simp] theorem martingalePartialSum_zero (x y : List V) :
    martingalePartialSum R eos T_max η π μ x y 0 = 0 := by simp [martingalePartialSum_def]
/-- One-step recursion for `martingalePartialSum`. -/
theorem martingalePartialSum_succ (x y : List V) (n : ℕ) :
    martingalePartialSum R eos T_max η π μ x y (n + 1) =
      martingalePartialSum R eos T_max η π μ x y n + stoppedResidual R eos T_max η π μ x y n := by
  rw [martingalePartialSum_def, martingalePartialSum_def, Finset.sum_range_succ]
/-- After the response terminates (`y.length ≤ n`), `martingalePartialSum` remains constant. -/
theorem martingalePartialSum_of_le_length (x y : List V) {n : ℕ} (hn : y.length ≤ n) :
    martingalePartialSum R eos T_max η π μ x y n =
      martingalePartialSum R eos T_max η π μ x y y.length := by
  rw [martingalePartialSum_def, martingalePartialSum_def]
  refine (Finset.sum_subset (Finset.range_mono hn) fun t _ hnot ↦ ?_).symm
  rw [Finset.mem_range, not_lt] at hnot
  rw [stoppedResidual_def, dite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hnot h).elim]
/-- At `n = T_max`, the stopped martingale partial sum along any valid response equals
`trajectoryResidual`. -/
theorem martingalePartialSum_eq_trajectoryResidual (x : List V) {y : List V}
    (hy : y ∈ validResponses eos T_max) :
    martingalePartialSum R eos T_max η π μ x y T_max =
      trajectoryResidual R eos T_max η x y π μ := by
  rw [martingalePartialSum_of_le_length R eos T_max η π μ x y (length_le_of_mem_validResponses hy),
    martingalePartialSum_def, trajectoryResidual_eq_sum_tokenResidual R eos T_max η π μ hy x,
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [stoppedResidual_def]; simp [t.2]

/-- Explicit one-step martingale difference property: the conditional expectation of the next
stopped residual given a non-terminal prefix vanishes under `μ`. -/
theorem expected_next_stoppedResidual_given_prefix_eq_zero (x pref : List V)
    (hnot : ¬ isTerminalPrefix eos T_max pref)
    (hsub : (μ ⟨x, pref⟩).support ⊆ (π ⟨x, pref⟩).support) :
    ∑ a : V, (μ ⟨x, pref⟩ a).toReal *
      stoppedResidual R eos T_max η π μ x (pref ++ [a]) pref.length = 0 := by
  simp_rw [show ∀ a : V, stoppedResidual R eos T_max η π μ x (pref ++ [a]) pref.length =
      tokenResidual R eos T_max η π μ ⟨x, pref⟩ a from fun a ↦ by
    simp [stoppedResidual_def, show State.atStep x (pref ++ [a]) pref.length = ⟨x, pref⟩ by
      simpa using State.atStep_append_right x pref [a] 0]]
  exact sum_tokenResidual_eq_zero R eos T_max η π μ (by simpa [State.isTerminal_def] using hnot)
    hsub

private theorem martingalePartialSum_append_eq (x pref z : List V) :
    martingalePartialSum R eos T_max η π μ x (pref ++ z) pref.length =
      martingalePartialSum R eos T_max η π μ x pref pref.length := by
  rw [martingalePartialSum_def, martingalePartialSum_def]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Finset.mem_range] at ht
  simp only [stoppedResidual_def, lt_of_lt_of_le ht (by simp : pref.length ≤ (pref ++ z).length),
    ht, ↓reduceDIte, State.atStep_append_left x pref z t (le_of_lt ht), List.getElem_append_left ht]

private theorem expected_trajectoryResidual_aux (x : List V)
    (hsub : ∀ s : State V, IsReachableState μ eos T_max x s → (μ s).support ⊆ (π s).support) :
    ∀ (k : ℕ) (pref : List V), T_max - pref.length ≤ k →
      (∀ i < pref.length, ¬ isTerminalPrefix eos T_max (pref.take i)) →
      0 < completionProb μ (State.initial x) pref →
      ∑ z ∈ validCompletions eos T_max pref,
          completionProb μ ⟨x, pref⟩ z * trajectoryResidual R eos T_max η x (pref ++ z) π μ =
        martingalePartialSum R eos T_max η π μ x pref pref.length
  | k, pref, hk, hpref_nt, hpref_pos => by
    by_cases hterm : isTerminalPrefix eos T_max pref
    · rw [validCompletions_of_isTerminal hterm, Finset.sum_singleton, completionProb_nil,
        one_mul, List.append_nil]
      have hvalid : pref ∈ validResponses eos T_max := by
        rw [validResponses_def]
        simpa using append_mem_validCompletions_of_not_isTerminalPrefix (pref := []) (u := pref)
          (w := []) (by simpa using hpref_nt)
          (by rw [List.nil_append, validCompletions_of_isTerminal hterm]; simp)
      rw [← martingalePartialSum_eq_trajectoryResidual R eos T_max η π μ x hvalid,
        martingalePartialSum_of_le_length R eos T_max η π μ x pref
          (length_le_of_mem_validResponses hvalid)]
    · have hlen : pref.length < T_max := by
        rw [isTerminalPrefix_def, not_or, not_le] at hterm; exact hterm.2
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
      rw [sum_validCompletions_of_not_isTerminal hterm]
      have hstep_eq : ∀ a : V, ∑ z ∈ validCompletions eos T_max (pref ++ [a]),
            completionProb μ ⟨x, pref⟩ (a :: z) *
              trajectoryResidual R eos T_max η x (pref ++ a :: z) π μ =
          (μ ⟨x, pref⟩ a).toReal * (martingalePartialSum R eos T_max η π μ x pref pref.length +
            stoppedResidual R eos T_max η π μ x (pref ++ [a]) pref.length) := fun a ↦ by
        simp only [completionProb_cons, mul_assoc, ← Finset.mul_sum]
        by_cases ha : (μ ⟨x, pref⟩ a).toReal = 0
        · simp [ha]
        · have hst : State.step ⟨x, pref⟩ a = ⟨x, pref ++ [a]⟩ := State.ext (by simp) (by simp)
          have hpos' : 0 < completionProb μ (State.initial x) (pref ++ [a]) := by
            rw [completionProb_append]; exact mul_pos hpref_pos
              (by simpa using lt_of_le_of_ne (pmf_toReal_nonneg (μ ⟨x, pref⟩) a) (Ne.symm ha))
          have hsum_eq : ∑ z ∈ validCompletions eos T_max (pref ++ [a]),
              completionProb μ (State.step ⟨x, pref⟩ a) z *
                trajectoryResidual R eos T_max η x (pref ++ a :: z) π μ =
              ∑ z ∈ validCompletions eos T_max (pref ++ [a]),
                completionProb μ ⟨x, pref ++ [a]⟩ z *
                  trajectoryResidual R eos T_max η x ((pref ++ [a]) ++ z) π μ :=
            Finset.sum_congr rfl fun _ _ ↦ by rw [hst]; simp [List.append_assoc]
          rw [hsum_eq, expected_trajectoryResidual_aux x hsub k' (pref ++ [a]) (by simp; omega)
              (not_isTerminalPrefix_take_append_singleton hpref_nt hterm) hpos',
            show (pref ++ [a]).length = pref.length + 1 by simp,
            martingalePartialSum_succ, martingalePartialSum_append_eq]
      simp_rw [hstep_eq, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        (μ ⟨x, pref⟩).sum_toReal_eq_one, one_mul,
        expected_next_stoppedResidual_given_prefix_eq_zero R eos T_max η π μ x pref hterm
          (hsub _ (reachable_of_nonterm_prefix hterm hpref_nt hpref_pos)), add_zero]

/-- Martingale projection identity: the conditional expectation of `trajectoryResidual` given a
supported non-terminal prefix equals `martingalePartialSum` at that prefix. -/
theorem expected_trajectoryResidual_given_prefix_eq_martingalePartialSum (x pref : List V)
    (hpref_nt : ∀ i < pref.length, ¬ isTerminalPrefix eos T_max (pref.take i))
    (hpref_pos : 0 < completionProb μ (State.initial x) pref)
    (hsub : ∀ s : State V, IsReachableState μ eos T_max x s → (μ s).support ⊆ (π s).support) :
    ∑ z ∈ validCompletions eos T_max pref,
        completionProb μ ⟨x, pref⟩ z * trajectoryResidual R eos T_max η x (pref ++ z) π μ =
      martingalePartialSum R eos T_max η π μ x pref pref.length :=
  expected_trajectoryResidual_aux R eos T_max η π μ x hsub (T_max - pref.length) pref le_rfl
    hpref_nt hpref_pos

private theorem martingalePartialSum_eq_zero_of_traj_zero (x pref : List V)
    (hpref_nt : ∀ i < pref.length, ¬ isTerminalPrefix eos T_max (pref.take i))
    (hpref_pos : 0 < completionProb μ (State.initial x) pref)
    (hsub : ∀ s : State V, IsReachableState μ eos T_max x s → (μ s).support ⊆ (π s).support)
    (htraj : ∀ y ∈ suppResponses μ eos T_max x, trajectoryResidual R eos T_max η x y π μ = 0) :
    martingalePartialSum R eos T_max η π μ x pref pref.length = 0 := by
  rw [← expected_trajectoryResidual_given_prefix_eq_martingalePartialSum R eos T_max η π μ x pref
    hpref_nt hpref_pos hsub]
  refine Finset.sum_eq_zero fun z hz ↦ ?_
  by_cases hcz : completionProb μ ⟨x, pref⟩ z = 0
  · simp [hcz]
  · rw [htraj _ ((mem_suppResponses_iff μ eos T_max x _).mpr
      ⟨by rw [validResponses_def]; exact append_mem_validCompletions_of_not_isTerminalPrefix
            (pref := []) (by simpa using hpref_nt) (by simpa using hz),
       by rw [completionProb_append]; exact mul_pos hpref_pos
            (by simpa using lt_of_le_of_ne (completionProb_nonneg μ _ _) (Ne.symm hcz))⟩),
      mul_zero]

/-- If every supported trajectory residual vanishes and reverse support inclusion holds on
reachable states, then every token-level residual vanishes on reachable supported transitions. -/
theorem tokenResidual_eq_zero_of_trajectoryResidual_eq_zero (x : List V)
    (hsub : ∀ s : State V, IsReachableState μ eos T_max x s → (μ s).support ⊆ (π s).support)
    (htraj : ∀ y ∈ suppResponses μ eos T_max x, trajectoryResidual R eos T_max η x y π μ = 0)
    {s : State V} (hs : IsReachableState μ eos T_max x s) {a : V} (ha : 0 < (μ s a).toReal) :
    tokenResidual R eos T_max η π μ s a = 0 := by
  let pref : List V := s.prefixTokens
  have hs_eq : s = ⟨x, pref⟩ := State.ext hs.prompt_eq rfl
  have hpref_nt : ∀ i < pref.length, ¬ isTerminalPrefix eos T_max (pref.take i) := fun i hi ↦ by
    simpa [State.isTerminal_def] using (hs.take_isReachableState (le_of_lt hi)).not_isTerminal
  have hM_pref := martingalePartialSum_eq_zero_of_traj_zero R eos T_max η π μ x pref hpref_nt
    hs.completionProb_prefixTokens_pos hsub htraj
  have hM_step := martingalePartialSum_eq_zero_of_traj_zero R eos T_max η π μ x (pref ++ [a])
    (not_isTerminalPrefix_take_append_singleton hpref_nt
      (by simpa [State.isTerminal_def, pref] using hs.not_isTerminal))
    (by rw [completionProb_append]
        exact mul_pos hs.completionProb_prefixTokens_pos (by simpa [← hs_eq] using ha)) hsub htraj
  rw [show (pref ++ [a]).length = pref.length + 1 by simp, martingalePartialSum_succ,
    martingalePartialSum_append_eq, hM_pref, zero_add] at hM_step
  simpa [stoppedResidual_def, show State.atStep x (pref ++ [a]) pref.length = s by
    rw [hs_eq]; simpa using State.atStep_append_right x pref [a] 0] using hM_step

end Martingale

/-! ### 5. Characterization and Uniqueness of Critic-Free PMD Minimizers -/

section Theorem1
variable [Fintype V]

/-- Vanishing of the token-level PMD residual on all `μ`-supported tokens together with mutual
support inclusion forces `π s = advPmdOptPolicy R eos T_max μ η s`. -/
theorem eq_advPmdOptPolicy_of_tokenResidual_eq_zero (R : List V → List V → ℝ) (eos : V)
    (T_max : ℕ) (η : ℝ) (π μ : Policy V) {s : State V}
    (hsub_πμ : (π s).support ⊆ (μ s).support) (hsub_μπ : (μ s).support ⊆ (π s).support)
    (hd : ∀ a : V, 0 < (μ s a).toReal → tokenResidual R eos T_max η π μ s a = 0) :
    π s = advPmdOptPolicy R eos T_max μ η s := by
  have hformula : ∀ a : V, (π s a).toReal = (μ s a).toReal *
      Real.exp (η * advantageFn R eos T_max μ s a) * Real.exp (-pmfKLReal (μ s) (π s)) := fun a ↦ by
    by_cases hμ : μ s a = 0
    · have hπ : π s a = 0 := by
        by_contra hne
        exact ((μ s).mem_support_iff a).mp (hsub_πμ (((π s).mem_support_iff a).mpr hne)) hμ
      simp [(pmf_toReal_eq_zero_iff (μ s) a).mpr hμ, (pmf_toReal_eq_zero_iff (π s) a).mpr hπ]
    · have hμ_pos := (pmf_toReal_pos_iff (μ s) a).mpr hμ
      have hπ_pos := (pmf_mem_support_iff_toReal_pos (π s) a).mp
        (hsub_μπ (((μ s).mem_support_iff a).mpr hμ))
      have hres := hd a hμ_pos; rw [tokenResidual_def] at hres
      have hexp := congrArg Real.exp (show Real.log ((π s a).toReal / (μ s a).toReal) =
        η * advantageFn R eos T_max μ s a + (-pmfKLReal (μ s) (π s)) by linarith)
      rw [Real.exp_log (div_pos hπ_pos hμ_pos), Real.exp_add] at hexp
      linarith [(div_eq_iff hμ_pos.ne').mp hexp]
  have hZ_mul : advPmdPartitionFn R eos T_max μ η s * Real.exp (-pmfKLReal (μ s) (π s)) = 1 := by
    rw [← (π s).sum_toReal_eq_one, advPmdPartitionFn_def, pmdPartitionFn_def, expectPMF_def,
      Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ (hformula a).symm
  have hexp_eq : Real.exp (-pmfKLReal (μ s) (π s)) = 1 / advPmdPartitionFn R eos T_max μ η s := by
    have hZ_ne := (advPmdPartitionFn_pos R eos T_max μ η s).ne'; field_simp [hZ_ne]; linarith
  exact pmf_ext_toReal fun a ↦ by rw [hformula a, hexp_eq, advPmdOptPolicy_toReal]; ring

/-- If `π₁` and `π₂` agree on all states reachable from `x` under `μ` and `π₂.AbsContinuous μ`,
then they assign identical completion probabilities to every valid response from `x`. -/
theorem completionProb_eq_of_eq_on_reachableStates (μ π₁ π₂ : Policy V) (eos : V) (T_max : ℕ)
    (x : List V) (hac₂ : π₂.AbsContinuous μ)
    (heq : ∀ s : State V, IsReachableState μ eos T_max x s → π₁ s = π₂ s)
    {y : List V} (hy : y ∈ validResponses eos T_max) :
    completionProb π₁ (State.initial x) y = completionProb π₂ (State.initial x) y := by
  classical
  by_cases hpos : 0 < completionProb μ (State.initial x) y
  · have hsupp := (mem_suppResponses_iff μ eos T_max x y).mpr ⟨hy, hpos⟩
    rw [completionProb_initial_eq_prod, completionProb_initial_eq_prod]
    exact Finset.prod_congr rfl fun t _ ↦ by
      rw [heq _ ((isReachableState_def _ _ _ _ _).mpr ⟨y, hsupp, t, rfl⟩)]
  · have hex_t : ∃ t : ℕ, ∃ ht : t < y.length, (μ (State.atStep x y t) (y[t]'ht)).toReal = 0 := by
      rw [completionProb_initial_pos_iff] at hpos; push Not at hpos
      rcases hpos with ⟨t, hle⟩; exact ⟨t.1, t.2, le_antisymm hle (pmf_toReal_nonneg _ _)⟩
    let t₀ : ℕ := Nat.find hex_t; rcases Nat.find_spec hex_t with ⟨ht₀, hμ₀⟩
    have hs₀_reach : IsReachableState μ eos T_max x (State.atStep x y t₀) := by
      rw [show State.atStep x y t₀ = ⟨x, y.take t₀⟩ from
        State.ext (by simp) (by simp [prefixLt_def])]
      refine reachable_of_nonterm_prefix
        (by simpa [State.isTerminal_def, prefixLt_def] using
          not_isTerminal_atStep_of_mem_validResponses hy x ht₀)
        (fun i hi ↦ by
          have hi_lt : i < t₀ := lt_of_lt_of_le hi (List.length_take_le t₀ y)
          rw [List.take_take, Nat.min_eq_left (le_of_lt hi_lt)]
          exact not_isTerminalPrefix_take_of_mem_validCompletions
            (by simpa [validResponses_def] using hy) (lt_trans hi_lt ht₀))
        ((completionProb_initial_pos_iff μ x (y.take t₀)).mpr fun j ↦ by
          have hj : j.1 < t₀ := lt_of_lt_of_le j.2 (List.length_take_le t₀ y)
          rw [show State.atStep x (y.take t₀) j.1 = State.atStep x y j.1 from State.ext (by simp)
            (by simp [prefixLt_def, List.take_take, Nat.min_eq_left (le_of_lt hj)]),
            List.getElem_take]
          exact lt_of_le_of_ne (pmf_toReal_nonneg _ _)
            (Ne.symm fun h0 ↦ Nat.find_min hex_t hj ⟨lt_trans hj ht₀, h0⟩))
    have hπ₂0 := (Policy.absContinuous_iff_toReal π₂ μ).mp hac₂ _ _ hμ₀
    rw [completionProb_initial_eq_prod, completionProb_initial_eq_prod,
      Finset.prod_eq_zero (Finset.mem_univ (⟨t₀, ht₀⟩ : Fin y.length))
        (by rw [heq _ hs₀_reach, hπ₂0]),
      Finset.prod_eq_zero (Finset.mem_univ (⟨t₀, ht₀⟩ : Fin y.length)) hπ₂0]

/-- Agreement on all reachable states from `x` implies equality of canonical initial
`completionPMF` distributions. -/
theorem completionPMF_eq_of_eq_on_reachableStates (μ π₁ π₂ : Policy V) (eos : V) (T_max : ℕ)
    (x : List V) (hac₂ : π₂.AbsContinuous μ)
    (heq : ∀ s : State V, IsReachableState μ eos T_max x s → π₁ s = π₂ s) :
    completionPMF π₁ eos T_max (State.initial x) = completionPMF π₂ eos T_max (State.initial x) :=
  (completionPMF_eq_iff π₁ π₂ eos T_max (State.initial x)).mpr fun _ hy ↦
    completionProb_eq_of_eq_on_reachableStates μ π₁ π₂ eos T_max x hac₂ heq
      (by simpa [validResponses_def] using hy)

/-- Any policy `π` satisfying `π.AbsContinuous μ` with zero critic-free objective agrees with
`advPmdOptPolicy` on every state reachable from prompts in `D`. -/
theorem criticFree_unique_on_reachableStates {D : Finset (List V)} (hD : D.Nonempty)
    (R : List V → List V → ℝ) (eos : V) (T_max : ℕ) {η : ℝ} (hη : 0 < η)
    {φ : List V → ℝ} (hφ : ∀ x ∈ D, 0 < φ x) (μ π : Policy V) (hac : π.AbsContinuous μ)
    (hzero : criticFreeObjective D R eos T_max η φ μ π = 0) :
    ∀ x ∈ D, ∀ s : State V, IsReachableState μ eos T_max x s →
      π s = advPmdOptPolicy R eos T_max μ η s := by
  have ⟨hrev, htraj⟩ :=
    (criticFreeObjective_eq_zero_iff_reverse_ac_and_trajectoryResidual_eq_zero
      hD R eos T_max hη hφ μ π hac).mp hzero
  exact fun x hx s hs ↦ eq_advPmdOptPolicy_of_tokenResidual_eq_zero R eos T_max η π μ
    ((Policy.absContinuous_def _ _).mp hac s) (hrev x hx s hs) fun _ ha ↦
      tokenResidual_eq_zero_of_trajectoryResidual_eq_zero R eos T_max η π μ x
        (hrev x hx) (htraj x hx) hs ha

/-- Global minimizers of `criticFreeObjective` over all `π'` with `π'.AbsContinuous μ` are
precisely the policies agreeing with `advPmdOptPolicy` on all reachable states from `D` and
inducing the identical initial `completionPMF` on every prompt in `D`. -/
theorem criticFree_minimizer_eq_advPmdOptPolicy {D : Finset (List V)} (hD : D.Nonempty)
    (R : List V → List V → ℝ) (eos : V) (T_max : ℕ) {η : ℝ} (hη : 0 < η)
    {φ : List V → ℝ} (hφ : ∀ x ∈ D, 0 < φ x) (μ π : Policy V) (hac : π.AbsContinuous μ) :
    (∀ π' : Policy V, π'.AbsContinuous μ →
        criticFreeObjective D R eos T_max η φ μ π ≤
          criticFreeObjective D R eos T_max η φ μ π') ↔
      (∀ x ∈ D, ∀ s : State V, IsReachableState μ eos T_max x s →
        π s = advPmdOptPolicy R eos T_max μ η s) ∧
      (∀ x ∈ D,
        completionPMF π eos T_max (State.initial x) =
          completionPMF (advPmdOptPolicy R eos T_max μ η) eos T_max (State.initial x)) := by
  have hopt_ac : (advPmdOptPolicy R eos T_max μ η).AbsContinuous μ := by
    rw [advPmdOptPolicy_def]; exact pmdOptPolicy_absContinuous μ η _
  refine ⟨fun hmin ↦ ?_, fun ⟨hreach, _⟩ π' _ ↦ ?_⟩
  · have hreach := criticFree_unique_on_reachableStates hD R eos T_max hη hφ μ π hac <|
      le_zero_iff.mp <| by
        rw [← criticFreeObjective_advPmdOptPolicy D R eos T_max hη φ μ]; exact hmin _ hopt_ac
    exact ⟨hreach, fun x hx ↦ completionPMF_eq_of_eq_on_reachableStates μ π
      (advPmdOptPolicy R eos T_max μ η) eos T_max x hopt_ac (hreach x hx)⟩
  · rw [criticFreeObjective_eq_zero_of_rev_ac_and_traj hη
      (fun x hx s hs ↦ by
        rw [hreach x hx s hs, advPmdOptPolicy_def]
        exact (Policy.absContinuous_def _ _).mp (absContinuous_pmdOptPolicy μ η _) s)
      (fun x hx y hy ↦ by
        rw [show trajectoryResidual R eos T_max η x y π μ =
            trajectoryResidual R eos T_max η x y (advPmdOptPolicy R eos T_max μ η) μ by
            rw [trajectoryResidual_def, trajectoryResidual_def]; congr 1
            exact Finset.sum_congr rfl fun t _ ↦ by
              rw [hreach x hx _ ((isReachableState_def _ _ _ _ _).mpr ⟨y, hy, t, rfl⟩)]]
        exact trajectoryResidual_advPmdOptPolicy_eq_zero R eos T_max μ η x hy)]
    exact bot_le

end Theorem1

/-! ### 6. Concrete Non-Degenerate Intended-Domain and Infinity-Penalty Witness -/

/-- Non-vacuity and infinity-penalty witness on `Fin 3` (`eos = 0`, `T_max = 2`, `D = {[1]}`,
`R ∈ {-1, 1}`, `η = 1`, `φ = 1`, uniform `μ`): `advPmdOptPolicy ≠ μ` achieves objective `0`, `μ`
has strictly positive finite objective, and a degenerate `μ`-AC policy incurs `⊤`. -/
theorem intendedDomain_criticFreePMD_nonvacuous :
    ∃ (D : Finset (List (Fin 3))) (R : List (Fin 3) → List (Fin 3) → ℝ)
      (eos : Fin 3) (T_max : ℕ) (η : ℝ) (φ : List (Fin 3) → ℝ) (μ : Policy (Fin 3)),
      D.Nonempty ∧ BoundedReward R ∧
      (∃ x ∈ D, ∃ y₁ ∈ validResponses eos T_max, ∃ y₂ ∈ validResponses eos T_max,
        R x y₁ = 1 ∧ R x y₂ = -1) ∧
      0 < η ∧ (∀ x ∈ D, 0 < φ x) ∧
      (advPmdOptPolicy R eos T_max μ η).AbsContinuous μ ∧
      advPmdOptPolicy R eos T_max μ η ≠ μ ∧
      criticFreeObjective D R eos T_max η φ μ (advPmdOptPolicy R eos T_max μ η) = 0 ∧
      0 < criticFreeObjective D R eos T_max η φ μ μ ∧
      criticFreeObjective D R eos T_max η φ μ μ < ⊤ ∧
      ∃ π₀ : Policy (Fin 3), π₀.AbsContinuous μ ∧
        criticFreeObjective D R eos T_max η φ μ π₀ = ⊤ := by
  let D : Finset (List (Fin 3)) := {[1]}; let eos : Fin 3 := 0; let T_max : ℕ := 2
  let R : List (Fin 3) → List (Fin 3) → ℝ := fun _ y ↦ if y = [0] then 1 else -1
  let η : ℝ := 1; let φ : List (Fin 3) → ℝ := fun _ ↦ 1
  let μ : Policy (Fin 3) := fun _ ↦ pmfOfReal (fun _ : Fin 3 ↦ (1 / 3 : ℝ))
    (fun _ ↦ by norm_num) (by norm_num [Fin.sum_univ_three])
  have hD : D.Nonempty := Finset.singleton_nonempty [1]
  have hη : (0 : ℝ) < η := zero_lt_one; have hφ : ∀ x ∈ D, 0 < φ x := fun _ _ ↦ zero_lt_one
  have hμ_val : ∀ s a, (μ s a).toReal = 1 / 3 := fun _ a ↦ pmfOfReal_toReal _ _ _ a
  have hμ_pos : ∀ s a, 0 < (μ s a).toReal := fun s a ↦ by rw [hμ_val s a]; norm_num
  have hμ_supp : ∀ s, (μ s).support = Set.univ := fun s ↦ Set.eq_univ_of_forall fun a ↦
    (pmf_mem_support_iff_toReal_pos _ _).mpr (hμ_pos s a)
  have hnt_nil : ¬ isTerminalPrefix eos T_max [] := by rw [isTerminalPrefix_def]; simp [T_max]
  have hnt_one : ¬ isTerminalPrefix eos T_max [1] := by rw [isTerminalPrefix_def]; simp [eos, T_max]
  have hy₁_valid : [0] ∈ validResponses eos T_max := by
    rw [validResponses_def]; refine cons_mem_validCompletions_of_not_isTerminalPrefix hnt_nil ?_
    rw [validCompletions_of_isTerminal (by rw [isTerminalPrefix_def]; left; simp [eos])]; simp
  have hy₂_valid : [1, 0] ∈ validResponses eos T_max := by
    rw [validResponses_def]; refine cons_mem_validCompletions_of_not_isTerminalPrefix hnt_nil ?_
    refine cons_mem_validCompletions_of_not_isTerminalPrefix (by simpa using hnt_one) ?_
    rw [validCompletions_of_isTerminal (by rw [isTerminalPrefix_def]; right; simp [T_max])]; simp
  let s₀ : State (Fin 3) := State.initial [1]
  have hs₀_reach : IsReachableState μ eos T_max [1] s₀ :=
    (isReachableState_def _ _ _ _ _).mpr ⟨[0], (mem_suppResponses_iff μ eos T_max [1] [0]).mpr
      ⟨hy₁_valid, by simp [completionProb_cons, completionProb_nil, hμ_val]⟩,
      ⟨0, by simp⟩, State.ext (by simp [s₀]) (by simp [s₀])⟩
  have hQ0 : actionValueFn R eos T_max μ s₀ 0 = 1 := by
    rw [actionValueFn_def, valueFn_of_isTerminal R eos T_max μ
      (by rw [State.isTerminal_def, isTerminalPrefix_def]; left; simp [s₀, eos])]; simp [s₀, R]
  have hQ1 : actionValueFn R eos T_max μ s₀ 1 = -1 := by
    rw [actionValueFn_def, valueFn_eq_sum_valueFn_step R eos T_max μ
      (by simpa [State.isTerminal_def, s₀] using hnt_one)]
    simp_rw [show ∀ a : Fin 3, (μ (s₀.step 1) a).toReal *
        valueFn R eos T_max μ ((s₀.step 1).step a) = (1 / 3 : ℝ) * (-1) from fun a ↦ by
      rw [hμ_val (s₀.step 1) a, valueFn_of_isTerminal R eos T_max μ
        (by rw [State.isTerminal_def, isTerminalPrefix_def]; right; simp [s₀, T_max])]
      simp [s₀, R]]
    norm_num [Fin.sum_univ_three]
  have hne_s₀ : advPmdOptPolicy R eos T_max μ η s₀ ≠ μ s₀ := fun heq ↦ by
    have h0 := congrArg (fun p : PMF (Fin 3) ↦ (p 0).toReal) heq
    have h1 := congrArg (fun p : PMF (Fin 3) ↦ (p 1).toReal) heq
    simp only [advPmdOptPolicy_toReal, hμ_val] at h0 h1
    have hmul := (div_left_inj₀ (advPmdPartitionFn_pos R eos T_max μ η s₀).ne').mp
      (h0.trans h1.symm)
    have hadv : advantageFn R eos T_max μ s₀ 0 = advantageFn R eos T_max μ s₀ 1 := by
      simpa [η] using Real.exp_injective (by linarith :
        Real.exp (η * advantageFn R eos T_max μ s₀ 0) =
          Real.exp (η * advantageFn R eos T_max μ s₀ 1))
    rw [advantageFn_def, advantageFn_def, hQ0, hQ1] at hadv; linarith
  let π₀ : Policy (Fin 3) := fun _ ↦ PMF.pure (0 : Fin 3)
  have hπ₀_ac : π₀.AbsContinuous μ :=
    (Policy.absContinuous_def _ _).mpr fun s ↦ by rw [hμ_supp s]; exact Set.subset_univ _
  refine ⟨D, R, eos, T_max, η, φ, μ, hD,
    (boundedReward_def R).mpr fun _ y ↦ by dsimp only [R]; split_ifs <;> norm_num,
    ⟨[1], Finset.mem_singleton_self [1], [0], hy₁_valid, [1, 0], hy₂_valid,
      by simp [R], by simp [R]⟩,
    hη, hφ, by rw [advPmdOptPolicy_def]; exact pmdOptPolicy_absContinuous μ η _,
    fun h ↦ hne_s₀ (congrFun h s₀), criticFreeObjective_advPmdOptPolicy D R eos T_max hη φ μ,
    pos_iff_ne_zero.mpr fun hzero ↦ hne_s₀ (criticFree_unique_on_reachableStates hD R eos T_max
      hη hφ μ μ (Policy.absContinuous_refl μ) hzero [1] (Finset.mem_singleton_self [1])
      s₀ hs₀_reach).symm, ?_, π₀, hπ₀_ac, ?_⟩
  · rw [lt_top_iff_ne_top, criticFreeObjective_def]
    refine ENNReal.div_ne_top
      (ENNReal.sum_lt_top.mpr fun x _ ↦ ENNReal.sum_lt_top.mpr fun y _ ↦ ?_).ne (by simp [D])
    rw [trajectoryResidualEReal_eq_coe_of_support R eos T_max η x y μ μ
      (fun t ↦ (pmf_toReal_pos_iff _ _).mp (hμ_pos (State.atStep x y t.1) (y[t.1]'t.2)))
      (fun _ ↦ Set.Subset.rfl), erealSq_coe]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.div_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
      (ENNReal.ofReal_pos.mpr (by norm_num [η])).ne')
  · by_contra hfin
    have hmem : (1 : Fin 3) ∈ (π₀ s₀).support :=
      reverse_ac_on_reachableStates_of_criticFreeObjective_ne_top hD R eos T_max hη hφ
        μ π₀ hπ₀_ac hfin [1] (Finset.mem_singleton_self [1]) s₀ hs₀_reach
        (by rw [hμ_supp s₀]; trivial)
    simp [π₀] at hmem

end Papers.arxiv_2609_15987
