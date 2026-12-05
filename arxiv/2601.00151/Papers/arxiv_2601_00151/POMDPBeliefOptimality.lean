module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Devran Kara, "Reinforcement Learning
   with Function Approximation for Non-Markov Processes", arXiv:2601.00151 (v1),
   https://arxiv.org/abs/2601.00151. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00151.POMDPBeliefValueBridge

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Finite-Memory Belief-MDP Optimality Preservation (Section 4.2)

Formalizes the optimality-preservation theorems from Section 4.2 of `arXiv:2601.00151v1` under
standard Lean axioms, bridging `belOptValue`, `pomdpTailValue`, and `pomdpOptValue`:
$$\mathbb{E}[J_\beta^*(Z_0)] = \mathbb{E}[J_\beta^*(\mu_{-N}, H_0)]
  = \mathbb{E}[J_\beta^*(\mu_0)].$$

## Main declarations

- `Papers.arxiv_2601_00151.integral_belOptValue_eq_iInf_pomdpTailValue`: equality of
  expected optimal belief-MDP value $\mathbb{E}[J_\beta^*(Z_0)] =
  \mathbb{E}[J_\beta^*(\mu_{-N}, H_0)]$ with the infimum of `pomdpTailValue` over policies
  matching `γInit` on the initial $N$-step window.
- `Papers.arxiv_2601_00151.integral_belOptValue_zero_eq_pomdpOptValue`: zero-memory
  specialization $\mathbb{E}[J_\beta^*(Z_0)] = J_\beta^*(\mu_0)$ for $N = 0$.
- `Papers.arxiv_2601_00151.measurable_pomdpOptValue`: measurability of
  $\mu \mapsto J_\beta^*(\mu)$ on `ProbabilityMeasure X`.
- `Papers.arxiv_2601_00151.integral_belOptValue_eq_integral_pomdpOptValue`: full
  Section 4.2 optimality preservation $\mathbb{E}[J_\beta^*(Z_0)] = \mathbb{E}[J_\beta^*(\mu_0)]$
  where $\mu_0$ is the predictor belief `fwdPriorFin P μ₀ N le_rfl h.1 h.2` after $(Y_{[0,N-1]},
  U_{[0,N-1]})$.

## Source correspondence

- `linear_pomdp_arxiv.tex` (`arXiv:2601.00151v1`), Section 4.2.
-/

public section

namespace Papers.arxiv_2601_00151

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability
open scoped ENNReal NNReal

section BeliefMDPOptimalityPreservation

private lemma abs_pomdpTailValue_le {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] (P : POMDP X Y U) {M_c : ℝ} (hc_bdd : ∀ x u, |P.c x u| ≤ M_c)
    (N : ℕ) (μ : Measure X) [IsProbabilityMeasure μ] (γ : AdmissiblePolicy Y U) :
    |pomdpTailValue P N μ γ| ≤ M_c / (1 - P.β) := by
  have hle : ∀ t : ℕ,
      ‖P.β ^ t * ∫ ω, P.c (ω (t + N)).1 (ω (t + N)).2.2 ∂(pomdpTrajLaw P μ γ)‖ ≤
        M_c * P.β ^ t := fun t ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg P.hβ_nonneg t), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (abs_integral_le_of_ae_le (ae_of_all _ fun ω ↦ hc_bdd _ _)) (pow_nonneg P.hβ_nonneg t)
  have hsum : Summable fun t : ℕ ↦ M_c * P.β ^ t :=
    (summable_geometric_of_lt_one P.hβ_nonneg P.hβ_lt_one).mul_left M_c
  have hts : Summable fun t : ℕ ↦
      P.β ^ t * ∫ ω, P.c (ω (t + N)).1 (ω (t + N)).2.2 ∂(pomdpTrajLaw P μ γ) :=
    hsum.of_norm_bounded hle
  rw [pomdpTailValue_def, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hts.norm).trans
    ((Summable.tsum_le_tsum hle hts.norm hsum).trans_eq ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one P.hβ_nonneg P.hβ_lt_one, div_eq_mul_inv]

/-- Expected optimal belief-MDP value $\mathbb{E}[J_\beta^*(Z_0)] =
\mathbb{E}[J_\beta^*(\mu_{-N}, H_0)]$ equals the infimum of `pomdpTailValue` over all
admissible POMDP policies matching `γInit` on the initial $N$-step window. -/
theorem integral_belOptValue_eq_iInf_pomdpTailValue {X Y U : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace U] [Countable U] [Nonempty U] [MeasurableSingletonClass U]
    (P : POMDP X Y U) {M_c : ℝ} (hc_bdd : ∀ x u, |P.c x u| ≤ M_c)
    (N : ℕ) (μ₀ : ProbabilityMeasure X) (γInit : InitPolicy Y U N) :
    ∫ z, belOptValue P N z ∂(initBelLaw P N μ₀ γInit) =
        ∫ h, belOptValue P N (μ₀, h) ∂(initObsLaw P N μ₀ γInit) ∧
      ∫ z, belOptValue P N z ∂(initBelLaw P N μ₀ γInit) =
        ⨅ γ : {γ : AdmissiblePolicy Y U // ∀ k (hk : k < N), γ.step k = γInit.step k hk},
          pomdpTailValue P N (μ₀ : Measure X) γ.1 := by
  refine ⟨?_, ?_⟩
  · rw [initBelLaw_def, integral_map measurable_prodMk_left.aemeasurable
      (measurable_belOptValue P hc_bdd N).aestronglyMeasurable]
  · let γ_d : AdmissiblePolicy Y U := admissibleOfInitAndFinMem N γInit
      (Kernel.deterministic (fun _ ↦ Classical.arbitrary U) measurable_const)
    have : Nonempty {γ : AdmissiblePolicy Y U //
        ∀ k (hk : k < N), γ.step k = γInit.step k hk} :=
      ⟨⟨γ_d, admissibleOfInitAndFinMem_step_lt N γInit _⟩⟩
    have hbdd : BddBelow (Set.range fun γ :
        {γ : AdmissiblePolicy Y U // ∀ k (hk : k < N), γ.step k = γInit.step k hk} ↦
          pomdpTailValue P N (μ₀ : Measure X) γ.1) :=
      ⟨-(M_c / (1 - P.β)), Set.forall_mem_range.mpr fun γ ↦
        (abs_le.mp (abs_pomdpTailValue_le P hc_bdd N (μ₀ : Measure X) γ.1)).1⟩
    refine le_antisymm
      (le_ciInf fun γ ↦ integral_belOptValue_le_pomdpTailValue P hc_bdd N μ₀ γInit γ.1 γ.2)
      (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨γ_stat, _, hδ⟩ := exists_stationary_delta_opt_belPolicy P hc_bdd N hε
    let γ : AdmissiblePolicy Y U := admissibleOfInitAndStat P N μ₀ γInit γ_stat
    have hle_tail : (⨅ γ' : {γ' : AdmissiblePolicy Y U //
          ∀ k (hk : k < N), γ'.step k = γInit.step k hk},
          pomdpTailValue P N (μ₀ : Measure X) γ'.1) ≤
        pomdpTailValue P N (μ₀ : Measure X) γ :=
      ciInf_le hbdd ⟨γ, admissibleOfInitAndStat_step_lt P N μ₀ γInit γ_stat⟩
    have htail_eq := pomdpTailValue_eq_integral_belPolicyValue P hc_bdd N μ₀ γInit γ_stat
    have hi_pol := integrable_belPolicyValue P hc_bdd N (initBelLaw P N μ₀ γInit) γ_stat
    have hi_opt := integrable_belOptValue P hc_bdd N (initBelLaw P N μ₀ γInit)
    have hbd_int : pomdpTailValue P N (μ₀ : Measure X) γ ≤
        (∫ z, belOptValue P N z ∂(initBelLaw P N μ₀ γInit)) + ε := by
      rw [htail_eq]
      have hadd := integral_add hi_opt (integrable_const ε)
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hadd
      exact (integral_mono hi_pol (hi_opt.add (integrable_const ε)) hδ).trans_eq hadd
    exact hle_tail.trans hbd_int

/-- Zero-memory specialization ($N = 0$) of Section 4.2 optimality preservation:
$\mathbb{E}[J_\beta^*(Z_0)] = J_\beta^*(\mu_0)$. -/
theorem integral_belOptValue_zero_eq_pomdpOptValue {X Y U : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace U] [Countable U] [Nonempty U] [MeasurableSingletonClass U]
    (P : POMDP X Y U) {M_c : ℝ} (hc_bdd : ∀ x u, |P.c x u| ≤ M_c)
    (μ₀ : ProbabilityMeasure X) (γInit : InitPolicy Y U 0) :
    ∫ z, belOptValue P 0 z ∂(initBelLaw P 0 μ₀ γInit) =
      pomdpOptValue P (μ₀ : Measure X) := by
  have : Nonempty (AdmissiblePolicy Y U) :=
    ⟨⟨fun _ ↦ Kernel.deterministic (fun _ ↦ Classical.arbitrary U) measurable_const,
      fun _ ↦ inferInstance⟩⟩
  have : Nonempty {γ : AdmissiblePolicy Y U // ∀ k (hk : k < 0), γ.step k = γInit.step k hk} :=
    ⟨⟨admissibleOfInitAndFinMem 0 γInit
        (Kernel.deterministic (fun _ ↦ Classical.arbitrary U) measurable_const),
      admissibleOfInitAndFinMem_step_lt 0 γInit _⟩⟩
  rw [(integral_belOptValue_eq_iInf_pomdpTailValue P hc_bdd 0 μ₀ γInit).2, pomdpOptValue_def]
  have htail0 : ∀ γ : AdmissiblePolicy Y U,
      pomdpTailValue P 0 (μ₀ : Measure X) γ = pomdpPolicyValue P (μ₀ : Measure X) γ := fun γ ↦ by
    simp only [pomdpTailValue_def, pomdpPolicyValue_def, add_zero]
  have hbdd1 : BddBelow (Set.range fun γ : AdmissiblePolicy Y U ↦
      pomdpPolicyValue P (μ₀ : Measure X) γ) :=
    ⟨-(M_c / (1 - P.β)), Set.forall_mem_range.mpr fun γ ↦ by
      rw [← htail0 γ]
      exact (abs_le.mp (abs_pomdpTailValue_le P hc_bdd 0 (μ₀ : Measure X) γ)).1⟩
  have hbdd2 : BddBelow (Set.range fun γ :
      {γ : AdmissiblePolicy Y U // ∀ k (hk : k < 0), γ.step k = γInit.step k hk} ↦
        pomdpTailValue P 0 (μ₀ : Measure X) γ.1) :=
    ⟨-(M_c / (1 - P.β)), Set.forall_mem_range.mpr fun γ ↦
      (abs_le.mp (abs_pomdpTailValue_le P hc_bdd 0 (μ₀ : Measure X) γ.1)).1⟩
  refine le_antisymm
    (le_ciInf fun γ ↦ (ciInf_le hbdd2 ⟨γ, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩).trans_eq
      (htail0 γ))
    (le_ciInf fun γ ↦ (ciInf_le hbdd1 γ.1).trans_eq (htail0 γ.1).symm)

theorem abs_pomdpOptValue_le {X Y U : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace U]
    [Countable U] [Nonempty U] [MeasurableSingletonClass U]
    (P : POMDP X Y U) {M_c : ℝ} (hc_bdd : ∀ x u, |P.c x u| ≤ M_c)
    (μ₀ : ProbabilityMeasure X) :
    |pomdpOptValue P (μ₀ : Measure X)| ≤ M_c / (1 - P.β) := by
  let γInit₀ : InitPolicy Y U 0 :=
    ⟨fun k hk ↦ absurd hk (Nat.not_lt_zero k), fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
  rw [← integral_belOptValue_zero_eq_pomdpOptValue P hc_bdd μ₀ γInit₀]
  exact abs_integral_le_of_ae_le (ae_of_all _ fun z ↦ abs_belOptValue_le P hc_bdd 0 z)

/-- Measurability of the optimal infinite-horizon POMDP value $\mu \mapsto J_\beta^*(\mu)$
on `ProbabilityMeasure X`. -/
theorem measurable_pomdpOptValue {X Y U : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace U]
    [Countable U] [Nonempty U] [MeasurableSingletonClass U]
    (P : POMDP X Y U) {M_c : ℝ} (hc_bdd : ∀ x u, |P.c x u| ≤ M_c) :
    Measurable fun μ : ProbabilityMeasure X ↦ pomdpOptValue P (μ : Measure X) := by
  let γInit₀ : InitPolicy Y U 0 :=
    ⟨fun k hk ↦ absurd hk (Nat.not_lt_zero k), fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
  let κ_obs : Kernel (ProbabilityMeasure X) Y := P.O ∘ₖ TauCeti.Probability.samplingKernel X
  let F : ProbabilityMeasure X × Y → ℝ :=
    fun p ↦ belOptValue P 0 (p.1, (fun _ : Fin 1 ↦ p.2, Fin.elim0))
  have hm_F : Measurable F :=
    (measurable_belOptValue P hc_bdd 0).comp
      (measurable_fst.prodMk ((measurable_pi_iff.mpr fun _ ↦ measurable_snd).prodMk
        measurable_const))
  have heq : (fun μ : ProbabilityMeasure X ↦ pomdpOptValue P (μ : Measure X)) =
      fun μ ↦ ∫ y, F (μ, y) ∂(κ_obs μ) := by
    funext μ
    rw [← integral_belOptValue_zero_eq_pomdpOptValue P hc_bdd μ γInit₀,
      (integral_belOptValue_eq_iInf_pomdpTailValue P hc_bdd 0 μ γInit₀).1, initObsLaw_zero]
    have hm_h0 : Measurable (fun p : X × Y ↦
        ((fun _ : Fin 1 ↦ p.2, Fin.elim0) : FinMemHistory Y U 0)) :=
      (measurable_pi_iff.mpr fun _ ↦ measurable_snd).prodMk measurable_const
    have hm_b0 : Measurable fun h : FinMemHistory Y U 0 ↦ belOptValue P 0 (μ, h) :=
      (measurable_belOptValue P hc_bdd 0).comp measurable_prodMk_left
    rw [integral_map hm_h0.aemeasurable hm_b0.aestronglyMeasurable]
    have hint_F : Integrable (fun p : X × Y ↦ F (μ, p.2)) ((μ : Measure X) ⊗ₘ P.O) :=
      Integrable.of_bound
        ((hm_F.comp (measurable_const.prodMk measurable_snd)).aestronglyMeasurable)
        (M_c / (1 - P.β)) (ae_of_all _ fun _ ↦ abs_belOptValue_le P hc_bdd 0 _)
    have hint_Fy : Integrable (fun y : Y ↦ F (μ, y)) (P.O ∘ₘ (μ : Measure X)) :=
      Integrable.of_bound ((hm_F.comp measurable_prodMk_left).aestronglyMeasurable)
        (M_c / (1 - P.β)) (ae_of_all _ fun _ ↦ abs_belOptValue_le P hc_bdd 0 _)
    rw [show (fun p : X × Y ↦ belOptValue P 0 (μ, (fun _ : Fin 1 ↦ p.2, Fin.elim0))) =
        fun p : X × Y ↦ F (μ, p.2) from rfl,
      Measure.integral_compProd hint_F]
    dsimp only [κ_obs]
    rw [Kernel.comp_apply, TauCeti.Probability.samplingKernel_apply,
      Measure.integral_bind P.O.aemeasurable hint_Fy]
  rw [heq]
  exact hm_F.stronglyMeasurable.integral_kernel_prod_right.measurable

private def finConsEquiv (α : Type*) (k : ℕ) : α × (Fin k → α) ≃ (Fin (k + 1) → α) where
  toFun p := Fin.cons (α := fun _ ↦ α) p.1 p.2
  invFun u := (u 0, Fin.tail u)
  left_inv p := Prod.ext rfl (funext fun i ↦ by simp [Fin.tail_cons])
  right_inv u := Fin.cons_self_tail u

private noncomputable def tailAdmissible {Y U : Type*} [MeasurableSpace Y] [MeasurableSpace U]
    (γ : AdmissiblePolicy Y U) (y₀ : Y) (u₀ : U) : AdmissiblePolicy Y U where
  step t := (γ.step (t + 1)).comap
    (fun p : FinMemHistory Y U t ↦ (Fin.cons y₀ p.1, Fin.cons u₀ p.2))
    ((measurable_fin_cons measurable_const measurable_fst).prodMk
      (measurable_fin_cons measurable_const measurable_snd))
  isMarkov _ := Kernel.IsMarkovKernel.comap _ _

private noncomputable def tailInit {Y U : Type*} [MeasurableSpace Y] [MeasurableSpace U]
    {N : ℕ} (γInit : InitPolicy Y U (N + 1)) (y₀ : Y) (u₀ : U) : InitPolicy Y U N where
  step k hk := (γInit.step (k + 1) (Nat.succ_lt_succ hk)).comap
    (fun p : FinMemHistory Y U k ↦ (Fin.cons y₀ p.1, Fin.cons u₀ p.2))
    ((measurable_fin_cons measurable_const measurable_fst).prodMk
      (measurable_fin_cons measurable_const measurable_snd))
  isMarkov k hk := by
    have := γInit.isMarkov (k + 1) (Nat.succ_lt_succ hk)
    exact Kernel.IsMarkovKernel.comap _ _

private noncomputable def step0Law0 {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] (P : POMDP X Y U) (μ₀ : ProbabilityMeasure X)
    (γ : AdmissiblePolicy Y U) : Measure (Y × U) :=
  (P.O ∘ₘ (μ₀ : Measure X)) ⊗ₘ
    ((γ.step 0).comap (fun y₀ : Y ↦ ((fun _ : Fin 1 ↦ y₀, Fin.elim0) : FinMemHistory Y U 0))
      (by fun_prop))

private instance instIsProbabilityMeasure_step0Law0 {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] (P : POMDP X Y U) (μ₀ : ProbabilityMeasure X)
    (γ : AdmissiblePolicy Y U) : IsProbabilityMeasure (step0Law0 P μ₀ γ) := by
  rw [step0Law0]; infer_instance

private noncomputable def step0Law {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] (P : POMDP X Y U) (μ₀ : ProbabilityMeasure X) {N : ℕ}
    (γInit : InitPolicy Y U (N + 1)) : Measure (Y × U) :=
  (P.O ∘ₘ (μ₀ : Measure X)) ⊗ₘ
    ((γInit.step 0 (Nat.zero_lt_succ N)).comap
      (fun y₀ : Y ↦ ((fun _ : Fin 1 ↦ y₀, Fin.elim0) : FinMemHistory Y U 0)) (by fun_prop))

private instance instIsProbabilityMeasure_step0Law {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] (P : POMDP X Y U) (μ₀ : ProbabilityMeasure X)
    {N : ℕ} (γInit : InitPolicy Y U (N + 1)) : IsProbabilityMeasure (step0Law P μ₀ γInit) := by
  rw [step0Law]; infer_instance

private lemma step0Law0_eq_step0Law {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] (P : POMDP X Y U) (μ₀ : ProbabilityMeasure X) {N : ℕ}
    (γInit : InitPolicy Y U (N + 1)) (γ : AdmissiblePolicy Y U)
    (h0 : γ.step 0 = γInit.step 0 (Nat.zero_lt_succ N)) :
    step0Law0 P μ₀ γ = step0Law P μ₀ γInit := by
  rw [step0Law0, step0Law, h0]

private lemma wPolicy_cons {Y U : Type*} [MeasurableSpace Y] [MeasurableSpace U]
    (γ : AdmissiblePolicy Y U) (k : ℕ) (y₀ : Y) (y : Fin (k + 1) → Y)
    (u₀ : U) (u : Fin (k + 1) → U) :
    wPolicy γ (k + 1) (Fin.cons (α := fun _ ↦ Y) y₀ y) (Fin.cons (α := fun _ ↦ U) u₀ u) =
      γ.step 0 (fun _ : Fin 1 ↦ y₀, Fin.elim0) {u₀} *
        wPolicy (tailAdmissible γ y₀ u₀) k y u := by
  induction k with
  | zero =>
    rw [wPolicy_succ, wPolicy_zero, wPolicy_zero]
    have hy0 : Fin.init (Fin.cons (α := fun _ ↦ Y) y₀ y) = fun _ : Fin 1 ↦ y₀ := by
      ext i; fin_cases i; simp [Fin.init]
    have hu0 : Fin.init (Fin.cons (α := fun _ ↦ U) u₀ u) = Fin.cons u₀ Fin.elim0 := by
      ext i; fin_cases i; simp [Fin.init]
    have hlast : (Fin.cons (α := fun _ ↦ U) u₀ u) (Fin.last 1) = u 0 := rfl
    have hu0' : (Fin.init (Fin.cons (α := fun _ ↦ U) u₀ u)) 0 = u₀ := rfl
    rw [hy0, hu0', hu0, hlast]
    rfl
  | succ k ih =>
    rw [wPolicy_succ, fin_init_cons, fin_init_cons, ih (Fin.init y) (Fin.init u), mul_assoc,
      wPolicy_succ]
    congr 2

private lemma measurable_wPolicy_tail {Y U : Type*} [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSingletonClass U] (γ : AdmissiblePolicy Y U) (k : ℕ) (u : Fin (k + 1) → U) :
    Measurable fun p : (Y × U) × (Fin (k + 1) → Y) ↦
      wPolicy (tailAdmissible γ p.1.1 p.1.2) k p.2 u := by
  induction k with
  | zero =>
    simp_rw [wPolicy_zero]
    dsimp only [tailAdmissible]
    simp_rw [Kernel.comap_apply]
    have hm1 : Measurable fun p : (Y × U) × (Fin 1 → Y) ↦
        Fin.cons (α := fun _ ↦ Y) p.1.1 p.2 :=
      measurable_fin_cons (measurable_fst.comp measurable_fst) measurable_snd
    have hm2 : Measurable fun p : (Y × U) × (Fin 1 → Y) ↦
        Fin.cons (α := fun _ ↦ U) p.1.2 (Fin.elim0 : Fin 0 → U) :=
      measurable_fin_cons (measurable_snd.comp measurable_fst) measurable_const
    exact ((γ.step 1).measurable_coe (measurableSet_singleton (u 0))).comp (hm1.prodMk hm2)
  | succ k ih =>
    simp_rw [wPolicy_succ]
    dsimp only [tailAdmissible]
    simp_rw [Kernel.comap_apply]
    have hm_init : Measurable (Fin.init (α := fun _ ↦ Y) (n := k + 1)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc
    have hm1 := (ih (Fin.init u)).comp (measurable_fst.prodMk (hm_init.comp measurable_snd))
    have hm_a : Measurable fun p : (Y × U) × (Fin (k + 2) → Y) ↦
        Fin.cons (α := fun _ ↦ Y) p.1.1 p.2 :=
      measurable_fin_cons (measurable_fst.comp measurable_fst) measurable_snd
    have hm_b : Measurable fun p : (Y × U) × (Fin (k + 2) → Y) ↦
        Fin.cons (α := fun _ ↦ U) p.1.2 (Fin.init u) :=
      measurable_fin_cons (measurable_snd.comp measurable_fst) measurable_const
    have hm2 : Measurable fun p : (Y × U) × (Fin (k + 2) → Y) ↦
        γ.step (k + 2) (Fin.cons p.1.1 p.2, Fin.cons p.1.2 (Fin.init u))
          {u (Fin.last (k + 1))} :=
      ((γ.step (k + 2)).measurable_coe
        (measurableSet_singleton (u (Fin.last (k + 1))))).comp (hm_a.prodMk hm_b)
    exact hm1.mul hm2

private lemma lintegral_pomdpTrajLaw_shift_step {X Y U : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace U] [Countable U] [MeasurableSingletonClass U]
    (P : POMDP X Y U) (μ₀ : ProbabilityMeasure X) (γ : AdmissiblePolicy Y U) (m : ℕ)
    {F : (Y × U) → (Fin (m + 1) → X) × (Fin (m + 1) → Y) × (Fin (m + 1) → U) → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    Measurable (fun yu : Y × U ↦ ∫⁻ ω', F yu
        (fun i : Fin (m + 1) ↦ (ω' i.1).1, fun i : Fin (m + 1) ↦ (ω' i.1).2.1,
         fun i : Fin (m + 1) ↦ (ω' i.1).2.2)
        ∂(pomdpTrajLaw P (predictorUpdateMap P μ₀ yu.1 yu.2 : Measure X)
          (tailAdmissible γ yu.1 yu.2))) ∧
      (∫⁻ ω, F ((ω 0).2.1, (ω 0).2.2)
          (fun i : Fin (m + 1) ↦ (ω (i.1 + 1)).1,
           fun i : Fin (m + 1) ↦ (ω (i.1 + 1)).2.1,
           fun i : Fin (m + 1) ↦ (ω (i.1 + 1)).2.2)
          ∂(pomdpTrajLaw P (μ₀ : Measure X) γ) =
        ∫⁻ yu : Y × U, ∫⁻ ω', F yu
            (fun i : Fin (m + 1) ↦ (ω' i.1).1, fun i : Fin (m + 1) ↦ (ω' i.1).2.1,
             fun i : Fin (m + 1) ↦ (ω' i.1).2.2)
            ∂(pomdpTrajLaw P (predictorUpdateMap P μ₀ yu.1 yu.2 : Measure X)
              (tailAdmissible γ yu.1 yu.2))
          ∂(step0Law0 P μ₀ γ)) := by
  have hRHS_eq : ∀ yu : Y × U,
      (∫⁻ ω', F yu
          (fun i : Fin (m + 1) ↦ (ω' i.1).1, fun i : Fin (m + 1) ↦ (ω' i.1).2.1,
           fun i : Fin (m + 1) ↦ (ω' i.1).2.2)
          ∂(pomdpTrajLaw P (predictorUpdateMap P μ₀ yu.1 yu.2 : Measure X)
            (tailAdmissible γ yu.1 yu.2))) =
        ∑' u_tail : Fin (m + 1) → U,
          ∫⁻ q, wPolicy (tailAdmissible γ yu.1 yu.2) m q.2 u_tail * F yu (q.1, q.2, u_tail)
            ∂(openLoopStateObsKernel P m
              (predictorUpdateMap P μ₀ yu.1 yu.2, Fin.init u_tail)) := fun yu ↦
    lintegral_pomdpTrajLaw_prefix P (predictorUpdateMap P μ₀ yu.1 yu.2)
      (tailAdmissible γ yu.1 yu.2) m (hF.comp measurable_prodMk_left)
  have hm_term : ∀ u_tail : Fin (m + 1) → U, Measurable fun yu : Y × U ↦
      ∫⁻ q, wPolicy (tailAdmissible γ yu.1 yu.2) m q.2 u_tail * F yu (q.1, q.2, u_tail)
        ∂(openLoopStateObsKernel P m
          (predictorUpdateMap P μ₀ yu.1 yu.2, Fin.init u_tail)) := fun u_tail ↦ by
    let κ_m : Kernel (Y × U) ((Fin (m + 1) → X) × (Fin (m + 1) → Y)) :=
      (openLoopStateObsKernel P m).comap
        (fun yu : Y × U ↦ (predictorUpdateMap P μ₀ yu.1 yu.2, Fin.init u_tail))
        (((measurable_predictorUpdateMap P).comp (measurable_const.prodMk measurable_id)).prodMk
          measurable_const)
    have hm_int : Measurable fun p :
        (Y × U) × ((Fin (m + 1) → X) × (Fin (m + 1) → Y)) ↦
        wPolicy (tailAdmissible γ p.1.1 p.1.2) m p.2.2 u_tail *
          F p.1 (p.2.1, p.2.2, u_tail) :=
      ((measurable_wPolicy_tail γ m u_tail).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).mul
        (hF.comp (measurable_fst.prodMk
          ((measurable_fst.comp measurable_snd).prodMk
            ((measurable_snd.comp measurable_snd).prodMk measurable_const))))
    exact hm_int.lintegral_kernel_prod_right' (κ := κ_m)
  have hm_rhs : Measurable (fun yu : Y × U ↦ ∫⁻ ω', F yu
      (fun i : Fin (m + 1) ↦ (ω' i.1).1, fun i : Fin (m + 1) ↦ (ω' i.1).2.1,
       fun i : Fin (m + 1) ↦ (ω' i.1).2.2)
      ∂(pomdpTrajLaw P (predictorUpdateMap P μ₀ yu.1 yu.2 : Measure X)
        (tailAdmissible γ yu.1 yu.2))) := by
    simp_rw [hRHS_eq]
    exact Measurable.tsum hm_term
  refine ⟨hm_rhs, ?_⟩
  let f_full : (Fin (m + 2) → X) × (Fin (m + 2) → Y) × (Fin (m + 2) → U) → ℝ≥0∞ :=
    fun p ↦ F (p.2.1 0, p.2.2 0) (Fin.tail p.1, Fin.tail p.2.1, Fin.tail p.2.2)
  have hm_f_full : Measurable f_full :=
    hF.comp ((((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd))).prodMk
      ((measurable_fin_tail measurable_fst).prodMk
        ((measurable_fin_tail (measurable_fst.comp measurable_snd)).prodMk
          (measurable_fin_tail (measurable_snd.comp measurable_snd)))))
  have hLHS_fn : (fun ω : ℕ → X × Y × U ↦ F ((ω 0).2.1, (ω 0).2.2)
        (fun i : Fin (m + 1) ↦ (ω (i.1 + 1)).1,
         fun i : Fin (m + 1) ↦ (ω (i.1 + 1)).2.1,
         fun i : Fin (m + 1) ↦ (ω (i.1 + 1)).2.2)) =
      fun ω ↦ f_full (fun i ↦ (ω i.1).1, fun i ↦ (ω i.1).2.1, fun i ↦ (ω i.1).2.2) := rfl
  rw [hLHS_fn, lintegral_pomdpTrajLaw_prefix P μ₀ γ (m + 1) hm_f_full,
    ← (finConsEquiv U (m + 1)).tsum_eq]
  change (∑' p : U × (Fin (m + 1) → U), ∫⁻ q,
      wPolicy γ (m + 1) q.2 (Fin.cons (α := fun _ ↦ U) p.1 p.2) *
        f_full (q.1, q.2, Fin.cons (α := fun _ ↦ U) p.1 p.2)
      ∂(openLoopStateObsKernel P (m + 1)
        (μ₀, Fin.init (Fin.cons (α := fun _ ↦ U) p.1 p.2)))) = _
  rw [tsum_prod']
  have hsplit : ∀ (u₀ : U) (u_tail : Fin (m + 1) → U),
      (∫⁻ q, wPolicy γ (m + 1) q.2 (Fin.cons (α := fun _ ↦ U) u₀ u_tail) *
          f_full (q.1, q.2, Fin.cons (α := fun _ ↦ U) u₀ u_tail)
          ∂(openLoopStateObsKernel P (m + 1)
            (μ₀, Fin.init (Fin.cons (α := fun _ ↦ U) u₀ u_tail)))) =
        ∫⁻ y₀ : Y, γ.step 0 (fun _ : Fin 1 ↦ y₀, Fin.elim0) {u₀} *
          ∫⁻ q', wPolicy (tailAdmissible γ y₀ u₀) m q'.2 u_tail *
            F (y₀, u₀) (q'.1, q'.2, u_tail)
          ∂(openLoopStateObsKernel P m (predictorUpdateMap P μ₀ y₀ u₀, Fin.init u_tail))
          ∂(P.O ∘ₘ (μ₀ : Measure X)) := fun u₀ u_tail ↦ by
    have hinit_u : Fin.init (Fin.cons (α := fun _ ↦ U) u₀ u_tail) =
        Fin.cons (α := fun _ ↦ U) u₀ (Fin.init u_tail) := fin_init_cons u₀ u_tail
    let mapFn : (Fin (m + 2) → X) × (Fin (m + 2) → Y) →
        Y × ((Fin (m + 1) → X) × (Fin (m + 1) → Y)) :=
      fun q ↦ (q.2 0, (Fin.tail q.1, Fin.tail q.2))
    have hm_map : Measurable mapFn :=
      ((measurable_pi_apply 0).comp measurable_snd).prodMk
        ((measurable_fin_tail measurable_fst).prodMk (measurable_fin_tail measurable_snd))
    let G : Y × ((Fin (m + 1) → X) × (Fin (m + 1) → Y)) → ℝ≥0∞ := fun p ↦
      γ.step 0 (fun _ : Fin 1 ↦ p.1, Fin.elim0) {u₀} *
        (wPolicy (tailAdmissible γ p.1 u₀) m p.2.2 u_tail * F (p.1, u₀) (p.2.1, p.2.2, u_tail))
    have hm_G : Measurable G :=
      (((γ.step 0).measurable_coe (measurableSet_singleton u₀)).comp (by fun_prop)).mul
        (((measurable_wPolicy_tail γ m u_tail).comp
          ((measurable_fst.prodMk measurable_const).prodMk
            (measurable_snd.comp measurable_snd))).mul
          (hF.comp ((measurable_fst.prodMk measurable_const).prodMk
            ((measurable_fst.comp measurable_snd).prodMk
              ((measurable_snd.comp measurable_snd).prodMk measurable_const)))))
    have hcongr : (fun q : (Fin (m + 2) → X) × (Fin (m + 2) → Y) ↦
          wPolicy γ (m + 1) q.2 (Fin.cons (α := fun _ ↦ U) u₀ u_tail) *
            f_full (q.1, q.2, Fin.cons (α := fun _ ↦ U) u₀ u_tail)) =
        fun q ↦ G (mapFn q) := by
      funext q
      dsimp only [G, mapFn, f_full]
      nth_rw 1 [← Fin.cons_self_tail q.2]
      rw [wPolicy_cons, mul_assoc]
      rfl
    rw [hinit_u, hcongr, ← lintegral_map hm_G hm_map, openLoopStateObsKernel_cons,
      Measure.lintegral_compProd hm_G]
    refine lintegral_congr_ae (.of_forall fun y₀ ↦ ?_)
    dsimp only [G]
    rw [Kernel.comap_apply]
    have hm_mul : Measurable fun q' : (Fin (m + 1) → X) × (Fin (m + 1) → Y) ↦
        wPolicy (tailAdmissible γ y₀ u₀) m q'.2 u_tail * F (y₀, u₀) (q'.1, q'.2, u_tail) :=
      ((measurable_wPolicy_tail γ m u_tail).comp
        ((measurable_const (a := (y₀, u₀))).prodMk measurable_snd)).mul
        (hF.comp ((measurable_const (a := (y₀, u₀))).prodMk
          (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const (a := u_tail))))))
    exact lintegral_const_mul _ hm_mul
  simp_rw [hsplit]
  have hm_u0 : ∀ (u₀ : U) (u_tail : Fin (m + 1) → U), Measurable fun y₀ : Y ↦
      γ.step 0 (fun _ : Fin 1 ↦ y₀, Fin.elim0) {u₀} *
        ∫⁻ q', wPolicy (tailAdmissible γ y₀ u₀) m q'.2 u_tail * F (y₀, u₀) (q'.1, q'.2, u_tail)
          ∂(openLoopStateObsKernel P m (predictorUpdateMap P μ₀ y₀ u₀, Fin.init u_tail)) :=
    fun u₀ u_tail ↦
      (((γ.step 0).measurable_coe (measurableSet_singleton u₀)).comp (by fun_prop)).mul
        ((hm_term u_tail).comp (measurable_id.prodMk measurable_const))
  simp_rw [← lintegral_tsum fun u_tail ↦ (hm_u0 _ u_tail).aemeasurable]
  rw [← lintegral_tsum fun u₀ : U ↦ (Measurable.tsum fun u_tail ↦
    hm_u0 u₀ u_tail).aemeasurable]
  rw [step0Law0, Measure.lintegral_compProd hm_rhs]
  refine lintegral_congr_ae (.of_forall fun y₀ ↦ ?_)
  dsimp only
  rw [lintegral_countable']
  refine tsum_congr fun u₀ ↦ ?_
  rw [Kernel.comap_apply, mul_comm, hRHS_eq (y₀, u₀), ENNReal.tsum_mul_left]

private lemma pomdpTailValue_succ {X Y U : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace U] [Countable U]
    [MeasurableSingletonClass U] (P : POMDP X Y U) {M_c : ℝ}
    (hc_bdd : ∀ x u, |P.c x u| ≤ M_c) (N : ℕ) (μ₀ : ProbabilityMeasure X)
    (γ : AdmissiblePolicy Y U) :
    Measurable (fun yu : Y × U ↦
        pomdpTailValue P N (predictorUpdateMap P μ₀ yu.1 yu.2 : Measure X)
          (tailAdmissible γ yu.1 yu.2)) ∧
      pomdpTailValue P (N + 1) (μ₀ : Measure X) γ =
        ∫ yu : Y × U, pomdpTailValue P N (predictorUpdateMap P μ₀ yu.1 yu.2 : Measure X)
          (tailAdmissible γ yu.1 yu.2) ∂(step0Law0 P μ₀ γ) := by
  have hshift_nn : ∀ x u, 0 ≤ P.c x u + M_c := fun x u ↦ by
    linarith [(abs_le.mp (hc_bdd x u)).1]
  have hstep : ∀ t : ℕ,
      Measurable (fun yu : Y × U ↦ ∫ ω', P.c (ω' (t + N)).1 (ω' (t + N)).2.2
          ∂(pomdpTrajLaw P (predictorUpdateMap P μ₀ yu.1 yu.2 : Measure X)
            (tailAdmissible γ yu.1 yu.2))) ∧
        (∫ ω, P.c (ω (t + (N + 1))).1 (ω (t + (N + 1))).2.2
            ∂(pomdpTrajLaw P (μ₀ : Measure X) γ) =
          ∫ yu : Y × U, ∫ ω', P.c (ω' (t + N)).1 (ω' (t + N)).2.2
              ∂(pomdpTrajLaw P (predictorUpdateMap P μ₀ yu.1 yu.2 : Measure X)
                (tailAdmissible γ yu.1 yu.2))
            ∂(step0Law0 P μ₀ γ)) := fun t ↦ by
    let F : (Y × U) →
        (Fin (t + N + 1) → X) × (Fin (t + N + 1) → Y) × (Fin (t + N + 1) → U) → ℝ≥0∞ :=
      fun _ p ↦ ENNReal.ofReal (P.c (p.1 (Fin.last (t + N))) (p.2.2 (Fin.last (t + N))) + M_c)
    have hm_x : Measurable fun q : (Y × U) ×
        ((Fin (t + N + 1) → X) × (Fin (t + N + 1) → Y) × (Fin (t + N + 1) → U)) ↦
        q.2.1 (Fin.last (t + N)) :=
      (measurable_pi_apply (Fin.last (t + N))).comp (measurable_fst.comp measurable_snd)
    have hm_u : Measurable fun q : (Y × U) ×
        ((Fin (t + N + 1) → X) × (Fin (t + N + 1) → Y) × (Fin (t + N + 1) → U)) ↦
        q.2.2.2 (Fin.last (t + N)) :=
      (measurable_pi_apply (Fin.last (t + N))).comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have hm_cF : Measurable fun q : (Y × U) ×
        ((Fin (t + N + 1) → X) × (Fin (t + N + 1) → Y) × (Fin (t + N + 1) → U)) ↦
        P.c (q.2.1 (Fin.last (t + N))) (q.2.2.2 (Fin.last (t + N))) :=
      P.measurable_c.comp (hm_x.prodMk hm_u)
    have hm_F : Measurable (Function.uncurry F) :=
      ENNReal.measurable_ofReal.comp (hm_cF.add measurable_const)
    obtain ⟨hm_en, heq_en⟩ := lintegral_pomdpTrajLaw_shift_step P μ₀ γ (t + N) hm_F
    have hidx : ∀ ω : ℕ → X × Y × U,
        F ((ω 0).2.1, (ω 0).2.2) (fun i ↦ (ω (i.1 + 1)).1, fun i ↦ (ω (i.1 + 1)).2.1,
          fun i ↦ (ω (i.1 + 1)).2.2) =
        ENNReal.ofReal (P.c (ω (t + (N + 1))).1 (ω (t + (N + 1))).2.2 + M_c) := fun ω ↦ by
      dsimp only [F, Fin.val_last]
      rw [show t + N + 1 = t + (N + 1) from by omega]
    have hidx' : ∀ ω' : ℕ → X × Y × U, ∀ yu : Y × U,
        F yu (fun i ↦ (ω' i.1).1, fun i ↦ (ω' i.1).2.1, fun i ↦ (ω' i.1).2.2) =
        ENNReal.ofReal (P.c (ω' (t + N)).1 (ω' (t + N)).2.2 + M_c) := fun _ _ ↦ rfl
    simp_rw [hidx, hidx'] at hm_en heq_en
    have hm_sub : ∀ (ν : Measure X) [IsProbabilityMeasure ν] (γ' : AdmissiblePolicy Y U),
        Integrable (fun ω : ℕ → X × Y × U ↦ P.c (ω (t + N)).1 (ω (t + N)).2.2 + M_c)
          (pomdpTrajLaw P ν γ') := fun ν _ γ' ↦
      Integrable.of_bound (((P.measurable_c.comp
        ((measurable_fst.comp (measurable_pi_apply (t + N))).prodMk
          (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply (t + N)))))).add
        measurable_const).aestronglyMeasurable) (2 * M_c) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hshift_nn _ _)]
          linarith [(abs_le.mp (hc_bdd (ω (t + N)).1 (ω (t + N)).2.2)).2])
    have hm_sub' : ∀ (ν : Measure X) [IsProbabilityMeasure ν] (γ' : AdmissiblePolicy Y U),
        Integrable (fun ω : ℕ → X × Y × U ↦ P.c (ω (t + N)).1 (ω (t + N)).2.2)
          (pomdpTrajLaw P ν γ') := fun ν _ γ' ↦
      Integrable.of_bound (P.measurable_c.comp
        ((measurable_fst.comp (measurable_pi_apply (t + N))).prodMk
          (measurable_snd.comp (measurable_snd.comp
            (measurable_pi_apply (t + N)))))).aestronglyMeasurable
        M_c (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hc_bdd _ _)
    have hreal_yu : ∀ yu : Y × U,
        ∫ ω', P.c (ω' (t + N)).1 (ω' (t + N)).2.2
            ∂(pomdpTrajLaw P (predictorUpdateMap P μ₀ yu.1 yu.2 : Measure X)
              (tailAdmissible γ yu.1 yu.2)) =
          (∫⁻ ω', ENNReal.ofReal (P.c (ω' (t + N)).1 (ω' (t + N)).2.2 + M_c)
              ∂(pomdpTrajLaw P (predictorUpdateMap P μ₀ yu.1 yu.2 : Measure X)
                (tailAdmissible γ yu.1 yu.2))).toReal - M_c := fun yu ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hm_sub _ _) (ae_of_all _ fun _ ↦ hshift_nn _ _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ hshift_nn _ _),
        integral_add (hm_sub' _ _) (integrable_const M_c), integral_const, probReal_univ,
        smul_eq_mul, one_mul, add_sub_cancel_right]
    have hm_r : Measurable fun yu : Y × U ↦
        ∫ ω', P.c (ω' (t + N)).1 (ω' (t + N)).2.2
          ∂(pomdpTrajLaw P (predictorUpdateMap P μ₀ yu.1 yu.2 : Measure X)
            (tailAdmissible γ yu.1 yu.2)) := by
      simp_rw [hreal_yu]
      exact (ENNReal.measurable_toReal.comp hm_en).sub measurable_const
    refine ⟨hm_r, ?_⟩
    have hm_en_int : Integrable (fun yu : Y × U ↦
        (∫⁻ ω', ENNReal.ofReal (P.c (ω' (t + N)).1 (ω' (t + N)).2.2 + M_c)
            ∂(pomdpTrajLaw P (predictorUpdateMap P μ₀ yu.1 yu.2 : Measure X)
              (tailAdmissible γ yu.1 yu.2))).toReal)
        (step0Law0 P μ₀ γ) := by
      have hbd : ∀ yu : Y × U, (∫⁻ ω', ENNReal.ofReal
          (P.c (ω' (t + N)).1 (ω' (t + N)).2.2 + M_c)
            ∂(pomdpTrajLaw P (predictorUpdateMap P μ₀ yu.1 yu.2 : Measure X)
              (tailAdmissible γ yu.1 yu.2))).toReal ≤ 2 * M_c := fun yu ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (hm_sub _ _) (ae_of_all _ fun _ ↦ hshift_nn _ _),
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ hshift_nn _ _),
          integral_add (hm_sub' _ _) (integrable_const M_c), integral_const, probReal_univ,
          smul_eq_mul, one_mul]
        have hle_c := (abs_le.mp (abs_integral_le_of_ae_le
          (μ := pomdpTrajLaw P (predictorUpdateMap P μ₀ yu.1 yu.2 : Measure X)
            (tailAdmissible γ yu.1 yu.2))
          (ae_of_all _ fun ω' ↦ hc_bdd (ω' (t + N)).1 (ω' (t + N)).2.2))).2
        linarith
      exact Integrable.of_bound (ENNReal.measurable_toReal.comp hm_en).aestronglyMeasurable
        (2 * M_c) (ae_of_all _ fun yu ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]; exact hbd yu)
    have hL_sub : Integrable (fun ω : ℕ → X × Y × U ↦ P.c (ω (t + (N + 1))).1
        (ω (t + (N + 1))).2.2 + M_c) (pomdpTrajLaw P (μ₀ : Measure X) γ) :=
      Integrable.of_bound (((P.measurable_c.comp
        ((measurable_fst.comp (measurable_pi_apply (t + (N + 1)))).prodMk
          (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply (t + (N + 1))))))).add
        measurable_const).aestronglyMeasurable) (2 * M_c) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hshift_nn _ _)]
          linarith [(abs_le.mp (hc_bdd (ω (t + (N + 1))).1 (ω (t + (N + 1))).2.2)).2])
    have hL_sub' : Integrable (fun ω : ℕ → X × Y × U ↦ P.c (ω (t + (N + 1))).1
        (ω (t + (N + 1))).2.2) (pomdpTrajLaw P (μ₀ : Measure X) γ) :=
      Integrable.of_bound (P.measurable_c.comp
        ((measurable_fst.comp (measurable_pi_apply (t + (N + 1)))).prodMk
          (measurable_snd.comp (measurable_snd.comp
            (measurable_pi_apply (t + (N + 1))))))).aestronglyMeasurable
        M_c (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hc_bdd _ _)
    have h_ne_top : ∀ᵐ yu ∂(step0Law0 P μ₀ γ),
        (∫⁻ ω', ENNReal.ofReal (P.c (ω' (t + N)).1 (ω' (t + N)).2.2 + M_c)
            ∂(pomdpTrajLaw P (predictorUpdateMap P μ₀ yu.1 yu.2 : Measure X)
              (tailAdmissible γ yu.1 yu.2))) < ⊤ :=
      ae_of_all _ fun yu ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (hm_sub _ _) (ae_of_all _ fun _ ↦ hshift_nn _ _)]
        exact ENNReal.ofReal_lt_top
    have hreal_all := congrArg ENNReal.toReal heq_en
    rw [← ofReal_integral_eq_lintegral_ofReal hL_sub (ae_of_all _ fun _ ↦ hshift_nn _ _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ hshift_nn _ _),
      integral_add hL_sub' (integrable_const M_c), integral_const, probReal_univ, smul_eq_mul,
      one_mul, ← integral_toReal hm_en.aemeasurable h_ne_top] at hreal_all
    simp_rw [hreal_yu]
    rw [integral_sub hm_en_int (integrable_const M_c), integral_const, probReal_univ, smul_eq_mul,
      one_mul, ← hreal_all, add_sub_cancel_right]
  have hm_val : Measurable fun yu : Y × U ↦
      pomdpTailValue P N (predictorUpdateMap P μ₀ yu.1 yu.2 : Measure X)
        (tailAdmissible γ yu.1 yu.2) := by
    simp only [pomdpTailValue_def]
    exact Measurable.tsum fun t ↦ (hstep t).1.const_mul (P.β ^ t)
  refine ⟨hm_val, ?_⟩
  have hint_t : ∀ t : ℕ, Integrable (fun yu : Y × U ↦
      P.β ^ t * ∫ ω', P.c (ω' (t + N)).1 (ω' (t + N)).2.2
        ∂(pomdpTrajLaw P (predictorUpdateMap P μ₀ yu.1 yu.2 : Measure X)
          (tailAdmissible γ yu.1 yu.2))) (step0Law0 P μ₀ γ) := fun t ↦
    Integrable.of_bound ((hstep t).1.const_mul (P.β ^ t)).aestronglyMeasurable
      (M_c * P.β ^ t) (ae_of_all _ fun yu ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg P.hβ_nonneg t), mul_comm]
        exact mul_le_mul_of_nonneg_right
          (abs_integral_le_of_ae_le (ae_of_all _ fun _ ↦ hc_bdd _ _)) (pow_nonneg P.hβ_nonneg t))
  have hsum_norm : Summable fun t : ℕ ↦
      ∫ yu : Y × U, ‖P.β ^ t * ∫ ω', P.c (ω' (t + N)).1 (ω' (t + N)).2.2
        ∂(pomdpTrajLaw P (predictorUpdateMap P μ₀ yu.1 yu.2 : Measure X)
          (tailAdmissible γ yu.1 yu.2))‖ ∂(step0Law0 P μ₀ γ) :=
    ((summable_geometric_of_lt_one P.hβ_nonneg P.hβ_lt_one).mul_left M_c).of_nonneg_of_le
      (fun t ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun t ↦ (integral_mono (hint_t t).norm (integrable_const (M_c * P.β ^ t)) fun yu ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg P.hβ_nonneg t), mul_comm]
        exact mul_le_mul_of_nonneg_right
          (abs_integral_le_of_ae_le (ae_of_all _ fun _ ↦ hc_bdd _ _))
          (pow_nonneg P.hβ_nonneg t)).trans_eq (by simp [mul_comm]))
  simp_rw [pomdpTailValue_def, fun t ↦ (hstep t).2]
  have hmul : ∀ t : ℕ, P.β ^ t * ∫ yu : Y × U, (∫ ω', P.c (ω' (t + N)).1 (ω' (t + N)).2.2
        ∂(pomdpTrajLaw P (predictorUpdateMap P μ₀ yu.1 yu.2 : Measure X)
          (tailAdmissible γ yu.1 yu.2))) ∂(step0Law0 P μ₀ γ) =
      ∫ yu : Y × U, P.β ^ t * ∫ ω', P.c (ω' (t + N)).1 (ω' (t + N)).2.2
        ∂(pomdpTrajLaw P (predictorUpdateMap P μ₀ yu.1 yu.2 : Measure X)
          (tailAdmissible γ yu.1 yu.2)) ∂(step0Law0 P μ₀ γ) := fun t ↦
    (integral_const_mul _ _).symm
  simp_rw [hmul]
  exact integral_tsum_of_summable_integral_norm hint_t hsum_norm

private lemma integral_initObsLaw_succ_eq {X Y U : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace U] [Countable U] [Nonempty U] [MeasurableSingletonClass U]
    (P : POMDP X Y U) (N : ℕ) (μ₀ : ProbabilityMeasure X) (γInit : InitPolicy Y U (N + 1))
    {f : FinMemHistory Y U (N + 1) → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ h, |f h| ≤ C) :
    Measurable (fun yu : Y × U ↦
        ∫ h', f (Fin.cons yu.1 h'.1, Fin.cons yu.2 h'.2)
          ∂(initObsLaw P N (predictorUpdateMap P μ₀ yu.1 yu.2) (tailInit γInit yu.1 yu.2))) ∧
      (∫ h, f h ∂(initObsLaw P (N + 1) μ₀ γInit) =
        ∫ yu : Y × U, ∫ h', f (Fin.cons yu.1 h'.1, Fin.cons yu.2 h'.2)
            ∂(initObsLaw P N (predictorUpdateMap P μ₀ yu.1 yu.2) (tailInit γInit yu.1 yu.2))
          ∂(step0Law P μ₀ γInit)) := by
  let γ_d : AdmissiblePolicy Y U := admissibleOfInitAndFinMem (N + 1) γInit
    (Kernel.deterministic (fun _ ↦ Classical.arbitrary U) measurable_const)
  have hInit_d := admissibleOfInitAndFinMem_step_lt (N + 1) γInit
    (Kernel.deterministic (fun _ ↦ Classical.arbitrary U) measurable_const)
  have hInit_tail : ∀ yu : Y × U, ∀ k (hk : k < N),
      (tailAdmissible γ_d yu.1 yu.2).step k = (tailInit γInit yu.1 yu.2).step k hk := by
    intro yu k hk
    dsimp only [tailAdmissible, tailInit]
    rw [hInit_d (k + 1) (Nat.succ_lt_succ hk)]
  have hstep0 : step0Law0 P μ₀ γ_d = step0Law P μ₀ γInit :=
    step0Law0_eq_step0Law P μ₀ γInit γ_d (hInit_d 0 (Nat.zero_lt_succ N))
  have hobs_full : (pomdpTrajLaw P (μ₀ : Measure X) γ_d).map (fun ω ↦ trajHist ω (N + 1)) =
      initObsLaw P (N + 1) μ₀ γInit := by
    have hpre := (pomdpTrajLaw_map_initPrefixLaw P (N + 1) μ₀ γInit γ_d hInit_d (N + 1)
      le_rfl).1
    have hcomp : (fun ω : ℕ → X × Y × U ↦ trajHist ω (N + 1)) =
        Prod.snd ∘ trajPrefixTuple (N + 1) := by
      funext ω; rw [trajHist_def, Function.comp_apply, trajPrefixTuple_def]
    rw [initObsLaw_def, ← hpre, Measure.map_map measurable_snd (measurable_trajPrefixTuple (N + 1)),
      hcomp]
  have hobs_tail : ∀ yu : Y × U,
      (pomdpTrajLaw P (predictorUpdateMap P μ₀ yu.1 yu.2 : Measure X)
        (tailAdmissible γ_d yu.1 yu.2)).map (fun ω' ↦ trajHist ω' N) =
        initObsLaw P N (predictorUpdateMap P μ₀ yu.1 yu.2) (tailInit γInit yu.1 yu.2) := by
    intro yu
    have hpre := (pomdpTrajLaw_map_initPrefixLaw P N (predictorUpdateMap P μ₀ yu.1 yu.2)
      (tailInit γInit yu.1 yu.2) (tailAdmissible γ_d yu.1 yu.2) (hInit_tail yu) N le_rfl).1
    have hcomp : (fun ω' : ℕ → X × Y × U ↦ trajHist ω' N) = Prod.snd ∘ trajPrefixTuple N := by
      funext ω'; rw [trajHist_def, Function.comp_apply, trajPrefixTuple_def]
    rw [initObsLaw_def, ← hpre, Measure.map_map measurable_snd (measurable_trajPrefixTuple N),
      hcomp]
  have hnn : ∀ h, 0 ≤ f h + C := fun h ↦ by linarith [(abs_le.mp (hC h)).1]
  let F : (Y × U) → (Fin (N + 1) → X) × (Fin (N + 1) → Y) × (Fin (N + 1) → U) → ℝ≥0∞ :=
    fun yu p ↦ ENNReal.ofReal
      (f (Fin.cons yu.1 p.2.1, Fin.cons yu.2 (fun j : Fin N ↦ p.2.2 j.castSucc)) + C)
  have hm_uinit : Measurable (fun u : Fin (N + 1) → U ↦ fun j : Fin N ↦ u j.castSucc) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc
  have hm_F : Measurable (Function.uncurry F) := by
    have hm_h : Measurable fun q :
        (Y × U) × ((Fin (N + 1) → X) × (Fin (N + 1) → Y) × (Fin (N + 1) → U)) ↦
        (Fin.cons (α := fun _ ↦ Y) q.1.1 q.2.2.1,
         Fin.cons (α := fun _ ↦ U) q.1.2 (fun j : Fin N ↦ q.2.2.2 j.castSucc)) :=
      (measurable_fin_cons (measurable_fst.comp measurable_fst)
        (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
        (measurable_fin_cons (measurable_snd.comp measurable_fst)
          (hm_uinit.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
    exact ENNReal.measurable_ofReal.comp ((hf.comp hm_h).add measurable_const)
  obtain ⟨hm_en, heq_en⟩ := lintegral_pomdpTrajLaw_shift_step P μ₀ γ_d N hm_F
  have hL_match : (fun ω : ℕ → X × Y × U ↦
        F ((ω 0).2.1, (ω 0).2.2) (fun i ↦ (ω (i.1 + 1)).1, fun i ↦ (ω (i.1 + 1)).2.1,
          fun i ↦ (ω (i.1 + 1)).2.2)) =
      fun ω ↦ ENNReal.ofReal (f (trajHist ω (N + 1)) + C) := by
    funext ω
    have h_hist : (Fin.cons (α := fun _ ↦ Y) ((ω 0).2.1)
          (fun i : Fin (N + 1) ↦ (ω (i.1 + 1)).2.1),
          Fin.cons (α := fun _ ↦ U) ((ω 0).2.2)
          (fun j : Fin N ↦ (ω (j.castSucc.1 + 1)).2.2)) = trajHist ω (N + 1) := by
      rw [trajHist_def]
      refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
      · cases i using Fin.cases with
        | zero => rfl
        | succ i' => rfl
      · cases j using Fin.cases with
        | zero => rfl
        | succ j' => rfl
    dsimp only [F]
    rw [h_hist]
  have hR_match : ∀ yu : Y × U, (fun ω' : ℕ → X × Y × U ↦
        F yu (fun i ↦ (ω' i.1).1, fun i ↦ (ω' i.1).2.1, fun i ↦ (ω' i.1).2.2)) =
      fun ω' ↦ ENNReal.ofReal
        (f (Fin.cons yu.1 (trajHist ω' N).1, Fin.cons yu.2 (trajHist ω' N).2) + C) := by
    intro yu; funext ω'; rw [trajHist_def]; rfl
  simp_rw [hL_match, hR_match] at hm_en heq_en
  have hint_full : Integrable (fun ω : ℕ → X × Y × U ↦ f (trajHist ω (N + 1)) + C)
      (pomdpTrajLaw P (μ₀ : Measure X) γ_d) :=
    Integrable.of_bound (((hf.comp (measurable_trajHist (N + 1))).add
      measurable_const).aestronglyMeasurable) (2 * C) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn _)]
        linarith [(abs_le.mp (hC (trajHist ω (N + 1)))).2])
  have hint_tail : ∀ yu : Y × U, Integrable (fun ω' : ℕ → X × Y × U ↦
        f (Fin.cons yu.1 (trajHist ω' N).1, Fin.cons yu.2 (trajHist ω' N).2) + C)
      (pomdpTrajLaw P (predictorUpdateMap P μ₀ yu.1 yu.2 : Measure X)
        (tailAdmissible γ_d yu.1 yu.2)) := fun yu ↦
    Integrable.of_bound (((hf.comp ((measurable_fin_cons measurable_const
      (measurable_fst.comp (measurable_trajHist N))).prodMk
      (measurable_fin_cons measurable_const
        (measurable_snd.comp (measurable_trajHist N))))).add measurable_const).aestronglyMeasurable)
      (2 * C) (ae_of_all _ fun ω' ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn _)]
        linarith [(abs_le.mp (hC (Fin.cons yu.1 (trajHist ω' N).1,
          Fin.cons yu.2 (trajHist ω' N).2))).2])
  have hreal_yu : ∀ yu : Y × U,
      (∫ h', f (Fin.cons yu.1 h'.1, Fin.cons yu.2 h'.2)
          ∂(initObsLaw P N (predictorUpdateMap P μ₀ yu.1 yu.2) (tailInit γInit yu.1 yu.2))) =
        (∫⁻ ω', ENNReal.ofReal
            (f (Fin.cons yu.1 (trajHist ω' N).1, Fin.cons yu.2 (trajHist ω' N).2) + C)
            ∂(pomdpTrajLaw P (predictorUpdateMap P μ₀ yu.1 yu.2 : Measure X)
              (tailAdmissible γ_d yu.1 yu.2))).toReal - C := fun yu ↦ by
    have hm_fc : Measurable fun h' : FinMemHistory Y U N ↦
        f (Fin.cons yu.1 h'.1, Fin.cons yu.2 h'.2) :=
      hf.comp ((measurable_fin_cons measurable_const measurable_fst).prodMk
        (measurable_fin_cons measurable_const measurable_snd))
    rw [← hobs_tail yu,
      integral_map (measurable_trajHist N).aemeasurable hm_fc.aestronglyMeasurable,
      ← ofReal_integral_eq_lintegral_ofReal (hint_tail yu) (ae_of_all _ fun _ ↦ hnn _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ hnn _)]
    have hint_fc : Integrable (fun ω' : ℕ → X × Y × U ↦
          f (Fin.cons yu.1 (trajHist ω' N).1, Fin.cons yu.2 (trajHist ω' N).2))
        (pomdpTrajLaw P (predictorUpdateMap P μ₀ yu.1 yu.2 : Measure X)
          (tailAdmissible γ_d yu.1 yu.2)) :=
      Integrable.of_bound ((hm_fc.comp (measurable_trajHist N)).aestronglyMeasurable) C
        (ae_of_all _ fun _ ↦ by simpa [Real.norm_eq_abs] using hC _)
    rw [integral_add hint_fc (integrable_const C), integral_const, probReal_univ, smul_eq_mul,
      one_mul, add_sub_cancel_right]
  have hm_real : Measurable fun yu : Y × U ↦
      ∫ h', f (Fin.cons yu.1 h'.1, Fin.cons yu.2 h'.2)
        ∂(initObsLaw P N (predictorUpdateMap P μ₀ yu.1 yu.2) (tailInit γInit yu.1 yu.2)) := by
    simp_rw [hreal_yu]
    exact (ENNReal.measurable_toReal.comp hm_en).sub measurable_const
  refine ⟨hm_real, ?_⟩
  have hm_en_int : Integrable (fun yu : Y × U ↦
      (∫⁻ ω', ENNReal.ofReal
          (f (Fin.cons yu.1 (trajHist ω' N).1, Fin.cons yu.2 (trajHist ω' N).2) + C)
          ∂(pomdpTrajLaw P (predictorUpdateMap P μ₀ yu.1 yu.2 : Measure X)
            (tailAdmissible γ_d yu.1 yu.2))).toReal)
      (step0Law P μ₀ γInit) := by
    have hbd : ∀ yu : Y × U,
        (∫⁻ ω', ENNReal.ofReal
            (f (Fin.cons yu.1 (trajHist ω' N).1, Fin.cons yu.2 (trajHist ω' N).2) + C)
            ∂(pomdpTrajLaw P (predictorUpdateMap P μ₀ yu.1 yu.2 : Measure X)
              (tailAdmissible γ_d yu.1 yu.2))).toReal ≤ 2 * C := fun yu ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint_tail yu) (ae_of_all _ fun _ ↦ hnn _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ hnn _)]
      have hint_fc : Integrable (fun ω' : ℕ → X × Y × U ↦
            f (Fin.cons yu.1 (trajHist ω' N).1, Fin.cons yu.2 (trajHist ω' N).2))
          (pomdpTrajLaw P (predictorUpdateMap P μ₀ yu.1 yu.2 : Measure X)
            (tailAdmissible γ_d yu.1 yu.2)) :=
        Integrable.of_bound ((hf.comp ((measurable_fin_cons measurable_const
          (measurable_fst.comp (measurable_trajHist N))).prodMk
          (measurable_fin_cons measurable_const
            (measurable_snd.comp (measurable_trajHist N))))).aestronglyMeasurable) C
          (ae_of_all _ fun _ ↦ by simpa [Real.norm_eq_abs] using hC _)
      rw [integral_add hint_fc (integrable_const C), integral_const, probReal_univ, smul_eq_mul,
        one_mul]
      have hle_c := (abs_le.mp (abs_integral_le_of_ae_le
        (μ := pomdpTrajLaw P (predictorUpdateMap P μ₀ yu.1 yu.2 : Measure X)
          (tailAdmissible γ_d yu.1 yu.2))
        (ae_of_all _ fun ω' ↦
          hC (Fin.cons yu.1 (trajHist ω' N).1, Fin.cons yu.2 (trajHist ω' N).2)))).2
      linarith
    exact Integrable.of_bound (ENNReal.measurable_toReal.comp hm_en).aestronglyMeasurable
      (2 * C) (ae_of_all _ fun yu ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]; exact hbd yu)
  have h_ne_top : ∀ᵐ yu ∂(step0Law P μ₀ γInit),
      (∫⁻ ω', ENNReal.ofReal
          (f (Fin.cons yu.1 (trajHist ω' N).1, Fin.cons yu.2 (trajHist ω' N).2) + C)
          ∂(pomdpTrajLaw P (predictorUpdateMap P μ₀ yu.1 yu.2 : Measure X)
            (tailAdmissible γ_d yu.1 yu.2))) < ⊤ :=
    ae_of_all _ fun yu ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint_tail yu) (ae_of_all _ fun _ ↦ hnn _)]
      exact ENNReal.ofReal_lt_top
  rw [hstep0] at heq_en
  have hreal_all := congrArg ENNReal.toReal heq_en
  have hint_full' : Integrable (fun ω : ℕ → X × Y × U ↦ f (trajHist ω (N + 1)))
      (pomdpTrajLaw P (μ₀ : Measure X) γ_d) :=
    Integrable.of_bound ((hf.comp (measurable_trajHist (N + 1))).aestronglyMeasurable) C
      (ae_of_all _ fun _ ↦ by simpa [Real.norm_eq_abs] using hC _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_full (ae_of_all _ fun _ ↦ hnn _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ hnn _),
    integral_add hint_full' (integrable_const C), integral_const, probReal_univ, smul_eq_mul,
    one_mul, ← integral_toReal hm_en.aemeasurable h_ne_top] at hreal_all
  rw [← hobs_full, integral_map (measurable_trajHist (N + 1)).aemeasurable hf.aestronglyMeasurable]
  simp_rw [hreal_yu]
  rw [integral_sub hm_en_int (integrable_const C), integral_const, probReal_univ, smul_eq_mul,
    one_mul, ← hreal_all, add_sub_cancel_right]

private noncomputable def liftSuccBelStatPolicy {X Y U : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace U] (P : POMDP X Y U) (N : ℕ) (μ₀ : ProbabilityMeasure X)
    (γInit : InitPolicy Y U (N + 1)) (γ_stat : Kernel (BelState X Y U N) U)
    [IsMarkovKernel γ_stat] : AdmissiblePolicy Y U where
  step k :=
    if hk : k < N + 1 then γInit.step k hk
    else
      let t := k - (N + 1)
      let belFn : FinMemHistory Y U k → BelState X Y U N := fun p ↦
        (fwdPriorFin P μ₀ (t + 1) (by omega) p.1 p.2,
         (fun i : Fin (N + 1) ↦ p.1 ⟨(t + 1) + i.1, by omega⟩,
          fun j : Fin N ↦ p.2 ⟨(t + 1) + j.1, by omega⟩))
      γ_stat.comap belFn ((measurable_fwdPriorFin P μ₀ (t + 1) k (by omega)).prodMk
        ((measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply _).comp measurable_fst).prodMk
          (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply _).comp measurable_snd)))
  isMarkov k := by
    dsimp only; split_ifs with hk
    · exact γInit.isMarkov k hk
    · exact Kernel.IsMarkovKernel.comap _ _

private lemma liftSuccBelStatPolicy_step_lt {X Y U : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace U] (P : POMDP X Y U) (N : ℕ) (μ₀ : ProbabilityMeasure X)
    (γInit : InitPolicy Y U (N + 1)) (γ_stat : Kernel (BelState X Y U N) U)
    [IsMarkovKernel γ_stat] (k : ℕ) (hk : k < N + 1) :
    (liftSuccBelStatPolicy P N μ₀ γInit γ_stat).step k = γInit.step k hk := by
  dsimp only [liftSuccBelStatPolicy]; split_ifs; rfl

private lemma admissibleOfInitAndStat_step_of_ge {X Y U : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace U] (P : POMDP X Y U) (N : ℕ) (μ₀ : ProbabilityMeasure X)
    (γInit : InitPolicy Y U N) (γ_stat : Kernel (BelState X Y U N) U) [IsMarkovKernel γ_stat]
    {k : ℕ} (hk : N ≤ k) (h : FinMemHistory Y U k) :
    (admissibleOfInitAndStat P N μ₀ γInit γ_stat).step k h =
      γ_stat (fwdPriorFin P μ₀ (k - N) (by omega) h.1 h.2,
        (fun i : Fin (N + 1) ↦ h.1 ⟨(k - N) + i.1, by omega⟩,
         fun j : Fin N ↦ h.2 ⟨(k - N) + j.1, by omega⟩)) := by
  have hk_eq : k = N + (k - N) := by omega
  let hcast : FinMemHistory Y U (N + (k - N)) :=
    (fun i ↦ h.1 ⟨i.1, by omega⟩, fun j ↦ h.2 ⟨j.1, by omega⟩)
  have hstep : ∀ {m : ℕ} (hm : m = k) (h' : FinMemHistory Y U m),
      (∀ i : Fin (m + 1), h'.1 i = h.1 ⟨i.1, by omega⟩) →
      (∀ j : Fin m, h'.2 j = h.2 ⟨j.1, by omega⟩) →
      (admissibleOfInitAndStat P N μ₀ γInit γ_stat).step k h =
        (admissibleOfInitAndStat P N μ₀ γInit γ_stat).step m h' := by
    intro m hm h' hy hu; subst hm
    have heq : h' = h := Prod.ext (funext hy) (funext hu)
    rw [heq]
  rw [hstep hk_eq.symm hcast (fun _ ↦ rfl) (fun _ ↦ rfl),
    admissibleOfInitAndStat_step_add P N μ₀ γInit γ_stat (k - N) hcast,
    trajBelStateFin_def]
  congr 1
  refine Prod.ext ?_ (Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl))
  have hpr : ∀ {m : ℕ} (hm : m = k) (y : Fin (m + 1) → Y) (u : Fin m → U),
      (∀ i : Fin (m + 1), y i = h.1 ⟨i.1, by omega⟩) →
      (∀ j : Fin m, u j = h.2 ⟨j.1, by omega⟩) →
      fwdPriorFin P μ₀ (k - N) (by omega) h.1 h.2 =
        fwdPriorFin P μ₀ (k - N) (by omega) y u := by
    intro m hm y u hy hu; subst hm
    have hy' : y = h.1 := funext hy
    have hu' : u = h.2 := funext hu
    rw [hy', hu']
  exact (hpr hk_eq.symm _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)).symm

private lemma tailAdmissible_liftSuccBelStatPolicy {X Y U : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace U] (P : POMDP X Y U) (N : ℕ) (μ₀ : ProbabilityMeasure X)
    (γInit : InitPolicy Y U (N + 1)) (γ_stat : Kernel (BelState X Y U N) U)
    [IsMarkovKernel γ_stat] (y₀ : Y) (u₀ : U) :
    tailAdmissible (liftSuccBelStatPolicy P N μ₀ γInit γ_stat) y₀ u₀ =
      admissibleOfInitAndStat P N (predictorUpdateMap P μ₀ y₀ u₀)
        (tailInit γInit y₀ u₀) γ_stat := by
  have hstep : ∀ k : ℕ,
      (tailAdmissible (liftSuccBelStatPolicy P N μ₀ γInit γ_stat) y₀ u₀).step k =
        (admissibleOfInitAndStat P N (predictorUpdateMap P μ₀ y₀ u₀)
          (tailInit γInit y₀ u₀) γ_stat).step k := fun k ↦ by
    by_cases hk : k < N
    · rw [admissibleOfInitAndStat_step_lt _ _ _ _ _ k hk]
      dsimp only [tailAdmissible, tailInit, liftSuccBelStatPolicy]
      have hlt : k + 1 < N + 1 := Nat.succ_lt_succ hk
      simp only [hlt, ↓reduceDIte]
    · have hk_not : ¬ k + 1 < N + 1 := by omega
      ext p A hA
      rw [admissibleOfInitAndStat_step_of_ge P N _ _ _ (by omega) p]
      dsimp only [tailAdmissible, liftSuccBelStatPolicy]
      rw [Kernel.comap_apply]
      simp only [hk_not, ↓reduceDIte]
      rw [Kernel.comap_apply]
      congr 2
      have ht : k + 1 - (N + 1) = k - N := by omega
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · have hcongr : ∀ {s₁ s₂ : ℕ} (hs : s₁ = s₂) (h₁ : s₁ ≤ k + 1) (h₂ : s₂ ≤ k + 1),
            fwdPriorFin P μ₀ s₁ h₁ (Fin.cons y₀ p.1) (Fin.cons u₀ p.2) =
              fwdPriorFin P μ₀ s₂ h₂ (Fin.cons y₀ p.1) (Fin.cons u₀ p.2) := by
          intro s₁ s₂ hs _ _; subst hs; rfl
        rw [hcongr (show (k + 1 - (N + 1)) + 1 = (k - N) + 1 from by omega) (by omega)
          (by omega), fwdPriorFin_cons P μ₀ (k - N) k (by omega) y₀ p.1 u₀ p.2]
      · refine funext fun i ↦ ?_
        dsimp only
        have hidx : (⟨k + 1 - (N + 1) + 1 + i.1, by omega⟩ : Fin (k + 2)) =
            (⟨(k - N) + i.1, by omega⟩ : Fin (k + 1)).succ := Fin.ext (by simp [ht]; omega)
        rw [hidx, Fin.cons_succ]
      · refine funext fun j ↦ ?_
        dsimp only
        have hidx : (⟨k + 1 - (N + 1) + 1 + j.1, by omega⟩ : Fin (k + 1)) =
            (⟨(k - N) + j.1, by omega⟩ : Fin k).succ := Fin.ext (by simp [ht]; omega)
        rw [hidx, Fin.cons_succ]
  cases h1 : tailAdmissible (liftSuccBelStatPolicy P N μ₀ γInit γ_stat) y₀ u₀
  cases h2 : admissibleOfInitAndStat P N (predictorUpdateMap P μ₀ y₀ u₀)
      (tailInit γInit y₀ u₀) γ_stat
  congr
  funext k
  have hk := hstep k
  rw [h1, h2] at hk
  exact hk

/-- **Section 4.2 Optimality Preservation**: expected optimal value in the finite-memory
belief-MDP equals the expected optimal POMDP value under the predictor belief $\mu_0$ after
observing $(Y_{[0, N-1]}, U_{[0, N-1]})$:
$$\mathbb{E}[J_\beta^*(Z_0)] = \mathbb{E}[J_\beta^*(\mu_{-N}, H_0)]
  = \mathbb{E}[J_\beta^*(\mu_0)].$$
-/
theorem integral_belOptValue_eq_integral_pomdpOptValue {X Y U : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace U] [Countable U] [Nonempty U] [MeasurableSingletonClass U]
    (P : POMDP X Y U) {M_c : ℝ} (hc_bdd : ∀ x u, |P.c x u| ≤ M_c)
    (N : ℕ) (μ₀ : ProbabilityMeasure X) (γInit : InitPolicy Y U N) :
    ∫ z, belOptValue P N z ∂(initBelLaw P N μ₀ γInit) =
      ∫ h, pomdpOptValue P (fwdPriorFin P μ₀ N le_rfl h.1 h.2 : Measure X)
        ∂(initObsLaw P N μ₀ γInit) := by
  induction N generalizing μ₀ with
  | zero =>
    rw [integral_belOptValue_zero_eq_pomdpOptValue P hc_bdd μ₀ γInit]
    simp only [fwdPriorFin_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
  | succ N ih =>
    let f : FinMemHistory Y U (N + 1) → ℝ := fun h ↦
      pomdpOptValue P (fwdPriorFin P μ₀ (N + 1) le_rfl h.1 h.2 : Measure X)
    have hm_f : Measurable f := (measurable_pomdpOptValue P hc_bdd).comp
      (measurable_fwdPriorFin P μ₀ (N + 1) (N + 1) le_rfl)
    have hf_bd : ∀ h, |f h| ≤ M_c / (1 - P.β) := fun h ↦ abs_pomdpOptValue_le P hc_bdd _
    obtain ⟨hm_g, hR_eq⟩ := integral_initObsLaw_succ_eq P N μ₀ γInit hm_f hf_bd
    let g : Y × U → ℝ := fun yu ↦
      ∫ h', pomdpOptValue P (fwdPriorFin P (predictorUpdateMap P μ₀ yu.1 yu.2) N le_rfl
          h'.1 h'.2 : Measure X)
        ∂(initObsLaw P N (predictorUpdateMap P μ₀ yu.1 yu.2) (tailInit γInit yu.1 yu.2))
    have hg_eq : ∀ yu : Y × U, g yu =
        ∫ h', f (Fin.cons yu.1 h'.1, Fin.cons yu.2 h'.2)
          ∂(initObsLaw P N (predictorUpdateMap P μ₀ yu.1 yu.2) (tailInit γInit yu.1 yu.2)) :=
      fun yu ↦ integral_congr_ae (.of_forall fun h' ↦ by
        dsimp only [f]
        rw [fwdPriorFin_cons P μ₀ N N le_rfl yu.1 h'.1 yu.2 h'.2])
    have hm_g' : Measurable g := by
      change Measurable fun yu ↦ g yu
      simp_rw [hg_eq]
      exact hm_g
    have hg_int : Integrable g (step0Law P μ₀ γInit) :=
      Integrable.of_bound hm_g'.aestronglyMeasurable (M_c / (1 - P.β)) (ae_of_all _ fun yu ↦ by
        rw [Real.norm_eq_abs]
        exact abs_integral_le_of_ae_le (ae_of_all _ fun _ ↦ abs_pomdpOptValue_le P hc_bdd _))
    have hR_it : ∫ h, f h ∂(initObsLaw P (N + 1) μ₀ γInit) =
        ∫ yu : Y × U, g yu ∂(step0Law P μ₀ γInit) := by
      rw [hR_eq]; exact integral_congr_ae (.of_forall fun yu ↦ (hg_eq yu).symm)
    have hIH : ∀ yu : Y × U,
        ∫ z', belOptValue P N z'
          ∂(initBelLaw P N (predictorUpdateMap P μ₀ yu.1 yu.2) (tailInit γInit yu.1 yu.2)) =
          g yu :=
      fun yu ↦ ih (predictorUpdateMap P μ₀ yu.1 yu.2) (tailInit γInit yu.1 yu.2)
    have hge : ∫ h, f h ∂(initObsLaw P (N + 1) μ₀ γInit) ≤
        ∫ z, belOptValue P (N + 1) z ∂(initBelLaw P (N + 1) μ₀ γInit) := by
      have : Nonempty {γ : AdmissiblePolicy Y U //
          ∀ k (hk : k < N + 1), γ.step k = γInit.step k hk} :=
        ⟨⟨admissibleOfInitAndFinMem (N + 1) γInit
            (Kernel.deterministic (fun _ ↦ Classical.arbitrary U) measurable_const),
          admissibleOfInitAndFinMem_step_lt (N + 1) γInit _⟩⟩
      rw [(integral_belOptValue_eq_iInf_pomdpTailValue P hc_bdd (N + 1) μ₀ γInit).2, hR_it]
      refine le_ciInf fun γ ↦ ?_
      obtain ⟨hm_tail, htail_eq⟩ := pomdpTailValue_succ P hc_bdd N μ₀ γ.1
      have h0 : step0Law0 P μ₀ γ.1 = step0Law P μ₀ γInit :=
        step0Law0_eq_step0Law P μ₀ γInit γ.1 (γ.2 0 (Nat.zero_lt_succ N))
      rw [h0] at htail_eq
      have htail_int : Integrable (fun yu : Y × U ↦
          pomdpTailValue P N (predictorUpdateMap P μ₀ yu.1 yu.2 : Measure X)
            (tailAdmissible γ.1 yu.1 yu.2)) (step0Law P μ₀ γInit) :=
        Integrable.of_bound hm_tail.aestronglyMeasurable (M_c / (1 - P.β))
          (ae_of_all _ fun yu ↦ by
            rw [Real.norm_eq_abs]; exact abs_pomdpTailValue_le P hc_bdd N _ _)
      rw [htail_eq]
      refine integral_mono hg_int htail_int fun yu ↦ ?_
      rw [← hIH yu]
      refine integral_belOptValue_le_pomdpTailValue P hc_bdd N
        (predictorUpdateMap P μ₀ yu.1 yu.2) (tailInit γInit yu.1 yu.2)
        (tailAdmissible γ.1 yu.1 yu.2) fun k hk ↦ ?_
      dsimp only [tailAdmissible, tailInit]
      rw [γ.2 (k + 1) (Nat.succ_lt_succ hk)]
    have hle : ∫ z, belOptValue P (N + 1) z ∂(initBelLaw P (N + 1) μ₀ γInit) ≤
        ∫ h, f h ∂(initObsLaw P (N + 1) μ₀ γInit) := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨γ_stat, _, hδ⟩ := exists_stationary_delta_opt_belPolicy P hc_bdd N hε
      let γ := liftSuccBelStatPolicy P N μ₀ γInit γ_stat
      have hI_le := integral_belOptValue_le_pomdpTailValue P hc_bdd (N + 1) μ₀ γInit γ
        (liftSuccBelStatPolicy_step_lt P N μ₀ γInit γ_stat)
      obtain ⟨hm_tail, htail_eq⟩ := pomdpTailValue_succ P hc_bdd N μ₀ γ
      have h0 : step0Law0 P μ₀ γ = step0Law P μ₀ γInit :=
        step0Law0_eq_step0Law P μ₀ γInit γ
          (liftSuccBelStatPolicy_step_lt P N μ₀ γInit γ_stat 0 (Nat.zero_lt_succ N))
      rw [h0] at htail_eq
      have htail_int : Integrable (fun yu : Y × U ↦
          pomdpTailValue P N (predictorUpdateMap P μ₀ yu.1 yu.2 : Measure X)
            (tailAdmissible γ yu.1 yu.2)) (step0Law P μ₀ γInit) :=
        Integrable.of_bound hm_tail.aestronglyMeasurable (M_c / (1 - P.β))
          (ae_of_all _ fun yu ↦ by
            rw [Real.norm_eq_abs]; exact abs_pomdpTailValue_le P hc_bdd N _ _)
      have hpt : ∀ yu : Y × U,
          pomdpTailValue P N (predictorUpdateMap P μ₀ yu.1 yu.2 : Measure X)
              (tailAdmissible γ yu.1 yu.2) ≤ g yu + ε := fun yu ↦ by
        rw [tailAdmissible_liftSuccBelStatPolicy P N μ₀ γInit γ_stat yu.1 yu.2,
          pomdpTailValue_eq_integral_belPolicyValue P hc_bdd N
            (predictorUpdateMap P μ₀ yu.1 yu.2) (tailInit γInit yu.1 yu.2) γ_stat, ← hIH yu]
        have hi1 := integrable_belPolicyValue P hc_bdd N
          (initBelLaw P N (predictorUpdateMap P μ₀ yu.1 yu.2) (tailInit γInit yu.1 yu.2)) γ_stat
        have hi2 := integrable_belOptValue P hc_bdd N
          (initBelLaw P N (predictorUpdateMap P μ₀ yu.1 yu.2) (tailInit γInit yu.1 yu.2))
        have hadd := integral_add hi2 (integrable_const ε)
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hadd
        exact (integral_mono hi1 (hi2.add (integrable_const ε)) hδ).trans_eq hadd
      rw [hR_it]
      have hadd := integral_add hg_int (integrable_const ε)
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hadd
      exact hI_le.trans (htail_eq.trans_le
        ((integral_mono htail_int (hg_int.add (integrable_const ε)) hpt).trans_eq hadd))
    exact le_antisymm hle hge

end BeliefMDPOptimalityPreservation

end Papers.arxiv_2601_00151
