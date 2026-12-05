module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cordiano, Kanghui He, Bart De
   Schutter, "Learning-Based Stochastic Optimal Control with Infinite-Horizon Probabilistic
   Constraints", arXiv:2608.01151v1, https://arxiv.org/abs/2608.01151v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2608_01151.InnerDP

import PaperLib.MeasureTheory.Constructions.BergeMaximum
import PaperLib.MeasureTheory.Constructions.UscMaximumSelection

/-!
# Bellman Optimality, Optimal Stationary Markov Policies, and Value-Function Continuity

Monotone convergence $\lim_{h \to \infty} J_h(s, \lambda) = J(s, \lambda)$
(`\label{prop:primal_convergence}`), Bellman optimality equation (`\eqref{eq:fixed_point}`),
existence of an optimal stationary deterministic Markov policy (`\eqref{eq:policy}`), and
continuity of $J_h$ (`\label{prop:continuity_iteration}`).

## Main declarations

- **Convergence & optimal policy**: `dpLimit`, `tendsto_dpIter_dpValue`, `dpValue_bellman_eq`,
  `bellmanOptPolicyMap`, `bellmanOptPolicy`, `bellmanOptPolicy_isOptimal`,
  `lowerSemicontinuous_dpValue`.
- **Continuity of DP iterations**: `continuousOn_dpIter_le_two`.

## Source correspondence

`root.tex`: `\label{prop:continuity_iteration}`,
`\label{prop:primal_convergence}`, `\label{eq:fixed_point}`, `\label{eq:policy}`.

## Source notes

Proposition 2 (`\label{prop:continuity_iteration}`, `root.tex:360–362`) is false in general under
Assumptions 1–3 (`prop2_disproof` and `prop2_counterexample_h3` in `Refutations.lean`);
`continuousOn_dpIter_le_two` establishes the sharp bound $h \le 2$ under Assumptions 1–3, and
Proposition 3 (`\label{prop:primal_convergence}`) holds unconditionally via lower semicontinuity.
-/

public section

open Filter Function MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal Pointwise Topology

namespace Papers.arxiv_2608_01151

section DPConvergence

variable {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q) [IsDiscountedRiskOCP ocp]
  [IsContinuousOCP ocp] [IsBoundedStageCost ocp]

/-- Pointwise limit $J_\infty(s, \lambda) := \sup_{h \in \mathbb{N}} J_h(s, \lambda)$. -/
noncomputable def dpLimit (s : AugState n) (lam : ℝ) : ℝ :=
  ⨆ h : ℕ, dpIter ocp h s lam

private lemma dpLimit_nonneg (s : AugState n) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ dpLimit ocp s lam :=
  (dpIter_nonneg ocp 0 s hlam).trans (le_ciSup ⟨stageCostBound ocp / (1 - ocp.gamma) + 2 * lam,
    forall_mem_range.mpr fun h ↦ dpIter_le_two_lam ocp h s hlam⟩ 0)

private lemma dpLimit_le_two_lam (s : AugState n) {lam : ℝ} (hlam : 0 ≤ lam) :
    dpLimit ocp s lam ≤ stageCostBound ocp / (1 - ocp.gamma) + 2 * lam :=
  ciSup_le fun h ↦ dpIter_le_two_lam ocp h s hlam

private lemma dpLimit_le_dpValue (s : AugState n) {lam : ℝ} (hlam : 0 ≤ lam) :
    dpLimit ocp s lam ≤ dpValue ocp s lam :=
  ciSup_le fun h ↦ dpIter_le_dpValue ocp h s hlam

private lemma tendsto_dpIter_dpLimit (s : AugState n) {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun h ↦ dpIter ocp h s lam) atTop (nhds (dpLimit ocp s lam)) :=
  tendsto_atTop_ciSup (dpIter_mono ocp s hlam) ⟨stageCostBound ocp / (1 - ocp.gamma) + 2 * lam,
    forall_mem_range.mpr fun h ↦ dpIter_le_two_lam ocp h s hlam⟩

private lemma lowerSemicontinuous_dpLimit :
    LowerSemicontinuous (fun p : AugState n × Set.Ici (0 : ℝ) ↦ dpLimit ocp p.1 p.2.1) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro r
  have heq : (fun p : AugState n × Set.Ici (0 : ℝ) ↦ dpLimit ocp p.1 p.2.1) ⁻¹' Iic r =
      ⋂ h : ℕ, (fun p : AugState n × Set.Ici (0 : ℝ) ↦ dpIter ocp h p.1 p.2.1) ⁻¹' Iic r := by
    ext p; simp only [mem_preimage, mem_Iic, mem_iInter]
    exact ciSup_le_iff ⟨stageCostBound ocp / (1 - ocp.gamma) + 2 * p.2.1,
      forall_mem_range.mpr fun h ↦ dpIter_le_two_lam ocp h p.1 p.2.2⟩
  rw [heq]; exact isClosed_iInter fun h ↦
    lowerSemicontinuous_iff_isClosed_preimage.mp (lowerSemicontinuous_dpIter ocp h) r

private lemma dpLimit_true_false_le_false_true (x' : EuclideanSpace ℝ (Fin n))
    (φ' : Set.Icc (0 : ℝ) 1) {lam : ℝ} (hlam : 0 ≤ lam) :
    dpLimit ocp ⟨x', true, false, φ'⟩ lam ≤ dpLimit ocp ⟨x', false, true, φ'⟩ lam :=
  ciSup_mono ⟨stageCostBound ocp / (1 - ocp.gamma) + 2 * lam,
    forall_mem_range.mpr fun h ↦ dpIter_le_two_lam ocp h _ hlam⟩
    fun h ↦ dpIter_true_false_le_false_true ocp h x' φ' hlam

private lemma integrable_dpIter_augStep (h : ℕ) (s : AugState n) (u : EuclideanSpace ℝ (Fin m))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    Integrable (fun d ↦ dpIter ocp h (augStep ocp s u d) lam) (ocp.distLaw : Measure _) := by
  have hm_step : Measurable (fun d ↦ augStep ocp s u d) :=
    (measurable_augStep ocp).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  exact Integrable.of_bound (((lowerSemicontinuous_dpIter ocp h).measurable.comp
    (hm_step.prodMk (measurable_const (a := (⟨lam, Set.mem_Ici.mpr hlam⟩ :
      Set.Ici (0 : ℝ)))))).aestronglyMeasurable)
    (stageCostBound ocp / (1 - ocp.gamma) + 2 * lam) (ae_of_all _ fun d ↦ by
      rw [Real.norm_of_nonneg (dpIter_nonneg ocp h _ hlam)]
      exact dpIter_le_two_lam ocp h _ hlam)

private lemma integrable_dpLimit_augStep (s : AugState n) (u : EuclideanSpace ℝ (Fin m))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    Integrable (fun d ↦ dpLimit ocp (augStep ocp s u d) lam) (ocp.distLaw : Measure _) := by
  have hm_step : Measurable (fun d ↦ augStep ocp s u d) :=
    (measurable_augStep ocp).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  exact Integrable.of_bound (((lowerSemicontinuous_dpLimit ocp).comp
    (continuous_id.prodMk (continuous_const (y :=
      (⟨lam, Set.mem_Ici.mpr hlam⟩ : Set.Ici (0 : ℝ)))))).measurable.comp
    hm_step).aestronglyMeasurable
    (stageCostBound ocp / (1 - ocp.gamma) + 2 * lam) (ae_of_all _ fun d ↦ by
      rw [Real.norm_of_nonneg (dpLimit_nonneg ocp _ hlam)]
      exact dpLimit_le_two_lam ocp _ hlam)

private lemma dpLimit_bellman_eq (s : AugState n) {lam : ℝ} (hlam : 0 ≤ lam) :
    dpLimit ocp s lam = sInf ((fun u ↦ s.phi.1 * ocp.stageCost s.x u +
      lam * (if s.psi then 1 else 0) +
      ∫ d, dpLimit ocp (augStep ocp s u d) lam ∂(ocp.distLaw : Measure _)) '' ocp.inputSet) := by
  let Ginf : EuclideanSpace ℝ (Fin m) → ℝ := fun u ↦
    s.phi.1 * ocp.stageCost s.x u + lam * (if s.psi then 1 else 0) +
      ∫ d, dpLimit ocp (augStep ocp s u d) lam ∂(ocp.distLaw : Measure _)
  have hbdd : BddBelow (Ginf '' ocp.inputSet) :=
    ⟨0, by rintro _ ⟨u, _, rfl⟩
           exact add_nonneg (add_nonneg (mul_nonneg s.phi.2.1
             (IsDiscountedRiskOCP.stageCost_nonneg _ _))
             (mul_nonneg hlam (by cases s.psi <;> norm_num)))
             (integral_nonneg fun d ↦ dpLimit_nonneg ocp _ hlam)⟩
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun h ↦ ?_
    cases h with
    | zero =>
      simp only [dpIter_zero]
      exact le_csInf ((IsContinuousOCP.nonempty_inputSet (ocp := ocp)).image _)
        (by rintro _ ⟨u, _, rfl⟩
            exact add_nonneg (add_nonneg (mul_nonneg s.phi.2.1
              (IsDiscountedRiskOCP.stageCost_nonneg _ _))
              (mul_nonneg hlam (by cases s.psi <;> norm_num)))
              (integral_nonneg fun d ↦ dpLimit_nonneg ocp _ hlam))
    | succ k =>
      rw [dpIter_succ_eq_sInf_dpStageObj]
      refine le_csInf ((IsContinuousOCP.nonempty_inputSet (ocp := ocp)).image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      have hbdd_k : BddBelow ((fun u' ↦ dpStageObj ocp k s u' lam) '' ocp.inputSet) :=
        ⟨0, by rintro _ ⟨u', _, rfl⟩
               dsimp only; rw [dpStageObj_apply]
               exact add_nonneg (add_nonneg (mul_nonneg s.phi.2.1
                 (IsDiscountedRiskOCP.stageCost_nonneg _ _))
                 (mul_nonneg hlam (by cases s.psi <;> norm_num)))
                 (integral_nonneg fun d ↦ dpIter_nonneg ocp k _ hlam)⟩
      refine (csInf_le hbdd_k (mem_image_of_mem _ hu)).trans ?_
      simp only [dpStageObj_apply]
      refine add_le_add le_rfl (integral_mono (integrable_dpIter_augStep ocp k s u hlam)
        (integrable_dpLimit_augStep ocp s u hlam) fun d ↦ le_ciSup
        ⟨stageCostBound ocp / (1 - ocp.gamma) + 2 * lam,
          forall_mem_range.mpr fun j ↦ dpIter_le_two_lam ocp j _ hlam⟩ k)
  · choose useq huseq _ hmin_eq using fun h : ℕ ↦ exists_isMinOn_dpStageObj ocp h s hlam
    obtain ⟨ustar, hustar, φ, hφ_mono, hφ_lim⟩ :=
      (IsContinuousOCP.isCompact_inputSet (ocp := ocp)).tendsto_subseq huseq
    have hstage_le : ∀ N : ℕ, dpStageObj ocp N s ustar lam ≤ dpLimit ocp s lam := fun N ↦ by
      have hlsc_N : LowerSemicontinuous (fun u' ↦ dpStageObj ocp N s u' lam) :=
        (lowerSemicontinuous_dpStageObj ocp N).comp
          ((continuous_const (y := (s, (⟨lam, Set.mem_Ici.mpr hlam⟩ : Set.Ici (0 : ℝ))))).prodMk
            continuous_id)
      have hclosed : IsClosed {u' | dpStageObj ocp N s u' lam ≤ dpLimit ocp s lam} :=
        lowerSemicontinuous_iff_isClosed_preimage.mp hlsc_N (dpLimit ocp s lam)
      refine hclosed.mem_of_tendsto hφ_lim (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
      have hNle : N ≤ φ k := hk.trans (hφ_mono.id_le k)
      have h1 : dpStageObj ocp N s (useq (φ k)) lam ≤
          dpStageObj ocp (φ k) s (useq (φ k)) lam := by
        simp only [dpStageObj_apply]
        exact add_le_add le_rfl (integral_mono
          (integrable_dpIter_augStep ocp N s (useq (φ k)) hlam)
          (integrable_dpIter_augStep ocp (φ k) s (useq (φ k)) hlam)
          fun d ↦ dpIter_mono ocp _ hlam hNle)
      rw [hmin_eq (φ k)] at h1
      exact h1.trans (le_ciSup ⟨stageCostBound ocp / (1 - ocp.gamma) + 2 * lam,
        forall_mem_range.mpr fun j ↦ dpIter_le_two_lam ocp j _ hlam⟩ (φ k + 1))
    have ht : Tendsto (fun N ↦ dpStageObj ocp N s ustar lam) atTop (nhds (Ginf ustar)) := by
      simp only [dpStageObj_apply, Ginf]
      refine tendsto_const_nhds.add ?_
      exact integral_tendsto_of_tendsto_of_monotone
        (fun N ↦ integrable_dpIter_augStep ocp N s ustar hlam)
        (integrable_dpLimit_augStep ocp s ustar hlam)
        (ae_of_all _ fun d ↦ dpIter_mono ocp _ hlam)
        (ae_of_all _ fun d ↦ tendsto_dpIter_dpLimit ocp _ hlam)
    exact (csInf_le hbdd (mem_image_of_mem _ hustar)).trans (le_of_tendsto' ht hstage_le)

private lemma lowerSemicontinuous_dpLimitStageObj {lam : ℝ} (hlam : 0 ≤ lam) :
    LowerSemicontinuous (Function.uncurry fun (s : AugState n) (u : EuclideanSpace ℝ (Fin m)) ↦
      s.phi.1 * ocp.stageCost s.x u + lam * (if s.psi then 1 else 0) +
        ∫ d, dpLimit ocp (augStep ocp s u d) lam ∂(ocp.distLaw : Measure _)) := by
  have hl_s : LowerSemicontinuous (fun s : AugState n ↦ dpLimit ocp s lam) :=
    (lowerSemicontinuous_dpLimit ocp).comp
      (continuous_id.prodMk (continuous_const (y := (⟨lam, Set.mem_Ici.mpr hlam⟩ :
        Set.Ici (0 : ℝ)))))
  have hstep_lsc : ∀ d : EuclideanSpace ℝ (Fin q),
      LowerSemicontinuous (fun p : AugState n × EuclideanSpace ℝ (Fin m) ↦
        dpLimit ocp (augStep ocp p.1 p.2 d) lam) := fun d ↦ by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro r
    have hsplit : (fun p : AugState n × EuclideanSpace ℝ (Fin m) ↦
        dpLimit ocp (augStep ocp p.1 p.2 d) lam) ⁻¹' Ioi r =
        ({p | p.1.xi = false} ∩ {p | r < dpLimit ocp
          ⟨ocp.dynamics p.1.x p.2 d, false, false, gammaPhi ocp p.1.phi⟩ lam}) ∪
        ({p | p.1.xi = true} ∩ ({p | r < dpLimit ocp
          ⟨ocp.dynamics p.1.x p.2 d, true, false, gammaPhi ocp p.1.phi⟩ lam} ∪
          ({p | ocp.dynamics p.1.x p.2 d ∉ ocp.safeSet} ∩ {p | r < dpLimit ocp
            ⟨ocp.dynamics p.1.x p.2 d, false, true, gammaPhi ocp p.1.phi⟩ lam}))) := by
      ext p; simp only [mem_preimage, mem_Ioi, mem_ofPred_eq, mem_union, mem_inter_iff]
      cases hxi : p.1.xi
      · have hst : augStep ocp p.1 p.2 d =
            ⟨ocp.dynamics p.1.x p.2 d, false, false, gammaPhi ocp p.1.phi⟩ := by
          ext <;> simp [hxi]
        simp [hst]
      · by_cases hsafe : ocp.dynamics p.1.x p.2 d ∈ ocp.safeSet
        · have hst : augStep ocp p.1 p.2 d =
              ⟨ocp.dynamics p.1.x p.2 d, true, false, gammaPhi ocp p.1.phi⟩ := by
            ext <;> simp [hxi, hsafe]
          simp [hst, hsafe]
        · have hst : augStep ocp p.1 p.2 d =
              ⟨ocp.dynamics p.1.x p.2 d, false, true, gammaPhi ocp p.1.phi⟩ := by
            ext <;> simp [hxi, hsafe]
          have hle := dpLimit_true_false_le_false_true ocp
            (ocp.dynamics p.1.x p.2 d) (gammaPhi ocp p.1.phi) hlam
          simp only [hst, hsafe, not_false_eq_true, true_and,
            Bool.true_eq_false, false_and, false_or]
          exact ⟨fun h' ↦ Or.inr h', fun h' ↦ h'.elim (fun h1 ↦ lt_of_lt_of_le h1 hle) id⟩
    rw [hsplit]
    have hcont_dyn : Continuous (fun p : AugState n × EuclideanSpace ℝ (Fin m) ↦
        ocp.dynamics p.1.x p.2 d) :=
      (IsContinuousOCP.continuous_dynamics (ocp := ocp)).comp
        (((continuous_augState_x n).comp continuous_fst).prodMk
          (continuous_snd.prodMk continuous_const))
    have hcont_phi : Continuous (fun p : AugState n × EuclideanSpace ℝ (Fin m) ↦
        gammaPhi ocp p.1.phi) :=
      (continuous_gammaPhi ocp).comp ((continuous_augState_phi n).comp continuous_fst)
    have hopen_xi : ∀ b : Bool, IsOpen {p : AugState n × EuclideanSpace ℝ (Fin m) | p.1.xi = b} :=
      fun b ↦ (isOpen_discrete {b}).preimage ((continuous_augState_xi n).comp continuous_fst)
    have hopen_mk : ∀ b1 b2 : Bool, IsOpen {p : AugState n × EuclideanSpace ℝ (Fin m) |
        r < dpLimit ocp ⟨ocp.dynamics p.1.x p.2 d, b1, b2, gammaPhi ocp p.1.phi⟩ lam} :=
      fun b1 b2 ↦ (lowerSemicontinuous_iff_isOpen_preimage.mp hl_s r).preimage
        (continuous_augState_mk hcont_dyn continuous_const continuous_const hcont_phi)
    exact ((hopen_xi false).inter (hopen_mk false false)).union
      ((hopen_xi true).inter ((hopen_mk true false).union
        (((IsContinuousOCP.isClosed_safeSet (ocp := ocp)).isOpen_compl.preimage hcont_dyn).inter
          (hopen_mk false true))))
  have hint_lsc : LowerSemicontinuous (fun p : AugState n × EuclideanSpace ℝ (Fin m) ↦
      ∫ d, dpLimit ocp (augStep ocp p.1 p.2 d) lam ∂(ocp.distLaw : Measure _)) :=
    lowerSemicontinuous_integral_of_lsc (ocp.distLaw : Measure _)
      (fun p ↦ hl_s.measurable.comp ((measurable_augStep ocp).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))))
      (fun _ _ ↦ dpLimit_nonneg ocp _ hlam)
      (fun _ ↦ ⟨stageCostBound ocp / (1 - ocp.gamma) + 2 * lam,
        fun _ ↦ dpLimit_le_two_lam ocp _ hlam⟩)
      hstep_lsc
  have hbase : Continuous (fun p : AugState n × EuclideanSpace ℝ (Fin m) ↦
      p.1.phi.1 * ocp.stageCost p.1.x p.2 + lam * (if p.1.psi then 1 else 0)) :=
    (((continuous_subtype_val.comp ((continuous_augState_phi n).comp continuous_fst)).mul
      ((IsContinuousOCP.continuous_stageCost (ocp := ocp)).comp
        (((continuous_augState_x n).comp continuous_fst).prodMk continuous_snd))).add
      (continuous_const.mul ((continuous_of_discreteTopology (f := fun b : Bool ↦
        if b then (1 : ℝ) else 0)).comp ((continuous_augState_psi n).comp continuous_fst))))
  exact hbase.lowerSemicontinuous.add hint_lsc

lemma exists_bellmanOptPolicyMap (lam : ℝ) (hlam : 0 ≤ lam) :
    ∃ μ : AugState n → EuclideanSpace ℝ (Fin m), Measurable μ ∧ (∀ s, μ s ∈ ocp.inputSet) ∧
      ∀ s, s.phi.1 * ocp.stageCost s.x (μ s) + lam * (if s.psi then 1 else 0) +
        ∫ d, dpLimit ocp (augStep ocp s (μ s) d) lam ∂(ocp.distLaw : Measure _) =
        dpLimit ocp s lam := by
  let G : AugState n → EuclideanSpace ℝ (Fin m) → ℝ := fun s u ↦
    s.phi.1 * ocp.stageCost s.x u + lam * (if s.psi then 1 else 0) +
      ∫ d, dpLimit ocp (augStep ocp s u d) lam ∂(ocp.distLaw : Measure _)
  have hneg : UpperSemicontinuous (Function.uncurry fun s u ↦ - G s u) := by
    rw [upperSemicontinuous_iff_isClosed_preimage]
    intro r
    have heq : (Function.uncurry fun s u ↦ - G s u) ⁻¹' Ici r =
        Function.uncurry G ⁻¹' Iic (- r) := by
      ext p; simp only [mem_preimage, mem_Ici, mem_Iic]; exact le_neg
    rw [heq]; exact lowerSemicontinuous_iff_isClosed_preimage.mp
      (lowerSemicontinuous_dpLimitStageObj ocp hlam) (- r)
  have huhc : UpperHemicontinuous (fun _ : AugState n ↦ ocp.inputSet) :=
    upperHemicontinuous_iff.mpr fun _ ↦ upperHemicontinuousAt_iff.mpr fun _ hsub ↦
      Eventually.of_forall fun _ ↦ hsub
  obtain ⟨μ, hμ, _, hμ_mem, hμ_sup⟩ :=
    MeasureTheory.exists_measurable_mem_argmaxCorrespondence_of_upperSemicontinuous
      (fun _ ↦ IsContinuousOCP.nonempty_inputSet (ocp := ocp))
      (fun _ ↦ IsContinuousOCP.isCompact_inputSet (ocp := ocp)) huhc hneg
  refine ⟨μ, hμ, hμ_mem, fun s ↦ ?_⟩
  change G s (μ s) = dpLimit ocp s lam
  have hval := hμ_sup s
  have himg : (fun u ↦ - G s u) '' ocp.inputSet = - (G s '' ocp.inputSet) := by
    ext y; simp only [mem_image, Set.mem_neg]
    exact ⟨by rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, (neg_neg _).symm⟩,
      by rintro ⟨u, hu, h⟩; exact ⟨u, hu, by rw [h, neg_neg]⟩⟩
  have hsup_eq : MeasureTheory.correspondenceSup (fun _ : AugState n ↦ ocp.inputSet)
      (fun s' u ↦ - G s' u) s = sSup (- (G s '' ocp.inputSet)) := by
    rw [MeasureTheory.correspondenceSup_apply, himg]
  have hbell : dpLimit ocp s lam = sInf (G s '' ocp.inputSet) := dpLimit_bellman_eq ocp s hlam
  rw [hbell, Real.sInf_def, ← hsup_eq, ← hval, neg_neg]

/-- Borel measurable stationary selector attaining the Bellman minimum (`\eqref{eq:policy}`). -/
noncomputable def bellmanOptPolicyMap (lam : ℝ) (hlam : 0 ≤ lam) :
    AugState n → EuclideanSpace ℝ (Fin m) :=
  (exists_bellmanOptPolicyMap ocp lam hlam).choose

lemma bellmanOptPolicyMap_def (lam : ℝ) (hlam : 0 ≤ lam) :
    bellmanOptPolicyMap ocp lam hlam = (exists_bellmanOptPolicyMap ocp lam hlam).choose := by
  unfold bellmanOptPolicyMap; rfl

lemma measurable_bellmanOptPolicyMap (lam : ℝ) (hlam : 0 ≤ lam) :
    Measurable (bellmanOptPolicyMap ocp lam hlam) :=
  (exists_bellmanOptPolicyMap ocp lam hlam).choose_spec.1

lemma bellmanOptPolicyMap_mem (lam : ℝ) (hlam : 0 ≤ lam) (s : AugState n) :
    bellmanOptPolicyMap ocp lam hlam s ∈ ocp.inputSet :=
  (exists_bellmanOptPolicyMap ocp lam hlam).choose_spec.2.1 s

/-- Stationary deterministic Markov optimal policy $\pi(\cdot, \lambda)$ (`\eqref{eq:policy}`). -/
noncomputable def bellmanOptPolicy (lam : ℝ) (hlam : 0 ≤ lam) : AugPolicy n m ocp.inputSet :=
  AugPolicy.ofStationaryMarkov (bellmanOptPolicyMap ocp lam hlam)
    (measurable_bellmanOptPolicyMap ocp lam hlam) (bellmanOptPolicyMap_mem ocp lam hlam)

lemma bellmanOptPolicy_def (lam : ℝ) (hlam : 0 ≤ lam) :
    bellmanOptPolicy ocp lam hlam = AugPolicy.ofStationaryMarkov (bellmanOptPolicyMap ocp lam hlam)
      (measurable_bellmanOptPolicyMap ocp lam hlam) (bellmanOptPolicyMap_mem ocp lam hlam) := by
  unfold bellmanOptPolicy; rfl

omit [IsContinuousOCP ocp] in
private lemma augCost_add_mul_augRisk_le_of_finiteHorizon_bound (s : AugState n)
    (π : AugPolicy n m ocp.inputSet) {lam : ℝ} (hlam : 0 ≤ lam) {B : ℝ} (hB : 0 ≤ B)
    (hroll : ∀ H : ℕ, ∫ ω, (∑ t ∈ Finset.range H, augStageVal ocp (ω t) lam)
      ∂(augTrajLaw ocp s π).toMeasure ≤ B) :
    augCost ocp s π + lam * augRisk ocp s π ≤ B := by
  have hm_c : ∀ t : ℕ, Measurable (fun ω : AugTraj n m ↦
      ENNReal.ofReal ((ω t).1.phi.1 * ocp.stageCost (ω t).1.x (ω t).2)) := fun t ↦
    ENNReal.measurable_ofReal.comp (((continuous_subtype_val.comp ((continuous_augState_phi n).comp
      continuous_fst)).measurable.mul ((IsDiscountedRiskOCP.measurable_stageCost
      (ocp := ocp)).comp ((measurable_augState_x n).comp measurable_fst |>.prodMk
      measurable_snd))).comp (measurable_pi_apply t))
  have hm_r : ∀ t : ℕ, Measurable (fun ω : AugTraj n m ↦
      if (ω t).1.psi then (1 : ℝ≥0∞) else 0) := fun t ↦
    (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ≥0∞) else 0)).comp
      ((measurable_augState_psi n).comp (measurable_fst.comp (measurable_pi_apply t)))
  have hsup_enn : (∫⁻ ω, ∑' t : ℕ, ENNReal.ofReal ((ω t).1.phi.1 * ocp.stageCost (ω t).1.x (ω t).2)
      ∂(augTrajLaw ocp s π).toMeasure) +
      ENNReal.ofReal lam * augRiskENN ocp s π ≤ ENNReal.ofReal B := by
    rw [augRiskENN_def, ← lintegral_const_mul _ (Measurable.tsum hm_r),
      ← lintegral_add_left (Measurable.tsum hm_c)]
    have heq_sup : ∀ ω : AugTraj n m,
        (∑' t : ℕ, ENNReal.ofReal ((ω t).1.phi.1 * ocp.stageCost (ω t).1.x (ω t).2)) +
          ENNReal.ofReal lam * (∑' t : ℕ, if (ω t).1.psi then (1 : ℝ≥0∞) else 0) =
        ⨆ H : ℕ, ENNReal.ofReal (∑ t ∈ Finset.range H, augStageVal ocp (ω t) lam) := fun ω ↦ by
      have hterm : ∀ t : ℕ, ENNReal.ofReal (augStageVal ocp (ω t) lam) =
          ENNReal.ofReal ((ω t).1.phi.1 * ocp.stageCost (ω t).1.x (ω t).2) +
            ENNReal.ofReal lam * (if (ω t).1.psi then (1 : ℝ≥0∞) else 0) := fun t ↦ by
        rw [augStageVal_def, ENNReal.ofReal_add
          (mul_nonneg (ω t).1.phi.2.1 (IsDiscountedRiskOCP.stageCost_nonneg _ _))
          (mul_nonneg hlam (by cases (ω t).1.psi <;> norm_num))]
        cases (ω t).1.psi <;> simp
      rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.mul_iSup]
      refine le_antisymm ?_ ?_
      · rw [ENNReal.iSup_add]; refine iSup_le fun H₁ ↦ ?_
        rw [ENNReal.add_iSup]; refine iSup_le fun H₂ ↦ ?_
        have hle1 := Finset.sum_le_sum_of_subset (f := fun t ↦ ENNReal.ofReal
          ((ω t).1.phi.1 * ocp.stageCost (ω t).1.x (ω t).2))
          (Finset.range_mono (le_max_left H₁ H₂))
        have hle2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset
          (f := fun t ↦ if (ω t).1.psi then (1 : ℝ≥0∞) else 0)
          (Finset.range_mono (le_max_right H₁ H₂))) (bot_le (a := ENNReal.ofReal lam))
        refine (add_le_add hle1 hle2).trans (le_iSup_of_le (max H₁ H₂) ?_)
        rw [ENNReal.ofReal_sum_of_nonneg fun t _ ↦ augStageVal_nonneg ocp (ω t) hlam]
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      · refine iSup_le fun H ↦ ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun t _ ↦ augStageVal_nonneg ocp (ω t) hlam]
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        exact add_le_add (le_iSup (fun K ↦ ∑ t ∈ Finset.range K,
            ENNReal.ofReal ((ω t).1.phi.1 * ocp.stageCost (ω t).1.x (ω t).2)) H)
          (le_iSup (fun K ↦ ENNReal.ofReal lam * ∑ t ∈ Finset.range K,
            if (ω t).1.psi then (1 : ℝ≥0∞) else 0) H)
    simp_rw [heq_sup]
    have hmH : ∀ H : ℕ, Measurable (fun ω : AugTraj n m ↦
        ENNReal.ofReal (∑ t ∈ Finset.range H, augStageVal ocp (ω t) lam)) := fun H ↦ by
      have hm_sum : Measurable (fun ω : AugTraj n m ↦
          ∑ t ∈ Finset.range H, augStageVal ocp (ω t) lam) :=
        Finset.measurable_sum (Finset.range H) fun t _ ↦
          (measurable_augStageVal ocp lam).comp (measurable_pi_apply t)
      exact ENNReal.measurable_ofReal.comp hm_sum
    rw [lintegral_iSup hmH
      (fun H₁ H₂ h12 ω ↦ ENNReal.ofReal_le_ofReal (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono h12) fun t _ _ ↦ augStageVal_nonneg ocp (ω t) hlam))]
    refine iSup_le fun H ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finset_range_augStageVal ocp _ H hlam)
      (ae_of_all _ fun ω ↦ Finset.sum_nonneg fun t _ ↦ augStageVal_nonneg ocp (ω t) hlam)]
    exact ENNReal.ofReal_le_ofReal (hroll H)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup_enn
  have hcost_fin : (∫⁻ ω, ∑' t : ℕ, ENNReal.ofReal ((ω t).1.phi.1 * ocp.stageCost (ω t).1.x (ω t).2)
      ∂(augTrajLaw ocp s π).toMeasure) ≠ ⊤ := by
    have hlt := augCostₑ_lt_top ocp s π
    rw [augCostₑ_def] at hlt
    exact fun htop ↦ by simp [htop] at hlt
  rw [ENNReal.toReal_add hcost_fin (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (augRiskENN_ne_top ocp s π)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam, ENNReal.toReal_ofReal hB] at hreal
  rw [augCost_def, augCostₑ_def, EReal.toReal_coe_ennreal, augRisk_def]
  exact hreal

private lemma augCost_add_mul_augRisk_le_of_bellmanOptPolicy (s : AugState n) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    augCost ocp s (bellmanOptPolicy ocp lam hlam) +
      lam * augRisk ocp s (bellmanOptPolicy ocp lam hlam) ≤ dpLimit ocp s lam := by
  let μ := bellmanOptPolicyMap ocp lam hlam
  let π := bellmanOptPolicy ocp lam hlam
  have hμ_eq : ∀ s' : AugState n, s'.phi.1 * ocp.stageCost s'.x (μ s') +
      lam * (if s'.psi then 1 else 0) +
      ∫ d, dpLimit ocp (augStep ocp s' (μ s') d) lam ∂(ocp.distLaw : Measure _) =
      dpLimit ocp s' lam :=
    (exists_bellmanOptPolicyMap ocp lam hlam).choose_spec.2.2
  refine augCost_add_mul_augRisk_le_of_finiteHorizon_bound ocp s π hlam
    (dpLimit_nonneg ocp s hlam) fun H ↦ ?_
  induction H generalizing s with
  | zero => simp [dpLimit_nonneg ocp s hlam]
  | succ k ih =>
    rw [augTrajLaw_integral_cons_sum ocp s π k hlam]
    have hker0 : π.kernel 0 (Fin.elim0, s) = Measure.dirac (μ s) := by
      dsimp only [π]; rw [bellmanOptPolicy_def]
      exact AugPolicy.ofStationaryMarkov_kernel_apply _ _ _ 0 _
    rw [hker0, integral_dirac]
    have hshift : shiftAugPolicy π s (μ s) = π := by
      dsimp only [π]; rw [bellmanOptPolicy_def]
      exact shiftAugPolicy_ofStationaryMarkov _ _ _ _ _
    simp_rw [hshift]
    have hm_step : Measurable (fun d₀ ↦ augStep ocp s (μ s) d₀) :=
      (measurable_augStep ocp).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hm_d := measurable_integral_finset_range_augTrajLaw ocp
      (fun d₀ ↦ augStep ocp s (μ s) d₀) (fun _ ↦ π) k hlam hm_step
      (fun t ↦ (π.kernel t).measurable.comp measurable_snd)
    refine (add_le_add le_rfl (integral_mono
      (Integrable.of_bound hm_d.aestronglyMeasurable (k * (stageCostBound ocp + lam))
        (ae_of_all _ fun d₀ ↦ by
          refine (norm_integral_le_of_norm_le_const (C := k * (stageCostBound ocp + lam))
            (ae_of_all _ fun ω' ↦ ?_)).trans_eq (by simp [probReal_univ])
          rw [Real.norm_of_nonneg (Finset.sum_nonneg fun t _ ↦ augStageVal_nonneg ocp (ω' t) hlam)]
          exact (Finset.sum_le_sum fun t _ ↦
            augStageVal_le ocp (ω' t) hlam).trans_eq (by simp; ring)))
      (integrable_dpLimit_augStep ocp s (μ s) hlam)
      fun d₀ ↦ ih _)).trans_eq (by rw [augStageVal_def]; exact hμ_eq s)

private lemma dpLimit_eq_dpValue (s : AugState n) {lam : ℝ} (hlam : 0 ≤ lam) :
    dpLimit ocp s lam = dpValue ocp s lam :=
  le_antisymm (dpLimit_le_dpValue ocp s hlam)
    ((dpValue_le_augCost_add_mul_augRisk ocp s hlam _).trans
      (augCost_add_mul_augRisk_le_of_bellmanOptPolicy ocp s hlam))

/-- Monotone convergence $\lim_{h \to \infty} J_h(s, \lambda) = J(s, \lambda)$
(`\label{prop:primal_convergence}`). -/
theorem tendsto_dpIter_dpValue (s : AugState n) {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun h ↦ dpIter ocp h s lam) atTop (nhds (dpValue ocp s lam)) := by
  rw [← dpLimit_eq_dpValue ocp s hlam]; exact tendsto_dpIter_dpLimit ocp s hlam

/-- Bellman optimality fixed-point equation (`\eqref{eq:fixed_point}`). -/
theorem dpValue_bellman_eq (s : AugState n) {lam : ℝ} (hlam : 0 ≤ lam) :
    dpValue ocp s lam = sInf ((fun u ↦ s.phi.1 * ocp.stageCost s.x u +
      lam * (if s.psi then 1 else 0) +
      ∫ d, dpValue ocp (augStep ocp s u d) lam ∂(ocp.distLaw : Measure _)) '' ocp.inputSet) := by
  simp_rw [← dpLimit_eq_dpValue ocp _ hlam]; exact dpLimit_bellman_eq ocp s hlam

/-- Optimality of `bellmanOptPolicy` for the inner problem (`\eqref{eq:primal_problem}`). -/
theorem bellmanOptPolicy_isOptimal (s : AugState n) {lam : ℝ} (hlam : 0 ≤ lam) :
    augCost ocp s (bellmanOptPolicy ocp lam hlam) +
      lam * augRisk ocp s (bellmanOptPolicy ocp lam hlam) = dpValue ocp s lam :=
  le_antisymm ((augCost_add_mul_augRisk_le_of_bellmanOptPolicy ocp s hlam).trans_eq
    (dpLimit_eq_dpValue ocp s hlam)) (dpValue_le_augCost_add_mul_augRisk ocp s hlam _)

/-- Global lower semicontinuity of $(s, \lambda) \mapsto J(s, \lambda)$ on
$\mathcal{S} \times \mathbb{R}_{\ge 0}$. -/
theorem lowerSemicontinuous_dpValue :
    LowerSemicontinuous (fun p : AugState n × Set.Ici (0 : ℝ) ↦ dpValue ocp p.1 p.2.1) := by
  have heq : (fun p : AugState n × Set.Ici (0 : ℝ) ↦ dpValue ocp p.1 p.2.1) =
      fun p ↦ dpLimit ocp p.1 p.2.1 := funext fun p ↦ (dpLimit_eq_dpValue ocp p.1 p.2.2).symm
  rw [heq]; exact lowerSemicontinuous_dpLimit ocp

end DPConvergence

/-! ### 4. Continuity of DP Iterations up to $h \le 2$ -/

section DPContinuity
variable {n m q : ℕ} (ocp : ChanceConstrainedOCP n m q) [IsDiscountedRiskOCP ocp]
  [IsContinuousOCP ocp] [IsBoundedStageCost ocp]

private lemma continuous_sInf_image_const_on {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
    {U : Set A} (hne : U.Nonempty) (hcomp : IsCompact U) {G : X → A → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Set.univ ×ˢ U)) :
    Continuous (fun x ↦ sInf (G x '' U)) := by
  have hΓ : MeasureTheory.IsContinuousCorrespondence (fun _ : X ↦ U) :=
    ⟨fun _ ↦ hne, fun _ ↦ hcomp,
      upperHemicontinuous_iff.mpr fun _ ↦ upperHemicontinuousAt_iff.mpr fun _ hsub ↦
        Eventually.of_forall fun _ ↦ hsub,
      lowerHemicontinuous_iff.mpr fun _ ↦ lowerHemicontinuousAt_iff.mpr fun _ _ hne' ↦
        Eventually.of_forall fun _ ↦ hne'⟩
  have hneg_on : ContinuousOn (Function.uncurry fun x a ↦ - G x a) {p : X × A | p.2 ∈ U} := by
    have hset : {p : X × A | p.2 ∈ U} = Set.univ ×ˢ U := by ext p; simp
    rw [hset]; exact hG.neg
  have hsup := MeasureTheory.continuous_correspondenceSup_of_continuousOn_graph hΓ
    (by rwa [SetValuedMap.graph_def])
  have heq : (fun x ↦ sInf (G x '' U)) =
      fun x ↦ - MeasureTheory.correspondenceSup (fun _ : X ↦ U) (fun y a ↦ - G y a) x := by
    ext x
    have himg : (fun a ↦ - G x a) '' U = - (G x '' U) := by
      ext y; simp only [mem_image, Set.mem_neg]
      exact ⟨by rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, (neg_neg _).symm⟩,
        by rintro ⟨a, ha, h⟩; exact ⟨a, ha, by rw [h, neg_neg]⟩⟩
    have hsup_eq : MeasureTheory.correspondenceSup (fun _ : X ↦ U) (fun y a ↦ - G y a) x =
        sSup (- (G x '' U)) := by
      rw [MeasureTheory.correspondenceSup_apply, himg]
    rw [Real.sInf_def, hsup_eq]
  rw [heq]; exact hsup.neg

omit [IsBoundedStageCost ocp] in
private lemma continuous_dpIter_one :
    Continuous (fun p : AugState n × Set.Ici (0 : ℝ) ↦ dpIter ocp 1 p.1 p.2.1) := by
  have heq : (fun p : AugState n × Set.Ici (0 : ℝ) ↦ dpIter ocp 1 p.1 p.2.1) =
      fun p ↦ sInf ((fun u ↦ p.1.phi.1 * ocp.stageCost p.1.x u +
        p.2.1 * (if p.1.psi then 1 else 0)) '' ocp.inputSet) := by
    ext p; simp [dpIter_succ]
  rw [heq]
  exact continuous_sInf_image_const_on (IsContinuousOCP.nonempty_inputSet (ocp := ocp))
    (IsContinuousOCP.isCompact_inputSet (ocp := ocp))
    (continuous_dpStageObj_base ocp).continuousOn

omit [IsBoundedStageCost ocp] in
private lemma ae_tendsto_augStep_of_not_frontier {x : EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin m)}
    (hfront : (ocp.distLaw : Measure (EuclideanSpace ℝ (Fin q)))
      {d | ocp.dynamics x u d ∈ frontier ocp.safeSet} = 0)
    {seq : ℕ → AugState n × EuclideanSpace ℝ (Fin m)} {s : AugState n} (hsx : s.x = x)
    (hlim : Tendsto seq atTop (nhds (s, u))) :
    ∀ᵐ d ∂(ocp.distLaw : Measure _),
      Tendsto (fun k ↦ augStep ocp (seq k).1 (seq k).2 d) atTop (nhds (augStep ocp s u d)) := by
  have hae : ∀ᵐ d ∂(ocp.distLaw : Measure _), ocp.dynamics s.x u d ∉ frontier ocp.safeSet := by
    rw [hsx]; exact ae_iff.mpr (by simpa using hfront)
  filter_upwards [hae] with d hd
  have hdyn : Tendsto (fun k ↦ ocp.dynamics (seq k).1.x (seq k).2 d) atTop
      (nhds (ocp.dynamics s.x u d)) :=
    ((IsContinuousOCP.continuous_dynamics (ocp := ocp)).comp
      (((continuous_augState_x n).comp continuous_fst).prodMk
        (continuous_snd.prodMk continuous_const))).tendsto (s, u) |>.comp hlim
  have hxi : ∀ᶠ k in atTop, (seq k).1.xi = s.xi :=
    (((continuous_augState_xi n).comp continuous_fst).tendsto (s, u) |>.comp hlim).eventually
      ((isOpen_discrete {s.xi}).mem_nhds rfl)
  have hdec : ∀ᶠ k in atTop, @decide (ocp.dynamics (seq k).1.x (seq k).2 d ∈ ocp.safeSet)
      (Classical.propDecidable _) =
      @decide (ocp.dynamics s.x u d ∈ ocp.safeSet) (Classical.propDecidable _) := by
    by_cases hmem : ocp.dynamics s.x u d ∈ ocp.safeSet
    · have hint : ocp.dynamics s.x u d ∈ interior ocp.safeSet := by
        rw [frontier, (IsContinuousOCP.isClosed_safeSet (ocp := ocp)).closure_eq,
          Set.mem_sdiff] at hd
        by_contra hni; exact hd ⟨hmem, hni⟩
      filter_upwards [hdyn.eventually (isOpen_interior.mem_nhds hint)] with k hk
      simp [hmem, interior_subset hk]
    · filter_upwards [hdyn.eventually
        ((IsContinuousOCP.isClosed_safeSet (ocp := ocp)).isOpen_compl.mem_nhds hmem)] with k hk
      simp [hmem, hk]
  have hphi : Tendsto (fun k ↦ gammaPhi ocp (seq k).1.phi) atTop (nhds (gammaPhi ocp s.phi)) :=
    ((continuous_gammaPhi ocp).comp ((continuous_augState_phi n).comp continuous_fst)).tendsto
      (s, u) |>.comp hlim
  have hprod : Tendsto (fun k ↦ augStateHomeomorphProd n (augStep ocp (seq k).1 (seq k).2 d))
      atTop (nhds (augStateHomeomorphProd n (augStep ocp s u d))) := by
    simp only [augStateHomeomorphProd_apply, augStep_x, augStep_xi, augStep_psi, augStep_phi]
    refine hdyn.prodMk_nhds (((tendsto_const_nhds (x := s.xi &&
        @decide (ocp.dynamics s.x u d ∈ ocp.safeSet) (Classical.propDecidable _))).congr'
        ?_).prodMk_nhds (((tendsto_const_nhds (x := s.xi &&
        !(@decide (ocp.dynamics s.x u d ∈ ocp.safeSet) (Classical.propDecidable _)))).congr'
        ?_).prodMk_nhds hphi))
    · filter_upwards [hxi, hdec] with k hk1 hk2; simp [hk1, hk2]
    · filter_upwards [hxi, hdec] with k hk1 hk2; simp [hk1, hk2]
  simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using
    ((augStateHomeomorphProd n).symm.continuous.tendsto _).comp hprod

private lemma continuousOn_dpStageObj_of_ae_tendsto {S : Set (AugState n)} {h : ℕ}
    (hae_val : ∀ (s : AugState n) (u : EuclideanSpace ℝ (Fin m)) (lam : ℝ),
      s ∈ S → u ∈ ocp.inputSet → 0 ≤ lam →
      ∀ (seq : ℕ → AugState n × EuclideanSpace ℝ (Fin m) × ℝ),
        (∀ k, (seq k).1 ∈ S) → (∀ k, (seq k).2.1 ∈ ocp.inputSet) → (∀ k, 0 ≤ (seq k).2.2) →
        Tendsto seq atTop (nhds (s, u, lam)) →
        ∀ᵐ d ∂(ocp.distLaw : Measure _),
          Tendsto (fun k ↦ dpIter ocp h (augStep ocp (seq k).1 (seq k).2.1 d) (seq k).2.2)
            atTop (nhds (dpIter ocp h (augStep ocp s u d) lam))) :
    ContinuousOn (fun p : AugState n × ℝ ↦ dpIter ocp (h + 1) p.1 p.2)
      (S ×ˢ Set.Ici (0 : ℝ)) := by
  let X := ↥(S ×ˢ Set.Ici (0 : ℝ))
  let G : X → EuclideanSpace ℝ (Fin m) → ℝ := fun p u ↦ dpStageObj ocp h p.1.1 u p.1.2
  have hG_cont : ContinuousOn (Function.uncurry G) (Set.univ ×ˢ ocp.inputSet) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
    intro seq lim hlim
    have hlim' : Tendsto (fun k ↦ (seq k).1) atTop (nhds lim.1) :=
      (continuous_subtype_val.tendsto lim).comp hlim
    have hbase : Tendsto (fun k ↦ (seq k).1.1.1.1.phi.1 *
        ocp.stageCost (seq k).1.1.1.1.x (seq k).1.2 +
        (seq k).1.1.1.2 * (if (seq k).1.1.1.1.psi then 1 else 0)) atTop
        (nhds (lim.1.1.1.1.phi.1 * ocp.stageCost lim.1.1.1.1.x lim.1.2 +
          lim.1.1.1.2 * (if lim.1.1.1.1.psi then 1 else 0))) := by
      have hcomp : Continuous (fun q : (AugState n × ℝ) × EuclideanSpace ℝ (Fin m) ↦
          q.1.1.phi.1 * ocp.stageCost q.1.1.x q.2 +
            q.1.2 * (if q.1.1.psi then 1 else 0)) :=
        (((continuous_subtype_val.comp ((continuous_augState_phi n).comp
          (continuous_fst.comp continuous_fst))).mul
          ((IsContinuousOCP.continuous_stageCost (ocp := ocp)).comp
            (((continuous_augState_x n).comp (continuous_fst.comp continuous_fst)).prodMk
              continuous_snd))).add
          ((continuous_snd.comp continuous_fst).mul
            ((continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
              ((continuous_augState_psi n).comp (continuous_fst.comp continuous_fst)))))
      exact (hcomp.tendsto (lim.1.1.1, lim.1.2)).comp
        (((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).tendsto lim.1 |>.comp
          hlim')
    have hlam_lim : Tendsto (fun k ↦ (seq k).1.1.1.2) atTop (nhds lim.1.1.1.2) :=
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).tendsto lim.1 |>.comp hlim'
    obtain ⟨B, hB⟩ := hlam_lim.isBoundedUnder_le
    rw [eventually_map] at hB
    have hae := hae_val lim.1.1.1.1 lim.1.2 lim.1.1.1.2 lim.1.1.2.1 lim.2.2 lim.1.1.2.2
      (fun k ↦ ((seq k).1.1.1.1, (seq k).1.2, (seq k).1.1.1.2))
      (fun k ↦ (seq k).1.1.2.1) (fun k ↦ (seq k).2.2) (fun k ↦ (seq k).1.1.2.2)
      (((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        (continuous_snd.prodMk (continuous_snd.comp (continuous_subtype_val.comp
          continuous_fst)))).tendsto lim.1 |>.comp hlim')
    have hint : Tendsto (fun k ↦ ∫ d, dpIter ocp h
        (augStep ocp (seq k).1.1.1.1 (seq k).1.2 d) (seq k).1.1.1.2 ∂(ocp.distLaw : Measure _))
        atTop (nhds (∫ d, dpIter ocp h (augStep ocp lim.1.1.1.1 lim.1.2 d) lim.1.1.1.2
          ∂(ocp.distLaw : Measure _))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ stageCostBound ocp / (1 - ocp.gamma) + 2 * max B 0) ?_ ?_
        (integrable_const _) hae
      · refine Eventually.of_forall fun k ↦ ?_
        have hm1 : Measurable (fun d ↦ augStep ocp (seq k).1.1.1.1 (seq k).1.2 d) :=
          (measurable_augStep ocp).comp
            (measurable_const.prodMk (measurable_const.prodMk measurable_id))
        have hm2 : Measurable (fun d ↦ dpIter ocp h
            (augStep ocp (seq k).1.1.1.1 (seq k).1.2 d) (seq k).1.1.1.2) :=
          ((lowerSemicontinuous_dpIter ocp h).measurable.comp
            (hm1.prodMk (measurable_const (a := (⟨(seq k).1.1.1.2, (seq k).1.1.2.2⟩ :
              Set.Ici (0 : ℝ))))))
        exact hm2.aestronglyMeasurable
      · filter_upwards [hB] with k hk
        refine ae_of_all _ fun d ↦ ?_
        rw [Real.norm_of_nonneg (dpIter_nonneg ocp h _ (seq k).1.1.2.2)]
        have h1 := dpIter_le_two_lam ocp h (augStep ocp (seq k).1.1.1.1 (seq k).1.2 d)
          (seq k).1.1.2.2
        have h2 : (seq k).1.1.1.2 ≤ max B 0 := le_trans hk (le_max_left B 0)
        linarith
    simp only [Set.domRestrict_apply, Function.uncurry, G, dpStageObj_apply]
    exact hbase.add hint
  have hcont_sub := continuous_sInf_image_const_on (IsContinuousOCP.nonempty_inputSet (ocp := ocp))
    (IsContinuousOCP.isCompact_inputSet (ocp := ocp)) hG_cont
  rw [continuousOn_iff_continuous_domRestrict]
  simp only [dpIter_succ_eq_sInf_dpStageObj]
  exact hcont_sub

/-- **Proposition 2 (repaired bound $h \le 2$)**: under Assumptions 1–3 (`ass:0_measure`),
$J_h$ is continuous on $\bar{\mathcal{S}} \times \mathbb{R}_{\ge 0}$ for every $h \le 2$. -/
theorem continuousOn_dpIter_le_two {barX : Set (EuclideanSpace ℝ (Fin n))}
    [BoundaryZeroMeasure ocp barX] {h : ℕ} (hh : h ≤ 2) :
    ContinuousOn (fun p : AugState n × ℝ ↦ dpIter ocp h p.1 p.2)
      (barAugStateSet barX ×ˢ Set.Ici (0 : ℝ)) := by
  have hh2 : h = 0 ∨ h = 1 ∨ h = 2 := by omega
  rcases hh2 with h0 | h1 | h2
  · rw [h0]; simpa using continuousOn_const
  · rw [h1, continuousOn_iff_continuous_domRestrict]
    have hmap : Continuous (fun q : ↥(barAugStateSet barX ×ˢ Set.Ici (0 : ℝ)) ↦
        (q.1.1, (⟨q.1.2, q.2.2⟩ : Set.Ici (0 : ℝ)))) :=
      ((continuous_fst.comp continuous_subtype_val).prodMk
        (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _))
    exact (continuous_dpIter_one ocp).comp hmap
  · have h2' : h = 1 + 1 := h2
    rw [h2']
    refine continuousOn_dpStageObj_of_ae_tendsto ocp fun
        s u lam hs hu hlam seq _ _ hseq_lam hlim ↦ ?_
    have hfront := BoundaryZeroMeasure.boundary_zero (ocp := ocp) (barX := barX) s.x
      ((mem_barAugStateSet_iff barX s).mp hs) u hu
    have hlim_su : Tendsto (fun k ↦ ((seq k).1, (seq k).2.1)) atTop (nhds (s, u)) :=
      ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto _).comp hlim
    have hlim_lam : Tendsto (fun k ↦ (seq k).2.2) atTop (nhds lam) :=
      ((continuous_snd.comp continuous_snd).tendsto _).comp hlim
    filter_upwards [ae_tendsto_augStep_of_not_frontier ocp hfront rfl hlim_su] with d hd
    have hc := (continuous_dpIter_one ocp).continuousAt
      (x := (augStep ocp s u d, ⟨lam, Set.mem_Ici.mpr hlam⟩))
    have ht : Tendsto (fun k ↦ (augStep ocp (seq k).1 (seq k).2.1 d,
        (⟨(seq k).2.2, Set.mem_Ici.mpr (hseq_lam k)⟩ : Set.Ici (0 : ℝ)))) atTop
        (nhds (augStep ocp s u d, ⟨lam, Set.mem_Ici.mpr hlam⟩)) :=
      hd.prodMk_nhds (tendsto_subtype_rng.mpr hlim_lam)
    change Tendsto ((fun p : AugState n × Set.Ici (0 : ℝ) ↦ dpIter ocp 1 p.1 p.2.1) ∘
      fun k ↦ (augStep ocp (seq k).1 (seq k).2.1 d,
        (⟨(seq k).2.2, Set.mem_Ici.mpr (hseq_lam k)⟩ : Set.Ici (0 : ℝ)))) atTop
      (nhds (dpIter ocp 1 (augStep ocp s u d) lam))
    exact (hc.tendsto).comp ht

omit [IsBoundedStageCost ocp] in
/-- When $\xi = \mathrm{false}$, the binary indicators remain $\mathrm{false}$ forever, so for
every $h \ge 1$,
$J_h((x, \mathrm{false}, \psi, \phi), \lambda) = J_h((x, \mathrm{false}, \mathrm{false}, \phi), 0)
+ \lambda \mathbf{1}_{\psi}$. -/
theorem dpIter_of_xi_false (h : ℕ) {s : AugState n} (hxi : s.xi = false) (lam : ℝ) :
    dpIter ocp (h + 1) s lam =
      dpIter ocp (h + 1) ⟨s.x, false, false, s.phi⟩ 0 + lam * (if s.psi then 1 else 0) := by
  induction h generalizing s with
  | zero =>
    rw [dpIter_succ, dpIter_succ]
    let c : ℝ := lam * (if s.psi then 1 else 0)
    let f₀ : EuclideanSpace ℝ (Fin m) → ℝ := fun u ↦
      s.phi.1 * ocp.stageCost s.x u + 0 * (if (false : Bool) then 1 else 0) +
        ∫ d, dpIter ocp 0 (augStep ocp ⟨s.x, false, false, s.phi⟩ u d) 0
          ∂(ocp.distLaw : Measure _)
    have himg : ((fun u ↦ s.phi.1 * ocp.stageCost s.x u + lam * (if s.psi then 1 else 0) +
        ∫ d, dpIter ocp 0 (augStep ocp s u d) lam ∂(ocp.distLaw : Measure _)) '' ocp.inputSet) =
        (fun y ↦ y + c) '' (f₀ '' ocp.inputSet) := by
      ext y; simp only [mem_image, dpIter_zero, integral_zero, f₀, c]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨_, ⟨u, hu, rfl⟩, by ring⟩
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, by ring⟩
    have hbdd : BddBelow (f₀ '' ocp.inputSet) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨u, _, rfl⟩
      simp only [f₀, dpIter_zero, integral_zero, Bool.false_eq_true, ↓reduceIte, mul_zero,
        add_zero]
      exact mul_nonneg s.phi.2.1 (IsDiscountedRiskOCP.stageCost_nonneg (ocp := ocp) s.x u)
    have hne : (f₀ '' ocp.inputSet).Nonempty :=
      (IsContinuousOCP.nonempty_inputSet (ocp := ocp)).image f₀
    rw [himg]
    change sInf (⇑(OrderIso.addRight c) '' (f₀ '' ocp.inputSet)) = _
    rw [← (OrderIso.addRight c).map_csInf' hne hbdd]
    rfl
  | succ h' ih =>
    rw [dpIter_succ, dpIter_succ]
    have hstep_eq : ∀ u d,
        dpIter ocp (h' + 1) (augStep ocp s u d) lam =
          dpIter ocp (h' + 1) (augStep ocp ⟨s.x, false, false, s.phi⟩ u d) 0 := fun u d ↦ by
      have hxi1 : (augStep ocp s u d).xi = false := by simp [hxi]
      have hpsi1 : (augStep ocp s u d).psi = false := by simp [hxi]
      rw [ih hxi1, hpsi1]
      have hst : (⟨(augStep ocp s u d).x, false, false, (augStep ocp s u d).phi⟩ :
          AugState n) = augStep ocp ⟨s.x, false, false, s.phi⟩ u d := by
        ext <;> simp
      rw [hst]
      simp
    simp_rw [hstep_eq]
    let c : ℝ := lam * (if s.psi then 1 else 0)
    let f₀ : EuclideanSpace ℝ (Fin m) → ℝ := fun u ↦
      s.phi.1 * ocp.stageCost s.x u + 0 * (if (false : Bool) then 1 else 0) +
        ∫ d, dpIter ocp (h' + 1) (augStep ocp ⟨s.x, false, false, s.phi⟩ u d) 0
          ∂(ocp.distLaw : Measure _)
    have himg : ((fun u ↦ s.phi.1 * ocp.stageCost s.x u + lam * (if s.psi then 1 else 0) +
        ∫ d, dpIter ocp (h' + 1) (augStep ocp ⟨s.x, false, false, s.phi⟩ u d) 0
          ∂(ocp.distLaw : Measure _)) '' ocp.inputSet) =
        (fun y ↦ y + c) '' (f₀ '' ocp.inputSet) := by
      ext y; simp only [mem_image, f₀, c]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨_, ⟨u, hu, rfl⟩, by ring⟩
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, by ring⟩
    have hbdd : BddBelow (f₀ '' ocp.inputSet) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨u, _, rfl⟩
      dsimp only [f₀]
      have h1 := mul_nonneg s.phi.2.1 (IsDiscountedRiskOCP.stageCost_nonneg (ocp := ocp) s.x u)
      have h2 : 0 ≤ ∫ d, dpIter ocp (h' + 1) (augStep ocp ⟨s.x, false, false, s.phi⟩ u d) 0
          ∂(ocp.distLaw : Measure _) :=
        integral_nonneg fun d ↦ dpIter_nonneg ocp (h' + 1) _ le_rfl
      linarith
    have hne : (f₀ '' ocp.inputSet).Nonempty :=
      (IsContinuousOCP.nonempty_inputSet (ocp := ocp)).image f₀
    rw [himg]
    change sInf (⇑(OrderIso.addRight c) '' (f₀ '' ocp.inputSet)) = _
    rw [← (OrderIso.addRight c).map_csInf' hne hbdd]
    rfl

/-- Global continuity of $(x, \phi) \mapsto J_h((x, \mathrm{false}, \mathrm{false}, \phi), 0)$
(post-violation unconstrained DP value). -/
theorem continuous_dpIter_xi_false (h : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × Set.Icc (0 : ℝ) 1 ↦
      dpIter ocp h ⟨p.1, false, false, p.2⟩ 0) := by
  induction h with
  | zero => simp only [dpIter_zero]; exact continuous_const
  | succ h' ih =>
    have heq : (fun p : EuclideanSpace ℝ (Fin n) × Set.Icc (0 : ℝ) 1 ↦
        dpIter ocp (h' + 1) ⟨p.1, false, false, p.2⟩ 0) =
        fun p ↦ sInf ((fun u ↦ p.2.1 * ocp.stageCost p.1 u +
          ∫ d, dpIter ocp h' ⟨ocp.dynamics p.1 u d, false, false, gammaPhi ocp p.2⟩ 0
            ∂(ocp.distLaw : Measure _)) '' ocp.inputSet) := by
      ext p; rw [dpIter_succ]; congr 1; ext y; simp only [mem_image]
      refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
      have hst : ∀ d, augStep ocp ⟨p.1, false, false, p.2⟩ u d =
          ⟨ocp.dynamics p.1 u d, false, false, gammaPhi ocp p.2⟩ := fun d ↦ by
        ext <;> simp
      simp [hst]
    rw [heq]
    refine continuous_sInf_image_const_on (IsContinuousOCP.nonempty_inputSet (ocp := ocp))
      (IsContinuousOCP.isCompact_inputSet (ocp := ocp)) ?_
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
    intro seq lim hlim
    have hlim1 : Tendsto (fun k ↦ (seq k).1.1.1) atTop (nhds lim.1.1.1) :=
      ((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).tendsto lim).comp hlim
    have hlim2 : Tendsto (fun k ↦ (seq k).1.1.2) atTop (nhds lim.1.1.2) :=
      ((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).tendsto lim).comp hlim
    have hlim_u : Tendsto (fun k ↦ (seq k).1.2) atTop (nhds lim.1.2) :=
      ((continuous_snd.comp continuous_subtype_val).tendsto lim).comp hlim
    have hcost : Tendsto (fun k ↦ ocp.stageCost (seq k).1.1.1 (seq k).1.2) atTop
        (nhds (ocp.stageCost lim.1.1.1 lim.1.2)) :=
      ((IsContinuousOCP.continuous_stageCost (ocp := ocp)).tendsto (lim.1.1.1, lim.1.2)).comp
        (hlim1.prodMk_nhds hlim_u)
    have hbase : Tendsto (fun k ↦ (seq k).1.1.2.1 * ocp.stageCost (seq k).1.1.1 (seq k).1.2) atTop
        (nhds (lim.1.1.2.1 * ocp.stageCost lim.1.1.1 lim.1.2)) :=
      (((continuous_subtype_val.tendsto lim.1.1.2).comp hlim2)).mul hcost
    have hint : Tendsto (fun k ↦ ∫ d,
        dpIter ocp h' ⟨ocp.dynamics (seq k).1.1.1 (seq k).1.2 d, false, false,
          gammaPhi ocp (seq k).1.1.2⟩ 0 ∂(ocp.distLaw : Measure _))
        atTop (nhds (∫ d, dpIter ocp h' ⟨ocp.dynamics lim.1.1.1 lim.1.2 d, false, false,
          gammaPhi ocp lim.1.1.2⟩ 0 ∂(ocp.distLaw : Measure _))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ stageCostBound ocp / (1 - ocp.gamma)) ?_ ?_ (integrable_const _) ?_
      · refine Eventually.of_forall fun k ↦ ?_
        have hc : Continuous (fun d ↦ dpIter ocp h' ⟨ocp.dynamics (seq k).1.1.1 (seq k).1.2 d,
            false, false, gammaPhi ocp (seq k).1.1.2⟩ 0) :=
          ih.comp (((IsContinuousOCP.continuous_dynamics (ocp := ocp)).comp
            (continuous_const.prodMk (continuous_const.prodMk continuous_id))).prodMk
            continuous_const)
        exact hc.aestronglyMeasurable
      · refine Eventually.of_forall fun k ↦ ae_of_all _ fun d ↦ ?_
        rw [Real.norm_of_nonneg (dpIter_nonneg ocp h' _ le_rfl)]
        simpa using dpIter_le_one_lam ocp h'
          (s := ⟨ocp.dynamics (seq k).1.1.1 (seq k).1.2 d, false, false,
            gammaPhi ocp (seq k).1.1.2⟩) (by simp) le_rfl
      · refine ae_of_all _ fun d ↦ ?_
        have hd_lim : Tendsto (fun k ↦ (ocp.dynamics (seq k).1.1.1 (seq k).1.2 d,
            gammaPhi ocp (seq k).1.1.2)) atTop
            (nhds (ocp.dynamics lim.1.1.1 lim.1.2 d, gammaPhi ocp lim.1.1.2)) := by
          simpa only [Function.comp_apply] using
            (((IsContinuousOCP.continuous_dynamics (ocp := ocp)).tendsto
                (lim.1.1.1, lim.1.2, d)).comp
              (hlim1.prodMk_nhds (hlim_u.prodMk_nhds tendsto_const_nhds))).prodMk_nhds
              (((continuous_gammaPhi ocp).tendsto lim.1.1.2).comp hlim2)
        exact (ih.tendsto _).comp hd_lim
    simp only [Set.domRestrict_apply, Function.uncurry]
    exact hbase.add hint

end DPContinuity

end Papers.arxiv_2608_01151
