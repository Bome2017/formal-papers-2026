module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ege C. Kaya, Aliasghar Pourghani, Mahsa
   Ghasemi, Vijay Gupta, Abolfazl Hashemi, "Learning to Control Coupled-Dynamics Environments
   with Joint Markov Decision Processes", arXiv:2608.22765 (v1),
   https://arxiv.org/abs/2608.22765. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22765.DistributionalControl

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Greedy Distributional Bellman Optimality and Moment Convergence

Formalization of Section 5.2 of `arXiv:2608.22765v1`, defining the greedy distributional Bellman
optimality operator $\mathcal{T}_G \eta = \mathcal{T}^{G(\eta)} \eta$, Condition 1, Theorem 1,
and Corollary 1.

## Main declarations

- `MDP.HasUniqueOptimalPolicy`: Condition 1, requiring a unique risk-neutral optimal action
  $\pi^*(s)$ at
  every state.
- `Papers.arxiv_2608_22765.JMDP.familyActionValue`: candidate action-value table
  $Q_\eta(s, a) = \mathbb{E}_{Z \sim \eta_{s, a}}[Z]$.
- `Papers.arxiv_2608_22765.JMDP.greedyPolicyOfFamily`,
  `Papers.arxiv_2608_22765.JMDP.greedyConfigBellmanOp`: greedy tie-breaking policy $G(\eta)$
  and greedy distributional optimality operator $\mathcal{T}_G$.
- `JMDP.tendsto_greedyConfigBellmanOp`: Theorem 1, proving $D_p(\eta_k,
  \eta^{\pi^*}_{\mathcal{H}}) \to 0$.
- `JMDP.tendsto_moments_of_unique_opt`: Corollary 1, proving uniform convergence of coordinate
  means and pairwise second
  moments when $p = 2$.

## Source correspondence

Corresponds to `tmlr.tex` (`arXiv:2608.22765v1`, Section 5.2):
- `\label{cond:unique-opt}` (`tmlr.tex:231-236`): `MDP.HasUniqueOptimalPolicy`.
- `\label{thm:unique-opt}` (`tmlr.tex:237-257`): `JMDP.tendsto_greedyConfigBellmanOp`.
- `\label{cor:moment2}` (`tmlr.tex:259-281`): `JMDP.tendsto_moments_of_unique_opt`.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory

namespace Papers.arxiv_2608_22765

/-! ### Condition 1: Unique Risk-Neutral Optimal Policy -/

namespace MDP

section UniqueOptimal

variable {S A : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [MeasurableSpace A] [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]

/-- Condition 1 (`\label{cond:unique-opt}`, `tmlr.tex:231-236`): Unique risk-neutral optimal
policy. The induced marginal MDP has a unique optimal action $\pi^*(s)$ at every state $s$. -/
@[expose] def HasUniqueOptimalPolicy (M : MDP S A) : Prop :=
  ∃ πStar : S → A, ∀ s : S, ∀ a : A, a ≠ πStar s → M.qOpt (s, a) < M.qOpt (s, πStar s)

/-- Under Condition 1, the unique optimal policy $\pi^*$ is an optimal selector. -/
lemma isOptimalSelector_of_uniqueOptimalPolicy {M : MDP S A} {πStar : S → A}
    (hπ : ∀ s : S, ∀ a : A, a ≠ πStar s → M.qOpt (s, a) < M.qOpt (s, πStar s)) :
    M.IsOptimalSelector πStar := by
  intro s b
  by_cases hba : b = πStar s
  · subst hba; exact le_rfl
  · exact le_of_lt (hπ s b hba)

/-- Under Condition 1, every optimal selector equals the unique optimal policy $\pi^*$. -/
lemma eq_of_isOptimalSelector_of_uniqueOptimalPolicy {M : MDP S A} {πStar σ : S → A}
    (hπ : ∀ s : S, ∀ a : A, a ≠ πStar s → M.qOpt (s, a) < M.qOpt (s, πStar s))
    (hσ : M.IsOptimalSelector σ) :
    σ = πStar := by
  ext s
  by_contra hne
  have hlt := hπ s (σ s) hne
  have hge := hσ s (πStar s)
  linarith

end UniqueOptimal

end MDP

/-! ### Greedy Distributional Control and Convergence (Theorem 1 & Corollary 1) -/

namespace JMDP

section GreedyControl

variable {S A : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [MeasurableSpace A] [DiscreteMeasurableSpace A] [Fintype S] [Nonempty S]
  [Fintype A] [Nonempty A]

/-- Candidate action-value table $Q_\eta(s, a) = \mathbb{E}_{Z \sim \eta_{s, a}}[Z]$
(`tmlr.tex:224`). -/
def familyActionValue {p : ℝ≥0∞}
    (η : MarginalConsistentFamily S A p) (sa : S × A) : ℝ :=
  ∫ z : Fin (Fintype.card A) → ℝ, z ((actionEnum A).symm sa.2)
    ∂((η.1 (stateConfig S A sa.1) : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
      Measure (Fin (Fintype.card A) → ℝ))

omit [MeasurableSpace A] [DiscreteMeasurableSpace A] [Nonempty A] in
private lemma integrable_coord_wasserstein {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (μ : TauCeti.WassersteinSpace p (Fin (Fintype.card A) → ℝ)) (i : Fin (Fintype.card A)) :
    Integrable (fun z : Fin (Fintype.card A) → ℝ ↦ z i)
      ((μ : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
        Measure (Fin (Fintype.card A) → ℝ)) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hmem_p : MemLp (fun z : Fin (Fintype.card A) → ℝ ↦ edist 0 z) p
      ((μ : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
        Measure (Fin (Fintype.card A) → ℝ)) :=
    (TauCeti.hasFiniteMoment_iff_memLp_edist (x := 0)
      measurable_edist_right.aestronglyMeasurable).mp μ.hasFiniteMoment
  have hmem_1 : MemLp (fun z : Fin (Fintype.card A) → ℝ ↦ edist 0 z) 1
      ((μ : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
        Measure (Fin (Fintype.card A) → ℝ)) :=
    hmem_p.mono_exponent hp1
  have hcoord_1 : MemLp (fun z : Fin (Fintype.card A) → ℝ ↦ z i) 1
      ((μ : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
        Measure (Fin (Fintype.card A) → ℝ)) := by
    refine lt_of_le_of_lt
      (eLpNorm_mono_eNorm (continuous_apply i).aestronglyMeasurable fun z ↦ ?_) hmem_1
    rw [Real.eNorm_eq_ofReal_abs, edist_dist, dist_zero_left]
    exact ENNReal.ofReal_le_ofReal (norm_le_pi_norm z i)
  exact memLp_one_iff_integrable.mp hcoord_1

omit [Nonempty A] in
/-- The action-value functional $Q_{\mathcal{T}^\pi \eta}$ equals the expected policy backup
$T^\pi Q_\eta$ (`tmlr.tex:247`). -/
lemma familyActionValue_configBellmanOp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (J : JMDP S A) (π : S → A) (η : MarginalConsistentFamily S A p) :
    familyActionValue (J.configBellmanOp hp π η) =
      J.toMDP.policyQOp π (familyActionValue η) := by
  ext sa
  let i := (actionEnum A).symm sa.2
  have hi_act : actionEnum A i = sa.2 := (actionEnum A).apply_symm_apply sa.2
  rw [familyActionValue, MDP.policyQOp_def, MDP.meanReward_def, toMDP_kernel_coe]
  have hcoe_out : (((J.configBellmanOp hp π η).1 (stateConfig S A sa.1) :
      ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
      Measure (Fin (Fintype.card A) → ℝ)) =
      J.configBellmanMeasure π η.1 (stateConfig S A sa.1) :=
    J.configBellmanOp_coe hp π η (stateConfig S A sa.1)
  have hint_fn : Integrable (fun z : Fin (Fintype.card A) → ℝ ↦ z i)
      (J.configBellmanMeasure π η.1 (stateConfig S A sa.1)) := by
    rw [← hcoe_out]
    exact integrable_coord_wasserstein ((J.configBellmanOp hp π η).1 (stateConfig S A sa.1)) i
  rw [hcoe_out, JMDP.configBellmanMeasure_def]
  rw [JMDP.configBellmanMeasure_def] at hint_fn
  rw [Measure.integral_bind (J.aemeasurable_configBellmanKernel π η.1 (stateConfig S A sa.1))
    hint_fn]
  have hinner : ∀ ω : S → (A → Set.Icc (0 : ℝ) 1 × S),
      ∫ z : Fin (Fintype.card A) → ℝ, z i
        ∂(((η.1 (JMDP.succConfig π (stateConfig S A sa.1) ω) :
          ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
          Measure (Fin (Fintype.card A) → ℝ)).map
          (JMDP.affineReturnMap J.discount (stateConfig S A sa.1) ω)) =
      ((ω sa.1 sa.2).1 : ℝ) +
        J.discount * familyActionValue η ((ω sa.1 sa.2).2, π (ω sa.1 sa.2).2) := by
    intro ω
    let c := JMDP.succConfig π (stateConfig S A sa.1) ω
    have haff_meas : Measurable (JMDP.affineReturnMap J.discount (stateConfig S A sa.1) ω) :=
      Measurable.of_eval fun k ↦
        measurable_const.add (measurable_const.mul (measurable_pi_apply k))
    rw [integral_map haff_meas.aemeasurable (continuous_apply i).aestronglyMeasurable]
    have hpoint : ∀ z : Fin (Fintype.card A) → ℝ,
        JMDP.affineReturnMap J.discount (stateConfig S A sa.1) ω z i =
          ((ω sa.1 sa.2).1 : ℝ) + J.discount * z i := by
      intro z; simp [hi_act]
    simp_rw [hpoint]
    rw [integral_add (integrable_const _)
      ((integrable_coord_wasserstein (η.1 c) i).const_mul J.discount)]
    rw [integral_const, probReal_univ, one_smul, integral_const_mul]
    congr 2
    have hci : c i = ((ω sa.1 sa.2).2, π (ω sa.1 sa.2).2) := by
      simp [c, hi_act]
    let j := (actionEnum A).symm (π (ω sa.1 sa.2).2)
    have hhj : stateConfig S A (ω sa.1 sa.2).2 j = ((ω sa.1 sa.2).2, π (ω sa.1 sa.2).2) := by
      simp [j]
    have hmarg : (((η.1 c : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
          Measure (Fin (Fintype.card A) → ℝ)).map (fun x ↦ x i)) =
        (((η.1 (stateConfig S A (ω sa.1 sa.2).2) : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
          Measure (Fin (Fintype.card A) → ℝ)).map (fun x ↦ x j)) :=
      η.2 c (stateConfig S A (ω sa.1 sa.2).2) i j (hci.trans hhj.symm)
    rw [familyActionValue]
    have hl : ∫ z : Fin (Fintype.card A) → ℝ, z i
          ∂((η.1 c : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
            Measure (Fin (Fintype.card A) → ℝ)) =
        ∫ u : ℝ, u
          ∂(((η.1 c : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
            Measure (Fin (Fintype.card A) → ℝ)).map
              (fun z : Fin (Fintype.card A) → ℝ ↦ z i)) :=
      (integral_map
        (measurable_pi_apply (X := fun _ : Fin (Fintype.card A) ↦ ℝ) i).aemeasurable
        (measurable_id (α := ℝ)).aestronglyMeasurable).symm
    have hr : ∫ z : Fin (Fintype.card A) → ℝ, z j
          ∂((η.1 (stateConfig S A (ω sa.1 sa.2).2) :
            ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
            Measure (Fin (Fintype.card A) → ℝ)) =
        ∫ u : ℝ, u
          ∂(((η.1 (stateConfig S A (ω sa.1 sa.2).2) :
            ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
            Measure (Fin (Fintype.card A) → ℝ)).map
              (fun z : Fin (Fintype.card A) → ℝ ↦ z j)) :=
      (integral_map
        (measurable_pi_apply (X := fun _ : Fin (Fintype.card A) ↦ ℝ) j).aemeasurable
        (measurable_id (α := ℝ)).aestronglyMeasurable).symm
    rw [hl, hr, hmarg]
  simp_rw [hinner]
  have hpi_eval : (J.tableProductMeasure.map (fun ω : S → (A → Set.Icc (0 : ℝ) 1 × S) ↦ ω sa.1)) =
      (J.jointKernel sa.1 : Measure (A → Set.Icc (0 : ℝ) 1 × S)) := by
    rw [JMDP.tableProductMeasure_def]
    exact (measurePreserving_eval
      (fun s : S ↦ (J.jointKernel s : Measure (A → Set.Icc (0 : ℝ) 1 × S))) sa.1).map_eq
  have hf_meas : Measurable (fun x : Set.Icc (0 : ℝ) 1 × S ↦
      (x.1 : ℝ) + J.discount * familyActionValue η (x.2, π x.2)) :=
    (measurable_subtype_coe.comp measurable_fst).add
      (measurable_const.mul
        ((measurable_of_countable (fun s' ↦ familyActionValue η (s', π s'))).comp measurable_snd))
  have hpush : ∫ ω, (((ω sa.1 sa.2).1 : ℝ) +
      J.discount * familyActionValue η ((ω sa.1 sa.2).2, π (ω sa.1 sa.2).2))
      ∂J.tableProductMeasure =
      ∫ x : Set.Icc (0 : ℝ) 1 × S,
        ((x.1 : ℝ) + J.discount * familyActionValue η (x.2, π x.2))
        ∂((J.jointKernel sa.1 : Measure (A → Set.Icc (0 : ℝ) 1 × S)).map (fun w ↦ w sa.2)) := by
    rw [← hpi_eval,
      Measure.map_map (measurable_pi_apply sa.2) (measurable_pi_apply sa.1),
      integral_map ((measurable_pi_apply sa.2).comp (measurable_pi_apply sa.1)).aemeasurable
        hf_meas.aestronglyMeasurable]
    rfl
  have hint_rew : Integrable (fun x : Set.Icc (0 : ℝ) 1 × S ↦ (x.1 : ℝ))
      ((J.jointKernel sa.1 : Measure (A → Set.Icc (0 : ℝ) 1 × S)).map (fun w ↦ w sa.2)) :=
    J.toMDP.integrable_of_bounded sa.1 sa.2 (measurable_subtype_coe.comp measurable_fst) 1
      fun x ↦ by rw [Real.norm_of_nonneg x.1.2.1]; exact x.1.2.2
  have hint_val : Integrable (fun x : Set.Icc (0 : ℝ) 1 × S ↦ familyActionValue η (x.2, π x.2))
      ((J.jointKernel sa.1 : Measure (A → Set.Icc (0 : ℝ) 1 × S)).map (fun w ↦ w sa.2)) :=
    J.toMDP.integrable_comp_snd sa.1 sa.2 (fun s' ↦ familyActionValue η (s', π s'))
  rw [hpush, integral_add hint_rew (hint_val.const_mul J.discount), integral_const_mul]
  rfl

omit [Nonempty A] in
/-- For the fixed-policy family $\eta^\pi_{\mathcal{H}}$, $Q_{\eta^\pi_{\mathcal{H}}} = Q^\pi$
(`tmlr.tex:226`). -/
lemma familyActionValue_fixedPolicyFamily {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (J : JMDP S A) (π : S → A) :
    familyActionValue (J.fixedPolicyFamily hp π) = J.toMDP.policyQVal π := by
  refine J.toMDP.policyQVal_unique π ?_
  rw [← J.familyActionValue_configBellmanOp hp π (J.fixedPolicyFamily hp π),
    J.configBellmanOp_fixedPolicyFamily hp π]

/-- Deterministic greedy tie-breaking selector
$G(\eta)(s) \in \arg\max_{a \in \mathcal{A}} Q_\eta(s, a)$ (`tmlr.tex:228`). -/
def greedyPolicyOfFamily {p : ℝ≥0∞}
    (η : MarginalConsistentFamily S A p) (s : S) : A :=
  Classical.choose
    (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a : A ↦ familyActionValue η (s, a)))

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace A]
  [DiscreteMeasurableSpace A] [Fintype S] [Nonempty S] in
/-- `greedyPolicyOfFamily η` selects a maximizer of $Q_\eta(s, \cdot)$ at every state
(`tmlr.tex:228`). -/
lemma greedyPolicyOfFamily_spec {p : ℝ≥0∞}
    (η : MarginalConsistentFamily S A p) (s : S) (b : A) :
    familyActionValue η (s, b) ≤ familyActionValue η (s, greedyPolicyOfFamily η s) := by
  have h := (Classical.choose_spec
    (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a : A ↦ familyActionValue η (s, a)))).2
  dsimp only [greedyPolicyOfFamily]
  rw [← h]
  exact Finset.le_sup' (fun a : A ↦ familyActionValue η (s, a)) (Finset.mem_univ b)

/-- Greedy distributional Bellman optimality operator
$\mathcal{T}_G \eta := \mathcal{T}^{G(\eta)} \eta$ (`tmlr.tex:230`). -/
def greedyConfigBellmanOp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (J : JMDP S A)
    (η : MarginalConsistentFamily S A p) : MarginalConsistentFamily S A p :=
  J.configBellmanOp hp (greedyPolicyOfFamily η) η

/-- Applying $\mathcal{T}_G$ advances the candidate action-value table by one expected Bellman
optimality step: $Q_{\mathcal{T}_G \eta} = T Q_\eta$ (`tmlr.tex:247`). -/
lemma familyActionValue_greedyConfigBellmanOp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (J : JMDP S A) (η : MarginalConsistentFamily S A p) :
    familyActionValue (J.greedyConfigBellmanOp hp η) =
      J.toMDP.bellmanQOp (familyActionValue η) := by
  rw [greedyConfigBellmanOp, J.familyActionValue_configBellmanOp hp (greedyPolicyOfFamily η) η]
  ext sa
  rw [MDP.policyQOp_def, MDP.bellmanQOp_def]
  congr 2
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  refine le_antisymm
    (Finset.le_sup' (fun b ↦ familyActionValue η (x.2, b))
      (Finset.mem_univ (greedyPolicyOfFamily η x.2)))
    (by rw [Finset.sup'_le_iff]; intro b _; exact greedyPolicyOfFamily_spec η x.2 b)

/-- Theorem 1 (`\label{thm:unique-opt}`, `tmlr.tex:237-257`):
Under Condition 1 (`HasUniqueOptimalPolicy`), for any $p \ge 1$ (`1 ≤ p < ∞`) and any
$\eta_0 \in \mathcal{E}_p$, the greedy iterates $\eta_{k+1} = \mathcal{T}_G \eta_k$ converge in
$D_p$ to $\eta^{\pi^*}_{\mathcal{H}}$, and in particular
$W_p(\eta_k(h_s), \eta^{\pi^*}_{\mathcal{H}}(h_s)) \to 0$ for every state $s \in \mathcal{S}$. -/
theorem tendsto_greedyConfigBellmanOp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (J : JMDP S A) (huniq : J.toMDP.HasUniqueOptimalPolicy)
    (η₀ : MarginalConsistentFamily S A p) :
    ∃ πStar : S → A,
      (∀ s : S, ∀ a : A, a ≠ πStar s →
        J.toMDP.qOpt (s, a) < J.toMDP.qOpt (s, πStar s)) ∧
      let η : ℕ → MarginalConsistentFamily S A p := fun k ↦ (J.greedyConfigBellmanOp hp)^[k] η₀
      Filter.Tendsto η Filter.atTop (nhds (J.fixedPolicyFamily hp πStar)) ∧
        ∀ s : S, Filter.Tendsto (fun k ↦ (η k).1 (stateConfig S A s))
          Filter.atTop (nhds ((J.fixedPolicyFamily hp πStar).1 (stateConfig S A s))) := by
  obtain ⟨πStar, hπStar⟩ := huniq
  refine ⟨πStar, hπStar, ?_⟩
  dsimp only
  set η : ℕ → MarginalConsistentFamily S A p := fun k ↦ (J.greedyConfigBellmanOp hp)^[k] η₀
  set q₀ : S × A → ℝ := familyActionValue η₀
  have hq_iter : ∀ k : ℕ, familyActionValue (η k) = J.toMDP.bellmanQOp^[k] q₀ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show η (k + 1) = J.greedyConfigBellmanOp hp (η k) from
        Function.iterate_succ_apply' _ k η₀,
        Function.iterate_succ_apply',
        J.familyActionValue_greedyConfigBellmanOp hp (η k), ih]
  have hstab : ∃ K : ℕ, ∀ k : ℕ, K ≤ k → greedyPolicyOfFamily (η k) = πStar := by
    classical
    let subSet : Finset (S × A) :=
      Finset.univ.filter (fun sa : S × A ↦ sa.2 ≠ πStar sa.1)
    by_cases hsub : subSet.Nonempty
    · let gap : S × A → ℝ := fun sa ↦ J.toMDP.qOpt (sa.1, πStar sa.1) - J.toMDP.qOpt sa
      have hgap_pos : ∀ sa ∈ subSet, 0 < gap sa := by
        intro sa hsa
        have hne : sa.2 ≠ πStar sa.1 := by simpa [subSet] using hsa
        dsimp [gap]
        linarith [hπStar sa.1 sa.2 hne]
      let Δ : ℝ := subSet.inf' hsub gap
      have hΔ_pos : 0 < Δ := (Finset.lt_inf'_iff hsub).mpr hgap_pos
      have hqlim : Filter.Tendsto (fun k ↦ dist (J.toMDP.bellmanQOp^[k] q₀) J.toMDP.qOpt)
          Filter.atTop (nhds 0) :=
        tendsto_iff_dist_tendsto_zero.mp (J.toMDP.tendsto_bellmanQOp_iterate q₀)
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hqlim (Δ / 2) (half_pos hΔ_pos)
      refine ⟨K, fun k hk ↦ ?_⟩
      ext s
      by_contra hne
      have hmem : (s, greedyPolicyOfFamily (η k) s) ∈ subSet := by simp [subSet, hne]
      have hΔ_le : Δ ≤ gap (s, greedyPolicyOfFamily (η k) s) := Finset.inf'_le gap hmem
      have hdist_lt : dist (familyActionValue (η k)) J.toMDP.qOpt < Δ / 2 := by
        rw [hq_iter k]
        have hk' := hK k hk
        rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hk'
        exact hk'
      have h1 : |familyActionValue (η k) (s, πStar s) - J.toMDP.qOpt (s, πStar s)| ≤
          dist (familyActionValue (η k)) J.toMDP.qOpt := by
        rw [← Real.dist_eq]; exact dist_le_pi_dist _ _ (s, πStar s)
      have h2 : |familyActionValue (η k) (s, greedyPolicyOfFamily (η k) s) -
          J.toMDP.qOpt (s, greedyPolicyOfFamily (η k) s)| ≤
          dist (familyActionValue (η k)) J.toMDP.qOpt := by
        rw [← Real.dist_eq]; exact dist_le_pi_dist _ _ (s, greedyPolicyOfFamily (η k) s)
      have hgreedy : familyActionValue (η k) (s, πStar s) ≤
          familyActionValue (η k) (s, greedyPolicyOfFamily (η k) s) :=
        greedyPolicyOfFamily_spec (η k) s (πStar s)
      rw [abs_le] at h1 h2
      dsimp [gap] at hΔ_le
      linarith
    · refine ⟨0, fun k _ ↦ ?_⟩
      ext s
      by_contra hne
      exact hsub ⟨(s, greedyPolicyOfFamily (η k) s), by simp [subSet, hne]⟩
  obtain ⟨K, hK⟩ := hstab
  have hiter_K : ∀ n : ℕ, η (K + n) = (J.configBellmanOp hp πStar)^[n] (η K) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep_n : η (K + (n + 1)) = J.greedyConfigBellmanOp hp (η (K + n)) := by
        rw [show K + (n + 1) = (K + n) + 1 from by ring]
        exact Function.iterate_succ_apply' _ (K + n) η₀
      rw [hstep_n, greedyConfigBellmanOp, hK (K + n) (Nat.le_add_right K n), ih,
        Function.iterate_succ_apply']
  have hdist_K : ∀ n : ℕ,
      dist (η (K + n)) (J.fixedPolicyFamily hp πStar) ≤
        J.discount ^ n * dist (η K) (J.fixedPolicyFamily hp πStar) := by
    intro n
    rw [hiter_K n]
    induction n with
    | zero => simp
    | succ n ih =>
      calc dist ((J.configBellmanOp hp πStar)^[n + 1] (η K)) (J.fixedPolicyFamily hp πStar)
        _ = dist (J.configBellmanOp hp πStar ((J.configBellmanOp hp πStar)^[n] (η K)))
              (J.configBellmanOp hp πStar (J.fixedPolicyFamily hp πStar)) := by
            rw [Function.iterate_succ_apply', J.configBellmanOp_fixedPolicyFamily hp πStar]
        _ ≤ J.discount *
              dist ((J.configBellmanOp hp πStar)^[n] (η K)) (J.fixedPolicyFamily hp πStar) :=
            J.dist_configBellmanOp_le hp πStar _ _
        _ ≤ J.discount * (J.discount ^ n * dist (η K) (J.fixedPolicyFamily hp πStar)) :=
            mul_le_mul_of_nonneg_left ih J.discount_nonneg
        _ = J.discount ^ (n + 1) * dist (η K) (J.fixedPolicyFamily hp πStar) := by ring
  have hmain : Filter.Tendsto η Filter.atTop (nhds (J.fixedPolicyFamily hp πStar)) := by
    rw [tendsto_iff_dist_tendsto_zero, ← Filter.tendsto_add_atTop_iff_nat K]
    refine squeeze_zero
      (f := fun n ↦ dist (η (n + K)) (J.fixedPolicyFamily hp πStar))
      (g := fun n ↦ J.discount ^ n * dist (η K) (J.fixedPolicyFamily hp πStar))
      (fun _ ↦ dist_nonneg)
      (fun n ↦ by rw [Nat.add_comm]; exact hdist_K n)
      ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one J.discount_nonneg
      J.discount_lt_one).mul_const (dist (η K) (J.fixedPolicyFamily hp πStar))
  refine ⟨hmain, fun s ↦ ?_⟩
  exact ((continuous_apply (stateConfig S A s)).comp
    continuous_subtype_val).continuousAt.tendsto.comp hmain

/-- Cauchy-Schwarz inequality for $L^2$ real functions:
$(\int f g\,d\mu)^2 \le (\int f^2\,d\mu)(\int g^2\,d\mu)$. -/
private lemma sq_integral_mul_le_integral_sq_mul {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {f g : Ω → ℝ}
    (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ z, f z * g z ∂μ) ^ 2 ≤ (∫ z, f z ^ 2 ∂μ) * (∫ z, g z ^ 2 ∂μ) := by
  have hfsq : Integrable (fun z ↦ f z ^ 2) μ := (memLp_two_iff_integrable_sq hf_meas).mp hf
  have hgsq : Integrable (fun z ↦ g z ^ 2) μ := (memLp_two_iff_integrable_sq hg_meas).mp hg
  have hfg : Integrable (fun z ↦ f z * g z) μ := hf.integrable_mul hg
  set A := ∫ z, f z ^ 2 ∂μ
  set B := ∫ z, f z * g z ∂μ
  set C := ∫ z, g z ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    intro t
    have h1 : 0 ≤ ∫ z, (t * f z - g z) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∫ z, (t * f z - g z) ^ 2 ∂μ =
        ∫ z, ((t ^ 2 * f z ^ 2 - 2 * t * (f z * g z)) + g z ^ 2) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)
    have hsplit1 : ∫ z, ((t ^ 2 * f z ^ 2 - 2 * t * (f z * g z)) + g z ^ 2) ∂μ =
        (∫ z, (t ^ 2 * f z ^ 2 - 2 * t * (f z * g z)) ∂μ) + ∫ z, g z ^ 2 ∂μ :=
      integral_add ((hfsq.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))) hgsq
    have hsplit2 : ∫ z, (t ^ 2 * f z ^ 2 - 2 * t * (f z * g z)) ∂μ =
        (∫ z, t ^ 2 * f z ^ 2 ∂μ) - ∫ z, 2 * t * (f z * g z) ∂μ :=
      integral_sub (hfsq.const_mul (t ^ 2)) (hfg.const_mul (2 * t))
    rw [hexp, hsplit1, hsplit2, integral_const_mul, integral_const_mul] at h1
    exact h1
  by_cases hA0 : A = 0
  · have hlin : ∀ t : ℝ, 0 ≤ -2 * t * B + C := by
      intro t; simpa [hA0] using hquad t
    have hB0 : B = 0 := by
      by_contra hB
      have := hlin ((C + 1) / (2 * B))
      have hmul : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by
        field_simp [hB]
      linarith
    simp [hA0, hB0]
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hmin := hquad (B / A)
    have hsimp : (B / A) ^ 2 * A - 2 * (B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hA0]; ring
    rw [hsimp, le_div_iff₀ hApos] at hmin
    nlinarith

/-- Helper rewriting $L^2(\pi_c)$ seminorm `.toReal` as $\sqrt{\int f^2\,d\pi_c}$. -/
private lemma memLp_two_eLpNorm_toReal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal = Real.sqrt (∫ z, f z ^ 2 ∂μ) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [Real.sqrt_eq_rpow]
  norm_num

omit [MeasurableSpace A] [DiscreteMeasurableSpace A] [Nonempty A] in
/-- Coordinate first- and second-moment perturbations under a $W_2$ bound
$W_2(w_k, w_s) \le \varepsilon$ and $L^2$-norm bound $(\mathbb{E}_{w_s}[\|Z\|^2])^{1/2} \le C_*$. -/
private lemma moment_bounds_of_wasserstein
    (wk ws : TauCeti.WassersteinSpace (2 : ℝ≥0∞) (Fin (Fintype.card A) → ℝ))
    {ε C_star : ℝ} (hε : dist wk ws ≤ ε)
    (hC : Real.sqrt (∫ x : Fin (Fintype.card A) → ℝ, ‖x‖ ^ 2
      ∂((ws : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
        Measure (Fin (Fintype.card A) → ℝ))) ≤ C_star) :
    (∀ i : Fin (Fintype.card A),
      |∫ z : Fin (Fintype.card A) → ℝ, z i
          ∂((wk : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
            Measure (Fin (Fintype.card A) → ℝ)) -
        ∫ z : Fin (Fintype.card A) → ℝ, z i
          ∂((ws : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
            Measure (Fin (Fintype.card A) → ℝ))| ≤ ε) ∧
    (∀ i j : Fin (Fintype.card A),
      |∫ z : Fin (Fintype.card A) → ℝ, z i * z j
          ∂((wk : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
            Measure (Fin (Fintype.card A) → ℝ)) -
        ∫ z : Fin (Fintype.card A) → ℝ, z i * z j
          ∂((ws : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
            Measure (Fin (Fintype.card A) → ℝ))| ≤ ε * (ε + 2 * C_star)) := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hε_nonneg : 0 ≤ ε := dist_nonneg.trans hε
  obtain ⟨πc, hπc_coup, hπc_lp⟩ :=
    TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
      two_ne_zero ENNReal.ofNat_ne_top
      ((wk : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
        Measure (Fin (Fintype.card A) → ℝ))
      ((ws : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
        Measure (Fin (Fintype.card A) → ℝ))
      ⟨_, TauCeti.isCoupling_prod _ _⟩
  have : IsProbabilityMeasure πc := hπc_coup.isProbabilityMeasure
  have hopt_cost : TauCeti.IsOptimalCoupling
      (fun z : (Fin (Fintype.card A) → ℝ) × (Fin (Fintype.card A) → ℝ) ↦
        edist z.1 z.2 ^ (2 : ℝ)) πc
      ((wk : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
        Measure (Fin (Fintype.card A) → ℝ))
      ((ws : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
        Measure (Fin (Fintype.card A) → ℝ)) := by
    rw [show (2 : ℝ) = (2 : ℝ≥0∞).toReal by simp]
    exact (TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist
      two_ne_zero ENNReal.ofNat_ne_top).mpr ⟨hπc_coup, hπc_lp⟩
  have hsq_eq : dist wk ws ^ 2 =
      ∫ z : (Fin (Fintype.card A) → ℝ) × (Fin (Fintype.card A) → ℝ),
        ‖z.1 - z.2‖ ^ 2 ∂πc :=
    TauCeti.WassersteinSpace.dist_sq_eq_integral hopt_cost
  have hmem2_diff : MemLp (fun z : (Fin (Fintype.card A) → ℝ) × (Fin (Fintype.card A) → ℝ) ↦
      ‖z.1 - z.2‖) 2 πc := by
    have h1 := hopt_cost.memLp_edist measurable_edist two_ne_zero ENNReal.ofNat_ne_top
      (TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist wk ws)
    refine lt_of_le_of_lt (eLpNorm_mono_eNorm (by fun_prop) fun z ↦ ?_) h1
    rw [eNorm_eq_self, Real.eNorm_eq_ofReal (norm_nonneg _), edist_dist, dist_eq_norm]
  have hint1_diff : Integrable
      (fun z : (Fin (Fintype.card A) → ℝ) × (Fin (Fintype.card A) → ℝ) ↦ ‖z.1 - z.2‖) πc :=
    memLp_one_iff_integrable.mp (hmem2_diff.mono_exponent one_le_two)
  have hL1_diff : ∫ z, ‖z.1 - z.2‖ ∂πc ≤ ε := by
    have hjensen : (∫ z, ‖z.1 - z.2‖ ∂πc) ^ 2 ≤ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂πc := by
      have h := sq_integral_mul_le_integral_sq_mul πc
        (by fun_prop) (by fun_prop) hmem2_diff (memLp_const (1 : ℝ))
      simpa using h
    rw [← hsq_eq] at hjensen
    have hsq_le : (∫ z, ‖z.1 - z.2‖ ∂πc) ^ 2 ≤ ε ^ 2 :=
      hjensen.trans (pow_le_pow_left₀ dist_nonneg hε 2)
    have hnonneg1 : 0 ≤ ∫ z, ‖z.1 - z.2‖ ∂πc := integral_nonneg fun _ ↦ norm_nonneg _
    nlinarith
  have hmem2_fst : MemLp (fun z : (Fin (Fintype.card A) → ℝ) × (Fin (Fintype.card A) → ℝ) ↦
      ‖z.1‖) 2 πc := by
    have hm_wk : MemLp (fun x : Fin (Fintype.card A) → ℝ ↦ ‖x‖) 2
        ((wk : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
          Measure (Fin (Fintype.card A) → ℝ)) := by
      have h1 := (TauCeti.hasFiniteMoment_iff_memLp_edist (x := 0)
        measurable_edist_right.aestronglyMeasurable).mp wk.hasFiniteMoment
      refine lt_of_le_of_lt (eLpNorm_mono_eNorm (by fun_prop) fun x ↦ ?_) h1
      rw [eNorm_eq_self, Real.eNorm_eq_ofReal (norm_nonneg _), edist_dist, dist_zero_left]
    rw [← hπc_coup.measurePreserving_fst.map_eq] at hm_wk
    exact (memLp_map_measure_iff (by fun_prop) measurable_fst.aemeasurable).mp hm_wk
  have hmem2_snd : MemLp (fun z : (Fin (Fintype.card A) → ℝ) × (Fin (Fintype.card A) → ℝ) ↦
      ‖z.2‖) 2 πc := by
    have hm_ws : MemLp (fun x : Fin (Fintype.card A) → ℝ ↦ ‖x‖) 2
        ((ws : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
          Measure (Fin (Fintype.card A) → ℝ)) := by
      have h1 := (TauCeti.hasFiniteMoment_iff_memLp_edist (x := 0)
        measurable_edist_right.aestronglyMeasurable).mp ws.hasFiniteMoment
      refine lt_of_le_of_lt (eLpNorm_mono_eNorm (by fun_prop) fun x ↦ ?_) h1
      rw [eNorm_eq_self, Real.eNorm_eq_ofReal (norm_nonneg _), edist_dist, dist_zero_left]
    rw [← hπc_coup.measurePreserving_snd.map_eq] at hm_ws
    exact (memLp_map_measure_iff (by fun_prop) measurable_snd.aemeasurable).mp hm_ws
  have hsnd_L2 : Real.sqrt (∫ z, ‖z.2‖ ^ 2 ∂πc) ≤ C_star := by
    have heq : ∫ z, ‖z.2‖ ^ 2 ∂πc =
        ∫ x : Fin (Fintype.card A) → ℝ, ‖x‖ ^ 2
          ∂((ws : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
            Measure (Fin (Fintype.card A) → ℝ)) := by
      rw [← hπc_coup.measurePreserving_snd.map_eq,
        integral_map measurable_snd.aemeasurable (by fun_prop)]
    rw [heq]
    exact hC
  have hfst_L2 : Real.sqrt (∫ z, ‖z.1‖ ^ 2 ∂πc) ≤ ε + C_star := by
    have hL2_mono :
        eLpNorm (fun z : (Fin (Fintype.card A) → ℝ) × (Fin (Fintype.card A) → ℝ) ↦ ‖z.1‖) 2 πc ≤
          eLpNorm
            ((fun z : (Fin (Fintype.card A) → ℝ) × (Fin (Fintype.card A) → ℝ) ↦ ‖z.1 - z.2‖) +
              (fun z : (Fin (Fintype.card A) → ℝ) × (Fin (Fintype.card A) → ℝ) ↦ ‖z.2‖))
            2 πc := by
      refine eLpNorm_mono_real (by fun_prop) fun z ↦ ?_
      simp only [Pi.add_apply, Real.norm_of_nonneg (norm_nonneg _)]
      simpa using norm_add_le (z.1 - z.2) z.2
    have hL2_tri :
        eLpNorm (fun z : (Fin (Fintype.card A) → ℝ) × (Fin (Fintype.card A) → ℝ) ↦ ‖z.1‖) 2 πc ≤
          eLpNorm (fun z : (Fin (Fintype.card A) → ℝ) × (Fin (Fintype.card A) → ℝ) ↦
            ‖z.1 - z.2‖) 2 πc +
          eLpNorm (fun z : (Fin (Fintype.card A) → ℝ) × (Fin (Fintype.card A) → ℝ) ↦
            ‖z.2‖) 2 πc :=
      hL2_mono.trans
        (eLpNorm_add_le
          (f := fun z : (Fin (Fintype.card A) → ℝ) × (Fin (Fintype.card A) → ℝ) ↦ ‖z.1 - z.2‖)
          (g := fun z : (Fin (Fintype.card A) → ℝ) × (Fin (Fintype.card A) → ℝ) ↦ ‖z.2‖)
          one_le_two)
    have htoReal : (eLpNorm (fun z ↦ ‖z.1‖) 2 πc).toReal ≤
        (eLpNorm (fun z ↦ ‖z.1 - z.2‖) 2 πc).toReal +
          (eLpNorm (fun z ↦ ‖z.2‖) 2 πc).toReal := by
      rw [← ENNReal.toReal_add hmem2_diff.eLpNorm_ne_top hmem2_snd.eLpNorm_ne_top]
      exact ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨hmem2_diff.eLpNorm_ne_top, hmem2_snd.eLpNorm_ne_top⟩) hL2_tri
    rw [memLp_two_eLpNorm_toReal πc hmem2_fst, memLp_two_eLpNorm_toReal πc hmem2_diff,
      memLp_two_eLpNorm_toReal πc hmem2_snd, ← hsq_eq, Real.sqrt_sq dist_nonneg] at htoReal
    linarith
  constructor
  · intro i
    have hi₁ : ∫ x : Fin (Fintype.card A) → ℝ, x i
          ∂((wk : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
            Measure (Fin (Fintype.card A) → ℝ)) = ∫ z, z.1 i ∂πc := by
      rw [← hπc_coup.measurePreserving_fst.map_eq,
        integral_map measurable_fst.aemeasurable (continuous_apply i).aestronglyMeasurable]
    have hi₂ : ∫ x : Fin (Fintype.card A) → ℝ, x i
          ∂((ws : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
            Measure (Fin (Fintype.card A) → ℝ)) = ∫ z, z.2 i ∂πc := by
      rw [← hπc_coup.measurePreserving_snd.map_eq,
        integral_map measurable_snd.aemeasurable (continuous_apply i).aestronglyMeasurable]
    have hint_fst : Integrable (fun z : (Fin (Fintype.card A) → ℝ) ×
        (Fin (Fintype.card A) → ℝ) ↦ z.1 i) πc := by
      have hi := integrable_coord_wasserstein wk i
      rw [← hπc_coup.measurePreserving_fst.map_eq] at hi
      exact (integrable_map_measure (continuous_apply i).aestronglyMeasurable
        measurable_fst.aemeasurable).mp hi
    have hint_snd : Integrable (fun z : (Fin (Fintype.card A) → ℝ) ×
        (Fin (Fintype.card A) → ℝ) ↦ z.2 i) πc := by
      have hi := integrable_coord_wasserstein ws i
      rw [← hπc_coup.measurePreserving_snd.map_eq] at hi
      exact (integrable_map_measure (continuous_apply i).aestronglyMeasurable
        measurable_snd.aemeasurable).mp hi
    rw [hi₁, hi₂, ← integral_sub hint_fst hint_snd]
    calc |∫ z, (z.1 i - z.2 i) ∂πc|
      _ ≤ ∫ z, |z.1 i - z.2 i| ∂πc := abs_integral_le_integral_abs
      _ ≤ ∫ z, ‖z.1 - z.2‖ ∂πc := by
          refine integral_mono (hint_fst.sub hint_snd).abs hint1_diff fun z ↦ ?_
          exact norm_le_pi_norm (z.1 - z.2) i
      _ ≤ ε := hL1_diff
  · intro i j
    have hij_fst : Integrable (fun z : (Fin (Fintype.card A) → ℝ) ×
        (Fin (Fintype.card A) → ℝ) ↦ z.1 i * z.1 j) πc := by
      refine ((memLp_two_iff_integrable_sq (by fun_prop)).mp hmem2_fst).mono'
        ((continuous_apply i).comp continuous_fst |>.mul
          ((continuous_apply j).comp continuous_fst)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc |z.1 i| * |z.1 j|
        _ ≤ ‖z.1‖ * ‖z.1‖ := mul_le_mul (norm_le_pi_norm z.1 i) (norm_le_pi_norm z.1 j)
            (abs_nonneg _) (norm_nonneg _)
        _ = ‖z.1‖ ^ 2 := by ring
    have hij_snd : Integrable (fun z : (Fin (Fintype.card A) → ℝ) ×
        (Fin (Fintype.card A) → ℝ) ↦ z.2 i * z.2 j) πc := by
      refine ((memLp_two_iff_integrable_sq (by fun_prop)).mp hmem2_snd).mono'
        ((continuous_apply i).comp continuous_snd |>.mul
          ((continuous_apply j).comp continuous_snd)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc |z.2 i| * |z.2 j|
        _ ≤ ‖z.2‖ * ‖z.2‖ := mul_le_mul (norm_le_pi_norm z.2 i) (norm_le_pi_norm z.2 j)
            (abs_nonneg _) (norm_nonneg _)
        _ = ‖z.2‖ ^ 2 := by ring
    have hi₁ : ∫ x : Fin (Fintype.card A) → ℝ, x i * x j
          ∂((wk : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
            Measure (Fin (Fintype.card A) → ℝ)) = ∫ z, z.1 i * z.1 j ∂πc := by
      rw [← hπc_coup.measurePreserving_fst.map_eq,
        integral_map measurable_fst.aemeasurable
          ((continuous_apply i).mul (continuous_apply j)).aestronglyMeasurable]
    have hi₂ : ∫ x : Fin (Fintype.card A) → ℝ, x i * x j
          ∂((ws : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
            Measure (Fin (Fintype.card A) → ℝ)) = ∫ z, z.2 i * z.2 j ∂πc := by
      rw [← hπc_coup.measurePreserving_snd.map_eq,
        integral_map measurable_snd.aemeasurable
          ((continuous_apply i).mul (continuous_apply j)).aestronglyMeasurable]
    have hint_prod : Integrable
        (fun z : (Fin (Fintype.card A) → ℝ) × (Fin (Fintype.card A) → ℝ) ↦
          ‖z.1 - z.2‖ * (‖z.1‖ + ‖z.2‖)) πc :=
      hmem2_diff.integrable_mul (hmem2_fst.add hmem2_snd)
    have hcs_prod : ∫ z, ‖z.1 - z.2‖ * (‖z.1‖ + ‖z.2‖) ∂πc ≤ ε * (ε + 2 * C_star) := by
      have hsq_cs := sq_integral_mul_le_integral_sq_mul πc
        (by fun_prop) (by fun_prop) hmem2_diff (hmem2_fst.add hmem2_snd)
      have hL2_sum : Real.sqrt (∫ z, (‖z.1‖ + ‖z.2‖) ^ 2 ∂πc) ≤ ε + 2 * C_star := by
        have heLp_sum :=
          eLpNorm_add_le (μ := πc)
            (f := fun z : (Fin (Fintype.card A) → ℝ) × (Fin (Fintype.card A) → ℝ) ↦ ‖z.1‖)
            (g := fun z : (Fin (Fintype.card A) → ℝ) × (Fin (Fintype.card A) → ℝ) ↦ ‖z.2‖)
            one_le_two
        have htoReal : (eLpNorm (fun z ↦ ‖z.1‖ + ‖z.2‖) 2 πc).toReal ≤
            (eLpNorm (fun z ↦ ‖z.1‖) 2 πc).toReal + (eLpNorm (fun z ↦ ‖z.2‖) 2 πc).toReal := by
          rw [← ENNReal.toReal_add hmem2_fst.eLpNorm_ne_top hmem2_snd.eLpNorm_ne_top]
          exact ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr ⟨hmem2_fst.eLpNorm_ne_top, hmem2_snd.eLpNorm_ne_top⟩) heLp_sum
        change (eLpNorm ((fun z ↦ ‖z.1‖) + (fun z ↦ ‖z.2‖)) 2 πc).toReal ≤ _ at htoReal
        rw [memLp_two_eLpNorm_toReal πc (hmem2_fst.add hmem2_snd),
          memLp_two_eLpNorm_toReal πc hmem2_fst,
          memLp_two_eLpNorm_toReal πc hmem2_snd] at htoReal
        simp only [Pi.add_apply] at htoReal
        linarith
      have hcs1 : ∫ z, ‖z.1 - z.2‖ * (‖z.1‖ + ‖z.2‖) ∂πc ≤
          dist wk ws * Real.sqrt (∫ z, (‖z.1‖ + ‖z.2‖) ^ 2 ∂πc) := by
        have hnonneg_lhs : 0 ≤ ∫ z, ‖z.1 - z.2‖ * (‖z.1‖ + ‖z.2‖) ∂πc :=
          integral_nonneg fun _ ↦
            mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
        have hnonneg_rhs : 0 ≤ dist wk ws * Real.sqrt (∫ z, (‖z.1‖ + ‖z.2‖) ^ 2 ∂πc) :=
          mul_nonneg dist_nonneg (Real.sqrt_nonneg _)
        have hsq_le : (∫ z, ‖z.1 - z.2‖ * (‖z.1‖ + ‖z.2‖) ∂πc) ^ 2 ≤
            (dist wk ws * Real.sqrt (∫ z, (‖z.1‖ + ‖z.2‖) ^ 2 ∂πc)) ^ 2 := by
          rw [mul_pow, hsq_eq, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
          exact hsq_cs
        nlinarith
      calc ∫ z, ‖z.1 - z.2‖ * (‖z.1‖ + ‖z.2‖) ∂πc
        _ ≤ dist wk ws * Real.sqrt (∫ z, (‖z.1‖ + ‖z.2‖) ^ 2 ∂πc) := hcs1
        _ ≤ ε * (ε + 2 * C_star) :=
            mul_le_mul hε hL2_sum (Real.sqrt_nonneg _) hε_nonneg
    rw [hi₁, hi₂, ← integral_sub hij_fst hij_snd]
    calc |∫ z, (z.1 i * z.1 j - z.2 i * z.2 j) ∂πc|
      _ ≤ ∫ z, |z.1 i * z.1 j - z.2 i * z.2 j| ∂πc := abs_integral_le_integral_abs
      _ ≤ ∫ z, ‖z.1 - z.2‖ * (‖z.1‖ + ‖z.2‖) ∂πc := by
          refine integral_mono (hij_fst.sub hij_snd).abs hint_prod fun z ↦ ?_
          have hid : z.1 i * z.1 j - z.2 i * z.2 j =
              (z.1 i - z.2 i) * z.2 j + z.1 i * (z.1 j - z.2 j) := by ring
          rw [hid]
          have h1 : |(z.1 i - z.2 i) * z.2 j| ≤ ‖z.1 - z.2‖ * ‖z.2‖ := by
            rw [abs_mul]
            exact mul_le_mul (norm_le_pi_norm (z.1 - z.2) i) (norm_le_pi_norm z.2 j)
              (abs_nonneg _) (norm_nonneg _)
          have h2 : |z.1 i * (z.1 j - z.2 j)| ≤ ‖z.1‖ * ‖z.1 - z.2‖ := by
            rw [abs_mul]
            exact mul_le_mul (norm_le_pi_norm z.1 i) (norm_le_pi_norm (z.1 - z.2) j)
              (abs_nonneg _) (norm_nonneg _)
          calc |(z.1 i - z.2 i) * z.2 j + z.1 i * (z.1 j - z.2 j)|
            _ ≤ |(z.1 i - z.2 i) * z.2 j| + |z.1 i * (z.1 j - z.2 j)| := abs_add_le _ _
            _ ≤ ‖z.1 - z.2‖ * ‖z.2‖ + ‖z.1‖ * ‖z.1 - z.2‖ := add_le_add h1 h2
            _ = ‖z.1 - z.2‖ * (‖z.1‖ + ‖z.2‖) := by ring
      _ ≤ ε * (ε + 2 * C_star) := hcs_prod

/-- Corollary 1 (`\label{cor:moment2}`, `tmlr.tex:259-281`):
With $p = 2$, under Condition 1 (`HasUniqueOptimalPolicy`), the coordinate means and pairwise
second moments of $\eta_k(h_s)$ converge uniformly in $s \in \mathcal{S}$ to those of the
optimal joint return law $\eta^{\pi^*}_{\mathcal{H}}(h_s)$. -/
theorem tendsto_moments_of_unique_opt
    (J : JMDP S A) (huniq : J.toMDP.HasUniqueOptimalPolicy)
    (η₀ : MarginalConsistentFamily S A (2 : ℝ≥0∞)) :
    ∃ πStar : S → A,
      (∀ s : S, ∀ a : A, a ≠ πStar s →
        J.toMDP.qOpt (s, a) < J.toMDP.qOpt (s, πStar s)) ∧
      let η : ℕ → MarginalConsistentFamily S A (2 : ℝ≥0∞) :=
        fun k ↦ (J.greedyConfigBellmanOp (ENNReal.ofNat_ne_top (n := 2)))^[k] η₀
      let ηStar := J.fixedPolicyFamily (ENNReal.ofNat_ne_top (n := 2)) πStar
      Filter.Tendsto
        (fun k ↦ Finset.univ.sup' Finset.univ_nonempty fun p : S × A ↦
          |∫ z : Fin (Fintype.card A) → ℝ, z ((actionEnum A).symm p.2)
            ∂(((η k).1 (stateConfig S A p.1) : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
              Measure (Fin (Fintype.card A) → ℝ)) -
          ∫ z : Fin (Fintype.card A) → ℝ, z ((actionEnum A).symm p.2)
            ∂((ηStar.1 (stateConfig S A p.1) : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
              Measure (Fin (Fintype.card A) → ℝ))|)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun k ↦ Finset.univ.sup' Finset.univ_nonempty fun p : S × (A × A) ↦
          |∫ z : Fin (Fintype.card A) → ℝ,
            z ((actionEnum A).symm p.2.1) * z ((actionEnum A).symm p.2.2)
            ∂(((η k).1 (stateConfig S A p.1) : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
              Measure (Fin (Fintype.card A) → ℝ)) -
          ∫ z : Fin (Fintype.card A) → ℝ,
            z ((actionEnum A).symm p.2.1) * z ((actionEnum A).symm p.2.2)
            ∂((ηStar.1 (stateConfig S A p.1) : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
              Measure (Fin (Fintype.card A) → ℝ))|)
        Filter.atTop (nhds 0) := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨πStar, hπStar, hthm, _⟩ :=
    J.tendsto_greedyConfigBellmanOp (ENNReal.ofNat_ne_top (n := 2)) huniq η₀
  refine ⟨πStar, hπStar, ?_⟩
  dsimp only
  have hDp : Filter.Tendsto
      (fun k ↦ dist ((J.greedyConfigBellmanOp (ENNReal.ofNat_ne_top (n := 2)))^[k] η₀)
        (J.fixedPolicyFamily (ENNReal.ofNat_ne_top (n := 2)) πStar))
      Filter.atTop (nhds 0) :=
    tendsto_iff_dist_tendsto_zero.mp hthm
  let η : ℕ → MarginalConsistentFamily S A (2 : ℝ≥0∞) :=
    fun k ↦ (J.greedyConfigBellmanOp (ENNReal.ofNat_ne_top (n := 2)))^[k] η₀
  let ηStar := J.fixedPolicyFamily (ENNReal.ofNat_ne_top (n := 2)) πStar
  let C_star : ℝ := Finset.univ.sup' Finset.univ_nonempty fun s : S ↦
    Real.sqrt (∫ z : Fin (Fintype.card A) → ℝ, ‖z‖ ^ 2
      ∂((ηStar.1 (stateConfig S A s) : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
        Measure (Fin (Fintype.card A) → ℝ)))
  have hstate : ∀ k : ℕ, ∀ s : S,
      (∀ i : Fin (Fintype.card A),
        |∫ z : Fin (Fintype.card A) → ℝ, z i
            ∂(((η k).1 (stateConfig S A s) : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
              Measure (Fin (Fintype.card A) → ℝ)) -
          ∫ z : Fin (Fintype.card A) → ℝ, z i
            ∂((ηStar.1 (stateConfig S A s) : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
              Measure (Fin (Fintype.card A) → ℝ))| ≤ dist (η k) ηStar) ∧
      (∀ i j : Fin (Fintype.card A),
        |∫ z : Fin (Fintype.card A) → ℝ, z i * z j
            ∂(((η k).1 (stateConfig S A s) : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
              Measure (Fin (Fintype.card A) → ℝ)) -
          ∫ z : Fin (Fintype.card A) → ℝ, z i * z j
            ∂((ηStar.1 (stateConfig S A s) : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
              Measure (Fin (Fintype.card A) → ℝ))| ≤
          dist (η k) ηStar * (dist (η k) ηStar + 2 * C_star)) := fun k s ↦
    moment_bounds_of_wasserstein ((η k).1 (stateConfig S A s)) (ηStar.1 (stateConfig S A s))
      (dist_le_pi_dist (η k).1 ηStar.1 (stateConfig S A s))
      (Finset.le_sup' (fun s' : S ↦ Real.sqrt (∫ x : Fin (Fintype.card A) → ℝ, ‖x‖ ^ 2
        ∂((ηStar.1 (stateConfig S A s') : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
          Measure (Fin (Fintype.card A) → ℝ)))) (Finset.mem_univ s))
  constructor
  · refine squeeze_zero
      (g := fun k ↦ dist (η k) ηStar)
      (fun k ↦ le_trans (abs_nonneg _)
        (Finset.le_sup'
          (fun p : S × A ↦
            |∫ z : Fin (Fintype.card A) → ℝ, z ((actionEnum A).symm p.2)
              ∂(((η k).1 (stateConfig S A p.1) : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
                Measure (Fin (Fintype.card A) → ℝ)) -
            ∫ z : Fin (Fintype.card A) → ℝ, z ((actionEnum A).symm p.2)
              ∂((ηStar.1 (stateConfig S A p.1) : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
                Measure (Fin (Fintype.card A) → ℝ))|)
          (Finset.mem_univ (Classical.arbitrary S, Classical.arbitrary A)))) ?_ hDp
    intro k
    rw [Finset.sup'_le_iff]
    intro p _
    exact (hstate k p.1).1 ((actionEnum A).symm p.2)
  · refine squeeze_zero
      (g := fun k ↦ dist (η k) ηStar * (dist (η k) ηStar + 2 * C_star))
      (fun k ↦ le_trans (abs_nonneg _)
        (Finset.le_sup'
          (fun p : S × (A × A) ↦
            |∫ z : Fin (Fintype.card A) → ℝ,
              z ((actionEnum A).symm p.2.1) * z ((actionEnum A).symm p.2.2)
              ∂(((η k).1 (stateConfig S A p.1) : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
                Measure (Fin (Fintype.card A) → ℝ)) -
            ∫ z : Fin (Fintype.card A) → ℝ,
              z ((actionEnum A).symm p.2.1) * z ((actionEnum A).symm p.2.2)
              ∂((ηStar.1 (stateConfig S A p.1) : ProbabilityMeasure (Fin (Fintype.card A) → ℝ)) :
                Measure (Fin (Fintype.card A) → ℝ))|)
          (Finset.mem_univ
            (Classical.arbitrary S, (Classical.arbitrary A, Classical.arbitrary A))))) ?_ ?_
    · intro k
      rw [Finset.sup'_le_iff]
      intro p _
      exact (hstate k p.1).2 ((actionEnum A).symm p.2.1) ((actionEnum A).symm p.2.2)
    · have hlim2 : Filter.Tendsto (fun k ↦ dist (η k) ηStar * (dist (η k) ηStar + 2 * C_star))
          Filter.atTop (nhds (0 * (0 + 2 * C_star))) :=
        hDp.mul (hDp.add tendsto_const_nhds)
      simpa using hlim2

end GreedyControl

end JMDP

end Papers.arxiv_2608_22765
