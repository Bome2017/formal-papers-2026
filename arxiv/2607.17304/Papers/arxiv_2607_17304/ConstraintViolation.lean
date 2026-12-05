module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. J. K. Timp, N. Yorke-Smith, A. R. M
   Wolfert, "Solving Highly Constrained Multi-Objective Decision Problems with the IMAP-IGS
   Preference-Guided Metaheuristic Framework", arXiv:2607.17304 (v1),
   https://arxiv.org/abs/2607.17304. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17304.Defs
public import PaperLib.Statistics.Nonparametric.Samuelson
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intergenerational Non-Stationarity, Re-Insertion, $p_{\mathrm{cv}}$, and Samuelson Bounds

Formalization of Sections 4.3--4.5 of `arXiv:2607.17304v1` under standard Lean axioms:
intergenerational non-stationarity of pool-relative IMAP scores, evaluation-pool current-best
re-insertion, feasibility-first ordering, guarded $\tau$-retention, within-pool current-best
updates, the three-zone constraint-violation preference function $p_{\mathrm{cv}}$, search-time
$z$-normalisation, bimodal feasible-group $z$-scores, and Samuelson bounds.

## Main declarations

- `rescaleTo100_poolZScore`, `exists_intergenerational_score_drop_85_to_40`: $[0, 100]$ rescaling
  invariance under `poolZScore` and explicit pools dropping a fixed candidate from `85` to `40`.
- `defaultTau`, `reinsertedPool`, `feasibilityFirstLe`, `feasibilityFirstLt`, `feasibleFinset`,
  `retainedFinset`, `updateCurrentBest`: Algorithm 1 re-insertion, total feasibility-first
  preorder, non-depleting $\tau$-filter, and within-pool current-best update.
- `defaultWcv`, `defaultCvEps`, `defaultTailK`, `defaultTailP`, `rescaledWeight`, `cvPref`,
  `searchAggregate`: three-zone $p_{\mathrm{cv}}$ and self-adaptive search-time aggregator.
- `bimodal_cvPref_poolZScore_zero_eq`, `bimodal_cvPref_poolZScore_eq_of_le`,
  `abs_poolZScore_le_sqrt_card_sub_one`, `abs_besselZScore_le_card_sub_one_div_sqrt`,
  `benchmarkBimodalViol`, `errata_cvZScore_exceeds_bessel_bound_fin300`: bimodal $z$-score formula,
  sharp population and Bessel Samuelson bounds, and benchmark $n_{\mathrm{ev}} = 300$ witness.

## Source correspondence

- `sections/4_methodology.tex:70-76`:
  `rescaleTo100_poolZScore`, `exists_intergenerational_score_drop_85_to_40`.
- `sections/4_methodology.tex:35-67, 74-76`: `defaultTau`, `defaultTau_mem_Ioo`,
  `reinsertedPool`, `card_option_fin`,
  `feasibilityFirstLe`, `feasibilityFirstLt`, `feasibilityFirstLe_refl`, `feasibilityFirstLe_trans`,
  `feasibilityFirstLe_total`, `feasibilityFirstLt_of_mem_of_notMem`,
  `feasibilityFirstLe_iff_of_mem`, `feasibilityFirstLe_iff_of_notMem`, `feasibleFinset`,
  `card_feasibleFinset_le_iff`, `retainedFinset`, `retainedFinset_nonempty`,
  `min_le_card_retainedFinset`, `le_card_retainedFinset_of_le`, `mem_retainedFinset_of_aDag`,
  `mem_retainedFinset_of_scarce_feasible`, `retainedFinset_eq_univ_of_neg`, `updateCurrentBest`,
  `updateCurrentBest_spec`, `updateCurrentBest_mem_of_mem`,
  `updateCurrentBest_isSome_of_exists_mem`, `updateCurrentBest_eq_of_not_lt`.
- `sections/4_methodology.tex:78-132`:
  `defaultWcv`, `defaultCvEps`, `defaultTailK`, `defaultTailP`, `rescaledWeight`,
  `rescaledWeight_nonneg`, `sum_rescaledWeight_add_eq_one`, `cvPref`, `cvPref_zero`,
  `cvPref_of_mem_Ioc`, `cvPref_of_gt`, `tendsto_cvPref_nhdsWithin_zero_right`,
  `cvPref_zero_sub_ten`, `not_continuousWithinAt_cvPref_zero`, `continuousOn_cvPref`,
  `cvPref_mem_Ioc`, `cvPref_lt_ten_of_gt`, `strictAntiOn_cvPref`, `antitoneOn_cvPref`,
  `searchAggregate`, `searchAggregate_eq`, `cvZScore_eq_zero_of_all_feasible`,
  `searchAggregate_of_all_feasible`, `searchAggregate_lt_iff_of_all_feasible`,
  `cvZScore_strictAnti_in_zone3`.
- `sections/4_methodology.tex:108`: `bimodal_cvPref_sampleStdDev_eq`,
  `bimodal_cvPref_poolZScore_zero_eq`, `bimodal_cvPref_poolZScore_eq_of_le`,
  `bimodal_cvPref_poolZScore_le`, `abs_poolZScore_le_sqrt_card_sub_one`,
  `poolZScore_le_sqrt_card_sub_one`, `abs_besselZScore_le_card_sub_one_div_sqrt`,
  `benchmarkBimodalViol`, `errata_cvZScore_exceeds_bessel_bound_fin300`.

## Formalization Notes

In `sections/4_methodology.tex:108` (`arXiv:2607.17304v1`), the prose states that in a bimodal
evaluation pool of size $n_{\mathrm{ev}}$ where $q$ feasible candidates score $100$ and the
remaining $n_{\mathrm{ev}} - q$ candidates share the Zone-2 plateau score $10$, the feasible group
attains $z_{\mathrm{cv}} = \sqrt{(n_{\mathrm{ev}} - q) / q}$, and simultaneously asserts that no
$z$-score in a pool of size $n_{\mathrm{ev}}$ can exceed $(n_{\mathrm{ev}} - 1) /
\sqrt{n_{\mathrm{ev}}}$. The bimodal formula $\sqrt{(n_{\mathrm{ev}} - q) / q}$ holds under
population standard deviation $\sigma = \sqrt{n_{\mathrm{ev}}^{-1} \sum_a (u_a - \bar{u})^2}$
(`bimodal_cvPref_poolZScore_zero_eq`, `bimodal_cvPref_poolZScore_eq_of_le`), whereas
$(n_{\mathrm{ev}} - 1) / \sqrt{n_{\mathrm{ev}}}$ is Samuelson's bound for Bessel-corrected
standard deviation $s = \sqrt{(n_{\mathrm{ev}} - 1)^{-1} \sum_a (u_a - \bar{u})^2}$
(`abs_besselZScore_le_card_sub_one_div_sqrt`). At $q = 1$ for any $n_{\mathrm{ev}} \ge 2$,
$\sqrt{n_{\mathrm{ev}} - 1}$ strictly exceeds $(n_{\mathrm{ev}} - 1) / \sqrt{n_{\mathrm{ev}}}$; on
the paper's benchmark pool size $n_{\mathrm{ev}} = 300$ (`benchmarkBimodalViol`),
`errata_cvZScore_exceeds_bessel_bound_fin300` exhibits a single feasible candidate and $299$
Zone-2 candidates with violation $10^{-7}$ whose regularised $z$-score equals $\sqrt{299} > 299 /
\sqrt{300}$. Under population $z$-normalisation (and for every regularisation floor $\delta \in
\mathbb{R}$), the sharp universal bound is $|z| \le \sqrt{n_{\mathrm{ev}} - 1}$
(`abs_poolZScore_le_sqrt_card_sub_one`).
-/

@[expose] public section

namespace Papers.arxiv_2607_17304

open ProbabilityTheory Multiobjective

/-! ### Section 4.4: Intergenerational non-stationarity of pool-relative IMAP scores -/

section IntergenerationalNonStationarity

/-- Pool-relative min-max `[0, 100]` rescaling is invariant under `poolZScore δ` for all `δ`. -/
theorem rescaleTo100_poolZScore {α : Type*} [Fintype α] [Nonempty α]
    (δ : ℝ) (u : α → ℝ) (a : α) : rescaleTo100 (poolZScore δ u) a = rescaleTo100 u a := by
  obtain ⟨aMin, _, hMin⟩ := Finset.exists_min_image Finset.univ u Finset.univ_nonempty
  obtain ⟨aMax, _, hMax⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  rcases eq_or_lt_of_le (hMin aMax (Finset.mem_univ aMax)) with heq | hlt
  · have hconst : ∀ b₁ b₂ : α, u b₁ = u b₂ := fun b₁ b₂ ↦ by
      linarith [hMin b₁ (Finset.mem_univ b₁), hMax b₁ (Finset.mem_univ b₁),
        hMin b₂ (Finset.mem_univ b₂), hMax b₂ (Finset.mem_univ b₂)]
    have hsd0 : sampleStdDev u = 0 := (sampleStdDev_eq_zero_iff u).mpr hconst
    have hz : poolZScore δ u = fun _ ↦ 0 := funext fun b ↦
      poolZScore_of_sampleStdDev_eq_zero δ hsd0 b
    rw [hz, rescaleTo100_eq_100_of_isMax (fun _ ↦ le_rfl),
      rescaleTo100_eq_100_of_isMax (fun b ↦ (hconst b a).le)]
  · have huMin : Finset.univ.inf' Finset.univ_nonempty u = u aMin :=
      le_antisymm (Finset.inf'_le u (Finset.mem_univ aMin))
        (Finset.le_inf' Finset.univ_nonempty u hMin)
    have huMax : Finset.univ.sup' Finset.univ_nonempty u = u aMax :=
      le_antisymm (Finset.sup'_le Finset.univ_nonempty u hMax)
        (Finset.le_sup' u (Finset.mem_univ aMax))
    have hzMin : Finset.univ.inf' Finset.univ_nonempty (poolZScore δ u) = poolZScore δ u aMin :=
      le_antisymm (Finset.inf'_le (poolZScore δ u) (Finset.mem_univ aMin))
        (Finset.le_inf' Finset.univ_nonempty (poolZScore δ u) fun b _ ↦
          poolZScore_mono δ u (hMin b (Finset.mem_univ b)))
    have hzMax : Finset.univ.sup' Finset.univ_nonempty (poolZScore δ u) = poolZScore δ u aMax :=
      le_antisymm (Finset.sup'_le Finset.univ_nonempty (poolZScore δ u) fun b _ ↦
        poolZScore_mono δ u (hMax b (Finset.mem_univ b)))
        (Finset.le_sup' (poolZScore δ u) (Finset.mem_univ aMax))
    have hzlt : poolZScore δ u aMin < poolZScore δ u aMax := poolZScore_strictMono δ u hlt
    have hg_pos : 0 < guardedStdDev δ u :=
      guardedStdDev_pos_of_sampleStdDev_pos δ ((sampleStdDev_pos_iff u).mpr ⟨aMin, aMax, hlt.ne⟩)
    rw [rescaleTo100_def, rescaleTo100_def]; dsimp only
    simp only [hzMin, hzMax, huMin, huMax, hzlt.ne', hlt.ne', ↓reduceIte]
    simp only [poolZScore_apply, centerVec_apply]
    field_simp [hg_pos.ne', (sub_pos.mpr hlt).ne']; ring

private lemma rescaleTo100_fin3_of_bounds {u : Fin 3 → ℝ} (h0 : u 2 ≤ u 0) (h1 : u 0 ≤ u 1)
    (hlt : u 2 < u 1) : rescaleTo100 u 0 = 100 * ((u 0 - u 2) / (u 1 - u 2)) := by
  have hmin : Finset.univ.inf' Finset.univ_nonempty u = u 2 := by
    refine le_antisymm (Finset.inf'_le u (Finset.mem_univ 2))
      (Finset.le_inf' Finset.univ_nonempty u fun b _ ↦ ?_)
    fin_cases b <;> first | exact h0 | exact h0.trans h1 | exact le_rfl
  have hmax : Finset.univ.sup' Finset.univ_nonempty u = u 1 := by
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty u fun b _ ↦ ?_)
      (Finset.le_sup' u (Finset.mem_univ 1))
    fin_cases b <;> first | exact h1 | exact le_rfl | exact hlt.le
  rw [rescaleTo100_def]; dsimp only; simp only [hmin, hmax, hlt.ne', ↓reduceIte]

/-- Intergenerational non-stationarity: pools `![15, 0, 100]` and `![15, 9, 19]` share candidate
$x_0 = 15$ at index `0`, yet for every $\delta \in \mathbb{R}$ its raw IMAP aggregate flips sign
and its `[0, 100]` rescaled score drops from `85` to `40`. -/
theorem exists_intergenerational_score_drop_85_to_40 :
    ∃ pool_t pool_next : Fin 3 → ℝ, pool_t 0 = 15 ∧ pool_next 0 = 15 ∧ ∀ δ : ℝ,
      0 < imapAggregate δ (fun _ _ : Unit ↦ 1) (fun _ _ ↦ linearDecPref 0 100)
            (fun x _ ↦ x) pool_t 0 ∧
        imapAggregate δ (fun _ _ : Unit ↦ 1) (fun _ _ ↦ linearDecPref 0 100)
          (fun x _ ↦ x) pool_next 0 < 0 ∧
        rescaleTo100 (imapAggregate δ (fun _ _ : Unit ↦ 1) (fun _ _ ↦ linearDecPref 0 100)
          (fun x _ ↦ x) pool_t) 0 = 85 ∧
        rescaleTo100 (imapAggregate δ (fun _ _ : Unit ↦ 1) (fun _ _ ↦ linearDecPref 0 100)
          (fun x _ ↦ x) pool_next) 0 = 40 := by
  let pool_t : Fin 3 → ℝ := ![15, 0, 100]
  let pool_next : Fin 3 → ℝ := ![15, 9, 19]
  refine ⟨pool_t, pool_next, rfl, rfl, fun δ ↦ ?_⟩
  set u_t : Fin 3 → ℝ := fun b ↦ linearDecPref 0 100 (pool_t b)
  set u_n : Fin 3 → ℝ := fun b ↦ linearDecPref 0 100 (pool_next b)
  have ht : u_t 0 = 85 ∧ u_t 1 = 100 ∧ u_t 2 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [u_t, pool_t, linearDecPref_def]
  have hn : u_n 0 = 85 ∧ u_n 1 = 91 ∧ u_n 2 = 81 := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [u_n, pool_next, linearDecPref_def]
  have hg_t : 0 < guardedStdDev δ u_t :=
    guardedStdDev_pos_of_sampleStdDev_pos δ ((sampleStdDev_pos_iff u_t).mpr ⟨2, 1, by linarith⟩)
  have hg_n : 0 < guardedStdDev δ u_n :=
    guardedStdDev_pos_of_sampleStdDev_pos δ ((sampleStdDev_pos_iff u_n).mpr ⟨2, 1, by linarith⟩)
  have hc_t : 0 < centerVec u_t 0 := by
    rw [centerVec_apply, sampleMean_apply, Fin.sum_univ_three, Fintype.card_fin, ht.1, ht.2.1,
      ht.2.2]; norm_num
  have hc_n : centerVec u_n 0 < 0 := by
    rw [centerVec_apply, sampleMean_apply, Fin.sum_univ_three, Fintype.card_fin, hn.1, hn.2.1,
      hn.2.2]; norm_num
  have hfun_t : imapAggregate δ (fun _ _ : Unit ↦ 1) (fun _ _ ↦ linearDecPref 0 100)
      (fun x _ ↦ x) pool_t = poolZScore δ u_t := funext fun _ ↦ by simp [imapAggregate_def, u_t]
  have hfun_n : imapAggregate δ (fun _ _ : Unit ↦ 1) (fun _ _ ↦ linearDecPref 0 100)
      (fun x _ ↦ x) pool_next = poolZScore δ u_n := funext fun _ ↦ by simp [imapAggregate_def, u_n]
  refine ⟨by rw [hfun_t, poolZScore_apply]; exact div_pos hc_t hg_t,
    by rw [hfun_n, poolZScore_apply]; exact div_neg_of_neg_of_pos hc_n hg_n, ?_, ?_⟩
  · rw [hfun_t, rescaleTo100_poolZScore,
      rescaleTo100_fin3_of_bounds (by linarith) (by linarith) (by linarith), ht.1, ht.2.1, ht.2.2]
    norm_num
  · rw [hfun_n, rescaleTo100_poolZScore,
      rescaleTo100_fin3_of_bounds (by linarith) (by linarith) (by linarith), hn.1, hn.2.1, hn.2.2]
    norm_num

end IntergenerationalNonStationarity

/-! ### Sections 4.3 & 4.4: Re-insertion, feasibility-first ordering, and guarded $\tau$-filter -/

section FrameworkMechanics

/-- Default generation-local first-pass truncation threshold $\tau = 40$. -/
noncomputable def defaultTau : ℝ := 40
lemma defaultTau_def : defaultTau = 40 := rfl
theorem defaultTau_mem_Ioo : defaultTau ∈ Set.Ioo 0 100 := by
  rw [defaultTau_def]; constructor <;> norm_num

/-- Evaluation pool $\mathcal{P}^{\mathrm{ev}}_t = \mathcal{P}_{t-1} \cup \{\mathbf{x}^\dagger\}$
adjoining `xDag` at `none` to population `pop : α → X` on `some`. -/
def reinsertedPool {X α : Type*} (pop : α → X) (xDag : X) : Option α → X :=
  fun o ↦ Option.elim o xDag pop
lemma reinsertedPool_def {X α : Type*} (pop : α → X) (xDag : X) (o : Option α) :
    reinsertedPool pop xDag o = Option.elim o xDag pop := rfl
@[simp, grind =] lemma reinsertedPool_none {X α : Type*} (pop : α → X) (xDag : X) :
    reinsertedPool pop xDag none = xDag := rfl
@[simp, grind =] lemma reinsertedPool_some {X α : Type*} (pop : α → X) (xDag : X) (a : α) :
    reinsertedPool pop xDag (some a) = pop a := rfl
lemma card_option_fin (n : ℕ) : Fintype.card (Option (Fin n)) = n + 1 := by simp

section FeasibilityFirstOrder
variable {X α : Type*}

/-- Feasibility-first preference relation: feasible candidates dominate infeasible candidates, and
ties in feasibility status are ordered by `score a ≤ score b`. -/
def feasibilityFirstLe (Sf : Set X) (pool : α → X) (score : α → ℝ) (a b : α) : Prop :=
  (pool a ∈ Sf → pool b ∈ Sf ∧ score a ≤ score b) ∧ (pool a ∉ Sf → pool b ∉ Sf → score a ≤ score b)
lemma feasibilityFirstLe_def (Sf : Set X) (pool : α → X) (score : α → ℝ) (a b : α) :
    feasibilityFirstLe Sf pool score a b = ((pool a ∈ Sf → pool b ∈ Sf ∧ score a ≤ score b) ∧
      (pool a ∉ Sf → pool b ∉ Sf → score a ≤ score b)) := rfl
@[simp, grind =] lemma feasibilityFirstLe_iff {Sf : Set X} {pool : α → X} {score : α → ℝ}
    {a b : α} : feasibilityFirstLe Sf pool score a b ↔
      (pool a ∈ Sf → pool b ∈ Sf ∧ score a ≤ score b) ∧
        (pool a ∉ Sf → pool b ∉ Sf → score a ≤ score b) := Iff.rfl

/-- Strict feasibility-first preference relation induced by `feasibilityFirstLe`. -/
def feasibilityFirstLt (Sf : Set X) (pool : α → X) (score : α → ℝ) (a b : α) : Prop :=
  feasibilityFirstLe Sf pool score a b ∧ ¬ feasibilityFirstLe Sf pool score b a
lemma feasibilityFirstLt_def (Sf : Set X) (pool : α → X) (score : α → ℝ) (a b : α) :
    feasibilityFirstLt Sf pool score a b =
      (feasibilityFirstLe Sf pool score a b ∧ ¬ feasibilityFirstLe Sf pool score b a) := rfl
@[simp, grind =] lemma feasibilityFirstLt_iff {Sf : Set X} {pool : α → X} {score : α → ℝ}
    {a b : α} : feasibilityFirstLt Sf pool score a b ↔
      feasibilityFirstLe Sf pool score a b ∧ ¬ feasibilityFirstLe Sf pool score b a := Iff.rfl

theorem feasibilityFirstLe_refl (Sf : Set X) (pool : α → X) (score : α → ℝ) (a : α) :
    feasibilityFirstLe Sf pool score a a := ⟨fun ha ↦ ⟨ha, le_rfl⟩, fun _ _ ↦ le_rfl⟩
theorem feasibilityFirstLe_trans {Sf : Set X} {pool : α → X} {score : α → ℝ} {a b c : α}
    (hab : feasibilityFirstLe Sf pool score a b) (hbc : feasibilityFirstLe Sf pool score b c) :
    feasibilityFirstLe Sf pool score a c :=
  ⟨fun ha ↦ ⟨(hbc.1 (hab.1 ha).1).1, (hab.1 ha).2.trans (hbc.1 (hab.1 ha).1).2⟩,
    fun ha hc ↦ (hab.2 ha fun hb ↦ hc (hbc.1 hb).1).trans (hbc.2 (fun hb ↦ hc (hbc.1 hb).1) hc)⟩
theorem feasibilityFirstLe_total (Sf : Set X) (pool : α → X) (score : α → ℝ) (a b : α) :
    feasibilityFirstLe Sf pool score a b ∨ feasibilityFirstLe Sf pool score b a := by
  by_cases ha : pool a ∈ Sf <;> by_cases hb : pool b ∈ Sf
  · exact (le_total (score a) (score b)).imp (fun h ↦ ⟨fun _ ↦ ⟨hb, h⟩, fun hna ↦ (hna ha).elim⟩)
      (fun h ↦ ⟨fun _ ↦ ⟨ha, h⟩, fun hnb ↦ (hnb hb).elim⟩)
  · exact Or.inr ⟨fun hnb ↦ (hb hnb).elim, fun _ hna ↦ (hna ha).elim⟩
  · exact Or.inl ⟨fun hna ↦ (ha hna).elim, fun _ hnb ↦ (hnb hb).elim⟩
  · exact (le_total (score a) (score b)).imp (fun h ↦ ⟨fun hna ↦ (ha hna).elim, fun _ _ ↦ h⟩)
      (fun h ↦ ⟨fun hnb ↦ (hb hnb).elim, fun _ _ ↦ h⟩)
theorem feasibilityFirstLt_of_mem_of_notMem {Sf : Set X} {pool : α → X} {score : α → ℝ}
    {a b : α} (ha : pool a ∉ Sf) (hb : pool b ∈ Sf) : feasibilityFirstLt Sf pool score a b :=
  ⟨⟨fun hna ↦ (ha hna).elim, fun _ hnb ↦ (hnb hb).elim⟩, fun hba ↦ ha (hba.1 hb).1⟩
theorem feasibilityFirstLe_iff_of_mem {Sf : Set X} {pool : α → X} {score : α → ℝ} {a b : α}
    (ha : pool a ∈ Sf) (hb : pool b ∈ Sf) :
    feasibilityFirstLe Sf pool score a b ↔ score a ≤ score b := by simp [ha, hb]
theorem feasibilityFirstLe_iff_of_notMem {Sf : Set X} {pool : α → X} {score : α → ℝ} {a b : α}
    (ha : pool a ∉ Sf) (hb : pool b ∉ Sf) :
    feasibilityFirstLe Sf pool score a b ↔ score a ≤ score b := by simp [ha, hb]
end FeasibilityFirstOrder

section GuardedRetentionAndUpdate
variable {X α R : Type*} [Fintype α] [Fintype R]

/-- Finite subset of pool indices whose decoded candidates lie in the feasible set `Sf`. -/
noncomputable def feasibleFinset (Sf : Set X) (pool : α → X) : Finset α :=
  @Finset.filter α (fun a ↦ pool a ∈ Sf) (Classical.decPred _) Finset.univ
lemma feasibleFinset_def (Sf : Set X) (pool : α → X) : feasibleFinset Sf pool =
    @Finset.filter α (fun a ↦ pool a ∈ Sf) (Classical.decPred _) Finset.univ := rfl
@[simp, grind =] lemma mem_feasibleFinset_iff {Sf : Set X} {pool : α → X} {a : α} :
    a ∈ feasibleFinset Sf pool ↔ pool a ∈ Sf := by rw [feasibleFinset_def, @Finset.mem_filter]; simp
lemma card_feasibleFinset_le_iff {Sf : Set X} {pool : α → X} {nScarce : ℕ} :
    (feasibleFinset Sf pool).card ≤ nScarce ↔
      ∀ S : Finset α, (∀ b ∈ S, pool b ∈ Sf) → S.card ≤ nScarce := by
  refine ⟨fun hle S hS ↦ ?_, fun h ↦ h (feasibleFinset Sf pool) fun _ hb ↦
    mem_feasibleFinset_iff.mp hb⟩
  have hsub : S ⊆ feasibleFinset Sf pool := fun b hb ↦ mem_feasibleFinset_iff.mpr (hS b hb)
  exact (Finset.card_le_card hsub).trans hle

/-- Guarded first-pass $\tau$-retention filter over an evaluation pool, preserving scarce feasible
candidates, the re-inserted incumbent `aDag`, and at least `min (Fintype.card α) nPop` members. -/
noncomputable def retainedFinset [Nonempty α] (τ : ℝ) (nPop nScarce : ℕ)
    (Sf : Set X) (pool : α → X) (s : α → ℝ) (aDag : Option α) : Finset α :=
  let feas := feasibleFinset Sf pool
  let cand := @Finset.filter α
    (fun a ↦ τ < rescaleTo100 s a ∨ (feas.card ≤ nScarce ∧ pool a ∈ Sf) ∨ aDag = some a)
    (Classical.decPred _) Finset.univ
  if cand.card < nPop then Finset.univ else cand
lemma retainedFinset_def [Nonempty α] (τ : ℝ) (nPop nScarce : ℕ)
    (Sf : Set X) (pool : α → X) (s : α → ℝ) (aDag : Option α) :
    retainedFinset τ nPop nScarce Sf pool s aDag = (let feas := feasibleFinset Sf pool
      let cand := @Finset.filter α
        (fun a ↦ τ < rescaleTo100 s a ∨ (feas.card ≤ nScarce ∧ pool a ∈ Sf) ∨ aDag = some a)
        (Classical.decPred _) Finset.univ
      if cand.card < nPop then Finset.univ else cand) := rfl

private lemma mem_retainedFinset_of_disj [Nonempty α] {τ : ℝ} {nPop nScarce : ℕ}
    {Sf : Set X} {pool : α → X} {s : α → ℝ} {aDag : Option α} {a : α}
    (h : τ < rescaleTo100 s a ∨
      ((feasibleFinset Sf pool).card ≤ nScarce ∧ pool a ∈ Sf) ∨ aDag = some a) :
    a ∈ retainedFinset τ nPop nScarce Sf pool s aDag := by
  rw [retainedFinset_def]; dsimp only; split_ifs
  · exact Finset.mem_univ a
  · rw [@Finset.mem_filter]; exact ⟨Finset.mem_univ a, h⟩

theorem retainedFinset_nonempty [Nonempty α] {τ : ℝ} (hτ : τ < 100) (nPop nScarce : ℕ)
    (Sf : Set X) (pool : α → X) (s : α → ℝ) (aDag : Option α) :
    (retainedFinset τ nPop nScarce Sf pool s aDag).Nonempty := by
  obtain ⟨aMax, _, hMax⟩ := Finset.exists_max_image Finset.univ s Finset.univ_nonempty
  have h100 : rescaleTo100 s aMax = 100 :=
    rescaleTo100_eq_100_of_isMax fun b ↦ hMax b (Finset.mem_univ b)
  exact ⟨aMax, mem_retainedFinset_of_disj (Or.inl (h100 ▸ hτ))⟩
theorem min_le_card_retainedFinset [Nonempty α] (τ : ℝ) (nPop nScarce : ℕ)
    (Sf : Set X) (pool : α → X) (s : α → ℝ) (aDag : Option α) :
    min (Fintype.card α) nPop ≤ (retainedFinset τ nPop nScarce Sf pool s aDag).card := by
  rw [retainedFinset_def]; dsimp only; split_ifs with hlt
  · rw [Finset.card_univ]; exact min_le_left _ _
  · exact (min_le_right _ _).trans (not_lt.mp hlt)
theorem le_card_retainedFinset_of_le [Nonempty α] {nPop : ℕ} (h : nPop ≤ Fintype.card α)
    (τ : ℝ) (nScarce : ℕ) (Sf : Set X) (pool : α → X) (s : α → ℝ) (aDag : Option α) :
    nPop ≤ (retainedFinset τ nPop nScarce Sf pool s aDag).card :=
  (min_eq_right h).symm.le.trans (min_le_card_retainedFinset τ nPop nScarce Sf pool s aDag)
theorem mem_retainedFinset_of_aDag [Nonempty α] (τ : ℝ) (nPop nScarce : ℕ)
    (Sf : Set X) (pool : α → X) (s : α → ℝ) {aDag : Option α} {d : α} (hd : aDag = some d) :
    d ∈ retainedFinset τ nPop nScarce Sf pool s aDag :=
  mem_retainedFinset_of_disj (Or.inr (Or.inr hd))
theorem mem_retainedFinset_of_scarce_feasible [Nonempty α] (τ : ℝ) (nPop nScarce : ℕ)
    {Sf : Set X} {pool : α → X} (s : α → ℝ) (aDag : Option α)
    (hscarce : ∀ S : Finset α, (∀ b ∈ S, pool b ∈ Sf) → S.card ≤ nScarce)
    {a : α} (ha : pool a ∈ Sf) : a ∈ retainedFinset τ nPop nScarce Sf pool s aDag :=
  mem_retainedFinset_of_disj (Or.inr (Or.inl ⟨card_feasibleFinset_le_iff.mpr hscarce, ha⟩))
theorem retainedFinset_eq_univ_of_neg [Nonempty α] {τ : ℝ} (hτ : τ < 0) (nPop nScarce : ℕ)
    (Sf : Set X) (pool : α → X) (s : α → ℝ) (aDag : Option α) :
    retainedFinset τ nPop nScarce Sf pool s aDag = Finset.univ := by
  ext a; exact ⟨fun _ ↦ Finset.mem_univ a, fun _ ↦
    mem_retainedFinset_of_disj (Or.inl (lt_of_lt_of_le hτ (rescaleTo100_mem_Icc s a).1))⟩

/-- Within-pool current-best update over retained pool `poolR : R → X` and second-pass scores
`score₂ : R → ℝ`. -/
noncomputable def updateCurrentBest (Sf : Set X) (poolR : R → X) (score₂ : R → ℝ)
    (xDag : Option X) (rDag : Option R) : Option X :=
  let feasR := feasibleFinset Sf poolR
  if h : 0 < feasR.card then
    let rBest := Classical.choose (Finset.exists_max_image feasR score₂ (Finset.card_pos.mp h))
    match rDag with
    | none => some (poolR rBest)
    | some d => @ite (Option X) (poolR d ∈ Sf ∧ score₂ rBest ≤ score₂ d)
          (Classical.propDecidable _) (some (poolR d)) (some (poolR rBest))
  else xDag
lemma updateCurrentBest_def (Sf : Set X) (poolR : R → X) (score₂ : R → ℝ)
    (xDag : Option X) (rDag : Option R) : updateCurrentBest Sf poolR score₂ xDag rDag =
      (let feasR := feasibleFinset Sf poolR
       if h : 0 < feasR.card then
         let rBest :=
           Classical.choose (Finset.exists_max_image feasR score₂ (Finset.card_pos.mp h))
         match rDag with
         | none => some (poolR rBest)
         | some d => @ite (Option X) (poolR d ∈ Sf ∧ score₂ rBest ≤ score₂ d)
               (Classical.propDecidable _) (some (poolR d)) (some (poolR rBest))
       else xDag) := rfl

theorem updateCurrentBest_spec {Sf : Set X} {poolR : R → X} {score₂ : R → ℝ}
    (xDag : Option X) (rDag : Option R) (h : ∃ r : R, poolR r ∈ Sf) :
    ∃ rStar : R, poolR rStar ∈ Sf ∧ updateCurrentBest Sf poolR score₂ xDag rDag =
      some (poolR rStar) ∧ ∀ r : R, poolR r ∈ Sf → score₂ r ≤ score₂ rStar := by
  obtain ⟨r₀, hr₀⟩ := h
  have hpos : 0 < (feasibleFinset Sf poolR).card :=
    Finset.card_pos.mpr ⟨r₀, mem_feasibleFinset_iff.mpr hr₀⟩
  set hex := Finset.exists_max_image (feasibleFinset Sf poolR) score₂ (Finset.card_pos.mp hpos)
  have hrBest_mem : poolR (Classical.choose hex) ∈ Sf :=
    mem_feasibleFinset_iff.mp (Classical.choose_spec hex).1
  have hrBest_max : ∀ r : R, poolR r ∈ Sf → score₂ r ≤ score₂ (Classical.choose hex) :=
    fun r hr ↦ (Classical.choose_spec hex).2 r (mem_feasibleFinset_iff.mpr hr)
  rw [updateCurrentBest_def]; dsimp only; simp only [hpos, ↓reduceDIte]
  cases rDag with
  | none => exact ⟨Classical.choose hex, hrBest_mem, rfl, hrBest_max⟩
  | some d =>
    dsimp only; split_ifs with hd
    · exact ⟨d, hd.1, rfl, fun r hr ↦ (hrBest_max r hr).trans hd.2⟩
    · exact ⟨Classical.choose hex, hrBest_mem, rfl, hrBest_max⟩
theorem updateCurrentBest_isSome_of_exists_mem {Sf : Set X} {poolR : R → X} {score₂ : R → ℝ}
    (xDag : Option X) (rDag : Option R) (h : ∃ r : R, poolR r ∈ Sf) :
    (updateCurrentBest Sf poolR score₂ xDag rDag).isSome := by
  obtain ⟨_, _, hEq, _⟩ := updateCurrentBest_spec xDag rDag h; rw [hEq]; rfl
theorem updateCurrentBest_mem_of_mem {Sf : Set X} {poolR : R → X} {score₂ : R → ℝ}
    {xDag : Option X} {rDag : Option R} (hxDag : ∀ x, xDag = some x → x ∈ Sf) :
    ∀ x', updateCurrentBest Sf poolR score₂ xDag rDag = some x' → x' ∈ Sf := by
  intro x' hx'; by_cases hex : ∃ r : R, poolR r ∈ Sf
  · obtain ⟨rStar, hr, hEq, _⟩ := updateCurrentBest_spec xDag rDag hex
    rw [hEq] at hx'; injection hx' with h'; exact h' ▸ hr
  · have hnp : ¬ 0 < (feasibleFinset Sf poolR).card := fun hpos ↦ by
      obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos; exact hex ⟨r, mem_feasibleFinset_iff.mp hr⟩
    rw [updateCurrentBest_def] at hx'; dsimp only at hx'
    simp only [hnp, ↓reduceDIte] at hx'; exact hxDag x' hx'
theorem updateCurrentBest_eq_of_not_lt {Sf : Set X} {poolR : R → X} {score₂ : R → ℝ}
    (xDag : Option X) {d : R} (hd_mem : poolR d ∈ Sf)
    (hmax : ∀ r : R, poolR r ∈ Sf → score₂ r ≤ score₂ d) :
    updateCurrentBest Sf poolR score₂ xDag (some d) = some (poolR d) := by
  have hpos : 0 < (feasibleFinset Sf poolR).card :=
    Finset.card_pos.mpr ⟨d, mem_feasibleFinset_iff.mpr hd_mem⟩
  set hex := Finset.exists_max_image (feasibleFinset Sf poolR) score₂ (Finset.card_pos.mp hpos)
  have hd : poolR d ∈ Sf ∧ score₂ (Classical.choose hex) ≤ score₂ d :=
    ⟨hd_mem, hmax _ (mem_feasibleFinset_iff.mp (Classical.choose_spec hex).1)⟩
  rw [updateCurrentBest_def]; dsimp only; simp only [hpos, ↓reduceDIte]
  split_ifs with hcond
  · rfl
  · exact (hcond hd).elim
end GuardedRetentionAndUpdate
end FrameworkMechanics

/-! ### Section 4.5: Three-zone constraint-violation preference function and search aggregate -/

section ConstraintViolationPreference

/-- Default search-time constraint-violation weight $w_{\mathrm{cv}} = 0.50$. -/
noncomputable def defaultWcv : ℝ := 1 / 2
lemma defaultWcv_def : defaultWcv = 1 / 2 := rfl
theorem defaultWcv_pos : 0 < defaultWcv := by rw [defaultWcv_def]; norm_num
theorem defaultWcv_mem_Ioo : defaultWcv ∈ Set.Ioo 0 1 := by
  rw [defaultWcv_def]; constructor <;> norm_num

/-- Default numerical feasibility tolerance $\varepsilon = 10^{-6}$. -/
noncomputable def defaultCvEps : ℝ := (10 : ℝ)⁻¹ ^ 6
lemma defaultCvEps_def : defaultCvEps = (10 : ℝ)⁻¹ ^ 6 := rfl
theorem defaultCvEps_pos : 0 < defaultCvEps := by rw [defaultCvEps_def]; positivity

/-- Default Zone-3 penalty scale factor $k = 2.0$. -/
noncomputable def defaultTailK : ℝ := 2
lemma defaultTailK_def : defaultTailK = 2 := rfl
theorem defaultTailK_pos : 0 < defaultTailK := by rw [defaultTailK_def]; norm_num

/-- Default Zone-3 penalty shape exponent $p = 1.5$. -/
noncomputable def defaultTailP : ℝ := 3 / 2
lemma defaultTailP_def : defaultTailP = 3 / 2 := rfl
theorem defaultTailP_pos : 0 < defaultTailP := by rw [defaultTailP_def]; norm_num

/-- Rescaled substantive weight $\tilde{w}_{k,i} = (1 - w_{\mathrm{cv}}) w_{k,i}$. -/
noncomputable def rescaledWeight {κ ι : Type*} (wCv : ℝ) (w : κ → ι → ℝ) (k : κ) (i : ι) : ℝ :=
  (1 - wCv) * w k i
lemma rescaledWeight_def {κ ι : Type*} (wCv : ℝ) (w : κ → ι → ℝ) :
    rescaledWeight wCv w = fun k i ↦ (1 - wCv) * w k i := rfl
@[simp, grind =] lemma rescaledWeight_apply {κ ι : Type*} (wCv : ℝ) (w : κ → ι → ℝ)
    (k : κ) (i : ι) : rescaledWeight wCv w k i = (1 - wCv) * w k i := rfl
lemma rescaledWeight_nonneg {κ ι : Type*} {wCv : ℝ} {w : κ → ι → ℝ}
    (hwCv : wCv ≤ 1) (hw : ∀ k i, 0 ≤ w k i) (k : κ) (i : ι) :
    0 ≤ rescaledWeight wCv w k i := mul_nonneg (sub_nonneg.mpr hwCv) (hw k i)
theorem sum_rescaledWeight_add_eq_one {κ ι : Type*} [Fintype κ] [Fintype ι] (wCv : ℝ)
    {w : κ → ι → ℝ} (hw : IsNormalizedWeightMatrix w) :
    (∑ k, ∑ i, rescaledWeight wCv w k i) + wCv = 1 := by
  rcases isNormalizedWeightMatrix_iff.mp hw with ⟨_, hsum⟩
  simp only [rescaledWeight_apply, ← Finset.mul_sum, hsum]; ring

/-- Three-zone step-decay constraint-violation preference function $p_{\mathrm{cv}}$, mapping
feasible candidates ($\bar{v} \le 0$) to `100`, near-boundary violations ($0 < \bar{v} \le
\varepsilon$) to `10`, and larger violations ($\bar{v} > \varepsilon$) to
$10 / (1 + k (\bar{v} - \varepsilon)^p)$. -/
noncomputable def cvPref (ε k p vBar : ℝ) : ℝ :=
  if vBar ≤ 0 then 100 else if vBar ≤ ε then 10 else 10 / (1 + k * (vBar - ε) ^ p)
lemma cvPref_def (ε k p vBar : ℝ) : cvPref ε k p vBar =
    (if vBar ≤ 0 then 100 else if vBar ≤ ε then 10 else 10 / (1 + k * (vBar - ε) ^ p)) := rfl
lemma cvPref_of_nonpos {ε k p vBar : ℝ} (hv : vBar ≤ 0) : cvPref ε k p vBar = 100 := by
  rw [cvPref_def]; simp only [hv, ↓reduceIte]
@[simp] lemma cvPref_zero (ε k p : ℝ) : cvPref ε k p 0 = 100 := cvPref_of_nonpos le_rfl
lemma cvPref_of_mem_Ioc {ε k p vBar : ℝ} (hv : vBar ∈ Set.Ioc 0 ε) : cvPref ε k p vBar = 10 := by
  rw [cvPref_def]; simp only [not_le.mpr hv.1, hv.2, ↓reduceIte]
lemma cvPref_of_gt {ε k p vBar : ℝ} (hε : 0 < ε) (hv : ε < vBar) :
    cvPref ε k p vBar = 10 / (1 + k * (vBar - ε) ^ p) := by
  rw [cvPref_def]; simp only [not_le.mpr (hε.trans hv), not_le.mpr hv, ↓reduceIte]

theorem tendsto_cvPref_nhdsWithin_zero_right {ε k p : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (cvPref ε k p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 10) := by
  refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
  refine Filter.eventuallyEq_of_mem (inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds hε)) ?_
  exact fun x hx ↦ (cvPref_of_mem_Ioc ⟨hx.1, hx.2.le⟩).symm
theorem cvPref_zero_sub_ten (ε k p : ℝ) : cvPref ε k p 0 - 10 = 90 := by rw [cvPref_zero]; norm_num
theorem not_continuousWithinAt_cvPref_zero {ε k p : ℝ} (hε : 0 < ε) :
    ¬ ContinuousWithinAt (cvPref ε k p) (Set.Ici 0) 0 := fun hc ↦ by
  have heq := tendsto_nhds_unique (hc.mono Set.Ioi_subset_Ici_self)
    (tendsto_cvPref_nhdsWithin_zero_right hε)
  rw [cvPref_zero] at heq; norm_num at heq

theorem continuousOn_cvPref {ε k p : ℝ} (hε : 0 < ε) (hk : 0 < k) (hp : 0 < p) :
    ContinuousOn (cvPref ε k p) (Set.Ioi 0) := by
  let g : ℝ → ℝ := fun x ↦ 10 / (1 + k * (max x ε - ε) ^ p)
  have hbase : Continuous fun x : ℝ ↦ max x ε - ε :=
    (continuous_id.max continuous_const).sub continuous_const
  have hden : Continuous fun x : ℝ ↦ 1 + k * (max x ε - ε) ^ p :=
    continuous_const.add (continuous_const.mul (hbase.rpow_const fun _ ↦ Or.inr hp.le))
  have hne : ∀ x : ℝ, 1 + k * (max x ε - ε) ^ p ≠ 0 := fun x ↦ by
    linarith [mul_nonneg hk.le (Real.rpow_nonneg (sub_nonneg.mpr (le_max_right x ε)) p)]
  have hg : Continuous g := continuous_const.div hden hne
  refine hg.continuousOn.congr fun x hx ↦ ?_
  rcases le_or_gt x ε with hle | hgt
  · rw [cvPref_of_mem_Ioc ⟨hx, hle⟩]
    simp only [g, max_eq_right hle, sub_self, Real.zero_rpow hp.ne', mul_zero, add_zero, div_one]
  · rw [cvPref_of_gt hε hgt]; simp only [g, max_eq_left hgt.le]

theorem cvPref_lt_ten_of_gt {ε k p vBar : ℝ} (hε : 0 < ε) (hk : 0 < k) (hv : ε < vBar) :
    cvPref ε k p vBar < 10 := by
  rw [cvPref_of_gt hε hv]
  have hpos : 0 < k * (vBar - ε) ^ p := mul_pos hk (Real.rpow_pos_of_pos (sub_pos.mpr hv) p)
  exact div_lt_self (by norm_num) (by linarith)
theorem cvPref_mem_Ioc {ε k p : ℝ} (hε : 0 < ε) (hk : 0 < k) (vBar : ℝ) :
    0 < cvPref ε k p vBar ∧ cvPref ε k p vBar ≤ 100 := by
  rcases le_or_gt vBar 0 with hv0 | hv0
  · rw [cvPref_of_nonpos hv0]; exact ⟨by norm_num, le_rfl⟩
  · rcases le_or_gt vBar ε with hvε | hvε
    · rw [cvPref_of_mem_Ioc ⟨hv0, hvε⟩]; constructor <;> norm_num
    · have hlt := cvPref_lt_ten_of_gt (p := p) hε hk hvε
      rw [cvPref_of_gt hε hvε] at hlt ⊢
      have hpos : 0 < k * (vBar - ε) ^ p := mul_pos hk (Real.rpow_pos_of_pos (sub_pos.mpr hvε) p)
      exact ⟨div_pos (by norm_num) (by linarith), by linarith⟩
theorem strictAntiOn_cvPref {ε k p : ℝ} (hε : 0 < ε) (hk : 0 < k) (hp : 0 < p) :
    StrictAntiOn (cvPref ε k p) (Set.Ioi ε) := by
  intro x hx y hy hxy; rw [cvPref_of_gt hε hx, cvPref_of_gt hε hy]
  have hx_sub : 0 < x - ε := sub_pos.mpr hx
  have hrpow := Real.rpow_lt_rpow hx_sub.le (sub_lt_sub_right hxy ε) hp
  have hkx : 0 < k * (x - ε) ^ p := mul_pos hk (Real.rpow_pos_of_pos hx_sub p)
  have hmul : k * (x - ε) ^ p < k * (y - ε) ^ p := mul_lt_mul_of_pos_left hrpow hk
  exact div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
theorem antitoneOn_cvPref {ε k p : ℝ} (hε : 0 < ε) (hk : 0 < k) (hp : 0 < p) :
    AntitoneOn (cvPref ε k p) (Set.Ici 0) := by
  intro x hx y _ hxy; rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hx_pos
    · rw [cvPref_zero]; exact (cvPref_mem_Ioc hε hk y).2
    · rcases le_or_gt y ε with hyε | hyε
      · rw [cvPref_of_mem_Ioc ⟨hx_pos, hlt.le.trans hyε⟩,
          cvPref_of_mem_Ioc ⟨hx_pos.trans hlt, hyε⟩]
      · rcases le_or_gt x ε with hxε | hxε
        · rw [cvPref_of_mem_Ioc ⟨hx_pos, hxε⟩]; exact (cvPref_lt_ten_of_gt hε hk hyε).le
        · exact (strictAntiOn_cvPref hε hk hp hxε hyε hlt).le

section SearchAggregate
variable {X κ ι α : Type*} [Fintype κ] [Fintype ι] [Fintype α]

/-- Search-time IMAP aggregate $A_{\mathrm{search}}(\mathbf{x}) = \sum_{m,i} \tilde{w}_{m,i}
z_{m,i}(\mathbf{x}) + w_{\mathrm{cv}} z_{\mathrm{cv}}(\mathbf{x})$. -/
noncomputable def searchAggregate (δ wCv ε k p : ℝ) (w : κ → ι → ℝ)
    (pref : κ → ι → ℝ → ℝ) (F : X → ι → ℝ) (vBar : X → ℝ) (pool : α → X) (a : α) : ℝ :=
  (∑ m, ∑ i, rescaledWeight wCv w m i * poolZScore δ (fun b ↦ pref m i (F (pool b) i)) a) +
    wCv * poolZScore δ (fun b ↦ cvPref ε k p (vBar (pool b))) a
lemma searchAggregate_def (δ wCv ε k p : ℝ) (w : κ → ι → ℝ)
    (pref : κ → ι → ℝ → ℝ) (F : X → ι → ℝ) (vBar : X → ℝ) (pool : α → X) (a : α) :
    searchAggregate δ wCv ε k p w pref F vBar pool a =
      (∑ m, ∑ i, rescaledWeight wCv w m i * poolZScore δ (fun b ↦ pref m i (F (pool b) i)) a) +
        wCv * poolZScore δ (fun b ↦ cvPref ε k p (vBar (pool b))) a := rfl
theorem searchAggregate_eq (δ wCv ε k p : ℝ) (w : κ → ι → ℝ)
    (pref : κ → ι → ℝ → ℝ) (F : X → ι → ℝ) (vBar : X → ℝ) (pool : α → X) (a : α) :
    searchAggregate δ wCv ε k p w pref F vBar pool a = (1 - wCv) * imapAggregate δ w pref F pool a +
      wCv * poolZScore δ (fun b ↦ cvPref ε k p (vBar (pool b))) a := by
  rw [searchAggregate_def, imapAggregate_def]
  simp only [rescaledWeight_apply, mul_assoc, ← Finset.mul_sum]
theorem cvZScore_eq_zero_of_all_feasible (δ ε k p : ℝ) {vBar : X → ℝ} {pool : α → X}
    (hfeas : ∀ b : α, vBar (pool b) ≤ 0) (a : α) :
    poolZScore δ (fun b ↦ cvPref ε k p (vBar (pool b))) a = 0 := by
  have hconst : (fun b ↦ cvPref ε k p (vBar (pool b))) = fun _ : α ↦ (100 : ℝ) :=
    funext fun b ↦ cvPref_of_nonpos (hfeas b)
  rw [hconst, poolZScore_const]
theorem searchAggregate_of_all_feasible (δ wCv ε k p : ℝ) (w : κ → ι → ℝ)
    (pref : κ → ι → ℝ → ℝ) (F : X → ι → ℝ) {vBar : X → ℝ} {pool : α → X}
    (hfeas : ∀ b : α, vBar (pool b) ≤ 0) (a : α) :
    searchAggregate δ wCv ε k p w pref F vBar pool a =
      (1 - wCv) * imapAggregate δ w pref F pool a := by
  rw [searchAggregate_eq, cvZScore_eq_zero_of_all_feasible δ ε k p hfeas a, mul_zero, add_zero]
theorem searchAggregate_lt_iff_of_all_feasible (δ : ℝ) {wCv : ℝ} (hwCv : wCv < 1)
    (ε k p : ℝ) (w : κ → ι → ℝ) (pref : κ → ι → ℝ → ℝ) (F : X → ι → ℝ)
    {vBar : X → ℝ} {pool : α → X} (hfeas : ∀ c : α, vBar (pool c) ≤ 0) (a b : α) :
    searchAggregate δ wCv ε k p w pref F vBar pool a <
        searchAggregate δ wCv ε k p w pref F vBar pool b ↔
      imapAggregate δ w pref F pool a < imapAggregate δ w pref F pool b := by
  rw [searchAggregate_of_all_feasible δ wCv ε k p w pref F hfeas a,
    searchAggregate_of_all_feasible δ wCv ε k p w pref F hfeas b]
  exact ⟨fun h ↦ lt_of_mul_lt_mul_left h (sub_nonneg.mpr hwCv.le),
    fun h ↦ mul_lt_mul_of_pos_left h (sub_pos.mpr hwCv)⟩
theorem cvZScore_strictAnti_in_zone3 (δ : ℝ) {ε k p : ℝ} (hε : 0 < ε) (hk : 0 < k) (hp : 0 < p)
    {vBar : X → ℝ} {pool : α → X} {a b : α}
    (ha : ε < vBar (pool a)) (hab : vBar (pool a) < vBar (pool b)) :
    poolZScore δ (fun c ↦ cvPref ε k p (vBar (pool c))) b <
      poolZScore δ (fun c ↦ cvPref ε k p (vBar (pool c))) a :=
  poolZScore_strictMono δ _ (strictAntiOn_cvPref hε hk hp ha (ha.trans hab) hab)
end SearchAggregate
end ConstraintViolationPreference

/-! ### Section 4.5: Bimodal feasible-group $z$-scores, Samuelson bounds, and `Fin 300` witness -/

section BimodalAndSamuelson
variable {X α : Type*} [Fintype α]

theorem bimodal_cvPref_sampleStdDev_eq (S : Finset α) (ε k p : ℝ) {vBar : X → ℝ} {pool : α → X}
    (hS : ∀ b ∈ S, vBar (pool b) = 0) (hSc : ∀ b ∉ S, vBar (pool b) ∈ Set.Ioc 0 ε) :
    sampleStdDev (fun b ↦ cvPref ε k p (vBar (pool b))) =
      90 * √((S.card : ℝ) * ((Fintype.card α - S.card : ℕ) : ℝ)) / (Fintype.card α : ℝ) := by
  have huS : ∀ b ∈ S, cvPref ε k p (vBar (pool b)) = 100 := fun b hb ↦ by simp [hS b hb]
  have huSc : ∀ b ∉ S, cvPref ε k p (vBar (pool b)) = 10 := fun b hb ↦ cvPref_of_mem_Ioc (hSc b hb)
  rw [bimodal_sampleStdDev_eq S 100 10 huS huSc]
  have habs : |(100 : ℝ) - 10| = 90 := by norm_num
  rw [habs]; ring
theorem bimodal_cvPref_poolZScore_zero_eq (S : Finset α) (ε k p : ℝ) {vBar : X → ℝ} {pool : α → X}
    (hq_pos : 0 < S.card) (hq_lt : S.card < Fintype.card α) (hS : ∀ b ∈ S, vBar (pool b) = 0)
    (hSc : ∀ b ∉ S, vBar (pool b) ∈ Set.Ioc 0 ε) {a : α} (ha : a ∈ S) :
    poolZScore 0 (fun b ↦ cvPref ε k p (vBar (pool b))) a =
      √(((Fintype.card α - S.card : ℕ) : ℝ) / (S.card : ℝ)) := by
  have huS : ∀ b ∈ S, cvPref ε k p (vBar (pool b)) = 100 := fun b hb ↦ by simp [hS b hb]
  have huSc : ∀ b ∉ S, cvPref ε k p (vBar (pool b)) = 10 := fun b hb ↦ cvPref_of_mem_Ioc (hSc b hb)
  rw [poolZScore_zero]
  exact bimodal_centerVec_div_sampleStdDev_eq S huS huSc hq_pos hq_lt (by norm_num) ha
theorem bimodal_cvPref_poolZScore_eq_of_le (S : Finset α) {δ : ℝ} (ε k p : ℝ) {vBar : X → ℝ}
    {pool : α → X} (hq_pos : 0 < S.card) (hq_lt : S.card < Fintype.card α)
    (hS : ∀ b ∈ S, vBar (pool b) = 0) (hSc : ∀ b ∉ S, vBar (pool b) ∈ Set.Ioc 0 ε)
    (hδ : δ ≤ 90 * √((S.card : ℝ) * ((Fintype.card α - S.card : ℕ) : ℝ)) / (Fintype.card α : ℝ))
    {a : α} (ha : a ∈ S) : poolZScore δ (fun b ↦ cvPref ε k p (vBar (pool b))) a =
      √(((Fintype.card α - S.card : ℕ) : ℝ) / (S.card : ℝ)) := by
  have hsd : δ ≤ sampleStdDev (fun b ↦ cvPref ε k p (vBar (pool b))) := by
    rwa [bimodal_cvPref_sampleStdDev_eq S ε k p hS hSc]
  rw [poolZScore_eq_div_sampleStdDev hsd, ← poolZScore_zero]
  exact bimodal_cvPref_poolZScore_zero_eq S ε k p hq_pos hq_lt hS hSc ha
theorem bimodal_cvPref_poolZScore_le (S : Finset α) (δ ε k p : ℝ) {vBar : X → ℝ} {pool : α → X}
    (hq_pos : 0 < S.card) (hq_lt : S.card < Fintype.card α) (hS : ∀ b ∈ S, vBar (pool b) = 0)
    (hSc : ∀ b ∉ S, vBar (pool b) ∈ Set.Ioc 0 ε) {a : α} (ha : a ∈ S) :
    poolZScore δ (fun b ↦ cvPref ε k p (vBar (pool b))) a ≤
      √(((Fintype.card α - S.card : ℕ) : ℝ) / (S.card : ℝ)) := by
  set u : α → ℝ := fun b ↦ cvPref ε k p (vBar (pool b))
  have hq_real : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hq_pos
  have hnq_real : (0 : ℝ) < ((Fintype.card α - S.card : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hq_lt)
  have hcard_real : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr (lt_trans hq_pos hq_lt)
  have hsd_pos : 0 < sampleStdDev u := by
    rw [bimodal_cvPref_sampleStdDev_eq S ε k p hS hSc]
    exact div_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos hq_real hnq_real))) hcard_real
  have huS : ∀ b ∈ S, u b = 100 := fun b hb ↦ by simp [u, hS b hb]
  have huSc : ∀ b ∉ S, u b = 10 := fun b hb ↦ cvPref_of_mem_Ioc (hSc b hb)
  have hc_nonneg : 0 ≤ centerVec u a := by
    rw [bimodal_centerVec_mem_eq S 100 10 huS huSc ha]
    exact div_nonneg (mul_nonneg hnq_real.le (by norm_num)) hcard_real.le
  calc poolZScore δ u a = centerVec u a / guardedStdDev δ u := poolZScore_apply δ u a
    _ ≤ centerVec u a / sampleStdDev u :=
          div_le_div_of_nonneg_left hc_nonneg hsd_pos (sampleStdDev_le_guardedStdDev δ u)
    _ = poolZScore 0 u a := (poolZScore_zero u a).symm
    _ = √(((Fintype.card α - S.card : ℕ) : ℝ) / (S.card : ℝ)) :=
          bimodal_cvPref_poolZScore_zero_eq S ε k p hq_pos hq_lt hS hSc ha

/-- Sharp population Samuelson bound: for all $\delta \in \mathbb{R}$,
$|z_a| \le \sqrt{|\alpha| - 1}$. -/
theorem abs_poolZScore_le_sqrt_card_sub_one (δ : ℝ) (u : α → ℝ) (a : α) :
    |poolZScore δ u a| ≤ √((Fintype.card α - 1 : ℕ) : ℝ) := by
  rcases eq_or_lt_of_le (sampleStdDev_nonneg u) with h0 | hpos
  · rw [poolZScore_of_sampleStdDev_eq_zero δ h0.symm a, abs_zero]; exact Real.sqrt_nonneg _
  · have hg : sampleStdDev u ≤ guardedStdDev δ u := sampleStdDev_le_guardedStdDev δ u
    have hle : |poolZScore δ u a| ≤ |centerVec u a / sampleStdDev u| := by
      rw [poolZScore_apply, abs_div, abs_div, abs_of_pos (lt_of_lt_of_le hpos hg), abs_of_pos hpos]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hpos hg
    exact hle.trans (abs_centerVec_div_sampleStdDev_le u a)
theorem poolZScore_le_sqrt_card_sub_one (δ : ℝ) (u : α → ℝ) (a : α) :
    poolZScore δ u a ≤ √((Fintype.card α - 1 : ℕ) : ℝ) :=
  (le_abs_self _).trans (abs_poolZScore_le_sqrt_card_sub_one δ u a)
theorem abs_besselZScore_le_card_sub_one_div_sqrt (u : α → ℝ) (a : α) :
    |centerVec u a / unbiasedSampleStdDev u| ≤
      ((Fintype.card α - 1 : ℕ) : ℝ) / √(Fintype.card α : ℝ) :=
  abs_centerVec_div_unbiasedSampleStdDev_le u a

/-- Bimodal violation profile on the benchmark pool size $n_{\mathrm{ev}} = 300$: candidate `0` is
feasible ($\bar{v} = 0$) and all $299$ remaining candidates carry Zone-2 violation $10^{-7}$. -/
noncomputable def benchmarkBimodalViol : Fin 300 → ℝ := fun i ↦ if i = 0 then 0 else (10 : ℝ)⁻¹ ^ 7
lemma benchmarkBimodalViol_def (i : Fin 300) :
    benchmarkBimodalViol i = (if i = 0 then 0 else (10 : ℝ)⁻¹ ^ 7) := rfl

theorem errata_cvZScore_exceeds_bessel_bound_fin300 :
    let u : Fin 300 → ℝ :=
      fun i ↦ cvPref defaultCvEps defaultTailK defaultTailP (benchmarkBimodalViol i)
    benchmarkBimodalViol 0 = 0 ∧
      (∀ i : Fin 300, i ≠ 0 → benchmarkBimodalViol i ∈ Set.Ioc 0 defaultCvEps) ∧
      defaultRegDelta ≤ sampleStdDev u ∧ poolZScore defaultRegDelta u 0 = √(299 : ℝ) ∧
      ((300 - 1 : ℕ) : ℝ) / √(300 : ℝ) < poolZScore defaultRegDelta u 0 := by
  intro u
  have h0 : benchmarkBimodalViol 0 = 0 := by simp [benchmarkBimodalViol_def]
  have hne : ∀ i : Fin 300, i ≠ 0 → benchmarkBimodalViol i ∈ Set.Ioc 0 defaultCvEps := fun i hi ↦ by
    rw [benchmarkBimodalViol_def, defaultCvEps_def]; simp only [hi, ↓reduceIte]
    constructor <;> norm_num
  have hS : ∀ b ∈ ({(0 : Fin 300)} : Finset (Fin 300)), id (benchmarkBimodalViol b) = 0 := by
    intro b hb; rw [Finset.mem_singleton] at hb; simpa [hb] using h0
  have hSc : ∀ b ∉ ({(0 : Fin 300)} : Finset (Fin 300)),
      id (benchmarkBimodalViol b) ∈ Set.Ioc 0 defaultCvEps := by
    intro b hb; rw [Finset.mem_singleton] at hb; exact hne b hb
  have hsd_eq : sampleStdDev u = 90 * √((1 : ℝ) * 299) / 300 := by
    simpa [u] using bimodal_cvPref_sampleStdDev_eq ({(0 : Fin 300)} : Finset (Fin 300))
      defaultCvEps defaultTailK defaultTailP (vBar := id) (pool := benchmarkBimodalViol) hS hSc
  have hsqrt_ge_one : (1 : ℝ) ≤ √((1 : ℝ) * 299) :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num)
  have hδ : defaultRegDelta ≤ sampleStdDev u := by
    rw [defaultRegDelta_def, hsd_eq]
    calc (10 : ℝ)⁻¹ ^ 6 ≤ 90 * 1 / 300 := by norm_num
      _ ≤ 90 * √((1 : ℝ) * 299) / 300 := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsqrt_ge_one (by norm_num)) (by norm_num)
  have hz : poolZScore defaultRegDelta u 0 = √(299 : ℝ) := by
    have h := bimodal_cvPref_poolZScore_eq_of_le ({(0 : Fin 300)} : Finset (Fin 300))
      defaultCvEps defaultTailK defaultTailP (δ := defaultRegDelta) (vBar := id)
      (pool := benchmarkBimodalViol) (by simp) (by simp) hS hSc
      (by simpa [hsd_eq] using hδ) (Finset.mem_singleton_self 0)
    simpa [u] using h
  refine ⟨h0, hne, hδ, hz, ?_⟩
  rw [hz]; simpa using card_sub_one_div_sqrt_lt_sqrt_sub_one (n := 300) (by decide)
end BimodalAndSamuelson
end Papers.arxiv_2607_17304
