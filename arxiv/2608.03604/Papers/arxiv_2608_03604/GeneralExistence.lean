module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Dooley, Camden Kilton, Brynley
   Needham, Graham Walther, Todd R. Young, "Population Structures with Positive Feedback and
   Asymmetric Division", arXiv:2608.03604 (v1), https://arxiv.org/abs/2608.03604v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03604.CellEmbedding
public import Papers.arxiv_2608_03604.ClusterFlow

import Mathlib.Analysis.Convex.StdSimplex
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# General Existence of ODE-Solving Perfectly Clustered Solutions

This module proves the repaired version of Theorem 2.5 of
*Population Structures with Positive Feedback and Asymmetric Division* by Gabriel Dooley, Camden
Kilton, Brynley Needham, Graham Walther, and Todd R. Young (`arXiv:2608.03604v1`) under standard
Lean axioms:

- `Papers.arxiv_2608_03604.exists_modePCS_clusterODE`: for any region parameters
  $0 < s_1 < s_2 < r_1 < r_2 < 1$, any $1 \le p \le q$, and any feedback $\rho$ satisfying
  `HasPositiveClusterSpeed ρ p q` (in particular, all positive feedbacks `IsPositiveFeedback ρ` and
  all feedbacks with $\rho(I) > -1$ on $[0, 1]$), there exist $g \in [0, 1)$, $\tau > 0$, a
  $\tau$-periodic trajectory `X : ℝ → ClusterState p q`, and a one-cycle ODE segment `X_cycle`
  forming a mode $p:q$ PCS (`IsModePCSCycle`, `IsModePCS`) solving the piecewise-smooth cluster
  ODE `Eq. 3` (`IsClusterODESolutionOn`).
- `Papers.arxiv_2608_03604.exists_modePCS_clusterODE_of_positiveFeedback`: specialization to
  `IsPositiveFeedback ρ`.
- `Papers.arxiv_2608_03604.exists_modePCS_clusterODE_of_gt_neg_one`: specialization to arbitrary
  feedbacks bounded strictly below by $-1$ on $[0, 1]$.
- `Papers.arxiv_2608_03604.exists_modePCS_cell_embedding`: existence of embedded $m(p+q)$-cell
  solutions (`IsCellPopulationSol`) under both `.fixed` ($\mathbf{c_f}$) and `.switching`
  ($\mathbf{c_s}$) realizing `IsCellEventClose` for every cohort event spec in `(0, τ)`.

## Source correspondence

- `Asymmetric_Positive_Feedback.tex` (Section 2.2, lines 743–768):
  - Theorem 2.5: `exists_modePCS_clusterODE`,
    `exists_modePCS_clusterODE_of_positiveFeedback`, `exists_modePCS_clusterODE_of_gt_neg_one`,
    `exists_modePCS_cell_embedding`.

## Formalization Notes

- Theorem 2.5 (`Asymmetric_Positive_Feedback.tex:743-746`) omits the velocity-positivity
  hypothesis `HasPositiveClusterSpeed ρ p q` (or $\rho(I) > -1$ on $[0, 1]$): `Errata.lean`
  proves the counterexample $\rho(x) = -6x$ for `defaultRegionParams` with $p = 1, q = 2$, while
  `exists_modePCS_clusterODE` proves the repaired theorem under `HasPositiveClusterSpeed ρ p q`.
-/

public section

namespace Papers.arxiv_2608_03604

section SimplexHelpers

private def stdSimplexSet (q : ℕ) : Set (Fin q → ℝ) :=
  Set.range (fun t : Convexity.StdSimplex ℝ (Fin q) ↦ (t.weights : Fin q → ℝ))

private lemma isCompact_stdSimplexSet (q : ℕ) : IsCompact (stdSimplexSet q) :=
  isCompact_range
    (Convexity.StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ (Fin q)).continuous

private lemma convex_stdSimplexSet (q : ℕ) : Convex ℝ (stdSimplexSet q) := by
  rw [stdSimplexSet, Convexity.StdSimplex.range_toFun_comp_weights]
  rintro x hx y hy a b ha hb hab
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hx hy ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2, hy.2]
  linarith

private lemma nonempty_stdSimplexSet {q : ℕ} (hq : 0 < q) : (stdSimplexSet q).Nonempty :=
  ⟨_, ⟨Convexity.StdSimplex.single (R := ℝ) (⟨0, hq⟩ : Fin q), rfl⟩⟩

private lemma stdSimplexSet_sum_eq_one {q : ℕ} {y : Fin q → ℝ} (hy : y ∈ stdSimplexSet q) :
    ∑ i : Fin q, y i = 1 := by
  rcases hy with ⟨t, rfl⟩
  exact t.total_of_fintype

end SimplexHelpers

/-! ### Main Existence Theorems (Section 2.2, Repaired Theorem 2.5) -/

/-- **Existence of an ODE-solving mode $p:q$ Perfectly Clustered Solution (repaired Theorem 2.5)**:
for any region parameters $0 < s_1 < s_2 < r_1 < r_2 < 1$, any $1 \le p \le q$, and any feedback
$\rho$ satisfying the standing positive-velocity condition `HasPositiveClusterSpeed ρ p q`, there
exist a mother reset position $g \in [0, 1)$, a fundamental period $\tau > 0$, a $\tau$-periodic
cluster trajectory `X : ℝ → ClusterState p q`, and a one-cycle trajectory `X_cycle` on $[0, \tau]$
forming a mode $p:q$ PCS (`IsModePCSCycle`, `IsModePCS`) solving the cluster ODE
(`IsClusterODESolutionOn P ρ X_cycle 0 τ`), with $g > 0$ when $p < q$. -/
theorem exists_modePCS_clusterODE (P : RegionParams) (ρ : ℝ → ℝ) {p q : ℕ}
    (hp : 1 ≤ p) (hpq : p ≤ q) (hspeed : HasPositiveClusterSpeed ρ p q) :
    ∃ g ∈ Set.Ico (0 : ℝ) 1, ∃ τ : ℝ, 0 < τ ∧ ∃ X X_cycle : ℝ → ClusterState p q,
      IsModePCSCycle P ρ p q g τ X X_cycle ∧
      IsModePCS P ρ p q g X ∧
      IsClusterODESolutionOn P ρ X_cycle 0 τ ∧
      (p < q → 0 < g) := by
  have hq : 0 < q := by omega
  rcases TauCeti.brouwerFixedPoint_compactConvex_continuousOn
      (isCompact_stdSimplexSet q) (convex_stdSimplexSet q) (nonempty_stdSimplexSet hq)
      (continuous_simplexMap P hspeed hpq hq).continuousOn
      (mapsTo_simplexMap P hspeed hpq hq) with ⟨y, hy, hfix⟩
  let τ : ℝ := divTime P hspeed hpq hq y
  have hτ_pos : 0 < τ := by
    by_contra hle
    have hτ0 : τ = 0 := le_antisymm (not_lt.mp hle) (divTime_nonneg P hspeed hpq hq y)
    have hy0 : ∀ m : ℕ, (hm : m < q) → y ⟨m, hm⟩ = 0 := by
      intro m hm
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        have hfp : simplexMap P hspeed hpq hq y ⟨m, hm⟩ = y ⟨m, hm⟩ := congrFun hfix ⟨m, hm⟩
        by_cases hm0 : m = 0
        · subst hm0
          rw [simplexMap_zero, show divTime P hspeed hpq hq y = τ from rfl, hτ0,
            clusterFlow_zero] at hfp
          exact hfp.symm
        · rw [simplexMap_of_ne_zero P hspeed hpq hq y hm0,
            show divTime P hspeed hpq hq y = τ from rfl, hτ0,
            clusterFlow_zero, clusterFlow_zero] at hfp
          have hprev := ih (m - 1) (by omega) (by omega)
          have heq : (⟨m, hm⟩ : Fin q) = ⟨m - 1 + 1, by omega⟩ := by congr 1; omega
          have hsub_idx : (⟨(⟨m, hm⟩ : Fin q).val - 1, by omega⟩ : Fin q) =
              ⟨m - 1, by omega⟩ := rfl
          rw [hsub_idx, heq, initDaughter_succ] at hfp
          rw [heq]
          linarith
    have hsum : ∑ i : Fin q, y i = 0 := Finset.sum_eq_zero fun i _ ↦ hy0 i.val i.isLt
    linarith [stdSimplexSet_sum_eq_one hy]
  have hy_pos : ∀ i : Fin q, 0 < y i := by
    intro ⟨m, hm⟩
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      have hfp : simplexMap P hspeed hpq hq y ⟨m, hm⟩ = y ⟨m, hm⟩ := congrFun hfix ⟨m, hm⟩
      by_cases hm0 : m = 0
      · subst hm0
        rw [simplexMap_zero] at hfp
        have hlt := clusterFlow_strictMono_right P hspeed hpq y 0 hτ_pos
        rw [clusterFlow_zero] at hlt
        change 0 < clusterFlow P hspeed hpq y 0 (divTime P hspeed hpq hq y) at hlt
        linarith
      · rw [simplexMap_of_ne_zero P hspeed hpq hq y hm0] at hfp
        have hprev := ih (m - 1) (by omega) (by omega)
        have heq : (⟨m, hm⟩ : Fin q) = ⟨m - 1 + 1, by omega⟩ := by congr 1; omega
        have hlt_init : initDaughter y ⟨m - 1, by omega⟩ < initDaughter y ⟨m, hm⟩ := by
          rw [heq, initDaughter_succ]
          linarith
        have hlt := clusterFlow_strictMono_left P hspeed hpq y hτ_pos.le hlt_init
        linarith
  have hd_strict : StrictMono (initDaughter y) := initDaughter_strictMono_of_pos hy_pos
  have hd_shift : ∀ (k : ℕ) (hk : k + 1 < q),
      clusterFlow P hspeed hpq y (initDaughter y ⟨k, by omega⟩) τ =
        initDaughter y ⟨k + 1, hk⟩ := by
    intro k hk
    induction k with
    | zero =>
      have hfp := congrFun hfix ⟨0, hq⟩
      rw [simplexMap_zero] at hfp
      rw [initDaughter_succ, initDaughter_zero, zero_add]
      exact hfp
    | succ m ih =>
      have hk' : m + 1 < q := by omega
      have hfp := congrFun hfix ⟨m + 1, hk'⟩
      rw [simplexMap_of_ne_zero P hspeed hpq hq y (Nat.succ_ne_zero m)] at hfp
      have hidx : (⟨(⟨m + 1, hk'⟩ : Fin q).val - 1, by omega⟩ : Fin q) =
          ⟨m, by omega⟩ := by
        ext; simp
      rw [hidx] at hfp
      have hih := ih hk'
      rw [initDaughter_succ y (m + 1) hk]
      linarith
  have hd_last : clusterFlow P hspeed hpq y (initDaughter y ⟨q - 1, by omega⟩) τ = 1 :=
    clusterFlow_last_divTime P hspeed hpq hq hy
  let g : ℝ := initDaughter y ⟨q - p, by omega⟩
  have hg_lt_one : g < 1 := by
    have hle : g ≤ initDaughter y ⟨q - 1, by omega⟩ :=
      initDaughter_monotone hy (by omega : q - p ≤ q - 1)
    linarith [initDaughter_last hq hy, hy_pos ⟨q - 1, by omega⟩]
  have hg_mem : g ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨(initDaughter_mem_Icc hq hy ⟨q - p, by omega⟩).1, hg_lt_one⟩
  let X_cycle : ℝ → ClusterState p q := clusterTraj P hspeed hpq y
  let X : ℝ → ClusterState p q := periodicClusterExtend τ hτ_pos X_cycle
  have hsync : ∀ t ∈ Set.Icc (0 : ℝ) τ, ∀ (j : Fin p) (hj : q - p + j.val < q),
      (X_cycle t).mother j = (X_cycle t).daughter ⟨q - p + j.val, hj⟩ := by
    intro t _ j hj
    rw [clusterTraj_mother, clusterTraj_daughter, initMother_apply]
  have hd0 : ∀ hq₀ : 0 < q, (X_cycle 0).daughter ⟨0, hq₀⟩ = 0 := fun hq₀ ↦ by
    rw [clusterTraj_daughter, clusterFlow_zero, initDaughter_zero]
  have hm0 : ∀ hp₀ : 0 < p, (X_cycle 0).mother ⟨0, hp₀⟩ = g := fun hp₀ ↦ by
    rw [clusterTraj_mother, clusterFlow_zero, initMother_apply]; rfl
  have hstrict0 : StrictMono (X_cycle 0).daughter := by
    intro i₁ i₂ hi
    simpa [X_cycle, clusterTraj_daughter, clusterFlow_zero] using hd_strict hi
  have hdIco : ∀ i : Fin q, (X_cycle 0).daughter i ∈ Set.Ico (0 : ℝ) 1 := by
    intro i
    rw [clusterTraj_daughter, clusterFlow_zero]
    refine ⟨(initDaughter_mem_Icc hq hy i).1, ?_⟩
    rcases eq_or_lt_of_le (Nat.le_pred_of_lt i.isLt) with hlast | hlt
    · have heq : i = ⟨q - 1, by omega⟩ := Fin.ext hlast
      rw [heq]
      linarith [initDaughter_last hq hy, hy_pos ⟨q - 1, by omega⟩]
    · exact (hd_strict (Fin.lt_def.mpr hlt)).trans_le
        (initDaughter_mem_Icc hq hy ⟨q - 1, by omega⟩).2
  have hmIco : ∀ j : Fin p, (X_cycle 0).mother j ∈ Set.Ico g 1 := by
    intro j
    rw [clusterTraj_mother, clusterFlow_zero, initMother_apply]
    have hmem := hdIco ⟨q - p + j.val, by omega⟩
    rw [clusterTraj_daughter, clusterFlow_zero] at hmem
    exact ⟨initDaughter_monotone hy (Nat.le_add_right _ _), hmem.2⟩
  have hshift_d : ∀ (k : ℕ) (hk : k + 1 < q),
      (X_cycle τ).daughter ⟨k, by omega⟩ = (X_cycle 0).daughter ⟨k + 1, hk⟩ := fun k hk ↦ by
    rw [clusterTraj_daughter, clusterTraj_daughter, clusterFlow_zero]
    exact hd_shift k hk
  have hshift_g : ∀ _ : p < q, (X_cycle τ).daughter ⟨q - p - 1, by omega⟩ = g := fun _ ↦ by
    have heq : (⟨q - p - 1 + 1, by omega⟩ : Fin q) = ⟨q - p, by omega⟩ := by congr 1; omega
    rw [clusterTraj_daughter, hd_shift (q - p - 1) (by omega), heq]
  have hlast_d : ∀ hq₀ : 0 < q, (X_cycle τ).daughter ⟨q - 1, by omega⟩ = 1 := fun _ ↦ by
    rw [clusterTraj_daughter]; exact hd_last
  have hlast_m : ∀ _ : 0 < p, (X_cycle τ).mother ⟨p - 1, by omega⟩ = 1 := fun _ ↦ by
    have heq : (⟨q - p + (p - 1), by omega⟩ : Fin q) = ⟨q - 1, by omega⟩ := by congr 1; omega
    rw [clusterTraj_mother, initMother_apply, heq]; exact hd_last
  have hODE : IsClusterODESolutionOn P ρ X_cycle 0 τ :=
    isClusterODESolutionOn_clusterTraj P hspeed hpq y τ
  have hcyc : IsModePCSCycle P ρ p q g τ X X_cycle :=
    isModePCSCycle_periodicClusterExtend hτ_pos hp hpq hg_mem hsync hd0 hm0 hstrict0
      hdIco hmIco hODE hshift_d hshift_g hlast_d hlast_m
  exact ⟨g, hg_mem, τ, hτ_pos, X, X_cycle, hcyc, hcyc.isModePCS, hODE,
    hcyc.isModePCS.g_pos_of_lt⟩

/-- Specialization of `exists_modePCS_clusterODE` to positive feedback functions
(`IsPositiveFeedback ρ`). -/
theorem exists_modePCS_clusterODE_of_positiveFeedback (P : RegionParams) {ρ : ℝ → ℝ}
    (hρ : IsPositiveFeedback ρ) {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    ∃ g ∈ Set.Ico (0 : ℝ) 1, ∃ τ : ℝ, 0 < τ ∧ ∃ X X_cycle : ℝ → ClusterState p q,
      IsModePCSCycle P ρ p q g τ X X_cycle ∧
      IsModePCS P ρ p q g X ∧
      IsClusterODESolutionOn P ρ X_cycle 0 τ ∧
      (p < q → 0 < g) :=
  exists_modePCS_clusterODE P ρ hp hpq (hρ.hasPositiveClusterSpeed p q)

/-- Specialization of `exists_modePCS_clusterODE` to arbitrary (including negative) feedback
functions bounded strictly below by $-1$ on $[0, 1]$. -/
theorem exists_modePCS_clusterODE_of_gt_neg_one (P : RegionParams) {ρ : ℝ → ℝ}
    (hρ : ∀ I ∈ Set.Icc (0 : ℝ) 1, -1 < ρ I) {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    ∃ g ∈ Set.Ico (0 : ℝ) 1, ∃ τ : ℝ, 0 < τ ∧ ∃ X X_cycle : ℝ → ClusterState p q,
      IsModePCSCycle P ρ p q g τ X X_cycle ∧
      IsModePCS P ρ p q g X ∧
      IsClusterODESolutionOn P ρ X_cycle 0 τ ∧
      (p < q → 0 < g) :=
  exists_modePCS_clusterODE P ρ hp hpq (hasPositiveClusterSpeed_of_gt_neg_one hρ p q)

/-- Combined PCS existence and invariant-subspace cell-population embedding (`Section 2.2`,
lines 720–722): under `HasPositiveClusterSpeed ρ p q`, any cluster size $m \ge 1$ admits a
mode $p:q$ PCS together with global $t \ge 0$ solutions of both the fixed ($\mathbf{c_f}$) and
switching ($\mathbf{c_s}$) $m(p + q)$-cell models preserving cohort event-closeness. -/
theorem exists_modePCS_cell_embedding (P : RegionParams) (ρ : ℝ → ℝ) {p q m : ℕ}
    (hp : 1 ≤ p) (hpq : p ≤ q) (hm : 1 ≤ m) (hspeed : HasPositiveClusterSpeed ρ p q) :
    ∃ g ∈ Set.Ico (0 : ℝ) 1, ∃ τ : ℝ, 0 < τ ∧ ∃ X X_cycle : ℝ → ClusterState p q,
      IsModePCSCycle P ρ p q g τ X X_cycle ∧
      IsModePCS P ρ p q g X ∧
      (p < q → 0 < g) ∧
      ∀ conv ∈ ({DivisionConvention.fixed, DivisionConvention.switching} :
          Finset DivisionConvention),
        ∃ (x : ℝ → Fin (m * (p + q)) → ℝ) (roles : ℝ → Fin (m * (p + q)) → CellRole),
          x 0 = embedClusterToCells m (X 0) ∧
          IsCellPopulationSol conv P ρ g (m * (p + q)) x roles ∧
          (∀ K ε₀ ε₁ T, 0 ≤ ε₀ → ∀ spec : CohortEventSpec P p q K ε₀ ε₁ T,
            (∀ r, spec.tRef r < τ) → FollowsCohortSpec spec X →
            ∀ δ > 0, IsCellEventClose m δ spec X x) := by
  rcases exists_modePCS_clusterODE P ρ hp hpq hspeed with
    ⟨g, hg, τ, hτ, X, X_cycle, hcyc, hPCS, _, hpos⟩
  exact ⟨g, hg, τ, hτ, X, X_cycle, hcyc, hPCS, hpos, hcyc.exists_cell_embedding hspeed hm⟩

end Papers.arxiv_2608_03604
