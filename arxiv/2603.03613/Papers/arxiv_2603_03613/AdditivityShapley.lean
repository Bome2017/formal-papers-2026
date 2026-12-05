module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Sroka, "Empirical Evaluation of No
   Free Lunch Violations in Permutation-Based Optimization", arXiv:2603.03613 (v1),
   https://arxiv.org/abs/2603.03613. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_03613.SearchFramework
public import PaperLib.Optimization.GameTheory.CooperativeGame
public import PaperLib.Statistics.Multivariate.PCA

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Additivity, Shapley Value, and Algebraic Recombination Benchmarks

Formalization of Sections 6 and 7 of Grzegorz Sroka, *Empirical Evaluation of No Free Lunch
Violations in Permutation-Based Optimization* (`arXiv:2603.03613v1`):

- **Cooperative game Shapley value (`shapleyAllocation`)**: Equation (2) marginal-contribution
  formula and the four Shapley axioms (efficiency, symmetry, null-player, additivity) via
  `GameTheory.shapleyValue`.
- **Implementation-independent query measure (`queryMeasure`, `minQueryMeasure`)**: Definition 7
  evaluation counts $M(a_i, f_j) = s_{i,j}$, efficiency lower bounds (`queryMeasure_efficiency`),
  $S_4$ orbit multiset invariance (`queryMeasure_orbit_symmetry`), universal hitting-time
  monotonicity under disjoint binary addition (`firstHitStep_mono_of_binary_add`,
  `queryMeasure_monotone_of_add`), and non-additivity witnesses (`queryMeasure_non_additive_witness`
  on $f_5 + f_{10} = f_{14}$).
- **Algebraic sum and difference benchmarks (Figures 5–8)**: the 25 disjoint binary sum pairs
  (`disjointSumPairs`) and 50 proper binary difference pairs (`properDiffPairs`), pointwise closure
  under permutation (`isCUP_pointwiseSumSet`, `isCUP_pointwiseDiffSet`) with uniform pointwise
  means $32/75$ and $5/6$, step-recombined performance matrices `recombPlusPerf` (column sum
  $26/3$, mean $26/75$) and `recombMinusPerf` (column sum $21$, mean $21/50$), $S_4$-equivariance
  and correlation-row multiset invariance across all 24 algorithms, and exact rational Pearson
  correlations in `recombPlusCorrMatrix` and `recombMinusCorrMatrix`.

## Main declarations

- `Papers.arxiv_2603_03613.shapleyAllocation`, `Papers.arxiv_2603_03613.shapleyAllocation_def`,
  `Papers.arxiv_2603_03613.sum_shapleyAllocation`,
  `Papers.arxiv_2603_03613.shapleyAllocation_symmetric`,
  `Papers.arxiv_2603_03613.shapleyAllocation_null`,
  `Papers.arxiv_2603_03613.shapleyAllocation_add`
- `Papers.arxiv_2603_03613.queryMeasure`, `Papers.arxiv_2603_03613.minQueryMeasure`,
  `Papers.arxiv_2603_03613.queryMeasure_efficiency`,
  `Papers.arxiv_2603_03613.queryMeasure_orbit_symmetry`,
  `Papers.arxiv_2603_03613.forall_queryMeasure_eq_iff`,
  `Papers.arxiv_2603_03613.firstHitStep_mono_of_binary_add`,
  `Papers.arxiv_2603_03613.permPolicy_firstHitStep_mono_of_binary_add`,
  `Papers.arxiv_2603_03613.queryMeasure_monotone_of_add`,
  `Papers.arxiv_2603_03613.queryMeasure_non_additive_witness`
- `Papers.arxiv_2603_03613.disjointSumPairs`, `Papers.arxiv_2603_03613.card_disjointSumPairs`,
  `Papers.arxiv_2603_03613.properDiffPairs`, `Papers.arxiv_2603_03613.card_properDiffPairs`,
  `Papers.arxiv_2603_03613.pointwiseSumSet`, `Papers.arxiv_2603_03613.isCUP_pointwiseSumSet`,
  `Papers.arxiv_2603_03613.pointwiseDiffSet`, `Papers.arxiv_2603_03613.isCUP_pointwiseDiffSet`
- `Papers.arxiv_2603_03613.recombEff`, `Papers.arxiv_2603_03613.recombPlusPerf`,
  `Papers.arxiv_2603_03613.recombMinusPerf`, `Papers.arxiv_2603_03613.sum_recombPlusPerf_eq`,
  `Papers.arxiv_2603_03613.sum_recombMinusPerf_eq`,
  `Papers.arxiv_2603_03613.recombPlusCorrMatrix`,
  `Papers.arxiv_2603_03613.recombMinusCorrMatrix`,
  `Papers.arxiv_2603_03613.recombPlusCorrMatrix_identities`,
  `Papers.arxiv_2603_03613.recombMinusCorrMatrix_identities`

## Source correspondence

Anchored to `NFLTG.Sroka_03.03.2026r..tex` (Sections 6–7,
Equations 2–3, Definition 7, Figures 5–8).

## Formalization Notes

In Section 6, Property (b) (`arXiv:2603.03613v1`, line 652), pointwise equality
$M(a_k, f_i) = M(a_k, f_j)$ across all $a_k \in \mathcal{A}$ holds if and only if $f_i = f_j$
(`forall_queryMeasure_eq_iff`); for distinct functions in the same $S_4$ orbit, equality holds for
the 24-algorithm multiset (`queryMeasure_orbit_symmetry`). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2603_03613

open scoped Nat

/-! ### Section 6: Shapley Value and Implementation-Independent Measure `M(a_i, f_j)` -/

section ShapleyAndMeasure

/-- Cooperative game Shapley allocation $\phi_i(v)$ over a finite player set `ι` (Equation 2). -/
noncomputable def shapleyAllocation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Finset ι → ℝ) (i : ι) : ℝ :=
  GameTheory.shapleyValue v i

/-- Equation (2): marginal-contribution formula for `shapleyAllocation`. -/
theorem shapleyAllocation_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Finset ι → ℝ) (i : ι) :
    shapleyAllocation v i = ∑ S ∈ (Finset.univ.erase i).powerset,
      ((((S.card)! * (Fintype.card ι - S.card - 1)! : ℕ) : ℝ) /
        (((Fintype.card ι)! : ℕ) : ℝ)) * (v (insert i S) - v S) := by
  rw [shapleyAllocation, GameTheory.shapleyValue_def]
  simp_rw [GameTheory.shapleyWeight_def]

/-- Pointwise evaluation of `shapleyAllocation` in terms of `GameTheory.shapleyValue`. -/
@[simp, grind =]
theorem shapleyAllocation_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Finset ι → ℝ) (i : ι) :
    shapleyAllocation v i = GameTheory.shapleyValue v i := rfl

/-- **Shapley Axiom 1 (Efficiency)**: the allocations across all players sum to
$v(\iota) - v(\emptyset)$. -/
theorem sum_shapleyAllocation {ι : Type*} [Fintype ι] [DecidableEq ι] (v : Finset ι → ℝ) :
    ∑ i : ι, shapleyAllocation v i = v Finset.univ - v ∅ :=
  GameTheory.isEfficientAllocation_iff.mp (GameTheory.isEfficientAllocation_shapleyValue v)

/-- **Shapley Axiom 1 (Efficiency for zero-normalized games)**: when $v(\emptyset) = 0$, the
allocations sum to $v(\iota)$. -/
theorem sum_shapleyAllocation_of_empty_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Finset ι → ℝ} (hv : v ∅ = 0) :
    ∑ i : ι, shapleyAllocation v i = v Finset.univ := by
  have h := sum_shapleyAllocation v
  rwa [hv, sub_zero] at h

/-- **Shapley Axiom 2 (Symmetry)**: players with identical marginal contributions to all coalitions
disjoint from $\{i, j\}$ receive equal Shapley allocations. -/
theorem shapleyAllocation_symmetric {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Finset ι → ℝ} {i j : ι}
    (hsym : ∀ S ⊆ Finset.univ.erase i ∩ Finset.univ.erase j,
      v (insert i S) = v (insert j S)) :
    shapleyAllocation v i = shapleyAllocation v j := by
  refine (GameTheory.isSymmetricAllocation_iff.mp
    (GameTheory.isSymmetricAllocation_shapleyValue v)) i j fun S hi hj ↦ ?_
  exact hsym S (Finset.subset_inter
    (Finset.subset_erase.mpr ⟨Finset.subset_univ S, hi⟩)
    (Finset.subset_erase.mpr ⟨Finset.subset_univ S, hj⟩))

/-- **Shapley Axiom 3 (Null player)**: a player with zero marginal contribution to every coalition
receives allocation `0`. -/
theorem shapleyAllocation_null {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Finset ι → ℝ} {i : ι}
    (hnull : ∀ S ⊆ Finset.univ.erase i, v (insert i S) = v S) :
    shapleyAllocation v i = 0 := by
  refine (GameTheory.isDummyAllocation_iff.mp
    (GameTheory.isDummyAllocation_shapleyValue v)) i fun S hi ↦ ?_
  exact hnull S (Finset.subset_erase.mpr ⟨Finset.subset_univ S, hi⟩)

/-- **Shapley Axiom 4 (Additivity)**: $\phi_i(u + v) = \phi_i(u) + \phi_i(v)$. -/
theorem shapleyAllocation_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : Finset ι → ℝ) (i : ι) :
    shapleyAllocation (u + v) i = shapleyAllocation u i + shapleyAllocation v i :=
  GameTheory.shapleyValue_add u v i

/-- Implementation-independent performance measure $M(a_{i+1}, f_{j+1}) = s_{i, j}$ (Definition 7):
number of objective evaluations required by algorithm $a_{i+1}$ to reach `0` on $f_{j+1}$. -/
def queryMeasure (i : Fin 24) (j : Fin 16) : ℕ :=
  stepCount i j

/-- Unfolding of `queryMeasure`. -/
theorem queryMeasure_def (i : Fin 24) (j : Fin 16) :
    queryMeasure i j = stepCount i j := rfl

/-- Pointwise evaluation of `queryMeasure`. -/
@[simp, grind =]
theorem queryMeasure_apply (i : Fin 24) (j : Fin 16) :
    queryMeasure i j = stepCount i j := rfl

/-- Theoretical minimum evaluation count $M^*(f_{j+1})$ across non-repeating algorithms: `1` for
$f_1, \dots, f_{15}$ (which attain `0` on at least one point) and `4` for the all-ones function
$f_{16}$. -/
def minQueryMeasure (j : Fin 16) : ℕ :=
  if j = 15 then 4 else 1

/-- Unfolding of `minQueryMeasure`. -/
theorem minQueryMeasure_def (j : Fin 16) :
    minQueryMeasure j = if j = 15 then 4 else 1 := rfl

/-- Pointwise evaluation of `minQueryMeasure`. -/
@[simp, grind =]
theorem minQueryMeasure_apply (j : Fin 16) :
    minQueryMeasure j = if j = 15 then 4 else 1 := rfl

private lemma one_le_firstHitStep {n : ℕ} {Y : Type*} [DecidableEq Y]
    (y : Fin (n + 1) → Y) (target : Y) :
    1 ≤ Optimization.firstHitStep y target := by
  rw [Optimization.firstHitStep_apply]
  cases Fin.find? (fun t : Fin (n + 1) ↦ decide (y t = target)) with
  | none => exact Nat.succ_pos n
  | some t => exact Nat.succ_pos t.1

private lemma firstHitStep_le_card {n : ℕ} {Y : Type*} [DecidableEq Y]
    (y : Fin n → Y) (target : Y) :
    Optimization.firstHitStep y target ≤ n := by
  rw [Optimization.firstHitStep_apply]
  cases h : Fin.find? (fun t : Fin n ↦ decide (y t = target)) with
  | none => exact le_rfl
  | some t => exact t.2

/-- **Property (a) — Efficiency of `queryMeasure`**: every algorithm requires at least
$M^*(f_{j+1})$ evaluations on $f_{j+1}$, and the total across all 24 algorithms satisfies both
$24 \cdot M^*(f_{j+1}) \le \sum_{i=1}^{24} M(a_i, f_{j+1})$ and
$M^*(f_{j+1}) \le \sum_{i=1}^{24} M(a_i, f_{j+1})$. -/
theorem queryMeasure_efficiency (i : Fin 24) (j : Fin 16) :
    minQueryMeasure j ≤ queryMeasure i j ∧
      24 * minQueryMeasure j ≤ ∑ k : Fin 24, queryMeasure k j ∧
      minQueryMeasure j ≤ ∑ k : Fin 24, queryMeasure k j := by
  have hle : ∀ k : Fin 24, minQueryMeasure j ≤ queryMeasure k j := fun k ↦ by
    rw [minQueryMeasure_apply, queryMeasure_apply]
    by_cases hj : j = 15
    · subst hj
      have h15 : stepCount k 15 = 4 := (table3_table4_row_witnesses k).2.2.1
      simp only [↓reduceIte, h15]
      exact le_rfl
    · simp only [hj, ↓reduceIte, stepCount_eq_firstHitStep]
      exact one_le_firstHitStep (prepFun j ∘ permAlgo k) 0
  have hsum : 24 * minQueryMeasure j ≤ ∑ k : Fin 24, queryMeasure k j := by
    calc 24 * minQueryMeasure j
      _ = ∑ _k : Fin 24, minQueryMeasure j := by simp
      _ ≤ ∑ k : Fin 24, queryMeasure k j := Finset.sum_le_sum fun k _ ↦ hle k
  exact ⟨hle i, hsum, le_trans (Nat.le_mul_of_pos_left _ (by decide)) hsum⟩

private noncomputable def permRightEquiv (σ : Equiv.Perm (Fin 4)) : Fin 24 ≃ Fin 24 :=
  permAlgoEquiv.trans
    (({ toFun := fun p ↦ p.trans σ
        invFun := fun p ↦ p.trans σ.symm
        left_inv := fun p ↦ by ext x; simp
        right_inv := fun p ↦ by ext x; simp } :
      Equiv.Perm (Fin 4) ≃ Equiv.Perm (Fin 4)).trans permAlgoEquiv.symm)

private lemma permAlgo_permRightEquiv (σ : Equiv.Perm (Fin 4)) (i : Fin 24) :
    permAlgo (permRightEquiv σ i) = (permAlgo i).trans σ := by
  change permAlgoEquiv (permRightEquiv σ i) = (permAlgo i).trans σ
  simp [permRightEquiv]

/-- **Property (b) — $S_4$ orbit symmetry of `queryMeasure`**: whenever $f_{j_2 + 1} =
(f_{j_1 + 1})_\sigma$ lies in the same $S_4$ orbit, the 24-algorithm multiset of evaluation
counts on $f_{j_2 + 1}$ coincides with that on $f_{j_1 + 1}$ (and every step count realized on
$f_{j_1 + 1}$ is realized on $f_{j_2 + 1}$ by a shifted permutation algorithm). -/
theorem queryMeasure_orbit_symmetry {j₁ j₂ : Fin 16} (σ : Equiv.Perm (Fin 4))
    (hact : prepFun j₂ = Optimization.domainPermAct σ (prepFun j₁)) :
    (Finset.univ.val.map fun i ↦ queryMeasure i j₂) =
      (Finset.univ.val.map fun i ↦ queryMeasure i j₁) ∧
      ∀ i : Fin 24, ∃ i' : Fin 24, queryMeasure i' j₂ = queryMeasure i j₁ := by
  let τ := permRightEquiv σ
  have hstep : ∀ i : Fin 24, queryMeasure i j₂ = queryMeasure (τ i) j₁ := fun i ↦ by
    simp only [queryMeasure_apply, stepCount_eq_firstHitStep, hact]
    congr 1
    ext t
    simp only [Function.comp_apply, Optimization.domainPermAct_apply, τ, permAlgo_permRightEquiv]
    simp
  refine ⟨?_, fun i ↦ ⟨τ.symm i, by rw [hstep (τ.symm i), τ.apply_symm_apply]⟩⟩
  have huniv : Finset.univ.val.map τ = (Finset.univ : Finset (Fin 24)).val :=
    congrArg Finset.val (Finset.map_univ_equiv τ)
  simp_rw [hstep]
  conv_rhs => rw [← huniv, Multiset.map_map]
  rfl

/-- **Property (b) — Pointwise algorithm-profile injectivity of `queryMeasure`**: across all 24
algorithms, `∀ i : Fin 24, queryMeasure i j₁ = queryMeasure i j₂` holds if and only if `j₁ = j₂`,
whereas distinct functions in the same $S_4$ orbit (such as $f_2$ and $f_3$, linked by
`Equiv.swap 0 1`) are separated by individual algorithms (`queryMeasure 0 1 = 2 ≠ 1 =
queryMeasure 0 2`) while sharing the same 24-algorithm multiset (`queryMeasure_orbit_symmetry`). -/
theorem forall_queryMeasure_eq_iff (j₁ j₂ : Fin 16) :
    ((∀ i : Fin 24, queryMeasure i j₁ = queryMeasure i j₂) ↔ j₁ = j₂) ∧
      (prepFun 2 = Optimization.domainPermAct (Equiv.swap (0 : Fin 4) 1) (prepFun 1) ∧
        queryMeasure 0 1 = 2 ∧ queryMeasure 0 2 = 1 ∧ queryMeasure 0 1 ≠ queryMeasure 0 2) := by
  have hprobe : ∀ j : Fin 16,
      (Optimization.firstHitStep (prepFun j ∘ permAlgo 0) 0 = 1 ↔ prepFun j 0 = 0) ∧
      (Optimization.firstHitStep (prepFun j ∘ permAlgo 6) 0 = 1 ↔ prepFun j 1 = 0) ∧
      (Optimization.firstHitStep (prepFun j ∘ permAlgo 12) 0 = 1 ↔ prepFun j 2 = 0) ∧
      (Optimization.firstHitStep (prepFun j ∘ permAlgo 18) 0 = 1 ↔ prepFun j 3 = 0) := by decide
  have h01 : ∀ a b : Fin 2, (a = 0 ↔ b = 0) → a = b := by decide
  refine ⟨⟨fun hall ↦ prepFunEquiv.injective ?_, fun h i ↦ h ▸ rfl⟩, ?_⟩
  · funext x
    change prepFun j₁ x = prepFun j₂ x
    have hq : ∀ i : Fin 24,
        Optimization.firstHitStep (prepFun j₁ ∘ permAlgo i) 0 =
          Optimization.firstHitStep (prepFun j₂ ∘ permAlgo i) 0 := fun i ↦ by
      simpa only [queryMeasure_apply, stepCount_eq_firstHitStep] using hall i
    fin_cases x
    · exact h01 (prepFun j₁ 0) (prepFun j₂ 0) (by rw [← (hprobe j₁).1, hq 0, (hprobe j₂).1])
    · exact h01 (prepFun j₁ 1) (prepFun j₂ 1) (by rw [← (hprobe j₁).2.1, hq 6, (hprobe j₂).2.1])
    · exact h01 (prepFun j₁ 2) (prepFun j₂ 2)
        (by rw [← (hprobe j₁).2.2.1, hq 12, (hprobe j₂).2.2.1])
    · exact h01 (prepFun j₁ 3) (prepFun j₂ 3)
        (by rw [← (hprobe j₁).2.2.2, hq 18, (hprobe j₂).2.2.2])
  · have hswap : prepFun 2 = Optimization.domainPermAct (Equiv.swap (0 : Fin 4) 1) (prepFun 1) := by
      ext x; fin_cases x <;> decide
    have hq01 : queryMeasure 0 1 = 2 := by
      rw [queryMeasure_apply, stepCount_eq_firstHitStep]; decide
    have hq02 : queryMeasure 0 2 = 1 := by
      rw [queryMeasure_apply, stepCount_eq_firstHitStep]; decide
    exact ⟨hswap, hq01, hq02, by omega⟩

private lemma firstHitStep_le_of_pointwise_zero {X : Type*} [Fintype X] [DecidableEq X]
    (s : Optimization.SamplingPolicy X (Fin 2)) (f h : X → Fin 2)
    (hzero : ∀ x, h x = 0 → f x = 0) :
    Optimization.firstHitStep (Optimization.obsValueSeq s f) 0 ≤
      Optimization.firstHitStep (Optimization.obsValueSeq s h) 0 := by
  rcases hfind :
      Fin.find? (fun t : Fin (Fintype.card X) ↦ decide (Optimization.obsValueSeq s h t = 0)) with
    _ | t₀
  · conv_rhs => rw [Optimization.firstHitStep_apply, hfind]
    exact firstHitStep_le_card (Optimization.obsValueSeq s f) 0
  · have ht₀ := Fin.mem_find?_iff.mp (Option.mem_def.mpr hfind)
    have hstep_h : Optimization.firstHitStep (Optimization.obsValueSeq s h) 0 = t₀.1 + 1 := by
      rw [Optimization.firstHitStep_apply, hfind]
    have hinv : ∀ m : ℕ, m ≤ t₀.1 →
        (∃ j : Fin (Fintype.card X), j.1 < m ∧ Optimization.obsValueSeq s f j = 0) ∨
          Optimization.policyState s f m = Optimization.policyState s h m := by
      intro m
      induction m with
      | zero => intro _; exact Or.inr rfl
      | succ m ih =>
        intro hm
        rcases ih (Nat.le_of_succ_le hm) with ⟨j, hj, hjf⟩ | hst
        · exact Or.inl ⟨j, Nat.lt_succ_of_lt hj, hjf⟩
        · let mFin : Fin (Fintype.card X) := ⟨m, Nat.lt_trans (Nat.lt_of_succ_le hm) t₀.2⟩
          have hm_lt : mFin < t₀ := Fin.mk_lt_mk.mpr (Nat.lt_of_succ_le hm)
          have hhm_ne : Optimization.obsValueSeq s h mFin ≠ 0 := by
            intro heq
            exact absurd (decide_eq_true heq) (ht₀.2 mFin hm_lt)
          set q := Optimization.policyQuery s f m
          have hq_eq : Optimization.policyQuery s h m = q := by
            simp only [Optimization.policyQuery_apply, hst, q]
          have hq_ne : h q ≠ 0 := by
            rwa [Optimization.obsValueSeq_apply, show mFin.1 = m from rfl, hq_eq] at hhm_ne
          by_cases hfq : f q = 0
          · refine Or.inl ⟨mFin, Nat.lt_succ_self m, ?_⟩
            rw [Optimization.obsValueSeq_apply]
            exact hfq
          · have h01 : ∀ v : Fin 2, v ≠ 0 → v = 1 := by decide
            have hval : f q = h q := (h01 (f q) hfq).trans (h01 (h q) hq_ne).symm
            right
            rw [Optimization.policyState_succ, Optimization.policyState_succ, hst, hq_eq, hval]
    have hle_t₀ : ∀ j : Fin (Fintype.card X), j.1 ≤ t₀.1 → Optimization.obsValueSeq s f j = 0 →
        Optimization.firstHitStep (Optimization.obsValueSeq s f) 0 ≤ t₀.1 + 1 := by
      intro j hj hjf
      rw [Optimization.firstHitStep_apply]
      rcases hfind_f :
          Fin.find? (fun t : Fin (Fintype.card X) ↦ decide (Optimization.obsValueSeq s f t = 0))
        with _ | tf
      · exfalso
        exact absurd (decide_eq_true hjf) (by simpa using Fin.find?_eq_none_iff.mp hfind_f j)
      · have htf := Fin.mem_find?_iff.mp (Option.mem_def.mpr hfind_f)
        have hle_tf : tf.1 ≤ j.1 := by
          by_contra hlt
          exact htf.2 j (Fin.mk_lt_mk.mpr (Nat.lt_of_not_ge hlt)) (decide_eq_true hjf)
        exact Nat.add_le_add_right (le_trans hle_tf hj) 1
    rw [hstep_h]
    rcases hinv t₀.1 le_rfl with ⟨j, hj, hjf⟩ | hst
    · exact hle_t₀ j (Nat.le_of_lt hj) hjf
    · have hft₀ : Optimization.obsValueSeq s f t₀ = 0 := by
        simp only [Optimization.obsValueSeq_apply, Optimization.policyQuery_apply, hst]
        exact hzero _ (by
          simpa [Optimization.obsValueSeq_apply, Optimization.policyQuery_apply] using
            of_decide_eq_true ht₀.1)
      exact hle_t₀ t₀ le_rfl hft₀

/-- **Property (c) — Universal Monotonicity under disjoint binary addition**: for EVERY sampling
policy `s : Optimization.SamplingPolicy X (Fin 2)` (adaptive or non-adaptive) and any disjoint
pair `f, g : X → Fin 2` with `∀ x, (f x).1 + (g x).1 ≤ 1`, letting `h = f + g`, the first-zero
hitting step on `h` dominates `max (hit(f), hit(g))`. -/
theorem firstHitStep_mono_of_binary_add {X : Type*} [Fintype X] [DecidableEq X]
    (s : Optimization.SamplingPolicy X (Fin 2)) (f g : X → Fin 2)
    (hdisj : ∀ x, (f x).1 + (g x).1 ≤ 1) :
    let h : X → Fin 2 := fun x ↦ ⟨(f x).1 + (g x).1, by have := hdisj x; omega⟩
    max (Optimization.firstHitStep (Optimization.obsValueSeq s f) 0)
      (Optimization.firstHitStep (Optimization.obsValueSeq s g) 0) ≤
      Optimization.firstHitStep (Optimization.obsValueSeq s h) 0 := by
  intro h
  refine max_le (firstHitStep_le_of_pointwise_zero s f h fun x hx ↦ ?_)
    (firstHitStep_le_of_pointwise_zero s g h fun x hx ↦ ?_)
  · have hv : (h x).1 = 0 := congrArg Fin.val hx
    exact Fin.ext (by dsimp [h] at hv; omega)
  · have hv : (h x).1 = 0 := congrArg Fin.val hx
    exact Fin.ext (by dsimp [h] at hv; omega)

/-- **Property (c) — Monotonicity for non-adaptive permutation policies `permPolicy σ`**. -/
theorem permPolicy_firstHitStep_mono_of_binary_add {X : Type*} [Fintype X] [DecidableEq X]
    [Nonempty X] (σ : Fin (Fintype.card X) ≃ X) (f g : X → Fin 2)
    (hdisj : ∀ x, (f x).1 + (g x).1 ≤ 1) :
    let h : X → Fin 2 := fun x ↦ ⟨(f x).1 + (g x).1, by have := hdisj x; omega⟩
    max (Optimization.firstHitStep (Optimization.obsValueSeq (Optimization.permPolicy σ) f) 0)
      (Optimization.firstHitStep (Optimization.obsValueSeq (Optimization.permPolicy σ) g) 0) ≤
      Optimization.firstHitStep (Optimization.obsValueSeq (Optimization.permPolicy σ) h) 0 :=
  firstHitStep_mono_of_binary_add (Optimization.permPolicy σ) f g hdisj

/-- **Property (c) — Monotonicity of `queryMeasure`**: whenever $f_{k+1} = f_{p+1} + f_{q+1}$
pointwise, $M(a_{i+1}, f_{k+1}) \ge \max\{M(a_{i+1}, f_{p+1}), M(a_{i+1}, f_{q+1})\}$ for every
algorithm $a_{i+1}$. -/
theorem queryMeasure_monotone_of_add (i : Fin 24) {p q k : Fin 16}
    (hadd : ∀ x : Fin 4, (prepFun k x).1 = (prepFun p x).1 + (prepFun q x).1) :
    max (queryMeasure i p) (queryMeasure i q) ≤ queryMeasure i k := by
  have hdisj : ∀ x : Fin 4, (prepFun p x).1 + (prepFun q x).1 ≤ 1 := fun x ↦ by
    have hk := (prepFun k x).2
    have hx := hadd x
    omega
  have hmono := firstHitStep_mono_of_binary_add (permAlgoPolicy i) (prepFun p) (prepFun q) hdisj
  have hk_eq : prepFun k = fun x : Fin 4 ↦
      ⟨(prepFun p x).1 + (prepFun q x).1, by have := hdisj x; omega⟩ := by
    ext x
    exact hadd x
  simpa only [queryMeasure_apply, stepCount_def, hk_eq] using hmono

/-- **Property (d) — Non-additivity witness for `queryMeasure` (Equation 3)**: for the pointwise
decomposition $f_{14} = f_5 + f_{10}$, algorithm $a_4$ (`i = 3`) satisfies
$M(a_4, f_5) + M(a_4, f_{10}) = 1 + 2 = 3 \neq 4 = M(a_4, f_{14})$ (super-additivity), algorithm
$a_1$ (`i = 0`) satisfies $M(a_1, f_5) + M(a_1, f_{10}) = 1 + 2 = 3 \neq 2 = M(a_1, f_{14})$
(sub-additivity), while algorithm $a_3$ (`i = 2`) attains exact additivity
$M(a_3, f_{14}) = 3 = 1 + 2 = M(a_3, f_5) + M(a_3, f_{10})$. -/
theorem queryMeasure_non_additive_witness :
    (∀ x : Fin 4, (prepFun 13 x).1 = (prepFun 4 x).1 + (prepFun 9 x).1) ∧
      queryMeasure 3 13 = 4 ∧ queryMeasure 3 4 = 1 ∧ queryMeasure 3 9 = 2 ∧
      queryMeasure 3 4 + queryMeasure 3 9 ≠ queryMeasure 3 13 ∧
      queryMeasure 0 13 = 2 ∧ queryMeasure 0 4 = 1 ∧ queryMeasure 0 9 = 2 ∧
      queryMeasure 0 4 + queryMeasure 0 9 ≠ queryMeasure 0 13 ∧
      queryMeasure 2 13 = 3 ∧ queryMeasure 2 4 = 1 ∧ queryMeasure 2 9 = 2 ∧
      queryMeasure 2 13 = queryMeasure 2 4 + queryMeasure 2 9 := by
  have hsum : ∀ x : Fin 4, (prepFun 13 x).1 = (prepFun 4 x).1 + (prepFun 9 x).1 := by decide
  have h3_13 : queryMeasure 3 13 = 4 := (table3_table4_row_witnesses 3).2.2.2.2.1
  have h3_4 : queryMeasure 3 4 = 1 := by
    rw [queryMeasure_apply, stepCount_eq_firstHitStep]; decide
  have h3_9 : queryMeasure 3 9 = 2 := by
    rw [queryMeasure_apply, stepCount_eq_firstHitStep]; decide
  have h0_13 : queryMeasure 0 13 = 2 := by
    rw [queryMeasure_apply, stepCount_eq_firstHitStep]; decide
  have h0_4 : queryMeasure 0 4 = 1 := by
    rw [queryMeasure_apply, stepCount_eq_firstHitStep]; decide
  have h0_9 : queryMeasure 0 9 = 2 := by
    rw [queryMeasure_apply, stepCount_eq_firstHitStep]; decide
  have h2_13 : queryMeasure 2 13 = 3 := by
    rw [queryMeasure_apply, stepCount_eq_firstHitStep]; decide
  have h2_4 : queryMeasure 2 4 = 1 := by
    rw [queryMeasure_apply, stepCount_eq_firstHitStep]; decide
  have h2_9 : queryMeasure 2 9 = 2 := by
    rw [queryMeasure_apply, stepCount_eq_firstHitStep]; decide
  refine ⟨hsum, h3_13, h3_4, h3_9, by omega, h0_13, h0_4, h0_9, by omega,
    h2_13, h2_4, h2_9, by omega⟩

end ShapleyAndMeasure

/-! ### Section 7: Pointwise and Step-Recombined Binary Sum and Difference Benchmarks -/

section AlgebraicRecombinationBenchmarks

/-- The 25 unordered pairs $(p, q)$ of nonzero preparation functions ($1 \le p < q \le 15$) with
disjoint supports $f_{p+1}(x) + f_{q+1}(x) \le 1$ for all $x \in \mathrm{Fin}\,4$ (Figure 5). -/
def disjointSumPairs : Finset (Fin 16 × Fin 16) :=
  Finset.univ.filter fun pq : Fin 16 × Fin 16 ↦
    1 ≤ pq.1.1 ∧ pq.1.1 < pq.2.1 ∧ ∀ x : Fin 4, (prepFun pq.1 x).1 + (prepFun pq.2 x).1 ≤ 1

/-- Unfolding of `disjointSumPairs`. -/
theorem disjointSumPairs_def :
    disjointSumPairs = Finset.univ.filter fun pq : Fin 16 × Fin 16 ↦
      1 ≤ pq.1.1 ∧ pq.1.1 < pq.2.1 ∧ ∀ x : Fin 4, (prepFun pq.1 x).1 + (prepFun pq.2 x).1 ≤ 1 :=
  rfl

/-- Membership characterization for `disjointSumPairs`. -/
@[simp, grind =]
theorem mem_disjointSumPairs_iff (pq : Fin 16 × Fin 16) :
    pq ∈ disjointSumPairs ↔
      1 ≤ pq.1.1 ∧ pq.1.1 < pq.2.1 ∧ ∀ x : Fin 4, (prepFun pq.1 x).1 + (prepFun pq.2 x).1 ≤ 1 := by
  simp only [disjointSumPairs_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Exact count of disjoint nonzero binary sum pairs: $|P_+| = 25$. -/
theorem card_disjointSumPairs : disjointSumPairs.card = 25 := by decide

/-- The 50 ordered pairs $(p, q)$ of distinct nonzero preparation functions ($p \neq q$, $1 \le p,
q \le 15$) satisfying $f_{q+1}(x) \le f_{p+1}(x)$ for all $x \in \mathrm{Fin}\,4$ (Figure 7). -/
def properDiffPairs : Finset (Fin 16 × Fin 16) :=
  Finset.univ.filter fun pq : Fin 16 × Fin 16 ↦
    1 ≤ pq.1.1 ∧ 1 ≤ pq.2.1 ∧ pq.1 ≠ pq.2 ∧
      ∀ x : Fin 4, (prepFun pq.2 x).1 ≤ (prepFun pq.1 x).1

/-- Unfolding of `properDiffPairs`. -/
theorem properDiffPairs_def :
    properDiffPairs = Finset.univ.filter fun pq : Fin 16 × Fin 16 ↦
      1 ≤ pq.1.1 ∧ 1 ≤ pq.2.1 ∧ pq.1 ≠ pq.2 ∧
        ∀ x : Fin 4, (prepFun pq.2 x).1 ≤ (prepFun pq.1 x).1 := rfl

/-- Membership characterization for `properDiffPairs`. -/
@[simp, grind =]
theorem mem_properDiffPairs_iff (pq : Fin 16 × Fin 16) :
    pq ∈ properDiffPairs ↔
      1 ≤ pq.1.1 ∧ 1 ≤ pq.2.1 ∧ pq.1 ≠ pq.2 ∧
        ∀ x : Fin 4, (prepFun pq.2 x).1 ≤ (prepFun pq.1 x).1 := by
  simp only [properDiffPairs_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Exact count of proper nonzero binary difference pairs: $|P_-| = 50$. -/
theorem card_properDiffPairs : properDiffPairs.card = 50 := by decide

/-- Set of binary functions `Fin 4 → Fin 2` obtained as pointwise sums of pairs in
`disjointSumPairs`. -/
def pointwiseSumSet : Set (Fin 4 → Fin 2) :=
  {f | ∃ p q : Fin 16, (p, q) ∈ disjointSumPairs ∧ f = prepFun p + prepFun q}

/-- Unfolding of `pointwiseSumSet`. -/
theorem pointwiseSumSet_def :
    pointwiseSumSet =
      {f | ∃ p q : Fin 16, (p, q) ∈ disjointSumPairs ∧ f = prepFun p + prepFun q} := rfl

/-- Membership characterization for `pointwiseSumSet`. -/
@[simp, grind =]
theorem mem_pointwiseSumSet_iff (f : Fin 4 → Fin 2) :
    f ∈ pointwiseSumSet ↔
      ∃ p q : Fin 16, (p, q) ∈ disjointSumPairs ∧ f = prepFun p + prepFun q := Iff.rfl

/-- Computable decidability instance for membership in `pointwiseSumSet`. -/
instance instDecidableMemPointwiseSumSet : DecidablePred (· ∈ pointwiseSumSet) :=
  fun f ↦ Fintype.decidableExistsFintype (α := Fin 16)
    (p := fun p ↦ ∃ q : Fin 16, (p, q) ∈ disjointSumPairs ∧ f = prepFun p + prepFun q)

/-- Set of binary functions `Fin 4 → Fin 2` obtained as pointwise differences of pairs in
`properDiffPairs`. -/
def pointwiseDiffSet : Set (Fin 4 → Fin 2) :=
  {f | ∃ p q : Fin 16, (p, q) ∈ properDiffPairs ∧ f = prepFun p - prepFun q}

/-- Unfolding of `pointwiseDiffSet`. -/
theorem pointwiseDiffSet_def :
    pointwiseDiffSet =
      {f | ∃ p q : Fin 16, (p, q) ∈ properDiffPairs ∧ f = prepFun p - prepFun q} := rfl

/-- Membership characterization for `pointwiseDiffSet`. -/
@[simp, grind =]
theorem mem_pointwiseDiffSet_iff (f : Fin 4 → Fin 2) :
    f ∈ pointwiseDiffSet ↔
      ∃ p q : Fin 16, (p, q) ∈ properDiffPairs ∧ f = prepFun p - prepFun q := Iff.rfl

/-- Computable decidability instance for membership in `pointwiseDiffSet`. -/
instance instDecidableMemPointwiseDiffSet : DecidablePred (· ∈ pointwiseDiffSet) :=
  fun f ↦ Fintype.decidableExistsFintype (α := Fin 16)
    (p := fun p ↦ ∃ q : Fin 16, (p, q) ∈ properDiffPairs ∧ f = prepFun p - prepFun q)

private lemma fin2_add_val_of_le {a b : Fin 2} (h : a.1 + b.1 ≤ 1) :
    (a + b).1 = a.1 + b.1 := by
  fin_cases a <;> fin_cases b <;> simp_all

private lemma fin2_sub_val_of_le {a b : Fin 2} (h : b.1 ≤ a.1) :
    (a - b).1 = a.1 - b.1 := by
  fin_cases a <;> fin_cases b <;> simp_all

private lemma prepFun_ne_zero_iff (j : Fin 16) : prepFun j ≠ 0 ↔ 1 ≤ j.1 := by
  have h0 : prepFun 0 = 0 := by ext x; fin_cases x <;> decide
  refine ⟨fun hne ↦ ?_, fun hj heq ↦ ?_⟩
  · by_contra hlt
    have hj0 : j = 0 := Fin.ext (by omega)
    exact hne (hj0 ▸ h0)
  · have hj0 : j = 0 := prepFunEquiv.injective (by simpa [h0] using heq)
    omega

private lemma isCUP_nonZeroBinary :
    Optimization.IsCUP ({f : Fin 4 → Fin 2 | f ≠ 0}) := by
  intro f hf π h0
  apply hf
  ext x
  simpa [Optimization.domainPermAct_apply] using congrFun h0 (π⁻¹ x)

/-- Closure under permutation (`IsCUP`) of `pointwiseSumSet`, proved via
`Optimization.isCUP_disjointBinarySums`. -/
theorem isCUP_pointwiseSumSet : Optimization.IsCUP pointwiseSumSet := by
  have hset : pointwiseSumSet =
      {h : Fin 4 → Fin 2 | ∃ f ∈ ({f : Fin 4 → Fin 2 | f ≠ 0}),
        ∃ g ∈ ({f : Fin 4 → Fin 2 | f ≠ 0}),
          (∀ x, (f x).1 + (g x).1 ≤ 1) ∧ ∀ x, (h x).1 = (f x).1 + (g x).1} := by
    ext h
    simp only [mem_pointwiseSumSet_iff, mem_disjointSumPairs_iff, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨p, q, ⟨hp1, hpq, hle⟩, rfl⟩
      refine ⟨prepFun p, (prepFun_ne_zero_iff p).2 hp1, prepFun q,
        (prepFun_ne_zero_iff q).2 (lt_trans hp1 hpq), hle,
        fun x ↦ fin2_add_val_of_le (hle x)⟩
    · rintro ⟨f, hf, g, hg, hle, hh⟩
      obtain ⟨p, rfl⟩ := prepFunEquiv.surjective f
      obtain ⟨q, rfl⟩ := prepFunEquiv.surjective g
      have hp1 : 1 ≤ p.1 := (prepFun_ne_zero_iff p).1 hf
      have hq1 : 1 ≤ q.1 := (prepFun_ne_zero_iff q).1 hg
      have hpq_ne : p ≠ q := by
        rintro rfl
        apply hf
        funext x
        have hx : (prepFunEquiv p x).1 + (prepFunEquiv p x).1 ≤ 1 := hle x
        exact Fin.ext (show (prepFunEquiv p x).1 = 0 by omega)
      have hh_eq : h = prepFun p + prepFun q := by
        funext x
        rw [Pi.add_apply]
        exact Fin.ext ((hh x).trans (fin2_add_val_of_le (hle x)).symm)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hpq_ne) with hlt | hgt
      · exact ⟨p, q, ⟨hp1, hlt, hle⟩, hh_eq⟩
      · exact ⟨q, p, ⟨hq1, hgt, fun x ↦ by rw [add_comm]; exact hle x⟩,
          hh_eq.trans (add_comm _ _)⟩
  rw [hset]
  exact Optimization.isCUP_disjointBinarySums isCUP_nonZeroBinary

/-- Closure under permutation (`IsCUP`) of `pointwiseDiffSet`, proved via
`Optimization.isCUP_properBinaryDiffs`. -/
theorem isCUP_pointwiseDiffSet : Optimization.IsCUP pointwiseDiffSet := by
  have hset : pointwiseDiffSet =
      {h : Fin 4 → Fin 2 | ∃ f ∈ ({f : Fin 4 → Fin 2 | f ≠ 0}),
        ∃ g ∈ ({f : Fin 4 → Fin 2 | f ≠ 0}),
          f ≠ g ∧ (∀ x, (g x).1 ≤ (f x).1) ∧ ∀ x, (h x).1 = (f x).1 - (g x).1} := by
    ext h
    simp only [mem_pointwiseDiffSet_iff, mem_properDiffPairs_iff, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨p, q, ⟨hp1, hq1, hpq, hle⟩, rfl⟩
      refine ⟨prepFun p, (prepFun_ne_zero_iff p).2 hp1, prepFun q,
        (prepFun_ne_zero_iff q).2 hq1, fun heq ↦ hpq (prepFunEquiv.injective heq), hle,
        fun x ↦ fin2_sub_val_of_le (hle x)⟩
    · rintro ⟨f, hf, g, hg, hne, hle, hh⟩
      obtain ⟨p, rfl⟩ := prepFunEquiv.surjective f
      obtain ⟨q, rfl⟩ := prepFunEquiv.surjective g
      refine ⟨p, q, ⟨(prepFun_ne_zero_iff p).1 hf, (prepFun_ne_zero_iff q).1 hg,
        fun heq ↦ hne (heq ▸ rfl), hle⟩, ?_⟩
      funext x
      rw [Pi.sub_apply]
      exact Fin.ext ((hh x).trans (fin2_sub_val_of_le (hle x)).symm)
  rw [hset]
  exact Optimization.isCUP_properBinaryDiffs isCUP_nonZeroBinary

/-- Step-recombined normalized efficiency function mapping integer step combinations $s$ to
$(4 - s) / 3$ on $\{1, 2, 3, 4\}$ and $0$ outside $\{1, 2, 3, 4\}$. -/
noncomputable def recombEff (s : ℤ) : ℝ :=
  if 1 ≤ s ∧ s ≤ 4 then (4 - (s : ℝ)) / 3 else 0

/-- Unfolding of `recombEff`. -/
theorem recombEff_def (s : ℤ) :
    recombEff s = if 1 ≤ s ∧ s ≤ 4 then (4 - (s : ℝ)) / 3 else 0 := rfl

/-- Pointwise evaluation of `recombEff`. -/
@[simp, grind =]
theorem recombEff_apply (s : ℤ) :
    recombEff s = if 1 ≤ s ∧ s ≤ 4 then (4 - (s : ℝ)) / 3 else 0 := rfl

/-- Step-recombined performance matrix on `disjointSumPairs` (`25 × 24` matrix, Figures 5–6):
`recombEff (stepCount i p + stepCount i q)`. -/
noncomputable def recombPlusPerf (pq : disjointSumPairs) (i : Fin 24) : ℝ :=
  recombEff ((stepCount i pq.1.1 : ℤ) + (stepCount i pq.1.2 : ℤ))

/-- Unfolding of `recombPlusPerf`. -/
theorem recombPlusPerf_def (pq : disjointSumPairs) (i : Fin 24) :
    recombPlusPerf pq i = recombEff ((stepCount i pq.1.1 : ℤ) + (stepCount i pq.1.2 : ℤ)) := rfl

/-- Pointwise evaluation of `recombPlusPerf`. -/
@[simp, grind =]
theorem recombPlusPerf_apply (pq : disjointSumPairs) (i : Fin 24) :
    recombPlusPerf pq i = recombEff ((stepCount i pq.1.1 : ℤ) + (stepCount i pq.1.2 : ℤ)) := rfl

/-- Step-recombined performance matrix on `properDiffPairs` (`50 × 24` matrix, Figures 7–8):
`recombEff (stepCount i p - stepCount i q)`. -/
noncomputable def recombMinusPerf (pq : properDiffPairs) (i : Fin 24) : ℝ :=
  recombEff ((stepCount i pq.1.1 : ℤ) - (stepCount i pq.1.2 : ℤ))

/-- Unfolding of `recombMinusPerf`. -/
theorem recombMinusPerf_def (pq : properDiffPairs) (i : Fin 24) :
    recombMinusPerf pq i = recombEff ((stepCount i pq.1.1 : ℤ) - (stepCount i pq.1.2 : ℤ)) := rfl

/-- Pointwise evaluation of `recombMinusPerf`. -/
@[simp, grind =]
theorem recombMinusPerf_apply (pq : properDiffPairs) (i : Fin 24) :
    recombMinusPerf pq i = recombEff ((stepCount i pq.1.1 : ℤ) - (stepCount i pq.1.2 : ℤ)) := rfl

private def stepNat (i : Fin 24) (j : Fin 16) : ℕ :=
  Optimization.firstHitStep (prepFun j ∘ permAlgo i) 0

private lemma stepCount_eq_stepNat (i : Fin 24) (j : Fin 16) :
    stepCount i j = stepNat i j :=
  stepCount_eq_firstHitStep i j

private def recombEffNum (s : ℤ) : ℤ :=
  if 1 ≤ s ∧ s ≤ 4 then 4 - s else 0

private lemma recombEff_eq_num_div_three (s : ℤ) :
    recombEff s = (recombEffNum s : ℝ) / 3 := by
  rw [recombEff_apply, recombEffNum]
  split_ifs <;> simp

private def recombPlusNum (i : Fin 24) (p q : Fin 16) : ℤ :=
  recombEffNum ((stepNat i p : ℤ) + (stepNat i q : ℤ))

private def recombMinusNum (i : Fin 24) (p q : Fin 16) : ℤ :=
  recombEffNum ((stepNat i p : ℤ) - (stepNat i q : ℤ))

private lemma recombPlusPerf_eq_num_div_three (pq : disjointSumPairs) (i : Fin 24) :
    recombPlusPerf pq i = (recombPlusNum i pq.1.1 pq.1.2 : ℝ) / 3 := by
  rw [recombPlusPerf_apply, stepCount_eq_stepNat, stepCount_eq_stepNat,
    recombEff_eq_num_div_three, recombPlusNum]

private lemma recombMinusPerf_eq_num_div_three (pq : properDiffPairs) (i : Fin 24) :
    recombMinusPerf pq i = (recombMinusNum i pq.1.1 pq.1.2 : ℝ) / 3 := by
  rw [recombMinusPerf_apply, stepCount_eq_stepNat, stepCount_eq_stepNat,
    recombEff_eq_num_div_three, recombMinusNum]

private noncomputable def actIdx (σ : Equiv.Perm (Fin 4)) (j : Fin 16) : Fin 16 :=
  prepFunEquiv.symm (Optimization.domainPermAct σ (prepFun j))

private lemma prepFun_actIdx (σ : Equiv.Perm (Fin 4)) (j : Fin 16) :
    prepFun (actIdx σ j) = Optimization.domainPermAct σ (prepFun j) :=
  prepFunEquiv.apply_symm_apply _

private lemma actIdx_symm_apply (σ : Equiv.Perm (Fin 4)) (j : Fin 16) :
    actIdx σ.symm (actIdx σ j) = j := by
  apply prepFunEquiv.injective
  change prepFun (actIdx σ.symm (actIdx σ j)) = prepFun j
  rw [prepFun_actIdx, prepFun_actIdx]
  ext x
  simp [Optimization.domainPermAct_apply]

private lemma actIdx_injective (σ : Equiv.Perm (Fin 4)) :
    Function.Injective (actIdx σ) :=
  Function.LeftInverse.injective (actIdx_symm_apply σ)

private lemma one_le_actIdx_iff (σ : Equiv.Perm (Fin 4)) (j : Fin 16) :
    1 ≤ (actIdx σ j).1 ↔ 1 ≤ j.1 := by
  rw [← prepFun_ne_zero_iff, ← prepFun_ne_zero_iff, prepFun_actIdx]
  refine ⟨fun h heq ↦ h (by rw [heq]; rfl), fun h heq ↦ h ?_⟩
  ext x
  simpa [Optimization.domainPermAct_apply] using congrFun heq (σ⁻¹ x)

private lemma stepNat_permRightEquiv (σ : Equiv.Perm (Fin 4)) (k : Fin 24) (j : Fin 16) :
    stepNat (permRightEquiv σ.symm k) (actIdx σ j) = stepNat k j := by
  simp only [stepNat]
  congr 1
  ext t
  simp only [Function.comp_apply, prepFun_actIdx, permAlgo_permRightEquiv,
    Optimization.domainPermAct_apply]
  simp

private noncomputable def mapDisjointPair (σ : Equiv.Perm (Fin 4)) (pq : Fin 16 × Fin 16) :
    Fin 16 × Fin 16 :=
  let p' := actIdx σ pq.1
  let q' := actIdx σ pq.2
  if p'.1 < q'.1 then (p', q') else (q', p')

private lemma mapDisjointPair_mem (σ : Equiv.Perm (Fin 4)) {pq : Fin 16 × Fin 16}
    (hpq : pq ∈ disjointSumPairs) : mapDisjointPair σ pq ∈ disjointSumPairs := by
  rcases mem_disjointSumPairs_iff pq |>.mp hpq with ⟨hp1, hlt, hdisj⟩
  have hq1 : 1 ≤ pq.2.1 := lt_trans hp1 hlt
  have hne : actIdx σ pq.1 ≠ actIdx σ pq.2 :=
    fun heq ↦ Fin.ne_of_lt hlt (actIdx_injective σ heq)
  dsimp only [mapDisjointPair]
  split_ifs with hlt'
  · refine (mem_disjointSumPairs_iff _).mpr
      ⟨(one_le_actIdx_iff σ pq.1).2 hp1, hlt', fun x ↦ ?_⟩
    simpa only [prepFun_actIdx, Optimization.domainPermAct_apply] using hdisj (σ x)
  · have hlt'' : (actIdx σ pq.2).1 < (actIdx σ pq.1).1 :=
      lt_of_le_of_ne (Nat.le_of_not_lt hlt') (Fin.val_ne_of_ne hne.symm)
    refine (mem_disjointSumPairs_iff _).mpr
      ⟨(one_le_actIdx_iff σ pq.2).2 hq1, hlt'', fun x ↦ ?_⟩
    rw [add_comm]
    simpa only [prepFun_actIdx, Optimization.domainPermAct_apply] using hdisj (σ x)

private noncomputable def disjointPairEquiv (σ : Equiv.Perm (Fin 4)) :
    disjointSumPairs ≃ disjointSumPairs where
  toFun pq := ⟨mapDisjointPair σ pq.1, mapDisjointPair_mem σ pq.2⟩
  invFun pq := ⟨mapDisjointPair σ.symm pq.1, mapDisjointPair_mem σ.symm pq.2⟩
  left_inv pq := by
    rcases pq with ⟨⟨p, q⟩, hpq⟩
    have hlt : p.1 < q.1 := (mem_disjointSumPairs_iff _).mp hpq |>.2.1
    apply Subtype.ext
    by_cases h1 : (actIdx σ p).1 < (actIdx σ q).1
    · simp only [mapDisjointPair, h1, ↓reduceIte, actIdx_symm_apply, hlt]
    · simp only [mapDisjointPair, h1, ↓reduceIte, actIdx_symm_apply, not_lt.mpr hlt.le]
  right_inv pq := by
    rcases pq with ⟨⟨p, q⟩, hpq⟩
    have hlt : p.1 < q.1 := (mem_disjointSumPairs_iff _).mp hpq |>.2.1
    have hp : actIdx σ (actIdx σ.symm p) = p := actIdx_symm_apply σ.symm p
    have hq : actIdx σ (actIdx σ.symm q) = q := actIdx_symm_apply σ.symm q
    apply Subtype.ext
    by_cases h1 : (actIdx σ.symm p).1 < (actIdx σ.symm q).1
    · simp only [mapDisjointPair, h1, ↓reduceIte, hp, hq, hlt]
    · simp only [mapDisjointPair, h1, ↓reduceIte, hp, hq, not_lt.mpr hlt.le]

private noncomputable def properDiffPairEquiv (σ : Equiv.Perm (Fin 4)) :
    properDiffPairs ≃ properDiffPairs where
  toFun pq := ⟨(actIdx σ pq.1.1, actIdx σ pq.1.2), by
    rcases (mem_properDiffPairs_iff pq.1).mp pq.2 with ⟨hp1, hq1, hne, hle⟩
    refine (mem_properDiffPairs_iff _).mpr
      ⟨(one_le_actIdx_iff σ _).2 hp1, (one_le_actIdx_iff σ _).2 hq1,
        fun heq ↦ hne (actIdx_injective σ heq), fun x ↦ ?_⟩
    simpa only [prepFun_actIdx, Optimization.domainPermAct_apply] using hle (σ x)⟩
  invFun pq := ⟨(actIdx σ.symm pq.1.1, actIdx σ.symm pq.1.2), by
    rcases (mem_properDiffPairs_iff pq.1).mp pq.2 with ⟨hp1, hq1, hne, hle⟩
    refine (mem_properDiffPairs_iff _).mpr
      ⟨(one_le_actIdx_iff σ.symm _).2 hp1, (one_le_actIdx_iff σ.symm _).2 hq1,
        fun heq ↦ hne (actIdx_injective σ.symm heq), fun x ↦ ?_⟩
    simpa only [prepFun_actIdx, Optimization.domainPermAct_apply] using hle (σ.symm x)⟩
  left_inv pq := by
    rcases pq with ⟨⟨p, q⟩, hpq⟩
    apply Subtype.ext
    simp only [actIdx_symm_apply]
  right_inv pq := by
    rcases pq with ⟨⟨p, q⟩, hpq⟩
    apply Subtype.ext
    have hp : actIdx σ (actIdx σ.symm p) = p := actIdx_symm_apply σ.symm p
    have hq : actIdx σ (actIdx σ.symm q) = q := actIdx_symm_apply σ.symm q
    simp only [hp, hq]

/-- Joint $S_4 \times S_4$ equivariance of `recombPlusPerf`: for every algorithm $a_{i+1}$, there
exist bijections $\tau_+ : P_+ \simeq P_+$ and $\pi : \mathrm{Fin}\,24 \simeq \mathrm{Fin}\,24$
with $\pi(0) = i$ and `recombPlusPerf (τ₊ pq) (π k) = recombPlusPerf pq k`. -/
theorem recombPlusPerf_equivariant (i : Fin 24) :
    ∃ (τ : disjointSumPairs ≃ disjointSumPairs) (π : Fin 24 ≃ Fin 24),
      π 0 = i ∧ ∀ pq k, recombPlusPerf (τ pq) (π k) = recombPlusPerf pq k := by
  let σ : Equiv.Perm (Fin 4) := (permAlgo i).symm.trans (permAlgo 0)
  let π := permRightEquiv σ.symm
  have hπ0 : π 0 = i := by
    apply permAlgoEquiv.injective
    rw [permAlgoEquiv_apply, permAlgoEquiv_apply, permAlgo_permRightEquiv]
    ext x
    simp [σ]
  refine ⟨disjointPairEquiv σ, π, hπ0, fun pq k ↦ ?_⟩
  simp only [recombPlusPerf_apply, stepCount_eq_stepNat]
  by_cases h : (actIdx σ pq.1.1).1 < (actIdx σ pq.1.2).1
  · simp only [disjointPairEquiv, mapDisjointPair, h, ↓reduceIte, Equiv.coe_fn_mk]
    rw [stepNat_permRightEquiv, stepNat_permRightEquiv]
  · simp only [disjointPairEquiv, mapDisjointPair, h, ↓reduceIte, Equiv.coe_fn_mk]
    rw [stepNat_permRightEquiv, stepNat_permRightEquiv, add_comm]

/-- Joint $S_4 \times S_4$ equivariance of `recombMinusPerf`: for every algorithm $a_{i+1}$, there
exist bijections $\tau_- : P_- \simeq P_-$ and $\pi : \mathrm{Fin}\,24 \simeq \mathrm{Fin}\,24$
with $\pi(0) = i$ and `recombMinusPerf (τ₋ pq) (π k) = recombMinusPerf pq k`. -/
theorem recombMinusPerf_equivariant (i : Fin 24) :
    ∃ (τ : properDiffPairs ≃ properDiffPairs) (π : Fin 24 ≃ Fin 24),
      π 0 = i ∧ ∀ pq k, recombMinusPerf (τ pq) (π k) = recombMinusPerf pq k := by
  let σ : Equiv.Perm (Fin 4) := (permAlgo i).symm.trans (permAlgo 0)
  let π := permRightEquiv σ.symm
  have hπ0 : π 0 = i := by
    apply permAlgoEquiv.injective
    rw [permAlgoEquiv_apply, permAlgoEquiv_apply, permAlgo_permRightEquiv]
    ext x
    simp [σ]
  refine ⟨properDiffPairEquiv σ, π, hπ0, fun pq k ↦ ?_⟩
  simp only [recombMinusPerf_apply, stepCount_eq_stepNat, properDiffPairEquiv, Equiv.coe_fn_mk]
  rw [stepNat_permRightEquiv, stepNat_permRightEquiv]

private lemma firstHitStep_permAlgoPolicy (i : Fin 24) (g : Fin 4 → Fin 2) :
    Optimization.firstHitStep (Optimization.obsValueSeq (permAlgoPolicy i) g) 0 =
      Optimization.firstHitStep (g ∘ permAlgo i) 0 := by
  rw [permAlgoPolicy_def, Optimization.obsValueSeq_permPolicy]
  rfl

/-- Uniform pointwise sum column mean across all 24 algorithms on `disjointSumPairs`:
every algorithm achieves total pointwise efficiency $32/3$ and mean pointwise efficiency $32/75$
across the 25 disjoint sum pairs. -/
theorem mean_pointwiseSumPairs_eq (i : Fin 24) :
    (∑ pq : disjointSumPairs, Optimization.normalizedEfficiency 4
      (Optimization.firstHitStep (Optimization.obsValueSeq (permAlgoPolicy i)
        (prepFun pq.1.1 + prepFun pq.1.2)) 0)) / 25 = 32 / 75 := by
  let σ : Equiv.Perm (Fin 4) := (permAlgo i).symm.trans (permAlgo 0)
  let τ := disjointPairEquiv σ
  have hcol : ∀ pq : disjointSumPairs,
      Optimization.firstHitStep (Optimization.obsValueSeq (permAlgoPolicy 0)
        (prepFun pq.1.1 + prepFun pq.1.2)) 0 =
      Optimization.firstHitStep (Optimization.obsValueSeq (permAlgoPolicy i)
        (prepFun (τ pq).1.1 + prepFun (τ pq).1.2)) 0 := by
    intro pq
    rw [firstHitStep_permAlgoPolicy, firstHitStep_permAlgoPolicy]
    congr 1
    funext t
    have hact : ∀ p q : Fin 16,
        (prepFun (actIdx σ p) + prepFun (actIdx σ q)) (permAlgo i t) =
          (prepFun p + prepFun q) (permAlgo 0 t) := fun p q ↦ by
      simp only [Pi.add_apply, prepFun_actIdx, Optimization.domainPermAct_apply, σ,
        Equiv.trans_apply, Equiv.symm_apply_apply]
    by_cases h : (actIdx σ pq.1.1).1 < (actIdx σ pq.1.2).1
    · simp only [Function.comp_apply, τ, disjointPairEquiv, mapDisjointPair, h, ↓reduceIte,
        Equiv.coe_fn_mk]
      exact (hact pq.1.1 pq.1.2).symm
    · simp only [Function.comp_apply, τ, disjointPairEquiv, mapDisjointPair, h, ↓reduceIte,
        Equiv.coe_fn_mk]
      rw [add_comm (prepFun pq.1.1)]
      exact (hact pq.1.2 pq.1.1).symm
  have hsum_eq : (∑ pq : disjointSumPairs, Optimization.normalizedEfficiency 4
      (Optimization.firstHitStep (Optimization.obsValueSeq (permAlgoPolicy i)
        (prepFun pq.1.1 + prepFun pq.1.2)) 0)) =
      ∑ pq : disjointSumPairs, Optimization.normalizedEfficiency 4
        (Optimization.firstHitStep (Optimization.obsValueSeq (permAlgoPolicy 0)
          (prepFun pq.1.1 + prepFun pq.1.2)) 0) := by
    rw [← Fintype.sum_equiv τ _ _ fun pq ↦
      congrArg (Optimization.normalizedEfficiency 4) (hcol pq)]
  have hsum0_nat : (∑ pq ∈ disjointSumPairs,
      (4 - Optimization.firstHitStep ((prepFun pq.1 + prepFun pq.2) ∘ permAlgo 0) 0)) = 32 := by
    decide
  have hsum0 : (∑ pq : disjointSumPairs, Optimization.normalizedEfficiency 4
      (Optimization.firstHitStep (Optimization.obsValueSeq (permAlgoPolicy 0)
        (prepFun pq.1.1 + prepFun pq.1.2)) 0)) = 32 / 3 := by
    simp_rw [firstHitStep_permAlgoPolicy]
    simp only [Optimization.normalizedEfficiency_apply, Nat.cast_ofNat, Finset.univ_eq_attach]
    rw [Finset.sum_attach disjointSumPairs (fun pq ↦ ((4 : ℝ) -
      (Optimization.firstHitStep ((prepFun pq.1 + prepFun pq.2) ∘ permAlgo 0) 0 : ℝ)) /
      ((4 : ℝ) - 1)), show ((4 : ℝ) - 1) = 3 by norm_num, ← Finset.sum_div]
    have hle : ∀ pq ∈ disjointSumPairs,
        Optimization.firstHitStep ((prepFun pq.1 + prepFun pq.2) ∘ permAlgo 0) 0 ≤ 4 :=
      fun pq _ ↦ firstHitStep_le_card _ 0
    have hcast : (∑ pq ∈ disjointSumPairs, ((4 : ℝ) -
        (Optimization.firstHitStep ((prepFun pq.1 + prepFun pq.2) ∘ permAlgo 0) 0 : ℝ))) =
        ((∑ pq ∈ disjointSumPairs,
          (4 - Optimization.firstHitStep ((prepFun pq.1 + prepFun pq.2) ∘ permAlgo 0) 0) : ℕ) :
          ℝ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun pq hpq ↦ ?_
      rw [Nat.cast_sub (hle pq hpq)]
      norm_num
    rw [hcast, hsum0_nat]
    norm_num
  rw [hsum_eq, hsum0]
  norm_num

/-- Uniform pointwise difference column mean across all 24 algorithms on `properDiffPairs`:
every algorithm achieves total pointwise efficiency $125/3$ and mean pointwise efficiency $5/6$
across the 50 proper difference pairs. -/
theorem mean_properDiffPairs_eq (i : Fin 24) :
    (∑ pq : properDiffPairs, Optimization.normalizedEfficiency 4
      (Optimization.firstHitStep (Optimization.obsValueSeq (permAlgoPolicy i)
        (prepFun pq.1.1 - prepFun pq.1.2)) 0)) / 50 = 5 / 6 := by
  let σ : Equiv.Perm (Fin 4) := (permAlgo i).symm.trans (permAlgo 0)
  let τ := properDiffPairEquiv σ
  have hcol : ∀ pq : properDiffPairs,
      Optimization.firstHitStep (Optimization.obsValueSeq (permAlgoPolicy 0)
        (prepFun pq.1.1 - prepFun pq.1.2)) 0 =
      Optimization.firstHitStep (Optimization.obsValueSeq (permAlgoPolicy i)
        (prepFun (τ pq).1.1 - prepFun (τ pq).1.2)) 0 := by
    intro pq
    rw [firstHitStep_permAlgoPolicy, firstHitStep_permAlgoPolicy]
    congr 1
    funext t
    simp only [Function.comp_apply, Pi.sub_apply, τ, properDiffPairEquiv, Equiv.coe_fn_mk,
      prepFun_actIdx, Optimization.domainPermAct_apply, σ,
      Equiv.trans_apply, Equiv.symm_apply_apply]
  have hsum_eq : (∑ pq : properDiffPairs, Optimization.normalizedEfficiency 4
      (Optimization.firstHitStep (Optimization.obsValueSeq (permAlgoPolicy i)
        (prepFun pq.1.1 - prepFun pq.1.2)) 0)) =
      ∑ pq : properDiffPairs, Optimization.normalizedEfficiency 4
        (Optimization.firstHitStep (Optimization.obsValueSeq (permAlgoPolicy 0)
          (prepFun pq.1.1 - prepFun pq.1.2)) 0) := by
    rw [← Fintype.sum_equiv τ _ _ fun pq ↦
      congrArg (Optimization.normalizedEfficiency 4) (hcol pq)]
  have hsum0_nat : (∑ pq ∈ properDiffPairs,
      (4 - Optimization.firstHitStep ((prepFun pq.1 - prepFun pq.2) ∘ permAlgo 0) 0)) = 125 := by
    decide
  have hsum0 : (∑ pq : properDiffPairs, Optimization.normalizedEfficiency 4
      (Optimization.firstHitStep (Optimization.obsValueSeq (permAlgoPolicy 0)
        (prepFun pq.1.1 - prepFun pq.1.2)) 0)) = 125 / 3 := by
    simp_rw [firstHitStep_permAlgoPolicy]
    simp only [Optimization.normalizedEfficiency_apply, Nat.cast_ofNat, Finset.univ_eq_attach]
    rw [Finset.sum_attach properDiffPairs (fun pq ↦ ((4 : ℝ) -
      (Optimization.firstHitStep ((prepFun pq.1 - prepFun pq.2) ∘ permAlgo 0) 0 : ℝ)) /
      ((4 : ℝ) - 1)), show ((4 : ℝ) - 1) = 3 by norm_num, ← Finset.sum_div]
    have hle : ∀ pq ∈ properDiffPairs,
        Optimization.firstHitStep ((prepFun pq.1 - prepFun pq.2) ∘ permAlgo 0) 0 ≤ 4 :=
      fun pq _ ↦ firstHitStep_le_card _ 0
    have hcast : (∑ pq ∈ properDiffPairs, ((4 : ℝ) -
        (Optimization.firstHitStep ((prepFun pq.1 - prepFun pq.2) ∘ permAlgo 0) 0 : ℝ))) =
        ((∑ pq ∈ properDiffPairs,
          (4 - Optimization.firstHitStep ((prepFun pq.1 - prepFun pq.2) ∘ permAlgo 0) 0) : ℕ) :
          ℝ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun pq hpq ↦ ?_
      rw [Nat.cast_sub (hle pq hpq)]
      norm_num
    rw [hcast, hsum0_nat]
    norm_num
  rw [hsum_eq, hsum0]
  norm_num

/-- Column-sum invariance for `recombPlusPerf`: for every algorithm $a_{i+1}$ (`i : Fin 24`),
the sum of step-recombined efficiencies over `disjointSumPairs` equals `26 / 3`. -/
theorem sum_recombPlusPerf_eq (i : Fin 24) :
    ∑ pq : disjointSumPairs, recombPlusPerf pq i = 26 / 3 := by
  obtain ⟨τ, π, hπ0, heq⟩ := recombPlusPerf_equivariant i
  have h0 : ∑ pq : disjointSumPairs, recombPlusPerf pq i =
      ∑ pq : disjointSumPairs, recombPlusPerf pq 0 := by
    rw [← hπ0, ← Fintype.sum_equiv τ (fun pq ↦ recombPlusPerf (τ pq) (π 0))
      (fun pq ↦ recombPlusPerf pq (π 0)) (fun _ ↦ rfl)]
    exact Fintype.sum_congr _ _ fun pq ↦ heq pq 0
  have hsum_int : ∑ pq ∈ disjointSumPairs, recombPlusNum 0 pq.1 pq.2 = 26 := by decide
  rw [h0]
  simp_rw [recombPlusPerf_eq_num_div_three]
  rw [← Finset.sum_div, Finset.univ_eq_attach, Finset.sum_attach disjointSumPairs
    (fun pq ↦ (recombPlusNum 0 pq.1 pq.2 : ℝ)), ← Int.cast_sum, hsum_int]
  norm_num

/-- Column-mean invariance for `recombPlusPerf`: every algorithm $a_{i+1}$ has mean
step-recombined efficiency `26 / 75` across the 25 disjoint sum pairs. -/
theorem mean_recombPlusPerf_eq (i : Fin 24) :
    (∑ pq : disjointSumPairs, recombPlusPerf pq i) / 25 = 26 / 75 := by
  rw [sum_recombPlusPerf_eq i]
  norm_num

/-- Column-sum invariance for `recombMinusPerf`: for every algorithm $a_{i+1}$ (`i : Fin 24`),
the sum of step-recombined efficiencies over `properDiffPairs` equals `21`. -/
theorem sum_recombMinusPerf_eq (i : Fin 24) :
    ∑ pq : properDiffPairs, recombMinusPerf pq i = 21 := by
  obtain ⟨τ, π, hπ0, heq⟩ := recombMinusPerf_equivariant i
  have h0 : ∑ pq : properDiffPairs, recombMinusPerf pq i =
      ∑ pq : properDiffPairs, recombMinusPerf pq 0 := by
    rw [← hπ0, ← Fintype.sum_equiv τ (fun pq ↦ recombMinusPerf (τ pq) (π 0))
      (fun pq ↦ recombMinusPerf pq (π 0)) (fun _ ↦ rfl)]
    exact Fintype.sum_congr _ _ fun pq ↦ heq pq 0
  have hsum_int : ∑ pq ∈ properDiffPairs, recombMinusNum 0 pq.1 pq.2 = 63 := by decide
  rw [h0]
  simp_rw [recombMinusPerf_eq_num_div_three]
  rw [← Finset.sum_div, Finset.univ_eq_attach, Finset.sum_attach properDiffPairs
    (fun pq ↦ (recombMinusNum 0 pq.1 pq.2 : ℝ)), ← Int.cast_sum, hsum_int]
  norm_num

/-- Column-mean invariance for `recombMinusPerf`: every algorithm $a_{i+1}$ has mean
step-recombined efficiency `21 / 50` across the 50 proper difference pairs. -/
theorem mean_recombMinusPerf_eq (i : Fin 24) :
    (∑ pq : properDiffPairs, recombMinusPerf pq i) / 50 = 21 / 50 := by
  rw [sum_recombMinusPerf_eq i]

/-- `24 × 24` empirical Pearson correlation matrix of algorithm performance profiles on the
step-recombined binary sum benchmark `recombPlusPerf` (Figure 5). -/
noncomputable def recombPlusCorrMatrix : Matrix (Fin 24) (Fin 24) ℝ :=
  Matrix.of fun i j ↦ ProbabilityTheory.empiricalCorrelation
    (fun pq : disjointSumPairs ↦ recombPlusPerf pq i)
    (fun pq : disjointSumPairs ↦ recombPlusPerf pq j)

/-- Unfolding of `recombPlusCorrMatrix`. -/
theorem recombPlusCorrMatrix_def :
    recombPlusCorrMatrix = Matrix.of fun i j ↦ ProbabilityTheory.empiricalCorrelation
      (fun pq : disjointSumPairs ↦ recombPlusPerf pq i)
      (fun pq : disjointSumPairs ↦ recombPlusPerf pq j) := rfl

/-- Pointwise evaluation of `recombPlusCorrMatrix`. -/
@[simp, grind =]
theorem recombPlusCorrMatrix_apply (i j : Fin 24) :
    recombPlusCorrMatrix i j = ProbabilityTheory.empiricalCorrelation
      (fun pq : disjointSumPairs ↦ recombPlusPerf pq i)
      (fun pq : disjointSumPairs ↦ recombPlusPerf pq j) := rfl

/-- `24 × 24` empirical Pearson correlation matrix of algorithm performance profiles on the
step-recombined binary difference benchmark `recombMinusPerf` (Figure 7). -/
noncomputable def recombMinusCorrMatrix : Matrix (Fin 24) (Fin 24) ℝ :=
  Matrix.of fun i j ↦ ProbabilityTheory.empiricalCorrelation
    (fun pq : properDiffPairs ↦ recombMinusPerf pq i)
    (fun pq : properDiffPairs ↦ recombMinusPerf pq j)

/-- Unfolding of `recombMinusCorrMatrix`. -/
theorem recombMinusCorrMatrix_def :
    recombMinusCorrMatrix = Matrix.of fun i j ↦ ProbabilityTheory.empiricalCorrelation
      (fun pq : properDiffPairs ↦ recombMinusPerf pq i)
      (fun pq : properDiffPairs ↦ recombMinusPerf pq j) := rfl

/-- Pointwise evaluation of `recombMinusCorrMatrix`. -/
@[simp, grind =]
theorem recombMinusCorrMatrix_apply (i j : Fin 24) :
    recombMinusCorrMatrix i j = ProbabilityTheory.empiricalCorrelation
      (fun pq : properDiffPairs ↦ recombMinusPerf pq i)
      (fun pq : properDiffPairs ↦ recombMinusPerf pq j) := rfl

/-- Every algorithm $a_{i+1}$ has the exact same multiset of pairwise correlations across `Fin 24`
in `recombPlusCorrMatrix` as $a_1$ (`i = 0`), by $S_4$ equivariance. -/
theorem recombPlusCorrMatrix_row_multiset_eq (i : Fin 24) :
    (Finset.univ.val.map fun l ↦ recombPlusCorrMatrix i l) =
      (Finset.univ.val.map fun l ↦ recombPlusCorrMatrix 0 l) := by
  obtain ⟨τ, π, hπ0, heq⟩ := recombPlusPerf_equivariant i
  have hmult := ProbabilityTheory.empiricalCorrelation_multiset_eq_of_equivariant
    recombPlusPerf τ π heq 0
  simpa only [recombPlusCorrMatrix_apply, hπ0] using hmult

/-- Every algorithm $a_{i+1}$ has the exact same multiset of pairwise correlations across `Fin 24`
in `recombMinusCorrMatrix` as $a_1$ (`i = 0`), by $S_4$ equivariance. -/
theorem recombMinusCorrMatrix_row_multiset_eq (i : Fin 24) :
    (Finset.univ.val.map fun l ↦ recombMinusCorrMatrix i l) =
      (Finset.univ.val.map fun l ↦ recombMinusCorrMatrix 0 l) := by
  obtain ⟨τ, π, hπ0, heq⟩ := recombMinusPerf_equivariant i
  have hmult := ProbabilityTheory.empiricalCorrelation_multiset_eq_of_equivariant
    recombMinusPerf τ π heq 0
  simpa only [recombMinusCorrMatrix_apply, hπ0] using hmult

private lemma sampleCovariance_int_div_three {α : Type*} [Fintype α]
    (u v : α → ℤ) {N S : ℤ} (hN : (Fintype.card α : ℤ) = N) (hNpos : 0 < N)
    (hSu : ∑ k : α, u k = S) (hSv : ∑ k : α, v k = S) :
    ProbabilityTheory.sampleCovariance (fun k ↦ (u k : ℝ) / 3) (fun k ↦ (v k : ℝ) / 3) =
      ((N * (∑ k : α, u k * v k) - S * S : ℤ) : ℝ) / (9 * (N : ℝ) ^ 2) := by
  have hcard : (Fintype.card α : ℝ) = (N : ℝ) := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hNpos.ne'
  have hmu : ProbabilityTheory.sampleMean (fun k ↦ (u k : ℝ) / 3) = (S : ℝ) / (3 * (N : ℝ)) := by
    rw [ProbabilityTheory.sampleMean_apply, hcard, ← Finset.sum_div, ← Int.cast_sum, hSu]
    ring
  have hmv : ProbabilityTheory.sampleMean (fun k ↦ (v k : ℝ) / 3) = (S : ℝ) / (3 * (N : ℝ)) := by
    rw [ProbabilityTheory.sampleMean_apply, hcard, ← Finset.sum_div, ← Int.cast_sum, hSv]
    ring
  rw [ProbabilityTheory.sampleCovariance_def, hmu, hmv, hcard]
  have hterm : ∀ k : α,
      ((u k : ℝ) / 3 - (S : ℝ) / (3 * (N : ℝ))) *
        ((v k : ℝ) / 3 - (S : ℝ) / (3 * (N : ℝ))) =
      ((u k : ℝ) * (v k : ℝ) - (S : ℝ) / (N : ℝ) * (u k : ℝ) -
        (S : ℝ) / (N : ℝ) * (v k : ℝ) + (S : ℝ) ^ 2 / (N : ℝ) ^ 2) / 9 := fun k ↦ by
    ring
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have huv : (∑ k : α, (u k : ℝ) * (v k : ℝ)) = ((∑ k : α, u k * v k : ℤ) : ℝ) := by
    push_cast; rfl
  have hu : (∑ k : α, (u k : ℝ)) = (S : ℝ) := by exact_mod_cast hSu
  have hv : (∑ k : α, (v k : ℝ)) = (S : ℝ) := by exact_mod_cast hSv
  rw [huv, hu, hv]
  push_cast
  field_simp
  ring

private lemma empiricalCorrelation_int_div_three {α : Type*} [Fintype α]
    (f g : α → ℤ) {N : ℤ} (hN : (Fintype.card α : ℤ) = N) (hNpos : 0 < N)
    {S D C : ℤ} (hSf : ∑ k : α, f k = S) (hSg : ∑ k : α, g k = S)
    (hDf : N * (∑ k : α, f k * f k) - S * S = D)
    (hDg : N * (∑ k : α, g k * g k) - S * S = D)
    (hDpos : 0 < D)
    (hC : N * (∑ k : α, f k * g k) - S * S = C) :
    ProbabilityTheory.empiricalCorrelation
      (fun k ↦ (f k : ℝ) / 3) (fun k ↦ (g k : ℝ) / 3) = (C : ℝ) / (D : ℝ) := by
  rw [ProbabilityTheory.empiricalCorrelation_def, ProbabilityTheory.sampleStdDev_def,
    ProbabilityTheory.sampleStdDev_def, ← ProbabilityTheory.sampleCovariance_self,
    ← ProbabilityTheory.sampleCovariance_self,
    sampleCovariance_int_div_three f g hN hNpos hSf hSg,
    sampleCovariance_int_div_three f f hN hNpos hSf hSf,
    sampleCovariance_int_div_three g g hN hNpos hSg hSg, hC, hDf, hDg]
  have hnonneg : 0 ≤ (D : ℝ) / (9 * (N : ℝ) ^ 2) := by positivity
  rw [Real.mul_self_sqrt hnonneg]
  have hden : 9 * (N : ℝ) ^ 2 ≠ 0 := by positivity
  field_simp

private lemma recombPlusCorr_eval (i j : Fin 24) {D C : ℤ} (hDpos : 0 < D)
    (hDi : 25 * (∑ pq ∈ disjointSumPairs, recombPlusNum i pq.1 pq.2 * recombPlusNum i pq.1 pq.2) -
      26 * 26 = D)
    (hDj : 25 * (∑ pq ∈ disjointSumPairs, recombPlusNum j pq.1 pq.2 * recombPlusNum j pq.1 pq.2) -
      26 * 26 = D)
    (hC : 25 * (∑ pq ∈ disjointSumPairs, recombPlusNum i pq.1 pq.2 * recombPlusNum j pq.1 pq.2) -
      26 * 26 = C) :
    recombPlusCorrMatrix i j = (C : ℝ) / (D : ℝ) := by
  have hN : (Fintype.card disjointSumPairs : ℤ) = 25 := by
    rw [Fintype.card_coe, card_disjointSumPairs]; norm_num
  have hS : ∀ k : Fin 24, ∑ pq : disjointSumPairs, recombPlusNum k pq.1.1 pq.1.2 = 26 := by
    intro k
    have hsum := sum_recombPlusPerf_eq k
    simp_rw [recombPlusPerf_eq_num_div_three, ← Finset.sum_div] at hsum
    have hsum' : (∑ pq : disjointSumPairs, (recombPlusNum k pq.1.1 pq.1.2 : ℝ)) = 26 := by
      linarith
    exact_mod_cast hsum'
  rw [recombPlusCorrMatrix_apply]
  simp_rw [recombPlusPerf_eq_num_div_three]
  refine empiricalCorrelation_int_div_three
    (fun pq : disjointSumPairs ↦ recombPlusNum i pq.1.1 pq.1.2)
    (fun pq : disjointSumPairs ↦ recombPlusNum j pq.1.1 pq.1.2)
    hN (by decide) (hS i) (hS j) ?_ ?_ hDpos ?_
  · rw [Finset.univ_eq_attach, Finset.sum_attach disjointSumPairs
      (fun pq ↦ recombPlusNum i pq.1 pq.2 * recombPlusNum i pq.1 pq.2)]
    exact hDi
  · rw [Finset.univ_eq_attach, Finset.sum_attach disjointSumPairs
      (fun pq ↦ recombPlusNum j pq.1 pq.2 * recombPlusNum j pq.1 pq.2)]
    exact hDj
  · rw [Finset.univ_eq_attach, Finset.sum_attach disjointSumPairs
      (fun pq ↦ recombPlusNum i pq.1 pq.2 * recombPlusNum j pq.1 pq.2)]
    exact hC

private lemma recombMinusCorr_eval (i j : Fin 24) {D C : ℤ} (hDpos : 0 < D)
    (hDi : 50 * (∑ pq ∈ properDiffPairs, recombMinusNum i pq.1 pq.2 * recombMinusNum i pq.1 pq.2) -
      63 * 63 = D)
    (hDj : 50 * (∑ pq ∈ properDiffPairs, recombMinusNum j pq.1 pq.2 * recombMinusNum j pq.1 pq.2) -
      63 * 63 = D)
    (hC : 50 * (∑ pq ∈ properDiffPairs, recombMinusNum i pq.1 pq.2 * recombMinusNum j pq.1 pq.2) -
      63 * 63 = C) :
    recombMinusCorrMatrix i j = (C : ℝ) / (D : ℝ) := by
  have hN : (Fintype.card properDiffPairs : ℤ) = 50 := by
    rw [Fintype.card_coe, card_properDiffPairs]; norm_num
  have hS : ∀ k : Fin 24, ∑ pq : properDiffPairs, recombMinusNum k pq.1.1 pq.1.2 = 63 := by
    intro k
    have hsum := sum_recombMinusPerf_eq k
    simp_rw [recombMinusPerf_eq_num_div_three, ← Finset.sum_div] at hsum
    have hsum' : (∑ pq : properDiffPairs, (recombMinusNum k pq.1.1 pq.1.2 : ℝ)) = 63 := by
      linarith
    exact_mod_cast hsum'
  rw [recombMinusCorrMatrix_apply]
  simp_rw [recombMinusPerf_eq_num_div_three]
  refine empiricalCorrelation_int_div_three
    (fun pq : properDiffPairs ↦ recombMinusNum i pq.1.1 pq.1.2)
    (fun pq : properDiffPairs ↦ recombMinusNum j pq.1.1 pq.1.2)
    hN (by decide) (hS i) (hS j) ?_ ?_ hDpos ?_
  · rw [Finset.univ_eq_attach, Finset.sum_attach properDiffPairs
      (fun pq ↦ recombMinusNum i pq.1 pq.2 * recombMinusNum i pq.1 pq.2)]
    exact hDi
  · rw [Finset.univ_eq_attach, Finset.sum_attach properDiffPairs
      (fun pq ↦ recombMinusNum j pq.1 pq.2 * recombMinusNum j pq.1 pq.2)]
    exact hDj
  · rw [Finset.univ_eq_attach, Finset.sum_attach properDiffPairs
      (fun pq ↦ recombMinusNum i pq.1 pq.2 * recombMinusNum j pq.1 pq.2)]
    exact hC

/-- Exact rational correlation identities in `recombPlusCorrMatrix` (Figure 5):
- Twin pairs `(a₁, a₂)`, `(a₃, a₄)`, `(a₅, a₆)` have correlation `1`.
- `recombPlusCorrMatrix 0 2 = 87 / 137` (`0.63 < c < 0.64`).
- `recombPlusCorrMatrix 0 6 = 149 / 274` (`0.54 < c < 0.55`).
- `recombPlusCorrMatrix 2 8 = -1 / 274` (`-0.01 < c < 0`). -/
theorem recombPlusCorrMatrix_identities :
    recombPlusCorrMatrix 0 1 = 1 ∧
      recombPlusCorrMatrix 2 3 = 1 ∧
      recombPlusCorrMatrix 4 5 = 1 ∧
      recombPlusCorrMatrix 0 2 = 87 / 137 ∧
      (0.63 : ℝ) < recombPlusCorrMatrix 0 2 ∧ recombPlusCorrMatrix 0 2 < 0.64 ∧
      recombPlusCorrMatrix 0 6 = 149 / 274 ∧
      (0.54 : ℝ) < recombPlusCorrMatrix 0 6 ∧ recombPlusCorrMatrix 0 6 < 0.55 ∧
      recombPlusCorrMatrix 2 8 = -1 / 274 ∧
      (-0.01 : ℝ) < recombPlusCorrMatrix 2 8 ∧ recombPlusCorrMatrix 2 8 < 0 := by
  have hd0 : 25 * (∑ pq ∈ disjointSumPairs,
      recombPlusNum 0 pq.1 pq.2 * recombPlusNum 0 pq.1 pq.2) - 26 * 26 = 274 := by decide
  have hd1 : 25 * (∑ pq ∈ disjointSumPairs,
      recombPlusNum 1 pq.1 pq.2 * recombPlusNum 1 pq.1 pq.2) - 26 * 26 = 274 := by decide
  have hd2 : 25 * (∑ pq ∈ disjointSumPairs,
      recombPlusNum 2 pq.1 pq.2 * recombPlusNum 2 pq.1 pq.2) - 26 * 26 = 274 := by decide
  have hd3 : 25 * (∑ pq ∈ disjointSumPairs,
      recombPlusNum 3 pq.1 pq.2 * recombPlusNum 3 pq.1 pq.2) - 26 * 26 = 274 := by decide
  have hd4 : 25 * (∑ pq ∈ disjointSumPairs,
      recombPlusNum 4 pq.1 pq.2 * recombPlusNum 4 pq.1 pq.2) - 26 * 26 = 274 := by decide
  have hd5 : 25 * (∑ pq ∈ disjointSumPairs,
      recombPlusNum 5 pq.1 pq.2 * recombPlusNum 5 pq.1 pq.2) - 26 * 26 = 274 := by decide
  have hd6 : 25 * (∑ pq ∈ disjointSumPairs,
      recombPlusNum 6 pq.1 pq.2 * recombPlusNum 6 pq.1 pq.2) - 26 * 26 = 274 := by decide
  have hd8 : 25 * (∑ pq ∈ disjointSumPairs,
      recombPlusNum 8 pq.1 pq.2 * recombPlusNum 8 pq.1 pq.2) - 26 * 26 = 274 := by decide
  have hc01 : 25 * (∑ pq ∈ disjointSumPairs,
      recombPlusNum 0 pq.1 pq.2 * recombPlusNum 1 pq.1 pq.2) - 26 * 26 = 274 := by decide
  have hc23 : 25 * (∑ pq ∈ disjointSumPairs,
      recombPlusNum 2 pq.1 pq.2 * recombPlusNum 3 pq.1 pq.2) - 26 * 26 = 274 := by decide
  have hc45 : 25 * (∑ pq ∈ disjointSumPairs,
      recombPlusNum 4 pq.1 pq.2 * recombPlusNum 5 pq.1 pq.2) - 26 * 26 = 274 := by decide
  have hc02 : 25 * (∑ pq ∈ disjointSumPairs,
      recombPlusNum 0 pq.1 pq.2 * recombPlusNum 2 pq.1 pq.2) - 26 * 26 = 174 := by decide
  have hc06 : 25 * (∑ pq ∈ disjointSumPairs,
      recombPlusNum 0 pq.1 pq.2 * recombPlusNum 6 pq.1 pq.2) - 26 * 26 = 149 := by decide
  have hc28 : 25 * (∑ pq ∈ disjointSumPairs,
      recombPlusNum 2 pq.1 pq.2 * recombPlusNum 8 pq.1 pq.2) - 26 * 26 = -1 := by decide
  have h01 : recombPlusCorrMatrix 0 1 = 1 := by
    rw [recombPlusCorr_eval 0 1 (by decide) hd0 hd1 hc01]; norm_num
  have h23 : recombPlusCorrMatrix 2 3 = 1 := by
    rw [recombPlusCorr_eval 2 3 (by decide) hd2 hd3 hc23]; norm_num
  have h45 : recombPlusCorrMatrix 4 5 = 1 := by
    rw [recombPlusCorr_eval 4 5 (by decide) hd4 hd5 hc45]; norm_num
  have h02 : recombPlusCorrMatrix 0 2 = 87 / 137 := by
    rw [recombPlusCorr_eval 0 2 (by decide) hd0 hd2 hc02]
    norm_num
  have h06 : recombPlusCorrMatrix 0 6 = 149 / 274 := by
    rw [recombPlusCorr_eval 0 6 (by decide) hd0 hd6 hc06]
    norm_num
  have h28 : recombPlusCorrMatrix 2 8 = -1 / 274 := by
    rw [recombPlusCorr_eval 2 8 (by decide) hd2 hd8 hc28]
    norm_num
  refine ⟨h01, h23, h45, h02, ?_, ?_, h06, ?_, ?_, h28, ?_, ?_⟩
  · rw [h02]; norm_num
  · rw [h02]; norm_num
  · rw [h06]; norm_num
  · rw [h06]; norm_num
  · rw [h28]; norm_num
  · rw [h28]; norm_num

/-- Row-centering properties on $f_5 + f_{12} = f_{16}$ (`pq = (4, 11) ∈ disjointSumPairs`):
pointwise addition produces the constant all-ones function $f_{16}$ (`prepFun 15`) whose
efficiency profile is identically `0` with `ProbabilityTheory.centerVec = 0`, while the
step-recombined row `recombPlusPerf ⟨(4, 11), _⟩` has row mean `1 / 6` across `Fin 24` and
zero-sum centered profile. -/
theorem rowCenter_f5_add_f12_eq_f16 :
    ((4 : Fin 16), (11 : Fin 16)) ∈ disjointSumPairs ∧
      (∀ x : Fin 4, (prepFun 15 x).1 = (prepFun 4 x).1 + (prepFun 11 x).1) ∧
      ProbabilityTheory.centerVec (fun i : Fin 24 ↦ efficiencyScore i 15) = 0 ∧
      let pq : disjointSumPairs := ⟨(4, 11), by decide⟩
      (∑ i : Fin 24, recombPlusPerf pq i) / 24 = 1 / 6 ∧
        ∑ i : Fin 24, ProbabilityTheory.centerVec (fun k : Fin 24 ↦ recombPlusPerf pq k) i = 0 := by
  have hmem : ((4 : Fin 16), (11 : Fin 16)) ∈ disjointSumPairs := by decide
  have hadd : ∀ x : Fin 4, (prepFun 15 x).1 = (prepFun 4 x).1 + (prepFun 11 x).1 := by decide
  have hzero15 : (fun i : Fin 24 ↦ efficiencyScore i 15) = fun _ ↦ 0 := by
    ext i
    exact (table3_table4_row_witnesses i).2.2.2.1
  have hcenter15 : ProbabilityTheory.centerVec (fun i : Fin 24 ↦ efficiencyScore i 15) = 0 := by
    rw [hzero15]
    exact ProbabilityTheory.centerVec_const 0
  let pq : disjointSumPairs := ⟨(4, 11), hmem⟩
  have hrow_int : ∑ i : Fin 24, recombPlusNum i 4 11 = 12 := by decide
  have hrow_sum : ∑ i : Fin 24, recombPlusPerf pq i = 4 := by
    simp_rw [pq, recombPlusPerf_eq_num_div_three, ← Finset.sum_div, ← Int.cast_sum, hrow_int]
    norm_num
  refine ⟨hmem, hadd, hcenter15, ?_, ProbabilityTheory.sum_centerVec _⟩
  rw [hrow_sum]
  norm_num

/-- Exact rational correlation identities in `recombMinusCorrMatrix` (Figure 7):
- `recombMinusCorrMatrix 0 1 = 2331 / 3481` (`0.669 < c < 0.670`).
- `recombMinusCorrMatrix 0 2 = 1781 / 3481` (`0.51 < c < 0.52`).
- `recombMinusCorrMatrix 0 6 = 781 / 3481` (`0.22 < c < 0.23`).
- `recombMinusCorrMatrix 0 7 = -369 / 3481` (`-0.11 < c < -0.10`).
- `recombMinusCorrMatrix 0 14 = -1219 / 3481` (`-0.36 < c < -0.35`). -/
theorem recombMinusCorrMatrix_identities :
    recombMinusCorrMatrix 0 1 = 2331 / 3481 ∧
      (0.669 : ℝ) < recombMinusCorrMatrix 0 1 ∧ recombMinusCorrMatrix 0 1 < 0.670 ∧
      recombMinusCorrMatrix 0 2 = 1781 / 3481 ∧
      (0.51 : ℝ) < recombMinusCorrMatrix 0 2 ∧ recombMinusCorrMatrix 0 2 < 0.52 ∧
      recombMinusCorrMatrix 0 6 = 781 / 3481 ∧
      (0.22 : ℝ) < recombMinusCorrMatrix 0 6 ∧ recombMinusCorrMatrix 0 6 < 0.23 ∧
      recombMinusCorrMatrix 0 7 = -369 / 3481 ∧
      (-0.11 : ℝ) < recombMinusCorrMatrix 0 7 ∧ recombMinusCorrMatrix 0 7 < -0.10 ∧
      recombMinusCorrMatrix 0 14 = -1219 / 3481 ∧
      (-0.36 : ℝ) < recombMinusCorrMatrix 0 14 ∧ recombMinusCorrMatrix 0 14 < -0.35 := by
  have hd0 : 50 * (∑ pq ∈ properDiffPairs,
      recombMinusNum 0 pq.1 pq.2 * recombMinusNum 0 pq.1 pq.2) - 63 * 63 = 3481 := by decide
  have hd1 : 50 * (∑ pq ∈ properDiffPairs,
      recombMinusNum 1 pq.1 pq.2 * recombMinusNum 1 pq.1 pq.2) - 63 * 63 = 3481 := by decide
  have hd2 : 50 * (∑ pq ∈ properDiffPairs,
      recombMinusNum 2 pq.1 pq.2 * recombMinusNum 2 pq.1 pq.2) - 63 * 63 = 3481 := by decide
  have hd6 : 50 * (∑ pq ∈ properDiffPairs,
      recombMinusNum 6 pq.1 pq.2 * recombMinusNum 6 pq.1 pq.2) - 63 * 63 = 3481 := by decide
  have hd7 : 50 * (∑ pq ∈ properDiffPairs,
      recombMinusNum 7 pq.1 pq.2 * recombMinusNum 7 pq.1 pq.2) - 63 * 63 = 3481 := by decide
  have hd14 : 50 * (∑ pq ∈ properDiffPairs,
      recombMinusNum 14 pq.1 pq.2 * recombMinusNum 14 pq.1 pq.2) - 63 * 63 = 3481 := by decide
  have hc01 : 50 * (∑ pq ∈ properDiffPairs,
      recombMinusNum 0 pq.1 pq.2 * recombMinusNum 1 pq.1 pq.2) - 63 * 63 = 2331 := by decide
  have hc02 : 50 * (∑ pq ∈ properDiffPairs,
      recombMinusNum 0 pq.1 pq.2 * recombMinusNum 2 pq.1 pq.2) - 63 * 63 = 1781 := by decide
  have hc06 : 50 * (∑ pq ∈ properDiffPairs,
      recombMinusNum 0 pq.1 pq.2 * recombMinusNum 6 pq.1 pq.2) - 63 * 63 = 781 := by decide
  have hc07 : 50 * (∑ pq ∈ properDiffPairs,
      recombMinusNum 0 pq.1 pq.2 * recombMinusNum 7 pq.1 pq.2) - 63 * 63 = -369 := by decide
  have hc014 : 50 * (∑ pq ∈ properDiffPairs,
      recombMinusNum 0 pq.1 pq.2 * recombMinusNum 14 pq.1 pq.2) - 63 * 63 = -1219 := by decide
  have h01 : recombMinusCorrMatrix 0 1 = 2331 / 3481 := by
    rw [recombMinusCorr_eval 0 1 (by decide) hd0 hd1 hc01]; norm_num
  have h02 : recombMinusCorrMatrix 0 2 = 1781 / 3481 := by
    rw [recombMinusCorr_eval 0 2 (by decide) hd0 hd2 hc02]; norm_num
  have h06 : recombMinusCorrMatrix 0 6 = 781 / 3481 := by
    rw [recombMinusCorr_eval 0 6 (by decide) hd0 hd6 hc06]; norm_num
  have h07 : recombMinusCorrMatrix 0 7 = -369 / 3481 := by
    rw [recombMinusCorr_eval 0 7 (by decide) hd0 hd7 hc07]; norm_num
  have h014 : recombMinusCorrMatrix 0 14 = -1219 / 3481 := by
    rw [recombMinusCorr_eval 0 14 (by decide) hd0 hd14 hc014]; norm_num
  refine ⟨h01, ?_, ?_, h02, ?_, ?_, h06, ?_, ?_, h07, ?_, ?_, h014, ?_, ?_⟩
  · rw [h01]; norm_num
  · rw [h01]; norm_num
  · rw [h02]; norm_num
  · rw [h02]; norm_num
  · rw [h06]; norm_num
  · rw [h06]; norm_num
  · rw [h07]; norm_num
  · rw [h07]; norm_num
  · rw [h014]; norm_num
  · rw [h014]; norm_num

end AlgebraicRecombinationBenchmarks

end Papers.arxiv_2603_03613
