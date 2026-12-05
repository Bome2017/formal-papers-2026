module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Battini, Marko Milenković, "ETH
   Flippers Approach to Parallel Reconfiguration of Triangulations: SAT formulation and
   Heuristics", arXiv:2603.22456, https://arxiv.org/abs/2603.22456. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_22456.TwoSAT
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Solving: Triangle-Inequality Lower Bounds, Pruning, and Dispersion Score

Formalizes Section 5 (and the subproblem lower bound of Section 7) of `arXiv:2603.22456`
(`main.tex:376-393, 425-427`):
* Pairwise triangle-inequality lower bound `d i + d j ≥ D_{i,j}` and its summed form
  `∑_{i < j} D_{i,j} ≤ (m - 1) * ∑_i d_i` (`main.tex:378`).
* Soundness of suffix branch pruning (`S - ∑_{k=1}^i d_k < s_dist(m - i)`), prefix satisfiability
  pruning (`main.tex:378-379`), and general subproblem lower bounds (`main.tex:425-427`).
* The dispersion scoring function `S(d) = ∑_{i < j} |d_i - d_j|` (`main.tex:385`): zero iff
  constant, permutation invariance, and sorted closed form.
* The paper's open optimality conjecture (`main.tex:389-391`) stated strictly as an unassumed
  `Prop` definition `DistanceOrderingConjecture` (zero axioms).

## Main definitions

* `Papers.arxiv_2603_22456.IsFeasibleDistanceVec`, `Papers.arxiv_2603_22456.optCenterCost`.
* `Papers.arxiv_2603_22456.suffixTriangulations`,
  `Papers.arxiv_2603_22456.prefixTriangulations`.
* `Papers.arxiv_2603_22456.dispersionScore`.
* `Papers.arxiv_2603_22456.candidateDistanceVectors`,
  `Papers.arxiv_2603_22456.queriesToFirstSat`,
  `Papers.arxiv_2603_22456.DistanceOrderingConjecture`.

## Main results

* `Papers.arxiv_2603_22456.feasible_pairwise_triangle`,
  `Papers.arxiv_2603_22456.feasible_summed_pairwise_lower_bound`.
* `Papers.arxiv_2603_22456.suffix_pruning_sound`,
  `Papers.arxiv_2603_22456.prefix_pruning_sound`,
  `Papers.arxiv_2603_22456.subproblem_optCenterCost_le`.
* `Papers.arxiv_2603_22456.dispersionScore_eq_zero_iff`,
  `Papers.arxiv_2603_22456.dispersionScore_perm`,
  `Papers.arxiv_2603_22456.dispersionScore_monotone`.
-/

public section

namespace Papers.arxiv_2603_22456

open Finset

/-! ### Feasible distance vectors, lower bounds, and branch pruning (`main.tex:378-379`) -/

/-- A distance budget vector `d : Fin m → ℕ` is **feasible** for `T : Fin m → Triangulation P`
when there exists a common central triangulation `C` reachable from each `T i` in at most `d i`
parallel flip rounds. -/
def IsFeasibleDistanceVec {P : Finset Point2D} (hP : InGeneralPosition P)
    {m : ℕ} (T : Fin m → Triangulation P) (d : Fin m → ℕ) : Prop :=
  ∃ C : Triangulation P, ∀ i : Fin m, ParallelFlipReach hP (d i) (T i) C

/-- **Pairwise triangle-inequality lower bound (`main.tex:378`)**: every feasible distance vector
satisfies `D_{i,j} ≤ d_i + d_j` for all pairs `i, j`. -/
theorem feasible_pairwise_triangle {P : Finset Point2D} (hP : InGeneralPosition P)
    {m : ℕ} {T : Fin m → Triangulation P} {d : Fin m → ℕ}
    (hf : IsFeasibleDistanceVec hP T d) (i j : Fin m) :
    pflipDist hP (T i) (T j) ≤ (d i : ℕ∞) + (d j : ℕ∞) := by
  obtain ⟨C, hC⟩ := hf
  have h1 : pflipDist hP (T i) C ≤ (d i : ℕ∞) := pflipDist_le_iff.mpr (hC i)
  have h2 : pflipDist hP C (T j) ≤ (d j : ℕ∞) := by
    rw [pflipDist_symm]; exact pflipDist_le_iff.mpr (hC j)
  exact (pflipDist_triangle hP (T i) C (T j)).trans (add_le_add h1 h2)

/-- Sum of pairwise parallel flip distances `∑_{i < j} D_{i,j}` over all unordered pairs. -/
noncomputable def pairDistSum {P : Finset Point2D} (hP : InGeneralPosition P)
    {m : ℕ} (T : Fin m → Triangulation P) : ℕ∞ :=
  ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), pflipDist hP (T i) (T j)

/-- Helper: summing `f i + f j` over all pairs `i < j` in `Fin m` equals `(m - 1) * ∑ i, f i`. -/
private theorem sum_pairs_add {m : ℕ} (f : Fin m → ℕ∞) :
    (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), (f i + f j)) =
      ((m - 1 : ℕ) : ℕ∞) * ∑ i : Fin m, f i := by
  have h1 : ∀ i : Fin m,
      (∑ j ∈ Finset.univ.filter (i < ·), (f i + f j)) =
        ((Finset.univ.filter (i < ·)).card : ℕ∞) * f i +
          ∑ j ∈ Finset.univ.filter (i < ·), f j := by
    intro i
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  simp_rw [h1, Finset.sum_add_distrib]
  -- Swap the order of summation in the second term: `∑_{i} ∑_{j > i} f j = ∑_{j} (#{i < j}) * f j`.
  have hswap :
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), f j) =
        ∑ j : Fin m, ((Finset.univ.filter (· < j)).card : ℕ∞) * f j := by
    trans (∑ i : Fin m, ∑ j : Fin m, if i < j then f j else 0)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_filter]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap, ← Finset.sum_add_distrib]
  have hcard : ∀ i : Fin m,
      (Finset.univ.filter (i < ·)).card + (Finset.univ.filter (· < i)).card = m - 1 := by
    intro i
    have hdisj : Disjoint (Finset.univ.filter (i < ·)) (Finset.univ.filter (· < i)) := by
      rw [Finset.disjoint_filter]
      intro x _ h1 h2; exact lt_asymm h1 h2
    have hunion : Finset.univ.filter (i < ·) ∪ Finset.univ.filter (· < i) =
        Finset.univ.erase i := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true]
      constructor
      · rintro (h | h)
        · exact ne_of_gt h
        · exact ne_of_lt h
      · intro hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inr h
        · exact Or.inl h
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_fin]
  have hterm : ∀ i : Fin m,
      ((Finset.univ.filter (i < ·)).card : ℕ∞) * f i +
        ((Finset.univ.filter (· < i)).card : ℕ∞) * f i = ((m - 1 : ℕ) : ℕ∞) * f i := by
    intro i
    rw [← add_mul]
    congr 1
    exact_mod_cast hcard i
  simp_rw [hterm, ← Finset.mul_sum]

/-- **Summed pairwise lower bound (`main.tex:378`)**: for any feasible distance vector `d`,
`∑_{i < j} D_{i,j} ≤ (m - 1) * ∑_i d_i`. -/
theorem feasible_summed_pairwise_lower_bound {P : Finset Point2D} (hP : InGeneralPosition P)
    {m : ℕ} {T : Fin m → Triangulation P} {d : Fin m → ℕ}
    (hf : IsFeasibleDistanceVec hP T d) :
    pairDistSum hP T ≤ ((m - 1 : ℕ) : ℕ∞) * ∑ i : Fin m, (d i : ℕ∞) := by
  calc pairDistSum hP T
      ≤ ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), ((d i : ℕ∞) + (d j : ℕ∞)) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          feasible_pairwise_triangle hP hf i j
    _ = ((m - 1 : ℕ) : ℕ∞) * ∑ i : Fin m, (d i : ℕ∞) := sum_pairs_add fun i ↦ (d i : ℕ∞)

/-- Optimal total parallel flip cost `min_C ∑_i d(T_i, C)` over all central triangulations `C`
(`⊤` if no feasible distance vector exists). -/
noncomputable def optCenterCost {P : Finset Point2D} (hP : InGeneralPosition P)
    {m : ℕ} (T : Fin m → Triangulation P) : ℕ∞ :=
  sInf {S : ℕ∞ | ∃ d : Fin m → ℕ, S = ((∑ i, d i : ℕ) : ℕ∞) ∧ IsFeasibleDistanceVec hP T d}

theorem optCenterCost_le_of_feasible {P : Finset Point2D} (hP : InGeneralPosition P)
    {m : ℕ} {T : Fin m → Triangulation P} {d : Fin m → ℕ}
    (hf : IsFeasibleDistanceVec hP T d) :
    optCenterCost hP T ≤ ((∑ i, d i : ℕ) : ℕ∞) :=
  sInf_le ⟨d, rfl, hf⟩

/-- The suffix subproblem consisting of the last `m - k` triangulations (`main.tex:378`). -/
def suffixTriangulations {P : Finset Point2D} {m : ℕ} (T : Fin m → Triangulation P)
    (k : ℕ) (hk : k ≤ m) : Fin (m - k) → Triangulation P :=
  fun j ↦ T ⟨k + j.1, by omega⟩

/-- The prefix subproblem consisting of the first `k` triangulations (`main.tex:379`). -/
def prefixTriangulations {P : Finset Point2D} {m : ℕ} (T : Fin m → Triangulation P)
    (k : ℕ) (hk : k ≤ m) : Fin k → Triangulation P :=
  fun j ↦ T ⟨j.1, by omega⟩

/-- **Suffix branch-pruning soundness (`main.tex:378`)**: if the remaining budget
`S - ∑_{i < k} d_i` is strictly less than the optimal cost `s_dist` of the suffix subproblem
`T_k, ..., T_{m-1}`, then no feasible assignment summing to `S` can extend `(d_0, ..., d_{k-1})`. -/
theorem suffix_pruning_sound {P : Finset Point2D} (hP : InGeneralPosition P)
    {m : ℕ} (T : Fin m → Triangulation P) (k : ℕ) (hk : k ≤ m)
    (d : Fin m → ℕ) (S : ℕ)
    (hprune : ((S - ∑ i : Fin k, d ⟨i.1, by omega⟩ : ℕ) : ℕ∞) <
      optCenterCost hP (suffixTriangulations T k hk)) :
    ¬ (∑ i : Fin m, d i = S ∧ IsFeasibleDistanceVec hP T d) := by
  rintro ⟨hsum, ⟨C, hC⟩⟩
  let dsuf : Fin (m - k) → ℕ := fun j ↦ d ⟨k + j.1, by omega⟩
  have hsuf_feas : IsFeasibleDistanceVec hP (suffixTriangulations T k hk) dsuf :=
    ⟨C, fun j ↦ hC ⟨k + j.1, by omega⟩⟩
  have hsplit : (∑ i : Fin m, d i) =
      (∑ i : Fin k, d ⟨i.1, by omega⟩) + (∑ j : Fin (m - k), dsuf j) := by
    have hsplit_nat :
        (∑ i ∈ Finset.range m, if h : i < m then d ⟨i, h⟩ else 0) =
        (∑ i ∈ Finset.range k, if h : i < m then d ⟨i, h⟩ else 0) +
        (∑ j ∈ Finset.range (m - k), if h : k + j < m then d ⟨k + j, h⟩ else 0) := by
      have hrg : Finset.range m = Finset.range (k + (m - k)) := by congr 1; omega
      rw [hrg, Finset.sum_range_add]
    have hL : (∑ i : Fin m, d i) =
        ∑ i ∈ Finset.range m, if h : i < m then d ⟨i, h⟩ else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ if h : i < m then d ⟨i, h⟩ else 0)]
      refine Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
    have hR1 : (∑ i : Fin k, d ⟨i.1, by omega⟩) =
        ∑ i ∈ Finset.range k, if h : i < m then d ⟨i, h⟩ else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ if h : i < m then d ⟨i, h⟩ else 0)]
      refine Finset.sum_congr rfl fun i _ ↦ by
        have hi : i.1 < m := by omega
        simp [hi]
    have hR2 : (∑ j : Fin (m - k), dsuf j) =
        ∑ j ∈ Finset.range (m - k), if h : k + j < m then d ⟨k + j, h⟩ else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ if h : k + j < m then d ⟨k + j, h⟩ else 0)]
      refine Finset.sum_congr rfl fun j _ ↦ by
        have hj : k + j.1 < m := by omega
        simp [dsuf, hj]
    rw [hL, hR1, hR2, hsplit_nat]
  have hsuf_eq : ∑ j : Fin (m - k), dsuf j = S - ∑ i : Fin k, d ⟨i.1, by omega⟩ := by omega
  have hle := optCenterCost_le_of_feasible hP hsuf_feas
  rw [hsuf_eq] at hle
  exact not_le_of_gt hprune hle

/-- **Prefix branch-pruning soundness (`main.tex:379`)**: if the prefix `(d_0, ..., d_{k-1})`
is unsatisfiable on the first `k` triangulations, then `d` is infeasible on all `m` inputs. -/
theorem prefix_pruning_sound {P : Finset Point2D} (hP : InGeneralPosition P)
    {m : ℕ} (T : Fin m → Triangulation P) (k : ℕ) (hk : k ≤ m)
    (d : Fin m → ℕ)
    (hunsat : ¬ IsFeasibleDistanceVec hP (prefixTriangulations T k hk)
      (fun j ↦ d ⟨j.1, by omega⟩)) :
    ¬ IsFeasibleDistanceVec hP T d := by
  rintro ⟨C, hC⟩
  exact hunsat ⟨C, fun j ↦ hC ⟨j.1, by omega⟩⟩

/-- **Subproblem lower bound (Section 7, `main.tex:425-427`)**: the optimal center cost of any
subset of input triangulations `T ∘ e` (`e : Fin r ↪ Fin m`) bounds `optCenterCost T` below. -/
theorem subproblem_optCenterCost_le {P : Finset Point2D} (hP : InGeneralPosition P)
    {m r : ℕ} (T : Fin m → Triangulation P) (e : Fin r ↪ Fin m) :
    optCenterCost hP (T ∘ e) ≤ optCenterCost hP T := by
  apply le_sInf
  rintro S ⟨d, rfl, ⟨C, hC⟩⟩
  have hsub_feas : IsFeasibleDistanceVec hP (T ∘ e) (d ∘ e) := ⟨C, fun j ↦ hC (e j)⟩
  have hsum_le : (∑ j : Fin r, d (e j)) ≤ ∑ i : Fin m, d i := by
    rw [← Finset.sum_image (f := d) (g := e) (fun a _ b _ h ↦ e.injective h)]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  exact (optCenterCost_le_of_feasible hP hsub_feas).trans (Nat.cast_le.mpr hsum_le)

/-! ### Dispersion scoring function `S(d) = ∑_{i < j} |d_i - d_j|` (`main.tex:385`) -/

/-- The candidate-vector dispersion score `S(d) = ∑_{i < j} |d_i - d_j|` (`main.tex:385`). -/
def dispersionScore {m : ℕ} (d : Fin m → ℕ) : ℕ :=
  ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), Int.natAbs ((d i : ℤ) - (d j : ℤ))

/-- Twice the dispersion score equals the full ordered-pair sum `∑_i ∑_j |d_i - d_j|`. -/
theorem two_mul_dispersionScore {m : ℕ} (d : Fin m → ℕ) :
    2 * dispersionScore d =
      ∑ i : Fin m, ∑ j : Fin m, Int.natAbs ((d i : ℤ) - (d j : ℤ)) := by
  have hupper : dispersionScore d =
      ∑ i : Fin m, ∑ j : Fin m, if i < j then Int.natAbs ((d i : ℤ) - (d j : ℤ)) else 0 := by
    simp only [dispersionScore, Finset.sum_filter]
  have hlower : dispersionScore d =
      ∑ i : Fin m, ∑ j : Fin m, if j < i then Int.natAbs ((d i : ℤ) - (d j : ℤ)) else 0 := by
    rw [hupper, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · rw [← Int.natAbs_neg]; ring_nf
    · rfl
  rw [two_mul]
  conv_lhs => arg 1; rw [hupper]
  conv_lhs => arg 2; rw [hlower]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hnot : ¬ j < i := not_lt_of_gt hlt
    simp [hlt, hnot]
  · simp
  · have hnot : ¬ i < j := not_lt_of_gt hgt
    simp [hgt, hnot]

/-- `dispersionScore d = 0` iff all coordinates of `d` are equal (uniform distribution). -/
theorem dispersionScore_eq_zero_iff {m : ℕ} {d : Fin m → ℕ} :
    dispersionScore d = 0 ↔ ∀ i j : Fin m, d i = d j := by
  have h2 : dispersionScore d = 0 ↔ 2 * dispersionScore d = 0 := by omega
  rw [h2, two_mul_dispersionScore]
  simp only [Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies, Int.natAbs_eq_zero,
    sub_eq_zero, Int.ofNat_inj]

/-- `dispersionScore` is invariant under arbitrary coordinate permutations. -/
theorem dispersionScore_perm {m : ℕ} (d : Fin m → ℕ) (π : Equiv.Perm (Fin m)) :
    dispersionScore (d ∘ π) = dispersionScore d := by
  have h := two_mul_dispersionScore (d ∘ π)
  have h' := two_mul_dispersionScore d
  have heq :
      (∑ i : Fin m, ∑ j : Fin m, Int.natAbs ((d (π i) : ℤ) - (d (π j) : ℤ))) =
      (∑ i : Fin m, ∑ j : Fin m, Int.natAbs ((d i : ℤ) - (d j : ℤ))) := by
    rw [Equiv.sum_comp π (fun x ↦ ∑ j : Fin m, Int.natAbs ((d x : ℤ) - (d (π j) : ℤ)))]
    refine Finset.sum_congr rfl fun i _ ↦
      Equiv.sum_comp π (fun y ↦ Int.natAbs ((d i : ℤ) - (d y : ℤ)))
  change 2 * dispersionScore (d ∘ π) =
    ∑ i : Fin m, ∑ j : Fin m, Int.natAbs ((d (π i) : ℤ) - (d (π j) : ℤ)) at h
  omega

/-- Closed form of `dispersionScore` on a sorted (non-decreasing) vector `d`:
`S(d) = ∑_{i=0}^{m-1} (2i + 1 - m) * d_i`. -/
theorem dispersionScore_monotone {m : ℕ} {d : Fin m → ℕ} (hmono : Monotone d) :
    (dispersionScore d : ℤ) = ∑ i : Fin m, (2 * (i.1 : ℤ) + 1 - (m : ℤ)) * (d i : ℤ) := by
  have hcast : (dispersionScore d : ℤ) =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), ((d j : ℤ) - (d i : ℤ)) := by
    simp only [dispersionScore, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i < j := (Finset.mem_filter.mp hj).2
    have hle : d i ≤ d j := hmono hij.le
    rw [← Int.natAbs_neg, neg_sub]
    exact Int.natAbs_of_nonneg (by omega)
  rw [hcast]
  have h1 : ∀ i : Fin m,
      (∑ j ∈ Finset.univ.filter (i < ·), ((d j : ℤ) - (d i : ℤ))) =
      (∑ j ∈ Finset.univ.filter (i < ·), (d j : ℤ)) -
        ((Finset.univ.filter (i < ·)).card : ℤ) * (d i : ℤ) := by
    intro i
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  simp_rw [h1, Finset.sum_sub_distrib]
  have hswap :
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), (d j : ℤ)) =
        ∑ j : Fin m, ((Finset.univ.filter (· < j)).card : ℤ) * (d j : ℤ) := by
    trans (∑ i : Fin m, ∑ j : Fin m, if i < j then (d j : ℤ) else 0)
    · refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_filter]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlt_card : (Finset.univ.filter (· < i)).card = i.1 := by
    have hbij : Finset.univ.filter (· < i) =
        (Finset.range i.1).attach.image
          (fun x ↦ ⟨x.1, lt_trans (Finset.mem_range.mp x.2) i.2⟩) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hj; exact ⟨j.1, hj, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ha
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · rintro ⟨a, _⟩ ⟨b, _⟩ h; exact Subtype.ext (congrArg Fin.val h)
  have hgt_card : (Finset.univ.filter (i < ·)).card = m - 1 - i.1 := by
    have hdisj : Disjoint (Finset.univ.filter (i < ·)) (Finset.univ.filter (· < i)) := by
      rw [Finset.disjoint_filter]; intro x _ h1 h2; exact lt_asymm h1 h2
    have hunion : Finset.univ.filter (i < ·) ∪ Finset.univ.filter (· < i) =
        Finset.univ.erase i := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true]
      constructor
      · rintro (h | h)
        · exact ne_of_gt h
        · exact ne_of_lt h
      · intro hne; rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inr h
        · exact Or.inl h
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, hlt_card] at hsum
    omega
  rw [hlt_card, hgt_card]
  have hi_lt : (i.1 : ℤ) < m := Int.ofNat_lt.mpr i.2
  have hsub : ((m - 1 - i.1 : ℕ) : ℤ) = (m : ℤ) - 1 - (i.1 : ℤ) := by omega
  rw [hsub]
  ring

/-! ### Open Conjecture (`main.tex:389-391`) — strictly as a `Prop` definition, zero axioms -/

/-- The finite set of all candidate distance vectors `d : Fin m → ℕ` summing to `S`. -/
def candidateDistanceVectors (m S : ℕ) : Finset (Fin m → ℕ) :=
  ((Finset.univ : Finset (Fin m → Fin (S + 1))).image fun f i ↦ (f i).1).filter
    fun d ↦ ∑ i, d i = S

theorem mem_candidateDistanceVectors {m S : ℕ} {d : Fin m → ℕ} :
    d ∈ candidateDistanceVectors m S ↔ ∑ i, d i = S := by
  simp only [candidateDistanceVectors, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and, and_iff_right_iff_imp]
  intro hsum
  refine ⟨fun i ↦ ⟨d i, ?_⟩, rfl⟩
  have hle : d i ≤ ∑ j, d j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Number of SAT queries needed to hit the first satisfiable candidate in an ordering `order`
(1-indexed, or `order.length` if none satisfies `sat`). -/
noncomputable def queriesToFirstSat {m : ℕ} (order : List (Fin m → ℕ))
    (sat : (Fin m → ℕ) → Prop) : ℕ :=
  let _ := Classical.decPred sat
  (order.takeWhile fun d ↦ !decide (sat d)).length + 1

/-- **Open Conjecture (`arXiv:2603.22456`, Section 5, `main.tex:389-391`)**:
*For a randomly generated triangulation instance under the uniform model over feasible `m`-tuples
of triangulations with target total distance `S`, ordering the candidate distance vectors by
non-decreasing `dispersionScore` minimizes the expected number of SAT queries needed to find a
satisfiable assignment.*
Formalized strictly as an unassumed `Prop` definition (no axiom declared). -/
def DistanceOrderingConjecture : Prop :=
  ∀ (P : Finset Point2D) (hP : InGeneralPosition P),
    3 ≤ P.card →
    ∀ (m S : ℕ), 1 ≤ m →
    ∀ (orderOpt orderAlt : List (Fin m → ℕ)),
      orderOpt.Nodup →
      orderAlt.Nodup →
      (∀ d, d ∈ orderOpt ↔ d ∈ candidateDistanceVectors m S) →
      (∀ d, d ∈ orderAlt ↔ d ∈ candidateDistanceVectors m S) →
      orderOpt.Pairwise (fun d₁ d₂ ↦ dispersionScore d₁ ≤ dispersionScore d₂) →
      let feasibleInstances : Finset (Fin m → Triangulation P) :=
        let _ := Classical.decPred (fun T : Fin m → Triangulation P ↦
          ∃ d ∈ candidateDistanceVectors m S, IsFeasibleDistanceVec hP T d)
        Finset.univ.filter fun T ↦
          ∃ d ∈ candidateDistanceVectors m S, IsFeasibleDistanceVec hP T d
      (∑ T ∈ feasibleInstances, queriesToFirstSat orderOpt (IsFeasibleDistanceVec hP T)) ≤
        ∑ T ∈ feasibleInstances, queriesToFirstSat orderAlt (IsFeasibleDistanceVec hP T)

/-- Non-degenerate concrete witness on `hexPts`: `d = ![0, 0]` is feasible for
`![hexTriFan0, hexTriFan0]`, has `dispersionScore = 0`, and satisfies the triangle-inequality
lower bound. -/
theorem exactSolving_hex_witness :
    IsFeasibleDistanceVec hexPts_inGeneralPosition ![hexTriFan0, hexTriFan0] ![0, 0] ∧
      dispersionScore (![0, 0] : Fin 2 → ℕ) = 0 ∧
      dispersionScore (![1, 3] : Fin 2 → ℕ) = 2 := by
  refine ⟨⟨hexTriFan0, fun i ↦ by fin_cases i <;> exact ParallelFlipReach.refl hexTriFan0⟩,
    by simp [dispersionScore], ?_⟩
  simp [dispersionScore, Finset.sum_filter, Fin.sum_univ_two]

end Papers.arxiv_2603_22456
