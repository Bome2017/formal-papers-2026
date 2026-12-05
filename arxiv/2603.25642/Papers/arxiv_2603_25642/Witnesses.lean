module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Schulz, Jakob Ternes, Henning
   Woydt, "Advances in Exact and Approximate Group Closeness Centrality Maximization",
   arXiv:2603.25642, https://arxiv.org/abs/2603.25642. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25642.GroverILP
public import Papers.arxiv_2603_25642.LocalSearch

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Witnesses and Formalization-Note Counterexamples

This module provides compiling concrete witnesses and formalization-note counterexamples for
`Papers.arxiv_2603_25642`:

* **Formalization Note 1 (`literal_eq6_counterexample`)**: a 9-vertex connected graph showing
  that enforcing Eq. (6) (`main.tex:546`) at $i = \widetilde{d}(v)$ rather than
  $i < \widetilde{d}(v)$ (contrary to `main.tex:241-242`) excludes optimal solutions and falsifies
  Theorem 1.
* **Formalization Note 2 (`groupCloseness_not_monotone`)**: the 4-vertex path $P_4$ showing that
  the variable-numerator group closeness centrality $c(S) = \frac{|V| - |S|}{f(S)}$ of Eq. (2)
  (`main.tex:149`) is not monotone on $2^V$ ($c(\{1\}) = 3/4 > 2/3 = c(\{0, 1\})$), clarifying
  why Corollary 1's invocation of Gong et al. (2021) applies to constant-numerator group closeness
  $c_x(S) = x / f(S)$ (`main.tex:154, 808`).
* **Non-vacuity witnesses (`fig1a_grover_and_localSearch_nonvacuity`)**: concrete non-degenerate
  joint-hypothesis witnesses for Theorem 1 (`grover_reduced_ilp_correct`) and restricted local
  search (`restricted_local_opt_farness_le_five_mul`) on Figure 1(a) (`main.tex:371-407`) with
  nonempty dominated set `D`, nonempty absorbed set `A`, and cut vertices `1` and `3`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2603_25642

open SimpleGraph

/-! ### Formalization Note 1: Counterexample to Literal Eq. (6) at $i = \widetilde{d}(v)$ -/

section LiteralEq6Counterexample

/-- Feasibility predicate using the **literal** index range $i \in \{0, \dots, \widetilde{d}(v)\}$
written in Eq. (6) (`main.tex:546`) rather than $i < \widetilde{d}(v)$ (`main.tex:241-242`). -/
structure LiteralEq6ReducedILPFeasible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D A : Finset V) (k : ℕ)
    (dTilde : V → ℕ) (x : V → ℕ → ℕ) : Prop where
  binary : ∀ v : V, v ∉ A → ∀ i ≤ dTilde v, x v i = 0 ∨ x v i = 1
  dom_zero : ∀ v ∈ D, v ∉ A → x v 0 = 0
  sum_k : ∑ v ∈ Finset.univ \ D, x v 0 = k
  one_distance : ∀ v : V, v ∉ A → ∑ i ∈ Finset.range (dTilde v + 1), x v i = 1
  valid_distance_le : ∀ v : V, v ∉ A → ∀ i ≤ dTilde v,
    x v i ≤ ∑ w ∈ (Finset.univ \ D).filter (fun w ↦ G.dist v w = i), x w 0

private def eq6DirEdge (u v : Fin 9) : Bool :=
  (u == 0 && v == 1) ||
  (u == 1 && (2 ≤ v.val && v.val ≤ 5)) ||
  (u == 6 && (2 ≤ v.val && v.val ≤ 5)) ||
  (u == 6 && (v == 7 || v == 8))

/-- 9-vertex connected graph witnessing that enforcing Eq. (6) at $i = \widetilde{d}(v)$
falsifies Theorem 1: vertex `0` is adjacent to `1`; vertices `2, 3, 4, 5` are each adjacent to
both `1` and `6`; and vertices `7, 8` are leaves attached to `6`. -/
def eq6CounterGraph : SimpleGraph (Fin 9) where
  Adj u v := eq6DirEdge u v || eq6DirEdge v u
  symm := ⟨fun u v h ↦ by revert u v h; decide⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

private instance instDecidableRelEq6CounterGraph : DecidableRel eq6CounterGraph.Adj := by
  intro u v
  unfold eq6CounterGraph
  dsimp only
  infer_instance

/-- Closed-form distance matrix for `eq6CounterGraph`. -/
def eq6Dist : Fin 9 → Fin 9 → ℕ
  | 0, 0 => 0 | 0, 1 => 1 | 0, 6 => 3 | 0, 7 => 4 | 0, 8 => 4 | 0, _ => 2
  | 1, 0 => 1 | 1, 1 => 0 | 1, 6 => 2 | 1, 7 => 3 | 1, 8 => 3 | 1, _ => 1
  | 6, 0 => 3 | 6, 1 => 2 | 6, 6 => 0 | 6, 7 => 1 | 6, 8 => 1 | 6, _ => 1
  | 7, 0 => 4 | 7, 1 => 3 | 7, 6 => 1 | 7, 7 => 0 | 7, 8 => 2 | 7, _ => 2
  | 8, 0 => 4 | 8, 1 => 3 | 8, 6 => 1 | 8, 7 => 2 | 8, 8 => 0 | 8, _ => 2
  | u, v => if u = v then 0 else if v = 0 then 2 else if v = 1 then 1 else if v = 6 then 1
      else 2

private theorem eq6CounterGraph_connected : eq6CounterGraph.Connected := by
  refine Connected.mk fun u v ↦ ?_
  have hto1 : ∀ w : Fin 9, eq6CounterGraph.Reachable w 1 := by
    intro w
    fin_cases w
    · exact Adj.reachable (by decide : eq6CounterGraph.Adj 0 1)
    · exact Reachable.refl 1
    · exact Adj.reachable (by decide : eq6CounterGraph.Adj 2 1)
    · exact Adj.reachable (by decide : eq6CounterGraph.Adj 3 1)
    · exact Adj.reachable (by decide : eq6CounterGraph.Adj 4 1)
    · exact Adj.reachable (by decide : eq6CounterGraph.Adj 5 1)
    · exact (Adj.reachable (by decide : eq6CounterGraph.Adj 6 2)).trans
        (Adj.reachable (by decide : eq6CounterGraph.Adj 2 1))
    · exact (Adj.reachable (by decide : eq6CounterGraph.Adj 7 6)).trans
        ((Adj.reachable (by decide : eq6CounterGraph.Adj 6 2)).trans
          (Adj.reachable (by decide : eq6CounterGraph.Adj 2 1)))
    · exact (Adj.reachable (by decide : eq6CounterGraph.Adj 8 6)).trans
        ((Adj.reachable (by decide : eq6CounterGraph.Adj 6 2)).trans
          (Adj.reachable (by decide : eq6CounterGraph.Adj 2 1)))
  exact (hto1 u).trans (hto1 v).symm

private theorem eq6Dist_lip (u v w : Fin 9) (hadj : eq6CounterGraph.Adj u v) :
    eq6Dist u w ≤ eq6Dist v w + 1 := by
  have hdir : ∀ a b : Fin 9, eq6DirEdge a b = true →
      ∀ c : Fin 9, eq6Dist a c ≤ eq6Dist b c + 1 ∧ eq6Dist b c ≤ eq6Dist a c + 1 := by
    intro a b hab
    fin_cases a <;> fin_cases b
    all_goals first | (exfalso; revert hab; decide) | decide
  have hor : eq6DirEdge u v = true ∨ eq6DirEdge v u = true := by
    simpa [eq6CounterGraph] using hadj
  rcases hor with h | h
  · exact (hdir u v h w).1
  · exact (hdir v u h w).2

private theorem eq6Dist_le_dist (u v : Fin 9) : eq6Dist u v ≤ eq6CounterGraph.dist u v := by
  obtain ⟨p, hp⟩ := eq6CounterGraph_connected.exists_walk_length_eq_dist u v
  rw [← hp]
  clear hp
  induction p with
  | nil =>
    rename_i x
    fin_cases x <;> decide
  | @cons a b c hadj q ih =>
    have hlip := eq6Dist_lip a b c hadj
    simp only [Walk.length_cons]
    omega

private theorem dist_le_eq6Dist (u v : Fin 9) : eq6CounterGraph.dist u v ≤ eq6Dist u v := by
  have h1 : ∀ a b : Fin 9, eq6CounterGraph.Adj a b → eq6CounterGraph.dist a b ≤ 1 :=
    fun a b h ↦ (SimpleGraph.dist_eq_one_iff_adj.mpr h).le
  have h2 : ∀ a b c : Fin 9, eq6CounterGraph.Adj a b → eq6CounterGraph.Adj b c →
      eq6CounterGraph.dist a c ≤ 2 := fun a b c h1' h2' ↦ by
    have := eq6CounterGraph_connected.dist_triangle (u := a) (v := b) (w := c)
    have := h1 a b h1'; have := h1 b c h2'; omega
  have h3 : ∀ a b c d : Fin 9, eq6CounterGraph.Adj a b → eq6CounterGraph.Adj b c →
      eq6CounterGraph.Adj c d → eq6CounterGraph.dist a d ≤ 3 := fun a b c d hab hbc hcd ↦ by
    have := eq6CounterGraph_connected.dist_triangle (u := a) (v := b) (w := d)
    have := h1 a b hab; have := h2 b c d hbc hcd; omega
  have h4 : ∀ a b c d e : Fin 9, eq6CounterGraph.Adj a b → eq6CounterGraph.Adj b c →
      eq6CounterGraph.Adj c d → eq6CounterGraph.Adj d e →
      eq6CounterGraph.dist a e ≤ 4 := fun a b c d e hab hbc hcd hde ↦ by
    have := eq6CounterGraph_connected.dist_triangle (u := a) (v := b) (w := e)
    have := h1 a b hab; have := h3 b c d e hbc hcd hde; omega
  fin_cases u <;> fin_cases v
  all_goals
    first
    | exact le_of_eq SimpleGraph.dist_self
    | (apply h1; decide)
    | (apply h2 _ 1 _; decide; decide)
    | (apply h2 _ 2 _; decide; decide)
    | (apply h2 _ 6 _; decide; decide)
    | (apply h3 _ 1 2 _; decide; decide; decide)
    | (apply h3 _ 2 1 _; decide; decide; decide)
    | (apply h3 _ 2 6 _; decide; decide; decide)
    | (apply h3 _ 6 2 _; decide; decide; decide)
    | (apply h4 _ 1 2 6 _; decide; decide; decide; decide)
    | (apply h4 _ 6 2 1 _; decide; decide; decide; decide)

private theorem eq6CounterGraph_dist_eq (u v : Fin 9) :
    eq6CounterGraph.dist u v = eq6Dist u v :=
  le_antisymm (dist_le_eq6Dist u v) (eq6Dist_le_dist u v)

/-- **Counterexample to the literal Eq. (6) index range** (`main.tex:546`): on the 9-vertex
connected graph `eq6CounterGraph` with `k = 1`, `D = A = ∅`, and the exact Grover initialization
$\widetilde{d}(v) = \max\{2, \mathrm{dist}(v, \{1\}) + 1\}$, the assignment `x` selecting vertex
`1` is feasible, optimal, and sufficient (`x v (dTilde v) = 0` for all `v`) under
`LiteralEq6ReducedILPFeasible`, yet `{1}` is **not** globally optimal
($f(\{6\}) = 11 < 13 = f(\{1\})$). -/
theorem literal_eq6_counterexample :
    let dTilde := groverInitBound eq6CounterGraph {1}
    let x : Fin 9 → ℕ → ℕ := fun v i ↦ if i = eq6Dist v 1 then 1 else 0
    eq6CounterGraph.Connected ∧
      IsDominatedSet eq6CounterGraph ∅ ∧
      ValidAbsorption eq6CounterGraph ∅ ∅ id ∧
      (∀ v : Fin 9, 1 ≤ dTilde v) ∧
      LiteralEq6ReducedILPFeasible eq6CounterGraph ∅ ∅ 1 dTilde x ∧
      (∀ y : Fin 9 → ℕ → ℕ, LiteralEq6ReducedILPFeasible eq6CounterGraph ∅ ∅ 1 dTilde y →
        reducedILPObj ∅ id dTilde x ≤ reducedILPObj ∅ id dTilde y) ∧
      ReducedILPSufficient eq6CounterGraph ∅ dTilde x ∧
      extractedSolution ∅ x = {1} ∧
      ¬IsOptimalGCCM eq6CounterGraph 1 (extractedSolution ∅ x) := by
  intro dTilde x
  have hdTilde_eq : ∀ v : Fin 9, dTilde v = max 2 (eq6Dist v 1 + 1) := by
    intro v
    simp only [dTilde, groverInitBound_eq, distToSet_singleton, eq6CounterGraph_dist_eq]
  have hx_lt : ∀ v : Fin 9, eq6Dist v 1 < dTilde v := by
    intro v
    rw [hdTilde_eq v]
    omega
  have hx0 : ∀ v : Fin 9, x v 0 = if v = 1 then 1 else 0 := by
    intro v
    fin_cases v <;> simp [x, eq6Dist]
  have hx_feas : LiteralEq6ReducedILPFeasible eq6CounterGraph ∅ ∅ 1 dTilde x := {
    binary := fun v _ i _ ↦ by
      dsimp only [x]
      split_ifs <;> simp
    dom_zero := fun _ h ↦ absurd h (Finset.notMem_empty _)
    sum_k := by
      rw [Finset.sdiff_empty, Finset.sum_congr rfl fun v _ ↦ hx0 v]
      simp
    one_distance := fun v _ ↦ by
      have hmem : eq6Dist v 1 ∈ Finset.range (dTilde v + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hx_lt v).le)
      dsimp only [x]
      simp [hmem]
    valid_distance_le := fun v _ i _ ↦ by
      by_cases heq : i = eq6Dist v 1
      · have hlhs : x v i = 1 := by simp [x, heq]
        rw [hlhs]
        have h1mem : (1 : Fin 9) ∈ (Finset.univ \ (∅ : Finset (Fin 9))).filter
            (fun w ↦ eq6CounterGraph.dist v w = i) := by
          simp [eq6CounterGraph_dist_eq, heq]
        have hle := Finset.single_le_sum (f := fun w ↦ x w 0) (fun _ _ ↦ Nat.zero_le _) h1mem
        have h1eq : x 1 0 = 1 := by simp [x, eq6Dist]
        omega
      · have hlhs : x v i = 0 := by simp [x, heq]
        rw [hlhs]
        exact Nat.zero_le _
  }
  have hobj_x : reducedILPObj ∅ id dTilde x = 13 := by
    have hcongr : reducedILPObj ∅ id dTilde x = ∑ v : Fin 9, eq6Dist v 1 := by
      rw [reducedILPObj_eq_sum, Finset.sdiff_empty]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hmem : eq6Dist v 1 ∈ Finset.range (dTilde v + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hx_lt v).le)
      simp [absorbCount_eq_card, x, hmem]
    rw [hcongr]
    decide
  have hopt_x : ∀ y : Fin 9 → ℕ → ℕ, LiteralEq6ReducedILPFeasible eq6CounterGraph ∅ ∅ 1 dTilde y →
      reducedILPObj ∅ id dTilde x ≤ reducedILPObj ∅ id dTilde y := by
    intro y hy
    have hcard_y : (extractedSolution ∅ y).card = 1 := by
      have hsum : ∑ v ∈ Finset.univ \ (∅ : Finset (Fin 9)), y v 0 =
          (extractedSolution ∅ y).card := by
        have hfilt : (extractedSolution ∅ y).card =
            ((Finset.univ \ (∅ : Finset (Fin 9))).filter fun v ↦ y v 0 = 1).card := by
          congr 1
          ext v
          simp [mem_extractedSolution_iff]
        rw [hfilt, Finset.card_filter]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rcases hy.binary v (Finset.notMem_empty v) 0 (Nat.zero_le _) with h0 | h1
        · simp [h0]
        · simp [h1]
      have hsk := hy.sum_k
      omega
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard_y
    have hyw_iff : ∀ u : Fin 9, y u 0 = if u = w then 1 else 0 := by
      intro u
      rcases hy.binary u (Finset.notMem_empty u) 0 (Nat.zero_le _) with h0 | h1
      · have huw : u ≠ w := by
          intro h
          subst h
          have : u ∈ extractedSolution ∅ y := by rw [hw_eq]; exact Finset.mem_singleton_self u
          have : y u 0 = 1 := (mem_extractedSolution_iff.mp this).2
          omega
        simp [h0, huw]
      · have huw : u = w := by
          have : u ∈ extractedSolution ∅ y :=
            mem_extractedSolution_iff.mpr ⟨Finset.notMem_empty u, h1⟩
          rw [hw_eq, Finset.mem_singleton] at this
          exact this
        subst huw
        simp [h1]
    have hy_term : ∀ v : Fin 9,
        eq6Dist v w ≤ dTilde v ∧
          ∑ i ∈ Finset.range (dTilde v + 1),
            y v i * (absorbCount ∅ id v * (i + 1) + i) = eq6Dist v w := by
      intro v
      obtain ⟨i₀, hi₀_le, hi₀_eq, -, hsum_g⟩ :=
        exists_unique_one_hot (hy.binary v (Finset.notMem_empty v))
          (hy.one_distance v (Finset.notMem_empty v))
      have hval := hy.valid_distance_le v (Finset.notMem_empty v) i₀ hi₀_le
      rw [hi₀_eq] at hval
      have hex : ∃ u ∈ (Finset.univ \ (∅ : Finset (Fin 9))).filter
          (fun u ↦ eq6CounterGraph.dist v u = i₀), y u 0 ≠ 0 := by
        by_contra hall
        push Not at hall
        have h0 := Finset.sum_eq_zero hall
        omega
      obtain ⟨u, hu_mem, hyu_ne⟩ := hex
      have huw : u = w := by
        by_contra hne
        have := hyw_iff u
        simp only [hne, ↓reduceIte] at this
        exact hyu_ne this
      have hdi : eq6Dist v w = i₀ := by
        rw [← huw, ← eq6CounterGraph_dist_eq]
        exact (Finset.mem_filter.mp hu_mem).2
      refine ⟨hdi ▸ hi₀_le, ?_⟩
      have hrewrite :
          ∑ i ∈ Finset.range (dTilde v + 1), y v i * (absorbCount ∅ id v * (i + 1) + i) =
            ∑ i ∈ Finset.range (dTilde v + 1), i * y v i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [absorbCount_eq_card, mul_comm]
      rw [hrewrite, hsum_g (fun i ↦ i), hdi]
    have hw0_le : eq6Dist 0 w ≤ 2 := by
      have h := (hy_term 0).1
      rw [hdTilde_eq 0] at h
      simpa [eq6Dist] using h
    have hobj_y : reducedILPObj ∅ id dTilde y = ∑ v : Fin 9, eq6Dist v w := by
      rw [reducedILPObj_eq_sum, Finset.sdiff_empty]
      exact Finset.sum_congr rfl fun v _ ↦ (hy_term v).2
    rw [hobj_x, hobj_y]
    fin_cases w
    all_goals first | decide | (exfalso; revert hw0_le; decide)
  have hsuff_x : ReducedILPSufficient eq6CounterGraph ∅ dTilde x := by
    rw [reducedILPSufficient_iff]
    intro v _ hv1
    exfalso
    have hlt := hx_lt v
    have hne : dTilde v ≠ eq6Dist v 1 := ne_of_gt hlt
    simp [x, hne] at hv1
  have hsol_x : extractedSolution ∅ x = {1} := by
    ext v
    simp only [mem_extractedSolution_iff, Finset.notMem_empty, not_false_eq_true, true_and,
      Finset.mem_singleton, hx0]
    split_ifs with h <;> simp [h]
  have hnot_opt : ¬IsOptimalGCCM eq6CounterGraph 1 (extractedSolution ∅ x) := by
    intro hopt
    rw [hsol_x, isOptimalGCCM_iff] at hopt
    have hle := hopt.2 {6} (Finset.card_singleton 6)
    have hf1 : groupFarness eq6CounterGraph {1} = 13 := by
      rw [groupFarness_singleton]
      simp only [eq6CounterGraph_dist_eq]
      decide
    have hf6 : groupFarness eq6CounterGraph {6} = 11 := by
      rw [groupFarness_singleton]
      simp only [eq6CounterGraph_dist_eq]
      decide
    omega
  exact ⟨eq6CounterGraph_connected, isDominatedSet_empty eq6CounterGraph,
    validAbsorption_empty eq6CounterGraph ∅ id, one_le_groverInitBound eq6CounterGraph {1},
    hx_feas, hopt_x, hsuff_x, hsol_x, hnot_opt⟩

end LiteralEq6Counterexample

/-! ### Formalization Note 2: Non-Monotonicity of Eq. (2) Variable-Numerator Closeness -/

section NonMonotoneNormCloseness

/-- The 4-vertex path graph $P_4 = (0 - 1 - 2 - 3)$. -/
def path4Graph : SimpleGraph (Fin 4) where
  Adj u v := (u.val + 1 = v.val) ∨ (v.val + 1 = u.val)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

private instance instDecidableRelPath4 : DecidableRel path4Graph.Adj := by
  intro u v
  unfold path4Graph
  dsimp only
  infer_instance

private theorem path4Graph_connected : path4Graph.Connected := by
  refine Connected.mk fun u v ↦ ?_
  have hto0 : ∀ w : Fin 4, path4Graph.Reachable w 0 := by
    intro w
    fin_cases w
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide : path4Graph.Adj 1 0)
    · exact (Adj.reachable (by decide : path4Graph.Adj 2 1)).trans
        (Adj.reachable (by decide : path4Graph.Adj 1 0))
    · exact (Adj.reachable (by decide : path4Graph.Adj 3 2)).trans
        ((Adj.reachable (by decide : path4Graph.Adj 2 1)).trans
          (Adj.reachable (by decide : path4Graph.Adj 1 0)))
  exact (hto0 u).trans (hto0 v).symm

private theorem path4Graph_dist_eq (u v : Fin 4) :
    path4Graph.dist u v = Nat.dist u.val v.val := by
  have hle : Nat.dist u.val v.val ≤ path4Graph.dist u v := by
    obtain ⟨p, hp⟩ := path4Graph_connected.exists_walk_length_eq_dist u v
    rw [← hp]
    clear hp
    induction p with
    | nil => simp [Nat.dist]
    | @cons a b c hadj q ih =>
      have hadj' : a.val + 1 = b.val ∨ b.val + 1 = a.val := hadj
      simp only [Walk.length_cons]
      have hstep : Nat.dist a.val c.val ≤ Nat.dist b.val c.val + 1 := by
        simp only [Nat.dist]
        omega
      omega
  have hge : path4Graph.dist u v ≤ Nat.dist u.val v.val := by
    have h1 : ∀ a b : Fin 4, path4Graph.Adj a b → path4Graph.dist a b ≤ 1 :=
      fun a b h ↦ (SimpleGraph.dist_eq_one_iff_adj.mpr h).le
    have h2 : ∀ a b c : Fin 4, path4Graph.Adj a b → path4Graph.Adj b c →
        path4Graph.dist a c ≤ 2 := fun a b c hab hbc ↦ by
      have := path4Graph_connected.dist_triangle (u := a) (v := b) (w := c)
      have := h1 a b hab; have := h1 b c hbc; omega
    have h3 : ∀ a b c d : Fin 4, path4Graph.Adj a b → path4Graph.Adj b c →
        path4Graph.Adj c d → path4Graph.dist a d ≤ 3 := fun a b c d hab hbc hcd ↦ by
      have := path4Graph_connected.dist_triangle (u := a) (v := b) (w := d)
      have := h1 a b hab; have := h2 b c d hbc hcd; omega
    fin_cases u <;> fin_cases v
    all_goals
      first
      | exact le_of_eq SimpleGraph.dist_self
      | (apply h1; decide)
      | (apply h2 _ 1 _; decide; decide)
      | (apply h2 _ 2 _; decide; decide)
      | (apply h3 _ 1 2 _; decide; decide; decide)
      | (apply h3 _ 2 1 _; decide; decide; decide)
  exact le_antisymm hge hle

/-- **Non-monotonicity of Eq. (2)'s normalized group closeness centrality** (`main.tex:149`):
on the 4-vertex connected path $P_4$, $\{1\} \subseteq \{0, 1\}$, yet
$c(\{0, 1\}) = 2/3 < 3/4 = c(\{1\})$. -/
theorem groupCloseness_not_monotone :
    path4Graph.Connected ∧
      ({1} : Finset (Fin 4)) ⊆ {0, 1} ∧
      groupCloseness path4Graph {0, 1} < groupCloseness path4Graph {1} := by
  have hf1 : groupFarness path4Graph {1} = 4 := by
    rw [groupFarness_singleton]
    simp only [path4Graph_dist_eq]
    decide
  have hf01 : groupFarness path4Graph {0, 1} = 3 := by
    rw [groupFarness_eq_sum]
    have hpt : ∀ u : Fin 4, distToSet path4Graph u {0, 1} =
        min (Nat.dist u.val 0) (Nat.dist u.val 1) := by
      intro u
      rw [distToSet_insert path4Graph u 0 (Finset.singleton_nonempty 1),
        distToSet_singleton, path4Graph_dist_eq, path4Graph_dist_eq]
      rfl
    simp only [hpt]
    decide
  have hc1 : groupCloseness path4Graph {1} = 3 / 4 := by
    rw [groupCloseness_eq_div path4Graph (Finset.singleton_nonempty 1), hf1]
    norm_num
  have hc01 : groupCloseness path4Graph {0, 1} = 2 / 3 := by
    rw [groupCloseness_eq_div path4Graph ⟨0, by decide⟩, hf01]
    have hcard : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
    rw [hcard]
    norm_num
  refine ⟨path4Graph_connected, by decide, ?_⟩
  rw [hc01, hc1]
  norm_num

end NonMonotoneNormCloseness

/-! ### Non-Vacuity Witnesses on Figure 1(a) (`main.tex:371-407`) -/

section Fig1aWitness

private def fig1aDirEdge (u v : Fin 6) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 2) || (u == 2 && v == 3) ||
  (u == 3 && v == 4) || (u == 3 && v == 5) || (u == 4 && v == 5)

/-- The 6-vertex graph of Figure 1(a) (`main.tex:391-404`): path `0 - 1 - 2 - 3` plus triangle
`3 - 4 - 5 - 3`, where `1` absorbs `{0}` and `3` absorbs `{4, 5}`. -/
def fig1aGraph : SimpleGraph (Fin 6) where
  Adj u v := fig1aDirEdge u v || fig1aDirEdge v u
  symm := ⟨fun u v h ↦ by revert u v h; decide⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

private instance instDecidableRelFig1aGraph : DecidableRel fig1aGraph.Adj := by
  intro u v
  unfold fig1aGraph
  dsimp only
  infer_instance

private theorem fig1aGraph_connected : fig1aGraph.Connected := by
  refine Connected.mk fun u v ↦ ?_
  have hto2 : ∀ w : Fin 6, fig1aGraph.Reachable w 2 := by
    intro w
    fin_cases w
    · exact (Adj.reachable (by decide : fig1aGraph.Adj 0 1)).trans
        (Adj.reachable (by decide : fig1aGraph.Adj 1 2))
    · exact Adj.reachable (by decide : fig1aGraph.Adj 1 2)
    · exact Reachable.refl 2
    · exact Adj.reachable (by decide : fig1aGraph.Adj 3 2)
    · exact (Adj.reachable (by decide : fig1aGraph.Adj 4 3)).trans
        (Adj.reachable (by decide : fig1aGraph.Adj 3 2))
    · exact (Adj.reachable (by decide : fig1aGraph.Adj 5 3)).trans
        (Adj.reachable (by decide : fig1aGraph.Adj 3 2))
  exact (hto2 u).trans (hto2 v).symm

/-- Non-vacuity witness for Theorem 1 (`grover_reduced_ilp_correct`) and restricted swap local
search (`restricted_local_opt_farness_le_five_mul`) on the nontrivial Figure 1(a) graph with
nonempty dominated set `D = {0, 4, 5}`, nonempty absorbed set `A = {0, 4, 5}`, cut vertices `1`
and `3`, and `k = 2`. -/
theorem fig1a_grover_and_localSearch_nonvacuity :
    let D : Finset (Fin 6) := {0, 4, 5}
    let ρ : Fin 6 → Fin 6 := fun v ↦ if v = 0 then 1 else if v = 4 ∨ v = 5 then 3 else v
    fig1aGraph.Connected ∧
      fig1aGraph.IsCutVertex 1 ∧
      fig1aGraph.IsCutVertex 3 ∧
      IsDominatedSet fig1aGraph D ∧
      ValidAbsorption fig1aGraph D D ρ ∧
      absorbCount D ρ 1 = 1 ∧
      absorbCount D ρ 3 = 2 ∧
      (∃ x : Fin 6 → ℕ → ℕ,
        ReducedILPOptimal fig1aGraph D D ρ 2 (fun _ ↦ 4) x ∧
        ReducedILPSufficient fig1aGraph D (fun _ ↦ 4) x ∧
        IsOptimalGCCM fig1aGraph 2 (extractedSolution D x)) ∧
      (∃ S : Finset (Fin 6), S.card = 2 ∧ IsSwapLocalOpt fig1aGraph D S ∧
        ∀ S_star : Finset (Fin 6), S_star.card = 2 →
          groupFarness fig1aGraph S ≤ 5 * groupFarness fig1aGraph S_star) := by
  intro D ρ
  have hdom0 : Dominates fig1aGraph 1 0 := by
    rw [dominates_iff]
    intro w hw
    rcases mem_closedNeighborSet_iff.mp hw with rfl | hadj
    · exact mem_closedNeighborSet_iff.mpr (Or.inr (by decide))
    · fin_cases w <;> first | (exfalso; revert hadj; decide) |
        (exact mem_closedNeighborSet_iff.mpr (by decide))
  have hdom4 : Dominates fig1aGraph 3 4 := by
    rw [dominates_iff]
    intro w hw
    rcases mem_closedNeighborSet_iff.mp hw with rfl | hadj
    · exact mem_closedNeighborSet_iff.mpr (Or.inr (by decide))
    · fin_cases w <;> first | (exfalso; revert hadj; decide) |
        (exact mem_closedNeighborSet_iff.mpr (by decide))
  have hdom5 : Dominates fig1aGraph 3 5 := by
    rw [dominates_iff]
    intro w hw
    rcases mem_closedNeighborSet_iff.mp hw with rfl | hadj
    · exact mem_closedNeighborSet_iff.mpr (Or.inr (by decide))
    · fin_cases w <;> first | (exfalso; revert hadj; decide) |
        (exact mem_closedNeighborSet_iff.mpr (by decide))
  have hD : IsDominatedSet fig1aGraph D := by
    rw [isDominatedSet_iff]
    intro v hv
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨1, by decide, hdom0⟩
    · exact ⟨3, by decide, hdom4⟩
    · exact ⟨3, by decide, hdom5⟩
  have hcomp1 : IsAbsorbedComponent fig1aGraph D 1 {0} := {
    nonempty := Finset.singleton_nonempty 0
    subset_dom := by decide
    all_dominated := fun w hw ↦ by rw [Finset.mem_singleton.mp hw]; exact hdom0
    boundary_eq := fun w hw z hadj ↦ by
      rw [Finset.mem_singleton.mp hw] at hadj
      fin_cases z <;> first | (exfalso; revert hadj; decide) | exact Or.inl rfl
  }
  have hcomp3 : IsAbsorbedComponent fig1aGraph D 3 {4, 5} := {
    nonempty := ⟨4, by decide⟩
    subset_dom := by decide
    all_dominated := fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hdom4
      · exact hdom5
    boundary_eq := fun w hw z hadj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · fin_cases z <;> first | (exfalso; revert hadj; decide) |
          (first | exact Or.inl rfl | exact Or.inr (by decide))
      · fin_cases z <;> first | (exfalso; revert hadj; decide) |
          (first | exact Or.inl rfl | exact Or.inr (by decide))
  }
  have hcut1 : fig1aGraph.IsCutVertex 1 := by
    rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
    exact ⟨0, 2, by decide, by decide, fig1aGraph_connected 0 2,
      fun p ↦ hcomp1.mem_support_of_walk (by decide) (by decide) p⟩
  have hcut3 : fig1aGraph.IsCutVertex 3 := by
    rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
    exact ⟨4, 2, by decide, by decide, fig1aGraph_connected 4 2,
      fun p ↦ hcomp3.mem_support_of_walk (by decide) (by decide) p⟩
  have hA : ValidAbsorption fig1aGraph D D ρ := by
    refine validAbsorption_of_components fig1aGraph_connected hD ρ fun a ha ↦ ?_
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨{0}, by decide, hcomp1⟩
    · exact ⟨{4, 5}, by decide, hcomp3⟩
    · exact ⟨{4, 5}, by decide, hcomp3⟩
  have hkD : 2 ≤ (Finset.univ \ D).card := by decide
  obtain ⟨x, hxopt⟩ :=
    exists_reducedILPOptimal fig1aGraph_connected hA (by omega : 1 ≤ 2) hkD
      (dTilde := fun _ ↦ 4) (fun _ _ ↦ by omega)
  have hecc_le : ∀ v : Fin 6, eccentricity fig1aGraph v ≤ 4 := by
    intro v
    rw [eccentricity_eq_sup fig1aGraph_connected v]
    refine Finset.sup_le fun u _ ↦ ?_
    have hto2 : ∀ w : Fin 6, fig1aGraph.dist w 2 ≤ 2 := by
      intro w
      have h1 : ∀ a b : Fin 6, fig1aGraph.Adj a b → fig1aGraph.dist a b ≤ 1 :=
        fun a b h ↦ (SimpleGraph.dist_eq_one_iff_adj.mpr h).le
      fin_cases w
      · change fig1aGraph.dist 0 2 ≤ 2
        have := fig1aGraph_connected.dist_triangle (u := 0) (v := 1) (w := 2)
        have := h1 0 1 (by decide); have := h1 1 2 (by decide); omega
      · change fig1aGraph.dist 1 2 ≤ 2; exact le_trans (h1 1 2 (by decide)) (by omega)
      · change fig1aGraph.dist 2 2 ≤ 2; rw [SimpleGraph.dist_self]; omega
      · change fig1aGraph.dist 3 2 ≤ 2; exact le_trans (h1 3 2 (by decide)) (by omega)
      · change fig1aGraph.dist 4 2 ≤ 2
        have := fig1aGraph_connected.dist_triangle (u := 4) (v := 3) (w := 2)
        have := h1 4 3 (by decide); have := h1 3 2 (by decide); omega
      · change fig1aGraph.dist 5 2 ≤ 2
        have := fig1aGraph_connected.dist_triangle (u := 5) (v := 3) (w := 2)
        have := h1 5 3 (by decide); have := h1 3 2 (by decide); omega
    have htri := fig1aGraph_connected.dist_triangle (u := v) (v := 2) (w := u)
    have h1 := hto2 v
    have h2 : fig1aGraph.dist 2 u ≤ 2 := by rw [SimpleGraph.dist_comm]; exact hto2 u
    omega
  have hsuff : ReducedILPSufficient fig1aGraph D (fun _ ↦ 4) x :=
    reducedILPSufficient_iff.mpr fun v _ _ ↦ hecc_le v
  let S_ls := restrictedLocalSearch fig1aGraph D {0, 2}
  have hS_ls_card : S_ls.card = 2 := by
    rw [restrictedLocalSearch_card]
    decide
  refine ⟨fig1aGraph_connected, hcut1, hcut3, hD, hA,
    by rw [absorbCount_eq_card]; decide, by rw [absorbCount_eq_card]; decide,
    ⟨x, hxopt, hsuff, grover_reduced_ilp_correct fig1aGraph_connected hD hA (by omega) hkD
      (fun _ _ ↦ by omega) hxopt hsuff⟩,
    ⟨S_ls, hS_ls_card, restrictedLocalSearch_isSwapLocalOpt fig1aGraph D {0, 2},
      fun S_star hSk ↦ restrictedLocalSearch_farness_le_five_mul fig1aGraph_connected hD
        (by omega) hkD {0, 2} (by decide) S_star hSk⟩⟩

end Fig1aWitness

end Papers.arxiv_2603_25642
