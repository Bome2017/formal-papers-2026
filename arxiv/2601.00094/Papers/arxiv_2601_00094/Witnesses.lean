module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Dasdan, "Bounds on Longest Simple
   Cycles in Weighted Directed Graphs via Optimum Cycle Means", arXiv:2601.00094,
   https://arxiv.org/abs/2601.00094. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00094.Defs
public import Papers.arxiv_2601_00094.HeuristicsAndApplications
public import Papers.arxiv_2601_00094.LongestCycles
public import Papers.arxiv_2601_00094.OptimumMeans
public import Papers.arxiv_2601_00094.ShortestCycles

import Mathlib.Data.Fintype.Card
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Vacuity Witnesses, Sharpness Examples, and Formalization-Note Counterexamples

This module constructs a parametric family of strongly connected, loopless finite weighted
directed graphs on `Fin 3` (`twoCycleDigraph`, with exactly one 2-cycle class and one 3-cycle
class) to establish under standard Lean axioms:

1. **Joint non-vacuity witnesses** showing all standing hypotheses (finite vertex set, strong
   connectivity, existence of cycles, looplessness) and all sign regimes (`λ_min > 0`,
   `λ_min = 0 < λ_max`, `λ_min < 0 < λ_max`, `λ_max = 0`, `λ_max < 0`) are jointly inhabited on
   non-degenerate graphs with distinct cycle lengths and distinct cycle means.
2. **Sharpness witnesses** matching prose remarks in `arXiv:2601.00094`: necessity of `λ_max ≥ 0`
   in Lemma 7.1 (`main.tex:332-335`), indeterminacy of `w(L_l)` vs. `w(C_min)` when `λ_min < 0`
   in Theorem 7.2(2) (`main.tex:421-424`), and weight-shifting altering `L_w` in Remark 1
   (`main.tex:465-466`).
3. **Compiling counterexamples** refuting four literal edge-case statements in `main.tex` under all
   standing assumptions of the paper (documented in `README.md` `## Formalization Notes`):
   * `counterexample_cor_sign_conditions_maxLength`: Corollary 6.1(4) (`main.tex:300`) for `L_l`.
   * `counterexample_thm_maxWeight_neg_weight`: Theorem 7.1(2) (`main.tex:369`) weight direction.
   * `counterexample_lem_minLength_key`: Lemma 8.3 (`main.tex:540`) without `λ_max ≥ 0`.
   * `counterexample_thm_minLength_neg`: Theorem 8.2(2) (`main.tex:550`) when `λ_max < 0`.
-/

public section

namespace Papers.arxiv_2601_00094

open TauCeti

section TwoCycleFamily

/-- A strongly connected, loopless directed graph on `Fin 3` with four edges:
`0 → 1`, `1 → 0`, `1 → 2`, and `2 → 0`. Its simple cycles consist solely of the 2-cycle
`0 → 1 → 0` and the 3-cycle `0 → 1 → 2 → 0` (up to choice of base vertex). -/
def twoCycleDigraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)

/-- Parametric edge-weight assignment on `twoCycleDigraph` giving weights `a, b, c, d` to the
edges `0 → 1`, `1 → 0`, `1 → 2`, `2 → 0` respectively. -/
def twoCycleWeight (a b c d : ℝ) : Assignment twoCycleDigraph.AdjHom ℝ :=
  fun {u v} _ ↦
    if u = 0 ∧ v = 1 then a
    else if u = 1 ∧ v = 0 then b
    else if u = 1 ∧ v = 2 then c
    else d

private theorem twoCycleDigraph_adj_iff (u v : Fin 3) :
    twoCycleDigraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) :=
  Iff.rfl

/-- `twoCycleDigraph` has no self-loops. -/
theorem twoCycleDigraph_loopless (v : Fin 3) : ¬twoCycleDigraph.Adj v v := by
  rw [twoCycleDigraph_adj_iff]
  fin_cases v <;> decide

/-- `twoCycleDigraph` is strongly connected. -/
theorem twoCycleDigraph_stronglyConnected :
    @Quiver.IsStronglyConnected (Fin 3) ⟨twoCycleDigraph.AdjHom⟩ := by
  rw [Digraph.isStronglyConnected_iff]
  have h01 : twoCycleDigraph.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have h10 : twoCycleDigraph.Adj 1 0 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h12 : twoCycleDigraph.Adj 1 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h20 : twoCycleDigraph.Adj 2 0 := Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  intro u v
  fin_cases u <;> fin_cases v
  · exact .refl
  · exact Relation.ReflTransGen.single h01
  · exact (Relation.ReflTransGen.single h01).tail h12
  · exact Relation.ReflTransGen.single h10
  · exact .refl
  · exact Relation.ReflTransGen.single h12
  · exact Relation.ReflTransGen.single h20
  · exact (Relation.ReflTransGen.single h20).tail h01
  · exact .refl

/-- The canonical 2-cycle `0 → 1 → 0` in `twoCycleDigraph`. -/
def twoCycleC2 : SimpleCycle twoCycleDigraph where
  start := 0
  walk :=
    ((ArrowWalk.nil (Q := twoCycleDigraph.AdjHom) (0 : Fin 3)).cons
      ⟨Or.inl ⟨rfl, rfl⟩⟩).cons ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  isCycle := by
    rw [ArrowWalk.isCycle_def]
    refine ⟨by decide, ?_⟩
    simp

/-- The canonical 3-cycle `0 → 1 → 2 → 0` in `twoCycleDigraph`. -/
def twoCycleC3 : SimpleCycle twoCycleDigraph where
  start := 0
  walk :=
    (((ArrowWalk.nil (Q := twoCycleDigraph.AdjHom) (0 : Fin 3)).cons
      ⟨Or.inl ⟨rfl, rfl⟩⟩).cons ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩).cons
      ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  isCycle := by
    rw [ArrowWalk.isCycle_def]
    refine ⟨by decide, ?_⟩
    simp

/-- `twoCycleC2` has length 2. -/
theorem twoCycleC2_length : twoCycleC2.length = 2 := by
  rw [SimpleCycle.length_eq_walk_length]
  rfl

/-- `twoCycleC3` has length 3. -/
theorem twoCycleC3_length : twoCycleC3.length = 3 := by
  rw [SimpleCycle.length_eq_walk_length]
  rfl

/-- `twoCycleC2` has weight `a + b`. -/
theorem twoCycleC2_weight (a b c d : ℝ) :
    twoCycleC2.weight (twoCycleWeight a b c d) = a + b := by
  rw [SimpleCycle.weight_eq_walkWeight]
  simp [twoCycleC2, twoCycleWeight]

/-- `twoCycleC3` has weight `a + c + d`. -/
theorem twoCycleC3_weight (a b c d : ℝ) :
    twoCycleC3.weight (twoCycleWeight a b c d) = a + c + d := by
  rw [SimpleCycle.weight_eq_walkWeight]
  simp [twoCycleC3, twoCycleWeight]

/-- `twoCycleC2` has cycle mean `(a + b) / 2`. -/
theorem twoCycleC2_mean (a b c d : ℝ) :
    twoCycleC2.mean (twoCycleWeight a b c d) = (a + b) / 2 := by
  apply mul_left_cancel₀ twoCycleC2.length_cast_ne_zero
  rw [← twoCycleC2.weight_eq_length_mul_mean, twoCycleC2_weight, twoCycleC2_length]
  norm_num
  ring

/-- `twoCycleC3` has cycle mean `(a + c + d) / 3`. -/
theorem twoCycleC3_mean (a b c d : ℝ) :
    twoCycleC3.mean (twoCycleWeight a b c d) = (a + c + d) / 3 := by
  apply mul_left_cancel₀ twoCycleC3.length_cast_ne_zero
  rw [← twoCycleC3.weight_eq_length_mul_mean, twoCycleC3_weight, twoCycleC3_length]
  norm_num
  ring

/-- Every simple cycle in `twoCycleDigraph` is either a rotation of the 2-cycle (length `2`,
weight `a + b`, mean `(a + b) / 2`) or a rotation of the 3-cycle (length `3`, weight `a + c + d`,
mean `(a + c + d) / 3`). -/
theorem twoCycleDigraph_cycle_dichotomy (a b c d : ℝ) (C : SimpleCycle twoCycleDigraph) :
    (C.length = 2 ∧
      C.weight (twoCycleWeight a b c d) = a + b ∧
      C.mean (twoCycleWeight a b c d) = (a + b) / 2) ∨
    (C.length = 3 ∧
      C.weight (twoCycleWeight a b c d) = a + c + d ∧
      C.mean (twoCycleWeight a b c d) = (a + c + d) / 3) := by
  have hmean_of : ∀ (k : ℕ) (wt : ℝ), C.length = k → C.weight (twoCycleWeight a b c d) = wt →
      C.mean (twoCycleWeight a b c d) = wt / (k : ℝ) := by
    intro k wt hlen hwt
    apply mul_left_cancel₀ C.length_cast_ne_zero
    rw [← C.weight_eq_length_mul_mean, hwt, hlen]
    have hk : (k : ℝ) ≠ 0 := by
      rw [← hlen]
      exact C.length_cast_ne_zero
    exact (mul_div_cancel₀ wt hk).symm
  rcases C with ⟨s, pw, hc⟩
  have hpos : 0 < pw.length := ((ArrowWalk.isCycle_def pw).mp hc).1
  have hnodup : pw.vertices.tail.Nodup := ((ArrowWalk.isCycle_def pw).mp hc).2
  have hle3 : pw.length ≤ 3 := by
    have h1 : pw.vertices.tail.length ≤ Fintype.card (Fin 3) := hnodup.length_le_card
    have h2 : pw.vertices.length = pw.length + 1 :=
      @Quiver.Path.vertices_length (Fin 3) ⟨twoCycleDigraph.AdjHom⟩ s s pw
    have hv_ne : pw.vertices ≠ [] :=
      @Quiver.Path.vertices_ne_nil (Fin 3) ⟨twoCycleDigraph.AdjHom⟩ s s pw
    have h3 : pw.vertices.tail.length + 1 = pw.vertices.length := by
      cases hv : pw.vertices with
      | nil => exact absurd hv hv_ne
      | cons hd tl => simp
    have hcard : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
    omega
  cases pw with
  | nil =>
    simp [ArrowWalk.length] at hpos
  | cons p1 e1 =>
    rename_i v1
    cases p1 with
    | nil =>
      exact absurd e1.down (twoCycleDigraph_loopless s)
    | cons p2 e2 =>
      rename_i v2
      cases p2 with
      | nil =>
        left
        have hlen : (⟨s, ((ArrowWalk.nil s).cons e2).cons e1, hc⟩ :
            SimpleCycle twoCycleDigraph).length = 2 := by
          rw [SimpleCycle.length_eq_walk_length]; rfl
        have hwt : (⟨s, ((ArrowWalk.nil s).cons e2).cons e1, hc⟩ :
            SimpleCycle twoCycleDigraph).weight (twoCycleWeight a b c d) = a + b := by
          rw [SimpleCycle.weight_eq_walkWeight, walkWeight_cons, walkWeight_cons, walkWeight_nil]
          have h2 := e2.down
          have h1 := e1.down
          rw [twoCycleDigraph_adj_iff] at h1 h2
          fin_cases s <;> fin_cases v1 <;> simp_all [twoCycleWeight] ; ring
        refine ⟨hlen, hwt, ?_⟩
        simpa using hmean_of 2 (a + b) hlen hwt
      | cons p3 e3 =>
        rename_i v3
        cases p3 with
        | nil =>
          right
          have hlen : (⟨s, (((ArrowWalk.nil s).cons e3).cons e2).cons e1, hc⟩ :
              SimpleCycle twoCycleDigraph).length = 3 := by
            rw [SimpleCycle.length_eq_walk_length]; rfl
          have hwt : (⟨s, (((ArrowWalk.nil s).cons e3).cons e2).cons e1, hc⟩ :
              SimpleCycle twoCycleDigraph).weight (twoCycleWeight a b c d) = a + c + d := by
            rw [SimpleCycle.weight_eq_walkWeight, walkWeight_cons, walkWeight_cons,
              walkWeight_cons, walkWeight_nil]
            have h3 := e3.down
            have h2 := e2.down
            have h1 := e1.down
            rw [twoCycleDigraph_adj_iff] at h1 h2 h3
            fin_cases s <;> fin_cases v2 <;> fin_cases v1 <;> simp_all [twoCycleWeight] <;> ring
          refine ⟨hlen, hwt, ?_⟩
          simpa using hmean_of 3 (a + c + d) hlen hwt
        | cons p4 e4 =>
          dsimp [ArrowWalk.length, Quiver.Path.length] at hle3
          omega

/-- Exact formula for `minCycleMean` on `twoCycleDigraph`. -/
theorem twoCycleDigraph_minCycleMean (a b c d : ℝ) :
    minCycleMean twoCycleDigraph (twoCycleWeight a b c d) =
      min ((a + b) / 2) ((a + c + d) / 3) := by
  apply le_antisymm
  · rw [le_min_iff]
    exact ⟨by rw [← twoCycleC2_mean a b c d]; exact minCycleMean_le twoCycleC2,
      by rw [← twoCycleC3_mean a b c d]; exact minCycleMean_le twoCycleC3⟩
  · refine le_minCycleMean ⟨twoCycleC2⟩ fun C ↦ ?_
    rcases twoCycleDigraph_cycle_dichotomy a b c d C with ⟨_, _, hm⟩ | ⟨_, _, hm⟩
    · rw [hm]
      exact min_le_left _ _
    · rw [hm]
      exact min_le_right _ _

/-- Exact formula for `maxCycleMean` on `twoCycleDigraph`. -/
theorem twoCycleDigraph_maxCycleMean (a b c d : ℝ) :
    maxCycleMean twoCycleDigraph (twoCycleWeight a b c d) =
      max ((a + b) / 2) ((a + c + d) / 3) := by
  apply le_antisymm
  · refine maxCycleMean_le ⟨twoCycleC2⟩ fun C ↦ ?_
    rcases twoCycleDigraph_cycle_dichotomy a b c d C with ⟨_, _, hm⟩ | ⟨_, _, hm⟩
    · rw [hm]
      exact le_max_left _ _
    · rw [hm]
      exact le_max_right _ _
  · rw [max_le_iff]
    exact ⟨by rw [← twoCycleC2_mean a b c d]; exact le_maxCycleMean twoCycleC2,
      by rw [← twoCycleC3_mean a b c d]; exact le_maxCycleMean twoCycleC3⟩

/-- `twoCycleC3` is a max-length cycle in `twoCycleDigraph`. -/
theorem twoCycleC3_isMaxLength : IsMaxLengthCycle twoCycleDigraph twoCycleC3 := by
  rw [isMaxLengthCycle_iff]
  intro C
  rcases twoCycleDigraph_cycle_dichotomy 0 0 0 0 C with ⟨hlen, _, _⟩ | ⟨hlen, _, _⟩
  · rw [hlen, twoCycleC3_length]; omega
  · rw [hlen, twoCycleC3_length]

/-- `twoCycleC2` is a min-length cycle in `twoCycleDigraph`. -/
theorem twoCycleC2_isMinLength : IsMinLengthCycle twoCycleDigraph twoCycleC2 := by
  rw [isMinLengthCycle_iff]
  intro C
  rcases twoCycleDigraph_cycle_dichotomy 0 0 0 0 C with ⟨hlen, _, _⟩ | ⟨hlen, _, _⟩
  · rw [hlen, twoCycleC2_length]
  · rw [hlen, twoCycleC2_length]; omega

end TwoCycleFamily

section Counterexamples

/-- **Formalization-Note Counterexample 1 (Corollary 6.1(4), `cor:sign-conditions`,
`main.tex:300`)**: on the strongly connected, loopless finite digraph `twoCycleDigraph` with edge
weights `(0, 0, -1, 0)`, we have `λ_max = 0`, yet the max-length cycle `L_l = twoCycleC3` has
strictly negative weight `w(L_l) = -1 ≠ 0`. -/
theorem counterexample_cor_sign_conditions_maxLength :
    ∃ (D : Digraph (Fin 3)) (w : Assignment D.AdjHom ℝ) (Ll : SimpleCycle D),
      @Quiver.IsStronglyConnected (Fin 3) ⟨D.AdjHom⟩ ∧
      (∀ v, ¬D.Adj v v) ∧
      IsMaxLengthCycle D Ll ∧
      maxCycleMean D w = 0 ∧
      Ll.weight w ≠ 0 := by
  refine ⟨twoCycleDigraph, twoCycleWeight 0 0 (-1) 0, twoCycleC3,
    twoCycleDigraph_stronglyConnected, twoCycleDigraph_loopless, twoCycleC3_isMaxLength, ?_, ?_⟩
  · rw [twoCycleDigraph_maxCycleMean]
    norm_num
  · rw [twoCycleC3_weight]
    norm_num

/-- Helper: on `twoCycleDigraph` with weights `(-3, -3, -2, -2)`, the 2-cycle has weight `-6`
(mean `-3`) and the 3-cycle has weight `-7` (mean `-7/3`), so `λ_min = -3`, `λ_max = -7/3`,
every max-critical cycle has length `3` and weight `-7`, and `twoCycleC2` is both max-weight and
min-length. -/
private theorem neg_witness_props :
    let w := twoCycleWeight (-3) (-3) (-2) (-2)
    minCycleMean twoCycleDigraph w = -3 ∧
    maxCycleMean twoCycleDigraph w = -7 / 3 ∧
    IsMaxWeightCycle twoCycleDigraph w twoCycleC2 ∧
    IsMinLengthCycle twoCycleDigraph twoCycleC2 ∧
    IsMaxLengthCycle twoCycleDigraph twoCycleC3 ∧
    (∀ C : SimpleCycle twoCycleDigraph, IsMaxCriticalCycle twoCycleDigraph w C →
      C.length = 3 ∧ C.weight w = -7) := by
  intro w
  have hmin : minCycleMean twoCycleDigraph w = -3 := by
    dsimp only [w]
    rw [twoCycleDigraph_minCycleMean]
    norm_num
  have hmax : maxCycleMean twoCycleDigraph w = -7 / 3 := by
    dsimp only [w]
    rw [twoCycleDigraph_maxCycleMean]
    norm_num
  have hLw : IsMaxWeightCycle twoCycleDigraph w twoCycleC2 := by
    rw [isMaxWeightCycle_iff]
    intro C
    dsimp only [w]
    rw [twoCycleC2_weight]
    rcases twoCycleDigraph_cycle_dichotomy (-3) (-3) (-2) (-2) C with ⟨_, hwt, _⟩ | ⟨_, hwt, _⟩ <;>
      linarith
  have hcrit : ∀ C : SimpleCycle twoCycleDigraph, IsMaxCriticalCycle twoCycleDigraph w C →
      C.length = 3 ∧ C.weight w = -7 := by
    intro C hC
    rw [isMaxCriticalCycle_iff, hmax] at hC
    dsimp only [w] at hC ⊢
    rcases twoCycleDigraph_cycle_dichotomy (-3) (-3) (-2) (-2) C with
        ⟨_, _, hm⟩ | ⟨hlen, hwt, _⟩
    · linarith
    · exact ⟨hlen, by linarith⟩
  exact ⟨hmin, hmax, hLw, twoCycleC2_isMinLength, twoCycleC3_isMaxLength, hcrit⟩

/-- **Formalization-Note Counterexample 2 (Theorem 7.1(2), `thm:max-weight`, `main.tex:369`)**:
on the strongly connected, loopless finite digraph `twoCycleDigraph` with edge weights
`(-3, -3, -2, -2)`, we have `λ_max = -7/3 < 0` and max-weight cycle `L_w = twoCycleC2`, yet
`w(L_w) = -6 > -7 = (min_{C ∈ 𝒞_max} |C|) · λ_max`, refuting the literal upper bound
`w(L_w) ≤ (min_{C ∈ 𝒞_max} |C|) · λ_max`. -/
theorem counterexample_thm_maxWeight_neg_weight :
    ∃ (D : Digraph (Fin 3)) (w : Assignment D.AdjHom ℝ) (Lw : SimpleCycle D),
      @Quiver.IsStronglyConnected (Fin 3) ⟨D.AdjHom⟩ ∧
      (∀ v, ¬D.Adj v v) ∧
      IsMaxWeightCycle D w Lw ∧
      maxCycleMean D w < 0 ∧
      ¬(Lw.weight w ≤ (maxCritMinLength D w : ℝ) * maxCycleMean D w) := by
  let w := twoCycleWeight (-3) (-3) (-2) (-2)
  obtain ⟨_, hmax, hLw, _, _, hcrit⟩ := neg_witness_props
  refine ⟨twoCycleDigraph, w, twoCycleC2, twoCycleDigraph_stronglyConnected,
    twoCycleDigraph_loopless, hLw, by linarith, ?_⟩
  obtain ⟨cmax, hcmax, hlen⟩ := exists_eq_maxCritMinLength (w := w) ⟨twoCycleC2⟩
  have hc3 : cmax.length = 3 := (hcrit cmax hcmax).1
  have hminlen : maxCritMinLength twoCycleDigraph w = 3 := by omega
  have hwt2 : twoCycleC2.weight w = -6 := by
    dsimp only [w]
    rw [twoCycleC2_weight]
    norm_num
  rw [hwt2, hminlen, hmax]
  norm_num

/-- **Formalization-Note Counterexample 3 (Lemma 8.3, `lem:min-length-key`, `main.tex:540`)**:
on the strongly connected, loopless finite digraph `twoCycleDigraph` with edge weights
`(-3, -3, -2, -2)`, the min-length cycle `S_l = twoCycleC2` satisfies
`w(S_l) = -6 > -7 = min_{C ∈ 𝒞_max} w(C)`, refuting the unconditional inequality
`w(S_l) ≤ min_{C ∈ 𝒞_max} w(C)` when `λ_max < 0`. -/
theorem counterexample_lem_minLength_key :
    ∃ (D : Digraph (Fin 3)) (w : Assignment D.AdjHom ℝ) (Sl : SimpleCycle D),
      @Quiver.IsStronglyConnected (Fin 3) ⟨D.AdjHom⟩ ∧
      (∀ v, ¬D.Adj v v) ∧
      IsMinLengthCycle D Sl ∧
      ¬(Sl.weight w ≤ maxCritMinWeight D w) := by
  let w := twoCycleWeight (-3) (-3) (-2) (-2)
  obtain ⟨_, _, _, hSl, _, hcrit⟩ := neg_witness_props
  refine ⟨twoCycleDigraph, w, twoCycleC2, twoCycleDigraph_stronglyConnected,
    twoCycleDigraph_loopless, hSl, ?_⟩
  obtain ⟨cmax, hcmax, hwt⟩ := exists_eq_maxCritMinWeight (w := w) ⟨twoCycleC2⟩
  have hcw : cmax.weight w = -7 := (hcrit cmax hcmax).2
  have hwt2 : twoCycleC2.weight w = -6 := by
    dsimp only [w]
    rw [twoCycleC2_weight]
    norm_num
  linarith

/-- **Formalization-Note Counterexample 4 (Theorem 8.2(2), `thm:minlength-bounds`,
`main.tex:550`)**: on the strongly connected, loopless finite digraph `twoCycleDigraph` with edge
weights `(-3, -3, -2, -2)`, we have `λ_min = -3 < 0` and min-length cycle `S_l = twoCycleC2` of
length `2`, yet `max_{C ∈ 𝒞_max} (w(C) / λ_min) = (-7)/(-3) = 7/3 > 2 = |S_l|`, refuting the
literal bound `|S_l| ≥ max_{C ∈ 𝒞_max} (w(C) / λ_min)` when `λ_max < 0`. -/
theorem counterexample_thm_minLength_neg :
    ∃ (D : Digraph (Fin 3)) (w : Assignment D.AdjHom ℝ) (Sl : SimpleCycle D),
      @Quiver.IsStronglyConnected (Fin 3) ⟨D.AdjHom⟩ ∧
      (∀ v, ¬D.Adj v v) ∧
      IsMinLengthCycle D Sl ∧
      minCycleMean D w < 0 ∧
      ¬(sSup ((fun c : SimpleCycle D ↦ c.weight w / minCycleMean D w) ''
          maxCriticalCycles D w) ≤ (Sl.length : ℝ)) := by
  let w := twoCycleWeight (-3) (-3) (-2) (-2)
  obtain ⟨hmin, hmax, _, hSl, _, _⟩ := neg_witness_props
  refine ⟨twoCycleDigraph, w, twoCycleC2, twoCycleDigraph_stronglyConnected,
    twoCycleDigraph_loopless, hSl, by linarith, ?_⟩
  have hc3_crit : IsMaxCriticalCycle twoCycleDigraph w twoCycleC3 := by
    rw [isMaxCriticalCycle_iff, hmax]
    dsimp only [w]
    rw [twoCycleC3_mean]
    norm_num
  have hfin : ((fun c : SimpleCycle twoCycleDigraph ↦
      c.weight w / minCycleMean twoCycleDigraph w) '' maxCriticalCycles twoCycleDigraph w).Finite :=
    (Set.toFinite _).image _
  have hle_sup : twoCycleC3.weight w / minCycleMean twoCycleDigraph w ≤
      sSup ((fun c : SimpleCycle twoCycleDigraph ↦
        c.weight w / minCycleMean twoCycleDigraph w) '' maxCriticalCycles twoCycleDigraph w) :=
    le_csSup hfin.bddAbove ⟨twoCycleC3, mem_maxCriticalCycles_iff.mpr hc3_crit, rfl⟩
  have hwt3 : twoCycleC3.weight w = -7 := by
    dsimp only [w]
    rw [twoCycleC3_weight]
    norm_num
  rw [hwt3, hmin] at hle_sup
  rw [twoCycleC2_length]
  intro hcontra
  rw [hmin] at hcontra
  norm_num at hle_sup hcontra
  linarith

end Counterexamples

section NonVacuityAndSharpness

/-- **Joint non-vacuity witness (positive-mean regime)**: there exists a strongly connected,
loopless finite weighted digraph on `Fin 3` with `0 < λ_min < λ_max`, distinct critical and
extremal cycles, and inhabited max/min-weight/length cycles and paths, simultaneously satisfying
the hypotheses of Lemmas 5.1, 6.1, 7.1–7.3, 8.1–8.3, Theorems 7.1(1), 7.2(1), 8.1(1), 8.2(1),
Propositions 9.1–9.5, and Corollaries 6.1(1), 7.1, and 13.1. -/
theorem nonvacuity_positive_regime :
    ∃ (D : Digraph (Fin 3)) (w : Assignment D.AdjHom ℝ)
      (Lw Ll Sw Sl : SimpleCycle D) (Pw Pl : SimplePath D),
      @Quiver.IsStronglyConnected (Fin 3) ⟨D.AdjHom⟩ ∧
      (∀ v, ¬D.Adj v v) ∧
      0 < minCycleMean D w ∧
      minCycleMean D w < maxCycleMean D w ∧
      maxCycleMean D w + minCycleMean D w ≠ 0 ∧
      IsMaxWeightCycle D w Lw ∧
      IsMaxLengthCycle D Ll ∧
      IsMinWeightCycle D w Sw ∧
      IsMinLengthCycle D Sl ∧
      IsMaxWeightPath D w Pw ∧
      IsMaxLengthPath D Pl := by
  let w := twoCycleWeight 3 3 2 2
  have hmin : minCycleMean twoCycleDigraph w = 7 / 3 := by
    dsimp only [w]
    rw [twoCycleDigraph_minCycleMean]
    norm_num
  have hmax : maxCycleMean twoCycleDigraph w = 3 := by
    dsimp only [w]
    rw [twoCycleDigraph_maxCycleMean]
    norm_num
  obtain ⟨Lw, hLw⟩ := exists_isMaxWeightCycle (D := twoCycleDigraph) (w := w) ⟨twoCycleC2⟩
  obtain ⟨Sw, hSw⟩ := exists_isMinWeightCycle (D := twoCycleDigraph) (w := w) ⟨twoCycleC2⟩
  obtain ⟨Pw, hPw⟩ := exists_isMaxWeightPath (D := twoCycleDigraph) (w := w)
  obtain ⟨Pl, hPl⟩ := exists_isMaxLengthPath (D := twoCycleDigraph)
  exact ⟨twoCycleDigraph, w, Lw, twoCycleC3, Sw, twoCycleC2, Pw, Pl,
    twoCycleDigraph_stronglyConnected, twoCycleDigraph_loopless,
    by linarith, by linarith, by linarith,
    hLw, twoCycleC3_isMaxLength, hSw, twoCycleC2_isMinLength, hPw, hPl⟩

/-- **Joint non-vacuity witness (mixed-sign and zero-boundary regimes)**: there exist strongly
connected, loopless finite weighted digraphs on `Fin 3` realizing (a) `λ_min = 0 < λ_max` and
(b) `λ_min < 0 < λ_max`. -/
theorem nonvacuity_zero_and_mixed_regimes :
    (∃ (D : Digraph (Fin 3)) (w : Assignment D.AdjHom ℝ),
      @Quiver.IsStronglyConnected (Fin 3) ⟨D.AdjHom⟩ ∧
      (∀ v, ¬D.Adj v v) ∧
      minCycleMean D w = 0 ∧ 0 < maxCycleMean D w) ∧
    (∃ (D : Digraph (Fin 3)) (w : Assignment D.AdjHom ℝ),
      @Quiver.IsStronglyConnected (Fin 3) ⟨D.AdjHom⟩ ∧
      (∀ v, ¬D.Adj v v) ∧
      minCycleMean D w < 0 ∧ 0 < maxCycleMean D w) := by
  constructor
  · refine ⟨twoCycleDigraph, twoCycleWeight 1 1 (-1) 0,
      twoCycleDigraph_stronglyConnected, twoCycleDigraph_loopless, ?_, ?_⟩
    · rw [twoCycleDigraph_minCycleMean]
      norm_num
    · rw [twoCycleDigraph_maxCycleMean]
      norm_num
  · refine ⟨twoCycleDigraph, twoCycleWeight 1 1 (-3) (-1),
      twoCycleDigraph_stronglyConnected, twoCycleDigraph_loopless, ?_, ?_⟩
    · rw [twoCycleDigraph_minCycleMean]
      norm_num
    · rw [twoCycleDigraph_maxCycleMean]
      norm_num

/-- **Sharpness witness for Lemma 7.1 (`main.tex:332-335`)**: when `λ_max < 0`, the max-length
cycle can strictly dominate the max-weight cycle in mean (`λ(L_w) < λ(L_l)`). -/
theorem sharpness_lem_mean_domination :
    ∃ (D : Digraph (Fin 3)) (w : Assignment D.AdjHom ℝ) (Lw Ll : SimpleCycle D),
      @Quiver.IsStronglyConnected (Fin 3) ⟨D.AdjHom⟩ ∧
      (∀ v, ¬D.Adj v v) ∧
      maxCycleMean D w < 0 ∧
      IsMaxWeightCycle D w Lw ∧
      IsMaxLengthCycle D Ll ∧
      Lw.mean w < Ll.mean w := by
  let w := twoCycleWeight (-3) (-3) (-2) (-2)
  obtain ⟨_, hmax, hLw, _, hLl, _⟩ := neg_witness_props
  refine ⟨twoCycleDigraph, w, twoCycleC2, twoCycleC3, twoCycleDigraph_stronglyConnected,
    twoCycleDigraph_loopless, by linarith, hLw, hLl, ?_⟩
  dsimp only [w]
  rw [twoCycleC2_mean, twoCycleC3_mean]
  norm_num

/-- **Indeterminacy witness for Theorem 7.2(2) (`main.tex:421-424`)**: when `λ_min < 0`, both
`w(L_l) < w(C_min)` and `w(C_min) < w(L_l)` occur on strongly connected, loopless finite graphs. -/
theorem witness_thm_maxLength_neg_indeterminate :
    (∃ (D : Digraph (Fin 3)) (w : Assignment D.AdjHom ℝ) (Ll cmin : SimpleCycle D),
      @Quiver.IsStronglyConnected (Fin 3) ⟨D.AdjHom⟩ ∧
      minCycleMean D w < 0 ∧
      IsMaxLengthCycle D Ll ∧
      IsMinCriticalCycle D w cmin ∧
      Ll.weight w < cmin.weight w) ∧
    (∃ (D : Digraph (Fin 3)) (w : Assignment D.AdjHom ℝ) (Ll cmin : SimpleCycle D),
      @Quiver.IsStronglyConnected (Fin 3) ⟨D.AdjHom⟩ ∧
      minCycleMean D w < 0 ∧
      IsMaxLengthCycle D Ll ∧
      IsMinCriticalCycle D w cmin ∧
      cmin.weight w < Ll.weight w) := by
  constructor
  · let w := twoCycleWeight (-5) (-5) (-4) (-3)
    refine ⟨twoCycleDigraph, w, twoCycleC3, twoCycleC2, twoCycleDigraph_stronglyConnected,
      ?_, twoCycleC3_isMaxLength, ?_, ?_⟩
    · dsimp only [w]; rw [twoCycleDigraph_minCycleMean]; norm_num
    · rw [isMinCriticalCycle_iff]
      dsimp only [w]
      rw [twoCycleC2_mean, twoCycleDigraph_minCycleMean]
      norm_num
    · dsimp only [w]
      rw [twoCycleC3_weight, twoCycleC2_weight]
      norm_num
  · let w := twoCycleWeight (-5) (-5) (-1) 0
    refine ⟨twoCycleDigraph, w, twoCycleC3, twoCycleC2, twoCycleDigraph_stronglyConnected,
      ?_, twoCycleC3_isMaxLength, ?_, ?_⟩
    · dsimp only [w]; rw [twoCycleDigraph_minCycleMean]; norm_num
    · rw [isMinCriticalCycle_iff]
      dsimp only [w]
      rw [twoCycleC2_mean, twoCycleDigraph_minCycleMean]
      norm_num
    · dsimp only [w]
      rw [twoCycleC3_weight, twoCycleC2_weight]
      norm_num

/-- **Remark 1 witness (`main.tex:465-466`)**: subtracting `λ_min` from all edge weights can alter
which cycle is max-weight (while preserving max-length cycles). -/
theorem witness_rem_weight_shift_alters_maxWeight :
    ∃ (D : Digraph (Fin 3)) (w : Assignment D.AdjHom ℝ) (C : SimpleCycle D),
      @Quiver.IsStronglyConnected (Fin 3) ⟨D.AdjHom⟩ ∧
      IsMaxWeightCycle D w C ∧
      ¬IsMaxWeightCycle D (shiftWeight w (minCycleMean D w)) C := by
  let w := twoCycleWeight 3 3 2 2
  have hLw : IsMaxWeightCycle twoCycleDigraph w twoCycleC3 := by
    rw [isMaxWeightCycle_iff]
    intro C
    dsimp only [w]
    rw [twoCycleC3_weight]
    rcases twoCycleDigraph_cycle_dichotomy 3 3 2 2 C with ⟨_, hwt, _⟩ | ⟨_, hwt, _⟩ <;> linarith
  refine ⟨twoCycleDigraph, w, twoCycleC3, twoCycleDigraph_stronglyConnected, hLw, ?_⟩
  rw [isMaxWeightCycle_iff]
  intro hshift
  have hle := hshift twoCycleC2
  rw [twoCycleC2.weight_shiftWeight, twoCycleC3.weight_shiftWeight] at hle
  have hmin : minCycleMean twoCycleDigraph w = 7 / 3 := by
    dsimp only [w]; rw [twoCycleDigraph_minCycleMean]; norm_num
  rw [hmin, twoCycleC2_length, twoCycleC3_length] at hle
  dsimp only [w] at hle
  rw [twoCycleC2_weight, twoCycleC3_weight] at hle
  norm_num at hle

end NonVacuityAndSharpness

end Papers.arxiv_2601_00094
