module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumou Fei, Ronitt Rubinfeld, "Testing
   Bipartiteness in Logarithmic Rounds", arXiv:2606.13583, https://arxiv.org/abs/2606.13583.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.WeightedCut
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Testing Bipartiteness in Logarithmic Rounds

This module introduces the mathematical objects from Sections 1–3 of Fei and Rubinfeld,
*"Testing Bipartiteness in Logarithmic Rounds"* (`arXiv:2606.13583`):

- Undirected loopless multigraphs modeled by symmetric zero-diagonal weight matrices
  `A : V → V → ℕ` (`Cslib.WeightedCut.IsMultigraph A`), their edge counts, bipartiteness,
  and Max-Cut value `maxCutVal` (`def:max-cut-value`, `eq:def_max_cut`).
- The Goemans–Williamson semidefinite program `BasicSDP_A` (`eq:SDP_objective`,
  `eq:SDP_no_more_than_1`), its feasible set `IsBasicSDPFeasible`, and optimal value `basicSDPOpt`.
- The degree-proportional stationary distribution `stationaryDist` (`def:stationary_distribution`),
  the weighted inner-product space `L²(μ)` and `Lᵖ(μ)` norms (`def:inner_product_space`),
  probability densities `IsProbDensity` and `densityPMF`, point-mass densities `pointMass`
  (`def:point_mass`), the simple-random-walk Markov operator `markovOp` (`def:Markov_operator`),
  and the lazy/signed/parity operators `lazyOp`, `signOp`, `evenOp`, `oddOp` (`def:Q_r_and_R_r`)
  together with the local bipartition functions `localBipFn` (`def:f_r`).

## Main definitions

- `maxCutVal`, `cutFrac`, `IsBipartiteMultigraph`
- `sdpObjective`, `IsBasicSDPFeasible`, `basicSDPOpt`
- `degWeight`, `stationaryDist`, `innerMu`, `l1NormMu`, `l2NormMu`, `lpNormMu`
- `IsProbDensity`, `densityPMF`, `pointMass`
- `markovOp`, `lazyOp`, `signOp`, `evenOp`, `oddOp`, `localBipFn`
-/

public section

namespace Papers.arxiv_2606_13583

open Finset BigOperators
open Cslib.WeightedCut

section BipartiteSimple

variable {V : Type*}

/-- A multigraph `A` is bipartite if there is a 2-coloring `f : V → Bool` such that every edge
connects vertices of opposite colors. -/
def IsBipartiteMultigraph (A : V → V → ℕ) : Prop :=
  ∃ f : V → Bool, ∀ u v, 0 < A u v → f u ≠ f v

theorem isBipartiteMultigraph_iff (A : V → V → ℕ) :
    IsBipartiteMultigraph A ↔ ∃ f : V → Bool, ∀ u v, 0 < A u v → f u ≠ f v := by
  rfl

/-- The 0-1 adjacency matrix of a `SimpleGraph`. -/
def simpleGraphAdj (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℕ :=
  if G.Adj u v then 1 else 0

theorem simpleGraphAdj_apply (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    simpleGraphAdj G u v = if G.Adj u v then 1 else 0 := by
  rfl

/-- The adjacency matrix of a `SimpleGraph` is a loopless multigraph. -/
theorem isMultigraph_simpleGraphAdj (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsMultigraph (simpleGraphAdj G) := by
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · simp only [simpleGraphAdj, G.adj_comm]
  · simp only [simpleGraphAdj, G.loopless.irrefl u, ↓reduceIte]

/-- Bipartiteness of `simpleGraphAdj G` agrees with Mathlib's `SimpleGraph.IsBipartite G`. -/
theorem isBipartiteMultigraph_simpleGraphAdj_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsBipartiteMultigraph (simpleGraphAdj G) ↔ G.IsBipartite := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v ↦ if f v then (0 : Fin 2) else 1) ?_⟩
    intro u v huv
    have hpos : 0 < simpleGraphAdj G u v := by simp [simpleGraphAdj, huv]
    have hne := hf u v hpos
    cases hfu : f u <;> cases hfv : f v <;> simp_all
  · rintro ⟨c⟩
    refine ⟨fun v ↦ decide (c v = 0), fun u v hpos ↦ ?_⟩
    have huv : G.Adj u v := by
      by_contra h
      simp [simpleGraphAdj, h] at hpos
    have hne : c u ≠ c v := c.valid huv
    have hcu : c u = 0 ∨ c u = 1 := by omega
    have hcv : c v = 0 ∨ c v = 1 := by omega
    rcases hcu with hcu | hcu <;> rcases hcv with hcv | hcv <;> simp_all

end BipartiteSimple

section MultigraphAndMaxCut

variable {V : Type*} [Fintype V]

/-- The number of undirected edges `|E| = (1 / 2) ∑_{i, j} A_{ij}` of a loopless multigraph
`A : V → V → ℕ`. -/
def edgeCount (A : V → V → ℕ) : ℕ :=
  totalDoubledWeight A / 2

/-- Twice the edge count of a loopless multigraph equals the sum of all adjacency entries. -/
theorem two_mul_edgeCount {A : V → V → ℕ} (hA : IsMultigraph A) :
    2 * edgeCount A = totalDoubledWeight A := by
  classical
  have heven : Even (totalDoubledWeight A) := by
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    have hsum : totalDoubledWeight A =
        ∑ i : Fin (Fintype.card V), ∑ j : Fin (Fintype.card V), A (e.symm i) (e.symm j) := by
      simp only [totalDoubledWeight, rowDeg]
      rw [← e.symm.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← e.symm.sum_comp]
    rw [hsum]
    have hsplit :
        ∑ i : Fin (Fintype.card V), ∑ j : Fin (Fintype.card V), A (e.symm i) (e.symm j) =
        2 * ∑ i : Fin (Fintype.card V),
          ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), A (e.symm i) (e.symm j) := by
      have h1 : ∀ i : Fin (Fintype.card V),
          ∑ j : Fin (Fintype.card V), A (e.symm i) (e.symm j) =
          (∑ j ∈ Finset.univ.filter (fun j ↦ i < j), A (e.symm i) (e.symm j)) +
          (∑ j ∈ Finset.univ.filter (fun j ↦ j < i), A (e.symm i) (e.symm j)) := by
        intro i
        have hpart : (Finset.univ : Finset (Fin (Fintype.card V))) =
            Finset.univ.filter (fun j ↦ i < j) ∪
            (Finset.univ.filter (fun j ↦ j < i) ∪ {i}) := by
          ext j
          simp only [mem_univ, mem_union, mem_filter, mem_singleton, true_and, true_iff]
          rcases lt_trichotomy i j with h | rfl | h
          · exact Or.inl h
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl h)
        have hd1 : Disjoint (Finset.univ.filter (fun j ↦ i < j))
            (Finset.univ.filter (fun j ↦ j < i) ∪ {i}) := by
          rw [disjoint_left]
          intro j hj1 hj2
          simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton] at hj1 hj2
          rcases hj2 with hj2 | rfl
          · exact lt_asymm hj1 hj2
          · exact lt_irrefl _ hj1
        have hd2 : Disjoint (Finset.univ.filter (fun j ↦ j < i)) ({i} : Finset _) := by
          rw [disjoint_singleton_right]
          simp
        calc ∑ j : Fin (Fintype.card V), A (e.symm i) (e.symm j)
            = ∑ j ∈ Finset.univ.filter (fun j ↦ i < j) ∪
                (Finset.univ.filter (fun j ↦ j < i) ∪ {i}), A (e.symm i) (e.symm j) := by
              rw [← hpart]
          _ = (∑ j ∈ Finset.univ.filter (fun j ↦ i < j), A (e.symm i) (e.symm j)) +
              (∑ j ∈ Finset.univ.filter (fun j ↦ j < i), A (e.symm i) (e.symm j)) := by
              rw [sum_union hd1, sum_union hd2, sum_singleton, hA.2, add_zero]
      simp_rw [h1, sum_add_distrib]
      have hswap :
          ∑ i : Fin (Fintype.card V),
            ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), A (e.symm i) (e.symm j) =
          ∑ i : Fin (Fintype.card V),
            ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), A (e.symm i) (e.symm j) := by
        trans ∑ i : Fin (Fintype.card V), ∑ j : Fin (Fintype.card V),
          if j < i then A (e.symm i) (e.symm j) else 0
        · simp [sum_filter]
        · rw [sum_comm]
          trans ∑ j : Fin (Fintype.card V), ∑ i : Fin (Fintype.card V),
            if j < i then A (e.symm j) (e.symm i) else 0
          · refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
            split_ifs <;> simp [hA.1]
          · simp [sum_filter]
      rw [hswap, two_mul]
    rw [hsplit]
    exact even_two_mul _
  exact Nat.mul_div_cancel' (even_iff_two_dvd.mp heven)

/-- A multigraph `A` has at least one edge iff `totalDoubledWeight A > 0`. -/
theorem edgeCount_pos_iff {A : V → V → ℕ} (hA : IsMultigraph A) :
    0 < edgeCount A ↔ 0 < totalDoubledWeight A := by
  have h := two_mul_edgeCount hA
  omega

/-- The fraction of edges of `A` cut by a bipartition `f : V → Bool` (`def:max-cut-value`). -/
noncomputable def cutFrac (A : V → V → ℕ) (f : V → Bool) : ℝ :=
  (∑ u : V, ∑ v : V, if f u ≠ f v then (A u v : ℝ) else 0) / (totalDoubledWeight A : ℝ)

/-- `cutFrac` expressed via `Cslib.WeightedCut.cutWeight`. -/
theorem cutFrac_eq_cutWeight_div [DecidableEq V] {A : V → V → ℕ} (hA : IsMultigraph A)
    (f : V → Bool) :
    cutFrac A f =
      (2 * ((cutWeight A (Finset.univ.filter fun u ↦ f u = true) : ℕ) : ℝ)) /
        (totalDoubledWeight A : ℝ) := by
  unfold cutFrac cutWeight
  congr 1
  set C := Finset.univ.filter (fun u : V ↦ f u = true)
  have hcomp : Finset.univ \ C = Finset.univ.filter (fun u : V ↦ f u = false) := by
    ext u
    simp [C]
  have hsplit : ∀ u : V, (∑ v : V, if f u ≠ f v then (A u v : ℝ) else 0) =
      if f u = true then ∑ v ∈ Finset.univ \ C, (A u v : ℝ)
      else ∑ v ∈ C, (A u v : ℝ) := by
    intro u
    cases hfu : f u
    · simp only [ne_eq, Bool.false_eq]
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ ↦ rfl
      ext v
      simp [C]
    · simp only [ne_eq, Bool.true_eq, hcomp]
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ ↦ rfl
      ext v
      simp
  simp_rw [hsplit]
  have hsum :
      (∑ u : V, if f u = true then ∑ v ∈ Finset.univ \ C, (A u v : ℝ)
        else ∑ v ∈ C, (A u v : ℝ)) =
      (∑ u ∈ C, ∑ v ∈ Finset.univ \ C, (A u v : ℝ)) +
      (∑ u ∈ Finset.univ \ C, ∑ v ∈ C, (A u v : ℝ)) := by
    rw [← Finset.sum_sdiff (subset_univ C)]
    rw [add_comm]
    congr 1
    · refine sum_congr rfl fun u hu ↦ ?_
      have hfu : f u = true := (mem_filter.mp hu).2
      simp [hfu]
    · refine sum_congr rfl fun u hu ↦ ?_
      have hu' : u ∈ Finset.univ.filter (fun u : V ↦ f u = false) := by rwa [← hcomp]
      have hfu : f u = false := (mem_filter.mp hu').2
      simp [hfu]
  rw [hsum]
  have hsymm :
      (∑ u ∈ Finset.univ \ C, ∑ v ∈ C, (A u v : ℝ)) =
      (∑ u ∈ C, ∑ v ∈ Finset.univ \ C, (A u v : ℝ)) := by
    rw [sum_comm]
    refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
    exact_mod_cast hA.1 v u
  rw [hsymm, ← two_mul]
  push_cast
  rfl

/-- `cutFrac` is nonnegative. -/
theorem cutFrac_nonneg (A : V → V → ℕ) (f : V → Bool) : 0 ≤ cutFrac A f := by
  unfold cutFrac
  refine div_nonneg (sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ ?_) (Nat.cast_nonneg _)
  split_ifs <;> positivity

/-- `cutFrac` is at most `1`. -/
theorem cutFrac_le_one (A : V → V → ℕ) (f : V → Bool) : cutFrac A f ≤ 1 := by
  unfold cutFrac
  by_cases hE : totalDoubledWeight A = 0
  · simp [hE]
  · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hE)]
    have htot : (totalDoubledWeight A : ℝ) = ∑ u : V, ∑ v : V, (A u v : ℝ) := by
      simp [totalDoubledWeight, rowDeg]
    rw [htot]
    refine sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ ?_
    split_ifs
    · exact le_rfl
    · exact Nat.cast_nonneg _

/-- `cutFrac A f = 1` iff `f` properly 2-colors all positive-weight edges of `A`. -/
theorem cutFrac_eq_one_iff {A : V → V → ℕ} (hE : 0 < totalDoubledWeight A) (f : V → Bool) :
    cutFrac A f = 1 ↔ ∀ u v, 0 < A u v → f u ≠ f v := by
  unfold cutFrac
  have hE' : (0 : ℝ) < totalDoubledWeight A := by exact_mod_cast hE
  rw [div_eq_one_iff_eq hE'.ne']
  have htot : (totalDoubledWeight A : ℝ) = ∑ u : V, ∑ v : V, (A u v : ℝ) := by
    simp [totalDoubledWeight, rowDeg]
  rw [htot]
  constructor
  · intro heq u v hpos
    by_contra hsame
    have hlt : (∑ x : V, ∑ y : V, if f x ≠ f y then (A x y : ℝ) else 0) <
        ∑ x : V, ∑ y : V, (A x y : ℝ) := by
      refine sum_lt_sum (fun x _ ↦ sum_le_sum fun y _ ↦ ?_) ⟨u, mem_univ u, ?_⟩
      · split_ifs
        · exact le_rfl
        · exact Nat.cast_nonneg _
      · refine sum_lt_sum (fun y _ ↦ ?_) ⟨v, mem_univ v, ?_⟩
        · split_ifs
          · exact le_rfl
          · exact Nat.cast_nonneg _
        · simp only [hsame, ne_eq, not_true_eq_false, ↓reduceIte]
          exact_mod_cast hpos
    linarith
  · intro hcol
    refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
    by_cases h0 : A u v = 0
    · simp [h0]
    · simp [hcol u v (Nat.pos_of_ne_zero h0)]

/-- `cutFrac A f * totalDoubledWeight A` equals the sum of weights of cut ordered pairs. -/
theorem cutFrac_mul_totalDoubledWeight {A : V → V → ℕ} (hE : 0 < totalDoubledWeight A)
    (f : V → Bool) :
    cutFrac A f * (totalDoubledWeight A : ℝ) =
      ∑ u : V, ∑ v : V, if f u ≠ f v then (A u v : ℝ) else 0 := by
  unfold cutFrac
  exact div_mul_cancel₀ _ (by exact_mod_cast hE.ne')

/-- The Max-Cut value `\mathrm{val}_{\mathrm{MC}}(G)` (`def:max-cut-value`, `eq:def_max_cut`):
the maximum fraction of edges crossing a bipartition of `V`. -/
noncomputable def maxCutVal (A : V → V → ℕ) : ℝ :=
  sSup (Set.range (cutFrac A))

/-- Every bipartition achieves cut fraction at most `maxCutVal A`. -/
theorem cutFrac_le_maxCutVal (A : V → V → ℕ) (f : V → Bool) :
    cutFrac A f ≤ maxCutVal A :=
  le_csSup ⟨1, by rintro _ ⟨g, rfl⟩; exact cutFrac_le_one A g⟩ ⟨f, rfl⟩

/-- There exists a bipartition achieving `maxCutVal A`. -/
theorem exists_cutFrac_eq_maxCutVal (A : V → V → ℕ) :
    ∃ f : V → Bool, cutFrac A f = maxCutVal A := by
  classical
  obtain ⟨f, _, hf⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (V → Bool)))
    ⟨fun _ ↦ false, mem_univ _⟩ (cutFrac A)
  refine ⟨f, le_antisymm (cutFrac_le_maxCutVal A f) ?_⟩
  refine csSup_le ⟨cutFrac A (fun _ ↦ false), fun _ ↦ false, rfl⟩ ?_
  rintro _ ⟨g, rfl⟩
  rw [← hf]
  exact Finset.le_sup' (cutFrac A) (mem_univ g)

/-- `maxCutVal A` is at most `1`. -/
theorem maxCutVal_le_one (A : V → V → ℕ) : maxCutVal A ≤ 1 := by
  refine csSup_le ⟨cutFrac A (fun _ ↦ false), fun _ ↦ false, rfl⟩ ?_
  rintro _ ⟨f, rfl⟩
  exact cutFrac_le_one A f

/-- `maxCutVal A` is nonnegative. -/
theorem maxCutVal_nonneg (A : V → V → ℕ) : 0 ≤ maxCutVal A :=
  (cutFrac_nonneg A (fun _ ↦ false)).trans (cutFrac_le_maxCutVal A _)

/-- A graph with at least one edge has `maxCutVal A = 1` iff it is bipartite. -/
theorem maxCutVal_eq_one_iff_isBipartite {A : V → V → ℕ} (hE : 0 < totalDoubledWeight A) :
    maxCutVal A = 1 ↔ IsBipartiteMultigraph A := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := exists_cutFrac_eq_maxCutVal A
    exact ⟨f, (cutFrac_eq_one_iff hE f).mp (hf.trans h)⟩
  · rintro ⟨f, hf⟩
    exact le_antisymm (maxCutVal_le_one A)
      (((cutFrac_eq_one_iff hE f).mpr hf).symm.le.trans (cutFrac_le_maxCutVal A f))

end MultigraphAndMaxCut

section BasicSDP

/-- Feasibility for `BasicSDP_A` (`eq:SDP_no_more_than_1`): `X` is positive semidefinite with
diagonal entries at most `1`. -/
structure IsBasicSDPFeasible {V : Type*} (X : Matrix V V ℝ) : Prop where
  /-- `X` is positive semidefinite. -/
  posSemidef : X.PosSemidef
  /-- Diagonal entries of `X` are at most `1`. -/
  diag_le_one : ∀ i, X i i ≤ 1

/-- The zero matrix is feasible for `BasicSDP_A`. -/
theorem isBasicSDPFeasible_zero {V : Type*} : IsBasicSDPFeasible (0 : Matrix V V ℝ) :=
  ⟨Matrix.PosSemidef.zero, fun _ ↦ by norm_num⟩

/-- Every entry of a feasible PSD matrix has absolute value at most `1`. -/
theorem abs_entry_le_one_of_isBasicSDPFeasible {V : Type*} [Finite V] {X : Matrix V V ℝ}
    (hX : IsBasicSDPFeasible X) (i j : V) : |X i j| ≤ 1 := by
  classical
  let _ := Fintype.ofFinite V
  have h1 : ∀ a b : ℝ, 0 ≤ a ^ 2 * X i i + 2 * a * b * X i j + b ^ 2 * X j j := by
    intro a b
    let v : V → ℝ := fun k ↦ (if k = i then a else 0) + (if k = j then b else 0)
    have hq : 0 ≤ star v ⬝ᵥ X.mulVec v := hX.posSemidef.dotProduct_mulVec_nonneg v
    have hsymm : X j i = X i j := by
      have := congr_fun (congr_fun hX.posSemidef.1 i) j
      simpa using this
    have hexp : star v ⬝ᵥ X.mulVec v =
        a ^ 2 * X i i + 2 * a * b * X i j + b ^ 2 * X j j := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, v]
      have hsub : ∀ k : V,
          ((if k = i then a else 0) + (if k = j then b else 0)) *
          ∑ l : V, X k l * ((if l = i then a else 0) + (if l = j then b else 0)) =
          (if k = i then a * (a * X i i + b * X i j) else 0) +
          (if k = j then b * (a * X j i + b * X j j) else 0) := by
        intro k
        have hinner : ∑ l : V, X k l * ((if l = i then a else 0) + (if l = j then b else 0)) =
            a * X k i + b * X k j := by
          simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ,
            ↓reduceIte]
          ring
        rw [hinner, add_mul]
        congr 1 <;> split_ifs with hk <;> subst_vars <;> ring
      simp_rw [hsub]
      simp only [sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, hsymm]
      ring
    linarith
  have hpos : 0 ≤ 1 + X i j ∧ 0 ≤ 1 - X i j := by
    have hp := h1 1 1
    have hm := h1 1 (-1)
    have hi := hX.diag_le_one i
    have hj := hX.diag_le_one j
    constructor <;> linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The real adjacency matrix `A ∈ ℝ^{V × V}` associated to `A : V → V → ℕ`. -/
def adjMatrix {V : Type*} (A : V → V → ℕ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ (A i j : ℝ)

theorem adjMatrix_apply {V : Type*} (A : V → V → ℕ) (i j : V) :
    adjMatrix A i j = (A i j : ℝ) := by
  rfl

variable {V : Type*} [Fintype V]

/-- The objective `\frac{1}{2} - \frac{\mathrm{tr}(AX)}{2 \cdot \mathbf{1}^T A \mathbf{1}}` of
`BasicSDP_A` (`eq:SDP_objective`). -/
noncomputable def sdpObjective (A : V → V → ℕ) (X : Matrix V V ℝ) : ℝ :=
  (1 / 2 : ℝ) - Matrix.trace (adjMatrix A * X) / (2 * (totalDoubledWeight A : ℝ))

theorem sdpObjective_eq (A : V → V → ℕ) (X : Matrix V V ℝ) :
    sdpObjective A X =
      (1 / 2 : ℝ) - Matrix.trace (adjMatrix A * X) / (2 * (totalDoubledWeight A : ℝ)) := by
  rfl

/-- The optimal value of `BasicSDP_A`, defined as the supremum of `sdpObjective A X` over all
feasible PSD matrices `X`. -/
noncomputable def basicSDPOpt (A : V → V → ℕ) : ℝ :=
  sSup { r : ℝ | ∃ X : Matrix V V ℝ, IsBasicSDPFeasible X ∧ r = sdpObjective A X }

/-- Any value strictly below `basicSDPOpt A` is strictly surpassed by some feasible matrix `X`. -/
theorem exists_feasible_of_lt_basicSDPOpt {A : V → V → ℕ} {r : ℝ} (hr : r < basicSDPOpt A) :
    ∃ X : Matrix V V ℝ, IsBasicSDPFeasible X ∧ r < sdpObjective A X := by
  have hne : { s : ℝ | ∃ X : Matrix V V ℝ, IsBasicSDPFeasible X ∧ s = sdpObjective A X }.Nonempty :=
    ⟨sdpObjective A 0, 0, isBasicSDPFeasible_zero, rfl⟩
  obtain ⟨s, ⟨X, hX, rfl⟩, hs⟩ := exists_lt_of_lt_csSup hne hr
  exact ⟨X, hX, hs⟩

/-- The objective values of `BasicSDP_A` are bounded above by `1`. -/
theorem sdpObjective_le_one {A : V → V → ℕ} {X : Matrix V V ℝ} (hX : IsBasicSDPFeasible X) :
    sdpObjective A X ≤ 1 := by
  unfold sdpObjective
  by_cases hE : totalDoubledWeight A = 0
  · simp [hE]
    norm_num
  · have hEpos : (0 : ℝ) < totalDoubledWeight A := by exact_mod_cast Nat.pos_of_ne_zero hE
    have htr : -(totalDoubledWeight A : ℝ) ≤ Matrix.trace (adjMatrix A * X) := by
      have htot : (totalDoubledWeight A : ℝ) = ∑ i : V, ∑ j : V, (A i j : ℝ) := by
        simp [totalDoubledWeight, rowDeg]
      rw [Matrix.trace, htot, ← sum_neg_distrib]
      refine sum_le_sum fun i _ ↦ ?_
      rw [Matrix.diag_apply, Matrix.mul_apply, ← sum_neg_distrib]
      refine sum_le_sum fun j _ ↦ ?_
      simp only [adjMatrix, Matrix.of_apply]
      have hle := (abs_le.mp (abs_entry_le_one_of_isBasicSDPFeasible hX j i)).1
      nlinarith [Nat.cast_nonneg (α := ℝ) (A i j)]
    have hdiv : -(1 / 2 : ℝ) ≤
        Matrix.trace (adjMatrix A * X) / (2 * (totalDoubledWeight A : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith

/-- The set of achievable `BasicSDP_A` objective values is bounded above. -/
theorem bddAbove_basicSDP (A : V → V → ℕ) :
    BddAbove { r : ℝ | ∃ X : Matrix V V ℝ, IsBasicSDPFeasible X ∧ r = sdpObjective A X } :=
  ⟨1, by rintro r ⟨X, hX, rfl⟩; exact sdpObjective_le_one hX⟩

/-- Any feasible solution to `BasicSDP_A` lower-bounds `basicSDPOpt A`. -/
theorem sdpObjective_le_basicSDPOpt (A : V → V → ℕ) {X : Matrix V V ℝ}
    (hX : IsBasicSDPFeasible X) : sdpObjective A X ≤ basicSDPOpt A :=
  le_csSup (bddAbove_basicSDP A) ⟨X, hX, rfl⟩

/-- `basicSDPOpt A` is at most `1`. -/
theorem basicSDPOpt_le_one (A : V → V → ℕ) : basicSDPOpt A ≤ 1 := by
  refine csSup_le ⟨sdpObjective A 0, 0, isBasicSDPFeasible_zero, rfl⟩ ?_
  rintro r ⟨X, hX, rfl⟩
  exact sdpObjective_le_one hX

end BasicSDP

section StationaryDistributionAndL2

variable {V : Type*} [Fintype V]

/-- The stationary probability weight `\mu(\{i\}) = \deg_G(i) / (2|E|)`
(`def:stationary_distribution`). -/
noncomputable def degWeight (A : V → V → ℕ) (i : V) : ℝ :=
  (rowDeg A i : ℝ) / (totalDoubledWeight A : ℝ)

/-- `degWeight` is nonnegative. -/
theorem degWeight_nonneg (A : V → V → ℕ) (i : V) : 0 ≤ degWeight A i := by
  unfold degWeight
  positivity

/-- When the graph has at least one edge, `degWeight A i > 0` iff vertex `i` is non-isolated. -/
theorem degWeight_pos_iff {A : V → V → ℕ} (hE : 0 < totalDoubledWeight A) (i : V) :
    0 < degWeight A i ↔ 0 < rowDeg A i := by
  unfold degWeight
  have hE' : (0 : ℝ) < totalDoubledWeight A := by exact_mod_cast hE
  rw [div_pos_iff_of_pos_right hE']
  exact Nat.cast_pos

/-- The stationary weights sum to `1` when the graph has at least one edge. -/
theorem sum_degWeight {A : V → V → ℕ} (hE : 0 < totalDoubledWeight A) :
    ∑ i : V, degWeight A i = 1 := by
  unfold degWeight
  rw [← sum_div]
  have hsum : (∑ i : V, (rowDeg A i : ℝ)) = totalDoubledWeight A := by
    simp [totalDoubledWeight]
  rw [hsum, div_self (by exact_mod_cast hE.ne')]

/-- The degree-proportional stationary distribution `\mu` as a `PMF V`
(`def:stationary_distribution`). -/
noncomputable def stationaryDist (A : V → V → ℕ) (hE : 0 < totalDoubledWeight A) : PMF V :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (degWeight A i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ degWeight_nonneg A i), sum_degWeight hE,
      ENNReal.ofReal_one])

/-- Pointwise mass of `stationaryDist`. -/
theorem stationaryDist_apply (A : V → V → ℕ) (hE : 0 < totalDoubledWeight A) (i : V) :
    stationaryDist A hE i = ENNReal.ofReal (degWeight A i) := by
  rfl

/-- Real mass of `stationaryDist`. -/
theorem stationaryDist_toReal (A : V → V → ℕ) (hE : 0 < totalDoubledWeight A) (i : V) :
    (stationaryDist A hE i).toReal = degWeight A i := by
  rw [stationaryDist_apply, ENNReal.toReal_ofReal (degWeight_nonneg A i)]

/-- Support of `stationaryDist` consists of the non-isolated vertices. -/
theorem mem_support_stationaryDist_iff {A : V → V → ℕ} (hE : 0 < totalDoubledWeight A) (i : V) :
    i ∈ (stationaryDist A hE).support ↔ 0 < rowDeg A i := by
  rw [PMF.mem_support_iff, stationaryDist_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le,
    degWeight_pos_iff hE]

/-- The inner product `\langle f, g \rangle = \mathbb{E}_{i \sim \mu}[f(i) g(i)]` on `L^2(\mu)`
(`def:inner_product_space`). -/
noncomputable def innerMu (A : V → V → ℕ) (f g : V → ℝ) : ℝ :=
  ∑ i : V, degWeight A i * (f i * g i)

/-- The `L^1(\mu)` norm `\|f\|_1 = \mathbb{E}_{i \sim \mu}[|f(i)|]` (`def:inner_product_space`). -/
noncomputable def l1NormMu (A : V → V → ℕ) (f : V → ℝ) : ℝ :=
  ∑ i : V, degWeight A i * |f i|

/-- The `L^2(\mu)` norm `\|f\|_2 = (\mathbb{E}_{i \sim \mu}[f(i)^2])^{1/2}`
(`def:inner_product_space`). -/
noncomputable def l2NormMu (A : V → V → ℕ) (f : V → ℝ) : ℝ :=
  Real.sqrt (innerMu A f f)

/-- The general `L^p(\mu)` norm `\|f\|_p = (\mathbb{E}_{i \sim \mu}[|f(i)|^p])^{1/p}`
(`def:inner_product_space`). -/
noncomputable def lpNormMu (A : V → V → ℕ) (p : ℝ) (f : V → ℝ) : ℝ :=
  (∑ i : V, degWeight A i * |f i| ^ p) ^ (1 / p)

theorem innerMu_eq_sum (A : V → V → ℕ) (f g : V → ℝ) :
    innerMu A f g = ∑ i : V, degWeight A i * (f i * g i) := by
  rfl

theorem l1NormMu_eq_sum (A : V → V → ℕ) (f : V → ℝ) :
    l1NormMu A f = ∑ i : V, degWeight A i * |f i| := by
  rfl

theorem l2NormMu_eq_sqrt (A : V → V → ℕ) (f : V → ℝ) :
    l2NormMu A f = Real.sqrt (innerMu A f f) := by
  rfl

theorem degWeight_eq (A : V → V → ℕ) (i : V) :
    degWeight A i = (rowDeg A i : ℝ) / (totalDoubledWeight A : ℝ) := by
  rfl

/-- `lpNormMu` at `p = 1` agrees with `l1NormMu`. -/
theorem lpNormMu_one (A : V → V → ℕ) (f : V → ℝ) : lpNormMu A 1 f = l1NormMu A f := by
  simp [lpNormMu, l1NormMu]

/-- `lpNormMu` at `p = 2` agrees with `l2NormMu`. -/
theorem lpNormMu_two (A : V → V → ℕ) (f : V → ℝ) : lpNormMu A 2 f = l2NormMu A f := by
  unfold lpNormMu l2NormMu innerMu
  rw [Real.sqrt_eq_rpow]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Real.rpow_two, sq_abs, sq]

theorem innerMu_comm (A : V → V → ℕ) (f g : V → ℝ) : innerMu A f g = innerMu A g f :=
  sum_congr rfl fun i _ ↦ by ring

theorem innerMu_add_left (A : V → V → ℕ) (f₁ f₂ g : V → ℝ) :
    innerMu A (f₁ + f₂) g = innerMu A f₁ g + innerMu A f₂ g := by
  simp only [innerMu, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ by ring

theorem innerMu_add_right (A : V → V → ℕ) (f g₁ g₂ : V → ℝ) :
    innerMu A f (g₁ + g₂) = innerMu A f g₁ + innerMu A f g₂ := by
  rw [innerMu_comm, innerMu_add_left, innerMu_comm A g₁, innerMu_comm A g₂]

theorem innerMu_sub_left (A : V → V → ℕ) (f₁ f₂ g : V → ℝ) :
    innerMu A (f₁ - f₂) g = innerMu A f₁ g - innerMu A f₂ g := by
  simp only [innerMu, Pi.sub_apply, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ by ring

theorem innerMu_sub_right (A : V → V → ℕ) (f g₁ g₂ : V → ℝ) :
    innerMu A f (g₁ - g₂) = innerMu A f g₁ - innerMu A f g₂ := by
  rw [innerMu_comm, innerMu_sub_left, innerMu_comm A g₁, innerMu_comm A g₂]

theorem innerMu_smul_left (A : V → V → ℕ) (c : ℝ) (f g : V → ℝ) :
    innerMu A (c • f) g = c * innerMu A f g := by
  simp only [innerMu, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun i _ ↦ by ring

theorem innerMu_smul_right (A : V → V → ℕ) (c : ℝ) (f g : V → ℝ) :
    innerMu A f (c • g) = c * innerMu A f g := by
  rw [innerMu_comm, innerMu_smul_left, innerMu_comm]

theorem innerMu_self_nonneg (A : V → V → ℕ) (f : V → ℝ) : 0 ≤ innerMu A f f :=
  sum_nonneg fun i _ ↦ mul_nonneg (degWeight_nonneg A i) (mul_self_nonneg (f i))

theorem sq_l2NormMu (A : V → V → ℕ) (f : V → ℝ) : l2NormMu A f ^ 2 = innerMu A f f :=
  Real.sq_sqrt (innerMu_self_nonneg A f)

theorem l2NormMu_nonneg (A : V → V → ℕ) (f : V → ℝ) : 0 ≤ l2NormMu A f :=
  Real.sqrt_nonneg _

/-- Cauchy–Schwarz inequality in `L^2(\mu)`. -/
theorem innerMu_sq_le (A : V → V → ℕ) (f g : V → ℝ) :
    innerMu A f g ^ 2 ≤ innerMu A f f * innerMu A g g := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
    (fun i ↦ Real.sqrt (degWeight A i) * f i) (fun i ↦ Real.sqrt (degWeight A i) * g i)
  have hL : (∑ i : V, (Real.sqrt (degWeight A i) * f i) * (Real.sqrt (degWeight A i) * g i)) =
      innerMu A f g := by
    refine sum_congr rfl fun i _ ↦ ?_
    have hsq : Real.sqrt (degWeight A i) * Real.sqrt (degWeight A i) = degWeight A i :=
      Real.mul_self_sqrt (degWeight_nonneg A i)
    calc (Real.sqrt (degWeight A i) * f i) * (Real.sqrt (degWeight A i) * g i)
        = (Real.sqrt (degWeight A i) * Real.sqrt (degWeight A i)) * (f i * g i) := by ring
      _ = degWeight A i * (f i * g i) := by rw [hsq]
  have hR1 : (∑ i : V, (Real.sqrt (degWeight A i) * f i) ^ 2) = innerMu A f f := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (degWeight_nonneg A i), sq]
  have hR2 : (∑ i : V, (Real.sqrt (degWeight A i) * g i) ^ 2) = innerMu A g g := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (degWeight_nonneg A i), sq]
  rwa [hL, hR1, hR2] at hcs

/-- Cauchy–Schwarz in `L^2(\mu)` in absolute-value form. -/
theorem abs_innerMu_le (A : V → V → ℕ) (f g : V → ℝ) :
    |innerMu A f g| ≤ l2NormMu A f * l2NormMu A g := by
  rw [← Real.sqrt_sq_eq_abs, l2NormMu, l2NormMu, ← Real.sqrt_mul (innerMu_self_nonneg A f)]
  exact Real.sqrt_le_sqrt (innerMu_sq_le A f g)

theorem innerMu_le_mul_l2NormMu (A : V → V → ℕ) (f g : V → ℝ) :
    innerMu A f g ≤ l2NormMu A f * l2NormMu A g :=
  (le_abs_self _).trans (abs_innerMu_le A f g)

theorem l1NormMu_nonneg (A : V → V → ℕ) (f : V → ℝ) : 0 ≤ l1NormMu A f :=
  sum_nonneg fun i _ ↦ mul_nonneg (degWeight_nonneg A i) (abs_nonneg _)

theorem l1NormMu_eq_sum_of_nonneg {A : V → V → ℕ} {f : V → ℝ} (hf : ∀ i, 0 ≤ f i) :
    l1NormMu A f = ∑ i : V, degWeight A i * f i :=
  sum_congr rfl fun i _ ↦ by rw [abs_of_nonneg (hf i)]

theorem l1NormMu_add_le (A : V → V → ℕ) (f g : V → ℝ) :
    l1NormMu A (f + g) ≤ l1NormMu A f + l1NormMu A g := by
  simp only [l1NormMu, Pi.add_apply, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le (f i) (g i)) (degWeight_nonneg A i)

theorem l1NormMu_smul (A : V → V → ℕ) (c : ℝ) (f : V → ℝ) :
    l1NormMu A (c • f) = |c| * l1NormMu A f := by
  simp only [l1NormMu, Pi.smul_apply, smul_eq_mul, abs_mul, mul_sum]
  refine sum_congr rfl fun i _ ↦ by ring

theorem l1NormMu_sub_comm (A : V → V → ℕ) (f g : V → ℝ) :
    l1NormMu A (f - g) = l1NormMu A (g - f) :=
  sum_congr rfl fun i _ ↦ by simp only [Pi.sub_apply, abs_sub_comm]

theorem l1NormMu_sum_le {ι : Type*} (A : V → V → ℕ) (s : Finset ι) (f : ι → V → ℝ) :
    l1NormMu A (∑ k ∈ s, f k) ≤ ∑ k ∈ s, l1NormMu A (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1NormMu]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (l1NormMu_add_le A _ _).trans (add_le_add_right ih _)

/-- A probability density function with respect to `\mu` (Section 2.3): a nonnegative function
with `L^1(\mu)` norm equal to `1`. -/
structure IsProbDensity (A : V → V → ℕ) (f : V → ℝ) : Prop where
  /-- Nonnegativity at every vertex. -/
  nonneg : ∀ i, 0 ≤ f i
  /-- Unit `L^1(\mu)` norm. -/
  l1Norm_eq_one : l1NormMu A f = 1

/-- The probability distribution `f \, d\mu` associated to a probability density `f`. -/
noncomputable def densityPMF (A : V → V → ℕ) (f : V → ℝ) (hf : IsProbDensity A f) : PMF V :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (f i * degWeight A i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (hf.nonneg i) (degWeight_nonneg A i))]
    have hsum : ∑ i : V, f i * degWeight A i = 1 := by
      simpa only [mul_comm, l1NormMu_eq_sum_of_nonneg hf.nonneg] using hf.l1Norm_eq_one
    rw [hsum, ENNReal.ofReal_one])

theorem densityPMF_apply (A : V → V → ℕ) (f : V → ℝ) (hf : IsProbDensity A f) (i : V) :
    densityPMF A f hf i = ENNReal.ofReal (f i * degWeight A i) := by
  rfl

theorem densityPMF_toReal (A : V → V → ℕ) (f : V → ℝ) (hf : IsProbDensity A f) (i : V) :
    (densityPMF A f hf i).toReal = f i * degWeight A i := by
  rw [densityPMF_apply, ENNReal.toReal_ofReal (mul_nonneg (hf.nonneg i) (degWeight_nonneg A i))]

/-- The point-mass probability density `\delta_v` at a non-isolated vertex `v` (`def:point_mass`),
extended by `0` on isolated vertices. -/
noncomputable def pointMass [DecidableEq V] (A : V → V → ℕ) (v u : V) : ℝ :=
  if u = v ∧ 0 < rowDeg A v then (degWeight A v)⁻¹ else 0

theorem pointMass_nonneg [DecidableEq V] (A : V → V → ℕ) (v u : V) :
    0 ≤ pointMass A v u := by
  unfold pointMass
  split_ifs
  · exact inv_nonneg.mpr (degWeight_nonneg A v)
  · exact le_rfl

theorem pointMass_self [DecidableEq V] {A : V → V → ℕ} {v : V} (hv : 0 < rowDeg A v) :
    pointMass A v v = (degWeight A v)⁻¹ := by
  simp [pointMass, hv]

theorem pointMass_ne [DecidableEq V] (A : V → V → ℕ) {v u : V} (h : u ≠ v) :
    pointMass A v u = 0 := by
  simp [pointMass, h]

/-- For a non-isolated vertex `v`, `\delta_v` is a probability density function with respect to
`\mu`. -/
theorem isProbDensity_pointMass [DecidableEq V] {A : V → V → ℕ} (hE : 0 < totalDoubledWeight A)
    {v : V} (hv : 0 < rowDeg A v) : IsProbDensity A (pointMass A v) := by
  refine ⟨pointMass_nonneg A v, ?_⟩
  rw [l1NormMu_eq_sum_of_nonneg (pointMass_nonneg A v)]
  have hsingle : ∀ i : V, degWeight A i * pointMass A v i = if i = v then 1 else 0 := by
    intro i
    by_cases hi : i = v
    · subst hi
      simp only [↓reduceIte, pointMass_self hv]
      exact mul_inv_cancel₀ ((degWeight_pos_iff hE i).mpr hv).ne'
    · simp [hi, pointMass_ne A hi]
  simp [hsingle]

/-- `\delta_v \, d\mu` is the Dirac point mass `PMF.pure v`. -/
theorem densityPMF_pointMass [DecidableEq V] {A : V → V → ℕ} (hE : 0 < totalDoubledWeight A)
    {v : V} (hv : 0 < rowDeg A v) :
    densityPMF A (pointMass A v) (isProbDensity_pointMass hE hv) = PMF.pure v := by
  ext u
  rw [densityPMF_apply, PMF.pure_apply]
  by_cases hu : u = v
  · subst hu
    simp only [↓reduceIte, pointMass_self hv]
    rw [inv_mul_cancel₀ ((degWeight_pos_iff hE u).mpr hv).ne', ENNReal.ofReal_one]
  · simp [hu, pointMass_ne A hu]

end StationaryDistributionAndL2

section RandomWalkOperators

variable {V : Type*} [Fintype V]

/-- The simple-random-walk Markov operator `P : L^2(\mu) → L^2(\mu)` (`def:Markov_operator`):
`(Pf)(i) = (∑_j A_{ij} f(j)) / (∑_j A_{ij})`. -/
noncomputable def markovOp (A : V → V → ℕ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun f i := (∑ j : V, (A i j : ℝ) * f j) / (rowDeg A i : ℝ)
  map_add' f g := by
    ext i
    simp only [Pi.add_apply, mul_add, sum_add_distrib, add_div]
  map_smul' c f := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hmul : ∑ j : V, (A i j : ℝ) * (c * f j) = c * ∑ j : V, (A i j : ℝ) * f j := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ ↦ by ring
    rw [hmul, mul_div_assoc]

/-- Formula for applying `markovOp A` pointwise (`def:Markov_operator`). -/
theorem markovOp_apply (A : V → V → ℕ) (f : V → ℝ) (i : V) :
    markovOp A f i = (∑ j : V, (A i j : ℝ) * f j) / (rowDeg A i : ℝ) := by
  rfl

/-- `P` preserves pointwise nonnegativity. -/
theorem markovOp_nonneg (A : V → V → ℕ) {f : V → ℝ} (hf : ∀ i, 0 ≤ f i) (i : V) :
    0 ≤ markovOp A f i :=
  div_nonneg (sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hf j)) (Nat.cast_nonneg _)

/-- `P` is pointwise monotone. -/
theorem markovOp_mono (A : V → V → ℕ) {f g : V → ℝ} (hfg : ∀ i, f i ≤ g i) (i : V) :
    markovOp A f i ≤ markovOp A g i :=
  div_le_div_of_nonneg_right
    (sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hfg j) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

/-- `P` is self-adjoint with respect to `innerMu A`. -/
theorem markovOp_selfAdjoint {A : V → V → ℕ} (hA : IsMultigraph A) (f g : V → ℝ) :
    innerMu A (markovOp A f) g = innerMu A f (markovOp A g) := by
  have hlhs : innerMu A (markovOp A f) g =
      (∑ i : V, ∑ j : V, (A i j : ℝ) * f j * g i) / (totalDoubledWeight A : ℝ) := by
    unfold innerMu degWeight
    rw [sum_div]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hd : rowDeg A i = 0
    · have hzero : ∀ j, A i j = 0 := fun j ↦
        Nat.eq_zero_of_le_zero (hd ▸ entry_le_rowDeg A i j)
      simp [hd, hzero]
    · have hd' : (rowDeg A i : ℝ) ≠ 0 := by exact_mod_cast hd
      rw [markovOp_apply]
      have hnum : (∑ j : V, (A i j : ℝ) * f j) * g i =
          ∑ j : V, (A i j : ℝ) * f j * g i := sum_mul ..
      rw [← hnum]
      field_simp [hd']
  have hrhs : innerMu A f (markovOp A g) =
      (∑ i : V, ∑ j : V, (A i j : ℝ) * f i * g j) / (totalDoubledWeight A : ℝ) := by
    unfold innerMu degWeight
    rw [sum_div]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hd : rowDeg A i = 0
    · have hzero : ∀ j, A i j = 0 := fun j ↦
        Nat.eq_zero_of_le_zero (hd ▸ entry_le_rowDeg A i j)
      simp [hd, hzero]
    · have hd' : (rowDeg A i : ℝ) ≠ 0 := by exact_mod_cast hd
      rw [markovOp_apply]
      have hnum : f i * (∑ j : V, (A i j : ℝ) * g j) =
          ∑ j : V, (A i j : ℝ) * f i * g j := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ ↦ by ring
      rw [← hnum]
      field_simp [hd']
  rw [hlhs, hrhs]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  have hsymm : (A j i : ℝ) = (A i j : ℝ) := by exact_mod_cast hA.1 j i
  rw [hsymm]

/-- `P` preserves expectation under `\mu`: `\mathbb{E}_{i \sim \mu}[Pf(i)] = \mathbb{E}_\mu[f]`. -/
theorem sum_degWeight_mul_markovOp {A : V → V → ℕ} (hA : IsMultigraph A) (f : V → ℝ) :
    ∑ i : V, degWeight A i * markovOp A f i = ∑ i : V, degWeight A i * f i := by
  have h1 : ∀ i : V, degWeight A i * markovOp A f i =
      (∑ j : V, (A i j : ℝ) * f j) / (totalDoubledWeight A : ℝ) := by
    intro i
    by_cases hd : rowDeg A i = 0
    · have hzero : ∀ j, A i j = 0 := fun j ↦
        Nat.eq_zero_of_le_zero (hd ▸ entry_le_rowDeg A i j)
      simp [degWeight, hd, hzero]
    · have hd' : (rowDeg A i : ℝ) ≠ 0 := by exact_mod_cast hd
      rw [degWeight, markovOp_apply]
      field_simp [hd']
  simp_rw [h1, ← sum_div]
  rw [sum_comm]
  have h2 : ∑ j : V, ∑ i : V, (A i j : ℝ) * f j = ∑ j : V, (rowDeg A j : ℝ) * f j := by
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← sum_mul]
    congr 1
    simp only [rowDeg, Nat.cast_sum]
    exact sum_congr rfl fun i _ ↦ by exact_mod_cast hA.1 i j
  rw [h2, sum_div]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [degWeight, div_mul_eq_mul_div]

/-- `P` contracts the `L^1(\mu)` norm. -/
theorem l1NormMu_markovOp_le {A : V → V → ℕ} (hA : IsMultigraph A) (f : V → ℝ) :
    l1NormMu A (markovOp A f) ≤ l1NormMu A f := by
  have hpt : ∀ i, |markovOp A f i| ≤ markovOp A (fun j ↦ |f j|) i := by
    intro i
    rw [markovOp_apply, markovOp_apply, abs_div]
    have hdeg : |(rowDeg A i : ℝ)| = (rowDeg A i : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    rw [hdeg]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    calc |∑ j : V, (A i j : ℝ) * f j|
        ≤ ∑ j : V, |(A i j : ℝ) * f j| := abs_sum_le_sum_abs _ _
      _ = ∑ j : V, (A i j : ℝ) * |f j| := sum_congr rfl fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  calc l1NormMu A (markovOp A f)
      ≤ ∑ i : V, degWeight A i * markovOp A (fun j ↦ |f j|) i :=
        sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hpt i) (degWeight_nonneg A i)
    _ = l1NormMu A f := sum_degWeight_mul_markovOp hA (fun j ↦ |f j|)

/-- `P` preserves the `L^1(\mu)` norm of nonnegative functions. -/
theorem l1NormMu_markovOp_eq_of_nonneg {A : V → V → ℕ} (hA : IsMultigraph A) {f : V → ℝ}
    (hf : ∀ i, 0 ≤ f i) : l1NormMu A (markovOp A f) = l1NormMu A f := by
  rw [l1NormMu_eq_sum_of_nonneg (markovOp_nonneg A hf), l1NormMu_eq_sum_of_nonneg hf]
  exact sum_degWeight_mul_markovOp hA f

/-- Pointwise Jensen/Cauchy–Schwarz bound `(Pf)(i)^2 ≤ P(f^2)(i)`. -/
theorem sq_markovOp_le (A : V → V → ℕ) (f : V → ℝ) (i : V) :
    markovOp A f i ^ 2 ≤ markovOp A (fun j ↦ f j ^ 2) i := by
  by_cases hd : rowDeg A i = 0
  · simp [markovOp_apply, hd]
  · have hd' : (0 : ℝ) < rowDeg A i := by exact_mod_cast Nat.pos_of_ne_zero hd
    rw [markovOp_apply, markovOp_apply, div_pow, div_le_div_iff₀ (sq_pos_of_pos hd') hd']
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
      (fun j ↦ Real.sqrt (A i j : ℝ)) (fun j ↦ Real.sqrt (A i j : ℝ) * f j)
    have h1 : (∑ j : V, Real.sqrt (A i j : ℝ) * (Real.sqrt (A i j : ℝ) * f j)) =
        ∑ j : V, (A i j : ℝ) * f j := by
      refine sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    have h2 : (∑ j : V, Real.sqrt (A i j : ℝ) ^ 2) = (rowDeg A i : ℝ) := by
      simp only [rowDeg, Nat.cast_sum]
      exact sum_congr rfl fun j _ ↦ Real.sq_sqrt (Nat.cast_nonneg _)
    have h3 : (∑ j : V, (Real.sqrt (A i j : ℝ) * f j) ^ 2) = ∑ j : V, (A i j : ℝ) * f j ^ 2 := by
      refine sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [h1, h2, h3] at hcs
    nlinarith

/-- `P` contracts the `L^2(\mu)` norm. -/
theorem l2NormMu_markovOp_le {A : V → V → ℕ} (hA : IsMultigraph A) (f : V → ℝ) :
    l2NormMu A (markovOp A f) ≤ l2NormMu A f := by
  unfold l2NormMu
  refine Real.sqrt_le_sqrt ?_
  calc innerMu A (markovOp A f) (markovOp A f)
      = ∑ i : V, degWeight A i * (markovOp A f i) ^ 2 :=
        sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i : V, degWeight A i * markovOp A (fun j ↦ f j ^ 2) i :=
        sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (sq_markovOp_le A f i) (degWeight_nonneg A i)
    _ = ∑ i : V, degWeight A i * f i ^ 2 := sum_degWeight_mul_markovOp hA (fun j ↦ f j ^ 2)
    _ = innerMu A f f := sum_congr rfl fun i _ ↦ by ring

/-- Pointwise bound `P (√g) i ≤ √(P g i)` for nonnegative `g` (`eq:P_rootg_root_Pg`). -/
theorem markovOp_sqrt_le (A : V → V → ℕ) {g : V → ℝ} (hg : ∀ i, 0 ≤ g i) (i : V) :
    markovOp A (fun j ↦ Real.sqrt (g j)) i ≤ Real.sqrt (markovOp A g i) := by
  have hsq := sq_markovOp_le A (fun j ↦ Real.sqrt (g j)) i
  have hfun : (fun j ↦ Real.sqrt (g j) ^ 2) = g := funext fun j ↦ Real.sq_sqrt (hg j)
  rw [hfun] at hsq
  exact Real.le_sqrt_of_sq_le hsq

/-- `P^k` preserves nonnegativity. -/
theorem markovOp_pow_nonneg (A : V → V → ℕ) {f : V → ℝ} (hf : ∀ i, 0 ≤ f i) (k : ℕ) (i : V) :
    0 ≤ (markovOp A ^ k) f i := by
  induction k generalizing i with
  | zero => exact hf i
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact markovOp_nonneg A ih i

/-- `P^k` preserves `L^1(\mu)` norm of nonnegative functions. -/
theorem l1NormMu_markovOp_pow_eq {A : V → V → ℕ} (hA : IsMultigraph A) {f : V → ℝ}
    (hf : ∀ i, 0 ≤ f i) (k : ℕ) : l1NormMu A ((markovOp A ^ k) f) = l1NormMu A f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp,
      l1NormMu_markovOp_eq_of_nonneg hA (markovOp_pow_nonneg A hf k), ih]

/-- `P^k` preserves probability density functions. -/
theorem isProbDensity_markovOp_pow {A : V → V → ℕ} (hA : IsMultigraph A) {f : V → ℝ}
    (hf : IsProbDensity A f) (k : ℕ) : IsProbDensity A ((markovOp A ^ k) f) :=
  ⟨markovOp_pow_nonneg A hf.nonneg k,
    (l1NormMu_markovOp_pow_eq hA hf.nonneg k).trans hf.l1Norm_eq_one⟩

/-- `P f` is bounded above by `1` whenever `f ≤ 1`. -/
theorem markovOp_le_one (A : V → V → ℕ) {f : V → ℝ} (hf : ∀ i, f i ≤ 1) (i : V) :
    markovOp A f i ≤ 1 := by
  by_cases hd : rowDeg A i = 0
  · simp [markovOp_apply, hd]
  · rw [markovOp_apply, div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hd)]
    calc ∑ j : V, (A i j : ℝ) * f j
        ≤ ∑ j : V, (A i j : ℝ) * 1 :=
          sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hf j) (Nat.cast_nonneg _)
      _ = (rowDeg A i : ℝ) := by simp [rowDeg]

/-- The lazy random walk operator `W = \frac{1}{2}(I + P)` (`def:Q_r_and_R_r`). -/
noncomputable def lazyOp (A : V → V → ℕ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
  (1 / 2 : ℝ) • (LinearMap.id + markovOp A)

/-- The signed operator `S = \frac{1}{2}(I - P)` (`def:Q_r_and_R_r`). -/
noncomputable def signOp (A : V → V → ℕ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
  (1 / 2 : ℝ) • (LinearMap.id - markovOp A)

/-- The even-step operator `Q_r = W^r + S^r` (`def:Q_r_and_R_r`). -/
noncomputable def evenOp (A : V → V → ℕ) (r : ℕ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
  lazyOp A ^ r + signOp A ^ r

/-- The odd-step operator `R_r = W^r - S^r` (`def:Q_r_and_R_r`). -/
noncomputable def oddOp (A : V → V → ℕ) (r : ℕ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
  lazyOp A ^ r - signOp A ^ r

/-- The local bipartition function `f_v^{(r)} = \sqrt{\frac{1}{2} Q_r \delta_v} -
\sqrt{\frac{1}{2} R_r \delta_v}` (`def:f_r`). -/
noncomputable def localBipFn [DecidableEq V] (A : V → V → ℕ) (r : ℕ) (v : V) : V → ℝ :=
  fun i ↦ Real.sqrt ((1 / 2 : ℝ) * evenOp A r (pointMass A v) i) -
    Real.sqrt ((1 / 2 : ℝ) * oddOp A r (pointMass A v) i)

theorem localBipFn_apply [DecidableEq V] (A : V → V → ℕ) (r : ℕ) (v i : V) :
    localBipFn A r v i =
      Real.sqrt ((1 / 2 : ℝ) * evenOp A r (pointMass A v) i) -
      Real.sqrt ((1 / 2 : ℝ) * oddOp A r (pointMass A v) i) := by
  rfl

theorem lazyOp_apply (A : V → V → ℕ) (f : V → ℝ) (i : V) :
    lazyOp A f i = (1 / 2 : ℝ) * (f i + markovOp A f i) := by
  rfl

theorem signOp_apply (A : V → V → ℕ) (f : V → ℝ) (i : V) :
    signOp A f i = (1 / 2 : ℝ) * (f i - markovOp A f i) := by
  rfl

theorem evenOp_add_oddOp (A : V → V → ℕ) (r : ℕ) (f : V → ℝ) :
    (1 / 2 : ℝ) • evenOp A r f + (1 / 2 : ℝ) • oddOp A r f = (lazyOp A ^ r) f := by
  ext i
  simp only [evenOp, oddOp, LinearMap.add_apply, LinearMap.sub_apply, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem evenOp_sub_oddOp (A : V → V → ℕ) (r : ℕ) (f : V → ℝ) :
    evenOp A r f - oddOp A r f = (2 : ℝ) • (signOp A ^ r) f := by
  ext i
  simp only [evenOp, oddOp, LinearMap.add_apply, LinearMap.sub_apply, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- `S` contracts the `L^1(\mu)` norm. -/
theorem l1NormMu_signOp_le {A : V → V → ℕ} (hA : IsMultigraph A) (f : V → ℝ) :
    l1NormMu A (signOp A f) ≤ l1NormMu A f := by
  have h1 : signOp A f = (1 / 2 : ℝ) • f + (-(1 / 2 : ℝ)) • markovOp A f := by
    ext i
    simp only [signOp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h1]
  calc l1NormMu A ((1 / 2 : ℝ) • f + (-(1 / 2 : ℝ)) • markovOp A f)
      ≤ l1NormMu A ((1 / 2 : ℝ) • f) + l1NormMu A ((-(1 / 2 : ℝ)) • markovOp A f) :=
        l1NormMu_add_le A _ _
    _ = (1 / 2 : ℝ) * l1NormMu A f + (1 / 2 : ℝ) * l1NormMu A (markovOp A f) := by
        rw [l1NormMu_smul, l1NormMu_smul]
        norm_num
    _ ≤ (1 / 2 : ℝ) * l1NormMu A f + (1 / 2 : ℝ) * l1NormMu A f := by
        gcongr
        exact l1NormMu_markovOp_le hA f
    _ = l1NormMu A f := by ring

/-- `S^k` contracts the `L^1(\mu)` norm. -/
theorem l1NormMu_signOp_pow_le {A : V → V → ℕ} (hA : IsMultigraph A) (k : ℕ) (f : V → ℝ) :
    l1NormMu A ((signOp A ^ k) f) ≤ l1NormMu A f := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (l1NormMu_signOp_le hA _).trans ih

/-- `‖Q_r f - R_r f‖₁` is antitone in `r`. -/
theorem l1NormMu_evenOp_sub_oddOp_antitone {A : V → V → ℕ} (hA : IsMultigraph A) {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) (f : V → ℝ) :
    l1NormMu A (evenOp A r₂ f - oddOp A r₂ f) ≤ l1NormMu A (evenOp A r₁ f - oddOp A r₁ f) := by
  rw [evenOp_sub_oddOp, evenOp_sub_oddOp, l1NormMu_smul, l1NormMu_smul]
  gcongr
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [add_comm, pow_add, mul_apply_eq_comp]
  exact l1NormMu_signOp_pow_le hA d _

/-- `‖Q_r f - R_r f‖₁ ≤ 2 ‖f‖₁`. -/
theorem l1NormMu_evenOp_sub_oddOp_le {A : V → V → ℕ} (hA : IsMultigraph A) (r : ℕ) (f : V → ℝ) :
    l1NormMu A (evenOp A r f - oddOp A r f) ≤ 2 * l1NormMu A f := by
  rw [evenOp_sub_oddOp, l1NormMu_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  gcongr
  exact l1NormMu_signOp_pow_le hA r f

/-- Binomial expansion of `W^r` as a linear combination of powers of `P`. -/
theorem lazyOp_pow_eq_sum (A : V → V → ℕ) (r : ℕ) :
    lazyOp A ^ r = ∑ j ∈ range (r + 1),
      ((Nat.choose r j : ℝ) / (2 : ℝ) ^ r) • (markovOp A ^ j) := by
  have hcomm : Commute ((1 / 2 : ℝ) • markovOp A) ((1 / 2 : ℝ) • (1 : (V → ℝ) →ₗ[ℝ] (V → ℝ))) :=
    Commute.smul_right (Commute.smul_left (Commute.one_right _) _) _
  have hW : lazyOp A = (1 / 2 : ℝ) • markovOp A +
      (1 / 2 : ℝ) • (1 : (V → ℝ) →ₗ[ℝ] (V → ℝ)) := by
    ext f i
    simp only [lazyOp_apply, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hW, hcomm.add_pow]
  refine sum_congr rfl fun j hj ↦ ?_
  have hle : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [smul_pow, smul_pow, one_pow, Algebra.mul_smul_comm, mul_one,
    smul_smul, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  calc (Nat.choose r j : ℝ) * ((1 / 2 : ℝ) ^ (r - j) * (1 / 2 : ℝ) ^ j)
      = (Nat.choose r j : ℝ) * (1 / 2 : ℝ) ^ r := by
        rw [← pow_add, Nat.sub_add_cancel hle]
    _ = (Nat.choose r j : ℝ) / (2 : ℝ) ^ r := by
        rw [one_div, inv_pow, div_eq_mul_inv]

/-- Binomial expansion of `S^r` as a signed linear combination of powers of `P`. -/
theorem signOp_pow_eq_sum (A : V → V → ℕ) (r : ℕ) :
    signOp A ^ r = ∑ j ∈ range (r + 1),
      (((-1 : ℝ) ^ j * (Nat.choose r j : ℝ)) / (2 : ℝ) ^ r) • (markovOp A ^ j) := by
  have hcomm : Commute ((-(1 / 2 : ℝ)) • markovOp A)
      ((1 / 2 : ℝ) • (1 : (V → ℝ) →ₗ[ℝ] (V → ℝ))) :=
    Commute.smul_right (Commute.smul_left (Commute.one_right _) _) _
  have hS : signOp A = (-(1 / 2 : ℝ)) • markovOp A +
      (1 / 2 : ℝ) • (1 : (V → ℝ) →ₗ[ℝ] (V → ℝ)) := by
    ext f i
    simp only [signOp_apply, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hS, hcomm.add_pow]
  refine sum_congr rfl fun j hj ↦ ?_
  have hle : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [smul_pow, smul_pow, one_pow, Algebra.mul_smul_comm, mul_one,
    smul_smul, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  have hneg : (-(1 / 2 : ℝ)) ^ j = (-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ j := by
    rw [show (-(1 / 2 : ℝ)) = (-1 : ℝ) * (1 / 2 : ℝ) by ring, mul_pow]
  rw [hneg]
  calc (Nat.choose r j : ℝ) * ((1 / 2 : ℝ) ^ (r - j) * ((-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ j))
      = (-1 : ℝ) ^ j * (Nat.choose r j : ℝ) * ((1 / 2 : ℝ) ^ (r - j) * (1 / 2 : ℝ) ^ j) := by ring
    _ = (-1 : ℝ) ^ j * (Nat.choose r j : ℝ) * (1 / 2 : ℝ) ^ r := by
        rw [← pow_add, Nat.sub_add_cancel hle]
    _ = ((-1 : ℝ) ^ j * (Nat.choose r j : ℝ)) / (2 : ℝ) ^ r := by
        rw [one_div, inv_pow, div_eq_mul_inv]

/-- Expansion of `Q_r` into even powers of `P`. -/
theorem evenOp_eq_sum (A : V → V → ℕ) (r : ℕ) :
    evenOp A r = ∑ j ∈ (range (r + 1)).filter Even,
      (2 * (Nat.choose r j : ℝ) / (2 : ℝ) ^ r) • (markovOp A ^ j) := by
  unfold evenOp
  rw [lazyOp_pow_eq_sum, signOp_pow_eq_sum, ← sum_add_distrib, sum_filter]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← add_smul]
  by_cases hj : Even j
  · simp only [hj, ↓reduceIte, hj.neg_one_pow]
    congr 1
    ring
  · simp only [hj, ↓reduceIte, (Nat.not_even_iff_odd.mp hj).neg_one_pow]
    have hzero : (Nat.choose r j : ℝ) / (2 : ℝ) ^ r +
        (-1 * (Nat.choose r j : ℝ)) / (2 : ℝ) ^ r = 0 := by ring
    rw [hzero, zero_smul]

/-- Expansion of `R_r` into odd powers of `P`. -/
theorem oddOp_eq_sum (A : V → V → ℕ) (r : ℕ) :
    oddOp A r = ∑ j ∈ (range (r + 1)).filter Odd,
      (2 * (Nat.choose r j : ℝ) / (2 : ℝ) ^ r) • (markovOp A ^ j) := by
  unfold oddOp
  rw [lazyOp_pow_eq_sum, signOp_pow_eq_sum, ← sum_sub_distrib, sum_filter]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← sub_smul]
  by_cases hj : Odd j
  · simp only [hj, ↓reduceIte, hj.neg_one_pow]
    congr 1
    ring
  · simp only [hj, ↓reduceIte, (Nat.not_odd_iff_even.mp hj).neg_one_pow]
    have hzero : (Nat.choose r j : ℝ) / (2 : ℝ) ^ r -
        (1 * (Nat.choose r j : ℝ)) / (2 : ℝ) ^ r = 0 := by ring
    rw [hzero, zero_smul]

/-- `Q_r` preserves nonnegativity. -/
theorem evenOp_nonneg (A : V → V → ℕ) (r : ℕ) {f : V → ℝ} (hf : ∀ i, 0 ≤ f i) (i : V) :
    0 ≤ evenOp A r f i := by
  rw [evenOp_eq_sum, LinearMap.sum_apply, Finset.sum_apply]
  refine sum_nonneg fun j _ ↦ ?_
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg (by positivity) (markovOp_pow_nonneg A hf j i)

/-- `R_r` preserves nonnegativity. -/
theorem oddOp_nonneg (A : V → V → ℕ) (r : ℕ) {f : V → ℝ} (hf : ∀ i, 0 ≤ f i) (i : V) :
    0 ≤ oddOp A r f i := by
  rw [oddOp_eq_sum, LinearMap.sum_apply, Finset.sum_apply]
  refine sum_nonneg fun j _ ↦ ?_
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg (by positivity) (markovOp_pow_nonneg A hf j i)

/-- `W^r` preserves nonnegativity. -/
theorem lazyOp_pow_nonneg (A : V → V → ℕ) (r : ℕ) {f : V → ℝ} (hf : ∀ i, 0 ≤ f i) (i : V) :
    0 ≤ (lazyOp A ^ r) f i := by
  rw [lazyOp_pow_eq_sum, LinearMap.sum_apply, Finset.sum_apply]
  refine sum_nonneg fun j _ ↦ ?_
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg (by positivity) (markovOp_pow_nonneg A hf j i)

/-- Sum of even binomial coefficients equals `2^{r-1}` for `r ≥ 1`. -/
theorem sum_choose_even {r : ℕ} (hr : 0 < r) :
    ∑ j ∈ (range (r + 1)).filter Even, (Nat.choose r j : ℝ) = (2 : ℝ) ^ r / 2 := by
  have hsum : ∑ j ∈ range (r + 1), (Nat.choose r j : ℝ) = (2 : ℝ) ^ r := by
    exact_mod_cast Nat.sum_range_choose r
  have halt : ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * (Nat.choose r j : ℝ) = 0 := by
    have := Int.alternating_sum_range_choose_of_ne (n := r) hr.ne'
    have hcast : ((∑ m ∈ range (r + 1), (-1 : ℤ) ^ m * (Nat.choose r m : ℤ) : ℤ) : ℝ) = 0 := by
      exact_mod_cast this
    simpa using hcast
  have hadd : ∑ j ∈ range (r + 1), ((Nat.choose r j : ℝ) + (-1 : ℝ) ^ j * (Nat.choose r j : ℝ)) =
      2 * ∑ j ∈ (range (r + 1)).filter Even, (Nat.choose r j : ℝ) := by
    rw [mul_sum, sum_filter]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hj : Even j
    · simp only [hj, ↓reduceIte, hj.neg_one_pow]; ring
    · simp only [hj, ↓reduceIte, (Nat.not_even_iff_odd.mp hj).neg_one_pow]; ring
  rw [sum_add_distrib, hsum, halt, add_zero] at hadd
  linarith

/-- Sum of odd binomial coefficients equals `2^{r-1}` for `r ≥ 1`. -/
theorem sum_choose_odd {r : ℕ} (hr : 0 < r) :
    ∑ j ∈ (range (r + 1)).filter Odd, (Nat.choose r j : ℝ) = (2 : ℝ) ^ r / 2 := by
  have hsum : ∑ j ∈ range (r + 1), (Nat.choose r j : ℝ) = (2 : ℝ) ^ r := by
    exact_mod_cast Nat.sum_range_choose r
  have hsplit : ∑ j ∈ range (r + 1), (Nat.choose r j : ℝ) =
      (∑ j ∈ (range (r + 1)).filter Even, (Nat.choose r j : ℝ)) +
      (∑ j ∈ (range (r + 1)).filter Odd, (Nat.choose r j : ℝ)) := by
    have hcomp : (range (r + 1)).filter Odd = (range (r + 1)).filter (fun j ↦ ¬Even j) := by
      ext j
      simp [Nat.not_even_iff_odd]
    rw [hcomp, sum_filter_add_sum_filter_not]
  rw [sum_choose_even hr] at hsplit
  linarith

/-- `Q_r f` is a probability density whenever `f` is a probability density and `r ≥ 1`. -/
theorem isProbDensity_evenOp {A : V → V → ℕ} (hA : IsMultigraph A) {r : ℕ} (hr : 0 < r)
    {f : V → ℝ} (hf : IsProbDensity A f) : IsProbDensity A (evenOp A r f) := by
  refine ⟨evenOp_nonneg A r hf.nonneg, ?_⟩
  rw [l1NormMu_eq_sum_of_nonneg (evenOp_nonneg A r hf.nonneg), evenOp_eq_sum]
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, mul_sum]
  rw [sum_comm]
  have hterm : ∀ j ∈ (range (r + 1)).filter Even,
      ∑ i : V, degWeight A i * (2 * (Nat.choose r j : ℝ) / (2 : ℝ) ^ r * (markovOp A ^ j) f i) =
      2 * (Nat.choose r j : ℝ) / (2 : ℝ) ^ r := by
    intro j _
    calc ∑ i : V, degWeight A i *
            (2 * (Nat.choose r j : ℝ) / (2 : ℝ) ^ r * (markovOp A ^ j) f i)
        = (2 * (Nat.choose r j : ℝ) / (2 : ℝ) ^ r) *
            ∑ i : V, degWeight A i * (markovOp A ^ j) f i := by
          rw [mul_sum]
          exact sum_congr rfl fun i _ ↦ by ring
      _ = (2 * (Nat.choose r j : ℝ) / (2 : ℝ) ^ r) * l1NormMu A ((markovOp A ^ j) f) := by
          rw [l1NormMu_eq_sum_of_nonneg (markovOp_pow_nonneg A hf.nonneg j)]
      _ = 2 * (Nat.choose r j : ℝ) / (2 : ℝ) ^ r := by
          rw [l1NormMu_markovOp_pow_eq hA hf.nonneg j, hf.l1Norm_eq_one, mul_one]
  rw [sum_congr rfl hterm]
  have hfact : ∑ j ∈ (range (r + 1)).filter Even, 2 * (Nat.choose r j : ℝ) / (2 : ℝ) ^ r =
      (2 / (2 : ℝ) ^ r) * ∑ j ∈ (range (r + 1)).filter Even, (Nat.choose r j : ℝ) := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  rw [hfact, sum_choose_even hr]
  have h2 : (2 : ℝ) ^ r ≠ 0 := by positivity
  field_simp [h2]

/-- `R_r f` is a probability density whenever `f` is a probability density and `r ≥ 1`. -/
theorem isProbDensity_oddOp {A : V → V → ℕ} (hA : IsMultigraph A) {r : ℕ} (hr : 0 < r)
    {f : V → ℝ} (hf : IsProbDensity A f) : IsProbDensity A (oddOp A r f) := by
  refine ⟨oddOp_nonneg A r hf.nonneg, ?_⟩
  rw [l1NormMu_eq_sum_of_nonneg (oddOp_nonneg A r hf.nonneg), oddOp_eq_sum]
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, mul_sum]
  rw [sum_comm]
  have hterm : ∀ j ∈ (range (r + 1)).filter Odd,
      ∑ i : V, degWeight A i * (2 * (Nat.choose r j : ℝ) / (2 : ℝ) ^ r * (markovOp A ^ j) f i) =
      2 * (Nat.choose r j : ℝ) / (2 : ℝ) ^ r := by
    intro j _
    calc ∑ i : V, degWeight A i *
            (2 * (Nat.choose r j : ℝ) / (2 : ℝ) ^ r * (markovOp A ^ j) f i)
        = (2 * (Nat.choose r j : ℝ) / (2 : ℝ) ^ r) *
            ∑ i : V, degWeight A i * (markovOp A ^ j) f i := by
          rw [mul_sum]
          exact sum_congr rfl fun i _ ↦ by ring
      _ = (2 * (Nat.choose r j : ℝ) / (2 : ℝ) ^ r) * l1NormMu A ((markovOp A ^ j) f) := by
          rw [l1NormMu_eq_sum_of_nonneg (markovOp_pow_nonneg A hf.nonneg j)]
      _ = 2 * (Nat.choose r j : ℝ) / (2 : ℝ) ^ r := by
          rw [l1NormMu_markovOp_pow_eq hA hf.nonneg j, hf.l1Norm_eq_one, mul_one]
  rw [sum_congr rfl hterm]
  have hfact : ∑ j ∈ (range (r + 1)).filter Odd, 2 * (Nat.choose r j : ℝ) / (2 : ℝ) ^ r =
      (2 / (2 : ℝ) ^ r) * ∑ j ∈ (range (r + 1)).filter Odd, (Nat.choose r j : ℝ) := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  rw [hfact, sum_choose_odd hr]
  have h2 : (2 : ℝ) ^ r ≠ 0 := by positivity
  field_simp [h2]

/-- `W^r f` is a probability density whenever `f` is a probability density. -/
theorem isProbDensity_lazyOp_pow {A : V → V → ℕ} (hA : IsMultigraph A) (r : ℕ)
    {f : V → ℝ} (hf : IsProbDensity A f) : IsProbDensity A ((lazyOp A ^ r) f) := by
  refine ⟨lazyOp_pow_nonneg A r hf.nonneg, ?_⟩
  rw [l1NormMu_eq_sum_of_nonneg (lazyOp_pow_nonneg A r hf.nonneg), lazyOp_pow_eq_sum]
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, mul_sum]
  rw [sum_comm]
  have hterm : ∀ j ∈ range (r + 1),
      ∑ i : V, degWeight A i * ((Nat.choose r j : ℝ) / (2 : ℝ) ^ r * (markovOp A ^ j) f i) =
      (Nat.choose r j : ℝ) / (2 : ℝ) ^ r := by
    intro j _
    calc ∑ i : V, degWeight A i *
            ((Nat.choose r j : ℝ) / (2 : ℝ) ^ r * (markovOp A ^ j) f i)
        = ((Nat.choose r j : ℝ) / (2 : ℝ) ^ r) *
            ∑ i : V, degWeight A i * (markovOp A ^ j) f i := by
          rw [mul_sum]
          exact sum_congr rfl fun i _ ↦ by ring
      _ = ((Nat.choose r j : ℝ) / (2 : ℝ) ^ r) * l1NormMu A ((markovOp A ^ j) f) := by
          rw [l1NormMu_eq_sum_of_nonneg (markovOp_pow_nonneg A hf.nonneg j)]
      _ = (Nat.choose r j : ℝ) / (2 : ℝ) ^ r := by
          rw [l1NormMu_markovOp_pow_eq hA hf.nonneg j, hf.l1Norm_eq_one, mul_one]
  rw [sum_congr rfl hterm, ← sum_div]
  have hsum : ∑ j ∈ range (r + 1), (Nat.choose r j : ℝ) = (2 : ℝ) ^ r := by
    exact_mod_cast Nat.sum_range_choose r
  rw [hsum, div_self (by positivity)]

/-- `W^r` preserves upper bound `≤ 1`. -/
theorem lazyOp_pow_le_one (A : V → V → ℕ) (r : ℕ) {f : V → ℝ} (hf : ∀ i, f i ≤ 1) (i : V) :
    (lazyOp A ^ r) f i ≤ 1 := by
  induction r generalizing i with
  | zero => exact hf i
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, lazyOp_apply]
    have h1 := ih i
    have h2 := markovOp_le_one A ih i
    linarith

/-- `\mathbb{E}_{v \sim \mu}[W^r \delta_v(i)] \le 1` for every vertex `i` (used in
`prop:approximate_solution`). -/
theorem sum_degWeight_mul_lazyOp_pow_pointMass_le_one [DecidableEq V] {A : V → V → ℕ}
    (hE : 0 < totalDoubledWeight A) (r : ℕ) (i : V) :
    ∑ v : V, degWeight A v * (lazyOp A ^ r) (pointMass A v) i ≤ 1 := by
  have hlin : ∑ v : V, degWeight A v * (lazyOp A ^ r) (pointMass A v) i =
      (lazyOp A ^ r) (∑ v : V, degWeight A v • pointMass A v) i := by
    rw [map_sum, Finset.sum_apply]
    refine sum_congr rfl fun v _ ↦ ?_
    simp
  rw [hlin]
  refine lazyOp_pow_le_one A r (fun u ↦ ?_) i
  rw [Finset.sum_apply]
  have hpt : ∀ v : V, (degWeight A v • pointMass A v) u =
      if v = u ∧ 0 < rowDeg A v then 1 else 0 := by
    intro v
    simp only [Pi.smul_apply, smul_eq_mul, pointMass]
    by_cases hv : u = v ∧ 0 < rowDeg A v
    · rcases hv with ⟨rfl, hdeg⟩
      simp only [hdeg, and_self, ↓reduceIte]
      exact mul_inv_cancel₀ ((degWeight_pos_iff hE u).mpr hdeg).ne'
    · have hv' : ¬(v = u ∧ 0 < rowDeg A v) := fun ⟨h1, h2⟩ ↦ hv ⟨h1.symm, h2⟩
      simp [hv, hv']
  simp_rw [hpt]
  by_cases hu : 0 < rowDeg A u
  · have : (∑ v : V, if v = u ∧ 0 < rowDeg A v then (1 : ℝ) else 0) = 1 := by
      rw [sum_eq_single u]
      · simp [hu]
      · intro v _ hvu
        simp [hvu]
      · intro h; exact absurd (mem_univ u) h
    linarith
  · have : (∑ v : V, if v = u ∧ 0 < rowDeg A v then (1 : ℝ) else 0) = 0 := by
      refine sum_eq_zero fun v _ ↦ ?_
      split_ifs with h
      · exact absurd (h.1 ▸ h.2) hu
      · rfl
    linarith

end RandomWalkOperators

end Papers.arxiv_2606_13583
