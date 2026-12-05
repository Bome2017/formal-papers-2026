module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Cong, Kangyi Tian, "A Note on
   Interdiction of Linear Minimization Problems", arXiv:2604.23334,
   https://arxiv.org/abs/2604.23334. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Scheduling.Brent
public import CslibFrontier.Foundations.Combinatorics.Multigraph
public import CslibFrontier.Foundations.Combinatorics.WeightedCut
public import Papers.arxiv_2604_23334.ParametricSearch

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Application to Connectivity Interdiction and Non-Vacuity Witnesses

Formalizes Section 4.1 (`main.tex:757-796`) of Yu Cong and Kangyi Tian, *A Note on Interdiction
of Linear Minimization Problems* (`arXiv:2604.23334`), applying the Lagrangian duality and
algorithmic framework to global connectivity interdiction in undirected multigraphs
(`Cslib.Multigraph`, `Cslib.WeightedCut`):

* Representation of the family `F = { δ(U) | ∅ ≠ U ⊊ V }` of nontrivial edge cuts of an
  undirected multigraph `ends : E → Sym2 V` via `Cslib.Multigraph.edgeCut` and
  `Cslib.WeightedCut.IsNonTrivialCut`.
* Weighted adjacency matrix `edgeWeightMatrix ends cap` whose `Cslib.WeightedCut.cutWeight`
  equals the sum of capacities over `Cslib.Multigraph.edgeCut ends U`, matching
  `Cslib.WeightedCut.minCut` for `ℕ`-valued capacities.
* Zero-optimum detection: `OPT = 0` whenever some nontrivial cut has `c(C) ≤ b`, characterized
  for positive integer weights by a single min-cut computation
  `minCut (edgeWeightMatrix ends c) ≤ b` (`main.tex:766-768`).
* Global min-cut identity `L(λ) = min_{∅ ≠ U ⊊ V} cutWeight (edgeWeightMatrix ends w_λ) U`
  (`main.tex:770-778`).
* Strict `2`-approximate min-cut property of any optimal interdiction cut `C*` under capacities
  `w_{λ*}`, plus exact and `(1 + ε)`-approximate template guarantees (`main.tex:784-795`).
* Integration of Brent's scheduling theorem
  (`Cslib.Algorithms.Lean.Scheduling.Precedence.exists_isFeasible_mul_makespan_le`) with
  parallel parametric search (`parParametricSearch_cost_le`, `main.tex:780-783`).
* Unconditional non-degenerate joint-hypothesis witness on a genuine 3-vertex, 4-edge
  multigraph with parallel edges and positive integrality gap (`0 < Λ < OPT`).

## Main definitions

* `Papers.arxiv_2604_23334.cutFamily`: family of all nontrivial edge cuts `δ(U)` of a
  multigraph `ends : E → Sym2 V`.
* `Papers.arxiv_2604_23334.edgeWeightMatrix`: symmetric zero-diagonal capacity matrix
  induced by edge capacities `cap : E → M`.

## Main results

* `Papers.arxiv_2604_23334.cutWeight_edgeWeightMatrix`,
  `Papers.arxiv_2604_23334.minCut_edgeWeightMatrix_eq_sInf`: exact cut-weight and min-cut
  correspondence with `Cslib.WeightedCut`.
* `Papers.arxiv_2604_23334.connectivityInterdictionOpt_eq_zero_of_exists_cut_le`,
  `Papers.arxiv_2604_23334.connectivityInterdictionOpt_eq_zero_iff_minCut_le`:
  zero-optimum detection via a single min-cut under `c`.
* `Papers.arxiv_2604_23334.connectivity_innerMin_eq_minCutWeight`: `L(λ)` as global min-cut
  under `w_λ`.
* `Papers.arxiv_2604_23334.connectivity_optimal_cut_strict_two_approx`: optimal interdiction
  cut `C*` is a strict `2`-approximate min-cut in `(G, w_{λ*})`.
* `Papers.arxiv_2604_23334.brent_parallel_parametricSearch_cost_le`: Brent's law plugged into
  Lemma 4.1's parallel parametric search bound.
* `Papers.arxiv_2604_23334.multigraph_interdiction_witness`: unconditional non-degenerate
  joint witness on a concrete multigraph with parallel edges.
-/

public section

namespace Papers.arxiv_2604_23334

open Finset Cslib

universe u v

/-! ### Weighted capacity matrix of a multigraph -/

section WeightMatrix

variable {V : Type u} {E : Type v} [Fintype E] [DecidableEq V]

/-- Symmetric zero-diagonal weight matrix induced by edge capacities `cap : E → M`:
entry `(u, v)` is the sum of capacities of edges joining distinct vertices `u ≠ v`
(dropping self-loops, matching `Cslib.Multigraph.weightMatrix`). -/
def edgeWeightMatrix {M : Type*} [AddCommMonoid M] (ends : E → Sym2 V) (cap : E → M)
    (u v : V) : M :=
  if u = v then 0 else ∑ e ∈ Finset.univ.filter fun e ↦ ends e = s(u, v), cap e

theorem edgeWeightMatrix_symm {M : Type*} [AddCommMonoid M] (ends : E → Sym2 V) (cap : E → M)
    (u v : V) : edgeWeightMatrix ends cap u v = edgeWeightMatrix ends cap v u := by
  simp only [edgeWeightMatrix, @eq_comm _ u v, Sym2.eq_swap]

theorem edgeWeightMatrix_diag {M : Type*} [AddCommMonoid M] (ends : E → Sym2 V) (cap : E → M)
    (u : V) : edgeWeightMatrix ends cap u u = 0 := by
  simp [edgeWeightMatrix]

theorem isMultigraph_edgeWeightMatrix (ends : E → Sym2 V) (cap : E → ℕ) :
    Cslib.WeightedCut.IsMultigraph (edgeWeightMatrix ends cap) :=
  ⟨edgeWeightMatrix_symm ends cap, edgeWeightMatrix_diag ends cap⟩

end WeightMatrix

/-! ### Multigraph cut family and cut-weight correspondence -/

section MultigraphCuts

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]

/-- The family `F = { δ(U) | ∅ ≠ U ⊊ V }` of all nontrivial edge cuts of an undirected
multigraph `ends : E → Sym2 V` (`main.tex:759-760`). -/
noncomputable def cutFamily (ends : E → Sym2 V) : Finset (Finset E) := by
  classical
  exact (Finset.univ.filter fun U : Finset V ↦ Cslib.WeightedCut.IsNonTrivialCut U).image
    (Cslib.Multigraph.edgeCut ends)

theorem mem_cutFamily (ends : E → Sym2 V) {C : Finset E} :
    C ∈ cutFamily ends ↔
      ∃ U : Finset V,
        Cslib.WeightedCut.IsNonTrivialCut U ∧ Cslib.Multigraph.edgeCut ends U = C := by
  classical
  simp [cutFamily]

theorem cutFamily_nonempty (ends : E → Sym2 V) (hV : 2 ≤ Fintype.card V) :
    (cutFamily ends).Nonempty := by
  obtain ⟨U, hU⟩ := Cslib.WeightedCut.exists_isNonTrivialCut hV
  exact ⟨Cslib.Multigraph.edgeCut ends U, (mem_cutFamily ends).mpr ⟨U, hU, rfl⟩⟩

/-- The `Cslib.WeightedCut.cutWeight` of the induced capacity matrix equals the sum of edge
capacities over `Cslib.Multigraph.edgeCut ends U`. -/
theorem cutWeight_edgeWeightMatrix {M : Type*} [AddCommMonoid M] (ends : E → Sym2 V)
    (cap : E → M) (U : Finset V) :
    Cslib.WeightedCut.cutWeight (edgeWeightMatrix ends cap) U =
      ∑ e ∈ Cslib.Multigraph.edgeCut ends U, cap e := by
  classical
  have hcut : Cslib.Multigraph.edgeCut ends U =
      (U ×ˢ Uᶜ).biUnion fun p ↦ Finset.univ.filter fun e ↦ ends e = s(p.1, p.2) := by
    ext e
    simp only [Cslib.Multigraph.mem_edgeCut, mem_biUnion, mem_product, mem_filter, mem_univ,
      true_and, Prod.exists]
    exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩,
      fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩⟩
  rw [hcut, Finset.sum_biUnion, Cslib.WeightedCut.cutWeight, ← compl_eq_univ_sdiff, sum_product]
  · refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
    have hab : a ≠ b := fun h ↦ mem_compl.mp hb (h ▸ ha)
    simp only [edgeWeightMatrix, hab, ↓reduceIte]
  · rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' hne
    simp only [coe_product, Set.mem_prod, mem_coe, mem_compl] at hab hab'
    simp only [Function.onFun, disjoint_left, mem_filter, mem_univ, true_and]
    intro e he he'
    rcases Sym2.eq_iff.mp (he.symm.trans he') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne rfl
    · exact hab'.2 hab.1

/-- For `ℕ`-valued capacities `cap : E → ℕ` on a graph with at least two vertices,
`Cslib.WeightedCut.minCut (edgeWeightMatrix ends cap)` equals `min_{C ∈ F} cap(C)`. -/
theorem minCut_edgeWeightMatrix_eq_sInf (ends : E → Sym2 V) (cap : E → ℕ)
    (hV : 2 ≤ Fintype.card V) :
    ((Cslib.WeightedCut.minCut (edgeWeightMatrix ends cap) : ℕ) : ℝ) =
      sInf (setSum (fun e ↦ (cap e : ℝ)) '' (cutFamily ends : Set _)) := by
  have hne : (setSum (fun e ↦ (cap e : ℝ)) '' (cutFamily ends : Set _)).Nonempty :=
    (cutFamily_nonempty ends hV).to_set.image _
  have hbdd : BddBelow (setSum (fun e ↦ (cap e : ℝ)) '' (cutFamily ends : Set _)) :=
    ((cutFamily ends).finite_toSet.image _).bddBelow
  apply le_antisymm
  · rw [le_csInf_iff hbdd hne]
    rintro _ ⟨C, hC, rfl⟩
    obtain ⟨U, hU, rfl⟩ := (mem_cutFamily ends).mp hC
    have hle : Cslib.WeightedCut.minCut (edgeWeightMatrix ends cap) ≤
        Cslib.WeightedCut.cutWeight (edgeWeightMatrix ends cap) U :=
      Cslib.WeightedCut.minCut_le_cutWeight (edgeWeightMatrix ends cap) hU
    rw [cutWeight_edgeWeightMatrix] at hle
    have hcast : ((Cslib.WeightedCut.minCut (edgeWeightMatrix ends cap) : ℕ) : ℝ) ≤
        ((∑ e ∈ Cslib.Multigraph.edgeCut ends U, cap e : ℕ) : ℝ) :=
      Nat.cast_le.mpr hle
    rwa [← setSum_natCast] at hcast
  · obtain ⟨U, hU, hmin⟩ :=
      Cslib.WeightedCut.exists_minCut_achiever hV (edgeWeightMatrix ends cap)
    have hmem : Cslib.Multigraph.edgeCut ends U ∈ cutFamily ends :=
      (mem_cutFamily ends).mpr ⟨U, hU, rfl⟩
    have hle : sInf (setSum (fun e ↦ (cap e : ℝ)) '' (cutFamily ends : Set _)) ≤
        setSum (fun e ↦ (cap e : ℝ)) (Cslib.Multigraph.edgeCut ends U) :=
      csInf_le hbdd ⟨Cslib.Multigraph.edgeCut ends U, hmem, rfl⟩
    have hcast : setSum (fun e ↦ (cap e : ℝ)) (Cslib.Multigraph.edgeCut ends U) =
        ((Cslib.WeightedCut.minCut (edgeWeightMatrix ends cap) : ℕ) : ℝ) := by
      rw [setSum_natCast, ← hmin, cutWeight_edgeWeightMatrix]
    linarith

/-! ### Section 4.1: Connectivity Interdiction theorems -/

section InterdictionResults

variable [DecidableEq E]

/-- Zero-optimum case (`main.tex:766-768`): if some nontrivial cut `C = δ(U)` has `c(C) ≤ b`,
then removing all edges of `C` achieves `OPT = 0`. -/
theorem connectivityInterdictionOpt_eq_zero_of_exists_cut_le (ends : E → Sym2 V)
    (hV : 2 ≤ Fintype.card V) {w c : E → ℝ} (hw : ∀ e, 0 ≤ w e) {b : ℝ} (hb : 0 ≤ b)
    (hex : ∃ U : Finset V, Cslib.WeightedCut.IsNonTrivialCut U ∧
      setSum c (Cslib.Multigraph.edgeCut ends U) ≤ b) :
    interdictionOpt (cutFamily ends) (setSum w) (setSum c) b = 0 := by
  obtain ⟨U, hU, hcost⟩ := hex
  have hC : Cslib.Multigraph.edgeCut ends U ∈ cutFamily ends :=
    (mem_cutFamily ends).mpr ⟨U, hU, rfl⟩
  apply le_antisymm
  · have hle := interdictionOpt_le (F := cutFamily ends) (f := setSum w) (c := setSum c) (b := b)
      ⟨hC, Subset.refl _, hcost⟩
    simpa using hle
  · exact interdictionOpt_nonneg (cutFamily_nonempty ends hV) (setSum_nonneg hw)
      (by simpa using hb)

/-- Exact min-cut detection of the zero-optimum case (`main.tex:766-768`): for positive integer
weights `w : E → ℕ` and integer costs `c : E → ℕ`, `OPT = 0` if and only if the global min-cut
under capacities `c` is at most `b`. -/
theorem connectivityInterdictionOpt_eq_zero_iff_minCut_le (ends : E → Sym2 V)
    (hV : 2 ≤ Fintype.card V) {w : E → ℕ} (hw : ∀ e, 0 < w e) (c : E → ℕ) (b : ℕ) :
    interdictionOpt (cutFamily ends) (setSum fun e ↦ (w e : ℝ))
      (setSum fun e ↦ (c e : ℝ)) (b : ℝ) = 0 ↔
      Cslib.WeightedCut.minCut (edgeWeightMatrix ends c) ≤ b := by
  have hF := cutFamily_nonempty ends hV
  have hw_pos : ∀ e, (0 : ℝ) < (w e : ℝ) := fun e ↦ Nat.cast_pos.mpr (hw e)
  have hw_nn : ∀ e, (0 : ℝ) ≤ (w e : ℝ) := fun e ↦ (hw_pos e).le
  have hc_nn : ∀ e, (0 : ℝ) ≤ (c e : ℝ) := fun e ↦ Nat.cast_nonneg (c e)
  have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hopt_nn : 0 ≤ interdictionOpt (cutFamily ends) (setSum fun e ↦ (w e : ℝ))
      (setSum fun e ↦ (c e : ℝ)) (b : ℝ) :=
    interdictionOpt_nonneg hF (setSum_nonneg hw_nn) (by simp)
  constructor
  · intro hzero
    by_contra hgt
    have hb_lt : b < Cslib.WeightedCut.minCut (edgeWeightMatrix ends c) := not_le.mp hgt
    have hall : ∀ C ∈ cutFamily ends, (b : ℝ) < setSum (fun e ↦ (c e : ℝ)) C := by
      intro C hC
      obtain ⟨U, hU, rfl⟩ := (mem_cutFamily ends).mp hC
      have hle := Cslib.WeightedCut.minCut_le_cutWeight (edgeWeightMatrix ends c) hU
      rw [cutWeight_edgeWeightMatrix] at hle
      have hlt_nat : b < ∑ e ∈ Cslib.Multigraph.edgeCut ends U, c e := lt_of_lt_of_le hb_lt hle
      have hlt_real : (b : ℝ) < ((∑ e ∈ Cslib.Multigraph.edgeCut ends U, c e : ℕ) : ℝ) :=
        Nat.cast_lt.mpr hlt_nat
      rwa [← setSum_natCast] at hlt_real
    have hΛ_pos : 0 < lagrangianDual (cutFamily ends) (setSum fun e ↦ (w e : ℝ))
        (setSum fun e ↦ (c e : ℝ)) (b : ℝ) :=
      (lagrangianDual_pos_iff_forall_cost_gt hF hw_pos hc_nn hb_nn).mpr hall
    have hopt_pos : 0 < interdictionOpt (cutFamily ends) (setSum fun e ↦ (w e : ℝ))
        (setSum fun e ↦ (c e : ℝ)) (b : ℝ) :=
      (lagrangianDual_pos_iff_opt_pos hF hw_nn hc_nn hb_nn).mp hΛ_pos
    linarith
  · intro hmin_le
    obtain ⟨U, hU, hmin_eq⟩ :=
      Cslib.WeightedCut.exists_minCut_achiever hV (edgeWeightMatrix ends c)
    rw [cutWeight_edgeWeightMatrix] at hmin_eq
    have hcost_nat : ∑ e ∈ Cslib.Multigraph.edgeCut ends U, c e ≤ b := hmin_eq ▸ hmin_le
    have hcost_real : setSum (fun e ↦ (c e : ℝ)) (Cslib.Multigraph.edgeCut ends U) ≤ (b : ℝ) := by
      have hcast : ((∑ e ∈ Cslib.Multigraph.edgeCut ends U, c e : ℕ) : ℝ) ≤ (b : ℝ) :=
        Nat.cast_le.mpr hcost_nat
      rwa [← setSum_natCast] at hcast
    exact connectivityInterdictionOpt_eq_zero_of_exists_cut_le ends hV hw_nn hb_nn
      ⟨U, hU, hcost_real⟩

/-- Standing assumption of Section 4.1 (`main.tex:768`): if every nontrivial cut has `c`-cost
strictly larger than `b` and `w > 0`, then `Λ > 0`. -/
theorem connectivity_lagrangianDual_pos (ends : E → Sym2 V) (hV : 2 ≤ Fintype.card V)
    {w c : E → ℝ} (hw : ∀ e, 0 < w e) (hc : ∀ e, 0 ≤ c e) {b : ℝ} (hb : 0 ≤ b)
    (hcuts : ∀ U : Finset V, Cslib.WeightedCut.IsNonTrivialCut U →
      b < setSum c (Cslib.Multigraph.edgeCut ends U)) :
    0 < lagrangianDual (cutFamily ends) (setSum w) (setSum c) b := by
  rw [lagrangianDual_pos_iff_forall_cost_gt (cutFamily_nonempty ends hV) hw hc hb]
  intro C hC
  obtain ⟨U, hU, rfl⟩ := (mem_cutFamily ends).mp hC
  exact hcuts U hU

/-- Global min-cut identity for connectivity interdiction (`main.tex:770-778`):
`L(λ)` equals the global minimum cut value of `(G, w_λ)` via `Cslib.WeightedCut.cutWeight`. -/
theorem connectivity_innerMin_eq_minCutWeight (ends : E → Sym2 V) (hV : 2 ≤ Fintype.card V)
    (w c : E → ℝ) (lam : ℝ) :
    innerMin (cutFamily ends) (setSum w) (setSum c) lam =
      sInf ((fun U : Finset V ↦
        Cslib.WeightedCut.cutWeight (edgeWeightMatrix ends (truncatedWeight w c lam)) U) ''
        {U : Finset V | Cslib.WeightedCut.IsNonTrivialCut U}) := by
  rw [innerMin_linear_eq_min_truncatedWeight (cutFamily_nonempty ends hV)]
  congr 1
  ext v
  simp only [Set.mem_image, Finset.mem_coe, mem_cutFamily, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨C, ⟨U, hU, rfl⟩, rfl⟩
    refine ⟨U, hU, ?_⟩
    rw [cutWeight_edgeWeightMatrix, ← setSum_eq_sum]
  · rintro ⟨U, hU, rfl⟩
    refine ⟨Cslib.Multigraph.edgeCut ends U, ⟨U, hU, rfl⟩, ?_⟩
    rw [cutWeight_edgeWeightMatrix, ← setSum_eq_sum]

/-- **Section 4.1 / Remark 3.1 strict `2`-approximate min-cut theorem** (`main.tex:724-726,
784-790`): if every nontrivial cut has `c`-cost strictly greater than `b` and `w > 0`, then
for any finite maximizer `λ*` and any optimal interdiction cut `(C*, R*)`, there is a
nontrivial vertex cut `U*` with `C* = δ(U*)` whose capacity in `(G, w_{λ*})` satisfies
`L(λ*) ≤ cutWeight (edgeWeightMatrix ends w_{λ*}) U* ≤ L(λ*) + b * λ* < 2 * L(λ*)`. -/
theorem connectivity_optimal_cut_strict_two_approx (ends : E → Sym2 V) (hV : 2 ≤ Fintype.card V)
    {w c : E → ℝ} (hw : ∀ e, 0 < w e) (hc : ∀ e, 0 ≤ c e) {b lam : ℝ} (hb : 0 ≤ b)
    (hcuts : ∀ U : Finset V, Cslib.WeightedCut.IsNonTrivialCut U →
      b < setSum c (Cslib.Multigraph.edgeCut ends U))
    (hmax : IsLagrangianMaximizer (cutFamily ends) (setSum w) (setSum c) b lam)
    {C R : Finset E}
    (hopt : IsOptimalSolution (cutFamily ends) (setSum w) (setSum c) b C R) :
    ∃ U : Finset V, Cslib.WeightedCut.IsNonTrivialCut U ∧
      Cslib.Multigraph.edgeCut ends U = C ∧
      innerMin (cutFamily ends) (setSum w) (setSum c) lam ≤
        Cslib.WeightedCut.cutWeight (edgeWeightMatrix ends (truncatedWeight w c lam)) U ∧
      Cslib.WeightedCut.cutWeight (edgeWeightMatrix ends (truncatedWeight w c lam)) U ≤
        innerMin (cutFamily ends) (setSum w) (setSum c) lam + b * lam ∧
      innerMin (cutFamily ends) (setSum w) (setSum c) lam + b * lam <
        2 * innerMin (cutFamily ends) (setSum w) (setSum c) lam := by
  have hΛ := connectivity_lagrangianDual_pos ends hV hw hc hb hcuts
  have hchain := two_approx_witness (cutFamily_nonempty ends hV) w hc hmax hΛ hopt
  obtain ⟨U, hU, hUC⟩ := (mem_cutFamily ends).mp hopt.feasible.mem_feasible
  refine ⟨U, hU, hUC, ?_⟩
  have hcw : Cslib.WeightedCut.cutWeight (edgeWeightMatrix ends (truncatedWeight w c lam)) U =
      setSum (truncatedWeight w c lam) C := by
    rw [cutWeight_edgeWeightMatrix, hUC, ← setSum_eq_sum]
  rw [hcw]
  exact hchain

/-- Exactness of enumerating strict `2`-approximate min-cuts for connectivity interdiction
(`main.tex:784-795`). -/
theorem connectivity_template_eq_opt (ends : E → Sym2 V) (hV : 2 ≤ Fintype.card V)
    {w c : E → ℝ} (hw : ∀ e, 0 < w e) (hc : ∀ e, 0 ≤ c e) {b lam : ℝ} (hb : 0 ≤ b)
    (hcuts : ∀ U : Finset V, Cslib.WeightedCut.IsNonTrivialCut U →
      b < setSum c (Cslib.Multigraph.edgeCut ends U))
    (hmax : IsLagrangianMaximizer (cutFamily ends) (setSum w) (setSum c) b lam) :
    sInf (knapsackDeletionVal (setSum w) (setSum c) b ''
      (strictTwoApproxFamily (cutFamily ends) (setSum w) (setSum c) lam : Set _)) =
      interdictionOpt (cutFamily ends) (setSum w) (setSum c) b :=
  interdictionTemplate_eq_opt (cutFamily_nonempty ends hV) w hc hb hmax
    (connectivity_lagrangianDual_pos ends hV hw hc hb hcuts)

/-- `(1 + ε)`-approximation guarantee over strict `2`-approximate min-cuts for connectivity
interdiction (`main.tex:794`). -/
theorem connectivity_approx_template_spec (ends : E → Sym2 V) (hV : 2 ≤ Fintype.card V)
    {w c : E → ℝ} (hw : ∀ e, 0 < w e) (hc : ∀ e, 0 ≤ c e) {b lam ε : ℝ} (hb : 0 ≤ b)
    (hcuts : ∀ U : Finset V, Cslib.WeightedCut.IsNonTrivialCut U →
      b < setSum c (Cslib.Multigraph.edgeCut ends U))
    (hmax : IsLagrangianMaximizer (cutFamily ends) (setSum w) (setSum c) b lam)
    {gApprox : Finset E → ℝ}
    (hlo : ∀ C ∈ strictTwoApproxFamily (cutFamily ends) (setSum w) (setSum c) lam,
      knapsackDeletionVal (setSum w) (setSum c) b C ≤ gApprox C)
    (hhi : ∀ C ∈ strictTwoApproxFamily (cutFamily ends) (setSum w) (setSum c) lam,
      gApprox C ≤ (1 + ε) * knapsackDeletionVal (setSum w) (setSum c) b C) :
    interdictionOpt (cutFamily ends) (setSum w) (setSum c) b ≤
        sInf (gApprox ''
          (strictTwoApproxFamily (cutFamily ends) (setSum w) (setSum c) lam : Set _)) ∧
      sInf (gApprox ''
        (strictTwoApproxFamily (cutFamily ends) (setSum w) (setSum c) lam : Set _)) ≤
        (1 + ε) * interdictionOpt (cutFamily ends) (setSum w) (setSum c) b :=
  approxInterdictionTemplate_spec (cutFamily_nonempty ends hV) w hc hb hmax
    (connectivity_lagrangianDual_pos ends hV hw hc hb hcuts) hlo hhi

end InterdictionResults

end MultigraphCuts

/-! ### Brent's law + parallel parametric search complexity combination (`main.tex:780-783`) -/

/-- Combining **Brent's scheduling theorem**
(`Cslib.Algorithms.Lean.Scheduling.Precedence.exists_isFeasible_mul_makespan_le`) with
**Lemma 4.1** (`parParametricSearch_cost_le`, `main.tex:780-783`):
a unit-time parallel min-cut DAG of work `W = |J|` and span `D` admits a feasible `P`-processor
schedule of makespan `T ≤ W / P + D`, so any `ParDecisionTree` realizing that schedule in `T`
rounds of width at most `P` yields a parametric search cost at most
`S + (W / P + D) * (S * (Nat.log 2 P + 1) + 81 * P)`. -/
theorem brent_parallel_parametricSearch_cost_le {J : Type*} [Fintype J] {prec : J → J → Prop}
    (hwf : WellFounded prec) {P S : ℕ} (hP : 0 < P) :
    ∃ s : J → ℕ,
      Cslib.Algorithms.Lean.Scheduling.Precedence.IsFeasible P prec (fun _ ↦ 1) s ∧
      let T := Cslib.Algorithms.Lean.Scheduling.Precedence.makespan (fun _ ↦ 1) s
      T ≤ Fintype.card J / P + Cslib.Algorithms.Lean.Scheduling.Precedence.span prec (fun _ ↦ 1) ∧
      ∀ (oracle : {ι : Type} → ParamQuery ι → ι) (t : ParDecisionTree),
        t.HasBounds P T →
        (parParametricSearch t).cost oracle (paramWeight S) ≤
          S + (Fintype.card J / P +
            Cslib.Algorithms.Lean.Scheduling.Precedence.span prec (fun _ ↦ 1)) *
            (S * (Nat.log 2 P + 1) + 81 * P) := by
  obtain ⟨s, hfeas, hmul⟩ :=
    Cslib.Algorithms.Lean.Scheduling.Precedence.exists_isFeasible_mul_makespan_le P hP hwf
  set T := Cslib.Algorithms.Lean.Scheduling.Precedence.makespan (fun _ ↦ 1) s
  set D := Cslib.Algorithms.Lean.Scheduling.Precedence.span prec (fun _ ↦ 1)
  have hT : T ≤ Fintype.card J / P + D := by
    rw [← Nat.add_mul_div_right _ _ hP]
    refine (Nat.le_div_iff_mul_le hP).mpr ?_
    calc T * P = P * T := mul_comm T P
      _ ≤ Fintype.card J + (P - 1) * D := hmul
      _ ≤ Fintype.card J + D * P := by
        rw [mul_comm (P - 1) D]
        gcongr
        exact Nat.sub_le P 1
  refine ⟨s, hfeas, hT, fun oracle t hb ↦ ?_⟩
  exact (parParametricSearch_cost_le oracle hb).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hT) S)

/-- Algebraic specialization for `P = m` processors with work `W = m * L2` (`O(m log² n)`) and
depth `D = L3` (`O(log³ n)`) (`main.tex:782-783`): Brent's bound gives `W / m + D = L2 + L3`,
and parallel parametric search costs at most `S + (L2 + L3) * (S * (Nat.log 2 m + 1) + 81 * m)`. -/
theorem connectivity_brent_parametric_bound {m L2 L3 S : ℕ} (hm : 0 < m)
    (oracle : {ι : Type} → ParamQuery ι → ι) {t : ParDecisionTree}
    (hb : t.HasBounds m (m * L2 / m + L3)) :
    (parParametricSearch t).cost oracle (paramWeight S) ≤
      S + (L2 + L3) * (S * (Nat.log 2 m + 1) + 81 * m) := by
  have hdiv : m * L2 / m = L2 := Nat.mul_div_cancel_left L2 hm
  rw [hdiv] at hb
  exact parParametricSearch_cost_le oracle hb

/-! ### Unconditional non-degenerate joint-hypothesis witness -/

private def witnessEnds : Fin 4 → Sym2 (Fin 3)
  | 0 => s(0, 1)
  | 1 => s(0, 1)
  | 2 => s(1, 2)
  | 3 => s(0, 2)

private theorem witness_card_cut_ge_two {U : Finset (Fin 3)}
    (hU : Cslib.WeightedCut.IsNonTrivialCut U) :
    2 ≤ (Cslib.Multigraph.edgeCut witnessEnds U).card := by
  have h01 : (0 : Fin 3) ∈ U → (1 : Fin 3) ∈ U → (2 : Fin 3) ∉ U := by
    intro h0 h1 h2
    have huniv : U = Finset.univ := by
      ext x; fin_cases x <;> simp [h0, h1, h2]
    exact hU.2 huniv
  have hnotall : (0 : Fin 3) ∉ U → (1 : Fin 3) ∉ U → (2 : Fin 3) ∈ U := by
    intro h0 h1
    by_contra h2
    have hempty : U = ∅ := by
      ext x; fin_cases x <;> simp [h0, h1, h2]
    exact hU.1.ne_empty hempty
  by_cases h0 : (0 : Fin 3) ∈ U <;> by_cases h1 : (1 : Fin 3) ∈ U <;> by_cases h2 : (2 : Fin 3) ∈ U
  · exact absurd h2 (h01 h0 h1)
  · have hsub : ({2, 3} : Finset (Fin 4)) ⊆ Cslib.Multigraph.edgeCut witnessEnds U := by
      intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact (Cslib.Multigraph.mem_edgeCut).mpr ⟨1, h1, 2, mem_compl.mpr h2, rfl⟩
      · exact (Cslib.Multigraph.mem_edgeCut).mpr ⟨0, h0, 2, mem_compl.mpr h2, rfl⟩
    exact (by decide : 2 ≤ ({2, 3} : Finset (Fin 4)).card).trans (Finset.card_le_card hsub)
  · have hsub : ({0, 1} : Finset (Fin 4)) ⊆ Cslib.Multigraph.edgeCut witnessEnds U := by
      intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact (Cslib.Multigraph.mem_edgeCut).mpr ⟨0, h0, 1, mem_compl.mpr h1, rfl⟩
      · exact (Cslib.Multigraph.mem_edgeCut).mpr ⟨0, h0, 1, mem_compl.mpr h1, rfl⟩
    exact (by decide : 2 ≤ ({0, 1} : Finset (Fin 4)).card).trans (Finset.card_le_card hsub)
  · have hsub : ({0, 1} : Finset (Fin 4)) ⊆ Cslib.Multigraph.edgeCut witnessEnds U := by
      intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact (Cslib.Multigraph.mem_edgeCut).mpr ⟨0, h0, 1, mem_compl.mpr h1, rfl⟩
      · exact (Cslib.Multigraph.mem_edgeCut).mpr ⟨0, h0, 1, mem_compl.mpr h1, rfl⟩
    exact (by decide : 2 ≤ ({0, 1} : Finset (Fin 4)).card).trans (Finset.card_le_card hsub)
  · have hsub : ({0, 1} : Finset (Fin 4)) ⊆ Cslib.Multigraph.edgeCut witnessEnds U := by
      intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact (Cslib.Multigraph.mem_edgeCut).mpr ⟨1, h1, 0, mem_compl.mpr h0, Sym2.eq_swap⟩
      · exact (Cslib.Multigraph.mem_edgeCut).mpr ⟨1, h1, 0, mem_compl.mpr h0, Sym2.eq_swap⟩
    exact (by decide : 2 ≤ ({0, 1} : Finset (Fin 4)).card).trans (Finset.card_le_card hsub)
  · have hsub : ({0, 1} : Finset (Fin 4)) ⊆ Cslib.Multigraph.edgeCut witnessEnds U := by
      intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact (Cslib.Multigraph.mem_edgeCut).mpr ⟨1, h1, 0, mem_compl.mpr h0, Sym2.eq_swap⟩
      · exact (Cslib.Multigraph.mem_edgeCut).mpr ⟨1, h1, 0, mem_compl.mpr h0, Sym2.eq_swap⟩
    exact (by decide : 2 ≤ ({0, 1} : Finset (Fin 4)).card).trans (Finset.card_le_card hsub)
  · have hsub : ({2, 3} : Finset (Fin 4)) ⊆ Cslib.Multigraph.edgeCut witnessEnds U := by
      intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact (Cslib.Multigraph.mem_edgeCut).mpr ⟨2, h2, 1, mem_compl.mpr h1, Sym2.eq_swap⟩
      · exact (Cslib.Multigraph.mem_edgeCut).mpr ⟨2, h2, 0, mem_compl.mpr h0, Sym2.eq_swap⟩
    exact (by decide : 2 ≤ ({2, 3} : Finset (Fin 4)).card).trans (Finset.card_le_card hsub)
  · exact absurd (hnotall h0 h1) h2

private theorem witness_edgeCut_two :
    Cslib.Multigraph.edgeCut witnessEnds ({2} : Finset (Fin 3)) = ({2, 3} : Finset (Fin 4)) := by
  ext e
  fin_cases e
  · simp [Cslib.Multigraph.mem_edgeCut, witnessEnds]
  · simp [Cslib.Multigraph.mem_edgeCut, witnessEnds]
  · refine ⟨fun _ ↦ by decide, fun _ ↦ ?_⟩
    exact (Cslib.Multigraph.mem_edgeCut).mpr ⟨2, mem_singleton_self 2, 1, by decide, Sym2.eq_swap⟩
  · refine ⟨fun _ ↦ by decide, fun _ ↦ ?_⟩
    exact (Cslib.Multigraph.mem_edgeCut).mpr ⟨2, mem_singleton_self 2, 0, by decide, Sym2.eq_swap⟩

/-- **Unconditional non-degenerate joint-hypothesis witness**: exhibits a concrete 3-vertex,
4-edge multigraph with parallel edges (`ends 0 = ends 1`), strictly positive weights `w ≡ 2`,
costs `c ≡ 2`, and budget `b = 3`, where:
1. every nontrivial cut has `c(C) > b`;
2. `λ* = 1` is an exact maximizer of `Φ`, with `L(1) = 4`, `Λ = 1 > 0`, and `OPT = 2 > Λ`
   (a genuine positive integrality gap);
3. `C* = δ({2}) = {2, 3}` with `R* = {2}` is an optimal interdiction solution satisfying
   Theorem 3.1's chain `L(1) ≤ w_1(C*) ≤ L(1) + b * 1 < 2 * L(1)`;
4. sequential and parallel parametric search trees exist and compute exact maximizers. -/
theorem multigraph_interdiction_witness :
    ∃ (ends : Fin 4 → Sym2 (Fin 3)) (w c : Fin 4 → ℝ) (b : ℝ),
      let F := cutFamily ends
      ends 0 = ends 1 ∧
      (∀ e, 0 < w e) ∧
      (∀ e, 0 ≤ c e) ∧
      0 ≤ b ∧
      2 ≤ Fintype.card (Fin 3) ∧
      (∀ U : Finset (Fin 3), Cslib.WeightedCut.IsNonTrivialCut U →
        b < setSum c (Cslib.Multigraph.edgeCut ends U)) ∧
      IsLagrangianMaximizer F (setSum w) (setSum c) b 1 ∧
      lagrangianDual F (setSum w) (setSum c) b = 1 ∧
      interdictionOpt F (setSum w) (setSum c) b = 2 ∧
      IsOptimalSolution F (setSum w) (setSum c) b {2, 3} {2} ∧
      innerMin F (setSum w) (setSum c) 1 = 4 ∧
      (∃ t : SeqDecisionTree, t.Computes (innerMin F (setSum w) (setSum c)) ∧
        IsLagrangianMaximizer F (setSum w) (setSum c) b
          ((seqParametricSearch t).eval (paramOracle F (setSum w) (setSum c) b))) ∧
      (∃ (P : ℕ) (t : ParDecisionTree), t.HasBounds P 1 ∧
        t.Computes (innerMin F (setSum w) (setSum c)) ∧
        IsLagrangianMaximizer F (setSum w) (setSum c) b
          ((parParametricSearch t).eval (paramOracle F (setSum w) (setSum c) b))) := by
  refine ⟨witnessEnds, fun _ ↦ 2, fun _ ↦ 2, 3, ?_⟩
  dsimp only
  set F := cutFamily witnessEnds
  have hV : 2 ≤ Fintype.card (Fin 3) := by decide
  have hF : F.Nonempty := cutFamily_nonempty witnessEnds hV
  have hcuts : ∀ U : Finset (Fin 3), Cslib.WeightedCut.IsNonTrivialCut U →
      (3 : ℝ) < setSum (fun _ ↦ 2) (Cslib.Multigraph.edgeCut witnessEnds U) := by
    intro U hU
    have hcard : (2 : ℝ) ≤ ((Cslib.Multigraph.edgeCut witnessEnds U).card : ℝ) :=
      Nat.cast_le.mpr (witness_card_cut_ge_two hU)
    rw [setSum_const]
    linarith
  have hC2_mem : ({2, 3} : Finset (Fin 4)) ∈ F := by
    refine (mem_cutFamily witnessEnds).mpr ⟨{2}, ?_, witness_edgeCut_two⟩
    exact Cslib.WeightedCut.isNonTrivialCut_singleton hV 2
  have hL_formula : ∀ lam : ℝ, 0 ≤ lam →
      innerMin F (setSum fun _ ↦ 2) (setSum fun _ ↦ 2) lam = 2 * min 2 (lam * 2) := by
    intro lam hlam
    rw [innerMin_linear_eq_min_truncatedWeight hF]
    have htrunc_const : ∀ S : Finset (Fin 4),
        setSum (truncatedWeight (fun _ ↦ 2) (fun _ ↦ 2) lam) S =
          (S.card : ℝ) * min 2 (lam * 2) := by
      intro S
      have hfn : truncatedWeight (fun _ : Fin 4 ↦ (2 : ℝ)) (fun _ ↦ 2) lam =
          fun _ ↦ min 2 (lam * 2) := by
        funext e
        exact truncatedWeight_const 2 2 lam e
      rw [hfn]
      exact setSum_const (min 2 (lam * 2)) S
    have hmin_nn : 0 ≤ min (2 : ℝ) (lam * 2) := le_min (by norm_num) (by linarith)
    apply le_antisymm
    · have hle := csInf_le
        (F.finite_toSet.image (setSum (truncatedWeight (fun _ ↦ 2) (fun _ ↦ 2) lam))).bddBelow
        ⟨({2, 3} : Finset (Fin 4)), hC2_mem, rfl⟩
      rw [htrunc_const] at hle
      have hcard2 : (({2, 3} : Finset (Fin 4)).card : ℝ) = 2 := by norm_num
      rwa [hcard2] at hle
    · rw [le_csInf_iff (F.finite_toSet.image _).bddBelow (hF.to_set.image _)]
      rintro _ ⟨C, hC, rfl⟩
      obtain ⟨U, hU, rfl⟩ := (mem_cutFamily witnessEnds).mp hC
      rw [htrunc_const]
      have hcard : (2 : ℝ) ≤ ((Cslib.Multigraph.edgeCut witnessEnds U).card : ℝ) :=
        Nat.cast_le.mpr (witness_card_cut_ge_two hU)
      nlinarith
  have hmax1 : IsLagrangianMaximizer F (setSum fun _ ↦ 2) (setSum fun _ ↦ 2) 3 1 := by
    refine ⟨by norm_num, fun μ hμ ↦ ?_⟩
    rw [lagrangianRelaxation_eq_innerMin_sub hF, lagrangianRelaxation_eq_innerMin_sub hF,
      hL_formula μ hμ, hL_formula 1 (by norm_num)]
    rcases le_or_gt μ 1 with hle | hgt
    · rw [min_eq_right (by linarith : μ * 2 ≤ 2), min_eq_left (by norm_num : (2 : ℝ) ≤ 1 * 2)]
      linarith
    · rw [min_eq_left (by linarith : (2 : ℝ) ≤ μ * 2), min_eq_left (by norm_num : (2 : ℝ) ≤ 1 * 2)]
      linarith
  have hL1 : innerMin F (setSum fun _ ↦ 2) (setSum fun _ ↦ 2) 1 = 4 := by
    rw [hL_formula 1 (by norm_num)]
    norm_num
  have hΛ1 : lagrangianDual F (setSum fun _ ↦ 2) (setSum fun _ ↦ 2) 3 = 1 := by
    rw [← hmax1.eq_lagrangianDual, lagrangianRelaxation_eq_innerMin_sub hF, hL1]
    norm_num
  have hopt_feas : IsFeasiblePair F (setSum fun _ ↦ 2) 3 {2, 3} {2} := by
    refine ⟨hC2_mem, by decide, ?_⟩
    rw [setSum_singleton]
    norm_num
  have hopt2 : interdictionOpt F (setSum fun _ ↦ 2) (setSum fun _ ↦ 2) 3 = 2 := by
    apply le_antisymm
    · have hle := interdictionOpt_le (f := setSum fun _ ↦ 2) hopt_feas
      have hval : setSum (fun _ : Fin 4 ↦ (2 : ℝ)) (({2, 3} : Finset (Fin 4)) \ {2}) = 2 := by
        have hsdiff : ({2, 3} : Finset (Fin 4)) \ {2} = {3} := by decide
        rw [hsdiff, setSum_singleton]
      linarith
    · rw [le_interdictionOpt_iff hF (by rw [setSum_empty]; norm_num)]
      rintro C R ⟨hCF, hRC, hRcost⟩
      obtain ⟨U, hU, rfl⟩ := (mem_cutFamily witnessEnds).mp hCF
      have hCcard : 2 ≤ (Cslib.Multigraph.edgeCut witnessEnds U).card :=
        witness_card_cut_ge_two hU
      have hRcard_real : (R.card : ℝ) * 2 ≤ 3 := by
        rwa [setSum_const] at hRcost
      have hRcard : R.card ≤ 1 := by
        by_contra hgt
        have h2 : (2 : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast (show 2 ≤ R.card by omega)
        linarith
      have hsdiff_card : 1 ≤ ((Cslib.Multigraph.edgeCut witnessEnds U) \ R).card := by
        rw [Finset.card_sdiff_of_subset hRC]
        omega
      have hval : setSum (fun _ : Fin 4 ↦ (2 : ℝ))
          ((Cslib.Multigraph.edgeCut witnessEnds U) \ R) =
          (((Cslib.Multigraph.edgeCut witnessEnds U) \ R).card : ℝ) * 2 :=
        setSum_const 2 _
      have hcast : (1 : ℝ) ≤ (((Cslib.Multigraph.edgeCut witnessEnds U) \ R).card : ℝ) := by
        exact_mod_cast hsdiff_card
      linarith
  have hopt_sol : IsOptimalSolution F (setSum fun _ ↦ 2) (setSum fun _ ↦ 2) 3 {2, 3} {2} := by
    refine ⟨hopt_feas, ?_⟩
    rw [hopt2]
    have hsdiff : ({2, 3} : Finset (Fin 4)) \ {2} = {3} := by decide
    rw [hsdiff, setSum_singleton]
  obtain ⟨tSeq, htSeq⟩ :=
    exists_seqDecisionTree_computes hF (setSum fun _ ↦ 2) (setSum fun _ ↦ 2)
  obtain ⟨P, tPar, hbPar, htPar⟩ :=
    exists_parDecisionTree_computes hF (setSum fun _ ↦ 2) (setSum fun _ ↦ 2)
  exact ⟨rfl, fun _ ↦ by norm_num, fun _ ↦ by norm_num, by norm_num, hV, hcuts, hmax1, hΛ1,
    hopt2, hopt_sol, hL1,
    ⟨tSeq, htSeq, seqParametricSearch_correct hF ⟨1, hmax1⟩ htSeq⟩,
    ⟨P, tPar, hbPar, htPar, parParametricSearch_correct hF ⟨1, hmax1⟩ htPar⟩⟩

end Papers.arxiv_2604_23334
