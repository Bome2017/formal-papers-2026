module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shimin Zhang, Yechuan Xia, Chunxiao Li,
   Jianwen Li, Moshe Y. Vardi, Vijay Ganesh, "Understanding CDCL Solvers via Scalability Studies
   and Proofdoors", arXiv:2605.15506, https://arxiv.org/abs/2605.15506. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth
public import Papers.arxiv_2605_15506.Absorption

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-!
# Proofdoor Decompositions, Incidence Pathwidth Bounds, Strongest Proofdoors, and Absorption

This module formalizes Section 3.3 and Section 3.4 from Shimin Zhang, Yechuan Xia, Chunxiao Li,
Jianwen Li,
Moshe Y. Vardi, and Vijay Ganesh, *"Understanding CDCL Solvers via Scalability Studies and
Proofdoors"* (`arXiv:2605.15506`).

Clause-variable incidence pathwidth is defined on the genuine bipartite `SimpleGraph` of clauses
and occurring variables using `SimpleGraph.HasPathwidthLe` from
`PaperLib.Combinatorics.StructuralDecomposition.Pathwidth`.

## Main definitions

* `Papers.arxiv_2605_15506.incidenceGraph`: the bipartite clause-variable incidence
  `SimpleGraph` of a CNF formula.
* `Papers.arxiv_2605_15506.ProofdoorDecomposition`: proofdoor decomposition of an unsatisfiable
  CNF formula (`def:proofdoordecomp`, `main.tex:408-426`).
* `Papers.arxiv_2605_15506.ProofdoorDecomposition.HasBounds`,
  `Papers.arxiv_2605_15506.HasProofdoorParams`: proofdoors with parameters $(c, w, s)$
  (`def:proofdoors`, `main.tex:432-447`).
* `Papers.arxiv_2605_15506.HasSmallProofdoors`: families admitting small proofdoors with
  $c = O(n)$, $w = O(\log n)$, $s = O(\log n)$ (`def:smallpfd`, `main.tex:450-454`).
* `Papers.arxiv_2605_15506.ProofdoorDecomposition.IsStrongest`,
  `Papers.arxiv_2605_15506.dpStrongestProofdoor`: strongest proofdoors
  (`def:strongest-proofdoor`, `main.tex:456-463`).
* `Papers.arxiv_2605_15506.AbsorbsProofdoor`: proofdoor absorption
  (`def:proofdoor-absorption`, `main.tex:480-486`).

## Main results

* `Papers.arxiv_2605_15506.ProofdoorDecomposition.prefix_entails_interpolant`,
  `Papers.arxiv_2605_15506.ProofdoorDecomposition.not_satisfiable_of_two_le`:
  soundness of proofdoor interpolation chains.
* `Papers.arxiv_2605_15506.ProofdoorDecomposition.localVars_step_eq_chunkLocalVars`:
  formal verification of the identity $L(I_{j-1} \wedge A_j, A_{j+1} \wedge \cdots \wedge A_K)
  = X_j$ (`main.tex:461`).
* `Papers.arxiv_2605_15506.isStrongest_dpStrongestProofdoor`,
  `Papers.arxiv_2605_15506.ProofdoorDecomposition.IsStrongest.entails_other`:
  existence and minimality of strongest proofdoors.
* `Papers.arxiv_2605_15506.hasProofdoorParams_of_card_le_and_pathwidth`,
  `Papers.arxiv_2605_15506.hasSmallProofdoors_of_const_bounds`:
  automatic $s \le c$ dependency bound and constant-parameter smallness (`main.tex:725-739`).
* `Papers.arxiv_2605_15506.absorbsProofdoor_of_absorbs_strongest_primeImplicates` and
  `Papers.arxiv_2605_15506.not_absorbsProofdoor_of_absorbs_dpStrongestProofdoor`:
  prime-implicate sufficiency vs. DP-strongest counterexample for proofdoor absorption.
* `Papers.arxiv_2605_15506.proofdoor_nonvacuity`:
  concrete non-degenerate 3-chunk witness with verified incidence pathwidth $\le 1$.
-/

public section

namespace Papers.arxiv_2605_15506

open Cslib.Logic.PL

variable {V : Type*}

/-! ### Bipartite clause-variable incidence graph -/

/-- The bipartite clause-variable incidence graph of a CNF formula `φ`: left vertices index
clauses `Fin φ.length`, right vertices are occurring variables `{v : V // v ∈ φ.vars}`, and a
clause vertex `i` is adjacent to a variable vertex `v` iff `v` appears in clause `φ[i]`. -/
def incidenceGraph (φ : CNF V) : SimpleGraph (Fin φ.length ⊕ {v : V // v ∈ φ.vars}) where
  Adj x y :=
    match x, y with
    | Sum.inl i, Sum.inr v => ∃ b : Bool, (v.1, b) ∈ φ[i]
    | Sum.inr v, Sum.inl i => ∃ b : Bool, (v.1, b) ∈ φ[i]
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

/-- Adjacency characterization in `incidenceGraph φ` between a clause index and a variable. -/
theorem incidenceGraph_adj_inl_inr {φ : CNF V} (i : Fin φ.length) (v : {v : V // v ∈ φ.vars}) :
    (incidenceGraph φ).Adj (Sum.inl i) (Sum.inr v) ↔ ∃ b : Bool, (v.1, b) ∈ φ[i] :=
  Iff.rfl

/-- Adjacency characterization in `incidenceGraph φ` between a variable and a clause index. -/
theorem incidenceGraph_adj_inr_inl {φ : CNF V} (v : {v : V // v ∈ φ.vars}) (i : Fin φ.length) :
    (incidenceGraph φ).Adj (Sum.inr v) (Sum.inl i) ↔ ∃ b : Bool, (v.1, b) ∈ φ[i] :=
  Iff.rfl

/-- No two clause vertices are adjacent in `incidenceGraph φ`. -/
theorem not_incidenceGraph_adj_inl_inl {φ : CNF V} (i j : Fin φ.length) :
    ¬ (incidenceGraph φ).Adj (Sum.inl i) (Sum.inl j) :=
  id

/-- No two variable vertices are adjacent in `incidenceGraph φ`. -/
theorem not_incidenceGraph_adj_inr_inr {φ : CNF V} (u v : {v : V // v ∈ φ.vars}) :
    ¬ (incidenceGraph φ).Adj (Sum.inr u) (Sum.inr v) :=
  id

/-- Every CNF formula has finite incidence graph and hence bounded incidence pathwidth
at most `φ.length + φ.vars.toFinset.card - 1`. -/
theorem incidenceGraph_hasPathwidthLe_card [DecidableEq V] (φ : CNF V) :
    (incidenceGraph φ).HasPathwidthLe (φ.length + φ.vars.toFinset.card - 1) := by
  have hfinVar : Finite {v : V // v ∈ φ.vars} := by
    refine Finite.of_equiv {v : V // v ∈ φ.vars.toFinset} ?_
    exact
      { toFun := fun v ↦ ⟨v.1, List.mem_toFinset.mp v.2⟩
        invFun := fun v ↦ ⟨v.1, List.mem_toFinset.mpr v.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hpw := (incidenceGraph φ).hasPathwidthLe_natCard_sub_one
  have hcardVar : Nat.card {v : V // v ∈ φ.vars} = φ.vars.toFinset.card := by
    have hEq : Nat.card {v : V // v ∈ φ.vars} = Nat.card {v : V // v ∈ φ.vars.toFinset} :=
      Nat.card_congr
        { toFun := fun v ↦ ⟨v.1, List.mem_toFinset.mpr v.2⟩
          invFun := fun v ↦ ⟨v.1, List.mem_toFinset.mp v.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hEq, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hcardSum : Nat.card (Fin φ.length ⊕ {v : V // v ∈ φ.vars}) =
      φ.length + φ.vars.toFinset.card := by
    rw [Nat.card_sum, Nat.card_fin, hcardVar]
  rwa [hcardSum] at hpw

/-! ### Chunk partitions and Proofdoor Decomposition (`def:proofdoordecomp`, `main.tex:408-426`) -/

/-- Conjunction of all chunks $A_1 \wedge \cdots \wedge A_K$. -/
def chunksFormula {K : ℕ} (chunks : Fin K → CNF V) : CNF V :=
  (List.finRange K).flatMap chunks

/-- Prefix conjunction $A_1 \wedge \cdots \wedge A_{j+1}$ (0-indexed up to `j`). -/
def prefixFormula {K : ℕ} (chunks : Fin K → CNF V) (j : ℕ) : CNF V :=
  ((List.finRange K).filter fun i ↦ decide (i.1 ≤ j)).flatMap chunks

/-- Suffix conjunction $A_{j+2} \wedge \cdots \wedge A_K$ (0-indexed strictly after `j`). -/
def suffixFormula {K : ℕ} (chunks : Fin K → CNF V) (j : ℕ) : CNF V :=
  ((List.finRange K).filter fun i ↦ decide (j < i.1)).flatMap chunks

/-- Chunk-local variables $X_i$: variables of `chunks i` that do not appear in any later chunk
$A_m$ with $m > i$ (`main.tex:417`). -/
def chunkLocalVars [DecidableEq V] {K : ℕ} (chunks : Fin K → CNF V) (i : Fin K) : Finset V :=
  (chunks i).vars.toFinset \ (suffixFormula chunks i.1).vars.toFinset

/-- Helper returning $I_{j-1}$ for `j ≥ 1` and $I_0 = \top = []$ for `j = 0`. -/
def prevInterp {K : ℕ} (interpolants : Fin (K - 1) → CNF V) (j : ℕ) : CNF V :=
  if h : 0 < j ∧ j - 1 < K - 1 then interpolants ⟨j - 1, h.2⟩ else []

/-- Evaluation of `chunksFormula chunks`. -/
theorem eval_chunksFormula_iff {K : ℕ} (chunks : Fin K → CNF V) (σ : V → Bool) :
    (chunksFormula chunks).eval σ = true ↔ ∀ i : Fin K, (chunks i).eval σ = true := by
  simp only [chunksFormula, CNF.eval_flatMap_eq_true_iff, List.mem_finRange, true_implies]

/-- Evaluation of `prefixFormula chunks j`. -/
theorem eval_prefixFormula_iff {K : ℕ} (chunks : Fin K → CNF V) (j : ℕ) (σ : V → Bool) :
    (prefixFormula chunks j).eval σ = true ↔ ∀ i : Fin K, i.1 ≤ j → (chunks i).eval σ = true := by
  simp only [prefixFormula, CNF.eval_flatMap_eq_true_iff, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq]

/-- Evaluation of `suffixFormula chunks j`. -/
theorem eval_suffixFormula_iff {K : ℕ} (chunks : Fin K → CNF V) (j : ℕ) (σ : V → Bool) :
    (suffixFormula chunks j).eval σ = true ↔ ∀ i : Fin K, j < i.1 → (chunks i).eval σ = true := by
  simp only [suffixFormula, CNF.eval_flatMap_eq_true_iff, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq]

/-- Variables of `suffixFormula chunks j` are those appearing in some chunk `i` with `j < i`. -/
theorem mem_vars_suffixFormula_iff {K : ℕ} {chunks : Fin K → CNF V} {j : ℕ} {v : V} :
    v ∈ (suffixFormula chunks j).vars ↔ ∃ i : Fin K, j < i.1 ∧ v ∈ (chunks i).vars := by
  simp only [suffixFormula, CNF.mem_vars, List.mem_flatMap, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨C, ⟨i, hi, hCi⟩, b, hb⟩
    exact ⟨i, hi, C, hCi, b, hb⟩
  · rintro ⟨i, hi, C, hCi, b, hb⟩
    exact ⟨C, ⟨i, hi, hCi⟩, b, hb⟩

/-- Variables of `suffixFormula chunks j` split cleanly into `chunks (j+1)` and
`suffixFormula chunks (j+1)`. -/
theorem mem_vars_suffixFormula_pred_iff {K : ℕ} {chunks : Fin K → CNF V} {j : ℕ}
    (hj : j < K) (hpos : 0 < j) {v : V} :
    v ∈ (suffixFormula chunks (j - 1)).vars ↔
      v ∈ (chunks ⟨j, hj⟩).vars ∨ v ∈ (suffixFormula chunks j).vars := by
  simp only [mem_vars_suffixFormula_iff]
  constructor
  · rintro ⟨i, hi, hv⟩
    by_cases hij : i.1 = j
    · left
      have hiEq : i = ⟨j, hj⟩ := Fin.ext hij
      exact hiEq ▸ hv
    · exact Or.inr ⟨i, by omega, hv⟩
  · rintro (hv | ⟨i, hi, hv⟩)
    · exact ⟨⟨j, hj⟩, by dsimp; omega, hv⟩
    · exact ⟨i, by omega, hv⟩

/-- **Definition `def:proofdoordecomp`** (`main.tex:408-426`): a proofdoor decomposition of an
unsatisfiable CNF formula `F` consists of `K ≥ 1` chunks `A_1, ..., A_K` partitioning `F`
together with `K - 1` CNF interpolants `I_1, ..., I_{K-1}` such that `I_1` interpolates from
`A_1` to `A_2 ∧ ... ∧ A_K` and each subsequent `I_j` interpolates from `I_{j-1} ∧ A_j` to
`A_{j+1} ∧ ... ∧ A_K`. -/
structure ProofdoorDecomposition (F : CNF V) where
  /-- Number of chunks $K \ge 1$. -/
  K : ℕ
  /-- At least one chunk. -/
  hK : 1 ≤ K
  /-- The chunks $A_1, \dots, A_K$ (0-indexed). -/
  chunks : Fin K → CNF V
  /-- The interpolants $I_1, \dots, I_{K-1}$ (0-indexed). -/
  interpolants : Fin (K - 1) → CNF V
  /-- `F` is unsatisfiable. -/
  unsat : ¬ F.Satisfiable
  /-- The chunks partition the clauses of `F`. -/
  chunks_perm : List.Perm F (chunksFormula chunks)
  /-- Each `I_j` interpolates from `I_{j-1} ∧ A_j` to `A_{j+1} ∧ ... ∧ A_K`. -/
  interp_spec : ∀ j : Fin (K - 1),
    IsCNFInterpolant (prevInterp interpolants j.1 ++ chunks ⟨j.1, by omega⟩)
      (suffixFormula chunks j.1) (interpolants j)

/-- Permuted CNF formulas have identical Boolean evaluation. -/
private theorem eval_eq_of_perm {φ ψ : CNF V} (h : List.Perm φ ψ) (σ : V → Bool) :
    φ.eval σ = ψ.eval σ := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  exact ⟨fun hφ C hC ↦ hφ C (h.mem_iff.mpr hC), fun hψ C hC ↦ hψ C (h.mem_iff.mp hC)⟩

/-- Inductively, the prefix $A_1 \wedge \cdots \wedge A_{j+1}$ entails the interpolant
$I_{j+1}$. -/
theorem ProofdoorDecomposition.prefix_entails_interpolant {F : CNF V}
    (P : ProofdoorDecomposition F) (j : Fin (P.K - 1)) :
    CNFEntails (prefixFormula P.chunks j.1) (P.interpolants j) := by
  rcases j with ⟨m, hm⟩
  induction m with
  | zero =>
    rw [cnfEntails_iff]
    intro σ hpref
    have h0 := cnfEntails_iff.mp (P.interp_spec ⟨0, hm⟩).entails σ
    refine h0 ?_
    have hA0 : (P.chunks ⟨0, by omega⟩).eval σ = true :=
      (eval_prefixFormula_iff P.chunks 0 σ).mp hpref ⟨0, by omega⟩ le_rfl
    simpa [prevInterp] using hA0
  | succ m ih =>
    rw [cnfEntails_iff]
    intro σ hpref
    have hm' : m < P.K - 1 := by omega
    have hpref_m : (prefixFormula P.chunks m).eval σ = true := by
      rw [eval_prefixFormula_iff] at hpref ⊢
      intro i hi
      exact hpref i (by dsimp at *; omega)
    have hIm : (P.interpolants ⟨m, hm'⟩).eval σ = true :=
      cnfEntails_iff.mp (ih hm') σ hpref_m
    have hAm1 : (P.chunks ⟨m + 1, by omega⟩).eval σ = true :=
      (eval_prefixFormula_iff P.chunks (m + 1) σ).mp hpref ⟨m + 1, by omega⟩ le_rfl
    have hstep := cnfEntails_iff.mp (P.interp_spec ⟨m + 1, hm⟩).entails σ
    refine hstep ?_
    have hprev : prevInterp P.interpolants (m + 1) = P.interpolants ⟨m, hm'⟩ := by
      simp [prevInterp, hm']
    rw [hprev, CNF.eval_append, hIm, hAm1]
    rfl

/-- For any proofdoor decomposition with `K ≥ 2`, the final interpolant $I_{K-1}$ and the final
chunk $A_K$ are jointly unsatisfiable (Figure 1, `main.tex:255`). -/
theorem ProofdoorDecomposition.last_interpolant_unsat_with_last_chunk {F : CNF V}
    (P : ProofdoorDecomposition F) (hK2 : 2 ≤ P.K) :
    ¬ (P.interpolants ⟨P.K - 2, by omega⟩ ++ P.chunks ⟨P.K - 1, by omega⟩).Satisfiable := by
  have hspec := (P.interp_spec ⟨P.K - 2, by omega⟩).unsat_right
  rintro ⟨σ, hσ⟩
  rw [CNF.eval_append, Bool.and_eq_true] at hσ
  refine hspec ⟨σ, ?_⟩
  rw [CNF.eval_append, Bool.and_eq_true, eval_suffixFormula_iff]
  refine ⟨hσ.1, fun i hi ↦ ?_⟩
  have hiEq : i = ⟨P.K - 1, by omega⟩ := Fin.ext (by dsimp at hi ⊢; omega)
  exact hiEq ▸ hσ.2

/-- Soundness of proofdoor interpolation chains: when `K ≥ 2`, the interpolation chain alone
forces `F` to be unsatisfiable without invoking the `unsat` field. -/
theorem not_satisfiable_of_proofdoor_chain {F : CNF V} {K : ℕ} (hK2 : 2 ≤ K)
    {chunks : Fin K → CNF V} {interpolants : Fin (K - 1) → CNF V}
    (hperm : List.Perm F (chunksFormula chunks))
    (hspec : ∀ j : Fin (K - 1),
      IsCNFInterpolant (prevInterp interpolants j.1 ++ chunks ⟨j.1, by omega⟩)
        (suffixFormula chunks j.1) (interpolants j)) :
    ¬ F.Satisfiable := by
  have hpref : ∀ (m : ℕ) (hm : m < K - 1) (σ : V → Bool),
      (∀ i : Fin K, i.1 ≤ m → (chunks i).eval σ = true) →
      (interpolants ⟨m, hm⟩).eval σ = true := by
    intro m
    induction m with
    | zero =>
      intro hm σ hσ
      have h0 := cnfEntails_iff.mp (hspec ⟨0, hm⟩).entails σ
      refine h0 ?_
      simpa [prevInterp] using hσ ⟨0, by omega⟩ le_rfl
    | succ m ih =>
      intro hm σ hσ
      have hm' : m < K - 1 := by omega
      have hIm := ih hm' σ fun i hi ↦ hσ i (by omega)
      have hAm1 := hσ ⟨m + 1, by omega⟩ le_rfl
      have hprev : prevInterp interpolants (m + 1) = interpolants ⟨m, hm'⟩ := by
        simp [prevInterp, hm']
      have hstep := cnfEntails_iff.mp (hspec ⟨m + 1, hm⟩).entails σ
      refine hstep ?_
      rw [hprev, CNF.eval_append, hIm, hAm1]
      rfl
  rintro ⟨σ, hσ⟩
  rw [eval_eq_of_perm hperm, eval_chunksFormula_iff] at hσ
  have hlast := hpref (K - 2) (by omega) σ fun i _ ↦ hσ i
  have hunsat := (hspec ⟨K - 2, by omega⟩).unsat_right
  refine hunsat ⟨σ, ?_⟩
  rw [CNF.eval_append, Bool.and_eq_true, eval_suffixFormula_iff]
  exact ⟨hlast, fun i _ ↦ hσ i⟩

/-- **Verification of the local-variable identity (`main.tex:461`)**: in every proofdoor
decomposition, the local variables of `I_{j-1} ∧ A_j` relative to `A_{j+1} ∧ ... ∧ A_K` equal
precisely $X_j = \mathrm{Var}(A_j) \setminus \mathrm{Var}(A_{j+1} \wedge \cdots \wedge A_K)$. -/
theorem ProofdoorDecomposition.localVars_step_eq_chunkLocalVars [DecidableEq V] {F : CNF V}
    (P : ProofdoorDecomposition F) (j : Fin (P.K - 1)) :
    localVars (prevInterp P.interpolants j.1 ++ P.chunks ⟨j.1, by omega⟩)
      (suffixFormula P.chunks j.1) = chunkLocalVars P.chunks ⟨j.1, by omega⟩ := by
  rcases j with ⟨k, hk⟩
  ext v
  simp only [mem_localVars_iff, chunkLocalVars, Finset.mem_sdiff, List.mem_toFinset,
    CNF.vars_append, List.mem_append]
  constructor
  · rintro ⟨hprev | hAj, hnotSuf⟩
    · cases k with
      | zero =>
        simp [prevInterp, CNF.vars] at hprev
      | succ m =>
        have hm : m < P.K - 1 := by omega
        have hprevEq : prevInterp P.interpolants (m + 1) = P.interpolants ⟨m, hm⟩ := by
          simp [prevInterp, hm]
        rw [hprevEq] at hprev
        have hSufPrev := ((P.interp_spec ⟨m, hm⟩).vars_subset v hprev).2
        have hsplit := (mem_vars_suffixFormula_pred_iff (chunks := P.chunks)
          (j := m + 1) (by omega) (by omega)).mp (by simpa using hSufPrev)
        rcases hsplit with hAj' | hSuf'
        · exact ⟨hAj', hnotSuf⟩
        · exact absurd hSuf' hnotSuf
    · exact ⟨hAj, hnotSuf⟩
  · rintro ⟨hAj, hnotSuf⟩
    exact ⟨Or.inr hAj, hnotSuf⟩

/-! ### Proofdoors with bounds and Small Proofdoors (`def:proofdoors`, `def:smallpfd`) -/

/-- **Definition `def:proofdoors`** (`main.tex:432-447`): a proofdoor decomposition `P` satisfies
parameter bounds `(c, w, s)` (with $c, w, s \ge 1$) iff:
1. every interpolant $I_j$ has at most $c$ clauses,
2. for every $j$ and every clause $C \in I_j$, there is a subformula $S \subseteq I_{j-1}$ of
   at most $s$ clauses with $A_j \wedge S \models C$,
3. the final interpolant $I_{K-1}$ (when $K \ge 2$) has at most $s$ clauses, and
4. every chunk $A_j$ has clause-variable incidence pathwidth at most $w$. -/
def ProofdoorDecomposition.HasBounds {F : CNF V} (P : ProofdoorDecomposition F)
    (c w s : ℕ) : Prop :=
  1 ≤ c ∧ 1 ≤ w ∧ 1 ≤ s ∧
    (∀ j : Fin (P.K - 1), (P.interpolants j).length ≤ c) ∧
    (∀ j : Fin (P.K - 1), ∀ C ∈ P.interpolants j,
      ∃ S : CNF V, (∀ D ∈ S, D ∈ prevInterp P.interpolants j.1) ∧
        S.length ≤ s ∧ CNFEntailsClause (P.chunks ⟨j.1, by omega⟩ ++ S) C) ∧
    (∀ h : 2 ≤ P.K, (P.interpolants ⟨P.K - 2, by omega⟩).length ≤ s) ∧
    (∀ i : Fin P.K, (incidenceGraph (P.chunks i)).HasPathwidthLe w)

/-- Semantic characterization of `ProofdoorDecomposition.HasBounds`. -/
theorem ProofdoorDecomposition.hasBounds_iff {F : CNF V} {P : ProofdoorDecomposition F}
    {c w s : ℕ} :
    P.HasBounds c w s ↔
      1 ≤ c ∧ 1 ≤ w ∧ 1 ≤ s ∧
      (∀ j : Fin (P.K - 1), (P.interpolants j).length ≤ c) ∧
      (∀ j : Fin (P.K - 1), ∀ C ∈ P.interpolants j,
        ∃ S : CNF V, (∀ D ∈ S, D ∈ prevInterp P.interpolants j.1) ∧
          S.length ≤ s ∧ CNFEntailsClause (P.chunks ⟨j.1, by omega⟩ ++ S) C) ∧
      (∀ h : 2 ≤ P.K, (P.interpolants ⟨P.K - 2, by omega⟩).length ≤ s) ∧
      (∀ i : Fin P.K, (incidenceGraph (P.chunks i)).HasPathwidthLe w) :=
  Iff.rfl

/-- `F` admits a proofdoor with parameters `(c, w, s)` (`def:proofdoors`, `main.tex:432-447`). -/
def HasProofdoorParams (F : CNF V) (c w s : ℕ) : Prop :=
  ∃ P : ProofdoorDecomposition F, P.HasBounds c w s

/-- Monotonicity of `HasProofdoorParams` in `(c, w, s)`. -/
theorem HasProofdoorParams.mono {F : CNF V} {c w s c' w' s' : ℕ}
    (h : HasProofdoorParams F c w s) (hc : c ≤ c') (hw : w ≤ w') (hs : s ≤ s') :
    HasProofdoorParams F c' w' s' := by
  obtain ⟨P, h1c, h1w, h1s, hcl, hdep, hlast, hpw⟩ := h
  refine ⟨P, by omega, by omega, by omega,
    fun j ↦ (hcl j).trans hc,
    fun j C hC ↦ let ⟨S, hSsub, hSlen, hSent⟩ := hdep j C hC
      ⟨S, hSsub, hSlen.trans hs, hSent⟩,
    fun h2 ↦ (hlast h2).trans hs,
    fun i ↦ (hpw i).mono hw⟩

/-- **Section 5.3 observation (`main.tex:737-739`)**: whenever every interpolant of `P` has at
most `c` clauses and every chunk has incidence pathwidth at most `w`, taking $S(C) = I_{j-1}$
immediately yields `P.HasBounds c w c`. -/
theorem ProofdoorDecomposition.hasBounds_of_card_le_and_pathwidth {F : CNF V}
    (P : ProofdoorDecomposition F) {c w : ℕ} (hc : 1 ≤ c) (hw : 1 ≤ w)
    (hcl : ∀ j : Fin (P.K - 1), (P.interpolants j).length ≤ c)
    (hpw : ∀ i : Fin P.K, (incidenceGraph (P.chunks i)).HasPathwidthLe w) :
    P.HasBounds c w c := by
  refine ⟨hc, hw, hc, hcl, ?_, fun h2 ↦ hcl ⟨P.K - 2, by omega⟩, hpw⟩
  intro j C hC
  refine ⟨prevInterp P.interpolants j.1, fun _ hD ↦ hD, ?_, ?_⟩
  · unfold prevInterp
    split_ifs with h
    · exact hcl ⟨j.1 - 1, h.2⟩
    · simp
  · rw [cnfEntailsClause_iff]
    intro σ hσ
    rw [CNF.eval_append, Bool.and_eq_true] at hσ
    have hI := cnfEntails_iff.mp (P.interp_spec j).entails σ (by
      rw [CNF.eval_append, hσ.2, hσ.1]; rfl)
    exact (CNF.eval_eq_true_iff σ _).mp hI C hC

/-- Corollary of `ProofdoorDecomposition.hasBounds_of_card_le_and_pathwidth` for
`HasProofdoorParams`. -/
theorem hasProofdoorParams_of_card_le_and_pathwidth {F : CNF V} (P : ProofdoorDecomposition F)
    {c w : ℕ} (hc : 1 ≤ c) (hw : 1 ≤ w)
    (hcl : ∀ j : Fin (P.K - 1), (P.interpolants j).length ≤ c)
    (hpw : ∀ i : Fin P.K, (incidenceGraph (P.chunks i)).HasPathwidthLe w) :
    HasProofdoorParams F c w c :=
  ⟨P, P.hasBounds_of_card_le_and_pathwidth hc hw hcl hpw⟩

/-- **Definition `def:smallpfd`** (`main.tex:450-454`): a family of unsatisfiable CNF formulas
`family : ℕ → CNF V` admits *small proofdoors* if there exist parameter sequences `c, w, s` with
`HasProofdoorParams (family k) (c k) (w k) (s k)` satisfying $c = O(n)$, $w = O(\log n)$, and
$s = O(\log n)$, where $n(k) = |\mathrm{Var}(\mathrm{family}\; k)|$. -/
def HasSmallProofdoors [DecidableEq V] (family : ℕ → CNF V) : Prop :=
  ∃ c w s : ℕ → ℕ,
    (∀ k, HasProofdoorParams (family k) (c k) (w k) (s k)) ∧
    (fun k ↦ (c k : ℝ)) =O[Filter.atTop] (fun k ↦ ((family k).vars.toFinset.card : ℝ)) ∧
    (fun k ↦ (w k : ℝ)) =O[Filter.atTop] (fun k ↦ Real.log ((family k).vars.toFinset.card : ℝ)) ∧
    (fun k ↦ (s k : ℝ)) =O[Filter.atTop] (fun k ↦ Real.log ((family k).vars.toFinset.card : ℝ))

/-- **Section 5.3 observation (`main.tex:725-739`)**: a family with constant proofdoor parameters
`(c₀, w₀, s₀)` whose variable count is eventually at least `2` admits small proofdoors. -/
theorem hasSmallProofdoors_of_const_bounds [DecidableEq V] {family : ℕ → CNF V}
    {c₀ w₀ s₀ : ℕ} (hparam : ∀ k, HasProofdoorParams (family k) c₀ w₀ s₀)
    (hvars : ∀ᶠ k in Filter.atTop, 2 ≤ (family k).vars.toFinset.card) :
    HasSmallProofdoors family := by
  refine ⟨fun _ ↦ c₀, fun _ ↦ w₀, fun _ ↦ s₀, hparam, ?_, ?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound (c₀ : ℝ) ?_
    filter_upwards [hvars] with k hk
    have hcard : (1 : ℝ) ≤ ((family k).vars.toFinset.card : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ (family k).vars.toFinset.card)
    rw [Real.norm_natCast, Real.norm_natCast]
    nlinarith
  · have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    refine Asymptotics.IsBigO.of_bound ((w₀ : ℝ) / Real.log 2) ?_
    filter_upwards [hvars] with k hk
    have hle : Real.log 2 ≤ Real.log ((family k).vars.toFinset.card : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hk)
    have hpos : 0 ≤ Real.log ((family k).vars.toFinset.card : ℝ) := le_of_lt (hlog2.trans_le hle)
    rw [Real.norm_natCast, Real.norm_of_nonneg hpos]
    have hmul : (w₀ : ℝ) = ((w₀ : ℝ) / Real.log 2) * Real.log 2 := by
      field_simp [ne_of_gt hlog2]
    calc (w₀ : ℝ) = ((w₀ : ℝ) / Real.log 2) * Real.log 2 := hmul
      _ ≤ ((w₀ : ℝ) / Real.log 2) * Real.log ((family k).vars.toFinset.card : ℝ) :=
        mul_le_mul_of_nonneg_left hle (div_nonneg (Nat.cast_nonneg w₀) (le_of_lt hlog2))
  · have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    refine Asymptotics.IsBigO.of_bound ((s₀ : ℝ) / Real.log 2) ?_
    filter_upwards [hvars] with k hk
    have hle : Real.log 2 ≤ Real.log ((family k).vars.toFinset.card : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hk)
    have hpos : 0 ≤ Real.log ((family k).vars.toFinset.card : ℝ) := le_of_lt (hlog2.trans_le hle)
    rw [Real.norm_natCast, Real.norm_of_nonneg hpos]
    have hmul : (s₀ : ℝ) = ((s₀ : ℝ) / Real.log 2) * Real.log 2 := by
      field_simp [ne_of_gt hlog2]
    calc (s₀ : ℝ) = ((s₀ : ℝ) / Real.log 2) * Real.log 2 := hmul
      _ ≤ ((s₀ : ℝ) / Real.log 2) * Real.log ((family k).vars.toFinset.card : ℝ) :=
        mul_le_mul_of_nonneg_left hle (div_nonneg (Nat.cast_nonneg s₀) (le_of_lt hlog2))

/-! ### Strongest Proofdoors (`def:strongest-proofdoor`, `main.tex:456-463`) -/

/-- **Definition `def:strongest-proofdoor`** (`main.tex:456-463`): a proofdoor decomposition `P`
is a *strongest proofdoor* iff each interpolant `I_j` is semantically equivalent to the strongest
interpolant $\exists X_j.\, (I_{j-1} \wedge A_j)$ of
`(I_{j-1} ∧ A_j, A_{j+1} ∧ ... ∧ A_K)`. -/
def ProofdoorDecomposition.IsStrongest {F : CNF V} (P : ProofdoorDecomposition F) : Prop :=
  ∀ j : Fin (P.K - 1), ∀ σ : V → Bool,
    (P.interpolants j).eval σ = true ↔
      strongestInterpolantSem (prevInterp P.interpolants j.1 ++ P.chunks ⟨j.1, by omega⟩)
        (suffixFormula P.chunks j.1) σ

/-- Recursive DP construction of the strongest interpolant sequence `(I_1, ..., I_{K-1})` for a
non-empty chunk decomposition `chunks : Fin K → CNF V` (`1 ≤ K`). -/
def dpStrongestInterpolants [DecidableEq V] {K : ℕ} (hK : 1 ≤ K) (chunks : Fin K → CNF V) :
    (m : ℕ) → m < K - 1 → CNF V
  | 0, _ => dpStrongestInterpolant (chunks ⟨0, by omega⟩) (suffixFormula chunks 0)
  | m + 1, hm =>
    dpStrongestInterpolant
      (dpStrongestInterpolants hK chunks m (by omega) ++ chunks ⟨m + 1, by omega⟩)
      (suffixFormula chunks (m + 1))

private def dpStrongestFun [DecidableEq V] {K : ℕ} (hK : 1 ≤ K) (chunks : Fin K → CNF V) :
    Fin (K - 1) → CNF V :=
  fun j ↦ dpStrongestInterpolants hK chunks j.1 j.2

private theorem dpStrongestInterpolants_prev_unsat [DecidableEq V] {K : ℕ} (hK : 1 ≤ K)
    {chunks : Fin K → CNF V} (hunsat : ¬ (chunksFormula chunks).Satisfiable) :
    ∀ (m : ℕ) (hm : m < K - 1),
      ¬ ((prevInterp (dpStrongestFun hK chunks) m ++ chunks ⟨m, by omega⟩) ++
          suffixFormula chunks m).Satisfiable ∧
      IsCNFInterpolant (prevInterp (dpStrongestFun hK chunks) m ++ chunks ⟨m, by omega⟩)
        (suffixFormula chunks m) (dpStrongestFun hK chunks ⟨m, hm⟩) ∧
      ∀ σ, (dpStrongestFun hK chunks ⟨m, hm⟩).eval σ = true ↔
        strongestInterpolantSem (prevInterp (dpStrongestFun hK chunks) m ++ chunks ⟨m, by omega⟩)
          (suffixFormula chunks m) σ := by
  intro m
  induction m with
  | zero =>
    intro hm
    have hprev : prevInterp (dpStrongestFun hK chunks) 0 = [] := by simp [prevInterp]
    have huns0 : ¬ ((prevInterp (dpStrongestFun hK chunks) 0 ++ chunks ⟨0, by omega⟩) ++
        suffixFormula chunks 0).Satisfiable := by
      rintro ⟨σ, hσ⟩
      rw [hprev, List.nil_append, CNF.eval_append, Bool.and_eq_true, eval_suffixFormula_iff] at hσ
      refine hunsat ⟨σ, (eval_chunksFormula_iff chunks σ).mpr fun i ↦ ?_⟩
      by_cases hi0 : i.1 = 0
      · have hiEq : i = ⟨0, by omega⟩ := Fin.ext hi0
        exact hiEq ▸ hσ.1
      · exact hσ.2 i (by omega)
    have hI0 : dpStrongestFun hK chunks ⟨0, hm⟩ =
        dpStrongestInterpolant (prevInterp (dpStrongestFun hK chunks) 0 ++ chunks ⟨0, by omega⟩)
          (suffixFormula chunks 0) := by
      simp [dpStrongestFun, hprev, dpStrongestInterpolants]
    refine ⟨huns0, hI0 ▸ isCNFInterpolant_dpStrongestInterpolant huns0, fun σ ↦ ?_⟩
    rw [hI0]
    exact eval_dpStrongestInterpolant_iff _ _ σ
  | succ m ih =>
    intro hm
    have hm' : m < K - 1 := by omega
    obtain ⟨_, hIm, _⟩ := ih hm'
    have hprev : prevInterp (dpStrongestFun hK chunks) (m + 1) =
        dpStrongestFun hK chunks ⟨m, hm'⟩ := by simp [prevInterp, hm']
    have hunsS : ¬ ((prevInterp (dpStrongestFun hK chunks) (m + 1) ++ chunks ⟨m + 1, by omega⟩) ++
        suffixFormula chunks (m + 1)).Satisfiable := by
      rintro ⟨σ, hσ⟩
      rw [hprev, CNF.eval_append, CNF.eval_append, Bool.and_eq_true, Bool.and_eq_true,
        eval_suffixFormula_iff] at hσ
      refine hIm.unsat_right ⟨σ, ?_⟩
      rw [CNF.eval_append, Bool.and_eq_true, eval_suffixFormula_iff]
      refine ⟨hσ.1.1, fun i hi ↦ ?_⟩
      by_cases him : i.1 = m + 1
      · have hiEq : i = ⟨m + 1, by omega⟩ := Fin.ext him
        exact hiEq ▸ hσ.1.2
      · exact hσ.2 i (by omega)
    have hIS : dpStrongestFun hK chunks ⟨m + 1, hm⟩ =
        dpStrongestInterpolant
          (prevInterp (dpStrongestFun hK chunks) (m + 1) ++ chunks ⟨m + 1, by omega⟩)
          (suffixFormula chunks (m + 1)) := by
      simp [dpStrongestFun, hprev, dpStrongestInterpolants]
    refine ⟨hunsS, hIS ▸ isCNFInterpolant_dpStrongestInterpolant hunsS, fun σ ↦ ?_⟩
    rw [hIS]
    exact eval_dpStrongestInterpolant_iff _ _ σ

/-- Every unsatisfiable chunk partition of `F` admits a DP-computed strongest proofdoor
decomposition (`def:strongest-proofdoor`, `main.tex:456-463`). -/
def dpStrongestProofdoor [DecidableEq V] {F : CNF V} {K : ℕ} (hK : 1 ≤ K)
    (chunks : Fin K → CNF V) (hunsat : ¬ F.Satisfiable)
    (hperm : List.Perm F (chunksFormula chunks)) : ProofdoorDecomposition F where
  K := K
  hK := hK
  chunks := chunks
  interpolants := dpStrongestFun hK chunks
  unsat := hunsat
  chunks_perm := hperm
  interp_spec := fun j ↦ by
    have hunsatC : ¬ (chunksFormula chunks).Satisfiable := fun ⟨σ, hσ⟩ ↦
      hunsat ⟨σ, (eval_eq_of_perm hperm σ).trans hσ⟩
    exact (dpStrongestInterpolants_prev_unsat hK hunsatC j.1 j.2).2.1

/-- `dpStrongestProofdoor` is indeed a strongest proofdoor (`def:strongest-proofdoor`). -/
theorem isStrongest_dpStrongestProofdoor [DecidableEq V] {F : CNF V} {K : ℕ} (hK : 1 ≤ K)
    (chunks : Fin K → CNF V) (hunsat : ¬ F.Satisfiable)
    (hperm : List.Perm F (chunksFormula chunks)) :
    (dpStrongestProofdoor hK chunks hunsat hperm).IsStrongest := by
  intro j σ
  have hunsatC : ¬ (chunksFormula chunks).Satisfiable := fun ⟨σ, hσ⟩ ↦
    hunsat ⟨σ, (eval_eq_of_perm hperm σ).trans hσ⟩
  exact (dpStrongestInterpolants_prev_unsat hK hunsatC j.1 j.2).2.2 σ

/-- **Minimality of strongest proofdoors**: if `P` is a strongest proofdoor and `Q` is any
proofdoor decomposition on the same chunk sequence, then $P.I_j \models Q.I_j$ for every `j`. -/
theorem ProofdoorDecomposition.IsStrongest.entails_other {F : CNF V}
    {P Q : ProofdoorDecomposition F} (hP : P.IsStrongest)
    (hK : Q.K = P.K) (hchunks : ∀ i : Fin P.K, Q.chunks ⟨i.1, by omega⟩ = P.chunks i)
    (j : Fin (P.K - 1)) :
    CNFEntails (P.interpolants j) (Q.interpolants ⟨j.1, by omega⟩) := by
  rcases j with ⟨m, hm⟩
  induction m with
  | zero =>
    rw [cnfEntails_iff]
    intro σ hP0
    have hsem := strongestInterpolantSem_iff.mp ((hP ⟨0, hm⟩ σ).mp hP0)
    obtain ⟨τ, hagree, hA0⟩ := hsem
    have hA0' : (prevInterp Q.interpolants 0 ++ Q.chunks ⟨0, by omega⟩).eval τ = true := by
      have hc := hchunks ⟨0, by omega⟩
      simpa [prevInterp, hc] using hA0
    have hQ0τ : (Q.interpolants ⟨0, by omega⟩).eval τ = true :=
      cnfEntails_iff.mp (Q.interp_spec ⟨0, by omega⟩).entails τ hA0'
    have hcongr : (Q.interpolants ⟨0, by omega⟩).eval σ =
        (Q.interpolants ⟨0, by omega⟩).eval τ := by
      refine CNF.eval_congr fun v hv ↦ ?_
      have hvs := (Q.interp_spec ⟨0, by omega⟩).vars_subset v hv
      have hvSuf : v ∈ (suffixFormula P.chunks 0).vars := by
        obtain ⟨i, hi, hvi⟩ := mem_vars_suffixFormula_iff.mp hvs.2
        refine mem_vars_suffixFormula_iff.mpr ⟨⟨i.1, by omega⟩, hi, ?_⟩
        simpa [hchunks ⟨i.1, by omega⟩] using hvi
      exact (hagree v fun h ↦ h.2 hvSuf).symm
    rwa [hcongr]
  | succ m ih =>
    rw [cnfEntails_iff]
    intro σ hPm1
    have hm' : m < P.K - 1 := by omega
    have hsem := strongestInterpolantSem_iff.mp ((hP ⟨m + 1, hm⟩ σ).mp hPm1)
    obtain ⟨τ, hagree, hPrem⟩ := hsem
    have hprevP : prevInterp P.interpolants (m + 1) = P.interpolants ⟨m, hm'⟩ := by
      simp [prevInterp, hm']
    have hprevQ : prevInterp Q.interpolants (m + 1) = Q.interpolants ⟨m, by omega⟩ := by
      have hmQ : m < Q.K - 1 := by omega
      simp [prevInterp, hmQ]
    rw [hprevP, CNF.eval_append, Bool.and_eq_true] at hPrem
    have hQmτ : (Q.interpolants ⟨m, by omega⟩).eval τ = true :=
      cnfEntails_iff.mp (ih hm') τ hPrem.1
    have hAm1τ : (Q.chunks ⟨m + 1, by omega⟩).eval τ = true := by
      have hc := hchunks ⟨m + 1, by omega⟩
      simpa [hc] using hPrem.2
    have hQm1τ : (Q.interpolants ⟨m + 1, by omega⟩).eval τ = true :=
      cnfEntails_iff.mp (Q.interp_spec ⟨m + 1, by omega⟩).entails τ (by
        rw [hprevQ, CNF.eval_append, hQmτ, hAm1τ]; rfl)
    have hcongr : (Q.interpolants ⟨m + 1, by omega⟩).eval σ =
        (Q.interpolants ⟨m + 1, by omega⟩).eval τ := by
      refine CNF.eval_congr fun v hv ↦ ?_
      have hvs := (Q.interp_spec ⟨m + 1, by omega⟩).vars_subset v hv
      have hvSuf : v ∈ (suffixFormula P.chunks (m + 1)).vars := by
        obtain ⟨i, hi, hvi⟩ := mem_vars_suffixFormula_iff.mp hvs.2
        refine mem_vars_suffixFormula_iff.mpr ⟨⟨i.1, by omega⟩, hi, ?_⟩
        simpa [hchunks ⟨i.1, by omega⟩] using hvi
      exact (hagree v fun h ↦ h.2 hvSuf).symm
    rwa [hcongr]

/-! ### Proofdoor Absorption (`def:proofdoor-absorption`, `main.tex:480-486`) -/

/-- **Definition `def:proofdoor-absorption`** (`main.tex:480-486`): a CNF formula `G` absorbs a
proofdoor decomposition `P` iff `G` absorbs every interpolant `P.interpolants j`. -/
def AbsorbsProofdoor [DecidableEq V] (G : CNF V) {F : CNF V}
    (P : ProofdoorDecomposition F) : Prop :=
  ∀ j : Fin (P.K - 1), AbsorbsCNF G (P.interpolants j)

/-- **Repaired proofdoor absorption theorem**: if `P` is a strongest proofdoor and `G` absorbs
the prime-implicate closure `primeImplicatesCNF (P.interpolants j)` at every step `j`, then `G`
absorbs every proofdoor `Q` on the same chunk sequence. -/
theorem absorbsProofdoor_of_absorbs_strongest_primeImplicates [DecidableEq V] {F G : CNF V}
    {P Q : ProofdoorDecomposition F} (hP : P.IsStrongest)
    (hK : Q.K = P.K) (hchunks : ∀ i : Fin P.K, Q.chunks ⟨i.1, by omega⟩ = P.chunks i)
    (hG : ∀ j : Fin (P.K - 1), AbsorbsCNF G (primeImplicatesCNF (P.interpolants j))) :
    AbsorbsProofdoor G Q := by
  intro j
  rw [absorbsCNF_iff]
  intro C hC
  by_cases htaut : IsTautology C
  · exact absorbsClause_of_isTautology G htaut
  · let jP : Fin (P.K - 1) := ⟨j.1, by omega⟩
    have hent : CNFEntailsClause (P.interpolants jP) C := by
      rw [cnfEntailsClause_iff]
      intro σ hσ
      have hQ := cnfEntails_iff.mp (hP.entails_other hK hchunks jP) σ hσ
      exact (CNF.eval_eq_true_iff σ _).mp hQ C hC
    obtain ⟨D, hder, hsub⟩ := exists_derives_subset_of_entails htaut hent
    have hmem : D.toFinset.toList ∈ primeImplicatesCNF (P.interpolants jP) :=
      mem_primeImplicatesCNF_iff.mpr
        ⟨D.toFinset, derives_toFinset_subset_literalPool hder, ⟨D, hder, rfl⟩, rfl⟩
    have hDsub : D.toFinset.toList.toFinset ⊆ C.toFinset := by
      intro l hl
      exact hsub (Finset.mem_toList.mp (List.mem_toFinset.mp hl))
    exact absorbsClause_of_subset (absorbsCNF_iff.mp (hG jP) _ hmem) hDsub

/-- **Proofdoor-level counterexample (`main.tex:687-690`)**: absorbing the DP-computed strongest
proofdoor of a decomposition does *not* imply absorbing every proofdoor on the same chunks. -/
theorem not_absorbsProofdoor_of_absorbs_dpStrongestProofdoor :
    ∃ (F G : CNF (Fin 4)) (P Q : ProofdoorDecomposition F),
      P.IsStrongest ∧
      ∃ (_hK : Q.K = P.K),
      (∀ i : Fin P.K, Q.chunks ⟨i.1, by omega⟩ = P.chunks i) ∧
      AbsorbsProofdoor G P ∧
      ¬ AbsorbsProofdoor G Q := by
  let chunks : Fin 2 → CNF (Fin 4) := fun i ↦ if i.1 = 0 then ceA else ceB
  have hchunksEq : chunksFormula chunks = ceA ++ ceB := by
    simp [chunksFormula, chunks, List.finRange_succ]
  obtain ⟨hunsat, _, _, _, hI, _, habsIs, hnotI, _, _⟩ := counterexample_absorption_main
  have hperm : List.Perm (ceA ++ ceB) (chunksFormula chunks) := hchunksEq ▸ List.Perm.refl _
  let P : ProofdoorDecomposition (ceA ++ ceB) :=
    dpStrongestProofdoor (by omega) chunks hunsat hperm
  let Q : ProofdoorDecomposition (ceA ++ ceB) :=
    { K := 2
      hK := by omega
      chunks := chunks
      interpolants := fun _ ↦ ceI
      unsat := hunsat
      chunks_perm := hperm
      interp_spec := fun j ↦ by
        rcases j with ⟨m, hm⟩
        have hm0 : m = 0 := by omega
        subst hm0
        have hprev : prevInterp (K := 2) (fun _ : Fin 1 ↦ ceI) 0 = [] := by
          simp [prevInterp]
        have hch : chunks ⟨0, by omega⟩ = ceA := by simp [chunks]
        have hsuf : suffixFormula chunks 0 = ceB := by
          simp [suffixFormula, chunks, List.finRange_succ]
        change IsCNFInterpolant
          (prevInterp (K := 2) (fun _ : Fin 1 ↦ ceI) 0 ++ chunks ⟨0, by omega⟩)
          (suffixFormula chunks 0) ceI
        rw [hprev, List.nil_append, hch, hsuf]
        exact hI }
  refine ⟨ceA ++ ceB, ceF, P, Q, isStrongest_dpStrongestProofdoor _ _ _ _, rfl,
    fun _ ↦ rfl, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    have hm0 : m = 0 := by
      dsimp [P, dpStrongestProofdoor] at hm
      omega
    subst hm0
    have hPj : P.interpolants ⟨0, hm⟩ = dpStrongestInterpolant ceA ceB := by
      have hsuf : suffixFormula chunks 0 = ceB := by
        simp [suffixFormula, chunks, List.finRange_succ]
      change dpStrongestInterpolant (chunks ⟨0, by omega⟩) (suffixFormula chunks 0) = _
      rw [hsuf]
      simp [chunks]
    rw [hPj]
    exact habsIs (localVarList ceA ceB) (toFinset_localVarList ceA ceB)
  · intro habsQ
    exact hnotI (habsQ ⟨0, by dsimp [Q]; omega⟩)

/-! ### Non-degenerate 3-chunk proofdoor witness with verified incidence pathwidth -/

/-- Explicit width-`≤ 1` path decomposition of `incidenceGraph` for a 1-clause 1-variable chunk. -/
private theorem hasPathwidthLe_one_of_card_le_two {W : Type*} [Fintype W] (G : SimpleGraph W)
    (hcard : Fintype.card W ≤ 2) : G.HasPathwidthLe 1 := by
  refine ⟨1, fun _ ↦ Set.univ, G.isPathDecomposition_trivial, fun _ ↦ ⟨Set.finite_univ, ?_⟩⟩
  rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  omega

/-- Concrete non-degenerate 3-chunk ($K = 3$) witness inhabiting `ProofdoorDecomposition`,
`HasBounds 1 1 1` (with genuine `SimpleGraph.HasPathwidthLe 1` on every chunk's bipartite
incidence graph), `IsStrongest`, and `AbsorbsProofdoor`. -/
theorem proofdoor_nonvacuity :
    ∃ (F : CNF (Fin 3)) (P : ProofdoorDecomposition F),
      P.K = 3 ∧
      (∀ i : Fin P.K, (P.chunks i).Satisfiable) ∧
      P.HasBounds 1 1 1 ∧
      P.IsStrongest ∧
      AbsorbsProofdoor F P := by
  let A0 : CNF (Fin 3) := [[(0, true)]]
  let A1 : CNF (Fin 3) := [[(0, false), (1, true)], [(1, false), (2, true)]]
  let A2 : CNF (Fin 3) := [[(2, false)]]
  let chunks : Fin 3 → CNF (Fin 3) := fun i ↦
    match i.1 with
    | 0 => A0
    | 1 => A1
    | _ => A2
  let I : Fin 2 → CNF (Fin 3) := fun j ↦
    match j.1 with
    | 0 => [[(0, true)]]
    | _ => [[(2, true)]]
  let F : CNF (Fin 3) := chunksFormula chunks
  have hFeq : F = A0 ++ A1 ++ A2 := by
    simp [F, chunksFormula, chunks, List.finRange_succ, List.append_assoc]
  have hunsat : ¬ F.Satisfiable := by
    rintro ⟨σ, hσ⟩
    rw [hFeq] at hσ
    simp only [A0, A1, A2, CNF.eval_append, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons,
      Clause.eval_nil, Literal.eval_mk, Bool.or_false, Bool.and_true, Bool.and_eq_true] at hσ
    cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h2 : σ 2 <;> simp_all
  have hsuf0 : suffixFormula chunks 0 = A1 ++ A2 := by
    simp [suffixFormula, chunks, List.finRange_succ]
  have hsuf1 : suffixFormula chunks 1 = A2 := by
    simp [suffixFormula, chunks, List.finRange_succ]
  let P : ProofdoorDecomposition F :=
    { K := 3
      hK := by omega
      chunks := chunks
      interpolants := I
      unsat := hunsat
      chunks_perm := List.Perm.refl _
      interp_spec := fun j ↦ by
        fin_cases j
        · rw [isCNFInterpolant_iff]
          refine ⟨cnfEntails_iff.mpr fun σ hσ ↦ ?_, ?_, ?_⟩
          · simpa [prevInterp, chunks, I, A0] using hσ
          · rintro ⟨σ, hσ⟩
            rw [hsuf0] at hσ
            simp only [I, A1, A2, CNF.eval_append, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons,
              Clause.eval_nil, Literal.eval_mk, Bool.or_false, Bool.and_true,
              Bool.and_eq_true] at hσ
            cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h2 : σ 2 <;> simp_all
          · intro v hv
            have hv0 : v = 0 := by simpa [I, CNF.vars] using hv
            subst hv0
            rw [hsuf0]
            exact ⟨by decide, by decide⟩
        · rw [isCNFInterpolant_iff]
          refine ⟨cnfEntails_iff.mpr fun σ hσ ↦ ?_, ?_, ?_⟩
          · simp only [prevInterp, chunks, I, A1, CNF.eval_append, CNF.eval_cons, CNF.eval_nil,
              Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, Bool.or_false, Bool.and_true,
              Bool.and_eq_true] at hσ ⊢
            cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h2 : σ 2 <;> simp_all
          · rintro ⟨σ, hσ⟩
            rw [hsuf1] at hσ
            simp only [I, A2, CNF.eval_append, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons,
              Clause.eval_nil, Literal.eval_mk, Bool.or_false, Bool.and_true,
              Bool.and_eq_true] at hσ
            cases h2 : σ 2 <;> simp_all
          · intro v hv
            have hv2 : v = 2 := by simpa [I, CNF.vars] using hv
            subst hv2
            rw [hsuf1]
            exact ⟨by decide, by decide⟩ }
  refine ⟨F, P, rfl, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨fun _ ↦ true, by dsimp [P, chunks, A0]; decide⟩
    · exact ⟨fun _ ↦ true, by dsimp [P, chunks, A1]; decide⟩
    · exact ⟨fun _ ↦ false, by dsimp [P, chunks, A2]; decide⟩
  · -- Verify `HasBounds 1 1 1` including genuine `HasPathwidthLe 1` for each chunk.
    have hpw : ∀ i : Fin 3, (incidenceGraph (chunks i)).HasPathwidthLe 1 := by
      intro i
      fin_cases i
      · -- `A0` has 1 clause and 1 variable (2 vertices total).
        have hA0vars : ∀ v : Fin 3, v ∈ A0.vars ↔ v = 0 := by decide
        have _ : Fintype {v : Fin 3 // v ∈ A0.vars} := Subtype.fintype _
        have hcard : Fintype.card (Fin A0.length ⊕ {v : Fin 3 // v ∈ A0.vars}) ≤ 2 := by
          have h1 : Fintype.card {v : Fin 3 // v ∈ A0.vars} = 1 := by
            refine Fintype.card_eq_one_iff.mpr ⟨⟨0, by decide⟩, fun ⟨v, hv⟩ ↦ Subtype.ext ?_⟩
            exact (hA0vars v).mp hv
          rw [Fintype.card_sum, Fintype.card_fin, h1]
          decide
        exact hasPathwidthLe_one_of_card_le_two (incidenceGraph A0) hcard
      · -- `A1` is the 5-vertex path `0 -- C0 -- 1 -- C1 -- 2` of pathwidth 1.
        let v0 : {v : Fin 3 // v ∈ A1.vars} := ⟨0, by decide⟩
        let v1 : {v : Fin 3 // v ∈ A1.vars} := ⟨1, by decide⟩
        let v2 : {v : Fin 3 // v ∈ A1.vars} := ⟨2, by decide⟩
        let c0 : Fin A1.length := ⟨0, by decide⟩
        let c1 : Fin A1.length := ⟨1, by decide⟩
        let bag : Fin 4 → Set (Fin A1.length ⊕ {v : Fin 3 // v ∈ A1.vars}) := fun k ↦
          match k.1 with
          | 0 => {Sum.inr v0, Sum.inl c0}
          | 1 => {Sum.inl c0, Sum.inr v1}
          | 2 => {Sum.inr v1, Sum.inl c1}
          | _ => {Sum.inl c1, Sum.inr v2}
        refine ⟨4, bag, ⟨by omega, ?_, ?_, ?_⟩, ?_⟩
        · ext x
          simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
          rcases x with c | ⟨v, hv⟩
          · fin_cases c
            · exact ⟨⟨0, by omega⟩, by simp [bag, c0]⟩
            · exact ⟨⟨2, by omega⟩, by simp [bag, c1]⟩
          · fin_cases v
            · exact ⟨⟨0, by omega⟩, by simp [bag, v0]⟩
            · exact ⟨⟨1, by omega⟩, by simp [bag, v1]⟩
            · exact ⟨⟨3, by omega⟩, by simp [bag, v2]⟩
        · intro x y hxy
          rcases x with c | ⟨v, hv⟩ <;> rcases y with c' | ⟨v', hv'⟩
          · exact False.elim hxy
          · fin_cases c <;> fin_cases v'
            · exact ⟨⟨0, by omega⟩, by simp [bag, c0, v0]⟩
            · exact ⟨⟨1, by omega⟩, by simp [bag, c0, v1]⟩
            · exact False.elim (by dsimp only [chunks] at hxy; simp [incidenceGraph, A1] at hxy)
            · exact False.elim (by dsimp only [chunks] at hxy; simp [incidenceGraph, A1] at hxy)
            · exact ⟨⟨2, by omega⟩, by simp [bag, c1, v1]⟩
            · exact ⟨⟨3, by omega⟩, by simp [bag, c1, v2]⟩
          · fin_cases c' <;> fin_cases v
            · exact ⟨⟨0, by omega⟩, by simp [bag, c0, v0]⟩
            · exact ⟨⟨1, by omega⟩, by simp [bag, c0, v1]⟩
            · exact False.elim (by dsimp only [chunks] at hxy; simp [incidenceGraph, A1] at hxy)
            · exact False.elim (by dsimp only [chunks] at hxy; simp [incidenceGraph, A1] at hxy)
            · exact ⟨⟨2, by omega⟩, by simp [bag, c1, v1]⟩
            · exact ⟨⟨3, by omega⟩, by simp [bag, c1, v2]⟩
          · exact False.elim hxy
        · intro i j l hij hjl x hx
          by_cases heq1 : i = j
          · exact heq1 ▸ hx.1
          · by_cases heq2 : j = l
            · exact heq2 ▸ hx.2
            · have hlt1 : i.1 < j.1 := lt_of_le_of_ne hij (fun h ↦ heq1 (Fin.ext h))
              have hlt2 : j.1 < l.1 := lt_of_le_of_ne hjl (fun h ↦ heq2 (Fin.ext h))
              -- Since `i < j < l` in `Fin 4`, `i.1 + 2 ≤ l.1`, so `bag i` and `bag l` are disjoint.
              exfalso
              have hdisj : i.1 = 0 ∧ l.1 = 2 ∨ i.1 = 0 ∧ l.1 = 3 ∨ i.1 = 1 ∧ l.1 = 3 := by omega
              simp only [bag, Set.mem_inter_iff] at hx
              rcases hdisj with ⟨hi, hl⟩ | ⟨hi, hl⟩ | ⟨hi, hl⟩ <;>
                rw [hi, hl] at hx <;>
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx <;>
                rcases hx with ⟨h1 | h1, h2 | h2⟩ <;>
                subst h1 <;>
                simp [v0, v1, v2, c0, c1] at h2
        · intro k
          fin_cases k <;>
            exact ⟨Set.toFinite _, (Set.ncard_insert_le _ _).trans (by simp)⟩
      · -- `A2` has 1 clause and 1 variable (2 vertices total).
        have hA2vars : ∀ v : Fin 3, v ∈ A2.vars ↔ v = 2 := by decide
        have _ : Fintype {v : Fin 3 // v ∈ A2.vars} := Subtype.fintype _
        have hcard : Fintype.card (Fin A2.length ⊕ {v : Fin 3 // v ∈ A2.vars}) ≤ 2 := by
          have h1 : Fintype.card {v : Fin 3 // v ∈ A2.vars} = 1 := by
            refine Fintype.card_eq_one_iff.mpr ⟨⟨2, by decide⟩, fun ⟨v, hv⟩ ↦ Subtype.ext ?_⟩
            exact (hA2vars v).mp hv
          rw [Fintype.card_sum, Fintype.card_fin, h1]
          decide
        exact hasPathwidthLe_one_of_card_le_two (incidenceGraph A2) hcard
    exact P.hasBounds_of_card_le_and_pathwidth le_rfl le_rfl (fun j ↦ by
      fin_cases j <;> dsimp [P, I] <;> decide) hpw
  · -- Verify `P.IsStrongest`.
    intro j σ
    fin_cases j
    · rw [strongestInterpolantSem_iff]
      constructor
      · intro hI0
        refine ⟨σ, fun _ _ ↦ rfl, ?_⟩
        simpa [P, prevInterp, chunks, I, A0] using hI0
      · rintro ⟨τ, hagree, hA0⟩
        have h0 : τ 0 = σ 0 := hagree 0 (by
          rw [hsuf0]
          dsimp [P, prevInterp, chunks, I, A0, A1, A2]
          decide)
        simp only [P, prevInterp, chunks, I, A0, lt_self_iff_false, false_and, ↓reduceDIte,
          List.nil_append, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
          Literal.eval_mk, Bool.or_false, Bool.and_true] at hA0 ⊢
        rwa [← h0]
    · rw [strongestInterpolantSem_iff]
      constructor
      · intro hI1
        have hσ2 : σ 2 = true := by
          simpa [P, I, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil] using hI1
        refine ⟨fun _ ↦ true, fun v hv ↦ ?_, by dsimp [P, prevInterp, chunks, I, A1]; decide⟩
        have hv2 : v = 2 → (fun _ : Fin 3 ↦ true) v = σ v := fun h ↦ h ▸ hσ2.symm
        fin_cases v
        · exfalso
          exact hv ⟨by dsimp [P, prevInterp, chunks, I, A1]; decide,
            by rw [hsuf1]; decide⟩
        · exfalso
          exact hv ⟨by dsimp [P, prevInterp, chunks, I, A1]; decide,
            by rw [hsuf1]; decide⟩
        · exact hv2 rfl
      · rintro ⟨τ, hagree, hPrem⟩
        have h2 : τ 2 = σ 2 := hagree 2 (by
          rw [hsuf1]
          dsimp [P, prevInterp, chunks, I, A1, A2]
          decide)
        simp only [P, prevInterp, chunks, I, A1, CNF.eval_append, CNF.eval_cons, CNF.eval_nil,
          Clause.eval_cons, Clause.eval_nil, Literal.eval_mk, Bool.or_false, Bool.and_true,
          Bool.and_eq_true] at hPrem ⊢
        cases h0 : τ 0 <;> cases h1 : τ 1 <;> cases h2' : τ 2 <;> simp_all
  · -- Verify `AbsorbsProofdoor F P`.
    have hbot : UPDerivesBot F := by
      have h0 : UPDerivesLit F (0, true) :=
        upDerivesLit_of_singleton (by rw [hFeq]; simp [A0])
      have h1 : UPDerivesLit F (1, true) := by
        refine UPDerivesLit.step (C := [(0, false), (1, true)]) (by rw [hFeq]; simp [A1])
          (by simp) fun k hk hne ↦ ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl
        · exact h0
        · exact absurd rfl hne
      have h2 : UPDerivesLit F (2, true) := by
        refine UPDerivesLit.step (C := [(1, false), (2, true)]) (by rw [hFeq]; simp [A1])
          (by simp) fun k hk hne ↦ ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl
        · exact h1
        · exact absurd rfl hne
      exact upDerivesBot_of_complementary h2
        (upDerivesLit_of_singleton (by rw [hFeq]; simp [A2, Std.Sat.Literal.negate]))
    intro j
    rw [absorbsCNF_iff]
    intro C _
    exact absorbsClause_of_upDerivesBot hbot C

end Papers.arxiv_2605_15506
