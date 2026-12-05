module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthekeyan Chandrasekaran, Raymond Jiang,
   Krishna Kalathur, "Multi-tier Flexible Graph Connectivity", arXiv:2608.28313,
   https://arxiv.org/abs/2608.28313. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_28313.MultiObjMinCut

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Min-Cardinality `k`-tier FGC (Section 3 and Theorem 1.2)

Formalizes Section 3 and Theorem 1.2 of *Multi-tier Flexible Graph Connectivity*
(`arXiv:2608.28313`, `main.tex`, L123-125, L535-643):

* **Definition 3.1** (`def:setfamiliescovers`, `main.tex`, L538-550): intermediate requirement
  tuples `baseReq` (`𝒬^1_{q_1}`) and `stepReq` (`𝒬^i_j`), violated cut families `violatedCuts`
  (`H^i_j(F)`), `IsExcludingCover`, and `IsMinimalExcludingCover`.
* **Proposition 3.2** (`prop:mincoverforest`, `main.tex`, L552-557): every inclusion-wise
  minimal `F`-excluding `𝒞`-cover is acyclic (`acyclic_of_isMinimalExcludingCover`) and has
  cardinality at most `|V| - 1` (`card_le_sub_one_of_isMinimalExcludingCover`).
* **Lemma 3.3** (`lem:violated`, `main.tex`, L559-569): structural characterization of every
  cut `R ∈ H^i_j(F)` (`violatedCuts_spec`).
* **Proposition 3.4** (`lem:polyviolated`, `main.tex`, L573-601): multiobjective min-cut
  enumeration of `H^i_j(F)` (`violatedWeights`, `enumerateViolatedCuts_spec`) and greedy
  pruning to compute a minimal `F`-excluding `H^i_j(F)`-cover (`computeMinimalExcludingCover`,
  `computeMinimalExcludingCover_spec`).
* **Algorithm 3 & Theorem 1.2** (`alg:Unit-Cost`, `thm:cardinality`, `main.tex`, L123-125,
  L604-643): parametric `(α + 2(q_k - q_1)/q_1)`-approximation given any `α`-approximate
  `q_1`-ECSS subroutine (`unitCostAlg`, `unitCostAlg_spec`), plus a self-contained constructive
  Nagamochi–Ibaraki `2`-approximation for `q_1`-ECSS (`nagamochiIbarakiQECSS_spec`) yielding a
  fully constructive `2 q_k / q_1`-approximation (`unitCostTwoApprox_spec`).
-/

public section

namespace Papers.arxiv_2608_28313

open Finset
open Cslib.WeightedCut

section Def31SetFamiliesAndCovers

/-- Base requirement tuple `𝒬^1_{q_1} = (q_1, q_1, …, q_1)` (`main.tex`, L541). -/
def baseReq {k : ℕ} (Q : TierReq k) (hk : 0 < k) : TierReq k where
  req := fun _ ↦ Q.req ⟨0, hk⟩
  mono := fun _ _ _ ↦ le_rfl

/-- Intermediate requirement tuple `𝒬^i_j` (`main.tex`, L543) using `0`-based tier index `i`
(`0 < i.val`, corresponding to `i + 1` in the paper) and step `0 ≤ j ≤ q_i - q_{i-1}`:
entry `a` equals `q_a` for `a < i` and `q_{i-1} + j` for `a ≥ i`. -/
def stepReq {k : ℕ} (Q : TierReq k) (i : Fin k) (hi : 0 < i.val) (j : ℕ) : TierReq k where
  req := fun a ↦ if a.val < i.val then Q.req a else Q.req ⟨i.val - 1, by omega⟩ + j
  mono := by
    intro a b hab
    dsimp only
    split_ifs with ha hb hb
    · exact Q.mono hab
    · have ha' : a ≤ ⟨i.val - 1, by omega⟩ := Fin.le_def.mpr (by dsimp only; omega)
      exact (Q.mono ha').trans (Nat.le_add_right _ j)
    · exfalso
      have : a.val ≤ b.val := hab
      omega
    · exact le_rfl

/-- Violated cut family `H^i_j(F)` (`main.tex`, L544) for `0`-based tier index `i` (`0 < i.val`)
and step `1 ≤ j`: nontrivial cuts `R` that are `(𝒯, 𝒬^i_{j-1})`-safe yet `(𝒯, 𝒬^i_j)`-unsafe
in `(V, F)`. -/
noncomputable def violatedCuts {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (Q : TierReq k) (i : Fin k) (hi : 0 < i.val)
    (j : ℕ) (F : Finset (Sym2 V)) : Finset (Finset V) := by
  classical
  exact (nonTrivialCuts V).filter fun R ↦
    IsSafeCut T (stepReq Q i hi (j - 1)) F R ∧ ¬ IsSafeCut T (stepReq Q i hi j) F R

/-- Membership characterization for `violatedCuts`. -/
lemma mem_violatedCuts {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} {T : TierSystem G k} {Q : TierReq k} {i : Fin k}
    {hi : 0 < i.val} {j : ℕ} {F : Finset (Sym2 V)} {R : Finset V} :
    R ∈ violatedCuts T Q i hi j F ↔
      IsNonTrivialCut R ∧ IsSafeCut T (stepReq Q i hi (j - 1)) F R ∧
        ¬ IsSafeCut T (stepReq Q i hi j) F R := by
  classical
  unfold violatedCuts
  simp only [Finset.mem_filter, mem_nonTrivialCuts]

/-- An `F`-excluding `𝒞`-cover is a subset `C ⊆ E \ F` with `|δ(R) ∩ C| ≥ 1` for every `R ∈ 𝒞`
(`main.tex`, L546). -/
def IsExcludingCover {V : Type*} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (F : Finset (Sym2 V)) (𝒞 : Finset (Finset V)) (C : Finset (Sym2 V)) : Prop :=
  C ⊆ G.edgeFinset \ F ∧ ∀ R ∈ 𝒞, 1 ≤ (cutEdges C R).card

/-- Characterization of `IsExcludingCover`. -/
lemma isExcludingCover_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {F : Finset (Sym2 V)} {𝒞 : Finset (Finset V)} {C : Finset (Sym2 V)} :
    IsExcludingCover G F 𝒞 C ↔ C ⊆ G.edgeFinset \ F ∧ ∀ R ∈ 𝒞, 1 ≤ (cutEdges C R).card :=
  Iff.rfl

/-- An inclusion-wise minimal `F`-excluding `𝒞`-cover (`main.tex`, L546). -/
def IsMinimalExcludingCover {V : Type*} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (F : Finset (Sym2 V)) (𝒞 : Finset (Finset V)) (C : Finset (Sym2 V)) : Prop :=
  IsExcludingCover G F 𝒞 C ∧ ∀ e ∈ C, ¬ IsExcludingCover G F 𝒞 (C.erase e)

/-- Characterization of `IsMinimalExcludingCover`. -/
lemma isMinimalExcludingCover_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {F : Finset (Sym2 V)} {𝒞 : Finset (Finset V)} {C : Finset (Sym2 V)} :
    IsMinimalExcludingCover G F 𝒞 C ↔
      IsExcludingCover G F 𝒞 C ∧ ∀ e ∈ C, ¬ IsExcludingCover G F 𝒞 (C.erase e) :=
  Iff.rfl

/-- A `q`-edge-connected spanning subgraph (`q`-ECSS) of `G` (`main.tex`, L123, L612). -/
def IsQECSS {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (q : ℕ) (F : Finset (Sym2 V)) : Prop :=
  F ⊆ G.edgeFinset ∧ ∀ R : Finset V, IsNonTrivialCut R → q ≤ (cutEdges F R).card

/-- Characterization of `IsQECSS`. -/
lemma isQECSS_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {q : ℕ} {F : Finset (Sym2 V)} :
    IsQECSS G q F ↔
      F ⊆ G.edgeFinset ∧ ∀ R : Finset V, IsNonTrivialCut R → q ≤ (cutEdges F R).card :=
  Iff.rfl

/-- `IsQECSS G q₁ F` is equivalent to `IsTierFGC T (baseReq Q hk) F` (`main.tex`, L627). -/
lemma isQECSS_iff_isTierFGC_baseReq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k) (T : TierSystem G k) (Q : TierReq k)
    {F : Finset (Sym2 V)} :
    IsQECSS G (Q.req ⟨0, hk⟩) F ↔ IsTierFGC T (baseReq Q hk) F := by
  rw [isQECSS_iff, isTierFGC_iff]
  constructor
  · rintro ⟨hF, hcut⟩
    refine ⟨hF, fun R hR ↦ (isSafeCut_iff).mpr ⟨⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩, ?_⟩⟩
    rw [tierCutEdges_top T hk hF R]
    exact hcut R hR
  · rintro ⟨hF, hsafe⟩
    refine ⟨hF, fun R hR ↦ ?_⟩
    rcases (isSafeCut_iff).mp (hsafe R hR) with ⟨a, ha⟩
    have hsub : tierCutEdges T F R a ⊆ cutEdges F R := by
      rw [tierCutEdges_eq_cutEdges_inter]
      exact Finset.inter_subset_left
    exact ha.trans (Finset.card_le_card hsub)

end Def31SetFamiliesAndCovers

section Prop32MinimalCoverAcyclic

private lemma cutEdges_union_eq {V : Type*} [DecidableEq V] (A B : Finset (Sym2 V))
    (R : Finset V) : cutEdges (A ∪ B) R = cutEdges A R ∪ cutEdges B R := by
  ext e
  simp only [Finset.mem_union, mem_cutEdges]
  tauto

private lemma reachable_of_walk_edges_sub {V : Type*} {S S' : Finset (Sym2 V)} {a b : V}
    (w : (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Walk a b)
    (hsub : ∀ e ∈ w.edges, e ∈ S') :
    (SimpleGraph.fromEdgeSet (S' : Set (Sym2 V))).Reachable a b := by
  induction w with
  | nil => exact .rfl
  | @cons x y z hxy w' ih =>
    have hxy' : (SimpleGraph.fromEdgeSet (S' : Set (Sym2 V))).Adj x y :=
      ⟨Finset.mem_coe.mpr (hsub s(x, y) (by simp)), hxy.ne⟩
    exact hxy'.reachable.trans (ih (fun e he ↦ hsub e (by simp [he])))

private lemma exists_cutEdge_of_walk {V : Type*} [DecidableEq V] {S : Finset (Sym2 V)}
    {R : Finset V} {a b : V}
    (w : (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Walk a b)
    (hcross : (a ∈ R ∧ b ∉ R) ∨ (a ∉ R ∧ b ∈ R)) :
    ∃ e ∈ cutEdges S R, True := by
  induction w with
  | nil =>
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact False.elim (h2 h1)
    · exact False.elim (h1 h2)
  | @cons x y z hadj w' ih =>
    by_cases hy : y ∈ R
    · rcases hcross with ⟨hx, hz⟩ | ⟨hx, hz⟩
      · exact ih (.inl ⟨hy, hz⟩)
      · exact ⟨s(x, y), mem_cutEdges.mpr
          ⟨hadj.1, (crossesCut_mk_iff R x y).mpr (.inr ⟨hx, hy⟩)⟩, trivial⟩
    · rcases hcross with ⟨hx, hz⟩ | ⟨hx, hz⟩
      · exact ⟨s(x, y), mem_cutEdges.mpr
          ⟨hadj.1, (crossesCut_mk_iff R x y).mpr (.inl ⟨hx, hy⟩)⟩, trivial⟩
      · exact ih (.inr ⟨hy, hz⟩)

/-- **Proposition 3.2** (`prop:mincoverforest`, `main.tex`, L552-557): every inclusion-wise
minimal `F`-excluding `𝒞`-cover is acyclic. -/
theorem acyclic_of_isMinimalExcludingCover {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {F : Finset (Sym2 V)} {𝒞 : Finset (Finset V)} {C : Finset (Sym2 V)}
    (hmin : IsMinimalExcludingCover G F 𝒞 C) :
    (SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).IsAcyclic := by
  rw [isMinimalExcludingCover_iff] at hmin
  rcases hmin with ⟨hcov, hmin_erase⟩
  rw [isExcludingCover_iff] at hcov
  intro v p hp
  cases p with
  | nil => exact hp.ne_nil rfl
  | @cons _ w _ hadj q =>
    let e : Sym2 V := s(v, w)
    have heC : e ∈ C := hadj.1
    have hnot_in_q : e ∉ q.edges := by
      have hnd := hp.edges_nodup
      rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hq_sub : ∀ e' ∈ q.edges, e' ∈ C.erase e := by
      intro e' he'
      have he'C : e' ∈ C := by
        have hmem := q.edges_subset_edgeSet he'
        induction e' using Sym2.ind with
        | _ a b =>
          have hAdj : (SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).Adj a b := hmem
          exact Finset.mem_coe.mp hAdj.1
      have hne : e' ≠ e := fun h ↦ hnot_in_q (h ▸ he')
      exact Finset.mem_erase.mpr ⟨hne, he'C⟩
    have hq_reach :
        (SimpleGraph.fromEdgeSet ((C.erase e : Finset (Sym2 V)) : Set (Sym2 V))).Reachable w v :=
      reachable_of_walk_edges_sub q hq_sub
    obtain ⟨q'⟩ := hq_reach
    -- Show `C.erase e` is still an `F`-excluding `𝒞`-cover.
    have hcov_erase : IsExcludingCover G F 𝒞 (C.erase e) := by
      rw [isExcludingCover_iff]
      refine ⟨(Finset.erase_subset e C).trans hcov.1, fun R hR ↦ ?_⟩
      obtain ⟨e', he'⟩ := Finset.card_pos.mp (hcov.2 R hR)
      by_cases hEq : e' = e
      · subst hEq
        have hcr := (mem_cutEdges.mp he').2
        have hcross := (crossesCut_mk_iff R v w).mp hcr
        obtain ⟨e'', he'', _⟩ := exists_cutEdge_of_walk q' (by tauto)
        exact Finset.card_pos.mpr ⟨e'', he''⟩
      · exact Finset.card_pos.mpr ⟨e', mem_cutEdges.mpr
          ⟨Finset.mem_erase.mpr ⟨hEq, (mem_cutEdges.mp he').1⟩, (mem_cutEdges.mp he').2⟩⟩
    exact hmin_erase e heC hcov_erase

private lemma reachable_sup_edge_split_mc {V : Type*} (H : SimpleGraph V) {u v x y : V}
    (hreach : (H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Reachable x y) :
    H.Reachable x y ∨
      (H.Reachable x u ∧ H.Reachable v y) ∨
      (H.Reachable x v ∧ H.Reachable u y) := by
  rcases hreach with ⟨w⟩
  induction w with
  | nil => exact .inl .rfl
  | @cons a b c hadj _ ihw =>
    rcases hadj with hH | ⟨hEq, _⟩
    · rcases ihw with h0 | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact .inl (hH.reachable.trans h0)
      · exact .inr (.inl ⟨hH.reachable.trans ha, hb⟩)
      · exact .inr (.inr ⟨hH.reachable.trans ha, hb⟩)
    · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ihw with h0 | ⟨_, hb⟩ | ⟨_, hb⟩
        · exact .inr (.inl ⟨.rfl, h0⟩)
        · exact .inr (.inl ⟨.rfl, hb⟩)
        · exact .inl hb
      · rcases ihw with h0 | ⟨_, hb⟩ | ⟨_, hb⟩
        · exact .inr (.inr ⟨.rfl, h0⟩)
        · exact .inl hb
        · exact .inr (.inr ⟨.rfl, hb⟩)

private lemma card_connectedComponent_sup_nonreach {V : Type*} [Finite V]
    (H : SimpleGraph V) {u v : V} (huv : u ≠ v) (hnot : ¬ H.Reachable u v) :
    Nat.card (H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).ConnectedComponent + 1 =
      Nat.card H.ConnectedComponent := by
  classical
  let H' := H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  let hftH : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let hftH' : Fintype H'.ConnectedComponent := Fintype.ofFinite _
  rw [@Nat.card_eq_fintype_card _ hftH', @Nat.card_eq_fintype_card _ hftH]
  let φ : H.ConnectedComponent → H'.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE le_sup_left)
  let cu : H.ConnectedComponent := H.connectedComponentMk u
  let cv : H.ConnectedComponent := H.connectedComponentMk v
  have hcuv : cu ≠ cv := fun h ↦ hnot (SimpleGraph.ConnectedComponent.exact h)
  have hφ_eq : ∀ c₁ c₂ : H.ConnectedComponent,
      φ c₁ = φ c₂ ↔ c₁ = c₂ ∨ (c₁ = cu ∧ c₂ = cv) ∨ (c₁ = cv ∧ c₂ = cu) := by
    intro c₁ c₂
    induction c₁ using SimpleGraph.ConnectedComponent.ind with
    | h x =>
      induction c₂ using SimpleGraph.ConnectedComponent.ind with
      | h y =>
        simp only [φ, cu, cv, SimpleGraph.ConnectedComponent.map_mk, SimpleGraph.Hom.ofLE_apply,
          SimpleGraph.ConnectedComponent.eq]
        constructor
        · intro hr
          rcases reachable_sup_edge_split_mc H hr with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact .inl h
          · exact .inr (.inl ⟨h1, h2.symm⟩)
          · exact .inr (.inr ⟨h1, h2.symm⟩)
        · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact h.mono le_sup_left
          · have hadj : H'.Adj u v := Or.inr ⟨rfl, huv⟩
            exact (h1.mono le_sup_left).trans (hadj.reachable.trans (h2.symm.mono le_sup_left))
          · have hadj : H'.Adj v u := Or.inr ⟨Sym2.eq_swap, huv.symm⟩
            exact (h1.mono le_sup_left).trans (hadj.reachable.trans (h2.symm.mono le_sup_left))
  have hcard : hftH'.elems.card = (hftH.elems.erase cv).card := by
    symm
    refine Finset.card_bij (fun c _ ↦ φ c) (fun _ _ ↦ hftH'.complete _) ?_ ?_
    · intro c₁ hc₁ c₂ hc₂ heq
      have h1 : c₁ ≠ cv := (Finset.mem_erase.mp hc₁).1
      have h2 : c₂ ≠ cv := (Finset.mem_erase.mp hc₂).1
      rcases (hφ_eq c₁ c₂).mp heq with h | ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h h2
      · exact absurd h h1
    · intro d _
      induction d using SimpleGraph.ConnectedComponent.ind with
      | h x =>
        by_cases hxv : H.connectedComponentMk x = cv
        · refine ⟨cu, Finset.mem_erase.mpr ⟨hcuv, hftH.complete cu⟩, ?_⟩
          have hstep : φ cu = φ cv := (hφ_eq cu cv).mpr (.inr (.inl ⟨rfl, rfl⟩))
          rw [hstep, ← hxv]
          rfl
        · exact ⟨H.connectedComponentMk x, Finset.mem_erase.mpr ⟨hxv, hftH.complete _⟩, rfl⟩
  rw [Finset.card_erase_of_mem (hftH.complete cv)] at hcard
  have hpos : 0 < hftH.elems.card := Finset.card_pos.mpr ⟨cv, hftH.complete cv⟩
  change hftH'.elems.card + 1 = hftH.elems.card
  omega

/-- Every acyclic edge subset `C ⊆ G.edgeFinset` has cardinality at most `|V| - 1`
(`main.tex`, L634). -/
theorem card_le_sub_one_of_acyclic {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {C : Finset (Sym2 V)} (hCG : C ⊆ G.edgeFinset)
    (hacyc : (SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).IsAcyclic) :
    C.card ≤ Fintype.card V - 1 := by
  classical
  have hEq : ∀ S : Finset (Sym2 V), S ⊆ C →
      Nat.card (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).ConnectedComponent + S.card =
        Fintype.card V := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.coe_empty, SimpleGraph.fromEdgeSet_empty, Finset.card_empty, add_zero]
      have e : V ≃ (⊥ : SimpleGraph V).ConnectedComponent :=
        { toFun := (⊥ : SimpleGraph V).connectedComponentMk
          invFun := SimpleGraph.ConnectedComponent.lift id (fun _ _ w _ ↦ by
            cases w with
            | nil => rfl
            | cons hadj _ => exact False.elim hadj)
          left_inv := fun _ ↦ rfl
          right_inv := fun c ↦ by
            induction c using SimpleGraph.ConnectedComponent.ind with
            | h x => rfl }
      rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card]
    | @insert e S heS ih =>
      intro hsub
      have hSC : S ⊆ C := (Finset.subset_insert e S).trans hsub
      have heC : e ∈ C := hsub (Finset.mem_insert_self e S)
      have heG : e ∈ G.edgeFinset := hCG heC
      rw [Finset.card_insert_of_notMem heS]
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := (SimpleGraph.mem_edgeFinset.mp heG).ne
        let H := SimpleGraph.fromEdgeSet (S : Set (Sym2 V))
        let H' := SimpleGraph.fromEdgeSet ((insert s(u, v) S : Finset (Sym2 V)) : Set (Sym2 V))
        have hH'eq : H' = H ⊔ SimpleGraph.fromEdgeSet {s(u, v)} := by
          ext a b
          simp only [H', H, SimpleGraph.fromEdgeSet_adj, SimpleGraph.sup_adj, Finset.coe_insert,
            Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe]
          tauto
        have hnot_reach : ¬ H.Reachable u v := by
          intro hreach
          obtain ⟨p, hp⟩ := hreach.exists_isPath
          have hleC : H ≤ SimpleGraph.fromEdgeSet (C : Set (Sym2 V)) :=
            SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr hSC)
          let pC : (SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).Walk u v := p.mapLe hleC
          have hpC : pC.IsPath := hp.mapLe hleC
          have hadjC : (SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).Adj v u :=
            ⟨Finset.mem_coe.mpr (Sym2.eq_swap ▸ heC), huv.symm⟩
          have hnot_mem : s(v, u) ∉ pC.edges := by
            intro hmem
            have hmem_p : s(v, u) ∈ p.edges := by
              simpa [pC, SimpleGraph.Walk.edges_map] using hmem
            have hmemS : s(v, u) ∈ S := by
              have hAdj : H.Adj v u := p.edges_subset_edgeSet hmem_p
              exact Finset.mem_coe.mp hAdj.1
            exact heS (Sym2.eq_swap ▸ hmemS)
          have hcyc : (SimpleGraph.Walk.cons hadjC pC).IsCycle :=
            ⟨⟨⟨by
                rw [SimpleGraph.Walk.edges_cons, List.nodup_cons]
                exact ⟨hnot_mem, hpC.edges_nodup⟩⟩,
              fun h ↦ by cases h⟩,
             by simpa using hpC.support_nodup⟩
          exact hacyc (SimpleGraph.Walk.cons hadjC pC) hcyc
        have hstep := card_connectedComponent_sup_nonreach H huv hnot_reach
        change Nat.card H'.ConnectedComponent + (S.card + 1) = Fintype.card V
        rw [hH'eq]
        have ih' := ih hSC
        change Nat.card H.ConnectedComponent + S.card = Fintype.card V at ih'
        omega
  rcases eq_or_ne (Fintype.card V) 0 with h0 | hpos
  · have hC0 : C = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
        omega
    rw [hC0, Finset.card_empty]
    omega
  · have hne : Nonempty V := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hpos)
    obtain ⟨v₀⟩ := hne
    have hcc_pos :
        1 ≤ Nat.card (SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).ConnectedComponent := by
      let hft : Fintype (SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).ConnectedComponent :=
        Fintype.ofFinite _
      rw [@Nat.card_eq_fintype_card _ hft]
      exact @Fintype.card_pos_iff _ hft |>.mpr
        ⟨(SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).connectedComponentMk v₀⟩
    have hfull := hEq C Subset.rfl
    omega

/-- Corollary of Proposition 3.2: every minimal `F`-excluding `𝒞`-cover has at most `|V| - 1`
edges (`main.tex`, L634). -/
theorem card_le_sub_one_of_isMinimalExcludingCover {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {F : Finset (Sym2 V)} {𝒞 : Finset (Finset V)}
    {C : Finset (Sym2 V)} (hmin : IsMinimalExcludingCover G F 𝒞 C) :
    C.card ≤ Fintype.card V - 1 :=
  card_le_sub_one_of_acyclic
    ((((isMinimalExcludingCover_iff).mp hmin).1 |> (isExcludingCover_iff).mp).1.trans
      Finset.sdiff_subset)
    (acyclic_of_isMinimalExcludingCover hmin)

end Prop32MinimalCoverAcyclic

section Lemma33AndProp34

/-- **Lemma 3.3** (`lem:violated`, `main.tex`, L559-569): for every `F ⊆ E`, `i > 0`, `j ≥ 1`,
and every cut `R ∈ H^i_j(F)`:
1. `|δ_{T_a}(R) ∩ F| < q_a` for all `a < i`, and `|δ_{T_b}(R) ∩ F| ≤ q_{i-1} + j - 1` for all
   `b ≥ i`;
2. `|δ(R) ∩ F| = q_{i-1} + j - 1`, attained by some tier `b ≥ i`. -/
theorem violatedCuts_spec {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (Q : TierReq k)
    (i : Fin k) (hi : 0 < i.val) {j : ℕ} (hj : 1 ≤ j)
    {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset) {R : Finset V}
    (hR : R ∈ violatedCuts T Q i hi j F) :
    (∀ a : Fin k, a.val < i.val → (tierCutEdges T F R a).card < Q.req a) ∧
    (∀ b : Fin k, i.val ≤ b.val →
      (tierCutEdges T F R b).card ≤ Q.req ⟨i.val - 1, by omega⟩ + j - 1) ∧
    (cutEdges F R).card = Q.req ⟨i.val - 1, by omega⟩ + j - 1 ∧
    ∃ b : Fin k, i.val ≤ b.val ∧
      (tierCutEdges T F R b).card = Q.req ⟨i.val - 1, by omega⟩ + j - 1 := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  rcases mem_violatedCuts.mp hR with ⟨_, hsafe, hunsafe⟩
  rw [isSafeCut_iff] at hsafe hunsafe
  push Not at hunsafe
  have h1a : ∀ a : Fin k, a.val < i.val → (tierCutEdges T F R a).card < Q.req a := by
    intro a ha
    have hlt := hunsafe a
    simp only [stepReq, ha, ↓reduceIte] at hlt
    exact hlt
  have h1b : ∀ b : Fin k, i.val ≤ b.val →
      (tierCutEdges T F R b).card ≤ Q.req ⟨i.val - 1, by omega⟩ + j - 1 := by
    intro b hb
    have hlt := hunsafe b
    have hnot : ¬ b.val < i.val := by omega
    simp only [stepReq, hnot, ↓reduceIte] at hlt
    omega
  rcases hsafe with ⟨b, hb⟩
  have hbi : i.val ≤ b.val := by
    by_contra hlt
    push Not at hlt
    simp only [stepReq, hlt, ↓reduceIte] at hb
    have := h1a b hlt
    omega
  have hnot_b : ¬ b.val < i.val := by omega
  simp only [stepReq, hnot_b, ↓reduceIte] at hb
  have hb_eq : (tierCutEdges T F R b).card = Q.req ⟨i.val - 1, by omega⟩ + j - 1 := by
    have hle := h1b b hbi
    omega
  have htop : (cutEdges F R).card = Q.req ⟨i.val - 1, by omega⟩ + j - 1 := by
    let top : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
    have htop_ge : i.val ≤ top.val := by
      change i.val ≤ k - 1
      have := i.isLt
      omega
    have hsub : tierCutEdges T F R b ⊆ cutEdges F R := by
      rw [tierCutEdges_eq_cutEdges_inter]
      exact Finset.inter_subset_left
    have hge_top : Q.req ⟨i.val - 1, by omega⟩ + j - 1 ≤ (cutEdges F R).card :=
      hb_eq ▸ Finset.card_le_card hsub
    have hle_top : (cutEdges F R).card ≤ Q.req ⟨i.val - 1, by omega⟩ + j - 1 := by
      rw [← tierCutEdges_top T hk hF R]
      exact h1b top htop_ge
    omega
  exact ⟨h1a, h1b, htop, ⟨b, hbi, hb_eq⟩⟩

/-- Multiobjective edge capacity family `u_1, …, u_k` used in **Proposition 3.4**
(`lem:polyviolated`, `main.tex`, L583-588) to enumerate `H^i_j(F)`. -/
noncomputable def violatedWeights {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (Q : TierReq k) (i : Fin k)
    (hi : 0 < i.val) (j : ℕ) (F : Finset (Sym2 V)) (a : Fin k) (e : Sym2 V) : ℝ :=
  if e ∈ T.tiers a ∩ F then
    if a.val < i.val then (1 : ℝ) / (Q.req a : ℝ)
    else (1 : ℝ) / ((Q.req ⟨i.val - 1, by omega⟩ + j - 1 : ℕ) : ℝ)
  else 0

private lemma violatedWeights_nonneg {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (Q : TierReq k) (i : Fin k)
    (hi : 0 < i.val) (j : ℕ) (F : Finset (Sym2 V)) (a : Fin k) (e : Sym2 V) :
    0 ≤ violatedWeights T Q i hi j F a e := by
  unfold violatedWeights
  split_ifs <;> positivity

private lemma edgeWeight_violatedWeights {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (T : TierSystem G k) (Q : TierReq k) (i : Fin k)
    (hi : 0 < i.val) (j : ℕ) {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset)
    (a : Fin k) (R : Finset V) :
    edgeWeight (violatedWeights T Q i hi j F a) (cutEdges G.edgeFinset R) =
      if a.val < i.val then
        ((tierCutEdges T F R a).card : ℝ) / (Q.req a : ℝ)
      else
        ((tierCutEdges T F R a).card : ℝ) / ((Q.req ⟨i.val - 1, by omega⟩ + j - 1 : ℕ) : ℝ) := by
  rw [edgeWeight_eq_sum]
  unfold violatedWeights
  rw [← Finset.sum_filter]
  have hfilt : (cutEdges G.edgeFinset R).filter (fun e ↦ e ∈ T.tiers a ∩ F) =
      tierCutEdges T F R a := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_inter, tierCutEdges_eq_cutEdges_inter, mem_cutEdges]
    exact ⟨fun ⟨⟨_, hcr⟩, heT, heF⟩ ↦ ⟨⟨heF, hcr⟩, heT⟩,
      fun ⟨⟨heF, hcr⟩, heT⟩ ↦ ⟨⟨hF heF, hcr⟩, heT, heF⟩⟩
  rw [hfilt]
  split_ifs with ha
  · rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  · rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- **Proposition 3.4, Properties (1) & (2)** (`lem:polyviolated`, `main.tex`, L591-597):
when `F` is `(𝒯, 𝒬^i_{j-1})`-FGC, `q₁ > 0`, `j ≥ 1`, and `|V| ≥ 2`:
1. The multiobjective global min-cut under `violatedWeights` is at least `1`.
2. Every `R ∈ H^i_j(F)` achieves multiobjective cut value exactly `1` (hence is a
   multiobjective global minimum cut). -/
theorem violatedWeights_multiObj_spec {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k) (T : TierSystem G k) (Q : TierReq k)
    (hq0 : 0 < Q.req ⟨0, hk⟩) (i : Fin k) (hi : 0 < i.val) {j : ℕ} (hj : 1 ≤ j)
    {F : Finset (Sym2 V)} (hF_fgc : IsTierFGC T (stepReq Q i hi (j - 1)) F)
    (hV : 2 ≤ Fintype.card V) :
    1 ≤ multiObjMinCutVal (G := G) hk (violatedWeights T Q i hi j F) ∧
    ∀ R ∈ violatedCuts T Q i hi j F,
      multiObjCutVal (G := G) hk (violatedWeights T Q i hi j F) R = 1 := by
  have hF : F ⊆ G.edgeFinset := ((isTierFGC_iff).mp hF_fgc).1
  have hq_pos : ∀ a : Fin k, 0 < Q.req a := fun a ↦
    lt_of_lt_of_le hq0 (Q.mono (show (⟨0, hk⟩ : Fin k) ≤ a from Nat.zero_le _))
  have hdenom_pos : 0 < Q.req ⟨i.val - 1, by omega⟩ + j - 1 := by
    have := hq_pos ⟨i.val - 1, by omega⟩
    omega
  have hge1 : 1 ≤ multiObjMinCutVal (G := G) hk (violatedWeights T Q i hi j F) := by
    rw [le_multiObjMinCutVal_iff hk _ hV 1]
    intro R hR
    rcases (isSafeCut_iff).mp (((isTierFGC_iff).mp hF_fgc).2 R hR) with ⟨a, ha⟩
    rw [le_multiObjCutVal_iff]
    refine ⟨a, ?_⟩
    rw [edgeWeight_violatedWeights T Q i hi j hF a R]
    dsimp only [stepReq] at ha
    split_ifs with hai
    · simp only [hai, ↓reduceIte] at ha
      rw [one_le_div (by exact_mod_cast hq_pos a)]
      exact_mod_cast ha
    · simp only [hai, ↓reduceIte] at ha
      rw [one_le_div (by exact_mod_cast hdenom_pos)]
      have : Q.req ⟨i.val - 1, by omega⟩ + j - 1 = Q.req ⟨i.val - 1, by omega⟩ + (j - 1) := by omega
      rw [this]
      exact_mod_cast ha
  refine ⟨hge1, fun R hR ↦ ?_⟩
  have hR_spec := violatedCuts_spec T Q i hi hj hF hR
  have hRnt : IsNonTrivialCut R := (mem_violatedCuts.mp hR).1
  apply le_antisymm
  · rw [multiObjCutVal_le_iff]
    intro a
    rw [edgeWeight_violatedWeights T Q i hi j hF a R]
    split_ifs with hai
    · rw [div_le_one (by exact_mod_cast hq_pos a)]
      exact_mod_cast (hR_spec.1 a hai).le
    · rw [div_le_one (by exact_mod_cast hdenom_pos)]
      exact_mod_cast hR_spec.2.1 a (by omega)
  · exact hge1.trans (multiObjMinCutVal_le hk _ hRnt)

/-- Polynomial-time enumerator for `H^i_j(F)` using `solveMultiObjMinCut` (**Proposition 3.4**,
`main.tex`, L599-600). Returns the list of cuts in `H^i_j(F)` together with the branch-and-bound
node count. -/
noncomputable def enumerateViolatedCuts {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k) (T : TierSystem G k)
    (Q : TierReq k) (i : Fin k) (hi : 0 < i.val) (j : ℕ) (F : Finset (Sym2 V)) :
    List (Finset V) × ℕ := by
  classical
  let sol := solveMultiObjMinCut G hk (violatedWeights T Q i hi j F)
  exact
    if sol.1 = 1 then
      (sol.2.1.filter fun R ↦ decide (R ∈ violatedCuts T Q i hi j F), sol.2.2)
    else
      ([], sol.2.2)

/-- Correctness and polynomial complexity of `enumerateViolatedCuts` (`main.tex`, L599-600):
enumerates `H^i_j(F)` exactly without duplicates using at most `(2|V| + 1) |V|^{2k} + 1` nodes. -/
theorem enumerateViolatedCuts_spec {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k) (T : TierSystem G k)
    (Q : TierReq k) (hq0 : 0 < Q.req ⟨0, hk⟩) (i : Fin k) (hi : 0 < i.val) {j : ℕ} (hj : 1 ≤ j)
    {F : Finset (Sym2 V)} (hF_fgc : IsTierFGC T (stepReq Q i hi (j - 1)) F)
    (hV : 2 ≤ Fintype.card V) :
    let out := enumerateViolatedCuts G hk T Q i hi j F
    (∀ R : Finset V, R ∈ out.1 ↔ R ∈ violatedCuts T Q i hi j F) ∧
      out.1.Nodup ∧
      out.2 ≤ (2 * Fintype.card V + 1) * (Fintype.card V) ^ (2 * k) + 1 := by
  classical
  dsimp only
  unfold enumerateViolatedCuts
  set u := violatedWeights T Q i hi j F
  have hu_nn : ∀ a, ∀ e ∈ G.edgeFinset, 0 ≤ u a e := fun a e _ ↦
    violatedWeights_nonneg T Q i hi j F a e
  have hmo := violatedWeights_multiObj_spec hk T Q hq0 i hi hj hF_fgc hV
  have hsol := solveMultiObjMinCut_spec G hk hu_nn hV
  set sol := solveMultiObjMinCut G hk u
  have hval_ge1 : 1 ≤ sol.1 := hsol.1.symm ▸ hmo.1
  by_cases h1 : sol.1 = 1
  · simp only [h1, ↓reduceIte]
    have hpos : 0 < multiObjMinCutVal (G := G) hk u := lt_of_lt_of_le zero_lt_one hmo.1
    have hcuts := hsol.2.2 hpos
    refine ⟨fun R ↦ ?_, hcuts.2.filter _, hsol.2.1⟩
    rw [List.mem_filter, decide_eq_true_iff]
    constructor
    · exact And.right
    · intro hR
      refine ⟨(hcuts.1 R).mpr ⟨(mem_violatedCuts.mp hR).1, ?_⟩, hR⟩
      rw [hmo.2 R hR, ← hsol.1, h1]
  · simp only [h1, ↓reduceIte]
    refine ⟨fun R ↦ ?_, List.nodup_nil, hsol.2.1⟩
    simp only [List.not_mem_nil, false_iff]
    intro hR
    have hle : multiObjMinCutVal (G := G) hk u ≤ 1 :=
      (multiObjMinCutVal_le hk u (mem_violatedCuts.mp hR).1).trans (hmo.2 R hR).le
    have hEq1 : sol.1 = 1 := le_antisymm (hsol.1.symm ▸ hle) hval_ge1
    exact h1 hEq1

/-- Greedy edge-pruning subroutine (`main.tex`, L579): iterates through candidate edges `es` and
deletes each edge `e` from `C` whenever `C.erase e` still covers every cut in `cuts`. -/
def pruneCover {V : Type*} [DecidableEq V] (cuts : List (Finset V)) :
    List (Sym2 V) → Finset (Sym2 V) → Finset (Sym2 V)
  | [], C => C
  | e :: rest, C =>
    let C' := C.erase e
    if cuts.all (fun R ↦ decide (1 ≤ (cutEdges C' R).card)) then
      pruneCover cuts rest C'
    else
      pruneCover cuts rest C

private lemma pruneCover_spec {V : Type*} [DecidableEq V] (cuts : List (Finset V))
    (es : List (Sym2 V)) (C : Finset (Sym2 V))
    (hcov : ∀ R ∈ cuts, 1 ≤ (cutEdges C R).card) :
    let out := pruneCover cuts es C
    out ⊆ C ∧
      (∀ R ∈ cuts, 1 ≤ (cutEdges out R).card) ∧
      (∀ e ∈ es, e ∈ out → ∃ R ∈ cuts, (cutEdges (out.erase e) R).card = 0) := by
  induction es generalizing C with
  | nil =>
    exact ⟨Subset.rfl, hcov, fun _ h ↦ by simp at h⟩
  | cons e rest ih =>
    dsimp only [pruneCover]
    split_ifs with hall
    · have hcov' : ∀ R ∈ cuts, 1 ≤ (cutEdges (C.erase e) R).card := fun R hR ↦
        of_decide_eq_true (List.all_eq_true.mp hall R hR)
      have hrec := ih (C.erase e) hcov'
      refine ⟨hrec.1.trans (Finset.erase_subset e C), hrec.2.1, fun e' he' hmem ↦ ?_⟩
      rcases List.mem_cons.mp he' with hEq | he'rest
      · rw [hEq] at hmem
        exact absurd (hrec.1 hmem) (Finset.notMem_erase e C)
      · exact hrec.2.2 e' he'rest hmem
    · have hrec := ih C hcov
      refine ⟨hrec.1, hrec.2.1, fun e' he' hmem ↦ ?_⟩
      rcases List.mem_cons.mp he' with hEq | he'rest
      · rw [hEq]
        have hnot : ¬ ∀ R ∈ cuts, 1 ≤ (cutEdges (C.erase e) R).card := by
          intro h
          exact hall (List.all_eq_true.mpr fun R hR ↦ decide_eq_true (h R hR))
        push Not at hnot
        rcases hnot with ⟨R, hR, hlt⟩
        have h0 : (cutEdges (C.erase e) R).card = 0 := by omega
        have hsub : cutEdges ((pruneCover cuts rest C).erase e) R ⊆ cutEdges (C.erase e) R :=
          cutEdges_mono (Finset.erase_subset_erase e hrec.1) R
        have hle := Finset.card_le_card hsub
        exact ⟨R, hR, by omega⟩
      · exact hrec.2.2 e' he'rest hmem

/-- Polynomial-time algorithm of **Proposition 3.4** (`lem:polyviolated`, `main.tex`, L573-601):
enumerates `H^i_j(F)` via `enumerateViolatedCuts`, verifies whether `E \ F` is a cover, and
greedily prunes `E \ F` to an inclusion-wise minimal `F`-excluding `H^i_j(F)`-cover. -/
noncomputable def computeMinimalExcludingCover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k)
    (T : TierSystem G k) (Q : TierReq k) (i : Fin k) (hi : 0 < i.val) (j : ℕ)
    (F : Finset (Sym2 V)) : Option (Finset (Sym2 V)) × ℕ :=
  let enum := enumerateViolatedCuts G hk T Q i hi j F
  let avail := G.edgeFinset \ F
  if enum.1.all (fun R ↦ decide (1 ≤ (cutEdges avail R).card)) then
    (some (pruneCover enum.1 avail.toList avail), enum.2)
  else
    (none, enum.2)

/-- **Proposition 3.4** (`lem:polyviolated`, `main.tex`, L573-601): when `F` is
`(𝒯, 𝒬^i_{j-1})`-FGC, `q₁ > 0`, `j ≥ 1`, and `|V| ≥ 2`, `computeMinimalExcludingCover` returns
`some C` with `IsMinimalExcludingCover G F (violatedCuts ...) C` iff an `F`-excluding
`H^i_j(F)`-cover exists, exploring at most `(2|V| + 1) |V|^{2k} + 1` branch-and-bound nodes. -/
theorem computeMinimalExcludingCover_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k)
    (T : TierSystem G k) (Q : TierReq k) (hq0 : 0 < Q.req ⟨0, hk⟩) (i : Fin k) (hi : 0 < i.val)
    {j : ℕ} (hj : 1 ≤ j) {F : Finset (Sym2 V)}
    (hF_fgc : IsTierFGC T (stepReq Q i hi (j - 1)) F) (hV : 2 ≤ Fintype.card V) :
    let out := computeMinimalExcludingCover G hk T Q i hi j F
    (∀ C, out.1 = some C → IsMinimalExcludingCover G F (violatedCuts T Q i hi j F) C) ∧
    (out.1 = none ↔ ¬ ∃ C, IsExcludingCover G F (violatedCuts T Q i hi j F) C) ∧
    out.2 ≤ (2 * Fintype.card V + 1) * (Fintype.card V) ^ (2 * k) + 1 := by
  dsimp only
  unfold computeMinimalExcludingCover
  set enum := enumerateViolatedCuts G hk T Q i hi j F
  have henum := enumerateViolatedCuts_spec G hk T Q hq0 i hi hj hF_fgc hV
  set avail := G.edgeFinset \ F
  dsimp only
  split_ifs with hall
  · have hcov_avail : ∀ R ∈ enum.1, 1 ≤ (cutEdges avail R).card := fun R hR ↦
      of_decide_eq_true (List.all_eq_true.mp hall R hR)
    have hpr := pruneCover_spec enum.1 avail.toList avail hcov_avail
    set C := pruneCover enum.1 avail.toList avail
    have hminC : IsMinimalExcludingCover G F (violatedCuts T Q i hi j F) C := by
      rw [isMinimalExcludingCover_iff]
      refine ⟨(isExcludingCover_iff).mpr ⟨hpr.1, fun R hR ↦
        hpr.2.1 R ((henum.1 R).mpr hR)⟩, fun e he hcov_e ↦ ?_⟩
      obtain ⟨R, hRmem, hR0⟩ := hpr.2.2 e (Finset.mem_toList.mpr (hpr.1 he)) he
      have hge1 := ((isExcludingCover_iff).mp hcov_e).2 R ((henum.1 R).mp hRmem)
      omega
    refine ⟨fun C' hEq ↦ ?_, ⟨fun h ↦ by simp at h, fun hnot ↦ ?_⟩, henum.2.2⟩
    · simp only [Option.some.injEq] at hEq
      exact hEq ▸ hminC
    · exact absurd ⟨C, ((isMinimalExcludingCover_iff).mp hminC).1⟩ hnot
  · refine ⟨fun _ h ↦ by simp at h, ⟨fun _ hex ↦ ?_, fun _ ↦ rfl⟩, henum.2.2⟩
    rcases hex with ⟨C, hC⟩
    rw [isExcludingCover_iff] at hC
    apply hall
    rw [List.all_eq_true]
    intro R hR
    rw [decide_eq_true_eq]
    have h1 := hC.2 R ((henum.1 R).mp hR)
    exact h1.trans (Finset.card_le_card (cutEdges_mono hC.1 R))

end Lemma33AndProp34

section Algorithm3AndTheorem12

/-- Handshaking lower bound (`main.tex`, L632): every `q`-ECSS `F` on `|V| ≥ 2` vertices has
at least `q · |V| / 2` edges (`q * |V| ≤ 2 * |F|`). -/
theorem qECSS_card_handshaking {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {q : ℕ} {F : Finset (Sym2 V)} (hV : 2 ≤ Fintype.card V)
    (hq : IsQECSS G q F) : q * Fintype.card V ≤ 2 * F.card := by
  classical
  have hF : F ⊆ G.edgeFinset := ((isQECSS_iff).mp hq).1
  have hdeg : ∀ v : V, q ≤ (cutEdges F {v}).card := by
    intro v
    have hnt : IsNonTrivialCut ({v} : Finset V) := by
      rw [isNonTrivialCut_iff_card, Finset.card_singleton]
      omega
    exact ((isQECSS_iff).mp hq).2 {v} hnt
  have hsum_deg :
      ∑ v : V, (cutEdges F {v}).card =
        ∑ e ∈ F, (Finset.univ.filter fun v : V ↦ e ∈ cutEdges F {v}).card := by
    calc
      ∑ v : V, (cutEdges F {v}).card
          = ∑ v : V, ∑ e ∈ F, if e ∈ cutEdges F {v} then 1 else 0 := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            congr 1
            ext e
            simp only [Finset.mem_filter, mem_cutEdges]
            tauto
      _ = ∑ e ∈ F, ∑ v : V, if e ∈ cutEdges F {v} then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ F, (Finset.univ.filter fun v : V ↦ e ∈ cutEdges F {v}).card := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have hedge_le2 : ∀ e ∈ F, (Finset.univ.filter fun v : V ↦ e ∈ cutEdges F {v}).card ≤ 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hsub : (Finset.univ.filter fun v : V ↦ s(a, b) ∈ cutEdges F {v}) ⊆ {a, b} := by
        intro v hv
        have hcr := (mem_cutEdges.mp (Finset.mem_filter.mp hv).2).2
        rcases (crossesCut_mk_iff ({v} : Finset V) a b).mp hcr with ⟨ha, _⟩ | ⟨_, hb⟩
        · rw [Finset.mem_singleton.mp ha]
          exact Finset.mem_insert_self _ _
        · rw [Finset.mem_singleton.mp hb]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  calc
    q * Fintype.card V = ∑ _v : V, q := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    _ ≤ ∑ v : V, (cutEdges F {v}).card := Finset.sum_le_sum fun v _ ↦ hdeg v
    _ = ∑ e ∈ F, (Finset.univ.filter fun v : V ↦ e ∈ cutEdges F {v}).card := hsum_deg
    _ ≤ ∑ _e ∈ F, 2 := Finset.sum_le_sum hedge_le2
    _ = 2 * F.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Inner loop of **Algorithm 3** (`alg:Unit-Cost`, `main.tex`, L615-618) for fixed tier `i`
(`0 < i.val`): performs `steps` successive minimal-cover augmentations for `j = 1, …, steps`. -/
noncomputable def augmentTierLoop {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k) (T : TierSystem G k)
    (Q : TierReq k) (i : Fin k) (hi : 0 < i.val) : ℕ → Finset (Sym2 V) → Finset (Sym2 V)
  | 0, F => F
  | j + 1, F =>
    let Fprev := augmentTierLoop G hk T Q i hi j F
    match (computeMinimalExcludingCover G hk T Q i hi (j + 1) Fprev).1 with
    | none => Fprev
    | some C => Fprev ∪ C

/-- Outer loop of **Algorithm 3** (`alg:Unit-Cost`, `main.tex`, L614-619) over tiers
`1, …, m` (`0`-based), starting from an initial `q₁`-ECSS `C₁`. -/
noncomputable def augmentOuterLoop {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k) (T : TierSystem G k)
    (Q : TierReq k) : (m : ℕ) → m < k → Finset (Sym2 V) → Finset (Sym2 V)
  | 0, _, F => F
  | m + 1, hm, F =>
    let Fprev := augmentOuterLoop G hk T Q m (by omega) F
    let i : Fin k := ⟨m + 1, hm⟩
    let steps := Q.req i - Q.req ⟨m, by omega⟩
    augmentTierLoop G hk T Q i (Nat.succ_pos m) steps Fprev

/-- **Algorithm 3** (`alg:Unit-Cost`, `main.tex`, L606-622): takes an initial `q₁`-ECSS `C₁`
and augments through all tiers `i = 2, …, k` and steps `j = 1, …, q_i - q_{i-1}` via
minimal excluding covers. -/
noncomputable def unitCostAlg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k) (T : TierSystem G k)
    (Q : TierReq k) (C₁ : Finset (Sym2 V)) : Finset (Sym2 V) :=
  augmentOuterLoop G hk T Q (k - 1) (Nat.sub_lt hk Nat.zero_lt_one) C₁

private lemma tierReq_ext {k : ℕ} {Q₁ Q₂ : TierReq k} (h : ∀ a : Fin k, Q₁.req a = Q₂.req a) :
    Q₁ = Q₂ := by
  cases Q₁; cases Q₂; congr; funext a; exact h a

private lemma stepReq_le_Q {k : ℕ} (Q : TierReq k) (i : Fin k) (hi : 0 < i.val) {j : ℕ}
    (hj : j ≤ Q.req i - Q.req ⟨i.val - 1, by omega⟩) (a : Fin k) :
    (stepReq Q i hi j).req a ≤ Q.req a := by
  dsimp only [stepReq]
  split_ifs with ha
  · exact le_rfl
  · have hia : i ≤ a := Fin.le_def.mpr (by omega)
    have hprev_le : Q.req ⟨i.val - 1, by omega⟩ ≤ Q.req i :=
      Q.mono (Fin.le_def.mpr (by dsimp only; omega))
    have h1 : Q.req ⟨i.val - 1, by omega⟩ + j ≤ Q.req i := by omega
    exact h1.trans (Q.mono hia)

private lemma isTierFGC_of_req_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} {T : TierSystem G k} {Q₁ Q₂ : TierReq k}
    (hle : ∀ a : Fin k, Q₁.req a ≤ Q₂.req a) {F : Finset (Sym2 V)}
    (hF : IsTierFGC T Q₂ F) : IsTierFGC T Q₁ F := by
  rw [isTierFGC_iff] at hF ⊢
  refine ⟨hF.1, fun R hR ↦ ?_⟩
  rcases (isSafeCut_iff).mp (hF.2 R hR) with ⟨a, ha⟩
  exact (isSafeCut_iff).mpr ⟨a, (hle a).trans ha⟩

private lemma augmentTierLoop_spec {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k) (T : TierSystem G k)
    (Q : TierReq k) (hq0 : 0 < Q.req ⟨0, hk⟩) (hV : 2 ≤ Fintype.card V)
    (hfeas : IsTierFGC T Q G.edgeFinset) (i : Fin k) (hi : 0 < i.val)
    {F₀ : Finset (Sym2 V)} (hF₀ : IsTierFGC T (stepReq Q i hi 0) F₀)
    (j : ℕ) (hj : j ≤ Q.req i - Q.req ⟨i.val - 1, by omega⟩) :
    let Fout := augmentTierLoop G hk T Q i hi j F₀
    IsTierFGC T (stepReq Q i hi j) Fout ∧ Fout.card ≤ F₀.card + j * (Fintype.card V - 1) := by
  induction j with
  | zero =>
    exact ⟨hF₀, by simp [augmentTierLoop]⟩
  | succ j ih =>
    have ih' := ih (by omega)
    dsimp only [augmentTierLoop]
    set Fprev := augmentTierLoop G hk T Q i hi j F₀
    have hFprev_fgc : IsTierFGC T (stepReq Q i hi ((j + 1) - 1)) Fprev := by
      simpa using ih'.1
    have hspec := computeMinimalExcludingCover_spec G hk T Q hq0 i hi (Nat.succ_pos j)
      hFprev_fgc hV
    have hex_cov : ∃ C, IsExcludingCover G Fprev (violatedCuts T Q i hi (j + 1) Fprev) C := by
      refine ⟨G.edgeFinset \ Fprev, (isExcludingCover_iff).mpr ⟨Subset.rfl, fun R hR ↦ ?_⟩⟩
      have hRspec := violatedCuts_spec T Q i hi (Nat.succ_pos j)
        ((isTierFGC_iff).mp hFprev_fgc).1 hR
      have hRnt := (mem_violatedCuts.mp hR).1
      have hG_step : IsTierFGC T (stepReq Q i hi (j + 1)) G.edgeFinset :=
        isTierFGC_of_req_le (stepReq_le_Q Q i hi hj) hfeas
      rcases (isSafeCut_iff).mp (((isTierFGC_iff).mp hG_step).2 R hRnt) with ⟨a, ha⟩
      -- `a` fails in `Fprev` since `R` is violated, so some edge of `E \ Fprev` crosses `R`.
      by_contra h0
      have hemp : cutEdges (G.edgeFinset \ Fprev) R = ∅ := by
        rw [← Finset.card_eq_zero]
        omega
      have hsub_Fprev : tierCutEdges T G.edgeFinset R a ⊆ tierCutEdges T Fprev R a := by
        intro e he
        rw [tierCutEdges_eq_cutEdges_inter] at he ⊢
        rcases Finset.mem_inter.mp he with ⟨hecut, heT⟩
        have heF : e ∈ Fprev := by
          by_contra hnotF
          have hmem : e ∈ cutEdges (G.edgeFinset \ Fprev) R :=
            mem_cutEdges.mpr ⟨Finset.mem_sdiff.mpr ⟨(mem_cutEdges.mp hecut).1, hnotF⟩,
              (mem_cutEdges.mp hecut).2⟩
          rw [hemp] at hmem
          simp at hmem
        exact Finset.mem_inter.mpr ⟨mem_cutEdges.mpr ⟨heF, (mem_cutEdges.mp hecut).2⟩, heT⟩
      have hsafe_Fprev : IsSafeCut T (stepReq Q i hi (j + 1)) Fprev R :=
        (isSafeCut_iff).mpr ⟨a, ha.trans (Finset.card_le_card hsub_Fprev)⟩
      exact (mem_violatedCuts.mp hR).2.2 hsafe_Fprev
    cases hcov : (computeMinimalExcludingCover G hk T Q i hi (j + 1) Fprev).1 with
    | none =>
      exact absurd hex_cov (hspec.2.1.mp hcov)
    | some C =>
      dsimp only
      have hminC := hspec.1 C hcov
      have hC_exc := ((isMinimalExcludingCover_iff).mp hminC).1
      have hC_sub : C ⊆ G.edgeFinset \ Fprev := ((isExcludingCover_iff).mp hC_exc).1
      have hC_card : C.card ≤ Fintype.card V - 1 := card_le_sub_one_of_isMinimalExcludingCover hminC
      refine ⟨?_, ?_⟩
      · rw [isTierFGC_iff]
        refine ⟨Finset.union_subset ((isTierFGC_iff).mp ih'.1).1
          (hC_sub.trans Finset.sdiff_subset), fun R hR ↦ ?_⟩
        by_cases hsafe : IsSafeCut T (stepReq Q i hi (j + 1)) Fprev R
        · exact hsafe.mono Finset.subset_union_left
        · have hRmem : R ∈ violatedCuts T Q i hi (j + 1) Fprev :=
            mem_violatedCuts.mpr ⟨hR, ((isTierFGC_iff).mp hFprev_fgc).2 R hR, hsafe⟩
          have hRspec := violatedCuts_spec T Q i hi (Nat.succ_pos j)
            ((isTierFGC_iff).mp hFprev_fgc).1 hRmem
          have hC1 : 1 ≤ (cutEdges C R).card := ((isExcludingCover_iff).mp hC_exc).2 R hRmem
          have hdisj : Disjoint (cutEdges Fprev R) (cutEdges C R) := by
            rw [Finset.disjoint_left]
            intro e h1 h2
            exact (Finset.mem_sdiff.mp (hC_sub (cutEdges_subset _ _ h2))).2 (cutEdges_subset _ _ h1)
          have hcard_union : (cutEdges (Fprev ∪ C) R).card =
              (cutEdges Fprev R).card + (cutEdges C R).card := by
            rw [cutEdges_union_eq, Finset.card_union_of_disjoint hdisj]
          let top : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
          have htop_not : ¬ top.val < i.val := by
            change ¬ k - 1 < i.val
            have := i.isLt
            omega
          refine (isSafeCut_iff).mpr ⟨top, ?_⟩
          rw [tierCutEdges_top T hk (Finset.union_subset ((isTierFGC_iff).mp ih'.1).1
            (hC_sub.trans Finset.sdiff_subset)) R, hcard_union, hRspec.2.2.1]
          dsimp only [stepReq]
          simp only [htop_not, ↓reduceIte]
          omega
      · have hle := Finset.card_union_le Fprev C
        have hmul : (j + 1) * (Fintype.card V - 1) =
            j * (Fintype.card V - 1) + (Fintype.card V - 1) := by ring
        omega

private lemma augmentOuterLoop_spec {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k) (T : TierSystem G k)
    (Q : TierReq k) (hq0 : 0 < Q.req ⟨0, hk⟩) (hV : 2 ≤ Fintype.card V)
    (hfeas : IsTierFGC T Q G.edgeFinset) {C₁ : Finset (Sym2 V)}
    (hC₁ : IsQECSS G (Q.req ⟨0, hk⟩) C₁) (m : ℕ) (hm : m < k) :
    let Fout := augmentOuterLoop G hk T Q m hm C₁
    (∀ (hpos : 0 < m),
      IsTierFGC T (stepReq Q ⟨m, hm⟩ hpos (Q.req ⟨m, hm⟩ - Q.req ⟨m - 1, by omega⟩)) Fout) ∧
    (m = 0 → IsTierFGC T (baseReq Q hk) Fout) ∧
    Fout.card ≤ C₁.card + (Q.req ⟨m, hm⟩ - Q.req ⟨0, hk⟩) * (Fintype.card V - 1) := by
  induction m with
  | zero =>
    refine ⟨fun hpos ↦ by omega, fun _ ↦ (isQECSS_iff_isTierFGC_baseReq hk T Q).mp hC₁,
      by simp [augmentOuterLoop]⟩
  | succ m ih =>
    have ih' := ih (by omega)
    dsimp only [augmentOuterLoop]
    set Fprev := augmentOuterLoop G hk T Q m (by omega) C₁
    have hFprev_step0 : IsTierFGC T (stepReq Q ⟨m + 1, hm⟩ (Nat.succ_pos m) 0) Fprev := by
      cases m with
      | zero =>
        have hEq : stepReq Q ⟨1, hm⟩ (Nat.succ_pos 0) 0 = baseReq Q hk := by
          apply tierReq_ext
          intro a
          dsimp only [stepReq, baseReq]
          split_ifs with ha
          · have ha0 : a = ⟨0, hk⟩ := Fin.ext (by dsimp only; omega)
            rw [ha0]
          · simp
        rw [hEq]
        exact ih'.2.1 rfl
      | succ m' =>
        have hEq : stepReq Q ⟨m' + 2, hm⟩ (Nat.succ_pos _) 0 =
            stepReq Q ⟨m' + 1, by omega⟩ (Nat.succ_pos _)
              (Q.req ⟨m' + 1, by omega⟩ - Q.req ⟨m', by omega⟩) := by
          apply tierReq_ext
          intro a
          dsimp only [stepReq]
          by_cases ha1 : a.val < m' + 1
          · have ha2 : a.val < m' + 2 := by omega
            simp only [ha1, ha2, ↓reduceIte]
          · by_cases ha2 : a.val < m' + 2
            · have ha_eq : a = ⟨m' + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              have hmono : Q.req ⟨m', by omega⟩ ≤ Q.req ⟨m' + 1, by omega⟩ :=
                Q.mono (Fin.le_def.mpr (by dsimp only; omega))
              have hfin : (⟨m' + 1 - 1, by omega⟩ : Fin k) = ⟨m', by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              simp only [ha1, ha2, ↓reduceIte]
              rw [ha_eq, hfin]
              omega
            · have hmono : Q.req ⟨m', by omega⟩ ≤ Q.req ⟨m' + 1, by omega⟩ :=
                Q.mono (Fin.le_def.mpr (by dsimp only; omega))
              have hfin1 : (⟨m' + 2 - 1, by omega⟩ : Fin k) = ⟨m' + 1, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              have hfin2 : (⟨m' + 1 - 1, by omega⟩ : Fin k) = ⟨m', by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              simp only [ha1, ha2, ↓reduceIte]
              rw [hfin1, hfin2]
              omega
        rw [hEq]
        exact ih'.1 (Nat.succ_pos m')
    have hinner := augmentTierLoop_spec G hk T Q hq0 hV hfeas ⟨m + 1, hm⟩ (Nat.succ_pos m)
      hFprev_step0 (Q.req ⟨m + 1, hm⟩ - Q.req ⟨m, by omega⟩) le_rfl
    refine ⟨fun _ ↦ hinner.1, fun h0 ↦ by omega, ?_⟩
    have hq0_le_m : Q.req ⟨0, hk⟩ ≤ Q.req ⟨m, by omega⟩ :=
      Q.mono (Fin.le_def.mpr (by dsimp only; omega))
    have hqm_le_succ : Q.req ⟨m, by omega⟩ ≤ Q.req ⟨m + 1, hm⟩ :=
      Q.mono (Fin.le_def.mpr (by dsimp only; omega))
    have hsum_steps :
        (Q.req ⟨m, by omega⟩ - Q.req ⟨0, hk⟩) + (Q.req ⟨m + 1, hm⟩ - Q.req ⟨m, by omega⟩) =
          Q.req ⟨m + 1, hm⟩ - Q.req ⟨0, hk⟩ := by omega
    calc
      (augmentTierLoop G hk T Q ⟨m + 1, hm⟩ (Nat.succ_pos m)
          (Q.req ⟨m + 1, hm⟩ - Q.req ⟨m, by omega⟩) Fprev).card
          ≤ Fprev.card + (Q.req ⟨m + 1, hm⟩ - Q.req ⟨m, by omega⟩) * (Fintype.card V - 1) :=
            hinner.2
      _ ≤ (C₁.card + (Q.req ⟨m, by omega⟩ - Q.req ⟨0, hk⟩) * (Fintype.card V - 1)) +
            (Q.req ⟨m + 1, hm⟩ - Q.req ⟨m, by omega⟩) * (Fintype.card V - 1) :=
            Nat.add_le_add_right ih'.2.2 _
      _ = C₁.card + ((Q.req ⟨m, by omega⟩ - Q.req ⟨0, hk⟩) +
            (Q.req ⟨m + 1, hm⟩ - Q.req ⟨m, by omega⟩)) * (Fintype.card V - 1) := by ring
      _ = C₁.card + (Q.req ⟨m + 1, hm⟩ - Q.req ⟨0, hk⟩) * (Fintype.card V - 1) := by
            rw [hsum_steps]

/-- **Theorem 1.2 (Parametric form)** (`thm:cardinality`, `main.tex`, L123-125, L604-643):
given `k ≥ 1`, `q₁ > 0`, `|V| ≥ 2`, a feasible `k`-tier FGC instance `(G, 𝒯, 𝒬)`, and any
`α`-approximate `q₁`-ECSS `C₁`, Algorithm 3 (`unitCostAlg G hk T Q C₁`) produces a `(𝒯, 𝒬)`-FGC
edge set `F` whose cardinality satisfies
`|F| ≤ (α + 2 (q_k - q_1) / q_1) · |F*|` for every feasible `(𝒯, 𝒬)`-FGC edge set `F*`. -/
theorem unitCostAlg_spec {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k) (T : TierSystem G k)
    (Q : TierReq k) (hq0 : 0 < Q.req ⟨0, hk⟩) (hV : 2 ≤ Fintype.card V)
    (hfeas : IsTierFGC T Q G.edgeFinset) {α : ℝ} {C₁ : Finset (Sym2 V)}
    (hC₁_q : IsQECSS G (Q.req ⟨0, hk⟩) C₁)
    (hC₁_approx : ∀ Fq : Finset (Sym2 V), IsQECSS G (Q.req ⟨0, hk⟩) Fq →
      (C₁.card : ℝ) ≤ α * (Fq.card : ℝ)) :
    let F := unitCostAlg G hk T Q C₁
    IsTierFGC T Q F ∧
      ∀ Fstar : Finset (Sym2 V), IsTierFGC T Q Fstar →
        (F.card : ℝ) ≤
          (α + 2 * ((Q.req ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ - Q.req ⟨0, hk⟩ : ℕ) : ℝ) /
            (Q.req ⟨0, hk⟩ : ℝ)) * (Fstar.card : ℝ) := by
  dsimp only
  unfold unitCostAlg
  have houter := augmentOuterLoop_spec G hk T Q hq0 hV hfeas hC₁_q (k - 1)
    (Nat.sub_lt hk Nat.zero_lt_one)
  refine ⟨?_, fun Fstar hFstar ↦ ?_⟩
  · by_cases hk1 : k = 1
    · have hEq : baseReq Q hk = Q := by
        apply tierReq_ext
        intro a
        have ha0 : a = ⟨0, hk⟩ := Fin.ext (by have := a.isLt; dsimp only; omega)
        simp [baseReq, ha0]
      have h0 := houter.2.1 (by omega)
      rwa [hEq] at h0
    · have hpos : 0 < k - 1 := by omega
      have hEq : stepReq Q ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ hpos
          (Q.req ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ - Q.req ⟨k - 1 - 1, by omega⟩) = Q := by
        apply tierReq_ext
        intro a
        dsimp only [stepReq]
        split_ifs with ha
        · rfl
        · have ha_eq : a = ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ :=
            Fin.ext (by have := a.isLt; dsimp only; omega)
          have hmono : Q.req ⟨k - 1 - 1, by omega⟩ ≤
              Q.req ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ :=
            Q.mono (Fin.le_def.mpr (by dsimp only; omega))
          rw [ha_eq]
          omega
      have hfgc := houter.1 hpos
      rwa [hEq] at hfgc
  · have hFstar_q : IsQECSS G (Q.req ⟨0, hk⟩) Fstar := by
      rw [isQECSS_iff_isTierFGC_baseReq hk T Q]
      exact isTierFGC_of_req_le
        (fun a ↦ by dsimp only [baseReq]; exact Q.mono (Fin.le_def.mpr (Nat.zero_le a.val)))
        hFstar
    have hC₁_le : (C₁.card : ℝ) ≤ α * (Fstar.card : ℝ) := hC₁_approx Fstar hFstar_q
    have hhand : Q.req ⟨0, hk⟩ * Fintype.card V ≤ 2 * Fstar.card :=
      qECSS_card_handshaking hV hFstar_q
    have hq1_pos : (0 : ℝ) < (Q.req ⟨0, hk⟩ : ℝ) := by exact_mod_cast hq0
    have hV_le : ((Fintype.card V - 1 : ℕ) : ℝ) ≤ 2 * (Fstar.card : ℝ) / (Q.req ⟨0, hk⟩ : ℝ) := by
      rw [le_div_iff₀ hq1_pos]
      have h1 : ((Fintype.card V - 1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast Nat.sub_le (Fintype.card V) 1
      have h2 : (Q.req ⟨0, hk⟩ : ℝ) * (Fintype.card V : ℝ) ≤ 2 * (Fstar.card : ℝ) := by
        exact_mod_cast hhand
      nlinarith
    have hcard_real :
        ((augmentOuterLoop G hk T Q (k - 1) (Nat.sub_lt hk Nat.zero_lt_one) C₁).card : ℝ) ≤
          (C₁.card : ℝ) +
            ((Q.req ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ - Q.req ⟨0, hk⟩ : ℕ) : ℝ) *
              ((Fintype.card V - 1 : ℕ) : ℝ) := by
      exact_mod_cast houter.2.2
    have hmul_le :
        ((Q.req ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ - Q.req ⟨0, hk⟩ : ℕ) : ℝ) *
            ((Fintype.card V - 1 : ℕ) : ℝ) ≤
          (2 * ((Q.req ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ - Q.req ⟨0, hk⟩ : ℕ) : ℝ) /
            (Q.req ⟨0, hk⟩ : ℝ)) * (Fstar.card : ℝ) := by
      calc
        _ ≤ ((Q.req ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ - Q.req ⟨0, hk⟩ : ℕ) : ℝ) *
              (2 * (Fstar.card : ℝ) / (Q.req ⟨0, hk⟩ : ℝ)) :=
              mul_le_mul_of_nonneg_left hV_le (Nat.cast_nonneg _)
        _ = (2 * ((Q.req ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ - Q.req ⟨0, hk⟩ : ℕ) : ℝ) /
              (Q.req ⟨0, hk⟩ : ℝ)) * (Fstar.card : ℝ) := by ring
    linarith

end Algorithm3AndTheorem12

section ConstructiveQECSSInstantiation

/-- Greedy maximal spanning forest extraction from an edge list `es` (`Nagamochi–Ibaraki`
building block): adds an edge `s(u, v)` iff `u` and `v` are not yet reachable in the forest. -/
noncomputable def greedyMaxForest {V : Type*} [DecidableEq V] :
    List (Sym2 V) → Finset (Sym2 V) → Finset (Sym2 V)
  | [], F => F
  | e :: rest, F => by
    classical
    let add : Bool := Sym2.lift ⟨fun u v ↦
      decide (u ≠ v ∧ ¬ (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable u v),
      fun u v ↦ by
        apply decide_eq_decide.mpr
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, fun hr ↦ h2 hr.symm⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1.symm, fun hr ↦ h2 hr.symm⟩⟩⟩ e
    exact if add then greedyMaxForest rest (insert e F) else greedyMaxForest rest F

private lemma greedyMaxForest_spec {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (es : List (Sym2 V)) (hes : ∀ e ∈ es, e ∈ G.edgeFinset)
    (F : Finset (Sym2 V)) (hFG : F ⊆ G.edgeFinset)
    (hacyc : (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).IsAcyclic) :
    let out := greedyMaxForest es F
    F ⊆ out ∧ out ⊆ F ∪ es.toFinset ∧ out ⊆ G.edgeFinset ∧
      (SimpleGraph.fromEdgeSet (out : Set (Sym2 V))).IsAcyclic ∧
      ∀ u v : V, s(u, v) ∈ es → (SimpleGraph.fromEdgeSet (out : Set (Sym2 V))).Reachable u v := by
  classical
  induction es generalizing F with
  | nil =>
    exact ⟨Subset.rfl, by simp [greedyMaxForest], hFG, hacyc, fun _ _ h ↦ by simp at h⟩
  | cons e rest ih =>
    have heG : e ∈ G.edgeFinset := hes e List.mem_cons_self
    have hrestG : ∀ e' ∈ rest, e' ∈ G.edgeFinset := fun e' he' ↦
      hes e' (List.mem_cons_of_mem e he')
    dsimp only [greedyMaxForest]
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := (SimpleGraph.mem_edgeFinset.mp heG).ne
      simp only [Sym2.lift_mk]
      by_cases hnr : ¬ (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable u v
      · have hcond : decide (u ≠ v ∧ ¬ (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable u v) =
            true := decide_eq_true ⟨huv, hnr⟩
        simp only [hcond, ↓reduceIte]
        have hF'G : insert s(u, v) F ⊆ G.edgeFinset := Finset.insert_subset heG hFG
        have hacyc' : (SimpleGraph.fromEdgeSet ((insert s(u, v) F : Finset (Sym2 V)) :
            Set (Sym2 V))).IsAcyclic := by
          intro x p hp
          let H := SimpleGraph.fromEdgeSet (F : Set (Sym2 V))
          let H' := SimpleGraph.fromEdgeSet ((insert s(u, v) F : Finset (Sym2 V)) : Set (Sym2 V))
          by_cases hmem : s(u, v) ∈ p.edges
          · -- Delete `s(u, v)` from cycle `p` to obtain a walk in `H` between `u` and `v`.
            have hex_edge : ∃ (a b : V) (hadj : H'.Adj a b) (r : H'.Walk b a),
                s(a, b) = s(u, v) ∧ s(u, v) ∉ r.edges := by
              have hnd := hp.edges_nodup
              have hsplit : ∀ {x y : V} (w : H'.Walk x y), w.edges.Nodup → s(u, v) ∈ w.edges →
                  ∃ (a b : V) (w1 : H'.Walk x a) (hadj : H'.Adj a b) (w2 : H'.Walk b y),
                    s(a, b) = s(u, v) ∧ s(u, v) ∉ w1.edges ∧ s(u, v) ∉ w2.edges := by
                intro x y w
                induction w with
                | nil => intro _ h; simp at h
                | @cons a b c hab w' ihw =>
                  intro hnd' hmem'
                  rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd'
                  rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem'
                  rcases hmem' with hEq | hmem_tail
                  · exact ⟨a, b, .nil, hab, w', hEq.symm, by simp, hEq ▸ hnd'.1⟩
                  · obtain ⟨a', b', w1, hadj', w2, hEq', h1, h2⟩ := ihw hnd'.2 hmem_tail
                    have hne : s(a, b) ≠ s(u, v) := fun h ↦ hnd'.1 (h ▸ hmem_tail)
                    exact ⟨a', b', .cons hab w1, hadj', w2, hEq', by simp [hne.symm, h1], h2⟩
              obtain ⟨a, b, w1, hadj', w2, hEq', h1, h2⟩ := hsplit p hnd hmem
              refine ⟨a, b, hadj', w2.append w1, hEq', ?_⟩
              rw [SimpleGraph.Walk.edges_append, List.mem_append]
              exact not_or.mpr ⟨h2, h1⟩
            obtain ⟨a, b, _, r, hEq', hnot_r⟩ := hex_edge
            have hr_sub : ∀ e' ∈ r.edges, e' ∈ F := by
              intro e' he'
              have hne : e' ≠ s(u, v) := fun h ↦ hnot_r (h ▸ he')
              have hmem' : e' ∈ insert s(u, v) F := by
                have h := r.edges_subset_edgeSet he'
                induction e' using Sym2.ind with
                | _ p₁ p₂ =>
                  have hAdj : H'.Adj p₁ p₂ := h
                  exact Finset.mem_coe.mp hAdj.1
              rcases Finset.mem_insert.mp hmem' with hEq | hF'
              · exact absurd hEq hne
              · exact hF'
            have hr_H : H.Reachable b a := reachable_of_walk_edges_sub r hr_sub
            rcases Sym2.eq_iff.mp hEq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hnr hr_H.symm
            · exact hnr hr_H
          · -- Cycle `p` avoids `s(u, v)`, so it is already a cycle in `H`.
            have hle_p : ∀ e' ∈ p.edges, e' ∈ (F : Set (Sym2 V)) := by
              intro e' he'
              have hne : e' ≠ s(u, v) := fun h ↦ hmem (h ▸ he')
              have hmem' : e' ∈ insert s(u, v) F := by
                have h := p.edges_subset_edgeSet he'
                induction e' using Sym2.ind with
                | _ p₁ p₂ =>
                  have hAdj : H'.Adj p₁ p₂ := h
                  exact Finset.mem_coe.mp hAdj.1
              rcases Finset.mem_insert.mp hmem' with hEq | hF'
              · exact absurd hEq hne
              · exact Finset.mem_coe.mpr hF'
            have hex_cyc : ∃ pH : H.Walk x x, pH.IsCycle := by
              let liftW : ∀ {a b : V} (w : H'.Walk a b),
                  (∀ e' ∈ w.edges, e' ∈ (F : Set (Sym2 V))) →
                  {wH : H.Walk a b // wH.edges = w.edges ∧ wH.support = w.support} := by
                intro a b w
                induction w with
                | nil => intro _; exact ⟨.nil, rfl, rfl⟩
                | @cons a b c hab w' ihw =>
                  intro hsub
                  have habH : H.Adj a b := ⟨hsub s(a, b) (by simp), hab.ne⟩
                  obtain ⟨wH', heqE, heqS⟩ := ihw (fun e' he' ↦ hsub e' (by simp [he']))
                  exact ⟨.cons habH wH', by simp [heqE], by simp [heqS]⟩
              obtain ⟨pH, heqE, heqS⟩ := liftW p hle_p
              refine ⟨pH, ⟨⟨?_, ?_⟩, ?_⟩⟩
              · rw [SimpleGraph.Walk.isTrail_def, heqE]; exact hp.edges_nodup
              · intro hnil
                have hlen : p.edges = [] := by rw [← heqE, hnil]; rfl
                cases p with
                | nil => exact hp.ne_nil rfl
                | cons _ _ => simp at hlen
              · rw [heqS]; exact hp.support_nodup
            obtain ⟨pH, hpH⟩ := hex_cyc
            exact hacyc pH hpH
        have hrec := ih hrestG (insert s(u, v) F) hF'G hacyc'
        refine ⟨(Finset.subset_insert _ F).trans hrec.1, ?_, hrec.2.2.1, hrec.2.2.2.1, ?_⟩
        · intro e' he'
          rcases Finset.mem_union.mp (hrec.2.1 he') with h1 | h2
          · rcases Finset.mem_insert.mp h1 with rfl | hF'
            · exact Finset.mem_union_right _ (List.mem_toFinset.mpr List.mem_cons_self)
            · exact Finset.mem_union_left _ hF'
          · exact Finset.mem_union_right _
              (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp h2)))
        · intro a b hab
          rcases List.mem_cons.mp hab with hEq | htail
          · have hmem_out : s(a, b) ∈ greedyMaxForest rest (insert s(u, v) F) :=
              hrec.1 (hEq ▸ Finset.mem_insert_self _ _)
            have hab_ne : a ≠ b := by
              have hAdj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp (hEq ▸ heG)
              exact hAdj.ne
            exact SimpleGraph.Adj.reachable ⟨Finset.mem_coe.mpr hmem_out, hab_ne⟩
          · exact hrec.2.2.2.2 a b htail
      · push Not at hnr
        have hcond : decide (u ≠ v ∧ ¬ (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable u v) =
            false := decide_eq_false (fun h ↦ h.2 hnr)
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        have hrec := ih hrestG F hFG hacyc
        refine ⟨hrec.1, ?_, hrec.2.2.1, hrec.2.2.2.1, ?_⟩
        · intro e' he'
          rcases Finset.mem_union.mp (hrec.2.1 he') with h1 | h2
          · exact Finset.mem_union_left _ h1
          · exact Finset.mem_union_right _
              (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp h2)))
        · intro a b hab
          rcases List.mem_cons.mp hab with hEq | htail
          · have hle : SimpleGraph.fromEdgeSet (F : Set (Sym2 V)) ≤
                SimpleGraph.fromEdgeSet ((greedyMaxForest rest F : Finset (Sym2 V)) :
                  Set (Sym2 V)) := SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr hrec.1)
            rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hnr.mono hle
            · exact hnr.symm.mono hle
          · exact hrec.2.2.2.2 a b htail

/-- Nagamochi–Ibaraki sparse certificate: iteratively extracts `q` edge-disjoint greedy maximal
spanning forests from `G.edgeFinset`. -/
noncomputable def nagamochiIbarakiQECSS {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] : ℕ → Finset (Sym2 V)
  | 0 => ∅
  | q + 1 =>
    let Fprev := nagamochiIbarakiQECSS G q
    let avail := G.edgeFinset \ Fprev
    Fprev ∪ greedyMaxForest avail.toList ∅

/-- Constructive `2`-approximation for `q`-ECSS via Nagamochi–Ibaraki sparse certificate:
whenever `G` is `q`-edge-connected and `|V| ≥ 2`, `nagamochiIbarakiQECSS G q` is a `q`-ECSS
with cardinality at most `q · (|V| - 1) ≤ 2 · |F*|` for every `q`-ECSS `F*`. -/
theorem nagamochiIbarakiQECSS_spec {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (hV : 2 ≤ Fintype.card V) (q : ℕ) (hG : IsQECSS G q G.edgeFinset) :
    let C := nagamochiIbarakiQECSS G q
    IsQECSS G q C ∧
      C.card ≤ q * (Fintype.card V - 1) ∧
      ∀ Fq : Finset (Sym2 V), IsQECSS G q Fq → (C.card : ℝ) ≤ 2 * (Fq.card : ℝ) := by
  classical
  have hmain : ∀ m : ℕ,
      let C := nagamochiIbarakiQECSS G m
      C ⊆ G.edgeFinset ∧
        C.card ≤ m * (Fintype.card V - 1) ∧
        ∀ R : Finset V, IsNonTrivialCut R →
          min m (cutEdges G.edgeFinset R).card ≤ (cutEdges C R).card := by
    intro m
    induction m with
    | zero =>
      refine ⟨Finset.empty_subset _, by simp [nagamochiIbarakiQECSS],
        fun R _ ↦ by simp [nagamochiIbarakiQECSS]⟩
    | succ m ih =>
      dsimp only [nagamochiIbarakiQECSS]
      set Fprev := nagamochiIbarakiQECSS G m
      set avail := G.edgeFinset \ Fprev
      have hacyc0 : (SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 V)) : Set (Sym2 V))).IsAcyclic := by
        intro v p hp
        cases p with
        | nil => exact hp.ne_nil rfl
        | cons hadj _ => exact False.elim (by simpa using hadj.1)
      have hfor := greedyMaxForest_spec (G := G) avail.toList
        (fun e he ↦ Finset.sdiff_subset (Finset.mem_toList.mp he)) ∅ (Finset.empty_subset _) hacyc0
      set Tfor := greedyMaxForest avail.toList ∅
      have hTsub_avail : Tfor ⊆ avail := by
        intro e he
        have hmem := hfor.2.1 he
        rw [Finset.empty_union, List.mem_toFinset] at hmem
        exact Finset.mem_toList.mp hmem
      have hTcard : Tfor.card ≤ Fintype.card V - 1 :=
        card_le_sub_one_of_acyclic hfor.2.2.1 hfor.2.2.2.1
      have hdisj : Disjoint Fprev Tfor :=
        Finset.disjoint_left.mpr fun e h1 h2 ↦ (Finset.mem_sdiff.mp (hTsub_avail h2)).2 h1
      refine ⟨Finset.union_subset ih.1 hfor.2.2.1, ?_, fun R hR ↦ ?_⟩
      · calc
          (Fprev ∪ Tfor).card ≤ Fprev.card + Tfor.card := Finset.card_union_le _ _
          _ ≤ m * (Fintype.card V - 1) + (Fintype.card V - 1) := Nat.add_le_add ih.2.1 hTcard
          _ = (m + 1) * (Fintype.card V - 1) := by ring
      · have hcut_union : (cutEdges (Fprev ∪ Tfor) R).card =
            (cutEdges Fprev R).card + (cutEdges Tfor R).card := by
          rw [cutEdges_union_eq, Finset.card_union_of_disjoint
            (Disjoint.mono (cutEdges_subset _ _) (cutEdges_subset _ _) hdisj)]
        by_cases hT0 : (cutEdges Tfor R).card = 0
        · -- No `Tfor`-edge crosses `R`, so no `avail`-edge crosses `R`.
          have hsub_cut : cutEdges G.edgeFinset R ⊆ cutEdges Fprev R := by
            intro e he
            by_contra hnotF
            have he_avail : e ∈ avail :=
              Finset.mem_sdiff.mpr ⟨(mem_cutEdges.mp he).1,
                fun hF ↦ hnotF (mem_cutEdges.mp he |> fun h ↦ mem_cutEdges.mpr ⟨hF, h.2⟩)⟩
            induction e using Sym2.ind with
            | _ u v =>
              have hreach := hfor.2.2.2.2 u v (Finset.mem_toList.mpr he_avail)
              obtain ⟨w⟩ := hreach
              have hcr := (crossesCut_mk_iff R u v).mp (mem_cutEdges.mp he).2
              obtain ⟨e', he', _⟩ := exists_cutEdge_of_walk w hcr
              have : 0 < (cutEdges Tfor R).card := Finset.card_pos.mpr ⟨e', he'⟩
              omega
          have hge_all : (cutEdges G.edgeFinset R).card ≤ (cutEdges Fprev R).card :=
            Finset.card_le_card hsub_cut
          have hle_min :
              min (m + 1) (cutEdges G.edgeFinset R).card ≤ (cutEdges G.edgeFinset R).card :=
            min_le_right _ _
          omega
        · have hprev := ih.2.2 R hR
          omega
  have hm := hmain q
  have hC_q : IsQECSS G q (nagamochiIbarakiQECSS G q) := by
    rw [isQECSS_iff]
    refine ⟨hm.1, fun R hR ↦ ?_⟩
    have hG_cut := ((isQECSS_iff).mp hG).2 R hR
    have hmin := hm.2.2 R hR
    rw [Nat.min_eq_left hG_cut] at hmin
    exact hmin
  refine ⟨hC_q, hm.2.1, fun Fq hFq ↦ ?_⟩
  have hhand : q * Fintype.card V ≤ 2 * Fq.card := qECSS_card_handshaking hV hFq
  have hle : (nagamochiIbarakiQECSS G q).card ≤ 2 * Fq.card :=
    hm.2.1.trans ((Nat.mul_le_mul_left q (Nat.sub_le _ 1)).trans hhand)
  exact_mod_cast hle

/-- **Theorem 1.2 (Constructive instantiation)** (`thm:cardinality`, `main.tex`, L123-125):
instantiating Algorithm 3 with `nagamochiIbarakiQECSS` yields a fully constructive
`(2 + 2 (q_k - q_1) / q_1)`-approximation (equivalently `2 q_k / q_1`-approximation) for
min-cardinality `k`-tier FGC. -/
theorem unitCostTwoApprox_spec {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k) (T : TierSystem G k)
    (Q : TierReq k) (hq0 : 0 < Q.req ⟨0, hk⟩) (hV : 2 ≤ Fintype.card V)
    (hfeas : IsTierFGC T Q G.edgeFinset) :
    let F := unitCostAlg G hk T Q (nagamochiIbarakiQECSS G (Q.req ⟨0, hk⟩))
    IsTierFGC T Q F ∧
      ∀ Fstar : Finset (Sym2 V), IsTierFGC T Q Fstar →
        (F.card : ℝ) ≤
          (2 * (Q.req ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ : ℝ) / (Q.req ⟨0, hk⟩ : ℝ)) *
            (Fstar.card : ℝ) := by
  have hGq : IsQECSS G (Q.req ⟨0, hk⟩) G.edgeFinset := by
    rw [isQECSS_iff_isTierFGC_baseReq hk T Q]
    exact isTierFGC_of_req_le
      (fun a ↦ by dsimp only [baseReq]; exact Q.mono (Fin.le_def.mpr (Nat.zero_le a.val)))
      hfeas
  have hNI := nagamochiIbarakiQECSS_spec G hV (Q.req ⟨0, hk⟩) hGq
  have hmain := unitCostAlg_spec G hk T Q hq0 hV hfeas hNI.1 hNI.2.2
  refine ⟨hmain.1, fun Fstar hFstar ↦ ?_⟩
  have hle := hmain.2 Fstar hFstar
  have hq1_le_qk : Q.req ⟨0, hk⟩ ≤ Q.req ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ :=
    Q.mono (Fin.le_def.mpr (Nat.zero_le _))
  have hq1_pos : (0 : ℝ) < (Q.req ⟨0, hk⟩ : ℝ) := by exact_mod_cast hq0
  have hratio :
      (2 : ℝ) + 2 * ((Q.req ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ - Q.req ⟨0, hk⟩ : ℕ) : ℝ) /
          (Q.req ⟨0, hk⟩ : ℝ) =
        2 * (Q.req ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ : ℝ) / (Q.req ⟨0, hk⟩ : ℝ) := by
    rw [Nat.cast_sub hq1_le_qk]
    field_simp [hq1_pos.ne']
    ring
  rwa [hratio] at hle

end ConstructiveQECSSInstantiation

end Papers.arxiv_2608_28313
