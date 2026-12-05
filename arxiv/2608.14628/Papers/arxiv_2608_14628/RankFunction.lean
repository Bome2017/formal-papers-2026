module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khallil Berrekkal, Joanna A.
   Ellis-Monaghan, Merijn Moody, Clélia de Mulatier, "A formal framework for higher-order spin
   models via hypergraphs, polymatroids, and the Tutte polynomial", arXiv:2608.14628,
   https://arxiv.org/abs/2608.14628v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Polymatroid.Hypergraphical
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2608_14628.LoopblindFamilies

import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Counting Functions, Rank Functions, and Rank Generating Functions

This module formalizes Section 3.1 of Berrekkal, Ellis-Monaghan, Moody, and de Mulatier,
*A formal framework for higher-order spin models via hypergraphs, polymatroids, and the Tutte
polynomial* (`arXiv:2608.14628v1`).

## Main declarations

- `HypergraphicalModel.countingFunc`, `HypergraphicalModel.rankFunc`: the counting function `R_M`
  and `WithTop ℝ`-valued rank function `r_M` of a boolean hypergraphical model (Definition 3.1).
- `rankPow`, `rankGenFunc`: the convention `q^{-∞} = 0` and the rank generating function
  `Z̃(q, v; r)` (Definition 3.3).
- `deltaPotts_graph_countingFunc`, `deltaPotts_graph_rankFunc`: counting and rank functions of
  `M(G; I^{q-Potts})` on a simple graph `G` (Example 3.2).
- `HypergraphicalModel.evalRankPoly`, `HypergraphicalModel.partitionFunction_eq_evalRankPoly`,
  `HypergraphicalModel.partitionFunction_eq_rankGenFunc`: expansion of `Z(M; g)` in
  `v_e = exp(g_e) - 1` and in terms of the rank generating function (Proposition 3.4).
- `rankFunc_eq_iff_partitionFunction_eq`: partition functions determine and are determined by the
  rank function (Corollary 3.5).
- `HypergraphicalModel.evalRankPoly_one`, `HypergraphicalModel.evalRankPoly_neg_one`: counting
  evaluations at `v_e = 1` and `v_e = -1` (Theorem 3.6).
- `rankDelete`, `rankContract`, `rankGenFunc_delcon`: set-function deletion/contraction and the
  abstract deletion–contraction recurrence for `Z̃` (Definition 3.7 and Theorem 3.8).

## Source correspondence

In `mainaxv.tex` (`arXiv:2608.14628v1`):
- `\label{def:rankfunc}`: `HypergraphicalModel.countingFunc`, `HypergraphicalModel.rankFunc`.
- `\label{ex:rankfunc_potts_graph}`: `deltaPotts_graph_countingFunc`, `deltaPotts_graph_rankFunc`.
- `\label{def:abstract_rankpoly}`: `rankPow`, `rankGenFunc`.
- `\label{prop:boolmodcountex}`: `HypergraphicalModel.partitionFunction_eq_evalRankPoly`,
  `HypergraphicalModel.partitionFunction_eq_rankGenFunc`.
- `\label{cor:rank_determines_partition}`: `rankFunc_eq_iff_partitionFunction_eq`.
- `\label{theo:counteval}`: `HypergraphicalModel.evalRankPoly_one`,
  `HypergraphicalModel.partitionFunction_log_two`, `HypergraphicalModel.evalRankPoly_neg_one`.
- Definition (Set Function Deletion and Contraction), `\label{theo:rankdelcon}`: `rankDelete`,
  `rankContract`, `rankGenFunc_delcon`.

## Formalization Notes

None in this module. (The `v_e = -1` evaluation in `\label{theo:counteval}` is formalized as
evaluation of the `v`-polynomial `evalRankPoly` / `rankGenFunc`, since no `g ∈ ℂ^E` satisfies
`exp(g_e) - 1 = -1`.)
-/

public section

open scoped Finset

namespace Papers.arxiv_2608_14628

/-! ### 1. Counting Function and Rank Function (Definition 3.1) -/

namespace HypergraphicalModel

section CountingAndRank

variable {V E S : Type*} {H : MultisetHypergraph V E}

/-- Definition 3.1 (`def:rankfunc`): The *counting function* `R_M(A)` counts configurations
`s : H.verts → S` satisfying `M.phi e s = 1` for every active edge `e ∈ A ∩ H.edges`. -/
noncomputable def countingFunc (M : HypergraphicalModel H S) (A : Finset E) : ℕ :=
  Nat.card {s : H.verts → S // ∀ e ∈ A, e ∈ H.edges → M.phi e s = 1}

/-- Definitional characterization of `countingFunc` on arbitrary `A : Finset E`. -/
lemma countingFunc_def (M : HypergraphicalModel H S) (A : Finset E) :
    M.countingFunc A =
      Nat.card {s : H.verts → S // ∀ e ∈ A, e ∈ H.edges → M.phi e s = 1} := by
  rfl

/-- `M.countingFunc` depends only on `A ∩ H.edges`. -/
@[simp] lemma countingFunc_inter_edges [DecidableEq E] (M : HypergraphicalModel H S)
    (A : Finset E) :
    M.countingFunc (A ∩ H.edges) = M.countingFunc A := by
  rw [countingFunc_def, countingFunc_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun s ↦ ?_)
  simp only [Finset.mem_inter, and_imp]
  exact ⟨fun h e heA heH ↦ h e heA heH heH, fun h e heA _ heH ↦ h e heA heH⟩

/-- On subsets `A ⊆ H.edges`, `M.countingFunc A` equals `#{s | ∀ e ∈ A, M.phi e s = 1}`. -/
lemma countingFunc_eq_card_filter [Fintype (H.verts → S)] (M : HypergraphicalModel H S)
    {A : Finset E} (hA : A ⊆ H.edges)
    [DecidablePred fun s : H.verts → S ↦ ∀ e ∈ A, M.phi e s = 1] :
    M.countingFunc A = #(Finset.univ.filter fun s : H.verts → S ↦ ∀ e ∈ A, M.phi e s = 1) := by
  rw [countingFunc_def]
  have heqv : {s : H.verts → S // ∀ e ∈ A, e ∈ H.edges → M.phi e s = 1} ≃
      {s : H.verts → S // ∀ e ∈ A, M.phi e s = 1} :=
    Equiv.subtypeEquivRight fun s ↦ ⟨fun h e he ↦ h e he (hA he), fun h e he _ ↦ h e he⟩
  have hcard : Nat.card {s : H.verts → S // ∀ e ∈ A, M.phi e s = 1} =
      #(Finset.univ.filter fun s : H.verts → S ↦ ∀ e ∈ A, M.phi e s = 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact (Nat.card_congr heqv).trans hcard

/-- Counting function on the empty subset equals `|S| ^ |V|`. -/
@[simp] lemma countingFunc_empty (M : HypergraphicalModel H S) :
    M.countingFunc ∅ = Nat.card S ^ #H.verts := by
  rw [countingFunc_def]
  have heqv : {s : H.verts → S // ∀ e ∈ (∅ : Finset E), e ∈ H.edges → M.phi e s = 1} ≃
      (H.verts → S) :=
    Equiv.subtypeUnivEquiv fun _ e he ↦ (Finset.notMem_empty e he).elim
  rw [Nat.card_congr heqv, Nat.card_fun, Nat.card_eq_fintype_card (α := H.verts), Fintype.card_coe]

/-- Counting function is antitone under subset inclusion. -/
lemma countingFunc_antitone [Finite S] (M : HypergraphicalModel H S) {A B : Finset E}
    (hAB : A ⊆ B) : M.countingFunc B ≤ M.countingFunc A := by
  have : Finite (H.verts → S) := Pi.finite
  rw [countingFunc_def, countingFunc_def]
  exact Nat.card_le_card_of_injective
    (fun s ↦ ⟨s.1, fun e he heH ↦ s.2 e (hAB he) heH⟩)
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

/-- Counting function is bounded above by `|S| ^ |V|`. -/
lemma countingFunc_le_card_pow [Finite S] (M : HypergraphicalModel H S) (A : Finset E) :
    M.countingFunc A ≤ Nat.card S ^ #H.verts :=
  (M.countingFunc_antitone (Finset.empty_subset A)).trans_eq M.countingFunc_empty

/-- Definition 3.1 (`def:rankfunc`): The *rank function* `r_M : Finset E → WithTop ℝ`, given by
`(|V| : ℝ) - log_q R_M(A)` when `R_M(A) > 0` and `⊤` (`∞`) when `R_M(A) = 0`. -/
noncomputable def rankFunc (M : HypergraphicalModel H S) (A : Finset E) : WithTop ℝ :=
  let R := M.countingFunc A
  if R = 0 then ⊤
  else (((#H.verts : ℝ) - Real.logb (Nat.card S : ℝ) (R : ℝ) : ℝ) : WithTop ℝ)

/-- Definitional unfolding of `rankFunc`. -/
lemma rankFunc_def (M : HypergraphicalModel H S) (A : Finset E) :
    M.rankFunc A =
      if M.countingFunc A = 0 then ⊤
      else (((#H.verts : ℝ) - Real.logb (Nat.card S : ℝ) (M.countingFunc A : ℝ) : ℝ) :
        WithTop ℝ) := by
  rfl

/-- `M.rankFunc A` equals `⊤` if and only if `M.countingFunc A = 0`. -/
@[simp] lemma rankFunc_eq_top_iff (M : HypergraphicalModel H S) (A : Finset E) :
    M.rankFunc A = ⊤ ↔ M.countingFunc A = 0 := by
  rw [rankFunc_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false WithTop.coe_ne_top h

/-- `M.rankFunc` depends only on `A ∩ H.edges`. -/
@[simp] lemma rankFunc_inter_edges [DecidableEq E] (M : HypergraphicalModel H S)
    (A : Finset E) :
    M.rankFunc (A ∩ H.edges) = M.rankFunc A := by
  simp only [rankFunc_def, countingFunc_inter_edges]

/-- When `1 < Nat.card S` and `M.countingFunc A = (Nat.card S) ^ k`, we have
`M.rankFunc A = (#H.verts - k : ℝ)`. -/
lemma rankFunc_eq_of_countingFunc_eq_pow (M : HypergraphicalModel H S) (hq : 1 < Nat.card S)
    {A : Finset E} {k : ℕ} (hk : M.countingFunc A = Nat.card S ^ k) :
    M.rankFunc A = (((#H.verts : ℝ) - (k : ℝ) : ℝ) : WithTop ℝ) := by
  have hqpos : 0 < Nat.card S := lt_trans zero_lt_one hq
  have hne : M.countingFunc A ≠ 0 := by rw [hk]; exact pow_ne_zero k hqpos.ne'
  rw [rankFunc_def, ite_eq_right_iff.mpr fun h ↦ (hne h).elim, hk]
  congr 1
  have hqR1 : (1 : ℝ) < (Nat.card S : ℝ) := by exact_mod_cast hq
  rw [Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one hqR1, mul_one]

/-- Normalization: for `1 < Nat.card S`, `M.rankFunc ∅ = 0`. -/
@[simp] lemma rankFunc_empty (M : HypergraphicalModel H S) (hq : 1 < Nat.card S) :
    M.rankFunc ∅ = (0 : WithTop ℝ) := by
  rw [M.rankFunc_eq_of_countingFunc_eq_pow hq M.countingFunc_empty, sub_self]
  rfl

/-- Nonnegativity of `M.rankFunc A` when `1 < Nat.card S`. -/
lemma rankFunc_nonneg [Finite S] (M : HypergraphicalModel H S) (hq : 1 < Nat.card S)
    (A : Finset E) :
    (0 : WithTop ℝ) ≤ M.rankFunc A := by
  rw [rankFunc_def]
  split_ifs with h
  · exact le_top
  · change ((0 : ℝ) : WithTop ℝ) ≤ _
    rw [WithTop.coe_le_coe]
    have hRpos : (0 : ℝ) < (M.countingFunc A : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have hle : (M.countingFunc A : ℝ) ≤ (Nat.card S : ℝ) ^ #H.verts := by
      exact_mod_cast M.countingFunc_le_card_pow A
    have hq1 : (1 : ℝ) < (Nat.card S : ℝ) := by exact_mod_cast hq
    have hlog : Real.logb (Nat.card S : ℝ) (M.countingFunc A : ℝ) ≤ (#H.verts : ℝ) := by
      have := Real.logb_le_logb_of_le hq1 hRpos hle
      rwa [Real.logb_pow, Real.logb_self_eq_one hq1, mul_one] at this
    linarith

/-- Monotonicity of `M.rankFunc` when `1 < Nat.card S`. -/
lemma rankFunc_mono [Finite S] (M : HypergraphicalModel H S) (hq : 1 < Nat.card S)
    {A B : Finset E} (hAB : A ⊆ B) : M.rankFunc A ≤ M.rankFunc B := by
  rw [rankFunc_def, rankFunc_def]
  by_cases hA : M.countingFunc A = 0 <;> by_cases hB : M.countingFunc B = 0
  · simp [hA, hB]
  · have hB0 : M.countingFunc B = 0 :=
      Nat.le_zero.mp (hA ▸ M.countingFunc_antitone hAB)
    exact absurd hB0 hB
  · simp [hA, hB]
  · rw [ite_eq_right hA, ite_eq_right hB, WithTop.coe_le_coe]
    have hq1 : (1 : ℝ) < (Nat.card S : ℝ) := by exact_mod_cast hq
    have hBpos : (0 : ℝ) < (M.countingFunc B : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB)
    have hle : (M.countingFunc B : ℝ) ≤ (M.countingFunc A : ℝ) := by
      exact_mod_cast M.countingFunc_antitone hAB
    have hlog : Real.logb (Nat.card S : ℝ) (M.countingFunc B : ℝ) ≤
        Real.logb (Nat.card S : ℝ) (M.countingFunc A : ℝ) :=
      Real.logb_le_logb_of_le hq1 hBpos hle
    linarith

end CountingAndRank

end HypergraphicalModel

/-! ### 2. Rank Generating Function and Convention `q^{-∞} = 0` (Definition 3.3) -/

section RankGenFunc

/-- Convention `q^{-r}` for `r : WithTop ℝ`, sending `⊤` (`∞`) to `0` and `(x : ℝ)` to
`q ^ (-x : ℂ)`. -/
noncomputable def rankPow (q : ℂ) (x : WithTop ℝ) : ℂ :=
  match x with
  | ⊤ => 0
  | (r : ℝ) => q ^ (-r : ℂ)

/-- `rankPow q ⊤ = 0`. -/
@[simp] lemma rankPow_top (q : ℂ) : rankPow q ⊤ = 0 := by rfl

/-- `rankPow q (r : WithTop ℝ) = q ^ (-r : ℂ)`. -/
@[simp] lemma rankPow_coe (q : ℂ) (r : ℝ) : rankPow q (r : WithTop ℝ) = q ^ (-r : ℂ) := by rfl

/-- For a model `M` with `1 < Nat.card S`, `(Nat.card S : ℂ) ^ #H.verts * rankPow (Nat.card S : ℂ)
(M.rankFunc A)` recovers the integer count `(M.countingFunc A : ℂ)`. -/
lemma card_pow_mul_rankPow_rankFunc {V E S : Type*} {H : MultisetHypergraph V E}
    (M : HypergraphicalModel H S) (hq : 1 < Nat.card S) (A : Finset E) :
    (Nat.card S : ℂ) ^ #H.verts * rankPow (Nat.card S : ℂ) (M.rankFunc A) =
      (M.countingFunc A : ℂ) := by
  rw [HypergraphicalModel.rankFunc_def]
  split_ifs with h
  · simp [h]
  · rw [rankPow_coe]
    have hqpos : (0 : ℝ) < (Nat.card S : ℝ) := by exact_mod_cast lt_trans zero_lt_one hq
    have hq1 : (Nat.card S : ℝ) ≠ 1 := by exact_mod_cast hq.ne'
    have hRpos : (0 : ℝ) < (M.countingFunc A : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have hlog : (Nat.card S : ℝ) ^ Real.logb (Nat.card S : ℝ) (M.countingFunc A : ℝ) =
        (M.countingFunc A : ℝ) :=
      Real.rpow_logb hqpos hq1 hRpos
    have hreal : (Nat.card S : ℝ) ^ #H.verts *
        (Nat.card S : ℝ) ^ (-((#H.verts : ℝ) -
          Real.logb (Nat.card S : ℝ) (M.countingFunc A : ℝ))) = (M.countingFunc A : ℝ) := by
      have hsub : -((#H.verts : ℝ) - Real.logb (Nat.card S : ℝ) (M.countingFunc A : ℝ)) =
          Real.logb (Nat.card S : ℝ) (M.countingFunc A : ℝ) - (#H.verts : ℝ) := by ring
      rw [hsub, Real.rpow_sub hqpos, Real.rpow_natCast, hlog, mul_div_cancel₀]
      exact pow_ne_zero _ hqpos.ne'
    have hcast : ((Nat.card S : ℝ) : ℂ) ^ (#H.verts : ℕ) *
        ((Nat.card S : ℝ) : ℂ) ^
          ((-((#H.verts : ℝ) - Real.logb (Nat.card S : ℝ) (M.countingFunc A : ℝ)) : ℝ) : ℂ) =
        ((M.countingFunc A : ℝ) : ℂ) := by
      rw [← Complex.ofReal_cpow hqpos.le, ← Complex.ofReal_pow, ← Complex.ofReal_mul, hreal]
    simpa only [Complex.ofReal_natCast, Complex.ofReal_neg, Complex.ofReal_sub] using hcast

/-- Definition 3.3 (`def:abstract_rankpoly`): The *rank generating function*
`Z̃(q, v; r) = ∑_{A ⊆ edges} q^{-r(A)} ∏_{e ∈ A} v_e`. -/
noncomputable def rankGenFunc {E : Type*} (q : ℂ) (v : E → ℂ) (edges : Finset E)
    (r : Finset E → WithTop ℝ) : ℂ :=
  ∑ A ∈ edges.powerset, rankPow q (r A) * ∏ e ∈ A, v e

/-- Definitional unfolding of `rankGenFunc`. -/
lemma rankGenFunc_def {E : Type*} (q : ℂ) (v : E → ℂ) (edges : Finset E)
    (r : Finset E → WithTop ℝ) :
    rankGenFunc q v edges r = ∑ A ∈ edges.powerset, rankPow q (r A) * ∏ e ∈ A, v e := by
  rfl

/-- Congruence of `rankGenFunc` under equal rank functions on subsets of `edges` and equal
weights on `edges`. -/
lemma rankGenFunc_congr {E : Type*} {q : ℂ} {v₁ v₂ : E → ℂ} {edges : Finset E}
    {r₁ r₂ : Finset E → WithTop ℝ} (hv : ∀ e ∈ edges, v₁ e = v₂ e)
    (hr : ∀ A ⊆ edges, r₁ A = r₂ A) :
    rankGenFunc q v₁ edges r₁ = rankGenFunc q v₂ edges r₂ := by
  rw [rankGenFunc_def, rankGenFunc_def]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hsub : A ⊆ edges := Finset.mem_powerset.mp hA
  rw [hr A hsub]
  congr 1
  exact Finset.prod_congr rfl fun e he ↦ hv e (hsub he)

end RankGenFunc

/-! ### 3. Example 3.2: Rank Function of the Delta Potts Model on a Simple Graph -/

section GraphPottsExample

private lemma graph_potts_component_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)
    (A : Finset (Sym2 V)) (hA : A ⊆ G.edgeFinset)
    (s : (MultisetHypergraph.ofMultiHypergraph (simpleGraphToMultiHypergraph G)).verts → ZMod q) :
    (∀ e ∈ A, ((deltaPottsFamily q).inducedLooplessModel
        (simpleGraphToMultiHypergraph G)).phi e s = 1) ↔
      ∀ u v : V, (G ⊓ SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).Adj u v →
        s ⟨u, Finset.mem_univ u⟩ = s ⟨v, Finset.mem_univ v⟩ := by
  let H := simpleGraphToMultiHypergraph G
  have hphi : ∀ e ∈ A,
      ((deltaPottsFamily q).inducedLooplessModel H).phi e s = 1 ↔
        ∀ x ∈ H.inc e, ∀ y ∈ H.inc e,
          s ⟨x, Finset.mem_univ x⟩ = s ⟨y, Finset.mem_univ y⟩ := fun e he ↦ by
    have heH : e ∈ H.edges := hA he
    have he' : e ∈ (MultisetHypergraph.ofMultiHypergraph H).edges := heH
    change ((deltaPottsFamily q).inducedModel
      (MultisetHypergraph.ofMultiHypergraph H)).phi e s = 1 ↔ _
    rw [InteractionFamily.inducedModel_phi_of_mem _ _ he' s, deltaPottsFamily_evalMultiset]
    have hmem : ∀ a : ZMod q,
        a ∈ (MultisetHypergraph.ofMultiHypergraph H).restrictState he' s ↔
          ∃ x ∈ H.inc e, s ⟨x, Finset.mem_univ x⟩ = a := fun a ↦ by
      simp only [MultisetHypergraph.restrictState_def, MultisetHypergraph.ofMultiHypergraph_inc,
        Multiset.mem_pmap, Finset.mem_val, H]
      exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h⟩⟩
    split_ifs with hp
    · refine ⟨fun _ x hx y hy ↦ hp _ ((hmem _).mpr ⟨x, hx, rfl⟩) _ ((hmem _).mpr ⟨y, hy, rfl⟩),
        fun _ ↦ rfl⟩
    · refine ⟨fun h0 ↦ absurd h0 zero_ne_one, fun hxy ↦ (hp fun a ha b hb ↦ ?_).elim⟩
      obtain ⟨x, hx, rfl⟩ := (hmem a).mp ha
      obtain ⟨y, hy, rfl⟩ := (hmem b).mp hb
      exact hxy x hx y hy
  constructor
  · intro h u v huv
    have hAdjG : G.Adj u v := huv.1
    have hMemA : s(u, v) ∈ A := huv.2.1
    have hInc : H.inc s(u, v) = {u, v} := by
      rw [simpleGraphToMultiHypergraph_inc_of_mem G (hA hMemA)]
      ext w
      simp [Sym2.mem_toFinset]
    have h1 := (hphi s(u, v) hMemA).mp (h s(u, v) hMemA)
    exact h1 u (by rw [hInc]; simp) v (by rw [hInc]; simp)
  · intro h e he
    refine (hphi e he).mpr fun x hx y hy ↦ ?_
    have heG : e ∈ G.edgeFinset := hA he
    rw [simpleGraphToMultiHypergraph_inc_of_mem G heG] at hx hy
    rcases eq_or_ne x y with rfl | hne
    · rfl
    · have hex : x ∈ e := Sym2.mem_toFinset.mp hx
      have hey : y ∈ e := Sym2.mem_toFinset.mp hy
      have he_eq : e = s(x, y) := (Sym2.mem_and_mem_iff hne).mp ⟨hex, hey⟩
      have hAdjG : G.Adj x y := by
        rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset, ← he_eq]
        exact heG
      have heA : s(x, y) ∈ A := he_eq ▸ he
      exact h x y ⟨hAdjG, heA, hne⟩

private lemma graph_potts_reach_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)
    (A : Finset (Sym2 V))
    (s : (MultisetHypergraph.ofMultiHypergraph (simpleGraphToMultiHypergraph G)).verts → ZMod q) :
    (∀ u v : V, (G ⊓ SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).Adj u v →
        s ⟨u, Finset.mem_univ u⟩ = s ⟨v, Finset.mem_univ v⟩) ↔
      ∀ u v : V, (G ⊓ SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).Reachable u v →
        s ⟨u, Finset.mem_univ u⟩ = s ⟨v, Finset.mem_univ v⟩ := by
  refine ⟨fun h u v huv ↦ ?_, fun h u v huv ↦ h u v huv.reachable⟩
  rcases huv with ⟨w⟩
  induction w with
  | nil => rfl
  | @cons u w v hadj _ ih => exact (h u w hadj).trans ih

/-- Example 3.2 (`ex:rankfunc_potts_graph`, counting part): For a finite simple graph `G` and
`A ⊆ G.edgeFinset`, the Delta Potts counting function equals `q ^ κ(G_A)`. -/
theorem deltaPotts_graph_countingFunc {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) [NeZero q]
    {A : Finset (Sym2 V)} (hA : A ⊆ G.edgeFinset) :
    ((deltaPottsFamily q).inducedLooplessModel
        (simpleGraphToMultiHypergraph G)).countingFunc A =
      q ^ Nat.card (G ⊓ SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent := by
  let H := simpleGraphToMultiHypergraph G
  let M := (deltaPottsFamily q).inducedLooplessModel H
  let GA := G ⊓ SimpleGraph.fromEdgeSet (A : Set (Sym2 V))
  have heH : A ⊆ (MultisetHypergraph.ofMultiHypergraph H).edges := hA
  rw [HypergraphicalModel.countingFunc_def]
  have h1 :
      {s : (MultisetHypergraph.ofMultiHypergraph H).verts → ZMod q //
          ∀ e ∈ A, e ∈ (MultisetHypergraph.ofMultiHypergraph H).edges → M.phi e s = 1} ≃
        (GA.ConnectedComponent → ZMod q) :=
    { toFun := fun ⟨s, hs⟩ c ↦ Quot.liftOn c (fun v ↦ s ⟨v, Finset.mem_univ v⟩)
        fun u v huv ↦ by
          have hs' : ∀ e ∈ A, M.phi e s = 1 := fun e he ↦ hs e he (heH he)
          rw [graph_potts_component_iff G q A hA s, graph_potts_reach_eq G q A s] at hs'
          exact hs' u v (SimpleGraph.ConnectedComponent.eq.mp (Quot.sound huv))
      invFun := fun f ↦
        ⟨fun v ↦ f (GA.connectedComponentMk v.1), fun e he _ ↦
          ((graph_potts_component_iff G q A hA _).mpr fun u v huv ↦
            congrArg f (SimpleGraph.ConnectedComponent.eq.mpr huv.reachable)) e he⟩
      left_inv := fun ⟨s, _⟩ ↦ by ext v; rfl
      right_inv := fun f ↦ by
        funext c
        induction c using SimpleGraph.ConnectedComponent.ind with
        | h v => rfl }
  rw [Nat.card_congr h1, Nat.card_fun, Nat.card_eq_fintype_card (α := ZMod q), ZMod.card]

/-- Example 3.2 (`ex:rankfunc_potts_graph`, rank function part): For `1 < q` and `A ⊆ G.edgeFinset`,
the rank function of `M(G; I^{q-Potts})` equals `|V| - κ(G_A)`, the graphical matroid rank. -/
theorem deltaPotts_graph_rankFunc {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) [NeZero q] (hq : 1 < q)
    {A : Finset (Sym2 V)} (hA : A ⊆ G.edgeFinset) :
    ((deltaPottsFamily q).inducedLooplessModel
        (simpleGraphToMultiHypergraph G)).rankFunc A =
      (((#(MultisetHypergraph.ofMultiHypergraph
          (simpleGraphToMultiHypergraph G)).verts : ℝ) -
        (Nat.card (G ⊓ SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent : ℝ) :
        ℝ) : WithTop ℝ) := by
  have hcardS : Nat.card (ZMod q) = q := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hqS : 1 < Nat.card (ZMod q) := by rw [hcardS]; exact hq
  have hcnt := deltaPotts_graph_countingFunc G q hA
  conv_rhs at hcnt => rw [← hcardS]
  exact HypergraphicalModel.rankFunc_eq_of_countingFunc_eq_pow _ hqS hcnt

end GraphPottsExample

/-! ### 4. Partition Function Rank Expansion and Evaluations (Props 3.4–3.6) -/

namespace HypergraphicalModel

section PartitionExpansions

variable {V E S : Type*} {H : MultisetHypergraph V E}

/-- Formal multivariate polynomial expansion in `v : E → ℂ`, equal to
`∑_{A ⊆ H.edges} R_M(A) ∏_{e ∈ A} v_e`. -/
noncomputable def evalRankPoly (M : HypergraphicalModel H S) (v : E → ℂ) : ℂ :=
  ∑ A ∈ H.edges.powerset, (M.countingFunc A : ℂ) * ∏ e ∈ A, v e

/-- Definitional unfolding of `evalRankPoly`. -/
lemma evalRankPoly_def (M : HypergraphicalModel H S) (v : E → ℂ) :
    M.evalRankPoly v = ∑ A ∈ H.edges.powerset, (M.countingFunc A : ℂ) * ∏ e ∈ A, v e := by
  rfl

/-- `M.evalRankPoly v` depends only on `v` restricted to `H.edges`. -/
lemma evalRankPoly_congr (M : HypergraphicalModel H S) {v₁ v₂ : E → ℂ}
    (hv : ∀ e ∈ H.edges, v₁ e = v₂ e) :
    M.evalRankPoly v₁ = M.evalRankPoly v₂ := by
  rw [evalRankPoly_def, evalRankPoly_def]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  congr 1
  exact Finset.prod_congr rfl fun e he ↦ hv e (Finset.mem_powerset.mp hA he)

private lemma prod_one_add_mul_ite {α : Type*} (T : Finset α) (f : α → ℂ)
    (P : α → Prop) [DecidablePred P] :
    ∏ e ∈ T, (1 + f e * if P e then 1 else 0) =
      ∑ A ∈ T.powerset, (if ∀ e ∈ A, P e then (1 : ℂ) else 0) * ∏ e ∈ A, f e := by
  classical
  have hrewrite :
      ∏ e ∈ T, (1 + f e * if P e then 1 else 0) =
        ∏ e ∈ T, (1 + if P e then f e else 0) := by
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    split_ifs <;> ring
  rw [hrewrite, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  by_cases hP : ∀ e ∈ A, P e
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hP).elim, one_mul]
    exact Finset.prod_congr rfl fun e he ↦ ite_eq_left_iff.mpr fun h ↦ (h (hP e he)).elim
  · rw [ite_eq_right_iff.mpr fun h ↦ (hP h).elim, zero_mul]
    push Not at hP
    obtain ⟨e, heA, heP⟩ := hP
    exact Finset.prod_eq_zero heA (ite_eq_right_iff.mpr fun h ↦ (heP h).elim)

/-- Proposition 3.4 (`prop:boolmodcountex`, counting form): For every boolean model `M`,
`Z(M; g) = ∑_{A ⊆ E} R_M(A) ∏_{e ∈ A} (exp(g_e) - 1)`. -/
theorem partitionFunction_eq_evalRankPoly [Finite S] (M : HypergraphicalModel H S)
    (hM : M.IsBoolean) (g : E → ℂ) :
    M.partitionFunction g = M.evalRankPoly (fun e ↦ Complex.exp (g e) - 1) := by
  classical
  let : Fintype S := Fintype.ofFinite S
  rw [partitionFunction_eq_sum, evalRankPoly_def]
  have hterm : ∀ s : H.verts → S,
      ∏ e ∈ H.edges, Complex.exp (g e * M.phi e s) =
        ∑ A ∈ H.edges.powerset,
          (if ∀ e ∈ A, M.phi e s = 1 then (1 : ℂ) else 0) *
            ∏ e ∈ A, (Complex.exp (g e) - 1) := fun s ↦ by
    have hprod : ∏ e ∈ H.edges, Complex.exp (g e * M.phi e s) =
        ∏ e ∈ H.edges, (1 + (Complex.exp (g e) - 1) * if M.phi e s = 1 then 1 else 0) := by
      refine Finset.prod_congr rfl fun e he ↦ ?_
      rcases (M.isBoolean_iff).mp hM e he s with h0 | h1
      · have hne : (0 : ℂ) ≠ 1 := zero_ne_one
        rw [h0, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
        simp
      · rw [h1, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
        simp
    rw [hprod]
    convert prod_one_add_mul_ite H.edges (fun e ↦ Complex.exp (g e) - 1) (fun e ↦ M.phi e s = 1)
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [← Finset.sum_mul]
  congr 1
  have hsub : A ⊆ H.edges := Finset.mem_powerset.mp hA
  rw [Finset.sum_boole, ← M.countingFunc_eq_card_filter hsub]

/-- Equivalence between `M.evalRankPoly v` and `|S|^|V| * rankGenFunc |S| v H.edges M.rankFunc`
when `1 < Nat.card S`. -/
lemma evalRankPoly_eq_rankGenFunc (M : HypergraphicalModel H S) (hq : 1 < Nat.card S) (v : E → ℂ) :
    M.evalRankPoly v =
      (Nat.card S : ℂ) ^ #H.verts * rankGenFunc (Nat.card S : ℂ) v H.edges M.rankFunc := by
  have : Finite S := Nat.finite_of_card_ne_zero (by omega)
  rw [evalRankPoly_def, rankGenFunc_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [← mul_assoc, card_pow_mul_rankPow_rankFunc M hq A]

/-- Proposition 3.4 (`prop:boolmodcountex`, rank generating function form): For a boolean model
`M` with `1 < |S|`, `Z(M; g) = q^{|V|} Z̃(q, (exp(g_e) - 1)_{e ∈ E}; r_M)`. -/
theorem partitionFunction_eq_rankGenFunc [Finite S] (M : HypergraphicalModel H S) (hM : M.IsBoolean)
    (hq : 1 < Nat.card S) (g : E → ℂ) :
    M.partitionFunction g =
      (Nat.card S : ℂ) ^ #H.verts *
        rankGenFunc (Nat.card S : ℂ) (fun e ↦ Complex.exp (g e) - 1) H.edges M.rankFunc := by
  rw [M.partitionFunction_eq_evalRankPoly hM g, M.evalRankPoly_eq_rankGenFunc hq]

private lemma countingFunc_eq_of_partitionFunction_eq {V V' E S S' : Type*}
    [Finite S] [Finite S'] {H : MultisetHypergraph V E} {H' : MultisetHypergraph V' E}
    (M : HypergraphicalModel H S) (M' : HypergraphicalModel H' S')
    (hM : M.IsBoolean) (hM' : M'.IsBoolean)
    (hE : H.edges = H'.edges)
    (hZ : ∀ g : E → ℂ,
      M.partitionFunction g =
        (Nat.card S : ℂ) ^ ((#H.verts : ℤ) - (#H'.verts : ℤ)) * M'.partitionFunction g) :
    ∀ B ⊆ H.edges,
      (M.countingFunc B : ℂ) =
        (Nat.card S : ℂ) ^ ((#H.verts : ℤ) - (#H'.verts : ℤ)) * (M'.countingFunc B : ℂ) := by
  classical
  have hsum_eq : ∀ B ⊆ H.edges,
      ∑ A ∈ B.powerset, (M.countingFunc A : ℂ) =
        (Nat.card S : ℂ) ^ ((#H.verts : ℤ) - (#H'.verts : ℤ)) *
          ∑ A ∈ B.powerset, (M'.countingFunc A : ℂ) := fun B hB ↦ by
    let gB : E → ℂ := fun e ↦ if e ∈ B then (Real.log 2 : ℂ) else 0
    have hexp : ∀ e : E, Complex.exp (gB e) - 1 = if e ∈ B then 1 else 0 := fun e ↦ by
      dsimp only [gB]
      split_ifs
      · rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
        norm_num
      · simp
    have hL : M.partitionFunction gB = ∑ A ∈ B.powerset, (M.countingFunc A : ℂ) := by
      rw [M.partitionFunction_eq_evalRankPoly hM gB, evalRankPoly_def]
      simp_rw [hexp]
      have hterm : ∀ A ∈ H.edges.powerset,
          (M.countingFunc A : ℂ) * ∏ e ∈ A, (if e ∈ B then (1 : ℂ) else 0) =
            if A ∈ B.powerset then (M.countingFunc A : ℂ) else 0 := fun A _ ↦ by
        by_cases hAB : A ⊆ B
        · rw [ite_eq_left (Finset.mem_powerset.mpr hAB)]
          have h1 : ∏ e ∈ A, (if e ∈ B then (1 : ℂ) else 0) = 1 :=
            Finset.prod_eq_one fun e he ↦ ite_eq_left_iff.mpr fun h ↦ (h (hAB he)).elim
          rw [h1, mul_one]
        · rw [ite_eq_right (fun h ↦ hAB (Finset.mem_powerset.mp h))]
          obtain ⟨e, heA, heB⟩ := Finset.not_subset.mp hAB
          have h0 : ∏ e ∈ A, (if e ∈ B then (1 : ℂ) else 0) = 0 :=
            Finset.prod_eq_zero heA (ite_eq_right_iff.mpr fun h ↦ (heB h).elim)
          rw [h0, mul_zero]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      congr 1
      ext A
      simp only [Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
      exact fun hAB ↦ hAB.trans hB
    have hR : M'.partitionFunction gB = ∑ A ∈ B.powerset, (M'.countingFunc A : ℂ) := by
      rw [M'.partitionFunction_eq_evalRankPoly hM' gB, evalRankPoly_def]
      simp_rw [hexp]
      have hterm : ∀ A ∈ H'.edges.powerset,
          (M'.countingFunc A : ℂ) * ∏ e ∈ A, (if e ∈ B then (1 : ℂ) else 0) =
            if A ∈ B.powerset then (M'.countingFunc A : ℂ) else 0 := fun A _ ↦ by
        by_cases hAB : A ⊆ B
        · rw [ite_eq_left (Finset.mem_powerset.mpr hAB)]
          have h1 : ∏ e ∈ A, (if e ∈ B then (1 : ℂ) else 0) = 1 :=
            Finset.prod_eq_one fun e he ↦ ite_eq_left_iff.mpr fun h ↦ (h (hAB he)).elim
          rw [h1, mul_one]
        · rw [ite_eq_right (fun h ↦ hAB (Finset.mem_powerset.mp h))]
          obtain ⟨e, heA, heB⟩ := Finset.not_subset.mp hAB
          have h0 : ∏ e ∈ A, (if e ∈ B then (1 : ℂ) else 0) = 0 :=
            Finset.prod_eq_zero heA (ite_eq_right_iff.mpr fun h ↦ (heB h).elim)
          rw [h0, mul_zero]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      congr 1
      ext A
      simp only [Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
      exact fun hAB ↦ hAB.trans (hE ▸ hB)
    have hZ_B := hZ gB
    rwa [hL, hR] at hZ_B
  intro B
  induction B using Finset.strongInduction with
  | H B ih =>
    intro hB
    have htot := hsum_eq B hB
    rw [← Finset.add_sum_erase B.powerset _ (Finset.mem_powerset.mpr le_rfl),
      ← Finset.add_sum_erase B.powerset _ (Finset.mem_powerset.mpr le_rfl),
      mul_add, Finset.mul_sum] at htot
    have hprev :
        ∑ A ∈ B.powerset.erase B, (M.countingFunc A : ℂ) =
          ∑ A ∈ B.powerset.erase B,
            (Nat.card S : ℂ) ^ ((#H.verts : ℤ) - (#H'.verts : ℤ)) * (M'.countingFunc A : ℂ) := by
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      have hne : A ≠ B := (Finset.mem_erase.mp hA).1
      have hAB : A ⊆ B := Finset.mem_powerset.mp (Finset.mem_erase.mp hA).2
      have hssub : A ⊂ B := lt_of_le_of_ne hAB hne
      exact ih A hssub (hAB.trans hB)
    rw [hprev] at htot
    exact add_right_cancel htot

/-- Corollary 3.5 (`cor:rank_determines_partition`): Two boolean models over a common edge set and
common spin-set cardinality `q = |S| = |S'| > 1` satisfy `Z(M; g) = q^{|V| - |V'|} Z(M'; g)` for
all `g : E → ℂ` if and only if `r_M(A) = r_{M'}(A)` for every `A ⊆ E`. -/
theorem rankFunc_eq_iff_partitionFunction_eq {V V' E S S' : Type*} [Finite S] [Finite S']
    {H : MultisetHypergraph V E} {H' : MultisetHypergraph V' E}
    (M : HypergraphicalModel H S) (M' : HypergraphicalModel H' S')
    (hM : M.IsBoolean) (hM' : M'.IsBoolean)
    (hE : H.edges = H'.edges) (hq : Nat.card S = Nat.card S') (hq1 : 1 < Nat.card S) :
    (∀ g : E → ℂ,
      M.partitionFunction g =
        (Nat.card S : ℂ) ^ ((#H.verts : ℤ) - (#H'.verts : ℤ)) * M'.partitionFunction g) ↔
      ∀ A ⊆ H.edges, M.rankFunc A = M'.rankFunc A := by
  have hq0 : (Nat.card S : ℂ) ≠ 0 := by exact_mod_cast (lt_trans zero_lt_one hq1).ne'
  constructor
  · intro hZ A hA
    have hC := countingFunc_eq_of_partitionFunction_eq M M' hM hM' hE hZ A hA
    have hq_pos : (0 : ℝ) < (Nat.card S : ℝ) := by exact_mod_cast lt_trans zero_lt_one hq1
    have hq_ne1 : (Nat.card S : ℝ) ≠ 1 := by exact_mod_cast hq1.ne'
    have hC_real : (M.countingFunc A : ℝ) =
        (Nat.card S : ℝ) ^ ((#H.verts : ℤ) - (#H'.verts : ℤ)) * (M'.countingFunc A : ℝ) := by
      have hcast : ((M.countingFunc A : ℝ) : ℂ) =
          (((Nat.card S : ℝ) ^ ((#H.verts : ℤ) - (#H'.verts : ℤ)) *
            (M'.countingFunc A : ℝ) : ℝ) : ℂ) := by
        simpa [Complex.ofReal_zpow] using hC
      exact Complex.ofReal_injective hcast
    have hzp_pos : (0 : ℝ) < (Nat.card S : ℝ) ^ ((#H.verts : ℤ) - (#H'.verts : ℤ)) :=
      zpow_pos hq_pos _
    by_cases h0 : M'.countingFunc A = 0
    · have hM0 : M.countingFunc A = 0 := by
        have h0r : (M.countingFunc A : ℝ) = 0 := by rw [hC_real, h0]; simp
        exact_mod_cast h0r
      rw [(M.rankFunc_eq_top_iff A).mpr hM0, (M'.rankFunc_eq_top_iff A).mpr h0]
    · have hM'pos : (0 : ℝ) < (M'.countingFunc A : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      have hMpos : (0 : ℝ) < (M.countingFunc A : ℝ) := by
        rw [hC_real]; exact mul_pos hzp_pos hM'pos
      have hMne : M.countingFunc A ≠ 0 := Nat.ne_of_gt (Nat.cast_pos.mp hMpos)
      rw [M.rankFunc_def, M'.rankFunc_def,
        ite_eq_right_iff.mpr fun h ↦ (hMne h).elim,
        ite_eq_right_iff.mpr fun h ↦ (h0 h).elim, ← hq]
      congr 1
      rw [hC_real, Real.logb_mul hzp_pos.ne' hM'pos.ne', ← Real.rpow_intCast,
        Real.logb_rpow hq_pos hq_ne1]
      push_cast
      ring
  · intro hr g
    have hq1' : 1 < Nat.card S' := hq ▸ hq1
    rw [M.partitionFunction_eq_rankGenFunc hM hq1 g, M'.partitionFunction_eq_rankGenFunc hM' hq1' g]
    have hrg : rankGenFunc (Nat.card S : ℂ) (fun e ↦ Complex.exp (g e) - 1) H.edges M.rankFunc =
        rankGenFunc (Nat.card S' : ℂ) (fun e ↦ Complex.exp (g e) - 1) H'.edges M'.rankFunc := by
      rw [← hq, ← hE]
      exact rankGenFunc_congr (fun _ _ ↦ rfl) hr
    rw [hrg, ← mul_assoc, ← hq]
    congr 1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hq0]
    congr 1
    omega

/-- Theorem 3.6(i) (`theo:counteval`, polynomial form at `v_e = 1`): Evaluating `evalRankPoly` at
`v ≡ 1` yields `∑_{A ⊆ H.edges} R_M(A)`. -/
theorem evalRankPoly_one (M : HypergraphicalModel H S) :
    M.evalRankPoly (fun _ ↦ 1) = ∑ A ∈ H.edges.powerset, (M.countingFunc A : ℂ) := by
  simp [evalRankPoly_def]

/-- Theorem 3.6(i) (`theo:counteval`, partition function form at `g_e = log 2`):
`Z(M; fun _ ↦ log 2) = ∑_{A ⊆ H.edges} R_M(A)` for any boolean model `M`. -/
theorem partitionFunction_log_two [Finite S] (M : HypergraphicalModel H S) (hM : M.IsBoolean) :
    M.partitionFunction (fun _ ↦ (Real.log 2 : ℂ)) =
      ∑ A ∈ H.edges.powerset, (M.countingFunc A : ℂ) := by
  rw [M.partitionFunction_eq_evalRankPoly hM]
  have hexp : (fun _ : E ↦ Complex.exp (Real.log 2 : ℂ) - 1) = fun _ ↦ (1 : ℂ) := by
    funext _
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    norm_num
  rw [hexp, M.evalRankPoly_one]

/-- Theorem 3.6(ii) (`theo:counteval`, evaluation at `v_e = -1`):
`evalRankPoly (fun _ ↦ -1)` counts configurations `s` with `M.phi e s = 0` for all `e ∈ H.edges`. -/
theorem evalRankPoly_neg_one [Finite S] (M : HypergraphicalModel H S) (hM : M.IsBoolean) :
    M.evalRankPoly (fun _ ↦ -1) =
      (Nat.card {s : H.verts → S // ∀ e ∈ H.edges, M.phi e s = 0} : ℂ) := by
  classical
  let : Fintype S := Fintype.ofFinite S
  rw [evalRankPoly_def]
  have hterm : ∀ A ∈ H.edges.powerset,
      (M.countingFunc A : ℂ) * ∏ _e ∈ A, (-1 : ℂ) =
        ∑ s : H.verts → S,
          (if ∀ e ∈ A, M.phi e s = 1 then (1 : ℂ) else 0) * ∏ _e ∈ A, (-1 : ℂ) := fun A hA ↦ by
    have hsub : A ⊆ H.edges := Finset.mem_powerset.mp hA
    rw [M.countingFunc_eq_card_filter hsub, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hinner : ∀ s : H.verts → S,
      (∑ A ∈ H.edges.powerset,
          (if ∀ e ∈ A, M.phi e s = 1 then (1 : ℂ) else 0) * ∏ _e ∈ A, (-1 : ℂ)) =
        if ∀ e ∈ H.edges, M.phi e s = 0 then (1 : ℂ) else 0 := fun s ↦ by
    have hprod :
        ∑ A ∈ H.edges.powerset,
            (if ∀ e ∈ A, M.phi e s = 1 then (1 : ℂ) else 0) * ∏ _e ∈ A, (-1 : ℂ) =
          ∏ e ∈ H.edges, (1 + (-1 : ℂ) * if M.phi e s = 1 then 1 else 0) := by
      convert (prod_one_add_mul_ite H.edges (fun _ ↦ (-1 : ℂ))
        (fun e ↦ M.phi e s = 1)).symm
    rw [hprod]
    by_cases hall : ∀ e ∈ H.edges, M.phi e s = 0
    · rw [ite_eq_left hall]
      refine Finset.prod_eq_one fun e he ↦ ?_
      have hne : M.phi e s ≠ 1 := by rw [hall e he]; exact zero_ne_one
      rw [ite_eq_right hne]
      norm_num
    · rw [ite_eq_right hall]
      push Not at hall
      obtain ⟨e, heH, hne0⟩ := hall
      have he1 : M.phi e s = 1 := ((M.isBoolean_iff).mp hM e heH s).resolve_left hne0
      refine Finset.prod_eq_zero heH ?_
      rw [ite_eq_left he1]
      norm_num
  simp_rw [hinner]
  rw [Finset.sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]

end PartitionExpansions

end HypergraphicalModel

/-! ### 5. Set Function Deletion–Contraction Recurrence (Definition 3.7 & Theorem 3.8) -/

section AbstractDelCon

variable {E : Type*}

/-- Definition 3.7 (Set Function Deletion): `(r \ e)(A) = r(A)` for `A ⊆ E \ {e}`. -/
def rankDelete (r : Finset E → WithTop ℝ) (_e : E) : Finset E → WithTop ℝ := r

/-- Unfolding of `rankDelete`. -/
@[simp] lemma rankDelete_apply (r : Finset E → WithTop ℝ) (e : E) (A : Finset E) :
    rankDelete r e A = r A := by rfl

/-- Definition 3.7 (Set Function Contraction): `(r / e)(A) = r(A ∪ {e})` for `A ⊆ E \ {e}`. -/
def rankContract [DecidableEq E] (r : Finset E → WithTop ℝ) (e : E) : Finset E → WithTop ℝ :=
  fun A ↦ r (insert e A)

/-- Unfolding of `rankContract`. -/
@[simp] lemma rankContract_apply [DecidableEq E] (r : Finset E → WithTop ℝ) (e : E)
    (A : Finset E) :
    rankContract r e A = r (insert e A) := by rfl

/-- Theorem 3.8 (`theo:rankdelcon`): The rank generating function satisfies the deletion–contraction
recurrence `Z̃(q, v; r) = Z̃(q, v'; r \ e) + v_e Z̃(q, v'; r / e)` for every `e ∈ edges`. -/
theorem rankGenFunc_delcon [DecidableEq E] (q : ℂ) (v : E → ℂ) (edges : Finset E)
    (r : Finset E → WithTop ℝ) {e : E} (he : e ∈ edges) :
    rankGenFunc q v edges r =
      rankGenFunc q v (edges.erase e) (rankDelete r e) +
        v e * rankGenFunc q v (edges.erase e) (rankContract r e) := by
  rw [rankGenFunc_def, rankGenFunc_def, rankGenFunc_def]
  let P0 := edges.powerset.filter fun A ↦ e ∉ A
  let P1 := edges.powerset.filter fun A ↦ e ∈ A
  have hdisj : Disjoint P0 P1 := by
    rw [Finset.disjoint_left]
    intro A hA0 hA1
    exact (Finset.mem_filter.mp hA0).2 (Finset.mem_filter.mp hA1).2
  have hunion : P0 ∪ P1 = edges.powerset := by
    ext A
    simp only [P0, P1, Finset.mem_union, Finset.mem_filter]
    tauto
  rw [← hunion, Finset.sum_union hdisj]
  congr 1
  · have hP0 : P0 = (edges.erase e).powerset := by
      ext A
      simp only [P0, Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
    rw [hP0]
    refine Finset.sum_congr rfl fun A _ ↦ by simp
  · rw [Finset.mul_sum]
    refine Finset.sum_bij (fun A _ ↦ A.erase e) ?_ ?_ ?_ ?_
    · intro A hA
      have hA_sub : A ⊆ edges := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
      rw [Finset.mem_powerset]
      exact Finset.erase_subset_erase e hA_sub
    · intro A₁ hA₁ A₂ hA₂ heq
      have h1 : e ∈ A₁ := (Finset.mem_filter.mp hA₁).2
      have h2 : e ∈ A₂ := (Finset.mem_filter.mp hA₂).2
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
    · intro B hB
      have hB_sub : B ⊆ edges.erase e := Finset.mem_powerset.mp hB
      have heB : e ∉ B := fun h ↦ Finset.notMem_erase e edges (hB_sub h)
      refine ⟨insert e B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
        Finset.mem_insert_self e B⟩, Finset.erase_insert heB⟩
      exact Finset.insert_subset_iff.mpr ⟨he, hB_sub.trans (Finset.erase_subset e edges)⟩
    · intro A hA
      have heA : e ∈ A := (Finset.mem_filter.mp hA).2
      rw [rankContract_apply, Finset.insert_erase heA,
        ← Finset.mul_prod_erase A v heA]
      ring

end AbstractDelCon

end Papers.arxiv_2608_14628
