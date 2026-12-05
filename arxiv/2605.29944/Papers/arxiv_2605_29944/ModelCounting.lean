module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis de Colnet, Floris Geerts, Rihan Hai,
   Alfons Laarman, Joon Hyung Lee, Guillermo A. Pérez, "Quadratic Sums-of-Powers for
   Fixed-Parameter Tractable Quantum-Circuit Simulation", arXiv:2605.29944,
   https://arxiv.org/abs/2605.29944. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29944.FourierDP
public import Papers.arxiv_2605_29944.Separation
public import CslibFrontier.Logics.Propositional.CNF

import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Weighted Model Counting Encoding and Incidence-Graph Width Bounds (Section 6.3)

This module formalizes Section 6.3 (`sec:feynmandd`) of arXiv:2605.29944, connecting quadratic
sums-of-powers to weighted model counting (WMC), proving the variable-to-incidence treewidth
transfer (Lemma 5, `lem:variable-to-incidence`), establishing the linear rank-width blow-up on
complete-graph encodings (`rw(K_n) = 1` vs. `rw(I(F_{K_n})) ≥ n / 6`), and recording concrete
unconditional joint-hypothesis non-vacuity witnesses for the main theorems.

## Main definitions

* `TseitinVar G`: variables `V ⊕ G.edgeSet` (original SOP variables plus one sign variable `s_e`
  per edge `e ∈ E(G)`).
* `edgeTseitinClauses G e`, `sopToCNF G`: the 3-clause Tseitin CNF encoding
  `s_e ↔ (x_u ∧ x_v)` for every edge `e = {u, v}` on `Cslib.Logic.PL.CNF`.
* `tseitinWeight I σ`, `sopWeightedModelCount I`: literal-product complex weights reproducing the
  SOP sum `∑_x ω_r^{f(x)}` as a weighted model count over `sopToCNF I.graph`.
* `IncidenceVertex G`, `incidenceGraph G`: the bipartite variable-clause incidence graph `I(F_G)`
  of `sopToCNF G`.

## Main results

* `sopToCNF_eval_iff`, `sopWeightedModelCount_eq_sopSum`, `amplitude_eq_sopWeightedModelCount`:
  exact equivalence between quadratic SOP / circuit amplitudes and weighted model counting on
  `sopToCNF`.
* `varOccursInClause_iff_mem_clause`: 1-to-1 correspondence between adjacency in `incidenceGraph G`
  and variable occurrence in `edgeTseitinClauses G e`.
* `treewidth_incidenceGraph_le` (Lemma 5, `lem:variable-to-incidence`):
  `tw(I(F_G)) ≤ max (tw(G), 3)` for every finite simple graph `G`.
* `treewidth_incidenceGraph_sopVariableGraph_le_contractionComplexity`: combined Markov–Shi bound
  `tw(I(F_{G_C})) ≤ max (cc(N_C), 3)` via Lemma 1 and Lemma 5.
* `rankwidth_completeGraph_eq_one`, `rankwidth_incidenceGraph_completeGraph_ge`: for `n ≥ 2`,
  `rw(K_n) = 1`, whereas `n / 6 ≤ rw(I(F_{K_n}))` grows linearly in `n`.
* `runningExample_joint_witness`, `separatingCircuit_and_completeGraph_witness`: concrete
  unconditional joint-hypothesis non-vacuity witnesses instantiating the main theorems on
  non-degenerate circuits and graphs.
-/

public section

namespace Papers.arxiv_2605_29944

open scoped Matrix

/-! ### 1. Tseitin WMC Encoding of Quadratic Sums-of-Powers (Section 6.3) -/

section WmcEncoding

/-- Variables of the Tseitin WMC formula `F_G`: original SOP variables `V` together with one
auxiliary sign variable `s_e` for each edge `e ∈ E(G)`. -/
abbrev TseitinVar {V : Type*} (G : SimpleGraph V) : Type _ := V ⊕ G.edgeSet

/-- The three Tseitin clauses constraining `s_e ↔ (x_u ∧ x_v)` for edge `e = {u, v}`
(`¬s_e ∨ x_u`, `¬s_e ∨ x_v`, `s_e ∨ ¬x_u ∨ ¬x_v`). -/
noncomputable def edgeTseitinClauses {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) :
    Cslib.Logic.PL.CNF (TseitinVar G) :=
  let p := e.1.out
  [ [(.inr e, false), (.inl p.1, true)],
    [(.inr e, false), (.inl p.2, true)],
    [(.inr e, true), (.inl p.1, false), (.inl p.2, false)] ]

/-- Satisfaction of the three clauses for `e` is equivalent to `s_e = (x_u && x_v)`. -/
theorem edgeTseitinClauses_eval_iff {V : Type*} (G : SimpleGraph V) (e : G.edgeSet)
    (σ : TseitinVar G → Bool) :
    (edgeTseitinClauses G e).eval σ = true ↔
      σ (.inr e) = (σ (.inl e.1.out.1) && σ (.inl e.1.out.2)) := by
  simp only [edgeTseitinClauses, Cslib.Logic.PL.CNF.eval_cons, Cslib.Logic.PL.CNF.eval_nil,
    Cslib.Logic.PL.Clause.eval_cons, Cslib.Logic.PL.Clause.eval_nil,
    Cslib.Logic.PL.Literal.eval_mk]
  cases σ (.inr e) <;> cases σ (.inl e.1.out.1) <;> cases σ (.inl e.1.out.2) <;> decide

/-- The full Tseitin CNF formula `F_G` over `Cslib.Logic.PL.CNF (TseitinVar G)` encoding all edge
sign variables of a finite simple graph `G` (Section 6.3). -/
noncomputable def sopToCNF {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Cslib.Logic.PL.CNF (TseitinVar G) := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  exact (Finset.univ : Finset G.edgeSet).toList.flatMap (edgeTseitinClauses G)

/-- A Boolean assignment `σ` satisfies `sopToCNF G` iff every sign variable `s_e` equals the
conjunction of its two edge endpoints. -/
theorem sopToCNF_eval_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (σ : TseitinVar G → Bool) :
    (sopToCNF G).eval σ = true ↔
      ∀ e : G.edgeSet, σ (.inr e) = (σ (.inl e.1.out.1) && σ (.inl e.1.out.2)) := by
  classical
  unfold sopToCNF
  rw [Cslib.Logic.PL.CNF.eval_flatMap_eq_true_iff]
  constructor
  · intro h e
    exact (edgeTseitinClauses_eval_iff G e σ).mp
      (h e (Finset.mem_toList.mpr (@Finset.mem_univ _ (Fintype.ofFinite _) e)))
  · intro h e _
    exact (edgeTseitinClauses_eval_iff G e σ).mpr (h e)

/-- Literal-product complex weight of an assignment `σ : TseitinVar I.graph → Bool`:
* global constant phase `ω_r^c`,
* unary variable weights `x_v = true ↦ ω_r^{b_v}`, `x_v = false ↦ 1`,
* sign-variable weights `s_e = true ↦ -1`, `s_e = false ↦ 1`. -/
noncomputable def tseitinWeight {V : Type*} [Fintype V] {r : ℕ} (I : QuadraticSop V r)
    (σ : TseitinVar I.graph → Bool) : ℂ := by
  classical
  let _ : NeZero r := I.neZero_modulus
  let _ : Fintype I.graph.edgeSet := Fintype.ofFinite _
  exact ZMod.stdAddChar I.constTerm *
    (∏ v : V, if σ (.inl v) then ZMod.stdAddChar (I.linearCoeff v) else 1) *
    (∏ e : I.graph.edgeSet, if σ (.inr e) then (-1 : ℂ) else 1)

/-- Weighted model count `∑_{σ ⊨ F_G} w(σ)` of the Tseitin CNF formula `sopToCNF I.graph`. -/
noncomputable def sopWeightedModelCount {V : Type*} [Fintype V] {r : ℕ}
    (I : QuadraticSop V r) : ℂ := by
  classical
  let _ : Fintype (TseitinVar I.graph → Bool) := Fintype.ofFinite _
  exact ∑ σ ∈ Finset.univ.filter (fun σ : TseitinVar I.graph → Bool ↦
    (sopToCNF I.graph).eval σ = true), tseitinWeight I σ

/-- **Section 6.3 WMC equivalence**: the weighted model count of `sopToCNF I.graph` under
`tseitinWeight I` equals the exact unnormalized SOP sum `I.sopSum`. -/
theorem sopWeightedModelCount_eq_sopSum {V : Type*} [Fintype V] {r : ℕ} (I : QuadraticSop V r) :
    let _ : NeZero r := I.neZero_modulus
    sopWeightedModelCount I = I.sopSum := by
  classical
  dsimp only
  let _ : NeZero r := I.neZero_modulus
  let _ : Fintype I.graph.edgeSet := Fintype.ofFinite _
  let _ : Fintype (TseitinVar I.graph → Bool) := Fintype.ofFinite _
  let _ : DecidableRel I.graph.Adj := Classical.decRel _
  unfold sopWeightedModelCount
  rw [I.sopSum_eq_sum]
  let extA : (V → Bool) → (TseitinVar I.graph → Bool) :=
    fun x ↦ Sum.elim x fun e ↦ x e.1.out.1 && x e.1.out.2
  refine (Finset.sum_bij (fun x _ ↦ extA x) ?_ ?_ ?_ ?_).symm
  · intro x _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sopToCNF_eval_iff]
    intro e; rfl
  · intro x₁ _ x₂ _ heq
    funext v
    exact congrFun heq (.inl v)
  · intro σ hσ
    have hsat := (sopToCNF_eval_iff I.graph σ).mp (Finset.mem_filter.mp hσ).2
    refine ⟨fun v ↦ σ (.inl v), Finset.mem_univ _, ?_⟩
    funext w
    rcases w with v | e
    · rfl
    · exact (hsat e).symm
  · intro x _
    have hchar_sum : ∀ (s : Finset V) (f : V → ZMod r),
        ZMod.stdAddChar (∑ v ∈ s, f v) = ∏ v ∈ s, ZMod.stdAddChar (f v) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s' ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]
    rw [I.phasePoly_eq, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, hchar_sum]
    unfold tseitinWeight
    have hprod1 : (∏ v : V, ZMod.stdAddChar (if x v = true then I.linearCoeff v else 0)) =
        ∏ v : V, if extA x (.inl v) = true then ZMod.stdAddChar (I.linearCoeff v) else 1 := by
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      change ZMod.stdAddChar (if x v = true then I.linearCoeff v else 0) =
        if x v = true then ZMod.stdAddChar (I.linearCoeff v) else 1
      by_cases hxv : x v = true <;> simp [hxv]
    have hprod2 :
        ZMod.stdAddChar (I.edgeCoeff *
          ((I.graph.edgeFinset.filter fun e ↦ Sym2.lift ⟨fun u v ↦ x u && x v,
            fun _ _ ↦ Bool.and_comm _ _⟩ e).card : ZMod r)) =
        ∏ e : I.graph.edgeSet, if extA x (.inr e) = true then (-1 : ℂ) else 1 := by
      have hcard_eq :
          (I.graph.edgeFinset.filter fun e ↦ Sym2.lift ⟨fun u v ↦ x u && x v,
            fun _ _ ↦ Bool.and_comm _ _⟩ e).card =
          (Finset.univ.filter fun e : I.graph.edgeSet ↦ x e.1.out.1 && x e.1.out.2).card := by
        refine Finset.card_bij
          (fun e he ↦ ⟨e, I.graph.mem_edgeFinset.mp (Finset.mem_filter.mp he).1⟩) ?_ ?_ ?_
        · intro e he
          have hlift := (Finset.mem_filter.mp he).2
          have hout : s(e.out.1, e.out.2) = e := Quot.out_eq e
          rw [← hout] at hlift
          simpa using hlift
        · intro e₁ _ e₂ _ h
          exact congrArg Subtype.val h
        · intro e he
          have hlift : (x e.1.out.1 && x e.1.out.2) = true := (Finset.mem_filter.mp he).2
          refine ⟨e.1, Finset.mem_filter.mpr ⟨I.graph.mem_edgeFinset.mpr e.2, ?_⟩, rfl⟩
          have hout : s(e.1.out.1, e.1.out.2) = e.1 := Quot.out_eq e.1
          rw [← hout]
          simpa using hlift
      have hprod_eq :
          (∏ e : I.graph.edgeSet, if extA x (.inr e) = true then (-1 : ℂ) else 1) =
          ∏ e : I.graph.edgeSet, if (x e.1.out.1 && x e.1.out.2) = true then (-1 : ℂ) else 1 := by
        refine Finset.prod_congr rfl fun e _ ↦ ?_
        rfl
      rw [hprod_eq, hcard_eq, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
        show I.edgeCoeff *
          (((Finset.univ.filter fun e : I.graph.edgeSet ↦
            x e.1.out.1 && x e.1.out.2).card : ℕ) : ZMod r) =
          ((Finset.univ.filter fun e : I.graph.edgeSet ↦
            x e.1.out.1 && x e.1.out.2).card) • I.edgeCoeff by rw [nsmul_eq_mul, mul_comm],
        AddChar.map_nsmul_eq_pow, I.stdAddChar_edgeCoeff]
    dsimp only
    refine congrArg₂ (· * ·) (congrArg (ZMod.stdAddChar I.constTerm * ·) hprod1) ?_
    refine Eq.trans ?_ hprod2
    congr 1; congr 1; congr 1; congr 1
    ext e
    simp

/-- **Section 6.3 circuit amplitude via weighted model counting**: for any boundary-compatible
input-output pair `(y, z)`, `⟨z | C | y⟩ = R⁻¹ · WMC(F_{G_C})`. -/
theorem amplitude_eq_sopWeightedModelCount {r n : ℕ} [NeZero r] (hr_even : Even r)
    (C : HDiagCZCircuit r n) (y z : Fin n → Bool) (hcomp : BoundaryCompatible C y z) :
    HDiagCZCircuit.amplitude C y z =
      C.normFactor⁻¹ * sopWeightedModelCount (pinnedSop (NeZero.pos r) hr_even C y z) := by
  rw [amplitude_eq_pinnedSop_sopValue (NeZero.pos r) hr_even C y z hcomp, QuadraticSop.sopValue_eq,
    pinnedSop_normFactor, sopWeightedModelCount_eq_sopSum]

end WmcEncoding

/-! ### 2. Incidence Graph `I(F_G)` and Lemma 5 (`lem:variable-to-incidence`) -/

section IncidenceTreewidth

/-- Vertices of the bipartite variable-clause incidence graph `I(F_G)`: variables `TseitinVar G`
on the left, and the 3 clauses `(e, j)` (`j : Fin 3`) per edge `e ∈ E(G)` on the right. -/
abbrev IncidenceVertex {V : Type*} (G : SimpleGraph V) : Type _ :=
  TseitinVar G ⊕ (G.edgeSet × Fin 3)

/-- Predicate stating that variable `w` occurs in clause `j : Fin 3` of `edgeTseitinClauses G e`. -/
def varOccursInClause {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) (j : Fin 3)
    (w : TseitinVar G) : Prop :=
  match j with
  | 0 => w = .inr e ∨ w = .inl e.1.out.1
  | 1 => w = .inr e ∨ w = .inl e.1.out.2
  | 2 => w = .inr e ∨ w = .inl e.1.out.1 ∨ w = .inl e.1.out.2

/-- `varOccursInClause e j w` holds iff `w` literally appears in clause `j` of
`edgeTseitinClauses G e`. -/
theorem varOccursInClause_iff_mem_clause {V : Type*} {G : SimpleGraph V} (e : G.edgeSet)
    (j : Fin 3) (w : TseitinVar G) :
    varOccursInClause e j w ↔
      ∃ b : Bool, (w, b) ∈ (edgeTseitinClauses G e)[j.val]'(by simp [edgeTseitinClauses]) := by
  fin_cases j
  · simp [varOccursInClause, edgeTseitinClauses]
  · simp [varOccursInClause, edgeTseitinClauses]
  · simp only [varOccursInClause, edgeTseitinClauses,
      List.getElem_cons_succ, List.getElem_cons_zero, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq, exists_or, exists_eq_right]

/-- The bipartite variable-clause incidence graph `I(F_G)` of the Tseitin formula `sopToCNF G`
(Section 6.3). -/
noncomputable def incidenceGraph {V : Type*} (G : SimpleGraph V) :
    SimpleGraph (IncidenceVertex G) where
  Adj x y :=
    match x, y with
    | .inl w, .inr ⟨e, j⟩ => varOccursInClause e j w
    | .inr ⟨e, j⟩, .inl w => varOccursInClause e j w
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

/-- Adjacency characterization for `incidenceGraph G`. -/
theorem incidenceGraph_adj_inl_inr {V : Type*} {G : SimpleGraph V}
    (w : TseitinVar G) (e : G.edgeSet) (j : Fin 3) :
    (incidenceGraph G).Adj (.inl w) (.inr (e, j)) ↔ varOccursInClause e j w := Iff.rfl

/-- A vertex `v` having at most one neighbor inside a cycle's support cannot lie on the cycle. -/
private theorem not_mem_support_of_isCycle_of_unique_neighbor {α : Type*} {G : SimpleGraph α}
    {u v w : α} {p : G.Walk u u} (hp : p.IsCycle)
    (huniq : ∀ z ∈ p.support, G.Adj v z → z = w) :
    v ∉ p.support := by
  classical
  intro hv
  have hq : (p.rotate v hv).IsCycle := (SimpleGraph.Walk.isCycle_rotate hv).mpr hp
  have hlen : 3 ≤ (p.rotate v hv).length := hq.three_le_length
  cases hqr : p.rotate v hv with
  | nil => rw [hqr] at hlen; simp at hlen
  | @cons _ b _ hvb rest =>
    have hb_mem : b ∈ p.support := by
      have hb_q : b ∈ (p.rotate v hv).support := by rw [hqr]; simp
      exact (SimpleGraph.Walk.mem_support_rotate_iff p v hv).mp hb_q
    have hbw : b = w := huniq b hb_mem hvb
    have hnodup : (SimpleGraph.Walk.cons hvb rest).edges.Nodup := hqr ▸ hq.edges_nodup
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
    cases hr : rest.reverse with
    | nil =>
      have h0 : rest.length = 0 := by
        simpa [SimpleGraph.Walk.length_reverse] using congrArg SimpleGraph.Walk.length hr
      rw [hqr, SimpleGraph.Walk.length_cons, h0] at hlen
      omega
    | @cons _ c _ hvc r' =>
      have hc_mem : c ∈ p.support := by
        have hc_r : c ∈ rest.reverse.support := by rw [hr]; simp
        have hc_rest : c ∈ rest.support := by
          simpa [SimpleGraph.Walk.support_reverse] using hc_r
        have hc_q : c ∈ (p.rotate v hv).support := by rw [hqr]; simp [hc_rest]
        exact (SimpleGraph.Walk.mem_support_rotate_iff p v hv).mp hc_q
      have hcw : c = w := huniq c hc_mem hvc
      have hmem : s(v, c) ∈ rest.edges := by
        rw [← List.mem_reverse, ← SimpleGraph.Walk.edges_reverse, hr, SimpleGraph.Walk.edges_cons]
        exact List.mem_cons_self
      rw [hcw, ← hbw] at hmem
      exact hnodup.1 hmem

/-- Lift a walk in an extended graph whose support lies entirely in the left summand `Sum.inl`. -/
private def liftInlWalk {α β : Type*} {T : SimpleGraph α} {T' : SimpleGraph (α ⊕ β)}
    (hrel : ∀ a₁ a₂ : α, T'.Adj (.inl a₁) (.inl a₂) → T.Adj a₁ a₂) :
    ∀ {u v : α ⊕ β} (p : T'.Walk u v) (a b : α),
      u = .inl a → v = .inl b → (∀ z ∈ p.support, ∃ x : α, z = .inl x) → T.Walk a b
  | _, _, .nil, a, b, hu, hv, _ => by
    have hab : a = b := Sum.inl.inj (hu.symm.trans hv)
    subst hab
    exact .nil
  | _, _, .cons (v := .inl c) hadj rest, a, b, hu, hv, hsupp =>
    .cons (hrel a c (hu ▸ hadj))
      (liftInlWalk hrel rest c b rfl hv fun w hw ↦ hsupp w (by simp [hw]))
  | _, _, .cons (v := .inr y) _ _, _, _, _, _, hsupp =>
    False.elim (by rcases hsupp (.inr y) (by simp) with ⟨_, h⟩; cases h)

private theorem liftInlWalk_support {α β : Type*} {T : SimpleGraph α} {T' : SimpleGraph (α ⊕ β)}
    (hrel : ∀ a₁ a₂ : α, T'.Adj (.inl a₁) (.inl a₂) → T.Adj a₁ a₂) :
    ∀ {u v : α ⊕ β} (p : T'.Walk u v) (a b : α) (hu : u = .inl a) (hv : v = .inl b)
      (hsupp : ∀ z ∈ p.support, ∃ x : α, z = .inl x),
      (liftInlWalk hrel p a b hu hv hsupp).support.map Sum.inl = p.support
  | _, _, .nil, a, b, hu, hv, _ => by
    have hab : a = b := Sum.inl.inj (hu.symm.trans hv)
    subst hab; subst hu; rfl
  | _, _, .cons (v := .inl c) hadj rest, a, b, hu, hv, hsupp => by
    subst hu
    simp only [liftInlWalk, SimpleGraph.Walk.support_cons, List.map_cons]
    exact congrArg (List.cons _) (liftInlWalk_support hrel rest c b rfl hv _)
  | _, _, .cons (v := .inr y) _ _, _, _, _, _, hsupp => by
    exfalso; rcases hsupp (.inr y) (by simp) with ⟨_, h⟩; cases h

private theorem liftInlWalk_edges {α β : Type*} {T : SimpleGraph α} {T' : SimpleGraph (α ⊕ β)}
    (hrel : ∀ a₁ a₂ : α, T'.Adj (.inl a₁) (.inl a₂) → T.Adj a₁ a₂) :
    ∀ {u v : α ⊕ β} (p : T'.Walk u v) (a b : α) (hu : u = .inl a) (hv : v = .inl b)
      (hsupp : ∀ z ∈ p.support, ∃ x : α, z = .inl x),
      (liftInlWalk hrel p a b hu hv hsupp).edges.map (Sym2.map Sum.inl) = p.edges
  | _, _, .nil, a, b, hu, hv, _ => by
    have hab : a = b := Sum.inl.inj (hu.symm.trans hv)
    subst hab; subst hu; rfl
  | _, _, .cons (v := .inl c) hadj rest, a, b, hu, hv, hsupp => by
    subst hu
    simp only [liftInlWalk, SimpleGraph.Walk.edges_cons, List.map_cons]
    exact congrArg (List.cons _) (liftInlWalk_edges hrel rest c b rfl hv _)
  | _, _, .cons (v := .inr y) _ _, _, _, _, _, hsupp => by
    exfalso; rcases hsupp (.inr y) (by simp) with ⟨_, h⟩; cases h

/-- **Lemma 5 (`lem:variable-to-incidence`)**: the incidence graph `I(F_G)` of the Tseitin WMC
encoding of any finite simple graph `G` has treewidth at most `max (tw(G), 3)`. -/
theorem treewidth_incidenceGraph_le {V : Type*} [Finite V] (G : SimpleGraph V) :
    (incidenceGraph G).treewidth ≤ max G.treewidth 3 := by
  classical
  let k := G.treewidth
  obtain ⟨m, T, X, hTD⟩ :=
    SimpleGraph.hasTreewidthLe_iff.mp (SimpleGraph.hasTreewidthLe_treewidth G)
  have hT_tree : T.IsTree := hTD.1.isTree
  -- For each edge `e`, pick a bag `bagOf e : Fin m` containing both endpoints of `e`.
  have hex_bag : ∀ e : G.edgeSet, ∃ i : Fin m, e.1.out.1 ∈ X i ∧ e.1.out.2 ∈ X i := by
    intro e
    have hadj : G.Adj e.1.out.1 e.1.out.2 := by
      have hm := e.2
      rw [← Quot.out_eq e.1] at hm
      exact hm
    exact hTD.1.exists_bag_of_adj hadj
  let bagOf : G.edgeSet → Fin m := fun e ↦ (hex_bag e).choose
  have hbagOf_spec : ∀ e : G.edgeSet, e.1.out.1 ∈ X (bagOf e) ∧ e.1.out.2 ∈ X (bagOf e) :=
    fun e ↦ (hex_bag e).choose_spec
  -- Extended tree index `ExtIdx = Fin m ⊕ (G.edgeSet ⊕ (G.edgeSet × Fin 3))`.
  let ExtIdx := Fin m ⊕ (G.edgeSet ⊕ (G.edgeSet × Fin 3))
  let _ : Finite ExtIdx := inferInstance
  let T' : SimpleGraph ExtIdx :=
    { Adj := fun x y ↦
        match x, y with
        | .inl i, .inl j => T.Adj i j
        | .inl i, .inr (.inl e) => i = bagOf e
        | .inr (.inl e), .inl i => i = bagOf e
        | .inr (.inl e), .inr (.inr (e', _)) => e = e'
        | .inr (.inr (e', _)), .inr (.inl e) => e = e'
        | _, _ => False
      symm := ⟨fun x y h ↦ by
        rcases x with i | (e | ⟨e, j⟩) <;> rcases y with i' | (e' | ⟨e', j'⟩)
        · exact h.symm
        · exact h
        · exact h
        · exact h
        · exact h
        · exact h
        · exact h
        · exact h
        · exact h⟩
      loopless := ⟨fun x h ↦ by
        rcases x with i | (e | ⟨e, j⟩)
        · exact T.loopless.irrefl i h
        · exact h
        · exact h⟩ }
  -- 1. `T'` is a tree (connected and acyclic).
  have hT'_conn : T'.Connected := by
    have hne : Nonempty (Fin m) := hT_tree.connected.nonempty
    have hreach_inl : ∀ i j : Fin m, T'.Reachable (.inl i) (.inl j) := by
      intro i j
      obtain ⟨w⟩ := hT_tree.connected i j
      exact ⟨w.map ⟨Sum.inl, fun h ↦ h⟩⟩
    have hto_inl : ∀ x : ExtIdx, ∃ i : Fin m, T'.Reachable x (.inl i) := by
      rintro (i | e | ⟨e, j⟩)
      · exact ⟨i, SimpleGraph.Reachable.refl _⟩
      · exact ⟨bagOf e, (show T'.Adj (.inr (.inl e)) (.inl (bagOf e)) from rfl).reachable⟩
      · refine ⟨bagOf e, ?_⟩
        have h1 : T'.Adj (.inr (.inr (e, j))) (.inr (.inl e)) := rfl
        have h2 : T'.Adj (.inr (.inl e)) (.inl (bagOf e)) := rfl
        exact h1.reachable.trans h2.reachable
    refine { preconnected := fun x y ↦ ?_, nonempty := ⟨.inl hne.some⟩ }
    obtain ⟨ix, hx⟩ := hto_inl x
    obtain ⟨iy, hy⟩ := hto_inl y
    exact hx.trans ((hreach_inl ix iy).trans hy.symm)
  have hT'_acyc : T'.IsAcyclic := by
    intro u p hp
    have hno_clause : ∀ (e : G.edgeSet) (j : Fin 3), .inr (.inr (e, j)) ∉ p.support := by
      intro e j
      refine not_mem_support_of_isCycle_of_unique_neighbor hp (w := .inr (.inl e)) ?_
      rintro (i | e' | ⟨e', j'⟩) _ hadj
      · exact False.elim hadj
      · exact congrArg (fun x ↦ Sum.inr (Sum.inl x)) hadj.symm
      · exact False.elim hadj
    have hno_edge : ∀ (e : G.edgeSet), .inr (.inl e) ∉ p.support := by
      intro e
      refine not_mem_support_of_isCycle_of_unique_neighbor hp (w := .inl (bagOf e)) ?_
      rintro (i | e' | ⟨e', j'⟩) hmem hadj
      · exact congrArg Sum.inl hadj
      · exact False.elim hadj
      · exact (hno_clause e' j' hmem).elim
    have hsupp_inl : ∀ z ∈ p.support, ∃ i : Fin m, z = .inl i := by
      rintro (i | e | ⟨e, j⟩) hmem
      · exact ⟨i, rfl⟩
      · exact (hno_edge e hmem).elim
      · exact (hno_clause e j hmem).elim
    rcases u with i | e | ⟨e, j⟩
    · let q : T.Walk i i := liftInlWalk (fun _ _ h ↦ h) p i i rfl rfl hsupp_inl
      have hq_edges_map : q.edges.map (Sym2.map Sum.inl) = p.edges :=
        liftInlWalk_edges (fun _ _ h ↦ h) p i i rfl rfl hsupp_inl
      have hq_supp_map : q.support.map Sum.inl = p.support :=
        liftInlWalk_support (fun _ _ h ↦ h) p i i rfl rfl hsupp_inl
      have hq_edges : q.edges.Nodup := by
        have h1 := hp.edges_nodup
        rw [← hq_edges_map] at h1
        exact List.Nodup.of_map _ h1
      have hq_ne : q ≠ .nil := by
        intro hnil
        have hlen := congrArg List.length hq_edges_map
        rw [hnil] at hlen
        simp only [SimpleGraph.Walk.edges_nil, List.map_nil, List.length_nil,
          SimpleGraph.Walk.length_edges] at hlen
        have h3 := hp.three_le_length
        omega
      have hq_supp : q.support.tail.Nodup := by
        have h1 := hp.support_nodup
        rw [← hq_supp_map, ← List.map_tail] at h1
        exact List.Nodup.of_map _ h1
      have hq_cyc : q.IsCycle :=
        (SimpleGraph.Walk.isCycle_def q).mpr ⟨⟨hq_edges⟩, hq_ne, hq_supp⟩
      exact hT_tree.isAcyclic q hq_cyc
    · exact hno_edge e (SimpleGraph.Walk.start_mem_support p)
    · exact hno_clause e j (SimpleGraph.Walk.start_mem_support p)
  have hT'_tree : T'.IsTree := ⟨hT'_conn, hT'_acyc⟩
  -- 2. Bags `Y : ExtIdx → Set (IncidenceVertex G)`.
  let Y : ExtIdx → Set (IncidenceVertex G)
    | .inl i => (fun v ↦ .inl (.inl v)) '' X i
    | .inr (.inl e) => {.inl (.inl e.1.out.1), .inl (.inl e.1.out.2), .inl (.inr e)}
    | .inr (.inr (e, 0)) => {.inl (.inl e.1.out.1), .inl (.inr e), .inr (e, 0)}
    | .inr (.inr (e, 1)) => {.inl (.inl e.1.out.2), .inl (.inr e), .inr (e, 1)}
    | .inr (.inr (e, 2)) =>
        {.inl (.inl e.1.out.1), .inl (.inl e.1.out.2), .inl (.inr e), .inr (e, 2)}
  -- 3. Verify `IsTreeDecompositionOfWidthLe`.
  have hTD' : (incidenceGraph G).IsTreeDecompositionOfWidthLe T' Y (max k 3) := by
    rw [SimpleGraph.isTreeDecompositionOfWidthLe_iff, SimpleGraph.isTreeDecomposition_iff]
    refine ⟨⟨hT'_tree, ?_, ?_, ?_⟩, ?_⟩
    · -- Vertex cover
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      rcases x with (v | e) | ⟨e, j⟩
      · obtain ⟨i, hi⟩ := hTD.1.exists_mem_of_vertex v
        exact ⟨.inl i, ⟨v, hi, rfl⟩⟩
      · exact ⟨.inr (.inl e), by simp [Y]⟩
      · refine ⟨.inr (.inr (e, j)), ?_⟩
        fin_cases j <;> simp [Y]
    · -- Edge cover
      intro x y hadj
      rcases x with w | ⟨e, j⟩ <;> rcases y with w' | ⟨e', j'⟩
      · exact False.elim hadj
      · refine ⟨.inr (.inr (e', j')), ?_, ?_⟩
        · fin_cases j' <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hadj ⊢
          · rcases hadj with rfl | rfl <;> simp [Y]
          · rcases hadj with rfl | rfl <;> simp [Y]
          · rcases hadj with rfl | rfl | rfl <;> simp [Y]
        · fin_cases j' <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> simp [Y]
      · refine ⟨.inr (.inr (e, j)), ?_, ?_⟩
        · fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> simp [Y]
        · have hadj' : varOccursInClause e j w' := hadj
          fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hadj' ⊢
          · rcases hadj' with rfl | rfl <;> simp [Y]
          · rcases hadj' with rfl | rfl <;> simp [Y]
          · rcases hadj' with rfl | rfl | rfl <;> simp [Y]
      · exact False.elim hadj
    · -- Fiber preconnectedness
      rintro ((v | e) | ⟨e, j⟩)
      · -- Original variable `.inl (.inl v)`: every fiber node reaches some `.inl i` (`v ∈ X i`).
        have hreach_inl_fib : ∀ t, (ht : (.inl (.inl v) : IncidenceVertex G) ∈ Y t) →
            ∃ i : Fin m, ∃ hi : (.inl (.inl v) : IncidenceVertex G) ∈ Y (.inl i),
              (T'.induce {s | .inl (.inl v) ∈ Y s}).Reachable ⟨t, ht⟩ ⟨.inl i, hi⟩ := by
          rintro (i | e' | ⟨e', j'⟩) ht
          · exact ⟨i, ht, SimpleGraph.Reachable.refl _⟩
          · have hv_end : v = e'.1.out.1 ∨ v = e'.1.out.2 := by
              simp only [Y, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq,
                reduceCtorEq, or_false] at ht
              exact ht
            have hv_bag : v ∈ X (bagOf e') :=
              hv_end.elim (fun h ↦ h ▸ (hbagOf_spec e').1) (fun h ↦ h ▸ (hbagOf_spec e').2)
            have hmem_bag : (.inl (.inl v) : IncidenceVertex G) ∈ Y (.inl (bagOf e')) :=
              ⟨v, hv_bag, rfl⟩
            refine ⟨bagOf e', hmem_bag, ?_⟩
            exact (show (T'.induce {s | .inl (.inl v) ∈ Y s}).Adj
              ⟨.inr (.inl e'), ht⟩ ⟨.inl (bagOf e'), hmem_bag⟩ from rfl).reachable
          · have hv_end : v = e'.1.out.1 ∨ v = e'.1.out.2 := by
              fin_cases j' <;>
                simp only [Y, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq,
                  reduceCtorEq, or_false] at ht
              · exact Or.inl ht
              · exact Or.inr ht
              · exact ht
            have hmem_e : (.inl (.inl v) : IncidenceVertex G) ∈ Y (.inr (.inl e')) := by
              rcases hv_end with rfl | rfl <;> simp [Y]
            have hv_bag : v ∈ X (bagOf e') :=
              hv_end.elim (fun h ↦ h ▸ (hbagOf_spec e').1) (fun h ↦ h ▸ (hbagOf_spec e').2)
            have hmem_bag : (.inl (.inl v) : IncidenceVertex G) ∈ Y (.inl (bagOf e')) :=
              ⟨v, hv_bag, rfl⟩
            refine ⟨bagOf e', hmem_bag, ?_⟩
            have h1 : (T'.induce {s | .inl (.inl v) ∈ Y s}).Adj
                ⟨.inr (.inr (e', j')), ht⟩ ⟨.inr (.inl e'), hmem_e⟩ := rfl
            have h2 : (T'.induce {s | .inl (.inl v) ∈ Y s}).Adj
                ⟨.inr (.inl e'), hmem_e⟩ ⟨.inl (bagOf e'), hmem_bag⟩ := rfl
            exact h1.reachable.trans h2.reachable
        rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
        obtain ⟨i₁, hi₁, h1⟩ := hreach_inl_fib t₁ ht₁
        obtain ⟨i₂, hi₂, h2⟩ := hreach_inl_fib t₂ ht₂
        have hv₁ : v ∈ X i₁ := by
          rcases hi₁ with ⟨v', hv', heq⟩
          exact Sum.inl.inj (Sum.inl.inj heq) ▸ hv'
        have hv₂ : v ∈ X i₂ := by
          rcases hi₂ with ⟨v', hv', heq⟩
          exact Sum.inl.inj (Sum.inl.inj heq) ▸ hv'
        obtain ⟨w⟩ := hTD.1.preconnected_fiber v ⟨i₁, hv₁⟩ ⟨i₂, hv₂⟩
        let φ : T.induce {i | v ∈ X i} →g T'.induce {s | .inl (.inl v) ∈ Y s} :=
          ⟨fun z ↦ ⟨.inl z.1, ⟨v, z.2, rfl⟩⟩, fun h ↦ h⟩
        have hmid : (T'.induce {s | .inl (.inl v) ∈ Y s}).Reachable
            ⟨.inl i₁, hi₁⟩ ⟨.inl i₂, hi₂⟩ := ⟨w.map φ⟩
        exact h1.trans (hmid.trans h2.symm)
      · -- Sign variable `.inl (.inr e)`: star centered at `.inr (.inl e)`.
        have hcenter : (.inl (.inr e) : IncidenceVertex G) ∈ Y (.inr (.inl e)) := by simp [Y]
        have hto_center : ∀ t, (ht : (.inl (.inr e) : IncidenceVertex G) ∈ Y t) →
            (T'.induce {s | .inl (.inr e) ∈ Y s}).Reachable ⟨t, ht⟩ ⟨.inr (.inl e), hcenter⟩ := by
          rintro (i | e' | ⟨e', j'⟩) ht
          · rcases ht with ⟨_, _, h⟩; cases h
          · have heq : e = e' := by
              simp only [Y, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq,
                Sum.inr.injEq, reduceCtorEq, false_or] at ht
              exact ht
            subst heq
            exact SimpleGraph.Reachable.refl _
          · have heq : e = e' := by
              fin_cases j' <;>
                simp only [Y, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq,
                  Sum.inr.injEq, reduceCtorEq, false_or, or_false] at ht <;> exact ht
            subst heq
            exact (show (T'.induce {s | .inl (.inr e) ∈ Y s}).Adj
              ⟨.inr (.inr (e, j')), ht⟩ ⟨.inr (.inl e), hcenter⟩ from rfl).reachable
        rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
        exact (hto_center t₁ ht₁).trans (hto_center t₂ ht₂).symm
      · -- Clause vertex `.inr (e, j)`: singleton fiber `{.inr (.inr (e, j))}`.
        have huniq : ∀ t, (.inr (e, j) : IncidenceVertex G) ∈ Y t → t = .inr (.inr (e, j)) := by
          rintro (i | e' | ⟨e', j'⟩) ht
          · rcases ht with ⟨_, _, h⟩; cases h
          · simp [Y] at ht
          · fin_cases j' <;>
              simp only [Y, Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq,
                Sum.inr.injEq, false_or] at ht <;>
              exact congrArg (fun p ↦ Sum.inr (Sum.inr p)) ht.symm
        rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
        have h1 := huniq t₁ ht₁
        have h2 := huniq t₂ ht₂
        have heq : (⟨t₁, ht₁⟩ : {s | .inr (e, j) ∈ Y s}) = ⟨t₂, ht₂⟩ :=
          Subtype.ext (h1.trans h2.symm)
        rw [heq]
    · -- Bag sizes `≤ max k 3 + 1`
      rintro (i | e | ⟨e, j⟩)
      · refine ⟨Set.toFinite _, ?_⟩
        have hle := (hTD.2 i).2
        have hcard : (Y (.inl i)).ncard ≤ (X i).ncard := Set.ncard_image_le (hTD.2 i).1
        omega
      · refine ⟨Set.toFinite _, ?_⟩
        have h3 : ({(.inl (.inl e.1.out.1) : IncidenceVertex G), .inl (.inl e.1.out.2),
            .inl (.inr e)} : Set (IncidenceVertex G)).ncard ≤ 3 := by
          calc _ ≤ ({(.inl (.inl e.1.out.2) : IncidenceVertex G), .inl (.inr e)} :
                Set (IncidenceVertex G)).ncard + 1 := Set.ncard_insert_le _ _
            _ ≤ ({(.inl (.inr e) : IncidenceVertex G)} : Set _).ncard + 1 + 1 :=
                Nat.add_le_add_right (Set.ncard_insert_le _ _) 1
            _ = 3 := by simp
        exact h3.trans (by omega)
      · refine ⟨Set.toFinite _, ?_⟩
        fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · have h3 : (Y (.inr (.inr (e, 0)))).ncard ≤ 3 := by
            dsimp only [Y]
            calc _ ≤ ({(.inl (.inr e) : IncidenceVertex G), .inr (e, 0)} : Set _).ncard + 1 :=
                  Set.ncard_insert_le _ _
              _ ≤ ({(.inr (e, 0) : IncidenceVertex G)} : Set _).ncard + 1 + 1 :=
                  Nat.add_le_add_right (Set.ncard_insert_le _ _) 1
              _ = 3 := by simp
          omega
        · have h3 : (Y (.inr (.inr (e, 1)))).ncard ≤ 3 := by
            dsimp only [Y]
            calc _ ≤ ({(.inl (.inr e) : IncidenceVertex G), .inr (e, 1)} : Set _).ncard + 1 :=
                  Set.ncard_insert_le _ _
              _ ≤ ({(.inr (e, 1) : IncidenceVertex G)} : Set _).ncard + 1 + 1 :=
                  Nat.add_le_add_right (Set.ncard_insert_le _ _) 1
              _ = 3 := by simp
          omega
        · have h4 : (Y (.inr (.inr (e, 2)))).ncard ≤ 4 := by
            dsimp only [Y]
            calc _ ≤ ({(.inl (.inl e.1.out.2) : IncidenceVertex G), .inl (.inr e),
                  .inr (e, 2)} : Set _).ncard + 1 := Set.ncard_insert_le _ _
              _ ≤ ({(.inl (.inr e) : IncidenceVertex G), .inr (e, 2)} : Set _).ncard + 1 + 1 :=
                  Nat.add_le_add_right (Set.ncard_insert_le _ _) 1
              _ ≤ ({(.inr (e, 2) : IncidenceVertex G)} : Set _).ncard + 1 + 1 + 1 :=
                  Nat.add_le_add_right (Nat.add_le_add_right (Set.ncard_insert_le _ _) 1) 1
              _ = 4 := by simp
          omega
  exact SimpleGraph.treewidth_le_iff.mpr (SimpleGraph.HasTreewidthLe.of_finite hTD')

/-- **Section 6.3 Markov–Shi treewidth bound for WMC**: combining Lemma 1 (`tw(G_C) ≤ cc(N_C)`)
and Lemma 5 (`tw(I(F_{G_C})) ≤ max (tw(G_C), 3)`) gives `tw(I(F_{G_C})) ≤ max (cc(N_C), 3)`. -/
theorem treewidth_incidenceGraph_sopVariableGraph_le_contractionComplexity {r n : ℕ}
    (C : HDiagCZCircuit r n) :
    (incidenceGraph (sopVariableGraph C)).treewidth ≤ max (contractionComplexity C) 3 :=
  (treewidth_incidenceGraph_le (sopVariableGraph C)).trans
    (max_le_max_right 3 (treewidth_sopVariableGraph_le_contractionComplexity C))

end IncidenceTreewidth

/-! ### 3. Section 6.3 Rank-Width Blow-Up on Complete-Graph Encodings -/

section CompleteGraphRankwidthGap

/-- An induced matching of size `q` crossing the cut `(S, Sᶜ)` forces `q ≤ G.cutRank S`. -/
private theorem cutRank_ge_of_induced_matching {V : Type*} [Finite V] (G : SimpleGraph V)
    (S : Set V) {q : ℕ} (f : Fin q → S) (g : Fin q → (Sᶜ : Set V))
    (hmatch : ∀ i j : Fin q, G.Adj (f i).1 (g j).1 ↔ i = j) :
    q ≤ G.cutRank S := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [SimpleGraph.cutRank_def, SimpleGraph.cutRankOver_eq_matrix_rank,
    Matrix.rank_eq_finrank_span_cols]
  let cols : Fin q → (S → ZMod 2) := fun j ↦ (G.cutMatrix (ZMod 2) S).col (g j)
  have hli : LinearIndependent (ZMod 2) cols := by
    rw [Fintype.linearIndependent_iff]
    intro c hsum i
    have hval := congrFun hsum (f i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, cols,
      Matrix.col_apply, SimpleGraph.cutMatrix_apply] at hval
    have hterm : ∀ j : Fin q,
        c j * (if G.Adj (f i).1 (g j).1 then (1 : ZMod 2) else 0) = if j = i then c i else 0 := by
      intro j
      by_cases hji : j = i
      · subst hji
        have hadj : G.Adj (f j).1 (g j).1 := (hmatch j j).mpr rfl
        simp [hadj]
      · have hnot : ¬ G.Adj (f i).1 (g j).1 := fun h ↦ hji ((hmatch i j).mp h).symm
        simp [hnot, hji]
    simp_rw [hterm] at hval
    simpa using hval
  have hsub : Submodule.span (ZMod 2) (Set.range cols) ≤
      Submodule.span (ZMod 2) (Set.range (G.cutMatrix (ZMod 2) S).col) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨g j, rfl⟩
  have hcard : q = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range cols)) := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  rw [hcard]
  exact Submodule.finrank_mono hsub

/-- **Section 6.3 baseline**: for `n ≥ 2`, the complete graph `K_n` has rank-width `1`. -/
theorem rankwidth_completeGraph_eq_one {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.completeGraph (Fin n)).rankwidth = 1 :=
  SimpleGraph.rankwidth_completeGraph_of_two_le hn

/-- **Section 6.3 rank-width blow-up**: although `rw(K_n) = 1` for `n ≥ 2`, the incidence graph
`I(F_{K_n})` of its Tseitin WMC encoding has rank-width at least `n / 6` (`Ω(n)`). -/
theorem rankwidth_incidenceGraph_completeGraph_ge (n : ℕ) :
    n / 6 ≤ (incidenceGraph (SimpleGraph.completeGraph (Fin n))).rankwidth := by
  classical
  by_cases hn6 : n < 6
  · have h0 : n / 6 = 0 := Nat.div_eq_of_lt hn6
    omega
  have hn : 6 ≤ n := by omega
  let Kn := SimpleGraph.completeGraph (Fin n)
  let G := incidenceGraph Kn
  let k := G.rankwidth
  have hle := SimpleGraph.hasRankwidthLe_iff.mp (SimpleGraph.hasRankwidthLe_rankwidth G)
  rcases hle with hsub | ⟨m, T, lam, hL, hcut⟩
  · exfalso
    have h01 : (.inl (.inl ⟨0, by omega⟩) : IncidenceVertex Kn) =
        .inl (.inl ⟨1, by omega⟩) := Subsingleton.elim _ _
    have : (0 : ℕ) = 1 := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj h01))
    omega
  have hT_sub : T.IsSubcubicTree := hL.1
  have hT_tree : T.IsTree := hT_sub.2.1
  have hlam_inj : Function.Injective lam := hL.2.1
  have hlam_leaf : ∀ v : IncidenceVertex Kn, (T.neighborSet (lam v)).ncard ≤ 1 := hL.2.2
  -- Weight of a directed tree edge `(s, t)`: number of original variables `a : Fin n` mapped into
  -- `T.treeEdgeSide s t`.
  let w : Fin m → Fin m → ℕ := fun s t ↦
    (Finset.univ.filter fun a : Fin n ↦ lam (.inl (.inl a)) ∈ T.treeEdgeSide s t).card
  have hw_sum : ∀ {s t : Fin m}, T.Adj s t → w s t + w t s = n := by
    intro s t hadj
    have hcompl : T.treeEdgeSide t s = (T.treeEdgeSide s t)ᶜ :=
      (hT_tree.compl_treeEdgeSide hadj).symm
    have hcard :
        (Finset.univ.filter fun a : Fin n ↦ lam (.inl (.inl a)) ∈ T.treeEdgeSide s t).card +
        (Finset.univ.filter fun a : Fin n ↦ lam (.inl (.inl a)) ∉ T.treeEdgeSide s t).card = n := by
      simpa using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n)))
        (p := fun a ↦ lam (.inl (.inl a)) ∈ T.treeEdgeSide s t)
    dsimp only [w]
    rw [hcompl]
    simpa only [Set.mem_compl_iff] using hcard
  -- Existence of an edge `(s, t)` with `n / 3 ≤ w s t` and `n / 3 ≤ w t s`.
  let E : Finset (Fin m × Fin m) :=
    Finset.univ.filter fun p ↦ T.Adj p.1 p.2 ∧ n / 3 ≤ w p.1 p.2
  have hE_ne : E.Nonempty := by
    let u0 := lam (.inl (.inl ⟨0, by omega⟩))
    let u1 := lam (.inl (.inl ⟨1, by omega⟩))
    have hu_ne : u0 ≠ u1 := fun h ↦ by
      have h01 := hlam_inj h
      have : (0 : ℕ) = 1 := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj h01))
      omega
    obtain ⟨p⟩ := hT_tree.connected u0 u1
    clear_value u0 u1
    cases p with
    | nil => exact (hu_ne rfl).elim
    | @cons _ v _ huv _ =>
      have hsum := hw_sum huv
      by_cases h1 : n / 3 ≤ w u0 v
      · exact ⟨(u0, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, h1⟩⟩
      · exact ⟨(v, u0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm, by dsimp only; omega⟩⟩
  obtain ⟨⟨s, t⟩, hst_mem, hst_min⟩ :=
    Finset.exists_min_image E (fun p ↦ (T.treeEdgeSide p.1 p.2).ncard) hE_ne
  have hst_adj : T.Adj s t := (Finset.mem_filter.mp hst_mem).2.1
  have hw_st : n / 3 ≤ w s t := (Finset.mem_filter.mp hst_mem).2.2
  have hw_ts : n / 3 ≤ w t s := by
    by_contra hlt
    have hnot_s : ∀ a : Fin n, lam (.inl (.inl a)) ≠ s := by
      intro a ha
      have hdeg := hlam_leaf (.inl (.inl a))
      rw [ha] at hdeg
      have ht_mem : t ∈ T.neighborSet s := hst_adj
      have hempty : T.neighborSet s \ {t} = ∅ := by
        by_contra hne
        obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.mpr hne
        have hsub : ({t, u} : Set (Fin m)) ⊆ T.neighborSet s := by
          intro z hz
          rcases hz with rfl | rfl
          · exact ht_mem
          · exact hu.1
        have h2 : 2 ≤ (T.neighborSet s).ncard := by
          have hpair : ({t, u} : Set (Fin m)).ncard = 2 := Set.ncard_pair (Ne.symm hu.2)
          rw [← hpair]
          exact Set.ncard_le_ncard hsub (Set.toFinite _)
        omega
      have hside := hT_tree.treeEdgeSide_eq_singleton_union_biUnion hst_adj
      rw [hempty, Set.biUnion_empty, Set.union_empty] at hside
      have hle1 : w s t ≤ 1 := by
        dsimp only [w]
        refine (Finset.card_le_card (t := {a}) fun b hb ↦ ?_).trans (by rw [Finset.card_singleton])
        have hmem : lam (.inl (.inl b)) ∈ T.treeEdgeSide s t := (Finset.mem_filter.mp hb).2
        rw [hside, Set.mem_singleton_iff] at hmem
        have : b = a := Sum.inl.inj (Sum.inl.inj (hlam_inj (hmem.trans ha.symm)))
        simp [this]
      omega
    -- Every `a` counted in `w s t` belongs to `T.treeEdgeSide u s` for some `u ∈ N(s) \ {t}`.
    let Nrest : Finset (Fin m) := (T.neighborSet s \ {t}).toFinset
    have hNrest_le : Nrest.card ≤ 2 := by
      have hdeg3 : (T.neighborSet s).ncard ≤ 3 := hT_sub.2.2 s
      have ht_mem : t ∈ T.neighborSet s := hst_adj
      have hdiff : (T.neighborSet s \ {t}).ncard + 1 = (T.neighborSet s).ncard := by
        rw [Set.ncard_sdiff_singleton_of_mem ht_mem]
        have hpos : 0 < (T.neighborSet s).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨t, ht_mem⟩
        omega
      have hnc : Nrest.card = (T.neighborSet s \ {t}).ncard := by
        rw [← Set.ncard_coe_finset]; simp [Nrest]
      omega
    have hsub_u : ∀ u ∈ Nrest, w u s ≤ n / 3 - 1 := by
      intro u hu
      have hu' : u ∈ T.neighborSet s \ {t} := Set.mem_toFinset.mp hu
      have hus_adj : T.Adj u s := hu'.1.symm
      have hut : u ≠ t := hu'.2
      have hss : T.treeEdgeSide u s ⊂ T.treeEdgeSide s t :=
        hT_tree.treeEdgeSide_ssubset_of_adj hus_adj hut
      have hlt_nc : (T.treeEdgeSide u s).ncard < (T.treeEdgeSide s t).ncard :=
        Set.ncard_lt_ncard hss (Set.toFinite _)
      have hnotE : (u, s) ∉ E := fun hmemE ↦
        Nat.not_lt_of_ge (hst_min (u, s) hmemE) hlt_nc
      have hlt_w : ¬ (n / 3 ≤ w u s) := fun hge ↦
        hnotE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hus_adj, hge⟩)
      omega
    have hw_bound : w s t ≤ ∑ u ∈ Nrest, w u s := by
      dsimp only [w]
      have hsub : (Finset.univ.filter fun a : Fin n ↦ lam (.inl (.inl a)) ∈ T.treeEdgeSide s t) ⊆
          Nrest.biUnion fun u ↦
            Finset.univ.filter fun a : Fin n ↦ lam (.inl (.inl a)) ∈ T.treeEdgeSide u s := by
        intro a ha
        have hmem := (Finset.mem_filter.mp ha).2
        rw [hT_tree.treeEdgeSide_eq_singleton_union_biUnion hst_adj] at hmem
        rcases hmem with hs_eq | hbi
        · exact (hnot_s a hs_eq).elim
        · rcases Set.mem_iUnion₂.mp hbi with ⟨u, hu, hua⟩
          exact Finset.mem_biUnion.mpr ⟨u, Set.mem_toFinset.mpr hu,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hua⟩⟩
      exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hsum_le : ∑ u ∈ Nrest, w u s ≤ Nrest.card * (n / 3 - 1) := by
      calc ∑ u ∈ Nrest, w u s
          ≤ ∑ _u ∈ Nrest, (n / 3 - 1) := Finset.sum_le_sum hsub_u
        _ = Nrest.card * (n / 3 - 1) := by simp
    have hmul_le : Nrest.card * (n / 3 - 1) ≤ 2 * (n / 3 - 1) :=
      Nat.mul_le_mul_right _ hNrest_le
    have htot := hw_sum hst_adj
    omega
  -- Now extract `q = n / 3` pairs `(a i, b i)` with `a i ∈ S` and `b i ∉ S`.
  let S : Set (IncidenceVertex Kn) := lam ⁻¹' T.treeEdgeSide s t
  let Aset : Finset (Fin n) :=
    Finset.univ.filter fun a : Fin n ↦ (.inl (.inl a) : IncidenceVertex Kn) ∈ S
  let Bset : Finset (Fin n) :=
    Finset.univ.filter fun a : Fin n ↦ (.inl (.inl a) : IncidenceVertex Kn) ∉ S
  have hA_card : n / 3 ≤ Aset.card := hw_st
  have hB_card : n / 3 ≤ Bset.card := by
    have hcompl : T.treeEdgeSide t s = (T.treeEdgeSide s t)ᶜ :=
      (hT_tree.compl_treeEdgeSide hst_adj).symm
    have hBeq : Bset =
        Finset.univ.filter fun a : Fin n ↦ lam (.inl (.inl a)) ∈ T.treeEdgeSide t s := by
      ext a; simp [Bset, S, hcompl]
    rw [hBeq]
    exact hw_ts
  let aEmb : Fin (n / 3) ↪ Fin n :=
    (Fin.castLEEmb hA_card).trans (Aset.orderEmbOfFin rfl).toEmbedding
  let bEmb : Fin (n / 3) ↪ Fin n :=
    (Fin.castLEEmb hB_card).trans (Bset.orderEmbOfFin rfl).toEmbedding
  have ha_in : ∀ i : Fin (n / 3), (.inl (.inl (aEmb i)) : IncidenceVertex Kn) ∈ S := fun i ↦
    (Finset.mem_filter.mp (Aset.orderEmbOfFin_mem rfl (Fin.castLE hA_card i))).2
  have hb_out : ∀ i : Fin (n / 3), (.inl (.inl (bEmb i)) : IncidenceVertex Kn) ∉ S := fun i ↦
    (Finset.mem_filter.mp (Bset.orderEmbOfFin_mem rfl (Fin.castLE hB_card i))).2
  have hab_ne : ∀ i j : Fin (n / 3), aEmb i ≠ bEmb j := fun i j heq ↦
    hb_out j (heq ▸ ha_in i)
  let pairEdge : Fin (n / 3) → Kn.edgeSet := fun i ↦ ⟨s(aEmb i, bEmb i), hab_ne i i⟩
  let clauseV : Fin (n / 3) → IncidenceVertex Kn := fun i ↦ .inr (pairEdge i, 2)
  have hclause_adj : ∀ (i : Fin (n / 3)) (v : Fin n),
      G.Adj (.inl (.inl v)) (clauseV i) ↔ v = aEmb i ∨ v = bEmb i := by
    intro i v
    change varOccursInClause (pairEdge i) 2 (.inl v) ↔ v = aEmb i ∨ v = bEmb i
    simp only [varOccursInClause, reduceCtorEq, Sum.inl.injEq, false_or]
    have hout : s((pairEdge i).1.out.1, (pairEdge i).1.out.2) = s(aEmb i, bEmb i) :=
      Quot.out_eq (pairEdge i).1
    rw [Sym2.eq_iff] at hout
    rcases hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, or_comm]
  -- Pigeonhole on `clauseV i ∈ S` vs `clauseV i ∉ S`.
  let I₁ : Finset (Fin (n / 3)) := Finset.univ.filter fun i ↦ clauseV i ∈ S
  let I₂ : Finset (Fin (n / 3)) := Finset.univ.filter fun i ↦ clauseV i ∉ S
  have hI_sum : I₁.card + I₂.card = n / 3 := by
    simpa [I₁, I₂] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (n / 3)))) (p := fun i ↦ clauseV i ∈ S)
  have hcut_lb : n / 6 ≤ G.cutRank S := by
    by_cases h1 : n / 6 ≤ I₁.card
    · let idx : Fin (n / 6) → Fin (n / 3) := fun r ↦
        I₁.orderEmbOfFin rfl (Fin.castLE h1 r)
      have hidx_inj : Function.Injective idx := fun r₁ r₂ heq ↦
        Fin.castLE_injective h1 ((I₁.orderEmbOfFin rfl).injective heq)
      let f : Fin (n / 6) → S := fun r ↦
        ⟨clauseV (idx r), (Finset.mem_filter.mp (I₁.orderEmbOfFin_mem rfl _)).2⟩
      let g : Fin (n / 6) → (Sᶜ : Set (IncidenceVertex Kn)) := fun r ↦
        ⟨.inl (.inl (bEmb (idx r))), hb_out (idx r)⟩
      refine cutRank_ge_of_induced_matching G S f g fun r₁ r₂ ↦ ?_
      change G.Adj (clauseV (idx r₁)) (.inl (.inl (bEmb (idx r₂)))) ↔ r₁ = r₂
      rw [SimpleGraph.adj_comm, hclause_adj]
      constructor
      · rintro (heq | heq)
        · exact (hab_ne (idx r₁) (idx r₂) heq.symm).elim
        · exact (hidx_inj (bEmb.injective heq)).symm
      · rintro rfl; exact Or.inr rfl
    · have h2 : n / 6 ≤ I₂.card := by omega
      let idx : Fin (n / 6) → Fin (n / 3) := fun r ↦
        I₂.orderEmbOfFin rfl (Fin.castLE h2 r)
      have hidx_inj : Function.Injective idx := fun r₁ r₂ heq ↦
        Fin.castLE_injective h2 ((I₂.orderEmbOfFin rfl).injective heq)
      let f : Fin (n / 6) → S := fun r ↦
        ⟨.inl (.inl (aEmb (idx r))), ha_in (idx r)⟩
      let g : Fin (n / 6) → (Sᶜ : Set (IncidenceVertex Kn)) := fun r ↦
        ⟨clauseV (idx r), (Finset.mem_filter.mp (I₂.orderEmbOfFin_mem rfl _)).2⟩
      refine cutRank_ge_of_induced_matching G S f g fun r₁ r₂ ↦ ?_
      change G.Adj (.inl (.inl (aEmb (idx r₁)))) (clauseV (idx r₂)) ↔ r₁ = r₂
      rw [hclause_adj]
      constructor
      · rintro (heq | heq)
        · exact hidx_inj (aEmb.injective heq)
        · exact (hab_ne (idx r₁) (idx r₂) heq).elim
      · rintro rfl; exact Or.inl rfl
  exact hcut_lb.trans (hcut hst_adj)

end CompleteGraphRankwidthGap

/-! ### 4. Concrete Joint-Hypothesis Non-Vacuity Witnesses -/

section JointWitnesses

/-- Concrete unconditional joint-hypothesis witness on the paper's 3-qubit running example
`runningExampleCircuit` (Examples 1–4, Theorems 1–3, Sections 6.1–6.3):
simultaneously inhabits `IsHTCZ`, `BoundaryCompatible`, an explicit width-1 `RootedRankDecomp`,
exact amplitude recovery via both the DP (`dpSopCount`, `fourierRootMode`) and weighted model
counting (`sopWeightedModelCount`), and the incidence-graph treewidth bound (Lemma 5). -/
theorem runningExample_joint_witness :
    let y : Fin 3 → Bool := fun _ ↦ false
    let hr_even : Even 8 := ⟨4, rfl⟩
    let I := pinnedSop (by decide) hr_even runningExampleCircuit y y
    runningExampleCircuit.IsHTCZ ∧
    BoundaryCompatible runningExampleCircuit y y ∧
    ∃ D : RootedRankDecomp I.graph,
      D.width ≤ 1 ∧
      (∀ j : ZMod 8, dpSopCount I D j = I.sopCount j) ∧
      (∀ j : ZMod 8, fourierSopCount I D j = I.sopCount j) ∧
      HDiagCZCircuit.amplitude runningExampleCircuit y y =
        runningExampleCircuit.normFactor⁻¹ * fourierRootMode I D 1 ∧
      HDiagCZCircuit.amplitude runningExampleCircuit y y =
        runningExampleCircuit.normFactor⁻¹ * sopWeightedModelCount I ∧
      (incidenceGraph I.graph).treewidth ≤ max (contractionComplexity runningExampleCircuit) 3 := by
  classical
  dsimp only
  let y : Fin 3 → Bool := fun _ ↦ false
  let hr_even : Even 8 := ⟨4, rfl⟩
  let I := pinnedSop (by decide) hr_even runningExampleCircuit y y
  let iso := runningExampleSopGraphIso
  let v0 : FreeSegmentVar runningExampleCircuit := iso.symm 0
  let v1 : FreeSegmentVar runningExampleCircuit := iso.symm 1
  let v2 : FreeSegmentVar runningExampleCircuit := iso.symm 2
  have hv01 : v0 ≠ v1 := fun h ↦ by have := iso.symm.injective h; simp at this
  have hv02 : v0 ≠ v2 := fun h ↦ by have := iso.symm.injective h; simp at this
  have hv12 : v1 ≠ v2 := fun h ↦ by have := iso.symm.injective h; simp at this
  let T : RootedBinTree (FreeSegmentVar runningExampleCircuit) :=
    .join (.join (.leaf v0) (.leaf v1)) (.leaf v2)
  have hnodup : T.leafList.Nodup := by
    simp [T, hv01, hv02, hv12]
  have hcomp_T : ∀ v : FreeSegmentVar runningExampleCircuit, v ∈ T.leafList := by
    intro v
    have hv_eq : v = iso.symm (iso v) := (iso.symm_apply_apply v).symm
    have hi : iso v = 0 ∨ iso v = 1 ∨ iso v = 2 := by
      have hlt := (iso v).isLt
      rcases eq : (iso v).val with _ | _ | _ | k
      · exact Or.inl (Fin.ext eq)
      · exact Or.inr (Or.inl (Fin.ext eq))
      · exact Or.inr (Or.inr (Fin.ext eq))
      · omega
    rcases hi with h0 | h1 | h2
    · rw [hv_eq, h0]; simp [T, v0]
    · rw [hv_eq, h1]; simp [T, v1]
    · rw [hv_eq, h2]; simp [T, v2]
  let D : RootedRankDecomp I.graph := ⟨T, hnodup, hcomp_T⟩
  have hwidth : D.width ≤ 1 := by
    rw [RootedRankDecomp.width_eq]
    change T.cutWidth I.graph ≤ 1
    simp only [T, RootedBinTree.cutWidth_join, RootedBinTree.cutWidth_leaf,
      RootedBinTree.leafSet_join, RootedBinTree.leafSet_leaf]
    have h0 : I.graph.cutRank {v0} ≤ 1 := (I.graph.cutRank_le_ncard {v0}).trans (by simp)
    have h1 : I.graph.cutRank {v1} ≤ 1 := (I.graph.cutRank_le_ncard {v1}).trans (by simp)
    have h2 : I.graph.cutRank {v2} ≤ 1 := (I.graph.cutRank_le_ncard {v2}).trans (by simp)
    have h01_compl : ({v0} ∪ {v1} : Set (FreeSegmentVar runningExampleCircuit))ᶜ = {v2} := by
      ext v
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, not_or]
      constructor
      · rintro ⟨h0', h1'⟩
        have hv_eq : v = iso.symm (iso v) := (iso.symm_apply_apply v).symm
        have hlt := (iso v).isLt
        rcases eq : (iso v).val with _ | _ | _ | k
        · exact (h0' (hv_eq.trans (by rw [show iso v = 0 from Fin.ext eq]))).elim
        · exact (h1' (hv_eq.trans (by rw [show iso v = 1 from Fin.ext eq]))).elim
        · exact hv_eq.trans (by rw [show iso v = 2 from Fin.ext eq])
        · omega
      · rintro rfl; exact ⟨hv02.symm, hv12.symm⟩
    have h01 : I.graph.cutRank ({v0} ∪ {v1}) ≤ 1 := by
      rw [← I.graph.cutRank_compl_set, h01_compl]
      exact h2
    have hall : ({v0} ∪ {v1} ∪ {v2} : Set (FreeSegmentVar runningExampleCircuit)) = Set.univ := by
      ext v
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      have hv_eq : v = iso.symm (iso v) := (iso.symm_apply_apply v).symm
      have hlt := (iso v).isLt
      rcases eq : (iso v).val with _ | _ | _ | k
      · exact Or.inl (Or.inl (hv_eq.trans (by rw [show iso v = 0 from Fin.ext eq])))
      · exact Or.inl (Or.inr (hv_eq.trans (by rw [show iso v = 1 from Fin.ext eq])))
      · exact Or.inr (hv_eq.trans (by rw [show iso v = 2 from Fin.ext eq]))
      · omega
    have htop : I.graph.cutRank ({v0} ∪ {v1} ∪ {v2}) ≤ 1 := by
      rw [hall, I.graph.cutRank_univ]; exact Nat.zero_le 1
    exact max_le htop (max_le (max_le h01 (max_le h0 h1)) h2)
  have hbc := runningExampleCircuit_boundaryCompatible
  refine ⟨runningExampleCircuit_isHTCZ, hbc, D, hwidth,
    dpSopCount_eq_sopCount I D, fourierSopCount_eq_sopCount I D, ?_, ?_, ?_⟩
  · change HDiagCZCircuit.amplitude runningExampleCircuit y y =
      runningExampleCircuit.normFactor⁻¹ * fourierRootMode I D 1
    rw [amplitude_eq_pinnedSop_sopValue (by decide) hr_even runningExampleCircuit y y hbc,
      QuadraticSop.sopValue_eq, pinnedSop_normFactor, fourierRootMode_eq_residueDFT,
      residueDFT_one_eq_sopSum]
  · exact amplitude_eq_sopWeightedModelCount hr_even runningExampleCircuit y y hbc
  · change (incidenceGraph I.graph).treewidth ≤ max (contractionComplexity runningExampleCircuit) 3
    have hG : I.graph = sopVariableGraph runningExampleCircuit :=
      pinnedSop_graph (by decide) hr_even runningExampleCircuit y y
    rw [hG]
    exact treewidth_incidenceGraph_sopVariableGraph_le_contractionComplexity runningExampleCircuit

/-- Concrete witness for the separation family `C_{4,3}` (Corollary 2) and the `K_6` incidence-graph
rank-width gap (Section 6.3). -/
theorem separatingCircuit_and_completeGraph_witness :
    (separatingCircuit 8 4 3).IsHCZ ∧
    (sopVariableGraph (separatingCircuit 8 4 3)).rankwidth ≤ 1 ∧
    1 ≤ linearRankwidth (sopVariableGraph (separatingCircuit 8 4 3)) ∧
    2 ≤ contractionComplexity (separatingCircuit 8 4 3) ∧
    (SimpleGraph.completeGraph (Fin 6)).rankwidth = 1 ∧
    1 ≤ (incidenceGraph (SimpleGraph.completeGraph (Fin 6))).rankwidth := by
  obtain ⟨hcz, _, hrw, hlrw, hcc⟩ := separatingCircuit_widths 8 4 3 (by decide)
  exact ⟨hcz, hrw, hlrw, hcc, rankwidth_completeGraph_eq_one (by decide),
    rankwidth_incidenceGraph_completeGraph_ge 6⟩

end JointWitnesses

end Papers.arxiv_2605_29944

end
