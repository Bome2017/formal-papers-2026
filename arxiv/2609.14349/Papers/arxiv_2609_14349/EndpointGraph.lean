module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aifa Wang and Lili Wang, "Finite identity bases
   for flat semirings of linear words", arXiv:2609.14349, https://arxiv.org/abs/2609.14349.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14349.ForcedEqualities
public import Papers.arxiv_2609_14349.IntervalSemirings
public import Papers.arxiv_2609_14349.ExpandedSignature

import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Relation

/-!
# Endpoint Graphs, Interval Evaluations, and Zero Criteria

Constructs the labelled endpoint directed multigraph `EndpointGraph P` of a nonempty finite set of
words `P`, proves the bijections between nonzero evaluations of `P` in `IntervalSemiringFin m`
(`A_m`) / `IntervalSemiringInf` (`A_∞`) and admissible / strictly increasing endpoint maps, and
establishes the graph-theoretic criteria for `P ≈ 0` in `A_m` and `A_∞`, under standard Lean axioms.

## Main declarations

* `EndpointSym`, `EndpointGenRel`, `endpointGenRel_iff_endpoints`, `endpointSetoid`,
  `EndpointGraph`, `endpointSource`, `endpointSink`, `endpointLeft`, `endpointRight`,
  `endpointEdge`, `walkLabels`, `walkWord`, `wordWalkBetween`, `monomialWalk`,
  `endpointGraph_reachable`, `endpointGraphMap`, `endpointGraphHomMap`, `endpointGraphPathMap`.
* `isStrictlyIncreasing_endpointGraph_iff`, `isAdmissibleMap_endpointGraph_iff`,
  `polyEvalRestricted`, `nonzeroEvalFinEquiv`, `nonzeroEvalInfEquiv`,
  `polyEval_intervalFin_ne_zero_iff`, `polyEval_intervalInf_ne_zero_iff`,
  `lift_eq_intervalInf_iff_endpoint_eq`, `lift_eq_intervalFin_iff_endpoint_eq`.
* `satisfies_polyZero_intervalFin_iff`, `satisfies_polyZero_intervalInf_iff`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.14349`, Section 3.1):
`\label{def:graph}`, `\label{eq:endpoints}`, `\label{lem:evaluation}`, `\label{cor:zero-criterion}`.
-/

public section

namespace Papers.arxiv_2609_14349

open _root_.Quiver FirstOrder FirstOrder.Language AddIdempSemiring

/-! ### 1. Endpoint symbols, generating identifications, and vertex quotient -/

private lemma head_eq_getElem_zero {α : Type*} (w : FreeSemigroup α) :
    w.head = w.toList[0]'(List.length_pos_iff_ne_nil.mpr w.toList_ne_nil) := by
  simp [FreeSemigroup.toList_def]

private lemma last_eq_getElem_sub_one {α : Type*} (w : FreeSemigroup α) :
    w.last = w.toList[w.toList.length - 1]'(Nat.sub_lt
      (List.length_pos_iff_ne_nil.mpr w.toList_ne_nil) Nat.zero_lt_one) := by
  rw [FreeSemigroup.last_def, List.getLast_eq_getElem]

private lemma word_split_at {α : Type*} (w : FreeSemigroup α) {i : ℕ}
    (hi : i + 1 < w.toList.length) : ∃ u v : FreeSemigroup α, u * v = w ∧
      u.last = w.toList[i]'(Nat.lt_of_succ_lt hi) ∧ v.head = w.toList[i + 1]'hi := by
  have hwlen := FreeSemigroup.length_toList w
  let u := FreeSemigroup.ofList (w.toList.take (i + 1)) (by simp [w.toList_ne_nil])
  let v := FreeSemigroup.ofList (w.toList.drop (i + 1))
    (List.length_pos_iff_ne_nil.mp (by simp; omega))
  refine ⟨u, v, FreeSemigroup.toList_injective (by simp [u, v, List.take_append_drop]), ?_, ?_⟩
  · rw [last_eq_getElem_sub_one]; simp only [u, FreeSemigroup.toList_ofList, List.length_take,
      List.getElem_take]; congr 1; omega
  · rw [head_eq_getElem_zero]; simp [v]

/-- Converse index realization: `u * v` arises at `i = u.length - 1` (`1 ≤ u.length < |u*v|`). -/
theorem mul_adj_index_spec {α : Type*} (u v : FreeSemigroup α) :
    1 ≤ u.length ∧ u.length < (u * v).length ∧
      (∃ hi : (u.length - 1) + 1 < (u * v).toList.length,
        (u * v).toList[u.length - 1]'(Nat.lt_of_succ_lt hi) = u.last ∧
          (u * v).toList[(u.length - 1) + 1]'hi = v.head) := by
  have hulen := FreeSemigroup.length_toList u; have hvlen := FreeSemigroup.length_toList v
  have hu : 1 ≤ u.length := hulen ▸ List.length_pos_iff_ne_nil.mpr u.toList_ne_nil
  have hv : 1 ≤ v.length := hvlen ▸ List.length_pos_iff_ne_nil.mpr v.toList_ne_nil
  have hi : (u.length - 1) + 1 < (u * v).toList.length := by
    rw [FreeSemigroup.length_toList, FreeSemigroup.length_mul]; omega
  refine ⟨hu, by rw [FreeSemigroup.length_mul]; omega, hi, ?_, ?_⟩
  · simp only [FreeSemigroup.toList_mul]; rw [List.getElem_append_left (by omega),
      last_eq_getElem_sub_one]; simp only [hulen]
  · simp only [FreeSemigroup.toList_mul]; rw [List.getElem_append_right (by omega),
      head_eq_getElem_zero]; simp only [hulen, Nat.sub_add_cancel hu, Nat.sub_self]

section EndpointGraphConstruction
variable {α : Type*} [DecidableEq α] {P Q : Finset (FreeSemigroup α)}

/-- Membership of `w.head`, `w.last`, `w.toList[i]`, `u.last`, and `v.head` in `suppVars P`. -/
theorem head_mem_suppVars {w : FreeSemigroup α} (hw : w ∈ P) : w.head ∈ suppVars P :=
  mem_suppVars_iff.mpr ⟨w, hw, FreeSemigroup.mem_vars.mpr (by simp [FreeSemigroup.toList_def])⟩
theorem last_mem_suppVars {w : FreeSemigroup α} (hw : w ∈ P) : w.last ∈ suppVars P :=
  mem_suppVars_iff.mpr ⟨w, hw, FreeSemigroup.mem_vars.mpr (List.getLast_mem w.toList_ne_nil)⟩
theorem getElem_toList_mem_suppVars {w : FreeSemigroup α} (hw : w ∈ P) {i : ℕ}
    (hi : i < w.toList.length) : w.toList[i] ∈ suppVars P :=
  mem_suppVars_iff.mpr ⟨w, hw, FreeSemigroup.mem_vars.mpr (List.getElem_mem hi)⟩
theorem last_left_mem_suppVars {u v : FreeSemigroup α} (huv : u * v ∈ P) : u.last ∈ suppVars P :=
  mem_suppVars_iff.mpr ⟨u * v, huv, FreeSemigroup.vars_mul u v ▸ Finset.mem_union_left _
    (FreeSemigroup.mem_vars.mpr (List.getLast_mem u.toList_ne_nil))⟩
theorem head_right_mem_suppVars {u v : FreeSemigroup α} (huv : u * v ∈ P) : v.head ∈ suppVars P :=
  mem_suppVars_iff.mpr ⟨u * v, huv, FreeSemigroup.vars_mul u v ▸ Finset.mem_union_right _
    (FreeSemigroup.mem_vars.mpr (by simp [FreeSemigroup.toList_def]))⟩

/-- Formal endpoint symbols `s`, `t`, `\lambda_x`, and `\rho_x` (`x ∈ suppVars P`). -/
inductive EndpointSym (P : Finset (FreeSemigroup α)) : Type _
  | source : EndpointSym P | sink : EndpointSym P
  | left (x : suppVars P) : EndpointSym P | right (x : suppVars P) : EndpointSym P

/-- Canonical equivalence `EndpointSym P ≃ Bool ⊕ (suppVars P ⊕ suppVars P)`. -/
def EndpointSym.equivSum (P : Finset (FreeSemigroup α)) :
    EndpointSym P ≃ Bool ⊕ (suppVars P ⊕ suppVars P) where
  toFun | .source => .inl false | .sink => .inl true
        | .left x => .inr (.inl x) | .right x => .inr (.inr x)
  invFun | .inl false => .source | .inl true => .sink
         | .inr (.inl x) => .left x | .inr (.inr x) => .right x
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with (_ | _) | (x | x) <;> rfl

instance instDecidableEqEndpointSym (P : Finset (FreeSemigroup α)) :
    DecidableEq (EndpointSym P) := (EndpointSym.equivSum P).decidableEq
instance instFintypeEndpointSym (P : Finset (FreeSemigroup α)) : Fintype (EndpointSym P) :=
  Fintype.ofEquiv _ (EndpointSym.equivSum P).symm
instance instFiniteEndpointSym (P : Finset (FreeSemigroup α)) : Finite (EndpointSym P) :=
  Finite.of_fintype (EndpointSym P)

/-- Generating endpoint identifications: `\lambda_{w.head} = s`, `\rho_{u.last} = \lambda_{v.head}`,
and `\rho_{w.last} = t`. -/
inductive EndpointGenRel (P : Finset (FreeSemigroup α)) : EndpointSym P → EndpointSym P → Prop
  | head_source {w : FreeSemigroup α} (hw : w ∈ P) :
      EndpointGenRel P (.left ⟨w.head, head_mem_suppVars hw⟩) .source
  | mul_adj {u v : FreeSemigroup α} (huv : u * v ∈ P) :
      EndpointGenRel P (.right ⟨u.last, last_left_mem_suppVars huv⟩)
        (.left ⟨v.head, head_right_mem_suppVars huv⟩)
  | last_sink {w : FreeSemigroup α} (hw : w ∈ P) :
      EndpointGenRel P (.right ⟨w.last, last_mem_suppVars hw⟩) .sink

/-- Indexed adjacency generating identification `\rho_{w_i} = \lambda_{w_{i+1}}`. -/
theorem EndpointGenRel.getElem_adj {w : FreeSemigroup α} (hw : w ∈ P) {i : ℕ}
    (hi : i + 1 < w.toList.length) : EndpointGenRel P
      (.right ⟨w.toList[i]'(Nat.lt_of_succ_lt hi), getElem_toList_mem_suppVars hw _⟩)
      (.left ⟨w.toList[i + 1]'hi, getElem_toList_mem_suppVars hw hi⟩) := by
  obtain ⟨u, v, huv_eq, hu_last, hv_head⟩ := word_split_at w hi
  have hrel := EndpointGenRel.mul_adj (huv_eq ▸ hw)
  rwa [show (⟨u.last, _⟩ : suppVars P) = ⟨w.toList[i]'(Nat.lt_of_succ_lt hi), _⟩ from
      Subtype.ext hu_last, show (⟨v.head, _⟩ : suppVars P) = ⟨w.toList[i + 1]'hi, _⟩ from
      Subtype.ext hv_head] at hrel

/-- Equivalence between `EndpointGenRel P` and indexed endpoint identifications for `w ∈ P`. -/
theorem endpointGenRel_iff_endpoints (a b : EndpointSym P) :
    EndpointGenRel P a b ↔
      (∃ (w : FreeSemigroup α) (hw : w ∈ P),
        a = .left ⟨w.toList[0]'(List.length_pos_iff_ne_nil.mpr w.toList_ne_nil),
            getElem_toList_mem_suppVars hw _⟩ ∧ b = .source) ∨
      (∃ (w : FreeSemigroup α) (hw : w ∈ P) (i : ℕ) (hi : i + 1 < w.toList.length),
        a = .right ⟨w.toList[i]'(Nat.lt_of_succ_lt hi), getElem_toList_mem_suppVars hw _⟩ ∧
          b = .left ⟨w.toList[i + 1]'hi, getElem_toList_mem_suppVars hw hi⟩) ∨
      (∃ (w : FreeSemigroup α) (hw : w ∈ P),
        a = .right ⟨w.toList[w.toList.length - 1]'(Nat.sub_lt
            (List.length_pos_iff_ne_nil.mpr w.toList_ne_nil) Nat.zero_lt_one),
            getElem_toList_mem_suppVars hw _⟩ ∧ b = .sink) := by
  constructor
  · intro h; cases h with
    | head_source hw =>
      exact Or.inl ⟨_, hw, congrArg EndpointSym.left (Subtype.ext (head_eq_getElem_zero _)), rfl⟩
    | mul_adj huv =>
      obtain ⟨_, _, hi, hlast, hhead⟩ := mul_adj_index_spec _ _
      exact Or.inr (Or.inl ⟨_, huv, _, hi, congrArg EndpointSym.right (Subtype.ext hlast.symm),
        congrArg EndpointSym.left (Subtype.ext hhead.symm)⟩)
    | last_sink hw =>
      exact Or.inr (Or.inr
        ⟨_, hw, congrArg EndpointSym.right (Subtype.ext (last_eq_getElem_sub_one _)), rfl⟩)
  · rintro (⟨w, hw, rfl, rfl⟩ | ⟨w, hw, i, hi, rfl, rfl⟩ | ⟨w, hw, rfl, rfl⟩)
    · rw [show (⟨w.toList[0]'(List.length_pos_iff_ne_nil.mpr w.toList_ne_nil), _⟩ : suppVars P) =
        ⟨w.head, head_mem_suppVars hw⟩ from Subtype.ext (head_eq_getElem_zero w).symm]
      exact .head_source hw
    · exact .getElem_adj hw hi
    · rw [show (⟨w.toList[w.toList.length - 1]'(Nat.sub_lt
          (List.length_pos_iff_ne_nil.mpr w.toList_ne_nil) Nat.zero_lt_one), _⟩ : suppVars P) =
        ⟨w.last, last_mem_suppVars hw⟩ from Subtype.ext (last_eq_getElem_sub_one w).symm]
      exact .last_sink hw

section VertexQuotient
variable (P : Finset (FreeSemigroup α))

/-- Equivalence setoid on `EndpointSym P` generated by `EndpointGenRel P`, and graph `G(P)`. -/
def endpointSetoid : Setoid (EndpointSym P) :=
  ⟨Relation.EqvGen (EndpointGenRel P), Relation.EqvGen.is_equivalence _⟩
@[simp] theorem endpointSetoid_r (a b : EndpointSym P) :
    (endpointSetoid P).r a b ↔ Relation.EqvGen (EndpointGenRel P) a b := Iff.rfl
/-- Vertex type of the endpoint graph `G(P)` as the quotient of `EndpointSym P` by
`endpointSetoid P`. -/
def EndpointGraph : Type _ := Quotient (endpointSetoid P)
theorem endpointGraph_def : EndpointGraph P = Quotient (endpointSetoid P) := (rfl)
instance instFiniteEndpointGraph : Finite (EndpointGraph P) := Quotient.finite (endpointSetoid P)
/-- Quotient projection from formal endpoint symbols to vertices of `EndpointGraph P`. -/
def endpointMk (s : EndpointSym P) : EndpointGraph P := Quotient.mk (endpointSetoid P) s
/-- Distinguished source vertex `s` of `EndpointGraph P`. -/
def endpointSource : EndpointGraph P := endpointMk P .source
theorem endpointSource_def : endpointSource P = endpointMk P .source := (rfl)
/-- Distinguished sink vertex `t` of `EndpointGraph P`. -/
def endpointSink : EndpointGraph P := endpointMk P .sink
theorem endpointSink_def : endpointSink P = endpointMk P .sink := (rfl)
/-- Left endpoint vertex `λ_x` of a variable `x ∈ suppVars P` in `EndpointGraph P`. -/
def endpointLeft (x : α) (hx : x ∈ suppVars P) : EndpointGraph P := endpointMk P (.left ⟨x, hx⟩)
theorem endpointLeft_def (x : α) (hx : x ∈ suppVars P) :
    endpointLeft P x hx = endpointMk P (.left ⟨x, hx⟩) := (rfl)
/-- Right endpoint vertex `ρ_x` of a variable `x ∈ suppVars P` in `EndpointGraph P`. -/
def endpointRight (x : α) (hx : x ∈ suppVars P) : EndpointGraph P := endpointMk P (.right ⟨x, hx⟩)
theorem endpointRight_def (x : α) (hx : x ∈ suppVars P) :
    endpointRight P x hx = endpointMk P (.right ⟨x, hx⟩) := (rfl)
instance instNonemptyEndpointGraph : Nonempty (EndpointGraph P) := ⟨endpointSource P⟩
@[simp] theorem endpointMk_source : endpointMk P .source = endpointSource P := (rfl)
@[simp] theorem endpointMk_sink : endpointMk P .sink = endpointSink P := (rfl)
@[simp] theorem endpointMk_left (x : suppVars P) :
    endpointMk P (.left x) = endpointLeft P x.1 x.2 := (rfl)
@[simp] theorem endpointMk_right (x : suppVars P) :
    endpointMk P (.right x) = endpointRight P x.1 x.2 := (rfl)

/-- Induction principle on vertices of `EndpointGraph P`. -/
theorem endpointGraph_ind {motive : EndpointGraph P → Prop}
    (hsource : motive (endpointSource P)) (hsink : motive (endpointSink P))
    (hleft : ∀ (x : α) (hx : x ∈ suppVars P), motive (endpointLeft P x hx))
    (hright : ∀ (x : α) (hx : x ∈ suppVars P), motive (endpointRight P x hx))
    (v : EndpointGraph P) : motive v :=
  Quotient.ind (fun s ↦ match s with
    | .source => hsource | .sink => hsink
    | .left x => hleft x.1 x.2 | .right x => hright x.1 x.2) v

/-- Descend `f : EndpointSym P → β` respecting `EndpointGenRel P` to `EndpointGraph P → β`. -/
def endpointGraphLift {β : Type*} (f : EndpointSym P → β)
    (hf : ∀ ⦃a b : EndpointSym P⦄, EndpointGenRel P a b → f a = f b) : EndpointGraph P → β :=
  Quotient.lift f fun _ _ hab ↦ by
    induction hab with
    | rel _ _ h => exact hf h | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
@[simp] theorem endpointGraphLift_source {β : Type*} (f : EndpointSym P → β)
    (hf : ∀ ⦃a b : EndpointSym P⦄, EndpointGenRel P a b → f a = f b) :
    endpointGraphLift P f hf (endpointSource P) = f .source := (rfl)
@[simp] theorem endpointGraphLift_sink {β : Type*} (f : EndpointSym P → β)
    (hf : ∀ ⦃a b : EndpointSym P⦄, EndpointGenRel P a b → f a = f b) :
    endpointGraphLift P f hf (endpointSink P) = f .sink := (rfl)
@[simp] theorem endpointGraphLift_left {β : Type*} (f : EndpointSym P → β)
    (hf : ∀ ⦃a b : EndpointSym P⦄, EndpointGenRel P a b → f a = f b) (x : α) (hx : x ∈ suppVars P) :
    endpointGraphLift P f hf (endpointLeft P x hx) = f (.left ⟨x, hx⟩) := (rfl)
@[simp] theorem endpointGraphLift_right {β : Type*} (f : EndpointSym P → β)
    (hf : ∀ ⦃a b : EndpointSym P⦄, EndpointGenRel P a b → f a = f b) (x : α) (hx : x ∈ suppVars P) :
    endpointGraphLift P f hf (endpointRight P x hx) = f (.right ⟨x, hx⟩) := (rfl)

/-- Labelled `Quiver` instance, `Finite` hom-types, and canonical labelled edge `endpointEdge`. -/
instance instQuiverEndpointGraph : Quiver (EndpointGraph P) where
  Hom u v := { x : suppVars P // endpointLeft P x.1 x.2 = u ∧ endpointRight P x.1 x.2 = v }
instance instFiniteEndpointHom (u v : EndpointGraph P) : Finite (u ⟶ v) := Subtype.finite
/-- Canonical directed edge `λ_x ⟶ ρ_x` labelled by `x ∈ suppVars P` in `EndpointGraph P`. -/
def endpointEdge (x : α) (hx : x ∈ suppVars P) : endpointLeft P x hx ⟶ endpointRight P x hx :=
  ⟨⟨x, hx⟩, rfl, rfl⟩
theorem endpointEdge_def (x : α) (hx : x ∈ suppVars P) :
    endpointEdge P x hx = ⟨⟨x, hx⟩, rfl, rfl⟩ := (rfl)
@[simp] theorem endpointEdge_val (x : α) (hx : x ∈ suppVars P) :
    (endpointEdge P x hx).1 = ⟨x, hx⟩ := (rfl)
end VertexQuotient

@[simp, grind =] theorem endpointMk_eq_iff {a b : EndpointSym P} :
    endpointMk P a = endpointMk P b ↔ Relation.EqvGen (EndpointGenRel P) a b := Quotient.eq
theorem endpointLeft_congr {x y : α} (h : x = y) (hx : x ∈ suppVars P) (hy : y ∈ suppVars P) :
    endpointLeft P x hx = endpointLeft P y hy := by subst h; rfl
theorem endpointRight_congr {x y : α} (h : x = y) (hx : x ∈ suppVars P) (hy : y ∈ suppVars P) :
    endpointRight P x hx = endpointRight P y hy := by subst h; rfl

/-- Endpoint equalities induced by `EndpointGenRel`: `\lambda_{w.head} = s`,
`\rho_{u.last} = \lambda_{v.head}`, `\rho_{w_i} = \lambda_{w_{i+1}}`, `\rho_{w.last} = t`. -/
theorem endpointLeft_head_eq_source {w : FreeSemigroup α} (hw : w ∈ P)
    (hx : w.head ∈ suppVars P := head_mem_suppVars hw) :
    endpointLeft P w.head hx = endpointSource P :=
  endpointMk_eq_iff.mpr (.rel _ _ (.head_source hw))
theorem endpointRight_last_eq_left_head {u v : FreeSemigroup α} (huv : u * v ∈ P)
    (hu : u.last ∈ suppVars P := last_left_mem_suppVars huv)
    (hv : v.head ∈ suppVars P := head_right_mem_suppVars huv) :
    endpointRight P u.last hu = endpointLeft P v.head hv :=
  endpointMk_eq_iff.mpr (.rel _ _ (.mul_adj huv))
theorem endpointRight_getElem_eq_left_succ {w : FreeSemigroup α} (hw : w ∈ P) {i : ℕ}
    (hi : i + 1 < w.toList.length) (h₁ : w.toList[i]'(Nat.lt_of_succ_lt hi) ∈ suppVars P :=
      getElem_toList_mem_suppVars hw (Nat.lt_of_succ_lt hi))
    (h₂ : w.toList[i + 1]'hi ∈ suppVars P := getElem_toList_mem_suppVars hw hi) :
    endpointRight P (w.toList[i]'(Nat.lt_of_succ_lt hi)) h₁ =
      endpointLeft P (w.toList[i + 1]'hi) h₂ :=
  endpointMk_eq_iff.mpr (.rel _ _ (EndpointGenRel.getElem_adj hw hi))
theorem endpointRight_last_eq_sink {w : FreeSemigroup α} (hw : w ∈ P)
    (hx : w.last ∈ suppVars P := last_mem_suppVars hw) :
    endpointRight P w.last hx = endpointSink P := endpointMk_eq_iff.mpr (.rel _ _ (.last_sink hw))
end EndpointGraphConstruction

/-! ### 2. Walks, edge-label words, monomial walks, reachability, and functoriality -/

section WalksAndReachability
variable {α : Type*} [DecidableEq α] {P Q : Finset (FreeSemigroup α)}

/-- Sequence of edge variable labels traversed along a walk `p : Path u v`. -/
def walkLabels {u v : EndpointGraph P} : Path u v → List α
  | .nil => [] | .cons p e => walkLabels p ++ [e.1.1]
theorem walkLabels_def {u v : EndpointGraph P} (p : Path u v) :
    walkLabels p = match p with | .nil => [] | .cons q e => walkLabels q ++ [e.1.1] := by
  cases p <;> rfl
@[simp, grind =] theorem walkLabels_nil {u : EndpointGraph P} :
    walkLabels (Path.nil : Path u u) = [] := (rfl)
@[simp, grind =] theorem walkLabels_cons {u v w : EndpointGraph P} (p : Path u v) (e : v ⟶ w) :
    walkLabels (p.cons e) = walkLabels p ++ [e.1.1] := (rfl)
@[simp, grind =] theorem walkLabels_toPath {u v : EndpointGraph P} (e : u ⟶ v) :
    walkLabels e.toPath = [e.1.1] := (rfl)
@[simp, grind =] theorem walkLabels_comp {u v w : EndpointGraph P} (p : Path u v) (q : Path v w) :
    walkLabels (p.comp q) = walkLabels p ++ walkLabels q := by
  induction q with | nil => simp | cons _ _ ih => simp [Path.comp_cons, ih, List.append_assoc]
@[simp, grind =] theorem length_walkLabels {u v : EndpointGraph P} (p : Path u v) :
    (walkLabels p).length = p.length := by
  induction p with | nil => rfl | cons _ _ ih => simp [ih]

theorem mem_suppVars_of_mem_walkLabels {u v : EndpointGraph P} {p : Path u v} {x : α}
    (hx : x ∈ walkLabels p) : x ∈ suppVars P := by
  induction p with
  | nil => simp at hx
  | cons _ e ih =>
    rw [walkLabels_cons, List.mem_append, List.mem_singleton] at hx
    exact hx.elim ih (fun h ↦ h ▸ e.1.2)
theorem walkLabels_ne_nil_of_pos {u v : EndpointGraph P} {p : Path u v} (hp : 1 ≤ p.length) :
    walkLabels p ≠ [] := List.length_pos_iff_ne_nil.mp (by rw [length_walkLabels]; omega)

/-- Nonempty word `FreeSemigroup α` read along a walk `p : Path u v` of length at least `1`. -/
def walkWord {u v : EndpointGraph P} (p : Path u v) (hp : 1 ≤ p.length) : FreeSemigroup α :=
  FreeSemigroup.ofList (walkLabels p) (walkLabels_ne_nil_of_pos hp)
theorem walkWord_def {u v : EndpointGraph P} (p : Path u v) (hp : 1 ≤ p.length) :
    walkWord p hp = FreeSemigroup.ofList (walkLabels p) (walkLabels_ne_nil_of_pos hp) := (rfl)
@[simp, grind =] theorem toList_walkWord {u v : EndpointGraph P} (p : Path u v)
    (hp : 1 ≤ p.length) : (walkWord p hp).toList = walkLabels p := FreeSemigroup.toList_ofList _ _
@[simp, grind =] theorem length_walkWord {u v : EndpointGraph P} (p : Path u v)
    (hp : 1 ≤ p.length) : (walkWord p hp).length = p.length := by
  rw [← FreeSemigroup.length_toList, toList_walkWord, length_walkLabels]
@[simp, grind =] theorem walkWord_toPath {u v : EndpointGraph P} (e : u ⟶ v)
    (hp : 1 ≤ e.toPath.length := by simp) :
    walkWord e.toPath hp = FreeSemigroup.of e.1.1 := FreeSemigroup.toList_injective (by simp)
theorem walkWord_comp {u v w : EndpointGraph P} (p : Path u v) (q : Path v w)
    (hp : 1 ≤ p.length) (hq : 1 ≤ q.length) :
    walkWord (p.comp q) (by rw [Path.length_comp]; omega) = walkWord p hp * walkWord q hq :=
  FreeSemigroup.toList_injective (by simp)
theorem walkWord_cons {u v w : EndpointGraph P} (p : Path u v) (e : v ⟶ w) (hp : 1 ≤ p.length) :
    walkWord (p.cons e) (by rw [Path.length_cons]; omega) =
      walkWord p hp * FreeSemigroup.of e.1.1 := FreeSemigroup.toList_injective (by simp)
theorem vars_walkWord_subset_suppVars {u v : EndpointGraph P} (p : Path u v) (hp : 1 ≤ p.length) :
    (walkWord p hp).vars ⊆ suppVars P := fun _ hx ↦
  mem_suppVars_of_mem_walkLabels (by simpa using FreeSemigroup.mem_vars.mp hx)

private lemma walkLabels_endpoint_eq {u v : EndpointGraph P} (p : Path u v)
    (hne : walkLabels p ≠ []) : endpointLeft P ((walkLabels p).head hne)
      (mem_suppVars_of_mem_walkLabels (List.head_mem hne)) = u ∧
    endpointRight P ((walkLabels p).getLast hne)
      (mem_suppVars_of_mem_walkLabels (List.getLast_mem hne)) = v ∧
    ∀ (i : ℕ) (hi : i + 1 < (walkLabels p).length),
      endpointRight P ((walkLabels p)[i]'(Nat.lt_of_succ_lt hi))
        (mem_suppVars_of_mem_walkLabels (List.getElem_mem _)) =
      endpointLeft P ((walkLabels p)[i + 1]'hi)
        (mem_suppVars_of_mem_walkLabels (List.getElem_mem hi)) := by
  induction p with
  | nil => exact (hne rfl).elim
  | @cons w z p' e ih =>
    cases p' with
    | nil => exact ⟨(endpointLeft_congr (by simp) _ e.1.2).trans e.2.1,
        (endpointRight_congr (by simp) _ e.1.2).trans e.2.2, fun i hi ↦ by simp at hi⟩
    | cons p'' e' =>
      have hp' : walkLabels (p''.cons e') ≠ [] := walkLabels_ne_nil_of_pos (by simp)
      obtain ⟨hh, hl, hadj⟩ := ih hp'
      refine ⟨(endpointLeft_congr (List.head_append_of_ne_nil hp') _ _).trans hh,
        (endpointRight_congr (by simp) _ e.1.2).trans e.2.2, fun i hi ↦ ?_⟩
      by_cases hlt : i + 1 < (walkLabels (p''.cons e')).length
      · exact (endpointRight_congr (List.getElem_append_left (Nat.lt_of_succ_lt hlt)) _ _).trans
          ((hadj i hlt).trans (endpointLeft_congr (List.getElem_append_left hlt).symm _ _))
      · have hlen_c : (walkLabels ((p''.cons e').cons e)).length =
            (walkLabels (p''.cons e')).length + 1 := by simp
        have hieq : i + 1 = (walkLabels (p''.cons e')).length := by omega
        have hi_lt : i < (walkLabels (p''.cons e')).length := by omega
        have h1 : (walkLabels ((p''.cons e').cons e))[i]'(Nat.lt_of_succ_lt hi) =
            (walkLabels (p''.cons e')).getLast hp' := by
          rw [List.getLast_eq_getElem]
          have h1' : (walkLabels (p''.cons e') ++ [e.1.1])[i]'(by
              simpa [walkLabels_cons] using Nat.lt_of_succ_lt hi) =
              (walkLabels (p''.cons e'))[i]'hi_lt := List.getElem_append_left hi_lt
          simp [walkLabels_cons, show i = (walkLabels (p''.cons e')).length - 1 by omega]
        have h2 : (walkLabels ((p''.cons e').cons e))[i + 1]'hi = e.1.1 := by
          have h2' : (walkLabels (p''.cons e') ++ [e.1.1])[i + 1]'(by
              simpa [walkLabels_cons] using hi) = [e.1.1][0]'(by simp) := by
            rw [List.getElem_append_right (by omega)]; congr 1; omega
          simpa [walkLabels_cons] using h2'
        exact (endpointRight_congr h1 _ _).trans (hl.trans (e.2.1.symm.trans
          (endpointLeft_congr h2.symm e.1.2 _)))

/-- Endpoint identities satisfied by `walkWord p hp` along any nonempty walk `p : Path u v`. -/
theorem walkWord_endpoint_eq {u v : EndpointGraph P} (p : Path u v) (hp : 1 ≤ p.length) :
    endpointLeft P (walkWord p hp).head (vars_walkWord_subset_suppVars p hp
      (FreeSemigroup.mem_vars.mpr (by simp [FreeSemigroup.toList_def]))) = u ∧
    endpointRight P (walkWord p hp).last (vars_walkWord_subset_suppVars p hp
      (FreeSemigroup.mem_vars.mpr (FreeSemigroup.last_def _ ▸ List.getLast_mem _))) = v ∧
    ∀ (i : ℕ) (hi : i + 1 < (walkWord p hp).toList.length),
      endpointRight P ((walkWord p hp).toList[i]'(Nat.lt_of_succ_lt hi))
        (vars_walkWord_subset_suppVars p hp (FreeSemigroup.mem_vars.mpr (List.getElem_mem _))) =
      endpointLeft P ((walkWord p hp).toList[i + 1]'hi) (vars_walkWord_subset_suppVars p hp
        (FreeSemigroup.mem_vars.mpr (List.getElem_mem hi))) := by
  obtain ⟨hh, hl, hadj⟩ := walkLabels_endpoint_eq p (walkLabels_ne_nil_of_pos hp)
  have hhead : (walkWord p hp).head = (walkLabels p).head (walkLabels_ne_nil_of_pos hp) := by
    rw [head_eq_getElem_zero, List.getElem_zero_eq_head]; simp
  have hlast : (walkWord p hp).last = (walkLabels p).getLast (walkLabels_ne_nil_of_pos hp) := by
    rw [FreeSemigroup.last_def]; simp
  exact ⟨(endpointLeft_congr hhead _ _).trans hh, (endpointRight_congr hlast _ _).trans hl,
    fun i hi ↦ (endpointRight_congr (by simp) _ _).trans
      ((hadj i (by simpa using hi)).trans (endpointLeft_congr (by simp) _ _))⟩

private def listWalkBetween (P : Finset (FreeSemigroup α)) :
    ∀ (l : List α) (hl : l ≠ []) (u v : EndpointGraph P) (hq : ∀ x ∈ l, x ∈ suppVars P),
      endpointLeft P (l.head hl) (hq _ (List.head_mem hl)) = u →
      (∀ (i : ℕ) (hi : i + 1 < l.length),
        endpointRight P (l[i]'(Nat.lt_of_succ_lt hi)) (hq _ (List.getElem_mem _)) =
          endpointLeft P (l[i + 1]'hi) (hq _ (List.getElem_mem _))) →
      endpointRight P (l.getLast hl) (hq _ (List.getLast_mem hl)) = v → Path u v
  | [x], _, u, v, hq, hs, _, ht =>
      Quiver.Hom.toPath (⟨⟨x, hq x List.mem_cons_self⟩, hs, ht⟩ : u ⟶ v)
  | x :: y :: rest, _, u, v, hq, hs, hadj, ht =>
      let hx : x ∈ suppVars P := hq x List.mem_cons_self
      (Quiver.Hom.toPath (⟨⟨x, hx⟩, hs, rfl⟩ : u ⟶ endpointRight P x hx)).comp
        (listWalkBetween P (y :: rest) (List.cons_ne_nil y rest) (endpointRight P x hx) v
          (fun a ha ↦ hq a (List.mem_cons_of_mem x ha)) (hadj 0 (by simp)).symm
          (fun i hi ↦ hadj (i + 1) (Nat.succ_lt_succ hi)) ht)

private lemma walkLabels_listWalkBetween (P : Finset (FreeSemigroup α)) :
    ∀ (l : List α) (hl : l ≠ []) (u v : EndpointGraph P) (hq : ∀ x ∈ l, x ∈ suppVars P)
      (hs : endpointLeft P (l.head hl) (hq _ (List.head_mem hl)) = u)
      (hadj : ∀ (i : ℕ) (hi : i + 1 < l.length),
        endpointRight P (l[i]'(Nat.lt_of_succ_lt hi)) (hq _ (List.getElem_mem _)) =
          endpointLeft P (l[i + 1]'hi) (hq _ (List.getElem_mem _)))
      (ht : endpointRight P (l.getLast hl) (hq _ (List.getLast_mem hl)) = v),
      walkLabels (listWalkBetween P l hl u v hq hs hadj ht) = l
  | [_], _, _, _, _, _, _, _ => by simp [listWalkBetween]
  | x :: y :: rest, _, _, _, _, _, _, _ => by
      dsimp only [listWalkBetween]; rw [walkLabels_comp, walkLabels_toPath]
      erw [walkLabels_listWalkBetween P (y :: rest)]; rfl

section WordWalk
variable (P : Finset (FreeSemigroup α)) (u v : EndpointGraph P) (q : FreeSemigroup α)
  (hq : q.vars ⊆ suppVars P) (hs : endpointLeft P q.head
    (hq (FreeSemigroup.mem_vars.mpr (by simp [FreeSemigroup.toList_def]))) = u)
  (hadj : ∀ (i : ℕ) (hi : i + 1 < q.toList.length),
    endpointRight P (q.toList[i]'(Nat.lt_of_succ_lt hi))
      (hq (FreeSemigroup.mem_vars.mpr (List.getElem_mem (Nat.lt_of_succ_lt hi)))) =
    endpointLeft P (q.toList[i + 1]'hi) (hq (FreeSemigroup.mem_vars.mpr (List.getElem_mem hi))))
  (ht : endpointRight P q.last
    (hq (FreeSemigroup.mem_vars.mpr (FreeSemigroup.last_def _ ▸ List.getLast_mem _))) = v)

/-- Construct a walk `Path u v` in `EndpointGraph P` whose label word is `q`. -/
def wordWalkBetween : Path u v := listWalkBetween P q.toList q.toList_ne_nil u v
  (fun _ hx ↦ hq (FreeSemigroup.mem_vars.mpr hx))
  ((endpointLeft_congr (List.head_eq_getElem _ ▸ (head_eq_getElem_zero q).symm) _ _).trans hs)
  hadj ((endpointRight_congr (FreeSemigroup.last_def q).symm _ _).trans ht)
@[simp, grind =] theorem walkLabels_wordWalkBetween :
    walkLabels (wordWalkBetween P u v q hq hs hadj ht) = q.toList :=
  walkLabels_listWalkBetween P q.toList q.toList_ne_nil u v
    (fun _ hx ↦ hq (FreeSemigroup.mem_vars.mpr hx)) _ hadj _
@[simp, grind =] theorem length_wordWalkBetween :
    (wordWalkBetween P u v q hq hs hadj ht).length = q.length := by
  rw [← length_walkLabels, walkLabels_wordWalkBetween, FreeSemigroup.length_toList]
@[simp, grind =] theorem walkWord_wordWalkBetween
    (hp : 1 ≤ (wordWalkBetween P u v q hq hs hadj ht).length) :
    walkWord (wordWalkBetween P u v q hq hs hadj ht) hp = q :=
  FreeSemigroup.toList_injective (by simp)
end WordWalk

/-- Canonical `s`--`t` walk in `EndpointGraph P` traced by a monomial `w ∈ P`. -/
def monomialWalk (P : Finset (FreeSemigroup α)) {w : FreeSemigroup α} (hw : w ∈ P) :
    Path (endpointSource P) (endpointSink P) :=
  wordWalkBetween P (endpointSource P) (endpointSink P) w
    (fun _ hx ↦ mem_suppVars_iff.mpr ⟨w, hw, hx⟩) (endpointLeft_head_eq_source hw _)
    (fun _ hi ↦ endpointRight_getElem_eq_left_succ hw hi _ _) (endpointRight_last_eq_sink hw _)
theorem monomialWalk_def (P : Finset (FreeSemigroup α)) {w : FreeSemigroup α} (hw : w ∈ P) :
    monomialWalk P hw = wordWalkBetween P (endpointSource P) (endpointSink P) w
      (fun _ hx ↦ mem_suppVars_iff.mpr ⟨w, hw, hx⟩) (endpointLeft_head_eq_source hw _)
      (fun _ hi ↦ endpointRight_getElem_eq_left_succ hw hi _ _)
      (endpointRight_last_eq_sink hw _) := (rfl)
@[simp, grind =] theorem walkLabels_monomialWalk (P : Finset (FreeSemigroup α))
    {w : FreeSemigroup α} (hw : w ∈ P) : walkLabels (monomialWalk P hw) = w.toList := by
  simp [monomialWalk_def]
@[simp, grind =] theorem length_monomialWalk (P : Finset (FreeSemigroup α))
    {w : FreeSemigroup α} (hw : w ∈ P) : (monomialWalk P hw).length = w.length := by
  simp [monomialWalk_def]
theorem one_le_length_monomialWalk (P : Finset (FreeSemigroup α)) {w : FreeSemigroup α}
    (hw : w ∈ P) : 1 ≤ (monomialWalk P hw).length := by
  rw [length_monomialWalk, ← FreeSemigroup.length_toList]
  exact List.length_pos_iff_ne_nil.mpr w.toList_ne_nil
@[simp, grind =] theorem walkWord_monomialWalk (P : Finset (FreeSemigroup α))
    {w : FreeSemigroup α} (hw : w ∈ P)
    (hp : 1 ≤ (monomialWalk P hw).length := one_le_length_monomialWalk P hw) :
    walkWord (monomialWalk P hw) hp = w := by simp [monomialWalk_def]

private lemma reachable_of_mem_walkLabels {u v : EndpointGraph P} (p : Path u v) {x : α}
    (hx_lbl : x ∈ walkLabels p) (hx : x ∈ suppVars P) :
    Nonempty (Path u (endpointLeft P x hx)) ∧ Nonempty (Path (endpointRight P x hx) v) := by
  induction p with
  | nil => simp at hx_lbl
  | @cons a b p' e ih =>
    rcases e with ⟨⟨x', hx'⟩, rfl, rfl⟩
    rw [walkLabels_cons, List.mem_append, List.mem_singleton] at hx_lbl
    rcases hx_lbl with hx_prev | rfl
    · obtain ⟨⟨q₁⟩, ⟨q₂⟩⟩ := ih hx_prev; exact ⟨⟨q₁⟩, ⟨q₂.cons (endpointEdge P x' hx')⟩⟩
    · exact ⟨⟨p'⟩, ⟨Path.nil⟩⟩

/-- When `P` is nonempty, every vertex of `EndpointGraph P` lies on an `s`--`t` walk. -/
theorem endpointGraph_reachable (hP : P.Nonempty) (v : EndpointGraph P) :
    Nonempty (Path (endpointSource P) v) ∧ Nonempty (Path v (endpointSink P)) := by
  induction v using endpointGraph_ind with
  | hsource => obtain ⟨w, hw⟩ := hP; exact ⟨⟨Path.nil⟩, ⟨monomialWalk P hw⟩⟩
  | hsink => obtain ⟨w, hw⟩ := hP; exact ⟨⟨monomialWalk P hw⟩, ⟨Path.nil⟩⟩
  | hleft x hx =>
    obtain ⟨w, hw, hxw⟩ := mem_suppVars_iff.mp hx
    obtain ⟨⟨q₁⟩, ⟨q₂⟩⟩ := reachable_of_mem_walkLabels (monomialWalk P hw)
      (by rw [walkLabels_monomialWalk]; exact FreeSemigroup.mem_vars.mp hxw) hx
    exact ⟨⟨q₁⟩, ⟨(endpointEdge P x hx).toPath.comp q₂⟩⟩
  | hright x hx =>
    obtain ⟨w, hw, hxw⟩ := mem_suppVars_iff.mp hx
    obtain ⟨⟨q₁⟩, ⟨q₂⟩⟩ := reachable_of_mem_walkLabels (monomialWalk P hw)
      (by rw [walkLabels_monomialWalk]; exact FreeSemigroup.mem_vars.mp hxw) hx
    exact ⟨⟨q₁.cons (endpointEdge P x hx)⟩, ⟨q₂⟩⟩

/-- In an acyclic `EndpointGraph P` (`P.Nonempty`), every vertex lies on a simple `s`--`t` path. -/
theorem endpointGraph_exists_isSimplePath_mem (hP : P.Nonempty)
    (hacyc : ¬ HasDirectedCycle (EndpointGraph P)) (z : EndpointGraph P) :
    ∃ p : Path (endpointSource P) (endpointSink P), IsSimplePath p ∧ z ∈ p.vertices :=
  (forall_exists_isSimplePath_mem_iff_reachable hacyc (endpointSource P) (endpointSink P)).mpr
    (endpointGraph_reachable hP) z

section Functoriality
variable (hPQ : P ⊆ Q)

/-- Inclusion map on formal endpoint symbols induced by `hPQ : P ⊆ Q`. -/
def endpointSymMap : EndpointSym P → EndpointSym Q
  | .source => .source | .sink => .sink
  | .left x => .left ⟨x.1, suppVars_mono hPQ x.2⟩
  | .right x => .right ⟨x.1, suppVars_mono hPQ x.2⟩

theorem EndpointGenRel.map {a b : EndpointSym P} (h : EndpointGenRel P a b) :
    EndpointGenRel Q (endpointSymMap hPQ a) (endpointSymMap hPQ b) := by
  cases h with
  | head_source hw => exact .head_source (hPQ hw)
  | mul_adj huv => exact .mul_adj (hPQ huv)
  | last_sink hw => exact .last_sink (hPQ hw)

/-- Canonical vertex, arrow, and walk maps `EndpointGraph P → EndpointGraph Q` for `P ⊆ Q`. -/
def endpointGraphMap : EndpointGraph P → EndpointGraph Q :=
  endpointGraphLift P (fun s ↦ endpointMk Q (endpointSymMap hPQ s))
    fun _ _ h ↦ endpointMk_eq_iff.mpr (.rel _ _ (h.map hPQ))
@[simp, grind =] theorem endpointGraphMap_source :
    endpointGraphMap hPQ (endpointSource P) = endpointSource Q := (rfl)
@[simp, grind =] theorem endpointGraphMap_sink :
    endpointGraphMap hPQ (endpointSink P) = endpointSink Q := (rfl)
@[simp, grind =] theorem endpointGraphMap_left (x : α) (hx : x ∈ suppVars P) :
    endpointGraphMap hPQ (endpointLeft P x hx) = endpointLeft Q x (suppVars_mono hPQ hx) := (rfl)
@[simp, grind =] theorem endpointGraphMap_right (x : α) (hx : x ∈ suppVars P) :
    endpointGraphMap hPQ (endpointRight P x hx) = endpointRight Q x (suppVars_mono hPQ hx) := (rfl)

/-- Canonical arrow map `EndpointGraph P → EndpointGraph Q` induced by `hPQ : P ⊆ Q`. -/
def endpointGraphHomMap {u v : EndpointGraph P} (e : u ⟶ v) :
    endpointGraphMap hPQ u ⟶ endpointGraphMap hPQ v :=
  ⟨⟨e.1.1, suppVars_mono hPQ e.1.2⟩,
    (endpointGraphMap_left hPQ e.1.1 e.1.2).symm.trans (congrArg (endpointGraphMap hPQ) e.2.1),
    (endpointGraphMap_right hPQ e.1.1 e.1.2).symm.trans (congrArg (endpointGraphMap hPQ) e.2.2)⟩
@[simp] theorem endpointGraphHomMap_label {u v : EndpointGraph P} (e : u ⟶ v) :
    (endpointGraphHomMap hPQ e).1.1 = e.1.1 := (rfl)

/-- Canonical walk map `EndpointGraph P → EndpointGraph Q` induced by `hPQ : P ⊆ Q`. -/
def endpointGraphPathMap {u v : EndpointGraph P} :
    Path u v → Path (endpointGraphMap hPQ u) (endpointGraphMap hPQ v)
  | .nil => .nil | .cons p e => (endpointGraphPathMap p).cons (endpointGraphHomMap hPQ e)
@[simp, grind =] theorem endpointGraphPathMap_nil {u : EndpointGraph P} :
    endpointGraphPathMap hPQ (Path.nil : Path u u) = .nil := (rfl)
@[simp, grind =] theorem endpointGraphPathMap_cons {u v w : EndpointGraph P}
    (p : Path u v) (e : v ⟶ w) : endpointGraphPathMap hPQ (p.cons e) =
      (endpointGraphPathMap hPQ p).cons (endpointGraphHomMap hPQ e) := (rfl)
@[simp, grind =] theorem walkLabels_endpointGraphPathMap {u v : EndpointGraph P} (p : Path u v) :
    walkLabels (endpointGraphPathMap hPQ p) = walkLabels p := by
  induction p with | nil => rfl | cons _ _ ih => simp [ih]
@[simp, grind =] theorem length_endpointGraphPathMap {u v : EndpointGraph P} (p : Path u v) :
    (endpointGraphPathMap hPQ p).length = p.length := by
  rw [← length_walkLabels, walkLabels_endpointGraphPathMap, length_walkLabels]
@[simp, grind =] theorem walkWord_endpointGraphPathMap {u v : EndpointGraph P} (p : Path u v)
    (hp : 1 ≤ p.length) :
    walkWord (endpointGraphPathMap hPQ p) (by rw [length_endpointGraphPathMap]; exact hp) =
      walkWord p hp := FreeSemigroup.toList_injective (by simp)

/-- Adjoining words that already label nonempty `s`--`t` walks in `EndpointGraph P` leaves
`suppVars` unchanged and makes `endpointGraphMap hPQ` bijective. -/
theorem endpointGraphMap_bijective_of_stWalks (hwalks : ∀ q ∈ Q, q ∈ P ∨
    ∃ (p : Path (endpointSource P) (endpointSink P)) (hp : 1 ≤ p.length), walkWord p hp = q) :
    suppVars Q = suppVars P ∧ Function.Bijective (endpointGraphMap hPQ) := by
  have hsupp_sub : suppVars Q ⊆ suppVars P := fun x hx ↦ by
    obtain ⟨q, hqQ, hxq⟩ := mem_suppVars_iff.mp hx
    exact (hwalks q hqQ).elim (fun hqP ↦ mem_suppVars_iff.mpr ⟨q, hqP, hxq⟩)
      fun ⟨p, hp, hwp⟩ ↦ vars_walkWord_subset_suppVars p hp (hwp ▸ hxq)
  let invSym : EndpointSym Q → EndpointGraph P
    | .source => endpointSource P | .sink => endpointSink P
    | .left x => endpointLeft P x.1 (hsupp_sub x.2)
    | .right x => endpointRight P x.1 (hsupp_sub x.2)
  have hinv_rel : ∀ ⦃a b : EndpointSym Q⦄, EndpointGenRel Q a b → invSym a = invSym b := by
    intro a b hab
    rcases (endpointGenRel_iff_endpoints a b).mp hab with
      ⟨w, hwQ, rfl, rfl⟩ | ⟨w, hwQ, i, hi, rfl, rfl⟩ | ⟨w, hwQ, rfl, rfl⟩
    · exact (hwalks w hwQ).elim
        (fun hwP ↦ (endpointLeft_congr (head_eq_getElem_zero w).symm _ _).trans
          (endpointLeft_head_eq_source hwP))
        fun ⟨p, hp, hwp⟩ ↦ (endpointLeft_congr ((head_eq_getElem_zero w).symm.trans
          (congrArg FreeSemigroup.head hwp.symm)) _ _).trans (walkWord_endpoint_eq p hp).1
    · rcases hwalks w hwQ with hwP | ⟨p, hp, hwp⟩
      · exact endpointRight_getElem_eq_left_succ hwP hi _ _
      · exact (endpointRight_congr (by simp [hwp]) _ _).trans
          (((walkWord_endpoint_eq p hp).2.2 i (by simpa [hwp] using hi)).trans
            (endpointLeft_congr (by simp [hwp]) _ _))
    · exact (hwalks w hwQ).elim
        (fun hwP ↦ (endpointRight_congr (last_eq_getElem_sub_one w).symm _ _).trans
          (endpointRight_last_eq_sink hwP))
        fun ⟨p, hp, hwp⟩ ↦ (endpointRight_congr ((last_eq_getElem_sub_one w).symm.trans
          (congrArg FreeSemigroup.last hwp.symm)) _ _).trans (walkWord_endpoint_eq p hp).2.1
  refine ⟨Finset.Subset.antisymm hsupp_sub (suppVars_mono hPQ),
    Function.bijective_iff_has_inverse.mpr ⟨endpointGraphLift Q invSym hinv_rel,
      fun v ↦ by induction v using endpointGraph_ind <;> rfl,
      fun v ↦ by induction v using endpointGraph_ind <;> rfl⟩⟩
end Functoriality
end WalksAndReachability

/-! ### 3. Bijection between nonzero interval evaluations and strictly increasing endpoint maps -/

section EvaluationHelpers
private def leftEndInf : IntervalSemiringInf → ℕ | .zero => 0 | .interval i _ _ => i
private def rightEndInf : IntervalSemiringInf → ℕ | .zero => 0 | .interval _ j _ => j

private lemma eq_interval_ends {a : IntervalSemiringInf} (ha : a ≠ 0) :
    ∃ h : leftEndInf a < rightEndInf a,
      a = IntervalSemiringInf.interval (leftEndInf a) (rightEndInf a) h := by
  cases a with | zero => exact (ha rfl).elim | interval _ _ hij => exact ⟨hij, rfl⟩

private lemma mul_ne_zero_ends_inf {a b : IntervalSemiringInf} (hab : a * b ≠ 0) :
    a ≠ 0 ∧ b ≠ 0 ∧ rightEndInf a = leftEndInf b ∧
      leftEndInf (a * b) = leftEndInf a ∧ rightEndInf (a * b) = rightEndInf b := by
  rcases a with _ | ⟨i, j, hij⟩; · exact (hab (zero_mul b)).elim
  rcases b with _ | ⟨k, l, hkl⟩; · exact (hab (mul_zero _)).elim
  by_cases hjk : j = k
  · subst hjk; rw [IntervalSemiringInf.mul_interval_same]
    exact ⟨IntervalSemiringInf.interval_ne_zero _ _ _,
      IntervalSemiringInf.interval_ne_zero _ _ _, rfl, rfl, rfl⟩
  · rw [IntervalSemiringInf.mul_interval_of_ne hij hkl hjk] at hab; exact (hab rfl).elim

private lemma lift_ne_zero_ends_inf {α : Type*} [DecidableEq α] (u : α → IntervalSemiringInf)
    (w : FreeSemigroup α) (hw : FreeSemigroup.lift u w ≠ 0) :
    (∀ x ∈ w.vars, u x ≠ 0) ∧ leftEndInf (FreeSemigroup.lift u w) = leftEndInf (u w.head) ∧
      rightEndInf (FreeSemigroup.lift u w) = rightEndInf (u w.last) := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a =>
    rw [FreeSemigroup.lift_of] at hw ⊢
    exact ⟨fun x hx ↦ by rw [FreeSemigroup.vars_of, Finset.mem_singleton] at hx; exact hx ▸ hw,
      rfl, rfl⟩
  | ih2 a y _ ihy =>
    rw [FreeSemigroup.lift_of_mul] at hw ⊢
    obtain ⟨ha, hy, _, hl, hr⟩ := mul_ne_zero_ends_inf hw; obtain ⟨hy_vars, _, hyr⟩ := ihy hy
    refine ⟨fun x hx ↦ ?_, hl, hr.trans hyr⟩
    rw [FreeSemigroup.vars_mul, FreeSemigroup.vars_of, Finset.mem_union, Finset.mem_singleton] at hx
    exact hx.elim (fun h ↦ h ▸ ha) (hy_vars x)

private lemma lift_mul_ne_zero_adj_inf {α : Type*} (u : α → IntervalSemiringInf)
    (w₁ w₂ : FreeSemigroup α) (h : FreeSemigroup.lift u (w₁ * w₂) ≠ 0) :
    rightEndInf (u w₁.last) = leftEndInf (u w₂.head) := by
  classical
  rw [map_mul] at h; obtain ⟨h₁, h₂, hmid, -, -⟩ := mul_ne_zero_ends_inf h
  exact (lift_ne_zero_ends_inf u w₁ h₁).2.2.symm.trans
    (hmid.trans (lift_ne_zero_ends_inf u w₂ h₂).2.1)

private lemma eq_polyEval_of_ne_zero_inf {α : Type*} {P : Finset (FreeSemigroup α)}
    (hP : P.Nonempty) {u : α → IntervalSemiringInf} (hne : polyEval P hP u ≠ 0)
    {w : FreeSemigroup α} (hw : w ∈ P) : FreeSemigroup.lift u w = polyEval P hP u := by
  have hle := natLE_iff.mp (natLE_polyEval_of_mem hP hw u)
  by_contra h; rw [IntervalSemiringInf.add_eq_of_ne h] at hle; exact hne hle.symm

private lemma map_polyEval_intervalFinToInf {α : Type*} (P : Finset (FreeSemigroup α))
    (hP : P.Nonempty) (m : ℕ) (v : α → IntervalSemiringFin m) :
    intervalFinToInfEmbedding m (polyEval P hP v) =
      polyEval P hP (fun a ↦ intervalFinToInfEmbedding m (v a)) := by
  rw [← realize_polyTerm, ← realize_polyTerm,
    ← HomClass.realize_term (intervalFinToInfEmbedding m)]; rfl

private lemma rightEndInf_intervalFinToInf_le {m : ℕ} (a : IntervalSemiringFin m) :
    leftEndInf (intervalFinToInfEmbedding m a) ≤ m ∧
      rightEndInf (intervalFinToInfEmbedding m a) ≤ m := by
  rcases a with _ | ⟨i, j, hij, hjm⟩
  · change leftEndInf (intervalFinToInfEmbedding m 0) ≤ m ∧
      rightEndInf (intervalFinToInfEmbedding m 0) ≤ m; simp [leftEndInf, rightEndInf]
  · simp only [intervalFinToInfEmbedding_interval, leftEndInf, rightEndInf]; omega
end EvaluationHelpers

section EvaluationBijection
variable {α : Type*} [DecidableEq α] {P : Finset (FreeSemigroup α)}

/-- Strict monotonicity and `m`-admissibility on `EndpointGraph P`. -/
theorem isStrictlyIncreasing_endpointGraph_iff (f : EndpointGraph P → ℕ) :
    IsStrictlyIncreasing (EndpointGraph P) f ↔
      ∀ (x : α) (hx : x ∈ suppVars P), f (endpointLeft P x hx) < f (endpointRight P x hx) := by
  rw [isStrictlyIncreasing_iff]
  exact ⟨fun hf x hx ↦ hf ⟨endpointEdge P x hx⟩, fun hf _ _ ⟨⟨⟨x, hx⟩, h1, h2⟩⟩ ↦ h1 ▸ h2 ▸ hf x hx⟩

theorem isAdmissibleMap_endpointGraph_iff (m : ℕ) (f : EndpointGraph P → ℕ) :
    IsAdmissibleMap (EndpointGraph P) m f ↔ (∀ v : EndpointGraph P, f v ≤ m) ∧
      ∀ (x : α) (hx : x ∈ suppVars P), f (endpointLeft P x hx) < f (endpointRight P x hx) :=
  (isAdmissibleMap_iff (EndpointGraph P) m f).trans
    (and_congr_right' (isStrictlyIncreasing_endpointGraph_iff f))

theorem endpointSource_lt_endpointSink_of_strictlyIncreasing (hP : P.Nonempty)
    {f : EndpointGraph P → ℕ} (hf : IsStrictlyIncreasing (EndpointGraph P) f) :
    f (endpointSource P) < f (endpointSink P) := by
  obtain ⟨w, hw⟩ := hP; have := hf.le_add_length_of_path (monomialWalk P hw)
  have := one_le_length_monomialWalk P hw; omega

/-- Semantic evaluation of `P` restricted to `suppVars P`, extending outside by `0`. -/
def polyEvalRestricted {S : Type*} [AddIdempSemiring S] [Zero S]
    (P : Finset (FreeSemigroup α)) (hP : P.Nonempty) (v : suppVars P → S) : S :=
  polyEval P hP (fun a ↦ if ha : a ∈ suppVars P then v ⟨a, ha⟩ else 0)
theorem polyEvalRestricted_def {S : Type*} [AddIdempSemiring S] [Zero S]
    (P : Finset (FreeSemigroup α)) (hP : P.Nonempty) (v : suppVars P → S) :
    polyEvalRestricted P hP v =
      polyEval P hP (fun a ↦ if ha : a ∈ suppVars P then v ⟨a, ha⟩ else 0) := (rfl)
theorem polyEval_eq_polyEvalRestricted {S : Type*} [AddIdempSemiring S] [Zero S]
    (P : Finset (FreeSemigroup α)) (hP : P.Nonempty) (v : α → S) :
    polyEval P hP v = polyEvalRestricted P hP (fun x ↦ v x.1) :=
  polyEval_eq_of_eq_on_suppVars P hP fun a ha ↦ by simp only [ha, ↓reduceDIte]

/-- Walk evaluation formula in `IntervalSemiringInf` and `IntervalSemiringFin m`. -/
theorem lift_walkWord_intervalInf_of_eq_on_suppVars {f : EndpointGraph P → ℕ}
    (hf : IsStrictlyIncreasing (EndpointGraph P) f) {v : α → IntervalSemiringInf}
    (hv : ∀ (x : α) (hx : x ∈ suppVars P),
      v x = IntervalSemiringInf.interval (f (endpointLeft P x hx)) (f (endpointRight P x hx))
        (hf.apply_of_hom (endpointEdge P x hx)))
    {u z : EndpointGraph P} (p : Path u z) (hp : 1 ≤ p.length) :
    FreeSemigroup.lift v (walkWord p hp) =
      IntervalSemiringInf.interval (f u) (f z) (by have := hf.le_add_length_of_path p; omega) := by
  induction p with
  | nil => simp at hp
  | @cons w y p' e ih =>
    cases p' with
    | nil =>
      change FreeSemigroup.lift v (walkWord e.toPath hp) = _
      rw [walkWord_toPath e hp, FreeSemigroup.lift_of, hv e.1.1 e.1.2]
      exact IntervalSemiringInf.interval_inj.mpr ⟨congrArg f e.2.1, congrArg f e.2.2⟩
    | cons p'' e' =>
      have hp' : 1 ≤ (p''.cons e').length := by simp
      rw [walkWord_cons (p''.cons e') e hp', map_mul, FreeSemigroup.lift_of, ih hp',
        hv e.1.1 e.1.2, IntervalSemiringInf.mul_interval_of_eq _ _ (congrArg f e.2.1).symm]
      exact IntervalSemiringInf.interval_inj.mpr ⟨rfl, congrArg f e.2.2⟩

theorem lift_walkWord_intervalFin_of_eq_on_suppVars {m : ℕ} {f : EndpointGraph P → ℕ}
    (hf : IsAdmissibleMap (EndpointGraph P) m f) {v : α → IntervalSemiringFin m}
    (hv : ∀ (x : α) (hx : x ∈ suppVars P),
      v x = IntervalSemiringFin.interval (f (endpointLeft P x hx)) (f (endpointRight P x hx))
        (hf.isStrictlyIncreasing.apply_of_hom (endpointEdge P x hx)) (hf.le _))
    {u z : EndpointGraph P} (p : Path u z) (hp : 1 ≤ p.length) :
    FreeSemigroup.lift v (walkWord p hp) =
      IntervalSemiringFin.interval (f u) (f z)
        (by have := hf.isStrictlyIncreasing.le_add_length_of_path p; omega) (hf.le z) := by
  have hmap : intervalFinToInfEmbedding m (FreeSemigroup.lift v (walkWord p hp)) =
      FreeSemigroup.lift (fun a ↦ intervalFinToInfEmbedding m (v a)) (walkWord p hp) := by
    rw [← FreeSemigroup.realize_toTerm, ← FreeSemigroup.realize_toTerm,
      ← HomClass.realize_term (intervalFinToInfEmbedding m)]; rfl
  rw [← (intervalFinToInfEmbedding m).injective.eq_iff, hmap, intervalFinToInfEmbedding_interval]
  exact lift_walkWord_intervalInf_of_eq_on_suppVars hf.isStrictlyIncreasing
    (fun x hx ↦ by simp [hv x hx]) p hp

private lemma polyEval_intervalInf_of_map (hP : P.Nonempty) {f : EndpointGraph P → ℕ}
    (hf : IsStrictlyIncreasing (EndpointGraph P) f) {v : α → IntervalSemiringInf}
    (hv : ∀ (x : α) (hx : x ∈ suppVars P),
      v x = IntervalSemiringInf.interval (f (endpointLeft P x hx)) (f (endpointRight P x hx))
        (hf.apply_of_hom (endpointEdge P x hx))) :
    polyEval P hP v = IntervalSemiringInf.interval (f (endpointSource P)) (f (endpointSink P))
      (endpointSource_lt_endpointSink_of_strictlyIncreasing hP hf) := by
  rw [polyEval_def]
  have hconst : ∀ w ∈ P, FreeSemigroup.lift v w = IntervalSemiringInf.interval
      (f (endpointSource P)) (f (endpointSink P))
      (endpointSource_lt_endpointSink_of_strictlyIncreasing hP hf) := fun w hw ↦ by
    have hwalk := lift_walkWord_intervalInf_of_eq_on_suppVars hf hv (monomialWalk P hw)
      (one_le_length_monomialWalk P hw)
    rwa [walkWord_monomialWalk] at hwalk
  refine (AddIdempSemiring.finsetSum_congr hP hP rfl hconst).trans ?_
  exact natLE_antisymm ((finsetSum_natLE_iff hP _).mpr fun _ _ ↦ natLE_refl _)
    (natLE_finsetSum hP (fun _ ↦ _) hP.choose_spec)

private lemma polyEval_intervalFin_of_map (hP : P.Nonempty) {m : ℕ} {f : EndpointGraph P → ℕ}
    (hf : IsAdmissibleMap (EndpointGraph P) m f) {v : α → IntervalSemiringFin m}
    (hv : ∀ (x : α) (hx : x ∈ suppVars P),
      v x = IntervalSemiringFin.interval (f (endpointLeft P x hx)) (f (endpointRight P x hx))
        (hf.isStrictlyIncreasing.apply_of_hom (endpointEdge P x hx)) (hf.le _)) :
    polyEval P hP v = IntervalSemiringFin.interval (f (endpointSource P)) (f (endpointSink P))
      (endpointSource_lt_endpointSink_of_strictlyIncreasing hP hf.isStrictlyIncreasing)
      (hf.le _) := by
  rw [← (intervalFinToInfEmbedding m).injective.eq_iff, map_polyEval_intervalFinToInf,
    intervalFinToInfEmbedding_interval]
  exact polyEval_intervalInf_of_map hP hf.isStrictlyIncreasing fun x hx ↦ by simp [hv x hx]

private def mapOfNonzeroInf (P : Finset (FreeSemigroup α)) (hP : P.Nonempty)
    (v : suppVars P → IntervalSemiringInf) (hne : polyEvalRestricted P hP v ≠ 0) :
    EndpointGraph P → ℕ :=
  let u : α → IntervalSemiringInf := fun a ↦ if ha : a ∈ suppVars P then v ⟨a, ha⟩ else 0
  have hne' : polyEval P hP u ≠ 0 := by rwa [← polyEvalRestricted_def]
  endpointGraphLift P
    (fun | .source => leftEndInf (polyEval P hP u) | .sink => rightEndInf (polyEval P hP u)
         | .left x => leftEndInf (u x.1) | .right x => rightEndInf (u x.1))
    (fun a b hab ↦ by
      cases hab with
      | @head_source w hw =>
        have hw_eq := eq_polyEval_of_ne_zero_inf hP hne' hw
        exact (lift_ne_zero_ends_inf u w (hw_eq.symm ▸ hne')).2.1.symm.trans
          (congrArg leftEndInf hw_eq)
      | @mul_adj w₁ w₂ huv =>
        exact lift_mul_ne_zero_adj_inf u w₁ w₂
          ((eq_polyEval_of_ne_zero_inf hP hne' huv).symm ▸ hne')
      | @last_sink w hw =>
        have hw_eq := eq_polyEval_of_ne_zero_inf hP hne' hw
        exact (lift_ne_zero_ends_inf u w (hw_eq.symm ▸ hne')).2.2.symm.trans
          (congrArg rightEndInf hw_eq))

private lemma mapOfNonzeroInf_strictlyIncreasing (P : Finset (FreeSemigroup α)) (hP : P.Nonempty)
    (v : suppVars P → IntervalSemiringInf) (hne : polyEvalRestricted P hP v ≠ 0) :
    IsStrictlyIncreasing (EndpointGraph P) (mapOfNonzeroInf P hP v hne) ∧
      ∀ x : suppVars P, v x ≠ 0 := by
  let u : α → IntervalSemiringInf := fun a ↦ if ha : a ∈ suppVars P then v ⟨a, ha⟩ else 0
  have hne' : polyEval P hP u ≠ 0 := by rwa [← polyEvalRestricted_def]
  have hvar_ne : ∀ x : suppVars P, v x ≠ 0 := fun ⟨x, hx⟩ ↦ by
    obtain ⟨w, hw, hxw⟩ := mem_suppVars_iff.mp hx
    simpa only [u, hx, ↓reduceDIte] using
      (lift_ne_zero_ends_inf u w ((eq_polyEval_of_ne_zero_inf hP hne' hw).symm ▸ hne')).1 x hxw
  refine ⟨(isStrictlyIncreasing_endpointGraph_iff _).mpr fun x hx ↦ ?_, hvar_ne⟩
  change leftEndInf (if ha : x ∈ suppVars P then v ⟨x, ha⟩ else 0) <
    rightEndInf (if ha : x ∈ suppVars P then v ⟨x, ha⟩ else 0)
  simp only [hx, ↓reduceDIte]; exact (eq_interval_ends (hvar_ne ⟨x, hx⟩)).1

private def infValOfMap (P : Finset (FreeSemigroup α))
    (f : { f : EndpointGraph P → ℕ // IsStrictlyIncreasing (EndpointGraph P) f })
    (x : suppVars P) : IntervalSemiringInf :=
  IntervalSemiringInf.interval (f.1 (endpointLeft P x.1 x.2)) (f.1 (endpointRight P x.1 x.2))
    (f.2.apply_of_hom (endpointEdge P x.1 x.2))

private lemma polyEvalRestricted_infValOfMap (P : Finset (FreeSemigroup α)) (hP : P.Nonempty)
    (f : { f : EndpointGraph P → ℕ // IsStrictlyIncreasing (EndpointGraph P) f }) :
    polyEvalRestricted P hP (infValOfMap P f) =
      IntervalSemiringInf.interval (f.1 (endpointSource P)) (f.1 (endpointSink P))
        (endpointSource_lt_endpointSink_of_strictlyIncreasing hP f.2) :=
  polyEval_intervalInf_of_map hP f.2 fun x hx ↦ by simp only [hx, ↓reduceDIte]; rfl

/-- Bundled bijection between nonzero restricted evaluations of `P` in `IntervalSemiringInf` and
strictly increasing maps `EndpointGraph P → ℕ`. -/
noncomputable def nonzeroEvalInfEquiv (P : Finset (FreeSemigroup α)) (hP : P.Nonempty) :
    { v : suppVars P → IntervalSemiringInf // polyEvalRestricted P hP v ≠ 0 } ≃
      { f : EndpointGraph P → ℕ // IsStrictlyIncreasing (EndpointGraph P) f } where
  toFun v := ⟨mapOfNonzeroInf P hP v.1 v.2, (mapOfNonzeroInf_strictlyIncreasing P hP v.1 v.2).1⟩
  invFun f := ⟨infValOfMap P f, polyEvalRestricted_infValOfMap P hP f ▸
    IntervalSemiringInf.interval_ne_zero _ _ _⟩
  left_inv v := Subtype.ext (funext fun x ↦ by
    obtain ⟨_, hx_eq⟩ := eq_interval_ends ((mapOfNonzeroInf_strictlyIncreasing P hP v.1 v.2).2 x)
    refine (IntervalSemiringInf.interval_inj.mpr ⟨?_, ?_⟩).trans hx_eq.symm
    · change leftEndInf (if ha : x.1 ∈ suppVars P then v.1 ⟨x.1, ha⟩ else 0) = _
      simp only [x.2, ↓reduceDIte]
    · change rightEndInf (if ha : x.1 ∈ suppVars P then v.1 ⟨x.1, ha⟩ else 0) = _
      simp only [x.2, ↓reduceDIte])
  right_inv f := Subtype.ext (funext fun z ↦ by
    induction z using endpointGraph_ind with
    | hsource =>
      change leftEndInf (polyEval P hP _) = _
      rw [← polyEvalRestricted_def, polyEvalRestricted_infValOfMap]; rfl
    | hsink =>
      change rightEndInf (polyEval P hP _) = _
      rw [← polyEvalRestricted_def, polyEvalRestricted_infValOfMap]; rfl
    | hleft x hx =>
      change leftEndInf (if ha : x ∈ suppVars P then infValOfMap P f ⟨x, ha⟩ else 0) = _
      simp only [hx, ↓reduceDIte]; rfl
    | hright x hx =>
      change rightEndInf (if ha : x ∈ suppVars P then infValOfMap P f ⟨x, ha⟩ else 0) = _
      simp only [hx, ↓reduceDIte]; rfl)

@[simp] theorem nonzeroEvalInfEquiv_symm_apply (P : Finset (FreeSemigroup α)) (hP : P.Nonempty)
    (f : { f : EndpointGraph P → ℕ // IsStrictlyIncreasing (EndpointGraph P) f })
    (x : suppVars P) :
    ((nonzeroEvalInfEquiv P hP).symm f).1 x =
      IntervalSemiringInf.interval (f.1 (endpointLeft P x.1 x.2))
        (f.1 (endpointRight P x.1 x.2)) (f.2.apply_of_hom (endpointEdge P x.1 x.2)) := (rfl)

@[simp] theorem polyEvalRestricted_nonzeroEvalInfEquiv_symm (P : Finset (FreeSemigroup α))
    (hP : P.Nonempty)
    (f : { f : EndpointGraph P → ℕ // IsStrictlyIncreasing (EndpointGraph P) f }) :
    polyEvalRestricted P hP ((nonzeroEvalInfEquiv P hP).symm f).1 =
      IntervalSemiringInf.interval (f.1 (endpointSource P)) (f.1 (endpointSink P))
        (endpointSource_lt_endpointSink_of_strictlyIncreasing hP f.2) :=
  polyEvalRestricted_infValOfMap P hP f

/-- Full evaluation characterization of `polyEval P hP v ≠ 0` in `IntervalSemiringInf`. -/
theorem polyEval_intervalInf_ne_zero_iff (hP : P.Nonempty) (v : α → IntervalSemiringInf) :
    polyEval P hP v ≠ 0 ↔
      ∃ (f : EndpointGraph P → ℕ) (hf : IsStrictlyIncreasing (EndpointGraph P) f)
        (hst : f (endpointSource P) < f (endpointSink P)),
        (∀ (x : α) (hx : x ∈ suppVars P),
          v x = IntervalSemiringInf.interval (f (endpointLeft P x hx))
            (f (endpointRight P x hx)) (hf.apply_of_hom (endpointEdge P x hx))) ∧
        polyEval P hP v =
          IntervalSemiringInf.interval (f (endpointSource P)) (f (endpointSink P)) hst := by
  refine ⟨fun hne ↦ ?_, fun ⟨_, _, _, _, heval⟩ ↦
    heval ▸ IntervalSemiringInf.interval_ne_zero _ _ _⟩
  have hne' : polyEvalRestricted P hP (fun x ↦ v x.1) ≠ 0 := by
    rwa [← polyEval_eq_polyEvalRestricted]
  let f := nonzeroEvalInfEquiv P hP ⟨fun x ↦ v x.1, hne'⟩
  have hback := congrArg Subtype.val ((nonzeroEvalInfEquiv P hP).symm_apply_apply ⟨_, hne'⟩)
  have hv : ∀ (x : α) (hx : x ∈ suppVars P),
      v x = IntervalSemiringInf.interval (f.1 (endpointLeft P x hx)) (f.1 (endpointRight P x hx))
        (f.2.apply_of_hom (endpointEdge P x hx)) := fun x hx ↦
    ((nonzeroEvalInfEquiv_symm_apply P hP f ⟨x, hx⟩).symm.trans (congrFun hback ⟨x, hx⟩)).symm
  exact ⟨f.1, f.2, endpointSource_lt_endpointSink_of_strictlyIncreasing hP f.2, hv,
    polyEval_intervalInf_of_map hP f.2 hv⟩

private lemma polyEvalRestricted_intervalFinToInf (P : Finset (FreeSemigroup α))
    (hP : P.Nonempty) (m : ℕ) (v : suppVars P → IntervalSemiringFin m) :
    polyEvalRestricted P hP (fun x ↦ intervalFinToInfEmbedding m (v x)) =
      intervalFinToInfEmbedding m (polyEvalRestricted P hP v) := by
  rw [polyEvalRestricted_def, polyEvalRestricted_def, map_polyEval_intervalFinToInf]
  congr 1; funext a; split_ifs <;> simp

private def finValOfMap (P : Finset (FreeSemigroup α)) (m : ℕ)
    (f : { f : EndpointGraph P → ℕ // IsAdmissibleMap (EndpointGraph P) m f })
    (x : suppVars P) : IntervalSemiringFin m :=
  IntervalSemiringFin.interval (f.1 (endpointLeft P x.1 x.2)) (f.1 (endpointRight P x.1 x.2))
    (f.2.isStrictlyIncreasing.apply_of_hom (endpointEdge P x.1 x.2)) (f.2.le _)

private lemma polyEvalRestricted_finValOfMap (P : Finset (FreeSemigroup α)) (hP : P.Nonempty)
    (m : ℕ) (f : { f : EndpointGraph P → ℕ // IsAdmissibleMap (EndpointGraph P) m f }) :
    polyEvalRestricted P hP (finValOfMap P m f) =
      IntervalSemiringFin.interval (f.1 (endpointSource P)) (f.1 (endpointSink P))
        (endpointSource_lt_endpointSink_of_strictlyIncreasing hP f.2.isStrictlyIncreasing)
        (f.2.le _) :=
  polyEval_intervalFin_of_map hP f.2 fun x hx ↦ by simp only [hx, ↓reduceDIte]; rfl

private lemma lift_intervalFinToInf_ne_zero {P : Finset (FreeSemigroup α)} (hP : P.Nonempty)
    {m : ℕ} (v : { v : suppVars P → IntervalSemiringFin m // polyEvalRestricted P hP v ≠ 0 }) :
    polyEvalRestricted P hP (fun x ↦ intervalFinToInfEmbedding m (v.1 x)) ≠ 0 := by
  rw [polyEvalRestricted_intervalFinToInf]
  exact fun h0 ↦ v.2 ((intervalFinToInfEmbedding m).injective
    (h0.trans (intervalFinToInfEmbedding_zero m).symm))

/-- Bundled bijection between nonzero restricted evaluations of `P` in `IntervalSemiringFin m`
(`A_m`) and `m`-admissible maps `EndpointGraph P → ℕ`. -/
noncomputable def nonzeroEvalFinEquiv (P : Finset (FreeSemigroup α)) (hP : P.Nonempty) (m : ℕ) :
    { v : suppVars P → IntervalSemiringFin m // polyEvalRestricted P hP v ≠ 0 } ≃
      { f : EndpointGraph P → ℕ // IsAdmissibleMap (EndpointGraph P) m f } where
  toFun v :=
    let vInf : suppVars P → IntervalSemiringInf := fun x ↦ intervalFinToInfEmbedding m (v.1 x)
    let hneInf := lift_intervalFinToInf_ne_zero hP v
    let f := nonzeroEvalInfEquiv P hP ⟨vInf, hneInf⟩
    ⟨f.1, (isAdmissibleMap_iff _ m f.1).mpr ⟨fun z ↦ by
      change mapOfNonzeroInf P hP vInf hneInf z ≤ m
      induction z using endpointGraph_ind with
      | hsource =>
        change leftEndInf (polyEval P hP _) ≤ m
        rw [← polyEvalRestricted_def, polyEvalRestricted_intervalFinToInf]
        exact (rightEndInf_intervalFinToInf_le _).1
      | hsink =>
        change rightEndInf (polyEval P hP _) ≤ m
        rw [← polyEvalRestricted_def, polyEvalRestricted_intervalFinToInf]
        exact (rightEndInf_intervalFinToInf_le _).2
      | hleft x hx =>
        change leftEndInf (if ha : x ∈ suppVars P then vInf ⟨x, ha⟩ else 0) ≤ m
        simp only [hx, ↓reduceDIte]; exact (rightEndInf_intervalFinToInf_le (v.1 ⟨x, hx⟩)).1
      | hright x hx =>
        change rightEndInf (if ha : x ∈ suppVars P then vInf ⟨x, ha⟩ else 0) ≤ m
        simp only [hx, ↓reduceDIte]; exact (rightEndInf_intervalFinToInf_le (v.1 ⟨x, hx⟩)).2,
      f.2⟩⟩
  invFun f := ⟨finValOfMap P m f, polyEvalRestricted_finValOfMap P hP m f ▸
    IntervalSemiringFin.interval_ne_zero _ _ _ _⟩
  left_inv v := Subtype.ext (funext fun x ↦ (intervalFinToInfEmbedding m).injective (by
    have hback := congrFun (congrArg Subtype.val ((nonzeroEvalInfEquiv P hP).symm_apply_apply
      ⟨_, lift_intervalFinToInf_ne_zero hP v⟩)) x
    dsimp only [finValOfMap]; rwa [intervalFinToInfEmbedding_interval]))
  right_inv f := Subtype.ext (by
    have hneInf : polyEvalRestricted P hP
        (fun x ↦ intervalFinToInfEmbedding m (finValOfMap P m f x)) ≠ 0 := by
      rw [polyEvalRestricted_intervalFinToInf, polyEvalRestricted_finValOfMap]
      simp [IntervalSemiringInf.interval_ne_zero]
    have hcongr : (⟨fun x ↦ intervalFinToInfEmbedding m (finValOfMap P m f x), hneInf⟩ :
        { v : suppVars P → IntervalSemiringInf // polyEvalRestricted P hP v ≠ 0 }) =
        ((nonzeroEvalInfEquiv P hP).symm ⟨f.1, f.2.isStrictlyIncreasing⟩) :=
      Subtype.ext (funext fun _ ↦ intervalFinToInfEmbedding_interval m _ _ _ _)
    change (nonzeroEvalInfEquiv P hP ⟨_, hneInf⟩).1 = f.1; rw [hcongr]
    exact congrArg Subtype.val
      ((nonzeroEvalInfEquiv P hP).apply_symm_apply ⟨f.1, f.2.isStrictlyIncreasing⟩))

@[simp] theorem nonzeroEvalFinEquiv_symm_apply (P : Finset (FreeSemigroup α)) (hP : P.Nonempty)
    (m : ℕ) (f : { f : EndpointGraph P → ℕ // IsAdmissibleMap (EndpointGraph P) m f })
    (x : suppVars P) :
    ((nonzeroEvalFinEquiv P hP m).symm f).1 x =
      IntervalSemiringFin.interval (f.1 (endpointLeft P x.1 x.2))
        (f.1 (endpointRight P x.1 x.2))
        (f.2.isStrictlyIncreasing.apply_of_hom (endpointEdge P x.1 x.2)) (f.2.le _) := (rfl)

@[simp] theorem polyEvalRestricted_nonzeroEvalFinEquiv_symm (P : Finset (FreeSemigroup α))
    (hP : P.Nonempty) (m : ℕ)
    (f : { f : EndpointGraph P → ℕ // IsAdmissibleMap (EndpointGraph P) m f }) :
    polyEvalRestricted P hP ((nonzeroEvalFinEquiv P hP m).symm f).1 =
      IntervalSemiringFin.interval (f.1 (endpointSource P)) (f.1 (endpointSink P))
        (endpointSource_lt_endpointSink_of_strictlyIncreasing hP f.2.isStrictlyIncreasing)
        (f.2.le _) :=
  polyEvalRestricted_finValOfMap P hP m f

/-- Full evaluation characterization of `polyEval P hP v ≠ 0` in `IntervalSemiringFin m`. -/
theorem polyEval_intervalFin_ne_zero_iff (hP : P.Nonempty) {m : ℕ}
    (v : α → IntervalSemiringFin m) :
    polyEval P hP v ≠ 0 ↔
      ∃ (f : EndpointGraph P → ℕ) (hf : IsAdmissibleMap (EndpointGraph P) m f)
        (hst : f (endpointSource P) < f (endpointSink P)),
        (∀ (x : α) (hx : x ∈ suppVars P),
          v x = IntervalSemiringFin.interval (f (endpointLeft P x hx))
            (f (endpointRight P x hx))
            (hf.isStrictlyIncreasing.apply_of_hom (endpointEdge P x hx)) (hf.le _)) ∧
        polyEval P hP v =
          IntervalSemiringFin.interval (f (endpointSource P)) (f (endpointSink P))
            hst (hf.le _) := by
  refine ⟨fun hne ↦ ?_, fun ⟨_, _, _, _, heval⟩ ↦
    heval ▸ IntervalSemiringFin.interval_ne_zero _ _ _ _⟩
  have hne' : polyEvalRestricted P hP (fun x ↦ v x.1) ≠ 0 := by
    rwa [← polyEval_eq_polyEvalRestricted]
  let f := nonzeroEvalFinEquiv P hP m ⟨fun x ↦ v x.1, hne'⟩
  have hback := congrArg Subtype.val ((nonzeroEvalFinEquiv P hP m).symm_apply_apply ⟨_, hne'⟩)
  have hv : ∀ (x : α) (hx : x ∈ suppVars P),
      v x = IntervalSemiringFin.interval (f.1 (endpointLeft P x hx)) (f.1 (endpointRight P x hx))
        (f.2.isStrictlyIncreasing.apply_of_hom (endpointEdge P x hx)) (f.2.le _) := fun x hx ↦
    ((nonzeroEvalFinEquiv_symm_apply P hP m f ⟨x, hx⟩).symm.trans (congrFun hback ⟨x, hx⟩)).symm
  exact ⟨f.1, f.2, endpointSource_lt_endpointSink_of_strictlyIncreasing hP f.2.isStrictlyIncreasing,
    hv, polyEval_intervalFin_of_map hP f.2 hv⟩

private lemma lift_intervalInf_of_adj {f : EndpointGraph P → ℕ}
    (hf : IsStrictlyIncreasing (EndpointGraph P) f) {v : α → IntervalSemiringInf}
    (hv : ∀ (x : α) (hx : x ∈ suppVars P),
      v x = IntervalSemiringInf.interval (f (endpointLeft P x hx)) (f (endpointRight P x hx))
        (hf.apply_of_hom (endpointEdge P x hx))) :
    ∀ (w : FreeSemigroup α) (hw : w.vars ⊆ suppVars P), (∀ (i : ℕ) (hi : i + 1 < w.toList.length),
      f (endpointRight P (w.toList[i]'(Nat.lt_of_succ_lt hi))
          (hw (FreeSemigroup.mem_vars.mpr (List.getElem_mem _)))) =
      f (endpointLeft P (w.toList[i + 1]'hi)
          (hw (FreeSemigroup.mem_vars.mpr (List.getElem_mem hi))))) →
      ∃ hlt : f (endpointLeft P w.head
          (hw (FreeSemigroup.mem_vars.mpr (by simp [FreeSemigroup.toList_def])))) <
        f (endpointRight P w.last
          (hw (FreeSemigroup.mem_vars.mpr (FreeSemigroup.last_def _ ▸ List.getLast_mem _)))),
        FreeSemigroup.lift v w = IntervalSemiringInf.interval
          (f (endpointLeft P w.head
            (hw (FreeSemigroup.mem_vars.mpr (by simp [FreeSemigroup.toList_def])))))
          (f (endpointRight P w.last
            (hw (FreeSemigroup.mem_vars.mpr (FreeSemigroup.last_def _ ▸ List.getLast_mem _)))))
          hlt := by
  intro w; induction w using FreeSemigroup.recOnMul with
  | ih1 x =>
    intro hw _; have hx : x ∈ suppVars P := hw (by simp)
    exact ⟨hf.apply_of_hom (endpointEdge P x hx), hv x hx⟩
  | ih2 x y _ ihy =>
    intro hw hadj
    have hx : x ∈ suppVars P := hw (by simp)
    have hsub : y.vars ⊆ suppVars P := fun a ha ↦ hw (by simp [ha])
    have hyhead : y.head ∈ suppVars P :=
      hsub (FreeSemigroup.mem_vars.mpr (by simp [FreeSemigroup.toList_def]))
    obtain ⟨hlty, hvaly⟩ := ihy hsub fun i hi ↦ by
      have hi' : (i + 1) + 1 < (FreeSemigroup.of x * y).toList.length := by
        simpa [FreeSemigroup.toList_mul] using Nat.succ_lt_succ hi
      simpa [FreeSemigroup.toList_mul] using hadj (i + 1) hi'
    have hmid : f (endpointRight P x hx) = f (endpointLeft P y.head hyhead) := by
      have hylen : 0 < y.length := by
        rw [← FreeSemigroup.length_toList]; exact List.length_pos_iff_ne_nil.mpr y.toList_ne_nil
      simpa [FreeSemigroup.toList_mul, ← head_eq_getElem_zero] using
        hadj 0 (by simp [FreeSemigroup.toList_mul]; omega)
    refine ⟨(hf.apply_of_hom (endpointEdge P x hx)).trans (hmid.symm ▸ hlty), ?_⟩
    rw [FreeSemigroup.lift_of_mul, hv x hx, hvaly, IntervalSemiringInf.mul_interval_of_eq _ _ hmid]
    exact IntervalSemiringInf.interval_inj.mpr
      ⟨rfl, congrArg f (endpointRight_congr (FreeSemigroup.last_mul _ _).symm _ _)⟩

/-- Under the evaluation induced by `f : EndpointGraph P → ℕ`, `q` evaluates to `[f(s), f(t)]`
in `IntervalSemiringInf` and `IntervalSemiringFin m` iff endpoint conditions hold along `q`. -/
theorem lift_eq_intervalInf_iff_endpoint_eq (hP : P.Nonempty) {f : EndpointGraph P → ℕ}
    (hf : IsStrictlyIncreasing (EndpointGraph P) f) {v : α → IntervalSemiringInf}
    (hv : ∀ (x : α) (hx : x ∈ suppVars P),
      v x = IntervalSemiringInf.interval (f (endpointLeft P x hx)) (f (endpointRight P x hx))
        (hf.apply_of_hom (endpointEdge P x hx)))
    {q : FreeSemigroup α} (hq : q.vars ⊆ suppVars P) : FreeSemigroup.lift v q =
      IntervalSemiringInf.interval (f (endpointSource P)) (f (endpointSink P))
        (endpointSource_lt_endpointSink_of_strictlyIncreasing hP hf) ↔
      f (endpointLeft P q.head
          (hq (FreeSemigroup.mem_vars.mpr (by simp [FreeSemigroup.toList_def])))) =
        f (endpointSource P) ∧
      (∀ (i : ℕ) (hi : i + 1 < q.toList.length),
        f (endpointRight P (q.toList[i]'(Nat.lt_of_succ_lt hi))
            (hq (FreeSemigroup.mem_vars.mpr (List.getElem_mem (Nat.lt_of_succ_lt hi))))) =
        f (endpointLeft P (q.toList[i + 1]'hi)
            (hq (FreeSemigroup.mem_vars.mpr (List.getElem_mem hi))))) ∧
      f (endpointRight P q.last (hq (FreeSemigroup.mem_vars.mpr
          (FreeSemigroup.last_def _ ▸ List.getLast_mem _)))) = f (endpointSink P) := by
  constructor
  · intro heq
    have hne : FreeSemigroup.lift v q ≠ 0 := heq ▸ IntervalSemiringInf.interval_ne_zero _ _ _
    obtain ⟨_, hl, hr⟩ := lift_ne_zero_ends_inf v q hne
    refine ⟨?_, fun i hi ↦ ?_, ?_⟩
    · have h := hl.symm.trans (congrArg leftEndInf heq); rwa [hv q.head _] at h
    · obtain ⟨w₁, w₂, hw12, hw1_last, hw2_head⟩ := word_split_at q hi
      have hadj := lift_mul_ne_zero_adj_inf v w₁ w₂ (hw12 ▸ hne)
      rwa [hw1_last, hw2_head, hv _ (hq (FreeSemigroup.mem_vars.mpr (List.getElem_mem _))),
        hv _ (hq (FreeSemigroup.mem_vars.mpr (List.getElem_mem hi)))] at hadj
    · have h := hr.symm.trans (congrArg rightEndInf heq); rwa [hv q.last _] at h
  · rintro ⟨h1, h2, h3⟩; obtain ⟨_, hval⟩ := lift_intervalInf_of_adj hf hv q hq h2
    rw [hval]; exact IntervalSemiringInf.interval_inj.mpr ⟨h1, h3⟩

theorem lift_eq_intervalFin_iff_endpoint_eq (hP : P.Nonempty) {m : ℕ} {f : EndpointGraph P → ℕ}
    (hf : IsAdmissibleMap (EndpointGraph P) m f) {v : α → IntervalSemiringFin m}
    (hv : ∀ (x : α) (hx : x ∈ suppVars P),
      v x = IntervalSemiringFin.interval (f (endpointLeft P x hx)) (f (endpointRight P x hx))
        (hf.isStrictlyIncreasing.apply_of_hom (endpointEdge P x hx)) (hf.le _))
    {q : FreeSemigroup α} (hq : q.vars ⊆ suppVars P) : FreeSemigroup.lift v q =
      IntervalSemiringFin.interval (f (endpointSource P)) (f (endpointSink P))
        (endpointSource_lt_endpointSink_of_strictlyIncreasing hP hf.isStrictlyIncreasing)
        (hf.le _) ↔
      f (endpointLeft P q.head
          (hq (FreeSemigroup.mem_vars.mpr (by simp [FreeSemigroup.toList_def])))) =
        f (endpointSource P) ∧
      (∀ (i : ℕ) (hi : i + 1 < q.toList.length),
        f (endpointRight P (q.toList[i]'(Nat.lt_of_succ_lt hi))
            (hq (FreeSemigroup.mem_vars.mpr (List.getElem_mem (Nat.lt_of_succ_lt hi))))) =
        f (endpointLeft P (q.toList[i + 1]'hi)
            (hq (FreeSemigroup.mem_vars.mpr (List.getElem_mem hi))))) ∧
      f (endpointRight P q.last (hq (FreeSemigroup.mem_vars.mpr
          (FreeSemigroup.last_def _ ▸ List.getLast_mem _)))) = f (endpointSink P) := by
  let vInf : α → IntervalSemiringInf := fun a ↦ intervalFinToInfEmbedding m (v a)
  have hmap : intervalFinToInfEmbedding m (FreeSemigroup.lift v q) = FreeSemigroup.lift vInf q := by
    rw [← FreeSemigroup.realize_toTerm, ← FreeSemigroup.realize_toTerm,
      ← HomClass.realize_term (intervalFinToInfEmbedding m)]; rfl
  rw [← (intervalFinToInfEmbedding m).injective.eq_iff, hmap, intervalFinToInfEmbedding_interval]
  exact lift_eq_intervalInf_iff_endpoint_eq hP hf.isStrictlyIncreasing
    (fun x hx ↦ by simp [vInf, hv x hx]) hq
end EvaluationBijection

/-! ### 4. Graph-theoretic criteria for `P ≈ 0` in `A_m` and `A_∞` -/

section ZeroCriteria
variable {α : Type*} [DecidableEq α]

private lemma satisfies_polyZero_iff_not_nonempty_restricted {S : Type*} [AddIdempSemiring S]
    [Zero S] {P : Finset (FreeSemigroup α)} (hP : P.Nonempty) :
    SatisfiesEquation S (polyZeroTerm P hP) zeroTerm ↔
      ¬ Nonempty { v : suppVars P → S // polyEvalRestricted P hP v ≠ 0 } := by
  rw [satisfiesEquation_iff, nonempty_subtype]; simp only [realize_polyZeroTerm, realize_zeroTerm]
  exact ⟨fun hall ⟨v, hv⟩ ↦ hv (hall _), fun hno v ↦ by
    by_contra hne; exact hno ⟨fun x ↦ v x.1, by rwa [← polyEval_eq_polyEvalRestricted]⟩⟩

/-- `P` is identically zero in `IntervalSemiringFin m` (`A_m`) iff `EndpointGraph P` has a
directed cycle or a simple `s`--`t` path of length `> m`, and in `A_∞` iff cyclic. -/
theorem satisfies_polyZero_intervalFin_iff {P : Finset (FreeSemigroup α)} (hP : P.Nonempty)
    (m : ℕ) :
    SatisfiesEquation (IntervalSemiringFin m) (polyZeroTerm P hP) zeroTerm ↔
      HasDirectedCycle (EndpointGraph P) ∨
        ∃ p : Path (endpointSource P) (endpointSink P), IsSimplePath p ∧ m < p.length := by
  rw [satisfies_polyZero_iff_not_nonempty_restricted, (nonzeroEvalFinEquiv P hP m).nonempty_congr,
    nonempty_subtype, (exists_isAdmissibleMap_iff (s := endpointSource P) (t := endpointSink P)
      (m := m) (endpointGraph_reachable hP)).not, not_and_or, Classical.not_not]
  push Not; rfl

theorem satisfies_polyZero_intervalInf_iff {P : Finset (FreeSemigroup α)} (hP : P.Nonempty) :
    SatisfiesEquation IntervalSemiringInf (polyZeroTerm P hP) zeroTerm ↔
      HasDirectedCycle (EndpointGraph P) := by
  rw [satisfies_polyZero_iff_not_nonempty_restricted, (nonzeroEvalInfEquiv P hP).nonempty_congr,
    nonempty_subtype, exists_strictlyIncreasing_iff, Classical.not_not]
end ZeroCriteria

/-! ### 5. Non-vacuity witnesses -/

private theorem endpointGraph_nonvacuity_witness :
    let wCyclic : FreeSemigroup (Fin 2) := FreeSemigroup.of 0 * FreeSemigroup.of 0
    let wChain2 : FreeSemigroup (Fin 2) := FreeSemigroup.of 0 * FreeSemigroup.of 1
    HasDirectedCycle (EndpointGraph {wCyclic}) ∧ ¬ HasDirectedCycle (EndpointGraph {wChain2}) ∧
    SatisfiesEquation (IntervalSemiringFin 1)
      (polyZeroTerm {wChain2} (Finset.singleton_nonempty wChain2)) zeroTerm ∧
    ¬ SatisfiesEquation (IntervalSemiringFin 2)
      (polyZeroTerm {wChain2} (Finset.singleton_nonempty wChain2)) zeroTerm := by
  intro wCyclic wChain2
  have hcyc : HasDirectedCycle (EndpointGraph {wCyclic}) :=
    (satisfies_polyZero_intervalInf_iff (Finset.singleton_nonempty wCyclic)).mp (by
      rw [satisfiesEquation_iff]; intro v
      simp only [realize_polyZeroTerm, realize_zeroTerm, polyEval_singleton, wCyclic, map_mul,
        FreeSemigroup.lift_of]
      rcases v 0 with _ | ⟨i, j, hij⟩
      · exact zero_mul _
      · exact IntervalSemiringInf.mul_interval_of_ne hij hij (Nat.ne_of_gt hij))
  have hchain_nz2 : ¬ SatisfiesEquation (IntervalSemiringFin 2)
      (polyZeroTerm {wChain2} (Finset.singleton_nonempty wChain2)) zeroTerm := by
    rw [satisfiesEquation_iff]; push Not
    refine ⟨![IntervalSemiringFin.interval 0 1 (by decide) (by decide),
      IntervalSemiringFin.interval 1 2 (by decide) (by decide)], ?_⟩
    simp only [realize_polyZeroTerm, realize_zeroTerm, polyEval_singleton, wChain2, map_mul,
      FreeSemigroup.lift_of, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [IntervalSemiringFin.mul_interval_same]; exact IntervalSemiringFin.interval_ne_zero 0 2 _ _
  have hchain_acyc : ¬ HasDirectedCycle (EndpointGraph {wChain2}) := fun hc ↦
    hchain_nz2 ((satisfies_polyZero_intervalFin_iff (Finset.singleton_nonempty wChain2) 2).mpr
      (Or.inl hc))
  exact ⟨hcyc, hchain_acyc, (satisfies_polyZero_intervalFin_iff _ 1).mpr (Or.inr
    ⟨monomialWalk {wChain2} (Finset.mem_singleton_self wChain2),
      isSimplePath_of_not_hasDirectedCycle _ hchain_acyc, by rw [length_monomialWalk]; decide⟩),
    hchain_nz2⟩

end Papers.arxiv_2609_14349
