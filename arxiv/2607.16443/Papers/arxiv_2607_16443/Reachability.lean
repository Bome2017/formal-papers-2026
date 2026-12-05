module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ratan Bahadur Thapa, Steffen Staab,
   "Causality and Minimal Supports in Recursive Datalog", arXiv:2607.16443,
   https://arxiv.org/abs/2607.16443. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity
public import Mathlib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2607_16443.Causality
import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Positive-Length Reachability: Simple Paths and Minimum Directed Edge Cuts

Formalizes Section 6 (Theorem `thm:reachability` and the following remark) of
*Causality and Minimal Supports in Recursive Datalog* (`arXiv:2607.16443`, `main.tex:549-599`),
together with the positive-length transitive closure program `Π_tc` (`main.tex:95-98, 282-288`).

## Main definitions

* `Papers.arxiv_2607_16443.tcSig`, `edgeAtom`, `pathAtom`, `tcBaseRule`, `tcRecRule`, `tcProg`:
  the positive-length transitive-closure Datalog program `Π_tc`.
* `Papers.arxiv_2607_16443.digraphDb`, `reachabilityInstance`, `dbDigraph`: correspondence
  between finite directed graphs `Digraph V` and extensional `Edge`-databases.
* `Papers.arxiv_2607_16443.pathEdgeFacts`: the edge-fact set `F(P)` of a directed path `P`.
* `Papers.arxiv_2607_16443.IsDirEdgeCut`, `minDirEdgeCutENat`, `minDirEdgeCut`: directed
  `s`–`t` edge cuts and the minimum directed edge-cut size `λ_G(s, t)`.

## Main results

* `Papers.arxiv_2607_16443.tcProg_entails_path_iff`: `Π_tc ∪ S ⊨ Path(a, b)` iff `G_S` has a
  positive-length directed walk (`Relation.TransGen`) from `a` to `b`.
* `Papers.arxiv_2607_16443.thm_reachability`: Theorem `thm:reachability` (`main.tex:565-570`):
  for distinct `s, t`, minimal supports of `Path(s, t)` are exactly `{F(P) | P simple s-t path}`
  and `r_{Π_tc, D_G, Path(s, t)} = λ_G(s, t)`.
* `Papers.arxiv_2607_16443.reachability_causes`: Remark (`main.tex:595-597`) characterizing
  actual and counterfactual edge causes via simple directed `s`–`t` paths.
-/

public section

namespace Papers.arxiv_2607_16443

/-- Extensional predicate symbol `Edge` for transitive closure. -/
inductive TcEdb where
  /-- Binary extensional predicate `Edge`. -/
  | edge
  deriving DecidableEq, Repr

instance instFintypeTcEdb : Fintype TcEdb where
  elems := {.edge}
  complete x := by cases x; simp

/-- Intensional predicate symbol `Path` for transitive closure. -/
inductive TcIdb where
  /-- Binary intensional predicate `Path`. -/
  | path
  deriving DecidableEq, Repr

instance instFintypeTcIdb : Fintype TcIdb where
  elems := {.path}
  complete x := by cases x; simp

/-- Relational signature `{Edge/2}` (EDB) and `{Path/2}` (IDB) for transitive closure. -/
abbrev tcSig : Signature.{0, 0} where
  EDB := TcEdb
  IDB := TcIdb
  edbArity := fun _ => 2
  idbArity := fun _ => 2

section TransitiveClosure

variable {Const : Type*}

/-- Binary helper tuple `pairArgs a b` on `Fin 2`. -/
@[expose] def pairArgs (a b : Const) : Fin 2 → Const :=
  fun i => if i.1 = 0 then a else b

@[simp] theorem pairArgs_zero (a b : Const) : pairArgs a b 0 = a := rfl

@[simp] theorem pairArgs_one (a b : Const) : pairArgs a b 1 = b := rfl

/-- Ground extensional atom `Edge(a, b)`. -/
@[expose] def edgeAtom (a b : Const) : EdbAtom tcSig Const :=
  ⟨.edge, pairArgs a b⟩

/-- Ground intensional atom `Path(a, b)`. -/
@[expose] def pathAtom (a b : Const) : IdbAtom tcSig Const :=
  ⟨.path, pairArgs a b⟩

theorem edgeAtom_eq_iff {a b c d : Const} :
    edgeAtom a b = edgeAtom c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have hf := Atom.mk_eq_mk_iff.mp h
    exact ⟨congrFun hf 0, congrFun hf 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem pathAtom_eq_iff {a b c d : Const} :
    pathAtom a b = pathAtom c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have hf := Atom.mk_eq_mk_iff.mp h
    exact ⟨congrFun hf 0, congrFun hf 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem edbAtom_eq_edgeAtom (e : EdbAtom tcSig Const) :
    e = edgeAtom (e.args 0) (e.args 1) := by
  cases e with
  | mk p args =>
    cases p
    refine Atom.mk_eq_mk_iff.mpr (funext fun i => ?_)
    fin_cases i <;> rfl

theorem idbAtom_eq_pathAtom (a : IdbAtom tcSig Const) :
    a = pathAtom (a.args 0) (a.args 1) := by
  cases a with
  | mk p args =>
    cases p
    refine Atom.mk_eq_mk_iff.mpr (funext fun i => ?_)
    fin_cases i <;> rfl

/-- Term atom `Edge(t₁, t₂)`. -/
@[expose] def edgeTermAtom (t₁ t₂ : Term (Fin 3) Const) : EdbTermAtom tcSig (Fin 3) Const :=
  ⟨.edge, pairArgs t₁ t₂⟩

/-- Term atom `Path(t₁, t₂)`. -/
@[expose] def pathTermAtom (t₁ t₂ : Term (Fin 3) Const) : IdbTermAtom tcSig (Fin 3) Const :=
  ⟨.path, pairArgs t₁ t₂⟩

@[simp] theorem edgeTermAtom_eval (ν : Fin 3 → Const) (t₁ t₂ : Term (Fin 3) Const) :
    (edgeTermAtom t₁ t₂).eval ν = edgeAtom (t₁.eval ν) (t₂.eval ν) := by
  refine Atom.mk_eq_mk_iff.mpr (funext fun i => ?_)
  fin_cases i <;> rfl

@[simp] theorem pathTermAtom_eval (ν : Fin 3 → Const) (t₁ t₂ : Term (Fin 3) Const) :
    (pathTermAtom t₁ t₂).eval ν = pathAtom (t₁.eval ν) (t₂.eval ν) := by
  refine Atom.mk_eq_mk_iff.mpr (funext fun i => ?_)
  fin_cases i <;> rfl

/-- Base rule `Path(x, y) ← Edge(x, y)` of `Π_tc`. -/
def tcBaseRule (Const : Type*) : Rule tcSig (Fin 3) Const where
  head := pathTermAtom (.var 0) (.var 1)
  body := [.inl (edgeTermAtom (.var 0) (.var 1))]
  safe v hv := by
    refine ⟨.inl (edgeTermAtom (.var 0) (.var 1)), List.mem_singleton_self _, ?_⟩
    obtain ⟨i, hi⟩ := Atom.hasVar_iff.mp hv
    exact (termAtomHasVar_inl v _).mpr (Atom.hasVar_iff.mpr ⟨i, hi⟩)

/-- Left-recursive rule `Path(x, y) ← Edge(x, z), Path(z, y)` of `Π_tc`. -/
def tcRecRule (Const : Type*) : Rule tcSig (Fin 3) Const where
  head := pathTermAtom (.var 0) (.var 1)
  body := [.inl (edgeTermAtom (.var 0) (.var 2)), .inr (pathTermAtom (.var 2) (.var 1))]
  safe v hv := by
    obtain ⟨i, hi⟩ := Atom.hasVar_iff.mp hv
    fin_cases i
    · refine ⟨.inl (edgeTermAtom (.var 0) (.var 2)), List.mem_cons_self,
        (termAtomHasVar_inl v _).mpr (Atom.hasVar_iff.mpr ⟨0, hi⟩)⟩
    · refine ⟨.inr (pathTermAtom (.var 2) (.var 1)),
        List.mem_cons_of_mem _ List.mem_cons_self,
        (termAtomHasVar_inr v _).mpr (Atom.hasVar_iff.mpr ⟨1, hi⟩)⟩

/-- Positive-length transitive-closure program `Π_tc` (`main.tex:95-98, 282-288`). -/
def tcProg (Const : Type*) [DecidableEq Const] : Program tcSig (Fin 3) Const :=
  {tcBaseRule Const, tcRecRule Const}

@[simp] theorem tcBaseRule_head (Const : Type*) :
    (tcBaseRule Const).head = pathTermAtom (.var 0) (.var 1) := by rfl

@[simp] theorem tcBaseRule_body (Const : Type*) :
    (tcBaseRule Const).body = [.inl (edgeTermAtom (.var 0) (.var 1))] := by rfl

@[simp] theorem tcRecRule_head (Const : Type*) :
    (tcRecRule Const).head = pathTermAtom (.var 0) (.var 1) := by rfl

@[simp] theorem tcRecRule_body (Const : Type*) :
    (tcRecRule Const).body =
      [.inl (edgeTermAtom (.var 0) (.var 2)), .inr (pathTermAtom (.var 2) (.var 1))] := by rfl

theorem tcBaseRule_mem_tcProg [DecidableEq Const] : tcBaseRule Const ∈ tcProg Const := by
  simp [tcProg]

theorem tcRecRule_mem_tcProg [DecidableEq Const] : tcRecRule Const ∈ tcProg Const := by
  simp [tcProg]

/-- Construct a depth-1 proof tree for `Path(a, b)` in `Π_tc` from `Edge(a, b) ∈ D`. -/
def ProofTree.tcBase [DecidableEq Const] {D : Database tcSig Const} {a b : Const}
    (h : edgeAtom a b ∈ D) : ProofTree (tcProg Const) D (.inr (pathAtom a b)) :=
  let ν : Fin 3 → Const := fun i => if i.1 = 0 then a else b
  have hhead : (tcBaseRule Const).head.eval ν = pathAtom a b := by
    rw [tcBaseRule_head, pathTermAtom_eval, Term.eval_var, Term.eval_var]
    rfl
  have hdom : ∀ v, (tcBaseRule Const).HasVar v → ν v ∈ adom (tcProg Const) D := by
    intro v hv
    obtain ⟨atm, hatm, hvatm⟩ := Rule.hasVar_iff.mp hv
    rw [tcBaseRule_body, List.mem_singleton] at hatm
    subst hatm
    obtain ⟨i, hi⟩ := Atom.hasVar_iff.mp ((termAtomHasVar_inl v _).mp hvatm)
    have hmem := dbAtom_consts_subset_adom (tcProg Const) h
    fin_cases i
    · have hv0 : v = 0 := by simpa [edgeTermAtom, pairArgs] using hi.symm
      subst hv0
      exact hmem (Atom.mem_consts_iff.mpr ⟨0, rfl⟩)
    · have hv1 : v = 1 := by simpa [edgeTermAtom, pairArgs] using hi.symm
      subst hv1
      exact hmem (Atom.mem_consts_iff.mpr ⟨1, rfl⟩)
  have hchild0 : evalTermAtom ν ((tcBaseRule Const).body.get ⟨0, by simp [tcBaseRule]⟩) =
      .inl (edgeAtom a b) := by
    change evalTermAtom ν (.inl (edgeTermAtom (.var 0) (.var 1))) = .inl (edgeAtom a b)
    rw [evalTermAtom_inl, edgeTermAtom_eval, Term.eval_var, Term.eval_var]
    rfl
  hhead ▸ ProofTree.node (tcBaseRule Const) tcBaseRule_mem_tcProg ν hdom fun i =>
    match i with
    | ⟨0, _⟩ => hchild0.symm ▸ ProofTree.leaf (edgeAtom a b) h

/-- Construct a proof tree for `Path(a, b)` in `Π_tc` from `Edge(a, c) ∈ D` and a proof tree for
`Path(c, b)`. -/
def ProofTree.tcRec [DecidableEq Const] {D : Database tcSig Const} {a b c : Const}
    (h : edgeAtom a c ∈ D) (T : ProofTree (tcProg Const) D (.inr (pathAtom c b))) :
    ProofTree (tcProg Const) D (.inr (pathAtom a b)) :=
  let ν : Fin 3 → Const := fun i => if i.1 = 0 then a else if i.1 = 1 then b else c
  have hhead : (tcRecRule Const).head.eval ν = pathAtom a b := by
    rw [tcRecRule_head, pathTermAtom_eval, Term.eval_var, Term.eval_var]
    rfl
  have hdom : ∀ v, (tcRecRule Const).HasVar v → ν v ∈ adom (tcProg Const) D := by
    intro v _
    have hmemE := dbAtom_consts_subset_adom (tcProg Const) h
    have hmemP := consts_subset_adom_of_entails T.entails
    rw [groundAtomConsts_inr] at hmemP
    fin_cases v
    · exact hmemE (Atom.mem_consts_iff.mpr ⟨0, rfl⟩)
    · exact hmemP (Atom.mem_consts_iff.mpr ⟨1, rfl⟩)
    · exact hmemE (Atom.mem_consts_iff.mpr ⟨1, rfl⟩)
  have hchild0 : evalTermAtom ν ((tcRecRule Const).body.get ⟨0, by simp [tcRecRule]⟩) =
      .inl (edgeAtom a c) := by
    change evalTermAtom ν (.inl (edgeTermAtom (.var 0) (.var 2))) = .inl (edgeAtom a c)
    rw [evalTermAtom_inl, edgeTermAtom_eval, Term.eval_var, Term.eval_var]
    rfl
  have hchild1 : evalTermAtom ν ((tcRecRule Const).body.get ⟨1, by simp [tcRecRule]⟩) =
      .inr (pathAtom c b) := by
    change evalTermAtom ν (.inr (pathTermAtom (.var 2) (.var 1))) = .inr (pathAtom c b)
    rw [evalTermAtom_inr, pathTermAtom_eval, Term.eval_var, Term.eval_var]
    rfl
  hhead ▸ ProofTree.node (tcRecRule Const) tcRecRule_mem_tcProg ν hdom fun i =>
    match i with
    | ⟨0, _⟩ => hchild0.symm ▸ ProofTree.leaf (edgeAtom a c) h
    | ⟨1, _⟩ => hchild1.symm ▸ T

private theorem proofTree_depth_cast [DecidableEq Const] {D : Database tcSig Const}
    {A B : GroundAtom tcSig Const} (h : A = B) (T : ProofTree (tcProg Const) D A) :
    (h ▸ T).depth = T.depth := by
  subst h
  rfl

private theorem proofTree_depth_cast_idb [DecidableEq Const] {D : Database tcSig Const}
    {a b : IdbAtom tcSig Const} (h : a = b) (T : ProofTree (tcProg Const) D (.inr a)) :
    (h ▸ T).depth = T.depth := by
  subst h
  rfl

theorem ProofTree.tcBase_depth [DecidableEq Const] {D : Database tcSig Const} {a b : Const}
    (h : edgeAtom a b ∈ D) : (ProofTree.tcBase h).depth = 1 := by
  unfold ProofTree.tcBase
  dsimp only
  rw [proofTree_depth_cast_idb, ProofTree.depth_node]
  suffices hsup : Finset.univ.sup _ = 0 by rw [hsup]
  apply Nat.le_zero.mp
  refine Finset.sup_le fun i _ => ?_
  match i with
  | ⟨0, _⟩ =>
    rw [proofTree_depth_cast, ProofTree.depth_leaf]

theorem ProofTree.tcRec_depth [DecidableEq Const] {D : Database tcSig Const} {a b c : Const}
    (h : edgeAtom a c ∈ D) (T : ProofTree (tcProg Const) D (.inr (pathAtom c b))) :
    (ProofTree.tcRec h T).depth = 1 + T.depth := by
  unfold ProofTree.tcRec
  dsimp only
  rw [proofTree_depth_cast_idb, ProofTree.depth_node]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    match i with
    | ⟨0, _⟩ => rw [proofTree_depth_cast, ProofTree.depth_leaf]; exact Nat.zero_le _
    | ⟨1, _⟩ => rw [proofTree_depth_cast]
  · refine le_trans ?_ (Finset.le_sup (Finset.mem_univ
      (⟨1, by rw [tcRecRule_body]; simp⟩ : Fin (tcRecRule Const).body.length)))
    rw [proofTree_depth_cast]

/-- Directed graph `G_S` whose edges correspond to the `Edge` facts in `S` (`main.tex:576, 978`). -/
def dbDigraph (S : Database tcSig Const) : Digraph Const where
  Adj u v := edgeAtom u v ∈ S

theorem dbDigraph_adj_iff {S : Database tcSig Const} {u v : Const} :
    (dbDigraph S).Adj u v ↔ edgeAtom u v ∈ S := by rfl

/-- Exact reachability characterization of `Π_tc` (`main.tex:298-306, 577-586, 983-999`):
`Π_tc ∪ S ⊨ Path(a, b)` iff `G_S` has a positive-length directed walk (`Relation.TransGen`) from
`a` to `b`. -/
theorem tcProg_entails_path_iff [DecidableEq Const] (S : Database tcSig Const) (a b : Const) :
    Entails (tcProg Const) S (.inr (pathAtom a b)) ↔
      Relation.TransGen (dbDigraph S).Adj a b := by
  constructor
  · intro hEnt
    obtain ⟨n, hn⟩ := mem_leastFixpoint_iff.mp ((entails_inr_iff _ _ _).mp hEnt)
    clear hEnt
    induction n generalizing a b with
    | zero =>
      rw [kleeneSeq_zero] at hn
      exact False.elim hn
    | succ n ih =>
      rw [kleeneSeq_succ] at hn
      rcases hn with hprev | hstep
      · exact ih a b hprev
      · obtain ⟨r, hr, ν, _, hbody, hhead⟩ := mem_immediateConsequence_iff.mp hstep
        simp only [tcProg, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · dsimp only [tcBaseRule] at hhead
          rw [pathTermAtom_eval, Term.eval_var, Term.eval_var] at hhead
          obtain ⟨rfl, rfl⟩ := pathAtom_eq_iff.mp hhead
          have he : edgeAtom (ν 0) (ν 1) ∈ S := by
            have hmem := hbody (.inl (edgeTermAtom (.var 0) (.var 1))) (by simp [tcBaseRule])
            rw [bodyAtomSatisfied_inl, edgeTermAtom_eval, Term.eval_var, Term.eval_var] at hmem
            exact hmem
          exact Relation.TransGen.single (dbDigraph_adj_iff.mpr he)
        · dsimp only [tcRecRule] at hhead
          rw [pathTermAtom_eval, Term.eval_var, Term.eval_var] at hhead
          obtain ⟨rfl, rfl⟩ := pathAtom_eq_iff.mp hhead
          have he : edgeAtom (ν 0) (ν 2) ∈ S := by
            have hmem := hbody (.inl (edgeTermAtom (.var 0) (.var 2))) (by simp [tcRecRule])
            rw [bodyAtomSatisfied_inl, edgeTermAtom_eval, Term.eval_var, Term.eval_var] at hmem
            exact hmem
          have hp : pathAtom (ν 2) (ν 1) ∈ kleeneSeq (tcProg Const) S n := by
            have hmem := hbody (.inr (pathTermAtom (.var 2) (.var 1))) (by simp [tcRecRule])
            rw [bodyAtomSatisfied_inr, pathTermAtom_eval, Term.eval_var, Term.eval_var] at hmem
            exact hmem
          exact Relation.TransGen.head (dbDigraph_adj_iff.mpr he) (ih (ν 2) (ν 1) hp)
  · intro hWalk
    induction hWalk using Relation.TransGen.head_induction_on with
    | @single x hEdge =>
      let ν : Fin 3 → Const := fun i => if i.1 = 0 then x else b
      have hhead : (tcBaseRule Const).head.eval ν = pathAtom x b := by
        dsimp only [tcBaseRule]
        rw [pathTermAtom_eval, Term.eval_var, Term.eval_var]
        rfl
      rw [← hhead]
      refine entails_of_rule (by simp [tcProg]) fun atm hatm => ?_
      simp only [tcBaseRule, List.mem_singleton] at hatm
      subst hatm
      rw [evalTermAtom_inl, edgeTermAtom_eval, Term.eval_var, Term.eval_var, entails_inl_iff]
      exact dbDigraph_adj_iff.mp hEdge
    | @head x y hEdge _ ih =>
      let ν : Fin 3 → Const := fun i => if i.1 = 0 then x else if i.1 = 1 then b else y
      have hhead : (tcRecRule Const).head.eval ν = pathAtom x b := by
        dsimp only [tcRecRule]
        rw [pathTermAtom_eval, Term.eval_var, Term.eval_var]
        rfl
      rw [← hhead]
      refine entails_of_rule (by simp [tcProg]) fun atm hatm => ?_
      simp only [tcRecRule, List.mem_cons, List.not_mem_nil, or_false] at hatm
      rcases hatm with rfl | rfl
      · rw [evalTermAtom_inl, edgeTermAtom_eval, Term.eval_var, Term.eval_var, entails_inl_iff]
        exact dbDigraph_adj_iff.mp hEdge
      · rw [evalTermAtom_inr, pathTermAtom_eval, Term.eval_var, Term.eval_var]
        exact ih

end TransitiveClosure

section DigraphReachability

variable {V : Type*}

/-- The edge-fact set `F(P) = {Edge(v_{i-1}, v_i) | 1 ≤ i ≤ k}` of a vertex list `P`
(`main.tex:561`). -/
def pathEdgeFacts [DecidableEq V] (p : List V) : Database tcSig V :=
  ((p.zip p.tail).map fun e => edgeAtom e.1 e.2).toFinset

theorem mem_pathEdgeFacts_iff [DecidableEq V] {p : List V} {u v : V} :
    edgeAtom u v ∈ pathEdgeFacts p ↔ (u, v) ∈ p.zip p.tail := by
  simp only [pathEdgeFacts, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, hab, heq⟩
    obtain ⟨rfl, rfl⟩ := edgeAtom_eq_iff.mp heq
    exact hab
  · intro huv
    exact ⟨(u, v), huv, rfl⟩

theorem mem_pathEdgeFacts_iff_atom [DecidableEq V] {p : List V} {e : EdbAtom tcSig V} :
    e ∈ pathEdgeFacts p ↔ (e.args 0, e.args 1) ∈ p.zip p.tail := by
  conv_lhs => rw [edbAtom_eq_edgeAtom e]
  exact mem_pathEdgeFacts_iff

/-- The extensional database `D_G = {Edge(u, v) | (u, v) ∈ E}` of a finite directed graph `G`
(`main.tex:558-559`). -/
def digraphDb [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] :
    Database tcSig V :=
  (Finset.univ.filter fun e : V × V => G.Adj e.1 e.2).image fun e => edgeAtom e.1 e.2

theorem mem_digraphDb_iff [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    {u v : V} :
    edgeAtom u v ∈ digraphDb G ↔ G.Adj u v := by
  simp only [digraphDb, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨a, b⟩, hab, heq⟩
    obtain ⟨rfl, rfl⟩ := edgeAtom_eq_iff.mp heq
    exact hab
  · intro huv
    exact ⟨(u, v), huv, rfl⟩

theorem mem_digraphDb_iff_atom [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    {e : EdbAtom tcSig V} :
    e ∈ digraphDb G ↔ G.Adj (e.args 0) (e.args 1) := by
  conv_lhs => rw [edbAtom_eq_edgeAtom e]
  exact mem_digraphDb_iff

/-- The all-endogenous partitioned instance `(∅, D_G, Path(s, t))` for reachability in `G`
(`main.tex:558-570`). -/
def reachabilityInstance [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (s t : V) : PartitionedInstance tcSig V where
  exog := ∅
  endog := digraphDb G
  goal := .inr (pathAtom s t)
  disjoint := Finset.disjoint_empty_left _

/-- Helper bridge between `Cslib.Algorithms.Lean.MaxFlow.pathArcs` and `List.zip p p.tail`. -/
private theorem pathArcs_eq_zip_tail : ∀ p : List V,
    Cslib.Algorithms.Lean.MaxFlow.pathArcs p = p.zip p.tail
  | [] => rfl
  | [_] => rfl
  | _ :: v :: rest => by
    simp [Cslib.Algorithms.Lean.MaxFlow.pathArcs_cons_cons, pathArcs_eq_zip_tail (v :: rest)]

/-- For distinct vertices `s ≠ t`, `G` has a positive-length directed walk from `s` to `t` iff
`G` has a simple directed `s`–`t` path (`Digraph.IsDipath G s t p`) (`main.tex:587, 1000`). -/
theorem transGen_adj_iff_exists_isDipath {G : Digraph V} {s t : V} (hst : s ≠ t) :
    Relation.TransGen G.Adj s t ↔ ∃ p, G.IsDipath s t p := by
  constructor
  · intro hWalk
    obtain ⟨p, hnd, hs, ht, harcs⟩ :=
      Cslib.Algorithms.Lean.MaxFlow.exists_nodup_list_of_reflTransGen hWalk.to_reflTransGen
    refine ⟨p, hnd, hs, ht, Digraph.isChain_iff_forall_mem_zip_tail.mpr ?_⟩
    simpa only [← pathArcs_eq_zip_tail] using harcs
  · rintro ⟨p, _, hs, ht, hchain⟩
    have hrt : Relation.ReflTransGen G.Adj s t :=
      Cslib.Algorithms.Lean.MaxFlow.reflTransGen_of_pathArcs hs ht
        (by simpa only [pathArcs_eq_zip_tail] using
          Digraph.isChain_iff_forall_mem_zip_tail.mp hchain)
    exact (Relation.reflTransGen_iff_eq_or_transGen.mp hrt).resolve_left hst.symm

/-- Every simple directed `s`–`t` path `p` induces a positive-length walk in `pathEdgeFacts p`
(when `s ≠ t`). -/
theorem transGen_pathEdgeFacts_of_isDipath [DecidableEq V] {G : Digraph V} {s t : V}
    (hst : s ≠ t) {p : List V} (hp : G.IsDipath s t p) :
    Relation.TransGen (dbDigraph (pathEdgeFacts p)).Adj s t := by
  refine (transGen_adj_iff_exists_isDipath hst).mpr ⟨p, hp.1, hp.2.1, hp.2.2.1, ?_⟩
  refine Digraph.isChain_iff_forall_mem_zip_tail.mpr fun e he => ?_
  exact mem_pathEdgeFacts_iff.mpr he

/-- Removing any edge from a simple directed `s`–`t` path disconnects `s` from `t`
(`main.tex:1007-1010`). -/
private theorem not_transGen_of_ssubset_pathEdgeFacts [DecidableEq V] {G : Digraph V} {s t : V}
    {p : List V} (hp : G.IsDipath s t p) {S' : Database tcSig V} (hsub : S' ⊂ pathEdgeFacts p) :
    ¬ Relation.TransGen (dbDigraph S').Adj s t := by
  obtain ⟨e, heF, heNotS'⟩ := Finset.exists_of_ssubset hsub
  have heZip : (e.args 0, e.args 1) ∈ p.zip p.tail := mem_pathEdgeFacts_iff_atom.mp heF
  obtain ⟨j, hj, hpair⟩ := List.getElem_of_mem heZip
  have hj_lt : j < p.tail.length := by
    have := List.length_zip (l₁ := p) (l₂ := p.tail)
    omega
  have hj1_lt : j + 1 < p.length := by
    simp only [List.length_tail] at hj_lt
    omega
  have hj_lt_p : j < p.length := Nat.lt_of_succ_lt hj1_lt
  have hpj : p[j] = e.args 0 ∧ p[j + 1] = e.args 1 := by
    have hzip : (p.zip p.tail)[j] = (p[j], p.tail[j]) := List.getElem_zip
    rw [hzip, List.getElem_tail] at hpair
    exact Prod.mk.inj hpair
  let pref : V → Prop := fun x => ∃ k : ℕ, ∃ hk : k < p.length, k ≤ j ∧ p[k] = x
  have hne : p ≠ [] := by
    intro hnil
    rw [hnil] at hj_lt_p
    exact Nat.not_lt_zero j hj_lt_p
  have hs_pref : pref s := by
    refine ⟨0, Nat.pos_of_ne_zero (List.length_pos_of_ne_nil hne).ne', Nat.zero_le j, ?_⟩
    have h0 := hp.2.1
    rw [List.head?_eq_some_head hne, Option.some.injEq] at h0
    rw [← List.head_eq_getElem_zero hne, h0]
  have ht_not_pref : ¬ pref t := by
    rintro ⟨k, hk, hkj, hpk⟩
    have hlast := hp.2.2.1
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hlast
    have hplast : p[p.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) = t := by
      rw [← List.getLast_eq_getElem hne, hlast]
    have hkeq : k = p.length - 1 :=
      (List.Nodup.getElem_inj_iff hp.1).mp (hpk.trans hplast.symm)
    omega
  have hclosed : ∀ u v, (dbDigraph S').Adj u v → pref u → pref v := by
    rintro u v huv ⟨k, hk, hkj, rfl⟩
    have huvF : edgeAtom p[k] v ∈ pathEdgeFacts p := hsub.subset huv
    have huvZip : (p[k], v) ∈ p.zip p.tail := mem_pathEdgeFacts_iff.mp huvF
    obtain ⟨m, hm, hmpair⟩ := List.getElem_of_mem huvZip
    have hm_lt : m < p.tail.length := by
      have := List.length_zip (l₁ := p) (l₂ := p.tail)
      omega
    have hm1_lt : m + 1 < p.length := by
      simp only [List.length_tail] at hm_lt
      omega
    have hm_lt_p : m < p.length := Nat.lt_of_succ_lt hm1_lt
    have hpm : p[m] = p[k] ∧ p[m + 1] = v := by
      have hzip : (p.zip p.tail)[m] = (p[m], p.tail[m]) := List.getElem_zip
      rw [hzip, List.getElem_tail] at hmpair
      exact Prod.mk.inj hmpair
    have hmk : m = k := (List.Nodup.getElem_inj_iff hp.1).mp hpm.1
    subst hmk
    have hm_ne_j : m ≠ j := by
      intro heq
      subst heq
      have hv : v = e.args 1 := hpm.2.symm.trans hpj.2
      have hu : p[m] = e.args 0 := hpj.1
      have heeq : edgeAtom p[m] v = e := by
        rw [hu, hv, ← edbAtom_eq_edgeAtom e]
      exact heNotS' (heeq ▸ huv)
    exact ⟨m + 1, hm1_lt, by omega, hpm.2⟩
  intro hWalk
  have ht_pref : pref t := by
    clear hp ht_not_pref
    induction hWalk with
    | single h => exact hclosed _ _ h hs_pref
    | tail _ h ih => exact hclosed _ _ h ih
  exact ht_not_pref ht_pref

/-- First part of Theorem `thm:reachability` (`main.tex:568`):
for distinct vertices `s ≠ t`, the minimal endogenous supports of `Path(s, t)` over `(∅, D_G)` are
precisely the edge-fact sets `F(P)` of simple directed `s`–`t` paths `P` in `G`. -/
theorem reachability_minimalSupports_iff [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {s t : V} (hst : s ≠ t)
    {S : Database tcSig V} :
    S ∈ minimalSupports (tcProg V) (reachabilityInstance G s t) ↔
      ∃ p, G.IsDipath s t p ∧ S = pathEdgeFacts p := by
  rw [mem_minimalSupports_iff, isMinimalSupport_iff]
  constructor
  · rintro ⟨⟨hSsub, hEnt⟩, hMin⟩
    have hEnt' : Entails (tcProg V) S (.inr (pathAtom s t)) := by
      simpa only [reachabilityInstance, Finset.empty_union] using hEnt
    have hWalk := (tcProg_entails_path_iff S s t).mp hEnt'
    obtain ⟨p, hpS⟩ := (transGen_adj_iff_exists_isDipath hst).mp hWalk
    have hpG : G.IsDipath s t p := by
      refine ⟨hpS.1, hpS.2.1, hpS.2.2.1, Digraph.isChain_iff_forall_mem_zip_tail.mpr fun e he => ?_⟩
      have heS : edgeAtom e.1 e.2 ∈ S :=
        (Digraph.isChain_iff_forall_mem_zip_tail.mp hpS.2.2.2) e he
      exact mem_digraphDb_iff.mp (hSsub heS)
    have hFsub : pathEdgeFacts p ⊆ S := by
      intro e he
      have heZip := mem_pathEdgeFacts_iff_atom.mp he
      have heS := (Digraph.isChain_iff_forall_mem_zip_tail.mp hpS.2.2.2) _ heZip
      rw [dbDigraph_adj_iff] at heS
      rwa [← edbAtom_eq_edgeAtom e] at heS
    have hFent : Entails (tcProg V) ((reachabilityInstance G s t).exog ∪ pathEdgeFacts p)
        (reachabilityInstance G s t).goal := by
      simp only [reachabilityInstance, Finset.empty_union]
      exact (tcProg_entails_path_iff _ s t).mpr (transGen_pathEdgeFacts_of_isDipath hst hpG)
    refine ⟨p, hpG, ?_⟩
    by_contra hne
    exact hMin (pathEdgeFacts p) (Finset.ssubset_iff_subset_ne.mpr ⟨hFsub, Ne.symm hne⟩) hFent
  · rintro ⟨p, hpG, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro e he
      have heZip := mem_pathEdgeFacts_iff_atom.mp he
      have hadj := (Digraph.isChain_iff_forall_mem_zip_tail.mp hpG.2.2.2) _ heZip
      exact mem_digraphDb_iff_atom.mpr hadj
    · simp only [reachabilityInstance, Finset.empty_union]
      exact (tcProg_entails_path_iff _ s t).mpr (transGen_pathEdgeFacts_of_isDipath hst hpG)
    · intro S' hS' hEnt'
      simp only [reachabilityInstance, Finset.empty_union] at hEnt'
      exact not_transGen_of_ssubset_pathEdgeFacts hpG hS'
        ((tcProg_entails_path_iff S' s t).mp hEnt')

/-- A directed `s`–`t` edge cut of `G` is a subset `C ⊆ E(G)` whose removal leaves no directed
`s`–`t` path (`main.tex:562-564`), formalized via `Digraph.IsArcCut`. -/
def IsDirEdgeCut (G : Digraph V) (s t : V) (C : Finset (V × V)) : Prop :=
  (∀ e ∈ C, G.Adj e.1 e.2) ∧ G.IsArcCut s t C

theorem isDirEdgeCut_iff {G : Digraph V} {s t : V} {C : Finset (V × V)} :
    IsDirEdgeCut G s t C ↔ (∀ e ∈ C, G.Adj e.1 e.2) ∧ G.IsArcCut s t C := by rfl

/-- Equivalence with the non-reachability formulation (`main.tex:562-564`):
for `s ≠ t`, `C` is a directed `s`–`t` edge cut iff `C ⊆ E(G)` and `(V, E \ C)` has no
positive-length directed `s`–`t` walk. -/
theorem isDirEdgeCut_iff_not_transGen {G : Digraph V} {s t : V} (hst : s ≠ t)
    {C : Finset (V × V)} :
    IsDirEdgeCut G s t C ↔
      (∀ e ∈ C, G.Adj e.1 e.2) ∧
        ¬ Relation.TransGen (fun u v => G.Adj u v ∧ (u, v) ∉ C) s t := by
  constructor
  · rintro ⟨hCsub, hCut⟩
    refine ⟨hCsub, fun hWalk => ?_⟩
    let G' : Digraph V := ⟨fun u v => G.Adj u v ∧ (u, v) ∉ C⟩
    obtain ⟨p, hp⟩ := (transGen_adj_iff_exists_isDipath (G := G') hst).mp hWalk
    have hpG : G.IsDipath s t p :=
      ⟨hp.1, hp.2.1, hp.2.2.1, Digraph.isChain_iff_forall_mem_zip_tail.mpr fun e he =>
        ((Digraph.isChain_iff_forall_mem_zip_tail.mp hp.2.2.2) e he).1⟩
    obtain ⟨e, heZip, heC⟩ := hCut p hpG
    exact ((Digraph.isChain_iff_forall_mem_zip_tail.mp hp.2.2.2) e heZip).2 heC
  · rintro ⟨hCsub, hNoWalk⟩
    refine ⟨hCsub, fun p hp => ?_⟩
    by_contra hAvoid
    push Not at hAvoid
    let G' : Digraph V := ⟨fun u v => G.Adj u v ∧ (u, v) ∉ C⟩
    have hp' : G'.IsDipath s t p :=
      ⟨hp.1, hp.2.1, hp.2.2.1, Digraph.isChain_iff_forall_mem_zip_tail.mpr fun e he =>
        ⟨(Digraph.isChain_iff_forall_mem_zip_tail.mp hp.2.2.2) e he, hAvoid e he⟩⟩
    exact hNoWalk ((transGen_adj_iff_exists_isDipath (G := G') hst).mpr ⟨p, hp'⟩)

/-- Extended-natural minimum directed `s`–`t` edge-cut size. -/
noncomputable def minDirEdgeCutENat (G : Digraph V) (s t : V) : ℕ∞ :=
  ⨅ (C : Finset (V × V)) (_ : IsDirEdgeCut G s t C), (C.card : ℕ∞)

/-- Minimum directed `s`–`t` edge-cut size `λ_G(s, t) ∈ ℕ` (`main.tex:564`). -/
noncomputable def minDirEdgeCut (G : Digraph V) (s t : V) : ℕ :=
  (minDirEdgeCutENat G s t).toNat

theorem minDirEdgeCutENat_le_card {G : Digraph V} {s t : V} {C : Finset (V × V)}
    (hC : IsDirEdgeCut G s t C) :
    minDirEdgeCutENat G s t ≤ (C.card : ℕ∞) :=
  iInf₂_le C hC

theorem le_minDirEdgeCutENat_iff {G : Digraph V} {s t : V} {c : ℕ∞} :
    c ≤ minDirEdgeCutENat G s t ↔ ∀ C, IsDirEdgeCut G s t C → c ≤ (C.card : ℕ∞) := by
  simp only [minDirEdgeCutENat, le_iInf_iff]

/-- Every finite digraph admits an `s`–`t` edge cut when `s ≠ t` (all edges of `G`). -/
theorem exists_isDirEdgeCut [Finite V] (G : Digraph V) {s t : V} (hst : s ≠ t) :
    ∃ C : Finset (V × V), IsDirEdgeCut G s t C := by
  classical
  have := Fintype.ofFinite V
  let E : Finset (V × V) := Finset.univ.filter fun e => G.Adj e.1 e.2
  refine ⟨E, fun e he => (Finset.mem_filter.mp he).2, fun p hp => ?_⟩
  have hne : p.zip p.tail ≠ [] := by
    rw [← pathArcs_eq_zip_tail]
    exact Cslib.Algorithms.Lean.MaxFlow.pathArcs_ne_nil_of_head?_ne_getLast? hst hp.2.1 hp.2.2.1
  obtain ⟨e, heZip⟩ := List.exists_mem_of_ne_nil _ hne
  have hadj := (Digraph.isChain_iff_forall_mem_zip_tail.mp hp.2.2.2) e heZip
  exact ⟨e, heZip, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hadj⟩⟩

theorem coe_minDirEdgeCut [Finite V] (G : Digraph V) {s t : V} (hst : s ≠ t) :
    (minDirEdgeCut G s t : ℕ∞) = minDirEdgeCutENat G s t := by
  apply ENat.natCast_toNat
  obtain ⟨C, hC⟩ := exists_isDirEdgeCut G hst
  intro htop
  have hle : (⊤ : ℕ∞) ≤ (C.card : ℕ∞) := htop ▸ minDirEdgeCutENat_le_card hC
  exact (ENat.natCast_lt_top C.card).not_ge hle

/-- Bijection between destroying deletions `Δ ⊆ D_G` and directed `s`–`t` edge cuts `C ⊆ E(G)`. -/
theorem isDestroyingDeletion_reachability_iff [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {s t : V} (hst : s ≠ t)
    {Δ : Database tcSig V} :
    IsDestroyingDeletion (tcProg V) (reachabilityInstance G s t) Δ ↔
      IsDirEdgeCut G s t (Δ.image fun e => (e.args 0, e.args 1)) := by
  rw [isDestroyingDeletion_iff_isTransversal, isTransversal_iff]
  constructor
  · rintro ⟨hΔsub, hHit⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨e, heΔ, rfl⟩ := Finset.mem_image.mp hx
      exact mem_digraphDb_iff_atom.mp (hΔsub heΔ)
    · intro p hp
      have hFmem : pathEdgeFacts p ∈ minimalSupports (tcProg V) (reachabilityInstance G s t) :=
        (reachability_minimalSupports_iff G hst).mpr ⟨p, hp, rfl⟩
      obtain ⟨e, he⟩ := hHit (pathEdgeFacts p) hFmem
      rw [Finset.mem_inter] at he
      exact ⟨(e.args 0, e.args 1), mem_pathEdgeFacts_iff_atom.mp he.2,
        Finset.mem_image.mpr ⟨e, he.1, rfl⟩⟩
  · rintro ⟨hCsub, hCut⟩
    refine ⟨?_, ?_⟩
    · intro e heΔ
      exact mem_digraphDb_iff_atom.mpr (hCsub _ (Finset.mem_image.mpr ⟨e, heΔ, rfl⟩))
    · intro S hS
      obtain ⟨p, hp, rfl⟩ := (reachability_minimalSupports_iff G hst).mp hS
      obtain ⟨x, hxZip, hxImg⟩ := hCut p hp
      obtain ⟨e, heΔ, hxe⟩ := Finset.mem_image.mp hxImg
      refine ⟨e, Finset.mem_inter.mpr ⟨heΔ, mem_pathEdgeFacts_iff_atom.mpr ?_⟩⟩
      rwa [hxe]

/-- Second part of Theorem `thm:reachability` (`main.tex:569`):
`r_{Π_tc, D_G, Path(s, t)} = λ_G(s, t)`. -/
theorem reachability_robustnessRadius_eq_minDirEdgeCut [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {s t : V} (hst : s ≠ t) :
    robustnessRadius (tcProg V) (reachabilityInstance G s t) = (minDirEdgeCut G s t : ℕ∞) := by
  rw [coe_minDirEdgeCut G hst]
  have hInj : Function.Injective (fun e : EdbAtom tcSig V => (e.args 0, e.args 1)) := by
    intro e₁ e₂ h
    have h0 : e₁.args 0 = e₂.args 0 := congrArg Prod.fst h
    have h1 : e₁.args 1 = e₂.args 1 := congrArg Prod.snd h
    rw [edbAtom_eq_edgeAtom e₁, edbAtom_eq_edgeAtom e₂, h0, h1]
  apply le_antisymm
  · rw [le_minDirEdgeCutENat_iff]
    intro C hC
    let Δ : Database tcSig V := C.image fun e => edgeAtom e.1 e.2
    have hImg : Δ.image (fun e => (e.args 0, e.args 1)) = C := by
      ext ⟨u, v⟩
      simp only [Δ, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨⟨a, b⟩, hab, rfl⟩, hEq⟩
        cases hEq
        exact hab
      · intro huv
        exact ⟨edgeAtom u v, ⟨(u, v), huv, rfl⟩, rfl⟩
    have hDest : IsDestroyingDeletion (tcProg V) (reachabilityInstance G s t) Δ := by
      rw [isDestroyingDeletion_reachability_iff G hst, hImg]
      exact hC
    have hcard : Δ.card = C.card := by
      rw [← hImg, Finset.card_image_of_injective _ hInj]
    exact (robustnessRadius_le_card hDest).trans (by rw [hcard])
  · rw [le_robustnessRadius_iff]
    intro Δ hΔ
    have hCut : IsDirEdgeCut G s t (Δ.image fun e => (e.args 0, e.args 1)) :=
      (isDestroyingDeletion_reachability_iff G hst).mp hΔ
    have hcard : (Δ.image fun e => (e.args 0, e.args 1)).card = Δ.card :=
      Finset.card_image_of_injective _ hInj
    exact (minDirEdgeCutENat_le_card hCut).trans (by rw [hcard])

/-- **Theorem `thm:reachability`** (`main.tex:565-570`):
for a finite directed graph `G` and distinct vertices `s ≠ t`, the minimal endogenous supports
of `Path(s, t)` over `(∅, D_G)` are precisely the edge-fact sets of simple directed `s`–`t` paths,
and `r_{Π_tc, D_G, Path(s, t)} = λ_G(s, t)`. -/
theorem thm_reachability [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {s t : V} (hst : s ≠ t) :
    (∀ S, S ∈ minimalSupports (tcProg V) (reachabilityInstance G s t) ↔
        ∃ p, G.IsDipath s t p ∧ S = pathEdgeFacts p) ∧
      robustnessRadius (tcProg V) (reachabilityInstance G s t) = (minDirEdgeCut G s t : ℕ∞) :=
  ⟨fun _ => reachability_minimalSupports_iff G hst,
    reachability_robustnessRadius_eq_minDirEdgeCut G hst⟩

/-- Remark (`main.tex:595-597`): for distinct `s ≠ t` and an edge `(u, v)` of `G`,
`Edge(u, v)` is an actual cause of `Path(s, t)` iff `(u, v)` lies on some simple directed `s`–`t`
path, and a counterfactual cause iff `(u, v)` lies on every simple directed `s`–`t` path. -/
theorem reachability_causes [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {s t u v : V} (hst : s ≠ t) (huv : G.Adj u v) :
    (IsActualCause (tcProg V) (reachabilityInstance G s t) (edgeAtom u v) ↔
        ∃ p, G.IsDipath s t p ∧ (u, v) ∈ p.zip p.tail) ∧
      (IsCounterfactualCause (tcProg V) (reachabilityInstance G s t) (edgeAtom u v) ↔
        ∀ p, G.IsDipath s t p → (u, v) ∈ p.zip p.tail) := by
  have hmem : edgeAtom u v ∈ (reachabilityInstance G s t).endog := mem_digraphDb_iff.mpr huv
  constructor
  · rw [isActualCause_iff_exists_mem_minimalSupports hmem]
    constructor
    · rintro ⟨S, hS, heS⟩
      obtain ⟨p, hp, rfl⟩ := (reachability_minimalSupports_iff G hst).mp hS
      exact ⟨p, hp, mem_pathEdgeFacts_iff.mp heS⟩
    · rintro ⟨p, hp, heZip⟩
      exact ⟨pathEdgeFacts p, (reachability_minimalSupports_iff G hst).mpr ⟨p, hp, rfl⟩,
        mem_pathEdgeFacts_iff.mpr heZip⟩
  · rw [isCounterfactualCause_iff_forall_mem_minimalSupports hmem]
    constructor
    · intro h p hp
      have hS := (reachability_minimalSupports_iff G hst).mpr ⟨p, hp, rfl⟩
      exact mem_pathEdgeFacts_iff.mp (h _ hS)
    · intro h S hS
      obtain ⟨p, hp, rfl⟩ := (reachability_minimalSupports_iff G hst).mp hS
      exact mem_pathEdgeFacts_iff.mpr (h p hp)

end DigraphReachability

end Papers.arxiv_2607_16443
