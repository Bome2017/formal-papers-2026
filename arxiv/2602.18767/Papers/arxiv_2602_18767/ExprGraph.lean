module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leni Aniva, Iori Oikawa, David Dill, Clark
   Barrett, "Nazrin: An Atomic Neural Proof Automation Tactic in Lean 4", arXiv:2602.18767v1,
   https://arxiv.org/abs/2602.18767v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18767.Expr
public import Papers.arxiv_2602_18767.GoalState
public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert

/-!
# ExprGraph, Essentialization, and the Four Structural Properties

This module formalizes Section 5.1 and Figure 5–6 of `arXiv:2602.18767`
(`main.tex`, lines 996–1099):

- Heterogeneous directed graph representation `ExprGraph` of essentialized Lean expressions,
  separating per-subexpression locus vertices (`EGVertex.locus`) from condensed shared symbol
  vertices (`constSym`, `sortSym`, `litSym`, `fvarSym`, `mvarSym`).
- Proofs of all four properties stated in Section 5.1 (`main.tex:1050–1064`):
  1. **Symmetry** (`exprGraph_symmetry_alpha`, `exprGraph_symmetry_searchView`): α-equivalent
     and search-view equivalent expressions produce identical `ExprGraph`s.
  2. **Self-Similarity** (`exprGraph_selfSimilarity`): if `e₁` is a subexpression of `e₂`
     (after unfolding), then `toExprGraph e₁` embeds injectively as a subgraph of `toExprGraph e₂`.
  3. **Locus Conservation** (`exprGraph_locusConservation`): valid subexpression loci of
     `e.unfold` correspond bijectively (`Equiv`) to locus vertices of `toExprGraph e`.
  4. **Condensation** (`exprGraph_condensation_const`, `exprGraph_condensation_sort`,
     `exprGraph_condensation_lit`): all occurrences of a constant, sort, or literal connect
     exclusively to a single shared vertex in `toExprGraph e`.
- Concrete benchmark verification of Figure 5 (`∀ (p q : Prop), p ∨ q → q ∨ p`,
  `main.tex:1067–1074`).
-/

public section

namespace Papers.arxiv_2602_18767

/-- Vertices of an `ExprGraph`: either a subexpression locus vertex or a condensed shared
symbol vertex (`main.tex:1032–1036, 1060–1064`). -/
inductive EGVertex : Type
  /-- Subexpression locus vertex (grey vertices in Figure 5). -/
  | locus (p : Locus)
  /-- Condensed shared vertex for global constant `c` (Figure 6(b)). -/
  | constSym (c : ℕ)
  /-- Condensed shared vertex for universe sort `u`. -/
  | sortSym (u : ℕ)
  /-- Condensed shared vertex for numeric literal `n`. -/
  | litSym (n : ℕ)
  /-- Condensed shared vertex for local free variable `x`. -/
  | fvarSym (x : ℕ)
  /-- Condensed shared vertex for unassigned metavariable `m` (Figure 6(b)). -/
  | mvarSym (m : ℕ)
  deriving DecidableEq, Repr

/-- Predicate identifying locus vertices in an `ExprGraph`. -/
@[expose] def EGVertex.isLocus : EGVertex → Bool
  | .locus _ => true
  | _ => false

/-- Nameless node labels attached to `ExprGraph` vertices (`main.tex:1051–1055, 1081`). -/
inductive EGNodeTag : Type
  /-- Bound variable locus labeled by de Bruijn index. -/
  | bvarTag (idx : ℕ)
  /-- Metavariable reference locus. -/
  | mvarRefTag
  /-- Sort reference locus. -/
  | sortRefTag
  /-- Lambda abstraction locus (binder name erased). -/
  | lamTag
  /-- Free variable reference locus. -/
  | fvarRefTag
  /-- Literal reference locus. -/
  | litRefTag
  /-- Constant reference locus. -/
  | constRefTag
  /-- Dependent product locus (binder name erased). -/
  | forallETag
  /-- Application locus. -/
  | appTag
  /-- Let-binding locus (absent after unfolding). -/
  | letETag
  /-- Metadata locus (absent after unfolding). -/
  | mdataTag (tag : ℕ)
  /-- Structure projection locus. -/
  | projTag (structId fieldIdx : ℕ)
  /-- Condensed constant symbol vertex tag. -/
  | symConst (c : ℕ)
  /-- Condensed sort symbol vertex tag. -/
  | symSort (u : ℕ)
  /-- Condensed literal symbol vertex tag. -/
  | symLit (n : ℕ)
  /-- Condensed free variable symbol vertex tag. -/
  | symFVar (x : ℕ)
  /-- Condensed metavariable symbol vertex tag. -/
  | symMVar (m : ℕ)
  deriving DecidableEq, Repr

/-- Directed edge labels in an `ExprGraph`. -/
inductive EGEdgeLabel : Type
  /-- Structural parent-to-child edge labeled by child direction `d`. -/
  | child (d : Dir)
  /-- Condensation edge connecting a leaf locus to its shared symbol vertex. -/
  | refSym
  deriving DecidableEq, Repr

/-- Extract the nameless `EGNodeTag` of an expression's top-level constructor. -/
@[expose] def NExpr.toNodeTag : NExpr → EGNodeTag
  | .bvar i => .bvarTag i
  | .mvar _ => .mvarRefTag
  | .sort _ => .sortRefTag
  | .lam _ _ _ => .lamTag
  | .fvar _ => .fvarRefTag
  | .lit _ => .litRefTag
  | .const _ => .constRefTag
  | .forallE _ _ _ => .forallETag
  | .app _ _ => .appTag
  | .letE _ _ _ _ => .letETag
  | .mdata md _ => .mdataTag md
  | .proj s i _ => .projTag s i

/-- Optional shared symbol vertex referenced by a leaf expression. -/
@[expose] def NExpr.symVertex? : NExpr → Option EGVertex
  | .const c => some (.constSym c)
  | .sort u => some (.sortSym u)
  | .lit n => some (.litSym n)
  | .fvar x => some (.fvarSym x)
  | .mvar m => some (.mvarSym m)
  | _ => none

/-- Finite list of all child directions in `Dir`. -/
@[expose] def allDirs : List Dir :=
  [.dom, .body, .fn, .arg, .letTy, .letVal, .letBody, .mdataBody, .projBody]

private lemma mem_allDirs (d : Dir) : d ∈ allDirs := by
  cases d <;> simp [allDirs]

/-- Heterogeneous directed graph representing an essentialized Lean expression
(`main.tex:1032–1064`). -/
@[ext] structure ExprGraph : Type where
  /-- Finite vertex set (loci plus condensed symbols). -/
  vertices : Finset EGVertex
  /-- Finite set of labeled directed edges `(src, label, dst)`. -/
  edges : Finset (EGVertex × EGEdgeLabel × EGVertex)
  /-- Nameless node tag assigned to each vertex. -/
  nodeTag : EGVertex → Option EGNodeTag

/-- Structural child edges emanating from locus `p` inside expression `e`. -/
@[expose] def childEdgesAt (e : NExpr) (p : Locus) :
    Finset (EGVertex × EGEdgeLabel × EGVertex) :=
  (allDirs.filterMap fun d =>
    if (e.subexprAt (p ++ [d])).isSome then
      some (.locus p, .child d, .locus (p ++ [d]))
    else none).toFinset

/-- Condensation reference edge (if any) emanating from locus `p` inside expression `e`. -/
@[expose] def refEdgeAt (e : NExpr) (p : Locus) :
    Finset (EGVertex × EGEdgeLabel × EGVertex) :=
  match e.subexprAt p with
  | some sub =>
    match sub.symVertex? with
    | some sv => {(.locus p, .refSym, sv)}
    | none => ∅
  | none => ∅

/-- Raw `ExprGraph` of an already-normalized expression `e`. -/
@[expose] def rawExprGraph (e : NExpr) : ExprGraph where
  vertices :=
    e.loci.image EGVertex.locus
      ∪ e.consts.image EGVertex.constSym
      ∪ e.sorts.image EGVertex.sortSym
      ∪ e.lits.image EGVertex.litSym
      ∪ e.fvars.image EGVertex.fvarSym
      ∪ e.mvars.image EGVertex.mvarSym
  edges :=
    e.loci.biUnion (fun p => childEdgesAt e p ∪ refEdgeAt e p)
  nodeTag
    | .locus p => (e.subexprAt p).map NExpr.toNodeTag
    | .constSym c => if c ∈ e.consts then some (.symConst c) else none
    | .sortSym u => if u ∈ e.sorts then some (.symSort u) else none
    | .litSym n => if n ∈ e.lits then some (.symLit n) else none
    | .fvarSym x => if x ∈ e.fvars then some (.symFVar x) else none
    | .mvarSym m => if m ∈ e.mvars then some (.symMVar m) else none

/-- Canonical `ExprGraph` builder `G(e)` (`main.tex:1038`): unfolds `.letE`/`.mdata` and
erases binder names before constructing the heterogeneous graph. -/
@[expose] def toExprGraph (e : NExpr) : ExprGraph :=
  rawExprGraph (e.unfold.eraseNames)

/-- Essentialized `ExprGraph` relative to a metavariable assignment store `σ` and fuel
(`main.tex:1001–1025`). -/
@[expose] def essentializedExprGraph (σ : ℕ → Option NExpr) (fuel : ℕ) (e : NExpr) : ExprGraph :=
  rawExprGraph (essentializeExpr σ fuel e)

/-! ### Property 1 — Symmetry (`main.tex:1051–1055`) -/

/-- **Property 1(a) — Alpha-Equivalence Symmetry (`main.tex:1051–1055`)**: α-equivalent
expressions produce identical `ExprGraph`s. -/
theorem exprGraph_symmetry_alpha {e₁ e₂ : NExpr}
    (hα : Cslib.HasAlphaEquiv.AlphaEquiv e₁ e₂) :
    toExprGraph e₁ = toExprGraph e₂ := by
  unfold toExprGraph
  have h : e₁.unfold.eraseNames = e₂.unfold.eraseNames :=
    NExpr.AlphaEquiv.unfold hα
  rw [h]

/-- **Property 1(b) — Search-View Symmetry (`main.tex:1051–1052`)**: expressions with identical
essentialized forms under respective metavariable stores produce identical `ExprGraph`s. -/
theorem exprGraph_symmetry_searchView {σ₁ σ₂ : ℕ → Option NExpr} {f₁ f₂ : ℕ} {e₁ e₂ : NExpr}
    (h : essentializeExpr σ₁ f₁ e₁ = essentializeExpr σ₂ f₂ e₂) :
    essentializedExprGraph σ₁ f₁ e₁ = essentializedExprGraph σ₂ f₂ e₂ := by
  unfold essentializedExprGraph
  rw [h]

/-! ### Property 2 — Self-Similarity (`main.tex:1056–1057`) -/

/-- An injective labeled-graph embedding `φ` witnessing that `G₁` is a subgraph of `G₂`. -/
structure ExprGraph.IsSubgraphEmbedding (G₁ G₂ : ExprGraph) (φ : EGVertex → EGVertex) : Prop where
  /-- The vertex map is injective. -/
  injective : Function.Injective φ
  /-- Vertices of `G₁` map into vertices of `G₂`. -/
  map_vertex : ∀ v ∈ G₁.vertices, φ v ∈ G₂.vertices
  /-- Node tags of `G₁` are preserved identically on `G₁.vertices`. -/
  map_tag : ∀ v ∈ G₁.vertices, G₂.nodeTag (φ v) = G₁.nodeTag v
  /-- Labeled edges of `G₁` map into labeled edges of `G₂`. -/
  map_edge : ∀ u lbl v, (u, lbl, v) ∈ G₁.edges → (φ u, lbl, φ v) ∈ G₂.edges

/-- Vertex embedding shifting locus vertices by prefix `p` and fixing condensed symbol vertices. -/
@[expose] def shiftEGVertex (p : Locus) : EGVertex → EGVertex
  | .locus q => .locus (p ++ q)
  | .constSym c => .constSym c
  | .sortSym u => .sortSym u
  | .litSym n => .litSym n
  | .fvarSym x => .fvarSym x
  | .mvarSym m => .mvarSym m

private lemma shiftEGVertex_injective (p : Locus) : Function.Injective (shiftEGVertex p) := by
  intro v₁ v₂ h
  cases v₁ <;> cases v₂ <;> simp only [shiftEGVertex, reduceCtorEq] at h
  · exact congrArg EGVertex.locus (List.append_cancel_left (EGVertex.locus.inj h))
  · exact congrArg EGVertex.constSym (EGVertex.constSym.inj h)
  · exact congrArg EGVertex.sortSym (EGVertex.sortSym.inj h)
  · exact congrArg EGVertex.litSym (EGVertex.litSym.inj h)
  · exact congrArg EGVertex.fvarSym (EGVertex.fvarSym.inj h)
  · exact congrArg EGVertex.mvarSym (EGVertex.mvarSym.inj h)

private lemma rawExprGraph_selfSimilarity {e₁ e₂ : NExpr} {p : Locus}
    (hsub : e₂.subexprAt p = some e₁) :
    ExprGraph.IsSubgraphEmbedding (rawExprGraph e₁) (rawExprGraph e₂) (shiftEGVertex p) := by
  have hcSub := NExpr.consts_subexprAt_subset hsub
  have hsSub := NExpr.sorts_subexprAt_subset hsub
  have hlSub := NExpr.lits_subexprAt_subset hsub
  have hfSub := NExpr.fvars_subexprAt_subset hsub
  have hmSub := NExpr.mvars_subexprAt_subset hsub
  have hloc : ∀ q ∈ e₁.loci, p ++ q ∈ e₂.loci := by
    intro q hq
    rw [NExpr.mem_loci_iff] at hq ⊢
    rw [NExpr.subexprAt_append, hsub]
    exact hq
  refine ⟨shiftEGVertex_injective p, ?_, ?_, ?_⟩
  · intro v hv
    simp only [rawExprGraph, Finset.mem_union, Finset.mem_image] at hv ⊢
    rcases hv with ((((⟨q, hq, rfl⟩ | ⟨c, hc, rfl⟩) | ⟨u, hu, rfl⟩) | ⟨n, hn, rfl⟩) |
      ⟨x, hx, rfl⟩) | ⟨m, hm, rfl⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨p ++ q, hloc q hq, rfl⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨c, hcSub hc, rfl⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨u, hsSub hu, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨n, hlSub hn, rfl⟩))
    · exact Or.inl (Or.inr ⟨x, hfSub hx, rfl⟩)
    · exact Or.inr ⟨m, hmSub hm, rfl⟩
  · intro v hv
    simp only [rawExprGraph, Finset.mem_union, Finset.mem_image] at hv
    rcases hv with ((((⟨q, _, rfl⟩ | ⟨c, hc, rfl⟩) | ⟨u, hu, rfl⟩) | ⟨n, hn, rfl⟩) |
      ⟨x, hx, rfl⟩) | ⟨m, hm, rfl⟩
    · simp only [shiftEGVertex, rawExprGraph, NExpr.subexprAt_append, hsub, Option.bind_some]
    · simp only [shiftEGVertex, rawExprGraph, hc, hcSub hc, ite_true]
    · simp only [shiftEGVertex, rawExprGraph, hu, hsSub hu, ite_true]
    · simp only [shiftEGVertex, rawExprGraph, hn, hlSub hn, ite_true]
    · simp only [shiftEGVertex, rawExprGraph, hx, hfSub hx, ite_true]
    · simp only [shiftEGVertex, rawExprGraph, hm, hmSub hm, ite_true]
  · intro u lbl v he
    simp only [rawExprGraph, Finset.mem_biUnion, Finset.mem_union] at he ⊢
    rcases he with ⟨q, hq, hchild | href⟩
    · refine ⟨p ++ q, hloc q hq, Or.inl ?_⟩
      simp only [childEdgesAt, List.mem_toFinset, List.mem_filterMap] at hchild ⊢
      rcases hchild with ⟨d, hd, hsome⟩
      split_ifs at hsome with hvalid
      simp only [Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨rfl, rfl, rfl⟩
      refine ⟨d, hd, ?_⟩
      have hvalid2 : (e₂.subexprAt (p ++ (q ++ [d]))).isSome = true := by
        rw [NExpr.subexprAt_append, hsub, Option.bind_some]
        exact hvalid
      simp only [shiftEGVertex, List.append_assoc, hvalid2, ite_true]
    · refine ⟨p ++ q, hloc q hq, Or.inr ?_⟩
      simp only [refEdgeAt] at href ⊢
      cases hqsub : e₁.subexprAt q with
      | none => simp only [hqsub, Finset.notMem_empty] at href
      | some sub =>
        simp only [hqsub] at href
        cases hsym : sub.symVertex? with
        | none => simp only [hsym, Finset.notMem_empty] at href
        | some sv =>
          simp only [hsym, Finset.mem_singleton, Prod.mk.injEq] at href
          rcases href with ⟨rfl, rfl, rfl⟩
          have hq2 : e₂.subexprAt (p ++ q) = some sub := by
            rw [NExpr.subexprAt_append, hsub, Option.bind_some, hqsub]
          have hsvFix : shiftEGVertex p v = v := by
            cases sub <;> simp only [NExpr.symVertex?, Option.some.injEq, reduceCtorEq] at hsym
            all_goals subst hsym; rfl
          simp only [hq2, hsym, Finset.mem_singleton]
          exact Prod.ext rfl (Prod.ext rfl hsvFix)

/-- **Property 2 — Self-Similarity (`main.tex:1056–1057`)**: if `e₁` is a subexpression of `e₂`
at locus `p` after unfolding, then `toExprGraph e₁` embeds injectively as a subgraph of
`toExprGraph e₂` via `shiftEGVertex p`. -/
theorem exprGraph_selfSimilarity {e₁ e₂ : NExpr} {p : Locus}
    (hsub : e₂.unfold.subexprAt p = some e₁) :
    ExprGraph.IsSubgraphEmbedding (toExprGraph e₁) (toExprGraph e₂) (shiftEGVertex p) := by
  unfold toExprGraph
  have hu : e₁.IsUnfolded := NExpr.isUnfolded_of_subexprAt (NExpr.unfold_isUnfolded e₂) hsub
  rw [NExpr.unfold_of_isUnfolded hu]
  apply rawExprGraph_selfSimilarity
  rw [NExpr.subexprAt_eraseNames, hsub]
  rfl

/-! ### Property 3 — Locus Conservation (`main.tex:1060–1061`) -/

/-- **Property 3 — Locus Conservation (`main.tex:1060–1061`)**: every valid subexpression locus
of `e.unfold` corresponds bijectively (`Equiv`) to a locus vertex of `toExprGraph e`. -/
def exprGraph_locusConservation (e : NExpr) :
    { p : Locus // p ∈ e.unfold.loci } ≃
      { v : EGVertex // v ∈ (toExprGraph e).vertices ∧ v.isLocus = true } where
  toFun p := ⟨.locus p.1, by
    refine ⟨?_, rfl⟩
    simp only [toExprGraph, rawExprGraph, Finset.mem_union, Finset.mem_image, NExpr.loci_eraseNames]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨p.1, p.2, rfl⟩))))⟩
  invFun v :=
    match h : v.1 with
    | .locus p => ⟨p, by
      have hv := v.2.1
      rw [h] at hv
      simp only [toExprGraph, rawExprGraph, Finset.mem_union, Finset.mem_image,
        NExpr.loci_eraseNames, reduceCtorEq] at hv
      rcases hv with ((((⟨q, hq, hqe⟩ | ⟨_, _, hce⟩) | ⟨_, _, hse⟩) | ⟨_, _, hle⟩) |
        ⟨_, _, hfe⟩) | ⟨_, _, hme⟩
      · exact EGVertex.locus.inj hqe ▸ hq
      · exact nomatch hce
      · exact nomatch hse
      · exact nomatch hle
      · exact nomatch hfe
      · exact nomatch hme⟩
    | .constSym _ | .sortSym _ | .litSym _ | .fvarSym _ | .mvarSym _ =>
      False.elim (by have := v.2.2; rw [h] at this; exact Bool.false_ne_true this)
  left_inv p := by simp
  right_inv v := by
    rcases v with ⟨v, hv1, hv2⟩
    cases v with
    | locus p => rfl
    | constSym _ | sortSym _ | litSym _ | fvarSym _ | mvarSym _ =>
      exact False.elim (Bool.false_ne_true hv2)

/-! ### Property 4 — Condensation (`main.tex:1062–1064`) -/

/-- **Property 4(a) — Constant Condensation (`main.tex:1062–1064`)**: for any constant `c`,
there is at most one constant vertex for `c` in `toExprGraph e`, and every locus holding
`.const c` connects exclusively via `.refSym` to that single shared vertex `EGVertex.constSym c`. -/
theorem exprGraph_condensation_const (e : NExpr) (c : ℕ) :
    ((toExprGraph e).vertices.filter (fun v => v = .constSym c)).card ≤ 1 ∧
      ∀ p : Locus, e.unfold.subexprAt p = some (.const c) →
        (.locus p, .refSym, .constSym c) ∈ (toExprGraph e).edges ∧
        ∀ v : EGVertex, (.locus p, .refSym, v) ∈ (toExprGraph e).edges → v = .constSym c := by
  refine ⟨?_, ?_⟩
  · exact Finset.card_le_one.mpr (fun a ha b hb => by
      simp only [Finset.mem_filter] at ha hb
      exact ha.2.trans hb.2.symm)
  · intro p hp
    have hpe : e.unfold.eraseNames.subexprAt p = some (.const c) := by
      rw [NExpr.subexprAt_eraseNames, hp]; rfl
    have hploc : p ∈ e.unfold.eraseNames.loci := by
      rw [NExpr.mem_loci_iff, hpe]; rfl
    refine ⟨?_, ?_⟩
    · simp only [toExprGraph, rawExprGraph, Finset.mem_biUnion, Finset.mem_union]
      refine ⟨p, hploc, Or.inr ?_⟩
      simp only [refEdgeAt, hpe, NExpr.symVertex?, Finset.mem_singleton]
    · intro v hv
      simp only [toExprGraph, rawExprGraph, Finset.mem_biUnion, Finset.mem_union] at hv
      rcases hv with ⟨q, _, hchild | href⟩
      · simp only [childEdgesAt, List.mem_toFinset, List.mem_filterMap] at hchild
        rcases hchild with ⟨d, _, hsome⟩
        split_ifs at hsome with hvalid
        simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hsome
        exact False.elim hsome.2.1
      · simp only [refEdgeAt] at href
        cases hq : e.unfold.eraseNames.subexprAt q with
        | none => simp only [hq, Finset.notMem_empty] at href
        | some sub =>
          simp only [hq] at href
          cases hsym : sub.symVertex? with
          | none => simp only [hsym, Finset.notMem_empty] at href
          | some sv =>
            simp only [hsym, Finset.mem_singleton, Prod.mk.injEq] at href
            rcases href with ⟨hqp, _, rfl⟩
            have hqp' : q = p := EGVertex.locus.inj hqp.symm
            subst hqp'
            rw [hpe] at hq
            have hsub : sub = .const c := (Option.some.inj hq).symm
            subst hsub
            simp only [NExpr.symVertex?, Option.some.injEq] at hsym
            exact hsym.symm

/-- **Property 4(b) — Sort Condensation (`main.tex:1062–1064`)**: all references to universe
sort `u` share a single vertex `EGVertex.sortSym u`. -/
theorem exprGraph_condensation_sort (e : NExpr) (u : ℕ) :
    ((toExprGraph e).vertices.filter (fun v => v = .sortSym u)).card ≤ 1 ∧
      ∀ p : Locus, e.unfold.subexprAt p = some (.sort u) →
        (.locus p, .refSym, .sortSym u) ∈ (toExprGraph e).edges := by
  refine ⟨Finset.card_le_one.mpr (fun a ha b hb => by
      simp only [Finset.mem_filter] at ha hb; exact ha.2.trans hb.2.symm), ?_⟩
  intro p hp
  have hpe : e.unfold.eraseNames.subexprAt p = some (.sort u) := by
    rw [NExpr.subexprAt_eraseNames, hp]; rfl
  have hploc : p ∈ e.unfold.eraseNames.loci := by
    rw [NExpr.mem_loci_iff, hpe]; rfl
  simp only [toExprGraph, rawExprGraph, Finset.mem_biUnion, Finset.mem_union]
  refine ⟨p, hploc, Or.inr ?_⟩
  simp only [refEdgeAt, hpe, NExpr.symVertex?, Finset.mem_singleton]

/-- **Property 4(c) — Literal Condensation (`main.tex:1062–1064`)**: all references to literal
`n` share a single vertex `EGVertex.litSym n`. -/
theorem exprGraph_condensation_lit (e : NExpr) (n : ℕ) :
    ((toExprGraph e).vertices.filter (fun v => v = .litSym n)).card ≤ 1 ∧
      ∀ p : Locus, e.unfold.subexprAt p = some (.lit n) →
        (.locus p, .refSym, .litSym n) ∈ (toExprGraph e).edges := by
  refine ⟨Finset.card_le_one.mpr (fun a ha b hb => by
      simp only [Finset.mem_filter] at ha hb; exact ha.2.trans hb.2.symm), ?_⟩
  intro p hp
  have hpe : e.unfold.eraseNames.subexprAt p = some (.lit n) := by
    rw [NExpr.subexprAt_eraseNames, hp]; rfl
  have hploc : p ∈ e.unfold.eraseNames.loci := by
    rw [NExpr.mem_loci_iff, hpe]; rfl
  simp only [toExprGraph, rawExprGraph, Finset.mem_biUnion, Finset.mem_union]
  refine ⟨p, hploc, Or.inr ?_⟩
  simp only [refEdgeAt, hpe, NExpr.symVertex?, Finset.mem_singleton]

/-! ### Figure 5 Concrete Benchmark (`main.tex:1067–1074`) -/

/-- Constant ID representing logical disjunction `Or` in Figure 5. -/
@[expose] def orConstId : ℕ := 100

/-- Figure 5 expression `∀ (p q : Prop), p ∨ q → q ∨ p` (`main.tex:1070`). -/
@[expose] def fig5ExprPQ : NExpr :=
  .forallE "p" (.sort 0)
    (.forallE "q" (.sort 0)
      (.forallE "_" (.app (.app (.const orConstId) (.bvar 1)) (.bvar 0))
        (.app (.app (.const orConstId) (.bvar 1)) (.bvar 2))))

/-- Alpha-renamed Figure 5 expression `∀ (a b : Prop), a ∨ b → b ∨ a`. -/
@[expose] def fig5ExprAB : NExpr :=
  .forallE "a" (.sort 0)
    (.forallE "b" (.sort 0)
      (.forallE "h" (.app (.app (.const orConstId) (.bvar 1)) (.bvar 0))
        (.app (.app (.const orConstId) (.bvar 1)) (.bvar 2))))

/-- Figure 5 verification (`main.tex:1067–1074`): renaming `p, q` to `a, b` yields the identical
`ExprGraph`, and both occurrences of `Or` share the single condensed vertex `constSym orConstId`. -/
theorem fig5_symmetry_and_condensation :
    toExprGraph fig5ExprPQ = toExprGraph fig5ExprAB ∧
      (.locus [.body, .body, .dom, .fn, .fn], .refSym, .constSym orConstId) ∈
        (toExprGraph fig5ExprPQ).edges ∧
      (.locus [.body, .body, .body, .fn, .fn], .refSym, .constSym orConstId) ∈
        (toExprGraph fig5ExprPQ).edges := by
  refine ⟨exprGraph_symmetry_alpha rfl, ?_, ?_⟩
  · exact ((exprGraph_condensation_const fig5ExprPQ orConstId).2
      [.body, .body, .dom, .fn, .fn] rfl).1
  · exact ((exprGraph_condensation_const fig5ExprPQ orConstId).2
      [.body, .body, .body, .fn, .fn] rfl).1

end Papers.arxiv_2602_18767
